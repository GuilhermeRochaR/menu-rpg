#!/usr/bin/env python3
"""
Menu principal das mesas de RPG: um só servidor e um só link para jogar qualquer um dos jogos.

Uso (na pasta RPG, ou dois cliques em "Menu.bat"):
  py -3.12 Menu/menu.py                 # abre o menu no navegador e o link público (túnel do Cloudflare)
  py -3.12 Menu/menu.py --sem-tunel     # sem link público (só neste PC)
  py -3.12 Menu/menu.py --sem-navegador # não abre o navegador
  py -3.12 Menu/menu.py --rede          # aceita também a rede local (LAN/Tailscale)

Como funciona:
  - O menu mostra os jogos (as pastas da pasta RPG que têm ferramentas/interface.py). Escolher um abre a mesa dele em
    segundo plano (a interface.py de sempre, numa porta interna) e a página da mesa aparece em /m/<id>/. O botão
    "☰ Jogos" da mesa volta ao menu; a mesa continua aberta até alguém clicar em "Fechar" no menu.
  - Perfis: o DONO (quem roda o menu; no próprio PC é sempre ele) usa as campanhas e fichas de sempre, das pastas de
    cada mesa. Os amigos entram pelo LINK DE CONVITE: cada um escolhe um nome e ganha um perfil só dele, com um link
    pessoal. As campanhas e fichas de um perfil ficam em Menu/dados/perfis/<perfil>/<Mesa>/, neste PC, e ninguém
    mais as vê. Quem abre uma mesa é o anfitrião dela: só ele vê as campanhas, cria, carrega e convida (o convite da
    mesa em grupo leva os amigos dele direto para a mesa, em /m/<id>/, com a senha).
  - A IA (o plano do Claude, as chaves, o modelo) é sempre a do dono; a música do PC só toca nas mesas do dono.
Os dados do menu (chaves e perfis) ficam em Menu/dados/menu.json: não compartilhe.
"""
import atexit
import hashlib
import http.client
import json
import os
import pathlib
import re
import secrets
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time
import unicodedata
import urllib.parse
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

AQUI = pathlib.Path(__file__).resolve().parent           # RPG/Menu
RPG = pathlib.Path(os.environ.get("MENU_RPG") or AQUI.parent)   # a pasta com as mesas (outra só nos testes)
DADOS = pathlib.Path(os.environ.get("MENU_DADOS") or AQUI / "dados")
ARQ = DADOS / "menu.json"
PERFIS = DADOS / "perfis"
LIXEIRA = DADOS / "lixeira"
PAGINA = AQUI / "menu.html"
PORTA = int(os.environ.get("MENU_PORTA") or 8760)
DONO = "dono"                                            # o id do perfil do dono
ORDEM = ("Vampiro", "Lobisomem", "Cthulhu", "MightyBlade", "DnD", "Edital", "EventosFinais")
FLAGS = 0x08000000 if os.name == "nt" else 0              # CREATE_NO_WINDOW: as mesas rodam sem janela própria
MAX_CORPO = 60 * 1024 * 1024                              # áudio do 🎤 pode ser grande

trava = threading.RLock()
abrindo = {}                 # (perfil, mesa) -> threading.Event: alguém já está abrindo esta mesa
mesas_abertas = {}           # (perfil, mesa) -> {"proc", "porta", "chave", "rota", "desde"}
tunel = {"url": "", "proc": None, "estado": "", "manter": True}
REDE = False


# ---------------------------------------------------------------- dados do menu (chaves e perfis)

def ler_estado():
    try:
        d = json.loads(ARQ.read_text(encoding="utf-8"))
        if not isinstance(d, dict):
            d = {}
    except (OSError, ValueError):
        d = {}
    mudou = False
    for k in ("chave_dono", "chave_convite"):
        if not d.get(k):
            d[k] = secrets.token_urlsafe(18)
            mudou = True
    d.setdefault("perfis", {})
    d.setdefault("rotas", {})
    if mudou:
        gravar_estado(d)
    return d


def gravar_estado(d):
    DADOS.mkdir(parents=True, exist_ok=True)
    tmp = ARQ.with_suffix(".tmp")
    tmp.write_text(json.dumps(d, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp, ARQ)


def normalizar(s):
    s = unicodedata.normalize("NFD", str(s or "")).encode("ascii", "ignore").decode()
    return re.sub(r"\s+", " ", s).strip().lower()


def nome_do_perfil(pid, estado=None):
    if pid == DONO:
        return "Dono da mesa"
    return ((estado or ler_estado())["perfis"].get(pid) or {}).get("nome", pid)


def segredo_do_perfil(pid, estado):
    return estado["chave_dono"] if pid == DONO else (estado["perfis"].get(pid) or {}).get("segredo", "")


def perfil_do_segredo(segredo, estado):
    if not segredo:
        return None
    if secrets.compare_digest(segredo, estado["chave_dono"]):
        return DONO
    for pid, p in estado["perfis"].items():
        if p.get("segredo") and secrets.compare_digest(segredo, p["segredo"]):
            return pid
    return None


# ------------------------------------------------ histórico dos amigos: quando entraram, jogaram e saíram
# dados/acessos.jsonl, uma linha por acontecimento. "Entrou" = o menu ou uma mesa dele começou a receber pedidos
# do aparelho dele; "saiu" = parou (fechou a página, apagou a tela, perdeu a internet) há mais de AUSENTE_SEG.
ACESSOS = DADOS / "acessos.jsonl"
AUSENTE_SEG = 120
MAX_ACESSOS = 20000                     # linhas guardadas (as mais antigas saem)
trava_acessos = threading.Lock()
presenca = {}                           # pid -> {"desde", "ultimo", "mesas": {chave: {"desde", "ultimo", "mesa", "de"}}}
ultimo_evento = {}                      # pid -> o último acontecimento (para o cartão do perfil)


def registrar(pid, ev, mesa="", quando=None, **extra):
    if not pid or pid == DONO:
        return
    reg = {"h": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(quando or time.time())), "pid": pid, "ev": ev}
    if mesa:
        reg["mesa"] = mesa
    reg.update({k: v for k, v in extra.items() if v not in ("", None)})
    with trava_acessos:
        try:
            DADOS.mkdir(parents=True, exist_ok=True)
            with open(ACESSOS, "a", encoding="utf-8") as f:
                f.write(json.dumps(reg, ensure_ascii=False) + "\n")
        except OSError:
            pass
        ultimo_evento[pid] = reg


def ler_acessos(pid=None):
    try:
        linhas = ACESSOS.read_text(encoding="utf-8").splitlines()
    except OSError:
        return []
    saida = []
    for l in linhas:
        try:
            r = json.loads(l)
        except ValueError:
            continue
        if isinstance(r, dict) and (pid is None or r.get("pid") == pid):
            saida.append(r)
    return saida


def preparar_acessos():
    """Ao abrir o menu: corta o arquivo se ficou grande e lembra o último acontecimento de cada um."""
    todos = ler_acessos()
    if len(todos) > MAX_ACESSOS:
        todos = todos[-MAX_ACESSOS:]
        with trava_acessos:
            tmp = ACESSOS.with_suffix(".tmp")
            tmp.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in todos), encoding="utf-8")
            os.replace(tmp, ACESSOS)
    for r in todos:
        ultimo_evento[r.get("pid")] = r


def tocar(pid, mesa="", dono_mesa=""):
    """Chegou um pedido do aparelho de `pid` (o menu dele ou uma mesa): marca que ele está aqui agora."""
    if not pid or pid == DONO:
        return
    agora = time.time()
    with trava_acessos:
        p = presenca.get(pid)
        novo = p is None
        if novo:
            p = presenca[pid] = {"desde": agora, "ultimo": agora, "mesas": {}}
        p["ultimo"] = agora
        nova_mesa = False
        if mesa:
            chave = f"{dono_mesa or pid}/{mesa}"
            m = p["mesas"].get(chave)
            if not m:
                nova_mesa = True
                m = p["mesas"][chave] = {"desde": agora, "mesa": mesa,
                                        "de": "" if not dono_mesa or dono_mesa == pid else "sua" if dono_mesa == DONO
                                        else nome_do_perfil(dono_mesa)}
            m["ultimo"] = agora
    if novo:
        registrar(pid, "entrou")
    if nova_mesa:
        registrar(pid, "jogando", mesa, de=m["de"])


def conferir_presenca(todos=False, motivo=""):
    """Quem parou de mandar pedidos há mais de AUSENTE_SEG saiu (na hora do último pedido). todos: o menu vai fechar."""
    agora, saidas = time.time(), []
    with trava_acessos:
        for pid, p in list(presenca.items()):
            for chave, m in list(p["mesas"].items()):
                if todos or agora - m["ultimo"] > AUSENTE_SEG:
                    saidas.append((pid, "parou", m["mesa"], m["ultimo"], int(m["ultimo"] - m["desde"]), m["de"]))
                    del p["mesas"][chave]
            if todos or agora - p["ultimo"] > AUSENTE_SEG:
                saidas.append((pid, "saiu", "", p["ultimo"], int(p["ultimo"] - p["desde"]), ""))
                del presenca[pid]
    for pid, ev, mesa, quando, dur, de in saidas:
        registrar(pid, ev, mesa, quando, dur=dur, de=de, motivo=motivo)


def resumo_presenca(pid):
    """Para o cartão do perfil: online agora (desde quando, em que jogos) ou a última vez que apareceu."""
    with trava_acessos:
        p = presenca.get(pid)
        if p:
            return {"online": True, "desde": time.strftime("%H:%M", time.localtime(p["desde"])),
                    "jogando": sorted({m["mesa"] + (" (na sua mesa em grupo)" if m["de"] == "sua" else f" (grupo de {m['de']})" if m["de"] else "") for m in p["mesas"].values()})}
        u = ultimo_evento.get(pid)
    return {"online": False, "ultimo": u.get("h", "")[:16] if u else ""}


# ------------------------------------------------ consumo: quanto do plano do Claude cada um usou
# Cada mesa anota uma linha por resposta do Narrador em consumo.log, na pasta de dados dela. O "custo" é o que o Claude
# Code informa (em dólares da API): no plano ninguém paga isso, mas serve de medida para comparar uns com os outros.
CONSUMO_DIAS = 30
_consumo = {}                           # arquivo -> (tamanho, data, linhas dos últimos CONSUMO_DIAS dias)


def linhas_consumo(arq):
    try:
        st = arq.stat()
    except OSError:
        return []
    marca = (st.st_size, st.st_mtime)
    if _consumo.get(arq, (None,))[0] != marca:
        desde = time.strftime("%Y-%m-%d", time.localtime(time.time() - CONSUMO_DIAS * 86400))
        linhas = []
        try:
            for l in arq.read_text(encoding="utf-8").splitlines():
                try:
                    r = json.loads(l)
                    if r["h"] >= desde:
                        linhas.append((r["h"], float(r.get("custo") or 0), r.get("tipo") == "cena"))
                except (ValueError, KeyError, TypeError):
                    continue
        except OSError:
            return []
        _consumo[arq] = (marca, linhas)
    return _consumo[arq][1]


def consumo_de(pid):
    """{"hoje"/"semana"/"mes": [custo, narrações]} de um perfil, em todas as mesas, e por mesa na semana."""
    agora = time.time()
    hoje, semana = time.strftime("%Y-%m-%d"), time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(agora - 7 * 86400))
    c = {"hoje": [0.0, 0], "semana": [0.0, 0], "mes": [0.0, 0], "mesas": {}}
    for mesa in ORDEM:
        base = RPG / mesa if pid == DONO else PERFIS / pid / mesa
        for h, custo, cena in linhas_consumo(base / "consumo.log"):
            for faixa, vale in (("hoje", h >= hoje), ("semana", h >= semana), ("mes", True)):
                if vale:
                    c[faixa][0] += custo
                    c[faixa][1] += cena
            if h >= semana:
                c["mesas"][mesa] = c["mesas"].get(mesa, 0) + custo
    return c


def consumo_de_todos(estado):
    """Para o dono: a parte de cada um (em %) no que as mesas usaram hoje, em 7 e em 30 dias."""
    todos = {pid: consumo_de(pid) for pid in [DONO, *estado["perfis"]]}
    saida = {}
    for pid, c in todos.items():
        d = {}
        for faixa in ("hoje", "semana", "mes"):
            total = sum(x[faixa][0] for x in todos.values())
            d[faixa] = {"parte": round(100 * c[faixa][0] / total, 1) if total else 0, "narracoes": c[faixa][1]}
        d["mesas"] = [m for m, v in sorted(c["mesas"].items(), key=lambda kv: -kv[1]) if v > 0]
        saida[pid] = d
    return saida


def criar_perfil(nome, convite):
    """Um amigo entrou pelo link de convite e escolheu um nome. Devolve (id, segredo, erro)."""
    with trava:
        estado = ler_estado()
        if not convite or not secrets.compare_digest(str(convite), estado["chave_convite"]):
            return "", "", "Este link de convite não vale mais. Peça um novo ao dono da mesa."
        nome = re.sub(r"[\[\]\n\r:|<>\"'`/\\]", "", str(nome or "")).strip()[:30]
        if len(nome) < 2:
            return "", "", "Escreva o seu nome (pelo menos 2 letras)."
        if normalizar(nome) in (normalizar(p.get("nome")) for p in estado["perfis"].values()) or \
                normalizar(nome) in ("dono", "dono da mesa"):
            return "", "", ("Já existe um perfil com esse nome. Se é você, abra o menu pelo seu link pessoal "
                            "(o dono da mesa pode mandá-lo de novo). Se não, escolha outro nome.")
        base = re.sub(r"[^a-z0-9]+", "-", normalizar(nome)).strip("-")[:24] or "perfil"
        pid, n = base, 2
        while pid in estado["perfis"] or pid == DONO or (PERFIS / pid).exists():
            pid, n = f"{base}-{n}", n + 1
        segredo = secrets.token_urlsafe(18)
        estado["perfis"][pid] = {"nome": nome, "segredo": segredo, "criado": time.strftime("%Y-%m-%d %H:%M"),
                                 "visto": time.strftime("%Y-%m-%d %H:%M")}
        gravar_estado(estado)
    registrar(pid, "criado")
    return pid, segredo, ""


def remover_perfil(pid):
    """O dono tirou o acesso de um amigo: as mesas dele fecham e a pasta dele vai para Menu/dados/lixeira."""
    if pid == DONO:
        return "O perfil do dono não pode ser removido."
    for (p, m) in list(mesas_abertas):
        if p == pid:
            fechar_mesa(p, m, "perfil removido")
    with trava:
        estado = ler_estado()
        if estado["perfis"].pop(pid, None) is None:
            return "Perfil não encontrado."
        estado["rotas"] = {k: v for k, v in estado["rotas"].items() if not k.startswith(pid + "|")}
        gravar_estado(estado)
    pasta = PERFIS / pid
    if pasta.exists():
        LIXEIRA.mkdir(parents=True, exist_ok=True)
        shutil.move(str(pasta), str(LIXEIRA / f"{time.strftime('%Y-%m-%d_%H%M%S')}-{pid}"))
    return ""


def rota_de(pid, mesa):
    """O endereço da mesa de um perfil (/m/<rota>/): fixo, para os convites e os favoritos continuarem valendo."""
    with trava:
        estado = ler_estado()
        k = f"{pid}|{mesa}"
        if k not in estado["rotas"]:
            estado["rotas"][k] = secrets.token_urlsafe(9).replace("-", "x").replace("_", "y")
            gravar_estado(estado)
        return estado["rotas"][k]


def dono_da_rota(rota):
    for k, v in ler_estado()["rotas"].items():
        if secrets.compare_digest(v, rota):
            pid, _, mesa = k.partition("|")
            return pid, mesa
    return None, None


# ---------------------------------------------------------------- os jogos (pastas com uma mesa)

def _campo(texto, nome):
    m = re.search(rf'^{nome}\s*=\s*"([^"]*)"', texto, re.M)
    return m.group(1) if m else ""


def _cor(css, var, padrao):
    m = re.search(rf"--{var}\s*:\s*(#[0-9a-fA-F]{{3,8}})", css)
    return m.group(1) if m else padrao


def listar_mesas():
    saida = []
    for p in sorted(RPG.iterdir(), key=lambda p: (ORDEM.index(p.name) if p.name in ORDEM else 99, p.name)):
        if not (p / "ferramentas" / "interface.py").exists() or not (p / "ferramentas" / "sistema.py").exists():
            continue
        try:
            sis = (p / "ferramentas" / "sistema.py").read_text(encoding="utf-8")
        except OSError:
            continue
        try:
            css = (p / "ferramentas" / "sistema.css").read_text(encoding="utf-8")
        except OSError:
            css = ""
        porta = re.search(r"^PORTA\s*=\s*(\d+)", sis, re.M)
        ico = arquivo_icone(p.name)
        saida.append({"id": p.name, "icone": int(ico.stat().st_mtime) if ico.exists() else 0, "nome": _campo(sis, "NOME") or p.name,
                      "completo": _campo(sis, "NOME_COMPLETO") or _campo(sis, "NOME") or p.name,
                      "porta_propria": int(porta.group(1)) if porta else 0,
                      "cor": _cor(css, "sangue-vivo", "#a33"), "cor2": _cor(css, "ouro", "#c9a45c"),
                      "fundo": _cor(css, "painel", "#151515"), "fonte": (re.search(r'--titulo\s*:\s*([^;]+);', css)
                                                                      or [None, "Georgia, serif"])[1]})
    return saida


def arquivo_icone(mesa):
    """O mesmo ícone do atalho da área de trabalho."""
    return RPG / mesa / "ferramentas" / "icone.ico"


def icone_png(mesa):
    """A maior imagem do ícone da mesa, em PNG (b"" se não houver)."""
    if not mesa_por_id(mesa):
        return b""
    try:
        ico = arquivo_icone(mesa).read_bytes()
        entradas = [struct.unpack_from("<BBBBHHII", ico, 6 + 16 * i) for i in range(struct.unpack_from("<H", ico, 4)[0])]
        *_, tamanho, inicio = max(entradas, key=lambda e: e[0] or 256)        # 0 quer dizer 256
    except (OSError, struct.error, ValueError):
        return b""
    png = ico[inicio:inicio + tamanho]
    return png if png.startswith(b"\x89PNG") else b""


def mesa_por_id(mesa):
    return next((m for m in listar_mesas() if m["id"] == mesa), None)


# ---------------------------------------------------------------- abrir e fechar a mesa de um perfil

def _trabalho_windows():
    """Um "job" do Windows que fecha as mesas junto com o menu, até se o menu for encerrado à força."""
    if os.name != "nt":
        return None
    try:
        import ctypes
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.CreateJobObjectW.restype = wintypes.HANDLE
        k32.OpenProcess.restype = wintypes.HANDLE
        job = k32.CreateJobObjectW(None, None)

        class Basico(ctypes.Structure):
            _fields_ = [("a", ctypes.c_int64), ("b", ctypes.c_int64), ("LimitFlags", wintypes.DWORD),
                        ("c", ctypes.c_size_t), ("d", ctypes.c_size_t), ("e", wintypes.DWORD),
                        ("f", ctypes.c_size_t), ("g", wintypes.DWORD), ("h", wintypes.DWORD)]

        class Estendido(ctypes.Structure):
            _fields_ = [("Basico", Basico), ("io", ctypes.c_uint64 * 6), ("i", ctypes.c_size_t * 4)]
        info = Estendido()
        info.Basico.LimitFlags = 0x2000                       # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        if not k32.SetInformationJobObject(wintypes.HANDLE(job), 9, ctypes.byref(info), ctypes.sizeof(info)):
            return None
        return job, k32
    except Exception:
        return None


TRABALHO = None


def prender_ao_menu(proc):
    global TRABALHO
    if TRABALHO is None:
        TRABALHO = _trabalho_windows() or False
    if not TRABALHO:
        return
    try:
        from ctypes import wintypes
        job, k32 = TRABALHO
        h = k32.OpenProcess(0x0101, False, proc.pid)          # PROCESS_SET_QUOTA | PROCESS_TERMINATE
        if h:
            k32.AssignProcessToJobObject(wintypes.HANDLE(job), wintypes.HANDLE(h))
            k32.CloseHandle(wintypes.HANDLE(h))
    except Exception:
        pass


def porta_livre():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def responde(porta, timeout=1.0):
    try:
        c = http.client.HTTPConnection("127.0.0.1", porta, timeout=timeout)
        c.request("GET", "/api/modo")
        r = c.getresponse()
        d = json.loads(r.read() or b"{}")
        c.close()
        return d if r.status == 200 else None
    except (OSError, ValueError, http.client.HTTPException):
        return None


def ligar(link, alvo):
    """link vira um atalho para a pasta alvo (junção no Windows: não precisa ser administrador)."""
    if link.is_symlink() or link.exists():
        try:
            if link.resolve() == alvo.resolve():
                return
        except OSError:
            pass
        if link.is_dir() and not link.is_symlink() and not _e_juncao(link):
            link.rename(link.with_name(f"{link.name}.antigo-{time.strftime('%Y%m%d-%H%M%S')}"))   # nunca apaga
        else:
            os.rmdir(link) if os.name == "nt" else link.unlink()
    if os.name == "nt":
        import _winapi
        _winapi.CreateJunction(str(alvo), str(link))
    else:
        os.symlink(alvo, link, target_is_directory=True)


def _e_juncao(p):
    try:
        return bool(os.path.isjunction(p))
    except AttributeError:
        return False


def espelhar_arquivo(origem, destino):
    """destino passa a ter o conteúdo de origem (link físico, sem gastar espaço; se não der, cópia)."""
    try:
        if destino.exists() and os.path.samefile(origem, destino):
            return
    except OSError:
        pass
    destino.unlink(missing_ok=True)
    try:
        os.link(origem, destino)
    except OSError:
        shutil.copy2(origem, destino)


def preparar_pasta(pid, mesa):
    """A pasta de um convidado para uma mesa: campanha e fichas próprias; o programa, as regras e o CLAUDE.md
    são os da mesa (atalhos), para o Narrador achar tudo como numa mesa normal. Devolve a pasta."""
    raiz = RPG / mesa
    d = PERFIS / pid / mesa
    (d / "personagens").mkdir(parents=True, exist_ok=True)
    camp, modelo = d / "campanha", raiz / "modelos" / "campanha-em-branco"
    if not (camp / "cronica.md").exists() and modelo.exists():
        camp.mkdir(exist_ok=True)
        for item in modelo.iterdir():
            if item.name == "vozes.json":
                continue
            if item.is_dir():
                shutil.copytree(item, camp / item.name, dirs_exist_ok=True, ignore=shutil.ignore_patterns(".gitkeep"))
            elif not (camp / item.name).exists():
                shutil.copy2(item, camp / item.name)
    (camp / "sessoes").mkdir(parents=True, exist_ok=True)
    ficha = raiz / "personagens" / "ficha-modelo.md"
    if ficha.exists():
        shutil.copy2(ficha, d / "personagens" / "ficha-modelo.md")
    for nome in ("ferramentas", "modelos", ".claude"):
        if (raiz / nome).is_dir():
            ligar(d / nome, raiz / nome)
    shutil.copy2(raiz / "CLAUDE.md", d / "CLAUDE.md")          # sempre a versão atual das instruções do Narrador
    # regras: o livro e os resumos são os da mesa; as regras da casa (improvisos) são de cada perfil
    regras = d / "regras"
    if _e_juncao(regras) or regras.is_symlink():
        os.rmdir(regras) if os.name == "nt" else regras.unlink()
    regras.mkdir(exist_ok=True)
    for f in (raiz / "regras").glob("*"):
        if f.is_file() and f.name != "regras-da-casa.md":
            espelhar_arquivo(f, regras / f.name)
    casa = regras / "regras-da-casa.md"
    if not casa.exists():
        modelo_casa = raiz / "modelos" / "regras-da-casa.md"
        if modelo_casa.exists():
            shutil.copy2(modelo_casa, casa)
    # configuração do convidado: só o que é dele (senha e chave do anfitrião); a IA vem sempre da do dono
    cfg_arq = d / "config-interface.json"
    try:
        cfg = json.loads(cfg_arq.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        cfg = {"nova_conversa_ao_iniciar": True, "trilha_no_pc": False}
    if not cfg.get("chave_anfitriao"):
        cfg["chave_anfitriao"] = secrets.token_urlsafe(18)
    cfg_arq.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
    return d


def chave_da_mesa(pid, mesa):
    """A chave do anfitrião da mesa (o menu a manda nos pedidos do dono da mesa). Gera se não existir."""
    arq = (RPG / mesa / "ferramentas" / "config-interface.json") if pid == DONO else (PERFIS / pid / mesa / "config-interface.json")
    try:
        cfg = json.loads(arq.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        cfg = {}
    if not cfg.get("chave_anfitriao"):
        cfg["chave_anfitriao"] = secrets.token_urlsafe(18)
        arq.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
    return cfg["chave_anfitriao"]


def abrir_mesa(pid, mesa):
    """Abre (se ainda não estiver aberta) a mesa `mesa` do perfil `pid`. Devolve (rota, erro)."""
    info = mesa_por_id(mesa)
    if not info:
        return "", "Jogo não encontrado."
    k = (pid, mesa)
    while True:
        with trava:
            m = mesas_abertas.get(k)
            if m and m["proc"].poll() is None:
                return m["rota"], ""
            ev = abrindo.get(k)
            if not ev:
                ev = abrindo[k] = threading.Event()
                break
        ev.wait(60)
    try:
        return _abrir(pid, mesa, info)
    finally:
        with trava:
            abrindo.pop(k, None)
        ev.set()


def _abrir(pid, mesa, info):
    raiz = RPG / mesa
    if pid == DONO and info["porta_propria"] and responde(info["porta_propria"]):
        return "", (f"A mesa de {info['nome']} já está aberta pelo atalho dela. Feche aquela janela (ela usa as "
                    "mesmas campanhas) e tente de novo.")
    env = dict(os.environ, MESA_HUB="1", PYTHONIOENCODING="utf-8", PYTHONUTF8="1")
    env.pop("MESA_DADOS", None)
    env.pop("MESA_CONVIDADO", None)
    if pid != DONO:
        env.update(MESA_DADOS=str(preparar_pasta(pid, mesa)), MESA_CONVIDADO="1")
    chave = chave_da_mesa(pid, mesa)
    porta = porta_livre()
    env["MESA_PORTA"] = str(porta)
    log_dir = DADOS / "logs"
    log_dir.mkdir(parents=True, exist_ok=True)
    log = open(log_dir / f"{pid}-{mesa}.log", "ab")
    proc = subprocess.Popen([sys.executable, str(raiz / "ferramentas" / "interface.py"), "--sem-navegador"],
                            cwd=str(raiz), env=env, stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                            creationflags=FLAGS)
    log.close()
    prender_ao_menu(proc)
    inicio = time.time()
    while time.time() - inicio < 45:
        if proc.poll() is not None:
            return "", f"A mesa de {info['nome']} não abriu (veja Menu/dados/logs/{pid}-{mesa}.log)."
        if responde(porta, 0.5) is not None:
            break
        time.sleep(0.25)
    else:
        proc.kill()
        return "", f"A mesa de {info['nome']} demorou demais para abrir."
    rota = rota_de(pid, mesa)
    with trava:
        mesas_abertas[(pid, mesa)] = {"proc": proc, "porta": porta, "chave": chave, "rota": rota, "desde": time.time()}
    print(f"  Aberta: {info['nome']} ({nome_do_perfil(pid)})")
    registrar(pid, "abriu", mesa)
    return rota, ""


def fechar_mesa(pid, mesa, motivo=""):
    with trava:
        m = mesas_abertas.pop((pid, mesa), None)
    if not m:
        return
    registrar(pid, "fechou", mesa, motivo=motivo)
    if m["proc"].poll() is None:
        m["proc"].kill()
        try:
            m["proc"].wait(5)
        except subprocess.TimeoutExpired:
            pass
    if pid == DONO:                      # a música do PC (o tocador roda à parte) para junto
        try:
            subprocess.run([sys.executable, str(RPG / mesa / "ferramentas" / "trilha.py"), "--fechar"],
                           cwd=str(RPG / mesa), capture_output=True, timeout=10, creationflags=FLAGS,
                           env={k: v for k, v in os.environ.items() if k not in ("MESA_DADOS", "MESA_CONVIDADO")})
        except (OSError, subprocess.SubprocessError):
            pass
    print(f"  Fechada: {mesa} ({nome_do_perfil(pid)})")


# ---------------------------------------------------------------- o dono vê as mesas dos amigos e encerra a sessão

AUTO_PADRAO = 3                # horas parada até o menu encerrar sozinho a sessão de um amigo (0 = nunca)
fechar_quando_encerrar = set() # (perfil, mesa): fecha a mesa quando o Narrador terminar o fim da sessão


def _pedir_mesa(m, metodo, caminho, corpo=None, timeout=1.5):
    try:
        c = http.client.HTTPConnection("127.0.0.1", m["porta"], timeout=timeout)
        dados = json.dumps(corpo or {}).encode() if metodo == "POST" else None
        c.request(metodo, caminho, body=dados, headers={"X-Chave": m["chave"], "X-Menu": "1",
                                                        "Content-Type": "application/json"})
        r = c.getresponse()
        d = json.loads(r.read() or b"{}")
        c.close()
        return r.status, d
    except (OSError, ValueError, http.client.HTTPException):
        return 0, {}


def status_mesa(pid, mesa):
    """{"online", "narrando", "atividade", "pendente", "encerrando", "grupo"} da mesa aberta, ou None."""
    m = mesa_viva(pid, mesa)
    if not m:
        return None
    st, d = _pedir_mesa(m, "GET", "/api/modo", timeout=0.8)
    s = d.get("status") if st == 200 else None
    if isinstance(s, dict):
        s["parada_seg"] = int(time.time() - max(s.get("atividade") or 0, m["desde"]))
    return s


def encerrar_sessao_de(pid, mesa, fechar=False, motivo=""):
    """O Narrador da mesa faz o fim da sessão (resumo, experiência, gancho). fechar: fecha a mesa depois.
    Devolve (situação, erro): "encerrando", "nada" (não havia sessão em andamento) ou "fechada"."""
    m = mesa_viva(pid, mesa)
    if not m:
        return "", "Esta mesa não está aberta."
    st, d = _pedir_mesa(m, "POST", "/api/menu-encerrar", timeout=5)
    if st != 200:
        return "", d.get("erro") or "A mesa não respondeu."
    if d.get("situacao") == "nada" and fechar:
        fechar_mesa(pid, mesa, motivo or "pelo anfitrião (não havia sessão em andamento)")
        return "fechada", ""
    if d.get("situacao") == "encerrando":
        registrar(pid, "encerrou", mesa, motivo=motivo or "pelo anfitrião")
    if fechar:
        with trava:
            fechar_quando_encerrar.add((pid, mesa))
    return d.get("situacao", ""), ""


def vigiar_mesas():
    """A cada minuto: fecha as mesas cujo fim de sessão (pedido pelo menu) terminou e encerra sozinho a sessão
    de quem deixou a mesa parada por horas (só a dos amigos: as mesas do dono, ele mesmo fecha)."""
    while True:
        time.sleep(20)
        try:
            conferir_presenca()
            horas = ler_estado().get("auto_encerrar_horas", AUTO_PADRAO)
            for pid, mesa in list(mesas_abertas):
                s = status_mesa(pid, mesa)
                if s is None:
                    if not mesa_viva(pid, mesa):
                        fechar_quando_encerrar.discard((pid, mesa))
                    continue
                if (pid, mesa) in fechar_quando_encerrar:
                    if not s["encerrando"] and not s["narrando"]:
                        fechar_quando_encerrar.discard((pid, mesa))
                        fechar_mesa(pid, mesa, "depois do fim da sessão")
                        print(f"  Sessão encerrada pelo menu: {mesa} ({nome_do_perfil(pid)})")
                    continue
                if pid != DONO and horas and s["parada_seg"] >= horas * 3600 and not s["narrando"] \
                        and not s["encerrando"]:
                    print(f"  {mesa} de {nome_do_perfil(pid)} parada há {horas} h: encerrando a sessão e fechando")
                    encerrar_sessao_de(pid, mesa, fechar=True, motivo=f"sozinho: a mesa ficou parada {horas} h")
        except Exception as e:                    # o vigia nunca para
            print("Aviso (vigia das mesas):", e)



def fechar_tudo():
    conferir_presenca(todos=True, motivo="o menu foi fechado no PC")
    for pid, mesa in list(mesas_abertas):
        fechar_mesa(pid, mesa, "o menu foi fechado no PC")
    tunel["fechando"] = True
    p = tunel.get("proc")
    if p and p.poll() is None:
        p.kill()


def mesa_viva(pid, mesa):
    with trava:
        m = mesas_abertas.get((pid, mesa))
        if m and m["proc"].poll() is not None:
            mesas_abertas.pop((pid, mesa), None)      # caiu, ou fechou sozinha depois do fim da sessão (sai com 0)
            registrar(pid, "fechou", mesa, motivo="depois do fim da sessão" if m["proc"].returncode == 0 else "parou sozinha")
            return None
        return m


# ---------------------------------------------------------------- link público (túnel rápido do Cloudflare)

def achar_cloudflared():
    exe = shutil.which("cloudflared")
    if exe:
        return exe
    for base in (os.environ.get("ProgramFiles(x86)", ""), os.environ.get("ProgramFiles", "")):
        c = pathlib.Path(base) / "cloudflared" / "cloudflared.exe"
        if base and c.exists():
            return str(c)
    pacotes = pathlib.Path(os.environ.get("LOCALAPPDATA", "")) / "Microsoft" / "WinGet" / "Packages"
    if os.environ.get("LOCALAPPDATA") and pacotes.exists():
        for c in pacotes.glob("Cloudflare.cloudflared*/cloudflared*.exe"):
            return str(c)
    return ""


def endereco_existe(host):
    try:
        req = urllib.request.Request(f"https://cloudflare-dns.com/dns-query?name={host}&type=A",
                                     headers={"Accept": "application/dns-json"})
        with urllib.request.urlopen(req, timeout=6) as r:
            d = json.loads(r.read().decode("utf-8"))
        return d.get("Status") == 0 and bool(d.get("Answer"))
    except Exception:
        pass
    try:
        socket.getaddrinfo(host, 443)
        return True
    except OSError:
        return False


TUNEL_FIXO = DADOS / "tunel-fixo.json"     # {"nome", "host"}: túnel nomeado do Cloudflare (endereço que não muda)


TENTATIVAS_FIXO = 5                        # quedas seguidas, com internet, antes de apelar para o link rápido


def tem_internet():
    """O PC alcança a Cloudflare? (logo que o Windows liga, a rede demora um pouco)"""
    for host, porta in (("1.1.1.1", 443), ("1.0.0.1", 443)):
        try:
            socket.create_connection((host, porta), 3).close()
            return True
        except OSError:
            pass
    return False


def abrir_tunel_fixo(exe, tentativa=1):
    """Túnel nomeado (ex.: rpg.seudominio.com): o link de convite e os links pessoais não mudam ao reabrir o menu.
    Devolve False se não estiver configurado (aí vale o link rápido do trycloudflare)."""
    try:
        cfg = json.loads(TUNEL_FIXO.read_text(encoding="utf-8"))
        nome, host = str(cfg["nome"]), str(cfg["host"])
    except (OSError, ValueError, KeyError, TypeError):
        return False
    proc = subprocess.Popen([exe, "tunnel", "--no-autoupdate", "run", "--url", f"http://127.0.0.1:{PORTA}", nome],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                            creationflags=FLAGS)
    tunel.update(proc=proc, estado="espera", url="")
    url = f"https://{host}"

    def ler():
        no_ar = False
        for linha in proc.stderr:
            if not no_ar and b"Registered tunnel connection" in linha:
                no_ar = True
                tunel.update(url=url, estado="ok")
                print(f"  Link público no ar (fixo): {url}")
        if tunel.get("proc") is proc and not tunel.get("fechando"):   # caiu: espera a internet e tenta de novo
            tunel.update(url="", estado="espera")
            n = 1 if no_ar else tentativa + 1
            if not tem_internet():
                print("  Sem internet: o link fixo abre assim que ela voltar.")
                n = 1
                while not tem_internet():
                    if tunel.get("fechando"):
                        return
                    time.sleep(5)
            if n <= TENTATIVAS_FIXO:
                time.sleep(3 * n)
                if tunel.get("proc") is proc and not tunel.get("fechando") and abrir_tunel_fixo(exe, n):
                    return
            if tunel.get("fechando"):
                return
            print("  O túnel fixo fechou; abrindo o link rápido (trycloudflare).")
            tunel.update(url="", estado="espera")
            abrir_tunel(rapido=True)
    threading.Thread(target=ler, daemon=True).start()
    return True


def abrir_tunel(rapido=False):
    exe = achar_cloudflared()
    if not exe:
        tunel.update(estado="sem-cloudflared", url="")
        return
    if not rapido and abrir_tunel_fixo(exe):
        return
    proc = subprocess.Popen([exe, "tunnel", "--no-autoupdate", "--url", f"http://127.0.0.1:{PORTA}"],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
                            creationflags=FLAGS)
    tunel.update(proc=proc, estado="espera", url="")

    def ler():
        achou = False
        for linha in proc.stderr:
            m = re.search(rb"https://[-a-z0-9]+\.trycloudflare\.com", linha)
            if m and not achou:
                achou = True
                threading.Thread(target=esperar_no_ar, args=(proc, m.group(0).decode()), daemon=True).start()
        if tunel.get("proc") is proc:
            tunel.update(url="", estado="erro: o link público fechou (feche e abra o menu de novo)")
    threading.Thread(target=ler, daemon=True).start()


def esperar_no_ar(proc, url, limite=600):
    host = urllib.parse.urlsplit(url).hostname
    inicio = time.time()
    while tunel.get("proc") is proc and proc.poll() is None and time.time() - inicio < limite:
        if endereco_existe(host):
            break
        time.sleep(4)
    if tunel.get("proc") is proc and proc.poll() is None:
        tunel.update(url=url, estado="ok")
        print(f"  Link público no ar: {url}")


def instalar_tunel():
    if tunel.get("estado") == "instalando":
        return
    tunel["estado"] = "instalando"

    def rodar():
        try:
            subprocess.run(["winget", "install", "--id", "Cloudflare.cloudflared", "-e", "--silent",
                            "--accept-source-agreements", "--accept-package-agreements"],
                           capture_output=True, creationflags=FLAGS, timeout=600)
        except (OSError, subprocess.SubprocessError):
            pass
        if achar_cloudflared():
            abrir_tunel()
        else:
            tunel["estado"] = "erro: não consegui instalar sozinho. No PowerShell: winget install Cloudflare.cloudflared"
    threading.Thread(target=rodar, daemon=True).start()


# ---------------------------------------------------------------- a versão do Narrador
# As mesas pedem "sonnet" ao Claude Code deste PC, e é ele que decide qual Sonnet é esse. Um Sonnet mais novo chega
# numa versão nova do programa. O menu procura essa versão, avisa o dono, e a troca vale para todas as mesas.
VERSAO_URL = "https://registry.npmjs.org/@anthropic-ai/claude-code/latest"
PROCURAR_SEG = 6 * 3600                    # de quanto em quanto tempo procura versão nova
ADIAR_SEG = 7 * 86400                      # "Agora não": quanto tempo fica sem avisar
narrador = {"versao": "", "nova": "", "modelo": "", "estado": "", "texto": ""}   # estado: "", trocando, ok, erro


def achar_claude():
    exe = shutil.which("claude")
    oficial = pathlib.Path.home() / ".local/bin/claude.exe"
    return exe or (str(oficial) if oficial.exists() else "")


def rodar_claude(args, entrada="", limite=60):
    DADOS.mkdir(parents=True, exist_ok=True)
    r = subprocess.run([achar_claude() or "claude", *args], input=entrada, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=limite, creationflags=FLAGS, cwd=str(DADOS))
    return r.stdout if r.returncode == 0 else ""


def _versao(texto):
    m = re.search(r"\d+\.\d+\.\d+", str(texto or ""))
    return m.group(0) if m else ""


def _mais_nova(a, b):
    """A versão a é mais nova que a b? (compara número por número: 2.1.10 é mais nova que 2.1.9)"""
    return bool(a and b) and tuple(map(int, a.split("."))) > tuple(map(int, b.split(".")))


def versao_instalada():
    try:
        return _versao(rodar_claude(["--version"], limite=30))
    except (OSError, subprocess.SubprocessError):
        return ""


def versao_publicada():
    try:
        with urllib.request.urlopen(VERSAO_URL, timeout=15) as r:
            return _versao(json.loads(r.read(200_000)).get("version"))
    except (OSError, ValueError, AttributeError):
        return ""


def nome_do_modelo(codigo):
    """claude-sonnet-5-6 -> Sonnet 5.6"""
    m = re.match(r"claude-([a-z]+)-(\d+)(?:-(\d{1,2}))?(?!\d)", str(codigo or ""))
    return f"{m.group(1).capitalize()} {m.group(2)}" + (f".{m.group(3)}" if m.group(3) else "") if m else ""


def perguntar_modelo():
    """Qual modelo atende por "sonnet" agora: uma pergunta mínima, porque o programa não informa isso de outro jeito."""
    try:
        r = json.loads(rodar_claude(["-p", "--output-format", "json", "--model", "sonnet", "--tools", "",
                                     "--no-session-persistence"], "Responda só: ok", 90))
        r = r[-1] if isinstance(r, list) else r
        nomes = [nome_do_modelo(k) for k in (r.get("modelUsage") or {}) if "sonnet" in k]
        return nomes[0] if nomes and not r.get("is_error") else ""
    except (OSError, ValueError, AttributeError, subprocess.SubprocessError):
        return ""


def conferir_narrador():
    """Atualiza a versão instalada, a publicada e o modelo. Devolve False se não conseguiu consultar a internet."""
    versao = versao_instalada()
    if not versao:
        return False
    guardado = ler_estado().get("narrador") or {}
    modelo = guardado.get("modelo", "") if guardado.get("versao") == versao else ""
    if not modelo:                              # só pergunta uma vez por versão
        modelo = perguntar_modelo()
        if modelo:
            with trava:
                e = ler_estado()
                e["narrador"] = dict(e.get("narrador") or {}, versao=versao, modelo=modelo)
                gravar_estado(e)
    publicada = versao_publicada()
    narrador.update(versao=versao, modelo=modelo)
    if publicada:
        narrador["nova"] = publicada if _mais_nova(publicada, versao) else ""
    return bool(publicada)


def vigiar_narrador():
    while True:
        certo = False
        if narrador["estado"] != "trocando":
            try:
                certo = conferir_narrador()
            except Exception as e:              # nunca derruba o vigia (nem o menu)
                print(f"  Não consegui conferir a versão do Narrador: {e}")
        time.sleep(PROCURAR_SEG if certo else 600)


def aviso_narrador():
    """O que o menu mostra ao dono."""
    adiado = float((ler_estado().get("narrador") or {}).get("adiado_ate") or 0)
    return {"modelo": narrador["modelo"], "nova": narrador["nova"] if time.time() >= adiado else "",
            "estado": narrador["estado"], "texto": narrador["texto"]}


def trocar_narrador():
    """O dono mandou trocar: atualiza o Claude Code deste PC. Devolve o erro (ou "") na hora; a troca segue sozinha."""
    for (pid, mesa) in list(mesas_abertas):     # trocar o programa no meio de uma narração poderia cortá-la
        if (status_mesa(pid, mesa) or {}).get("narrando"):
            return f"O Narrador está escrevendo agora em {mesa}. Espere ele terminar e tente de novo."
    with trava:
        if narrador["estado"] == "trocando":
            return ""
        narrador.update(estado="trocando", texto="")
    threading.Thread(target=_trocar_narrador, daemon=True).start()
    return ""


def _trocar_narrador():
    antes, modelo_antes = narrador["versao"], narrador["modelo"]
    try:
        rodar_claude(["update"], limite=600)
        conferir_narrador()
        depois, modelo = narrador["versao"], narrador["modelo"]
        if not _mais_nova(depois, antes):
            narrador.update(estado="erro", texto="A troca não funcionou. O Narrador continua na versão de antes, e as mesas "
                                                 "funcionam normalmente. Tente de novo mais tarde.")
        elif not modelo:
            narrador.update(estado="ok", texto="Programa atualizado, mas não consegui confirmar qual modelo está narrando.")
        elif modelo_antes and modelo != modelo_antes:
            narrador.update(estado="ok", texto=f"Pronto: o Narrador passou do {modelo_antes} para o {modelo}, em todas as "
                                               "mesas que usam o Sonnet, inclusive as dos convidados.")
        else:
            narrador.update(estado="ok", texto=f"Programa atualizado. O Narrador continua sendo o {modelo}: "
                                               "esta versão não trouxe um Sonnet mais novo.")
    except Exception as e:
        print(f"  A troca de versão do Narrador falhou: {e}")
        narrador.update(estado="erro", texto="A troca não funcionou. Tente de novo mais tarde.")


def base_publica():
    return tunel["url"] if tunel.get("estado") == "ok" else ""


def link_pessoal(pid, estado=None, base=None):
    base = base_publica() if base is None else base
    seg = segredo_do_perfil(pid, estado or ler_estado())
    return f"{base}/?perfil={seg}" if base and seg else ""


# ---------------------------------------------------------------- servidor

def pagina_simples(titulo, texto):
    return (f'<!DOCTYPE html><html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" '
            f'content="width=device-width, initial-scale=1"><title>{titulo}</title><style>body{{background:#0d0d10;'
            f'color:#e6e1d6;font:17px/1.5 Georgia,serif;display:grid;place-items:center;min-height:100vh;margin:0;'
            f'padding:20px;box-sizing:border-box}}main{{max-width:520px}}h1{{font-weight:500;letter-spacing:.06em}}'
            f'a{{color:#d8b56a}}</style></head><body><main><h1>{titulo}</h1><p>{texto}</p></main></body></html>'
            ).encode("utf-8")


class Menu(BaseHTTPRequestHandler):
    server_version = "MenuRPG"

    def log_message(self, *a):
        pass

    # ------------------------------------------------ respostas
    def responder(self, codigo, corpo, tipo="application/json; charset=utf-8", cabecalhos=()):
        dados = corpo if isinstance(corpo, bytes) else json.dumps(corpo, ensure_ascii=False).encode("utf-8")
        self.send_response(codigo)
        self.send_header("Content-Type", tipo)
        self.send_header("Content-Length", str(len(dados)))
        if not any(k == "Cache-Control" for k, _ in cabecalhos):
            self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")       # os links pessoais têm o segredo na URL
        for k, v in cabecalhos:
            self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(dados)

    def redirecionar(self, para, cabecalhos=()):
        self.send_response(302)
        self.send_header("Location", para)
        self.send_header("Content-Length", "0")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        for k, v in cabecalhos:
            self.send_header(k, v)
        self.end_headers()

    # ------------------------------------------------ quem está pedindo
    def remoto(self):
        return self.client_address[0] not in ("127.0.0.1", "::1") or bool(
            self.headers.get("Cf-Connecting-Ip") or self.headers.get("Cf-Ray"))

    def cookie(self, nome):
        for parte in (self.headers.get("Cookie") or "").split(";"):
            k, _, v = parte.strip().partition("=")
            if k == nome:
                return urllib.parse.unquote(v)
        return ""

    def perfil(self, estado=None):
        """O perfil de quem pede: no próprio PC, o dono; de fora, o do cookie (link pessoal ou convite)."""
        if not self.remoto():
            return DONO
        return perfil_do_segredo(self.cookie("rpg_perfil"), estado or ler_estado())

    def cookie_perfil(self, segredo):
        seguro = "; Secure" if self.headers.get("Cf-Ray") or "https" in (self.headers.get("Cf-Visitor") or "") else ""
        return ("Set-Cookie", f"rpg_perfil={urllib.parse.quote(segredo)}; Path=/; Max-Age=31536000; HttpOnly; "
                              f"SameSite=Lax{seguro}")

    def ler_corpo(self, limite=MAX_CORPO):
        n = int(self.headers.get("Content-Length") or 0)
        if n > limite:
            raise ValueError("corpo grande demais")
        return self.rfile.read(n) if n else b""

    # ------------------------------------------------ rotas
    def do_GET(self):
        self.tratar()

    def do_HEAD(self):
        self.tratar()

    def do_POST(self):
        self.tratar()

    def tratar(self):
        u = urllib.parse.urlsplit(self.path)
        try:
            if u.path.startswith("/m/"):
                self.para_mesa(u)
            elif u.path.startswith("/hub/api/"):
                self.api(u)
            elif u.path in ("/", "/index.html"):
                self.inicio(u)
            elif re.fullmatch(r"/icone/\w+\.png", u.path):       # a imagem do cartão de cada jogo
                png = icone_png(u.path[len("/icone/"):-4])
                if png:                                     # a data vai no endereço: pode ficar guardada no aparelho
                    self.responder(200, png, "image/png", [("Cache-Control", "public, max-age=2592000")])
                else:
                    self.responder(404, {"erro": "sem ícone"})
            elif u.path == "/favicon.ico":
                ico = AQUI / "icone.ico"
                if not ico.exists():
                    ico = next((RPG / m["id"] / "ferramentas" / "icone.ico" for m in listar_mesas()
                                if (RPG / m["id"] / "ferramentas" / "icone.ico").exists()), None)
                if ico:
                    self.responder(200, ico.read_bytes(), "image/x-icon")
                else:
                    self.responder(404, {"erro": "sem ícone"})
            else:
                self.responder(404, {"erro": "não encontrado"})
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass

    def inicio(self, u):
        q = dict(urllib.parse.parse_qsl(u.query))
        estado = ler_estado()
        if q.get("perfil"):                               # link pessoal: guarda o perfil neste aparelho
            pid = perfil_do_segredo(q["perfil"], estado)
            if not pid:
                self.responder(403, pagina_simples("Link inválido", "Este link pessoal não vale mais. "
                                                   "Peça um novo ao dono da mesa."), "text/html; charset=utf-8")
                return
            self.redirecionar("/", [self.cookie_perfil(q["perfil"])])
            return
        pid = self.perfil(estado)
        if not pid and not q.get("convite"):
            self.responder(401, pagina_simples("Mesas de RPG", "Para entrar, abra o <b>link de convite</b> que o dono "
                                               "da mesa mandou (ou o seu link pessoal)."), "text/html; charset=utf-8")
            return
        html = PAGINA.read_text(encoding="utf-8")
        ico = AQUI / "icone.ico"
        if ico.exists():             # a data do arquivo no endereço: ícone trocado aparece na aba, sem o antigo guardado
            html = html.replace('href="/favicon.ico"', f'href="/favicon.ico?v={int(ico.stat().st_mtime)}"', 1)
        self.responder(200, html.encode("utf-8"), "text/html; charset=utf-8")

    def api(self, u):
        caminho = u.path[len("/hub/api"):]
        estado = ler_estado()
        pid = self.perfil(estado)
        if self.command == "POST":
            if self.headers.get("X-Menu") != "1":       # só a página do menu manda: outro site não dá ordens
                self.responder(403, {"erro": "pedido recusado"})
                return
            try:
                corpo = json.loads(self.ler_corpo(200_000) or b"{}")
                corpo = corpo if isinstance(corpo, dict) else {}
            except ValueError:
                corpo = {}
            if caminho == "/perfil":
                novo, segredo, erro = criar_perfil(corpo.get("nome"), corpo.get("convite"))
                if erro:
                    self.responder(400, {"erro": erro})
                else:
                    print(f"  Perfil novo: {corpo.get('nome')}")
                    self.responder(200, {"ok": True}, cabecalhos=[self.cookie_perfil(segredo)])
                return
            if not pid:
                self.responder(401, {"erro": "Abra o menu pelo seu link pessoal."})
                return
            self.api_post(caminho, corpo, pid, estado)
            return
        if caminho == "/acessos":
            if pid != DONO:
                self.responder(403, {"erro": "Só o dono da mesa vê o histórico."})
                return
            q = dict(urllib.parse.parse_qsl(u.query))
            alvo = str(q.get("perfil") or "")
            if alvo not in estado["perfis"]:
                self.responder(404, {"erro": "Perfil não encontrado."})
                return
            conferir_presenca()
            self.responder(200, {"nome": estado["perfis"][alvo].get("nome", alvo), "criado": estado["perfis"][alvo].get("criado", ""),
                                 "presenca": resumo_presenca(alvo), "eventos": ler_acessos(alvo)[-3000:][::-1]})
            return
        if caminho == "/estado":
            if not pid:
                q = dict(urllib.parse.parse_qsl(u.query))
                valido = bool(q.get("convite")) and secrets.compare_digest(q["convite"], estado["chave_convite"])
                self.responder(200, {"perfil": None, "convite_valido": valido})
                return
            self.responder(200, self.estado_para(pid, estado))
            return
        self.responder(404, {"erro": "não encontrado"})

    def estado_para(self, pid, estado):
        tocar(pid)
        if pid != DONO:
            p = estado["perfis"].get(pid)
            if p and p.get("visto", "")[:16] != time.strftime("%Y-%m-%d %H:%M"):
                with trava:
                    e2 = ler_estado()
                    if pid in e2["perfis"]:
                        e2["perfis"][pid]["visto"] = time.strftime("%Y-%m-%d %H:%M")
                        gravar_estado(e2)
        jogos = []
        for m in listar_mesas():
            aberta = mesa_viva(pid, m["id"])
            modo = responde(aberta["porta"], 0.8) if aberta else None
            jogos.append(dict(m, aberta=bool(aberta), grupo=bool(modo and modo.get("grupo")),
                              rota=aberta["rota"] if aberta else ""))
        r = {"perfil": {"id": pid, "nome": nome_do_perfil(pid, estado), "dono": pid == DONO},
             "jogos": jogos, "no_pc": not self.remoto(),
             "tunel": {"estado": tunel.get("estado", ""), "url": base_publica()},
             "link_pessoal": link_pessoal(pid, estado)}
        if pid == DONO:
            base = base_publica()
            r["convite"] = f"{base}/?convite={estado['chave_convite']}" if base else ""
            r["perfis"] = []
            consumo = consumo_de_todos(estado)
            r["consumo_dono"] = consumo[DONO]
            for k, p in sorted(estado["perfis"].items(), key=lambda kv: normalizar(kv[1].get("nome"))):
                abertas = [mesa for (q, mesa) in list(mesas_abertas) if q == k and mesa_viva(q, mesa)]
                mesas = []
                visto = p.get("visto", "")
                for mesa in abertas:
                    s = status_mesa(k, mesa) or {}
                    if s.get("online"):
                        visto = time.strftime("%Y-%m-%d %H:%M")      # com a mesa aberta no aparelho agora
                    mesas.append({"id": mesa, "online": bool(s.get("online")), "narrando": bool(s.get("narrando")),
                                  "parada_min": (s.get("parada_seg") or 0) // 60, "pendente": bool(s.get("pendente")),
                                  "encerrando": bool(s.get("encerrando")) or (k, mesa) in fechar_quando_encerrar,
                                  "grupo": bool(s.get("grupo")), "online_n": len(s.get("online") or [])})
                r["perfis"].append({"id": k, "nome": p.get("nome", k), "visto": visto, "presenca": resumo_presenca(k),
                                    "link": link_pessoal(k, estado, base), "abertas": abertas, "mesas": mesas,
                                    "consumo": consumo.get(k)})
            r["narrador"] = aviso_narrador()
            r["auto_encerrar_horas"] = estado.get("auto_encerrar_horas", AUTO_PADRAO)
        return r

    def api_post(self, caminho, corpo, pid, estado):
        if caminho == "/abrir":
            rota, erro = abrir_mesa(pid, str(corpo.get("mesa") or ""))
            self.responder(400 if erro else 200, {"erro": erro} if erro else {"ok": True, "url": f"/m/{rota}/"})
        elif caminho == "/fechar":
            fechar_mesa(pid, str(corpo.get("mesa") or ""), "por ele mesmo")
            self.responder(200, {"ok": True})
        elif pid != DONO:
            self.responder(403, {"erro": "Só o dono da mesa pode fazer isso."})
        elif caminho == "/fechar-de":                   # o dono fecha a mesa de um convidado (libera o PC)
            fechar_mesa(str(corpo.get("perfil") or ""), str(corpo.get("mesa") or ""), "pelo anfitrião")
            self.responder(200, {"ok": True})
        elif caminho == "/encerrar-de":                 # o dono encerra a sessão de um amigo (resumo, XP, gancho)
            situacao, erro = encerrar_sessao_de(str(corpo.get("perfil") or ""), str(corpo.get("mesa") or ""),
                                                bool(corpo.get("fechar")))
            self.responder(400 if erro else 200, {"erro": erro} if erro else {"ok": True, "situacao": situacao})
        elif caminho == "/auto-encerrar":
            try:
                horas = max(0, min(24, int(corpo.get("horas", AUTO_PADRAO))))
            except (TypeError, ValueError):
                horas = AUTO_PADRAO
            with trava:
                e = ler_estado()
                e["auto_encerrar_horas"] = horas
                gravar_estado(e)
            self.responder(200, {"ok": True, "horas": horas})
        elif caminho == "/trocar-narrador":
            erro = trocar_narrador()
            self.responder(400 if erro else 200, {"erro": erro} if erro else {"ok": True})
        elif caminho == "/narrador-depois":             # "Agora não" / "Ok": some com o aviso
            if narrador["estado"] in ("ok", "erro"):
                narrador.update(estado="", texto="")
            else:
                with trava:
                    e = ler_estado()
                    e["narrador"] = dict(e.get("narrador") or {}, adiado_ate=time.time() + ADIAR_SEG)
                    gravar_estado(e)
            self.responder(200, {"ok": True})
        elif caminho == "/novo-convite":
            with trava:
                e = ler_estado()
                e["chave_convite"] = secrets.token_urlsafe(18)
                gravar_estado(e)
            self.responder(200, {"ok": True})
        elif caminho == "/novo-link":                   # troca o link pessoal de um convidado (o antigo para)
            with trava:
                e = ler_estado()
                alvo = e["perfis"].get(str(corpo.get("perfil") or ""))
                if alvo:
                    alvo["segredo"] = secrets.token_urlsafe(18)
                    gravar_estado(e)
            self.responder(200 if alvo else 400, {"ok": True} if alvo else {"erro": "Perfil não encontrado."})
        elif caminho == "/remover-perfil":
            erro = remover_perfil(str(corpo.get("perfil") or ""))
            self.responder(400 if erro else 200, {"erro": erro} if erro else {"ok": True})
        elif caminho == "/instalar-tunel":
            instalar_tunel()
            self.responder(200, {"ok": True})
        else:
            self.responder(404, {"erro": "não encontrado"})

    # ------------------------------------------------ a página e a API de uma mesa: /m/<rota>/...
    def para_mesa(self, u):
        m = re.fullmatch(r"/m/([A-Za-z0-9]{6,40})(/.*)?", u.path)
        if not m:
            self.responder(404, {"erro": "não encontrado"})
            return
        rota, resto = m.group(1), m.group(2)
        if resto is None:                                 # /m/abc -> /m/abc/ (a página usa endereços relativos)
            self.redirecionar(f"/m/{rota}/" + (f"?{u.query}" if u.query else ""))
            return
        dono_pid, mesa = dono_da_rota(rota)
        if not dono_pid:
            self.responder(404, pagina_simples("Mesa não encontrada", "Este link de mesa não existe mais."),
                           "text/html; charset=utf-8")
            return
        quem = self.perfil()
        tocar(quem, mesa, dono_pid)
        aberta = mesa_viva(dono_pid, mesa)
        if not aberta and quem == dono_pid:              # o anfitrião voltou por um favorito: abre de novo
            _, erro = abrir_mesa(dono_pid, mesa)
            if erro:
                self.responder(503, pagina_simples("Mesa fechada", erro), "text/html; charset=utf-8")
                return
            aberta = mesa_viva(dono_pid, mesa)
        if not aberta:
            if resto.startswith("/api/"):
                self.responder(503, {"erro": "A mesa está fechada. Peça ao anfitrião para abri-la no menu."})
            else:
                self.responder(503, pagina_simples("Mesa fechada", "O anfitrião ainda não abriu esta mesa (ou já a "
                                                   "fechou). Peça a ele para abrir o jogo no menu e recarregue a página."),
                               "text/html; charset=utf-8")
            return
        self.repassar(aberta, resto + (f"?{u.query}" if u.query else ""), quem == dono_pid, dono_pid)

    def repassar(self, aberta, caminho, e_anfitriao, dono_pid):
        try:
            corpo = self.ler_corpo()
        except ValueError:
            self.responder(413, {"erro": "Arquivo grande demais."})
            return
        tira = {"host", "connection", "keep-alive", "proxy-connection", "transfer-encoding", "upgrade", "cookie",
                "x-remoto", "x-publico", "x-tunel", "x-link-pessoal", "content-length"}
        cab = {k: v for k, v in self.headers.items() if k.lower() not in tira}
        if e_anfitriao:
            cab["X-Chave"] = aberta["chave"]          # o anfitrião é reconhecido pelo menu, em qualquer aparelho
        if self.remoto():
            cab["X-Remoto"] = "1"
        base = base_publica()
        cab["X-Publico"] = f"{base}/m/{aberta['rota']}/" if base else ""
        cab["X-Tunel"] = tunel.get("estado", "")
        cab["X-Link-Pessoal"] = link_pessoal(dono_pid) if e_anfitriao else ""
        cab["Content-Length"] = str(len(corpo))
        conn = http.client.HTTPConnection("127.0.0.1", aberta["porta"], timeout=1800)
        try:
            conn.request(self.command, caminho, body=corpo if self.command == "POST" else None, headers=cab)
            r = conn.getresponse()
        except (OSError, http.client.HTTPException):
            conn.close()
            self.responder(502, {"erro": "A mesa não respondeu (ela pode ter fechado). Volte ao menu e abra de novo."})
            return
        try:
            self.send_response(r.status, r.reason)
            tamanho = None
            for k, v in r.getheaders():
                kl = k.lower()
                if kl in ("connection", "keep-alive", "transfer-encoding", "server", "date"):
                    continue
                if kl == "content-length":
                    tamanho = int(v)
                self.send_header(k, v)
            if tamanho is None:
                self.send_header("Connection", "close")
                self.close_connection = True
            self.end_headers()
            if self.command == "HEAD":
                return
            while True:                                 # repassa aos pedaços: a narração chega em fluxo
                bloco = r.read1(65536) if tamanho is None else r.read(min(65536, tamanho))
                if not bloco:
                    break
                self.wfile.write(bloco)
                self.wfile.flush()
                if tamanho is not None:
                    tamanho -= len(bloco)
                    if tamanho <= 0:
                        break
        finally:
            conn.close()


# ---------------------------------------------------------------- abrir

def ao_sair_do_windows():
    """Fechar a janela do menu (ou desligar o PC) fecha também as mesas que ele abriu."""
    atexit.register(fechar_tudo)
    if os.name != "nt":
        return
    try:
        import ctypes
        from ctypes import wintypes
        tipo = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.DWORD)

        def aviso(_evento):
            fechar_tudo()
            return False
        ao_sair_do_windows.ref = tipo(aviso)
        ctypes.windll.kernel32.SetConsoleCtrlHandler(ao_sair_do_windows.ref, True)
    except Exception:
        pass


def main():
    global REDE
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    args = sys.argv[1:]
    REDE = "--rede" in args
    estado = ler_estado()
    try:
        servidor = ThreadingHTTPServer(("0.0.0.0" if REDE else "127.0.0.1", PORTA), Menu)
    except OSError:
        print(f"O menu já está aberto em http://127.0.0.1:{PORTA}/")
        if "--sem-navegador" not in args:
            webbrowser.open(f"http://127.0.0.1:{PORTA}/")
        return
    servidor.daemon_threads = True
    preparar_acessos()
    ao_sair_do_windows()
    threading.Thread(target=vigiar_mesas, daemon=True).start()
    threading.Thread(target=vigiar_narrador, daemon=True).start()
    print("MENU DAS MESAS DE RPG (feche esta janela para fechar o menu e todas as mesas abertas por ele)")
    print(f"  Neste PC: http://127.0.0.1:{PORTA}/")
    if "--sem-tunel" not in args:
        abrir_tunel()
        if tunel.get("estado") == "sem-cloudflared":
            print("  Link público: falta o cloudflared (no menu, clique em Instalar; ou winget install Cloudflare.cloudflared)")
        else:
            print("  Link público: abrindo… (aparece no menu, com o link de convite dos amigos)")
    if "--sem-navegador" not in args:
        threading.Timer(0.6, webbrowser.open, [f"http://127.0.0.1:{PORTA}/"]).start()
    del estado
    try:
        servidor.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        fechar_tudo()


if __name__ == "__main__":
    main()
