"""Gera as figuras do README (SVG, temas claro e escuro). Uso: python3 figuras/gerar.py"""
import math
import sys
from pathlib import Path

AQUI = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(AQUI.parent / "experimento"))
from periodo_minimo import pi_truncado  # noqa: E402

RAMPA = ["#cce3fd", "#b6d5f8", "#9dc8f7", "#6aabf1", "#519ced",
         "#338ced", "#2370cd", "#1757ac", "#0f4a96", "#0e3d7e"]
TEMAS = {
    "claro": dict(tinta="#1f2328", suave="#59636e", grade="#e4e8ec", apagado="#cfd6dd",
                  linha="#257de0", zona="#ec4647", forte="#1757ac", rampa=RAMPA),
    "escuro": dict(tinta="#f0f6fc", suave="#9198a1", grade="#2a313a", apagado="#323b46",
                   linha="#338ced", zona="#eb6263", forte="#6aabf1", rampa=RAMPA[::-1]),
}
SANS = "-apple-system,BlinkMacSystemFont,'Segoe UI','Noto Sans',Helvetica,Arial,sans-serif"
SERIF = "Georgia,'Times New Roman','DejaVu Serif',serif"
MONO = "ui-monospace,SFMono-Regular,Menlo,Consolas,'DejaVu Sans Mono',monospace"

PI = str(pi_truncado(2000))[1:]  # casas depois da vírgula

FORMA = """
..............................
.....#####################....
...#######################....
..########################....
.#####...####.....####........
.###.....####.....####........
.##......####.....####........
.........####.....####........
.........####.....####........
.........####.....####........
........#####.....####........
........####......####........
.......#####......####....##..
......#####.......#####..###..
.....#####.........########...
.....####...........#####.....
..............................
""".strip().splitlines()


def svg(larg, alt, corpo, titulo):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {larg} {alt}" width="{larg}" '
            f'height="{alt}" role="img"><title>{titulo}</title>\n' + "\n".join(corpo) + "\n</svg>\n")


def texto(x, y, s, cor, tam=14, fonte=SANS, ancora="start", extra=""):
    return (f'<text x="{x}" y="{y}" fill="{cor}" font-size="{tam}" font-family="{fonte}" '
            f'text-anchor="{ancora}" {extra}>{s}</text>')


def capa(t):
    c, passo_x, passo_y, x0, y0 = [], 15, 17, 468, 30
    k = 0
    for i, linha in enumerate(FORMA):
        dentro, fora = [], []
        for j, m in enumerate(linha):
            (dentro if m == "#" else fora).append((x0 + j * passo_x, PI[k]))
            k += 1
        for grupo, cor, peso in ((fora, t["apagado"], 400), (dentro, t["forte"], 700)):
            if grupo:
                xs = " ".join(str(x) for x, _ in grupo)
                c.append(f'<text x="{xs}" y="{y0 + i * passo_y}" fill="{cor}" font-size="15" '
                         f'font-weight="{peso}" font-family="{MONO}">{"".join(d for _, d in grupo)}</text>')
    c.append(texto(0, 150, "Piracional", t["tinta"], 80, SERIF, extra='letter-spacing="-2"'))
    c.append(texto(4, 192, "E se π se repetisse,", t["suave"], 20))
    c.append(texto(4, 220, "só que longe demais para alguém ver?", t["suave"], 20))
    return svg(920, 320, c, "Piracional: a letra π desenhada com as casas decimais de π")


def tecido(t):
    lado, passo, esp = 21, 12, 38
    r, listra = 1, ""
    for _ in range(lado * lado):
        r *= 10
        listra += str(r // 43)
        r %= 43
    n = lado * lado
    impostora = PI[:n]
    paineis = [("1/43", "repete a cada 21 casas", listra),
               ("A impostora", f"repete a cada {n} casas", impostora),
               ("π", "nunca repete", PI[:n])]
    c, tam = [], lado * passo
    for p, (nome, sub, casas) in enumerate(paineis):
        x0 = p * (tam + esp)
        c.append(texto(x0, 20, nome, t["tinta"], 18, extra='font-weight="600"'))
        c.append(texto(x0, 42, sub, t["suave"], 14))
        for d in range(10):
            quadros = "".join(f"M{x0 + (i % lado) * passo} {56 + (i // lado) * passo}h10v10h-10z"
                              for i, ch in enumerate(casas) if int(ch) == d)
            c.append(f'<path fill="{t["rampa"][d]}" d="{quadros}"/>')
    larg = 3 * tam + 2 * esp
    y = 56 + tam + 18
    c.append(texto(0, y + 11, "algarismo", t["suave"], 13))
    for d in range(10):
        c.append(f'<rect x="{76 + d * 30}" y="{y}" width="12" height="12" fill="{t["rampa"][d]}"/>')
        c.append(texto(76 + d * 30 + 16, y + 11, d, t["suave"], 13))
    return svg(larg, y + 18, c, "Casas decimais como quadradinhos: 1/43, uma dízima impostora e π")


def integral(n, partes=4000):
    """Integral de (1 - x²)^n cos(πx/2) entre -1 e 1, por Simpson."""
    h = 2 / partes
    return h / 3 * sum((1 if i in (0, partes) else 4 if i % 2 else 2)
                       * (1 - (-1 + i * h) ** 2) ** n * math.cos(math.pi * (-1 + i * h) / 2)
                       for i in range(partes + 1))


def log10_x(n, a):
    """log10 de X_n = a^(2n+1)/n! * integral(n)."""
    return ((2 * n + 1) * math.log(a) - math.lgamma(n + 1) + math.log(integral(n))) / math.log(10)


VALORES = [log10_x(n, 11) for n in range(351)]


def queda(t):
    larg, alt, esq, dir_, topo, base = 820, 400, 52, 20, 58, 44
    ymin, ymax, nmax = -14, 56, 350
    px = lambda n: esq + n / nmax * (larg - esq - dir_)
    py = lambda v: topo + (ymax - v) / (ymax - ymin) * (alt - topo - base)
    pico = max(range(351), key=VALORES.__getitem__)
    cruza = next(n for n in range(1, 351) if VALORES[n] < 0)
    assert (pico, cruza) == (120, 326) and 51 < VALORES[pico] < 52
    visiveis = [n for n in range(351) if VALORES[n] >= ymin]
    c = [texto(0, 18, "Se π fosse 22/7, cada X<tspan dy=\"4\" font-size=\"12\">n</tspan>"
               "<tspan dy=\"-4\"> teria que ser um número inteiro</tspan>",
               t["tinta"], 17, extra='font-weight="600"'),
         texto(0, 40, "Tamanho de Xₙ, em potências de 10, para cada n", t["suave"], 13)]
    for v, nome in ((20, "10²⁰"), (40, "10⁴⁰")):
        c.append(f'<path d="M{esq} {py(v):.1f}H{larg - dir_}" stroke="{t["grade"]}"/>')
        c.append(texto(esq - 8, f"{py(v) + 4:.1f}", nome, t["suave"], 12, ancora="end"))
    c.append(f'<rect x="{esq}" y="{py(0):.1f}" width="{larg - dir_ - esq}" '
             f'height="{py(ymin) - py(0):.1f}" fill="{t["zona"]}" opacity="0.14"/>')
    c.append(f'<path d="M{esq} {py(0):.1f}H{larg - dir_}" stroke="{t["suave"]}" '
             f'stroke-width="1.5" stroke-dasharray="6 4"/>')
    c.append(texto(esq - 8, f"{py(0) + 4:.1f}", "1", t["suave"], 12, ancora="end"))
    c.append(texto(esq + 14, f"{(py(0) + py(ymin)) / 2 + 5:.1f}",
                   "Entre 0 e 1 não existe nenhum inteiro", t["tinta"], 14))
    pts = "L".join(f"{px(n):.1f} {py(VALORES[n]):.1f}" for n in visiveis)
    c.append(f'<path d="M{pts}" fill="none" stroke="{t["linha"]}" stroke-width="2.5" '
             f'stroke-linejoin="round" stroke-linecap="round"/>')
    for n in (pico, cruza):
        c.append(f'<circle cx="{px(n):.1f}" cy="{py(VALORES[n]):.1f}" r="5" fill="{t["linha"]}"/>')
    c.append(texto(f"{px(pico) + 14:.1f}", f"{py(VALORES[pico]) - 6:.1f}",
                   "sobe até cerca de 10⁵¹ (n = 120)", t["tinta"], 14))
    c.append(texto(f"{px(cruza) - 52:.1f}", f"{py(0) - 14:.1f}",
                   "e cai abaixo de 1 (n = 326)", t["tinta"], 14, ancora="end"))
    for n in range(0, 351, 50):
        c.append(texto(f"{px(n):.1f}", alt - base + 18, n, t["suave"], 12, ancora="middle"))
    c.append(texto(f"{px(175):.1f}", alt - 6, "n", t["suave"], 13, ancora="middle"))
    return svg(larg, alt, c, "X_n sobe até 10^51 e depois cai abaixo de 1")


for nome_tema, tema in TEMAS.items():
    for nome, f in (("capa", capa), ("tecido", tecido), ("queda", queda)):
        (AQUI / f"{nome}-{nome_tema}.svg").write_text(f(tema), encoding="utf-8")
