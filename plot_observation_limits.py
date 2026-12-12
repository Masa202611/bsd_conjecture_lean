"""Regenerate the seven diagrams with Python 3 and Pillow (Arial fonts)."""
from html import escape
from math import cos, sin, pi, exp, prod
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

OUT = Path(__file__).resolve().parent / "figures"
S = 2
INK, MUTED, LINE = "#142D44", "#425C72", "#CDDBE5"
BLUE, RED, TEAL = "#2054B9", "#BB4223", "#007567"
PAPER = "#F6F9FC"


def point(x, y):
    return round(S*x), round(S*y)


def label(x, y, msg, size=23, color=INK, bold=False, anchor="lm"):
    font = ImageFont.truetype("arialbd.ttf" if bold else "arial.ttf", size*S)
    box = draw.textbbox(point(x, y), msg, font=font, anchor=anchor)
    assert 0 <= box[0] < box[2] <= im.width and 0 <= box[1] < box[3] <= im.height, msg
    draw.text(point(x, y), msg, font=font, fill=color, anchor=anchor)
    align = {"l": "start", "m": "middle", "r": "end"}[anchor[0]]
    svg.append(f'<text x="{x:g}" y="{y+size*.34:g}" font-size="{size}" '
               f'font-weight="{700 if bold else 400}" text-anchor="{align}" '
               f'fill="{color}">{escape(msg)}</text>')


def line(points, color=LINE, width=2):
    draw.line([point(x, y) for x, y in points], fill=color, width=width*S, joint="curve")
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    svg.append(f'<polyline points="{pts}" stroke="{color}" stroke-width="{width}" '
               'stroke-linejoin="round" fill="none"/>')


def dot(x, y, r, fill, edge=None, width=2):
    draw.ellipse([point(x-r, y-r), point(x+r, y+r)], fill, edge, width*S)
    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" '
               f'stroke="{edge or "none"}" stroke-width="{width}"/>')


def start(tag, title, sub):
    global im, draw, svg
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 740" '
           'width="1200" height="740" font-family="Arial, Liberation Sans, sans-serif">',
           f'<title>{escape(title)}</title>', f'<desc>{escape(sub)}</desc>',
           f'<rect width="1200" height="740" fill="{PAPER}"/>']
    im = Image.new("RGB", point(1200, 740), PAPER)
    draw = ImageDraw.Draw(im)
    label(52, 42, tag, 19, TEAL, True)
    label(50, 94, title, 41, INK, True)
    label(52, 145, sub, 24, MUTED)
    line([(52, 184), (1148, 184)])


def save(name, caption):
    label(600, 694, caption, 24, INK, True, "mm")
    OUT.mkdir(exist_ok=True)
    (OUT / (name + ".svg")).write_text("\n".join(svg + ["</svg>", ""]), encoding="utf-8")
    im.resize((1200, 740), Image.Resampling.LANCZOS).save(OUT / (name + ".png"))


start("01     /     SAMPLING", "Three readings, two different curves",
      "Both curves start with the same slope. Each black dot is a reading shared by both.")
xy = lambda x, y: (110+960*x, 599-352*y)
for i in range(5):
    y = i/4
    line([xy(0, y), xy(1, y)])
    label(90, xy(0, y)[1], f"{y:g}", 19, MUTED, anchor="rm")
    label(xy(y, 0)[0], 626, f"{y:g}", 19, MUTED, anchor="mm")
line([xy(0, 1), xy(0, 0), xy(1, 0)], MUTED)
samples = [.25, .5, 1.0]
g = lambda x: x+12*x*x*(x-.25)*(x-.5)*(x-1)
line([xy(0, 0), xy(1, 1)], BLUE, 4)
line([xy(t/1000, g(t/1000)) for t in range(1001)], RED, 5)
for x in samples:
    assert g(x) == x
    dot(*xy(x, x), 10, INK, "white", 2)
x = .8125
line([xy(x, x), xy(x, g(x))], TEAL, 3)
for y in [x, g(x)]:
    dot(*xy(x, y), 6, "white", TEAL)
label(907, 459, "Different", 22, TEAL, True)
label(907, 488, "between dots", 22, TEAL, True)
label(135, 229, "Output", 20, MUTED)
label(1135, 627, "Input", 20, MUTED, anchor="rm")
for color, y, text in [(BLUE, 275, "Straight line"), (RED, 310, "Curved path")]:
    line([(145, y), (194, y)], color, 4)
    label(212, y, text, 22, color, True)
save("samples", "Exact agreement at selected points can hide a difference elsewhere.")

start("02     /     LOCAL TESTS", "A finer grid reveals what the first test missed",
      "Each dot is a pair of remainders. Filled dots pass the test. Pale rings fail it.")
for row, (a, b) in enumerate([(5, 125), (25, 25)]):
    y = 336+212*row
    label(54, y-22, f"Test {'AB'[row]}", 30, INK, True)
    label(54, y+17, f"Multiply by {a} and {b}", 20, MUTED)
    for m, x in [(5, 447), (25, 864)]:
        if not row:
            label(x, 216, f"Remainders after division by {m}", 20, MUTED, True, "mm")
        n = 0
        for u in range(m):
            for v in range(m):
                ok = (a*u) % m == (b*v) % m == 0
                n += ok
                radius = 10 if m == 5 else 2.55
                dot(x+(u-(m-1)/2)*178/m, y+(v-(m-1)/2)*178/m,
                    radius, TEAL if ok else PAPER, None if ok else "#AFBFCE", 1)
        assert n == {(5, 5):25, (25, 5):25, (5, 25):125, (25, 25):625}[a, m]
        label(x+107, y-14, str(n), 33, TEAL, True)
        label(x+107, y+20, f"of {m*m} pass", 20, MUTED)
line([(52, 442), (1148, 442)])
save("residues", "Test A keeps only every fifth column on the finer grid. Test B keeps them all.")

start("03     /     LEVEL 11", "Twelve possible directions, one choice",
      "Each dot marks an angle. Multiply that angle by 12 and it lands on the rightmost dot.")
x, y, r = 294, 421, 175
dot(x, y, r, "white", LINE)
for j in range(12):
    t = j*pi/6
    u, v = x+r*cos(t), y-r*sin(t)
    line([(x, y), (u, v)], TEAL if not j else LINE, 5 if not j else 2)
    dot(u, v, 13 if not j else 9, TEAL if not j else BLUE, "white")
dot(x, y, 5, INK)
label(x+r+25, y, "+1", 25, TEAL, True)
label(x-r-20, y, "-1", 22, MUTED, anchor="rm")
for yy, title, a, b in [
    (245, "1   Both ends are controlled", "The powered ratio is modular and", "bounded at every cusp, so it is constant."),
    (387, "2   Continuity fixes a direction", "Once the twelfth power is always 1,", "the ratio cannot jump between dots."),
    (529, "3   The first coefficient picks +1", "Near the cusp the ratio tends to +1.", "It must stay there everywhere.")]:
    label(579, yy, title, 27, TEAL, True)
    label(581, yy+43, a, 23, INK)
    label(581, yy+75, b, 23, INK)
save("directions", "The green point means every normalized level-11 weight-two cusp form equals the eta product.")


def relative_eta(y, cutoff):
    q = exp(-2*pi*y)
    return prod((1-q**n)**2 * (1-q**(11*n))**2 for n in range(1, cutoff+1))


start("04     /     NUMERICAL ILLUSTRATION", "How close is the first term?",
      "Move upward along the imaginary axis. The curve shows the eta product divided by its first term.")
xy = lambda x, y: (120+920*(x-.1)/1.1, 600-345*y)
for tick in range(5):
    v = tick/4
    line([xy(.1, v), xy(1.2, v)], TEAL if tick == 4 else LINE)
    label(105, xy(.1, v)[1], f"{100*v:g}%", 19, MUTED, anchor="rm")
for tick in [.1, .2, .4, .6, .8, 1, 1.2]:
    label(xy(tick, 0)[0], 625, f"{tick:g}", 19, MUTED, anchor="mm")
label(1136, 625, "Height", 20, MUTED, anchor="rm")
label(1040, 224, "100% means an exact match", 21, TEAL, True, "rm")
points = [.1+j/1000 for j in range(1101)]
assert all(abs(relative_eta(y, 64)-relative_eta(y, 128)) < 1e-12 for y in points)
line([xy(y, relative_eta(y, 64)) for y in points], BLUE, 5)
for y in [.2, .4, .8]:
    v = relative_eta(y, 64)
    x, h = xy(y, v)
    dot(x, h, 8, BLUE, "white")
    label(x+13, h+25, f"{100*v:.1f}%", 22, BLUE, True)
label(650, 481, "A numerical approximation", 24, INK, True)
label(650, 518, "64 factors from each block", 22, MUTED)
save("eta-ratio", "The two quantities both shrink toward zero, but their ratio approaches one.")

start("05     /     TWO CUSPS", "One change of view brings zero into reach",
      "On the vertical axis, inversion pairs each height with its reciprocal. Match the shapes on the two scales.")
for x, end, title in [(185, 4, "Toward infinity"), (767, 1, "Toward zero")]:
    label(x-65, 224, title, 27, INK, True)
    line([(x, 275), (x, 602)], MUTED, 3)
    line([(x-30, 602), (x+235, 602)], MUTED)
    label(x-26, 602, "0", 19, MUTED, anchor="rm")
    for i, (a, b, col) in enumerate([(1, 1, BLUE), (2, .5, RED), (4, .25, TEAL)]):
        h = a if end == 4 else b
        y = 602-312*h/end
        if i == 0:
            dot(x, y, 10, col)
        elif i == 1:
            line([(x-9, y-9), (x+9, y-9), (x+9, y+9), (x-9, y+9), (x-9, y-9)], col, 5)
        else:
            line([(x, y-12), (x+12, y+10), (x-12, y+10), (x, y-12)], col, 5)
        label(x+30, y, f"Height {h:g}", 23, col, True)
label(498, 382, "Inversion", 26, INK, True, "mm")
label(498, 425, "4 becomes 1/4", 23, TEAL, True, "mm")
label(498, 463, "2 becomes 1/2", 23, RED, True, "mm")
label(600, 643, "The right scale is magnified four times.", 20, MUTED, anchor="mm")
save("cusp-inversion", "A bound high on the left can control the ratio near zero after the change of coordinates.")

start("06     /     LEVEL 389", "How many coefficients must we compare?",
      "Each circle is a coefficient index. Two weight-two cusp forms agree if all 64 match.")
primes = {n for n in range(2, 65) if all(n % d for d in range(2, n))}
assert len(primes) == 18
for n in range(1, 65):
    row, col = divmod(n-1, 16)
    x, y = 90+68*col, 248+88*row
    color = BLUE if n in primes else TEAL if n == 1 else LINE
    dot(x, y, 28, color)
    label(x, y, str(n), 23, "white" if color != LINE else INK, True, "mm")
for x, color, text in [(80, TEAL, "1 fixed by normalization"),
                       (462, BLUE, "18 primes to compare"), (830, LINE, "45 composites")]:
    dot(x, 607, 12, color)
    label(x+24, 607, text, 23, INK, True)
save("prime-grid", "With the Hecke relations, primes determine composites. For example, a(6) = a(2) × a(3).")

start("07     /     THE MISSING FACTOR", "Remove one prime, then put it back",
      "Group indices by how many times 389 divides them. The first row is shared by both series.")
label(52, 223, "Power of 389", 20, MUTED, True)
label(320, 223, "Sample coefficient indices", 20, MUTED, True)
label(1058, 223, "Curve weight", 20, MUTED, True, "mm")
for j in range(3):
    y = 280 + 106*j
    col = TEAL if j == 0 else BLUE
    label(110, y, ["None", "Once", "Twice"][j], 24, col, True, "mm")
    for i in range(4):
        x = 318 + 174*i
        if j:
            line([(x, y-77), (x, y-32)], LINE, 3)
            line([(x-6, y-39), (x, y-32), (x+6, y-39)], BLUE, 2)
        line([(x-65, y), (x+65, y)], col, 50)
        label(x, y, f"{(i+1)*389**j:,}", 22, "white", True, "mm")
    label(1058, y, ["1", "1 / 389", "1 / 389²"][j], 25, col, True, "mm")
label(600, 581, "Each step down multiplies the index by 389 and keeps the curve coefficient.", 23, INK, anchor="mm")
label(600, 626, "Weights are relative to the first row at s = 1. The columns continue indefinitely.", 21, MUTED, anchor="mm")
save("split-factor", "The geometric factor adds up to 389 / 388 at the center, so it preserves a zero.")
