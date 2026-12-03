"""Compare two congruent-number curves using exact point counts over finite fields.

Run with Python and Pillow to regenerate local-traces.png. The script also
prints the exact data and a separate rank-zero control example (Cremona 11a1).
"""

from pathlib import Path

from PIL import Image, ImageDraw, ImageFont


def count_points(p, a1, a2, a3, a4, a6):
    """Count pairs satisfying a Weierstrass equation, plus the point at infinity."""
    affine_count = sum(
        (y*y + (a1*x + a3)*y - (x**3 + a2*x*x + a4*x + a6)) % p == 0
        for x in range(p)
        for y in range(p)
    )
    return 1 + affine_count


def trace(p, coefficients):
    return p + 1 - count_points(p, *coefficients)


def draw_comparison(rows, output):
    paper, ink, muted = '#f8fafc', '#10273b', '#455a6d'
    blue, orange = '#075887', '#aa421d'
    image = Image.new('RGB', (1040, 570), paper)
    draw = ImageDraw.Draw(image)
    left, right, top, bottom = 135, 965, 175, 430

    def label(xy, content, size, fill=ink, bold=False, anchor=None):
        face = 'arialbd.ttf' if bold else 'arial.ttf'
        try:
            font = ImageFont.truetype(face, size)
        except OSError:
            font = ImageFont.load_default(size=size)
        draw.text(xy, content, font=font, fill=fill, anchor=anchor)

    def y_at(value):
        return top + (8 - value) * (bottom - top) / 16

    def marker(x, y, color, diamond=False):
        if diamond:
            draw.polygon([(x, y - 7), (x + 7, y), (x, y + 7), (x - 7, y)], fill=color)
        else:
            draw.ellipse((x - 11, y - 11, x + 11, y + 11), outline=color, width=3)

    label((52, 36), 'Same local traces, different rational ranks', 34, bold=True)
    label((54, 89), 'Exact point counts for two quadratic twists', 21, muted)
    marker(62, 136, blue)
    label((81, 123), 'E1  ·  rational rank 0', 19, blue)
    marker(330, 136, orange, diamond=True)
    label((348, 123), 'E34  ·  rational rank 2', 19, orange)

    step = (right - left) / len(rows)
    draw.rectangle((left, top, left + 4*step, bottom), fill='#e7f1f7')
    draw.rectangle((left + 4*step, top, right, bottom), fill='#fcf0e8')
    for value in (-8, -4, 0, 4, 8):
        y = y_at(value)
        draw.line((left, y, right, y), fill='#8296a8' if value == 0 else '#c1cdd6', width=2)
        label((left - 14, y), str(value), 18, muted, anchor='rm')
    label((64, y_at(0)), 'a_p', 23, bold=True, anchor='mm')

    for index, (p, first, second) in enumerate(rows):
        x = left + (index + 0.5)*step
        marker(x, y_at(first), blue)
        marker(x, y_at(second), orange, diamond=True)
        label((x, bottom + 16), str(p), 20, bold=True, anchor='mt')

    label((left + 2*step, top + 12), 'Four matching local factors', 18, blue, anchor='mt')
    label((right - step/2, y_at(2)), 'First difference', 17, orange, anchor='mm')
    label(((left + right)/2, 485), 'Prime p of good reduction for both curves', 20, muted, anchor='mt')
    label((54, 530), 'a_p = p + 1 - #E(F_p)   ·   Ranks from LMFDB   ·   p = 2 excluded (bad reduction)', 16, muted)
    image.save(output)


def main():
    e1 = (0, 0, 0, -1, 0)
    e34 = (0, 0, 0, -1156, 0)
    rows = [(p, trace(p, e1), trace(p, e34)) for p in (3, 5, 7, 11, 13)]
    assert rows == [(3, 0, 0), (5, -2, -2), (7, 0, 0), (11, 0, 0), (13, 6, -6)]
    for row in rows:
        print(*row, sep='\t')
    print('11a1 (p, #E(Fp), ap):')
    coefficients = (0, -1, 1, -10, -20)
    for p in (2, 3, 5, 7):
        print(p, count_points(p, *coefficients), trace(p, coefficients), sep='\t')
    draw_comparison(rows, Path(__file__).with_name('local-traces.png'))


if __name__ == '__main__':
    main()
