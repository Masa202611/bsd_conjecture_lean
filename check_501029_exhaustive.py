"""Independent exhaustive check of the public curve model for the prime cap."""
from math import isqrt
from pathlib import Path
import re


def main():
    rows = []
    for p in range(2, 882):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        ys = [(y*y+y) % p for y in range(p)]
        points = sum(ys.count((x**3+x**2-72*x+210) % p) for x in range(p))
        rows.append((p, points))
    assert len(rows) == 152 and rows[0] == (2, 4) and rows[-1] == (881, 914)
    source = Path(__file__).with_name("Curve501029A1Counts.lean").read_text(encoding="utf-8")
    body = source.split("def rows :", 1)[1].split("def lookupCount", 1)[0]
    expected = [(int(p), int(m)) for p, m in re.findall(r"\((\d+),(\d+)\)", body)]
    if rows != expected:
        raise ValueError("Mismatch between exhaustive counts and the formal table")
    print("PASS:", len(rows), "prime rows,", sum(p*p for p, _ in rows), "pairs")


if __name__ == "__main__":
    main()
