"""Draw the README figure from the checker's own answer.

Run from the repository root after `lake build`:

    python3 docs/assets/budget.py

It reads `v explore examples/ingest.v 7` and writes budget-light.svg,
budget-dark.svg and social.svg beside this file.
"""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
BUDGET = 50
FIRST, LAST = 7, 14
LOW, HIGH = 40, 60

LIGHT = dict(surface="#ffffff", ink="#191919", soft="#666666", grid="#e6e6e6",
             line="#257de0", bad="#dc3c3d")
DARK = dict(surface="#0d1117", ink="#efefef", soft="#9c9c9c", grid="#2a2f36",
            line="#338ced", bad="#dc3c3d")
FONT = "Inter, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"


def explore():
    """Return (first cell, last cell or None, minimum steps) for each interval."""
    text = subprocess.run([ROOT / ".lake/build/bin/v", "explore", "examples/ingest.v", str(FIRST)],
                          cwd=ROOT, check=True, capture_output=True, text=True).stdout
    rows = re.findall(r"^cells=(\d+)\.\.(\d+|inf) draw=(\d+)", text, re.M)
    if not rows:
        raise SystemExit("no intervals in the checker's output:\n" + text)
    return [(int(a), None if b == "inf" else int(b), int(d)) for a, b, d in rows]


def plot(rows, c, x0, x1, y0, y1, size):
    """Draw the plot area between two corners. `size` is the label size."""
    slot = (x1 - x0) / (LAST - FIRST + 1)

    def y(v):
        return y1 - (v - LOW) * (y1 - y0) / (HIGH - LOW)

    def text(x, at, s, anchor="middle", fill=c["soft"], weight=400, px=size):
        return (f'<text x="{x:.1f}" y="{at:.1f}" text-anchor="{anchor}" fill="{fill}" '
                f'font-size="{px}" font-weight="{weight}">{s}</text>')

    out = []
    for v in range(LOW, HIGH + 1, 5):
        out.append(f'<line x1="{x0}" y1="{y(v):.1f}" x2="{x1}" y2="{y(v):.1f}" '
                   f'stroke="{c["grid"]}"/>')
        out.append(text(x0 - 10, y(v) + size * .35, v, "end"))
    for n in range(FIRST, LAST + 1):
        out.append(text(x0 + (n - FIRST + .5) * slot, y1 + size * 1.6,
                        f"{n}+" if n == LAST else n))
    out.append(f'<line x1="{x0}" y1="{y(BUDGET):.1f}" x2="{x1}" y2="{y(BUDGET):.1f}" '
               f'stroke="{c["soft"]}" stroke-width="1.5" stroke-dasharray="6 4"/>')
    out.append(text(x1, y(BUDGET) - size * .5, f"budget: {BUDGET} steps", "end", c["ink"], 600))
    for a, b, draw in rows:
        fits = draw <= BUDGET
        left = x0 + (a - FIRST) * slot + 5
        right = x1 if b is None else x0 + (b - FIRST + 1) * slot - 5
        out.append(f'<line x1="{left:.1f}" y1="{y(draw):.1f}" x2="{right:.1f}" y2="{y(draw):.1f}" '
                   f'stroke="{c["line"] if fits else c["bad"]}" stroke-width="5" '
                   f'stroke-linecap="round"/>')
        mark = "✓ runs" if fits else "✕ rejected"
        # Keep the label clear of the budget line.
        under = BUDGET - 2 < draw <= BUDGET
        at = y(draw) + size * 1.6 if under else y(draw) - size * .9
        out.append(text((left + right) / 2, at, f"{mark} · needs {draw}", fill=c["ink"], weight=600))
    return "\n".join(out)


def figure(rows, c):
    w, h = 840, 380
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img" font-family="{FONT}">
<title>Minimum steps needed by examples/ingest.v at each memory size</title>
<rect width="{w}" height="{h}" fill="{c["surface"]}"/>
<text x="20" y="34" fill="{c["ink"]}" font-size="20" font-weight="700">More memory can break a program that was within budget</text>
<text x="20" y="58" fill="{c["soft"]}" font-size="14">Exact minimum steps for examples/ingest.v at every memory size, computed by v explore</text>
{plot(rows, c, 56, w - 24, 84, 318, 14)}
<text x="{(56 + w - 24) / 2}" y="368" text-anchor="middle" fill="{c["soft"]}" font-size="14">memory available (cells)</text>
</svg>
'''


def social(rows, c):
    w, h = 1280, 640
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{FONT}">
<rect width="{w}" height="{h}" fill="{c["surface"]}"/>
<text x="64" y="112" fill="{c["ink"]}" font-size="84" font-weight="800">V</text>
<text x="136" y="82" fill="{c["ink"]}" font-size="33" font-weight="700">Programs with machine-checked resource budgets</text>
<text x="136" y="116" fill="{c["soft"]}" font-size="22">Exact step and memory needs at every pool size · proved in Lean 4 · compiled to checked WebAssembly</text>
{plot(rows, c, 116, w - 64, 176, 530, 23)}
<text x="{(116 + w - 64) / 2}" y="608" text-anchor="middle" fill="{c["soft"]}" font-size="22">memory available (cells) → steps needed by one program</text>
</svg>
'''


if __name__ == "__main__":
    rows = explore()
    (OUT / "budget-light.svg").write_text(figure(rows, LIGHT))
    (OUT / "budget-dark.svg").write_text(figure(rows, DARK))
    (OUT / "social.svg").write_text(social(rows, DARK))
