#!/usr/bin/env python3
"""Deterministic numerical CSV & vector-clip generator for Figure 6 PGFPlots curves.

This script produces finite-precision numerical curve samples strictly for visual
rendering via PGFPlots. Exact mathematical verification of every formula, root,
inequality, and rational ratio lives in the Lean 4.28.0 theorems and exact SymPy
verification scripts (see Appendix E).
"""

import csv
import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent / "data"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def write_csv(filename: str, header: list[str], rows: list[list[float]]) -> None:
    path = OUT_DIR / filename
    with path.open("w", newline="", encoding="ascii") as fh:
        writer = csv.writer(fh)
        writer.writerow(header)
        for row in rows:
            writer.writerow([f"{val:.8g}" for val in row])


def generate_fig6a_bmv() -> None:
    """Ideal two-qubit BMV negativity N(phi) = (1/2) |sin(phi/2)| on phi in [0, 2*pi]."""
    n_pts = 201
    rows = []
    for i in range(n_pts):
        phi = 2.0 * math.pi * i / (n_pts - 1)
        neg = 0.5 * abs(math.sin(phi / 2.0))
        rows.append([phi, neg])
    write_csv("fig6a_bmv.csv", ["phi", "negativity"], rows)


def generate_fig6b_chsh() -> None:
    """Depolarized temporal CHSH adjusted score 2*sqrt(2)*|v| - 1/100 on v in [-0.3, 1.0]."""
    rows = []
    # Include exact v = 0 and critical v_* = 201/(200*sqrt(2)) cleanly
    v_vals = [-0.3 + 1.3 * i / 130 for i in range(131)]
    v_crit = 201.0 / (200.0 * math.sqrt(2.0))
    v_vals.extend([0.0, v_crit, 0.75, 1.0])
    for v in sorted(set(round(x, 10) for x in v_vals)):
        adj = 2.0 * math.sqrt(2.0) * abs(v) - 0.01
        rows.append([v, adj])
    write_csv("fig6b_chsh.csv", ["v", "adj_score"], rows)


def env_coeffs(omega: float, mu: float, mp: float) -> tuple[float, float]:
    """Exact A_CQ(omega, mu) and B_CQ(omega, mu, mp) from ExtHybridRegions.lean."""
    tp = (omega**2 - 4.0 * mu**2) ** 1.5
    a_cq = (
        64.0
        * (3.0 * omega**4 + 4.0 * (mu**2) * (omega**2) + 6.0 * (mu**4))
        * tp
        / (315.0 * (math.pi**2) * (omega**4))
    )
    b_cq = (
        512.0
        * (omega**2 + mu**2)
        * tp
        / (45.0 * (mp**4) * (mu**2) * (omega**4))
    )
    return a_cq, b_cq


def generate_fig6c_cq() -> None:
    """Compatible d_0 intervals [d_minus, d_plus] vs dimensionless margin u in [1.0, 1.35]."""
    mu = 30.0
    mp = 1.0
    a1, b1 = env_coeffs(100.0, mu, mp)
    a2, b2 = env_coeffs(300.0, mu, mp)
    r1 = math.sqrt(b1 / a1)
    r2 = math.sqrt(b2 / a2)

    # Dense grid near u = 1 for smooth square-root tangent curve, plus exact u = 13/12
    u_grid = [1.0 + 0.0005 * (k**2) for k in range(27)]  # 1.0 .. 1.338
    u_grid.extend([13.0 / 12.0, 1.35])
    u_vals = sorted(set(round(u, 10) for u in u_grid if u <= 1.350001))

    rows = []
    for u in u_vals:
        rad = math.sqrt(max(0.0, u * u - 1.0))
        d1_minus = r1 * (u - rad)
        d1_plus = r1 * (u + rad)
        d2_minus = r2 * (u - rad)
        d2_plus = r2 * (u + rad)
        rows.append([u, d1_minus, d1_plus, d2_minus, d2_plus])
    write_csv(
        "fig6c_cq.csv",
        ["u", "d100_minus", "d100_plus", "d300_minus", "d300_plus"],
        rows,
    )
    # Emit pure-TikZ clipped pure-DeviceGray vector hatch scopes (ZERO patterns.meta / ZERO RGB ops!)
    # Aspect ratio of Panel (c): width=90 mm, height=34 mm -> 45 deg slope has dx_rel = 34/90 = 0.3778
    dx_rel = 34.0 / 90.0
    for fname, lo_idx, hi_idx, angle_sign, color in [
        ("fig6c_hatch100.inc", 1, 2, +1, "FigHatch"),
        ("fig6c_hatch300.inc", 3, 4, -1, "FigRule"),
    ]:
        pts_hi = [f"(axis cs:{r[0]:.8g},{r[hi_idx]:.8g})" for r in rows]
        pts_lo = [f"(axis cs:{r[0]:.8g},{r[lo_idx]:.8g})" for r in reversed(rows)]
        poly = " -- ".join(pts_hi + pts_lo)
        lines = ["\\begin{scope}", f"  \\clip {poly} -- cycle;"]
        step = 0.036  # ~3.2 mm physical spacing on 90 mm width
        if angle_sign > 0:
            s = -dx_rel
            while s <= 1.02:
                lines.append(
                    f"  \\draw[draw={color}, line width=0.38pt] "
                    f"(rel axis cs:{s:.4f},0) -- (rel axis cs:{s + dx_rel:.4f},1);"
                )
                s += step
        else:
            s = 0.0
            while s <= 1.02 + dx_rel:
                lines.append(
                    f"  \\draw[draw={color}, line width=0.38pt] "
                    f"(rel axis cs:{s:.4f},0) -- (rel axis cs:{s - dx_rel:.4f},1);"
                )
                s += step
        lines.append("\\end{scope}")
        (OUT_DIR / fname).write_text("\n".join(lines) + "\n", encoding="ascii")


def main() -> None:
    generate_fig6a_bmv()
    generate_fig6b_chsh()
    generate_fig6c_cq()
    print(f"Generated CSV data tables in {OUT_DIR}")


if __name__ == "__main__":
    main()
