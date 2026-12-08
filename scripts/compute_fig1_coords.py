"""
Isolated high-precision (35-digit mpmath) Figure 1 coordinate generator
for Cycle #66: Chiral Curvature Rectification in N >= 3 Weyl-Heisenberg QMS.

Kept strictly separate from scripts/verify_zero_float.py so the exact-rational
verification suite passes the zero-float AST audit.
"""

from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp


def compute_fig1_data() -> dict[str, object]:
    mp.mp.dps = 35
    root = Path(__file__).resolve().parent.parent
    cert = json.loads((root / "data" / "zomega_cert_data.json").read_text(encoding="utf-8"))
    M_int = cert["M_int"]
    scale_M = mp.mpf(cert["scale_M"])

    w = mp.exp(2 * mp.pi * mp.j / 3)
    M = mp.matrix(8, 8)
    for i in range(8):
        for j in range(8):
            a, b = M_int[i][j]
            M[i, j] = (mp.mpf(a) + mp.mpf(b) * w) / scale_M

    evals, _ = mp.eigh(M)
    evals_sorted = sorted([mp.re(e) for e in evals])
    lmin = evals_sorted[0]
    lmax = evals_sorted[-1]
    abs_lmin = -lmin
    exact_ratio = lmax / abs_lmin

    norm_evals = [e / abs_lmin for e in evals_sorted]

    # Exact constants at 35 digits
    mono_ceiling = (mp.mpf(1) + mp.sqrt(3)) / mp.mpf(2)
    cert_lower = mp.mpf(9236) / mp.mpf(3965)
    rayleigh_val = mp.mpf(18472) / mp.mpf(305)

    # Panel A coordinates: (index 1..8, lambda_j / |lambda_min|)
    panel_a_wh = [
        f"({idx + 1},{mp.nstr(val, 7)})" for idx, val in enumerate(norm_evals)
    ]

    # Panel B coordinates: N = 2..7
    dims = list(range(2, 8))
    panel_b_generic = [f"({N},{N * N - N})" for N in dims]
    panel_b_rank1 = [f"({N},{2 * (N - 1)})" for N in dims]
    panel_b_lower = [
        f"(2,2.00000)"
    ] + [f"({N},{mp.nstr(cert_lower, 6)})" for N in range(3, 8)]

    out = {
        "n3_witness_evals_exact_12dp": [mp.nstr(e, 12) for e in evals_sorted],
        "n3_witness_lmin": mp.nstr(lmin, 12),
        "n3_witness_lmax": mp.nstr(lmax, 12),
        "n3_witness_exact_ratio": mp.nstr(exact_ratio, 12),
        "n3_witness_rayleigh_18472_305": mp.nstr(rayleigh_val, 12),
        "n3_certified_ratio_9236_3965": mp.nstr(cert_lower, 12),
        "n3_mono_ceiling_1_plus_sqrt3_over_2": mp.nstr(mono_ceiling, 12),
        "panel_a_wh_coords": " ".join(panel_a_wh),
        "panel_b_generic_coords": " ".join(panel_b_generic),
        "panel_b_rank1_coords": " ".join(panel_b_rank1),
        "panel_b_lower_coords": " ".join(panel_b_lower),
    }
    return out


if __name__ == "__main__":
    data = compute_fig1_data()
    out_path = Path(__file__).resolve().parent.parent / "data" / "fig1_coords.json"
    out_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(data, indent=2))
