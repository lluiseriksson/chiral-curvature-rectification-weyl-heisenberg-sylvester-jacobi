"""
Exploratory continuous optimization script (strictly segregated from
scripts/verify_zero_float.py) reproducing the numerical observations cited
in Remarks of the manuscript:
  - N = 3 chiral Weyl-Heisenberg optimum (~2.5502)
  - N = 3 detailed-balance Weyl-Heisenberg (gamma_a = gamma_{-a}, 30 seeds, ~1.9686 < 2)
  - N = 4 chiral Weyl-Heisenberg (> 2.90)
"""

from __future__ import annotations

import json
import numpy as np
from scipy.optimize import minimize


def build_wh_ad_tensor(N: int) -> tuple[list[tuple[int, int]], np.ndarray]:
    w = np.exp(2j * np.pi / N)
    X = np.roll(np.eye(N, dtype=complex), 1, axis=0)
    Z = np.diag([w ** j for j in range(N)])
    keys = [(a, b) for a in range(N) for b in range(N) if not (a == 0 and b == 0)]
    basis = [np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b) for a, b in keys]

    iH_basis = []
    seen = set()
    for idx, (a, b) in enumerate(keys):
        neg = ((-a) % N, (-b) % N)
        if (a, b) in seen:
            continue
        seen.add((a, b))
        seen.add(neg)
        W = basis[idx]
        if (a, b) == neg:
            iH_basis.append(1j * W if np.allclose(W, W.conj().T) else W)
        else:
            iH_basis.append(1j * (W + W.conj().T))
            iH_basis.append(W - W.conj().T)
    m = N * N - 1
    assert len(iH_basis) == m
    ad = np.zeros((m, m, m), dtype=complex)
    for d in range(m):
        for a in range(m):
            comm = iH_basis[d] @ basis[a] - basis[a] @ iH_basis[d]
            for c in range(m):
                ad[d, a, c] = np.trace(basis[c].conj().T @ comm) / float(N)
    return keys, ad


def optimize_wh(N: int, seeds: int = 12, detailed_balance: bool = False) -> float:
    keys, ad = build_wh_ad_tensor(N)
    m = len(keys)
    # Build pair map for detailed balance gamma_a = gamma_{-a}
    if detailed_balance:
        pair_groups = []
        seen = set()
        for idx, (a, b) in enumerate(keys):
            if idx in seen:
                continue
            neg_idx = keys.index(((-a) % N, (-b) % N))
            seen.add(idx)
            seen.add(neg_idx)
            pair_groups.append((idx, neg_idx))
        n_rate = len(pair_groups)
    else:
        pair_groups = []
        n_rate = m

    rng = np.random.default_rng(2026)
    best = 0.0
    for _ in range(seeds):
        x0 = rng.normal(size=n_rate + m)

        def neg_ratio(x: np.ndarray) -> float:
            if detailed_balance:
                g = np.zeros(m)
                for p_i, (i1, i2) in enumerate(pair_groups):
                    val = np.exp(np.clip(x[p_i], -5.0, 5.0))
                    g[i1] = val
                    g[i2] = val
            else:
                g = np.exp(np.clip(x[:m], -5.0, 5.0))
            c = x[n_rate:]
            adH = np.tensordot(c, ad, axes=(0, 0))
            sr = np.sqrt(g)
            S = (g[:, None] - g[None, :]) / (2.0 * sr[:, None] * sr[None, :])
            M = S * adH
            M = 0.5 * (M + M.conj().T)
            ev = np.linalg.eigvalsh(M)
            if ev[-1] <= 1e-12 or ev[0] >= -1e-12:
                return 0.0
            return -float(max(ev[-1] / (-ev[0]), (-ev[0]) / ev[-1]))

        res = minimize(neg_ratio, x0, method="BFGS", options={"maxiter": 250})
        if -res.fun > best:
            best = -res.fun
    return best


if __name__ == "__main__":
    summary = {
        "n3_chiral_wh_best_12seeds": round(optimize_wh(3, seeds=12, detailed_balance=False), 6),
        "n3_detailed_balance_wh_best_30seeds": round(optimize_wh(3, seeds=30, detailed_balance=True), 6),
        "n4_chiral_wh_best_8seeds": round(optimize_wh(4, seeds=8, detailed_balance=False), 6),
    }
    print(json.dumps(summary, indent=2))
