# Chiral Curvature Rectification in $N \ge 3$ Weyl–Heisenberg Quantum Markov Semigroups

**Universal Hadamard–Adjoint Reduction, Sylvester–Cartan Inertia Ceilings, Mittag-Leffler Exact Saturation, and Kernel-Certified Breaking of the Qubit Barrier**

Author: **Lluis Eriksson** (`editor@airr.science`) — Independent Researcher, Östersund, Sweden

## Main Results

1. **Universal Hadamard–Adjoint Master Reduction (Theorem 1):** For every $N \ge 2$, every orthonormal basis $\{L_a\}_{a=1}^{N^2-1}$ of $\mathfrak{sl}_N(\mathbb{C})$, every $\gamma \in \mathbb{R}_{>0}^{N^2-1}$, and every $H \in \mathfrak{su}(N)$, the derivation operator $\mathcal{D}$ is unconditionally invertible and the $(N^2-1)N \times (N^2-1)N$ complete Bakry–Émery Choi pencil $(G_1, G_2^{\mathrm{coh}})$ collapses unitarily to $N$ identical copies of
   $$M_{\mathrm{coh}}(\gamma, H) = \mathbf{S}(\ln\gamma) \circ \mathrm{ad}_{iH} = \operatorname{Re}\bigl(D_\gamma\,\mathrm{ad}_{iH}\,D_\gamma^{-1}\bigr), \qquad S_{a,c} = \sinh\!\left(\tfrac{1}{2}\ln\frac{\gamma_a}{\gamma_c}\right).$$
2. **Universal Sylvester–Cartan Inertia Ceiling (Theorem 2):** For every $H \in \mathfrak{su}(N)$ with eigenvalue multiplicities $(m_1, \dots, m_s)$, $\mathcal{R}(\gamma, H) \le \min(N^2 - 2,\, N^2 - \sum_k m_k^2) \le N^2 - N$ (recovering $\mathcal{R}_2 \le 2$ for qubits, linear $2(N-1)$ for rank-1 Hamiltonians, and $\mathcal{R}_3 \le 6$ for generic qutrits).
3. **Sylvester–Jacobi–Mittag-Leffler Exact Saturation (Theorem 3):** For every $k \ge 1$, the explicit tridiagonal matrix $B_{2k+1} = \operatorname{diag}(1,\dots,1,-2k) + \operatorname{tridiag}(1,2,\dots,2k)$ has characteristic polynomial identically equal to the Mittag-Leffler polynomial $h_{2k+1}(\lambda) = \det(\lambda I - (0_1 \oplus A_{2k}^{\mathrm{Jacobi}}))$ with simple purely imaginary spectrum, while $\operatorname{Re}(B_{2k+1})$ saturates $\mathcal{R} = 2k$ identically.
4. **Kernel-Certified Breaking of the Qubit $\le 2$ Barrier for All $N \ge 3$ (Theorem 4):** Working purely in $\mathbb{Z}[\omega]$ ($\omega^2+\omega+1=0$), an explicit $N=3$ chiral Weyl–Heisenberg witness achieves Rayleigh quotient $\lambda_{\max} \ge 18472/305$ and admits a 3-digit integer Cholesky plus pairwise $2\times 2$ sum-of-squares certificate for $M_{\mathrm{sym}} + 26 I_8 > 0$, certifying
   $$\mathcal{R}_3^{\mathrm{WH}} \ge \frac{9236}{3965} \approx 2.329382 > 2$$
   (exact witness ratio $2.379256$; continuous $N=3$ optimum $\approx 2.550223$), lifted via an exact $\mathfrak{su}(3) \hookrightarrow \mathfrak{su}(N)$ block embedding to $\mathcal{R}_N^{\max} \ge 9236/3965 > 2$ for all $N \ge 3$.
5. **Monochromatic $C_3$ Hyperbolic–Vandermonde Rigidity (Theorem 5):** Any single-mode $N=3$ Weyl–Heisenberg drive obeys $(X^2+Y^2+W^2)^3 \ge 54 X^2 Y^2 W^2$ and the sharp ceiling $\mathcal{R}_3^{\mathrm{mono}} = (1+\sqrt{3})/2 \approx 1.366025 < 2$.
6. **Cubic Trace Conservation & Immunity (Theorem 6):** $\operatorname{Tr}(M_{\mathrm{coh}}(K_{\mathrm{coh}}^* K_{\mathrm{coh}})) = \frac{1}{3}\operatorname{Tr}(M_{\mathrm{coh}}^3)$, and exact asymptotic curvature immunity holds iff $[D_\gamma, \mathrm{ad}_{iH}] = 0$.

## Verification

- **Lean 4.36.0 (`lean/`):** 18 standalone zero-Mathlib theorems (`-DwarningAsError=true`, `0 sorry`, `0 native_decide`, core axioms only), audited 1:1 in `lean/AuditAxioms.lean`.
- **Zero-Float Symbolic Python (`scripts/verify_zero_float.py` & `tests/`):** AST-audited exact rational / $\mathbb{Q}(\omega)$ SymPy verification (including full $6\times 6$ and $24\times 24$ Choi pencils, Sturm root isolation for $k=1,\dots,6$, exact $LDL^*$, and $\mathfrak{su}(3) \hookrightarrow \mathfrak{su}(4)$ embedding).
- **Isolated High-Precision Figure Generator (`scripts/compute_fig1_coords.py`):** 35-digit `mpmath` coordinates for Figure 1 (`data/fig1_coords.json`).

## License

- Manuscript (`paper/`): CC-BY-4.0
- Code and Lean 4 formalization (`lean/`, `scripts/`, `tests/`): MIT
