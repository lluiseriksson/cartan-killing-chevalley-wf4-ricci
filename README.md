# Closing the Cartan–Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy

**AIRR Record:** [`ARR-2026-1YEPNQ1A288J6A8S` v1](https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT

## Main Results

1. **Unconditional All-Rank Closure of Symplectic $C_n$ ($n \ge 2$) and Orthogonal $B_n$ ($n \ge 3$):**
   - Complete $(\mathbb{Z}/2\mathbb{Z}) \times W(B_{n-2})$ block diagonalization of $M^{(e_1+e_2)}(C_n)$ into two $3\times 3$ blocks $Q_\pm^{(S)}(C_n)$ (all six Sylvester minors strictly positive $\forall n \ge 3$) and four positive linear scalars, certifying $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{\Phi(C_n)}) = -\frac{1}{4}+\frac{1}{n(n+1)}$ globally for all $n \ge 2$.
   - Complete decomposition of $Q_{\mathrm{even}}(B_n)^\perp$ ($Q_{\mathrm{odd}}$ + 4 scalars) and $M^{(e_1)}(B_n)$ (three exact $W(B_{n-1})$ $2\times 2$ blocks $Q_S^{\mathrm{triv}}, Q_S^{\mathrm{odd}}, Q_S^{\mathrm{even}}$), every one strictly exceeding $\frac{n-2}{2} > \lambda_{\min}(Q_{\mathrm{even}}(B_n))$ for all $n \ge 3$, completing all nine Cartan–Killing families unconditionally.
2. **Unified Weighted $C_n(p)$ Law and the Cartan–Killing Chevalley Sign Dichotomy:**
   - Unified all-$(n,p)$ law on $C_n$: $\lambda_0(C_n; p) = -\frac{n^3 p + n p^3 - 2np - 4n - 2p^2 + 6}{4n(n^2+p^2-2)} \to -\frac{p}{4}$ ($p=1$ unweighted, $p=2$ root-length, $p=4$ Chevalley).
   - Unbounded linear negative collapse of Chevalley-weighted $B_n$: $-n + \frac{5}{2} < \lambda_{\min}(Q_S^{\mathrm{triv}}(B_n^{\mathrm{Chev}})) < -n + 3$ ($\forall n \ge 4$), with orbit crossover at $n = 4$.
   - Exact algebraic minimal polynomials and quartic critical thresholds on $G_2$ ($\lambda_c \approx 1.544547$, Chevalley $\approx -3.749426$) and $F_4$ ($\lambda_c \approx 2.752617$, Chevalley $\approx -0.999265 \in (-1,0)$), proving that under canonical Chevalley weights $r_{\alpha\beta} = \frac{1}{2}N_{\alpha,-\beta}^2$, $\mathfrak{g}$ is simply-laced **if and only if** $\kappa_{\mathrm{BE}}^{\mathrm{cb}} \ge 0$.
3. **Self-Dual $W(F_4)$ RG Shell-Coupling Bridge $G_{\mathrm{RG}}(F_4; g)$:**
   - Deleting the $72$ symmetry-breaking $90^\circ$ short–short edges restores full $48$-vertex $\operatorname{Aut}(F_4) = W(F_4)\rtimes\mathbb{Z}/2\mathbb{Z}$ transitivity, guarantees $\lambda_{\min}(Q_{\mathrm{RG}}(g)) > 0$ for all $g > 0$, gives exact piecewise-linear Laplacian gap $\lambda_{\mathrm{gap}}(g) = \min(6g,\, 2 + (3 - \frac{3\sqrt{2}}{2})g)$, and peaks in the dipole regime at $g^* \approx 2.703$ with $\kappa/\lambda_{\mathrm{gap}} \approx 0.6864$ ($+126\%$ over unweighted $F_4$, $+73\%$ over pure $D_4$).

## Dual Machine Verification (CI Green)

- **Layer 1 (Lean 4.36.0, standalone `Init`-only):** `lean/CartanKillingClosureChevalleyRicci.lean` — 22 theorems, `-DwarningAsError=true`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
- **Layer 2 (Zero-Float Exact $\mathbb{Q}$ Python):** `verify/verify_zero_float.py` — 6 suites, `ZERO_FLOAT_AST_CLEAN`, deterministic digest `master_sha256 = d3dce22b8b4e55a8637f995627bc9a9c06ee933d9b5fa81d3b6306e3238ba488`.

```bash
lean -DwarningAsError=true lean/CartanKillingClosureChevalleyRicci.lean
python3 verify/verify_zero_float.py
```
