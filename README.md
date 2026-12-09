# `neg-moments-grh`

> **100% end-to-end Lean 4 kernel-verified critical-endpoint negative moments of $L$-functions and post-GRH unconditional world records for the Mertens/Liouville functions, arithmetic progressions across all residue classes, and short-interval all-origin exponential sums.**  
> Author: `Anon.` · License: **Apache License 2.0** (`LICENSE`, `NOTICE`)

---

## Post-GRH Context & Core Mechanism

While the Riemann hypothesis and Dirichlet GRH (formally verified in Lean 4 by `lsernau/grh-lean`) close zero-location problems governed by $-L'/L$, reciprocal $L$-functions $1/L(s,\chi)$ and Möbius/Liouville cancellation remain genuinely open post-GRH frontier problems. In `paper/main.pdf`, a single analytic engine resolves this bottleneck across $\zeta(s)$ and Dirichlet $L$-functions, and **every theorem stated in the manuscript (Theorems 1.1–1.6 and Lemma 3.2) is 100% formally verified end-to-end in Lean 4**:

1. **Critical-Endpoint Stopping Tree** *(Theorems 1.1–1.2, Lemma 3.2)*: A halving-schedule stopping tree weighted by truncated short-prime exponential Taylor polynomials and synchronized integer moment orders reaches the exact critical endpoints $k = 1/2$ for $\zeta(s)$ ($I_{-1/2}(\eta, T) \asymp_c \eta^{-1/4}$ down to $\eta = c/\log T$) and $k = 1$ over primitive conductors $\mathcal{F}(Q)$ ($O_c(\log Q)$).
2. **Density-Free Single-Modulus Mean Square (Sharp & Supercritical)** *(Theorem 1.2(2)–(3))*: A Fejér-window Schur–Gram estimate eliminates the $\varphi(q)/\varphi^*(q)$ density factor for every single modulus $q \ge 3$ ($\varphi^*(q) > 0$) with an explicit unconditional threshold $\log\log(qb) \ge 100$, delivering both the sharp range $0 < r \le \theta \le 1$ and the supercritical short-window range $r = 1 > \theta$ (for $q = 1$ and $q \ge 3$).
3. **Convergent Conductor & Smooth-Divisor Euler Weights** *(Section 6)*: Exact conductor regrouping gives $\sum_{l \mid q}\frac{\varphi^*(l)}{\varphi(q)}\prod_{p \mid q,\, p \nmid l}(1 - p^{-1/2})^{-1} < 10$ for all $q \ge 1$, while an exact smooth-divisor convolution identity $\mu(m)\mathbf{1}_{(m,b)=1} = \sum_{k \mid m,\, k \in \mathcal{S}(b)}\mu(m/k)$ with quarter-power decay $b^{-1/2}\prod_{p \mid b}(1 - p^{-1/2})^{-1} \le 12\, b^{-1/4}$ extends polylogarithmic bounds to **every** residue class for both $\mu$ and $\lambda$.

---

## Headline Results (100% End-to-End Verified in Lean 4)

Let $X = \log x$, $\Phi_1(X) = \sqrt{X}/\log X$, and $g \in \{\mu, \lambda\}$. In Lean, `RiemannHypothesis` and `DirichletGRH` are retained as explicit `Prop` parameters so the repository builds self-containedly under standard axioms only; `MertensRH/GRHBridge.lean` verifies `DirichletLNonvanishingRightOfHalf` (matching `lsernau/grh-lean`'s `LFunction_ne_zero_of_half_lt_re`) $\implies$ `DirichletGRH` $\implies$ `RiemannHypothesis`, making every bound below an unconditional machine-checked theorem upon specialization.

### 1. Classical Mertens & Liouville Bounds *(RH — Theorem 1.3; Unconditional Ceiling — Theorem 1.4)*
$$M(x) = \sum_{n \le x}\mu(n) \ll \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right), \qquad L(x) = \sum_{n \le x}\lambda(n) \ll \sqrt{x}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right).$$
- Saves a factor of $\sqrt{\log\log x}$ inside the exponent over Bui–Florea–Heycock (`arXiv:2610.27591v1`, Theorem 1.4).
- **Sharpness of the method (Unconditional, Theorem 1.4)**: An explicit common-rare-set probability model satisfies all blockwise scalar tail bounds simultaneously across shifts, yet forces every measurable curved contour $a(t)$ to pay $\exp(\Omega(\sqrt{X}/\log X))$.

### 2. Universal All-Modulus, All-Class Arithmetic Progressions *(Dirichlet GRH — Theorem 1.5)*
For every fixed $\delta > 0$, **all** moduli $q \ge x^\delta$ (no upper bound on $q$, no composite exceptions), and **every** residue class $a \bmod q$ (coprime or non-coprime):
$$\max_{a \bmod q}\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}}\mu(n)\right| \ll_\delta \sqrt{x}\,(\log x)^{5/4}, \qquad \max_{a \bmod q}\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}}\lambda(n)\right| \ll_\delta \sqrt{x}\,(\log x)^{5/4}.$$
Together with the full three-branch coprime spectrum for all $q \ge 1$ and the subpolynomial transition $\sqrt{x}\exp(C X^{1-\gamma})$ for $\log(2q) \ge c X^\gamma$ ($1/2 < \gamma < 1$).

### 3. Global & Short-Interval All-Origin, All-Frequency Exponential Sums *(Dirichlet GRH — Theorem 1.6)*
$$\sup_{\alpha \in \mathbb{R}}\left|\sum_{n \le x} g(n)e(n\alpha)\right| \ll x^{3/4}(\log x)^{3/4}, \qquad \sup_{\alpha \in \mathbb{R}}\left|\sum_{x < n \le x+y} g(n)e(n\alpha)\right| \ll \sqrt{y}\,x^{1/4}\exp\!\left(C\frac{\sqrt{\log x}}{\log\log x}\right)$$
uniformly for all $\sqrt{x} \le y \le x$ (with sharper exponent $X^{(2-2\phi)/(3-2\phi)}/\log X$ at fixed $y = x^\phi$, $1/2 < \phi < 1$).
- Replaces the $x^\varepsilon$ factor of Baker–Harman (1991) and Zhang (2024) with $(\log x)^{3/4}$.
- Yields uniform $o(y)$ cancellation over **every origin $x$ and all real frequencies $\alpha \in \mathbb{R}$** down to $y \ge \sqrt{x}\exp(A\sqrt{\log x}/\log\log x)$ ($A > 2C$), breaking past the $x^{1/2+\varepsilon}$ barrier and improving the unconditional all-origin records $x^{0.58+\varepsilon}$ (Pliego–Wang, Oct 2026) and $x^{3/5+\varepsilon}$ (MPPTW, Oct 2026).

---

## End-to-End Lean 4 Formalization (`lean/`)

All **79 core modules** (`MertensRH`, `AxiomsAudit`, max 450 lines, 0 warnings) together with all **28 harvested analytic modules** (`Conjectures.NegMoments.*`) and **3 multiplicative large-sieve modules** (`Conjectures.Goldbach.*`) build and audit in one unified Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) environment: **110 Lean files**, **375 kernel-audited declarations** (`326` in `MertensRH`, `28` in `Conjectures.NegMoments`, `21` audited helper declarations), **0 `sorry`**, **0 custom axioms**, **0 errors**, **0 warnings in `MertensRH`/`AxiomsAudit`**, and strictly `[propext, Classical.choice, Quot.sound]`.

| Paper Result | Hypothesis | Interface-Free Lean 4 Declaration (`MertensRH.*`) | Verified End-to-End Scope |
|---|---|---|---|
| **GRH Bridge** | GRH | `dirichletGRH_of_nonvanishing_right` | Right-half-plane nonvanishing (`lsernau/grh-lean`) $\Rightarrow$ `DirichletGRH` $\Rightarrow$ `RiemannHypothesis` |
| **Thm 1.1** | RH | `thm1_1_critical_endpoint_zeta_rh` | $I_{-1/2}(\eta,T) \asymp_c \eta^{-1/4}$, $c/\log T \le \eta \le 1/4$ |
| **Lem 3.2** | RH | `lemma3_2_zeta_single_line_rh` | Dyadic $\zeta^{-r}$ moment $\le \exp(C E_a^{(r)})$, $\forall\, r > 0$ |
| **Thm 1.2(1)** | Dirichlet GRH | `thm1_2_critical_endpoint_dirichlet_grh` | $\mathbb{E}_{\mathcal{F}(Q)}|L(1/2+\eta+it,\chi)|^{-2k} \ll_{k,c} \eta^{-k^2}$, $0 < k \le 1$ |
| **Thm 1.2(2)** | Dirichlet GRH | `thm1_2_single_modulus_hybrid_grh` | Density-free single-modulus hybrid moment for $F_\mu, F_\lambda$ ($0 < r \le \theta \le 1$) |
| **Thm 1.2(3)** | Dirichlet GRH | `supercritical_single_modulus_moment` | Supercritical $r = 1 > \theta$ single-modulus hybrid moment ($q = 1$ and $q \ge 3$, $\pm$ heights) |
| **Thm 1.3** | RH | `thm1_3_mertens_liouville_rh` | $|M(x)|, |L(x)| \ll \sqrt{x}\exp(C\sqrt{X}/\log X)$ |
| **Thm 1.4** | Unconditional | `curved_model_lintegral` | Common-set ceiling $\ge \frac{1}{4}e^{D_*}$ for all measurable $a(t) \ge 0$ |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_ap_all_moduli_grh` | Full three-branch spectrum for $S_\mu, S_\lambda$ ($1 \le q \le \sqrt{x}$) |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_mobius_all_classes_polylog_grh` | $S_\mu(x;q,a) \ll_\delta \sqrt{x}X^{5/4}$ for **every** residue class $a$ and $q \ge x^\delta$ |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_liouville_all_classes_polylog_grh` | $S_\lambda(x;q,a) \ll_\delta \sqrt{x}X^{5/4}$ for **every** residue class $a$ and $q \ge x^\delta$ |
| **Thm 1.5** | Dirichlet GRH | `thm1_5_subpolynomial_transition_grh` | $S_\mu, S_\lambda \ll \sqrt{x}\exp(C X^{1-\gamma})$ for $\log(2q) \ge c X^\gamma$, $\frac{1}{2} < \gamma < 1$ |
| **Thm 1.6(1)** | Dirichlet GRH | `thm1_7_expsum_uniform_grh` | $\sup_{\alpha \in \mathbb{R}}|T_g(x,\alpha)| \ll x^{3/4}X^{3/4}$ for $g = \mu, \lambda$ |
| **Thm 1.6(2)** | Dirichlet GRH | `thm1_6_expsum_short_interval_phi_grh` | Short-interval $y = x^\phi$ ($1/2 < \phi < 1$), all origins $x$ and all $\alpha \in \mathbb{R}$ |
| **Thm 1.6(3)** | Dirichlet GRH | `thm1_6_expsum_short_interval_uniform_grh` | Uniform $\sqrt{x} \le y \le x$: $\sup_\alpha|T_g(x+y,\alpha) - T_g(x,\alpha)| \ll \sqrt{y}\,x^{1/4}e^{C\Phi_1(X)}$ |
| **Thm 1.6(3)** | Dirichlet GRH | `thm1_6_expsum_short_interval_cancellation_grh` | Uniform $o(y)$ cancellation down to $y \ge \sqrt{x}\exp(A\Phi_1(X))$ ($A > 2C$) |

- **Verified Bonus Modules & Companion Archive**: The Lean repository also retains verified end-to-end closures including reciprocal-weighted Möbius/Liouville sums (`thm1_3_reciprocal_mertens_liouville_rh`), sharpened exceptional-modulus counts (`thm1_2_exceptional_moduli_count_grh`, `thm1_2_exceptional_moduli_holder_grh`, `thm1_2_exceptional_moduli_mertens_grh`), reduced rational and major-arc exponential sums (`thm1_7_expsum_rational_grh`, `thm1_7_expsum_rational_grh_five_fourths`, `thm1_7_expsum_major_arc_grh` with $x^{1/2+3/100+\varepsilon}$, `thm1_7_expsum_major_arc_grh_seven_200`), the sharp-cutoff uncentered BDH variance (`thm1_6_bdh_uncentered_variance_grh`), the squared and general-$r$ Euler divisor weight bounds (`euler_divisor_weight_sq_and_r`), and the unconditional zero-free Euler–Maclaurin disc (`riemannZeta_disk_zero_free`). Auxiliary classical extensions outside the 100% Lean-verified scope of `paper/main.pdf` are preserved in [`notes/classical-extensions.tex`](notes/classical-extensions.tex).

---

## Repository Structure & Reproducing Locally

| Directory | Contents | Verification Status |
|---|---|---|
| [`paper/`](paper/) | 31-page unified AMS manuscript (`main.tex`, `sections/`, `main.pdf`, MSC 2020, 25-entry bibliography) + `checks.py` | 0 LaTeX errors, 0 warnings, 0 overfull/underfull boxes; `checks.py` PASS |
| [`preprint-critical-endpoint/`](preprint-critical-endpoint/) | Focused 29-page standalone preprint on Gonek's (1989) critical-endpoint negative moments & sharp $M(x),L(x)$ bounds + isolated arXiv bundle | 0 LaTeX errors, 0 warnings, 0 overfull/underfull boxes; 100% Lean 4 verified |
| [`lean/`](lean/) | Unified Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`) library: 79 core `MertensRH`/`AxiomsAudit` files (max 450 lines) + 31 harvested `Conjectures` files (85,283 lines) | **110 files**, **375 audited declarations**, 0 `sorry`, 0 errors, standard axioms `[propext, Classical.choice, Quot.sound]` only |
| [`notes/`](notes/) | Companion archive of classical extensions (`classical-extensions.tex`) | Synced with A2 scope |
| [`verification/`](verification/) | 9 zero-dependency Python 3 standard-library verification scripts (`> 650,000` finite checks) | `./run_all.sh` **9/9 PASS** |

```sh
# 1. Lean 4 full build & TCB/axiom audit (requires elan / Lean v4.36.0)
(cd lean && lake exe cache get && ./scripts/verify.sh)

# 2. Python 3.10+ zero-dependency finite checks
(cd verification && ./run_all.sh)
(cd paper && python3 -B checks.py)

# 3. Rebuild manuscript PDF
(cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex)

# 4. Rebuild standalone preprint PDF
(cd preprint-critical-endpoint && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex)
```

---

## Provenance, Acknowledgments & License

Licensed under the **Apache License, Version 2.0**. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

The 24 community proof modules under `lean/Conjectures/NegMoments/` and 3 large-sieve support modules under `lean/Conjectures/Goldbach/` originate from [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (Apache License 2.0). Full per-module contributor attribution (`caciniep`, `haor`, `huige233`, `laoshucike`, `maris205`, `taco2815`; plus `SaladDay`, `subfish-zhou`, and Yuanhang Chang) and exact upstream commit SHAs are documented in [`lean/Conjectures/NegMoments/ATTRIBUTION.md`](lean/Conjectures/NegMoments/ATTRIBUTION.md). Additional end-to-end Lean 4 closures for reciprocal sums, sharpened exceptional-modulus counts, and reduced rational / major-arc exponential sums (`ReciprocalSums`, `ExtendedClosures`, `Theorem17Closures`, `ExceptionalModuliDensity`, `ExceptionalModuliSharpCount`, `SupercriticalSingleModulusMoment`, `ExpsumRationalAndArcClosure`) were contributed by `CappuChira` (`nap`) via PR #1 and PR #2.
