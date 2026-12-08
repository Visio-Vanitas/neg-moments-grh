# Standalone Preprint: Critical-Endpoint Negative Moments & Sharp Bounds for $M(x), L(x)$

Focused 19-page AMS preprint extracted from [`Visio-Vanitas/neg-moments-grh`](https://github.com/Visio-Vanitas/neg-moments-grh), directly addressing:

1. **Critical endpoint $k = 1/2$ of Gonek's (1989) negative moment conjecture** in the shift regime $\eta \ge c/\log T$ under RH: $I_{-1/2}(\eta, T) \asymp_c \eta^{-1/4}$ (closing the quasi-polylogarithmic gap left at $k = 1/2$ by Bui–Florea–Heycock, [`arXiv:2610.27591v1`](https://arxiv.org/abs/2610.27591v1), Theorem 1.2).
2. **Critical endpoint $k = 1$ over primitive conductors $\mathcal{F}(Q)$** under Dirichlet GRH ($\mathbb{E}_{\mathcal{F}(Q)}|L(1/2+\eta+it,\chi)|^{-2k} \ll_{k,c} \eta^{-k^2}$ for $0 < k \le 1$, plus Hölder $O_m(Q b^{-m/(m+1)})$ and Mertens $O((Q/b)(\log\log 3Q)^2)$ exceptional-modulus counts) and **density-free single-modulus hybrid negative moments** (sharp $0 < r \le \theta \le 1$ and supercritical $r = 1 > \theta$).
3. **Sharp RH bounds for $M(x), L(x)$, and reciprocal sums** ($\sqrt{x}\exp(C\sqrt{\log x}/\log\log x)$, saving $\sqrt{\log\log x}$ inside the exponent over Bui–Florea–Heycock, Theorem 1.4), paired with an **unconditional curved-contour obstruction** showing scalar block-tail inputs alone cannot pass $\sqrt{\log x}/\log\log x$.

All theorems stated in this preprint are **100% end-to-end formally verified in Lean 4 (`v4.36.0`)** inside [`../lean/`](../lean/) under standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Files
- Compiled PDF (19 pages, 0 errors, 0 warnings, 0 overfull boxes): [`main.pdf`](main.pdf)
- LaTeX source: [`main.tex`](main.tex) and [`sections/`](sections/)
- Isolated-compile-tested arXiv upload bundle: [`arxiv-bundle/critical_negative_moments_arxiv.tar.gz`](arxiv-bundle/critical_negative_moments_arxiv.tar.gz)
