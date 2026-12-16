# Sharp Phase Transition, Exact $K_4$-Free Turan Optimality, and Asymptotic Laws for Ky Fan $r$-Norms of $r$-Chromatic and $K_{r+1}$-Free Graphs

**Author:** Lluis Eriksson (2026)  
**Target Problems:** Vladimir Nikiforov (2016, *Linear Algebra and its Applications* 506, Section 3.5), Problems 3.28, 3.32, and 3.33.

## Main Results

1. **Theorem 1 (Exact $K_4$-Free Turan Optimality for All $n \ge 1$, and Critical Index $r = 4$):** For every $n \ge 1$ and every $K_4$-free graph $G$ of order $n$, $\|G\|_{[3]} \le \|T(n,3)\|_{[3]}$ with equality if and only if $G \cong T(n,3)$. For $r = 4$, every $K_5$-free graph of order $n$ satisfies $\|G\|_{[4]} \le \frac{3}{2}n$, with equality iff $4 \mid n$ and $G \cong T(n,4)$.
2. **Theorem 2 (Sharp Phase Transition at $r = 4/5$ and Universal Breakdown for Every $r \ge 5$):** Weighted blowups $G_r(A,B,C)$ of the complement of the subdivided star $S(2^{r-1})$ satisfy $\chi = \omega = r$ and, at $(A,B,C) = (20r, 1, 20r-1)$, strictly exceed $2(1 - 1/r)n$ for every $r \ge 5$ via an all-positive shifted polynomial certificate. At $r = 5$, the explicit $82$-vertex graph $G_5(14,1,16)$ attains $\|G_5(14,1,16)\|_{[5]} > 131.2013 > 131.2 = \frac{8}{5}\cdot 82$.
3. **Theorem 3 (Global Ceiling Attainment for $r = 4^k$ and $\frac{1}{2}\sqrt{r}$ Asymptotics):** The limits $\alpha_r^{\mathrm{chrom}} = \alpha_r^{\mathrm{part}} \le \alpha_r^{\mathrm{Tur}} \le \frac{1+\sqrt{r}}{2}$ exist for all $r \ge 2$, attain the global ceiling identically for all $r = 4^k$ ($k \ge 1$) via an explicit Sylvester-Clebsch Kronecker family, and satisfy $\lim_{r\to\infty} \alpha_r^{\mathrm{chrom}}/\sqrt{r} = \lim_{r\to\infty} \alpha_r^{\mathrm{Tur}}/\sqrt{r} = \frac{1}{2}$ via Paley blowups.
4. **Theorem 4 (Problem 3.32 Across All $r \ge 2$):** Complete resolution for all even $r \ge 2$ ($\sqrt{2rm} - r < f_r(m) \le \sqrt{2rm}$ with equality on $(r/2)K_{t,t}$), universal breakdown of Turan optimality for all odd $r \ge 3$ via $(k-1)K_{t,t} \cup (C_5 \otimes J_s)$ (plus an explicit $8$-vertex $15$-edge $K_4$-free witness at $r=3$), and spectral-moment ceilings below $\sqrt{6m}$ for signatures $(+,-,-)$ and $(+,+,+)$ at $r = 3$.

## Verification Layers

- `verify/verify_zero_float.py`: AST `(0,0,0)` zero-float exact-Q and FLINT-Arb verification.
- `verify/hp_check.py`: Independent 60-digit `mpmath` verification (`HP_ALL_PASS`).
- `verify/check_constant_parity.py`: Digit-for-digit parity between `paper/main.tex`, `verify/verify_zero_float.py`, and `lean/NikiforovKyFan.lean`.
- `tests/test_all.py`: `pytest -W error` test suite with adversarial negative controls.
- `lean/NikiforovKyFan.lean`: Lean 4.36.0 `Init`-only formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly in `{propext, Quot.sound}`).
- `paper/main.tex` & `paper/main.pdf`: Full self-contained manuscript.