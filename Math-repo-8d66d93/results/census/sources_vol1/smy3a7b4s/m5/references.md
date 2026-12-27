# References and provenance

This file separates standard/classical tools, prior accepted inputs of the project (used, not re-proved), and the results proved in this member report. No claim of literature priority is made; web search was not needed for the self-contained proofs.

## 1. Classical tools used

- **Fourier analysis / Plancherel on the torus and on $\mathbb R$**: periodic convolution, Fourier series of piecewise-linear waves, cosine/sine transforms, Riemann–Lebesgue lemma.
- **Bernstein's theorem for completely monotone functions** (equivalence with Laplace transforms of positive measures): standard references D. V. Widder, *The Laplace Transform* (1941); R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (2nd ed., de Gruyter, 2012).
- **Bochner's theorem for continuous positive-definite functions** (representation as Fourier transform of a finite positive measure): standard harmonic analysis (S. Bochner 1932; e.g. G. B. Folland, *A Course in Abstract Harmonic Analysis*). Used in Proposition 4.5.
- **Positive-real/Herglotz–Poisson representation** for bounded analytic functions in a half-plane: standard Herglotz–Nevanlinna theory; used only through the Poisson formula in Propositions 3.1–3.2.
- **Mittag–Leffler functions** and the standard Laplace identity $\mathcal L\{E_\alpha(-\lambda t^\alpha)\}(p)=p^{\alpha-1}/(p^\alpha+\lambda)$: R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag–Leffler Functions, Related Topics and Applications* (Springer, 2014); F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity* (Imperial College Press, 2010).
- **Pollard's complete-monotonicity theorem** for $E_\alpha(-x)$ with $0<\alpha\le1$ (quoted as a standard fact in the relaxation-modulus remark after Theorem 5.3).
- **Riemann zeta function** values/series (Euler product for the odd-subseries identity, $\zeta(2)=\pi^2/6$).
- Standard elements of linear viscoelasticity (storage/loss moduli, Boltzmann superposition, Kramers–Kronig sum rules): F. Mainardi (2010); R. M. Christensen, *Theory of Viscoelasticity* (2nd ed., 1982); survey `results/fractional_calculus_survey.tex`, §"Viscoelasticity and hereditary mechanics", equations (springpot), (storage-loss).

## 2. Prior accepted project inputs used

All paths are relative to the project root.

- `.ultramath/smy38lic5/m8/report.md` — **P73-8** (first-wave Open Problem 7.3, physical admissibility):
  - Theorem 1: work passivity $Q_G(u)\ge0\ \Leftrightarrow\ C_G(\omega)\ge0$ ($\Leftrightarrow E''=\omega C_G\ge0$), and Abel-damping extension.
  - Theorem 2: convex positive relaxation kernels are passive; convex $\not\Rightarrow$ CM (triangular density).
  - Theorem 3 and §4: the positive non-CM Sonine pair of P73-5 and its strict passivity threshold $\alpha>\alpha_c$; used as an inherited example, not re-proved.
  - Theorem 4: Sonine $\leftrightarrow$ complete Bernstein $\leftrightarrow$ positive CM pair; Theorem 5 scale–Sonine rigidity.
  - Example 7.1: uniform density $G=\mathbf1_{(0,1)}$ has $E'=1-\cos\omega\ge0$ and $E''=\sin\omega<0$ on $(\pi,2\pi)$; used for the reverse separation in Corollary 3.5.
  - §9.2 item 3: the open gap "clean positive-kernel example with $E''\ge0$ but $E'<0$ somewhere", resolved here by Theorem 3.4.
- `.ultramath/smy38lic5/m5/report.md` — **P73-5** (first-wave Open Problem 7.3, member m5):
  - Lemma 1.1: local boundedness obstruction for Sonine pairs; used to exclude $G_*$ and bounded kernels from $\mathcal L_1$.
  - The positive non-CM pair $\widehat\kappa=p^{\alpha-1}(p+b)/(p+a)$, $\widehat k=p^{-\alpha}(p+a)/(p+b)$; cited via P73-8 §4.
- `results/open_problem_7_3_findings.md` — synthesis of P73 findings; identifies the physical-admissibility dictionary and the open gap resolved here (positive kernel with $E''\ge0$ but $E'<0$).
- `results/open_problem_7_2_findings.md` (and `results/fractional_calculus_survey.tex`) — background definitions of Sonine pairs, $C_{-1,0}$, $\mathcal L_1$, and viscoelastic models.

No result of this report depends on a web source.

## 3. Results proved in this report (not inherited)

1. **Theorem 2.1 / Corollaries 2.2, 2.3**: exact Fourier formula for cycle work under arbitrary $T$-periodic $H^1$ slip, $W_T=4\pi\sum_{n\ge1}nE''(n\omega)|\varepsilon_n|^2$, and its consequences for passivity and harmonic traction–strain ellipses.
2. **Proposition 2.5**: Abel-damping extension of the cycle formula to the power kernel $h_{1-\alpha}$ under $\sum n^{1+\alpha}|\varepsilon_n|^2<\infty$.
3. **Propositions 3.1–3.2**: the two positive-real criteria ($\widehat G$ positive real $\Leftrightarrow$ loss passivity; $E$ positive real $\Leftrightarrow$ storage positivity in the bounded analytic class).
4. **Theorem 3.4 / Corollary 3.5**: explicit continuous positive compactly supported kernel $G_*$ (autocorrelation of $\mathbf1_{[0,1]}+\mathbf1_{[2,3]}$) with $C_{G_*}\ge0$ everywhere but $E'_{G_*}(2\pi/3)=2-15\sqrt3/(4\pi)<0$; incomparability of the two positive-real conditions even on positive kernels.
5. **Theorem 4.1 / Corollary 4.2**: exact Maxwell–Wiechert free-energy/dissipation identity, springpot continuum free energy and harmonic averages $\langle\Psi\rangle=A^2E'/4$, $\langle D\rangle=A^2\omega E''/2$.
6. **Theorem 4.3**: any finite-dimensional (or Hilbert-space) first-order internal-variable model with positive quadratic free energy that is self-adjoint in the energy metric has a completely monotone relaxation modulus; inertia/skew part is necessary for non-CM passive dissipative kernels.
7. **Proposition 4.4**: explicit passive dissipative non-CM kernel from a damped oscillator, with positive free energy and dissipation.
8. **Proposition 4.5**: every continuous work-passive $L^1\cap C$ kernel with $G(t)\to0$ admits a lossless conservative positive-energy realization via Bochner's theorem.
9. **Proposition 5.1**: Kramers–Kronig moment sum rules for the loss and storage moduli.
10. **Corollary 5.2 and Theorem 5.3**: exact damping integral $\int_0^\infty E''(\omega)\omega^{-1}d\omega=\pi E_1/2$ for fractional Zener/Maxwell, exact loss and loss-tangent peak laws and their monotonicity in fractional order $\alpha$.
11. **Theorem 6.1 and Proposition 6.2**: exact triangular hysteresis area for the springpot involving $\zeta(3-\alpha)$, and exact finite monotone-ramp work.
12. **Section 6.3**: exact algebraic cycle-energy comparison between a rate-independent Coulomb slider and the linear fractional contact (4FA vs $\pi A^2E''(\omega)$), included only as a benchmark and not as a study of the Coulomb inclusion.

## 4. Verification files

- `verify.py` — symbolic (sympy) and high-precision numerical (mpmath) checks of all exact formulas, the new counterexample, the fractional-model peak formulas, the damping integral, and the damped oscillator.
- `verify_output.txt` — saved output of `python3 verify.py`.
