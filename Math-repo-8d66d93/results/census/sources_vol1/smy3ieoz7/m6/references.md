# References and provenance

This file separates classical/known material from results derived or checked in this report (`report.md`). No claim of literature priority is made.

**Note on verification of bibliographic data.** During this run the platform web-search provider returned HTTP 402 (payment required), so no web search was available. The arXiv identifiers and journal references for the arXiv entries below were checked against the public arXiv API (`export.arxiv.org/api/query`) on 2026-12-25. Book references are standard citations and were not re-verified online.

## A. Classical / known results used

### Fractional quantum mechanics and space-fractional Schrödinger equations

1. N. Laskin, *Fractional quantum mechanics and Lévy path integrals*, Phys. Lett. A **268** (2000) 298–305; arXiv:hep-ph/9910419.
2. N. Laskin, *Fractional quantum mechanics*, Phys. Rev. E **62** (2000) 3135–3145; arXiv:0811.1769.
3. N. Laskin, *Principles of Fractional Quantum Mechanics*, arXiv:1009.5533 (review; treats the free kernel in terms of Fox H-functions, the fractional infinite well, the delta-potential bound state, the fractional harmonic oscillator, and the Lévy path integral approach).
4. N. Laskin, *Time Fractional Quantum Mechanics*, Chaos, Solitons & Fractals **102** (2017) 16–28 (DOI 10.1016/j.chaos.2017.04.010); arXiv:1703.00301. (Background only; time-fractional equations are not analysed in `report.md`.)
5. Y. Wei, *The quantum mechanics based on a general kinetic energy*, Int. J. Sci. Res. **4** (2015) 121–143; arXiv:1602.05844. (Background/criticism of naive continuity-equation discussions for general kinetic operators; not used as a mathematical input here.)

### Fractional Laplacian, Lévy processes, Dirichlet forms

6. J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press, 1996. (Symmetric \(\alpha\)-stable processes, subordinators, Lévy–Khintchine representation, potential theory.)
7. K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press, 1999.
8. D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed., Cambridge University Press, 2009. (Generators, Lévy measures, Feynman–Kac semigroups.)
9. R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, de Gruyter Studies in Mathematics 37, 2010/2012. (Complete monotonicity, Bernstein's theorem, subordinators, fractional Laplacian Dirichlet forms.)
10. R. M. Blumenthal and R. K. Getoor, *Markov Processes and Potential Theory*, Academic Press, 1968. (Potential theory of symmetric stable processes; point polar/recurrence thresholds.)
11. E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012) 521–573; arXiv:1104.4345. (Fractional Sobolev spaces, Sobolev embeddings, fractional Laplacian integral representation.)
12. N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972; E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press, 1970. (Riesz potentials / fractional integral representations.)
13. Formula for the Lévy kernel constant
   \[
   (- \Delta)^{\alpha/2}f(x)=C_{d,\alpha}\,\mathrm{P.V.}\!\int_{\mathbb R^d}\frac{f(x)-f(y)}{|x-y|^{d+\alpha}}dy,
   \quad
   C_{d,\alpha}=\frac{\alpha\,2^{\alpha-1}\Gamma((d+\alpha)/2)}{\pi^{d/2}\Gamma(1-\alpha/2)}
   \]
   is the standard fractional-Laplacian normalization (see e.g. Di Nezza–Palatucci–Valdinoci, and the references there). A self-contained derivation via Gaussian subordination is included as Lemma 1(b) and Theorem 2 of `report.md`; it is not claimed as new.

### Feynman–Kac, Brownian/stable heat kernels, operator theory

14. M. Kac, *On some connections between probability theory and differential and integral equations*, Proc. 2nd Berkeley Symp. Math. Statist. Probab. (1951) 189–215; I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991; Applebaum (above) for the Feynman–Kac formula for Markov processes. The formula for symmetric \(\alpha\)-stable processes used in Theorem 5 is the standard Feynman–Kac formula specialized to that Markov process.
15. M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis* and *II: Fourier Analysis, Self-Adjointness*, Academic Press, 1972/1975. (Spectral theorem, Stone's theorem, self-adjoint extensions, operator semigroups.)
16. W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991. (Bochner's theorem, positive-definite functions, Fourier transform of measures.)
17. The free propagator at \(\alpha=2\),
    \[
    K_{2,\tau}(z)=(4\pi i\tau)^{-d/2}e^{i|z|^2/(4\tau)},
    \]
    is the textbook free Schrödinger kernel; positivity of the heat kernel \(p_{\alpha,s}\) and the Gaussian subordination representation are standard properties of symmetric \(\alpha\)-stable processes (Bertoin; Sato; Applebaum; Schilling–Song–Vondraček).

### Fractional delta interactions

18. The one-dimensional fractional delta well and its bound state are discussed, for example, in Laskin's review arXiv:1009.5533 (section on the \(\delta\)-potential well) and in E. Capelas de Oliveira and J. Vaz, *Tunneling in Fractional Quantum Mechanics*, J. Phys. A: Math. Theor. **44** (2011) 185303, arXiv:1011.1948 (tunneling through delta/double-delta potentials; zero-energy transmission \(\cos^2(\pi/\alpha)\)). The exact bound-state formula (6.2) and the form-domain threshold \(\alpha>d\) are derived independently here and checked numerically; no priority claim is made.

## B. Results derived or checked in this report

The following are proved in `report.md` from the stated definitions and/or verified numerically in `verification.py` (output in `verification_output.txt`). They are not attributed to the literature; classical ingredients are those listed in Part A.

1. **Self-contained Fourier/Gaussian proof** of the integral identity (1.2) and the fractional-Laplacian constant (1.4), hence of the Lévy generator (1.5) and Dirichlet form (1.6). (The formula itself is classical; the proof included here is elementary and self-contained.)
2. **Explicit fractional heat kernel** (Theorem 3): strict positivity, Gaussian subordination (2.3), scaling (2.4), coincidence value
   \[
   p_{\alpha,s}(0)=\frac{2^{1-d}\Gamma(d/\alpha)}{\alpha\pi^{d/2}\Gamma(d/2)}s^{-d/\alpha}>0,
   \]
   and the explicit Cauchy/Poisson kernel (2.6).
3. **Sharp order limits** (Proposition 4): strong convergence of the Euclidean semigroup to the Brownian semigroup as \(\alpha\uparrow2\), and to \(e^{-s}I\) as \(\alpha\downarrow0\) (with distributional limit \(p_{\alpha,s}dz\to e^{-s}\delta_0\) and escaping mass \(1-e^{-s}\)). The \(\alpha\downarrow0\) mass-loss statement is a direct consequence of the multiplier representation; it is derived here explicitly.
4. **Feynman–Kac formula and Trotter path-integral convergence** (Theorem 5, Corollary 6, Proposition 7) for the fractional Schrödinger semigroup, including positivity improving for bounded real \(V\) and the discrete stable path-integral approximation.
5. **Exact real-time coincidence amplitude** (Theorem 8):
   \[
   K_{\alpha,\tau}(0)=\frac{2^{1-d}\Gamma(d/\alpha)}{\alpha\pi^{d/2}\Gamma(d/2)}
   \tau^{-d/\alpha}e^{-i\pi d/(2\alpha)}
   \]
   with reality criterion \(d/(2\alpha)\in\mathbb Z\), sign thresholds for \(\operatorname{Re}K_{\alpha,\tau}(0)\), the special values (4.5), and the full \(\alpha=2\) recovery (4.6).
6. **No-go theorem** (Theorem 10): no probability (or positive Borel) measure on \(\mathbb R^d\) has characteristic function \(e^{-i\tau|\xi|^\alpha}\) for \(\tau>0\), \(0<\alpha\le2\). Corollary 11 gives the finite-matrix witness and the reality/conjugation obstruction; Remark 5 corrects the positive-definite quadratic-form formulation and notes the elementary two-bump test.
7. **Point interaction threshold and exact bound state** (Theorem 12): point evaluation is bounded on \(H^{\alpha/2}(\mathbb R^d)\) iff \(\alpha>d\); in the only allowed case \(d=1,1<\alpha\le2\), the delta well has the unique bound state
   \[
   E_b=\left(\frac{g}{\alpha\sin(\pi/\alpha)}\right)^{\alpha/(\alpha-1)}D_\alpha^{-1/(\alpha-1)}
   \]
   with explicit Fourier eigenfunction (6.3) and no other negative eigenvalues.
8. **Dimensional consistency table** (Section 7) collecting the physical dimensions of every object in the report.
9. **Numerical verification** (Section 8; `verification.py`, `verification_output.txt`): evaluation of \(C_{d,\alpha}I_{d,\alpha}=1\), heat kernel positivity and Cauchy/Gaussian limits, coincidence amplitude against damped radial quadrature, non-Hermitian/negative-eigenvalue positive-definiteness witnesses, order-limit convergence, delta-well root versus closed formula, and a Monte Carlo Feynman–Kac comparison with deterministic Trotter split-step.

## C. Items intentionally not claimed

- No claim that space-fractional Schrödinger dynamics is physically correct or replaces standard quantum mechanics.
- No claim of priority for the constant (1.4), the subordination representation, the classical Feynman–Kac formula, the free \(\alpha=2\) kernel, or the delta-well formula.
- Time-fractional, nonlinear, relativistic, and open-system fractional equations are outside the scope of this report.
