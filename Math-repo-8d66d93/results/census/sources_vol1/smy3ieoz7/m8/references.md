# References and separation of classical vs derived results

No priority is claimed for any result in `report.md`. The list below separates the classical inputs from the consequences proved in this report; standard textbook facts are included to make the hypotheses checkable.

## A. Classical results and background used (not derived here)

1. **Sharp fractional Hardy inequality and its constant.**
   - I. W. Herbst, *Spectral theory of the operator $(p^2+m^2)^{1/2}-Ze^2/r$*, Comm. Math. Phys. **53** (1977), 285–294.
   - K. Bogdan and B. Dyda, *The best constant in a fractional Hardy inequality*, Math. Nachr. **284** (2011), 685–701.
   These establish Lemma 3(a): for $0<\alpha<d$,
   $$
   \langle f,(-\Delta)^{\alpha/2}f\rangle
   \ge 2^\alpha
   \frac{\Gamma((d+\alpha)/4)^2}{\Gamma((d-\alpha)/4)^2}
   \int_{\mathbb{R}^d}\frac{|f(x)|^2}{|x|^\alpha}\,dx,
   $$
   with sharp constant and non-attainment. At $\alpha=2$ this is the classical Hardy inequality with $((d-2)/2)^2$.
   - R. L. Frank, E. H. Lieb, and R. Seiringer, *Hardy–Lieb–Thirring inequalities for fractional Schrödinger operators*, J. Amer. Math. Soc. **21** (2008), 925–950 (further fractional Hardy/CLR results and context).

2. **Fractional Laplacian, Sobolev spaces, extension and nonlocality.**
   - L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*, Comm. Partial Differential Equations **32** (2007), 1245–1260.
   - E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. **136** (2012), 521–573.
   Used for the definition of $T_\alpha=(-\Delta)^{\alpha/2}$ as the Fourier multiplier $|\xi|^\alpha$ on $H^\alpha(\mathbb{R}^d)$ and the form domain $H^{\alpha/2}(\mathbb{R}^d)$.

3. **Self-adjointness, KLMN, min–max and essential spectrum.**
   - M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (KLMN theorem, form sums).
   - M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, Academic Press, 1978 (min–max principle, Weyl criterion, relatively compact perturbations).
   - E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Amer. Math. Soc., 2001 (Hardy/Sobolev inequalities and variational arguments).

4. **Weyl law for confining pseudo-differential forms.**
   - M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Springer, 2001.
   - H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, Springer, 1987.
   These give the classical phase-space asymptotics used in Theorem 3(4); the exact constant in (3.17) is obtained there by the elementary phase-space integral, and its dependence on $\kappa,g$ follows from the exact scaling (3.13) proved here.

5. **Background on fractional Schrödinger equations (not used as a premise).**
   - N. Laskin, *Fractional quantum mechanics and Lévy path integrals*, Phys. Lett. A **268** (2000), 298–305; *Fractional quantum mechanics*, Phys. Rev. E **62** (2000), 3135–3145.
   - Existing project background file `results/fractional_calculus_survey.tex` (not modified here).

## B. Results derived in this report

The following are proved in `report.md` (relying only on the classical inputs above where explicitly noted):

- **Lemma 1 (dilation covariance).** Exact transformation of $T_\alpha$, $|x|^{-s}$ and $|x|^p$ under the unitary dilation $U_\varepsilon f(x)=\varepsilon^{d/2}f(\varepsilon x)$; formulas (2.1)–(2.2).
- **Lemma 2 (Gaussian expectations).** Closed forms $K_\alpha(g_\varepsilon)=c_{d,\alpha}\varepsilon^{-\alpha}$ and $\int|x|^q|g_\varepsilon|^2=v_{d,q}\varepsilon^q$ for all $q>-d$.
- **Lemma 3(b) (algebraic majorant).** For $0<s<\alpha$, $|x|^{-s}\le\delta|x|^{-\alpha}+c_{\delta,s,\alpha}$, yielding form-boundedness with arbitrarily small relative bound.
- **Theorem 1 (scaling trichotomy).** For homogeneous attractive forms $\kappa K_\alpha-\lambda V_s$: unbounded below when $s>\alpha$; sharp Hardy threshold when $s=\alpha$; semibounded with negative Rayleigh quotient when $0<s<\alpha<d$, with the explicit Gaussian minimum (3.3). The critical case $s=\alpha$ invokes the classical sharp Hardy inequality, while the trichotomy and the explicit bounds are derived here.
- **Theorem 2 (Coulomb order threshold).** Exact threshold $\alpha=1$ for $H=\kappa(-\Delta)^{\alpha/2}-\lambda/|x|$: nonexistence of a semibounded form for $0<\alpha<1$; exact critical coupling $\lambda_c(\kappa)=\kappa C_{d,1}$, nonnegativity, positive definiteness, unboundedness above threshold and non-attainment at threshold for $\alpha=1$; for $1<\alpha<d$, closed semibounded form, negative eigenvalue for every $\lambda>0$, essential spectrum $[0,\infty)$, Gaussian bound (3.8), and exact dilation scaling (3.9)–(3.10). The hydrogen comparison $-2/(3\pi)$ versus $-1/4$ at $d=3,\alpha=2$ is an explicit check of the bound.
- **Theorem 3 (fractional oscillator).** Exact scaling of all eigenvalues and gaps under $(\kappa,g)$ via $c=\kappa^{p/(\alpha+p)}g^{\alpha/(\alpha+p)}$; virial identities (3.14); Gaussian variational bound (3.15), exact for $\alpha=p=2$; exact phase-space constant in the Weyl asymptotic (3.17) from the classical Weyl law; continuity of eigenvalues in $\alpha\in(0,\infty)$ and the standard oscillator limit $\alpha\to2$ in (3.18).
- **Counterexamples and numerical checks.** Explicit Gaussian divergence for $\alpha<1$; exact sign threshold along Gaussians at $\alpha=1$; Fourier-grid checks of scaling, virial, Weyl counting and $\alpha\to2$ convergence in `verification.py` and `verification_output.txt`.
- **Open points** listed in Section 7 of `report.md` (exact eigenvalues for fractional oscillators, fine critical Coulomb spectral type, boundary exponents $\alpha\ge d$, singular $\alpha\to0^+$ limit).
