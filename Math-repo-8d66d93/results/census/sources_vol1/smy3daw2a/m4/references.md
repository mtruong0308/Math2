# References and provenance for member m4 (direction d8)

This file separates (A) classical relativity/Lorentz-group and distribution-theory inputs, (B) fractional-calculus inputs, (C) accepted prior inputs of this project, and (D) results proved in this report. No literature-priority claim is made for (D).

**Note on verification.** Web search was unavailable in this session (`search_web` answered `402: web_search_payment_required` for both providers tried, ceramic and linkup). Accordingly: (i) bibliographic data for the fractional-calculus items below are taken from the already-verified bibliography of the project survey `results/fractional_calculus_survey.tex` and its companion summaries; (ii) the classical textbook items are standard references stated from general knowledge and are not claimed to have been re-checked online; (iii) all mathematical statements in `report.md` are proved in the report and, where numerical, independently checked by the scripts in this directory.

---

## (A) Classical relativity, Lorentz group, distributions

1. **L. D. Landau and E. M. Lifshitz**, *The Classical Theory of Fields*, Course of Theoretical Physics vol. 2, 4th English ed., Pergamon/Butterworth–Heinemann, 1975. (World lines, proper time, four-velocity, the Lorentz group in 1+1 and 3+1 dimensions.)
2. **C. W. Misner, K. S. Thorne and J. A. Wheeler**, *Gravitation*, W. H. Freeman, 1973. (Minkowski space, Lorentz transformations, causality and light cones.)
3. **S. Weinberg**, *Gravitation and Cosmology: Principles and Applications of the General Theory of Relativity*, Wiley, 1972; and *The Quantum Theory of Fields*, vol. 1, Cambridge University Press, 1995, §2. (Representations and orbits of the Lorentz group; used for the orbit arguments of Lemma 2.1.)
4. **R. Sexl and H. K. Urbantke**, *Relativity, Groups, Particles: Special Relativity and Relativistic Symmetry in Field and Particle Physics*, Springer, 2001. (Structure of the proper orthochronous Lorentz group, rapidity.)
5. **L. Schwartz**, *Théorie des distributions*, Hermann, 1966; **I. M. Gelfand and G. E. Shilov**, *Generalized Functions*, vol. 1, Academic Press, 1964; **L. Hörmander**, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983. (Fourier multipliers, convolution operators, homogeneous distributions; only standard facts are used in Lemma 2.2.)
6. **A. Erdélyi (ed.)**, *Higher Transcendental Functions*, vol. 1, McGraw–Hill, 1953; and the standard Beta/Gamma identities (reflection formula $\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)$) used in Prop. 3.1.

## (B) Fractional calculus, Mittag–Leffler, subordination

All of the following are cited in the project survey's verified bibliography; entries 7–15 reproduce the survey's own bibliographic data.

7. **S. G. Samko, A. A. Kilbas and O. I. Marichev**, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993. (Marchaud and Weyl derivatives, their Fourier symbols; the identity used in the proof of Theorem 2.3(1).)
8. **A. A. Kilbas, H. M. Srivastava and J. J. Trujillo**, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006.
9. **I. Podlubny**, *Fractional Differential Equations*, Academic Press, 1999.
10. **K. Diethelm**, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics 2004, Springer, 2010. DOI:10.1007/978-3-642-14574-2. (Caputo derivative, initial-data conventions.)
11. **R. Gorenflo and F. Mainardi**, "Fractional calculus: integral and differential equations of fractional order", in *Fractals and Fractional Calculus in Continuum Mechanics*, Springer, 1997, pp. 223–276; updated version arXiv:0805.3823. (Mittag–Leffler asymptotics and the Stieltjes representation of $E_\alpha(-t^\alpha)$.)
12. **R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin**, *Mittag-Leffler Functions, Related Topics and Applications*, Springer, 2014 (2nd ed. 2020). DOI:10.1007/978-3-662-43930-2.
13. **H. Pollard**, "The completely monotonic character of the Mittag–Leffler function $E_\alpha(-x)$", *Bulletin of the American Mathematical Society* **54** (1948), 1115–1116. DOI:10.1090/S0002-9904-1948-09132-7. (The representation (1.3)/(6.2).)
14. **F. Mainardi**, *Fractional Calculus and Waves in Linear Viscoelasticity: An Introduction to Mathematical Models*, Imperial College Press, 2010. DOI:10.1142/p614. (Fractional diffusion-wave equations, dispersion, scaling.)
15. **M. M. Meerschaert and A. Sikorskii**, *Stochastic Models for Fractional Calculus*, De Gruyter Studies in Mathematics 43, De Gruyter, 2012. DOI:10.1515/9783110258165; **M. M. Meerschaert and P. Straka**, "Inverse stable subordinators", *Mathematical Modelling of Natural Phenomena* **8** (2013), no. 2, 1–16. DOI:10.1051/mmnp/20138201. (Inverse stable subordinator density $p_t^{(\gamma)}$ and the identity (4.7).)
16. **U. Kwasnicki** and the survey's references on the positivity of fundamental solutions of fractional evolution equations are not used here: Theorem 4.4(3) is proved directly from the subordination representation (4.10) and the positivity of the inverse-subordinator density (as recorded in the survey).

## (C) Accepted prior inputs of this project

17. **`results/fractional_calculus_survey.tex`** ("Fractional Calculus: Definitions, Applications, and Open Questions"). Used for: the definitions and the Laplace/Fourier conventions of §2; the warnings that coordinate-directed Riemann–Liouville/Caputo fractional vector calculus and formal fractional Maxwell systems are not a Lorentz-invariant replacement; the Mittag–Leffler identities and Pollard representation (its §2); the subordination representation of the time-fractional diffusion equation (its §2); the dimensional/scaling bookkeeping warnings.
18. **`results/open_problem_7_2_findings.md`** (swarm `smy2y9i43`). Consulted as background on Sonine-kernel theory, Caputo/RL initial-data defects and the non-identifiability/operator-theoretic obstructions of general fractional calculus. No theorem of that archive is used here as a black box.
19. **`results/open_problem_7_3_findings.md`** (swarm `smy38lic5`). Consulted for the dilation-covariance characterisation of power kernels and the kernel-class taxonomy; not used as a premise.
20. **`results/friction_findings.tex` / `friction_findings.pdf`**. Used as prior verified inputs for (i) the Caputo–Riemann–Liouville dictionary (its Theorem 2.1): $D_{\rm RL}^\alpha x=D_C^\alpha x+x_0\,t^{-\alpha}/\Gamma(1-\alpha)$, reproduced here as Prop. 3.1(1); (ii) the exact time-rescaling identities of fractional operators (its Lemma 3.2 and Theorem 3.3), of which Prop. 5.1 of this report is the Lorentz-clock counterpart; (iii) the general caution that fractional order is not identifiable without structural assumptions.

## (D) Results proved in this report

None of the following is claimed as new to the literature; each is proved in `report.md` at the location given.

- **Lemma 2.1** (orbit structure of $SO^+(1,d)$ on covectors) and **Lemma 2.2** (Lorentz-invariance test for translation-invariant Fourier multipliers: symbol constant on orbits).
- **Theorem 2.3** (preferred-direction rigidity: $D_n^\alpha$ is a Fourier multiplier with symbol $(-i\,n\!\cdot k)^\alpha$; $U_\Lambda D_n^\alpha U_\Lambda^{-1}=D_{\Lambda n}^\alpha$; $D_n^\alpha=D_m^\alpha\iff n=m$; stabiliser $\cong SO(d)$; no translation-invariant Lorentz-covariant multiplier equals a coordinate-time fractional derivative; classification of homogeneous Lorentz-covariant symbols as functions of $k^2$).
- **Proposition 3.1** (RL–Caputo dictionary, base-shift formula, power rule, RL null function $h_\alpha$ and $D_{a+}^\alpha h_\alpha>0$ for $a>0$, time-origin dependence); **Corollary 3.2** (negative translation invariance and the explicit boost counterexample (3.4)).
- **Proposition 3.3** (exact boost defect identity (3.5) and its $g(t)=t$ form (3.6)).
- **Theorem 4.1** (dispersion roots $\omega_\sigma(\vec k)=(c|\vec k|)^{2/\gamma}e^{i(\pi/2+\sigma\pi/\gamma)}$ for $\gamma\in(1,2)$, decay, unbounded phase/group velocity); **Theorem 4.2** (non-invariance of the dispersion set under boosts for $\gamma\ne2$, asymptotic proof plus explicit numerical counterexample and a real-frequency operator counterexample); **Theorem 4.3** (exact scaling $u_\lambda(t,x)=u(\lambda^2t,\lambda^\gamma x)$, similarity cone $|x|\sim t^{\gamma/2}$).
- **Theorem 4.4** (causal Caputo problem for $0<\gamma<1$: unique mild solution $\widehat u(t,k)=E_\gamma(-c^2|k|^2t^\gamma)\widehat u_0(k)$; subordination representation (4.10); strict positivity and infinite propagation speed; self-similar kernel $t^{-\gamma d/2}\Phi_\gamma(x/t^{\gamma/2})$).
- **Proposition 5.1 and Corollary 5.1a** (inertial-clock scaling ${}^CD_\tau^\alpha=\gamma_L^\alpha{}^CD_t^\alpha$; effective rate $\kappa_{\rm eff}=\kappa\gamma_L^{-\alpha}$); **Theorem 5.2 and Corollary 5.2a** (warped-kernel identity $(\tau(t)-\tau(s))^{-\alpha}$ and the rigidity: affine iff fixed-order lab-time Caputo; hyperbolic-motion example); **Proposition 5.3** (Poincaré covariance of proper-time laws).
- **Theorem 6.1** (identifiability map: free motion blind to $\alpha$; single inertial clock degeneracy; universal half-life scaling $T_{1/2}(\gamma_L)=\gamma_LT_{1/2}(1)$; Pollard exponential-mixture non-identifiability; tail identification $E_\alpha(-\kappa t^\alpha)\sim t^{-\alpha}/(\kappa\Gamma(1-\alpha))$), and the remarks of §6.2.
- **Verification materials**: `verify_01_orbits_symbols.py`, `verify_02_dispersion.py`, `verify_03_caputo_clocks.py`, `verify_04_pollard_identifiability.py`, `verify_05_scaling_positivity.py`, each with saved output `verify_0X_output.txt`.

## (E) Directions of the swarm not used here

Directions d1 (distribution-theoretic fractional powers of the d'Alembertian, member m6), d2 (covariant dissipation, m8), d3 (fractional variational principles, m3), d4 (stable-subordinated relativistic processes, m5), d5 (relativistic fractional oscillators, m2), d6 (fractional kinetic theory, m7), d7 (fractional relativistic hydrodynamics, m1) are separate registered directions; this report only refers to them as complementary and does not rely on their results. In particular the classification of fractional d'Alembertian multipliers in Theorem 2.3(6) is the boundary of the present direction and is developed in d1.
