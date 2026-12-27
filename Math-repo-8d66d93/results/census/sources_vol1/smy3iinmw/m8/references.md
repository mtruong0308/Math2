# References and attribution

## A. Classical and previously established ingredients

1. **Conformal curvature and the Hamiltonian constraint.**  
   The identity ${}^{(3)}R[\psi^4\delta]=-8\psi^{-5}\Delta\psi$ in three dimensions and the conformally flat Lichnerowicz/York decomposition of the Hamiltonian constraint are standard. Classical sources:
   - A. Lichnerowicz, *L'intégration des équations de la gravitation relativiste et le problème des $n$ corps*, J. Math. Pures Appl. **23** (1944), 37–63.
   - J. W. York, Jr., *Role of conformal three-geometry in the dynamics of gravitation*, Phys. Rev. Lett. **28** (1972), 1082–1085.
   - Y. Choquet-Bruhat and J. W. York, Jr., *The Cauchy problem*, in *General Relativity and Gravitation*, Vol. 1, Plenum, 1980.
   - R. M. Wald, *General Relativity* (University of Chicago Press, 1984), for the ADM constraint equations and conformal formulas.

2. **ADM mass.**  
   The geometric unit formula $m_{\rm ADM}=-2\lim_{r\to\infty}r^2\psi'(r)$ for $\gamma=\psi^4\delta$ follows from the standard ADM flux integral:
   - R. Arnowitt, S. Deser, and C. W. Misner, *The dynamics of general relativity*, in *Gravitation: An Introduction to Current Research*, Wiley, 1962; arXiv:gr-qc/0405109.
   - R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. **39** (1986), 661–693.

3. **Riemannian Penrose inequality.**  
   The statement $m_{\rm ADM}\ge\sqrt{A_{\min}/(16\pi)}$ for asymptotically flat three-manifolds with nonnegative scalar curvature:
   - G. Huisken and T. Ilmanen, *The inverse mean curvature flow and the Riemannian Penrose inequality*, J. Differential Geom. **59** (2001), 353–437.
   - H. L. Bray, *Proof of the Riemannian Penrose conjecture using the positive mass theorem*, J. Differential Geom. **59** (2001), 177–267.
   The inequality is used only in its standard three-dimensional asymptotically flat form and is not reproved here.

4. **Fractional Laplacian, Fourier transform, and Riesz potentials.**  
   The integral normalization, Fourier multiplier $|\xi|^{2s}$, homogeneous Fourier transform, and fundamental solution are standard:
   - N. S. Landkof, *Foundations of Modern Potential Theory*, Grundlehren der mathematischen Wissenschaften 180, Springer, 1972.
   - E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton University Press, 1971.
   - E. Di Nezza, G. Palatucci, and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Lond. Math. Soc. **44** (2012), no. 6, 1165–1178; arXiv:1104.4345. (Definitions, integral/Fourier equivalences, and fractional Sobolev framework.)
   The formula $(-\Delta)^s|x|^{-(3-2s)}=\kappa_s\delta_0$ with
   $\kappa_s=2^{2s}\pi^{3/2}\Gamma(s)/\Gamma((3-2s)/2)$ is re-derived in Lemma 3.1 of `report.md` from the homogeneous Fourier transform, so it does not rely on an unverified quotation.

5. **Previous project volume (not duplicated here).**  
   The volume `results/relativistic_mechanics_findings.tex` treats flat-spacetime fractional wave/Klein--Gordon operators, Riesz distributions, proper-time friction, oscillators, kinetic theory and hydrodynamics. The present report concerns only curved three-dimensional initial data and conformal scalar curvature; it does not reuse or restate those flat-spacetime findings. The existing non-fractional Kerr/black-hole material is used only as classical Schwarzschild/Penrose background.

## B. Results derived in this report

The following are proved from the definitions and standard ingredients above in `report.md`; they are not attributed to prior literature:

- **Proposition 2.2:** the exact dilation weight $\lambda^{2-2s}$ of the fractional conformal-curvature prescription $\mathcal R_s=8\psi^{-5}(-\Delta)^s\psi$, and the conclusion that scalar weight requires $s=1$ (or an explicit length scale).
- **Lemma 3.1 and Proposition 3.2:** the explicit radial fractional-harmonic family
  $\psi_C=1+C r^{-(3-2s)}$ for $0<s<1$, with exact distributional source $C\kappa_s\delta_0$ and vanishing fractional curvature away from $r=0$.
- **Theorem 4.1:** existence, uniqueness, radial stability and exact radius $r_h,R_h$ of the minimal sphere for the complete two-ended metric $\gamma_C$, plus the second-end cone factor $\lim R/L=2(3-2s)-1=5-4s$.
- **Theorem 5.1 and Corollary 5.2:** the sharp ADM-mass threshold at $s=1$, including the discontinuous limits, and the explicit values $m_{\rm ADM}=0$ ($0<s<1$), $2C$ ($s=1$), and divergence ($1<s<3/2$ in the formal continuation).
- **Theorem 5.3:** the general no-go statement that every compactly supported source of the linearized fractional Poisson equation gives far-field decay $r^{-(3-2s)}$ and therefore zero ADM mass for $0<s<1$, with no $1/r$ Newtonian term.
- **Theorem 6.1 and Corollary 6.2:** the exact negative ordinary scalar curvature of $\gamma_C$, the resulting failure of ordinary weak/null/dominant energy conditions in the GR interpretation, and the explicit violation $m_{\rm ADM}=0<R_h/2$ of the Penrose mass-area bound (while noting that the theorem's hypothesis ${}^{(3)}R\ge0$ fails, so this is not a counterexample to the Penrose inequality itself).
- **Section 7:** exact reduction to the isotropic Schwarzschild slice at $s=1$, with $C=m/2$, $R_h=2m$, and $A_h=16\pi m^2$.
- The symbolic and 100-digit numerical checks in `verify_fractional_lichnerowicz.py` and `verification_output.txt` are original verification of these derivations.

## C. Notes on literature scope

No assertion of priority or of a physical replacement for Einstein gravity is made. The fractional scalar-curvature operator (1.1) is a deliberately specified nonlocal modification tied to conformally flat isotropic coordinates; Proposition 2.2 identifies its covariance obstruction. Other geometric fractional Laplacians (spectral heat-kernel powers, scattering/Dirichlet-to-Neumann conformal powers, higher-order boundary-value operators) are separate constructions and are left outside the claims of this report.
