# References and provenance

This file separates (A) classical/background results and external literature from (B) existing project material and (C) results derived in this member report. No literature-priority claim is made for the present calculations.

## A. Classical and external background

### General relativity, FLRW tensor modes, and Schwarzschild perturbations

1. R. M. Wald, *General Relativity* (University of Chicago Press, 1984). Standard background for diffeomorphism invariance, Bianchi identities, and linearised gravitational waves.
2. V. Mukhanov, *Physical Foundations of Cosmology* (Cambridge University Press, 2005). Standard derivation of the TT tensor mode equation
   \(\ddot h+3H\dot h+(k^2/a^2)h=0\) on FLRW and de Sitter superhorizon freezing/scale invariance.
3. T. Regge and J. A. Wheeler, “Stability of a Schwarzschild singularity,” *Physical Review* **108** (1957), 1063–1069; F. J. Zerilli, “Effective potential for even-parity Regge–Wheeler gravitational perturbation equations,” *Physical Review Letters* **24** (1970), 737–738. Classical exterior Schwarzschild master equations used in Section 5.
4. Standard hyperbolicity/finite-propagation results: J. Hadamard, *Lectures on Cauchy’s Problem in Linear Partial Differential Equations* (1923); R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. II. Used for the characteristic-speed statement in Proposition 3.2 and the distinction between group and wavefront speed in Proposition 3.3.

### Fractional calculus, causal memory, and Laplace/Fourier methods

5. S. G. Samko, A. A. Kilbas, and O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications* (Gordon and Breach, 1993). Basic definitions and principal-branch Fourier/Laplace multipliers.
6. A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo, *Theory and Applications of Fractional Differential Equations* (Elsevier, 2006). Riemann–Liouville and Caputo operators, Laplace transforms, and asymptotic transforms.
7. I. Podlubny, *Fractional Differential Equations* (Academic Press, 1999). Laplace-domain solutions of fractional linear equations.
8. F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity* (Imperial College Press, 2010). Fractional Kelvin–Voigt/springpot memory models and power-law impulse responses.
9. Locality characterization of translation-invariant operators: J. Peetre, “Rectification à l’article ‘Une caractérisation abstraite des opérateurs différentiels’,” *Mathematica Scandinavica* **8** (1960), 116–120; L. Hörmander, *The Analysis of Linear Partial Differential Operators I* (Springer, 1983). Used only for the standard fact that non-polynomial Fourier symbols are not local differential operators.

### External fractional-gravity/gravitational-wave papers consulted for context

These are external results; they are not used as inputs to any proof here, and the present model/background/thresholds differ.

10. “Can Fractional Time Operators Reproduce Gravitational-Wave Memory? A No-Go Result,” arXiv:2510.07232 (2025), https://arxiv.org/abs/2510.07232 (HTML version consulted: https://arxiv.org/html/2510.07232v2). Studies finite-lower-limit Caputo operators in flat-space linearised gravitational-wave memory/quadrupole models. It is distinct from the present de Sitter/FLRW transfer analysis and Schwarzschild static-frame horizon-scaling obstruction; it is cited as related context only.
11. “Gravitational foundations and exact solutions in \(D\)-dimensional fractional cosmology,” *Classical and Quantum Gravity* (IOP), https://iopscience.iop.org/article/10.1088/1361-6382/ae73e0. External cosmological perturbation literature; not used for the results below.

## B. Existing project volume (prior project result, not duplicated here)

12. Project volume `results/relativistic_mechanics_findings.tex` (swarm `smy3daw2a`), especially Part I (Lorentz-covariant causal Riesz fractional wave/Klein–Gordon operators on flat spacetime), Part II (proper-time fractional dissipation), and Part VII/VIII (fractional kinetic/MAXWELL-type hydrodynamics). Those flat-spacetime/worldline results are prior project background and are not rederived in this report.
13. Existing non-fractional Kerr/black-hole project volumes are not used except that the exterior Schwarzschild/Regge–Wheeler equation is classical GR background.

## C. Results derived in this report

The following are proved from the definitions in `report.md` and checked by `verify.py`:

- Proposition 2.1: nonlocality, time-foliation dependence, and anomalous scale weight \(\gamma\mapsto\lambda^{\alpha-2}\gamma\).
- Theorem 3.1: exact identity \(\int \dot h\,\mathsf D_\alpha h\,dt
  =\frac{\sin(\pi\alpha/2)}{\pi}\int_0^\infty\omega^{\alpha+1}|\hat h|^2d\omega\) and passivity window \(0<\alpha<2\) (sharp first boundary at \(\alpha=2\)).
- Proposition 3.2: hyperbolic principal part/finite spatial domain of dependence for \(0<\alpha<2\) (with infinite temporal memory), loss of standard second-order hyperbolicity for \(\alpha>2\).
- Proposition 3.3: high-frequency dispersion/group-velocity sign for \(0<\alpha<2,\ \alpha\ne1\), and exact \(\alpha=1\) exceptional group velocity.
- Theorem 4.1: no right-half-plane poles for \(0<\alpha\le3\), exact Hopf boundary (4.4) for \(3<\alpha<4\), and Routh–Hurwitz instability at \(\alpha=4\).
- Theorem 4.2: exact impulse-response asymptotics (4.13)–(4.16) and the sharp \(\alpha=1\) persistence/erasure threshold.
- Proposition 4.3: conditional matched superhorizon logarithmic tensor scaling and local tilt signs for \(0<\alpha<1\) and \(1<\alpha<2\).
- Theorem 5.2: exterior-Schwarzschild local coupling \(\gamma f^{\alpha/2-1}\) and divergence at the horizon for every \(0<\alpha<2\).

The numerical/symbolic checks in `verify.py` and `verification_output.txt` were run locally with SymPy 1.14.0 and mpmath 1.3.0. They verify the algebra and asymptotics of the stated model; they do not verify a fundamental nonlinear gravitational theory.
