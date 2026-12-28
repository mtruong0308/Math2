# References and provenance

This file separates (A) classical or prior external results used in `report.md` from (B) results derived in this report. No priority is claimed for anything in (B), and no external source is claimed to endorse the stochastic model constructed here.

## A. Classical and prior results used

1. **B. B. Mandelbrot and J. W. Van Ness**, "Fractional Brownian motions, fractional noises and applications," *SIAM Review* **10** (1968), 422–437.  
   Classical definition of fractional Brownian motion, its covariance, the fractional-integral (Mandelbrot–Van Ness) representation, and fractional Gaussian noise. Used in Sections 2.2 and 3 (Theorem 1, Theorem 2, Proposition 3).

2. **G. Samorodnitsky and M. S. Taqqu**, *Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance*, Chapman & Hall, 1994; and **P. Embrechts and M. Maejima**, *Selfsimilar Processes*, Princeton University Press, 2002.  
   Standard background on selfsimilar processes, stationary increments, Hölder regularity and Gaussian/non-Gaussian limits. Used as general background for Theorem 1 and Theorem 2.

3. **A. Lodhia, S. Sheffield, X. Sun and S. Watson**, "Fractional Gaussian fields: a survey," *Probability Surveys* **13** (2016), 1–56.  
   Survey of fractional Gaussian fields, covariance kernels of powers of the Laplacian/resolvent and their real-space properties. Used for the spatial spectral weight (2.7) and the Fourier/Bessel kernel formula (3.13) in Proposition 4.

4. **A. N. Kolmogorov** (1934) and **J. L. Doob** / **N. N. Chentsov** (1956) Kolmogorov–Chentsov continuity theorem; standard textbook treatments, e.g. **D. Revuz and M. Yor**, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999.  
   Used in Theorem 2 for the local Hölder regularity $\alpha<H$ from Gaussian moment bounds. The dyadic quadratic-variation proof of failure of Lipschitz regularity given in the report is self-contained and does not rely on a textbook statement for fBm.

5. **R. A. Isaacson**, "Gravitational Radiation in the Limit of High Frequency. I. The Linear Approximation and Geometrical Optics," *Physical Review* **166** (1968), 1263–1271; and **C. W. Misner, K. S. Thorne and J. A. Wheeler**, *Gravitation*, W. H. Freeman, 1973.  
   Standard TT gauge linearized gravitational-wave equation and the quadratic effective energy density used in (2.13). The overall normalization of the effective energy density is convention-dependent; the finiteness thresholds proved here do not depend on it.

6. **B. L. Hu and E. Verdaguer**, "Stochastic Gravity: Theory and Applications," *Living Reviews in Relativity* **11** (2008), 3.  
   General framework and motivation for stochastic sources/fluctuations in semiclassical gravity. This report's Gaussian fBm/fGn model is an explicitly defined toy model in that broad setting, not a derivation from the full stochastic-gravity equations.

7. **NIST Digital Library of Mathematical Functions (DLMF)**, Chapter 10 (Bessel functions), especially the integral representation and positivity of $K_\nu(z)$ for real $\nu$ and $z>0$, and the large-$z$/small-$z$ asymptotics; also **G. N. Watson**, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University Press, 1944.  
   Used in Proposition 4 for formula (3.13) and strict positivity of the spatial fractional kernel. The Fourier transform formula itself is the standard $d$-dimensional resolvent kernel and is also recorded in [3].

8. **Existing project volume:** `results/relativistic_mechanics_findings.tex` (verified findings on relativistic mechanics with fractional calculus).  
   Prior results on deterministic flat-spacetime fractional wave/Klein–Gordon operators, proper-time friction, variational principles, oscillators, kinetic theory and hydrodynamics. Cited here only as prior context; the present report does not duplicate those deterministic results.

9. **Existing project non-fractional Kerr/black-hole volumes** in `results/` (classical background only).  
   Not used quantitatively in this report; the flat TT linearized equations and standard energy density are taken from the classical GR references above.

## B. Results derived in this report

The following are original derivations of this report within the explicitly stated assumptions; they are not attributed to the literature in (A) and no priority is asserted.

- **Theorem 1:** covariance identities (3.1), spectral density (2.5), positivity and endpoint limits of fBm/fGn.
- **Theorem 2:** dyadic quadratic-variation proof of failure of Lipschitz/$C^1$ regularity and the consequent classical metric/curvature no-go for a direct fBm metric perturbation (3.2).
- **Proposition 3:** affine-only time-reparametrization covariance of fBm.
- **Proposition 4:** Bessel-kernel positivity and the preferred-foliation/spacelike-correlation obstruction for the fractional spatial noise (2.7)–(2.8).
- **Theorem 5:** exact retarded mode covariance for the fractional colored-noise TT oscillator, including the closed-form white-noise endpoint (4.1)–(4.3), exact one-dimensional quadratures (4.7)–(4.8), small-$k$ limits (4.9)–(4.10) and high-$k$ asymptotics (4.11)–(4.13).
- **Theorem 6:** sharp UV finiteness thresholds (5.2) and (5.4), borderline logarithmic behavior, and infrared safety.
- **Corollaries 7–9:** four-dimensional phase diagram, white-spatial-noise no-go, exact $H=1/2$ energy density (5.6)–(5.8), and counterexamples to naive fractional regularization.
- **Computational verification:** `verification/verify_fractional_noise.py` and saved output `verification/verification_output.txt`.
