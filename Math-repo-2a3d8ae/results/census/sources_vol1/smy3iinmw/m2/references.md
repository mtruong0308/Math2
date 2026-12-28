# References and provenance

No claim of priority in the literature is made. This file separates classical/prior material from results derived in this member report.

## Classical general relativity and Lorentzian geometry (background only)

1. R. M. Wald, *General Relativity* (University of Chicago Press, 1984). Standard conventions for the Riemann tensor, geodesic deviation, conjugate points, Raychaudhuri's equation and focusing.
2. S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time* (Cambridge University Press, 1973). Geodesic congruences, Raychaudhuri equation, energy conditions and focusing/conjugate-point arguments.
3. E. Poisson, *A Relativist's Toolkit: The Mathematics of Black-Hole Mechanics* (Cambridge University Press, 2004). Raychaudhuri equation and timelike congruence kinematics.
4. R. M. Wald, *Asymptotic behavior of homogeneous cosmological models in the presence of a positive cosmological constant*, Phys. Rev. D 28 (1983), 2118–2120; and standard treatments of constant-curvature maximally symmetric spacetimes (de Sitter and anti-de Sitter). Used only for the elementary curvature relation $R_{\rho\sigma\mu\nu}=K_0(g_{\rho\mu}g_{\sigma\nu}-g_{\rho\nu}g_{\sigma\mu})$, $\Lambda=3K_0$.

The specific classical identities used are:
- timelike geodesic deviation $\nabla_u^2\xi=R(\cdot,\xi)u$ and its Fermi/parallel-frame Jacobi form;
- the ordinary Raychaudhuri equation with shear, rotation and Ricci term;
- the fact that four-dimensional constant-curvature timelike geodesics have tidal scalar $\kappa=-\Lambda/3$ under the sign conventions stated in `report.md`.

## Fractional calculus and Mittag-Leffler functions

5. A. A. Kilbas, H. M. Srivastava and J. J. Trujillo, *Theory and Applications of Fractional Differential Equations* (Elsevier/North-Holland, 2006). Caputo and Riemann–Liouville derivatives, Volterra initial-value theory, Mittag-Leffler functions, fractional power series.
6. I. Podlubny, *Fractional Differential Equations* (Academic Press, 1999). Caputo initial-value problems, Mittag-Leffler solutions of fractional linear equations.
7. R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications* (Springer, 2nd ed. 2020; 1st ed. 2014). Definition, entire-function properties, asymptotic expansions and zero behavior of $E_{\alpha,\beta}$.
8. A. Erdélyi (ed.), *Higher Transcendental Functions*, Vol. III (McGraw-Hill, 1955). Classical asymptotics of generalized Mittag-Leffler functions.
9. H. Pollard, *The completely monotonic character of the Mittag-Leffler function $E_\alpha(-x)$*, Bull. Amer. Math. Soc. 54 (1948), 1115–1116. Complete monotonicity for $0<\alpha\le1$; used only for background positivity.
10. W. R. Schneider, *Completely monotone generalized Mittag-Leffler functions*, Expositiones Mathematicae 14 (1996), 3–16. Complete monotonicity conditions for generalized Mittag-Leffler functions.
11. K. Diethelm, *The Analysis of Fractional Differential Equations* (Springer, 2010). Caputo comparison inequalities and fractional initial-value problems.

The Caputo definitions, Mittag-Leffler series, sign of the leading negative-axis asymptotic coefficients for $1<\alpha<2$, and endpoint identities at $\alpha=1,2$ are standard consequences of these sources. The barrier constant $\Gamma(2\alpha)/\Gamma(\alpha)$ and its comparison proof in Lemma 4.1 are derived here directly, not quoted from these references.

## Prior project volume (results not duplicated)

12. `results/relativistic_mechanics_findings.tex` (project volume *Relativistic Mechanics with Fractional Calculus*). It treats flat-spacetime fractional waves and Klein–Gordon operators, covariant proper-time dissipation/friction, proper-time variational principles, fractional oscillators in external potentials, fractional kinetic transport and hydrodynamics, and preferred-frame identifiability. The present report does **not** re-derive those flat-spacetime or mechanics results. It instead treats:
   - the covariant fractional derivative along curved-spacetime timelike geodesics/congruences;
   - homogeneous fractional geodesic equations and their classification;
   - fractional Jacobi/geodesic-deviation equations in constant-curvature curved spacetimes and conjugate-point thresholds;
   - a fractional Raychaudhuri equation with an explicit finite-time blow-up bound.

## Results derived in this report (not prior literature claims)

The following are original derivations of this member report (under the hypotheses stated in `report.md`):

1. **Proposition 1.1:** exact scaling law, base-point defect formulas for $0<\alpha<1$ and $1<\alpha<2$, and the exact non-Leibniz defect
   \[
    {}^C D_{0+}^{\alpha}(t^2)-2t\,{}^C D_{0+}^{\alpha}t
    =\frac{2(\alpha-1)}{(2-\alpha)\Gamma(2-\alpha)}t^{2-\alpha}.
   \]
2. **Proposition 1.2:** equivalence of the homogeneous covariant Caputo proper-time geodesic equation with ordinary geodesic motion for $0<\alpha\le1$, and the no-nontrivial-solution result for $1<\alpha\le2$ under the unit-speed constraint.
3. **Proposition 2.1:** exact Mittag-Leffler solution of the fractional proper-time Jacobi equation in constant curvature.
4. **Theorem 3.1 and Corollary 3.2:** exact asymptotic zero classification; sharp threshold $\alpha>1$ for parallelism caustics of $E_{\alpha,1}(-z^\alpha)$; finite-versus-infinite change at $\alpha=2$.
5. **Theorem 3.3:** fractional Jacobi conjugation in de Sitter/anti-de Sitter; no conjugate points in de Sitter for all $1<\alpha\le2$; finite versus classical infinite conjugate points in anti-de Sitter for $1<\alpha<2$ vs $\alpha=2$.
6. **Numerical bracketing (not an analytic theorem):** first negative dip of $E_{\alpha,2}(-z^\alpha)$ at $\alpha_{\rm dip}=1.599115206323\ldots$, $z_{\rm dip}=5.210687979826\ldots$, using high-precision evaluation of the defining series; saved in `verification_output.txt`.
7. **Lemma 4.1:** fractional quadratic barrier estimate with exact constant $C_\alpha=\Gamma(2\alpha)/\Gamma(\alpha)$ and blow-up bound
   $T_*=[\Gamma(2\alpha)/(c\Gamma(\alpha)u_0)]^{1/\alpha}$.
8. **Theorem 4.2:** finite-time focusing bound for the fractional Raychaudhuri model under $\theta_0<0$, $\omega=0$, shear nonnegative, and $R_{\mu\nu}u^\mu u^\nu\ge0$.

## Verification files

- `verify_fractional_geodesics.py`: high-precision mpmath calculations of endpoint identities, asymptotic coefficient signs, zeros of $E_{\alpha,1}$ and $E_{\alpha,2}$, the dip threshold, barrier constants, fractional Riccati series radii, and non-Leibniz defect.
- `verification_output.txt`: saved output of the above script.
