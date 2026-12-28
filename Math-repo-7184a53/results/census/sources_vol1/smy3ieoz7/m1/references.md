# References and separation of known from derived results

## A. Classical or standard ingredients used

1. **I. Podlubny**, *Fractional Differential Equations* (Academic Press, 1999). Standard definitions of Riemann–Liouville and Caputo derivatives, Laplace transforms, Mittag–Leffler functions, and fractional initial-value problems.

2. **A. A. Kilbas, H. M. Srivastava, and J. J. Trujillo**, *Theory and Applications of Fractional Differential Equations* (Elsevier, 2006). Fractional integrals/derivatives on finite intervals and the whole line, Laplace and Fourier transforms, Mittag–Leffler functions.

3. **K. Diethelm**, *The Analysis of Fractional Differential Equations* (Springer, 2010). Volterra formulations, Caputo initial data, existence and uniqueness for scalar and vector fractional equations.

4. **R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin**, *Mittag-Leffler Functions, Related Topics and Applications* (Springer, 2014). Entire-series and asymptotic behavior of \(E_{\alpha,\beta}(z)\), including the exponential and algebraic sectors used in Lemma 2.5.

5. **H. Pollard**, “The completely monotonic character of the Mittag-Leffler function \(E_\alpha(-x)\),” *Bull. Amer. Math. Soc.* **54** (1948), 1115–1116. Complete monotonicity of \(s\mapsto E_\alpha(-s)\) for \(0<\alpha\le1\), used through Bernstein’s theorem in Theorem 4.2.

6. **S. Bernstein**, classical theorem on completely monotone functions as Laplace transforms of positive measures (standard in e.g. W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II). Used only to pass from Pollard’s theorem to the probability measure \(\mu_\alpha\) in (4.6)–(4.7).

7. **M.-D. Choi**, “Completely positive linear maps on complex matrices,” *Linear Algebra Appl.* **10** (1975), 285–290. Choi-matrix criterion for complete positivity, applied to the elementary diagonal Schur multipliers in Theorem 4.2 and Counterexample 4.4.

8. **M. Laskin**, “Fractional Schrödinger equation,” *Phys. Rev. E* **66** (2002), 056108; and the discussion of Laskin and Wei in the project survey `results/fractional_calculus_survey.tex`. Used only as background distinguishing space-fractional equations from the time-fractional model studied here. No result of the present report depends on Laskin’s or Wei’s equations.

9. Standard spectral theorem for self-adjoint operators and functional calculus on \(L^2(\mathbb R^d)\), used for the interpretation (2.2) of unbounded \(H\). The main quantitative theorems are proved for bounded or finite-dimensional generators, where no domain subtlety arises.

## B. Results derived and checked in this report

The following are not taken from the references above and are established in `report.md`:

- **Lemma 2.2:** the exact sign threshold
  \[
  \kappa(\alpha)=\Gamma(\alpha+1)^{-2}-2\Gamma(2\alpha+1)^{-1}
  <0\ (0<\alpha<1),\quad =0\ (\alpha=1),\quad >0\ (\alpha>1).
  \]
- **Theorem 2.3:** the exact small-time Born-norm expansion
  \(\|\psi(t)\|^2=\|\psi_0\|^2+\kappa(\alpha)\|A\psi_0\|^2t^{2\alpha}+O(t^{3\alpha})\)
  for the Caputo Mittag–Leffler propagation \(E_\alpha(At^\alpha)\).

- **Theorem 2.4:** no-go theorems: a nontrivial Caputo propagator for \(\alpha\ne1\) cannot preserve the Hilbert norm, and cannot satisfy the additive semigroup law \(U(t+s)=U(t)U(s)\).

- **Corollary 2.6:** eigenstate modulus laws derived by combining Theorem 2.3 with the classical imaginary-axis asymptotics; exact sharp distinction between decay (\(0<\alpha<1\)), unit modulus (\(\alpha=1\)), and exponential growth (\(1<\alpha\le2\)).

- **Propositions 2.7–2.8:** the singular Riemann–Liouville propagator
  \(t^{\alpha-1}E_{\alpha,\alpha}(At^\alpha)\), the time-integrability threshold
  \(\alpha>1/2\), the impossibility of imposing ordinary nonzero initial data on the bounded-operator RL equation, and the transfer to the zero-extended Marchaud derivative. (The formal Laplace formula and Marchaud–RL identity are standard; the combination and initial-data conclusion are assembled here.)

- **Theorem 3.1:** the exact local continuity equation
  \(\partial_t|\psi|^2+\nabla\cdot j_f=S_f\) for the Caputo Schrödinger equation with \(0<\alpha<1\), with the nonlocal pair flux \(j_f\) and the explicit source \(S_f\) in (3.4), (3.7).

- **Proposition 3.2:** the explicit periodic free-plane-wave evaluation showing \(S_f\ne0\) and identifying it with the time derivative of the mode weight.

- **Theorem 4.1:** the energy-basis Schur-multiplier solution of the fractional Liouville–von Neumann equation and exact trace preservation.

- **Theorem 4.2:** complete positivity (indeed CPTP) of that fractional density-matrix map for \(0<\alpha\le1\), obtained by combining Pollard’s complete monotonicity theorem with the characteristic-function positivity argument (4.9) and the Choi reduction (4.8). The sharp failure above order one is demonstrated separately.

- **Proposition 4.3:** the exact two-level mismatch between the fractional Schrödinger state evolution and the fractional Liouville density evolution, based on the Caputo product-rule defect (4.11)–(4.12).

- **Counterexample 4.4:** failure of positivity at \(\alpha=3/2\). The exact determinant expansion (4.17) has coefficient
  \(- (1715\pi-5296)/(66150\pi)<0\), and the explicit pure state (4.18) evolves to a matrix with a negative eigenvalue.

- **Numerical verification:** `verify.py` and saved output `verify_output.txt` check the sign of \(\kappa(\alpha)\), the imaginary-axis series/asymptotics of \(E_\alpha(-iy)\), the RL \(t^{\alpha-1}\) singularity, the continuity source for a plane wave, the two-level discrepancy, the Choi-matrix eigenvalues, the exact \(\alpha=3/2\) determinant coefficient, and failure of the semigroup law.
