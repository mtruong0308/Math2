# References for m7 report

This file separates (A) classical tools used as background, (B) accepted prior inputs of this project, and (C) results proved in this report. It makes no claim of literature priority.

## A. Classical background tools

1. **Fractional integrals and Caputo/Riemann–Liouville derivatives.** Standard definitions and the semigroup identity
   \(h_\alpha*h_\beta=h_{\alpha+\beta}\), where \(h_\alpha(t)=t^{\alpha-1}/\Gamma(\alpha)\), together with
   \({}^CD_{0+}^\alpha v=I^{1-\alpha}v'\) for \(v\in AC_{\rm loc}\), are classical. Standard references include:
   - S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993.
   - A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006.
   - I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999.
   - K. Diethelm, *The Analysis of Fractional Differential Equations*, Springer, 2010.
   No specific new fact beyond the definitions and the semigroup/Volterra identity is attributed to these sources.

2. **Mittag–Leffler functions.** The series definition
   \(E_{\alpha,\beta}(z)=\sum_{n=0}^\infty z^n/\Gamma(\alpha n+\beta)\), the special identity
   \(E_{1,\beta}(z)={}_1F_1(1;\beta;z)/\Gamma(\beta)\), and positivity/complete monotonicity of
   \(E_\alpha(-\lambda t^\alpha)\) for \(0<\alpha<1,\lambda>0\) are classical; see the monographs above and:
   - R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, Springer, 2014.
   We use these only for the contrast with fractional viscous damping in §3.2 and for the definition/evaluation of \(k_b\) in §4.

3. **Titchmarsh convolution support theorem.** If \(f,g\in L^1(\mathbb R)\) are nonzero, then
   \[
   \inf\operatorname{supp}(f*g)=\inf\operatorname{supp}f+\inf\operatorname{supp}g,
   \qquad
   \sup\operatorname{supp}(f*g)=\sup\operatorname{supp}f+\sup\operatorname{supp}g .
   \]
   This is used in Lemma 1.3 to obtain local Volterra convolution uniqueness. It is a classical theorem of Titchmarsh; see, e.g.,
   - E. C. Titchmarsh, “The zeros of certain integral functions,” *Proc. London Math. Soc.* **25** (1926), 283–302;
   - D. V. Widder, *The Laplace Transform*, Princeton, 1941;
   - Mikusiński operational-calculus treatments of the Titchmarsh theorem.
   The short localization from the interval \((0,L)\) to \(L^1(\mathbb R)\) is supplied in the proof rather than assumed.

4. **Gamma function monotonicity.** The bound \(\Gamma(x)\ge\Gamma(3/2)=\sqrt\pi/2\) for \(x\ge 3/2\), used in §4, is elementary from the standard monotonicity of \(\Gamma\) on \([3/2,\infty)\).

No external web search was needed or relied on for these standard facts, and no literature novelty is claimed for them.

## B. Accepted prior inputs from the project

The following accepted project files are inputs, not targets duplicated here:

1. `results/fractional_calculus_survey.tex`, especially §2.3 (Sonine operators) and §4 (viscoelasticity, friction-related physical issues). Used for global notation and motivation.
2. `results/open_problem_7_2_findings.md` and the underlying accepted member reports `.ultramath/smy2y9i43/m1`–`m8`. In particular:
   - `.ultramath/smy2y9i43/m1/report.md`, Proposition 4.1: the explicit Sonine family
     \[
     \kappa_b(t)=\frac{t^{\gamma-1}}{\Gamma(\gamma)}+b\frac{t^\gamma}{\Gamma(\gamma+1)},\qquad
     k_b(t)=t^{-\alpha}E_{1,1-\alpha}(-bt),\qquad \gamma=n-1+\alpha,
     \]
     its Sonine identity, and the eventual sign change of \(k_b\) for \(b>0\). Our §4 takes the \(n=1,\alpha=1/2\) member and gives a short independent Laplace verification.
   - `.ultramath/smy2y9i43/m3/report.md`: finite-interval operator theory and fundamental inverses for general Sonine kernels.
   - `.ultramath/smy2y9i43/m7/report.md`: finite-interval arbitrary-order fundamental theorems and boundary jets.
3. `results/open_problem_7_3_findings.md` and accepted reports `.ultramath/smy38lic5/m1`–`m8`, especially:
   - m2/m5: Sonine admissibility of probability/lag kernels and causal inverses;
   - m8: physical passivity and complete-monotonicity criteria;
   - m7: kernel identifiability from inverse/relaxation data.
4. `.ultramath/smy38lic5/m8/report.md` (physical admissibility): the connection between complete monotonicity, storage/loss positivity, and sign properties of relaxation; used only as context. Our counterexample in §4 does not depend on passivity claims and proves a distinct dynamical statement about Coulomb arrest.

We do not re-prove the general Sonine fundamental theorems; Lemma 1.2 simply applies the accepted identity \((\kappa*k)(t)=1\) in the first-order Caputo/integral formulation.

## C. Results proved in this report

The following are proved here from the definitions and the stated classical inputs:

1. **Lemma 1.1.** Equivalence between the AC Caputo differential inclusion and the Volterra integral inclusion for \(0<\alpha<1\).
2. **Lemma 1.2.** Distributional Sonine integral-solution identity: if \(v-v_0=-\mu(\kappa*\xi)\), then \({}^CD_k v=-\mu\xi\).
3. **Lemma 1.3.** Local convolution uniqueness for kernels supported arbitrarily near \(0\), obtained by localizing Titchmarsh's support theorem.
4. **Theorem 2.1.** General finite-time arrest criterion for nonnegative first-order Sonine pairs:
   - first zero uniqueness;
   - existence of permanent-rest continuation iff \(K(T)=v_0/\mu\) for finite \(T\), with explicit static-friction selection
     \(\theta_T=k*(\kappa\mathbf1_{(0,T)})\in[0,1]\);
   - asymptotic stopping if \(K(\infty)=v_0/\mu\).
5. **Corollary 2.2.** Explicit power-kernel solution (2), Caputo derivative (17), incomplete-beta formula (18), positivity and algebraic tail (19) of the post-arrest static friction.
6. **Corollary 2.3 / §3.** Classical \(\alpha=1\) solution and pointwise limit of the static-friction profile as \(\alpha\uparrow1\).
7. **Theorem 3.1.** No permanent arrest at the first zero for Caputo order \(1<\alpha\le2\), because bounded forcing implies \(C^1\) regularity while the first-zero derivative is strictly negative.
8. **Theorem 4.1.** Explicit Sonine pair \((\kappa_b,k_b)\) with \(\kappa_b>0\), \(k_b\) signed, and parameters \(b=100,T=1,t_0=1.001\) for which the required static friction satisfies
   \[
   \theta_1(1.001)=-2.788476\ldots<-1
   \]
   and rigorously \(\theta_1(1.001)\le 1-28\sqrt{10}/(9\pi)<-1\). Hence no integral solution can remain at rest on \([1,1.001]\) after the first zero.
9. **Structural remarks in §5** on memory dependence of static friction, non-equivalence of \(\operatorname{Sgn}(0)=\{0\}\) and the full interval \([-1,1]\), and how the sign of \(k\) controls admissibility of \(\theta_T\).

## D. Not claimed / open

- No literature priority is claimed for the arrest profile (18) or for the counterexample. The relevant classical dry-friction integer-order model is standard; the fractional/Sonine statements proved here are self-contained.
- Uniqueness after the first zero among all measurable selections, sharp parameter thresholds for signed pairs, and vector-valued/maximal-monotone extensions are left open in §6 of the report.
