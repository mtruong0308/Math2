# References and provenance separation

This report makes no claim of literature priority. The classification below separates classical analysis, accepted inputs from the project's prior verified work, and statements proved in this member report.

## 1. Classical tools and standard references

1. **Fractional integrals/derivatives and the power kernel.** M. Caputo, *Linear models of dissipation whose Q is almost frequency independent—II*, Geophys. J. R. Astr. Soc. 13 (1967); I. Podlubny, *Fractional Differential Equations* (1999); A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations* (2006). Used only for the standard identities \(I^\beta t^p=\Gamma(p+1)t^{p+\beta}/\Gamma(p+\beta+1)\) and the Caputo representation \({}^{C}D^\alpha x=I^{1-\alpha}x'\).
2. **Marchaud/Weyl derivative from the past and its Fourier action.** S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives* (1993). The specific formula (2.1) with the factor \(\alpha/\Gamma(1-\alpha)\), its convergence on bounded \(C^1\) periodic functions, and its sinusoid identity are also proved directly in Lemma 2.1, so the report does not depend on an external theorem beyond integration by parts.
3. **Springpot/Scott–Blair complex modulus.** F. Mainardi, *Fractional Calculus and Waves in Linear Viscoelasticity* (2010); R. L. Bagley and P. J. Torvik, *A theoretical basis for the application of fractional calculus to viscoelasticity*, J. Rheology 27 (1983). Used for the interpretation of \(E(i\omega)=c(i\omega)^\alpha=E'(\omega)+iE''(\omega)\).
4. **Set-valued Coulomb graph.** Standard maximal-monotone graph \(G_\tau(v)=\tau\operatorname{Sgn}(v)\) with \(\operatorname{Sgn}(0)=[-1,1]\). Only the elementary one-sided values at \(v\ne0\) and the selection \(\sigma_{\mathrm{fr}}\in[-\tau,\tau]\) at \(v=0\) are used here; no existence theorem for differential inclusions is invoked.
5. **Gamma function monotonicity.** \(\Gamma\) is strictly increasing on \([2,\infty)\); used in Counterexample 5.4.
6. **Elementary zero count for exponential polynomials.** The \(n\)-term Chebyshev-system fact proved by induction and Rolle's theorem in Lemma 4.2 is classical; the short proof is included.

## 2. Accepted project inputs (not targets to duplicate, not re-proved here)

1. `results/fractional_calculus_survey.tex` and `results/open_problem_7_2_findings.md`: definitions of Sonine pairs, \(C_{-1}\), generalized Caputo derivatives, and half-line / operator identities. Accepted notation: \(h_\gamma(t)=t^{\gamma-1}/\Gamma(\gamma)\), \((h_\alpha,h_{1-\alpha})\in\mathcal L_1\), and \({}^{C}D^\alpha x=h_{1-\alpha}*x'\).
2. `results/open_problem_7_3_findings.md` and prior member reports under `.ultramath/smy38lic5/` (especially m7 on kernel inverse problems and m8 on physical admissibility): accepted criteria of passivity \(E''\ge0\) and storage \(E'\ge0\), complete monotonicity/complete-Bernstein relations, kernel non-identifiability gauge, and the fact that the springpot pair is positive, completely monotone/passive for \(0<\alpha<1\). This report uses those facts but proves its own friction-specific identifiability theorems.
3. Prior Swarm inputs under `.ultramath/smy2y9i43/`, `.ultramath/smy35ojjf/`, `.ultramath/smy38lic5/`: general fractional calculus, Sonine admissibility, and inverse kernel data. None of their results is re-derived here.
4. The physical admissibility convention \(E(i\omega)=E'+iE''\) and harmonic strain/stress sign convention follows prior m8 report (`smy38lic5/m8/report.md`). In this report \(x=A\sin\theta\) gives \(\sigma_{\rm her}=A(E'\sin\theta+E''\cos\theta)\); this is the same convention after a phase shift from cosine strain.

## 3. Results proved in this report

All items below are proved in `report.md` and symbolically checked where indicated in `verify_identifiability.py` / `verify_identifiability_output.txt`.

- **Lemma 2.1:** convergence/continuity of the stationary periodic Marchaud derivative and \(D_{W,+}^{\alpha}[A\sin(\omega t)]=A\omega^\alpha\sin(\omega t+\pi\alpha/2)\).
- **Theorem 2.3:** exact periodic loop decomposition \(K(\omega)=k+c\omega^\alpha\cos(\pi\alpha/2)\) and \(H_\omega(V)=g(V)+c\omega^{\alpha-1}\sin(\pi\alpha/2)V\), and its general LTI version (2.7).
- **Theorem 3.1:** unique recovery of \((\tau,\alpha,c)\) for pure Coulomb friction from a single loop.
- **Theorem 3.2 and Corollary 3.3:** exact one-frequency gauge between fractional loss and Coulomb+linear viscous friction, valid for every amplitude; work formula and what work/amplitude data can and cannot identify.
- **Theorem 4.1:** two distinct frequencies identify \(\alpha,c,g\) for a pure springpot.
- **Lemma 4.2 and Theorem 4.3:** three-term exponential-polynomial zero lemma and three-frequency identifiability with an unknown parallel elastic spring \(k\).
- **Example 4.4:** exact radical pair with different \((\alpha,k,c)\) having identical storage moduli at two frequencies.
- **Lemma 5.1 and Theorem 5.2:** Caputo constant-acceleration ramp formula and two-acceleration identifiability of \((\alpha,c,g)\) for arbitrary friction \(g\).
- **Proposition 5.3:** one ramp suffices inside the parametric Coulomb+viscous family.
- **Counterexample 5.4:** exact passive order-versus-nonlinearity ambiguity on one ramp between \(\alpha=3/4\) and \(\alpha=1/2\).
- **Proposition 5.5:** structural non-identifiability at the integer-order boundary \(\alpha=1\) between dashpot and linear viscous friction.
- **Proposition 6.1:** jumps at velocity reversal can only come from discontinuous friction, not continuous hereditary stress.
- **Theorem 6.2:** general frequency-domain gauge: equal loops imply equal storage and \(\tilde E''=E''-\delta\omega\) with \(\tilde g=g+\delta v\); transfer of a dashpot to interfacial viscosity.
- **Proposition 6.3:** zero-force relaxation concealment under set-valued Coulomb sticking for a continuum of fractional parameters.
- **Section 6.4:** elementary boundary stress cannot separate bulk hereditary convolution from an interface hereditary term if both are linear; only their sum is observed.

## 4. Items explicitly not claimed or left open

- No claim is made that any theorem here is new in the literature; the report offers a self-contained inverse/identifiability theory.
- Internal-state rate-and-state laws, asymmetric friction, finite noisy data, general non-power Sonine kernel recovery beyond the dashpot gauge, and inertial/force-controlled dynamics are not settled; they are listed in `report.md` §8.
- No existence/uniqueness statement for fractional differential inclusions and no passivity theorem for general kernels is reproved; those belong to other directions and to accepted inputs.
- Web search was not used to establish priority; all functional-analytic and algebraic claims are checked directly in the text and scripts.
