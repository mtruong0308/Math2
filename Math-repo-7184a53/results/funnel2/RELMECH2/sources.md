# Sources and provenance

## Archived inputs used (not re-proved as new results)

1. **`results/relativistic_mechanics_findings.tex`, Part VII** (swarm `smy3daw2a`, member m1, direction d7, "Relativistic fractional hydrodynamics"):
   - linearised shear sector (1.3)--(1.4): $w\,\partial_t v_y+\partial_x\pi^{xy}=0$ and $\pi^{xy}(t,x)=-\int_0^t G_T(t-s)\partial_xv_y(s,x)\,ds$;
   - **Definition 1.1, equation (1.6):** fractional Maxwell relaxation kernel $\widehat G_\alpha(s)=\eta/(1+\tau^\alpha s^\alpha)$, $\eta,\tau>0$, $0<\alpha<2$, principal branch; and $G_1(t)=(\eta/\tau)e^{-t/\tau}$ in (1.7);
   - **Proposition 2.1:** cut-plane representation, positivity and complete monotonicity of $G_\alpha$ for $0<\alpha<1$;
   - **Proposition 2.2, equations (2.3)--(2.4):** the formula
     $\operatorname{Re}\widehat G_\alpha(i\omega)=\eta(1+\tau^\alpha\omega^\alpha\cos(\pi\alpha/2))/
     |1+\tau^\alpha\omega^\alpha e^{i\pi\alpha/2}|^2$ and the high-frequency passivity/activity dichotomy, including the threshold $\omega_c^{\rm arch}$;
   - **Corollary 2.3, equation (2.5):** for a sinusoidal shear rate in steady state,
     $\mathcal P(\omega)=\frac12|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega)$;
   - **"What remains open", item 4** (the open problem settled here): whether the active kernel for $1<\alpha<2$ can be reinterpreted by adding a free energy/storage term or necessarily violates the second law;
   - **"What remains open", item 2** and the finite-propagation results are *not* used except for context; the present result is thermodynamic and independent of the follow-up propagation theorems.

2. **`results/friction_findings.tex`:**
   - **Section 4.1, equation (4.1):** definition of a free-energy/dissipation pair: a functional $\Psi\ge0$ of the current memory state and $D\ge0$ satisfying $\dot\Psi=\sigma u-D$ along every admissible history (the isothermal Clausius--Duhem equality);
   - **Theorem 4.1:** every completely monotone Maxwell--Wiechert kernel $G(t)=\int e^{-rt}\,\mu(dr)$ admits a positive dissipative realization with explicit $(\Psi,D)$; used only for comparison at $0<\alpha\le1$ and endpoint sharpness;
   - **Corollary 3.5 and Remark 3.6:** existence of positive non-completely-monotone *work-passive* kernels with negative apparent storage modulus $E'$, showing why our active-kernel obstruction is different from the non-CM passive case;
   - **Proposition 4.4:** the damped-oscillator passive non-CM kernel $\widehat G(p)=p/(p^2+p+1)$ with positive free energy, quoted only as a comparison example.

3. **`results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m2/report.md`** and **`results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m2/report.md`:** consulted for scope and to confirm that neither treats the thermodynamic/second-law question; no theorem from them is used in the proof or in the verification.

4. **Standard classical inputs:** elementary complex arithmetic of the principal power, real calculus, periodic integration, the elementary energy-balance identity, and the definition of a causal convolution. No external literature-priority claim is made and no web search was needed.

## New material proved in `report.md`

- **Lemma 2.1 (cycle-work necessity):** any finite nonnegative (or merely bounded-below) stored energy $\Psi$ and dissipation $D\ge0$ satisfying the isothermal Clausius--Duhem balance along a harmonic steady-state history force $\operatorname{Re}\widehat G(i\omega)\ge0$; if the state is $T$-periodic, the period-averaged dissipation equals $\frac12|\theta_0|^2\operatorname{Re}\widehat G(i\omega)$.
- **Remark 2.2:** any $T$-periodic candidate storage yields $D_\Psi$ with negative period average when $\operatorname{Re}\widehat G<0$.
- **Theorem 3.1:** exact normal form $\operatorname{Re}\widehat G_\alpha(i\omega)=\eta(1-ax)/(1-2ax+x^2)$ with $\beta=\pi(\alpha-1)/2$, $a=\sin\beta$, $s_0=\cos\beta$, $x=(\omega\tau)^\alpha$; sharp threshold $\omega_c=\tau^{-1}(\csc\beta)^{1/\alpha}$; derivative and factorization; unique global minimum $-\eta(\sec\beta-1)/2$ at $\omega_*=\tau^{-1}(\cot(\beta/2))^{1/\alpha}$; exact endpoint limits as $\alpha\downarrow1$ and $\alpha\uparrow2$.
- **Corollary 3.2:** exact extremal cycle work $W_*(\theta_0)$ and sharp uniform lower bound for $W(\omega)$.
- **Remark 3.4:** pole location and well-definedness of the steady periodic response for $1<\alpha<2$.
- **Theorem 4.1 and Corollaries 4.2--4.3:** non-existence of a Clausius--Duhem free-energy/dissipation pair for the active fractional Maxwell kernel on every $\omega>\omega_c$; quantitative depletion bound (4.3); negative average entropy production for any candidate periodic storage; non-existence of an additive work-passive dissipative + conservative storage decomposition.
- **`verify.py` / `verify_output.txt`:** deterministic SymPy and mpmath verification of all new algebraic identities, threshold/minimum constants, endpoint limits, the residue-cut representation (3.15)--(3.16), the $\alpha=1$ sign convention, and the depletion arithmetic. These are corroborative checks, not replacements for the proof.
