# Sources: archived inputs, classical tools, and new material

This file separates (A) results already present in the repository archive,
(B) standard classical facts used as tools, and (C) the new material proved
in `report.md`. No literature-priority claim is made.

## A. Archived repository inputs (quoted, not re-proved)

1. **Open-problem framing (mass-shell fractional equations).**
   - File: `results/relativistic_mechanics_findings.tex`, Section
     “Open problems”, item 5 (near lines 1283–1288): “**Branch/pole
     prescriptions for mass-shell fractional equations.** The analytic
     function \((k^2-m^2)^\alpha\) has a branch point at the mass shell for
     noninteger \(\alpha\). A classification of Lorentz-covariant
     boundary-value prescriptions (retarded, Feynman, Pauli–Villars-like
     subtractions) and their Källén–Lehmann spectral densities is needed.”
   - Also item 4 (“Quantum positivity/ghosts”) and item 5 of that file:
     the present report addresses a precise parity-even Feynman-type and
     finite Pauli–Villars slice of item 5, and gives the associated
     positive-metric/KL obstruction; it does not claim to classify retarded
     or advanced prescriptions.
   - **Use:** problem statement/motivation only; no theorem of that file is
     imported.

2. **Massive fractional boundary density on a compact window.**
   - File: `results/fractional_krein_space_findings/swarm_smy58rl4k_m7/report.md`
     (accepted report of swarm `smy58rl4k`, member `m7`).
   - Equation (2.1) there: for \(h_\gamma(z)=(m^2-z)^{-\gamma}\) (principal
     branch) and \(z=s+i0\),
     \[
     h_\gamma(s+i0)=(s-m^2)^{-\gamma}e^{i\pi\gamma},
     \qquad
     \frac1\pi\Im h_\gamma(s+i0)
       =\frac{\sin(\pi\gamma)}{\pi}(s-m^2)^{-\gamma}.
     \]
     Its Section 2.1 then considers the two-term propagator
     \(G_{\alpha,\beta,c}(z)=(m^2-z)^{-\beta}+c(m^2-z)^{-\alpha}\) on a
     compact mass-squared window \([a,b]\) with \(a>0\), explicitly
     excluding the threshold \(u\downarrow0\) (see its §4 limitations).
   - **Use:** the one-power boundary formula on the open timelike region is
     the archived formula (2.1); our Lemma 2.1/equation (1.5) reproduces it
     only for self-containedness and is **not** claimed as new. The new
     theorem is the global measure/no-measure classification at the
     threshold, the branch/lip classification, and the finite
     combination/Pauli–Villars theorem; none of these is contained in m7,
     whose main theorem is the Hankel-pencil inertia on a compact interval
     away from threshold.

3. **Massless Källén–Lehmann weight and sign dichotomy.**
   - File: `results/fractional_qft_string_findings.tex`, Part II, Theorems
     `p2:thm:KL` and `p2:thm:ghost` (equations `p2:eq:KL`, around lines
     1375–1510):
     \[
     \rho_\alpha(m^2)=\frac{\sin(\pi\alpha)}{\pi}(m^2)^{-\alpha}
     \]
     positive for \(0<\alpha<1\), negative (ghost) for \(1<\alpha<2\), with
     the Euclidean/reflection-positivity obstruction.
   - **Use:** the massless limit \(m\downarrow0\) of our formula (1.5)
     recovers this weight exactly (up to the overall Feynman convention
     sign noted in Remark 1.1). The archived theorem supplies the physical
     ghost interpretation; no theorem from it is used in the proof of our
     Theorems 1–3, which are proved directly.

4. **Related archived Krein/Pick results (context only, no input).**
   - `results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`
     computes the Krein–Langer index of the Pick kernel of \(z^\alpha\) on
     \(\mathbb C_+\), a different object (the complex power itself, not a
     KL measure).
   - `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`
     computes the Pontryagin index of the Caputo work form (finite
     time-derivative dynamics), also a different object.
   - No archived result was found (search over `results/`,
     `results/fractional_krein_space_findings/`, and the accepted
     `results/fractional_qft_string_findings_iv`–`_vii` directories) for a
     threshold measure/no-measure classification of the massive fractional
     propagator or for a finite Pauli–Villars no-go theorem. No archived
     file was modified.

## B. Classical facts used as tools

1. **Boundary values of complex powers.** For the principal logarithm with
   \(\Arg z\in(-\pi,\pi)\), \(z^{-\alpha}=|z|^{-\alpha}e^{-i\alpha\Arg z}\);
   hence \((-u-i0)^{-\alpha}=u^{-\alpha}e^{i\pi\alpha}\) and
   \((-u+i0)^{-\alpha}=u^{-\alpha}e^{-i\pi\alpha}\) for \(u>0\). Standard
   complex analysis (branch of the logarithm).

2. **Beta integral.**
   For \(0<a<1\) and \(|\Arg A|<\pi\),
   \[
   \int_0^\infty\frac{u^{-a}}{u+A}\,du
   =A^{-a}\int_0^\infty\frac{t^{-a}}{1+t}\,dt
   =\frac{\pi A^{-a}}{\sin(\pi(1-a))}
   =\frac{\pi A^{-a}}{\sin(\pi a)}.
   \]
   This is the classical Beta integral
   \(\int_0^\infty t^{s-1}/(1+t)\,dt=\pi/\sin(\pi s)\) with \(s=1-a\);
   it gives the Stieltjes/Källén–Lehmann identity (1.6).

3. **Distributional boundary values (Sokhotski–Plemelj).**
   For real \(x\),
   \(\frac1{x-i0}=\operatorname{PV}\frac1x+i\pi\delta(x)\),
   \(\frac1{x+i0}=\operatorname{PV}\frac1x-i\pi\delta(x)\).
   Differentiating gives
   \((x-i0)^{-2}-(x+i0)^{-2}=-2\pi i\,\delta'(x)\), used for the endpoint
   \(\alpha=2\). These are standard distribution identities (e.g. in the
   theory of boundary values of holomorphic functions in the upper and
   lower half-planes).

4. **Radon measures and distributions.** A distribution of order zero on an
   open set is a Radon measure; a nonnegative distribution is a positive
   Radon measure (Riesz representation theorem). The converse used in the
   scaling argument is elementary: a finite signed Radon measure on a compact
   interval gives a bounded functional on bounded continuous test functions,
   \(| \mu(f)|\le |\mu|(K)\|f\|_\infty\). Standard functional analysis /
   distribution theory.

5. **Monodromy of \(w^{-\alpha}\).** Analytically continuing
   \(w^{-\alpha}\) around \(w=0\) multiplies it by \(e^{-2\pi i\alpha}\);
   all branches are \(e^{2\pi in\alpha}w^{-\alpha}_{(0)}\), \(n\in\mathbb Z\).
   Standard complex analysis.

## C. New material in this report

1. **Theorem 1: global sharp KL threshold for \(G_\alpha=(m^2-p^2-i0)^{-\alpha}\).**
   - For \(0<\alpha<1\): exact positive continuous KL measure
     \(\rho_\alpha(s)ds=\sin(\pi\alpha)(s-m^2)^{-\alpha}ds/\pi\), exact
     cumulative mass formula (1.8), and weak delta limit as
     \(\alpha\uparrow1\).
   - For \(\alpha=1\): positive atom \(\delta_{m^2}\).
   - For \(1<\alpha<2\): proof that **no signed Radon measure** (not merely no
     positive one) can satisfy (1.3), via the threshold scaling identity
     \(\int u^{-\alpha}\chi(nu)du=n^{\alpha-1}\int v^{-\alpha}\chi(v)dv\)
     and the boundedness of a finite signed measure on compact intervals.
     Also the corresponding non-existence for the conjugate boundary value
     and every nonzero real multiple.
   - Endpoint \(\alpha=2\): mass-shell jump proportional to \(\delta'\), not
     a measure.

2. **Theorem 2: branch and lip classification.**
   - Exact count of branches of \(w^{-\alpha}\) real on the spacelike ray:
     one if \(\alpha\) is irrational or its reduced denominator is odd, two
     (principal and negative) if the denominator is even.
   - Every parity-even Lorentz-invariant Euclidean-real boundary-value
     prescription of the pure power is
     \(c\,u^{-\alpha}e^{\varepsilon i\pi\alpha}\) on the timelike region,
     with \(c\in\mathbb R\setminus\{0\}\), \(\varepsilon=\pm1\); the
     threshold exponent and integrability/non-measure dichotomy are
     branch-independent. No branch/lip/sign choice repairs \(1<\alpha<2\).

3. **Theorem 3 and Corollaries 1–3: finite fractional combinations and
   Pauli–Villars no-go.**
   - For distinct masses and orders \(0<\alpha_j<2\), any nonzero term with
     \(\alpha_j>1\) kills every signed Radon KL representation; if all
     \(\alpha_j\le1\), the exact iff positivity criterion is \(c_j\ge0\) for
     all \(j\), with explicit measure (1.15).
   - Corollary 1: any nonzero Pauli–Villars combination with
     \(\sum c_j=0\) or with a negative coefficient has no nonnegative KL
     measure.
   - Corollary 2: a negative coefficient in the \(\alpha<1\) regime produces
     a negative density interval and infinite negative index of the full
     quadratic form (no finite Pontryagin space).
   - Corollary 3: for \(1<\alpha<2\) the ghost spectral weight is infinite
     near threshold and no finite negative-measure/Pontryagin KL
     representation exists.

4. **Deterministic verification** in `verify.py` (symbolic boundary values,
   Beta identity, scaling/non-measure checks, branch reality counts,
   threshold dominance and Pauli–Villars sign checks, endpoint derivative
   identity); `verify_output.txt` ends in `ALL CHECKS PASSED`.

## D. What is not claimed

No literature-priority claim is made. The classical results of §B are not
new. The archived boundary-value formula (2.1) of `smy58rl4k/m7` and the
massless weight of `fractional_qft_string_findings.tex` Part II are quoted
as inputs/context, not claimed as new. The report does not classify
retarded/advanced pseudodifferential prescriptions, arbitrary multipliers
that are not branches of a pure power, interacting theories,
reflection-positivity/OS reconstruction, or dimensions/orders outside the
stated range. The numerical checks corroborate but do not replace the
proofs in `report.md`.
