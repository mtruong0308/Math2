# Sources: archived inputs, classical facts, and new material

## 1. Archived project inputs (quoted, not re-proved)

1. **`results/relativistic_mechanics_findings.tex`, Part I.**
   - Minkowski metric, Fourier convention (1.1) and $\Box$ multiplier in §1;
     future-cone support, Laplace tube, and Laplace transform of $\Box K$;
     the family of causal fractional inverses and Riesz kernels in §3.
   - The massive operator $P_m=\Box+m^2$ and local Klein–Gordon kernels in §7.
   - **Open problem 5 of §10** (the target of this report):
     “Branch/pole prescriptions for mass-shell fractional equations. The analytic
     function $(k^2-m^2)^\alpha$ has a branch point at the mass shell for
     noninteger $\alpha$. A classification of Lorentz-covariant boundary-value
     prescriptions (retarded, Feynman, Pauli–Villars-like subtractions) and
     their Källén–Lehmann spectral densities is needed.”

2. **`results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m6/report.md`**
   (member m6, swarm `smy59d7ve`).
   - Definition (0.1): the causal kernel $G_\alpha=G_\alpha^{(d,m)}$ supported in
     $\overline V_+$ with Laplace transform $\mathcal L G_\alpha(q)=(q^2+m^2)^{-\alpha}$.
   - Formula (0.4) for $\alpha>\alpha_0=(d-1)/2$: the explicit Bessel kernel
     \[
       G_\alpha(t,\mathbf x)
       =\frac{\mathbf 1_{\{t>|\mathbf x|\}}}{2^d\pi^{(d-1)/2}\Gamma(\alpha)}
         \left(\frac{\sqrt{t^2-|\mathbf x|^2}}{2m}\right)^{\alpha-(d+1)/2}
         J_{\alpha-(d+1)/2}\!\left(m\sqrt{t^2-|\mathbf x|^2}\right).
     \]
   - Formula (0.5)–(0.6): finite-derivative representation
     $G_\alpha=P_m^N G_{\alpha+N}$ and interior restriction
     $G_\alpha|_{V_+}=g_\alpha$ for all $\alpha>0$.
   - Formula (0.7): $\operatorname{supp}G_\alpha=\overline V_+$ for all
     $d\ge1$, $m>0$, $\alpha>0$; formula (0.8): oscillatory tail; item 4:
     $G_\alpha$ is never positive for $m>0$.
   - Formulas (0.9)–(0.10): $1+1$ and $3+1$ specializations, used here at
     $\alpha=1$ and for the numerical checks of (0.7).

3. **`results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m6/report.md`**
   (general-dimension massless Riesz family) is not needed for the proofs; the
   massless limit in §4.1 of `smy59d7ve/m6` is background only and is not used.

4. **Adjacent-archive overlap check (not used as premises):**
   - `results/fractional_qft_string_findings.tex`, Part I §1.8:
     the Euclidean Stieltjes representation
     $(z+\mu^2)^{-s}=\frac{\sin(\pi s)}{\pi}\int_{\mu^2}^\infty
     (\lambda-\mu^2)^{-s}(z+\lambda)^{-1}d\lambda$ for $0<s<1$, and the
     negative cut density for $1<s<2$.
   - `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m3/report.md`,
     eq. (1.2):
     $\widehat C_B(p)=\int_{m^2}^\infty \rho_B(M^2)/(p^2+M^2)dM^2$ with
     $\rho_B(M^2)=\frac{\sin(\pi s)}{\pi}(M^2-m^2)^{-s}$ for $0<s<1$.
   - `results/fractional_krein_space_findings/swarm_smy58rl4k_m7/report.md`,
     §1–§2.1: the boundary-value computation
     $h_\gamma(s+i0)=(s-m^2)^{-\gamma}e^{i\pi\gamma}$ and the signed ghost
     density on a compact mass window above threshold.
   These archives already contain the Euclidean/Stieltjes density formula (0.2)
   and its sign. The present report does not claim that classical density
   formula, the Stieltjes inversion, or the mass-window moment analysis as new.

## 2. Classical external tools

- Principal branch of powers, boundary values of holomorphic functions in a
  half-plane as tempered distributions, and distributional analytic
  continuation in a parameter.
- Beta integral and reflection formula
  $\int_0^\infty u^{-\alpha}(u+A)^{-1}du=A^{-\alpha}\Gamma(1-\alpha)\Gamma(\alpha)
  =A^{-\alpha}\pi/\sin(\pi\alpha)$ for $0<\alpha<1$,
  $A\in\mathbb C\setminus(-\infty,0]$.
- Stieltjes inversion formula for functions analytic off a half-line.
- Integrability threshold $\sin(\pi(1-\varepsilon))u^{-1+\varepsilon}\to\pi\delta(u)$
  in $\mathcal S'(\mathbb R)$ as $\varepsilon\downarrow0$.
- Laplace-transform uniqueness for tempered distributions supported in the
  closed future cone (already quoted in `smy59d7ve/m6`, Lemma 1.1).
- Bessel $J_\nu$ large-argument asymptotics for the oscillatory tail
  corrections used only in numerical corroboration.

## 3. New material proved in this report

1. **Boundary-value construction and jump formula (Lemma 2.1, Lemma 2.2):**
   for every noninteger $\alpha>0$, $h_\alpha^\pm(p)=h_\alpha(p^2\pm i0)$ and
   $h_\alpha^+-h_\alpha^-=2i\sin(\pi\alpha)\Theta(p^2-m^2)(p^2-m^2)^{-\alpha}$
   (finite-part analytic family for $\alpha\ge1$), with the $\alpha=1$ limit
   $2\pi i\delta(p^2-m^2)$ and phase relation
   $h_\alpha^+=e^{i\pi\alpha}(p^2-m^2+i0)^{-\alpha}$.

2. **Sharp Källén–Lehmann positivity theorem (Theorem 3.2, Theorem 3.3,
   Corollary 3.4):**
   - positive representation (3.2) for $0<\alpha<1$ and atom at $\alpha=1$;
   - **no positive measure with any polynomial contact-term subtraction exists
     for any $\alpha>1$** (including integer $\alpha\ge2$), by the large-$R$
     asymptotic contradiction (3.5)–(3.6);
   - hence the sharp threshold $0<\alpha\le1$.

3. **Complete classification of the four canonical Lorentz-covariant
   prescriptions and exact identities (Theorem 4.2):**
   \[
     G_R^{(\alpha)}=h_\alpha^+-\mathbf 1_{\{p^0<0\}}J_\alpha,\quad
     G_A^{(\alpha)}=h_\alpha^-+\mathbf 1_{\{p^0<0\}}J_\alpha,\quad
     G_R^{(\alpha)}+G_A^{(\alpha)}=h_\alpha^++h_\alpha^-,
   \]
   \[
     G_R^{(\alpha)}-G_A^{(\alpha)}=\operatorname{sgn}(p^0)J_\alpha,
     \qquad J_\alpha=h_\alpha^+-h_\alpha^-,
   \]
   with the support/non-causality corollaries and the $\alpha=1$ local reduction.

4. **Causal Källén–Lehmann subordination (Theorem 5.1):**
   for every $d\ge1$, $m>0$, $0<\alpha<1$,
   \[
     G_\alpha^{(d,m)}
     =\int_{m^2}^\infty \rho_\alpha(s)\,G_1^{(d,\sqrt{s})}\,ds
   \]
   in $\mathcal S'$ (Abel sense), with the positive weight
   $\rho_\alpha(s)=\frac{\sin(\pi\alpha)}{\pi}(s-m^2)^{-\alpha}$.

5. **Threshold-subtracted finite-part representation (Theorem 5.3):**
   for $1<\alpha<2$ and $z\notin[m^2,\infty)$,
   \[
     h_\alpha(z)=\frac{\sin(\pi\alpha)}{\pi}
     \operatorname{F.p.}\int_{m^2}^\infty\frac{(s-m^2)^{-\alpha}}{s-z}\,ds,
     \qquad
     \operatorname{F.p.}\int_{m^2}^\infty\frac{(s-m^2)^{-\alpha}}{s-z}\,ds
     =-\frac{1}{\alpha-1}\int_{m^2}^\infty
       \frac{(s-m^2)^{1-\alpha}}{(s-z)^2}\,ds.
   \]

6. **Endpoint theorem (Propositions 6.1–6.3):**
   weak convergence $\rho_\alpha(s)ds\to\delta(s-m^2)$ as $\alpha\uparrow1$,
   vanishing as $\alpha\downarrow0$, and exact local $\alpha=1$ reduction.

7. Deterministic verification script `verify.py` and saved output
   `verify_output.txt` ending in `ALL CHECKS PASSED`.

No literature-priority claim is made.
