# Sources, classical quotations, and separation of new material

**Member `m3`, swarm `smy5apaiy`, direction `d8`.**

This file separates (A) archived project inputs (quoted exactly, not reproved),
(B) classical formulas used (quoted exactly), and (C) new material proved in
`report.md`.

---

## A. Archived project inputs (quoted, not reproved)

1. **Caputo work form and its Pontryagin index one.**
   `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`,
   Theorem B (exact Pontryagin index), pp. 2--3: for fixed $T>0$,
   $\beta\in(0,1)$, $q_\beta(v)=\int_0^T v(t)\,{}^CD_{0+}^{\beta}v(t)\,dt$
   and its symmetric polarization $b_\beta$,
   > "the symmetric form $b_\beta$ on $H^1(0,T)$ has negative index exactly
   > $1$, positive index infinite, and empty radical. More precisely, there is
   > a $b_\beta$-orthogonal decomposition
   > $H^1(0,T)=H_0\oplus\mathbb R u_-$, ... $q_\beta|_{H_0}>0$,
   > $q_\beta(u_-)<0$. Thus $b_\beta$ is a Pontryagin form of index $1$."
   Quote location: report lines 64--82 (Theorem B, items 4--5) and Theorem C,
   lines 102--130. This is used **only as context and contrast**; our report's
   boundary form $B_\alpha(p,q)=[D^\alpha(pq)]_{x=1}$ on $\mathcal P_{n-1}$
   is a different object and our proof does not use Theorem B.

2. **Archived fractional Hankel power kernels.**
   `results/fractional_operator_spectral_theory_findings.tex`, Part IV
   ("Fractional Hankel operators and power kernels"), Scope, lines 2332--2345:
   > "This report studies the power-kernel Hankel family
   > $K_\alpha=(k_\alpha(m,n))_{m,n\ge0}$, $k_\alpha(m,n)=(m+n+1)^{-\alpha}$,
   > $\alpha>0$, on $\ell^2(\mathbb N_0)$, together with its finite sections
   > and a continuous companion $T_{\alpha,a}$ on $L^2(0,\infty)$."
   This Hilbert-type Hankel family is distinct from the finite Hankel matrices
   $H_n(\alpha)=(m_{i+j}(\alpha))$ of moments of the Riemann--Liouville
   derivative studied here; no theorem of Part IV is used as a premise.

3. **Archived open points (context only).**
   * `results/fractional_operator_spectral_theory_findings.tex`, Part V, Open
     points, item 5:
     > "Positive fractional symbol finite sections. The infinite selfadjoint
     > Toeplitz operator with symbol $(2\sin(t/2))^{2\alpha}$ has exact
     > spectrum $[0,4^\alpha]$; the detailed finite-section eigenvalue
     > distribution (beyond spectrum convergence) was not pursued."
     Our report does not treat that Toeplitz finite-section spectral problem.
   * `results/fractional_operator_spectral_theory_findings.tex`, Part VI, Open
     points, item 5:
     > "Finite-interval/half-line compressed fractional Laplacians. Spectral
     > asymptotics of Dirichlet restrictions and finite sections is deliberately
     > not treated here..."
     Our report does not treat that spectral-asymptotics problem either.
   * `results/relativistic_mechanics_findings.tex`, Open problems, item 4:
     > "Quantum positivity/ghosts. The negative pairing of Theorem 5.1 in
     > $3+1$ for $0<\alpha<1$ rules out a naive positive probability
     > interpretation for the retarded propagator. A full Krein/Hilbert-space
     > analysis of the corresponding nonlocal equations, including reflection
     > positivity, was not carried out."
     and item 5:
     > "Branch/pole prescriptions for mass-shell fractional equations. ..."
     These motivate the finite-dimensional Krein-signature problem; our theorem
     does not settle them in their full nonlocal/relativistic form.
   * `results/fractional_qft_string_findings.tex`, Part VIII, Open problem 8:
     > "Non-Gaussian fractional fields. Extend the Albeverio--Gottschalk
     > no-positive-metric theorem beyond convoluted white noise and beyond
     > scalar fields, and compare with the reflection-positive fractional
     > $\Phi^4_3$ measure; identify the precise boundary between
     > positive-metric and Krein-space models."
     Our Proposition 4 supplies an exact finite-dimensional positive-metric /
     Krein-space threshold at $\alpha=0$ for the fractional-derivative boundary
     functional. It does not claim to settle the general field-theoretic
     boundary problem.

4. **Archived definitions of fractional operators.**
   `results/fractional_qft_string_findings.tex`, Part II, Theorems
   `p2:thm:KL` and `p2:thm:ghost` (Källén--Lehmann weight
   $\rho_\gamma(u)=\sin(\pi\gamma)u^{-\gamma}/\pi$) and Parts I--VII of
   `results/fractional_operator_spectral_theory_findings.tex` (fractional
   Laplacians, Toeplitz/Hankel, Jacobi matrices) are background for the choice
   of objects and are not used in the proofs.  The Riemann--Liouville
   convention (2.1) is the standard one and agrees with the archived convention
   quoted in `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`,
   Theorem B item 6:
   > "For the Riemann--Liouville derivative
   > ${}^{RL}D_{0+}^{\beta}v:=\dfrac{d}{dt}I_{0+}^{1-\beta}v$ one has, for every
   > $v\in H^1(0,T)$, $\int_0^T v(t)\,{}^{RL}D_{0+}^{\beta}v(t)\,dt=P_\beta(v)\ge0$."

5. **Archive search statement.**  A search of `results/` (`.md` and `.tex`,
   including the recent accepted directories `results/fractional_krein_space_findings`,
   `results/fractional_qft_string_findings_iv`--`_vii`,
   `results/fractional_quantum_mechanics_findings_iii`--`_v`,
   `results/fractional_general_relativity_findings_iii`--`_iv`, and the base
   volumes) for the sequence $\Gamma(k+1)/\Gamma(k+1-\alpha)$, for the Hankel
   matrices $H_n(\alpha)=(m_{i+j}(\alpha))$, and for "fractional derivative
   boundary Hankel form" found no prior theorem with this object.  No archived
   file was modified.

---

## B. Classical inputs (quoted exactly; not project results)

1. **Gamma/Beta integrals and reflection formula.**  For $x>0$, $y>0$,
   $$
   B(x,y)=\int_0^1 t^{x-1}(1-t)^{y-1}\,dt=\frac{\Gamma(x)\Gamma(y)}{\Gamma(x+y)},
   \qquad
   \Gamma(z)\Gamma(1-z)=\frac{\pi}{\sin(\pi z)}.
   $$
   Used in (3.2), (3.3), (4.6), (4.20), (6.1).

2. **Gauss's continued fraction.**  Classical formula (quoted from
   E. W. Weisstein, "Gauss's Continued Fraction", MathWorld,
   https://mathworld.wolfram.com/GausssContinuedFraction.html, and the
   equivalent Wikipedia "Gauss's continued fraction" formula; consulted 2026):
   $$
   \frac{{}_2F_1(a,b+1;c+1;z)}{{}_2F_1(a,b;c;z)}
   =
   \cfrac{1}{1-\cfrac{\dfrac{a(c-b)}{c(c+1)}\,z}
    {1-\cfrac{\dfrac{(b+1)(c-a+1)}{(c+1)(c+2)}\,z}
    {1-\cfrac{\dfrac{(a+1)(c-b+1)}{(c+2)(c+3)}\,z}{1-\cdots}}}} .
   $$
   The partial numerators are
   $$
   A_{2r-1}=\frac{(a+r-1)(c-b+r-1)}{(c+2r-2)(c+2r-1)},\qquad
   A_{2r}=\frac{(b+r)(c-a+r)}{(c+2r-1)(c+2r)} .
   $$
   With $a=1$, $b=0$, $c=-\alpha$ this gives exactly the $S$-fraction
   (4.5) with coefficients $a_m$ in (4.4).  The specialization was checked
   symbolically in `verify.py` and numerically against the hypergeometric
   series.

3. **Stieltjes--Heilermann Hankel-determinant formula for $S$-fractions.**
   Classical (Stieltjes 1894; Wall, *Analytic Theory of Continued Fractions*,
   Van Nostrand 1948, chapter on Stieltjes continued fractions): if
   $$
   \sum_{k\ge0}\mu_kz^k=\cfrac{1}{1-\cfrac{a_1z}{1-\cfrac{a_2z}{1-\cdots}}},
   \qquad \mu_0=1,\ a_m\in\mathbb R\setminus\{0\},
   $$
   then
   $$
   \det(\mu_{i+j})_{0\le i,j\le n-1}
   =\prod_{j=1}^{n-1}(a_{2j-1}a_{2j})^{n-j}.
   $$
   `report.md` (4.9)--(4.11) gives the standard derivation via the
   contraction to a $J$-fraction and the monic orthogonal polynomials with
   recurrence $P_{r+1}=(x-\alpha_r)P_r-\beta_rP_{r-1}$,
   $\beta_j=a_{2j-1}a_{2j}$, $L(P_r^2)=\beta_1\cdots\beta_r$.  This is
   the only non-elementary classical input of Theorem 1; the proof of
   Theorem 2 (the ranges $0<\alpha<2$) does not use it.

4. **Jacobi/Sylvester leading-principal-minor criterion.**  If a real
   symmetric $n\times n$ matrix $A$ has all leading principal minors
   $\Delta_1,\dots,\Delta_n$ nonzero ($\Delta_0:=1$), then its inertia is
   $(p,q,0)$ with
   $$
   p=\#\{1\le r\le n:\Delta_r/\Delta_{r-1}>0\},\qquad
   q=\#\{1\le r\le n:\Delta_r/\Delta_{r-1}<0\}.
   $$
   (Sylvester's law of inertia via the $LDL^{\mathsf T}$ decomposition.)
   Used in (4.17)--(4.19).

5. **Riemann--Liouville derivative of monomials and Hadamard finite part.**
   With $I^\beta f(x)=\Gamma(\beta)^{-1}\int_0^x(x-t)^{\beta-1}f(t)\,dt$,
   $D^\alpha=(d/dx)^mI^{m-\alpha}$, $m=\lfloor\alpha\rfloor+1$, the Beta
   integral gives $D^\alpha x^k=\Gamma(k+1)\Gamma(k+1-\alpha)^{-1}x^{k-\alpha}$
   for $x>0$; evaluating at $x=1$ gives (2.2)--(2.3).  The Hadamard finite
   part identity
   $$
   \operatorname{FP}\int_0^1x^k(1-x)^{-1-\alpha}\,dx
   =B(k+1,-\alpha)=\frac{\Gamma(k+1)\Gamma(-\alpha)}{\Gamma(k+1-\alpha)}
   $$
   is the analytic continuation of the Beta integral (used only in the
   interpretation (2.7)).

---

## C. New material proved in `report.md`

* The family of Hankel matrices $H_n(\alpha)=(m_{i+j}(\alpha))_{0\le i,j\le n-1}$
  of the Riemann--Liouville derivative moments $m_k(\alpha)=[D^\alpha x^k]_{x=1}$
  and the identification $B_\alpha(p,q)=[D^\alpha(pq)]_{x=1}$ on
  $\mathcal P_{n-1}$.
* **Theorem 1**: the complete inertia classification (1.3) for all non-integer
  $\alpha>0$, the determinant formula (1.5), and the explicit sign analysis
  (4.12)--(4.18) of the Gauss $S$-fraction coefficients.
* **Theorem 2**: the elementary Beta-integral proof of the two main ranges
  $0<\alpha<1$ and $1<\alpha<2$, including the identity (1.6) and the
  subspace argument via $W_n=(1-x)\mathcal P_{n-2}$.
* **Theorem 3**: the exact integer-endpoint classification (1.9)--(1.12) via
  the jet form $B_M(u,v)=\sum_{a+b=M}\binom{M}{a}u_av_b$ and its restrictions
  to $U_n$.
* **Proposition 4**: the positive-definite Beta representation for $\alpha<0$
  and the sharp threshold: $H_n(\alpha)\succeq0$ for all $n\ge1$ iff
  $\alpha\le0$.
* The exact Pontryagin index formula (7.1), the sharp index jumps at
  $\alpha=1,2$ and the interpretation of the family as Pontryagin index one
  on $1<\alpha<2$ versus index $n-1$ on $0<\alpha<1$.

No literature-priority claim is made for any of these statements.
