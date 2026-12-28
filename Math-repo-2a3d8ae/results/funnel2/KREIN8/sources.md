# Sources: archived inputs, classical tools, and new material

This file separates (A) statements quoted from the accepted archive,
(B) classical tools used (mostly proved inside `report.md`), and (C) the new
results of this report.

## A. Archived inputs quoted (not re-proved)

### A1. Fractional Fourier–Galerkin setup and the open point

Archive path:
`results/fractional_krein_space_findings/swarm_smy58rl4k_m4/report.md`
(member `m4`, swarm `smy58rl4k`).

Quoted conventions and formulas:

* Equations (1.1):
  \[
  e_n(x)=\frac{e^{inx}}{\sqrt{2\pi}}\quad(n\in\mathbb Z),\qquad
  A_s:=(-\Delta)^s+m^2,\qquad
  A_s e_n=a_n e_n,\qquad a_n:=|n|^{2s}+m^2 ,
  \]
  with $s>0$, $m>0$, and
  $\widehat\varphi(n)=\frac1{2\pi}\int_0^{2\pi}e^{-inx}\varphi(x)\,dx$.
* Equations (1.24):
  \[
  A_{s,N}:=P_NA_sP_N,\qquad W_{b,N}:=P_NM_{w_b}P_N,
  \qquad w_b(x):=\cos x+b,\quad b\in(-1,1),
  \]
  where $P_N$ is the orthogonal projection onto
  $\operatorname{span}\{e_n:|n|\le N\}$.
* Theorem C(2), equations (1.25)–(1.28):
  \[
  \lambda_k(W_{b,N})=b+\cos\frac{k\pi}{2N+2},\qquad k=1,\dots,2N+1,
  \]
  \[
  q_N(b):=\left\lceil 2(N+1)\frac{\arccos b}{\pi}\right\rceil-1,
  \qquad
  \frac{q_N(b)}{2N+1}\longrightarrow\frac{\arccos b}{\pi}
  =\frac{|\{x\in[0,2\pi):w_b(x)<0\}|}{2\pi}.
  \]
  Here the theorem defines $q_N(b)$ as the number of negative eigenvalues of
  the truncated generalized eigenvalue problem
  $A_{s,N}u=\lambda W_{b,N}u$, $0\ne u\in V_N$, counted with multiplicity
  (finite eigenvalues; the statement includes the case when $W_{b,N}$ is
  singular).
* §6, "What is not claimed", item 1, verbatim quote:
  > No general Weyl law for arbitrary smooth sign-changing multiplication
  > weights is proved here; Theorem C gives the exact truncation index for the
  > single trigonometric weight $w_b(x)=\cos x+b$ (where the compression is a
  > path adjacency matrix) and the infinite-index no-go. For a general weight
  > $w$ one would need a Szegő/Birman–Solomyak eigenvalue-distribution argument
  > for $P_NM_wP_N$; that is outside this report.

**Use in this report.** We use the definitions (1.1), (1.9) of $A_s$, $e_n$,
$P_N$, $A_{s,N}$, $W_{w,N}$ and the Fourier-coefficient convention; the
$d=1$ formula (1.25)–(1.28) is quoted for comparison in Remark 1 and checked
in `verify.py`. The present Theorem 1–3 are not in the archived report: they
give a uniform $O(d)$ finite-size error bound for every real trigonometric
polynomial of degree at most $d$, sharpness in $d$, and the corresponding
fractional truncation statement.

### A2. Qualitative Toeplitz eigenvalue distribution

Archive path:
`results/fractional_krein_space_findings/swarm_smy58rl4k_m6/report.md`
(member `m6`, swarm `smy58rl4k`).

Quoted statement, Lemma 3 (equation (3.4)):
> Let $g\in C(\mathbb T)$ be real with Fourier coefficients
> $a_m=\widehat g(m)$ satisfying $\sum_{m\in\mathbb Z}|a_m|<\infty$, and let
> $T_N(g)_{jk}=a_{j-k}$, $0\le j,k\le N-1$. Then for every continuous $F$ on
> $[-\|g\|_\infty,\|g\|_\infty]$,
> $$\lim_{N\to\infty}\frac1N\sum_{j=1}^N F\bigl(\lambda_j(T_N(g))\bigr)
> =\frac1{2\pi}\int_0^{2\pi}F(g(\theta))\,d\theta.$$

**Use in this report.** Only as background and for the qualitative statement
that for smooth (in particular, absolutely summable Fourier coefficient)
symbols the leading density of positive/negative Toeplitz eigenvalues is
$\mu_\pm(g)$. We do not quote its proof or re-prove its asymptotic statement;
Theorem 1 is a different, stronger-in-$N$ quantitative bound valid only for
trigonometric polynomial symbols, which is not contained in Lemma 3.

### A3. Context only (not used in proofs)

* `results/fractional_krein_space_findings/swarm_smy58rl4k_m7/report.md`
  treats signed Källén–Lehmann Hankel inertia; it is not used here.
* `results/relativistic_mechanics_findings.tex`, Volume I, Open problems
  items 4 ("Quantum positivity/ghosts") and 5 ("Branch/pole prescriptions
  for mass-shell fractional equations") motivate the general ghost/positivity
  theme but are not quoted or used in any proof.
* `results/fractional_qft_string_findings.tex`, Part II (Källén–Lehmann
  weight $\rho_\alpha(m^2)=\sin(\pi\alpha)m^{-2\alpha}/\pi$, positive for
  $0<\alpha<1$ and negative for $1<\alpha<2$) is context only.
* `results/fractional_operator_spectral_theory_findings.tex`, Part V
  (finite Toeplitz sections of power-singularity Toeplitz operators) is
  general background only; none of its asymptotic results are used.

## B. Classical tools

The following are standard, and complete short proofs are supplied in
`report.md` where they are used:

1. **Fourier coefficients and Laurent polynomial zero count:** a nonzero
   real trigonometric polynomial of degree at most $d$ has at most $2d$ zeros
   on the unit circle, counted with multiplicity; used in Lemma 1.
2. **Elementary equidistribution/counting on a regular grid:** an interval of
   length $L$ contains an integer count differing from $L$ by at most $1$;
   used in Lemma 2.
3. **Circulant matrix diagonalization by Fourier vectors:** proved in
   Lemma 3.
4. **Cauchy interlacing for a principal submatrix:** proved in Lemma 4 via
   the Courant–Fischer min–max principle.
5. **Sylvester's law of inertia (congruence):** if $A$ is Hermitian
   positive definite and $W$ is Hermitian, then $A^{-1/2}WA^{-1/2}$ and $W$
   have the same numbers of positive, negative and zero eigenvalues; used in
   Theorem 2.

No external literature is relied on. No literature-priority claim is made.

## C. New material in this report (`report.md`)

* **Lemma 1:** the negative/positive set of a nonzero real trigonometric
  polynomial of degree at most $d$ has at most $d$ connected arcs.
* **Lemma 2:** discrepancy bound $| \#(\Theta_M\cap E)-M|E|/(2\pi)|\le r$
  for a union of $r$ open arcs.
* **Lemma 3:** exact circulant sampling lemma: for $M=n+d$, the $M\times M$
  circulant matrix with samples $w(2\pi q/M)$ has leading $n\times n$ block
  exactly $T_n(w)$ (no aliasing because $M=n+d$).
* **Lemma 4:** self-contained proof of Cauchy interlacing.
* **Theorem 1:** the uniform bounds
  $|n_\mp(T_n(w))-n\mu_\mp(w)|\le r_\mp(w)+d\max\{\mu_\mp(w),1-\mu_\mp(w)\}\le2d$
  and $|n_0(T_n(w))-n\mu_0(w)|\le4d$ for every real trigonometric polynomial
  of degree at most $d$ and every $n\ge1$.
* **Theorem 2:** for the fractional Fourier–Galerkin truncation (1.9), the
  exact identification $n_\pm(W_{w,N})=n_\pm(T_{2N+1}(w))$ and the explicit
  errors $|q_N^\pm(w)-(2N+1)\mu_\pm(w)|\le2d$, independent of $s,m$, together
  with the generalized-eigenvalue interpretation of the truncated pencil
  (1.13).
* **Theorem 3:** exact sharpness witness $w(\theta)=\cos(d\theta)$,
  $n=d$, giving $T_d(w)=0$ and error $d/2$; hence the $O(d)$ order is sharp
  and any universal constant is at least $1/2$.
* All proofs in Section 2 of `report.md`, all endpoint/tangential-zero
  remarks, and the deterministic checks in `verify.py`.
