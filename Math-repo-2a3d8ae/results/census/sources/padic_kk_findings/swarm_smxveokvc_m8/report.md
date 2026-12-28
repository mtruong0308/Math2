# Adelic Kaluza--Klein: exact spectrum, product-formula obstruction, spectral-zeta divergence and the Poisson trace formula

*Swarm `smxveokvc`, member `m8` (direction d4).  All files are in
`.ultramath/smxveokvc/m8/`.*

## 0. Summary and ledger

We formulate an **adelic Kaluza--Klein (KK) circle** whose internal space is the
compact adelic quotient
$$X=\mathbb A_{\mathbb Q}/\mathbb Q,\qquad \widehat X\simeq\mathbb Q ,$$
with mode lattice the rational numbers (instead of $\mathbb Z$ for
$\mathbb R/L\mathbb Z$), and with local KK radii $\rho_v=|R_v|_v$ coming from an
idele class $[R]\in\mathbb A_{\mathbb Q}^\times/\mathbb Q^\times$.  The main
results are:

1. **Product-formula mass theorem (Theorem 2.1).**  For every mode
   $q\in\mathbb Q^\times$ the local KK masses $m_v(q)=|q|_v/\rho_v$ satisfy
   $\prod_v m_v(q)=1$ (a finite product; $m_v(q)=1$ for almost all $v$), and
   $m_\infty(q)=\prod_p m_p(q)^{-1}$.  The only multiplicative adelic invariant
   is identically $1$; the unrenormalised additive mass-squared
   $\sum_v m_v(q)^2$ is $+\infty$ for every mode.
2. **Spectrum and compact-resolvent criterion (Proposition 3.2, Theorem 3.4).**  For
   positive weights $c_v$ with $c_\infty>0$ and $\sum_p c_p<\infty$, the diagonal
   operator $L_c$ on $L^2(X)$ with $L_c\chi_q=\lambda_c(q)\chi_q$,
   $\lambda_c(q)=\sum_v c_v|q|_v^2$, has compact resolvent **iff**
   $c_p p^2\to\infty$.  For $q=a/b$ reduced one has the explicit formula
   $$\lambda_c(a/b)=c_\infty\frac{a^2}{b^2}+\sum_p c_p
   +\sum_{p\mid b}c_p\bigl(p^{2v_p(b)}-1\bigr)
   -\sum_{p\mid a}c_p\bigl(1-p^{-2v_p(a)}\bigr).$$
   **Product-formula obstruction:** weights coming from a radius
   ($c_v=\rho_v^{-2}$) have $c_p=1$ for almost all $p$, hence $\sum_p c_p=\infty$
   and $\lambda_c\equiv\infty$ on every non-zero character.  A finite adelic
   Laplacian requires non-idele weights such as $c_p=p^{-\alpha}$,
   $1<\alpha<2$.
3. **Spectral-zeta divergence theorem (Theorem 4.1).**  For every admissible
   weight with compact resolvent, the eigenvalue counting function satisfies
   $N_c(T)\ge \exp(c_C(\log T)^C)$ for every $C>0$ and large $T$.  Consequently
   $$\sum_{q\in\mathbb Q^\times}\lambda_c(q)^{-s}=+\infty\qquad\text{for every }s>0.$$
   Thus the adelic KK spectral zeta has empty half-plane of convergence,
   in sharp contrast with the archimedean circle ($2L^{2s}\zeta(2s)$, holomorphic
   for $\Re s>1/2$).  The heat trace $\Theta_c(t)=\sum_q e^{-t\lambda_c(q)}$
   nevertheless converges for every $t>0$ (Theorem 4.3).
4. **Exact local $p$-adic Gaussian Fourier transform (Lemma 5.1) and Poisson--Connes
   trace formula (Theorem 5.3).**  For $s>0$, $\xi\in\mathbb Q_p$,
   $$F_s(\xi)=\int_{\mathbb Q_p}e^{-s|x|_p^2}\psi_p(\xi x)\,dx
   =(1-p^{-1})\sum_{j\le v_p(\xi)}e^{-s p^{2j}}p^j
   -p^{v_p(\xi)}e^{-s p^{2v_p(\xi)+2}}\quad(\xi\ne0),$$
   $$F_s(0)=(1-p^{-1})\sum_{j\in\mathbb Z}e^{-s p^{2j}}p^j .$$
   Under natural growth hypotheses (satisfied by $c_p=p^{-\alpha}$, $1<\alpha<2$),
   the adelic Gaussian $f_t(x)=e^{-t\sum_v c_v|x_v|_v^2}$ is in $L^1(\mathbb A)$
   with $L^1$ Fourier transform and
   $$\Theta_c(t)=\sum_{q\in\mathbb Q}\widehat f_t(q)
   =\sum_{q\in\mathbb Q}\sqrt{\frac{\pi}{t c_\infty}}\,
   e^{-\pi^2q^2/(t c_\infty)}\prod_p F_{t c_p}(q).$$
5. **Relation to $\zeta$, Euler products and $P(s)$ (Section 6).**  Tate's
   adelic zeta integral factorises, giving
   $\pi^{-s/2}\Gamma(s/2)\zeta(s)=\prod_v Z_v(s)$ with
   $Z_p(s)=(1-p^{-s})^{-1}$ and
   $\log\zeta(s)=\sum_{k\ge1}P(ks)/k$.  The prime zeta $P(s)=\sum_p p^{-s}$ is a
   sum over **places**; it is the place-zeta of the unit mode for the non-idele
   radii $\rho_p=1/p$ (for an idele radius, $m_p(q)=1$ for almost all $p$, so
   the place sum diverges).  This is consistent with the divergence
   obstructions of the companion note `results/padic_prime_zeta_note.md`.
6. **Certified numerics (Section 7, file `checks_output.txt`).**  Independent
   computations to 20--30 digits: heat trace
   $\Theta_c(10)=1.00000001942875350656340435974$ with rigorous tail
   $<1.6\cdot10^{-26}$; local Fourier formula; classical theta Poisson identity
   to $10^{-40}$; counting function and partial spectral zeta sums; integer-weight
   DP counts; and a resummation check of the Poisson trace formula agreeing with
   the independently certified heat trace to $4.5\cdot10^{-8}$ (with the
   truncation error decreasing like $O(1/B)$).

| item | status |
|---|---|
| product-formula mass identity | proved (Thm 2.1) |
| explicit spectrum $\lambda_c(a/b)$ | proved (Prop 3.2) |
| compact-resolvent criterion | proved (Thm 3.4) |
| product-formula obstruction for idele radii | proved (Cor 3.5) |
| spectral zeta divergence for all $s>0$ | proved (Thm 4.1) |
| heat trace convergence and smoothness | proved (Thm 4.3) |
| local $p$-adic Gaussian Fourier transform | proved (Lemma 5.1) |
| Poisson--Connes trace formula | proved under explicit growth hypotheses (Thm 5.3) |
| Tate factorization and Euler product relation | standard, Section 6.1 |
| certified heat trace, counting, local Fourier, theta, Poisson resummation | computed (Sections 7, `checks_output.txt`) |
| regularised adelic spectral zeta / zero distribution | open |
| canonical renormalised $P_\ell(s)$ | open (not our direction; see note) |
| Hecke-character adelic KK towers | only framework; open |

---

## 1. The adelic KK circle: definitions and basic structure

Let $\mathbb A=\mathbb A_{\mathbb Q}=\mathbb R\times\prod'_p\mathbb Q_p$ be the
adele ring, with normalized absolute values $|p|_p=p^{-1}$, $|x|_\infty$ the
usual one.  The product formula is
$$\prod_v|q|_v=1\qquad(q\in\mathbb Q^\times),$$
the product being finite.  Fix the standard additive character
$\psi=\prod_v\psi_v$, $\psi_\infty(x)=e^{2\pi ix}$,
$\psi_p(x)=e^{-2\pi i\{x\}_p}$, and Haar measure $dx_\infty=$ Lebesgue,
$dx_p(\mathbb Z_p)=1$.  Then $\mathbb A$ is self-dual, $\mathbb Q\subset\mathbb A$
is discrete cocompact and $\operatorname{vol}(\mathbb A/\mathbb Q)=1$.

**Definition 1.1 (adelic KK circle).**  The internal space is the compact
abelian group
$$X:=\mathbb A/\mathbb Q .$$
Its Pontryagin dual is canonically
$$\widehat X\simeq\mathbb Q,\qquad q\longleftrightarrow\chi_q(x)=\psi(qx).$$
Thus the KK modes are in bijection with $q\in\mathbb Q$ (not with $\mathbb Z$ as
for the real circle $\mathbb R/L\mathbb Z$).  The mode $q$ has local momentum
$|q|_v$ at the place $v$.

A **choice of KK radius** is an idele class $[R]\in\mathbb A^\times/\mathbb Q^\times$.
Its content is $|R|_{\mathbb A}=\prod_v|R_v|_v$ (finite product); multiplying
$R$ by $q\in\mathbb Q^\times$ does not change the content by the product formula.
Every idele class has a representative of content $1$ (change $R_\infty$ only).
Put
$$\rho_v:=|R_v|_v>0 .$$
Then $\rho_p=1$ for almost all $p$, $\rho_p\in p^{\mathbb Z}$ for every $p$, and
(for a content-one representative) $\prod_v\rho_v=1$.

**Definition 1.2 (local KK masses).**  For $q\in\mathbb Q^\times$ and a place $v$
put
$$m_v(q):=\frac{|q|_v}{\rho_v}.$$
Since $|q|_v=1$ for almost all $v$ and $\rho_v=1$ for almost all $v$, one has
$m_v(q)=1$ for almost all $v$.

**Comparison with the archimedean circle.**  For $S^1(L)=\mathbb R/L\mathbb Z$
the dual lattice is $\frac1L\mathbb Z$, the modes are $k/L$ ($k\in\mathbb Z$),
the eigenvalues of the standard Laplacian are $(k/L)^2$, the heat trace is
$\sum_{k\in\mathbb Z}e^{-tk^2/L^2}$ and the spectral zeta is
$2L^{2s}\zeta(2s)$.  In the adelic case the dual lattice $\mathbb Q$ is dense in
$\mathbb A$, and the local radii are constrained by the product formula
(Section 2).  For finite-level $p$-adic circles
$\mathbb Z/p^n\mathbb Z$, $p^{-n}\mathbb Z_p/\mathbb Z_p$, $\mathbb Z_p$,
$\mathbb Q_p/\mathbb Z_p$ see direction d2 of this swarm; we do not reproduce
them here.

---

## 2. The product-formula mass theorem

**Theorem 2.1 (adele mass formula).**  Let $[R]\in\mathbb A_{\mathbb Q}^\times/\mathbb Q^\times$
and let $\rho_v=|R_v|_v$ be a representative (not necessarily of content $1$).
For every $q\in\mathbb Q^\times$ the local masses $m_v(q)=|q|_v/\rho_v$
satisfy:
$$\prod_{v}m_v(q)=\frac{1}{|R|_{\mathbb A}},\qquad
m_v(q)=1\ \text{for almost all }v .$$
In particular, for a content-one representative,
$$\prod_v m_v(q)=1,\qquad
m_\infty(q)=\prod_p m_p(q)^{-1}
=\prod_{p}m_p(q)^{-1}\ \text{(finite product)} .$$
Moreover
$$\sum_v\log m_v(q)=0\quad\text{(finite sum)},\qquad
\sum_vm_v(q)^2=\sum_vm_v(q)^{-2}=+\infty .$$

*Proof.*  Since $m_v(q)=1$ for almost all $v$, the product is a finite product
and by the product formula
$$\prod_vm_v(q)=\frac{\prod_v|q|_v}{\prod_v\rho_v}
=\frac{1}{|R|_{\mathbb A}}.$$
Taking logarithms gives the additive statement; the last assertion follows
because $m_v(q)=1$ for infinitely many $v$ (indeed for all $v$ outside the
finite set $\{v:|q|_v\ne1\text{ or }\rho_v\ne1\}$).  $\square$

**Corollary 2.2 (no additive adelic mass).**  Any quantity of the form
$\sum_v\Phi(m_v(q))$ with $\Phi(1)=0$ and $\Phi\ge0$ is either identically $0$
(if $\Phi$ vanishes on a neighbourhood of $1$ in the relevant topology) or
$+\infty$; the unrenormalised KK mass-squared $\sum_vm_v(q)^2$ diverges for
every mode.  An additive spectral invariant requires an extra regulator
$w_v\to0$, breaking the product-formula symmetry (Section 3).

---

## 3. Adelic Laplacians with weights: spectrum and product-formula obstruction

Let $c=(c_v)_{v\le\infty}$ be positive real numbers with $c_\infty>0$ and
$\sum_pc_p<\infty$.  For $q\in\mathbb Q$ define
$$\lambda_c(q):=\sum_vc_v|q|_v^2 .$$
For $q\ne0$ this is a finite sum because $|q|_v=1$ for almost all $v$; for $q=0$
set $\lambda_c(0)=0$.  Let $\{\chi_q\}_{q\in\mathbb Q}$ be the orthonormal
character basis of $L^2(X)=L^2(\mathbb A/\mathbb Q)$ (normalize Haar measure on
$X$ to total mass $1$).

**Definition 3.1.**  $L_c$ is the self-adjoint operator on $L^2(X)$ with
$$L_c\chi_q=\lambda_c(q)\chi_q,\qquad
\operatorname{Dom}(L_c)=\Bigl\{f=\sum_qf_q\chi_q:\ \sum_q|\lambda_c(q)f_q|^2<\infty\Bigr\}.$$
Equivalently, $L_c$ is the form sum $\sum_vc_vL_v$ of the local Vladimirov
operators $L_v$ (with symbol $|q|_v^2$) restricted to the character basis of
$X$; the summability of $c_p$ is exactly what makes the form finite on every
character.

**Proposition 3.2 (explicit spectrum).**  Let $q=a/b$ with $a\in\mathbb Z\setminus\{0\}$,
$b\ge1$, $\gcd(a,b)=1$, and put $S:=\sum_pc_p$.  Then
$$\lambda_c(a/b)
=c_\infty\frac{a^2}{b^2}+S
+\sum_{p\mid b}c_p\bigl(p^{2v_p(b)}-1\bigr)
-\sum_{p\mid a}c_p\bigl(1-p^{-2v_p(a)}\bigr). \tag{3.1}$$
Consequently, writing
$$W_+(b):=\sum_{p\mid b}c_p\bigl(p^{2e_p}-1\bigr)\ge0,\qquad
W_-(a):=\sum_{p\mid a}c_p\bigl(1-p^{-2f_p}\bigr)\in[0,S],$$
we have
$$c_\infty\frac{a^2}{b^2}+W_+(b)\ \le\ \lambda_c(a/b)\ \le\
S+c_\infty\frac{a^2}{b^2}+W_+(b). \tag{3.2}$$

*Proof.*  For $p\nmid ab$, $|q|_p=1$.  For $p\mid a$ (so $p\nmid b$) one has
$v_p(q)=v_p(a)=f>0$ and $|q|_p=p^{-f}$, so the contribution is
$c_pp^{-2f}$.  For $p\mid b$ ($e=v_p(b)>0$) one has $|q|_p=p^e$, contribution
$c_pp^{2e}$.  Hence
$$\lambda_c(a/b)=c_\infty\frac{a^2}{b^2}
+\sum_{p\nmid ab}c_p+\sum_{p\mid a}c_pp^{-2f_p}+\sum_{p\mid b}c_pp^{2e_p}.$$
Using $\sum_{p\nmid ab}c_p=S-\sum_{p\mid a}c_p-\sum_{p\mid b}c_p$ gives
(3.1).  Since $W_-(a)\in[0,S]$, (3.2) follows.  $\square$

**Remark 3.3.**  If $\sum_pc_p=\infty$ and $c_p\ge0$, then for every
$q\in\mathbb Q^\times$ one has $|q|_p=1$ for all but finitely many $p$, so
$\lambda_c(q)\ge\sum_{p\nmid q}c_p=\infty$.  Thus a finite-valued adelic
Laplacian requires $\sum_pc_p<\infty$.

**Theorem 3.4 (compact-resolvent criterion).**  Assume $c_\infty>0$ and
$\sum_pc_p<\infty$.  Then $L_c$ has compact resolvent (equivalently, the
spectrum is discrete and $\lambda_c(q)\to\infty$ as $q$ varies over $\mathbb Q$)
if and only if
$$c_pp^2\longrightarrow\infty\qquad(p\to\infty). \tag{3.3}$$

*Proof.*  ($\Rightarrow$) Suppose (3.3) fails.  Then there is $M>0$ and a
sequence of distinct primes $p_j\to\infty$ with $c_{p_j}p_j^2\le M$.  For
$q_j=1/p_j$ formula (3.1) gives
$$\lambda_c(1/p_j)=S+\frac{c_\infty}{p_j^2}+c_{p_j}(p_j^2-1)
\le S+c_\infty+M .$$
Thus infinitely many distinct eigenvalues lie in a bounded interval; the
spectral projection onto $[0,S+c_\infty+M]$ has infinite rank and the resolvent
cannot be compact.  (Equivalently, $\lambda_c(q)$ does not tend to $\infty$.)

($\Leftarrow$) Assume (3.3).  Fix $T>0$ and let $q=a/b$ be reduced with
$\lambda_c(q)\le T$.  By (3.2), $W_+(b)\le T$ and
$c_\infty a^2/b^2\le T$.  For all sufficiently large $p$, (3.3) gives
$c_p(p^2-1)>T$, hence such $p$ cannot divide $b$; thus $b$ is supported on a
fixed finite set of primes.  For each such prime $p$, the exponent $e=v_p(b)$
is bounded because $c_p(p^{2e}-1)\to\infty$ as $e\to\infty$.  Hence there are
finitely many possible $b$; for each, $|a|\le b\sqrt{T/c_\infty}$, so finitely
many $a$.  Therefore $\{q:\lambda_c(q)\le T\}$ is finite for every $T$,
i.e. $L_c$ has compact resolvent.  $\square$

**Corollary 3.5 (product-formula obstruction).**  Let $[R]\in\mathbb A^\times/\mathbb Q^\times$
and put $c_v=\rho_v^{-2}$ with $\rho_v=|R_v|_v$ (the unrenormalised
sum-of-local-Laplacians with radius weights).  Then $\rho_p=1$ for almost all
$p$, hence $c_p=1$ for almost all $p$, hence $\sum_pc_p=\infty$ and
$\lambda_c(q)=\infty$ for every $q\in\mathbb Q^\times$.  No idele radius gives
a finite compact-resolvent adelic Laplacian.  Even a content-one normalisation
$\prod_v\rho_v=1$ cannot help, since it does not change the fact that almost all
$p$-components are units.

**Remark 3.6 (examples).**
* (i) $c_p=p^{-\alpha}$: $\sum_pc_p<\infty\iff\alpha>1$, and
  $c_pp^2=p^{2-\alpha}\to\infty\iff\alpha<2$.  Hence precisely
  $1<\alpha<2$ gives compact resolvent.  We use $\alpha=3/2$ for the certified
  numerics.
* (ii) $\alpha=2$ (idele-like local exponent): $c_p=p^{-2}$,
  $\sum_pc_p=P(2)<\infty$, but $c_pp^2=1$; formula (3.1) gives
  $$\lambda_c(1/p)=P(2)+1+\frac{c_\infty-1}{p^2}.$$
  With $c_\infty=1$ this equals $P(2)+1$ for every prime $p$: infinitely many
  distinct modes have exactly the same eigenvalue, accumulation at $P(2)+1$, so
  compact resolvent fails.  This is verified numerically in `checks_output.txt`
  for $p=2,3,5,7,101,1009$.
* (iii) $\alpha\le1$: $\sum_pc_p=\infty$; $L_c$ is not finite on any character.

---

## 4. Spectral-zeta divergence and heat trace

**Theorem 4.1 (counting function grows faster than any power).**  Assume
$c_\infty>0$, $\sum_pc_p<\infty$ and $c_pp^2\to\infty$.  Let
$$N_c(T):=\#\{q\in\mathbb Q:\ 0<\lambda_c(q)\le T\}.$$
Then for every $C>0$ there exist $c_C>0$ and $T_C$ such that
$$N_c(T)\ge\exp\!\bigl(c_C(\log T)^C\bigr)\qquad(T\ge T_C). \tag{4.1}$$
In particular $N_c(T)/T^A\to\infty$ for every $A>0$, and for every $s>0$
$$Z_c(s):=\sum_{q\in\mathbb Q^\times}\lambda_c(q)^{-s}=+\infty. \tag{4.2}$$

*Proof.*  Put $a_p:=c_p(p^2-1)>0$.  By (3.3), $a_p\to\infty$, and
$$\sum_p\frac{a_p}{p^2}=\sum_pc_p\left(1-\frac1{p^2}\right)\le\sum_pc_p<\infty. \tag{4.3}$$
We need the following elementary growth lemma.  **No monotonicity of $a_p$ is
assumed**; the point is that an initial segment is not required, because the
sum of $1/p^2$ over any $m$ primes is at most the sum over the first $m$
primes.

*Lemma.*  Let $a_p>0$ satisfy $a_p\to\infty$ and $\sum_p a_p/p^2<\infty$.
Then for every $C>0$ one has
$$m(B):=\#\{p:a_p\le B\}\ge(\log B)^C\qquad\text{for all sufficiently large }B.$$

*Proof of lemma.*  Suppose not: for some $C>0$ there are arbitrarily large $B$
with $m(B)<(\log B)^C$.  Let $p_1<p_2<\cdots$ be the primes and put $m=m(B)$.
Since $\{p:a_p\le B\}$ has $m$ elements, and the sum of $1/p^2$ over any $m$
primes is maximized by the first $m$ primes,
$$\sum_{p:a_p>B}\frac1{p^2}
\ge \sum_{i>m}\frac1{p_i^2}.$$
By Chebyshev, $p_m\le C_0m\log(m+2)\le C_1(\log B)^C\log\log(3B)$ for
large $B$, and the standard tail bound (from Chebyshev's lower bound
$\pi(x)\gg x/\log x$) gives
$$\sum_{i>m}\frac1{p_i^2}\ge\frac{c}{p_m\log(2p_m)}
\ge \frac{c'}{(\log B)^C\log\log(3B)}.$$
Hence, using $a_p>B$ for $p\notin\{a_p\le B\}$,
$$\sum_p\frac{a_p}{p^2}\ge B\sum_{p:a_p>B}\frac1{p^2}
\ge \frac{c'\,B}{(\log B)^C\log\log(3B)}\longrightarrow\infty,$$
contradicting (4.3).  $\square$

(For orientation: the conclusion is also immediate if one *does* assume $a_p$
nondecreasing, replacing the comparison with the first $m$ primes by
$p\ge p_{m+1}\Rightarrow a_p>B$.  But monotonicity is not needed.  Summability
$\sum_pc_p<\infty$, on the other hand, is essential: it is exactly (4.3).)

Now fix $T$ large, put $B=\sqrt T$, $m=m(B)$ and choose $k=\lfloor m/2\rfloor$.
For every squarefree $b$ which is a product of $k$ primes from
$\{p:a_p\le B\}$ we have
$$W_+(b)=\sum_{p\mid b}a_p\le kB\le \frac{\pi(B)}{2}\sqrt T
\le \frac T2$$
for large $T$.  Moreover
$$\lambda_c(1/b)=S+\frac{c_\infty}{b^2}+W_+(b)\le S+c_\infty+\frac T2\le T$$
for $T\ge 2(S+c_\infty)$ (using $c_\infty/b^2\le c_\infty$).  The number of
such $b$ is at least $\binom{m}{k}\ge 2^{m/2}$ for large $m$.  Therefore
$$N_c(T)\ge 2^{m/2}\ge \exp\!\Bigl(\frac{c_C}{2}(\log\sqrt T)^C\Bigr),$$
which proves (4.1).  Finally, for any $s>0$,
$$Z_c(s)\ \ge\ \sum_{0<\lambda_c(q)\le T}\lambda_c(q)^{-s}
\ \ge\ T^{-s}N_c(T)\ \ge\ \exp\!\bigl(c_C(\log T)^C-s\log T\bigr)\to\infty$$
as $T\to\infty$, since $C$ can be chosen larger than $1$.  $\square$

**Remark 4.1b (a universal linear lower bound).**  For *every* admissible weight
there is $c>0$ with $N_c(T)\ge cT$ for all large $T$.  Indeed take
$b=2^e$ with $e=\lfloor\frac12\log_2(T/(2c_2))\rfloor$, so
$W_+(2^e)=c_2(4^e-1)\le T/2$ and $b\asymp T^{1/2}$.  For every odd $a$ with
$|a|\le b\sqrt{T/(2c_\infty)}$ (there are $\asymp T$ of them) formula (3.1)
gives $\lambda_c(a/b)\le c_\infty a^2/b^2+W_+(b)+S\le T$ for large $T$.  In
particular $Z_c(s)=+\infty$ for all $0<s\le1$ for every admissible weight;
Theorem 4.1 upgrades this to all $s>0$ using the summability of $c_p$.

**Corollary 4.1c (explicit regular-growth form).**  If, in addition to
$c_\infty>0$ and $\sum_pc_p<\infty$, one assumes either (i) $a_p=c_p(p^2-1)$ is
nondecreasing along the primes, or (ii) the lower bound
$m(B)=\#\{p:a_p\le B\}\ge c_C(\log B)^C$ for every $C>0$ and large $B$ (in
particular (ii) holds for the family $c_p=p^{-\alpha}L(p)$, $1<\alpha<2$, with
$L$ bounded above and below), then the proof above yields (4.1) and (4.2)
verbatim.  In fact (ii) is a consequence of (i) together with
$\sum_pa_p/p^2<\infty$, and by the Lemma both are automatically satisfied by
every admissible weight of Theorem 4.1, so the general statement remains valid.

**Remark 4.1a (on the growth hypothesis).**  The proof of Theorem 4.1 uses only
$a_p\to\infty$ and $\sum_pa_p/p^2<\infty$, i.e. compact resolvent plus
$\sum_pc_p<\infty$; no monotonicity or regular variation of $c_p$ is required.
In particular the theorem applies to the family $c_p=p^{-\alpha}L(p)$ with
$1<\alpha<2$ and $L$ bounded above and below (and much more generally).
Sequences such as $a_p\approx e^{e^p}$ (corresponding to
$c_p\approx p^{-2}e^{e^p}$) would make $m(B)$ small, but they violate
$\sum_pc_p<\infty$ (indeed $\sum_p p^{-2}e^{e^p}=\infty$), so they are not
admissible weights in Theorem 4.1; the summability is used in (4.3).

**Remark 4.2.**  The proof only uses the modes $q=1/b$ with $b$ squarefree.  The
integer-weight variant $c_p=\lceil\sqrt p\rceil/(p^2-1)$ has
$W_+(p^e)=\lceil\sqrt p\rceil(1+p^2+\cdots+p^{2e-2})\in\mathbb Z$, so the
squarefree counts $\#\{b:W_+(b)\le T\}$ are computed exactly by the DP
$\prod_p(1+x^{\lceil\sqrt p\rceil})$; the table in Section 7 shows
$\log N/\log T$ rising from $2.1$ at $T=10$ to $8.1$ at $T=200$, confirming
super-polynomial growth.  For $c_p=p^{-3/2}$ the exact counting function
$N_c(T)$ and partial zeta sums are tabulated for $T=2,\dots,8$ (e.g.
$N_c(8)=4188$ and $\sum_{\lambda\le8}\lambda^{-1}=605.1109637\ldots$).

**Theorem 4.3 (heat trace).**  Assume $c_\infty>0$, $\sum_pc_p<\infty$ and
$$\sum_p p\,e^{-t c_p(p^2-1)}<\infty \qquad\text{for the given }t>0. \tag{4.4}$$
Then
$$\Theta_c(t):=\sum_{q\in\mathbb Q}e^{-t\lambda_c(q)}$$
converges absolutely, and defines a $C^\infty$ function of $t>0$.  If (4.4)
holds for every $t>0$ (e.g. for $c_p=p^{-\alpha}$, $1<\alpha<2$), then
$\Theta_c\in C^\infty(0,\infty)$.

*Proof.*  By (3.2), $\lambda_c(a/b)\ge c_\infty a^2/b^2+W_+(b)$.  Hence
$$\sum_{a,b\atop (a,b)=1}e^{-t\lambda_c(a/b)}
\le\sum_{b\ge1}e^{-tW_+(b)}\sum_{a\in\mathbb Z}e^{-t c_\infty a^2/b^2}
\le\sum_b e^{-tW_+(b)}\Bigl(1+b\sqrt{\frac{\pi}{t c_\infty}}\Bigr).$$
The sums $G(t)=\sum_b e^{-tW_+(b)}$ and $H(t)=\sum_b b\,e^{-tW_+(b)}$
factorise by multiplicativity of $W_+$:
$$G(t)=\prod_p\sum_{e\ge0}e^{-t c_p(p^{2e}-1)},\qquad
H(t)=\prod_p\sum_{e\ge0}p^e e^{-t c_p(p^{2e}-1)}.$$
The $e=1$ terms are $e^{-t c_p(p^2-1)}$ and $p e^{-t c_p(p^2-1)}$; the $e\ge2$
terms decay super-exponentially, so both products converge by (4.4) and
$\sum c_p<\infty$.  Thus $\Theta_c(t)<\infty$.  Smoothness follows by
dominating $\lambda_c(q)^n e^{-t\lambda_c(q)}\le C_n e^{-(t/2)\lambda_c(q)}$
and applying the same bound at $t/2$.  $\square$

**Remark 4.4.**  Theorems 4.1 and 4.3 exhibit a spectrum whose counting function
is subexponential in $T$ ($\exp(c(\log T)^C)$) but faster than every power, so
the heat trace converges for every $t>0$ while the spectral zeta diverges for
every $s>0$.  This is a genuine adelic phenomenon: no half-plane of convergence
survives, so no meromorphic continuation of a "naive" adelic KK spectral zeta
can exist without a new regularisation (open).

---

## 5. Local Gaussian Fourier transform and the Poisson--Connes trace formula

### 5.1 The local transform

**Lemma 5.1.**  For $p$ prime, $s>0$ and $\xi\in\mathbb Q_p$, with
$\psi_p(x)=e^{-2\pi i\{x\}_p}$ and $\int_{\mathbb Z_p}dx=1$:
$$F_s(\xi):=\int_{\mathbb Q_p}e^{-s|x|_p^2}\psi_p(\xi x)\,dx
=\begin{cases}
(1-p^{-1})\displaystyle\sum_{j\le v_p(\xi)}e^{-s p^{2j}}p^j
-p^{v_p(\xi)}e^{-s p^{2v_p(\xi)+2}},&\xi\ne0,\\[2ex]
(1-p^{-1})\displaystyle\sum_{j\in\mathbb Z}e^{-s p^{2j}}p^j,&\xi=0.
\end{cases} \tag{5.1}$$

*Proof.*  The shells $|x|_p=p^j$ ($j\in\mathbb Z$) have measure
$p^j(1-p^{-1})$.  Write $x=p^{-j}u$ with $u\in\mathbb Z_p^\times$; then
$dx=p^jdu$ and $\psi_p(\xi x)=\psi_p(\xi p^{-j}u)$.  The character integral over
the units is
$$J(c):=\int_{\mathbb Z_p^\times}\psi_p(cu)\,du
=\begin{cases}
1-p^{-1},&c\in\mathbb Z_p,\\
-p^{-1},&v_p(c)=-1,\\
0,&v_p(c)\le-2.
\end{cases}$$
For $c\in\mathbb Z_p$ this is trivial; for $v_p(c)=-1$ it is the Ramanujan sum
$-1$ over units mod $p$ times $p^{-1}$; for $v_p(c)\le-2$ the Ramanujan sum
$c_{p^k}(a)=0$ ($k\ge2$, $p\nmid a$).  With $c=\xi p^{-j}$,
$v_p(c)=v_p(\xi)-j$; hence the only nonzero contributions are $j\le v_p(\xi)$
(value $1-p^{-1}$) and $j=v_p(\xi)+1$ (value $-p^{-1}$).  Multiplying by
$e^{-s p^{2j}}p^j$ gives (5.1).  For $\xi=0$, $J(0)=1-p^{-1}$ for every shell,
giving the second formula.  $\square$

**Lemma 5.2 (local bounds).**  There is an absolute constant $C>0$ such that for
every prime $p$, every $s\in(0,1]$ with $s p^2\ge1$ (the range relevant below,
where $s=t c_p$ and $c_p p^2\to\infty$):
$$\sup_{\xi\in\mathbb Q_p}|F_s(\xi)|\le1+C\bigl(s+p e^{-s p^2}\bigr),\qquad
\int_{\mathbb Q_p}|F_s(\xi)|\,d\xi\le1+Cs+C p e^{-s p^2}. \tag{5.2}$$
Moreover $F_s(0)>0$, $F_s(0)\le1+C p e^{-s p^2}$ and
$|1-F_s(0)|\le C(s+p e^{-s p^2})$.

*Proof sketch.*  For $v=v_p(\xi)\ge0$, formula (5.1) gives
$|F_s(\xi)|\le1+\sum_{j\ge1}p^je^{-s p^{2j}}+C p e^{-s p^2}$; the sum is
$\le C' p e^{-s p^2}$ for $s p^2\ge1$ (and the finitely many small $p$ are
absorbed in $C$).  For $v=-e\le-1$, the difference of the two terms in (5.1)
is bounded by $C s\,p^{-3e+2}$ for $s\le1$; integrating over $|ξ|=p^e$ (measure
$p^e(1-p^{-1})$) gives $\sum_{e\ge1}C s\,p^{-2e+2}\le C' s$.  Integrating the
$v\ge0$ part over $|ξ|\le1$ (measure $1$) gives $\le1+C s+C p e^{-s p^2}$;
combining proves (5.2).  The bounds for $F_s(0)$ follow from
$F_s(0)=(1-p^{-1})\sum_j e^{-s p^{2j}}p^j$.  $\square$

### 5.2 The adelic Gaussian and Poisson summation

Let $c_\infty>0$, $c_p>0$, $\sum_pc_p<\infty$, and define for $x\in\mathbb A$
$$\lambda_c(x):=\sum_vc_v|x_v|_v^2,\qquad f_t(x):=e^{-t\lambda_c(x)}\quad(t>0).$$
(For $x\in\mathbb A$, $|x_p|_p\le1$ for almost all $p$, so the sum converges
absolutely by $\sum c_p<\infty$; $f_t$ is continuous.)

**Theorem 5.3 (Poisson--Connes trace formula).**  Assume $c_\infty>0$,
$\sum_pc_p<\infty$, $c_pp^2\to\infty$, and
$$\sum_p p\,e^{-t c_p p^2}<\infty \qquad\text{for the given }t>0. \tag{5.3}$$
Then $f_t\in L^1(\mathbb A)$, its Fourier transform
$\widehat f_t(\xi)=\int_{\mathbb A}f_t(x)\psi(-\xi x)\,dx$ belongs to
$L^1(\mathbb A)$, and
$$\Theta_c(t):=\sum_{q\in\mathbb Q}f_t(q)
=\sum_{q\in\mathbb Q}\widehat f_t(q), \tag{5.4}$$
with the absolute local-global factorisation
$$\widehat f_t(\xi)
=\sqrt{\frac{\pi}{t c_\infty}}\,e^{-\pi^2\xi_\infty^2/(t c_\infty)}
\prod_p F_{t c_p}(\xi_p), \tag{5.5}$$
where $F_s$ is given by (5.1) (with $F_s(0)$ at $\xi_p=0$).  Both series in
(5.4) converge absolutely.

*Proof.*  (i) $f_t\in L^1(\mathbb A)$.  By Tonelli,
$\|f_t\|_1=\prod_v\|f_{t,v}\|_1$ with $f_{t,v}(x_v)=e^{-tc_v|x_v|_v^2}$.
At $\infty$, $\|f_{t,\infty}\|_1=\sqrt{\pi/(tc_\infty)}$.  At $p$,
$\|f_{t,p}\|_1=F_{tc_p}(0)=1+O(tc_p)$ by Lemma 5.2; since $\sum c_p<\infty$,
$\prod_p\|f_{t,p}\|_1$ converges to a positive finite number.  Hence
$f_t\in L^1(\mathbb A)$.

(ii) $\widehat f_t\in L^1(\mathbb A)$ and (5.5).  The local functions
$F_{t c_p}$ satisfy $\int_{\mathbb Q_p}|F_{t c_p}(\xi)|d\xi\le1+C tc_p$ by
Lemma 5.2, and at $\infty$ the Gaussian is in $L^1$.  Hence
$\prod_v\|F_{t c_v}\|_1<\infty$.  The product-integration theorem (Fubini for
finite products followed by dominated convergence, using the bounds of
Lemma 5.2 and (5.3)) gives $\widehat f_t(\xi)=\prod_vF_{t c_v}(\xi_v)$ and
$\widehat f_t\in L^1(\mathbb A)$.

(iii) Poisson summation.  Since $f_t\in L^1(\mathbb A)$,
$\widehat f_t\in L^1(\mathbb A)$, and both are continuous (the local factors
are continuous and the products converge uniformly on compact sets), the
$L^1$ Poisson summation formula on the compact quotient
$X=\mathbb A/\mathbb Q$ (Weil/Tate) applies:
$\sum_{q\in\mathbb Q}f_t(q)=\sum_{q\in\mathbb Q}\widehat f_t(q)$.
Absolute convergence of the left side was shown in the proof of Theorem 4.3
(inequality (4.4) is exactly (5.3)); for the right side, use
$|\widehat f_t(a/b)|\le\widehat f_{t,\infty}(a/b)\prod_{p|b}|F_{t c_p}(-e_p)|
\prod_{p\nmid b}|F_{t c_p}(0)|$ and the bounds
$|F_{t c_p}(-e)|\le C t c_p p^{-3e+2}$ ($e\ge1$) and
$|F_{t c_p}(0)|\le1+Ctc_p$, which make the sum over $b$ converge (one gets
$O(b^{-1-\alpha})$ for squarefree $b$ if $c_p=p^{-\alpha}$) and the Gaussian
sum over $a$ converge.  $\square$

**Remark 5.4 (Schwartz--Bruhat versus Gaussian).**  The space of adelic
Schwartz--Bruhat functions consists of finite sums of pure tensors
$f_\infty\otimes\bigotimes_pf_p$ with $f_p=\mathbf 1_{\mathbb Z_p}$ for almost
all $p$ and $f_p$ locally constant compactly supported at the remaining finite
places; Poisson summation holds there by definition and is essentially Tate's
theorem.  The Gaussian $f_t$ is not in that space (its local factors at almost
all $p$ are non-constant and not compactly supported), but under (5.3) it still
lies in $L^1(\mathbb A)$ with $L^1$ Fourier transform, so Poisson summation
extends to it.  The local factor formula (5.1) shows explicitly how the
$p$-adic Gaussian contributes: at $v_p(\xi)\ge0$ the factor is
$1-O(tc_p)$ and the product over $p$ converges; the condition
$c_pp^2\to\infty$ ensures $s p^2=t c_pp^2\to\infty$ so no shell with
$s p^{2j}\asymp1$ appears.

**Corollary 5.5 (theta identity as a special case).**  Taking $c_p=0$ for all
$p$ is not allowed (the product over $p$ then has factors $\mathbf 1$?); the
archimedean theta identity is recovered by the Schwartz--Bruhat choice
$f=f_\infty\otimes\bigotimes_p\mathbf 1_{\mathbb Z_p}$.  For
$f_\infty(x)=e^{-\pi t x^2}$ and $f_p=\mathbf 1_{p^{k_p}\mathbb Z_p}$ (finite
support, $M=\prod p^{k_p}$) Poisson summation gives the classical identity
$$\sum_{n\in\mathbb Z}e^{-\pi tM^2n^2}
=\frac{1}{M\sqrt t}\sum_{n\in\mathbb Z}e^{-\pi n^2/(tM^2)}, \tag{5.6}$$
which is verified numerically in Section 7 to $10^{-40}$.

---

## 6. Relation to $\zeta$, Euler products and the prime zeta $P(s)$

### 6.1 Tate's adelic zeta integral

Let $f=\mathbf 1_{\widehat{\mathbb Z}}\otimes e^{-\pi x_\infty^2}$ (i.e.
$f_\infty(x)=e^{-\pi x^2}$, $f_p=\mathbf 1_{\mathbb Z_p}$).  For $\Re s>0$
define the Tate zeta integral
$$Z(f,s):=\int_{\mathbb A^\times}f(x)|x|_{\mathbb A}^s\,d^\times x .$$
By the product formula and Fubini,
$$Z(f,s)=\prod_vZ_v(s),\qquad
Z_\infty(s)=\int_{\mathbb R^\times}e^{-\pi x^2}|x|^s\frac{dx}{|x|}
=\pi^{-s/2}\Gamma(s/2),$$
$$Z_p(s)=\int_{\mathbb Q_p^\times}\mathbf 1_{\mathbb Z_p}(x)|x|_p^s\,d^\times x
=\frac{1}{1-p^{-s}},$$
with multiplicative Haar measure normalized by $\operatorname{vol}(\mathbb Z_p^\times)=1$.
Thus
$$\pi^{-s/2}\Gamma(s/2)\zeta(s)=\prod_vZ_v(s), \tag{6.1}$$
and the Euler product is $\zeta(s)=\prod_p(1-p^{-s})^{-1}$.  Taking logarithms
and expanding gives
$$\log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k},\qquad
P(s)=\sum_pp^{-s}\quad(\Re s>1). \tag{6.2}$$
The functional equation of $\zeta$ is the adelic Poisson summation identity for
$f$ (Tate's thesis).  We state (6.1)--(6.2) as standard and use them only to
fix the interpretation.

### 6.2 $P(s)$ is a place sum, not a mode sum

The archimedean KK spectral zeta of the circle is a sum over **modes**
$k\in\mathbb Z$: $2L^{2s}\zeta(2s)$.  The prime zeta is a sum over **places**
$p$.  In the adelic KK language:
* Take the non-idele radii $\rho_p=1/p$, $\rho_\infty$ arbitrary.  For the
  unit mode $q=1$ the local masses are $m_p(1)=|1|_p/\rho_p=p$, so
  $$\sum_pm_p(1)^{-s}=\sum_pp^{-s}=P(s).$$
  The system $(\rho_p)= (1/p)$ is **not** an idele radius: $\rho_p\ne1$ for all
  $p$ (an idele has $\rho_p=1$ for almost all $p$).  Thus $P(s)$ arises from
  infinitely many active places, precisely what the restricted product forbids.
* For any genuine idele radius, $m_p(q)=1$ for almost all $p$, so for every
  $q\in\mathbb Q^\times$, $s\in\mathbb C$ the place sum
  $\sum_pm_p(q)^{-s}$ diverges (infinitely many terms equal $1$), while the
  product $\prod_vm_v(q)=1$ is trivial (Theorem 2.1).
* The finite-$\ell$ $p$-adic divergence of $P(s)$ noted in
  `results/padic_prime_zeta_note.md` (terms $p^{-s}$ are $\ell$-adic units for
  $p\ne\ell$) is the arithmetic shadow of the same structural fact: places
  cannot be summed without a regularisation/measure.  The Haar/Mellin average
  $H_\ell(s)$ of that note is a local average over $\mathbb Z_\ell^\times$; it
  is the local factor of a multiplicative average, not an adelic mode zeta.
  Our construction is consistent with, and independent of, that note.

### 6.3 What fails to have a p-adic counterpart

* The archimedean identity $\sum_{k\in\mathbb Z}(k/L)^{-2s}=2L^{2s}\zeta(2s)$
  has no convergent adelic analogue: the mode lattice $\mathbb Q$ is dense and
  the counting function grows super-polynomially (Theorem 4.1), so the naive
  mode zeta diverges in every half-plane.
* The product formula makes the multiplicative local mass invariant identically
  $1$; only the choice of a non-product-formula weight $c_p\to0$ gives a
  non-trivial discrete spectrum.
* No canonical renormalised $p$-adic prime zeta is constructed here; the
  divergence mechanisms (no decay of places, non-summable Möbius series) are
  proved in the companion note.  Our addendum is that the only canonical
  finite adelic quantities are (i) the Tate zeta integrals, which factorise into
  Euler products, and (ii) the Poisson trace formula for Gaussian test
  functions under (5.3).

---

## 7. Certified numerics and reproducibility

All computations are in `.ultramath/smxveokvc/m8/`; the master script
`run_all_checks.py` writes `checks_output.txt`.  Run:
```bash
python3 run_all_checks.py | tee checks_output.txt
```
(about 50 s on the project VM; `mpmath` at 40 decimal digits).  The individual
modules are `adelic_kk_core.py`, `heat_trace.py`, `counting_checks.py`,
`local_transform_checks.py`, `poisson_trace_check.py`.

### 7.1 Constants and theta Poisson

* $P(3/2)=0.849562683621566446350893065917611\ldots$ (computed by
  $P(s)=\sum_{k\ge1}\mu(k)k^{-1}\log\zeta(ks)$).
* $P(2)=0.452247420041065498506543364832248\ldots$; direct sum over primes
  $\le200000$ gives $0.4522470399\ldots$ (tail consistent).
* Classical theta identity (5.6) checked for $M=1,2,3,5$, $t=1,1/2,2$; all
  differences have absolute value $\le2.3\cdot10^{-41}$ except negligible
  truncation tails at $N=40$.

### 7.2 Local $p$-adic Fourier transform

Formula (5.1) is checked by (i) small-$s$ asymptotic at $|ξ|_p=1$:
$F_s(\xi)/s\to p^2-(1-p^{-1})/(1-p^{-3})$ (table for $p=2,3,5,7,101,1009$
at $s=10^{-12}$ agrees to the expected $O(sp^2)$ error); (ii) the identity
$\lim_{v\to\infty}F_s(\xi)=F_s(0)=I_p$ for $p=2,3,5,7$, $s=1/2,1,2$, verified
to $10^{-40}$ (with $v=60$ after fixing the stable truncation).

### 7.3 Product-formula masses and the idele obstruction

For $\rho_\infty=6$, $\rho_2=1/2$, $\rho_3=1/3$, other $\rho_p=1$
(content $6\cdot\frac12\cdot\frac13=1$), Table in `checks_output.txt` lists
$m_\infty,m_2,m_3,m_{\rm rest}$ and $\prod_vm_v(q)=1$ for
$q=1,2,3,6,5/2,1/6$ (e.g. $q=5/2$: $m_\infty=5/12$, $m_2=4$, $m_3=3$,
$m_{\rm rest}=1/5$, product $1$).

For $c_p=p^{-2}$ and $c_\infty=1$, direct evaluation of (3.1) gives
$\lambda_c(1/p)=P(2)+1=1.4522474200410654985\ldots$ for $p=2,3,5,7,101,1009$
(all identical), witnessing failure of compact resolvent.  For admissible
$c_p=p^{-3/2}$ one has $c_pp^2=\sqrt p\to\infty$ (values $1.414,1.732,2.236,
2.646,10.05$ for $p=2,3,5,7,101$).

### 7.4 Certified heat trace

For $c_\infty=1$, $c_p=p^{-3/2}$ the rigorous truncation bound is
$$\text{tail}\le e^{-(t/2)T_{\rm cut}}\Bigl(\sqrt{\frac{\pi}{t/2}}\,H(t/2)+G(t/2)\Bigr),$$
where $G,H$ are the Euler products of Theorem 4.3 (evaluated with a tail bound
over primes $>2000$; the tail factors are $1+O(e^{-200})$).  The results are:

| $t$ | $T_{\rm cut}$ | $\#b$ | \#summed terms | $\Theta_c(t)$ | rigorous tail |
|---|---|---|---|---|---|
| 10 | 10 | 222 | 234020 | $1.00000001942875350656340435974$ | $<3.5\cdot10^{-22}$ |
| 10 | 11 | 338 | 630526 | $1.00000001942875350656340435974$ | $<2.4\cdot10^{-24}$ |
| 10 | 12 | 506 | 1667832 | $1.00000001942875350656340435974$ | $<1.6\cdot10^{-26}$ |
| 5 | 12 | 506 | 1667832 | $1.00024858386470972610743457909$ | $<2.4\cdot10^{-13}$ |

The three $t=10$ computations agree to all printed 29 digits, and the tail
bounds decrease as $T_{\rm cut}$ increases.

### 7.5 Counting function, partial zeta sums and super-polynomial growth

For $c_\infty=1$, $c_p=p^{-3/2}$:

| $T$ | $N_c(T)$ | $\sum_{\lambda\le T}\lambda^{-1}$ | $\sum_{\lambda\le T}\lambda^{-1/2}$ |
|---|---|---|---|
| 2 | 2 | 1.08133669527 | 1.47060307036 |
| 3 | 10 | 4.2775578608 | 6.52040842697 |
| 4 | 42 | 13.1948575722 | 23.3961409497 |
| 5 | 154 | 37.6939409056 | 75.7535388167 |
| 6 | 472 | 94.7975464049 | 210.464411493 |
| 7 | 1450 | 243.489880553 | 591.720190285 |
| 8 | 4188 | 605.110963728 | 1586.5926434 |

For the integer-weight variant $c_p=\lceil\sqrt p\rceil/(p^2-1)$ (squarefree $b$
counts via DP $\prod_p(1+x^{\lceil\sqrt p\rceil})$):

| $T$ | 10 | 20 | 40 | 80 | 120 | 160 | 200 |
|---|---|---|---|---|---|---|---|
| $\#\{b:W_+(b)\le T\}$ | $1.32\cdot10^2$ | $4.795\cdot10^3$ | $1.388\cdot10^6$ | $9.98\cdot10^9$ | $1.556\cdot10^{13}$ | $1.036\cdot10^{16}$ | $3.905\cdot10^{18}$ |
| $\log N/\log T$ | 2.12 | 2.83 | 3.83 | 5.25 | 6.34 | 7.27 | 8.08 |

### 7.6 Poisson trace formula resummation

For $c_\infty=1$, $c_p=p^{-3/2}$, $t=10$, the left side is the certified
$\Theta_c(10)=1.00000001942875350656340435974$.  For the right side of (5.4)
we sum $b\le B$ exactly (all reduced $a/b$ with $|a/b|\le5$; Gaussian tail
$<10^{-10}$) and resum $b>B$ by the asymptotic Euler product (Gaussian replaced
by its integral, local densities $D_p$; error $O(1/B)$).  We obtain:

| $B$ | RHS resummed | difference from LHS |
|---|---|---|
| 25 | $1.000000136631908986627236714$ | $1.17\cdot10^{-7}$ |
| 40 | $1.000000093795786629979454210$ | $7.44\cdot10^{-8}$ |
| 60 | $1.000000064829594901775138267$ | $4.54\cdot10^{-8}$ |

Also $C_0(10)=\prod_pF_{10c_p}(0)=0.00953810097854464562814639723989$,
$\prod_pL_p=0.999999999999845732282907617668$ and
$\prod_pD_p=1.00000220463743469847382580727$.  The decreasing difference is
consistent with the $O(1/B)$ boundary error of the asymptotic $b$-tail; the
agreement to $4.5\cdot10^{-8}$ is an independent confirmation of (5.4).
(Only the left side and the local transform identities carry rigorous tail
bounds; the $O(1/B)$ remainder of the resummed right side is empirical, not
proved.)

---

## 8. What is a p-adic/adelic analogue, what is new, what fails

* **Analogue.**  The compact group $X=\mathbb A/\mathbb Q$ is the adelic
  counterpart of the KK circle; the dual lattice $\mathbb Q$ is the
  counterpart of $\mathbb Z$; local absolute values $|q|_v$ and radii $\rho_v$
  give local KK momenta/masses; the Poisson summation formula (5.4) is the
  analogue of the Jacobi theta functional equation; Tate's factorization (6.1)
  is the analogue of the KK heat-trace factorization.
* **Genuinely new (to our knowledge, within this dossier).**  (i) The explicit
  spectrum formula (3.1) and the compact-resolvent criterion (3.4) for
  weighted adelic Laplacians; (ii) the product-formula obstruction
  (Corollary 3.5) showing that idele radii never give a finite adelic
  Laplacian; (iii) the super-polynomial counting lower bound (4.1) and the
  resulting everywhere-divergent spectral zeta (4.2); (iv) the explicit
  $p$-adic Gaussian Fourier transform (5.1) with the $j=v_p(\xi)+1$ Ramanujan
  term and its role in the Poisson trace formula (5.3); (v) the certified
  numerics of Section 7.
* **Fails to have a counterpart.**  The archimedean spectral zeta
  $2L^{2s}\zeta(2s)$ and its pole at $s=1/2$ have no adelic analogue: the
  adelic mode zeta diverges for every $s>0$.  The naive "sum of local
  Laplacians with unit coefficient" is identically infinite on every character.
  The prime zeta $P(s)$ has no convergent place-sum interpretation for an idele
  radius; it requires non-idele radii and has no canonical p-adic
  renormalisation (companion note).

## 9. Open problems

1. Construct a canonical regularisation of the divergent adelic spectral zeta
   (e.g. subtract the super-polynomial counting function or use a cut-off in
   the height $b$) and prove its analytic properties/functional equation.
2. Extend the Poisson trace formula to non-Gaussian local test functions and to
   Hecke-character twists; prove the corresponding explicit formula and
   determine whether any twist yields a converging adelic zeta.
3. Replace the adelic circle $\mathbb A/\mathbb Q$ by the idele-class quotient
   $\mathbb A^\times/\mathbb Q^\times$ or $\mathbb A^\times/\mathbb Q^\times$
   with a lattice; study the product formula for Hecke characters and the
   resulting KK tower obstructions.
4. Relate the local factor $F_s$ to Kubota--Leopoldt $p$-adic $L$-functions and
   to the Haar/Mellin average $H_\ell(s)$ of the companion note; decide
   whether the Newton-slope theorem for $H_\ell$ (open there) has an adelic
   interpretation.
5. Quantify the $O(1/B)$ remainder in the Poisson resummation (Section 7.6) and
   prove a power-saving error bound using the explicit arithmetic of the local
   densities $D_p$.

---

## Appendix A. Details of the local estimates (Lemma 5.2)

For $v=v_p(\xi)\ge0$, (5.1) gives
$$F_s(\xi)=(1-p^{-1})\sum_{j\le v}e^{-s p^{2j}}p^j-p^ve^{-s p^{2v+2}}.$$
The sum over $j\le0$ is at most $(1-p^{-1})\sum_{j\le0}p^j=1$; the terms
$1\le j\le v$ are $\le\sum_{j\ge1}p^je^{-s p^{2j}}$, and the last term is
$\le C p e^{-s p^2}$ (for $v\ge0$).  This proves the first bound in (5.2).
For $v=-e\le-1$,
$$F_s(\xi)=(1-p^{-1})p^{-e}\sum_{k\ge0}e^{-s p^{-2e-2k}}p^{-k}
-p^{-e}e^{-s p^{-2e+2}}.$$
Using $|1-e^{-u}|\le u$ and $\sum_{k\ge0}p^{-k}=1/(1-p^{-1})$,
$$|F_s(\xi)|\le C s p^{-3e+2}\qquad(0<s\le1).$$
Multiplying by the shell measure $p^e(1-p^{-1})$ and summing over $e\ge1$
gives $\le C' s$, proving the second bound in (5.2).  The bounds for
$F_s(0)$ follow from
$F_s(0)=(1-p^{-1})\sum_{j\in\mathbb Z}e^{-s p^{2j}}p^j$: under $s p^2\ge1$
the $j\le0$ part is $\le1$ and is $\ge1-Cs$ (since
$e^{-s p^{2j}}\ge1-s p^{2j}$ for $j\le0$), while the $j\ge1$ part is
$\le C p e^{-s p^2}$ (the $j=1$ term dominates and $s p^{2j}\ge s p^2\ge1$).

## Appendix B. Product-integration lemma used in Theorem 5.3

Let $f_v\in L^1(\mathbb Q_v)$ with $f_v\ge0$ (or $\prod_v\int|f_v|<\infty$)
and $\widehat f_v\in L^1(\mathbb Q_v)$ with
$\prod_v\int|\widehat f_v|<\infty$.  Then
$f=\bigotimes_vf_v\in L^1(\mathbb A)$,
$\widehat f=\bigotimes_v\widehat f_v\in L^1(\mathbb A)$, and for
$f\in L^1(\mathbb A)$ with $\widehat f\in L^1(\mathbb A)$ Poisson summation
holds on $\mathbb A/\mathbb Q$.  The proof is the usual truncation argument:
for finite sets $S$ of places, Fubini gives the product formula for the finite
tensor; the bounds $\prod_v\|f_v\|_1<\infty$ and
$\prod_v\|\widehat f_v\|_1<\infty$ give convergence in $L^1(\mathbb A)$ and
$\widehat{L^1}(\mathbb A)$ as $S$ increases, and Poisson summation for the
truncations passes to the limit.  For the Gaussian $f_t$ the required bounds
are exactly those of Lemma 5.2 and (5.3).

---

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*
  (thesis, Princeton, 1950); Cassels--Fröhlich, *Algebraic Number Theory*.
* A. Weil, *Basic Number Theory*, Ch. IV/VII (adeles, Poisson summation).
* V. S. Vladimirov, I. V. Volovich, E. I. Zelenov, *p-adic Analysis and
  Mathematical Physics* (p-adic Fourier transform, Gaussian integrals).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*.
* A. Weil, *Sur les formules explicites de la théorie des nombres* (explicit
  formula); A. Connes, *Trace formula in noncommutative geometry and the zeros
  of the Riemann zeta function*.
* Companion note: `results/padic_prime_zeta_note.md` and
  `results/padic_prime_checks.py` (in the repository).
* Prime-tower review: `results/kk_findings/primetower_deep_dive/report.md`
  (§4--5), `results/prime_tower_deep_dive.md`.
