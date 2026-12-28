# $p$-adic interpolation and sharp no-go theorems for number-field Hecke and Kaluza--Klein spectral zeta values

**Member m6, swarm `smxvgr9e1`, direction `d5`.**

This report is the complete record of direction (g): $p$-adic interpolation of
global/number-field spectral zeta values, with exact positive interpolation
theorems and sharp obstructions.  All three main types of objects in the
problem are treated:

1. local compact $p$-adic circles over finite places $v$ of a number field $K$;
2. Dedekind/Hecke zeta values and their $p$-stripped Kubota--Leopoldt
   interpolants for $K=\mathbb Q$ and real quadratic $K$;
3. the multiplicative adelic Kaluza--Klein spectral zeta
   $Z_R(s)=R^{2s}\bigl(\zeta(2s-1)/\zeta(2s)^2-1\bigr)$ of the accepted
   report `.ultramath/smxvenfuf/m3/report.md`.

Every numerical or symbolic claim is reproducible from the scripts in this
directory; see the file list at the end of the report.  Standard inputs are
named explicitly in §1.3.  No RH, GRH or PNT input is used.

---

## 0. Summary of results

### 0.1 Proved theorems and obstructions

* **Theorem 2.2 (number-field local circle defect).**  Let $p$ be a prime,
  $S$ a nonempty finite set of places of $K$ above $p$, $q_v=Nv=p^{f_v}$, and
  $\alpha\in\mathbb Z_{>0}$.  For the product of local compact-circle spectral
  zetas
  $$
  Z_S(s)=\prod_{v\in S}\zeta_{\alpha,v}(s),\qquad
  \zeta_{\alpha,v}(s)=\frac{q_v-1}{q_v^{\alpha s}-q_v},
  $$
  and $L_S=\prod_{v\in S}\bigl(-(q_v-1)/q_v\bigr)$:
  for every integer $m$ with $\alpha m>1$ and every integer sequence
  $m_j\to m$ in $\mathbb Z_p$ (e.g. $m_j=m+p^j$),
  $$
  Z_S(m_j)\longrightarrow L_S\qquad\text{in }\mathbb Q_p,
  $$
  while
  $$
  Z_S(m)-L_S=L_S\Bigl(\prod_{v\in S}\frac1{1-q_v^{\alpha m-1}}-1\Bigr).
  $$
  One has the exact bound
  $$
  v_p(Z_S(m)-L_S)\ge -F_S+(\alpha m-1)f_S,\qquad
  F_S=\sum_{v\in S}f_v,\quad f_S=\min_{v\in S}f_v,
  $$
  with equality when $p\nmid g_S:=\#\{v\in S:f_v=f_S\}$.  More precisely,
  with $N=(\alpha m-1)f_S$,
  $$
  Z_S(m)-L_S=L_S\,g_S\,p^N+O(p^{N+1-F_S}),
  $$
  that is, $v_p\bigl(Z_S(m)-L_S-L_Sg_Sp^N\bigr)\ge N+1-F_S$
  (equivalently a congruence modulo $p^{N+1-F_S}$ when $N+1-F_S\ge0$;
  the loss of $F_S$ in the modulus comes from $v_p(L_S)=-F_S$).  The only exception to
  $Z_S(m)\ne L_S$ is
  $$
  p=2,\quad q_v=2\ \ (v\in S),\quad \alpha m=2,\quad |S|\ \text{even},
  $$
  in which case $Z_S(m)=L_S$ exactly.  For negative integers $s=-m$, $m\ge0$,
  $$
  Z_S(-m)=\prod_{v\in S}\frac{(q_v-1)q_v^{\alpha m}}{1-q_v^{\alpha m+1}},
  \qquad v_p(Z_S(-m))=\alpha m F_S,
  $$
  and $Z_S(-m-p^j)\to0$ in $\mathbb Q_p$ while $Z_S(-m)\ne0$.

* **Corollary 2.3 (splitting type).**  For quadratic $K$ the defect valuation
  depends on the splitting type of $p$, not merely on $[K:\mathbb Q]$:
  in the generic case ($\alpha m>1$, away from the single exceptional case
  above)
  $$
  \begin{array}{c|c|c}
  \text{case} & S & v_p(Z_S(m)-L_S)\\ \hline
  K=\mathbb Q\text{ or }p\text{ ramified} & \{p\} & \alpha m-2\\
  p\text{ split},\ p\text{ odd} & \{p,p\} & \alpha m-3\\
  p\text{ split},\ p=2 & \{2,2\} & \alpha m-2\quad(\alpha m>2;\ Z=L\text{ if }\alpha m=2)\\
  p\text{ inert} & \{p^2\} & 2\alpha m-4 .
  \end{array}
  $$
  For negative integers the valuation is $\alpha m$ in the first row
  ($F_S=1$) and $2\alpha m$ in the other three rows ($F_S=2$).

* **Theorem 2.4 (no continuous weight over number fields).**  Let $U\subset
  \mathbb Z_p$ be nonempty and open, and $w:U\to\mathbb Q_p$ continuous.
  If there is a continuous $F:U\to\mathbb Q_p$ with
  $F(m)=w(m)Z_S(m)$ for all integers $m\in U$ with $\alpha m>1$, then
  $w\equiv0$ on $U$.  Likewise, if $F(-m)=w(-m)Z_S(-m)$ for all $m\ge0$
  with $-m\in U$, then $w\equiv0$ on $U$.  Thus no nonzero continuous
  $p$-adic weight cures the integer values of a number-field compact-circle
  spectral zeta.

* **Lemma 3.1 (geometric sequence interpolation criterion).**  For
  $u\in\mathbb Q_p^\times$ and $c\in\mathbb Q_p^\times$, consider
  $f(n)=c\,u^n$ on $n\in\mathbb Z_{\ge0}$.
  (a) If $p$ is odd, $f$ extends continuously to $\mathbb Z_p$ if and only
  if $v_p(u)=0$ and $u\equiv1\pmod p$; the unique extension is
  $c\exp(n\log u)$.
  (b) If $p=2$, $f$ extends continuously to $\mathbb Z_2$ if and only if
  $v_2(u)=0$; it is then analytic on each parity class.
  (c) In all other cases, no nonzero continuous weight $w$ on any nonempty
  open $U\subset\mathbb Z_p$ makes $w(n)f(n)$ continuous at the integer
  points in $U$.

* **Theorem 4.1 (positive interpolation of $p$-stripped Dedekind zetas).**
  Let $p$ be odd, $K=\mathbb Q$ or a real quadratic field
  $K=\mathbb Q(\sqrt D)$ with fundamental discriminant $D>0$ and even
  quadratic character $\chi_D$.  Let
  $$
  \zeta_K^{(p)}(s)=\zeta_K(s)\prod_{v\mid p}(1-Nv^{-s})
  $$
  be the $p$-stripped Dedekind zeta.  Using the standard Kubota--Leopoldt
  $p$-adic zeta $\zeta_p$ and Mazur $p$-adic $L$-function
  $L_p(s,\chi_D)$, the function
  $$
  \zeta_{K,p}(s):=
  \begin{cases}
  \zeta_p(s), & K=\mathbb Q,\\
  \zeta_p(s)L_p(s,\chi_D), & K=\mathbb Q(\sqrt D),
  \end{cases}
  $$
  is continuous on $\mathbb Z_p\setminus\{1\}$ (meromorphic with a simple
  pole at $1$) and satisfies, for all integers $n\ge1$ with
  $n\equiv0\pmod{p-1}$,
  $$
  \zeta_{K,p}(1-n)
  =\Bigl(\prod_{v\mid p}(1-Nv^{n-1})\Bigr)\zeta_K(1-n)
  =\zeta_K^{(p)}(1-n).
  $$
  The set $\{1-n:n\equiv0\pmod{p-1}\}$ is dense in $\mathbb Z_p$.  At
  integers outside this critical class the continuous value is forced by
  continuity and need not equal the complex value; in particular at $s=0$
  and $s=-2$ the complex values vanish for real quadratic $K$ (and at $s=0$
  for $\mathbb Q$ the value is $-1/2$), whereas the computed $p$-adic
  values are nonzero.

* **Theorem 4.5 (Euler-factor no-weight law for Dedekind zeta).**  Under
  the hypotheses of Theorem 4.1, let $U\subset\mathbb Z_p$ be nonempty open.
  If $w:U\to\mathbb Q_p$ is continuous and there is continuous $F:U\to
  \mathbb Q_p$ such that
  $$
  F(s)=w(s)\zeta_K(s)
  $$
  for all integers $s\in U\cap\mathbb Z_{\le0}$, then $w\equiv0$ on $U$.
  Thus the Euler factor at $p$ cannot be repaired by any continuous weight:
  one must strip it (as Kubota--Leopoldt does).

* **Theorem 5.1 (KK special values).**  For the multiplicative adelic
  KK spectral zeta
  $$
  Z_R(s)=R^{2s}\Bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr)
  $$
  one has for every integer $n\ge0$
  $$
  Z_R\Bigl(\frac12-n\Bigr)=-R^{1-2n}.
  $$
  (At $n=0$ the left side is defined by the removable singularity at
  $s=1/2$.)  Also $Z_R(0)=-4/3$, and for $n\ge1$ there is a double pole at
  $s=-n$ with leading Laurent coefficient
  $$
  c_n(R)=\frac{R^{-2n}\zeta(-2n-1)}{4\zeta'(-2n)^2}
  =\frac{R^{-2n}\,2^{4n}\pi^{4n}\zeta(-2n-1)}
  {(2n)!^2\,\zeta(2n+1)^2}.
  $$

* **Theorem 5.2 (exact $p$-adic interpolation criterion on the half-integer
  progression).**  Let $R\in\mathbb Q_{>0}$.
  (a) For odd $p$, the values $a_n=Z_R(1/2-n)=-R^{1-2n}$ extend to a
  continuous function on $\mathbb Z_p$ if and only if
  $$
  v_p(R)=0\quad\text{and}\quad R^2\equiv1\pmod p .
  $$
  In that case the unique continuous interpolant is the entire analytic
  function
  $$
  \Phi_R(s)=-R\exp\!\Bigl(\bigl(s-\tfrac12\bigr)\log(R^2)\Bigr),
  $$
  where $\log(R^2)\in p\mathbb Z_p$ is the $p$-adic logarithm.
  (b) If $v_p(R)\ne0$ or $R^2\not\equiv1\pmod p$, then no nonzero
  continuous weight $w$ on any nonempty open $U\subset\mathbb Z_p$ makes
  $w(s)Z_R(s)$ continuous at the half-integer points $s=1/2-n$ lying in
  $U$.
  (c) For $p=2$, the sequence indexed by $n\in\mathbb Z_{\ge0}$,
  $a_n=-R^{1-2n}$, extends continuously to $n\in\mathbb Z_2$ if and only if
  $v_2(R)=0$; the interpolant is
  $n\mapsto -R\exp(-n\log(R^2))$, which is entire analytic on $\mathbb Z_2$.
  If $v_2(R)\ne0$, no nonzero continuous weight cures it.

* **Theorem 5.4 ($p$-Euler-factor obstruction at positive integers).**  For
  $\Re s>1$ the Euler product of $F(s)=\zeta(2s-1)/\zeta(2s)^2$ is
  $$
  F(s)=\prod_p E_p(s),\qquad
  E_p(s)=\frac{(1-p^{-2s})^2}{1-p^{1-2s}}
  =\frac{(p^{2s}-1)^2}{p^{1+2s}(p^{2s-1}-1)}.
  $$
  For every integer $m\ge1$,
  $$
  v_p(E_p(m))=-(1+2m),\qquad E_p(m)\ne0,
  $$
  while for every sequence $m_j\to m$ in $\mathbb Z_p$ with
  $m_j\to+\infty$ ordinarily (e.g. $m_j=m+p^j$),
  $$
  v_p(E_p(m_j))=-(1+2m_j)\longrightarrow-\infty,
  \qquad |E_p(m_j)|_p\longrightarrow+\infty.
  $$
  Hence $E_p$ is unbounded and nowhere continuous at positive integers,
  and no nonzero continuous weight cures it there.  At negative integers
  $s=-m$, $m\ge1$,
  $$
  E_p(-m)=\frac{(1-p^{2m})^2}{1-p^{1+2m}},
  \qquad v_p(E_p(-m))=0,\qquad E_p(-m)\ne1,
  $$
  $$
  v_p(E_p(-m)-1)=
  \begin{cases}
  2m,&p\ \text{odd},\\
  4m,&p=2,
  \end{cases}
  $$
  and along $s_j=-m-p^j\to-m$ one has $E_p(s_j)\to1$ while
  $E_p(-m)\ne1$.

### 0.2 What is not claimed

* We do not claim a $p$-adic interpolation of the *numerical real values*
  $Z_R(m)$ at positive integers $m$; those are archimedean numbers involving
  the odd zeta values $\zeta(2m-1)$ and have no canonical image in
  $\mathbb Q_p$.  Theorem 5.4 shows that the $p$-Euler factor itself is
  discontinuous at positive integers, so any $p$-adic regularization must
  remove it.
* We do not prove existence of a global $p$-adic interpolation of the
  $p$-stripped KK Euler product $\prod_{q\ne p}E_q(s)$; the localization
  statement that would follow from such a theory is explicitly conditional
  (Corollary 5.5).
* For the Dedekind zeta we prove positive interpolation only for $K=\mathbb Q$
  and real quadratic abelian $K$ and odd $p$; the general totally real
  abelian case reduces to products of Dirichlet $L$-functions and Mazur
  $p$-adic $L$-functions but is not needed for the explicit examples.
* No priority claim in the literature is made; the proofs below are
  self-contained modulo the explicitly named standard inputs.

---

## 1. Conventions and $p$-adic preliminaries

### 1.1 Valuations and Teichmüller decomposition

Fix a prime $p$.  Write $v=v_p$ for the additive valuation with $v(p)=1$
and $|x|_p=p^{-v(x)}$.  For $x\in\mathbb Z_p^\times$ and $p$ odd there is
a unique decomposition
$$
x=\omega(x)\langle x\rangle,\qquad
\omega(x)^{p-1}=1,\quad \langle x\rangle\in1+p\mathbb Z_p,
$$
and $\log\langle x\rangle\in p\mathbb Z_p$; the exponential series
$\exp(z)=\sum_{n\ge0}z^n/n!$ converges for $v(z)>1/(p-1)$ (for $p$ odd,
in particular on $p\mathbb Z_p$).  For $p=2$ one writes
$x=\omega(x)\langle x\rangle$ with $\omega(x)\in\{\pm1\}$ determined by
$x\bmod4$ and $\langle x\rangle\in1+4\mathbb Z_2$; $\log$ is defined on
$1+4\mathbb Z_2$ and $\exp$ converges on $4\mathbb Z_2$.

For a rational number $x=a/b\in\mathbb Q^\times$ and a prime $p$, $v_p(x)$
is the exponent of $p$ in $x$ (so $v_p(x)\in\mathbb Z$), and
$|x|_p=p^{-v_p(x)}$.  A rational number $x$ is a $p$-adic unit if
$v_p(x)=0$.

### 1.2 Dense progressions and the meaning of interpolation

We use the following elementary density facts.

* If $d$ is coprime to $p$, then every arithmetic progression
  $r+d\mathbb Z$ is dense in $\mathbb Z_p$; in particular the integers
  $\mathbb Z$ and the positive integers $\mathbb Z_{\ge0}$ and negative
  integers $-\mathbb Z_{\ge0}$ are dense in $\mathbb Z_p$.
* For odd $p$, $p-1$ is a unit in $\mathbb Z_p$, so each residue class
  modulo $p-1$ is dense in $\mathbb Z_p$.  In particular the critical class
  $$
  \mathcal C_p:=\{1-n:\ n\ge1,\ n\equiv0\pmod{p-1}\}
  $$
  is dense in $\mathbb Z_p$.
* For $p=2$, the classes $2\mathbb Z_2$ and $1+2\mathbb Z_2$ are clopen
  (not dense in one another); this is why the $p=2$ statements in
  Theorem 5.2 are formulated on parity classes.

**Definition 1.1 (interpolation and weights).**  Let $D\subset\mathbb Z_p$
be dense in an open set $U\subset\mathbb Z_p$, and let $f:D\to\mathbb Q_p$.
We say that $f$ *extends continuously on $U$* if there is a continuous
$F:U\to\mathbb Q_p$ with $F|_D=f$.  A *continuous weight* is a continuous
function $w:U\to\mathbb Q_p$; we say $w$ *cures* $f$ if $wf$ extends
continuously on $U$.  By density, an extension is unique when it exists.

In our applications $D$ will be the integers in a critical class (or the
half-integer progression $s=1/2-n$ for odd $p$).

### 1.3 Standard inputs

The following standard facts are used and not reproved.

1. **Pontryagin duality and Fourier analysis on local fields.**  For a
   finite place $v$ of a number field, the additive group of the ring of
   integers $\mathcal O_v\subset K_v$ is compact and its dual is
   $K_v/\mathcal O_v$ after choosing an additive character $\psi_v$ of
   conductor $\mathcal O_v$.  The compact-group Vladimirov operator with
   Fourier multiplier $|\xi|_v^\alpha$ is self-adjoint, nonnegative, with
   compact resolvent; its spectrum is computed in §2.1.
2. **Kubota--Leopoldt $p$-adic zeta.**  For a prime $p$ there is a
   continuous (meromorphic) function $\zeta_p$ on $\mathbb Z_p$, regular
   except for a simple pole at $s=1$, such that for integers
   $k\equiv1\pmod{p-1}$ (for $p=2$: odd $k$) with $k\le0$,
   $$
   \zeta_p(k)=(1-p^{-k})\zeta(k).
   $$
   See e.g. Washington, *Introduction to Cyclotomic Fields*, Ch. 5.  We
   use it only as a black box for interpolation and for comparison with
   PARI/GP in §6.
3. **Mazur $p$-adic $L$-functions for even Dirichlet characters.**  For a
   primitive even Dirichlet character $\chi$ and odd $p$ there is a
   continuous function $L_p(s,\chi)$ on $\mathbb Z_p$ such that for
   integers $n\ge1$ with $n\equiv0\pmod{p-1}$,
   $$
   L_p(1-n,\chi)=(1-\chi(p)p^{n-1})L(1-n,\chi),
   $$
   with $L(1-n,\chi)=-B_{n,\chi}/n$ and generalized Bernoulli numbers
   $B_{n,\chi}$.  At negative odd integers (for even $\chi$) these values
   are nonzero; the trivial zeros of $L(s,\chi)$ occur at negative even
   integers and are *not* in the interpolation class
   $n\equiv0\pmod{p-1}$ (which is even).
4. **The multiplicative adelic KK spectral zeta formula.**  We take from
   the accepted report `.ultramath/smxvenfuf/m3/report.md` the identity
   $$
   Z_R(s)=R^{2s}\Bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr),
   $$
   its meromorphic continuation, the pole classification, and the basic
   special values; we reprove the half-integer values and new $p$-adic
   statements here.
5. **Elementary properties of $\zeta$.**  $\zeta(0)=-1/2$,
   $\zeta(-2n)=0$ ($n\ge1$), $\zeta(-2n-1)=-B_{2n+2}/(2n+2)\ne0$, the
   functional equation, and the fact that $\zeta(1-2n)\ne0$.

No unproved conjecture (RH, GRH, PNT, Artin holomorphy, etc.) is used.

---

## 2. Local compact $p$-adic circles over number fields

### 2.1 Spectrum and spectral zeta

Let $K$ be a number field, $v$ a finite place above $p$, $K_v$ the
completion, $\mathcal O_v$ the ring of integers, $\pi_v$ a uniformizer,
$q_v=Nv=p^{f_v}$ the residue field cardinality and $|\pi_v|_v=q_v^{-1}$
the normalized absolute value, $|K_v^\times|_v=q_v^{\mathbb Z}$.

Choose an additive character $\psi_v:K_v\to\mathbb C^\times$ which is
trivial on $\mathcal O_v$ and nontrivial on $\pi_v^{-1}\mathcal O_v$
(conductor $\mathcal O_v$).  Then the characters of the compact additive
group $\mathcal O_v$ are
$$
\chi_\xi(x)=\psi_v(\xi x),\qquad \xi\in K_v/\mathcal O_v .
$$
For a class $\xi\in K_v/\mathcal O_v$ the number $|\xi|_v$ is well-defined
(it is $0$ for $\xi=0$ and $|\xi|_v>1$ otherwise; adding an element of
$\mathcal O_v$ does not change it).  Define the compact Vladimirov
fractional Laplacian $D_{\alpha,v}$ ($\alpha>0$) on
$L^2(\mathcal O_v)$ by Fourier multiplier
$$
\widehat{D_{\alpha,v}f}(\xi)=|\xi|_v^\alpha\widehat f(\xi).
$$

**Proposition 2.1 (exact spectrum and spectral zeta at $v$).**  The
eigenvalues of $D_{\alpha,v}$ are $0$ (multiplicity $1$, the constant
mode) and
$$
q_v^{\alpha n}\quad\text{with multiplicity}\quad q_v^n-q_v^{n-1}
=(q_v-1)q_v^{n-1}\qquad(n\ge1).
$$
For $\Re s>1/\alpha$,
$$
\zeta_{\alpha,v}(s):=\sum_{\lambda\in\sigma(D_{\alpha,v})\setminus\{0\}}
\lambda^{-s}
=\sum_{n\ge1}(q_v-1)q_v^{n-1}q_v^{-\alpha ns}
=\frac{q_v-1}{q_v^{\alpha s}-q_v}.
$$
For a scale $L\in K_v^\times$, the same operator on $L\mathcal O_v$ has
spectral zeta $|L|_v^{\alpha s}\zeta_{\alpha,v}(s)$.

**Proof.**  The dual group of $\mathcal O_v$ is $K_v/\mathcal O_v$.  The
shell $\{\xi:|\xi|_v=q_v^n\}$ is
$\pi_v^{-n}\mathcal O_v/\mathcal O_v\setminus
\pi_v^{-(n-1)}\mathcal O_v/\mathcal O_v$ and has
$q_v^n-q_v^{n-1}$ elements.  Summing the geometric series gives
$$
\sum_{n\ge1}(q_v-1)q_v^{n-1}q_v^{-\alpha ns}
=\frac{q_v-1}{q_v}\sum_{n\ge1}\bigl(q_v^{1-\alpha s}\bigr)^n
=\frac{q_v-1}{q_v^{\alpha s}-q_v}.
$$
The scale statement follows by the substitution $x=Ly$, under which
characters $\xi$ of $L\mathcal O_v$ correspond to $\xi L$ of
$\mathcal O_v$ and $|\xi|_v=|L|_v^{-1}|\xi L|_v$, so eigenvalues are
multiplied by $|L|_v^{-\alpha}$ and $s$-powers by $|L|_v^{\alpha s}$.
$\square$

The function $\zeta_{\alpha,v}$ is meromorphic in $s$ with simple poles at
$q_v^{\alpha s}=q_v$, i.e. $s=1/\alpha+2\pi i k/(\alpha\log q_v)$; this
is the number-field version of the compact-circle zeta of
`.ultramath/smxvenfuf/m2/report.md`, with $p$ replaced by the residue
cardinality $q_v$.  Crucially, the local zeta depends on $v$ only through
$q_v=Nv$, not through the ramification index $e_v$; residue degree $f_v$
enters $p$-adic valuations.

### 2.2 The splitting-type defect theorem

For a nonempty finite set $S$ of places of $K$ above $p$ and
$\alpha\in\mathbb Z_{>0}$ define
$$
Z_S(s):=\prod_{v\in S}\zeta_{\alpha,v}(s),\qquad
L_S:=\prod_{v\in S}\Bigl(-\frac{q_v-1}{q_v}\Bigr),\qquad
F_S:=\sum_{v\in S}f_v.
$$

**Theorem 2.2 (defect theorem).**  Let $m\in\mathbb Z$ satisfy
$\alpha m>1$.  Write
$$
x_v:=q_v^{\alpha m-1}=p^{f_v(\alpha m-1)}\in\mathbb Z,\qquad x_v\ge2.
$$
Then
$$
Z_S(m)=L_S\prod_{v\in S}\frac1{1-x_v},
\qquad
\frac{Z_S(m)}{L_S}-1
=\prod_{v\in S}\frac1{1-x_v}-1 .
\tag{2.1}
$$
The following hold.

*(i) Limit along $m_j\to m$.*  For every integer sequence $m_j\to m$ in
$\mathbb Z_p$ with $m_j\to+\infty$ (e.g. $m_j=m+p^j$),
$$
Z_S(m_j)\longrightarrow L_S\quad\text{in }\mathbb Q_p.
\tag{2.2}
$$
More precisely, if $f_S=\min_{v\in S}f_v$,
$g_S=\#\{v\in S:f_v=f_S\}$ and $N=(\alpha m-1)f_S$, then
$$
Z_S(m)-L_S=L_S\,g_S\,p^N+O(p^{N+1-F_S}),
\qquad\text{i.e.}\qquad
v_p\bigl(Z_S(m)-L_S-L_Sg_Sp^N\bigr)\ge N+1-F_S.
\tag{2.3}
$$
(When $N+1-F_S\ge0$ this is a congruence modulo $p^{N+1-F_S}$; when
$N+1-F_S<0$ it is a trivial lower bound.)  Consequently
$$
v_p(Z_S(m)-L_S)\ge -F_S+(\alpha m-1)f_S,
\tag{2.4}
$$
with equality when $p\nmid g_S$.

*(ii) Exceptional equality.*  One has $Z_S(m)=L_S$ if and only if
$$
p=2,\qquad q_v=2\ \text{for all }v\in S,\qquad
\alpha m=2,\qquad |S|\ \text{even}.
\tag{2.5}
$$
In particular, for all $m$ with $\alpha m>2$ one has $Z_S(m)\ne L_S$.

*(iii) Negative integers.*  For every integer $m\ge0$,
$$
Z_S(-m)=\prod_{v\in S}\frac{(q_v-1)q_v^{\alpha m}}{1-q_v^{\alpha m+1}},
\qquad
v_p(Z_S(-m))=\alpha m F_S.
\tag{2.6}
$$
For every integer sequence $m_j\to m$ in $\mathbb Z_p$ with
$m_j\to+\infty$,
$$
Z_S(-m_j)\longrightarrow0\quad\text{in }\mathbb Q_p,
\qquad Z_S(-m)\ne0 .
\tag{2.7}
$$

**Proof.**  Since
$q_v^{\alpha m}-q_v=q_v(q_v^{\alpha m-1}-1)=-q_v(1-x_v)$,
$$
\zeta_{\alpha,v}(m)
=\frac{q_v-1}{q_v^{\alpha m}-q_v}
=-\frac{q_v-1}{q_v}\cdot\frac1{1-x_v},
$$
which gives (2.1).

(i) For $s=m_j=m+p^j$, $q_v^{\alpha s}=q_v^{\alpha m}q_v^{\alpha p^j}$.
Since $v_p(q_v^{\alpha p^j})=f_v\alpha p^j\to+\infty$, we have
$q_v^{\alpha p^j}\to0$ in $\mathbb Q_p$, hence
$q_v^{\alpha s}\to0$ and
$\zeta_{\alpha,v}(s)\to-(q_v-1)/q_v$; multiplying over $v\in S$ gives
(2.2).  For the finite-$m$ congruence, expand
$$
\prod_{v\in S}(1-x_v)^{-1}=\sum_{(k_v)\in\mathbb Z_{\ge0}^S}\prod_{v\in S}x_v^{k_v}.
$$
The term $(0,\dots,0)$ is $1$.  The minimal $p$-adic valuation among the
nonconstant terms is $(\alpha m-1)f_S$, attained exactly by tuples with
$k_{v_0}=1$ at one place $v_0$ with $f_{v_0}=f_S$ and $k_v=0$ otherwise,
and all these $g_S$ terms equal $p^{(\alpha m-1)f_S}$.  Every other
nonconstant tuple has valuation at least
$\min(2(\alpha m-1)f_S,(\alpha m-1)(f_S+1))$; since
$N:=(\alpha m-1)f_S\ge1$, both are $\ge N+1$.  Multiplying by $L_S$
(whose valuation is $-F_S$) gives
$Z_S(m)-L_S=L_Sg_Sp^N+O(p^{N+1-F_S})$, which is (2.3), and (2.4);
equality in (2.4) holds when $p\nmid g_S$.

(ii) From (2.1),
$$
\frac{Z_S(m)}{L_S}=1\iff \prod_{v\in S}(1-x_v)=1.
$$
As real rational numbers, $|1-x_v|=x_v-1\ge1$ because $x_v\ge2$.  A
product of numbers of absolute value $\ge1$ equals $1$ if and only if all
absolute values equal $1$, i.e. $x_v=2$ for all $v\in S$.  This forces
$p=2$, $f_v=1$ and $\alpha m=2$ for all $v$.  Then $1-x_v=-1$, so
$\prod(1-x_v)=(-1)^{|S|}=1$ iff $|S|$ is even.  Conversely these
conditions give the equality.

(iii) For $s=-m$,
$$
\zeta_{\alpha,v}(-m)
=\frac{q_v-1}{q_v^{-\alpha m}-q_v}
=\frac{(q_v-1)q_v^{\alpha m}}{1-q_v^{\alpha m+1}}.
$$
Here $q_v-1$ and $1-q_v^{\alpha m+1}$ are $p$-adic units (the latter is
$\equiv1\pmod p$), while $v_p(q_v^{\alpha m})=\alpha m f_v$; this
proves (2.6).  Along $m_j=m+p^j$, $v_p(Z_S(-m_j))
=\alpha m_j F_S\to+\infty$, so $Z_S(-m_j)\to0$; $Z_S(-m)\ne0$ by
(2.6).  $\square$

**Corollary 2.3 (quadratic splitting type).**  Let $K$ be quadratic over
$\mathbb Q$.  For $p$ odd, $S$ is one place of norm $p^2$ if $p$ is
inert, one place of norm $p$ if $p$ is ramified, and two places of norm
$p$ if $p$ splits.  For $p=2$, $2$ is ramified if $2\mid D_K$, inert if
$D_K\equiv5\pmod8$, split if $D_K\equiv1\pmod8$.  The exact values
deduced from Theorem 2.2 are:

$$
\begin{array}{c|c|c|c|c}
\text{case} & S & F_S & f_S,g_S & v_p(Z_S(m)-L_S)\\ \hline
\mathbb Q\text{ or ramified} & \{p\} & 1 & 1,1 & \alpha m-2\\
\text{split},\ p\text{ odd} & \{p,p\} & 2 & 1,2 & \alpha m-3\\
\text{split},\ p=2,\ \alpha m>2 & \{2,2\} & 2 & 1,2 & \alpha m-2\\
\text{split},\ p=2,\ \alpha m=2 & \{2,2\} & 2 & 1,2 & Z_S(m)=L_S\\
\text{inert} & \{p^2\} & 2 & 2,1 & 2\alpha m-4 .
\end{array}
\tag{2.8}
$$
In the split $p=2$, $\alpha m>2$ row, the bound (2.4) gives
$\alpha m-3$, and the exact leading term $L_Sg_Sp^N$ has valuation
$-F_S+N+v_2(g_S)=-2+(\alpha m-1)+1=\alpha m-2$.
For negative integers $s=-m$, (2.6) gives
$v_p(Z_S(-m))=\alpha m F_S$: this is $\alpha m$ for $\mathbb Q$ or
ramified ($F_S=1$), and $2\alpha m$ for split or inert ($F_S=2$).
All rows are reproduced exactly in `local_defects.txt`.

### 2.3 No continuous weight over number fields

**Theorem 2.4 (no-weight theorem at local circles).**  Let $S$ be a
nonempty finite set of places of $K$ above $p$, $\alpha\in\mathbb Z_{>0}$,
and $U\subset\mathbb Z_p$ a nonempty open set.

(a) Suppose $w:U\to\mathbb Q_p$ is continuous and there is a continuous
$F:U\to\mathbb Q_p$ such that
$$
F(m)=w(m)Z_S(m)
$$
for every integer $m\in U$ with $\alpha m>1$.  Then $w\equiv0$ on $U$.

(b) Suppose $w:U\to\mathbb Q_p$ is continuous and there is a continuous
$F:U\to\mathbb Q_p$ such that
$$
F(-m)=w(-m)Z_S(-m)
$$
for every integer $m\ge0$ with $-m\in U$.  Then $w\equiv0$ on $U$.

**Proof.**  (a) Fix an integer $m\in U$ with $\alpha m>1$ such that
$Z_S(m)\ne L_S$ (all but at most one integer by Theorem 2.2(ii)).  Since
$U$ is open, $m+p^j\in U$ for all sufficiently large $j$.  By continuity
of $F$ and (2.2),
$$
w(m)Z_S(m)=F(m)=\lim_{j\to\infty}F(m+p^j)
=\lim_{j\to\infty}w(m+p^j)Z_S(m+p^j)
=w(m)L_S.
$$
Since $Z_S(m)\ne L_S$, this gives $w(m)=0$.  The set of such integers $m$
is dense in $U$: every nonempty open subset of $\mathbb Z_p$ contains
infinitely many positive integers with $\alpha m>1$ (indeed a whole
residue class modulo $p^N$), and removing at most one exceptional integer
keeps it dense.  By continuity, $w\equiv0$ on $U$.

(b) Fix $m\ge0$ with $-m\in U$.  For large $j$,
$-m-p^j\to-m$ in $\mathbb Z_p$ and belongs to $U$.  By continuity of $F$
and (2.7),
$$
w(-m)Z_S(-m)=F(-m)=\lim_{j\to\infty}F(-m-p^j)
=\lim_{j\to\infty}w(-m-p^j)Z_S(-m-p^j)=0.
$$
Since $Z_S(-m)\ne0$, we get $w(-m)=0$.  The nonpositive integers are
dense in $\mathbb Z_p$, so $w\equiv0$ on $U$.  $\square$

**Remark 2.5.**  Unlike the single-prime formula of
`.ultramath/smxvenfuf/m2/report.md`, the defect here is sensitive to
residue degrees $f_v$ and to the number $g_S$ of minimal residue-degree
places; this is the genuinely number-field phenomenon.  For example, for
$K=\mathbb Q(\sqrt{17})$ at $p=2$ split, the exceptional identity
$Z_S(1)=L_S=1/4$ (taking $\alpha=2$) shows that the defect can vanish at
one integer, but never on an open set, so the no-weight conclusion is
unchanged.

---

## 3. A geometric-sequence interpolation lemma

The following elementary lemma isolates the $p$-adic mechanism behind the
KK half-integer values of §5.

**Lemma 3.1.**  Let $u\in\mathbb Q_p^\times$ and $c\in\mathbb Q_p^\times$,
and define $f(n)=c\,u^n$ for $n\in\mathbb Z_{\ge0}$.

(a) For odd $p$, $f$ extends continuously to $\mathbb Z_p$ if and only if
$v_p(u)=0$ and $u\equiv1\pmod p$.  In that case the unique continuous
extension is the entire analytic function
$$
f(x)=c\exp(x\log u),\qquad x\in\mathbb Z_p,
$$
where $\log u\in p\mathbb Z_p$.

(b) For $p=2$, $f$ extends continuously to $\mathbb Z_2$ if and only if
$v_2(u)=0$.  In that case it is analytic on each of the two clopen parity
classes $2\mathbb Z_2$ and $1+2\mathbb Z_2$.

(c) If the criterion in (a) or (b) fails, then for every nonempty open
$U\subset\mathbb Z_p$ and every continuous $w:U\to\mathbb Q_p$ such that
$n\mapsto w(n)f(n)$ extends continuously on $U$ at the integer points
$n\in U$, one has $w\equiv0$ on $U$.

**Proof.**  (a) Suppose $v_p(u)=0$ and $u\equiv1\pmod p$.  Then
$u\in1+p\mathbb Z_p$, $\log u\in p\mathbb Z_p$, and for $n\in\mathbb Z_{\ge0}$,
$\exp(n\log u)=u^n$.  Since $\exp$ converges on $p\mathbb Z_p$ for odd
$p$, $x\mapsto c\exp(x\log u)$ is analytic on $\mathbb Z_p$.

Conversely suppose $f$ extends continuously.  Consider the sequence
$n_j=n+p^j\to n$ in $\mathbb Z_p$.  Then $f(n_j)/f(n)=u^{p^j}$ must
converge to $1$ in $\mathbb Q_p$.  If $v_p(u)\ne0$, then
$v_p(u^{p^j})=v_p(u)p^j$ tends to $+\infty$ in ordinary absolute value
with sign of $v_p(u)$, so $|u^{p^j}|_p$ tends to $0$ or $+\infty$; it
does not tend to $1$.  Hence $v_p(u)=0$.  Write $u=\omega(u)\langle u\rangle$.
Since $p^j\equiv1\pmod{p-1}$ for every $j\ge1$,
$$
u^{p^j}=\omega(u)^{p^j}\langle u\rangle^{p^j}
=\omega(u)\,\langle u\rangle^{p^j}
\longrightarrow\omega(u)
$$
because $\langle u\rangle^{p^j}=\exp(p^j\log\langle u\rangle)\to1$.
Continuity forces $\omega(u)=1$, i.e. $u\equiv1\pmod p$.

(b) For $p=2$, if $v_2(u)\ne0$, the same valuation argument applies
(with $n_j=n+2^j$; note $2^j\to0$ in $\mathbb Z_2$).  If $v_2(u)=0$,
write $u=\omega(u)\langle u\rangle$ with $\omega(u)\in\{\pm1\}$ and
$\langle u\rangle\in1+4\mathbb Z_2$.  On the parity class $n=2m+r$
($r\in\{0,1\}$, $m\in\mathbb Z_2$),
$$
u^{2m+r}=u^r\,\omega(u)^{2m}\langle u\rangle^{2m}
= u^r\langle u\rangle^{2m}
=u^r\exp(2m\log\langle u\rangle),
$$
which is analytic in $m\in\mathbb Z_2$ because $2\log\langle u\rangle\in
8\mathbb Z_2\subset4\mathbb Z_2$.  At integer $n$ this equals $u^n$.
This proves existence and local analyticity; uniqueness follows from
density of integers in $\mathbb Z_2$.

(c) Suppose $w$ cures $f$ on $U$, with extension $F$.  Fix $n\in\mathbb Z_{\ge0}$
with $n\in U$ (such $n$ are dense in $U$).  Let $n_j=n+p^j$ (or
$n+2^j$ for $p=2$); then $n_j\in U$ for large $j$ and $n_j\to n$ in
$\mathbb Z_p$.  By continuity $F(n_j)\to F(n)=w(n)c u^n$.  On the other
hand $F(n_j)=w(n_j)c u^{n_j}=w(n_j)c u^n u^{p^j}$.

If $v_p(u)=0$ and $\omega(u)\ne1$ (for odd $p$), then
$u^{p^j}\to\omega(u)\ne1$; hence
$w(n_j)c u^n u^{p^j}\to w(n)c u^n\omega(u)$, so
$w(n)c u^n(\omega(u)-1)=0$ and thus $w(n)=0$.

If $v_p(u)>0$, then $|u^{p^j}|_p=p^{-v_p(u)p^j}\to0$; hence
$F(n_j)\to0$, so $w(n)c u^n=0$ and $w(n)=0$.  If $v_p(u)<0$, then
$|u^{p^j}|_p=p^{|v_p(u)|p^j}\to+\infty$; if $w(n)\ne0$, then
$|w(n_j)|_p=|w(n)|_p$ for large $j$ by continuity, so
$|F(n_j)|_p=|w(n_j)|_p|c u^n|_p|u^{p^j}|_p\to+\infty$, contradicting
$F(n_j)\to F(n)$ finite.  Thus $w(n)=0$ again.

In every obstructed case $w$ vanishes on the dense set of integers in
$U$, so by continuity $w\equiv0$ on $U$.  For $p=2$ the argument is the
same with $p^j$ replaced by $2^j$.  $\square$

**Corollary 3.2.**  Lemma 3.1 applies to any sequence of the form
$c u^n$; in Theorem 5.2 we take $n=(1/2-s)$ (odd $p$) and
$u=R^{-2}$, $c=-R$.

---

## 4. Dedekind and Hecke zeta functions: Euler-factor obstruction versus Kubota--Leopoldt interpolation

### 4.1 Positive interpolation of the $p$-stripped Dedekind zeta

Let $K=\mathbb Q$ or a real quadratic field $K=\mathbb Q(\sqrt D)$ with
fundamental discriminant $D>0$.  Then
$$
\zeta_K(s)=\zeta(s)L(s,\chi_D),
$$
where $\chi_D$ is the primitive even quadratic Dirichlet character modulo
$D$.  Fix an odd prime $p$ and set
$$
E_{K,p}(s):=\prod_{v\mid p}(1-Nv^{-s}),\qquad
L_{K,p}(s):=E_{K,p}(s)^{-1}=\prod_{v\mid p}(1-Nv^{-s})^{-1},
$$
$$
\zeta_K^{(p)}(s):=\zeta_K(s)E_{K,p}(s)
=\prod_{v\nmid p}(1-Nv^{-s})^{-1}.
$$

**Theorem 4.1 (positive interpolation).**  With the standard functions
$\zeta_p$ and $L_p(\cdot,\chi_D)$ from §1.3, define
$$
\zeta_{K,p}(s):=
\begin{cases}
\zeta_p(s), & K=\mathbb Q,\\
\zeta_p(s)L_p(s,\chi_D), & K=\mathbb Q(\sqrt D).
\end{cases}
$$
Then $\zeta_{K,p}$ is continuous on $\mathbb Z_p\setminus\{1\}$
(meromorphic at $s=1$ with at most a simple pole coming from $\zeta_p$),
and for every integer $n\ge1$
with $n\equiv0\pmod{p-1}$,
$$
\zeta_{K,p}(1-n)
=\Bigl(\prod_{v\mid p}(1-Nv^{n-1})\Bigr)\zeta_K(1-n)
=\zeta_K^{(p)}(1-n).
\tag{4.1}
$$
In particular the set $\mathcal C_p=\{1-n:n\equiv0\pmod{p-1},n\ge1\}$ is
dense in $\mathbb Z_p$ and $\zeta_{K,p}$ is the unique continuous
function on $\mathbb Z_p\setminus\{1\}$ interpolating $\zeta_K^{(p)}$ on
$\mathcal C_p$.

**Proof.**  The existence and continuity of $\zeta_p$ and
$L_p(s,\chi_D)$ are standard inputs.  Let $n\ge2$ with $n\equiv0\pmod{p-1}$.
Using the interpolation formulae of §1.3,
$$
\zeta_p(1-n)=(1-p^{n-1})\zeta(1-n),
\qquad
L_p(1-n,\chi_D)=(1-\chi_D(p)p^{n-1})L(1-n,\chi_D),
$$
so
$$
\zeta_{K,p}(1-n)
=(1-p^{n-1})(1-\chi_D(p)p^{n-1})\zeta_K(1-n).
$$
The factor $(1-p^{n-1})(1-\chi_D(p)p^{n-1})$ equals
$\prod_{v\mid p}(1-Nv^{n-1})$ in the three splitting cases:
$$
\begin{array}{c|c|c}
\text{splitting of }p & \chi_D(p) & (1-p^{n-1})(1-\chi_D(p)p^{n-1})\\ \hline
\text{split} & 1 & (1-p^{n-1})^2\\
\text{inert} & -1 & 1-p^{2(n-1)}\\
\text{ramified} & 0 & 1-p^{n-1}.
\end{array}
$$
This is exactly the local Euler factor $\prod_{v\mid p}(1-Nv^{n-1})$ of
$\zeta_K$ at $p$, so (4.1) holds.  The density of $\mathcal C_p$ is
immediate because $p-1$ is invertible in $\mathbb Z_p$: the map
$m\mapsto1-(p-1)m$ is a homeomorphism $\mathbb Z_p\to\mathbb Z_p$, and
the nonnegative integers $m$ are dense.  Uniqueness of a continuous
extension from a dense set follows from Hausdorffness of $\mathbb Q_p$.
$\square$

**Remark 4.2 (critical values are nonzero).**  For $n\ge2$ even,
$\zeta(1-n)=-B_n/n\ne0$ and $L(1-n,\chi_D)=-B_{n,\chi_D}/n\ne0$ for even
primitive $\chi_D$ (trivial zeros of $L(s,\chi_D)$ occur at negative even
integers, not at $1-n$ with $n$ even).  The Euler factors in (4.1) are
nonzero.  Thus $\zeta_{K,p}(1-n)\ne0$ at every point of $\mathcal C_p$.

**Remark 4.3 (why the interpolation set is a single dense class).**  At
integers $k$ not congruent to $1\pmod{p-1}$, the formula
$(1-p^{-k})\zeta(k)$ generally does not satisfy the $p$-adic continuity
of $\zeta_p$: for example $p=5$, $k=-1$ has
$(1-5)\zeta(-1)=1/3$ with $v_5=0$, while $\zeta_5(-1)=3\cdot5^{-1}+\cdots$
has valuation $-1$ (see `pari_zeta_checks.txt`).  At $k=1-n$ with $n$
odd (negative even integers) the complex zeta has a trivial zero, whereas
the continuous $p$-adic value is forced by limits from the dense critical
class and is nonzero.  Even within the even $n$'s the class cannot be
enlarged: for example, for $p=5$, $n=2$ (so $s=-1$) is not congruent to
$0\pmod4$, and the continuous $5$-adic $L$-value $L_5(-1,\chi_5)$ has
valuation $-1$ (computed in `check_class.sage`), while the complex
Euler-factor value $(1-\chi_5(5)5)L(-1,\chi_5)=-2/5$ is a $5$-adic unit.
This is not a defect of the construction; it is the precise way a
continuous $p$-adic interpolation of a dense class behaves.

### 4.2 Localization and the no-weight theorem for Dedekind zeta

**Lemma 4.4 (localization).**  Let $U\subset\mathbb Z_p$ be nonempty
open and let $w:U\to\mathbb Q_p$ be continuous.  Suppose that
$E:U\to\mathbb Q_p$ is a function such that $1/E$ is defined on a dense
subset $D\subset U$ and does not extend continuously to $U$.  Suppose
$G:U\to\mathbb Q_p$ is continuous, nonvanishing at some point of $D$,
and on $D$
$$
\zeta(s)=\frac{G(s)}{E(s)}.
$$
If there exists a continuous $F:U\to\mathbb Q_p$ with
$F(s)=w(s)\zeta(s)$ for all $s\in D$, then $w\equiv0$ on $U$.

**Proof.**  If $w\equiv0$ there is nothing to prove.  Otherwise choose
$x_0\in U$ with $w(x_0)\ne0$; by continuity there is a clopen ball
$V_2\subset U$ around $x_0$ on which $w$ never vanishes.  Since $D$ is
dense in $U$, choose $s_0\in D\cap V_2$.  By hypothesis $G(s_0)\ne0$;
continuity gives a clopen ball $V_1\subset U$ around $s_0$ on which
$|G-G(s_0)|<|G(s_0)|$, hence $G\ne0$.  Put $V=V_1\cap V_2$, a nonempty
open ball on which both $w$ and $G$ are nonvanishing.  On $D\cap V$,
$$
\frac1{E(s)}=\frac{F(s)}{w(s)G(s)}.
$$
The right-hand side is the restriction of a continuous function on $V$.
Since $D\cap V$ is dense in $V$ and $1/E$ is defined on it, $1/E$
extends continuously to $V$, contradiction.  Hence $w$ vanishes on every
such ball, and being continuous and zero on a dense union of balls,
$w\equiv0$ on $U$.  $\square$

**Theorem 4.5 (Euler-factor no-weight law for Dedekind zeta).**  Let
$K=\mathbb Q$ or a real quadratic field, $p$ odd, and
$U\subset\mathbb Z_p$ nonempty open.  Suppose $w:U\to\mathbb Q_p$ is
continuous and there is continuous $F:U\to\mathbb Q_p$ such that
$$
F(s)=w(s)\zeta_K(s)
$$
for every integer $s\in U\cap\mathbb Z_{\le0}$.  Then $w\equiv0$ on $U$.

**Proof.**  Take $D=\mathcal C_p\cap U$ and
$E=E_{K,p}$, $G=\zeta_{K,p}$ on $U$ with $U$ chosen avoiding the pole
$s=1$ (if $1\in U$, first shrink to a ball not containing $1$; on the
remaining piece the argument applies; if $U=\{1\}$? no, open sets are
infinite).  More precisely, if $1\in U$, replace $U$ by a nonempty
clopen ball $U'\subset U\setminus\{1\}$; showing $w\equiv0$ on every
such ball gives $w\equiv0$ on $U$.  On $D=\mathcal C_p\cap U'$ we have
by Theorem 4.1
$$
\zeta_K^{(p)}(s)=\zeta_{K,p}(s),\qquad
\zeta_K(s)=\frac{\zeta_K^{(p)}(s)}{E_{K,p}(s)}
=\frac{\zeta_{K,p}(s)}{E_{K,p}(s)}.
$$
Here $G=\zeta_{K,p}$ is continuous on $U'$ and nonzero at every point of
$\mathcal C_p$ by Remark 4.2.  The function $1/E_{K,p}$ does not extend
continuously to $U'$: indeed, negative integers $-m$ ($m\ge0$) are dense
in $U'$; for $s_j=-m-p^j\to-m$,
$$
E_{K,p}(s_j)=\prod_{v\mid p}(1-q_v^{m+p^j})\longrightarrow1
\quad\text{in }\mathbb Q_p,
$$
so $1/E_{K,p}(s_j)\to1$, whereas
$E_{K,p}(-m)=\prod_{v\mid p}(1-q_v^m)\ne1$ for all but at most one
$m\ge0$: for $m=0$ it is $0$, so $1/E_{K,p}$ has a pole at $0$; for
$m\ge1$, each factor satisfies $|1-q_v^m|=q_v^m-1\ge1$, with equality
only when $q_v^m=2$.  Equality $\prod(1-q_v^m)=1$ therefore requires
$p=2$, all $q_v=2$, $m=1$ and $|S|$ even (the split-$2$ quadratic case),
which is at most one integer $m$.  Since $U'$ contains infinitely many
negative integers, choose $m$ with $-m\in U'$ not exceptional; then
$1/E_{K,p}$ is not continuous at $-m$.  Lemma 4.4 applies
with $F$ restricted to $U'$ and gives $w\equiv0$ on $U'$.  Since $U'$
was arbitrary, $w\equiv0$ on $U$.  $\square$

### 4.3 Local Euler-factor defect at negative integers

Although the global no-weight theorem is the main statement, the following
explicit calculation is useful for the numerical tables.

**Proposition 4.6.**  Let $S$ be the set of places of $K$ above $p$ and
$g_S=\#\{v\in S:f_v=f_S\}$ with $f_S=\min_{v\in S}f_v$.  For $m\ge1$,
$$
E_{K,p}(-m)-1
=\prod_{v\in S}(1-q_v^m)-1,
\tag{4.2}
$$
and
$$
v_p\bigl(E_{K,p}(-m)-1\bigr)\ge m f_S,
\tag{4.3}
$$
with equality when $p\nmid g_S$ and $m f_S\ge2$; for $p=2$ split
quadratic ($g_S=2,f_S=1$) one has
$v_2(E_{K,p}(-1)-1)=\infty$ (the exceptional identity
$E_{K,p}(-1)=1=(1-2)^2$), while for $m\ge2$,
$v_2(E_{K,p}(-m)-1)=m+1$.  In general the leading term from the
expansion of $\prod(1-q_v^m)$ is $-g_S p^{m f_S}$.

**Proof.**  Immediate from the expansion
$\prod_{v\in S}(1-q_v^m)=1-\sum_v q_v^m+\sum_{v<w}q_v^m q_w^m-\cdots$;
the minimal valuation is $m f_S$ and is attained by the $g_S$ single
terms; higher terms have valuation at least
$\min(2m f_S,m(f_S+1))\ge m f_S+1$ unless $m f_S=1$, in which case the
exponential/cancellation in the split $p=2$ case gives the stated
exception.  $\square$

### 4.4 Trivial-zero mismatch and certified values

Theorem 4.1 interpolates only the dense critical class $\mathcal C_p$;
at all other integers the continuous $p$-adic value is forced by
continuity.  This is already visible at $s=0$ and $s=-2$:

* For $K=\mathbb Q$: $\zeta(0)=-1/2$, but the $p$-adic interpolant
  satisfies $\zeta_3(0)=3^{-1}+O(3^{14})$ (valuation $-1$); and
  $\zeta(-2)=0$, while
  $\zeta_3(-2)=3^{-2}+2\cdot3^{-1}+2+2\cdot3+2\cdot3^2+\cdots$ agrees
  with PARI/GP (`pari_zeta_checks.txt`).
* For real quadratic $K$: $\zeta_K(0)=0$ and $\zeta_K(-2)=0$ (trivial
  zeros of order $2$ at negative even integers), while the computed
  $p$-adic values are nonzero (see `dedekind_padic.txt`, §4).  For
  $p=3$:
  $$
  \zeta_{\mathbb Q(\sqrt5),3}(0)=2\cdot3^{-1}+O(3^{14}),\quad
  \zeta_{\mathbb Q(\sqrt2),3}(0)=2\cdot3^{-1}+O(3^{14}),\quad
  \zeta_{\mathbb Q(\sqrt{26}),3}(0)=3^{-1}+1+O(3^{14}),
  $$
  and similarly at $s=-2$:
  $$
  \zeta_{\mathbb Q(\sqrt5),3}(-2)=2\cdot3^{-2}+3^{-1}+3+\cdots,\quad
  \zeta_{\mathbb Q(\sqrt2),3}(-2)=2\cdot3^{-2}+1+3^2+\cdots .
  $$
Thus even after stripping the Euler factor at $p$, a continuous
$p$-adic interpolation cannot match *all* complex integer values; it
matches the critical dense class and necessarily changes the trivial
zeros.  For imaginary quadratic $K$, the completed zeta has a gamma
factor $\Gamma_{\mathbb C}(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)$
with poles at every nonpositive integer, so $\zeta_K(-n)=0$ for all
$n\ge1$; the complex negative-integer values are identically zero, while
the local Euler-factor defects of §2 at the places above $p$ remain
non-trivial and are tabulated for $K=\mathbb Q(i)$ and
$\mathbb Q(\sqrt{-5})$ in `local_defects.txt`.

---

## 5. Multiplicative adelic Kaluza--Klein spectral zeta

### 5.1 Special values at half-integers, at $0$, and poles

Recall from `.ultramath/smxvenfuf/m3/report.md`:
$$
Z_R(s)=R^{2s}\Bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr),
\qquad R>0.
$$

**Theorem 5.1 (exact special values).**  (a) For every integer $n\ge0$,
with the value at $s=1/2$ understood by meromorphic continuation,
$$
Z_R\Bigl(\frac12-n\Bigr)=-R^{1-2n}.
\tag{5.1}
$$
(b) $Z_R(0)=-4/3$.
(c) For every $n\ge1$, $s=-n$ is a double pole with leading Laurent
coefficient
$$
Z_R(s)=\frac{c_n(R)}{(s+n)^2}+O\Bigl(\frac1{s+n}\Bigr),\qquad
c_n(R)=\frac{R^{-2n}\zeta(-2n-1)}{4\zeta'(-2n)^2}
=\frac{R^{-2n}2^{4n}\pi^{4n}\zeta(-2n-1)}
{(2n)!^2\zeta(2n+1)^2}.
\tag{5.2}
$$

**Proof.**  (a) At $s=1/2$, $2s-1=0$ and $\zeta(0)=-1/2$ is finite,
while $\zeta(2s)=\zeta(1+(2s-1))$ has a pole, so
$\zeta(2s-1)/\zeta(2s)^2\to0$; hence $Z_R(1/2)=R(-1)=-R$, which is
(5.1) for $n=0$.  For $n\ge1$, $2s-1=-2n$ is a trivial zero, so
$\zeta(2s-1)=0$, while $\zeta(2s)=\zeta(1-2n)\ne0$; hence the quotient
is $0$ and $Z_R(s)=R^{2s}(0-1)=-R^{1-2n}$.

(b) $Z_R(0)=\zeta(-1)/\zeta(0)^2-1
=(-1/12)/(1/4)-1=-1/3-1=-4/3$.

(c) Near $s=-n$ write $s=-n+\varepsilon$.  Then
$\zeta(2s)=\zeta(-2n+2\varepsilon)
=2\varepsilon\zeta'(-2n)+O(\varepsilon^2)$ and
$\zeta(2s-1)=\zeta(-2n-1)+O(\varepsilon)$ with
$\zeta(-2n-1)=-B_{2n+2}/(2n+2)\ne0$.  Since $R^{2s}=R^{-2n}+O(\varepsilon)$,
$$
Z_R(-n+\varepsilon)
=\frac{R^{-2n}\zeta(-2n-1)}{4\varepsilon^2\zeta'(-2n)^2}
+O(\varepsilon^{-1}),
$$
which is (5.2).  The second expression follows from the functional
equation:
$\zeta'(-2n)=(-1)^n(2n)!\zeta(2n+1)/(2^{2n+1}\pi^{2n})$, whose square
gives $4\zeta'(-2n)^2=(2n)!^2\zeta(2n+1)^2/(2^{4n}\pi^{4n})$.  $\square$

The high-precision checks in `kk_special_checks.txt` verify (5.1) for
$R=1,2,3,3/2$ and $n=1,\dots,5$ to 60 decimal digits (exact agreement
at working precision), (b), and (5.2) for $(R,n)=(1,1),(1,2),(2,1),(2,2)$
to within $10^{-17}$.

### 5.2 Exact $p$-adic interpolation criterion on the half-integer progression

For odd $p$, $1/2\in\mathbb Z_p$, so all half-integers
$s_n=1/2-n$ lie in $\mathbb Z_p$ and are dense there.

**Theorem 5.2 (criterion on half-integers).**  Let $R\in\mathbb Q_{>0}$.

(a) For odd $p$, the sequence $a_n=Z_R(1/2-n)=-R^{1-2n}$ extends
continuously to $\mathbb Z_p$ if and only if
$$
v_p(R)=0\quad\text{and}\quad R^2\equiv1\pmod p.
\tag{5.3}
$$
In this case the unique continuous interpolant is
$$
\Phi_R(s)=-R\exp\!\Bigl(\bigl(s-\tfrac12\bigr)\log(R^2)\Bigr),
\qquad s\in\mathbb Z_p,
\tag{5.4}
$$
an entire analytic function on $\mathbb Z_p$.

(b) If (5.3) fails, then for every nonempty open $U\subset\mathbb Z_p$
and every continuous $w:U\to\mathbb Q_p$ such that
$s\mapsto w(s)Z_R(s)$ extends continuously on $U$ at the half-integer
points $s=1/2-n$ in $U$, one has $w\equiv0$ on $U$.

(c) For $p=2$, the sequence $a_n=-R^{1-2n}$ ($n\in\mathbb Z_{\ge0}$),
viewed as a function of $n$, extends continuously to $n\in\mathbb Z_2$
if and only if $v_2(R)=0$.  In this case it is given on each parity
class by the analytic function
$$
\widetilde\Phi_R(n)=-R\exp\bigl(-n\log(R^2)\bigr),
\qquad n\in\mathbb Z_2,
\tag{5.5}
$$
where $\log(R^2)\in8\mathbb Z_2$.  If $v_2(R)\ne0$, no nonzero
continuous weight cures it on any open subset of $\mathbb Z_2$.

**Proof.**  (a) Put $u=R^{-2}$ and $c=-R$, so
$a_n=-R^{1-2n}=c\,u^n$.  The affine bijection
$s\mapsto n=(1/2-s)$ maps $\mathbb Z_p$ onto $\mathbb Z_p$ for odd $p$.
By Lemma 3.1(a), $a_n$ extends continuously in $n$ iff $v_p(u)=0$ and
$u\equiv1\pmod p$.  These conditions are $v_p(R)=0$ and
$R^{-2}\equiv1\pmod p$, equivalent to (5.3).  In that case
$R^2\in1+p\mathbb Z_p$ and
$$
\Phi_R(s)=-R\exp\Bigl(\bigl(s-\tfrac12\bigr)\log(R^2)\Bigr)
=-R\exp\Bigl(-\bigl(\tfrac12-s\bigr)\log(R^2)\Bigr)
=-R\exp(n\log u)
$$
at $n=1/2-s$, which is the unique interpolant by Lemma 3.1(a) and
density.  Uniqueness on $\mathbb Z_p$ follows because the half-integers
$1/2-n$ are dense in $\mathbb Z_p$.

(b) This is Lemma 3.1(c) rewritten in the variable $s$.

(c) For $p=2$, $1/2\notin\mathbb Z_2$, so the natural $p$-adic
coordinate for the sequence is $n$.  Applying Lemma 3.1(b) to
$f(n)=c u^n$ with $u=R^{-2}$ gives the criterion $v_2(u)=0$, i.e.
$v_2(R)=0$.  Since $R^2\equiv1\pmod8$ for every odd $2$-adic unit $R$,
$\log(R^2)\in8\mathbb Z_2\subset4\mathbb Z_2$, and (5.5) is in fact entire analytic on $\mathbb Z_2$ (since
$R^2\equiv1\pmod8$).  The obstructed case is Lemma 3.1(c).  $\square$

**Remark 5.3 (arithmetic examples).**  For $p=3$ the criterion is
$R\equiv\pm1\pmod3$ (if $3\nmid R$): $R=1,2,4,5,7,\dots$ work,
$R=3,6,\dots$ are blocked.  For $p=5$: $R\equiv\pm1\pmod5$, so
$R=1,4,6,9,\dots$ work and $R=2,3,7,8,\dots$ are blocked.  For $p=7$:
$R\equiv\pm1\pmod7$.  For $p=2$ every odd rational $R$ (with
$v_2(R)=0$) works as a function of $n$, and every even one is blocked.
The script `kk_padic.txt` verifies the defect ratios $R^{-2p^j}$ in
$\mathbb Q_p$ for all these cases, the analytic interpolant (5.4) at
half-integers, and the $p=2$ criterion.

### 5.3 The $p$-Euler factor at positive integers

The spectral zeta $Z_R$ is the multiplicative adelic KK zeta of
`.ultramath/smxvenfuf/m3/report.md`; its normalized factor
$F(s)=\zeta(2s-1)/\zeta(2s)^2$ has the Euler product for $\Re s>1$
$$
F(s)=\prod_p E_p(s),\qquad
E_p(s)=\frac{(1-p^{-2s})^2}{1-p^{1-2s}}
=\frac{(p^{2s}-1)^2}{p^{1+2s}(p^{2s-1}-1)}.
\tag{5.6}
$$
Indeed $\zeta(2s-1)=\prod_q(1-q^{1-2s})^{-1}$ and
$\zeta(2s)^2=\prod_q(1-q^{-2s})^{-2}$, so the local factor of the
quotient is $(1-q^{-2s})^2/(1-q^{1-2s})$.

**Theorem 5.4 ($p$-Euler factor obstruction).**  Fix a prime $p$.

(a) At positive integers $m\ge1$,
$$
E_p(m)=\frac{(p^{2m}-1)^2}{p^{1+2m}(p^{2m-1}-1)},
\qquad v_p(E_p(m))=-(1+2m),
\tag{5.7}
$$
so $E_p(m)\ne0$.  Along any integer sequence $m_j\to m$ in $\mathbb Z_p$
with $m_j\to+\infty$ (in particular $m_j=m+p^j$),
$$
v_p(E_p(m_j))=-(1+2m_j)\longrightarrow-\infty,
\qquad |E_p(m_j)|_p\longrightarrow+\infty.
\tag{5.8}
$$
Thus $E_p$ is unbounded and nowhere continuous at positive integers, and
no nonzero continuous weight on an open set $U\subset\mathbb Z_p$ makes
$w(s)E_p(s)$ continuous at the positive integers in $U$.

(b) At negative integers $s=-m$, $m\ge1$,
$$
E_p(-m)=\frac{(1-p^{2m})^2}{1-p^{1+2m}},\qquad
v_p(E_p(-m))=0,\qquad E_p(-m)\ne1,
\tag{5.9}
$$
$$
v_p\bigl(E_p(-m)-1\bigr)=
\begin{cases}
2m,&p\ \text{odd},\\
4m,&p=2.
\end{cases}
\tag{5.10}
$$
Along $s_j=-m-p^j\to-m$ in $\mathbb Z_p$, one has
$E_p(s_j)\to1$ in $\mathbb Q_p$ while $E_p(-m)\ne1$; hence
$E_p$ is nowhere continuous at negative integers either and no nonzero
continuous weight cures it there.

**Proof.**  For (a), multiply numerator and denominator of (5.6) by
$p^{4s}$:
$$
E_p(s)=\frac{p^{4s}(1-p^{-2s})^2}{p^{4s}(1-p^{1-2s})}
=\frac{(p^{2s}-1)^2}{p^{4s}-p^{1+2s}}
=\frac{(p^{2s}-1)^2}{p^{1+2s}(p^{2s-1}-1)}.
$$
At $s=m\ge1$, $p^{2m-1}-1$ and $p^{2m}-1$ are $p$-adic units
($\equiv-1\pmod p$), so the numerator has valuation $0$ and the
denominator has valuation $1+2m$; thus $v_p(E_p(m))=-(1+2m)$ and
$E_p(m)\ne0$.  For $s=m_j=m+p^j$, $v_p(E_p(m_j))=-(1+2m_j)\to-\infty$
by the same formula, hence $|E_p(m_j)|_p\to+\infty$; in particular
$E_p(m_j)$ has no finite limit in $\mathbb Q_p$.

Weighted continuity: suppose $w:U\to\mathbb Q_p$ is continuous and
$G=wE_p$ extends continuously at the positive integers in $U$.  Fix
$m\in U\cap\mathbb Z_{\ge1}$ and take $m_j=m+p^j\in U$ for large $j$.
If $w(m)\ne0$, continuity gives $|w(m_j)|_p=|w(m)|_p$ for large $j$, so
$$
v_p(G(m_j))=v_p(w(m_j))+v_p(E_p(m_j))
=v_p(w(m))-(1+2m_j)\longrightarrow-\infty,
$$
contradicting $G(m_j)\to G(m)$ in $\mathbb Q_p$.  Hence $w(m)=0$ for
every positive integer $m\in U$, and by density $w\equiv0$ on $U$.

For (b), at $s=-m$,
$$
E_p(-m)=\frac{(1-p^{2m})^2}{1-p^{1+2m}}.
$$
The denominator is a $p$-adic unit (since $p^{1+2m}\equiv0\pmod p$),
and the numerator is a square of a unit (since $1-p^{2m}\equiv1\pmod p$),
so $v_p(E_p(-m))=0$.  Further
$$
E_p(-m)-1
=\frac{(1-p^{2m})^2-(1-p^{1+2m})}{1-p^{1+2m}}
=\frac{p^{2m}(p^{2m}+p-2)}{1-p^{1+2m}}.
$$
For $p$ odd, $p^{2m}+p-2\equiv p-2\not\equiv0\pmod p$, so the valuation
is $2m$.  For $p=2$, $2^{2m}+2-2=2^{2m}$, so the valuation is
$2m+2m=4m$.  In particular $E_p(-m)\ne1$ (the numerator is nonzero).
For $s_j=-m-p^j$,
$$
E_p(s_j)=\frac{(1-p^{-2s_j})^2}{1-p^{1-2s_j}}.
$$
Here $p^{-2s_j}=p^{2m+2p^j}\to0$ and
$p^{1-2s_j}=p^{1+2m+2p^j}\to0$ in $\mathbb Q_p$, because both
exponents $2m+2p^j$ and $1+2m+2p^j$ tend to $+\infty$ (ordinary
integers).  Hence $E_p(s_j)\to1$.  If $w$ continuous and $G=wE_p$
extends continuously at negative integers in $U$, then
$G(-m-p^j)=w(-m-p^j)E_p(-m-p^j)\to w(-m)\cdot1$, while
$G(-m)=w(-m)E_p(-m)$; thus $w(-m)(E_p(-m)-1)=0$, so $w(-m)=0$ on a
dense set and $w\equiv0$.  $\square$

**Corollary 5.5 (conditional global localization).**  Suppose that for a
prime $p$ the $p$-stripped product
$F^{(p)}(s)=\prod_{q\ne p}E_q(s)$ admits a continuous interpolation
$H$ on some nonempty open ball $V\subset\mathbb Z_p$ whose zero set has
empty interior (in particular, this holds if $H$ is locally analytic and
not identically zero on any ball).  Then for every continuous weight
$w$ on $V$ such that $w(s)F(s)$ extends continuously at the positive
integers in $V$, one has $w\equiv0$ on $V$.  The same holds at negative integers (away from
the poles of $Z_R$) using the negative-integer defect in Theorem 5.4(b).

**Proof.**  On the relevant integers, $F(s)=E_p(s)F^{(p)}(s)$.  Suppose
$w\not\equiv0$ and let $G=wF$ be a continuous extension on $V$.  Choose a
clopen ball $V'\subset V$ on which $w$ and $H$ are both nonvanishing:
since $w\not\equiv0$, $w$ is nonzero on some ball $V_2\subset V$; since
the zero set of $H$ has empty interior, there is a point of $V_2$ where
$H\ne0$; by continuity a small ball $V'$ around that point has
$wH\ne0$.  On the dense set of
positive integers in $V'$,
$$
E_p(s)=\frac{F(s)}{F^{(p)}(s)}
=\frac{G(s)}{w(s)H(s)}.
$$
The right-hand side is continuous on $V'$, so $E_p$ would extend
continuously to $V'$, contradicting Theorem 5.4(a) (which shows
$|E_p(m_j)|_p\to+\infty$ along positive integers $m_j\to m$ in $V'$).
Hence $w\equiv0$ on $V$.  At negative integers the same argument with
Theorem 5.4(b) applies.  $\square$

**Remark 5.6 (why positive integer values are not directly a $\mathbb Q_p$
sequence).**  For $m\ge1$,
$$
Z_R(m)=R^{2m}\Bigl(\frac{\zeta(2m-1)}{\zeta(2m)^2}-1\Bigr)
$$
is a real number involving the odd zeta value $\zeta(2m-1)$; no
canonical embedding into $\mathbb Q_p$ is specified.  Theorem 5.4 is the
sharp statement that is meaningful without choosing periods: the
$p$-adic Euler factor of the KK zeta is nowhere continuous at positive
integers and cannot be repaired by a continuous weight; the Kubota--
Leopoldt strategy must strip it.  The half-integer progression, by
contrast, has rational (indeed negative-power-of-$R$) special values,
and Theorem 5.2 gives an exact complete criterion.

---

## 6. Certified computations and reproducibility

All scripts are in this directory.  The following outputs were saved and
are quoted in the text.

### 6.1 `local_defects.py` / `local_defects.txt`

Exact-rational verification of Theorem 2.2 and Corollary 2.3 for
$K=\mathbb Q,\mathbb Q(i),\mathbb Q(\sqrt{-5}),\mathbb Q(\sqrt2),
\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26}),\mathbb Q(\sqrt{17})$ and
$p=2,3,5,7$, $\alpha\in\{2,3\}$, $m\in\{2,3\}$; also negative integers
and the exceptional identity.  Sample rows (exact):

```
Q          p=3 S=[3]    F=1 fmin=1 g=1 alpha=2 m=2: v_p(Z-L)=2  bound=2 pred=2 EXACT
Q(i)       p=3 S=[9]    F=2 fmin=2 g=1 alpha=2 m=2: v_p(Z-L)=4  bound=4 pred=4 EXACT
Q(i)       p=5 S=[5, 5] F=2 fmin=1 g=2 alpha=2 m=2: v_p(Z-L)=1  bound=1 pred=1 EXACT
Q(sqrt17)  p=2 S=[2, 2] F=2 fmin=1 g=2 alpha=2 m=2: v_p(Z-L)=2  bound=1 pred=2 EXACT
Q(sqrt17)  p=2 S=[2, 2] alpha=2, m=1: Z=1/4, L=1/4, equal=True
Q          p=3 S=[3]    alpha=2 m=1: Z(-1)=-9/13, v_3=2; v_3(Z(-1-3^j)) j=1,2,3 = [8,20,56]
Q(sqrt26)  p=5 S=[5, 5] alpha=2 m=1: Z(-1)=625/961, v_5=4 (expected 4)
```

The script asserts every bound $v_p(Z_S(m)-L_S)\ge(\alpha m-1)f_S-F_S$
and every equality claimed in the text, and exits with `All checks passed.`

### 6.2 `dedekind_padic.sage` / `dedekind_padic.txt`

The script uses exact Sage rationals (Bernoulli numbers and generalized
Bernoulli numbers via `kronecker_character(D).bernoulli(n)`) and
`Qp(p, 15)` for Mahler evaluations.  It verifies:

1. exact values $\zeta_K(1-n)$ at critical integers and the Euler factor
   identity (4.1).  Selected:
   $$
   \begin{array}{c|c|c|c|c}
   K & p & n & \zeta_K(1-n) & E_{K,p}(1-n) \\ \hline
   \mathbb Q & 3 & 2 & -1/12 & -2\\
   \mathbb Q & 3 & 4 & 1/120 & -26\\
   \mathbb Q(\sqrt2) & 3 & 2 & 1/12 & -8\\
   \mathbb Q(\sqrt5) & 3 & 2 & 1/30 & -8\\
   \mathbb Q(\sqrt{26}) & 3 & 2 & 25/6 & -8\\
   \mathbb Q(\sqrt{26}) & 5 & 4 & 43679/60 & 15376
   \end{array}
   $$
2. Mahler coefficients of $u\mapsto\zeta_{K,p}(1-(p-1)(1+pu))$ on
   $t=1+pu$ have $p$-adic valuations growing to $43$ (p=3), $36$ (p=5),
   $33$ (p=7) by degree $35$, so the truncation is stable modulo
   $p^{14}$.  For example at $p=3$ the first ten coefficient valuations
   are $[-1,0,1,3,4,5,7,8,9,12]$ for all four fields
   $K=\mathbb Q,\mathbb Q(\sqrt5),\mathbb Q(\sqrt2),\mathbb Q(\sqrt{26})$,
   and evaluation at the critical integer $u=3$ agrees with the exact
   rational value modulo $3^{15}$ (reported as `999` because the
   difference is zero at working precision).
3. The noncritical mismatch at $s=0$ and $s=-2$ listed in §4.4.
4. The local Euler-factor defects of Proposition 4.6:
   $$
   \begin{array}{c|c|cccc}
   K & p & m=1 & m=2 & m=3 & m=4\\ \hline
   \mathbb Q & 3 & 1 & 2 & 3 & 4\\
   \mathbb Q(\sqrt5) & 3\ (\text{inert}) & 2 & 4 & 6 & 8\\
   \mathbb Q(\sqrt{26}) & 5\ (\text{split}) & 1 & 2 & 3 & 4\\
   \mathbb Q(\sqrt{17}) & 2\ (\text{split}) & \infty\ (E=1) & 3 & 4 & 5
   \end{array}
   $$
   showing the exceptional $E_{K,2}(-1)=1$ for split $2$ and the
   splitting-type dependence.

### 6.3 `pari_zeta_checks.gp` / `pari_zeta_checks.txt`

PARI/GP 2.17.3 computes Kubota--Leopoldt $p$-adic zeta values
$\zeta_p(s+O(p^{12}))$.  For $p=3$, the values include
$$
\zeta_3(-1)=2\cdot3^{-1}+1+3+3^2+\cdots+O(3^{11}),
$$
$$
\zeta_3(-5/2)=2\cdot3^{-1}+2+3+3^4+2\cdot3^5+\cdots+O(3^{11}),
$$
and these agree digit-for-digit with the Mahler interpolation of
`dedekind_padic.txt` at the corresponding $s$-values (for $u=1/(p+1)$
at $p=3$, $s=1-2(1+3/4)=-5/2$; for $u=3$, $s=-19$).  The file also
records the noncritical values showing that $\zeta_p$ does not equal
$(1-p^{-k})\zeta(k)$ outside the class $k\equiv1\pmod{p-1}$.

### 6.4 `kk_special_checks.py` / `kk_special_checks.txt`

High-precision (60 dps) mpmath checks of Theorem 5.1:
$$
\begin{array}{c|ccccc}
R & n=1 & n=2 & n=3 & n=4 & n=5\\ \hline
1,2,3,3/2 & 0 & 0 & 0 & 0 & 0
\end{array}
$$
where the entry is $|Z_R(1/2-n)+R^{1-2n}|$ at working precision;
$Z_R(0)=-4/3$ to 60 digits; and leading coefficients
$c_1(1)=2.24712992023842219\ldots$,
$c_2(1)=-15.5639176455949094\ldots$,
$c_1(2)=0.561782480059605548\ldots$,
$c_2(2)=-0.972744852849681842\ldots$ match (5.2) to $10^{-17}$.

### 6.5 `kk_padic.sage` / `kk_padic.txt`

This script verifies on $\mathbb Q_p$:

* the defect ratios $R^{-2p^j}$ for $p=3,5,7$, $R\le7$: if $p\nmid R$
  and $R^2\equiv1\pmod p$ the ratios tend to $1$ (positive criterion);
  otherwise they tend to the nontrivial Teichmüller root
  $\omega(R^2)^{-1}\ne1$ (e.g. $p=5,R=2$: ratio $\to4=-1\pmod5$);
  if $p\mid R$ the valuations are $-2v_p(R)p^j\to-\infty$, giving
  $|R^{-2p^j}|_p\to+\infty$ (blocked);
* the positive interpolants (5.4) at half-integers with errors zero to
  precision $p^{20}$, e.g. $p=3,R=2$; $p=5,R=4$; $p=7,R=6$; and the
  $p=2$ interpolants (5.5) for odd $R=1,3,5$;
* for $p=2$ even $R=2,4,6$ the blocked valuations
  $-2v_2(R)2^j$;
* the exact $E_p$ valuations of Theorem 5.4:
  $$
  \begin{array}{c|ccccc}
  &m=1&m=2&m=3&m=4&m=5\\ \hline
  v_3(E_3(m)) &-3&-5&-7&-9&-11\\
  v_3(E_3(-m)) &0&0&0&0&0\\
  v_3(E_3(-m)-1) &2&4&6&8&10\\
  v_2(E_2(m)) &-3&-5&-7&-9&-11\\
  v_2(E_2(-m)-1) &4&8&12&16&20
  \end{array}
  $$
  and the limits along $m+p^j$: $v_3(E_3(1+3^j))=(-9,-21,-57)$ for
  $j=1,2,3$ (equal to $-(1+2m_j)$), and
  $v_3(E_3(-1-3^j)-1)=(8,20,56)$ (equal to $2m_j$).

---

## 7. Ledger: proved / computed / open

### 7.1 Proved (self-contained modulo §1.3 standard inputs)

* **Proposition 2.1:** exact spectrum and spectral zeta of the compact
  Vladimirov operator on $\mathcal O_v$ for a number field place $v$;
  scale law.
* **Theorem 2.2:** defect theorem for products over places above $p$,
  including the exact exceptional equality (2.5), the valuation bound
  (2.4), and negative-integer asymptotics (2.6)--(2.7).
* **Corollary 2.3:** exact splitting-type table for quadratic fields.
* **Theorem 2.4:** no nonzero continuous $p$-adic weight cures integer
  values (positive or negative) of number-field compact-circle products.
* **Lemma 3.1:** complete geometric-sequence interpolation criterion for
  $c u^n$, unweighted and weighted, for odd $p$ and $p=2$.
* **Theorem 4.1:** positive interpolation of the $p$-stripped Dedekind
  zeta for $K=\mathbb Q$ and real quadratic $K$, including the exact
  interpolation class $\mathcal C_p$ and the Euler-factor identity
  (4.1), conditional only on standard Kubota--Leopoldt/Mazur
  $p$-adic $L$-functions.
* **Lemma 4.4 and Theorem 4.5:** Euler-factor localization and the
  no-weight law for full $\zeta_K$ at negative integers.
* **Proposition 4.6:** explicit local Euler-factor defect at negative
  integers and splitting-type formula.
* **Theorem 5.1:** exact half-integer values, $Z_R(0)=-4/3$, and double
  pole leading coefficients (5.2).
* **Theorem 5.2:** exact criterion (5.3) for half-integer interpolation,
  explicit entire interpolant (5.4), the $p=2$ criterion (5.5), and
  weighted no-go in all obstructed cases.
* **Theorem 5.4:** $p$-Euler factor obstruction at positive and negative
  integers, with exact valuations (5.7)--(5.10); conditional global
  Corollary 5.5.

### 7.2 Computed / certified

* `local_defects.txt`: exact rational checks of the local defect formula,
  bounds, equalities, exceptional identity, negative integers for
  $\mathbb Q,\mathbb Q(i),\mathbb Q(\sqrt{-5}),\mathbb Q(\sqrt2),
  \mathbb Q(\sqrt5),\mathbb Q(\sqrt{26}),\mathbb Q(\sqrt{17})$ and
  $p=2,3,5,7$.
* `dedekind_padic.txt`: exact Dedekind values, Euler factors, Mahler
  coefficient valuations and stability, p-adic mismatch at $s=0,-2$,
  local factor defects at negative integers.
* `pari_zeta_checks.txt`: independent PARI/GP cross-checks of
  Kubota--Leopoldt values and interpolation class.
* `kk_special_checks.txt`: 60-digit checks of Theorem 5.1 and residues.
* `kk_padic.txt`: p-adic checks of Lemma 3.1, Theorem 5.2, and
  Theorem 5.4, including exact valuation tables and limits.

### 7.3 Failed attempts and corrections

* For the Mahler evaluation at $s=-2$ and $p=3$ we first used the ball
  $t=3+9u$ with target $u=-1/6$.  Since $v_3(-1/6)=-1$, this target is
  outside $\mathbb Z_3$; the resulting extrapolation was invalid and
  changed with precision.  The correct ball is $t=6+9u$ (because
  $2^{-1}\equiv5\pmod9$ and $3/2\equiv6\pmod9$) with
  $u=-1/2\in\mathbb Z_3$; the corrected values agree with PARI/GP for
  $K=\mathbb Q$ and are recorded in `dedekind_padic.txt`.  This is the
  only numerical correction made; all theorem statements are
  unaffected.
* We initially hoped that the full Dedekind zeta or the full Euler
  product could be interpolated by a continuous weight; this is exactly
  what Theorems 2.4, 4.5, and 5.4 disprove.  No continuous weight can
  repair the local Euler factor, so the positive statements require
  stripping it (Kubota--Leopoldt).
* We did not attempt to define a canonical $p$-adic period map for the
  real positive values $Z_R(m)$; the report isolates what is provable
  without such a choice.

### 7.4 Open / not established

* Global $p$-adic interpolation of the $p$-stripped multiplicative KK
  Euler product $F^{(p)}(s)=\prod_{q\ne p}E_q(s)$ at positive integers.
  (Corollary 5.5 is conditional on it.)
* The exact zero set of $\zeta_{K,p}(s)$ and of $L_p(s,\chi_D)$ beyond
  the computed samples; we use only nonvanishing at critical values and
  at sample balls for localization.
* A complete $p=2$ version of positive Dedekind interpolation for
  arbitrary real quadratic fields (we prove local defects at all $p$ and
  half-integer KK interpolation at $p=2$; the $2$-adic Dedekind
  $L$-function requires a parity-class formulation not needed here).
* Any statement about zeros of $\zeta$ or RH; none is used or implied.

---

## Appendix: files in this directory

| file | content |
|---|---|
| `report.md` | this report |
| `local_defects.py` | exact local compact-circle defect computations |
| `local_defects.txt` | saved output of `local_defects.py` |
| `dedekind_padic.sage` | exact/Mahler $p$-adic Dedekind zeta computations |
| `dedekind_padic.txt` | saved output |
| `pari_zeta_checks.gp` | PARI/GP Kubota--Leopoldt cross-checks |
| `pari_zeta_checks.txt` | saved PARI output |
| `kk_special_checks.py` | mpmath checks of Theorem 5.1 |
| `kk_special_checks.txt` | saved output |
| `kk_padic.sage` | p-adic checks of Lemma 3.1, Theorems 5.2, 5.4 |
| `kk_padic.txt` | saved output |
| `check_class.sage` | check of noncritical $p=5$, $n=2$, $\chi_5$ mismatch (Remark 4.3) |
| `explore.py`, `test_mahler.py`, `test_lp.sage`, `test_lp2.sage`, `padic_interp_test*.sage`, `test_ramified.sage`, `check_noncritical.sage` | exploratory working scripts; the final reproducible scripts are the ones listed above |
