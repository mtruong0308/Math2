# Non-real fractional $q$-Sturm–Liouville eigenvalues and the $q\to1^-$ spectral limit for order $3/2$

**Swarm:** `smy591bsg`, member `m1` (direction `d8`).  
**Status:** unconditional under the archived definitions and theorems cited in §1. No literature-priority claim is made.

---

## 0. Summary

We study the Caputo fractional $q$-Sturm–Liouville Dirichlet problem of order
$\alpha=3/2$ on the $q$-lattice $(0,1]$ introduced in the archived report
`smy57ytle` member `m6`:
$$
{}^{C}D_q^{3/2}y=\mu y\quad(0<x\le1),\qquad y\in\mathcal S_{3/2},\qquad y(1)=0,
\tag{0.1}
$$
where
$$
\mathcal S_{3/2}
=\Bigl\{y(x)=\sum_{n\ge0}c_nx^{1+\frac32 n}:\ \sum_{n\ge0}|c_n|<\infty\Bigr\}.
\tag{0.2}
$$
Its characteristic determinant is the $q$-Mittag–Leffler function
$$
E_{3/2,2}^{(q)}(\mu)=\sum_{n=0}^{\infty}
\frac{\mu^n}{\Gamma_q(\frac32n+2)},
\tag{0.3}
$$
whose power-series radius is $R_q=(1-q)^{-3/2}$.

The archived report proved a zero-free disk $|\mu|<\Gamma_q(7/2)$ and an exact
spectral characterization in $|\mu|<R_q$, but explicitly left the reality of
the spectrum, its behaviour outside the zero-free disk, and the $q\to1^-$
limit open. We settle those questions for $\alpha=3/2$ in the following two
linked theorems.

1. **Classical non-real zero (Theorem 2.1).** The entire function
   $$
   \Phi(z):=E_{3/2,2}(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\frac32n+2)}
   \tag{0.4}
   $$
   has a non-real zero. In fact $\Phi$ has infinitely many zeros; the proof
   uses an exact obstruction on the fourth logarithmic Taylor coefficient:
   $$
   [z^4]\log\Phi(z)
   =\frac{1336}{155925\,\pi}
    -\frac{1024}{50625\,\pi^2}
    -\frac{3}{4480}>0.
   \tag{0.5}
   $$
   If all zeros of $\Phi$ were real they would all be negative (the
   coefficients are positive), and Hadamard factorization for an entire
   function of order $<1$ would force $[z^4]\log\Phi(z)\le0$, a contradiction.
2. **Non-real $q$-Sturm–Liouville spectrum for $q$ close to $1$ and spectral
   limit (Theorem 2.2).** As $q\to1^-$, the zeros of $E_{3/2,2}^{(q)}$ converge
   locally (counting multiplicity, in the sense of Rouché) to the zeros of
   $\Phi$. Consequently:
   - for every $M\in\mathbb N$ there is $q_M\in(0,1)$ such that for all
     $q\in(q_M,1)$ problem (0.1) has at least $M$ distinct eigenvalues in the
     disk $|\mu|<R_q$;
   - there exists $q_*\in(0,1)$ such that for all $q\in(q_*,1)$ problem (0.1)
     has a non-real eigenvalue $\mu_q$ (converging to a non-real zero of
     $\Phi$), with eigenfunction
     $xE_{3/2,2}^{(q)}(\mu_qx^{3/2})\in\mathcal S_{3/2}$.
   Hence the Dirichlet spectrum in the sense of the archived theorem is not
   real for $q$ sufficiently close to $1$, so the archived reality question is
   answered negatively.

All statements are proved in §3. Deterministic exact-rational and
high-precision checks are in `verify.py` / `verify_output.txt`.

---

## 1. Definitions and archived inputs

### 1.1 Archived definitions ($0<q<1$)

We use verbatim the definitions of the archived Volume I report
(`smy4v4gqj`, member `m3`) as reproduced in Volume IV (`smy57ytle`, member
`m6`):
$$
\Gamma_q(z)=\frac{(1-q)^{1-z}(q;q)_\infty}{(q^z;q)_\infty}
=(1-q)^{1-z}\prod_{k=0}^\infty\frac{1-q^{k+1}}{1-q^{k+z}},
\qquad
\frac1{\Gamma_q(z)}=(1-q)^{z-1}\frac{(q^z;q)_\infty}{(q;q)_\infty}.
\tag{1.1}
$$
The Jackson derivative and Al–Salam fractional $q$-integral act diagonally on
powers:
$$
D_qx^\beta=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta)}x^{\beta-1},
\qquad
I_q^\alpha x^\beta=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta+\alpha+1)}x^{\beta+\alpha}.
\tag{1.2}
$$
For $1<\alpha\le2$ the Caputo derivative is
${}^{C}D_q^\alpha=I_q^{2-\alpha}D_q^2$, and in particular
$$
{}^{C}D_q^\alpha x^\beta
=\frac{\Gamma_q(\beta+1)}{\Gamma_q(\beta+1-\alpha)}x^{\beta-\alpha}
\quad(\beta>1),\qquad
{}^{C}D_q^\alpha x=0.
\tag{1.3}
$$
For real $\alpha,\beta>0$,
$$
E_{\alpha,\beta}^{(q)}(z)=\sum_{n=0}^{\infty}
\frac{z^n}{\Gamma_q(\alpha n+\beta)},\qquad
E_{\alpha,\beta}(z)=\sum_{n=0}^{\infty}
\frac{z^n}{\Gamma(\alpha n+\beta)}.
\tag{1.4}
$$

### 1.2 Archived theorems imported as black boxes

We do not re-prove any of the following.

- **(A1) Radius.** (`smy57ytle` m6, (1.7); `smy4yp98g` m3, Lemma 3.)
  $E_{\alpha,\beta}^{(q)}$ is holomorphic in
  $|z|<R_\alpha:=(1-q)^{-\alpha}$ and this is its radius of convergence.
- **(A2) Spectral characterization.** (`smy57ytle` m6, Theorem 2.2.) Let
  $0<q<1$, $1<\alpha\le2$, and $\mu\in\mathbb C$ with $|\mu|<R_\alpha$.
  Then (0.1) has a nonzero solution in $\mathcal S_\alpha$ if and only if
  $E_{\alpha,2}^{(q)}(\mu)=0$; in that case the solution space is
  one-dimensional and spanned by
  $$
  y_\mu(x)=x\,E_{\alpha,2}^{(q)}(\mu x^\alpha).
  \tag{1.5}
  $$
  If $|\mu|\ge R_\alpha$, (0.1) has only the zero solution in
  $\mathcal S_\alpha$.
- **(A3) Local uniform $q\to1^-$ convergence.** (`smy4wuytj` m3, Theorem 6.2;
  extended to complex parameters in `smy4yp98g` m3, Theorem 3.) For every
  $\alpha>0$, $\beta>0$,
  $$
  E_{\alpha,\beta}^{(q)}(z)\longrightarrow E_{\alpha,\beta}(z)
  \qquad(q\to1^-)
  \tag{1.6}
  $$
  locally uniformly on $\mathbb C$ (indeed with the sharp $O(1-q)$ rate
  proved in `smy4yp98g` m3).

### 1.3 Standard classical facts used

- Stirling's formula, giving that $E_{\alpha,\beta}$ is entire of order
  $1/\alpha$ for $\alpha>0$. (Only finiteness of the order and the value
  $2/3<1$ for $\alpha=3/2$ are used.)
- Hadamard factorization for entire functions of order $<1$: an entire
  $F$ of order $<1$ with $F(0)=1$ and zeros $\rho_k\ne0$ satisfies
  $\sum_k|\rho_k|^{-1}<\infty$ and
  $F(z)=\prod_k(1-z/\rho_k)$ (zeros counted with multiplicity).
- Rouché's theorem, in the form: if $f_n\to f$ locally uniformly on an open
  set containing a closed disk $\overline D$ and $f$ has no zeros on
  $\partial D$, then for all large $n$, $f_n$ and $f$ have the same number of
  zeros in $D$ counted with multiplicity.

---

## 2. Main results

### Theorem 2.1 (classical determinant has a non-real zero)

Let
$$
\Phi(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\frac32n+2)}.
\tag{2.1}
$$
Then:

1. $\Phi$ is entire of order $<1$ (in fact order $2/3$), and has infinitely
   many distinct zeros.
2. $\Phi(x)>0$ for every real $x\ge0$; in particular $\Phi$ has no
   non-negative real zero.
3. $\Phi$ has at least one non-real zero. More precisely, if all zeros of
   $\Phi$ were real, then all would be negative and one would have
   $[z^4]\log\Phi(z)\le0$; however
   $$
   [z^4]\log\Phi(z)
   =\frac{1336}{155925\,\pi}
    -\frac{1024}{50625\,\pi^2}
    -\frac{3}{4480}
   =8.267038\ldots\times10^{-6}>0.
   \tag{2.2}
   $$
   The sign in (2.2) is proved exactly from $3.14<\pi<3.142$ and rational
   arithmetic.

### Theorem 2.2 ($q\to1^-$ spectral limit and non-real Dirichlet eigenvalues)

Set $\alpha=3/2$ and $\beta=2$. For $0<q<1$ put
$$
\Phi_q(z):=E_{3/2,2}^{(q)}(z)=\sum_{n=0}^\infty
\frac{z^n}{\Gamma_q(\frac32n+2)},\qquad R_q=(1-q)^{-3/2},
\tag{2.3}
$$
and let
$$
Z:=\{z\in\mathbb C:\Phi(z)=0\},\qquad
Z_q:=\{z\in\mathbb C:\Phi_q(z)=0,\ |z|<R_q\}.
\tag{2.4}
$$
Then:

1. **Local convergence of zero sets.** Let $D(a,r)$ be an open disk whose
   boundary circle meets no point of $Z$. Then for all $q$ sufficiently close
   to $1$ (so that $\overline{D(a,r)}\subset\{|\mu|<R_q\}$), the number of
   zeros of $\Phi_q$ in $D(a,r)$ counted with multiplicity equals the number
   of zeros of $\Phi$ in $D(a,r)$ counted with multiplicity.
2. **Cardinality diverges.** For every $M\in\mathbb N$ there exists
   $q_M\in(0,1)$ such that for every $q\in(q_M,1)$,
   $\#Z_q\ge M$. Each point $\mu\in Z_q$ is an eigenvalue of (0.1), with
   one-dimensional eigenspace spanned by
   $x\Phi_q(\mu x^{3/2})\in\mathcal S_{3/2}$ (archived (A2)); moreover, by
   the archived zero-free disk $|\mu|<\Gamma_q(7/2)$, every $\mu\in Z_q$
   satisfies $|\mu|\ge\Gamma_q(7/2)$, so these eigenvalues lie outside the
   open zero-free disk.
3. **Non-real spectrum.** There exists $q_*\in(0,1)$ such that for every
   $q\in(q_*,1)$ the set $Z_q$ contains a non-real point $\mu_q$ with
   $\operatorname{Im}\mu_q\ne0$, and the corresponding eigenfunction
   $x\Phi_q(\mu_qx^{3/2})$ belongs to $\mathcal S_{3/2}$. Hence the
   Dirichlet spectrum of the order-$3/2$ Caputo $q$-Sturm–Liouville problem
   in $\mathcal S_{3/2}$ is not real for $q$ sufficiently close to $1$.

**Remark 2.3.** Part 1 says in particular that for every $R>0$, the zeros of
$\Phi_q$ in $|\mu|\le R$ converge to the zeros of $\Phi$ in $|\mu|\le R$
(counting multiplicity). Part 2 shows that the number of $q$-eigenvalues
diverges as $q\to1^-$. Part 3 is the sharp answer to the reality question
left open in `smy57ytle` m6: already one non-real zero of $\Phi$ transfers to
a non-real $q$-eigenvalue for all $q$ close to $1$.

---

## 3. Proofs

### 3.1 Order of $\Phi$

For $n\ge1$, Stirling's formula gives a constant $C>0$ such that
$$
\Gamma\!\left(\frac32n+2\right)\ge n^{\frac32n}e^{-Cn}.
\tag{3.1}
$$
Fix $\varepsilon>0$ and let $|z|=r$ be large. Split the defining series of
$\Phi$ at $N=\lfloor r^{3/4}\rfloor$.

For $n\le N$,
$$
\left|\frac{z^n}{\Gamma(\frac32n+2)}\right|
\le (re^C)^n,
$$
so the sum over $n\le N$ is at most
$(N+1)(re^C)^N\le \exp(C_1r^{3/4}\log r)$.

For $n>N$, using $\log n>\frac34\log r$ and (3.1),
$$
\log\left|\frac{z^n}{\Gamma(\frac32n+2)}\right|
\le n(\log r+C)-\frac32n\log n
\le n\left(C-\frac18\log r\right).
$$
For $r$ large enough the right side is $\le -n\log r$, and the tail series
is bounded by $\sum_{n>N}r^{-n}\le1$. Hence for every $\varepsilon>0$ there
is $C_\varepsilon$ with
$$
|\Phi(z)|\le C_\varepsilon e^{|z|^{3/4+\varepsilon}}.
\tag{3.2}
$$
Thus $\Phi$ is entire of order at most $3/4<1$ (the exact order is $2/3$ by
Stirling, but only $<1$ is needed). Since $\Phi$ is not a polynomial,
Hadamard factorization for order $<1$ implies that $\Phi$ has infinitely many
zeros (counting multiplicity), hence infinitely many distinct zeros. Indeed,
if there were only finitely many zeros, Hadamard factorization of order $<1$
would give $\Phi=e^{g}P$ with $P$ a polynomial and $g$ entire; order $<1$
forces $g$ to be constant (a nonconstant polynomial $g$ makes $e^g$ of order
$\deg g\ge1$, and a transcendental $g$ makes $e^g$ of infinite order), so
$\Phi$ would be a polynomial, a contradiction. ∎

### 3.2 Log-coefficient obstruction to real zeros

We isolate the elementary criterion used for $\Phi$.

**Lemma 3.1.** Let $F(z)=\sum_{n\ge0}a_nz^n$ be entire of order $<1$ with
$a_0=1$ and $a_n>0$ for all $n\ge1$. Let
$$
\log F(z)=\sum_{m\ge1}\ell_m z^m
\tag{3.3}
$$
for $|z|$ small. If all zeros of $F$ are real, then
$$
(-1)^{m+1}\ell_m\ge0\qquad\text{for all }m\ge1.
\tag{3.4}
$$
In particular, if $\ell_4>0$, then $F$ has a non-real zero.

*Proof.* Since $a_n>0$, $F(x)>0$ for every real $x\ge0$: indeed
$F(0)=1$ and $F(x)\ge1+a_1x>1$ for $x>0$. Thus $F$ has no non-negative real
zeros. If all zeros of $F$ are real, they are all negative. Write them, with
multiplicity, as $-t_k$ with $t_k>0$. Because $F$ has order $<1$ and
$F(0)=1$, Hadamard factorization gives
$$
F(z)=\prod_{k}\left(1+\frac{z}{t_k}\right),
\qquad
\sum_k\frac1{t_k}<\infty.
\tag{3.5}
$$
For $|z|<t_1$ (if there is a smallest zero; otherwise use absolute
convergence of $\sum1/t_k$ and uniform convergence on compact sets),
$$
\log F(z)=\sum_k\log\left(1+\frac{z}{t_k}\right)
=\sum_{m=1}^{\infty}\frac{(-1)^{m+1}}{m}
\left(\sum_k t_k^{-m}\right)z^m.
\tag{3.6}
$$
Hence $\ell_m=(-1)^{m+1}m^{-1}\sum_kt_k^{-m}$, which gives (3.4). For $m=4$
this gives $\ell_4=-\frac14\sum_kt_k^{-4}\le0$; so $\ell_4>0$ is impossible if
all zeros are real. ∎

### 3.3 Exact computation of $\ell_4$ for $\Phi$

Write $\Phi(z)=1+c_1z+c_2z^2+c_3z^3+c_4z^4+O(z^5)$. From
$\Gamma(\frac32n+2)$ at $n=1,2,3,4$,
$$
\Gamma(7/2)=\frac{15}{8}\sqrt\pi,\quad
\Gamma(5)=24,\quad
\Gamma(13/2)=\frac{10395}{64}\sqrt\pi,\quad
\Gamma(8)=5040,
$$
hence
$$
c_1=\frac{8}{15\sqrt\pi},\qquad
c_2=\frac{1}{24},\qquad
c_3=\frac{64}{10395\sqrt\pi},\qquad
c_4=\frac{1}{5040}.
\tag{3.7}
$$
Since $\log(1+u)=u-\frac{u^2}{2}+\frac{u^3}{3}-\frac{u^4}{4}+O(u^5)$,
the coefficient of $z^4$ in $\log\Phi(z)$ is
$$
\ell_4=c_4-c_1c_3-\frac{c_2^2}{2}+c_1^2c_2-\frac{c_1^4}{4}.
\tag{3.8}
$$
Using (3.7):
$$
c_1c_3=\frac{512}{155925\,\pi},\qquad
\frac{c_2^2}{2}=\frac{1}{1152},\qquad
c_1^2c_2=\frac{8}{675\,\pi},\qquad
\frac{c_1^4}{4}=\frac{1024}{50625\,\pi^2}.
$$
Therefore
$$
\ell_4
=\frac{1}{5040}-\frac{1}{1152}
+\left(\frac{8}{675}-\frac{512}{155925}\right)\frac1\pi
-\frac{1024}{50625\pi^2}
=-\frac{3}{4480}+\frac{1336}{155925\pi}
-\frac{1024}{50625\pi^2}.
\tag{3.9}
$$
Let
$$
A=\frac{1336}{155925},\qquad B=\frac{1024}{50625},\qquad C=\frac{3}{4480},
\qquad Q(x)=Ax-B-Cx^2.
\tag{3.10}
$$
Then $\ell_4=Q(\pi)/\pi^2$. Since $C>0$, $Q$ is concave, so on the interval
$[3.14,3.142]$ its minimum is attained at an endpoint. Exact rational
arithmetic gives
$$
Q(3.14)=\frac{27589}{369600000}>0,\qquad
Q(3.142)=\frac{83195207}{997920000000}>0.
\tag{3.11}
$$
Since $3.14<\pi<3.142$, we conclude $Q(\pi)>0$, hence $\ell_4>0$. ∎

### 3.4 Proof of Theorem 2.1

Part 1 is §3.1. Part 2 is immediate from the positive coefficients:
$\Phi(x)=1+\sum_{n\ge1}c_nx^n>0$ for $x\ge0$. Part 3 follows from Lemma 3.1
and the computed inequality $\ell_4>0$ in §3.3: if all zeros of $\Phi$ were
real, Lemma 3.1 would give $\ell_4\le0$, contradiction. Thus at least one
zero has nonzero imaginary part. ∎

### 3.5 Rouché–Hurwitz transfer lemma

**Lemma 3.2.** Let $\Phi$ be entire and not identically zero, and let
$\Phi_q$ be holomorphic on $|z|<R_q$ with $R_q\to\infty$ and
$\Phi_q\to\Phi$ locally uniformly on $\mathbb C$ as $q\to1^-$.

1. If $\overline{D(a,r)}\subset\mathbb C$ is a closed disk whose boundary
   circle contains no zero of $\Phi$, then for all $q$ sufficiently close to
   $1$,
   $$
   \#\{z\in D(a,r):\Phi_q(z)=0\}=\#\{z\in D(a,r):\Phi(z)=0\},
   $$
   where multiplicities are counted.
2. If $z_0$ is a zero of $\Phi$, then for every $\varepsilon>0$ small enough
   such that $\partial D(z_0,\varepsilon)$ contains no zero of $\Phi$, and
   for all $q$ sufficiently close to $1$, the disk $D(z_0,\varepsilon)$
   contains at least one zero of $\Phi_q$ (indeed as many as the multiplicity
   of $z_0$).
3. If $z_0$ is a non-real zero of $\Phi$, then for every $q$ sufficiently
   close to $1$, $\Phi_q$ has a non-real zero in every sufficiently small
   disk $D(z_0,\varepsilon)$ with $\varepsilon<|\operatorname{Im}z_0|/2$ and
   no zeros of $\Phi$ on its boundary.

*Proof.* For (1), the boundary circle $\partial D(a,r)$ is compact and
$|\Phi|$ is continuous and positive there, so
$m:=\min_{\partial D(a,r)}|\Phi|>0$. Local uniform convergence gives
$\sup_{\partial D(a,r)}|\Phi_q-\Phi|<m$ for $q$ close to $1$, and Rouché's
theorem yields equality of zero counts. Part (2) is the special case of a
disk around a single zero; the equality of counts with the multiplicity of
$z_0$ follows from (1) applied to $D(z_0,\varepsilon)$ (which contains only
the zero $z_0$ of $\Phi$ if $\varepsilon$ is small). Part (3) follows from
(2) with $2\varepsilon<|\operatorname{Im}z_0|$: the disk
$D(z_0,\varepsilon)$ is disjoint from $\mathbb R$, so every zero in it is
non-real. ∎

### 3.6 Proof of Theorem 2.2

Fix $\alpha=3/2$, $\beta=2$. By archived (A1), $\Phi_q$ is holomorphic in
$|z|<R_q=(1-q)^{-3/2}$ and $R_q\to\infty$ as $q\to1^-$. By archived (A3),
$\Phi_q\to\Phi$ locally uniformly on $\mathbb C$.

**Part 1.** Let $D(a,r)$ be an open disk with
$\partial D(a,r)\cap Z=\varnothing$. Choose $R>|a|+r$. For $q$ close to $1$,
$R<R_q$, so $\overline{D(a,r)}\subset\{|\mu|<R_q\}$; in particular $\Phi_q$
is holomorphic on a neighborhood of $\overline{D(a,r)}$. Lemma 3.2(1) gives
equality of zero counts for all $q$ sufficiently close to $1$.

**Part 2.** By Theorem 2.1(1), $Z$ is infinite and hence has infinitely many
distinct elements. Given $M$, choose distinct points
$z_1,\dots,z_M\in Z$ and pairwise disjoint small disks
$D_j=D(z_j,\varepsilon_j)$ such that $\partial D_j\cap Z=\varnothing$. For
each $j$, Lemma 3.2(2) gives $q_j\in(0,1)$ such that $\Phi_q$ has at least
one zero in $D_j$ for all $q\in(q_j,1)$. Let
$q_M=\max\{q_1,\dots,q_M,q_{\mathrm{rad}}\}$, where $q_{\mathrm{rad}}$ is
chosen so that $R_q>\max_{j,\ |z|\le |z_j|+\varepsilon_j}|z|$ for all
$q\in(q_{\mathrm{rad}},1)$ (possible because $R_q\to\infty$). Then for
$q\in(q_M,1)$ the $M$ disks $D_j$ lie inside $|z|<R_q$ and each contains a
zero of $\Phi_q$; the zeros are distinct because the disks are disjoint.
Thus $\#Z_q\ge M$. By archived (A2), each $\mu\in Z_q$ is an eigenvalue of
(0.1) with eigenfunction $x\Phi_q(\mu x^{3/2})\in\mathcal S_{3/2}$; the
eigenspace is one-dimensional.

**Part 3.** By Theorem 2.1(3), choose a zero $z_0\in Z$ with
$\operatorname{Im}z_0\ne0$. Choose $\varepsilon>0$ with
$2\varepsilon<|\operatorname{Im}z_0|$ and
$\partial D(z_0,\varepsilon)\cap Z=\varnothing$. By Lemma 3.2(3), for all
$q$ sufficiently close to $1$ there is $\mu_q\in D(z_0,\varepsilon)$ with
$\Phi_q(\mu_q)=0$. Since $D(z_0,\varepsilon)\cap\mathbb R=\varnothing$, we
have $\operatorname{Im}\mu_q\ne0$. Shrinking $q$ toward $1$, we may also
ensure $|\mu_q|<R_q$ (indeed $D(z_0,\varepsilon)\subset\{|\mu|<R_q\}$ for
$q$ close to $1$), so $\mu_q\in Z_q$. Archived (A2) then produces the nonzero
eigenfunction $x\Phi_q(\mu_q x^{3/2})\in\mathcal S_{3/2}$. This proves part
3. ∎

---

## 4. Deterministic verification

`verify.py` is deterministic and uses exact rational arithmetic for the sign
proof plus `mpmath` at 70 decimal digits for the analytic checks. It verifies:

1. **Exact $\ell_4$ computation and positivity.** The coefficients
   $c_1,\dots,c_4$ are encoded as exact rational multiples of
   $\pi^{-k/2}$, (3.8) is combined exactly to
   $$
   \ell_4=\frac{1336}{155925\pi}-\frac{1024}{50625\pi^2}-\frac{3}{4480},
   $$
   and the exact positives
   $Q(3.14)=27589/369600000$ and
   $Q(3.142)=83195207/997920000000$ are checked with `fractions.Fraction`.
   (Together with $3.14<\pi<3.142$ and concavity of $Q$, this proves
   $\ell_4>0$.)
2. **Numerical cross-checks of the log coefficients.** The recursion from
   $\Phi'/\Phi$ reproduces $\ell_4$ to more than 50 digits and
   $\log\Phi(0.1)$ agrees with the truncated log series to $10^{-41}$.
3. **Numerical classical non-real zero.** Newton iteration from a fixed seed
   converges to
   $$
   \rho=-11.1466675879636974667419166345
        +6.12228355802742439664385144027\,i,
   $$
   with $|E_{3/2,2}(\rho)|<10^{-70}$, $\operatorname{Im}\rho>1$, and the
   argument principle gives winding number $0$ on $|z|=10$ and $1$ on
   $|z-\rho|=2$.
4. **$q\to1^-$ convergence of the near-$\rho$ zeros.** For
   $q=0.9,0.95,0.99$, Newton iteration gives zeros $\mu_q$ of
   $E_{3/2,2}^{(q)}$ with
   $$
   |\mu_{0.9}-\rho|\approx3.08349,\quad
   |\mu_{0.95}-\rho|\approx1.48941,\quad
   |\mu_{0.99}-\rho|\approx0.290934,
   $$
   all within their radii $R_q$ and with $|\mu_q|>|\operatorname{Im}\mu_q|>1$.
   The direct determinant error at $1+0.5i$ decreases from
   $5.4\times10^{-2}$ at $q=0.9$ to $4.9\times10^{-3}$ at $q=0.99$.
5. **Eigenfunction check.** At $q=0.95$, the coefficients
   $d_n=\mu_q^n/\Gamma_q(\frac32n+2)$ of
   $xE_{3/2,2}^{(q)}(\mu_qx^{3/2})$ satisfy
   $|y(1)|<10^{-69}$ and the Caputo equation
   ${}^{C}D_q^{3/2}y-\mu_qy$ at $x=0.5$ has residual $<10^{-69}$.

The saved output ends with `ALL CHECKS PASSED`.

---

## 5. Scope and limitations

- **Order and boundary condition.** Only the order $\alpha=3/2$ and the
  Dirichlet condition $y(1)=0$ in the space $\mathcal S_{3/2}$ are treated.
  No statement is made for other orders, other boundary conditions, or
  functions outside $\mathcal S_{3/2}$.
- **Quantitative threshold.** Theorem 2.2(3) asserts the existence of some
  $q_*\in(0,1)$; it does not give an explicit numerical value of $q_*$.
  The computations at $q=0.9,0.95,0.99$ are illustrations, not part of the
  proof of existence for a specific $q$.
- **Classical zeros.** We prove that $\Phi$ has at least one non-real zero
  and infinitely many zeros, but do not classify all zeros or prove that all
  zeros of $\Phi$ are non-real.
- **Self-adjointness.** The conclusion is that the Dirichlet spectrum in the
  sense of archived (A2) is not real. No claim is made about self-adjoint
  realizations in other function spaces.
- **No re-proof.** All archived definitions and theorems (A1)–(A3) are taken
  as black boxes; the only new analytic ingredients are the log-coefficient
  obstruction, the exact sign computation (3.9)–(3.11), and the Rouché
  transfer argument.
- **Priority.** No literature-priority claim is made.

---

## 6. Relation to archived work

- **Volume I (`smy4v4gqj`, member `m3`).** Supplies the definitions of
  $\Gamma_q$, $D_q$, $I_q^\alpha$, ${}^{C}D_q^\alpha$, $E_{\alpha,\beta}^{(q)}$
  and the monomial actions (1.2)–(1.3). It left fractional
  $q$-Sturm–Liouville/Mittag–Leffler boundary-value problems open.
- **Volume II (`smy4wuytj`, member `m3`).** Supplies the local uniform
  convergence $E_{\alpha,\beta}^{(q)}\to E_{\alpha,\beta}$ (Theorem 6.2),
  used as (A3). It did not treat spectral consequences.
- **Volume III (`smy4yp98g`, member `m3`).** Supplies the radius statement
  (Lemma 3) and stronger $q\to1^-$ asymptotics (Theorem 3); we only use the
  qualitative local uniform convergence.
- **Volume IV (`smy57ytle`, member `m6`).** Supplies the fractional
  $q$-Sturm–Liouville Dirichlet problem (0.1), the determinant (0.3), the
  zero-free disk, the meromorphic continuation, and the exact spectral
  characterization (Theorem 2.2) used as (A2). Its §5 explicitly states that
  zeros outside the zero-free disk, reality of the spectrum, and the
  $q\to1^-$ limit are left unclaimed; Theorems 2.1–2.2 above settle the
  reality question negatively and the $q\to1^-$ spectral question for
  $\alpha=3/2$.
