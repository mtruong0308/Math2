# Hadamard–Sobolev regularity of zeta kernels and annihilator zero-free thresholds in the Hardy–Beurling–Nyman space

## Abstract

We prove one narrow theorem completing the Sobolev endpoint picture of Part VIII of *Riemann Hypothesis Findings* (the accepted report of archive member `smy3fiw8o/m6`).  For every complex $s$ with $\sigma=\Re s>\frac12$ we define an explicit *zeta kernel* $\kappa_s\in H^2(\mathbb D)$ and prove the exact identity
$$
\langle h_k,\kappa_s\rangle_{H^2}
   =\frac{\zeta(s)}{s}\bigl(1-k^{\,1-s}\bigr)
   =-\frac{\zeta(s)}{s}\bigl(k^{\,1-s}-1\bigr),
   \qquad k\ge2,
$$
directly by Abel summation and analytic continuation.  We then determine its exact Hadamard–Sobolev order: for $s\ne1$,
$$
\kappa_s\in H^{2,\alpha}
\quad\Longleftrightarrow\quad
0\le \alpha<\Re s-\tfrac12,
$$
and at the critical order $\alpha=\Re s-\frac12$ the partial sums have the exact logarithmic divergence
$$
\sum_{n=0}^{N}(n+1)^{2\alpha}\bigl|\widehat{\kappa_s}(n)\bigr|^2
   =\frac{|s-1|^2}{|s|^2}\log N+O_s(1)
   \qquad(N\to\infty).
$$
Consequently every zero $\rho$ of $\zeta$ with $\frac12<\Re\rho<1$ produces an explicit nonzero orthogonal obstruction $\kappa_\rho\in N^\perp$ whose Sobolev regularity index is exactly $\Re\rho-\frac12$.  Equivalently, for every $0<\alpha<\frac12$,
$$
N^\perp\cap H^{2,\alpha}=\{0\}
\quad\Longrightarrow\quad
\zeta(s)\ne0\ \text{ for all }\Re s>\frac12+\alpha .
$$
This gives the weighted-Sobolev annihilator translation beyond the unconditional threshold $\alpha>\frac12$ proved in the archived Part VIII report.  No proof or assumption of RH is involved: RH occurs only through the classical equivalence “$N$ dense in $H^2$ $\Longleftrightarrow$ RH”.  The critical endpoint $N^\perp\cap H^{2,1/2}$ itself is not claimed to be settled here.

---

## 1. Setting and prior inputs

Let $\mathbb D=\{z\in\mathbb C:|z|<1\}$ and let
$$
H^2(\mathbb D)=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\ \|f\|_2^2=\sum_{n\ge0}|a_n|^2<\infty\Bigr\},
\qquad
\langle f,g\rangle=\sum_{n\ge0}a_n\overline{b_n}.
$$
For real $\alpha\ge0$ put
$$
H^{2,\alpha}
   :=\Bigl\{f(z)=\sum_{n\ge0}a_nz^n:\ 
     \|f\|_{H^{2,\alpha}}^2:=\sum_{n\ge0}(n+1)^{2\alpha}|a_n|^2<\infty\Bigr\},
\tag{1.1}
$$
so $H^{2,0}=H^2$.  For $k\ge2$ let
$$
h_k(z)=\frac{1}{1-z}\log\!\left(\frac{1+z+\cdots+z^{k-1}}{k}\right)
      =\frac{1}{1-z}\log\!\left(\frac{1-z^k}{k(1-z)}\right),
\qquad
N:=\operatorname{span}_{\mathbb C}\{h_k:k\ge2\}.
\tag{1.2}
$$
We use the following facts from the archived Part VIII report (`smy3fiw8o/m6`) and its classical sources; they are quoted, not reproved as new results.

* **(P1)** With $H_n=\sum_{j=1}^n\frac1j$ and $H_0=0$, the Taylor coefficients of $h_k$ are
  $$
  h_k(z)=\sum_{n=0}^\infty c_n(k)z^n,
  \qquad
  c_n(k)=H_n-H_{\lfloor n/k\rfloor}-\log k ,
  \qquad
  c_n(k)=O_k(n^{-1}).
  \tag{1.3}
  $$
  Moreover
  $$
  c_n(k)-c_{n-1}(k)
     =\frac{1-k\,\mathbf 1_{k\mid n}}{n}\quad(n\ge1),
  \qquad
  c_0(k)=-\log k .
  \tag{1.4}
  $$
* **(P2)** (Beurling–Nyman–Báez-Duarte–Noor; classical.) The Riemann hypothesis is equivalent to the density of $N$ in $H^2(\mathbb D)$, equivalently to $N^\perp=\{0\}$ in $H^2(\mathbb D)$.
* **(P3)** (Archived Theorem 4.2.) Unconditionally,
  $$
  N^\perp\cap H^{2,\alpha}=\{0\}
  \qquad\text{for every }\alpha>\frac12 .
  \tag{1.5}
  $$

We do not re-prove (P1)–(P3).  The new object is the following explicit family.

### Definition (Zeta kernels)

For $s\in\mathbb C$ with $\sigma=\Re s>\frac12$ and $s\ne0$, set
$$
\phi_0(s):=-\frac1s,
\qquad
\phi_n(s):=\frac{n^{1-s}-(n+1)^{1-s}}{s}
   =\frac{s-1}{s}\int_n^{n+1}t^{-s}\,dt
   \qquad(n\ge1),
\tag{1.6}
$$
and define the holomorphic function
$$
\kappa_s(z):=\sum_{n=0}^{\infty}\overline{\phi_n(s)}\,z^n .
\tag{1.7}
$$
(For $\frac12<\Re s<1$ one has the unified expression $\overline{\phi_n(s)}
=(n^{1-\bar s}-(n+1)^{1-\bar s})/\bar s$ for all $n\ge0$ with $0^{1-\bar s}=0$.)

---

## 2. Main theorem

**Theorem 2.1.** Let $s\in\mathbb C$ with $\sigma=\Re s>\frac12$ and $s\ne0$.

1. **Membership and reproducing identity.** The series (1.7) defines an element $\kappa_s\in H^2(\mathbb D)$, and for every integer $k\ge2$,
   $$
   \langle h_k,\kappa_s\rangle_{H^2}
      =\frac{\zeta(s)}{s}\bigl(1-k^{\,1-s}\bigr)
      =-\frac{\zeta(s)}{s}\bigl(k^{\,1-s}-1\bigr).
   \tag{2.1}
   $$
   Here the left pairing converges absolutely.
2. **Exact Hadamard–Sobolev order.** Assume in addition that $s\ne1$. For every real $\alpha\ge0$,
   $$
   \kappa_s\in H^{2,\alpha}
   \quad\Longleftrightarrow\quad
   \alpha<\sigma-\frac12 .
   \tag{2.2}
   $$
   At the critical exponent $\alpha=\sigma-\frac12$ one has, as $N\to\infty$,
   $$
   \sum_{n=0}^{N}(n+1)^{2(\sigma-1/2)}
      \bigl|\widehat{\kappa_s}(n)\bigr|^2
   =\frac{|s-1|^2}{|s|^2}\log N+O_s(1).
   \tag{2.3}
   $$
   For $\alpha>\sigma-\frac12$ the partial sums satisfy
   $$
   \sum_{n=0}^{N}(n+1)^{2\alpha}
      \bigl|\widehat{\kappa_s}(n)\bigr|^2
   \sim
   \frac{|s-1|^2}{|s|^2}\,
   \frac{N^{\,2\alpha-2\sigma+1}}{2\alpha-2\sigma+1}.
   \tag{2.4}
   $$
3. **Zero-generated orthogonal obstructions.** If $\zeta(s)=0$, then $\kappa_s\in N^\perp$.  For a nontrivial zero $\rho$ of $\zeta$ with $\frac12<\Re\rho<1$,
   $$
   0\ne\kappa_\rho\in N^\perp,
   \qquad
   \kappa_\rho\in H^{2,\alpha}\ \ (\alpha<\Re\rho-\tfrac12),
   \qquad
   \kappa_\rho\notin H^{2,\alpha}\ \ (\alpha\ge\Re\rho-\tfrac12).
   \tag{2.5}
   $$
4. (Exceptional point.) At $s=1$, $\kappa_1\equiv-1$ (the coefficients $\phi_n(1)$ vanish for $n\ge1$ and $\phi_0(1)=-1$); it lies in every $H^{2,\alpha}$ and (2.1) remains valid as the removable value $\log k$.

**Corollary 2.2 (Annihilator regularity versus zero-free half-planes).**
For every real $\alpha\in(0,\frac12)$,
$$
N^\perp\cap H^{2,\alpha}=\{0\}
\quad\Longrightarrow\quad
\zeta(s)\ne0\ \text{ whenever }\Re s>\frac12+\alpha .
\tag{2.6}
$$
Equivalently, if $\zeta$ has at least one zero $\rho$ with $\frac12<\Re\rho<1$, then the two exponents
$$
\Lambda:=\sup\{\Re\rho-\tfrac12:\ \zeta(\rho)=0,\ \Re\rho>\tfrac12\},
\qquad
\Theta:=\sup\{\alpha\ge0:\ N^\perp\cap H^{2,\alpha}\ne\{0\}\}
\tag{2.7}
$$
satisfy
$$
0<\Lambda\le\Theta\le\frac12 .
\tag{2.8}
$$
The upper bound $\Theta\le\frac12$ is exactly the archived unconditional theorem (1.5); the lower bound $\Lambda\le\Theta$ is new and comes from the explicit kernels $\kappa_\rho$.

---

## 3. Proofs

### 3.1. Coefficient structure and local analyticity

Let $a_0(k):=-\log k$ and $a_n(k):=(1-k\mathbf 1_{k\mid n})/n$ for $n\ge1$.  Summing (1.4) gives
$$
c_n(k)=\sum_{m=0}^{n}a_m(k),
\qquad
|c_n(k)|\le C_k(1+\log(n+2)),
$$
and, more usefully, from the asymptotic in (P1), $|c_n(k)|\le C_k/(n+1)$ for all $n\ge0$ after enlarging $C_k$ (the finitely many small $n$ are absorbed).

From (1.6),
$$
\phi_n(s)=\frac{s-1}{s}\int_n^{n+1}t^{-s}\,dt,
\qquad
|\phi_n(s)|
 \le \frac{|s-1|}{|s|}\,n^{-\sigma}
 \qquad(n\ge1).
\tag{3.1}
$$
Hence for fixed $k\ge2$ and fixed compact $K\subset\{\Re s>\frac12\}$,
$$
|c_n(k)\phi_n(s)|
 \le \frac{C_k\,C_s}{n^{1+\sigma}}
 \le C_{k,K}\,n^{-1-\sigma_0},
 \qquad \sigma_0:=\min_{s\in K}\Re s>\frac12,
$$
so the series
$$
F_k(s):=\sum_{n=0}^{\infty}c_n(k)\phi_n(s)
\tag{3.2}
$$
converges absolutely and locally uniformly on the half-plane $\Re s>\frac12$.  Thus each $F_k$ is holomorphic there.  Also by (3.1),
$$
\sum_{n=1}^{\infty}|\phi_n(s)|^2
 \le \Bigl(\frac{|s-1|}{|s|}\Bigr)^2\sum_{n=1}^{\infty}n^{-2\sigma}
 <\infty
 \qquad(\sigma>\tfrac12);
\tag{3.3}
$$
the converse threshold will follow from (3.9).  In particular, the coefficient sequence of $\kappa_s$ is in $\ell^2$ for $\sigma>\frac12$, so $\kappa_s\in H^2$ and
$$
\langle h_k,\kappa_s\rangle=\sum_{n=0}^{\infty}c_n(k)\overline{\widehat{\kappa_s}(n)}
 =\sum_{n=0}^{\infty}c_n(k)\phi_n(s)=F_k(s),
\tag{3.4}
$$
the pairing being absolutely convergent by (3.1).

### 3.2. Proof of the reproducing identity (2.1)

For $\sigma=\Re s>1$ the sums below are absolutely convergent.  Since $c_n(k)=\sum_{m=0}^{n}a_m(k)$, and since
$$
\sum_{n=m}^{\infty}\phi_n(s)=
\begin{cases}
\dfrac{m^{1-s}}{s},&m\ge1,\\[2mm]
0,&m=0,
\end{cases}
\qquad(\sigma>1),
\tag{3.5}
$$
(the $m\ge1$ case telescopes and the $m=0$ case is $-1/s+1/s$), we obtain
$$
\begin{aligned}
F_k(s)
 &=\sum_{n=0}^{\infty}c_n(k)\phi_n(s)
   =\sum_{m=0}^{\infty}a_m(k)\sum_{n=m}^{\infty}\phi_n(s)  \\
 &=\sum_{m=1}^{\infty}\frac{1-k\mathbf 1_{k\mid m}}{m}\,\frac{m^{1-s}}{s}
   =\frac1s\sum_{m=1}^{\infty}\bigl(1-k\mathbf 1_{k\mid m}\bigr)m^{-s} \\
 &=\frac1s\Bigl(\zeta(s)-k\sum_{r=1}^{\infty}(kr)^{-s}\Bigr)
   =\frac1s\bigl(\zeta(s)-k^{\,1-s}\zeta(s)\bigr) \\
 &=\frac{\zeta(s)}{s}\bigl(1-k^{\,1-s}\bigr),
 \qquad \sigma>1.
\end{aligned}
\tag{3.6}
$$
The right-hand side is holomorphic on $\{\Re s>\frac12\}$: the apparent pole of $\zeta$ at $s=1$ is cancelled because $1-k^{1-s}=O_{k}(s-1)$, and $s=0$ is outside the half-plane.  The left-hand side $F_k(s)$ is holomorphic there by Section 3.1.  By the identity theorem, (3.6) extends to all $\Re s>\frac12$.  This proves (2.1).  The exceptional $s=1$ gives $F_k(1)=\zeta(s)(1-k^{1-s})/s\to\log k$ and the series has only its $n=0$ term $c_0(k)\phi_0(1)=(-\log k)(-1)=\log k$, as asserted in Theorem 2.1(4).

### 3.3. Coefficient bounds and proof of (2.2)–(2.4)

Write $s=\sigma+i\tau$ and, for $n\ge1$,
$$
\int_n^{n+1}t^{-s}\,dt
 =n^{-s}\int_0^1\Bigl(1+\frac{u}{n}\Bigr)^{-s}du .
\tag{3.7}
$$
The upper bound gives, for all $n\ge1$,
$$
\Bigl|\int_0^1\Bigl(1+\frac{u}{n}\Bigr)^{-s}du\Bigr|\le1,
\qquad\text{hence}\qquad
\bigl|\phi_n(s)\bigr|\le\frac{|s-1|}{|s|}\,n^{-\sigma}.
\tag{3.8}
$$
For the lower bound, let $g_n(u)=(1+u/n)^{-s}$.  For $0\le u\le1$,
$$
|g_n'(u)|\le \frac{|s|}{n}\Bigl|1+\frac{u}{n}\Bigr|^{-\sigma-1}
          \le\frac{|s|}{n},
$$
so $|g_n(u)-1|\le |s|/n$.  If $n\ge 2|s|$ then $|g_n(u)-1|\le\frac12$, hence
$|\int_0^1g_n(u)\,du|\ge\frac12$ and therefore
$$
\bigl|\phi_n(s)\bigr|\ge \frac{|s-1|}{2|s|}\,n^{-\sigma}
\qquad(n\ge N_s:=\lceil2|s|\rceil,\ s\ne1).
\tag{3.9}
$$
Combining (3.8)–(3.9) with (3.7),
$$
\bigl|\phi_n(s)\bigr|^2
 =\frac{|s-1|^2}{|s|^2}\,n^{-2\sigma}
  \Bigl|\int_0^1\Bigl(1+\frac{u}{n}\Bigr)^{-s}du\Bigr|^2
 =\frac{|s-1|^2}{|s|^2}\,n^{-2\sigma}
  \Bigl(1+O_s\!\Bigl(\frac1n\Bigr)\Bigr),
\tag{3.10}
$$
where we used $g_n(u)=1+O_s(1/n)$ uniformly in $u\in[0,1]$.  Since
$\widehat{\kappa_s}(n)=\overline{\phi_n(s)}$, we have
$|\widehat{\kappa_s}(n)|=|\phi_n(s)|$.  Thus the tail of the
$H^{2,\alpha}$-norm is comparable to
$\sum_{n\ge N_s}n^{2\alpha-2\sigma}$, which converges exactly when
$2\alpha-2\sigma<-1$, i.e. $\alpha<\sigma-\frac12$.  This proves (2.2).

At $\alpha=\sigma-\frac12$, (3.10) gives
$$
(n+1)^{2\sigma-1}|\phi_n(s)|^2
 =\frac{|s-1|^2}{|s|^2}\,\frac1n
  +O_s\!\Bigl(\frac{1}{n^2}\Bigr),
\tag{3.11}
$$
and summing $n=1,\dots,N$ yields (2.3) (the $n=0$ term is $O_s(1)$).
For $\alpha>\sigma-\frac12$, (3.10) gives
$$
(n+1)^{2\alpha}|\phi_n(s)|^2
 =\frac{|s-1|^2}{|s|^2}\,n^{2\alpha-2\sigma}(1+o(1)),
$$
whose partial sum is asymptotic to (2.4).  This finishes Theorem 2.1(2).

### 3.4. Proof of Theorem 2.1(3) and Corollary 2.2

If $\zeta(s)=0$ with $\Re s>\frac12$, then (2.1) gives
$\langle h_k,\kappa_s\rangle=0$ for every $k\ge2$, i.e. $\kappa_s\in N^\perp$.  Since $\widehat{\kappa_s}(0)=-1/\bar s\ne0$, the kernel is nonzero.  For a nontrivial zero $\rho$ one has $0<\Re\rho<1$; if $\frac12<\Re\rho$ then $\rho\ne1$, and (2.2) gives the exact regularity statement (2.5).

For Corollary 2.2, suppose $N^\perp\cap H^{2,\alpha}=\{0\}$ for some $0<\alpha<\frac12$, and suppose for contradiction that $\zeta(\rho)=0$ with $\beta:=\Re\rho>\frac12+\alpha$.  Then $\rho\ne0,1$, $\rho\in\{\Re s>\frac12\}$, and $\alpha<\beta-\frac12$.  By (2.5), $0\ne\kappa_\rho\in N^\perp\cap H^{2,\alpha}$, a contradiction.  This proves (2.6).

If $\zeta$ has at least one zero with $\Re\rho>\frac12$, then $\Lambda>0$; for every $\alpha<\Lambda$ there is a zero $\rho$ with $\alpha<\Re\rho-\frac12$ and hence $0\ne\kappa_\rho\in N^\perp\cap H^{2,\alpha}$, so $\alpha\le\Theta$.  Taking the supremum gives $\Lambda\le\Theta$.  The upper bound $\Theta\le\frac12$ follows from (1.5): if $\alpha>\frac12$ then $N^\perp\cap H^{2,\alpha}=\{0\}$.  This proves (2.8).

---

## 4. Verification

The deterministic script `verify.py` checks constants and thresholds numerically; its output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.  It verifies:

1. the coefficient recurrence (1.4) and formula (1.3) for $k=2,3,5$;
2. the reproducing identity (2.1) for generic $s$ against high-precision `mpmath.zeta`, and its vanishing at the first nontrivial zeta zero;
3. the exact Sobolev threshold (2.2), including stabilization below the threshold, logarithmic divergence with constant $|s-1|^2/|s|^2$ at the threshold, and divergence above it, for several $s$;
4. nonvanishing of $\kappa_s$ and the exceptional constant at $s=1$.

No numerical check is used as a proof.

---

## 5. Scope, limitations, and what is not claimed

* No proof of RH is given, and no zero-free region stronger than the classical ones is proved unconditionally.  Corollary 2.2 is a one-way implication from an annihilator-regularity hypothesis to a zero-free half-plane.
* The critical endpoint $N^\perp\cap H^{2,1/2}$ is not decided.  The kernels $\kappa_\rho$ have regularity exponents $\Re\rho-\frac12<\frac12$ for every zero in the critical strip, so they do not produce an obstruction in $H^{2,1/2}$.  Likewise the open questions on density of $\mathcal D_H^\alpha N$ under RH and on the converse for $L^\beta N$, $0<\beta<1$, are not addressed here.
* We do not claim that the kernels $\kappa_\rho$ span $N^\perp$, nor that every nonzero obstruction has the form of a combination of zeta kernels; the theorem only exhibits explicit zero-generated obstructions and their exact Sobolev orders.
* The reproducing identity (2.1) for the kernel $\kappa_s$ is proved here from scratch by elementary summation and analytic continuation.  It is consistent with, and may be compared to, the zeta-kernel identity in the independent Hardy-space literature listed in `sources.md`; no literature-priority claim is made.
* The archived unconditional theorem (1.5) is used as an input, not reproved.  The new content is the Sobolev classification (2.2)–(2.4) of the kernels $\kappa_s$ and the annihilator/zero-free corollary (2.6)–(2.8).
