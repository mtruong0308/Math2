# Second-order large-radius asymptotics of Bessel-tempered and untempered fractional heat kernels for every order $s\in(0,1)$

**Member:** m6 (swarm `smy53rnyl`), direction `d3`, target **P5** (archive Part VI, Open Point 1).

**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

**Status.** Complete, self-contained proof of Theorems 1 and 2 below for all
$d\ge 1$, $0<s<1$, $t>0$ and $\lambda\ge0$.  The archived leading tails are
used only as inputs and are recovered as the $k=1$ term.  All subleading
coefficients are explicit, including the resonant case $s=\frac12$.  The
deterministic script `verify.py` reproduces `verify_output.txt`, which ends in
`ALL CHECKS PASSED`.  No literature-priority claim is made.

---

## 0. Setting and statements of the new results

Let $d\ge1$, $0<s<1$, $\lambda\ge0$, $t>0$.  With the Fourier convention
$\hat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx$, let
$p_{\lambda,t}=p_{\lambda,s,t}$ be the fundamental solution of
$$
\partial_tu+L_{\lambda,s}u=0,\qquad
L_{\lambda,s}=(\lambda^2-\Delta)^s-\lambda^{2s},
$$
characterised by
$$
\widehat{p_{\lambda,t}}(\xi)=\exp\!\bigl(-t[(\lambda^2+|\xi|^2)^s-\lambda^{2s}]\bigr).
$$
It is radial; write $p_{\lambda,t}(r)$ for $r=|x|$.

Let $q_t$ be the density of the standard one-sided $s$-stable subordinator,
characterised by $\int_0^\infty e^{-au}q_t(u)\,du=e^{-ta^s}$.  For
$\lambda\ge0$ the archived subordination identity gives
$$
p_{\lambda,t}(r)
 =e^{t\lambda^{2s}}\int_0^\infty (4\pi u)^{-d/2}
   e^{-\frac{r^2}{4u}-\lambda^2u}q_t(u)\,du
 \qquad(\lambda\ge0),
\tag{0.1}
$$
where at $\lambda=0$ the factor $e^{-\lambda^2u}$ is $1$ and
$e^{t\lambda^{2s}}=1$.  Put
$$
c_k=c_k(s,t):=
 \frac{(-1)^{k+1}\Gamma(ks+1)\sin(\pi ks)}{\pi k!}\,t^k
 \qquad(k\ge1).
\tag{0.2}
$$
Pollard's series says $q_t(u)=\sum_{k\ge1}c_k\,u^{-1-ks}$ pointwise, and
$c_1=st/\Gamma(1-s)>0$.

For $\lambda>0$ define the archived leading coefficient
$$
C_{d,s}(\lambda,t):=
 \frac{st}{\Gamma(1-s)}\,
 2^{\,s+(1-d)/2}\pi^{(1-d)/2}\lambda^{\,s+(d-1)/2}e^{t\lambda^{2s}},
\tag{0.3}
$$
and for $\lambda=0$ define
$$
C^{0}_{d,s}(t):=
 \frac{st}{\Gamma(1-s)}\,
 2^{2s}\pi^{-d/2}\Gamma\!\left(\frac d2+s\right).
\tag{0.4}
$$
Finally, set
$$
A_{d,s}(\lambda):=\frac{(d+2s)^2-1}{8\lambda},
\qquad
D_{d}(\lambda,t):=\frac{d(d+2)}{8\lambda}-\frac{\lambda t^2}{2},
\tag{0.5}
$$
and, for $s\ne\frac12$,
$$
B_{d,s}(\lambda,t):=
 -\frac{\Gamma(1-s)}{\Gamma(1-2s)}\,t\,(2\lambda)^s,
\qquad
B^{0}_{d,s}(t):=
 -\frac{\Gamma(1-s)}{\Gamma(1-2s)}\,t\,2^{2s}
 \frac{\Gamma(\frac d2+2s)}{\Gamma(\frac d2+s)} .
\tag{0.6}
$$

### Theorem 1 (Bessel-tempered kernel, $\lambda>0$)

Fix $d\ge1$, $0<s<1$, $\lambda>0$ and $t>0$.  As $r=|x|\to\infty$, the
following expansion holds, uniformly in direction $x/r\in\mathbb S^{d-1}$:

1. If $0<s<\frac12$,
   $$
   p_{\lambda,t}(r)
   =C_{d,s}(\lambda,t)e^{-\lambda r}r^{-\frac{d+1}{2}-s}
    \left[\,1+B_{d,s}(\lambda,t)\,r^{-s}+O(r^{-2s})\,\right].
   \tag{1.1}
   $$
2. If $s=\frac12$,
   $$
   p_{\lambda,t}(r)
   =C_{d,\frac12}(\lambda,t)e^{-\lambda r}r^{-\frac{d+2}{2}}
    \left[\,1+D_{d}(\lambda,t)\,r^{-1}+O(r^{-2})\,\right].
   \tag{1.2}
   $$
3. If $\frac12<s<1$,
   $$
   p_{\lambda,t}(r)
   =C_{d,s}(\lambda,t)e^{-\lambda r}r^{-\frac{d+1}{2}-s}
    \left[\,1+B_{d,s}(\lambda,t)\,r^{-s}
                 +A_{d,s}(\lambda)\,r^{-1}
                 +O(r^{-2s})\,\right].
   \tag{1.3}
   $$
The constants in the $O$-terms depend only on $d,s,t,\lambda$ (and the chosen
branch, not on $r$ or the direction).

### Theorem 2 (Untempered kernel, $\lambda=0$)

Fix $d\ge1$, $0<s<1$ and $t>0$.  As $r=|x|\to\infty$:

1. If $s\ne\frac12$,
   $$
   p_{0,t}(r)
   =C^{0}_{d,s}(t)\,r^{-d-2s}
    \left[\,1+B^{0}_{d,s}(t)\,r^{-2s}+O(r^{-4s})\,\right].
   \tag{2.1}
   $$
2. If $s=\frac12$,
   $$
   p_{0,t}(r)
   =C^{0}_{d,\frac12}(t)\,r^{-d-1}
    \left[\,1-\frac{(d+1)t^2}{2}\,r^{-2}+O(r^{-4})\,\right].
   \tag{2.2}
   $$

**Remarks.**

* The leading coefficients in (1.1)--(1.3) and (2.1)--(2.2) equal the
  archived leading coefficients of Part VI, Theorems 4.2 and 4.3; they arise
  here from the $k=1$ Pollard term.  The new content is the explicit next
  terms, their ordering in $0<s<\frac12$, $s=\frac12$, $\frac12<s<1$, and the
  uniform all-dimensional statement.
* At $s=\frac12$, the naive $k=2$ coefficient vanishes because
  $\sin(2\pi s)=0$; the $r^{-1}$ correction in (1.2) is the sum of the Bessel
  saddle correction $d(d+2)/(8\lambda r)$ and the $k=3$ Pollard term
  $-\lambda t^2/(2r)$.  This is the resonance resolved in Theorem 1(2).
* The $O$-constants are not claimed to be uniform as $\lambda\downarrow0$,
  $t\downarrow0$ or $t\to\infty$; the regimes are pointwise in those
  parameters.

---

## 1. Inputs

### 1.1 Archived inputs (not re-proved here)

* **[A1]** Gaussian-mixture subordination (0.1), positivity and smoothness of
  $p_{\lambda,t}$: archive Part VI (`smy3j7b6h/m2`, Theorem 2.3;
  `results/fractional_pde_findings.tex`, §2).
* **[A2]** Pollard's series and bound
  $0\le q_t(u)\le C_t(1+u)^{-1-s}$: archive Part VI, Lemma 3.1.
* **[A3]** Leading large-$r$ asymptotics with the constants in (0.3)--(0.4):
  archive Part VI, Theorems 4.2 and 4.3.
* **[A4, used only for a consistency check]** Exact general-$d$ kernel at
  $s=\frac12$: report `smy52eqrp/m4`, Theorem 1,
  `results/fractional_pde_findings_iii/swarm_smy52eqrp_m4/report.md`.

### 1.2 Classical facts

* The Gamma reflection and shift identities
  $\Gamma(z+1)=z\Gamma(z)$ and $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$.
* The modified Bessel integral representation and its large-argument
  expansion; the two-term form needed here is proved from the integral
  representation in Lemma 2.2 below.
* Standard dominated convergence, Fubini and elementary Laplace estimates.

Detailed separation of archived versus classical inputs is in `sources.md`.

---

## 2. Auxiliary lemmas

### Lemma 2.1 (Uniform truncation of Pollard's series)

Fix $0<s<1$, $t>0$ and an integer $N\ge1$.  With $c_k$ from (0.2), there is
$C_{N,s,t}<\infty$ such that for every $u\ge1$,
$$
\left|q_t(u)-\sum_{k=1}^{N}c_k\,u^{-1-ks}\right|
 \le C_{N,s,t}\,u^{-1-(N+1)s}.
\tag{2.3}
$$

**Proof.**  Write the Pollard series as
$$
q_t(u)=\frac1u\sum_{k=1}^\infty
 \frac{(-1)^{k+1}\Gamma(ks+1)\sin(\pi ks)}{\pi k!}
 \left(\frac{t}{u^s}\right)^k .
$$
By the classical absolute convergence of this series at the fixed positive
value $t$, we have $\sum_{k\ge1}|a_k|t^k<\infty$, where
$a_k=(-1)^{k+1}\Gamma(ks+1)\sin(\pi ks)/(\pi k!)$.  For $u\ge1$ put
$z=t/u^s\le t$.  Splitting off the first $N$ terms gives
$$
\left|\sum_{k>N}a_kz^k\right|
 \le z^{N+1}\sum_{k>N}|a_k|\,t^{\,k-N-1}
 \le C_N\,u^{-(N+1)s},
$$
where in the last step we used $t^{k-N-1}\le\max(1,t^{-N-1})t^k$; the factor
$1/u$ yields (2.3).  $\square$

### Lemma 2.2 (Two-term modified Bessel asymptotics)

For every fixed real $\nu$ and $z>0$,
$$
K_\nu(z)=\int_0^\infty e^{-z\cosh v}\cosh(\nu v)\,dv .
\tag{2.4}
$$
As $z\to\infty$,
$$
K_\nu(z)
 =\sqrt{\frac{\pi}{2z}}\,e^{-z}
  \left[1+\frac{4\nu^2-1}{8z}+O_\nu(z^{-2})\right].
\tag{2.5}
$$
The $O_\nu$-constant is independent of $z$ for $z\ge1$.

**Proof.**  Identity (2.4) is the standard integral representation of
$K_\nu$ for real index.  Put $w=\sinh(v/2)$, so
$v=2\operatorname{arsinh}w$, $\cosh v=1+2w^2$, and
$dv=2(1+w^2)^{-1/2}\,dw$.  Then
$$
K_\nu(z)=2e^{-z}\int_0^\infty e^{-2zw^2}h_\nu(w)\,dw,
\qquad
h_\nu(w):=\frac{\cosh(2\nu\operatorname{arsinh}w)}{\sqrt{1+w^2}} .
$$
Near $w=0$,
$$
\cosh(2\nu\operatorname{arsinh}w)=1+2\nu^2w^2+O_{\nu}(w^4),
\qquad
(1+w^2)^{-1/2}=1-\frac12w^2+O(w^4),
$$
hence
$$
h_\nu(w)=1+\Bigl(2\nu^2-\frac12\Bigr)w^2+O_\nu(w^4)
\qquad(w\to0).
\tag{2.6}
$$
Also, for all $w\ge0$,
$|h_\nu(w)|\le C_\nu(1+w)^{2|\nu|}$.  Choose a fixed small $\delta>0$.
On $[0,\delta]$, insert (2.6); using
$$
\int_0^\infty e^{-2zw^2}\,dw=\frac12\sqrt{\frac{\pi}{2z}},
\qquad
\int_0^\infty w^2e^{-2zw^2}\,dw=\frac{\sqrt{\pi}}{4(2z)^{3/2}},
\qquad
\int_0^\infty w^4e^{-2zw^2}\,dw=O(z^{-5/2}),
$$
one obtains
$$
2e^{-z}\int_0^\delta e^{-2zw^2}h_\nu(w)\,dw
=e^{-z}\sqrt{\frac{\pi}{2z}}
 \left[1+\frac{2\nu^2-\frac12}{4z}+O_\nu(z^{-2})\right].
$$
Since $(2\nu^2-\frac12)/4=(4\nu^2-1)/8$, this is (2.5).  On
$[\delta,\infty)$ the bound $|h_\nu(w)|\le C_\nu(1+w)^{2|\nu|}$ and
$e^{-2zw^2}\le e^{-z\delta^2}e^{-zw^2}$ show that the contribution is
$O_\nu(e^{-z\delta^2}z^{-M})=O_\nu(z^{-2})$, absorbed in the remainder.
$\square$

### Lemma 2.3 (Exact monomial integrals and their asymptotics)

Let $d\ge1$, $\beta>0$ and $\nu:=\frac d2+\beta$.  Define
$$
J_{\beta,d}(\lambda,r):=
 \int_0^\infty (4\pi u)^{-d/2}u^{-1-\beta}
 e^{-\frac{r^2}{4u}-\lambda^2u}\,du
 \qquad(\lambda\ge0,\ r>0).
\tag{2.7}
$$
Then:

1. For $\lambda>0$,
   $$
   J_{\beta,d}(\lambda,r)
   =2(4\pi)^{-d/2}\left(\frac{2\lambda}{r}\right)^{\nu}
     K_\nu(\lambda r).
   \tag{2.8}
   $$
   Consequently, with
   $$
   D_{\beta,d}(\lambda):=
    2^{\,\beta+(1-d)/2}\pi^{(1-d)/2}
    \lambda^{\,\beta+(d-1)/2},
   \tag{2.9}
   $$
   one has, as $r\to\infty$,
   $$
   J_{\beta,d}(\lambda,r)
   =D_{\beta,d}(\lambda)\,e^{-\lambda r}
     r^{-\frac{d+1}{2}-\beta}
    \left[1+\frac{(d+2\beta)^2-1}{8\lambda r}
               +O_{\beta,d}(r^{-2})\right].
   \tag{2.10}
   $$
2. For $\lambda=0$,
   $$
   J_{\beta,d}(0,r)
   =2^{2\beta}\pi^{-d/2}\Gamma\!\left(\frac d2+\beta\right)
     r^{-d-2\beta}.
   \tag{2.11}
   $$

**Proof.**  For $\lambda>0$, put $y=\lambda^2u$ in (2.7).  Since
$\nu=d/2+\beta$,
$$
J_{\beta,d}(\lambda,r)
=(4\pi)^{-d/2}\lambda^{2\nu}
 \int_0^\infty y^{-\nu-1}
 e^{-y-\frac{(\lambda r)^2}{4y}}\,dy .
$$
The classical Bessel representation
$K_\nu(z)=\frac12(z/2)^\nu\int_0^\infty
y^{-\nu-1}e^{-y-z^2/(4y)}\,dy$ with $z=\lambda r$ gives (2.8):
$$
J_{\beta,d}(\lambda,r)
=2(4\pi)^{-d/2}\lambda^{2\nu}
 \left(\frac{\lambda r}{2}\right)^{-\nu}K_\nu(\lambda r)
=2(4\pi)^{-d/2}\left(\frac{2\lambda}{r}\right)^{\nu}K_\nu(\lambda r).
$$
Inserting Lemma 2.2 with $z=\lambda r$ and
$\nu=d/2+\beta$ yields
$$
J_{\beta,d}(\lambda,r)
=2(4\pi)^{-d/2}\left(\frac{2\lambda}{r}\right)^\nu
 \sqrt{\frac{\pi}{2\lambda r}}\,e^{-\lambda r}
 \left[1+\frac{4\nu^2-1}{8\lambda r}
            +O_\nu(r^{-2})\right],
$$
and simplifying powers gives (2.9)--(2.10), because
$4\nu^2=(d+2\beta)^2$.

For $\lambda=0$, substitute $w=r^2/(4u)$ in (2.7).  Then
$u=r^2/(4w)$ and
$$
u^{-\nu-1}\,du=(r^2/4)^{-\nu}w^{\nu-1}\,dw,
$$
so
$$
J_{\beta,d}(0,r)
=(4\pi)^{-d/2}(r^2/4)^{-\nu}\int_0^\infty e^{-w}w^{\nu-1}\,dw
=2^{2\beta}\pi^{-d/2}\Gamma(\nu)\,r^{-2\nu}.
$$
Since $2\nu=d+2\beta$, this is (2.11).  $\square$

### Lemma 2.4 (Truncated kernel decomposition)

Fix $0<s<1$, $t>0$, $\lambda\ge0$ and an integer $N\ge1$.  There is a
constant $C_{N,d,s,t}<\infty$ such that, as $r\to\infty$,
$$
p_{\lambda,t}(r)
 =e^{t\lambda^{2s}}\left[
   \sum_{k=1}^{N}c_k\,J_{ks,d}(\lambda,r)
   +O_N\!\bigl(J_{(N+1)s,d}(\lambda,r)\bigr)
  \right].
\tag{2.12}
$$
In particular, the $O$-term is an estimate of absolute value; the function
$J_{(N+1)s,d}>0$.

**Proof.**  Start from (0.1).  On $u\ge1$, Lemma 2.1 gives
$q_t(u)=\sum_{k=1}^Nc_ku^{-1-ks}+R_N(u)$ with
$|R_N(u)|\le C_N u^{-1-(N+1)s}$.  Since the remaining kernel factor is
nonnegative,
$$
\left|\int_1^\infty (4\pi u)^{-d/2}
e^{-\frac{r^2}{4u}-\lambda^2u}R_N(u)\,du\right|
\le C_N J_{(N+1)s,d}(\lambda,r).
\tag{2.13}
$$
On $0<u<1$, use the bound $q_t(u)\le C_t$ from **[A2]**, together with
$|u^{-1-ks}|\le u^{-1-Ns}$ for $1\le k\le N$ (since $u<1$ and
$ks\le Ns$).  For any fixed $a>0$ and $\lambda\ge0$,
$$
\int_0^1 u^{-a}e^{-\frac{r^2}{4u}-\lambda^2u}\,du
\le \int_0^1 u^{-a}e^{-\frac{r^2}{4u}}\,du
=O_{a}(e^{-r^2/8}r^{M_a})
\qquad(r\to\infty),
\tag{2.14}
$$
after the substitution $v=r^2/(8u)$ (with a polynomial factor).  The same
estimate controls the difference between the $u\ge1$ integral of each
monomial and its full integral $J_{ks,d}$ over $(0,\infty)$.  Because
$J_{(N+1)s,d}(\lambda,r)$ has at worst the factor $e^{-\lambda r}$ (for
$\lambda>0$) or a negative power of $r$ (for $\lambda=0$), while
$e^{-r^2/8}r^{M}$ is super-polynomially and super-exponentially smaller,
all $0<u<1$ contributions are absorbed into
$O_N(J_{(N+1)s,d}(\lambda,r))$.  This proves (2.12).  $\square$

---

## 3. Proof of Theorems 1 and 2

### 3.1 Elementary coefficient identities

From (0.2),
$$
c_1=\frac{\Gamma(s+1)\sin(\pi s)}{\pi}\,t
    =\frac{s\,t}{\Gamma(1-s)},
\tag{3.1}
$$
using $\Gamma(1+s)=s\Gamma(s)$ and
$\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)$.  Also
$$
\frac{c_2}{c_1}
=-\frac{\Gamma(2s+1)\sin(2\pi s)t}{2\pi s}\Gamma(1-s)
=-\frac{\Gamma(1-s)}{\Gamma(1-2s)}\,t,
\qquad s\ne\frac12,
\tag{3.2}
$$
where $\Gamma(2s+1)=2s\Gamma(2s)$ and
$\Gamma(2s)\Gamma(1-2s)=\pi/\sin(2\pi s)$ were used.  At $s=\frac12$,
$\sin(\pi)=0$ so $c_2=0$.  Moreover, at $s=\frac12$,
$$
c_3
=\frac{\Gamma(5/2)\sin(3\pi/2)t^3}{6\pi}
=-\frac{t^3}{8\sqrt\pi},
\qquad
c_1=\frac{t}{2\sqrt\pi},
\qquad
\frac{c_3}{c_1}=-\frac{t^2}{4}.
\tag{3.3}
$$

### 3.2 Proof of Theorem 1 ($\lambda>0$)

Use Lemma 2.4 with $N=5$.  Let $J_\beta:=J_{\beta,d}(\lambda,r)$.
From (2.10),
$$
\frac{J_{ks}}{J_s}
=(2\lambda)^{(k-1)s}r^{-(k-1)s}
 \left[1+O_{d,s,k}(r^{-1})\right]\quad(k\ge2),
\tag{3.4}
$$
while for $k=1$,
$$
\frac{J_s}{D_{s,d}(\lambda)e^{-\lambda r}
 r^{-\frac{d+1}{2}-s}}
=1+\frac{(d+2s)^2-1}{8\lambda r}+O(r^{-2})
=1+A_{d,s}(\lambda)r^{-1}+O(r^{-2}).
\tag{3.5}
$$
The $k=1$ contribution $e^{t\lambda^{2s}}c_1J_s$ has leading coefficient
$e^{t\lambda^{2s}}c_1D_{s,d}(\lambda)=C_{d,s}(\lambda,t)$ by (3.1) and
(2.9), the archived coefficient (0.3).

Now split according to $s$.

**Case $0<s<\frac12$.**  The $k=2$ term is
$$
\frac{c_2}{c_1}\left(\frac{2\lambda}{r}\right)^s[1+O(r^{-1})]
=B_{d,s}(\lambda,t)r^{-s}+O(r^{-s-1}),
\tag{3.6}
$$
by (3.2).  Every term with $k\ge3$ has relative order
$r^{-(k-1)s}=O(r^{-2s})$; the remainder $k\ge6$ in (2.12) is even smaller.
Furthermore, the terms $O(r^{-1})$ in (3.5) and $O(r^{-s-1})$ in (3.6)
satisfy $1>2s$ and $s+1>2s$, respectively, hence are $O(r^{-2s})$.
Combining gives (1.1).

**Case $s=\frac12$.**  Here $c_2=0$ and $c_4=0$ because
$\sin(k\pi/2)=0$ for even $k$.  The $k=3$ term is, by (3.3) and (3.4),
$$
\frac{c_3}{c_1}(2\lambda)r^{-1}[1+O(r^{-1})]
=-\frac{\lambda t^2}{2}\,r^{-1}+O(r^{-2}).
\tag{3.7}
$$
Adding this to the $k=1$ coefficient
$A_{d,1/2}(\lambda)=[(d+1)^2-1]/(8\lambda)=d(d+2)/(8\lambda)$ gives
$D_d(\lambda,t)$.  The $k=5$ term and the $O(r^{-2})$ remainders are
$O(r^{-2})$, while $k=6$ and higher in (2.12) are $O(r^{-5/2})$.  Thus
(1.2) follows.

**Case $\frac12<s<1$.**  As above, the $k=2$ term is
$B_{d,s}(\lambda,t)r^{-s}+O(r^{-s-1})$.  The $k=1$ term contributes
$A_{d,s}(\lambda)r^{-1}+O(r^{-2})$.  We keep both.  Every $k\ge3$ term is
$O(r^{-2s})$; the two remainder terms $O(r^{-2})$ and $O(r^{-s-1})$ are
also $O(r^{-2s})$, because $s<1$ gives $2>2s$ and $s+1>2s$.  The $k\ge6$
remainder is smaller.  This proves (1.3).  $\square$

### 3.3 Proof of Theorem 2 ($\lambda=0$)

Use Lemma 2.4 with $N=5$ and formula (2.11).  Let
$J_\beta^0:=J_{\beta,d}(0,r)$.  For every $k\ge1$,
$$
\frac{J_{ks}^0}{J_s^0}
=2^{2(k-1)s}
 \frac{\Gamma(\frac d2+ks)}{\Gamma(\frac d2+s)}
 r^{-2(k-1)s}.
\tag{3.8}
$$
The $k=1$ contribution equals $C^0_{d,s}(t)r^{-d-2s}$ by (3.1), (2.11)
and (0.4).

If $s\ne\frac12$, the $k=2$ term yields, using (3.2) and (3.8),
$$
\frac{c_2}{c_1}\,2^{2s}
 \frac{\Gamma(\frac d2+2s)}{\Gamma(\frac d2+s)}
 r^{-2s}
 =B^{0}_{d,s}(t)r^{-2s}.
\tag{3.9}
$$
The $k=3$ term and all higher terms are of relative order
$O(r^{-4s})$ (together with the truncated remainder from (2.12)).
This gives (2.1).

If $s=\frac12$, then $c_2=0$, and $k=3$ gives, using (3.3) and (3.8),
$$
\frac{c_3}{c_1}\,2^{2}\,
 \frac{\Gamma(\frac d2+\frac32)}{\Gamma(\frac d2+\frac12)}
 r^{-2}
 =-t^2\frac{d+1}{2}\,r^{-2},
\tag{3.10}
$$
because $\Gamma(z+1)=z\Gamma(z)$ and
$(d/2+\frac12)=(d+1)/2$.  The $k=4$ term vanishes, the $k=5$ term is
$O(r^{-4})$, and the truncated remainder in (2.12) is $O(r^{-5})$.
This is (2.2).  $\square$

---

## 4. Consistency with the exact $s=\frac12$ kernels

At $s=\frac12$, the archived follow-up report `smy52eqrp/m4` proves for all
$d\ge1$ the exact formulas
$$
p_{\lambda,t}(x)
=e^{\lambda t}\frac{t}{\sqrt\pi(4\pi)^{d/2}}
 \left(\frac{2\lambda}{R}\right)^\nu K_\nu(\lambda R),
\qquad
R=\sqrt{t^2+r^2},\quad \nu=\frac{d+1}{2},
\tag{4.1}
$$
and
$$
p_{0,t}(x)
=\frac{\Gamma(\nu)}{\pi^{(d+1)/2}}\frac{t}{(t^2+r^2)^\nu}.
\tag{4.2}
$$
Expanding (4.1) for $r\to\infty$:
$R=r[1+t^2/(2r^2)+O(r^{-4})]$, so
$$
e^{-\lambda R}=e^{-\lambda r}
 \left[1-\frac{\lambda t^2}{2r}+O(r^{-2})\right],
\qquad
R^{-\nu}=r^{-\nu}[1+O(r^{-2})],
$$
and Lemma 2.2 gives
$$
K_\nu(\lambda R)=\sqrt{\frac{\pi}{2\lambda R}}e^{-\lambda R}
 \left[1+\frac{4\nu^2-1}{8\lambda r}+O(r^{-2})\right].
$$
The relative $r^{-1}$ coefficient is
$$
-\frac{\lambda t^2}{2}+\frac{(d+1)^2-1}{8\lambda}
=D_d(\lambda,t),
$$
which is exactly (1.2).  Similarly, expanding (4.2),
$$
(t^2+r^2)^{-\nu}
=r^{-2\nu}\left[1-\nu\frac{t^2}{r^2}+O(r^{-4})\right],
\qquad 2\nu=d+1,
$$
gives (2.2), since $-\nu t^2=-(d+1)t^2/2$.  Thus the general-order theorem
reproduces the independently known exact $s=\frac12$ behavior in every
dimension.

---

## 5. Deterministic verification

`verify.py` uses `mpmath` at high precision and performs the following
deterministic checks:

1. the coefficient identities (3.1)--(3.3);
2. the exact monomial formula (2.8) against direct quadrature, and (2.11);
3. Lemma 2.2 by extracting the first correction from $K_\nu(z)$ at large
   $z$;
4. the full kernel integral (0.1) against the truncated Pollard--Bessel
   evaluation (2.12), using direct numerical quadrature for both $\lambda>0$
   and $\lambda=0$;
5. Theorems 1 and 2 in all three $s$-regimes and multiple dimensions and
   radii, verifying both the exact coefficients and the predicted residual
   orders;
6. the exact $s=\frac12$ formulas (4.1)--(4.2) against the general
   Pollard--Bessel expansion in dimensions $d=1,2,3,5$.

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and what is not claimed

* Only the two leading terms (leading plus one or two subleading terms
  according to the ordering of $s$ and $1$) are proved.  Higher-order terms
  follow by the same method from Lemma 2.2 to higher order and further
  Pollard terms, but are not stated here.
* No uniformity of the remainders is claimed uniformly in
  $\lambda\downarrow0$, $t\downarrow0$, $t\to\infty$, or
  $d\to\infty$.
* The archived leading tails, positivity, subordination and Pollard
  representation are inputs, not reproved here.  The $s=\frac12$ exact
  formulas from `smy52eqrp/m4` are used only as a consistency check.
* No Liouville/Green-function, bounded-domain restricted-operator, or
  nonlinear claim is made.
