# Krein–Langer indices of logarithmic fractional Pick kernels $z^\alpha\log z$

**Member:** `m8` — **swarm:** `smy5g23om` — **direction:** `d1`.

**Status.** Complete, self-contained proof of the classification in Theorem 1 and its finite-section refinements (Theorem 2), including the sharp non-integer/integer dichotomy, explicit sharp boundary-radius thresholds, the codimension-$\lceil m/2\rceil$ moment identity, and explicit sharp finite-rank witnesses. Deterministic symbolic and high-precision verification is in `verify.py`; its saved output is `verify_output.txt` and ends in `ALL CHECKS PASSED`. Archived inputs, classical tools and new material are separated in `sources.md`. No literature-priority claim is made.

---

## 1. Definitions and main theorem

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$. For $\alpha\ge0$ let $\Log$ be the principal logarithm on $\mathbb C\setminus(-\infty,0]$, $\Arg z\in(-\pi,\pi)$, and put
$$
f_\alpha(z):=z^\alpha\Log z
=\exp(\alpha\Log z)\,\Log z,\qquad z\in\mathbb C_+.
\tag{1.1}
$$
Thus $f_0(z)=\Log z$, and for every positive integer $m$,
$$
f_m(z)=z^m\Log z=\left.\frac{\partial}{\partial\alpha}z^\alpha\right|_{\alpha=m},
\tag{1.2}
$$
so $f_m$ is the order derivative of the fractional power at integer order $m$.

For a holomorphic $f:\mathbb C_+\to\mathbb C$ define its Hermitian Pick kernel
$$
K_f(z,w):=\frac{f(z)-\overline{f(w)}}{z-\bar w},\qquad z,w\in\mathbb C_+,
\tag{1.3}
$$
with $K_f(z,z)=\operatorname{Im}f(z)/\operatorname{Im}z$. Here and below $\mathbb C_-=\{z:\operatorname{Im}z<0\}$. On the negative real cut $z=-r+i0$ ($r>0$), the upper jump density of $f_\alpha$ is $\operatorname{Im}f_\alpha(-r+i0)/\pi$, a logarithmic perturbation of the massless fractional power density $r^\alpha$; its exact sign threshold is given in (1.9). For pairwise distinct $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$, let
$$
K_f(Z):=\bigl(K_f(z_j,z_k)\bigr)_{j,k=1}^n
\tag{1.4}
$$
and let $n_+,n_-,n_0$ denote the numbers of positive, negative and zero eigenvalues of this Hermitian matrix. Following the archived convention,
$$
\kappa_+(f):=\sup_{n,Z}n_+\bigl(K_f(Z)\bigr),\qquad
\kappa_-(f):=\sup_{n,Z}n_-\bigl(K_f(Z)\bigr),
\tag{1.5}
$$
the suprema running over all $n\ge1$ and all pairwise distinct $Z\in\mathbb C_+^n$. Below we write
$$
K^\alpha:=K_{f_\alpha}.
\tag{1.6}
$$

### Theorem 1 (complete index classification for $z^\alpha\log z$)

Let $\alpha\ge0$ and $f_\alpha(z)=z^\alpha\Log z$ on $\mathbb C_+$.

1. **Non-integer order.** If $\alpha>0$ and $\alpha\notin\mathbb Z$, then
   $$
   \kappa_+(f_\alpha)=\kappa_-(f_\alpha)=\infty.
   \tag{1.7}
   $$
   In fact, for every $n\ge1$ there exist $n$-point sets on which $K^\alpha$ is positive definite and other $n$-point sets on which it is negative definite. Moreover, the upper boundary value on the negative axis is
   $$
   h_\alpha(r):=\operatorname{Im}f_\alpha(-r+i0)
   =r^\alpha\bigl(\sin(\pi\alpha)\log r+\pi\cos(\pi\alpha)\bigr),
   \qquad r>0,
   \tag{1.8}
   $$
   whose unique sign threshold is at
   $$
   r_*(\alpha)=\exp\!\bigl(-\pi\cot(\pi\alpha)\bigr)>0.
   \tag{1.9}
   $$

2. **Integer endpoints and positive integers.** For every integer $m\ge0$:
   $$
   \boxed{
   \begin{aligned}
   m=2k\ \text{even}\ (k\ge0):&\qquad
   \kappa_+(f_m)=\infty,\qquad \kappa_-(f_m)=k,\\
   m=2k+1\ \text{odd}\ (k\ge0):&\qquad
   \kappa_+(f_m)=k+1,\qquad \kappa_-(f_m)=\infty.
   \end{aligned}}
   \tag{1.10}
   $$
   In particular $m=0$ gives $\kappa_+(\Log z)=\infty$, $\kappa_-(\Log z)=0$.

The result is summarized in the table

| order $\alpha$ | $\kappa_+(f_\alpha)$ | $\kappa_-(f_\alpha)$ |
|---|---:|---:|
| $\alpha=0$ | $\infty$ | $0$ |
| $\alpha>0$ non-integer | $\infty$ | $\infty$ |
| $\alpha=2k$ even, $k\ge1$ | $\infty$ | $k$ |
| $\alpha=2k+1$ odd | $k+1$ | $\infty$ |

Thus the finite Krein–Langer index occurs only at integer orders; approaching any integer from a non-integer side sends the finite index to infinity (a sharp endpoint jump).

### Theorem 2 (finite-section bounds and sharp witnesses for integer $m\ge1$)

Let $m\ge1$ be an integer, let $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ be pairwise distinct, and put $r_m:=\lceil m/2\rceil$.

- If $m=2k$ is even, then for every $Z$,
  $$
  n_-\bigl(K^m(Z)\bigr)\le k,
  \tag{1.11}
  $$
  and for every $n$ there are $Z$ with $K^m(Z)$ positive definite. There is an explicit $k$-point set $Z$ with $K^m(Z)$ negative definite, so $\kappa_-(f_{2k})=k$.
- If $m=2k+1$ is odd, then for every $Z$,
  $$
  n_+\bigl(K^m(Z)\bigr)\le k+1,
  \tag{1.12}
  $$
  and for every $n$ there are $Z$ with $K^m(Z)$ negative definite. There is an explicit $(k+1)$-point set $Z$ with $K^m(Z)$ positive definite, so $\kappa_+(f_{2k+1})=k+1$.

The upper bounds follow from the moment identity (4.10); the sharp witnesses use the limiting angular kernel and the Cauchy Gram lemma (Lemma 5.1). The infinite indices in (1.10) come from the boundary-divergence Lemma 2.1.

---

## 2. Boundary diagnostics

Because $f_\alpha$ is holomorphic on $\mathbb C_+$, its upper boundary value on the negative real axis is obtained by $z=-r+i\varepsilon\to-r+i0$ ($r>0$): $\Log z\to\log r+i\pi$, and therefore
$$
f_\alpha(-r+i0)
=r^\alpha e^{i\pi\alpha}\bigl(\log r+i\pi\bigr).
\tag{2.1}
$$
Hence (1.8) holds. When $\sin(\pi\alpha)\ne0$, the equation $h_\alpha(r)=0$ is equivalent to
$$
\log r=-\pi\cot(\pi\alpha),
$$
which gives (1.9); since $\sin(\pi\alpha)\log r$ dominates at $r\downarrow0$ and $r\to\infty$ with opposite signs, $h_\alpha$ is negative on one side of $r_*$ and positive on the other. If $\alpha=m\in\mathbb Z$, then
$$
h_m(r)=(-1)^m\pi r^m\ne0,\qquad r>0,
\tag{2.2}
$$
with constant sign $(-1)^m$.

### Lemma 2.1 (boundary-diagonal divergence)

Let $t_1,\dots,t_n$ be pairwise distinct negative real numbers. For $\varepsilon>0$ put $z_j(\varepsilon)=t_j+i\varepsilon\in\mathbb C_+$. If $f$ is holomorphic in a neighbourhood of the closed upper half-plane except possibly at $0$, continuous up to the interval containing all $t_j$, and the numbers $\operatorname{Im}f(t_j+i0)$ all have a common strict sign $\sigma\in\{+1,-1\}$, then $K_f(Z(\varepsilon))$ is, for all sufficiently small $\varepsilon>0$, definite with sign $\sigma$ (positive definite if $\sigma=+1$, negative definite if $\sigma=-1$).

**Proof.** By (1.3),
$$
K_f(z_j(\varepsilon),z_j(\varepsilon))
=\frac{\operatorname{Im}f(t_j+i\varepsilon)}{\varepsilon}.
\tag{2.3}
$$
More precisely, let $c_0:=\min_j|\operatorname{Im}f(t_j+i0)|>0$. Since $\operatorname{Im}f(t_j+i\varepsilon)\to\operatorname{Im}f(t_j+i0)$, for small $\varepsilon$ we have
$\sigma\operatorname{Im}f(t_j+i\varepsilon)\ge c_0/2$, and hence
$$
\sigma K_f(z_j,z_j)\ge \frac{c_0}{2\varepsilon}\longrightarrow+\infty .
\tag{2.4}
$$
For $j\ne k$,
$$
K_f(z_j,z_k)=\frac{f(t_j+i\varepsilon)-\overline{f(t_k+i\varepsilon)}}
                     {(t_j-t_k)+2i\varepsilon}
\tag{2.5}
$$
is uniformly bounded as $\varepsilon\downarrow0$, because $t_j\ne t_k$ and the numerator has a finite limit. Let $C$ bound all $|K_f(z_j,z_k)|$ for $j\ne k$ and small $\varepsilon$. Then for every $c\in\mathbb C^n$,
$$
\begin{aligned}
\sigma\, c^*K_f(Z)c
&\ge \sum_j |c_j|^2\sigma K_f(z_j,z_j)
   -C\sum_{j\ne k}|c_j|\,|c_k|\\
&\ge \left(\frac{c_0}{2\varepsilon}-C(n-1)\right)\sum_j|c_j|^2>0
\end{aligned}
\tag{2.6}
$$
for $c\ne0$ and $\varepsilon$ small. $\square$

### Proof of the non-integer and infinite-index assertions

If $\alpha>0$ is non-integer, then $\sin(\pi\alpha)\ne0$, so $h_\alpha$ assumes both signs on intervals of $(0,\infty)$ (with the sign split at $r_*(\alpha)$). Fix $n$ and a sign $\sigma$; choose pairwise distinct $r_1,\dots,r_n>0$ in an open interval where $\sigma h_\alpha(r)>0$. Set $t_j=-r_j$. By Lemma 2.1, for small $\varepsilon$ the matrix $K^\alpha(\{t_j+i\varepsilon\})$ is definite with sign $\sigma$. Hence both $n_+$ and $n_-$ can be made arbitrarily large, and (1.7) follows.

If $m$ is a positive integer, then (2.2) allows the same argument with the single sign $\sigma=(-1)^m$: for every $n$ there are $n$-point sets with $K^m$ positive definite when $m$ is even and negative definite when $m$ is odd. This gives
$$
\kappa_+(f_m)=\infty\ (m\text{ even}),\qquad
\kappa_-(f_m)=\infty\ (m\text{ odd}).
\tag{2.7}
$$
$\square$

---

## 3. The endpoint $\alpha=0$

For $z\in\mathbb C\setminus(-\infty,0]$ the principal logarithm has the standard integral representation
$$
\Log z=\int_0^\infty\left(\frac1{1+s}-\frac1{s+z}\right)ds.
\tag{3.1}
$$
Indeed, the integral converges absolutely at both ends, is holomorphic in $z$ on $\mathbb C\setminus(-\infty,0]$, and equals $\log x$ for $x>0$ by the elementary integral $\int_0^\infty(1/(1+s)-1/(s+x))\,ds=\log x$.

For $z,w\in\mathbb C_+$ and $b=\bar w\in\mathbb C_-$, subtract (3.1) at $z$ and $b$:
$$
\begin{aligned}
K_{\Log}(z,w)
&=\frac{\Log z-\Log b}{z-b}
 =\frac1{z-b}\int_0^\infty\left(\frac1{s+b}-\frac1{s+z}\right)ds\\
&=\int_0^\infty\frac{ds}{(s+z)(s+b)}
 =\int_0^\infty\frac{ds}{(s+z)(s+\bar w)} .
\end{aligned}
\tag{3.2}
$$
Because $z,w\in\mathbb C_+$, neither $s+z$ nor $s+\bar w$ vanishes for $s\ge0$. For pairwise distinct $Z$ and $c\in\mathbb C^n\setminus\{0\}$,
$$
c^*K_{\Log}(Z)c
=\int_0^\infty\left|\sum_{j=1}^n\frac{c_j}{s+\bar z_j}\right|^2ds>0.
\tag{3.3}
$$
The integral is finite since the sum is $O(s^{-2})$ at infinity if the total mass vanishes, and $O(s^{-1})$ otherwise; positivity is strict because a rational function with distinct poles $-\bar z_j\notin[0,\infty)$ cannot vanish identically on $(0,\infty)$ unless all residues vanish. Thus $K_{\Log}(Z)$ is positive definite for every $n,Z$, which gives $\kappa_+(\Log z)=\infty$ and $\kappa_-(\Log z)=0$. Together with (2.7), this proves the $m=0$ line of Theorem 1.

---

## 4. Integral representation and the moment-subspace identity for integer $m\ge1$

Throughout this section $m\ge1$ is an integer and $f_m(z)=z^m\Log z$.

### Lemma 4.1 (divided-difference integral)

For $z,w\in\mathbb C_+$ and $b=\bar w\in\mathbb C_-$,
$$
K_{f_m}(z,w)=\int_0^\infty\left[
 \frac{P_{m-1}(z,b)}{1+s}
 -\frac{s\,P_{m-1}(z,b)+z b\,P_{m-2}(z,b)}
       {(s+z)(s+b)}
 \right]ds,
\tag{4.1}
$$
where
$$
P_{m-1}(z,b):=\frac{z^m-b^m}{z-b}
  =\sum_{l=0}^{m-1}z^{m-1-l}b^l,
\qquad
P_{-1}:=0 .
\tag{4.2}
$$
The integral is absolutely convergent.

**Proof.** Apply (3.1) to $z$ and to $b$:
$$
z^m\Log z-b^m\Log b
=\int_0^\infty\left[\frac{z^m-b^m}{1+s}
-\frac{z^m}{s+z}+\frac{b^m}{s+b}\right]ds.
\tag{4.3}
$$
The first term divided by $z-b$ gives $P_{m-1}(z,b)$. For the remaining fraction,
$$
\frac1{z-b}\left(-\frac{z^m}{s+z}+\frac{b^m}{s+b}\right)
=\frac{b^m(s+z)-z^m(s+b)}
       {(z-b)(s+z)(s+b)}.
\tag{4.4}
$$
The numerator equals
$$
s(b^m-z^m)+zb(b^{m-1}-z^{m-1})
=-(z-b)\bigl(sP_{m-1}(z,b)+zbP_{m-2}(z,b)\bigr),
\tag{4.5}
$$
which yields (4.1). The bracket in (4.1) is $O(s^{-2})$ at infinity (the $O(s^{-1})$ terms cancel) and bounded at $s=0$, hence absolutely integrable. $\square$

Now fix pairwise distinct $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$, and set
$$
b_k:=\bar z_k\in\mathbb C_-.
\tag{4.6}
$$
For a coefficient vector $c=(c_1,\dots,c_n)\in\mathbb C^n$ define the moments and the Cauchy sums
$$
M_p:=\sum_{k=1}^n c_k b_k^p,\qquad
U_p(s):=\sum_{k=1}^n\frac{c_k b_k^p}{s+b_k}
\quad(p\ge0,\ s\ge0).
\tag{4.7}
$$
Then, since $s$ is real and $z_j=\bar b_j$,
$$
\overline{U_p(s)}=\sum_{j=1}^n\frac{\bar c_j z_j^p}{s+z_j}.
\tag{4.8}
$$

### Lemma 4.2 (moment-subspace identity)

Suppose that
$$
M_0=M_1=\cdots=M_{r-1}=0
\quad\text{with}\quad r:=\left\lceil\frac m2\right\rceil .
\tag{4.9}
$$
Then
$$
Q_m(c):=c^*K^m(Z)c
= (-1)^m\int_0^\infty s^m\,\left|U_0(s)\right|^2ds.
\tag{4.10}
$$

**Proof.** Summing (4.1) over $j,k$ against $\bar c_j c_k$, with $z=z_j$, $b=b_k$, gives
$$
Q_m(c)=\int_0^\infty\left[
 \frac{A}{1+s}
 -s\sum_{l=0}^{m-1}\overline{U_{m-1-l}(s)}U_l(s)
 -\sum_{l=0}^{m-2}\overline{U_{m-1-l}(s)}U_{l+1}(s)
\right]ds,
\tag{4.11}
$$
where
$$
A:=\sum_{l=0}^{m-1}\overline{M_{m-1-l}}\,M_l.
\tag{4.12}
$$
Because $M_j=0$ for $0\le j\le r-1$, a term in $A$ can be nonzero only if $l\ge r$ and $m-1-l\ge r$, i.e. $m-1\ge2r$, impossible since $2r\ge m$. Thus $A=0$.

The elementary recurrence
$$
U_{p+1}(s)+s\,U_p(s)=M_p
\tag{4.13}
$$
(because $b_k^{p+1}/(s+b_k)=b_k^p-sb_k^p/(s+b_k)$) gives $U_p(s)=(-s)^pU_0(s)$ for $0\le p\le r$, inductively from $M_{p-1}=0$ for $1\le p\le r$.

Set
$$
S_1:=\sum_{l=0}^{m-1}\overline{U_{m-1-l}}U_l,\qquad
S_2:=\sum_{l=0}^{m-2}\overline{U_{m-1-l}}U_{l+1}.
\tag{4.14}
$$
Using $U_{l+1}=M_l-sU_l$,
$$
S_2=\sum_{l=0}^{m-2}\overline{U_{m-1-l}}M_l
    -s\sum_{l=0}^{m-2}\overline{U_{m-1-l}}U_l
=B-s\bigl(S_1-\overline{U_0}U_{m-1}\bigr),
\tag{4.15}
$$
with $B:=\sum_{l=0}^{m-2}\overline{U_{m-1-l}}M_l$. Hence
$$
sS_1+S_2=B+s\,\overline{U_0}\,U_{m-1}.
\tag{4.16}
$$
In $B$ only indices $l\ge r$ contribute. Setting $q=m-1-l$ yields
$$
B=\sum_{q=1}^{m-1-r}\overline{U_q}\,M_{m-1-q}.
\tag{4.17}
$$
Here $q\le m-1-r<r$ (for $m=2k$, this upper bound is $k-1$; for $m=2k+1$, it is $k-1$), so $\overline{U_q}=(-s)^q\overline{U_0}$. On the other hand, iterating (4.13) from $U_r=(-s)^rU_0$ gives
$$
U_{m-1}
=\sum_{q=1}^{m-1-r}(-s)^{q-1}M_{m-1-q}+(-s)^{m-1}U_0
\tag{4.18}
$$
(the sum is empty when $m=1$ or $2$). Consequently,
$$
\begin{aligned}
B+s\,\overline{U_0}U_{m-1}
&=\overline{U_0}\sum_{q=1}^{m-1-r}\bigl[(-s)^q+s(-s)^{q-1}\bigr]M_{m-1-q}
  +s(-s)^{m-1}|U_0|^2\\
&=(-1)^{m-1}s^m|U_0|^2,
\end{aligned}
\tag{4.19}
$$
because $(-s)^q+s(-s)^{q-1}=0$ and $s(-s)^{m-1}=(-1)^{m-1}s^m$. Returning to (4.11), with $A=0$ and $S_1,S_2$ as above,
$$
Q_m(c)=-\int_0^\infty(sS_1+S_2)\,ds
=(-1)^m\int_0^\infty s^m|U_0(s)|^2ds.
\tag{4.20}
$$
The function $U_0$ has the expansion $U_0(s)=O(s^{-r-1})$ at infinity because the first $r$ moments vanish; hence the integral on the right is absolutely convergent ($s^m|U_0|^2=O(s^{-2})$ if $m=2r$, and $O(s^{-3})$ if $m=2r-1$). At $s=0$ the integrand is continuous. This proves (4.10). $\square$

### Corollary 4.3 (strict sign and index bounds)

Under (4.9), $U_0\not\equiv0$ on $(0,\infty)$ for $c\ne0$: otherwise the rational function $\sum c_k/(s+b_k)$ would vanish identically, and membership of all poles $-b_k=z_k$ would force every $c_k=0$. Hence the right-hand side of (4.10) is strictly of sign $(-1)^m$.

The linear functionals $c\mapsto M_p(c)$, $p=0,\dots,r-1$, are linearly independent when $n\ge r$, because the first $r$ rows of the matrix $\bigl(b_k^p\bigr)_{0\le p<r,\,1\le k\le n}$ form a Vandermonde matrix in the pairwise distinct nodes $b_k$ and have rank $r$. Thus the subspace
$$
W_r(Z):=\{c\in\mathbb C^n:M_0(c)=\cdots=M_{r-1}(c)=0\}
\tag{4.21}
$$
has dimension $n-r$ when $n\ge r$.

If $m=2k$ is even and $n\ge k$, then $Q_m$ is positive definite on the $(n-k)$-dimensional subspace $W_k(Z)$. Therefore $n_+\ge n-k$, which gives $n_-+n_0\le k$ and in particular
$$
n_-\bigl(K^{2k}(Z)\bigr)\le k.
\tag{4.22}
$$
If $m=2k+1$ is odd and $n\ge k+1$, then $Q_m$ is negative definite on the $(n-k-1)$-dimensional subspace $W_{k+1}(Z)$, so $n_-\ge n-k-1$ and
$$
n_+\bigl(K^{2k+1}(Z)\bigr)\le k+1.
\tag{4.23}
$$
For $n$ below the respective threshold the inequalities are trivial. This proves the universal upper bounds in Theorem 2.

---

## 5. Sharp witnesses

To prove equality in (1.10), we need configurations attaining $n_-=k$ for even $m=2k$ and $n_+=k+1$ for odd $m=2k+1$. They come from the large-radius asymptotic of $K^m$.

For $\theta,\varphi\in(0,\pi)$ put $u=e^{i\theta}$, $v=e^{i\varphi}$, and define
$$
\mathcal A_m(\theta,\varphi)
:=\frac{e^{im\theta}-e^{-im\varphi}}{e^{i\theta}-e^{-i\varphi}}
=\frac{u^m-v^{-m}}{u-v^{-1}}.
\tag{5.1}
$$
The denominator never vanishes. The matrix $\bigl(\mathcal A_m(\theta_j,\theta_k)\bigr)$ is Hermitian (indeed $\mathcal A_m(\theta,\theta)=\sin(m\theta)/\sin\theta$ and $\overline{\mathcal A_m(\varphi,\theta)}=\mathcal A_m(\theta,\varphi)$).

### Lemma 5.1 (Cauchy Gram lemma)

Let $u_1,\dots,u_N$ be pairwise distinct points of $\mathbb C_+$. Then the Hermitian matrix
$$
M_{jk}:=\frac{2i}{u_j-\bar u_k}
\tag{5.2}
$$
is positive definite.

**Proof.** For $u\in\mathbb C_+$ put $g_u(t):=1/(t-u)\in L^2(\mathbb R)$. For $u_j,u_k\in\mathbb C_+$,
$$
\frac1\pi\int_{\mathbb R}g_{u_j}(t)\,\overline{g_{u_k}(t)}\,dt
=\frac1\pi\int_{\mathbb R}\frac{dt}{(t-u_j)(t-\bar u_k)}.
\tag{5.3}
$$
Closing the contour in the upper half-plane, which contains the single pole $t=u_j$ (the other pole $\bar u_k$ is in the lower half-plane), gives
$$
\int_{\mathbb R}\frac{dt}{(t-u_j)(t-\bar u_k)}
=\frac{2\pi i}{u_j-\bar u_k}.
\tag{5.4}
$$
Hence $M_{jk}=\frac1\pi\int_{\mathbb R}g_{u_j}(t)\overline{g_{u_k}(t)}\,dt$; $M$ is positive semidefinite. If $c^*Mc=0$, then $\sum_j\bar c_j g_{u_j}=0$ in $L^2(\mathbb R)$, hence as a rational function; the residues at the distinct poles $u_j$ give $c_j=0$. Thus $M$ is positive definite. $\square$

### Lemma 5.2 (large-radius asymptotic and sharp witnesses)

Fix $R>0$ and let $z_j=Re^{i\theta_j}$, $z_k=Re^{i\varphi_k}$ with $\theta_j,\varphi_k\in(0,\pi)$. Then
$$
K^m(z_j,z_k)
=R^{m-1}\Bigl(\log R\,\mathcal A_m(\theta_j,\theta_k)
+B_m(\theta_j,\theta_k)\Bigr),
\tag{5.5}
$$
where
$$
B_m(\theta,\varphi):=
\frac{i\bigl(\theta e^{im\theta}+\varphi e^{-im\varphi}\bigr)}
     {e^{i\theta}-e^{-i\varphi}}.
\tag{5.6}
$$
In particular, if the matrix $\bigl(\mathcal A_m(\theta_j,\theta_k)\bigr)$ is positive (respectively negative) definite, then for all sufficiently large $R$, the matrix $K^m(Z)$ is positive (respectively negative) definite.

**Proof.** Since $\Log(Re^{i\theta})=\log R+i\theta$ and $\overline{\Log(Re^{i\varphi})}=\log R-i\varphi$,
$$
\begin{aligned}
f_m(Re^{i\theta})-\overline{f_m(Re^{i\varphi})}
&=R^m e^{im\theta}(\log R+i\theta)
 -R^m e^{-im\varphi}(\log R-i\varphi)\\
&=R^m\left[\log R\bigl(e^{im\theta}-e^{-im\varphi}\bigr)
 +i\bigl(\theta e^{im\theta}+\varphi e^{-im\varphi}\bigr)\right].
\end{aligned}
\tag{5.7}
$$
Dividing by $z_j-\bar z_k=R(e^{i\theta}-e^{-i\varphi})$ gives (5.5). Since $\mathcal A_m(\theta)$ is fixed Hermitian definite and $B_m(\theta)$ is a fixed Hermitian matrix on the chosen finite angle set, the perturbation $\log R\,\mathcal A_m+B_m$ has the sign of $\mathcal A_m$ once $\log R>\|B_m\|_{\rm op}/\lambda_{\min}(|\mathcal A_m|)$. $\square$

Now choose angles making $e^{im\theta_j}$ constant.

- **Odd $m=2k+1$.** Take $N=k+1$ and
  $$
  \theta_j:=\frac{(2j+\tfrac12)\pi}{m},\qquad j=0,1,\dots,k.
  \tag{5.8}
  $$
  Then $0<\theta_j<\pi$ (the largest is $(m-\frac12)\pi/m<\pi$), and
  $e^{im\theta_j}=e^{i(2j+1/2)\pi}=i$. Hence
  $$
  \mathcal A_m(\theta_j,\theta_l)
  =\frac{i-(-i)}{u_j-\bar u_l}
  =\frac{2i}{u_j-\bar u_l},\qquad u_j:=e^{i\theta_j}.
  \tag{5.9}
  $$
  By Lemma 5.1, this matrix is positive definite. Lemma 5.2 therefore gives an $(k+1)$-point set with $K^m$ positive definite. Combined with (4.23), this proves $\kappa_+(f_{2k+1})=k+1$.

- **Even $m=2k$ ($k\ge1$).** Take $N=k$ and
  $$
  \theta_j:=\frac{(2j+\tfrac32)\pi}{m},\qquad j=0,1,\dots,k-1.
  \tag{5.10}
  $$
  Then $0<\theta_j<\pi$ (the largest is $(m-\frac12)\pi/m<\pi$), and
  $e^{im\theta_j}=e^{i(2j+3/2)\pi}=-i$. Hence
  $$
  \mathcal A_m(\theta_j,\theta_l)
  =\frac{-i-i}{u_j-\bar u_l}
  =-\frac{2i}{u_j-\bar u_l},\qquad u_j:=e^{i\theta_j}.
  \tag{5.11}
  $$
  By Lemma 5.1 its negative is positive definite, so (5.11) is negative definite. Lemma 5.2 gives a $k$-point set with $K^m$ negative definite. Combined with (4.22), this proves $\kappa_-(f_{2k})=k$.

For $m=1$, formula (5.8) gives $\theta_0=\pi/2$ and $\mathcal A_1=2i/(i-(-i))=1>0$. For $m=2$, formula (5.10) gives $\theta_0=3\pi/4$ and $\mathcal A_2=-2i/(e^{3\pi i/4}-e^{-3\pi i/4})=-1/\sin(3\pi/4)=-\sqrt2<0$. No exceptional case remains.

---

## 6. Endpoint and sharpness discussion

1. **Only integer orders have a finite index.** By (1.7), the set of $\alpha\ge0$ for which either $\kappa_\pm(f_\alpha)$ is finite is exactly $\mathbb Z_{\ge0}$. At an even integer $2k$, $\kappa_-=k$ while both adjacent non-integer sides have $\kappa_-=\infty$; at an odd integer $2k+1$, $\kappa_+=k+1$ while both adjacent sides have $\kappa_+=\infty$. This is a two-sided endpoint jump and is sharp.

2. **Explicit boundary-radius threshold.** On the negative cut, for non-integer $\alpha$, the upper jump density is $h_\alpha(r)/\pi$ and changes sign exactly at (1.9). This is the only positivity threshold of the boundary density. At integer $\alpha=m$, $\sin(\pi m)=0$ and the density $(-1)^m r^m$ is sign-definite on $(0,\infty)$, consistent with the finiteness of one of the two indices.

3. **Sharp finite rank.** The moment-subspace identity (4.10) shows that on a codimension-$\lceil m/2\rceil$ subspace the kernel is an explicit positive integral (with sign $(-1)^m$), so the small index is at most $\lceil m/2\rceil$ (or $\lfloor m/2\rfloor+1$ in odd notation). The Cauchy-Gram witnesses show that this bound is attained. The constant $r=\lceil m/2\rceil$ is therefore sharp.

4. **No operator realization claimed.** The results concern the Pick matrices (1.4) on $\mathbb C_+$. No meromorphic continuation across the real axis, no self-adjoint operator realization in a Pontryagin space, and no Wightman/Källén–Lehmann reconstruction is asserted.

---

## 7. Scope, limitations and separation from archived work

- **Archived inputs.** The definition of the Hermitian Pick kernel $K_f$, of its finite Pick matrices, and of the indices $\kappa_\pm$ is taken verbatim from `results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md` (where it is applied to $z^\alpha$). The limit theorem boundary convention (no meromorphic continuation) is also that of archived m3. The logarithmic derivative (1.2) is the new object; no archived theorem is reproved.

- **What is new.** The object $f_\alpha(z)=z^\alpha\log z$; the complete classification (1.10) and (1.7) for all real $\alpha\ge0$; the boundary sign formula and threshold (1.8)–(1.9); the exact moment-subspace identity (4.10); the sharp codimension bounds (4.22)–(4.23); and the explicit angular Cauchy-Gram witnesses (5.8)–(5.11). These are not contained in the archived power-kernel result (archived m3 treated $z^\alpha$, not $z^\alpha\log z$, and its finite index was $0$ or $1$ and only for $\alpha\in[0,2]$; the present integer classification has arbitrary finite index growing with the order and covers all $\alpha\ge0$).

- **What is not claimed.** (i) We do not classify negative orders $\alpha<0$ or complex orders. (ii) We do not construct a Pontryagin-space operator realization or a Krein–Langer canonical model. (iii) We do not assert anything about meromorphic continuation across the negative real axis. (iv) No reflection-positivity, QFT, Wightman-field or physical-ghost interpretation is claimed. (v) The finite-section bounds (4.22)–(4.23) do not assert a full inertia formula for every special tuple $Z$ (in particular, possible zero eigenvalues at special configurations are not excluded). (vi) No literature-priority claim is made.

---

## 8. Deterministic verification

`verify.py` checks, using exact SymPy algebra and high-precision mpmath/NumPy arithmetic with fixed data (no randomness):

1. the principal-boundary formula (2.1)–(2.2) and the sign threshold (1.9);
2. the boundary-diagonal divergence mechanism with explicit tuples approaching the negative axis;
3. the positive integral representation (3.2) for $\Log z$;
4. the algebraic moment identity of Lemma 4.2 symbolically for $m=1,\dots,8$ (substituting the recurrence $U_{p+1}=M_p-sU_p$ and $M_0=\cdots=M_{r-1}=0$);
5. numerical equality (4.10) by high-precision quadrature for several $m$ and admissible coefficient vectors;
6. the universal inertia bounds (4.22)–(4.23) on deterministic random-like (fixed seed) Pick matrices;
7. the Cauchy Gram positivity of Lemma 5.1 and the exact angular evaluations (5.9), (5.11);
8. the sharp large-radius witnesses (5.8), (5.10) with $K^m$ definite for all tested $m=1,\dots,8$.

The script ends in `ALL CHECKS PASSED`; the full output is saved in `verify_output.txt`.
