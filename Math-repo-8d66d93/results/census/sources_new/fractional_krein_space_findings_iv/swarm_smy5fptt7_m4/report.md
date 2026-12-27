# Krein–Langer index of the fractional power kernel $z^\alpha$ for $\alpha>2$

**Member:** `m4` — **swarm:** `smy5fptt7` — **direction:** `d10`.

**Status.** Complete, self-contained proof of Theorems 1–2 below, covering the
whole range $\alpha>2$ left open in the archived Krein I `m3` report (and
recovering its table for $0<\alpha\le2$ as a consistency case). Deterministic
symbolic/numerical verification is in `verify.py`, with saved output in
`verify_output.txt` ending in `ALL CHECKS PASSED`. Archived inputs, classical
tools and new material are separated in `sources.md`. No literature-priority
claim is made.

---

## 1. Definitions and summary of results

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$ and let
$z^\alpha=\exp(\alpha\operatorname{Log}z)$ be the principal branch,
$\operatorname{Arg}z\in(-\pi,\pi)$. For a holomorphic $f:\mathbb C_+\to\mathbb C$
define the Hermitian kernel
$$
K_f(z,w):=\frac{f(z)-\overline{f(w)}}{z-\bar w},\qquad z,w\in\mathbb C_+,
\qquad K_f(z,z)=\frac{\operatorname{Im}f(z)}{\operatorname{Im}z},
\tag{1.1}
$$
and for $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ pairwise distinct let
$K_f(Z):=(K_f(z_j,z_k))_{j,k=1}^n$. Write $n_+(K_f(Z))$, $n_-(K_f(Z))$,
$n_0(K_f(Z))$ for the numbers of positive, negative and zero eigenvalues of
this Hermitian matrix, and
$$
\kappa_+(f):=\sup_{n,\;Z}n_+(K_f(Z)),\qquad
\kappa_-(f):=\sup_{n,\;Z}n_-(K_f(Z)),
\tag{1.2}
$$
the suprema running over all $n\ge1$ and all pairwise distinct
$Z\in\mathbb C_+^n$. Write $f_\alpha(z):=z^\alpha$ and
$K_\alpha:=K_{f_\alpha}$.

For $\alpha>0$ put always
$$
m:=\lfloor\alpha\rfloor,\qquad \beta:=\alpha-m\in[0,1),
\qquad r_m:=\Bigl\lceil\frac m2\Bigr\rceil .
\tag{1.3}
$$

### Theorem 1 (non-integer orders $\alpha>2$)

Let $\alpha=m+\beta$ with an integer $m\ge2$ and $0<\beta<1$, and let
$r:=r_m=\lceil m/2\rceil$.

**(a) $m$ even.** Then
$$
\kappa_+(f_\alpha)=+\infty,\qquad \kappa_-(f_\alpha)=\frac m2=r.
\tag{1.4}
$$
More precisely, for every $n\ge1$ and every pairwise distinct
$Z\in\mathbb C_+^n$,
$$
n_-(K_\alpha(Z))\le r,
\qquad\text{and, if }n\ge r,\qquad n_+(K_\alpha(Z))\ge n-r .
\tag{1.5}
$$
Moreover, with $z_j:=\exp\!\bigl(i\pi(2j-\tfrac12)/\alpha\bigr)$,
$j=1,\dots,r$, the $r\times r$ matrix $K_\alpha(z_1,\dots,z_r)$ is negative
definite (inertia $(0,r,0)$).

**(b) $m$ odd.** Then
$$
\kappa_+(f_\alpha)=\frac{m+1}{2}=r,\qquad \kappa_-(f_\alpha)=+\infty .
\tag{1.6}
$$
More precisely, for every $n\ge1$ and every pairwise distinct
$Z\in\mathbb C_+^n$,
$$
n_+(K_\alpha(Z))\le r,
\qquad\text{and, if }n\ge r,\qquad n_-(K_\alpha(Z))\ge n-r .
\tag{1.7}
$$
Moreover, with $z_j:=\exp\!\bigl(i\pi(2j-\tfrac32)/\alpha\bigr)$,
$j=1,\dots,r$, the $r\times r$ matrix $K_\alpha(z_1,\dots,z_r)$ is positive
definite (inertia $(r,0,0)$).

### Theorem 2 (integer orders $\alpha=k\ge3$)

Let $k\ge3$ be an integer. Then
$$
\kappa_+(f_k)=\Bigl\lceil\frac k2\Bigr\rceil,\qquad
\kappa_-(f_k)=\Bigl\lfloor\frac k2\Bigr\rfloor .
\tag{1.8}
$$
More precisely, for every $n\ge k$ and every $n$ pairwise distinct points
$Z\in\mathbb C_+^n$,
$$
\bigl(n_+(K_k(Z)),\,n_-(K_k(Z)),\,n_0(K_k(Z))\bigr)
 =\Bigl(\Bigl\lceil\frac k2\Bigr\rceil,\,
        \Bigl\lfloor\frac k2\Bigr\rfloor,\,
        n-k\Bigr).
\tag{1.9}
$$
For $n<k$ one has only the bounds
$n_+(K_k(Z))\le\lceil k/2\rceil$,
$n_-(K_k(Z))\le\lfloor k/2\rfloor$; equality in the suprema (1.8) is
attained at $n=k$.

### Table of the complete classification for $\alpha>0$

The two theorems above together with the archived results for
$0<\alpha\le2$ give the following complete table. The entries with
$0<\alpha\le2$ are the archived Krein I `m3` table, reproduced here by the
same method and **not** claimed as new; the new content is $\alpha>2$.

| range of $\alpha$ | $\kappa_+(f_\alpha)$ | $\kappa_-(f_\alpha)$ |
|---|---:|---:|
| $0<\alpha<1$ | $\infty$ | $0$ |
| $\alpha=1$ | $1$ | $0$ |
| $1<\alpha<2$ | $1$ | $\infty$ |
| $\alpha=2$ | $1$ | $1$ |
| $2<\alpha<3$ | $\infty$ | $1$ |
| $\alpha=3$ | $2$ | $1$ |
| $3<\alpha<4$ | $2$ | $\infty$ |
| $\alpha=4$ | $2$ | $2$ |
| $4<\alpha<5$ | $\infty$ | $2$ |
| $\alpha=5$ | $3$ | $2$ |
| $5<\alpha<6$ | $3$ | $\infty$ |
| $\alpha=6$ | $3$ | $3$ |

In general, for non-integer $\alpha=m+\beta\in(m,m+1)$ with $m\ge1$, the
finite index is $\lceil m/2\rceil$: it is the negative index when $m$ is
even, and the positive index when $m$ is odd. For integer $\alpha=k\ge1$,
both indices are finite and equal to $\lceil k/2\rceil$ and
$\lfloor k/2\rfloor$. In particular, every positive integer is a
discontinuity point of the infinite/finite alternative as $\alpha$
increases: on the right of $k$ the index that was finite at $k$ remains
finite, while the other one becomes infinite.

---

## 2. An integral representation for all real orders

We use the principal branch and the classical Beta integral
$$
\int_0^\infty \frac{u^{\gamma-1}}{1+u}\,du=\frac{\pi}{\sin(\pi\gamma)},
\qquad 0<\gamma<1.
\tag{2.1}
$$

### Lemma 2.1 (Beta representation, $0<\beta<1$)

For $0<\beta<1$ and $z\in\mathbb C\setminus(-\infty,0]$,
$$
z^\beta=\frac{\sin(\pi\beta)}{\pi}\int_0^\infty
  s^{\beta-1}\frac{z}{s+z}\,ds,
\tag{2.2}
$$
and for $z,w\in\mathbb C_+$,
$$
K_{z^\beta}(z,w)=\frac{\sin(\pi\beta)}{\pi}\int_0^\infty
  \frac{s^\beta}{(s+z)(s+\bar w)}\,ds .
\tag{2.3}
$$

**Proof.** For $z>0$ substitute $s=zu$ in the right-hand side of (2.2); the
Beta integral (2.1) gives $z^\beta$. Both sides of (2.2) are holomorphic on
the connected slit domain $\mathbb C\setminus(-\infty,0]$ and agree on
$(0,\infty)$, hence they agree everywhere there. Formula (2.3) follows by
applying (2.2) to $z^\beta$ and to $\bar w^\beta$ and using the elementary
identity
$$
\frac{1}{z-\bar w}\left(\frac{z}{s+z}-\frac{\bar w}{s+\bar w}\right)
 =\frac{s}{(s+z)(s+\bar w)} .
\tag{2.4}
$$
The integrand in (2.3) is $O(s^\beta)$ at $s=0$ and $O(s^{\beta-2})$ at
infinity, hence integrable for $0<\beta<1$. $\square$

### Lemma 2.2 (recursion and integral representation for $\alpha=m+\beta$)

Let $f,h$ be holomorphic on $\mathbb C_+$ and $f(z)=zh(z)$. Then
$$
K_f(z,w)=h(\bar w)+z\,K_h(z,w),\qquad z,w\in\mathbb C_+ .
\tag{2.5}
$$
Let $m\ge0$ be an integer, $0<\beta<1$ and $\alpha=m+\beta$. Put
$$
\boldsymbol{K}_{m+1}(z,w):=\sum_{a=0}^{m}z^{m-a}\bar w^a
 =K_{z^{m+1}}(z,w).
\tag{2.6}
$$
Then for all $z,w\in\mathbb C_+$,
$$
K_\alpha(z,w)=\frac{\sin(\pi\beta)}{\pi}\int_0^\infty s^{\beta-1}
\left[
  \frac{\boldsymbol{K}_{m+1}(z,w)}{s+\bar w}
 -\frac{z^{m+1}}{(s+z)(s+\bar w)}
\right]ds .
\tag{2.7}
$$

**Proof.** Formula (2.5) is the algebraic identity
$zh(z)-\bar w h(\bar w)=z(h(z)-h(\bar w))+(z-\bar w)h(\bar w)$.
Iterating it $m$ times gives
$$
K_{z^m h}(z,w)=h(\bar w)\,\boldsymbol{K}_m(z,w)+z^m K_h(z,w),
\qquad
\boldsymbol{K}_m(z,w)=\sum_{j=0}^{m-1}z^{m-1-j}\bar w^j .
\tag{2.8}
$$
Take $h(z)=z^\beta$ and use (2.2) for $h(\bar w)$ and (2.3) for $K_h$.
Then
$$
K_\alpha(z,w)=\frac{\sin(\pi\beta)}{\pi}\int_0^\infty s^{\beta-1}
\left[
 \frac{\bar w\,\boldsymbol{K}_m(z,w)}{s+\bar w}
 +\frac{z^m s}{(s+z)(s+\bar w)}
\right]ds .
\tag{2.9}
$$
The numerator of the bracket over the common denominator
$(s+z)(s+\bar w)$ is
$$
\bar w\,\boldsymbol{K}_m(z,w)(s+z)+z^m s
 =s\,\boldsymbol{K}_{m+1}(z,w)+z\bar w\,\boldsymbol{K}_m(z,w)
 =(s+z)\boldsymbol{K}_{m+1}(z,w)-z^{m+1},
\tag{2.10}
$$
because
$\bar w\sum_{j=0}^{m-1}z^{m-1-j}\bar w^j=\sum_{a=1}^{m}z^{m-a}\bar w^a
=\boldsymbol{K}_{m+1}(z,w)-z^m$.
Dividing by $(s+z)(s+\bar w)$ gives (2.7). The integrand of (2.7) is
$O(s^{\beta-1})$ at $s=0$ and
$O(s^{\beta-2})$ at infinity (the leading $\boldsymbol{K}_{m+1}/(s+\bar w)$
term is $O(s^{-1})$ and $s^{\beta-1}s^{-1}=s^{\beta-2}$), so the integral
converges absolutely for $0<\beta<1$. $\square$

### Lemma 2.3 (quadratic form on a finite Pick matrix)

Let $n\ge1$, let $z_1,\dots,z_n\in\mathbb C_+$ be pairwise distinct, and
let $c=(c_1,\dots,c_n)\in\mathbb C^n$. Put
$$
M_p:=\sum_{k=1}^{n}c_k\bar z_k^{\,p}\quad(p\ge0),\qquad
U(s):=\sum_{k=1}^{n}\frac{c_k}{s+\bar z_k}\quad(s>0).
\tag{2.11}
$$
For $m\ge0$ and $0<\beta<1$, put $\alpha=m+\beta$ and
$$
S_m(s):=\sum_{a=0}^{m}\overline{M_{m-a}}
  \sum_{l=0}^{a-1}(-s)^l M_{a-1-l},
\tag{2.12}
$$
where the inner sum is empty when $a=0$. Then
$$
Q_\alpha(Z;c):=c^*K_\alpha(Z)c
=\frac{\sin(\pi\beta)}{\pi}\int_0^\infty s^{\beta-1}
\left[S_m(s)+(-1)^m s^{m+1}|U(s)|^2\right]ds .
\tag{2.13}
$$

**Proof.** For $a\ge0$ put
$U_a(s):=\sum_{k=1}^{n}c_k\bar z_k^{a}/(s+\bar z_k)$. Polynomial division
gives
$$
\frac{\bar z^{a}}{s+\bar z}
 =\sum_{l=0}^{a-1}(-s)^l\bar z^{a-1-l}+\frac{(-s)^a}{s+\bar z},
\tag{2.14}
$$
hence
$$
U_a(s)=\sum_{l=0}^{a-1}(-s)^l M_{a-1-l}+(-s)^a U(s).
\tag{2.15}
$$
Insert (2.7) into (1.3) and sum. The first part of (2.7) gives
$$
\sum_{j,k=1}^{n}\bar c_jc_k\frac{\boldsymbol{K}_{m+1}(z_j,z_k)}{s+\bar z_k}
 =\sum_{a=0}^{m}\overline{M_{m-a}}\,U_a(s),
\tag{2.16}
$$
because
$\sum_j\bar c_j z_j^{m-a}=\overline{M_{m-a}}$ and
$\boldsymbol{K}_{m+1}(z_j,z_k)=\sum_{a=0}^{m}z_j^{m-a}\bar z_k^a$.
The second part gives
$$
\sum_{j,k=1}^{n}\bar c_jc_k
 \frac{z_j^{m+1}}{(s+z_j)(s+\bar z_k)}
 =\overline{U_{m+1}(s)}\,U(s).
\tag{2.17}
$$
Indeed,
$\overline{U_{m+1}(s)}=\sum_j\bar c_j z_j^{m+1}/(s+z_j)$.
Now insert (2.15) into (2.16) and subtract (2.17). The coefficient of $U(s)$
in (2.16) is
$\sum_{a=0}^{m}\overline{M_{m-a}}(-s)^a$, which is exactly the first part
of $\overline{U_{m+1}(s)}$ by (2.15); it cancels against the corresponding
term of (2.17). The remaining term from (2.17) is
$-(-s)^{m+1}|U(s)|^2=(-1)^m s^{m+1}|U(s)|^2$. This yields (2.13).
$\square$

---

## 3. The definite subspace and the upper index bounds

Let $m\ge1$ and recall $r=\lceil m/2\rceil$. For pairwise distinct
$z_1,\dots,z_n\in\mathbb C_+$ define
$$
V_r:=\bigl\{c\in\mathbb C^n:\ M_0=M_1=\cdots=M_{r-1}=0\bigr\}.
\tag{3.1}
$$
The map $c\mapsto(M_0,\dots,M_{r-1})$ is the evaluation of polynomials of
degree $<r$ at $\bar z_1,\dots,\bar z_n$; since the points are distinct,
its rank is $\min(n,r)$. Hence
$$
\dim_{\mathbb C} V_r\ge \max\{0,n-r\}.
\tag{3.2}
$$

### Lemma 3.1 (the form on $V_r$)

Let $m\ge1$, $r=\lceil m/2\rceil$, $0<\beta<1$, $\alpha=m+\beta$. For
every $c\in V_r$,
$$
Q_\alpha(Z;c)=(-1)^m\,\frac{\sin(\pi\beta)}{\pi}
 \int_0^\infty s^{\alpha}\,|U(s)|^2\,ds .
\tag{3.3}
$$
If $c\ne0$, the right-hand side is nonzero and has sign $(-1)^m$.

**Proof.** In each term of $S_m(s)$ in (2.12), one factor is
$M_{m-a}$ and the other is $M_{a-1-l}$. If $c\in V_r$, a term can be
nonzero only if $m-a\ge r$ and $a-1-l\ge r$. Adding these inequalities
gives $m-1-l\ge2r$. Since $l\ge0$, this implies $m-1\ge2r$, which is
impossible: for even $m$, $2r=m>m-1$; for odd $m$, $2r=m+1>m-1$.
Hence $S_m(s)\equiv0$ on $V_r$, and (2.13) reduces to (3.3) because
$s^{\beta-1}s^{m+1}=s^{m+\beta}=s^\alpha$. Finally, the functions
$s\mapsto(s+\bar z_k)^{-1}$, $k=1,\dots,n$, are linearly independent on
$(0,\infty)$: if $\sum_k c_k/(s+\bar z_k)\equiv0$, multiplying by
$\prod_{m}(s+\bar z_m)$ and evaluating at $s=-\bar z_j$ gives
$c_j\prod_{m\ne j}(\bar z_m-\bar z_j)=0$, so all $c_j=0$. Thus $U\not\equiv0$
for $c\ne0$, and the continuous nonnegative function $s^\alpha|U(s)|^2$ is
positive on a set of positive measure; its integral is nonzero (and finite,
as follows also from the finiteness of $Q_\alpha$ and the sign-definite
identity (3.3), or directly from the decay $U(s)=O(s^{-r-1})$). $\square$

### Corollary 3.2 (upper bounds)

Let $\alpha=m+\beta$ with $m\ge1$, $0<\beta<1$, and $r=\lceil m/2\rceil$.
For every $n$ and every pairwise distinct $Z\in\mathbb C_+^n$:
- if $m$ is even, then $n_-(K_\alpha(Z))\le r$ and, when $n\ge r$,
  $n_+(K_\alpha(Z))\ge n-r$;
- if $m$ is odd, then $n_+(K_\alpha(Z))\le r$ and, when $n\ge r$,
  $n_-(K_\alpha(Z))\ge n-r$.

**Proof.** If $n\ge r$, the subspace $V_r$ has dimension at least $n-r$.
By Lemma 3.1 it is positive definite for even $m$ and negative definite
for odd $m$. A negative definite subspace of dimension $d$ forces
$n_-\ge d$ and hence $n_+\le n-d$; a positive definite subspace of
dimension $d$ forces $n_+\ge d$ and $n_-\le n-d$. If $n<r$, the bounds
$n_\pm\le n<r$ are trivial. $\square$

---

## 4. Explicit witnesses attaining the finite index

### Lemma 4.1 (positive definiteness of the csc kernel)

Let $r\ge1$ and let $t_1,\dots,t_r\in(0,\pi/2)$ be pairwise distinct. Then
the real symmetric $r\times r$ matrix
$$
B=\bigl(B_{ij}\bigr)_{i,j=1}^r,\qquad B_{ij}:=\frac{1}{\sin(t_i+t_j)},
\tag{4.1}
$$
is positive definite.

**Proof.** Since $t_i,t_j\in(0,\pi/2)$ we have $t_i+t_j\in(0,\pi)$ and
$\sin(t_i+t_j)>0$. Put $x_i:=\cot t_i\in(0,\infty)$. Then
$\sin(t_i+t_j)=\sin t_i\sin t_j(\cot t_i+\cot t_j)$, so
$$
B_{ij}=\frac{1}{\sin t_i\sin t_j}\,\frac{1}{x_i+x_j}.
\tag{4.2}
$$
Using $\frac{1}{x_i+x_j}=\int_0^\infty e^{-(x_i+x_j)u}\,du$, we obtain for
every $c\in\mathbb C^r$
$$
\sum_{i,j=1}^r\bar c_i c_j B_{ij}
 =\int_0^\infty
 \left|\sum_{j=1}^r\frac{c_j}{\sin t_j}e^{-x_ju}\right|^2du\ \ge0 .
\tag{4.3}
$$
If the right-hand side vanishes, the Laplace transform of the finite
measure $\sum_j (c_j/\sin t_j)\delta_{x_j}$ vanishes on $(0,\infty)$,
hence $c_j=0$ for all $j$ because the $x_j$ are distinct. Thus the matrix
is positive definite. $\square$

### Lemma 4.2 (unit-circle kernel and explicit witnesses)

For $z_j=e^{i\theta_j}$, $z_k=e^{i\theta_k}$ with $\theta_j,\theta_k\in(0,\pi)$,
one has
$$
K_\alpha(e^{i\theta_j},e^{i\theta_k})
 =e^{i(\alpha-1)(\theta_j-\theta_k)/2}\,
  \frac{\sin\!\bigl(\alpha(\theta_j+\theta_k)/2\bigr)}
       {\sin\!\bigl((\theta_j+\theta_k)/2\bigr)} .
\tag{4.4}
$$
Let $m\ge1$ and $0<\beta<1$, $\alpha=m+\beta$.

**(a) $m=2r$ even.** With
$\theta_j:=\pi(2j-\tfrac12)/\alpha$, $j=1,\dots,r$, the matrix
$K_\alpha(e^{i\theta_1},\dots,e^{i\theta_r})$ is negative definite, of
inertia $(0,r,0)$.

**(b) $m=2r-1$ odd.** With
$\theta_j:=\pi(2j-\tfrac32)/\alpha$, $j=1,\dots,r$, the matrix
$K_\alpha(e^{i\theta_1},\dots,e^{i\theta_r})$ is positive definite, of
inertia $(r,0,0)$.

**Proof.** Formula (4.4) follows from
$e^{i\alpha\theta_j}-e^{-i\alpha\theta_k}
 =2ie^{i\alpha(\theta_j-\theta_k)/2}\sin(\alpha(\theta_j+\theta_k)/2)$
and the analogous formula for the denominator. Hence $K_\alpha(Z)$ is
congruent by the diagonal unitary matrix
$\operatorname{diag}(e^{i(\alpha-1)\theta_j/2})$ to the real symmetric
matrix
$$
S_{jk}:=\frac{\sin\!\bigl(\alpha(\theta_j+\theta_k)/2\bigr)}
             {\sin\!\bigl((\theta_j+\theta_k)/2\bigr)} .
\tag{4.5}
$$
(a) Let $m=2r$ and $a_j:=2j-\tfrac12$, so $\theta_j=\pi a_j/\alpha$ and
$a_j\in(0,\alpha)$ (as $a_r=m-\tfrac12<\alpha$). Put
$t_j:=\theta_j/2=\pi a_j/(2\alpha)\in(0,\pi/2)$. Then
$$
\frac{\alpha(\theta_j+\theta_k)}{2}
 =\frac{\pi(a_j+a_k)}{2},\qquad
\frac{\theta_j+\theta_k}{2}=t_j+t_k.
$$
Since $a_j+a_k=2(j+k)-1=2(j+k-1)+1$ is odd,
$$
\sin\frac{\pi(a_j+a_k)}{2}=(-1)^{j+k-1}=-(-1)^{j+k}.
$$
Therefore
$$
S_{jk}=-\frac{(-1)^{j+k}}{\sin(t_j+t_k)} .
\tag{4.6}
$$
Conjugating by the real diagonal orthogonal matrix
$\operatorname{diag}((-1)^j)$ gives $-B$ with
$B_{jk}=1/\sin(t_j+t_k)$. By Lemma 4.1, $B$ is positive definite, so $S$
(and hence $K_\alpha(Z)$) is negative definite of inertia $(0,r,0)$.

(b) Let $m=2r-1$ and $a_j:=2j-\tfrac32$, so $a_r=m-\tfrac12<\alpha$ and
again $t_j=\theta_j/2\in(0,\pi/2)$. Now
$a_j+a_k=2(j+k)-3=2(j+k-2)+1$ is odd, and
$$
\sin\frac{\pi(a_j+a_k)}{2}=(-1)^{j+k-2}=(-1)^{j+k}.
$$
Thus $S_{jk}=(-1)^{j+k}/\sin(t_j+t_k)$, and conjugation by
$\operatorname{diag}((-1)^j)$ gives $B$, positive definite. Hence $S$ and
$K_\alpha(Z)$ are positive definite of inertia $(r,0,0)$. $\square$

### Lemma 4.3 (infinite index by the boundary limit)

Let $\alpha=m+\beta$ with $m\ge0$, $0<\beta<1$. Fix any $n\ge1$ and any
$n$ pairwise distinct numbers $s_1,\dots,s_n>0$, and put
$z_j(\varepsilon):=-s_j+i\varepsilon$ with $\varepsilon>0$. Then, as
$\varepsilon\downarrow0$,
$$
K_\alpha(z_j(\varepsilon),z_j(\varepsilon))
 =\frac{s_j^\alpha\sin(\pi\alpha)}{\varepsilon}+O(1),
\tag{4.7}
$$
where $\sin(\pi\alpha)=(-1)^m\sin(\pi\beta)$, while for $j\ne k$
$$
K_\alpha(z_j(\varepsilon),z_k(\varepsilon))
 \longrightarrow
 \frac{s_j^\alpha e^{i\pi\alpha}-s_k^\alpha e^{-i\pi\alpha}}
      {s_k-s_j}\in\mathbb C
\tag{4.8}
$$
is bounded. Consequently:
- if $m$ is odd, then for every sufficiently small $\varepsilon>0$ the
  matrix $K_\alpha(z_1(\varepsilon),\dots,z_n(\varepsilon))$ is negative
  definite; hence $\kappa_-(f_\alpha)=\infty$;
- if $m$ is even, then for every sufficiently small $\varepsilon>0$ the
  same matrix is positive definite; hence $\kappa_+(f_\alpha)=\infty$.

**Proof.** For $z_j(\varepsilon)=-s_j+i\varepsilon$ we have
$\operatorname{Im}z_j(\varepsilon)=\varepsilon$ and
$\arg z_j(\varepsilon)\to\pi$. Hence
$K_\alpha(z_j(\varepsilon),z_j(\varepsilon))
 =\operatorname{Im}(z_j^\alpha)/\varepsilon
 =s_j^\alpha\sin(\pi\alpha)/\varepsilon+O(1)$,
which proves (4.7); the sign is the sign of $(-1)^m\sin(\pi\beta)$
because $0<\beta<1$ implies $\sin(\pi\beta)>0$. The off-diagonal formula
follows from $z_j(\varepsilon)^\alpha\to s_j^\alpha e^{i\pi\alpha}$
and $\overline{z_k(\varepsilon)^\alpha}\to s_k^\alpha e^{-i\pi\alpha}$,
with denominator $z_j(\varepsilon)-\bar z_k(\varepsilon)=s_k-s_j+i\varepsilon$.
Let $C$ be a common bound for all off-diagonal entries for small
$\varepsilon$. Then for $c\in\mathbb C^n$,
$$
Q_\alpha(Z(\varepsilon);c)
 =\sum_j|c_j|^2d_j+\sum_{j\ne k}\bar c_jc_kK_\alpha(z_j,z_k),
\qquad d_j:=K_\alpha(z_j,z_j).
$$
If $m$ is odd, then $d_j\to-\infty$; choosing $\varepsilon$ so small that
$d_j<-(n-1)C-1$ for all $j$ gives
$Q_\alpha(Z(\varepsilon);c)\le-(n-1)C\sum_j|c_j|^2
 +C\sum_{j\ne k}|c_j||c_k|+\sum_j|c_j|^2d_j$
$\le(\max_j d_j+(n-1)C)\sum_j|c_j|^2<0$ for $c\ne0$, since
$\sum_{j\ne k}|c_j||c_k|\le(n-1)\sum_j|c_j|^2$. The even case is the same
with positive diagonal $d_j\to+\infty$ and gives
$Q_\alpha(Z(\varepsilon);c)>0$ for $c\ne0$. Since $n$ is arbitrary, this
proves the infinite-index assertions. $\square$

### Proof of Theorem 1

Combine Corollary 3.2 (upper bounds and the index inequality), Lemma 4.2
(explicit witnesses attaining the finite index on $r$ points), and
Lemma 4.3 (infinite index for the opposite sign). For $m$ even,
$\kappa_-\ge r$ by Lemma 4.2(a) and $\kappa_-\le r$ by Corollary 3.2,
while $\kappa_+=\infty$ by Lemma 4.3; hence (1.4)–(1.5). For $m$ odd,
$\kappa_+\ge r$ by Lemma 4.2(b) and $\kappa_+\le r$ by Corollary 3.2,
while $\kappa_-=\infty$ by Lemma 4.3; hence (1.6)–(1.7). $\square$

---

## 5. Integer endpoints

For an integer $k\ge1$, the divided-difference formula gives
$$
K_k(z,w)=\frac{z^k-\bar w^k}{z-\bar w}
 =\sum_{a=0}^{k-1}z^{k-1-a}\bar w^a .
\tag{5.1}
$$
Let $J_k$ be the $k\times k$ reversal (anti-identity) matrix
$(J_k)_{ab}=1$ if $a+b=k-1$ and $0$ otherwise, and let
$v(z):=(z^{k-1},z^{k-2},\dots,1)^T$. Then
$$
K_k(z,w)=v(z)^TJ_k\,\overline{v(w)} .
\tag{5.2}
$$
Let $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ be pairwise distinct and let $V$
be the $n\times k$ matrix with rows $v(z_j)^T$. Then
$$
K_k(Z)=VJ_kV^* .
\tag{5.3}
$$
Since $z_j$ are distinct, any $k$ of them have an invertible Vandermonde
matrix in the basis $1,z,\dots,z^{k-1}$; hence
$\operatorname{rank}V=\min(n,k)$.

The reversal matrix $J_k$ is Hermitian, satisfies $J_k^2=I_k$, and its
eigenvalues are $+1$ with multiplicity $\lceil k/2\rceil$ and $-1$ with
multiplicity $\lfloor k/2\rfloor$ (the coordinate pairs $(e_a,e_{k-1-a})$
give one $+1$ and one $-1$ for $a<k-1-a$, and if $k$ is odd the middle
coordinate gives one more $+1$). Thus
$$
\operatorname{In}J_k=\Bigl(\Bigl\lceil\frac k2\Bigr\rceil,\,
 \Bigl\lfloor\frac k2\Bigr\rfloor,\,0\Bigr).
\tag{5.4}
$$

If $n\ge k$, $V$ has full column rank $k$; the form $c^*VJ_kV^*c$ is the
pullback of the nondegenerate form $J_k$ under the surjective map $V^*$,
hence $K_k(Z)$ has inertia (5.4) plus a kernel of dimension $n-k$, which is
(1.9). If $n<k$, $V$ has full row rank and $K_k(Z)$ is the restriction of
the form $J_k$ to an $n$-dimensional subspace of $\mathbb C^k$; by
Sylvester's law of inertia (or Cauchy interlacing), its positive and
negative indices are at most $\lceil k/2\rceil$ and
$\lfloor k/2\rfloor$. Taking $n=k$ (for instance $z_j=j+i$, $j=1,\dots,k$)
attains these values, because $V$ is then invertible. This proves (1.8)
and completes the proof of Theorem 2. $\square$

---

## 6. Endpoint behaviour, sharpness and comparison with the archive

1. **Recovery of the archived range.** For $m=0$ ($0<\alpha<1$), the
   formula (2.13) has $S_0\equiv0$ and $(-1)^0=+1$; Lemma 2.3 gives
   $Q_\alpha(Z;c)>0$ for all $c\ne0$, so $\kappa_-=0$ and
   $\kappa_+=\infty$. For $m=1$ ($1<\alpha<2$), Corollary 3.2 with $r=1$
   gives $n_+(K_\alpha(Z))\le1$; Lemma 4.3 with odd $m$ gives
   $\kappa_-=\infty$; the point $z=i$ has
   $K_\alpha(i,i)=\sin(\pi\alpha/2)>0$, so $\kappa_+=1$. The integers
   $k=1,2$ are included in Theorem 2 (and at $k=2$ give the archived
   $(1,1)$). These cases are quoted only as a consistency check and are
   not new.
2. **Integers are discontinuity points.** As $\alpha\downarrow k$
   ($k$ even), the finite negative index stays $k/2$ while the positive
   index jumps from finite to infinite; as $\alpha\uparrow k$ from below,
   the same pattern is read from the table. For $k$ odd the roles of the
   signs are exchanged. This is a genuine feature of the boundary symbol
   degeneracy at integer orders, where $\sin(\pi\alpha)=0$ but
   $K_k(z,w)\not\equiv0$ (for $k\ge2$).
3. **Sharpness of the index bounds.** The bounds in (1.5) and (1.7) are
   attained in both directions: the subspace estimates give
   $n_\pm\le r$, and the explicit $r$-point unit-circle configurations
   give the opposite index $r$ with no zero eigenvalues. The boundary
   configurations of Lemma 4.3 show that the remaining index is unbounded
   with $n$; hence it cannot be finite.
4. **Explicit witnesses.** All witnesses are explicit:
   - finite index (even $m=2r$): $z_j=e^{i\pi(2j-1/2)/\alpha}$,
     $j=1,\dots,r$;
   - finite index (odd $m=2r-1$): $z_j=e^{i\pi(2j-3/2)/\alpha}$,
     $j=1,\dots,r$;
   - infinite index: $z_j(\varepsilon)=-s_j+i\varepsilon$ with distinct
     $s_j>0$ and $\varepsilon>0$ small (e.g. $s_j=j$).

---

## 7. Scope, limitations, and what is not claimed

1. **Branch-cut scope.** The statements concern the Hermitian kernels
   $K_{z^\alpha}$ on $\mathbb C_+\times\mathbb C_+$ and their finite Pick
   matrices. No claim is made that $z^\alpha$ or $-z^\alpha$ belongs to a
   meromorphic generalized Nevanlinna class on
   $\mathbb C\setminus\mathbb R$, since $z^\alpha$ has a branch cut on
   $(-\infty,0]$ and non-real boundary values there.
2. **No operator realization or physical claim.** No self-adjoint relation
   in a Pontryagin space, no Weyl-function realization, and no
   quantum-field, ghost or reflection-positivity interpretation is
   claimed. The result is an exact finite-dimensional Pick-kernel index
   statement.
3. **Parameter range.** The theorem covers all real $\alpha>0$. The
   endpoint $\alpha=0$ is degenerate ($f\equiv1$, $K\equiv0$ on
   $\mathbb C_+$ is not defined by the same formula as a nonzero kernel)
   and is not treated; negative or complex $\alpha$ are not treated.
   Orders $\alpha<2$ are only recalled from the archive.
4. **What index is asserted.** $\kappa_\pm(f_\alpha)=\infty$ means that
   finite Pick matrices of the kernel have arbitrarily many eigenvalues of
   the indicated sign as $n$ grows; it is not a statement about the
   spectrum of a single compact or bounded operator.
5. **Verification versus proof.** `verify.py` checks algebraic identities,
   integral representations and finite matrix inertias numerically and
   symbolically; the proof of Theorems 1–2 is the analytic argument of
   Sections 2–5.
6. **No literature-priority claim.** The Beta representation for
   $0<\alpha<1$ and the finite-dimensional Pick-kernel definitions are
   classical/archived; the classification for $\alpha>2$, the integral
   identity (2.7), the moment formula (2.13) and the csc-kernel
   witnesses are the new content here.

---

## 8. Deterministic verification

`verify.py` uses `mpmath` at 80 decimal digits and `sympy` for exact
algebra. It checks:

1. the Beta/integral identity (2.7) for several $m,\beta,z,w$;
2. the moment formula (2.13) on $V_r$ and the sign of the right-hand side
   (including a direct numerical quadrature comparison);
3. the csc-kernel identity (4.2) and positive definiteness of
   $B_{ij}=1/\sin(t_i+t_j)$;
4. the unit-circle formula (4.4) and the explicit midpoint witnesses of
   Lemma 4.2 for $m=1,\dots,8$ and several $\beta$ (negative definite for
   even $m$, positive definite for odd $m$);
5. the upper index bounds (1.5), (1.7) on deterministic configurations
   across all intervals $m=2,3,4,5,6$;
6. the boundary-limit witnesses of Lemma 4.3 (positive definite for even
   $m$, negative definite for odd $m$, arbitrary $n$);
7. the integer formulas (5.3), (5.4), the Vandermonde rank and the exact
   inertia (1.9) for $k=3,4,5,6$ and $n\ge k$;
8. consistency with the archived table for $0<\alpha\le2$.

The last line of `verify_output.txt` is `ALL CHECKS PASSED`.
