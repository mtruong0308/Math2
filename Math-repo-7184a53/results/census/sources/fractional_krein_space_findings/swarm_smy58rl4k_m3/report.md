# Krein–Langer index of the fractional power kernel $z^\alpha$

**Swarm `smy58rl4k`, member `m3`, direction `d3`.**

**Status.** Complete proof of Theorem 1 and its corollaries for all
$0<\alpha\le 2$. The deterministic verification script `verify.py`
(151 checks, exact sympy identities plus 80-digit mpmath arithmetic)
ends in `ALL CHECKS PASSED`; its saved output is `verify_output.txt`.
Imported/archived inputs are separated in `sources.md`; no
literature-priority claim is made.

---

## 1. Definitions and statement

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$ and let
$z^\alpha=\exp(\alpha\operatorname{Log}z)$ be the principal branch,
$\operatorname{Arg}z\in(-\pi,\pi)$.

For a holomorphic $f:\mathbb C_+\to\mathbb C$ define the Hermitian
kernel
$$
K_f(z,w):=\frac{f(z)-\overline{f(w)}}{z-\bar w},\qquad z,w\in\mathbb C_+,
\qquad
K_f(z,z):=\frac{\operatorname{Im}f(z)}{\operatorname{Im}z}.
\tag{1.1}
$$
Since $z-\bar w\neq0$ for $z,w\in\mathbb C_+$, and
$\overline{K_f(w,z)}=K_f(z,w)$, the $n\times n$ matrix
$$
K_f(Z):=\bigl(K_f(z_j,z_k)\bigr)_{j,k=1}^n,
\qquad Z=(z_1,\dots,z_n)\in\mathbb C_+^n,
\tag{1.2}
$$
is Hermitian for every finite tuple $Z$. For $c=(c_1,\dots,c_n)\in\mathbb C^n$
put
$$
Q_f(Z;c):=c^*K_f(Z)c=\sum_{j,k=1}^n\bar c_j c_kK_f(z_j,z_k).
\tag{1.3}
$$
Let $n_+(K_f(Z))$, $n_-(K_f(Z))$, $n_0(K_f(Z))$ be the numbers of
positive, negative and zero eigenvalues of $K_f(Z)$. Define the
positive and negative square indices
$$
\kappa_+(f):=\sup_{n,\;Z}n_+(K_f(Z)),\qquad
\kappa_-(f):=\sup_{n,\;Z}n_-(K_f(Z)),
\tag{1.4}
$$
where the suprema run over all $n\ge1$ and all $n$-tuples of pairwise
distinct points of $\mathbb C_+$. Equivalently, $\kappa_-(f)\le\kappa$
is the Krein–Langer negative-squares condition on $\mathbb C_+$: every
finite Pick matrix $K_f(Z)$ has at most $\kappa$ negative eigenvalues.

> **Branch-cut convention.** In the classical meromorphic setting
> (Krein–Langer), a generalized Nevanlinna function is required to be
> meromorphic on $\mathbb C\setminus\mathbb R$ and real-symmetric, and
> its kernel is tested on its domain of holomorphy. The function
> $f_\alpha(z)=z^\alpha$ has a branch cut on $(-\infty,0]$ and is not
> real on $(-\infty,0)$; we therefore state and prove the index
> statements for the kernel on $\mathbb C_+$ only, and make no claim of
> meromorphic extendability to $\mathbb C\setminus\mathbb R$.

### Theorem 1 (index of the fractional power kernel)

Let $f_\alpha(z)=z^\alpha$ on $\mathbb C_+$ (principal branch) and let
$K_\alpha:=K_{f_\alpha}$. Then:

**(a) $0<\alpha<1$.** For every $n\ge1$ and every pairwise distinct
$Z\in\mathbb C_+^n$, the matrix $K_\alpha(Z)$ is positive definite.
Hence
$$
\kappa_+(f_\alpha)=\infty,\qquad \kappa_-(f_\alpha)=0.
\tag{1.5}
$$

**(b) $\alpha=1$.** $K_1(z,w)\equiv1$. For every $n\ge1$,
$K_1(Z)$ has inertia $(1,0,n-1)$, and
$$
\kappa_+(f_1)=1,\qquad \kappa_-(f_1)=0.
\tag{1.6}
$$

**(c) $1<\alpha<2$.** For every $n\ge1$ and every pairwise distinct
$Z\in\mathbb C_+^n$,
$$
n_+(K_\alpha(Z))\le1,\qquad n_-(K_\alpha(Z))\ge n-1.
\tag{1.7}
$$
Moreover, for every $n\ge1$ there exists $Z\in\mathbb C_+^n$ for which
$K_\alpha(Z)$ is strictly negative definite, i.e.
$(n_+,n_-,n_0)=(0,n,0)$. At the single point $z=i$,
$$
K_\alpha(i,i)=\sin\frac{\pi\alpha}{2}>0.
\tag{1.8}
$$
Consequently
$$
\kappa_+(f_\alpha)=1,\qquad \kappa_-(f_\alpha)=\infty.
\tag{1.9}
$$
Equivalently, the kernel of $-f_\alpha$ (which is $-K_\alpha$) has
$$
\kappa_-(-f_\alpha)=1,\qquad \kappa_+(-f_\alpha)=\infty:
\tag{1.10}
$$
$-f_\alpha$ has exactly one negative square, while $f_\alpha$ has
infinitely many negative squares.

**(d) $\alpha=2$.** $K_2(z,w)=z+\bar w$. For every $n\ge2$ and every
pairwise distinct $Z\in\mathbb C_+^n$, $K_2(Z)$ has inertia
$(1,1,n-2)$; for $n=1$, $K_2(z,z)=2\operatorname{Re}z$. Hence
$$
\kappa_+(f_2)=\kappa_-(f_2)=1.
\tag{1.11}
$$

The index table is therefore

| $\alpha$ | $\kappa_+(f_\alpha)$ | $\kappa_-(f_\alpha)$ | inertia for $n$ distinct points |
|---|---|---|---|
| $0<\alpha<1$ | $\infty$ | $0$ | $(n,0,0)$ (positive definite) |
| $\alpha=1$ | $1$ | $0$ | $(1,0,n-1)$ |
| $1<\alpha<2$ | $1$ | $\infty$ | $n_+\le1$, $n_-\ge n-1$; $(0,n,0)$ occurs |
| $\alpha=2$ | $1$ | $1$ | $(1,1,n-2)$ for $n\ge2$ |

### Corollary 1.1 (explicit integral representations)

For $z,w\in\mathbb C_+$:
$$
K_\alpha(z,w)=\frac{\sin\pi\alpha}{\pi}\int_0^\infty
  \frac{s^\alpha}{(s+z)(s+\bar w)}\,ds,
  \qquad 0<\alpha<1,
\tag{1.12}
$$
and, with
$$
\lambda_\alpha:=-\frac{\sin\pi\alpha}{\pi}
 =\frac{\sin(\pi(\alpha-1))}{\pi}>0,
\qquad a_\alpha:=\sin\frac{\pi\alpha}{2}>0,
\qquad 1<\alpha<2,
\tag{1.13}
$$
$$
K_\alpha(z,w)=a_\alpha-\lambda_\alpha\int_0^\infty s^\alpha
 \left[\frac{1}{(s+z)(s+\bar w)}-\frac{1}{1+s^2}\right]ds.
\tag{1.14}
$$
Equivalently, the un-subtracted absolutely convergent form is
$$
K_\alpha(z,w)=\frac{\sin(\pi(\alpha-1))}{\pi}\int_0^\infty
 \left[s^{\alpha-2}-\frac{s^\alpha}{(s+z)(s+\bar w)}\right]ds,
 \qquad 1<\alpha<2.
\tag{1.15}
$$

### Corollary 1.2 (Pontryagin-space reading)

For $1<\alpha<2$, every finite Pick form $K_\alpha(Z)$ on $\mathbb C^n$
is a Pontryagin (indefinite) form with at most one positive square and
at least $n-1$ negative squares. Its positive index is uniformly $1$,
while its negative index is unbounded with $n$; in particular no fixed
finite Pontryagin index (negative index) bounds $K_\alpha(Z)$ for all
$n$. Passing from $f_\alpha$ to $-f_\alpha$ interchanges the two
indices and produces the Krein–Langer index $1$ on $\mathbb C_+$.

---

## 2. Proofs

We use the following standard facts: the Beta integral
$$
\int_0^\infty \frac{u^{\beta-1}}{1+u}\,du=\frac{\pi}{\sin(\pi\beta)},
\qquad 0<\beta<1,
\tag{2.1}
$$
Sylvester's law of inertia (the maximal dimension of a subspace on
which a Hermitian form is negative definite equals the number of its
negative eigenvalues), and the elementary partial-fraction argument
recorded in Lemma 2.3 below.

### Lemma 2.1 (Beta representation for $0<\beta<1$)

For $0<\beta<1$ and $z\in\mathbb C\setminus(-\infty,0]$,
$$
z^\beta=\frac{\sin\pi\beta}{\pi}\int_0^\infty
  s^{\beta-1}\frac{z}{s+z}\,ds.
\tag{2.2}
$$
The integral is absolutely convergent.

**Proof.** For $z>0$ substitute $s=zu$: the right-hand side becomes
$\frac{\sin\pi\beta}{\pi}z^\beta\int_0^\infty u^{\beta-1}/(1+u)\,du
=z^\beta$ by (2.1). Near $s=0$ the integrand is $O(s^{\beta-1})$ and
near $s=\infty$ it is $O(s^{\beta-2})$, both integrable for
$0<\beta<1$; moreover the integral depends holomorphically on
$z\in\mathbb C\setminus(-\infty,0]$. Both sides are holomorphic on
this connected slit domain and agree on $(0,\infty)$, hence agree
everywhere. $\square$

### Lemma 2.2 (kernel formula for $0<\beta<1$)

For $z,w\in\mathbb C_+$ and $0<\beta<1$,
$$
K_{z^\beta}(z,w)=\frac{\sin\pi\beta}{\pi}\int_0^\infty
 \frac{s^\beta}{(s+z)(s+\bar w)}\,ds.
\tag{2.3}
$$

**Proof.** Apply (2.2) to $z^\beta$ and to $\bar w^\beta$ and use
$$
\frac{1}{z-\bar w}\left[\frac{z}{s+z}-\frac{\bar w}{s+\bar w}\right]
=\frac{s}{(s+z)(s+\bar w)}.
\tag{2.4}
$$
Interchanging the finite linear combination with the absolutely
convergent integral gives (2.3). $\square$

### Lemma 2.3 (linear independence of Cauchy kernels)

Let $z_1,\dots,z_n\in\mathbb C_+$ be pairwise distinct. If
$\sum_{j=1}^n a_j/(s+z_j)=0$ for all $s>0$, then $a_1=\dots=a_n=0$.

**Proof.** Multiply by $\prod_{m=1}^n(s+z_m)$ and evaluate the
resulting polynomial identity at $s=-z_j$; this gives
$a_j\prod_{m\ne j}(z_m-z_j)=0$, hence $a_j=0$. $\square$

### Proposition 2.4 (the range $0<\alpha<1$)

Let $0<\alpha<1$. For every pairwise distinct $Z\in\mathbb C_+^n$ and
every $c\in\mathbb C^n\setminus\{0\}$,
$$
Q_{f_\alpha}(Z;c)
 =\frac{\sin\pi\alpha}{\pi}\int_0^\infty s^\alpha
  \left|\sum_{j=1}^n\frac{\bar c_j}{s+z_j}\right|^2ds>0.
\tag{2.5}
$$
Consequently $K_\alpha(Z)$ is positive definite, and
$\kappa_+(f_\alpha)=\infty$, $\kappa_-(f_\alpha)=0$.

**Proof.** Insert (2.3) with $\beta=\alpha$ into (1.3). The integrand
is nonnegative, and it is not identically zero for $c\ne0$ by Lemma
2.3. Since $s^\alpha|u(s)|^2=O(s^{\alpha-2})$ at infinity and
$O(s^\alpha)$ at zero, the integral is finite and positive. Positive
definiteness for arbitrarily large $n$ gives the two index values.
$\square$

### Lemma 2.5 (kernel formula for $1<\alpha<2$)

Let $1<\alpha<2$, $\beta=\alpha-1\in(0,1)$, and put
$$
\lambda_\alpha:=\frac{\sin(\pi(\alpha-1))}{\pi}
=-\frac{\sin(\pi\alpha)}{\pi}>0.
\tag{2.6}
$$
For all $z,w\in\mathbb C_+$, (1.15) and (1.14) hold, with
$a_\alpha=\sin(\pi\alpha/2)$.

**Proof.** Write $h(z)=z^\beta$, so that $z^\alpha=z\,h(z)$ and
$h(\bar w)=\overline{h(w)}$. Algebraically,
$$
K_{z h}(z,w):=\frac{zh(z)-\bar w h(\bar w)}{z-\bar w}
 =h(\bar w)+z\,\frac{h(z)-h(\bar w)}{z-\bar w}
 =h(\bar w)+zK_h(z,w).
\tag{2.7}
$$
Use (2.2) at $\bar w$ and (2.3) for $K_h$:
$$
\begin{aligned}
K_\alpha(z,w)
&=\frac{\sin\pi\beta}{\pi}\int_0^\infty\left[
   s^{\beta-1}\frac{\bar w}{s+\bar w}
   +s^{\beta-1}\frac{zs}{(s+z)(s+\bar w)}\right]ds\\
&=\frac{\sin\pi\beta}{\pi}\int_0^\infty s^{\beta-1}
   \frac{\bar w(s+z)+zs}{(s+z)(s+\bar w)}\,ds\\
&=\frac{\sin\pi\beta}{\pi}\int_0^\infty s^{\beta-1}
   \left[1-\frac{s^2}{(s+z)(s+\bar w)}\right]ds\\
&=\frac{\sin\pi\beta}{\pi}\int_0^\infty
   \left[s^{\alpha-2}-\frac{s^\alpha}{(s+z)(s+\bar w)}\right]ds.
\end{aligned}
\tag{2.8}
$$
The final integrand is $O(s^{\alpha-2})$ at zero (integrable since
$\alpha>1$) and
$$
s^{\alpha-2}-\frac{s^\alpha}{(s+z)(s+\bar w)}
 =s^{\alpha-2}\frac{s(z+\bar w)+z\bar w}{(s+z)(s+\bar w)}
 =O(s^{\alpha-3})
\tag{2.9}
$$
at infinity (integrable since $\alpha<2$), so the integral is
absolutely convergent and equals (1.15).

To pass to (1.14), split
$$
s^{\alpha-2}-\frac{s^\alpha}{(s+z)(s+\bar w)}
 =\left[s^{\alpha-2}-\frac{s^\alpha}{1+s^2}\right]
 +s^\alpha\left[\frac{1}{1+s^2}
  -\frac{1}{(s+z)(s+\bar w)}\right].
\tag{2.10}
$$
The second bracket times $s^\alpha$ is $O(s^{\alpha-3})$ at infinity
and $O(s^\alpha)$ at zero, hence integrable, while
$$
\int_0^\infty\left[s^{\alpha-2}-\frac{s^\alpha}{1+s^2}\right]ds
 =\int_0^\infty\frac{s^{\alpha-2}}{1+s^2}\,ds
 =\frac{\pi}{2\sin\bigl(\pi(\alpha-1)/2\bigr)}.
\tag{2.11}
$$
Multiplying by $\sin(\pi(\alpha-1))/\pi$ gives
$$
\frac{\sin(\pi(\alpha-1))}{2\sin\bigl(\pi(\alpha-1)/2\bigr)}
 =\cos\frac{\pi(\alpha-1)}{2}
 =\sin\frac{\pi\alpha}{2}=a_\alpha.
\tag{2.12}
$$
This proves (1.14). $\square$

### Lemma 2.6 (quadratic form on the hyperplane $\sigma=0$)

Let $1<\alpha<2$, let $z_1,\dots,z_n\in\mathbb C_+$ be pairwise
distinct, and let $c\in\mathbb C^n$ satisfy
$\sigma:=\sum_{j=1}^n c_j=0$. Put
$$
u_c(s):=\sum_{j=1}^n\frac{\bar c_j}{s+z_j}.
\tag{2.13}
$$
Then
$$
Q_{f_\alpha}(Z;c)
 =-\lambda_\alpha\int_0^\infty s^\alpha|u_c(s)|^2\,ds.
\tag{2.14}
$$
If $c\ne0$, the right-hand side is strictly negative.

**Proof.** Insert (1.14) into (1.3):
$$
Q_{f_\alpha}(Z;c)
 =a_\alpha|\sigma|^2-\lambda_\alpha\int_0^\infty s^\alpha
  \left[\,\sum_{j,k=1}^n\frac{\bar c_j c_k}
        {(s+z_j)(s+\bar z_k)}
   -\frac{|\sigma|^2}{1+s^2}\right]ds .
\tag{2.15}
$$
The double sum equals
$\left(\sum_j\bar c_j/(s+z_j)\right)
 \left(\sum_k c_k/(s+\bar z_k)\right)=|u_c(s)|^2$.
With $\sigma=0$ this gives (2.14). If $u_c\equiv0$ on $(0,\infty)$,
Lemma 2.3 gives $c=0$; hence for $c\ne0$ the continuous nonnegative
integrand is positive on a set of positive measure. $\square$

### Lemma 2.7 (one-line inertia consequence)

Let $H$ be an $n\times n$ Hermitian matrix and let $Q(c)=c^*Hc$. If
there is a subspace $V\subset\mathbb C^n$ of dimension $n-1$ on which
$Q$ is negative definite, then
$$
n_+(H)\le1,\qquad n_-(H)\ge n-1.
\tag{2.16}
$$

**Proof.** By Sylvester's law, $n_-(H)$ is the maximal dimension of a
subspace on which $Q$ is negative definite; hence $n_-(H)\ge n-1$.
Since $n_++n_-+n_0=n$, this implies $n_+(H)\le1$. $\square$

### Lemma 2.8 (strictly negative definite configurations)

Fix $1<\alpha<2$ and $n\ge1$. Then there exists
$Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ such that $K_\alpha(Z)$ is
negative definite.

**Proof.** Fix distinct negative numbers $t_1,\dots,t_n<0$ and put
$z_j(\varepsilon)=t_j+i\varepsilon$, $\varepsilon>0$. Since
$\operatorname{Im}z_j(\varepsilon)=\varepsilon$,
$$
K_\alpha(z_j(\varepsilon),z_j(\varepsilon))
 =\frac{\operatorname{Im}\bigl(z_j(\varepsilon)^\alpha\bigr)}{\varepsilon},
 \qquad
 \operatorname{Im}\bigl(z_j(\varepsilon)^\alpha\bigr)
 \longrightarrow |t_j|^\alpha\sin(\pi\alpha)<0
 \quad(\varepsilon\downarrow0).
\tag{2.17}
$$
Because $\sin(\pi\alpha)<0$ for $1<\alpha<2$, all diagonal entries
tend to $-\infty$ like a negative constant divided by $\varepsilon$.
For $j\ne k$,
$$
K_\alpha(z_j,z_k)
 =\frac{z_j(\varepsilon)^\alpha-\overline{z_k(\varepsilon)^\alpha}}
        {z_j(\varepsilon)-\bar z_k(\varepsilon)}
 \longrightarrow
 \frac{|t_j|^\alpha e^{i\pi\alpha}-|t_k|^\alpha e^{-i\pi\alpha}}
      {t_j-t_k},
\tag{2.18}
$$
which is finite since $t_j\ne t_k$; hence the off-diagonal entries are
uniformly bounded for small $\varepsilon$. Writing
$d_j:=K_\alpha(z_j,z_j)$ and choosing $\varepsilon$ so small that
$d_j<0$ and $\max_jd_j+C(n-1)<0$ (where $C$ bounds all off-diagonal
moduli), we get for every $c\in\mathbb C^n$
$$
Q(Z;c)=\sum_j|c_j|^2d_j+\sum_{j\ne k}\bar c_jc_kK_\alpha(z_j,z_k)
 \le\bigl(\max_jd_j+C(n-1)\bigr)\sum_j|c_j|^2\le0,
\tag{2.19}
$$
with strict inequality for $c\ne0$. Thus $K_\alpha(Z)$ is negative
definite. $\square$

### Proof of Theorem 1

**(a)** This is Proposition 2.4.

**(b)** For $\alpha=1$, $f_1(z)=z$, so
$K_1(z,w)=(z-\bar w)/(z-\bar w)=1$. Thus $K_1(Z)=\mathbf 1\mathbf 1^*$
has rank $1$ and inertia $(1,0,n-1)$.

**(c)** Fix $1<\alpha<2$ and pairwise distinct $Z\in\mathbb C_+^n$.
The hyperplane $V=\{c\in\mathbb C^n:\sum_jc_j=0\}$ has dimension
$n-1$, and by Lemma 2.6, $Q_{f_\alpha}(Z;c)<0$ for all
$c\in V\setminus\{0\}$. Lemma 2.7 gives (1.7). At $n=1$ and $z=i$,
$$
K_\alpha(i,i)=\frac{i^\alpha-\overline{i^\alpha}}{i-\bar i}
 =\operatorname{Im}(e^{i\pi\alpha/2})
 =\sin\frac{\pi\alpha}{2}>0,
\tag{2.20}
$$
so $\kappa_+(f_\alpha)\ge1$; combined with the upper bound $n_+\le1$
from (1.7), this gives $\kappa_+(f_\alpha)=1$. Taking $n$ arbitrary in
(1.7) gives $\kappa_-(f_\alpha)=\infty$, and Lemma 2.8 shows in
addition that the extreme signature $(0,n)$ occurs for every $n$.
Since $K_{-f_\alpha}=-K_{f_\alpha}$, the positive and negative
eigenvalues are interchanged, yielding (1.10).

**(d)** For $\alpha=2$,
$$
K_2(z,w)=\frac{z^2-\bar w^2}{z-\bar w}=z+\bar w.
\tag{2.21}
$$
For $c\in\mathbb C^n$, put $\sigma=\sum_jc_j$ and
$\tau=\sum_jc_j\bar z_j$. Then
$$
Q_{f_2}(Z;c)
 =\sum_{j,k}\bar c_jc_k(z_j+\bar z_k)
 =\sigma\bar\tau+\bar\sigma\tau
 =2\operatorname{Re}(\sigma\bar\tau).
\tag{2.22}
$$
If $n\ge2$ and the $z_j$ are pairwise distinct, the linear map
$c\mapsto(\sigma,\tau)$ from $\mathbb C^n$ to $\mathbb C^2$ is
surjective (the vectors $(1,\dots,1)$ and
$(\bar z_1,\dots,\bar z_n)$ are linearly independent). The Hermitian
form $2\operatorname{Re}(\sigma\bar\tau)$ on $\mathbb C^2$ has matrix
$\begin{pmatrix}0&1\\1&0\end{pmatrix}$ and signature $(1,1)$; hence
$K_2(Z)$ has inertia $(1,1,n-2)$. For $n=1$,
$K_2(z,z)=2\operatorname{Re}z$, so both signs occur and
$\kappa_+(f_2)=\kappa_-(f_2)=1$. $\square$

---

## 3. Scope, limitations, and what is not claimed

1. **Branch-cut scope.** The theorem concerns the Hermitian kernel
   $K_{f_\alpha}$ on $\mathbb C_+$, equivalently the family of finite
   Pick matrices $K_\alpha(Z)$. We do not claim that $f_\alpha$ or
   $-f_\alpha$ belongs to the classical meromorphic generalized
   Nevanlinna class $N_\kappa(\mathbb C\setminus\mathbb R)$, because
   $f_\alpha$ has a branch cut on $(-\infty,0]$ and non-real boundary
   values there. Only the negative-squares condition on $\mathbb C_+$
   is proved.
2. **No operator realization.** No self-adjoint relation in a
   Pontryagin space is constructed here, and no Weyl-function
   realization theorem is claimed. The result is the exact
   finite-dimensional (Pick-kernel) index computation that underlies
   such a realization problem.
3. **Parameter range.** The classification is complete for
   $0<\alpha\le2$. No assertions are made for $\alpha\le0$ or
   $\alpha>2$.
4. **Verification versus proof.** `verify.py` is a deterministic
   consistency check of the algebraic identities, of the integral
   representations and of finite Pick-matrix inertias; the proof of
   Theorem 1 is the analytic argument of Section 2, not the numerical
   computation.
5. **No priority claim.** No literature-priority statement is made.

---

## 4. Relation to archived work

* The archived QFT volume (`results/fractional_qft_string_findings.tex`,
  Theorem `p2:thm:ghost`, and its Part II discussion) proves that the
  Lorentz-covariant fractional scalar has the formal Källén–Lehmann
  weight
  $\rho_\alpha(m^2)=\frac{\sin(\pi\alpha)}{\pi}(m^2)^{-\alpha}$,
  positive for $0<\alpha<1$ and negative (ghost) for $1<\alpha<2$.
  That is a statement about a spectral density in $m^2$. The present
  result is a different object: the Hermitian Pick kernel of the
  complex power $z^\alpha$ itself. Its index table has a sharp change
  at the same point $\alpha=1$: positive-definiteness
  ($\kappa_+= \infty$, $\kappa_-=0$) for $0<\alpha<1$, and one
  positive square plus infinitely many negative squares
  ($\kappa_+=1$, $\kappa_-=\infty$) for $1<\alpha<2$.
* The archived Volume I open problems
  (`results/relativistic_mechanics_findings.tex`, items
  “Quantum positivity/ghosts” and “Branch/pole prescriptions for
  mass-shell fractional equations”) call for Krein/Hilbert-space
  analysis and branch prescriptions. The present theorem supplies one
  exact piece of branch-cut functional-analytic data: the
  Krein–Langer negative-squares index of the principal branch
  $z^\alpha$ on $\mathbb C_+$.
* Open problem 8 of the QFT volume asks for the boundary between
  positive-metric and Krein-space models. The kernel index above gives
  a sharp boundary at $\alpha=1$ for the fractional power kernel:
  finite negative-squares index is impossible on the ghost side
  $1<\alpha<2$, while passing to $-f_\alpha$ produces index $1$.
* Part VI of `results/fractional_operator_spectral_theory_findings.tex`
  uses Krein–Hamburger moment theory to reconstruct a compactly
  supported positive spectral measure (fractional discrete Jacobi
  operators). That is a Hamburger/Stieltjes moment problem for a
  positive measure; it is distinct from the generalized
  Nevanlinna/Krein–Langer kernel index of $z^\alpha$ proved here. A
  search of the archived fractional reports found no prior
  generalized Nevanlinna / Krein–Langer index statement for $z^\alpha$.

---

## 5. Verification summary

`verify.py` runs 151 checks and ends in `ALL CHECKS PASSED`
(`verify_output.txt`). All arithmetic uses `mpmath` at 80 decimal
digits; algebraic identities are checked exactly with `sympy`.

* **S1–S6 (exact symbolic):** divided-difference identities, the
  decomposition $K_{zh}=h(\bar w)+zK_h$, the stable subtraction
  numerator, and the constants
  $\lambda_\alpha=\sin(\pi(\alpha-1))/\pi=-\sin(\pi\alpha)/\pi$ and
  $a_\alpha=\sin(\pi\alpha/2)$.
* **C1:** For $\alpha\in\{0.2,0.5,0.8\}$, verification of (1.12)
  (maximum error $1.26\times10^{-58}$) and positive definiteness of
  $K_\alpha(Z)$ for $n=2,4,6$.
* **C2:** For
  $\alpha\in\{1.05,1.2,1.4,1.5,1.6,1.75,1.9,1.99\}$, verification of
  (1.14) (maximum error $1.03\times10^{-54}$) and positivity of
  $\lambda_\alpha$, $a_\alpha$.
* **C3:** For $\alpha\in\{1.05,1.3,1.5,1.7,1.95\}$, verification of the
  hyperplane identity (2.14) with errors at most $3.9\times10^{-47}$
  and strict negativity.
* **C4:** Inertia bounds (1.7) for the eight ghost-range $\alpha$'s,
  three deterministic configurations and $n=2,4,6$; and
  $K_\alpha(i,i)=\sin(\pi\alpha/2)>0$.
* **C5:** Strictly negative definite witnesses
  $z_j=-(j+1)+i\varepsilon$ for $\alpha\in\{1.05,1.25,1.5,1.75,1.95\}$,
  $\varepsilon\in\{10^{-2},10^{-3}\}$ and $n=2,4,6$.
* **C6–C7:** The endpoints: $K_1\equiv1$ with inertia $(1,0,n-1)$;
  $K_2(z,w)=z+\bar w$ with inertia $(1,1,n-2)$ for $n=2,4,6$ and
  $K_2(1+i,1+i)=2$, $K_2(-1+i,-1+i)=-2$.
* **C8:** The diagonal formula
  $K_\alpha(z,z)=\operatorname{Im}(z^\alpha)/\operatorname{Im}z$.

The saved output `verify_output.txt` contains 151 `[PASS]` lines, zero
`[FAIL]` lines, and ends with `ALL CHECKS PASSED`.
