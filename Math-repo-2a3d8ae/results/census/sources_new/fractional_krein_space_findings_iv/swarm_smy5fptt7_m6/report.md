# Krein–Langer indices of weighted block 2×2 fractional Pick kernels

**Member `m6`, swarm `smy5fptt7`, direction `d3`.**

**Status.** This report proves a complete classification (Theorems 1 and 2
below) of the Krein–Langer positive and negative indices of a weighted scalar
$2\times2$ fractional Pick kernel and of its arbitrary rectangular block
extension. The proof is elementary and complete, the thresholds and endpoints
are explicit, and the deterministic script `verify.py` (saved output in
`verify_output.txt`, 132 checks ending in `ALL CHECKS PASSED`) corroborates the
identities and finite inertia counts. Archived inputs, classical tools and new
material are separated in `sources.md`. No literature-priority claim is made.

---

## 1. Setting, definitions and statements

### 1.1 Pick kernels and their indices

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$. For a holomorphic
matrix function $F:\mathbb C_+\to\mathbb C^{d\times d}$, define
$$
K_F(z,w):=\frac{F(z)-F(w)^*}{z-\bar w},\qquad z,w\in\mathbb C_+,
\tag{1.1}
$$
where $F(w)^*=\overline{F(w)}^{\,T}$ and the diagonal value is the limit
$w\to z$. For pairwise distinct $z_1,\dots,z_N\in\mathbb C_+$, let
$$
\mathcal K_F(Z):=\bigl(K_F(z_j,z_k)\bigr)_{j,k=1}^{N}\in
\mathbb C^{dN\times dN},
\qquad Z=(z_1,\dots,z_N).
\tag{1.2}
$$
This is a Hermitian matrix. Let $n_+(A),n_-(A),n_0(A)$ count its positive,
negative and zero eigenvalues with multiplicity, and set
$$
\kappa_+(F):=\sup_{N\ge1,\;Z}n_+(\mathcal K_F(Z)),\qquad
\kappa_-(F):=\sup_{N\ge1,\;Z}n_-(\mathcal K_F(Z)),
\tag{1.3}
$$
with values in $\mathbb N_0\cup\{\infty\}$. This is the same convention as in
the archived scalar and $2\times2$ reports
(`results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md` and
`results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md`).

For $\alpha\in(0,2)$ let $z^\alpha=\exp(\alpha\Log z)$ with
$\operatorname{Arg}z\in(-\pi,\pi)$ and put
$$
K_\alpha(z,w):=\frac{z^\alpha-\bar w^\alpha}{z-\bar w}.
\tag{1.4}
$$
Thus $K_\alpha(z,z)=\operatorname{Im}(z^\alpha)/\operatorname{Im}z$ and
$K_1(z,w)\equiv1$.

For $a,b,c\in(0,2)$ and a real number $\sigma>0$, define the weighted scalar
$2\times2$ kernel by
$$
F_{a,b,c,\sigma}(z):=
\begin{pmatrix}
z^a & \sigma z^b\\
\sigma z^b & z^c
\end{pmatrix},\qquad z\in\mathbb C_+.
\tag{1.5}
$$
Then
$$
K_{F_{a,b,c,\sigma}}(z,w)=
\begin{pmatrix}
K_a(z,w)&\sigma K_b(z,w)\\
\sigma K_b(z,w)&K_c(z,w)
\end{pmatrix}.
\tag{1.6}
$$
Its boundary symbol is the real symmetric matrix
$$
N_\sigma(s):=
\begin{pmatrix}
s^a\sin(\pi a)&\sigma s^b\sin(\pi b)\\
\sigma s^b\sin(\pi b)&s^c\sin(\pi c)
\end{pmatrix},
\qquad s>0.
\tag{1.7}
$$
For $a,c$ lying on the same side of $1$, put
$$
b_*(a,c):=\frac{a+c}{2},\qquad
\tau_{a,c}:=\frac{\sqrt{|\sin(\pi a)\sin(\pi c)|}}
{|\sin(\pi b_*(a,c))|}.
\tag{1.8}
$$
The denominator is nonzero because $a,c\in(0,1)$ or $a,c\in(1,2)$ implies
$b_*(a,c)\in(0,1)$ or $(1,2)$ respectively. The identity verified below shows
$0<\tau_{a,c}\le1$, with $\tau_{a,c}=1$ if and only if $a=c$.

### Theorem 1 (complete weighted scalar-channel classification)

Let $a,b,c\in(0,2)$ and $\sigma>0$. For $F=F_{a,b,c,\sigma}$ as in (1.5),
the indices $(\kappa_+(F),\kappa_-(F))$ are given by the following table;
all parameter sets not listed in rows P1–Z (row D) satisfy
$\kappa_+(F)=\kappa_-(F)=\infty$.

| # | parameter set | $\kappa_+(F)$ | $\kappa_-(F)$ |
|---|---|---|---|
| P1 | $a,c\in(0,1)$, $b=b_*(a,c)$, $0<\sigma\le\tau_{a,c}$ | $\infty$ | $0$ |
| P2 | $b=1$, $a,c\in(0,1]$, $(a,c)\ne(1,1)$ | $\infty$ | $1$ |
| N1 | $a,c\in(1,2)$, $b=b_*(a,c)$, $0<\sigma\le\tau_{a,c}$ | $1$ if $a=c$ and $\sigma=1$; otherwise $2$ | $\infty$ |
| N2 | $b=1$, $a,c\in[1,2)$, $(a,c)\ne(1,1)$ | $2$ | $\infty$ |
| Z | $a=b=c=1$ | $2$ if $\sigma<1$; $1$ if $\sigma\ge1$ | $0$ if $\sigma\le1$; $1$ if $\sigma>1$ |
| D | all remaining $(a,b,c,\sigma)$ | $\infty$ | $\infty$ |

In row Z the pair is more explicitly
$$
(\kappa_+,\kappa_-)=
\begin{cases}
(2,0),&0<\sigma<1,\\
(1,0),&\sigma=1,\\
(1,1),&\sigma>1.
\end{cases}
\tag{1.9}
$$

Every finite index is therefore explicit and integer-valued. In rows P1
and N1 the threshold $\sigma=\tau_{a,c}$ is included in the finite regime:
at equality $P_\pm(s)$ remains semidefinite for every $s>0$ even though
its determinant vanishes identically. In row N1, when in addition $a=c$
(hence $\tau_{a,c}=1$), the generic value $2$ drops to $1$ exactly at
$\sigma=1$; see (4.15).

### Theorem 2 (arbitrary rectangular block extension)

Let $a,b,c\in(0,2)$, let $m,n\ge1$, and let $B\in\mathbb C^{m\times n}$.
Define
$$
F_{a,b,c,B}(z):=
\begin{pmatrix}
z^a I_m & z^b B\\
z^b B^* & z^c I_n
\end{pmatrix},
\qquad z\in\mathbb C_+.
\tag{1.10}
$$
Then
$$
K_{F_{a,b,c,B}}(z,w)=
\begin{pmatrix}
K_a(z,w)I_m&K_b(z,w)B\\
K_b(z,w)B^*&K_c(z,w)I_n
\end{pmatrix}.
\tag{1.11}
$$
Let $\sigma_1,\dots,\sigma_r>0$ be the positive singular values of $B$
(counted with multiplicity), so $r=\operatorname{rank}B$. Define the scalar
indices
$$
(s_+(\alpha),s_-(\alpha)):=
\begin{cases}
(\infty,0),&0<\alpha<1,\\
(1,0),&\alpha=1,\\
(1,\infty),&1<\alpha<2.
\end{cases}
\tag{1.12}
$$
Then, with sums in $\mathbb N_0\cup\{\infty\}$,
$$
\boxed{\;
(\kappa_+,\kappa_-)\bigl(F_{a,b,c,B}\bigr)
=
\sum_{i=1}^{r}(\kappa_+,\kappa_-)\bigl(F_{a,b,c,\sigma_i}\bigr)
 +(m-r)\,(s_+(a),s_-(a))
 +(n-r)\,(s_+(c),s_-(c)).
\;}
\tag{1.13}
$$
Here the first summand uses Theorem 1, and in the scalar multiples we use
$k\cdot\infty=\infty$ for $k\ge1$ and $0\cdot\infty:=0$ (that is, a scalar
term is present only when an unpaired coordinate exists). Formula (1.13) is an exact
classification for every rectangular $B$, including $B=0$ (then $r=0$ and
$b$ is irrelevant).

### Corollary 2.1 (recovery of the archived unweighted $2\times2$ table)

Taking $m=n=1$ and $B=(1)$ gives $\sigma_1=1$, $r=1$. In rows P1 and N1
with $b=(a+c)/2$, (2.8) gives $\tau_{a,c}\le1$; hence
$\sigma_1=1\le\tau_{a,c}$ forces $\tau_{a,c}=1$ and therefore $a=c$.
Thus Theorem 1 reduces exactly to the theorem and six-row table of
`results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md`.
In particular, the archived theorem is a special case, not a new claim here.

### Corollary 2.2 (finiteness criteria and exact finite values)

Suppose first $B\ne0$ (so $r\ge1$).

* $\kappa_-(F_{a,b,c,B})<\infty$ if and only if either
  (i) $b=1$ and $a,c\in(0,1]$, or
  (ii) $b\ne1$, $a,c\in(0,1)$, $b=(a+c)/2$, and
  $\max_{1\le i\le r}\sigma_i\le\tau_{a,c}$.
  In case (i):
  - if $(a,c)\ne(1,1)$, then $\kappa_-=r$;
  - if $a=c=1$, then $\kappa_-=\#\{i:\sigma_i>1\}$.
  In case (ii), $\kappa_-=0$.

* $\kappa_+(F_{a,b,c,B})<\infty$ if and only if either
  (i) $b=1$ and $a,c\in[1,2)$, or
  (ii) $b\ne1$, $a,c\in(1,2)$, $b=(a+c)/2$, and
  $\max_{1\le i\le r}\sigma_i\le\tau_{a,c}$.
  The values are:
  - in case (i) with $(a,c)\ne(1,1)$: $\kappa_+=m+n$;
  - in case (i) with $a=c=1$:
    $\kappa_+=m+n-\#\{i:\sigma_i\ge1\}$;
  - in case (ii):
    $\kappa_+=m+n-\#\{i:a=c\ \text{and}\ \sigma_i=1\}$.

If $B=0$, then $\kappa_-<\infty$ if and only if $a,c\le1$ (with
$\kappa_-=0$), and $\kappa_+<\infty$ if and only if $a,c\ge1$ (with
$\kappa_+=m+n$), independently of $b$.

For example, already for $m=n=1$, $a=c=1$, $\sigma=\sqrt2$, Theorem 1 gives
the finite pair $(1,1)$; for $a=c=1$, $\sigma=1/2$, it gives $(2,0)$.
Neither finite pair appears in the archived unweighted table at $\sigma=1$.

---

## 2. Imported scalar facts and elementary lemmas

### 2.1 Scalar input (quoted from the archived Krein I m3 report)

For $\alpha\in(0,2)$ and pairwise distinct $z_1,\dots,z_N\in\mathbb C_+$,
the scalar kernel $K_\alpha$ of (1.4) has the following properties:

1. If $0<\alpha<1$, then $K_\alpha(Z)\succ0$ for every $N$ and $Z$. In
   particular $s_+(\alpha)=\infty$ and $s_-(\alpha)=0$.
2. If $\alpha=1$, then $K_1(z,w)\equiv1$, so $K_1(Z)=ee^T$ with
   $e=(1,\dots,1)^T$; hence $s_+(1)=1$ and $s_-(1)=0$.
3. If $1<\alpha<2$, then for every $c=(c_1,\dots,c_N)$ with
   $\sum_jc_j=0$,
   $$
   \sum_{j,k=1}^N\bar c_jc_kK_\alpha(z_j,z_k)
   =-\lambda_\alpha\int_0^\infty s^\alpha
   \left|\sum_{j=1}^N\frac{\bar c_j}{s+z_j}\right|^2ds<0
   \quad(c\ne0),
   \tag{2.1}
   $$
   where $\lambda_\alpha=-\sin(\pi\alpha)/\pi>0$, and
   $K_\alpha(i,i)=\sin(\pi\alpha/2)>0$. Consequently
   $n_+(K_\alpha(Z))\le1$ and $n_-(K_\alpha(Z))\ge N-1$; therefore
   $s_+(\alpha)=1$ and $s_-(\alpha)=\infty$.

The integral representations behind these facts are
$$
K_\alpha(z,w)=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
\frac{s^\alpha}{(s+z)(s+\bar w)}\,ds
\qquad(0<\alpha<1),
\tag{2.2}
$$
and, for $1<\alpha<2$,
$$
K_\alpha(z,w)=\sin\frac{\pi\alpha}{2}
-\frac{|\sin(\pi\alpha)|}{\pi}\int_0^\infty s^\alpha
\left[\frac1{(s+z)(s+\bar w)}-\frac1{1+s^2}\right]ds.
\tag{2.3}
$$
They are quoted from the archived scalar report and are consistent with the
Beta integral; no new claim is made about them.

### 2.2 Boundary localization

**Lemma 2.1.** Let $a,b,c\in(0,2)$, $\sigma>0$, and let $N_\sigma(s)$ be
the matrix (1.7).

* If $N_\sigma(s_*)$ has a positive eigenvalue for some $s_*>0$, then
  $\kappa_+(F_{a,b,c,\sigma})=\infty$.
* If $N_\sigma(s_*)$ has a negative eigenvalue for some $s_*>0$, then
  $\kappa_-(F_{a,b,c,\sigma})=\infty$.

**Proof.** Suppose first $v^*N_\sigma(s_*)v>\delta>0$ for some
$v\in\mathbb C^2$ and $\delta>0$. By continuity there is an open interval
$J\subset(0,\infty)$ containing $s_*$ such that
$v^*N_\sigma(s)v\ge\delta/2$ for all $s\in J$. Fix any $N\ge1$ and choose
pairwise distinct $s_1,\dots,s_N\in J$. Put
$z_j=-s_j+i\varepsilon$, $\varepsilon>0$. For every $\alpha\in(0,2)$,
writing $z=-s+i\varepsilon=se^{i(\pi-\eta)}$ with
$\eta=\arctan(\varepsilon/s)=O(\varepsilon)$, one obtains
$$
K_\alpha(z,z)=\frac{\operatorname{Im}(z^\alpha)}{\varepsilon}
=\frac{s^\alpha\sin(\pi\alpha)}{\varepsilon}+O(s^{\alpha-1}).
\tag{2.4}
$$
This formula also gives $K_1(z,z)=1$. Uniformly for $s_j$ in a compact
subinterval of $J$,
$$
K_{F_{a,b,c,\sigma}}(z_j,z_j)
=\frac1\varepsilon N_\sigma(s_j)+R_j(\varepsilon),
\qquad \sup_j\|R_j(\varepsilon)\|=O(1).
\tag{2.5}
$$
For $j\ne k$, the denominator
$z_j-\bar z_k=s_k-s_j+2i\varepsilon$ tends to the nonzero number
$s_k-s_j$, while the numerator stays bounded; hence
$\sup_{j\ne k}\|K_{F}(z_j,z_k)\|\le C$ as $\varepsilon\downarrow0$.

Test the quadratic form of $\mathcal K_F(Z)$ on vectors
$(t_1v,\dots,t_Nv)$, $t=(t_1,\dots,t_N)\in\mathbb C^N$. Using (2.5) and
the off-diagonal bound,
$$
\begin{aligned}
c^*\mathcal K_F(Z)c
&\ge \sum_{j=1}^N|t_j|^2
   v^*\left(\frac1\varepsilon N_\sigma(s_j)+R_j(\varepsilon)\right)v
   -C_1N\sum_{j=1}^N|t_j|^2  \\
&\ge \left(\frac{\delta}{2\varepsilon}-C_0-C_1N\right)
   \sum_{j=1}^N|t_j|^2 .
\end{aligned}
\tag{2.6}
$$
For $\varepsilon$ small enough the coefficient is positive. Thus
$n_+(\mathcal K_F(Z))\ge N$; since $N$ was arbitrary,
$\kappa_+(F)=\infty$. If $N_\sigma(s_*)$ has a negative eigenvalue,
choose $v$ with $v^*N_\sigma(s_*)v<-\delta$ and repeat the same argument,
getting $n_-(\mathcal K_F(Z))\ge N$ and $\kappa_-(F)=\infty$. $\square$

### 2.3 Inertia and direct-sum lemmas

**Lemma 2.2.**
(i) If $A,D$ are Hermitian and $D\succeq0$, then
$n_-(A+D)\le n_-(A)$. If $D\preceq0$, then
$n_+(A+D)\le n_+(A)$.
(ii) If a Hermitian quadratic form $Q$ on a complex vector space $V$ satisfies
$Q\le0$ on a subspace $V_0$, then $n_+(Q)\le\operatorname{codim}V_0$.

**Proof.** (i) On any subspace where $\langle(A+D)x,x\rangle<0$ one has
$\langle Ax,x\rangle\le\langle(A+D)x,x\rangle<0$ because $D\succeq0$. Thus
the dimension is at most $n_-(A)$. The other statement follows from $-A-D$.
(ii) Any subspace on which $Q$ is positive definite intersects $V_0$
trivially, so its dimension is at most $\operatorname{codim}V_0$. $\square$

**Lemma 2.3 (direct sums).** If $F=F_1\oplus F_2$ is block diagonal and
holomorphic on $\mathbb C_+$, then
$$
\kappa_\pm(F)=\kappa_\pm(F_1)+\kappa_\pm(F_2)
\tag{2.7}
$$
in $\mathbb N_0\cup\{\infty\}$.

**Proof.** Pointwise,
$K_F(z,w)=\operatorname{diag}(K_{F_1}(z,w),K_{F_2}(z,w))$, so after a
coordinate permutation $\mathcal K_F(Z)=\operatorname{diag}(\mathcal
K_{F_1}(Z),\mathcal K_{F_2}(Z))$. Hence the upper bound is immediate. For
the lower bound, if $\kappa_\pm(F_j)\ge p_j$, choose finite sets $Z_1,Z_2$
and take a finite disjoint union $Z=Z_1\cup Z_2$; principal-submatrix
interlacing only increases the number of positive or negative eigenvalues,
so $n_\pm(\mathcal K_F(Z))\ge p_1+p_2$. Letting $p_j$ increase gives
(2.7); the infinite case follows by taking arbitrarily large $N$. $\square$

### 2.4 Trigonometric and half-angle identities

For $b=(a+c)/2$, direct trigonometry gives
$$
\sin(\pi a)\sin(\pi c)-\sin^2(\pi b)
=\frac{\cos(\pi(a-c))-1}{2}\le0.
\tag{2.8}
$$
Equality holds if and only if $a-c\in2\mathbb Z$; for $a,c$ both in $(0,1)$
or both in $(1,2)$ this means $a=c$. Consequently in rows P1 and N1,
$0<\tau_{a,c}\le1$, with equality if and only if $a=c$.

We also need a sharper half-angle inequality in row N1. For
$\alpha\in(1,2)$ set
$$
S_\alpha:=\sin\frac{\pi\alpha}{2}>0,\qquad
C_\alpha:=-\cos\frac{\pi\alpha}{2}>0.
\tag{2.9}
$$
With $b=(a+c)/2$, one has the exact identity
$$
C_b^2-C_aC_c=\sin^2\frac{\pi(a-c)}{4}\ge0,
\tag{2.10}
$$
because writing $p=\pi(2-a)/2$, $q=\pi(2-c)/2$, one has
$C_a=\cos p$, $C_c=\cos q$, $C_b=\cos((p+q)/2)$ and
$\cos^2((p+q)/2)-\cos p\cos q=\sin^2((p-q)/2)$. Thus
$$
\frac{\sqrt{C_aC_c}}{C_b}\le1,
\quad\text{with equality exactly when }a=c.
\tag{2.11}
$$
Since $|\sin(\pi a)|=2S_aC_a$ and $|\sin(\pi b)|=2S_bC_b$, (2.11) implies
$$
\sigma^2S_b^2\le S_aS_c
\quad\text{whenever }0<\sigma\le\tau_{a,c},
\tag{2.12}
$$
and equality in (2.12) holds if and only if $a=c$ and $\sigma=1$.

---

## 3. Classification of the boundary symbol

**Proposition 3.1.** Let $a,b,c\in(0,2)$, $\sigma>0$, and let $N_\sigma(s)$
be as in (1.7).

1. $N_\sigma(s)\succeq0$ for every $s>0$ if and only if one of the
   following holds:
   (P1) $a,c\in(0,1)$, $b=(a+c)/2$, $0<\sigma\le\tau_{a,c}$;
   (P2) $b=1$, $a,c\in(0,1]$, $(a,c)\ne(1,1)$;
   or (Z) $a=b=c=1$.
2. $N_\sigma(s)\preceq0$ for every $s>0$ if and only if one of the
   following holds:
   (N1) $a,c\in(1,2)$, $b=(a+c)/2$, $0<\sigma\le\tau_{a,c}$;
   (N2) $b=1$, $a,c\in[1,2)$, $(a,c)\ne(1,1)$;
   or (Z) $a=b=c=1$.
3. $N_\sigma(s)\equiv0$ on $(0,\infty)$ if and only if
   $a=b=c=1$.
4. In every remaining case $N_\sigma(s)$ has a positive eigenvalue for some
   $s>0$ and a negative eigenvalue for some $s>0$.

**Proof.** Let $\alpha_a:=\sin(\pi a)$, $\gamma_c:=\sin(\pi c)$,
$\beta_b:=\sin(\pi b)$. The diagonal entries of $N_\sigma(s)$ are
$s^a\alpha_a$ and $s^c\gamma_c$, and
$$
\det N_\sigma(s)
=s^{a+c}\alpha_a\gamma_c-\sigma^2s^{2b}\beta_b^2.
\tag{3.1}
$$

*Positive semidefiniteness.* If $N_\sigma\equiv0$ we are in case (Z)
(proved below). Assume $N_\sigma\not\equiv0$ and
$N_\sigma(s)\succeq0$ for all $s>0$. Then its diagonal entries are
nonnegative for all $s>0$, so $a,c\in(0,1]$. If $b=1$, then $\beta_b=0$ and
$N_\sigma(s)=\operatorname{diag}(s^a\alpha_a,s^c\gamma_c)\succeq0$; it is
nonzero unless $a=c=1$, giving (P2). If $b\ne1$, then $\beta_b\ne0$. If
one of $a,c$ equals $1$, then $\det N_\sigma(s)
=-\sigma^2s^{2b}\beta_b^2<0$, impossible. Thus $a,c\in(0,1)$ and
$\alpha_a,\gamma_c>0$. From $\det N_\sigma(s)\ge0$ for all $s>0$, the
power $s^{a+c}$ must balance $s^{2b}$: if $a+c>2b$, send $s\to0$; if
$a+c<2b$, send $s\to\infty$; in either case $\det N_\sigma(s)<0$ eventually.
Hence $a+c=2b$. Then $\det N_\sigma(s)\ge0$ is equivalent to
$\sigma^2\le\alpha_a\gamma_c/\beta_b^2$, i.e.
$0<\sigma\le\tau_{a,c}$. This is (P1), and the converse is immediate from
(3.1) because the diagonal entries are positive.

*Negative semidefiniteness.* Again the identically zero case is (Z).
Assume $N_\sigma\not\equiv0$ and $N_\sigma(s)\preceq0$ for all $s>0$. Then
$a,c\in[1,2)$. The case $b=1$ gives (N2) exactly as above. If $b\ne1$, the
same determinant argument forces $a,c\in(1,2)$ (if one equals $1$, then
$\det N_\sigma<0$) and $a+c=2b$; the inequality
$\det N_\sigma(s)\ge0$ for all $s$ (still necessary for negative
semidefiniteness) becomes $0<\sigma\le\tau_{a,c}$. This is (N1), and
conversely the diagonal entries are negative and the determinant is
nonnegative, so $N_\sigma(s)\preceq0$.

*Vanishing.* $N_\sigma(s)\equiv0$ means $s^a\alpha_a=s^c\gamma_c=0$ and
$\sigma s^b\beta_b=0$ for all $s>0$. Since $\sigma>0$, this is equivalent
to $\sin(\pi a)=\sin(\pi c)=\sin(\pi b)=0$, which on $(0,2)$ gives
$a=b=c=1$.

*Remaining cases.* If none of (1)–(3) holds, then $N_\sigma$ is not positive
semidefinite for all $s>0$, so for some $s$ it has a negative eigenvalue
(a Hermitian matrix is positive semidefinite iff it has no negative
eigenvalue); similarly it is not negative semidefinite for all $s>0$, so for
some $s$ it has a positive eigenvalue. This proves (4). $\square$

---

## 4. Proof of Theorem 1

Let $F=F_{a,b,c,\sigma}$. We treat the rows of the table in order.

### 4.1 Row D

By Proposition 3.1(4), there are $s_+,s_->0$ such that $N_\sigma(s_+)$ has
a positive eigenvalue and $N_\sigma(s_-)$ a negative eigenvalue. Lemma 2.1
gives $\kappa_+(F)=\infty$ and $\kappa_-(F)=\infty$.

### 4.2 Row P1: $a,c\in(0,1)$, $b=(a+c)/2$, $0<\sigma\le\tau_{a,c}$

Here $a,b,c\in(0,1)$. Insert the integral representation (2.2) into (1.6):
$$
K_F(z,w)=\frac1\pi\int_0^\infty
\frac{P_+(s)}{(s+z)(s+\bar w)}\,ds,
\qquad
P_+(s):=
\begin{pmatrix}
s^a\sin(\pi a)&\sigma s^b\sin(\pi b)\\
\sigma s^b\sin(\pi b)&s^c\sin(\pi c)
\end{pmatrix}.
\tag{4.1}
$$
The diagonal entries of $P_+(s)$ are positive. Since $a+c=2b$, its
determinant equals
$s^{a+c}\bigl(\sin(\pi a)\sin(\pi c)-\sigma^2\sin^2(\pi b)\bigr)\ge0$
by $\sigma\le\tau_{a,c}$. Thus $P_+(s)\succeq0$ for every $s>0$.

Let $Z=(z_1,\dots,z_N)$ be pairwise distinct, let
$w_j\in\mathbb C^2$ for $j=1,\dots,N$, and put
$u(s):=\sum_{j=1}^Nw_j/(s+\bar z_j)\in\mathbb C^2$. Using (4.1),
$$
\begin{aligned}
\sum_{j,k=1}^N w_j^*K_F(z_j,z_k)w_k
&=\frac1\pi\int_0^\infty
\sum_{j,k=1}^N\frac{w_j^*P_+(s)w_k}{(s+z_j)(s+\bar z_k)}\,ds\\
&=\frac1\pi\int_0^\infty u(s)^*P_+(s)u(s)\,ds\ge0 .
\end{aligned}
\tag{4.2}
$$
The integral converges absolutely because $P_+(s)$ has entries $O(s^a)$
with $a<2$ at infinity and $O(1)$ at zero, while
$u(s)=O(1/s)$ at infinity and $O(1)$ at zero. Hence
$\mathcal K_F(Z)\succeq0$ for every $N,Z$, and $\kappa_-(F)=0$.

On the other hand, restricting the quadratic form to vectors whose second
component vanishes gives the scalar matrix $K_a(Z)$. Since $a\in(0,1)$,
$K_a(Z)\succ0$ by the scalar input; hence $n_+(\mathcal K_F(Z))\ge N$ for
every $N$, and $\kappa_+(F)=\infty$.

### 4.3 Row P2: $b=1$, $a,c\in(0,1]$, $(a,c)\ne(1,1)$

Here $K_1\equiv1$, so
$$
\mathcal K_F(Z)=
\begin{pmatrix}
K_a(Z)&\sigma ee^T\\
\sigma ee^T&K_c(Z)
\end{pmatrix},
\qquad e=(1,\dots,1)^T.
\tag{4.3}
$$
Because $a,c\in(0,1]$, the scalar input gives $K_a(Z)\succeq0$ and
$K_c(Z)\succeq0$ (for $\alpha=1$, $K_1(Z)=ee^T\succeq0$). Write
$$
\mathcal K_F(Z)=D+P,\qquad
D=\operatorname{diag}(K_a(Z),K_c(Z))\succeq0,
\tag{4.4}
$$
and
$$
P=\sigma
\begin{pmatrix}
0&ee^T\\ ee^T&0
\end{pmatrix}
=\sigma
\begin{pmatrix}
0&1\\1&0
\end{pmatrix}\otimes ee^T.
\tag{4.5}
$$
The matrix $ee^T$ has rank $1$ and its single nonzero eigenvalue is positive
$N$; hence $P$ has exactly one negative eigenvalue. Lemma 2.2(i) gives
$n_-(\mathcal K_F(Z))\le n_-(P)=1$ for every $N,Z$, so
$\kappa_-(F)\le1$.

For the lower bound, take the single point $z=iy$ with $y>0$. Since
$K_\alpha(iy,iy)=y^{\alpha-1}\sin(\pi\alpha/2)$, we have
$$
K_F(iy,iy)=
\begin{pmatrix}
h_a(y)&\sigma\\
\sigma&h_c(y)
\end{pmatrix},
\qquad h_\alpha(y)=y^{\alpha-1}\sin\frac{\pi\alpha}{2}>0.
\tag{4.6}
$$
At least one of $a,c$ is strictly less than $1$, so $h_a(y)h_c(y)\to0$ as
$y\to\infty$ (with $h_1(y)=1$). Hence for sufficiently large $y$,
$\det K_F(iy,iy)=h_a(y)h_c(y)-\sigma^2<0$ while its trace is positive.
Thus $n_-(\mathcal K_F(iy,iy))=1$, proving $\kappa_-(F)\ge1$. Therefore
$\kappa_-(F)=1$.

Finally, at least one of $a,c$ is in $(0,1)$. Restricting to that scalar
component gives $K_\alpha(Z)\succ0$ for arbitrary $N$, so
$\kappa_+(F)=\infty$.

### 4.4 Row N1: $a,c\in(1,2)$, $b=(a+c)/2$, $0<\sigma\le\tau_{a,c}$

Here $a,b,c\in(1,2)$. Insert the scalar representations (2.3) into (1.6).
Put
$$
C:=
\begin{pmatrix}
\sin(\pi a/2)&\sigma\sin(\pi b/2)\\
\sigma\sin(\pi b/2)&\sin(\pi c/2)
\end{pmatrix},
\tag{4.7}
$$
and
$$
P_-(s):=
\begin{pmatrix}
|\sin(\pi a)|s^a&\sigma|\sin(\pi b)|s^b\\
\sigma|\sin(\pi b)|s^b&|\sin(\pi c)|s^c
\end{pmatrix}.
\tag{4.8}
$$
Then
$$
K_F(z,w)=C-\frac1\pi\int_0^\infty P_-(s)
\left[\frac1{(s+z)(s+\bar w)}-\frac1{1+s^2}\right]ds .
\tag{4.9}
$$
The condition $a+c=2b$ and $\sigma\le\tau_{a,c}$ is exactly
$P_-(s)\succeq0$ for every $s>0$ (its diagonal entries are positive and its
determinant is nonnegative by the same calculation as in (3.1)).

Fix $Z=(z_1,\dots,z_N)$ and $w_j\in\mathbb C^2$. Put
$$
W:=\sum_{j=1}^Nw_j\in\mathbb C^2,\qquad
u(s):=\sum_{j=1}^N\frac{w_j}{s+\bar z_j}\in\mathbb C^2.
\tag{4.10}
$$
Summing (4.9) against the coefficients gives the identity
$$
Q(w):=\sum_{j,k=1}^N w_j^*K_F(z_j,z_k)w_k
=W^*CW-\frac1\pi\int_0^\infty
\left[u(s)^*P_-(s)u(s)
-\frac{W^*P_-(s)W}{1+s^2}\right]ds.
\tag{4.11}
$$
If $W=0$, then $u(s)=O(s^{-2})$ as $s\to\infty$, so the integral
$\int u^*P_-u$ converges, the second term in brackets vanishes, and
$$
Q(w)=-\frac1\pi\int_0^\infty u(s)^*P_-(s)u(s)\,ds\le0.
\tag{4.12}
$$
The subspace
$V_0=\{(w_1,\dots,w_N):\sum_jw_j=0\}\subset(\mathbb C^2)^N$ has complex
codimension $2$ (it is the intersection of two independent scalar
hyperplanes). By Lemma 2.2(ii),
$$
n_+(\mathcal K_F(Z))\le2
\tag{4.13}
$$
for every $N,Z$, so $\kappa_+(F)\le2$.

For the lower bound, take $N=1$ and $z=iy$. Then
$K_\alpha(iy,iy)=y^{\alpha-1}\sin(\pi\alpha/2)$ for
$\alpha=a,b,c$. Since $b-1=(a+c-2)/2$,
$$
\det K_F(iy,iy)
=S_aS_c\,y^{a+c-2}-\sigma^2S_b^2\,y^{a+c-2}
=y^{a+c-2}(S_aS_c-\sigma^2S_b^2).
\tag{4.14}
$$
By (2.12), $S_aS_c-\sigma^2S_b^2\ge0$, with equality if and only if
$a=c$ and $\sigma=1$. The trace
$S_a y^{a-1}+S_c y^{c-1}>0$. Hence:

* if $a\ne c$ or $\sigma\ne1$ (or both), the determinant is strictly
  positive and $K_F(iy,iy)$ is positive definite; thus
  $n_+(\mathcal K_F(iy,iy))=2$ and $\kappa_+(F)\ge2$. Combined with
  (4.13), $\kappa_+(F)=2$;
* if $a=c$ and $\sigma=1$, then $b=a$ and
  $$
  F_{a,a,a,1}(z)=z^a\begin{pmatrix}1&1\\1&1\end{pmatrix}.
  \tag{4.15}
  $$
  Let $A=\begin{pmatrix}1&1\\1&1\end{pmatrix}$; $A$ is real symmetric
  with eigenvalues $2$ and $0$. After a coordinate permutation,
  $\mathcal K_F(Z)$ is unitarily congruent to
  $2K_a(Z)\oplus 0_N$. By the scalar input for $a\in(1,2)$,
  $n_+(K_a(Z))\le1$, and at $N=1,z=i$ one has $K_a(i,i)>0$. Therefore
  $\kappa_+(F)=1$.

Finally, since $a\in(1,2)$, the diagonal scalar block $K_a(Z)$ satisfies
$n_-(K_a(Z))\ge N-1$ for arbitrary $N$; restricting to the first component
gives $\kappa_-(F)=\infty$.

### 4.5 Row N2: $b=1$, $a,c\in[1,2)$, $(a,c)\ne(1,1)$

Here $K_1\equiv1$. Fix $N,Z$ and write vectors in
$\mathbb C^{2N}$ as $(u,v)$ with $u,v\in\mathbb C^N$. Consider the
subspace
$$
V_0:=\{(u,v):\textstyle\sum_j u_j=\sum_j v_j=0\},
\tag{4.16}
$$
which has complex codimension $2$. On $V_0$:

* the cross contribution from $K_1\equiv1$ is
  $\sigma(\bar\sum u_j\sum v_k+\bar\sum v_j\sum u_k)=0$;
* for a diagonal exponent $\alpha\in[1,2)$ equal to $1$, the scalar
  contribution is $|\sum_j u_j|^2=0$ (or similarly for $v$);
* for $\alpha\in(1,2)$, (2.1) gives a strictly nonpositive (indeed
  negative for nonzero coefficients) scalar quadratic form.

Thus the total quadratic form satisfies $Q\le0$ on $V_0$. Lemma 2.2(ii)
yields $n_+(\mathcal K_F(Z))\le2$ for every $N,Z$, so
$\kappa_+(F)\le2$.

For the lower bound, take $N=1,z=iy$ and let $y\to\infty$. Both
$h_a(y)=y^{a-1}\sin(\pi a/2)$ and $h_c(y)=y^{c-1}\sin(\pi c/2)$ are
positive, with $h_1(y)=1$; since $(a,c)\ne(1,1)$ and $a,c\ge1$, at least
one grows unbounded as $y\to\infty$ and the other stays at least $1$.
Hence $h_a(y)h_c(y)-\sigma^2>0$ for large $y$, while the trace is
positive. Therefore $K_F(iy,iy)$ is positive definite and has two positive
eigenvalues. Thus $\kappa_+(F)=2$.

Since at least one of $a,c$ lies in $(1,2)$, restricting to that scalar
component gives negative eigenvalues at least $N-1$ for arbitrary $N$, so
$\kappa_-(F)=\infty$.

### 4.6 Row Z: $a=b=c=1$

Here
$$
F(z)=z\begin{pmatrix}1&\sigma\\ \sigma&1\end{pmatrix}
=:zC_\sigma,
\qquad
K_F(z,w)=C_\sigma
\tag{4.17}
$$
for all $z,w\in\mathbb C_+$, because $(z-\bar w)/(z-\bar w)=1$. Hence
$$
\mathcal K_F(Z)=ee^T\otimes C_\sigma ,
\tag{4.18}
$$
whose nonzero eigenvalues are the eigenvalues $N$ times the two eigenvalues
of $ee^T$ (namely $N$ and $0$) times the eigenvalues of $C_\sigma$. Since
$C_\sigma$ has eigenvalues $1+\sigma$ and $1-\sigma$, both positive when
$\sigma<1$, one positive and one zero when $\sigma=1$, and one positive
and one negative when $\sigma>1$, the inertia is constant in $N$ and equals
(1.9). In particular:
- $0<\sigma<1$: $(n_+,n_-)=(2,0)$ for every $N,Z$, so
  $(\kappa_+,\kappa_-)=(2,0)$;
- $\sigma=1$: $(n_+,n_-)=(1,0)$, so $(1,0)$;
- $\sigma>1$: $(n_+,n_-)=(1,1)$, so $(1,1)$.

This completes all rows of Theorem 1. $\square$

---

## 5. Proof of Theorem 2 and the corollaries

### 5.1 Reduction to singular-value channels

Let $B\in\mathbb C^{m\times n}$ have singular value decomposition
$B=U\Sigma V^*$, where $U\in U(m)$, $V\in U(n)$, and $\Sigma$ is the
$m\times n$ diagonal matrix with the positive singular values
$\sigma_1,\dots,\sigma_r$ in its first $r$ diagonal positions and zeros
elsewhere. Put
$$
W_0:=\operatorname{diag}(U,V)\in\mathbb C^{(m+n)\times(m+n)}.
\tag{5.1}
$$
Then
$$
W_0^*F_{a,b,c,B}(z)W_0
=
\begin{pmatrix}
z^a I_m&z^b\Sigma\\
z^b\Sigma^*&z^c I_n
\end{pmatrix}.
\tag{5.2}
$$
Since $W_0$ is constant and unitary,
$$
K_{W_0^*F W_0}(z,w)=W_0^*K_F(z,w)W_0,
\tag{5.3}
$$
so every finite Pick matrix changes by the unitary congruence
$I_N\otimes W_0^*$; all indices $n_\pm$ are unchanged.

After permuting the $m$ top coordinates and $n$ bottom coordinates into
pairs, the right-hand side of (5.2) is the direct sum of the following
blocks:

* $r$ copies of the scalar $2\times2$ function $F_{a,b,c,\sigma_i}$,
  $i=1,\dots,r$;
* $m-r$ unpaired scalar functions $z^a$;
* $n-r$ unpaired scalar functions $z^c$.

The indices of the unpaired scalar functions are
$(s_+(\alpha),s_-(\alpha))$ in (1.12), quoted from the scalar input. Applying
Lemma 2.3 repeatedly gives (1.13). This proves Theorem 2. $\square$

### 5.2 Proof of Corollary 2.1

Set $m=n=1$, $B=1$, so $r=1$, $\sigma_1=1$. In rows P1 and N1 we have
$b=(a+c)/2$ and $\tau_{a,c}\le1$ by (2.8), with equality iff $a=c$.
Thus the condition $\sigma_1=1\le\tau_{a,c}$ leaves exactly the diagonal
cases $a=b=c\in(0,1)$ in P1 and $a=b=c\in(1,2)$ in N1. The row N1 special
condition $a=c,\sigma=1$ then selects $\kappa_+=1$; row N2 gives
$(2,\infty)$; the constant row Z with $\sigma=1$ gives $(1,0)$; the
remaining parameters fall into D and give $(\infty,\infty)$. These are
exactly the six rows of the archived unweighted $2\times2$ table. $\square$

### 5.3 Proof of Corollary 2.2

The finiteness assertions follow immediately by collecting from (1.13) the
rows of Theorem 1 with finite $\kappa_-$ (P1, P2, Z) or finite $\kappa_+$
(N1, N2, Z), together with the scalar values (1.12) for the zero singular
channels. If $B\ne0$ then $r\ge1$, and the listed conditions on $a,b,c$
already imply the required inequalities on the zero channels ($a,c\le1$
for $\kappa_-$; $a,c\ge1$ for $\kappa_+$). The numerical values follow by
adding:

* for $\kappa_-$: P1 and zero channels contribute $0$, P2 contributes $1$
  per positive channel, and Z contributes $1$ exactly for $\sigma_i>1$;
* for $\kappa_+$: N1 contributes $2$ except $1$ when $a=c$ and
  $\sigma_i=1$; N2 contributes $2$ per channel; Z contributes $2$ for
  $\sigma_i<1$ and $1$ for $\sigma_i\ge1$; every zero scalar channel with
  exponent $\ge1$ contributes $1$.

Since there are $m-r$ top zero channels and $n-r$ bottom zero channels,
the displayed formulas follow. For $B=0$ ($r=0$), (1.13) contains only
scalar channels, and the scalar input gives the final statement. $\square$

---

## 6. Scope, limitations, and what is not claimed

1. **Branch-cut scope.** As in the archived scalar and $2\times2$ reports,
   all statements are about the Hermitian kernels $K_F$ on
   $\mathbb C_+\times\mathbb C_+$ and their finite Pick matrices. The
   functions $z^\alpha$ have branch cuts; no claim is made that $F$ is
   meromorphic on $\mathbb C\setminus\mathbb R$, or about a meromorphic
   Krein–Langer realization in $N_\kappa(\mathbb C\setminus\mathbb R)$.

2. **Matrix structure.** Theorem 2 covers the specific block form
   $\begin{pmatrix}z^aI_m&z^bB\\z^bB^*&z^cI_n\end{pmatrix}$ with a common
   exponent $b$ in both off-diagonal blocks. No theorem is claimed for
   general $3\times3$ power matrices, for different off-diagonal exponents,
   for non-block-scalar diagonal entries, or for general matrix-valued
   Nevanlinna functions. The question of whether a genuine $3\times3$
   scalar power kernel adds new finite-index phenomena is left open.

3. **Parameter range and endpoints.** Only $a,b,c\in(0,2)$ and
   $\sigma>0$ (or singular values $\sigma_i>0$, with zero singular values
   handled as unpaired scalar channels) are treated. The endpoints $0$ and
   $2$ are excluded; at $\alpha=2$ the boundary symbol vanishes while
   $K_2(z,w)=z+\bar w\not\equiv0$, so the boundary-symbol method no longer
   applies. Integer endpoints beyond $1$, and the scalar range $\alpha>2$,
   are not covered here.

4. **No operator or physical realization.** No self-adjoint relation or
   Pontryagin-space model is constructed, and no statement about reflection
   positivity, ghost decoupling, Padé approximants, Mittag–Leffler
   functions or quantum fields is made. The result is a finite-dimensional
   Pick-kernel index classification.

5. **Verification versus proof.** `verify.py` is a deterministic
   consistency check using SymPy, 60-digit mpmath and NumPy Hermitian
   eigenvalues on explicit configurations. It does not replace the analytic
   proof; in particular numerical checks of finiteness are illustrations of
   the proven inequalities and boundary-localization argument.

6. **No literature-priority claim.** The result is self-contained given the
   quoted archived scalar input and standard linear algebra; no assertion
   is made about whether this weighted/block classification has appeared
   elsewhere.

---

## 7. Relation to archived work and new material

* **Archived input.** The scalar kernel $K_\alpha$, the finite Pick-matrix
  definitions, the scalar index table (2.2)–(2.3), and the unweighted
  $2\times2$ classification are taken from Krein I m3
  (`results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`)
  and Krein III m7
  (`results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m7/report.md`).
  The latter explicitly states in its scope item 4: “No extension to
  $3\times3$ matrices, general non-symmetric exponent matrices, or arbitrary
  matrix-valued Nevanlinna functions is claimed.” The present report
  supplies the rectangular block/multiplicity extension with arbitrary
  coupling matrix $B$, which lies within that recorded gap while remaining
  distinct from the scalar $\alpha>2$ continuation treated by another
  direction.

* **New material.**
  1. The weighted scalar channel $F_{a,b,c,\sigma}$ and its boundary symbol
     $N_\sigma(s)$ with the exact threshold $\tau_{a,c}$.
  2. The boundary-symbol classification of Proposition 3.1, including the
     threshold continuum in rows P1/N1 and the zero-symbol row.
  3. Lemma 2.1 (weighted boundary localization), the integral-form upper
     bounds in rows P1 and N1, the axis witness lower bounds, and the
     half-angle identity (2.10) with its endpoint characterization.
  4. The complete weighted scalar index table of Theorem 1, including the
     new finite pairs $(2,0)$ and $(1,1)$ in row Z and the generic
     $\kappa_+=2$ versus exceptional $\kappa_+=1$ distinction in row N1.
  5. The arbitrary rectangular matrix SVD decomposition and exact formula
     (1.13) of Theorem 2, together with the finiteness criteria and exact
     finite values in Corollary 2.2.
  6. `verify.py` and `verify_output.txt`: 132 deterministic symbolic,
     high-precision and Hermitian-inertia checks.

* **Disjointness.** The archived topics listed in the swarm statement
  concern finite-cycle covariance, boundary triples, scalar Pick kernels,
  finite-rank fractional Laplacian weights, PT lattices, Grünwald–Letnikov
  matrices, Källén–Lehmann ghosts, Caputo work forms, reflection positivity,
  Hankel forms, two-sided Sturm–Liouville, Ostrogradsky, Weyl laws, Riesz
  kernels and unweighted $2\times2$ Pick kernels. None treats a weighted
  singular-value block matrix $B$ or its exact finite-index formula.

---

## 8. Deterministic verification summary

`verify.py` contains no randomness and ends with `ALL CHECKS PASSED`
(`verify_output.txt`, 132 checks). It verifies:

1. **Exact symbolic identities** (`sympy`): the determinant identity
   (2.8), the half-angle identity (2.10), $K_1\equiv1$, and
   $K_\alpha(iy,iy)=y^{\alpha-1}\sin(\pi\alpha/2)$ for sample orders.
2. **60-digit arithmetic** (`mpmath`): the scalar diagonal identity, the
   weighted boundary expansion
   $\varepsilon K_{F_{a,b,c,\sigma}}(-s+i\varepsilon,-s+i\varepsilon)
   \to N_\sigma(s)$, the inequality $\tau_{a,c}\le1$ and equality on the
   diagonal.
3. **Finite inertias** (`numpy.linalg.eigvalsh`) on deterministic point
   configurations: row P1 ($n_-=0$, $n_+\ge N$), row P2 ($n_-\le1$ plus
   explicit negative witness at $z=100i$), row N1 (upper bound $n_+\le2$,
   axis witness giving $2$ or the exceptional $1$), row N2 (upper bound
   $n_+\le2$, axis witness giving $2$), row Z exact pairs
   $(2,0),(1,0),(1,1)$, and two row-D boundary witnesses giving
   $n_+,n_-\ge3$.
4. **Boundary symbols**: sampled PSD/NSD checks in all four finite
   boundary-symbol regimes.
5. **Block/SVD checks**: direct Hermitian inertia of
   $\mathcal K_{F_{a,b,c,B}}$ for rectangular $B$ with shape $3\times2$ and
   $2\times3$ equals the channel sum (1.13) in four regime combinations;
   the $B=0$ leftover formula; and Hermiticity of the general block Pick
   matrix.
