# Krein–Langer index of the 2×2 matrix-valued fractional Pick kernel

**Member:** `m7` — **swarm:** `smy5elw3c` — **direction:** `d5`.

**Status.** Complete proof of Theorem 1, the classification of the boundary
symbol (Proposition 2), and all corollaries for $a,b,c\in(0,2)$. The
deterministic verification script `verify.py` (38 checks: exact `sympy`
identities, 60-digit `mpmath` scalar arithmetic, deterministic Hermitian
inertia tests) ends in `ALL CHECKS PASSED`; its saved output is
`verify_output.txt`. Archived/classical/new material is separated in
`sources.md`. No literature-priority claim is made.

---

## 1. Setting, definitions, and statement

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$. For a holomorphic
matrix function $F:\mathbb C_+\to\mathbb C^{2\times2}$ define the Hermitian
matrix-valued Nevanlinna (Pick) kernel
$$
K_F(z,w):=\frac{F(z)-F(w)^*}{z-\bar w},\qquad z,w\in\mathbb C_+,
\tag{1.1}
$$
where $F(w)^*=\overline{F(w)}^{\,T}$; on the diagonal $K_F(z,z)$ is the limit
$w\to z$. For pairwise distinct $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ put
$$
K_F(Z):=\bigl(K_F(z_j,z_k)\bigr)_{j,k=1}^{\,n}\in\mathbb C^{2n\times 2n},
\tag{1.2}
$$
a Hermitian matrix. Let $n_+(A),n_-(A),n_0(A)$ denote the numbers of positive,
negative and zero eigenvalues of a Hermitian matrix $A$ (counted with
multiplicity). Following the archived scalar definition
(`results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`,
eqs. (1.1)–(1.4)), set
$$
\kappa_+(F):=\sup_{n,\;Z}n_+\bigl(K_F(Z)\bigr),\qquad
\kappa_-(F):=\sup_{n,\;Z}n_-\bigl(K_F(Z)\bigr),
\tag{1.3}
$$
where the suprema run over all $n\ge1$ and all pairwise distinct
$Z\in\mathbb C_+^n$. Thus $\kappa_-(F)$ is the number of negative squares of
the matrix kernel $K_F$ on $\mathbb C_+$ (the Krein–Langer index of $F$ in the
non-meromorphic, branch-cut setting; see the scope remarks in §5).

For $a,b,c\in(0,2)$ and the principal branch $z^\alpha=\exp(\alpha\Log z)$
($\operatorname{Arg}z\in(-\pi,\pi)$), define
$$
F_{a,b,c}(z):=\begin{pmatrix}z^a&z^b\\[2pt] z^b&z^c\end{pmatrix},
\qquad z\in\mathbb C_+.
\tag{1.4}
$$
Since $\overline{w^\alpha}=(\bar w)^\alpha$ for $w\in\mathbb C_+$, we have
$F_{a,b,c}(w)^*=F_{a,b,c}(\bar w)$, and hence
$$
K_F(z,w)=\begin{pmatrix}K_a(z,w)&K_b(z,w)\\[2pt]K_b(z,w)&K_c(z,w)\end{pmatrix},
\qquad
K_\alpha(z,w):=\frac{z^\alpha-\bar w^\alpha}{z-\bar w}.
\tag{1.5}
$$
Also $K_\alpha(z,z)=\operatorname{Im}(z^\alpha)/\operatorname{Im}z$.

Define the boundary symbol
$$
N(s)=N_{a,b,c}(s):=
\begin{pmatrix}
s^a\sin(\pi a) & s^b\sin(\pi b)\\[2pt]
s^b\sin(\pi b) & s^c\sin(\pi c)
\end{pmatrix},
\qquad s>0.
\tag{1.6}
$$

### Theorem 1 (complete index classification)

Let $a,b,c\in(0,2)$ and $F=F_{a,b,c}$. Then $\kappa_\pm(F)$ are given by the
following table; all cases not listed in rows 1–5 satisfy
$\kappa_+(F)=\kappa_-(F)=\infty$.

| # | parameter set | $\kappa_+(F)$ | $\kappa_-(F)$ |
|---|---|---|---|
| 1 | $a=b=c\in(0,1)$ | $\infty$ | $0$ |
| 2 | $b=1,\ a,c\in(0,1],\ (a,c)\neq(1,1)$ | $\infty$ | $1$ |
| 3 | $a=b=c\in(1,2)$ | $1$ | $\infty$ |
| 4 | $b=1,\ a,c\in[1,2),\ (a,c)\neq(1,1)$ | $2$ | $\infty$ |
| 5 | $a=b=c=1$ | $1$ | $0$ |
| 6 | all remaining $(a,b,c)\in(0,2)^3$ | $\infty$ | $\infty$ |

In particular, the Krein–Langer negative index is finite exactly in rows
1, 2 and 5 (where $\kappa_-=0,1,0$ respectively), while the positive index
is finite exactly in rows 3, 4 and 5 (where $\kappa_+=1,2,1$).

Equivalently, writing $N(s)$ as in (1.6):

* if $N(s)$ is positive semidefinite for every $s>0$ and $N\not\equiv0$, then
  $\kappa_+=\infty$ and $\kappa_-\in\{0,1\}$: $\kappa_-=0$ in row 1 and
  $\kappa_-=1$ in row 2;
* if $N(s)$ is negative semidefinite for every $s>0$ and $N\not\equiv0$, then
  $\kappa_-=\infty$ and $\kappa_+\in\{1,2\}$: $\kappa_+=1$ in row 3 and
  $\kappa_+=2$ in row 4;
* if $N\equiv0$ then $(a,b,c)=(1,1,1)$ and $(\kappa_+,\kappa_-)=(1,0)$;
* in all other cases $N(s)$ has both a positive and a negative eigenvalue
  somewhere on $(0,\infty)$, and both indices are infinite.

### Corollary 1.1 (critical curve $a+c=2b$)

If $a,b,c\in(0,2)$, $a+c=2b$ and $(a,b,c)\neq(t,t,t)$ for every $t$, then
$\kappa_+(F)=\kappa_-(F)=\infty$. On the diagonal $a=b=c=t$ the indices are
$(1,\infty)$, $(1,0)$, $(\infty,0)$ according as $t\in(1,2)$, $t=1$,
$t\in(0,1)$.

### Corollary 1.2 (role of $b=1$)

The line $b=1$ carries all non-trivial finite indices:
$a,c\in(0,1]$ ($(a,c)\neq(1,1)$) gives $(\kappa_+,\kappa_-)=(\infty,1)$,
$a,c\in[1,2)$ ($(a,c)\neq(1,1)$) gives $(2,\infty)$, while the mixed-sign
case $b=1$ with one of $a,c$ below $1$ and the other above $1$ has
$(\kappa_+,\kappa_-)=(\infty,\infty)$.

---

## 2. Imported scalar facts and two elementary lemmas

We use the following facts for the scalar kernel $K_\alpha$ of (1.5); they
are the archived scalar theorem of Krein I, member `m3` (restated here only
to fix notation, not claimed as new).

**Scalar input (archived, `swarm_smy58rl4k_m3`).** For $\alpha\in(0,2)$:
1. If $0<\alpha<1$, then $K_\alpha(Z)\succ0$ for every pairwise distinct
   $Z\in\mathbb C_+^n$.
2. If $\alpha=1$, then $K_1(z,w)\equiv1$.
3. If $1<\alpha<2$, then for every pairwise distinct $Z$ and every
   $c=(c_1,\dots,c_n)\in\mathbb C^n$ with $\sigma:=\sum_{j=1}^n c_j=0$,
   $$
   \sum_{j,k=1}^n\bar c_j c_kK_\alpha(z_j,z_k)
   =-\lambda_\alpha\int_0^\infty s^\alpha
     \left|\sum_{j=1}^n\frac{\bar c_j}{s+z_j}\right|^2ds<0
   \qquad(c\neq0),
   \tag{2.1}
   $$
   where $\lambda_\alpha=-\sin(\pi\alpha)/\pi>0$; moreover
   $K_\alpha(i,i)=\sin(\pi\alpha/2)>0$. Consequently
   $$
   n_+\bigl(K_\alpha(Z)\bigr)\le1,\qquad
   n_-\bigl(K_\alpha(Z)\bigr)\ge n-1,
   \tag{2.2}
   $$
   and $\kappa_+(z^\alpha)=1$, $\kappa_-(z^\alpha)=\infty$.

The formulas behind (2.1) are the Beta-integral representations
$$
K_\alpha(z,w)=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
 \frac{s^\alpha}{(s+z)(s+\bar w)}\,ds\qquad(0<\alpha<1),
\tag{2.3a}
$$
and, for $1<\alpha<2$ with $a_\alpha=\sin(\pi\alpha/2)$ and
$\lambda_\alpha=-\sin(\pi\alpha)/\pi>0$,
$$
K_\alpha(z,w)=a_\alpha-\lambda_\alpha\int_0^\infty s^\alpha
\left[\frac{1}{(s+z)(s+\bar w)}-\frac{1}{1+s^2}\right]ds.
\tag{2.3b}
$$
We also use $K_\alpha(z,z)=\operatorname{Im}(z^\alpha)/\operatorname{Im}z$.

### Lemma 2.1 (the test point $z_0=1+i$)

Define
$$
h(\alpha):=K_\alpha(1+i,1+i)
=2^{\alpha/2}\sin\frac{\pi\alpha}{4},\qquad 0<\alpha<2.
\tag{2.4}
$$
Then $h$ is strictly increasing on $(0,2)$ and $h(1)=1$. In particular
$$
0<h(\alpha)<1\ (\alpha<1),\qquad h(1)=1,\qquad 1<h(\alpha)<2\ (\alpha>1).
\tag{2.5}
$$

**Proof.** With $1+i=\sqrt2\,e^{i\pi/4}$ we get
$(1+i)^\alpha=2^{\alpha/2}e^{i\pi\alpha/4}$, hence
$K_\alpha(1+i,1+i)=\operatorname{Im}((1+i)^\alpha)=2^{\alpha/2}\sin(\pi\alpha/4)$.
Also
$$
h'(\alpha)=2^{\alpha/2}\left[
\frac{\log2}{2}\sin\frac{\pi\alpha}{4}
+\frac{\pi}{4}\cos\frac{\pi\alpha}{4}\right]>0
\quad(0<\alpha<2),
$$
because both sine and cosine are positive on $(0,\pi/2)$. Finally
$h(1)=\sqrt2\sin(\pi/4)=1$. $\square$

### Lemma 2.2 (boundary localization)

Let $a,b,c\in(0,2)$ and let $N(s)$ be the matrix (1.6).

* If $N(s_*)$ has a positive eigenvalue for some $s_*>0$, then
  $\kappa_+(F_{a,b,c})=\infty$.
* If $N(s_*)$ has a negative eigenvalue for some $s_*>0$, then
  $\kappa_-(F_{a,b,c})=\infty$.

**Proof.** Suppose first that $N(s_*)$ has a positive eigenvalue. Choose a
vector $v\in\mathbb C^2$ and $\delta>0$ such that
$v^*N(s_*)v>\delta$. By continuity of $s\mapsto N(s)$ there is an open
interval $J\subset(0,\infty)$ containing $s_*$ such that
$$
v^*N(s)v\ge\frac{\delta}{2}>0\qquad(s\in J).
\tag{2.6}
$$
Fix any integer $n\ge1$ and choose $n$ pairwise distinct
$s_1,\dots,s_n\in J$. Put
$$
z_j=-s_j+i\varepsilon,\qquad \varepsilon>0,\qquad j=1,\dots,n.
\tag{2.7}
$$
We record the expansion of the blocks of $K_F(Z)$ as $\varepsilon\downarrow0$.
For $s>0$ write $z=-s+i\varepsilon=se^{i(\pi-\eta)}$ with
$\eta=\arctan(\varepsilon/s)=O(\varepsilon)$. For any $\alpha\in(0,2)$,
$$
z^\alpha=s^\alpha e^{i\pi\alpha}(1-i\alpha\eta+O(\eta^2)),
$$
so, for $\alpha\neq1$,
$$
K_\alpha(z,z)=\frac{\operatorname{Im}(z^\alpha)}{\varepsilon}
=\frac{s^\alpha\sin(\pi\alpha)}{\varepsilon}+O(s^{\alpha-1}).
\tag{2.8a}
$$
For $\alpha=1$, $K_1(z,z)=1=0/\varepsilon+1$. Hence, uniformly for
$s_j$ in a compact subinterval of $J$,
$$
K_F(z_j,z_j)=\frac{1}{\varepsilon}N(s_j)+R_j(\varepsilon),
\qquad \sup_j\|R_j(\varepsilon)\|=O(1)
\quad(\varepsilon\downarrow0).
\tag{2.8b}
$$
For $j\neq k$, the denominator $z_j-\bar z_k=s_k-s_j+i(\varepsilon+\varepsilon)\to s_k-s_j\neq0$
and the numerator tends to $s_j^\alpha e^{i\pi\alpha}-\bar s_k^\alpha e^{-i\pi\alpha}$,
which is finite; hence
$$
\sup_{j\neq k}\|K_F(z_j,z_k)\|\le C,
\qquad \varepsilon\downarrow0,
\tag{2.8c}
$$
with $C$ independent of $\varepsilon$ (the formula also gives $1$ when
$\alpha=1$).

Now test the quadratic form of the $2n\times2n$ matrix $K_F(Z)$ on vectors
$c=(t_1v,\dots,t_nv)\in(\mathbb C^2)^n$, $t=(t_1,\dots,t_n)\in\mathbb C^n$.
Using (2.6)–(2.8c),
$$
c^*K_F(Z)c
=\sum_{j=1}^n|t_j|^2v^*\left(\frac{1}{\varepsilon}N(s_j)+R_j(\varepsilon)\right)v
 +\sum_{j\neq k}\bar t_jt_k\,v^*K_F(z_j,z_k)v
\ge\left(\frac{\delta}{2\varepsilon}-C_0\right)\sum_{j=1}^n|t_j|^2
 -C_1n\sum_{j=1}^n|t_j|^2,
$$
for constants $C_0,C_1$ independent of $\varepsilon,n$ in the fixed compact
neighborhood. For $\varepsilon$ small enough the coefficient is positive, so
$K_F(Z)$ is positive definite on an $n$-dimensional subspace. Thus
$n_+(K_F(Z))\ge n$. Since $n$ is arbitrary, $\kappa_+(F)=\infty$.

If $N(s_*)$ has a negative eigenvalue, choose $v$ with $v^*N(s_*)v<-\delta$;
the same computation with $v$ shows $n_-(K_F(Z))\ge n$ for arbitrarily large
$n$, so $\kappa_-(F)=\infty$. $\square$

### Lemma 2.3 (Sylvester facts)

(i) If $A,D$ are Hermitian matrices on a finite-dimensional space and
$D\succeq0$, then $n_-(D+A)\le n_-(A)$. Indeed, on any subspace where
$D+A$ is negative definite one has $\langle Av,v\rangle\le\langle(D+A)v,v\rangle<0$,
so $A$ is negative definite there and the dimension is at most $n_-(A)$.

(ii) If a Hermitian quadratic form $Q$ on a complex vector space agrees
with a semidefinite form on a subspace $V$, one has
$n_+(Q)\le\operatorname{codim}V$; more precisely, if $Q\le0$ on $V$, then
every subspace on which $Q>0$ is definite meets $V$ trivially, hence has
dimension at most $\operatorname{codim}V$.

---

## 3. Classification of the boundary symbol $N(s)$

### Proposition 3.1 (semidefinite triples)

Let $a,b,c\in(0,2)$ and $N(s)=N_{a,b,c}(s)$ as in (1.6).

1. $N(s)$ is positive semidefinite for every $s>0$ and $N\not\equiv0$
   if and only if either
   $$
   \text{(P1)}\quad a=b=c\in(0,1),
   \qquad\text{or}\qquad
   \text{(P2)}\quad b=1,\ a,c\in(0,1],\ (a,c)\neq(1,1).
   \tag{3.1}
   $$
2. $N(s)$ is negative semidefinite for every $s>0$ and $N\not\equiv0$
   if and only if either
   $$
   \text{(N1)}\quad a=b=c\in(1,2),
   \qquad\text{or}\qquad
   \text{(N2)}\quad b=1,\ a,c\in[1,2),\ (a,c)\neq(1,1).
   \tag{3.2}
   $$
3. $N(s)\equiv0$ if and only if $a=b=c=1$.
4. In every remaining case $N(s)$ has a positive eigenvalue for some
   $s>0$ and a negative eigenvalue for some $s>0$.

**Proof.** Write $\sigma_\alpha:=\sin(\pi\alpha)$ for $\alpha\in(0,2)$.
The diagonal entries of $N(s)$ are $s^a\sigma_a$ and $s^c\sigma_c$, and
$$
\det N(s)=s^{a+c}\sigma_a\sigma_c-s^{2b}\sigma_b^2
=s^{2b}\bigl(s^{a+c-2b}\sigma_a\sigma_c-\sigma_b^2\bigr).
\tag{3.3}
$$

**(1) Positive semidefiniteness.** If $N(s)\succeq0$ for all $s>0$, its
diagonal entries are nonnegative for all $s>0$, so $\sigma_a\ge0$ and
$\sigma_c\ge0$, i.e. $a,c\in(0,1]$.

If $b=1$, then $\sigma_b=0$ and $N(s)=\operatorname{diag}(s^a\sigma_a,s^c\sigma_c)\succeq0$;
it is nonzero unless $\sigma_a=\sigma_c=0$, i.e. $a=c=1$, which is case
(P2) excluded.

If $b\neq1$, then $\sigma_b\neq0$. From (3.3) and
$\det N(s)\ge0$ for all $s>0$ we must have $\sigma_a\sigma_c>0$ (otherwise
the first term is $\le0$ while the second is $>0$ for every $s$), and the
power $s^{a+c-2b}$ must be constant: if $a+c-2b>0$, send $s\downarrow0$;
if $a+c-2b<0$, send $s\to\infty$; in either case
$s^{a+c-2b}\sigma_a\sigma_c\to0$ and $\det N(s)<0$ eventually. Hence
$a+c=2b$. Using $a+c=2b$ and $a-c=2(a-b)$,
$$
\sigma_a\sigma_c-\sigma_b^2
=\frac{\cos(\pi(a-c))-\cos(2\pi b)}{2}
 -\frac{1-\cos(2\pi b)}{2}
=\frac{\cos(2\pi(a-b))-1}{2}\le0.
\tag{3.4}
$$
Thus $\det N(s)\ge0$ forces equality in (3.4), i.e.
$\cos(2\pi(a-b))=1$, hence $a-b\in\mathbb Z$. Since $0<a,b<1$ and
$|a-b|<1$, this gives $a=b$, and then $c=2b-a=b$. Therefore
$a=b=c\in(0,1)$, which is (P1). Conversely, in (P1),
$N(s)=s^a\sin(\pi a)\begin{pmatrix}1&1\\1&1\end{pmatrix}\succeq0$ and is
nonzero because $\sin(\pi a)>0$; in (P2), $N(s)$ is a nonzero diagonal
matrix with nonnegative entries. This proves (1).

**(2) Negative semidefiniteness.** If $N(s)\preceq0$ for all $s>0$, then
$\sigma_a\le0$ and $\sigma_c\le0$, i.e. $a,c\in[1,2)$. If $b=1$,
$N(s)$ is diagonal with nonpositive entries, nonzero unless $a=c=1$,
giving (N2). If $b\neq1$, the same determinant argument as above forces
$a,c\in(1,2)$ and $a+c=2b$ (if one of $a,c$ is $1$, then
$\sigma_a\sigma_c=0$ and $\det N(s)=-s^{2b}\sigma_b^2<0$ for all $s$).
Again (3.4) forces $a=b=c\in(1,2)$, which is (N1), and the converse is
immediate.

**(3)** $N(s)\equiv0$ means $s^a\sigma_a=s^b\sigma_b=s^c\sigma_c=0$ for all
$s>0$, so $\sigma_a=\sigma_b=\sigma_c=0$; on $(0,2)$ this happens exactly
at $1$, hence $a=b=c=1$.

**(4)** If $N$ is not positive semidefinite for all $s>0$ and not negative
semidefinite for all $s>0$, then there are $s_1,s_2>0$ such that
$N(s_1)$ is not positive semidefinite (hence has a negative eigenvalue)
and $N(s_2)$ is not negative semidefinite (hence has a positive
eigenvalue). The remaining cases are exactly those not covered by (1)–(3).
$\square$

**Remark 3.2 (Schur-complement reading of the critical curve).**
For $\sigma_a\neq0$ the Schur complement of the $(1,1)$-entry of $N(s)$ is
$$
S(s)=s^c\sigma_c-\frac{s^{2b-a}\sigma_b^2}{\sigma_a}
=\frac{\det N(s)}{s^a\sigma_a}.
\tag{3.5}
$$
Its sign is the sign of $\det N(s)$ up to the sign of $s^a\sigma_a$. The
power balance $a+c=2b$ is the critical curve on which $S(s)$ has a constant
sign; the trigonometric identity (3.4) shows that even on this curve the
Schur complement cannot have the semidefinite sign unless $a=b=c$. Off the
curve $a+c=2b$, $s^{a+c-2b}$ varies from $0$ to $\infty$, so the Schur
complement changes sign and the boundary symbol is indefinite somewhere.

---

## 4. Proof of Theorem 1

Let $F=F_{a,b,c}$.

### 4.1 Generic case (row 6)

If $(a,b,c)$ is not in one of the five parameter sets of Theorem 1, then
Proposition 3.1(4) gives $s_+,s_->0$ such that $N(s_+)$ has a positive
eigenvalue and $N(s_-)$ has a negative eigenvalue. Lemma 2.2 yields
$\kappa_+(F)=\infty$ and $\kappa_-(F)=\infty$.

### 4.2 Row 1: $a=b=c\in(0,1)$

Here $F(z)=z^aA$ with $A=\begin{pmatrix}1&1\\1&1\end{pmatrix}=vv^T$,
$v=(1,1)^T$. Hence
$$
K_F(z,w)=K_a(z,w)A.
\tag{4.1}
$$
For pairwise distinct $Z$, the block matrix $K_F(Z)$ is, up to the ordering
of the $2n$ coordinates, the Kronecker product $K_a(Z)\otimes A$. Since
$A$ has eigenvalues $2$ and $0$, $K_F(Z)$ is unitarily congruent to
$2K_a(Z)\oplus0_n$. By the scalar input, $K_a(Z)\succ0$ for $a\in(0,1)$;
therefore
$$
n_+(K_F(Z))=n,\qquad n_-(K_F(Z))=0,\qquad n_0(K_F(Z))=n.
\tag{4.2}
$$
Taking $n\to\infty$ gives $\kappa_+(F)=\infty$, while $\kappa_-(F)=0$.

### 4.3 Row 2: $b=1$, $a,c\in(0,1]$, $(a,c)\neq(1,1)$

Here $K_1(z,w)\equiv1$ and
$$
K_F(z,w)=\begin{pmatrix}K_a(z,w)&1\\1&K_c(z,w)\end{pmatrix}.
\tag{4.3}
$$

**Lower bound $\kappa_-(F)\ge1$.** Take $n=1$ and $z_0=1+i$. By Lemma 2.1,
$$
K_F(z_0,z_0)=
\begin{pmatrix}h(a)&1\\1&h(c)\end{pmatrix},
\qquad
h(a),h(c)\in(0,1],\quad h(a)h(c)<1.
\tag{4.4}
$$
Its determinant $h(a)h(c)-1$ is negative (and its trace
$h(a)+h(c)>0$), so its inertia is $(1,1,0)$. Hence
$\kappa_-(F)\ge1$.

**Upper bound $\kappa_-(F)\le1$.** Fix $n$ and pairwise distinct $Z$; put
$e=(1,\dots,1)^T\in\mathbb C^n$ and let $ee^T\in\mathbb C^{n\times n}$ be
the all-ones matrix.

*If $a,c<1$:* the scalar guarantees give $K_a(Z)\succ0$ and $K_c(Z)\succ0$.
Write
$$
K_F(Z)=D+P,\qquad
D=\operatorname{diag}\bigl(K_a(Z),K_c(Z)\bigr)\succ0,\qquad
P=J\otimes(ee^T),\quad
J=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\tag{4.5}
$$
The eigenvalues of $J$ are $1,-1$, and $ee^T$ has rank one with nonzero
eigenvalue $n$; hence $P$ has exactly one negative eigenvalue,
$n_-(P)=1$. Lemma 2.3(i) with $A=P$, $D\succeq0$ gives
$n_-(K_F(Z))\le n_-(P)=1$.

*If exactly one of $a,c$ equals $1$:* by symmetry assume $a=1$, $c<1$.
Then $K_a(Z)=ee^T$ and
$$
K_F(Z)=D+P,\qquad
D=\operatorname{diag}\bigl(0,\,K_c(Z)\bigr)\succeq0,\qquad
P=B\otimes(ee^T),\quad
B=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
\tag{4.6}
$$
Here $\det B=-1$, so $B$ has one positive and one negative eigenvalue;
tensoring with the rank-one matrix $ee^T$ leaves exactly one negative
eigenvalue, $n_-(P)=1$. Again Lemma 2.3(i) gives
$n_-(K_F(Z))\le1$. (The case $c=1$, $a<1$ is identical after swapping the
two components.)

Hence $\kappa_-(F)=1$. Finally $\kappa_+(F)=\infty$: if $a<1$ then
restricting the quadratic form to vectors $(u_1,\dots,u_n,0,\dots,0)$
gives $K_a(Z)\succ0$ of dimension $n$; if $a=1$ then $c<1$ and restricting
to the second component gives $K_c(Z)\succ0$ of dimension $n$. Thus
$n_+(K_F(Z))\ge n$ for arbitrarily large $n$, and $\kappa_+(F)=\infty$.

### 4.4 Row 3: $a=b=c\in(1,2)$

Again $F(z)=z^aA$ with $A=vv^T$ as in §4.2, so
$K_F(Z)\cong2K_a(Z)\oplus0_n$. By the scalar input (2.2),
$n_+(K_a(Z))\le1$ and $n_-(K_a(Z))\ge n-1$ for every $n$ and $Z$; at
$z=i$, $K_a(i,i)=\sin(\pi a/2)>0$ gives $n_+=1$ for $n=1$. Therefore
$$
\kappa_+(F)=\sup_{n,Z}n_+(K_F(Z))=1,
\qquad
\kappa_-(F)=\sup_{n,Z}n_-(K_a(Z))=\infty.
\tag{4.7}
$$

### 4.5 Row 4: $b=1$, $a,c\in[1,2)$, $(a,c)\neq(1,1)$

Again $K_F$ has the form (4.3).

**Lower bound $\kappa_+(F)\ge2$.** Take $n=1$ and $z_0=1+i$. By Lemma 2.1,
$h(a),h(c)\in[1,2)$ and at least one of them is $>1$, so
$$
\det K_F(z_0,z_0)=h(a)h(c)-1>0,
\qquad
\operatorname{tr}K_F(z_0,z_0)=h(a)+h(c)>0.
\tag{4.8}
$$
Hence the $2\times2$ matrix $K_F(z_0,z_0)$ is positive definite, i.e.
$n_+=2$, and $\kappa_+(F)\ge2$.

**Upper bound $\kappa_+(F)\le2$.** Fix $n,Z$ and write a coefficient vector
in $\mathbb C^{2n}$ as $(u,v)$ with $u,v\in\mathbb C^n$. Put
$$
\sigma_u:=\sum_{j=1}^n u_j,\qquad \sigma_v:=\sum_{j=1}^n v_j,
\qquad
V:=\{(u,v):\sigma_u=\sigma_v=0\}\subset\mathbb C^{2n}.
\tag{4.9}
$$
Since $V$ is the intersection of two independent hyperplanes,
$\dim_{\mathbb C}V=2n-2$. On $V$:

* the cross term $K_b=K_1\equiv1$ contributes
  $\bar\sigma_u\sigma_v+\bar\sigma_v\sigma_u=0$;
* the diagonal term with exponent $1$ contributes $|\sigma_u|^2=0$
  (respectively $|\sigma_v|^2=0$);
* each diagonal term with exponent $\alpha\in(1,2)$ equals the scalar form
  (2.1), which is $\le0$ on the hyperplane $\sum c_j=0$ (strictly negative
  for nonzero $c$).

Consequently the quadratic form $Q$ of $K_F(Z)$ satisfies $Q\le0$ on $V$.
By Lemma 2.3(ii), $n_+(K_F(Z))\le\operatorname{codim}V=2$. Hence
$\kappa_+(F)=2$.

Finally, since $(a,c)\neq(1,1)$ and $a,c\in[1,2)$, at least one of
$a,c$ lies in $(1,2)$. Restricting the quadratic form to the corresponding
single component (say $v$ if $c>1$) gives the scalar kernel $K_c(Z)$,
whose negative index is unbounded by the scalar input; hence
$\kappa_-(F)=\infty$. (Equivalently, Proposition 3.1 gives that $N(s)$ is
negative semidefinite and nonzero, so Lemma 2.2 yields $\kappa_-=\infty$.)

### 4.6 Row 5: $a=b=c=1$

Here $F(z)=zA$ and
$$
K_F(z,w)=\frac{z-\bar w}{z-\bar w}A=A
\qquad(z,w\in\mathbb C_+).
\tag{4.10}
$$
Thus $K_F(Z)=A\otimes(ee^T)$ where $e=(1,\dots,1)^T\in\mathbb C^n$. This
matrix has rank $1$ and is positive semidefinite (its only nonzero
eigenvalue is $2n>0$), so its inertia is $(1,0,2n-1)$ for every $n$.
Hence $\kappa_+(F)=1$ and $\kappa_-(F)=0$.

This completes the proof of Theorem 1 and of Corollaries 1.1–1.2. $\square$

---

## 5. Scope, limitations, and what is not claimed

1. **Branch-cut scope.** All statements concern the Hermitian kernel
   $K_F(z,w)$ on $\mathbb C_+\times\mathbb C_+$ and its finite Pick
   matrices. We do not claim that $F_{a,b,c}$ or any entry $z^\alpha$ is
   meromorphic on $\mathbb C\setminus\mathbb R$; the powers have a branch
   cut on $(-\infty,0]$ and non-real boundary values there. Thus the
   theorem is an index statement on $\mathbb C_+$ in the sense of the
   archived scalar work, not a claim in the meromorphic class
   $N_\kappa(\mathbb C\setminus\mathbb R)$.

2. **No operator realization or physical claim.** No self-adjoint relation
   or model in a Pontryagin space is constructed, and no statement about a
   quantum field, ghost decoupling, or reflection positivity is made. The
   result is the finite-dimensional Pick-kernel index classification
   underlying such realization questions.

3. **Parameter range and endpoints.** The theorem covers all
   $a,b,c\in(0,2)$ and includes the internal boundary values
   $a,b,c=1$ exactly. The endpoints $\alpha=0$ and $\alpha=2$ are not
   covered. At $\alpha=2$ one has $\sin(2\pi)=0$ but
   $K_2(z,w)=z+\bar w\not\equiv0$, so the boundary symbol $N(s)$ no longer
   captures the kernel; at $\alpha=0$ the scalar kernel vanishes. No claim
   is made there.

4. **Matrix size and structure.** The theorem is specific to $2\times2$
   matrices with symmetric power entries
   $\begin{pmatrix}z^a&z^b\\z^b&z^c\end{pmatrix}$. No extension to
   $3\times3$ matrices, general non-symmetric exponent matrices, or
   arbitrary matrix-valued Nevanlinna functions is claimed.

5. **Discontinuity at the diagonal.** The indices are not continuous in
   the exponents near $(1,1,1)$: at $(1,1,1)$ one has $(1,0)$ while
   nearby generic triples have $(\infty,\infty)$ and the lines
   $a=b=c\ne1$ have one infinite index. This is a genuine feature of the
   boundary-symbol degeneracy at $\sin(\pi\alpha)=0$, not an omission.

6. **Verification versus proof.** `verify.py` is a deterministic
   consistency check of symbolic identities, high-precision scalar values,
   boundary asymptotics and finite inertia counts; the proof of Theorem 1
   is the analytic argument of §§2–4, not the numerical computation.

7. **No priority claim.** No literature-priority statement is made.

---

## 6. Relation to archived work and novelty separation

* **Archived scalar input.** The definitions of $K_f$, $K_f(Z)$,
  $\kappa_\pm$ and the complete scalar table for $z^\alpha$ are taken from
  `results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`.
  We use its scalar facts (Lemma in §2) and do not re-prove or claim them.
* **Gap filled.** The scalar theorem leaves open the operator-valued/
  matrix-valued extension: indeed `results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m8/report.md`
  explicitly lists “No higher-dimensional or matrix-valued extension” in
  its scope limitations (for its block-Toeplitz context), and the Krein I
  `m3` report records only scalar Pick matrices. The present report supplies
  the complete $2\times2$ matrix-valued classification for the fractional
  power kernel: new phenomena are the finite non-zero indices
  $(\kappa_+,\kappa_-)=(\infty,1)$ and $(2,\infty)$ on the line $b=1$,
  the rank-two/constant-block mechanisms producing the upper bounds, and
  the exact boundary-symbol criterion with critical curve $a+c=2b$.
* **Disjointness from other archived Krein directions.** The archived
  directions treat finite-cycle rational covariance (m1), boundary triples
  (m2), scalar Pick kernel $z^\alpha$ (m3), finite-rank/sign-changing
  weights for fractional Laplacians (m4), PT-symmetric lattices (m5),
  Grünwald–Letnikov Hermitian parts (m6), Källén–Lehmann Hankel inertia
  (m7), Caputo work forms (m8), and the follow-up topics (KL thresholds,
  reflection positivity, boundary Hankel forms, PT rank-two, atomic
  ghosts, two-sided Sturm–Liouville, Ostrogradsky, Weyl laws). None of
  them studies matrix-valued Pick kernels or the classification above.
* **No literature-priority claim.** The $2\times2$ calculation is
  self-contained; we make no assertion about whether the explicit table
  appears elsewhere.

---

## 7. Verification summary

`verify.py` performs 38 checks and ends in `ALL CHECKS PASSED`
(`verify_output.txt`).

* **S (exact `sympy`):** determinant identity
  $\sigma_a\sigma_c-\sigma_b^2=(\cos(2\pi(a-b))-1)/2$ on $a+c=2b$;
  factorization (3.3) of $\det N(s)$; derivative and $h(1)=1$ for
  $h(\alpha)=2^{\alpha/2}\sin(\pi\alpha/4)$; eigenvalues of
  $A=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ (0 and 2),
  $J=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ ($\pm1$) and signs for
  $B=\begin{pmatrix}1&1\\1&0\end{pmatrix}$; $K_1\equiv1$.
* **M (60-digit `mpmath`):** $K_\alpha(i,i)=\sin(\pi\alpha/2)$ and
  $K_\alpha(1+i,1+i)=h(\alpha)$ over 11 sample orders (errors
  $<10^{-60}$); monotonicity and sign of $h$ across $\alpha=1$.
* **B:** diagonal boundary expansion
  $K_F(-s+i\varepsilon,-s+i\varepsilon)=\varepsilon^{-1}N(s)+O(1)$ and
  off-diagonal boundary limits for representative triples including
  $\alpha=1$ entries.
* **I:** finite-index inertia tests:
  row 1 gives $(n,0,n)$ for $n=1,2,3$; row 2 gives $n_-(z_0)=1$,
  $n_-\le1$ on multiple configurations and $n_+\ge3$ on axis
  configurations; row 3 gives $n_+\le1$ and $n_-(z_{\rm axis})=3$; row 4
  gives $n_+(z_0)=2$, $n_+\le2$ on multiple configurations and
  $n_-\ge2$ on axis configurations; row 5 gives $(1,0,2n-1)$.
* **G:** 11 generic triples, including both sides of the critical curve
  $a+c=2b$ and mixed-sign $b=1$ cases, give boundary-localized
  configurations with $n_+\ge3$ and $n_-\ge3$; on the critical curve
  $a+c=2b$ with non-equal exponents $\det N(s)<0$ on a grid of $s>0$.
* **C:** the algebraic classification rule of Proposition 3.1 agrees with
  direct eigenvalue sampling of $N(s)$ on all $343$ triples of
  $\{0.25,0.5,0.75,1,1.25,1.5,1.75\}^3$.
