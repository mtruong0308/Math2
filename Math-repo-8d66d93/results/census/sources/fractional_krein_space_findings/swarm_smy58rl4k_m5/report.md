# A four-site PT-symmetric fractional lattice operator: exact exceptional point, positive metric, and Krein-space index

## Summary

Let $C_4$ be the cycle graph on $\mathbb Z/4\mathbb Z$, let
$\Delta_4=2I-A_{C_4}$ be its graph Laplacian, and for $s>0$ let
$L_s=(-\Delta_4)^s$ be the fractional discrete Laplacian defined by spectral
calculus. With $V=\operatorname{diag}(0,1,0,-1)$ and $\gamma\in\mathbb R$, set
$$A_{s,\gamma}=L_s+i\gamma V .$$
The parity $P$ of the cycle ($j\mapsto -j\bmod 4$) makes $A_{s,\gamma}$
PT-symmetric.  After the real orthonormal parity-Fourier change of basis,
$A_{s,\gamma}$ is the direct sum of a scalar $2^s$ and the $3\times3$
complex-symmetric block
$$A_3=\begin{pmatrix}
0&0&ig\\
0&a&-ig\\
ig&-ig&b
\end{pmatrix},\qquad b=2^s>1,\quad a=b^2=4^s,\quad
g=\frac{\gamma}{\sqrt2}.$$
We prove the following three statements.

1. **(Sharp spectral threshold.)**  Put $y=g^2=\gamma^2/2$.  The
   characteristic polynomial of $A_3$ is
   $p(\lambda)=\lambda^3-(a+b)\lambda^2+(ab+2y)\lambda-ay$.
   Its discriminant is the explicit cubic $D_b(y)$ in (2.3) below.
   For every $b>1$, $D_b$ is strictly decreasing on $\mathbb R$
   and has a unique positive zero $y_c(b)$.  For
   $0\le y<y_c(b)$ the spectrum of $A_{s,\gamma}$ is real; at
   $y=y_c(b)$ one has an exceptional point (Jordan block of size $2$ for
   $b\ne2$; a single block of size $3$ together with one size-$1$ block
   for $b=2$, where $y_c(2)=2$ and $\gamma_c=2$); for $y>y_c(b)$ there is a
   non-real complex-conjugate pair.

2. **(Exact positive metric below threshold.)**  For
   $|\gamma|<\gamma_c(s):=\sqrt{2y_c(2^s)}$ there is an explicit
   positive-definite Hermitian matrix $\eta$ with
   $A_{s,\gamma}^{\dagger}\eta=\eta A_{s,\gamma}$.  It is written in
   closed form in terms of the three real roots of $p$ in (4.1)--(4.4).
   For $|\gamma|\ge\gamma_c(s)$ no positive-definite Hermitian solution
   exists (at threshold this follows from the nontrivial Jordan block,
   above threshold from the non-real eigenvalues).

3. **(Krein/Pontryagin structure.)**  The parity matrix $P$ has signature
   $(3,1)$ (exactly one negative eigenvalue), so $(\mathbb C^4,
   [x,y]_P:=\langle x,Py\rangle)$ is a Pontryagin space $\Pi_1$ with
   Pontryagin index $\kappa=1$.  For every $s>0$ and every
   $\gamma\in\mathbb R$ (including the broken phase), $A_{s,\gamma}$ is
   self-adjoint in this Pontryagin space: $A_{s,\gamma}^{\dagger}P
   =P A_{s,\gamma}$.  The active block carries $P_3=\operatorname{diag}(1,1,-1)$,
   also of index $1$.

Thus the same finite-dimensional fractional PT-symmetric operator exhibits
both structures: an indefinite Krein metric $P$ of index $1$ for all
parameters, and a positive quasi-Hermitian metric $\eta$ exactly in the
unbroken phase, with a sharp exceptional-point transition between them.

---

## 1. The model and its parity-Fourier reduction

Identify the vertices of $C_4$ with $j\in\{0,1,2,3\}$ modulo $4$.  The graph
Laplacian is
$$\Delta_4=
\begin{pmatrix}
2&-1&0&-1\\
-1&2&-1&0\\
0&-1&2&-1\\
-1&0&-1&2
\end{pmatrix}.$$
Its eigenvalues are $0,2,2,4$.  For $s>0$ we define the fractional discrete
Laplacian $L_s=\Delta_4^s$ by the spectral theorem; it is real symmetric
with eigenvalues $0,2^s,2^s,4^s$.

Define the parity permutation $P$ by $(P\psi)_j=\psi_{-j\bmod4}$, and let
$T$ be complex conjugation.  Set
$$V=\operatorname{diag}(0,1,0,-1),\qquad A_{s,\gamma}=L_s+i\gamma V.$$
Since $V_{-j}=-V_j$ and $L_s$ commutes with $P$, we have
$$P\,T\,A_{s,\gamma}\,T\,P=A_{s,\gamma},$$
i.e.\ $A_{s,\gamma}$ is PT-symmetric.  Also $L_s^T=L_s$ and $V^T=V$, so
$A_{s,\gamma}^T=A_{s,\gamma}$ (complex symmetric), hence
$A_{s,\gamma}^{\dagger}=\overline{A_{s,\gamma}}$.

Consider the real orthonormal basis
$$\varphi_0=\frac12\begin{pmatrix}1\\1\\1\\1\end{pmatrix},\quad
\varphi_2=\frac12\begin{pmatrix}1\\-1\\1\\-1\end{pmatrix},\quad
\varphi_{1c}=\frac1{\sqrt2}\begin{pmatrix}1\\0\\-1\\0\end{pmatrix},\quad
\varphi_{1s}=\frac1{\sqrt2}\begin{pmatrix}0\\1\\0\\-1\end{pmatrix}.$$
Let $U$ be the orthogonal matrix with these columns.  Direct computation gives
$$U^TU=I_4,\qquad
U^T\Delta_4U=\operatorname{diag}(0,4,2,2),\qquad
U^TVU=
\begin{pmatrix}
0&0&0&2^{-1/2}\\
0&0&0&-2^{-1/2}\\
0&0&0&0\\
2^{-1/2}&-2^{-1/2}&0&0
\end{pmatrix}.$$
Consequently, in the ordering $(\varphi_0,\varphi_2,\varphi_{1s},\varphi_{1c})$
(which differs from the column ordering above only by swapping the last two
columns),
$$U^TA_{s,\gamma}U=
\begin{pmatrix}
A_3&0\\
0&b
\end{pmatrix},\qquad
A_3=\begin{pmatrix}
0&0&ig\\
0&a&-ig\\
ig&-ig&b
\end{pmatrix},$$
with
$$b=2^s>1,\qquad a=b^2=4^s,\qquad g=\frac{\gamma}{\sqrt2}. \tag{1.1}$$
The fourth mode $\varphi_{1c}$ is decoupled and has the real eigenvalue
$b=2^s$.  Parity acts in this ordering as
$P=\operatorname{diag}(1,1,-1,1)$ (positive on $\varphi_0,\varphi_2,\varphi_{1c}$,
negative on $\varphi_{1s}$).  Since the change of basis is real orthogonal,
all metric and spectral statements below transfer to the original site basis
by $U(\cdot)U^T$.

Note also that replacing $\gamma$ by $-\gamma$ conjugates $A_{s,\gamma}$,
so the spectrum depends on $\gamma$ only through $y=g^2=\gamma^2/2$.
We may therefore take $\gamma\ge0$, $y\ge0$.

---

## 2. Characteristic polynomial and discriminant

A direct determinant computation gives
$$\det(\lambda I_3-A_3)
=\lambda^3-(a+b)\lambda^2+(ab+2g^2)\lambda-ag^2
=:p(\lambda). \tag{2.1}$$
Equivalently, $p(\lambda)=\lambda(\lambda-a)(\lambda-b)+2g^2\lambda-ag^2$.
Since the fourth mode has eigenvalue $b$,
$$\det(\lambda I_4-U^TA_{s,\gamma}U)=(\lambda-b)\,p(\lambda). \tag{2.2}$$
Writing $y=g^2$ and using $a=b^2$, the discriminant
$\operatorname{Disc}_\lambda(p)=\prod_{i<j}(\lambda_i-\lambda_j)^2$
of the cubic $p$ is
$$D_b(y)=-32y^3+b^2(13b^2-4b+4)y^2+(-4b^8+10b^7-10b^6)y+b^8(b-1)^2. \tag{2.3}$$

### Lemma 2.1 (monotonicity and unique positive zero)
For every $b>1$, the function $D_b$ is strictly decreasing on
$\mathbb R$.  It satisfies
$$D_b(0)=b^8(b-1)^2>0,\qquad \lim_{y\to-\infty}D_b(y)=+\infty,\qquad
\lim_{y\to+\infty}D_b(y)=-\infty. \tag{2.4}$$
Since $D_b(0)>0$ and $D_b$ is strictly decreasing, $D_b(y)>0$ for all $y<0$;
hence $D_b$ has exactly one real zero, and it is positive.  Call it
$y_c(b)$.  In fact
$$D_b(0)>0,\quad D_b(y_c(b))=0,\quad D_b'(y_c(b))\le0,$$
with strict inequality when $b\ne2$.  Moreover
$$D_b\!\left(\frac{b^2}{2}\right)
=-\frac{b^6(b-2)^2(4b^2+4b+3)}{4}\le0, \tag{2.5}$$
so $0<y_c(b)\le b^2/2$, with equality if and only if $b=2$.  At $b=2$,
$$D_2(y)=-32(y-2)^3,\qquad y_c(2)=2. \tag{2.6}$$

**Proof.**  Set
$C_2=b^2(13b^2-4b+4)$ and $C_1=-4b^8+10b^7-10b^6$.  Then
$D_b'(y)=-96y^2+2C_2y+C_1$.  The discriminant of this quadratic in $y$ is
$$4C_2^2+384C_1
=4\left(C_2^2+96C_1\right)
=-4b^4(b-2)^2(215b^2+4b-4). \tag{2.7}$$
For $b>1$ we have $215b^2+4b-4>215+4-4>0$, so the discriminant is
$\le0$, with equality only at $b=2$.  Since the leading coefficient $-96$
is negative, $D_b'(y)\le0$ for all real $y$, with equality only at the
single point $y=2$ when $b=2$; hence $D_b$ is strictly decreasing for
every $b>1$.  Together with $D_b(0)=b^8(b-1)^2>0$ and
$D_b(y)\to-\infty$ as $y\to+\infty$, this shows that $D_b$ has exactly one
real zero $y_c(b)$, that $y_c(b)>0$, that $D_b>0$ for $y<y_c(b)$ and
$D_b<0$ for $y>y_c(b)$.  The identity (2.5) is obtained by substituting $y=b^2/2$
into (2.3); if $b\ne2$ then $D_b(b^2/2)<0$ and the monotonicity gives
$y_c(b)<b^2/2$.  If $b=2$, direct substitution in (2.3) gives
$-32(y-2)^3$.  $\square$

### Remark 2.2
No closed radical is needed in the statements; $y_c(b)$ is the unique
positive root of the explicit cubic $D_b(y)=0$.  At $b=2$ it is exactly
$2$.  Numerically, for $s=0.25,0.5,0.75,1,1.25,1.5,2,3$ one finds
$\gamma_c(s)=\sqrt{2y_c(2^s)}\approx
0.166682,\ 0.458688,\ 0.965894,\ 2,\ 2.031193,\ 2.292565,\ 3.069541,\ 5.859682$.
The exact value $\gamma_c(1)=2$ follows from (2.6).

---

## 3. Theorem 1: sharp spectral phase diagram

### Theorem 1
Let $s>0$, $b=2^s$, $a=b^2$, $g=\gamma/\sqrt2$, $y=g^2$, and let
$y_c(b)>0$ be as in Lemma 2.1.  Then:

1. If $0\le y<y_c(b)$, all four eigenvalues of $A_{s,\gamma}$ are real.
   For $y>0$ and $b\ne2$ they are all simple; for $b=2$ and $0\le y<2$
   they are $2$ (multiplicity $2$) and $2\pm\sqrt{4-2y}=2\pm\sqrt{4-\gamma^2}$.
2. At $y=y_c(b)$ the cubic $p$ has a double root $\lambda_*(b)$ and a
   simple root.  For $b\ne2$, the block $A_3$ has a single Jordan block of
   size $2$ at $\lambda_*(b)$ and one block of size $1$ at the simple root;
   the decoupled eigenvalue $b$ is simple and different from both.
   For $b=2$ one has $y_c=2$, $p(\lambda)=(\lambda-2)^3$, and the full
   matrix $A_{1,2}$ has Jordan form $J_3(2)\oplus J_1(2)$.
3. If $y>y_c(b)$, the cubic $p$ has one real root and a non-real
   conjugate pair; consequently $A_{s,\gamma}$ has a non-real
   complex-conjugate pair of eigenvalues.  In particular no
   positive-definite Hermitian $\eta$ can satisfy
   $A_{s,\gamma}^{\dagger}\eta=\eta A_{s,\gamma}$ in this regime.

**Proof.**  The cubic $p$ is monic with real coefficients.  It has three
distinct real roots iff its discriminant is positive, one real root and a
non-real conjugate pair iff the discriminant is negative.  By Lemma 2.1,
$D_b(y)>0$ for $0<y<y_c(b)$ and $D_b(y)<0$ for $y>y_c(b)$.  At $y=0$
the roots of $p$ are $0,a,b$, distinct because $a=b^2>b>1$.  This proves
the discriminant statements.

At $y=y_c(b)>0$ the discriminant vanishes, so $p$ has a multiple root.
A triple root would mean
$p(\lambda)=(\lambda-\lambda_0)^3$, hence comparing coefficients:
$3\lambda_0=a+b$, $3\lambda_0^2=ab+2y$, $\lambda_0^3=ay$.  Eliminating
$\lambda_0,y$ gives
$$-\frac{b^3(b-2)(7b^2-b+1)}{54}=0,$$
whose only root $b>1$ is $b=2$.  Thus for $b\ne2$ the multiple root is
exactly a double root.  (For $b=2$, substituting $a=4,b=2,y=2$ gives
$p(\lambda)=(\lambda-2)^3$.)

It remains to check the Jordan structure.  For any $\lambda\notin\{0,a\}$,
the first two rows of $(A_3-\lambda I)v=0$ are
$-\lambda v_1+igv_3=0$ and $(a-\lambda)v_2-igv_3=0$, so
$v_1=igv_3/\lambda$, $v_2=igv_3/(a-\lambda)$; hence the eigenspace is
one-dimensional whenever $\lambda\notin\{0,a\}$.  We have
$p(0)=-ag^2\ne0$ (for $g>0$) and $p(a)=ag^2\ne0$, so the double root
$\lambda_*(b)$ is not $0$ or $a$; its geometric multiplicity is therefore
$1$, which means that the algebraic multiplicity $2$ produces one Jordan
block of size $2$.  For $b=2$, at $y=2$ the root $\lambda=2$ has algebraic
multiplicity $3$ and geometric multiplicity $1$, hence a single Jordan
block of size $3$.  The additional decoupled scalar block is $J_1(b)$.

Finally, for $y>y_c(b)$ the non-real conjugate pair exists because $p$
has real coefficients and negative discriminant.  If a positive-definite
Hermitian $\eta$ satisfied $A^{\dagger}\eta=\eta A$, then
$\eta^{1/2}A\eta^{-1/2}$ would be Hermitian and similar to $A$, so all
eigenvalues of $A$ would be real, a contradiction.  $\square$

### Corollary 3.1 (the exactly solvable case $s=1$)
For $s=1$ ($b=2,a=4$), one has $y_c=2$, $\gamma_c=2$, and
$$p(\lambda)=(\lambda-2)(\lambda^2-4\lambda+2y)
=(\lambda-2)(\lambda-2-\sqrt{4-2y})(\lambda-2+\sqrt{4-2y}).$$
Thus for $0\le\gamma<2$ the four eigenvalues are
$2,2,2+\sqrt{4-\gamma^2},2-\sqrt{4-\gamma^2}$; at $\gamma=2$ they all
coalesce at $2$ with Jordan form $J_3(2)\oplus J_1(2)$; for $\gamma>2$
there is the complex pair $2\pm i\sqrt{\gamma^2-4}$.  In the active block
$A_3-2I$ has rank $2$ and $(A_3-2I)^2$ has rank $1$ and
$(A_3-2I)^3=0$.

**Proof.**  Insert $a=4,b=2$ into (2.1) and factor; the rank statements are
immediate from the single $J_3(2)$ block.  $\square$

---

## 4. Theorem 2: exact positive metric in the unbroken phase

We first record the standard criterion.

### Lemma 4.1 (positive metric criterion)
A matrix $A\in M_n(\mathbb C)$ admits a positive-definite Hermitian
matrix $\eta$ with $A^{\dagger}\eta=\eta A$ if and only if $A$ is
diagonalizable and has real spectrum.

**Proof.**  If $\eta>0$, then $B=\eta^{1/2}A\eta^{-1/2}$ satisfies
$$B^{\dagger}=\eta^{-1/2}A^{\dagger}\eta^{1/2}
=\eta^{-1/2}(\eta A\eta^{-1})\eta^{1/2}=B,$$
so $B$ is Hermitian and hence diagonalizable with real eigenvalues; $A$ is
similar to $B$.  Conversely, if $A=SDS^{-1}$ with $D$ real diagonal, then
$\eta=(SS^{\dagger})^{-1}=(S^{\dagger})^{-1}S^{-1}$ is Hermitian positive
definite and a direct calculation gives $A^{\dagger}\eta=\eta A$.
$\square$

For $0\le y<y_c(b)$ all eigenvalues of $A_3$ are real and, for $g>0$,
simple (in particular at $y=0$ the roots $0,a,b$ are distinct; for $b=2$
there is the additional decoupled eigenvalue $b$, which causes no problem
for the block $A_3$).  Let $\lambda_1,\lambda_2,\lambda_3$ be the three
roots of $p$ (taken in any order), and define
$$v_j=\begin{pmatrix}ig/\lambda_j\\[2pt] ig/(a-\lambda_j)\\[2pt]1\end{pmatrix},
\qquad
w_j=1+\frac{g^2}{\lambda_j^2}+\frac{g^2}{(a-\lambda_j)^2}
=\|v_j\|^2>0. \tag{4.1}$$
(The denominators are nonzero because $p(0)=-ag^2\ne0$ and
$p(a)=ag^2\ne0$.)  Define
$$\eta_3=\sum_{j=1}^3 \frac{1}{w_j}\,\overline{v_j}\,v_j^T . \tag{4.2}$$
Here $\overline{v_j}v_j^T$ has entries $(\overline{v_j})_r(v_j)_s$; it is
Hermitian rank-one positive semidefinite because
$x^{\dagger}(\overline{v_j}v_j^T)x=|v_j^Tx|^2$.

### Theorem 2
Let $s>0$, $b=2^s$, $a=b^2$, $g=\gamma/\sqrt2$, $y=g^2$, and
$|\gamma|<\gamma_c(s)=\sqrt{2y_c(b)}$.  For $g>0$ let $\eta_3$ be given by
(4.1)--(4.2); for $g=0$ set $\eta_3=I_3$.  Then:

1. $\eta_3$ is Hermitian positive definite and
   $A_3^{\dagger}\eta_3=\eta_3 A_3$.
2. Writing $\eta_4=\operatorname{diag}(\eta_3,1)$ in the parity-Fourier
   basis $(\varphi_0,\varphi_2,\varphi_{1s},\varphi_{1c})$,
   $$\eta_{\mathrm{site}}=U\eta_4U^T \tag{4.3}$$
   is Hermitian positive definite and satisfies
   $A_{s,\gamma}^{\dagger}\eta_{\mathrm{site}}
   =\eta_{\mathrm{site}}A_{s,\gamma}$.
3. Conversely, for $|\gamma|\ge\gamma_c(s)$ no positive-definite Hermitian
   matrix $\eta$ with $A_{s,\gamma}^{\dagger}\eta=\eta A_{s,\gamma}$
   exists.

Explicitly, the entries of $\eta_3$ are real on the diagonal and in the
$(1,2)$ position, and purely imaginary in the $(1,3)$ and $(2,3)$
positions:
$$\begin{aligned}
(\eta_3)_{11}&=\sum_{j=1}^3\frac{g^2}{w_j\lambda_j^2},&
(\eta_3)_{12}&=\sum_{j=1}^3\frac{g^2}{w_j\lambda_j(a-\lambda_j)},&
(\eta_3)_{13}&=\sum_{j=1}^3\frac{-ig}{w_j\lambda_j},\\
(\eta_3)_{22}&=\sum_{j=1}^3\frac{g^2}{w_j(a-\lambda_j)^2},&
(\eta_3)_{23}&=\sum_{j=1}^3\frac{-ig}{w_j(a-\lambda_j)},&
(\eta_3)_{33}&=\sum_{j=1}^3\frac{1}{w_j}.
\end{aligned} \tag{4.4}$$

**Proof.**  Since $A_3^T=A_3$, we have $A_3^{\dagger}=\overline{A_3}$.
For a real simple eigenvalue $\lambda_j$ of $A_3$, $A_3v_j=\lambda_jv_j$.
Conjugating gives $\overline{A_3}\,\overline{v_j}
=\lambda_j\overline{v_j}$, i.e.\ $A_3^{\dagger}\overline{v_j}
=\lambda_j\overline{v_j}$.  Also
$v_j^TA_3=(A_3v_j)^T=\lambda_jv_j^T$.  Therefore
$$A_3^{\dagger}(\overline{v_j}v_j^T)
=\lambda_j\overline{v_j}v_j^T
=\overline{v_j}(v_j^TA_3)
=(\overline{v_j}v_j^T)A_3.$$
Summing with positive weights $1/w_j$ gives
$A_3^{\dagger}\eta_3=\eta_3A_3$.

For positivity, for every $x\in\mathbb C^3$,
$$x^{\dagger}\eta_3x
=\sum_{j=1}^3\frac{|v_j^Tx|^2}{w_j}\ge0.$$
If $x\ne0$, not all the linear forms $v_j^Tx$ vanish: the three
eigenvectors $v_1,v_2,v_3$ belong to distinct eigenvalues, hence are
linearly independent, so the matrix with rows $v_j^T$ is invertible.
Thus $x^{\dagger}\eta_3x>0$ and $\eta_3>0$.  At $g=0$, $A_3$ is real
diagonal and $\eta_3=I_3$ works.

The block $\eta_4$ is positive because $\eta_3>0$, and
$U^TA_{s,\gamma}U=\operatorname{diag}(A_3,b)$ together with
$A_3^{\dagger}\eta_3=\eta_3A_3$ gives
$\eta_4$ as a metric for $\operatorname{diag}(A_3,b)$.  Since $U$ is
real orthogonal, (4.3) inherits positive definiteness and the metric
equation.

Conversely, if $|\gamma|\ge\gamma_c(s)$ then either $y>y_c(b)$ and
$A_3$ has non-real eigenvalues (Theorem 1(3)), or $y=y_c(b)$ and $A_3$
has a nontrivial Jordan block (Theorem 1(2)), hence is not diagonalizable.
By Lemma 4.1 neither case can admit a positive-definite metric.  $\square$

### Remark 4.2 (a general Hermitian solution family)
For $g\ne0$ and arbitrary real parameters $x,y,z$, every Hermitian
solution of $A_3^{\dagger}\eta=\eta A_3$ has the form
$$\eta(x,y,z)=
\begin{pmatrix}
p&q&ix\\
q&s&iy\\
-ix&-iy&z
\end{pmatrix}, \tag{4.5}$$
where
$$p=-z-\frac{g}{a}y-\frac{ab+g^2}{ag}x,\qquad
s=-z-\frac{g}{a}x+\frac{-a^2+ab-g^2}{ag}y,\qquad
q=-\frac{g}{a}(x+y). \tag{4.6}$$
The parity metric $P_3=\operatorname{diag}(1,1,-1)$ corresponds to
$x=y=0,z=-1$.  The metric $\eta_3$ of (4.2) is a positive member of this
family in the unbroken phase.  Formula (4.5)--(4.6) is checked
symbolically in \texttt{verify.py}; it shows that the set of Hermitian
metrics is three-dimensional before imposing positivity, and that
positivity is exactly what fails at the exceptional point.

---

## 5. Theorem 3: Krein-space structure and Pontryagin index

Let $P$ be the parity permutation matrix on $\mathbb C^4$,
$(P\psi)_j=\psi_{-j\bmod4}$, and define the Hermitian sesquilinear form
$$[x,y]_P:=\langle x,Py\rangle=x^{\dagger}Py, \tag{5.1}$$
where $\langle\cdot,\cdot\rangle$ is the standard positive inner product.

### Theorem 3
For every $s>0$ and every $\gamma\in\mathbb R$:

1. $P^2=I_4$ and $P$ has eigenvalues $+1$ with multiplicity $3$ and
   $-1$ with multiplicity $1$.  Hence $(\mathbb C^4,[\cdot,\cdot]_P)$ is
   a Pontryagin space $\Pi_1$ with Pontryagin index $\kappa=1$ (the
   maximal dimension of a $P$-negative subspace).
2. $A_{s,\gamma}$ is self-adjoint in this Pontryagin space:
   $$A_{s,\gamma}^{\dagger}P=P A_{s,\gamma}. \tag{5.2}$$
   Equivalently, $P\overline{A_{s,\gamma}}P=A_{s,\gamma}$ (PT-symmetry).
3. In the parity-Fourier basis,
   $P=\operatorname{diag}(1,1,-1,1)$ on
   $(\varphi_0,\varphi_2,\varphi_{1s},\varphi_{1c})$, and on the active
   three-dimensional block $P_3=\operatorname{diag}(1,1,-1)$ also has
   index $1$ and satisfies $A_3^{\dagger}P_3=P_3A_3$.

**Proof.**  The eigenvectors of $P$ in the site basis are $\varphi_0,
\varphi_2,\varphi_{1c}$ (eigenvalue $+1$) and $\varphi_{1s}$ (eigenvalue
$-1$), so the signature is $(3,1)$ and the number of negative squares is
one.  Since $P$ commutes with $\Delta_4$ (reflection of the cycle) and
$L_s=\Delta_4^s$, one has $PL_sP=L_s$.  Since $V_{-j}=-V_j$,
$PVP=-V$.  Also $A_{s,\gamma}^T=A_{s,\gamma}$, so
$A_{s,\gamma}^{\dagger}=\overline{A_{s,\gamma}}$.  Therefore
$$P A_{s,\gamma}^{\dagger}P
=P(L_s-i\gamma V)P=L_s+i\gamma V=A_{s,\gamma},$$
which is (5.2).  The block form follows from the explicit changes of basis
in Section 1.  $\square$

### Remark 5.1 (coexistence and failure of the two metrics)
For $|\gamma|<\gamma_c(s)$ the operator has two Hermitian metrics:
the indefinite parity metric $P$ (signature $(3,1)$, index $1$), which is
present for all $\gamma$, and the positive-definite metric
$\eta_{\mathrm{site}}$ of Theorem 2.  At and beyond the exceptional point
the positive metric disappears while $P$ remains a Krein metric; the
non-real eigenvalue pair above threshold is permitted for a
$P$-self-adjoint operator in a Pontryagin space.  Thus the transition is
not a loss of the Krein structure but a loss of positive-metric
(quasi-Hermitian/Hilbert) structure.

---

## 6. Scope, limitations, and relation to archived work

**What is proved.**  The results are complete and self-contained for the
four-site model $A_{s,\gamma}=(-\Delta_{C_4})^s+i\gamma
\operatorname{diag}(0,1,0,-1)$: exact characteristic polynomial,
discriminant monotonicity, unique threshold, Jordan structure, explicit
positive metric below threshold, non-existence beyond threshold, and
exact Pontryagin index $1$ for the Krein metric for all parameters.

**What is not claimed.**  This is a finite-dimensional lattice model, not
a continuum fractional differential operator; no claim is made about
continuum PT-symmetric fractional field theories, reflection positivity, or
K\"all\'en--Lehmann positivity.  The threshold $y_c(b)$ is defined as the
unique positive root of the explicit cubic (2.3); apart from the exact
special case $b=2$ ($s=1$) we do not rewrite it in radicals.  No
literature-priority claim is made.

**Relation to archived material.**
- The Euclidean reflection-positivity threshold $0<s\le1$ and the
  K\"all\'en--Lehmann density sign window $0<\alpha<1$ versus
  $1<\alpha<2$ in \texttt{results/fractional\_qft\_string\_findings.tex}
  concern a different object (Euclidean covariance / Lorentzian two-point
  function).  They are background motivation for studying sharp
  positive-metric boundaries, not inputs to the proofs here; we do not
  claim to resolve open problem 8 of that report.
- The archived operator/spectral volume
  \texttt{results/fractional\_operator\_spectral\_theory\_findings.tex}
  studies fractional powers of discrete Laplacians on cycles and, in
  Part VIII, a rank-one fractional Toeplitz model with a two-level
  exceptional point; its open point mentions PT-symmetric complex
  rank-one couplings.  The present model is different: it is a genuine
  finite PT-symmetric fractional lattice operator whose parity-Fourier
  reduction is a cubic block with a sharp discriminant threshold and an
  explicit positive metric.  No archived theorem is re-proved here.
- Standard finite-dimensional Krein/Pontryagin-space definitions and the
  positive-metric criterion of Lemma 4.1 are classical background; the
  explicit computations for this model are new to this report.

---

## 7. Verification

The file \texttt{verify.py} performs deterministic symbolic and high-precision
numerical checks:
- exact orthogonality of the parity-Fourier basis and the block form of
  $L_s,V,A_{s,\gamma}$;
- symbolic verification of (2.1), (2.3), (2.5), (2.7) and of the solution
  family (4.5)--(4.6);
- high-precision computation of $y_c(b)$ for several $s$, verification of
  the sign of $D_b$ on both sides and of the real/complex eigenvalue
  dichotomy;
- verification that $\eta_3$ in (4.2) is Hermitian positive definite,
  satisfies the metric equation, and that $\eta_{\mathrm{site}}$ satisfies
  the full $4\times4$ metric equation below threshold;
- verification of the parity signature $(3,1)$ and of
  $A_{s,\gamma}^{\dagger}P=P A_{s,\gamma}$;
- verification of the $s=1$ Jordan structure $J_3(2)\oplus J_1(2)$ and of
  the double-root rank statement at threshold for $s\ne1$.

Its saved output is \texttt{verify\_output.txt} and ends with
\texttt{ALL CHECKS PASSED}.
