# Fractional jets and invariant algebraic curves of linear Caputo systems

## Summary of proved results

Let $0<\alpha<1$ and let ${}^{C}_{0}D_t^{\alpha}$ denote the Caputo fractional
derivative of order $\alpha$ (Section 1). For a matrix $A\in M_2(\mathbb C)$
consider the linear Caputo system
$$
{}^{C}_{0}D_t^{\alpha} z(t)=A z(t),\qquad z(0)=z_0\in\mathbb C^2.
\tag{1}
$$
Its solution is $z(t)=E_\alpha(A t^\alpha)z_0$, where
$E_\alpha(w)=\sum_{k\ge0}w^k/\Gamma(\alpha k+1)$ is the Mittag-Leffler
function and $E_\alpha(At^\alpha)=\sum_{k\ge0}A^k t^{\alpha k}/\Gamma(\alpha k+1)$.
An affine algebraic curve $C\subset\mathbb C^2$, irreducible and defined by
$f\in\mathbb C[x,y]$, is **invariant** for (1) if every local solution of (1)
with $z(0)\in C$ stays in $C$ for all $t\ge0$ for which it is defined.

**Theorem A (analytic algebraic solutions are equilibria).**
Let $F:\mathbb C^n\to\mathbb C^n$ be polynomial and $0<\alpha<1$. If a
solution $z(t)$ of ${}^{C}_{0}D_t^{\alpha}z=F(z)$ is algebraic over
$\mathbb C(t)$ and holomorphic at $t=0$, then $z(t)$ is constant and
$F(z(t))=0$ identically. In particular no nonconstant algebraic solution germ
of a Caputo polynomial system is holomorphic at the initial time.

**Theorem B (complete classification of invariant algebraic curves).**
For $0<\alpha<1$, the invariant irreducible affine algebraic curves of (1) are
exactly those in the following table.

| Jordan type of $A$ | Invariant irreducible affine curves |
|---|---|
| $A=0$ | every irreducible affine algebraic curve |
| $A=\lambda I,\ \lambda\ne0$ | all affine lines through $0$ |
| diagonalizable, eigenvalues $\lambda,\mu$ distinct, $\lambda\mu\ne0$ | the two eigenlines through $0$ |
| diagonalizable, eigenvalues $0,\mu$ with $\mu\ne0$ | all affine lines parallel to the $\mu$-eigenspace, and the $0$-eigenspace line |
| $A=\lambda I+N$, $N^2=0$, $N\ne0$, $\lambda\ne0$ | the eigenline $\ker N=\operatorname{im}N$ |
| $A=N\ne0$, $N^2=0$ | all affine lines parallel to $\operatorname{im}N$ |

The classification is over $\mathbb C$. For real $A$, it gives the real curves
by taking those defined over $\mathbb R$.

Two immediate sharp consequences are:

* **(Rotation has no real invariant algebraic curve.)** For
  $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ (system
  ${}^{C}_{0}D_t^\alpha x=-y,\ {}^{C}_{0}D_t^\alpha y=x$), the only complex
  invariant irreducible algebraic curves are the two complex eigenlines
  $y=\pm i x$. Hence there is no nonconstant real algebraic invariant curve;
  in particular the circle $x^2+y^2=1$, although invariant for the classical
  rotation $(x,y)\mapsto(-y,x)$, is not invariant for $0<\alpha<1$.
* **(Fractionalization destroys classical Darboux parabolas.)** For
  $A=\operatorname{diag}(1,2)$, the classical flow $(x,y)\mapsto(e^t x,e^{2t}y)$
  preserves every parabola $y=cx^2$, whereas for every $0<\alpha<1$ the only
  invariant irreducible algebraic curves of (1) are the two coordinate axes.
  The obstruction appears at the second fractional jet: the coefficient
  $$
  \delta_2(\alpha)=\frac{1}{\Gamma(2\alpha+1)}-\frac{1}{2\Gamma(\alpha+1)^2}
  \tag{2}
  $$
  satisfies $\delta_2(\alpha)>0$ for $0<\alpha<1$, while
  $\delta_2(1)=0$. At $\alpha=1$ the second jet condition degenerates and the
  classical Darboux parabola returns.

**Theorem C (explicit algebraic Riemann–Liouville solutions).**
Let $0<\alpha<1$, $n\ge2$, and let ${}^{RL}_{0}D_t^\alpha$ be the
Riemann–Liouville derivative. Set
$$
\beta=-\frac{\alpha}{n-1}\in(-1,0),\qquad
L(\beta)=\frac{\Gamma(\beta+1)}{\Gamma(\beta+1-\alpha)}.
\tag{3}
$$
Then nonzero monomial functions $y(t)=c\,t^\beta$ satisfy
${}^{RL}_{0}D_t^\alpha y=y^n$ on $t>0$ if and only if
$c^{n-1}=L(\beta)$. Consequently:
1. if $\alpha\in\mathbb Q\cap(0,1)$ and $\alpha\ne (n-1)/n$, then
   $L(\beta)\ne0$ and there are exactly $n-1$ nonzero complex constants $c$
   with $c^{n-1}=L(\beta)$; each $y=c\,t^\beta$ is an algebraic Puiseux
   function over $\mathbb C(t)$;
2. if $\alpha=(n-1)/n$, then $\beta+1-\alpha=0$, $1/\Gamma(0)=0$,
   $L(\beta)=0$, and there is no nonzero monomial solution (the zero solution
   remains);
3. if $\alpha\notin\mathbb Q$, then a nonzero monomial solution is
   $c\,t^\beta$ with $\beta$ irrational, hence is not algebraic over
   $\mathbb C(t)$.

---

## 1. Definitions and imported classical facts

For $0<\alpha<1$ and $f\in AC[0,T]$, the Caputo and Riemann–Liouville
derivatives based at $0$ are
$$
{}^{C}_{0}D_t^\alpha f(t)
 =\frac{1}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}f'(s)\,ds,
\tag{4}
$$
$$
{}^{RL}_{0}D_t^\alpha f(t)
 =\frac{d}{dt}\left(\frac{1}{\Gamma(1-\alpha)}
   \int_0^t(t-s)^{-\alpha}f(s)\,ds\right).
\tag{5}
$$
For a power $t^\beta$,
$$
{}^{RL}_{0}D_t^\alpha t^\beta
 =\frac{\Gamma(\beta+1)}{\Gamma(\beta+1-\alpha)}\,t^{\beta-\alpha}
 \quad(\beta>-1),
\tag{6}
$$
and for an analytic function $f(t)=\sum_{m\ge1}a_mt^m$ at $t=0$,
$$
{}^{C}_{0}D_t^\alpha f(t)
 =\sum_{m\ge1}a_m\frac{\Gamma(m+1)}{\Gamma(m+1-\alpha)}
   t^{m-\alpha},\qquad t>0.
\tag{7}
$$
The Mittag-Leffler function $E_\alpha(w)=\sum_{k\ge0}w^k/\Gamma(\alpha k+1)$
is entire. For a matrix $A$ and $0<\alpha<1$, the unique continuous solution
of (1) on $[0,\infty)$ is
$$
z(t)=E_\alpha(A t^\alpha)z_0
 =\sum_{k\ge0}\frac{A^kz_0}{\Gamma(\alpha k+1)}t^{\alpha k}.
\tag{8}
$$
Indeed, applying (6) termwise (with $\beta=\alpha k$ and using
$\Gamma(\alpha k+1-\alpha)=\Gamma(\alpha(k-1)+1)$) gives
${}^{C}_{0}D_t^\alpha t^{\alpha k}
 =\Gamma(\alpha k+1)t^{\alpha(k-1)}/\Gamma(\alpha(k-1)+1)$ for $k\ge1$ and
$0$ for $k=0$; hence (8) satisfies (1). Uniqueness follows by applying $I^\alpha$
to (1), which yields the Volterra equation
$z(t)=z_0+I^\alpha(Az)(t)$, and iterating the standard Gronwall–Volterra
estimate; see the sources listed in `sources.md`.

We also use the following standard algebraic facts over $\mathbb C$:
* a homogeneous polynomial in two variables factors into linear forms
  (binary form factorisation);
* if an irreducible polynomial $f$ divides a polynomial $g$ of the same total
  degree, then $g=\lambda f$ with $\lambda\ne0$;
* if $N\in M_2(\mathbb C)$ is nilpotent then the derivation
  $D_N=y\partial_x$ in a Jordan basis is locally nilpotent on polynomials and
  its only eigenvalue on every finite-dimensional polynomial space is $0$;
* the digamma function $\psi$ is strictly increasing on $(0,\infty)$; this
  follows from $\psi'(x)=\sum_{k=0}^\infty(x+k)^{-2}>0$.

These are classical facts; no unproved fractional-calculus assertion is used.

## 2. Proof of Theorem A

Write $z(t)=\sum_{m\ge0}a_mt^m$ with $a_m\in\mathbb C^n$, convergent for
$|t|<\varepsilon$. Since $z$ is holomorphic at $0$, $F(z(t))$ is holomorphic at
$0$ and has a power series containing only nonnegative integral powers of $t$.
By (7),
$$
{}^{C}_{0}D_t^\alpha z(t)
 =\sum_{m\ge1}a_m\frac{\Gamma(m+1)}{\Gamma(m+1-\alpha)}t^{m-\alpha}.
\tag{9}
$$
Suppose $z$ is not constant, and let $m\ge1$ be the least index with
$a_m\ne0$. Since $0<\alpha<1$, the exponent $m-\alpha$ is not an integer, and
the coefficient $a_m\Gamma(m+1)/\Gamma(m+1-\alpha)$ is nonzero because
$m+1-\alpha>0$. All terms with index $>m$ in (9) have exponents strictly
larger than $m-\alpha$. Thus the left side of (9) has a nonzero term at the
nonintegral exponent $m-\alpha$, whereas $F(z(t))$ has only integral powers.
This is impossible. Hence $a_m=0$ for all $m\ge1$, $z$ is constant, and
$0={}^{C}_{0}D_t^\alpha z=F(z(t))$. $\square$

## 3. Proof of Theorem B

### 3.1 The two-jet lemma

Let $C=\{f=0\}$ be an irreducible affine plane curve of degree $d$ invariant
under (1). For small real $t>0$ put $M(t)=E_\alpha(A t^\alpha)$. Then
$M(0)=I$, so $M(t)\in GL_2(\mathbb C)$ for $0<t\ll1$. Since $M(t)C\subset C$
and $f\circ M(t)$ has degree $d$ (linear substitution), whereas $f$ is
irreducible and vanishes on $M(t)C$, $f$ divides $f\circ M(t)$. Degrees being
equal,
$$
f(M(t)z)=\lambda(t)f(z),\qquad t>0\ \text{small},\quad \lambda(t)\ne0.
\tag{10}
$$
Put $s=t^\alpha$ and $N(s)=E_\alpha(As)=\sum_{k\ge0}A^ks^k/\Gamma(\alpha k+1)$.
Choose $z_0$ with $f(z_0)\ne0$. Then
$\lambda(s):=f(N(s)z_0)/f(z_0)$ is an entire function of $s$, and (10) for
positive real $s$ implies the polynomial identity
$$
f(N(s)z)=\lambda(s)f(z)
\tag{11}
$$
for all complex $s$ (both sides have coefficients entire in $s$ and agree on
an open real set). At $s=0$, $\lambda(0)=1$.

For $B\in M_2(\mathbb C)$ define the derivation
$$
D_B f(z)=\nabla f(z)\cdot(Bz).
\tag{12}
$$
In particular $D_I=x\partial_x+y\partial_y$ is the Euler derivation. Put
$\gamma_k=\Gamma(\alpha k+1)$ and
$\gamma_1=\Gamma(\alpha+1)>0$, $\gamma_2=\Gamma(2\alpha+1)>0$. Since
$N(s)=I+sA/\gamma_1+s^2A^2/\gamma_2+O(s^3)$ and
$D_A^2f=D_A(D_Af)=D_{A^2}f+\text{Hess}_f(Az,Az)$, Taylor expansion of (11)
gives
$$
f(N(s)z)=f(z)+\frac{s}{\gamma_1}D_Af(z)
 +s^2\left[
 \left(\frac1{\gamma_2}-\frac1{2\gamma_1^2}\right)D_{A^2}f(z)
 +\frac1{2\gamma_1^2}D_A^2f(z)\right]+O(s^3).
\tag{13}
$$
Write $\lambda(s)=1+\lambda_1s+\lambda_2s^2+O(s^3)$. Comparing the
coefficients of $s$ and $s^2$ in (11) yields
$$
D_A f=c f,\qquad c=\gamma_1\lambda_1,
\tag{14}
$$
and, using $D_A^2f=c^2f$ from (14),
$$
\delta_2(\alpha)\,D_{A^2}f
 =\left(\lambda_2-\frac{c^2}{2\gamma_1^2}\right)f,
\qquad
\delta_2(\alpha)=\frac1{\gamma_2}-\frac1{2\gamma_1^2}.
\tag{15}
$$

**Lemma 1.** For every $0<\alpha<1$, $\delta_2(\alpha)>0$.

*Proof.* Let $h(\alpha)=\log\Gamma(2\alpha+1)-2\log\Gamma(\alpha+1)-\log2$.
Then $h(1)=0$ and
$h'(\alpha)=2\psi(2\alpha+1)-2\psi(\alpha+1)>0$ for $\alpha>0$, since
$2\alpha+1>\alpha+1>0$ and $\psi$ is increasing. Hence $h(\alpha)<h(1)=0$ for
$0<\alpha<1$, i.e. $\Gamma(2\alpha+1)<2\Gamma(\alpha+1)^2$, which is
equivalent to $\delta_2(\alpha)>0$. $\square$

By (15) and Lemma 1, there are scalars $c,\kappa\in\mathbb C$ such that
$$
D_A f=cf,\qquad D_{A^2}f=\kappa f.
\tag{16}
$$
Thus every invariant curve must be a common eigenpolynomial of the two
derivations $D_A$ and $D_{A^2}$.

### 3.2 Solving the two eigen-equations when $A\ne0$

Choose Jordan coordinates for $A$.

**(i) $A=\lambda I$, $\lambda\ne0$.** Here $D_A=\lambda D_I$. The equation
$D_Af=cf$ says that $D_If=(c/\lambda)f$. Decomposing $f$ into homogeneous
parts and noting that $D_I$ acts on degree $j$ by multiplication by $j$, only
one homogeneous degree can occur. Thus $f$ is homogeneous. A homogeneous
polynomial in $\mathbb C[x,y]$ factors into linear forms; irreducibility forces
$\deg f=1$. Hence $C$ is a line through $0$. Conversely $N(s)=E_\alpha(\lambda s)I$
is scalar, so every line through $0$ is invariant.

**(ii) $A$ diagonalizable with distinct eigenvalues $\lambda,\mu$,
$\lambda\mu\ne0$.** Cayley–Hamilton gives
$A^2=(\lambda+\mu)A-\lambda\mu I$. Since $\lambda\mu\ne0$, a scalar multiple of
$I$ is a linear combination of $A$ and $A^2$. Taking the corresponding
combination of the equations (16) shows $D_If$ is a scalar multiple of $f$;
hence $f$ is homogeneous. In an eigenbasis of $A$,
$D_A=\lambda x\partial_x+\mu y\partial_y$. On a monomial $x^iy^{d-i}$ of
degree $d$, its eigenvalue is $i\lambda+(d-i)\mu$. Because $\lambda\ne\mu$,
these eigenvalues are pairwise different as $i$ varies. Therefore $f$ is a
single monomial $x^iy^{d-i}$. Irreducibility over $\mathbb C$ forces $d=1$,
so $C$ is one of the two eigenlines. Conversely, in an eigenbasis
$N(s)=\operatorname{diag}(E_\alpha(\lambda s),E_\alpha(\mu s))$, which keeps
each eigenline invariant.

**(iii) $A$ diagonalizable with eigenvalues $0,\mu$, $\mu\ne0$.** In a basis
with $A=\operatorname{diag}(0,\mu)$, we have
$D_A=\mu y\partial_y$. Then $D_Af=cf$ forces $f$ to be homogeneous of a single
degree $j$ in $y$:
$f(x,y)=P(x)y^j$. Irreducibility leaves only two possibilities: $j=0$ and
$P(x)$ linear over $\mathbb C$, giving a vertical line $x=a$ (parallel to
the $\mu$-eigenspace), or $j=1$ and $P$ constant, giving the line $y=0$
(the $0$-eigenspace). Conversely,
$N(s)=\operatorname{diag}(1,E_\alpha(\mu s))$ fixes every vertical line
$x=a$ and fixes $y=0$ pointwise.

**(iv) $A=\lambda I+N$ with $\lambda\ne0$, $N^2=0$, $N\ne0$ (non-scalar
Jordan block).** Here
$A^2=\lambda^2I+2\lambda N$, so
$A^2-2\lambda A=-\lambda^2 I$. Again $I$ is a linear combination of $A$ and
$A^2$, so (16) forces $f$ homogeneous, say of degree $d$. Choose coordinates
with
$N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$, so $D_N=y\partial_x$. On homogeneous
polynomials of degree $d$, $D_A=\lambda d I+D_N$. Since $D_N$ is nilpotent on
this space (its powers raise the $y$-degree strictly), the equation
$D_Af=cf$ forces $D_Nf=(c-\lambda d)f$; the only eigenvalue of the nilpotent
operator $D_N$ is $0$, so $c=\lambda d$ and $D_Nf=y f_x=0$. Hence $f=g(y)$ and
homogeneity gives $f=c y^d$. Irreducibility forces $d=1$, so $f=y$: the
eigenline $\ker N=\operatorname{im}N$. Conversely $\ker N$ is invariant under
every function of $A$, hence under $N(s)$.

### 3.3 Solving the two eigen-equations when $A$ is nilpotent or zero

**(v) $A=N\ne0$, $N^2=0$.** In the Jordan basis above,
$D_N=y\partial_x$. The equation $D_Af=cf$ becomes $D_Nf=cf$. Since $D_N$ is
locally nilpotent, $c=0$ and $yf_x=0$. Thus $f=g(y)$; irreducibility over
$\mathbb C$ forces $g$ linear, so $f=y-b$. This is precisely an affine line
parallel to $\operatorname{im}N$ (the $x$-axis). Conversely
$E_\alpha(sN)=I+sN/\Gamma(\alpha+1)$ yields the translation
$(x,y)\mapsto(x+cy,y)$, which preserves every line $y=b$.

**(vi) $A=0$.** Then $N(s)\equiv I$, and every irreducible algebraic curve is
invariant.

The six cases exhaust all $2\times2$ complex matrices, proving the table and
Theorem B. $\square$

## 4. Consequences and sharpness of the alpha threshold

**(a) The rotation.** For $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ the
eigenvalues are $\pm i$, distinct and nonzero. By Theorem B the invariant
complex affine algebraic curves are precisely the eigenlines; solving
$A(1,\mp i)=\pm i(1,\mp i)$ gives $y=\pm i x$ (equivalently
$x\pm iy=0$). Neither complex line is real, so no real algebraic curve
different from a point is invariant. In particular, taking $z_0=(1,0)$,
$$
\tag{17}
z(t)=\bigl(\operatorname{Re}E_\alpha(is),\,\operatorname{Im}E_\alpha(is)\bigr),
\quad s=t^\alpha,
$$
so $x(t)^2+y(t)^2=|E_\alpha(is)|^2\ne1$ for $t>0$ small; the unit circle is
not invariant. Notice that the classical rotation is tangent to the circle,
so the usual Darboux tangency condition $D_Af=0$ is satisfied by
$f=x^2+y^2-1$ when $A$ is skew-symmetric, yet $f$ fails the second jet
condition (16).

**(b) The Darboux parabola.** For $A=\operatorname{diag}(1,2)$ and
$f=y-cx^2$ with $c\ne0$, one computes in eigencoordinates
$D_A=x\partial_x+2y\partial_y$ and $D_{A^2}=x\partial_x+4y\partial_y$:
$$
D_Af=2y-2cx^2=2f,\qquad
D_{A^2}f=4y-2cx^2=2f+2y\notin\mathbb Cf.
\tag{18}
$$
Thus the first jet condition (classical Darboux tangency) holds, but the
second fails since $\delta_2(\alpha)>0$. Directly,
$f(E_\alpha(s),E_\alpha(2s))-f(1,1)$ begins in $s^2$ with the nonzero
coefficient $2\delta_2(\alpha)$ (after centering $c=1$, $x_0=y_0=1$):
$$
E_\alpha(2s)-E_\alpha(s)^2
 =\left(\frac4{\gamma_2}-\frac2{\gamma_2}-\frac1{\gamma_1^2}\right)s^2+O(s^3)
 =2\delta_2(\alpha)s^2+O(s^3).
\tag{19}
$$
At $\alpha=1$, $\gamma_2=2\gamma_1^2=2$, so $\delta_2(1)=0$; indeed
$e^{2t}=(e^t)^2$ and $y=cx^2$ is classically invariant. This shows that
$0<\alpha<1$ is essential and identifies the exact algebraic obstruction.

**(c) Fractional Darboux first integrals.** Call a polynomial $P\in\mathbb C[x,y]$
a *flow first integral* of (1) if $P(E_\alpha(As)z)=P(z)$ for all $s$ and all
$z$. The same two-jet argument with $\lambda\equiv1$ gives
$D_A P=0$ and (using (13) and $D_A^2P=0$) $D_{A^2}P=0$. Solving these common
kernel equations in the Jordan cases of Section 3 yields:
* if $A=0$, every polynomial is a first integral;
* if $\operatorname{rank}A=1$, the first integrals are exactly the
  polynomials in one variable $P(\ell(z))$, where $0\ne\ell\in\ker A^{T}$
  (in coordinates: $P(x)$ for $\operatorname{diag}(0,\mu)$, $P(y)$ for
  $\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$);
* if $\operatorname{rank}A=2$, the only polynomial first integrals are
  constants.
For $\operatorname{rank}A=1$ the converse is immediate from
$E_\alpha(As)=I+f(s)A$ and $\ell A=0$; for rank $2$ the common kernel of
$D_A,D_{A^2}$ is trivial because in an eigenbasis the conditions
$i\lambda+j\mu=0$ and $i\lambda^2+j\mu^2=0$ force $i=j=0$ when
$\lambda\mu(\lambda-\mu)\ne0$, and the Jordan case was treated in (iv).

## 5. Proof of Theorem C

The formula (6) applies for $\beta>-1$. With
$\beta=-\alpha/(n-1)\in(-1,0)$ one has
$\beta-\alpha=n\beta$. Therefore, for $c\ne0$,
$$
{}^{RL}_{0}D_t^\alpha(c\,t^\beta)
 =cL(\beta)t^{\beta-\alpha}
 =cL(\beta)t^{n\beta},
\qquad
(c\,t^\beta)^n=c^nt^{n\beta}.
\tag{20}
$$
Equality holds iff $cL(\beta)=c^n$, i.e. $c^{n-1}=L(\beta)$.

Here
$$
1+\beta-\alpha
 =1-\frac{\alpha}{n-1}-\alpha
 =\frac{(n-1)(1-\alpha)-\alpha}{n-1}
 =\frac{(n-1)-n\alpha}{n-1}.
\tag{21}
$$
For $0<\alpha<1$ and $n\ge2$ this number lies in $(-1,1]$ and equals $0$
exactly when $\alpha=(n-1)/n$; it is never a negative integer. The numerator
$1+\beta=(n-1-\alpha)/(n-1)>0$. Hence $L(\beta)$ is finite and nonzero unless
$\alpha=(n-1)/n$, where $\Gamma(\beta+1-\alpha)=\Gamma(0)$ has a pole and
$1/\Gamma(0)=0$, so $L(\beta)=0$. This proves (1)–(3) of Theorem C, since
$t^\beta$ is algebraic over $\mathbb C(t)$ exactly when $\beta\in\mathbb Q$.
$\square$

## 6. Proof-status and verification

* **Proved in this report:** Lemma 1, Theorem A, Theorem B, the corollaries in
  Section 4 (rotation, Darboux parabola, fractional Darboux first integrals),
  and Theorem C. The proofs are self-contained up to the standard facts listed
  in Section 1 and `sources.md`.
* **Imported classical facts:** existence/uniqueness and Mittag-Leffler
  representation for linear Caputo systems; Caputo/RL power formulas (6)–(7);
  standard complex polynomial algebra and monotonicity of the digamma
  function. All are identified in `sources.md`.
* **Not claimed / open:** classification of invariant algebraic curves for
  *nonlinear* fractional systems; classification of all non-monomial
  algebraic solutions of the scalar Riemann–Liouville equation
  ${}^{RL}_{0}D_t^\alpha y=y^n$. Theorem C only classifies monomial
  algebraic solutions; it makes no assertion about more general algebraic
  Puiseux solutions. Theorem A concerns algebraic solutions holomorphic at
  $0$; branch-type algebraic solutions are not classified.
* **Deterministic verification:** `verify.py` performs fixed-precision
  (mpmath dps $=60$) and exact sympy checks of: the power/Mittag-Leffler
  identities; positivity of $\delta_2(\alpha)$ and its exact vanishing at
  $\alpha=1$; the two-jet coefficient formula (13); the simultaneous
  eigen-equation classification for representative matrices of all six Jordan
  types and representative non-invariant curves; exact invariance of every
  listed curve; rank-one/rank-two polynomial first-integral tests;
  non-invariance of the classical Darboux parabola at fractional
  order; non-invariance of the circle and nonexistence of real eigenlines for
  the rotation; the no-go of Theorem A; and the algebraic monomial solutions
  and exceptional order of Theorem C (30 checks in total). Its saved output
  `verify_output.txt` ends with `ALL CHECKS PASSED`.
