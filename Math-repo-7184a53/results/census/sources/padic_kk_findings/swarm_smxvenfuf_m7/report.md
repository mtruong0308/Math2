# p-adic Kaluza--Klein reduction: algebraic identities, positivity/action obstructions, and Berkovich tropicalisation

**Member m7 (swarm `smxvenfuf`, direction d6).**  All files referenced below live in
`.ultramath/smxvenfuf/m7/`.

## 0. Summary of results

We formulate a p-adic Kaluza--Klein (KK) object over $K=\mathbb Q_p$ (and over
$\mathbb C_p$ for Berkovich statements) as a $K$-analytic manifold with a
nondegenerate symmetric metric $g$, a dilaton/radion $\sigma$, a KK gauge field
$A$, and total metric
$$
\hat g=g_{\mu\nu}(x)\,dx^\mu dx^\nu+\varepsilon e^{2\sigma(x)}
      (dy+A_\mu(x)\,dx^\mu)^2,\qquad \varepsilon\in K^\times ,
$$
solving the algebraic vacuum Einstein equations $\hat R_{AB}=0$ of the
Levi--Civita connection.  The main results are:

1. **Exact algebraic KK reduction over any field of characteristic $\ne2$**
   (Theorem 2.1, Theorem 2.2): determinant, inverse, and the scalar-curvature
   identity
   $$
   \hat R=R[g]-2\Box_g\sigma-2(\partial\sigma)_g^2
          -\frac{\varepsilon}{4}e^{2\sigma}F_{\mu\nu}F^{\mu\nu},
   \qquad F=dA.
   $$
   The identity is polynomial over $\mathbb Z[\varepsilon,\varepsilon^{-1}]$,
   hence valid over $\mathbb Q_p$ and over any non-archimedean analytic field.
2. **Sharp positivity obstruction** (Theorems 3.1, 3.2): $\mathbb Q_p$ is not
   formally real, and Meyer's local $u$-invariant is $u(\mathbb Q_p)=4$.
   Consequently every nondegenerate symmetric bilinear form on $\mathbb Q_p^D$
   with $D\ge5$ has a nonzero isotropic vector; in particular no 5-dimensional
   KK metric is positive definite/anisotropic.  The bound is sharp: explicit
   anisotropic 4-forms exist for every $p$.
3. **No canonical $\mathbb Q_p$-valued Einstein--Hilbert action**
   (Theorem 3.4): the would-be density $|\det G|_p^{1/2}$ is locally constant
   and takes values in $p^{\frac12\mathbb Z}$; on the odd-valuation locus it is
   not in $\mathbb Q_p$, and even where it is $\mathbb Q_p$-valued its
   variation is distributional and does not produce the Einstein equations.
   The field equations $\hat R_{AB}=0$ survive; a canonical action principle
   does not.
4. **Nontrivial p-adic analytic vacuum/KK solutions** (Theorems 4.1--4.3):
   an affine warped product, a polynomial Gibbons--Hawking/KK monopole with
   compact internal $\mathbb Z_p$ circle and nonzero gauge field, and a
   5-dimensional pp-wave.  All are exact polynomial/rational solutions over
   $\mathbb Q_p$; the Ricci-flatness checks are certified symbolically.
5. **p-adic PDE well-posedness** (Theorem 5.1, Proposition 5.2): the p-adic
   heat equation on the Tate algebra $\mathbb Q_p\langle x\rangle$ has a unique
   analytic solution precisely on the bounded p-adic time disc
   $|t|_p\le p^{1/(p-1)}$ (i.e. $|t|_p\le1$ for $p>2$, $|t|_2\le2$), and
   diverges for generic data beyond it; the p-adic wave equation is globally
   solved by d'Alembert's formula.
6. **Berkovich/tropical KK reduction** (Section 6): over $\mathbb C_p$, a
   nowhere-vanishing analytic function on the closed unit disc has constant
   absolute value (Shilov boundary = Gauss point); over $\mathbb Q_p$,
   Tate-algebra units have constant absolute value, but non-units such as
   $T^2-p$ do not, their variation being explained by non-rational
   $\mathbb C_p$ zeros and the Newton polygon.  On an annulus the Berkovich
   skeleton is a segment and the tropicalised KK mass
   $v(m_\xi^2)=\alpha\ell-2v(R(T))$ for $|\xi|_p=p^\ell$ is affine on it.  The scalar-curvature KK
   identity tropicalises to the cancellation principle "the minimum valuation
   is attained at least twice".

**Honest scope.**  This is a theory of algebraic field equations and
valuation/tropical geometry.  There is no p-adic positive-definite metric in
$D\ge5$, no canonical $\mathbb Q_p$-valued Einstein--Hilbert action, and no
unbounded p-adic heat-time evolution.  What survives is the algebraic KK
reduction, a rich space of explicit indefinite/isotropic p-adic solutions, and
a precise Berkovich/tropical structure.

---

## 1. The p-adic KK object: definitions and conventions

Let $K=\mathbb Q_p$ with the $p$-adic absolute value $|x|_p=p^{-v(x)}$ and
valuation $v=v_p:\mathbb Q_p^\times\to\mathbb Z$.  The field $\mathbb Q_p$ has
characteristic $0$, so $2$ is invertible; all algebraic formulas below make
sense over $K$.  A $K$-analytic manifold $M$ of dimension $d$ is a locally
ringed space locally isomorphic to open domains in $K^d$ with locally
convergent power-series transition maps.  On the compact closed unit disc
$\mathbb Z_p$ the global analytic functions form the Tate algebra
$$
\mathbb Q_p\langle T\rangle
 =\Bigl\{\sum_{m\ge0}a_mT^m:\ a_m\in\mathbb Q_p,\ |a_m|_p\to0\Bigr\}.
$$

**Definition 1.1 (p-adic KK datum).**  A p-adic KK datum is a tuple
$(M,g,\sigma,A,\varepsilon)$ where $M$ is a $d$-dimensional $K$-analytic
manifold, $g$ is a nondegenerate symmetric $K$-bilinear $(0,2)$-tensor field
on $M$, $\sigma\in\mathcal O(M)$ is a $K$-analytic function (dilaton/radion),
$A\in\Omega^1(M)$ is a $K$-analytic $1$-form (KK gauge potential), and
$\varepsilon\in K^\times$ is a sign/normalisation.  On a product chart
$M\times U_y$ with internal coordinate $y$ (for the compact p-adic circle we
take $U_y=\mathbb Z_p$) the total $(d+1)$-dimensional metric is
$$
\hat g_{\mu\nu}dx^\mu dx^\nu
 +\varepsilon e^{2\sigma}(dy+A_\mu dx^\mu)^2 .
\tag{1.1}
$$
The **p-adic KK vacuum equations** are $\hat R_{AB}=0$, where the
Levi--Civita connection, Riemann tensor, Ricci tensor and scalar curvature of
$\hat g$ are defined by the usual Koszul/metric formulas over $K$.

Because $\mathbb Q_p$ has no ordering, the words "positive definite",
"Riemannian signature" and "energy condition" have no direct p-adic meaning.
The algebraic shadow of positive definiteness is *anisotropy* of the
associated quadratic form; Section 3 shows that this already fails in $D\ge5$.

**Remark 1.2 (relation to the p-adic spectral circle, directions d1/d4/d5/d8).**
When the internal space is $\mathbb Z_p$ and the internal kinetic operator is
the Vladimirov fractional Laplacian $D^\alpha$ (Fourier multiplier
$|\xi|_p^\alpha$ on the dual $\mathbb Q_p/\mathbb Z_p$), the KK mass tower is
indexed by $\xi\in\mathbb Q_p/\mathbb Z_p$ with
$$
|\xi|_p=p^k\quad(k\ge1),\qquad
\#\{\xi:|\xi|_p=p^k\}=(p-1)p^{k-1},
$$
and masses $m_\xi^2=m_0^2+e^{-2\sigma}|\xi|_p^\alpha$.  The detailed heat-trace
and spectral-zeta analysis is the subject of the companion direction d1 and is
not repeated here.  Note that the intrinsic $\mathbb Q_p$-valued quantity is
the mass squared $m_\xi^2$; a square root $m_\xi\in\mathbb Q_p$ exists only
when $m_\xi^2$ is a square in $\mathbb Q_p$.  For $\alpha=2$ and $m_0=0$ one
has $m_\xi=e^{-\sigma}p^k\in\mathbb Q_p$ when $|\xi|_p=p^k$; for general
$\alpha$, or for nonzero $m_0^2$, the mass may lie only in a quadratic
extension of $\mathbb Q_p$.  This is another place where the archimedean
positive square root has no automatic p-adic counterpart.  In this report the
mass tower is used only for its **tropicalisation** on Berkovich skeleta
(Section 6): for a radius function $R(T)$ (so that the internal metric
component is $g_{yy}=R(T)^2$; locally $R=e^\sigma$) one has
$$
v(m_\xi^2)=\alpha\ell-2v(R(T))\quad\text{for }|\xi|_p=p^\ell\ (\ell\ge1),
\tag{1.2}
$$
which is affine in $v(T)$ on an annulus skeleton.

**Remark 1.3 (what a p-adic KK theory should be).**  The archimedean KK
construction has three logically separate layers: (i) the purely algebraic
reduction of the Einstein--Hilbert *equations* under a circle isometry;
(ii) positivity/Riemannian geometry and the action principle; (iii) analysis
(Fourier series, spectral zeta, heat trace, dynamics).  Over $\mathbb Q_p$
layer (i) survives verbatim (Theorem 2.2), layer (ii) is obstructed
(Section 3), and layer (iii) reorganises into $p$-adic Fourier analysis and
Berkovich/tropical geometry (Sections 5--6).

---

## 2. Algebraic KK reduction over any field of characteristic $\ne2$

### Theorem 2.1 (determinant and inverse of the KK metric)

Let $K$ be a field of characteristic $\ne2$, $d\ge1$, $g=(g_{\mu\nu})$ a
nondegenerate symmetric $d\times d$ matrix over $K$, $A=(A_\mu)\in K^d$,
$\sigma\in K$, and $\varepsilon\in K^\times$.  For the $(d+1)\times(d+1)$
matrix
$$
G=\begin{pmatrix}
g+\varepsilon e^{2\sigma}AA^T & \varepsilon e^{2\sigma}A\\
\varepsilon e^{2\sigma}A^T & \varepsilon e^{2\sigma}
\end{pmatrix}
\tag{2.1}
$$
one has
$$
\det G=\varepsilon e^{2\sigma}\det g,
\tag{2.2}
$$
and, writing $A^\mu=g^{\mu\nu}A_\nu$ and $A_\rho A^\rho=A_\rho g^{\rho\lambda}A_\lambda$,
$$
G^{-1}=
\begin{pmatrix}
g^{\mu\nu} & -A^\mu\\
-A^\nu & \varepsilon^{-1}e^{-2\sigma}+A_\rho A^\rho
\end{pmatrix}.
\tag{2.3}
$$

**Proof.**  In the coframe $dx^\mu$, $\theta=dy+A_\mu dx^\mu$ the metric is
block diagonal: $g_{\mu\nu}dx^\mu dx^\nu+\varepsilon e^{2\sigma}\theta^2$.
The change of coframe from $(dx^\mu,dy)$ to $(dx^\mu,\theta)$ is block
triangular with diagonal blocks $I_d$ and $1$, hence determinant $1$.  Thus
(2.2) follows.  For (2.3), multiply (2.1) by the right-hand side of (2.3) and
use $g^{-1}g=I_d$ and $A^Tg^{-1}A=A_\rho A^\rho$; a direct calculation gives
the identity matrix.  $\square$

*Certified check:* `kk_algebra_checks.py`, part A, verifies (2.2) and (2.3)
symbolically for a general $2\times2$ base metric.

### Theorem 2.2 (scalar-curvature KK identity over characteristic $0$)

Let $K$ be a field of characteristic $\ne2$ and let $(M,g,\sigma,A)$ be
$K$-analytic data on a $d$-dimensional $K$-analytic manifold.  For
$\hat g=g+\varepsilon e^{2\sigma}\theta^2$, $\theta=dy+A_\mu dx^\mu$, and
$F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu$, one has the exact identity
$$
\boxed{\;
\hat R=R[g]-2\Box_g\sigma-2(\partial\sigma)_g^2
        -\frac{\varepsilon}{4}e^{2\sigma}F_{\mu\nu}F^{\mu\nu},
\qquad
(\partial\sigma)_g^2=g^{\mu\nu}\partial_\mu\sigma\partial_\nu\sigma,\quad
\Box_g\sigma=g^{\mu\nu}\nabla_\mu\nabla_\nu\sigma .
\;}
\tag{2.4}
$$

**Proof (moving frames).**  Choose a local $g$-orthonormal coframe
$\theta^a$ ($a=1,\dots,d$), so $g=\eta_{ab}\theta^a\theta^b$ with
$\eta_{ab}$ constant nondegenerate symmetric.  Set
$\theta^{\hat y}=\sqrt{\varepsilon}\,e^\sigma\theta$ (over a quadratic
extension if $\varepsilon$ is not a square; the final identity is polynomial
in $\varepsilon$).  The Levi--Civita connection 1-forms of the total metric
are
$$
\omega^a{}_b=\omega^{(0)a}{}_b+P^a{}_b\theta^{\hat y},\qquad
\omega^a{}_{\hat y}=P^a{}_b\theta^b-\sigma^a\theta^{\hat y},\qquad
\omega^{\hat y}{}_a=-\omega^a{}_{\hat y},
\tag{2.5}
$$
where $\omega^{(0)a}{}_b$ is the base Levi--Civita connection,
$\sigma^a=\eta^{ab}\partial_b\sigma$, and
$$
P^a{}_b=-\frac12\sqrt{\varepsilon}\,e^\sigma F^a{}_b .
\tag{2.6}
$$
Indeed, using $d\theta^a=-\omega^{(0)a}{}_b\wedge\theta^b$ and
$$
d\theta^{\hat y}
 =\sigma_a\theta^a\wedge\theta^{\hat y}
  +\frac{\sqrt\varepsilon}{2}e^\sigma F_{ab}\theta^a\wedge\theta^b,
$$
the first Cartan structure equations $d\theta^A+\omega^A{}_B\wedge\theta^B=0$
are satisfied.  Substituting (2.5) into the second structure equations
$\Omega^A{}_B=d\omega^A{}_B+\omega^A{}_C\wedge\omega^C{}_B$ and contracting
$R=\eta^{BD}R^A{}_{BAD}$ (with the same sign convention as the base scalar
curvature) gives (2.4).  This is a finite algebraic contraction in the
structure coefficients; it is reproduced exactly for $d=2$ with completely
general $g_{\mu\nu}(x^0,x^1)$, $\sigma(x^0,x^1)$, $A_\mu(x^0,x^1)$ by
`kk_algebra_checks.py`, part B.  $\square$

**Corollary 2.3 (p-adic vacuum equations).**  Over $K=\mathbb Q_p$ the identity
(2.4) holds for $\mathbb Q_p$-analytic data.  In particular, a p-adic KK datum
solving $\hat R_{AB}=0$ automatically has
$$
R[g]-2\Box_g\sigma-2(\partial\sigma)_g^2
-\frac{\varepsilon}{4}e^{2\sigma}F^2=0
\tag{2.7}
$$
in $\mathbb Q_p$.  Unlike the archimedean case, (2.7) is not obtained as the
Euler--Lagrange equation of a canonical $\mathbb Q_p$-valued action
(Theorem 3.4); it is a field equation in its own right.

**Remark 2.4 (general fibre dimension).**  For an $n$-dimensional internal
flat torus the same moving-frame computation gives the general identity
$$
\hat R=R[g]-2n\Box_g\sigma-n(n+1)(\partial\sigma)_g^2
-\frac{\varepsilon}{4}e^{2\sigma}\bar\gamma_{ab}F^a_{\mu\nu}F^{b\mu\nu},
\tag{2.8}
$$
which is (2.4) at $n=1$; this matches the dossier identity in
`results/kk_paper.tex` (Section on KK reduction), and our proof above is the
$n=1$ case.

---

## 3. Positivity and action obstructions over $\mathbb Q_p$

### Theorem 3.1 ($\mathbb Q_p$ is not formally real)

For every prime $p$, $-1$ is a sum of squares in $\mathbb Q_p$.  Consequently
$\mathbb Q_p$ admits no ordering and no positive cone.

**Proof.**  For $p$ odd, the congruence $x^2+y^2\equiv-1\pmod p$ has
$p-\chi_p(-1)>0$ solutions modulo $p$ (a standard character sum), and any
solution has $(x,y)\not\equiv(0,0)\pmod p$, so at least one of $2x,2y$ is a
unit modulo $p$.  Hensel's lemma lifts it to $x,y\in\mathbb Z_p$ with
$x^2+y^2=-1$.  Thus $-1=x^2+y^2$ is a sum of two squares.  For $p=2$, the
number $-7\equiv1\pmod8$ is a square in $\mathbb Z_2^\times$; choose
$d\in\mathbb Z_2^\times$ with $d^2=-7$.  Then
$$
-1=\frac{4+1+1+1}{d^2}
   =\Bigl(\frac2d\Bigr)^2+3\Bigl(\frac1d\Bigr)^2
\tag{3.1}
$$
is a sum of four squares.  A field in which $-1$ is a sum of squares cannot be
formally real (Artin--Schreier), hence has no ordering.  $\square$

*Certified check:* `padic_checks.py`, part 1, lifts explicit solutions modulo
$p^{24}$ for $p=2,3,5,7$ and verifies the sums of squares.

### Theorem 3.2 (Meyer's theorem: $u(\mathbb Q_p)=4$)

Let $p$ be a prime.

(a) There exists an anisotropic 4-dimensional quadratic form over $\mathbb Q_p$.

(b) Every nondegenerate quadratic form over $\mathbb Q_p$ in $n\ge5$ variables
is isotropic; equivalently, the $u$-invariant of $\mathbb Q_p$ is $4$.

**Proof of (a).**  For $p$ odd, choose a nonsquare unit $u\in\mathbb Z_p^\times$
and consider
$$
q_4(x_1,x_2,x_3,x_4)=x_1^2-u x_2^2-p x_3^2+u p x_4^2.
\tag{3.2}
$$
If $u$ is a nonsquare modulo $p$, then for every $(x,y)\ne(0,0)$ in
$\mathbb Q_p^2$ the valuation $v_p(x^2-u y^2)$ is even: if
$v(x)\ne v(y)$ it equals $2\min(v(x),v(y))$; if $v(x)=v(y)=m$, then
$x=p^m x'$, $y=p^m y'$ with at least one of $x',y'$ a unit, and
$x'^2-u y'^2$ cannot be divisible by $p$ because that would make $u$ a square
modulo $p$.  Now write $q_4=A-pB$ with $A=x_1^2-u x_2^2$ and
$B=x_3^2-u x_4^2$.  If $q_4=0$ and $(x_1,x_2)\ne(0,0)$ or
$(x_3,x_4)\ne(0,0)$, then $A=pB$ forces
$v(A)=1+v(B)$, an even number equal to an odd number, a contradiction (with
the convention $v(0)=+\infty$).  Hence $A=B=0$, and then $x_i=0$ for all $i$.
For $p=2$, the sum of four squares
$q_4(x)=x_1^2+x_2^2+x_3^2+x_4^2$ is anisotropic: if it vanished at a nonzero
vector, scaling to a primitive vector in $\mathbb Z_2^4$ would give a solution
modulo $8$ with at least one odd coordinate, but the squares mod $8$ are
$0,1,4$, and a sum of four such squares is $0\pmod8$ only when all four
coordinates are even (checked exhaustively in `padic_checks.py`, part 2).

**Proof of (b) (sketch).**  This is Meyer's local $u$-invariant theorem; see
Serre, *Course in Arithmetic*, Ch. IV, or Lam, *Introduction to Quadratic
Forms over Fields*, Ch. VI.  A short reduction: diagonalise
$q=\langle a_1,\dots,a_n\rangle$ over $\mathbb Q_p$ with $n\ge5$, choose
rational $b_i\in\mathbb Q$ $p$-adically close to $a_i$ with signs chosen so
that $q'=\langle b_1,\dots,b_n\rangle$ is indefinite over $\mathbb R$.  By
Meyer's theorem over $\mathbb Q$ (every indefinite rational quadratic form in
at least $5$ variables is isotropic), $q'$ has a nonzero rational zero $v$;
since $q'$ is nondegenerate, $v$ is a nonsingular zero.  The $p$-adic
implicit-function theorem then gives a nonzero $\mathbb Q_p$-zero of $q$ near
$v$.  $\square$

*Certified check:* `padic_checks.py`, part 2, verifies the even-valuation
argument for $p=3,5,7$ and the mod-$8$ anisotropy of the four-square form.

**Corollary 3.3 (no positive-definite 5-dimensional p-adic KK metric).**
Every nondegenerate symmetric $\mathbb Q_p$-bilinear form on $\mathbb Q_p^D$
with $D\ge5$ has a nonzero isotropic vector.  In particular, for a
5-dimensional KK metric there is no p-adic analogue of positive
definiteness/anisotropy; the Riemannian signature condition has no
counterpart in $D\ge5$.  The bound is sharp: anisotropic forms exist in
dimension $4$ (Theorem 3.2(a)).

Concretely, the Euclidean 5-form $x_1^2+\cdots+x_5^2$ is isotropic over every
$\mathbb Q_p$: for $p$ odd, Theorem 3.1 gives $x^2+y^2+1^2=0$; for $p=2$,
(3.1) gives $(2/d)^2+(1/d)^2+(1/d)^2+(1/d)^2+1^2=0$.  Thus even the most
elementary "positive-definite" p-adic metric has a nonzero null vector.

### Theorem 3.4 (no canonical $\mathbb Q_p$-valued Einstein--Hilbert action)

Let $X$ be a $D$-dimensional $\mathbb Q_p$-analytic manifold and $G$ a
nondegenerate symmetric $\mathbb Q_p$-analytic metric on $X$.  Then:

(i) The scalar curvature $R_G$ is a $\mathbb Q_p$-valued analytic function on
$X$.

(ii) The $p$-adic absolute value $\det G$ is locally constant and takes values
in $p^{\mathbb Z}$; the would-be volume density
$|\det G(x)|_p^{1/2}=p^{-v(\det G(x))/2}$ takes values in
$p^{\frac12\mathbb Z}$.  On the clopen locus where $v(\det G)$ is odd, this
density lies in $\mathbb Q_p(\sqrt p)\setminus\mathbb Q_p$; there is no
canonical $\mathbb Q_p$-valued square root of $|\det G|_p$ there.  For example
$G=\operatorname{diag}(1,1,1,1,p)$ has $v(\det G)=1$ and volume factor
$p^{-1/2}\notin\mathbb Q_p$.

(iii) On the even-valuation locus, where
$|\det G|_p^{1/2}=p^{-v(\det G)/2}\in\mathbb Q_p$, the factor is locally
constant in $x$ and in the metric coefficients (because $v(\det G)$ is locally
constant); its first variation vanishes on residue classes.  Consequently the
Euler--Lagrange equations of the formal functional
$$
S_{\rm EH}^{\rm form}[G]=\int_X R_G\,|\det G|_p^{1/2}\,dx
\tag{3.3}
$$
are not the Einstein equations $R_{AB}=0$: the variation of the volume factor
is missing.  To obtain the Einstein equations from an action one needs an
analytic square root of $\det G$ (a quadratic/spin refinement), which is not
canonical and is sign-indefinite because $\mathbb Q_p$ has no ordering.

(iv) Independently, there is no field embedding $\mathbb Q_p\hookrightarrow
\mathbb R$ (in contrast to $\mathbb Q\subset\mathbb R$).  Thus a real-valued
integral of the $\mathbb Q_p$-valued scalar curvature $R_G$ is not defined
without first replacing $R_G$ by a non-algebraic real-valued proxy such as
$|R_G|_p$; such a proxy is not $\mathbb Q_p$-analytic and its variation does
not reproduce the Einstein equations either.

**Conclusion.**  The p-adic KK theory has well-defined field equations
$\hat R_{AB}=0$ (and the reduced scalar identity (2.4)), but no canonical
$\mathbb Q_p$-valued Einstein--Hilbert action principle with the correct metric
variation.  This is a sharp structural difference from the archimedean theory,
where $\sqrt{|\det G|}$ is the smooth positive volume density and its
variation produces the Einstein tensor.

**Proposition 3.6 (no diffeomorphism-invariant $\mathbb Q_p$-valued
top-form integral).**  For $D\ge1$ there is no nonzero $\mathbb Q_p$-linear
functional $I$ on the space of compactly supported locally analytic
top-degree forms on $\mathbb Q_p^D$ that is invariant under all
$\mathbb Q_p$-analytic diffeomorphisms of $\mathbb Q_p^D$.

**Proof.**  Invariance under all translations and dilations would in
particular hold for $x\mapsto x+b$ and $x\mapsto a x$ ($a\in\mathbb Q_p^\times$).
Restricted to compactly supported locally constant functions, a
translation-invariant $\mathbb Q_p$-linear functional is a scalar multiple of
the $\mathbb Q_p$-valued Haar distribution $\mu$ (unique up to scalar).  Under
the dilation $x\mapsto a x$, this distribution transforms by
$$
\mu(f(a\,\cdot))=|a|_p^{-D}\,\mu(f)=p^{D v_p(a)}\,\mu(f),
\tag{3.4}
$$
while the top-form pullback contributes $a^D$; invariance would require
$a^D|a|_p^{-D}=(a/|a|_p)^D=1$ for all $a\in\mathbb Q_p^\times$.
Choosing $a=p$ gives $(p/|p|_p)^D=p^{2D}\ne1$ in $\mathbb Q_p$, forcing
$I=0$.  $\square$

This is the algebraic core of the action obstruction: a $\mathbb Q_p$-valued
top form transforms by the field Jacobian $\det J$ (a rational function of
$J$), whereas the measure-theoretic volume factor is $|\det J|_p$, which is
locally constant and not a $\mathbb Q_p$-analytic function of $J$; the
$\mathbb Q_p$-valued Haar distribution transforms by $|a|_p^{-D}\in\mathbb Q_p$
under dilations, not by $a^D$.  Thus the archimedean identity
$|\det J|\,|\det J|^{-1}=1$ has no single $\mathbb Q_p$-analytic analogue
that is invariant under all analytic coordinate changes.

**Remark 3.7 (what does survive of the action).**  One can integrate the
scalar identity (2.4) against the $\mathbb Q_p$-valued Haar distribution on
$\mathbb Z_p$ (for continuous compactly supported integrands, the Riemann sums
converge in $\mathbb Q_p$), obtaining a $\mathbb Q_p$-valued "average scalar
curvature" identity.  It is not the Einstein--Hilbert action because the
metric volume factor is absent; it is a useful bookkeeping identity but not a
variational principle.

---

## 4. Nontrivial p-adic analytic vacuum/KK solutions

The positivity obstruction does not forbid nontrivial solutions: the field
equations $\hat R_{AB}=0$ are indefinite/isotropic and have many polynomial or
rational solutions.  We give three explicit families; all are certified by
exact symbolic computation in `kk_algebra_checks.py`.

### Theorem 4.1 (affine warped product)

Let $d\ge1$, let $\eta_{\mu\nu}$ be a constant nondegenerate symmetric
$d\times d$ matrix over $\mathbb Q_p$, and let
$$
f(x)=1+p x_1\qquad(x=(x_1,\dots,x_d)\in\mathbb Z_p^d).
$$
On $\mathbb Z_p^d\times\mathbb Z_p$ define
$$
\hat g=\eta_{\mu\nu}dx^\mu dx^\nu+f(x)^2\,dy^2 .
\tag{4.1}
$$
Then $\hat g$ is a $\mathbb Q_p$-analytic Ricci-flat metric: $\hat R_{AB}=0$.
Equivalently, it is a p-adic KK vacuum solution with $A=0$,
$\sigma=\log f$ (convergent on $1+p\mathbb Z_p$), compact internal circle
$y\in\mathbb Z_p$, and nonconstant radion.  Moreover $f$ is a unit in
$\mathbb Q_p\langle x_1,\dots,x_d\rangle$ and $|f(x)|_p=1$ for all
$x\in\mathbb Z_p^d$, so the p-adic radius $R=1/|f|_p=1$ is constant even
though $f$ is nonconstant.

**Proof.**  For a warped product
$\hat g=g+f^2dy^2$ with one-dimensional fibre, the Ricci components are
$$
\hat R_{\mu\nu}=R_{\mu\nu}(g)-f^{-1}\nabla_\mu\nabla_\nu f,\qquad
\hat R_{yy}=-f\,\Delta_g f,\qquad
\hat R_{\mu y}=0 .
\tag{4.2}
$$
Here $g=\eta$ is flat and $f=1+p x_1$ is affine, so
$\nabla_\mu\nabla_\nu f=0$ and $\Delta_\eta f=0$; hence all components
vanish.  Since $|p x_1|_p\le p^{-1}<1$, $f\in1+p\mathbb Z_p\subset
\mathbb Z_p^\times$.  $\square$

*Check:* `kk_algebra_checks.py`, part C1, verifies all 15 Ricci components
vanish for $d=4$.

### Theorem 4.2 (polynomial Gibbons--Hawking/KK monopole)

On $U=\{x,y,z\in p\mathbb Z_p\}\times\mathbb Z_p$ (coordinates $x,y,z,\psi$)
put
$$
H=1+x^2-y^2,\qquad A=2xy\,dz,
\tag{4.3}
$$
and define
$$
h=H^{-1}(d\psi+A)^2+H(dx^2+dy^2+dz^2),\qquad
\hat g=-dt^2+h .
\tag{4.4}
$$
Then $H\in1+p^2\mathbb Z_p$ is a unit on $U$, $h$ is a $\mathbb Q_p$-analytic
hyperkähler (hence Ricci-flat) metric on $U$, and $\hat g$ is a
5-dimensional p-adic KK vacuum solution with compact internal $\psi$-circle
and nonzero KK gauge field $A$.

**Proof.**  We have
$\Delta_{\mathbb R^3}H=\partial_x^2H+\partial_y^2H+\partial_z^2H=2-2=0$
and, with orientation $dx\wedge dy\wedge dz$,
$$
dA=2y\,dx\wedge dz+2x\,dy\wedge dz
   =2x\,dy\wedge dz-2y\,dz\wedge dx
   =*dH .
\tag{4.5}
$$
By the Gibbons--Hawking construction, a metric
$H^{-1}(d\psi+A)^2+H\delta_{ij}dx^idx^j$ with $H$ harmonic and
$dA=*dH$ is hyperkähler (its curvature is self-dual), hence Ricci-flat; this
is a purely algebraic identity over any field of characteristic $\ne2$
(Gibbons--Hawking 1978).  For the explicit polynomial (4.3), direct symbolic
computation verifies all Ricci components vanish
(`kk_algebra_checks.py`, part C2).  Since $|x|_p,|y|_p,|z|_p\le p^{-1}$,
$|x^2-y^2|_p\le p^{-2}<1$, so $H\in1+p^2\mathbb Z_p$ is a unit and
$\sigma=-\frac12\log H$ is analytic.  $\square$

*Interpretation.*  This is a local p-adic KK monopole: the internal direction
$\psi$ is compact ($\mathbb Z_p$), the base is the p-adic polydisc in
$(t,x,y,z)$, and the KK gauge field $A=2xy\,dz$ is nonzero.  It is an
explicit counterexample to any claim that p-adic vacuum KK equations have only
trivial solutions.  It is necessarily isotropic (Corollary 3.3).

### Theorem 4.3 (five-dimensional p-adic pp-wave)

On $\mathbb Q_p^5$ with coordinates $(u,v,x,y,z)$ let
$$
\hat g=2\,du\,dv+H(u,x,y,z)\,du^2+dx^2+dy^2+dz^2,\qquad
H=u(x^2-y^2).
\tag{4.6}
$$
Then $\hat g$ is a polynomial Ricci-flat metric over $\mathbb Q_p$ (for every
$p$), hence a p-adic vacuum solution.

**Proof.**  For a pp-wave metric
$2du\,dv+H\,du^2+\sum_{i=1}^3dx_i^2$, the only nonvanishing Ricci component
is $R_{uu}=-\frac12\Delta_{\mathbb R^3}H$ (up to the overall sign convention),
and all other components vanish.  Here
$\Delta_{\mathbb R^3}u(x^2-y^2)=2u-2u=0$; direct symbolic computation
confirms all 15 Ricci components vanish (`kk_algebra_checks.py`, part C3).
$\square$

---

## 5. p-adic PDE well-posedness: bounded p-adic time

The KK reduction produces mode equations on the external spacetime.  Over
$\mathbb Q_p$ their well-posedness is qualitatively different from the
archimedean case.

### Theorem 5.1 (p-adic heat equation on the Tate algebra)

Let $u_0\in\mathbb Q_p\langle x\rangle$, and consider the Cauchy problem
$$
\partial_t u=\partial_x^2u,\qquad u(0,x)=u_0(x).
\tag{5.1}
$$
Its unique formal analytic solution is
$$
u(t,x)=\sum_{n\ge0}\frac{t^n}{n!}\,\partial_x^{2n}u_0(x).
\tag{5.2}
$$
(a) The series (5.2) converges uniformly on
$\{(t,x): |t|_p\le p^{1/(p-1)},\ |x|_p\le1\}$ and defines the unique
$\mathbb Q_p$-analytic solution there.  Since $|t|_p\in\{0\}\cup p^{\mathbb Z}$,
the convergence domain is $|t|_p\le1$ for $p>2$ and $|t|_2\le2$ for $p=2$.

(b) For $|t|_p>p^{1/(p-1)}$ (i.e. $|t|_p\ge p$ for $p>2$, and $|t|_2\ge4$
for $p=2$), the series diverges for generic $u_0\in\mathbb Q_p\langle x\rangle$
(for example for a slow-decay series
$u_0(x)=\sum_{m\ge0}p^{\max(0,\lfloor\log_p\log_p(m+2)\rfloor)}x^m$).  For
polynomial $u_0$ it terminates and gives a polynomial solution for all $t$.

**Proof.**  Write $u_0(x)=\sum_{m\ge0}a_mx^m$.  Differentiating termwise,
$$
\partial_x^{2n}u_0(x)
 =\sum_{m\ge2n}a_m\frac{m!}{(m-2n)!}x^{m-2n}
 =\sum_{m\ge2n}a_m\binom{m}{2n}(2n)!\,x^{m-2n},
$$
so the Gauss norm satisfies
$$
\|\partial_x^{2n}u_0\|_G\le |(2n)!|_p\,\|u_0\|_G .
\tag{5.3}
$$
Hence the $n$-th term of (5.2) has Gauss norm at most
$$
|t|_p^n\,|1/n!|_p\,|(2n)!|_p\,\|u_0\|_G
 =p^{-a n+v_p(n!)-v_p((2n)!)}\|u_0\|_G,
\qquad |t|_p=p^{-a},\ a=v_p(t)\in\mathbb Z .
\tag{5.4}
$$
By Legendre's formula $v_p(n!)=(n-s_p(n))/(p-1)$ (where $s_p(n)$ is the sum of
base-$p$ digits),
$$
E(n,a):=-a n+v_p(n!)-v_p((2n)!)
 =-n\Bigl(a+\frac1{p-1}\Bigr)
   +\frac{s_p(2n)-s_p(n)}{p-1}.
\tag{5.5}
$$
Since $s_p(2n)-s_p(n)=O(\log n)$, $E(n,a)\to-\infty$ precisely when
$a>-1/(p-1)$ (away from the exceptional boundary discussed below).  The
allowed integer valuations are $a\ge0$ for $p>2$, and $a\ge-1$ for $p=2$;
at the exceptional boundary $a=-1$ for $p=2$ one has $E(n,-1)=0$ exactly,
but the extra factor $\sup_{m\ge2n}|a_m|_p\to0$ still gives convergence for
every $u_0$ in the Tate algebra.  Thus the convergence domain is exactly
$|t|_p\le p^{1/(p-1)}$ as stated.  Uniqueness follows because any analytic
solution has Taylor coefficients $b_n=\partial_x^{2n}u_0/n!$ determined by
(5.1).  For the divergence statement, if $|t|_p>p^{1/(p-1)}$ then for the
slow-decay $u_0$ above, $v_p(a_{2n})=f(2n)=O(\log\log n)$, while
$-E(n,a)$ grows linearly with positive sign; the constant coefficient of the
$n$-th term has valuation $-E(n,a)+f(2n)\to-\infty$, so the terms are
unbounded and the series diverges.  $\square$

*Certified check:* `padic_checks.py`, part 3, tabulates
$E(n,a)$ for $p=2,3,5$ and $a=-2,-1,0,1$, and part 3b exhibits the unbounded
constant-coefficient valuations for the slow-decay divergence example.

**Contrast with the archimedean heat equation.**  Over $\mathbb R$ the heat
equation is well posed for all $t>0$; over $\mathbb Q_p$ the p-adic heat
semigroup (5.2) exists only on a bounded p-adic time disc
$|t|_p\le p^{1/(p-1)}$.  There is no global p-adic time evolution on
$\mathbb Q_p$ for generic analytic data.

### Proposition 5.2 (p-adic wave equation)

For $p$ any prime (including $p=2$, since $1/2\in\mathbb Q_2$) and $f$
analytic on a domain containing $x\pm t$, the function
$$
u(t,x)=\frac12\bigl(f(x+t)+f(x-t)\bigr)
\tag{5.6}
$$
solves $u_{tt}=u_{xx}$ with $u(0,x)=f(x)$, $u_t(0,x)=0$, for all $t$ in the
domain of analyticity.  Thus the p-adic wave equation is globally well posed
even though the p-adic heat equation is restricted to a bounded time disc.

---

## 6. Berkovich and tropical KK reduction

### 6.1 The closed disc over $\mathbb C_p$: Shilov boundary and rigidity

Let $K=\mathbb C_p$ (completed algebraic closure of $\mathbb Q_p$) and let
$E(0,1)=\{z:|z|\le1\}$ be the Berkovich closed unit disc in
$(\mathbb A^1_K)^{\rm an}$.  Its Shilov boundary is the single Gauss point
$\zeta_{0,1}$.  For $f=\sum_{n\ge0}a_nT^n\in K\langle T\rangle$ the Gauss
norm is $\|f\|_G=\max_n|a_n|$ and
$$
\sup_{z\in E(0,1)}|f(z)|=|f(\zeta_{0,1})|=\|f\|_G
\tag{6.1}
$$
(the non-archimedean maximum modulus principle).

**Theorem 6.1 (nowhere-vanishing functions on the closed $\mathbb C_p$-disc).**
If $f\in\mathbb C_p\langle T\rangle$ has no zero in $E(0,1)$, then $|f|$ is
constant on $E(0,1)$ (equal to $\|f\|_G$).

**Proof.**  Over the algebraically closed complete field $\mathbb C_p$, the
Tate algebra $\mathbb C_p\langle T\rangle$ is a PID whose maximal ideal space
is $E(0,1)$; hence a nowhere-vanishing $f\in\mathbb C_p\langle T\rangle$ is a
unit and $1/f$ is analytic on $E(0,1)$.  Applying (6.1) to $f$ and to $1/f$
gives, for every $z\in E(0,1)$,
$|f(z)|\le|f(\zeta_{0,1})|$ and $|1/f(z)|\le|1/f(\zeta_{0,1})|$; combining
them yields $|f(z)|=|f(\zeta_{0,1})|$.  $\square$

### 6.2 Over $\mathbb Q_p$: Tate units and hidden $\mathbb C_p$ zeros

Over $\mathbb Q_p$ the statement is more subtle because a function may have no
$\mathbb Q_p$-zero while having a zero in $E(0,1)$ over $\mathbb C_p$.

**Proposition 6.2 (Tate-unit rigidity over $\mathbb Q_p$).**
If $f\in\mathbb Q_p\langle T\rangle^\times$ is a unit of the Tate algebra
(equivalently $f$ and $1/f$ are global analytic functions on $\mathbb Z_p$),
then $|f(x)|_p$ is constant on $\mathbb Z_p$, equal to the Gauss norm
$\|f\|_G$.

**Proof.**  The Gauss norm on the Tate algebra is multiplicative (Gauss
lemma).  If $fg=1$ with $f,g\in\mathbb Q_p\langle T\rangle$, then
$\|f\|_G\|g\|_G=\|fg\|_G=1$.  For $x\in\mathbb Z_p$ we have
$|f(x)|_p\le\|f\|_G$ and $|g(x)|_p\le\|g\|_G$, while
$1=|f(x)g(x)|_p\le\|f\|_G\|g\|_G=1$.  Equalities hold throughout, so
$|f(x)|_p=\|f\|_G$.  $\square$

**Counterexample 6.3 (nonvanishing on $\mathbb Z_p$ does not imply constant
absolute value).**  For every prime $p$, let
$$
f(T)=T^2-p\in\mathbb Q_p\langle T\rangle .
\tag{6.2}
$$
Because $v_p(y^2)$ is even for $y\ne0$ while $v_p(p)=1$, the equation
$T^2=p$ has no solution in $\mathbb Q_p$; hence $f$ has no zero on
$\mathbb Z_p$.  But
$$
|f(0)|_p=p^{-1},\qquad |f(1)|_p=|1-p|_p=1 .
\tag{6.3}
$$
The zeros of $f$ are $\pm\sqrt p\in\mathbb C_p$ with
$v_p(\sqrt p)=\frac12>0$; they are non-rational Berkovich points inside the
closed unit disc.  The Newton polygon of $f$ has vertices $(0,1)$ and $(2,0)$
and slope $-\frac12$, giving exactly the valuation $\frac12$ of the roots.
Thus the variation of $|f|$ over $\mathbb Z_p$ is fully explained by the
tropicalisation of the divisor of $f$ on the Berkovich disc.

*Certified check:* `padic_checks.py`, part 4, verifies the Newton polygon and
the values (6.3), and part 6 checks the unit example $1+px$.

### 6.3 Annulus skeleton, tropical radius and tropical KK mass tower

Let $0<r<1$ and let $A(r,1)=\{T\in(\mathbb A^1_{\mathbb C_p})^{\rm an}:
r<|T|<1\}$ be the Berkovich annulus.  Its minimal skeleton is the segment
$[0,v(r)]$ in the valuation coordinate $s=v(T)$ (equivalently
$[0,-\log_p r]$ in the log-modulus coordinate).

**Proposition 6.4 (tropical KK radius and mass tower).**  On $A(r,1)$:

(a) For $R(T)=T^m$ (times a unit), the tropicalised radius
$v(R(T))=m\,v(T)$ is a nonconstant affine function on the skeleton; the
internal metric component is $g_{yy}=R(T)^2$.

(b) For a character $\xi\in\mathbb Q_p/\mathbb Z_p$ with
$|\xi|_p=p^\ell$ ($\ell\ge1$) and mass squared
$m_\xi^2=e^{-2\sigma}|\xi|_p^\alpha$, the valuation
$$
v(m_\xi^2)=\alpha\ell-2m\,v(T)
\tag{6.4}
$$
is affine on the skeleton; the tropical mass-squared tower is a
one-parameter family of affine functions of the skeleton coordinate.  When a
square root exists in $\mathbb Q_p$, the mass itself has valuation
$v(m_\xi)=\frac{\alpha}{2}\ell-m\,v(T)$; for $\alpha=2$ this is
$\ell-m\,v(T)$ and $v(m_\xi^2)=2\ell-2m\,v(T)$.

(c) On the compact closed disc $E(0,1)$ there is no such continuous variation
for a Tate unit: by Proposition 6.2 (over $\mathbb Q_p$) or Theorem 6.1
(over $\mathbb C_p$), $|R(T)|_p$ is constant.  A nonconstant p-adic radius on
the compact disc requires either a non-unit warp factor with hidden
$\mathbb C_p$ zeros (Counterexample 6.3) or a noncompact annulus.

**Proof.**  Assertion (a) is immediate from $v(ab)=v(a)+v(b)$ and
$v(T)=s$; (b) follows from (1.2); (c) is Proposition 6.2/Theorem 6.1.  $\square$

### 6.4 Tropicalisation of the scalar-curvature identity

**Proposition 6.5 (valuation cancellation).**  Let $f_1,\dots,f_N$ be
analytic functions on a Berkovich domain and suppose
$\sum_{i=1}^N f_i=0$ identically.  Then at every point where the minimum of
$v(f_i)$ is finite, it is attained at least twice.

**Proof.**  If a unique $f_{i_0}$ had strictly minimal valuation, then the
ultrametric inequality would give
$v(\sum f_i)=v(f_{i_0})<\infty$, contradicting $\sum f_i=0$.  $\square$

Applying this to the scalar-curvature identity (2.4) evaluated in a local
frame, a p-adic KK solution $\hat R=0$ satisfies the tropical necessary
condition
$$
\min\bigl\{v(R[g]),\ v(\Box_g\sigma),\ 2v(\partial\sigma),\
2v(\sigma?)+\dots\bigr\}
\quad\text{is attained at least twice,}
\tag{6.5}
$$
where the last term is $v(e^{2\sigma}F_{\mu\nu}F^{\mu\nu})$ (note that for
$\sigma$ in the convergence domain of the $p$-adic exponential,
$v(e^{2\sigma})=0$).  This is the tropical shadow of the KK reduction: the
archimedean sum identity becomes a min-plus balance condition on the
Berkovich skeleton.

---

## 7. Comparison: archimedean circle vs p-adic circle

| Archimedean property | $S^1(L)$ over $\mathbb R$ | p-adic KK over $\mathbb Q_p$ |
|---|---|---|
| Algebraic KK scalar identity | yes | yes, over any char $0$ (Theorem 2.2) |
| Positive-definite / anisotropic metric in $D\ge5$ | yes (Riemannian) | **no**: $u(\mathbb Q_p)=4$ (Theorem 3.2) |
| Continuous radius $L\in\mathbb R_{>0}$ | yes | **no** for compact disc/Tate units; discrete valuations $p^{\mathbb Z}$; continuous tropical radius only on annulus skeleton (Prop. 6.4) |
| Canonical Einstein--Hilbert action | yes, real-valued | **no** canonical $\mathbb Q_p$-valued action (Theorem 3.4) |
| Nontrivial vacuum/KK solutions | yes | **yes**: (4.1), (4.4), (4.6) |
| Global time evolution | heat/wave well posed for $t>0$ | wave global; heat only on bounded p-adic time disc $|t|_p\le p^{1/(p-1)}$ (Theorem 5.1) |
| Spectral zeta/heat trace | $\zeta(2s)$ structure | p-adic Fourier/Vladimirov structure (directions d1/d4/d5/d8) |
| Berkovich/tropical skeleton | archimedean interval $[0,L]$ | closed disc: Shilov point; annulus: segment |

---

## 8. Proved / computed / standard / open ledger

**Proved in this report [D].**
- Theorem 2.1: determinant and inverse of the KK metric over any char $\ne2$.
- Theorem 2.2: scalar-curvature KK identity over any char $0$ (moving-frame proof).
- Theorem 3.1: $\mathbb Q_p$ is not formally real; explicit sums of squares.
- Theorem 3.2: $u(\mathbb Q_p)=4$, with explicit anisotropic 4-forms and a reduction of the upper bound to Meyer's theorem over $\mathbb Q$.
- Corollary 3.3: no positive-definite/anisotropic 5-dimensional p-adic KK metric; explicit isotropic Euclidean 5-form.
- Theorem 3.4 and Proposition 3.6: no canonical $\mathbb Q_p$-valued Einstein--Hilbert action; square-root/absolute-value, variation, and diffeomorphism-invariance obstructions.
- Theorems 4.1, 4.2, 4.3: explicit p-adic analytic Ricci-flat warped product, polynomial Gibbons--Hawking/KK monopole, and pp-wave.
- Theorem 5.1: convergence domain of the p-adic heat series on the Tate algebra; Proposition 5.2: global p-adic d'Alembert solution.
- Theorem 6.1, Propositions 6.2, 6.4, 6.5 and Counterexample 6.3: Berkovich maximum modulus/rigidity, Tate-unit rigidity, hidden $\mathbb C_p$ zeros, tropical radius/mass, valuation cancellation.

**Certified exact computations [C].**
- `kk_algebra_checks.py` / `.txt`: symbolic verification of determinant/inverse, the $d=2$ general scalar-curvature identity, the warped product (4.1), the Gibbons--Hawking metric (4.4) with $dA=*dH$ and $\Delta H=0$, and the pp-wave (4.6).
- `padic_checks.py` / `.txt`: exact p-adic lifts mod $p^{24}$ for sums of squares equal to $-1$; anisotropy checks for 4-forms; p-adic heat-equation valuation table; Newton polygon of $T^2-p$; unit checks for $H=1+x^2-y^2$ and $1+px$.

**Standard results cited [L].**
- Meyer's theorem / local $u$-invariant $u(\mathbb Q_p)=4$ (Serre, *Course in Arithmetic*; Lam, *Introduction to Quadratic Forms over Fields*).
- Meyer's theorem over $\mathbb Q$ (indefinite rational quadratic forms in $\ge5$ variables are isotropic).
- Gibbons--Hawking hyperkähler construction ($H$ harmonic, $dA=*dH$).
- Berkovich maximum modulus principle / Shilov boundary of the closed disc; multiplicativity of the Gauss norm on the Tate algebra.
- Legendre's formula for $v_p(n!)$.

**Open / not proved here [O].**
- Global p-adic topology, periods/chages and global completeness of the p-adic KK monopole (4.4); our solution is local on a polydisc.
- Nonlinear well-posedness/classification of the full p-adic Einstein equations $\hat R_{AB}=0$; only explicit solutions and scalar PDE facts are proved.
- A p-adic notion of signature, curvature positivity/boundedness, or energy conditions (obstructed by non-orderability; no satisfactory substitute yet).
- Canonical renormalised action or finite part of the p-adic Einstein--Hilbert functional (if one exists).
- Relation of these p-adic KK metrics to p-adic strings, Bruhat--Tits trees, and the p-adic prime tower (other directions).
- Quantisation/spectral zeta on curved p-adic KK backgrounds (the flat/compact spectral theory is direction d1; curved analogues are open).

---

## 9. Files and reproducibility

All paths are relative to `.ultramath/smxvenfuf/m7/`:

- `report.md` — this report.
- `kk_algebra_checks.py` — exact symbolic checks; run `python3 kk_algebra_checks.py`.
- `kk_algebra_checks.txt` — saved output of the above.
- `padic_checks.py` — exact p-adic checks; run `python3 padic_checks.py`.
- `padic_checks.txt` — saved output of the above.
- `certified_outputs.txt` — combined saved outputs of the two scripts.

The scripts use only Python 3 and `sympy`; no floating-point approximations are
used for the certified checks (the symbolic computations are exact over
$\mathbb Q$, and the $p$-adic computations are exact modular integer
arithmetic).

---

## Appendix A. Connection forms for the moving-frame proof

For $\theta^{\hat y}=\sqrt\varepsilon e^\sigma(dy+A_\mu dx^\mu)$ and a
$g$-orthonormal coframe $\theta^a$, the Levi--Civita connection 1-forms used in
Theorem 2.2 are
$$
\begin{aligned}
\omega^a{}_b&=\omega^{(0)a}{}_b-\frac12\sqrt\varepsilon e^\sigma
              F^a{}_b\,\theta^{\hat y},\\
\omega^a{}_{\hat y}&=-\frac12\sqrt\varepsilon e^\sigma
              F^a{}_b\,\theta^b-\sigma^a\theta^{\hat y},\\
\omega^{\hat y}{}_a&=-\omega^a{}_{\hat y},
\qquad \omega^{\hat y}{}_{\hat y}=0,
\end{aligned}
\tag{A.1}
$$
with $F^a{}_b=\eta^{ac}F_{cb}$ and $\sigma^a=\eta^{ab}\partial_b\sigma$.
They satisfy $d\theta^A+\omega^A{}_B\wedge\theta^B=0$; substituting into
$\Omega^A{}_B=d\omega^A{}_B+\omega^A{}_C\wedge\omega^C{}_B$ and contracting
the curvature 2-forms gives (2.4).  The script `kk_algebra_checks.py` verifies
the resulting scalar identity in $d=2$ for completely general
$g_{\mu\nu}(x^0,x^1)$, $\sigma(x^0,x^1)$, $A_\mu(x^0,x^1)$.

## Appendix B. Sign conventions and field conventions

We use the Riemann convention in which the scalar curvature of a warped
product $g+f^2dy^2$ is $R[g]-2f^{-1}\Box_g f$; the symbolic script uses the
same convention (it computes the Ricci tensor from the Christoffel symbols by
$R_{ab}=\partial_c\Gamma^c_{ab}-\partial_b\Gamma^c_{ac}
+\Gamma^c_{cd}\Gamma^d_{ab}-\Gamma^c_{bd}\Gamma^d_{ac}$ and contracts with
$G^{-1}$).  All identities are polynomial in $\varepsilon$ and rational in
the metric and its derivatives, so they hold over every field of
characteristic $0$, in particular over $\mathbb Q_p$ and $\mathbb C_p$.

## References (standard background)

- V. G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, AMS, 1990.
- J.-P. Serre, *A Course in Arithmetic*, Springer, 1973 (quadratic forms over $\mathbb Q_p$).
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, AMS, 2005.
- A. N. Kochubei, *Pseudo-Differential Equations and Stochastics over Non-Archimedean Fields*, Dekker, 2001.
- G. W. Gibbons and S. W. Hawking, "Classification of gravitational instanton symmetries", Comm. Math. Phys. **66** (1979) 291--310 (Gibbons--Hawking construction).
- Dossier files: `results/kk_paper.tex` (KK reduction identities), `results/padic_prime_zeta_note.md`, `results/kk_findings/primetower_deep_dive/report.md`.
