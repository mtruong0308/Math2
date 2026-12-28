# The order barrier for the Caputo Jacobi equation above $\alpha=2$: extra-data nonuniqueness, arbitrary conjugate points, and the three-mode Mittag–Leffler solution space

**Member:** `m3` (swarm `smy55p1ko`)  
**Direction:** `d9` (P3, Part II variable-curvature fractional Jacobi)  
**Status:** complete, self-contained theorem with deterministic verification in `verify.py` (saved output in `verify_output.txt`). No literature-priority claim is made.

---

## 0. Scope and relation to the archived open point

Part II of the archived findings volume (`smy3iinmw/m2`; `results/fractional_general_relativity_findings.tex`, Part II) studied the proper-time Caputo deformation of the Jacobi (geodesic-deviation) equation
\[
 {}^C D_{0+}^{\alpha,\nabla}\xi+\ell^{\,2-\alpha}\mathcal K\xi=0,
 \qquad [\ell]=L,
\tag{0.1}
\]
where $\mathcal K$ is the tidal endomorphism along a timelike geodesic. In constant curvature it reduced (0.1) to the scalar equation
\[
 {}^C D_{0+}^{\alpha}Y(x)+qY(x)=0,
\tag{0.2}
\]
and Proposition 2.1 gave the two-mode Mittag–Leffler solution
$Y=A\,E_{\alpha,1}(-qx^\alpha)+B\,x\,E_{\alpha,2}(-qx^\alpha)$
only for $1<\alpha\le 2$. Its Open point 5 reads:

> **Higher-order fractional orders.** Orders $\alpha>2$ introduce extra initial data and possible Ostrogradsky/nonlocal instabilities; they are not classified here.

The accepted follow-up report `smy54b9w9/m4` settled the rotation/shear threshold in the *Raychaudhuri* equation for constant scalar coefficients; it did not treat the Jacobi equation or orders $\alpha>2$. The present report settles the narrow order question left open above:

1. **Volterra well-posedness with the full jet.** For $2<\alpha<3$, the matrix Caputo Jacobi equation with an arbitrary $C^1$ time-dependent tidal matrix is equivalent to a weakly singular Volterra integral equation; prescribing $(Y(0),Y'(0),Y''(0))$ gives a unique solution, continuous (in fact analytic) in the data (Theorem 2.1). The solution space is $3d$-dimensional for a $d$-component Jacobi field.
2. **The physical pair $(Y(0),Y'(0))$ does not determine the solution.** The evaluation map from the solution space to the physical initial pair has a $d$-dimensional kernel. For every real $\alpha>2$, even in *zero tidal curvature*, one can choose two solutions with the same physical data $(0,e_1)$ whose first positive zeros are arbitrarily different: one has no positive zero, the other has its first positive zero at any prescribed $T>0$ (Theorem 3.1). The obstruction threshold is sharp: it disappears for $0<\alpha\le2$ (Theorem 3.2).
3. **Exact constant-curvature basis for $2<\alpha<3$.** The archived two-mode formula is replaced by the exact three-mode basis
   \[
   \Phi_1(x)=E_{\alpha,1}(-qx^\alpha),\quad
   \Phi_2(x)=xE_{\alpha,2}(-qx^\alpha),\quad
   \Phi_3(x)=x^2E_{\alpha,3}(-qx^\alpha),
   \tag{0.3}
   \]
   with initial jets $\Phi_k^{(r)}(0)=\delta_{r,k-1}$ for $r=0,1,2$ (Theorem 4.1). Thus the third jet is a genuine free parameter; even for nonzero constant curvature the two solutions $\Phi_2$ and $\Phi_2+C\Phi_3$ share the same physical pair $(0,1)$ and differ for every $C\ne0$.

This is a controlled statement about the Caputo Jacobi model (0.1), not a claim of a covariant fractional theory of gravity, not a claim about the full Raychaudhuri equation, and not a claim of Hamiltonian/Ostrogradsky ghost pairing (see Section 7 for what is *not* claimed).

---

## 1. Caputo calculus on a bounded interval

Let $T>0$ and let $\alpha>0$. Put
\[
 n:=\lceil\alpha\rceil\in\mathbb N ,
\]
with $n=\alpha$ when $\alpha$ is an integer. For a function $f$ with $f^{(n-1)}$ absolutely continuous on $[0,T]$ and $f^{(n)}\in L^1(0,T)$, the left Caputo derivative is
\[
 {}^C D_{0+}^{\alpha}f(t)
 =\frac{1}{\Gamma(n-\alpha)}
   \int_0^t(t-s)^{n-\alpha-1}f^{(n)}(s)\,ds
 \quad (n-1<\alpha<n),
\tag{1.1}
\]
and ${}^C D_{0+}^{n}f=f^{(n)}$ for integer $n$. For $\alpha>0$ define the Riemann–Liouville fractional integral
\[
 (I_{0+}^{\alpha}f)(t)
 :=\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}f(s)\,ds .
\tag{1.2}
\]
The semigroup identity $I_{0+}^{\alpha}I_{0+}^{\beta}=I_{0+}^{\alpha+\beta}$ for $\alpha,\beta>0$ follows from the Beta integral.

### Lemma 1.1 (Taylor–Caputo identity)

Let $2<\alpha<3$ and let $y\in C^2([0,T])$ be such that $y''$ is absolutely continuous and $y'''\in L^1(0,T)$. Then, for every $t\in[0,T]$,
\[
 y(t)=y(0)+y'(0)t+\frac12 y''(0)t^2
      +\bigl(I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}y\bigr)(t).
\tag{1.3}
\]

#### Proof

For $2<\alpha<3$, definition (1.1) is
${}^C D_{0+}^{\alpha}y=I_{0+}^{3-\alpha}y'''$.
Hence
\[
 I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}y
 =I_{0+}^{\alpha}I_{0+}^{3-\alpha}y'''
 =I_{0+}^{3}y'''
 =\frac12\int_0^t (t-s)^2y'''(s)\,ds .
\]
Two integrations by parts give
\[
 \frac12\int_0^t(t-s)^2y'''(s)\,ds
 =y(t)-y(0)-t\,y'(0)-\frac{t^2}{2}y''(0),
\]
using the boundary values at $s=t$ and $s=0$ and $y''\in AC$. This is (1.3). $\square$

### Lemma 1.2 (polynomial null space and the quadratic below $\alpha=2$)

1. If $\alpha>2$ has $n=\lceil\alpha\rceil\ge3$, then every polynomial $P$ of degree at most $n-1$ satisfies
   \[
   {}^C D_{0+}^{\alpha}P\equiv0\qquad (t\ge0).
   \tag{1.4}
   \]
2. If $1<\alpha<2$, then
   \[
   {}^C D_{0+}^{\alpha}(t^2)
   =\frac{2}{\Gamma(3-\alpha)}\,t^{2-\alpha}\ne0 .
   \tag{1.5}
   \]

#### Proof

For (1): $P^{(n)}\equiv0$, so both for noninteger $n-1<\alpha<n$ and for integer $\alpha=n$ the Caputo derivative vanishes. For (2): use (1.1) with $n=2$:
\[
 {}^C D_{0+}^{\alpha}(t^2)
 =\frac{2}{\Gamma(2-\alpha)}
  \int_0^t(t-s)^{1-\alpha}\,ds
 =\frac{2}{\Gamma(2-\alpha)}\frac{t^{2-\alpha}}{2-\alpha}
 =\frac{2}{\Gamma(3-\alpha)}t^{2-\alpha}.
\]
$\square$

---

## 2. Matrix Jacobi equation with a time-dependent tidal matrix

Let $d\ge1$, let $\mathcal K\in C^1([0,T],M_d(\mathbb R))$ be a $C^1$ real $d\times d$ tidal matrix (the transverse Jacobi block in a parallel frame), let $\ell>0$ and $2<\alpha<3$. Consider
\[
 {}^C D_{0+}^{\alpha}Y(t)+\ell^{\,2-\alpha}\mathcal K(t)Y(t)=0,
 \qquad t\in(0,T],
\tag{2.1}
\]
for $Y=(Y^1,\dots,Y^d)\in\mathbb R^d$, where the Caputo derivative acts componentwise.

### Theorem 2.1 (three-jet Volterra well-posedness and extra-parameter family)

Fix $T>0$, $\ell>0$, $2<\alpha<3$, and $\mathcal K\in C^1([0,T],M_d(\mathbb R))$. Then:

1. For every triple $(Y_0,Y_1,Y_2)\in(\mathbb R^d)^3$ there is a unique solution $Y\in C^2([0,T],\mathbb R^d)$ of (2.1) with
   \[
   Y(0)=Y_0,\qquad Y'(0)=Y_1,\qquad Y''(0)=Y_2 .
   \tag{2.2}
   \]
   It is given by the unique continuous solution of the Volterra integral equation
   \[
   Y(t)=Y_0+Y_1t+\frac12Y_2t^2
   -\frac{\ell^{\,2-\alpha}}{\Gamma(\alpha)}
     \int_0^t(t-s)^{\alpha-1}\mathcal K(s)Y(s)\,ds .
   \tag{2.3}
   \]
2. The solution depends continuously (indeed real-analytically) on $(Y_0,Y_1,Y_2)$ in the uniform norm.
3. The homogeneous solution space is $3d$-dimensional over $\mathbb R$. For fixed physical data $(Y_0,Y_1)$, varying $Y_2$ yields a $d$-parameter affine family of distinct solutions; if $Y_2\ne\widetilde Y_2$ then the corresponding solutions differ by
   \[
   \Delta Y(t)=\frac12 (Y_2-\widetilde Y_2)\,t^2+O(t^\alpha)
   \qquad (t\downarrow0),
   \tag{2.4}
   \]
   which is nonzero for small $t>0$ because $\alpha>2$.

#### Proof

Put $A(t):=\ell^{2-\alpha}\mathcal K(t)$ and
$p(t):=Y_0+Y_1t+\frac12Y_2t^2$. By Lemma 1.1, a $C^2$ solution of (2.1)–(2.2) is equivalent to a continuous solution of
\[
 Y(t)=p(t)-\bigl(I_{0+}^{\alpha}(AY)\bigr)(t).
\tag{2.5}
\]
Let $M:=\sup_{t\in[0,T]}\|A(t)\|_{\rm op}$ and define the operator
\[
 (\mathcal T g)(t):=-\bigl(I_{0+}^{\alpha}(Ag)\bigr)(t).
\]
For continuous $g$, $|\mathcal T g(t)|\le M\,I_{0+}^{\alpha}|g|(t)$. Iterating and using the semigroup identity and the elementary identity $(I_{0+}^{\alpha})^m1(t)=t^{m\alpha}/\Gamma(m\alpha+1)$ gives
\[
 |(\mathcal T^m g)(t)|
 \le M^m\,\|g\|_{[0,T]}\,
    \frac{t^{m\alpha}}{\Gamma(m\alpha+1)} .
\tag{2.6}
\]
Since $\Gamma(m\alpha+1)$ grows faster than any exponential in $m$, the series
$\sum_{m\ge0}\mathcal T^m p$ converges uniformly on $[0,T]$. Its sum $Y$ satisfies (2.5), and (2.6) also shows uniqueness: if $Z$ were the difference of two solutions, repeated substitution would give
\[
 \|Z\|_{[0,T]}\le M^m\|Z\|_{[0,T]}
 \frac{T^{m\alpha}}{\Gamma(m\alpha+1)}\xrightarrow[m\to\infty]{}0 .
\]
This proves existence and uniqueness; uniform convergence of the Neumann series proves the asserted continuous and real-analytic dependence on $(Y_0,Y_1,Y_2)$.

It remains to check regularity, the Caputo equation and the initial jets. The fixed point $Y$ of (2.5) is continuous. Since $g:=-AY$ is continuous, the formula for the fractional integral gives
\[
 Y=p-I_{0+}^{\alpha}g\in C^2,\qquad
 Y''(t)=Y_2-\bigl(I_{0+}^{\alpha-2}g\bigr)(t),
\tag{2.7}
\]
because the second derivative of $I_{0+}^{\alpha}g$ is $I_{0+}^{\alpha-2}g$ and $\alpha-2\in(0,1)$. Moreover,
$I_{0+}^{\alpha}(-AY)=O(t^\alpha)=o(t^2)$ as $\alpha>2$, so $Y(0)=Y_0$, $Y'(0)=Y_1$, $Y''(0)=Y_2$. Since now $Y\in C^2$ and $A\in C^1$, we have $g=-AY\in C^1$. For $0<\beta<1$ and $g\in C^1$, integration by parts gives
\[
 (I_{0+}^{\beta}g)(t)
 =\frac{g(0)\,t^\beta}{\Gamma(\beta+1)}
  +\frac{1}{\Gamma(\beta+1)}\int_0^t(t-s)^\beta g'(s)\,ds ,
\tag{2.8}
\]
whose derivative is $g(0)t^{\beta-1}/\Gamma(\beta)+I_{0+}^{\beta}g'$, an $L^1$ function. Taking $\beta=\alpha-2$ in (2.7) shows that $Y''$ is absolutely continuous with $Y'''\in L^1(0,T)$. The standard identity ${}^C D_{0+}^{\alpha}I_{0+}^{\alpha}g=g$ for continuous $g$ then gives ${}^C D_{0+}^{\alpha}Y=-AY$, i.e. (2.1).

For (3), the homogeneous equation is linear and (2.6) applies to $\mathcal T$ with $p=0$; the solution operator
$(Y_0,Y_1,Y_2)\mapsto Y$ is linear and one-to-one. Indeed, if $Y(0)=Y'(0)=0$ and $Y_2=0$, then $Y=p+\mathcal T Y$ with $p=0$; uniqueness of the fixed point gives $Y=0$. If two solutions have the same $(Y_0,Y_1)$ and different $Y_2$, then their difference $Z=\Delta Y$ satisfies $(2.5)$ with $p(t)=\frac12\Delta Y_2\,t^2$, so
\[
 Z(t)=\frac12\Delta Y_2\,t^2-I_{0+}^{\alpha}(AZ)(t)
      =\frac12\Delta Y_2\,t^2+O(t^\alpha),
\]
because $AZ\in C([0,T])$ and $I_{0+}^{\alpha}(AZ)(t)=O(t^\alpha)$. Since $\alpha>2$, the leading term is nonzero for small $t>0$. $\square$

---

## 3. The sharp order barrier and arbitrary conjugate points

The physical Jacobi initial data of a congruence are only the position and velocity deviations $(Y(0),Y'(0))$ (the transverse separation and its first derivative). Theorem 2.1 says that for $\alpha>2$ these data leave a free $d$-parameter third jet. The next theorem shows that this parameter is not gauge: it changes the location of the first conjugate point arbitrarily, even in flat spacetime.

### Theorem 3.1 (arbitrary first conjugate point from the same physical data)

Let $\alpha>2$ be any real number and put $n:=\lceil\alpha\rceil\ge3$. Let $d\ge1$ and let $e_1$ be a unit vector in $\mathbb R^d$. Fix any $T>0$. Consider the zero-tidal-curvature Jacobi equation
\[
 {}^C D_{0+}^{\alpha}Y(t)=0 .
\tag{3.1}
\]
Then the two $C^\infty$ solutions
\[
 Y_\infty(t):=t\,e_1 ,
 \qquad
 Y_T(t):=\Bigl(t-\frac{t^{\,n-1}}{T^{\,n-2}}\Bigr)e_1
\tag{3.2}
\]
satisfy
\[
 Y_\infty(0)=Y_T(0)=0,\qquad
 Y_\infty'(0)=Y_T'(0)=e_1 ,
\tag{3.3}
\]
and solve (3.1) on $[0,\infty)$. Moreover:
\[
 Y_\infty(t)\ne0\quad(t>0),
\tag{3.4}
\]
whereas
\[
 Y_T(t)=\Bigl(t-\frac{t^{n-1}}{T^{n-2}}\Bigr)e_1
 =t\Bigl(1-\Bigl(\frac tT\Bigr)^{n-2}\Bigr)e_1
\tag{3.5}
\]
has its unique positive zero at $t=T$, is strictly positive on $(0,T)$, and is negative for $t>T$.

#### Proof

Both $Y_\infty$ and $Y_T$ are polynomials of degree at most $n-1$. By Lemma 1.2(1) their Caputo derivative of order $\alpha$ is identically zero, so both solve (3.1). Their values and first derivatives at $0$ are immediate from (3.2): $Y_T'(t)=1-(n-1)(t/T)^{n-2}$ has $Y_T'(0)=1$ since $n\ge3$, and $Y_T(0)=0$. The factorized form (3.5) gives the stated positivity and unique positive zero at $t=T$. $\square$

### Corollary 3.2 (no conjugate-point criterion from physical Jacobi data)

For every $\alpha>2$, every $T>0$ and every dimension $d\ge1$ there exist two solutions of the same homogeneous matrix Caputo Jacobi equation (with $\mathcal K\equiv0$ and any $\ell>0$) which have the same physical initial pair $(Y(0),Y'(0))=(0,e_1)$ but whose first positive zeros are respectively $\infty$ (no zero) and $T$. Consequently no criterion based only on $(Y(0),Y'(0))$, the tidal matrix and the fractional order can locate the first conjugate point for $\alpha>2$. For $2<\alpha<3$ the one-parameter family
\[
 Y_c(t)=\left(t+\frac c2\,t^2\right)e_1,\qquad c\in\mathbb R,
\tag{3.6}
\]
also solves (3.1) for every $c$ because ${}^C D_{0+}^{\alpha}(t^2)=0$ for $\alpha>2$; for $c<0$ it has its first positive zero at $t=-2/c$, while for $c\ge0$ it has none.

### Theorem 3.3 (sharpness at $\alpha=2$)

Let $T>0$, $d\ge1$, $\ell>0$ and $\mathcal K\in C^1([0,T],M_d(\mathbb R))$.

1. For $1<\alpha\le2$ and every given pair $(Y_0,Y_1)\in(\mathbb R^d)^2$, the Caputo Jacobi equation (2.1) has a unique continuous solution with $Y(0)=Y_0$, $Y'(0)=Y_1$.
2. For $0<\alpha\le1$ only one initial datum is admissible; in particular the homogeneous equation with $Y(0)=0$ has only the zero solution, so an arbitrary physical velocity $Y'(0)$ cannot be prescribed.

Thus $\alpha=2$ is the exact threshold above which physical second-order Jacobi data cease to determine the congruence.

#### Proof

For $1<\alpha<2$ the same Volterra argument with $n=2$ gives
\[
 Y(t)=Y_0+Y_1t-I_{0+}^{\alpha}(AY)(t),
\tag{3.7}
\]
and the iteration bound $|(\mathcal T^m g)(t)|\le M^m\|g\|_{[0,T]}t^{m\alpha}/\Gamma(m\alpha+1)$ yields existence and uniqueness. At $\alpha=2$ this is the ordinary linear ODE $Y''+\ell^0\mathcal K Y=0$ with standard uniqueness. For $0<\alpha\le1$, $n=1$, the analogous Volterra equation is $Y(t)=Y_0-I_{0+}^{\alpha}(AY)(t)$; its homogeneous solution with $Y_0=0$ is zero by the same Neumann estimate, and no $Y'(0)$ is part of the initial data. $\square$

### Remark 3.4 (explicit nonzero smooth tidal coefficient)

The nonuniqueness is not tied to $\mathcal K=0$. For any constant nonzero curvature matrix $\mathcal K=\kappa I_d$ with $q=\ell^2\kappa\ne0$, Theorem 4.1 below gives the explicit solutions $\Phi_2$ and $\Phi_2+C\Phi_3$ ($C\ne0$) with the same physical data $(0,e_1)$. Constant (hence smooth) tidal coefficients already exhibit the extra-data family.

---

## 4. The exact three-mode Mittag–Leffler solution for constant curvature

Let $2<\alpha<3$ and $q\in\mathbb R$. Recall the two-parameter Mittag–Leffler function
\[
 E_{\alpha,\beta}(z)=\sum_{j=0}^{\infty}\frac{z^j}{\Gamma(\alpha j+\beta)}
 \qquad (z\in\mathbb C),
\tag{4.1}
\]
an entire function of order $1/\alpha$.

### Theorem 4.1 (three-mode basis for constant curvature)

For $2<\alpha<3$ and $q\in\mathbb R$, the scalar equation
\[
 {}^C D_{0+}^{\alpha}Y(x)+qY(x)=0
\tag{4.2}
\]
has the three-dimensional solution space spanned by
\[
 \Phi_k(x):=x^{k-1}E_{\alpha,k}(-q\,x^\alpha),\qquad k=1,2,3 .
\tag{4.3}
\]
Their initial jets satisfy
\[
 \Phi_k^{(r)}(0)=\delta_{r,k-1}\qquad (r=0,1,2),
\tag{4.4}
\]
so that every solution is uniquely
\[
 Y(x)=A\,\Phi_1(x)+B\,\Phi_2(x)+C\,\Phi_3(x),
\qquad (A,B,C)=(Y(0),Y'(0),Y''(0)).
\tag{4.5}
\]
In particular, for constant nonzero curvature the two distinct solutions
$\Phi_2$ and $\Phi_2+C\Phi_3$ ($C\ne0$) have the same physical data
$Y(0)=0$, $Y'(0)=1$.

#### Proof

The series (4.3) converges for all $x\ge0$, uniformly with all derivatives on compact subsets. For $k=1,2,3$ write
\[
 \Phi_k(x)=\sum_{j=0}^{\infty}(-q)^j
   \frac{x^{\alpha j+k-1}}{\Gamma(\alpha j+k)} .
\tag{4.6}
\]
For $j=0$, the exponents are $0,1,2$, and ${}^C D_{0+}^{\alpha}$ annihilates these three monomials because $2<\alpha<3$ (Lemma 1.2(1), with $n=3$). For $j\ge1$, the exponent $\alpha j+k-1$ is $>2$, and termwise Caputo differentiation is justified by local uniform convergence of the differentiated series and integrability of the singular $x^{\alpha-3}$ term. Using
\[
 {}^C D_{0+}^{\alpha}x^{\beta}
 =\frac{\Gamma(\beta+1)}{\Gamma(\beta-\alpha+1)}x^{\beta-\alpha}
 \qquad(\beta>2),
\tag{4.7}
\]
we obtain, with $l=j-1$,
\[
 \begin{aligned}
 {}^C D_{0+}^{\alpha}\Phi_k(x)
 &=\sum_{j=1}^{\infty}(-q)^j
   \frac{\Gamma(\alpha j+k)}{\Gamma(\alpha j+k-\alpha)}
   \frac{x^{\alpha j+k-1-\alpha}}{\Gamma(\alpha j+k)}
  =\sum_{j=1}^{\infty}(-q)^j
   \frac{x^{\alpha(j-1)+k-1}}{\Gamma(\alpha(j-1)+k)}\\
 &=-q\sum_{l=0}^{\infty}(-q)^l
   \frac{x^{\alpha l+k-1}}{\Gamma(\alpha l+k)}
 =-q\,\Phi_k(x).
 \end{aligned}
\tag{4.8}
\]
The initial jets follow immediately from the same series: in (4.6), the $j=0$ term is $x^{k-1}/\Gamma(k)$, whose derivatives at $0$ are $\delta_{r,k-1}$ for $r=0,1,2$, while all $j\ge1$ terms have exponents larger than $2$ and their derivatives of order $r\le2$ vanish at $0$. Finally, Theorem 2.1 with $\mathcal K=\kappa I$ and $q=\ell^2\kappa$ shows that the three solutions with jets (4.4) form a basis of the solution space. $\square$

### Remark 4.2 (recovering the archived two-mode formula at $q=0$ and extending it)

At $q=0$, $E_{\alpha,1}(0)=1$, $E_{\alpha,2}(0)=1$, $E_{\alpha,3}(0)=1/\Gamma(3)=1/2$, so
\[
 \Phi_1=1,\qquad \Phi_2=x,\qquad \Phi_3=\frac{x^2}{2},
\tag{4.9}
\]
which is exactly the polynomial family (3.6) (with $x$ in place of $t$ and $C=c$). For $q\ne0$, the archived two modes $\Phi_1,\Phi_2$ are retained, but the third mode $\Phi_3$ is required for general $2<\alpha<3$ initial data. Thus Proposition 2.1 of Part II is not valid as stated for $\alpha>2$ with only $(A,B)$: it must be supplemented by the $C\Phi_3$ term.

---

## 5. Interpretation: extra-data nonuniqueness and absence of a second-order reduction

For the matrix equation (2.1) with $2<\alpha<3$:

- The solution space has dimension $3d$, while the physical Jacobi phase space is $2d$. The evaluation map
  \[
  \mathrm{ev}_{01}:\{\text{solutions of (2.1)}\}\longrightarrow
  (\mathbb R^d)^2,\qquad Y\mapsto (Y(0),Y'(0))
  \tag{5.1}
  \]
  is surjective with $d$-dimensional kernel. Formula (2.4) identifies the kernel direction with the third jet $Y_2$.
- This extra datum is not removable by a gauge transformation and is not a coordinate artifact: in zero curvature it changes the first positive zero from $\infty$ to any prescribed $T>0$ (Theorem 3.1), and for constant nonzero curvature it changes the solution already at order $t^2$ (Theorem 4.1).
- The obstruction is algebraic and nonlocal: for $\alpha>2$ the Caputo operator has the $(n)$-dimensional polynomial nullspace $\operatorname{span}\{1,t,\dots,t^{n-1}\}$ per component, whereas the local second derivative has only the two-dimensional nullspace $\operatorname{span}\{1,t\}$. In this precise sense the fractional Jacobi equation of order $\alpha>2$ is not a deformation of the second-order tidal problem: it carries extra homogeneous degrees of freedom even where the tidal curvature vanishes.
- The threshold is exactly $\alpha=2$ (Theorem 3.3): for $1<\alpha\le2$ physical data determine the solution, and below $\alpha=1$ the first-order Caputo equation cannot encode an arbitrary initial velocity at all.

We do not assert that the extra jet necessarily corresponds to a negative-energy Ostrogradsky pair; that Hamiltonian question is outside the controlled equation-level analysis here. What is proved is the sharp extra-data/nonuniqueness obstruction, which is the first necessary condition for any such instability.

---

## 6. Deterministic verification

`verify.py` (Python 3 with SymPy and mpmath) performs exact symbolic checks and arbitrary-precision numerical checks; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. It checks:

1. For $n=3,4,5$ and $T=5/2$: $P_n(0)=0$, $P_n'(0)=1$, $P_n(T)=0$, $P_n^{(n)}\equiv0$, the factorization $P_n(t)=t(1-(t/T)^{n-2})$, and positivity on $(0,T)$.
2. For $\alpha=5/2,7/2,9/2$ the corresponding degree-$n-1$ polynomial killed by the Caputo derivative.
3. Sharpness below $\alpha=2$: at $\alpha=3/2$, ${}^C D_{0+}^{3/2}(t^2)=2t^{1/2}/\Gamma(3/2)\ne0$, and $t-t^2$ is not a solution.
4. The Beta/Gamma Volterra identities $(I_{0+}^{\alpha})^m1=t^{m\alpha}/\Gamma(m\alpha+1)$ for $m=1,2,3,4$ at $\alpha=5/2$, and decay of the Neumann bound (2.6) for $M=2,T=5/2$.
5. For $\alpha\in\{2.5,2.35\}$ and $q=\pm1$: the coefficient identity (4.8) for $j=1,\dots,15$, the initial jets $\Phi_k^{(r)}(0)=\delta_{r,k-1}$, and residuals of the Caputo equation evaluated from the series below $10^{-30}$.
6. The constant-curvature extra-mode difference $\Phi_2-\frac12\Phi_3\ne\Phi_2$ at $\alpha=2.5,q=1$.
7. The zero-curvature counterexamples for $n=3,4,5$: exact zero at $T=3$, positivity before $T$, sign change after $T$, and the explicit family $t+(c/2)t^2$ with zero at $3$ for $c=-2/3$.

---

## 7. Scope, limitations, and what is not claimed

1. **Controlled Caputo model only.** Equation (2.1) is the worldline Caputo Jacobi model of Part II, not a consequence of a covariant fractional field equation, Bianchi identities or a variational principle. No physical replacement for Einstein gravity is proposed.
2. **Order range.** The full Volterra $3d$-parameter theorem (Theorem 2.1) is proved for $2<\alpha<3$. The counterexample/order-barrier Theorem 3.1 covers every real $\alpha>2$ (including integers), and the sharpness Theorem 3.3 covers $0<\alpha\le2$. A full $n$-jet Volterra theorem for all $\alpha>3$ is not needed here and is not written out; only the algebraic polynomial obstruction is proved in that range.
3. **No Hamiltonian/Ostrogradsky ghost claim.** We prove extra-data nonuniqueness and the failure of any second-order reduction; we do not construct a Hamiltonian, symplectic form, energy functional or negative-norm state for the extra jet. Calling this an "Ostrogradsky-type" pathology is therefore only at the level of extra initial data, as qualified in Section 5.
4. **Regularity and interval.** In the classical Caputo theorem the tidal matrix is assumed $C^1$ on a compact interval (the Volterra fixed point itself only needs continuity), and solutions are classical ($C^2$ with $y''$ absolutely continuous and $y'''\in L^1$). Unbounded coefficients, global asymptotics and singular tidal matrices are not treated.
5. **No literature-priority claim.** All statements are proved from the elementary Caputo/Volterra definitions and Beta–Gamma identities; Mittag–Leffler functions are standard entire functions defined by (4.1).

---

## 8. Sources and provenance

See `sources.md` for the separation between classical background, archived results of the swarm `smy3iinmw`, accepted results of `smy54b9w9`, and the new results of this report.
