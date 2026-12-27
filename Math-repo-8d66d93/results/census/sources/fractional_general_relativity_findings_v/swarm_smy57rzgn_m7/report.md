# Extended-source magnification of the \(d\)-dimensional fractional point lens: exact transport identity, exact ball formula, and the sharp order threshold \(s=1\)

**Member:** `m7`  
**Swarm:** `smy57rzgn`  
**Direction:** `d6` (extended/non-singular sources for fractional thin lenses)  
**Status:** complete, self-contained theorem with full proofs, explicit constants, and deterministic verification. No literature-priority claim is made.

---

## 0. Result in one paragraph

We settle a narrow extended-source version of the static fractional thin-lens magnification problem on a Euclidean \(d\)-dimensional screen, \(d\ge 2\), using the archived \(d\)-dimensional fractional point lens as input. For every admissible fractional order \(0<s<d\) (and the archived logarithmic endpoint \(s=d\)) and every radial surface-brightness profile \(I(| \beta |)\), the total unsigned flux magnification reduces **exactly** to a one-dimensional image-plane integral with no Jacobian factor. For a uniform ball source of dimensionless radius \(R\) centered on the caustic this gives the exact closed formula
\[
\mathcal M_{d,s}(R)=\frac{Y(R)^d-X(R)^d}{R^d},
\]
where \(Y(R)>1\) solves \(Y-Y^{-p}=R\) and \(X(R)\in(0,1)\) solves \(X^{-p}-X=R\), with \(p=d+1-s\). We prove the small-\(R\) expansion
\[
\mathcal M_{d,s}(R)=\frac{2d}{p+1}R^{-(d-1)}
\left[1+\frac{(d+p-2)(d+2p-1)}{6(p+1)^2}R^2+O(R^4)\right],
\]
the large-\(R\) master expansion
\[
\mathcal M_{d,s}(R)=1+dR^{-(p+1)}-R^{-d(1+1/p)}
 +O(R^{-2p-2})+O(R^{-d(1+1/p)-1}),
\]
and the resulting sharp order threshold: for \(s\ge 1\) (including the endpoint \(s=d\)) a centered uniform ball has total unsigned magnification **strictly greater than \(1\) for every radius \(R>0\)**, whereas for \(0<s<1\) it has total unsigned magnification **strictly less than \(1\) for every sufficiently large \(R\)** (with the explicit threshold \(R_0\) below), and it attains a global minimum strictly below \(1\). In particular, on the whole range \(0<s<2\) the large-radius sign of the centered ball is opposite to the archived far-point-source sign. The proof uses an exact monotonicity in the order \(p\) and an elementary derivative sign analysis at the critical value \(s=1\); all claims are verified deterministically in `verify.py`.

---

## 1. Setting and archived inputs

### 1.1 The archived \(d\)-dimensional fractional point lens

Let \(d\ge 2\). We work in the reduced static Euclidean fractional thin-lens model of the accepted report `results/fractional_general_relativity_findings_iii/swarm_smy55p1ko_m5/report.md` (member `m5` of swarm `smy55p1ko`, cited below as **[iii/m5]**). The fractional Poisson operator is the Fourier fractional Laplacian \(L_s=-(-\Delta)^{s/2}\). On a Euclidean screen \(\mathbb R^d\), a positive point mass has a decaying finite-limit potential precisely for \(0<s<d\); at \(s=d\) the archived logarithmic endpoint still has the same power-law deflection. Put
\[
p:=d+1-s,\qquad q:=p+1=d+2-s.
\tag{1.1}
\]
Then \(1<p<d+1\) for \(0<s<d\), and \(p=1\), \(q=2\) at the endpoint \(s=d\).

After scaling the lens and source angular coordinates by the Einstein radius
\(\theta_E=(K_{d,s}m)^{1/q}\) of [iii/m5, Proposition 4], the point-lens deflection is \(\alpha(\theta)=\theta|\theta|^{-q}\) and the reduced lens map is
\[
F:\mathbb R^d\setminus\{0\}\to\mathbb R^d,\qquad
F(\theta)=\theta\left(1-|\theta|^{-q}\right).
\tag{1.2}
\]
For every nonzero source position \(\beta=u\,e\) with \(u>0\), \(e\in S^{d-1}\), the lens equation \(F(\theta)=\beta\) has exactly two solutions (archived [iii/m5, Proposition 4]):
\[
\theta_+=y(u)\,e,\qquad y(u)>1,\quad y(u)-y(u)^{-p}=u,
\tag{1.3}
\]
and
\[
\theta_-=-x(u)\,e,\qquad x(u)\in(0,1),\quad x(u)^{-p}-x(u)=u.
\tag{1.4}
\]
At \(\beta=0\) the preimage is the Einstein sphere \(|\theta|=1\). The archived unsigned magnifications are [iii/m5, Proposition 5]
\[
\mu_+(y)=\frac{1}{(1+p\,y^{-q})(1-y^{-q})^{d-1}},
\qquad
|\mu_-(x)|=\frac{1}{(1+p\,x^{-q})(x^{-q}-1)^{d-1}},
\tag{1.5}
\]
and the point-source total unsigned magnification is
\(\mu_{\rm tot}(u)=\mu_+(y(u))+|\mu_-(x(u))|\).
The formulas (1.2)–(1.5) are **archived input** and are not re-proved as new results here. (A direct symbolic re-check of the algebraic substitution in (1.7) below is included in `verify.py`.)

In these dimensionless units the Einstein radius is \(1\). A dimensional source radius \(\beta_0\) is represented by the dimensionless radius
\[
R:=\frac{\beta_0}{\theta_E}.
\tag{1.6}
\]

### 1.2 Total unsigned magnification of an extended source

Let \(I:[0,\infty)\to[0,\infty)\) be a radial surface-brightness profile, so the source brightness at \(\beta\in\mathbb R^d\) is \(I(|\beta|)\). Because lensing conserves surface brightness, the total observed flux of the lensed images divided by the unlensed flux is the flux-weighted average of the point-source unsigned magnification:
\[
\mathcal M[I]
:=\frac{\displaystyle\int_{\mathbb R^d} I(|\beta|)\,\mu_{\rm tot}(|\beta|)\,d^d\beta}
{\displaystyle\int_{\mathbb R^d} I(|\beta|)\,d^d\beta}
=
\frac{\displaystyle\int_0^\infty I(u)\,\mu_{\rm tot}(u)\,u^{d-1}\,du}
{\displaystyle\int_0^\infty I(u)\,u^{d-1}\,du}.
\tag{1.7}
\]
We assume the integrals converge absolutely; this holds for all compactly supported bounded profiles, in particular for the uniform ball used below. (Near \(u=0\), \(u^{d-1}\mu_{\rm tot}(u)\) stays bounded by the archived near-caustic law; at infinity \(\mu_{\rm tot}(u)\to1\).)

---

## 2. Exact transport identity for radial extended sources

**Theorem 2.1 (Transport identity).** Fix \(d\ge2\), \(0<s<d\) (or the endpoint \(s=d\) with \(p=1,q=2\)), and put \(p=d+1-s\). For every nonnegative radial profile \(I\) for which the integrals below converge,
\[
\boxed{\ 
\int_0^\infty I(u)\,\mu_{\rm tot}(u)\,u^{d-1}\,du
=
\int_1^\infty I\!\left(y-y^{-p}\right)y^{d-1}\,dy
+
\int_0^1 I\!\left(x^{-p}-x\right)x^{d-1}\,dx .
\ }
\tag{2.1}
\]
Equivalently, the numerator in (1.7) is the area, counted with multiplicity, of the lens-plane preimage of the source brightness distribution.

**Proof.** Split \(\mu_{\rm tot}=\mu_++|\mu_-|\). On the positive-parity branch substitute
\(u=y-y^{-p}\) for \(y\in(1,\infty)\), so \(u\in(0,\infty)\). Then
\[
\frac{du}{dy}=1+p\,y^{-p-1}=1+p\,y^{-q},
\qquad
u=y\left(1-y^{-q}\right).
\]
Using (1.5),
\[
\mu_+(y)\,u^{d-1}\,\frac{du}{dy}
=
\frac{1}{(1+p\,y^{-q})(1-y^{-q})^{d-1}}\,
y^{d-1}(1-y^{-q})^{d-1}\,(1+p\,y^{-q})
=y^{d-1}.
\tag{2.2}
\]
Hence the positive-parity contribution is \(\int_1^\infty I(y-y^{-p})y^{d-1}dy\).

On the negative-parity branch substitute \(u=x^{-p}-x\) for \(x\in(0,1)\); as \(x\) decreases from \(1\) to \(0\), \(u\) increases from \(0\) to \(\infty\). We have
\[
\left|\frac{du}{dx}\right|=1+p\,x^{-p-1}=1+p\,x^{-q},
\qquad
u=x\left(x^{-q}-1\right),
\]
and therefore, using (1.5),
\[
|\mu_-(x)|\,u^{d-1}\,\left|\frac{du}{dx}\right|
=
\frac{1}{(1+p\,x^{-q})(x^{-q}-1)^{d-1}}\,
x^{d-1}(x^{-q}-1)^{d-1}\,(1+p\,x^{-q})
=x^{d-1}.
\tag{2.3}
\]
Orientation reversal gives \(\int_0^1 I(x^{-p}-x)x^{d-1}dx\). Adding gives (2.1). Convergence follows from the stated hypotheses; for nonnegative integrands the change of variables is justified by monotone convergence on truncated intervals. \(\square\)

**Remark 2.2.** The identity (2.1) is the exact radial form of the area formula for the two-branch lens map \(F\): the factors \(\mu_\pm\) are precisely the inverses of the Jacobians, and they cancel the one-dimensional radial Jacobian \(du/dy\) or \(|du/dx|\). No approximation or weak-lensing expansion is used.

---

## 3. The centered uniform ball: exact formula

Let \(I(u)=\mathbf 1_{[0,R]}(u)\) be the indicator of a centered ball of radius \(R>0\) in the source plane (a uniform disk when \(d=2\)). Define \(Y(R)>1\) and \(X(R)\in(0,1)\) by the unique roots
\[
Y-Y^{-p}=R,\qquad X^{-p}-X=R.
\tag{3.1}
\]
Uniqueness is elementary: \(f(y)=y-y^{-p}\) is strictly increasing on \((0,\infty)\) with \(f(1)=0\) and limits \(-\infty,+\infty\); \(g(x)=x^{-p}-x\) is strictly decreasing on \((0,1)\) with \(g(1)=0\) and \(g(x)\to+\infty\) as \(x\downarrow0\).

**Theorem 3.1 (Exact centered-ball magnification).** For every \(d\ge2\), every admissible order \(0<s<d\) (and the endpoint \(s=d\) with \(p=1\)), and every \(R>0\),
\[
\boxed{\ 
\mathcal M_{d,s}(R):=\mathcal M[\mathbf 1_{[0,R]}]
=\frac{Y(R)^d-X(R)^d}{R^d}.
\ }
\tag{3.2}
\]
**Proof.** Apply (2.1) with \(I=\mathbf 1_{[0,R]}\). On the positive branch \(0<y-y^{-p}<R\) holds exactly for \(1<y<Y(R)\); on the negative branch \(0<x^{-p}-x<R\) holds exactly for \(X(R)<x<1\). Therefore (2.1) gives
\[
\int_0^\infty I(u)\mu_{\rm tot}(u)u^{d-1}du
=\int_1^{Y(R)} y^{d-1}\,dy+\int_{X(R)}^1 x^{d-1}\,dx
=\frac{Y(R)^d-1}{d}+\frac{1-X(R)^d}{d}
=\frac{Y(R)^d-X(R)^d}{d}.
\]
The unlensed flux denominator is \(\int_0^R u^{d-1}du=R^d/d\). Dividing yields (3.2). \(\square\)

**Corollary 3.2 (Annular sources).** For \(0\le R_1<R_2\), with \(Y_i=Y(R_i)\), \(X_i=X(R_i)\) (and \(Y(0)=X(0)=1\)),
\[
\mathcal M_{d,s}[\mathbf 1_{(R_1,R_2)}]
=
\frac{Y_2^d-Y_1^d+X_1^d-X_2^d}{R_2^d-R_1^d}.
\tag{3.3}
\]
In particular (3.2) is the case \(R_1=0\).

**Proof.** The same substitution as in Theorem 3.1 replaces the source annulus by \(y\in(Y_1,Y_2)\) and \(x\in(X_2,X_1)\). \(\square\)

### 3.1 A single inverse function

Define the unique smooth function \(y:\mathbb R\to(0,\infty)\) by
\[
y(t)-y(t)^{-p}=t,\qquad t\in\mathbb R.
\tag{3.4}
\]
Then \(y(0)=1\), \(y\) is strictly increasing, and
\[
Y(R)=y(R),\qquad X(R)=y(-R),
\tag{3.5}
\]
because \(x\mapsto x-x^{-p}\) is strictly increasing and \(x^{-p}-x=R\) is equivalent to \(x-x^{-p}=-R\). Consequently
\[
\mathcal M_{d,s}(R)=\frac{y(R)^d-y(-R)^d}{R^d}
\tag{3.6}
\]
is an even continuous function of \(R\), analytic near \(R=0\).

### 3.2 Consistency check: the \(d=2\), \(s=2\) GR endpoint

At \(d=2\), \(s=2\) we have \(p=1,q=2\) and \(X^{-1}-X=R\). The positive root satisfies \(Y-Y^{-1}=R\), so \(X=Y^{-1}\). Hence
\[
\mathcal M_{2,2}(R)
=\frac{Y^2-Y^{-2}}{(Y-Y^{-1})^2}
=\frac{Y+Y^{-1}}{Y-Y^{-1}}
=\frac{\sqrt{R^2+4}}{R}
=\sqrt{1+\frac{4}{R^2}}.
\tag{3.7}
\]
This is the exact total magnification of a uniform disk source centered on an ordinary GR point lens (and follows here purely algebraically from (3.2)). In particular it is \(>1\) for all \(R>0\), in agreement with Theorem 5.3 below.

---

## 4. Small-radius and large-radius asymptotics

### 4.1 Small balls: the centered caustic divergence

**Theorem 4.1 (Small-\(R\) expansion).** Fix \(d\ge2\), \(0<s<d\) (or \(s=d\)), put \(p=d+1-s\). As \(R\downarrow0\),
\[
\boxed{\ 
\mathcal M_{d,s}(R)
=\frac{2d}{p+1}\,R^{-(d-1)}
\left[
1+\frac{(d+p-2)(d+2p-1)}{6(p+1)^2}\,R^2+O(R^4)
\right].
\ }
\tag{4.1}
\]
In particular \(\mathcal M_{d,s}(R)\to+\infty\) as \(R\downarrow0\), with leading coefficient \(2d/(p+1)\). This is the exact ball average of the archived point-source near-caustic law \(\mu_{\rm tot}(u)\sim 2(p+1)^{-1}u^{-(d-1)}\) of [iii/m5, Proposition 5].

**Proof.** Since \(f(y)=y-y^{-p}\) is analytic near \(y=1\) and \(f'(1)=1+p>0\), its inverse \(y(t)\) is analytic near \(t=0\). Write
\[
y(t)=1+a_1t+a_2t^2+a_3t^3+O(t^4).
\]
Expanding \(y-y^{-p}=t\) gives
\[
(1+p)a_1=1,\qquad
a_2=\frac p2 a_1^2,\qquad
a_3=\frac{p(p-1)}3a_1^3,
\]
i.e.
\[
a_1=\frac1{p+1},\qquad
a_2=\frac{p}{2(p+1)^2},\qquad
a_3=\frac{p(p-1)}{3(p+1)^3}.
\]
By (3.5)–(3.6), \(Y^d-X^d=y(R)^d-y(-R)^d\). Since \(y(R)^d-y(-R)^d\) is odd in \(R\),
\[
y(R)^d-y(-R)^d=A R+B R^3+O(R^5),
\]
with, using the binomial expansion,
\[
A=2d a_1=\frac{2d}{p+1},
\]
and
\[
B=2d a_3+2d(d-1)a_1a_2+\frac{d(d-1)(d-2)}3 a_1^3.
\]
Substituting the values of \(a_1,a_2,a_3\) and simplifying gives
\[
B=\frac{d\,(d+p-2)(d+2p-1)}{3(p+1)^3}.
\tag{4.2}
\]
Dividing by \(R^d\) yields
\[
\mathcal M_{d,s}(R)=A R^{-(d-1)}\left[1+\frac BA R^2+O(R^4)\right],
\]
and \(B/A=(d+p-2)(d+2p-1)/[6(p+1)^2]\). This proves (4.1). \(\square\)

### 4.2 Large balls: master expansion

**Lemma 4.2 (Root bounds).** For every \(R>0\),
\[
R<Y(R)<R+R^{-p},\qquad
(R+1)^{-1/p}<X(R)<R^{-1/p}.
\tag{4.3}
\]
**Proof.** Since \(Y=R+Y^{-p}>R\), we have \(Y^{-p}<R^{-p}\), hence \(Y<R+R^{-p}\). From \(X^{-p}=R+X>R\) we get \(X<R^{-1/p}\). From \(X<1\) and \(X^{-p}=R+X<R+1\), decreasingness of \(x\mapsto x^{-p}\) gives \(X>(R+1)^{-1/p}\). \(\square\)

**Theorem 4.3 (Large-\(R\) master expansion).** Fix \(d\ge2\) and \(0<s<d\) (or \(s=d\)), with \(p=d+1-s\). As \(R\to\infty\),
\[
\boxed{\ 
\mathcal M_{d,s}(R)
=1+dR^{-(p+1)}-R^{-d(1+1/p)}
 +O(R^{-2p-2})+O(R^{-d(1+1/p)-1}).
\ }
\tag{4.4}
\]
Consequently,
\[
\mathcal M_{d,s}(R)=
\begin{cases}
1-R^{-d(1+1/p)}+o\!\left(R^{-d(1+1/p)}\right), & 0<s<1\ \ (p>d),\\[1mm]
1+(d-1)R^{-(d+1)}+o\!\left(R^{-(d+1)}\right), & s=1\ \ (p=d),\\[1mm]
1+dR^{-(p+1)}+o\!\left(R^{-(p+1)}\right), & 1<s\le d,
\end{cases}
\tag{4.5}
\]
where the last line uses \(p=1\) at the endpoint \(s=d\).

**Proof.** From (4.3), \(Y/R\in(1,1+R^{-p-1})\). Hence
\(Y^{-p}=R^{-p}(1+O(R^{-p-1}))\), and
\[
Y^d
=R^d\left(1+\frac{Y-R}{R}\right)^d
=R^d\left[1+dR^{-p-1}+O(R^{-2p-2})\right]
=R^d+dR^{d-1-p}+O(R^{d-2p-2}).
\]
Also from \(X^{-p}=R+X\),
\[
X=(R+X)^{-1/p}=R^{-1/p}\left(1+\frac XR\right)^{-1/p}
=R^{-1/p}\left(1+O(R^{-1})\right),
\]
so
\[
X^d=R^{-d/p}\left(1+O(R^{-1})\right).
\]
Dividing \(Y^d-X^d\) by \(R^d\) gives (4.4). For the three cases, compare the exponents
\(E_+:=\ p+1\) and \(E_-:=d(1+1/p)\):
\[
E_+-E_-=\frac{(p+1)(p-d)}{p}.
\tag{4.6}
\]
If \(p>d\), then \(E_+-E_->0\), i.e. \(E_+>E_-\), so the term \(-R^{-E_-}\) dominates and yields the first line. If \(p=d\), then \(E_+=E_-=d+1\), and the coefficients \(d\) and \(-1\) add to \(d-1>0\), giving the second line. If \(p<d\), then \(E_+<E_-\), so \(dR^{-E_+}\) dominates and gives the third line. The remaining error terms in (4.4) are \(o\) of the dominant terms in each case. \(\square\)

**Corollary 4.4 (Explicit demagnification radius for \(0<s<1\)).** Assume \(0<s<1\), so \(p=d+1-s>d\). Define
\[
R_0:=\max\left\{1,\left(d\,2^{\,d-1+d/p}\right)^{\frac{p}{(p+1)(p-d)}}\right\}.
\tag{4.7}
\]
Then \(\mathcal M_{d,s}(R)<1\) for every \(R\ge R_0\).

**Proof.** For \(R\ge1\), (4.3) gives \(Y<R+R^{-p}\le2R\) and \(X>(R+1)^{-1/p}\ge2^{-1/p}R^{-1/p}\). By the mean value theorem,
\[
Y^d-R^d\le d(2R)^{d-1}(Y-R)\le d\,2^{d-1}R^{d-1}R^{-p},
\]
and
\[
\frac{X^d}{R^d}>2^{-d/p}R^{-d(1+1/p)}.
\]
Therefore
\[
\mathcal M_{d,s}(R)
\le 1+d\,2^{d-1}R^{-(p+1)}-2^{-d/p}R^{-d(1+1/p)}.
\]
The right-hand side is strictly less than \(1\) when
\[
d\,2^{d-1+d/p}R^{E_- -E_+}<1
\quad\Longleftrightarrow\quad
R>\left(d\,2^{\,d-1+d/p}\right)^{1/(E_+-E_-)},
\]
which is exactly \(R>R_0\) because \(E_+-E_-=(p+1)(p-d)/p\). \(\square\)

---

## 5. Global sign theorem: the sharp threshold \(s=1\)

### 5.1 Order monotonicity

**Lemma 5.1 (Monotonicity in \(p\)).** Fix \(R>0\). As \(p\) increases in \((0,\infty)\), \(Y(R)\) decreases and \(X(R)\) increases; consequently
\[
\frac{\partial}{\partial p}\left(Y(R)^d-X(R)^d\right)<0
\qquad\text{and}\qquad
\frac{\partial}{\partial p}\mathcal M_{d,s}(R)<0.
\tag{5.1}
\]
**Proof.** Differentiate \(Y-Y^{-p}=R\):
\[
Y_p=-\frac{Y^{-p}\log Y}{1+pY^{-p-1}}<0\quad(Y>1).
\]
Differentiate \(X^{-p}-X=R\):
\[
X_p=-\frac{-X^{-p}\log X}{-pX^{-p-1}-1}>0\quad(0<X<1),
\]
since \(\log X<0\). Therefore
\(\partial_p(Y^d-X^d)=d(Y^{d-1}Y_p-X^{d-1}X_p)<0\). \(\square\)

### 5.2 The critical value \(s=1\) (\(p=d\))

**Proposition 5.2 (Strict decay at \(p=d\)).** Let \(p=d\), so \(s=1\). Then \(\mathcal M_{d,1}\) is strictly decreasing on \((0,\infty)\), and \(\mathcal M_{d,1}(R)>1\) for every \(R>0\).

**Proof.** Put \(q=d+1\). From \(Y-Y^{-d}=R\) and \(X^{-d}-X=R\) we have
\[
Y'=\frac{1}{1+dY^{-q}},\qquad
X'=-\frac{1}{1+dX^{-q}}.
\tag{5.2}
\]
Let \(A=Y^d-X^d\). Then
\[
\frac{d}{dR}\left(\frac{A}{R^d}\right)
=\frac{d}{R^{d+1}}\left[R\left(\frac{Y^{d-1}}{1+dY^{-q}}+\frac{X^{d-1}}{1+dX^{-q}}\right)-A\right].
\]
Using \(R=Y-Y^{-d}=Y(1-Y^{-q})\) in the \(Y\)-term and \(R=X^{-d}-X=X(X^{-q}-1)\) in the \(X\)-term, the bracket equals
\[
(d+1)\left[\frac{X^{-1}}{1+dX^{-q}}-\frac{Y^{-1}}{1+dY^{-q}}\right]
=(d+1)\left[\phi(X)-\phi(Y)\right],
\tag{5.3}
\]
where
\[
\phi(t):=\frac{t^d}{t^{d+1}+d}.
\tag{5.4}
\]
Thus
\[
\operatorname{sgn}\mathcal M_{d,1}'(R)=\operatorname{sgn}\left(\phi(X(R))-\phi(Y(R))\right).
\tag{5.5}
\]
Now
\[
\phi'(t)=\frac{t^{d-1}(d^2-t^{d+1})}{(t^{d+1}+d)^2},
\tag{5.6}
\]
so \(\phi\) is strictly increasing on \((0,t_*)\) and strictly decreasing on \((t_*,\infty)\), where
\[
t_*:=d^{2/(d+1)}>1.
\tag{5.7}
\]

We show \(\phi(X)<\phi(Y)\). Since \(0<X<1<Y\):

- If \(Y\le t_*\), then both \(X,Y\in(0,t_*]\) and \(\phi\) is strictly increasing there, so \(\phi(X)<\phi(Y)\).
- If \(Y>t_*\), then from \(X^{-d}=R+X>R\) we get \(X<R^{-1/d}\), hence
  \[
  \phi(X)=\frac{X^d}{X^{d+1}+d}<\frac{X^d}{d}<\frac{1}{dR}.
  \]
  On the other hand, using \(R=Y-Y^{-d}\),
  \[
  \phi(Y)>\frac{1}{dR}
  \iff dR\,Y^d>Y^{d+1}+d
  \iff d(Y-Y^{-d})>Y+dY^{-d}
  \iff (d-1)Y>2dY^{-d}
  \iff Y^{d+1}>\frac{2d}{d-1}.
  \]
  Since \(Y>t_*\), we have \(Y^{d+1}>t_*^{d+1}=d^2\). For \(d\ge2\),
  \[
  d^2\ge\frac{2d}{d-1}
  \iff d(d-1)\ge2
  \iff (d-2)(d+1)\ge0,
  \]
  which holds (with equality only at \(d=2\), and strict inequality in the limit \(Y>t_*\)). Thus \(\phi(Y)>1/(dR)>\phi(X)\).

In both cases \(\phi(X)<\phi(Y)\), so by (5.5) \(\mathcal M_{d,1}'(R)<0\) for all \(R>0\). By Theorem 4.3 at \(p=d\),
\[
\lim_{R\to\infty}\mathcal M_{d,1}(R)=1.
\]
A strictly decreasing continuous function on \((0,\infty)\) with limit \(1\) at infinity must satisfy \(\mathcal M_{d,1}(R)>1\) everywhere (if it were \(\le1\) at some \(R_0\), strict decrease would force a limit \(<1\)). \(\square\)

### 5.3 Global theorem

**Theorem 5.3 (Global magnification for \(s\ge1\)).** Let \(d\ge2\), \(0<s<d\) (or the endpoint \(s=d\) with \(p=1\)). For every \(R>0\),
\[
\boxed{\ s\ge1\quad\Longrightarrow\quad \mathcal M_{d,s}(R)>1.\ }
\tag{5.8}
\]
**Proof.** If \(s=1\), this is Proposition 5.2. If \(s>1\), then \(p=d+1-s<d\); by Lemma 5.1, \(\mathcal M_{d,s}(R)>\mathcal M_{d,1}(R)>1\) for every fixed \(R>0\). At the endpoint \(s=d\), \(p=1<d\) and the same comparison applies. \(\square\)

**Corollary 5.4 (Demagnification and minimum for \(0<s<1\)).** Let \(d\ge2\) and \(0<s<1\) (so \(p>d\)). Then:
1. \(\mathcal M_{d,s}(R)\to+\infty\) as \(R\downarrow0\), and \(\mathcal M_{d,s}(R)<1\) for all \(R\ge R_0\) of Corollary 4.4.
2. There exists at least one \(R_c>0\) with \(\mathcal M_{d,s}(R_c)=1\); the set \(\{R>0:\mathcal M_{d,s}(R)<1\}\) is a nonempty open interval extending to \(+\infty\).
3. \(\mathcal M_{d,s}\) attains a global minimum on \((0,\infty)\), and this minimum is strictly less than \(1\).

**Proof.** Part 1 follows from Theorem 4.1 and Corollary 4.4. For part 2, choose small \(R_s>0\) with \(\mathcal M(R_s)>1\) (Theorem 4.1) and \(R_0\) with \(\mathcal M(R_0)<1\); the intermediate value theorem gives \(R_c\in(R_s,R_0)\). Since \(\mathcal M\) is continuous and \(<1\) for \(R\ge R_0\), the set extends to infinity. For part 3, \(\mathcal M\to+\infty\) at \(0\) and \(\mathcal M\to1\) at \(\infty\), while \(\mathcal M\le\mathcal M(R_0)<1\) somewhere; hence the infimum over \((0,\infty)\) is \(<1\) and is attained at a finite \(R>0\). \(\square\)

**Remark 5.5 (Contrast with point sources).** By [iii/m5, Theorem 7], for every \(d\ge2\) a sufficiently far **point** source is demagnified precisely for \(1\le s<2\) and amplified for \(0<s<1\) or \(s\ge2\) (with the \(d=2\), \(s=2\) endpoint also amplifying; for \(d\ge3\), every order \(s\in[2,d]\) amplifies far point sources). The centered uniform ball has the opposite **eventual** behavior on the whole open range \(0<s<2\): it is amplified for all radii when \(s\ge1\), and demagnified for all sufficiently large radii when \(0<s<1\). This is a genuine extended-source effect, not a restatement of the point-source theorem.

---

## 6. Deterministic verification and numerical examples

`verify.py` uses exact symbolic algebra (`sympy`) and deterministic high-precision bisection (`mpmath`, 80 decimal digits) only; it uses no random numbers. It checks:

1. **Symbolic transport algebra:** the cancellation identities (2.2)–(2.3), symbolically for general \(d,p\).
2. **Symbolic Taylor expansion:** the coefficients \(a_1,a_2,a_3\) in Theorem 4.1 and the coefficient \(B=d(d+p-2)(d+2p-1)/(3(p+1)^3)\).
3. **Symbolic derivative sign identity:** the bracket identity (5.3) and \(\phi'(t)\) in (5.6).
4. **Root symmetry:** \(X(R)=y(-R)\) on a deterministic grid.
5. **Exact GR identity:** (3.7), including the \(R\to0\) and \(R\to\infty\) limits.
6. **Small- and large-radius asymptotics:** numerical confirmation of (4.1), (4.4) and all three cases of (4.5).
7. **Global positivity for \(s\ge1\):** high-precision checks of (5.8) across \(d=2,3,4\), orders \(s\ge1\), and a log-spaced radius grid; values are strictly above \(1\).
8. **Demagnification for \(s<1\):** high-precision checks of the explicit threshold (4.7) and of \(\mathcal M_{d,s}(R)<1\) for large \(R\); existence of a crossing.
9. **Annulus transport check:** comparison of the exact annulus formula (3.3) with deterministic Gauss–Legendre quadrature of the point-source integral (2.1).
10. **Selected numerical values:** e.g. \(d=2\): \(\mathcal M_{2,1/2}(5)\approx0.9968855484<1\), \(\mathcal M_{2,1}(1)\approx1.5780587447>1\), \(\mathcal M_{2,3/2}(1)\approx1.8454247309>1\); \(d=3\): \(\mathcal M_{3,1/2}(10)\approx0.9999617179<1\), \(\mathcal M_{3,2}(1)\approx2.7177393267>1\).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and what is not claimed

1. **Reduced Euclidean screen model.** This is a theorem about the static \(d\)-dimensional Euclidean fractional thin-lens map (1.2) and the archived fractional Poisson operator. It does not construct a generally covariant metric theory and makes no physical-viability claim.
2. **Point lens only.** The lens is the singular fractional point mass of [iii/m5]. We do not treat smooth/extended fractional lens mass distributions, where the potential convolution and caustic topology differ.
3. **Centered radial sources only.** The transport identity (2.1) holds for every radial profile, and the closed ball formula (3.2) is for a ball centered on the caustic \(\beta=0\). Off-center balls, non-radial sources, and general source morphologies are not analyzed; for those the image-plane preimage is no longer an annulus.
4. **Single screen only.** Multi-plane fractional thin-lens chains, their caustic topology, image counts, and magnification sums remain outside this report; the archived [iv/m7] establishes global existence and properness of the multi-plane Fermat functional but explicitly leaves those questions open.
5. **No uniqueness of the minimum for \(s<1\).** Corollary 5.4 proves existence of a crossing and of a global minimum below \(1\), but does not prove that the minimum or the crossing radius is unique. Likewise, for \(1<s<2\) we prove global positivity, not strict monotonicity in \(R\).
6. **Endpoint \(s=d\).** The logarithmic endpoint is included only through the archived power-law deflection and image equations of [iii/m5]; the original potential is logarithmic, not finite at infinity. Orders \(s>d\) are excluded by the archived no-go theorem for finite-limit potentials.
7. **Unsigned flux.** All magnifications are unsigned (absolute Jacobian) flux magnifications, matching \(\mu_{\rm tot}\) of [iii/m5]. Signed magnifications or phase-sensitive sums are not considered.
8. **No priority claim.** No literature-priority or priority audit is claimed.

---

## 8. Relation to archived and accepted work

- **Input, not claimed new:** the \(d\)-dimensional fractional point-lens model, the Riesz-kernel order barrier \(0<s<d\) with logarithmic endpoint, the exact deflection, the two image equations (1.3)–(1.4), the Jacobian magnification formulas (1.5), and the near-caustic and far-source point-source asymptotics are all taken from the accepted report [iii/m5] (`results/fractional_general_relativity_findings_iii/swarm_smy55p1ko_m5/report.md`). The \(d=2\) special cases go back to the archived report `smy3iinmw/m1` and to [ii/m8].
- **Open points addressed:** [iii/m5] explicitly lists as scope limitations "Point sources only. Smooth extended sources can modify finite-offset and exterior behavior..." and "Asymptotic magnification only..." (items 3–4 of its §6). The present report gives an exact extended-source theorem (uniform centered ball in every dimension, plus the transport identity for every radial profile), its complete small/large-radius asymptotics, and the global sign threshold \(s=1\). The archived multi-plane report [iv/m7] lists "extended/non-singular sources" and "magnification sums" among its non-analyzed items; this report settles the one-plane centered radial subcase only.
- **Not re-proved:** the archived sphere and lensing results are used as stated inputs; only the extended-source transport identity, ball formula, asymptotics, explicit radius bound, and global sign theorems are new here.
- **Provenance and file separation:** see `sources.md`.

---

## 9. Quick reference of the main formulas

\[
p=d+1-s,\qquad q=p+1=d+2-s,
\]
\[
Y-Y^{-p}=R,\qquad X^{-p}-X=R,
\]
\[
\mathcal M_{d,s}(R)=\frac{Y^d-X^d}{R^d},
\qquad
\mathcal M_{2,2}(R)=\sqrt{1+\frac4{R^2}},
\]
\[
\mathcal M_{d,s}(R)
=\frac{2d}{p+1}R^{-(d-1)}
\left[1+\frac{(d+p-2)(d+2p-1)}{6(p+1)^2}R^2+O(R^4)\right]
\quad(R\downarrow0),
\]
\[
\mathcal M_{d,s}(R)
=1+dR^{-(p+1)}-R^{-d(1+1/p)}
 +O(R^{-2p-2})+O(R^{-d(1+1/p)-1})
\quad(R\to\infty),
\]
\[
s\ge1\ \Longrightarrow\ \mathcal M_{d,s}(R)>1\ \forall R>0,
\qquad
0<s<1\ \Longrightarrow\ \mathcal M_{d,s}(R)<1\ \text{for all }R\ge R_0 .
\]
