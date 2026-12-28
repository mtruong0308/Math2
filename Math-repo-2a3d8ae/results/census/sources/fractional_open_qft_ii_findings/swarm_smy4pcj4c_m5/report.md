# Reflection positivity forbids homogeneous marginal cubic anisotropy in fractional scalar covariances for $0<s<1$, with a sharp order-$2$ exception

**Member:** `m5` (direction `d2`, swarm `smy4pcj4c`)  
**Deliverables:** `report.md`, `verify.py`, `verify_output.txt`, `sources.md`.

---

## Abstract

We study the interplay of coordinate-reflection positivity, $B_3$ symmetry and homogeneous anisotropic kinetic symbols in three dimensions. The family
$$
K_{s,\alpha}(p):=|p|^{2s}\Bigl(1+\alpha h_4(\hat p)\Bigr),\qquad
h_4(\hat p)=\sum_{i=1}^3\hat p_i^4-\frac35,\qquad \hat p=\frac p{|p|},
\tag{0.1}
$$
is the marginal nonlocal anisotropic covariance family introduced in prior work (`smy4nezdq/m8`); it is $B_3$-invariant and strictly positive precisely for $-\frac52<\alpha<\frac{15}{4}$. Its covariance is $C_{s,\alpha}=\mathcal F^{-1}(1/K_{s,\alpha})$.

The exact results are:

1. **Gaussian reflection-positivity criterion (Proposition 1.1).** For a translation-invariant real Gaussian generalized field in $\mathbb R^3$, reflection positivity in the plane $x_1=0$ is equivalent, for almost every transverse momentum $k=(p_2,p_3)$, to the function $z\mapsto \widehat C(\sqrt z,k)$ being a Stieltjes function on $\mathbb C\setminus(-\infty,0]$ (equivalently, $t\mapsto C(t,k)$ is completely monotone on $(0,\infty)$).

2. **Main no-go for $0<s<1$ (Theorem 3.1).** For every $0<s<1$ and every $\alpha$ in the positivity interval $(-\frac52,\frac{15}{4})$,
   $$
   C_{s,\alpha}\text{ is reflection positive in }x_1=0
   \quad\Longleftrightarrow\quad \alpha=0.
   $$
   The obstruction is the fractional branch point at the complex null cone: for $\alpha>0$ the denominator acquires non-real poles, while for $\alpha<0$ the boundary value on the branch cut has the wrong imaginary sign.

3. **Sharp discontinuity at $s=1$ (Theorem 4.1).** At $s=1$,
   $$
   C_{1,\alpha}\text{ is reflection positive in }x_1=0
   \quad\Longleftrightarrow\quad -\frac52<\alpha\le 0.
   $$
   For $\alpha<0$ the rational Stieltjes representation has two negative poles with strictly positive residues. In particular, $\alpha=-1$ gives an explicit $B_3$-invariant, homogeneous-degree-$2$, coordinate-reflection-positive Gaussian generalized field that is **not $O(3)$-invariant**. Thus even reflection positivity plus homogeneous scaling does not force $O(3)$ at the local exponent $s=1$.

4. **Massive approximation corollary (Corollary 5.1).** For $0<s<1$ and $\alpha\ne0$ (and for $s=1,\alpha>0$), adding any sufficiently small positive mass $m^2$ cannot restore coordinate reflection positivity of the Gaussian covariance $(K_{s,\alpha}+m^2)^{-1}$. This follows from weak continuity of reflection positivity and the $m\downarrow0$ limit.

The result rules out a reflection-positive **homogeneous marginal anisotropic Gaussian fixed point** with $h_4$ kinetic deformation for every $0<s<1$, sharpening the prior observation that $K_{\rho,\alpha}$ is allowed by $B_3$ and positivity alone. It does **not** prove or disprove $O(3)$ invariance of the interacting DGR accumulation points: for instance, non-homogeneous covariances can be reflection positive and anisotropic, and a non-Gaussian interacting limit is not determined by its quadratic symbol. The scope and remaining gap are stated in Section 6.

---

## 0. Setting, prior results, and what is new

Let $B_3\subset O(3)$ be the group of signed permutation matrices and
$$
h_4(\hat p):=\sum_{i=1}^3\hat p_i^4-\frac35
=2\Bigl(\frac15e_1^2-e_2\Bigr)/e_1^2
\quad (e_1=|\hat p|^2,\ e_2=\sum_{i<j}\hat p_i^2\hat p_j^2).
$$
The function $h_4$ is spherical harmonic of degree $4$, $B_3$-invariant and not $O(3)$-invariant; it was used in `smy4920nh/m3`, `smy4nezdq/m3` and `smy4nezdq/m8`.

Prior accepted facts used here without reproof:

- the DGR lattice fractional $\Phi^4_3$ measure is $B_3$- and translation-invariant and reflection positive in every coordinate hyperplane for $3/4<s\le1$ (`smy4920nh/m3`, `smy4nezdq/m3`);
- the isotropic Gaussian covariance $(|p|^{2s}+m^2)^{-1}$ is reflection positive in every coordinate direction iff $0<s\le1$ (`smy45encj/m1,m8`);
- the marginal family $K_{\rho,\alpha}=|p|^\rho(1+\alpha h_4(\hat p))$ is allowed by $B_3$ symmetry and positivity for $|\alpha|<\frac52$ (a non-sharp sufficient bound used there); the DGR symbol has no $\rho=2s$ anisotropic term at tree level or one loop, while higher-loop generation remained open (`smy4nezdq/m8`);
- $K_{s,\alpha}$ with a positive scalar multiple is the inverse covariance of a centered translation-invariant generalized Gaussian field when $K_{s,\alpha}>0$; its reflection positivity was not previously checked.

Here we determine the exact positivity interval, classify reflection positivity of $C_{s,\alpha}$ in the whole fractional range and at the endpoint $s=1$, and derive the consequences for small-mass and marginal Gaussian approximations.

### 0.1 Exact positivity range of $K_{s,\alpha}$

On the unit sphere put $x_i=\hat p_i^2\ge0$, so $x_1+x_2+x_3=1$. Then
$$
h_4=\sum_{i=1}^3x_i^2-\frac35.
$$
The convex function $\sum x_i^2$ has maximum $1$ at the coordinate vertices and minimum $\frac13$ at $(1/3,1/3,1/3)$. Consequently
$$
-\frac4{15}\le h_4(\hat p)\le\frac25.
\tag{0.2}
$$
Thus $1+\alpha h_4(\hat p)>0$ for every $\hat p\in S^2$ if and only if
$$
1-\frac4{15}\alpha>0\quad\text{and}\quad 1+\frac25\alpha>0,
$$
i.e.
$$
\boxed{-\frac52<\alpha<\frac{15}{4}.}
\tag{0.3}
$$
At the endpoints $K_{s,\alpha}$ vanishes along the diagonal or coordinate axis respectively and is not an elliptic symbol. (Prior work used the weaker symmetric bound $|\alpha|<\frac52$.)

---

## 1. Reflection positivity and the Stieltjes criterion

For a translation-invariant even covariance distribution $C$ on $\mathbb R^3$, write coordinates as $x=(x_1,x_\perp)$ with $x_\perp=(x_2,x_3)$, and let $\theta(x_1,x_\perp)=(-x_1,x_\perp)$. The reflection-positive bilinear form in the $x_1$-hyperplane is
$$
\mathcal Q_C(f):=\iint_{\mathbb R^3\times\mathbb R^3}
f(x)\,C(x-\theta y)\,f(y)\,dx\,dy,
\qquad f\in C_c^\infty(\{x_1>0\}\times\mathbb R^2).
\tag{1.1}
$$
For a centered Gaussian generalized field with covariance $C$, reflection positivity in $x_1=0$ is exactly $\mathcal Q_C(f)\ge0$ for every real $f$ of this form.

For fixed transverse momentum $k=(p_2,p_3)$, set
$$
g_{C,k}(t):=\frac1{(2\pi)^3}\int_{\mathbb R} e^{ip_1 t}\,\widehat C(p_1,k)\,dp_1
\qquad(t>0),
\tag{1.2}
$$
in the distributional sense (it is a smooth function in the cases below). Also set
$$
F_{C,k}(z):=\widehat C(\sqrt z,k),\qquad z\in\mathbb C\setminus(-\infty,0],
\tag{1.3}
$$
whenever the right side admits an even analytic continuation; for our symbols it does.

### Proposition 1.1 (Gaussian coordinate-reflection-positivity criterion)

Let $C$ be the covariance of a centered translation-invariant real Gaussian generalized field on $\mathcal S'(\mathbb R^3)$, with $\widehat C$ even in $p_1$ and such that for $k\ne0$ the function $g_{C,k}(t)$ is continuous for $t>0$ and locally integrable near $t=0$, and $\widehat C(\cdot,k)$ is an ordinary function. Then the following are equivalent:

1. $\mathcal Q_C(f)\ge0$ for every real $f\in C_c^\infty(\{x_1>0\}\times\mathbb R^2)$;
2. for almost every $k\in\mathbb R^2$, the Hankel kernels
   $g_{C,k}(t_i+t_j)_{1\le i,j\le N}$ are positive semidefinite for all finite $t_i\ge0$;
3. for almost every $k$, $g_{C,k}$ is completely monotone on $(0,\infty)$, hence
   $$
   g_{C,k}(t)=\int_{[0,\infty)}e^{-\lambda t}\,\nu_k(d\lambda)
   \qquad(t>0)
   \tag{1.4}
   $$
   for a positive locally finite measure $\nu_k$;
4. for almost every $k\ne0$, $F_{C,k}(z)$ is a Stieltjes function with a positive measure supported on $(0,\infty)$:
   $$
   F_{C,k}(z)=\int_{(0,\infty)}\frac{\mu_k(d\lambda)}{z+\lambda}
   \qquad(\operatorname{Im}z>0,\ \text{or }z>0)
   \tag{1.5}
   $$
   with the inverse Fourier integral convergent (in particular for finite or sufficiently decaying positive mixtures). Consequently $F_{C,k}$ is analytic on $\mathbb C\setminus(-\infty,0]$ and satisfies
   $$
   \operatorname{Im}F_{C,k}(z)\le0\qquad(\operatorname{Im}z>0).
   \tag{1.6}
   $$

#### Proof

Take the partial Fourier transform of (1.1) in $x_\perp$ and in the half-line variables. Writing $\widehat f(t,k)$ for the Fourier transform of $f$ in $x_\perp$ at fixed $t=x_1>0$, Plancherel gives
$$
\mathcal Q_C(f)
=\int_{\mathbb R^2}\frac{dk}{(2\pi)^2}
\int_0^\infty\!\!\int_0^\infty
\overline{\widehat f(t,k)}\,\widehat f(s,k)\,
g_{C,k}(t+s)\,dt\,ds.
\tag{1.7}
$$
For real $f$, $\widehat f(-k)=\overline{\widehat f(k)}$; using complex-valued test functions and doubling by symmetry gives the same condition. Since $f$ is arbitrary in $C_c^\infty((0,\infty)\times\mathbb R^2)$, nonnegativity of (1.7) for all $f$ is equivalent to positive semidefiniteness of the Hankel kernel $g_{C,k}(t+s)$ for almost every $k$.

The equivalence of (2) and (3) is the classical Bernstein–Widder theorem: a continuous function on $(0,\infty)$ is completely monotone iff the Hankel matrices $(g(t_i+t_j))$ are positive semidefinite for every finite choice of points iff it is the Laplace transform of a positive measure. This proves (2)$\Leftrightarrow$(3).

If (1.4) holds, then, using evenness $\widehat C(p_1,k)=\widehat C(-p_1,k)$ and Fourier inversion on $\mathbb R$,
$$
\widehat C(p_1,k)
=2\int_0^\infty\cos(p_1t)\,g_{C,k}(t)\,dt
=\int_{(0,\infty)}\frac{2\lambda}{p_1^2+\lambda^2}\,\nu_k(d\lambda)
\tag{1.8}
$$
for $k\ne0$, where the atom of $\nu_k$ at $\lambda=0$ (which would produce a $\delta(p_1)$ contribution and hence not an ordinary function $\widehat C(\cdot,k)$) is absent. With $z=p_1^2$ and pushing forward $\lambda\mapsto\lambda^2$ via
$\mu_k(d\lambda):=2\sqrt\lambda\,\nu_k(d\sqrt\lambda)$ (supported on $(0,\infty)$), (1.8) becomes (1.5) with $\mu_k\ge0$. In particular (1.5) implies (1.6) because $\operatorname{Im}1/(z+\lambda)<0$ for $\operatorname{Im}z>0$.

Conversely, if $F_{C,k}$ has the representation (1.5) with support in $(0,\infty)$, its inverse one-dimensional Fourier transform in $p_1$ is the positive mixture
$$
g_{C,k}(t)=\int_{(0,\infty)}\frac{e^{-\sqrt\lambda\,t}}{2\sqrt\lambda}\,\mu_k(d\lambda)
\qquad(t>0)
\tag{1.9}
$$
whenever the integral is finite (as it is for all finite positive combinations and for the integral (3.1) below), so $g_{C,k}$ is completely monotone and the Hankel forms are positive. $\square$

**Remark 1.2.** We only derive in the main theorem the two immediate necessary conditions of (1.5): analyticity in the upper half-plane and the sign inequality (1.6) on the boundary. For the positive sufficiency at $s=1$ we explicitly construct the positive measure $\mu_k$.

---

## 2. Partial Fourier representation of the anisotropic covariance

Fix $0<s\le1$ and $\alpha\in(-5/2,15/4)$. Let $K_{s,\alpha}$ be as in (0.1), and let $C_{s,\alpha}$ be the tempered distribution with Fourier transform
$$
\widehat C_{s,\alpha}(p)=\frac1{K_{s,\alpha}(p)}.
\tag{2.1}
$$
It is positive definite because $K_{s,\alpha}>0$.

Fix $k=(p_2,p_3)\ne(0,0)$ and write
$$
r^2:=p_2^2+p_3^2>0,\qquad
a_4:=p_2^4+p_3^4,\qquad
\eta:=\frac{a_4}{r^4}\in\Bigl[\frac12,1\Bigr].
\tag{2.2}
$$
Set $z:=p_1^2$ and $q^2:=z+r^2=|p|^2$. For real $p$, $q^2>0$ and
$$
h_4(\hat p)=\frac{p_1^4+p_2^4+p_3^4}{(p_1^2+r^2)^2}-\frac35
=\frac{z^2+a_4}{(z+r^2)^2}-\frac35.
\tag{2.3}
$$
Define
$$
c:=1-\frac{3\alpha}{5},\qquad
N_\alpha(z):=c(z+r^2)^2+\alpha(z^2+a_4).
\tag{2.4}
$$
Then
$$
K_{s,\alpha}(p)
=(z+r^2)^s\left(1-\frac{3\alpha}{5}
+\alpha\frac{z^2+a_4}{(z+r^2)^2}\right)
=(z+r^2)^{s-2}N_\alpha(z),
\tag{2.5}
$$
and hence
$$
F_k(z)=F_{C_{s,\alpha},k}(z)=\widehat C_{s,\alpha}(\sqrt z,k)
=
\begin{cases}
\dfrac{(z+r^2)^{2-s}}{N_\alpha(z)},&0<s<1,\\[1.2ex]
\dfrac{z+r^2}{N_\alpha(z)},&s=1.
\end{cases}
\tag{2.6}
$$
Here $(z+r^2)^{2-s}$ is the principal branch on $\mathbb C\setminus(-\infty,-r^2]$; for $z>0$ it is positive.

Rescaling $z=r^2w$ gives
$$
N_\alpha(z)=r^4Q_{\alpha,\eta}(w),
\quad
Q_{\alpha,\eta}(w)=Aw^2+2cw+C,
\tag{2.7}
$$
where
$$
A=1+\frac{2\alpha}{5},\qquad
c=1-\frac{3\alpha}{5},\qquad
C=1+\alpha\Bigl(\eta-\frac35\Bigr).
\tag{2.8}
$$
Two exact identities are used repeatedly:
$$
\frac14\operatorname{disc}_w Q_{\alpha,\eta}
=c^2-AC
=\alpha\left[-(1+\eta)+\frac{\alpha}{5}(3-2\eta)\right],
\tag{2.9}
$$
and
$$
N_\alpha(-r^2)=\alpha\,(r^4+a_4)=\alpha r^4(1+\eta).
\tag{2.10}
$$

Both identities are checked symbolically in `verify.py`.

---

## 3. Main no-go theorem for fractional order $0<s<1$

### Theorem 3.1

Let $0<s<1$ and $-\frac52<\alpha<\frac{15}{4}$. Then the following are equivalent:

1. the Gaussian covariance $C_{s,\alpha}=\mathcal F^{-1}\bigl(|p|^{-2s}(1+\alpha h_4(\hat p))^{-1}\bigr)$ is reflection positive in the coordinate hyperplane $x_1=0$;
2. $\alpha=0$.

If $\alpha\ne0$, reflection positivity already fails in the single hyperplane $x_1=0$ (and hence in all three by $B_3$ symmetry).

#### Proof

**Sufficiency of $\alpha=0$.** When $\alpha=0$, $K_{s,0}(p)=|p|^{2s}$ and, for fixed $k$ with $r=|k|$,
$$
F_k(z)=(z+r^2)^{-s}.
$$
For $0<s<1$, the classical Stieltjes representation
$$
(z+r^2)^{-s}
=\frac{\sin(\pi s)}{\pi}\int_{r^2}^{\infty}
\frac{(\lambda-r^2)^{-s}}{z+\lambda}\,d\lambda
\tag{3.1}
$$
holds for $\operatorname{Im}z>0$ (and $z>0$): substitute $t=\lambda-r^2$ and use
$\int_0^\infty t^{-s}(u+t)^{-1}dt=u^{-s}\pi/\sin(\pi s)$ with $u=z+r^2$. The measure $( \lambda-r^2)^{-s}d\lambda$ is positive. By Proposition 1.1, $C_{s,0}$ is reflection positive; this also agrees with the known isotropic fractional threshold $0<s\le1$.

**Failure for $\alpha>0$.** Assume $0<\alpha<\frac{15}{4}$ and fix any $k\ne0$. We show that the discriminant (2.9) is strictly negative. Since $\eta\in[1/2,1]$ and $3-2\eta>0$,
$$
\alpha(1+\eta)-\alpha^2\frac{3-2\eta}{5}
>\alpha\left[(1+\eta)-\frac{15}{4}\frac{3-2\eta}{5}\right]
=\alpha\cdot\frac54(2\eta-1)\ge0,
\tag{3.2}
$$
where the strict inequality uses $\alpha<\frac{15}{4}$ (at the endpoint $\eta=\frac12$ equality can occur). Therefore
$c^2-AC<0$. Thus $Q_{\alpha,\eta}$ has a pair of non-real conjugate zeros, so $N_\alpha$ has a zero $z_0\in\mathbb C\setminus\mathbb R$.

At such $z_0$, $z_0\ne-r^2$ because $N_\alpha(-r^2)=\alpha r^4(1+\eta)>0$, and the numerator $(z+r^2)^{2-s}$ is finite and non-zero. Hence $F_k$ has a pole at $z_0$ or at $\bar z_0$ in the upper half-plane. A Stieltjes function is analytic on $\mathbb C\setminus(-\infty,0]$ and in particular in the upper half-plane, so $F_k$ cannot have the representation (1.5). By Proposition 1.1, reflection positivity fails.

**Failure for $\alpha<0$.** Assume $-\frac52<\alpha<0$. By (2.10),
$$
N_\alpha(-r^2)=\alpha r^4(1+\eta)<0.
$$
By continuity, there is an interval $(-r^2-\delta,-r^2)$ on which $N_\alpha(x)<0$ for real $x$. Let $z$ approach a point $x$ of this interval from the upper half-plane, $\operatorname{Im}z\downarrow0$. Then
$q^2=z+r^2$ approaches a negative real number from above, so with the principal branch,
$$
(z+r^2)^{2-s}\ \longrightarrow\ |x+r^2|^{2-s}e^{i\pi(2-s)}
=|x+r^2|^{2-s}e^{-i\pi s}.
\tag{3.3}
$$
Therefore
$$
\operatorname{Im}(z+r^2)^{2-s}
\longrightarrow
-|x+r^2|^{2-s}\sin(\pi s)<0
\qquad(0<s<1).
\tag{3.4}
$$
Since $N_\alpha(x)<0$, the quotient (2.6) has boundary value with
$$
\lim_{\varepsilon\downarrow0}\operatorname{Im}F_k(x+i\varepsilon)
=
\frac{-|x+r^2|^{2-s}\sin(\pi s)}{\,N_\alpha(x)\,}>0,
\tag{3.5}
$$
contradicting the necessary Stieltjes inequality (1.6). Hence reflection positivity fails.

This proves the theorem. $\square$

**Remark 3.2.** The proof is independent of the lower DGR threshold $s>3/4$; it applies to every $0<s<1$. The two signs of $\alpha$ fail for different analytic reasons: non-real poles for $\alpha>0$, and the wrong sign of the fractional discontinuity across the null-cone branch cut for $\alpha<0$.

---

## 4. The endpoint $s=1$: a sharp one-sided reflection-positive cone

At $s=1$ the branch exponent $2-s=1$ disappears, and the obstruction mechanism changes. The exact classification is the following.

### Theorem 4.1

Let $s=1$ and $-\frac52<\alpha<\frac{15}{4}$. Then the covariance
$C_{1,\alpha}=\mathcal F^{-1}\bigl(|p|^{-2}(1+\alpha h_4(\hat p))^{-1}\bigr)$ is reflection positive in $x_1=0$ if and only if
$$
-\frac52<\alpha\le 0.
\tag{4.1}
$$
By $B_3$ symmetry, the same holds for reflection positivity in each coordinate hyperplane.

#### Proof

The case $\alpha=0$ is the local free covariance $1/(z+r^2)$, which is a Stieltjes atom at $\lambda=r^2$.

**Case $\alpha>0$.** The discriminant argument of Theorem 3.1 gives $c^2-AC<0$, hence non-real poles of
$$
F_k(z)=\frac{z+r^2}{N_\alpha(z)}
$$
in the upper half-plane. Therefore $F_k$ is not Stieltjes and reflection positivity fails.

**Case $-\frac52<\alpha<0$.** Write $\alpha=-a$ with $0<a<\frac52$. Then
$$
A=1-\frac{2a}{5}>0,\qquad
c=1+\frac{3a}{5}>0,\qquad
C=1+a\Bigl(\frac35-\eta\Bigr)>0.
$$
Indeed $\eta\le1$ gives $C\ge1-\frac{2a}{5}=A>0$. Moreover (2.9) becomes
$$
c^2-AC=a\left[(1+\eta)+\frac{a}{5}(3-2\eta)\right]>0.
\tag{4.2}
$$
Thus $Q_{\alpha,\eta}(w)=Aw^2+2cw+C$ has two distinct real roots $w_1<w_2$. Their sum and product are
$$
w_1+w_2=-\frac{2c}{A}<0,\qquad
w_1w_2=\frac{C}{A}>0,
$$
so both are strictly negative. At $w=-1$,
$$
Q_{\alpha,\eta}(-1)=A-2c+C
=\alpha(1+\eta)=-a(1+\eta)<0.
\tag{4.3}
$$
Because $A>0$, $Q$ is negative precisely between its two roots, so
$$
w_1<-1<w_2<0.
\tag{4.4}
$$
Now write $z_j:=r^2w_j<0$ for the two roots of $N_\alpha$. Since $F_k(z)=(z+r^2)/N_\alpha(z)$ is a rational function with simple poles at $z_1,z_2$ and tends to $0$ at infinity (numerator degree $1$, denominator degree $2$), partial fractions give
$$
F_k(z)=\sum_{j=1}^2\frac{R_j}{z-z_j},
\qquad
R_j=\frac{z_j+r^2}{N_\alpha'(z_j)}
=\frac{w_j+1}{Q_{\alpha,\eta}'(w_j)}.
\tag{4.5}
$$
Here $Q'(w_1)<0$, $Q'(w_2)>0$. By (4.4), $w_1+1<0$ and $w_2+1>0$; hence
$$
R_1>0,\qquad R_2>0.
\tag{4.6}
$$
Therefore
$$
F_k(z)=\frac{R_1}{z- z_1}+\frac{R_2}{z-z_2}
=\frac{R_1}{z+|z_1|}+\frac{R_2}{z+|z_2|},
\tag{4.7}
$$
with $R_j>0$ and $|z_j|>0$. This is the Stieltjes representation (1.5) with positive atoms at $\lambda=|z_j|$.

For $k=0$ (a single transverse momentum of measure zero, excluded by the a.e.-$k$ criterion), $K_{1,\alpha}(p_1,0)=p_1^2(1+2\alpha/5)$; it does not enter the reflection-positivity integral (1.7).

Proposition 1.1 now gives reflection positivity in $x_1=0$. Since $h_4$ is invariant under coordinate permutations, the same calculation proves reflection positivity in $x_2=0$ and $x_3=0$. $\square$

### Corollary 4.2 (explicit homogeneous anisotropic reflection-positive Gaussian at $s=1$)

Take $s=1,\alpha=-1$. Then $1+\alpha h_4=1-h_4$ lies between $\frac35$ and $\frac{19}{15}$, so $K_{1,-1}$ is strictly positive and
$$
C_{1,-1}\text{ is reflection positive in all three coordinate hyperplanes.}
$$
It is $B_3$-invariant, translation-invariant and homogeneous of degree $2$, but it is not $O(3)$-invariant because
$$
K_{1,-1}(1,0,0)=\frac35\ne\frac{19}{15}
=K_{1,-1}\Bigl(\frac1{\sqrt3},\frac1{\sqrt3},\frac1{\sqrt3}\Bigr).
\tag{4.8}
$$
Equivalently,
$$
h_4(1,0,0)=\frac25,\qquad
h_4\Bigl(\frac1{\sqrt3},\frac1{\sqrt3},\frac1{\sqrt3}\Bigr)=-\frac4{15}.
\tag{4.9}
$$
This is a continuum homogeneous anisotropic reflection-positive Gaussian covariance; it is distinct from the product-exponential anisotropic Gaussian covariance of prior work (`smy4920nh/m3`), whose symbol is rational and not homogeneous of the fractional power type.

**Remark 4.3 (discontinuity in $s$).** Combining Theorems 3.1 and 4.1: for every $0<s<1$, reflection positivity selects the single point $\alpha=0$; at $s=1$ it selects the whole half-interval $(-5/2,0]$. The reason is transparent from (3.4): the sign-violating boundary imaginary part is proportional to $\sin(\pi s)$ and the nonzero branch coefficient; it disappears at $s=1$, where the function becomes rational. Any arbitrarily small nonlocality $s<1$ destroys reflection positivity for every $\alpha\ne0$ in this family.

---

## 5. Massive approximations and consequences for marginal Gaussian fixed points

For $m>0$ consider the massive symbol
$$
K_{s,\alpha,m}(p):=K_{s,\alpha}(p)+m^2,
\qquad
\widehat C_{s,\alpha,m}(p):=\frac1{K_{s,\alpha,m}(p)}.
\tag{5.1}
$$
It is strictly positive whenever $K_{s,\alpha}>0$.

### Corollary 5.1 (no small-mass repair)

1. If $0<s<1$ and $\alpha\ne0$, or if $s=1$ and $\alpha>0$, then there exists $m_0>0$ such that
   $$
   C_{s,\alpha,m}\text{ is not reflection positive in }x_1=0
   \quad\text{for every }0<m<m_0.
   \tag{5.2}
   $$
2. Consequently, no sequence $m_n\downarrow0$ of such massive Gaussian covariances can be reflection positive and converge to $C_{s,\alpha}$.

#### Proof

Assume by contradiction that there is a sequence $m_n\downarrow0$ with $C_{s,\alpha,m_n}$ reflection positive. For every real $f\in C_c^\infty(\{x_1>0\}\times\mathbb R^2)$,
$$
\mathcal Q_{C_{s,\alpha,m_n}}(f)\ge0.
\tag{5.3}
$$
Because $K_{s,\alpha}(p)\ge c_\alpha |p|^{2s}$ for some $c_\alpha>0$ and $2s<3$ in the fractional case (and similarly for the local case with the origin handled separately), dominated convergence gives
$$
K_{s,\alpha,m_n}(p)^{-1}\longrightarrow K_{s,\alpha}(p)^{-1}
\quad\text{in }\mathcal S'(\mathbb R^3).
$$
Thus $\mathcal Q_{C_{s,\alpha,m_n}}(f)\to\mathcal Q_{C_{s,\alpha}}(f)$ for each fixed Schwartz $f$, so $\mathcal Q_{C_{s,\alpha}}(f)\ge0$ for all $f$. This says $C_{s,\alpha}$ is reflection positive, contradicting Theorem 3.1 (or Theorem 4.1 in the $\alpha>0$ case). The negation of “there is a sequence $m_n\downarrow0$” yields (5.2). $\square$

### Corollary 5.2 (obstruction to homogeneous marginal anisotropic Gaussian fixed points)

In the DGR window $0<s<1$ (in particular $3/4<s<1$), there is no reflection-positive homogeneous Gaussian covariance with inverse symbol $K_{s,\alpha}$ for $\alpha\ne0$. Equivalently, any reflection-positive homogeneous scaling Gaussian field of inverse degree $2s<2$ whose angular dependence is of the form $1+\alpha h_4$ must have $\alpha=0$ and hence be $O(3)$-invariant.

This sharpens the prior algebraic observation (`smy4nezdq/m8`) that $K_{\rho,\alpha}$ is affine-permitted by $B_3$ symmetry and positivity: reflection positivity is the extra selection rule that kills the marginal $h_4$ deformation for every genuine fractional exponent $s<1$.

---

## 6. Relation to DGR and precise scope

1. **What this does rule out.** It rules out a reflection-positive scale-homogeneous Gaussian fixed point whose inverse covariance is the marginal symbol $K_{s,\alpha}=|p|^{2s}(1+\alpha h_4)$ with $\alpha\ne0$ and $s<1$, and also rules out small-mass regularizations of that covariance. In an RG interpretation, if an anisotropic marginal kinetic coupling $\alpha$ were to approach a nonzero constant in a Gaussian scaling limit, the resulting covariance could not be reflection positive. Thus orientational universality at a Gaussian fixed point cannot rely on a one-sided or stable marginal anisotropic fixed point in the family considered; the only allowed homogeneous fixed point in that family for $s<1$ is $\alpha=0$.

2. **What this does not rule out.**
   - It does not rule out a reflection-positive **non-Gaussian** interacting limit with anisotropic higher cumulants; the covariance alone does not determine the measure.
   - It does not rule out reflection positivity of non-homogeneous anisotropic covariances. Prior examples include the product-exponential covariance $\prod_{j=1}^3e^{-m|x_j|}$ (whose symbol is rational and not homogeneous), and the finite-lattice DGR covariance whose leading lattice anisotropy is the higher-weight symbol $|p|^{2s+2}h_4$ with weight $-2$ (`smy4nezdq/m8`).
   - It does not prove that the DGR accumulation points are $O(3)$-invariant. The DGR lattice measures have non-marginal anisotropy of order $\varepsilon^2$ and are reflection positive because of the lattice cutoff; whether the interacting continuum limit eliminates all anisotropic channels remains open.

3. **Role of the $s=1$ endpoint.** Corollary 4.2 shows that coordinate reflection positivity plus $B_3$ symmetry plus homogeneous degree $2$ does not force $O(3)$ even at $s=1$: the half-line $\alpha\in(-5/2,0)$ gives reflection-positive non-$O(3)$ homogeneous Gaussian covariances. Hence an argument proving $O(3)$ invariance must use either the strict fractional form $s<1$, or interaction/non-Gaussianity, or a non-marginal RG condition—not merely positivity and homogeneity.

4. **Open problem left.** The precise question remains whether the DGR quartic interaction and renormalization force the effective marginal anisotropic coefficient to vanish and kill all higher anisotropic cumulants; the present theorem only shows that a homogeneous marginal anisotropic Gaussian sector with $h_4$ deformation is incompatible with reflection positivity when $s<1$.

---

## 7. Explicit algebra and numerical witnesses checked in `verify.py`

The deterministic verification script checks the following exact and numerical points.

1. The extremal bounds
   $h_4\le 2/5$, $h_4\ge -4/15$, hence the positivity interval $(-5/2,15/4)$.

2. The scaled polynomial coefficients (2.8) and the exact discriminant identity (2.9):
   $$
   c^2-AC=\alpha\Bigl[-(1+\eta)+\frac{\alpha}{5}(3-2\eta)\Bigr],
   $$
   and the exact branch value (2.10):
   $$
   N_\alpha(-r^2)=\alpha(r^4+a_4).
   $$

3. At $s=4/5,\alpha=1,k_\perp=(1,0)$ ($\eta=1$), the discriminant is strictly negative and the roots of $N_1$ are a non-real pair. Numerically:
   $$
   N_1(z)=\frac75 z^2+\frac45 z+\frac75,
   \qquad \operatorname{disc}_z=-\frac{36}{5}<0.
   $$

4. At $s=4/5,\alpha=-1,k_\perp=(1,0)$,
   $$
   N_{-1}(z)=\frac35z^2+\frac{16}{5}z+\frac35
   =\frac15(3z^2+16z+3),
   $$
   whose roots are $z_\pm=(-8\pm\sqrt{55})/3<0$, with $N_{-1}(-1)=-2<0$. Evaluating the principal branch $F_k(z)=(z+1)^{6/5}/N_{-1}(z)$ at $z=-1.1+10^{-8}i$ gives $\operatorname{Im}F_k(z)>0$, realizing the sign obstruction (3.5).

5. At $s=1,\alpha=-1$, the roots are $w_1=(-8-\sqrt{55})/3<-1$ and $w_2=(-8+\sqrt{55})/3\in(-1,0)$, and the residues in (4.5) are
   $$
   R_1=\frac56+\frac{5\sqrt{55}}{66}>0,\qquad
   R_2=\frac56-\frac{5\sqrt{55}}{66}>0.
   $$
   Thus $F_k(z)=R_1/(z+|w_1|)+R_2/(z+|w_2|)$ is Stieltjes.

6. At $s=1,\alpha=1,\eta=1$, the roots are non-real
   $w=(-2\pm3 i\sqrt5)/7$ (up to the common factor), confirming failure for $\alpha>0$.

All exact expressions and floating-point evaluations are reproduced in `verify_output.txt`.

---

## References

### Repository inputs (archived, accepted)

- `results/fractional_qft_string_findings/README.md`, archived `swarm_smy45encj_m1` and `m8`: sharp reflection-positivity threshold $0<s\le1$ for isotropic fractional Gaussian covariance; Stieltjes/Källén–Lehmann representation.
- `results/fractional_interacting_qft_findings/README.md`, archived `swarm_smy4920nh_m3`: DGR $B_3$ symmetry, product-Gaussian anisotropic reflection-positive counterexample, finite-torus anisotropy.
- `results/fractional_open_qft_findings/README.md`, archived `swarm_smy4nezdq_m3,m8`: $B_3$ invariant theory, $h_4$, weighted Sobolev norm obstruction, marginal family $K_{\rho,\alpha}$, lattice anisotropy of weight $-2$.

### Primary/standard analysis references

- D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941 (Bernstein–Widder theorem and Stieltjes functions).
- P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the fractional $\Phi^4_3$ model in the full subcritical regime*, arXiv:2303.18112v5, J. Eur. Math. Soc. (2026).

No external novelty claim is made for the standard Stieltjes/Laplace transform criterion itself; the new content is its application yielding Theorems 3.1 and 4.1 and the sharp $s=1$ anisotropic witness.
