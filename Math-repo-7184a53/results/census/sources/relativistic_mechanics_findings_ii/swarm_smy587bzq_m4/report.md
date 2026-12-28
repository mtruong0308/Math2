# Preferred-frame obstruction for nonlinear time-fractional wave equations: principal-symbol no-go and sharp order-2 characterization

**Member m4**, swarm `smy587bzq`, direction **d4**.

This report is self-contained. All definitions and proofs of the new statements are included below; the archived inputs are separated from the new material in `sources.md`. No literature-priority claim is made.

---

## 0. Summary

The archived Part VIII report proved that the *linear* time-fractional wave operator
$D_t^\gamma-\Delta$ ($0<\gamma<2$, $\gamma\ne2$) is not Lorentz invariant, and its list of open problems (item 4) asked whether an analogous no-go holds at the principal-symbol level for **nonlinear** time-fractional wave equations. This report settles that question for semilinear first-order nonlinearities and, for non-integer orders, for quasilinear second-order nonlinearities.

**Main results.**

1. **Linearized principal-symbol no-go (Theorem 2.1).** Let $d\ge1$, $\gamma\in(0,2)\setminus\{2\}$, and let $N\in C^\infty(\mathbb R^{d+2};\mathbb R)$. Define on smooth bounded functions
   $$F_\gamma(u)=D_t^\gamma u-\Delta u-N(u,\partial_0u,\partial_1u,\dots,\partial_du),$$
   where $D_t^\gamma$ is the translation-invariant Weyl–Marchaud time-fractional derivative with symbol $(-ik_0)^\gamma$ (principal branch: $(-ik_0)^\gamma=|k_0|^\gamma e^{-i\pi\gamma\operatorname{sgn}(k_0)/2}$). Then $F_\gamma$ is **not** Poincaré-equivariant for any choice of $N$. Equivalently, the linearization of the equation at any constant background $u\equiv c$ has a symbol that is not constant on the Lorentz orbits, with the explicit quantitative lower bound
   $$\operatorname{Re}\big[\sigma_c(k^{(2)})-\sigma_c(k^{(1)})\big]\ \ge\ s^2-s^\gamma\ >0 \qquad(s>1), \tag{0.1}$$
   for $k^{(1)}=(r,0,\dots,0)$ and $k^{(2)}=(\sqrt{r^2+s^2},s,0,\dots,0)$ on the same orbit $k^2=r^2$, $k_0>0$; here
   $$\sigma_c(k)=(-ik_0)^\gamma+|\vec k|^2-N_u(c,0)+iN_{p_0}(c,0)k_0-i\sum_{j=1}^d N_{p_j}(c,0)k_j,\qquad p=(\partial_0u,\dots,\partial_du). \tag{0.2}$$
2. **Every nontrivial boost obstructed, with an explicit threshold (Corollary 2.3).** For any boost of rapidity $\theta\ne0$ in the $x^1$ direction and $k=(r,0,\dots,0)$,
   $$\operatorname{Re}\big[\sigma_c(\Lambda_\theta k)-\sigma_c(k)\big]
   =(\sinh\theta)^2 r^2+\cos\!\Big(\frac{\pi\gamma}{2}\Big)\big((\cosh\theta)^\gamma-1\big)r^\gamma . \tag{0.3}$$
   For $\gamma\in(1,2)$ this is positive for all
   $r>r_*(\theta,\gamma):=\Big(\frac{|\cos(\pi\gamma/2)|\,((\cosh\theta)^\gamma-1)}{(\sinh\theta)^2}\Big)^{1/(2-\gamma)}$;
   for $\gamma\in(0,1]$ it is positive for every $r>0$. Thus the equivariance defect is explicitly visible at arbitrarily large frequency for every nonzero boost. Moreover, even covariance up to a nonzero constant scalar factor is impossible (Remark 2.4).
3. **Quasilinear extension for non-integer orders (Theorem 3.1).** For $\gamma\in(0,2)\setminus\{1,2\}$ and every $N\in C^\infty$ of $(u,\partial u,\partial^2u)$, the operator
   $$F(u)=D_t^\gamma u-\Delta u-N(u,\partial u,\partial^2u)$$
   is not Poincaré-equivariant. The proof uses the imaginary part of the linearized symbol, which is unbounded along a Lorentz orbit.
4. **Sharpness at order $\gamma=2$ (Theorem 3.2).** For $\gamma=2$, the first-order semilinear operator
   $$F(u)=\Box u-N(u,\partial u),\qquad \Box=\partial_0^2-\Delta,$$
   is Poincaré-equivariant **if and only if** $N(u,\Lambda p)=N(u,p)$ for all $u\in\mathbb R$, all covectors $p$, and all $\Lambda\in SO^+(1,d)$. In particular, standard nonlinear wave equations such as $\Box u=\lambda u^3$ or $\Box u=\lambda u(\partial_\mu u\,\partial^\mu u)$ are covariant.
5. **Fractional order is not itself the obstruction (Proposition 3.4).** A Poincaré-equivariant nonlinear equation with a fractional principal operator does exist: for a Lorentz-invariant spectral multiplier $P_\alpha$ with symbol $f(k^2)$ (for example a branch of $(m^2+k^2)^\alpha$), the semilinear equation
   $P_\alpha u-\lambda u^3=0$ is Poincaré-equivariant. The obstruction is specifically the **time-directed** fractional derivative, not fractional order as such.
6. **Deterministic verification (`verify.py`, `verify_output.txt`).** All symbol identities, the orbit-pair inequality (0.1), the boost formula (0.3) and its threshold, the quasilinear imaginary-part test, the $\gamma=2$ characterization, the fractional-$\Box$ invariance, and an explicit Gaussian commutator norm are checked deterministically (5,256 individual checks; output ends in `ALL CHECKS PASSED`).

---

## 1. Setting and definitions

### 1.1 Spacetime, Fourier convention, Lorentz orbits

Let $d\ge1$ and $M=\mathbb R^{1,d}$ with coordinates $x=(x^0,x^1,\dots,x^d)$, $x^0=t$ (units $c=1$), and Minkowski metric $\eta=\operatorname{diag}(1,-1,\dots,-1)$. For covectors $k=(k_0,\vec k)$,
$$k\cdot x=k_0x^0-\sum_{j=1}^d k_jx^j,\qquad k^2=k_0^2-|\vec k|^2.$$
The Fourier transform and its inverse are
$$\widehat f(k)=\int_{\mathbb R^{1+d}}e^{ik\cdot x}f(x)\,dx,\qquad
f(x)=\frac{1}{(2\pi)^{d+1}}\int_{\mathbb R^{1+d}}e^{-ik\cdot x}\widehat f(k)\,dk.$$
Then $\partial_0\mapsto -ik_0$, $\partial_j\mapsto ik_j$ ($1\le j\le d$), $\Delta\mapsto-|\vec k|^2$, and $\Box=\partial_0^2-\Delta\mapsto-k^2$ (archived m4 §1.1).

The proper orthochronous Lorentz group $SO^+(1,d)$ acts on covectors by the standard covector representation; its orbits on the open set
$T_+=\{k\in\mathbb R^{1,d}:k^2>0,\ k_0>0\}$ are exactly the level sets $T_{+,r}:=\{k:k^2=r^2,\ k_0>0\}$, $r>0$ (archived Lemma 2.1(1); explicitly, for $d=1$ take $\cosh\theta=k_0/r$, $\sinh\theta=k_1/r$; for $d\ge2$, rotate so that $\vec k=(|\vec k|,0,\dots,0)$ and take $\cosh\theta=k_0/r$, $\sinh\theta=|\vec k|/r$; in both cases the boost sends $k$ to $(r,0,\dots,0)$). In particular, for every $r>0$, $s\ge0$ the two covectors
$$k^{(1)}(r)=(r,0,\dots,0),\qquad k^{(2)}(r,s)=\big(\sqrt{r^2+s^2},s,0,\dots,0\big) \tag{1.1}$$
belong to the same Lorentz orbit, because both satisfy $k^2=r^2$ and $k_0>0$.

### 1.2 The Weyl–Marchaud time-fractional derivative

For $\gamma\in(0,2)$, let $D_t^\gamma$ be the translation-invariant Fourier multiplier defined on the Schwartz space $\mathcal S(\mathbb R^{1+d})$ by
$$\widehat{D_t^\gamma f}(k)=(-ik_0)^\gamma\,\widehat f(k), \tag{1.2}$$
where $(-ik_0)^\gamma=\exp(\gamma\log(-ik_0))$ is the principal branch, with $\log$ cut along the non-positive real axis. For real $k_0$,
$$(-ik_0)^\gamma=|k_0|^\gamma e^{-i\pi\gamma\operatorname{sgn}(k_0)/2}, \tag{1.3}$$
which is continuous at $k_0=0$ (value $0$ for $\gamma>0$). The operator is real: $\overline{(-ik_0)^\gamma}=(ik_0)^\gamma$. It is translation invariant in space and time, and rotation invariant in the spatial variables.

For $\gamma\in(0,1)$, (1.2) is the Marchaud derivative
$D_t^\gamma f(t)=\frac{1}{\Gamma(-\gamma)}\int_0^\infty(f(t-s)-f(t))s^{-1-\gamma}\,ds$ (archived §2.3). For $\gamma\in(1,2)$, the same multiplier is represented on $C^2$ functions with bounded first and second derivatives by the finite-part Marchaud formula
$$D_t^\gamma f(t)=\frac{1}{\Gamma(-\gamma)}\int_0^\infty\big(f(t-s)-f(t)+s f'(t)\big)\,s^{-1-\gamma}\,ds. \tag{1.4}$$
Indeed, the integrand is $O(s^{1-\gamma})$ at $s\downarrow0$ (integrable since $\gamma<2$) and the large-$s$ part is integrable since $\gamma>1$. To check the symbol of (1.4), apply it to $e^{-i\omega t}$ and put $I(\omega)=\int_0^\infty(e^{i\omega s}-1-i\omega s)s^{-1-\gamma}\,ds$; then $I(0)=I'(0)=0$ and $I''(\omega)=-\int_0^\infty s^{1-\gamma}e^{i\omega s}\,ds=-\Gamma(2-\gamma)(-i\omega)^{\gamma-2}$, while $\frac{d^2}{d\omega^2}[\Gamma(-\gamma)(-i\omega)^\gamma]=-\gamma(\gamma-1)\Gamma(-\gamma)(-i\omega)^{\gamma-2}=-\Gamma(2-\gamma)(-i\omega)^{\gamma-2}$ (using $\Gamma(2-\gamma)=\gamma(\gamma-1)\Gamma(-\gamma)$). Hence $I(\omega)=\Gamma(-\gamma)(-i\omega)^\gamma$, i.e. (1.4) has symbol $(-ik_0)^\gamma$. For $\gamma=1$, (1.2) is $\partial_0$; for $\gamma=2$ it is $\partial_0^2$. We have $D_t^\gamma(\text{constant})=0$ for every $\gamma>0$, since the Fourier transform of a constant is supported at $k=0$ and $(-ik_0)^\gamma$ vanishes there.

Let $\mathcal B$ be the Fréchet space of $C^\infty(\mathbb R^{1+d})$ functions whose derivatives of every order are bounded, with the usual seminorms $\|f\|_{m}=\sup_{|\alpha|\le m}\|\partial^\alpha f\|_\infty$. The operators $U_{\Lambda,a}$ below preserve $\mathcal B$; constants belong to $\mathcal B$; $D_t^\gamma$ maps $\mathcal B$ into $\mathcal B$ by (1.4) (or its standard $\gamma\in(0,1)$ analogue), and differentiation commutes with $D_t^\gamma$, so all derivatives remain bounded; and if $N$ is smooth, the map $u\mapsto N(u,\partial u)$ or $N(u,\partial u,\partial^2u)$ maps $\mathcal B$ into $\mathcal B$ by the chain rule.

### 1.3 Poincaré action and operator equivariance

For $(\Lambda,a)\in P_+^\uparrow=\mathbb R^{1+d}\rtimes SO^+(1,d)$ define
$$(U_{\Lambda,a}f)(x):=f\big(\Lambda^{-1}(x-a)\big). \tag{1.5}$$
This is a continuous representation on $\mathcal B$ (and on $\mathcal S$). A (possibly nonlinear) operator $F$ on $\mathcal B$ (or on $C^\infty$ in the local case $\gamma=2$) is **Poincaré-equivariant** if
$$F(U_{\Lambda,a}u)=U_{\Lambda,a}F(u)\qquad\text{for all }u,\ (\Lambda,a)\in P_+^\uparrow. \tag{1.6}$$
For an autonomous constant-coefficient operator of the form considered here, translations act trivially on the operator; (1.6) reduces to Lorentz equivariance.

**Remark 1.1 (on the notion of covariance).** Equation (1.6) is the standard naturality/covariance of a scalar equation with no external fields or density weight: the Lorentz-transformed equation is the same equation applied to the transformed field. It is satisfied by $\Box u=N(u,\partial u)$ when $N$ is a Lorentz scalar (Theorem 3.2) and by $P_\alpha u=\lambda u^3$ when $P_\alpha$ has symbol $f(k^2)$ (Proposition 3.4). It is stronger than mere invariance of the solution set; the latter is discussed in §4 (scope).

---

## 2. Principal-symbol no-go for first-order semilinear equations

### 2.1 Linearization of an equivariant operator at a constant background

**Lemma 2.1 (linearization lemma).** Let $F:\mathcal B\to\mathcal B$ be $C^1$ and Poincaré-equivariant in the sense of (1.6). Let $c\in\mathbb R$ be a constant and let $L_c:=DF(c):\mathcal B\to\mathcal B$ be the Fréchet derivative at $c$. Then $L_c$ is a translation-invariant constant-coefficient Fourier multiplier and
$$L_c\,U_{\Lambda,a}=U_{\Lambda,a}\,L_c\qquad\text{for all }(\Lambda,a)\in P_+^\uparrow. \tag{2.1}$$

*Proof.* Since constants are fixed by $U_{\Lambda,a}$, for $u=c+\varepsilon v$ we have $U_{\Lambda,a}u=c+\varepsilon U_{\Lambda,a}v$. By (1.6),
$$F(c+\varepsilon U_{\Lambda,a}v)=F(U_{\Lambda,a}(c+\varepsilon v))=U_{\Lambda,a}F(c+\varepsilon v).$$
Differentiating at $\varepsilon=0$ and using linearity/continuity of $U_{\Lambda,a}$ gives
$$DF(c)[U_{\Lambda,a}v]=U_{\Lambda,a}DF(c)[v].$$
The operator $DF(c)$ is determined by the constant-coefficient linear part and the Taylor expansion of $N$ at the constant jet $(c,0)$; hence it is a translation-invariant Fourier multiplier as stated. $\square$

### 2.2 Symbol of the linearization

For
$$F_\gamma(u)=D_t^\gamma u-\Delta u-N(u,\partial_0u,\dots,\partial_du) \tag{2.2}$$
with $N\in C^\infty(\mathbb R^{d+2};\mathbb R)$, write
$$m_c:=N_u(c,0,\dots,0)\in\mathbb R,\qquad b_\mu^{(c)}:=N_{p_\mu}(c,0,\dots,0)\in\mathbb R\quad(0\le\mu\le d),$$
where $p_\mu=\partial_\mu u$. Expanding at $c+\varepsilon v$:
$$F_\gamma(c+\varepsilon v)=\varepsilon\big[D_t^\gamma v-\Delta v-m_c v-\sum_{\mu=0}^d b_\mu^{(c)}\partial_\mu v\big]+O(\varepsilon^2). \tag{2.3}$$
Hence $L_c=DF_\gamma(c)$ has Fourier multiplier
$$\sigma_c(k)=(-ik_0)^\gamma+|\vec k|^2-m_c+ib_0^{(c)}k_0-i\sum_{j=1}^d b_j^{(c)}k_j, \tag{2.4}$$
because $\partial_0\mapsto-ik_0$ and $\partial_j\mapsto ik_j$ ($j\ge1$) under the Fourier convention of §1.1. Note that the terms $ib_0^{(c)}k_0-i\sum_{j\ge1}b_j^{(c)}k_j$ are purely imaginary for real $k$, while $m_c$ is real.

**Lemma 2.2 (explicit orbit separation).** Let $\gamma\in(0,2)$, $r>0$, $s>1$, $m_c\in\mathbb R$, $b_\mu^{(c)}\in\mathbb R$, and let $k^{(1)},k^{(2)}$ be as in (1.1). Then
$$\operatorname{Re}\big[\sigma_c(k^{(2)})-\sigma_c(k^{(1)})\big]
=s^2+\cos\!\Big(\frac{\pi\gamma}{2}\Big)\Big[(r^2+s^2)^{\gamma/2}-r^\gamma\Big]
\ \ge\ s^2-s^\gamma>0. \tag{2.5}$$
In particular $\sigma_c(k^{(1)})\ne\sigma_c(k^{(2)})$ and $\sigma_c$ is not constant on the Lorentz orbit $T_{+,r}$.

*Proof.* For real $k_0>0$, (1.3) gives $\operatorname{Re}(-ik_0)^\gamma=k_0^\gamma\cos(\pi\gamma/2)$. The real parts of $m_c$ and of $ib_0^{(c)}k_0-i\sum_{j\ge1}b_j^{(c)}k_j$ vanish; the spatial term contributes $|\vec k^{(2)}|^2-|\vec k^{(1)}|^2=s^2$. This gives the equality in (2.5). Since $0<\gamma/2<1$ and $x\mapsto x^{\gamma/2}$ is subadditive on $[0,\infty)$,
$$(r^2+s^2)^{\gamma/2}\le r^\gamma+s^\gamma,$$
so the bracket is at most $s^\gamma$. Since $|\cos(\pi\gamma/2)|\le1$,
$$s^2+\cos\!\Big(\frac{\pi\gamma}{2}\Big)\Big[(r^2+s^2)^{\gamma/2}-r^\gamma\Big]\ge s^2-s^\gamma.$$
Finally $s^2>s^\gamma$ for $s>1$ because $\gamma<2$. $\square$

### 2.3 Main theorem

**Theorem 2.1 (principal-symbol no-go for first-order semilinear time-fractional waves).** Let $d\ge1$, $\gamma\in(0,2)\setminus\{2\}$, and let $N\in C^\infty(\mathbb R^{d+2};\mathbb R)$. Then the operator $F_\gamma$ of (2.2) is not Poincaré-equivariant on $\mathcal B$. More precisely, for every $c\in\mathbb R$, the linearization $DF_\gamma(c)$ fails to commute with some boost; indeed its symbol satisfies (2.5) and therefore is not constant on any orbit $T_{+,r}$.

*Proof.* Suppose for contradiction that $F_\gamma$ is Poincaré-equivariant. Fix any $c\in\mathbb R$ and apply Lemma 2.1: $L_c=DF_\gamma(c)$ satisfies $L_cU_\Lambda=U_\Lambda L_c$ for every $\Lambda\in SO^+(1,d)$. On Fourier side (archived §1.1 and Lemma 2.2),
$$\widehat{L_cU_\Lambda U_\Lambda^{-1}f}(k)=\sigma_c(\Lambda^{-1}k)\widehat f(k).$$
Since $L_c=U_\Lambda L_cU_\Lambda^{-1}$ on $\mathcal S$ and $\sigma_c$ is continuous on $\mathbb R^{1+d}$, we get
$$\sigma_c(\Lambda^{-1}k)=\sigma_c(k)\qquad\text{for all }k\in\mathbb R^{1+d},\ \Lambda\in SO^+(1,d). \tag{2.6}$$
(Equivalently test on Gaussians with Fourier transform supported in a small ball around $k$.) Thus $\sigma_c$ is constant on every Lorentz orbit. But for any $r>0$ and $s>1$, the covectors $k^{(1)},k^{(2)}$ of (1.1) lie on the same orbit $T_{+,r}$ by archived Lemma 2.1(1), while Lemma 2.2 gives $\sigma_c(k^{(2)})\ne\sigma_c(k^{(1)})$. Contradiction. $\square$

**Remark 2.2 (linear case).** For $N=0$ this recovers the archived Theorem 4.2 (the linear operator $D_t^\gamma-\Delta$ is not Lorentz invariant). The new content here is the linearization reduction from a general first-order nonlinearity to the linear symbol, the explicit orbit-pair bound (2.5), the boost threshold below, the quasilinear extension, and the sharp $\gamma=2$ characterization. Note also that $c$ is arbitrary: the obstruction is present at *every* constant background, whether or not $u\equiv c$ solves the nonlinear equation. Explicitly, if $v\in\mathcal S$ has Fourier transform supported in a small ball on which $\sigma_c(\Lambda^{-1}k)-\sigma_c(k)\ne0$, then
$$F_\gamma(U_\Lambda(c+\varepsilon v))-U_\Lambda F_\gamma(c+\varepsilon v)=\varepsilon\,(L_cU_\Lambda-U_\Lambda L_c)v+O(\varepsilon^2)\ne0$$
for all sufficiently small $\varepsilon\ne0$, so the equivariance identity fails on an explicit smooth test field.

### 2.4 Every nontrivial boost is obstructed, with an explicit threshold

**Corollary 2.3 (boost defect).** Let $d\ge1$, $\gamma\in(0,2)\setminus\{2\}$, $c\in\mathbb R$ and let $\Lambda_\theta$ be a boost of rapidity $\theta\ne0$ in the $x^1$ direction (archived conventions: $x^0{}'=x^0\cosh\theta-x^1\sinh\theta$, $x^1{}'=x^1\cosh\theta-x^0\sinh\theta$). For $k=(r,0,\dots,0)$ ($r>0$),
$$\operatorname{Re}\big[\sigma_c(\Lambda_\theta k)-\sigma_c(k)\big]
=(\sinh\theta)^2r^2+\cos\!\Big(\frac{\pi\gamma}{2}\Big)\big((\cosh\theta)^\gamma-1\big)r^\gamma. \tag{2.7}$$
Consequently:
1. If $\gamma\in(0,1]$, then $\cos(\pi\gamma/2)\ge0$ and the real part is at least $(\sinh\theta)^2r^2>0$ for every $r>0$.
2. If $\gamma\in(1,2)$, then $\cos(\pi\gamma/2)<0$ and the real part is positive for every
   $$r>r_*(\theta,\gamma):=\left(\frac{|\cos(\pi\gamma/2)|\,\big((\cosh\theta)^\gamma-1\big)}{(\sinh\theta)^2}\right)^{1/(2-\gamma)}. \tag{2.8}$$
In particular, for every nontrivial boost there are arbitrarily large real covectors at which the linearized symbol, hence the equivariance identity, fails.

*Proof.* Under the boost, the transformed covector has $k_0'=(\cosh\theta)r$ and $(k_1')^2=(\sinh\theta)^2r^2$ (the sign of $k_1'$ does not affect the real part). Substituting into (2.4) and taking the real part gives (2.7). The sign statements follow from $\cos(\pi\gamma/2)>0$ for $\gamma\in(0,1)$, $=0$ for $\gamma=1$, and $<0$ for $\gamma\in(1,2)$. In case 2, (2.7) is positive iff
$(\sinh\theta)^2r^2>|\cos(\pi\gamma/2)|((\cosh\theta)^\gamma-1)r^\gamma$, which is (2.8). $\square$

**Remark 2.4 (covariance up to a nonzero constant factor).** Suppose one weakens equivariance to
$L_cU_\Lambda=\mu_\Lambda U_\Lambda L_c$ with constants $\mu_\Lambda\in\mathbb C\setminus\{0\}$ (an equation determined up to a nonzero scalar). Then (2.6) is replaced by $\sigma_c(\Lambda^{-1}k)=\mu_\Lambda\sigma_c(k)$. For $k=(r,0,\dots,0)$ and the boost above, as $r\to\infty$,
$|\sigma_c(\Lambda_\theta k)|\sim(\sinh\theta)^2r^2$, whereas
$|\sigma_c(k)|=O(r^{\max(\gamma,1)})$ (it is $\sim r^\gamma$ if $\gamma>1$ and $O(r)$ if $\gamma<1$; in all cases $\max(\gamma,1)<2$). Hence
$|\sigma_c(\Lambda_\theta k)|/|\sigma_c(k)|\to\infty$, which cannot equal a finite nonzero constant $\mu_{\Lambda_\theta}$. Thus even this weaker linear notion is impossible for $\gamma\in(0,2)\setminus\{2\}$. The same argument applies to covariance of $F_\gamma$ up to a nowhere-zero scalar functional at a constant solution $F_\gamma(c)=0$. $\square$

---

## 3. Extensions, sharpness at order two, and covariant fractional contrast

### 3.1 Quasilinear second-order nonlinearities for non-integer orders

**Theorem 3.1 (quasilinear extension).** Let $d\ge1$, $\gamma\in(0,2)\setminus\{1,2\}$, and let $N=N(u,\partial u,\partial^2u)$ be a $C^\infty$ real-valued function of $u$ and all derivatives up to order two. Then
$$F(u)=D_t^\gamma u-\Delta u-N(u,\partial u,\partial^2u) \tag{3.1}$$
is not Poincaré-equivariant on $\mathcal B$.

*Proof.* Assume $F$ is Poincaré-equivariant. Fix $c\in\mathbb R$ and apply Lemma 2.1 to $L_c=DF(c)$. Expanding $N$ at the constant jet $(c,0,0)$ gives
$$L_cv=D_t^\gamma v-\Delta v-N_u(c,0,0)v-\sum_{\mu=0}^d N_\mu(c,0,0)\partial_\mu v-\sum_{\mu,\nu=0}^d N_{\mu\nu}(c,0,0)\partial_\mu\partial_\nu v. \tag{3.2}$$
Its Fourier symbol is
$$\sigma_c(k)=(-ik_0)^\gamma+N_{00}k_0^2-2\sum_{j=1}^d N_{0j}k_0k_j+\sum_{j,l=1}^d N_{jl}k_jk_l+|\vec k|^2+iN_0k_0-i\sum_{j=1}^d N_jk_j-N_u. \tag{3.3}$$
Here $N_u,N_\mu,N_{\mu\nu}\in\mathbb R$ are evaluated at $(c,0,0)$ (the cross terms use $N_{\mu\nu}=N_{\nu\mu}$); the second-derivative terms form a real quadratic form in real $k$ and $|\vec k|^2$ is real, so for real $k$ with $k_0>0$,
$$\operatorname{Im}\sigma_c(k)=-k_0^\gamma\sin\!\Big(\frac{\pi\gamma}{2}\Big)+N_0k_0-\sum_{j=1}^d N_jk_j. \tag{3.4}$$
Consider the same Lorentz orbit $k^2=r^2$, $k_0>0$, $r>0$, parametrised by
$k(\tau)=(\tau,\sqrt{\tau^2-r^2},0,\dots,0)$, $\tau>r$. Then
$$\operatorname{Im}\sigma_c(k(\tau))=-\tau^\gamma\sin\!\Big(\frac{\pi\gamma}{2}\Big)+N_0\tau-N_1\sqrt{\tau^2-r^2}. \tag{3.5}$$
We show this is unbounded as $\tau\to+\infty$ for $\gamma\in(0,1)\cup(1,2)$:
- If $\gamma\in(1,2)$, then $\sin(\pi\gamma/2)>0$ and $\tau^\gamma$ dominates $\tau$ and $\sqrt{\tau^2-r^2}\sim\tau$, so (3.5) tends to $-\infty$.
- If $\gamma\in(0,1)$, then $\sin(\pi\gamma/2)>0$. If $N_0-N_1\ne0$, the linear term dominates and (3.5) is unbounded; if $N_0-N_1=0$, then $N_0\tau-N_1\sqrt{\tau^2-r^2}=N_0(\tau-\sqrt{\tau^2-r^2})\to0$, while $-\tau^\gamma\sin(\pi\gamma/2)\to-\infty$.

Thus $\operatorname{Im}\sigma_c$ is not constant on the orbit. On the other hand, Lemma 2.1 and Fourier multipliers would force $\sigma_c$ (hence its imaginary part) to be constant on every Lorentz orbit, as in the proof of Theorem 2.1. Contradiction. $\square$

**Remark 3.1a.** The exclusion $\gamma=1$ is necessary for this quasilinear statement. At order one, first- and second-derivative terms can combine to cancel the principal symbol: for example, with $N(u,\partial u,\partial^2u)=\partial_0u-\Delta u+mu$, the operator $F(u)=\partial_0u-\Delta u-N=-mu$ is a Lorentz-invariant algebraic operator (and adding an invariant nonlinear term still gives an equivariant quasilinear operator of the form (3.1)). The fractional orders $\gamma\in(0,2)\setminus\{1,2\}$ are the ones covered.

### 3.2 Order two: sharp characterization

**Theorem 3.2 (order-two characterization).** Let $d\ge1$, $\Box=\partial_0^2-\Delta$, and let $N\in C^\infty(\mathbb R^{1+d+1};\mathbb R)$ depend on $u$ and the gradient tuple $\nabla u=(\partial_0u,\dots,\partial_du)$. Let $R(\Lambda)$ denote the Lorentz action induced on gradient tuples by $U_\Lambda$ (the standard covector action; for a boost it sends $q$ to $((\Lambda^{-1})^Tq)$ in coordinate components). The first-order semilinear operator
$$F(u)=\Box u-N(u,\partial_0u,\dots,\partial_du) \tag{3.6}$$
is Poincaré-equivariant on $C^\infty(\mathbb R^{1+d})$ if and only if
$$N(u,R(\Lambda)q)=N(u,q)\qquad\text{for all }u\in\mathbb R,\ q\in\mathbb R^{1+d},\ \Lambda\in SO^+(1,d). \tag{3.7}$$

*Proof.*
($\Leftarrow$) $\Box$ commutes with $U_{\Lambda,a}$ (the d'Alembertian is Lorentz invariant and translation invariant). For $U_\Lambda$ (translations are identical since $N$ is autonomous), the chain rule gives $\nabla(U_\Lambda u)(x)=R(\Lambda)\nabla u(\Lambda^{-1}x)$. Thus (3.7) gives
$N(U_\Lambda u,\nabla(U_\Lambda u))=U_\Lambda N(u,\nabla u)$, and therefore
$F(U_\Lambda u)=U_\Lambda F(u)$. Hence $F$ is Poincaré-equivariant.

($\Rightarrow$) Fix $u_0\in\mathbb R$ and a gradient tuple $q_0\in\mathbb R^{1+d}$. Choose the affine function $u(x)=u_0+p\cdot x$ whose gradient tuple is $q_0$ (writing the pairing as $p\cdot x=p_0x^0-\sum_{j\ge1}p_jx^j$, the gradient tuple of $u$ is $(p_0,-p_1,\dots,-p_d)$, so every $q_0$ is obtained). Then $\Box u=0$, $\nabla u=q_0$, and $U_{\Lambda,a}u$ is affine with gradient tuple $R(\Lambda)q_0$ and value at $x$ equal to $u_0+p\cdot\Lambda^{-1}(x-a)$. As $x$ varies over an open set, this scalar value ranges over an interval (if $q_0\ne0$; the case $q_0=0$ follows by continuity from $q_0\to0$). Hence
$$F(u)(x)=-N(u(x),q_0),\qquad F(U_{\Lambda,a}u)(x)=-N(u(x),R(\Lambda)q_0).$$
Equivariance $F(U_{\Lambda,a}u)=U_{\Lambda,a}F(u)$ gives $N(u(x),R(\Lambda)q_0)=N(u(x),q_0)$. Varying $x$ and $q_0$ and renaming $u$ yields (3.7). $\square$

**Corollary 3.3 (examples).** The equations $\Box u=\lambda u^3$ ($\lambda\in\mathbb R$) and $\Box u=\lambda u(\partial_\mu u\,\partial^\mu u)$ are Poincaré-equivariant: in both cases $N$ depends on $p=\nabla u$ only through the Lorentz scalar $p^2=p_0^2-\sum_{j\ge1}p_j^2$ (and on the scalar $u$), hence satisfies (3.7). By contrast, $\Box u=\lambda u\,\partial_0u$ is not Poincaré-equivariant: $N(u,p)=\lambda u p_0$ does not satisfy (3.7). $\square$

### 3.3 Fractional order without a preferred frame: Lorentz-covariant fractional $\Box$ nonlinearities

**Proposition 3.4 (fractional nonlinear covariance).** Let $\alpha>0$ and $m>0$. Let $f_\alpha(s)$ be any branch of $(m^2+s)^\alpha$ as a function of the single Lorentz scalar $s=k^2$ (for instance the principal branch with cut where $m^2+s\in(-\infty,0]$), and define the translation-invariant Fourier multiplier $P_\alpha$ by
$$\widehat{P_\alpha u}(k)=f_\alpha(k^2)\,\widehat u(k),\qquad u\in\mathcal S(\mathbb R^{1+d}). \tag{3.8}$$
Then $P_\alpha$ is Lorentz invariant: $P_\alpha U_\Lambda=U_\Lambda P_\alpha$. Consequently, for any polynomial $G$ with real coefficients,
$$F_\alpha(u):=P_\alpha u-G(u) \tag{3.9}$$
is Poincaré-equivariant. In particular $P_\alpha u-\lambda u^3$ is a Poincaré-equivariant nonlinear equation with a fractional-order nonlocal principal operator.

*Proof.* Since $(\Lambda k)^2=k^2$, the symbol $f_\alpha(k^2)$ is constant on every Lorentz orbit; hence $P_\alpha U_\Lambda=U_\Lambda P_\alpha$ by the Fourier multiplier test (archived Lemma 2.2). Pointwise composition $u\mapsto G(u)$ commutes with $U_\Lambda$ because $U_\Lambda$ is an algebra homomorphism. Thus $F_\alpha(U_\Lambda u)=P_\alpha U_\Lambda u-G(U_\Lambda u)=U_\Lambda P_\alpha u-U_\Lambda G(u)=U_\Lambda F_\alpha(u)$, and translations are immediate. $\square$

**Remark 3.5.** Proposition 3.4 shows that the no-go of Theorem 2.1 is not a no-go against fractional order. What fails is a **time-directed** fractional derivative: its symbol $(-ik_0)^\gamma$ depends on $k_0$ separately from $k^2$ and is not constant on Lorentz orbits. The covariant alternative is a function of $\Box$ (i.e. of $k^2$), whose nonlocality is Lorentz-covariant but does not single out a time direction. This is consistent with the archived Theorem 2.3(6) classification of homogeneous Lorentz-invariant multipliers.

---

## 4. Relation to archived work and scope

### 4.1 Relation to archived results

- The archived m4 report (`smy3daw2a/m4/report.md`) defines the Weyl–Marchaud operator $D_t^\gamma$ (§1.2(d)), the Fourier/Lorentz conventions (§1.1), the Lorentz orbit structure (Lemma 2.1) and the Fourier multiplier invariance test (Lemma 2.2). It proves the linear preferred-direction no-go (Theorem 2.3) and the non-invariance of the linear time-fractional wave equation $D_t^\gamma u=\Delta u$ (Theorem 4.2), together with its dispersion/scaling analysis (Theorems 4.1–4.3).
- Its §8 open item 4 states: "For nonlinear time-fractional wave equations (semilinear, blow-up, shocks) the dispersion and scaling analysis of Section 4 is only the linearisation. ... a Lorentz-invariance no-go analogous to Theorem 2.3 should persist at the level of the principal symbol but is not proved here." The volume `results/relativistic_mechanics_findings.tex`, Part VIII "What remains open", item 4 repeats this question.
- The present report answers exactly that principal-symbol question for first-order semilinear equations (Theorem 2.1), for quasilinear second-order nonlinearities at non-integer orders (Theorem 3.1), gives the explicit orbit-pair and boost thresholds (Lemma 2.2, Corollary 2.3), and characterizes the sharp order-two case (Theorem 3.2). It does not re-prove archived spectral, dispersion, scaling or subordination results; the linear case is cited as archived and is only the $N=0$ specialization of Theorem 2.1.
- Caputo and Riemann–Liouville coordinate-time derivatives on a half-space fail already at the level of time translations and boosts (archived Corollary 3.2 and Proposition 3.3). The present theorem concerns the translation-invariant Weyl–Marchaud derivative, which is the strongest candidate for a Poincaré-covariant time-fractional principal part; Caputo/RL are therefore excluded a fortiori.

### 4.2 What is proved and what is not

**Proved.**
- Lemma 2.1: linearization at a constant background of a Poincaré-equivariant operator is Poincaré-equivariant (a rigorous chain-rule identity on $\mathcal B$).
- Theorem 2.1 and Lemma 2.2: for every first-order smooth $N$ and every constant background $c$, the linearized symbol is not orbit-constant, with the explicit bound (2.5); hence no Poincaré-equivariant first-order semilinear time-fractional wave operator exists for $\gamma\in(0,2)\setminus\{2\}$.
- Corollary 2.3: every nontrivial boost is obstructed, with the explicit large-frequency threshold (2.8).
- Theorem 3.1: quasilinear second-order nonlinearities do not help for $\gamma\in(0,2)\setminus\{1,2\}$.
- Theorem 3.2: at $\gamma=2$, equivariance is equivalent to Lorentz invariance of the nonlinearity in the gradient slot; standard semilinear wave equations are examples.
- Proposition 3.4: fractional-order Lorentz-covariant nonlinear equations exist when the fractional operator is a function of $\Box$.

**Not claimed / limitations.**
- We prove no-go for **operator equivariance** (1.6), the standard natural covariance of a scalar equation. We do not classify equations whose *solution set* is Lorentz invariant while the operator is not equivariant. For linear constant-coefficient equations the characteristic-set obstruction (archived Theorem 4.2) already applies; for nonlinear equations mere zero-set invariance is a different, weaker problem and is left open. Remark 2.4 handles the natural intermediate notion of covariance up to a nonzero scalar factor at a constant solution.
- We do not treat existence, blow-up, shocks, global regularity, or initial-value well-posedness of the nonlinear equations; the result is purely a principal-symbol/equivariance obstruction. The open problem's semilinear blow-up and shock questions remain separate.
- We restrict to flat Minkowski spacetime, scalar fields, and (for Theorem 3.1) nonlinearities of order at most two. Curved spacetimes, systems of fields, gauge structure, higher-order/$\gamma>2$ operators and variable-order laws are outside the scope.
- For $\gamma\in(0,1)$ the time-fractional operator is a diffusion-type nonlocal operator; the theorem still applies at the symbol level. For $\gamma=2$ no-go fails precisely because the symbol becomes the Lorentz invariant $-k^2$, as expected.
- The positive fractional example Proposition 3.4 uses a branch of $(m^2+k^2)^\alpha$; no new spectral/positivity/Källén–Lehmann properties of that operator are claimed here (those belong to Part I directions).
- No literature-priority claim is made.

---

## 5. Verification

`verify.py` (saved output `verify_output.txt`) performs deterministic checks using `mpmath` at 60 decimal digits (and one deterministic numpy grid integral):

1. principal-branch identity $(-ik_0)^\gamma=k_0^\gamma e^{-i\pi\gamma/2}$ for $k_0>0$ over a grid of $\gamma\in(0,2)$;
2. the exact orbit-pair real-part formula and the bound (2.5) over grids of $\gamma,r,s,m_c,b_\mu$ (smallest numerical value of $\operatorname{Re}\Delta\sigma-(s^2-s^\gamma)$ on the grid: $0.02495858\ldots>0$);
3. at $\gamma=2$, orbit constancy of the mass symbol when $b=0$ and its failure when $b\ne0$;
4. the boost formula (2.7) and the threshold (2.8), including positive sign for $r=2r_*$ and negative sign for $r=r_*/2$ in the case $\gamma\in(1,2)$;
5. the quasilinear imaginary-part formula (3.5) and its non-constancy on an orbit for $\gamma\in(0,1)\cup(1,2)$;
6. Lorentz invariance of the Klein–Gordon symbol $-k_0^2+|\vec k|^2+m^2$ and of fractional symbols $f(k^2)$ under boosts;
7. the $\gamma=2$ characterization (3.7) for $N(u,p)=u^3+0.7u(p_0^2-p_1^2)$ versus the non-invariant $N(u,p)=u p_0$;
8. an explicit numerical boost-defect example ($\gamma=3/2$, $\theta=1$, $r=10$, $m_c=0.7$, $b=(0.3,-0.4)$): $\operatorname{Re}[\sigma_c(\Lambda k)-\sigma_c(k)]=117.608908273339\ldots>0$;
9. a deterministic $601\times601$ Fourier-grid integral showing that the commutator $[L_c,U_{\Lambda_\theta}]$ is nonzero on the Schwartz Gaussian $\widehat f(k)=e^{-(k_0^2+k_1^2)/2}$ (weighted $L^2$ norm squared $\approx12.55366$).

The script exits with status 0 and prints `ALL CHECKS PASSED` (5,256 individual assertions).

---

*End of report.*
