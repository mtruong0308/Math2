# Fractional rate-and-state friction: exact spectral boundary and singular order limits

**Member:** m6 (swarm `smy3a7b4s`)  
**Scope:** rate-and-state friction with hereditary memory, axis 4.

## 0. Main results at a glance

We formulate a quasistatic Dieterich–Ruina spring-slider in which the aging/slip state variable is governed by a Caputo fractional derivative of order $\alpha\in(0,1]$, and also by a general Sonine-kernel derivative. For the Caputo aging law we solve the linear stability problem exactly.

Let $a,b>0$ be the direct- and evolution-effect parameters, let $\sigma$ be the effective normal stress, $D_c$ the critical slip distance, and $k$ the spring stiffness. Put
\[
 \varkappa=\frac{kD_c}{\sigma}>0,\qquad
 c_\alpha=\cos\frac{\pi\alpha}{2},\qquad
 s_\alpha=\sin\frac{\pi\alpha}{2}.
\]

1. **Velocity strengthening $b\le a$.** The steady sliding state is spectrally stable for every $\varkappa>0$ and every $\alpha\in(0,1]$.
2. **Velocity weakening $b>a$.** There is a unique positive root $z_\alpha$ of
   \[
   Q_\alpha(z):=a z^2+c_\alpha(2a-b)z+(a-b)=0,
   \qquad
   z_\alpha=\frac{-c_\alpha(2a-b)+\sqrt{c_\alpha^2(2a-b)^2+4a(b-a)}}{2a}.
   \]
   Set
   \[
   y_H(\alpha)=z_\alpha^{1/\alpha},\qquad
   \varkappa_c(\alpha)=\frac{a\,s_\alpha\,z_\alpha^{\,1+1/\alpha}}{1+c_\alpha z_\alpha}.
   \]
   The linearized steady sliding is spectrally stable if and only if
   \[
   \varkappa>\varkappa_c(\alpha).
   \]
   For $0<\varkappa<\varkappa_c(\alpha)$ there are exactly two characteristic roots in the open right half-plane; at $\varkappa=\varkappa_c(\alpha)$ the boundary roots are the simple conjugate pair $\pm i y_H(\alpha)$ and all other roots have negative real part. At the boundary the crossing speed satisfies
   $\Re(\mathrm d\lambda/\mathrm d\varkappa)<0$.
3. **Classical and exact fractional examples.**
   - At $\alpha=1$, $\varkappa_c(1)=b-a$, recovering the classical critical stiffness $k_c=(b-a)\sigma/D_c$.
   - If $b=2a$, then for every $\alpha\in(0,1]$,
     \[
     z_\alpha=1,\quad y_H(\alpha)=1,\quad
     \varkappa_c(\alpha)=a\tan\frac{\pi\alpha}{4}.
     \]
     In particular, at $\alpha=\tfrac12, a=1,b=2$, $\varkappa_c=\sqrt2-1$.
4. **Singular order limit.** If $b>a$,
   \[
   \lim_{\alpha\downarrow0}\varkappa_c(\alpha)=
   \begin{cases}
   0,& a<b\le 2a,\\[2mm]
   +\infty,& b>2a.
   \end{cases}
   \]
   Thus the $\alpha\downarrow0$ limit is not the memoryless limit uniformly in parameters. For $a=1,b=3$, $\varkappa_c(\alpha)$ is below the classical value $2$ near $\alpha=1$ and exceeds $2$ for all sufficiently small $\alpha$, so the dependence on fractional order is non-monotone.
5. **General Sonine memory.** The Caputo calculation extends algebraically to any Sonine pair $(\kappa,k)$: the characteristic function is
   \[
   \mathcal F_K(\lambda;\varkappa)=\frac{\varkappa}{\lambda}+a-\frac{bK(\lambda)}{1+K(\lambda)},
   \qquad K(\lambda)=\widehat{\kappa}(\lambda).
   \]
   The Caputo case is $K(\lambda)=\lambda^{-\alpha}$. For nonnegative integrable Sonine kernels with finite DC gain $A=K(0)$, the small-stiffness instability threshold is $a<bA/(1+A)$, not $a<b$.

All statements are proved below. Sections 1–5 contain the Caputo theorem; Section 6 treats general Sonine memory.

---

## 1. Definitions and preliminaries

### 1.1 Caputo derivative and Laplace transform

For $0<\alpha\le 1$, $T>0$, and $f\in AC[0,T]$, the left Caputo derivative is
\[
 {}^C D_{0+}^{\alpha}f(t)
 =\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,\mathrm ds
 \quad(0<\alpha<1),
 \qquad
 {}^C D_{0+}^{1}f(t)=f'(t).
\tag{1.1}
\]
For functions of exponential order on $[0,\infty)$,
\[
 \mathcal L\{{}^C D_{0+}^{\alpha}f\}(s)
 =s^\alpha \widehat f(s)-s^{\alpha-1}f(0),\qquad \Re s>0,
\tag{1.2}
\]
where $s^\alpha$ is the principal power, $\Log s=\ln|s|+i\arg s$,
$\arg s\in(-\pi,\pi)$, and $s^\alpha=e^{\alpha\Log s}$. We use $\lambda$ for
dimensionless Laplace variables later; the same principal branch and cut
$(-\infty,0]$ apply.

### 1.2 Sonine pairs (used in Section 6)

Following the notation of `results/open_problem_7_2_findings.md`, a pair
$(\kappa,k)$ of locally integrable functions on $(0,\infty)$ is a Sonine pair
(order one, with the convention used there) if
\[
 (\kappa*k)(t)=\int_0^t\kappa(t-s)k(s)\,\mathrm ds=1,\qquad t>0.
\tag{1.3}
\]
The associated general fractional integral and Caputo-type derivative are
\[
 I_\kappa f=\kappa*f,\qquad {}^C D_k f=k*f',
\tag{1.4}
\]
and the fundamental identity $I_\kappa{}^C D_k f=f-f(0)$ holds under the
regularity assumptions recorded in the prior accepted results. For the power
pair
\[
 h_\alpha(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)},\qquad
 h_{1-\alpha}(t)=\frac{t^{-\alpha}}{\Gamma(1-\alpha)},
\tag{1.5}
\]
one has $h_\alpha*h_{1-\alpha}=1$, $I_{h_\alpha}=I_{0+}^{\alpha}$ and
${}^C D_{h_{1-\alpha}}={}^C D_{0+}^{\alpha}$. We use this only to identify the
power-kernel specialization; the exact Caputo proof is self-contained.

### 1.3 Principal-sheet characteristic function

Because the Laplace transform is analytic on the principal cut plane, a
fractional characteristic function is considered on
\[
 \mathbb C_+^{\rm cl}
 =\{\lambda\in\mathbb C:\Re\lambda\ge0\}
\]
with $\lambda$ never on the negative real cut except at the boundary point
$0$, where all powers $\lambda^\alpha$ with $\alpha>0$ tend continuously to
$0$ in sectors $|\arg\lambda|\le \pi/2$.

---

## 2. Fractional Dieterich–Ruina model

### 2.1 Physical equations and steady sliding

Let $u(t)$ be block displacement, $v(t)=\dot u(t)>0$ its slip velocity, and
$\theta(t)>0$ the contact state variable. Let $X(t)$ be load-point
displacement, $k$ the spring stiffness, $\sigma>0$ the effective normal stress,
and $D_c>0$ the critical slip distance. The Dieterich–Ruina friction law is
\[
 \tau_f(t)
 =\sigma\left[\mu_*+a\ln\frac{v(t)}{v_*}+b\ln\frac{v_*\theta(t)}{D_c}\right],
 \qquad a,b>0,
\tag{2.1}
\]
and quasistatic force balance is
\[
 k\bigl(X(t)-u(t)\bigr)=\tau_f(t).
\tag{2.2}
\]
Let $V_0>0$ be the imposed steady load-point velocity and set
\[
 \Theta:=\frac{D_c}{V_0}.
\tag{2.3}
\]
We replace the aging law $\dot\theta=1-v\theta/D_c$ by the dimensionally
consistent Caputo generalized aging law
\[
 {}^C D_{0+}^{\alpha}\theta(t)
 =\Theta^{1-\alpha}\left(1-\frac{v(t)\theta(t)}{D_c}\right),
 \qquad 0<\alpha\le1,
\tag{2.4}
\]
with initial value $\theta(0)=\Theta$ at steady sliding. At $\alpha=1$ this is
the classical aging ODE.

Choose
\[
 X(t)=V_0t+\frac{\tau_{ss}}{k},\qquad
 \tau_{ss}=\sigma\left[\mu_*+(a-b)\ln\frac{V_0}{v_*}\right].
\tag{2.5}
\]
Then
\[
 u_0(t)=V_0t,\qquad v_0=V_0,\qquad \theta_0=\Theta
\tag{2.6}
\]
is an exact steady solution: the spring extension equals the constant
$\tau_{ss}/k$, the friction law gives $\tau_f=\tau_{ss}$, and both sides of
(2.4) vanish because ${}^C D_{0+}^{\alpha}$ annihilates the constant $\Theta$.

### 2.2 Exact dimensionless nonlinear system

Introduce dimensionless time and variables
\[
 \tau=\frac{t}{\Theta},\qquad
 y(\tau)=\frac{\theta(\Theta\tau)}{\Theta}-1,\qquad
 \phi(\tau)=\frac{v(\Theta\tau)}{V_0}-1,\qquad
 q(\tau)=\frac{u(\Theta\tau)-V_0\Theta\tau}{D_c}.
\tag{2.7}
\]
The physical domains are $y>-1$, $\phi>-1$. Since $V_0\Theta=D_c$,
\[
 q'(\tau)=\frac{\mathrm d}{\mathrm d\tau}\frac{u(\Theta\tau)-V_0\Theta\tau}{D_c}
 =\frac{\Theta}{D_c}\bigl(v(\Theta\tau)-V_0\bigr)=\phi(\tau).
\tag{2.8}
\]
For any $f$, the Caputo scaling identity
\[
 {}^C D_{0+}^{\alpha}\bigl[\Theta\, y(t/\Theta)\bigr]
 =\Theta^{1-\alpha}\,{}^C D_{0+,\tau}^{\alpha}y(\tau)
\tag{2.9}
\]
holds because Caputo differentiation annihilates constants. Applying (2.9) to
$\theta=\Theta(1+y)$ and substituting
$v\theta/D_c=(1+\phi)(1+y)$ gives
\[
 {}^C D_{0+,\tau}^{\alpha}y
 =-\bigl(\phi+y+\phi y\bigr),\qquad y(0)=y_0:=\theta(0)/\Theta-1.
\tag{2.10}
\]
Subtracting the steady part of the force balance (2.1)–(2.2) yields
\[
 -\frac{kD_c}{\sigma}\,q(\tau)
 =a\ln(1+\phi(\tau))+b\ln(1+y(\tau)).
\tag{2.11}
\]
With
\[
 \varkappa=\frac{kD_c}{\sigma}>0,
\tag{2.12}
\]
we obtain the exact nonlinear fractional differential-algebraic system
\[
 \boxed{
 \begin{aligned}
 {}^C D_{0+,\tau}^{\alpha}y(\tau)&=-\bigl(\phi(\tau)+y(\tau)+\phi(\tau)y(\tau)\bigr),\\
 q'(\tau)&=\phi(\tau),\\
 \varkappa\,q(\tau)+a\ln(1+\phi(\tau))+b\ln(1+y(\tau))&=0,
 \end{aligned}}
\tag{2.13}
\]
on the domain $y>-1,\phi>-1$, with initial data $y(0)=y_0$, $q(0)=q_0$ where
$q_0$ is compatible with the algebraic equation when $a\ne0$.

Equation (2.13) is the precise nonlinear model to which the linearized
analysis below refers.

### 2.3 Linearization and characteristic function

Linearizing (2.13) at the steady solution $y=\phi=q=0$ gives
\[
 {}^C D_{0+,\tau}^{\alpha}y=-(\phi+y),\qquad q'=\phi,\qquad
 \varkappa q+a\phi+b y=0.
\tag{2.14}
\]
For the characteristic determinant we may take zero initial perturbations;
equivalently, apply the Laplace transform in $\tau$ to the coefficient system.
Let $Y=\mathcal L y$, $\Phi=\mathcal L\phi$, $Q=\mathcal L q$, and let
$\lambda$ denote the dimensionless Laplace variable. Using (1.2) and
$q'=\phi$,
\[
 (1+\lambda^\alpha)Y+\Phi=0,\qquad \lambda Q=\Phi,\qquad
 \varkappa Q+a\Phi+bY=0.
\tag{2.15}
\]
Eliminating $Q$ and $Y$ gives the characteristic equation
\[
 \mathcal F(\lambda;\varkappa)
 :=\frac{\varkappa}{\lambda}
 +a-\frac{b}{1+\lambda^\alpha}=0.
\tag{2.16}
\]
Multiplication by $\lambda(1+\lambda^\alpha)$ produces the principal-sheet
analytic numerator
\[
 \begin{aligned}
 \mathcal G(\lambda;\varkappa)
 &:= \lambda(1+\lambda^\alpha)\mathcal F(\lambda;\varkappa)\\
 &=a\lambda^{\alpha+1}+\varkappa\lambda^\alpha+(a-b)\lambda+\varkappa.
 \end{aligned}
\tag{2.17}
\]
At $\lambda=0$, $\mathcal G(0;\varkappa)=\varkappa>0$, and for
$\Re\lambda\ge0$ we have $1+\lambda^\alpha\ne0$: indeed
$|\arg(\lambda^\alpha)|\le\alpha\pi/2<\pi$ (and at $\alpha=1$, $1+\lambda=0$
has the solution $\lambda=-1\notin\Re\lambda\ge0$). Hence, on
$\Re\lambda\ge0$,
\[
 \mathcal G(\lambda;\varkappa)=0
 \quad\Longleftrightarrow\quad
 \mathcal F(\lambda;\varkappa)=0,
\tag{2.18}
\]
and neither is zero at $\lambda=0$.

**Definition 2.1 (spectral stability).** The linearized steady sliding is
*spectrally stable* if $\mathcal G(\cdot;\varkappa)$ has no zero in
$\Re\lambda\ge0$. It is *spectrally unstable* if there is at least one zero
in $\Re\lambda\ge0\setminus\{0\}$; a zero on $i\mathbb R\setminus\{0\}$ is
called an oscillatory (Hopf) boundary root.

---

## 3. Exact spectral boundary theorem for the Caputo aging law

**Theorem 3.1.** Let $0<\alpha\le1$, $a,b>0$, $\varkappa>0$, and put
$c_\alpha=\cos(\pi\alpha/2)$, $s_\alpha=\sin(\pi\alpha/2)$.

**(i)** If $b\le a$, then for every $\varkappa>0$ the function
$\mathcal G(\lambda;\varkappa)$ has no zero in $\Re\lambda\ge0$. In particular
the steady sliding state is spectrally stable for all stiffnesses.

**(ii)** If $b>a$, define
\[
 Q_\alpha(z):=a z^2+c_\alpha(2a-b)z+(a-b).
\tag{3.1}
\]
Then $Q_\alpha$ has a unique positive root
\[
 z_\alpha=\frac{-c_\alpha(2a-b)+\sqrt{c_\alpha^2(2a-b)^2+4a(b-a)}}{2a},
\tag{3.2}
\]
and, with
\[
 y_H(\alpha)=z_\alpha^{1/\alpha},\qquad
 \varkappa_c(\alpha)
 =\frac{a\,s_\alpha\,z_\alpha^{\,1+1/\alpha}}{1+c_\alpha z_\alpha}>0,
\tag{3.3}
\]
the following trichotomy holds:
\[
 \begin{array}{ll}
 0<\varkappa<\varkappa_c(\alpha):
 &\text{exactly two zeros of }\mathcal G\text{ in }\Re\lambda>0,\\[1mm]
 \varkappa=\varkappa_c(\alpha):
 &\text{zeros }\pm i y_H(\alpha)\text{ on }i\mathbb R\setminus\{0\},\text{ simple,}\\
 &\text{and no zero in }\Re\lambda>0,\\[1mm]
 \varkappa>\varkappa_c(\alpha):
 &\text{no zero in }\Re\lambda\ge0.
 \end{array}
\tag{3.4}
\]
At $\varkappa=\varkappa_c(\alpha)$,
\[
 \mathcal G_\lambda(\pm i y_H;\varkappa_c)\ne0,\qquad
 \Re\left.\frac{\mathrm d\lambda}{\mathrm d\varkappa}\right|_{\lambda=iy_H}
 <0.
\tag{3.5}
\]
There is no imaginary-axis zero for any $\varkappa>0$ when $b\le a$, and for
$b>a$ the only imaginary-axis zeros for $\varkappa>0$ occur at
$\varkappa=\varkappa_c(\alpha)$.

The proof occupies the rest of this section.

### 3.1 Imaginary-axis zeros

Let $\lambda=iy$ with $y>0$, and put
\[
 z=y^\alpha>0,\qquad \theta=\frac{\pi\alpha}{2},\qquad
 c=\cos\theta=c_\alpha,\quad s=\sin\theta=s_\alpha>0.
\]
Then
\[
 (iy)^\alpha=z(c+is),\qquad
 (iy)^{\alpha+1}=iy\,(iy)^\alpha=y z(-s+ic).
\]
Therefore, from (2.17),
\[
 \begin{aligned}
 \mathcal G(iy;\varkappa)
 &=a y z(-s+ic)+\varkappa z(c+is)+(a-b)iy+\varkappa.
 \end{aligned}
\tag{3.6}
\]
Separating real and imaginary parts gives
\[
 \Re\mathcal G(iy;\varkappa)
   =\varkappa(1+c z)-a s y z,
\tag{3.7}
\]
\[
 \Im\mathcal G(iy;\varkappa)
   =a c y z+\varkappa s z+(a-b)y.
\tag{3.8}
\]
If $\mathcal G(iy;\varkappa)=0$, then (3.7) yields
\[
 \frac{\varkappa}{y}=\frac{a s z}{1+c z}
\tag{3.9}
\]
(note $1+cz>0$ because $c\ge0,z>0$). Dividing (3.8) by $y$ and substituting
(3.9) gives
\[
 a c z+\frac{a s^2 z^2}{1+c z}+a-b=0.
\]
After multiplication by $1+cz$ and use of $s^2+c^2=1$,
\[
 a z^2+c(2a-b)z+a-b=0,
\tag{3.10}
\]
which is exactly $Q_\alpha(z)=0$. Conversely, if $z>0$ satisfies (3.10), set
$y=z^{1/\alpha}$ and define $\varkappa$ by (3.9):
\[
 \varkappa
 =y\,\frac{a s z}{1+c z}
 =\frac{a s z^{1+1/\alpha}}{1+c z}>0.
\tag{3.11}
\]
Then (3.7) and (3.10) imply (3.8), so $\mathcal G(iy;\varkappa)=0$.

Now classify positive roots of $Q_\alpha$.

- If $b\le a$, then $Q_\alpha(0)=a-b\ge0$ and the coefficient of $z$ is
  $c(2a-b)\ge c a\ge0$; since the leading coefficient $a$ is positive and
  $z>0$, we have $Q_\alpha(z)>0$ for all $z>0$. Hence no imaginary-axis zero
  exists for any $\varkappa>0$.
- If $b>a$, then $Q_\alpha(0)=a-b<0$ and $Q_\alpha(z)\to+\infty$ as
  $z\to+\infty$. Its discriminant is
  $c^2(2a-b)^2+4a(b-a)>0$ and its product of roots is $(a-b)/a<0$, so there
  is exactly one positive root $z_\alpha$, given by (3.2). Consequently there
  is exactly one positive pair $\pm i y_H$ and exactly one positive
  $\varkappa=\varkappa_c(\alpha)$, given by (3.11).

This proves the imaginary-axis classification and the assertion about
$\mathcal G(\pm iy)=0$.

### 3.2 Simplicity and crossing speed at the boundary

Write $\mathcal G(\lambda)=\mathcal G(\lambda;\varkappa)$ and differentiate
(2.17) with respect to $\lambda$:
\[
 \mathcal G_\lambda(\lambda)
 =a(\alpha+1)\lambda^\alpha
  +\varkappa\alpha\lambda^{\alpha-1}+(a-b).
\tag{3.12}
\]
At $\lambda=iy$, put $z=y^\alpha$ and use
$\lambda^{\alpha-1}=\lambda^\alpha/\lambda
 =z(c+is)(-i/y)=z(s-ic)/y$. From (3.9),
$\varkappa/y=a z s/(1+cz)$. Therefore
\[
 \Re\mathcal G_\lambda(iy)
 =a(\alpha+1)zc+\frac{\alpha a z^2 s^2}{1+cz}+(a-b),
\tag{3.13}
\]
\[
 \begin{aligned}
 \Im\mathcal G_\lambda(iy)
 &=a(\alpha+1)zs-\frac{\alpha a z^2 sc}{1+cz}\\
 &=\frac{a z s\left[(\alpha+1)(1+cz)-\alpha zc\right]}{1+cz}\\
 &=\frac{a z s\bigl(\alpha+1+cz\bigr)}{1+cz}.
 \end{aligned}
\tag{3.14}
\]
The penultimate numerator before simplification is
$(\alpha+1)(1+cz)-\alpha zc=\alpha+1+(\alpha+1-\alpha)zc=\alpha+1+cz$.
Since $a,z,s>0$, $c\ge0$, and $1+cz>0$, (3.14) gives
\[
 \Im\mathcal G_\lambda(iy)>0.
\tag{3.15}
\]
In particular $\mathcal G_\lambda(iy_H)\ne0$, so the boundary roots are simple.

Next,
\[
 \mathcal G_\varkappa(\lambda)=1+\lambda^\alpha
 \quad\Longrightarrow\quad
 \left.\frac{\mathrm d\lambda}{\mathrm d\varkappa}\right|_{\lambda=iy_H}
 =-\frac{1+(iy_H)^\alpha}{\mathcal G_\lambda(iy_H)}
 =-\frac{1+z(c+is)}{\mathcal G_\lambda(iy_H)}.
\tag{3.16}
\]
Let $D:=\mathcal G_\lambda(iy_H)$ and $N:=1+zc+i z s$. Then
\[
 \Re\frac{\mathrm d\lambda}{\mathrm d\varkappa}
 =-\frac{\Re(N\overline D)}{|D|^2}.
\tag{3.17}
\]
Using (3.13)–(3.14) and the relation $Q_\alpha(z)=0$, a direct simplification
gives
\[
 \Re(N\overline D)
 =(1+cz)\Re D+zs\,\Im D
 =\frac{a\alpha z\bigl(cz^2+c+2z\bigr)}{1+cz}>0.
\tag{3.18}
\]
(Equivalently, substitute $b=a(z^2+1+2cz)/(1+cz)$ obtained from
$Q_\alpha(z)=0$ into $(1+cz)\Re D+zs\,\Im D$.) Hence
\[
 \Re\left.\frac{\mathrm d\lambda}{\mathrm d\varkappa}\right|_{\lambda=iy_H}
 <0.
\tag{3.19}
\]
This proves (3.5).

### 3.3 Absence of right-half-plane zeros for large stiffness

Let
\[
 Y(y):=\Im\mathcal G(iy;\varkappa)
 =a c y^{\alpha+1}+\varkappa s y^\alpha+(a-b)y,
 \qquad y>0.
\tag{3.20}
\]
We claim that for $\varkappa$ sufficiently large, $Y(y)>0$ for every $y>0$.

For $0<\alpha<1$, both $c_\alpha>0$ and $s_\alpha>0$. If $a\ge b$, all terms
in (3.20) are positive. If $a<b$, divide by $y$:
\[
 \frac{Y(y)}{y}
 =a c\,y^\alpha+\varkappa s\,y^{\alpha-1}-(b-a).
\tag{3.21}
\]
The first two terms have a positive global minimum on $(0,\infty)$ that grows
like $\varkappa^\alpha$. Indeed, with $p=\alpha\in(0,1)$ and
$q=1-\alpha$,
\[
 \min_{y>0}\bigl(Ay^\alpha+B_\varkappa y^{\alpha-1}\bigr)
 =C_\alpha A^{1-\alpha}B_\varkappa^\alpha,
 \qquad C_\alpha=\left(\frac{q}{p}\right)^p+
 \left(\frac{p}{q}\right)^q>0,
\tag{3.22}
\]
where $A=ac_\alpha$ and $B_\varkappa=\varkappa s_\alpha$; the minimum occurs
at $y_*=(B_\varkappa q)/(A p)$. Since $\alpha>0$, this lower bound tends to
$+\infty$ as $\varkappa\to\infty$. Therefore
$Y(y)>0$ for all $y>0$ once $\varkappa$ is sufficiently large. For
$\alpha=1$, $c_1=0$ and
\[
 Y(y)=\bigl(\varkappa+a-b\bigr)y>0
\]
as soon as $\varkappa+a-b>0$, which also holds for large $\varkappa$.

Now use the argument principle on the right half-disk
$D_R=\{\Re\lambda\ge0,|\lambda|\le R\}$ with $R$ large. On the semicircle
$\lambda=Re^{i\theta}$, $-\pi/2\le\theta\le\pi/2$, the leading term of
$\mathcal G$ is $a\lambda^{\alpha+1}$, since $\varkappa\lambda^\alpha$ and the
other terms are lower order as $R\to\infty$. Hence the argument change along
the semicircle is
\[
 \Delta_{\rm semi}=( \alpha+1)\pi.
\tag{3.23}
\]
On the positive imaginary axis, $\mathcal G(i0)=\varkappa>0$ and
$Y(y)>0$ for every $y>0$, so the curve $\mathcal G(iy)$ stays in the open
upper half-plane. Since its large-$y$ asymptotics is
$a(iy)^{\alpha+1}\sim a y^{\alpha+1}e^{i(\alpha+1)\pi/2}$ with
$(\alpha+1)\pi/2\in(\pi/2,\pi)$ for $0<\alpha<1$ (and equal to $\pi$ at
$\alpha=1$), the continuous argument from $y=0$ to $y=\infty$ has total
change
\[
 \Phi_+\to\frac{(\alpha+1)\pi}{2}
\tag{3.24}
\]
without additional full turns. By conjugation symmetry
$\mathcal G(\overline\lambda)=\overline{\mathcal G(\lambda)}$, the argument
change along the negative imaginary axis (traversed downward as part of the
positively oriented boundary of $D_R$) is also
$-\Phi_+$. Thus the total argument change around $\partial D_R$ is
\[
 (\alpha+1)\pi-2\Phi_+
 \longrightarrow 0.
\tag{3.25}
\]
Since $\mathcal G(\cdot;\varkappa)$ is analytic on the right half-disk and has
no zeros on its boundary, the argument principle gives
\[
 N_{\rm RHP}(\varkappa)
 =\frac{1}{2\pi}\bigl((\alpha+1)\pi-2\Phi_+\bigr)=0
\tag{3.26}
\]
for all sufficiently large $\varkappa$. Here $N_{\rm RHP}$ counts zeros in
$\Re\lambda>0$ with multiplicity.

### 3.4 Two right-half-plane zeros for small stiffness when $b>a$

Assume now $b>a$. Let
\[
 \mathcal G_0(\lambda):=\mathcal G(\lambda;0)
 =a\lambda^{\alpha+1}-(b-a)\lambda.
\tag{3.27}
\]
Its zeros in the closed right half-plane are $\lambda=0$ and one positive real
zero
\[
 r_0:=\left(\frac{b-a}{a}\right)^{1/\alpha}>0.
\tag{3.28}
\]
Indeed, $\mathcal G_0(\lambda)=\lambda(a\lambda^\alpha-(b-a))$; for
$\Re\lambda\ge0$, write $\lambda=\rho e^{i\theta}$ with
$|\theta|\le\pi/2$. Then $\lambda^\alpha$ is positive real only if
$\alpha\theta\in2\pi\mathbb Z$; since $|\alpha\theta|\le\alpha\pi/2<\pi/2$,
this forces $\theta=0$, giving the unique $r_0$. The zero $r_0$ is simple
because
\[
 \mathcal G_0'(r_0)
 =a(\alpha+1)r_0^\alpha+(a-b)
 =a(\alpha+1)\frac{b-a}{a}-(b-a)
 =\alpha(b-a)>0.
\tag{3.29}
\]
By the implicit function theorem there is, for small $\varkappa>0$, a unique
real zero $\lambda_1(\varkappa)$ near $r_0$, and
\[
 \lambda_1(\varkappa)
 =r_0-\varkappa\,\frac{1+r_0^\alpha}{\alpha(b-a)}+O(\varkappa^2)>0
\tag{3.30}
\]
because the perturbation of $\mathcal G$ is
$+\varkappa(1+\lambda^\alpha)$.

To resolve the zero near $0$, scale $\lambda=\varkappa w$ (with the
principal power on $\Re w\ge0$). Then
\[
 \frac{\mathcal G(\varkappa w;\varkappa)}{\varkappa}
 =1-(b-a)w+\varkappa^\alpha\bigl(w^\alpha+a w^{\alpha+1}\bigr).
\tag{3.31}
\]
As $\varkappa\downarrow0$, this converges locally uniformly on compact
subsets of $\Re w\ge0$ to $1-(b-a)w$, which has the unique simple zero
$w_0=1/(b-a)>0$. Rouché's theorem therefore yields a unique zero
$w_\varkappa\to w_0$, hence a second positive real zero
\[
 \lambda_0(\varkappa)=\varkappa w_\varkappa>0
\tag{3.32}
\]
for all sufficiently small $\varkappa>0$.

There are no other right-half-plane zeros for small $\varkappa$. First, any
zero $\lambda$ with $\Re\lambda\ge0$ satisfies
\[
 a|\lambda|^{\alpha+1}
 =\left|\varkappa\lambda^\alpha+(a-b)\lambda+\varkappa\right|
 \le \varkappa|\lambda|^\alpha+|a-b|\,|\lambda|+\varkappa.
\tag{3.33}
\]
For $\varkappa\le\varkappa_0$ and $|\lambda|=R\to\infty$, the left side is
$aR^{\alpha+1}$, which dominates $\varkappa_0 R^\alpha+|a-b|R+\varkappa_0$;
hence all such zeros lie in a fixed disk $|\lambda|\le R_0$ independent of
small $\varkappa$. Moreover, if a zero tends to $0$ as $\varkappa\downarrow0$,
then $|\lambda|=O(\varkappa)$: for $|\lambda|\le1$, (3.33) gives
\[
 (b-a)|\lambda|
 \le a|\lambda|^{\alpha+1}+\varkappa|\lambda|^\alpha+\varkappa
 \le o(|\lambda|)+\varkappa+\varkappa,
\]
where $a|\lambda|^{\alpha+1}=o(|\lambda|)$ and
$\varkappa|\lambda|^\alpha\le\varkappa$. Hence $|\lambda|/\varkappa$ stays
bounded, so the scaling $\lambda=\varkappa w$ used in (3.31) captures every
zero tending to $0$. Any sequence of right-half-plane zeros as
$\varkappa_n\downarrow0$ therefore has a subsequence converging to a zero of
$\mathcal G_0$ in the closed right half-plane, namely $0$ or $r_0$. The local
arguments above account for exactly one zero near each point. Consequently,
for all sufficiently small $\varkappa>0$, there are exactly two zeros in
$\Re\lambda>0$. (Both found zeros are positive real; they may become a
conjugate pair as $\varkappa$ varies.)

### 3.5 Invariance of the right-half-plane count

Fix $b>a$ and an interval
$0<\varkappa_1<\varkappa_2<\infty$. Estimate (3.33) with
$\varkappa\le\varkappa_2$ shows that all zeros of
$\mathcal G(\cdot;\varkappa)$ in $\Re\lambda\ge0$, for
$\varkappa\in[\varkappa_1,\varkappa_2]$, lie in a fixed compact disk
$|\lambda|\le R(\varkappa_1,\varkappa_2)$. They cannot cross into or out of
the open right half-plane at $\lambda=0$ because
$\mathcal G(0;\varkappa)=\varkappa\ne0$. By Rouché's theorem applied on a
large half-disk whose boundary contains no zeros, the integer
$N_{\rm RHP}(\varkappa)$ is continuous in $\varkappa$ on every interval
devoid of imaginary-axis zeros. By Section 3.1, for $b>a$ there is exactly
one stiffness $\varkappa_c(\alpha)$ at which an imaginary-axis zero occurs.
Hence $N_{\rm RHP}(\varkappa)$ is constant on
$(0,\varkappa_c(\alpha))$ and on $(\varkappa_c(\alpha),\infty)$.

- On $(0,\varkappa_c(\alpha))$ its value equals $2$ by the small-$\varkappa$
  result of Section 3.4.
- On $(\varkappa_c(\alpha),\infty)$ its value equals $0$ by the large-$\varkappa$
  result of Section 3.3.
- At $\varkappa=\varkappa_c(\alpha)$, the pure imaginary zeros
  $\pm i y_H(\alpha)$ are simple by (3.15). There can be no zero in the open
  right half-plane at this parameter, because any such zero would persist for
  $\varkappa>\varkappa_c$ by continuity of isolated zeros, contradicting
  $N_{\rm RHP}=0$ immediately above the threshold. All other zeros are thus
  in $\Re\lambda<0$.

This proves (3.4) for $b>a$.

### 3.6 Velocity-strengthening case $b\le a$

For $b\le a$, Section 3.1 shows that no zero of $\mathcal G$ lies on the
imaginary axis for any $\varkappa>0$, and $\mathcal G(0;\varkappa)=\varkappa>0$.
For large $\varkappa$, Section 3.3 gives $N_{\rm RHP}=0$. Fix any
$\varkappa_0>0$ and connect it to a sufficiently large $\varkappa_1$ along
the compact interval $[\varkappa_0,\varkappa_1]$. The same uniform zero bound
(3.33) and absence of imaginary-axis zeros imply that $N_{\rm RHP}$ is
constant along this interval. Hence $N_{\rm RHP}(\varkappa_0)=0$. This proves
Theorem 3.1(i).

The proof of Theorem 3.1 is complete.

---

## 4. Classical limit, exact fractional families, and order asymptotics

### 4.1 The integer-order limit $\alpha=1$

At $\alpha=1$, $c_1=0$, $s_1=1$, and (3.1)–(3.3) reduce to
\[
 z_1=\sqrt{\frac{b-a}{a}},\qquad
 y_H(1)=\sqrt{\frac{b-a}{a}},\qquad
 \varkappa_c(1)=a z_1^2=b-a.
\tag{4.1}
\]
Thus the critical stiffness in dimensional variables is
\[
 k_c(1)=\frac{\sigma}{D_c}(b-a),
\tag{4.2}
\]
the classical Dieterich–Ruina quasistatic spring-slider threshold. At
$\alpha=1$, $\mathcal G$ is the quadratic
\[
 \mathcal G(\lambda;\varkappa)
 =a\lambda^2+\bigl(\varkappa+a-b\bigr)\lambda+\varkappa,
\tag{4.3}
\]
and the Routh–Hurwitz conditions give directly the same conclusion:
$\varkappa>b-a$ if $b>a$, and stability for all $\varkappa>0$ if $b\le a$.

### 4.2 Exact family $b=2a$

If $b=2a$, then $2a-b=0$ and $a-b=-a$, so
\[
 Q_\alpha(z)=a z^2-a=a(z^2-1),
\]
whose unique positive root is $z_\alpha=1$ for every $\alpha\in(0,1]$.
Therefore
\[
 y_H(\alpha)=1,\qquad
 \varkappa_c(\alpha)
 =\frac{a\sin(\pi\alpha/2)}{1+\cos(\pi\alpha/2)}
 =a\tan\frac{\pi\alpha}{4},
\tag{4.4}
\]
where we used $\sin x/(1+\cos x)=\tan(x/2)$ with $x=\pi\alpha/2$. The
dimensional critical stiffness is
\[
 k_c(\alpha)=\frac{\sigma a}{D_c}\tan\frac{\pi\alpha}{4},
\qquad
 \omega_H(\alpha)=\frac{V_0}{D_c}
\tag{4.5}
\]
(recall $\lambda=\Theta s$, so $s=i y_H/\Theta=i y_HV_0/D_c$). At
$\alpha=\tfrac12$ this gives
\[
 k_c=\frac{\sigma}{D_c}\cdot a(\sqrt2-1)\quad(a=1:\ \sqrt2-1),
\tag{4.6}
\]
and at $\alpha=\tfrac23$ it gives $a/\sqrt3$. These are exact, non-classical
fractional thresholds.

### 4.3 The limit $\alpha\downarrow0$

Assume $b>a$ and recall
\[
 c_\alpha\to1,\qquad s_\alpha\sim\frac{\pi\alpha}{2},\qquad
 z_\alpha\to z_0:=\frac{b-a}{a}
 \quad(\alpha\downarrow0).
\tag{4.7}
\]
Indeed, this follows immediately from (3.2) after inserting $c_\alpha\to1$,
where the discriminant tends to
$(2a-b)^2+4a(b-a)=b^2$. Then
\[
 \varkappa_c(\alpha)
 =\frac{a\,s_\alpha\,z_\alpha^{\,1+1/\alpha}}{1+c_\alpha z_\alpha}.
\tag{4.8}
\]
There are three cases.

**(a) $a<b<2a$.** Then $0<z_0<1$. Choose $r$ with $z_0<r<1$. For small
$\alpha$, $z_\alpha<r$, hence
$z_\alpha^{1+1/\alpha}\le r^{1+1/\alpha}\le r^{1/\alpha}\to0$, while
$s_\alpha\to0$ and the denominator is bounded below by $1$ and above by a
constant. Thus $\varkappa_c(\alpha)\to0$.

**(b) $b>2a$.** Then $z_0>1$. Choose $1<r<z_0$. For small $\alpha$,
$z_\alpha>r$, so
\[
 \varkappa_c(\alpha)
 \ge \frac{a s_\alpha r^{1+1/\alpha}}{1+M}
\]
where $M$ bounds $c_\alpha z_\alpha$. Since
$s_\alpha\sim\frac{\pi\alpha}{2}$ and
$r^{1/\alpha}=\exp(\ln r/\alpha)$ grows faster than any power of $1/\alpha$,
we have $\varkappa_c(\alpha)\to+\infty$.

**(c) $b=2a$.** Then $z_\alpha=1$ and (4.4) gives
$\varkappa_c(\alpha)=a\tan(\pi\alpha/4)\to0$.

This proves the stated limit
\[
 \lim_{\alpha\downarrow0}\varkappa_c(\alpha)=
 \begin{cases}
 0,&a<b\le2a,\\
 +\infty,&b>2a.
 \end{cases}
\tag{4.9}
\]
In dimensional form, $k_c(\alpha)=\sigma\varkappa_c(\alpha)/D_c$.

**Remark 4.1 (why the limit is singular).** For each fixed
$\lambda\in\mathbb C$ with $\Re\lambda>0$ and $\lambda\ne0$, principal powers
satisfy $\lambda^\alpha\to1$ as $\alpha\downarrow0$. Hence formally
\[
 \mathcal F(\lambda;\varkappa)\longrightarrow
 \frac{\varkappa}{\lambda}+a-\frac{b}{2}.
\tag{4.10}
\]
The limiting characteristic has the real root
$\lambda=\varkappa/(b/2-a)$. It is positive for $b>2a$ and negative for
$b<2a$. This explains the divergence in (4.9): when $b>2a$, the pointwise
$\alpha=0$ problem is unstable for every finite $\varkappa$, so finite-$\alpha$
stability requires $\varkappa$ to grow without bound; when $b<2a$, the
limiting root is negative and any fixed $\varkappa>0$ eventually lies above
the vanishing threshold.

### 4.4 Non-monotonicity in the fractional order

We compute the first variation of $\varkappa_c(\alpha)$ at $\alpha=1$.
Put $\alpha=1-\delta$, $\delta\downarrow0$, and
\[
 u:=z_1=\sqrt{\frac{b-a}{a}}=\sqrt{\frac{b}{a}-1}.
\]
Then
\[
 c_{1-\delta}=\sin\frac{\pi\delta}{2}
 =\frac{\pi}{2}\delta+O(\delta^3),\qquad
 s_{1-\delta}=\cos\frac{\pi\delta}{2}=1+O(\delta^2).
\tag{4.11}
\]
Writing $z_{1-\delta}=u+z_1'\delta+O(\delta^2)$ in $Q_\alpha(z)=0$ gives
\[
 z_1'=-\frac{2a-b}{2a}\,\frac{\pi}{2}.
\tag{4.12}
\]
Since $1+1/\alpha=2+\delta+O(\delta^2)$, logarithmic differentiation of
(3.3) at $\delta=0$ yields
\[
 \frac{1}{\varkappa_c(1)}
 \left.\frac{\mathrm d\varkappa_c(1-\delta)}{\mathrm d\delta}\right|_{\delta=0}
 =\ln u-\frac{\pi}{2u}.
\tag{4.13}
\]
(Indeed, the terms combine as
$2z_1'/u-(\pi/2)u=-\frac{\pi}{2}(1-u^2)/u-\frac{\pi}{2}u=-\frac{\pi}{2u}$.)

Now take $a=1,b=3$. Then $u=\sqrt2$ and
\[
 \ln\sqrt2<\frac12<1<\frac{\pi}{2\sqrt2},
\]
so the derivative in (4.13) is negative. Hence
$\varkappa_c(\alpha)<2$ for $\alpha<1$ sufficiently close to $1$. On the
other hand, (4.9) gives $\varkappa_c(\alpha)\to+\infty$ as
$\alpha\downarrow0$, so for all sufficiently small $\alpha$,
$\varkappa_c(\alpha)>2$. Therefore $\varkappa_c(\alpha)$ is not monotone on
$(0,1)$: it initially decreases below the classical threshold as $\alpha$
decreases from $1$, reaches a minimum, and then diverges to $+\infty$ as
$\alpha\downarrow0$. Numerical values are recorded in `verify_output.txt`
(e.g. $\varkappa_c(0.7)\approx1.73833$, $\varkappa_c(0.2)\approx6.24403$).

### 4.5 Fractional slip law

If the fractional aging law (2.4) is replaced by the fractional Dieterich–Ruina
slip law
\[
 {}^C D_{0+}^{\alpha}\theta(t)
 =\Theta^{1-\alpha}\left[
 -\frac{v(t)\theta(t)}{D_c}
 \ln\frac{v(t)\theta(t)}{D_c}\right],
\tag{4.14}
\]
then the steady state (2.6) is again exact. In dimensionless variables, with
$r=(1+\phi)(1+y)$,
\[
 {}^C D_{0+,\tau}^{\alpha}y=-r\ln r.
\tag{4.15}
\]
Since $g(r):=-r\ln r$ satisfies $g(1)=0$ and $g'(1)=-1$, and
$r-1=\phi+y+\phi y$, linearization gives
$g'(1)(r-1)=-(\phi+y)+O(|\phi|^2+|y|^2)$. Hence the linearized system and
its characteristic function (2.16)–(2.17) are identical to the aging-law
case. Consequently Theorem 3.1 and all order limits apply verbatim to the
fractional slip law. Aging and slip laws differ only at second and higher
nonlinear order; a linear stability experiment cannot distinguish them.

---

## 5. Counterexamples to natural claims about fractional order

The exact results above separate several plausible but false claims.

### 5.1 Failure of continuity at $\alpha=0$

**Claim:** “As the fractional order tends to zero, the critical stiffness
tends to the memoryless (or zero-order) value, uniformly in the friction
parameters.”

**Counterexample:** Take $a=1,b=3$. The classical threshold is
$\varkappa_c(1)=2$, but Theorem 4.3 gives
$\varkappa_c(\alpha)\to+\infty$ as $\alpha\downarrow0$. In the opposite
regime $a=1,b=\tfrac32$ (so $a<b<2a$), $\varkappa_c(\alpha)\to0$ while
$\varkappa_c(1)=\tfrac12$. Thus no uniform continuous extension to
$\alpha=0$ exists, and the critical order boundary has a genuine
parameter-dependent singularity at $\alpha=0$.

### 5.2 Non-monotonicity in fractional order

**Claim:** “Making the order $\alpha$ smaller always stabilizes (or always
destabilizes) the steady sliding state.”

**Counterexample:** For $a=1,b=3$, the expansion (4.13) gives
$\varkappa_c(\alpha)<2$ near $\alpha=1$, while
$\varkappa_c(\alpha)>2$ for small $\alpha$ by (4.9). In terms of stiffness,
for a fixed $k$ with $2<kD_c/\sigma<\infty$ sufficiently close to $2$:
- at $\alpha$ close to $1$, $\varkappa$ may exceed the lowered threshold and
  be stable;
- at sufficiently small $\alpha$, $\varkappa$ falls below the now huge
  threshold and becomes unstable.
Thus varying the fractional order alone changes the stability direction
twice.

### 5.3 Failure of the classical $2a$ threshold in the fractional model

**Claim:** “Velocity weakening $b>a$ always gives critical stiffness
$\varkappa_c=b-a$ independent of memory.”

**Counterexample:** At $a=1,b=2$ and $\alpha=\tfrac12$, Theorem 4.2 gives
$\varkappa_c=\sqrt2-1$, whereas the classical value is $b-a=1$. At
$\alpha=\tfrac12$ and $a=1,b=3$, the formula gives
$z=(\sqrt2+\sqrt{34})/4$ and
\[
 \varkappa_c
 =\frac{\frac{\sqrt2}{2}z^3}{1+\frac{\sqrt2}{2}z}
 \approx1.84233<2
\]
(verified numerically in `verify_output.txt`). No finite-dimensional
memoryless parameter gives this threshold.

### 5.4 General Sonine kernels: threshold need not be $b>a$

This is shown in Proposition 6.2 below: for an integrable Sonine kernel with
DC gain $A=1$, positive real characteristic roots appear for small stiffness
when $b>2a$ (not merely $b>a$). Thus “the $b=a$ boundary is universal” is
false once memory has finite DC gain.

---

## 6. General Sonine-kernel memory

The power-law calculation extends algebraically to hereditary laws generated
by arbitrary Sonine pairs.

### 6.1 Sonine state law and characteristic function

Let $(\kappa,k)$ be a Sonine pair on $(0,\infty)$ with
$\kappa*k=1$, and define the Caputo-type Sonine derivative
${}^C D_k y=k*y'$. In dimensionless time $\tau$, replace (2.10) by
\[
 {}^C D_k y=-(\phi+y+\phi y),\qquad y(0)=y_0.
\tag{6.1}
\]
In integrated form, using the fundamental identity
$I_\kappa{}^C D_k y=y-y(0)$ under the regularity hypotheses of the prior
accepted Sonine results,
\[
 y(\tau)=y_0-\bigl(\kappa*(\phi+y+\phi y)\bigr)(\tau).
\tag{6.2}
\]
Suppose $\kappa$ is of exponential order so that
\[
 K(\lambda):=\widehat\kappa(\lambda)
 =\int_0^\infty e^{-\lambda\tau}\kappa(\tau)\,\mathrm d\tau
\tag{6.3}
\]
exists for $\Re\lambda>\omega_0$, and denote the partner transform by
$\widehat k(\lambda)$. The Sonine identity implies
\[
 K(\lambda)\widehat k(\lambda)=\frac{1}{\lambda}.
\tag{6.4}
\]
Linearizing (6.1) and taking Laplace transforms with zero initial
perturbation gives
\[
 \lambda\widehat k(\lambda)Y=-( \Phi+Y).
\]
By (6.4), $\lambda\widehat k(\lambda)=1/K(\lambda)$, hence
\[
 \left(1+\frac1{K(\lambda)}\right)Y=-\Phi,
 \qquad
 Y=-\frac{K(\lambda)}{1+K(\lambda)}\,\Phi.
\tag{6.5}
\]
Together with $q'=\phi$ and the linearized force balance
$\varkappa q+a\phi+by=0$, this yields the general characteristic function
\[
 \boxed{
 \mathcal F_K(\lambda;\varkappa)
 =\frac{\varkappa}{\lambda}
 +a-\frac{bK(\lambda)}{1+K(\lambda)}=0.}
\tag{6.6}
\]
For the power pair $\kappa=h_\alpha$, one has
$K(\lambda)=\lambda^{-\alpha}$, so
\[
 \frac{K(\lambda)}{1+K(\lambda)}
 =\frac{\lambda^{-\alpha}}{1+\lambda^{-\alpha}}
 =\frac{1}{1+\lambda^\alpha},
\]
and (6.6) reduces exactly to (2.16). Thus Theorem 3.1 is the power-kernel
specialization of (6.6).

The exact imaginary-axis crossing equation for a general symbol is the
following. Put $\lambda=i\omega$, $\omega>0$. Then
$\mathcal F_K(i\omega;\varkappa)=0$ with real positive $\varkappa$ if and
only if
\[
 \boxed{
 \varkappa(\omega)
 =i\omega\left[
 \frac{bK(i\omega)}{1+K(i\omega)}-a
 \right]
 \in \mathbb R_{>0}.}
\tag{6.7}
\]
For $K(i\omega)=\omega^{-\alpha}e^{-i\pi\alpha/2}$ this equation is exactly
what produced (3.1)–(3.3).

### 6.2 Exact obstruction for integrable nonnegative Sonine kernels

**Proposition 6.2.** Let $\kappa$ be a nonnegative integrable Sonine kernel
(or more generally any nonnegative $\kappa\in L^1(0,\infty)$ whose Laplace
transform $K$ is used) with
\[
 A:=K(0+)=\int_0^\infty\kappa(t)\,\mathrm dt\in(0,\infty).
\tag{6.8}
\]
Then $K(\lambda)>0$ is strictly decreasing for $\lambda>0$. For
$\lambda>0$,
\[
 \mathcal F_K(\lambda;\varkappa)
 =\frac{\varkappa}{\lambda}+a-h(\lambda),
 \qquad
 h(\lambda):=\frac{bK(\lambda)}{1+K(\lambda)}.
\tag{6.9}
\]
(i) If
\[
 a\ge \frac{bA}{1+A},
\]
then $\mathcal F_K(\lambda;\varkappa)>0$ for every $\lambda>0$ and every
$\varkappa>0$; in particular there is no positive real characteristic root.

(ii) If
\[
 a<\frac{bA}{1+A},
\]
then for every sufficiently small $\varkappa>0$, the characteristic function
$\mathcal F_K(\cdot;\varkappa)$ has at least two positive real zeros.
Consequently the linearized steady state is spectrally unstable for all
sufficiently small positive stiffness.

**Proof.** Because $\kappa\ge0$ and $\int\kappa=A<\infty$, differentiation
under the integral gives
$K'(\lambda)=-\int_0^\infty t e^{-\lambda t}\kappa(t)\,dt<0$ for
$\lambda>0$ (unless $\kappa=0$); $K$ is continuous at $0$ by dominated
convergence. Since $u\mapsto u/(1+u)$ is increasing on $(0,\infty)$,
$h(\lambda)$ is positive and strictly decreasing, with
\[
 h(0+)=\frac{bA}{1+A},\qquad h(\lambda)\to0\quad(\lambda\to\infty).
\]
(i) If $a\ge bA/(1+A)>h(\lambda)$, then
$\mathcal F_K(\lambda;\varkappa)=\varkappa/\lambda+a-h(\lambda)>0$ for all
$\lambda>0$.

(ii) If $a<bA/(1+A)=h(0+)$, choose $\lambda_1>0$ small enough that
$h(\lambda_1)>a$, and set
$\delta:=h(\lambda_1)-a>0$. For
$0<\varkappa<\lambda_1\delta$,
\[
 \mathcal F_K(\lambda_1;\varkappa)
 =\frac{\varkappa}{\lambda_1}+a-h(\lambda_1)
 <\delta-\delta=0.
\]
As $\lambda\downarrow0$, $\varkappa/\lambda\to+\infty$, so
$\mathcal F_K(\lambda;\varkappa)>0$ for sufficiently small positive
$\lambda$. As $\lambda\to+\infty$, $h(\lambda)\to0$ and
$\mathcal F_K(\lambda;\varkappa)\to a>0$. The intermediate value theorem
gives one zero in $(0,\lambda_1)$ and one in $(\lambda_1,\infty)$. $\square$

**Example 6.3 (explicit integrable Sonine kernel).** From the accepted
results in `results/open_problem_7_2_findings.md` §5, for any $\mu>0$,
\[
 \kappa_\mu(t)=\frac{e^{-\mu t}}{\sqrt{\pi t}},\qquad
 k_\mu(t)=\kappa_\mu(t)+\sqrt{\mu}\,\operatorname{erf}(\sqrt{\mu t})
\tag{6.10}
\]
form a Sonine pair, with
\[
 K_\mu(\lambda)=\frac{1}{\sqrt{\lambda+\mu}}.
\tag{6.11}
\]
Take $\mu=1$, so $A=K_1(0)=1$. Proposition 6.2 says:
- if $b\le 2a$, there is no positive real root for any $\varkappa>0$;
- if $b>2a$, every sufficiently small $\varkappa>0$ produces at least two
  positive real characteristic roots.
This matches the $\alpha\downarrow0$ criterion in (4.9): the pointwise
Caputo limit $K_\alpha(i\omega)=\omega^{-\alpha}e^{-i\pi\alpha/2}$
has magnitude $1$ for every $\omega>0$, hence DC gain $A=1$. Thus the
boundary $b=2a$ is not universal; it is the threshold for unit DC-gain
memory. For general integrable kernels the threshold is
$a<bA/(1+A)$.

Proposition 6.2 does not assert stability when $a\ge bA/(1+A)$, because
complex right-half-plane roots are not excluded by a real-axis sign test.
A full Nyquist/argument-principle classification for general Sonine symbols
is left open; see Section 8.

---

## 7. What is rigorously established, and what is not

### 7.1 Established in this report

1. The dimensionless fractional Dieterich–Ruina aging system (2.13) and its
   linearized characteristic function (2.16)–(2.17).
2. Exact spectral stability theorem (Theorem 3.1) for the Caputo aging law:
   unique Hopf threshold closed form, exact root counts below/above, simple
   boundary pair and transversality.
3. Exact classical limit (4.1)–(4.3), exact family (4.4)–(4.6), and the
   singular limits (4.9).
4. Identical linearization for the fractional slip law (4.14)–(4.15).
5. Counterexamples in Section 5 to continuity at $\alpha=0$, monotonicity in
   $\alpha$, and order-independent critical stiffness.
6. General Sonine characteristic reduction (6.6), general boundary equation
   (6.7), and exact small-stiffness instability criterion Proposition 6.2 for
   integrable nonnegative Sonine kernels.

### 7.2 Not established here (open in this framework)

1. **Nonlinear local asymptotic stability.** Theorem 3.1 is a spectral
   statement. For Caputo equations, absence of right-half-plane characteristic
   roots does not imply exponential stability because of the branch cut at
   $0$; resolvent/branch-cut contributions generally decay only algebraically.
   A weighted Volterra-space proof of local asymptotic stability and of the
   basin of attraction is not supplied here.
2. **Nonlinear Hopf bifurcation and stick-slip limit cycles.** The boundary
   at $\varkappa=\varkappa_c(\alpha)$ is a *linear* Hopf boundary. Whether a
   genuine periodic orbit branches from it for the nonlinear fractional system
   (2.13) is open; fractional-order center-manifold reductions have additional
   history variables.
3. **Global dynamics and finite-time boundary contact.** Whether solutions of
   (2.13) remain in $y>-1,\phi>-1$ globally for all admissible initial data,
   or reach the boundary $v=0$ (stick) in finite time, is not resolved.
4. **General Sonine Nyquist classification.** We proved the exact reduction
   (6.6)–(6.7) and Proposition 6.2, but not the full right-half-plane root
   count for arbitrary Sonine symbols $K(\lambda)$ (in particular for
   non-CM/passive kernels or non-integrable singular kernels).
5. **Nonlinear comparison of aging and slip laws.** Their linearizations
   agree, but their global nonlinear behavior under fractional memory is not
   compared here.
6. **Untested literature priority.** Web search returned HTTP 402 during this
   run; no claim of novelty relative to the published fractional
   rate-and-state literature is made.

---

## 8. Verification script and outputs

The script `verify.py` in this member directory checks:

- Symbolic derivation of $Q_\alpha(z)=0$ and of the transversality identity
  (3.18) using SymPy;
- High-precision residual $|\mathcal F(i y_H;\varkappa_c)|$ using mpmath
  (all residuals below $10^{-60}$ in the saved run);
- Right-half-plane zero counts by numerical argument principle for stiffnesses
  above and below the predicted threshold (counts $0$ and $2$ as predicted);
- Exact cases $\alpha=1$ and $b=2a$, the asymptotic table as
  $\alpha\downarrow0$, and the non-monotonicity table for $a=1,b=3$.

Saved output: `verify_output.txt` (generated by `python3 verify.py`).
All assertions completed successfully.
