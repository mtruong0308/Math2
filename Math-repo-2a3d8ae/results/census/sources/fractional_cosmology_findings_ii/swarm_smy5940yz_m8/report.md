# Non-autonomous fractional Raychaudhuri focusing with time-dependent shear, rotation and Ricci curvature

**Member:** m8 (swarm `smy5940yz`)  
**Direction:** d2 — fractional Raychaudhuri focusing/singularity theorems with explicit curvature, matter and non-flat FLRW content.  
**Status:** one narrow, self-contained theorem package (comparison lemma, non-autonomous focusing theorem with explicit constants, four corollaries, sharpness in the constant-scalar class) with deterministic symbolic/numerical verification in `verify.py`; saved output in `verify_output.txt`. No literature-priority claim is made.

---

## 0. Result in one paragraph

In the proper-time Caputo deformation of the Raychaudhuri equation (Part II of
`results/fractional_general_relativity_findings.tex`), the archived sharp
rotation/shear theorem of `smy54b9w9/m4` assumes that the shear scalar, rotation
scalar and timelike Ricci contraction are **constant** along the congruence.  We
remove that restriction.  Writing the dimensionless equation for $u=-\Theta>0$ as
$$
{}^C D_{0+}^{\alpha}u=\frac{u^2}{3}+h(x),\qquad
h(x):=2\Sigma_{\mu\nu}\Sigma^{\mu\nu}
       -2\Omega_{\mu\nu}\Omega^{\mu\nu}
       +\kappa_R(x),
\tag{0.1}
$$
we prove a strict Caputo comparison theorem for arbitrary continuous
time-dependent $h$, and deduce: if $h(x)\ge h_{\min}$ on the existence interval
and
$$
C:=-3h_{\min}<\ell^2\theta_0^2=u_0^2 ,
\tag{0.2}
$$
then the congruence focuses in finite proper time with the explicit bound
$$
\tau_{\mathrm{focus}}
\ \le\
\ell^{\,1-1/\alpha}
\left(
 \frac{3\,\Gamma(2\alpha)}
      {c_0\,\Gamma(\alpha)\,(-\theta_0)}
\right)^{1/\alpha},
\qquad
c_0:=1-\frac{\max(C,0)}{\ell^{\,2}\theta_0^{\,2}}\in(0,1].
\tag{0.3}
$$
The threshold is independent of $\alpha$ and $\ell$; it is sharp in the
constant-scalar class, where it reduces exactly to the archived theorem.  In
physical variables, if
$$
\inf\bigl(2\sigma_{\mu\nu}\sigma^{\mu\nu}
          -2\omega_{\mu\nu}\omega^{\mu\nu}
          +R_{\mu\nu}u^\mu u^\nu\bigr)
=:h_{\min}^{\mathrm{phys}},
\qquad C_{\mathrm{phys}}:=-3h_{\min}^{\mathrm{phys}},
\tag{0.4}
$$
then (0.2) reads $C_{\mathrm{phys}}<\theta_0^2$, i.e., for $h_{\min}^{\mathrm{phys}}<0$,
$\theta_0^2>-3h_{\min}^{\mathrm{phys}}$, equivalently the time-dependent critical
rotation bound
$$
\sup\omega_{\mu\nu}\omega^{\mu\nu}
<
\inf\sigma_{\mu\nu}\sigma^{\mu\nu}
+\frac12\inf R_{\mu\nu}u^\mu u^\nu
+\frac{\theta_0^2}{6}.
\tag{0.5}
$$
Consequences include an explicit perfect-fluid/Einstein-sourced bound and the
$k$-independent FLRW criterion $H_0<0$, $H_0^2>\sup(\dot H+H^2)$ for a contracting
comoving congruence; exact contracting de Sitter saturates the threshold
equation $C=u_0^2$ and is stationary.

---

## 1. Model, assumptions and positivity of $C_\alpha$

We use the proper-time Caputo–Raychaudhuri model of Part II of
`results/fractional_general_relativity_findings.tex`, equation
`(p2:eq:fracray)`:
$$
{}^C D_{0+}^{\alpha}\theta
=\ell^{\,1-\alpha}\Bigl(
-\frac{\theta^2}{3}
-2\sigma_{\mu\nu}\sigma^{\mu\nu}
+2\omega_{\mu\nu}\omega^{\mu\nu}
-R_{\mu\nu}u^\mu u^\nu
\Bigr),\qquad 0<\alpha\le1,\ \ell>0,
\tag{1.1}
$$
where $\tau$ is proper time along a smooth timelike geodesic congruence,
$\theta=\nabla_\mu u^\mu$ its expansion, $\sigma_{\mu\nu}$ its shear and
$\omega_{\mu\nu}$ its rotation.  The left Caputo derivative anchored at
$\tau=0$ is
$$
{}^C D_{0+}^{\alpha}f(\tau)
=\frac{1}{\Gamma(1-\alpha)}
 \int_0^\tau(\tau-s)^{-\alpha}f'(s)\,ds
\quad(0<\alpha<1),\qquad
{}^C D_{0+}^{1}f=f'.
\tag{1.2}
$$

With the dimensionless variables of Part II,
$$
x=\frac{\tau}{\ell},\quad
\Theta(x)=\ell\,\theta(\ell x),\quad
\Sigma_{\mu\nu}=\ell\sigma_{\mu\nu},\quad
\Omega_{\mu\nu}=\ell\omega_{\mu\nu},\quad
\kappa_R=\ell^2R_{\mu\nu}u^\mu u^\nu,
\tag{1.3}
$$
equation (1.1) becomes
$$
{}^C D_{0+}^{\alpha}\Theta
=-\frac{\Theta^2}{3}
 -2\Sigma_{\mu\nu}\Sigma^{\mu\nu}
 +2\Omega_{\mu\nu}\Omega^{\mu\nu}
 -\kappa_R .
\tag{1.4}
$$
We assume that the three scalar combinations are continuous along the maximal
existence interval $[0,x_{\max})$ of the initial-value problem.  Set
$$
u:=- \Theta,\qquad u_0:=u(0)=-\Theta_0=-\ell\theta_0>0,
\tag{1.5}
$$
and define
$$
h(x):=2\Sigma_{\mu\nu}\Sigma^{\mu\nu}(x)
      -2\Omega_{\mu\nu}\Omega^{\mu\nu}(x)
      +\kappa_R(x).
\tag{1.6}
$$
By linearity of the Caputo derivative, (1.4) is equivalent to
$$
{}^C D_{0+}^{\alpha}u(x)=\frac{u(x)^2}{3}+h(x),\qquad u(0)=u_0.
\tag{1.7}
$$
For $0<\alpha\le1$,
$$
C_\alpha:=\frac{\Gamma(2\alpha)}{\Gamma(\alpha)}>0,
\qquad C_1=1,\qquad C_{1/2}=\frac{1}{\sqrt{\pi}}.
\tag{1.8}
$$
(The Gamma function is positive on $(0,\infty)$.)

The model (1.1) is a kinematic fractional deformation, not a consequence of a
covariant metric field equation; this is the same interpretation as in the
archive (Part II, and Remark 2.3 of `smy54b9w9/m4`).

---

## 2. Caputo comparison lemmas

We use the standard fact that for continuous $F(t,z)$ locally Lipschitz in $z$,
the Caputo initial-value problem
$$
{}^C D_{0+}^{\alpha}y=F(t,y),\qquad y(0)=y_0,\qquad 0<\alpha\le1,
\tag{2.1}
$$
has a unique local maximal solution, continuous on its interval of existence,
locally absolutely continuous with integrable derivative on $(0,T)$ and
satisfying the Volterra integral equation
$$
y(t)=y_0+\frac{1}{\Gamma(\alpha)}
 \int_0^t(t-s)^{\alpha-1}F(s,y(s))\,ds .
\tag{2.2}
$$
For $0<\alpha<1$ the derivative may blow up like $t^{\alpha-1}$ at $t=0$, but
$y'\in L^1(0,T)$ for every finite $T$ in the existence interval; on closed
subintervals of $(0,T)$ the solution is $C^1$.  These are standard properties
of Caputo/Volterra initial-value problems (see `sources.md`).

### Lemma 2.1 (strict Caputo comparison)

Let $0<\alpha\le1$, $T>0$, and let $F,G:[0,T]\times\mathbb R\to\mathbb R$ be
continuous and locally Lipschitz in the second variable, with
$$
F(t,z)\ge G(t,z)\qquad\text{for all }(t,z)\in[0,T]\times\mathbb R .
\tag{2.3}
$$
Let $u,v$ solve ${}^C D_{0+}^{\alpha}u=F(t,u)$ and
${}^C D_{0+}^{\alpha}v=G(t,v)$ on $[0,T]$.  If $u(0)>v(0)$, then
$$
u(t)>v(t)\qquad\text{for every }t\in(0,T].
\tag{2.4}
$$

**Proof.** Put $w:=u-v$.  Then $w(0)>0$.  Suppose (2.4) fails and let
$$
t_0:=\inf\{\,t\in(0,T]: w(t)\le0\,\}.
\tag{2.5}
$$
Then $t_0>0$, $w(t)>0$ on $[0,t_0)$ and $w(t_0)=0$.  Because $u$ and $v$ solve
the two Caputo equations and $u(t_0)=v(t_0)=:z_0$,
$$
{}^C D_{0+}^{\alpha}w(t_0)
={}^C D_{0+}^{\alpha}u(t_0)-{}^C D_{0+}^{\alpha}v(t_0)
=F(t_0,z_0)-G(t_0,z_0)\ge0.
\tag{2.6}
$$
For $0<\alpha<1$, $w$ is absolutely continuous on $[0,t_0]$ with
$w'\in L^1(0,t_0)$ and is $C^1$ near $t_0$.  Integration by parts in the Caputo
integral gives
$$
\begin{aligned}
{}^C D_{0+}^{\alpha}w(t_0)
&=\frac{1}{\Gamma(1-\alpha)}
  \int_0^{t_0}(t_0-s)^{-\alpha}w'(s)\,ds \\
&=\frac{1}{\Gamma(1-\alpha)}
 \left(
   -w(0)\,t_0^{-\alpha}
   -\alpha\int_0^{t_0}w(s)(t_0-s)^{-\alpha-1}\,ds
 \right)<0 ,
\end{aligned}
\tag{2.7}
$$
because the upper boundary term vanishes ($w$ is Lipschitz near $t_0$ and
$w(t_0)=0$), $w(0)>0$, $w(s)>0$ on $(0,t_0)$, and the kernel
$(t_0-s)^{-\alpha-1}>0$.  This contradicts (2.6).  For $\alpha=1$ the same conclusion is the classical
ODE comparison theorem: on the interval where $w\ge0$, local Lipschitzness of
$F$ with constant $L$ and $F\ge G$ give
$w'=F(t,u)-G(t,v)\ge F(t,u)-F(t,v)\ge -Lw$, hence
$(e^{Lt}w)'\ge0$; if $w(t_0)=0$ then
$0=e^{Lt_0}w(t_0)\ge w(0)>0$, a contradiction. $\square$

### Lemma 2.2 (comparison with equal initial data)

Under the hypotheses of Lemma 2.1, with the same function ordering
$F\ge G$ and solutions $u,v$ on a common interval $[0,T]$, if $u(0)=v(0)$ then
$$
u(t)\ge v(t)\qquad\text{for all }t\in[0,T].
\tag{2.8}
$$
If $v$ has maximal existence time $T_v<\infty$, then (2.8) holds on
$[0,T_v)$.

**Proof.** For $\varepsilon>0$ let $v_\varepsilon$ solve
${}^C D_{0+}^{\alpha}v_\varepsilon=G(t,v_\varepsilon)$ with
$v_\varepsilon(0)=v(0)-\varepsilon$; it exists on $[0,T]$ for all sufficiently
small $\varepsilon>0$ by standard continuous dependence.  Since
$u(0)>v_\varepsilon(0)$, Lemma 2.1 gives $u>v_\varepsilon$ on $(0,T]$.  We claim
$v_\varepsilon\to v$ locally uniformly.  Indeed, with
$w_\varepsilon:=v-v_\varepsilon$, so $w_\varepsilon(0)=\varepsilon$,
$$
w_\varepsilon(t)=\varepsilon+
\frac{1}{\Gamma(\alpha)}
\int_0^t(t-s)^{\alpha-1}
   \bigl(G(s,v(s))-G(s,v_\varepsilon(s))\bigr)\,ds .
\tag{2.9}
$$
On a bounded range $|z|\le M$ the function $G$ is $L$-Lipschitz in $z$, hence
$|w_\varepsilon(t)|\le\varepsilon+LI_{0+}^{\alpha}|w_\varepsilon|(t)$, and
the fractional Gronwall inequality yields
$|w_\varepsilon(t)|\le\varepsilon E_\alpha(Lt^\alpha)$, where
$E_\alpha$ is the Mittag–Leffler function.  Thus $v_\varepsilon\to v$
uniformly on compact subsets as $\varepsilon\downarrow0$.  Letting
$\varepsilon\downarrow0$ in $u\ge v_\varepsilon$ proves (2.8) on the common
interval; if $T_v<\infty$, apply this on every $[0,T]$ with $T<T_v$. $\square$

---

## 3. Main theorem

### Theorem 3.1 (non-autonomous fractional Raychaudhuri focusing)

Let $0<\alpha\le1$, $\ell>0$, and let $\Theta$ be the maximal solution of
(1.4) with initial value $\Theta_0=\ell\theta_0<0$, so that
$u_0=-\Theta_0=-\ell\theta_0>0$.  Assume that the continuous function $h$ of
(1.6) satisfies
$$
h(x)\ge h_{\min}\qquad\text{for all }x\in[0,x_{\max}),
\tag{3.1}
$$
for some constant $h_{\min}\in\mathbb R$.  Define
$$
C:=-3h_{\min},\qquad
c_0:=1-\frac{\max(C,0)}{u_0^2}.
\tag{3.2}
$$
If
$$
C<u_0^2
\tag{3.3}
$$
(equivalently, since $u_0^2=\ell^2\theta_0^2$,
$-3\ell^2 h_{\min}<\ell^2\theta_0^2$, i.e. $C_{\mathrm{phys}}<\theta_0^2$ with
$C_{\mathrm{phys}}:=-3h_{\min}^{\mathrm{phys}}$ and
$h_{\min}=\ell^2h_{\min}^{\mathrm{phys}}$), then $x_{\max}<\infty$; moreover
$u(x)\to+\infty$ (so $\Theta(x)\to-\infty$, i.e. focusing) as
$x\uparrow x_{\max}$, and
$$
x_{\max}
\le
\left(
 \frac{3\,\Gamma(2\alpha)}
      {c_0\,\Gamma(\alpha)\,u_0}
\right)^{1/\alpha}.
\tag{3.4}
$$
Equivalently, in physical proper time,
$$
\boxed{\;
\tau_{\mathrm{focus}}
\le
\ell^{\,1-1/\alpha}
\left(
 \frac{3\,\Gamma(2\alpha)}
      {c_0\,\Gamma(\alpha)\,(-\theta_0)}
\right)^{1/\alpha},
\qquad
c_0=1-\frac{\max(-3\ell^2h_{\min},0)}{\ell^2\theta_0^2}
=1-\frac{\max(-3h_{\min}^{\mathrm{phys}},0)}{\theta_0^2}.
\;}
\tag{3.5}
$$

**Proof.**  Put $u=-\Theta$; then $u_0=-\Theta_0>0$ and (1.7) holds:
${}^C D_{0+}^{\alpha}u=u^2/3+h(x)$.  Define the autonomous function
$$
v(x):=\text{the maximal solution of}\quad
{}^C D_{0+}^{\alpha}v=\frac{v^2}{3}+h_{\min}
=\frac{v^2-C}{3},\quad v(0)=u_0 .
\tag{3.6}
$$
Since $h(x)\ge h_{\min}$, the functions
$$
F(x,z)=\frac{z^2}{3}+h(x),\qquad
G(z)=\frac{z^2}{3}+h_{\min}
\tag{3.7}
$$
are continuous, locally Lipschitz in $z$, and satisfy $F\ge G$.  By
Lemma 2.2,
$$
u(x)\ge v(x)
\tag{3.8}
$$
on the common interval of existence.

Equation (3.6) is exactly the constant-scalar fractional Riccati equation of
the archived Theorem 1 of `smy54b9w9/m4` (with their constant
$C=3(2W^2-2S^2-K)=-3h_{\min}$, and their $\Theta$ equal to $-v$).  That theorem
states that if $C<u_0^2$, then the maximal solution blows up in finite
dimensionless time $x_v$ with $v(x)\to+\infty$ as $x\uparrow x_v$, and
$$
x_v\le
\left(
 \frac{3\,\Gamma(2\alpha)}
      {c_0\,\Gamma(\alpha)\,u_0}
\right)^{1/\alpha},
\qquad c_0=1-\frac{\max(C,0)}{u_0^2}.
\tag{3.9}
$$
Since $u\ge v$ on $[0,\min(x_{\max},x_v))$, if $x_{\max}>x_v$ then $u$ would
have to be finite at $x_v$ while $v(x)\to+\infty$, impossible.  Hence
$x_{\max}\le x_v$.  Moreover $v(x)\to+\infty$ and $u\ge v$ force
$u(x)\to+\infty$ as $x\uparrow x_{\max}$ (if $x_{\max}<x_v$, finite-time
continuation of the locally Lipschitz Caputo problem fails only because
$u\to+\infty$; $u\ge v>0$ excludes a limit to $-\infty$ or a finite limit).
This proves (3.4); replacing $x$ by $\tau/\ell$ and $u_0$ by
$-\ell\theta_0$ gives (3.5). $\square$

**Remark 3.2 (constant-scalar case and the archived bound).**  When
$\Sigma_{\mu\nu}\Sigma^{\mu\nu}$, $\Omega_{\mu\nu}\Omega^{\mu\nu}$ and
$\kappa_R$ are constants, $h\equiv h_{\min}$ and (3.6) is the archived
constant-scalar equation itself.  Then Theorem 3.1 is exactly the blow-up
alternative of `smy54b9w9/m4` Theorem 1; no stronger hypothesis is hidden, and
the threshold $C=u_0^2$ is exact (see Corollary 4.2 below).

**Remark 3.3 (the case $h_{\min}\ge0$).**  If $h\ge0$ (or more generally
$h_{\min}\ge0$), then $C\le0<u_0^2$ and $c_0=1$, so every initially converging
congruence focuses with the archived bound
$\tau_{\mathrm{focus}}\le\ell^{1-1/\alpha}[3\Gamma(2\alpha)/(\Gamma(\alpha)(-\theta_0))]^{1/\alpha}$.
This is a time-dependent version of the strong timelike Ricci condition: rotation
is allowed provided it is pointwise compensated by shear plus timelike Ricci
curvature.

---

## 4. Corollaries

### Corollary 4.1 (time-dependent critical rotation and shear)

Let
$$
s_*^2:=\inf_x\sigma_{\mu\nu}\sigma^{\mu\nu}(x)\ge0,\qquad
w_*^2:=\sup_x\omega_{\mu\nu}\omega^{\mu\nu}(x)\ge0,\qquad
R_*:=\inf_x R_{\mu\nu}u^\mu u^\nu(x)\in\mathbb R
\tag{4.1}
$$
be finite on the existence interval, and suppose
$$
w_*^2<\;s_*^2+\frac{R_*}{2}+\frac{\theta_0^2}{6},
\qquad \theta_0<0 .
\tag{4.2}
$$
Then the congruence focuses in finite proper time with the explicit bound
(3.5) with
$$
C_{\mathrm{phys}}=3\Bigl(2w_*^2-2s_*^2-R_*\Bigr)<\theta_0^2,
\qquad
c_0=1-\frac{\max(C_{\mathrm{phys}},0)}{\theta_0^2}.
\tag{4.3}
$$
Symmetrically, a sufficient focusing condition is
$s_*^2>w_*^2-R_*/2-\theta_0^2/6$, and the admissible initial expansion obeys
$u_0^2>C=3\ell^2(2w_*^2-2s_*^2-R_*)$, i.e.
$-\theta_0>\sqrt{3(2w_*^2-2s_*^2-R_*)}$ whenever the right hand side is
positive.

**Proof.**  By definition,
$$
h_{\min}^{\mathrm{phys}}
=2s_*^2-2w_*^2+R_* ,
\tag{4.4}
$$
and $h(x)=\ell^2 h^{\mathrm{phys}}(x)\ge\ell^2 h_{\min}^{\mathrm{phys}}$ because
$S^2\ge s_*^2$, $W^2\le w_*^2$ and $R\ge R_*$.  Condition (4.2) is exactly
$C_{\mathrm{phys}}<\theta_0^2$:
$$
3(2w_*^2-2s_*^2-R_*)<\theta_0^2
\iff
w_*^2<s_*^2+\frac{R_*}{2}+\frac{\theta_0^2}{6}.
\tag{4.5}
$$
Apply Theorem 3.1. $\square$

### Corollary 4.2 (sharpness in the constant-scalar class)

Take $\sigma_{\mu\nu}\sigma^{\mu\nu}=s^2$,
$\omega_{\mu\nu}\omega^{\mu\nu}=w^2$ and $R_{\mu\nu}u^\mu u^\nu=R$ constant,
and set $C:=3(2w^2-2s^2-R)=-3h_{\min}$, $u_0=-\ell\theta_0>0$.
Then:
- if $C<u_0^2$ (equivalently $w^2<s^2+R/2+\theta_0^2/6$), finite-time
  focusing occurs with (3.5) and $c_0=1-\max(C,0)/u_0^2$;
- if $C=u_0^2$, then $\Theta\equiv\Theta_0=-u_0=-\sqrt C$ is an exact
  stationary fractional solution, so no focusing occurs;
- if $C>u_0^2$, then the maximal solution exists on $[0,\infty)$ and satisfies
  $- \sqrt C<\Theta(x)<\sqrt C$ for all $x\ge0$, so no finite-time focusing
  occurs.

In particular the threshold (3.3) cannot be improved within the class of
pointwise bounds $h\ge h_{\min}$ alone: at $C=u_0^2$ the constant coefficient
$h\equiv h_{\min}$ gives an exact stationary solution.  These alternatives and
the bound (3.9) are the archived Theorem 1 of `smy54b9w9/m4`; they are quoted
here to identify the sharp boundary attained by our non-autonomous theorem.
$\square$

### Corollary 4.3 (explicit perfect-fluid matter content)

Suppose that in four spacetime dimensions the timelike Ricci contraction is
sourced by Einstein's equations with cosmological constant $\Lambda$ and
perfect-fluid stress-energy
$T_{\mu\nu}=(\rho+p)u_\mu u_\nu+p\,g_{\mu\nu}$ (signature $-+++$, $u^\mu u_\mu=-1$):
$$
R_{\mu\nu}u^\mu u^\nu
=4\pi G(\rho+3p)-\Lambda .
\tag{4.6}
$$
Assume, on the existence interval,
$$
\inf_x\sigma_{\mu\nu}\sigma^{\mu\nu}\ge s_*^2\ge0,\qquad
\sup_x\omega_{\mu\nu}\omega^{\mu\nu}\le w_*^2,\qquad
\inf_x\bigl(\rho+3p\bigr)\ge m_*\in\mathbb R .
\tag{4.7}
$$
Then Theorem 3.1 applies with
$$
h_{\min}^{\mathrm{phys}}
=2s_*^2-2w_*^2+4\pi G m_*-\Lambda .
\tag{4.8}
$$
In particular, for irrotational dust ($p=0$, $w=0$) with
$\rho\ge\rho_*>0$ and $\Lambda>0$,
$$
h_{\min}^{\mathrm{phys}}=
2s_*^2+4\pi G\rho_*-\Lambda>0
\quad\text{if }4\pi G\rho_*+2s_*^2>\Lambda,
\tag{4.9}
$$
so every initially converging congruence focuses with bound
$\tau_{\mathrm{focus}}\le
\ell^{1-1/\alpha}[3\Gamma(2\alpha)/(\Gamma(\alpha)(-\theta_0))]^{1/\alpha}$.
For a general fluid, if $h_{\min}^{\mathrm{phys}}<0$ the condition is
$\theta_0^2>-3(2s_*^2-2w_*^2+4\pi Gm_*-\Lambda)$.

**Proof.**  Substitute (4.6) into the definition
$h^{\mathrm{phys}}=2\sigma^2-2\omega^2+R_{\mu\nu}u^\mu u^\nu$; the lower
bounds produce (4.8).  Then apply Theorem 3.1, noting that for
$h_{\min}^{\mathrm{phys}}\ge0$ one has $C\le0$ and $c_0=1$. $\square$

### Corollary 4.4 (FLRW with any spatial curvature)

Consider a spatially flat, closed or open FLRW metric
$$
ds^2=-d\tau^2+a(\tau)^2\left[
 \frac{dr^2}{1-kr^2}+r^2d\Omega_2^2\right],\qquad k\in\{-1,0,1\},
\tag{4.10}
$$
and its comoving timelike geodesic congruence $u=\partial_\tau$.  Then
$$
\sigma_{\mu\nu}=0,\qquad \omega_{\mu\nu}=0,\qquad
R_{\mu\nu}u^\mu u^\nu=R_{00}=-3\frac{\ddot a}{a}
=-3\bigl(\dot H+H^2\bigr),
\tag{4.11}
$$
independent of $k$, where $H=\dot a/a$ and $\theta=3H$.  Therefore, if the
comoving congruence solves the fractional Raychaudhuri model (1.1) on its
existence interval and $H_0=H(0)<0$, $H_0^2>\sup_x(\dot H+H^2)$, then it focuses
in finite proper time with
$$
\tau_{\mathrm{focus}}\le
\ell^{1-1/\alpha}
\left[
 \frac{3\,\Gamma(2\alpha)}
      {c_0\,\Gamma(\alpha)\,(3|H_0|)}
\right]^{1/\alpha},
\qquad
c_0=1-\frac{\max\bigl(\sup_x(\dot H+H^2),0\bigr)}{H_0^2}>0 .
\tag{4.12}
$$
If $\inf_x R_{00}\ge0$ (the timelike Ricci/strong-energy condition in FLRW),
then $\sup_x(\dot H+H^2)\le0$, the condition $H_0^2>\sup_x(\dot H+H^2)$ is
automatic for any $H_0<0$, and (4.12) holds with $c_0=1$.

**Proof.**  For the comoving congruence in FLRW, $\sigma=\omega=0$ and
$R_{00}=-3\ddot a/a$; the identity
$\ddot a/a=\dot H+H^2$ gives (4.11); $k$ drops out of $R_{00}$.  Since
$h^{\mathrm{phys}}=R_{00}$,
$h_{\min}^{\mathrm{phys}}=\inf R_{00}=-3\sup(\dot H+H^2)$.  The threshold
$\theta_0^2=9H_0^2>-3h_{\min}^{\mathrm{phys}}=9\sup(\dot H+H^2)$ is
$H_0^2>\sup(\dot H+H^2)$, and
$C_{\mathrm{phys}}=-\!3h_{\min}^{\mathrm{phys}}=9\sup(\dot H+H^2)$.  The
bound is (3.5) with $-\theta_0=3|H_0|$ and
$c_0=1-\max(C_{\mathrm{phys}},0)/\theta_0^2$. $\square$

**Remark 4.5 (exact de Sitter saturation and rigidity).**  Contracting de Sitter
has $H\equiv-H_{\mathrm{dS}}<0$ with $H_{\mathrm{dS}}^2=\Lambda/3$, so
$R_{00}=-3H_{\mathrm{dS}}^2$ is constant and
$$
h_{\min}^{\mathrm{phys}}=-3H_{\mathrm{dS}}^2,\qquad
C_{\mathrm{phys}}=9H_{\mathrm{dS}}^2
=\theta_0^2\quad(\theta_0=-3H_{\mathrm{dS}}).
\tag{4.13}
$$
Thus contracting de Sitter sits exactly at the boundary $C=u_0^2$ of
Theorem 3.1; indeed $\theta\equiv-3H_{\mathrm{dS}}$ is an exact stationary
solution because ${}^C D^\alpha\theta=0$ and the right side of (1.1) vanishes.
This is consistent with the archived FLRW rigidity theorem
`smy57uud3/m7`, which shows that the only smooth FLRW histories solving (1.1)
with its geometric Ricci curvature are constant-$H$ (de Sitter/static) ones:
the strict inequality of Corollary 4.4 selects precisely the boundary excluded
by rigidity.  In particular no nonconstant smooth exact FLRW solution is
claimed here; Corollary 4.4 is a kinematic focusing criterion for the model
(1.1) with the geometric FLRW Ricci coefficient.

---

## 5. Scope, limitations, and open points

1. **Sufficient pointwise lower bound, not an exact time-dependent threshold.**
   Theorem 3.1 uses only $h\ge h_{\min}$.  For genuinely time-dependent $h$ the
   exact basin boundary of (1.7) may be larger or smaller than the constant
   worst-case value $C=u_0^2$; we do not claim necessity for time-dependent
   coefficients.  What is proved is sharp in the constant-scalar subclass
   (Corollary 4.2), and covers arbitrary continuous time-dependent
   shear/rotation/Ricci coefficients satisfying the bound (3.1).
2. **Equality case for nonconstant $h$.**  The case $C=u_0^2$ with
   time-dependent $h\ge h_{\min}$ is not classified here.  For constant
   coefficients it is the stationary solution of `smy54b9w9/m4` and of
   Corollary 4.2.
3. **Kinematic model.**  Equation (1.1) is the controlled Caputo deformation of
   Part II; it is not derived from a covariant fractional action or from
   Bianchi identities.  The Einstein-sourced matter corollary is an algebraic
   substitution of $R_{\mu\nu}u^\mu u^\nu$ for a perfect fluid; it does not claim
   a new generally covariant field equation.
4. **Signature and conventions.**  We use signature $-+++$, real vorticity and
   shear with $\sigma_{\mu\nu}\sigma^{\mu\nu}\ge0$,
   $\omega_{\mu\nu}\omega^{\mu\nu}\ge0$, as in the archive.
5. **Orders $\alpha>1$, variable-order operators, non-smooth congruences, and
   the coupled Bianchi problem are not treated.**  No literature-priority
   claim is made.

---

## 6. Deterministic verification

The script `verify.py` (Python 3 with SymPy and NumPy, plus mpmath-series
checks) performs deterministic checks whose complete saved output is
`verify_output.txt` ending in `ALL CHECKS PASSED`:

1. **Symbolic identities (SymPy).**
   - the dimensionless physical equivalence $C=-3\ell^2h_{\min}$,
     $c_0=1-\max(C,0)/(\ell^2\theta_0^2)$ and the equivalence of
     $C_{\mathrm{phys}}<\theta_0^2$ with the critical rotation inequality
     $w_*^2<s_*^2+R_*/2+\theta_0^2/6$;
   - $C_{\mathrm{phys}}=-3(2s^2-2w^2+R)$;
   - $R_{00}=-3\ddot a/a=-3(\dot H+H^2)$ in FLRW;
   - the perfect-fluid identity
     $R_{\mu\nu}u^\mu u^\nu=4\pi G(\rho+3p)-\Lambda$;
   - the de Sitter saturation $C=u_0^2$;
   - the classical $\alpha=1$ autonomous exact blow-up time
     $\frac{3}{2\sqrt C}\log\frac{u_0+\sqrt C}{u_0-\sqrt C}$ and its
     derivative identity.
2. **High-precision constants (mpmath, 60 digits).** Positivity of
   $C_\alpha=\Gamma(2\alpha)/\Gamma(\alpha)$ on a grid of $\alpha\in(0,1]$,
   the exact values $C_1=1$, $C_{1/2}=1/\sqrt\pi$, and at $\alpha=1$ the
   domination of the exact autonomous Riccati blow-up time by the bound (3.9).
3. **Fractional predictor–corrector solutions.** A deterministic PECE scheme
   for Caputo initial-value problems is first validated against the
   Mittag–Leffler series solutions of ${}^C D^\alpha y=-y$; then:
   - for constant $h\equiv-M$ ($M=1$, $u_0=2$, $C=3$), the numerical solution
     blows up before the rigorous bound (3.4) for
     $\alpha=0.5,0.75,0.9,1.0$;
   - at the archived rotation-free normalization $M=0$, $u_0=1$, the numerical
     blow-up times reproduce the archived values of Part II Remark (iv) to
     within $0.03$ for $\alpha=0.5,0.75,0.9,1.0$;
   - for $u_0<\sqrt C$ the solution remains in $|u|<\sqrt C$ for all sampled
     time, and at $u_0=\sqrt C$ the constant stationary solution is reproduced;
   - for time-dependent $h(x)=h_{\min}+$ nonnegative terms and for a
     time-dependent shear/rotation realization satisfying the bounds of
     Corollary 4.1, the numerical solution stays above the autonomous
     comparison solution and blows up earlier than it, and both blow up before
     the bound (3.4);
   - contracting de Sitter saturation and its two perturbed sides
     ($u_0>\sqrt C$ blow-up, $u_0<\sqrt C$ global trapping) are checked.
4. **Exact barrier identities.** Direct numerical quadrature checks the
   Caputo power identity used in the archived barrier Lemma and the positivity
   of the Gamma constants.

The analytic proof is primary; the numerical checks are deterministic
corroboration.

---

## 7. Relation to archived work

The model equation (1.1), its dimensionless reduction (1.4), the definitions
of the Caputo operator, and the classical finite-time focusing problem are
taken from Part II of `results/fractional_general_relativity_findings.tex`
(equation `(p2:eq:fracray)`, Lemma 4.1, Theorem 4.2, and Open point 4 on
rotation/shear thresholds).  The exact sharp rotation/shear threshold in the
**constant-scalar class** was proved in
`results/fractional_general_relativity_findings_ii/swarm_smy54b9w9_m4/report.md`
(Theorem 1 and Corollary 1); its Limitation 1 explicitly states that
time-dependent shear/rotation invariants require a genuinely non-autonomous
Caputo comparison theory and that its threshold (12) is not claimed for that
case.  The present report supplies that comparison theory (Lemmas 2.1–2.2),
proves the non-autonomous Theorem 3.1 with explicit constants, and derives the
time-dependent critical rotation/shear, perfect-fluid and FLRW corollaries.
The FLRW rigidity theorem `smy57uud3/m7` is used only in Remark 4.5 to explain
the status of exact FLRW solutions; no archived theorem is re-proved as a
main result and no claim of literature priority is made.  Details of archived
inputs versus new material are separated in `sources.md`.
