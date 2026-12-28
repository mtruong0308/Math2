# Light rings of the equal-mass, equal-charge Harrison two-rod family and its Majumdar–Papapetrou limit

**Status key.** (A) archived input used; (P) proved/derived here; (C) deterministic exact/high-precision verification in `verify.py`; (L) classical tool; (O) limitation / not claimed.

| Item | Where | Status |
|---|---|---|
| Static electrovacuum optical criterion and exact Hessian trace formula | §2 | (P)+(C) |
| Finite charged equal-mass equatorial reduction to $t^2=f_\kappa(u)$ | §3.1 | (P)+(C) |
| Unimodality, exact critical separation $d_c(\sigma)$, complete equatorial count | §3.2–3.3 | (P)+(C) |
| Exact radial/vertical Hessian formulas and signs | §3.4 | (P)+(C) |
| Near-merger outer and inner equatorial series | §4 | (P)+(C) |
| Full photon-ring classification in the Majumdar–Papapetrou extremal limit | §5 | (P)+(C) |
| Scope, limitations, non-claims | §6 | (O) |
| Deterministic checks | `verify.py`, `verify_output.txt` | (C) |

All conventions are those of the archived Harrison two-rod family (A: `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m7/report.md`) and the archived neutral optical analysis (A: `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m8/report.md`). We use $G=c=1$.

---

## 1. The charged two-rod metric and its optical radius

For the equal-mass, common-charge Harrison family let

$$m_1=m_2=m>0,\qquad q_1=q_2=vm,\qquad v\in(-1,1),$$
$$\sigma:=\sqrt{1-v^2}\in(0,1],\qquad
\kappa:=\frac{1-\sigma}{1+\sigma}\in[0,1).\tag{1}$$

Equivalently, if $v=\tanh\alpha$, then $\sigma=\operatorname{sech}\alpha$ and $\kappa=\tanh^2(\alpha/2)$. The metric is

$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],\qquad A=\Phi\,dt,\tag{2}$$

with (A, m7) seed rod masses $\mu=\sigma m$ and rods
$I_1=[-d/2-2\mu,-d/2]$, $I_2=[d/2,d/2+2\mu]$. Away from rods and axes,

$$e^{2U}=\frac{(1-\kappa)^2y}{(1-\kappa y)^2},\qquad
\Phi=\frac{\pm\sqrt{\kappa}\,(1-y)}{1-\kappa y},\qquad
\gamma=\gamma_0,\qquad y:=e^{2U_0},\tag{3}$$

where $U_0$ is the archived neutral two-rod Weyl potential and $\gamma_0$ its vacuum Weyl function. The sign of $\Phi$ is immaterial for the metric and light rings. The neutral limit is $\sigma=1$, $\kappa=0$; the extremal limit is $\sigma\to0$, $\kappa\to1$.

Define the optical radius

$$\boxed{\begin{aligned}
w(\rho,z)&:=\rho\,e^{-2U(\rho,z)}
=\rho\,\frac{(1-\kappa y)^2}{(1-\kappa)^2y}\\
&=\rho\,e^{-2U_0}\,\frac{(1-\kappa y)^2}{(1-\kappa)^2}
=\rho\,\frac{(1-\kappa y)^2}{(1-\kappa)^2}
\prod_{i=1,2}\frac{S_i+2\mu}{S_i-2\mu}.
\end{aligned}}\tag{4}$$

Here the last product is the archived neutral factor $e^{-2U_0}=\prod_{i=1,2}(S_i+2\mu)/(S_i-2\mu)$; Harrison leaves the rod endpoints unchanged but multiplies $e^{-2U_0}$ by the extra factor $(1-\kappa y)^2/(1-\kappa)^2$, which equals $1$ at infinity ($y=1$) and on the neutral slice ($\kappa=0$), and is not identically $1$ for charged solutions. As before, $w^2=g_{\phi\phi}/(-g_{tt})$.

Let

$$\Delta_2:=\partial_\rho^2+\partial_z^2,\qquad
\Delta_{\rm cyl}:=\partial_\rho^2+\frac1\rho\partial_\rho+\partial_z^2.\tag{5}$$

---

## 2. Static electrovacuum light-ring criterion and trace identity

### Theorem 1 (circular null geodesics in the charged Weyl family)

(a) A circle $\rho=\rho_0>0$, $z=z_0$ outside rods and strut is the image of a null geodesic iff

$$\boxed{\ \partial_\rho\ln w=0,\qquad \partial_z\ln w=0.\ }\tag{6}$$

Its impact parameter is $|L/E|=w(\rho_0,z_0)$.

(b) For the Harrison family (3), put $f'(U_0):=dU/dU_0=(1+\kappa y)/(1-\kappa y)>0$. Then (6) is equivalent to

$$\boxed{\ U_{0,z}=0,\qquad
\rho\,U_{0,\rho}=\frac{1-\kappa y}{2(1+\kappa y)}.\ }\tag{7}$$

(c) At every solution of (6) away from charges,

$$\boxed{\ \Delta_2\ln w=-2e^{-2U}\big(\Phi_\rho^2+\Phi_z^2\big).\ }\tag{8}$$

On a solution with $z=0$ (so $\Phi_z=0$ in the Harrison family), (8) simplifies to

$$\boxed{\ \partial_\rho^2\ln w+\partial_z^2\ln w
=-\frac{2\kappa y}{\rho^2(1+\kappa y)^2}.\ }\tag{9}$$

In particular the archived neutral trace-zero identity is recovered at $\kappa=0$, while for every $\kappa>0$ the transverse trace at an equatorial light ring is strictly negative.

### Proof

(a) The null-geodesic Lagrangian is

$$\mathcal L=\tfrac12\Big[-e^{2U}\dot t^{\,2}
+e^{-2U+2\gamma}(\dot\rho^{\,2}+\dot z^{\,2})
+e^{-2U}\rho^2\dot\phi^{\,2}\Big].$$

For constant $\rho,z$ the null constraint gives $E:=e^{2U}\dot t=\rho\dot\phi$ and $L:=e^{-2U}\rho^2\dot\phi=wE$; the Euler–Lagrange equations reduce to
$\partial_\rho\ln w=0$, $\partial_z\ln w=0$. This is identical to the archived derivation (A, m8) and uses only $g_{tt}$ and $g_{\phi\phi}$.

(b) Write $W=\ln w=\ln\rho-2U$. Since $y=e^{2U_0}$ and $dU/dU_0=(1+\kappa y)/(1-\kappa y)$,

$$\partial_x W=\delta_{x\rho}\frac1\rho
-2\frac{1+\kappa y}{1-\kappa y}\,U_{0,x}\qquad(x=\rho,z).$$

Because $(1+\kappa y)/(1-\kappa y)>0$, $\partial_zW=0\iff U_{0,z}=0$, and the $\rho$ equation becomes (7).

(c) From (3) and the archived electrovacuum equation
$\Delta_{\rm cyl}U=e^{-2U}(\Phi_\rho^2+\Phi_z^2)$ (A, m7), at a solution of (6) one has $U_\rho=1/(2\rho)$. Therefore

$$\Delta_2\ln w=-\frac1{\rho^2}-2(U_{\rho\rho}+U_{zz})
=-\frac1{\rho^2}-2\left(e^{-2U}|\nabla\Phi|^2-\frac{U_\rho}{\rho}\right)
=-2e^{-2U}|\nabla\Phi|^2.$$

For the Harrison family, differentiating (3) with respect to $U_0$ gives

$$e^{-2U}\Big(\frac{d\Phi}{dU_0}\Big)^2=\frac{4\kappa y}{(1-\kappa y)^2}.$$

At $z=0$, $U_{0,z}=0$ and (7) give $U_{0,\rho}^2=(1-\kappa y)^2/[4\rho^2(1+\kappa y)^2]$, so

$$e^{-2U}\Phi_\rho^2
=\frac{4\kappa y}{(1-\kappa y)^2}U_{0,\rho}^2
=\frac{\kappa y}{\rho^2(1+\kappa y)^2},$$

which yields (9). $\square$

**Remark (contrast with the neutral saddle theorem).** In vacuum ($\kappa=0$), (9) plus a nonzero Hessian forces eigenvalues $\pm\lambda$, so every nondegenerate neutral light ring is a saddle. In the charged family the trace is strictly negative at every equatorial light ring with $\kappa>0$; a charged equatorial light ring may therefore be a saddle or a two-dimensional maximum of $\ln w$, and the neutral monkey-saddle interpretation of the critical separation does not carry over unchanged. The exact curvatures are given in Proposition 2 below.

---

## 3. Exact equatorial classification for finite charge

Assume $m_1=m_2=m$ and put

$$t:=1+\frac{d}{2\mu}=1+\frac{d}{2\sigma m}\ge1,\qquad
\varepsilon:=t-1=\frac{d}{2\sigma m}.\tag{10}$$

The reflection symmetry $z\mapsto-z$ makes $\partial_z\ln w=0$ automatic on $z=0$. In the prolate coordinate $u$ of either equal rod, restricted to $z=0$,

$$\xi_1=\xi_2=u,\qquad
\rho^2=\mu^2\,\frac{(u^2-1)(u^2-t^2)}{u^2},\qquad
y=\Big(\frac{u-1}{u+1}\Big)^2,\qquad u\ge t.\tag{11}$$

The exterior equator is $u>t\ge1$ (at $u=t$ one has $\rho=0$).

### 3.1 Reduction to a one-variable rational equation

Define for $u>1$, $t\ge1$, $0\le\kappa<1$

$$\boxed{\
f_\kappa(u):=
\frac{u^3\big[(4-u)+\kappa\,y\,(u+4)\big]}
{(4u-1)+\kappa\,y\,(4u+1)},\qquad
y=\Big(\frac{u-1}{u+1}\Big)^2.\ }\tag{12}$$

Equivalently, with

$$N(u,\kappa):=(4-u)(u+1)^2+\kappa(u-1)^2(u+4),$$
$$D(u,\kappa):=(4u-1)(u+1)^2+\kappa(u-1)^2(4u+1),\tag{13}$$

one has

$$f_\kappa(u)=\frac{u^3N(u,\kappa)}{D(u,\kappa)}.\tag{14}$$

**Proposition 1 (equatorial critical equation).**

On $z=0$ the critical condition $\partial_\rho\ln w=0$ is equivalent to

$$\boxed{\ f_\kappa(u)=t^2.\ }\tag{15}$$

Equivalently, with $P_0(u,t):=u^4-4u^3+4t^2u-t^2$,

$$\boxed{\ P_0(u,t)(1+\kappa y)-2\kappa y\,(u^4-t^2)=0.\ }\tag{16}$$

*Proof.* Using (11), $\rho\partial_\rho\ln w
=(\partial_u\ln w)/(\partial_u\ln\rho)$. Direct differentiation gives

$$\rho\partial_\rho\ln w
=\frac{(1+\kappa y)P_0/(u^4-t^2)-2\kappa y}{1-\kappa y}.\tag{17}$$

Setting this to zero gives (16). Clearing the positive denominator in (12) shows that (16) is equivalent to
$t^2=f_\kappa(u)$ times the positive factor $D(u,\kappa)/(u+1)^2$. $\square$

Note that $D(u,\kappa)=(4u-1)(u+1)^2+\kappa(u-1)^2(4u+1)>0$ for all $u>1$, $\kappa\ge0$.

### 3.2 Unimodality of $f_\kappa$

**Lemma 1 (positivity domain).** For every $\kappa\in[0,1)$:

1. $N(u,\kappa)=(\kappa-1)u^3+2(\kappa+1)u^2+7(1-\kappa)u+4(\kappa+1)$ has exactly one positive root $u_0(\kappa)$; moreover $u_0(0)=4$ and $u_0(\kappa)>4$ for $\kappa>0$.
2. $N(u,\kappa)>0$ for $1\le u<u_0(\kappa)$ and $N(u,\kappa)<0$ for $u>u_0(\kappa)$.
3. Hence $f_\kappa(u)>0$ exactly on $1<u<u_0(\kappa)$, with
   $$f_\kappa(1)=1,\qquad \lim_{u\to u_0(\kappa)^-}f_\kappa(u)=0. \tag{18}$$

*Proof.* The coefficients of $N$ in descending powers are
$[\,\kappa-1,\;2(\kappa+1),\;7(1-\kappa),\;4(\kappa+1)\,]$. For $0\le\kappa<1$ there is exactly one sign change, so Descartes' rule gives at most one positive root; $N(0,\kappa)=4(\kappa+1)>0$ and the leading coefficient is negative, so there is exactly one. Also $N(1,\kappa)=12>0$ and $N(4,\kappa)=72\kappa\ge0$, strict for $\kappa>0$. The sign statements follow from the unique crossing and the leading negative sign. $\square$

**Lemma 2 (derivative and unique maximum).** Put $s:=u+1/u>2$ and

$$E(s,\kappa):=-3(s-3)(s+2)^2+22\kappa(s-2)(s+2)
+3\kappa^2(s-2)^2(s+3).\tag{19}$$

Then

$$\boxed{\ f_\kappa'(u)=\frac{4u^5}{D(u,\kappa)^2}\,E\!\left(u+\frac1u,\kappa\right).\ }\tag{20}$$

For every $\kappa\in[0,1)$, $E(s,\kappa)=0$ has exactly one root $s_*(\kappa)>2$. Consequently $f_\kappa$ is strictly increasing on $(1,u_*(\kappa))$ and strictly decreasing on $(u_*(\kappa),u_0(\kappa))$, where

$$\boxed{\ u_*(\kappa):=\frac{s_*(\kappa)+\sqrt{s_*(\kappa)^2-4}}2>1.\ }\tag{21}$$

*Proof.* Direct differentiation gives (20). Let $x:=s-2>0$. Then

$$E(x+2,\kappa)=\underbrace{-3(1-\kappa^2)}_{<0}x^3
+\underbrace{(15\kappa^2+22\kappa-21)}_{=:a}x^2
+\underbrace{(88\kappa-24)}_{=:b}x+48.\tag{22}$$

Since $E(0,\kappa)=48>0$ and the leading coefficient is negative, there is at least one positive root. To count sign changes: if $b<0$ then $\kappa<3/11$ and
$a\le 15(3/11)^2+22(3/11)-21=-1680/121<0$; hence $a\ge0$ implies $b\ge0$. Therefore the signs in descending order are always one of
$[-,+,+,+]$, $[-,-,+,+]$, $[-,-,-,+]$ (or the first with $a$ or $b$ zero), each with exactly one sign change. Descartes' rule gives exactly one root $x_*>0$, so exactly one $s_*=x_*+2>2$. Since $D>0$ and $u^5>0$, (20) yields the monotonicity. $\square$

**Lemma 3 (comparison identities).** For $u>1$ and $\kappa\in[0,1)$,

$$\boxed{\ f_\kappa(u)-u^2
=\frac{u^2(u^2-1)\big[\kappa(u-1)^2-(u+1)^2\big]}{D(u,\kappa)}<0.\ }\tag{23}$$

In particular at $u=t>1$,

$$\boxed{\ f_\kappa(t)-t^2<0.\ }\tag{24}$$

*Proof.* (23) is an exact algebraic factorization; the bracket is negative because
$\kappa(u-1)^2\le(u-1)^2<(u+1)^2$. Evaluating at $u=t$ gives (24). $\square$

### 3.3 Complete equatorial root classification and critical separation

Define

$$\boxed{\ t_c(\kappa):=\sqrt{f_\kappa(u_*(\kappa))}>1,\qquad
d_c(\sigma):=2\sigma m\big(t_c(\kappa)-1\big),\quad
\kappa=\frac{1-\sigma}{1+\sigma}.\ }\tag{25}$$

The inequality $t_c>1$ follows from $f_\kappa(u_*)>f_\kappa(1)=1$, and Lemma 3 gives $t_c<u_*$.

**Theorem 2 (equatorial light rings for $0<\sigma\le1$).**

1. **$d=0$ ($t=1$).** The point $u=1$ has $\rho=0$ and is not a circle. There is exactly one equatorial light ring, at the unique root $u_R>u_*$ of $f_\kappa(u)=1$. Setting
   $$\boxed{\ \xi:=\frac{1+\sqrt{1+8\sigma^2}}{2\sigma},\qquad
   u_R=\xi+\sqrt{\xi^2-1},\ }\tag{26}$$
   this ring has
   $$\boxed{\ \frac{\rho_R}{m}=2\sigma\sqrt{\xi^2-1},\qquad
   \frac{b_R}{m}=\frac{2(1+\sigma\xi)^2}{\sigma\sqrt{\xi^2-1}}.\ }\tag{27}$$
   It is the unique Reissner–Nordström photon ring of the touching-rod limit.
2. **$0<d<d_c(\sigma)$ equivalently $1<t<t_c(\kappa)$.** There are exactly two equatorial light rings, with prolate roots
   $$\boxed{\ t<u_-(\kappa,t)<u_*(\kappa)<u_+(\kappa,t)<u_0(\kappa).\ }\tag{28}$$
3. **$d=d_c(\sigma)$ equivalently $t=t_c(\kappa)$.** The two roots coalesce into one double root $u=u_*(\kappa)$.
4. **$d>d_c(\sigma)$ equivalently $t>t_c(\kappa)$.** There is no equatorial light ring.

*Proof.* At $t=1$, substituting $u=\xi+\sqrt{\xi^2-1}$ (so $\xi=(u+1/u)/2$) into the numerator of $f_\kappa(u)-1$ reduces the equation to
$$(1-\kappa)\xi^2-(1+\kappa)\xi-2(1-\kappa)=0
\iff \sigma\xi^2-\xi-2\sigma=0,$$
whose only root $\xi\ge1$ is (26). Since $f_\kappa$ rises from $1$ to $f_\kappa(u_*)>1$ and then falls to $0$, this root satisfies $u_R>u_*$ and is unique.

For $1<t<t_c$, Lemma 3 gives $f_\kappa(t)<t^2$, while $f_\kappa(u_*)>t^2$ and $t<t_c<u_*$. On the increasing interval $(t,u_*)$ the intermediate value theorem and strict monotonicity give one root $u_-$; on $(u_*,u_0)$, where $f_\kappa$ strictly decreases from $f_\kappa(u_*)>t^2$ to $0$, there is one root $u_+$. For $t=t_c$ the maximum equals $t^2$, giving the double root $u_*$. For $t>t_c$, $f_\kappa(u)\le t_c^2<t^2$ for all $u$, so no root exists. $\square$

**Limits of the critical separation.**

- Neutral limit $\kappa\to0$ ($\sigma\to1$): $s_*=3$, $u_*=\varphi^2$ with $\varphi=(1+\sqrt5)/2$, $t_c=\varphi$, and
  $$d_c(1)=2m(\varphi-1)=(\sqrt5-1)m,$$
  recovering the archived neutral critical separation.
- Extremal limit $\kappa\to1$ ($\sigma\to0$): writing $\delta=1-\kappa\to0$ and $s=Y/\delta$, the leading balance in (19) is $-6Y^3+16Y^2=0$, hence $Y\to8/3$. Thus
  $$u_*(\kappa)\sim\frac{4}{3\sigma},\qquad
  t_c(\kappa)\sim\frac{4}{3\sqrt6\,\sigma},\qquad
  \boxed{\ \lim_{\sigma\to0}d_c(\sigma)=\frac{8}{3\sqrt6}m=\frac{4\sqrt6}{9}m.\ }\tag{29}$$
  This value agrees with the equatorial Majumdar–Papapetrou coalescence found independently in §5.

### 3.4 Exact Hessian curvatures

At an equatorial critical point, symmetry gives $\partial_\rho\partial_z\ln w=0$. Put

$$A_0(u,\kappa):=(u+1)^2-\kappa(u-1)^2>0,\qquad
B_0(u,\kappa):=(u+1)^2+\kappa(u-1)^2>0. \tag{30}$$

**Proposition 2 (exact equatorial Hessian).** At every root $u>1$ of (15), with $s=u+1/u$ and $E$ as in (19),

$$\boxed{\
\partial_\rho^2\ln w
=-\frac{D(u,\kappa)\,u^2\,E(s,\kappa)}
{4\mu^2(u-1)^2(u+1)^2A_0(u,\kappa)B_0(u,\kappa)^2},\ }\tag{31}$$

and

$$\boxed{\
\partial_z^2\ln w
=-\frac{2\kappa y}{\rho^2(1+\kappa y)^2}-\partial_\rho^2\ln w.\ }\tag{32}$$

Consequently:

- on the branch $u_+>u_*$ (where $E<0$), $\partial_\rho^2\ln w>0$ and, since the trace is negative, $\partial_z^2\ln w<0$: a saddle;
- on the branch $u_-<u_*$ (where $E>0$), $\partial_\rho^2\ln w<0$; its vertical curvature is given exactly by (32);
- at the coalescence $u=u_*$, $\partial_\rho^2\ln w=0$, while for $\kappa>0$
  $\partial_z^2\ln w=-2\kappa y/[\rho^2(1+\kappa y)^2]<0$; for $\kappa=0$ both vanish, recovering the archived neutral monkey saddle.

*Proof.* For $G:=\rho\partial_\rho\ln w$, at a root $G=0$,
$\partial_\rho^2\ln w=G_\rho/\rho=2G_u/[\rho^2\,d\ln\rho^2/du]$. Substituting $t^2=f_\kappa(u)$ and simplifying gives (31). Equation (32) is (9) minus (31). The sign conclusions follow from the sign of $E$ established in Lemma 2. $\square$

---

## 4. Near-merger equatorial expansions

Fix $\sigma\in(0,1]$ and let $\varepsilon=d/(2\sigma m)=t-1\to0$.

### 4.1 Outer ring

Let $U:=u_R$ and $\xi$ be given by (26), so $U=\xi+\sqrt{\xi^2-1}$ and $\kappa=\kappa(U)$ from $f_\kappa(U)=1$. Then

$$\boxed{\ u_+(\varepsilon)=U-\frac{4U^3}{U^4+10U^2+1}\,\varepsilon+O(\varepsilon^2),\ }\tag{33}$$

and

$$\begin{aligned}
\frac{\rho_+(\varepsilon)}m
&=\frac{2(U^2-1)(U^2+1)}
{(U^2-2U-1)(U^2+2U-1)}
+\rho_1(U)\,\varepsilon+O(\varepsilon^2),\\
\rho_1(U)&=-\frac{2(U^2+1)(5U^4+14U^2+1)}
{(U^2-2U-1)(U^2+2U-1)(U^4+10U^2+1)},\\[1ex]
\frac{b_+(\varepsilon)}m
&=\frac{8(U-1)^3(U+1)^3}
{(U^2+1)(U^2-2U-1)(U^2+2U-1)}
+b_1(U)\,\varepsilon+O(\varepsilon^2),\\
b_1(U)&=-\frac{8(U^2-1)^2}
{(U^2+1)(U^2-2U-1)(U^2+2U-1)}.
\end{aligned}\tag{34}$$

At $\varepsilon=0$ these reduce to the simpler expressions (27). The denominators are positive because $U>2+\sqrt3>1+\sqrt2$ for $0<\sigma\le1$.

### 4.2 Inner ring

The inner root near $u=1$ expands as

$$\begin{aligned}
u_-(\varepsilon)
&=1+\frac32\varepsilon+\frac38\varepsilon^2
+\frac{9(3\sigma-1)}{16(\sigma+1)}\varepsilon^3
+\frac{3}{128}\varepsilon^4\\
&\qquad+\frac{3(727\sigma^2-418\sigma+79)}{256(\sigma+1)^2}\varepsilon^5+O(\varepsilon^6),
\end{aligned}\tag{35}$$

and therefore

$$\begin{aligned}
\frac{\rho_-(\varepsilon)}m
&=\sqrt3\,\sigma\,\varepsilon
+\frac{\sqrt3\,\sigma(5\sigma-1)}{2(\sigma+1)}\,\varepsilon^3
-\frac{\sqrt3\,\sigma(5\sigma-1)}{2(\sigma+1)}\,\varepsilon^4\\
&\qquad+\frac{3\sqrt3\,\sigma(38\sigma^2-9\sigma+1)}{8(\sigma+1)^2}\,\varepsilon^5+O(\varepsilon^6),
\end{aligned}\tag{36}$$

while the impact parameter is

$$\begin{aligned}
\frac{b_-(\varepsilon)}m
&=\frac{4\sqrt3(\sigma+1)^2}{9\sigma}\,\varepsilon^{-1}
+\frac{4\sqrt3(\sigma+1)^2}{9\sigma}
+\frac{\sqrt3(\sigma+1)(7\sigma-2)}{9\sigma}\,\varepsilon
+0\cdot\varepsilon^2\\
&\qquad+\frac{\sqrt3(56\sigma^2-35\sigma+8)}{48\sigma}\,\varepsilon^3
+O(\varepsilon^4).
\end{aligned}\tag{37}$$

In particular, since $\varepsilon=d/(2\sigma m)$,

$$\boxed{\ \rho_-=\frac{\sqrt3}{2}d+O(d^3)\quad(\text{no }d^2\text{ term}),\qquad
b_-=\frac{8\sqrt3(\sigma+1)^2m^2}{9d}+O(1).\ }\tag{38}$$

*Derivation.* Substitution of (35) into $f_\kappa(u)-(1+\varepsilon)^2=0$ with $\kappa=(1-\sigma)/(1+\sigma)$ gives (35) coefficient by coefficient; then use
$\rho/m=\sigma\sqrt{(u^2-1)(u^2-t^2)}/u$ and
$b/m=(\rho/m)(1-\kappa y)^2/[(1-\kappa)^2y]$. For (33)–(34), differentiate the implicit equation $f_\kappa(u)=(1+\varepsilon)^2$ at $\varepsilon=0$, using $f_\kappa(U)=1$ and the rational relation
$\kappa(U)=(U+1)^2(U^2-4U+1)/[(U-1)^2(U^2+4U+1)]$. All coefficients are checked exactly in `verify.py`. $\square$

**Noncommuting limits.** The expansion (35)–(37) is at fixed $\sigma>0$; its coefficients contain powers of $\sigma^{-1}$ (already visible in (37)). Taking $\varepsilon\to0$ first and then $\sigma\to0$ is therefore not the same operation as taking $\sigma\to0$ at fixed physical separation $d>0$, which is the Majumdar–Papapetrou limit treated independently in §5.

---

## 5. Full photon-ring classification in the Majumdar–Papapetrou limit

Now fix $d>0$ and let $\sigma\to0$ at fixed physical mass $m$. By the archived Theorem 4 of m7, on compact sets away from the shrinking rods the metric and potential tend to the equal-mass two-centre Majumdar–Papapetrou (MP) solution

$$ds^2=-H^{-2}dt^2+H^2(d\rho^2+dz^2+\rho^2d\phi^2),\qquad
H=1+\frac{m}{R_1}+\frac{m}{R_2},\tag{39}$$

where $R_{1,2}=\sqrt{\rho^2+(z\pm a)^2}$ and $a=d/2$. In this limit $\gamma\to0$ and $\Phi\to1-1/H$; the optical radius is

$$w=\rho\,e^{-2U}=\rho H^2.\tag{40}$$

Let

$$\lambda:=\frac{m}{a}=\frac{2m}{d}>0.\tag{41}$$

Use prolate coordinates around the two centres:

$$z=a\xi\eta,\qquad
\rho=a\sqrt{(\xi^2-1)(1-\eta^2)},\qquad
\xi>1,\quad |\eta|<1.\tag{42}$$

Then $R_1=a(\xi+\eta)$, $R_2=a(\xi-\eta)$ (up to interchanging $1,2$), and

$$H=1+\frac{2\lambda\xi}{\xi^2-\eta^2}.\tag{43}$$

Thus $w/a=\sqrt{(\xi^2-1)(1-\eta^2)}\,H^2$.

### 5.1 Critical equations

Write $D:=\xi^2-\eta^2$. Direct differentiation gives

$$\partial_\eta\ln w
=\eta\left[-\frac{1}{1-\eta^2}+\frac{8\lambda\xi}{D^2H}\right],\tag{44a}$$

$$\partial_\xi\ln w
=\frac{\xi}{\xi^2-1}-\frac{4\lambda(\xi^2+\eta^2)}{D^2H}.\tag{44b}$$

### 5.2 Equatorial critical points ($\eta=0$)

Equation (44a) holds automatically. Equation (44b) becomes

$$\boxed{\ Q(\xi;\lambda):=\xi^3-2\lambda\xi^2+4\lambda=0,\qquad \xi>1.\ }\tag{45}$$

Its unique positive critical point is $\xi_m=4\lambda/3$, with

$$Q(\xi_m;\lambda)=4\lambda\left(1-\frac{8\lambda^2}{27}\right).\tag{46}$$

Define

$$\boxed{\ \lambda_c:=\frac{3\sqrt6}{4}.
\ }\tag{47}$$

Since $Q(1)=1+2\lambda>0$ and $Q\to+\infty$ as $\xi\to+\infty$:

- $0<\lambda<\lambda_c$: no positive root, hence no equatorial photon ring;
- $\lambda=\lambda_c$: one double positive root $\xi=\sqrt6$;
- $\lambda>\lambda_c$: exactly two positive roots, both $>1$, one in $(1,\xi_m)$ and one in $(\xi_m,\infty)$.

On a root of (45), $2\lambda=\xi^3/(\xi^2-2)$ and hence

$$H=\frac{\xi+2\lambda}{\xi}=\frac{2(\xi^2-1)}{\xi^2-2},\qquad
\boxed{\ \frac{w}{a}=\frac{4(\xi^2-1)^{5/2}}{(\xi^2-2)^2}.\ }\tag{48}$$

Both roots satisfy $\xi>\sqrt2$, so the denominator is positive.

### 5.3 Off-equatorial critical points ($\eta\ne0$)

Eliminating $\lambda$ between the two equations (44) gives the exact resultant relation

$$\boxed{\ 3\eta^2\xi^2-\eta^2+\xi^4-3\xi^2=0.\ }\tag{49}$$

Put $X:=\xi^2>1$, $Y:=\eta^2\in(0,1)$. Then (49) gives

$$Y=\frac{X(3-X)}{3X-1},\tag{50}$$

so necessarily $1<X<3$. Substitution into (44) gives

$$\boxed{\ \lambda=L(X):=\frac{2X^{3/2}(X-1)}{3X-1}.\ }\tag{51}$$

Moreover

$$L'(X)=\frac{\sqrt X\,(9X^2-8X+3)}{(3X-1)^2}>0,\tag{52}$$

because $9X^2-8X+3$ has discriminant $64-108=-44<0$. Thus $L$ is strictly increasing on $(1,3)$, with

$$\lim_{X\to1^+}L(X)=0,\qquad
\lambda_o:=L(3)=\frac{3\sqrt3}{2}.\tag{53}$$

Therefore:

- $0<\lambda<\lambda_o$: exactly one $X\in(1,3)$, hence exactly one pair of critical points $\eta=\pm\sqrt{Y}$;
- $\lambda=\lambda_o$: $X=3$, $Y=0$; the pair meets the equator at $\xi=\sqrt3$;
- $\lambda>\lambda_o$: no off-equatorial critical point.

On the off-equatorial branch, $H=1+X$ and

$$\boxed{
\begin{aligned}
\frac{\rho}{a}&=(X-1)\sqrt{\frac{X+1}{3X-1}},\qquad
\frac{|z|}{a}=X\sqrt{\frac{3-X}{3X-1}},\\
\frac{w}{a}&=(1+X)^2(X-1)\sqrt{\frac{X+1}{3X-1}}.
\end{aligned}
}\tag{54}$$

### 5.4 Complete count and phase transitions

Define the physical separations

$$\boxed{\ d_o:=\frac{2m}{\lambda_o}=\frac{4m}{3\sqrt3},\qquad
d_{\rm MP}:=\frac{2m}{\lambda_c}=\frac{4\sqrt6}{9}m.\ }\tag{55}$$

Since $\lambda_c=3\sqrt6/4<\lambda_o=3\sqrt3/2$, one has $d_o<d_{\rm MP}$.

**Theorem 3 (all photon rings of the equal-mass two-centre MP solution).** For every $d>0$ the complete set of circular null geodesics away from the two point horizons is:

| Range of $d$ (equivalently $\lambda=2m/d$) | Equatorial ($\eta=0$) | Off-equatorial ($\eta\ne0$) | Total distinct circles |
|---|---:|---:|---:|
| $0<d<d_o$ ($\lambda>\lambda_o$) | 2 | 0 | 2 |
| $d=d_o$ ($\lambda=\lambda_o$) | 2 (one at $\xi=\sqrt3$ is transverse-branch point) | 0 separate | 2 |
| $d_o<d<d_{\rm MP}$ ($\lambda_c<\lambda<\lambda_o$) | 2 | 2 | 4 |
| $d=d_{\rm MP}$ ($\lambda=\lambda_c$) | 1 double root $\xi=\sqrt6$ | 2 | 3 (with multiplicity: $1+2$) |
| $d>d_{\rm MP}$ ($0<\lambda<\lambda_c$) | 0 | 2 | 2 |

At $d=d_o$ the off-equatorial branch bifurcates from the inner equatorial root $\xi=\sqrt3$: indeed $\partial_\eta^2\ln w=0$ there while the two $\eta\ne0$ solutions merge into $\eta=0$.

At $d=d_{\rm MP}$ the two equatorial roots coalesce at $\xi=\sqrt6$; the off-equatorial pair persists because $\lambda_c<\lambda_o$.

As $d\to\infty$ ($\lambda\to0$), the off-equatorial pair approaches the two isolated extremal photon rings: setting $\lambda\to0$ in (51) gives $X-1=\lambda+O(\lambda^2)$, and then (54) gives
$\rho\to a\lambda=m$, $z\to\pm a$, in agreement with the isolated extremal MP ring $\rho=m$ (solving $\partial_\rho[\rho(1+m/\rho)^2]=0$ around one extremal centre).

*Proof.* Equations (44a)–(44b) are necessary and sufficient for $\nabla w=0$ in the coordinate domain $\xi>1,|\eta|<1$, where the prolate map is a diffeomorphism. The cases $\eta=0$ and $\eta\ne0$ exhaust all solutions. For $\eta\ne0$, the resultant of the two polynomial equations with respect to $\lambda$ is a nonzero factor times (49); substitution of (50) into either equation gives (51), and conversely (50)–(51) satisfy both (44a)–(44b) identically. Strict monotonicity of $L$ and the explicit minimum (46) of $Q$ give the counts. Numerical residual checks at sample $\lambda$ are included in `verify.py`; they are confirmation, not the basis of the proof. $\square$

---

## 6. Scope, limitations and non-claims

**Proved here.**

- The general charged static-Weyl optical criterion (6)–(7) and the exact trace formula (8)–(9).
- For the finite equal-mass, equal-charge Harrison two-rod family (all $m>0$, $d>0$, $|v|<1$): complete classification of **equatorial** light rings (Theorem 2), the exact unimodality structure, the critical separation $d_c(\sigma)$, exact Hessian curvatures (Proposition 2), and near-merger inner/outer series.
- In the extremal Majumdar–Papapetrou limit, a **global** classification of all photon rings in the prolate domain, including off-plane rings and two distinct phase transitions $d_o<d_{\rm MP}$ (Theorem 3).

**Not claimed / open here.**

- For finite charge $0<\sigma\le1$ ($\kappa>0$), off-equatorial critical points are not globally classified here. Section 2 shows that the neutral trace-zero saddle theorem fails for $\kappa>0$, so the neutral phase structure cannot simply be imported; the MP limit shows that off-equatorial rings do occur there. A global finite-charge off-plane count remains outside this note.
- No unequal-mass or unequal-charge extension is proved; the family has $q_1/m_1=q_2/m_2=v$.
- No shadow, photon-region boundary, optical-image, or observational claim is made. $w$ is the angular-momentum-to-energy ratio of each circular null geodesic only.
- No nonlinear stability analysis is made; Hessian signs refer only to the reduced two-dimensional optical motion.
- The spacetime is static with a conical strut; no dynamical merger, radiation, numerical relativity, or entropy evolution is treated.
- No literature-priority claim is made.

---

## 7. Verification

`verify.py` uses only local SymPy and mpmath, with no network access, and prints deterministic output saved in `verify_output.txt`, ending in `ALL CHECKS PASSED`. It checks:

1. the corrected optical-radius identity (4), including the non-unit Harrison factor witness, the reduction (12)–(17), exact factorizations (23)–(24), derivative identity (20), the cubic (19)/(22), and the Hessian formulas (31)–(32);
2. the critical-separation root structure and high-precision root counts for sampled $\kappa$;
3. all near-merger coefficients (33)–(37), including conversion between $\kappa$ and $\sigma$ and numerical comparisons;
4. the MP equations (44a)–(44b), elimination relation (49), monotonicity of $L(X)$, thresholds (47),(53),(55), coordinate/impact formulas (48),(54), and sampled root residuals;
5. the neutral limit against the archived formulas and the extremal limit (29).
