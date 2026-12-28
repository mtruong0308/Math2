# Optical scalar curvature of the static neutral and charged two-rod Weyl spacetimes

**Member:** m2 (swarm `smy5xuv3v`).
**Status key:** (A) archived input used and cited; (P) proved/derived in this directory; (C) checked deterministically in `verify.py` → `verify_output.txt`; (L) classical elementary tool, no new literature-priority claim; (O) limitation / not claimed.

| Item | Location | Status |
|---|---|---|
| Static Weyl/electrovacuum metric, seed rods, Harrison family | §1; archived reports | (A) |
| Optical metric, exact 3D scalar curvature formula in Weyl variables | Lemma 1, §2 | (P)+(C) |
| Field-equation reduction and exact electrovacuum divergence identity | Lemma 2, §2 | (P)+(C) |
| Exact sign theorem for the optical scalar curvature of the Harrison family | Theorem 3, §2 | (P)+(C) |
| Exact optical scalar curvature on the gap axis, zero/end-point values | Prop. 4, §3 | (P)+(C) |
| Infinity asymptotic, outer-axis formula and horizon remark | Prop. 5, §4 | (P)+(C) |
| Uniform near-merger boundary-layer profile (neutral and charged) | Theorem 6, §5 | (P)+(C) |
| Extremal two-centre Majumdar–Papapetrou optical scalar flatness | Prop. 7, §6 | (P)+(C) |
| Scope, limitations, separation of inputs | §7 | (O) |

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric electrovacuum Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\Big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\Big],
\qquad A=\Phi(\rho,z)\,dt,\qquad \rho>0. \tag{1.1}$$
The fixed $t$ slice has spatial metric
$$h_{ij}dx^idx^j:=e^{-2U}\Big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\Big]. \tag{1.2}$$
We use the **optical metric** on the orbit space of static observers,
$$\bar g_{ij}:=e^{-2U}h_{ij}
=e^{-4U}\Big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\Big]. \tag{1.3}$$
For a null curve the condition $ds^2=0$ gives $e^{2U}dt^2=h_{ij}dx^idx^j$, hence
$dt^2=\bar g_{ij}dx^idx^j$: null curves project to geodesics of $\bar g$ (elementary Fermat/Maupertuis principle; L). This motivates the optical curvature below; no lensing or shadow claim is made.

### The neutral seed and the charged Harrison family

Let $\mu_1,\mu_2>0$ and $d>0$, and put
$$I_1=\Big[-\frac d2-2\mu_1,-\frac d2\Big],\qquad
I_2=\Big[\frac d2,\frac d2+2\mu_2\Big],\qquad
M_0:=\mu_1+\mu_2 . \tag{1.4}$$
Let $(U_0,\gamma_0)$ be the neutral two-rod Weyl solution with rods (1.4), normalized by $\gamma_0\to0$ on the outer axis; thus for $U_0=\sum_{i=1,2}U_i$,
$$U_i=\frac12\ln\frac{r_{ia}+r_{ib}-2\mu_i}{r_{ia}+r_{ib}+2\mu_i},\qquad
\Delta_{\rm cyl}U_0=0, \tag{1.5}$$
$$\gamma_{0,\rho}=\rho\big(U_{0,\rho}^2-U_{0,z}^2\big),\qquad
\gamma_{0,z}=2\rho\,U_{0,\rho}U_{0,z}, \tag{1.6}$$
where $\Delta_{\rm cyl}:=\partial_\rho^2+\rho^{-1}\partial_\rho+\partial_z^2$ and
$r_{ia},r_{ib}$ are the distances to the rod endpoints. Put
$$y:=e^{2U_0}=e^{2(U_1+U_2)}. \tag{1.7}$$
These are archived inputs (A: `results/gr_findings/d1_two_rod/report.md`,
`results/two_black_hole_merger_findings/swarm_smy5jvgwv_m5/report.md`).

Let $\alpha>0$, $|v|=\tanh\alpha\in(0,1)$, $\sigma:=\operatorname{sech}\alpha\in(0,1]$,
$$C:=\cosh\frac\alpha2,\quad S:=\sinh\frac\alpha2,\quad
A_0:=C^2,\quad B_0:=S^2\quad(A_0-B_0=1),\quad k:=SC, \tag{1.8}$$
and define the Harrison parameter
$$t:=\frac{B_0}{A_0}=\tanh^2\frac\alpha2=\frac{1-\sigma}{1+\sigma}\in[0,1). \tag{1.9}$$
Then $A_0=(1-t)^{-1}$, $B_0=t(1-t)^{-1}$, and the charged Harrison two-rod solution is
$$e^{2U}=\frac{y}{(A_0-B_0y)^2}=\frac{(1-t)^2y}{(1-ty)^2},\qquad
\Phi=\frac{k(1-y)}{A_0-B_0y},\qquad \gamma=\gamma_0. \tag{1.10}$$
Its physical horizon masses and charges are $m_i=\mu_i/\sigma=\mu_i\cosh\alpha$,
$q_i=\mu_i\sinh\alpha=vm_i$, and $M=m_1+m_2=M_0/\sigma$. The neutral family is $t=0$ ($\sigma=1$, $U=U_0$, $\Phi=0$). Equations (1.8)–(1.10) are archived inputs (A: `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m7/report.md` §2; `results/two_black_hole_merger_findings_ii/swarm_smy5vhd3f_m3/report.md` §1).

Away from rods and struts the Einstein–Maxwell equations for (1.1) are the archived Weyl equations (A: m7 report, eq. (1)):
$$\Delta_{\rm cyl}U=e^{-2U}\big(\Phi_\rho^2+\Phi_z^2\big),\qquad
\partial_\rho\!\big(\rho e^{-2U}\Phi_\rho\big)+\partial_z\!\big(\rho e^{-2U}\Phi_z\big)=0, \tag{1.11}$$
$$\gamma_\rho=\rho\Big[U_\rho^2-U_z^2-e^{-2U}\big(\Phi_\rho^2-\Phi_z^2\big)\Big],\qquad
\gamma_z=2\rho\Big[U_\rho U_z-e^{-2U}\Phi_\rho\Phi_z\Big]. \tag{1.12}$$

---

## 2. Exact optical scalar curvature: general formula and sign theorem

Write the optical metric in the diagonal form
$$\bar g=e^{-4U+2\gamma}(d\rho^2+dz^2)+e^{-4U}\rho^2d\phi^2
=\operatorname{diag}(\mathcal A,\mathcal A,\mathcal B), \tag{2.1}$$
with $\mathcal A:=e^{-4U+2\gamma}$ and $\mathcal B:=e^{-4U}\rho^2$.

### Lemma 1 (diagonal scalar-curvature identity; P+C)

*For any smooth $U(\rho,z),\gamma(\rho,z)$ in a region $\rho>0$, the scalar curvature of (2.1) is*
$$\boxed{\;
\bar R=\frac{2e^{4U-2\gamma}}{\rho}\Big[
-\rho(\gamma_{\rho\rho}+\gamma_{zz})
-4\rho\big(U_\rho^2+U_z^2\big)
+4\rho\big(U_{\rho\rho}+U_{zz}\big)+4U_\rho
\Big].
\;}\tag{2.2}$$
*Equivalently, with $\Delta_{\rm cyl}U=U_{\rho\rho}+\rho^{-1}U_\rho+U_{zz}$,*
$$\bar R=2e^{4U-2\gamma}\Big[
-(\gamma_{\rho\rho}+\gamma_{zz})
+4\Delta_{\rm cyl}U
-4\big(U_\rho^2+U_z^2\big)
\Big]. \tag{2.3}$$

*Proof.* For a diagonal three-dimensional metric $\bar g=\operatorname{diag}(\mathcal A,\mathcal A,\mathcal B)$ with $\mathcal A,\mathcal B$ independent of $\phi$, a direct Christoffel/Ricci computation gives
$$\bar R=\frac{2e^{-2\gamma+4U}}{\rho}\Big[
-\rho\gamma_{\rho\rho}-\rho\gamma_{zz}
-4\rho U_\rho^2+4\rho U_{\rho\rho}
-4\rho U_z^2+4\rho U_{zz}+4U_\rho\Big],$$
which is (2.2); adding and subtracting $4U_\rho/\rho$ turns it into (2.3). This identity is checked symbolically in `verify.py` §1. $\square$

### Lemma 2 (electrovacuum divergence identity; P+C)

*For every solution of the static electrovacuum Weyl equations (1.11)–(1.12),*
$$\boxed{\;
\gamma_{\rho\rho}+\gamma_{zz}
=e^{-2U}\big(\Phi_\rho^2+\Phi_z^2\big)-\big(U_\rho^2+U_z^2\big).
\;}\tag{2.4}$$

*Proof.* Put $m:=e^{-2U}$ and write
$$\gamma_\rho=\rho A,\qquad A:=U_\rho^2-U_z^2-m(\Phi_\rho^2-\Phi_z^2),$$
$$\gamma_z=\rho B,\qquad B:=2\big(U_\rho U_z-m\Phi_\rho\Phi_z\big).$$
Then $\gamma_{\rho\rho}+\gamma_{zz}=A+\rho(A_\rho+B_z)$. Using $m_\rho=-2mU_\rho$, $m_z=-2mU_z$,
the two mixed terms $\mp2U_zU_{\rho z}$ and the two mixed Maxwell terms cancel, giving
$$\begin{aligned}
A_\rho+B_z
&=2U_\rho(U_{\rho\rho}+U_{zz})-2m\Phi_\rho(\Phi_{\rho\rho}+\Phi_{zz})\\
&\quad +2mU_\rho(\Phi_\rho^2-\Phi_z^2)+4mU_z\Phi_\rho\Phi_z .
\end{aligned}$$
From (1.11),
$$U_{\rho\rho}+U_{zz}=m(\Phi_\rho^2+\Phi_z^2)-\frac{U_\rho}{\rho},\qquad
\Phi_{\rho\rho}+\Phi_{zz}=-\frac{\Phi_\rho}{\rho}+2U_\rho\Phi_\rho+2U_z\Phi_z .$$
Substitution yields
$$\rho(A_\rho+B_z)=-\frac{2U_\rho^2}{\rho}+\frac{2m\Phi_\rho^2}{\rho},$$
and adding $A=U_\rho^2-U_z^2-m\Phi_\rho^2+m\Phi_z^2$ proves (2.4). $\square$

### Theorem 3 (exact optical scalar curvature and sign theorem; P+C)

**(a) General static electrovacuum Weyl metric.** *At every point outside rods and struts,*
$$\boxed{\;
\bar R
=6e^{4U-2\gamma}\Big[e^{-2U}\big(\Phi_\rho^2+\Phi_z^2\big)
-\big(U_\rho^2+U_z^2\big)\Big]
=6e^{4U-2\gamma}\Big[\Delta_{\rm cyl}U-\big(U_\rho^2+U_z^2\big)\Big].
\;}\tag{2.5}$$

**(b) Harrison reduction.** *For the charged Harrison family (1.10), let $f(U_0):=U$ and $g(U_0):=\Phi$. Then, identically for all $0<y\le1$ and $0\le t<1$ (indeed for all $y>0$ with $ty\ne1$),*
$$e^{-2U}\big(g'(U_0)\big)^2-\big(f'(U_0)\big)^2=-1. \tag{2.6}$$
*Consequently, everywhere in the exterior of the rods and struts,*
$$\boxed{\;
\bar R_{\rm ch}
=-6e^{4U-2\gamma_0}\big(U_{0,\rho}^2+U_{0,z}^2\big)
=-6e^{-2\gamma_0}\frac{(1-t)^4y^2}{(1-ty)^4}
\big(U_{0,\rho}^2+U_{0,z}^2\big)\le0 .
\;}\tag{2.7}$$

**(c) Charge-suppression identity.** *For the neutral seed ($t=0$) and the charged solution with the same seed parameters,*
$$\boxed{\;
\bar R_{\rm ch}
=\left(\frac{1-t}{1-ty}\right)^4\bar R_{\rm neutral},
\qquad
\bar R_{\rm neutral}=-6e^{-2\gamma_0}y^2
\big(U_{0,\rho}^2+U_{0,z}^2\big)\le0 .
\;}\tag{2.8}$$
*Moreover $0<y\le1$ and $0\le t<1$ imply*
$$0<\left(\frac{1-t}{1-ty}\right)^4\le1, \tag{2.9}$$
*with equality at a finite exterior point only if $t=0$; for $t>0$ the factor is strictly less than $1$ at every finite exterior point and tends to $1$ only as $r\to\infty$.*

*Proof.* Part (a): insert (2.4) into (2.3):
$$\bar R=2e^{4U-2\gamma}\Big[-e^{-2U}|\nabla\Phi|^2+|\nabla U|^2
+4e^{-2U}|\nabla\Phi|^2-4|\nabla U|^2\Big]
=6e^{4U-2\gamma}\big(e^{-2U}|\nabla\Phi|^2-|\nabla U|^2\big),$$
which is the first form of (2.5); the second uses (1.11).

Part (b): write $U_0$ as the independent variable and $y=e^{2U_0}$, so that for any function $h(U_0)$, $h'(U_0)=2y\,\partial_y h$. From (1.10), with $A_0-B_0=1$,
$$f'(U_0)=2y\,\frac{\partial}{\partial y}\Big[\frac12\ln y-\ln(A_0-B_0y)\Big]
=1+\frac{2B_0y}{A_0-B_0y}
=\frac{A_0+B_0y}{A_0-B_0y}
=\frac{1+ty}{1-ty}, \tag{2.10}$$
and, since $k^2=A_0B_0$ and $\Phi=k(1-y)/(A_0-B_0y)$,
$$g'(U_0)=2y\,\frac{\partial}{\partial y}\Big[\frac{k(1-y)}{A_0-B_0y}\Big]
=-\frac{2k y}{(A_0-B_0y)^2},\qquad
e^{-2U}=\frac{(A_0-B_0y)^2}{y}, \tag{2.11}$$
so
$$e^{-2U}g'^2=\frac{4k^2y}{(A_0-B_0y)^2}
=\frac{4A_0B_0\,y}{(A_0-B_0y)^2}.$$
Using $A_0=(1-t)^{-1}$, $B_0=t(1-t)^{-1}$ and $A_0-B_0y=(1-ty)(1-t)^{-1}$,
$$e^{-2U}g'^2=\frac{4t\,y}{(1-ty)^2},\qquad
f'^2=\frac{(1+ty)^2}{(1-ty)^2}.$$
Their difference is
$$\frac{4ty-(1+ty)^2}{(1-ty)^2}
=-\frac{(1-ty)^2}{(1-ty)^2}=-1,$$
proving (2.6). By the chain rule,
$$|\nabla U|^2=f'^2|\nabla U_0|^2,\qquad
e^{-2U}|\nabla\Phi|^2=e^{-2U}g'^2|\nabla U_0|^2,$$
and substituting into (2.5) gives (2.7). Part (c) is immediate from the prefactor in (2.7) compared with $t=0$:
$e^{4U_{\rm ch}}=(1-t)^4y^2/(1-ty)^4$ while $e^{4U_{\rm neutral}}=y^2$.
Finally $0<y<1$ at every finite exterior point because every factor
$(r_{ia}+r_{ib}-2\mu_i)/(r_{ia}+r_{ib}+2\mu_i)\in(0,1)$ there (each factor tends to $1$ only as $r\to\infty$); hence $1-ty\ge1-t>0$ and (2.9) follows, with equality only at $t=0$ (or in the limit $r\to\infty$). $\square$

**Consequence (strict sign).** Outside the rods and strut, $\bar R\le0$ for every member of the family, neutral or charged. It is strictly negative at every point where $\nabla U_0\ne0$; in particular it is strictly negative on the outer symmetry axis (where $U_{0,z}\ne0$; see Proposition 5) and on the gap axis away from the unique stationary point of $U_0(0,z)$ described in Proposition 4. The charge parameter never changes the sign and only suppresses the magnitude through the positive factor (2.9).

---

## 3. Exact gap-axis profile and end-point limits

On the gap axis $G_d=\{0<\rho=0,\ |z|<d/2\}$ put
$$p:=z+\frac d2>0,\qquad q:=\frac d2-z>0,\qquad p+q=d. \tag{3.1}$$

### Proposition 4 (gap-axis optical scalar curvature; P+C)

*On the gap axis of the seed (and hence of the Harrison family, since $\gamma=\gamma_0$),*
$$\boxed{\;
y(z)=\frac{pq}{(p+2\mu_1)(q+2\mu_2)},\qquad
U_{0,z}(0,z)=\frac{\mu_1}{p(p+2\mu_1)}-\frac{\mu_2}{q(q+2\mu_2)} .
\;}\tag{3.2}$$
*Consequently, for every $z\in(-d/2,d/2)$ and $0\le t<1$,*
$$\boxed{\;
\bar R_{\rm gap}(z;t)
=-6e^{-2\gamma_{\rm gap}(d)}
\frac{(1-t)^4y(z)^2}{(1-t\,y(z))^4}
\left(\frac{\mu_1}{p(p+2\mu_1)}-\frac{\mu_2}{q(q+2\mu_2)}\right)^2,
\;}\tag{3.3}$$
*where* (all gap-axis values are vacuum-side limits as $\rho\to0^+$; no distributional curvature on the strut is included)
$$e^{\gamma_{\rm gap}(d)}
=\frac{d(d+2M_0)}{(d+2\mu_1)(d+2\mu_2)}. \tag{3.4}$$
*In particular:*
1. $\bar R_{\rm gap}(z;t)<0$ at every $z$ which is not a zero of the displayed function $U_{0,z}(0,z)$ in (3.2). That function has exactly one zero $z_*=p_*-d/2\in(-d/2,d/2)$: it is $z_*=0$ when $\mu_1=\mu_2$, and is strictly decreasing across the gap for all $\mu_1,\mu_2>0$.
2. The vacuum-side end-point limits at the two inner tips of the gap are
$$\boxed{\;
\bar R_{\rm gap}\Big(-\frac d2^+;t\Big)
=-6e^{-2\gamma_{\rm gap}(d)}(1-t)^4
\frac{d^2}{16\mu_1^2(d+2\mu_2)^2},
\;}\tag{3.5}$$
$$\boxed{\;
\bar R_{\rm gap}\Big(\frac d2^-;t\Big)
=-6e^{-2\gamma_{\rm gap}(d)}(1-t)^4
\frac{d^2}{16\mu_2^2(d+2\mu_1)^2}.
\;}\tag{3.6}$$

*Proof.* On the axis, the single-rod potentials give
$U_0(0,z)=\frac12\ln\frac{pq}{(p+2\mu_1)(q+2\mu_2)}$, which is (3.2). Differentiating with $p'=1$, $q'=-1$ gives
$$\partial_z\ln y=\frac1p-\frac1q-\frac1{p+2\mu_1}+\frac1{q+2\mu_2}
=\frac{2\mu_1}{p(p+2\mu_1)}-\frac{2\mu_2}{q(q+2\mu_2)},$$
and $U_{0,z}=\frac12\partial_z\ln y$ proves the second formula of (3.2). Also $U_{0,\rho}=0$ on the axis by symmetry, so (2.8) gives (3.3). The stated zero property follows because
$p\mapsto \mu_1/[p(p+2\mu_1)]$ is strictly decreasing and
$p\mapsto \mu_2/[(d-p)(d-p+2\mu_2)]$ is strictly increasing on $(0,d)$; their difference tends to $+\infty$ at $p\to0^+$ and to $-\infty$ at $p\to d^-$, so it has exactly one zero. The end-point formulae follow from
$y(z)\,U_{0,z}(0,z)\to d/[4\mu_1(d+2\mu_2)]$ as $p\to0^+$ (with $q\to d$), and symmetrically at the other tip; in the charged factor $(1-t)^4/(1-ty)^4\to(1-t)^4$ as $y\to0$. $\square$

---

## 4. Infinity and horizon behaviour

### Proposition 5 (asymptotic behavior; P+C)

*Let $r:=\sqrt{\rho^2+z^2}\to\infty$ in the exterior. Then, for every fixed $0\le t<1$,*
$$\boxed{\;
\bar R(\rho,z;t)=-\frac{6M_0^2}{r^4}+O(r^{-5})
=-6\sigma^2M^2\,\frac1{r^4}+O(r^{-5}),
\;}\tag{4.1}$$
*where $M_0=\mu_1+\mu_2$ is the seed ADM mass and $M=M_0/\sigma$ the physical ADM mass of the charged solution.*
*Along the right outer symmetry axis $\rho=0$, $z>d/2+2\mu_2$ (and symmetrically on the left outer axis), $\gamma_0=0$,*
$$y_+(z)=\frac{(z+d/2)(z-d/2-2\mu_2)}
{(z+d/2+2\mu_1)(z-d/2)}\in(0,1), \tag{4.2}$$
*and*
$$\boxed{\;
\bar R_{\rm neutral}(0,z)=-\frac32\,y_+'(z)^2<0,
\qquad
\bar R_{\rm ch}(0,z;t)=-\frac32\,
\frac{(1-t)^4y_+(z)^2}{(1-ty_+(z))^4}\,y_+'(z)^2<0 .
\;}\tag{4.3}$$
*In particular $\bar R$ is strictly negative at every finite point of both outer half-axes and tends to $0$ as $z\to\pm\infty$.*

*Proof.* The archived harmonic expansion of the seed potential at spatial infinity is $U_0=M_0/r+O(r^{-2})$ (its leading multipole is the total seed mass $M_0$; see `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m3/report.md`). Therefore
$U_{0,\rho},U_{0,z}=O(r^{-2})$ and
$U_{0,\rho}^2+U_{0,z}^2=M_0^2/r^4+O(r^{-5})$. Moreover $y=e^{2U_0}=1+O(r^{-1})$, and $\gamma_0=O(r^{-2})$ by (1.6), so $e^{-2\gamma_0}=1+O(r^{-2})$ and $(1-t)^4y^2/(1-ty)^4=1+O(r^{-1})$. Inserting into (2.7) gives (4.1). On the right outer axis, each single-rod potential gives the factor $(z-b_i)/(z-a_i)$, whose product is (4.2); $\gamma_0=0$ there by the outer-axis normalization. Since $U_{0,\rho}=0$, $\bar R_{\rm neutral}=-6y_+^2U_{0,z}^2=-6y_+^2(\frac12y_+'/y_+)^2=-\frac32 y_+'^2$, and the charged formula follows from (2.8). Finally $y_+'$ is not identically zero (indeed $y_+$ increases from $0$ at the outer rod tip to $1$ at infinity), proving strict negativity on the finite outer axis. $\square$

*Remark (horizon behavior).* Near a regular side point of a rod, $y=e^{2U_0}=O(\rho^2)$ and $U_{0,\rho}=O(\rho^{-1})$, while $\gamma_0$ stays finite; hence (2.7) gives $\bar R=O(\rho^2)\to0$ as the horizon is approached along $\rho\to0$ away from the tips. No statement at the conical tips is needed below.

---

## 5. Uniform near-merger boundary-layer profile

We use the archived boundary-layer expansion of the seed in the scaled coordinates
$$\rho=dR,\qquad z=dZ,\qquad R>0,\quad Z\in\mathbb R, \tag{5.1}$$
with the prolate-spheroidal variables
$$X_1:=Z+\frac12,\quad X_2:=Z-\frac12,\quad
r_1:=\sqrt{R^2+X_1^2},\quad r_2:=\sqrt{R^2+X_2^2}, \tag{5.2}$$
$$\xi:=r_1+r_2\ge1,\qquad \eta:=r_1-r_2\in[-1,1],\qquad
Z=\frac{\xi\eta}{2},\quad R^2=\frac{(\xi^2-1)(1-\eta^2)}{4}. \tag{5.3}$$
The following expansions are archived inputs (A: `results/two_black_hole_merger_findings_ii/swarm_smy5vhd3f_m5/report.md` Lemma 3, eqs. (3.4)–(3.5)):
$$U_0(dR,dZ;d)=\ln d-\ln4-\frac12\ln(\mu_1\mu_2)+U_\infty(R,Z)+O(d), \tag{5.4}$$
$$\gamma_0(dR,dZ;d)=\ln d+\ln\frac{M_0}{2\mu_1\mu_2}+\Gamma(R,Z)+O(d), \tag{5.5}$$
uniformly with derivatives on compact subsets of $\{R>0,\ Z\in\mathbb R\}$, where
$$e^{2U_\infty}=\frac{(\xi+1)^2(1-\eta^2)}{4},\qquad
e^{2\Gamma}=\frac{(\xi+1)^4(1-\eta^2)}{16(\xi^2-\eta^2)}. \tag{5.6}$$

### Theorem 6 (uniform boundary-layer profile; P+C)

*Fix $0\le t<1$ and $M_0=\mu_1+\mu_2$. On every compact set*
$\mathcal C\subset\{R>0,\ Z\in\mathbb R\}$,
$$\boxed{\;
\bar R_{\rm ch}(dR,dZ;d;t)
\longrightarrow
(1-t)^4\left[-\frac{3\big(\xi(R,Z)-1+2\eta(R,Z)^2\big)}
{8M_0^2\big(\xi(R,Z)+1\big)}\right]
\quad(d\to0^+),
\;}\tag{5.7}$$
*uniformly on $\mathcal C$: there is a constant $C_{\mathcal C}>0$ such that the absolute difference between the two sides is at most $C_{\mathcal C}\,d$ for all sufficiently small $d>0$. In particular, for the neutral family ($t=0$),*
$$\boxed{\;
\lim_{d\to0^+}\bar R_{\rm neutral}(dR,dZ;d)
=-\frac{3\big(\xi-1+2\eta^2\big)}{8M_0^2(\xi+1)}\le0.
\;}\tag{5.8}$$
*In terms of the physical ADM mass $M=M_0/\sigma$ and the physical charge parameter $\sigma\in(0,1]$, using $1-t=2\sigma/(1+\sigma)$ and $M_0=\sigma M$, the charged profile is*
$$\boxed{\;
\lim_{d\to0^+}\bar R_{\rm ch}(dR,dZ;d;\sigma)
=-\frac{6\sigma^2}{M^2(1+\sigma)^4}\,
\frac{\xi-1+2\eta^2}{\xi+1}.
\;}\tag{5.9}$$

*Proof.* First do the neutral seed $t=0$. From (5.4)–(5.5),
$$e^{4U_0}=\frac{d^4\,e^{4U_\infty}}{256\,\mu_1^2\mu_2^2}\big(1+O(d)\big),
\qquad
e^{-2\gamma_0}=\frac{4\mu_1^2\mu_2^2}{d^2M_0^2}e^{-2\Gamma}\big(1+O(d)\big), \tag{5.10}$$
and, because (5.4) holds with derivatives,
$$U_{0,\rho}^2+U_{0,z}^2
=\frac{1}{d^2}\Big[U_{\infty,R}^2+U_{\infty,Z}^2\Big]+O(d^{-1}). \tag{5.11}$$
Inserting these into (2.8) at $t=0$ gives
$$\lim_{d\to0^+}\bar R_{\rm neutral}(dR,dZ;d)
=-\frac{6}{64M_0^2}\,e^{4U_\infty-2\Gamma}
\Big(U_{\infty,R}^2+U_{\infty,Z}^2\Big). \tag{5.12}$$
Now $U_\infty=\ln\frac{\xi+1}{2}+\frac12\ln(1-\eta^2)$, and the Euclidean metric in prolate coordinates (5.3) is
$$dR^2+dZ^2=\frac{\xi^2-\eta^2}{4}\left(\frac{d\xi^2}{\xi^2-1}+\frac{d\eta^2}{1-\eta^2}\right),$$
so
$$U_{\infty,R}^2+U_{\infty,Z}^2
=\frac{4}{\xi^2-\eta^2}\left[(\xi^2-1)U_{\infty,\xi}^2
+(1-\eta^2)U_{\infty,\eta}^2\right]
=\frac{4(\xi-1+2\eta^2)}
{(\xi^2-\eta^2)(\xi+1)(1-\eta^2)}. \tag{5.13}$$
Also, by (5.6),
$$e^{4U_\infty-2\Gamma}=(\xi^2-\eta^2)(1-\eta^2). \tag{5.14}$$
Multiplying (5.12)–(5.14) produces (5.8). For general $t<1$, in the boundary layer $y=e^{2U_0}=O(d^2)\to0$, so the ratio in (2.8) tends to $(1-t)^4$; this proves (5.7). The $O(d)$ uniformity follows from the uniform $C^2$ Taylor expansion behind (5.4)–(5.5) on compact subsets with $R\ge R_{\min}>0$. Finally (5.9) is the algebraic substitution $1-t=2\sigma/(1+\sigma)$, $M_0=\sigma M$. $\square$

---

## 6. Extremal two-centre Majumdar–Papapetrou limit

For two extremal centres at $z=\pm d/2$, put
$$R_1:=\sqrt{\rho^2+\left(z+\frac d2\right)^2},\quad
R_2:=\sqrt{\rho^2+\left(z-\frac d2\right)^2},\quad
H:=1+\frac{m_1}{R_1}+\frac{m_2}{R_2}. \tag{6.1}$$
The archived Majumdar–Papapetrou limit of the charged family is (A: m7 report Theorem 4)
$$e^{2U}\longrightarrow H^{-2},\qquad \gamma\longrightarrow0,\qquad
\Phi\longrightarrow1-\frac1H \tag{6.2}$$
on compact subsets away from the two centres. The limiting solution is the two-centre extremal Majumdar–Papapetrou metric
$$ds^2=-H^{-2}dt^2+H^2(d\rho^2+dz^2+\rho^2d\phi^2). \tag{6.3}$$

### Proposition 7 (optical scalar flatness of the MP limit; P+C)

*For the two-centre extremal Majumdar–Papapetrou solution (6.3), the optical metric is*
$$\bar g_{ij}dx^idx^j=H^4\big(d\rho^2+dz^2+\rho^2d\phi^2\big), \tag{6.4}$$
*and its scalar curvature vanishes identically away from the two centres:*
$$\boxed{\;\bar R_{\rm MP}\equiv0.\;} \tag{6.5}$$
*Moreover, at every fixed physical exterior point away from the centres, along the extremal limit (1.9)–(1.10) with $\sigma\to0$ at fixed physical $m_i,d$,*
$$\bar R_{\rm ch}=O(\sigma^2),\qquad
-\frac{1}{\sigma^2}\bar R_{\rm ch}\longrightarrow
6H^{-4}\,|\nabla H|^2_{\mathbb R^3}. \tag{6.6}$$

*Proof.* In (6.3), $e^{2U}=H^{-2}$ and $h_{ij}=H^2\delta_{ij}$, hence $\bar g=e^{-2U}h=H^4\delta$ is conformally flat. In three dimensions, for $\bar g=e^{2\varphi}\delta$ one has
$$\bar R=e^{-2\varphi}\big[-4\Delta\varphi-2|\nabla\varphi|^2\big].$$
With $\varphi=2\ln H$ and $\Delta H=0$ away from the centres ($H$ is harmonic in $\mathbb R^3$),
$$\Delta\varphi=2\frac{\Delta H}{H}-2\frac{|\nabla H|^2}{H^2}
=-2\frac{|\nabla H|^2}{H^2},\qquad
|\nabla\varphi|^2=4\frac{|\nabla H|^2}{H^2},$$
which gives $\bar R=H^{-4}(8-8)|\nabla H|^2/H^2=0$. For (6.6), use (2.7) with the archived small-rod expansion $U_0=-\sigma(m_1/R_1+m_2/R_2)+O(\sigma^2)$: hence $|\nabla U_0|^2=\sigma^2|\nabla H|^2_{\mathbb R^3}+O(\sigma^3)$ and $e^{4U-2\gamma_0}\to H^{-4}$, giving (6.6). $\square$

---

## 7. Scope, limitations, and separation of inputs

- **What is proved.** Lemma 1 (exact scalar curvature of the 3D optical metric in Weyl coordinates); Lemma 2 (exact electrovacuum divergence identity); Theorem 3 (closed-form optical scalar curvature and its identically nonpositive sign for the whole Harrison family, with the exact charge-suppression factor); Proposition 4 (exact gap-axis profile, unique zero, exact inner-tip limits); Proposition 5 (infinity expansion and outer-axis formula); Theorem 6 (uniform near-merger boundary-layer profile in neutral and charged families); Proposition 7 (optical scalar flatness of the two-centre MP limit and the leading $\sigma^2$ approach). All are exact identities or uniform limits proved above and checked in `verify.py`.
- **Archived inputs.** The Weyl two-rod seed and its equations are from `results/gr_findings/d1_two_rod/report.md`; the charged Harrison family and its field equations/MP limit are from `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m7/report.md` and `results/two_black_hole_merger_findings_ii/swarm_smy5vhd3f_m3/report.md`; the near-merger scaling expansion (5.4)–(5.6) is from `results/two_black_hole_merger_findings_ii/swarm_smy5vhd3f_m5/report.md`; the seed multipole leading term used in Proposition 5 is from `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m3/report.md`.
- **Classical tools.** The only classical ingredients are the Weyl metric ansatz, the standard conformal scalar-curvature formula in three dimensions, the Fermat/Maupertuis equivalence of null geodesics with optical geodesics, and elementary Riemannian geometry. No new literature claim is made; see `sources.md`.
- **Not claimed.** No full optical Ricci tensor, no optical geodesic deviation or shadow/lensing observation, no global optical convexity (the 2D optical Gaussian curvature on the equatorial plane can change sign and is not asserted here), no near-tip optical regularity, no distributional Ricci/strut stress at the conical axis, no dynamics, no numerical relativity, no claim to solve the binary black-hole merger problem. The near-merger theorem is a uniform compact-set limit in the boundary-layer coordinates $(\rho,z)=d(R,Z)$; it is not uniform at $R=0$ or at the tips, where the strut/horizon limits are separate.
