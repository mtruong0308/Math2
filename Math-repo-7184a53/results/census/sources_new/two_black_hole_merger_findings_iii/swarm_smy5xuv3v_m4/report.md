# m4 — Null extrinsic geometry, surface gravity and generator structure of the bifurcation horizons in the neutral and charged two-rod families

**Member:** m4. **Scope:** the two bifurcate Killing horizons of the static neutral
Israel–Khan/Bach–Weyl two-rod vacuum family and their static Harrison
(Einstein–Maxwell) deformations. We construct the local smooth Weyl/Kruskal null
geometry at each horizon, compute the null second fundamental forms, null
expansions and shear, the first mixed null-normal derivatives of expansion and
shear, the exact surface gravity and the horizon-generator coordinates, and the
Raychaudhuri identity on the horizon. Exact pointwise near-merger and
large-separation limits, closed rational equal-mass midpoint formulas, and the
charged-Majumdar–Papapetrou scaling are derived. No dynamics, numerical
relativity, or four-dimensional evolution is considered.

Status key: (A) archived input; (P) proved/derived here; (C) exact symbolic or
fixed-precision check in `verify.py` $\to$ `verify_output.txt`; (O) non-claim.

| Item | Where | Status |
|---|---|---|
| Neutral two-rod metric, rods, archived horizon metric and near-horizon coefficients | §1; archived d1 audit, Volume I m2, Volume II m4 | (A) |
| Local coefficients $\mathcal C,\mathcal D$, expansion coefficients $u_1,q_0,g_2$ | Lemma 1 | (P) |
| Surface gravity $\kappa_i$ and constancy along each rod | Theorem 1 | (P) |
| Smooth Kruskal coordinates $P,Q$ and second-order horizon metric | Theorem 2 | (P) |
| Null normals, vanishing null expansions/shear/twist on bifurcation spheres | Theorem 3 | (P) |
| Exact mixed-normal focusing and shear derivatives $\Theta_i,\Sigma_i$ | Theorem 4 | (P) |
| Horizon generator geometry and Raychaudhuri identity (neutral and charged) | Theorem 5 | (P) |
| Near-merger and large-separation limits; equal-mass midpoint closed forms and series | Theorem 6 | (P) |
| Charged Harrison scaling and extremal MP limit | Theorem 7 | (P) |
| Deterministic exact and 80-digit checks | `verify.py` $\to$ `verify_output.txt` | (C) |

---

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\varphi^2\big].
\tag{1.1}$$
The neutral two-rod family has rods
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],
\qquad m_i>0,\quad d>0,
\tag{1.2}$$
with $M:=m_1+m_2$ and $U=U_{I_1}+U_{I_2}$, where
$$U_{[a,b]}(\rho,z)=\frac12\ln\frac{R_a+R_b-(b-a)}{R_a+R_b+(b-a)},
\qquad R_c=\sqrt{\rho^2+(z-c)^2}.
\tag{1.3}$$
The function $\gamma$ obeys
$$\gamma_\rho=\rho(U_\rho^2-U_z^2),\qquad \gamma_z=2\rho U_\rho U_z.
\tag{1.4}$$
These data and the split $\gamma=\gamma_1+\gamma_2+\gamma_{12}$ are archived
inputs (`results/gr_findings/d1_two_rod/report.md` and Volume I m2).

### 1.1 Archived horizon data (A)

Fix a rod of mass $m=m_i$, let $n=m_j$ be the other mass, and let
$s\in(0,2m)$ increase from the outer pole to the inner pole. Put
$$\varepsilon:=2m-s,\qquad
\mathsf G(s):=4s\varepsilon\,\frac{d+\varepsilon+2n}{d+\varepsilon}.
\tag{1.5}$$
The induced metric on the bifurcation 2-sphere is
$$ds^2_{H}=\mathsf E(s)\,ds^2+\mathsf G(s)\,d\varphi^2,\qquad
\mathsf C_{\rm arch}:=\frac{4m(d+2M)}{d+2m},\qquad
\mathsf E(s)=\frac{\mathsf C_{\rm arch}^2}{\mathsf G(s)}.
\tag{1.6}$$
Here $\mathsf E$ is also the vacuum-side limit of $g_{zz}$ on the rod. The
archived near-horizon expansion of $U$ is
$$U(\rho,s)=\ln\rho-\ln2-\frac12\ln(s\varepsilon)
+\frac12\ln\frac{d+\varepsilon}{d+\varepsilon+2n}
+u_1(s)\rho^2+O(\rho^4),
\tag{1.7}$$
with
$$\begin{aligned}
u_1(s)&=\frac{s\varepsilon-2m^2}{4s^2\varepsilon^2}
+\frac{n(u+v)}{4u^2v^2},\\
q_0(s)&:=\frac{s-\varepsilon}{2s\varepsilon}
-\frac{n}{uv},\qquad u:=d+\varepsilon,\quad v:=d+\varepsilon+2n.
\end{aligned}
\tag{1.8}$$
Harmonicity gives $q_0'(s)=-4u_1(s)$ (Volume II m4, Lemma 4). Primes in
$(s,\varepsilon)$-derivatives below mean $d/ds$; for the reflected rod the sign
of a first $z$-derivative may flip, but every second derivative and every
squared first derivative used below is unchanged.

### 1.2 Charged Harrison input (A)

For $\alpha\in\mathbb R$, put
$$\mathfrak a:=\cosh^2\frac{\alpha}{2},\qquad
\mathfrak b:=\sinh^2\frac{\alpha}{2},\qquad
\Lambda:=\mathfrak a^2=\cosh^4\frac{\alpha}{2}.
\tag{1.9}$$
With $y=e^{2U_0}$ for the neutral seed $(U_0,\gamma_0)$ on the same seed rods,
the charged solution is
$$e^{2U}=\frac{y}{(\mathfrak a-\mathfrak b y)^2},\qquad
\Phi=\frac{\sqrt{\mathfrak a\mathfrak b}\,(1-y)}{\mathfrak a-\mathfrak b y},
\qquad \gamma=\gamma_0.
\tag{1.10}$$
It solves the static Einstein–Maxwell equations and has the same rods and the
same $\gamma$. In physical parameters ($\sigma=\operatorname{sech}\alpha$,
$\mu_i=\sigma m_i$), its surface gravity is
$$\kappa_i^{(\alpha)}(\sigma,d)=
\frac{\sigma(d+2\sigma m_i)}
     {m_i(1+\sigma)^2(d+2\sigma M)},\qquad M=m_1+m_2.
\tag{1.11}$$
These formulas are archived inputs (Volume I m7). Their null-extrinsic
consequences are new in §5.

---

## 2. Local horizon coefficients and surface gravity

Define, on the interior $0<s<2m$ of either neutral rod,
$$\mathcal C(s):=\mathsf G(s)^{-1/2}
=\left(\frac{d+\varepsilon}{4s\varepsilon(d+\varepsilon+2n)}\right)^{1/2},
\tag{2.1}$$
and
$$\boxed{\;\kappa:=\frac{d+2m}{4m(d+2M)}=\mathsf C_{\rm arch}^{-1},
\qquad
\mathcal D(s):=\frac{\mathcal C(s)^2}{\kappa}=\mathcal C(s)\sqrt{\mathsf E(s)}.\;}
\tag{2.2}$$
Thus $\mathcal C=\mathsf G^{-1/2}$; the displayed relations define all local
coefficients without ambiguity.

### Lemma 1 (near-horizon coefficients)

*On $0<s<2m$, as $\rho\to0^+$:*
$$\boxed{\;
U=\ln(\mathcal C(s)\rho)+u_1(s)\rho^2+O(\rho^4),\qquad
\gamma=\ln(\mathcal D(s)\rho)+g_2(s)\rho^2+O(\rho^4),\;}
\tag{2.3}$$
*where*
$$\boxed{\;
q_0(s)=\frac{\mathcal C'(s)}{\mathcal C(s)},\qquad
u_1(s)=-\frac14q_0'(s),\qquad
g_2(s)=2u_1(s)-\frac12q_0(s)^2
=-\frac{\mathcal C''(s)}{2\mathcal C(s)}.\;}
\tag{2.4}$$
*Moreover*
$$\boxed{\;
\frac{\mathcal D(s)^2}{\mathcal C(s)^2}=\mathsf E(s),\qquad
\mathsf G(s)=\frac1{\mathcal C(s)^2},\qquad
\mathsf E(s)=\frac{\mathcal C(s)^2}{\kappa^2}.\;}
\tag{2.5}$$

**Proof.** Equation (1.7) gives the first formula in (2.3) and, comparing with
(2.1), $q_0=(\ln\mathcal C)'$. Evenness in $\rho$ (archived Volume II m4,
Lemma 1) and $\gamma_\rho=\rho(U_\rho^2-U_z^2)$ imply the ansatz
$\gamma=\ln(\mathcal D\rho)+g_2\rho^2+O(\rho^4)$. Substituting
$U_\rho=\rho^{-1}+2u_1\rho+O(\rho^3)$ and $U_z=q_0+O(\rho^2)$ gives
$$1/\rho+2g_2\rho+O(\rho^3)
=\rho\left[\rho^{-2}+4u_1-q_0^2+O(\rho^2)\right],
$$
hence $g_2=2u_1-q_0^2/2$. Since $q_0=(\ln\mathcal C)'$, we have
$(\ln\mathcal C)''=q_0'=-4u_1$, so
$\mathcal C''/\mathcal C=-4u_1+q_0^2=-2g_2$. Finally,
$e^{-2U+2\gamma}\to\mathcal D^2/\mathcal C^2$ equals the archived horizon
component $g_{zz}|_{\rho=0}=\mathsf E$, which proves the first identity in
(2.5); the others follow from (1.6) and (2.1). $\square$

### Theorem 1 (surface gravity)

*The limiting surface gravity is independent of $s$ along each neutral rod and
equals*
$$\boxed{\;\kappa_i(d)=\frac{d+2m_i}{4m_i(d+2M)}.\;}
\tag{2.6}$$
*In particular, for an isolated rod ($d\to\infty$), $\kappa_i\to(1/4m_i)$;
at $d=0$, $\kappa_i=1/(4M)$.*

**Proof.** From (2.3), $e^U=\mathcal C\rho+O(\rho^3)$,
$e^\gamma=\mathcal D\rho+O(\rho^3)$, and $U_\rho=\rho^{-1}+O(\rho)$.
The standard static-horizon norm gives
$$\kappa^2=-\frac12(\nabla_a\chi_b)(\nabla^a\chi^b)
=e^{4U-2\gamma}U_\rho^2\longrightarrow
\frac{\mathcal C^4}{\mathcal D^2},
\tag{2.7}$$
so $\kappa=\mathcal C^2/\mathcal D$, which is independent of $s$ by (2.2).
Combining $\mathcal D=\mathcal C^2/\kappa$ with (2.5) gives
$\kappa=\mathsf C_{\rm arch}^{-1}=(d+2m)/(4m(d+2M))$. $\square$

The same limiting calculation in regular Kruskal coordinates is given in
Theorem 2 below, including the sign of the generator equation.

---

## 3. Smooth Kruskal coordinates and null second fundamental forms

Fix a rod and let $\kappa=\kappa_i$. On the exterior $\rho>0$, define
$$\boxed{\;P:=\rho\,e^{\kappa t},\qquad Q:=-\rho\,e^{-\kappa t},\qquad
\rho^2=-PQ,\qquad e^{2\kappa t}=-\frac{P}{Q}.\;}
\tag{3.1}$$
The bifurcation sphere is $P=Q=0$. Because $U$ and $\gamma$ are even in $\rho$,
all metric functions are smooth functions of $-PQ$ and $z$; (3.1) therefore
extends the metric smoothly across the bifurcation surface. Put
$$\boxed{\;R(s):=\mathsf E(s)=\frac{\mathcal D(s)^2}{\mathcal C(s)^2}
=\frac{\mathcal C(s)^2}{\kappa^2}.\;}
\tag{3.2}$$

### Theorem 2 (second-order Kruskal metric)

*In the coordinates $(P,Q,z,\varphi)$, near $P=Q=0$ on fixed $z$ interior to the
rod,*
$$\boxed{\begin{aligned}
ds^2={}&R(s)\Big[
-dP\,dQ
+\frac{g_2-2u_1}{2}\big(Q^2dP^2+P^2dQ^2\big)
+g_2\,P Q\,dP\,dQ
\Big] \\
&\quad +R(s)\big[1-2(g_2-u_1)P Q\big]\,dz^2
+\frac{1}{\mathcal C(s)^2}\big[1+2u_1 P Q\big]\,d\varphi^2
+O\big((|P|+|Q|)^4\big),
\end{aligned}}
\tag{3.3}$$
*where the coefficients are smooth functions of $z$ (with $dz^2$ understood as a
1-form; no $Pz,Qz,P\varphi,Q\varphi$ cross terms occur). Equivalently,
$g_{PQ}=-R/2+O(PQ)$ and $g_{PP}=R(g_2-2u_1)Q^2/2+O_4$,
$g_{QQ}=R(g_2-2u_1)P^2/2+O_4$. The Killing vector $\chi=\partial_t$ is*
$$\boxed{\;\chi=\kappa\big(P\partial_P-Q\partial_Q\big).\;}
\tag{3.4}$$

**Proof.** From (2.3), keeping terms through order $\rho^2$,
$$g_{tt}=-\mathcal C^2\rho^2(1+2u_1\rho^2),\quad
g_{\rho\rho}=g_{zz}^{\rm radial}=\frac{\mathcal D^2}{\mathcal C^2}
(1+2(g_2-u_1)\rho^2),$$
$$g_{\varphi\varphi}=\frac1{\mathcal C^2}(1-2u_1\rho^2),\qquad
g_{\rho z}=g_{\rho\varphi}=g_{z\varphi}=0.$$
Put $a=dP/P$, $b=dQ/Q$. From (3.1),
$$d\rho=\frac{\rho}{2}(a+b),\qquad
\kappa\rho\,dt=\frac{\rho}{2}(a-b),\qquad
d\rho^2-\kappa^2\rho^2dt^2=-dP\,dQ.$$
Substituting into the two-dimensional $(t,\rho)$ part and using
$\mathcal C^2=\kappa^2R$ gives
$$g_{tt}dt^2+g_{\rho\rho}d\rho^2
=R\Big[-dP\,dQ+\frac{g_2-2u_1}{2}\big(Q^2dP^2+P^2dQ^2\big)
+g_2PQ\,dP\,dQ\Big]+\cdots,$$
because $\rho^4(dP/P)^2=Q^2dP^2$ and $\rho^4(dP/P)(dQ/Q)=PQ\,dP\,dQ$.
The $dz^2,d\varphi^2$ terms follow from $\rho^2=-PQ$, and the absence of
$Pz$, etc., follows from the original diagonal metric. The identity
$\chi=\partial_t=\kappa(P\partial_P-Q\partial_Q)$ is immediate from (3.1).
$\square$

At $S:=\{P=Q=0\}$, $\partial_P$ and $\partial_Q$ are null and orthogonal to
the 2-sphere. Define normalized null normals
$$\boxed{\;\ell:=\sqrt{\frac{2}{R}}\,\partial_P,\qquad
n:=\sqrt{\frac{2}{R}}\,\partial_Q,\qquad
\ell\cdot n=-1,\qquad
\ell\cdot\partial_z=\ell\cdot\partial_\varphi=n\cdot\partial_z=n\cdot\partial_\varphi=0.\;}
\tag{3.5}$$
Let
$$\hat e_2:=R^{-1/2}\partial_z,\qquad
\hat e_3:=\mathcal C\,\partial_\varphi
\tag{3.6}$$
be an orthonormal basis of $TS^2$. For a null normal $v\in\{\ell,n\}$ define
$$B^{(v)}_{AB}:=\frac12\mathcal L_v g_{AB}\quad(A,B\in\{z,\varphi\}),
\qquad
\theta_v:=\operatorname{tr}_{S^2}B^{(v)},\qquad
\sigma^{(v)}_{AB}:=B^{(v)}_{AB}-\frac12\theta_v\,h_{AB}.
\tag{3.7}$$

### Theorem 3 (vanishing null extrinsic data on bifurcation and horizon)

*On every bifurcation 2-sphere $S$,*
$$\boxed{\;B^{(\ell)}_{AB}=B^{(n)}_{AB}=0,\qquad
\theta_\ell=\theta_n=0,\qquad
\sigma^{(\ell)}=\sigma^{(n)}=0,\qquad
\omega_\ell=\omega_n=0.\;}
\tag{3.8}$$
*On the future Killing horizon $Q=0$ the affine generator
$L=\partial_P$ (and hence $\ell$) has $\theta=\sigma=\omega=0$ identically for
all $P$; on the past horizon $P=0$ the same holds for $N=\partial_Q$.*

**Proof.** Since $g_{AB}=g_{AB}(z,\rho^2)=g_{AB}(z,-PQ)$ is independent of $t$,
$$\frac12\mathcal L_{\partial_P}g_{AB}
=\frac12\partial_Pg_{AB},\qquad
\frac12\mathcal L_{\partial_Q}g_{AB}
=\frac12\partial_Qg_{AB}.
\tag{3.9}$$
By (3.3), both $g_{zz}$ and $g_{\varphi\varphi}$ are functions of $P Q$.
Thus $\partial_Pg_{AB}$ is proportional to $Q$ and $\partial_Qg_{AB}$ is
proportional to $P$. At $P=Q=0$, both vanish. On $Q=0$, the first remains zero
for all $P$; on $P=0$, the second remains zero. Scaling by
$\sqrt{2/R}$ does not change vanishing. The antisymmetric twist part vanishes
because the sphere tangent space is two-dimensional and the gradient terms
vanish; more directly, $\ell$ and $n$ are hypersurface-orthogonal at $S$ in the
$(P,Q)$ coordinate planes. $\square$

---

## 4. First mixed null-normal derivatives: focusing and shear generation

The vanishing of the second fundamental forms on $S$ does not mean that its
null-neighbouring geometry is trivial. Differentiating once in the *other* null
direction gives exact non-zero data.

### Theorem 4 (mixed-normal focusing and shear derivatives)

*On the interior $0<s<2m$ of either neutral rod define*
$$\boxed{\;
\Theta(s):=\frac{q_0(s)^2}{R(s)}
=\kappa^2\mathsf G(s)\,q_0(s)^2
=\frac{(\mathcal C'(s))^2}{\mathcal D(s)^2},
\;}
\tag{4.1}$$
$$\boxed{\;
\Sigma(s):=-\frac{g_2(s)}{R(s)}
=\frac{\mathcal C(s)\mathcal C''(s)}{2\mathcal D(s)^2}
=\frac{\kappa^2}{2}\mathsf G(s)\big(-4u_1(s)+q_0(s)^2\big).
\;}
\tag{4.2}$$
*Then, in the null frame (3.5)–(3.6) at the bifurcation sphere $S$,*
$$\boxed{\begin{aligned}
\left.\partial_n\theta_\ell\right|_S
=\left.\partial_\ell\theta_n\right|_S & = \Theta(s),\\
\left.\partial_n\sigma^{(\ell)}_{\hat2\hat2}\right|_S
=\left.\partial_\ell\sigma^{(n)}_{\hat2\hat2}\right|_S & = +\Sigma(s),\\
\left.\partial_n\sigma^{(\ell)}_{\hat3\hat3}\right|_S
=\left.\partial_\ell\sigma^{(n)}_{\hat3\hat3}\right|_S & = -\Sigma(s),
\end{aligned}}
\tag{4.3}$$
*where off-diagonal shear components vanish at $S$. Equivalently, the full
mixed derivatives of the diagonal second fundamental forms are*
$$\left.\partial_n B^{(\ell)}_{\hat2\hat2}\right|_S
=\frac{\Theta}{2}+\Sigma,\qquad
\left.\partial_n B^{(\ell)}_{\hat3\hat3}\right|_S
=\frac{\Theta}{2}-\Sigma.
\tag{4.4}$$
*In particular $\Theta(s)\ge0$, with equality at a point of the rod iff
$q_0(s)=0$.*

**Proof.** Use unnormalized $L=\partial_P$. Since $g_{Pz}=g_{P\varphi}=0$,
$$B^{(L)}_{AB}=\frac12\partial_Pg_{AB}.
$$
From (3.3),
$$B^{(L)}_{zz}=-R(g_2-u_1)Q+\cdots,\qquad
B^{(L)}_{\varphi\varphi}=\frac{u_1}{\mathcal C^2}Q+\cdots.
\tag{4.5}$$
Differentiating with respect to $Q$ at $S$ yields
$$\left.\partial_QB^{(L)}_{zz}\right|_S=-R(g_2-u_1),\qquad
\left.\partial_QB^{(L)}_{\varphi\varphi}\right|_S=\frac{u_1}{\mathcal C^2}.
\tag{4.6}$$
Pass to the orthonormal sphere basis: divide the first by $g_{zz}=R$ and
multiply the second by $g^{\varphi\varphi}=\mathcal C^2$. Their sum is
$-(g_2-u_1)+u_1=2u_1-g_2=q_0^2/2$. Rescaling $L$ to
$\ell=\sqrt{2/R}L$ and differentiating along $n=\sqrt{2/R}\partial_Q$ multiplies
the derivative by $2/R$. Hence
$$\partial_n\theta_\ell|_S=\frac{2}{R}(2u_1-g_2)=\frac{q_0^2}{R}
=\Theta.$$
The trace-free parts of the two derivatives before the final $2/R$ factor are
$-g_2/2$ and $+g_2/2$; multiplying by $2/R$ gives $\Sigma=-g_2/R$ and
$-\Sigma$. Repeating with $N=\partial_Q$ and differentiating in $P$ gives the
same numbers. Equations (4.1)–(4.2) then follow from (2.4), (2.5) and
$\mathcal D=\mathcal C^2/\kappa$. $\square$

Thus a point with $q_0=0$ has zero mixed focusing but generally nonzero
mixed shear $\Sigma$. Both are determined locally by the transverse profile of
the horizon geometry.

---

## 5. Horizon generators, surface gravity, and Raychaudhuri identity

The exterior continuation through the rod has two null branches:
$Q=0$ (future horizon) and $P=0$ (past horizon) in the local Kruskal patch.

### Theorem 5 (generator and Raychaudhuri data)

*On the future horizon $Q=0$:*
1. *The vector $L=\partial_P$ is null and tangent to the horizon; its integral
   curves are affinely parameterized null geodesics, $\nabla_LL=0$.*
2. *The Killing vector restricts to $\chi=\kappa P L$ on the horizon, and*
$$\boxed{\;\nabla_\chi\chi=\kappa\,\chi\qquad(Q=0)\;}
\tag{5.1}$$
*so $\kappa$ of (2.6) is the future-horizon surface gravity.*
3. *The generator congruence has*
$$\theta_L=\sigma^{(L)}=0,\qquad \omega_L=0
\tag{5.2}$$
*identically on the horizon.*
4. *The Raychaudhuri identity for affine null generators,*
$$\boxed{\;\frac{d\theta_L}{dP}
=-\frac12\theta_L^2-\sigma^{(L)}_{ab}\sigma^{(L)\,ab}
+\omega^{(L)}_{ab}\omega^{(L)\,ab}
-R_{ab}L^aL^b,\;}
\tag{5.3}$$
*holds on the horizon with every term equal to zero. In the neutral vacuum this
is immediate; in the charged Harrison family the Einstein–Maxwell null energy
condition saturates on the horizon, $R_{ab}L^aL^b=0$.*

**Proof.** From (3.3), on $Q=0$ the components $g_{PP}$ and the $P Q$ corrections
vanish at $Q=0$ together with their first transverse derivatives there, so
directly for $L=\partial_P$ one has $\Gamma^a_{PP}|_{Q=0}=0$; hence
$\nabla_LL=0$. Equation (3.4) gives
$\chi=\kappa P L$ on $Q=0$; since $\chi(P)=\kappa P$,
$$\nabla_\chi\chi=\chi(\kappa P)L+(\kappa P)^2\nabla_LL
=\kappa^2P\,L=\kappa\chi.$$
Vanishing of $\theta,\sigma,\omega$ was proved in Theorem 3. For the neutral
vacuum, $R_{ab}=0$. For the charged Harrison family, write
$\mathcal F=d\Phi\wedge dt$. On a horizon rod $\Phi(z,\rho)$ is even in $\rho$
and tends to a $z$-independent constant $\Phi_H$; consequently
$\partial_z\Phi=0$ at $\rho=0$. In the $(P,Q,z)$ coordinates the pullback of
$\mathcal F$ has no $Qz$ component on $Q=0$, and its only component pairing with
$L=\partial_P$ is proportional to $dQ$. The norm of that covector uses
$g^{QQ}$; from the metric (3.3), on $Q=0$ the matrix inverse has
$g^{QQ}=g_{PP}/(g_{PP}g_{QQ}-g_{PQ}^2)=0$ at $Q=0$ because $g_{PP}=O(Q^2)$ there. Therefore
$|\iota_L\mathcal F|^2=0$. Einstein–Maxwell gives
$R_{ab}L^aL^b=2|\iota_L\mathcal F|^2$ (the trace term vanishes because
$L^aL_a=0$), so $R_{ab}L^aL^b=0$. Since also
$d\theta_L/dP=\partial_P\theta_L=0$, (5.3) reduces to $0=0$. $\square$

**Remark.** Theorem 4 shows that the vanishing of (5.2) is special to horizon
propagation: moving off the bifurcation in the opposite null direction produces
the non-zero coefficients $\Theta,\Sigma$. Off the horizon the Einstein–Maxwell
term in (5.3) is non-negative, but no global off-horizon focusing theorem is
claimed here.

---

## 6. Exact near-merger, large-separation and midpoint asymptotics

The local coefficients of §2–§4 are explicit rational/radical functions of
$(s,d,m,n)$. We record their sharp pointwise limits and closed midpoint forms.

### Theorem 6 (neutral asymptotics)

*Fix $0<s<2m$ on a rod of mass $m=m_i$ and let $n=m_j$, $M=m+n$.*

1. *Surface gravity:*
$$\boxed{\begin{aligned}
\kappa_i(d)&=\frac{1}{4M}\left(1+\frac{n}{2mM}d+O(d^2)\right)
&&(d\to0),\\
\kappa_i(d)&=\frac{1}{4m}\left(1-\frac{2n}{d}+O(d^{-2})\right)
&&(d\to\infty).
\end{aligned}}
\tag{6.1}$$
2. *Mixed focusing and shear at fixed $s$:*
$$\boxed{\begin{aligned}
\lim_{d\to0}\Theta(s)&=
\frac{(M-s)^2}{4sM^2(2M-s)},&
\lim_{d\to0}\Sigma(s)&=
\frac{3M^2-4Ms+2s^2}{8sM^2(2M-s)},\\
\lim_{d\to\infty}\Theta(s)&=
\frac{(m-s)^2}{4m^2s(2m-s)},&
\lim_{d\to\infty}\Sigma(s)&=
\frac{3m^2-4ms+2s^2}{8m^2s(2m-s)}.
\end{aligned}}
\tag{6.2}$$
3. *For equal masses $m_1=m_2=m$ at the rod midpoint $s=m$:*
$$\boxed{\begin{aligned}
\Theta_{\rm mid}(d)&=
\frac{m^2(d+2m)^2}
     {4(d+m)^3(d+3m)(d+4m)^2},\\
\Sigma_{\rm mid}(d)&=
\frac{(d+2m)^2\big(d^4+8d^3m+22d^2m^2+22dm^3+6m^4\big)}
     {8m^2(d+m)^3(d+3m)(d+4m)^2}.
\end{aligned}}
\tag{6.3}$$
*Their explicit series are*
$$\boxed{\begin{aligned}
\Theta_{\rm mid}(d)&=
\frac{1}{48m^2}-\frac{17}{288m^3}d
+\frac{775}{6912m^4}d^2+O(d^3)
&&(d\to0),\\
\Sigma_{\rm mid}(d)&=
\frac{1}{16m^2}+\frac{5}{96m^3}d
-\frac{193}{2304m^4}d^2+O(d^3)
&&(d\to0),\\
\Theta_{\rm mid}(d)&=\frac{m^2}{4d^4}+O(d^{-5})
&&(d\to\infty),\\
\Sigma_{\rm mid}(d)&=
\frac{1}{8m^2}-\frac{1}{4md}
+\frac{5}{4d^2}-\frac{6m}{d^3}
+\frac{223m^2}{8d^4}+O(d^{-5})
&&(d\to\infty).
\end{aligned}}
\tag{6.4}$$

**Proof.** Substituting (1.8), (2.1), (2.2), and (2.4) into the definitions
(4.1)–(4.2) and simplifying gives rational identities. Setting $d=0$ and $d\to\infty$
gives (6.2); substituting $n=m,s=m$ gives (6.3); Taylor and Laurent expansions
give (6.4). All steps are reproduced exactly in `verify.py`. $\square$

**Interpretation of two conspicuous limits.**
- At $d=0$ the two rods combine into a single rod of total mass $M$, and
  (6.2) are the corresponding combined-Schwarzschild horizon quantities at the
  coordinate $s$.
- At large $d$ each rod is asymptotically isolated. At the midpoint $s=m$ of an
  isolated Schwarzschild rod $q_0=0$, so $\Theta_{\rm mid}$ vanishes at leading
  order and is generated only by the $O(d^{-4})$ tidal interaction, whereas
  $\Sigma_{\rm mid}$ remains the finite isolated-rod limit $1/(8m^2)$.

---

## 7. Charged Harrison deformation and extremal limit

Let $(U_0,\gamma_0)$ be the neutral seed with rod parameters $\mu_i>0$ and
$\mu=\mu_i,\ \nu=\mu_j$. Let $\mathcal C_{\rm seed},\mathcal D_{\rm seed}$
and $\kappa_{\rm seed}$ be the neutral coefficients of §2 evaluated with
$(m,n)=(\mu,\nu)$.

### Theorem 7 (charged scaling and MP limit)

*For the charged Harrison family (1.10), on the same seed rods,*
$$\boxed{\;
\mathcal C_{\rm ch}(s)=\frac{\mathcal C_{\rm seed}(s)}{\mathfrak a},
\qquad
\mathcal D_{\rm ch}(s)=\mathcal D_{\rm seed}(s),
\qquad
\kappa_{\rm ch}=\frac{\kappa_{\rm seed}}{\Lambda},
\quad \Lambda=\mathfrak a^2.
\;}
\tag{7.1}$$
*Consequently the null extrinsic coefficients of Theorems 3–4 satisfy*
$$\boxed{\;
\Theta_{\rm ch}(s)=\frac{\Theta_{\rm seed}(s)}{\Lambda},
\qquad
\Sigma_{\rm ch}(s)=\frac{\Sigma_{\rm seed}(s)}{\Lambda},
\qquad
\omega_{\rm ch}=0,
\;}
\tag{7.2}$$
*while the vanishing statements (3.8) and the Raychaudhuri identity (5.3)
continue to hold.*

*In physical parameters ($\mu_i=\sigma m_i$, $\mathfrak a=(1+\sigma)/(2\sigma)$,
$\Lambda=(1+\sigma)^2/(4\sigma^2)$), the surface gravity is (1.11). It has the
limits*
$$\boxed{\begin{aligned}
\kappa_i^{(\alpha)}(1,d)&=\frac{d+2m_i}{4m_i(d+2M)}
&&\text{(neutral limit)},\\
\kappa_i^{(\alpha)}(\sigma,d)&\sim\frac{\sigma}{m_i}\quad(\sigma\to0^+,\ d>0)
&&\text{(extremal MP limit)}.
\end{aligned}}
\tag{7.3}$$

**Proof.** Near a seed rod $y=e^{2U_0}\to0$, so
$\mathfrak a-\mathfrak b y\to\mathfrak a$. Since
$U=U_0-\ln(\mathfrak a-\mathfrak b y)$, the coefficient of $\rho$ in $e^U$
is multiplied by $1/\mathfrak a$, while $\gamma=\gamma_0$ leaves
$\mathcal D$ unchanged. This proves (7.1). The mixed coefficients scale as
squares of first derivatives or products of two $\mathcal C$-factors, each
giving $1/\mathfrak a^2=1/\Lambda$; explicitly,
$\Theta=(\mathcal C')^2/\mathcal D^2$ and
$\Sigma=\mathcal C\mathcal C''/(2\mathcal D^2)$. The neutral case is
$\sigma=1$; letting $\sigma\to0$ in (1.11) gives the second line of (7.3).
At the degenerate extremal point horizons the local Kruskal construction
degenerates in the limit, so (7.2) is stated at fixed nonzero $\sigma$ on the
seed rods and is not asserted uniformly on shrinking rods up to the MP points.
$\square$

---

## 8. Separation of archived, classical and new material

| Item | Origin |
|---|---|
| Weyl metric, rod potentials, $\gamma$ equations, horizon metric $\mathsf E,\mathsf G,\mathsf C_{\rm arch}$ | Classical Weyl/Israel–Khan rods; archived d1 audit, Volume I m2, Volume II m4 (A) |
| Near-horizon $U$ expansion coefficients $u_1,q_0$ and $q_0'=-4u_1$ | Archived Volume II m4, Lemma 4 (A); rechecked in `verify.py` |
| Charged Harrison solution and archived surface-gravity formula | Archived Volume I m7 (A); checked here |
| Local coefficients $\mathcal C,\mathcal D$, $\gamma$ coefficient $g_2$, Theorems 1–2 | New proof here (P) |
| Null second fundamental forms, mixed-normal focusing/shear $\Theta,\Sigma$, Theorems 3–4 | New here (P) |
| Kruskal horizon generator geometry and Raychaudhuri theorem, Theorem 5 | New here (P) |
| Pointwise merger/large-$d$ limits, midpoint rational formulas and series, Theorem 6 | New here (P) |
| Charged scaling and MP degeneracy of $\kappa$, Theorem 7 | New here (P) |
| Exact symbolic and 80-digit checks | `verify.py` $\to$ `verify_output.txt` (C) |

The classical differential-geometric ingredients are only: the null second
fundamental form of a codimension-two surface, the Rindler/Kruskal form of a
bifurcate Killing horizon, the elementary Raychaudhuri identity for an affine
null congruence, and the Einstein–Maxwell null contraction
$R_{ab}k^ak^b=2|\iota_kF|^2$ for a null vector. The Raychaudhuri identity is
used as an algebraic identity and all specialized statements are checked
directly. No literature-priority claim is made.

---

## 9. Scope, limitations and non-claims

- **Static, axisymmetric two-rod exact solutions only.** The report is exact
  mathematics for the neutral Israel–Khan/Bach–Weyl family and its static
  Harrison deformation. It makes no claim about dynamical mergers, horizons in
  generic evolution, or numerical relativity.
- **Local Kruskal extension.** The metric expansion (3.3) is proved to the
  order needed for the null second fundamental forms and their mixed
  derivatives. No global Kruskal diagram, maximal extension, or future
  completeness statement is made.
- **Horizon interior.** All formulas are on $0<s<2m_i$. The inner conical
  point $s=2m_i$ (where $d>0$) and the coalescence limit $d\to0$ at fixed
  $s\to2m_i$ require a boundary-layer treatment; the pointwise limits (6.2)
  are not claimed uniformly up to the tip. The midpoint theorem (6.3)–(6.4)
  avoids the tip.
- **Null focusing.** Theorem 4 computes the first mixed null-normal derivative
  at the bifurcation sphere. It does not classify off-horizon null geodesic
  congruences or light rings (archived separately).
- **Charged family.** The calculation applies to the common-charge-ratio
  Harrison family (1.10). The charged scaling (7.1)–(7.2) is at fixed
  non-extremal seed rod and is not asserted uniformly in the extremal limit.
- **Raychaudhuri equation.** Theorem 5 establishes the Raychaudhuri identity
  on the Killing horizon. The off-horizon evolution of generic congruences is
  not solved.
- **No duplication.** Archived intrinsic horizon geometry, horizon tidal
  tensor/Petrov type, Kretschmann boundary layer, thermodynamics, multipoles
  and light-ring classifications are used only as inputs and are not
  re-proved.

---

## 10. Reproduction

Run
```bash
python3 verify.py > verify_output.txt
```
in this directory. The script uses only `sympy` and fixed-precision `mpmath`
(80 decimal digits), has no network or random dependence, and its output ends
with `ALL CHECKS PASSED`. It verifies:
- the archived horizon expressions (1.5)–(1.8) and the identities
  (2.4)–(2.5), including constancy of $\kappa$;
- the definitions and equivalences for $\Theta,\Sigma$ in (4.1)–(4.2);
- the fixed-$s$ limits (6.2), the equal-mass midpoint rational formulas (6.3),
  and every coefficient displayed in (6.4) and (6.1);
- the charged scaling (7.1)–(7.2), the neutral reduction and the extremal
  $\kappa\sim\sigma/m_i$ coefficient;
- independent 80-digit finite-difference checks of $\mathcal C'$,
  $\mathcal C''$, $\Theta,\Sigma$ at fixed rational witnesses and of the
  near-merger/large-separation limits.
