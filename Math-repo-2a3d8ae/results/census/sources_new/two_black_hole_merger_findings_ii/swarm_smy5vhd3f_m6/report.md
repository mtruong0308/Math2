# Geroch–Hansen multipole moments of the charged Harrison two-rod Weyl family

**Status key:** (A) archived input used; (P) proved/derived in this directory; (C) verified by deterministic symbolic/high-precision computation; (L) classical tool with verified source; (O) limitation / not claimed.

| Item | Files | Status |
|---|---|---|
| Neutral two-rod seed and its Geroch–Hansen moments | `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m3/report.md` | (A) |
| Charged Harrison two-rod solution and parameters | `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m7/report.md` | (A) |
| Exact Ernst reduction $\xi=C t$, $q=S t$ of the Harrison family | §2; `verify.py` Part 1–2 | (P)+(C) |
| Proportional-potential scaling theorem for Geroch–Hansen moments | §3; `verify.py` Part 3 | (P)+(C) |
| Explicit charged coordinate and centre-of-mass moments | §4–5; `verify.py` Part 4–5 | (P)+(C) |
| Near-merger, large-separation and extremal Majumdar–Papapetrou limits | §5–7; `verify.py` Part 5 | (P)+(C) |
| Sources and separation of archived/classical/new material | `sources.md` | (A)+(L)+(P) |
| Scope, limitations and non-claims | §8 | (O) |

**Summary of the main new results.**
* In the Ernst variables $\mathcal E=f-\Phi^2$, $\xi=(1-\mathcal E)/(1+\mathcal E)$, $q=2\Phi/(1+\mathcal E)$ of the charged Harrison family of m7, one has the exact pointwise identities
  $$\xi=\cosh\alpha\,t,\qquad q=\sinh\alpha\,t,\qquad t=\frac{1-e^{2U_0}}{1+e^{2U_0}}=\xi_{\rm seed},$$
  where $t$ is the Ernst potential of the neutral two-rod seed. Thus the charged family is a constant linear rescaling $(C,S)$ of the neutral seed potential in the Ernst representation, with $C^2-S^2=1$.
* Since the auxiliary spatial metric $h_{ab}$ and its conformal compactification depend only on $\gamma=\gamma_0$ and the Weyl coordinates, and the Geroch–Hansen recursion is linear in the scalar potential for a fixed conformal Ricci tensor, all Geroch–Hansen multipoles scale linearly: with $C=\cosh\alpha=1/\sigma$ and $S=\sinh\alpha=v/\sigma$,
  $$P_n=C\,\widehat M^{\rm seed}_n(\sigma m_1,\sigma m_2,d),\qquad Q_n=S\,\widehat M^{\rm seed}_n(\sigma m_1,\sigma m_2,d)=vP_n .$$
  In particular the electric multipoles are exactly proportional to the mass multipoles, and all spin/current moments vanish.
* This yields exact closed forms through order eight, exact centre-of-mass quadrupole
  $$P_2^{\rm cm}=\frac{m_1m_2}{M}\,d\,(d+2\sigma M)>0,$$
  a sharp two-sided bound for it, exact near-merger linear coefficients through $n=8$, all-order large-separation leading asymptotics, and the exact Majumdar–Papapetrou limit $P_n=Q_n=\sum_i m_i(\pm d/2)^n$.
* All identities and asymptotic laws are verified deterministically in `verify.py` (SymPy exact algebra and 80-digit mpmath), whose saved output ends with `ALL CHECKS PASSED`.

## 1. Setting, conventions and archived inputs

Use $G=c=1$. The charged family of m7 is the static axisymmetric electrovacuum metric and potential
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],\qquad A=\Phi(\rho,z)\,dt, \tag{1.1}$$
with the two rods
$$I_1=[-d/2-2\mu_1,-d/2],\qquad I_2=[d/2,d/2+2\mu_2],\qquad d>0, \tag{1.2}$$
where the seed parameters are
$$\mu_i:=\sigma m_i>0,\qquad M:=m_1+m_2,\qquad D:=m_2-m_1,\qquad p:=m_1m_2=\frac{M^2-D^2}{4}. \tag{1.3}$$
Here $m_i>0$ are the physical horizon mass parameters of m7, and
$$v:=\tanh\alpha\in(-1,1),\qquad \sigma:=\sqrt{1-v^2}=\operatorname{sech}\alpha\in(0,1],\qquad s_0:=d+2\sigma M. \tag{1.4}$$
To avoid a notation clash with m7, we denote
$$\mathsf C:=\cosh\alpha=\frac1\sigma,\qquad \mathsf S:=\sinh\alpha=\frac v\sigma,\qquad \mathsf C^2-\mathsf S^2=1. \tag{1.5}$$
Thus m7's half-angle constants are $A_{\rm m7}=\cosh^2(\alpha/2)=(\mathsf C+1)/2$, $B_{\rm m7}=\sinh^2(\alpha/2)=(\mathsf C-1)/2$, and $k_{\rm m7}=\cosh(\alpha/2)\sinh(\alpha/2)=\mathsf S/2$. We write $A:=A_{\rm m7}$, $B:=B_{\rm m7}$ below.

The seed neutral Weyl solution is determined by $U_0=U_{I_1}+U_{I_2}$ and $\gamma_0$, with $y:=e^{2U_0}$ and $\gamma=\gamma_0$ in the charged family (m7 Theorem 1):
$$e^{2U}=\frac{y}{(A-By)^2},\qquad \Phi=\frac{k(1-y)}{A-By}\quad\left(k=\frac{\mathsf S}{2}\right),\qquad \gamma=\gamma_0. \tag{1.6}$$
The neutral seed has total ADM mass $M_0:=\mu_1+\mu_2=\sigma M$, mass difference $D_0:=\mu_2-\mu_1=\sigma D$, and $s_0=d+2M_0$.

**Archived inputs (A).** We use:
* m7 Theorem 1 and equations (4)–(7) for the charged family (1.6), its parameters $m_i,q_i=vm_i$, $Q=vM$, and $\gamma=\gamma_0$.
* m3 §§2–6 for the neutral seed Geroch–Hansen moments $\widehat M_n^{\rm seed}(\mu_1,\mu_2,d)$ of the rods (1.2): in particular the axis rational function (m3 (2.1)), the static generating function (m3 (3.7)–(3.9)), the explicit coordinate moments through $n=8$ (m3 (4.1)), the structural theorem (m3 Theorem 4.1), the centre-of-mass moments and exact quadrupole (m3 (5.3)–(5.7)), and the large- and small-rod limits (m3 §6). We do not re-prove these archived results.

## 2. Exact Ernst reduction of the charged Harrison family

For a static electrovacuum spacetime the Ernst potentials are real:
$$\mathcal E:=f-\Phi^2,\qquad f=e^{2U},\qquad \xi:=\frac{1-\mathcal E}{1+\mathcal E},\qquad q:=\frac{2\Phi}{1+\mathcal E}. \tag{2.1}$$
These are the conventions of the stationary electrovacuum moment formalism (L: Geroch 1970; Hansen 1974; Fodor–Hoenselaers–Perjés 1989; Fodor–Costa Filho–Hartmann 2021), and agree with the static normalization used in m3.

**Proposition 2.1 (Ernst reduction).** Let $y=e^{2U_0}$, $t:=(1-y)/(1+y)$. In the charged Harrison family (1.6):
$$\boxed{\ \mathcal E=\frac{Ay-B}{A-By},\qquad \xi=\mathsf C\,t,\qquad q=\mathsf S\,t\ } \tag{2.2}$$
pointwise outside the rods and the strut axis. Here $t$ is exactly the Ernst potential $\xi_{\rm seed}$ of the neutral seed.

*Proof.* Using $A-B=1$ and $k^2=AB$,
$$f-\Phi^2=\frac{y}{(A-By)^2}-\frac{k^2(1-y)^2}{(A-By)^2}
=\frac{y-AB(1-y)^2}{(A-By)^2}.$$
The numerator factors as
$$y-AB(1-y)^2=(A-By)(Ay-B),$$
because $A^2+B^2=(A-B)^2+2AB=1+2AB$. Hence $\mathcal E=(Ay-B)/(A-By)$. Furthermore
$$1-\mathcal E=\frac{(A+B)(1-y)}{A-By},\qquad 1+\mathcal E=\frac{1+y}{A-By},$$
so
$$\xi=\frac{1-\mathcal E}{1+\mathcal E}=(A+B)\frac{1-y}{1+y}=\mathsf C\,t,\qquad
q=\frac{2\Phi}{1+\mathcal E}=\frac{2k(1-y)}{1+y}=\mathsf S\,t.$$
$\square$

**Corollary 2.2 (axis Ernst data).** On the upper axis $z>d/2+2\mu_2$, the seed potential is the archived rational function
$$t(z)=\frac{M_0z+\tfrac12D_0d}{z^2-D_0z-\tfrac14d(d+2M_0)}=\sum_{n=0}^{\infty}\frac{\alpha_n}{z^{n+1}}, \tag{2.3}$$
with
$$\alpha_0=M_0,\qquad \alpha_1=\frac{D_0s_0}{2},\qquad
\alpha_{n+2}=D_0\,\alpha_{n+1}+\frac{d(d+2M_0)}{4}\,\alpha_n\quad(n\ge0). \tag{2.4}$$
The charged axis FHP coefficients are therefore
$$m_n=\mathsf C\,\alpha_n,\qquad q_n=\mathsf S\,\alpha_n,\qquad q_n=v\,m_n\qquad(n\ge0). \tag{2.5}$$
As in the neutral archive, the axis coefficients $m_n$ are **not** the Geroch–Hansen moments beyond $n=3$; eq. (2.2) will instead give the exact Geroch–Hansen moments directly.

## 3. Static electrovacuum moments and the proportional-potential theorem

Let $\tilde h_{\tilde a\tilde b}=\Omega^2 h_{ab}$ be the conformally compactified spatial metric with $\Omega=\tilde r^2$ in the coordinates $\tilde\rho=\rho/r^2,\ \tilde z=z/r^2$, $r^2=\rho^2+z^2$, as in the standard axisymmetric formalism (L: Fodor et al. 2021, §3). For a real scalar $\phi$ near spatial infinity put $\tilde\phi=\Omega^{-1/2}\phi$ and set (in the static real case)
$$\mathcal P^{(0)}=\tilde\phi,\qquad \mathcal P^{(1)}_{\tilde a}=\tilde\nabla_{\tilde a}\tilde\phi,\qquad
\mathcal P^{(n+1)}_{\tilde a_1\cdots\tilde a_{n+1}}
=\mathscr C\!\left[\tilde\nabla_{\tilde a_{n+1}}\mathcal P^{(n)}_{\tilde a_1\cdots\tilde a_n}
-\tfrac12 n(2n-1)\tilde R_{\tilde a_1\tilde a_2}\mathcal P^{(n-1)}_{\tilde a_3\cdots\tilde a_{n+1}}\right], \tag{3.1}$$
where $\tilde R_{\tilde a\tilde b}$ is the Ricci tensor of $\tilde h$ and $\mathscr C$ denotes the symmetric trace-free part. Taking $\phi=\xi$ gives the mass multipoles $P_n$ (and identically zero current multipoles because $\xi$ is real); taking $\phi=q$ gives the electric moments $Q_n$ (and zero magnetic moments). With the standard Hansen scalar normalization, for axial symmetry
$$M_n=\frac{1}{(2n-1)!!}\,\hat M_n,\qquad \hat M_n=\mathcal P^{(n)}_{\tilde z\cdots\tilde z}\big|_\Lambda. \tag{3.2}$$
This is the definition used for $P_n$ and $Q_n$ below (equivalently the normalization of m3 and Fodor et al. (2021)).

**Lemma 3.1 (linearity of the moment recursion).** Fix the conformally compactified metric $\tilde h_{\tilde a\tilde b}$. If two smooth scalar potentials satisfy $\tilde\chi=\lambda\,\tilde\phi$ near conformal infinity for a constant $\lambda$, then their multipole tensors (and hence their axial scalar moments) satisfy
$$\mathcal P^{(n)}[\chi]=\lambda\,\mathcal P^{(n)}[\phi],\qquad M_n[\chi]=\lambda\,M_n[\phi]\quad(n\ge0). \tag{3.3}$$
*Proof.* The recursion (3.1) is linear in the pair $(\mathcal P^{(n)},\mathcal P^{(n-1)})$ for fixed $\tilde h$ and fixed $\tilde R_{\tilde a\tilde b}$; induction on $n$ gives (3.3). $\square$

**Theorem 3.2 (proportional-potential scaling).** Let $(t,h_{ab})$ be a static axisymmetric vacuum solution, with $t$ real. Let $\mathsf C>0$ and $\mathsf S\in\mathbb R$ satisfy $\mathsf C^2-\mathsf S^2=1$, and define
$$\xi:=\mathsf C\,t,\qquad q:=\mathsf S\,t. \tag{3.4}$$
Then $(\xi,q,h_{ab})$ solves the static electrovacuum Ernst equations with the **same** auxiliary three-metric $h_{ab}$. Its Geroch–Hansen mass and electric multipoles are
$$\boxed{\ P_n=\mathsf C\,M_n^{\rm vac},\qquad Q_n=\mathsf S\,M_n^{\rm vac}=vP_n\ } \tag{3.5}$$
where $M_n^{\rm vac}$ are the vacuum Geroch–Hansen moments of $t$ in the same conformal frame, and $v:=\mathsf S/\mathsf C$. In particular all current/spin moments and all magnetic moments vanish.

*Proof.* Write the static Ernst equations for real potentials as
$$\Theta\,\Delta\xi=2(\xi\nabla\xi-q\nabla q)\cdot\nabla\xi,\qquad
\Theta\,\Delta q=2(\xi\nabla\xi-q\nabla q)\cdot\nabla q,\qquad \Theta=\xi^2-q^2-1, \tag{3.6}$$
together with the Ricci equation; for the vacuum potential $t$ these hold with $q=0$. For (3.4),
$$\Theta=(\mathsf C^2-\mathsf S^2)t^2-1=t^2-1,\qquad
\xi\nabla\xi-q\nabla q=(\mathsf C^2-\mathsf S^2)t\nabla t=t\nabla t,$$
so both equations (3.6) reduce to the vacuum Ernst equation for $t$; the Ricci equation reduces likewise because
$\nabla_a\xi\nabla_b\xi-\nabla_aq\nabla_bq=(\mathsf C^2-\mathsf S^2)\nabla_at\nabla_bt=\nabla_at\nabla_bt$ and $s_a:=\xi\nabla_aq-q\nabla_a\xi=0$. Hence the same $h_{ab}$ works. The conformal compactification $\Omega$ and $\tilde h_{\tilde a\tilde b}$ depend only on $h_{ab}$, so they are identical for $(t,h)$ and $(\xi,q,h)$. Moreover $\tilde\xi=\mathsf C\,\tilde t$ and $\tilde q=\mathsf S\,\tilde t$. Applying Lemma 3.1 to $\phi=t$ with $\chi=\xi$ and with $\chi=q$ gives (3.5). $\square$

**Application to the charged two-rod family.** By m7, the charged solution has $\gamma=\gamma_0$ and the same Weyl coordinates as the neutral seed, so its auxiliary metric $h_{ab}=\operatorname{diag}(e^{2\gamma},e^{2\gamma},\rho^2)$ is exactly the seed metric $h_{ab}^{(0)}$. Proposition 2.1 gives $\xi=\mathsf C t$, $q=\mathsf S t$ with $t=\xi_{\rm seed}$ and $\mathsf C=1/\sigma$, $\mathsf S=v/\sigma$, $\mathsf C^2-\mathsf S^2=1$. Therefore:

**Theorem 3.3 (charged moments in terms of the neutral seed).** For every $n\ge0$ and for both the gap-midpoint coordinate frame and the centre-of-mass frame,
$$\boxed{\ P_n=\mathsf C\,M_n^{\rm seed},\qquad Q_n=\mathsf S\,M_n^{\rm seed}=v\,P_n\ }, \tag{3.7}$$
where $M_n^{\rm seed}$ are the neutral seed moments evaluated at $\mu_i=\sigma m_i$, $M_0=\sigma M$, $D_0=\sigma D$, $d$, and the same conformal origin. Explicitly, in the gap-midpoint frame,
$$\boxed{\ P_n=\frac1\sigma\,\widehat M^{\rm seed}_n(\sigma m_1,\sigma m_2,d),\qquad Q_n=vP_n\ }. \tag{3.8}$$
In particular $Q_n$ is not an independent multipole tower in this family: $Q_n=vP_n$ for all $n$.

## 4. Explicit charged coordinate moments and structural theorems

Set
$$M=m_1+m_2,\qquad D=m_2-m_1,\qquad p=m_1m_2=\frac{M^2-D^2}{4},\qquad s_0=d+2\sigma M. \tag{4.1}$$
Substituting $\mu_i=\sigma m_i$ into the archived neutral coordinate moments (m3 (4.1)) and multiplying by $1/\sigma$ gives the following exact charged coordinate moments (with the expansion origin at the gap midpoint $z=0$):
$$\begin{aligned}
P_0&=M,\\
P_1&=\frac{1}{2}D\,s_0,\\
P_2&=\frac{1}{4}\big(2\sigma D^2+Md\big)s_0,\\
P_3&=\frac{1}{8}D\,s_0\big(4\sigma^2D^2+4\sigma Md+d^2\big),\\
P_4&=\frac{s_0}{112}\big(56\sigma^3D^4+88\sigma^2D^2Md+28\sigma D^2d^2-4\sigma^2M^3d+14\sigma M^2d^2+7Md^3\big),\\
P_5&=\frac{D\,s_0}{672}\big(336\sigma^4D^4+736\sigma^3D^2Md+256\sigma^2D^2d^2-64\sigma^3M^3d\\
&\qquad\qquad\qquad +248\sigma^2M^2d^2+168\sigma Md^3+21d^4\big),
\end{aligned} \tag{4.2}$$
and the formulas for $P_6,P_7,P_8$ are obtained by the same literal substitution from m3 (4.1); they are checked identically in `verify.py` Part 4 and Part 5. For every $n$,
$$\boxed{\ Q_n=vP_n\ }. \tag{4.3}$$
For example $Q_0=vM=Q$, $Q_1=vP_1$, $Q_2=vP_2$, etc.

**Theorem 4.1 (structure of charged coordinate moments).** For all $n\ge0$:
1. $P_n$ is a polynomial in $m_1,m_2,d,\sigma$ (equivalently in $M,D,d,\sigma$), and $Q_n=vP_n$.
2. **(rod-exchange parity)** $P_n(M,-D,d,\sigma)=(-1)^nP_n(M,D,d,\sigma)$. Thus for equal masses $m_1=m_2$ ($D=0$) all odd mass and electric coordinate moments vanish identically.
3. For $n\ge1$, $P_n$ is divisible by $s_0=d+2\sigma M$.
4. **(touching limit $d=0$)** $P_n=M(\sigma D)^n$, $Q_n=vM(\sigma D)^n$ for all $n\ge0$; this is the single centred Reissner–Nordström black hole of mass $M$ and charge $vM$ located at $z=\sigma D$.
5. **(analytic single-rod point $d=-2\sigma M$)** $P_n=0$ for every $n\ge1$.

*Proof.* Items 1, 2, 4, 5 follow immediately from (3.8) and the corresponding statements of m3 Theorem 4.1 after the substitution $M\mapsto\sigma M$, $D\mapsto\sigma D$, $s\mapsto s_0$, and multiplication by $1/\sigma$; for item 4 note $\widehat M_n^{\rm seed}(\mu,0)=M_0D_0^n$. Item 3 is the seed factor $s_0$ of m3 Theorem 4.1(2). The value $d=-2\sigma M$ is an analytic continuation where the four rod endpoints collapse to the single contiguous rod $[-\sigma M,\sigma M]$; it is not a second physical regime. $\square$

**Remark 4.2 (normalization and current moments).** The formula $Q_n=vP_n$ includes $n=0$: $Q_0=vM=Q$ and $P_0=M$. All current/spin moments vanish because $\xi$ is real; all magnetic moments vanish because $q$ is real. This agrees with the purely electric character of the static family.

## 5. Centre-of-mass moments, quadrupole bounds and near-merger law

The mass dipole about the gap midpoint is $P_1=\tfrac12D s_0$, so the centre-of-mass coordinate is
$$z_{\rm cm}:=\frac{P_1}{M}=\frac{D(d+2\sigma M)}{2M}. \tag{5.1}$$
It coincides both with the seed centre-of-mass coordinate and with the physical mass-weighted rod-centre position:
$$c_1=-\frac d2-\sigma m_1,\qquad c_2=\frac d2+\sigma m_2,\qquad
z_{\rm cm}=\frac{m_1c_1+m_2c_2}{M}. \tag{5.2}$$
The centre-of-mass moments are defined by the standard translation law (m3 (5.2)–(5.3); L: Beig 1981)
$$P_n^{\rm cm}:=\sum_{k=0}^{n}\binom nk(-z_{\rm cm})^{n-k}P_k,\qquad Q_n^{\rm cm}=vP_n^{\rm cm}. \tag{5.3}$$
Because $z_{\rm cm}$ is the same as in the seed and $P_k=C\widehat M_k^{\rm seed}$,
$$\boxed{\ P_n^{\rm cm}=\frac1\sigma\,\widehat M^{\rm seed,cm}_n(\sigma m_1,\sigma m_2,d)\ }. \tag{5.4}$$
From m3 Theorem 5.1, for every $n\ge2$ the seed centre-of-mass moment has the form
$\widehat M_n^{\rm seed,cm}=P^{\rm seed}_n(\mu,d)/M_0^{n-1}$, where $P^{\rm seed}_n$ is polynomial and divisible by $\mu_1\mu_2\,d\,(d+2M_0)$. The small-rod expansion in §7 gives $\widehat M_n^{\rm seed,cm}=O(\sigma)$ when $\mu_i=\sigma m_i$ at fixed $d,m_i$ (the centre-of-mass shift (5.1) is finite in this limit, so it preserves the $O(\sigma)$ order); hence $P^{\rm seed}_n=M_0^{n-1}\widehat M_n^{\rm seed,cm}=O(\sigma^n)$, and the powers of $\sigma$ cancel in (5.4). Consequently, for every $n\ge2$,
$$\boxed{\ P_n^{\rm cm}=\frac{\mathcal P_n(m_1,m_2,d,\sigma)}{M^{n-1}},\qquad
\mathcal P_n\ \text{polynomial and divisible by}\ p\,d\,s_0\ }. \tag{5.5}$$
In particular $P_n^{\rm cm}$ is homogeneous of degree $n+1$ in $(m_1,m_2,d)$ at fixed $\sigma$; it vanishes at $d=0$, at the analytic point $d=-2\sigma M$, and when $m_1m_2=0$; and it has the same rod-exchange parity $(-1)^n$.

The first two centre-of-mass moments are especially simple:
$$\boxed{\ P_2^{\rm cm}=\frac{m_1m_2}{M}\,d\,(d+2\sigma M)=\frac{p\,d\,s_0}{M}=2\sigma p\,d+\frac{p}{M}d^2>0\ }, \tag{5.6}$$
$$\boxed{\ P_3^{\rm cm}=-\frac{pD}{M^2}\,d\,(d+\sigma M)(d+2\sigma M)\ }, \tag{5.7}$$
and $Q_n^{\rm cm}=vP_n^{\rm cm}$. The reduced centre-of-mass quadrupole is
$$\bar P_2^{\rm cm}:=\frac{P_2^{\rm cm}}{M^3}=\frac{m_1m_2\,d\,(d+2\sigma M)}{M^4}. \tag{5.8}$$
Since $0<\sigma\le1$ and $s_0=d+2\sigma M$,
$$\boxed{\ \frac{p\,d^2}{M}<P_2^{\rm cm}\le \frac{p\,d(d+2M)}{M}\quad(d>0)\, }, \tag{5.9}$$
where the upper equality holds at $\sigma=1$ (the neutral two-rod family) and the lower bound is approached as $\sigma\to0^+$ (the extremal limit, §7). Thus charging always lowers this fixed-$(m_i,d)$ centre-of-mass quadrupole, with the extremal value $p d^2/M$.

**Near-merger law ($d\to0$ at fixed $m_i,\sigma>0$).** By m3 (5.7) and homogeneity, for every fixed $n\ge2$,
$$\boxed{\ P_n^{\rm cm}=\sigma^{n-1}c_n(M,D)\,d+O(d^2),\qquad Q_n^{\rm cm}=v\,\sigma^{n-1}c_n(M,D)\,d+O(d^2)\ }, \tag{5.10}$$
where $c_n$ are the neutral archived linear coefficients evaluated at the physical $(M,D)$ (they are displayed explicitly for $n=2,\dots,8$; the homogeneity argument gives the same formula for every fixed $n\ge2$):
$$\begin{aligned}
c_2&=-\frac{D^2-M^2}{2}=2p,\\
c_3&=\frac{D(D^2-M^2)}{2}=-2Dp,\\
c_4&=-\frac{(D^2-M^2)(7D^2-M^2)}{14},\\
c_5&=\frac{D(D^2-M^2)(3D^2-M^2)}{6},\\
c_6&=-\frac{(D^2-M^2)(33D^4-18D^2M^2+M^4)}{66},\\
c_7&=\frac{D(D^2-M^2)(143D^4-110D^2M^2+15M^4)}{286},\\
c_8&=-\frac{(D^2-M^2)(143D^6-143D^4M^2+33D^2M^4-M^6)}{286}.
\end{aligned} \tag{5.11}$$
For $n=2$ the exact formula (5.6) gives the full expansion $P_2^{\rm cm}=2\sigma p\,d+\tfrac pM d^2$ without remainder. For equal masses $D=0$, (5.10) reduces to $P_{2k}^{\rm cm}=\sigma^{2k-1}c_{2k}(0,2m)d+O(d^2)$ and all odd centre-of-mass moments vanish.

## 6. Large-separation asymptotics

**Theorem 6.1 (large $d$ at fixed $m_i,v$ with $|v|<1$).** For every fixed $n\ge0$, as $d\to\infty$,
$$\boxed{\ P_n=\frac{d^n}{2^n}\big(m_2+(-1)^nm_1\big)+O(d^{n-1})\ }, \tag{6.1}$$
and for every fixed $n\ge2$,
$$\boxed{\ P_n^{\rm cm}=\frac{d^n}{M^n}\big(m_2m_1^n+m_1(-m_2)^n\big)+O(d^{n-1})\ }, \tag{6.2}$$
with $Q_n=vP_n$, $Q_n^{\rm cm}=vP_n^{\rm cm}$. In particular the leading large-separation mass and electric multipoles are independent of the charge parameter $\sigma$.

*Proof.* Insert $m_i^{\rm seed}=\sigma m_i$, $M_0=\sigma M$, $D_0=\sigma D$ into the archived seed asymptotics m3 (6.1)–(6.2). For the coordinate moments m3 (6.1) gives
$$\widehat M_n^{\rm seed}(\sigma m,d)=\frac{d^n}{2^n}\big(\sigma m_2+(-1)^n\sigma m_1\big)+O(d^{n-1})\quad(d\to\infty),$$
uniformly for fixed $\sigma>0$; multiplying by $C=1/\sigma$ gives (6.1). For the centre-of-mass moments m3 (6.2) gives
$$\widehat M_n^{\rm seed,cm}=\frac{d^n}{(\sigma M)^n}\big(\sigma m_2(\sigma m_1)^n+\sigma m_1(-\sigma m_2)^n\big)+O(d^{n-1})
=\sigma\,\frac{d^n}{M^n}\big(m_2m_1^n+m_1(-m_2)^n\big)+O(d^{n-1});$$
multiplying by $1/\sigma$ gives (6.2). $\square$

## 7. Extremal Majumdar–Papapetrou limit

Now fix $m_1,m_2>0$, $d>0$ and let $\alpha\to+\infty$, so $v\to1$, $\sigma\to0$, and $\mu_i=\sigma m_i\to0$. The rods shrink to the points $z=c_1=-d/2$ and $z=c_2=+d/2$. The limiting solution is the two-centre extremal Majumdar–Papapetrou metric of m7 Theorem 4, with
$$H=1+\frac{m_1}{R_1}+\frac{m_2}{R_2},\qquad e^{2U}\to H^{-2},\qquad \Phi\to\frac{H-1}{H},\qquad \gamma\to0,$$
and in the Ernst variables $\xi=q=H-1$ everywhere away from the two points (since $v\to1$).

**Theorem 7.1 (exact moments of the two-centre MP limit).** For every fixed $n\ge0$, as $\sigma\to0^+$ at fixed $m_1,m_2,d$,
$$\boxed{\ \lim_{\sigma\to0^+}P_n=\lim_{\sigma\to0^+}Q_n
=\frac{d^n}{2^n}\big(m_2+(-1)^nm_1\big)
=\sum_{i=1}^2m_i c_i^{\,n},\quad c_1=-\frac d2,\ c_2=+\frac d2\ }. \tag{7.1}$$
For equal masses $m_1=m_2=m$, this becomes
$$P_{2k+1}^{\rm MP}=Q_{2k+1}^{\rm MP}=0,\qquad
P_{2k}^{\rm MP}=Q_{2k}^{\rm MP}=\frac{m\,d^{2k}}{2^{2k-1}}, \tag{7.2}$$
while for unequal masses all moments are nonzero. The limiting centre-of-mass quadrupole is
$$\lim_{\sigma\to0^+}P_2^{\rm cm}=\frac{p\,d^2}{M},\qquad
\lim_{\sigma\to0^+}Q_2^{\rm cm}=\frac{p\,d^2}{M}. \tag{7.3}$$
More generally the limiting centre-of-mass moments are the point-mass moments translated to $z_{\rm cm}=Dd/(2M)$:
$$P_n^{\rm cm,MP}=Q_n^{\rm cm,MP}=\sum_{i=1}^2m_i\left(c_i-\frac{Dd}{2M}\right)^n. \tag{7.4}$$

*Proof.* Let $t_\sigma$ be the neutral seed axis Ernst potential (2.3). At fixed $z$ away from the shrinking rods, its rational expression has the uniform expansion
$$t_\sigma(z)=\frac{\sigma(Mz+\tfrac12Dd)}{z^2-\sigma Dz-\tfrac14d(d+2\sigma M)}
=\sigma\left(\frac{m_1}{z+d/2}+\frac{m_2}{z-d/2}\right)+O(\sigma^2). \tag{7.5}$$
Equivalently, the seed Weyl potential is $U_0=-\sigma(m_1/R_1+m_2/R_2)+O(\sigma^2)$ and its harmonic expansion coefficients satisfy $w_n=\sigma\sum_i m_i c_i^n+O(\sigma^2)$. In the archived static vacuum generating theorem (m3 Theorem 3.1), $Y_\sigma(u)=\sum_{n\ge0}w_nC_nu^n=O(\sigma)$. Hence $H(u)=\int_0^u2v(Y+2vY')^2dv=O(\sigma^2)$, $\kappa(u)=O(\sigma^2)$ with $\kappa'(0)=0$, and $v(u)=u(1+O(\sigma^2))$. Therefore the inverse $u(v)$ satisfies $u(v)=v+O(\sigma^2)$ and
$$y_\sigma(v)=e^{-\kappa(u(v))/2}Y_\sigma(u(v))
=\sigma\,Y_1(v)+O(\sigma^2),\qquad
Y_1(v):=\sum_{n\ge0}\left(\sum_i m_i c_i^n\right)C_nv^n. \tag{7.6}$$
Since $Y_1^{(n)}(0)/(2n-1)!!=\sum_i m_i c_i^n$ (using $C_nn!=(2n-1)!!$), the archived normalization gives
$$\widehat M_n^{\rm seed}(\sigma m,d)=\sigma\sum_{i=1}^2m_i c_i^n+O(\sigma^2). \tag{7.7}$$
Multiplying by $C=1/\sigma$ yields the first limit in (7.1); $Q_n=vP_n$ and $v\to1$ gives the second. The equal-mass specialization and (7.3) follow immediately from (5.6) and (7.1). $\square$

**Order-of-limits caveat.** Theorem 7.1 takes $\sigma\to0^+$ at fixed $d>0$; the near-merger law (5.10) takes $d\to0^+$ at fixed $\sigma>0$. They describe two different boundary regimes of the same parameter family. No uniformity of (7.1) as $d\to0^+$, and no joint $(d,\sigma)\to(0,0)$ limit of rescaled moments, is claimed here.

## 8. Scope, limitations and non-claims

* **Restricted charged family.** The result concerns the one-parameter Harrison deformation of the neutral two-rod seed with a common charge-to-mass ratio $q_i/m_i=v=\tanh\alpha$ (m7). It does not cover general charged two-black-hole Weyl solutions with independent charges, nor rotating/magnetized configurations. No uniqueness or equilibrium claim is made.
* **Static strut geometry.** All spacetimes here are static, axisymmetric and carry a conical strut; the work is exact exterior/initial-slice geometry and does not describe a radiative merger, inspiral, numerical relativity, or any dynamical process.
* **Moments and origin.** Geroch–Hansen moments depend on the conformal origin/translation frame. We give explicit gap-midpoint coordinate moments and centre-of-mass moments defined by the standard translation law; the translation law is classical (Beig 1981, as used in m3). Electric moments are the electric Geroch–Hansen moments of $q$; all magnetic and current moments vanish.
* **Finite explicit order.** Closed formulas are displayed through order five (coordinate) and order three (centre of mass), and the general $n$ formulas are given by the exact substitution (3.8)/(5.4) together with the archived all-order recursion/generating function of m3. The correctness of the displayed and structurally used formulas is verified through $n=8$; no elementary closed form for every monomial of $P_n$ at arbitrary $n$ is asserted beyond that generating description.
* **Analytic continuations and limits.** The point $d=-2\sigma M$ is an unphysical analytic continuation used as a polynomial identity, not a second physical two-black-hole regime. The extremal Majumdar–Papapetrou limit is a singular shrinking-rod limit at fixed $d$; convergence of moments is proved order-by-order and no uniform horizon-neighborhood geometry is claimed. The near-merger and extremal limits are different iterated limits of the family (see §7).
* **Literature.** The Geroch–Hansen definition, the static electrovacuum axis algorithm and the translation law are classical (see `sources.md`). The scaling theorem (Theorem 3.2), its application to the Harrison family, the explicit charged moment formulas, the structural and asymptotic results above are derived in this directory. No literature-priority claim is made.

## 9. Verification

`verify.py` is deterministic (SymPy exact algebra, exact rational arithmetic, mpmath at 80 decimal digits; no network, randomness or timestamps) and checks:
1. the exact Ernst identities of Proposition 2.1;
2. the rational seed axis potential (2.3), its recurrence (2.4), and $m_n=\mathsf C\alpha_n$, $q_n=\mathsf S\alpha_n$ through $n=10$;
3. the published corrected FHP/Hoenselaers–Perjés formulas through $n=4$, the generic proportional-potential scaling through $n=5$, and exact rational FHP/Hoenselaers–Perjés recomputation of $P_n,Q_n$ at two charged samples through $n=8$;
4. all structural identities of Theorem 4.1 (polynomiality, $s_0$-divisibility, parity, equal-mass odd vanishing, $d=0$ and $d=-2\sigma M$ limits);
5. exact centre-of-mass formulas (5.6)–(5.7), numerator divisibility (5.5), near-merger coefficients (5.10)–(5.11) through $n=8$, quadrupole bounds, large-$d$ leading laws (6.1)–(6.2), and the extremal limits (7.1);
6. 80-digit mpmath evaluation of the full moment recursion against the symbolic formulas, with printed residuals.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.
