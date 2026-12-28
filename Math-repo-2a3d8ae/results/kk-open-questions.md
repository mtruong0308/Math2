---
title: "Open questions of Kaluza–Klein theory: a digest of the status report and the dossier"
date: "20 December 2026"
---

**Source and provenance.**  This is a digest of two documents from another team project
(`p-46c6b8f0e0c343cdae67c8c4dd7fd61a`, `repo/results/`, M. Truong, 18 December 2026):
the status report `kk_paper.pdf` (*Open Questions of Kaluza–Klein Theory: A Status Report
with Exact Checks*, 33 pp, draft; source `kk_paper.tex`) and the dossier `kk.pdf`
(*Open questions of Kaluza–Klein theory: exact checks and status*, 121 pp; source
`kk_note.md`), the report of an eight-member ultramath run `smxtep5te` whose eight
chapters were all accepted, followed by three further chapters (9–11) added on
19 December 2026 from the follow-up swarm `smxu3o3av`.  The labels of the source are kept: **[D]** = derived or
checked by a script (archived under `results/kk_findings/`, rerun by the referee),
**[L]** = verified against a primary source, **[O]** = open.  The companion roadmap is
`kk_roadmap.md` (64 items in 8 clusters, T1/T2/T3 flags).

## 0. Setting and conventions

The five-dimensional metric is taken in the warped form
$$g_{AB}=\begin{pmatrix}e^{2a\phi}g_{\mu\nu}+4e^{2b\phi}A_\mu A_\nu & 2e^{2b\phi}A_\mu\\ 2e^{2b\phi}A_\nu & e^{2b\phi}\end{pmatrix},\qquad b=-2a,$$
which for $a=1/(2\sqrt3)$ is the standard KK ansatz
$\dd s_5^2=e^{-\phi/\sqrt3}g_{\mu\nu}\dd x^\mu\dd x^\nu+e^{2\phi/\sqrt3}(\dd z+A_\mu\dd x^\mu)^2$
with $L_z=2\pi R$.  Then $\sqrt{-g_5}=E_a\sqrt{-g_4}$, $E_a:=e^{2a\phi}$, and the
two-derivative reduction identity is [D]
$$e^{(4a+b)\phi}R_5=R_4-6a^2(\partial\phi)^2-2a\,\Box\phi-e^{-6a\phi}F_{\mu\nu}F^{\mu\nu},$$
verified symbolically for $a\in\{\tfrac12,1,\tfrac32,2,\tfrac52\}$ at three seeds each
(15/15).  For $a=1/(2\sqrt3)$ this is the four-dimensional Einstein–Maxwell–dilaton
theory $S_4\propto\int\sqrt{-g_4}[R_4-\tfrac12(\partial\phi)^2-\tfrac14e^{\sqrt3\phi}F^2]$
with fixed coupling $\gamma=\sqrt3$.  The KK spectrum on a circle is $m_n=|n|/R$; on
$T^n$ with circumferences $2\pi R$, $m_{\mathbf k}=|\mathbf k|/R$ and
$M_4^2=M_D^{n+2}(2\pi R)^n$, $D=4+n$.

## 1. The classical 5D KK solution space (ch. 1–2 of the dossier)

**Open question Q1.** Classify all stationary/static five-dimensional KK vacuum black
holes as a function of ADM mass $M_5$, KK momentum $P_z$, angular momenta, circle length
$L_z$ and NUT charge; is the homogeneous black string unique at fixed mass and circle
size?  [O]

**KK monopole, Taub–NUT, D6.**  The Euclidean Taub–NUT metric
$\dd s^2=H(\dd r^2+r^2\dd\Omega_2^2)+H^{-1}N^2(\dd\psi+\cos\theta\,\dd\phi)^2$,
$H=1+N/r$, is Ricci-flat and is the KK monopole; its 11D uplift is $\R^{1,6}\times\rm TN_4$
and reduction along $\psi$ gives the D6-brane, with the dictionary
$e^{2\Phi}=H^{-3/2}$, $g^s=H^{-1/2}\eta_{1,6}+H^{1/2}\dd x_3^2$,
$g^E=e^{-\Phi/2}g^s=H^{-1/8}\eta_{1,6}+H^{7/8}\dd x_3^2$ (the standard D6 solution at
$p=6$) [D].  The four-dimensional Einstein-frame ADM mass is $M=N/(4G_4)=R_{\rm KK}/(8G_4)$
and the KK vector has magnetic charge $-1$.

**Null KK reduction (Bargmann / Newton–Cartan).**  For a null compact Killing vector
$\partial_v$ the metric is
$\dd s^2=g_{ij}(u,x)\dd x^i\dd x^j+2\dd u\,\dd v+2A_i\dd x^i\dd u+H\dd u^2$.
Exact symbolic audits [D]: $R^{(5)}_{ij}=R^{(3)}_{ij}(g(u,\cdot))$,
$\det g_5=-\det g_3$, $\Gamma^u_{AB}=0$, $R^{(5)}_{vv}=R^{(5)}_{vi}=R^{(5)}_{uv}=0$,
$R^{(5)}=g^{ij}R^{(5)}_{ij}=R^{(3)}(g)$.  Consequences:

* *Action obstruction:* $\sqrt{-g_5}\,R^{(5)}=\sqrt{g_3}\,R^{(3)}(g_{ij}(u,\cdot))$ —
  varying with respect to $A_i$ or $H$ gives $0=0$; varying with respect to $g_{ij}$
  gives only the six constraints $G^{(3)}_{ij}=0$, never the evolution equations
  $R^{(5)}_{ui}=R^{(5)}_{uu}=0$.
* *Homogeneous rigidity:* for $g_{ij}(u)$ and $A=H=0$ one has
  $(\mathrm{Tr}\,K)'=-\tfrac12\mathrm{Tr}(K^2)\le0$ with $K=g^{-1}g'$; if $g$ tends to a
  constant matrix at $u\to\pm\infty$ then $K=0$, so there is no non-trivial smooth
  homogeneous solution asymptotic to a constant metric.
* *No smooth localised vacuum solution:* in the flat gauge $B$ is harmonic and decaying,
  hence $B=0$, $A$ pure gauge, $H=0$.
* Explicit audited solutions: Minkowski; the plane wave $H=f(u)(x^2-y^2)$; the constant-$B$
  solution $A=(0,Bx,0)$, $H=B^2r^2/6$; the Rosen wave; the polynomial pp-wave
  $A=(0,0,2xy)$, $H=(x^4+y^4)/3$.

## 2. Charged dilaton black holes and their KK uplifts

The static GMGHS solution at $\gamma=\sqrt3$ lifts to the Ricci-flat five-dimensional
metric [D]
$$\dd s_5^2=-\Big(1-\frac p\rho\Big)\dd t^2+\frac{2\sqrt{pq}}{\rho}\dd t\,\dd z+\Big(1+\frac q\rho\Big)\dd z^2+\frac{\rho}{\rho-(p-q)}\dd\rho^2+\rho^2\dd\Omega_2^2,$$
with Kretschmann scalar $K=12(p-q)^2/\rho^6$.  It is exactly a boost of four-dimensional
Schwarzschild times $\R$: $p=2\mu\cosh^2\alpha$, $q=2\mu\sinh^2\alpha$, $\rho=R$,
equivalently $\mu=(p-q)/2$, $\tanh\alpha=\sqrt{q/p}$ [D].  For $\Delta=p-q>0$ the horizon
is at $\rho=\Delta$ with
$A_5=4\pi L_z\sqrt p\,\Delta^{3/2}$, $\Omega_z=-\sqrt{q/p}$,
$\kappa=1/(2\sqrt{p\Delta})$, $T=1/(4\pi\sqrt{p\Delta})$, $K_h=12/\Delta^4<\infty$.
In units $G_4=1$, $G_5=L_z$,
$$M_5=\frac{2p-q}{4},\qquad P_z=-\frac{\sqrt{pq}}{4},\qquad S=\pi\sqrt p\,(p-q)^{3/2},$$
satisfying $\dd M_5-T\dd S-\Omega_z\dd P_z=0$ and $M_5-2TS-\Omega_zP_z=0$, and matching
the $b=0$ limit of the rotating KK solution [D].  The extremal limit $p=q$ is a pp-wave:
$H(\rho)=p/\rho$, $K=0$ identically, but the tidal components are non-zero and
$R_{uu}=2\pi p\,\delta^{(3)}(x)$ — a distributional null source, not a regular black
hole.

## 3. Stability of $\mathrm{Minkowski}\times S^1$ and the Witten bubble

* The five-dimensional Euclidean Schwarzschild–Tangherlini metric has
  $K=72\,r_0^4/r^8$ and is regular at the bolt $r=r_0$ for $\Delta\tau=2\pi r_0$
  ($R=r_0$) [D].
* With the Gibbons–Hawking–York subtraction, the bounce action is
  $I(R;r_0)=\pi^2Rr_0^2/(4G_5)$ and
  $I_{\rm smooth}=\pi^2r_0^3/(4G_5)=A_{\rm bolt}/(8G_5)=\pi r_0^2/(8G_4)=(\pi m_Pr_0)^2$;
  in general $D$, $I=A_{\rm bolt}/[4G_D(D-3)]$ [D].
* The two instanton actions in the literature differ by a codimension-two defect term:
  $B_{\rm Ook}/B_{\rm smooth}=x^2(3-2x)$, $B_{\rm HHW}/B_{\rm smooth}=x^2$,
  $B_{\rm HHW}-B_{\rm Ook}=T_{\rm def}A_{\rm bolt}$ with $T_{\rm def}=\delta/(4G_5)$
  — the defect ambiguity is resolved [D].
* Radion effective theory: the exact reduction identity for
  $\dd s_5^2=e^{2A}g_4+e^{2B}\dd y^2$ is
  $e^{4A+B}R_5=e^{2A+B}[R_4+6(\partial A)^2+6\partial A\cdot\partial B]-\partial_x[e^{2A+B}(6A'+2B')]$;
  the tunnelling potential $V_t(\phi)=-\frac{6}{\kappa R^2}\sinh^3(\sqrt{2\kappa/3}\,\phi)$
  satisfies the $V=0$ equations identically and $S[V_t]=\pi^2R^2/\kappa=(\pi m_PR)^2$ [D].
* Horowitz–Lu negative-energy initial data: $E(1)=-0.3015729741\ldots$,
  $E(10)=-6.1214482500\ldots$, $E(60)=-536.267705289\ldots$, with leading term
  $-1/2^9=-0.001953125$ (Richardson fit $-0.001952194199$) [D].
* Casimir potentials: $V_{\rm per}(L)=-\frac{3\zeta(5)}{4\pi^2L^4}$,
  $V_{\rm anti}(L)=+\frac{45\zeta(5)}{64\pi^2L^4}$, ratio $15/16$, and
  $V_{\rm tot}=\frac{3\zeta(5)}{4\pi^2L^4}(-N_s+\frac{15}{4}N_f)$; a pure $c/R^4$
  potential has no finite-$R$ extremum, so a stabilisation mechanism is needed [D].

## 4. KK towers and quantum-gravity cutoffs

* Four definitions of the species scale circulate: sharp counting
  $\Lambda_{\rm sp}^{2-d}=N(\Lambda_{\rm sp})$, exponential/heat-kernel smoothing, EFT
  thresholds, and the minimal black hole.
* Exact lattice versus heat-kernel coefficients on $T^n$ [D]:
  $C_n^{\rm sharp}=(2\pi)^{n/(n+2)}(V_n^{\rm ball})^{-1/(n+2)}$,
  $C_n^{\rm exp}=(2\sqrt\pi)^{n/(n+2)}$, with $\Lambda/M_D\to C_n$.  They differ by
  $4.1\%$ at $n=1$ and $24\%$ at $n=7$:

  | $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
  |---|---|---|---|---|---|---|---|
  | $C_n^{\rm sharp}$ | 1.46459 | 1.88279 | 2.26199 | 2.60961 | 2.93147 | 3.23201 | 3.51460 |
  | $C_n^{\rm exp}$ | 1.52476 | 1.88279 | 2.13680 | 2.32489 | 2.46931 | 2.58347 | 2.67590 |

  A gap fraction $n/(n+2)$ appears at thresholds; for $S^n$ the heat-kernel correction
  is $\delta_{\rm pred}=-n(n-1)/(6(n+2)y_0^2)$.
* EFT thresholds: the leading $O(N)$ coefficient is non-universal (through
  $\tilde f_c(-\frac12)$), the $\log N$ term universal with coefficient $-1$ [D].
* Black-hole–tower ensembles: canonical $S=4N_T-\ln(2\pi N_T)-1+O(N_T^{-2})$,
  $E/T=2N_T-1+1/(6N_T)+\cdots$; microcanonical
  $\gamma_N\to p/(p+1)$; the wrapped black $p$-brane has
  $S_{\rm BB}=8\pi^2V_p=8\pi^2N_{\rm sp}=78.9568\,N_{\rm sp}$, while the localised
  Tangherlini black hole has $S_D/S_{\rm BB}>1$ growing as $\sqrt{V_p}$.
* Weak Gravity Conjecture for KK modes:
  $z_n=\sqrt2\,e_4M_4Rq_5/n=\sqrt2\,g_5(M_5R)q_5/n$ decreases as $1/n$; the tower
  satisfies the $U(1)_5$ WGC iff $z_1\ge1$.  Distance conjecture:
  $\gamma_{\rm decomp}=\sqrt{n/(2(n+2))}$, $\alpha_{\rm tower}=\sqrt{(n+2)/(2n)}$,
  with $\gamma/\alpha=n/(n+2)$, $\gamma\alpha=\frac12$,
  $\frac12-\gamma^2=1/(n+2)>0$ [D].

## 5. Higher-derivative KK reductions

* The KK dilaton cannot be frozen at two derivatives (the two-derivative identity above
  makes $\phi$ dynamical).
* Exact reduction of the 5D Gauss–Bonnet invariant [D]: with
  $\mathcal S_5=R_{ABCD}R^{ABCD}-4R_{AB}R^{AB}+R^2$ and
  $\mathcal G=E_a\mathcal S_5$: in the scalar-gradient sector
  $\mathcal G=6(\partial\phi)^4/E_a$ ($a=\frac12$) and $96(\partial\phi)^4/E_a$
  ($a=1$); in the Maxwell sector
  $\mathcal G=3(F_{\mu\nu}F^{\mu\nu})^2-6F^\mu{}_\nu F^\nu{}_\rho F^\rho{}_\sigma F^\sigma{}_\mu$
  (the source prints $-3$ for the $\mathrm{Tr}\,F^4$ coefficient).
* Audit of arXiv:2603.07125: two independent inconsistencies in the printed reduction;
  consistent truncations at four-derivative order are established only for tori and for
  the $S^3$ group manifold [L].

## 6. KK gravitons: emission, decays and bounds

* Supernova 1987A cooling: $m_{\rm KK}\gtrsim0.624\,$eV ($n=2$) and $517\,$eV ($n=3$)
  from the conservative bremsstrahlung + pion combination; $n=1$ lies far below the
  laboratory bound $R<38.6\,\mu$m.
* Emissivity identity $\frac{\kappa^2}{18}\pi^{(n-3)/2}=\frac{16G_N}{9}\pi^{(n-1)/2}$ [D];
  decay widths $\Gamma^{(2)}_{\rm SM}=283/960$ (and $292/960=73/240$ with three
  right-handed neutrinos); the spin-0 sum is $1/12$.
* Compactified-KK gravitational waves [D]: the TT flux is
  $\frac1{4\pi}\int_{S^2}|\Lambda S|^2\dd\Omega=\frac25(1+\kappa/6)S_{ij}S_{ij}$,
  $\kappa=n/(n+2)$; ppE parameters
  $\beta_0=\frac{15\kappa}{128(6+\kappa)}$,
  $C_\kappa=1/\sqrt{(1+\kappa)(1+\kappa/6)}$,
  $\delta\hat\phi=\frac{5n}{7n+12}$; for $n=1$: $\mathcal K=19/24=0.791667$,
  $\delta\hat\phi=5/19=0.263158$.
* Kinematic obstruction to massive KK-tower emission: $R\ge1/\omega=c/(2\pi f)$, i.e.
  $R_{\min}=477$ km at $100$ Hz, $47.7$ km at $1$ kHz, $4.77$ km at $10$ kHz — even
  the last is $1.24\times10^8$ times the laboratory bound.

## 7. The KK circle between M-theory and type IIA

* The 11D→IIA dictionary: $R_{11}=g_sl_s$, $l_P^3=R_{11}\alpha'$, $T_{\rm D0}=1/(g_sl_s)=1/R_{11}$ [D];
  the tension identities
  $T_{\rm KK}=\frac{2\pi R_{11}}{2\kappa_{11}^2}=\frac{1}{128\pi^7g_s^2l_s^8}$,
  $T_{\rm D6}=(2\pi)^{-6}g_s^{-1}l_s^{-7}$, $T_{\rm D6}=2\pi R_{11}T_{\rm KK}$,
  and the weight-one $\zeta(3)$ identity $l_P^9\sum_{w\ne0}(R_{11}|w|)^{-3}=2\zeta(3)\alpha'^3$ [D].
* NS5/KK5 and little strings: the NS5 solves the 10D equations iff $h=2Q$; the KK5 dual
  metric is Ricci-flat iff $h=\pm Q$ (Taub–NUT relation, $\psi$ period $4\pi h$); the
  near-horizon geometry is the CHS linear dilaton with curvature radius $\sqrt Q$ and
  Hagedorn temperature $T_H=1/(2\pi\sqrt Q)=1/(2\pi\sqrt{n_5\alpha'})$ [D].
* Open questions Q1–Q3 (matrix theory definition of M-theory on $S^1$; the KK-monopole
  worldvolume; little string theory) [O].

## 8. Gregory–Laflamme instability and black strings

* The uniform black string in $D$ dimensions: $\dd s^2=-f\dd t^2+f^{-1}\dd r^2+\dd z^2+r^2\dd\Omega_{D-3}^2$,
  $f=1-(r_h/r)^{D-4}$, $z\sim z+L$; the threshold is $L_{\rm GL}/r_h=2\pi/k_c(D)$.
* Exact linearised equations in Gubser gauge (five ODEs) and the diagonal obstruction
  $\delta R_{tr}=\frac{k^2}{2}h_{tr}\Rightarrow h_{tr}=0$ ($k\ne0$); horizon conditions
  at $y=1$ [D].
* $k_c(D)$ [D]: $0.8761604$ ($D=5$), $1.2689163$ ($6$), $1.5807563$ ($7$),
  $1.8486172$ ($8$), $2.0871454$ ($9$), $2.3041295$ ($10$), $2.5043730$ ($11$),
  $2.6911138$ ($12$), $2.8666679$ ($13$), $3.0327628$ ($14$); the large-$D$ expansion
  $k_c/\sqrt p=1-\frac1{2p}+\frac7{8p^2}+\frac{-\frac{25}{16}+2\zeta(3)}{p^3}+\cdots$
  has residual $-1.26\times10^{-6}$ at $p=30$.
* Thermodynamics: $T=(D-4)/(4\pi r_h)$, Smarr $(D-4)M=(D-3)TS$; Sorkin's equal-entropy
  estimator $\mu^{(0)}(D)$; critical mass $\mu_c(D)\approx0.4555\,(0.68836)^D$, to be
  compared with Sorkin's $0.47\,\gamma^D$, $\gamma\simeq0.686$.
* Endpoint and critical dimension: perturbative nonuniform strings change the order of
  the transition at $d_*=13$, the large-$D$ expansion gives $D_*\simeq13.5$ [L]; the
  $D=5$ endpoint is open [O].

## 9. Follow-up chapters 9–11 (added 19 December 2026)

Three further chapters were added to the dossier from the follow-up swarm `smxu3o3av`
(archived as referee-checked drafts; all three members ended without a formal submission).
They re-audit three of the open questions above.

**Chapter 9 — KK-tower phenomenology and gravitational waves (m2, archived draft).**
The exact KK Green's function on $\R^3\times S^n$ and $\R^3\times T^n$ shows that every
nonzero KK mode is Yukawa-suppressed ($e^{-r/R}$): no power-law $-1$PN term arises at
$r\gg R$, and the $-1$PN term claimed in arXiv:2608.06487 is an artefact of expanding in
$ze^z$ (convergent only for $z<1/e$).  A stabilised volume modulus maps to massive
Brans–Dicke theory with $\kappa=n/(n+2)$, $\omega_{\rm BD}=(1-n)/n$, $\gamma_{\rm KK}=1/(1+n)$;
Cassini requires $m_s\gtrsim1.3$–$1.5\times10^{-17}\,$eV and short-range gravity
$m_s\gtrsim5.1\,$meV.  The 1PN volume-source correction is
$\delta h/h=-2\kappa x_{\rm std}(1-2\eta)/(1+\kappa)$ (opposite sign/coefficient to the
template of arXiv:2611.00980), and the SN 1987A table audit reproduces the conservative
limits $m_{\rm KK}\gtrsim0.624\,$eV ($n=2$), $517\,$eV ($n=3$), the strongest table entry
being $2.29\,$eV and $1.34\,$keV.

**Chapter 10 — Null KK reduction in $D\ge5$ (m3, archived draft).**  For a null Killing
vector the twist identity $R_{\mu\nu}k^\mu k^\nu=\tfrac14(d\xi_\flat)^2\ge0$ forces the
spatial twist to vanish in vacuum (Branch I); a twisted branch ($\partial_i\Omega\neq0$)
also exists.  The general extended Bargmann form, the general-$D$ transverse identity
$R^{(D)}_{ij}=R^{(n)}_{ij}(g(u,\cdot))$, the action obstruction
$\sqrt{-g_D}R^{(D)}=\sqrt{g_n}R^{(n)}$ in every $D$, and the explicit smooth vacua
$M^2\times$TN$_4$, $M^2\times$EH$_4$, $M^2\times K3$ (and compact null orbits
$M^2/L\times K3$) are proved; $D=5$ transverse slices are flat (pp-wave rigidity), $D\ge6$
ones only Ricci-flat.  The Gauss–Bonnet tensor vanishes on pp-waves, and a 6D product
$M^2\times M_4$ solves EGB only if $\chi_{\rm GB}(M_4)=0$ pointwise.  In the twisted branch
the $u$-independent reduction gives $\Delta_h m=0$, $R^h_{ij}=\tfrac32\partial_im\partial_jm$.

**Chapter 11 — 5D KK black strings with momentum (m6, archived draft).**  The boosted
uniform string has $T=(D-4)/(4\pi r_h\cosh\alpha)$,
$S=\Omega r_h^{D-3}L_z\cosh\alpha/(4G)$, $v=\tanh\alpha$, first law and Smarr relation
(zero residual, $D=5$–9); its 4D Einstein-frame dictionary gives $M_4=M_5^{\rm tot}$,
$dM_4=T\,dS+\Phi_HdQ_e$, $\Phi_H=\tanh\alpha$.  The boosted Gregory–Laflamme threshold is
kinematical, $k_c^{\rm boosted}=\cosh\alpha\,k_c(D)$; the equal-entropy crossing gives a
critical boost $v_{\rm crit}(D)$ for $D=5$–12 (none for $D\ge13$) and a proxy critical
dimension $D_*(v)$ falling from $12.195$ at $v=0$ to $5.52$ at $v=0.85$.  The extremal
limit is a singular Brinkmann pp-wave; the local stability Hessian obeys $\det H<0$
everywhere, with $C_P$ changing sign at $v^2=1/(D-5)$ for $D\ge7$.

## 10. Ledger and roadmap

The status report closes with a per-cluster ledger (what is established here, what is
literature-verified [L], what is open [O]).  The companion roadmap (`kk_roadmap.md`)
expands the open items into 64 concrete projects in eight clusters — A: classical 5D
solution space and null KK; B: charged-dilaton KK uplifts; C: Minkowski × S¹ and the
Witten bubble; D: KK towers, species scale, WGC, distance conjecture; E: higher-derivative
reductions; F: KK gravitons and bounds; G: M-theory/IIA circle; H: Gregory–Laflamme —
with tractability flags T1 (2–8 weeks), T2 (3–12 months), T3 (long-term), a list of the
top T1 projects, cross-cutting themes and a 90-day plan.

## 11. The open questions in brief

**Ch. 1 — 5D KK solution space.**  Classify all stationary/static 5D KK vacuum black
holes in terms of $M_5$, $P_z$, angular momenta, $L_z$ and NUT charge; is the homogeneous
black string unique at small $L_z$ for fixed mass (arXiv:2410.20967), and what is the
complete horizon topology ($S^2\times S^1$, $S^3$, lens spaces for quotients)?  Does a
smooth extremal (zero-temperature) 5D KK vacuum black hole exist, and if not, which
curvature or tidal obstruction replaces it?  Rotating, squashed and multi-black-hole
families, mass definitions in compactified settings and $\alpha'$ de-singularisation are
open [O].

**Ch. 2, 10 — Null KK.**  Is every smooth 5D Ricci-flat metric with a nowhere-vanishing
null Killing vector locally a pp-wave/Brinkmann metric with flat transverse slices, and
what is the complete global classification (torsionful branches, compact null orbits,
topology of the transverse slices, regularity of the harmonic data, horizons)?  Does a
covariant 4D action exist whose Euler–Lagrange equations are the full 5D vacuum system
(including $R^{(5)}_{uu}=0$, $R^{(5)}_{ui}=0$)?  Which matter, gauge and higher-derivative
couplings admit a consistent null reduction?  In $D\ge6$: global classification, non-exact
absolute time, horizons, general $u$-dependent twisted solutions, EGB/$\alpha'$ in the
twisted branch and the Newton–Cartan torsion dictionary [O].

**Ch. 3 — Witten bubble.**  The complete semiclassical rate $\Gamma/V_4\sim Ae^{-B}$
including the one-loop prefactor and saddle structure (do singular/conical instantons
contribute, with which regularisation?); a lower bound on the 4D ADM energy at fixed
bubble radius and circle radius in the quantum theory or under a curvature bound (does
every negative-energy time-symmetric KK bubble start out expanding?); zero-energy
small-bubble initial data; which compactifications are absolutely stable against
bubble-of-nothing/end-of-the-world decay; the nonlinear endpoint and black-object
formation; observational imprints [O].

**Ch. 4 — KK towers.**  Do the four species-scale definitions agree beyond
$\Lambda_{\rm sp}\sim M_D$; is there a universal $O(1)$ coefficient $C_n$; what is the
domain of validity of sharp counting?  Is the black-hole–tower matching
$S_{\rm BH}\sim N_{\rm sp}$ exact, which saddle realises the minimal black hole, and does
it survive backreaction?  Is $\gamma_{\rm decomp}$ reproduced by all definitions and is
$|\nabla\Lambda_s|^2/\Lambda_s^2\le1/(d-2)$ saturated?  Which compactifications give a
superextremal sublattice (sLWGC, for general Ricci-flat manifolds), and how does the WGC
behave with Wilson lines?  The string-oscillator/KK competition and worldsheet or bordism
obstructions, and the interior-moduli/holographic claims, are open as well [O].

**Ch. 5, 9 — KK gravitons.**  A robust 95% CL bound on $m_{\rm KK}$ for $n=2,3$
(beyond the soft approximation: full 3D core-collapse simulation with KK emission);
freeze-in plus BBN exclusions; compactified-KK corrections to binary inspiral in a
*viable* (stabilised) compactification; whether massive KK-tower emission from
stellar-mass binaries can compete with laboratory and supernova bounds (the threshold
$R\ge c/(2\pi f)$ already exceeds them by $10^8$–$10^{10}$); the dark-matter/portal
parameter space; and Bayesian inference on extra-dimensional polarizations with current
events [O].

**Ch. 6 — Higher-derivative reductions.**  Does a finite-dimensional subspace of the KK
tower on a compact $K$ exist such that every solution of the reduced 4D equations lifts
to a solution of the $D$-dimensional equations at a given order in the coupling (and is
not an artefact of field redefinitions)?  The $S^1$ reduction of 5D EGB is the test case;
for $S^n$ the sharp question is the $\alpha'$-corrected (and $\alpha'^3$ and beyond)
consistent truncation and its ansatz (only tori and $S^3$ are known); the role of the KK
dilaton/squashing modulus as an obstruction, and whether a modified truncation or a
Lagrange-multiplier prescription can freeze it, are open too [O].

**Ch. 7 — M-theory/IIA circle.**  A non-perturbative definition of M-theory on $S^1$
(BFSS); the all-order/global 11D→IIA dictionary (flux quantisation, massive IIA
Borcherds hierarchy, half-integral $G_4$ shift); the KK-monopole worldvolume theory and a
classification of regular
asymptotically KK black holes with monopole charge beyond Gross–Perry–Sorkin; whether the
KK monopole is the magnetic-WGC saturator; a non-perturbative definition of 6D little
string theory, its classification and T-dualities, and CHS/LST holography with Hagedorn
thermodynamics; the sharpened distance conjecture in warped backgrounds [O].

**Ch. 8, 11 — Gregory–Laflamme and KK black strings.**  The endpoint of the instability
in $D=5$ vacuum GR (localised black hole, stable nonuniform string, or finite-time
pinch-off) and its rigorous weak-limit description; the exact finite-$D$ phase diagram,
merger and stability domains, and whether $D_*=13$ or $D_*\simeq13.5$ governs; global
uniqueness and the small-circle conjecture; rotating, charged, higher-curvature and
holographic generalisations.  At finite $P_z$: the small-circle conjecture, the dynamical
critical dimension at finite boost ($\eta_1(D,\alpha)$ is known only at $P_z=0$; the
equal-entropy proxies $v_{\rm crit}(D)$, $D_*(v)$ are not the dynamical threshold), the
merger with the localised branch and rotating KK branches [O].

## 12. Where the material is

All in the other project, `p-46c6b8f0e0c343cdae67c8c4dd7fd61a/repo/results/`:
`kk_paper.tex` / `kk_paper.pdf` (status report, 33 pp), `kk_note.md` / `kk.pdf`
(dossier, 121 pp, chapters 9–11 added 19 December 2026), `kk_roadmap.md` / `kk_roadmap.pdf`,
`kk_paper_classical.pdf`, `kk_paper_quantum.pdf`, `kk_roadmap_paper.pdf`, and
`kk_findings/` (the eight chapter directories `d1_emd_kk_uplift`, `d2_gl_black_strings`,
`d3_egb_reduction`, `d4_witten_bubble`, `d5_kk_species_scale`, `d6_kk_graviton_bounds`,
`d7_mtheory_iia_circle`, `d8_null_kk`; the follow-up archives `kkhd6_kk_graviton_pheno`,
`kkhd7_null_kk`, `kkhd4_kk_black_strings_momentum`; plus auxiliary audits).
