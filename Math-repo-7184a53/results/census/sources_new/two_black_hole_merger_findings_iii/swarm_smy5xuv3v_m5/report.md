# m5 / d6 — First-order off-axis boundary-layer correction to the Kretschmann scalar of the Israel–Khan two-rod family

**Status key:** (A) archived input; (C) classical/literature tool; (N) new derivation/proposition in this directory; (V) checked by `verify.py` → `verify_output.txt`.

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],
\qquad \rho>0 . \tag{1.1}$$
The two finite rods are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2>0,\quad d>0, \tag{1.2}$$
with $M:=m_1+m_2$ the ADM mass. Put $a_1=-d/2-2m_1$, $b_1=-d/2$, $a_2=d/2$, $b_2=d/2+2m_2$, and
$$r_{1a}=\sqrt{\rho^2+(z-a_1)^2},\quad r_{1b}=\sqrt{\rho^2+(z-b_1)^2},\quad
r_{2a}=\sqrt{\rho^2+(z-a_2)^2},\quad r_{2b}=\sqrt{\rho^2+(z-b_2)^2}. \tag{1.3}$$
The vacuum Weyl potential and field equations are
$$U=U_1+U_2,\qquad
U_i=\frac12\ln\frac{r_{ia}+r_{ib}-2m_i}{r_{ia}+r_{ib}+2m_i}, \tag{1.4}$$
$$U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0,\qquad
\gamma_\rho=\rho(U_\rho^2-U_z^2),\qquad
\gamma_z=2\rho U_\rho U_z. \tag{1.5}$$

Archived inputs used below:

- **(A1)** the two-rod family (1.1)–(1.4), the ADM mass $M=m_1+m_2$, and the exact gap-axis factor
  $$e^{\gamma_{\rm gap}}=\frac{d(d+2M)}{(d+2m_1)(d+2m_2)} \tag{1.6}$$
  (`results/gr_findings/d1_two_rod/report.md`; also Lemma 1 of Volume II m5);
- **(A2)** the exact off-axis Kretschmann reduction
  $$K=8\,e^{4(U-\gamma)}\widehat Q,\qquad
  \widehat Q:=\widehat E_{11}^2+\widehat E_{22}^2+\widehat E_{33}^2+2\widehat E_{12}^2, \tag{1.7}$$
  with $p:=U_\rho$, $q:=U_z$, $a:=U_{\rho\rho}$, $b:=U_{\rho z}$ and
  $$\begin{aligned}
  \widehat E_{11}&=2p^2-\rho p^3+3\rho p q^2+a-q^2,&
  \widehat E_{12}&=3pq-3\rho p^2q+\rho q^3+b,\\
  \widehat E_{22}&=-p^2+\rho p^3-3\rho p q^2+2q^2-a-\frac p\rho,&
  \widehat E_{33}&=\frac p\rho-p^2-q^2,
  \end{aligned}\tag{1.8}$$
  with $\widehat E_{11}+\widehat E_{22}+\widehat E_{33}=0$ (Lemma 2 of `results/two_black_hole_merger_findings_ii/swarm_smy5vhd3f_m5/report.md`);
- **(A3)** the boundary-layer scaling $\rho=dR$, $z=dZ$ and the leading profile
  $$d^4K(dR,dZ;d)=\frac{m_1^2m_2^2}{M^4}\left[\frac{768}{(\xi+1)^6}+O(d)\right],\qquad
  \mathscr Q_0=\frac{96}{(\xi^2-\eta^2)^2(\xi+1)^2}, \tag{1.9}$$
  uniformly on compact subsets of $\{R>0,\ Z\in\mathbb R\}$ (Lemmas 3–4 and Theorem 5 of Volume II m5);
- **(A4)** the archived first correction on the gap axis,
  $$K_0\big(dx,d(1-x)\big)=\frac{12m_1^2m_2^2}{M^4d^4}\big[1+d\,c_1(x)+O(d^2)\big],\qquad
  c_1(x)=\frac{3m_1^2x+m_1m_2-3m_2^2x+3m_2^2}{m_1m_2M}, \tag{1.10}$$
  uniformly for $x\in[0,1]$ (Theorem 4 of `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m5/report.md`);
- **(A5)** the exact closed form of the two-rod $\gamma$ field (Lemma 1 of Volume II m5), which in particular makes $U-\ln d$ and $\gamma-\ln d$ real-analytic in $d$ uniformly on compact subsets with $R>0$. It is used only to justify the uniform Taylor remainders.

Throughout the boundary-layer analysis put
$$X_1:=Z+\frac12,\qquad X_2:=Z-\frac12,\qquad
r_1:=\sqrt{R^2+X_1^2},\qquad r_2:=\sqrt{R^2+X_2^2}, \tag{1.11}$$
$$\xi:=r_1+r_2\ge1,\qquad \eta:=r_1-r_2\in[-1,1],\qquad
Z=\frac{\xi\eta}{2},\qquad R^2=\frac{(\xi^2-1)(1-\eta^2)}4. \tag{1.12}$$
The gap axis is $\xi=1$, $|\eta|<1$ (i.e. $R=0$, $|Z|<1/2$); the two inner tips are $(\xi,\eta)=(1,\pm1)$.

## 2. Uniform first-order boundary-layer expansions of $U$ and $\gamma$

### 2.1 The potential $U$

**Lemma 1 (first-order $U$; N,V).** *Uniformly with all $R,Z$-derivatives on compact subsets $C\subset\{R>0,\ Z\in\mathbb R\}$, as $d\to0^+$,*
$$\boxed{\;
U(dR,dZ;d)=\ln d-\ln4-\frac12\ln(m_1m_2)+U_\infty(R,Z)+d\,U_1(R,Z)+O(d^2),
\;}\tag{2.1}$$
*where*
$$\boxed{\;
U_\infty(R,Z)=\ln\frac{(\xi+1)\sqrt{1-\eta^2}}2,\qquad
U_1(R,Z)=\frac{2Z(m_1-m_2)-M}{8m_1m_2}.
\;}\tag{2.2}$$
*Equivalently $U_\infty=\tfrac12\ln[(r_1+X_1)(r_2-X_2)]$.*

*Proof.* On a compact set with $R>0$, the elementary square-root expansions
$$\begin{aligned}
r_{1a}&=2m_1+dX_1+\frac{d^2R^2}{4m_1}+O(d^3),&
r_{1b}&=d\,r_1,\\
r_{2a}&=d\,r_2,&
r_{2b}&=2m_2-dX_2+\frac{d^2R^2}{4m_2}+O(d^3)
\end{aligned}\tag{2.3}$$
are uniform. Set $S_i:=r_{ia}+r_{ib}$. Then
$$S_1-2m_1=d\left(X_1+r_1+\frac{dR^2}{4m_1}+O(d^2)\right),\qquad
S_1+2m_1=4m_1\left(1+\frac{d(X_1+r_1)}{4m_1}+O(d^2)\right),$$
and the analogous formulae for $S_2$, with $X_1+r_1$ replaced by $r_2-X_2$ and $m_1$ by $m_2$. Temporarily writing $\mathcal U_1,\mathcal U_2$ for the two rod potentials in (1.4), we obtain
$$e^{2\mathcal U_1}=\frac{S_1-2m_1}{S_1+2m_1}
=d\,\frac{X_1+r_1}{4m_1}\left[1+d\left(\frac{R^2}{4m_1(X_1+r_1)}-\frac{X_1+r_1}{4m_1}\right)+O(d^2)\right].$$
Using $R^2=(r_1-X_1)(r_1+X_1)$ and similarly $R^2=(r_2-X_2)(r_2+X_2)$ gives
$$\begin{aligned}
U=\mathcal U_1+\mathcal U_2
&=\ln d+\frac12\ln\frac{(r_1+X_1)(r_2-X_2)}{16m_1m_2}\\
&\quad-\frac{dX_1}{4m_1}+\frac{dX_2}{4m_2}+O(d^2).
\end{aligned}$$
Since $(r_1+X_1)(r_2-X_2)=(\xi+1)^2(1-\eta^2)/4$ and
$-X_1/(4m_1)+X_2/(4m_2)=-(Z+\tfrac12)/(4m_1)+(Z-\tfrac12)/(4m_2)=(2Z(m_1-m_2)-M)/(8m_1m_2)$,
the displayed identities follow. Analyticity on $C$ gives the uniform $O(d^2)$ and derivative remainders. $\square$

### 2.2 The metric function $\gamma$

**Lemma 2 (first-order $\gamma$; N,V).** *Uniformly with all $R,Z$-derivatives on compact subsets $C\subset\{R>0,\ Z\in\mathbb R\}$,*
$$\boxed{\;
\gamma(dR,dZ;d)=\ln d+\ln\frac{M}{2m_1m_2}+\Gamma(R,Z)+d\,\gamma_1(R,Z)+O(d^2),
\;}\tag{2.4}$$
*where*
$$\boxed{\;
e^{2\Gamma(R,Z)}=\frac{(\xi+1)^4(1-\eta^2)}{16(\xi^2-\eta^2)},\qquad
\gamma_1(R,Z)=\frac{m_1-m_2}{4m_1m_2}\,\eta\,(\xi-1)-\frac{\Sigma}{2m_1m_2M},
\;}\tag{2.5}$$
*with $\Sigma:=m_1^2+m_1m_2+m_2^2$.*

*Proof.* The Weyl equations (1.5) are invariant under $(\rho,z)=d(R,Z)$ in the form
$$\gamma_R=R(U_R^2-U_Z^2),\qquad \gamma_Z=2R\,U_RU_Z. \tag{2.6}$$
Insert (2.1) and (2.4). The leading $d^0$ terms give the archived leading $\Gamma$, and using $U_{1,R}=0$, $U_{1,Z}=c:=(m_1-m_2)/(4m_1m_2)$, the terms of order $d$ give
$$\gamma_{1,R}=-2R\,c\,U_{\infty,Z},\qquad
\gamma_{1,Z}=2R\,c\,U_{\infty,R}. \tag{2.7}$$
With
$$U_{\infty,R}=\frac{(\xi-1)(\xi+\eta^2)}{(\xi^2-\eta^2)R},\qquad
U_{\infty,Z}=-\frac{2\eta}{\xi^2-\eta^2}, \tag{2.8}$$
and the map (1.12), differentiating the function
$$\gamma_1=c\,\eta(\xi-1)+\kappa_0 \tag{2.9}$$
(with $\kappa_0$ a constant) gives
$$\begin{aligned}
\gamma_{1,R}&=c\left(\eta_R(\xi-1)+\eta\,\xi_R\right)
=\frac{4cR\,\eta}{\xi^2-\eta^2}=-2Rc\,U_{\infty,Z},\\
\gamma_{1,Z}&=c\left(\eta_Z(\xi-1)+\eta\,\xi_Z\right)
=\frac{2c(\xi-1)(\xi+\eta^2)}{\xi^2-\eta^2}=2Rc\,U_{\infty,R},
\end{aligned}$$
so (2.7) holds. Its additive constant is fixed on the gap axis $\xi=1$, where (1.6) gives
$$e^{\gamma_{\rm gap}}=d\,\frac{M}{2m_1m_2}\left[1-d\,\frac{\Sigma}{2m_1m_2M}+O(d^2)\right]. \tag{2.10}$$
Comparing with (2.4) at $\xi=1$ yields $\kappa_0=-\Sigma/(2m_1m_2M)$, proving (2.5). Uniqueness of the first-order correction follows because the difference of two solutions of (2.7) is constant on the connected domain $\{R>0\}$. $\square$

## 3. Expansion of the electric tensor and of $\widehat Q$

Set
$$p_*:=\frac{(\xi-1)(\xi+\eta^2)}{(\xi^2-\eta^2)R},\qquad
q_*:=-\frac{2\eta}{\xi^2-\eta^2},\qquad c:=\frac{m_1-m_2}{4m_1m_2}. \tag{3.1}$$
From (2.1) and (1.11)–(1.12), with $U=U_\infty+dU_1+O(d^2)$ (the $\ln d$ part independent of $R,Z$),
$$p=U_\rho=\frac1d U_R=\frac1d p_*+O(d),\qquad
q=U_z=\frac1d U_Z=\frac1d q_*+c+O(d),$$
$$a=U_{\rho\rho}=\frac1{d^2}U_{\infty,RR}+O(1),\qquad
b=U_{\rho z}=\frac1{d^2}U_{\infty,RZ}+O(1), \tag{3.2}$$
because $U_{1,R}=U_{1,RR}=U_{1,RZ}=0$ and $U_{1,Z}=c$. Therefore
$$\widehat E_{ij}=\frac1{d^2}\Big[\mathscr E_{ij}+d\,\mathscr E^{(1)}_{ij}+O(d^2)\Big], \tag{3.3}$$
where $\mathscr E_{ij}$ are the archived leading components
$$\begin{aligned}
\mathscr E_{11}&=\frac{4(\xi^2+2\eta^2-3\xi^2\eta^2)}{(\xi^2-\eta^2)^2(\xi+1)},&
\mathscr E_{22}&=\frac{4(3\xi^2\eta^2-\eta^2-2\xi^2)}{(\xi^2-\eta^2)^2(\xi+1)},\\
\mathscr E_{33}&=\frac{4}{(\xi^2-\eta^2)(\xi+1)},&
\mathscr E_{12}&=\frac{24\eta\xi R}{(\xi^2-\eta^2)^2(\xi+1)},
\end{aligned}\tag{3.4}$$
and the new first-order components are
$$\boxed{\begin{aligned}
\mathscr E^{(1)}_{11}&=c\big(6R\,p_*q_*-2q_*\big),&
\mathscr E^{(1)}_{22}&=c\big(-6R\,p_*q_*+4q_*\big),\\
\mathscr E^{(1)}_{33}&=-2c\,q_*,&
\mathscr E^{(1)}_{12}&=3c\big(p_*-R\,p_*^2+R\,q_*^2\big).
\end{aligned}}\tag{3.5}$$
The trace $\mathscr E^{(1)}_{11}+\mathscr E^{(1)}_{22}+\mathscr E^{(1)}_{33}=0$ vanishes identically.

**Lemma 3 (first-order $Q$ coefficient; N,V).** *With the definitions above,*
$$\boxed{\;
\widehat Q=\frac1{d^4}\Big[Q_0+d\,Q_1+O(d^2)\Big],
\qquad
Q_0=\frac{96}{(\xi^2-\eta^2)^2(\xi+1)^2},
\;}\tag{3.6}$$
$$\boxed{\;
Q_1=\frac{48\,\eta\,(m_1-m_2)}{m_1m_2\,(\xi^2-\eta^2)^2(\xi+1)},
\qquad
\frac{Q_1}{Q_0}=\frac{\eta(m_1-m_2)(\xi+1)}{2m_1m_2}.
\;}\tag{3.7}$$

*Proof.* By (3.3),
$Q_1=2(\mathscr E_{11}\mathscr E^{(1)}_{11}+\mathscr E_{22}\mathscr E^{(1)}_{22}+\mathscr E_{33}\mathscr E^{(1)}_{33}+2\mathscr E_{12}\mathscr E^{(1)}_{12})$.
Substituting (3.1), (3.4), (3.5) and simplifying gives (3.7). The algebra is checked exactly in `verify.py` §2. $\square$

## 4. Main theorem: explicit first-order off-axis coefficient

**Theorem 4 (first-order boundary-layer expansion; N,V).** *Let $C\subset\{R>0,\ Z\in\mathbb R\}$ be compact. There exist constants $C_C,d_C>0$ such that for $0<d<d_C$ and all $(R,Z)\in C$,*
$$\boxed{\;
d^4K(dR,dZ;d)
=\frac{m_1^2m_2^2}{M^4}\left[\frac{768}{(\xi+1)^6}
+d\,F_1(R,Z)+O(d^2)\right],
\;}\tag{4.1}$$
*with the explicit first-order coefficient*
$$\boxed{\;
F_1(R,Z)=\frac{384\,\big[3M(m_1-m_2)\,\eta+3m_1^2+2m_1m_2+3m_2^2\big]}
{m_1m_2M\,(\xi+1)^6}.
\;}\tag{4.2}$$
*More precisely,*
$$\boxed{\;
\left|d^4K(dR,dZ;d)-\frac{m_1^2m_2^2}{M^4}\Big(\frac{768}{(\xi+1)^6}+d\,F_1(R,Z)\Big)\right|
\le C_C\,d^2 .
\;}\tag{4.3}$$

*Proof.* From (1.7) and (2.1)–(2.5),
$$\begin{aligned}
e^{4(U-\gamma)}
&=\left[\frac{m_1^2m_2^2(\xi^2-\eta^2)^2}{M^4(\xi+1)^4}\right]
\Big[1+4d\big(U_1-\gamma_1\big)+O(d^2)\Big],\\
\widehat Q
&=\frac1{d^4}\Big[Q_0+dQ_1+O(d^2)\Big].
\end{aligned}$$
Multiplying and using $K=8e^{4(U-\gamma)}\widehat Q$ gives
$$d^4K=8\,\frac{m_1^2m_2^2(\xi^2-\eta^2)^2}{M^4(\xi+1)^4}\,Q_0
\Big[1+d\big(4(U_1-\gamma_1)+Q_1/Q_0\big)+O(d^2)\Big].$$
Since $8\,(\xi^2-\eta^2)^2Q_0=768/(\xi+1)^2$, the leading coefficient is $768m_1^2m_2^2/(M^4(\xi+1)^6)$. Moreover,
$$4(U_1-\gamma_1)+\frac{Q_1}{Q_0}
=\frac{3M(m_1-m_2)\eta+4\Sigma-M^2}{2m_1m_2M}
=\frac{3M(m_1-m_2)\eta+3m_1^2+2m_1m_2+3m_2^2}{2m_1m_2M},$$
using $4\Sigma-M^2=3m_1^2+2m_1m_2+3m_2^2$. Multiplying by $768/(\xi+1)^6$ produces (4.2). The uniform $O(d^2)$ remainder follows from (A5): on the compact set $C$, all distance functions are analytic in $d$ near $0$ with positive denominators, so $U-\ln d$, $\gamma-\ln d$ and their derivatives have uniform Taylor expansions with bounded third-order remainders; substituting them in (1.8) gives the uniform remainder in (4.3). $\square$

**Corollary 5 (equal masses; N,V).** *For $m_1=m_2=m$, so $M=2m$ and $m_1^2m_2^2/M^4=1/16$,*
$$\boxed{\;
d^4K(dR,dZ;d)=\frac{48}{(\xi+1)^6}\left[1+\frac{2d}{m}+O(d^2)\right]
=\frac{48}{(\xi+1)^6}+\frac{96\,d}{m(\xi+1)^6}+O(d^2).
\;}\tag{4.4}$$

**Corollary 6 (gap-axis limit recovers the archived $c_1(x)$; N,V).** *Let $R\to0^+$ with $|Z|<1/2$ and put $x:=Z+\tfrac12\in(0,1)$; then $\xi\to1$ and $\eta\to2x-1$. Formula (4.2) gives*
$$F_1(0,Z)=12\,c_1(x)=\frac{12(3m_1^2x+m_1m_2-3m_2^2x+3m_2^2)}{m_1m_2M}, \tag{4.5}$$
*and therefore*
$$\boxed{\;
d^4K_0\big(dx,d(1-x)\big)=\frac{12m_1^2m_2^2}{M^4}\big[1+d\,c_1(x)+O(d^2)\big],
\;}\tag{4.6}$$
*which is exactly the archived axis expansion (1.10). Thus (4.2) is the off-axis extension of the archived first axis correction.*

*Proof.* At $\xi=1$, $\eta=2Z=2x-1$ and $(\xi+1)^6=64$, so (4.2) reduces to $6[3M(m_1-m_2)(2x-1)+3m_1^2+2m_1m_2+3m_2^2]/(m_1m_2M)=12c_1(x)$; multiplying by $m_1^2m_2^2/M^4$ and recalling $K$ at $\xi=1$ equals $12$ gives (4.6). $\square$

**Remark 1 (symmetries and dimensions).** Formula (4.2) is invariant under simultaneous exchange $m_1\leftrightarrow m_2$, $Z\mapsto-Z$ (i.e. $\eta\mapsto-\eta$); it has dimension $1/\text{length}$, as required by (4.1). For large boundary-layer radius $\xi\gg1$, $F_1=O(\xi^{-6})$, matching the decay of the leading coefficient $768/(\xi+1)^6$; the relative correction $dF_1/K_0$ is uniformly $O(d/\min m_i)$ on compact sets.

## 5. Scope, limitations and relations to archived results

- **(V) Symbolic checks (`verify.py` §1–2).** Lemma 1 (including the $U_\infty$ constant term), Lemma 2 (including the order-$d$ scaled Weyl equations and the gap-axis constant), the first-order electric components (3.5), the trace identities, $Q_1$ and $F_1$, the equal-mass specialization, the axis limit (4.5) and the exchange/reflection symmetry are verified by exact sympy algebra.
- **(V) Numerical checks (`verify.py` §3).** At 80 digits the exact two-rod $U$ and $\gamma$ satisfy the predicted first-order expansions with remainders dividing by $d^2$; the exact Kretschmann scalar from (1.7)–(1.8) satisfies $d^4K=\text{leading}+dF_1+O(d^2)$ for unequal and equal masses at several off-axis points and $d=10^{-3},10^{-4}$ (the residual divided by $d^2$ is stable and the residual decreases by a factor $\approx100$); the archived exact gap-axis formula (14) of Volume I m5 reproduces (4.6) for all $x\in\{0,\frac14,\frac12,\frac34,1\}$.
- **What is new (N).** Lemma 1 (explicit first-order off-axis potential expansion); Lemma 2 (explicit first-order $\gamma$ expansion and its derivation from the scaled Weyl equations plus gap normalization); Lemma 3 (first-order electric-tensor components and $\widehat Q$ coefficient $Q_1$); Theorem 4 (explicit $F_1(R,Z)$ with uniform $O(d^2)$ remainder on compact sets with $R>0$); Corollaries 5–6 (equal-mass specialization and exact reduction to the archived axis coefficient $c_1(x)$).
- **Not claimed.** No charged Harrison deformation, no time-dependent or dynamical merger, no radiation or numerical relativity. The theorem is uniform on compact subsets of $\{R>0,\ Z\in\mathbb R\}$; the boundary $R=0$ is reached only through the continuous limit in Corollary 6, not as a uniform two-term expansion to $R=0$. No second-order coefficient, no intermediate matching regime $\rho=d^\alpha$, and no explicit first-order coefficient in the fixed-$\rho$ region are claimed. No literature-priority claim is made; the classical two-rod solution and Weyl equations are archived inputs (A1)–(A5). High-precision numerical checks are consistency tests, not interval-arithmetic proofs; the proofs are the exact algebraic and analytic arguments above.

## 6. Reproduction

Run `python3 verify.py` in this directory. It uses only `sympy` and `mpmath`, is deterministic, makes no network calls, and writes/prints output ending with `ALL CHECKS PASSED` (saved in `verify_output.txt`, byte-identical on rerun).
