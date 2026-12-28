# Equatorial circular timelike geodesics and ISCO-type transitions in the equal-mass static two-rod Weyl spacetime

**Status key.** (P) proved/derived here; (C) computed here with saved deterministic output (`verify_output.txt`); (A) archived input; (L) classical tool; (O) open / not claimed.

| Item | Where | Status |
|---|---|---|
| General static-Weyl circular timelike criterion, conserved quantities, radial/vertical Hessian | §2, Theorem 1 | (P) |
| Equal-mass equatorial rational reduction: exact \(q,R,H,P\) and sign identities | §3, Proposition 1 | (P) |
| Exact root classification of the radial-marginal polynomial \(P(u,s)\), critical pair and annihilation | §4, Theorem 2 | (P) |
| Physical selection against \(q<1/2\), complete equatorial stability/ISCO classification | §5, Theorem 3 | (P) |
| Exact algebraic critical separation \(d_*\); near-merger, near-critical and large-\(d\) asymptotics | §6, Proposition 2 | (P)/(C) |
| Off-plane circular orbits, charged family, global/observational ISCO claims | §7 | (O) |

Conventions are those of the archived audit (A: `results/gr_findings/d1_two_rod/report.md`) and of the archived equal-mass reduction (A: `results/two_black_hole_merger_findings/swarm_smy5jvgwv_m8/report.md`): \(G=c=1\), rods of equal half-length \(m>0\) on the \(z\)-axis,

\[
ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big],
\]

with rod centres at \(z=\pm(d/2+m)\), \(d>0\), total ADM mass \(M=2m\), and

\[
e^{2U(\rho,z)}=\prod_{i=1,2}\frac{R_{a_i}+R_{b_i}-2m}{R_{a_i}+R_{b_i}+2m}.
\tag{1}
\]

Outside the rods \(U\) satisfies the vacuum Weyl equation

\[
U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0.
\tag{2}
\]

Set \(w:=\rho e^{-2U}>0\); the metric components obey \(g_{\phi\phi}=w^2(-g_{tt})\).

---

## 1. Summary of the main new statements

1. **General circular timelike geodesic theorem (Theorem 1).** For any static Weyl vacuum, a circle \((\rho,z)={\rm const}\) is a timelike geodesic iff \(U_z=0\) and \(q:=\rho U_\rho\in(0,\tfrac12)\). Its conserved specific energy and angular momentum are
   \[
   E^2=e^{2U}\frac{1-q}{1-2q},\qquad
   L^2=\frac{\rho^2}{e^{2U}}\frac{q}{1-2q},\qquad
   |\Omega|=\frac1w\sqrt{\frac{q}{1-q}}.
   \]
   The radial and vertical second variations of the reduced potential are controlled by
   \[
   S:=\rho q_\rho+2q(1-q)(1-2q),\qquad U_{zz}=-\frac{q_\rho}{\rho}.
   \]
   In particular, every radial-marginal orbit with \(0<q<\tfrac12\) is automatically vertically stable.
2. **Equal-mass equatorial polynomials (Proposition 1).** On the symmetry plane \(z=0\), with \(t=1+d/(2m)\), \(s=t^2\), \(u=(R_{a_i}+R_{b_i})/(2m)>t\),
   \[
   q=\frac{2u(u^2-s)}{u^4-s},\qquad
   \rho^2=m^2\frac{(u^2-1)(u^2-s)}{u^2}.
   \]
   The timelike condition is \(R(u,s):=u^4-4u^3+4su-s>0\). Radial marginality is \(P(u,s)=0\), and vertical stability is \(H(u,s)<0\), where
   \[
   \begin{aligned}
   P(u,s)&=u^8-12u^7+(17+3s)u^6+12su^5-42su^4+12su^3\\
         &\qquad +(17s^2+3s)u^2-12s^2u+s^2,\\
   H(u,s)&=s^2+3su^4-3su^2-u^6.
   \end{aligned}
   \]
   Explicit prefactor identities show that the signs of \(S\) and \(\rho q_\rho\) are the signs of \(P\) and \(H\), respectively.
3. **Exact ISCO-pair annihilation (Theorem 2).** There is a unique critical parameter \(t_*>1\),
   \[
   t_*\approx2.1940617436082438,\qquad
   d_*:=2m(t_*-1)\approx2.3881234872164875\,m,
   \]
   characterized exactly by two cubics (Theorem 2 / Proposition 2). For \(1<t<t_*\), \(P(\cdot,t^2)\) has exactly two roots \(u_1(t)<u_*<u_2(t)\) in the exterior \(u>t\); at \(t=t_*\) they coalesce at the exact double root \(u_*\approx6.0256342639585213\); for \(t>t_*\) there is no radial-marginal equatorial circular orbit.
4. **Physical classification (Theorem 3).** Let \(\varphi=(1+\sqrt5)/2\).
   - For \(1<t<\varphi\): the exterior regions where circular timelike geodesics exist are \(t<u<u_-(t)\) and \(u>u_+(t)\), where \(u_\pm(t)\) are the archived neutral light-ring roots. The only physical radial marginal orbit is the outer root \(u_2(t)\); the second root \(u_1(t)\) lies in the forbidden region \(q>\tfrac12\). The outer domain is vertically stable, with radial instability on \((u_+,u_2)\) and stability on \((u_2,\infty)\).
   - For \(\varphi<t<t_*\): all \(u>t\) satisfy \(q\in(0,\tfrac12)\); both roots \(u_1,u_2\) are physical. There are two ISCO-type radial boundaries: stable inner annulus \(u_v<u<u_1\), radially unstable band \(u_1<u<u_2\), and stable outer region \(u>u_2\).
   - For \(t\ge t_*\): no equatorial radial-marginal orbit exists; all equatorial circular timelike geodesics are radially stable. Vertical instability persists exactly on \(t<u<u_v(t)\).
5. **Explicit asymptotics and Schwarzschild limit (Proposition 2).** The outer ISCO has an exact Taylor series at \(d=0\), starting from the Schwarzschild value \(u=5+2\sqrt6\) (equivalently \(\rho=4\sqrt6\,m\), \(E=2\sqrt2/3\), \(L=4\sqrt3\,m\)). The pair near \(t_*\) has an exact square-root law; the unique vertical boundary has a large-\(t\) series \(u_v=\sqrt3\,t-\frac{4\sqrt3}{27t}+O(t^{-3})\). All constants and series are verified symbolically and to 50–80 digits in `verify.py`.

---

## 2. Circular timelike geodesics in a general static Weyl vacuum

Let \(\tau\) be proper time and use the Lagrangian
\[
\mathcal L=\tfrac12\left[-e^{2U}\dot t^{\,2}+e^{-2U+2\gamma}(\dot\rho^{\,2}+\dot z^{\,2})+e^{-2U}\rho^2\dot\phi^{\,2}\right].
\]
The conserved specific energy and angular momentum are
\[
E:=e^{2U}\dot t,\qquad L:=e^{-2U}\rho^2\dot\phi.
\tag{3}
\]
The normalisation \(g_{ab}\dot x^a\dot x^b=-1\) gives, with \(B:=e^{2U}\) and \(w=\rho/B\),
\[
e^{2\gamma}(\dot\rho^{\,2}+\dot z^{\,2})=E^2-V_L(\rho,z),\qquad
V_L(\rho,z):=B+\frac{L^2}{w^2}=B+\frac{L^2B^2}{\rho^2}.
\tag{4}
\]

### Theorem 1 (circular timelike orbits and linear stability)

Let \((\rho_0,z_0)\) lie outside the rods and let \(\rho_0>0\).

**(a) Existence and constants.** A timelike geodesic with constant \(\rho=\rho_0\), \(z=z_0\) exists iff
\[
\boxed{\ U_z(\rho_0,z_0)=0,\qquad 0<q(\rho_0,z_0)<\tfrac12,\ }
\qquad q:=\rho U_\rho.
\tag{5}
\]
For each sign of \(L\ne0\), it is unique up to time translation, and
\[
\boxed{
L^2=\frac{\rho^2}{e^{2U}}\frac{q}{1-2q},\qquad
E^2=e^{2U}\frac{1-q}{1-2q},\qquad
|\Omega|:=\left|\frac{d\phi}{dt}\right|=\frac1w\sqrt{\frac{q}{1-q}}.
}
\tag{6}
\]

**(b) Radial variation.** Define
\[
S(\rho,z):=\rho q_\rho+2q(1-q)(1-2q).
\tag{7}
\]
At any solution of (5),
\[
\boxed{\ \frac{\partial^2 V_L}{\partial\rho^2}
=\frac{2e^{2U}}{\rho^2(1-2q)}\,S.\ }
\tag{8}
\]
Hence the orbit is radially stable, marginal, or unstable according as \(S>0\), \(S=0\), or \(S<0\).

**(c) Vertical variation.** At a solution of (5),
\[
\boxed{\ \frac{\partial^2 V_L}{\partial z^2}
=\frac{2e^{2U}}{1-2q}\,U_{zz}
=-\frac{2e^{2U}}{\rho^2(1-2q)}\,\rho q_\rho.\ }
\tag{9}
\]
Thus it is vertically stable iff \(\rho q_\rho<0\). At any radial-marginal orbit (\(S=0\)) one has
\[
\rho q_\rho=-2q(1-q)(1-2q)<0,
\tag{10}
\]
so every radial-marginal timelike circular orbit with \(0<q<\tfrac12\) is automatically vertically stable.

*Proof.* Constant \((\rho,z)\) makes the \(\rho,z\) Euler–Lagrange equations equivalent to \(\partial_\rho V_L=\partial_z V_L=0\) at the circular value \(E^2=V_L\). Since
\[
\partial_z(w^{-2})=4w^{-2}U_z,\qquad
\partial_\rho(w^{-2})=2w^{-2}(2U_\rho-\rho^{-1}),
\]
the \(z\)-equation gives \(U_z(e^{2U}+2L^2/w^2)=0\), hence \(U_z=0\). The \(\rho\)-equation gives
\[
e^{2U}U_\rho+\frac{L^2}{w^2}(2U_\rho-\rho^{-1})=0
\iff \frac{L^2}{w^2}(1-2q)=e^{2U}q.
\]
Positivity of \(L^2,w^2,e^{2U}\) forces \(0<q<\tfrac12\), and (6) follows from \(B+L^2/w^2\). The angular velocity follows from \(\Omega=(L/E)/w^2\).

For (8), put \(q=\rho B_\rho/(2B)\). Then \(B_\rho=2qB/\rho\) and
\[
\partial_\rho^2V_L=\partial_\rho^2B+L^2\partial_\rho^2(B^2/\rho^2).
\]
Using the critical value \(L^2/w^2=Bq/(1-2q)\) and simplifying yields (8). For (9), at \(U_z=0\),
\[
\partial_z^2V_L=2U_{zz}\big(B+2L^2/w^2\big)
=\frac{2B}{1-2q}U_{zz}.
\]
Finally \(q=\rho U_\rho\) gives
\[
U_{\rho\rho}+\frac1\rho U_\rho=\frac{q_\rho}{\rho}.
\]
The Weyl equation (2) therefore gives \(U_{zz}=-q_\rho/\rho\), proving both (9) and (10). \(\square\)

**Definition.** In this note an *equatorial ISCO-type orbit* means a circular timelike orbit on \(z=0\) with \(S=0\) (radially marginal) and vertical stability \(U_{zz}>0\). No global variational minimisation of \(E\) over all circular orbits is asserted here.

---

## 3. Equal-mass reduction to the symmetry plane \(z=0\)

For equal masses set
\[
t:=1+\frac{d}{2m}\ge1,\qquad s:=t^2.
\tag{11}
\]
The symmetry \(z\mapsto-z\) makes \(U_z(\rho,0)=0\) identically. On \(z=0\), with prolate coordinate \(u=(R_{a_i}+R_{b_i})/(2m)\) for either rod, the archived equal-mass identities (A, m8 eq. (8)) are
\[
\rho^2=m^2 D(u,s),\qquad D(u,s):=\frac{(u^2-1)(u^2-s)}{u^2},
\tag{12}
\]
\[
e^{2U}=\left(\frac{u-1}{u+1}\right)^2,\qquad u>t>1.
\tag{13}
\]
The rod/gap axis corresponds to \(u=t\); \(u>t\) is precisely \(\rho>0\).

### Proposition 1 (exact equatorial rational identities)

Define
\[
\begin{aligned}
q(u,s)&:=\rho U_\rho,\\
R(u,s)&:=u^4-4u^3+4su-s,\\
H(u,s)&:=s^2+3su^4-3su^2-u^6,\\
P(u,s)&:=u^8-12u^7+(17+3s)u^6+12su^5-42su^4+12su^3\\
&\qquad\quad +(17s^2+3s)u^2-12s^2u+s^2.
\end{aligned}
\tag{14}
\]
For all \(u>t>1\):
\[
q=\frac{2u(u^2-s)}{u^4-s},\qquad
q-\frac12=-\frac{R(u,s)}{2(u^4-s)},
\tag{15}
\]
\[
\rho q_\rho=\frac{2u(u^2-s)(u^2-1)}{(u^4-s)^3}\,H(u,s),
\tag{16}
\]
\[
S:=\rho q_\rho+2q(1-q)(1-2q)
=\frac{2u(u^2-s)}{(u^4-s)^3}\,P(u,s).
\tag{17}
\]
All prefactors in (15)–(17) are strictly positive for \(u>t>1\). Consequently:
\[
\boxed{
\begin{aligned}
&\text{timelike circular condition: } &&R(u,s)>0\ \Longleftrightarrow\ 0<q<\tfrac12,\\
&\text{radial stability sign: } &&\operatorname{sgn} S=\operatorname{sgn}P,\\
&\text{vertical stability: } &&U_{zz}>0\ \Longleftrightarrow\ H(u,s)<0.
\end{aligned}}
\tag{18}
\]

*Proof.* From \(U=\ln\frac{u-1}{u+1}\) one has \(U_u=2/(u^2-1)\). Since \(u=u(\rho)\),
\[
\rho U_\rho=\rho\frac{du}{d\rho}U_u
=\frac{2D(u,s)}{D_u(u,s)}U_u
=\frac{2u(u^2-s)}{u^4-s}.
\]
The second formula in (15) is direct. For the \(\rho\)-derivative of any function \(f(u)\), the chain rule with \(\rho^2=m^2D\) gives
\[
\rho f_\rho=\frac{2D(u,s)}{D_u(u,s)}\,f_u.
\]
Applying this to \(f=q\) yields (16) after simplification; substituting (15)–(16) into \(S\) yields (17). Vertical stability follows from (9): \(\rho q_\rho<0\iff H<0\) because \(\rho>0\) and the prefactor in (16) is positive. \(\square\)

---

## 4. Exact root classification of the radial-marginal polynomial \(P\)

Write \(P\) as a quadratic in \(s\):
\[
P(u,s)=A(u)s^2+B(u)s+C(u),
\tag{19}
\]
where
\[
\begin{aligned}
A(u)&=17u^2-12u+1,\\
B(u)&=3u^2(u^4+4u^3-14u^2+4u+1),\\
C(u)&=u^6(u^2-12u+17).
\end{aligned}
\]
Its discriminant in \(s\) is
\[
B(u)^2-4A(u)C(u)=u^4(u^2-1)^2Q_4(u),
\tag{20}
\]
\[
Q_4(u):=9u^4+72u^3-158u^2+72u+9.
\]
For \(u>1\), writing \(v=u+u^{-1}\ge2\),
\[
Q_4(u)/u^2=9v^2+72v-176\ge Q_4(1)=4>0,
\tag{21}
\]
because the right side is increasing on \(v\ge2\). Thus for every \(u>1\), \(P(u,\cdot)\) has two distinct real roots in \(s\). We denote the positive branch relevant for \(s>1\) by
\[
s_+(u)=\frac{-B(u)+u^2(u^2-1)\sqrt{Q_4(u)}}{2A(u)}.
\tag{22}
\]

The two palindromic resultants that locate all critical points of \(s_+(u)\) are
\[
\operatorname{Res}_u(P,P_u)=-2985984\,s^8(s-1)^6Q(s),
\tag{23}
\]
\[
Q(s)=26977283s^6+5190562982s^5-37375179011s^4+64166379700s^3
-37375179011s^2+5190562982s+26977283,
\]
and
\[
\operatorname{Res}_s(P,P_u)=-72\,u^8(u-1)^4(u+1)^2K(u),
\tag{24}
\]
\[
K(u)=17u^6+70u^5-1445u^4+2684u^3-1445u^2+70u+17.
\]
Both sextics are palindromic. With \(y=s+s^{-1}\) and \(v=u+u^{-1}\),
\[
\frac{Q(s)}{s^3}=G(y):=26977283y^3+5190562982y^2-37456110860y+53785253736,
\tag{25}
\]
\[
\frac{K(u)}{u^3}=\widetilde G(v):=17v^3+70v^2-1496v+2544.
\tag{26}
\]
For \(y\ge2\), \(G''(y)>0\), \(G(2)=-148897792<0\) and \(G'(2)=-16370131536<0\); its derivative has exactly one positive zero, so \(G\) has exactly one real zero \(y_*>2\). Similarly \(\widetilde G(2)=-32<0\), \(\widetilde G'(2)=-1012<0\), and \(\widetilde G\) has exactly one real zero \(v_*>2\). Since \(s\mapsto s+s^{-1}\) and \(u\mapsto u+u^{-1}\) are strictly increasing on \((1,\infty)\), there is at most one critical point of \(s_+(u)\) with \(u>1,s>1\), namely \((u_*,s_*)\) defined by
\[
s_*:=\frac{y_*+\sqrt{y_*^2-4}}2,\qquad
u_*:=\frac{v_*+\sqrt{v_*^2-4}}2.
\tag{27}
\]
The pair indeed satisfies \(P(u_*,s_*)=P_u(u_*,s_*)=0\) (checked algebraically via the resultants and to 50 digits in `verify.py`).

### Theorem 2 (root count of \(P\))

Let \(u_0:=6+\sqrt{19}\approx10.3589\) be the larger zero of \(C(u)\). For the branch \(s_+(u)\):
\[
s_+(1^+)=1,\qquad s_+(u_0)=0.
\]
It has exactly one critical point with \(u>1,s>1\), the global maximum at \(u=u_*\) with value \(s_*\); numerically
\[
s_*\approx4.8139069347652468,\qquad
u_*\approx6.0256342639585213.
\tag{28}
\]
Consequently, for every \(s>1\), the number of roots \(u>1\) of \(P(u,s)=0\) is:
\[
\boxed{
\begin{cases}
2,&1<s<s_*,\quad u_1(s)<u_*<u_2(s),\\
1\ \text{(double)},&s=s_*,\quad u=u_*,\\
0,&s>s_*.
\end{cases}}
\tag{29}
\]
Moreover, when \(1<s<s_*\), both roots satisfy \(u_1,u_2>\sqrt{s}=t\).

*Proof.* The positive branch \(s_+(u)\) exists on \(1<u<u_0\): for \(u>u_0\), \(C>0\) and \(B>0\), so both roots in \(s\) are negative. At \(u=1\), \(P(1,s)=6(s-1)^2\), hence \(s_+(1^+)=1\); at \(u=u_0\), \(C=0\) and the positive root is \(s_+(u_0)=0\). A critical value \(s>1\) of \(s_+\) must make \(P=P_u=0\), so by (23) and uniqueness of \(y_*>2\) it can only be \(s=s_*\). Uniqueness of \(u_*\) from (24)/(26) shows this critical point is unique. Since the endpoint values are below \(s_*\), it is the global maximum. The horizontal-line count (29) follows.

Finally, \(P(t,t^2)=P(t,s)=4t^4(t^2-1)^2>0\) for \(t>1\), while at \(s>1\) the leading coefficient of \(P\) in \(u\) is positive; between the two simple roots \(u_1<u_2\), \(P<0\). Certified bounds \(6<u_*<7\) and \(2<t_*<3\) give \(t<\sqrt{s_*}=t_*<3<6<u_*<u_2\), so \(t\notin(u_1,u_2)\); \(P(t)>0\) therefore forces \(t<u_1\). \(\square\)

**Remark.** At \(t=1\) (\(s=1\)),
\[
P(u,1)=(u-1)^4(u+1)^2(u^2-10u+1),
\]
whose unique physical root is \(u=5+2\sqrt6\), the Schwarzschild ISCO in prolate coordinates.

One further ordering used below compares the vertical boundary with the neutral light-ring root. From
\[
\operatorname{Res}_u(R,H)=6912\,s^5(s-1)^2(s^2-3s+1)
\tag{24'}
\]
there is no common root of \(R\) and \(H\) for \(1<s<\varphi^2\). Near \(t=1\), put \(\eta=s-1\) and \(\delta=u^2-1\); exact expansion gives
\[
H=-\delta^3+3\delta^2\eta+3\delta\eta+\eta^2+2\eta.
\]
Hence the unique positive root behaves as \(\delta\sim(2\eta)^{1/3}\), so \(u_v-1\sim2^{-1/3}(t-1)^{1/3}\), which dominates \(u_- -1\sim\frac32(t-1)\). Therefore
\[
u_v(t)>u_-(t)\qquad(1<t<\varphi),
\tag{24''}
\]
both sides meeting at \(\varphi^2\) when \(t=\varphi\). Thus the inner physical strip \(t<u<u_-(t)\) is vertically unstable.

---

## 5. Physical selection by \(q<\tfrac12\) and global equatorial classification

The timelike selection condition is \(R(u,s)>0\) from (15). The root structure of \(R\) on \(u>t\) is the archived neutral light-ring classification (A, m8 Theorem 2a). We restate it in our \(s=t^2\) notation and combine it with Theorem 2.

### Lemma 1 (comparison of \(P\)-roots with \(R\)-roots)

Let \(1<t<\varphi\), \(\varphi=(1+\sqrt5)/2\), and let \(u_-(t)\in(1,\varphi^2)\), \(u_+(t)\in(\varphi^2,2+\sqrt3)\) be the two roots of \(R(u,t^2)=0\) in \(u>t\). Then
\[
u_-(t)<u_1(t)<u_+(t)<u_2(t),
\tag{30}
\]
where \(u_1<u_*<u_2\) are the two roots of \(P(\cdot,t^2)=0\) from Theorem 2. At \(t=\varphi\), all three separate roots \(u_-,u_+\) coalesce at \(\varphi^2\), and \(u_1(\varphi)=\varphi^2\). For \(t\ge\varphi\), \(R(u,t^2)>0\) for every \(u>t\) (apart from the double zero at \(u=\varphi^2\) when \(t=\varphi\)).

*Proof.* From the resultant
\[
\operatorname{Res}_u(P,R)=-103680\,s^5(s-1)^4(s^2-3s+1),
\tag{31}
\]
a common root of \(P\) and \(R\) with \(s>1\) can occur only at \(s=1\) or \(s=\varphi^2\). Hence the strict ordering cannot change for \(1<s<\varphi^2\). Near \(t=1+\varepsilon\), the archived expansion gives \(u_-=1+\frac32\varepsilon+O(\varepsilon^2)\), while direct substitution in \(P\) gives the root near \(1\) as
\[
u_1=1+3\varepsilon+3\varepsilon^2-99\varepsilon^3+O(\varepsilon^4);
\]
the outer roots satisfy \(u_2\to5+2\sqrt6>u_+\to2+\sqrt3\), so \(u_1>u_-\) and \(u_1<u_+<u_2\) near \(t=1\), and hence throughout \((1,\varphi)\). At \(s=\varphi^2\), direct reduction using \(\varphi^2=\varphi+1\) gives
\[
P(\varphi^2,\varphi^2)=0,\qquad R(\varphi^2,\varphi^2)=R_u(\varphi^2,\varphi^2)=0.
\]
The statement for \(t>\varphi\) is the archived result that \(R\) has no root \(u\ge t\) in that range. \(\square\)

The vertical polynomial \(H\) has a similarly simple global root structure.

### Lemma 2 (unique vertical boundary)

For every \(t>1\), writing \(s=t^2\), \(H(u,s)=0\) has exactly one root \(u_v(t)\) in \(u>t\). Moreover
\[
H(u,s)>0\quad(t<u<u_v(t)),\qquad H(u,s)<0\quad(u>u_v(t)).
\tag{32}
\]
At \(t=\varphi\), \(u_v(\varphi)=\varphi^2\), because
\[
H(\varphi^2,s)=(s-\varphi^2)(s+55\varphi+34).
\tag{33}
\]
For \(s\le\varphi^2\), all \(u\ge\varphi^2\) have \(H<0\).

*Proof.* Put \(x=u^2\); then \(H=s^2+3sx^2-3sx-x^3=:h(x)\). At \(x=s\) (i.e. \(u=t\)),
\[
h(s)=2s^2(s-1)>0,
\]
and \(h(x)\to-\infty\) as \(x\to\infty\). Also
\[
h'(x)=-3(x^2-2sx+s),
\]
whose larger zero is \(x_2=s+\sqrt{s^2-s}>s\). Thus \(h\) increases on \((s,x_2)\) and then strictly decreases on \((x_2,\infty)\), crossing zero exactly once. This gives the unique root \(u_v>\sqrt{x_2}>t\) and the signs (32). Formula (33) is checked directly using \(\varphi^2=\varphi+1\); for \(1<s<\varphi^2\) it is negative, and at \(s=\varphi^2\) the root is \(u=\varphi^2\). \(\square\)

### Theorem 3 (complete equatorial classification for equal masses)

Let \(\varphi=\frac{1+\sqrt5}{2}\), let \(t=1+d/(2m)>1\), and let \(t_*>1\) be the unique critical parameter of Theorem 2 (so \(t_*\approx2.19406\)). For equatorial circular timelike geodesics in the exterior \(\rho>0\), \(z=0\):

**(I) \(1<t<\varphi\).**
- The timelike domain is the disjoint union
  \[
  t<u<u_-(t)\quad\text{or}\quad u>u_+(t).
  \]
- On the outer domain \(u>u_+\), all orbits are vertically stable (\(H<0\)); radial stability is negative on \(u_+<u<u_2(t)\) and positive on \(u>u_2(t)\). Hence \(u=u_2(t)\) is the unique outer ISCO-type orbit. The root \(u_1(t)\) is not a timelike circular orbit because it lies in \(u_-<u_1<u_+\), where \(R<0\), i.e. \(q>\tfrac12\).
- The inner strip \(t<u<u_-(t)\) is radially stable because \(u<u_1\) and \(P>0\), and vertically unstable because \(u<u_-(t)<u_v(t)\) and \(H>0\). Hence these are saddle circular orbits (radially stable, vertically unstable).

**(II) \(t=\varphi\).**
Here \(u_\pm(\varphi)=\varphi^2\), \(P(\varphi^2,\varphi^2)=0\), \(H(\varphi^2,\varphi^2)=0\), and \(R(\varphi^2,\varphi^2)=R_u(\varphi^2,\varphi^2)=0\). The point \(u=\varphi^2\) has \(q=\tfrac12\) (null limit) and is not a timelike circular orbit. For every \(u>\varphi^2\), one has \(R>0\) and \(H<0\); the unique physical radial-marginal orbit is \(u_2(\varphi)>u_*\).

**(III) \(\varphi<t<t_*\).**
Now \(R(u,s)>0\) for all \(u>t\), so every \(u>t\) is a timelike circular orbit. Let \(u_1(t)<u_*<u_2(t)\) be the roots of \(P\) and let \(u_v(t)\) be the unique root of \(H\). At any root of \(P\) with \(q<\tfrac12\), \(S=0\) implies \(\rho q_\rho=-2q(1-q)(1-2q)<0\), so \(H<0\) and both roots lie above \(u_v\). The stability intervals are:
\[
\begin{array}{c|c|c}
\text{range} & \text{radial }(S) & \text{vertical }(H)\\ \hline
t<u<u_v & + & -\\
u_v<u<u_1 & + & +\\
u_1<u<u_2 & - & +\\
u>u_2 & + & +.
\end{array}
\tag{34}
\]
Thus \(u_1\) and \(u_2\) are two ISCO-type boundaries, separating a stable inner annulus from a radially unstable band and a stable exterior region.

**(IV) \(t=t_*\).**
The two roots coalesce at \(u=u_*\), \(s=s_*\): \(P(u_*,s_*)=P_u(u_*,s_*)=0\), \(P_{uu}(u_*,s_*)\ne0\). Numerically \(q(u_*,s_*)\approx0.2889637\in(0,\tfrac12)\) and \(H(u_*,s_*)<0\), so the degenerate orbit is timelike and vertically stable. Since \(P\ge0\) for \(u>t_*\) (double simple tangency), all equatorial circular timelike orbits are radially stable; \(u=u_*\) is a degenerate radial-marginal point without sign change. Vertical instability remains on \(t_*<u<u_v(t_*)\).

**(V) \(t>t_*\).**
At fixed \(s=t^2>s_*\), Theorem 2 gives \(P(u,s)>0\) for all \(u>1\), hence \(S>0\) for all \(u>t\). Thus there is no equatorial ISCO-type orbit at all: every equatorial circular timelike orbit is radially stable. Vertical stability still holds iff \(u>u_v(t)\).

*Proof.* Combine Theorem 1, Proposition 1, Theorem 2, Lemma 1 and Lemma 2. The sign pattern of \(P\) follows from its positive leading coefficient and the two simple roots in cases (I) and (III); at \(t=t_*\) the double root has even multiplicity and \(P\ge0\). At \(P=0\) with \(0<q<\tfrac12\), (10) yields vertical stability. \(\square\)

---

## 6. Exact critical constants, series and asymptotics

The unique critical parameter \(t_*\) is algebraic. Define:
- \(y_*>2\), the unique real root of
  \[
  26977283y^3+5190562982y^2-37456110860y+53785253736=0;
  \]
- \(v_*>2\), the unique real root of
  \[
  17v^3+70v^2-1496v+2544=0.
  \]
Then
\[
y_*=5.0216384122431689\ldots,\qquad
s_*=\frac{y_*+\sqrt{y_*^2-4}}2=4.8139069347652468\ldots,
\]
\[
t_*=\sqrt{s_*}=2.1940617436082438\ldots,\qquad
u_*=\frac{v_*+\sqrt{v_*^2-4}}2=6.0256342639585213\ldots,
\]
with \(v_*=6.1915918969966495\ldots\). Equivalently \(u_*\) is the unique real root \(>1\) of \(K(u)=0\). The physical critical separation is
\[
\boxed{\ d_*:=2m(t_*-1)=2.3881234872164875\ldots\,m.\ }
\tag{35}
\]
Notice \(d_*>(\sqrt5-1)m\), the archived critical separation for equatorial null light rings.

### Proposition 2 (explicit asymptotics)

**(a) Near merger \(d\to0^+\).** Put \(\varepsilon:=d/(2m)=t-1\). The outer physical ISCO root \(u_2(t)\) has the convergent expansion
\[
\begin{aligned}
u_2(t)&=5+2\sqrt6
-\frac{95+38\sqrt6}{192}\,\varepsilon
-\frac{89560+38653\sqrt6}{294912}\,\varepsilon^2\\
&\qquad -\frac{16872620+4958291\sqrt6}{169869312}\,\varepsilon^3
+O(\varepsilon^4).
\end{aligned}
\tag{36}
\]
At \(\varepsilon=0\) it reduces to the Schwarzschild ISCO. In the merged-rod limit,
\[
u=5+2\sqrt6,\qquad \frac{\rho}{m}=u-\frac1u=4\sqrt6,
\]
and Theorem 1 gives
\[
e^{2U}=\frac23,\qquad q=\frac15,\qquad
E^2=\frac89,\qquad \frac{L^2}{m^2}=48,
\qquad E=\frac{2\sqrt2}{3},\quad L=4\sqrt3\,m=2\sqrt3\,M.
\tag{37}
\]

**(b) Pair annihilation at \(t=t_*\).** Let \(\tau:=t-t_*\) and
\[
P_s:=P_s(u_*,s_*),\quad P_{uu}:=P_{uu}(u_*,s_*).
\]
Because \(s_+(u)\) has a nondegenerate maximum at \(u_*\),
\[
P_s\ne0,\qquad P_{uu}\ne0,\qquad \frac{P_s}{P_{uu}}>0.
\]
For small \(\tau<0\) (i.e. \(t<t_*\)), the two roots are
\[
u_{1,2}=u_*\mp C_*\sqrt{-\tau}+O(-\tau),
\qquad
C_*:=2\sqrt{\frac{t_*\,P_s}{P_{uu}}}
=4.3719090030454571\ldots.
\tag{38}
\]
For \(\tau>0\), no real roots exist near \(u_*\). Equivalently, in terms of \(s\) and \(\Delta s=s-s_*<0\), the local curve is \(s=s_*+\frac12 s''_*(u-u_*)^2+\cdots\) with \(s''_*=-P_{uu}/P_s<0\).

**(c) Large separation \(d\to\infty\).** There is no equatorial radial-marginal orbit for \(t>t_*\). The unique vertical boundary \(u_v(t)\) has
\[
\boxed{
u_v(t)=\sqrt3\,t-\frac{4\sqrt3}{27\,t}
-\frac{4\sqrt3}{81\,t^3}
-\frac{532\sqrt3}{19683\,t^5}+O(t^{-7}),
}
\tag{39}
\]
and substitution into \(H\) gives
\[
H(u_v(t),t^2)=-\frac{18920}{19683\,t^2}+O(t^{-4}).
\tag{40}
\]
In terms of the physical separation \(d\), \(t=1+d/(2m)\).

*Proof of (a).* Substitute \(u=5+2\sqrt6+\sum_{k\ge1}a_k\varepsilon^k\) and \(s=(1+\varepsilon)^2\) into \(P=0\); solving order by order gives (36); the exact residual through \(O(\varepsilon^3)\) is zero symbolically (`verify.py`). The Schwarzschild observables follow from (13) and (6).

*Proof of (b).* Since \(s'(u)=-P_u/P_s\) and \(s''(u)=-P_{uu}/P_s\) at \(P_u=0\), Taylor expansion of \(s(u)\) at \(u_*\) gives
\[
s-s_*=-\frac{P_{uu}}{2P_s}(u-u_*)^2+O((u-u_*)^3).
\]
With \(s-s_*=2t_*\tau+O(\tau^2)\) and \(\tau<0\), this gives (38).

*Proof of (c).* Put \(s=t^2\), \(u=\sqrt3\,t(1+a_2t^{-2}+a_4t^{-4}+\cdots)\) and solve \(H=0\) order by order. The unique root in \(u>t\) is selected by Lemma 2; one obtains the coefficients in (39). \(\square\)

---

## 7. Scope, limitations, and what is not claimed

**Proved here.** Theorem 1 (general static Weyl circular timelike geodesic criterion, conserved quantities and Hessian signs); Proposition 1 (exact equal-mass equatorial rational identities); Theorem 2 (complete root count of \(P\) in \(u>1\), exact critical pair via palindromic resultants/cubics); Theorem 3 (complete classification of equatorial circular timelike geodesics and ISCO-type radial boundaries for all \(d>0\)); Proposition 2 (exact critical separation, near-merger series, square-root annihilation law, large-\(d\) vertical boundary series and Schwarzschild limit).

**Not proved / not claimed.**
- Only the equatorial symmetry plane \(z=0\) is classified. Circular timelike orbits with \(z\ne0\) (including individual-hole ISCOs at large separation) are not analysed.
- "ISCO-type" means a radial-marginal circular orbit with positive vertical second variation. It is not claimed to be a global minimum of \(E\) over all circular geodesics, nor a rigorous nonlinear/adiabatic inspiral boundary.
- Stability statements are linear (Hessian of the reduced 2D potential); no nonlinear stability, epicyclic frequencies, or radiative evolution are analysed.
- The spacetime is the static neutral Israel–Khan two-rod vacuum; no charged Harrison deformation, no Misner initial data, no light-ring/shadow computation, and no dynamical binary merger claim is made.
- No claim about literature priority. The analysis uses standard static Weyl reduction and elementary resultants; the archived neutral light-ring quartic is used as stated in (A).

---

## 8. Reproducibility

- `report.md`: this document.
- `sources.md`: separation of archived inputs, classical tools and new material.
- `verify.py` \(\to\) `verify_output.txt`: deterministic sympy exact algebra plus mpmath high-precision checks (no network), ending in `ALL CHECKS PASSED`.

The checks include: the general \(V_{\rho\rho}\) and \(L^2_c\) identities; all rational prefactor identities (15)–(17); the discriminant (20) and positivity (21); the exact resultants (23), (24), (31) and \(\operatorname{Res}(P,H)\); the palindromic cubic reductions (25), (26); the uniqueness sign tests for \(y_*>2\), \(v_*>2\); 80-digit computation of \(u_*,s_*,t_*,d_*/m,q_*,C_*\); exact real-root counts of \(P\) and \(H\) at rational test values on both sides of \(t_*\); the series (36) and the asymptotic identities (39)–(40); and the Schwarzschild values (37).
