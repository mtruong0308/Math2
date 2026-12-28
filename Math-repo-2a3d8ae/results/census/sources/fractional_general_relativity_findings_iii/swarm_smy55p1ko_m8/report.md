# Kerr–Newman–AdS at fixed rotation and charge: an exact tricritical arc, absence of order \(5/4\) Davies points, and the fractional critical coefficients

**Member:** `m8` (swarm `smy55p1ko`)  
**Direction:** `d7` — P7 (Part V, black-hole horizon thermodynamics)  
**Status:** complete, self-contained, deterministic verification in `verify.py` (saved output in `verify_output.txt`).

---

## 1. Question and summary of results

Part V of the archived findings volume classified the Davies (stationary-temperature) points and the associated fractional Caputo threshold orders for Reissner–Nordström (RN), Reissner–Nordström–AdS (RN–AdS), Schwarzschild–AdS, and for asymptotically flat Kerr and Kerr–Newman black holes. Its open point 4 asked whether the dimensionless amplitude \(B T_D^\gamma\) has a universal interpretation across families, and its one-dimensional analysis did not treat four-dimensional **Kerr–Newman–AdS with \(\Lambda=-3/L^2<0\) at fixed rotation parameter \(a\) and charge \(Q\)**, where rotation and charge coexist and the Davies equation becomes a cubic.

This report settles the following narrow questions for the four-dimensional Kerr–Newman–AdS family along the fixed-\((a,Q,L)\) horizon-radius vector field \(X=\partial_{r_+}|_{a,Q,L}\).

1. **Exact cubic.** At fixed \(a\in[0,L)\), \(Q\in\mathbb R\), \(L>0\), with
   \[
   b:=\frac{a^2}{L^2},\qquad q:=\frac{Q^2}{L^2},\qquad
   x:=\frac{r_+^2}{L^2}>0,
   \]
   the horizon temperature satisfies
   \[
   \frac{dT_H}{dr_+}=\frac{P_{b,q}(x)}{4\pi L^2\,x(b+x)^2},
   \qquad
   P_{b,q}(x)=3x^3+(8b-1)x^2+(b^2+4b+3q)x+b^2+bq .
   \tag{1.1}
   \]
   At a Davies point \(T_H'(r_D)=0\), the integer \(m\) defined by
   \(T_H'(r_D)=\cdots=T_H^{(m-1)}(r_D)=0\), \(T_H^{(m)}(r_D)\ne0\) is
   \(m=1+\operatorname{ord}_{x_D}P_{b,q}\).

2. **Complete classification of degenerate Davies points.** For physical
   parameters \(b\ge0\), \(q\ge0\) and a non-extremal horizon with \(T_H>0\):
   * every simple positive root of \(P_{b,q}\) gives \(m=2\) and fractional
     threshold order \(\gamma=3/2\);
   * \(m=3\) (equivalently \(\gamma=4/3\)) occurs **exactly** on the explicit
     algebraic arc \(\mathcal C_L\) described in Theorem 5.1 below, joining
     the Kerr–AdS endpoint \((b,q)=(b_-(x_*),0)\) to the archived RN–AdS
     critical point \((0,1/36)\);
   * \(m\ge4\) is impossible for physical parameters: the only algebraic
     triple-root candidates are \((b,q,x)=(1/17,-20/289,1/17)\) and
     \((-1,4,1)\), both unphysical.

   The arc is parametrized by \(x\in[x_*,1/6]\), where \(x_*\) is the unique
   root in \((0,1/6)\) of
   \[
   F(x):=39x^3+81x^2+21x-5=0,
   \qquad x_*=0.1478178928781167\ldots,
   \tag{1.2}
   \]
   and
   \[
   b=b_-(x):=\frac{S-15x-1}{2},\qquad
   q=q_-(x):=\frac{33x^2+44x+3-(x+3)S}{6},\qquad
   S:=\sqrt{153x^2+42x+1}.
   \tag{1.3}
   \]

3. **Exact fractional coefficient on the arc.** On \(\mathcal C_L\), \(m=3\),
   \(\gamma=4/3\), \(T_H'''(r_D)>0\), and the entropy has the one-sided
   Puiseux expansion
   \[
   S(T)=S_D+\operatorname{sgn}(T-T_D)\,\kappa_S(x)\,|T-T_D|^{1/3}
   +O\!\left(|T-T_D|^{2/3}\right),
   \tag{1.4}
   \]
   with
   \[
   \kappa_S(x)=\frac{2\pi L^{7/3}\sqrt{x}}{1-b}
   \left(\frac{6\pi(b+x)^2}{P''(x)}\right)^{1/3},
   \qquad P''(x)=16b+18x-2>0 .
   \tag{1.5}
   \]
   For the temperature-antiderivative potential
   \(\mathcal F_{a,Q}(T):=-\int_{T_D}^{T}S(u)\,du\) (so that
   \(\partial_T\mathcal F_{a,Q}=-S\); at \(a=0\) it agrees with the archived
   Helmholtz free energy up to an affine term),
   \[
   \mathcal F_{a,Q}(T)=\mathcal F_D-S_D(T-T_D)
   -B(x)\,|T-T_D|^{4/3}
   +O\!\left(|T-T_D|^{5/3}\right),
   \tag{1.6}
   \]
   where
   \[
   \boxed{\;
   B(x)=\frac{3\pi L^{7/3}\sqrt{x}}{2(1-b)}
   \left(\frac{6\pi(b+x)^2}{P''(x)}\right)^{1/3}
   =\frac{3}{4}\kappa_S(x)>0 .
   \;}
   \tag{1.7}
   \]
   The critical-anchored Caputo derivative of \(\mathcal F_{a,Q}\) of order
   \(\alpha=4/3\) has the finite nonzero one-sided limit
   \(-B(x)\Gamma(7/3)\) from either side of \(T_D\), vanishes for
   \(1<\alpha<4/3\), and diverges as \(|T-T_D|^{4/3-\alpha}\) for
   \(4/3<\alpha<2\).

4. **Endpoints and non-universality.** At \(x=1/6\), \(b=0\), \(q=1/36\),
   formulas (1.4)–(1.7) reproduce the archived RN–AdS critical point,
   including
   \[
   B(1/6)=\frac{6^{1/6}\pi^{4/3}L^{7/3}}{4}=B_c^{\rm arch}.
   \tag{1.8}
   \]
   At the Kerr–AdS endpoint \(x=x_*\), \(Q=0\),
   \(a^2/L^2=b_-(x_*)=0.0155133727166\ldots\), and
   \[
   B(x_*)/L^{7/3}=1.5107651777690\ldots,\qquad
   T_D(x_*)\,L=0.2536347152755\ldots.
   \tag{1.9}
   \]
   Along the arc \(B(x)\) is not constant: \(B'(1/6)=9\cdot6^{1/6}\pi^{4/3}/28>0\)
   (at \(L=1\)), and the endpoint values differ, so the amplitude is not
   universal across the Kerr–Newman–AdS family (nor even along \(\mathcal C_L\)).
   The exact values at the two endpoints also give different
   \(B T_D^{4/3}/L\), \(0.24255406658\ldots\) and \(0.25718030737\ldots\).

All statements are exact algebraic identities or consequences of the
archived threshold theorem; no literature-priority claim is made.

---

## 2. Geometry, thermodynamic quantities and the fixed-\((a,Q)\) vector field

We work in four-dimensional Einstein–Maxwell gravity with negative
cosmological constant \(\Lambda=-3/L^2\), \(L>0\), in Planck units
\(G=c=\hbar=k_B=1\). The Kerr–Newman–AdS metric in Boyer–Lindquist
coordinates has
\[
\Sigma=r^2+a^2\cos^2\theta,\qquad
\Delta_r(r)=(r^2+a^2)\left(1+\frac{r^2}{L^2}\right)-2Mr+Q^2,
\qquad
\Delta_\theta=1-\frac{a^2\cos^2\theta}{L^2},
\qquad
\Xi=1-\frac{a^2}{L^2},
\tag{2.1}
\]
with \(0\le a<L\) and \(Q\in\mathbb R\). A nondegenerate Killing horizon
is a positive root \(r_+>0\) of \(\Delta_r(r_+)=0\) with
\(\Delta_r'(r_+)\neq0\); for a black hole it is the largest positive root.
The horizon cross-section at \(r=r_+\), \(t={\rm const}\) has
\[
\sqrt{g_{\theta\theta}g_{\phi\phi}}
=\sin\theta\,\frac{r_+^2+a^2}{\Xi},
\tag{2.2}
\]
as is verified directly from the metric components; hence the
Bekenstein–Hawking entropy is
\[
S(r_+)=\frac{A_H}{4}=\frac{\pi(r_+^2+a^2)}{\Xi},
\qquad
S'(r_+)=\frac{2\pi r_+}{\Xi}>0.
\tag{2.3}
\]
The Hawking temperature is
\[
T_H(r_+)=\frac{\Delta_r'(r_+)}{4\pi(r_+^2+a^2)}.
\tag{2.4}
\]
Using \(\Delta_r(r_+)=0\) to eliminate
\[
M(r_+)=\frac{(r_+^2+a^2)(1+r_+^2/L^2)+Q^2}{2r_+},
\tag{2.5}
\]
one obtains
\[
T_H(r_+)=\frac{r_+^2-a^2-Q^2+(3r_+^4+a^2r_+^2)/L^2}
{4\pi r_+(r_+^2+a^2)}.
\tag{2.6}
\]
Introducing
\[
b=\frac{a^2}{L^2},\qquad q=\frac{Q^2}{L^2},\qquad
x=\frac{r_+^2}{L^2},\qquad
A(x):=3x^2+(b+1)x-(b+q),
\tag{2.7}
\]
this becomes the dimensionless identity
\[
T_H(r_+)=\frac1L\,\tau(x),\qquad
\tau(x)=\frac{A(x)}{4\pi\sqrt{x}(b+x)}.
\tag{2.8}
\]
The one-parameter family we study is the integral curve of the vector field
\[
X:=\left.\frac{\partial}{\partial r_+}\right|_{a,Q,L},
\tag{2.9}
\]
i.e. varying the horizon radius (and the mass parameter \(M(r_+)\)) at fixed
rotation parameter \(a\), charge \(Q\), and AdS radius \(L\). A Davies point
is a non-extremal point \(r_D>0\) with \(T_H'(r_D)=0\). We define its
multiplicity \(m\ge2\) by
\[
T_H'(r_D)=\cdots=T_H^{(m-1)}(r_D)=0,\qquad T_H^{(m)}(r_D)\ne0.
\tag{2.10}
\]

---

## 3. Imported fractional threshold theorem and the relevant potential

The following is the archived Part V threshold theorem specialized to a
smooth one-parameter horizon family; it will be used, not re-proved.

**Input theorem (archived Part V, Lemma 3.1 and Theorem 3.2).**
Let \(S(r)\) and \(T_H(r)\) be smooth near \(r_D\), with \(S'(r_D)>0\), and
suppose (2.10) holds with \(m\ge2\). Put
\[
\gamma:=1+\frac1m,\qquad
\kappa_S:=S'(r_D)\left(\frac{m!}{|T_H^{(m)}(r_D)|}\right)^{1/m}>0 .
\tag{3.1}
\]
Then on each real local branch near \(T_D=T_H(r_D)\), with
\(x:=|T-T_D|\),
\[
S(T)=S_D+\sigma\kappa_S x^{1/m}+O\!\left(x^{2/m}\right),
\qquad \sigma\in\{+1,-1\}.
\tag{3.2}
\]
For any smooth potential \(\mathcal F(T)\) on the branch satisfying
\(\partial_T\mathcal F=-S\) (the archived theorem uses the Helmholtz
free energy at fixed thermodynamical charges), putting
\(s:=\operatorname{sgn}(T-T_D)\),
\[
\mathcal F(T)=\mathcal F_D-S_D(T-T_D)
-s\sigma B x^\gamma+O\!\left(x^{\gamma+1/m}\right),
\qquad
B:=\frac{m}{m+1}\,\kappa_S>0 .
\tag{3.3}
\]
For the critical-anchored Caputo derivative of order \(1<\alpha<2\),
\[
\lim_{T\to T_D\pm}{}^{C}D^{\,\alpha}_{T_D\pm}
\bigl[\mathcal F(T)-\mathcal F_D+S_D(T-T_D)\bigr]
=
\begin{cases}
0,&\alpha<\gamma,\\
\text{finite nonzero, magnitude }B\Gamma(\gamma+1),&\alpha=\gamma,\\
\text{diverges as }|T-T_D|^{\gamma-\alpha},&\alpha>\gamma .
\end{cases}
\tag{3.4}
\]
The proof uses only Taylor expansion of \(T_H(r)\), the Puiseux inversion
\(r-r_D\sim |T-T_D|^{1/m}\), and the Caputo power formula
\({}^{C}D_{0+}^{\alpha}(x^\gamma)=\Gamma(\gamma+1)x^{\gamma-\alpha}/\Gamma(\gamma+1-\alpha)\).

For a rotating black hole, the thermodynamic first law reads
\(dE=T\,dS+\Omega_H\,dJ+\Phi_H\,dQ\) with \(E=M/\Xi^2\) and
\(J=aM/\Xi^2\). Along \(X=\partial_{r_+}|_{a,Q,L}\), \(J\) is not held fixed,
so the actual \(E-TS\) differs from a potential with \(\partial_T\mathcal F=-S\)
by a term proportional to \(\partial_TJ\). To isolate the universal
entropy-driven singularity without changing the ensemble silently, we use
\[
\mathcal F_{a,Q}(T):=-\int_{T_D}^{T}S(u;a,Q)\,du
\tag{3.5}
\]
on each branch. At \(a=0\) one has \(J=0\), \(M_{\rm phys}=M\), and (3.5)
coincides with the archived Helmholtz free energy \(M-TS\) up to an affine
function of \(T\), which does not affect any Caputo derivative of order
\(1<\alpha<2\). Thus every statement below about \(\mathcal F_{a,Q}\) is a
statement about the entropy singularity (3.2) and the Caputo power formula;
no first-law identity for rotating black holes at fixed \(a\) is assumed.

---

## 4. The exact cubic and its double-root locus

### 4.1 Derivation of the cubic

Write \(x=r_+^2/L^2\). From (2.8),
\[
\frac{dT_H}{dr_+}=\frac{2\sqrt{x}}{L^2}\,\tau'(x).
\]
A direct differentiation gives
\[
\tau'(x)=\frac{2A'(x)x(x+b)-A(x)(3x+b)}
{8\pi x^{3/2}(b+x)^2},
\tag{4.1}
\]
so that
\[
T_H'(r_+)=\frac{P_{b,q}(x)}{4\pi L^2\,x(b+x)^2},
\qquad
P_{b,q}(x)=3x^3+(8b-1)x^2+(b^2+4b+3q)x+b^2+bq .
\tag{4.2}
\]
Since \(L>0\), \(x>0\), \(b\ge0\), the denominator in (4.2) is strictly
positive. Because \(x=r_+^2/L^2\) is strictly increasing on \(r_+>0\), the
zero multiplicity of \(T_H'\) at \(r_D\) equals the zero multiplicity of
\(P_{b,q}\) at \(x_D=r_D^2/L^2\). Hence, by (2.10),
\[
m=1+\operatorname{ord}_{x_D}P_{b,q}.
\tag{4.3}
\]
In particular \(m=2\) for a simple positive root and \(m=3\) for a double
positive root of \(P_{b,q}\).

### 4.2 The double-root equations

Suppose \(P_{b,q}(x)=P'_{b,q}(x)=0\). Treating \(P_{b,q}\) as a polynomial
in \(q\), elimination of \(q\) gives the exact resultant identity
\[
\operatorname{Res}_{q}\bigl(P_{b,q},P_{b,q}'\bigr)
=(b+x)\left[b^2+(15x+1)b+18x^2-3x\right].
\tag{4.4}
\]
For physical \(b\ge0\), \(x>0\) the coefficient \(b+3x\) of \(q\) in
\(P_{b,q}\) is positive, so on each branch \(P_{b,q}=0\) determines a
unique \(q\) and the elimination loses no solution. Thus there are exactly
three algebraic branches of double roots:
\[
\begin{aligned}
&\text{(i)}\quad b=-x,\qquad q=2x(x+1),\\
&\text{(ii)}\quad b=b_+(x):=-\frac{15x+S+1}{2},\qquad
q=q_+(x):=\frac{33x^2+44x+3+(x+3)S}{6},\\
&\text{(iii)}\quad b=b_-(x):=-\frac{15x-S+1}{2}=\frac{S-15x-1}{2},\qquad
q=q_-(x):=\frac{33x^2+44x+3-(x+3)S}{6},
\end{aligned}
\tag{4.5}
\]
where \(S=\sqrt{153x^2+42x+1}\). Direct substitution (or clearing the
resultant) verifies \(P_{b_\pm,q_\pm}(x)=P'_{b_\pm,q_\pm}(x)=0\) and
\(P_{-x,2x(x+1)}(x)=P'_{-x,2x(x+1)}(x)=0\).

### 4.3 Positivity of the branches

We have \(b_+(x)<0\) for every \(x>0\), and \(b=-x<0\); both branches (i)
and (ii) are therefore unphysical. For branch (iii), two exact
factorizations determine the physical interval:
\[
S^2-(15x+1)^2=12x(1-6x),
\tag{4.6}
\]
so \(b_-(x)\ge0\iff 0<x\le 1/6\). Next,
\[
q_-(x)=\frac{33x^2+44x+3-(x+3)S}{6}.
\tag{4.7}
\]
Both \(33x^2+44x+3\) and \((x+3)S\) are positive for \(x>0\), and
\[
(33x^2+44x+3)^2-(x+3)^2S^2
=24x\,F(x),\qquad
F(x):=39x^3+81x^2+21x-5.
\tag{4.8}
\]
Thus \(\operatorname{sgn}q_-(x)=\operatorname{sgn}F(x)\). Moreover
\(F'(x)=117x^2+162x+21>0\) for \(x>0\), while
\[
F(0)=-5<0,\qquad F(1/17)=-\frac{17080}{4913}<0,\qquad
F(1/6)=\frac{67}{72}>0.
\tag{4.9}
\]
Hence \(F\) has a unique positive root \(x_*\), it satisfies
\(1/17<x_*<1/6\), and \(q_-(x)\ge0\iff x\ge x_*\). Putting (4.6) and
(4.8) together:
\[
b_-(x)\ge0,\ q_-(x)\ge0
\quad\Longleftrightarrow\quad
x\in[x_*,1/6],
\tag{4.10}
\]
with both strict for \(x\in(x_*,1/6)\). At \(x=x_*\) one has \(q=0\),
\(b>0\) (Kerr–AdS), and at \(x=1/6\) one has \(b=0\), \(q=1/36\) (RN–AdS).

### 4.4 Triple roots are unphysical

A triple root of \(P_{b,q}\) would give \(m=4\). Since
\(\partial_x^2 P_{b,q}(x)=16b+18x-2\), setting \(P''=0\) gives
\(b=(1-9x)/8\). Substituting this into \(P=0\) and \(P'=0\) yields two
linear equations in \(q\); eliminating \(q\) gives
\[
3(x-1)^2(17x-1)=0.
\tag{4.11}
\]
Thus the only algebraic triple-root candidates are
\[
(x,b,q)=\left(\frac1{17},\frac1{17},-\frac{20}{289}\right),
\qquad
(x,b,q)=(1,-1,4).
\tag{4.12}
\]
The first has \(q<0\), the second \(b<0\), so neither is physical.
Because \(P_{b,q}\) is a cubic with leading coefficient \(3\ne0\), a root
of multiplicity \(\ge4\) is impossible. Consequently physical Davies points
can only have \(m=2\) or \(m=3\), and \(m=3\) can only occur on
\(x\in[x_*,1/6]\) of branch (iii).

---

## 5. Physical admissibility of the arc and the classification theorem

It remains to check that every point of the double-root arc is a genuine
non-extremal outer horizon with positive temperature. On
\(x\in[x_*,1/6]\subset(1/17,1/6)\) and \(b=b_-(x)\), \(q=q_-(x)\):

1. **The quantity \(b+x\) is positive.**
   \[
   b+x=\frac{S-13x-1}{2},\qquad
   S^2-(13x+1)^2=16x(1-x)>0
   \quad(0<x<1),
   \tag{5.1}
   \]
   so \(S>13x+1>0\) and \(b+x>0\). Moreover
   \((15x+3)^2-S^2=72x^2+48x+8>0\), so \(b_-=(S-15x-1)/2<1\);
   hence the whole arc lies in the domain \(0\le a<L\) (\(\Xi>0\)).

2. **The temperature is positive.** On the arc,
   \[
   A(x)=3x^2+(b+1)x-(b+q)=\frac{2x}{3}(S-15x+1),
   \tag{5.2}
   \]
   and
   \[
   S^2-(15x-1)^2=72x(1-x)>0\quad(0<x<1),
   \tag{5.3}
   \]
   so \(S>15x-1\) and \(A(x)>0\). By (2.8),
   \(T_H(r_D)=A(x)/(4\pi L\sqrt{x}(b+x))>0\).

3. **The third derivative is positive.** Since
   \[
   P''(x)=16b+18x-2=8S-102x-10=2(4S-51x-5)
   \tag{5.4}
   \]
   and
   \[
   16S^2-(51x+5)^2=-9(x-1)(17x-1)>0
   \qquad(1/17<x<1),
   \tag{5.5}
   \]
   we have \(P''(x)>0\) on \([x_*,1/6]\). Therefore, by the Taylor
   computation in (6.2) below, \(T_H'''(r_D)>0\).

4. **The horizon \(r_+\) is the outer horizon.** In dimensionless radial
   variable \(\rho=r/L\), the horizon equation is
   \[
   \Delta_r(L\rho)/L^2=\rho^4+(1+b)\rho^2-2\mu\rho+(b+q)=0,
   \qquad \mu:=M/L>0.
   \tag{5.6}
   \]
   Its coefficient signs are \(+,\ +,\ -,\ +\), so Descartes' rule of signs
   allows at most two positive roots counted with multiplicity. At
   \(\rho_0=\sqrt{x}\), \(\Delta_r(r_+)=0\) and
   \(\Delta_r'(r_+)>0\) (by item 2); therefore \(\Delta_r(L\rho)/L^2\) is
   negative just below \(\rho_0\) and positive at \(\rho=0\) (where it equals
   \(b+q>0\)); hence there is a root in \((0,\rho_0)\). Since \(\rho_0\) is a
   simple root and there are at most two positive roots, there is no root
   above \(\rho_0\). Thus \(r_+\) is the largest positive root, i.e. the
   outer horizon, and \(T_H>0\) makes it non-extremal.

We can now state the classification.

**Theorem 5.1 (Classification of Davies points of Kerr–Newman–AdS at fixed \(a,Q,L\)).**
Fix \(L>0\), \(a\in[0,L)\), \(Q\in\mathbb R\), and put
\(b=a^2/L^2\), \(q=Q^2/L^2\). Along the fixed-\((a,Q,L)\) horizon family
\(X=\partial_{r_+}|_{a,Q,L}\):
1. a Davies point \(r_D>0\) with \(T_H>0\) has
   \[
   T_H'(r_D)=0
   \iff
   P_{b,q}(x_D)=0,\qquad x_D=r_D^2/L^2;
   \]
2. its multiplicity satisfies \(m=1+\operatorname{ord}_{x_D}P_{b,q}\);
3. \(m=3\) (the only possible value above 2) occurs if and only if
   \[
   x_D\in[x_*,1/6],\qquad
   b=b_-(x_D),\qquad q=q_-(x_D),
   \tag{5.7}
   \]
   with \(x_*,b_-,q_-\) given by (1.2)–(1.3); for strictly positive
   rotation and charge, \(b,q>0\) means \(x_D\in(x_*,1/6)\);
4. \(m\ge4\) never occurs for physical parameters.

In particular, every physical Davies point off the arc
\(\mathcal C_L=\{(b_-(x),q_-(x)):x\in[x_*,1/6]\}\) is simple, hence has
\(m=2\) and fractional threshold \(\gamma=3/2\); on \(\mathcal C_L\) one has
\(m=3\) and \(\gamma=4/3\).

---

## 6. Fractional coefficients on the tricritical arc

Let \((b,q)=(b_-(x),q_-(x))\), \(x\in[x_*,1/6]\), and
\(r_D=L\sqrt{x}\). Since \(P_{b,q}(x)=P'_{b,q}(x)=0\), expanding
\(P_{b,q}\) at \(x\) gives \(P_{b,q}(x+\eta)=\frac12P''(x)\eta^2+O(\eta^3)\).
With \(\eta=(r_+^2-r_D^2)/L^2\), one has
\(\eta=2r_D(r_+-r_D)/L^2+O((r_+-r_D)^2)\). Substituting into (4.2) gives
\[
T_H'(r_+)=\frac{P''(x)}{2\pi L^4(b+x)^2}(r_+-r_D)^2+O((r_+-r_D)^3).
\tag{6.1}
\]
Comparing with the Taylor expansion of \(T_H'\) at \(r_D\), where
\(T_H''(r_D)=0\), yields
\[
T_H'''(r_D)=\frac{P''(x)}{\pi L^4(b+x)^2}>0.
\tag{6.2}
\]
This confirms \(m=3\) and \(\gamma=1+1/3=4/3\). Because
\(S'(r_D)=2\pi L\sqrt{x}/(1-b)\) by (2.3), the archived formula (3.1) gives
\[
\kappa_S(x)=\frac{2\pi L\sqrt{x}}{1-b}
\left(\frac{6\pi L^4(b+x)^2}{P''(x)}\right)^{1/3}
=\frac{2\pi L^{7/3}\sqrt{x}}{1-b}
\left(\frac{6\pi(b+x)^2}{P''(x)}\right)^{1/3},
\tag{6.3}
\]
and \(B=\frac34\kappa_S\), which is (1.7).

Moreover, since \(T_H'''(r_D)>0\), cubic inversion gives
\[
r_+-r_D=\operatorname{sgn}(T-T_D)
\left(\frac{6|T-T_D|}{T_H'''(r_D)}\right)^{1/3}
+O\!\left(|T-T_D|^{2/3}\right),
\tag{6.4}
\]
so in (3.2) one has \(\sigma=\operatorname{sgn}(T-T_D)\) and therefore
\(s\sigma=1\) on both sides. Hence (3.3) becomes, with no sign ambiguity,
\[
\mathcal F_{a,Q}(T)=\mathcal F_D-S_D(T-T_D)-B(x)|T-T_D|^{4/3}
+O\!\left(|T-T_D|^{5/3}\right),
\tag{6.5}
\]
where \(\mathcal F_{a,Q}\) is defined by (3.5). Applying the archived
Caputo power formula (or (3.4)) gives the one-sided limit
\[
\lim_{T\to T_D\pm}{}^{C}D^{\,4/3}_{T_D\pm}
\bigl[\mathcal F_{a,Q}(T)-\mathcal F_D+S_D(T-T_D)\bigr]
=-B(x)\Gamma(7/3),
\tag{6.6}
\]
while for \(1<\alpha<4/3\) the limit is \(0\) and for \(4/3<\alpha<2\) it
diverges as \(|T-T_D|^{4/3-\alpha}\). This proves (1.4)–(1.8).

### 6.1 The two endpoints

* **RN–AdS endpoint.** At \(x=1/6\), formulas (1.2)–(1.3) give
  \(b=0\), \(q=1/36\), hence \(a=0\), \(Q=L/6\),
  \(r_D=L/\sqrt6\), \(T_D=\sqrt6/(3\pi L)\),
  \(P''(1/6)=1\) and
  \[
  T_H'''(r_D)=\frac{36}{\pi L^4},\qquad
  B(1/6)=\frac{6^{1/6}\pi^{4/3}L^{7/3}}{4},
  \tag{6.7}
  \]
  exactly the archived RN–AdS values of Part V, Corollary 4.2.

* **Kerr–AdS endpoint.** At \(x=x_*\) one has \(q=0\) and
  \(b=b_-(x_*)>0\), hence \(Q=0\), \(a=L\sqrt{b_-(x_*)}\). Numerically,
  with \(x_*=0.1478178928781167\ldots\),
  \[
  \frac{a_*}{L}=0.1245526905233540\ldots,\qquad
  \frac{r_+}{L}=0.3844709259204351\ldots,
  \tag{6.8}
  \]
  \[
  T_D(x_*)\,L=0.2536347152755847\ldots,\qquad
  \frac{B(x_*)}{L^{7/3}}=1.5107651777690052\ldots.
  \tag{6.9}
  \]
  Thus rotating neutral AdS black holes possess a genuine \(m=3\)
  tricritical Davies point at this explicit parameter, and the tricritical
  arc terminates there.

* **Non-universality of the amplitude.** With \(L=1\), differentiating
  (1.7) on the arc gives
  \[
  B'(1/6)=\frac{9}{28}\,6^{1/6}\pi^{4/3}>0,
  \tag{6.10}
  \]
  so \(B\) is not constant on \(\mathcal C_L\). The endpoint values in (1.8)
  and (1.9) differ, as do
  \[
  \frac{B(x_*)T_D(x_*)^{4/3}}{L}=0.24255406658\ldots,\qquad
  \frac{B(1/6)T_D(1/6)^{4/3}}{L}=0.25718030737\ldots.
  \tag{6.11}
  \]
  This answers the amplitude side of archived open point 4 in the negative
  for the Kerr–Newman–AdS family: the amplitude is an explicit function of
  the tricritical point, not a universal number.

---

## 7. Relation to prior material, scope and limitations

### 7.1 Prior material used and new content

* **Archived Part V of the findings volume:** definitions of Davies points,
  the Caputo power Lemma 3.1, the universal threshold Theorem 3.2 with
  \(\gamma=1+1/m\) and amplitude \(B=\frac{m}{m+1}\kappa_S\), and the
  RN–AdS critical point \(Q=L/6\), \(r_c=L/\sqrt6\),
  \(B_c=6^{1/6}\pi^{4/3}L^{7/3}/4\) (Corollary 4.2); also the open point 4
  on universality of \(B T_D^\gamma\). None of these is re-proved.
* **Accepted report `m3` of swarm `smy54b9w9`:** the no-go theorem for
  path-independent Caputo derivatives on a bare thermodynamic manifold and
  the canonical fiberwise clock-vector-field construction. That report
  addressed multiparameter path independence; the present report does not
  overlap with it and works along the single explicit vector field
  \(X=\partial_{r_+}|_{a,Q,L}\).
* **New results here:** the exact Kerr–Newman–AdS Davies cubic \(P_{b,q}\)
  and derivative identity (1.1), the complete classification of its
  multiple roots for physical parameters (the tricritical arc
  \(\mathcal C_L\), the absence of physical \(m=4\) points), the proof that
  every point of the arc is an admissible non-extremal outer horizon with
  \(T_H>0\), the exact coefficient formula (1.7) with the \(\Xi\) factor,
  the Kerr–AdS endpoint, and the non-universality statement (6.10)–(6.11).

### 7.2 Scope, assumptions, and what is not claimed

* **Fixed vector field and fixed ensemble.** All statements are along
  \(X=\partial_{r_+}|_{a,Q,L}\). Changing \(a\) or \(Q\) simultaneously moves
  in the two-dimensional parameter space and is not classified here. In
  particular, the tricritical arc is a statement about the fixed-\((a,Q)\)
  horizon family; it is not claimed to coincide with the Davies locus at
  fixed angular momentum \(J\) or fixed angular velocity \(\Omega\), which
  are different thermodynamic ensembles. The potential
  \(\mathcal F_{a,Q}\) is defined by (3.5) precisely to avoid assuming
  \(dF=-S\,dT\) at fixed \(a,Q\) when \(J\) varies.
* **AdS and non-extremal domain.** We assume \(L>0\), \(0\le a<L\) (so
  \(\Xi>0\)) and a non-extremal horizon \(T_H>0\). Extremal horizons
  \(T_H=0\) and the superluminal regime \(a\ge L\) are not considered.
  The RN–AdS endpoint \(a=0\) and the neutral Kerr–AdS endpoint \(Q=0\)
  are included.
* **Only equilibrium horizon thermodynamics.** No dynamical horizon,
  no modification of the Einstein equations, no fractional action, and no
  claim about the microscopic origin of \(B\) is made. The fractional
  content is the archived critical-anchored Caputo derivative of the
  temperature-antiderivative potential \(\mathcal F_{a,Q}\).
* **Numerical values.** All numbers in (1.2), (1.9), (6.8)–(6.11) are
  obtained by deterministic high-precision bisection/evaluation in
  `verify.py`; exact identities are verified symbolically. No unverified
  numerical parameter enters any proof.
* **No literature-priority claim** is made.

---

## 8. Computational verification

The deterministic script `verify.py` performs 65 checks and saves its full
output in `verify_output.txt`, ending with `ALL CHECKS PASSED`. It verifies:

1. the Kerr–Newman–AdS temperature (2.6), its dimensionless form (2.8),
   the horizon-area/entropy formula (2.3), and the derivative identity
   (1.1)/(4.2), symbolically;
2. the resultant factorization (4.4), both double-root branches (4.5),
   the exact sign identities (4.6), (4.8), (4.9), (5.1)–(5.5), and the
   algebraic triple-root classification (4.11)–(4.12);
3. high-precision location of \(x_*\) and the Kerr–AdS endpoint (6.8)–(6.9),
   positivity of \(b,q,T_D,P''\) on samples of the arc, and direct
   numerical verification of \(T_H'''(r_D)=P''/(\pi L^4(b+x)^2)\) at four
   arc points;
4. the RN–AdS endpoint amplitude equality (1.8), the derivative (6.10),
   and the non-universality (6.11);
5. the outer-horizon condition at four arc points (largest positive root of
   the quartic \(\Delta_r\) and \(\Delta_r'(r_+)>0\));
6. simple-root \(m=2\) examples (Schwarzschild–AdS \(x=1/3\) and RN–AdS
   \(q=1/72\));
7. the Caputo power value at \(\alpha=\gamma=4/3\),
   \(\Gamma(7/3)=1.1906393487589989\ldots\), by numerical quadrature.
