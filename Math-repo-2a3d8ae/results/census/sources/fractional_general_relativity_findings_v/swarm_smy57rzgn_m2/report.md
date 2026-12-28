# Fixed-angular-velocity Kerr–Newman–AdS ensemble: exact tricritical arc, absence of neutral tricritical points, and fractional critical coefficients

**Member:** `m2` (swarm `smy57rzgn`)  
**Direction:** `d9` — Kerr–Newman–AdS fractional critical phenomena beyond iii/m8  
**Status:** complete, self-contained theorem with explicit constants and deterministic verification in `verify.py` (saved output in `verify_output.txt`). No literature-priority claim is made.

---

## 0. Scope and main results

The accepted report `smy55p1ko/m8` (iii/m8) classified the Davies points and fractional critical coefficients of four-dimensional Kerr–Newman–AdS black holes along the fixed-\((a,Q,L)\) horizon family \(X=\partial_{r_+}|_{a,Q,L}\). It explicitly left open the other thermodynamic ensembles, including the grand-canonical ensemble at fixed angular velocity \(\Omega\) and fixed physical charge \(Q\).

This report settles the **fixed-\((\Omega,Q)\)** ensemble. Write \(w:=\Omega L\in[0,1)\), \(q:=Q^2/L^2\ge0\), and let \(r_+\) be the outer horizon radius. The main new results are:

1. **Exact Davies equation in the fixed-\((\Omega,Q)\) ensemble.** In dimensionless variables \(x=r_+^2/L^2\), \(b=a^2/L^2\), \(D(x,b):=3x^2+3(1+b)x-b\), and
   \[
   q_D(x,b):=\frac{(x+b)(x+1)\bigl((1+b)x+b-3x^2\bigr)}
   {(1-b)^2D(x,b)},
   \tag{0.1}
   \]
   one has the exact identity
   \[
   \boxed{\;
   T_H'(r_+)=\frac{(1-b)^2D(x,b)}
   {4\pi L^2\,x(x+b)(x+1)(x-b)}\,\bigl(q-q_D(x,b)\bigr)\; } .
   \tag{0.2}
   \]
   In the physical domain \(x>0\), \(0\le b<1\), \(x>s:=\sqrt b\), the prefactor is strictly positive, so \(T_H'(r_+)=0\) exactly when \(q=q_D(x,b)\), and the sign of \(T_H'\) is the sign of \(q-q_D\).

2. **Exact tricritical arc.** Define
   \[
   P(x,b):=-(x+1)^2b^3+(4x^3-9x^2+2x-1)b^2
   +(11x^4-12x^3-9x^2-2x)b+x^2(6x-1)(x+1)^2.
   \tag{0.3}
   \]
   The physical points with \(T_H'(r_+)=T_H''(r_+)=0\) (i.e. multiplicity \(m\ge3\)) are exactly the arc parametrized by \(x\in[1/6,1)\):
   \[
   b=b_*(x)\quad\text{is the unique root of }P(x,b)=0\text{ in }(0,x^2),
   \qquad q=q_D(x,b_*(x)),\qquad w=\frac{\sqrt{b_*}(1+x)}{x+b_*}.
   \tag{0.4}
   \]
   For \(x\in(1/6,1)\) this arc satisfies
   \[
   0<b_*(x)<x^2,\qquad q_D(x,b_*)>0,\qquad 0<w<1,\qquad A>0,
   \tag{0.5}
   \]
   where \(A:=3x^2+(1+b)x-b-q(1-b)^2=4\pi\sqrt x(x+b)\,T_H L\). At \(x=1/6\) it meets the Reissner–Nordström–AdS critical point \((a,Q,r_+)=(0,L/6,L/\sqrt6)\). As \(x\uparrow1\), \(b_*(x)\to1\), \(q_D\to1/8\), \(w\to1\), \(T_HL\to1/(2\pi)\). Every point of the arc has multiplicity exactly \(m=3\), with
   \[
   T_H'''(r_D)=\frac{3\mathcal D(x,b_*)}{\pi L^4(x-b_*)^3(x+1)^2D(x,b_*)}>0,
   \tag{0.6}
   \]
   where
   \[
   \mathcal D(x,b):=(x-b)(x+1)\partial_xP(x,b)+2b(1-b)\partial_bP(x,b).
   \tag{0.7}
   \]
   There are **no** physical points of multiplicity \(m\ge4\), and every physical Davies point outside the arc is simple (\(m=2\)).

3. **Sharp fractional critical coefficients.** On the arc, with \(F(T):=E-TS-\Omega J\) at fixed \((w,q)\), one has \(\partial_TF|_{\Omega,Q}=-S\), and the critical-anchored Caputo derivative of order \(\alpha\in(1,2)\) has the threshold \(\gamma=4/3\): it tends to \(0\) for \(\alpha<4/3\), to a finite nonzero limit of magnitude \(B(x)\Gamma(7/3)\) for \(\alpha=4/3\), and diverges as \(|T-T_D|^{4/3-\alpha}\) for \(\alpha>4/3\). The explicit coefficient is
   \[
   \boxed{\;
   B(x)=\frac{3\pi L\sqrt{x}\,(x+b)}{2(1-b)}
   \left(\frac{2\pi L^4(x+1)^2D(x,b)}{\mathcal D(x,b)}\right)^{1/3}>0,
   \qquad b=b_*(x),\;}
   \tag{0.8}
   \]
   and at \(x=1/6\) it reduces exactly to the archived RN–AdS critical amplitude
   \[
   B(1/6)=\frac{6^{1/6}\pi^{4/3}L^{7/3}}{4}=B_c^{\rm arch}.
   \tag{0.9}
   \]

4. **Ensemble non-universality.** For \(q=0\) (neutral black holes) the fixed-\((\Omega,Q)\) ensemble has **no** degenerate Davies point with \(0\le a<L\); all its neutral Davies points are simple. In contrast, iii/m8 found a neutral Kerr–AdS endpoint of multiplicity \(m=3\) on the fixed-\((a,Q)\) tricritical arc. Thus the tricritical data are not universal functions of the black-hole parameters alone but depend on which thermodynamic ensemble is held fixed, as expected from the different first-law potentials.

The proof occupies Sections 1–4. All algebraic identities and sign certificates are exact; numerical work is used only as an independent check in `verify.py`.

---

## 1. Conventions and thermodynamic identities

Work in four-dimensional Einstein–Maxwell gravity with \(\Lambda=-3/L^2<0\), \(L>0\), in Planck units \(G=c=\hbar=k_B=1\).

### 1.1 Kerr–Newman–AdS parameters

Let \(a\in[0,L)\) be the rotation parameter, \(Q\in\mathbb R\) the **physical** electric charge, and set
\[
\Xi:=1-\frac{a^2}{L^2},\qquad
b:=\frac{a^2}{L^2}\in[0,1),\qquad s:=\frac aL=\sqrt b,\qquad
q:=\frac{Q^2}{L^2}\ge0.
\tag{1.1}
\]
The Kerr–Newman–AdS metric in Boyer–Lindquist coordinates has the standard functions
\[
\Delta_r(r)=(r^2+a^2)\Bigl(1+\frac{r^2}{L^2}\Bigr)-2Mr+\Xi^2Q^2,
\qquad
\Delta_\theta=1-\frac{a^2}{L^2}\cos^2\theta .
\tag{1.2}
\]
Here the metric charge parameter is \(Q_{\rm m}=\Xi Q\); this is the usual KN–AdS normalization (physical charge \(Q=Q_{\rm m}/\Xi\)), and it is essential when \(a\) is varied at fixed physical \(Q\). A nondegenerate outer horizon is a positive root \(r_+>0\) of \(\Delta_r(r_+)=0\) with \(\Delta_r'(r_+)>0\); it is the largest positive root.

Put
\[
x:=\frac{r_+^2}{L^2}>0,\qquad \frac ML=:m .
\tag{1.3}
\]
Solving \(\Delta_r(r_+)=0\) for \(m\) gives
\[
m=\frac{(x+b)(1+x)+q(1-b)^2}{2\sqrt x}.
\tag{1.4}
\]
The standard conserved quantities and horizon data, made dimensionless with the AdS radius \(L\), are
\[
\frac EL=\frac{m}{(1-b)^2},\qquad
\frac {J}{L^2}=\frac{\sqrt b\,m}{(1-b)^2},\qquad
\frac {S}{L^2}=\frac{\pi(x+b)}{1-b},
\tag{1.5}
\]
\[
T_H(r_+)=\frac1L\,\tau(x,b,q),\qquad
\tau(x,b,q)=\frac{A(x,b,q)}{4\pi\sqrt x\,(x+b)},
\tag{1.6}
\]
\[
A(x,b,q):=3x^2+(1+b)x-b-q(1-b)^2,
\tag{1.7}
\]
and
\[
\Omega L=w(x,b):=\frac{\sqrt b\,(1+x)}{x+b}.
\tag{1.8}
\]
Equations (1.4)–(1.8) are the archived KN–AdS formulas of iii/m8 rewritten in terms of the physical charge; the first law and potential used below are verified directly from them, so no independent thermodynamic assumption is needed.

**Lemma 1.1 (exact differential identities and first law).** In the variables \((x,b,q)\) with \(\sqrt b=s\), the functions
\[
e:=\frac EL,\qquad \sigma:=\frac{S}{L^2},\qquad j:=\frac{J}{L^2},\qquad \tau:=T_HL,\qquad w:=\Omega L
\]
satisfy the exact identity
\[
de=\tau\,d\sigma+w\,dj+\varphi\,dq,
\qquad
\varphi:=\frac{\sqrt x(1-b)}{2(x+b)}.
\tag{1.9}
\]
More explicitly, the partial derivatives satisfy
\[
e_x=\tau\sigma_x+wj_x,\qquad e_b=\tau\sigma_b+wj_b,\qquad
e_q=\tau\sigma_q+wj_q+\varphi ,
\tag{1.9b}
\]
and consequently
\[
d(e-\tau\sigma-wj)=-\sigma\,d\tau-j\,dw+\varphi\,dq.
\tag{1.10}
\]
Consequently, at fixed \((w,q)\),
\[
dF=-S\,dT,
\qquad F:=E-TS-\Omega J,
\tag{1.11}
\]
so \(\partial_TF|_{\Omega,Q}=-S\).

#### Proof

All functions are explicit rational (or square-root) functions of \((x,b,q)\). Direct differentiation gives the three relations (1.9b). The identity (1.10) follows algebraically from them:
\[
d(e-\tau\sigma-wj)=de-\tau d\sigma-\sigma d\tau-w\,dj-j\,dw
=\varphi\,dq-\sigma\,d\tau-j\,dw.
\]
At fixed \(w,q\) this is \(-S\,dT\) because \(\sigma=S/L^2\), \(\tau=TL\) and \(E=L e\), \(F=L(e-\tau\sigma-wj)\). \(\square\)

**Lemma 1.2 (physical horizon conditions).** Let \(x>0\), \(0\le b<1\), \(q\ge0\). If \(A(x,b,q)>0\), then \(r_+=L\sqrt x\) is a nondegenerate outer horizon (the largest positive root of \(\Delta_r\)) with \(T_H>0\). Moreover, for a point on the fixed-\((\Omega,Q)\) horizon family with \(0\le w<1\), one has \(s=a/L<1\) and \(x>s\).

#### Proof

Since \(T_H=\Delta_r'(r_+)/(4\pi(r_+^2+a^2))\) and \(T_H L=\tau=A/[4\pi\sqrt x(x+b)]\), \(A>0\) is equivalent to \(\Delta_r'(r_+)>0\). The function \(\Delta_r'(r)=2r+4r^3/L^2+2a^2r/L^2-2M\) is strictly increasing in \(r>0\) because \(\Delta_r''(r)=2+12r^2/L^2+2a^2/L^2>0\). Hence \(\Delta_r'(r)>0\) for all \(r\ge r_+\), and \(\Delta_r(r)>\Delta_r(r_+)=0\) for \(r>r_+\), so \(r_+\) is the largest positive root.

For the fixed-\((\Omega,Q)\) family, the equation \(w=s(1+x)/(x+s^2)\) is equivalent to
\[
1-w=\frac{(1-s)(x-s)}{x+s^2}.
\tag{1.12}
\]
For fixed \(x>0\), the derivative of \(w(s):=s(1+x)/(x+s^2)\) is
\[
w'(s)=\frac{(1+x)(x-s^2)}{(x+s^2)^2}.
\]
If \(0<x\le1\), \(w\) increases on \([0,\sqrt x)\) from \(0\) to its maximum \((1+x)/(2\sqrt x)\ge1\) and decreases on \((\sqrt x,1]\) to \(w(1)=1\); hence \(w\) takes every value in \([0,1)\) exactly once in \([0,\sqrt x)\subset[0,1)\), and no value below \(1\) occurs on \((\sqrt x,1]\). If \(x>1\), then \(w'(s)>0\) on \([0,1)\) and \(w\) increases from \(0\) to \(w(1)=1\), so again each \(w\in[0,1)\) has exactly one root \(s\in[0,1)\). Thus for \(w<1\) there is a unique \(s\in[0,1)\) solving the equation, and (1.12) (whose left side and all factors except \(x-s\) are positive) gives \(s<x\). \(\square\)

Thus in the physical fixed-\((\Omega,Q)\) domain we always have
\[
0\le b\le s<x,\qquad s<1,\qquad x-b>0,\qquad
D(x,b):=3x^2+3(1+b)x-b>0.
\tag{1.13}
\]
(The last inequality follows from \(b<x\): \(D>3x^2+3x-x=3x^2+2x>0\).)

---

## 2. The fixed-\((\Omega,Q)\) Davies condition

Fix \(w\in[0,1)\) and \(q\ge0\). The fixed-\((\Omega,Q)\) horizon family is the level set \(w=w(x,b)\) with \(b=b(x)\); differentiating \(w=\sqrt b(1+x)/(x+b)\) gives
\[
\frac{db}{dx}\Big|_{w,q}
=\frac{2b(1-b)}{(x-b)(x+1)}>0.
\tag{2.1}
\]

**Theorem 2.1 (exact Davies identity).** On the physical fixed-\((\Omega,Q)\) family,
\[
\boxed{\;
T_H'(r_+)=
\frac{(1-b)^2D(x,b)}
{4\pi L^2\,x(x+b)(x+1)(x-b)}
\bigl(q-q_D(x,b)\bigr),\;}
\tag{2.2}
\]
with \(D\) and \(q_D\) given by (1.13) and (0.1). In particular,
\[
T_H'(r_+)=0\quad\Longleftrightarrow\quad q=q_D(x,b),
\tag{2.3}
\]
and \(\operatorname{sgn}T_H'(r_+)=\operatorname{sgn}(q-q_D(x,b))\).

#### Proof

Differentiating \(\tau(x,b,q)\) along (2.1) gives, after putting over a common denominator,
\[
\frac{d\tau}{dx}\Big|_{w,q}
=\frac{(1-b)^2D(x,b)}
{8\pi x^{3/2}(x+b)(x+1)(x-b)}
\bigl(q-q_D(x,b)\bigr).
\tag{2.4}
\]
Since \(T_H=\tau/L\) and \(dx/dr_+=2\sqrt x/L\), one has
\[
T_H'(r_+)=\frac{2\sqrt x}{L^2}\frac{d\tau}{dx}\Big|_{w,q},
\tag{2.5}
\]
and (2.2) follows from (2.4). Every factor in the prefactor of (2.2) is strictly positive by (1.13). \(\square\)

---

## 3. Degenerate Davies points: exact tricritical arc

A point is a Davies point of multiplicity \(m\ge2\) if
\[
T_H'(r_D)=\cdots=T_H^{(m-1)}(r_D)=0,\qquad T_H^{(m)}(r_D)\ne0 .
\tag{3.1}
\]
In particular, \(m\ge3\) requires \(T_H'=T_H''=0\).

### 3.1 The polynomial \(P\)

Along the fixed-\((w,q)\) family, differentiating the rational function \(q_D(x,b)\) using (2.1) gives
\[
\frac{d}{dx}q_D(x,b(x))\Big|_{w,q}
=-\frac{3(x+b)P(x,b)}{(1-b)^2(x-b)D(x,b)^2},
\tag{3.2}
\]
where \(P\) is the cubic (0.3). The factors outside \(P\) are nonzero on the physical domain (1.13).

**Lemma 3.1 (root structure of \(P\)).** The polynomial \(P(x,b)\) has the following properties.

1. For \(0<x\le1/6\) and \(b>0\), \(P(x,b)<0\). At \(x=1/6\), \(b=0\) is a simple root.
2. For \(1/6<x<1\), the discriminant of \(P\) with respect to \(b\) equals
   \[
   \operatorname{Disc}_b(P)(x)=-64x^3Q(x),
   \qquad
   Q(x):=343x^{10}+10x^9+627x^8+248x^7+1086x^6+1020x^5
   +462x^4+248x^3+43x^2+10x-1.
   \tag{3.3}
   \]
   Since \(Q'(x)>0\) for \(x>0\) and \(Q(1/6)=212928991/60466176>0\), we have \(Q(x)>0\) for \(x\ge1/6\). Hence \(P(x,\cdot)\) has exactly one real root. Moreover
   \[
   P(x,0)=x^2(6x-1)(x+1)^2>0,\qquad
   P(x,1)=2(x-1)(x+1)(3x^3+11x^2+x+1)<0,
   \tag{3.4}
   \]
   so this unique real root \(b_*(x)\) lies in \((0,1)\). Since
   \[
   P(x,x^2)=-x^2(x-1)^4(x+1)^2<0,
   \tag{3.5}
   \]
   it in fact lies in \((0,x^2)\). It is simple and smooth in \(x\).
3. For \(x\ge1\) and \(0\le b<1\), one has \(P(x,b)>0\); at \(x=b=1\), \(P=0\). (The point \(b=1\) is the boundary \(a=L\), not in the physical domain.)

#### Proof

Write \(P=c_3b^3+c_2b^2+c_1b+c_0\) with
\[
c_3=-(x+1)^2,\quad
c_2=4x^3-9x^2+2x-1,\quad
c_1=11x^4-12x^3-9x^2-2x,\quad
c_0=x^2(6x-1)(x+1)^2.
\]
For \(0<x\le1/6\): \(c_0\le0\), while
\[
c_2=(-5x^2+2x-1)+4x^2(x-1)<0
\]
because \(-5x^2+2x-1\) has negative discriminant \(4-20<0\), and \(c_1=x\bigl((-x^2-9x-2)+11x^2(x-1)\bigr)<0\) using \(0<x<1\); hence \(P<0\) for \(b>0\). At \(x=1/6\), \(c_0=0\) and \(c_1,c_2,c_3<0\), so \(b=0\) is simple.

For \(1/6<x<1\): the discriminant computation is a direct polynomial identity. \(Q'(x)\) has all positive coefficients, and the displayed value \(Q(1/6)>0\), so \(Q(x)>0\). Negative discriminant for a real cubic means exactly one real root. The signs (3.4) place it in \((0,1)\), and (3.5) places it in \((0,x^2)\). Simplicity follows from negative discriminant; smoothness from the implicit function theorem.

For \(x\ge1\): put \(x=1+u\) with \(u\ge0\). A direct expansion gives
\[
\begin{aligned}
P(1+u,b)
={}&6u^5+(11b+41)u^4+(4b^2+32b+108)u^3\\
&+(-b^3+3b^2+21b+137)u^2+(-4b^3-4b^2-12b+84)u\\
&+4(1-b)(b^2+2b+5).
\end{aligned}
\tag{3.6}
\]
For \(0\le b<1\) and \(u\ge0\), every coefficient is nonnegative and the \(u^0\) coefficient is strictly positive unless \(b=1\); all positive powers have strictly positive coefficients. Hence \(P>0\) except at \(u=0,b=1\). \(\square\)

### 3.2 Physical properties of the arc

Assume \(x\in(1/6,1)\) and \(b=b_*(x)\). By Lemma 3.1, \(0<b<x^2<1\); hence \(s=\sqrt b<x<1\), so \(w<1\) and \(x>b\). Let \(D=D(x,b)\) and \(M(x,b):=(1+b)x+b-3x^2\).

**Lemma 3.2.** On the arc:
\[
q_D(x,b)>0,\qquad A(x,b,q_D)>0,\qquad D(x,b)>0,\qquad 0<w(x,b)<1.
\tag{3.7}
\]

#### Proof

We already know \(b<x^2<x\), \(D>0\), and \(w<1\) from (1.12). For \(q_D\), note that all factors in (0.1) except \(M\) are positive, so it suffices to prove \(M>0\).

- If \(1/6<x\le1/3\), then \(M=(1+b)x+b-3x^2\ge x-3x^2=x(1-3x)\ge0\), with equality only if \(x=1/3\) and \(b=0\); but \(b>0\) on the arc, so \(M>0\).
- If \(1/3<x<1\), put \(b_0:=x(3x-1)/(x+1)\in(0,1)\). Then \(M(x,b)=0\) iff \(b=b_0\), and \(M\) is strictly increasing in \(b\). A direct computation gives
  \[
  P(x,b_0)=\frac{16x^3(x-1)^2(3x^2+1)}{(x+1)^2}>0.
  \tag{3.8}
  \]
  Since \(P>0\) on \((0,b_*)\) and \(P<0\) on \((b_*,1)\), (3.8) forces \(b_0<b_*\). Hence \(M(x,b_*)>M(x,b_0)=0\).

Finally, substitute \(q=q_D\) into \(A=3x^2+(1+b)x-b-q(1-b)^2\). Using (0.1) and \(D=3x^2+3(1+b)x-b\), one obtains
\[
A(x,b,q_D)=\frac{2x}{D(x,b)}N_A(x,b),
\tag{3.9}
\]
where
\[
N_A(x,b):=b^2(x-3)+b(7x^2-3)+6x^3+7x^2+x.
\tag{3.10}
\]
For fixed \(x<1\), \(N_A\) is a concave quadratic in \(b\) (coefficient \(x-3<0\)). Its values at the endpoints of \([0,x^2]\) are
\[
N_A(x,0)=x(6x+1)(x+1)>0,\qquad
N_A(x,x^2)=x(x+1)^4>0.
\tag{3.11}
\]
A concave function on an interval is bounded below by the minimum of its endpoint values, so \(N_A(x,b)>0\) for \(0<b<x^2\). Hence \(A>0\). \(\square\)

By Lemma 1.2, every arc point is therefore a genuine nondegenerate outer black-hole horizon with \(T_H>0\).

### 3.3 Endpoint limits

At \(x\downarrow1/6\), the unique root \(b_*(x)\to0\). Direct substitution at \((x,b)=(1/6,0)\) gives
\[
q_D=\frac1{36},\qquad w=0,\qquad T_HL=\frac{\sqrt6}{3\pi},\qquad
T_H'''(r_D)=\frac{36}{\pi L^4}.
\tag{3.12}
\]
This is exactly the archived RN–AdS critical point.

As \(x\uparrow1\), the root \(b_*(x)\to1\): otherwise a subsequence would converge to a root \(b_0<1\) of \(P(1,b_0)=4(1-b_0)(b_0^2+2b_0+5)=0\), impossible. Put \(u=1-x\), \(v=1-b\). From (3.6) and its expansion around \(x=1\),
\[
P(1-u,1-v)=32v-64u-16v^2-32uv+160u^2+O(3),
\]
so \(v=2u+O(u^2)\). In fact \(P(x,x^2)=-x^2(x-1)^4(x+1)^2\) and \(P_b(1,1)=-32\) imply \(b_*(x)=x^2+O((1-x)^4)\). Substituting into (0.1) yields
\[
q_D(x,b_*(x))\longrightarrow\frac18,\qquad
w(x,b_*(x))\longrightarrow1,\qquad
T_HL=\tau\longrightarrow\frac1{2\pi}.
\tag{3.13}
\]
The endpoint \(x=1\) itself has \(b=1\), \(\Xi=0\), and is not a physical KN–AdS black hole; the arc approaches the boundary \(a\to L\).

### 3.4 Multiplicity exactly three and absence of \(m\ge4\)

Define \(\mathcal D(x,b)\) by (0.7), i.e.
\[
\mathcal D(x,b)=(x-b)(x+1)P_x(x,b)+2b(1-b)P_b(x,b).
\tag{3.14}
\]
By (3.2), at a point where \(P=0\) the second derivative along the fixed-\(w\) family is
\[
\frac{d^2}{dx^2}q_D(x,b(x))\Big|_{w,q,\,P=0}
=-\frac{3(x+b)\,\mathcal D(x,b)}
{(1-b)^2(x-b)^2(x+1)D(x,b)^2}.
\tag{3.15}
\]
A direct resultant computation gives the exact identity
\[
\operatorname{Res}_b(P,\mathcal D)(x)
=8192x^6(x-1)^4(x+1)^6(3x^2+1)\,R_6(x),
\tag{3.16}
\]
where
\[
R_6(x):=343x^6+48x^5+23x^4-112x^3+13x^2+5.
\tag{3.17}
\]

**Lemma 3.3.** \(R_6(x)>0\) for every real \(x\).

#### Proof

For \(x<0\), put \(y=-x>0\). Then
\[
R_6(-y)=343y^6-48y^5+23y^4+112y^3+13y^2+5
=y^4(343y^2-48y+23)+112y^3+13y^2+5>0,
\]
because \(343y^2-48y+23\) has discriminant \(48^2-4\cdot343\cdot23<0\).

For \(x\ge0\), weighted AM–GM yields
\[
343x^6+5\ge2\sqrt{1715}\,x^3,\qquad
23x^4+13x^2\ge2\sqrt{299}\,x^3 .
\]
Since \(2(\sqrt{1715}+\sqrt{299})>112\) (indeed \(\sqrt{1715}+\sqrt{299}>56\) because \(1715+299+2\sqrt{1715\cdot299}>3136\), i.e. \(\sqrt{512785}>561\)), we obtain
\[
R_6(x)\ge\bigl(2\sqrt{1715}+2\sqrt{299}-112\bigr)x^3+48x^5>0 .
\]
\(\square\)

At \(x=1/6\), \(b=0\), one computes \(\mathcal D(1/6,0)=343/7776>0\). By (3.16), \(R_6>0\), and \(x\in(1/6,1)\), \(P\) and \(\mathcal D\) have no common zero on the arc. Continuity along the connected arc therefore gives
\[
\mathcal D(x,b_*(x))>0\qquad (1/6\le x<1).
\tag{3.18}
\]
Now from Theorem 2.1,
\[
\tau'(x)=\frac{d\tau}{dx}\Big|_{w,q}=H(x,b)(q-q_D(x,b)),
\qquad
H(x,b):=\frac{(1-b)^2D}{8\pi x^{3/2}(x+b)(x+1)(x-b)}>0.
\tag{3.19}
\]
At a point with \(q=q_D\) and \(q_D'=0\),
\[
\tau''=-H\,q_D'=0,\qquad
\tau'''=-H\,q_D''>0
\]
by (3.15) and (3.18). Since \(T_H=\tau/L\) and \(x=r_+^2/L^2\), at \(\tau'=\tau''=0\),
\[
T_H'''(r_D)=L^{-1}\tau'''(x_D)\Bigl(\frac{dx}{dr_+}\Bigr)^3
=L^{-1}\tau'''\Bigl(\frac{2\sqrt x}{L}\Bigr)^3
=\frac{8x^{3/2}}{L^4}\tau'''.
\tag{3.20}
\]
Inserting (3.15) and (3.19) gives
\[
T_H'''(r_D)=\frac{3\mathcal D(x,b_*)}{\pi L^4(x-b_*)^3(x+1)^2D(x,b_*)}>0,
\tag{3.21}
\]
which is (0.6). Hence \(T_H'(r_D)=T_H''(r_D)=0\) and \(T_H'''(r_D)>0\): multiplicity exactly \(m=3\).

If a physical Davies point is outside the arc, then \(P\ne0\), so by (3.2) \(q_D'\ne0\), hence \(\tau''=-Hq_D'\ne0\), i.e. \(T_H''\ne0\) and \(m=2\). On the arc \(T_H'''>0\) by (3.21); outside the arc \(T_H''\ne0\). Therefore no physical point can have \(T_H'=T_H''=T_H'''=0\), so there are no physical Davies points of multiplicity \(m\ge4\).

Finally, for \(q=0\): \(T_H'=0\) forces \(q_D=0\), i.e. \(M(x,b)=0\). For \(1/3\le x<1\) this gives \(b=b_0=x(3x-1)/(x+1)\in[0,1)\); but (3.8) gives \(P(x,b_0)>0\) for \(x\in(1/3,1)\), while at \(x=1/3\) one has \(b_0=0\) and \(P(1/3,0)>0\); the point \(P(1,1)=0\) lies on the excluded boundary \(b=1\). For \(x<1/3\), \(M>0\) so \(q_D>0\); for \(x>1\), \(b_0>1\) is unphysical. Hence no neutral physical point lies on the tricritical arc, and all neutral Davies points are simple. This proves the neutral corollary and ensemble non-universality.

---

## 4. Fractional critical coefficients

We import the archived Part V threshold theorem (`smy3iinmw/m5`, Theorem 3.2) in the form already used by iii/m8: for a one-parameter horizon family with smooth \(S(r)\), \(T_H(r)\), \(S'(r_D)>0\), and
\[
T_H'(r_D)=\cdots=T_H^{(m-1)}(r_D)=0,\qquad T_m:=T_H^{(m)}(r_D)\ne0,
\]
put \(\gamma:=1+1/m\) and
\[
\kappa_S:=S'(r_D)\left(\frac{m!}{|T_m|}\right)^{1/m}>0,\qquad
B:=\frac{m}{m+1}\kappa_S>0.
\tag{4.1}
\]
Then on each real branch near \(T_D=T_H(r_D)\),
\[
S(T)=S_D+\varepsilon\kappa_S|T-T_D|^{1/m}+O(|T-T_D|^{2/m}),
\qquad \varepsilon\in\{+1,-1\},
\tag{4.2}
\]
and for any potential \(F\) with \(\partial_TF=-S\) at fixed charges,
\[
F(T)=F_D-S_D(T-T_D)-s\varepsilon B|T-T_D|^\gamma+O(|T-T_D|^{\gamma+1/m}),
\qquad s:=\operatorname{sgn}(T-T_D).
\tag{4.3}
\]
The critical-anchored Caputo derivative of order \(1<\alpha<2\) satisfies
\[
\lim_{T\to T_D\pm}{}^C D_{T_D\pm}^{\alpha}
\bigl[F(T)-F_D+S_D(T-T_D)\bigr]
=
\begin{cases}
0,&\alpha<\gamma,\\
\text{finite nonzero (magnitude }B\Gamma(\gamma+1)),&\alpha=\gamma,\\
\text{diverges as }|T-T_D|^{\gamma-\alpha},&\alpha>\gamma.
\end{cases}
\]

### 4.1 Entropy derivative along fixed \((\Omega,Q)\)

Along fixed \((w,q)\), \(\sigma=\pi(x+b)/(1-b)\) with \(b=b(x)\) satisfying (2.1). Differentiating,
\[
\frac{d\sigma}{dx}\Big|_{w,q}
=\pi\,\frac{x+b}{(x-b)(1-b)}>0.
\tag{4.4}
\]
Since \(S=L^2\sigma\) and \(dx/dr_+=2\sqrt x/L\),
\[
S'(r_D)\big|_{\Omega,Q}
=2\pi L\sqrt x\,\frac{x+b}{(x-b)(1-b)}.
\tag{4.5}
\]
In particular \(S'(r_D)>0\), as required.

### 4.2 The arc coefficients

On the arc, \(m=3\), \(\gamma=4/3\), and \(T_3=T_H'''(r_D)>0\) by (3.21). Because \(m=3\) is odd and \(T_3>0\), the inverse \(r_+(T)\) is single-valued near \(T_D\), the entropy has \(\varepsilon=+1\), and \(S(T)=S_D+\kappa_S(x)\,\operatorname{sgn}(T-T_D)|T-T_D|^{1/3}+O(|T-T_D|^{2/3})\).

Using (4.1), (4.5), and \(T_3=T_H'''(r_D)\) from (3.21),
\[
\kappa_S(x)
=2\pi L\sqrt x\,\frac{x+b}{(x-b)(1-b)}
\left(\frac{6}{T_H'''(r_D)}\right)^{1/3}
=\frac{2\pi L\sqrt x\,(x+b)}{1-b}
\left(\frac{2\pi L^4(x+1)^2D(x,b)}{\mathcal D(x,b)}\right)^{1/3},
\tag{4.6}
\]
and
\[
B(x)=\frac34\,\kappa_S(x)
=\frac{3\pi L\sqrt x\,(x+b)}{2(1-b)}
\left(\frac{2\pi L^4(x+1)^2D(x,b)}{\mathcal D(x,b)}\right)^{1/3}>0,
\tag{4.7}
\]
with \(b=b_*(x)\). This proves (0.8). Since \(F:=E-TS-\Omega J\) satisfies \(\partial_TF|_{\Omega,Q}=-S\) by Lemma 1.1, the expansions (4.2)–(4.3) and the stated Caputo limits apply verbatim with \(\gamma=4/3\).

### 4.3 RN–AdS endpoint check

At \((x,b)=(1/6,0)\):
\[
D=\frac7{12},\qquad \mathcal D=\frac{343}{7776},\qquad
T_H'''(r_D)=\frac{36}{\pi L^4},\qquad S'(r_D)=\frac{2\pi L}{\sqrt6}.
\]
Substituting in (4.7) gives
\[
B(1/6)=\frac{3\pi L}{2\sqrt6}\left(\frac{2\pi L^4\,(7/6)^2\,(7/12)}{343/7776}\right)^{1/3}
=\frac{6^{1/6}}{4}\pi^{4/3}L^{7/3},
\tag{4.8}
\]
which equals the archived RN–AdS critical amplitude \(B_c^{\rm arch}\).

---

## 5. Deterministic verification

`verify.py` (Python 3 with SymPy and mpmath) performs exact symbolic and arbitrary-precision numerical checks; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. In detail it checks:

1. the horizon relation (1.4), the temperature formula (1.6), and the exact first-law differential identity (1.9);
2. the fixed-\((\Omega,Q)\) derivative identity (2.1), the exact Davies identity (2.2), and its sign;
3. the identities (3.2), (3.15), (3.21), the polynomial expansions (3.4)–(3.6), (3.8), the discriminant formula (3.3), \(Q'(x)>0\), \(Q(1/6)>0\), and the resultant factorization (3.16);
4. the positivity certificate for \(R_6\) (Lemma 3.3) including the exact inequality \(2(\sqrt{1715}+\sqrt{299})>112\);
5. high-precision evaluation of the arc at several \(x\in(1/6,1)\): root residual, \(0<b<x^2\), \(q_D>0\), \(A>0\), \(0<w<1\), \(\mathcal D>0\), and direct numerical agreement of (2.2) and (3.21) with high-order finite differences of \(T_H(r_+)\) along the fixed-\((w,q)\) family;
6. direct numerical agreement of the entropy derivative (4.5) and the amplitude formula (4.7) with derivatives of \(S(r)\) and \(T_H(r)\);
7. the RN–AdS endpoint identities (3.12), (4.8), and the limit (3.13);
8. the absence of zero roots of \(R_6\) and positivity of \(P\) on the required intervals.

---

## 6. Scope, limitations, and what is not claimed

- **Ensemble.** This report treats only the grand-canonical fixed-\((\Omega,Q)\) horizon family. It does not treat the fixed-angular-momentum \(J\) ensemble, fixed \((a,J)\), or ensembles with varying cosmological constant; those are different one-parameter families and can have different Davies loci. In particular no claim is made that the present arc coincides with the fixed-\((a,Q)\) arc of iii/m8 or with any fixed-\(J\) arc.
- **Physical parameter domain.** We assume \(L>0\), \(0\le a<L\) (\(\Xi>0\)), \(Q\ge0\), \(w=\Omega L<1\), and a non-extremal horizon (\(T_H>0\)). Extremal horizons \(T_H=0\), the boundary \(a=L\), and superluminal \(\Omega\ge1/L\) are not treated. The arc approaches the boundary \(a\to L\); no endpoint statement there is made beyond the limit (3.13).
- **Nature of the result.** The theorem concerns equilibrium horizon thermodynamics and the archived critical-anchored Caputo diagnostic of the entropy-driven singularity. It is not a claim about a generally covariant fractional gravity theory, dynamical stability, or a microscopic interpretation of the fractional order.
- **Fixed-\(Q\) scaling.** The physical charge differs from the metric charge parameter by \(\Xi\); all identities above use the physical \(Q\) and have been verified directly. At \(a=0\) the distinction disappears and the RN–AdS endpoint agrees with the archive.
- **Numerical values.** Numerical evaluations are used only as independent checks. All sign statements and classifications in the proofs rest on exact polynomial identities, exact inequalities, and Lemma 1.2.
- **No literature-priority claim** is made.

---

## 7. Sources and provenance

See `sources.md` for the separation between archived inputs (iii/m8, archived Part V threshold theorem, archived RN–AdS critical amplitude) and the new material of this report.
