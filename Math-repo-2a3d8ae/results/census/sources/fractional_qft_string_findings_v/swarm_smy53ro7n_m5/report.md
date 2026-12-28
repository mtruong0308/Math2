# Vanishing of the three-loop MS field renormalization in fractional $\Phi^4_3$ at $s=3/4$

**Member:** m5 (swarm `smy53ro7n`, direction d8 / target Q1).  
**Files:** `report.md`, `sources.md`, `verify.py`, `verify_output.txt`.

**Status.** Complete proofs of Theorems 1--3 and Lemmas 1--5 below, with a deterministic
numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in
`ALL CHECKS PASSED`). Imported classical and archived inputs are separated in §1 and
`sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

We consider the Euclidean fractional quartic scalar theory with kinetic operator
$(-\Delta)^s$ and propagator $G(k)=(k^2)^{-s}$ in dimension $d=4s-2\varepsilon$, so that
the quartic coupling is marginal at $\varepsilon=0$. The main case is the marginal
fractional $\Phi^4_3$ point $s=\frac34$, $d=3-2\varepsilon$. The bare action and loop
measure are
\[
S_B=\int d^dx\left[\frac12\phi_B(-\Delta)^s\phi_B+\frac{g_B}{4!}\phi_B^4\right],
\qquad
\int\frac{d^dk}{(2\pi)^d},
\qquad
g_B=\mu^{2\varepsilon}Z_g\,g,
\qquad
\phi_B=Z_\phi^{1/2}\phi ,
\]
with minimal subtraction (MS): all $Z$'s are Laurent series in $\varepsilon^{-1}$ with no
finite parts. At $s=\frac34$ both archived fractional kinetic models (Model A and Model B of the volume-III report) have the
same massless propagator $(k^2)^{-3/4}$, so their ultraviolet MS renormalization constants
computed here coincide.

### Theorem 1 (cancellation and vanishing of the three-loop MS field renormalization at $s=\frac34$)

At $s=\frac34$, $d=3-2\varepsilon$, in the massless MS scheme,
\[
\boxed{\;
Z_\phi(\varepsilon,g)=1+O(g^4),
\qquad
\gamma_\phi(g):=\lim_{\varepsilon\to0}\frac12\,\beta(g)\,\partial_g\log Z_\phi(g,\varepsilon)
=O(g^4).
\;}
\tag{1.1}
\]
In particular $Z_\phi$ has no $g^1$, $g^2$ or $g^3$ term, and the order-$g^3$
coefficient of the MS anomalous dimension vanishes:
\[
\boxed{\;\gamma_\phi(g)=0\cdot g^3+O(g^4).\;}
\tag{1.2}
\]
The vanishing at order $g^3$ is an exact cancellation between two independently nonzero
contributions to the renormalized 1PI two-point function:
\[
\frac{\Gamma_B^{(2)}(p)}{p^{3/2}}
=1-\frac{g_B^2}{6}\frac{I_2(p)}{p^{3/2}}
+g_B^3\left(\frac1{12}\frac{I_A}{p^{3/2}}
+\frac14\frac{I_B(p)}{p^{3/2}}\right)+O(g_B^4),
\tag{1.3}
\]
where the bare three-loop topology $B$ has the simple pole
\[
\frac1{4}\frac{I_B(p)}{p^{3/2}}\Big|_{\text{pole}}
=-\frac{1}{120\pi^5}\frac{1}{\varepsilon},
\tag{1.4}
\]
while the coupling-counterterm insertion in the two-loop sunset self-energy contributes
(via $g_B^2=\mu^{4\varepsilon}(1+\frac{3}{8\pi^2}\frac{g}{\varepsilon}+O(g^2))^2g^2$)
\[
\frac{2}{\varepsilon}\cdot\frac{3}{8\pi^2}\cdot
\left(-\frac{B_{3/4}(0)}{6}\right)
=\frac{2}{\varepsilon}\cdot\frac{3}{8\pi^2}\cdot\frac{1}{90\pi^3}
=+\frac{1}{120\pi^5}\frac{1}{\varepsilon},
\tag{1.5}
\]
because $\frac{I_2(p)}{p^{3/2}}\to B_{3/4}(0)=-\frac{1}{15\pi^3}$. The two terms in
(1.4)--(1.5) cancel identically, so no field-strength counterterm is needed at order
$g^3$ in MS. The other tadpole-free three-loop topology $A$ has its two external legs
on the same vertex, so its momentum integral is scaleless and vanishes identically in
dimensional regularization: $I_A=0$.

### Theorem 2 (general $0<s<1$)

Let $0<s<1$ be real (the endpoint $s=1$, i.e. the local $\varphi^4_4$ case, is
excluded because $\Gamma(-s)$ has a pole there and the topology-A structure changes).
Put $d=4s-2\varepsilon$ and
\[
R_s:=\frac{2(4\pi)^{-6s}\,\Gamma(-s)}{\Gamma(2s)\Gamma(3s)},
\qquad
B_s(0):=\frac{(4\pi)^{-4s}\,\Gamma(-s)}{\Gamma(3s)},
\qquad
\hat z_{1,s}:=\frac{3(4\pi)^{-2s}}{2\Gamma(2s)} .
\tag{2.1}
\]
Then in the same MS scheme:
\[
\frac{I_B(p)}{p^{2s}}\Big|_{\text{pole}}=\frac{R_s}{\varepsilon},
\qquad
I_A=0\ \text{(scaleless in dimensional regularization)},
\qquad
\frac{I_2(p)}{p^{2s}}\to B_s(0),
\tag{2.2}
\]
and the order-$g^3$ pole cancels identically through the algebraic identity
\[
\boxed{\;
\frac{R_s}{4}
+2\hat z_{1,s}\left(-\frac{B_s(0)}{6}\right)=0 .
\;}
\tag{2.3}
\]
Indeed,
\[
\frac{R_s}{4}
=\frac{(4\pi)^{-6s}\Gamma(-s)}{2\Gamma(2s)\Gamma(3s)},
\qquad
2\hat z_{1,s}\left(-\frac{B_s(0)}{6}\right)
=-\frac{(4\pi)^{-6s}\Gamma(-s)}{2\Gamma(2s)\Gamma(3s)} .
\]
Consequently, for every such $s$,
\[
\boxed{\;
Z_\phi(\varepsilon,g)=1+O(g^4),
\qquad
\gamma_\phi(g)=O(g^4).
\;}
\tag{2.4}
\]
At $s=\frac34$,
\[
R_{3/4}
=\frac{2(4\pi)^{-9/2}\Gamma(-3/4)}{\Gamma(3/2)\Gamma(9/4)}
=-\frac{1}{30\pi^5},
\qquad
B_{3/4}(0)
=\frac{(4\pi)^{-3}\Gamma(-3/4)}{\Gamma(9/4)}
=-\frac{1}{15\pi^3},
\tag{2.5}
\]
which gives (1.1)--(1.2). The intermediate closed form of the massless sunset
self-energy is
\[
I_2(p)=(4\pi)^{-d}\,
\frac{\Gamma(3s-d)\,\Gamma(d/2-s)^3}
     {\Gamma(s)^3\,\Gamma(3d/2-3s)}
\,(p^2)^{d-3s}
\tag{2.6}
\]
(see Lemma 2).

### Theorem 3 (three-loop bubble-chain four-point sub-sector)

At $s=\frac34$ the unique three-loop four-point topology built solely from one-loop
bubbles in a chain (the linear three-bubble chain, two external legs at each end vertex)
has Wick coefficient $1/8$ in each of the three channels $q_i^2=(p_k+p_l)^2$ and
contributes to the bare 1PI four-point function
\[
\Gamma_B^{(4)}(p_i)\Big|_{\text{3-chain}}
=-\frac{g_B^4}{8}\sum_{i=1}^3 F(q_i)^3
=-\frac{g_B^4}{8}\,f(\varepsilon)^3\sum_{i=1}^3(q_i^2)^{-3\varepsilon}.
\tag{3.1}
\]
Here $F(q)=f(\varepsilon)(q^2)^{-\varepsilon}$ is the archived one-loop fish integral.
Its leading Laurent terms are
\[
-\frac{g_B^4}{8}\sum_{i=1}^3F(q_i)^3
=-g_B^4\left[
\frac{3a_{-1}^3}{8\varepsilon^3}
+\frac{9a_{-1}^2a_0-3a_{-1}^3\sum_i\ell_i}{8\varepsilon^2}
+O(\varepsilon^{-1})\right],
\qquad
\ell_i=\log\frac{q_i^2}{\mu^2},
\tag{3.2}
\]
with $a_{-1}=\frac{1}{4\pi^2}$ and $a_0=\frac{1}{4\pi^2}(\log\pi-\gamma-\pi+4\log2+4)$
as archived. This is a well-defined sub-sector of the three-loop four-point amplitude;
the complete three-loop beta-function coefficient is not claimed here (see §6).

---

## 1. Conventions and imported archived inputs

All our conventions agree with the archived two-loop report
`results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m3/report.md`:
Euclidean space, propagator $G(k)=(k^2)^{-s}$, loop measure $d^dk/(2\pi)^d$, interaction
vertex $-g_B$, and 1PI effective-action vertices with the alternating sign pattern
$(-1)^{V+1}$ relative to the tree term. In particular, for $s=\frac34$,
$d=3-2\varepsilon$ we import:

* **(I1) Power counting.** A connected 1PI four-point graph with $V$ quartic vertices
  has $L=V-1$ loops and superficial degree
  $D=3(V-1)-\frac32(2V-2)=0$ at $s=\frac34$; hence every four-point graph is
  logarithmically divergent at $\varepsilon=0$. Two-point graphs have $D=\frac32$ at
  $s=\frac34$.
* **(I2) One-loop fish.** For $d=4s-2\varepsilon$ (and in particular $s=\frac34$),
  \[
  F(q)=\int\frac{d^dk}{(2\pi)^d}\frac{1}{(k^2)^s((q-k)^2)^s}
      =f_s(\varepsilon)\,(q^2)^{-\varepsilon},
  \]
  \[
  f_s(\varepsilon)=\frac{(4\pi)^{-d/2}\Gamma(s-\varepsilon)^2\Gamma(\varepsilon)}
  {\Gamma(s)^2\Gamma(2s-2\varepsilon)}
  =\frac{a_{-1,s}}{\varepsilon}+a_{0,s}+O(\varepsilon),
  \qquad
  a_{-1,s}=\frac{(4\pi)^{-2s}}{\Gamma(2s)} .
  \tag{1.6}
  \]
  At $s=\frac34$ this is the archived formula with
  $a_{-1}=\frac{1}{4\pi^2}$ and
  $a_0=\frac{1}{4\pi^2}(\log\pi-\gamma-\pi+4\log2+4)$.
* **(I3) Archived two-loop renormalization.** At $s=\frac34$,
  \[
  Z_g=1+\frac{3}{8\pi^2\varepsilon}g
  +\left[\frac{9}{64\pi^4\varepsilon^2}
  +\frac{3(\pi-2-4\log2)}{32\pi^4\varepsilon}\right]g^2+O(g^3),
  \qquad
  \beta(g)=\frac{3}{4\pi^2}g^2+O(g^3),
  \tag{1.7}
  \]
  and \(Z_\phi=1+O(g^3)\) (no order-$g^2$ field renormalization). In particular the
  coefficient of $g/\varepsilon$ in $Z_g$ is $\hat z_{1,3/4}=3/(8\pi^2)$.
* **(I4) Archived two-loop sunset self-energy.** The massless two-point sunset
  integral at general $s$ is
  \[
  I_2(p)=\int\frac{d^dk\,d^dl}{(2\pi)^{2d}}
  \frac{1}{(k^2)^s(l^2)^s((p-k-l)^2)^s}
  =(4\pi)^{-d}\frac{\Gamma(3s-d)}{\Gamma(s)^3}\,(p^2)^{d-3s}\,
  \mathcal J_s(\varepsilon),
  \tag{1.8}
  \]
  where
  \[
  \mathcal J_s(\varepsilon)=\int_{\Delta_2}dx\,dy\,dz\,
  \frac{(xyz)^{s-1}(xyz)^{d-3s}}{(xy+xz+yz)^{3d/2-3s}},
  \qquad
  \Delta_2=\{x,y,z\ge0,\ x+y+z=1\}.
  \tag{1.9}
  \]
  The archived report left $\mathcal J_s$ as an integral and used its convergence at
  $s=\frac34$ to prove $Z_\phi=1+O(g^3)$. We evaluate it in closed form in Lemma 1.

Standard classical inputs are the one-loop massless integral
\[
\int\frac{d^dk}{(2\pi)^d}\frac{1}{(k^2)^a((k-q)^2)^b}
=\frac{(4\pi)^{-d/2}(q^2)^{d/2-a-b}\Gamma(\frac d2-a)\Gamma(\frac d2-b)
\Gamma(a+b-\frac d2)}
{\Gamma(a)\Gamma(b)\Gamma(d-a-b)},
\tag{1.10}
\]
obtained by Feynman parameters and a Gaussian integral, the Beta/Gamma identity, and
Gauss's summation formula
\[
{}_2F_1(a,a;3a;1)=\frac{\Gamma(3a)\Gamma(a)}{\Gamma(2a)^2}
\qquad (a>0).
\tag{1.11}
\]
Dimensional regularization and massless tadpole vanishing
$\int d^dl/(2\pi)^d(l^2)^{-s}=0$ for $s\ne d/2$ are standard.

---

## 2. Analytic evaluation of the sunset self-energy

### Lemma 1 (closed form of the Feynman parameter integral)

For $a=d/2-s$ with $\Re a>0$,
\[
\int_{\Delta_2}dx\,dy\,dz\,
\frac{(xyz)^{2a-1}}{(xy+xz+yz)^{3a}}
=\frac{\Gamma(a)^3}{\Gamma(3a)} .
\tag{2.7}
\]
In particular, with $d=4s-2\varepsilon$, $a=s-\varepsilon$ and
$\mathcal J_s(\varepsilon)=\Gamma(s-\varepsilon)^3/\Gamma(3s-3\varepsilon)$.

**Proof.** Use the projective substitution
\[
x=\frac1{1+u+v},\qquad y=\frac{u}{1+u+v},\qquad z=\frac{v}{1+u+v},
\qquad u,v\in(0,\infty).
\]
The Jacobian on the simplex is $du\,dv/(1+u+v)^3$, and
$xyz=uv/(1+u+v)^3$, $xy+xz+yz=(u+v+uv)/(1+u+v)^2$. Since the total power of
$(1+u+v)$ is $-3(2a-1)+2\cdot3a-3=0$, the integral becomes
\[
J(a)=\int_0^\infty\!\!\int_0^\infty
(uv)^{2a-1}(u+v+uv)^{-3a}\,du\,dv .
\]
Put $u=(1-p)/p$, $v=(1-q)/q$, $p,q\in(0,1)$. Then
$u+v+uv=(1-pq)/(pq)$, and the integral is
\[
J(a)=\int_0^1\!\!\int_0^1
(1-p)^{2a-1}(1-q)^{2a-1}(pq)^{a-1}(1-pq)^{-3a}\,dp\,dq .
\]
Expand $(1-pq)^{-3a}=\sum_{n\ge0}\frac{(3a)_n}{n!}(pq)^n$ (absolute convergence for
$a>0$ by Fubini/Tonelli: all terms positive). Using
$\int_0^1 p^{a+n-1}(1-p)^{2a-1}dp=B(a+n,2a)$,
\[
J(a)=\sum_{n\ge0}\frac{(3a)_n}{n!}B(a+n,2a)^2
=\frac{\Gamma(a)^2\Gamma(2a)^2}{\Gamma(3a)^2}\,
{}_2F_1(a,a;3a;1)
=\frac{\Gamma(a)^3}{\Gamma(3a)},
\]
where in the last equality we used (1.11), valid since
$3a-a-a=a>0$. $\square$

### Lemma 2 (closed form of $I_2$)

For $d=4s-2\varepsilon$ and $s\ne1$ (so that $\Gamma(2\varepsilon-s)$ is regular at
$\varepsilon=0$),
\[
I_2(p)=(4\pi)^{-d}
\frac{\Gamma(3s-d)\,\Gamma(d/2-s)^3}
     {\Gamma(s)^3\,\Gamma(3d/2-3s)}
\,(p^2)^{d-3s}
\tag{2.8}
\]
and, in the variables $d=4s-2\varepsilon$,
\[
I_2(p)=B_s(\varepsilon)\,(p^2)^{s-2\varepsilon},
\qquad
B_s(\varepsilon)=
\frac{(4\pi)^{-(4s-2\varepsilon)}
\Gamma(2\varepsilon-s)\,\Gamma(s-\varepsilon)^3}
{\Gamma(s)^3\,\Gamma(3s-3\varepsilon)} .
\tag{2.9}
\]
In particular, at $s=\frac34$, $B_{3/4}(\varepsilon)$ is regular at $\varepsilon=0$:
\[
B_{3/4}(0)=(4\pi)^{-3}\frac{\Gamma(-3/4)}{\Gamma(9/4)}
=-\frac{1}{15\pi^3} .
\tag{2.10}
\]

**Proof.** Substitute $d=4s-2\varepsilon$ into (1.8)--(1.9). Then
$d-3s=s-2\varepsilon$ and $\mathcal J_s(\varepsilon)$ has exponent
$s-1+d-3s=d-2s-1=2(s-\varepsilon)-1$ and denominator exponent
$3d/2-3s=3(s-\varepsilon)$. Lemma 1 with $a=s-\varepsilon$ gives (2.8)--(2.9). The
values $3s-d=2\varepsilon-s$ and $d/2-s=s-\varepsilon$ give (2.9). At $s=\frac34$,
use $\Gamma(-3/4)=-\frac43\Gamma(1/4)$,
$\Gamma(9/4)=\frac{5}{16}\Gamma(1/4)$ and $(4\pi)^{-3}=1/(64\pi^3)$ to get
(2.10). $\square$

**Remark.** Formula (2.8) can also be obtained by Fourier transforming the cube of the
position-space free propagator; we use the archived Feynman-parameter representation
(1.8) as the primary source and Lemma 1 for its evaluation.

---

## 3. Three-loop two-point diagrams: classification and exact integrals

At order $g_B^3$ the bare 1PI two-point function receives diagrams with $V=3$ quartic
vertices. In $d=4s-2\varepsilon$, any such graph has $I=2V-1=5$ internal lines and
$L=I-V+1=3$ loops. The alternating sign in $\Gamma^{(2)}$ is
$(-1)^{V+1}=+$ for $V=3$ (calibrated at $V=2$ by the archived
$-g_B^2 I_2/6$ term).

### Lemma 3 (topology classification and Wick coefficients)

The tadpole-free connected 1PI two-point graphs with $V=3$ are exactly two topologies:

* **Topology A** (external legs on the same vertex $v_0$): $v_0$ is joined by a single
  line to each of $v_1,v_2$, and $v_1,v_2$ are joined by three parallel lines. Its Wick
  coefficient in $\Gamma_B^{(2)}$ is $1/12$.
* **Topology B** (external legs on two different vertices $v_0,v_1$): $v_0$ and $v_1$
  are joined by one line, and an internal vertex $v_2$ is joined to each of $v_0,v_1$
  by two lines. Its Wick coefficient is $1/4$.

Every other $V=3$ two-point 1PI graph contains a self-loop (tadpole) and vanishes in
dimensional regularization. Consequently
\[
\Gamma_B^{(2)}(p)=p^{2s}-\frac{g_B^2}{6}I_2(p)
+g_B^3\left(\frac1{12}I_A+\frac14 I_B(p)\right)+O(g_B^4),
\tag{3.3}
\]
where
\[
I_A=\int\frac{d^dk}{(2\pi)^d}
\frac{I_2(k)}{(k^2)^{2s}},
\qquad
I_B(p)=\int\frac{d^dk}{(2\pi)^d}
\frac{F(p-k)^2}{(k^2)^s}.
\tag{3.4}
\]

**Proof.** Let $e_i$ be the number of external legs attached to vertex $v_i$
($\sum e_i=2$) and assume no self-loops. The internal degree of $v_i$ is $4-e_i$.
A vertex with $e_i\ge3$ has internal degree $\le1$, impossible in a connected 1PI graph
with $V=3$. Thus the only partitions are $(2,0,0)$ and $(1,1,0)$.

For $(2,0,0)$, let $v_0$ have two external legs and let
$z_{01},z_{02},z_{12}$ be the numbers of lines between the pairs. The degree equations
$z_{01}+z_{02}=2$, $z_{01}+z_{12}=4$, $z_{02}+z_{12}=4$ have the unique solution
$z_{01}=z_{02}=1$, $z_{12}=3$: topology A. Its internal automorphism group has order
$2$ (swap $v_1,v_2$) times $3!=6$ (permute the three parallel lines), so its symmetry
factor is $12$ and its Wick coefficient is $1/12$. Equivalently, direct enumeration of
all pairings of the 14 half-edges gives $6912$ pairings out of
$(4!)^3 3!=82944$, i.e. $6912/82944=1/12$.

For $(1,1,0)$, let $v_0,v_1$ carry one external leg each and $v_2$ be internal. Writing
$z_{ij}$ for the number of lines between $v_i,v_j$, the degree equations are
$z_{02}+z_{01}=3$, $z_{12}+z_{01}=3$, $z_{02}+z_{12}=4$, with unique solution
$z_{01}=1$, $z_{02}=z_{12}=2$: topology B. Its symmetry factor is $2\cdot2=4$, hence
coefficient $1/4$; direct enumeration gives $20736/82944=1/4$.

Finally, a graph with a self-loop has a factor
$\int d^dl/(2\pi)^d(l^2)^{-s}$, which is scaleless and vanishes for $s\ne d/2$
(in particular at $s=\frac34$, $d=3-2\varepsilon$). The Wick contractions are
independently enumerated in `verify.py` (§7). $\square$

### Lemma 4 (vanishing of $I_A$ and exact evaluation of $I_B$)

Let $d=4s-2\varepsilon$ and define
\[
K_s(p;\varepsilon):=
\int\frac{d^dk}{(2\pi)^d}\frac{1}{(k^2)^s((p-k)^2)^{2\varepsilon}}.
\tag{3.5}
\]
Then:
\[
I_A=0\quad\text{(scaleless integral in dimensional regularization)},
\qquad
I_B(p)=f_s(\varepsilon)^2\,K_s(p;\varepsilon).
\tag{3.6}
\]
By (1.10),
\[
K_s(p;\varepsilon)
=\frac{(4\pi)^{-d/2}(p^2)^{d/2-s-2\varepsilon}
\Gamma(\frac d2-s)\Gamma(\frac d2-2\varepsilon)\Gamma(s+2\varepsilon-\frac d2)}
{\Gamma(s)\Gamma(2\varepsilon)\Gamma(d-s-2\varepsilon)} .
\tag{3.7}
\]
In the variables $d=4s-2\varepsilon$,
\[
K_s(p;\varepsilon)
=(4\pi)^{-2s+\varepsilon}(p^2)^{s-3\varepsilon}
\frac{\Gamma(s-\varepsilon)\Gamma(2s-3\varepsilon)\Gamma(3\varepsilon-s)}
{\Gamma(s)\Gamma(2\varepsilon)\Gamma(3s-4\varepsilon)} .
\tag{3.8}
\]
Moreover, for $0<s<1$,
\[
K_s(p;\varepsilon)
=\varepsilon\,(4\pi)^{-2s}p^{2s}
\frac{2\Gamma(2s)\Gamma(-s)}{\Gamma(3s)}
\left(1+O(\varepsilon)\right),
\tag{3.9}
\]
and therefore
\[
\frac{I_B(p)}{p^{2s}}
=\frac{R_s}{\varepsilon}+O(1),
\qquad
R_s=\lim_{\varepsilon\to0}\frac{\varepsilon\,I_B(p)}{p^{2s}}
=\frac{2(4\pi)^{-6s}\Gamma(-s)}{\Gamma(2s)\Gamma(3s)} .
\tag{3.10}
\]

**Proof.** For topology A, both external legs are attached to the same vertex $v_0$.
If the line $v_0v_1$ carries momentum $k$, the line $v_0v_2$ carries $-k$, and the
three-line sunset subgraph between $v_1,v_2$ carries external momentum $k$. Hence
\[
I_A=\int\frac{d^dk}{(2\pi)^d}\frac{I_2(k)}{(k^2)^s(k^2)^s}
=B_s(\varepsilon)\int\frac{d^dk}{(2\pi)^d}(k^2)^{d-5s},
\]
using (2.9). Since $d-5s=-(s+2\varepsilon)$ and the integrand depends on no
external momentum, this is a massless scaleless integral and vanishes in dimensional
regularization. For topology B, write
$F(p-k)^2=f_s(\varepsilon)^2((p-k)^2)^{-2\varepsilon}$; dividing by $(k^2)^s$ gives
(3.5)--(3.6). Formula (3.7) is (1.10) with $a=s$, $b=2\varepsilon$ and $q=p$;
substituting $d=4s-2\varepsilon$ gives (3.8). Since $s\in(0,1)$,
$\Gamma(3\varepsilon-s)\to\Gamma(-s)$ is finite and
$1/\Gamma(2\varepsilon)=2\varepsilon+O(\varepsilon^2)$, giving (3.9). Multiplying by
$f_s(\varepsilon)^2=a_{-1,s}^2/\varepsilon^2+O(\varepsilon^{-1})$ with
$a_{-1,s}=(4\pi)^{-2s}/\Gamma(2s)$ gives (3.10). $\square$

### Corollary 1 (specialization to $s=\frac34$)

At $s=\frac34$, using $\Gamma(-3/4)=-\frac43\Gamma(1/4)$,
$\Gamma(9/4)=\frac{5}{16}\Gamma(1/4)$ and $\Gamma(3/2)=\frac{\sqrt\pi}{2}$,
\[
R_{3/4}
=\frac{2(4\pi)^{-9/2}\Gamma(-3/4)}{\Gamma(3/2)\Gamma(9/4)}
=\frac{2}{512\pi^{9/2}}\cdot
\frac{-\frac43\Gamma(1/4)}
{\frac{\sqrt\pi}{2}\cdot\frac{5}{16}\Gamma(1/4)}
=-\frac{1}{30\pi^5},
\tag{3.12}
\]
and
\[
B_{3/4}(0)
=\frac{(4\pi)^{-3}\Gamma(-3/4)}{\Gamma(9/4)}
=\frac{1}{64\pi^3}\cdot\left(-\frac{64}{15}\right)
=-\frac{1}{15\pi^3}.
\tag{3.13}
\]
Topology A vanishes identically in dimensional regularization by Lemma 4, so it
contributes neither a pole nor a finite constant to the renormalized two-point
function.

---

## 4. Three-loop field renormalization cancellation and anomalous dimension

### 4.1 The order-$g^3$ pole and its exact cancellation

Write the bare 1PI two-point function as
\[
\Gamma_B^{(2)}(p)=p^{2s}+A_2(\varepsilon)\,g_B^2+A_3(\varepsilon)\,g_B^3+O(g_B^4),
\tag{4.1}
\]
where by Lemma 3
\[
A_2(\varepsilon):=-\frac16 I_2(p),
\qquad
A_3(\varepsilon):=\frac1{12}I_A+\frac14 I_B(p).
\tag{4.2}
\]
At $s=\frac34$:
\[
\frac{A_2(\varepsilon)}{p^{3/2}}
=-\frac16\frac{I_2(p)}{p^{3/2}}
\longrightarrow -\frac16 B_{3/4}(0)
=\frac{1}{90\pi^3},
\tag{4.3}
\]
by (2.10), and by Corollary 1 and Lemma 4,
\[
\frac{A_3(\varepsilon)}{p^{3/2}}
=\frac1{12}\frac{I_A}{p^{3/2}}
+\frac14\frac{I_B(p)}{p^{3/2}}
=\frac14\frac{I_B(p)}{p^{3/2}}
\supset \frac14\left(-\frac{1}{30\pi^5}\right)\frac1{\varepsilon}
=-\frac{1}{120\pi^5}\frac1{\varepsilon}.
\tag{4.4}
\]
Now substitute the MS coupling relation
\[
g_B=\mu^{2\varepsilon}Z_g g
=\mu^{2\varepsilon}\left(1+\frac{3}{8\pi^2}\frac{g}{\varepsilon}+O(g^2)\right)g
\tag{4.5}
\]
into (4.1). The order-$g^3$ coefficient of the resulting bare 1PI function in terms of
the renormalized coupling receives two contributions:
\[
g_B^2\supset 2\cdot\frac{3}{8\pi^2}\frac{g^3}{\varepsilon},
\qquad
g_B^3\supset g^3+O(g^4),
\]
so
\[
\frac{\Gamma_B^{(2)}(g_B)}{p^{3/2}}
=1+\mu^{4\varepsilon}\frac{A_2(\varepsilon)}{p^{3/2}}g^2
+\mu^{6\varepsilon}\frac{A_3(\varepsilon)}{p^{3/2}}g^3
+\mu^{4\varepsilon}\frac{A_2(\varepsilon)}{p^{3/2}}
\frac{2}{\varepsilon}\frac{3}{8\pi^2}g^3+O(g^4).
\tag{4.6}
\]
The total simple pole at order $g^3$ is therefore
\[
\left[
2\cdot\frac{3}{8\pi^2}\cdot\frac{1}{90\pi^3}
-\frac{1}{120\pi^5}
\right]\frac{g^3}{\varepsilon}
=
\left[
\frac{1}{120\pi^5}-\frac{1}{120\pi^5}
\right]\frac{g^3}{\varepsilon}=0.
\tag{4.7}
\]
There is no order-$g^3$ double pole because $A_2(\varepsilon)$ is regular at
$\varepsilon=0$; indeed the only possible double-pole source would be
$2\cdot(3/(8\pi^2\varepsilon))\,g^3\,\mathrm{Res}_{\varepsilon=0}A_2$, which vanishes
since $A_2$ has no pole at $s=\frac34$. Thus the renormalized two-point function is
already finite at order $g^3$ without any field-strength counterterm:
\[
Z_\phi(\varepsilon,g)=1+0\cdot g+0\cdot g^2+0\cdot g^3+O(g^4).
\tag{4.8}
\]
This is Theorem 1.

### 4.2 General $0<s<1$ and proof of the cancellation identity

For general $0<s<1$ noninteger, $I_2$ has no pole by (2.9), and
\[
\frac{A_2(0)}{p^{2s}}
=-\frac{B_s(0)}{6}
=-\frac{(4\pi)^{-4s}\Gamma(-s)}{6\Gamma(3s)},
\tag{4.9}
\]
while the archived one-loop coupling pole is
\[
\hat z_{1,s}=\frac{3a_{-1,s}}{2}
=\frac{3(4\pi)^{-2s}}{2\Gamma(2s)} .
\tag{4.10}
\]
(Indeed the one-loop fish gives \(\beta_2=3a_{-1,s}\) at general \(s\); with
\(Z_g=1+\hat z_{1,s}g/\varepsilon+O(g^2)\) one has \(\beta_2=2\hat z_{1,s}\).)
The order-$g^3$ residue in (4.6) is the sum of the topological contribution
$R_s/4$ and the coupling-counterterm insertion
$2\hat z_{1,s}A_2(0)/p^{2s}$:
\[
\frac{R_s}{4}+2\hat z_{1,s}\left(-\frac{B_s(0)}{6}\right)
=
\frac{(4\pi)^{-6s}\Gamma(-s)}{2\Gamma(2s)\Gamma(3s)}
+
2\cdot\frac{3(4\pi)^{-2s}}{2\Gamma(2s)}
\cdot\left(-\frac{(4\pi)^{-4s}\Gamma(-s)}{6\Gamma(3s)}\right)
=0,
\tag{4.11}
\]
because the second term equals
$-\frac{(4\pi)^{-6s}\Gamma(-s)}{2\Gamma(2s)\Gamma(3s)}$. Hence for every
$0<s<1$,
\[
Z_\phi(\varepsilon,g)=1+O(g^4).
\tag{4.12}
\]
At $s=\frac34$ this is (4.8). Both terms in (4.11) are nonzero; their equality is a
nontrivial consequence of the gamma-function identity, not an algebraic tautology.
In the local $\varphi^4_4$ case $s=1$ the analogous three-loop field renormalization
does not vanish (see §4.4).

### 4.3 Vanishing of the order-$g^3$ anomalous dimension

Since $Z_\phi=1+O(g^4)$ in MS,
$\partial_g\log Z_\phi(\varepsilon,g)=O(g^3)$ (its first possible term is
$O(g^3\varepsilon^{-k})$). With $\beta(g)=-2\varepsilon g+O(g^2)$, every
contribution to $\beta\,\partial_g\log Z_\phi$ therefore has order at least
$g^4$; after the standard cancellation of $\varepsilon$-poles required by
renormalizability, its limit as $\varepsilon\to0$ is finite. By the definition
(1.1),
\[
\gamma_\phi(g)=O(g^4),
\tag{4.13}
\]
so in particular the order-$g^3$ coefficient of the MS anomalous dimension is exactly
zero. This proves Theorem 1 and (2.4). We make no claim about $\gamma_\phi$ at order
$g^4$; that requires the four-loop field renormalization.

### 4.4 Consistency check against local $\varphi^4_4$ at $s=1$

Although $s=1$ is excluded from Theorem 2 (because $\Gamma(2\varepsilon-s)$ has a pole),
the same exact integral formulas give a nontrivial check of signs and combinatorics in
the local $\varphi^4_4$ limit $d=4-2\varepsilon$. At $s=1$:
\[
I_2(p)=B_1(\varepsilon)K_1(p;\varepsilon),\qquad
K_1=K_A=K_B,
\]
and the archived two-loop value is
\[
\frac{\Gamma_B^{(2)}(p)}{p^2}
=1+\frac{g_B^2}{24A^2\varepsilon}+\cdots ,
\qquad A:=(4\pi)^2=16\pi^2.
\]
The double pole of the order-$g^3$ term in the bare function comes from topology $B$:
\[
\frac14 f_1(\varepsilon)^2K_1(p;\varepsilon)\Big|_{\varepsilon^{-2}}
=-\frac{1}{12A^3\varepsilon^2},
\qquad f_1(\varepsilon)=\frac{1}{A\varepsilon}+\cdots,
\]
because $K_1(p;\varepsilon)/p^2\to -1/(3A)$ as $\varepsilon\to0$ (from (3.8) with
$s=1$: $\Gamma(-1+3\varepsilon)/\Gamma(2\varepsilon)\to -2/3$). In the renormalized
two-point function at order $g^3$ there is also the cross term from
$g_B^2=\mu^{4\varepsilon}(Z_g g)^2$ with the archived one-loop coupling constant
$z_1=\frac{3}{2A\varepsilon}$:
\[
2\cdot\frac{1}{24A^2\varepsilon}\cdot\frac{3}{2A\varepsilon}
=\frac{1}{8A^3\varepsilon^2}.
\]
Thus the total double pole before $Z_\phi$ is
$(-1/12+1/8)A^{-3}\varepsilon^{-2}=\frac{1}{24A^3\varepsilon^2}$, so MS requires
$c_{3,2}=-1/(24A^3)$. On the other hand, the renormalization-group identity for the
highest pole, with archived $b_1=3/A$ and $c_2=-1/(24A^2)$, gives
\[
c_{3,2}=\frac{b_1c_2}{3}
=\frac{(3/A)(-1/(24A^2))}{3}
=-\frac{1}{24A^3},
\]
in exact agreement. This checks all relative factors of $2$, all topology coefficients
and the sign conventions against the known local $\varphi^4_4$ two-loop/three-loop
structure; it is not used as an input for the fractional $s=\frac34$ result.

---

## 5. Three-loop bubble-chain four-point sub-sector

At order $g_B^4$ the 1PI four-point function contains graphs with $V=4$ vertices,
$I=2V-2=6$ internal lines and $L=V-1=3$ loops. We isolate the **linear three-bubble
chain**: four vertices $v_1,v_2,v_3,v_4$ in a path, with two parallel lines between
each consecutive pair, and two external legs at $v_1$ and two at $v_4$. Every loop of
this graph is a one-loop fish bubble, so its Feynman integral factorizes.

### Lemma 5 (Wick coefficient of the three-bubble chain)

For a fixed channel, say external legs $p_1,p_2$ on $v_1$ and $p_3,p_4$ on $v_4$,
the number of Wick contractions producing the linear three-bubble chain is
\[
24\cdot 12^4\cdot 2=995\,328,
\]
out of $(4!)^4\,4!=7\,962\,624$ pairings of the four labeled quartic vertices and four
labeled external legs. Hence the coefficient per channel is $1/8$. With the
alternating sign $(-1)^{V+1}=-1$ at $V=4$,
\[
\Gamma_B^{(4)}(p_i)\Big|_{\text{3-chain}}
=-\frac{g_B^4}{8}\sum_{i=1}^3F(q_i)^3 .
\tag{5.1}
\]
The integral is exactly $F(q)^3$ because all three bubbles carry the same channel
momentum $q$ (the two lines in each bubble are $k$ and $q-k$).

**Proof of the count.** Choose the endpoint carrying the pair $\{p_1,p_2\}$ in $4$ ways,
the opposite endpoint in $3$ ways, and the order of the two middle vertices along the
path in $2$ ways: $4\cdot3\cdot2=24$ path structures. At the first endpoint assign the
two labeled external legs to distinct half-edges in $4\cdot3=12$ ways, and similarly
$12$ ways at the second endpoint. Pair the two remaining half-edges at the first
endpoint with two of the four half-edges at the first middle vertex:
$\binom42 2!=12$ ways. Pair the two remaining half-edges at the first middle vertex
with two of the four at the second middle vertex: $12$ ways. Finally pair the two
remaining half-edges of the second middle vertex with the two remaining half-edges of
the second endpoint: $2!=2$ ways. The product is $24\cdot12^4\cdot2$. Since
$24^4\cdot24=7\,962\,624=8\cdot995\,328$, the coefficient is $1/8$. $\square$

The same counting for an $n$-bubble chain gives $2^{-n}$ per channel (for $n=1$ the fish
coefficient $1/2$, for $n=2$ the double-bubble coefficient $1/4$, both archived; for
$n=3$ the value $1/8$ used here). With $F(q_i)=f(\varepsilon)\mu^{-2\varepsilon}
e^{-\varepsilon\ell_i}$, $q_i^2=\mu^2e^{\ell_i}$, and
$f(\varepsilon)=a_{-1}/\varepsilon+a_0+O(\varepsilon)$,
\[
-\frac{g_B^4}{8}f(\varepsilon)^3\sum_{i=1}^3e^{-3\varepsilon\ell_i}
=-g_B^4\left[
\frac{3a_{-1}^3}{8\varepsilon^3}
+\frac{9a_{-1}^2a_0-3a_{-1}^3\sum_i\ell_i}{8\varepsilon^2}
+O(\varepsilon^{-1})\right],
\]
which is (3.2). We do not claim that this isolated topology determines the complete
three-loop beta coefficient; it is an exact three-loop sub-sector identity.

---

## 6. What is proved, imported, and not claimed

**Proved in this report.**

1. The closed form $\Gamma(a)^3/\Gamma(3a)$ of the archived sunset Feynman-parameter
   integral (Lemma 1), and hence the gamma-function formula (2.8) for the massless
   two-loop sunset self-energy valid for all $0<s<1$.
2. The complete classification of three-loop (order $g^3$) tadpole-free two-point
   topologies at arbitrary $s$ and their exact Wick coefficients ($1/12$ and $1/4$).
3. The exact evaluation of the two resulting three-loop integrals: the $A$ topology
   is scaleless and vanishes identically in dimensional regularization; the $B$
   topology has the simple pole $R_s/\varepsilon$ with $R_s$ in (2.1).
4. The exact order-$g^3$ cancellation in the MS renormalized two-point function:
   \[
   \frac{R_s}{4}+2\hat z_{1,s}\left(-\frac{B_s(0)}{6}\right)=0
   \qquad(0<s<1),
   \]
   hence the three-loop MS field-strength renormalization constant vanishes in every
   fractional dimension of this family: $Z_\phi=1+O(g^4)$, and the order-$g^3$ MS
   anomalous dimension vanishes: $\gamma_\phi(g)=O(g^4)$. At the physical point
   $s=\frac34$ the two nonzero pieces are $-\frac{1}{120\pi^5}$ (topology B) and
   $+\frac{1}{120\pi^5}$ (coupling-counterterm insertion in the sunset).
5. The exact $I_2$ finite value $I_2(p)/p^{3/2}\to -1/(15\pi^3)$ at $s=\frac34$
   (from Lemma 2).
6. The exact three-loop bubble-chain four-point sub-sector (5.1), Wick coefficient
   $1/8$, and its leading Laurent poles (3.2).

**Imported (not claimed as new).**

* The archived one-loop fractional $\Phi^4_3$ classification, fish integral and
  $\beta_1=3/(4\pi^2)$ (`swarm_smy50crzj_m3`).
* The archived two-loop MS beta function, $Z_g$ through order $g^2$ (in particular
  $\hat z_1=3/(8\pi^2)$), the statement $Z_\phi=1+O(g^3)$, and the
  Feynman-parameter representation (1.8)--(1.9) of $I_2$ (`swarm_smy52f1ow_m3`). We
  evaluate the remaining integral, but do not re-prove the one- or two-loop beta
  functions.
* Standard one-loop integrals, Feynman parametrization, Beta/Gamma identities, Gauss
  summation, dimensional regularization/MS and the RG relation for $Z_\phi$; local
  $\varphi^4_4$ two-loop data as a calibration check.

**Not claimed / scope.**

* The complete three-loop beta coefficient $b_3$ at $s=\frac34$ is **not** computed:
  that requires all three-loop four-point topologies (including nested sunsets and
  overlapping divergences), whereas Theorem 3 covers only the bubble-chain sub-sector.
* The result $Z_\phi=1+O(g^4)$ is a statement about the **MS** renormalization
  constant, where all $Z$'s are pure pole series with no finite parts. We do not claim
  that the vanishing of the order-$g^3$ anomalous-dimension coefficient is
  scheme-independent; it is the exact MS value in the explicitly defined family
  $d=4s-2\varepsilon$.
* No statement about $\gamma_\phi$ at order $g^4$ (four loops) is made.
* No nonperturbative statement, no continuum construction, no rotation invariance of
  subsequential limits, no uniqueness of accumulation points and no full OS axiom check
  is claimed. The calculation is formal Euclidean perturbation theory in the massless
  MS scheme.
* At integer $s=1$ the $s\in(0,1)$ formula (2.4) does not apply because $\Gamma(-s)$
  has a pole and the integral structure is different; $s=1$ is used only for the
  consistency check of §4.4.

---

## 7. Numerical and symbolic verification

`verify.py` is deterministic (no randomness, no network, fixed mpmath precision and
fixed quadrature calls) and checks:

1. **Wick combinatorics.** Exhaustive enumeration of all pairings of vertex half-edges
   and external legs for $V=2,3$, $E=2$ reproduces the tadpole-free coefficients
   $1/6$ (sunset), $1/12$ (topology A), $1/4$ (topology B) and lists the three
   tadpole graphs (coefficients $1/4,1/8,1/8$). The chain coefficient is checked for
   $n=1,2,3$ to be $1/2,1/4,1/8$, and the explicit count $24\cdot12^4\cdot2$ gives
   $1/8$.
2. **Feynman-parameter identity.** Direct two-dimensional mpmath quadrature of the
   transformed simplex integral in Lemma 1 agrees with
   $\Gamma(a)^3/\Gamma(3a)$ at $a=3/4$ and $a=3/4-\varepsilon$ for several
   $\varepsilon$.
3. **One-loop kernel.** The closed form (3.8) agrees with direct Feynman-parameter
   quadrature of $K_s(p;\varepsilon)$ at $s=3/4$, $\varepsilon=0.05,0.1$, and at
   $s=1/2$.
4. **Pole limits and scaleless topology A.** The exact expressions give
   $\varepsilon I_B(p)/p^{2s}\to R_s$ at $s=3/4$ and $s=1/2$ for decreasing
   $\varepsilon$, with the expected $O(\varepsilon)$ residuals; and the topology-A
   exponent is symbolically checked to be $d-5s=-s-2\varepsilon$ with no external
   momentum, hence a vanishing massless scaleless integral in dimensional
   regularization.
5. **Exact constants and cancellation.** Symbolic/numeric checks verify
   $R_{3/4}=-1/(30\pi^5)$, $B_{3/4}(0)=-1/(15\pi^3)$,
   $\hat z_1=3/(8\pi^2)$, $I_2(p)/p^{3/2}\to -1/(15\pi^3)$,
   \[
   \frac{R_{3/4}}{4}+2\hat z_1\left(-\frac{B_{3/4}(0)}{6}\right)=0,
   \]
   and the local $\varphi^4_4$ double-pole consistency
   $c_{3,2}=b_1c_2/3=-1/(24A^3)$.
6. **Power counting and sign calibration.** Checks $D_s(V,4)$ at $s=3/4$ and the
   archived normalization $a_{-1}=1/(4\pi^2)$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
