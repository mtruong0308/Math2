# Two-loop MS beta function of the fractional $\Phi^4_3$ model at $s=3/4$

**Member:** m3 (swarm `smy52f1ow`, direction d3 / target Q3).  
**Date:** 26 December 2026.  
**Files:** `report.md`, `sources.md`, `verify.py`, `verify_output.txt`.

## 0. The result

We work in Euclidean space and consider the marginal fractional quartic scalar theory at $s=3/4$ in $d=3$. Its two-point function is the massless propagator
\[
G(k)=\frac{1}{(k^2)^{3/4}} ,
\]
which is the common ultraviolet symbol of both fractional kinetic models used in the archived one-loop report (`Model A` with inverse-sum covariance and `Model B` with fractional-power covariance at $m=0$). The mass parameter is set to zero in the ultraviolet subtraction: the MS beta function is mass independent, and the poles computed below are the $m\to0$ limits of the corresponding massive diagrams.

To define a sharp renormalization scheme we continue the dimension to
\[
d=3-2\varepsilon,\qquad s=\frac34\ \ \text{fixed},
\]
with loop measure $\int d^d k/(2\pi)^d$ and bare action
\[
S_B=\int d^dx\left[\frac12\phi_B(-\Delta)^{3/4}\phi_B+\frac{g_B}{4!}\phi_B^4\right],
\qquad [g_B]=2\varepsilon .
\]
In this family the quartic coupling is marginal exactly at $\varepsilon=0$ and has dimension $2\varepsilon$ for $\varepsilon\ne0$. Write
\[
g_B=\mu^{2\varepsilon} Z_g(\varepsilon,g)\,g,\qquad \phi_B=Z_\phi^{1/2}\phi ,
\]
and use minimal subtraction (MS): $Z_g$ and $Z_\phi$ are Laurent series in $\varepsilon^{-1}$ with no finite parts. Let
\[
\beta(g):=\lim_{\varepsilon\to0}\ \mu\frac{\partial g}{\partial\mu}\Big|_{g_B,\varepsilon}
\]
be the beta function of the dimensionless renormalized coupling at fixed bare coupling.

**Theorem (two-loop MS beta function).** In the MS scheme just specified, the one-loop fish and the two-loop four-point diagrams of the $s=3/4$ fractional $\Phi^4_3$ theory give
\[
Z_\phi=1+O(g^3),
\]
\[
Z_g(\varepsilon,g)
=1+\frac{3}{8\pi^2\varepsilon}\,g
+\left[\frac{9}{64\pi^4\varepsilon^2}
+\frac{3(\pi-2-4\log 2)}{32\pi^4\varepsilon}\right]g^2+O(g^3),
\]
and therefore
\[
\boxed{\ \beta(g)=\frac{3}{4\pi^2}\,g^2
+\frac{3(\pi-2-4\log2)}{8\pi^4}\,g^3+O(g^4)\ } .
\tag{0.1}
\]
Equivalently, with $b_1=\dfrac{3}{4\pi^2}$,
\[
\beta(g)=b_1g^2+\frac23\bigl(\pi-2-4\log2\bigr)b_1^2g^3+O(g^4),
\qquad
\frac23\bigl(\pi-2-4\log2\bigr)\approx-1.08681 .
\tag{0.2}
\]
The one-loop coefficient $b_1=3/(4\pi^2)$ agrees with the archived sharp-cutoff one-loop result of `swarm_smy50crzj_m3`. The two-loop coefficient $b_2=\frac{3(\pi-2-4\log2)}{8\pi^4}\approx-6.2789\times10^{-3}$ is negative in this MS scheme. As always in a renormalizable theory, $b_1$ is scheme independent while $b_2$ depends on the scheme; the boxed value is the exact MS value in the sharp scheme $d=3-2\varepsilon,\ s=3/4$.

Two further sharp statements are proved along the way:

* **No order-$g^2$ field renormalization.** The two-loop sunset self-energy at $s=3/4$ has no $1/\varepsilon$ pole in this scheme; its analytic expression contains the factor $\Gamma(3s-d)=\Gamma(-\frac34+2\varepsilon)$, which is finite at $\varepsilon=0$, and the remaining Feynman-parameter integral converges. Thus $Z_\phi=1$ through order $g^2$ (no order-$g^2$ anomalous dimension in MS).
* **Local cancellation at two loops.** The single pole of the two-loop four-point amplitude has a momentum-dependent piece proportional to $\sum_{i}\log(q_i^2/\mu^2)/\varepsilon$. It cancels exactly against the one-loop counterterm insertion from $Z_g$; the remainder is a momentum-independent pole, so a local $\phi^4$ counterterm suffices at two loops.

No literature-priority claim is made; see `sources.md` for the separation between archived inputs, classical facts, and the new two-loop calculation.

---

## 1. Conventions and the two-loop diagram content

### 1.1 Propagator and Feynman rules

For $d=3-2\varepsilon$ and $s=3/4$,
\[
G(k)=\frac{1}{(k^2)^s},\qquad s=\frac34,
\]
with every loop carrying the normalized measure
\[
\int\frac{d^dk}{(2\pi)^d}.
\]
The interaction vertex is $-g_B$; the 1PI four-point vertex is denoted $\Gamma_B^{(4)}$. At tree level $\Gamma_B^{(4)}=g_B$. All vertices are evaluated at generic Euclidean off-shell external momenta; the UV poles do not depend on the particular choice. For the coefficient of the quartic term in the 1PI effective action the standard alternating sign pattern is
\[
\Gamma_B^{(4)}
=g_B-\frac{g_B^2}{2}\sum_{\text{channels}}F(q)
+g_B^3\Big[\frac14\sum_{\text{channels}}F(q)^2+\frac12\sum_{\text{sunset graphs}}I_S\Big]+O(g_B^4),
\tag{1.1}
\]
as we verify below by Wick contraction counting. Here the three one-loop channels are labelled by
\[
q_1=p_1+p_2,\qquad q_2=p_1+p_3,\qquad q_3=p_1+p_4,
\]
with $p_1+p_2+p_3+p_4=0$, and we write $q_i^2$ for the Euclidean square. The one-loop fish and the two-loop sunset integral are
\[
F(q)=\int\frac{d^dk}{(2\pi)^d}\frac{1}{(k^2)^s((k-q)^2)^s},
\tag{1.2}
\]
\[
I_S(q,p)=\int\frac{d^dk}{(2\pi)^d}\frac{d^dl}{(2\pi)^d}
\frac{1}{(k^2)^s((q-k)^2)^s(l^2)^s((p+k-l)^2)^s}.
\tag{1.3}
\]

### 1.2 Which diagrams occur and with which weights

A connected 1PI four-point graph with $V$ quartic vertices has $E=4$ external legs, $I=2V-E/2=2V-2$ internal lines and $L=I-V+1=V-1$ loops. Its superficial degree in $d$ dimensions is
\[
D=dL-2sI.
\]
At $d=3$, $s=3/4$ this is
\[
D_{3}(V,4)=3(V-1)-\frac32(2V-2)=0,
\]
independently of $V$: every four-point graph is logarithmically divergent by power counting, while graphs with $E\ge6$ have $D_3(V,E)=3-\frac34E<0$ and two-point graphs have $D_3(V,2)=\frac32$. This is the archived one-loop power-counting classification; we only use its four-point consequence.

At order $g_B^3$ ($V=3$) there are exactly two tadpole-free 1PI topologies:

1. **Double-bubble (chain) graphs.** External legs are paired on two end vertices, each connected to a central vertex by two lines. There are $3$ pairings of the four external legs, each with symmetry factor $4$, hence coefficient $1/4$ in (1.1). Its momentum integral factorizes:
   \[
   I_{DB}(q)=\int\frac{d^dk\,d^dl}{(2\pi)^{2d}}
   \frac{1}{(k^2)^s((q-k)^2)^s(l^2)^s((q+l)^2)^s}
   =F(q)^2 .
   \tag{1.4}
   \]
   Here $q$ is the momentum transfer between the two end vertices (a channel momentum). Equation (1.4) follows by changing $l\to -q-l$ in the second factor; the two bubbles share only the fixed channel momentum $q$.
2. **Sunset (wineglass) graphs.** One vertex carries two external legs (momentum transfer $q$), and the remaining two external legs sit one on each of the other two vertices, which are joined by two internal lines. There are $6=\binom42$ choices of the pair of external legs at the two-leg vertex, each with symmetry factor $2$ and coefficient $1/2$ in (1.1). The integral is (1.3), with $q$ the momentum entering the two-leg vertex and $p$ one of the two single external momenta. Swapping the two single-leg vertices is a graph automorphism, so the exact integral is symmetric in the two remaining external momenta.

The Wick-contraction counts underlying these coefficients are elementary and are reproduced deterministically in `verify.py`:
\[
\begin{array}{c|c|c|c}
\text{graph} & \#\text{canonical graphs} & N/(4!^V V!) & \text{coefficient}\\ \hline
V=2\ \text{fish} & 3 & 0.5 & 1/2\\
V=3\ \text{double bubble} & 3 & 0.25 & 1/4\\
V=3\ \text{sunset} & 6 & 0.5 & 1/2
\end{array}
\]
with alternating signs $(-1)^{V+1}$ in $\Gamma^{(4)}$, i.e. $+$ for the tree, $-$ at one loop and $+$ at two loops.

**Tadpole self-loop graphs.** If self-loop edges are allowed in the Wick enumeration, there are three further 1PI four-point graphs at order $g_B^3$, each with coefficient $1/2$: two vertices carrying the external pairs are joined to each other and to a third vertex carrying a self-loop (a tadpole insertion on the internal line of a one-loop fish). Every such graph contains the massless tadpole factor
\[
T=\int\frac{d^dl}{(2\pi)^d}\frac1{(l^2)^s}.
\]
In dimensional regularization with massless propagators this scaleless integral is set to zero (equivalently, the graph is a mass-counterterm insertion and has no coupling-counterterm pole in the mass-independent MS scheme). We therefore omit the three tadpole graphs from (1.1); `verify.py` counts them separately. The same remark applies at order $g_B^2$ to the two-point graph containing a tadpole self-loop, which is also scaleless and vanishes in the massless MS scheme.

---

## 2. One-loop fish in $d=3-2\varepsilon$

**Lemma 1 (one-loop fish).** For $d=3-2\varepsilon$, $s=3/4$ and generic Euclidean $q\ne0$,
\[
F(q;\varepsilon)
=\frac{(4\pi)^{-d/2}\Gamma(\frac34-\varepsilon)^2\Gamma(\varepsilon)}
{\Gamma(\frac34)^2\Gamma(\frac32-2\varepsilon)}\;(q^2)^{-\varepsilon}
=:f(\varepsilon)(q^2)^{-\varepsilon}.
\tag{2.1}
\]
As $\varepsilon\to0$,
\[
f(\varepsilon)=\frac{a_{-1}}{\varepsilon}+a_0+O(\varepsilon),
\qquad
a_{-1}=\frac{1}{4\pi^2},
\qquad
a_0=\frac{1}{4\pi^2}\bigl(\log\pi-\gamma-\pi+4\log2+4\bigr).
\tag{2.2}
\]

**Proof.** The standard one-loop two-propagator integral in $d$ dimensions,
\[
\int\frac{d^dk}{(2\pi)^d}\frac{1}{(k^2)^a((k-q)^2)^b}
=\frac{(4\pi)^{-d/2}(q^2)^{d/2-a-b}\Gamma(\frac d2-a)\Gamma(\frac d2-b)
\Gamma(a+b-\frac d2)}
{\Gamma(a)\Gamma(b)\Gamma(d-a-b)},
\tag{2.3}
\]
follows from Feynman parameters and the Gaussian integral
$\int d^dk/(2\pi)^d\,(k^2+\Delta)^{-A}=(4\pi)^{-d/2}\Gamma(A-d/2)\Delta^{d/2-A}/\Gamma(A)$.
At $a=b=s=3/4$, $d=3-2\varepsilon$, we have
\[
\frac d2-s=\frac34-\varepsilon,\qquad a+b-\frac d2=\varepsilon,\qquad d-a-b=\frac32-2\varepsilon,
\]
which gives (2.1). For the expansion, insert
\[
(4\pi)^{-d/2}=(4\pi)^{-3/2}(1+\varepsilon\log(4\pi)+O(\varepsilon^2)),
\]
\[
\Gamma(\tfrac34-\varepsilon)^2/\Gamma(\tfrac34)^2=1-2\varepsilon\psi(\tfrac34)+O(\varepsilon^2),
\]
\[
\Gamma(\tfrac32-2\varepsilon)
=\Gamma(\tfrac32)\bigl(1-2\varepsilon\psi(\tfrac32)+O(\varepsilon^2)\bigr),
\qquad
\Gamma(\varepsilon)=\frac1\varepsilon-\gamma+O(\varepsilon),
\]
and $\Gamma(3/2)=\sqrt\pi/2$, giving
\[
a_{-1}=\frac{(4\pi)^{-3/2}}{\Gamma(3/2)}=\frac{1}{4\pi^2},
\]
\[
a_0=a_{-1}\bigl[\log(4\pi)-\gamma-2\psi(\tfrac34)+2\psi(\tfrac32)\bigr].
\]
Using
\[
\psi(\tfrac34)=-\gamma+\frac\pi2-3\log2,\qquad
\psi(\tfrac32)=-\gamma-2\log2+2,
\tag{2.4}
\]
gives the quoted $a_0=\frac{1}{4\pi^2}(\log\pi-\gamma-\pi+4\log2+4)$. $\square$

**Remark (archived one-loop check).** At $\varepsilon\to0$ the pole $a_{-1}/\varepsilon=1/(4\pi^2\varepsilon)$ corresponds, under $1/\varepsilon\leftrightarrow2\log\Lambda$, to the archived sharp-cutoff coefficient $\frac{1}{2\pi^2}\log\Lambda$; with the three channels and factor $1/2$ this gives the archived one-loop beta coefficient $3/(4\pi^2)$. In particular our normalization and sign convention are the same as in the archived report.

---

## 3. The two-loop sunset integral

**Lemma 2 (factorization of the sunset integral).** Write $d=3-2\varepsilon=4s-2\varepsilon$ with $s=3/4$. For generic Euclidean momenta $q\ne0$, $p\ne0$ with $q+p\ne0$,
\[
I_S(q,p;\varepsilon)=f(\varepsilon)\,K(q,p;\varepsilon),
\tag{3.1}
\]
where
\[
K(q,p;\varepsilon):=\int\frac{d^dk}{(2\pi)^d}
\frac{1}{(k^2)^s((q-k)^2)^s((p+k)^2)^\varepsilon}
\tag{3.2}
\]
has the exact Feynman-parameter representation
\[
K(q,p;\varepsilon)
=(4\pi)^{-d/2}\frac{\Gamma(2\varepsilon)}{\Gamma(s)^2\Gamma(\varepsilon)}
\int_{\Delta_2}dx\,dy\,dz\;
\frac{x^{s-1}y^{s-1}z^{\varepsilon-1}}{\bigl[y(1-y)q^2+z(1-z)p^2+2yz\,q\!\cdot\!p\bigr]^{2\varepsilon}},
\tag{3.3}
\]
with $\Delta_2=\{x,y,z\ge0,\ x+y+z=1\}$.

**Proof.** Integrating over $l$ in (1.3) at fixed $k$ and setting $P=p+k$,
\[
\int\frac{d^dl}{(2\pi)^d}\frac1{(l^2)^s((P-l)^2)^s}=F(P)
=f(\varepsilon)(P^2)^{-\varepsilon},
\]
by Lemma 1. This gives (3.1)--(3.2). For (3.3), use the Feynman identity
\[
\frac1{A^sB^sC^\varepsilon}
=\frac{\Gamma(2s+\varepsilon)}{\Gamma(s)^2\Gamma(\varepsilon)}
\int_{\Delta_2}dx\,dy\,dz\,x^{s-1}y^{s-1}z^{\varepsilon-1}
[xA+yB+zC]^{-(2s+\varepsilon)}
\]
with $A=k^2$, $B=(q-k)^2$, $C=(p+k)^2$. The quadratic form in $k$ is
\[
k^2+2k\cdot(-yq+zp)+yq^2+zp^2,
\]
so after shifting $k$ its constant term is
\[
\Delta(x,y,z)=y(1-y)q^2+z(1-z)p^2+2yz\,q\!\cdot\!p .
\]
The Gaussian momentum integral
\[
\int\frac{d^dk}{(2\pi)^d}\,\bigl[(k+a)^2+\Delta\bigr]^{-(2s+\varepsilon)}
=(4\pi)^{-d/2}\frac{\Gamma(2s+\varepsilon-\frac d2)}{\Gamma(2s+\varepsilon)}
\Delta^{\frac d2-2s-\varepsilon}
\]
has $2s+\varepsilon-\frac d2 = 2\varepsilon$ and $\frac d2-2s-\varepsilon=-2\varepsilon$; the $\Gamma(2s+\varepsilon)$ factors cancel and (3.3) follows. $\square$

**Lemma 3 (expansion of the sunset poles).** For $d=3-2\varepsilon$, $s=3/4$, define
\[
k_{-1}:=\frac{1}{8\pi^2}.
\]
Then, with the variables $x=(1-z)u$, $y=(1-z)(1-u)$, the parameter integral in (3.3) has the expansion
\[
\int_{\Delta_2}dx\,dy\,dz\;
\frac{x^{s-1}y^{s-1}z^{\varepsilon-1}}{\Delta(x,y,z)^{2\varepsilon}}
=
\frac{B(s,s)}{\varepsilon}
+B(s,s)\Bigl[-\gamma-4\psi(s)+3\psi(2s)-2\log q^2\Bigr]+O(\varepsilon).
\tag{3.4}
\]
Consequently
\[
K(q,p;\varepsilon)=\frac{k_{-1}}{\varepsilon}
+k_{-1}\Bigl[\log\pi-\gamma-2\pi+8\log2+6-2\log q^2\Bigr]+O(\varepsilon),
\tag{3.5}
\]
where the $O(\varepsilon)$ term (and the finite term beyond the displayed part) may depend on $p$ and on the angle between $p$ and $q$, but the pole and the $q^2$-dependent finite part displayed in (3.5) are independent of $p$ and of the angle. Finally
\[
I_S(q,p;\varepsilon)
=\frac{1}{32\pi^4}\left[
\frac{1}{\varepsilon^2}
+\frac{2\log\pi-2\gamma-3\pi+12\log2+10-2\log q^2}{\varepsilon}
\right]+O(1),
\tag{3.6}
\]
where the $O(1)$ term may depend on $p$ and on $q\!\cdot\!p$.

**Proof.** Put $x=(1-z)u$, $y=(1-z)(1-u)$ in (3.3); the Jacobian is $1-z$ and
\[
\Delta(u,z)=(1-z)(1-u)\bigl[1-(1-z)(1-u)\bigr]q^2+z(1-z)p^2
+2(1-z)(1-u)z\,q\!\cdot\!p .
\]
Hence the parameter integral equals
\[
\int_0^1 dz\,z^{\varepsilon-1}(1-z)^{2s-1}
\int_0^1 du\,u^{s-1}(1-u)^{s-1}\Delta(u,z)^{-2\varepsilon}.
\tag{3.7}
\]
At $z=0$ one has $\Delta(u,0)=u(1-u)q^2$. Write $F(z,\varepsilon):=(1-z)^{2s-1}\int_0^1du\,u^{s-1}(1-u)^{s-1}\Delta(u,z)^{-2\varepsilon}$. Then
\[
\int_0^1 dz\,z^{\varepsilon-1}F(z,\varepsilon)
=\frac{F(0,\varepsilon)}{\varepsilon}
+\int_0^1 dz\,z^{\varepsilon-1}\bigl[F(z,\varepsilon)-F(0,\varepsilon)\bigr]dz .
\]
The second term tends to $\int_0^1 z^{-1}[F(z,0)-F(0,0)]dz$ as $\varepsilon\to0$; since
$F(z,0)=(1-z)^{2s-1}B(s,s)$, this equals
\[
B(s,s)\int_0^1\frac{(1-z)^{2s-1}-1}{z}\,dz
=B(s,s)\bigl(-\gamma-\psi(2s)\bigr).
\]
For the first term,
\[
F(0,\varepsilon)=(q^2)^{-2\varepsilon}B(s-2\varepsilon,s-2\varepsilon)
=B(s,s)\Bigl[1+\varepsilon\bigl(-2\log q^2-4\psi(s)+4\psi(2s)\bigr)+O(\varepsilon^2)\Bigr],
\]
so
\[
\frac{F(0,\varepsilon)}{\varepsilon}
=\frac{B(s,s)}{\varepsilon}
+B(s,s)\bigl(-2\log q^2-4\psi(s)+4\psi(2s)\bigr)+O(\varepsilon).
\]
Adding the two contributions gives (3.4). For the prefactor in (3.3),
\[
(4\pi)^{-d/2}\frac{\Gamma(2\varepsilon)}{\Gamma(s)^2\Gamma(\varepsilon)}
=\frac{(4\pi)^{-2s}}{2\Gamma(s)^2}\bigl(1+\varepsilon(\log4\pi-\gamma)+O(\varepsilon^2)\bigr),
\]
because $\Gamma(2\varepsilon)/\Gamma(\varepsilon)=\frac12(1-\gamma\varepsilon+O(\varepsilon^2))$ and $d/2=2s-\varepsilon$. Multiplying by (3.4) and using
$(4\pi)^{-2s}B(s,s)/(2\Gamma(s)^2)=(4\pi)^{-2s}/(2\Gamma(2s))=k_{-1}$ gives (3.5). Finally, from Lemma 1,
\[
f(\varepsilon)=\frac{a_{-1}}{\varepsilon}+a_0+O(\varepsilon),
\qquad
a_{-1}=\frac{1}{4\pi^2}=2k_{-1};
\]
then $I_S=fK$ gives
\[
I_S=\frac{a_{-1}k_{-1}}{\varepsilon^2}
+\frac{k_{-1}\bigl(a_{-1}C_f+a_{-1}C_k-2a_{-1}\log q^2\bigr)}{\varepsilon}+O(1),
\]
where $C_f=\log4\pi-\gamma-2\psi(s)+2\psi(2s)$ (with $a_0=a_{-1}C_f$) and $C_k=\log4\pi-2\gamma-4\psi(s)+3\psi(2s)$. At $s=3/4$, $a_{-1}=1/(4\pi^2)$, $k_{-1}=1/(8\pi^2)$, $a_{-1}k_{-1}=1/(32\pi^4)$, and
\[
C_f+C_k=2\log\pi-2\gamma-3\pi+12\log2+10,
\]
which gives (3.6). $\square$

**Remark (kinematic independence of the poles).** Equations (3.4)--(3.6) are the key simplification of the two-loop calculation: the pole part of every sunset graph depends on its external momenta only through the channel square $q^2$. In particular, for the six sunset graphs of (1.1) the pairs $\{12\}$ and $\{34\}$ both have $q^2=(p_1+p_2)^2$ and hence the same pole part; similarly for $\{13\},\{24\}$ and $\{14\},\{23\}$. Summing the six graphs therefore gives (for the polar part)
\[
\frac12\sum_{\text{sunset}}I_S(q,p)
=\sum_{i=1}^3 I_S(q_i,p_i)\quad\text{(polar part)},
\tag{3.8}
\]
where $q_1^2,q_2^2,q_3^2$ are the three channel invariants. The finite $O(1)$ parts need not be independent of the remaining momentum, and we will never use them for the beta function.

---

## 4. Renormalization constants and the two-loop beta function

### 4.1 The two-point function at order $g^2$ and $Z_\phi$

At order $g_B^2$ the two-point 1PI function receives the sunset self-energy and a tadpole-insertion graph (coefficient $1/4$); the latter contains a massless tadpole and vanishes in dimensional regularization, so in the massless MS scheme
\[
\Gamma_B^{(2)}(p)=p^{2s}-\frac{g_B^2}{6}I_2(p)+O(g_B^3),
\tag{4.1}
\]
where
\[
I_2(p)=\int\frac{d^dk\,d^dl}{(2\pi)^{2d}}
\frac1{(k^2)^s(l^2)^s((p-k-l)^2)^s}.
\]
A Feynman-parameter calculation (with $A=3s$ and two loop measures) gives
\[
I_2(p)=(4\pi)^{-d}\frac{\Gamma(3s-d)}{\Gamma(s)^3}\,
p^{2(d-3s)}
\int_{\Delta_2}\frac{(xyz)^{s-1}(xyz)^{d-3s}}
{(xy+xz+yz)^{3d/2-3s}}\,dx\,dy\,dz .
\tag{4.2}
\]
At $s=3/4$, $d=3-2\varepsilon$, one has $3s-d=-\frac34+2\varepsilon$, so $\Gamma(3s-d)$ is finite at $\varepsilon=0$. The parameter integral in (4.2) is also convergent at $\varepsilon=0$: at a corner, say $x,y\sim r$, $z\sim1$, the integrand behaves as $r^{-1/4}(\text{up to }O(\varepsilon))$, which is integrable in $dr$; along an edge $x\to0$ it behaves as $x^{1/2+O(\varepsilon)}$. Thus $I_2(p)$ has no $1/\varepsilon$ pole at $g_B^2$. Consequently, in MS,
\[
Z_\phi=1+O(g^3),
\tag{4.3}
\]
so no field-strength counterterm is needed through order $g^2$.

### 4.2 The coupling renormalization constant

Let
\[
\ell_i:=\log\frac{q_i^2}{\mu^2}\qquad(i=1,2,3)
\]
be the dimensionless channel logarithms, and write
\[
\Gamma_B^{(4)}=g_B-\frac{g_B^2}{2}\sum_{i=1}^3F(q_i)
+g_B^3\,\Gamma_2+O(g_B^4),
\tag{4.4}
\]
with
\[
\Gamma_2=\frac14\sum_{i=1}^3F(q_i)^2
+\frac12\sum_{\text{6 sunset graphs}}I_S(q,p).
\tag{4.5}
\]
From Lemma 1,
\[
F(q_i)=f(\varepsilon)(q_i^2)^{-\varepsilon}
=f(\varepsilon)\mu^{-2\varepsilon}e^{-\varepsilon\ell_i},
\qquad
F(q_i)^2=f(\varepsilon)^2\mu^{-4\varepsilon}e^{-2\varepsilon\ell_i}.
\]
From Lemma 3, for the polar part of the sunset graphs we may use (3.8). Since $I_S$ scales with $q^{-4\varepsilon}$ in its polar part, after replacing $\log q_i^2$ by $\log\mu^2+\ell_i$ and multiplying by $\mu^{4\varepsilon}$ we obtain the scaled polar expansion
\[
\widehat\Gamma_2:=\mu^{4\varepsilon}\Gamma_2\Big|_{\text{polar}}
=\frac{1}{64\pi^4}\left\{ \frac{9}{\varepsilon^2}
+\frac{18\log\pi-18\gamma-24\pi+96\log2+84
-6(\ell_1+\ell_2+\ell_3)}{\varepsilon}\right\}+O(1).
\tag{4.6}
\]
Let us show (4.6) explicitly. Each channel contributes $(1/4)F^2+I_S$. Using Lemma 1 and Lemma 3 (with $q^2$ replaced by $\mu^2e^{\ell}$ and including the $\mu^{4\varepsilon}$ factor), a direct expansion gives, per channel,
\[
\frac{1}{64\pi^4}\left\{
\frac{3}{\varepsilon^2}
+\frac{6\log\pi-6\gamma-8\pi+32\log2+28-6\ell_i}{\varepsilon}
\right\}+O(1).
\]
Summing over $i=1,2,3$ yields (4.6). (The $\mu$-dependence cancels because the double-pole coefficient of $\Gamma_2$ is $9/(64\pi^4)$ and $\mu^{4\varepsilon}=1+4\varepsilon\log\mu+\dots$; the explicit cancellation is visible in the proof of (4.6).)

Now impose the MS renormalization. Write
\[
Z_g=1+z_1(\varepsilon)g+z_2(\varepsilon)g^2+\dots,
\qquad
z_1=\frac{a_1}{\varepsilon},\qquad
z_2=\frac{z_{2,2}}{\varepsilon^2}+\frac{z_{2,1}}{\varepsilon},
\]
and use $\Gamma_R^{(4)}=Z_\phi^2\Gamma_B^{(4)}=Z_\phi^2\Gamma_B^{(4)}(g_B)$ with $g_B=\mu^{2\varepsilon}Z_g g$. Since $Z_\phi=1+O(g^3)$ by (4.3), it does not contribute through order $g^3$. Substituting (4.4) and collecting powers of $g$:
\[
\Gamma_R^{(4)}
=\mu^{2\varepsilon}\Big\{
g + g^2\Big[z_1-\frac12 f(\varepsilon)\sum_{i=1}^3e^{-\varepsilon\ell_i}\Big]
+g^3\Big[z_2-z_1f(\varepsilon)\sum_{i=1}^3e^{-\varepsilon\ell_i}
+\widehat\Gamma_2\Big]+O(g^4)\Big\}.
\tag{4.7}
\]

**Order $g^2$.** The pole of (4.7) at order $g^2$ cancels iff
\[
z_1=\frac32\,a_{-1}\,\frac1\varepsilon=\frac{3}{8\pi^2\varepsilon},
\qquad
a_1:=\frac{3}{8\pi^2}.
\tag{4.8}
\]
(The finite term of $z_1$ is zero in MS.)

**Order $g^3$.** Let us expand the three terms in the bracket of (4.7). First,
\[
z_1f(\varepsilon)\sum_{i=1}^3e^{-\varepsilon\ell_i}
=\left(\frac{a_1}{\varepsilon}\right)
\left(\frac{a_{-1}}{\varepsilon}+a_0+O(\varepsilon)\right)
\left(3-\varepsilon\sum_i\ell_i+O(\varepsilon^2)\right).
\]
Using $a_1=\frac32a_{-1}$, this gives
\[
z_1f(\varepsilon)\sum_i e^{-\varepsilon\ell_i}
=\frac{9}{2}\frac{a_{-1}^2}{\varepsilon^2}
+\frac{1}{\varepsilon}\left[
-\frac32a_{-1}^2\sum_i\ell_i+\frac92a_{-1}a_0
\right]+O(1).
\tag{4.9}
\]
Now insert (4.6), using $a_{-1}=1/(4\pi^2)$ (so $a_{-1}^2=1/(16\pi^4)$) and
$a_0=a_{-1}C_f$ with $C_f=\log\pi-\gamma-\pi+4\log2+4$. The bracket in (4.7) is
\[
z_2-z_1f(\varepsilon)\sum_i e^{-\varepsilon\ell_i}+\widehat\Gamma_2 .
\]
Its double pole cancels iff
\[
z_{2,2}-\frac{9}{2}a_{-1}^2+\frac{9}{64\pi^4}=0
\quad\Longrightarrow\quad
z_{2,2}=\frac{9}{2}\frac{1}{16\pi^4}-\frac{9}{64\pi^4}
=\frac{9}{64\pi^4}=a_1^2,
\tag{4.10}
\]
in agreement with the standard MS structure $z_{2,2}=a_1^2$.

The momentum-dependent single poles are
\[
+\frac32a_{-1}^2\sum_i\ell_i/\varepsilon
\quad\text{from }-z_1f(\varepsilon)\sum_i e^{-\varepsilon\ell_i},
\qquad
-\frac{6}{64\pi^4}\sum_i\ell_i/\varepsilon
=-\frac{3}{32\pi^4}\sum_i\ell_i/\varepsilon
\quad\text{from }\widehat\Gamma_2,
\]
and since $\frac32a_{-1}^2=\frac32\cdot\frac{1}{16\pi^4}=\frac{3}{32\pi^4}$, they cancel identically. For the momentum-independent $1/\varepsilon$ terms, using (4.9) and (4.6),
\[
-\frac{9}{2}a_{-1}a_0+\frac{18\log\pi-18\gamma-24\pi+96\log2+84}{64\pi^4}
=-\frac{3(\pi-2-4\log2)}{32\pi^4},
\]
because the left side equals
\[
\frac{1}{32\pi^4}\Bigl[-9(\log\pi-\gamma-\pi+4\log2+4)
+\tfrac12(18\log\pi-18\gamma-24\pi+96\log2+84)\Bigr]
=-\frac{3(\pi-2-4\log2)}{32\pi^4}.
\]
Thus the remaining momentum-independent pole in the bracket of (4.7) is
$-\frac{3(\pi-2-4\log2)}{32\pi^4}\frac1\varepsilon$, and MS requires
\[
z_{2,1}=+\frac{3(\pi-2-4\log2)}{32\pi^4}
=\frac{3}{2}a_{-1}^2\bigl(\gamma+2\psi(\tfrac34)-\psi(\tfrac32)\bigr).
\tag{4.11}
\]
This proves the displayed expansion of $Z_g$ in Theorem 0.

### 4.3 From $Z_g$ to the beta function

Let $\beta(g)=-2\varepsilon g+\beta_2g^2+\beta_3g^3+\dots$ and differentiate $g_B=\mu^{2\varepsilon}Z_g(\varepsilon,g)g$ at fixed $g_B$:
\[
0=2\varepsilon+\beta(g)\left(\frac1g+\frac{\partial_g Z_g}{Z_g}\right).
\]
Equivalently, if $Z_g=1+\frac{a_1}{\varepsilon}g+\bigl(\frac{z_{2,2}}{\varepsilon^2}+\frac{z_{2,1}}{\varepsilon}\bigr)g^2+\dots$, then
\[
\beta_2=2a_1=\frac{3}{4\pi^2},
\]
and
\[
\beta_3=4\Big(z_{2,2}-a_1^2\Big)\frac1\varepsilon+4z_{2,1}.
\]
The double-pole consistency $z_{2,2}=a_1^2$ removes the $1/\varepsilon$ term, leaving
\[
\beta_3=4z_{2,1}
=\frac{3(\pi-2-4\log2)}{8\pi^4}.
\tag{4.12}
\]
Here we used $\frac32a_{-1}^2\cdot4=4\cdot\frac{3}{32\pi^4}=\frac{3}{8\pi^4}$ and the bracket $\gamma+2\psi(3/4)-\psi(3/2)=\pi-2-4\log2$, which follows from (2.4):
\[
\gamma+2\Bigl(-\gamma+\frac\pi2-3\log2\Bigr)
-\Bigl(-\gamma-2\log2+2\Bigr)
=\pi-4\log2-2.
\]
Taking $\varepsilon\to0$ gives (0.1)--(0.2). $\square$

---

## 5. Calibration against local $\varphi^4_4$ and consistency checks

The same algebra, written for general fixed $s$ with $d=4s-2\varepsilon$, gives the formal identity
\[
\beta(g)=3a_{-1}g^2+6a_{-1}^2\bigl(\gamma+2\psi(s)-\psi(2s)\bigr)g^3+O(g^4),
\qquad a_{-1}=\frac{(4\pi)^{-2s}}{\Gamma(2s)} .
\tag{5.1}
\]
We use (5.1) only as an algebraic consistency check at the two values $s=3/4$ (our case) and $s=1$ (local $\varphi^4_4$, where an additional field-renormalization contribution is present). At $s=3/4$, $a_{-1}=1/(4\pi^2)$ and $\gamma+2\psi(3/4)-\psi(3/2)=\pi-2-4\log2$, so (5.1) reduces to (0.1).

As a nontrivial check of the combinatorics and the Feynman-parameter calculations, take the local case $s=1$, $d=4-2\varepsilon$. Then $a_{-1}=1/(16\pi^2)$ and (5.1) without field renormalization gives $6a_{-1}^2(\gamma+2\psi(1)-\psi(2))=-6a_{-1}^2$. In $d=4-2\varepsilon$ the two-point sunset does have a pole: from (4.2) with $s=1$,
\[
I_2(p)=(4\pi)^{-d}\Gamma(-1+2\varepsilon)\frac{p^2}{\Gamma(1)^3}
\int_{\Delta_2}\frac{xyz}{(xy+xz+yz)^3}dx\,dy\,dz+O(\varepsilon),
\]
and the parameter integral is exactly
\[
J_0:=\int_{\Delta_2}\frac{xyz}{(xy+xz+yz)^3}dx\,dy\,dz=\frac12 .
\]
(Indeed, putting $x=(1-z)u$, $y=(1-z)(1-u)$ and integrating $z$ first with $w=u(1-u)$ gives
$\int_0^1\!\frac{z\,dz}{[z+(1-z)w]^3}=\frac{1}{2w}$, hence $J_0=\frac12\int_0^1\frac{w}{w}\,du=\frac12$.)
Hence $I_2(p)=-\frac{p^2}{4\varepsilon(4\pi)^4}+O(1)$. Using the $1/6$ Wick factor in (4.1) and $\Gamma_R^{(2)}=Z_\phi\Gamma_B^{(2)}$ gives
\[
Z_\phi=1-\frac{g^2}{24\varepsilon(4\pi)^4}+O(g^2\varepsilon^0,g^3).
\]
In $\Gamma_R^{(4)}=Z_\phi^2\Gamma_B^{(4)}$ the term $2c_\phi g^2/\varepsilon$ with $c_\phi=-a_{-1}^2/24$ adds $-8c_\phi=+\frac13a_{-1}^2$ to $\beta_3$, producing
\[
\beta_3^{\text{local}}=-6a_{-1}^2+\frac13a_{-1}^2
=-\frac{17}{3}a_{-1}^2
=-\frac{17}{3(16\pi^2)^2},
\]
which is exactly the standard two-loop $\varphi^4_4$ beta function coefficient. This validates every factor of $2$, all signs and all channel symmetry factors used in the fractional computation.

For the fractional case $s=3/4$, the $s\mapsto3/4$ specialization was also checked against direct Feynman-parameter quadrature of the two-loop sunset kernel $K(q,p;\varepsilon)$ at several small $\varepsilon$ and several kinematic points: the pole $k_{-1}/\varepsilon$ and the $p$-independent finite part $k_{-1}[\log\pi-\gamma-2\pi+8\log2+6-2\log q^2]$ are confirmed; the $O(\varepsilon)$ remainder has the expected dependence on the angle between $p$ and $q$. The details and deterministic tolerances are in `verify.py`.

---

## 6. Sharp statements, scope, and limitations

1. **Proved.** In the MS scheme defined by $d=3-2\varepsilon$ with $s=3/4$ fixed and $g_B=\mu^{2\varepsilon}Z_g g$:
   - the two-loop coupling renormalization constant is as displayed in Theorem 0;
   - $\beta(g)=\frac{3}{4\pi^2}g^2+\frac{3(\pi-2-4\log2)}{8\pi^4}g^3+O(g^4)$;
   - $Z_\phi=1+O(g^3)$ (no order-$g^2$ anomalous dimension);
   - the momentum-dependent single pole cancels between sunset graphs and the one-loop counterterm insertion, so local renormalizability holds through two loops.
2. **Relation to archived result.** The one-loop coefficient $3/(4\pi^2)$ is the same as the archived sharp-cutoff one-loop coefficient of `swarm_smy50crzj_m3`; we do not re-prove the archived one-loop statement, but use it as a normalization check. The two-loop coefficient is new in this report.
3. **Scheme dependence.** The two-loop coefficient $b_2$ is not universal: it depends on the renormalization scheme. The boxed number is the exact MS value for the explicitly specified analytic family $d=3-2\varepsilon$, $s=3/4$ fixed. The one-loop coefficient $b_1=3/(4\pi^2)$ is universal and agrees with the cutoff computation.
4. **Not claimed.** Nothing here proves rotation invariance of subsequential limits of constructive fractional $\Phi^4_3$ measures, uniqueness of accumulation points, a nonperturbative continuum construction, or the full Osterwalder--Schrader axiom set at two loops. The calculation is perturbative (two-loop 1PI diagrams in the massless MS scheme) and does not assert the absence of nonperturbative effects. No claim of literature priority is made.
5. **Models A and B.** At $m=0$ both archived fractional kinetic models have the same propagator $(k^2)^{-3/4}$; hence the ultraviolet poles and the MS beta function computed here are identical for both. Differences between the two models appear only in finite mass-dependent parts, which do not affect the MS beta function.
