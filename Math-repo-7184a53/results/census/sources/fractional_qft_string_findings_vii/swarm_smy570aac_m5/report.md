# Three-loop linearized anisotropic mixing in fractional $\Phi^4_3$: the exact $V=3$ coefficient at $s=\frac{11}{12}$

**Swarm `smy570aac`, member `m5`, direction `d7` (interacting fractional QFT / operator mixing).**

**Status.** Complete analytic proof of Theorem 1 and Proposition 2 below, with a
deterministic verification script `verify.py` whose saved output `verify_output.txt`
ends in `ALL CHECKS PASSED`. The imported classical/archived inputs are listed in §1
and in `sources.md`; the new content is separated in §5.

---

## 0. Summary of the result

Work in $d=3$ with the canonical fractional $\Phi^4$ action
$$
S(\varphi)=\int_{\mathbb R^3}\Big[\frac12\,\varphi\,K_0(-i\nabla)\varphi
+\frac{u}{4!}\,\varphi^4\Big]dx,\qquad K_0(p)=|p|^{2s},\qquad \frac34<s\le 1,
\tag{0.1}
$$
and Fourier convention $\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx$,
$f(x)=\int \frac{d\xi}{(2\pi)^3}e^{ix\cdot\xi}\widehat f(\xi)$. Put
$$
\delta:=4s-3,\qquad H_4(p)=\sum_{i=1}^3 p_i^4-\frac35|p|^4=|p|^4h_4(\hat p).
\tag{0.2}
$$
Perturb the kinetic kernel by the DGR lattice-harmonic direction
$K(p)=|p|^{2s}+h\,|p|^{2s+2}h_4(\hat p)=|p|^{2s}+h\,|p|^{2s-2}H_4(p)$ and expand
the Euclidean 1PI two-point function $\Gamma^{(2)}(p)=K(p)+\Sigma(p)$ to first order
in $h$ and order $u^V$:
$$
\delta\Sigma(p)\big|_{O(h)}=\sum_{V\ge 2}u^V h\,I_V(s)\,|p|^{\rho_V}h_4(\hat p),
\qquad \rho_V:=2s+2-V\delta .
\tag{0.3}
$$
For $V=2$ the archived computation gives $I_2(s)=\frac12 K(2s+2,s)$ (in particular
$I_2(1)=\frac1{448\pi^2}$), where [`smy4pcj4c/m2`] gave the exact two-loop kernel $K(\rho,s)$. For $V\ge3$ the
coefficients $I_V(s_V)$ at the marginal points $s_V:=\frac34+\frac1{2V}$ (defined by
$\rho_V=2s$) were explicitly left uncomputed in [`smy4pcj4c/m2`, Cor. 3.3 and §5]
and [`smy4re7kw/m4`, §6]. This report settles the first open case.

> **Theorem 1 (three-loop coefficient at $s_3=\frac{11}{12}$).**
> In the convention (0.3) and in dimensional/analytic regularization (massless
> scaleless integrals vanish), for $V=3$ and $s_3=\frac{11}{12}$ (so $\delta=\frac23$,
> $\rho_3=2s_3=\frac{11}{6}$) the coefficient $I_3(s_3)$ is finite and equals
> $$
> \boxed{\begin{aligned}
> I_3\!\left(\frac{11}{12}\right)
> &=-\frac14\left(C_{AB}+4C_{AC}\right)\\
> &=-\frac{3012363\;2^{5/6}\,\Gamma(\frac16)\Gamma(\frac13)\Gamma(\frac7{12})^3}
> {1849893760\,\pi^{11/2}\,(\sqrt2+\sqrt6)\,\Gamma(\frac{11}{12})^3}\\
> &=-6.2713902984234469\ldots\times10^{-5}\neq0 .
> \end{aligned}}
> \tag{0.4}
> $$
> Equivalently, the three-loop linear response generates a nonzero marginal
> anisotropic kernel at $s=\frac{11}{12}$:
> $\delta\Sigma|_{u^3h}=u^3h\,I_3(\frac{11}{12})|p|^{11/6}h_4(\hat p)+O(|p|^{11/6}\text{ in other harmonics})$.

Here $C_{AB},C_{AC}$ are the positive constants (3.7) and (3.15) below, obtained from the
two marked-edge integrals of the unique non-vanishing three-loop 1PI topology. The
sign is negative; in particular no cancellation occurs at $V=3$.

**Proposition 2 (two-loop calibration).** The coordinate-space formula used below
reproduces exactly the archived two-loop coefficient $K(\rho,s)$ of
[`smy4pcj4c/m2`, Thm. 2.2] for every $\rho,s$ in the meromorphic domain; at
$s=1,\rho=4$ it gives $I_2(1)=\frac1{2}K(4,1)=\frac1{448\pi^2}$. This is proved in
§3.1 and checked symbolically in `verify.py`.

---

## 1. Imported inputs and conventions

The following are imported, not claimed here.

1. **Harmonic Fourier calculus** [`smy4pcj4c/m2`, Lemmas 1.1–1.2]:
   for $H_4(p)=|p|^4h_4(\hat p)$ as in (0.2), define for $\lambda\in\mathbb C$
   $$
   D(\lambda):=\lambda(\lambda-2)(\lambda-4)(\lambda-6),\qquad
   c_3(\lambda):=\pi^{3/2}2^{3-\lambda}\frac{\Gamma(\frac{3-\lambda}{2})}{\Gamma(\frac{\lambda}{2})}.
   \tag{1.1}
   $$
   Then as tempered distributions (analytic continuation away from Gamma poles)
   $$
   \mathcal F^{-1}\!\big(|p|^{-\lambda}\big)(x)=\frac{1}{(2\pi)^3}c_3(\lambda)|x|^{\lambda-3},
   \qquad
   \mathcal F\!\big(H_4(x)|x|^{-\beta}\big)(p)=c_3(\beta)D(\beta-3)H_4(p)|p|^{\beta-11}.
   \tag{1.2}
   $$
2. **Riesz convolution (classical).** In $d=3$, for exponents away from poles,
   $$
   \int_{\mathbb R^3}|z-a|^{-p}|z-b|^{-q}\,dz
   =R(p,q)\,|a-b|^{3-p-q},
   \tag{1.3}
   $$
   with
   $$
   R(p,q)=\pi^{3/2}\,
   \frac{\Gamma(\frac{3-p}{2})\Gamma(\frac{3-q}{2})\Gamma(\frac{p+q-3}{2})}
   {\Gamma(\frac p2)\Gamma(\frac q2)\Gamma(\frac{6-p-q}{2})}.
   \tag{1.4}
   $$
   In particular $R(p,p)=\pi^{3/2}\Gamma(\frac{3-p}{2})^2\Gamma(p-\frac32)/
   [\Gamma(\frac p2)^2\Gamma(3-p)]$.
3. **Archived two-loop result** [`smy4pcj4c/m2`, Thm. 2.2, Cor. 3.3]: with
   $\delta=4s-3$, the linearized self-energy from one insertion $C_0^2P_\rho$,
   $P_\rho(p)=|p|^{\rho}h_4(\hat p)$, is
   $$
   \Sigma^{(2)}_{P_\rho}(p)=\frac{u^2}{2}K(\rho,s)\,|p|^{\rho-2\delta}h_4(\hat p),
   \tag{1.5}
   $$
   and the DGR lattice-harmonic insertion has $\rho=2s+2$, giving
   $\rho_V=2s+2-V\delta$ and marginality at $s_V=\frac34+\frac1{2V}$.
   The single-insertion superficial degree is $D_V=\rho-V\delta$, and for
   $3/4<s\le1$ there is no anisotropic local counterterm at any order linear in $h$.
4. **Standard facts:** Wick combinatorial symmetry factors, Euclidean 1PI sign
   $(-1)^{V+1}$ for a two-point graph with $V$ quartic vertices, and the Gamma
   reflection/duplication identities. The graph count at $V=3$ is re-derived
   explicitly in §2.

---

## 2. The $V=3$ graph and its combinatorial weight

At order $u^3$ a 1PI two-point graph has $V=3$ quartic vertices, $E=2$ external
legs, $I=2V-1=5$ internal lines and $L=V=3$ loops. Work in analytic regularization,
where a massless tadpole $\int d^3k\,|k|^{-2s}$ is scaleless and vanishes.

* If both external legs attach to the same vertex, momentum conservation makes the
  graph independent of the external momentum $p$, so its harmonic $\ell=4$ part
  vanishes.
* If external legs attach to distinct vertices $A,B$ and a self-loop (tadpole) is
  present, the graph either is not 1PI (the edge joining the tadpole vertex to the
  rest is a bridge) or contains a scaleless tadpole factor; if the running
  $H_4$-insertion is on the tadpole loop, its angular average vanishes. Hence all
  such graphs contribute zero.
* With external legs at distinct $A,B$ and no self-loops, write $a,b,c$ for the
  numbers of edges $AB,BC,CA$ with $C$ the third vertex. The internal degrees are
  $\deg A=\deg B=3$, $\deg C=4$, so
  $$
  a+c=3,\qquad a+b=3,\qquad b+c=4
  \tag{2.1}
  $$
  whose unique solution is $(a,b,c)=(1,2,2)$.

Thus the unique contributing topology is the "bowtie": vertices $A,B$ carry one
external leg each, $AB$ is a single edge, and there are two parallel $AC$ edges and
two parallel $BC$ edges. Its automorphism group fixing the two exterior legs
permutes the two $AC$ edges and the two $BC$ edges independently, of order $4$, so
its Wick weight is $1/4$; the Euclidean sign at $V=3$ is $+1$. (These counts are
confirmed independently by enumerating all Wick pairings of $14$ fields in
`verify.py`; the same enumeration gives the archived $V=2$ weight $1/6$.)

Varying a propagator via $C_h=C_0-hC_0^2P_h+O(h^2)$ where
$P_h(p)=|p|^{2s+2}h_4(\hat p)$ gives a sign $-h$ and a sum over the five internal
lines. By symmetry the two $AC$ and the two $BC$ markings give equal integrals, so
$$
\delta\Sigma^{(3)}(p)=-\frac{u^3h}{4}\,M_3(p),\qquad
M_3=J_{AB}+2J_{AC}+2J_{BC}=J_{AB}+4J_{AC},
\tag{2.2}
$$
where $J_{AB}$ (resp. $J_{AC}$) is the marked graph integral with the insertion on
the unique $AB$ edge (resp. on a specified $AC$ edge).

---

## 3. Exact evaluation of the two marked integrals

Set $s\in(3/4,1)$, $p:=3-2s$, $q:=9-2s$, and
$$
K_n:=\frac{c_3(2s)}{(2\pi)^3}=c_{3,s},\qquad
K_{\rm in}:=\frac{c_3(2s+2)}{(2\pi)^3}D(2s-1).
\tag{3.1}
$$
From (1.2), the coordinate-space kernels are
$$
C_0(x)=K_n|x|^{-p},\qquad
\mathcal F^{-1}[C_0^2P_h](x)=K_{\rm in}\,H_4(x)|x|^{-q}.
\tag{3.2}
$$
For a two-point graph with vertices $A,B,C$ we fix translations by $C=0$ and write
$u=A-C$, $v=B-C$; the external momentum $p$ enters through $e^{ip\cdot(u-v)}$.

### 3.1 Warm-up and calibration: $V=2$

In the sunset (two vertices, three parallel lines), marking one line gives
$$
J_2(p)=K_{\rm in}K_n^2\int_{\mathbb R^3}e^{ip\cdot u}H_4(u)|u|^{-(q+2p)}\,du.
\tag{3.3}
$$
By (1.2) the integral is $c_3(\beta_2)D(\beta_2-3)H_4(p)|p|^{\beta_2-11}$ with
$\beta_2=q+2p=15-6s$ for the specific insertion $\rho=2s+2$. For a general input
$P_\rho$ one has $\alpha=4s+4-\rho$, $q=\rho+7-4s$ and
$\beta_2=13+\rho-8s$, so
$$
J_2^{(\rho)}(p)=\frac1{(2\pi)^3}c_{3,s}^2c_3(\alpha)D(\alpha-3)
c_3(\beta_2)D(\beta_2-3)\,H_4(p)|p|^{\rho+2-8s},
\tag{3.4}
$$
which is exactly the archived expression (2.8) of [`smy4pcj4c/m2`] and simplifies
to their $K(\rho,s)$ in (2.10). Since $\delta\Sigma^{(2)}=-(-1/6)u^2h\cdot3J_2
=\frac{u^2h}{2}J_2$, this gives $I_2=\frac12K$, and at $s=1,\rho=4$,
$I_2(1)=\frac1{448\pi^2}$. This proves Proposition 2.

### 3.2 The integral $J_{AB}$

With the insertion on the single $AB$ edge,
$$
J_{AB}(p)=K_{\rm in}K_n^4\int_{\mathbb R^3}\!d^3u\int_{\mathbb R^3}\!d^3v\;
e^{ip\cdot(u-v)}H_4(u-v)|u-v|^{-q}|u|^{-2p}|v|^{-2p}.
\tag{3.5}
$$
Put $r=u-v$. The Riesz convolution (1.3) gives
$\int d^3u\,|u|^{-2p}|u-r|^{-2p}=R(2p,2p)|r|^{3-4p}$, hence
$$
J_{AB}(p)=K_{\rm in}K_n^4R(2p,2p)\int_{\mathbb R^3}e^{ip\cdot r}
H_4(r)|r|^{-\beta}\,dr,
\qquad \beta:=q-3+4p=18-10s.
\tag{3.6}
$$
Using (1.2),
$$
J_{AB}(p)=C_{AB}\,H_4(p)|p|^{\beta-11},
\qquad
C_{AB}:=K_{\rm in}K_n^4R(2p,2p)c_3(\beta)D(\beta-3),
\tag{3.7}
$$
and $\beta-11=7-10s$, so $H_4(p)|p|^{7-10s}=|p|^{11-10s}h_4(\hat p)$.

### 3.3 The integral $J_{AC}$

With the insertion on one specified $AC$ edge (the other $AC$ edge and both $BC$
edges normal),
$$
J_{AC}(p)=K_{\rm in}K_n^4\int\!d^3u\,d^3v\;
e^{ip\cdot(u-v)}H_4(u)|u|^{-c}|v|^{-a}|u-v|^{-b},
\tag{3.8}
$$
where $c:=q+p=12-4s$, $a:=2p=6-4s$, $b:=p=3-2s$. Substitute $w=u-v$:
$$
J_{AC}(p)=K_{\rm in}K_n^4\int d^3w\,e^{ip\cdot w}|w|^{-b}
\int d^3u\,H_4(u)|u|^{-c}|u-w|^{-a}.
\tag{3.9}
$$
Let $C(w):=\int d^3u\,H_4(u)|u|^{-c}|u-w|^{-a}$. By (1.2) its Fourier transform is
$$
\widehat C(\xi)=\widehat f(\xi)\widehat g_a(\xi)
=c_3(c)c_3(a)D(c-3)\,H_4(\xi)|\xi|^{c+a-14},
\tag{3.10}
$$
where $\widehat f(\xi)=c_3(c)D(c-3)H_4(\xi)|\xi|^{c-11}$ and
$\widehat g_a(\xi)=c_3(a)|\xi|^{a-3}$. Inserting (3.10) into (3.9) and using
$\int d^3w\,e^{i(p+\xi)\cdot w}|w|^{-b}=c_3(b)|p+\xi|^{b-3}$ yields, after
$\xi\mapsto-\xi$,
$$
J_{AC}(p)=K_{\rm in}K_n^4\,c_3(b)c_3(c)c_3(a)D(c-3)
\int\frac{d^3\xi}{(2\pi)^3}
H_4(\xi)|\xi|^{-\gamma}|p-\xi|^{-\delta_0},
\tag{3.11}
$$
where
$$
\gamma:=14-c-a=8s-4,\qquad \delta_0:=3-b=2s.
\tag{3.12}
$$
The remaining integral is another harmonic Riesz convolution: writing
$\beta:=14-\gamma-\delta_0=18-10s$ and applying (1.2) twice as in §3.1,
$$
\int\frac{d^3\xi}{(2\pi)^3}H_4(\xi)|\xi|^{-\gamma}|p-\xi|^{-\delta_0}
=\frac{c_3(\gamma)c_3(\delta_0)D(\gamma-3)c_3(\beta)D(\beta-3)}{(2\pi)^6}
H_4(p)|p|^{\beta-11}.
\tag{3.13}
$$
Therefore
$$
J_{AC}(p)=C_{AC}\,H_4(p)|p|^{\beta-11},
\tag{3.14}
$$
with
$$
C_{AC}:=K_{\rm in}K_n^4\,
\frac{c_3(b)c_3(c)c_3(a)D(c-3)\,c_3(\gamma)c_3(\delta_0)D(\gamma-3)c_3(\beta)D(\beta-3)}
{(2\pi)^6}>0.
\tag{3.15}
$$
At $s=\frac{11}{12}$ no Gamma argument in (3.7), (3.15) is a nonpositive integer,
all $D$ factors are nonzero, and the products evaluate to positive numbers
(checked numerically to 55 digits in `verify.py`); hence $C_{AB}>0$ and $C_{AC}>0$.

---

## 4. Evaluation at $s_3=\frac{11}{12}$: proof of Theorem 1

At $s=\frac{11}{12}$ we have $p=\frac76$, $q=\frac{43}{6}$,
$\beta=\frac{35}{6}$, $\gamma=\frac{10}{3}$, $\delta_0=\frac{11}{6}$, and
$\beta-11=\frac{11}{6}=2s$. From (2.2) and (3.7), (3.14),
$$
I_3\!\left(\frac{11}{12}\right)=-\frac14\bigl(C_{AB}+4C_{AC}\bigr).
\tag{4.1}
$$
Evaluating the Gamma products (all signs and simplifications checked in `verify.py`) gives
$$
C_{AB}
=\frac{111321\;2^{1/3}\Gamma(\frac13)\Gamma(\frac7{12})^3}
{17787440\,\pi^{9/2}(1+\sqrt3)\Gamma(\frac56)\Gamma(\frac{11}{12})^3},
\tag{4.2}
$$
$$
C_{AC}
=\frac{837\;2^{1/3}\Gamma(\frac13)\Gamma(\frac7{12})^3}
{494624\,\pi^{9/2}(1+\sqrt3)\Gamma(\frac56)\Gamma(\frac{11}{12})^3},
\tag{4.3}
$$
and therefore
$$
C_{AB}+4C_{AC}
=\frac{3012363\;2^{5/6}\Gamma(\frac16)\Gamma(\frac13)\Gamma(\frac7{12})^3}
{462473440\,\pi^{11/2}(\sqrt2+\sqrt6)\Gamma(\frac{11}{12})^3}>0,
\tag{4.4}
$$
where the simplification uses $\Gamma(\frac16)\Gamma(\frac56)=2\pi$. Dividing by
$-4$ gives (0.4). All factors in (4.4) are strictly positive, so $I_3(\frac{11}{12})<0$;
in particular $I_3(\frac{11}{12})\neq0$. This proves Theorem 1. $\square$

---

## 5. What is new, what is imported, what is not claimed

**New in this report.**
1. The graph classification at $V=3$ in §2 and the exact marked-edge evaluation
   (3.5)–(3.15): the first closed-form evaluation of a $V=3$ one-insertion
   coefficient, including its exact symmetry factor $1/4$ and sign.
2. Theorem 1: the explicit nonzero value (0.4) of $I_3(\frac{11}{12})$, settling the
   first uncomputed case $V=3$ of the marginality sequence of
   [`smy4pcj4c/m2`, Cor. 3.3] and [`smy4re7kw/m4`, §6].
3. Proposition 2: the coordinate-space calibration recovering the archived two-loop
   $K(\rho,s)$.

**Imported / classical.** The harmonic Fourier identities (1.2), the two-loop
formula (1.5), the graph scaling $\rho_V=2s+2-V\delta$ and the no-anisotropic-
counterterm theorem are from [`smy4pcj4c/m2`] (and the one-loop/selection results
quoted there from [`smy4nezdq/m8`]); the Riesz convolution formula (1.3), Wick
combinatorics, Gamma identities and standard zeta/analytic continuation are
classical. No literature-priority claim is made.

**Not claimed.**
* The coefficients $I_V(s_V)$ for $V\ge4$ are **not** computed here. At $V=4$ and
  beyond, 1PI topologies containing vertices attached to three distinct vertices
  occur (e.g. at $V=4$ the graph with vertices $A,B,C,D$ and edge multiplicities
  $AB=AC=AD=BC=BD=CD=1$, $CD$ doubled), and their coordinate integrals are genuine
  multi-loop conformal integrals not reducible by the Riesz convolutions used here.
* No statement about the resummation of the infinite downward homogeneity tower,
  the Wilson–Fisher fixed point, or positivity of the marginal eigenvector is made.
* No nonperturbative statement about $O(3)$ rotation invariance, uniqueness,
  clustering, a mass gap, or a local interacting stress tensor for the DGR
  fractional $\Phi^4_3$ accumulation points is made.
* The result is a formal Euclidean perturbative/distributional identity in the
  analytic-regularization convention of [`smy4pcj4c/m2`] (massless scaleless
  tadpoles vanish); it is not a scheme-independent physical anomalous dimension.

---

## 6. Deterministic verification

`verify.py` (Python 3, SymPy and mpmath at fixed 60-digit precision) performs, in
order:

1. Symbolic verification of the harmonic derivative identity
   $H_4(\partial)|x|^\gamma=D(\gamma)H_4(x)|x|^{\gamma-8}$ and of the Gamma
   simplification of the two-loop coefficient $K(\rho,s)$.
2. Symbolic verification that the coordinate-space formula (3.4) equals the
   archived $K(\rho,s)$ for general $\rho,s$ (ratio simplifies to $1$), and the
   numerical value $I_2(1)=1/(448\pi^2)$.
3. Exhaustive Wick-pairing enumeration at $V=2$ and $V=3$ (deterministic, no
   randomness) confirming the weights $1/6$ and $1/4$ and the uniqueness of the
   non-vanishing $V=3$ topology after excluding self-loops and external legs on the
   same vertex.
4. Symbolic and high-precision checks of the Riesz convolution constant
   $R(2p,2p)$ and of the identities $C_{AB}>0$, $C_{AC}>0$, the ratio
   $C_{AB}/C_{AC}=32(s-2)(2s-5)(2s-3)/[(8s-13)(8s-11)(8s-9)]$, and the exact
   simplified values (4.2)–(4.4) at $s=\frac{11}{12}$ to more than 50 digits.
5. Direct mpmath evaluation of (3.7), (3.15), and (0.4) at $s=\frac{11}{12}$,
   confirming $I_3=-6.2713902984234469\ldots\times10^{-5}\neq0$ and its negative
   sign, together with a check that all Gamma arguments at $s=\frac{11}{12}$ are
   non-poles.

The transcript is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
