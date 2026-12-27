# Fractional OS reconstruction and the absence of a local stress tensor generating translations

**Swarm `smy4nezdq`, member `m6`.**

Direction: consequence/obstruction theory for fractional Euclidean QFT, independent of
proving the two missing DGR inputs. We assume, where needed, an already
$O(3)$-invariant and clustering accumulation point, record exactly what OS
reconstruction then gives, and prove exact no-go theorems showing that neither
Poincaré-covariant locality of the reconstructed Wightman field nor the fractional
kinetic symbol $|p|^{2s}$ permits a local symmetric conserved stress tensor of finite
differential order generating translations (with nonzero Ward charge).

The report separates:

* **Imported results** (not re-proved; cited to the two accepted prior volumes and to
  primary sources);
* **Exact theorems** (complete proofs): Theorem 1 (conditional OS/Wightman and locality
  consequence), Theorem 2 (momentum-space Ward-identity no-go for local bilinear
  stress tensors generating translations at non-polynomial symbols), Theorem 3 (3D
  scaling/spin obstruction in the free fractional Wick algebra);
* **Exact witnesses** verifying sharpness ($s=1$ improved/massive stress tensors; failure
  of the naive fractional candidate; a finite-cycle trigonometric-polynomial
  obstruction);
* **Conditional/open statements** at the end.

---

## 0. Imported inputs and notation

We work in Euclidean $\mathbb R^d$, $d\ge1$, with Fourier convention
\[
  \hat f(p)=\int_{\mathbb R^d}e^{-ip\cdot x}f(x)\,dx,\qquad
  f(x)=\int_{\mathbb R^d}\frac{dp}{(2\pi)^d}e^{ip\cdot x}\hat f(p).
\]
The spectral fractional Laplacian has symbol $|p|^{2s}$. A centred Gaussian generalized
field with covariance operator $K(-i\partial)$ has two-point function
\[
  \langle\varphi(x)\varphi(y)\rangle=G(x-y)
  =\int_{\mathbb R^d}\frac{dp}{(2\pi)^d}e^{ip\cdot(x-y)}C(p),\qquad C(p)=\frac1{K(p)}.
\tag{0.1}
\]

### Imported facts from `smy45encj` and `smy4920nh`

**(I1) DGR accumulation points.** Let $d=3$, $s\in(3/4,1]$, and let $\nu$ be any
accumulation point as $\varepsilon\to0$ (and any mass/coupling sequence) of the DGR
lattice fractional $\Phi^4_3$ measures. Then $\nu$ is a Borel probability measure on
$\mathcal S'(\mathbb R^3)$ which is non-Gaussian, translation invariant,
$B_3$-invariant, reflection invariant and reflection positive in every coordinate
hyperplane, and satisfies the
weighted quartic exponential bound (the OS0 growth estimate with exponent $(n!)^{1/4}$).
These facts and the exact $2\varepsilon^3$ normalization are established in the prior
volume: DGR [DGR, Theorem 1.1], `smy4920nh/m3`, `smy4920nh/m7` (Theorem 2.2 and
Proposition 4.1), `smy4920nh/m8`.

**(I2) OS/Wightman reduction.** For a measure $\mu$ on $\mathcal S'(\mathbb R^d)$
satisfying a quartic exponential moment (EM), translation invariance (T), reflection
positivity and reflection invariance (RP), full rotation invariance (ROT) and
clustering (CL), its Schwinger functions satisfy OS0--OS4, and the
Osterwalder--Schrader/Eckmann--Epstein reconstruction produces a scalar Wightman
quantum field theory on $\mathbb R^{1,d-1}$ with Poincaré covariance, spectrum
condition, Wightman positivity, locality (microcausality) and unique vacuum. Without
(CL) all Wightman axioms except possibly uniqueness of the vacuum follow; without
(ROT) only unitary time/space translations and positive energy are obtained, not
Poincaré/Lorentz covariance. This is `smy4920nh/m7`, Theorem 5.2 (building on
[OS73, OS75, EE79, GJ87]); we import it and do not re-prove it.

**(I3) Free fractional generalized field.** For $0<s<1$, the Gaussian covariance
$C_s(p)=|p|^{-2s}$ (or $(|p|^{2s}+a)^{-1}$, $a>0$) is reflection positive in every
hyperplane for $0<s\le1$ and has a positive Källén--Lehmann density; OS reconstruction
gives a nontrivial, Poincaré-covariant, microcausal generalized free field of UV
scaling dimension
\[
  \Delta=\frac{d-2s}{2}.
\tag{0.2}
\]
See `smy45encj/m1` (sharp reflection-positivity threshold and Stieltjes density),
`smy45encj/m2` (Lorentz-covariant fractional generalized free field and KL weight) and
`smy45encj/m4` (nonlocal Wightman field for $0<s<1$).

**(I4) Two-dimensional worldsheet precedent.** `smy45encj/m4`, Proposition 6.1, proves
that in the 2D fractional worldsheet $X$-sector every nonzero Wick composite has
$\bar h=K\Delta_X/2+m>0$, so no local weight-$(2,0)$ stress tensor/Virasoro field
exists for $0<s<1$. Theorem 3 below is the 3D flat-space spin-2 analogue; the
momentum-space no-go Theorem 2 is a different, operator-algebraic statement valid in
every dimension.

---

## 1. What $O(3)$ invariance plus clustering would imply (Theorem 1)

**Theorem 1 (conditional OS/Wightman consequence).** Let $\nu$ be an accumulation point
of the DGR fractional $\Phi^4_3$ measures ($d=3$, $s\in(3/4,1]$).

1. Assume $\nu$ is $O(3)$-invariant and satisfies the cluster property (OS4). Then the
   Schwinger functions of $\nu$ are the Schwinger functions of a scalar Wightman field
   theory $\varphi$ on $\mathbb R^{1,3}$ satisfying all Wightman axioms W1--W6:
   Poincaré covariance, forward-light-cone spectral condition, unique vacuum,
   covariance/cyclicity, Hermiticity and **locality**:
   \[
     [\varphi(f),\varphi(g)]=0
     \quad\text{whenever }\operatorname{supp}f,\operatorname{supp}g
     \text{ are spacelike separated}.
     \tag{1.1}
   \]
   In particular, if the reconstructed Hamiltonian has a spectral gap above zero, then
   the Euclidean theory has exponential clustering; conversely exponential clustering
   is equivalent to a spectral gap on the vacuum complement, as recalled in
   `smy4920nh/m7`, Proposition 5.1.
2. Without clustering, all Wightman axioms except possibly uniqueness of the vacuum
   hold; without $O(3)$ invariance, only unitary translations and positive energy are
   guaranteed.

**Proof.** The DGR accumulation point satisfies (EM) and (T) by (I1), and (RP) by
(I1) in every coordinate hyperplane (choose one coordinate as Euclidean time). Its
$B_3$ invariance together with invariance under one rotation by an angle $\alpha$
about a coordinate axis with $\alpha/\pi\notin\mathbb Q$ implies full $O(3)$
invariance (`smy4920nh/m7`, symmetry reduction; standard density of the generated
subgroup in $O(3)$). Hence (ROT) holds by assumption, and (CL) is assumed. The quartic
bound (I1) supplies the OS0 estimate with the explicit $(n!)^{1/4}$ growth
(`smy4920nh/m7`). Applying imported Theorem 5.2 of `smy4920nh/m7` gives the stated
Wightman theory, including locality W5 and Poincaré covariance W1. The
spectral-gap/clustering equivalence is the spectral theorem in the OS Hilbert space
(`smy4920nh/m7`, Proposition 5.1). ∎

**Remark 1.1 (locality of the reconstructed field vs. nonlocality of the action).**
The conclusion (1.1) is not a contradiction with the nonlocal fractional action of DGR:
OS locality is a property of the reconstructed Minkowski field, obtained from Euclidean
invariance and reflection positivity, not a claim that the Euclidean kinetic term
$\varphi(-\Delta)^s\varphi$ is a local differential polynomial. The free massless
fractional generalized field (I3) is an explicit example of a microcausal Wightman field
whose Euclidean kinetic symbol $|p|^{2s}$ is nonlocal for $0<s<1$.

**Remark 1.2 (a Wightman theory need not have a local stress tensor generating
translations).** The existence of a local conserved symmetric energy-momentum tensor
$T_{\mu\nu}$ transforming as a rank-2 tensor and generating translations is an
additional assumption, not part of the Wightman axioms. In the free fractional
generalized field (I3), with $0<s<1$, no such local finite-order bilinear stress tensor
with nonzero translation charge exists (Theorem 2), and in $d=3$ with $s\in(3/4,1)$ no
local spin-2 Wick polynomial of dimension $3$ exists (Theorem 3). Thus Theorem 1 does
not produce a charge-carrying local stress tensor; a hypothetical one for the
interacting DGR limit would require new input beyond OS reconstruction.

---

## 2. No local bilinear stress tensor generating translations for non-polynomial symbols (Theorem 2)

We isolate the exact algebraic obstruction. It uses only the free Gaussian Wick
contractions and the translation Ward identity, and is insensitive to diagonal
contact-term renormalizations. It rules out a nonzero translation charge; nonzero
divergence-free improvement tensors with zero charge do exist and are exhibited below.

**Theorem 2 (momentum-space Ward no-go).** Let $d\ge1$, let $K:\mathbb R^d\setminus\{0\}\to(0,\infty)$
be continuous and tempered with $C=1/K\in\mathcal S'(\mathbb R^d)$, and let
\[
  K(p)=|p|^{2s}+m^2,\qquad 0<s<1,\quad m\ge0,
  \tag{2.1}
\]
(so $m=0$ is interpreted on $p\ne0$). Let $\varphi$ be the centred Gaussian field with
two-point function (0.1). Suppose a symmetric bilinear local translation-invariant
tensor
\[
  T_{\mu\nu}(x)=\int\frac{dp\,dq}{(2\pi)^{2d}}\,
  e^{i(p+q)\cdot x}\,V_{\mu\nu}(p,q)\,
  :\!\hat\varphi(p)\hat\varphi(q)\!:
  \tag{2.2}
\]
is given by a polynomial vertex $V_{\mu\nu}(p,q)$ in $p,q$, with
$V_{\mu\nu}=V_{\nu\mu}$ and $V_{\mu\nu}(p,q)=V_{\mu\nu}(q,p)$.
Assume that $T_{\mu\nu}$ satisfies the translation Ward identity, in the form
\[
  \partial_x^\mu\langle T_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle
  =-\delta(x-y)\partial_{y^\nu}G(y-z)
   -\delta(x-z)\partial_{z^\nu}G(y-z)
   +W_{\mu\nu}(x;y,z),
  \tag{2.3}
\]
where $W_{\mu\nu}$ is any distribution supported on the diagonals $x=y$, $x=z$ (the
usual contact-term freedom), and the overall normalization is fixed by the canonical
term in (2.3). Then:

1. If $W_{\mu\nu}=0$ (no extra contact terms), there is **no** polynomial vertex
   $V_{\mu\nu}$ solving (2.3).
2. Even allowing arbitrary diagonal contact terms $W_{\mu\nu}$, every polynomial vertex
   $V_{\mu\nu}$ solving (2.3) must satisfy
   \[
     (p+q)^\mu V_{\mu\nu}(p,q)\equiv0,
     \qquad\text{and hence}\qquad
     V_{\mu\nu}(p,-p)=0\quad\forall p.
     \tag{2.4}
   \]
   In particular its zero-momentum (charge) vertex vanishes identically. Consequently
   there is no local bilinear symmetric stress tensor of finite differential order with
   nonzero canonical translation Ward charge (no local bilinear stress tensor
   generating translations) for the covariance (2.1). This qualification is necessary:
   nonzero zero-charge improvements exist. For every symmetric polynomial $h(p,q)$,
   \[
     V^{\rm imp}_{\mu\nu}(p,q)
     =\bigl((p+q)^2\delta_{\mu\nu}-(p+q)_\mu(p+q)_\nu\bigr)h(p,q)
     \tag{2.4a}
   \]
   satisfies $(p+q)^\mu V^{\rm imp}_{\mu\nu}=0$ and
   $V^{\rm imp}_{\mu\nu}(p,-p)=0$; for $h=1$ this is (up to normalization) the
   Fourier symbol of the local improvement tensor
   $(\delta_{\mu\nu}\Box-\partial_\mu\partial_\nu):\!\varphi^2\!:$, which has zero
   translation charge and does not generate translations.

**Proof.** Set
\[
  A_\nu(p,q):=(p+q)^\mu V_{\mu\nu}(p,q),
\tag{2.5}
\]
which is a polynomial in $(p,q)$ because $V$ is polynomial. Wick's theorem applied to
(2.2) gives (suppressing the harmless overall factor $2$ absorbed into $V$)
\[
  \langle T_{\mu\nu}(x)\varphi(y)\varphi(z)\rangle
  =\int\frac{dp\,dq}{(2\pi)^{2d}}\,
  e^{i(p+q)\cdot x-ip\cdot y-iq\cdot z}
  V_{\mu\nu}(p,q)\,C(p)C(q).
\tag{2.6}
\]
Taking the divergence and Fourier transforming in $(x,y,z)$ at total momentum zero
($k+l+m=0$, with external momenta $k$ for $T$, $l$ for $\varphi(y)$, $m$ for
$\varphi(z)$) yields
\[
  i k^\mu \widetilde F_{\mu\nu}(k,l,m)
  =2i\,A_\nu(-l,-m)\,C(l)C(m)
\tag{2.7}
\]
(the factor $2$ from the two Wick contractions is the same one absorbed above).
For the right-hand side of (2.3), with $z$ set to $0$ and $y=w$, direct Fourier
transformation gives the symmetric combination
\[
  i\,m_\nu C(m)+i\,l_\nu C(l)
\tag{2.8}
\]
(up to an overall sign absorbed into $T$). Restoring the integration momenta
$p=-l$, $q=-m$ and using $C(-p)=C(p)$, the contact-free identity (2.3) becomes
\[
  A_\nu(p,q)\,C(p)C(q)
  =p_\nu C(p)+q_\nu C(q).
\tag{2.9}
\]
Dividing by $C(p)C(q)$ would give
$A_\nu(p,q)=p_\nu K(q)+q_\nu K(p)$, whose left side is a polynomial in $(p,q)$. We now
show that no polynomial can have this form when $K$ is non-polynomial.

More generally, a diagonal contact term in (2.3) has, by translation invariance and
support on $x=y$ or $x=z$, a Fourier transform which is a function of one momentum
only (plus a constant); indeed a term $\delta(x-y)f(y-z)$ Fourier transforms to a
function of the single momentum conjugate to $y-z$, and similarly for $x=z$, while a
term supported on $x=y=z$ is a constant in momentum space. Hence, allowing all contact
terms, (2.9) becomes
\[
  A_\nu(p,q)C(p)C(q)=H_\nu(p)+H_\nu(q)
\tag{2.10}
\]
for some functions $H_\nu$ (the explicit terms $p_\nu C(p)$ and contact terms have been
combined; symmetry under $p\leftrightarrow q$ of $A_\nu$ and $C$ allows the same
function $H_\nu$ on both sides). Fix $q_0$ with $C(q_0)\ne0$; since
$A_\nu(\cdot,q_0)$ is a polynomial in $p$, (2.10) gives
\[
  H_\nu(p)=A_\nu(p,q_0)C(p)C(q_0)-H_\nu(q_0)
          =C(p)P_\nu(p)+c_\nu,
\tag{2.11}
\]
where $P_\nu(p):=A_\nu(p,q_0)C(q_0)$ is a polynomial in $p$ and $c_\nu$ is a constant.
Substituting (2.11) into (2.10) yields the polynomial identity
\[
  A_\nu(p,q)=P_\nu(p)K(q)+P_\nu(q)K(p)+2c_\nu K(p)K(q).
\tag{2.12}
\]
The right-hand side is a polynomial in $(p,q)$. We claim that for
$K(p)=|p|^{2s}+m^2$ with $0<s<1$ this forces $P_\nu\equiv0$ and $c_\nu=0$. Fix $q$ in
a nonempty open set where $K(q)\ne0$. As a function of $p$, (2.12) reads
\[
  A_\nu(p,q)=K(q)P_\nu(p)+\bigl(2c_\nu K(q)+P_\nu(q)\bigr)K(p).
\]
If the coefficient of $K(p)$ were nonzero, the right side would be a nonzero constant
times the non-polynomial function $|p|^{2s}+m^2$ plus a polynomial, hence not a
polynomial in $p$, contradiction. Thus
\[
  2c_\nu K(q)+P_\nu(q)=0
\tag{2.13}
\]
for all $q$ in an open set. Since $P_\nu$ is a polynomial and $K$ is not a polynomial,
(2.13) implies $c_\nu=0$ and then $P_\nu(q)=0$ on an open set, hence
$P_\nu\equiv0$. Returning to (2.12), $A_\nu\equiv0$. Taylor expanding
$V_{\mu\nu}(p,k-p)$ in $k=p+q$ gives
\[
  0=A_\nu(p,p+k)=k^\mu V_{\mu\nu}(p,-p)+O(|k|^2),
\]
so $V_{\mu\nu}(p,-p)=0$. This proves (2.4), and in the contact-free case (2.9) it
contradicts $p_\nu C(p)+q_\nu C(q)\not\equiv0$. ∎

**Remark 2.1 (sharpness at $s=1$).** For $K(p)=p^2+m^2$ the symbol is polynomial and
the theorem fails exactly as it must. With
\[
  V_{\mu\nu}(p,q)=p_\mu q_\nu+p_\nu q_\mu-\delta_{\mu\nu}\bigl(p\cdot q-m^2\bigr),
\tag{2.14}
\]
a direct computation gives
\[
  (p+q)^\mu V_{\mu\nu}(p,q)
  =p_\nu(q^2+m^2)+q_\nu(p^2+m^2),
\tag{2.15}
\]
which is precisely (2.9) with $K(p)=p^2+m^2$. At $m=0$, (2.14) is the Fourier vertex
of the conformally improved stress tensor of the local massless scalar; at $m>0$ it is
the standard massive improved stress tensor. Both are local differential polynomials
of order $2$. This is checked symbolically in `verify.py`.

**Remark 2.2 (relation to the nonlocal canonical stress tensor).** For the fractional
action, Noether's canonical construction produces a **nonlocal pseudodifferential**
stress tensor (cf. Rajabpour, arXiv:1103.3625, who constructs such a nonlocal object
and observes that its OPE is not the local CFT one). Theorem 2 concerns the distinct
question of a *local* finite-order symmetric stress tensor with nonzero translation
charge; it proves that no such polynomial vertex can replace the nonlocal one.
Zero-charge local improvements (2.4a) are allowed by (2.4) but do not generate
translations. The statement is independent of whether the charge-carrying tensor is
called canonical or improved: all finite-order local bilinear candidates are covered
by the polynomial vertex $V$.

---

## 3. No local spin-2 stress tensor in the 3D free fractional Wick algebra (Theorem 3)

Theorem 2 addresses finite-order bilinear tensors. The following scaling argument also
rules out higher Wick composites in the free generalized field, and makes direct
contact with the 2D worldsheet result (I4).

**Theorem 3 (3D scaling/spin obstruction).** Let $d=3$ and $s\in(3/4,1)$. Let
$\varphi$ be the free Euclidean generalized field with massless covariance
$C_s(p)=|p|^{-2s}$, of UV scaling dimension
\[
  \Delta=\frac{3-2s}{2}\in\left(\frac12,\frac34\right).
\tag{3.1}
\]
Then the local normally ordered Wick algebra $\mathcal W(\varphi)$ contains no local
symmetric rank-2 tensor of scaling dimension $3$ whose traceless part has spin $2$.
The same conclusion holds for the massive covariance $(|p|^{2s}+a)^{-1}$, $a>0$,
allowing polynomial dependence on the mass parameter $a$ (see the proof). In
particular, there is no local stress tensor generating translations in the Wick
algebra of the free fractional field in the DGR window.

**Proof.** By the Wick-power threshold of `smy4920nh/m6` in $d=3$, the normally ordered
monomial $:\!\varphi^n\!:$ exists in $L^2$ if and only if
$s>s_n=d(n-1)/(2n)$; thus $s_2=3/4$, $s_3=1$, $s_4=9/8$. In the window
$s\in(3/4,1)$ the only $L^2$ Wick powers are $n=1$ and $n=2$ (and products with
derivatives of them); $n=3$ already requires $s>1$, and all $n\ge4$ require
$s>9/8$. We may nevertheless keep $n\ge3$ as formal dimension-counting symbols:
any monomial with $n\ge3$ and $\ell\ge2$ has dimension
$n\Delta+\ell\ge 3\cdot\frac12+2=\frac72>3$, so it can never contribute to a
dimension-$3$ operator. Hence it suffices to check $n=1$ and $n=2$.

Concretely, local Wick monomials have the form
\[
  :\!\partial^{\alpha_1}\varphi(x)\cdots\partial^{\alpha_n}\varphi(x)\!:,
  \qquad n\ge1,\quad \alpha_i\in\mathbb N_0^3,
\tag{3.2}
\]
with total number of derivatives $\ell=\sum_i|\alpha_i|$. For the massless
generalized field, a monomial has exact scaling dimension
\[
  \delta(n,\ell)=n\Delta+\ell
\tag{3.3}
\]
(no anomalous dimension). For the massive covariance $(|p|^{2s}+a)^{-1}$, expanding in
powers of $a/|p|^{2s}$ assigns mass dimension $2s$ to $a$, so a coefficient polynomial
of degree $k\ge0$ in $a$ shifts the dimension to
\[
  \delta(n,\ell,k)=n\Delta+\ell+2sk.\tag{3.3a}
\]
A symmetric rank-2 tensor built from the scalar field and derivatives has at most one
free vector index when $\ell\le1$; to have a nonzero symmetric traceless spin-2 part
one needs at least two derivatives:
\[
  \ell\ge2.
\tag{3.4}
\]
A stress tensor generating space-time translations has dimension $d=3$. Thus a local
Wick tensor of this type would require integers $n\ge1$, $\ell\ge2$, $k\ge0$ with
\[
  n\,\frac{3-2s}{2}+\ell+2sk=3.
\tag{3.5}
\]
We check the only candidates $n=1,2$:

* $n=1$: $\ell+2sk=3-\Delta=(3+2s)/2\in(9/4,5/2)$. For $k=0$ this would require
  the integer $\ell$ to lie in $(9/4,5/2)$, impossible; for $k\ge1$,
  $\ell+2sk\ge 2+2s\ge 2+3/2=7/2>5/2$, also impossible.
* $n=2$: $(3-2s)+\ell+2sk=3$, i.e. $\ell+2sk=2s<2$, impossible since $\ell\ge2$
  and $k\ge0$.
* $n\ge3$: already excluded by $n\Delta+\ell\ge 7/2>3$ (with $k\ge0$ only larger).

Hence no solution exists for $s\in(3/4,1)$ (massless $k=0$ or massive polynomial-in-$a$
case). At $s=1$, $\Delta=1/2$ and $(n,\ell,k)=(2,2,0)$ solves (3.5): this is exactly
the quadratic two-derivative stress tensor of the local scalar field, and
$:\!\varphi^2\!:$ exists in $L^2$ for $s=1>3/4$. ∎

**Remark 3.1 (role of the traceless/spin and $L^2$ conditions).** The trace part
$T^\mu{}_\mu$ is a scalar Wick polynomial. A formal scalar monomial with $n=4$,
$\ell=0$ reaches dimension $3$ at $s=3/4$, but it is spin $0$ and, by the threshold
$s>s_4=9/8$ of `smy4920nh/m6`, it is not an $L^2$ Wick field at $s=3/4$. It is
mentioned only to show why the spin-2 requirement (3.4) is doing work; in the DGR
window the only actual $L^2$ Wick powers are $\varphi$ and $:\!\varphi^2\!:$ (with
their derivatives).

**Remark 3.2 (comparison with 2D).** In $d=2$, (3.5) (massless, $k=0$) reads
$n\Delta+\ell=2$ with
$\Delta>0$ and $\ell\ge2$, which has no solution for any $\Delta>0$. The extra
chirality condition of a 2D CFT stress tensor makes the obstruction even stronger;
this recovers the content of `smy45encj/m4`, Proposition 6.1, in this Euclidean
scaling language.

---

## 4. Exact finite-dimensional/lattice witnesses

### 4.1 Sharpness at $s=1$

For $K(p)=p^2+m^2$, the vertex (2.14) gives (2.15) exactly. At $m=0$ and $d=3$, it is
the Fourier symbol of the improved tensor
\[
  T_{\mu\nu}=\partial_\mu\varphi\,\partial_\nu\varphi
  -\frac12\delta_{\mu\nu}(\partial\varphi)^2
  -\frac{1}{4(d-1)}(\partial_\mu\partial_\nu-\delta_{\mu\nu}\Box)\varphi^2
\tag{4.1}
\]
once the last term is chosen to remove the trace (the algebraic identity (2.15) is all
that is needed here; the overall normalization is conventional). The verification
script checks (2.15) componentwise in $d=3$ with $m$ symbolically.

### 4.2 The naive fractional candidate fails

For $V^{(0)}_{\mu\nu}=p_\mu q_\nu+p_\nu q_\mu-\delta_{\mu\nu}\,p\cdot q$ (the
massless local improved vertex), one computes
\[
  (p+q)^\mu V^{(0)}_{\mu\nu}(p,q)
  =|p|^2q_\nu+|q|^2p_\nu,
\tag{4.2}
\]
whereas the Ward identity for covariance $C(p)=|p|^{-2s}$ requires
\[
  |p|^{2s}q_\nu+|q|^{2s}p_\nu.
\tag{4.3}
\]
They agree only at $s=1$. For $s=3/4$ and, e.g., $p=(1,2,0)$, $q=(0,1,3)$, the two
expressions differ by exact nonzero algebraic numbers (checked in `verify.py`).
Theorem 2
shows that no addition of higher-derivative polynomial terms can repair this.

### 4.3 Finite-cycle Fourier-symbol witness

On a finite cycle $\mathbb Z/N\mathbb Z$, a translation-invariant local bilinear form
of range at most $R$ has Fourier symbol that is a real trigonometric polynomial of
degree at most $R$. The spectral fractional cycle Laplacian has symbol
$q_N(k)^s=(2-2\cos(2\pi k/N))^s$, which for non-integer $s$ is not a trigonometric
polynomial of any fixed degree uniformly in $N$. A completely exact small witness is
$N=6$, $s=\frac12$: the symbol values are
\[
  q_6(k)^{1/2}\in\{0,1,\sqrt3,2,\sqrt3,1\},\qquad k=0,\dots,5.
\tag{4.4}
\]
No even degree-2 trigonometric polynomial $a_0+a_1\cos(2\pi k/6)+a_2\cos(4\pi k/6)$
can take these values: the equations at $k=0,3$ give $a_1=-1$ and $a_0+a_2=1$; those at
$k=1,2$ then require simultaneously $a_0-a_2/2=3/2$ and $a_0-a_2/2=\sqrt3-1/2$, which
would force $\sqrt3=2$. The verification script performs this exact calculation. This
is a finite-dimensional shadow of the polynomial-symbol argument in Theorem 2 (where
locality is finite differential order, not finite range).

---

## 5. Conditional statements, what is not claimed, and open problems

* **Conditional Theorem 1 is not a proof of its hypotheses.** Neither continuous
  $O(3)$ invariance nor clustering of DGR accumulation points is proved here; both
  remain open as recorded in `smy4920nh/m7` and `smy4920nh/m8`. Theorem 1 only records
  their exact consequence and isolates a further consequence that is *not* automatic:
  a local stress tensor generating translations (with nonzero charge).
* **Product/Gaussian and constant-field examples in prior volumes** show that the
  DGR property list alone does not force $O(3)$ invariance or clustering
  (`smy4920nh/m3`, `m7`); those examples are not needed for the proofs here, but they
  illustrate why Theorem 1 must remain conditional.
* **Theorem 2 is a free-Gaussian statement about local bilinear stress tensors
  generating translations (nonzero Ward charge).** It does not rule out a nonlocal
  pseudodifferential stress tensor (which exists canonically, cf. Rajabpour), nor
  zero-charge local improvements such as $(\delta_{\mu\nu}\Box-\partial_\mu\partial_\nu):\!\varphi^2\!:$
  (2.4a), nor a local stress tensor built from a genuinely interacting renormalized
  composite field. In the interacting DGR limit, the existence and locality of a
  charge-carrying stress tensor is open; Theorem 2 shows that it cannot be obtained by
  a finite local differential polynomial in the elementary Gaussian approximation with
  nonzero charge.
* **Theorem 3 is a free generalized-field Wick-algebra statement.** It does not apply
  to the interacting DGR limit; it does prove that the free fractional OS theory
  (which satisfies all Wightman axioms in the appropriate window) has no local stress
  tensor generating translations in its Wick algebra, hence Wightman axioms plus
  Poincaré covariance and microcausality do not imply existence of a local
  charge-carrying stress tensor.
* **Gauge sector.** For fractional Maxwell theory ($S_\sigma=\frac14\int
  F_{\mu\nu}(-\Delta)^{\sigma-1}F^{\mu\nu}$, `smy45encj/m7`) the same non-polynomial
  symbol issue arises for the transverse propagator $|p|^{-2\sigma}$, but the gauge
  Ward identities and ghost sector introduce additional contact terms; a complete
  gauge-invariant local stress-tensor no-go is left to the BRST direction (`smy4nezdq`
  member working on nonlocal BRST).

---

## References (external; full record in `sources.md`)

* [OS73] K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions*,
  Comm. Math. Phys. **31** (1973) 83--112.
* [OS75] K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions II*,
  Comm. Math. Phys. **42** (1975) 281--305.
* [EE79] J.-P. Eckmann, H. Epstein, *Time-ordered products and Schwinger functions*,
  Comm. Math. Phys. **64** (1979) 95--130.
* [GJ87] J. Glimm, A. Jaffe, *Quantum Physics: A Functional Integral Point of View*,
  2nd ed., Springer, 1987, Chapter 6.
* [DGR] P. Duch, M. Gubinelli, L. Rinaldi, *Parabolic stochastic quantisation of the
  fractional $\Phi^4_3$ model in the full subcritical regime*, JEMS (2026),
  arXiv:2303.18112v5.
* [Raj11] M. A. Rajabpour, *Conformal symmetry in non-local field theories*,
  JHEP 06 (2011) 076, arXiv:1103.3625.
* Prior repository archives: `results/fractional_qft_string_findings/` (`smy45encj/m1`,
  `m2`, `m4`, `m7`, `m8`) and `results/fractional_interacting_qft_findings/`
  (`smy4920nh/m3`, `m4`, `m7`, `m8`).
