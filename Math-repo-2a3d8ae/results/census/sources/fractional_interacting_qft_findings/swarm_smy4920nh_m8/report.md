# Primary-source audit and exact benchmarks for fractional Φ⁴₃ and Osterwalder–Schrader reconstruction

**Swarm `smy4920nh`, member `m8`, direction D8.** Date of audit: 26 December 2026.
All literature statements below were checked against the primary sources listed in
[`sources.md`](sources.md) (arXiv versions/DOIs recorded there).  All exact and numerical
checks in this report are reproduced by [`verify.py`](verify.py); its saved output is
[`verification_output.txt`](verification_output.txt).  No existing repository file or PDF
was modified.

---

## 1. Executive update (what changed since the archived swarm `smy45encj`)

The archived report `m8` of `smy45encj` correctly recorded the state of the fractional
Φ⁴₃ construction of Duch–Gubinelli–Rinaldi (DGR).  The following points are now verified as
of 26 December 2026.

1. **DGR is published and its main theorem is unchanged.**  Duch–Gubinelli–Rinaldi,
   *Parabolic stochastic quantisation of the fractional Φ⁴₃ model in the full subcritical
   regime*, arXiv:2303.18112v5 (12 Nov 2026, 136 pages), J. Eur. Math. Soc. (2026),
   DOI `10.4171/JEMS/1816`.  Theorem 1.1: for every `s ∈ (3/4,1]`, `m>0`, `λ>0` there is a
   choice of mass renormalisation `(r^{ε,M})` such that the embedded lattice measures
   `ν̂^{ε,M}` are tight on `S'(R³)`; every accumulation point is non-Gaussian, translation
   invariant, reflection positive, and satisfies the quartic exponential bound (1.3)
   below.  **The published v5 still lists rotation invariance and a direct characterisation
   / uniqueness of the accumulation points as open.**
2. **The analogous local (s=1) Φ⁴₃ problem has been closed in 2025–2026, but not the
   fractional one.**  Duch–Hairer–Yi–Zhao, arXiv:2508.07776 (11 Aug 2025), prove unique
   ergodicity of the infinite-volume local Φ⁴₃ dynamic at high temperature and deduce that
   the unique invariant measure satisfies *all* Osterwalder–Schrader axioms, including
   translation, rotation, reflection invariance and exponential decay.  Peroni–Weber,
   arXiv:2612.37339v2 (23 Dec 2026), extend unique ergodicity up to the critical
   temperature for every coupling `λ>0`, obtaining Euclidean invariance, clustering and a
   mass gap.  Both papers are for the local operator `−Δ` on the lattice and use
   log-Sobolev/propagation estimates; neither treats `(−Δ)^s`, `s<1`.  Thus they do **not**
   supply rotation invariance for the DGR fractional model.
3. **Fractional Φ⁴₂ has received new results.**  Duch–Gubinelli, arXiv:2611.17119
   (12 Nov 2026), prove a mass gap and exponential decay of spatial correlations for the
   fractional Φ⁴₂ model with `A_ε=(I−Δ_ε)^{β/2}`, `β∈(4/3,2]`, in the small-coupling
   Wick-ordering regime; the paper states that the invariant measure is invariant under all
   Euclidean transformations and satisfies reflection positivity (following the local 2D
   arguments).  Duch, arXiv:2612.26637 (16 Dec 2026), proves a general rotational-invariance
   criterion for the *local* Φ⁴₂ model on the plane via reflection positivity and the
   integration-by-parts identity; the paper explicitly notes that an extension to Φ⁴₃ needs
   a different ultraviolet argument (Wick cube at fixed time is not a random distribution),
   and its proof uses the local operator `1−Δ`.  It does not apply to DGR's fractional
   Φ⁴₃ as stated.
4. **Triviality for critical/supercritical fractional lattice models (DGR's citation [37]).**
   Panis, Ann. Probab. 54 (2026) 892–972, arXiv:2309.05797, proves that reflection-positive
   Ising and φ⁴ lattice models of effective dimension `d_eff ≥ 4` have Gaussian scaling
   limits.  For the spectral fractional lattice kinetic form with kernel
   `H_s(x) ≍ |x|^{−d−2s}` (`0<s<1`), one has `d_eff=d/s`, so `s=d/4` is critical and
   `s<d/4` is supercritical.  Panis's general φ⁴ theorem requires the two-sided
   power-law Assumption `(Assumption_α)`; DGR v5 quotes only an upper bound for `H_s`.
   Proposition 3 below supplies the missing two-sided bound via subordination and heat
   kernel estimates, so DGR's use of [37] is valid after this verification (for `d≤4`;
   `d=4,s=1` is the nearest-neighbour case).  This is a precision fix to the citation, not
   a contradiction of DGR.
5. **DGR v5's suggested routes [14], [15] remain suggestions for the fractional 3D
   model.**  [14] is Duch–Dybalski–Jahandideh (Ann. Henri Poincaré 26 (2025) 1055–1086),
   which proves translational and rotational invariance for the *local* two-dimensional
   `P(Φ)₂` model using spherical approximations; [15] is arXiv:2508.07776, the local high
   temperature Φ⁴₃ ergodicity result above (now extended by arXiv:2612.37339).  Neither
   proves any statement for `(−Δ)^s`, `s<1`, in three dimensions.  DGR v5 itself phrases
   these as possibilities ("might extend", "could be addressed").
6. **The phrase "quartic exponential tails" in DGR refers to the precise weighted smoothed
   `L²`-to-the-fourth bound (1.3), not to all exponential moments of a pointwise quartic
   functional.**  The exact bound is
   \[
   \int \exp\!\left(\theta\,\big\|(1+|\bullet|)^{-b}(1-\Delta)^{-a}\phi\big\|_{L^2}^4\right)\nu(d\phi)<\infty
   \]
   for sufficiently large `a,b>0` and sufficiently small `θ>0`.  It is uniform in the
   lattice cutoffs.  The non-Gaussianity argument from this bound is made rigorous in
   Lemma 2 below.  It should not be confused with the sub-Gaussian/stretched-exponential
   bounds of Gubinelli–Hofmanová or Hairer–Steele for other models/norms.

---

## 2. Terminology, definitions, and the reflection-positivity convention

### 2.1 The operator used by DGR

On the periodic lattice `T^d_{ε,M}=(εZ)^d/(MZ)^d`, DGR define `−Δ_ε` as the nearest
neighbour lattice Laplacian with Fourier symbol
\[
q_ε(k)=\Big(\sum_{i=1}^d \frac{4}{ε^2}\sin^2\!\Big(\frac{ε k_i}{2}\Big)\Big)^{1/2}.
\]
`(−Δ_ε)^s` is defined by the **spectral functional calculus**, with symbol `q_ε(k)^{2s}`
(DGR eq. (1.11) and the paragraph after it).  It is **not** the restricted/integral
fractional Laplacian obtained by discretizing the Riesz kernel `|x−y|^{−d−2s}`.  For
`0<s<1`, however, the spectral power has a positive symmetric jump kernel `H_s^{(ε)}` and
a Dirichlet-form representation (DGR (1.14)),
\[
\langle f,(-\Delta_\epsilon)^s g\rangle
  =\int\!\!\int f(z)\,(g(z)-g(z'))\,\mu_s^{(\epsilon)}(dz\,dz'),
\]
with `H_s^{(ε)}(x−y)` positive.  The kernel is not exactly proportional to
`|x−y|^{−d−2s}` at finite distance; only its large-distance asymptotic is.  This distinction
matters: e.g. Ciaurri–Roncal–Stinga–Torrea–Varona (arXiv:1507.04986), cited by DGR for
(1.14), give explicit one- and two-dimensional kernel formulas in that paper and state that
higher-dimensional asymptotics are treated elsewhere; the general positive-kernel
statement in every dimension follows from subordination, as recalled in Proposition 3.

### 2.2 DGR's covariance versus the Gubinelli–Hofmanová fractional covariance

Gubinelli–Hofmanová (Comm. Math. Phys. 384 (2021) 1–75, arXiv:1810.01700v4), Section 7,
prove reflection positivity for the Gaussian measure with covariance `(a−Δ_ε)^{−γ}` by
subordination (`γ∈(0,1)`), Theorem 7.1, and then transfer it to the interacting measure
(7.1) by multiplying by an on-site Boltzmann factor and taking `a↓0`, Corollary 7.2.
DGR's free covariance is instead `((−Δ_ε)^s+m²)^{-1}`.  It is reached as the `a↓0` limit of
the precision `(a−Δ_ε)^s+m²` (because `(a−Δ_ε)^s → (−Δ_ε)^s`).  The transfer is exact on
finite lattices by the positive-congruence lemma below.  We spell this out because DGR v5
only says that reflection positivity "follow[s] as in [24]".

**Fixed-slice convention.**  In GH2021 Corollary 7.2 the lattice is
`Λ_{M,ε}=((εZ)/(MZ))^3`, the half-space is `Λ^+=\{x:0<x_1<M/2\}`, and the text writes
`ρ_Λ=ρ_{Λ^+}(θρ_{Λ^+})`.  With the literal site-centred reflection `x_1↦−x_1` on this
lattice, the sites with `x_1=0` and `x_1=M/2` are fixed points of the reflection and are not
in `Λ^+`; hence the displayed factorisation omits their on-site potential weights.  This is
at least a convention gap in the written proof.  It is cleanly avoided by using a
**bond-centred reflection** on a torus with an even number of sites per direction:
`θ(t,x_2,x_3)=(ε−t,x_2,x_3)` (in integer coordinates `n_1↦1−n_1`), which has no fixed
sites.  The continuum hyperplane tends to `{x_1=0}` as `ε↓0`.  Lemma 1 below then makes
the factorisation exact with no fixed-slice remainder.  This is a verification/fix of a
written convention, not a failure of the final reflection-positivity theorem.

---

## 3. Rigorous lemmas

### Lemma 1 (positive congruence for on-site weights)

Let `Λ=Λ_+ ⊔ Λ_-` be finite, let `θ:Λ_+→Λ_-` be a bijection with no fixed points, and
let `μ_C` be a non-degenerate centred Gaussian measure on `R^Λ` with positive-definite
covariance matrix `C`.  For each `x∈Λ` let `w_x:R→(0,∞)` be measurable, positive a.e.,
continuous and locally bounded away from 0, with `w_{\theta x}=w_x` for all `x∈Λ_+`
(reflection-symmetric on-site weights) and `Z=∫∏_x w_x(φ_x)dμ_C(φ)∈(0,∞)`.
Define `dμ=Z^{-1}∏_x w_x(φ_x)dμ_C`.  Then `μ` is reflection positive with respect to `θ`
if and only if `μ_C` is.

**Proof.**  In finite dimension the joint density of `(φ_+,φ_-)` is `p_C(x,y)` (a smooth
strictly positive function, proportional to `exp(−½[x,y]^T C^{-1}[x,y])`).  The OS
reflection-positivity condition is the positive semidefiniteness of the integral operator
with kernel `p(x,y)` on `L²(R^{Λ_+})`, equivalently
\[
\iint f(x)\,p(x,y)\,\overline{g(y)}\,dx\,dy\ge 0
\quad\text{for all }f,g\in C_c(\mathbb R^{\Lambda_+})
\]
(and the quadratic form is obtained by `g=f` when the kernel is real symmetric after
identifying `Λ_-` with `Λ_+`).  For `μ` the kernel is
\[
p_\mu(x,y)=Z^{-1} p_C(x,y)\prod_{i\in\Lambda_+} w_i(x_i)\prod_{j\in\Lambda_-} w_j(y_j).
\]
Set `u(x)=∏_{i∈Λ_+} w_i(x_i)`.  Because the weights are reflection symmetric, after
identifying `Λ_-` with `Λ_+` via `θ` the second weight product is the same function
`u(y)`, so `p_μ(x,y)=Z^{-1}u(x)p_C(x,y)u(y)`.  On every compact subset of `R^{Λ_+}` the
positive continuous weight satisfies `0<c≤u≤C<∞`; hence `f↦fu` is a bijection of
`C_c(R^{Λ_+})` onto itself.  Therefore the OS form of `μ` is positive for all `f∈C_c`
iff `∬ (fu)(x)p_C(x,y)\overline{(fu)(y)} dxdy ≥0` for all `f`, i.e. iff `μ_C` is
reflection positive.  For general finite lattice weights with `w_x` positive continuous and
`u` locally bounded, one first restricts to compact supports as above; by density the
equivalence extends to the form domains.  ∎

**Corollary 1.1 (DGR finite-volume measures).**  Let `ν^{ε,M}` be DGR's measure (1.1)
with `s∈(3/4,1]`, `λ>0`, `m>0` and any `r^{ε,M}∈R`, and let the reflection be the
bond-centred reflection `θ` with no fixed sites.  DGR's action is
`S^{ε,M}=2ε^d\sum_x[\frac12 φ A_{ε,s,m}φ+\frac\lambda4φ⁴-\frac{r^{ε,M}}2φ²]`
with `A_{ε,s,m}=(−Δ_ε)^s+m²I`; equivalently
`S^{ε,M}=ε^d\sum_x[φ A_{ε,s,m}φ+\frac\lambda2φ⁴-r^{ε,M}φ²]`.  Hence the Gaussian
part has the exact covariance
\[
C_{\epsilon,s,m}=(2\epsilon^d A_{\epsilon,s,m})^{-1},
\]
and
\[
d\nu^{\epsilon,M}(\varphi)=\frac1{Z}\exp\!\Big[-\epsilon^d\sum_{x\in\Lambda}
\Big(\frac{\lambda}{2}\varphi_x^4-r^{\epsilon,M}\varphi_x^2\Big)\Big]
\,d\mu_C(\varphi).
\]
Let `μ_C` be this Gaussian.  Then `ν^{ε,M}` is reflection positive with respect to `θ`
iff `μ_C` is.  The density is a product of strictly positive continuous one-site weights
(the quartic term dominates at infinity, so `Z<∞` for every `r^{ε,M}`, and the weights are
positive locally and tend to 0 at infinity).  Thus quartic/mass on-site terms cannot change the
reflection-positivity verdict of the Gaussian part on any fixed finite torus with
fixed-point-free reflection.  (This is only a finite-volume congruence statement; it does
not assert anything about off-site or nonlocal interactions.)

### Lemma 2 (Gaussian super-exponential non-integrability)

Let `γ` be a non-degenerate centred Gaussian measure on a separable Hilbert/Banach space
`H`, and let `T:H→H` be a nonzero bounded linear operator.  Then for every `θ>0`,
\[
\int_H \exp\!\big(\theta\,\|T\phi\|^4\big)\,\gamma(d\phi)=+\infty .
\]
In particular, every measure satisfying DGR's bound (1.3) (with nonzero
`T=(1+|\bullet|)^{-b}(1−Δ)^{-a}`) is non-Gaussian.

**Proof.**  Since `T≠0`, choose `h` such that `X=\phi(h)` has a non-degenerate centred
Gaussian law `N(0,\sigma^2)`, `\sigma>0`, and use the closed graph/Riesz representation to
write `\,|X|\le c\|T\phi\|` for some finite `c=c(h,T)>0` (or simply restrict to the
one-dimensional projection on a vector where `T^*T` is nonzero).  Then
\[
\int_H e^{\theta\|T\phi\|^4}d\gamma(\phi)
\ge \int_{\mathbb R} e^{\theta c^4 x^4}\frac{e^{-x^2/(2\sigma^2)}}{\sqrt{2\pi}\sigma}\,dx
=+\infty,
\]
because `\theta c^4 x^4-x^2/(2\sigma^2)\to+\infty` as `|x|\to\infty`.  ∎

### Proposition 3 (spectral lattice fractional kernel: positivity and two-sided bounds)

Let `L` be the nearest-neighbour Laplacian on `Z^d` with symbol
`q(p)^2=\sum_{i=1}^d 4\sin^2(p_i/2)`.  For `0<s<1`:
1. `L^s f(x)=\sum_{y\in\mathbb Z^d}H_s(x-y)(f(x)-f(y))`, where `H_s` is symmetric,
   `H_s(0)=0`, `H_s(z)>0` for `z≠0`, and
   \[
   H_s(z)=\frac{s}{\Gamma(1-s)}\int_0^\infty p_t(z)\,t^{-1-s}\,dt \qquad(z\ne0),
   \]
   `p_t` being the continuous-time simple-random-walk heat kernel `e^{-tL}(0,z)`.
2. There exist constants `0<c_s≤C_s<∞` (depending on `d,s`) such that
   \[
   c_s\,|z|^{-d-2s}\le H_s(z)\le C_s\,|z|^{-d-2s}\qquad (|z|\ge1).
   \]
3. On the finite torus `T^d_{ε,M}`, the scaled kernel
   `H_s^{(ε)}(z)=ε^{-d-2s}H_s(z/ε)` (for `z∈(εZ)^d`, plus periodic images) is positive
   and satisfies the same two-sided bounds uniformly in `ε` on fixed finite distances in
   lattice units.  Consequently the pair coupling `J_{0,z}=H_s(z)` satisfies Panis's
   (A1)–(A4) and his two-sided `(Assumption_α)` (3.52) with `α=2s`.  His (A5)
   (reflection positivity of the finite-torus Gibbs measures for all reflections) follows
   separately from GH2021 §7 subordination and Lemma 1: for every even torus and every
   positive on-site Gibbs factor the interacting measure is RP iff the Gaussian with
   precision `βH_s+m²` is, and the latter is RP by subordinating the nearest-neighbour
   resolvent; translation invariance gives all parallel site- and mid-edge planes.

**Proof.**  (1) Use the subordination identity for `0<s<1`,
`x^s=\frac{s}{\Gamma(1-s)}\int_0^\infty(1-e^{-xt})t^{-1-s}dt`.  Applying it to the
self-adjoint positive operator `L` and using `\langle f,(I-e^{-tL})f\rangle
=\frac12\sum_{x,y}p_t(x-y)(f(x)-f(y))^2` gives the displayed formula and positivity of
`H_s`.  (2) Standard local central-limit/heat-kernel estimates for the continuous-time
simple random walk give, for `t≥1` (and with an upper Gaussian factor for small `t`),
`p_t(z)≍ t^{-d/2}\exp(-c|z|^2/t)` (upper bound for all `t>0`, lower bound for
`t≍|z|^2`).  Splitting the integral in (1) at `t≍|z|^2` gives the upper bound
`H_s(z)\lesssim |z|^{-d-2s}` and lower bound `H_s(z)\gtrsim |z|^{-d-2s}`.  (3) is the same
heat-kernel estimate on the torus; the periodic sum is positive and comparable.  ∎

*Remark (audit use).*  For `d=3,s∈(3/4,1)`, Proposition 3(3) with `α=2s∈(3/2,2)` verifies
Panis's hypothesis for the DGR lattice interaction (together with (A5) via GH2021 §7 + Lemma 1 as just noted).  Panis's effective dimension
`d_eff=d/(1∧(α/2))=d/s` then gives `d_eff>4` for `s<d/4` and `d_eff=4` at `s=d/4`.
Together with DGR's reflection positivity, this is the exact content of DGR's sentence
"for `d≤4` at criticality `s=d/4` as well as `s<d/4` any continuum limit is trivial".
The two-sided lower bound is not displayed in DGR v5; Proposition 3 supplies it.

### Proposition 4 (exact 3D torus counterexample to reflection positivity at `s=2`)

Let `Λ=(Z/6Z)×(Z/2Z)×(Z/2Z)` (24 sites), let `L` be the nearest-neighbour graph
Laplacian, let `P=L²+I`, and let `C=P^{-1}`.  DGR's exact covariance with `s=2`,
`m=1`, `ε=1` is `(2P)^{-1}=C/2`; we use the scalar multiple `C=P^{-1}` because scaling a
covariance by a positive constant multiplies every cross-block by the same positive
constant and therefore does not change the sign of any OS form.  (With DGR's exact
normalisation the witness below is `v^TMv=-4/85`.)  Let `θ(t,x_2,x_3)=(-1-t \bmod 6,x_2,x_3)`
be the bond-centred reflection (no fixed sites), let `R=\{t∈\{0,1,2\}\}` and
`B=θ(R)=\{5,4,3\}`, and let `M=C[R,B]` be the `12×12` cross-block.  Then with
`v` having time profile `(1,-2,1)` repeated on the four spatial sites of each time layer,
\[
v^{T} M v=-\frac{8}{85}<0\qquad\big(\text{for DGR's exact }(2P)^{-1}:\ -4/85<0\big).
\]
Hence the Gaussian measure, and by Lemma 1 every DGR-type finite-volume measure on this
torus with `s=2,m=1,λ>0` and arbitrary `r`, is **not** reflection positive across this
bond reflection.  On the one-dimensional cycle `N=6` the corresponding `3×3` block has
\[
\det M_1(\mu)=-\frac{8}{\mu^2(\mu^2+1)^2(\mu^2+9)^2(\mu^2+16)}<0
\quad\text{for every }\mu>0,
\]
so the failure holds for every mass on the spatial-constant sector (and on `(6,2,2)` for
every `m>0` after choosing the negative eigenvector).  The exact rational identity
`v^T M v=-8/85` is verified symbolically in `verify.py` Section 1.

**Proof (of the exact matrix witness).**  `P=L²+I` is a positive definite integer matrix
because `L` is positive semidefinite.  `C=P^{-1}` is rational; direct exact inversion gives
the displayed `v^TMv` (checked by `sympy` in the verification script).  A Gaussian with
precision `P` has RP across the bipartition `(R,B)` iff the cross-block `C[R,B]` is positive
semidefinite: for a linear test function `F(\phi_R)=a\cdot\phi_R`, the reflected
expectation is `a^T C[R,B]a`.  Since `v^T M v<0`, RP fails.  Lemma 1 then transfers the
failure to every positive on-site weight.  ∎

*Finite-size caveat (verified numerically).*  On `(4,4,4)` (time circumference `4`) the
same `s=2,m=1` covariance has positive cross-block eigenvalues (`min eig≈1.5022×10^{-3}`),
and on `(4,2,2)` likewise; failure for `s=2` appears on `(6,2,2)` and `(8,4,4)`.  Thus
reflection-positivity failure at `s>1` can be invisible on very small time tori and is a
large-volume phenomenon, consistent with the continuum threshold of repository `m1`/`m8`.
This is not a contradiction of DGR (which assumes `s≤1`), but a warning against checking
the threshold only on tiny lattices.

### Proposition 5 (power counting and the single mass counterterm)

For fractional Φ⁴_d with kinetic symbol `|p|^{2s}`, a connected amputated graph with `E`
external legs and `V` quartic vertices has `I=2V−E/2` internal lines,
`L=I−V+1=V−E/2+1` loops, and superficial degree
\[
D(E,V)=dL-2sI=(d-4s)V+d+E\Big(s-\frac d2\Big).
\]
For `d=3` and `s∈(3/4,1]`:
- `E=2`: `D=(3−4s)V+2s`, maximum at `V=1`, `D=3−2s<2`; all two-point divergences
  are therefore of degree `<2` and are removed by the mass counterterm `r φ²/2` (no
  derivative/two-derivative counterterm is needed).
- `E=4`: `D=(3−4s)(V−1)`: the tree term `V=1` has `D=0` (marginal coupling); every
  loop graph `V≥2` has `D<0`.
- `E≥6`: `D<0` for all graphs (already the tree degree is `−2s(E/2−2)<0`).
Thus the only ultraviolet counterterm is the mass renormalisation appearing in DGR (1.2),
in exact agreement with their flow-equation Lemma 4.15.  For general `d`, `[φ]=(d−2s)/2`,
`[λ]=4s−d`; `s>d/4` is super-renormalisable, `s=d/4` marginal, `s<d/4` irrelevant
(where Panis's triviality applies).  The symbols/values are reproduced in `verify.py`
Section 4.

**Leading tadpole/mass counterterm check.**  On the lattice with spacing `ε` in `d=3`,
define the summed Gaussian diagonal
`G_ε(0)=M^{−3}Σ_k (q_ε(k)^{2s}+m²)^{−1}`.  Since DGR's covariance is
`C_{DGR}=(2ε^d A_{ε,s,m})^{-1}`, its coincident value is
\[
C_{DGR}(x,x)=\frac{1}{2 M^d}\sum_k\frac{1}{q_\epsilon(k)^{2s}+m^2}
=\frac12 G_\epsilon(0),
\]
and
\[
G_\epsilon(0)\sim c_s\,\epsilon^{2s-3},\qquad
c_s=\frac{1}{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{d^3p}{q_1(p)^{2s}}
\]
for `3/4<s<1` (since `q_ε(k)=ε^{−1}q_1(ε k)` and the integral is integrable at `p=0`
when `2s<3`).  Wick-ordering the effective exponent `(λ/2)φ⁴` against the Gaussian
`C_{DGR}` gives the one-loop mass counterterm
`r=3λ C_{DGR}(x,x)+=(3λ/2)G_ε(0)+` higher-order/finite-volume terms, hence the leading UV
divergence `r∼(3λ/2)c_s ε^{2s-3}`.  At `s=1`, `c_1≈0.252731` and the standard Watson
integral is `W_3=2c_1≈0.50546`, so `r∼(3λ/4)W_3 ε^{−1}`.  Numerical estimates of `c_s`
(Riemann sums at `N=64,128,256`) are printed in `verify.py` Section 4b: e.g.
`c_{3/4}≈0.3255`, `c_{0.9}≈0.2753`, `c_1≈0.2527`.  DGR's `r^{ε,M}` is fixed by their
flow-equation renormalisation condition rather than by this one-loop formula, so this is
a leading-divergence consistency check, not an identification of their full `r^{ε,M}`.

---

## 4. Primary-source audit flags and precise remaining gaps

1. **DGR v5 main theorem vs. OS reconstruction.**  The DGR theorem establishes tightness,
   translation invariance, reflection positivity, non-Gaussianity and the weighted quartic
   bound (1.3).  It does **not** establish (i) rotation invariance `O(3)`, (ii) uniqueness
   of the accumulation point, (iii) clustering/exponential decay, or (iv) a mass gap.
   Conditional OS reconstruction from translation invariance + reflection positivity +
   regularity/moment hypotheses is the subject of the separate D1 direction; nothing here
   changes that gap.  In particular, the newer local Φ⁴₃ papers (arXiv:2508.07776,
   arXiv:2612.37339) and the fractional Φ⁴₂ mass-gap paper (arXiv:2611.17119) do not
   transfer to fractional Φ⁴₃ without new estimates.
2. **Duch's rotational-invariance theorem (arXiv:2612.26637) is a 2D local theorem.**
   Its Theorem 1 assumes translation invariance, both coordinate reflections, reflection
   positivity, `L^p` convergence of mollified Wick powers up to degree 3 and the
   integration-by-parts/Schwinger–Dyson identity for the local `(1−Δ)` operator.  The paper
   states that even for local Φ⁴₃ the fixed-time Wick cube is not a random distribution and
   a different UV argument is required; for fractional `(−Δ)^s` a nonlocal stress tensor /
   integration-by-parts identity would also be needed.  These hypotheses are not proved for
   the DGR accumulation points in the literature surveyed.  Hence 2612.26637 is a promising
   route, not a proof of fractional 3D rotation invariance.
3. **DGR v5's fixed-plane/factorisation citation.**  As noted in §2.2, GH2021 Corollary 7.2
   writes `ρ_Λ=ρ_{Λ^+}(θρ_{Λ^+})` for a site-centred half-space that omits the fixed
   lattice planes `x_1=0,M/2`.  Using the bond-centred reflection (no fixed sites) and
   Lemma 1 repairs the argument.  This is worth stating explicitly in any future writeup of
   the fractional DGR model; it also avoids a possible false impression that on-site
   potentials on fixed slices are covered by the positive-congruence argument.
4. **Panis citation.**  DGR v5 cites [37] for triviality at `s≤d/4` but does not check
   Panis's two-sided interaction assumption for the spectral fractional kernel.  Proposition
   3 supplies `H_s(z)≍|z|^{-d-2s}`, and Panis's `(A1)–(A5)+(Assumption_α)` with `α=2s`
   applies.  For `d=4, s=1` this is the standard nearest-neighbour φ⁴₄ case of Panis; for
   `d≤3` and `s=d/4` the critical case is Panis Theorem 1.15 / its general GS extension
   (the exact power-law display is a special case of the two-sided assumption).  The claim
   in DGR v5 is therefore supported, with this missing verification.
5. **Spectral vs. integral fractional Laplacian.**  DGR uses `q_ε(k)^{2s}` (spectral
   functional calculus), not a discretised Riesz kernel.  Any comparison with papers using
   the restricted fractional Laplacian on a domain/torus must keep this distinct.  On
   `R^d` and in the continuum limit they agree; at finite `ε` the jump kernels differ in
   their short-distance values (only the large-distance power law agrees).  Our `verify.py`
   Section 3 prints the positive spectral kernel and its convergence to the continuum
   asymptotics `C_{3,s}|z|^{-3−2s}` with
   `C_{3,s}=2^{2s}sΓ(3/2+s)/(π^{3/2}Γ(1−s))` (for `s=0.75`, `C_{3,0.75}=0.119050567...`).
6. **"Quartic exponential tails."**  This is precisely (1.3).  It does not imply
   exponential integrability of arbitrary powers of the smeared field, nor a `φ⁴` pointwise
   exponential moment in the continuum (where the field is a distribution and `φ⁴` is not
   defined pointwise for `s≤1` without renormalisation).  It does imply all polynomial
   moments of the smoothed field and rules out Gaussian measures (Lemma 2).
7. **Claim `s>1` non-reflection-positivity.**  For the continuum Gaussian covariance
   `((−Δ)^s+m²)^{−1}`, the sharp threshold `0<s≤1` was already proved in the archived
   repository (`m1`, `m8`).  On finite tori the numerical witness in §3 Proposition 4
   confirms failure at `s=2` on `(6,2,2)` exactly and shows the finite-size caveat; no new
   continuum threshold claim is made here.
8. **No found counterexample or erratum in DGR's main theorem.**  The audit found only the
   convention/precision issues above.  In particular the non-Gaussianity line is valid
   (Lemma 2) and the reflection-positivity inheritance is valid once the reflection plane
   is chosen bond-centred (Lemma 1).

---

## 5. Updated open-problem list (26 Dec 2026)

- **Fractional Φ⁴₃, `s∈(3/4,1]` (DGR):** existence/tightness, translation invariance,
  reflection positivity, non-Gaussianity and weighted quartic exponential moment (1.3) are
  established (arXiv:2303.18112v5, JEMS 2026).  Still open: full Euclidean/O(3) invariance,
  uniqueness of the accumulation point, clustering/exponential decay, mass gap, and the
  remaining OS regularity/analyticity checks needed for a Wightman reconstruction.  The
  local Φ⁴₃ complete OS results (2025–2026) and 2D fractional/rotational results do not
  settle these.
- **Fractional Φ⁴₂:** mass gap and exponential decay in the high-temperature Wick regime
  (arXiv:2611.17119); Euclidean invariance and RP are stated there via 2D methods.  Full
  low-temperature/critical regime and general `β∈(1,4/3]` remain outside that result.
- **Local Φ⁴₃ (`s=1`):** all OS axioms at high temperature (arXiv:2508.07776); Euclidean
  invariance, clustering and mass gap up to the critical temperature (arXiv:2612.37339).
  This should be recorded as no longer open in the high-temperature / `μ>μ_c` regime,
  unlike the fractional case.
- **Criticality/triviality:** for `s≤d/4` (`d≤4`), critical/supercritical scaling limits
  are Gaussian by Panis (Ann. Probab. 2026), provided the two-sided kernel bound
  (Proposition 3) is used.  Thus the standard Gaussian/quartic construction has a
  nontrivial window precisely `d/4<s≤1` (nonempty only for `d≤3`; at `d=4` only the
  critical trivial endpoint `s=1`).
- **Rotational invariance of fractional Φ⁴₃:** no proof or rigorous obstruction in the
  literature surveyed through 26 Dec 2026.  Duch's 2D theorem gives a list of sufficient
  hypotheses; verifying them for fractional DGR remains open (and requires a fractional
  stress-tensor/IBP construction or a different argument).
- **Primary-source updates:** DGR v5 (arXiv:2303.18112v5, JEMS 2026); GH2021 published
  version arXiv:1810.01700v4 (Section 7 fractional); Duch–Dybalski–Jahandideh
  arXiv:2311.04137 (Ann. Henri Poincaré 2025); Panis arXiv:2309.05797 (Ann. Probab. 2026);
  Duch–Hairer–Yi–Zhao arXiv:2508.07776; Duch–Gubinelli arXiv:2611.17119; Duch
  arXiv:2612.26637; Peroni–Weber arXiv:2612.37339.  See `sources.md` for URLs/DOIs and exact
  statements.

---

## 6. What is new in this report relative to the repository and the literature

- The **updated 2025–2026 literature status** (items 1–6 in §1) and the corrections/flags
  in §4, which are not in the archived `smy45encj` audit (written before these papers).
- **Lemma 1** (positive congruence) and its use to make the finite-volume DGR/GH2021
  reflection-positivity transfer exact, including the bond-centred fix of the fixed-slice
  convention gap.  The congruence observation is elementary/folklore (an equivalent
  finite-dimensional factorization lemma is independently recorded on the swarm board
  under direction d1); what is recorded here is its application to the DGR/GH transfer and
  the fixed-slice convention fix.
- **Lemma 2** (formal proof that DGR's weighted quartic exponential bound excludes Gaussian
  measures) — a rigorous proof of the verbal non-Gaussianity argument in DGR v5.
- **Proposition 3** (two-sided spectral fractional lattice kernel bounds and verification
  of Panis's `(Assumption_α)` with `α=2s`), filling the missing hypothesis check in DGR's
  triviality citation.
- **Proposition 4** (exact rational 3D torus witness `v^TMv=-8/85` at `s=2`, and exact
  all-mass determinant on `N=6`), complementing repository `m1`'s one-dimensional `N=8`
  site-centred witness and confirming the 3D finite-size caveat numerically.
- **Proposition 5** (explicit power-counting audit showing that DGR's single mass
  counterterm exhausts the UV divergences for `d=3, s∈(3/4,1]`; a consistency check,
  overlapping the program of direction d4).
- Deterministic script [`verify.py`](verify.py) and saved output
  [`verification_output.txt`](verification_output.txt).  Standard inputs (subordination,
  Gaussian heat-kernel estimates, OS reconstruction) are cited, not claimed as new.
