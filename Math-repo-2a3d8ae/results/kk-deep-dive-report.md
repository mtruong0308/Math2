---
title: "Kaluza–Klein reduction and summation over primes: findings of the deep dive"
date: "20 December 2026"
---

**What this is.** A synthesis of the ten Kaluza–Klein deep-dive notes collected in
`results/kk-deep-dive.pdf` (19–20 December 2026), of the independent audit that
accompanied them, and of the Lean 4 formalisation that followed.  The notes are written
by the members of the swarm `smxut12bf` (with the audit and Lean tasks in `smxuwhn05`,
`smxuzhrtx`, `smxv2sf9t`, `smxv44sf4`, `smxv585ng`, `smxv6hr2s`); this report is a reader's guide to
what is proved, what is computed, and what is open, with pointers to the note, script or
Lean file for each claim.

**Status labels.** *Proved*: an argument is given in the cited note.  *Certificate*: a
reproducible numerical evaluation (mpmath, stated precision) in the named script.
*Lean*: machine-checked (Lean 4.33.1 / Mathlib; no `sorry`, `admit`, `native_decide` or
`axiom`; `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`).  *Open*: not
proved.

---

## 1. The setting

The common object is a Kaluza–Klein reduction of a $D$-dimensional theory on a torus
$T^n$ (circumferences $L_1,\dots,L_n$, volume $V_n$), with the internal metric
$\gamma_{ab}=e^{2\sigma}\bar\gamma_{ab}$, $\det\bar\gamma=1$, $\phi=n\sigma$, and field
strengths $F^a_{\mu\nu}=\partial_\mu A^a_\nu-\partial_\nu A^a_\mu$.  Two questions run
through the deep dive:

1. **One-loop sums on the tower.** The KK momenta $2\pi k_a/L_a$ give the Gaussian mode
   sum $\sum_{k\in\mathbb Z^n}e^{-s\sum_a(2\pi k_a/L_a)^2}$, Poisson-resummed to winding
   modes $\sum_w e^{-\sum_a w_a^2L_a^2/(4s)}$.  The zeta-regularised Casimir energy of a
   massless scalar on $\mathbb R^{1,D-2}\times S^1_L$ is
   $E_{\mathrm{Cas}}/V_{D-2}=C_DL^{-(D-1)}$ with $C_D=-\Gamma(D/2)\zeta(D)/\pi^{D/2}$.
2. **The prime restriction.** Replacing the momentum label $k\in\mathbb Z$ by
   $k$ prime gives the prime-restricted tower: the spectral zeta
   $Z_{p}(s)=2(L/2\pi)^{2s}P(2s)$ (with the prime zeta $P(s)=\sum_pp^{-s}$) and the heat
   trace $\Theta_p(t)=\sum_pe^{-tp^2}$.

A third theme, on the two-time (indefinite) torus with
$Q(n_0,n_4)=(2\pi n_4/L_4)^2-(2\pi n_0/L_0)^2$, is the cone-restricted sum
$S(k)=\sum_{n_4>k|n_0|}q(n_0,n_4)^{-3}$, $q=n_4^2-r^2n_0^2$, $r=L_4/L_0$, whose growth
is a rapidity envelope with an exactly computable coefficient at $r=\varphi$.

---

## 2. Classical Kaluza–Klein reduction and one-loop sums
(`kk-classical-reduction.md`)

**Reduced action (exact).**  For the hatted metric
$\hat g=g_{\mu\nu}dx^\mu dx^\nu+e^{2\sigma}(dz+A_\mu dx^\mu)^2$ one has the $n=1$
identity
$$\hat R=R[g]-2\Box_g\sigma-2(\partial\sigma)_g^2-\tfrac{\epsilon}{4}e^{2\sigma}F_{\mu\nu}F^{\mu\nu},$$
and for general $n$ ($\phi=n\sigma$, $\epsilon=\pm1$ the internal signature)
$$\hat R=R[g]-2n\,\Box_g\sigma-n(n+1)(\partial\sigma)_g^2-\tfrac{\epsilon}{4}e^{2\sigma}\bar\gamma_{ab}F^a_{\mu\nu}F^{b\mu\nu}.$$
Both are verified by exact rational jet certificates (`kk_classical.py`; residuals
`[0,0,0]`).  Integrating over $T^n$ and rescaling to the Einstein frame
$\tilde g_{\mu\nu}=e^{2\phi/(d-2)}g_{\mu\nu}$ gives the scalar–tensor/dilaton action,
with dilaton coupling $a^2=2(D-2)/(n(d-2))$ (for $d=4$: $a=\sqrt{(n+2)/n}$, e.g.
$a=\sqrt3$ for $n=1$), and the 4D Einstein–Maxwell–dilaton Lagrangian
$\tilde R-\tfrac12(\partial\phi_c)^2-\tfrac14e^{a\phi_c}\tilde F^2$ for $n=1$.

**Spectrum, charges, BPS.**  The mode expansion gives charge quantisation
$\hat p_z=k/R$ and the tower mass $m_k^2=m_0^2+k^2/R^2$, with the gauge coupling
$g_4^2=16\pi G_4/R^2$ and the BPS bound $m\ge|Q|/R$ saturated by the tower.

**One-loop sums.**  Poisson resummation (3.1) gives

* the massless Casimir energy $C_D=-\Gamma(D/2)\zeta(D)/\pi^{D/2}$: $C_2=-\pi/6$,
  $C_4=-\pi^2/90$, $C_6=-2\pi^3/945$, $C_8=-0.061847\ldots$ (certified to 31 digits
  against $\zeta(-k)$ extrapolation);
* the thermal free energy $F/V_{D-1}=C_DT^D$ and the thermal–spatial symmetry
  $\beta F(\beta,L)=LF(L,\beta)$ (the determinant depends on the multiset $\{L_a\}$);
* the KK tower partition function
  $Z_{\mathrm{tower}}(\beta)=\prod_{k\in\mathbb Z}(1-e^{-\beta|k|/R})^{-1}=e^{-\beta/(12R)}/\eta(i\beta/2\pi R)^2$
  and the modular high-temperature form
  $\log Z_{\mathrm{tower}}(\beta)=\frac{\pi^2R}{3\beta}-\frac{\beta}{12R}+\log\frac{\beta}{2\pi R}+O(e^{-4\pi^2R/\beta})$;
* T-duality with winding modes and the $SL(2,\mathbb Z)$ action on the $T^2$ moduli.

**Timelike circle.**  For $\epsilon=-1$ the reduction produces a ghost vector, a tachyon
tower ($m_k^2=m_0^2-k^2/R^2$) and the Wick rotation to the Euclidean circle — the
action-level complement of `kk-lorentz.md`.

**Prime restriction.**  The prime spectral zeta $Z_p(s)=2R^{2s}P(2s)$ has a natural
boundary at $\Re s=0$ (hence no value at $s=0,-\tfrac12,-1,\dots$): there is **no**
zeta-regularised Casimir energy for the prime tower.  The winding-prime contrast is
$2P(D)/L^D$; the prime heat trace is the transseries of §3.1.

---

## 3. The prime-restricted tower: heat trace, value distribution, sieves, primon gas

### 3.1 Heat trace and spectral zeta (`kk-prime-heat-trace.md`)

Let $S(t)=\sum_pe^{-tp^2}$ and $P(u)=\sum_pp^{-u}$.  The singularities of $P$ at
$u=1/k$ are $P(u)=-\frac{\mu(k)}{k}\log(u-\tfrac1k)+c_k+o(1)$, and at a zero $u=\rho/k$
of $\zeta$ they are $+\frac{\mu(k)}{k}n_\rho\log(u-\tfrac{\rho}{k})+O(1)$ (opposite
sign).  The constants $c_1=-0.315718452053890\ldots$ ($=\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(k)$;
Mertens $B_1=\gamma+c_1=0.261497212847643\ldots$), $c_2=0.361263711351329\ldots$
(correcting `kk-rh.md`), $c_3=-0.221722974218362\ldots$ are proved and computed.

Mellin inversion $S(t)=\frac1{2\pi i}\int_{(c)}\Gamma(s)P(2s)t^{-s}ds$ and the inverse
Laplace transform of a log singularity give the **family expansion**
$$S(t)=\sum_{k\le K}F_k(t)+\text{(zero families)}+O(t^{-\sigma}),\qquad
F_k(t)=\frac{\mu(k)}{k}\,t^{-1/(2k)}\sum_{j\ge0}\frac{(-1)^j\Gamma^{(j)}(1/(2k))}{L^{j+1}},$$
with zero-family coefficients $-\frac{\mu(m)}{m}n_\rho$, and the leading family to all
orders in $1/L$:
$$S(t)=\frac{\sqrt\pi}{\sqrt t}\Big[\frac1L+\frac{\gamma+2\log2}{L^2}
+\frac{(\gamma+2\log2)^2+\pi^2/2}{L^3}+\frac{c_3}{L^4}+\cdots\Big]+O(t^{-1/4}/L)$$
(the $O$-term is $F_2=-\tfrac12\Gamma(\tfrac14)t^{-1/4}/L$; under RH otherwise add zero
families).  The series is Gevrey-1 ($|c_j|\le C^jj!$), optimally truncated at
$j^\ast\approx L/2$ with minimal term $\simeq2\sqrt\pi/\sqrt L$; under RH the total zero
contribution is $\le10^{-4}t^{-1/4}/L$.

The **heat-trace form of RH** is
$$S(t)-I(t)=O_\varepsilon(t^{-1/4-\varepsilon})\ \ \forall\varepsilon>0
\quad\Longleftrightarrow\quad \mathrm{RH},\qquad I(t)=\int_2^\infty\frac{e^{-ty^2}}{\log y}dy,$$
unconditionally $S(t)-I(t)=O(t^{-1/2}e^{-c\sqrt L})$ (de la Vallée Poussin).

### 3.2 Value distribution of $P$ on vertical lines (`kk-prime-zeta-value-distribution.md`)

For fixed $\sigma>1$, $t\mapsto P(\sigma+it)$ is Bohr almost periodic with spectrum
$\{\log p\}$ (the $\log p$ are $\mathbb Q$-linearly independent), and its value
distribution is the law of the Steinhaus series $Z_\sigma=\sum_pp^{-\sigma}e^{i\theta_p}$
with independent uniform angles:

* the closure of the range is the annulus $r_\sigma\le|z|\le P(\sigma)$,
  $r_\sigma=\max(0,2^{1-\sigma}-P(\sigma))$;
* the law is rotation invariant, its argument is uniform and independent of the modulus,
  it has a $C^\infty$ density on $\mathbb C$ (no atoms);
* moments: $E|Z|^{2k}=\sum_{n\ge1}a_k(n)^2n^{-2\sigma}$,
  $\sum_kE|Z|^{2k}u^k/(k!)^2=\prod_pI_0(2\sqrt u\,p^{-\sigma})$,
  $E|Z|^2=P(2\sigma)$, $E|Z|^4=2P(2\sigma)^2-P(4\sigma)$,
  $E|Z|^6=6P(2\sigma)^3-9P(2\sigma)P(4\sigma)+4P(6\sigma)$;
* spikes: $|P(\sigma+it)|\le P(\sigma)$ with equality iff $t=0$; as $\sigma\downarrow1$
  the law converges to that of $\sum_p p^{-1}e^{i\theta_p}$ with support $\mathbb C$;
* $P$ is zero-free in $\Re s\ge\sigma_\ast=1.779544653546994\ldots$ (the unique root of
  $P(\sigma)=2^{1-\sigma}$) and has zeros in $1<\Re s<\sigma_\ast$: exactly four in
  $1.005\le\Re s\le1.78$, $0<\Im s\le80$, all simple;
* the spectral measure of $t\mapsto P(\sigma+it)$ is the atomic measure
  $\sum_pp^{-2\sigma}\delta_{\log p}$.

### 3.3 Finite sieve stages and Ramanujan duality (`kk-sieve-ramanujan.md`)

Replacing prime $|k|$ by $(k,P)=1$ turns the momentum set into a finite union of cosets
$r+P\mathbb Z$ ($r\in(\mathbb Z/P)^\times$); Poisson duality is then exact and the dual
coefficients are Ramanujan sums $c_P(m)=\sum_{d\mid(m,P)}d\,\mu(P/d)$.  Results:

* exact duality with the correct normalisation, and the exact finite-sieve
  decomposition of the prime sum (the "primes are the units below $y^2$" identity with
  the composite correction and boundary terms);
* **exact modularity of every finite stage**: a weight-$1/2$ theta series on
  $\Gamma_0(4P_y^2)$ (level dividing $4P_y^2$);
* the cost of the dual description: a rigorous truncation bound and the width
  $M\approx P\sqrt{t\log(1/\varepsilon)}/\pi$, with a matching lower bound for the
  termwise absolute tail;
* the error of prime extraction from the sieve is carried by composites with all prime
  factors $>y$, supported on $n\ge q_{>y}^2>y^2$, with explicit Gaussian bounds.

No single congruence group handles the limit $y\to\infty$; the level grows with $P$.

### 3.4 Euler products, second quantisation and the primon gas (`kk-primon-gas.md`)

The primon Fock space (modes labelled by primes or prime powers, energy $\log p$, number
$\Omega(n)$) has grand-canonical partition function
$\zeta(\beta)=\prod_p(1-p^{-\beta})^{-1}$, with the Euler-transform (Witt) identity
$\log\zeta(\beta)=\sum_{k\ge1}P(k\beta)/k$.  The Hagedorn singularity at $\beta_H=1$ and
the canonical (fixed particle number) asymptotics are analysed together with the
multiplier of the Hagedorn residue, bounded-occupancy ($q$-bounded) variants, the
general Euler transform (what "second quantisation repairs the prime restriction"
means), the role of the zeros and of the functional equation, and the comparison of the
full KK tower with its prime-restricted momentum version.

---

## 4. Weil's explicit formula and the zeros as dual spectrum
(`kk-weil-explicit-formula.md`)

For even real $F\in C_c^\infty(\mathbb R)$ put $\varphi(t)=\int F(u)e^{itu}du$ and
$\Phi(\tfrac12+it)=\varphi(t)=\int F(u)e^{(s-1/2)u}du$.  Then (**Weil's explicit
formula**)
$$\Phi(1)+\Phi(0)-\sum_\rho\Phi(\rho)
=\sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\big(F(\log n)+F(-\log n)\big)
-\frac{1}{2\pi}\int_{\mathbb R}\varphi(t)\Big[-\log\pi+\Re\psi\big(\tfrac14+\tfrac{it}{2}\big)\Big]dt,$$
and its even form $2\varphi(i/2)-\sum_\rho\varphi((\rho-\tfrac12)/i)=\cdots$.  The proof
runs through Mellin inversion, the contour shift of $-\zeta'/\zeta$ to $\Re s=\tfrac12$,
the functional-equation identity
$\Re(-\zeta'/\zeta(\tfrac12+it))=-\tfrac12\log\pi+\tfrac12\Re\psi(\tfrac14+\tfrac{it}{2})$
and the zero symmetry $\rho\mapsto1-\rho$.  A half-line form (3.7) holds on
$C_c^\infty(0,\infty)$ with a boundary prescription.

**The Weil quadratic form.**  With $g=f*\tilde f$ ($\tilde f(x)=\overline{f(-x)}$)
$Q(f)=\sum_\rho\hat g((\rho-\tfrac12)/i)$; for even real $f$ this is
$\sum_\rho F((\rho-\tfrac12)/i)^2$, and under RH $Q(f)=2\sum_{\gamma>0}F(\gamma)^2\ge0$.
Weil's criterion (Theorem 4.3): RH is equivalent to $Q(f)\ge0$ for every even real
$f\in C_c^\infty$ (the converse is Weil 1952).

**The archimedean identity** (Lemma 4.1), for $g$ even, real, supported in $[-2L,2L]$,
$C^2$ near $0$ with $g'(0)=0$:
$$\frac{1}{2\pi}\int_{\mathbb R}\hat g(t)\Big[\Re\psi\big(\tfrac14+\tfrac{it}{2}\big)-\log\pi\Big]dt
=-\big(\gamma+\log\pi+\log(1-e^{-4L})\big)g(0)+\int_0^{2L}\frac{2[e^{-2x}g(0)-e^{-x/2}g(x)]}{1-e^{-2x}}dx,$$
proved from Gauss's representation
$\psi(z)=-\gamma+\int_0^1\frac{1-s^{z-1}}{1-s}ds$ by the substitution $s=e^{-2x}$ and
Fourier inversion.  Inserting it into the explicit formula gives the **prime-only
formula**
$$Q(f)=2F(i/2)^2-\big(\gamma+\log\pi+\log(1-e^{-4L})\big)g(0)
+\int_0^{2L}\frac{2[e^{-2x}g(0)-e^{-x/2}g(x)]}{1-e^{-2x}}dx
-2\sum_{\substack{n\ge2\\\log n<2L}}\frac{\Lambda(n)}{\sqrt n}g(\log n).$$

**Certificates.**  The explicit formula (3.1)/(3.2) is checked at 48 digits (Table 3.1:
residuals $7.4\cdot10^{-35}$ to $7.0\cdot10^{-46}$ for $a=0.5,1,2$); the prime-only
formula and the Gaussian identities to $10^{-45}$–$10^{-58}$; the archimedean identity
(4.3) on $g=(1-x^2)^{16}$ to $4.5\cdot10^{-33}$; the half-line formula (3.7) to
$8\cdot10^{-17}$; the $16\times16$ even-Legendre matrix of the polarized Weil form is
positive definite with smallest eigenvalues $9.4039239445\cdot10^{-7}$ ($L=0.5$) and
$5.7498743821\cdot10^{-16}$ ($L=0.8$) — a finite-dimensional numerical certificate, not
a proof of (4.8).  The zero ordinates are not a lattice (Proposition 6.1: the
$\mathbb Q$-span of the $\gamma$'s has infinite dimension; no scale invariance, no
$T$-duality, no $L$-dependence — Proposition 6.2).  The prime-restricted spectral zeta
is $Z_{p,L}(s)=2(L/2\pi)^{2s}P(2s)$; its singularities, Estermann's natural boundary
$\Re s=0$, and the PNT/RH characterisations are recorded in Theorem 6.3.

**Lean status (20 December 2026).**  `results/lean/weil_positivity/weil_explicit_formula.lean`
(namespace `WeilEF`) proves the zero-side core: `EvenRealTest` ($C^\infty$, compact
support, even), entire `Phi`, `Phi_convSelf : Phi (f*f) s = (Phi f s)^2`,
`NontrivialZero` with `conj` and `one_sub`, `zeroSet`, `Qtrunc`, the square form and the
pairing `Qtrunc_pairing_of_RH` $=2\sum_{\gamma>0}F(\gamma)^2+\mathbf 1_{1/2\in\mathrm{zeroSet}(T)}F(0)^2$,
`weil_criterion_mp` and the named hypotheses `ExplicitFormula31`, `ExplicitFormula`,
`ArchimedeanIdentity`, `WeilConvergence`, `WeilConverse`; `weilQ_eq_geometric` derives
(4.7) from them and `weil_criterion_geometric` gives RH ⇔ prime-side positivity.  The
companion files are `zero_structure.lean` (zeros of ζ: `nontrivialZero_iff`,
`trivial_zero_iff`, symmetries, `zerosInStrip`, `finite_nontrivialZeros_im_le`,
ball-vs-strip under RH), `weil_positivity_mult.lean` (multiplicity `zetaZeroMult =
analyticOrderNatAt riemannZeta`, the weighted `QmultTrunc` and its pairing),
`Audit.lean` (pole identities, `Qstrip_eq_Qtrunc_of_RH`, `WeilConvergenceC`),
`Legendre16.lean` (rational Cholesky certificates: any Hermitian $16\times16$ matrix
within $10^{-11}$ ($L=0.5$) or $10^{-19}$ ($L=0.8$) entrywise of $B=L^\ast L+c\cdot1$ is
positive definite), and `halfline/HalfLine.lean` (the half-line form (3.7) from
`ExplicitFormula31` + `ArchimedeanIdentityGen`, with the converse on functions vanishing
near 0).  Of the five named hypotheses of the base file, `ArchimedeanIdentity` (4.3) is
now proved unconditionally: five independent proofs of Gauss's digamma representation
(`unconditional/`, swarm `smxv6hr2s`) give `WeilArch.GaussDigamma`,
`WeilArch.archimedeanIdentity : WeilEF.ArchimedeanIdentity` and
`WeilArch.archimedeanIdentity_general_unconditional`.  The remaining named hypotheses are
`ExplicitFormula31`/`ExplicitFormula` (3.1)/(3.2), `WeilConvergence` and `WeilConverse`.

---

## 5. Indefinite cone sums and the golden-ratio amplitude
(`kk-rphi-cone-sums.md`, `kk-rphi-normalisation.md`)

For the two-time torus, in the gauge $2\pi/L_4=1$ and $r=L_4/L_0$,
$q(n_0,n_4)=n_4^2-r^2n_0^2$ and $S(k)=\sum_{n_4>k|n_0|}q^{-3}$; the rapidity is
$\eta=\operatorname{artanh}(rn_0/n_4)$, the chamber $n_4>r|n_0|$ is all $\eta$, and the
cone $n_4>k|n_0|$ is $|\eta|<\eta_{\max}(k)=\operatorname{artanh}(r/k)$.

**The theorem at $r=\varphi=(1+\sqrt5)/2$.**  With
$\mathcal Z=\zeta(3)L(3,\chi_5)=1.0275480117416704481\ldots$ and
$A=(2\varphi/\sqrt5)^{-3}=5\sqrt5/(8\varphi^3)=0.32991502812526287949\ldots$,
$$a_\eta(\varphi):=\lim_{T\to\infty}\frac{\Phi^{\mathrm{ch}}_\varphi(T)}{T}
=\frac{A\,\mathcal Z}{\log\varphi}
=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)=0.70447880442634964756\ldots,$$
and with $T=\eta_{\max}(k)$,
$$S(k)=\zeta(6)+a_\eta(\varphi)\,T+O(1),$$
with the explicit bounds
$|\Phi^{\mathrm{one}}_\varphi(T)-\frac{\Sigma_\ast}{2\log\varphi}T|\le0.404104$
($T\ge0$) and $|S(k)-\zeta(6)-a_\eta(\varphi)\operatorname{artanh}(\varphi/k)|\le0.808209$
($k>\varphi$), where $\Sigma_\ast=A\mathcal Z=0.3390035311938111574\ldots$.
The orbit sum is $\zeta(3)L(3,\chi_5)$ (the Dedekind zeta factor
$\zeta_{\mathbb Q(\sqrt5)}(3)$); the factor $2$ between one-sign and chamber sums and
the axis term $\zeta(6)=\pi^6/945$ are explicit.  The number
$5\sqrt5/(2\varphi^3\log\varphi)=4A/\log\varphi=2.7423684202639802\ldots$ that the
normalisation question originally produced is the geometric single-orbit-per-sector
coefficient; it is **not** the coefficient of the literal cone sum (the ratio
$4c/a_\eta=4/\zeta(3)L(3,\chi_5)=3.8927621427830815\ldots$ is the arithmetic orbit sum).

**Other quadratic irrationals.**  For $r=\sqrt D$ an exact identity and sawtooth:
$a_\eta(r)=2\zeta(6)P^+_D(3)/\log\varepsilon$ etc., with certified amplitudes; the
shift identity $a_\eta(r+k)=\bigl(\frac{r}{r+k}\bigr)^3a_\eta(r)$ for quadratic $r$ with
$r+r',rr'\in\mathbb Z$; the rational case $r=2$ has the exact value $2^{-9}$; the
staircase $S(k)$ has jumps at the rapidities of the lattice points.

**Lean.**  `results/lean/GeneralConeSum.lean`: Theorem 5 of the note for every real
quadratic `Setup` (orbit law, chamber decomposition, summability,
`tendsto_Phi_div : Phi T / T → W/log ε`, `aEta := 2W/log ε`, golden specialisation
`phiSetup_amplitude_eq`).  `results/lean/kk_fibre_complete/`: the fibre identity (12.6)
unconditional (`FibreGlue.fibreIdentity_final`), `squareDivSum_eq_fibreCount_final`,
and the $r=\varphi$ amplitude theorem (`amplitude_phi_Phi_final`,
`step4_closed_paper_final`, `Ssum_asymptotic_final`, `amplitude_summary_final`);
`results/lean/kk_fibre_m4/` gives a second independent proof of the same chain
(`FibreLocal.fibreIdentity`, `amplitude_phi_Phi_unconditional`); `AmplitudePhi.lean` is
the conditional glue.

---

## 6. Lean formalisation: what is machine-checked

| file(s) | what is proved | status |
|---|---|---|
| `lean/GeneralConeSum.lean` | Theorem 5 of `kk-rphi-cone-sums.md` for every real-quadratic `Setup`; `tendsto_Phi_div`, `tendsto_aEta`, `phiSetup_amplitude_eq` | unconditional |
| `lean/kk_fibre/` (8 files) | `Fibre.rho`, `squareDivSum`, the equivalence of fundamental forms with triples (`fibreEquivTriple`, `card_tripleData_eq = squareDivSum`) | unconditional |
| `lean/kk_fibre_complete/` | **fibre identity (12.6) and the $r=\varphi$ amplitude theorem**: `fibreIdentity_final`, `fibreIdentity_int_final`, `squareDivSum_eq_fibreCount_final`, `orbitZ_eq_zetaL_final`, `amplitude_phi_Phi_final`, `Phi_div_tendsto_aEtaPhi_final`, `step4_closed_paper_final`, `Ssum_asymptotic_final`, `amplitude_summary_final`; clean rebuild `bash build.sh` | unconditional |
| `lean/kk_fibre_m4/` | second independent chain (`T1`–`T8`, `Unconditional.lean`, `FibreIdentityComplete.lean`): `FibreLocal.fibreIdentity`, `amplitude_phi_Phi_unconditional` | unconditional |
| `lean/weil_positivity/weil_explicit_formula.lean` | zero-side core, `Qtrunc`, pairing, `weil_criterion_mp`, named hypotheses `ExplicitFormula31`/`ExplicitFormula`/`ArchimedeanIdentity`/`WeilConvergence`/`WeilConverse`, `weilQ_eq_geometric`, `weil_criterion_geometric` | proved; `ArchimedeanIdentity` (4.3) now discharged; explicit formula, convergence and converse open |
| `lean/weil_positivity/zero_structure.lean` | zeros of ζ: `nontrivialZero_iff`, `trivial_zero_iff`, symmetries, `zerosInStrip`, `finite_nontrivialZeros_im_le`, `zerosInBall_filter_eq_zerosInStrip` | unconditional |
| `lean/weil_positivity/weil_positivity_mult.lean` | multiplicity `zetaZeroMult = analyticOrderNatAt riemannZeta`, `QmultTrunc`, weighted pairing | unconditional |
| `lean/weil_positivity/Audit.lean`, `Legendre16.lean` | audit lemmas; rational Cholesky certificates `B05`, `B08` PosDef; conditional 16-mode positivity | proved; entrywise bound is an external 100-digit check |
| `lean/weil_positivity/halfline/HalfLine.lean` | half-line form (3.7) from `ExplicitFormula31` + `ArchimedeanIdentityGen`, converse on functions vanishing near 0 | proved from `ExplicitFormula31`; the general archimedean identity is now unconditional |
| `lean/weil_positivity/unconditional/` (five proofs: m6, m3, m4, m5, m1) | Gauss's digamma representation `WeilArch.GaussDigamma`; the archimedean identity (4.3) `WeilEF.ArchimedeanIdentity`; `archimedeanIdentity_general_unconditional`, `weilQ_eq_geometric_unconditional`, `weil_criterion_geometric_unconditional` | unconditional |

The remaining named hypotheses are the explicit formula (3.1)/(3.2), convergence of the
zero sum and Weil's converse.  The archimedean identity (4.3) was proved unconditionally
in the Gauss-digamma round (swarm `smxv6hr2s`, five accepted proofs in
`lean/weil_positivity/unconditional/`): two Beta-integral routes through the pole at
$t=0$ (m6, m3), a series representation (m4), the Bohr–Mollerup theorem (m5), and
convexity of $\log\Gamma$ with the identity theorem (m1).  Convergence of the zero sum is
`WeilEF.WeilConvergence`, reduced to the zero-counting bound $N(T)\le C\,T\log T$ by
`weilConvergence_of_zeroCounting` (`leftovers/m1_convergence/`); the explicit formula
(3.1)/(3.2) is not formalised (`leftovers/m4_contour/Contour.lean` derives
`ExplicitFormula31` from the Mellin–Perron, contour-shift, ball–strip and critical-line
integrability hypotheses), nor is Weil's converse `WeilEF.WeilConverse`.  (The test-function
class is $C^\infty$, `ContDiff ℝ ∞`; an earlier snapshot's `ContDiff ℝ ⊤` meant analytic
and was corrected.)

---

## 7. Corrections established by the audit
(`kk-lean-audit.md`, `kk-audit-synthesis.md`)

The independent audit reproduced every committed numerical certificate and found a
number of localised errors in the earlier notes, all corrected in the deep-dive volume.
The most substantive:

* the finite-sieve duality normalisation (factor $1/P$ vs $1/(2P)$) and the missing
  composite restriction and boundary terms in the prime-extraction formula
  (`kk-modular.md`);
* "measured" dual widths that were the script's input cutoffs, and the dual width
  formula $P\sqrt{t\log(1/\varepsilon)}/\pi$ (`kk-modular.md`);
* the large-$L$ finite-size correction of the free-energy density: the correction to
  $F/(AL)$ is $-\zeta(3)T/(2\pi L^3)$, falling as $L^{-3}$, not $L^{-2}$ (`kk-sum.md`);
* the constants $c_{1/2}=0.36126371135132857\ldots$ and the $\rho_1$ limit
  $-0.5214343723596+0.2411959164256i$ (`kk-rh.md`);
* the missing $\varphi^3$ in $\Sigma_\ast=\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)$
  and the identification of $a_\eta(\varphi)$ rather than $2.742$ as the coefficient of
  the literal cone sum (`kk-phi-lean.md`);
* the slope $1/(2\ln\varphi)=1.039043\ldots$ (unweighted point density) vs the weighted
  slope $a_\eta=0.704479\ldots$ (`kk-simul.md`);
* the null-winding pairs $(1,1),(2,1),(3,2),(3,8),(2,5)$ and the convergent $355/113$
  of $\pi$ (`kk-ctc.md`); the unit choice behind $|Q|=4\pi^2$ (`kk-6d-2time.md`);
* "unconditionally" in the numerical positivity statement R9 of
  `kk-weil-explicit-formula.md` → numerical only; the $\mathbb C$-vs-$\mathbb R$
  partial-order claim retracted elsewhere.

---

## 8. Open problems

* **RH and Weil positivity.**  The converse of Weil's criterion (Weil 1952) and the
  convergence of $\sum_\rho\Phi(\rho)$ for general test functions are not formalised;
  no claim about RH is made.  The 16-mode positivity is numerical.
* **The explicit formula in Lean.**  (4.3) is now unconditional (five proofs of Gauss's
  digamma representation, §6), and hence so is the half-line form (3.7).  The explicit
  formula (3.1)/(3.2) itself remains a named hypothesis, as do convergence of the zero
  sum (`WeilConvergence`, reduced to the zero-counting bound $N(T)\le C\,T\log T$) and
  Weil's converse (`WeilConverse`); the contour route in `leftovers/`
  (`m4_contour/Contour.lean`) still takes Mellin–Perron, a contour shift, ball–strip
  agreement and critical-line integrability as hypotheses.
* **General real-quadratic amplitude.**  Theorem 5 is proved for every real-quadratic
  `Setup`; the extension to all badly approximable $r$ (outside the quadratic case) is
  open.
* **Zeros of $P$.**  Only four zeros in a box of $1<\Re s<\sigma_\ast$ are certified;
  the distribution of the zeros of the prime zeta is not studied.
* **Signed truncation error** of the finite sieve, and the exact minimal level of the
  finite-sieve theta series.
* **Number-theoretic questions** left open in the notes: the natural boundary and the
  exact constants of $P$ beyond the quoted values; the spacing of the zero ordinates
  (non-lattice propositions are qualitative).

---

## Appendix: where to find everything

| item | file |
|---|---|
| the ten deep-dive notes | `kk-classical-reduction.md`, `kk-prime-heat-trace.md`, `kk-prime-zeta-value-distribution.md`, `kk-sieve-ramanujan.md`, `kk-primon-gas.md`, `kk-weil-explicit-formula.md`, `kk-rphi-cone-sums.md`, `kk-rphi-normalisation.md`, `kk-lean-audit.md`, `kk-audit-synthesis.md` |
| the volume | `kk-deep-dive.pdf` (146 pp; built by `build_kk_deep_dive.py`) |
| the Lean files | `lean/GeneralConeSum.lean`, `lean/AmplitudePhi.lean`, `lean/kk_fibre/`, `lean/kk_fibre_complete/`, `lean/kk_fibre_m4/`, `lean/weil_positivity/` |
| the scripts and certificates | `kk_classical.py`, `kk_spectrum.py`, `kk_prime_heat.py`, `vd_*.py`, `kk_sieve_ramanujan.py`, `kk_primon.py`, `kk_gas.py`, `kk_weil_certificates.py`, `kk_weil_positivity_matrix.py`, `k1_normalisation.py`, `k2_phi_certificate.py`, `k3_quadratic.py`, `cone_core.py`; outputs in `kphi_out/` and `*_output.txt` |
| the audit | `kk-lean-audit.md`, `kk_audit/`, `kk_audit_lean/` |
