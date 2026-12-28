# T5 — Theorem 7.3 (`thm:phi2`, §7): the Dedekind-zeta identity at \(\varphi\)

## Deliverable and verification

* Main file: `T5_phi2.lean` (self-contained, starts with `import Mathlib`, 5589 lines).
* Command: `LEAN_PATH="$LEAN_PATH" lean T5_phi2.lean` — **exit 0** (about 16 s).
* No `sorry`, `admit`, `native_decide` or new `axiom`.
* `#print axioms` on the headline declarations prints
  `[propext, Classical.choice, Quot.sound]` for every one of them:
  `T5.zeta6R_mul_Rsum_eq`, `T5.zetaDedekind3_eq_zeta3_L`,
  `T5.thm_phi2_limit`, `T5.two_zetaDedekind3_div_DeltaPhi_eq_aEtaPhi`,
  `T5.thm_phi2_unconditional` (also for the main intermediate theorems
  `T5.aR_eulerProduct`, `T5.aR_local_factor`, `T5.cR_mul`).

The file is the concatenation of the shared definitions
(`results/lean/twisted_open_defs.lean`), the audited `twisted_open_phi1.lean`
development, the prime-splitting fragments of
`.ultramath/smxp5ywq2/m4/Arith.lean`, and the new arithmetic argument below.
Everything needed is copied into the one file; no local import is used.

## What is proved

Let
\[
  \zeta_{\Z[\varphi]}(3):=\zeta(6)\sum_{d\in\mathrm{RType}}N_R(d)^{-3},
  \qquad
  \mathrm{RType}=\{d=(d_1,d_2)\in\Z^2: N_R(d)>0,\ 0<d_2\le d_1,\ \gcd(d_1,d_2)=1\},
\]
the class-number-one primitive-direction expression used in the paper.  The new
theorem is the identity

```lean
T5.zeta6R_mul_Rsum_eq :
  Phi2.zeta6R * Phi2.Rsum =
    (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re
```

where `Phi2.zeta6R = ∑' m, ((m:ℝ)⁻¹)^6` and
`Phi2.Rsum = ∑' d : Phi2.RType, ((NR d.1 : ℝ)⁻¹)^3`.
Equivalently, with `T5.zetaDedekind3 := Phi2.zeta6R * Phi2.Rsum`:

```lean
T5.zetaDedekind3_eq_zeta3_L :
  T5.zetaDedekind3 = (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re
```

This closes the only missing hypothesis of `Phi2.thm_phi2_conditional`.
The paper's statement is restated in the formal vocabulary as:

```lean
T5.thm_phi2_unconditional :
  Filter.Tendsto (fun T : ℝ => Phi2.PhiChamberSum T / T) Filter.atTop
    (nhds TwistedOpen.aEtaPhi)

T5.thm_phi2_limit :
  Filter.Tendsto (fun T : ℝ => Phi2.PhiChamberSum T / T) Filter.atTop
    (nhds (2 * T5.zetaDedekind3 / Phi2.DeltaPhi))

T5.two_zetaDedekind3_div_DeltaPhi_eq_aEtaPhi :
  2 * T5.zetaDedekind3 / Phi2.DeltaPhi = TwistedOpen.aEtaPhi
```

Here `Phi2.PhiChamberSum T` is the formalisation of the paper's half-chamber sum
\(\Phi_\varphi(T)=\sum_{N_R(n)>0,\ 0<\vartheta(n)<T}N_R(n)^{-3}\), as defined in
`twisted_open_phi1.lean` / `results/tex/twisted-open.tex` §7, and
`TwistedOpen.aEtaPhi = (riemannZeta 3).re * (LSeries (fun n => (chi5 n : ℂ)) 3).re / Real.log φ`.
`Phi2.DeltaPhi = 2 * Real.log φ`.

## Line-by-line comparison with `results/tex/twisted-open.tex`

The source statement (lines 668–671) is
\[
  a_\eta(\varphi)=\frac{2\zeta_{\Z[\varphi]}(3)}{\Delta_\varphi}
  =\frac{\zeta(3)L(3,\chi_5)}{\log\varphi}=2.1353340841\ldots
\]

* `a_η(φ)` — formalised as the limit `Tendsto (fun T => Phi2.PhiChamberSum T / T) atTop (nhds _)` (`T5.thm_phi2_unconditional`, `T5.thm_phi2_limit`).  The equivalence with the paper's amplitude functional is the exact one used in `twisted_open_phi1.lean`; note the shared definitions' `TwistedOpen.PhiNorm` is the symmetric sum over both signs of \(\vartheta\), whereas `Phi2.PhiChamberSum` is the paper's chamber sum \(\{N_R>0,\vartheta>0\}\).  We did not add a separate proof of `PhiNorm T 1 = 2 * PhiChamberSum T` because `PhiNorm` also includes the axis \(\vartheta=0\).
* `2 ζ_{Z[φ]}(3)/Δ_φ` — formalised as `2 * T5.zetaDedekind3 / Phi2.DeltaPhi` in `T5.thm_phi2_limit`.  Here `T5.zetaDedekind3` is *defined* as \(\zeta(6)\sum_{d\in\mathrm{RType}}N_R(d)^{-3}\).  Thus the identity `ζ_{Z[φ]}(3) = ζ(6)Σ_d N_R(d)^{-3}` is built into the formal definition of the left side; we did not separately connect it to Mathlib's abstract `NumberField.dedekindZeta` for \(\mathbb Q(\sqrt5)\) (Mathlib has `dedekindZeta` but no Dedekind-zeta Euler product, ideal dictionary, or class-number-one theorem for this field).
* `ζ(3)L(3,χ_5)/log φ` — formalised as `TwistedOpen.aEtaPhi`; `T5.zetaDedekind3_eq_zeta3_L` and `T5.two_zetaDedekind3_div_DeltaPhi_eq_aEtaPhi` prove the equality with the left side.  Lean uses `(riemannZeta 3).re` and `(LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re`, i.e. the real values of the complex zeta and the Dirichlet L-series of the explicit mod-5 character `TwistedOpen.chi5`.
* `= 2.1353340841…` — **not formalised**.  No numerical evaluation or interval bound for `aEtaPhi` is proved in the file; this is the only literal part of the displayed display equation not represented by a Lean theorem.

## Proof outline of the new arithmetic ingredient

The argument is self-contained and avoids number-field ideal theory.

1. **Factorization of `InD` elements.**  For \(R=\Z[\varphi]=\mathrm{QuadraticAlgebra}\ \Z\ 1\ 1\), the `InD` fundamental domain (`0<x.im≤x.re`) meets each nonzero associate class once.  Writing \(x=(A,B)\) with \(g=\gcd(A,B)\) gives a bijection
   \(\{x\in R:\mathrm{InD}(x)\}\simeq\{m>0\}\times\mathrm{RType}\)
   (`T5.inDEquiv`), whence
   \[
     S_{\rm all}:=\sum_{x\in\mathrm{InD}}|N(x)|^{-3}
       =\zeta(6)\sum_{d\in\mathrm{RType}}N_R(d)^{-3}
       =\zeta(6)\,\mathrm{Rsum}
   \]
   (`T5.Sall_eq`).
2. **Counting ideals / multisets.**  Unique factorization in \(R\) (a Euclidean domain, from `Arith.lean`) gives
   \(\{x\in R:\mathrm{InD}(x)\}\simeq \mathrm{Multiset}(P)\), where
   \(P=\{x:\mathrm{InD}(x)\wedge \mathrm{Irreducible}(x)\}\) (`T5.inDEquivMultiset`).
   Let \(c_R(n)\) be the number of `InD` elements with \(|N|=n\); then
   \(S_{\rm all}=\sum_n c_R(n)n^{-3}\) (`T5.Sall_eq_tsum_aR`).
3. **Multiplicativity.**  For coprime \(m,n>0\), splitting a multiset of irreducibles by whether its norm is coprime to \(n\) yields
   \(c_R(mn)=c_R(m)c_R(n)\) (`T5.cR_mul`).
4. **Prime-power values.**  From the prime-splitting of `Arith.lean` (and a new ramified case for \(p=5\), `T5.ramified_class`):
   * if \(p\ne2,5\) and \(\chi_5(p)=1\), \(c_R(p^e)=e+1\);
   * if \(\chi_5(p)=-1\) (including \(p=2\)), \(c_R(p^e)=1\) for even \(e\) and \(0\) for odd \(e\);
   * for \(p=5\), \(c_R(5^e)=1\).
   These are `T5.cMult_split`, `T5.cMult_inert`, `T5.cMult_ramified`.
5. **Euler products.**  Since \(c_R(n)\le 4n\) (`T5.cR_le_four_mul`), the arithmetic function \(a(n)=c_R(n)n^{-3}\) is norm-summable and multiplicative; Mathlib's Euler product theorem gives
   \(\sum_n a(n)=\prod_p\sum_e a(p^e)\) (`T5.aR_eulerProduct`), and the local factors are evaluated by geometric series in `T5.aR_local_factor`.
6. **Comparison with \(\zeta(3)L(3,\chi_5)\).**  Euler products for the completely multiplicative functions \(n\mapsto n^{-3}\) and \(n\mapsto\chi_5(n)n^{-3}\) (`T5.zeta3_euler`, `T5.chi5_euler`), together with the local-factor identities, give
   \[
     \zeta(6)\mathrm{Rsum}
       =\prod_p\Bigl[(1-p^{-3})^{-1}(1-\chi_5(p)p^{-3})^{-1}\Bigr]
       =\zeta(3)L(3,\chi_5),
   \]
   which is `T5.zeta6R_mul_Rsum_eq`.  Taking real parts and identifying
   `(riemannZeta 3).re` and `(LSeries chi5 3).re` with the real series
   (`T5.riemannZeta_three_re`, `T5.LSeries_chi5_three_re`) completes the proof.

## Reuse from committed/partial files

* `results/lean/twisted_open_phi1.lean` (and the shared `twisted_open_defs.lean`): all definitions `Pt`, `NR`, `Mphi`, `phiRap`, `IsReducedPhi`, `chi5`, `PhiNorm`, `aEtaPhi`, and the entire staircase development culminating in `Phi2.PhiChamberSum_div_tendsto` and `Phi2.thm_phi2_conditional`; these are copied verbatim into `T5_phi2.lean`.
* `.ultramath/smxp5ywq2/m4/Arith.lean`: the Euclidean-domain/UFD infrastructure for \(R=\Z[\varphi]\), `repD`/`InD` normal forms, `irreducible_norm_prime_or_sq`, `split_classes`, `inert_class`, `exists_norm_prime_of_root`, `associated_of_dvd_of_abs_N_eq`.
* New in this file: `T5A`–`T5I` (the content/`RType` bijections, the multiset factorization equivalence, multiplicativity and prime-power counts, the ramified \(p=5\) class, Euler products and local factors, and `zeta6R_mul_Rsum_eq`), plus the three final wrappers `thm_phi2_limit`, `two_zetaDedekind3_div_DeltaPhi_eq_aEtaPhi`, `thm_phi2_unconditional`.
