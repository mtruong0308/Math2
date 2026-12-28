# m5 — direction d5: the half-line form (3.7) of Weil's explicit formula

**Member:** m5 (swarm `smxv585ng`)  **Direction:** d5 — Half-line form (3.7).
**Files:** `HalfLine.lean` (703 lines, namespace `WeilHalf`), `Axioms.lean`,
`Statements.lean`; `WeilExplicitFormula.lean` is a verbatim copy of the accepted
`results/lean/weil_positivity/weil_explicit_formula.lean` (namespace `WeilEF`) used as
a library.  Nothing outside `.ultramath/smxv585ng/m5/` was modified.

## What is proved and what is hypothesised

**Proved unconditionally** (no `sorry`, no `admit`, no `native_decide`, no new `axiom`):
the structural lemmas below, and the implication

* `WeilEF.ExplicitFormula31` (the even explicit formula (3.1) of the note) **and**
  `ArchimedeanIdentityGen` (the archimedean identity (4.3) of R5 Lemma 4.1, specialised to
  even real `C^∞` compactly supported test functions)
  **imply** the half-line form (3.7) of R4 Proposition 3.2 for every
  `φ ∈ C_c^∞(0,∞)` (`ContDiff ℝ ∞ φ`, `HasCompactSupport φ`, `φ = 0` on `(-∞,0]`).

**Converse (equivalence on functions vanishing near 0):** if the half-line limit holds for
every `φ ∈ C_c^∞(0,∞)` and `ArchimedeanIdentityGen` holds, then (3.1) holds for every even
real `g ∈ C_c^∞(ℝ)` that vanishes in a neighbourhood of `0`
(`explicitFormula31_of_halfLine_vanishing`).  The reflection `φ ↦ reflectTest φ` is a
bijection between `C_c^∞(0,∞)` and even `C_c^∞` functions vanishing near `0`, with inverse
`g ↦ reflectInv g`.

**Hypothesised** (exactly two named `Prop`s):
* `WeilEF.ExplicitFormula31` — the base file's named hypothesis (3.1); equivalently
  `WeilEF.ExplicitFormula` (3.2) via `WeilEF.explicitFormula31_iff`.
* `WeilHalf.ArchimedeanIdentityGen` — the general form of (4.3).  It is implied by the
  note's exact (4.3) statement with the note's own hypotheses
  (`WeilHalf.ArchimedeanIdentityNote → WeilHalf.ArchimedeanIdentityGen`, proved), and it
  implies the base file's named hypothesis `WeilEF.ArchimedeanIdentity`
  (`WeilHalf.archimedeanIdentity_of_gen`, proved).  It is **not** proved here.

Neither (3.1) nor (4.3) is proved in this file; no claim is made otherwise.

## The formalised statement of the half-line form

For `φ : ℝ → ℝ` define the bilateral Laplace transform and the reflection test function

```lean
noncomputable def Lphi (φ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (φ u : ℂ) * Complex.exp (s * (u : ℂ))
noncomputable def reflectTest (φ : ℝ → ℝ) : ℝ → ℝ :=
  fun u => Real.exp (u / 2) * φ u + Real.exp (-(u / 2)) * φ (-u)
```

The note's zero sum `Σ_ρ ∫_0^∞ φ(u) e^{ρu} du` is transcribed with the ball truncation
`WeilEF.zeroSet T` of the base file, **symmetrised under `ρ ↦ 1 - ρ`**:

`halfLine_form` (equation (3.7)):

```
ExplicitFormula31 → ArchimedeanIdentityGen → ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
  (∀ u ≤ 0, φ u = 0) →
  Tendsto (fun T => (1/2) * Σ_{ρ ∈ zeroSet T} (Lphi φ ρ + Lphi φ (1 - ρ))) atTop
    (𝓝 (Lphi φ 1 − (∫ x in Ioi 0, φ x / (e^{2x} − 1)) − (∑' n, Λ(n) φ(log n))))
```

(`halfLine_form'` is the same statement rearranged:
`Lphi φ 1 − (1/2) Σ_{ρ ∈ zeroSet T} (Lphi φ ρ + Lphi φ (1 − ρ)) →
(∫_0^∞ φ(x)/(e^{2x}−1) dx) + Σ_n Λ(n) φ(log n)`, i.e. precisely
`Σ_n Λ(n) φ(log n) = ∫ φ e^u − Σ_ρ ∫ φ e^{ρu} − ∫ φ/(e^{2u}−1)` in the limit.  The
symmetrisation is harmless: `sum_symm_one_sub` proves that for any finite set `S` with
`ρ ∈ S ↔ 1 - ρ ∈ S` the factor `1/2` may be dropped; the ball `zeroSet T` is only
conjugation-invariant, not `ρ ↦ 1 - ρ`-invariant.)

## Theorem / declaration inventory

| declaration (`WeilHalf.`) | note equation | statement |
|---|---|---|
| `Lphi` | (3.7) | `Lφ(s) = ∫_ℝ φ(u) e^{su} du` (bilateral Laplace transform) |
| `reflectTest` | (3.7) | `F(u) = e^{u/2}φ(u) + e^{-u/2}φ(-u)` (even reflection of `φ`); on `u ≥ 0`, `F(u) = e^{u/2}φ(u)` (`reflectTest_apply_of_nonneg`) |
| `reflectTest_even`, `reflectTest_contDiff`, `reflectTest_hasCompactSupport` | — | for `φ ∈ C_c^∞`, `F = reflectTest φ` is an `EvenRealTest` |
| `Phi_reflectTest` | (3.1)/(3.7) | `Φ_F(s) = Lφ(s) + Lφ(1 - s)` for all `s : ℂ` |
| `Lphi_zero` | (3.1) | `Lφ(0) = ∫_ℝ φ` |
| `archX_reflectTest` | (4.3) | `archX F L = -2 ∫φ - 2 ∫_0^∞ φ(x)/(e^{2x}-1) dx` whenever `supp φ ⊆ [-2L, 2L]` and `φ = 0` on `(-∞,0]` |
| `primeSumGen_reflectTest` | (3.1)/(3.7) | `primeSumGen F = 2 Σ_{n≥1} Λ(n) φ(log n)` |
| `sum_symm_one_sub` | (3.7) | for `ρ ↦ 1-ρ` symmetric finite `S`: `(1/2) Σ_{ρ∈S} (f ρ + f(1-ρ)) = Σ_{ρ∈S} f ρ` |
| `reflectInv`, `reflectInv_apply_of_pos/nonpos` | (3.7) | `φ(u) = e^{-u/2} g(u)` (`u>0`), `0` (`u ≤ 0`): inverse of `reflectTest` on even `g` vanishing near `0` |
| `reflectTest_reflectInv` | (3.7) | `reflectTest (reflectInv g) = g` for even `g` vanishing near `0` |
| `contDiff_reflectInv`, `hasCompactSupport_reflectInv` | — | `reflectInv g ∈ C_c^∞(0,∞)` for such `g` |
| `explicitFormula31_of_halfLine_vanishing` | (3.7) ⇒ (3.1) | half-line limit for all `φ ∈ C_c^∞(0,∞)` + `ArchimedeanIdentityGen` ⇒ (3.1) for every even `g ∈ C_c^∞` vanishing near `0` (converse of `halfLine_form`) |
| `ArchimedeanIdentityNote` | (4.3), R5 Lemma 4.1 | (4.3) with exactly the note's hypotheses: `g` even, continuous, `supp g ⊆ [-2L,2L]`, `C²` at `0`, `g'(0)=0` |
| `deriv_zero_eq_zero_of_even` | (4.3) | an even differentiable `g` has `g'(0)=0` |
| `archimedeanIdentityGen_of_note` | (4.3) | `ArchimedeanIdentityNote → ArchimedeanIdentityGen` |
| `ArchimedeanIdentityGen` | (4.3) | (4.3) for every `EvenRealTest g` with `2L < |u| → g u = 0` |
| `archimedeanIdentity_of_gen` | (4.3) | `ArchimedeanIdentityGen → WeilEF.ArchimedeanIdentity` (the `g = f*f` case) |
| `halfLine_form` | (3.7) | `ExplicitFormula31 → ArchimedeanIdentityGen →` half-line limit (above) |
| `halfLine_form_of_explicitFormula` | (3.2)+(3.7) | same from `WeilEF.ExplicitFormula` (via `explicitFormula31_iff`) |
| `halfLine_form'` | (3.7) | rearranged form `Lφ(1) − ½Σ → ∫φ/(e^{2u}−1) + ΣΛφ` |
| `integrable_of_contDiff_compactSupport`, `exists_support_radius_of_hasCompactSupport`, `exists_mul_abs_bound`, `integrableOn_phi_div_exp_sub_one`, `integrable_Lphi_integrand`, `exp_log_half_eq_sqrt` | — | auxiliary analytic lemmas (compact support radius, `|φ x| ≤ M x` near `0` by MVT, integrability of `φ(x)/(e^{2x}−1)` on `(0,∞)`, `e^{log n/2} = √n`) |

### Proof of the reduction (what `halfLine_form` does)

Put `F = reflectTest φ` (even, `C^∞`, compactly supported), so `F` is an `EvenRealTest`.
Take `L > 0` with `supp φ ⊆ [-2L, 2L]` (`exists_support_radius_of_hasCompactSupport`), so
`supp F ⊆ [-2L, 2L]`.

1. `Phi_reflectTest`: splitting `∫_ℝ = ∫_{u>0} + ∫_{u<0}` and substituting `u ↦ -u`
   in the second half gives `Φ_F(s) = ∫_0^∞ φ(u)(e^{su} + e^{(1-s)u}) du = Lφ(s)+Lφ(1-s)`.
2. `archX_reflectTest` (uses `archimedeanIdentityGen` at `F`, and `φ = 0` on `(-∞,0]`):
   `archIntegral F = archX F L = -(γ+logπ+log(1-e^{-4L}))·0 + ∫_0^{2L} 2[e^{-2x}·0 - e^{-x/2}F(x)]/(1-e^{-2x}) dx`,
   and on `x > 0`, `F(x)=e^{x/2}φ(x)`; extending `∫_0^{2L}` to `∫_0^∞` (support) and
   splitting `1/(1-e^{-2x}) = 1 + 1/(e^{2x}-1)` yields
   `archIntegral F = -2∫φ - 2∫_0^∞ φ(x)/(e^{2x}-1) dx`.
3. `primeSumGen_reflectTest`: `Λ(n)/√n·(F(log n)+F(-log n)) = 2Λ(n)φ(log n)` since
   `e^{log n/2}=√n` and `φ(-log n)=0` for `n ≥ 1`.
4. `WeilEF.ExplicitFormula31 F`: `Φ_F(1)+Φ_F(0) − Σ_{ρ∈zeroSet T} Φ_F(ρ) →
   primeSumGen F − archIntegral F`.  By (1)–(3) this reads
   `2Lφ(1)+2Lφ(0) − Σ_T(Lφ(ρ)+Lφ(1−ρ)) → 2ΣΛ(n)φ(log n) + 2∫φ + 2∫_0^∞ φ/(e^{2x}-1)`;
   using `Lφ(0)=∫φ` and dividing by `2` gives `halfLine_form`.

### Numerical sanity check (not part of the Lean proof)

For the compactly supported bump `φ(u) = exp(-1/(1-(u-4)²))` on `|u-4| < 1` and `0`
elsewhere (mpmath, 30 digits): `Lφ(1) = 26.21197423517705816`,
`∫_0^∞ φ/(e^{2x}-1) dx = 0.00020176982983549`, `Σ_n Λ(n)φ(log n) = 26.27809389109478704`,
so the right side of `halfLine_form'` is `-0.06632142574756437`.  The symmetrised zero sum
`Σ_{ρ∈zeroSet T} ½(Lφ(ρ)+Lφ(1-ρ))` over the first `K` conjugate pairs of zeros equals
`-0.0661181` (`K=10`), `-0.06632126` (`K=30`), `-0.0663214225` (`K=100`), with
differences `2.0e-4, 1.6e-7, 3.3e-9` from the target.  This confirms the signs and
normalisation of `halfLine_form` independently of the Lean proof.

## Axioms

`LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean` prints, for every declaration below,
`depends on axioms: [propext, Classical.choice, Quot.sound]`:

`Phi_reflectTest`, `archX_reflectTest`, `primeSumGen_reflectTest`, `Lphi_zero`,
`sum_symm_one_sub`, `deriv_zero_eq_zero_of_even`, `ArchimedeanIdentityGen`,
`ArchimedeanIdentityNote`, `archimedeanIdentityGen_of_note`,
`archimedeanIdentity_of_gen`, `archimedeanIdentity_of_note`, `halfLine_form`,
`halfLine_form_of_explicitFormula`, `halfLine_form'`,
`hasCompactSupport_reflectInv`, `contDiff_reflectInv`, `reflectTest_reflectInv`,
`explicitFormula31_of_halfLine_vanishing`.

`HalfLine.lean` contains no `sorry`, `admit`, `native_decide` or `axiom`.

## Rebuild

```bash
cd .ultramath/smxv585ng/m5
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilExplicitFormula.olean WeilExplicitFormula.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o HalfLine.olean HalfLine.lean      # exit 0
LEAN_PATH="$PWD:$LEAN_PATH" lean Axioms.lean                          # axiom lines above
LEAN_PATH="$PWD:$LEAN_PATH" lean Statements.lean                      # #check signatures
```
(`LEAN_PATH="$PWD:$LEAN_PATH" lean HalfLine.lean` alone also exits 0.)

## Limitations (stated honestly)

* Both (3.1) and (4.3) remain hypotheses; this file only reduces the half-line form
  (3.7) to them.
* The zero sum in `halfLine_form` is the symmetrised ball truncation
  `½Σ_{ρ∈zeroSet T}(Lφ(ρ)+Lφ(1−ρ))`; the unsymmetrised `Σ_{ρ∈zeroSet T} Lφ(ρ)` equals
  it for any `ρ ↦ 1−ρ`-symmetric truncation family (`sum_symm_one_sub`), but passing from
  the ball truncation `zeroSet T` to such a family is a zero-counting statement not proved
  here.
* `φ` is required to vanish on `(-∞,0]` (i.e. `φ ∈ C_c^∞(0,∞)`), exactly as in R4
  Proposition 3.2; the boundary case `φ(0) ≠ 0` (equivalently even `g` with `g(0) ≠ 0`)
  is excluded by the note's boundary warning.  Correspondingly, the converse
  (`explicitFormula31_of_halfLine_vanishing`) is proved for even `g` vanishing near `0`;
  the boundary term at `0` is not recovered.
* `ArchimedeanIdentityGen` is the `C^∞` compactly supported specialisation of the note's
  (4.3); it is strictly weaker than the note's statement (`archimedeanIdentityGen_of_note`)
  and stronger than the base file's `WeilEF.ArchimedeanIdentity`
  (`archimedeanIdentity_of_gen`).  The direction `ArchimedeanIdentityGen → (4.3)` for
  merely continuous `g` is not addressed.
