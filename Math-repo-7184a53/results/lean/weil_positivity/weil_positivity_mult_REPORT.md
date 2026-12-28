# Task B / direction d2 — multiplicity-weighted Weil positivity

**Member:** m1 (swarm `smxv44sf4`).  
**Directory:** `.ultramath/smxv44sf4/m1/`.  
**Lean:** 4.33.1, Mathlib on `LEAN_PATH` (`import Mathlib` only).  
**Status:** compiles with `lean` exit 0; no `sorry`, `admit`, `native_decide`, or `axiom`
declarations; all `#print axioms` lines are `[propext, choice, Quot.sound]`.

## 0. What was done

The earlier snapshot (`weil_positivity.lean`, copied verbatim from
`.ultramath/smxuwhn05/m1/weil_positivity.lean`) defines the Weil quadratic form
`Qtrunc f T = ∑_ρ (Phi f ρ)^2` over the **distinct** nontrivial zeros in the ball
`|ρ| ≤ T`.  Audit caveat (i) of `results/kk-lean-audit.md` §4 is that the note's
`Σ_ρ` counts zeros **with multiplicity**, while Mathlib's `riemannZetaZeros` is a
`Set`.

The new file `weil_positivity_mult.lean` is a self-contained extension of the
snapshot which fixes this:

* It defines the multiplicity `zetaZeroMult ρ : ℕ` of a zero of `ζ` using
  Mathlib's analytic/meromorphic order API (`analyticOrderNatAt`, related to
  `meromorphicOrderAt` and to the meromorphic divisor `MeromorphicOn.divisor`).
* It proves that every nontrivial zero has positive finite multiplicity, that the
  multiplicity is invariant under conjugation (using `riemannZeta_conj`), and that
  `ζ z = (z - ρ)^(zetaZeroMult ρ) * g z` near `ρ` with `g ρ ≠ 0` analytic.
* It defines the multiplicity-weighted truncated Weil sum
  `QmultTrunc f T = Σ_{ρ nontrivial, |ρ| ≤ T} mult(ρ) * (Phi f ρ)^2`
  (`zerosWithMult` is the multiset version repeating each zero according to its
  multiplicity) and proves RH ⇒ nonnegativity, reality, monotonicity in `T`, the
  symmetric-limit statement, the exact real sum formula, and the conjugation-pairing
  form `2 Σ_{ρ.im>0} + Σ_{ρ.im=0}` of (4.2).
* It relates the multiplicity-weighted sum to the distinct-zero snapshot:
  equality when zeros in the ball are simple, and a pointwise domination inequality
  under RH.
* It states the multiplicity-weighted Weil criterion `RH ↔ WeilMultPositivity`
  with the converse isolated as the named hypothesis `WeilMultConverse`, and the
  `Q`-form version with the additional named hypothesis `WeilMultConvergence`
  (existence of the symmetric limit).  Neither hypothesis is proved.

**What is still not formalised:** absolute convergence/existence of the limit
(`WeilMultConvergence`), Weil's 1952 converse (`WeilMultConverse`), the vertical
strip cutoff `|γ| ≤ T` (the file still truncates by the compact ball `|ρ| ≤ T`),
complex-valued/Schwartz test functions, and the explicit formulas
(3.1)/(3.2)/(4.3)/(4.7).  These are stated as gaps, not claimed.

## 1. Files and exact rebuild commands

Run from `.ultramath/smxv44sf4/m1/`:

```bash
# Main self-contained deliverable (snapshot + multiplicity layer, 985 lines)
LEAN_PATH="$PWD:$LEAN_PATH" lean weil_positivity_mult.lean > axioms_mult.out 2>&1
echo $?                      # 0
wc -l axioms_mult.out        # 61 lines (all #print axioms output)

# Verbatim copy of the earlier snapshot (391 lines, SHA-256 identical to source)
LEAN_PATH="$PWD:$LEAN_PATH" lean weil_positivity.lean > axioms_snapshot.out 2>&1
echo $?                      # 0
```

In this VM `lean` resolves Mathlib from the prebuilt `LEAN_PATH`; setting
`LEAN_PATH="$PWD:$LEAN_PATH"` is harmless and makes any local imports work.  The
main file imports only `Mathlib` (it does not import local `.olean` files), so
`lean weil_positivity_mult.lean` alone also works.

## 2. Axioms output

`axioms_mult.out` contains exactly 61 `#print axioms` lines, 18 inherited from the
snapshot and 43 for the new multiplicity declarations.  Every line has the form

```
'WeilPositivity.<name>' depends on axioms: [propext, choice, Quot.sound]
```

(`choice` is the pretty-printer name for `Classical.choice`; the audit §4 notes
the same display.)  Verified by

```bash
awk -F'depends on axioms: ' '{print $2}' axioms_mult.out | sort | uniq -c
#  61 [propext, choice, Quot.sound]
grep -v "depends on axioms" axioms_mult.out | wc -l   # 0
grep -c "sorryAx" axioms_mult.out                      # 0
```

There are no `sorry`, `admit`, `native_decide`, or `axiom` declarations in the
source (checked by whole-word grep).

## 3. New definitions and theorems (multiplicity layer)

The notation below matches `results/kk-weil-explicit-formula.md` §1/§4:
`F = fhat f` with `fhat f z = ∫_ℝ f(u) e^{izu} du`; `Φ(s) = fhat f ((s-1/2)/i)
= ∫_ℝ f(u) e^{(s-1/2)u} du`; `S_T = {ρ : NontrivialZero ρ ∧ |ρ| ≤ T}`.

### 3.1 Multiplicity of a zero

| declaration | statement (summary) | note match / role | status |
|---|---|---|---|
| `analyticAt_riemannZeta_of_ne_one` | `z ≠ 1 → AnalyticAt ℂ riemannZeta z` | `ζ` analytic away from its pole | proved |
| `analyticOrderAt_riemannZeta_ne_top` | `z ≠ 1 → analyticOrderAt ζ z ≠ ⊤` | order of vanishing finite away from `1` | proved |
| `zetaZeroMult (ρ : ℂ) : ℕ` | `analyticOrderNatAt riemannZeta ρ` | **multiplicity** `mult_ρ` of a zero | defined |
| `zetaZeroMult_cast_analyticOrderAt` | `ρ ≠ 1 → (zetaZeroMult ρ : ℕ∞) = analyticOrderAt ζ ρ` | order agrees with Mathlib analytic order | proved |
| `zetaZeroMult_pos` | `NontrivialZero ρ → 0 < zetaZeroMult ρ` | every nontrivial zero has mult ≥ 1 | proved |
| `meromorphicOrderAt_riemannZeta_eq_cast` | `NontrivialZero ρ → meromorphicOrderAt ζ ρ = (zetaZeroMult ρ : ℤ)` | agreement with `meromorphicOrderAt` | proved |
| `zetaZeroMult_spec` | `NontrivialZero ρ → ∃ g, AnalyticAt g ρ ∧ g ρ ≠ 0 ∧ ∀ᶠ z, ζ z = (z-ρ)^(zetaZeroMult ρ) * g z` | multiplicity is exact vanishing order | proved |
| `meromorphicAt_riemannZeta_of_ne_one` | `z ≠ 1 → MeromorphicAt riemannZeta z` | meromorphy on `{1}ᶜ` | proved |
| `meromorphicOn_riemannZeta` | `MeromorphicOn ζ {1}ᶜ` | domain of the divisor | proved |
| `zetaDivisor` | `MeromorphicOn.divisor ζ {1}ᶜ : locallyFinsuppWithin {1}ᶜ ℤ` | Mathlib meromorphic divisor of `ζ` | defined |
| `zetaDivisor_apply` | `z ≠ 1 → zetaDivisor z = (meromorphicOrderAt ζ z).untop₀` | divisor value = order | proved |
| `zetaDivisor_apply_nontrivialZero` | `NontrivialZero ρ → zetaDivisor ρ = (zetaZeroMult ρ : ℤ)` | divisor value = multiplicity | proved |
| `NontrivialZero_conj` | `NontrivialZero ρ → NontrivialZero (conj ρ)` | uses `riemannZeta_conj` | proved |
| `zetaZeroMult_conj` | `NontrivialZero ρ → zetaZeroMult (conj ρ) = zetaZeroMult ρ` | multiplicity conjugation invariance | proved |

### 3.2 Multiplicity-weighted truncated sums and (4.2)

| declaration | statement (summary) | note match / role | status |
|---|---|---|---|
| `zerosWithMult (T : ℝ) : Multiset ℂ` | `∑_{ρ∈S_T} replicate (zetaZeroMult ρ) ρ` | zeros counted **with multiplicity** | defined |
| `QmultTrunc f T` | `((zerosWithMult T).map (fun ρ => (Phi f ρ)^2)).sum` | finite multiplicity-weighted `Q_T(f)` | defined |
| `QmultTrunc_eq_sum` | `QmultTrunc f T = ∑_{ρ∈S_T} (zetaZeroMult ρ : ℂ) * (Phi f ρ)^2` | weighted-sum form of (4.1) | proved |
| `QmultTrunc_eq_ofReal_sum_of_RH` | under RH, `QmultTrunc f T = ofReal (∑_{ρ∈S_T} mult_ρ * (∫ f(u) cos(ρ.im u) du)^2)` | real sum `Σ mult_ρ F(γ_ρ)^2` | proved |
| `QmultTrunc_re_eq_pairing_of_RH` | under RH, `(QmultTrunc f T).re = 2 * Σ_{ρ∈S_T, ρ.im>0} mult_ρ F(ρ.im)^2 + Σ_{ρ∈S_T, ρ.im=0} mult_ρ F(0)^2` | (4.2) with multiplicity and explicit `γ=0` term | proved |
| `re_QmultTrunc_nonneg_of_RH` | under RH, `0 ≤ (QmultTrunc f T).re` | (4.2) / B2 | proved |
| `im_QmultTrunc_eq_zero_of_RH` | under RH, `(QmultTrunc f T).im = 0` | B2 reality | proved |
| `QmultTrunc_re_mono_of_RH` | under RH, `T₁ ≤ T₂ → (QmultTrunc f T₁).re ≤ (QmultTrunc f T₂).re` | monotone truncations | proved |
| `Qtrunc_re_le_QmultTrunc_re_of_RH` | under RH, `(Qtrunc f T).re ≤ (QmultTrunc f T).re` | distinct-zero sum ≤ multiplicity sum | proved |
| `conj_mem_zerosInBall_filter` | `S_T` closed under conjugation | pairing lemma | proved |
| `sum_eq_two_mul_pos_add_zero` | finite conjugation-invariant sum = `2 * upper + real axis` | finite pairing lemma | proved |

### 3.3 Symmetric limits and the conditional criterion (4.8)

| declaration | statement (summary) | note match / role | status |
|---|---|---|---|
| `WeilMultSum f L` | `Tendsto (fun T => QmultTrunc f T) atTop (𝓝 L)` | symmetric limit convention | defined |
| `RH_implies_WeilMultSum_nonneg` | `RH → WeilMultSum f L → L.im = 0 ∧ 0 ≤ L.re` | (4.2) limit form | proved |
| `IsWeilMultLimit f L` | `Tendsto (fun T => (QmultTrunc f T).re) atTop (𝓝 L)` | real-limit form | defined |
| `weilMultSum_of_isWeilMultLimit` | under RH, real limit implies complex limit | equivalence of forms | proved |
| `WeilMultPositivity` | `∀ f L, EvenRealTest f → IsWeilMultLimit f L → 0 ≤ L` | positivity statement of (4.8) | defined |
| `weilMultPositivity_of_RH` | `RH → WeilMultPositivity` | easy direction | proved |
| `WeilMultQ f` | limit if it exists, else `0` | totalised `Q(f)` | defined |
| `WeilMultQ_eq_of_tendsto` | `IsWeilMultLimit f L → WeilMultQ f = L` | — | proved |
| `WeilMultConvergence` | `∀ f, EvenRealTest f → ∃ L, IsWeilMultLimit f L` | **unproved named hypothesis** | not proved |
| `WeilMultPositivityQ` | `∀ f, EvenRealTest f → 0 ≤ WeilMultQ f` | `Q`-form positivity | defined |
| `weilMultQ_nonneg_of_WeilMultPositivity` | `WeilMultConvergence → WeilMultPositivity → WeilMultPositivityQ` | — | proved |
| `weil_mult_criterion_mp` | `RH → WeilMultPositivityQ` | forward direction (4.8) | proved |
| `WeilMultConverse` | `WeilMultPositivity → RiemannHypothesis` | **unproved named hypothesis** (Weil 1952) | not proved |
| `weil_mult_criterion_of_converse` | `WeilMultConverse → (RH ↔ WeilMultPositivity)` | conditional Weil criterion | proved from hypothesis |
| `weil_mult_criterion_Q_of_converse` | `WeilMultConverse → WeilMultConvergence → (RH ↔ WeilMultPositivityQ)` | conditional `Q`-form | proved from hypotheses |
| `QmultTrunc_eq_Qtrunc_of_simple` | if all `ρ ∈ S_T` are simple, `QmultTrunc f T = Qtrunc f T` | relation to snapshot | proved |
| `AllNontrivialZerosSimple` | `∀ ρ, NontrivialZero ρ → zetaZeroMult ρ = 1` | global simplicity statement | defined |
| `QmultTrunc_eq_Qtrunc_of_all_simple` | `AllNontrivialZerosSimple → QmultTrunc f T = Qtrunc f T` | relation to snapshot | proved |

## 4. Inherited snapshot declarations (present verbatim in `weil_positivity_mult.lean`)

The snapshot contributes the following, all re-compiled and axiom-checked in the
new file: `EvenRealTest` (`ContDiff ℝ ⊤ ∧ HasCompactSupport ∧ Function.Even`),
`fhat`, `Phi`, `integrable_Phi_integrand`, `Phi_eq_fhat`, `Phi_conj`,
`Phi_one_sub`, `Phi_one_eq_Phi_zero`, `Phi_critical_line`, `NontrivialZero`,
`NontrivialZero.zeta_eq_zero`, `zerosInBall`, `mem_zerosInBall`, `Qtrunc`,
`Phi_sq_eq_of_RH`, `re_Qtrunc_nonneg_of_RH`, `im_Qtrunc_eq_zero_of_RH`,
`Qtrunc_re_mono_of_RH`, `WeilSum`, `RH_implies_WeilSum_nonneg`, `IsWeilLimit`,
`weilSum_of_isWeilLimit`, `WeilPositivity`, `weilPositivity_of_RH`, `WeilQ`,
`WeilQ_eq_of_tendsto`, `WeilConvergence`, `WeilPositivityQ`,
`weilQ_nonneg_of_WeilPositivity`, `weil_criterion_mp`, `WeilConverse`,
`weil_criterion_of_converse`, `weil_criterion_Q_of_converse`.  `Qtrunc` remains
the **distinct-zero** sum and is kept for comparison; the main multiplicity-weighted
object is `QmultTrunc`.

## 5. Line-by-line comparison with `kk-weil-explicit-formula.md` §4 and the audit checklist §3.2

* **Fourier normalisation (§1, checklist row 1).** `fhat f z = ∫ u, f u * exp(I*z*u)`
  with no `2π`; `Phi f s = ∫ u, f u * exp((s - 1/2) * u)`; `Phi_eq_fhat` proves
  `Phi f s = fhat f ((s - 1/2) / I)`.  This is exactly the note's convention
  `f̂(t) = ∫ f(u) e^{itu} du`, `Φ(s) = f̂((s-1/2)/i)`.  No Mathlib `𝓕` rescaling
  is used.
* **Pole terms (`Φ(1) + Φ(0)`).** `Phi_one_sub` gives `Φ(1 - s) = Φ(s)` for even
  `f`; `Phi_one_eq_Phi_zero` gives `Φ(1) = Φ(0)`, matching (3.1) → (3.2).  The
  positivity theorem (4.2) is a statement about the zero sum only, so no pole term
  appears in `QmultTrunc`/`WeilMultPositivity`.
* **Critical line.** `Phi_critical_line` proves
  `Φ(1/2 + iγ) = ∫ f(u) cos(γu) du ∈ ℝ` for `EvenRealTest f`; this is the
  ingredient in `Phi_sq_eq_of_RH` and all multiplicity-weighted squares.
* **Nontrivial zeros.** `NontrivialZero ρ := ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧
  ¬∃ n : ℕ, ρ = -2*(n+1)`, exactly filtering the trivial zeros and `s = 1` as
  required by checklist row 4; `ζ(0) = -1/2` so `s = 0` is not a zero.
* **Multiplicity (checklist row 6; audit caveat (i)).**  Resolved: `zetaZeroMult`
  is the analytic order `analyticOrderNatAt ζ ρ`, with lemmas
  `zetaZeroMult_pos`, `zetaZeroMult_spec`, `meromorphicOrderAt_riemannZeta_eq_cast`,
  `zetaDivisor_apply_nontrivialZero`, and conjugation invariance
  `zetaZeroMult_conj`.  `QmultTrunc` counts each nontrivial zero with this
  multiplicity via the multiset `zerosWithMult`; `QmultTrunc_eq_sum` is the
  weighted-sum form.  The old distinct-zero `Qtrunc` agrees when all zeros in the
  ball are simple (`QmultTrunc_eq_Qtrunc_of_simple`, `AllNontrivialZerosSimple`)
  and is dominated under RH (`Qtrunc_re_le_QmultTrunc_re_of_RH`).
* **Definition (4.1).**  For even real `f`, `Qg = F^2` and the note's
  `Q(f) = Σ_ρ F((ρ-1/2)/i)^2` is represented by the finite truncations
  `QmultTrunc f T = Σ_{ρ∈S_T} mult_ρ Φ(ρ)^2` (`Phi_eq_fhat` identifies `Φ` with
  `F((·-1/2)/i)`).  Restriction: `S_T` is the **closed ball** `|ρ| ≤ T`, not the
  vertical strip `|γ| ≤ T`; the symmetric limit is `WeilMultSum`/`WeilMultQ`;
  existence of the limit is the named hypothesis `WeilMultConvergence`.
* **Equation (4.2), `RH ⇒ Q(f) ≥ 0`.**  Proved for every `EvenRealTest f` and
  every multiplicity-weighted truncation: `re_QmultTrunc_nonneg_of_RH`,
  `im_QmultTrunc_eq_zero_of_RH`, `Qtrunc_re_le_QmultTrunc_re_of_RH`,
  `QmultTrunc_re_mono_of_RH`, `QmultTrunc_eq_ofReal_sum_of_RH`,
  `RH_implies_WeilMultSum_nonneg`, `weilMultPositivity_of_RH`,
  `weil_mult_criterion_mp`.  The exact pairing form
  `QmultTrunc_re_eq_pairing_of_RH` proves
  `Q_T(f) = 2 Σ_{ρ.im>0} mult_ρ F(ρ.im)^2 + Σ_{ρ.im=0} mult_ρ F(0)^2`
  (with `F(γ) = ∫ f(u) cos(γu) du`).  This is (4.2) with multiplicities and the
  `γ = 0` term kept explicitly; the note's displayed `2 Σ_{γ>0} F(γ)^2` omits
  this term (it vanishes if `ζ(1/2) ≠ 0`, which is not proved here).
* **Weil's criterion (4.8).**  `weil_mult_criterion_mp` proves the forward
  direction `RiemannHypothesis → WeilMultPositivityQ` (and
  `weilMultPositivity_of_RH` its limit form).  The converse is **not proved**: it
  is the named hypothesis `WeilMultConverse : WeilMultPositivity → RiemannHypothesis`.
  `weil_mult_criterion_of_converse` proves
  `WeilMultConverse → (RH ↔ WeilMultPositivity)` and
  `weil_mult_criterion_Q_of_converse` proves the `Q`-form conditional on
  `WeilMultConverse` and `WeilMultConvergence`.  The older snapshot has the same
  conditional criterion for the distinct-zero sum (`WeilConverse`).
* **Checklist row 7 (absolute convergence vs symmetric limit).**  Not proved; the
  truncation is by the compact ball and existence of the limit is the named
  hypothesis `WeilMultConvergence`.  Mathlib's
  `IsCompact.inter_riemannZetaZeros_finite` supplies finiteness of each `S_T`.
* **Checklist rows 8–12 (archimedean term, prime-only formula, complex `f`).**
  Not formalised: (3.1)/(3.2)/(4.3)/(4.7) are absent, only even real
  `C_c^∞` test functions are treated (`EvenRealTest`); no claim is made about
  complex-valued or Schwartz test functions, nor about positivity of the
  archimedean/prime-only side.
* **Hypothesised vs proved summary.**  Proved unconditionally (as implications
  with `hRH : RiemannHypothesis` as an explicit hypothesis):
  the multiplicity theory and all finite-sum identities, (4.2) in all the forms
  above, the forward direction of (4.8), and conditional equivalences from named
  hypotheses.  Explicit unproved hypotheses: `WeilMultConverse` (Weil 1952
  converse), `WeilMultConvergence` (existence of the multiplicity-weighted
  limit), and the inherited `WeilConverse`, `WeilConvergence`.
  `AllNontrivialZerosSimple` is a definition used only in conditional equality
  statements; it is not assumed by the main theorems.
