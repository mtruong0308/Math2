# T3 — Theorem 4.1(iii), concrete `r = √D` defect vanishing

## Deliverable

* `DefectSqrt.lean` — self-contained Lean 4 file (1293 lines), starts with `import Mathlib`,
  copies all definitions it needs, contains no `sorry`, `admit`, `native_decide` or new `axiom`.
* Compilation: `lean DefectSqrt.lean` exits **0** (≈10–22 s warm).
* Axiom audit (printed by the three `#print axioms` commands at the end of the file):

```
'TwistedOpen3.Setup.defectSqrt_zero' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen3.Setup.thm_defect_iii_zero_sqrt_concrete' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen3.Setup.defectSqrt_eq_half_twist' depends on axioms: [propext, choice, Quot.sound]
```

Thus every headline theorem has exactly `[propext, choice, Quot.sound]` (the same three
axioms with `choice`).

## Formalised statement (verbatim from `DefectSqrt.lean`)

Inside `namespace TwistedOpen3 namespace Setup` with `variable (S : Setup)`:

```lean
/-- **Theorem 4.1(iii), √D clause, concrete form.** At `r = √D` (`u² − Dv² = 1`, `u,v > 0`),
`P = σMσ = M⁻¹` and the symmetrised reduced-direction defect of every bounded twist in its
domain vanishes. -/
theorem thm_defect_iii_zero_sqrt_concrete (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : S.HasSqrtDefectMeans f) :
    (∀ n : ℤ × ℤ, sig (S.Mact (sig n)) = S.Minv n) ∧ S.defectSqrt f = 0
```

The same file also proves the unbundled vanishing theorem and the concrete Theorem 4.1(i)
formula:

```lean
theorem defectSqrt_zero (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (hm : S.HasSqrtDefectMeans f) : S.defectSqrt f = 0

theorem defectSqrt_eq_half_twist (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : S.HasSqrtDefectMeans f) :
    S.defectSqrt f = (1 / 2 : ℝ) *
      TIdSqrt S (fun n => f (S.Mact (sig n)) - f (sig n))
```

The conjugacy identity at `√D` is also formalised:

```lean
lemma sig_Mact_sig_eq_Minv (n : ℤ × ℤ) : sig (S.Mact (sig n)) = S.Minv n

lemma sig_Mpow_eq_MinvPow_sig (k : ℕ) (n : ℤ × ℤ) :
    sig (S.Mpow k n) = S.MinvPow k (sig n)

lemma Psqrt_comp_Msqrt_id (n : ℤ × ℤ) :
    sig (S.Mact (sig (S.Mact n))) = n
```

## Dictionary: Lean objects vs. paper notation (`results/tex/twisted-open.tex` §4)

| Paper | `DefectSqrt.lean` |
|---|---|
| `D > 1` non-square, `u,v > 0`, `u² − Dv² = 1` | `S : Setup` with `S.D`, `S.u`, `S.v`, `S.hpell` |
| `r = √D`, `Δ = log ε_r` | `S.r = Real.sqrt S.D`, `S.Delta = Real.log S.epsr` |
| `Q_r(n) = n₄² − r² n₀²`, chamber `n₄ > r|n₀|`, rapidity `ϑ(n)` | `S.Qr n`, `S.chamber n`, `S.rap n` |
| `M = [[u, Dv], [v, u]]`, `σ(n₄,n₀) = (n₄,−n₀)`, `M⁻¹` | `S.Mact`, `sig`, `S.Minv`; iterates `S.Mpow`, `S.MinvPow` |
| primitive reduced direction `d_O`: `gcd(d₄,d₀)=1`, chamber, `0 < ϑ(d_O) ≤ Δ` | `S.Reduced d := primitive d ∧ S.chamber d ∧ 0 < S.rap d ∧ S.rap d ≤ S.Delta` |
| weight `w_O = ((r−r′)/(2r m_O))³`; at `r=√D` this is `Q_r(d_O)^{-3}` | `S.w d = 1 / (S.Qr d)^3` |
| one-sided ray average `ζ(6)^{-1} Σ_{m≥1} m^{-6} f(m d)` | `rayAverage f d` |
| ladder mean `μ_O(f) = lim_K K^{-1} Σ_{k<K} rayAverage f(M^k d_O)` | `ladderMeanSeq S f d K`, `muSqrt S d f = limUnder atTop …` |
| `W = Σ_O w_O` | `S.W = ∑' d : {d // S.Reduced d}, S.w d` |
| `T_id(ε) = W^{-1} Σ_O w_O μ_O(ε)` | `TIdSqrt S f = (∑' d, S.w d * muSqrt S d f) / S.W` |
| `T_σ(ε) = T_id(ε∘σ)` | `TsigmaSqrt S f = TIdSqrt S (fun n => f (sig n))` |
| `ρ(ε) = ½(T_id(ε)+T_σ(ε))` | `rhoSqrt S f = (TIdSqrt S f + TsigmaSqrt S f) / 2` |
| `D(ε) = ρ(ε∘M) − ρ(ε)` | `defectSqrt S f = rhoSqrt S (fun n => f (S.Mact n)) - rhoSqrt S f` |
| domain: the relevant ladder limits exist | `HasSqrtDefectMeans S f` (limits of `ladderMeanSeq` for `f`, `f∘σ`, `f∘Mσ` for every reduced `d`) |

## Line-by-line comparison with the paper

Paper statement (`results/tex/twisted-open.tex`, Theorem 4.1(iii)):

> (iii) `σ M^k = P^k σ` with `P = σ M σ`; `P = M^{-1}` exactly when `r + r' = 0`.
> Hence the defect `D(ε) = ρ(ε∘M) − ρ(ε)` vanishes identically at `r = √D` and not at
> `r = φ`.

Comparison:

1. **`σ M^k = P^k σ`, `P = σMσ` at `√D`.** Proved concretely:
   `sig_Mpow_eq_MinvPow_sig` gives `σ(M^k n) = (M^{-1})^k(σ n)` (since at `√D`, `P = M^{-1}`),
   and `sig_Mact_sig_eq_Minv` gives `σ(M(σ n)) = M^{-1} n`, i.e. `P = σMσ = M^{-1}`.
   `Psqrt_comp_Msqrt_id` records the equivalent left-inverse identity `P(M n) = n`.
2. **"exactly when `r + r' = 0`".** The general quadratic-matrix criterion
   `P = M^{-1} ↔ T = r+r' = 0` is not re-proved here; it is already in the committed
   `results/lean/twisted_open_defect.lean` as `Pquad_eq_MquadInv_iff`,
   `Pquad_comp_Mquad_eq_id_iff`, `thm_defect_iii_trace_criterion` (and the `φ` non-equality
   `phi_Pquad_ne_inv`, `thm_defect_iii_phi_not_inv`). This file adds the concrete
   reduced-direction instantiation, which was the missing ingredient for T3.
3. **`D(ε) = 0` at `r = √D`.** Proved for every `Setup` and every bounded twist `f`
   (`∀ n, |f n| ≤ C`, `0 ≤ C`) in the domain `HasSqrtDefectMeans S f`, i.e. when the three
   families of one-sided ray-ladder limits `μ_d(f)`, `μ_d(f∘σ)`, `μ_d(f∘Mσ)` exist for every
   reduced direction `d`:
   * `rayAverage_comp_Mact` and the Cesàro shift lemma `tendsto_cesaroSeq_shift` give
     `μ_d(f∘M) = μ_d(f)` (`muSqrt_comp_Mact_eq_of_tendsto`);
   * the matrix identity `M σ M = σ` (`Mact_sig_Mact`) gives
     `(f∘Mσ)∘M = f∘σ`, hence by shift invariance
     `μ_d(f∘Mσ) = μ_d(f∘σ)` (`muSqrt_sigma_eq_Msigma_of_tendsto`);
   * termwise equality of the weighted sums then gives `T_id(f∘M) = T_id(f)` and
     `T_id(f∘Mσ) = T_id(f∘σ)`, so `defectSqrt_zero :
     rhoSqrt(f∘M) − rhoSqrt(f) = 0`.
   Summability of `w_d μ_d(g)` for bounded `g` is proved in `summable_weight_mu` using the
   reduced-direction weight bound `reduced_w_bound` copied from the committed
   `twisted_open_cor_bv.lean`.
4. **`defectSqrt_eq_half_twist`** additionally gives the concrete Theorem 4.1(i) identity
   `D(f) = ½ T_id(f∘Mσ − f∘σ)` at `√D` (with the paper's `1/W` normalisation), using
   `rayAverage_sub`, `muSqrt_sub_eq_of_tendsto` and `TIdSqrt_sub_of_means`.
5. **"and not at `r = φ`".** This clause is not re-proved in `DefectSqrt.lean`. It is
   already committed in `results/lean/twisted_open_defect.lean`:
   `defect_nonzero_at_phi`, `thm_defect_iii_nonzero_phi`, `D_A_pos`, `defect_Aind_numeric`
   (witness `1_{3∣n₄}`, defect `0.244891…`). T3's missing ingredient was the concrete `√D`
   instantiation; the `φ` ladder clauses are reused from that file.

## What is reused and what remains

* **Reused by copying (self-contained, no local imports):** the `Setup` arithmetic and
  reduced-direction weight/summability development from committed
  `results/lean/twisted_open_cor_bv.lean` (lines 273–1161: `r`, `Delta`, `Qr`, `chamber`,
  `rap`, `Mact`, `Minv`, `Reduced`, `w`, `lem_f2`, `reduced_Qr_ge`, `reduced_w_bound`,
  `summable_reduced_indicator`, `W`, `W_pos`, `Mpow` lemmas), and the ray-average /
  Cesàro-shift / ladder-mean pattern from committed `results/lean/twisted_open_defect.lean`
  (adapted from `MphiZ`/`RedPhi`/`muPhi` to the general `Setup` `Mact`/`Reduced`/`muSqrt`).
* **New in this file:** the concrete `√D` ray-ladder mean `muSqrt`, the concrete
  normalised functionals `TIdSqrt`, `TsigmaSqrt`, `rhoSqrt`, `defectSqrt`, the matrix
  identities `M σ M = σ` and `σ M^k = M^{-k} σ`, the shift-invariance and conjugation
  lemmas for the concrete ladder means, the summability of `w·μ`, and the headline theorems
  `defectSqrt_zero`, `thm_defect_iii_zero_sqrt_concrete`, `defectSqrt_eq_half_twist`.
* **Shortfall / caveat:** `ρ(ε)` and `D(ε)` are defined by the paper only where the ladder
  means `μ_O` exist. The theorem therefore carries `HasSqrtDefectMeans f` (the exact
  analogue of `HasDefectMeans` in the committed defect file); it does not assert a value
  for `D` on twists for which the defining limits fail. No library gap is involved: the
  missing concrete instantiation is completely formalised. The `φ` non-vanishing clause
  and the general trace criterion are in the committed `twisted_open_defect.lean`, not
  duplicated here.
