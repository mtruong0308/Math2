/-
# `Z 1 = 18` inside Lean: the counting reduction

Assembly of the zero count of `ζ` in the window `W = [-25/2,5/2] × [-79/2,79/2]`.

Definitions `W`, `ZetaA`, `Z` are copied verbatim from
`results/hurwitz_zeros_concrete_basecounts.lean` lines 573, 579, 584 (which are in turn the
definitions of `namespaces` `HurwitzConcrete` / `HurwitzZerosAudit` of
`results/hurwitz_zeros_stability.lean`, lines 1342, 1767, 1836).
-/
import Mathlib

open Complex Filter Topology Set
open scoped Classical

namespace ZetaAssembly

/-! ## 0. The definitions (copied verbatim) -/

/-- The window, copied from `results/hurwitz_zeros_concrete_basecounts.lean` line 573. -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

/-- `ζ(·,a)`, copied from `results/hurwitz_zeros_concrete_basecounts.lean` line 579. -/
noncomputable def ZetaA (a : ℝ) : ℂ → ℂ := fun s => HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s

/-- The zero count, copied from `results/hurwitz_zeros_concrete_basecounts.lean` line 584. -/
noncomputable def Z (a : ℝ) : ℕ := ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat

/-! ## 1. Glue copied verbatim from the project files -/

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 587-594. -/
theorem ZetaA_one : ZetaA 1 = riemannZeta := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  funext s
  rw [ZetaA, h1, HurwitzZeta.hurwitzZeta_zero]

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 766-771. -/
theorem analyticAt_riemannZeta_of_ne {x : ℂ} (hx : x ≠ 1) : AnalyticAt ℂ riemannZeta x := by
  have h : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt)
      isOpen_compl_singleton
  exact h x (by simpa using hx)

/-! ## 1. `ζ(·,a)` is meromorphic at the pole `s = 1` (copied) -/

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 709-711. -/
theorem analyticAt_of_differentiable {f : ℂ → ℂ} (h : Differentiable ℂ f) (x : ℂ) :
    AnalyticAt ℂ f x :=
  (analyticOnNhd_univ_iff_differentiable.mpr h) x (Set.mem_univ x)

/-- `ζ(·,a)` has the simple pole `1/(s-1)` at `s = 1`, so it is meromorphic there. -/
theorem meromorphicAt_hurwitzZeta_one (a : UnitAddCircle) :
    MeromorphicAt (HurwitzZeta.hurwitzZeta a) 1 := by
  have hne : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), s.Gammaℝ ≠ 0 := by
    have hcont : ContinuousAt (fun s : ℂ => s.Gammaℝ⁻¹) 1 :=
      Complex.differentiable_Gammaℝ_inv.continuous.continuousAt
    have hval : (1 : ℂ).Gammaℝ⁻¹ ≠ 0 := by
      rw [Complex.Gammaℝ_one]
      norm_num
    filter_upwards [hcont.eventually_ne (y := 0) hval] with s hs
    intro h0
    exact hs (by rw [h0]; simp)
  have hGan : AnalyticAt ℂ
      (fun s : ℂ => HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / s.Gammaℝ) 1 := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hne] with z hz0
    by_cases hz1 : z = 1
    · subst hz1
      exact HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div a
    · have h1 : DifferentiableAt ℂ (HurwitzZeta.hurwitzZeta a) z :=
        HurwitzZeta.differentiableAt_hurwitzZeta a hz1
      have h2 : DifferentiableAt ℂ (fun s : ℂ => (s - 1)⁻¹) z := by
        have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        fun_prop
      have h3 : DifferentiableAt ℂ (fun s : ℂ => s.Gammaℝ⁻¹) z :=
        Complex.differentiable_Gammaℝ_inv.differentiableAt
      have h4 : DifferentiableAt ℂ (fun s : ℂ => 1 / (s - 1) / s.Gammaℝ) z := by
        have hm := h2.mul h3
        have hfe : ((fun s : ℂ => (s - 1)⁻¹) * fun s => s.Gammaℝ⁻¹)
            = fun s : ℂ => 1 / (s - 1) / s.Gammaℝ := by
          funext w
          rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
          rfl
        rwa [hfe] at hm
      exact h1.sub h4
  have hH : AnalyticAt ℂ (fun s : ℂ => (s - 1) *
      (HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / s.Gammaℝ) + s.Gammaℝ⁻¹) 1 :=
    ((analyticAt_id.sub analyticAt_const).mul hGan).add
      (analyticAt_of_differentiable Complex.differentiable_Gammaℝ_inv 1)
  have hEq : (fun s : ℂ => (s - 1)⁻¹ *
      ((s - 1) * (HurwitzZeta.hurwitzZeta a s - 1 / (s - 1) / s.Gammaℝ) + s.Gammaℝ⁻¹))
      =ᶠ[𝓝[≠] (1 : ℂ)] HurwitzZeta.hurwitzZeta a := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hrew : 1 / (s - 1) / s.Gammaℝ = (s - 1)⁻¹ * s.Gammaℝ⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    have step1 : (s - 1) * (HurwitzZeta.hurwitzZeta a s - (s - 1)⁻¹ * s.Gammaℝ⁻¹)
        = (s - 1) * HurwitzZeta.hurwitzZeta a s - s.Gammaℝ⁻¹ := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]
    rw [hrew, step1, sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hs1, one_mul]
  exact (MeromorphicAt.mul (by fun_prop : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹) 1)
    hH.meromorphicAt).congr hEq

/-- `ζ(·,a)` is meromorphic at `s = 1`. -/
theorem meromorphicAt_zetaA_one (a : ℝ) : MeromorphicAt (ZetaA a) 1 :=
  meromorphicAt_hurwitzZeta_one (a : UnitAddCircle)

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 773-778. -/
theorem meromorphicAt_riemannZeta (x : ℂ) : MeromorphicAt riemannZeta x := by
  by_cases hx : x = 1
  · subst hx
    rw [← HurwitzZeta.hurwitzZeta_zero]
    exact meromorphicAt_hurwitzZeta_one 0
  · exact (analyticAt_riemannZeta_of_ne hx).meromorphicAt

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 780-781. -/
theorem meromorphicOn_riemannZeta : MeromorphicOn riemannZeta W :=
  fun _ _ => meromorphicAt_riemannZeta _

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 902-916. -/
theorem isClosed_W : IsClosed W :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem isBounded_W : Bornology.IsBounded W := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 52)).subset ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im s
  simp only [W, mem_setOf_eq, mem_Icc] at hs
  have h1 : |s.re| ≤ 25 / 2 := abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have h2 : |s.im| ≤ 79 / 2 := abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  linarith

theorem isCompact_W : IsCompact W :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_W, isBounded_W⟩

/-- Copied from `results/hurwitz_zeros_concrete_basecounts.lean` lines 918-928. -/
theorem hasFiniteSupport_toNat_divisor (f : ℂ → ℂ) (hf : MeromorphicOn f W) :
    Function.HasFiniteSupport (fun z => (MeromorphicOn.divisor f W z).toNat) := by
  have hfin : (MeromorphicOn.divisor f W).support.Finite :=
    hf.divisor_support_finite_of_subset isCompact_W (subset_refl W)
  refine hfin.subset ?_
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz ⊢
  intro h
  rw [h] at hz
  simp at hz

/-! ## 2. The order of `ζ` at the pole `s = 1` is `-1`

Copied verbatim from `results/hurwitz_zeros_stability.lean` lines 1875-1935 (namespace
`HurwitzConcrete`), which proves this for `ζ(·,a)`; instantiated at `a = 1` where `ζ(·,1) = ζ`. -/

open HurwitzZeta in
/-- `ζ(s,a) - 1/(s-1)/Γ_ℝ(s)`: the analytic part of `ζ(·,a)` at `s = 1`.
Copied from `results/hurwitz_zeros_stability.lean` line 1875. -/
noncomputable def zetaRem (a : ℝ) : ℂ → ℂ :=
  fun s => hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1) / s.Gammaℝ

/-- Copied from `results/hurwitz_zeros_stability.lean` line 1878. -/
noncomputable def zetaG (a : ℝ) : ℂ → ℂ := fun s => zetaRem a s * (s - 1) + (s.Gammaℝ)⁻¹

open HurwitzZeta in
/-- Copied from `results/hurwitz_zeros_stability.lean` lines 1881-1886. -/
theorem differentiableAt_zetaRem_of_ne {a : ℝ} {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (zetaRem a) s := by
  have h_ne : (s - 1) ≠ 0 := sub_ne_zero.mpr hs
  exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub
    (((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub_const 1) h_ne).mul
      Complex.differentiable_Gammaℝ_inv.differentiableAt)

open HurwitzZeta in
/-- Copied from `results/hurwitz_zeros_stability.lean` lines 1888-1893. -/
theorem analyticAt_zetaRem (a : ℝ) : AnalyticAt ℂ (zetaRem a) 1 := by
  have hG : DifferentiableAt ℂ (zetaRem a) 1 :=
    HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div _
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  exact Filter.Eventually.of_forall fun s =>
    if hs : s = 1 then hs ▸ hG else differentiableAt_zetaRem_of_ne (a := a) hs

/-- Copied from `results/hurwitz_zeros_stability.lean` lines 1895-1898. -/
theorem analyticAt_GammaR_inv :
    AnalyticAt ℂ (fun z : ℂ => (z.Gammaℝ)⁻¹) 1 :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Filter.Eventually.of_forall fun _ => Complex.differentiable_Gammaℝ_inv.differentiableAt)

/-- Copied from `results/hurwitz_zeros_stability.lean` lines 1900-1903. -/
theorem analyticAt_zetaG (a : ℝ) : AnalyticAt ℂ (zetaG a) 1 :=
  ((analyticAt_zetaRem a).mul (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z - 1) 1)).add
    analyticAt_GammaR_inv

open HurwitzZeta in
/-- Copied from `results/hurwitz_zeros_stability.lean` lines 1905-1907. -/
theorem zetaG_one (a : ℝ) : zetaG a 1 = 1 := by
  simp [zetaG, Complex.Gammaℝ_one]

open HurwitzZeta in
/-- Copied from `results/hurwitz_zeros_stability.lean` lines 1909-1924. -/
theorem meromorphicOrderAt_zetaA_one (a : ℝ) : meromorphicOrderAt (ZetaA a) 1 = (-1 : ℤ) := by
  have heq : ∀ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, ZetaA a z = (z - 1) ^ (-1 : ℤ) • zetaG a z := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hK : (1 : ℂ) / (s - 1) / s.Gammaℝ = (s - 1)⁻¹ * (s.Gammaℝ)⁻¹ := by
      rw [one_div, div_eq_mul_inv]
    have h_ne : (s - 1) ≠ 0 := sub_ne_zero.mpr hs
    show hurwitzZeta (a : UnitAddCircle) s = (s - 1) ^ (-1 : ℤ) • zetaG a s
    rw [zetaG, zetaRem, hK]
    simp only [zpow_neg, zpow_one, smul_eq_mul]
    field_simp
    ring_nf
  refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_zetaA_one a)).mpr
    ⟨zetaG a, analyticAt_zetaG a, ?_, heq⟩
  rw [zetaG_one]
  exact one_ne_zero

/-- **The order of `ζ` at `s = 1` is `-1`**: a simple pole. -/
theorem meromorphicOrderAt_riemannZeta_one : meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  have h := meromorphicOrderAt_zetaA_one 1
  rwa [ZetaA_one] at h

/-- The divisor of `ζ` at the pole is `-1`. -/
theorem divisor_riemannZeta_one : MeromorphicOn.divisor riemannZeta W 1 = -1 := by
  rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta (by norm_num [W]),
    meromorphicOrderAt_riemannZeta_one]
  rfl

/-! ## 3. The order function and the count of zeros -/

/-- The multiplicity of `ζ` at `z`, as a natural number (a pole contributes `0`). -/
noncomputable def ord (z : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta z).untop₀).toNat

/-- The divisor of `ζ` on the window, as a multiplicity. -/
theorem divisor_toNat_eq_ord {z : ℂ} (hz : z ∈ W) :
    (MeromorphicOn.divisor riemannZeta W z).toNat = ord z := by
  rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta hz]
  rfl

/-- Off the window the divisor vanishes. -/
theorem divisor_toNat_eq_zero_of_not_mem {z : ℂ} (hz : z ∉ W) :
    (MeromorphicOn.divisor riemannZeta W z).toNat = 0 := by
  rw [MeromorphicOn.divisor_def]
  simp [hz]

/-- Where `ζ` does not vanish the divisor contributes nothing: the only non-zero orders are zeros
(positive) and the simple pole at `s = 1` (order `-1`, killed by `Int.toNat`). -/
theorem divisor_toNat_eq_zero_of_ne_zero {z : ℂ} (hz : z ∈ W) (h : riemannZeta z ≠ 0) :
    (MeromorphicOn.divisor riemannZeta W z).toNat = 0 := by
  by_cases h1 : z = 1
  · subst h1
    rw [divisor_riemannZeta_one]
    rfl
  · rw [divisor_toNat_eq_ord hz]
    have hmer : MeromorphicAt riemannZeta z := meromorphicAt_riemannZeta z
    have hcont : ContinuousAt riemannZeta z := (analyticAt_riemannZeta_of_ne h1).continuousAt
    have htend : Tendsto riemannZeta (𝓝[≠] z) (𝓝 (riemannZeta z)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hord : meromorphicOrderAt riemannZeta z = 0 :=
      (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hmer).mp ⟨riemannZeta z, h, htend⟩
    simp [ord, hord]

/-- The zero set of `ζ` inside the window. -/
def S : Set ℂ := {z | z ∈ W ∧ riemannZeta z = 0}

theorem finite_S : S.Finite := by
  have h := IsCompact.inter_riemannZetaZeros_finite isCompact_W (S := W)
  simpa [S, Set.inter_def, riemannZetaZeros, Set.mem_preimage, Set.mem_singleton_iff] using h

/-- **`Z 1` is the multiplicity sum over the zeros of `ζ` in the window.** -/
theorem Z_one_eq_sum_ord :
    Z 1 = ∑ᶠ z, (if z ∈ W ∧ riemannZeta z = 0 then ord z else 0) := by
  rw [Z, ZetaA_one]
  refine finsum_congr fun z => ?_
  by_cases hz : z ∈ W ∧ riemannZeta z = 0
  · rw [if_pos hz, divisor_toNat_eq_ord hz.1]
  · rw [if_neg hz]
    rcases not_and_or.mp hz with h | h
    · exact divisor_toNat_eq_zero_of_not_mem h
    · by_cases hW : z ∈ W
      · exact divisor_toNat_eq_zero_of_ne_zero hW h
      · exact divisor_toNat_eq_zero_of_not_mem hW

/-- `Z 1` as a finite sum of multiplicities over the zero set. -/
theorem Z_one_eq_sum_ord' :
    Z 1 = ∑ z ∈ finite_S.toFinset, ord z := by
  rw [Z_one_eq_sum_ord]
  rw [finsum_eq_sum_of_support_subset
    (f := fun z : ℂ => if z ∈ W ∧ riemannZeta z = 0 then ord z else 0)
    (s := finite_S.toFinset)]
  · refine Finset.sum_congr rfl fun z hz => ?_
    exact if_pos ((Set.Finite.mem_toFinset finite_S).mp hz)
  · intro z hz
    by_contra hcon
    apply hz
    have hzS : ¬(z ∈ W ∧ riemannZeta z = 0) :=
      fun h => hcon (by simpa using (Set.Finite.mem_toFinset finite_S).mpr h)
    show (if z ∈ W ∧ riemannZeta z = 0 then ord z else 0) = 0
    rw [if_neg hzS]

/-! ## 4. Axiom audit -/

#print axioms ZetaAssembly.ZetaA_one
#print axioms ZetaAssembly.meromorphicAt_riemannZeta
#print axioms ZetaAssembly.meromorphicOrderAt_riemannZeta_one
#print axioms ZetaAssembly.divisor_toNat_eq_zero_of_ne_zero
#print axioms ZetaAssembly.Z_one_eq_sum_ord
#print axioms ZetaAssembly.Z_one_eq_sum_ord'

end ZetaAssembly
