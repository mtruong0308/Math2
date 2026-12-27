import IntB

set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

def gLiminf (P : PellData) (θ : Torus) : ℝ :=
  Filter.liminf (fun K : ℕ => B P K θ) atTop

lemma measurable_gLiminf (P : PellData) : Measurable (gLiminf P) := by
  unfold gLiminf
  exact Measurable.liminf (fun K : ℕ => (continuous_B P K).measurable)

lemma gLiminf_comp_U (P : PellData) : gLiminf P ∘ U P = gLiminf P := by
  funext θ
  exact liminf_B_U_eq P θ

lemma eventually_gt_half_of_liminf_B_eq (P : PellData) {θ : Torus} {c : ℝ}
    (h : gLiminf P θ = c) (hc : 0 < c) :
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K → c / 2 < B P K θ := by
  have h1 : atTop.IsCoboundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
    isCoboundedUnder_ge_of_eventually_le atTop
      (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).2)
  have h2 : atTop.IsBoundedUnder (· ≥ ·) (fun K : ℕ => B P K θ) :=
    isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun K => (abs_le.mp (B_bound P K θ)).1)
  obtain ⟨x, hx1, hx2⟩ := exists_between (show c / 2 < c by linarith)
  have hxle : x ≤ gLiminf P θ := by rw [h]; exact le_of_lt hx2
  have hev : ∀ᶠ K : ℕ in atTop, c / 2 < B P K θ :=
    (Filter.le_liminf_iff h1 h2).mp hxle (c / 2) hx1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N, hN⟩

lemma gLiminf_ae_eq_const (P : PellData) :
    ∃ c : ℝ, gLiminf P =ᵐ[μT2] Function.const Torus c := by
  have hgm : AEStronglyMeasurable (gLiminf P) μT2 :=
    (measurable_gLiminf P).aestronglyMeasurable
  have hgeq : gLiminf P ∘ U P =ᵐ[μT2] gLiminf P :=
    Filter.Eventually.of_forall (fun θ => liminf_B_U_eq P θ)
  exact (ergodic_U P).ae_eq_const_of_ae_eq_comp_ae hgm hgeq

lemma gLiminf_const_le_zero (P : PellData) {c : ℝ}
    (hc : gLiminf P =ᵐ[μT2] Function.const Torus c) : c ≤ 0 := by
  by_contra hcpos
  push_neg at hcpos
  let C : ℝ := 2 * (zeta6 * P.W)
  have hC : 0 ≤ C := by
    have hz : (0:ℝ) < zeta6 := zeta6_pos
    have hW : 0 < P.W := P.W_pos
    dsimp [C]; positivity
  let δ : ℝ := c / (2 * (c + 2 * C + 1))
  have hden : 0 < c + 2 * C + 1 := by linarith
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδbound : δ * (c / 2 + C) < c / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (c + 2*C + 1)) (by norm_num)]
    nlinarith
  let E : ℕ → Set Torus := fun N => {θ | ∀ K : ℕ, N ≤ K → c / 2 < B P K θ}
  have hEmeas : ∀ N, MeasurableSet (E N) := by
    intro N
    have hset : E N = ⋂ K : ℕ, ⋂ (_ : N ≤ K), {θ : Torus | c / 2 < B P K θ} := by
      ext θ
      simp [E]
    rw [hset]
    exact MeasurableSet.iInter (fun K =>
      MeasurableSet.iInter (fun hK =>
        (isOpen_lt continuous_const (continuous_B P K)).measurableSet))
  have hEmono : Monotone E := by
    intro N M hNM θ hθ K hK
    exact hθ K (le_trans hNM hK)
  have hcover : ∀ᵐ θ ∂μT2, θ ∈ ⋃ N, E N := by
    filter_upwards [hc] with θ hθ
    obtain ⟨N, hN⟩ := eventually_gt_half_of_liminf_B_eq P hθ hcpos
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hcompl0 : μT2 {θ : Torus | gLiminf P θ ≠ c} = 0 := by
    have hce : ∀ᵐ θ ∂μT2, gLiminf P θ = c := hc
    rwa [MeasureTheory.ae_iff] at hce
  have hmeas_eq : MeasurableSet {θ : Torus | gLiminf P θ = c} :=
    (measurableSet_singleton c).preimage (measurable_gLiminf P)
  have hfull : μT2.real {θ : Torus | gLiminf P θ = c} = 1 := by
    have hzeroReal : μT2.real {θ : Torus | gLiminf P θ ≠ c} = 0 := by
      rw [MeasureTheory.measureReal_eq_zero_iff]
      exact hcompl0
    have hcompSet : ({θ : Torus | gLiminf P θ = c}ᶜ) =
        {θ : Torus | gLiminf P θ ≠ c} := by ext θ; simp
    have hcompl := MeasureTheory.measureReal_compl (μ := μT2) hmeas_eq
    rw [hcompSet, MeasureTheory.probReal_univ] at hcompl
    linarith
  have hsubset : {θ : Torus | gLiminf P θ = c} ⊆ ⋃ N, E N := by
    intro θ hθ
    obtain ⟨N, hN⟩ := eventually_gt_half_of_liminf_B_eq P hθ hcpos
    exact Set.mem_iUnion.mpr ⟨N, hN⟩
  have hunionReal : μT2.real (⋃ N, E N) = 1 := by
    apply le_antisymm
    · have := MeasureTheory.measureReal_mono (μ := μT2) (s₁ := ⋃ N, E N) (s₂ := Set.univ)
        (Set.subset_univ _)
      simpa [MeasureTheory.probReal_univ] using this
    · have hsubm := MeasureTheory.measureReal_mono hsubset (measure_ne_top μT2 _)
      simpa [hfull] using hsubm
  have hENN := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μT2) hEmono
  have hunion_ne_top : μT2 (⋃ N, E N) ≠ ⊤ := by
    have hle : μT2 (⋃ N, E N) ≤ μT2 Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
    exact ne_top_of_le_ne_top (by simp) hle
  have hrealTend : Tendsto (fun N => μT2.real (E N)) atTop (𝓝 1) := by
    have hcomp := (ENNReal.tendsto_toReal hunion_ne_top).comp hENN
    have hval : (μT2 (⋃ N, E N)).toReal = 1 := by
      rw [MeasureTheory.measureReal_def] at hunionReal
      exact hunionReal
    simpa [Function.comp_def, MeasureTheory.measureReal_def, hval] using hcomp
  have hev : ∀ᶠ N : ℕ in atTop, 1 - δ < μT2.real (E N) :=
    (tendsto_order.1 hrealTend).1 (1 - δ) (by linarith)
  obtain ⟨N, hN⟩ := hev.exists
  let K := N
  have hKmem : E N = {θ : Torus | ∀ K : ℕ, N ≤ K → c / 2 < B P K θ} := rfl
  have hBint : Integrable (B P K) μT2 := by
    have hcont : Continuous (B P K) := continuous_B P K
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs]
    exact B_bound P K θ
  have hbound_global : ∀ θ : Torus, -C ≤ B P K θ := by
    intro θ
    have := (abs_le.mp (B_bound P K θ)).1
    dsimp [C] at this ⊢
    linarith
  have hset_lower : (c / 2) * μT2.real (E N) ≤ ∫ θ in E N, B P K θ ∂μT2 := by
    have hconst_int : IntegrableOn (fun _ : Torus => c / 2) (E N) μT2 :=
      integrableOn_const (by simp)
    have hB_int : IntegrableOn (B P K) (E N) μT2 := hBint.integrableOn
    calc (c / 2) * μT2.real (E N)
        = ∫ θ in E N, (c / 2) ∂μT2 := by
          rw [MeasureTheory.setIntegral_const]
          simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in E N, B P K θ ∂μT2 := by
          refine MeasureTheory.setIntegral_mono_on hconst_int hB_int (hEmeas N) ?_
          intro θ hθ
          exact le_of_lt (hθ K le_rfl)
  have hcompl_lower : -C * μT2.real (E N)ᶜ ≤ ∫ θ in (E N)ᶜ, B P K θ ∂μT2 := by
    have hconst_int : IntegrableOn (fun _ : Torus => -C) (E N)ᶜ μT2 :=
      integrableOn_const (by simp)
    have hB_int : IntegrableOn (B P K) (E N)ᶜ μT2 := hBint.integrableOn
    calc -C * μT2.real (E N)ᶜ
        = ∫ θ in (E N)ᶜ, (-C) ∂μT2 := by
          rw [MeasureTheory.setIntegral_const]
          simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in (E N)ᶜ, B P K θ ∂μT2 := by
          refine MeasureTheory.setIntegral_mono_on hconst_int hB_int (hEmeas N).compl ?_
          intro θ hθ
          exact hbound_global θ
  have hcompReal : μT2.real (E N)ᶜ = 1 - μT2.real (E N) := by
    have h := MeasureTheory.measureReal_compl (μ := μT2) (hEmeas N)
    rwa [MeasureTheory.probReal_univ] at h
  have hint_zero : ∫ θ : Torus, B P K θ ∂μT2 = 0 := integral_B_zero P K
  have hadd := MeasureTheory.integral_add_compl (μ := μT2) (f := B P K) (hEmeas N) hBint
  -- Combine
  have hcombine : (c / 2) * μT2.real (E N) - C * μT2.real (E N)ᶜ ≤ 0 := by
    rw [← hint_zero]
    rw [← hadd]
    linarith [hset_lower, hcompl_lower]
  rw [hcompReal] at hcombine
  have hp : 1 - δ < μT2.real (E N) := hN
  have : 0 < (c / 2) * (1 - δ) - C * (1 - (1 - δ)) := by
    have := hδbound
    nlinarith
  nlinarith

lemma Leta_measure_one (P : PellData) {η : ℝ} (hη : 0 < η) :
    μT2 (Leta P η) = 1 := by
  obtain ⟨c, hc⟩ := gLiminf_ae_eq_const P
  have hc0 : c ≤ 0 := gLiminf_const_le_zero P hc
  have hae : ∀ᵐ θ ∂μT2, gLiminf P θ ≤ η := by
    filter_upwards [hc] with θ hθ
    rw [hθ]
    exact le_trans hc0 hη.le
  have hcompl0 : μT2 {θ : Torus | ¬ gLiminf P θ ≤ η} = 0 := by
    rwa [MeasureTheory.ae_iff] at hae
  have hset : (Leta P η)ᶜ = {θ : Torus | ¬ gLiminf P θ ≤ η} := by
    ext θ
    simp [Leta, gLiminf]
  have hmeas : MeasurableSet (Leta P η) := (isGδ_liminf_le_B P η).measurableSet
  have hcompl : μT2 (Leta P η)ᶜ = 0 := by rwa [hset]
  have hsum := MeasureTheory.measure_add_measure_compl (μ := μT2) hmeas
  rw [hcompl, add_zero] at hsum
  simpa using hsum

lemma Leta_dense (P : PellData) {η : ℝ} (hη : 0 < η) : Dense (Leta P η) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  by_contra h
  have hWpos : 0 < μT2 W := hW.measure_pos μT2 hWne
  have hsub : W ⊆ (Leta P η)ᶜ := by
    intro x hx hxL
    exact h ⟨x, hx, hxL⟩
  have hcompl0 : μT2 (Leta P η)ᶜ = 0 := by
    obtain ⟨c, hc⟩ := gLiminf_ae_eq_const P
    have hc0 : c ≤ 0 := gLiminf_const_le_zero P hc
    have hae : ∀ᵐ θ ∂μT2, gLiminf P θ ≤ η := by
      filter_upwards [hc] with θ hθ
      rw [hθ]
      exact le_trans hc0 hη.le
    have hzero : μT2 {θ : Torus | ¬ gLiminf P θ ≤ η} = 0 := by
      rwa [MeasureTheory.ae_iff] at hae
    have hset : (Leta P η)ᶜ = {θ : Torus | ¬ gLiminf P θ ≤ η} := by
      ext θ; simp [Leta, gLiminf]
    rwa [hset]
  have hWzero : μT2 W = 0 := MeasureTheory.measure_mono_null hsub hcompl0
  exact hWpos.ne' hWzero

lemma DivSet_eq_inter_components (P : PellData) :
    DivSet P = ⋂ n : ℕ, (Ueta P (1 / ((n : ℝ) + 1)) ∩
      Leta P (1 / ((n : ℝ) + 1))) := by
  ext θ
  simp only [DivSet, Ueta, Leta, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · rintro ⟨hsup, hinf⟩ n
    have hηpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor
    · linarith
    · linarith
  · intro h
    constructor
    · by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < H0 P - Filter.limsup
        (fun K : ℕ => B P K θ) atTop by linarith)
      have := (h n).1
      linarith
    · by_contra hgt
      push_neg at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt
      have := (h n).2
      linarith

lemma DivSet_isGδ (P : PellData) : IsGδ (DivSet P) := by
  rw [DivSet_eq_inter_components P]
  exact IsGδ.iInter (fun n => (isGδ_le_limsup_B P (H0 P - 1 / ((n : ℝ) + 1))).inter
    (isGδ_liminf_le_B P (1 / ((n : ℝ) + 1))))

lemma single_component_dense (P : PellData) (n : ℕ) :
    Dense (Ueta P (1 / ((n : ℝ) + 1)) ∩ Leta P (1 / ((n : ℝ) + 1))) := by
  have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hU : IsGδ (Ueta P (1 / ((n : ℝ) + 1))) :=
    isGδ_le_limsup_B P (H0 P - 1 / ((n : ℝ) + 1))
  have hL : IsGδ (Leta P (1 / ((n : ℝ) + 1))) :=
    isGδ_liminf_le_B P (1 / ((n : ℝ) + 1))
  have hUd : Dense (Ueta P (1 / ((n : ℝ) + 1))) := Ueta_dense P hη
  have hLd : Dense (Leta P (1 / ((n : ℝ) + 1))) := Leta_dense P hη
  have h := dense_iInter_of_Gδ (X := Torus) (ι := Bool)
    (f := fun b : Bool => if b then Ueta P (1 / ((n : ℝ) + 1))
      else Leta P (1 / ((n : ℝ) + 1)))
    (by intro b; cases b <;> assumption)
    (by intro b; cases b <;> assumption)
  convert h using 1
  ext x
  simp [Set.mem_iInter, Bool.forall_bool, and_comm]

lemma DivSet_dense (P : PellData) : Dense (DivSet P) := by
  rw [DivSet_eq_inter_components P]
  exact dense_iInter_of_Gδ
    (fun n => (isGδ_le_limsup_B P (H0 P - 1 / ((n : ℝ) + 1))).inter
      (isGδ_liminf_le_B P (1 / ((n : ℝ) + 1))))
    (fun n => single_component_dense P n)

end T7

end
