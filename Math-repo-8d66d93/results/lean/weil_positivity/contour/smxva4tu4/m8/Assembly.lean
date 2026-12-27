import MainTheorem

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- Tail of an integrable function over `[T, T+1]`. -/
lemma tendsto_tail_norm_Ioc {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun T : ℝ => ∫ t in T..(T+1), ‖f t‖) atTop (𝓝 0) := by
  have hfi : Integrable (fun t : ℝ => ‖f t‖) volume := hf.norm
  have h1 : Tendsto (fun T : ℝ => ∫ t in Set.Ioi T, ‖f t‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := fun t : ℝ => ‖f t‖) (μ := volume) (l := atTop)
      (b := fun T : ℝ => T) tendsto_id
  have h2 : Tendsto (fun T : ℝ => ∫ t in Set.Ioi (T+1), ‖f t‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := fun t : ℝ => ‖f t‖) (μ := volume) (l := atTop)
      (b := fun T : ℝ => T+1) (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have hsub : Tendsto (fun T : ℝ => (∫ t in Set.Ioi T, ‖f t‖) -
      ∫ t in Set.Ioi (T+1), ‖f t‖) atTop (𝓝 0) := by
    simpa using h1.sub h2
  refine hsub.congr' (Filter.Eventually.of_forall (fun T => ?_))
  exact intervalIntegral.integral_Ioi_sub_Ioi (f := fun t : ℝ => ‖f t‖) (μ := volume)
    (a := T) (b := T+1) hfi.integrableOn (by linarith)

/-- Tail of an integrable function over `[-(T+1), -T]`. -/
lemma tendsto_tail_norm_Ioc_neg {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun T : ℝ => ∫ t in (-(T+1))..(-T), ‖f t‖) atTop (𝓝 0) := by
  have hfn : Integrable (fun t : ℝ => ‖f t‖) volume := hf.norm
  have hg : Integrable (fun t : ℝ => ‖f (-t)‖) volume := by
    simpa using hfn.comp_neg
  have h := tendsto_tail_norm_Ioc hg
  refine h.congr' (Filter.Eventually.of_forall (fun T => ?_))
  simpa using (intervalIntegral.integral_comp_neg (f := fun t : ℝ => ‖f t‖) (a := T) (b := T+1))

/-- Bound on the difference of two symmetric interval integrals when the integrand is
continuous and bounded by `M` on the annulus `T - 1 ≤ |t| ≤ T + 1`. -/
lemma norm_symIntervalIntegral_diff_le {F : ℝ → ℂ} (hF : Continuous F) {T T' M : ℝ}
    (hT : 1 ≤ T) (hM0 : 0 ≤ M) (hT' : |T' - T| ≤ 1)
    (hM : ∀ t : ℝ, T - 1 ≤ |t| → |t| ≤ T + 1 → ‖F t‖ ≤ M) :
    ‖(∫ t in (-T)..T, F t) - (∫ t in (-T')..T', F t)‖ ≤ 4 * M := by
  have hInt : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable a b
  have hb : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Ioc a b, T - 1 ≤ |x| ∧ |x| ≤ T + 1) →
      ‖∫ t in a..b, F t‖ ≤ M * (b - a) := by
    intro a b hab hann
    have hle : ∀ x ∈ Set.uIoc a b, ‖F x‖ ≤ M := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hM x (hann x hx).1 (hann x hx).2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
    have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
    rwa [habs] at h
  have hT'lo : T - 1 ≤ T' := by linarith [(abs_le.mp hT').1]
  have hT'hi : T' ≤ T + 1 := by linarith [(abs_le.mp hT').2]
  rcases le_total T T' with hle | hle
  · -- T ≤ T'
    have hsplit : ∫ t in (-T')..T', F t =
        (∫ t in (-T')..(-T), F t) + (∫ t in (-T)..T, F t) + (∫ t in T..T', F t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T') (-T)) (hInt (-T) T)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T') T) (hInt T T')
      rw [← h2, ← h1]
    rw [hsplit]
    have h1 : ‖∫ t in (-T')..(-T), F t‖ ≤ M * (T' - T) := by
      have hann : ∀ x ∈ Set.Ioc (-T') (-T), T - 1 ≤ |x| ∧ |x| ≤ T + 1 := by
        intro x hx
        have hxneg : x ≤ 0 := by linarith [hx.2]
        rw [abs_of_nonpos hxneg]
        constructor <;> linarith [hx.1, hx.2, hT'hi]
      have := hb (-T') (-T) (by linarith) hann
      have heq : -T - (-T') = T' - T := by ring
      rwa [heq] at this
    have h2 : ‖∫ t in T..T', F t‖ ≤ M * (T' - T) := by
      have hann : ∀ x ∈ Set.Ioc T T', T - 1 ≤ |x| ∧ |x| ≤ T + 1 := by
        intro x hx
        have hxpos : 0 ≤ x := by linarith [hx.1]
        rw [abs_of_nonneg hxpos]
        constructor <;> linarith [hx.1, hx.2, hT'hi]
      exact hb T T' hle hann
    have hEq : (∫ t in (-T)..T, F t) -
        ((∫ t in (-T')..(-T), F t) + (∫ t in (-T)..T, F t) + (∫ t in T..T', F t))
        = -((∫ t in (-T')..(-T), F t) + (∫ t in T..T', F t)) := by ring
    rw [hEq, norm_neg]
    calc ‖(∫ t in (-T')..(-T), F t) + (∫ t in T..T', F t)‖
        ≤ ‖∫ t in (-T')..(-T), F t‖ + ‖∫ t in T..T', F t‖ := norm_add_le _ _
      _ ≤ M * (T' - T) + M * (T' - T) := add_le_add h1 h2
      _ ≤ 4 * M := by nlinarith
  · -- T' ≤ T
    have hsplit : ∫ t in (-T)..T, F t =
        (∫ t in (-T)..(-T'), F t) + (∫ t in (-T')..T', F t) + (∫ t in T'..T, F t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T) (-T')) (hInt (-T') T')
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hInt (-T) T') (hInt T' T)
      rw [← h2, ← h1]
    rw [hsplit]
    have hEq : ((∫ t in (-T)..(-T'), F t) + (∫ t in (-T')..T', F t) +
        (∫ t in T'..T, F t)) - ∫ t in (-T')..T', F t
        = (∫ t in (-T)..(-T'), F t) + (∫ t in T'..T, F t) := by ring
    rw [hEq]
    have h1 : ‖∫ t in (-T)..(-T'), F t‖ ≤ M * (T - T') := by
      have hann : ∀ x ∈ Set.Ioc (-T) (-T'), T - 1 ≤ |x| ∧ |x| ≤ T + 1 := by
        intro x hx
        have hxneg : x ≤ 0 := by linarith [hx.2, hT'lo, hT]
        rw [abs_of_nonpos hxneg]
        constructor <;> linarith [hx.1, hx.2, hT'lo]
      have := hb (-T) (-T') (by linarith) hann
      have heq : -T' - (-T) = T - T' := by ring
      rwa [heq] at this
    have h2 : ‖∫ t in T'..T, F t‖ ≤ M * (T - T') := by
      have hann : ∀ x ∈ Set.Ioc T' T, T - 1 ≤ |x| ∧ |x| ≤ T + 1 := by
        intro x hx
        have hxpos : 0 ≤ x := by linarith [hx.1, hT'lo, hT]
        rw [abs_of_nonneg hxpos]
        constructor <;> linarith [hx.1, hx.2, hT'lo]
      exact hb T' T hle hann
    calc ‖(∫ t in (-T)..(-T'), F t) + (∫ t in T'..T, F t)‖
        ≤ ‖∫ t in (-T)..(-T'), F t‖ + ‖∫ t in T'..T, F t‖ := norm_add_le _ _
      _ ≤ M * (T - T') + M * (T - T') := add_le_add h1 h2
      _ ≤ 4 * M := by nlinarith

/-- Pointwise bound on the weighted zero summands in a band. -/
lemma norm_zeroSummand_le {g : ℝ → ℝ} (hg : EvenRealTest g) {CΦ : ℝ}
    (hCΦ : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ CΦ / (1 + s.im ^ 2))
    {ρ : ℂ} (hnt : NontrivialZero ρ) :
    ‖zeroMult ρ * zeroWeight ρ * Phi g ρ‖ ≤
      (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖Phi g ρ‖ := by
  have hre0 : 0 ≤ ρ.re := le_of_lt (ZetaZeroStructure.NontrivialZero.re_pos hnt)
  have hre1 : ρ.re ≤ 1 := le_of_lt (ZetaZeroStructure.NontrivialZero.re_lt_one hnt)
  have h1 : ‖zeroMult ρ‖ = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    simp [zeroMult]
  have h2 : ‖zeroWeight ρ‖ ≤ 1 := norm_zeroWeight_le_one ρ
  calc ‖zeroMult ρ * zeroWeight ρ * Phi g ρ‖
      = ‖zeroMult ρ‖ * ‖zeroWeight ρ‖ * ‖Phi g ρ‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * 1 * ‖Phi g ρ‖ := by
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _)
    _ = (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖Phi g ρ‖ := by ring

/-- Bound on the difference of the strip zero sums for `T'` in a `1/T²`-neighbourhood of
`T`. -/
lemma zeroSum_diff_bound {g : ℝ → ℝ} (hg : EvenRealTest g) (hN : MultZeroCountingBound) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ T T' : ℝ, 3 ≤ T → |T' - T| ≤ 1 / T ^ 2 →
      ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
        (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖
        ≤ C0 * ((T + 2) * Real.log (T + 2)) / (1 + (T - 1) ^ 2) := by
  classical
  obtain ⟨CΦ, hCΦ0, hCΦ⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨C, hCpos, hC⟩ := hN
  refine ⟨CΦ * C, by positivity, ?_⟩
  intro T T' hT hT'
  have hTpos : 0 < T := by linarith
  have hT'abs := abs_le.mp hT'
  have hT'lo : T - 1 / T ^ 2 ≤ T' := by linarith
  have hT'hi : T' ≤ T + 1 / T ^ 2 := by linarith
  have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
  have hT'2 : 2 ≤ T' := by
    have h1 : 1 / T ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hT2
    linarith
  let S : Finset ℂ := zeroSet (T + 2)
  have hST : stripSet T = S.filter (fun ρ => |ρ.im| ≤ T) := rfl
  have hST' : stripSet T' = S.filter (fun ρ => |ρ.im| ≤ T') := by
    apply Finset.ext
    intro ρ
    rw [mem_stripSet, Finset.mem_filter, mem_zeroSet]
    constructor
    · rintro ⟨him, hnt⟩
      refine ⟨⟨?_, hnt⟩, him⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre0 : 0 < ρ.re := ZetaZeroStructure.NontrivialZero.re_pos hnt
      have hre1 : ρ.re < 1 := ZetaZeroStructure.NontrivialZero.re_lt_one hnt
      have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      have hre_abs : |ρ.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hT'l : T' ≤ T + 1 := by
        have : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
        linarith
      linarith
    · rintro ⟨⟨hball, hnt⟩, him⟩
      exact ⟨him, hnt⟩
  -- rewrite both sums over S
  rw [hST, hST']
  let f : ℂ → ℂ := fun ρ => zeroMult ρ * zeroWeight ρ * Phi g ρ
  have hdiff : (∑ ρ ∈ S.filter (fun ρ => |ρ.im| ≤ T), f ρ) -
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im| ≤ T'), f ρ)
      = ∑ ρ ∈ S, ((if |ρ.im| ≤ T then f ρ else 0) - (if |ρ.im| ≤ T' then f ρ else 0)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have hpoint : ∀ ρ ∈ S,
      ‖(if |ρ.im| ≤ T then f ρ else 0) - (if |ρ.im| ≤ T' then f ρ else 0)‖ ≤
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (CΦ / (1 + (T - 1) ^ 2)) := by
    intro ρ hρ
    have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ).2
    have hre0 : 0 ≤ ρ.re := le_of_lt (ZetaZeroStructure.NontrivialZero.re_pos hnt)
    have hre1 : ρ.re ≤ 1 := le_of_lt (ZetaZeroStructure.NontrivialZero.re_lt_one hnt)
    by_cases hP : |ρ.im| ≤ T <;> by_cases hQ : |ρ.im| ≤ T'
    · simp [hP, hQ]
      positivity
    · -- P true, Q false: T' < |ρ.im| ≤ T
      simp only [hP, hQ, if_true, if_false, sub_zero]
      have hge : T - 1 ≤ |ρ.im| := by
        have h1 : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
        linarith [not_le.mp hQ]
      have hPhi := hCΦ ρ hre0 hre1
      have hbound_phi : ‖Phi g ρ‖ ≤ CΦ / (1 + (T - 1) ^ 2) := by
        refine le_trans hPhi ?_
        apply div_le_div_of_nonneg_left hCΦ0 (by positivity)
        have hsq : (T - 1) ^ 2 ≤ ρ.im ^ 2 := by
          have := sq_abs ρ.im
          nlinarith [abs_nonneg ρ.im]
        nlinarith
      have hns := norm_zeroSummand_le hg hCΦ hnt
      exact le_trans hns (mul_le_mul_of_nonneg_left hbound_phi (by positivity))
    · -- P false, Q true: T < |ρ.im| ≤ T'
      simp only [hP, hQ, if_true, if_false, zero_sub, norm_neg]
      have hge : T - 1 ≤ |ρ.im| := by
        have := not_le.mp hP
        linarith
      have hPhi := hCΦ ρ hre0 hre1
      have hbound_phi : ‖Phi g ρ‖ ≤ CΦ / (1 + (T - 1) ^ 2) := by
        refine le_trans hPhi ?_
        apply div_le_div_of_nonneg_left hCΦ0 (by positivity)
        have hsq : (T - 1) ^ 2 ≤ ρ.im ^ 2 := by
          have := sq_abs ρ.im
          nlinarith [abs_nonneg ρ.im]
        nlinarith
      have hns := norm_zeroSummand_le hg hCΦ hnt
      exact le_trans hns (mul_le_mul_of_nonneg_left hbound_phi (by positivity))
    · simp [hP, hQ]
      positivity
  calc ‖∑ ρ ∈ S, ((if |ρ.im| ≤ T then f ρ else 0) - (if |ρ.im| ≤ T' then f ρ else 0))‖
      ≤ ∑ ρ ∈ S, ‖(if |ρ.im| ≤ T then f ρ else 0) - (if |ρ.im| ≤ T' then f ρ else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (CΦ / (1 + (T - 1) ^ 2)) :=
        Finset.sum_le_sum hpoint
    _ = (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) * (CΦ / (1 + (T - 1) ^ 2)) := by
        rw [Finset.sum_mul]
    _ ≤ (C * (T + 2) * Real.log (T + 2)) * (CΦ / (1 + (T - 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hCS : ((∑ ρ ∈ zeroSet (T + 2), analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) =
            ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
          push_cast
          rfl
        rw [← hCS]
        exact hC (T + 2) (by linarith)
    _ = (CΦ * C) * ((T + 2) * Real.log (T + 2)) / (1 + (T - 1) ^ 2) := by ring

/-- For `T ≥ 3` there is `T'` within `1/T²` of `T` (and `≥ 2`) with no zero on the lines
`Im s = ±T'`. -/
lemma exists_good_near {T : ℝ} (hT : 3 ≤ T) :
    ∃ T' : ℝ, T - 1 / T ^ 2 ≤ T' ∧ T' ≤ T + 1 / T ^ 2 ∧ 2 ≤ T' ∧
      ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T' := by
  classical
  let B : Finset ℝ := (zeroSet (T + 2)).image (fun ρ => |ρ.im|)
  have hab : T - 1 / T ^ 2 < T + 1 / T ^ 2 := by
    have h : 0 < 1 / T ^ 2 := by positivity
    linarith
  obtain ⟨T', hT'mem, hT'not⟩ := (Set.Ioo_infinite hab).exists_notMem_finset B
  refine ⟨T', le_of_lt hT'mem.1, le_of_lt hT'mem.2, ?_, ?_⟩
  · have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    have h1 : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
    linarith [hT'mem.1]
  · intro ρ hnt him
    apply hT'not
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, ?_, him⟩)
    rw [mem_zeroSet]
    refine ⟨?_, hnt⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    have h1 : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hT2
    have hT'le : T' ≤ T + 1 := by linarith [hT'mem.2, h1]
    have hre0 : 0 < ρ.re := ZetaZeroStructure.NontrivialZero.re_pos hnt
    have hre1 : ρ.re < 1 := ZetaZeroStructure.NontrivialZero.re_lt_one hnt
    have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have hre_abs : |ρ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    linarith

end WeilCSM
