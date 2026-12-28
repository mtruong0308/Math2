import ZSTsum

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilZeroSum

open WeilEF WeilContour WeilCritLineRe WeilZeroConv

/-- **The zero-sum bound for the paired Hadamard sum**: at good heights `T = |Im s| ≥ 4`
(with all zeros at distance `≥ T^{-10}` from `s`), the sum
`∑_ρ m_ρ / (s(s-1) + ρ(1-ρ))` is bounded by `C T^{12}`. -/
theorem exists_tsum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 4 ≤ |s.im| →
      (∀ ρ : ℂ, NontrivialZero ρ → |s.im| ^ (-10 : ℝ) ≤ ‖s - ρ‖) →
      ‖∑' ρ : ℂ, (if NontrivialZero ρ then
          zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) else 0)‖
        ≤ C * |s.im| ^ (12 : ℝ) := by
  obtain ⟨C0, hC0pos, hNmult⟩ := exists_mult_sum_bound
  have hC0 : 0 ≤ C0 := hC0pos.le
  have hW := summable_zeroMult_inv_norm_sq
  set K : ℝ := ∑' ρ : ℂ,
    (if NontrivialZero ρ then (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 else 0) with hKdef
  have hKnn : 0 ≤ K := tsum_nonneg (fun ρ => by split_ifs <;> positivity)
  refine ⟨100 * (C0 + K + 1), by positivity, fun s hre1 hre2 hT hgood => ?_⟩
  set T : ℝ := |s.im| with hTdef
  have hT4 : 4 ≤ T := hT
  have hTpos : 0 < T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set η : ℝ := T ^ (-10 : ℝ) with hηdef
  have hηpos : 0 < η := Real.rpow_pos_of_pos hTpos _
  set f : ℂ → ℂ := fun ρ =>
    if NontrivialZero ρ then zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) else 0 with hfdef
  set W : ℂ → ℝ := fun ρ =>
    if NontrivialZero ρ then (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 else 0 with hWdef
  have hWnn : ∀ ρ, 0 ≤ W ρ := by
    intro ρ; simp only [W]; split_ifs <;> positivity
  have hWtsum : ∀ u : Finset ℂ, ∑ ρ ∈ u, W ρ ≤ K := by
    intro u
    have h := hW.sum_le_tsum u (fun ρ _ => hWnn ρ)
    simpa [hKdef] using h
  have hsnorm : ‖s‖ ≤ T + 1 := by
    rw [hTdef]
    exact norm_le_abs_im_add_one hre1 hre2 hT2
  -- region 3: both factors > 1 and `‖ρ‖ > 2T+6`
  have hfar : ∀ ρ : ℂ, NontrivialZero ρ → 2 * T + 6 < ‖ρ‖ → ‖f ρ‖ ≤ 8 * W ρ := by
    intro ρ hnt hρ
    have hρpos : 0 < ‖ρ‖ := by linarith
    have hf : f ρ = zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) := by simp [f, hnt]
    rw [hf, norm_div, norm_zeroMult, denom_eq, norm_mul]
    have hWρ : W ρ = (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2 := by simp [W, hnt]
    rw [hWρ]
    have hmnn : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
    have h1 : ‖ρ‖ / 2 ≤ ‖s - ρ‖ := by
      have htri : ‖ρ‖ - ‖s‖ ≤ ‖ρ - s‖ := norm_sub_norm_le ρ s
      rw [norm_sub_rev] at htri
      linarith
    have h2 : ‖ρ‖ / 4 ≤ ‖s - (1 - ρ)‖ := by
      have htri : ‖ρ‖ - ‖(1 : ℂ) - s‖ ≤ ‖ρ - ((1 : ℂ) - s)‖ := norm_sub_norm_le ρ ((1 : ℂ) - s)
      have heq : ρ - ((1 : ℂ) - s) = s - (1 - ρ) := by ring
      rw [heq] at htri
      have h1s : ‖(1 : ℂ) - s‖ ≤ T + 2 := by
        calc ‖(1 : ℂ) - s‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ 1 + (T + 1) := by rw [norm_one]; linarith
          _ = T + 2 := by ring
      linarith
    have hden : ‖ρ‖ ^ 2 / 8 ≤ ‖s - ρ‖ * ‖s - (1 - ρ)‖ := by
      have := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      have heq : ‖ρ‖ / 2 * (‖ρ‖ / 4) = ‖ρ‖ ^ 2 / 8 := by ring
      linarith [this, heq]
    calc (analyticOrderNatAt riemannZeta ρ : ℝ) / (‖s - ρ‖ * ‖s - (1 - ρ)‖)
        ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) / (‖ρ‖ ^ 2 / 8) := by
          apply div_le_div_of_nonneg_left hmnn (by positivity) hden
      _ = 8 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖ ^ 2) := by
          field_simp
  -- region 1: one of the two factors `≤ 1`
  have hnear : ∀ ρ : ℂ, NontrivialZero ρ → (‖s - ρ‖ ≤ 1 ∨ ‖s - (1 - ρ)‖ ≤ 1) →
      ‖f ρ‖ ≤ (1 / (η * T)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    intro ρ hnt hP1
    have hf : f ρ = zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) := by simp [f, hnt]
    rw [hf, norm_div, norm_zeroMult, denom_eq, norm_mul]
    have hsη : η ≤ ‖s - ρ‖ := by
      rw [hηdef, hTdef]; exact hgood ρ hnt
    have hsη' : η ≤ ‖s - (1 - ρ)‖ := by
      rw [hηdef, hTdef]; exact hgood (1 - ρ) hnt.one_sub
    have hTle : T ≤ ‖s - ρ‖ ∨ T ≤ ‖s - (1 - ρ)‖ := by
      rcases hP1 with h | h
      · right; rw [hTdef]; exact norm_sub_one_sub_ge s ρ hT2 h
      · left; rw [hTdef]; exact norm_sub_ge_of_norm_one_sub_le s ρ hT2 h
    have hmnn : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
    have hden : η * T ≤ ‖s - ρ‖ * ‖s - (1 - ρ)‖ := by
      rcases hTle with h | h
      · have h' := mul_le_mul h hsη' (le_of_lt hηpos) (norm_nonneg _)
        simpa [mul_comm] using h'
      · have h' := mul_le_mul h hsη (le_of_lt hηpos) (norm_nonneg _)
        simpa [mul_comm] using h'
    calc (analyticOrderNatAt riemannZeta ρ : ℝ) / (‖s - ρ‖ * ‖s - (1 - ρ)‖)
        ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) / (η * T) := by
          apply div_le_div_of_nonneg_left hmnn (by positivity) hden
      _ = (1 / (η * T)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by ring
  -- region 2: both factors `> 1`
  have hmid : ∀ ρ : ℂ, NontrivialZero ρ → ¬ (‖s - ρ‖ ≤ 1 ∨ ‖s - (1 - ρ)‖ ≤ 1) →
      ‖f ρ‖ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    intro ρ hnt hP1
    have hf : f ρ = zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) := by simp [f, hnt]
    rw [hf, norm_div, norm_zeroMult, denom_eq, norm_mul]
    have h1 : 1 < ‖s - ρ‖ := by
      by_contra hle; push Not at hle; exact hP1 (Or.inl hle)
    have h2 : 1 < ‖s - (1 - ρ)‖ := by
      by_contra hle; push Not at hle; exact hP1 (Or.inr hle)
    have hden : 1 ≤ ‖s - ρ‖ * ‖s - (1 - ρ)‖ := by nlinarith
    exact div_le_self (Nat.cast_nonneg _) hden
  -- the finite-sum bound
  set g : ℂ → ℝ := fun ρ =>
    (analyticOrderNatAt riemannZeta ρ : ℝ) / (‖s - ρ‖ * ‖s - (1 - ρ)‖) with hgdef
  have hgf : ∀ ρ : ℂ, NontrivialZero ρ → g ρ = ‖f ρ‖ := by
    intro ρ hnt
    have hf : f ρ = zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) := by simp [f, hnt]
    rw [hf, norm_div, norm_zeroMult, denom_eq, norm_mul]
  set P1 : ℂ → Prop := fun ρ => ‖s - ρ‖ ≤ 1 ∨ ‖s - (1 - ρ)‖ ≤ 1 with hP1def
  set B : ℝ := (1 / (η * T)) * (C0 * (T + 3) * Real.log (T + 3))
    + C0 * (2 * T + 6) * Real.log (2 * T + 6) + 8 * K with hBdef
  have hbound_fin : ∀ N : ℝ, 2 ≤ N → ‖∑ ρ ∈ zeroSet N, f ρ‖ ≤ B := by
    intro N hN
    refine le_trans (norm_sum_le _ _) ?_
    have hrewrite : ∑ ρ ∈ zeroSet N, ‖f ρ‖ = ∑ ρ ∈ zeroSet N, g ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ).2
      have hf : f ρ = zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) := by simp [f, hnt]
      rw [hf, norm_div, norm_zeroMult, denom_eq, norm_mul]
    rw [hrewrite]
    set S := zeroSet N
    have hsplit1 : ∑ ρ ∈ S, g ρ =
        ∑ ρ ∈ S.filter P1, g ρ + ∑ ρ ∈ S.filter (fun ρ => ¬ P1 ρ), g ρ :=
      (Finset.sum_filter_add_sum_filter_not S P1 g).symm
    have hsplit2 : ∑ ρ ∈ S.filter (fun ρ => ¬ P1 ρ), g ρ =
        ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ‖ρ‖ ≤ 2 * T + 6), g ρ
        + ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T + 6), g ρ :=
      (Finset.sum_filter_add_sum_filter_not (S.filter (fun ρ => ¬ P1 ρ))
        (fun ρ => ‖ρ‖ ≤ 2 * T + 6) g).symm
    have hpart1 : ∑ ρ ∈ S.filter P1, g ρ ≤
        (1 / (η * T)) * (C0 * (T + 3) * Real.log (T + 3)) := by
      have hpt : ∀ ρ ∈ S.filter P1, g ρ ≤ (1 / (η * T)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ.1).2
        rw [hgf ρ hnt]
        exact hnear ρ hnt hρ.2
      have hsub : S.filter P1 ⊆ zeroSet (T + 3) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hρS, hρP1⟩ := hρ
        have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρS).2
        rw [mem_zeroSet]
        refine ⟨?_, hnt⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        rcases hρP1 with h | h
        · have h1 : ‖ρ‖ ≤ ‖s‖ + 1 := by
            have heq : ρ = s - (s - ρ) := by ring
            calc ‖ρ‖ = ‖s - (s - ρ)‖ := congrArg norm heq
              _ ≤ ‖s‖ + ‖s - ρ‖ := norm_sub_le _ _
              _ ≤ ‖s‖ + 1 := by linarith
          linarith
        · have h1 : ‖ρ‖ ≤ 1 + ‖1 - ρ‖ := by
            have heq : ρ = (1 : ℂ) - (1 - ρ) := by ring
            calc ‖ρ‖ = ‖(1 : ℂ) - (1 - ρ)‖ := congrArg norm heq
              _ ≤ ‖(1:ℂ)‖ + ‖1 - ρ‖ := norm_sub_le _ _
              _ = 1 + ‖1 - ρ‖ := by rw [norm_one]
          have h2 : ‖1 - ρ‖ ≤ 1 + ‖s‖ := by
            have heq : 1 - ρ = s - (s - (1 - ρ)) := by ring
            calc ‖1 - ρ‖ = ‖s - (s - (1 - ρ))‖ := congrArg norm heq
              _ ≤ ‖s‖ + ‖s - (1 - ρ)‖ := norm_sub_le _ _
              _ ≤ ‖s‖ + 1 := by linarith
              _ = 1 + ‖s‖ := by ring
          linarith
      calc ∑ ρ ∈ S.filter P1, g ρ
          ≤ ∑ ρ ∈ S.filter P1, (1 / (η * T)) * (analyticOrderNatAt riemannZeta ρ : ℝ) :=
            Finset.sum_le_sum hpt
        _ = (1 / (η * T)) * ∑ ρ ∈ S.filter P1, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (1 / (η * T)) * ∑ ρ ∈ zeroSet (T + 3), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => Nat.cast_nonneg _)
        _ ≤ (1 / (η * T)) * (C0 * (T + 3) * Real.log (T + 3)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hNmult (T + 3) (by linarith)
    have hpart2 : ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ‖ρ‖ ≤ 2 * T + 6), g ρ
        ≤ C0 * (2 * T + 6) * Real.log (2 * T + 6) := by
      have hpt : ∀ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ‖ρ‖ ≤ 2 * T + 6),
          g ρ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hρ', hρle⟩ := hρ
        rw [Finset.mem_filter] at hρ'
        have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ'.1).2
        rw [hgf ρ hnt]
        exact hmid ρ hnt hρ'.2
      have hsub : (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ‖ρ‖ ≤ 2 * T + 6)
          ⊆ zeroSet (2 * T + 6) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hρ', hρle⟩ := hρ
        rw [Finset.mem_filter] at hρ'
        rw [mem_zeroSet]
        refine ⟨?_, (mem_zeroSet.mp hρ'.1).2⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hρle
      calc ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ‖ρ‖ ≤ 2 * T + 6), g ρ
          ≤ ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ‖ρ‖ ≤ 2 * T + 6),
              (analyticOrderNatAt riemannZeta ρ : ℝ) := Finset.sum_le_sum hpt
        _ ≤ ∑ ρ ∈ zeroSet (2 * T + 6), (analyticOrderNatAt riemannZeta ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => Nat.cast_nonneg _)
        _ ≤ C0 * (2 * T + 6) * Real.log (2 * T + 6) := hNmult _ (by linarith)
    have hpart3 : ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T + 6), g ρ
        ≤ 8 * K := by
      have hpt : ∀ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T + 6),
          g ρ ≤ 8 * W ρ := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨hρ', hρgt⟩ := hρ
        rw [Finset.mem_filter] at hρ'
        have hnt : NontrivialZero ρ := (mem_zeroSet.mp hρ'.1).2
        have hfar' := hfar ρ hnt (by push Not at hρgt; linarith)
        have hg : g ρ = ‖f ρ‖ := by
          have hf : f ρ = zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) := by simp [f, hnt]
          rw [hf, norm_div, norm_zeroMult, denom_eq, norm_mul]
        rw [hg]
        exact hfar'
      calc ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T + 6), g ρ
          ≤ ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T + 6), 8 * W ρ :=
            Finset.sum_le_sum hpt
        _ = 8 * ∑ ρ ∈ (S.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ ‖ρ‖ ≤ 2 * T + 6), W ρ := by
            rw [Finset.mul_sum]
        _ ≤ 8 * ∑ ρ ∈ S, W ρ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (by
              intro ρ hρ
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1) (fun ρ _ _ => hWnn ρ)
        _ ≤ 8 * K := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hWtsum S
    have hsum3 : ∑ ρ ∈ S, g ρ ≤ B := by
      rw [hsplit1, hsplit2]
      rw [hBdef]
      linarith
    exact hsum3
  -- summability of `f`
  have hfsumm : Summable f := by
    apply Summable.of_norm
    apply summable_of_sum_le (c := (∑ ρ ∈ zeroSet (2 * T + 6), ‖f ρ‖) + 8 * K)
    · intro ρ
      simp only [f]
      split_ifs <;> positivity
    · intro u
      have hsplit : ∑ ρ ∈ u, ‖f ρ‖ =
          ∑ ρ ∈ u.filter (fun ρ => ρ ∈ zeroSet (2 * T + 6)), ‖f ρ‖
          + ∑ ρ ∈ u.filter (fun ρ => ρ ∉ zeroSet (2 * T + 6)), ‖f ρ‖ :=
        (Finset.sum_filter_add_sum_filter_not u (fun ρ => ρ ∈ zeroSet (2 * T + 6)) (fun ρ => ‖f ρ‖)).symm
      rw [hsplit]
      have hA : ∑ ρ ∈ u.filter (fun ρ => ρ ∈ zeroSet (2 * T + 6)), ‖f ρ‖
          ≤ ∑ ρ ∈ zeroSet (2 * T + 6), ‖f ρ‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ; rw [Finset.mem_filter] at hρ; exact hρ.2
        · intro ρ _ _; exact norm_nonneg _
      have hB : ∑ ρ ∈ u.filter (fun ρ => ρ ∉ zeroSet (2 * T + 6)), ‖f ρ‖ ≤ 8 * K := by
        have hpt : ∀ ρ ∈ u.filter (fun ρ => ρ ∉ zeroSet (2 * T + 6)), ‖f ρ‖ ≤ 8 * W ρ := by
          intro ρ hρ
          rw [Finset.mem_filter] at hρ
          obtain ⟨hρu, hρnot⟩ := hρ
          by_cases hnt : NontrivialZero ρ
          · have hlt : 2 * T + 6 < ‖ρ‖ := by
              by_contra hle
              push Not at hle
              apply hρnot
              rw [mem_zeroSet]
              refine ⟨?_, hnt⟩
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hle
            exact hfar ρ hnt hlt
          · have hf0 : f ρ = 0 := by simp [f, hnt]
            simp [hf0, hWnn ρ]
        calc ∑ ρ ∈ u.filter (fun ρ => ρ ∉ zeroSet (2 * T + 6)), ‖f ρ‖
            ≤ ∑ ρ ∈ u.filter (fun ρ => ρ ∉ zeroSet (2 * T + 6)), 8 * W ρ :=
              Finset.sum_le_sum hpt
          _ = 8 * ∑ ρ ∈ u.filter (fun ρ => ρ ∉ zeroSet (2 * T + 6)), W ρ := by
              rw [Finset.mul_sum]
          _ ≤ 8 * ∑ ρ ∈ u, W ρ := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun ρ hρ => (Finset.mem_filter.mp hρ).1) (fun ρ _ _ => hWnn ρ)
          _ ≤ 8 * K := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact hWtsum u
      linarith
  -- pass to the limit
  have hlim : Tendsto (fun N : ℝ => ∑ ρ ∈ zeroSet N, f ρ) atTop (𝓝 (∑' ρ, f ρ)) :=
    WeilHadamard.tendsto_sum_zeroSet_of_summable hfsumm (fun ρ hρ => by simp [f, hρ])
  have hnormlim : Tendsto (fun N : ℝ => ‖∑ ρ ∈ zeroSet N, f ρ‖) atTop (𝓝 ‖∑' ρ, f ρ‖) :=
    (continuous_norm.tendsto _).comp hlim
  have hle : ‖∑' ρ, f ρ‖ ≤ B :=
    le_of_tendsto hnormlim (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN using hbound_fin N hN)
  -- algebra: `B ≤ 100*(C0+K+1) * T^12`
  have hηT : η * T = T ^ (-9 : ℝ) := by
    rw [hηdef]
    have h1 : T ^ (-10 : ℝ) * T = T ^ (-10 : ℝ) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hTpos]
    norm_num
  have hinvηT : 1 / (η * T) = T ^ (9 : ℝ) := by
    rw [hηT, one_div, ← Real.rpow_neg hTpos.le]
    norm_num
  have hlogT : Real.log (T + 3) ≤ 2 * T := by
    have h1 : Real.log (T + 3) ≤ T + 3 := Real.log_le_self (by linarith)
    linarith
  have hlog2 : Real.log (2 * T + 6) ≤ 4 * T := by
    have h1 : Real.log (2 * T + 6) ≤ 2 * T + 6 := Real.log_le_self (by linarith)
    linarith
  have hT3 : T + 3 ≤ 2 * T := by linarith
  have h2T6 : 2 * T + 6 ≤ 4 * T := by linarith
  have hpow11 : T ^ (11 : ℝ) ≤ T ^ (12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hpow2 : T ^ (2 : ℝ) ≤ T ^ (12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hT12 : 1 ≤ T ^ (12 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hT9nn : 0 ≤ T ^ (9 : ℝ) := Real.rpow_nonneg hTpos.le _
  have hT11nn : 0 ≤ T ^ (11 : ℝ) := Real.rpow_nonneg hTpos.le _
  have hB1 : (1 / (η * T)) * (C0 * (T + 3) * Real.log (T + 3)) ≤ 4 * C0 * T ^ (11 : ℝ) := by
    rw [hinvηT]
    have h1 : C0 * (T + 3) * Real.log (T + 3) ≤ C0 * (2 * T) * (2 * T) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hT3 hC0
      · exact hlogT
      · exact Real.log_nonneg (by linarith)
      · positivity
    have h2 : C0 * (2 * T) * (2 * T) = 4 * C0 * T ^ 2 := by ring
    calc T ^ (9 : ℝ) * (C0 * (T + 3) * Real.log (T + 3))
        ≤ T ^ (9 : ℝ) * (C0 * (2 * T) * (2 * T)) := by
          apply mul_le_mul_of_nonneg_left h1 hT9nn
      _ = 4 * C0 * (T ^ (9 : ℝ) * T ^ 2) := by rw [h2]; ring
      _ = 4 * C0 * T ^ (11 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_add hTpos]
          norm_num
  have hB2 : C0 * (2 * T + 6) * Real.log (2 * T + 6) ≤ 16 * C0 * T ^ (2 : ℝ) := by
    have h1 : C0 * (2 * T + 6) * Real.log (2 * T + 6) ≤ C0 * (4 * T) * (4 * T) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left h2T6 hC0
      · exact hlog2
      · exact Real.log_nonneg (by linarith)
      · positivity
    have h2 : C0 * (4 * T) * (4 * T) = 16 * C0 * T ^ 2 := by ring
    calc C0 * (2 * T + 6) * Real.log (2 * T + 6)
        ≤ C0 * (4 * T) * (4 * T) := h1
      _ = 16 * C0 * T ^ 2 := h2
      _ = 16 * C0 * T ^ (2 : ℝ) := by
          rw [Real.rpow_two]
  have hB3 : 8 * K ≤ 8 * K * T ^ (12 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hT12 (by positivity : (0:ℝ) ≤ 8 * K)
    linarith
  have hBle : B ≤ 100 * (C0 + K + 1) * T ^ (12 : ℝ) := by
    rw [hBdef]
    have hb1 : (1 / (η * T)) * (C0 * (T + 3) * Real.log (T + 3)) ≤ 4 * C0 * T ^ (12 : ℝ) :=
      le_trans hB1 (by
        have := mul_le_mul_of_nonneg_left hpow11 (by positivity : (0:ℝ) ≤ 4 * C0)
        linarith)
    have hb2 : C0 * (2 * T + 6) * Real.log (2 * T + 6) ≤ 16 * C0 * T ^ (12 : ℝ) :=
      le_trans hB2 (by
        have := mul_le_mul_of_nonneg_left hpow2 (by positivity : (0:ℝ) ≤ 16 * C0)
        linarith)
    have hb3 : 8 * K ≤ 8 * K * T ^ (12 : ℝ) := hB3
    have hT12' : 0 ≤ T ^ (12 : ℝ) := Real.rpow_nonneg hTpos.le _
    have hC0T := mul_nonneg hC0 hT12'
    have hKT := mul_nonneg hKnn hT12'
    nlinarith [hb1, hb2, hb3, hT12']
  calc ‖∑' ρ, f ρ‖ ≤ B := hle
    _ ≤ 100 * (C0 + K + 1) * T ^ (12 : ℝ) := hBle
    _ = 100 * (C0 + K + 1) * |s.im| ^ (12 : ℝ) := by rw [hTdef]

end WeilZeroSum
