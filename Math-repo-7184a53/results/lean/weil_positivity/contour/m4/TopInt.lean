import Mathlib

open Real MeasureTheory Filter Complex
open scoped Topology

lemma integrableOn_pow_mul_exp_neg {n : ℕ} {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-p * t)) (Set.Ioi 0) := by
  have key := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := p) (by positivity) hp
  have hfun : (fun t : ℝ => t ^ n * Real.exp (-p * t)) =
      (fun t : ℝ => t ^ (((n : ℝ) + 1) - 1) * Real.exp (-(p * t))) := by
    funext t
    rw [show (((n : ℝ) + 1) - 1) = (n : ℝ) by ring, Real.rpow_natCast]
    ring_nf
  rw [hfun]
  apply Integrable.of_integral_ne_zero
  rw [key]
  positivity

lemma integrableOn_rpow_mul_exp_neg_of_le_one {p ρ : ℝ} (hp : 0 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-p * t)) (Set.Ioi 1) := by
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-p * t)) (Set.Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -p) (by linarith : -p < 0) 1
    simpa [neg_mul] using h
  apply Integrable.mono hint_exp
  · -- AEStronglyMeasurable
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · apply continuousOn_of_forall_continuousAt
      intro t ht
      exact Real.continuousAt_rpow_const t (ρ - 1) (Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
    · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have hpow : t ^ (ρ - 1) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le ht1 (show ρ - 1 ≤ 0 by linarith)
      simpa using h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnonneg : 0 ≤ Real.exp (-p * t) := (Real.exp_pos _).le
    have : t ^ (ρ - 1) * Real.exp (-p * t) ≤ 1 * Real.exp (-p * t) := by
      exact mul_le_mul_of_nonneg_right hpow hnonneg
    simpa using this

lemma integral_Ioi_one_rpow_exp_le_one {p ρ : ℝ} (hp : 0 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) ≤ 1 / p := by
  have hint_f := integrableOn_rpow_mul_exp_neg_of_le_one hp hρ0 hρ1
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-p * t)) (Set.Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -p) (by linarith : -p < 0) 1
    simpa [neg_mul] using h
  have hmono : ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) ≤
      ∫ t : ℝ in Set.Ioi 1, Real.exp (-p * t) := by
    apply setIntegral_mono_on hint_f hint_exp measurableSet_Ioi
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have hpow : t ^ (ρ - 1) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le ht1 (show ρ - 1 ≤ 0 by linarith)
      simpa using h
    exact mul_le_of_le_one_left (Real.exp_nonneg _) hpow
  have hval : ∫ t : ℝ in Set.Ioi 1, Real.exp (-p * t) = Real.exp (-p) / p := by
    have h := integral_exp_mul_Ioi (a := -p) (by linarith : -p < 0) 1
    have h2 : -Real.exp (-p * 1) / (-p) = Real.exp (-p) / p := by
      rw [neg_div_neg_eq]; ring_nf
    rw [h, h2]
  calc ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t)
      ≤ ∫ t : ℝ in Set.Ioi 1, Real.exp (-p * t) := hmono
    _ = Real.exp (-p) / p := hval
    _ ≤ 1 / p := by
        gcongr
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [hp]

lemma Gamma_le_exp_mul_log {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Real.Gamma ρ ≤ Real.exp (ρ * Real.log ρ) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  set n : ℕ := Nat.floor ρ with hn
  have hnle : (n : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hlt : ρ < (n : ℝ) + 1 := Nat.lt_floor_add_one ρ
  have hn1 : 1 ≤ n := by
    by_contra h
    push Not at h
    have h0 : n = 0 := by omega
    rw [h0] at hlt
    simp at hlt
    linarith
  have hmem1 : (n : ℝ) ∈ Set.Ioi (0:ℝ) := by simp; positivity
  have hmem2 : ((n : ℝ) + 1) ∈ Set.Ioi (0:ℝ) := by simp; positivity
  have hconv : Real.Gamma (((n : ℝ) + 1 - ρ) • (n : ℝ) + (ρ - (n : ℝ)) • ((n : ℝ) + 1)) ≤
      ((n : ℝ) + 1 - ρ) • Real.Gamma (n : ℝ) + (ρ - (n : ℝ)) • Real.Gamma ((n : ℝ) + 1) := by
    apply Real.convexOn_Gamma.2 hmem1 hmem2
    · linarith
    · linarith
    · ring
  have harg : ((n : ℝ) + 1 - ρ) • (n : ℝ) + (ρ - (n : ℝ)) • ((n : ℝ) + 1) = ρ := by
    simp [smul_eq_mul]; ring
  rw [harg] at hconv
  have hfac : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
    have := Real.Gamma_nat_eq_factorial n
    simpa using this
  have hGn_le : Real.Gamma (n : ℝ) ≤ Real.Gamma ((n : ℝ) + 1) := by
    have hpos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have heq : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      have := Real.Gamma_add_one (s := (n : ℝ)) (by positivity)
      simpa using this
    rw [heq]
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hle : ((n : ℝ) + 1 - ρ) * Real.Gamma (n : ℝ) + (ρ - (n : ℝ)) * Real.Gamma ((n : ℝ) + 1)
      ≤ Real.Gamma ((n : ℝ) + 1) := by
    have ha : 0 ≤ (n : ℝ) + 1 - ρ := by linarith
    have hb : 0 ≤ ρ - (n : ℝ) := by linarith
    have hsum : ((n : ℝ) + 1 - ρ) + (ρ - (n : ℝ)) = 1 := by ring
    calc ((n : ℝ) + 1 - ρ) * Real.Gamma (n : ℝ) + (ρ - (n : ℝ)) * Real.Gamma ((n : ℝ) + 1)
        ≤ ((n : ℝ) + 1 - ρ) * Real.Gamma ((n : ℝ) + 1) + (ρ - (n : ℝ)) * Real.Gamma ((n : ℝ) + 1) := by
          gcongr
      _ = (((n : ℝ) + 1 - ρ) + (ρ - (n : ℝ))) * Real.Gamma ((n : ℝ) + 1) := by ring
      _ = Real.Gamma ((n : ℝ) + 1) := by rw [hsum, one_mul]
  have hGρ : Real.Gamma ρ ≤ (n.factorial : ℝ) := by
    rw [← hfac]
    exact hconv.trans hle
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have h2 : (n : ℝ) ^ n ≤ ρ ^ n := by
    apply pow_le_pow_left₀ (by positivity) hnle
  have h3 : ρ ^ n ≤ ρ ^ ρ := by
    have h : ρ ^ (n : ℝ) ≤ ρ ^ ρ := Real.rpow_le_rpow_of_exponent_le hρ hnle
    simpa [Real.rpow_natCast] using h
  have h4 : ρ ^ ρ = Real.exp (ρ * Real.log ρ) := by
    rw [Real.rpow_def_of_pos hρpos, mul_comm]
  calc Real.Gamma ρ ≤ (n.factorial : ℝ) := hGρ
    _ ≤ (n : ℝ) ^ n := h1
    _ ≤ ρ ^ n := h2
    _ ≤ ρ ^ ρ := h3
    _ = Real.exp (ρ * Real.log ρ) := h4

lemma integral_Ioi_one_rpow_exp_le_of_gt_one {p ρ : ℝ} (hp : 0 < p) (hρ : 1 < ρ) :
    ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) ≤
      Real.exp ((1 + 2 * |Real.log p|) * ρ * Real.log (ρ + 2)) := by
  set n : ℕ := Nat.floor ρ with hn
  have hρpos : 0 < ρ := by linarith
  have hρle : (n : ℝ) ≤ ρ := Nat.floor_le (by linarith)
  have hlt : ρ < (n : ℝ) + 1 := Nat.lt_floor_add_one ρ
  have hn1 : 1 ≤ n := by
    by_contra h
    push Not at h
    have h0 : n = 0 := by omega
    rw [h0] at hρle hlt
    simp at hρle hlt
    linarith
  have hint_pow := integrableOn_pow_mul_exp_neg (n := n) (p := p) hp
  have hint_pow1 : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-p * t)) (Set.Ioi 1) :=
    hint_pow.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hle_pow : ∀ t ∈ Set.Ioi (1:ℝ), t ^ (ρ - 1) ≤ t ^ n := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have h := Real.rpow_le_rpow_of_exponent_le ht1 (show ρ - 1 ≤ (n : ℝ) by linarith)
    simpa [Real.rpow_natCast] using h
  have hcont_f : ContinuousOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-p * t)) (Set.Ioi 1) := by
    apply ContinuousOn.mul
    · apply continuousOn_of_forall_continuousAt
      intro t ht
      exact Real.continuousAt_rpow_const t (ρ - 1) (Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
    · fun_prop
  have hint_f1 : IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-p * t)) (Set.Ioi 1) := by
    apply Integrable.mono hint_pow1 (hcont_f.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (lt_trans zero_lt_one ht)
    have hnn1 : 0 ≤ t ^ (ρ - 1) * Real.exp (-p * t) :=
      mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_nonneg _)
    have hnn2 : 0 ≤ t ^ n * Real.exp (-p * t) :=
      mul_nonneg (pow_nonneg ht0 n) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    exact mul_le_mul_of_nonneg_right (hle_pow t ht) (Real.exp_nonneg _)
  have hmono1 : ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) ≤
      ∫ t : ℝ in Set.Ioi 1, t ^ n * Real.exp (-p * t) := by
    apply setIntegral_mono_on hint_f1 hint_pow1 measurableSet_Ioi
    intro t ht
    exact mul_le_mul_of_nonneg_right (hle_pow t ht) (Real.exp_nonneg _)
  have hmono2 : ∫ t : ℝ in Set.Ioi 1, t ^ n * Real.exp (-p * t) ≤
      ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-p * t) := by
    apply setIntegral_mono_set hint_pow
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (pow_nonneg (le_of_lt ht) n) (Real.exp_nonneg _)
    · exact Eventually.of_forall fun x (hx : x ∈ Set.Ioi (1:ℝ)) =>
        Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
  have hval : ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-p * t) =
      (1 / p) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
    have key := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := p) (by positivity) hp
    have hfun : (fun t : ℝ => t ^ n * Real.exp (-p * t)) =
        (fun t : ℝ => t ^ (((n : ℝ) + 1) - 1) * Real.exp (-(p * t))) := by
      funext t
      rw [show (((n : ℝ) + 1) - 1) = (n : ℝ) by ring, Real.rpow_natCast]
      ring_nf
    rw [hfun, key]
  have hGam : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial n
  have hbase_le : (1 / p) ^ ((n : ℝ) + 1) ≤ Real.exp (2 * ρ * |Real.log p|) := by
    have hpos : 0 < (1 / p : ℝ) := by positivity
    have h1 : (1 / p) ^ ((n : ℝ) + 1) = Real.exp (((n : ℝ) + 1) * Real.log (1 / p)) := by
      rw [Real.rpow_def_of_pos hpos]; ring_nf
    rw [h1]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (1 / p) = -Real.log p := by
      rw [Real.log_div one_ne_zero (ne_of_gt hp), Real.log_one]; ring
    rw [hlog]
    have h1' : ((n : ℝ) + 1) ≤ 2 * ρ := by linarith
    have h2' : 0 ≤ |Real.log p| := abs_nonneg _
    calc ((n : ℝ) + 1) * (-Real.log p) ≤ ((n : ℝ) + 1) * |Real.log p| := by
          gcongr
          exact neg_le_abs _
      _ ≤ (2 * ρ) * |Real.log p| := by gcongr
  have hfac_le : (n.factorial : ℝ) ≤ Real.exp (ρ * Real.log ρ) := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have h2 : (n : ℝ) ^ n ≤ ρ ^ n := by
      apply pow_le_pow_left₀ (by positivity) hρle
    have h3 : ρ ^ n ≤ ρ ^ ρ := by
      have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hρ) hρle
      simpa [Real.rpow_natCast] using h
    have h4 : ρ ^ ρ = Real.exp (ρ * Real.log ρ) := by
      rw [Real.rpow_def_of_pos hρpos, mul_comm]
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := h1
      _ ≤ ρ ^ n := h2
      _ ≤ ρ ^ ρ := h3
      _ = Real.exp (ρ * Real.log ρ) := h4
  have hlog2 : 1 ≤ Real.log (ρ + 2) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  calc ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t)
      ≤ ∫ t : ℝ in Set.Ioi 1, t ^ n * Real.exp (-p * t) := hmono1
    _ ≤ ∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-p * t) := hmono2
    _ = (1 / p) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := hval
    _ = (1 / p) ^ ((n : ℝ) + 1) * (n.factorial : ℝ) := by rw [hGam]
    _ ≤ Real.exp (2 * ρ * |Real.log p|) * Real.exp (ρ * Real.log ρ) := by gcongr
    _ = Real.exp (2 * ρ * |Real.log p| + ρ * Real.log ρ) := by rw [← Real.exp_add]
    _ ≤ Real.exp ((1 + 2 * |Real.log p|) * ρ * Real.log (ρ + 2)) := by
        apply Real.exp_le_exp.mpr
        have hlogρ : Real.log ρ ≤ Real.log (ρ + 2) := by
          apply Real.log_le_log (by linarith); linarith
        have hA : ρ * Real.log ρ ≤ ρ * Real.log (ρ + 2) := by gcongr
        have hB : 2 * ρ * |Real.log p| ≤ 2 * |Real.log p| * (ρ * Real.log (ρ + 2)) := by
          have habs : 0 ≤ |Real.log p| := abs_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hlog2 hρpos.le]
        nlinarith

lemma integral_Ioi_one_rpow_exp_le {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ ρ : ℝ, 0 ≤ ρ →
      ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) ≤
        C * Real.exp (C * ρ * Real.log (ρ + 2)) := by
  set C : ℝ := max (max (1 / p) (1 + 2 * |Real.log p|)) 1 + 1 with hCdef
  have hC1 : 1 / p ≤ C := by
    have h1 : 1 / p ≤ max (1 / p) (1 + 2 * |Real.log p|) := le_max_left _ _
    have h2 : max (1 / p) (1 + 2 * |Real.log p|) ≤ max (max (1 / p) (1 + 2 * |Real.log p|)) 1 :=
      le_max_left _ _
    rw [hCdef]; linarith
  have hC2 : 1 + 2 * |Real.log p| ≤ C := by
    have h1 : 1 + 2 * |Real.log p| ≤ max (1 / p) (1 + 2 * |Real.log p|) := le_max_right _ _
    have h2 : max (1 / p) (1 + 2 * |Real.log p|) ≤ max (max (1 / p) (1 + 2 * |Real.log p|)) 1 :=
      le_max_left _ _
    rw [hCdef]; linarith
  have hCpos : 0 < C := by positivity
  have hC1le : 1 ≤ C := by
    have h2 : (1 : ℝ) ≤ max (max (1 / p) (1 + 2 * |Real.log p|)) 1 := le_max_right _ _
    rw [hCdef]; linarith
  refine ⟨C, hCpos, fun ρ hρ => ?_⟩
  rcases le_or_gt ρ 1 with hle | hgt
  · have h := integral_Ioi_one_rpow_exp_le_one hp hρ hle
    have hexp : 1 ≤ Real.exp (C * ρ * Real.log (ρ + 2)) := by
      apply Real.one_le_exp
      apply mul_nonneg
      · exact mul_nonneg hCpos.le hρ
      · apply Real.log_nonneg
        linarith
    calc ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t)
        ≤ 1 / p := h
      _ ≤ C := hC1
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * Real.exp (C * ρ * Real.log (ρ + 2)) := by gcongr
  · have h := integral_Ioi_one_rpow_exp_le_of_gt_one hp hgt
    have hexp_le : Real.exp ((1 + 2 * |Real.log p|) * ρ * Real.log (ρ + 2)) ≤
        Real.exp (C * ρ * Real.log (ρ + 2)) := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log (ρ + 2) := Real.log_nonneg (by linarith)
      have hρ0 : 0 ≤ ρ := by linarith
      have : (1 + 2 * |Real.log p|) * ρ * Real.log (ρ + 2) ≤ C * ρ * Real.log (ρ + 2) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        exact mul_le_mul_of_nonneg_right hC2 hρ0
      exact this
    have hCge : 1 ≤ C := hC1le
    calc ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t)
        ≤ Real.exp ((1 + 2 * |Real.log p|) * ρ * Real.log (ρ + 2)) := h
      _ ≤ Real.exp (C * ρ * Real.log (ρ + 2)) := hexp_le
      _ ≤ C * Real.exp (C * ρ * Real.log (ρ + 2)) := by
          exact le_mul_of_one_le_left (Real.exp_nonneg _) hCge

lemma integrableOn_rpow_mul_exp_neg_of_nonneg {p ρ : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-p * t)) (Set.Ioi 1) := by
  rcases le_or_gt ρ 1 with hle | hgt
  · exact integrableOn_rpow_mul_exp_neg_of_le_one hp hρ hle
  · set n : ℕ := Nat.floor ρ with hn
    have hρle : (n : ℝ) ≤ ρ := Nat.floor_le (by linarith)
    have hlt : ρ < (n : ℝ) + 1 := Nat.lt_floor_add_one ρ
    have hint_pow := integrableOn_pow_mul_exp_neg (n := n) (p := p) hp
    have hint_pow1 : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-p * t)) (Set.Ioi 1) :=
      hint_pow.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hcont_f : ContinuousOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-p * t)) (Set.Ioi 1) := by
      apply ContinuousOn.mul
      · apply continuousOn_of_forall_continuousAt
        intro t ht
        exact Real.continuousAt_rpow_const t (ρ - 1) (Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
      · fun_prop
    apply Integrable.mono hint_pow1 (hcont_f.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (lt_trans zero_lt_one ht)
    have hpow : t ^ (ρ - 1) ≤ t ^ n := by
      have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (show ρ - 1 ≤ (n : ℝ) by linarith)
      simpa [Real.rpow_natCast] using h
    have hnn1 : 0 ≤ t ^ (ρ - 1) * Real.exp (-p * t) :=
      mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_nonneg _)
    have hnn2 : 0 ≤ t ^ n * Real.exp (-p * t) :=
      mul_nonneg (pow_nonneg ht0 n) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
