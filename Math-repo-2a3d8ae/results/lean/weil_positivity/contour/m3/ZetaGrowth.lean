import Mathlib
import weil_explicit_formula
import FM
import GammaBound

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZC

/-! ## Mellin representation bound for `completedRiemannZeta₀` -/

lemma norm_mellin_le_integral (u : ℂ) :
    ‖mellin P.f_modif u‖ ≤ ∫ x : ℝ in Set.Ioi 0, x ^ (u.re - 1) * ‖P.f_modif x‖ := by
  calc ‖mellin P.f_modif u‖
      = ‖∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (u - 1) • P.f_modif x‖ := rfl
    _ ≤ ∫ x : ℝ in Set.Ioi 0, ‖(x : ℂ) ^ (u - 1) • P.f_modif x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ in Set.Ioi 0, x ^ (u.re - 1) * ‖P.f_modif x‖ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hx)]
        simp [Complex.sub_re]

lemma integrableOn_mellin_norm (u : ℂ) :
    IntegrableOn (fun x : ℝ => x ^ (u.re - 1) * ‖P.f_modif x‖) (Set.Ioi 0) := by
  have h := ((WeakFEPair.isStrongFEPair_toStrongFEPair P).hasMellin u).1
  have hnorm : IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (u - 1) • P.f_modif x‖) (Set.Ioi 0) :=
    h.norm
  refine hnorm.congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hx)]
  simp [Complex.sub_re]

lemma integrableOn_exp_neg_mul_Ioi_one {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x : ℝ => Real.exp (-p * x)) (Set.Ioi 1) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := p)
    (by norm_num) one_pos hp).mono_set
    (fun x (hx : x ∈ Set.Ioi (1:ℝ)) => by rw [Set.mem_Ioi] at hx ⊢; linarith)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Set.mem_Ioi] at hx
  rw [Real.rpow_zero, Real.rpow_one]
  ring_nf

lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_one {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    IntegrableOn (fun x : ℝ => x ^ (σ - 1) * Real.exp (-p * x)) (Set.Ioi 1) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := p)
    (by linarith) one_pos hp).mono_set
    (fun x (hx : x ∈ Set.Ioi (1:ℝ)) => by rw [Set.mem_Ioi] at hx ⊢; linarith)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Set.mem_Ioi] at hx
  rw [Real.rpow_one]

lemma integrableOn_rpow_inv_mul_exp_neg_mul_Ioi_one {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x : ℝ => x ^ ((0:ℝ) - 1) * Real.exp (-p * x)) (Set.Ioi 1) := by
  have hbase := integrableOn_exp_neg_mul_Ioi_one hp
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ ((0:ℝ) - 1) * Real.exp (-p * x))
      (volume.restrict (Set.Ioi 1)) := by
    have hcont : ContinuousOn (fun x : ℝ => x ^ ((0:ℝ) - 1) * Real.exp (-p * x))
        (Set.Ioi 1) := by
      apply ContinuousOn.mul
      · intro x hx
        exact (Real.continuousAt_rpow_const x ((0:ℝ) - 1)
          (Or.inl (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0))).continuousWithinAt
      · fun_prop
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hbase hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  have hxpos : 0 < x := by linarith
  have hnonneg : 0 ≤ x ^ ((0:ℝ) - 1) * Real.exp (-p * x) :=
    mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hle : x ^ ((0:ℝ) - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hx) (by norm_num)
  have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-p * x)).le
  rwa [one_mul] at this

lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_one' {σ p : ℝ} (hσ : 0 ≤ σ) (hp : 0 < p) :
    IntegrableOn (fun x : ℝ => x ^ (σ - 1) * Real.exp (-p * x)) (Set.Ioi 1) := by
  rcases eq_or_lt_of_le hσ with h | h
  · rw [← h]
    exact integrableOn_rpow_inv_mul_exp_neg_mul_Ioi_one hp
  · exact integrableOn_rpow_mul_exp_neg_mul_Ioi_one h hp

lemma exp_bound_Ioi_one {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ in Set.Ioi 1, Real.exp (-p * x)) ≤ 1 / p := by
  have h_int0 : IntegrableOn (fun x : ℝ => Real.exp (-p * x)) (Set.Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := p)
      (by norm_num) one_pos hp)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [Set.mem_Ioi] at hx
    rw [Real.rpow_zero, Real.rpow_one]
    ring_nf
  have h_sub : IntegrableOn (fun x : ℝ => Real.exp (-p * x)) (Set.Ioi 1) :=
    integrableOn_exp_neg_mul_Ioi_one hp
  have h1 : (∫ x : ℝ in Set.Ioi 1, Real.exp (-p * x)) ≤ ∫ x : ℝ in Set.Ioi 0, Real.exp (-p * x) := by
    refine setIntegral_mono_set h_int0 ?_ ?_
    · filter_upwards with x
      exact (Real.exp_pos _).le
    · rw [ae_le_set]
      have : (Set.Ioi (1:ℝ)) \ (Set.Ioi 0) = ∅ := by ext x; simp
      rw [this]; simp
  have h2 : (∫ x : ℝ in Set.Ioi 0, Real.exp (-p * x)) = 1 / p := by
    have hsub := integral_comp_mul_left_Ioi' (fun x : ℝ => Real.exp (-x)) (a := 0) hp
    rw [mul_zero] at hsub
    have heq : (∫ x : ℝ in Set.Ioi 0, Real.exp (-(p * x))) = ∫ x : ℝ in Set.Ioi 0, Real.exp (-p * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      congr 1
      ring
    rw [← heq, eq_div_iff hp.ne', mul_comm, ← smul_eq_mul, hsub, integral_exp_neg_Ioi_zero]
  linarith

lemma integral_Ioi_exp_mul_bound {p : ℝ} (hp : 0 < p) :
    ∃ KJ : ℝ, 0 < KJ ∧ ∀ σ : ℝ, 0 ≤ σ →
      (∫ x : ℝ in Set.Ioi 1, x ^ (σ - 1) * Real.exp (-p * x))
        ≤ Real.exp (KJ * (σ + 2) * Real.log (σ + 2)) := by
  obtain ⟨CΓ, hCΓpos, hCΓ⟩ := Gamma_le_exp_mul_log
  set KJ : ℝ := CΓ + |Real.log (1 / p)| + 1 with hKJdef
  have hKJpos : 0 < KJ := by rw [hKJdef]; linarith [hCΓpos, abs_nonneg (Real.log (1 / p))]
  refine ⟨KJ, hKJpos, ?_⟩
  intro σ hσ
  set x : ℝ := (σ + 2) * Real.log (σ + 2) with hxdef
  have hx1 : 1 ≤ x := by
    rw [hxdef]
    have h2 : (2:ℝ) ≤ σ + 2 := by linarith
    have hl : Real.log 2 ≤ Real.log (σ + 2) := Real.log_le_log (by norm_num) h2
    have hlog2 : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Real.log_two_gt_d9]
  have hKJ_abs : |Real.log (1 / p)| ≤ KJ := by
    rw [hKJdef]; linarith [hCΓpos]
  have hCΓ_le : CΓ ≤ KJ := by
    rw [hKJdef]; linarith [abs_nonneg (Real.log (1 / p))]
  by_cases hσ1 : σ ≤ 1
  · have hle : (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * Real.exp (-p * y))
        ≤ ∫ y : ℝ in Set.Ioi 1, Real.exp (-p * y) := by
      apply setIntegral_mono_on ?_ (integrableOn_exp_neg_mul_Ioi_one hp) measurableSet_Ioi ?_
      · exact integrableOn_rpow_mul_exp_neg_mul_Ioi_one' hσ hp
      · intro y hy
        rw [Set.mem_Ioi] at hy
        have hpow : y ^ (σ - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hy) (by linarith)
        have := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-p * y)).le
        rwa [one_mul] at this
    have h := le_trans hle (exp_bound_Ioi_one hp)
    have h1p : 1 / p ≤ Real.exp (KJ * x) := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 1 / p)]
      rw [Real.exp_le_exp]
      calc Real.log (1 / p) ≤ |Real.log (1 / p)| := le_abs_self _
        _ ≤ |Real.log (1 / p)| * x := le_mul_of_one_le_right (abs_nonneg _) hx1
        _ ≤ KJ * x := mul_le_mul_of_nonneg_right hKJ_abs (by linarith)
    have h1p' : 1 / p ≤ Real.exp (KJ * (σ + 2) * Real.log (σ + 2)) := by
      convert h1p using 2
      rw [hxdef]
      ring
    exact le_trans h h1p'
  · push Not at hσ1
    have hσpos : 0 < σ := by linarith
    have hle : (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * Real.exp (-p * y))
        ≤ ∫ y : ℝ in Set.Ioi 0, y ^ (σ - 1) * Real.exp (-p * y) := by
      have h0 : IntegrableOn (fun y : ℝ => y ^ (σ - 1) * Real.exp (-p * y)) (Set.Ioi 0) := by
        have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := p)
          (by linarith) one_pos hp)
        refine h.congr_fun ?_ measurableSet_Ioi
        intro y hy
        dsimp only
        rw [Set.mem_Ioi] at hy
        rw [Real.rpow_one]
      refine setIntegral_mono_set h0 ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hypos : 0 < y := Set.mem_Ioi.mp hy
        exact mul_nonneg (Real.rpow_nonneg hypos.le _) (Real.exp_pos _).le
      · rw [ae_le_set]
        have : (Set.Ioi (1:ℝ)) \ (Set.Ioi 0) = ∅ := by ext y; simp
        rw [this]; simp
    have hval : (∫ y : ℝ in Set.Ioi 0, y ^ (σ - 1) * Real.exp (-p * y))
        = (1 / p) ^ σ * Real.Gamma σ := by
      have h := integral_rpow_mul_exp_neg_mul_Ioi (a := σ) (r := p) hσpos hp
      simpa only [neg_mul] using h
    have hΓexp : Real.Gamma σ ≤ Real.exp (CΓ * x) := by
      refine le_trans (hCΓ σ (by linarith)) ?_
      apply Real.exp_le_exp.mpr
      have hlσ : Real.log σ ≤ Real.log (σ + 2) := Real.log_le_log hσpos (by linarith)
      have hnn : 0 ≤ Real.log σ := Real.log_nonneg (by linarith)
      have h3 : σ * Real.log σ ≤ (σ + 2) * Real.log (σ + 2) := by
        have h2 : σ ≤ σ + 2 := by linarith
        have := mul_le_mul h2 hlσ hnn (by linarith)
        linarith
      rw [hxdef]
      nlinarith [hCΓpos]
    have hstep : (1 / p) ^ σ * Real.Gamma σ
        ≤ Real.exp (CΓ * x + σ * |Real.log (1 / p)|) := by
      have hp1 : (0:ℝ) < 1 / p := by positivity
      have hpow : (1 / p) ^ σ = Real.exp (σ * Real.log (1 / p)) := by
        rw [Real.rpow_def_of_pos hp1]
        congr 1
        ring
      rw [hpow]
      calc Real.exp (σ * Real.log (1 / p)) * Real.Gamma σ
          ≤ Real.exp (σ * Real.log (1 / p)) * Real.exp (CΓ * x) :=
              mul_le_mul_of_nonneg_left hΓexp (Real.exp_pos _).le
        _ = Real.exp (σ * Real.log (1 / p) + CΓ * x) := by rw [← Real.exp_add]
        _ ≤ Real.exp (CΓ * x + σ * |Real.log (1 / p)|) := by
              apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (1 / p))) hσpos.le
              linarith
    have hKJle : CΓ * x + σ * |Real.log (1 / p)| ≤ KJ * x := by
      have hxnn : 0 ≤ x := by linarith
      have hσx : σ ≤ x := by
        rw [hxdef]
        have hlog3 : (1:ℝ) ≤ Real.log (σ + 2) := by
          have h3 : (3:ℝ) ≤ σ + 2 := by linarith
          have hl : Real.log 3 ≤ Real.log (σ + 2) := Real.log_le_log (by norm_num) h3
          have hlog3' : (1:ℝ) < Real.log 3 := by
            rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
            exact Real.exp_one_lt_three
          linarith
        nlinarith
      have hmul : σ * |Real.log (1 / p)| ≤ x * |Real.log (1 / p)| :=
        mul_le_mul_of_nonneg_right hσx (abs_nonneg _)
      have hCJ : CΓ + |Real.log (1 / p)| ≤ KJ := by rw [hKJdef]; linarith
      have hcx := mul_le_mul_of_nonneg_right hCJ hxnn
      nlinarith [hmul, hcx]
    have hexp := Real.exp_le_exp.mpr hKJle
    have hexp' : Real.exp (CΓ * x + σ * |Real.log (1 / p)|)
        ≤ Real.exp (KJ * (σ + 2) * Real.log (σ + 2)) := by
      convert hexp using 2
      rw [hxdef]
      ring
    exact le_trans (le_trans (le_trans hle (le_of_eq hval)) hstep) hexp'

lemma integral_Ioc_one_bound {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hnear : ∀ x ∈ Set.Ioo (0:ℝ) 1, ‖P.f_modif x‖ ≤ C0 * x^2) (u : ℂ) (hu : 0 ≤ u.re) :
    (∫ x : ℝ in Set.Ioc 0 1, x ^ (u.re - 1) * ‖P.f_modif x‖) ≤ C0 := by
  have hnear' : ∀ x ∈ Set.Ioc (0:ℝ) 1, ‖P.f_modif x‖ ≤ C0 * x^2 := by
    intro x hx
    rw [Set.mem_Ioc] at hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, f_modif_one, norm_zero]
      positivity
    · exact hnear x ⟨hx.1, h⟩
  have hInt_lhs : IntegrableOn (fun x : ℝ => x ^ (u.re - 1) * ‖P.f_modif x‖) (Set.Ioc 0 1) :=
    (integrableOn_mellin_norm u).mono_set Set.Ioc_subset_Ioi_self
  have hInt_rhs : IntegrableOn (fun x : ℝ => C0 * x ^ (u.re + 1)) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1:ℝ) < u.re + 1)).const_mul C0
  have hle : (∫ x : ℝ in Set.Ioc 0 1, x ^ (u.re - 1) * ‖P.f_modif x‖)
      ≤ ∫ x : ℝ in Set.Ioc 0 1, C0 * x ^ (u.re + 1) := by
    apply setIntegral_mono_on hInt_lhs hInt_rhs measurableSet_Ioc
    intro x hx
    rw [Set.mem_Ioc] at hx
    have hxpos : 0 < x := hx.1
    have h1 : x ^ (u.re - 1) * ‖P.f_modif x‖ ≤ x ^ (u.re - 1) * (C0 * x^2) :=
      mul_le_mul_of_nonneg_left (hnear' x hx) (Real.rpow_nonneg hxpos.le _)
    have h2 : x ^ (u.re - 1) * (C0 * x^2) = C0 * x ^ (u.re + 1) := by
      have hx2 : x^2 = x ^ (2:ℝ) := (Real.rpow_two x).symm
      have hpow : x ^ (u.re - 1) * x ^ (2:ℝ) = x ^ (u.re + 1) := by
        rw [← Real.rpow_add hxpos (u.re - 1) 2]
        congr 1
        ring
      calc x ^ (u.re - 1) * (C0 * x^2) = C0 * (x ^ (u.re - 1) * x ^ (2:ℝ)) := by
            rw [hx2]; ring
        _ = C0 * x ^ (u.re + 1) := by rw [hpow]
    linarith
  have hval : (∫ x : ℝ in Set.Ioc 0 1, C0 * x ^ (u.re + 1)) = C0 * (1 / (u.re + 2)) := by
    rw [integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    rw [integral_rpow (Or.inl (by linarith))]
    have h1 : (u.re + 1) + 1 = u.re + 2 := by ring
    rw [h1, Real.one_rpow, Real.zero_rpow (by linarith : u.re + 2 ≠ 0)]
    ring
  have h1le : 1 / (u.re + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have := mul_le_mul_of_nonneg_left h1le hC0
  rw [mul_one] at this
  linarith

lemma mellin_bound_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℂ, 0 ≤ u.re →
      ‖mellin P.f_modif u‖ ≤ Real.exp (K * (u.re + 2) * Real.log (u.re + 2)) := by
  obtain ⟨C0, hC0pos, hC0⟩ := f_modif_near_zero_bound
  obtain ⟨C1, hC1pos, p, hppos, hC1⟩ := f_modif_atTop_bound
  obtain ⟨KJ, hKJpos, hJ⟩ := integral_Ioi_exp_mul_bound hppos
  set K : ℝ := KJ + |Real.log C1| + |Real.log C0| + 3 with hKdef
  have hKpos : 0 < K := by
    rw [hKdef]; linarith [hKJpos, abs_nonneg (Real.log C1), abs_nonneg (Real.log C0)]
  refine ⟨K + 1, by linarith, ?_⟩
  intro u hu
  set σ : ℝ := u.re with hσdef
  set x : ℝ := (σ + 2) * Real.log (σ + 2) with hxdef
  have hx1 : 1 ≤ x := by
    rw [hxdef]
    have h2 : (2:ℝ) ≤ σ + 2 := by linarith
    have hl : Real.log 2 ≤ Real.log (σ + 2) := Real.log_le_log (by norm_num) h2
    have hlog2 : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Real.log_two_gt_d9]
  have hxnn : 0 ≤ x := by linarith
  -- split
  have hInt_lhs := integrableOn_mellin_norm u
  have hsplit : (∫ y : ℝ in Set.Ioi 0, y ^ (σ - 1) * ‖P.f_modif y‖)
      = (∫ y : ℝ in Set.Ioc 0 1, y ^ (σ - 1) * ‖P.f_modif y‖)
        + (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
    rw [setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hInt_lhs.mono_set Set.Ioc_subset_Ioi_self)
      (hInt_lhs.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hpart1 : (∫ y : ℝ in Set.Ioc 0 1, y ^ (σ - 1) * ‖P.f_modif y‖) ≤ C0 :=
    integral_Ioc_one_bound hC0pos.le hC0 u (by rw [← hσdef]; exact hu)
  have hpart2 : (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖)
      ≤ C1 * Real.exp (KJ * x) := by
    have hle : (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖)
        ≤ ∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * (C1 * Real.exp (-p * y)) := by
      apply setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
      · exact hInt_lhs.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      · have h0 : IntegrableOn (fun y : ℝ => y ^ (σ - 1) * Real.exp (-p * y)) (Set.Ioi 1) :=
          integrableOn_rpow_mul_exp_neg_mul_Ioi_one' hu hppos
        have h1 : IntegrableOn (fun y : ℝ => C1 * (y ^ (σ - 1) * Real.exp (-p * y))) (Set.Ioi 1) :=
          h0.const_mul C1
        have h2 := h1.congr_fun (s := Set.Ioi 1) (g := fun y : ℝ => y ^ (σ - 1) * (C1 * Real.exp (-p * y)))
          (fun y hy => by ring) measurableSet_Ioi
        exact h2
      · intro y hy
        rw [Set.mem_Ioi] at hy
        have := mul_le_mul_of_nonneg_left (hC1 y (le_of_lt hy)) (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ y) (σ - 1))
        linarith
    have hval : (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * (C1 * Real.exp (-p * y)))
        = C1 * ∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * Real.exp (-p * y) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      ring
    have hJ' := hJ σ hu
    have hJx : Real.exp (KJ * (σ + 2) * Real.log (σ + 2)) = Real.exp (KJ * x) := by
      rw [hxdef]; ring_nf
    rw [hJx] at hJ'
    calc (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖)
        ≤ ∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * (C1 * Real.exp (-p * y)) := hle
      _ = C1 * ∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * Real.exp (-p * y) := hval
      _ ≤ C1 * Real.exp (KJ * x) := mul_le_mul_of_nonneg_left hJ' hC1pos.le
  -- bound sum by exp
  have hC1le : C1 ≤ Real.exp (|Real.log C1| * x) := by
    calc C1 = Real.exp (Real.log C1) := (Real.exp_log hC1pos).symm
      _ ≤ Real.exp (|Real.log C1| * x) := by
          apply Real.exp_le_exp.mpr
          calc Real.log C1 ≤ |Real.log C1| := le_abs_self _
            _ = |Real.log C1| * 1 := (mul_one _).symm
            _ ≤ |Real.log C1| * x := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
  have hC0le : C0 ≤ Real.exp (|Real.log C0| * x) := by
    calc C0 = Real.exp (Real.log C0) := (Real.exp_log hC0pos).symm
      _ ≤ Real.exp (|Real.log C0| * x) := by
          apply Real.exp_le_exp.mpr
          calc Real.log C0 ≤ |Real.log C0| := le_abs_self _
            _ = |Real.log C0| * 1 := (mul_one _).symm
            _ ≤ |Real.log C0| * x := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
  have hC1exp : C1 * Real.exp (KJ * x) ≤ Real.exp (K * x) := by
    calc C1 * Real.exp (KJ * x)
        ≤ Real.exp (|Real.log C1| * x) * Real.exp (KJ * x) :=
            mul_le_mul_of_nonneg_right hC1le (Real.exp_pos _).le
      _ = Real.exp (|Real.log C1| * x + KJ * x) := by rw [← Real.exp_add]
      _ ≤ Real.exp (K * x) := by
            apply Real.exp_le_exp.mpr
            have : |Real.log C1| + KJ ≤ K := by
              rw [hKdef]; linarith [abs_nonneg (Real.log C0)]
            nlinarith [hxnn]
  have hC0exp : C0 ≤ Real.exp (K * x) := by
    refine le_trans hC0le ?_
    apply Real.exp_le_exp.mpr
    have h1 : |Real.log C0| ≤ K := by rw [hKdef]; linarith [hKJpos, abs_nonneg (Real.log C1)]
    have := mul_le_mul_of_nonneg_right h1 hxnn
    linarith
  have hsum : (∫ y : ℝ in Set.Ioc 0 1, y ^ (σ - 1) * ‖P.f_modif y‖)
      + (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖) ≤ 2 * Real.exp (K * x) := by
    linarith [hpart1, hpart2, hC0exp, hC1exp]
  have h2le : 2 * Real.exp (K * x) ≤ Real.exp (K * x) * Real.exp x := by
    have : (2:ℝ) ≤ Real.exp x := by
      calc (2:ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        _ ≤ Real.exp x := Real.exp_le_exp.mpr hx1
    nlinarith [Real.exp_pos (K * x)]
  have hfinal : (∫ y : ℝ in Set.Ioc 0 1, y ^ (σ - 1) * ‖P.f_modif y‖)
      + (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖) ≤ Real.exp (K * x) * Real.exp x :=
    le_trans hsum h2le
  have hgoal : Real.exp (K * x) * Real.exp x = Real.exp ((K + 1) * (σ + 2) * Real.log (σ + 2)) := by
    rw [← Real.exp_add, hxdef]
    congr 1
    ring
  calc ‖mellin P.f_modif u‖
      ≤ ∫ y : ℝ in Set.Ioi 0, y ^ (σ - 1) * ‖P.f_modif y‖ := norm_mellin_le_integral u
    _ = (∫ y : ℝ in Set.Ioc 0 1, y ^ (σ - 1) * ‖P.f_modif y‖)
        + (∫ y : ℝ in Set.Ioi 1, y ^ (σ - 1) * ‖P.f_modif y‖) := hsplit
    _ ≤ Real.exp ((K + 1) * (σ + 2) * Real.log (σ + 2)) := by
          rw [← hgoal]; exact hfinal

end ZC
