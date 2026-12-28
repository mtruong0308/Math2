import Mathlib
import AuxBounds
import IntegralBounds

open Real MeasureTheory Filter Complex
open scoped Topology

open Classical

namespace XiGrowthAux

lemma P_Lambda0_eq_mellin (w : ℂ) : P.Λ₀ w = mellin P.f_modif w := rfl

lemma P_f_modif_top_isBigO :
    ∃ p > 0, P.f_modif =O[atTop] fun t : ℝ => Real.exp (-p * t) := by
  obtain ⟨C, hCpos, p, hp, hbound⟩ := exists_f_modif_top_bound
  refine ⟨p, hp, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h := hbound x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact h

lemma P_f_modif_bot_isBigO :
    P.f_modif =O[𝓝[>] (0:ℝ)] fun t : ℝ => t ^ (-(-1 : ℝ)) := by
  obtain ⟨C, hCpos, hbound⟩ := exists_f_modif_bot_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)] with x hx hx1
  have hx0 : 0 < x := hx
  have h := hbound x hx0 hx1
  have hxnorm : ‖x ^ (-(-1:ℝ))‖ = x := by
    rw [show (-(-1:ℝ)) = 1 by norm_num, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hx0]
  rw [hxnorm]
  exact h

lemma P_mellinConvergent {w : ℂ} (hw : -1 < w.re) : MellinConvergent P.f_modif w := by
  obtain ⟨p, hp, htop⟩ := P_f_modif_top_isBigO
  exact mellinConvergent_of_isBigO_rpow_exp (a := p) hp P.hf_modif_int htop P_f_modif_bot_isBigO
    (by simpa using hw)

lemma P_Lambda0_bound_aux {w : ℂ} (hw : 0 ≤ w.re)
    {Ctop p Cbot Ct : ℝ} (hCtop : 0 < Ctop) (hp : 0 < p)
    (htop : ∀ x : ℝ, 1 ≤ x → ‖P.f_modif x‖ ≤ Ctop * Real.exp (-p * x))
    (hCbot : 0 < Cbot) (hbot : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖P.f_modif x‖ ≤ Cbot * x)
    (hCt : 0 < Ct)
    (hInt_top : ∀ ρ : ℝ, 0 ≤ ρ →
      ∫ t : ℝ in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) ≤
        Ct * Real.exp (Ct * ρ * Real.log (ρ + 2))) :
    ‖P.Λ₀ w‖ ≤ Cbot + Ctop * Ct * Real.exp (Ct * w.re * Real.log (w.re + 2)) := by
  set ρ : ℝ := w.re with hρdef
  set F : ℝ → ℂ := fun t => (t : ℂ) ^ (w - 1) • P.f_modif t with hFdef
  have hInt : IntegrableOn F (Set.Ioi 0) := by
    apply P_mellinConvergent
    rw [hρdef] at hw
    linarith
  have hIntn : IntegrableOn (fun t => ‖F t‖) (Set.Ioi 0) := hInt.norm
  have hIntn1 : IntegrableOn (fun t => ‖F t‖) (Set.Ioi 1) :=
    hIntn.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hIntnb : IntegrableOn (fun t => ‖F t‖) (Set.Ioc 0 1) :=
    hIntn.mono_set Set.Ioc_subset_Ioi_self
  have hnorm_le : ‖P.Λ₀ w‖ ≤ ∫ t in Set.Ioi 0, ‖F t‖ := by
    rw [P_Lambda0_eq_mellin]
    exact norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi 0)) F
  have hsplit : ∫ t in Set.Ioi 0, ‖F t‖ =
      (∫ t in Set.Ioc 0 1, ‖F t‖) + ∫ t in Set.Ioi 1, ‖F t‖ := by
    have h := intervalIntegral.integral_interval_add_Ioi (f := fun t => ‖F t‖)
      (a := (0:ℝ)) (b := 1) hIntn hIntn1
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    rw [← h]
  have hnormF : ∀ t : ℝ, 0 < t → ‖F t‖ = t ^ (ρ - 1) * ‖P.f_modif t‖ := by
    intro t ht
    simp only [F, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have hre : (w - 1).re = ρ - 1 := by simp [hρdef]
    rw [hre]
  have hbot_bound : ∫ t in Set.Ioc 0 1, ‖F t‖ ≤ Cbot := by
    have hconst : IntegrableOn (fun _ : ℝ => Cbot) (Set.Ioc 0 1) := integrableOn_const (by simp)
    have hmono := setIntegral_mono_on hIntnb hconst measurableSet_Ioc
      (fun t ht => by
        have ht0 : 0 < t := ht.1
        have ht1 : t ≤ 1 := ht.2
        rw [hnormF t ht0]
        have hfb := hbot t ht0 ht1
        have hpow_le : t ^ (ρ - 1) * ‖P.f_modif t‖ ≤ t ^ (ρ - 1) * (Cbot * t) :=
          mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg ht0.le _)
        have h1 : t ^ (ρ - 1) * (Cbot * t) = Cbot * t ^ ρ := by
          have hrw : t ^ (ρ - 1) * t = t ^ ρ := by
            rw [← Real.rpow_add_one ht0.ne']
            congr 1
            ring
          calc t ^ (ρ - 1) * (Cbot * t) = Cbot * (t ^ (ρ - 1) * t) := by ring
            _ = Cbot * t ^ ρ := by rw [hrw]
        have htρ_le : t ^ ρ ≤ 1 := Real.rpow_le_one ht0.le ht1 hw
        calc t ^ (ρ - 1) * ‖P.f_modif t‖ ≤ t ^ (ρ - 1) * (Cbot * t) := hpow_le
          _ = Cbot * t ^ ρ := h1
          _ ≤ Cbot * 1 := by gcongr
          _ = Cbot := mul_one Cbot)
    calc ∫ t in Set.Ioc 0 1, ‖F t‖ ≤ ∫ t in Set.Ioc 0 1, Cbot := hmono
      _ = Cbot := by
          rw [setIntegral_const]
          simp
  have htop_fun : ∀ t ∈ Set.Ioi (1:ℝ),
      ‖F t‖ ≤ Ctop * (t ^ (ρ - 1) * Real.exp (-p * t)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [hnormF t ht0]
    have hb := htop t (le_of_lt ht)
    calc t ^ (ρ - 1) * ‖P.f_modif t‖ ≤ t ^ (ρ - 1) * (Ctop * Real.exp (-p * t)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht0.le _)
      _ = Ctop * (t ^ (ρ - 1) * Real.exp (-p * t)) := by ring
  have htop_bound : ∫ t in Set.Ioi 1, ‖F t‖ ≤ Ctop * Ct * Real.exp (Ct * ρ * Real.log (ρ + 2)) := by
    have hint_r : IntegrableOn (fun t : ℝ => Ctop * (t ^ (ρ - 1) * Real.exp (-p * t))) (Set.Ioi 1) :=
      (integrableOn_rpow_mul_exp_neg_of_nonneg hp hw).const_mul Ctop
    have h1 : ∫ t in Set.Ioi 1, ‖F t‖ ≤
        ∫ t in Set.Ioi 1, Ctop * (t ^ (ρ - 1) * Real.exp (-p * t)) :=
      setIntegral_mono_on hIntn1 hint_r measurableSet_Ioi htop_fun
    have h2 : ∫ t in Set.Ioi 1, Ctop * (t ^ (ρ - 1) * Real.exp (-p * t)) =
        Ctop * ∫ t in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) := by
      rw [integral_const_mul]
    have h3 := hInt_top ρ hw
    calc ∫ t in Set.Ioi 1, ‖F t‖
        ≤ ∫ t in Set.Ioi 1, Ctop * (t ^ (ρ - 1) * Real.exp (-p * t)) := h1
      _ = Ctop * ∫ t in Set.Ioi 1, t ^ (ρ - 1) * Real.exp (-p * t) := h2
      _ ≤ Ctop * (Ct * Real.exp (Ct * ρ * Real.log (ρ + 2))) := by gcongr
      _ = Ctop * Ct * Real.exp (Ct * ρ * Real.log (ρ + 2)) := by ring
  calc ‖P.Λ₀ w‖ ≤ ∫ t in Set.Ioi 0, ‖F t‖ := hnorm_le
    _ = (∫ t in Set.Ioc 0 1, ‖F t‖) + ∫ t in Set.Ioi 1, ‖F t‖ := hsplit
    _ ≤ Cbot + Ctop * Ct * Real.exp (Ct * ρ * Real.log (ρ + 2)) :=
        add_le_add hbot_bound htop_bound

theorem exists_Lambda0_bound_re_nonneg :
    ∃ C > 0, ∀ w : ℂ, 0 ≤ w.re →
      ‖P.Λ₀ w‖ ≤ Real.exp (C * (w.re + 2) * Real.log (w.re + 2)) := by
  obtain ⟨Ctop, hCtop, p, hp, htop⟩ := exists_f_modif_top_bound
  obtain ⟨Cbot, hCbot, hbot⟩ := exists_f_modif_bot_bound
  obtain ⟨Ct, hCt, hInt⟩ := integral_Ioi_one_rpow_exp_le (p := p) hp
  set K : ℝ := Cbot + Ctop * Ct + 1 with hK
  have hKpos : 0 < K := by positivity
  have hKge : Cbot + Ctop * Ct ≤ K := by rw [hK]; linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := max Ct (max ((|Real.log K| + 1) / (2 * Real.log 2)) 0) + 1 with hC
  have hCpos : 0 < C := by positivity
  have hCtle : Ct ≤ C := by
    have h1 : Ct ≤ max Ct (max ((|Real.log K| + 1) / (2 * Real.log 2)) 0) := le_max_left _ _
    rw [hC]; linarith
  have hClog : |Real.log K| + 1 ≤ C * (2 * Real.log 2) := by
    have h1 : (|Real.log K| + 1) / (2 * Real.log 2) ≤
        max Ct (max ((|Real.log K| + 1) / (2 * Real.log 2)) 0) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : (|Real.log K| + 1) / (2 * Real.log 2) ≤ C := by rw [hC]; linarith
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log 2)).mp h2
  have hKle : K ≤ Real.exp (C * (2 * Real.log 2)) := by
    rw [← Real.exp_log hKpos]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log K ≤ |Real.log K| := le_abs_self _
    linarith
  refine ⟨C, hCpos, fun w hw => ?_⟩
  have haux := P_Lambda0_bound_aux (w := w) hw hCtop hp htop hCbot hbot hCt hInt
  set E : ℝ := Real.exp (Ct * w.re * Real.log (w.re + 2)) with hE
  have hE1 : 1 ≤ E := by
    apply Real.one_le_exp
    have hlog : 0 ≤ Real.log (w.re + 2) := Real.log_nonneg (by linarith)
    positivity
  have hstep1 : Cbot + Ctop * Ct * E ≤ K * E := by
    calc Cbot + Ctop * Ct * E ≤ Cbot * E + Ctop * Ct * E := by
          have : Cbot ≤ Cbot * E := le_mul_of_one_le_right hCbot.le hE1
          linarith
      _ = (Cbot + Ctop * Ct) * E := by ring
      _ ≤ K * E := by gcongr
  have hKexp : K ≤ Real.exp (C * (2 * Real.log (w.re + 2))) := by
    have hlog2 : Real.log 2 ≤ Real.log (w.re + 2) := by
      apply Real.log_le_log zero_lt_two
      linarith
    calc K ≤ Real.exp (C * (2 * Real.log 2)) := hKle
      _ ≤ Real.exp (C * (2 * Real.log (w.re + 2))) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hlog2 hCpos.le
          linarith
  calc ‖P.Λ₀ w‖ ≤ Cbot + Ctop * Ct * E := haux
    _ ≤ K * E := hstep1
    _ ≤ Real.exp (C * (2 * Real.log (w.re + 2))) * E := by gcongr
    _ = Real.exp (C * (2 * Real.log (w.re + 2)) + Ct * w.re * Real.log (w.re + 2)) := by
        rw [hE, ← Real.exp_add]
    _ ≤ Real.exp (C * (w.re + 2) * Real.log (w.re + 2)) := by
        apply Real.exp_le_exp.mpr
        have hlog : 0 ≤ Real.log (w.re + 2) := Real.log_nonneg (by linarith)
        have h1 : Ct * w.re * Real.log (w.re + 2) ≤ C * w.re * Real.log (w.re + 2) := by
          gcongr
        have h2 : C * (w.re + 2) * Real.log (w.re + 2) =
            C * (2 * Real.log (w.re + 2)) + C * w.re * Real.log (w.re + 2) := by ring
        linarith

theorem exists_Lambda0_bound :
    ∃ C > 0, ∀ w : ℂ,
      ‖P.Λ₀ w‖ ≤ Real.exp (C * (|w.re| + 3) * Real.log (|w.re| + 3)) := by
  obtain ⟨C, hCpos, hbound⟩ := exists_Lambda0_bound_re_nonneg
  refine ⟨C + 1, by positivity, fun w => ?_⟩
  have hlogpos : 0 ≤ Real.log (|w.re| + 3) := Real.log_nonneg (by
    have := abs_nonneg w.re; linarith)
  rcases le_or_gt 0 w.re with hw | hw
  · have h := hbound w hw
    have hle : w.re + 2 ≤ |w.re| + 3 := by
      have := le_abs_self w.re; linarith
    have hlog_le : Real.log (w.re + 2) ≤ Real.log (|w.re| + 3) := by
      apply Real.log_le_log (by linarith); linarith
    have hprod : (w.re + 2) * Real.log (w.re + 2) ≤
        (|w.re| + 3) * Real.log (|w.re| + 3) := by
      apply mul_le_mul hle hlog_le (Real.log_nonneg (by linarith)) (by positivity)
    have h1 : C * (w.re + 2) * Real.log (w.re + 2) ≤
        (C + 1) * (|w.re| + 3) * Real.log (|w.re| + 3) := by
      calc C * (w.re + 2) * Real.log (w.re + 2)
          = C * ((w.re + 2) * Real.log (w.re + 2)) := by ring
        _ ≤ C * ((|w.re| + 3) * Real.log (|w.re| + 3)) := by gcongr
        _ ≤ (C + 1) * ((|w.re| + 3) * Real.log (|w.re| + 3)) := by
            apply mul_le_mul_of_nonneg_right (by linarith)
            exact mul_nonneg (by positivity) hlogpos
        _ = (C + 1) * (|w.re| + 3) * Real.log (|w.re| + 3) := by ring
    exact h.trans (Real.exp_le_exp.mpr h1)
  · have hw' : 0 ≤ (1 / 2 - w).re := by simp; linarith
    have h := hbound (1 / 2 - w) hw'
    have heq : P.Λ₀ w = P.Λ₀ (1 / 2 - w) := by
      have hfe := P.functional_equation₀ w
      rw [P_k, P_eps, P_symm] at hfe
      simpa using hfe.symm
    rw [heq]
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hre : (1 / 2 - w).re = 1 / 2 - w.re := by simp
    rw [hre]
    have hle : 1 / 2 - w.re + 2 ≤ |w.re| + 3 := by
      have := neg_le_abs w.re; linarith
    have hlog_le : Real.log (1 / 2 - w.re + 2) ≤ Real.log (|w.re| + 3) := by
      apply Real.log_le_log (by linarith); linarith
    have hprod : (1 / 2 - w.re + 2) * Real.log (1 / 2 - w.re + 2) ≤
        (|w.re| + 3) * Real.log (|w.re| + 3) := by
      apply mul_le_mul hle hlog_le (Real.log_nonneg (by linarith)) (by positivity)
    calc C * (1 / 2 - w.re + 2) * Real.log (1 / 2 - w.re + 2)
        = C * ((1 / 2 - w.re + 2) * Real.log (1 / 2 - w.re + 2)) := by ring
      _ ≤ C * ((|w.re| + 3) * Real.log (|w.re| + 3)) := by gcongr
      _ ≤ (C + 1) * ((|w.re| + 3) * Real.log (|w.re| + 3)) := by
          apply mul_le_mul_of_nonneg_right (by linarith)
          exact mul_nonneg (by positivity) hlogpos
      _ = (C + 1) * (|w.re| + 3) * Real.log (|w.re| + 3) := by ring
