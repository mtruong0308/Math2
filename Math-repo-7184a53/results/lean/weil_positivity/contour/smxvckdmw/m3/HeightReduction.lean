import CorrectedReduction
import FinalAssembly

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilHeight

open WeilEF WeilContour WeilCritLineRe

/-! ## 0. Exceptional heights -/

/-- A real height `T` is exceptional if some nontrivial zero has `|Im ρ| = T`. -/
def ExceptionalHeight (T : ℝ) : Prop :=
  ∃ ρ : ℂ, WeilEF.NontrivialZero ρ ∧ |ρ.im| = T

lemma exists_good_height_near (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : ℝ, |T' - T| < ε ∧ ¬ ExceptionalHeight T' := by
  set B : ℝ := |T| + ε + 3
  let S : Finset ℝ := (WeilEF.zeroSet B).image (fun ρ : ℂ => |ρ.im|)
  have hinf : Set.Infinite (Set.Ioo (T - ε) (T + ε)) := Set.Ioo_infinite (by linarith : T - ε < T + ε)
  obtain ⟨T', hT'mem, hT'notin⟩ := hinf.exists_notMem_finset S
  have hT'le : |T'| ≤ |T| + ε := by
    have h1 : |T'| = |T + (T' - T)| := by ring_nf
    rw [h1]
    have h2 : |T' - T| < ε := by
      rw [abs_lt]
      constructor <;> linarith [hT'mem.1, hT'mem.2]
    calc |T + (T' - T)| ≤ |T| + |T' - T| := abs_add_le _ _
      _ ≤ |T| + ε := by linarith
  refine ⟨T', ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hT'mem.1, hT'mem.2]
  · intro hEx
    obtain ⟨ρ, hρ, him⟩ := hEx
    apply hT'notin
    rw [Finset.mem_image]
    refine ⟨ρ, ?_, him⟩
    rw [WeilEF.mem_zeroSet]
    refine ⟨?_, hρ⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre1 : |ρ.re| ≤ 1 := by
      have h1 := NontrivialZero.re_lt_one hρ
      have h0 := NontrivialZero.re_pos hρ
      rw [abs_le]; constructor <;> linarith
    have h2 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
      calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |ρ.re| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
    have h3 : |ρ.re| + |ρ.im| ≤ 1 + |T'| := by
      have hT'nn : 0 ≤ T' := by rw [← him]; exact abs_nonneg _
      rw [him, abs_of_nonneg hT'nn]; linarith [hre1]
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := h2
      _ ≤ 1 + |T'| := h3
      _ ≤ 1 + (|T| + ε) := by linarith
      _ ≤ B := by dsimp [B]; linarith

/-! ## 1. Continuity in the height variable -/

lemma norm_integral_symm_sub_le_complex {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ t, ‖f t‖ ≤ M) (T T' : ℝ) :
    ‖(∫ t in (-T)..T, f t) - (∫ t in (-T')..T', f t)‖ ≤ 2 * M * |T - T'| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hstep : ∀ T T' : ℝ, T ≤ T' →
      ‖(∫ t in (-T)..T, f t) - (∫ t in (-T')..T', f t)‖ ≤ 2 * M * |T - T'| := by
    intro T T' h
    have h1 : (∫ t in (-T')..T', f t) = (∫ t in (-T')..(-T), f t) + ∫ t in (-T)..T', f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have h2 : (∫ t in (-T)..T', f t) = (∫ t in (-T)..T, f t) + ∫ t in T..T', f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have h3 : (∫ t in (-T)..T, f t) - (∫ t in (-T')..T', f t)
        = -((∫ t in (-T')..(-T), f t) + ∫ t in T..T', f t) := by
      rw [h1, h2]; ring
    rw [h3, norm_neg]
    have b1 : ‖∫ t in (-T')..(-T), f t‖ ≤ M * |(-T) - (-T')| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hM x)
    have b2 : ‖∫ t in T..T', f t‖ ≤ M * |T' - T| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hM x)
    have habs : |(-T) - (-T')| = |T - T'| := by
      rw [show (-T) - (-T') = -(T - T') by ring, abs_neg]
    have habs2 : |T' - T| = |T - T'| := abs_sub_comm T' T
    rw [habs] at b1
    rw [habs2] at b2
    calc ‖(∫ t in (-T')..(-T), f t) + ∫ t in T..T', f t‖
        ≤ ‖∫ t in (-T')..(-T), f t‖ + ‖∫ t in T..T', f t‖ := norm_add_le _ _
      _ ≤ M * |T - T'| + M * |T - T'| := by linarith [b1, b2]
      _ = 2 * M * |T - T'| := by ring
  rcases le_total T T' with h | h
  · exact hstep T T' h
  · rw [norm_sub_rev]
    simpa [abs_sub_comm] using hstep T' T h

lemma norm_integral_symm_sub_le_real {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (T T' : ℝ) :
    |(∫ t in (-T)..T, f t) - (∫ t in (-T')..T', f t)| ≤ 2 * M * |T - T'| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hstep : ∀ T T' : ℝ, T ≤ T' →
      |(∫ t in (-T)..T, f t) - (∫ t in (-T')..T', f t)| ≤ 2 * M * |T - T'| := by
    intro T T' h
    have h1 : (∫ t in (-T')..T', f t) = (∫ t in (-T')..(-T), f t) + ∫ t in (-T)..T', f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have h2 : (∫ t in (-T)..T', f t) = (∫ t in (-T)..T, f t) + ∫ t in T..T', f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have h3 : (∫ t in (-T)..T, f t) - (∫ t in (-T')..T', f t)
        = -((∫ t in (-T')..(-T), f t) + ∫ t in T..T', f t) := by
      rw [h1, h2]; ring
    rw [h3, abs_neg, abs_le]
    have b1 : |∫ t in (-T')..(-T), f t| ≤ M * |(-T) - (-T')| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := -T') (b := -T)
          (C := M) (fun x _ => by rw [Real.norm_eq_abs]; exact hM x))
    have b2 : |∫ t in T..T', f t| ≤ M * |T' - T| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := T) (b := T')
          (C := M) (fun x _ => by rw [Real.norm_eq_abs]; exact hM x))
    have habs : |(-T) - (-T')| = |T - T'| := by
      rw [show (-T) - (-T') = -(T - T') by ring, abs_neg]
    have habs2 : |T' - T| = |T - T'| := abs_sub_comm T' T
    rw [habs] at b1
    rw [habs2] at b2
    have hb1 := abs_le.mp b1
    have hb2 := abs_le.mp b2
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  rcases le_total T T' with h | h
  · exact hstep T T' h
  · rw [abs_sub_comm]
    simpa [abs_sub_comm] using hstep T' T h

lemma continuous_intervalIntegral_symm_complex {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun T : ℝ => ∫ t in (-T)..T, f t) := by
  have h1 : Continuous (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hneg : Continuous (fun t : ℝ => f (-t)) := hf.comp continuous_neg
  have h2 : Continuous (fun T : ℝ => ∫ t in (0 : ℝ)..T, f (-t)) :=
    intervalIntegral.continuous_primitive (fun a b => hneg.intervalIntegrable a b) 0
  have heq : (fun T : ℝ => ∫ t in (-T)..T, f t) =
      fun T : ℝ => (∫ t in (0 : ℝ)..T, f t) + ∫ t in (0 : ℝ)..T, f (-t) := by
    funext T
    rw [intervalIntegral.integral_comp_neg, add_comm]
    simp only [neg_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-T) 0)
      (hf.intervalIntegrable 0 T)).symm
  rw [heq]
  exact h1.add h2

lemma continuous_intervalIntegral_symm_real {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun T : ℝ => ∫ t in (-T)..T, f t) := by
  have h := continuous_intervalIntegral_symm_complex
    (f := fun t : ℝ => (f t : ℂ)) (Complex.continuous_ofReal.comp hf)
  refine (Complex.continuous_re.comp h).congr (fun T => ?_)
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_ofReal]
  simp
/-- Continuity of `-ζ'/ζ` on a vertical line `Re s = c > 1`. -/
lemma continuous_neg_logDeriv_vertical {c : ℝ} (hc : 1 < c) :
    Continuous (fun t : ℝ => -logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) := by
  have hsumΛc : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hcont : Continuous (fun t : ℝ =>
      ∑' n : ℕ, LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((c : ℂ) + Complex.I * (t : ℂ)) n) := by
    refine continuous_tsum (fun n => ?_) hsumΛc.norm (fun n t => ?_)
    · exact WeilMP.continuous_term_add_I_mul (c : ℂ) n
    · rw [WeilMP.norm_term_add_I_mul]
  refine hcont.congr (fun t => ?_)
  exact (WeilMP.neg_logDeriv_eq_tsum (s := (c : ℂ) + Complex.I * (t : ℂ))
    (by simpa [Complex.add_re] using hc)).symm

lemma continuous_lineIntegralTrunc {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    Continuous (fun T : ℝ => lineIntegralTrunc g c T) := by
  set f : ℝ → ℂ := fun t =>
    (-logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) *
      Phi g ((c : ℂ) + Complex.I * (t : ℂ)) with hfdef
  have hf : Continuous f :=
    (continuous_neg_logDeriv_vertical hc).mul
      ((Phi_differentiable hg).continuous.comp (by fun_prop))
  have hcont : Continuous (fun T : ℝ => ∫ t in (-T)..T, f t) :=
    continuous_intervalIntegral_symm_complex hf
  refine (hcont.const_mul (1 / (2 * (Real.pi : ℂ)))).congr (fun T => ?_)
  simp only [lineIntegralTrunc, f]

/-- The continuous function representing the critical-line integrand. -/
noncomputable def critR (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ u : ℝ, g u * Real.cos (t * u)) *
    (-(1 / 2) * Real.log Real.pi +
      (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re)

lemma continuous_critR {g : ℝ → ℝ} (hg : EvenRealTest g) : Continuous (critR g) := by
  have hΦcrit : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * (t : ℂ)) =
      ((∫ u : ℝ, g u * Real.cos (t * u) : ℝ) : ℂ) := fun t => Phi_critical_line hg t
  have hφ_cont : Continuous (fun t : ℝ => ∫ u : ℝ, g u * Real.cos (t * u)) := by
    have h : Continuous (fun t : ℝ => Phi g (1 / 2 + Complex.I * (t : ℂ))) :=
      (Phi_differentiable hg).continuous.comp (by fun_prop)
    have hre : Continuous (fun t : ℝ => (Phi g (1 / 2 + Complex.I * (t : ℂ))).re) :=
      Complex.continuous_re.comp h
    refine hre.congr (fun t => ?_)
    rw [hΦcrit t]; simp
  refine hφ_cont.mul ?_
  refine continuous_const.add (continuous_const.mul ?_)
  simpa [mul_comm, div_eq_mul_inv] using continuous_re_digamma_line

lemma critLineRePartial_eq_integral {g : ℝ → ℝ} (hg : EvenRealTest g) (T : ℝ) :
    critLineRePartial g T = (1 / (2 * Real.pi)) * ∫ t in (-T)..T, critR g t := by
  have hΦcrit : ∀ t : ℝ, Phi g (1 / 2 + Complex.I * (t : ℂ)) =
      ((∫ u : ℝ, g u * Real.cos (t * u) : ℝ) : ℂ) := fun t => Phi_critical_line hg t
  have hre_eq : (fun t : ℝ =>
      ((-logDeriv riemannZeta (1 / 2 + Complex.I * (t : ℂ))) *
        Phi g (1 / 2 + Complex.I * (t : ℂ))).re) =ᵐ[volume] critR g := by
    filter_upwards [ae_re_neg_logDeriv_zeta_critical_line] with t ht
    rw [Complex.mul_re, hΦcrit t]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [ht]
    simp [critR, mul_comm]
  simp only [critLineRePartial]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hre_eq] with t ht _
  exact ht

lemma continuous_critLineRePartial {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Continuous (fun T : ℝ => critLineRePartial g T) := by
  have hcont : Continuous (fun T : ℝ => ∫ t in (-T)..T, critR g t) :=
    continuous_intervalIntegral_symm_real (continuous_critR hg)
  refine ((hcont.const_mul (1 / (2 * Real.pi))).congr (fun T => ?_))
  exact (critLineRePartial_eq_integral hg T).symm

/-! ## 2. Quantitative increment bounds -/

lemma norm_neg_logDeriv_le {c : ℝ} (hc : 1 < c) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ t : ℝ, ‖-logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))‖ ≤ A := by
  have hsumΛc : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      (c : ℂ) n‖, tsum_nonneg (fun _ => norm_nonneg _), fun t => ?_⟩
  have hsumΛ : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      ((c : ℂ) + Complex.I * (t : ℂ)) := by
    apply ArithmeticFunction.LSeriesSummable_vonMangoldt
    simpa [Complex.add_re] using hc
  rw [WeilMP.neg_logDeriv_eq_tsum (s := (c : ℂ) + Complex.I * (t : ℂ))
    (by simpa [Complex.add_re] using hc)]
  calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((c : ℂ) + Complex.I * (t : ℂ)) n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((c : ℂ) + Complex.I * (t : ℂ)) n‖ := norm_tsum_le_tsum_norm hsumΛ.norm
    _ = ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
        (c : ℂ) n‖ := by
        apply tsum_congr
        intro n
        exact WeilMP.norm_term_add_I_mul c t n

lemma exists_lineIntegralTrunc_lipschitz {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ} (hc : 1 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T T' : ℝ,
      ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤ K * |T - T'| := by
  obtain ⟨A, hAnn, hA⟩ := norm_neg_logDeriv_le hc
  obtain ⟨C, hCnn, hC⟩ := WeilMP.norm_Phi_le_vertical hg (by linarith : 1 / 2 < c)
  refine ⟨A * C / Real.pi, by positivity, fun T T' => ?_⟩
  set f : ℝ → ℂ := fun t =>
    (-logDeriv riemannZeta ((c : ℂ) + Complex.I * (t : ℂ))) *
      Phi g ((c : ℂ) + Complex.I * (t : ℂ)) with hfdef
  have hf : Continuous f :=
    (continuous_neg_logDeriv_vertical hc).mul
      ((Phi_differentiable hg).continuous.comp (by fun_prop))
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ A * C := by
    intro t
    rw [hfdef, norm_mul]
    have h1 := hA t
    have h2 : ‖Phi g ((c : ℂ) + Complex.I * (t : ℂ))‖ ≤ C := by
      have := hC t
      have h3 : C / (1 + t ^ 2) ≤ C := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg t, hCnn]
      linarith
    exact mul_le_mul h1 h2 (norm_nonneg _) hAnn
  have hint := norm_integral_symm_sub_le_complex hf hbound T T'
  have h1 : lineIntegralTrunc g c T - lineIntegralTrunc g c T' =
      (1 / (2 * (Real.pi : ℂ))) * ((∫ t in (-T)..T, f t) - ∫ t in (-T')..T', f t) := by
    simp only [lineIntegralTrunc, f]
    ring
  rw [h1, norm_mul]
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  calc (1 / (2 * Real.pi)) * ‖(∫ t in (-T)..T, f t) - ∫ t in (-T')..T', f t‖
      ≤ (1 / (2 * Real.pi)) * (2 * (A * C) * |T - T'|) := by
        apply mul_le_mul_of_nonneg_left hint (by positivity)
    _ = A * C / Real.pi * |T - T'| := by field_simp

lemma abs_critR_le {g : ℝ → ℝ} (hg : EvenRealTest g) {Cg : ℝ} (_hCgnn : 0 ≤ Cg)
    (hCg : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖Phi g s‖ ≤ Cg / (1 + s.im ^ 2)) :
    ∀ t : ℝ, |critR g t| ≤ 102 * Cg := by
  intro t
  have hΦ : Phi g (1 / 2 + Complex.I * (t : ℂ)) =
      ((∫ u : ℝ, g u * Real.cos (t * u) : ℝ) : ℂ) := Phi_critical_line hg t
  have hφeq : |(∫ u : ℝ, g u * Real.cos (t * u))| = ‖Phi g (1 / 2 + Complex.I * (t : ℂ))‖ := by
    rw [hΦ, Complex.norm_real, Real.norm_eq_abs]
  have hψ := abs_re_digamma_le t
  have hlogpi_le : |Real.log Real.pi| ≤ 3 := by
    have hpos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
    rw [abs_of_pos hpos]
    have h1 := Real.log_le_sub_one_of_pos Real.pi_pos
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
    linarith
  have hlin : |-(1 / 2) * Real.log Real.pi +
      (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| ≤ 102 * (1 + t ^ 2) := by
    have h1 : |-(1 / 2) * Real.log Real.pi| = (1 / 2) * |Real.log Real.pi| := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h2 : |(1 / 2) * (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| =
        (1 / 2) * |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    calc |-(1 / 2) * Real.log Real.pi +
          (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re|
        ≤ |-(1 / 2) * Real.log Real.pi| +
            |(1 / 2) * (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| := abs_add_le _ _
      _ ≤ (3 / 2) + (1 / 2) * (201 * (1 + t ^ 2)) := by
          rw [h1, h2]; nlinarith [hlogpi_le, hψ]
      _ ≤ 102 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  have hΦbound : ‖Phi g (1 / 2 + Complex.I * (t : ℂ))‖ ≤ Cg / (1 + t ^ 2) := by
    have := hCg (1 / 2 + Complex.I * (t : ℂ)) (by simp) (by norm_num)
    simpa using this
  have hstep : |critR g t| ≤ |(∫ u : ℝ, g u * Real.cos (t * u))| * (102 * (1 + t ^ 2)) := by
    simp only [critR, abs_mul]
    exact mul_le_mul_of_nonneg_left hlin (abs_nonneg _)
  calc |critR g t| ≤ |(∫ u : ℝ, g u * Real.cos (t * u))| * (102 * (1 + t ^ 2)) := hstep
    _ = ‖Phi g (1 / 2 + Complex.I * (t : ℂ))‖ * (102 * (1 + t ^ 2)) := by rw [hφeq]
    _ ≤ (Cg / (1 + t ^ 2)) * (102 * (1 + t ^ 2)) := by
        apply mul_le_mul_of_nonneg_right hΦbound (by positivity)
    _ = 102 * Cg := by
        field_simp

lemma exists_critLineRePartial_lipschitz {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T T' : ℝ,
      |critLineRePartial g T - critLineRePartial g T'| ≤ K * |T - T'| := by
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilZeroConv.norm_Phi_le hg
  refine ⟨102 * Cg / Real.pi, by positivity, fun T T' => ?_⟩
  have hcont := continuous_critR hg
  have hbound := abs_critR_le hg hCgnn hCg
  have hint := norm_integral_symm_sub_le_real hcont hbound T T'
  have h1 : critLineRePartial g T - critLineRePartial g T' =
      (1 / (2 * Real.pi)) * ((∫ t in (-T)..T, critR g t) - ∫ t in (-T')..T', critR g t) := by
    rw [critLineRePartial_eq_integral hg T, critLineRePartial_eq_integral hg T']; ring
  rw [h1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc (1 / (2 * Real.pi)) * |(∫ t in (-T)..T, critR g t) - ∫ t in (-T')..T', critR g t|
      ≤ (1 / (2 * Real.pi)) * (2 * (102 * Cg) * |T - T'|) := by
        apply mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 102 * Cg / Real.pi * |T - T'| := by field_simp

/-! ## 3. Increment bounds for the truncated zero sums -/

lemma norm_zeroWeight_le (ρ : ℂ) : ‖zeroWeight ρ‖ ≤ 1 := by
  unfold zeroWeight
  split_ifs <;> norm_num

lemma norm_zeroMult_eq (ρ : ℂ) :
    ‖zeroMult ρ‖ = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  unfold zeroMult
  rw [Complex.norm_natCast]

lemma stripSet_subset_zeroSet_of_le {T T' : ℝ} (h : T ≤ T') :
    stripSet T ⊆ zeroSet (T' + 2) := by
  intro ρ hρ
  rw [mem_stripSet] at hρ
  rw [WeilEF.mem_zeroSet]
  refine ⟨?_, hρ.2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre1 : |ρ.re| ≤ 1 := by
    have h1 := NontrivialZero.re_lt_one hρ.2
    have h0 := NontrivialZero.re_pos hρ.2
    rw [abs_le]; constructor <;> linarith
  have h2 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
    calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |ρ.re| + |ρ.im| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
  linarith [hρ.1]

lemma zeroSet_mono {T T' : ℝ} (h : T ≤ T') : zeroSet T ⊆ zeroSet T' := by
  intro ρ hρ
  rw [WeilEF.mem_zeroSet] at hρ ⊢
  exact ⟨Metric.closedBall_subset_closedBall h hρ.1, hρ.2⟩

lemma norm_strip_mult_sub_le {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T T' : ℝ, 2 ≤ T → 2 ≤ T' → |T - T'| ≤ 1 →
      ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
        (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ ≤
        K * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) := by
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨Cm, hCmpos, hCm⟩ := multZeroCountingBound_unconditional
  refine ⟨2 * Cg * Cm, by positivity, fun T T' hT hT' hd => ?_⟩
  set S := stripSet T with hS
  set S' := stripSet T' with hS'
  set W : ℂ → ℂ := fun ρ => zeroMult ρ * zeroWeight ρ * Phi g ρ with hW
  -- decomposition into symmetric difference
  have hdecomp : (∑ ρ ∈ S, W ρ) - (∑ ρ ∈ S', W ρ) =
      (∑ ρ ∈ S \ S', W ρ) - (∑ ρ ∈ S' \ S, W ρ) := by
    have h1 : ∑ ρ ∈ S \ S', W ρ = (∑ ρ ∈ S, W ρ) - ∑ ρ ∈ S ∩ S', W ρ := by
      rw [← Finset.sum_sdiff_eq_sub (s₁ := S ∩ S') (s₂ := S) (f := W)
        Finset.inter_subset_left]
      congr 1
      ext ρ
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have h2 : ∑ ρ ∈ S' \ S, W ρ = (∑ ρ ∈ S', W ρ) - ∑ ρ ∈ S ∩ S', W ρ := by
      rw [← Finset.sum_sdiff_eq_sub (s₁ := S ∩ S') (s₂ := S') (f := W)
        Finset.inter_subset_right]
      congr 1
      ext ρ
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [h1, h2]; ring
  rw [hdecomp]
  -- the pointwise estimate on the symmetric difference
  have hmem : ∀ ρ ∈ S \ S' ∪ S' \ S, ρ ∈ zeroSet (T + 3) ∧ T - 1 < |ρ.im| := by
    intro ρ hρ
    simp only [Finset.mem_union, Finset.mem_sdiff] at hρ
    have hTle : |T - T'| ≤ 1 := hd
    have h1 : T - 1 ≤ T' := by
      rw [abs_le] at hTle; linarith [hTle.1]
    have h2 : T' ≤ T + 1 := by
      rw [abs_le] at hTle; linarith [hTle.2]
    rcases hρ with ⟨hρS, hρS'⟩ | ⟨hρS', hρS⟩
    · rw [mem_stripSet] at hρS
      have hmemZ : ρ ∈ zeroSet (T + 3) :=
        zeroSet_mono (by linarith : T + 2 ≤ T + 3)
          (stripSet_subset_zeroSet_of_le (le_refl T) (mem_stripSet.mpr hρS))
      refine ⟨hmemZ, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hρS' (mem_stripSet.mpr ⟨by linarith, hρS.2⟩)
    · rw [mem_stripSet] at hρS'
      have hmemZ : ρ ∈ zeroSet (T + 3) :=
        zeroSet_mono (by linarith : T' + 2 ≤ T + 3)
          (stripSet_subset_zeroSet_of_le (le_refl T') (mem_stripSet.mpr hρS'))
      refine ⟨hmemZ, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hρS (mem_stripSet.mpr ⟨by linarith, hρS'.2⟩)
  have hWbound : ∀ ρ ∈ S \ S' ∪ S' \ S,
      ‖W ρ‖ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
    intro ρ hρ
    obtain ⟨hmemZ, him⟩ := hmem ρ hρ
    have hN : WeilEF.NontrivialZero ρ := (WeilEF.mem_zeroSet.mp hmemZ).2
    have hre0 : 0 ≤ ρ.re := le_of_lt (NontrivialZero.re_pos hN)
    have hre1 : ρ.re ≤ 1 := le_of_lt (NontrivialZero.re_lt_one hN)
    have hPh : ‖Phi g ρ‖ ≤ Cg / (1 + ρ.im ^ 2) := hCg ρ hre0 hre1
    have hT1 : 1 ≤ T - 1 := by linarith
    have himsq : (T - 1) ^ 2 ≤ ρ.im ^ 2 := by
      have h1 : T - 1 ≤ |ρ.im| := le_of_lt him
      nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
    have hPh2 : ‖Phi g ρ‖ ≤ Cg / (1 + (T - 1) ^ 2) := by
      refine le_trans hPh ?_
      apply div_le_div_of_nonneg_left hCgnn (by positivity) ?_
      linarith
    calc ‖W ρ‖ = ‖zeroMult ρ‖ * ‖zeroWeight ρ‖ * ‖Phi g ρ‖ := by
          simp only [W, norm_mul]
      _ ≤ ‖zeroMult ρ‖ * 1 * (Cg / (1 + (T - 1) ^ 2)) := by
          apply mul_le_mul
          · exact mul_le_mul (le_refl _) (norm_zeroWeight_le ρ) (norm_nonneg _) (norm_nonneg _)
          · exact hPh2
          · exact norm_nonneg _
          · positivity
      _ = (analyticOrderNatAt riemannZeta ρ : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          rw [norm_zeroMult_eq]; ring
  -- sum bounds
  have hD1 : ∑ ρ ∈ S \ S', ‖W ρ‖ ≤
      (Cg / (1 + (T - 1) ^ 2)) * (Cm * (T + 3) * Real.log (T + 3)) := by
    have hsub : S \ S' ⊆ zeroSet (T + 3) := fun ρ hρ =>
      (hmem ρ (Finset.mem_union_left _ hρ)).1
    calc ∑ ρ ∈ S \ S', ‖W ρ‖
        ≤ ∑ ρ ∈ S \ S', (analyticOrderNatAt riemannZeta ρ : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          exact hWbound ρ (Finset.mem_union_left _ hρ)
      _ = (∑ ρ ∈ S \ S', (analyticOrderNatAt riemannZeta ρ : ℝ)) * (Cg / (1 + (T - 1) ^ 2)) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ ρ ∈ zeroSet (T + 3), (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (Cg / (1 + (T - 1) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun ρ _ _ => Nat.cast_nonneg _)
      _ = (Cg / (1 + (T - 1) ^ 2)) * (∑ ρ ∈ zeroSet (T + 3), (analyticOrderNatAt riemannZeta ρ : ℝ)) := by
          ring
      _ ≤ (Cg / (1 + (T - 1) ^ 2)) * (Cm * (T + 3) * Real.log (T + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hCm (T + 3) (by linarith)
          simpa [Nat.cast_sum] using h
  have hD2 : ∑ ρ ∈ S' \ S, ‖W ρ‖ ≤
      (Cg / (1 + (T - 1) ^ 2)) * (Cm * (T + 3) * Real.log (T + 3)) := by
    have hsub : S' \ S ⊆ zeroSet (T + 3) := fun ρ hρ =>
      (hmem ρ (Finset.mem_union_right _ hρ)).1
    calc ∑ ρ ∈ S' \ S, ‖W ρ‖
        ≤ ∑ ρ ∈ S' \ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          exact hWbound ρ (Finset.mem_union_right _ hρ)
      _ = (∑ ρ ∈ S' \ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) * (Cg / (1 + (T - 1) ^ 2)) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ ρ ∈ zeroSet (T + 3), (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (Cg / (1 + (T - 1) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun ρ _ _ => Nat.cast_nonneg _)
      _ = (Cg / (1 + (T - 1) ^ 2)) * (∑ ρ ∈ zeroSet (T + 3), (analyticOrderNatAt riemannZeta ρ : ℝ)) := by
          ring
      _ ≤ (Cg / (1 + (T - 1) ^ 2)) * (Cm * (T + 3) * Real.log (T + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hCm (T + 3) (by linarith)
          simpa [Nat.cast_sum] using h
  calc ‖(∑ ρ ∈ S \ S', W ρ) - (∑ ρ ∈ S' \ S, W ρ)‖
      ≤ ‖∑ ρ ∈ S \ S', W ρ‖ + ‖∑ ρ ∈ S' \ S, W ρ‖ := norm_sub_le _ _
    _ ≤ (∑ ρ ∈ S \ S', ‖W ρ‖) + (∑ ρ ∈ S' \ S, ‖W ρ‖) := by
        gcongr <;> exact norm_sum_le _ _
    _ ≤ (Cg / (1 + (T - 1) ^ 2)) * (Cm * (T + 3) * Real.log (T + 3)) +
        (Cg / (1 + (T - 1) ^ 2)) * (Cm * (T + 3) * Real.log (T + 3)) := add_le_add hD1 hD2
    _ = 2 * Cg * Cm * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) := by ring

lemma norm_strip_sub_le {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T T' : ℝ, 2 ≤ T → 2 ≤ T' → |T - T'| ≤ 1 →
      ‖(∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
        (∑ ρ ∈ stripSet T', zeroWeight ρ * Phi g ρ)‖ ≤
        K * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) := by
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨Cz, hCzpos, hCz⟩ := zeroCountingBound_unconditional
  refine ⟨2 * Cg * Cz, by positivity, fun T T' hT hT' hd => ?_⟩
  set S := stripSet T with hS
  set S' := stripSet T' with hS'
  set W : ℂ → ℂ := fun ρ => zeroWeight ρ * Phi g ρ with hW
  have hdecomp : (∑ ρ ∈ S, W ρ) - (∑ ρ ∈ S', W ρ) =
      (∑ ρ ∈ S \ S', W ρ) - (∑ ρ ∈ S' \ S, W ρ) := by
    have h1 : ∑ ρ ∈ S \ S', W ρ = (∑ ρ ∈ S, W ρ) - ∑ ρ ∈ S ∩ S', W ρ := by
      rw [← Finset.sum_sdiff_eq_sub (s₁ := S ∩ S') (s₂ := S) (f := W)
        Finset.inter_subset_left]
      congr 1
      ext ρ
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have h2 : ∑ ρ ∈ S' \ S, W ρ = (∑ ρ ∈ S', W ρ) - ∑ ρ ∈ S ∩ S', W ρ := by
      rw [← Finset.sum_sdiff_eq_sub (s₁ := S ∩ S') (s₂ := S') (f := W)
        Finset.inter_subset_right]
      congr 1
      ext ρ
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [h1, h2]; ring
  rw [hdecomp]
  have hmem : ∀ ρ ∈ S \ S' ∪ S' \ S, ρ ∈ zeroSet (T + 3) ∧ T - 1 < |ρ.im| := by
    intro ρ hρ
    simp only [Finset.mem_union, Finset.mem_sdiff] at hρ
    have hTle : |T - T'| ≤ 1 := hd
    have h1 : T - 1 ≤ T' := by
      rw [abs_le] at hTle; linarith [hTle.1]
    have h2 : T' ≤ T + 1 := by
      rw [abs_le] at hTle; linarith [hTle.2]
    rcases hρ with ⟨hρS, hρS'⟩ | ⟨hρS', hρS⟩
    · rw [mem_stripSet] at hρS
      have hmemZ : ρ ∈ zeroSet (T + 3) :=
        zeroSet_mono (by linarith : T + 2 ≤ T + 3)
          (stripSet_subset_zeroSet_of_le (le_refl T) (mem_stripSet.mpr hρS))
      refine ⟨hmemZ, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hρS' (mem_stripSet.mpr ⟨by linarith, hρS.2⟩)
    · rw [mem_stripSet] at hρS'
      have hmemZ : ρ ∈ zeroSet (T + 3) :=
        zeroSet_mono (by linarith : T' + 2 ≤ T + 3)
          (stripSet_subset_zeroSet_of_le (le_refl T') (mem_stripSet.mpr hρS'))
      refine ⟨hmemZ, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hρS (mem_stripSet.mpr ⟨by linarith, hρS'.2⟩)
  have hWbound : ∀ ρ ∈ S \ S' ∪ S' \ S, ‖W ρ‖ ≤ Cg / (1 + (T - 1) ^ 2) := by
    intro ρ hρ
    obtain ⟨hmemZ, him⟩ := hmem ρ hρ
    have hN : WeilEF.NontrivialZero ρ := (WeilEF.mem_zeroSet.mp hmemZ).2
    have hre0 : 0 ≤ ρ.re := le_of_lt (NontrivialZero.re_pos hN)
    have hre1 : ρ.re ≤ 1 := le_of_lt (NontrivialZero.re_lt_one hN)
    have hPh : ‖Phi g ρ‖ ≤ Cg / (1 + ρ.im ^ 2) := hCg ρ hre0 hre1
    have hT1 : 1 ≤ T - 1 := by linarith
    have himsq : (T - 1) ^ 2 ≤ ρ.im ^ 2 := by
      have h1 : T - 1 ≤ |ρ.im| := le_of_lt him
      nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
    have hPh2 : ‖Phi g ρ‖ ≤ Cg / (1 + (T - 1) ^ 2) := by
      refine le_trans hPh ?_
      apply div_le_div_of_nonneg_left hCgnn (by positivity) ?_
      linarith
    calc ‖W ρ‖ = ‖zeroWeight ρ‖ * ‖Phi g ρ‖ := by simp only [W, norm_mul]
      _ ≤ 1 * (Cg / (1 + (T - 1) ^ 2)) :=
          mul_le_mul (norm_zeroWeight_le ρ) hPh2 (norm_nonneg _) zero_le_one
      _ = Cg / (1 + (T - 1) ^ 2) := by ring
  have hcard : ((zeroSet (T + 3)).card : ℝ) ≤ Cz * (T + 3) * Real.log (T + 3) :=
    hCz (T + 3) (by linarith)
  have hD1 : ∑ ρ ∈ S \ S', ‖W ρ‖ ≤ (Cg / (1 + (T - 1) ^ 2)) * (Cz * (T + 3) * Real.log (T + 3)) := by
    have hsub : S \ S' ⊆ zeroSet (T + 3) := fun ρ hρ =>
      (hmem ρ (Finset.mem_union_left _ hρ)).1
    calc ∑ ρ ∈ S \ S', ‖W ρ‖
        ≤ ∑ ρ ∈ S \ S', Cg / (1 + (T - 1) ^ 2) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          exact hWbound ρ (Finset.mem_union_left _ hρ)
      _ = ((S \ S').card : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((zeroSet (T + 3)).card : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Cz * (T + 3) * Real.log (T + 3)) * (Cg / (1 + (T - 1) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Cg / (1 + (T - 1) ^ 2)) * (Cz * (T + 3) * Real.log (T + 3)) := by ring
  have hD2 : ∑ ρ ∈ S' \ S, ‖W ρ‖ ≤ (Cg / (1 + (T - 1) ^ 2)) * (Cz * (T + 3) * Real.log (T + 3)) := by
    have hsub : S' \ S ⊆ zeroSet (T + 3) := fun ρ hρ =>
      (hmem ρ (Finset.mem_union_right _ hρ)).1
    calc ∑ ρ ∈ S' \ S, ‖W ρ‖
        ≤ ∑ ρ ∈ S' \ S, Cg / (1 + (T - 1) ^ 2) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          exact hWbound ρ (Finset.mem_union_right _ hρ)
      _ = ((S' \ S).card : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((zeroSet (T + 3)).card : ℝ) * (Cg / (1 + (T - 1) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Cz * (T + 3) * Real.log (T + 3)) * (Cg / (1 + (T - 1) ^ 2)) := by
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Cg / (1 + (T - 1) ^ 2)) * (Cz * (T + 3) * Real.log (T + 3)) := by ring
  calc ‖(∑ ρ ∈ S \ S', W ρ) - (∑ ρ ∈ S' \ S, W ρ)‖
      ≤ ‖∑ ρ ∈ S \ S', W ρ‖ + ‖∑ ρ ∈ S' \ S, W ρ‖ := norm_sub_le _ _
    _ ≤ (∑ ρ ∈ S \ S', ‖W ρ‖) + (∑ ρ ∈ S' \ S, ‖W ρ‖) := by
        gcongr <;> exact norm_sum_le _ _
    _ ≤ (Cg / (1 + (T - 1) ^ 2)) * (Cz * (T + 3) * Real.log (T + 3)) +
        (Cg / (1 + (T - 1) ^ 2)) * (Cz * (T + 3) * Real.log (T + 3)) := add_le_add hD1 hD2
    _ = 2 * Cg * Cz * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) := by ring

/-! ## 4. The generic-height reduction -/

/-- The multiplicity-weighted contour-shift error at height `T`. -/
noncomputable def contourErrMult (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

/-- The distinct-zero-weighted contour-shift error at height `T`. -/
noncomputable def contourErrReal (g : ℝ → ℝ) (c T : ℝ) : ℂ :=
  lineIntegralTrunc g c T
    - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
    - (critLineRePartial g T : ℂ)

lemma tendsto_poly_log_div_quad :
    Tendsto (fun T : ℝ => (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have hshift : Tendsto (fun T : ℝ => T + 3) atTop atTop :=
    Filter.tendsto_atTop_mono (l := atTop) (f := fun T : ℝ => T) (g := fun T : ℝ => T + 3) (fun T => by linarith) tendsto_id
  have hcomp : Tendsto (fun T : ℝ => Real.log (T + 3) / (T + 3) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    hbase.comp hshift
  have hupper : Tendsto (fun T : ℝ => 4 * (Real.log (T + 3) / (T + 3) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul 4
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (7 : ℝ)] with T hT
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
  · filter_upwards [eventually_ge_atTop (7 : ℝ)] with T hT
    have hT3 : (0 : ℝ) < T + 3 := by linarith
    have hlog_nonneg : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    have h1 : T + 3 ≤ 2 * (T - 2) := by linarith
    have h2 : (T - 2) ^ 2 ≤ 1 + (T - 2) ^ 2 := by linarith [sq_nonneg (T - 2)]
    have h3 : (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2) ≤
        (T + 3) * Real.log (T + 3) / (T - 2) ^ 2 := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by nlinarith) h2
    have h4 : (T + 3) * Real.log (T + 3) / (T - 2) ^ 2 ≤
        2 * (T - 2) * Real.log (T + 3) / (T - 2) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hlog_nonneg
    have h5 : 2 * (T - 2) * Real.log (T + 3) / (T - 2) ^ 2 =
        2 * Real.log (T + 3) / (T - 2) := by
      have hne : T - 2 ≠ 0 := by linarith
      field_simp [hne]
    have h6 : 2 * Real.log (T + 3) / (T - 2) ≤ 4 * Real.log (T + 3) / (T + 3) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hlog_nonneg, h1]
    have h8 : 4 * Real.log (T + 3) / (T + 3) ≤
        4 * (Real.log (T + 3) / (T + 3) ^ (1 / 2 : ℝ)) := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left hlog_nonneg (by positivity) ?_
      have hsq : Real.sqrt (T + 3) ≤ T + 3 := by
        have hsq2 := Real.sq_sqrt (le_of_lt hT3)
        have hpos : 0 ≤ Real.sqrt (T + 3) := Real.sqrt_nonneg _
        nlinarith
      rwa [Real.sqrt_eq_rpow] at hsq
    linarith

/-- **Gluing lemma**: if an error function is eventually bounded by `err → 0` away from
exceptional heights, and can be approximated at every large height by a non-exceptional
height within `ε` (in both height and value), then it tends to `0` at `+∞`. -/
lemma tendsto_zero_of_generic_bound {E : ℝ → ℂ} {err : ℝ → ℝ}
    (herr : Tendsto err atTop (𝓝 0))
    (hgen : ∀ᶠ T in atTop, ¬ ExceptionalHeight T → ‖E T‖ ≤ err T)
    (happrox : ∀ δ > 0, ∀ᶠ T in atTop,
      ∃ T' : ℝ, |T' - T| < δ ∧ ¬ ExceptionalHeight T' ∧ ‖E T - E T'‖ < δ) :
    Tendsto E atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at herr
  obtain ⟨N₁, hN₁⟩ := herr (ε / 3) (by positivity)
  have hδpos : 0 < min (ε / 3) 1 := lt_min (by positivity) zero_lt_one
  rw [Filter.eventually_atTop] at hgen
  obtain ⟨N₀, hN₀⟩ := hgen
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (happrox (min (ε / 3) 1) hδpos)
  refine ⟨max N₂ (max N₀ N₁ + 1), fun T hT => ?_⟩
  have hT2 : N₂ ≤ T := le_trans (le_max_left _ _) hT
  have hT02 : max N₀ N₁ + 1 ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨T', hdist, hgood, hdiff⟩ := hN₂ T hT2
  have hdist1 : |T' - T| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hdist2 : |T' - T| < ε / 3 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hT'0 : N₀ ≤ T' := by
    have := abs_lt.mp hdist1
    have h1 : max N₀ N₁ ≤ T - 1 := by linarith
    have h2 : N₀ ≤ max N₀ N₁ := le_max_left _ _
    linarith [this.1, this.2]
  have hT'1 : N₁ ≤ T' := by
    have := abs_lt.mp hdist1
    have h1 : max N₀ N₁ ≤ T - 1 := by linarith
    have h2 : N₁ ≤ max N₀ N₁ := le_max_right _ _
    linarith [this.1, this.2]
  have hdiff2 : ‖E T - E T'‖ < ε / 3 := lt_of_lt_of_le hdiff (min_le_left _ _)
  have herrT' : |err T'| < ε / 3 := by
    have h := hN₁ T' hT'1
    simpa [Real.dist_eq] using h
  have hgenT' : ‖E T'‖ ≤ err T' := hN₀ T' hT'0 hgood
  have htri : ‖E T‖ ≤ ‖E T'‖ + ‖E T - E T'‖ := by
    have := norm_add_le (E T') (E T - E T')
    have hsum : E T' + (E T - E T') = E T := by ring
    rwa [hsum] at this
  rw [dist_zero_right]
  calc ‖E T‖ ≤ ‖E T'‖ + ‖E T - E T'‖ := htri
    _ ≤ err T' + ε / 3 := by linarith [hgenT', hdiff2]
    _ ≤ |err T'| + ε / 3 := by linarith [le_abs_self (err T')]
    _ < ε / 3 + ε / 3 := by linarith [herrT']
    _ < ε := by linarith

/-- Generic convergence at non-exceptional heights gives the full multiplicity-corrected
contour shift `ContourShiftMult`. -/
theorem tendsto_contourErrMult_of_generic {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ}
    (hc : 1 < c) {err : ℝ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hgen : ∀ᶠ T in atTop, ¬ ExceptionalHeight T → ‖contourErrMult g c T‖ ≤ err T) :
    Tendsto (fun T : ℝ => contourErrMult g c T) atTop (𝓝 0) := by
  apply tendsto_zero_of_generic_bound herr hgen
  intro δ hδ
  obtain ⟨KF, hKFnn, hKF⟩ := exists_lineIntegralTrunc_lipschitz hg hc
  obtain ⟨KC, hKCnn, hKC⟩ := exists_critLineRePartial_lipschitz hg
  obtain ⟨KZ, hKZnn, hKZ⟩ := norm_strip_mult_sub_le hg
  set K : ℝ := KF + KC + 1 with hKdef
  have hKpos : 0 < K := by positivity
  have hδ'pos : 0 < min (δ / (2 * K)) 1 := lt_min (by positivity) zero_lt_one
  have hδ'δ : min (δ / (2 * K)) 1 < δ := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_iff₀ (by positivity)]
    have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; linarith
    nlinarith
  have hZlim : Tendsto (fun T : ℝ => KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using tendsto_poly_log_div_quad.const_mul KZ
  have hevZ : ∀ᶠ T : ℝ in atTop,
      KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) < δ / 2 :=
    hZlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
  filter_upwards [hevZ, eventually_ge_atTop (3 : ℝ)] with T hZsmall hT3
  obtain ⟨T', hdist, hgood⟩ := exists_good_height_near T hδ'pos
  refine ⟨T', lt_of_lt_of_le hdist (le_of_lt hδ'δ), hgood, ?_⟩
  have hdist1 : |T' - T| ≤ 1 := le_trans (le_of_lt hdist) (min_le_right _ _)
  have hdist2 : |T' - T| < δ / (2 * K) := lt_of_lt_of_le hdist (min_le_left _ _)
  have hT'2 : 2 ≤ T' := by
    have := abs_le.mp hdist1
    linarith [this.1, this.2]
  have hEeq : contourErrMult g c T - contourErrMult g c T' =
      (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)) := by
    simp only [contourErrMult]; ring
  have hbF : ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤ KF * |T - T'| := hKF T T'
  have hbC : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ ≤ KC * |T - T'| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hKC T T'
  have hbZ : ‖(∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
      (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)‖ ≤
      KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
    have h := hKZ T T' (by linarith) hT'2 (by rwa [abs_sub_comm])
    have hstep : (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) ≤
        (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2) := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
      nlinarith
    have h' : KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) =
        KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2)) := by ring
    rw [h'] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hstep hKZnn)
  have hnorm : ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖ ≤
      KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
        KC * |T - T'| := by
    have h1 := norm_sub_le ((lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ)))
        ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))
    have h2 := norm_add_le (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        ((∑ ρ ∈ stripSet T, zeroMult ρ * zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroMult ρ * zeroWeight ρ * Phi g ρ))
    linarith
  have hmain : ‖contourErrMult g c T - contourErrMult g c T'‖ ≤
      KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
        KC * |T - T'| := by
    rw [hEeq]; exact hnorm
  calc ‖contourErrMult g c T - contourErrMult g c T'‖
      ≤ KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
          KC * |T - T'| := hmain
    _ ≤ K * |T - T'| + δ / 2 := by
        have hKC' : KC * |T - T'| + KF * |T - T'| ≤ K * |T - T'| := by
          rw [hKdef]; nlinarith [abs_nonneg (T - T')]
        linarith [hZsmall]
    _ < K * (δ / (2 * K)) + δ / 2 := by
        have hlt : |T - T'| < δ / (2 * K) := by rwa [abs_sub_comm]
        have : K * |T - T'| < K * (δ / (2 * K)) :=
          mul_lt_mul_of_pos_left hlt hKpos
        linarith
    _ = δ := by
        field_simp
        ring

theorem tendsto_contourErrReal_of_generic {g : ℝ → ℝ} (hg : EvenRealTest g) {c : ℝ}
    (hc : 1 < c) {err : ℝ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hgen : ∀ᶠ T in atTop, ¬ ExceptionalHeight T → ‖contourErrReal g c T‖ ≤ err T) :
    Tendsto (fun T : ℝ => contourErrReal g c T) atTop (𝓝 0) := by
  apply tendsto_zero_of_generic_bound herr hgen
  intro δ hδ
  obtain ⟨KF, hKFnn, hKF⟩ := exists_lineIntegralTrunc_lipschitz hg hc
  obtain ⟨KC, hKCnn, hKC⟩ := exists_critLineRePartial_lipschitz hg
  obtain ⟨KZ, hKZnn, hKZ⟩ := norm_strip_sub_le hg
  set K : ℝ := KF + KC + 1 with hKdef
  have hKpos : 0 < K := by positivity
  have hδ'pos : 0 < min (δ / (2 * K)) 1 := lt_min (by positivity) zero_lt_one
  have hδ'δ : min (δ / (2 * K)) 1 < δ := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_iff₀ (by positivity)]
    have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; linarith
    nlinarith
  have hZlim : Tendsto (fun T : ℝ => KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using tendsto_poly_log_div_quad.const_mul KZ
  have hevZ : ∀ᶠ T : ℝ in atTop,
      KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) < δ / 2 :=
    hZlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
  filter_upwards [hevZ, eventually_ge_atTop (3 : ℝ)] with T hZsmall hT3
  obtain ⟨T', hdist, hgood⟩ := exists_good_height_near T hδ'pos
  refine ⟨T', lt_of_lt_of_le hdist (le_of_lt hδ'δ), hgood, ?_⟩
  have hdist1 : |T' - T| ≤ 1 := le_trans (le_of_lt hdist) (min_le_right _ _)
  have hdist2 : |T' - T| < δ / (2 * K) := lt_of_lt_of_le hdist (min_le_left _ _)
  have hT'2 : 2 ≤ T' := by
    have := abs_le.mp hdist1
    linarith [this.1, this.2]
  have hEeq : contourErrReal g c T - contourErrReal g c T' =
      (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)) := by
    simp only [contourErrReal]; ring
  have hbF : ‖lineIntegralTrunc g c T - lineIntegralTrunc g c T'‖ ≤ KF * |T - T'| := hKF T T'
  have hbC : ‖(critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ)‖ ≤ KC * |T - T'| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hKC T T'
  have hbZ : ‖(∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
      (∑ ρ ∈ stripSet T', zeroWeight ρ * Phi g ρ)‖ ≤
      KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) := by
    have h := hKZ T T' (by linarith) hT'2 (by rwa [abs_sub_comm])
    have hstep : (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) ≤
        (T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2) := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
      nlinarith
    have h' : KZ * (T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2) =
        KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 1) ^ 2)) := by ring
    rw [h'] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hstep hKZnn)
  have hnorm : ‖(lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroWeight ρ * Phi g ρ))
        - ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))‖ ≤
      KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
        KC * |T - T'| := by
    have h1 := norm_sub_le ((lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        + ((∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroWeight ρ * Phi g ρ)))
        ((critLineRePartial g T : ℂ) - (critLineRePartial g T' : ℂ))
    have h2 := norm_add_le (lineIntegralTrunc g c T - lineIntegralTrunc g c T')
        ((∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ) -
            (∑ ρ ∈ stripSet T', zeroWeight ρ * Phi g ρ))
    linarith
  have hmain : ‖contourErrReal g c T - contourErrReal g c T'‖ ≤
      KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
        KC * |T - T'| := by
    rw [hEeq]; exact hnorm
  calc ‖contourErrReal g c T - contourErrReal g c T'‖
      ≤ KF * |T - T'| + KZ * ((T + 3) * Real.log (T + 3) / (1 + (T - 2) ^ 2)) +
          KC * |T - T'| := hmain
    _ ≤ K * |T - T'| + δ / 2 := by
        have hKC' : KC * |T - T'| + KF * |T - T'| ≤ K * |T - T'| := by
          rw [hKdef]; nlinarith [abs_nonneg (T - T')]
        linarith [hZsmall]
    _ < K * (δ / (2 * K)) + δ / 2 := by
        have hlt : |T - T'| < δ / (2 * K) := by rwa [abs_sub_comm]
        have : K * |T - T'| < K * (δ / (2 * K)) :=
          mul_lt_mul_of_pos_left hlt hKpos
        linarith
    _ = δ := by
        field_simp
        ring

theorem contourShiftMult_of_generic
    (hgen : ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
      ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ T : ℝ in atTop, ¬ ExceptionalHeight T → ‖contourErrMult g c T‖ ≤ err T) :
    ContourShiftMult := by
  intro g hg c hc
  obtain ⟨err, herr, h⟩ := hgen g hg c hc
  exact tendsto_contourErrMult_of_generic hg hc herr h

/-- **Main reduction (distinct-zero form)**: it suffices to bound the contour-shift error on
the dense set of non-exceptional heights. -/
theorem contourShiftReal_of_generic
    (hgen : ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
      ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ T : ℝ in atTop, ¬ ExceptionalHeight T → ‖contourErrReal g c T‖ ≤ err T) :
    ContourShiftReal := by
  intro g hg c hc
  obtain ⟨err, herr, h⟩ := hgen g hg c hc
  exact tendsto_contourErrReal_of_generic hg hc herr h

/-- The jump of the multiplicity-weighted zero sum at height `T`. -/
noncomputable def jumpMult (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T),
    zeroMult ρ * zeroWeight ρ * Phi g ρ

/-- The jump of the distinct-zero-weighted zero sum at height `T`. -/
noncomputable def jumpReal (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T), zeroWeight ρ * Phi g ρ

lemma tendsto_mul_poly_log_quad {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun T : ℝ => K * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have hshift : Tendsto (fun T : ℝ => T + 2) atTop atTop :=
    Filter.tendsto_atTop_mono (l := atTop) (f := fun T : ℝ => T)
      (g := fun T : ℝ => T + 2) (fun T => by linarith) tendsto_id
  have hcomp : Tendsto (fun T : ℝ => Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := hbase.comp hshift
  have hupper : Tendsto (fun T : ℝ => 8 * (Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by simpa using hcomp.const_mul 8
  have hupper' : Tendsto (fun T : ℝ => K * (8 * (Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have := hupper.const_mul K
    simpa using this
  refine squeeze_zero' ?_ ?_ hupper'
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    exact mul_nonneg hK
      (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity))
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
    have hlognn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hsq : Real.sqrt (T + 2) ≤ T := by
      have hsq2 := Real.sq_sqrt (show (0:ℝ) ≤ T + 2 by linarith)
      have hpos : 0 ≤ Real.sqrt (T + 2) := Real.sqrt_nonneg _
      nlinarith
    have hsq' : (T + 2) ^ (1 / 2 : ℝ) ≤ T := by rwa [Real.sqrt_eq_rpow] at hsq
    have hineq : (T + 2) * Real.log (T + 2) / (1 + T ^ 2) ≤
        8 * (Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ)) := by
      calc (T + 2) * Real.log (T + 2) / (1 + T ^ 2)
          ≤ (T + 2) * Real.log (T + 2) / T ^ 2 := by
            apply div_le_div_of_nonneg_left
              (mul_nonneg (by linarith) hlognn) (by positivity) (by nlinarith)
        _ ≤ 2 * T * Real.log (T + 2) / T ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) hlognn
        _ = 2 * Real.log (T + 2) / T := by
            have hne : T ≠ 0 := by linarith
            field_simp [hne]
        _ ≤ 8 * (Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ)) := by
            have hrewrite : 8 * (Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ)) =
                8 * Real.log (T + 2) / (T + 2) ^ (1 / 2 : ℝ) := by ring
            rw [hrewrite, div_le_div_iff₀ (by linarith)
              (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < T + 2) _)]
            have hstep : 2 * (T + 2) ^ (1 / 2 : ℝ) ≤ 8 * T := by linarith
            nlinarith [hlognn, hstep]
    exact mul_le_mul_of_nonneg_left hineq hK

lemma tendsto_jumpMult (g : ℝ → ℝ) (hg : EvenRealTest g) :
    Tendsto (jumpMult g) atTop (𝓝 0) := by
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨Cm, hCmpos, hCm⟩ := multZeroCountingBound_unconditional
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_mul_poly_log_quad (mul_nonneg hCgnn hCmpos.le)) ε hε
  refine ⟨max N 2, fun T hT => ?_⟩
  have hTN : N ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT
  rw [dist_zero_right]
  have hbound : ‖jumpMult g T‖ ≤ Cg * Cm * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2)) := by
    calc ‖jumpMult g T‖
        ≤ ∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T),
            ‖zeroMult ρ * zeroWeight ρ * Phi g ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T),
            (analyticOrderNatAt riemannZeta ρ : ℝ) * (Cg / (1 + T ^ 2)) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [Finset.mem_filter] at hρ
          have hρs : ρ ∈ stripSet T := hρ.1
          have him : |ρ.im| = T := hρ.2
          have hNtriv : WeilEF.NontrivialZero ρ := (mem_stripSet.mp hρs).2
          have hre0 : 0 ≤ ρ.re := le_of_lt (NontrivialZero.re_pos hNtriv)
          have hre1 : ρ.re ≤ 1 := le_of_lt (NontrivialZero.re_lt_one hNtriv)
          have hPh : ‖Phi g ρ‖ ≤ Cg / (1 + ρ.im ^ 2) := hCg ρ hre0 hre1
          have hPh2 : ‖Phi g ρ‖ ≤ Cg / (1 + T ^ 2) := by
            rw [← him]; simpa using hPh
          calc ‖zeroMult ρ * zeroWeight ρ * Phi g ρ‖
              = ‖zeroMult ρ‖ * ‖zeroWeight ρ‖ * ‖Phi g ρ‖ := by simp only [norm_mul]
            _ ≤ ‖zeroMult ρ‖ * 1 * (Cg / (1 + T ^ 2)) := by
                apply mul_le_mul
                · exact mul_le_mul (le_refl _) (norm_zeroWeight_le ρ) (norm_nonneg _) (norm_nonneg _)
                · exact hPh2
                · exact norm_nonneg _
                · positivity
            _ = (analyticOrderNatAt riemannZeta ρ : ℝ) * (Cg / (1 + T ^ 2)) := by
                rw [norm_zeroMult_eq]; ring
      _ = (∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) * (Cg / (1 + T ^ 2)) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ ρ ∈ zeroSet (T + 2), (analyticOrderNatAt riemannZeta ρ : ℝ)) *
            (Cg / (1 + T ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : (stripSet T).filter (fun ρ => |ρ.im| = T) ⊆ zeroSet (T + 2) := by
            intro ρ hρ
            rw [Finset.mem_filter] at hρ
            rw [stripSet, Finset.mem_filter] at hρ
            exact hρ.1.1
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => Nat.cast_nonneg _)
      _ ≤ (Cm * (T + 2) * Real.log (T + 2)) * (Cg / (1 + T ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h := hCm (T + 2) (by linarith)
          simpa [Nat.cast_sum] using h
      _ = Cg * Cm * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2)) := by ring
  have hnn : 0 ≤ Cg * Cm * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2)) := by
    have h1 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Cg * Cm := mul_nonneg hCgnn hCmpos.le
    positivity
  have hN' := hN T hTN
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn] at hN'
  linarith [hbound]

lemma tendsto_jumpReal (g : ℝ → ℝ) (hg : EvenRealTest g) :
    Tendsto (jumpReal g) atTop (𝓝 0) := by
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilZeroConv.norm_Phi_le hg
  obtain ⟨Cz, hCzpos, hCz⟩ := zeroCountingBound_unconditional
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_mul_poly_log_quad (mul_nonneg hCgnn hCzpos.le)) ε hε
  refine ⟨max N 2, fun T hT => ?_⟩
  have hTN : N ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT
  rw [dist_zero_right]
  have hbound : ‖jumpReal g T‖ ≤ Cg * Cz * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2)) := by
    calc ‖jumpReal g T‖
        ≤ ∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T), ‖zeroWeight ρ * Phi g ρ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ (stripSet T).filter (fun ρ => |ρ.im| = T), Cg / (1 + T ^ 2) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [Finset.mem_filter] at hρ
          have hρs : ρ ∈ stripSet T := hρ.1
          have him : |ρ.im| = T := hρ.2
          have hNtriv : WeilEF.NontrivialZero ρ := (mem_stripSet.mp hρs).2
          have hre0 : 0 ≤ ρ.re := le_of_lt (NontrivialZero.re_pos hNtriv)
          have hre1 : ρ.re ≤ 1 := le_of_lt (NontrivialZero.re_lt_one hNtriv)
          have hPh : ‖Phi g ρ‖ ≤ Cg / (1 + ρ.im ^ 2) := hCg ρ hre0 hre1
          have hPh2 : ‖Phi g ρ‖ ≤ Cg / (1 + T ^ 2) := by
            rw [← him]; simpa using hPh
          calc ‖zeroWeight ρ * Phi g ρ‖ = ‖zeroWeight ρ‖ * ‖Phi g ρ‖ := norm_mul _ _
            _ ≤ 1 * (Cg / (1 + T ^ 2)) :=
                mul_le_mul (norm_zeroWeight_le ρ) hPh2 (norm_nonneg _) zero_le_one
            _ = Cg / (1 + T ^ 2) := by ring
      _ = (((stripSet T).filter (fun ρ => |ρ.im| = T)).card : ℝ) * (Cg / (1 + T ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((zeroSet (T + 2)).card : ℝ) * (Cg / (1 + T ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : (stripSet T).filter (fun ρ => |ρ.im| = T) ⊆ zeroSet (T + 2) := by
            intro ρ hρ
            rw [Finset.mem_filter] at hρ
            rw [stripSet, Finset.mem_filter] at hρ
            exact hρ.1.1
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Cz * (T + 2) * Real.log (T + 2)) * (Cg / (1 + T ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hCz (T + 2) (by linarith)
      _ = Cg * Cz * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2)) := by ring
  have hnn : 0 ≤ Cg * Cz * ((T + 2) * Real.log (T + 2) / (1 + T ^ 2)) := by
    have h1 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Cg * Cz := mul_nonneg hCgnn hCzpos.le
    positivity
  have hN' := hN T hTN
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn] at hN'
  linarith [hbound]

/-- The generic form of the multiplicity-corrected contour shift is *equivalent* to
`ContourShiftMult`. -/
theorem contourShiftMult_iff_generic :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
        ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
          ∀ᶠ T : ℝ in atTop, ¬ ExceptionalHeight T → ‖contourErrMult g c T‖ ≤ err T := by
  constructor
  · intro h g hg c hc
    have h0 : Tendsto (fun T : ℝ => contourErrMult g c T) atTop (𝓝 0) := h g hg c hc
    refine ⟨fun T => ‖contourErrMult g c T‖, ?_, ?_⟩
    · have hcont : Continuous (fun z : ℂ => ‖z‖) := continuous_norm
      have h1 : Tendsto (fun T : ℝ => ‖contourErrMult g c T‖) atTop (𝓝 ‖(0 : ℂ)‖) :=
        (hcont.tendsto (0 : ℂ)).comp h0
      simpa using h1
    · filter_upwards with T _
      exact le_refl _
  · exact contourShiftMult_of_generic

/-- The generic form of the distinct-zero contour shift is *equivalent* to
`ContourShiftReal`. -/
theorem contourShiftReal_iff_generic :
    ContourShiftReal ↔
      ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
        ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
          ∀ᶠ T : ℝ in atTop, ¬ ExceptionalHeight T → ‖contourErrReal g c T‖ ≤ err T := by
  constructor
  · intro h g hg c hc
    have h0 : Tendsto (fun T : ℝ => contourErrReal g c T) atTop (𝓝 0) := h g hg c hc
    refine ⟨fun T => ‖contourErrReal g c T‖, ?_, ?_⟩
    · have hcont : Continuous (fun z : ℂ => ‖z‖) := continuous_norm
      have h1 : Tendsto (fun T : ℝ => ‖contourErrReal g c T‖) atTop (𝓝 ‖(0 : ℂ)‖) :=
        (hcont.tendsto (0 : ℂ)).comp h0
      simpa using h1
    · filter_upwards with T _
      exact le_refl _
  · exact contourShiftReal_of_generic


/-- The generic-height form of the multiplicity-corrected contour shift: the error is
eventually bounded by a vanishing function away from exceptional heights
`T = |Im ρ|`.  By `contourShiftMult_iff_generic` this is *equivalent* to
`WeilCritLineRe.ContourShiftMult`. -/
def GenericContourShiftMult : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, ¬ ExceptionalHeight T → ‖contourErrMult g c T‖ ≤ err T

/-- The generic-height form of the distinct-zero contour shift. -/
def GenericContourShiftReal : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, ¬ ExceptionalHeight T → ‖contourErrReal g c T‖ ≤ err T

theorem genericContourShiftMult_iff :
    GenericContourShiftMult ↔ ContourShiftMult :=
  contourShiftMult_iff_generic.symm

theorem genericContourShiftReal_iff :
    GenericContourShiftReal ↔ ContourShiftReal :=
  contourShiftReal_iff_generic.symm

/-- Generic height bound + simplicity of all nontrivial zeros ⇒ `ExplicitFormula31`. -/
theorem explicitFormula31_of_generic_mult_simple
    (hS : SimpleNontrivialZeros) (h : GenericContourShiftMult) :
    WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_contourMult_simple hS
    (contourShiftMult_of_generic h)

/-- Generic height bound for the distinct-zero error ⇒ `ExplicitFormula31`. -/
theorem explicitFormula31_of_generic_real
    (h : GenericContourShiftReal) :
    WeilEF.ExplicitFormula31 :=
  WeilCritLineRe.explicitFormula31_of_contourReal (contourShiftReal_of_generic h)

end WeilHeight
