import Summability
import FourierLaplace
import ArchUnconditional

set_option maxHeartbeats 800000

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators ContDiff FourierTransform

open Classical

namespace WeilHadamard

open WeilEF WeilZeroConv

noncomputable def Fc (g : ℝ → ℝ) (c : ℝ) : ℝ → ℂ :=
  fun u : ℝ => (g u : ℂ) * Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ))

lemma Phi_eq_fourierC (g : ℝ → ℝ) (c : ℝ) (t : ℝ) :
    Phi g (c + Complex.I * t) = fourierC (Fc g c) t := by
  unfold Phi fourierC Fc
  apply integral_congr_ae
  filter_upwards with u
  have hexp : (c + Complex.I * (t : ℂ) - 1 / 2) * (u : ℂ)
      = ((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ) + Complex.I * (t : ℂ) * (u : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

lemma Fc_contDiff {g : ℝ → ℝ} (hg : EvenRealTest g) (c : ℝ) : ContDiff ℝ ∞ (Fc g c) := by
  unfold Fc
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => (g u : ℂ)) := by
    have := Complex.ofRealCLM.contDiff.comp hg.contDiff
    simpa [Function.comp_def] using this
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp (((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ))) := by
    refine Complex.contDiff_exp.comp ?_
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff)
  exact h1.mul h2

lemma Fc_hasCompactSupport {g : ℝ → ℝ} (hg : EvenRealTest g) (c : ℝ) :
    HasCompactSupport (Fc g c) := by
  unfold Fc
  have hgC : HasCompactSupport (fun u : ℝ => (g u : ℂ)) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) hg.compact_support (by simp)
  have hsupp : Function.support (Fc g c) ⊆ Function.support (fun u : ℝ => (g u : ℂ)) := by
    intro u hu
    simp only [Function.mem_support, Fc] at hu ⊢
    intro hg0
    exact hu (by simp [hg0])
  have htsub : tsupport (Fc g c) ⊆ tsupport (fun u : ℝ => (g u : ℂ)) :=
    closure_mono hsupp
  change IsCompact (tsupport (Fc g c))
  exact IsCompact.of_isClosed_subset hgC (isClosed_tsupport (Fc g c)) htsub

lemma Fc_zero {g : ℝ → ℝ} (c : ℝ) : Fc g c 0 = (g 0 : ℂ) := by
  simp [Fc]

end WeilHadamard

namespace WeilHadamard

open WeilEF WeilZeroConv

lemma fourierC_mul_integrable {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Integrable (fun t : ℝ => t * fourierC F t) := by
  have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hFc' : HasCompactSupport (deriv F) := hFc.deriv
  have hfi' : Integrable (𝓕 (deriv F)) := integrable_fourier_of_contDiff_compact hF' hFc'
  have hder := fourier_deriv_eq hF hFc
  have hlin : Integrable (fun w : ℝ => w * 𝓕 F w) := by
    have hc : Integrable (fun w : ℝ => ((2 * (Real.pi : ℂ) * Complex.I))⁻¹ * 𝓕 (deriv F) w) :=
      hfi'.const_mul _
    refine hc.congr ?_
    filter_upwards with w
    have hthis : 𝓕 (deriv F) w = ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w : ℂ)) * 𝓕 F w :=
      congrFun hder w
    rw [hthis]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    field_simp [h2pi]
  have hc : (-1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  have hcomp := hlin.comp_mul_left' hc
  have hmul := hcomp.const_mul (-(2 * Real.pi))
  refine hmul.congr ?_
  filter_upwards with t
  rw [fourierC_eq_fourier]
  have harg : -t / (2 * Real.pi) = (-1 / (2 * Real.pi)) * t := by
    field_simp [Real.pi_ne_zero]
  rw [harg]
  push_cast
  field_simp [Real.pi_ne_zero] <;> ring

/-- `|log x|/(1-x)` is integrable on `(0,1)`. -/
lemma integrableOn_abs_log_div_one_sub :
    IntegrableOn (fun x : ℝ => |Real.log x| / (1 - x)) (Set.Ioo (0 : ℝ) 1) := by
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (1 / 2) ∪ Set.Ico (1 / 2) 1 := by
    ext x
    constructor
    · intro ⟨hx0, hx1⟩
      rcases lt_or_ge x (1 / 2) with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hx1⟩
    · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
      · exact ⟨hx0, by linarith⟩
      · exact ⟨by linarith, hx1⟩
  rw [hsplit]
  apply IntegrableOn.union
  · -- (0, 1/2): bound by 16 x^(-1/8)
    have hrpow : IntegrableOn (fun x : ℝ => (16 : ℝ) * x ^ (-1 / 8 : ℝ)) (Set.Ioo (0 : ℝ) (1 / 2)) := by
      have h := intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 / 8 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num)
      exact (h.mpr (by norm_num)).const_mul 16
    refine hrpow.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ => |Real.log x| / (1 - x)) (Set.Ioo (0 : ℝ) (1 / 2)) := by
        apply ContinuousOn.div
        · exact (Real.continuousOn_log.mono (by intro x hx; exact ne_of_gt hx.1)).abs
        · exact continuousOn_const.sub continuousOn_id
        · intro x hx
          have hx1 : x < 1 := by linarith [hx.2]
          linarith
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      have hxhalf : x < 1 / 2 := hx.2
      have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have habs : |Real.log x| = -Real.log x := abs_of_nonpos hlog_nonpos
      -- |log x| = log (1/x) ≤ 8 x^(-1/8)
      have hlogbound : -Real.log x ≤ 8 * x ^ (-1 / 8 : ℝ) := by
        have h := Real.log_le_rpow_div (x := 1 / x) (by positivity) (ε := (1 / 8 : ℝ)) (by norm_num)
        have hlogx : Real.log (1 / x) = -Real.log x := by rw [Real.log_div one_ne_zero hx0.ne', Real.log_one]; ring
        have hrpow : (1 / x) ^ (1 / 8 : ℝ) = x ^ (-1 / 8 : ℝ) := by
          rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
          norm_num
        rw [hlogx, hrpow] at h
        norm_num at h
        linarith
      have hden : 1 / (1 - x) ≤ 2 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
        linarith
      have hxpow_pos : 0 ≤ x ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hx0.le _
      have hnonneg : 0 ≤ (-Real.log x) / (1 - x) :=
        div_nonneg (by linarith) (by linarith)
      rw [Real.norm_eq_abs, habs, abs_of_nonneg hnonneg]
      calc (-Real.log x) / (1 - x) = (-Real.log x) * (1 / (1 - x)) := by ring
        _ ≤ (8 * x ^ (-1 / 8 : ℝ)) * 2 := by
            apply mul_le_mul hlogbound hden (div_nonneg zero_le_one (by linarith)) (mul_nonneg (by norm_num) hxpow_pos)
        _ = 16 * x ^ (-1 / 8 : ℝ) := by ring
  · -- [1/2, 1): bounded by 2
    have hconst : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Ico (1 / 2 : ℝ) 1) :=
      integrableOn_const (by norm_num)
    refine hconst.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ => |Real.log x| / (1 - x)) (Set.Ico (1 / 2 : ℝ) 1) := by
        apply ContinuousOn.div
        · exact (Real.continuousOn_log.mono (by intro x hx; exact ne_of_gt (by linarith [hx.1]))).abs
        · exact continuousOn_const.sub continuousOn_id
        · intro x hx; linarith [hx.2]
      exact hcont.aestronglyMeasurable measurableSet_Ico
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : x < 1 := hx.2
      have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have habs : |Real.log x| = -Real.log x := abs_of_nonpos hlog_nonpos
      -- -log x = log(1/x) ≤ 1/x - 1 = (1-x)/x ≤ 2(1-x)
      have hbound : -Real.log x ≤ 2 * (1 - x) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
        have hlog : Real.log x⁻¹ = -Real.log x := Real.log_inv x
        rw [hlog, inv_eq_one_div] at h
        have hxhalf : 1 / 2 ≤ x := hx.1
        have hstep : 1 / x - 1 = (1 - x) / x := by
          field_simp [hx0.ne']
        have hle' : (1 - x) / x ≤ 2 * (1 - x) := by
          rw [div_le_iff₀ hx0]
          nlinarith
        linarith
      have hnonneg : 0 ≤ (-Real.log x) / (1 - x) :=
        div_nonneg (by linarith) (by linarith)
      rw [Real.norm_eq_abs, habs, abs_of_nonneg hnonneg]
      rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
      linarith

end WeilHadamard

namespace WeilHadamard

open WeilEF WeilZeroConv

/-- Bound `|1 - e^{i a}| ≤ |a|` in the form we use. -/
lemma norm_one_sub_exp_I_mul_le (a : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))‖ ≤ |a| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a)
  rw [Real.norm_eq_abs] at h
  rw [show (1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))
      = -(Complex.exp (Complex.I * (a : ℂ)) - 1) by ring, norm_neg]
  exact h

lemma norm_one_sub_cpow_I (x t : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ‖(1 : ℂ) - (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)‖ ≤ |t| * |Real.log x| / 2 := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hcp : (x : ℂ) ^ (Complex.I * (t : ℂ) / 2)
      = Complex.exp (Complex.I * ((t * Real.log x / 2 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hxne]
    have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
      rw [Complex.ofReal_log hx0.le]
    rw [hlog]
    congr 1
    push_cast
    ring
  rw [hcp]
  have h := norm_one_sub_exp_I_mul_le (a := t * Real.log x / 2)
  have ht : |t * Real.log x / 2| = |t| * |Real.log x| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rwa [ht] at h

/-- The factor `x^{-3/4} g(log x / 2)` evaluates `Fc g 2 (-log x / 2)`. -/
lemma Fc_two_neg_log (g : ℝ → ℝ) (hg : EvenRealTest g) {x : ℝ} (hx0 : 0 < x) :
    Fc g 2 (-Real.log x / 2) = ((x ^ (-3 / 4 : ℝ) * g (Real.log x / 2) : ℝ) : ℂ) := by
  unfold Fc
  have hg_even : g (-Real.log x / 2) = g (Real.log x / 2) := by
    have := hg.even (Real.log x / 2)
    simpa [neg_div] using this
  have hexp : Complex.exp (((2 - 1 / 2 : ℝ) : ℂ) * ((-Real.log x / 2 : ℝ) : ℂ))
      = ((x ^ (-3 / 4 : ℝ) : ℝ) : ℂ) := by
    have hargC : ((2 - 1 / 2 : ℝ) : ℂ) * ((-Real.log x / 2 : ℝ) : ℂ)
        = ((Real.log x * (-3 / 4) : ℝ) : ℂ) := by push_cast; ring
    rw [hargC, Real.rpow_def_of_pos hx0, Complex.ofReal_exp]
  rw [hexp]
  have h1 : (g (-Real.log x / 2) : ℂ) = (g (Real.log x / 2) : ℂ) := by rw [hg_even]
  rw [h1]
  push_cast
  ring

end WeilHadamard
