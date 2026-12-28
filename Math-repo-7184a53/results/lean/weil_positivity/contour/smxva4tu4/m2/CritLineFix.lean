import Contour
import WeilZeroConv
import CritLineAux

open Real MeasureTheory Filter Complex Set
open scoped Topology
open WeilEF
open WeilContour

namespace WeilCritLine

noncomputable section

/-- `ψ_R(t) = -½ log π + ½ Re ψ(1/4 + it/2)`, the real part of `-ζ'/ζ(1/2+it)` by (3.5). -/
noncomputable def psiR (t : ℝ) : ℝ :=
  -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re

/-- `φ(t) = ∫_u g(u) cos(tu) = Φ g (1/2 + it)`. -/
noncomputable def phi (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u : ℝ, g u * Real.cos (t * u)

/-- Symmetric principal-value critical-line term `(1/2π) ∫_{-T}^{T} ψ_R(t) φ(t) dt`. -/
noncomputable def critLinePV (g : ℝ → ℝ) (T : ℝ) : ℂ :=
  (((1 / (2 * Real.pi)) * ∫ t in (-T)..T, psiR t * phi g t : ℝ) : ℂ)

lemma exists_psiR_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, |psiR t| ≤ A * (1 + |t| ^ ((1:ℝ)/8)) := by
  obtain ⟨C1, hC1pos, hC1⟩ := digamma_re_bound
  refine ⟨(1/2) * Real.log Real.pi + (1/2) * C1, ?_, fun t => ?_⟩
  · have hl : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
    positivity
  · have h1 : |psiR t| ≤ |-(1/2) * Real.log Real.pi| +
        |(1/2) * (Complex.digamma (1/4 + Complex.I * (t:ℂ) / 2)).re| := by
      rw [psiR]; exact abs_add_le _ _
    have hl : 0 ≤ Real.log Real.pi := le_of_lt (Real.log_pos (by linarith [Real.pi_gt_three]))
    have h2 : |-(1/2) * Real.log Real.pi| = (1/2) * Real.log Real.pi := by
      rw [show -(1/2) * Real.log Real.pi = -((1/2) * Real.log Real.pi) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by norm_num) hl)]
    have h3 : |(1/2) * (Complex.digamma (1/4 + Complex.I * (t:ℂ) / 2)).re| =
        (1/2) * |(Complex.digamma (1/4 + Complex.I * (t:ℂ) / 2)).re| := by
      rw [abs_mul]
      have h12 : |(1:ℝ)/2| = 1/2 := abs_of_pos (by norm_num)
      rw [h12]
    have h4 := hC1 t
    have hx : 0 ≤ |t| ^ ((1:ℝ)/8) := Real.rpow_nonneg (abs_nonneg t) _
    rw [h2, h3] at h1
    nlinarith [h1, h4, hx, hl, hC1pos]

lemma exists_phi_bound {g : ℝ → ℝ} (hg : EvenRealTest g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |phi g t| ≤ C / (1 + t^2) := by
  obtain ⟨C2, hC2nn, hC2⟩ := WeilZeroConv.norm_Phi_le hg
  refine ⟨C2, hC2nn, fun t => ?_⟩
  have h := hC2 (1 / 2 + Complex.I * (t : ℂ)) (by simp) (by simp; norm_num)
  have him : (1 / 2 + Complex.I * (t:ℂ)).im = t := by simp
  rw [him, Phi_critical_line hg t] at h
  simpa [phi] using h

lemma ratio_le_rpow (t : ℝ) :
    (1 + |t| ^ ((1:ℝ)/8)) / (1 + t^2) ≤ 2 * (1 + t^2) ^ ((-15:ℝ)/16) := by
  have hpos : 0 < 1 + t^2 := by positivity
  have h2 : |t| ^ ((1:ℝ)/8) ≤ (1 + t^2) ^ ((1:ℝ)/16) := by
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (abs_nonneg t) _)
      (le_of_lt (Real.rpow_pos_of_pos (by positivity) _)) (by norm_num : (0:ℝ) < 16)]
    rw [← Real.rpow_mul (abs_nonneg t), ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 1 + t^2)]
    norm_num
  have h3 : (1:ℝ) ≤ (1 + t^2) ^ ((1:ℝ)/16) := by
    have := Real.one_le_rpow (by nlinarith [sq_nonneg t] : (1:ℝ) ≤ 1 + t^2) (by norm_num : (0:ℝ) ≤ (1:ℝ)/16)
    simpa using this
  have h4 : 1 + |t| ^ ((1:ℝ)/8) ≤ 2 * (1 + t^2) ^ ((1:ℝ)/16) := by linarith
  calc (1 + |t| ^ ((1:ℝ)/8)) / (1 + t^2)
      ≤ (2 * (1 + t^2) ^ ((1:ℝ)/16)) / (1 + t^2) :=
        div_le_div_of_nonneg_right h4 (by positivity)
    _ = 2 * (1 + t^2) ^ ((-15:ℝ)/16) := by
        rw [mul_div_assoc]
        congr 1
        rw [div_eq_iff (ne_of_gt hpos)]
        calc (1 + t^2) ^ ((1:ℝ)/16) = (1 + t^2) ^ ((-15:ℝ)/16 + 1) := by norm_num
          _ = (1 + t^2) ^ ((-15:ℝ)/16) * (1 + t^2) ^ (1:ℝ) :=
                Real.rpow_add hpos (-15/16) 1
          _ = (1 + t^2) ^ ((-15:ℝ)/16) * (1 + t^2) := by rw [Real.rpow_one]

lemma measurable_psiR : AEStronglyMeasurable psiR volume := by
  have hmeas_dig : Measurable (fun t : ℝ => Complex.digamma (1/4 + Complex.I * (t:ℂ) / 2)) :=
    Complex.meromorphic_digamma.measurable.comp (by fun_prop)
  have : Measurable psiR := by
    unfold psiR
    exact measurable_const.add (measurable_const.mul (Complex.continuous_re.measurable.comp hmeas_dig))
  exact this.aestronglyMeasurable

lemma continuous_phi {g : ℝ → ℝ} (hg : EvenRealTest g) : Continuous (phi g) := by
  have h1 : Continuous (fun t : ℝ => Phi g (1 / 2 + Complex.I * (t:ℂ))) :=
    (Phi_differentiable hg).continuous.comp (by fun_prop)
  have h2 : phi g = fun t : ℝ => (Phi g (1 / 2 + Complex.I * (t:ℂ))).re := by
    funext t
    rw [Phi_critical_line hg t]
    exact (Complex.ofReal_re _).symm
  rw [h2]
  exact Complex.continuous_re.comp h1

set_option maxHeartbeats 800000 in
lemma integrable_psiR_phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Integrable (fun t : ℝ => psiR t * phi g t) := by
  obtain ⟨A, hApos, hA⟩ := exists_psiR_bound
  obtain ⟨C, hCnn, hC⟩ := exists_phi_bound hg
  have hbound : ∀ t : ℝ, ‖psiR t * phi g t‖ ≤
      (2 * A * C) * (1 + ‖t‖ ^ 2) ^ ((-15:ℝ)/16) := by
    intro t
    have hnorm : ‖t‖ ^ 2 = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [Real.norm_eq_abs, abs_mul, hnorm]
    have h1 := hA t
    have h2 := hC t
    have h3 := ratio_le_rpow t
    have hphi_nn : 0 ≤ |phi g t| := abs_nonneg _
    calc |psiR t| * |phi g t|
        ≤ (A * (1 + |t| ^ ((1:ℝ)/8))) * (C / (1 + t^2)) :=
          mul_le_mul h1 h2 hphi_nn (by positivity)
      _ = (A * C) * ((1 + |t| ^ ((1:ℝ)/8)) / (1 + t^2)) := by ring
      _ ≤ (A * C) * (2 * (1 + t^2) ^ ((-15:ℝ)/16)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * A * C) * (1 + t^2) ^ ((-15:ℝ)/16) := by ring
  have hfr : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hrp : Integrable (fun t : ℝ => (1 + ‖t‖ ^ 2) ^ ((-15:ℝ)/16)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (15:ℝ)/8)
      (by rw [hfr]; norm_num)
    convert h using 1
    ext t
    norm_num
  have hdom : Integrable (fun t : ℝ => (2 * A * C) * (1 + ‖t‖ ^ 2) ^ ((-15:ℝ)/16)) :=
    hrp.const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ => psiR t * phi g t) volume :=
    measurable_psiR.mul (continuous_phi hg).aestronglyMeasurable
  exact hdom.mono' hmeas (Filter.Eventually.of_forall hbound)

lemma tendsto_two_mul_critLinePV {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => 2 * critLinePV g T) atTop (𝓝 (archIntegral g : ℂ)) := by
  have hint := integrable_psiR_phi hg
  have hlim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, psiR t * phi g t) atTop
      (𝓝 (∫ t : ℝ, psiR t * phi g t)) := by
    have h := intervalIntegral_tendsto_integral (μ := volume) hint
      (a := fun T : ℝ => -T) (b := fun T : ℝ => T)
      tendsto_neg_atTop_atBot tendsto_id
    simpa using h
  have hlim2 : Tendsto (fun T : ℝ =>
      (1 / (2 * Real.pi)) * ∫ t in (-T)..T, psiR t * phi g t) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ t : ℝ, psiR t * phi g t)) :=
    hlim.const_mul _
  have hlimC : Tendsto (fun T : ℝ =>
      (((1 / (2 * Real.pi)) * ∫ t in (-T)..T, psiR t * phi g t : ℝ) : ℂ)) atTop
      (𝓝 (((1 / (2 * Real.pi)) * ∫ t : ℝ, psiR t * phi g t : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hlim2
  have hfun : (fun t : ℝ => (∫ u : ℝ, g u * Real.cos (t * u)) *
        (-Real.log Real.pi + (Complex.digamma (1 / 4 + Complex.I * (t:ℂ) / 2)).re))
      = fun t : ℝ => 2 * (psiR t * phi g t) := by
    funext t
    simp only [psiR, phi]
    ring
  have hval : archIntegral g = ((1 / (2 * Real.pi)) * ∫ t : ℝ, psiR t * phi g t) * 2 := by
    simp only [archIntegral]
    rw [hfun, integral_const_mul]
    ring
  have h3 : (archIntegral g : ℂ) =
      2 * (((1 / (2 * Real.pi)) * ∫ t : ℝ, psiR t * phi g t : ℝ) : ℂ) := by
    rw [hval]; push_cast; ring
  rw [h3]
  refine (hlimC.const_mul (2:ℂ)).congr (fun T => ?_)
  rw [critLinePV]

/-- Corrected contour shift: the critical-line term is the symmetric principal-value
integral `critLinePV` (the real-part integral (3.5)), not the ill-posed `critLinePartial`. -/
def ContourShiftStripPV : Prop :=
  ∀ g : ℝ → ℝ, EvenRealTest g → ∀ c : ℝ, 1 < c →
    Tendsto (fun T : ℝ =>
      lineIntegralTrunc g c T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePV g T) atTop (𝓝 0)

/-- **Main implication (corrected)**: Mellin–Perron (3.3) + the contour shift (3.4) with the
principal-value critical-line term + agreement of truncations imply Weil's explicit formula
(3.1), `WeilEF.ExplicitFormula31`.  No integrability hypothesis on the critical line is
needed: the critical-line contribution is proved unconditionally from (3.5). -/
theorem explicitFormula31_of_hypotheses'
    (hMP : MellinPerron) (hCS : ContourShiftStripPV) (hBS : BallStripAgreement) :
    ExplicitFormula31 := by
  intro g hg
  have hL_lim : Tendsto (fun T : ℝ => lineIntegralTrunc g 2 T) atTop
      (𝓝 ((primeSumGen g / 2 : ℝ) : ℂ)) := hMP g hg 2 (by norm_num)
  have herr_lim : Tendsto (fun T : ℝ =>
      lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePV g T) atTop (𝓝 0) := hCS g hg 2 (by norm_num)
  have hBSg : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) atTop (𝓝 0) := hBS g hg
  have hCrit_lim : Tendsto (fun T : ℝ => critLinePV g T) atTop
      (𝓝 (archIntegral g / 2)) := by
    have h := (tendsto_two_mul_critLinePV hg).const_mul (1/2 : ℂ)
    have h2 : (1/2 : ℂ) * (archIntegral g : ℂ) = archIntegral g / 2 := by ring
    rw [h2] at h
    refine h.congr (fun T => ?_)
    ring
  have hZeq : ∀ T : ℝ, zeroSide31 g T =
      2 * lineIntegralTrunc g 2 T - 2 * critLinePV g T
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
            - critLinePV g T)
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)) := by
    intro T
    have hw := sum_strip_weighted g hg T
    simp only [zeroSide31]
    rw [← Phi_one_eq_Phi_zero g hg.even]
    rw [hw]
    ring
  have hlim : Tendsto (fun T : ℝ =>
      2 * lineIntegralTrunc g 2 T - 2 * critLinePV g T
        - 2 * (lineIntegralTrunc g 2 T
            - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
            - critLinePV g T)
        + ((∑ ρ ∈ stripSet T, Phi g ρ) - (∑ ρ ∈ zeroSet T, Phi g ρ)))
      atTop (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - 2 * (archIntegral g / 2))) := by
    have h1 : Tendsto (fun T : ℝ => 2 * lineIntegralTrunc g 2 T) atTop
        (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ))) := hL_lim.const_mul 2
    have h2 : Tendsto (fun T : ℝ => 2 * critLinePV g T) atTop
        (𝓝 (2 * (archIntegral g / 2))) := hCrit_lim.const_mul 2
    have h3 : Tendsto (fun T : ℝ => 2 * (lineIntegralTrunc g 2 T
        - (Phi g 1 - ∑ ρ ∈ stripSet T, zeroWeight ρ * Phi g ρ)
        - critLinePV g T)) atTop (𝓝 (2 * 0)) := herr_lim.const_mul 2
    have h4 := ((h1.sub h2).sub h3).add hBSg
    simpa using h4
  have hlimZ : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 (2 * ((primeSumGen g / 2 : ℝ) : ℂ) - 2 * (archIntegral g / 2))) :=
    hlim.congr (fun T => (hZeq T).symm)
  have hval : 2 * ((primeSumGen g / 2 : ℝ) : ℂ) - 2 * (archIntegral g / 2) =
      ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    push_cast
    ring
  rwa [hval] at hlimZ

end

end WeilCritLine
