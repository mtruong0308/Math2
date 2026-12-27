import FourierDecay
import AutomaticLimit
import Summability

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace WeilCritLineRe

open WeilEF WeilContour

/-- Pointwise bound on the multiplicity of a nontrivial zero, from a multiplicity-weighted
Riemann–von Mangoldt bound. -/
lemma analyticOrderNatAt_le_bound {ρ : ℂ} (hρ : NontrivialZero ρ) {C0 : ℝ}
    (hC0pos : 0 < C0)
    (hC0 : ∀ T : ℝ, 2 ≤ T →
      (∑ σ ∈ zeroSet T, (analyticOrderNatAt riemannZeta σ : ℝ)) ≤ C0 * T * Real.log T) :
    (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C0 * (1 + ‖ρ‖) ^ 2 := by
  let T : ℝ := max 2 ‖ρ‖
  have hT2 : 2 ≤ T := le_max_left _ _
  have hρball : ρ ∈ Metric.closedBall (0 : ℂ) T := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  have hρmem : ρ ∈ zeroSet T := mem_zeroSet.mpr ⟨hρball, hρ⟩
  have hsum := hC0 T hT2
  have hle : (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ σ ∈ zeroSet T, (analyticOrderNatAt riemannZeta σ : ℝ) :=
    Finset.single_le_sum (fun σ _ => Nat.cast_nonneg _) hρmem
  have hTpos : 0 < T := by linarith
  have hlogT : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hTpos
    linarith
  have hTle : T ≤ 2 * (1 + ‖ρ‖) := by
    dsimp [T]
    exact max_le (by linarith [norm_nonneg ρ]) (by linarith [norm_nonneg ρ])
  have hT2le : T ^ 2 ≤ 4 * (1 + ‖ρ‖) ^ 2 := by
    calc T ^ 2 ≤ (2 * (1 + ‖ρ‖)) ^ 2 := pow_le_pow_left₀ (le_of_lt hTpos) hTle 2
      _ = 4 * (1 + ‖ρ‖) ^ 2 := by ring
  calc (analyticOrderNatAt riemannZeta ρ : ℝ)
      ≤ ∑ σ ∈ zeroSet T, (analyticOrderNatAt riemannZeta σ : ℝ) := hle
    _ ≤ C0 * T * Real.log T := hsum
    _ ≤ C0 * T * T := by
        apply mul_le_mul_of_nonneg_left hlogT (by positivity)
    _ = C0 * T ^ 2 := by ring
    _ ≤ C0 * (4 * (1 + ‖ρ‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hT2le hC0pos.le
    _ = 4 * C0 * (1 + ‖ρ‖) ^ 2 := by ring

/-- Pointwise bound on the multiplicity of a nontrivial zero, unconditional. -/
lemma analyticOrderNatAt_riemannZeta_le_of_nontrivialZero {ρ : ℂ}
    (hρ : NontrivialZero ρ) :
    ∃ C : ℝ, 0 < C ∧
      (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * (1 + ‖ρ‖) ^ 2 := by
  obtain ⟨C0, hC0pos, hC0⟩ := TargetA.exists_multiplicity_zeroCountingBound
  exact ⟨4 * C0, by positivity, analyticOrderNatAt_le_bound hρ hC0pos hC0⟩

/-- The multiplicity-weighted zero sum is absolutely summable over all of `ℂ` (zeros with
multiplicity, outside the zeros the summand is `0`). -/
theorem summable_zeroMult_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Summable (fun ρ : ℂ =>
      if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) := by
  obtain ⟨Cmult, hCmultpos, hCmult⟩ := TargetA.exists_multiplicity_zeroCountingBound
  obtain ⟨Cg, hCgnn, hCg⟩ := WeilFourier.exists_Phi_decay_strip_pow hg 0 1 5
  -- bound on the finitely many small zeros
  let B : ℝ := 1 + ∑ ρ ∈ zeroSet 1, ‖zeroMult ρ * Phi g ρ‖ * (1 + ‖ρ‖ ^ 2)
  have hBnn : 0 ≤ B := by
    have : 0 ≤ ∑ ρ ∈ zeroSet 1, ‖zeroMult ρ * Phi g ρ‖ * (1 + ‖ρ‖ ^ 2) := by positivity
    positivity
  let C : ℝ := max B (32 * Cmult * Cg)
  have hCnn : 0 ≤ C := le_trans hBnn (le_max_left _ _)
  have hbound : ∀ ρ : ℂ, NontrivialZero ρ →
      ‖zeroMult ρ * Phi g ρ‖ ≤ C / (1 + ‖ρ‖ ^ 2) := by
    intro ρ hρ
    have hden : 0 < 1 + ‖ρ‖ ^ 2 := by positivity
    have hre0 : 0 ≤ ρ.re := (NontrivialZero.re_pos hρ).le
    have hre1 : ρ.re ≤ 1 := (NontrivialZero.re_lt_one hρ).le
    have hρne : ρ ≠ 0 := by
      intro h
      have : riemannZeta (0 : ℂ) = 0 := by
        simpa [h] using hρ.zeta_eq_zero
      rw [riemannZeta_zero] at this
      norm_num at this
    have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
    -- multiplicity bound
    have hmult_le : ‖zeroMult ρ‖ ≤ 4 * Cmult * (1 + ‖ρ‖) ^ 2 := by
      have h := analyticOrderNatAt_le_bound hρ hCmultpos hCmult
      simpa [zeroMult] using h
    -- decay bound on `Φ` at zeros
    have hΦ_le : ‖Phi g ρ‖ ≤ Cg / ‖ρ‖ ^ 5 := by
      have hdec := hCg ρ hre0 hre1
      have hnorm_le : ‖ρ‖ ≤ 1 + |ρ.im| := by
        have hsq : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hre_sq : ρ.re ^ 2 ≤ 1 := by nlinarith
        have himsq : ρ.im ^ 2 = |ρ.im| ^ 2 := by rw [sq_abs]
        have h1 : ‖ρ‖ ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by
          rw [hsq, himsq]
          nlinarith [abs_nonneg ρ.im, sq_nonneg (|ρ.im|), sq_nonneg ρ.re]
        have h2 : 0 ≤ 1 + |ρ.im| := by positivity
        nlinarith [norm_nonneg ρ]
      have hstep : Cg / (1 + |ρ.im|) ^ 5 ≤ Cg / ‖ρ‖ ^ 5 := by
        apply div_le_div_of_nonneg_left hCgnn (pow_pos hnorm_pos 5)
        exact pow_le_pow_left₀ (le_of_lt hnorm_pos) hnorm_le 5
      exact le_trans hdec hstep
    by_cases h1 : (1 : ℝ) ≤ ‖ρ‖
    · -- large zeros: use multiplicity bound times `Φ` decay
      have hratio : (1 + ‖ρ‖) ^ 2 ≤ 4 * ‖ρ‖ ^ 2 := by
        have hr : 0 ≤ ‖ρ‖ := le_of_lt hnorm_pos
        nlinarith
      have hratio2 : 1 + ‖ρ‖ ^ 2 ≤ 2 * ‖ρ‖ ^ 2 := by nlinarith
      have hcomb : (1 + ‖ρ‖) ^ 2 * (1 + ‖ρ‖ ^ 2) ≤ 8 * ‖ρ‖ ^ 5 := by
        have h4 : (1 + ‖ρ‖) ^ 2 * (1 + ‖ρ‖ ^ 2) ≤ (4 * ‖ρ‖ ^ 2) * (2 * ‖ρ‖ ^ 2) := by
          apply mul_le_mul hratio hratio2 (by positivity) (by positivity)
        have h8 : (4 * ‖ρ‖ ^ 2) * (2 * ‖ρ‖ ^ 2) = 8 * ‖ρ‖ ^ 4 := by ring
        have hle5 : 8 * ‖ρ‖ ^ 4 ≤ 8 * ‖ρ‖ ^ 5 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc ‖ρ‖ ^ 4 = ‖ρ‖ ^ 4 * 1 := by ring
            _ ≤ ‖ρ‖ ^ 4 * ‖ρ‖ := by
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ‖ρ‖ ^ 5 := by ring
        linarith
      have hkey : (1 + ‖ρ‖) ^ 2 / ‖ρ‖ ^ 5 ≤ 8 / (1 + ‖ρ‖ ^ 2) := by
        rw [div_le_div_iff₀ (pow_pos hnorm_pos 5) hden]
        exact hcomb
      have hmain : ‖zeroMult ρ * Phi g ρ‖ ≤ (32 * Cmult * Cg) / (1 + ‖ρ‖ ^ 2) := by
        calc ‖zeroMult ρ * Phi g ρ‖
            = ‖zeroMult ρ‖ * ‖Phi g ρ‖ := norm_mul _ _
          _ ≤ (4 * Cmult * (1 + ‖ρ‖) ^ 2) * (Cg / ‖ρ‖ ^ 5) := by
              apply mul_le_mul hmult_le hΦ_le (norm_nonneg _) (by positivity)
          _ = (4 * Cmult * Cg) * ((1 + ‖ρ‖) ^ 2 / ‖ρ‖ ^ 5) := by
              field_simp [hnorm_pos.ne']
          _ ≤ (4 * Cmult * Cg) * (8 / (1 + ‖ρ‖ ^ 2)) := by
              apply mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = (32 * Cmult * Cg) / (1 + ‖ρ‖ ^ 2) := by ring
      exact le_trans hmain (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · -- small zeros: finitely many, `ρ ∈ zeroSet 1`
      have h1' : ‖ρ‖ < 1 := lt_of_not_ge h1
      have hρball : ρ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt h1'
      have hρmem : ρ ∈ zeroSet 1 := mem_zeroSet.mpr ⟨hρball, hρ⟩
      have hsingle : ‖zeroMult ρ * Phi g ρ‖ * (1 + ‖ρ‖ ^ 2) ≤
          ∑ σ ∈ zeroSet 1, ‖zeroMult σ * Phi g σ‖ * (1 + ‖σ‖ ^ 2) :=
        Finset.single_le_sum (s := zeroSet 1)
          (f := fun σ : ℂ => ‖zeroMult σ * Phi g σ‖ * (1 + ‖σ‖ ^ 2))
          (fun σ _ => by positivity) hρmem
      have hBle : ‖zeroMult ρ * Phi g ρ‖ * (1 + ‖ρ‖ ^ 2) ≤ B := by
        dsimp [B]
        linarith
      have hCle : B ≤ C := le_max_left _ _
      rw [le_div_iff₀ hden]
      exact le_trans hBle hCle
  exact WeilHadamard.summable_zero_ext_of_bound TargetA.zeroCountingBound hCnn hbound

/-- The multiplicity-weighted sums over `zeroSet T` converge to the full absolutely
convergent series over all nontrivial zeros. -/
theorem tendsto_sum_zeroSet_zeroMult_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ,
        if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0)) := by
  have h := WeilHadamard.tendsto_sum_zeroSet_of_summable (summable_zeroMult_Phi hg)
    (fun ρ hρ => by simp [hρ])
  refine h.congr ?_
  intro T
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp [(mem_zeroSet.mp hρ).2]

/-- The distinct-zero sums over `zeroSet T` converge to the full absolutely convergent
series over all nontrivial zeros (m5's summability). -/
theorem tendsto_sum_zeroSet_Phi {g : ℝ → ℝ} (hg : EvenRealTest g) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
      (𝓝 (∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0)) := by
  have h := WeilHadamard.tendsto_sum_zeroSet_of_summable
    (WeilHadamard.summable_zero_Phi hg TargetA.zeroCountingBound)
    (fun ρ hρ => by simp [hρ])
  refine h.congr ?_
  intro T
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp [(mem_zeroSet.mp hρ).2]

/-- **The multiplicity-corrected contour shift is equivalent to the value of the
absolutely convergent zero series.** -/
theorem contourShiftMult_iff_tsum_value :
    ContourShiftMult ↔
      ∀ g : ℝ → ℝ, EvenRealTest g →
        (∑' ρ : ℂ, if NontrivialZero ρ then zeroMult ρ * Phi g ρ else 0) =
          2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
  rw [contourShiftMult_iff_explicitFormula31Mult]
  constructor
  · intro hEF g hg
    have hZ : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
        (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      have h := hEF g hg
      have hzw : ∀ T : ℝ, zeroSide31Mult g T =
          2 * Phi g 1 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ := by
        intro T
        simp only [zeroSide31Mult]
        rw [Phi_one_eq_Phi_zero g hg.even]
        ring
      have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
        tendsto_const_nhds
      have h' := hconst.sub h
      refine h'.congr ?_
      intro T
      rw [hzw T]
      ring
    exact tendsto_nhds_unique (tendsto_sum_zeroSet_zeroMult_Phi hg) hZ
  · intro hsum g hg
    have hZ : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ) atTop
        (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      rw [← hsum g hg]
      exact tendsto_sum_zeroSet_zeroMult_Phi hg
    have hzw : ∀ T : ℝ, zeroSide31Mult g T =
        2 * Phi g 1 - ∑ ρ ∈ zeroSet T, zeroMult ρ * Phi g ρ := by
      intro T
      simp only [zeroSide31Mult]
      rw [Phi_one_eq_Phi_zero g hg.even]
      ring
    have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
      tendsto_const_nhds
    have h := hconst.sub hZ
    have hval : 2 * Phi g 1 -
        (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) =
        ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by ring
    rw [hval] at h
    refine h.congr ?_
    intro T
    rw [hzw T]

/-- **The literal contour shift is equivalent to the value of the absolutely convergent
distinct-zero series.** -/
theorem contourShiftReal_iff_tsum_value :
    ContourShiftReal ↔
      ∀ g : ℝ → ℝ, EvenRealTest g →
        (∑' ρ : ℂ, if NontrivialZero ρ then Phi g ρ else 0) =
          2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
  rw [contourShiftReal_iff_explicitFormula31]
  constructor
  · intro hEF g hg
    have hZ : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
        (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      have h := hEF g hg
      have hzw : ∀ T : ℝ, zeroSide31 g T =
          2 * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ := by
        intro T
        simp only [zeroSide31]
        rw [← Phi_one_eq_Phi_zero g hg.even]
        ring
      have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
        tendsto_const_nhds
      have h' := hconst.sub h
      refine h'.congr ?_
      intro T
      rw [hzw T]
      ring
    exact tendsto_nhds_unique (tendsto_sum_zeroSet_Phi hg) hZ
  · intro hsum g hg
    have hZ : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, Phi g ρ) atTop
        (𝓝 (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ))) := by
      rw [← hsum g hg]
      exact tendsto_sum_zeroSet_Phi hg
    have hzw : ∀ T : ℝ, zeroSide31 g T =
        2 * Phi g 1 - ∑ ρ ∈ zeroSet T, Phi g ρ := by
      intro T
      simp only [zeroSide31]
      rw [← Phi_one_eq_Phi_zero g hg.even]
      ring
    have hconst : Tendsto (fun _ : ℝ => 2 * Phi g 1) atTop (𝓝 (2 * Phi g 1)) :=
      tendsto_const_nhds
    have h := hconst.sub hZ
    have hval : 2 * Phi g 1 -
        (2 * Phi g 1 - ((primeSumGen g - archIntegral g : ℝ) : ℂ)) =
        ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by ring
    rw [hval] at h
    refine h.congr ?_
    intro T
    rw [hzw T]

end WeilCritLineRe
