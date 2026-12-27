import Mathlib
import ZetaStripGrowth

/-!
# Polynomial growth of `ζ` and `ζ'` on vertical strips

Applying Mathlib's vertical-strip Phragmén–Lindelöf theorem to
`F(z) = ζ₁(z) (z+2)⁻³` (where `ζ₁(z) = (z-1) ζ(z)` is entire) gives
`‖ζ(σ+iT)‖ ≤ C |T|²` for `1/2 ≤ σ ≤ c`, `|T| ≥ 2`, and Cauchy's estimate
gives the same bound for `ζ'`.
-/

open Real Filter MeasureTheory Complex
open scoped Topology

namespace ZetaStripGrowth

/-- `ζ₁(z) = (z-1) ζ(z)` is `riemannZeta₁`. -/
noncomputable def F (z : ℂ) : ℂ := riemannZeta₁ z * ((z + 2) ^ 3)⁻¹

lemma norm_F_eq (z : ℂ) : ‖F z‖ = ‖riemannZeta₁ z‖ / ‖z + 2‖ ^ 3 := by
  simp only [F, norm_mul, norm_inv, norm_pow]
  field_simp

lemma F_differentiableAt {z : ℂ} (hz : -2 < z.re) : DifferentiableAt ℂ F z := by
  have hne : z + 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold F
  refine DifferentiableAt.mul (differentiable_riemannZeta₁ z) ?_
  refine DifferentiableAt.inv ?_ (pow_ne_zero 3 hne)
  fun_prop

lemma riemannZeta₁_eq_mul {z : ℂ} (hz : z ≠ 1) :
    riemannZeta₁ z = (z - 1) * riemannZeta z := by
  have h := riemannZeta_eq_inv_sub_mul hz
  rw [h]
  field_simp [sub_ne_zero.mpr hz]

lemma norm_eq_re_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- Boundary bound on `Re z = 2`. -/
lemma F_bound_re_two (T : ℝ) : ‖F ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ 2 := by
  set z : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I with hz
  have hzre : z.re = 2 := by simp [hz]
  have hzim : z.im = T := by simp [hz]
  have hzne1 : z ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hzre] at this
  rw [norm_F_eq, riemannZeta₁_eq_mul hzne1, norm_mul]
  have hζ : ‖riemannZeta z‖ ≤ 2 := zeta_re_ge_two_bound (by rw [hzre])
  have hsq1 : ‖z - 1‖ ^ 2 = 1 + T ^ 2 := by
    rw [norm_eq_re_add_im_sq]
    simp [hzre, hzim]
    ring
  have hsq2 : ‖z + 2‖ ^ 2 = 16 + T ^ 2 := by
    rw [norm_eq_re_add_im_sq]
    simp [hzre, hzim]
    ring
  have hb1 : 1 ≤ ‖z + 2‖ := by
    have h2 : 1 ≤ ‖z + 2‖ ^ 2 := by rw [hsq2]; nlinarith [sq_nonneg T]
    nlinarith [norm_nonneg (z + 2)]
  have hdenpos : 0 < ‖z + 2‖ ^ 3 := by positivity
  have hratio : ‖z - 1‖ / ‖z + 2‖ ^ 3 ≤ 1 := by
    rw [div_le_one hdenpos]
    have ha2 : ‖z - 1‖ ^ 2 ≤ (‖z + 2‖ ^ 3) ^ 2 := by
      rw [hsq1]
      have hcube : (‖z + 2‖ ^ 3) ^ 2 = (‖z + 2‖ ^ 2) ^ 3 := by ring
      rw [hcube, hsq2]
      have hb2 : 1 ≤ 16 + T ^ 2 := by nlinarith [sq_nonneg T]
      have hge : 16 + T ^ 2 ≤ (16 + T ^ 2) ^ 3 := by
        have := pow_le_pow_right₀ hb2 (show 1 ≤ 3 by norm_num)
        simpa using this
      nlinarith [sq_nonneg T]
    have h := sq_le_sq.mp ha2
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at h
    exact h
  calc ‖z - 1‖ * ‖riemannZeta z‖ / ‖z + 2‖ ^ 3
      = ‖z - 1‖ / ‖z + 2‖ ^ 3 * ‖riemannZeta z‖ := by ring
    _ ≤ 1 * 2 := by
        apply mul_le_mul hratio hζ (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

/-- Boundary bound on `Re z = -1`. -/
lemma F_bound_re_neg_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ,
    ‖F ((-1 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨C0, hC0pos, hC0⟩ := zeta_neg_one_add_mul_I_bound
  refine ⟨2 * C0, by positivity, fun T => ?_⟩
  set z : ℂ := (-1 : ℂ) + (T : ℂ) * Complex.I with hz
  have hzre : z.re = -1 := by simp [hz]
  have hzim : z.im = T := by simp [hz]
  have hzne1 : z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hzre] at this
    norm_num at this
  rw [norm_F_eq, riemannZeta₁_eq_mul hzne1, norm_mul]
  have hζ : ‖riemannZeta z‖ ≤ C0 * (1 + T ^ 2) := by
    have h := hC0 T
    simpa [hz] using h
  have hsq1 : ‖z - 1‖ ^ 2 = 4 + T ^ 2 := by
    rw [norm_eq_re_add_im_sq]; simp [hzre, hzim]; ring
  have hsq2 : ‖z + 2‖ ^ 2 = 1 + T ^ 2 := by
    rw [norm_eq_re_add_im_sq]; simp [hzre, hzim]; ring
  have hzp : z + 2 ≠ 0 := by
    intro h
    have h2 : (z + 2).re = 0 := by rw [h]; simp
    simp [hzre] at h2
    norm_num at h2
  have hdenpos : 0 < ‖z + 2‖ ^ 3 := pow_pos (norm_pos_iff.mpr hzp) 3
  have hratio : ‖z - 1‖ / ‖z + 2‖ ^ 3 ≤ 2 / (1 + T ^ 2) := by
    rw [div_le_div_iff₀ hdenpos (by positivity)]
    have ha2 : (‖z - 1‖ * (1 + T ^ 2)) ^ 2 ≤ (2 * ‖z + 2‖ ^ 3) ^ 2 := by
      have h1 : (‖z - 1‖ * (1 + T ^ 2)) ^ 2 = ‖z - 1‖ ^ 2 * (1 + T ^ 2) ^ 2 := by ring
      rw [h1, hsq1]
      have hcube : (‖z + 2‖ ^ 3) ^ 2 = (‖z + 2‖ ^ 2) ^ 3 := by ring
      rw [show (2 * ‖z + 2‖ ^ 3) ^ 2 = 4 * (‖z + 2‖ ^ 3) ^ 2 by ring, hcube, hsq2]
      nlinarith [sq_nonneg T]
    have h := sq_le_sq.mp ha2
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
    exact h
  calc ‖z - 1‖ * ‖riemannZeta z‖ / ‖z + 2‖ ^ 3
      = ‖z - 1‖ / ‖z + 2‖ ^ 3 * ‖riemannZeta z‖ := by ring
    _ ≤ 2 / (1 + T ^ 2) * (C0 * (1 + T ^ 2)) := by
        apply mul_le_mul hratio hζ (norm_nonneg _) (by positivity)
    _ = 2 * C0 := by
        have hpos : (1 + T ^ 2) ≠ 0 := by positivity
        field_simp [hpos]

/-- Growth bound of `F` in the strip `-1 < Re z < 2`, in the form required by
`PhragmenLindelof.vertical_strip`. -/
lemma F_growth_O :
    ∃ B : ℝ, 0 ≤ B ∧
      F =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z : ℂ => Real.exp (B * Real.exp ((1 / 2 : ℝ) * |z.im|)) := by
  obtain ⟨B, hBnn, hζ⟩ := zeta_crude_growth
  refine ⟨B + 3, by positivity, ?_⟩
  apply Asymptotics.IsBigO.of_bound 1
  rw [Filter.eventually_inf_principal]
  have hcomp : ∀ᶠ z : ℂ in Filter.comap (abs ∘ Complex.im) Filter.atTop, 1 ≤ |z.im| := by
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨1, fun b hb a ha => ?_⟩
    change 1 ≤ (abs ∘ Complex.im) a
    rw [ha]
    exact hb
  filter_upwards [hcomp] with z hz hzstrip
  simp only [one_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  set t := |z.im| with ht
  have ht2 : (1 / 2 : ℝ) * t = t / 2 := by ring
  rw [ht2]
  have htre1 : -1 ≤ z.re := le_of_lt hzstrip.1
  have htre2 : z.re ≤ 2 := le_of_lt hzstrip.2
  have hzgood : 1 ≤ |z.im| := by rw [← ht]; exact hz
  have hzne1 : z ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    rw [him] at hzgood
    norm_num at hzgood
  have hζz : ‖riemannZeta z‖ ≤ Real.exp (B * Real.exp (t / 2)) := by
    have h := hζ z htre1 htre2 hzgood
    rwa [← ht] at h
  rw [norm_F_eq, riemannZeta₁_eq_mul hzne1]
  rw [norm_mul]
  have hden : 1 ≤ ‖z + 2‖ ^ 3 := by
    have hre2 : 1 ≤ (z + 2).re := by simp; linarith
    have hnorm : 1 ≤ ‖z + 2‖ := by
      have := Complex.re_le_norm (z + 2)
      linarith
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ ‖z + 2‖ ^ 3 := by gcongr
  have hz1 : ‖z - 1‖ ≤ t + 3 := by
    have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ = ‖z + (-1)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by simp
    have h2 : ‖z‖ ≤ |z.re| + |z.im| := by
      calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have h3 : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, htre2⟩
    linarith
  have ht3 : t + 3 ≤ 3 * Real.exp (t / 2) := by
    have := Real.add_one_le_exp (t / 2)
    nlinarith
  have hbound : ‖z - 1‖ * ‖riemannZeta z‖ / ‖z + 2‖ ^ 3 ≤
      (t + 3) * Real.exp (B * Real.exp (t / 2)) := by
    rw [div_le_iff₀ (by positivity)]
    have hA : ‖z - 1‖ * ‖riemannZeta z‖ ≤ (t + 3) * Real.exp (B * Real.exp (t / 2)) := by
      apply mul_le_mul hz1 hζz (norm_nonneg _) (by linarith)
    have hB : (t + 3) * Real.exp (B * Real.exp (t / 2)) ≤
        (t + 3) * Real.exp (B * Real.exp (t / 2)) * ‖z + 2‖ ^ 3 := by
      have hnn : 0 ≤ (t + 3) * Real.exp (B * Real.exp (t / 2)) := by positivity
      exact le_mul_of_one_le_right hnn hden
    exact le_trans hA hB
  refine le_trans hbound ?_
  have hEt : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hlog3 : Real.log 3 ≤ 2 := by
    rw [← Real.log_exp 2]
    apply Real.log_le_log (by norm_num)
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  calc (t + 3) * Real.exp (B * Real.exp (t / 2))
      ≤ (3 * Real.exp (t / 2)) * Real.exp (B * Real.exp (t / 2)) := by
        apply mul_le_mul_of_nonneg_right ht3 (Real.exp_nonneg _)
    _ = Real.exp (Real.log 3 + t / 2) * Real.exp (B * Real.exp (t / 2)) := by
        rw [show (3 : ℝ) * Real.exp (t / 2) = Real.exp (Real.log 3 + t / 2) by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]]
    _ = Real.exp (Real.log 3 + t / 2 + B * Real.exp (t / 2)) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp ((B + 3) * Real.exp (t / 2)) := by
        apply Real.exp_le_exp.mpr
        have h1 : t / 2 ≤ Real.exp (t / 2) := by
          have := Real.add_one_le_exp (t / 2)
          linarith
        nlinarith

/-- Uniform bound for `F` on the closed strip `[-1, 2]` (Phragmén–Lindelöf). -/
theorem F_bound_strip :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → ‖F z‖ ≤ C := by
  obtain ⟨C1, hC1nn, hC1⟩ := F_bound_re_neg_one
  obtain ⟨B, hBnn, hO⟩ := F_growth_O
  refine ⟨max C1 2, le_trans hC1nn (le_max_left _ _), fun z hz1 hz2 => ?_⟩
  have hclosed : IsClosed (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) :=
    isClosed_Icc.preimage Complex.continuous_re
  have hsub : closure (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) ⊆
      Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2 :=
    closure_minimal (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩) hclosed
  have hdiffOn : DifferentiableOn ℂ F (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) := by
    intro w hw
    exact (F_differentiableAt (by linarith [hw.1])).differentiableWithinAt
  have hcontOn : ContinuousOn F (closure (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2)) := by
    have hcont : ContinuousOn F (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) := by
      intro w hw
      exact (F_differentiableAt (by linarith [hw.1])).continuousAt.continuousWithinAt
    exact hcont.mono hsub
  have hfd : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) := ⟨hdiffOn, hcontOn⟩
  have hB : ∃ c < Real.pi / (2 - (-1 : ℝ)), ∃ B' : ℝ,
      F =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2)]
        fun z : ℂ => Real.exp (B' * Real.exp (c * |z.im|)) := by
    refine ⟨1 / 2, ?_, B, hO⟩
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    norm_num
    linarith
  have hbound := PhragmenLindelof.vertical_strip (a := (-1 : ℝ)) (b := 2) (C := max C1 2)
    (f := F) (z := z) hfd hB (fun w hw => ?_) (fun w hw => ?_) hz1 hz2
  · exact hbound
  · have hw' : w = (-1 : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [hw']
    exact le_trans (hC1 w.im) (le_max_left _ _)
  · have hw' : w = (2 : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw]
    rw [hw']
    exact le_trans (F_bound_re_two w.im) (le_max_right _ _)


/-- Polynomial growth of `ζ` on `1/4 ≤ Re s ≤ c`. -/
theorem zeta_growth_of_ge_quarter (c : ℝ) (hc : -1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, -1 ≤ σ → σ ≤ c → ∀ T : ℝ, 5 / 4 ≤ |T| →
      ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * |T| ^ 2 := by
  obtain ⟨C0, hC0nn, hF⟩ := F_bound_strip
  set K : ℝ := 2 * c + 8 with hKdef
  have hKpos : 0 < K := by rw [hKdef]; linarith
  refine ⟨C0 * (27 + K ^ 3) + 4, by positivity, fun σ hσ1 hσ2 T hT => ?_⟩
  set z : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [hz]
  have hzim : z.im = T := by simp [hz]
  have hTpos : 0 < |T| := by linarith
  by_cases hσ2 : σ ≤ 2
  · have hzre1 : -1 ≤ z.re := by rw [hzre]; linarith
    have hzre2 : z.re ≤ 2 := by rw [hzre]; exact hσ2
    have hzne1 : z ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      rw [hzim] at him
      simp at him
      rw [him] at hT
      norm_num at hT
    have hFz := hF z hzre1 hzre2
    rw [norm_F_eq, riemannZeta₁_eq_mul hzne1, norm_mul] at hFz
    have hzp : z + 2 ≠ 0 := by
      intro h
      have h2 : (z + 2).re = 0 := by rw [h]; simp
      simp [hzre] at h2
      linarith [hσ1]
    have hdenpos : 0 < ‖z + 2‖ ^ 3 := pow_pos (norm_pos_iff.mpr hzp) 3
    have hz1ge : |T| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1)
      have him : (z - 1).im = T := by simp [hzim]
      simpa [him] using this
    have hz1pos : 0 < ‖z - 1‖ := lt_of_lt_of_le hTpos hz1ge
    have hz2le : ‖z + 2‖ ≤ K * |T| := by
      have h1 : ‖z + 2‖ ≤ ‖z‖ + 2 := by
        calc ‖z + 2‖ = ‖z + (2 : ℂ)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + 2 := by norm_num
      have h2 : ‖z‖ ≤ |σ| + |T| := by
        calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ = |σ| + |T| := by rw [hzre, hzim]
      have h3 : |σ| ≤ 2 := abs_le.mpr ⟨by linarith, hσ2⟩
      have h4 : |T| + 4 ≤ K * |T| := by
        have hK1 : (5 : ℝ) ≤ K - 1 := by rw [hKdef]; linarith
        have hmul : (5 : ℝ) * (5 / 4) ≤ (K - 1) * |T| :=
          mul_le_mul hK1 hT (by norm_num) (by linarith)
        nlinarith [hTpos]
      have hσT : |σ| + |T| + 2 ≤ |T| + 4 := by linarith
      nlinarith [norm_nonneg z]
    have hζle : ‖riemannZeta z‖ ≤ C0 * ‖z + 2‖ ^ 3 / ‖z - 1‖ := by
      rw [le_div_iff₀ hz1pos]
      have h1 : ‖z - 1‖ * ‖riemannZeta z‖ ≤ C0 * ‖z + 2‖ ^ 3 := by
        have h2 := hFz
        rwa [div_le_iff₀ hdenpos] at h2
      linarith
    have hfinal : ‖riemannZeta z‖ ≤ C0 * (K * |T|) ^ 3 / |T| := by
      refine le_trans hζle ?_
      have hnum : C0 * ‖z + 2‖ ^ 3 ≤ C0 * (K * |T|) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ hC0nn
        exact pow_le_pow_left₀ (norm_nonneg _) hz2le 3
      have hbnonneg : 0 ≤ C0 * (K * |T|) ^ 3 := by positivity
      calc C0 * ‖z + 2‖ ^ 3 / ‖z - 1‖ ≤ C0 * (K * |T|) ^ 3 / ‖z - 1‖ := by
            apply div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ C0 * (K * |T|) ^ 3 / |T| := by
            apply div_le_div_of_nonneg_left hbnonneg hTpos hz1ge
    have hcube : (K * |T|) ^ 3 / |T| = K ^ 3 * |T| ^ 2 := by
      rw [div_eq_iff hTpos.ne']
      ring
    rw [mul_div_assoc, hcube] at hfinal
    calc ‖riemannZeta z‖ ≤ C0 * (K ^ 3 * |T| ^ 2) := hfinal
      _ = C0 * K ^ 3 * |T| ^ 2 := by ring
      _ ≤ (C0 * (27 + K ^ 3) + 4) * |T| ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 0 ≤ C0 * 27 := by positivity
          nlinarith
  · push Not at hσ2
    have hζ : ‖riemannZeta z‖ ≤ 2 := by
      apply zeta_re_ge_two_bound
      rw [hzre]
      linarith
    have hT2 : (1 : ℝ) ≤ |T| ^ 2 := by nlinarith [hT]
    have hC : 2 ≤ (C0 * (27 + K ^ 3) + 4) * |T| ^ 2 := by
      have hC0 := hC0nn
      have hpos : 0 ≤ C0 * (27 + K ^ 3) := by positivity
      nlinarith [hT2, hpos]
    rw [hz]
    exact le_trans hζ hC

/-- Polynomial growth of `ζ'` on `1/4 ≤ Re s ≤ c`, by Cauchy's estimate. -/
theorem zeta_deriv_growth_of_ge_quarter (c : ℝ) (hc : 1 / 4 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ c → ∀ T : ℝ, 3 / 2 ≤ |T| →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * |T| ^ 2 := by
  obtain ⟨C1, hC1pos, hζ⟩ := zeta_growth_of_ge_quarter (c + 1 / 4) (by linarith)
  refine ⟨64 * C1 + 1, by positivity, fun σ hσ1 hσ2 T hT => ?_⟩
  set z : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I with hz
  have hzre : z.re = σ := by simp [hz]
  have hzim : z.im = T := by simp [hz]
  have hTpos : 0 < |T| := by linarith
  set R : ℝ := 1 / 4 with hRdef
  have hRpos : 0 < R := by rw [hRdef]; norm_num
  -- ζ is analytic on the ball of radius R around z
  have hdist1 : ∀ w : ℂ, ‖w - z‖ < R → w ≠ 1 := by
    intro w hw h
    subst h
    have hge : |T| ≤ ‖(1 : ℂ) - z‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - z)
      have him : ((1 : ℂ) - z).im = -T := by simp [hzim]
      simpa [him, abs_neg] using this
    have hlt : ‖(1 : ℂ) - z‖ < R := by
      simpa [norm_sub_rev] using hw
    rw [hRdef] at hlt
    linarith
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball z R) := by
    constructor
    · intro w hw
      have hw' : ‖w - z‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwne : w ≠ 1 := hdist1 w hw'
      exact (differentiableAt_riemannZeta hwne).differentiableWithinAt
    · have hcont : ContinuousOn riemannZeta {1}ᶜ := differentiableOn_riemannZeta.continuousOn
      rw [closure_ball z (by positivity : R ≠ 0)]
      apply hcont.mono
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      subst h
      have hlt := Metric.mem_closedBall.mp hw
      have hge : |T| ≤ ‖(1 : ℂ) - z‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) - z)
        have him : ((1 : ℂ) - z).im = -T := by simp [hzim]
        simpa [him, abs_neg] using this
      have hlt' : ‖(1 : ℂ) - z‖ ≤ R := by
        simpa [dist_eq_norm, norm_sub_rev] using hlt
      rw [hRdef] at hlt'
      linarith
  have hsphere : ∀ w ∈ Metric.sphere z R, ‖riemannZeta w‖ ≤ 16 * C1 * |T| ^ 2 := by
    intro w hw
    have hdist : ‖w - z‖ = R := by
      simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
    have hre : |w.re - σ| ≤ R := by
      have := Complex.abs_re_le_norm (w - z)
      have h1 : (w - z).re = w.re - σ := by simp [hzre]
      rw [h1] at this
      rw [hdist] at this
      exact this
    have him : |w.im - T| ≤ R := by
      have := Complex.abs_im_le_norm (w - z)
      have h1 : (w - z).im = w.im - T := by simp [hzim]
      rw [h1] at this
      rw [hdist] at this
      exact this
    have hwre1 : (-1 : ℝ) ≤ w.re := by
      have := (abs_le.mp hre).1
      rw [hRdef] at this
      linarith
    have hwre2 : w.re ≤ c + 1 / 4 := by
      have := (abs_le.mp hre).2
      rw [hRdef] at this
      linarith
    have hwim1 : (5 / 4 : ℝ) ≤ |w.im| := by
      have h2 : |T| - |w.im| ≤ |w.im - T| := by
        have := abs_sub_abs_le_abs_sub T w.im
        simpa [abs_sub_comm] using this
      have h3 : |T| - R ≤ |w.im| := by linarith
      rw [hRdef] at h3
      linarith
    have hwim2 : |w.im| ≤ 2 * |T| := by
      have := abs_add_le T (w.im - T)
      have h2 : T + (w.im - T) = w.im := by ring
      rw [h2] at this
      rw [hRdef] at him
      linarith [hT]
    have hζw' := hζ w.re hwre1 hwre2 w.im hwim1
    have heq : ((w.re : ℂ) + (w.im : ℂ) * Complex.I) = w := Complex.re_add_im w
    rw [heq] at hζw'
    have hζw : ‖riemannZeta w‖ ≤ C1 * |w.im| ^ 2 := hζw'
    calc ‖riemannZeta w‖ ≤ C1 * |w.im| ^ 2 := hζw
      _ ≤ C1 * (2 * |T|) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hC1pos.le
          exact pow_le_pow_left₀ (abs_nonneg _) hwim2 2
      _ = 4 * C1 * |T| ^ 2 := by ring
      _ ≤ 16 * C1 * |T| ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [hC1pos.le]
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := riemannZeta)
    (c := z) (R := R) (C := 16 * C1 * |T| ^ 2) hRpos hd hsphere
  have hRval : R = 1 / 4 := rfl
  rw [hRval] at hcauchy
  have hdiv : 16 * C1 * |T| ^ 2 / (1 / 4 : ℝ) = 64 * C1 * |T| ^ 2 := by ring
  rw [hdiv] at hcauchy
  have hbound : 64 * C1 * |T| ^ 2 ≤ (64 * C1 + 1) * |T| ^ 2 := by
    have hT2 : 0 ≤ |T| ^ 2 := by positivity
    nlinarith [hC1pos]
  exact le_trans hcauchy hbound

/-- Polynomial growth of `ζ` on the strip `1/2 ≤ Re s ≤ c`. -/
theorem zeta_strip_growth (c : ℝ) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c → ∀ T : ℝ, 2 ≤ |T| →
      ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * |T| ^ 2 := by
  obtain ⟨C, hCpos, h⟩ := zeta_growth_of_ge_quarter c (by linarith)
  exact ⟨C, hCpos, fun σ h1 h2 T hT => h σ (by linarith) h2 T (by linarith)⟩

/-- Polynomial growth of `ζ'` on the strip `1/2 ≤ Re s ≤ c`. -/
theorem zeta_deriv_strip_growth (c : ℝ) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c → ∀ T : ℝ, 2 ≤ |T| →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C * |T| ^ 2 := by
  obtain ⟨C, hCpos, h⟩ := zeta_deriv_growth_of_ge_quarter c (by linarith)
  exact ⟨C, hCpos, fun σ h1 h2 T hT => h σ (by linarith) h2 T (by linarith)⟩

end ZetaStripGrowth
