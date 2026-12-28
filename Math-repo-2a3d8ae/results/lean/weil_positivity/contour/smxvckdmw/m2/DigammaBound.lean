import Main
import GaussDigammaProof

open Complex Real Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace WeilReflect

noncomputable section

lemma abs_exp_sub_one_le_mul_exp_abs (a : ℝ) :
    |Real.exp a - 1| ≤ 2 * |a| * Real.exp |a| := by
  by_cases h : |a| ≤ 1
  · have h1 := Real.abs_exp_sub_one_le h
    have h2 : |a| ≤ |a| * Real.exp |a| := by
      have := Real.one_le_exp (abs_nonneg a)
      nlinarith [abs_nonneg a]
    nlinarith [abs_nonneg a]
  · push Not at h
    have h1 : |Real.exp a - 1| ≤ Real.exp |a| + 1 := by
      rw [abs_le]
      have hle : Real.exp a ≤ Real.exp |a| := Real.exp_le_exp.mpr (le_abs_self a)
      have hpos : 0 < Real.exp a := Real.exp_pos a
      constructor <;> linarith
    have h3 : Real.exp |a| + 1 ≤ 2 * Real.exp |a| := by
      have := Real.one_le_exp (abs_nonneg a)
      linarith
    have h4 : 1 ≤ |a| := by linarith
    calc |Real.exp a - 1| ≤ Real.exp |a| + 1 := h1
      _ ≤ 2 * Real.exp |a| := h3
      _ ≤ 2 * |a| * Real.exp |a| := by
          have := Real.exp_pos |a|
          nlinarith

/-- `‖exp w - 1‖ ≤ 4 ‖w‖ exp |Re w|`. -/
lemma norm_exp_sub_one_le_mul_exp_abs_re (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ 4 * ‖w‖ * Real.exp |w.re| := by
  have hdecomp : Complex.exp w - 1 =
      (Complex.exp (w.re : ℂ)) * (Complex.exp (((w.im : ℂ) * Complex.I)) - 1)
        + (Complex.exp (w.re : ℂ) - 1) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos w, Complex.exp_mul_I]
    ring
  have hexp_im : ‖Complex.exp (((w.im : ℂ) * Complex.I)) - 1‖ ≤ |w.im| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := w.im)
    rw [show (w.im : ℂ) * Complex.I = Complex.I * (w.im : ℂ) by ring]
    simpa [Complex.norm_real, Real.norm_eq_abs] using h
  have hexp_re_norm : ‖Complex.exp (w.re : ℂ)‖ = Real.exp w.re := by
    rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hsub : ‖Complex.exp (w.re : ℂ) - 1‖ = |Real.exp w.re - 1| := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hstep1 : ‖Complex.exp w - 1‖ ≤
      Real.exp w.re * |w.im| + 2 * |w.re| * Real.exp |w.re| := by
    rw [hdecomp]
    calc ‖Complex.exp (w.re : ℂ) * (Complex.exp ((w.im : ℂ) * Complex.I) - 1) +
          (Complex.exp (w.re : ℂ) - 1)‖
        ≤ ‖Complex.exp (w.re : ℂ) * (Complex.exp ((w.im : ℂ) * Complex.I) - 1)‖ +
            ‖Complex.exp (w.re : ℂ) - 1‖ := norm_add_le _ _
      _ = ‖Complex.exp (w.re : ℂ)‖ * ‖Complex.exp ((w.im : ℂ) * Complex.I) - 1‖ +
            ‖Complex.exp (w.re : ℂ) - 1‖ := by rw [norm_mul]
      _ ≤ Real.exp w.re * |w.im| + 2 * |w.re| * Real.exp |w.re| := by
          rw [hexp_re_norm, hsub]
          exact add_le_add (mul_le_mul_of_nonneg_left hexp_im (Real.exp_pos _).le)
            (abs_exp_sub_one_le_mul_exp_abs w.re)
  have hre_le : Real.exp w.re ≤ Real.exp |w.re| := Real.exp_le_exp.mpr (le_abs_self _)
  have him_le : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hre_le_norm : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hnn : 0 ≤ Real.exp |w.re| := (Real.exp_pos _).le
  calc ‖Complex.exp w - 1‖
      ≤ Real.exp w.re * |w.im| + 2 * |w.re| * Real.exp |w.re| := hstep1
    _ ≤ Real.exp |w.re| * ‖w‖ + 2 * ‖w‖ * Real.exp |w.re| := by
        have hb1 : Real.exp w.re * |w.im| ≤ Real.exp |w.re| * ‖w‖ :=
          mul_le_mul hre_le him_le (abs_nonneg _) hnn
        have hb2 : |w.re| * Real.exp |w.re| ≤ ‖w‖ * Real.exp |w.re| :=
          mul_le_mul_of_nonneg_right hre_le_norm hnn
        nlinarith
    _ = 3 * ‖w‖ * Real.exp |w.re| := by ring
    _ ≤ 4 * ‖w‖ * Real.exp |w.re| := by
        have : 0 ≤ ‖w‖ * Real.exp |w.re| := mul_nonneg (norm_nonneg _) hnn
        nlinarith

end

end WeilReflect

namespace WeilReflect

open Complex Real Filter MeasureTheory
open scoped Topology BigOperators ContDiff

noncomputable section

lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ne_of_gt hx)]
  rw [Complex.norm_exp]
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  rw [hlog, Complex.mul_re]
  simp [Real.rpow_def_of_pos hx]

lemma neg_log_le_four_mul_one_sub {x : ℝ} (hx : 1 / 4 ≤ x) (hx1 : x ≤ 1) :
    -Real.log x ≤ 4 * (1 - x) := by
  have hxpos : 0 < x := by linarith
  have hpos : 0 < 1 / x := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  simp only [one_div] at h
  rw [Real.log_inv] at h
  have hle : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [hle] at h
  have hxinv : 1 / x ≤ 4 := by
    rw [div_le_iff₀ hxpos]; linarith
  have hxinv' : x⁻¹ ≤ 4 := by simpa [one_div] using hxinv
  calc -Real.log x ≤ (1 - x) / x := h
    _ = (1 - x) * x⁻¹ := by ring
    _ ≤ (1 - x) * 4 := mul_le_mul_of_nonneg_left hxinv' (by linarith)
    _ = 4 * (1 - x) := by ring

/-- For `Re s = σ ∈ [a,b]` with `a > 0` and `|t| ≥ 2`,
`‖ψ(σ+it)‖ ≤ C √|t|`. -/
theorem norm_digamma_le_sqrt {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ |t| → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Real.sqrt |t| := by
  set K : ℝ := max |a - 1| |b - 1| with hKdef
  have hKnn : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  have hKbound : ∀ σ : ℝ, a ≤ σ → σ ≤ b → |σ - 1| ≤ K := by
    intro σ hσa hσb
    rw [abs_le]
    constructor
    · have h1 : -|a - 1| ≤ a - 1 := neg_abs_le (a - 1)
      have h2 : |a - 1| ≤ K := le_max_left _ _
      linarith
    · have h1 : b - 1 ≤ |b - 1| := le_abs_self (b - 1)
      have h2 : |b - 1| ≤ K := le_max_right _ _
      linarith
  -- constants
  set K2 : ℝ := 16 * (K + 1) * Real.exp (4 * K) with hK2def
  have hK2nn : 0 ≤ K2 := by
    have : 0 ≤ K + 1 := by linarith
    positivity
  refine ⟨|Real.eulerMascheroniConstant| + 2 * (1 + 1 / a) + K2, by positivity, ?_⟩
  intro t ht σ hσa hσb
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hs_pos : 0 < s.re := by rw [hsre]; linarith
  -- split point
  set x0 : ℝ := 1 - 1 / Real.sqrt (|t| + 1) with hx0def
  have htpos : 0 < |t| := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt (|t| + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simp
  have hsqrtpos : 0 < Real.sqrt (|t| + 1) := Real.sqrt_pos.mpr (by positivity)
  have hr_le_one : 1 / Real.sqrt (|t| + 1) ≤ 1 := by
    rw [div_le_one hsqrtpos]; exact hsqrt1
  have hx0_lt1 : x0 < 1 := by
    dsimp [x0]
    have : 0 < 1 / Real.sqrt (|t| + 1) := by positivity
    linarith
  have hx0_nonneg : 0 ≤ x0 := by
    dsimp [x0]; linarith
  have hx0_ge : (1 / 4 : ℝ) ≤ x0 := by
    dsimp [x0]
    have hsq : Real.sqrt (|t| + 1) ^ 2 = |t| + 1 := Real.sq_sqrt (by positivity)
    have hsqrt3 : 4 ≤ 3 * Real.sqrt (|t| + 1) := by
      have hsnn : 0 ≤ Real.sqrt (|t| + 1) := Real.sqrt_nonneg _
      nlinarith [ht]
    have hle : 1 / Real.sqrt (|t| + 1) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hsqrtpos (by norm_num)]
      linarith
    linarith
  -- the integrand
  set f : ℝ → ℂ := fun x : ℝ => (1 - (x : ℂ) ^ (s - 1)) / (1 - (x : ℂ)) with hfdef
  have hint_f : IntegrableOn f (Set.Ioo 0 1) := by
    simpa [f] using GaussProof.integrableOn_one_sub_cpow_div s hs_pos
  -- Region 1: x ∈ (0,x0]
  have hreg1 : ∀ x ∈ Set.uIoc (0 : ℝ) x0,
      ‖f x‖ ≤ Real.sqrt (|t| + 1) * (1 + x ^ (a - 1)) := by
    intro x hx
    rw [Set.uIoc_of_le hx0_nonneg] at hx
    obtain ⟨hxpos, hxx0⟩ := hx
    have hxle1 : x ≤ 1 := le_trans hxx0 hx0_lt1.le
    have hdenpos : 0 < 1 - x := by linarith
    have hden : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenpos]
    have hnum : ‖(1 : ℂ) - (x : ℂ) ^ (s - 1)‖ ≤ 1 + x ^ (a - 1) := by
      calc ‖(1 : ℂ) - (x : ℂ) ^ (s - 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ) ^ (s - 1)‖ := norm_sub_le _ _
        _ = 1 + x ^ ((s - 1).re) := by
            rw [norm_ofReal_cpow hxpos, norm_one]
        _ ≤ 1 + x ^ (a - 1) := by
            have hexp : a - 1 ≤ (s - 1).re := by
              simp [hsre]; linarith
            have hle := Real.rpow_le_rpow_of_exponent_ge hxpos hxle1 hexp
            linarith
    have hinv : 1 / (1 - x) ≤ Real.sqrt (|t| + 1) := by
      rw [div_le_iff₀ hdenpos]
      have hge : 1 / Real.sqrt (|t| + 1) ≤ 1 - x := by
        have : x ≤ 1 - 1 / Real.sqrt (|t| + 1) := by simpa [x0] using hxx0
        linarith
      have hmul := mul_le_mul_of_nonneg_left hge hsqrtpos.le
      rw [mul_one_div_cancel hsqrtpos.ne'] at hmul
      linarith
    calc ‖f x‖ = ‖(1 : ℂ) - (x : ℂ) ^ (s - 1)‖ / ‖(1 : ℂ) - (x : ℂ)‖ := by
          rw [hfdef]; exact norm_div _ _
      _ ≤ (1 + x ^ (a - 1)) / (1 - x) := by
          rw [hden]; exact div_le_div_of_nonneg_right hnum hdenpos.le
      _ = (1 + x ^ (a - 1)) * (1 / (1 - x)) := by ring
      _ ≤ (1 + x ^ (a - 1)) * Real.sqrt (|t| + 1) := by
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = Real.sqrt (|t| + 1) * (1 + x ^ (a - 1)) := by ring
  -- Region 2: x ∈ (x0,1]
  have hreg2 : ∀ x ∈ Set.uIoc x0 1, ‖f x‖ ≤ K2 * |t| := by
    intro x hx
    rw [Set.uIoc_of_le hx0_lt1.le] at hx
    obtain ⟨hxx0, hxle1⟩ := hx
    by_cases hxone : x = 1
    · subst hxone
      have hz : (1 : ℂ) ^ (s - 1) = 1 := by
        rw [Complex.cpow_def_of_ne_zero (by norm_num : (1 : ℂ) ≠ 0)]
        simp
      have hf0 : f 1 = 0 := by
        rw [hfdef]
        simp [hz]
      rw [hf0, norm_zero]
      exact mul_nonneg hK2nn (abs_nonneg t)
    · have hxlt1 : x < 1 := lt_of_le_of_ne hxle1 hxone
      have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 4) (le_trans hx0_ge hxx0.le)
      have hdenpos : 0 < 1 - x := by linarith
      -- logarithm bound
      have hneglog : -Real.log x ≤ 4 * (1 - x) := by
        apply neg_log_le_four_mul_one_sub _ hxlt1.le
        exact le_trans hx0_ge hxx0.le
      have hlogabs : ‖(Real.log x : ℂ)‖ = -Real.log x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (Real.log_neg hxpos hxlt1)]
      -- the exponent
      set w : ℂ := (Real.log x : ℂ) * (s - 1) with hwdef
      have hcp : (x : ℂ) ^ (s - 1) = Complex.exp w := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ne_of_gt hxpos)]
        congr 1
        have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hxpos.le).symm
        rw [hlog, ← hwdef]
      have hwnorm : ‖w‖ ≤ 4 * (1 - x) * (K + |t|) := by
        rw [hwdef, norm_mul, hlogabs]
        have hsnorm : ‖s - 1‖ ≤ K + |t| := by
          have hdecomp : s - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
            rw [hsdef]; push_cast; ring
          rw [hdecomp]
          calc ‖((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖
              ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |σ - 1| + |t| := by
                rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_real,
                  Complex.norm_I, mul_one, Real.norm_eq_abs]
            _ ≤ K + |t| := by linarith [hKbound σ hσa hσb]
        calc (-Real.log x) * ‖s - 1‖
            ≤ (4 * (1 - x)) * (K + |t|) := by
              apply mul_le_mul hneglog hsnorm (norm_nonneg _) (by positivity)
          _ = 4 * (1 - x) * (K + |t|) := by ring
      have hwre : |w.re| ≤ 4 * K := by
        rw [hwdef, Complex.mul_re]
        have hre : (Real.log x : ℂ).re * (s - 1).re - (Real.log x : ℂ).im * (s - 1).im
            = Real.log x * (σ - 1) := by
          simp [hsre]
        rw [hre, abs_mul]
        have hlogabs2 : |Real.log x| = -Real.log x := abs_of_neg (Real.log_neg hxpos hxlt1)
        rw [hlogabs2]
        have hsig := hKbound σ hσa hσb
        have h1 : (-Real.log x) * |σ - 1| ≤ (4 * (1 - x)) * K := by
          apply mul_le_mul hneglog hsig (abs_nonneg _) (by positivity)
        have h2 : 4 * (1 - x) * K ≤ 4 * K := by
          have : 0 ≤ K := hKnn
          nlinarith [hdenpos]
        linarith
      have hexp_le : Real.exp |w.re| ≤ Real.exp (4 * K) := Real.exp_le_exp.mpr hwre
      have hnum : ‖(1 : ℂ) - (x : ℂ) ^ (s - 1)‖ ≤ K2 * |t| * (1 - x) := by
        rw [hcp, ← norm_sub_rev]
        have h1 : ‖Complex.exp w - 1‖ ≤ 4 * ‖w‖ * Real.exp |w.re| :=
          norm_exp_sub_one_le_mul_exp_abs_re w
        have hK1 : 0 ≤ K + 1 := by linarith
        calc ‖Complex.exp w - 1‖
            ≤ 4 * ‖w‖ * Real.exp |w.re| := h1
          _ ≤ 4 * (4 * (1 - x) * (K + |t|)) * Real.exp (4 * K) := by
              have hwn : 4 * ‖w‖ ≤ 4 * (4 * (1 - x) * (K + |t|)) := by
                have := mul_le_mul_of_nonneg_left hwnorm (show (0:ℝ) ≤ 4 by norm_num)
                linarith
              have h4 : 0 ≤ 4 * ‖w‖ := by positivity
              have halg : 4 * ‖w‖ * Real.exp |w.re| ≤ 4 * ‖w‖ * Real.exp (4 * K) :=
                mul_le_mul_of_nonneg_left hexp_le h4
              have hstep2 : 4 * ‖w‖ * Real.exp (4 * K) ≤
                  4 * (4 * (1 - x) * (K + |t|)) * Real.exp (4 * K) :=
                mul_le_mul_of_nonneg_right hwn (Real.exp_pos _).le
              linarith
          _ ≤ 4 * (4 * (1 - x) * ((K + 1) * |t|)) * Real.exp (4 * K) := by
              have hle2 : K + |t| ≤ (K + 1) * |t| := by nlinarith [ht, abs_nonneg t]
              have hxx : 0 ≤ 4 * (1 - x) := by positivity
              have hstep : 4 * (1 - x) * (K + |t|) ≤ 4 * (1 - x) * ((K + 1) * |t|) :=
                mul_le_mul_of_nonneg_left hle2 hxx
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by norm_num))
                (Real.exp_pos _).le
          _ = K2 * |t| * (1 - x) := by
              dsimp [K2]; ring
      have hden : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
        rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenpos]
      calc ‖f x‖ = ‖(1 : ℂ) - (x : ℂ) ^ (s - 1)‖ / ‖(1 : ℂ) - (x : ℂ)‖ := by
            rw [hfdef]; exact norm_div _ _
        _ ≤ (K2 * |t| * (1 - x)) / (1 - x) := by
            rw [hden]; exact div_le_div_of_nonneg_right hnum hdenpos.le
        _ = K2 * |t| := by field_simp
  -- splitting the integral
  have hInt1 : IntervalIntegrable f volume 0 x0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (f := f) (a := 0) (b := x0) hx0_nonneg]
    exact hint_f.mono_set (fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hx0_lt1.le⟩)
  have hInt2 : IntervalIntegrable f volume x0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (f := f) (a := x0) (b := 1) hx0_lt1.le]
    exact hint_f.mono_set (fun z hz => ⟨lt_of_le_of_lt hx0_nonneg hz.1, hz.2⟩)
  have hsplit : (∫ x in (0 : ℝ)..1, f x) = (∫ x in (0 : ℝ)..x0, f x) + ∫ x in x0..1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
  -- bound the two pieces
  have hbd1 : ‖∫ x in (0 : ℝ)..x0, f x‖ ≤
      Real.sqrt (|t| + 1) * (x0 + x0 ^ a / a) := by
    have hmaj : IntervalIntegrable (fun x : ℝ => Real.sqrt (|t| + 1) * (1 + x ^ (a - 1)))
        volume 0 x0 := by
      have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (a - 1)) volume 0 x0 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
      exact (intervalIntegrable_const.add hrpow).const_mul _
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hx0_nonneg
      (g := fun x : ℝ => Real.sqrt (|t| + 1) * (1 + x ^ (a - 1)))
      (Eventually.of_forall fun x hx => hreg1 x (by
        rw [Set.uIoc_of_le hx0_nonneg]; exact hx))
      hmaj
    have hcalc : (∫ x in (0 : ℝ)..x0, Real.sqrt (|t| + 1) * (1 + x ^ (a - 1)))
        = Real.sqrt (|t| + 1) * (x0 + x0 ^ a / a) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (a - 1)) volume 0 x0 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
      rw [intervalIntegral.integral_add intervalIntegrable_const hrpow]
      have hconst : (∫ x in (0 : ℝ)..x0, (1 : ℝ)) = x0 := by simp
      rw [hconst, integral_rpow (Or.inl (by linarith : -1 < a - 1))]
      have hzero : (0 : ℝ) ^ a = 0 := Real.zero_rpow (ne_of_gt ha)
      rw [show a - 1 + 1 = a by ring, hzero]
      ring
    rw [← hcalc]
    exact hbound
  have hbd2 : ‖∫ x in x0..1, f x‖ ≤ K2 * Real.sqrt |t| := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x0) (b := 1) (C := K2 * |t|) (f := f)
      (fun x hx => hreg2 x hx)
    have hlen : |(1 : ℝ) - x0| = 1 / Real.sqrt (|t| + 1) := by
      rw [show (1 : ℝ) - x0 = 1 / Real.sqrt (|t| + 1) by dsimp [x0]; ring]
      exact abs_of_pos (by positivity)
    have hstep : K2 * |t| * |(1 : ℝ) - x0| ≤ K2 * Real.sqrt |t| := by
      rw [hlen]
      have hmul : K2 * |t| * (1 / Real.sqrt (|t| + 1)) = K2 * (|t| / Real.sqrt (|t| + 1)) := by ring
      rw [hmul]
      apply mul_le_mul_of_nonneg_left _ hK2nn
      rw [div_le_iff₀ hsqrtpos]
      have hsq1 : Real.sqrt |t| ^ 2 = |t| := Real.sq_sqrt htpos.le
      have hsq2 : Real.sqrt (|t| + 1) ^ 2 = |t| + 1 := Real.sq_sqrt (by positivity)
      have hnn1 : 0 ≤ Real.sqrt |t| := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt (|t| + 1) := Real.sqrt_nonneg _
      nlinarith [htpos, hsq1, hsq2]
    calc ‖∫ x in x0..1, f x‖ ≤ K2 * |t| * |(1 : ℝ) - x0| := hbound
      _ ≤ K2 * Real.sqrt |t| := hstep
  -- assemble
  have hsq_le : Real.sqrt (|t| + 1) ≤ 2 * Real.sqrt |t| := by
    have h1 : Real.sqrt (|t| + 1) ≤ Real.sqrt (2 * |t|) := by
      apply Real.sqrt_le_sqrt
      linarith [ht]
    have h2 : Real.sqrt (2 * |t|) = Real.sqrt 2 * Real.sqrt |t| := Real.sqrt_mul (by norm_num) _
    have h3 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    rw [h2] at h1
    nlinarith [Real.sqrt_nonneg |t|]
  have hx0a_le : x0 ^ a ≤ 1 := by
    rw [Real.rpow_def_of_pos (by linarith [hx0_ge] : 0 < x0)]
    have hlog : Real.log x0 ≤ 0 := Real.log_nonpos hx0_nonneg hx0_lt1.le
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hbd1' : ‖∫ x in (0 : ℝ)..x0, f x‖ ≤ 2 * (1 + 1 / a) * Real.sqrt |t| := by
    calc ‖∫ x in (0 : ℝ)..x0, f x‖
        ≤ Real.sqrt (|t| + 1) * (x0 + x0 ^ a / a) := hbd1
      _ ≤ (2 * Real.sqrt |t|) * (1 + 1 / a) := by
          apply mul_le_mul hsq_le ?_ ?_ (by positivity)
          · have : x0 ^ a / a ≤ 1 / a := by
              apply div_le_div_of_nonneg_right hx0a_le ha.le
            linarith [hx0_lt1.le]
          · positivity
      _ = 2 * (1 + 1 / a) * Real.sqrt |t| := by ring
  have hint_bound : ‖∫ x in (0 : ℝ)..1, f x‖
      ≤ (2 * (1 + 1 / a) + K2) * Real.sqrt |t| := by
    rw [hsplit]
    calc ‖(∫ x in (0 : ℝ)..x0, f x) + ∫ x in x0..1, f x‖
        ≤ ‖∫ x in (0 : ℝ)..x0, f x‖ + ‖∫ x in x0..1, f x‖ := norm_add_le _ _
      _ ≤ 2 * (1 + 1 / a) * Real.sqrt |t| + K2 * Real.sqrt |t| := add_le_add hbd1' hbd2
      _ = (2 * (1 + 1 / a) + K2) * Real.sqrt |t| := by ring
  have hsqrt_ge_one : 1 ≤ Real.sqrt |t| := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  calc ‖Complex.digamma s‖
      = ‖-(Real.eulerMascheroniConstant : ℂ) + ∫ x in (0 : ℝ)..1, f x‖ := by
          rw [GaussProof.digamma_eq_integral hs_pos]
      _ ≤ ‖-(Real.eulerMascheroniConstant : ℂ)‖ + ‖∫ x in (0 : ℝ)..1, f x‖ := norm_add_le _ _
      _ = |Real.eulerMascheroniConstant| + ‖∫ x in (0 : ℝ)..1, f x‖ := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |Real.eulerMascheroniConstant| + (2 * (1 + 1 / a) + K2) * Real.sqrt |t| := by
          linarith [hint_bound]
      _ ≤ (|Real.eulerMascheroniConstant| + 2 * (1 + 1 / a) + K2) * Real.sqrt |t| := by
          have hγ : 0 ≤ |Real.eulerMascheroniConstant| := abs_nonneg _
          have : |Real.eulerMascheroniConstant| ≤ |Real.eulerMascheroniConstant| * Real.sqrt |t| := by
            nlinarith [hsqrt_ge_one, hγ]
          nlinarith

open Complex Real Filter MeasureTheory
open scoped Topology BigOperators ContDiff

noncomputable section

lemma digamma_add_nat (s : ℂ) (N : ℕ)
    (h : ∀ k : ℕ, k ≤ N → ∀ m : ℕ, s + (k : ℂ) ≠ -(m : ℂ)) :
    Complex.digamma (s + (N : ℂ)) =
      Complex.digamma s + ∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
      have ih' := ih (fun k hk => h k (le_trans hk (Nat.le_succ N)))
      have hN : ∀ m : ℕ, s + (N : ℂ) ≠ -(m : ℂ) := h N (Nat.le_succ N)
      have hstep : Complex.digamma (s + ((N + 1 : ℕ) : ℂ)) =
          Complex.digamma (s + (N : ℂ)) + (s + (N : ℂ))⁻¹ := by
        have harg : s + ((N + 1 : ℕ) : ℂ) = (s + (N : ℂ)) + 1 := by push_cast; ring
        rw [harg, Complex.digamma_apply_add_one (s + (N : ℂ)) hN]
      rw [hstep, ih', Finset.sum_range_succ]
      ring

/-- Digamma bound on any compact `Re`-interval, at heights `|t| ≥ 2`. -/
theorem norm_digamma_le_sqrt' {a b : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ |t| → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Real.sqrt |t| := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 - a)
  have haN : 0 < a + N := by
    have hNreal : (1 - a : ℝ) ≤ (N : ℝ) := hN
    linarith
  obtain ⟨C1, hC1nn, hC1⟩ := norm_digamma_le_sqrt (a := a + N) (b := b + N) haN
  refine ⟨C1 + (N : ℝ) / 2, by positivity, ?_⟩
  intro t ht σ hσa hσb
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsim : s.im = t := by simp [hsdef]
  have hsre : s.re = σ := by simp [hsdef]
  have hnotint : ∀ k : ℕ, k ≤ N → ∀ m : ℕ, s + (k : ℂ) ≠ -(m : ℂ) := by
    intro k hk m heq
    have him := congrArg Complex.im heq
    have hzero : (s + (k : ℂ)).im = 0 := by simp [him]
    have : (s + (k : ℂ)).im = t := by simp [hsim]
    rw [this] at hzero
    have htpos : 0 < |t| := by linarith
    have : t = 0 := hzero
    rw [this] at htpos
    simp at htpos
  have hshift := digamma_add_nat s N hnotint
  have hψeq : Complex.digamma s =
      Complex.digamma (s + (N : ℂ)) - ∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹ := by
    rw [hshift]; ring
  have hsN : s + (N : ℂ) = ((σ + N : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    rw [hsdef]; push_cast; ring
  have hbound1 : ‖Complex.digamma (s + (N : ℂ))‖ ≤ C1 * Real.sqrt |t| := by
    rw [hsN]
    exact hC1 t ht (σ + N) (by linarith) (by linarith)
  have hsum_norm : ‖∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹‖ ≤ (N : ℝ) / 2 := by
    calc ‖∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹‖
        ≤ ∑ k ∈ Finset.range N, ‖(s + (k : ℂ))⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : ‖s + (k : ℂ)‖ ≥ |t| := by
            have him : (s + (k : ℂ)).im = t := by simp [hsim]
            calc |t| = |(s + (k : ℂ)).im| := by rw [him]
              _ ≤ ‖s + (k : ℂ)‖ := Complex.abs_im_le_norm _
          have hhalf : 1 / |t| ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < |t|) (by norm_num)]
            linarith
          have h1 : 1 / ‖s + (k : ℂ)‖ ≤ 1 / |t| :=
            div_le_div_of_nonneg_left zero_le_one (by linarith : (0 : ℝ) < |t|) hk'
          rw [norm_inv, ← one_div]
          exact le_trans h1 hhalf
      _ = (N : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsqrt_ge_one : 1 ≤ Real.sqrt |t| := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hsum_le : ‖∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹‖ ≤ ((N : ℝ) / 2) * Real.sqrt |t| := by
    have hNnn : 0 ≤ (N : ℝ) / 2 := by positivity
    calc ‖∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹‖ ≤ (N : ℝ) / 2 := hsum_norm
      _ ≤ ((N : ℝ) / 2) * Real.sqrt |t| := by
          nlinarith [hsqrt_ge_one, hNnn]
  calc ‖Complex.digamma s‖
      = ‖Complex.digamma (s + (N : ℂ)) - ∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹‖ := by
          rw [hψeq]
    _ ≤ ‖Complex.digamma (s + (N : ℂ))‖ + ‖∑ k ∈ Finset.range N, (s + (k : ℂ))⁻¹‖ :=
        norm_sub_le _ _
    _ ≤ C1 * Real.sqrt |t| + ((N : ℝ) / 2) * Real.sqrt |t| := add_le_add hbound1 hsum_le
    _ = (C1 + (N : ℝ) / 2) * Real.sqrt |t| := by ring


lemma normSq_sin_eq (z : ℂ) : Complex.normSq (Complex.sin z) =
    Real.sin z.re ^ 2 * Real.cosh z.im ^ 2 + Real.cos z.re ^ 2 * Real.sinh z.im ^ 2 := by
  rw [Complex.sin_eq]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  ring

lemma normSq_cos_eq (z : ℂ) : Complex.normSq (Complex.cos z) =
    Real.cos z.re ^ 2 * Real.cosh z.im ^ 2 + Real.sin z.re ^ 2 * Real.sinh z.im ^ 2 := by
  rw [Complex.cos_eq]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  ring

lemma exp_div_four_le_sinh_abs {y : ℝ} (h : 1 ≤ |y|) :
    Real.exp |y| / 4 ≤ Real.sinh |y| := by
  have h2 : (2 : ℝ) ≤ Real.exp |y| := by
    have := Real.add_one_le_exp |y|
    linarith
  have hneg : Real.exp (-|y|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [abs_nonneg y]
  rw [Real.sinh_eq]
  nlinarith [Real.exp_pos |y|]

lemma norm_cot_le_four {z : ℂ} (h : 1 ≤ |z.im|) : ‖Complex.cot z‖ ≤ 4 := by
  set y : ℝ := z.im with hydef
  have hysq : Real.sinh y ^ 2 = Real.sinh |y| ^ 2 := by
    calc Real.sinh y ^ 2 = |Real.sinh y| ^ 2 := by rw [sq_abs]
      _ = Real.sinh |y| ^ 2 := by rw [Real.abs_sinh]
  have hnorm_sin_sq : ‖Complex.sin z‖ ^ 2 =
      Real.sin z.re ^ 2 * Real.cosh y ^ 2 + Real.cos z.re ^ 2 * Real.sinh y ^ 2 := by
    rw [Complex.sq_norm, normSq_sin_eq, hydef]
  have hnorm_cos_sq : ‖Complex.cos z‖ ^ 2 =
      Real.cos z.re ^ 2 * Real.cosh y ^ 2 + Real.sin z.re ^ 2 * Real.sinh y ^ 2 := by
    rw [Complex.sq_norm, normSq_cos_eq, hydef]
  have hcosh_sq : Real.cosh y ^ 2 = Real.sinh y ^ 2 + 1 := Real.cosh_sq y
  have hsin_sq : Real.sin z.re ^ 2 + Real.cos z.re ^ 2 = 1 := Real.sin_sq_add_cos_sq z.re
  have hsin_lb2 : Real.sinh |y| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [hnorm_sin_sq, ← hysq, hcosh_sq]
    nlinarith [sq_nonneg (Real.sin z.re)]
  have hsin_lb : Real.sinh |y| ≤ ‖Complex.sin z‖ := by
    have hsnn : 0 ≤ Real.sinh |y| := le_of_lt (Real.sinh_pos_iff.mpr (by linarith [abs_nonneg y, h]))
    nlinarith [norm_nonneg (Complex.sin z), hsin_lb2]
  have hcos_ub2 : ‖Complex.cos z‖ ^ 2 ≤ Real.exp |y| ^ 2 := by
    have hle : ‖Complex.cos z‖ ^ 2 ≤ Real.cosh y ^ 2 := by
      rw [hnorm_cos_sq, hcosh_sq]
      nlinarith [sq_nonneg (Real.cos z.re), sq_nonneg (Real.sin z.re),
        sq_nonneg (Real.cosh y), Real.sinh_sq y]
    have hcosh_le : Real.cosh y ≤ Real.exp |y| := by
      rw [Real.cosh_eq]
      have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
      have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
      linarith [Real.exp_pos |y|]
    have hnonneg : 0 ≤ Real.cosh y := (Real.cosh_pos y).le
    have hexpnn : 0 ≤ Real.exp |y| := (Real.exp_pos _).le
    nlinarith
  have hcos_ub : ‖Complex.cos z‖ ≤ Real.exp |y| := by
    have h1 : 0 ≤ ‖Complex.cos z‖ := norm_nonneg _
    have h2 : 0 ≤ Real.exp |y| := (Real.exp_pos _).le
    nlinarith
  have hsin_pos : 0 < ‖Complex.sin z‖ := by
    have h1 : 0 < Real.exp |y| / 4 := by positivity
    have h2 := exp_div_four_le_sinh_abs h
    linarith
  rw [Complex.cot_eq_cos_div_sin, norm_div]
  rw [div_le_iff₀ hsin_pos]
  calc ‖Complex.cos z‖ ≤ Real.exp |y| := hcos_ub
    _ = 4 * (Real.exp |y| / 4) := by ring
    _ ≤ 4 * ‖Complex.sin z‖ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_trans (exp_div_four_le_sinh_abs h) hsin_lb

/-- The logarithmic derivative of the gamma/sine factor in the functional equation:
`χ'/χ(s) = log(2π) - ψ(1-s) + (π/2) cot(π s / 2)`. -/
noncomputable def chiLogDeriv (s : ℂ) : ℂ :=
  (Real.log (2 * Real.pi) : ℂ) - Complex.digamma (1 - s)
    + ((Real.pi / 2 : ℝ) : ℂ) * Complex.cot (((Real.pi : ℂ) * s) / 2)

lemma norm_chiLogDeriv_le {a b : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ |t| → ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖chiLogDeriv ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Real.sqrt |t| := by
  obtain ⟨Cψ, hCψnn, hCψ⟩ := norm_digamma_le_sqrt' (a := 1 - b) (b := 1 - a)
  refine ⟨|Real.log (2 * Real.pi)| + Cψ + 8, by positivity, ?_⟩
  intro t ht σ hσa hσb
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  -- bound on the digamma term
  have hdig : ‖Complex.digamma (1 - s)‖ ≤ Cψ * Real.sqrt |t| := by
    have harg : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      rw [hsdef]; push_cast; ring
    rw [harg]
    have h := hCψ (-t) (by simpa using ht) (1 - σ) (by linarith) (by linarith)
    simpa [abs_neg] using h
  -- bound on the cotangent term
  have hcot : ‖Complex.cot (((Real.pi : ℂ) * s) / 2)‖ ≤ 4 := by
    apply norm_cot_le_four
    have him : (((Real.pi : ℂ) * s) / 2).im = Real.pi * t / 2 := by
      simp [hsdef]
    rw [him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hpi : Real.pi ≥ 3 := le_of_lt Real.pi_gt_three
    have ht2 : 2 ≤ |t| := ht
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith
  have hconst : ‖(Real.log (2 * Real.pi) : ℂ)‖ = |Real.log (2 * Real.pi)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hpi2 : ‖((Real.pi / 2 : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.pi < 4 := Real.pi_lt_four
    linarith
  have hsqrt_ge_one : 1 ≤ Real.sqrt |t| := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hmain : ‖chiLogDeriv s‖ ≤ |Real.log (2 * Real.pi)| + Cψ * Real.sqrt |t| + 8 := by
    rw [chiLogDeriv]
    have h1 := norm_add_le ((Real.log (2 * Real.pi) : ℂ) - Complex.digamma (1 - s))
      (((Real.pi / 2 : ℝ) : ℂ) * Complex.cot (((Real.pi : ℂ) * s) / 2))
    have h2 := norm_sub_le (Real.log (2 * Real.pi) : ℂ) (Complex.digamma (1 - s))
    have h3 : ‖((Real.pi / 2 : ℝ) : ℂ) * Complex.cot (((Real.pi : ℂ) * s) / 2)‖ ≤ 8 := by
      rw [norm_mul]
      exact le_trans (mul_le_mul hpi2 hcot (norm_nonneg _) (by norm_num)) (by norm_num)
    linarith [h1, h2, h3, hdig, hconst]
  have hsqrt_nonneg : 0 ≤ Real.sqrt |t| := Real.sqrt_nonneg _
  have hAbs : |Real.log (2 * Real.pi)| + Cψ * Real.sqrt |t| + 8 ≤
      (|Real.log (2 * Real.pi)| + Cψ + 8) * Real.sqrt |t| := by
    have hLle : |Real.log (2 * Real.pi)| ≤ |Real.log (2 * Real.pi)| * Real.sqrt |t| := by
      have := abs_nonneg (Real.log (2 * Real.pi))
      nlinarith [hsqrt_ge_one]
    have h8le : (8 : ℝ) ≤ 8 * Real.sqrt |t| := by linarith
    have hCψle : Cψ * Real.sqrt |t| ≤ Cψ * Real.sqrt |t| := le_rfl
    calc |Real.log (2 * Real.pi)| + Cψ * Real.sqrt |t| + 8
        ≤ |Real.log (2 * Real.pi)| * Real.sqrt |t| + Cψ * Real.sqrt |t| + 8 * Real.sqrt |t| := by
          linarith
      _ = (|Real.log (2 * Real.pi)| + Cψ + 8) * Real.sqrt |t| := by ring
  exact le_trans hmain hAbs
