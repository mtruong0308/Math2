import Mathlib
import WeilExplicitFormula

/-!
# The half-line form (3.7) of Weil's explicit formula

This file formalises the reduction of the half-line form (3.7) of
`results/kk-weil-explicit-formula.md` (R4, Proposition 3.2) to

* the even explicit formula (3.1) (`WeilEF.ExplicitFormula31`), and
* the general archimedean identity (4.3) of R5 Lemma 4.1, stated for all even real
  `C^∞` test functions supported in `[-2L, 2L]` as `ArchimedeanIdentityGen`.

The bridge is the reflection-symmetrised test function
`reflectTest φ u = e^{u/2} φ(u) + e^{-u/2} φ(-u)`, which is even, `C^∞` and compactly
supported whenever `φ` is, and satisfies `Φ(reflectTest φ)(s) = Lφ(s) + Lφ(1-s)` for the
bilateral Laplace transform `Lφ(s) = ∫_ℝ φ(u) e^{su} du`.
-/

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilHalf

open WeilEF

noncomputable section

/-! ## The bilateral Laplace transform and the reflection test function -/

/-- Bilateral Laplace transform `Lφ(s) = ∫_ℝ φ(u) e^{s u} du`. -/
noncomputable def Lphi (φ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (φ u : ℂ) * Complex.exp (s * (u : ℂ))

/-- The reflection-symmetrised test function `F(u) = e^{u/2} φ(u) + e^{-u/2} φ(-u)`. -/
noncomputable def reflectTest (φ : ℝ → ℝ) : ℝ → ℝ :=
  fun u => Real.exp (u / 2) * φ u + Real.exp (-(u / 2)) * φ (-u)

lemma reflectTest_even (φ : ℝ → ℝ) : Function.Even (reflectTest φ) := by
  intro u
  simp only [reflectTest]
  ring_nf

lemma reflectTest_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (reflectTest φ) := by
  unfold reflectTest
  fun_prop

lemma reflectTest_hasCompactSupport {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (reflectTest φ) := by
  unfold reflectTest
  have h1 : HasCompactSupport (fun u : ℝ => Real.exp (u / 2) * φ u) := hφ.mul_left
  have hneg : HasCompactSupport (fun u : ℝ => φ (-u)) := by
    have := hφ.comp_homeomorph (Homeomorph.neg ℝ)
    simpa [Function.comp_def] using this
  have h2 : HasCompactSupport (fun u : ℝ => Real.exp (-(u / 2)) * φ (-u)) := hneg.mul_left
  exact h1.add h2

/-- For `φ` vanishing on `(-∞, 0]`, `reflectTest φ u = e^{u/2} φ(u)` for `u ≥ 0`. -/
lemma reflectTest_apply_of_nonneg {φ : ℝ → ℝ} (hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0)
    {u : ℝ} (hu : 0 ≤ u) : reflectTest φ u = Real.exp (u / 2) * φ u := by
  simp only [reflectTest]
  rw [hneg (-u) (by linarith)]
  ring

/-! ## Integrability helpers -/

lemma integrable_Lphi_integrand {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsupp : HasCompactSupport φ) (s : ℂ) :
    Integrable (fun u : ℝ => (φ u : ℂ) * Complex.exp (s * (u : ℂ))) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (Complex.continuous_ofReal.comp hcont).mul (by fun_prop)
  · rw [hasCompactSupport_iff_eventuallyEq] at hsupp ⊢
    filter_upwards [hsupp] with u hu
    simp [hu]

/-- `Φ(reflectTest φ)(s) = Lφ(s) + Lφ(1 - s)`. -/
theorem Phi_reflectTest {φ : ℝ → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ)
    (s : ℂ) :
    Phi (reflectTest φ) s = Lphi φ s + Lphi φ (1 - s) := by
  have hint1 : Integrable (fun u : ℝ => (φ u : ℂ) * Complex.exp (s * (u : ℂ))) :=
    integrable_Lphi_integrand hcont hsupp s
  have hnegcont : Continuous (fun u : ℝ => φ (-u)) := hcont.comp continuous_neg
  have hnegsupp : HasCompactSupport (fun u : ℝ => φ (-u)) := by
    have := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
    simpa [Function.comp_def] using this
  have hint2 : Integrable (fun u : ℝ => (φ (-u) : ℂ) * Complex.exp ((s - 1) * (u : ℂ))) :=
    integrable_Lphi_integrand hnegcont hnegsupp (s - 1)
  have hpt : ∀ u : ℝ, (reflectTest φ u : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))
      = (φ u : ℂ) * Complex.exp (s * (u : ℂ))
        + (φ (-u) : ℂ) * Complex.exp ((s - 1) * (u : ℂ)) := by
    intro u
    simp only [reflectTest, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp]
    have hA : Complex.exp (((u / 2 : ℝ) : ℂ)) * Complex.exp ((s - 1 / 2) * (u : ℂ))
        = Complex.exp (s * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hB : Complex.exp (((-(u / 2) : ℝ) : ℂ)) * Complex.exp ((s - 1 / 2) * (u : ℂ))
        = Complex.exp ((s - 1) * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (Complex.exp ((u / 2 : ℝ) : ℂ) * (φ u : ℂ)
            + Complex.exp ((-(u / 2) : ℝ) : ℂ) * (φ (-u) : ℂ))
          * Complex.exp ((s - 1 / 2) * (u : ℂ))
        = (Complex.exp ((u / 2 : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ))) * (φ u : ℂ)
          + (Complex.exp ((-(u / 2) : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))
            * (φ (-u) : ℂ) := by ring
      _ = Complex.exp (s * (u : ℂ)) * (φ u : ℂ)
          + Complex.exp ((s - 1) * (u : ℂ)) * (φ (-u) : ℂ) := by rw [hA, hB]
      _ = (φ u : ℂ) * Complex.exp (s * (u : ℂ))
          + (φ (-u) : ℂ) * Complex.exp ((s - 1) * (u : ℂ)) := by ring
  have hneg : ∫ u : ℝ, (φ (-u) : ℂ) * Complex.exp ((s - 1) * (u : ℂ))
      = ∫ u : ℝ, (φ u : ℂ) * Complex.exp ((1 - s) * (u : ℂ)) := by
    have hf : Integrable (fun u : ℝ => (φ u : ℂ) * Complex.exp ((1 - s) * (u : ℂ))) :=
      integrable_Lphi_integrand hcont hsupp (1 - s)
    rw [← integral_neg_eq_self (fun u : ℝ => (φ u : ℂ) * Complex.exp ((1 - s) * (u : ℂ))) volume]
    congr 1 with u
    have harg : (1 - s) * ((-u : ℝ) : ℂ) = (s - 1) * (u : ℂ) := by push_cast; ring
    rw [harg]
  simp only [Phi]
  rw [show (fun u : ℝ => ((reflectTest φ u : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * (u : ℂ)))
      = (fun u : ℝ => (φ u : ℂ) * Complex.exp (s * (u : ℂ))
          + (φ (-u) : ℂ) * Complex.exp ((s - 1) * (u : ℂ))) from funext hpt]
  rw [integral_add hint1 hint2, hneg]
  rfl

/-! ## Elementary bounds and integrability -/

/-- A continuous compactly supported function is integrable. -/
lemma integrable_of_contDiff_compactSupport {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) : Integrable φ :=
  hcont.continuous.integrable_of_hasCompactSupport hsupp

/-- A compactly supported function vanishes outside some symmetric interval. -/
lemma exists_support_radius_of_hasCompactSupport {φ : ℝ → ℝ} (h : HasCompactSupport φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℝ, R < |u| → φ u = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    h.isCompact.isBounded
  refine ⟨max R 0, le_max_right _ _, fun u hu => ?_⟩
  by_contra hne
  have hu' : u ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport φ hne)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu'
  linarith [le_max_left R 0]

/-- Local `O(x)` bound at `0` for a `C^∞` function with `φ 0 = 0`. -/
lemma exists_mul_abs_bound {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ M * x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.Icc (0 : ℝ) 1)
    (x := 0) (y := x) (C := max M 0)
    (fun y _ => hcont.differentiable (by simp) y)
    (fun y hy => le_trans (hM y hy) (le_max_left _ _))
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hx
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa [abs_of_nonneg hx.1] using h

/-- `x ↦ φ x / (e^{2x} - 1)` is integrable on `(0, ∞)` for `φ` smooth with `φ 0 = 0`
and compact support. -/
lemma integrableOn_phi_div_exp_sub_one {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (h0 : φ 0 = 0) :
    IntegrableOn (fun x : ℝ => φ x / (Real.exp (2 * x) - 1)) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := exists_mul_abs_bound hcont h0
  -- on `(0, 1]`
  have hden_pos : ∀ x : ℝ, 0 < x → 0 < Real.exp (2 * x) - 1 := by
    intro x hx
    have := Real.add_one_le_exp (2 * x)
    have : 0 < 2 * x := by linarith
    -- strict version: exp of positive is > 1
    have h2 : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hIoc : IntegrableOn (fun x : ℝ => φ x / (Real.exp (2 * x) - 1)) (Set.Ioc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound (by simp) ?_ (M / 2) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div hcont.continuous.continuousOn ?_ ?_
      · fun_prop
      · intro x hx
        exact ne_of_gt (hden_pos x hx.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxpos : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hd := hden_pos x hxpos
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      rw [div_le_iff₀ hd]
      calc |φ x| ≤ M * x := hM x ⟨le_of_lt hxpos, hx1⟩
        _ ≤ (M / 2) * (Real.exp (2 * x) - 1) := by
            have h2x : 2 * x ≤ Real.exp (2 * x) - 1 := by
              linarith [Real.add_one_le_exp (2 * x)]
            nlinarith [hM0]
  -- on `(1, ∞)` dominate by `|φ|`
  have hIoi1 : IntegrableOn (fun x : ℝ => φ x / (Real.exp (2 * x) - 1)) (Set.Ioi (1 : ℝ)) := by
    have hφint : IntegrableOn (fun x : ℝ => |φ x|) (Set.Ioi (1 : ℝ)) :=
      (integrable_of_contDiff_compactSupport hcont hsupp).abs.integrableOn
    refine Integrable.mono hφint ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div hcont.continuous.continuousOn ?_ ?_
      · fun_prop
      · intro x hx
        exact ne_of_gt (hden_pos x (by linarith [Set.mem_Ioi.mp hx]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hd := hden_pos x (by linarith)
      have hd1 : 1 ≤ Real.exp (2 * x) - 1 := by
        have := Real.add_one_le_exp (2 * x)
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd, Real.norm_eq_abs, abs_abs]
      exact div_le_self (abs_nonneg _) hd1
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
    constructor
    · intro hx
      by_cases h : x ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  rw [hunion]
  exact hIoc.union hIoi1

/-! ## Evaluation of `archX` on the reflection test function -/

/-- `archX (reflectTest φ) L = -2 ∫ φ - 2 ∫_0^∞ φ(x)/(e^{2x} - 1) dx` for `φ` vanishing on
`(-∞, 0]` and supported in `[-2L, 2L]`. -/
theorem archX_reflectTest {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0)
    {L : ℝ} (_hL : 0 < L) (hsuppL : ∀ u : ℝ, 2 * L < |u| → φ u = 0) :
    archX (reflectTest φ) L
      = -2 * (∫ u : ℝ, φ u)
        - 2 * ∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) := by
  have h0 : φ 0 = 0 := hneg 0 le_rfl
  have hg0 : reflectTest φ 0 = 0 := by simp [reflectTest, h0]
  have hintphi : Integrable φ := integrable_of_contDiff_compactSupport hcont hsupp
  have hintg : IntegrableOn (fun x : ℝ => φ x / (Real.exp (2 * x) - 1)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_phi_div_exp_sub_one hcont hsupp h0
  -- pointwise rewrite on `(0, 2L]`
  have h1 : ∀ x ∈ Set.Ioc (0 : ℝ) (2 * L),
      2 * (Real.exp (-2 * x) * 0 - Real.exp (-x / 2) * reflectTest φ x)
        / (1 - Real.exp (-2 * x))
      = (-2) * (φ x / (1 - Real.exp (-2 * x))) := by
    intro x hx
    rw [reflectTest_apply_of_nonneg hneg (le_of_lt hx.1)]
    have hexp : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]
      have : -x / 2 + x / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    have hmul : Real.exp (-x / 2) * (Real.exp (x / 2) * φ x) = φ x := by
      rw [← mul_assoc, hexp, one_mul]
    rw [hmul, mul_zero, zero_sub]
    ring
  unfold archX
  rw [hg0, mul_zero, zero_add, integral_Icc_eq_integral_Ioc]
  rw [setIntegral_congr_fun measurableSet_Ioc h1]
  rw [integral_const_mul]
  -- extend the integral from `(0, 2L]` to `(0, ∞)`
  have h2 : ∫ x in Set.Ioc (0 : ℝ) (2 * L), φ x / (1 - Real.exp (-2 * x))
      = ∫ x in Set.Ioi (0 : ℝ), φ x / (1 - Real.exp (-2 * x)) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi ?_ ?_).symm
    · intro x hx
      exact hx.1
    · intro x hx
      have hxpos : 0 < x := hx.1
      have hxgt : 2 * L < x := by
        by_contra hle
        exact hx.2 ⟨hxpos, le_of_not_gt hle⟩
      have hzero : φ x = 0 := hsuppL x (by rw [abs_of_pos hxpos]; exact hxgt)
      simp [hzero]
  rw [h2]
  -- split `1/(1 - e^{-2x}) = 1 + 1/(e^{2x} - 1)` on `(0, ∞)`
  have hsplit : ∀ x ∈ Set.Ioi (0 : ℝ),
      φ x / (1 - Real.exp (-2 * x)) = φ x + φ x / (Real.exp (2 * x) - 1) := by
    intro x hx
    have hxpos : 0 < x := hx
    have hden : Real.exp (2 * x) - 1 ≠ 0 := by
      have h2' : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    have hexpinv : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexpinv]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  rw [integral_add hintphi.integrableOn hintg]
  have hphiIoi : ∫ x in Set.Ioi (0 : ℝ), φ x = ∫ u : ℝ, φ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
      (f := φ) (fun x hx => hneg x (by simpa using not_lt.mp hx))
  rw [hphiIoi]
  ring

/-! ## The prime sum on the reflection test function -/

lemma exp_log_half_eq_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]
  congr 1
  ring

/-- `primeSumGen (reflectTest φ) = 2 Σ_n Λ(n) φ(log n)` for `φ` vanishing on `(-∞, 0]`. -/
theorem primeSumGen_reflectTest {φ : ℝ → ℝ} (hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0) :
    primeSumGen (reflectTest φ)
      = 2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) := by
  simp only [primeSumGen]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      have hneglog : φ (-Real.log (n : ℝ)) = 0 := hneg _ (by linarith)
      have heven : reflectTest φ (-Real.log (n : ℝ)) = reflectTest φ (Real.log (n : ℝ)) :=
        reflectTest_even φ _
      have hF : reflectTest φ (Real.log (n : ℝ)) = Real.sqrt (n : ℝ) * φ (Real.log (n : ℝ)) := by
        rw [reflectTest_apply_of_nonneg hneg (le_of_lt hlogn_pos),
          exp_log_half_eq_sqrt (by omega : 1 ≤ n)]
      rw [heven, hF]
      have hsqrtpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
      have hsqrtne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrtpos
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
      field_simp
      ring_nf

/-! ## `Lphi` at `0` -/

lemma Lphi_zero (φ : ℝ → ℝ) : Lphi φ 0 = ((∫ u : ℝ, φ u : ℝ) : ℂ) := by
  simp only [Lphi]
  rw [show (fun u : ℝ => (φ u : ℂ) * Complex.exp (0 * (u : ℂ))) = (fun u : ℝ => (φ u : ℂ)) from by
    funext u; simp]
  exact integral_ofReal

/-! ## The general archimedean identity and its relation to the base file -/

/-- The general archimedean identity (4.3) of R5 Lemma 4.1, for all even real `C^∞` test
functions `g` supported in `[-2L, 2L]`. -/
def ArchimedeanIdentityGen : Prop :=
  ∀ (g : ℝ → ℝ) (L : ℝ), EvenRealTest g → 0 < L →
    (∀ u : ℝ, 2 * L < |u| → g u = 0) → archIntegral g = archX g L

/-- For an even differentiable function, `g'(0) = 0` (the derivative of an even function
is odd). -/
lemma deriv_zero_eq_zero_of_even {g : ℝ → ℝ} (hg : Function.Even g) : deriv g 0 = 0 := by
  have hfun : (fun x : ℝ => g (-x)) = g := funext (fun x => hg x)
  have h := deriv_comp_neg (f := g) (x := (0 : ℝ))
  rw [hfun] at h
  simp only [neg_zero] at h
  linarith

/-- R5 Lemma 4.1 / equation (4.3) of the note with exactly the note's hypotheses:
`g` even, real, continuous, supported in `[-2L, 2L]`, `C²` near `0` with `g'(0) = 0`. -/
def ArchimedeanIdentityNote : Prop :=
  ∀ (g : ℝ → ℝ) (L : ℝ), 0 < L → Function.Even g → Continuous g →
    (∀ u : ℝ, 2 * L < |u| → g u = 0) →
    ContDiffAt ℝ 2 g 0 → deriv g 0 = 0 →
    archIntegral g = archX g L

/-- The note's (4.3) (with its own hypotheses) implies `ArchimedeanIdentityGen`. -/
theorem archimedeanIdentityGen_of_note (h : ArchimedeanIdentityNote) :
    ArchimedeanIdentityGen := by
  intro g L hg hL hsupp
  exact h g L hL hg.even hg.continuous hsupp
    ((hg.contDiff.contDiffAt).of_le (by norm_cast)) (deriv_zero_eq_zero_of_even hg.even)

/-- `ArchimedeanIdentityGen` implies the base file's `WeilEF.ArchimedeanIdentity`
(the `g = f * f` case needed for the prime-only formula (4.7)). -/
theorem archimedeanIdentity_of_gen (h : ArchimedeanIdentityGen) : ArchimedeanIdentity := by
  intro f L hf hL hsupp
  refine h (convSelf f) L (convSelf_evenRealTest hf) hL ?_
  intro u hu
  simp only [convSelf]
  have hzero : (fun x : ℝ => f x * f (u - x)) = fun _ => 0 := by
    ext x
    by_cases hx : |x| ≤ L
    · have hux : L < |u - x| := by
        have h1 : |u| ≤ |x| + |u - x| := by
          calc |u| = |x + (u - x)| := by ring_nf
            _ ≤ |x| + |u - x| := abs_add_le _ _
        linarith
      rw [hsupp (u - x) hux, mul_zero]
    · rw [hsupp x (not_le.mp hx), zero_mul]
  simp [hzero]

/-- The note's (4.3) implies the base file's `WeilEF.ArchimedeanIdentity`. -/
theorem archimedeanIdentity_of_note (h : ArchimedeanIdentityNote) : ArchimedeanIdentity :=
  archimedeanIdentity_of_gen (archimedeanIdentityGen_of_note h)

/-! ## The half-line form (3.7) from (3.1) and (4.3) -/

/-- **Half-line explicit formula (3.7)**, in the symmetrised truncation form adapted to the
ball truncation `zeroSet T` of the base file.

For `φ : ℝ → ℝ` smooth, compactly supported and vanishing on `(-∞, 0]`, assuming the even
explicit formula (3.1) and the general archimedean identity (4.3),
```
(1/2) Σ_{ρ ∈ zeroSet T} (Lφ(ρ) + Lφ(1 - ρ))
  → Lφ(1) - ∫_0^∞ φ(x)/(e^{2x} - 1) dx - Σ_{n≥1} Λ(n) φ(log n).
```
Equivalently, when the truncation family is symmetric under `ρ ↦ 1 - ρ`, the left side is
`Σ_ρ Lφ(ρ)`, which is the note's `Σ_ρ ∫_0^∞ φ(u) e^{ρu} du` in (3.7). -/
theorem halfLine_form (hEF : ExplicitFormula31) (hArch : ArchimedeanIdentityGen)
    {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0) :
    Tendsto (fun T : ℝ => (1 / 2 : ℂ) * ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ)))
      atTop (𝓝 (Lphi φ 1
        - ((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ) : ℂ)
        - ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) : ℝ) : ℂ))) := by
  set F : ℝ → ℝ := reflectTest φ with hFdef
  have hFtest : EvenRealTest F :=
    ⟨reflectTest_contDiff hcont, reflectTest_hasCompactSupport hsupp, reflectTest_even φ⟩
  obtain ⟨R, hR0, hR⟩ := exists_support_radius_of_hasCompactSupport hsupp
  set L : ℝ := (R + 1) / 2 with hLdef
  have hLpos : 0 < L := by rw [hLdef]; linarith
  have hsuppL : ∀ u : ℝ, 2 * L < |u| → φ u = 0 := by
    intro u hu
    rw [hLdef] at hu
    exact hR u (by linarith)
  have hsuppF : ∀ u : ℝ, 2 * L < |u| → F u = 0 := by
    intro u hu
    have huR : R < |u| := by rw [hLdef] at hu; linarith
    have h1 : φ u = 0 := hR u huR
    have h2 : φ (-u) = 0 := hR (-u) (by simpa [abs_neg] using huR)
    simp [F, reflectTest, h1, h2]
  have harch := hArch F L hFtest hLpos hsuppF
  have harchX := archX_reflectTest hcont hsupp hneg hLpos hsuppL
  have harch' : archIntegral F
      = -2 * (∫ u : ℝ, φ u) - 2 * ∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) := by
    rw [harch]
    exact harchX
  set Q : ℝ → ℂ := fun T => ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ)) with hQdef
  have hQeq : ∀ T : ℝ, zeroSide31 F T = 2 * Lphi φ 1 + 2 * Lphi φ 0 - Q T := by
    intro T
    simp only [zeroSide31, Q, hFdef]
    simp only [Phi_reflectTest hcont.continuous hsupp]
    ring_nf
  have hEF' := hEF F hFtest
  have hval : ((primeSumGen F - archIntegral F : ℝ) : ℂ)
      = ((2 * (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n))
          + 2 * (∫ u : ℝ, φ u)
          + 2 * (∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1)) : ℝ) : ℂ) := by
    rw [show F = reflectTest φ from hFdef, primeSumGen_reflectTest hneg, harch']
    push_cast
    ring
  rw [hval] at hEF'
  have hlim : Tendsto (fun T : ℝ => 2 * Lphi φ 1 + 2 * Lphi φ 0 - Q T) atTop
      (𝓝 ((2 * (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n))
          + 2 * (∫ u : ℝ, φ u)
          + 2 * (∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1)) : ℝ) : ℂ)) :=
    hEF'.congr (fun T => hQeq T)
  have hQlim : Tendsto Q atTop
      (𝓝 (2 * Lphi φ 1 + 2 * Lphi φ 0
        - ((2 * (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n))
          + 2 * (∫ u : ℝ, φ u)
          + 2 * (∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1)) : ℝ) : ℂ))) := by
    have hc := (tendsto_const_nhds (x := 2 * Lphi φ 1 + 2 * Lphi φ 0)).sub hlim
    refine hc.congr (fun T => ?_)
    ring
  have hhalf := hQlim.const_mul (1 / 2 : ℂ)
  have hfinal : (1 / 2 : ℂ) * (2 * Lphi φ 1 + 2 * Lphi φ 0
        - ((2 * (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n))
          + 2 * (∫ u : ℝ, φ u)
          + 2 * (∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1)) : ℝ) : ℂ))
      = Lphi φ 1
        - ((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ) : ℂ)
        - ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) : ℝ) : ℂ) := by
    rw [Lphi_zero φ]
    push_cast
    ring
  rw [hfinal] at hhalf
  exact hhalf

/-! ## Symmetric truncations and corollaries -/

/-- For a finite set `S` invariant under `ρ ↦ 1 - ρ`, the symmetrised zero sum
`(1/2) Σ_{ρ ∈ S} (Lφ(ρ) + Lφ(1 - ρ))` is the plain sum `Σ_{ρ ∈ S} Lφ(ρ)`. -/
lemma sum_symm_one_sub {S : Finset ℂ} {f : ℂ → ℂ} (hS : ∀ ρ, ρ ∈ S ↔ 1 - ρ ∈ S) :
    (1 / 2 : ℂ) * ∑ ρ ∈ S, (f ρ + f (1 - ρ)) = ∑ ρ ∈ S, f ρ := by
  have h : ∑ ρ ∈ S, f (1 - ρ) = ∑ ρ ∈ S, f ρ := by
    refine Finset.sum_bij (fun ρ _ => 1 - ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact (hS ρ).mp hρ
    · intro a _ b _ hab
      linear_combination -hab
    · intro σ hσ
      refine ⟨1 - σ, ?_, by ring⟩
      exact (hS (1 - σ)).mpr (by simpa using hσ)
    · intro ρ _
      rfl
  rw [Finset.sum_add_distrib, h]
  ring

/-- The `WeilEF.ExplicitFormula` (even form (3.2)) version of `halfLine_form`. -/
theorem halfLine_form_of_explicitFormula (hEF : ExplicitFormula)
    (hArch : ArchimedeanIdentityGen) {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0) :
    Tendsto (fun T : ℝ => (1 / 2 : ℂ) * ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ)))
      atTop (𝓝 (Lphi φ 1
        - ((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ) : ℂ)
        - ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) : ℝ) : ℂ))) :=
  halfLine_form (explicitFormula31_iff.mpr hEF) hArch hcont hsupp hneg

/-- The half-line formula (3.7) written in the shape of the note: the pole/Laplace term
minus the symmetrised zero sum converges to the sum of the archimedean-trivial-zero integral
and the prime sum. -/
theorem halfLine_form' (hEF : ExplicitFormula31) (hArch : ArchimedeanIdentityGen)
    {φ : ℝ → ℝ} (hcont : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0) :
    Tendsto (fun T : ℝ => Lphi φ 1
        - (1 / 2 : ℂ) * ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ)))
      atTop (𝓝 (((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ)
        + (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n)) : ℝ) : ℂ)) := by
  have h := (halfLine_form hEF hArch hcont hsupp hneg).const_sub (Lphi φ 1)
  have hlim : Lphi φ 1
        - (Lphi φ 1
          - ((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ) : ℂ)
          - ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) : ℝ) : ℂ))
      = (((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ)
        + (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hlim] at h
  refine h.congr (fun T => ?_)
  ring

/-! ## The reflection correspondence and the converse direction -/

/-- `reflectInv g u = e^{-u/2} g(u)` for `u > 0` and `0` for `u ≤ 0`: the inverse of
`reflectTest` on even functions. -/
noncomputable def reflectInv (g : ℝ → ℝ) : ℝ → ℝ :=
  fun u => if 0 < u then Real.exp (-(u / 2)) * g u else 0

lemma reflectInv_apply_of_nonpos {g : ℝ → ℝ} {u : ℝ} (hu : u ≤ 0) : reflectInv g u = 0 := by
  simp [reflectInv, not_lt.mpr hu]

lemma reflectInv_apply_of_pos {g : ℝ → ℝ} {u : ℝ} (hu : 0 < u) :
    reflectInv g u = Real.exp (-(u / 2)) * g u := by
  simp [reflectInv, hu]

lemma hasCompactSupport_reflectInv {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (reflectInv g) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hg ⊢
  filter_upwards [hg] with u hu
  simp [reflectInv, hu]

lemma contDiff_reflectInv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hga : ∃ a > 0, ∀ u : ℝ, |u| < a → g u = 0) : ContDiff ℝ ∞ (reflectInv g) := by
  obtain ⟨a, ha, hga⟩ := hga
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < a
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℝ))) ?_
    filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < a - |x|)] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hu' : |u| < a := by
      calc |u| = |x + (u - x)| := by ring_nf
        _ ≤ |x| + |u - x| := abs_add_le _ _
        _ < |x| + (a - |x|) := by linarith
        _ = a := by ring
    simp [reflectInv, hga u hu']
  · have hxa : a ≤ |x| := le_of_not_gt hx
    rcases le_or_gt 0 x with hx0 | hx0
    · have hxpos : 0 < x := by
        have h := hxa
        rw [abs_of_nonneg hx0] at h
        linarith
      have hsmooth : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-(u / 2)) * g u) := by
        have h1 : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-(u / 2))) := by
          have h2 : ContDiff ℝ ∞ (fun u : ℝ => -(u / 2)) :=
            ((contDiff_id (𝕜 := ℝ) (n := ∞)).div_const 2).neg
          exact Real.contDiff_exp.comp h2
        exact h1.mul hg
      refine ContDiffAt.congr_of_eventuallyEq hsmooth.contDiffAt ?_
      filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < x / 2)] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hlt : |u - x| < x / 2 := hu
      have hupos : 0 < u := by
        have := (abs_lt.mp hlt).1
        linarith
      simp [reflectInv, hupos]
    · have hxneg : x < 0 := hx0
      refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℝ))) ?_
      filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < -(x / 2))] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hlt : |u - x| < -(x / 2) := hu
      have hult : u < 0 := by
        have := (abs_lt.mp hlt).2
        linarith
      simp [reflectInv, not_lt.mpr (le_of_lt hult)]

/-- `reflectTest (reflectInv g) = g` for even `g` vanishing near `0`. -/
lemma reflectTest_reflectInv {g : ℝ → ℝ} (hg : Function.Even g)
    (hga : ∃ a > 0, ∀ u : ℝ, |u| < a → g u = 0) : reflectTest (reflectInv g) = g := by
  obtain ⟨a, ha, hga⟩ := hga
  funext u
  rcases lt_trichotomy u 0 with h | h | h
  · have hu1 : ¬ (0 < u) := not_lt.mpr (le_of_lt h)
    have hu2 : 0 < -u := by linarith
    simp only [reflectTest, reflectInv, if_neg hu1, if_pos hu2, mul_zero, zero_add]
    rw [← mul_assoc, ← Real.exp_add]
    have hexp : -(u / 2) + -(-u / 2) = 0 := by ring
    rw [hexp, Real.exp_zero, one_mul, hg u]
  · subst h
    have hg0 : g 0 = 0 := hga 0 (by simpa using ha)
    simp [reflectTest, reflectInv, hg0]
  · have hu1 : 0 < u := h
    have hu2 : ¬ (0 < -u) := by linarith
    simp only [reflectTest, reflectInv, if_pos hu1, if_neg hu2, mul_zero, add_zero]
    rw [← mul_assoc, ← Real.exp_add]
    have hexp : u / 2 + -(u / 2) = 0 := by ring
    rw [hexp, Real.exp_zero, one_mul]

/-- **Converse of `halfLine_form` on functions vanishing near `0`.**  If the half-line
limit of `halfLine_form` holds for every `φ ∈ C_c^∞(0,∞)` and the archimedean identity
`ArchimedeanIdentityGen` holds, then the even explicit formula (3.1) holds for every even
`smooth` compactly supported `g` vanishing in a neighbourhood of `0`. -/
theorem explicitFormula31_of_halfLine_vanishing (hArch : ArchimedeanIdentityGen)
    (hHL : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ u : ℝ, u ≤ 0 → φ u = 0) →
      Tendsto (fun T : ℝ => (1 / 2 : ℂ) * ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ)))
        atTop (𝓝 (Lphi φ 1
          - ((∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) : ℝ) : ℂ)
          - ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) : ℝ) : ℂ))))
    {g : ℝ → ℝ} (hg : EvenRealTest g) (hga : ∃ a > 0, ∀ u : ℝ, |u| < a → g u = 0) :
    Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 ((primeSumGen g - archIntegral g : ℝ) : ℂ)) := by
  set φ : ℝ → ℝ := reflectInv g with hφdef
  have hgeq : reflectTest φ = g := reflectTest_reflectInv hg.even hga
  have hcont : ContDiff ℝ ∞ φ := contDiff_reflectInv hg.contDiff hga
  have hsupp : HasCompactSupport φ := hasCompactSupport_reflectInv hg.compact_support
  have hneg : ∀ u : ℝ, u ≤ 0 → φ u = 0 := fun u hu => reflectInv_apply_of_nonpos hu
  have hHLφ := hHL φ hcont hsupp hneg
  obtain ⟨R, hR0, hR⟩ := hg.exists_support_radius
  set L : ℝ := (R + 1) / 2 with hLdef
  have hLpos : 0 < L := by rw [hLdef]; linarith
  have hsuppg : ∀ u : ℝ, 2 * L < |u| → g u = 0 := by
    intro u hu; rw [hLdef] at hu; exact hR u (by linarith)
  have hsuppφ : ∀ u : ℝ, 2 * L < |u| → φ u = 0 := by
    intro u hu
    rw [hLdef] at hu
    rw [hφdef]
    by_cases hupos : 0 < u
    · rw [reflectInv_apply_of_pos hupos, hR u (by linarith), mul_zero]
    · exact reflectInv_apply_of_nonpos (le_of_not_gt hupos)
  have hsuppF : ∀ u : ℝ, 2 * L < |u| → reflectTest φ u = 0 := by
    intro u hu
    have h1 : φ u = 0 := hsuppφ u hu
    have h2 : φ (-u) = 0 := hsuppφ (-u) (by simpa [abs_neg] using hu)
    simp [reflectTest, h1, h2]
  have harchg : archIntegral g
      = -2 * (∫ u : ℝ, φ u) - 2 * ∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) := by
    rw [← hgeq, hArch (reflectTest φ) L
      ⟨reflectTest_contDiff hcont, reflectTest_hasCompactSupport hsupp, reflectTest_even φ⟩
      hLpos hsuppF]
    exact archX_reflectTest hcont hsupp hneg hLpos hsuppφ
  set M : ℝ := ∫ u : ℝ, φ u with hMdef
  set I : ℝ := ∫ x in Set.Ioi (0 : ℝ), φ x / (Real.exp (2 * x) - 1) with hIdef
  set S : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * φ (Real.log n) with hSdef
  have hQlim : Tendsto (fun T : ℝ => ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ))) atTop
      (𝓝 (2 * (Lphi φ 1 - (I : ℂ) - (S : ℂ)))) := by
    have h := hHLφ.const_mul (2 : ℂ)
    refine h.congr (fun T => ?_)
    ring
  have hQeq : ∀ T : ℝ, zeroSide31 g T
      = 2 * Lphi φ 1 + 2 * Lphi φ 0 - ∑ ρ ∈ zeroSet T, (Lphi φ ρ + Lphi φ (1 - ρ)) := by
    intro T
    simp only [zeroSide31]
    rw [show g = reflectTest φ from hgeq.symm]
    simp only [Phi_reflectTest hcont.continuous hsupp]
    ring_nf
  have hzlim : Tendsto (fun T : ℝ => zeroSide31 g T) atTop
      (𝓝 (2 * Lphi φ 1 + 2 * Lphi φ 0 - 2 * (Lphi φ 1 - (I : ℂ) - (S : ℂ)))) := by
    have h := (tendsto_const_nhds (x := 2 * Lphi φ 1 + 2 * Lphi φ 0)).sub hQlim
    exact h.congr (fun T => (hQeq T).symm)
  have hval : 2 * Lphi φ 1 + 2 * Lphi φ 0 - 2 * (Lphi φ 1 - (I : ℂ) - (S : ℂ))
      = ((primeSumGen g - archIntegral g : ℝ) : ℂ) := by
    have h1 : primeSumGen g = 2 * S := by
      rw [← hgeq]
      exact primeSumGen_reflectTest hneg
    have h2 : archIntegral g = -2 * M - 2 * I := harchg
    rw [h1, h2, Lphi_zero φ]
    push_cast
    ring
  rw [hval] at hzlim
  exact hzlim

end

end WeilHalf
