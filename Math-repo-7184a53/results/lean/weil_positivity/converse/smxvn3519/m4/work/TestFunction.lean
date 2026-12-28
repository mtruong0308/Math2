import Reduction
import ArchUnconditional

open Real Filter MeasureTheory Complex
open scoped Topology Convolution ContDiff

open Classical

namespace WeilCV

open WeilEF

/-! ## A smooth bump and the two-bump test function -/

/-- A fixed `C^∞` bump on `ℝ`, equal to `1` on `[-1/2, 1/2]` and vanishing off `(-1, 1)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

lemma bump_neg (x : ℝ) : bump (-x) = bump x := bump.neg x

lemma bump_contDiff : ContDiff ℝ ∞ bump := bump.contDiff

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := bump.nonneg

lemma bump_le_one (x : ℝ) : bump x ≤ 1 := bump.le_one

lemma bump_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact hx

lemma bump_eq_one {x : ℝ} (hx : |x| ≤ 1 / 2) : bump x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hx

lemma bump_continuous : Continuous bump := bump.continuous

/-- The integral of the bump. -/
noncomputable def bumpIntegral : ℝ := ∫ x : ℝ, bump x

lemma bumpIntegrable : Integrable bump :=
  bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport

lemma bumpIntegral_pos : 0 < bumpIntegral := by
  have h1 : (∫ x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), bump x) = 1 := by
    have hfun : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), bump x = 1 := by
      intro x hx
      apply bump_eq_one
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [setIntegral_congr_fun measurableSet_Icc hfun]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp [Measure.real, Real.volume_Icc]
    norm_num
  have h2 : (∫ x in Set.Icc (-(1 / 2) : ℝ) (1 / 2), bump x) ≤ ∫ x : ℝ, bump x :=
    setIntegral_le_integral bumpIntegrable (ae_of_all _ bump_nonneg)
  unfold bumpIntegral
  linarith

/-! ### The two-bump test function `u ↦ β((u - u₀)/ε) + β((u + u₀)/ε)` -/

/-- The even real test function `u ↦ β((u - u₀)/ε) + β((u + u₀)/ε)`: two bumps of width `ε`
centred at `±u₀`. -/
noncomputable def twoBump (ε u₀ : ℝ) : ℝ → ℝ :=
  fun u => bump ((u - u₀) / ε) + bump ((u + u₀) / ε)

lemma twoBump_contDiff (ε u₀ : ℝ) : ContDiff ℝ ∞ (twoBump ε u₀) := by
  unfold twoBump
  exact ContDiff.add (bump_contDiff.comp (by fun_prop)) (bump_contDiff.comp (by fun_prop))

lemma twoBump_even (ε u₀ : ℝ) : Function.Even (twoBump ε u₀) := by
  intro u
  simp only [twoBump]
  have e1 : (-u - u₀) / ε = -((u + u₀) / ε) := by ring
  have e2 : (-u + u₀) / ε = -((u - u₀) / ε) := by ring
  rw [e1, e2, bump_neg, bump_neg]
  ring

lemma twoBump_eq_zero {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 ≤ u₀) {u : ℝ} (hu : u₀ + ε < |u|) :
    twoBump ε u₀ u = 0 := by
  have h1 : bump ((u - u₀) / ε) = 0 := by
    apply bump_eq_zero
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    have htri : |u| ≤ |u - u₀| + u₀ := by
      have := abs_add_le (u - u₀) u₀
      simpa [sub_add_cancel, abs_of_nonneg hu₀] using this
    linarith
  have h2 : bump ((u + u₀) / ε) = 0 := by
    apply bump_eq_zero
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    have htri : |u| ≤ |u + u₀| + u₀ := by
      have := abs_add_le (u + u₀) (-u₀)
      have h' : u + u₀ + -u₀ = u := by ring
      rw [h', abs_neg, abs_of_nonneg hu₀] at this
      exact this
    linarith
  simp [twoBump, h1, h2]

lemma twoBump_hasCompactSupport {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 ≤ u₀) :
    HasCompactSupport (twoBump ε u₀) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (u₀ + ε))
  intro u hu
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra h
  exact hu (twoBump_eq_zero hε hu₀ (not_le.mp h))

lemma twoBump_evenRealTest {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 ≤ u₀) :
    EvenRealTest (twoBump ε u₀) :=
  ⟨twoBump_contDiff ε u₀, twoBump_hasCompactSupport hε hu₀, twoBump_even ε u₀⟩

/-! ### The Laplace transform `J` of the bump and the Mellin transform of `twoBump` -/

/-- `J z = ∫ β(v) e^{zv} dv`, the Laplace transform of the bump. -/
noncomputable def J (z : ℂ) : ℂ :=
  ∫ v : ℝ, (bump v : ℂ) * Complex.exp (z * v)


lemma integrable_J_integrand (z : ℂ) :
    Integrable (fun v : ℝ => (bump v : ℂ) * Complex.exp (z * v)) := by
  have h1 : HasCompactSupport (fun v : ℝ => (bump v : ℂ)) :=
    HasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) bump.hasCompactSupport (by simp)
  have h2 : HasCompactSupport (fun v : ℝ => (bump v : ℂ) * Complex.exp (z * v)) :=
    h1.mul_right (f' := fun v : ℝ => Complex.exp (z * v))
  exact (Continuous.mul (Complex.continuous_ofReal.comp bump.continuous)
    (by fun_prop : Continuous fun v : ℝ => Complex.exp (z * v))).integrable_of_hasCompactSupport h2

lemma J_zero : J 0 = (bumpIntegral : ℂ) := by
  have h : J 0 = ∫ v : ℝ, ((bump v : ℝ) : ℂ) := by
    simp [J]
  rw [h, bumpIntegral]
  exact integral_ofReal

lemma bump_shift_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    HasCompactSupport (fun u : ℝ => (bump ((u - a) / ε) : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (|a| + ε))
  intro u hu
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra h
  apply hu
  simp only [Complex.ofReal_eq_zero]
  apply bump_eq_zero
  rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
  have htri : |u| ≤ |u - a| + |a| := by
    have := abs_add_le (u - a) a
    simpa [sub_add_cancel] using this
  linarith [not_le.mp h]

lemma bump_shift_integrable (w : ℂ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun u : ℝ => (bump ((u - a) / ε) : ℂ) * Complex.exp (w * u)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.continuous_ofReal.comp (bump_continuous.comp (by fun_prop))).mul (by fun_prop)
  · exact (bump_shift_hasCompactSupport hε a).mul_right (f' := fun u : ℝ => Complex.exp (w * u))

/-- Substitution formula for a shifted bump. -/
lemma integral_bump_shift {ε : ℝ} (hε : 0 < ε) (a : ℝ) (w : ℂ) :
    ∫ u : ℝ, (bump ((u - a) / ε) : ℂ) * Complex.exp (w * u)
      = ε * (Complex.exp (w * a) * J (ε * w)) := by
  -- translate by `a`
  have h1 : ∫ u : ℝ, (bump ((u - a) / ε) : ℂ) * Complex.exp (w * u)
      = ∫ x : ℝ, (bump (x / ε) : ℂ) * Complex.exp (w * (x + a)) := by
    rw [← integral_add_left_eq_self (f := fun x : ℝ =>
      (bump (x / ε) : ℂ) * Complex.exp (w * (x + a))) (-a)]
    congr 1 with x
    have harg : ((-a + x) / ε) = (x - a) / ε := by ring
    rw [harg]
    congr 1
    congr 1
    push_cast
    ring
  rw [h1]
  -- factor out the exponential
  have h2 : ∀ x : ℝ, (bump (x / ε) : ℂ) * Complex.exp (w * (x + a))
      = Complex.exp (w * a) * ((bump (x / ε) : ℂ) * Complex.exp (w * x)) := by
    intro x
    have he : w * ((x : ℂ) + (a : ℂ)) = w * (a : ℂ) + w * (x : ℂ) := by ring
    rw [he, Complex.exp_add]
    ring
  simp_rw [h2]
  rw [integral_const_mul]
  -- substitute `x = ε v`
  have h3 : ∫ x : ℝ, (bump (x / ε) : ℂ) * Complex.exp (w * x)
      = ε * J (ε * w) := by
    set H : ℝ → ℂ := fun x => (bump (x / ε) : ℂ) * Complex.exp (w * x) with hH
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left (g := H) (a := ε)
    have hεabs : |ε⁻¹| = ε⁻¹ := by rw [abs_of_pos (inv_pos.mpr hε)]
    rw [hεabs] at hcomp
    have h4 : (∫ y : ℝ, H y) = ε • (∫ x : ℝ, H (ε * x)) := by
      rw [hcomp, smul_smul, mul_inv_cancel₀ (ne_of_gt hε), one_smul]
    rw [h4]
    have hpt : ∀ x : ℝ, H (ε * x) = (bump x : ℂ) * Complex.exp ((ε * w) * x) := by
      intro x
      simp only [hH]
      have harg : (ε * x) / ε = x := by field_simp
      rw [harg]
      congr 2
      push_cast
      ring
    simp_rw [hpt]
    rw [Complex.real_smul]
    congr 1
  rw [h3]
  ring

lemma bump_plus_integrable (w : ℂ) {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    Integrable (fun u : ℝ => (bump ((u + b) / ε) : ℂ) * Complex.exp (w * u)) := by
  have h := bump_shift_integrable w hε (-b)
  simpa [sub_eq_add_neg] using h

lemma integral_bump_shift_plus {ε : ℝ} (hε : 0 < ε) (b : ℝ) (w : ℂ) :
    ∫ u : ℝ, (bump ((u + b) / ε) : ℂ) * Complex.exp (w * u)
      = ε * (Complex.exp (w * (-b)) * J (ε * w)) := by
  have h := integral_bump_shift hε (-b) w
  simpa [sub_eq_add_neg] using h

/-- The Mellin transform of the two-bump function. -/
theorem Phi_twoBump {ε u₀ : ℝ} (hε : 0 < ε) (s : ℂ) :
    Phi (twoBump ε u₀) s
      = (ε : ℂ) * (Complex.exp ((s - 1 / 2) * u₀) + Complex.exp (-((s - 1 / 2) * u₀)))
          * J (ε * (s - 1 / 2)) := by
  unfold Phi twoBump
  have hsplit : ∀ u : ℝ,
      (((bump ((u - u₀) / ε) + bump ((u + u₀) / ε) : ℝ) : ℂ) * Complex.exp ((s - 1 / 2) * u))
      = (bump ((u - u₀) / ε) : ℂ) * Complex.exp ((s - 1 / 2) * u)
        + (bump ((u + u₀) / ε) : ℂ) * Complex.exp ((s - 1 / 2) * u) := by
    intro u
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_add (bump_shift_integrable (s - 1 / 2) hε u₀) (bump_plus_integrable (s - 1 / 2) hε u₀)]
  rw [integral_bump_shift hε u₀ (s - 1 / 2), integral_bump_shift_plus hε u₀ (s - 1 / 2)]
  have he : (s - 1 / 2) * (-(u₀ : ℂ)) = -((s - 1 / 2) * (u₀ : ℂ)) := by ring
  rw [he]
  ring

end WeilCV
