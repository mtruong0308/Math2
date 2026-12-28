import Reduction

open Real Filter MeasureTheory Complex
open scoped Topology ContDiff

open Classical

namespace WeilEF

/-! ## Homogeneity of the geometric side and a normalized detection hypothesis -/

lemma evenRealTest_const_mul {f : ℝ → ℝ} (c : ℝ) (hf : EvenRealTest f) :
    EvenRealTest (fun u : ℝ => c * f u) := by
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_const.mul hf.contDiff
  · have h := hf.compact_support.comp_left (g := fun x : ℝ => c * x) (by simp)
    simpa [Function.comp_def] using h
  · intro u
    simp [hf.even u]

lemma convSelf_const_mul (f : ℝ → ℝ) (c : ℝ) :
    convSelf (fun u : ℝ => c * f u) = fun u : ℝ => c ^ 2 * convSelf f u := by
  ext u
  unfold convSelf
  have hpt : (fun x : ℝ => (c * f x) * (c * f (u - x)))
      = fun x : ℝ => c ^ 2 * (f x * f (u - x)) := by
    ext x; ring
  rw [hpt, integral_const_mul]

lemma archX_const_mul (c : ℝ) (g : ℝ → ℝ) (L : ℝ) :
    archX (fun u : ℝ => c * g u) L = c * archX g L := by
  unfold archX
  have hpt : ∀ x : ℝ,
      2 * (Real.exp (-2 * x) * (c * g 0) - Real.exp (-x / 2) * (c * g x)) /
          (1 - Real.exp (-2 * x))
        = c * (2 * (Real.exp (-2 * x) * g 0 - Real.exp (-x / 2) * g x) /
          (1 - Real.exp (-2 * x))) := by
    intro x; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  ring

lemma primeSum_const_mul (c : ℝ) (g : ℝ → ℝ) :
    primeSum (fun u : ℝ => c * g u) = c * primeSum g := by
  unfold primeSum
  rw [show (fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (fun u : ℝ => c * g u) (Real.log n))
      = fun n : ℕ => c * (ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        g (Real.log n)) by
        ext n; ring]
  rw [tsum_mul_left]
  ring

/-- The geometric side is homogeneous of degree two in the test function. -/
theorem geometricSide_const_mul {f : ℝ → ℝ} (hf : EvenRealTest f) (c : ℝ) (L : ℝ) :
    geometricSide (fun u : ℝ => c * f u) L = c ^ 2 * geometricSide f L := by
  unfold geometricSide
  have hPhi : Phi (fun u : ℝ => c * f u) 1 = (c : ℂ) * Phi f 1 :=
    Phi_const_mul_of_compact c hf.continuous hf.compact_support 1
  have hconv : convSelf (fun u : ℝ => c * f u) = fun u : ℝ => c ^ 2 * convSelf f u :=
    convSelf_const_mul f c
  have harch : archX (convSelf (fun u : ℝ => c * f u)) L
      = c ^ 2 * archX (convSelf f) L := by
    rw [hconv]
    exact archX_const_mul (c ^ 2) (convSelf f) L
  have hprime : primeSum (convSelf (fun u : ℝ => c * f u))
      = c ^ 2 * primeSum (convSelf f) := by
    rw [hconv]
    exact primeSum_const_mul (c ^ 2) (convSelf f)
  rw [hPhi, harch, hprime]
  have hre : ((c : ℂ) * Phi f 1).re = c * (Phi f 1).re := by
    simp [Complex.mul_re]
  rw [hre]
  ring

/-- Normalized geometric detection: the geometric side can be made exactly `-1`. -/
def NormalizedGeometricDetection : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ (f : ℝ → ℝ) (L : ℝ), EvenRealTest f ∧ 0 < L ∧
      (∀ u : ℝ, L < |u| → f u = 0) ∧ geometricSide f L = -1

theorem normalizedGeometricDetection_of_geometricDetection
    (h : GeometricDetection) : NormalizedGeometricDetection := by
  intro ρ hρ hre him
  obtain ⟨f, L, hf, hLpos, hsupp, hneg⟩ := h ρ hρ hre him
  set c : ℝ := Real.sqrt ((-geometricSide f L)⁻¹) with hcdef
  have hGneg : geometricSide f L < 0 := hneg
  have hpos : 0 < (-geometricSide f L)⁻¹ := inv_pos.mpr (neg_pos.mpr hGneg)
  have hcpos : 0 < c := Real.sqrt_pos.mpr hpos
  have hcsq : c ^ 2 = (-geometricSide f L)⁻¹ := Real.sq_sqrt hpos.le
  have hcf : EvenRealTest (fun u : ℝ => c * f u) := evenRealTest_const_mul c hf
  have hsupp' : ∀ u : ℝ, L < |u| → c * f u = 0 := by
    intro u hu
    rw [hsupp u hu, mul_zero]
  refine ⟨fun u => c * f u, L, hcf, hLpos, hsupp', ?_⟩
  rw [geometricSide_const_mul hf c L, hcsq]
  field_simp [ne_of_lt hGneg]

theorem geometricDetection_of_normalizedGeometricDetection
    (h : NormalizedGeometricDetection) : GeometricDetection := by
  intro ρ hρ hre him
  obtain ⟨f, L, hf, hLpos, hsupp, hneg⟩ := h ρ hρ hre him
  exact ⟨f, L, hf, hLpos, hsupp, by rw [hneg]; norm_num⟩

theorem normalizedGeometricDetection_iff :
    NormalizedGeometricDetection ↔ GeometricDetection :=
  ⟨geometricDetection_of_normalizedGeometricDetection,
    normalizedGeometricDetection_of_geometricDetection⟩

/-- The normalized hypothesis also suffices directly for `WeilConverse`. -/
theorem weilConverse_of_normalizedGeometricDetection
    (hEF : ExplicitFormula) (hArch : ArchimedeanIdentity)
    (hreal : NoRealNontrivialZero) (h : NormalizedGeometricDetection) : WeilConverse :=
  weilConverse_of_detection
    (detection_of_geometricDetection hEF hArch
      (geometricDetection_of_normalizedGeometricDetection h)) hreal

end WeilEF
