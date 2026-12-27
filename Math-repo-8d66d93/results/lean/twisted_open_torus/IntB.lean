import Dense3

set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma integral_comp_U (P : PellData) (g : Torus → ℝ) :
    ∫ x, g (U P x) ∂μT2 = ∫ x, g x ∂μT2 := by
  have hmp : MeasurePreserving (UPEquiv P) μT2 μT2 := measurePreserving_U P
  exact hmp.integral_comp' g

lemma integral_comp_U_iter (P : PellData) (k : ℕ) (g : Torus → ℝ) :
    ∫ x, g ((U P)^[k] x) ∂μT2 = ∫ x, g x ∂μT2 := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
      have hstep : (fun x : Torus => g ((U P)^[k + 1] x)) =
          fun x => (fun y => g (U P y)) ((U P)^[k] x) := by
        funext x
        rw [Function.iterate_succ_apply']
      rw [hstep, ih (fun y => g (U P y)), integral_comp_U P g]

def sigTAddHom : Torus →+ Torus where
  toFun := sigT
  map_zero' := by ext <;> simp [sigT]
  map_add' := by
    intro x y
    ext <;> simp [sigT] <;> abel

lemma sigTAddHom_coe : ⇑sigTAddHom = sigT := rfl

lemma measurePreserving_sigT : MeasurePreserving sigT μT2 μT2 := by
  have hsurj : Function.Surjective ⇑sigTAddHom := by
    intro x
    refine ⟨sigT x, ?_⟩
    change sigT (sigT x) = x
    ext <;> simp [sigT]
  have h := AddMonoidHom.measurePreserving (μ := μT2) (ν := μT2)
    continuous_sigT hsurj (by simp)
  simpa [sigTAddHom_coe] using h

def sigTEquiv : Torus ≃ᵐ Torus where
  toFun := sigT
  invFun := sigT
  left_inv := by intro x; ext <;> simp [sigT]
  right_inv := by intro x; ext <;> simp [sigT]
  measurable_toFun := continuous_sigT.measurable
  measurable_invFun := continuous_sigT.measurable

lemma integral_comp_sigT (g : Torus → ℝ) :
    ∫ x, g (sigT x) ∂μT2 = ∫ x, g x ∂μT2 := by
  have hmp : MeasurePreserving (sigTEquiv) μT2 μT2 := measurePreserving_sigT
  exact hmp.integral_comp' g

lemma integrable_H (P : PellData) : Integrable (H P) μT2 := by
  refine Integrable.of_bound (continuous_H P).aestronglyMeasurable (zeta6 * P.W) ?_
  filter_upwards with x
  exact norm_H_le P x

lemma integral_re_H_zero (P : PellData) :
    ∫ x, (H P x).re ∂μT2 = 0 := by
  have h := integral_re (integrable_H P)
  rw [integral_H_zero P] at h
  simpa using h

lemma integrable_re_H_comp (P : PellData) (k : ℕ) :
    Integrable (fun x : Torus => (H P ((U P)^[k] x)).re) μT2 := by
  have hcont : Continuous (fun x : Torus => (H P ((U P)^[k] x)).re) :=
    Complex.continuous_re.comp ((continuous_H P).comp (continuous_U_iter P k))
  refine Integrable.of_bound hcont.aestronglyMeasurable (zeta6 * P.W) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)

lemma integrable_re_H_comp_sigT (P : PellData) (k : ℕ) :
    Integrable (fun x : Torus => (H P ((U P)^[k] (sigT x))).re) μT2 := by
  have hcont : Continuous (fun x : Torus => (H P ((U P)^[k] (sigT x))).re) :=
    Complex.continuous_re.comp ((continuous_H P).comp
      ((continuous_U_iter P k).comp continuous_sigT))
  refine Integrable.of_bound hcont.aestronglyMeasurable (zeta6 * P.W) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)

lemma integral_re_H_U_iter (P : PellData) (k : ℕ) :
    ∫ x, (H P ((U P)^[k] x)).re ∂μT2 = 0 := by
  rw [integral_comp_U_iter P k (fun y => (H P y).re)]
  exact integral_re_H_zero P

lemma integral_re_H_iter_sigT (P : PellData) (k : ℕ) :
    ∫ x, (H P ((U P)^[k] (sigT x))).re ∂μT2 = 0 := by
  simpa [Function.comp_def] using
    integral_comp_sigT (fun y : Torus => (H P ((U P)^[k] y)).re) |>.trans
      (integral_re_H_U_iter P k)

lemma integral_B_zero (P : PellData) (K : ℕ) :
    ∫ x : Torus, B P K x ∂μT2 = 0 := by
  by_cases hK : K = 0
  · subst K
    simp [B]
  · unfold B
    simp_rw [Complex.add_re]
    rw [integral_const_mul]
    rw [integral_finsetSum]
    · have hterm : ∀ k ∈ Finset.range K,
          ∫ a : Torus, ((H P ((U P)^[k] a)).re +
            (H P ((U P)^[k] (sigT a))).re) ∂μT2 = 0 := by
        intro k hk
        rw [integral_add (integrable_re_H_comp P k) (integrable_re_H_comp_sigT P k),
          integral_re_H_U_iter P k, integral_re_H_iter_sigT P k, add_zero]
      have hsum0 : (∑ k ∈ Finset.range K,
          ∫ a : Torus, ((H P ((U P)^[k] a)).re +
            (H P ((U P)^[k] (sigT a))).re) ∂μT2) = 0 :=
        Finset.sum_eq_zero hterm
      simp [hK, hsum0]
    · intro k hk
      have hcont : Continuous (fun x : Torus =>
          (H P ((U P)^[k] x)).re + (H P ((U P)^[k] (sigT x))).re) :=
        (Complex.continuous_re.comp ((continuous_H P).comp (continuous_U_iter P k))).add
          (Complex.continuous_re.comp ((continuous_H P).comp
            ((continuous_U_iter P k).comp continuous_sigT)))
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (2 * (zeta6 * P.W)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have h1 : |(H P ((U P)^[k] x)).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      have h2 : |(H P ((U P)^[k] (sigT x))).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      calc |(H P ((U P)^[k] x)).re + (H P ((U P)^[k] (sigT x))).re|
          ≤ |(H P ((U P)^[k] x)).re| + |(H P ((U P)^[k] (sigT x))).re| := abs_add_le _ _
        _ ≤ 2 * (zeta6 * P.W) := by nlinarith

end T7

end
