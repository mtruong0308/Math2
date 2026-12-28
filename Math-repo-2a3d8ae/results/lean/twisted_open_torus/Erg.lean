import Link

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

def UAddHom (P : PellData) : Torus →+ Torus where
  toFun := U P
  map_zero' := by
    ext <;> simp [U]
  map_add' := by
    intro x y
    ext <;> simp [U, smul_add, add_smul] <;> abel

lemma UAddHom_coe (P : PellData) : ⇑(UAddHom P) = U P := rfl

instance isAddHaar_μT2 : μT2.IsAddHaarMeasure := by
  unfold μT2 μT
  infer_instance

lemma measurePreserving_U (P : PellData) : MeasurePreserving (U P) μT2 μT2 := by
  have hcont : Continuous ⇑(UAddHom P) := continuous_U P
  have hsurj : Function.Surjective ⇑(UAddHom P) := by
    intro x
    exact ⟨Uinv P x, U_Uinv P x⟩
  have h := AddMonoidHom.measurePreserving (μ := μT2) (ν := μT2) hcont hsurj
    (by simp)
  simpa [UAddHom_coe] using h

end T7

namespace T7
open TwistedTorus TwistedOpen3

def eT : Torus ≃ᵐ UnitAddTorus (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := AddT)).symm

/-- The product Haar (probability) measure on `UnitAddTorus (Fin 2)`, matching the
measure used by Mathlib's multivariate Fourier basis. -/
noncomputable def νU : Measure (UnitAddTorus (Fin 2)) :=
  (volume : Measure (UnitAddTorus (Fin 2)))

lemma measurePreserving_eT : MeasurePreserving eT μT2 νU := by
  change MeasurePreserving eT μT2 (volume : Measure (UnitAddTorus (Fin 2)))
  have h := (MeasureTheory.measurePreserving_piFinTwo
      (α := fun _ : Fin 2 => AddT)
      (μ := fun _ : Fin 2 => AddCircle.haarAddCircle)).symm
  have hfun : ⇑eT = ⇑(MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddT)).symm := by
    funext x
    ext i
    fin_cases i <;> simp [eT, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
  rw [hfun]
  have hvol : (volume : Measure (UnitAddTorus (Fin 2))) =
      Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle) := rfl
  rw [hvol]
  exact h

lemma continuous_Uinv (P : PellData) : Continuous (Uinv P) := by
  unfold Uinv
  fun_prop

def UPEquiv (P : PellData) : Torus ≃ᵐ Torus where
  toFun := U P
  invFun := Uinv P
  left_inv := Uinv_U P
  right_inv := U_Uinv P
  measurable_toFun := (continuous_U P).measurable
  measurable_invFun := (continuous_Uinv P).measurable

def U2Equiv (P : PellData) : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) :=
  (eT.symm.trans (UPEquiv P)).trans eT

abbrev U2 (P : PellData) (v : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) := U2Equiv P v

lemma U2_apply (P : PellData) (v : UnitAddTorus (Fin 2)) :
    U2 P v = eT (U P (eT.symm v)) := rfl

lemma mp_U2 (P : PellData) : MeasurePreserving (U2 P) νU νU := by
  have h1 : MeasurePreserving eT.symm νU μT2 := measurePreserving_eT.symm
  have h2 : MeasurePreserving (UPEquiv P) μT2 μT2 := measurePreserving_U P
  have h3 : MeasurePreserving eT μT2 νU := measurePreserving_eT
  exact (h1.trans h2).trans h3

end T7

namespace T7
open TwistedTorus TwistedOpen3

def funToPair (n : Fin 2 → ℤ) : ℤ × ℤ := (n 0, n 1)

def pairToFun (p : ℤ × ℤ) : Fin 2 → ℤ := fun i => if i = 0 then p.1 else p.2

def Mfun (P : PellData) (n : Fin 2 → ℤ) : Fin 2 → ℤ :=
  pairToFun (Mmul P (funToPair n))

lemma pairToFun_funToPair (n : Fin 2 → ℤ) : pairToFun (funToPair n) = n := by
  funext i
  fin_cases i <;> simp [pairToFun, funToPair]

lemma funToPair_pairToFun (p : ℤ × ℤ) : funToPair (pairToFun p) = p := by
  ext <;> simp [funToPair, pairToFun]

lemma mFourier_eT (x : Torus) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (eT x) = torusChar x (funToPair n) := by
  simp [UnitAddTorus.mFourier, eT, funToPair, torusChar_eq_fourier,
    MeasurableEquiv.finTwoArrow_symm_apply]

lemma torusChar_U (P : PellData) (x : Torus) (n : ℤ × ℤ) :
    torusChar (U P x) n = torusChar x (Mmul P n) := by
  unfold torusChar
  rw [pair_U]

lemma mFourier_U2 (P : PellData) (v : UnitAddTorus (Fin 2)) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (U2 P v) = UnitAddTorus.mFourier (Mfun P n) v := by
  rw [U2_apply, mFourier_eT, torusChar_U]
  conv_rhs => rw [← eT.apply_symm_apply v]
  rw [mFourier_eT]
  simp [Mfun, funToPair_pairToFun]

end T7

end
