import Mathlib
open scoped ComplexOrder

/-!
# Finite-dimensional graded index theorem for odd self-adjoint operators

Let `E` be a finite-dimensional complex inner product space, `D` a symmetric
endomorphism and `R` a symmetric involution with `R * D * R = -D`.

We prove that the graded dimension of `ker D` with respect to the `±1`
eigenspaces of `R` equals `trace R`:

`finrank ker (D|E₊) - finrank ker (D|E₋) = trace R`.

This is the abstract finite-dimensional form of the spectral/index part of
B05-04 (Theorems 1, 2, 6).  Everything is proved from `import Mathlib` alone.
-/

namespace GradedIndex

section Basic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Spectral projection onto the `+1` eigenspace of `R`. -/
noncomputable def Pp (R : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (1/2 : ℂ) • (1 + R)

/-- Spectral projection onto the `-1` eigenspace of `R`. -/
noncomputable def Pm (R : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (1/2 : ℂ) • (1 - R)

variable {R : E →ₗ[ℂ] E}

lemma Pp_add_Pm : Pp R + Pm R = 1 := by
  ext x
  simp [Pp, Pm]
  module

lemma Pp_sub_Pm : Pp R - Pm R = R := by
  ext x
  simp [Pp, Pm]
  module

lemma Pp_idem (hR2 : R * R = 1) : Pp R * Pp R = Pp R := by
  ext x
  have hRR : R (R x) = x := by
    have := congrArg (fun T : E →ₗ[ℂ] E => T x) hR2
    simpa using this
  simp [Pp, hRR]
  module

lemma Pm_idem (hR2 : R * R = 1) : Pm R * Pm R = Pm R := by
  ext x
  have hRR : R (R x) = x := by
    have := congrArg (fun T : E →ₗ[ℂ] E => T x) hR2
    simpa using this
  simp [Pm, hRR]
  module

lemma range_Pp (hR2 : R * R = 1) :
    (Pp R).range = Module.End.eigenspace R (1 : ℂ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    have hRR : R (R y) = y := by
      have := congrArg (fun T : E →ₗ[ℂ] E => T y) hR2
      simpa using this
    simp [Pp, hRR]
    module
  · intro hx
    rw [Module.End.mem_eigenspace_iff] at hx
    refine ⟨x, ?_⟩
    simp [Pp, hx]
    module

lemma range_Pm (hR2 : R * R = 1) :
    (Pm R).range = Module.End.eigenspace R (-1 : ℂ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    have hRR : R (R y) = y := by
      have := congrArg (fun T : E →ₗ[ℂ] E => T y) hR2
      simpa using this
    simp [Pm, hRR]
    module
  · intro hx
    rw [Module.End.mem_eigenspace_iff] at hx
    refine ⟨x, ?_⟩
    simp [Pm, hx]
    module

variable {D : E →ₗ[ℂ] E}

lemma D_maps_Pp_to_Pm (_hR2 : R * R = 1) (hodd : R * D * R = -D)
    {x : E} (hx : x ∈ Module.End.eigenspace R (1 : ℂ)) :
    D x ∈ Module.End.eigenspace R (-1 : ℂ) := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have hRx : R x = x := by simpa using hx
  have hcomp : (R * D * R) x = (-D) x := by rw [hodd]
  rw [Module.End.mul_apply, Module.End.mul_apply, hRx] at hcomp
  rw [hcomp]
  simp

lemma D_maps_Pm_to_Pp (_hR2 : R * R = 1) (hodd : R * D * R = -D)
    {x : E} (hx : x ∈ Module.End.eigenspace R (-1 : ℂ)) :
    D x ∈ Module.End.eigenspace R (1 : ℂ) := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have hRx : R x = -x := by simpa using hx
  have hcomp : (R * D * R) x = (-D) x := by rw [hodd]
  rw [Module.End.mul_apply, Module.End.mul_apply, hRx] at hcomp
  simp only [map_neg, LinearMap.neg_apply] at hcomp
  have hR : R (D x) = D x := neg_injective hcomp
  rw [hR]
  simp

/-- Restriction of the odd operator `D` from the `+1` eigenspace to the `-1` eigenspace. -/
noncomputable def resPlus (hR2 : R * R = 1) (hodd : R * D * R = -D) :
    Module.End.eigenspace R (1 : ℂ) →ₗ[ℂ] Module.End.eigenspace R (-1 : ℂ) where
  toFun x := ⟨D x.1, D_maps_Pp_to_Pm hR2 hodd x.2⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- Restriction of the odd operator `D` from the `-1` eigenspace to the `+1` eigenspace. -/
noncomputable def resMinus (hR2 : R * R = 1) (hodd : R * D * R = -D) :
    Module.End.eigenspace R (-1 : ℂ) →ₗ[ℂ] Module.End.eigenspace R (1 : ℂ) where
  toFun x := ⟨D x.1, D_maps_Pm_to_Pp hR2 hodd x.2⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

end Basic

section Trace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {R D : E →ₗ[ℂ] E}

lemma resMinus_eq_adjoint (hD : D.IsSymmetric) (hR2 : R * R = 1)
    (hodd : R * D * R = -D) :
    resMinus hR2 hodd = LinearMap.adjoint (resPlus hR2 hodd) := by
  rw [LinearMap.eq_adjoint_iff]
  intro y x
  change inner ℂ (D y.1) x.1 = inner ℂ y.1 (D x.1)
  rw [hD y.1 x.1]

lemma trace_Pp (hR2 : R * R = 1) :
    LinearMap.trace ℂ E (Pp R) =
      (Module.finrank ℂ (Module.End.eigenspace R (1 : ℂ)) : ℂ) := by
  have hidem : IsIdempotentElem (Pp R) := Pp_idem hR2
  have hproj : LinearMap.IsProj (LinearMap.range (Pp R)) (Pp R) :=
    LinearMap.IsIdempotentElem.isProj_range _ hidem
  have htr := hproj.trace
  rw [range_Pp hR2] at htr
  exact htr

lemma trace_Pm (hR2 : R * R = 1) :
    LinearMap.trace ℂ E (Pm R) =
      (Module.finrank ℂ (Module.End.eigenspace R (-1 : ℂ)) : ℂ) := by
  have hidem : IsIdempotentElem (Pm R) := Pm_idem hR2
  have hproj : LinearMap.IsProj (LinearMap.range (Pm R)) (Pm R) :=
    LinearMap.IsIdempotentElem.isProj_range _ hidem
  have htr := hproj.trace
  rw [range_Pm hR2] at htr
  exact htr

lemma trace_R_eq (hR2 : R * R = 1) :
    LinearMap.trace ℂ E R =
      (Module.finrank ℂ (Module.End.eigenspace R (1 : ℂ)) : ℂ) -
      (Module.finrank ℂ (Module.End.eigenspace R (-1 : ℂ)) : ℂ) := by
  have hsub : R = Pp R - Pm R := (Pp_sub_Pm).symm
  calc LinearMap.trace ℂ E R
      = LinearMap.trace ℂ E (Pp R - Pm R) :=
          congrArg (fun T => LinearMap.trace ℂ E T) hsub
    _ = LinearMap.trace ℂ E (Pp R) - LinearMap.trace ℂ E (Pm R) := map_sub _ _ _
    _ = (Module.finrank ℂ (Module.End.eigenspace R (1 : ℂ)) : ℂ) -
        (Module.finrank ℂ (Module.End.eigenspace R (-1 : ℂ)) : ℂ) := by
        rw [trace_Pp hR2, trace_Pm hR2]

lemma rank_resMinus_eq_rank_resPlus (hD : D.IsSymmetric) (hR2 : R * R = 1)
    (hodd : R * D * R = -D) :
    Module.finrank ℂ (resMinus hR2 hodd).range =
      Module.finrank ℂ (resPlus hR2 hodd).range := by
  rw [resMinus_eq_adjoint hD hR2 hodd]
  exact LinearMap.finrank_range_adjoint (resPlus hR2 hodd)

/-- Finite-dimensional graded index theorem: for an odd self-adjoint operator,
the graded kernel dimension equals `trace R`. -/
theorem graded_index_eq_trace (hD : D.IsSymmetric) (hR2 : R * R = 1)
    (hodd : R * D * R = -D) :
    (Module.finrank ℂ (LinearMap.ker (resPlus hR2 hodd)) : ℂ) -
      (Module.finrank ℂ (LinearMap.ker (resMinus hR2 hodd)) : ℂ) =
      LinearMap.trace ℂ E R := by
  have hB := LinearMap.finrank_range_add_finrank_ker (resPlus hR2 hodd)
  have hC := LinearMap.finrank_range_add_finrank_ker (resMinus hR2 hodd)
  have hrank := rank_resMinus_eq_rank_resPlus hD hR2 hodd
  have htrace := trace_R_eq (R := R) hR2
  have hBc : (Module.finrank ℂ (resPlus hR2 hodd).range : ℂ) +
      (Module.finrank ℂ (LinearMap.ker (resPlus hR2 hodd)) : ℂ) =
      (Module.finrank ℂ (Module.End.eigenspace R (1 : ℂ)) : ℂ) := by
    exact_mod_cast hB
  have hCc : (Module.finrank ℂ (resMinus hR2 hodd).range : ℂ) +
      (Module.finrank ℂ (LinearMap.ker (resMinus hR2 hodd)) : ℂ) =
      (Module.finrank ℂ (Module.End.eigenspace R (-1 : ℂ)) : ℂ) := by
    exact_mod_cast hC
  have hRc : (Module.finrank ℂ (resMinus hR2 hodd).range : ℂ) =
      (Module.finrank ℂ (resPlus hR2 hodd).range : ℂ) := by
    exact_mod_cast hrank
  rw [htrace]
  linear_combination hBc - hCc + hRc

/-- Finite-dimensional index rigidity: the graded kernel index of an odd
self-adjoint operator depends only on the grading involution `R`. -/
theorem graded_index_eq_of_odd_deformation {D₁ D₂ : E →ₗ[ℂ] E}
    (hD₁ : D₁.IsSymmetric) (hodd₁ : R * D₁ * R = -D₁)
    (hD₂ : D₂.IsSymmetric) (hodd₂ : R * D₂ * R = -D₂) :
    (Module.finrank ℂ (LinearMap.ker (resPlus hR2 hodd₁)) : ℂ) -
      (Module.finrank ℂ (LinearMap.ker (resMinus hR2 hodd₁)) : ℂ) =
    (Module.finrank ℂ (LinearMap.ker (resPlus hR2 hodd₂)) : ℂ) -
      (Module.finrank ℂ (LinearMap.ker (resMinus hR2 hodd₂)) : ℂ) := by
  rw [graded_index_eq_trace hD₁ hR2 hodd₁, graded_index_eq_trace hD₂ hR2 hodd₂]

end Trace

end GradedIndex

#print axioms GradedIndex.graded_index_eq_trace
#print axioms GradedIndex.graded_index_eq_of_odd_deformation
#print axioms GradedIndex.trace_R_eq
#print axioms GradedIndex.rank_resMinus_eq_rank_resPlus
