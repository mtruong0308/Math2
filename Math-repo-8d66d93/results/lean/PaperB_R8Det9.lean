import Mathlib

open Matrix BigOperators

/-!
  Paper B, Theorem `thm:r8det9` (rank-8 determinant-9 genus): explicit integral
  Gram matrices for the four classes, their symmetry and even-diagonal
  certificates, and the exact genus-mass arithmetic.

  Not proved here: positivity, determinant 9, root counts, non-isometry,
  completeness, discriminant forms, automorphism groups and splitting data.
  See REPORT.md.
-/

namespace PaperB.R8Det9

/-- Gram matrix of the `A_8` class (Cartan matrix of `A_8`). -/
def GA8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2, -1,  0,  0,  0,  0,  0,  0;
     -1,  2, -1,  0,  0,  0,  0,  0;
      0, -1,  2, -1,  0,  0,  0,  0;
      0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

/-- Gram matrix of the `E_7`-glue class `L_{E_7}`. -/
def GE7 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0, -1;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  1;
      0,  0,  0, -1,  2, -1,  0, -1;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2,  1;
      0, -1,  0,  1, -1,  0,  1,  6]

/-- Gram matrix of the `D_7` class `L_{84}`. -/
def G84 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![10, 3, 6,  8,  0,  0,  0, 12;
      3, 4, 2,  4,  0,  0,  0,  6;
      6, 2, 6,  5,  0,  0,  0,  9;
      8, 4, 5, 10, -1,  0,  0, 12;
      0, 0, 0, -1,  2, -1,  0,  0;
      0, 0, 0,  0, -1,  2, -1,  0;
      0, 0, 0,  0,  0, -1,  2,  0;
     12, 6, 9, 12,  0,  0,  0, 18]

/-- Gram matrix of the `E_6 ⊕ A_2` class. -/
def GE6A2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2,  0,  0;
      0,  0,  0,  0,  0,  0,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

lemma GA8_symm : GA8ᵀ = GA8 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GA8]

lemma GE7_symm : GE7ᵀ = GE7 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GE7]

lemma G84_symm : G84ᵀ = G84 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G84]

lemma GE6A2_symm : GE6A2ᵀ = GE6A2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GE6A2]

lemma GA8_even_diag : ∀ i, Even (GA8 i i) := by
  intro i; fin_cases i <;> simp [GA8] <;> norm_num

lemma GE7_even_diag : ∀ i, Even (GE7 i i) := by
  intro i; fin_cases i <;> simp [GE7] <;> norm_num

lemma G84_even_diag : ∀ i, Even (G84 i i) := by
  intro i; fin_cases i <;> simp [G84] <;> norm_num

lemma GE6A2_even_diag : ∀ i, Even (GE6A2 i i) := by
  intro i; fin_cases i <;> simp [GE6A2] <;> norm_num

/-- Bundled symmetry and even-diagonal certificates for the four Gram matrices. -/
theorem r8det9_matrix_certificates :
    (GA8ᵀ = GA8 ∧ ∀ i, Even (GA8 i i)) ∧
    (GE7ᵀ = GE7 ∧ ∀ i, Even (GE7 i i)) ∧
    (G84ᵀ = G84 ∧ ∀ i, Even (G84 i i)) ∧
    (GE6A2ᵀ = GE6A2 ∧ ∀ i, Even (GE6A2 i i)) :=
  ⟨⟨GA8_symm, GA8_even_diag⟩, ⟨GE7_symm, GE7_even_diag⟩,
   ⟨G84_symm, G84_even_diag⟩, ⟨GE6A2_symm, GE6A2_even_diag⟩⟩

/-- The two classes of the genus `C_9, a ≡ 1` have `|O(L)| = 725760` and
`5806080`; their mass is `1/645120`. -/
lemma mass_genus_C9_a1 :
    (725760 : ℚ)⁻¹ + (5806080 : ℚ)⁻¹ = (645120 : ℚ)⁻¹ := by
  norm_num

/-- The genus `C_9, a ≡ 2` has one class of order `645120`, mass `1/645120`. -/
lemma mass_genus_C9_a2 :
    (645120 : ℚ)⁻¹ * 645120 = 1 := by
  norm_num

/-- The hyperbolic `C_3^2` genus has one class of order `1244160`, mass
`1/1244160`. -/
lemma mass_genus_C3sq_hyp :
    (1244160 : ℚ)⁻¹ * 1244160 = 1 := by
  norm_num

/-- Sum of the three genus masses in Theorem `thm:r8det9`. -/
lemma mass_sum_three_genera :
    (645120 : ℚ)⁻¹ + (645120 : ℚ)⁻¹ + (1244160 : ℚ)⁻¹ = 17 / 4354560 := by
  norm_num

/-- Sum of `1/|O(L)|` over the four classes in Theorem `thm:r8det9`. -/
lemma mass_sum_four_classes :
    (725760 : ℚ)⁻¹ + (5806080 : ℚ)⁻¹ + (645120 : ℚ)⁻¹ + (1244160 : ℚ)⁻¹
      = 17 / 4354560 := by
  norm_num

/-- Bundled genus-mass arithmetic of Theorem `thm:r8det9`. -/
theorem r8det9_mass_arithmetic :
    (725760 : ℚ)⁻¹ + (5806080 : ℚ)⁻¹ = (645120 : ℚ)⁻¹ ∧
    (645120 : ℚ)⁻¹ + (645120 : ℚ)⁻¹ + (1244160 : ℚ)⁻¹ = 17 / 4354560 ∧
    (725760 : ℚ)⁻¹ + (5806080 : ℚ)⁻¹ + (645120 : ℚ)⁻¹ + (1244160 : ℚ)⁻¹
      = 17 / 4354560 :=
  ⟨mass_genus_C9_a1, mass_sum_three_genera, mass_sum_four_classes⟩

#print axioms r8det9_matrix_certificates
#print axioms r8det9_mass_arithmetic

end PaperB.R8Det9
