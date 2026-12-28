import Mathlib
open scoped MatrixOrder ComplexOrder

/-!
# Finite-dimensional matrix analysis toolkit (Mathlib-only)

This file collects reusable facts about Hermitian matrices over `ℂ`, functional
calculus `hA.cfc f`, kernel projections, positive-semidefinite square roots,
Hermitian polar decomposition, and algebraic identities for Hermitian operators
that anticommute with a self-adjoint involution.

Everything is proved from `import Mathlib` alone.
-/

namespace MatrixToolkit
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Functional calculus for Hermitian matrices -/

lemma hermitian_cfc_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => (0 : ℝ)) = 0 := by
  ext i j
  simp [Matrix.IsHermitian.cfc, Matrix.diagonal, Matrix.mul_apply]

lemma hermitian_cfc_id {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun x => x) = A := by
  rw [← hA.cfc_eq (fun x => x)]
  exact _root_.cfc_id ℝ A hA.isSelfAdjoint

lemma hermitian_cfc_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ => (1 : ℝ)) = 1 := by
  rw [← hA.cfc_eq]
  exact _root_.cfc_const_one ℝ A hA.isSelfAdjoint

lemma hermitian_cfc_congr {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : hA.cfc f = hA.cfc g := by
  simp [Matrix.IsHermitian.cfc, Function.comp_def, h]

lemma hermitian_cfc_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x * g x) = hA.cfc f * hA.cfc g := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  change Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _ =
    Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _ *
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _
  rw [← map_mul]
  congr 1
  simp only [Function.comp_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact RCLike.ofReal_mul (f (hA.eigenvalues i)) (g (hA.eigenvalues i))

lemma hermitian_cfc_add {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x + g x) = hA.cfc f + hA.cfc g := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  change Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _ =
    Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _ +
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _
  rw [← map_add]
  congr 1
  ext i j
  simp only [Function.comp_def]
  by_cases h : i = j <;> simp [h, map_add]

lemma hermitian_cfc_sub {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x - g x) = hA.cfc f - hA.cfc g := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  change Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _ =
    Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _ -
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary _
  rw [← map_sub]
  congr 1
  ext i j
  simp only [Function.comp_def]
  by_cases h : i = j <;> simp [h, map_sub]

lemma hermitian_cfc_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  rw [Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

lemma hermitian_cfc_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [← hA.cfc_eq f]
  exact IsSelfAdjoint.isHermitian (IsSelfAdjoint.cfc (f := f) (a := A))

lemma hermitian_cfc_nonneg {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) : 0 ≤ hA.cfc f := by
  rw [← hA.cfc_eq f]
  exact _root_.cfc_nonneg (R := ℝ) (a := A) hf

/-! ## Positive semidefinite square roots -/

lemma sqrt_posSemidef {A : Matrix n n ℂ} (_hA : A.PosSemidef) :
    (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

lemma sqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A := by
  rw [← sq]
  exact CFC.sq_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA)

theorem existsUnique_posSemidef_sqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃! S : Matrix n n ℂ, S.PosSemidef ∧ S * S = A := by
  refine ⟨CFC.sqrt A, ⟨sqrt_posSemidef hA, sqrt_mul_self hA⟩, ?_⟩
  intro S hS
  exact (CFC.sqrt_unique hS.2 (Matrix.nonneg_iff_posSemidef.mpr hS.1)).symm

lemma sqrt_conj_eq {A R : Matrix n n ℂ} (hA : A.PosSemidef)
    (hR : R.IsHermitian) (hR2 : R * R = 1) (hRA : R * A * R = A) :
    R * CFC.sqrt A = CFC.sqrt A * R := by
  have hS : (CFC.sqrt A).PosSemidef := sqrt_posSemidef hA
  have hRsq : Matrix.conjTranspose R = R := hR.eq
  have hPSD : (R * CFC.sqrt A * R).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same R
    rwa [hRsq] at this
  have hsq : (R * CFC.sqrt A * R) * (R * CFC.sqrt A * R) = A := by
    calc (R * CFC.sqrt A * R) * (R * CFC.sqrt A * R)
        = R * CFC.sqrt A * (R * R) * CFC.sqrt A * R := by noncomm_ring
      _ = R * (CFC.sqrt A * CFC.sqrt A) * R := by
          rw [hR2]
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = R * A * R := by rw [sqrt_mul_self hA]
      _ = A := hRA
  have hfix : R * CFC.sqrt A * R = CFC.sqrt A := by
    rw [← CFC.sqrt_unique hsq (Matrix.nonneg_iff_posSemidef.mpr hPSD)]
  calc R * CFC.sqrt A = R * CFC.sqrt A * (R * R) := by
        rw [hR2, Matrix.mul_one]
    _ = (R * CFC.sqrt A * R) * R := by noncomm_ring
    _ = CFC.sqrt A * R := by rw [hfix]

/-! ## Kernel projection from the functional calculus -/

noncomputable def kerProj {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  hA.cfc (fun x => if x = 0 then (1 : ℝ) else 0)

lemma kerProj_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (kerProj hA).IsHermitian :=
  hermitian_cfc_isHermitian hA _

lemma kerProj_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    kerProj hA * kerProj hA = kerProj hA := by
  rw [kerProj, ← hermitian_cfc_mul hA]
  have h : hA.cfc (fun x : ℝ => (if x = 0 then (1 : ℝ) else 0) *
        (if x = 0 then (1 : ℝ) else 0)) =
      hA.cfc (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) := by
    apply hermitian_cfc_congr hA
    intro i; split_ifs <;> simp
  exact h

lemma mul_kerProj_eq_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * kerProj hA = 0 := by
  have hmul := hermitian_cfc_mul hA (fun x : ℝ => x)
    (fun x => if x = 0 then (1 : ℝ) else 0)
  rw [hermitian_cfc_id hA] at hmul
  have hzero : hA.cfc (fun x : ℝ => x * (if x = 0 then (1 : ℝ) else 0)) =
      hA.cfc (fun _ => (0 : ℝ)) := by
    apply hermitian_cfc_congr hA
    intro i
    by_cases h : hA.eigenvalues i = 0 <;> simp [h]
  rw [hzero, hermitian_cfc_zero hA] at hmul
  simpa [kerProj] using hmul.symm

lemma kerProj_mul_eq_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    kerProj hA * A = 0 := by
  have hmul := hermitian_cfc_mul hA (fun x => if x = 0 then (1 : ℝ) else 0)
    (fun x : ℝ => x)
  rw [hermitian_cfc_id hA] at hmul
  have hzero : hA.cfc (fun x : ℝ => (if x = 0 then (1 : ℝ) else 0) * x) =
      hA.cfc (fun _ => (0 : ℝ)) := by
    apply hermitian_cfc_congr hA
    intro i
    by_cases h : hA.eigenvalues i = 0 <;> simp [h]
  rw [hzero, hermitian_cfc_zero hA] at hmul
  simpa [kerProj] using hmul.symm

lemma kerProj_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (kerProj hA).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef, kerProj, ← hA.cfc_eq]
  apply _root_.cfc_nonneg
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  split_ifs <;> norm_num

lemma kerProj_trace_eq_card_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (kerProj hA).trace =
      (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card := by
  rw [kerProj, hermitian_cfc_trace hA]
  simp only [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : hA.eigenvalues i = 0 <;> simp [h]

/-! ## Hermitian polar decomposition `A = sign(A) * |A|` -/

noncomputable def spectralAbs {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  hA.cfc (fun x => |x|)

noncomputable def spectralSign {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  hA.cfc (fun x => if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else 0)

lemma spectralAbs_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (spectralAbs hA).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef, spectralAbs]
  apply hermitian_cfc_nonneg hA
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact abs_nonneg _

lemma spectralAbs_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectralAbs hA * spectralAbs hA = A * A := by
  have hAA : hA.cfc (fun x : ℝ => x * x) = A * A := by
    rw [hermitian_cfc_mul hA (fun x : ℝ => x) (fun x : ℝ => x), hermitian_cfc_id hA]
  calc spectralAbs hA * spectralAbs hA
      = hA.cfc (fun x : ℝ => |x| * |x|) := by
        rw [spectralAbs, hermitian_cfc_mul hA (fun x : ℝ => |x|) (fun x : ℝ => |x|)]
    _ = hA.cfc (fun x : ℝ => x * x) := by
        apply hermitian_cfc_congr hA
        intro i
        simp
    _ = A * A := hAA

lemma spectralSign_mul_abs {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectralSign hA * spectralAbs hA = A := by
  calc spectralSign hA * spectralAbs hA
      = hA.cfc (fun x : ℝ =>
          (if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else 0) * |x|) := by
        rw [spectralSign, spectralAbs, hermitian_cfc_mul hA]
    _ = hA.cfc (fun x : ℝ => x) := by
        apply hermitian_cfc_congr hA
        intro i
        rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
        · have h0 : ¬ (0 < hA.eigenvalues i) := not_lt.mpr h.le
          simp [h, h0, abs_of_neg h]
        · simp [h]
        · simp [h, abs_of_pos h]
    _ = A := hermitian_cfc_id hA

lemma spectralSign_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (spectralSign hA).IsHermitian :=
  hermitian_cfc_isHermitian hA _

lemma spectralSign_mul_self_eq_one_sub_kerProj {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectralSign hA * spectralSign hA =
      1 - hA.cfc (fun x => if x = 0 then (1 : ℝ) else 0) := by
  have h1 : 1 - hA.cfc (fun x => if x = 0 then (1 : ℝ) else 0)
      = hA.cfc (fun x : ℝ => (1 : ℝ) - (if x = 0 then (1 : ℝ) else 0)) := by
    rw [← hermitian_cfc_one hA, ← hermitian_cfc_sub hA]
  calc spectralSign hA * spectralSign hA
      = hA.cfc (fun x : ℝ =>
          (if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else 0) *
          (if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else 0)) := by
        rw [spectralSign, hermitian_cfc_mul hA]
    _ = hA.cfc (fun x : ℝ => (1 : ℝ) - (if x = 0 then (1 : ℝ) else 0)) := by
        apply hermitian_cfc_congr hA
        intro i
        rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
        · have h0 : ¬ (0 < hA.eigenvalues i) := not_lt.mpr h.le
          simp [h, h0, h.ne]
        · simp [h]
        · simp [h, h.ne']
    _ = 1 - hA.cfc (fun x => if x = 0 then (1 : ℝ) else 0) := h1.symm

/-! ## Algebraic identities for odd self-adjoint operators -/

lemma trace_eq_zero_of_conj_eq_neg {R D : Matrix n n ℂ} (hR2 : R * R = 1)
    (hodd : R * D * R = -D) : D.trace = 0 := by
  have h1 : D.trace = (R * D * R).trace := by
    rw [Matrix.trace_mul_cycle, hR2, Matrix.one_mul]
  rw [hodd, Matrix.trace_neg] at h1
  linear_combination (1 / 2 : ℂ) * h1

lemma conj_pow_eq_neg_pow {R D : Matrix n n ℂ} (hR2 : R * R = 1)
    (hodd : R * D * R = -D) (k : ℕ) : R * D ^ k * R = (-D) ^ k := by
  induction k with
  | zero => simp [hR2]
  | succ k ih =>
      have hstep : R * D ^ (k + 1) * R = R * D * D ^ k * R := by
        rw [pow_succ']
        simp only [Matrix.mul_assoc]
      have hsplit : (R * D * R) * (R * D ^ k * R) = R * D * D ^ k * R := by
        calc (R * D * R) * (R * D ^ k * R)
            = R * D * (R * R) * D ^ k * R := by simp only [Matrix.mul_assoc]
          _ = R * D * D ^ k * R := by
              rw [hR2]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
      calc R * D ^ (k + 1) * R
          = (R * D * R) * (R * D ^ k * R) := hstep.trans hsplit.symm
        _ = (-D) * (-D) ^ k := by rw [hodd, ih]
        _ = (-D) ^ (k + 1) := by rw [pow_succ']

lemma trace_pow_eq_zero_of_odd {R D : Matrix n n ℂ} (hR2 : R * R = 1)
    (hodd : R * D * R = -D) {k : ℕ} (hk : Odd k) : (D ^ k).trace = 0 := by
  apply trace_eq_zero_of_conj_eq_neg hR2
  rw [conj_pow_eq_neg_pow hR2 hodd k]
  exact hk.neg_pow D

lemma charpoly_eq_neg_of_odd {R D : Matrix n n ℂ} (hR2 : R * R = 1)
    (hodd : R * D * R = -D) : (-D).charpoly = D.charpoly := by
  let u : (Matrix n n ℂ)ˣ := ⟨R, R, by simp [hR2], by simp [hR2]⟩
  have hconj := Matrix.charpoly_units_conj u D
  have hu : (u : Matrix n n ℂ) = R := rfl
  rw [hu] at hconj
  have hRinv : R⁻¹ = R := Matrix.inv_eq_right_inv hR2
  rw [hRinv, hodd] at hconj
  exact hconj

lemma eigenvalues_sq_eq_one_of_involution {R : Matrix n n ℂ} (hR : R.IsHermitian)
    (hR2 : R * R = 1) (i : n) : (hR.eigenvalues i) ^ 2 = 1 := by
  let v : EuclideanSpace ℂ n := hR.eigenvectorBasis i
  have hv : R.mulVec (v : n → ℂ) = (hR.eigenvalues i : ℂ) • (v : n → ℂ) := by
    simpa [v] using hR.mulVec_eigenvectorBasis i
  have h2 : R.mulVec (R.mulVec (v : n → ℂ)) = (v : n → ℂ) := by
    have h1 : (R * R).mulVec (v : n → ℂ) =
        (1 : Matrix n n ℂ).mulVec (v : n → ℂ) := by
      rw [hR2]
    simpa [Matrix.mulVec_mulVec, Matrix.one_mulVec] using h1
  rw [hv, Matrix.mulVec_smul, hv, smul_smul] at h2
  have hne : (v : n → ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖v‖ = 1 := by
      exact OrthonormalBasis.norm_eq_one (hR.eigenvectorBasis) i
    have hvne : v = 0 := (WithLp.ofLp_eq_zero (p := (2 : ENNReal))).mp h
    rw [hvne] at hnorm
    simp at hnorm
  have hc : ((hR.eigenvalues i : ℂ) * (hR.eigenvalues i : ℂ)) = 1 := by
    have hzero : (((hR.eigenvalues i : ℂ) * (hR.eigenvalues i : ℂ) - 1) •
        (v : n → ℂ)) = 0 := by
      rw [sub_smul, one_smul, h2, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  have hc_real : hR.eigenvalues i * hR.eigenvalues i = 1 := by
    exact_mod_cast hc
  simpa [sq] using hc_real

lemma eigenvalues_eq_one_or_neg_one_of_involution {R : Matrix n n ℂ} (hR : R.IsHermitian)
    (hR2 : R * R = 1) (i : n) : hR.eigenvalues i = 1 ∨ hR.eigenvalues i = -1 := by
  have h := eigenvalues_sq_eq_one_of_involution hR hR2 i
  have h' : (hR.eigenvalues i - 1) * (hR.eigenvalues i + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp h' with h1 | h2
  · left; linarith
  · right; linarith

end MatrixToolkit

#print axioms MatrixToolkit.existsUnique_posSemidef_sqrt
#print axioms MatrixToolkit.sqrt_conj_eq
#print axioms MatrixToolkit.kerProj_mul_self
#print axioms MatrixToolkit.mul_kerProj_eq_zero
#print axioms MatrixToolkit.kerProj_trace_eq_card_zero
#print axioms MatrixToolkit.spectralSign_mul_abs
#print axioms MatrixToolkit.spectralSign_mul_self_eq_one_sub_kerProj
#print axioms MatrixToolkit.trace_pow_eq_zero_of_odd
#print axioms MatrixToolkit.charpoly_eq_neg_of_odd
#print axioms MatrixToolkit.eigenvalues_eq_one_or_neg_one_of_involution
