import Mathlib
open scoped MatrixOrder ComplexOrder

/-!
# The finite cycle graph Laplacian

For `N ≥ 1` this file defines the nearest-neighbour cycle Laplacian
`L_N u (j) = 2 u j - u (j+1) - u (j-1)` on functions `ZMod N → ℂ`, proves the
discrete energy identity

`∑ j, conj(u j) L_N u j = ∑ j, |u (j+1) - u j|^2`,

and deduces that `L_N` is Hermitian and positive semidefinite, with kernel
consisting of shift-invariant functions (in particular constants).  It also
records existence and uniqueness of a positive-semidefinite square root of
`L_N`.  This is a supporting finite-dimensional toolkit result for B05-04
Theorem 8 / Proposition 9.
-/

namespace CycleLaplacian
variable {ι : Type*} [Fintype ι]

lemma sum_star_mul_self_eq_zero_iff (w : ι → ℂ) :
    ∑ i, star (w i) * w i = 0 ↔ ∀ i, w i = 0 := by
  have hcast : (∑ i, star (w i) * w i) = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  constructor
  · intro h i
    rw [hcast] at h
    have hsum : ∑ k, Complex.normSq (w k) = 0 := by
      exact_mod_cast h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg (w k))).mp hsum i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (by simpa using hi)
  · intro h
    rw [hcast]
    simp [h]

section Cycle
variable {N : ℕ} [NeZero N]

/-- Nearest-neighbour cycle graph Laplacian on `ZMod N → ℂ`. -/
def cycleL (N : ℕ) [NeZero N] (u : ZMod N → ℂ) : ZMod N → ℂ :=
  fun j => 2 * u j - u (j + 1) - u (j - 1)

lemma sum_shift (f : ZMod N → ℂ) :
    ∑ j : ZMod N, f (j + 1) = ∑ j : ZMod N, f j := by
  simpa using Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
    (fun j => f (j + 1)) f (fun j => rfl)

/-- Discrete integration by parts / energy identity for the cycle Laplacian. -/
lemma cycleL_energy (u : ZMod N → ℂ) :
    ∑ j : ZMod N, star (u j) * cycleL N u j
      = ∑ j : ZMod N, star (u (j + 1) - u j) * (u (j + 1) - u j) := by
  let a : ZMod N → ℂ := fun j => star (u j) * u j
  let b : ZMod N → ℂ := fun j => star (u j) * u (j + 1)
  let c : ZMod N → ℂ := fun j => star (u j) * u (j - 1)
  have hL : ∑ j : ZMod N, star (u j) * cycleL N u j
      = ∑ j : ZMod N, (2 * a j - b j - c j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [cycleL, a, b, c]
    ring_nf
  have hLsum : ∑ j : ZMod N, (2 * a j - b j - c j)
      = 2 * (∑ j : ZMod N, a j) - (∑ j : ZMod N, b j) - (∑ j : ZMod N, c j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : ∑ j : ZMod N, star (u (j + 1) - u j) * (u (j + 1) - u j)
      = ∑ j : ZMod N, (a (j + 1) + a j - c (j + 1) - b j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [a, b, c, star_sub, sub_mul, mul_sub]
    ring_nf
  have hRsum : ∑ j : ZMod N, (a (j + 1) + a j - c (j + 1) - b j)
      = 2 * (∑ j : ZMod N, a j) - (∑ j : ZMod N, b j) - (∑ j : ZMod N, c j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ j : ZMod N, a (j + 1) = ∑ j : ZMod N, a j := sum_shift a
    have hc : ∑ j : ZMod N, c (j + 1) = ∑ j : ZMod N, c j := sum_shift c
    rw [ha, hc]
    ring_nf
  rw [hL, hLsum, hR, hRsum]

lemma cycleL_energy_eq_zero_iff (u : ZMod N → ℂ) :
    cycleL N u = 0 ↔ ∀ j : ZMod N, u (j + 1) = u j := by
  constructor
  · intro h j
    have henergy := cycleL_energy u
    rw [h] at henergy
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at henergy
    have hsum : ∑ k : ZMod N, star (u (k + 1) - u k) * (u (k + 1) - u k) = 0 :=
      henergy.symm
    exact sub_eq_zero.mp ((sum_star_mul_self_eq_zero_iff _).mp hsum j)
  · intro h
    funext j
    have h1 : u (j + 1) = u j := h j
    have h2 : u (j - 1) = u j := by
      have := (h (j - 1)).symm
      simpa using this
    simp only [cycleL, Pi.zero_apply, h1, h2]
    ring_nf

lemma cycleL_energy_nonneg (u : ZMod N → ℂ) :
    0 ≤ ∑ j : ZMod N, star (u j) * cycleL N u j := by
  rw [cycleL_energy]
  have hcast : (∑ j : ZMod N, star (u (j + 1) - u j) * (u (j + 1) - u j))
      = ((∑ j : ZMod N, Complex.normSq (u (j + 1) - u j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [hcast, Complex.nonneg_iff]
  constructor
  · simp [Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (u (j + 1) - u j))]
  · simp

/-- Matrix of the cycle graph Laplacian in the standard basis of `ZMod N`. -/
def lapMat (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => (if i = j then (2 : ℂ) else 0) + (if j = i + 1 then (-1 : ℂ) else 0)
    + (if j = i - 1 then (-1 : ℂ) else 0)

lemma sum_ite_eq_mul (a : ZMod N) (u : ZMod N → ℂ) (c : ℂ) :
    ∑ j : ZMod N, (if j = a then c else 0) * u j = c * u a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp at h

lemma lapMat_mulVec (u : ZMod N → ℂ) : (lapMat N).mulVec u = cycleL N u := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  simp only [lapMat, add_mul, Finset.sum_add_distrib, cycleL]
  have h1 : ∑ j : ZMod N, (if i = j then (2 : ℂ) else 0) * u j = 2 * u i := by
    rw [show (∑ j : ZMod N, (if i = j then (2 : ℂ) else 0) * u j)
        = ∑ j : ZMod N, (if j = i then (2 : ℂ) else 0) * u j from by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j <;> simp [h, eq_comm]]
    exact sum_ite_eq_mul i u 2
  have h2 : ∑ j : ZMod N, (if j = i + 1 then (-1 : ℂ) else 0) * u j = -u (i + 1) := by
    rw [sum_ite_eq_mul (i + 1) u (-1), neg_one_mul]
  have h3 : ∑ j : ZMod N, (if j = i - 1 then (-1 : ℂ) else 0) * u j = -u (i - 1) := by
    rw [sum_ite_eq_mul (i - 1) u (-1), neg_one_mul]
  rw [h1, h2, h3]
  ring_nf

lemma lapMat_isHermitian (N : ℕ) [NeZero N] : (lapMat N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, lapMat]
  have hs1 : star (if j = i then (2 : ℂ) else 0) = if j = i then (2 : ℂ) else 0 := by
    split_ifs <;> simp
  have hs2 : star (if i = j + 1 then (-1 : ℂ) else 0) =
      if i = j + 1 then (-1 : ℂ) else 0 := by
    split_ifs <;> simp
  have hs3 : star (if i = j - 1 then (-1 : ℂ) else 0) =
      if i = j - 1 then (-1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [star_add, star_add, hs1, hs2, hs3]
  have h1 : (j = i + 1) ↔ (i = j - 1) := by
    constructor <;> intro h <;> rw [h] <;> simp
  have h2 : (j = i - 1) ↔ (i = j + 1) := by
    constructor <;> intro h <;> rw [h] <;> simp
  have h0 : (j = i) ↔ (i = j) := eq_comm
  simp only [h0, h1, h2]
  ring_nf

lemma lapMat_energy (u : ZMod N → ℂ) :
    ∑ i : ZMod N, star (u i) * ((lapMat N).mulVec u i) =
      ∑ j : ZMod N, star (u (j + 1) - u j) * (u (j + 1) - u j) := by
  rw [lapMat_mulVec]
  exact cycleL_energy u

lemma lapMat_posSemidef (N : ℕ) [NeZero N] : (lapMat N).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (lapMat_isHermitian N)
  intro u
  have hdot : star u ⬝ᵥ ((lapMat N).mulVec u) =
      ∑ i : ZMod N, star (u i) * ((lapMat N).mulVec u i) := rfl
  rw [hdot, lapMat_energy]
  have hcast : (∑ j : ZMod N, star (u (j + 1) - u j) * (u (j + 1) - u j))
      = ((∑ j : ZMod N, Complex.normSq (u (j + 1) - u j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [hcast, Complex.nonneg_iff]
  constructor
  · simp [Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (u (j + 1) - u j))]
  · simp

lemma lapMat_kernel_iff (u : ZMod N → ℂ) :
    (lapMat N).mulVec u = 0 ↔ ∀ j : ZMod N, u (j + 1) = u j := by
  rw [lapMat_mulVec, cycleL_energy_eq_zero_iff]

lemma lapMat_const_kernel (c : ℂ) :
    (lapMat N).mulVec (fun _ : ZMod N => c) = 0 := by
  rw [lapMat_mulVec, cycleL_energy_eq_zero_iff]
  intro j; rfl

lemma lapMat_energy_nonneg (u : ZMod N → ℂ) :
    0 ≤ ∑ i : ZMod N, star (u i) * ((lapMat N).mulVec u i) := by
  rw [lapMat_energy]
  have hcast : (∑ j : ZMod N, star (u (j + 1) - u j) * (u (j + 1) - u j))
      = ((∑ j : ZMod N, Complex.normSq (u (j + 1) - u j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [hcast, Complex.nonneg_iff]
  constructor
  · simp [Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (u (j + 1) - u j))]
  · simp

lemma sqrt_posSemidef {A : Matrix (ZMod N) (ZMod N) ℂ} (_hA : A.PosSemidef) :
    (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

lemma sqrt_mul_self {A : Matrix (ZMod N) (ZMod N) ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A := by
  rw [← sq]
  exact CFC.sq_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA)

/-- Existence and uniqueness of the positive-semidefinite square root of the
cycle Laplacian matrix. -/
theorem lapMat_sqrt_existsUnique (N : ℕ) [NeZero N] :
    ∃! S : Matrix (ZMod N) (ZMod N) ℂ, S.PosSemidef ∧ S * S = lapMat N := by
  refine ⟨CFC.sqrt (lapMat N),
    ⟨sqrt_posSemidef (lapMat_posSemidef N), sqrt_mul_self (lapMat_posSemidef N)⟩, ?_⟩
  intro S hS
  exact (CFC.sqrt_unique hS.2 (Matrix.nonneg_iff_posSemidef.mpr hS.1)).symm

end Cycle
end CycleLaplacian

#print axioms CycleLaplacian.cycleL_energy
#print axioms CycleLaplacian.cycleL_energy_eq_zero_iff
#print axioms CycleLaplacian.lapMat_isHermitian
#print axioms CycleLaplacian.lapMat_posSemidef
#print axioms CycleLaplacian.lapMat_kernel_iff
#print axioms CycleLaplacian.lapMat_sqrt_existsUnique
