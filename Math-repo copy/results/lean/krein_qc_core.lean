/-
Finite core of Krein-machine soundness (machine-checked).

Setting.  V = C^n with the standard positive-definite form;  D = diag(s) with
s : n -> R, s i = +-1, is the canonical fundamental symmetry of a Krein space
(eta = eta* = eta^{-1}).  For a vector v : n -> C,
    <v|D|v> = sum_i conj(v i) * s i * v i = sum_i s i * normSq(v i),
a real number which is a *difference* of two nonnegative sums.

Contents.
  * kform            : the indefinite form <v|D|w>
  * kform_eq_dotProduct, kform_self_normSq
  * kform_comp       : invariance of the indefinite form under a D-unitary matrix
  * rankOne_mulVec, rankOne_conjTranspose
  * prob_rankOne     : the Krein outcome weight of a basis measurement is +-(normSq)
  * sum_prob, krein_total : the signed weights sum to <psi|D|psi>
  * sign_split       : the total splits into (positive sector mass) - (negative sector mass)
  * the two-dimensional hyperbolic counterexample: a D-unitary that is not unitary
-/

import Mathlib

open Matrix

namespace KreinCore

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### 1. The indefinite form and its invariance -/

/-- The indefinite sesquilinear form `⟨v|D|w⟩ = ∑ i, conj (v i) * s i * w i`
attached to `D = diagonal s`. -/
noncomputable def kform (s : n → ℂ) (v w : n → ℂ) : ℂ := ∑ i, star (v i) * s i * w i

lemma kform_eq_dotProduct (s : n → ℂ) (v w : n → ℂ) :
    kform s v w = star v ⬝ᵥ (diagonal s *ᵥ w) := by
  simp only [kform, dotProduct, mulVec, diagonal_apply, Pi.star_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]

/-- `⟨v|D|v⟩` written with `Complex.normSq`: a real number, and a signed sum. -/
theorem kform_self_normSq (s : n → ℝ) (v : n → ℂ) :
    kform (fun i => (s i : ℂ)) v v = ((∑ i, s i * Complex.normSq (v i) : ℝ) : ℂ) := by
  rw [kform, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- **Invariance**: a `D`-unitary matrix (`Uᴴ D U = D`) preserves the indefinite
form.  This is the algebraic statement that the gate axiom is the right one. -/
theorem kform_comp (s : n → ℂ) (U : Matrix n n ℂ) (ψ : n → ℂ)
    (hU : Uᴴ * diagonal s * U = diagonal s) :
    kform s (U *ᵥ ψ) (U *ᵥ ψ) = kform s ψ ψ := by
  rw [kform_eq_dotProduct, kform_eq_dotProduct, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU]

/-- `D`-unitaries are closed under multiplication. -/
theorem kformUnitary_mul (s : n → ℂ) (U V : Matrix n n ℂ)
    (hU : Uᴴ * diagonal s * U = diagonal s) (hV : Vᴴ * diagonal s * V = diagonal s) :
    (U * V)ᴴ * diagonal s * (U * V) = diagonal s := by
  rw [Matrix.conjTranspose_mul]
  calc Vᴴ * Uᴴ * diagonal s * (U * V) = Vᴴ * (Uᴴ * diagonal s * U) * V := by noncomm_ring
    _ = Vᴴ * diagonal s * V := by rw [hU]
    _ = diagonal s := hV

/-- The identity is `D`-unitary. -/
theorem kformUnitary_one (s : n → ℂ) : (1 : Matrix n n ℂ)ᴴ * diagonal s * 1 = diagonal s := by
  simp

/-! ### 2. Basis measurements and the sign bookkeeping -/

/-- The rank-one matrix `|a⟩⟨a|` of the `η`-orthonormal basis. -/
def rankOne (a : n) : Matrix n n ℂ :=
  Matrix.of (fun i j => if i = a then (if j = a then 1 else 0) else 0)

lemma rankOne_mulVec (a : n) (v : n → ℂ) :
    rankOne a *ᵥ v = fun i => if i = a then v a else 0 := by
  funext i
  simp only [rankOne, Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases h : i = a
  · subst h; simp
  · simp [h]

lemma rankOne_conjTranspose (a : n) : (rankOne a)ᴴ = rankOne a := by
  ext i j
  simp only [rankOne, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]

/-- **The Krein outcome weight of a basis measurement**: `p(a) = s a * ‖(U ψ) a‖²`.
The sign of the outcome weight is exactly the sign of the basis vector, and the
squared modulus is the ordinary Born weight. -/
theorem prob_rankOne (s : n → ℂ) (a : n) (v : n → ℂ) :
    kform s (rankOne a *ᵥ v) (rankOne a *ᵥ v) = s a * ((Complex.normSq (v a) : ℝ) : ℂ) := by
  rw [kform, rankOne_mulVec]
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Completeness of the basis measurement**: the signed weights sum to `⟨v|D|v⟩`. -/
theorem sum_prob (s : n → ℂ) (v : n → ℂ) :
    ∑ a, kform s (rankOne a *ᵥ v) (rankOne a *ᵥ v) = kform s v v := by
  simp only [prob_rankOne]
  rw [kform]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- **The total weight of a Krein circuit** with `D`-unitary gates: the signed outcome
weights of the final basis measurement add up to the Krein norm of the initial state. -/
theorem krein_total (s : n → ℂ) (U : Matrix n n ℂ) (ψ : n → ℂ)
    (hU : Uᴴ * diagonal s * U = diagonal s) :
    ∑ a, kform s (rankOne a *ᵥ (U *ᵥ ψ)) (rankOne a *ᵥ (U *ᵥ ψ)) = kform s ψ ψ := by
  rw [sum_prob, kform_comp s U ψ hU]

/-- The `a`-th signed outcome weight of a basis measurement, as a real number. -/
noncomputable def wprob (s : n → ℝ) (a : n) (v : n → ℂ) : ℝ := s a * Complex.normSq (v a)

/-- Mass on the positive sector. -/
noncomputable def posMass (s : n → ℝ) (v : n → ℂ) : ℝ :=
  ∑ a, if s a = 1 then Complex.normSq (v a) else 0

/-- Mass on the negative sector. -/
noncomputable def negMass (s : n → ℝ) (v : n → ℂ) : ℝ :=
  ∑ a, if s a = -1 then Complex.normSq (v a) else 0

theorem posMass_nonneg (s : n → ℝ) (v : n → ℂ) : 0 ≤ posMass s v := by
  refine Finset.sum_nonneg ?_
  intro a _
  split_ifs
  · exact Complex.normSq_nonneg (v a)
  · exact le_refl 0

theorem negMass_nonneg (s : n → ℝ) (v : n → ℂ) : 0 ≤ negMass s v := by
  refine Finset.sum_nonneg ?_
  intro a _
  split_ifs
  · exact Complex.normSq_nonneg (v a)
  · exact le_refl 0

/-- **Sign bookkeeping.**  The total signed weight of a basis measurement is the mass on
the positive sector minus the mass on the negative sector; both masses are nonnegative
sums of squared moduli, i.e. ordinary Born weights. -/
theorem sign_split (s : n → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1) (v : n → ℂ) :
    ∑ a, wprob s a v = posMass s v - negMass s v := by
  have key : ∀ a, wprob s a v =
      (if s a = 1 then Complex.normSq (v a) else 0)
        - (if s a = -1 then Complex.normSq (v a) else 0) := by
    intro a
    rcases hs a with h | h <;> simp [wprob, h] <;> norm_num
  simp only [key, Finset.sum_sub_distrib, posMass, negMass]

/-- **General measurement, general sign bookkeeping.**  For an *arbitrary* Krein
measurement operator `A` (`E = Aᴴ D A` its effect) the outcome weight is the difference
of the positive-sector and negative-sector masses of the vector `A ψ`.  No hypothesis on
`A` is used: the signs are entirely carried by the sector decomposition. -/
theorem general_prob_sign_split (s : n → ℝ) (hs : ∀ a, s a = 1 ∨ s a = -1)
    (A : Matrix n n ℂ) (v : n → ℂ) :
    kform (fun i => (s i : ℂ)) (A *ᵥ v) (A *ᵥ v) =
      (((posMass s (A *ᵥ v) - negMass s (A *ᵥ v)) : ℝ) : ℂ) := by
  rw [kform_self_normSq]
  congr 1
  simpa only [wprob] using sign_split s hs (A *ᵥ v)

/-! ### 3. The two-dimensional hyperbolic counterexample

The naive route to soundness would be "change basis so that `η` becomes the identity; then
the machine is an ordinary quantum circuit".  That route is **not available**: `η`-unitaries
need not be similar to unitaries.  The boost below is `η`-unitary for `η = diag(1,-1)`, is
not unitary, and has eigenvalues `2` and `1/2` (so it is not similar to any unitary). -/

/-- `η = diag(1,-1)` on `C^2`. -/
def eta2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The hyperbolic boost with `cosh = 5/4`, `sinh = 3/4` (`cosh² - sinh² = 1`). -/
noncomputable def boost : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(5 : ℂ) / 4, (3 : ℂ) / 4; (3 : ℂ) / 4, (5 : ℂ) / 4]

theorem boost_kreinUnitary : boostᴴ * eta2 * boost = eta2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, eta2, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num

theorem boost_not_unitary : boostᴴ * boost ≠ 1 := by
  intro h
  have h00 : (boostᴴ * boost) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by rw [h]
  simp [boost, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] at h00
  norm_num at h00

theorem boost_eigen_two : boost *ᵥ ![1, 1] = (2 : ℂ) • ![1, 1] := by
  funext i
  fin_cases i <;> simp [boost, Matrix.mulVec] <;> norm_num

theorem boost_eigen_half : boost *ᵥ ![1, -1] = ((1 : ℂ) / 2) • ![1, -1] := by
  funext i
  fin_cases i <;> simp [boost, Matrix.mulVec] <;> norm_num

/-! ### 4. An explicit four-dimensional instance: exact probabilities -/

/-- Signs of the canonical Krein form on `C^4`, signature `(2,2)`. -/
def s4R : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The same signs as a complex diagonal. -/
def s4 : Fin 4 → ℂ := fun i => (s4R i : ℂ)

/-- A state of Krein norm `1`: `1² + (1/2)² - (1/2)² - 0² = 1`. -/
noncomputable def psi4 : Fin 4 → ℂ := ![1, (1 : ℂ) / 2, (1 : ℂ) / 2, 0]

/-- Two independent hyperbolic boosts in the `(0,2)` and `(1,3)` planes. -/
noncomputable def U4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(5 : ℂ) / 4, 0, (3 : ℂ) / 4, 0;
     0, (5 : ℂ) / 3, 0, (4 : ℂ) / 3;
     (3 : ℂ) / 4, 0, (5 : ℂ) / 4, 0;
     0, (4 : ℂ) / 3, 0, (5 : ℂ) / 3]

theorem U4_kreinUnitary : U4ᴴ * diagonal s4 * U4 = diagonal s4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U4, s4, s4R, Matrix.mul_apply, Fin.sum_univ_four, map_div₀, map_ofNat] <;> norm_num

lemma s4_0 : s4 0 = 1 := by simp [s4, s4R]
lemma s4_1 : s4 1 = 1 := by simp [s4, s4R]
lemma s4_2 : s4 2 = -1 := by simp [s4, s4R]
lemma s4_3 : s4 3 = -1 := by simp [s4, s4R]
lemma psi4_0 : psi4 0 = 1 := rfl
lemma psi4_1 : psi4 1 = (1 : ℂ) / 2 := rfl
lemma psi4_2 : psi4 2 = (1 : ℂ) / 2 := rfl
lemma psi4_3 : psi4 3 = 0 := rfl

theorem psi4_normalised : kform s4 psi4 psi4 = 1 := by
  simp only [kform, Fin.sum_univ_four, s4_0, s4_1, s4_2, s4_3,
    psi4_0, psi4_1, psi4_2, psi4_3]
  norm_num [Complex.star_def, map_div₀, map_ofNat]

/-- The four signed outcome weights of the four-dimensional instance:
`169/64`, `25/36`, `-121/64`, `-4/9`. -/
theorem dim4_weights :
    (kform s4 (rankOne 0 *ᵥ (U4 *ᵥ psi4)) (rankOne 0 *ᵥ (U4 *ᵥ psi4)) = 169 / 64)
    ∧ (kform s4 (rankOne 1 *ᵥ (U4 *ᵥ psi4)) (rankOne 1 *ᵥ (U4 *ᵥ psi4)) = 25 / 36)
    ∧ (kform s4 (rankOne 2 *ᵥ (U4 *ᵥ psi4)) (rankOne 2 *ᵥ (U4 *ᵥ psi4)) = -121 / 64)
    ∧ (kform s4 (rankOne 3 *ᵥ (U4 *ᵥ psi4)) (rankOne 3 *ᵥ (U4 *ᵥ psi4)) = -4 / 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [kform, rankOne, U4, psi4, s4, s4R, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, map_div₀, map_ofNat] <;> norm_num

theorem dim4_total :
    ∑ a, kform s4 (rankOne a *ᵥ (U4 *ᵥ psi4)) (rankOne a *ᵥ (U4 *ᵥ psi4)) = 1 := by
  rw [krein_total s4 U4 psi4 U4_kreinUnitary, psi4_normalised]

/-- The unsigned mass `∑ ‖(U ψ) a‖²` of the four-dimensional instance equals
`290/64 + 41/36 ≈ 5.67 > 1`: the classical-sampling `1`-norm of the signed weights is
strictly larger than one, and it grows exponentially in the number of boosts. -/
theorem dim4_unsigned_mass :
    ∑ a, Complex.normSq ((U4 *ᵥ psi4) a) = 169 / 64 + 121 / 64 + 25 / 36 + 4 / 9 := by
  simp [U4, psi4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.normSq_apply]
  norm_num


/-! ### 5. Why a change of basis cannot remove the indefiniteness

An ordinary unitary matrix cannot have an eigenvalue of modulus other than `1`.  Since the
hyperbolic boost is `η`-unitary and has eigenvalue `2`, no similarity transform turns it into
an ordinary unitary: the "gauge away `η` and run an ordinary circuit" route to soundness is
unavailable.  (The negative probabilities are real, not a bookkeeping artefact.) -/

/-- A unitary matrix preserves the total squared modulus of a vector. -/
theorem kform_one_self (x : n → ℂ) :
    kform (fun _ => (1 : ℂ)) x x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  rw [kform, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [mul_one]
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem unitary_preserves_mass (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (x : n → ℂ) :
    ∑ i, Complex.normSq ((U *ᵥ x) i) = ∑ i, Complex.normSq (x i) := by
  have h := kform_comp (fun _ => (1 : ℂ)) U x (by simpa using hU)
  rwa [kform_one_self, kform_one_self, Complex.ofReal_inj] at h

/-- Eigenvalues of an ordinary unitary matrix have squared modulus `1`. -/
theorem unitary_eigen_normSq (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) {x : n → ℂ}
    (hx : x ≠ 0) {mu : ℂ} (hxeig : U *ᵥ x = mu • x) : Complex.normSq mu = 1 := by
  have hm := unitary_preserves_mass U hU x
  rw [hxeig] at hm
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul] at hm
  rw [← Finset.mul_sum] at hm
  have hpos : 0 < ∑ i, Complex.normSq (x i) := by
    have hex : ∃ i, x i ≠ 0 := by
      by_contra hcon
      refine hx (funext (fun i => ?_))
      have := not_exists.mp hcon i
      simpa using this
    obtain ⟨i, hi⟩ := hex
    have h1 : 0 < Complex.normSq (x i) := Complex.normSq_pos.mpr hi
    have h2 : Complex.normSq (x i) ≤ ∑ j, Complex.normSq (x j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i)
    linarith
  nlinarith [hm, hpos]

/-- **No gauge transform can make the boost unitary.**  For every invertible `S` and every
ordinary unitary `V`, `S * boost ≠ V * S`. -/
theorem boost_not_similar_unitary (S V : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S)
    (hV : Vᴴ * V = 1) : S * boost ≠ V * S := by
  intro h
  have hinj : Function.Injective S.mulVec := Matrix.mulVec_injective_of_isUnit hS
  have hx : (![1, 1] : Fin 2 → ℂ) ≠ 0 := by
    intro h0
    have h1 : (![1, 1] : Fin 2 → ℂ) 0 = (0 : Fin 2 → ℂ) 0 := by rw [h0]
    rw [show (![1, 1] : Fin 2 → ℂ) 0 = 1 from rfl, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hSx : S *ᵥ ![1, 1] ≠ 0 := by
    intro h0
    exact hx (hinj (by rw [h0, Matrix.mulVec_zero]))
  have heig : V *ᵥ (S *ᵥ ![1, 1]) = (2 : ℂ) • (S *ᵥ ![1, 1]) := by
    rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, boost_eigen_two, Matrix.mulVec_smul]
  have := unitary_eigen_normSq V hV hSx heig
  norm_num at this


/-! ### 6. The dimension-2 instance: exact signed weights -/

/-- The signed weights of the two-dimensional instance: the boost applied to `e_0`
(a normalised state) gives weights `25/16` and `-9/16`, and they sum to `1`. -/
theorem dim2_weights :
    (kform (fun i => eta2 i i) (rankOne 0 *ᵥ (boost *ᵥ ![1, 0]))
        (rankOne 0 *ᵥ (boost *ᵥ ![1, 0])) = 25 / 16)
    ∧ (kform (fun i => eta2 i i) (rankOne 1 *ᵥ (boost *ᵥ ![1, 0]))
        (rankOne 1 *ᵥ (boost *ᵥ ![1, 0])) = -9 / 16) := by
  refine ⟨?_, ?_⟩ <;>
    simp [kform, rankOne, boost, eta2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      map_div₀, map_ofNat] <;> norm_num

theorem dim2_total :
    ∑ a, kform (fun i => eta2 i i) (rankOne a *ᵥ (boost *ᵥ ![1, 0]))
      (rankOne a *ᵥ (boost *ᵥ ![1, 0])) = 1 := by
  rw [Fin.sum_univ_two, dim2_weights.1, dim2_weights.2]
  norm_num

end KreinCore
