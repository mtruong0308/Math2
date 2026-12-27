/-
# Theorem 7.4 of the Krein tower paper (`thm:vanish`): a ghost parity annihilates the
signed amplitude.

The paper's internal quadratic form is `Q(n) = n₄² − D n₀²`; here `n 0 = n₄` and `n 1 = n₀`,
so `QformZ D n = n 0 ^ 2 - D * n 1 ^ 2`.

Formalised content (all finite, arithmetic):

* `Qform_comp`, `abs_Qform_comp` : an integer matrix `A` with `Q ∘ A = −Q` sends `Q` to `−Q`
  and `|Q|` to `|Q|`.
* `mulVec_bijective`, `mulVecEquiv` : if `A ∈ GL₂(ℤ)` (i.e. `IsUnit A.det`) then `n ↦ A n`
  is a bijection of `ℤ²`.
* `levelSetEquiv` : for each `m`, the bijection restricts to `{Q = m} ≃ {Q = −m}`;
  `levelSet_card` : hence `♯{Q = m} = ♯{Q = −m}`.
* `signed_sum_vanish` : `∑ n ∈ T, sgn (Q n) * f (|Q n|) = 0` for every `A`-invariant finite
  set `T` and every `f : ℤ → ℤ` (the paper's grouping of `ℤ²` by the level sets of `|Q|`).
* `pell_two` : the hypotheses are satisfiable (`D = 2`, `A = !![1,2;1,1]`), so nothing here
  is vacuous.
-/
import Mathlib

open Matrix

namespace KreinTower

/-! ### The quadratic form and the integer sign -/

/-- The tower's quadratic form `Q_D(n) = n₄² − D n₀²`, in coordinates `n 0 = n₄`, `n 1 = n₀`. -/
def QformZ (D : ℤ) (n : Fin 2 → ℤ) : ℤ := n 0 ^ 2 - D * n 1 ^ 2

/-- The sign of an integer, as an integer. -/
def sgn (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

@[simp] lemma sgn_zero : sgn 0 = 0 := by simp [sgn]

lemma sgn_of_pos {x : ℤ} (h : 0 < x) : sgn x = 1 := by simp [sgn, h]

lemma sgn_of_neg {x : ℤ} (h : x < 0) : sgn x = -1 := by
  rw [sgn, if_neg h.not_gt, if_pos h]

lemma sgn_neg (x : ℤ) : sgn (-x) = -sgn x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sgn_of_pos (by omega), sgn_of_neg h]; ring
  · subst h; simp
  · rw [sgn_of_neg (by omega), sgn_of_pos h]

/-! ### The action of an integer matrix on `ℤ²` -/

variable {A B : Matrix (Fin 2) (Fin 2) ℤ}

lemma mulVec_cancel_left (hBA : B * A = 1) (n : Fin 2 → ℤ) : B *ᵥ (A *ᵥ n) = n := by
  rw [Matrix.mulVec_mulVec n B A, hBA, Matrix.one_mulVec]

lemma mulVec_cancel_right (hAB : A * B = 1) (n : Fin 2 → ℤ) : A *ᵥ (B *ᵥ n) = n := by
  rw [Matrix.mulVec_mulVec n A B, hAB, Matrix.one_mulVec]

lemma mulVec_injective (hBA : B * A = 1) : Function.Injective fun n => A *ᵥ n := by
  intro x y hxy
  have := congrArg (fun v => B *ᵥ v) hxy
  simpa only [mulVec_cancel_left hBA] using this

lemma mulVec_surjective (hAB : A * B = 1) : Function.Surjective fun n => A *ᵥ n :=
  fun n => ⟨B *ᵥ n, mulVec_cancel_right hAB n⟩

/-- `A ∈ GL₂(ℤ)` acts by a bijection of `ℤ²`. -/
theorem mulVec_bijective (hBA : B * A = 1) (hAB : A * B = 1) :
    Function.Bijective fun n => A *ᵥ n :=
  ⟨mulVec_injective hBA, mulVec_surjective hAB⟩

/-- `A ∈ GL₂(ℤ)` as an equivalence of `ℤ²`. -/
def mulVecEquiv (hBA : B * A = 1) (hAB : A * B = 1) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun n := A *ᵥ n
  invFun n := B *ᵥ n
  left_inv := mulVec_cancel_left hBA
  right_inv := mulVec_cancel_right hAB

/-! ### `Q ∘ A = −Q` and `|Q ∘ A| = |Q|` -/

section Anti

variable {D : ℤ}

lemma abs_Qform_comp (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n) (n : Fin 2 → ℤ) :
    |QformZ D (A *ᵥ n)| = |QformZ D n| := by
  rw [hanti, abs_neg]

/-- The bijection `{Q = m} → {Q = −m}` induced by `A`. -/
def levelSetEquiv (hBA : B * A = 1) (hAB : A * B = 1)
    (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n) (m : ℤ) :
    {n : Fin 2 → ℤ // QformZ D n = m} ≃ {n : Fin 2 → ℤ // QformZ D n = -m} where
  toFun n := ⟨A *ᵥ n.1, by rw [hanti, n.2]⟩
  invFun n := ⟨B *ᵥ n.1, by
    have h := hanti (B *ᵥ n.1)
    rw [mulVec_cancel_right hAB, n.2] at h
    omega⟩
  left_inv n := by
    apply Subtype.ext
    exact mulVec_cancel_left hBA n.1
  right_inv n := by
    apply Subtype.ext
    exact mulVec_cancel_right hAB n.1

/-- Theorem 7.4, first claim: `♯{Q = m} = ♯{Q = −m}` for every `m`. -/
theorem levelSet_card (hBA : B * A = 1) (hAB : A * B = 1)
    (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n) (m : ℤ) :
    Nat.card {n : Fin 2 → ℤ // QformZ D n = m}
      = Nat.card {n : Fin 2 → ℤ // QformZ D n = -m} :=
  Nat.card_congr (levelSetEquiv hBA hAB hanti m)

/-- The bijection preserves `|Q|`, hence permutes each level set of `|Q|`. -/
theorem abs_levelSet_mapsTo (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n) (k : ℤ) :
    Set.MapsTo (fun n => A *ᵥ n) {n : Fin 2 → ℤ | |QformZ D n| = k}
      {n : Fin 2 → ℤ | |QformZ D n| = k} :=
  fun n hn => by simpa only [Set.mem_ofPred_eq, abs_Qform_comp hanti] using hn

/-- Theorem 7.4, second claim: the sign-weighted sum over an `A`-invariant finite set vanishes.
This is the paper's grouping of `ℤ²` by the level sets of `|Q|`, made unconditional. -/
theorem signed_sum_vanish (hBA : B * A = 1) (hAB : A * B = 1)
    (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n)
    (g : ℤ → ℤ) (T : Finset (Fin 2 → ℤ)) (hT : ∀ n, n ∈ T ↔ A *ᵥ n ∈ T) :
    ∑ n ∈ T, sgn (QformZ D n) * g |QformZ D n| = 0 := by
  have hw : ∀ n, sgn (QformZ D (A *ᵥ n)) * g |QformZ D (A *ᵥ n)|
      = -(sgn (QformZ D n) * g |QformZ D n|) := by
    intro n
    rw [hanti, abs_neg, sgn_neg, neg_mul]
  have hinj : Function.Injective fun n => A *ᵥ n := mulVec_injective hBA
  have himg : T.map ⟨_, hinj⟩ = T := by
    ext n
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hT a).mp ha
    · intro hn
      refine ⟨B *ᵥ n, (hT (B *ᵥ n)).mpr ?_, mulVec_cancel_right hAB n⟩
      rwa [mulVec_cancel_right hAB n]
  have h1 : ∑ n ∈ T, sgn (QformZ D (A *ᵥ n)) * g |QformZ D (A *ᵥ n)|
      = ∑ n ∈ T, sgn (QformZ D n) * g |QformZ D n| := by
    have hmap := Finset.sum_map T ⟨fun n => A *ᵥ n, hinj⟩
      (fun n => sgn (QformZ D n) * g |QformZ D n|)
    rw [himg] at hmap
    simpa using hmap.symm
  have h2 : ∑ n ∈ T, sgn (QformZ D (A *ᵥ n)) * g |QformZ D (A *ᵥ n)|
      = -∑ n ∈ T, sgn (QformZ D n) * g |QformZ D n| := by
    rw [Finset.sum_congr rfl (fun n _ => hw n)]
    exact Finset.sum_neg_distrib _
  omega

end Anti

/-! ### The `A ∈ GL₂(ℤ)` form of the theorem -/

section GL2

variable {D : ℤ}

/-- Theorem 7.4 with the hypothesis `A ∈ GL₂(ℤ)` expressed as `IsUnit A.det`
(equivalently `det A = ±1`): the induced map on `ℤ²` is a bijection carrying `Q` to `−Q`, the
level sets `{Q = m}` and `{Q = −m}` are in bijection, and the sign-weighted sum over any
`A`-invariant finite set vanishes. -/
theorem thm_vanish (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : IsUnit A.det) (D : ℤ)
    (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n) :
    Function.Bijective (fun n => A *ᵥ n)
      ∧ (∀ m : ℤ, Nat.card {n : Fin 2 → ℤ // QformZ D n = m}
          = Nat.card {n : Fin 2 → ℤ // QformZ D n = -m})
      ∧ (∀ (f : ℤ → ℤ) (T : Finset (Fin 2 → ℤ)), (∀ n, n ∈ T ↔ A *ᵥ n ∈ T) →
          ∑ n ∈ T, sgn (QformZ D n) * f |QformZ D n| = 0) := by
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  exact ⟨mulVec_bijective hBA hAB, fun m => levelSet_card hBA hAB hanti m,
    fun f T hT => signed_sum_vanish hBA hAB hanti f T hT⟩

end GL2

/-! ### The hypotheses are satisfiable: the negative Pell witness for `D = 2` -/

/-- `A = !![1,2;1,1]` has `det = −1` and `Q₂ ∘ A = −Q₂`, where `Q₂(n) = n₀² − 2 n₁²`:
this is the paper's `A = ((a, Dc),(c, a))` with `a = c = 1`, `a² − D c² = −1`. -/
theorem pell_two :
    IsUnit (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det
      ∧ (∀ n : Fin 2 → ℤ, QformZ 2 ((!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ n)
          = - QformZ 2 n) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    norm_num
  · intro n
    simp only [QformZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    ring

/-- Nothing above is vacuous: Theorem 7.4 applies to `D = 2` and `A = !![1,2;1,1]`. -/
theorem thm_vanish_pell_two :
    (∀ m : ℤ, Nat.card {n : Fin 2 → ℤ // QformZ 2 n = m}
        = Nat.card {n : Fin 2 → ℤ // QformZ 2 n = -m})
      ∧ (∀ (f : ℤ → ℤ) (T : Finset (Fin 2 → ℤ)),
          (∀ n, n ∈ T ↔ (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ n ∈ T) →
          ∑ n ∈ T, sgn (QformZ 2 n) * f |QformZ 2 n| = 0) := by
  obtain ⟨hunit, hanti⟩ := pell_two
  obtain ⟨-, hcard, hsum⟩ := thm_vanish _ hunit 2 hanti
  exact ⟨hcard, hsum⟩

/-! ### The grouped level-set identity and the isotropic witness -/

section LevelSum

variable {D : ℤ} {A B : Matrix (Fin 2) (Fin 2) ℤ}

/-- Theorem 7.4, second claim in the paper's own grouping: for `m > 0` the terms with
`|Q| = m` are `{Q = m} ∪ {Q = −m}`, and their signed weights cancel,
`♯{Q = m} = ♯{Q = −m}`. This is stated conditionally on the two level sets being finite
(they are infinite for indefinite `Q` and `m ≠ 0`; for isotropic `Q`, e.g. `D = 1`, they are
finite, and then this is the paper's `(♯{Q = m} − ♯{Q = −m}) f(m) = 0`). -/
theorem signed_levelSum_vanish (hBA : B * A = 1) (hAB : A * B = 1)
    (hanti : ∀ n, QformZ D (A *ᵥ n) = - QformZ D n) {m : ℤ} (hm : 0 < m)
    [Fintype {n : Fin 2 → ℤ // QformZ D n = m}]
    [Fintype {n : Fin 2 → ℤ // QformZ D n = -m}] (g : ℤ → ℤ) :
    (∑ n : {n : Fin 2 → ℤ // QformZ D n = m}, sgn (QformZ D n.1) * g m)
      + (∑ n : {n : Fin 2 → ℤ // QformZ D n = -m}, sgn (QformZ D n.1) * g m) = 0 := by
  have hpos : ∀ n : {n : Fin 2 → ℤ // QformZ D n = m}, sgn (QformZ D n.1) = 1 := by
    intro n
    exact sgn_of_pos (by rw [n.2]; exact hm)
  have hneg : ∀ n : {n : Fin 2 → ℤ // QformZ D n = -m}, sgn (QformZ D n.1) = -1 := by
    intro n
    apply sgn_of_neg
    rw [n.2]
    omega
  have h1 : (∑ n : {n : Fin 2 → ℤ // QformZ D n = m}, sgn (QformZ D n.1) * g m)
      = (Fintype.card {n : Fin 2 → ℤ // QformZ D n = m} : ℤ) * g m := by
    simp only [hpos, one_mul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (∑ n : {n : Fin 2 → ℤ // QformZ D n = -m}, sgn (QformZ D n.1) * g m)
      = -((Fintype.card {n : Fin 2 → ℤ // QformZ D n = -m} : ℤ) * g m) := by
    have hterm : ∀ n : {n : Fin 2 → ℤ // QformZ D n = -m},
        sgn (QformZ D n.1) * g m = -g m := by
      intro n
      rw [hneg n, neg_one_mul]
    simp only [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hc : Fintype.card {n : Fin 2 → ℤ // QformZ D n = m}
      = Fintype.card {n : Fin 2 → ℤ // QformZ D n = -m} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact levelSet_card hBA hAB hanti m
  rw [h1, h2, hc]
  ring

end LevelSum

/-- A second witness, at `D = 1` (isotropic `Q`): `A = !![0,1;1,0]` is the swap,
`det A = −1`, and `Q₁(A n) = n₁² − n₀² = −Q₁(n)`. -/
theorem swap_one :
    IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det
      ∧ (∀ n : Fin 2 → ℤ, QformZ 1 ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ n)
          = - QformZ 1 n) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    norm_num
  · intro n
    simp only [QformZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    ring


/-! ### A concrete level-set count: `♯{Q₁ = 1} = 2` -/

/-- `n ↦ Q₁(n) = n₀² − n₁²` at level `1` has exactly the two solutions `(1,0)`, `(-1,0)`. -/
theorem level_one_D1_classification (n : Fin 2 → ℤ) (hn : QformZ 1 n = 1) :
    (n 0 = 1 ∧ n 1 = 0) ∨ (n 0 = -1 ∧ n 1 = 0) := by
  have hfac : (n 0 - n 1) * (n 0 + n 1) = 1 := by
    rw [← hn]
    simp only [QformZ, one_mul]
    ring
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- The vector `(1,0)`. -/
def vecPos : Fin 2 → ℤ := ![1, 0]

/-- The vector `(-1,0)`. -/
def vecNeg : Fin 2 → ℤ := ![-1, 0]

lemma vecPos_mem : QformZ 1 vecPos = 1 := by simp [QformZ, vecPos]

lemma vecNeg_mem : QformZ 1 vecNeg = 1 := by simp [QformZ, vecNeg]

/-- The level set `{Q₁ = 1}` is exactly the two vectors `(1,0)`, `(-1,0)`. -/
theorem level_one_D1_eq :
    {n : Fin 2 → ℤ | QformZ 1 n = 1} = ({vecPos, vecNeg} : Set (Fin 2 → ℤ)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    rcases level_one_D1_classification n hn with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      funext i
      fin_cases i
      · simpa [vecPos] using h0
      · simpa [vecPos] using h1
    · right
      funext i
      fin_cases i
      · simpa [vecNeg] using h0
      · simpa [vecNeg] using h1
  · rintro (rfl | rfl)
    · exact vecPos_mem
    · exact vecNeg_mem

lemma vecPos_ne_vecNeg : vecPos ≠ vecNeg := by
  intro h
  have := congrFun h 0
  simp [vecPos, vecNeg] at this

/-- `♯{n : ℤ² : n₀² − n₁² = 1} = 2`. -/
theorem card_level_one_D1 : {n : Fin 2 → ℤ | QformZ 1 n = 1}.ncard = 2 := by
  rw [level_one_D1_eq, Set.ncard_pair vecPos_ne_vecNeg]


end KreinTower

#print axioms KreinTower.thm_vanish
#print axioms KreinTower.pell_two
#print axioms KreinTower.thm_vanish_pell_two
#print axioms KreinTower.signed_levelSum_vanish
#print axioms KreinTower.swap_one
#print axioms KreinTower.card_level_one_D1
