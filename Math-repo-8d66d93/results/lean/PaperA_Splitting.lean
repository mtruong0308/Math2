/-
  Paper A, §2 ("The Witt group and its invariants"), splitting statement
  `W_pt ≅ W_bil ⊕ Z/8`.

  Self-contained Lean 4 formalisation (import Mathlib only), new development
  (swarm smxt0r08f, member m2, direction d8).

  Contents
  * Finite metric 2-groups `FMG2` and their Witt group `W2 = W_pt(2)`
    (definitions copied verbatim from the committed `PaperA_Core.lean`);
  * Finite bilinear metric 2-groups `BMG2` and their Witt group `WBil2 = W_bil(2)`;
  * the polar forgetful map `polarMap : W2 →+ WBil2`;
  * the block computations `polarMap u = [A₁] ≠ 0`, `polarMap v = 0`,
    `2 • [A₁] = 0`, `v ≠ u` in `W2`;
  * the abstract presentation theorem `⟨u,v | 8u = 0, 2v = 2u⟩ ≅ Z/8 ⊕ Z/2`
    (with coordinates `v ↦ (1,0)`, `u ↦ (1,1)`, `k = v-u ↦ (0,1)`);
  * the structural theorem: under the two explicit Wall inputs
    (generation of `W_pt(2)` by `u, v`, and the Gauss-sum phase
    `c : W_pt(2) → Z/8` with `c u = c v = 1`), one has `W2 ≅ Z/8 × Z/2`,
    `ker polarMap = ⟨v⟩ ≅ Z/8`, and the map `x ↦ (polarMap x, c x)` is an
    isomorphism `W_pt(2) ≅ W_bil(2) ⊕ Z/8` with `polarMap` the projection.

  Nothing below uses `sorry`, `admit`, `native_decide`, or a custom axiom.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PaperA

/-! ## The value group `ℝ/ℤ` and the exponential character -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The canonical character `ℝ/ℤ → ℂ`, `x ↦ exp(2π i x)`. -/
noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by
  simp [cexp]

lemma cexp_add (x y : QZ) : cexp (x + y) = cexp x * cexp y := by
  simp [cexp, AddCircle.toCircle_add]

lemma cexp_eq_one_iff (x : QZ) : cexp x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : AddCircle.toCircle x = AddCircle.toCircle (0 : QZ) := by
      apply Subtype.ext
      simpa [cexp] using h
    exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) h1
  · rintro rfl
    simp

lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

/-! ## Quadratic forms and finite metric groups -/

section Quadratic

variable {A : Type*} [AddCommGroup A]

/-- The polar form `b(x,y) = q(x+y) - q(x) - q(y)` of a quadratic form. -/
def polar (q : A → QZ) (x y : A) : QZ := q (x + y) - q x - q y

/-- A quadratic form on an abelian group with values in `ℝ/ℤ`. -/
structure IsQuadraticForm (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z

/-- Non-degeneracy of the polar form. -/
def IsNonDegenerate (q : A → QZ) : Prop :=
  ∀ x : A, (∀ y : A, polar q x y = 0) → x = 0

/-- A finite metric group: a finite abelian group with a non-degenerate quadratic form. -/
def IsFiniteMetricGroup (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q

namespace IsQuadraticForm

variable {q : A → QZ}

lemma quad_add (h : IsQuadraticForm q) (x y : A) :
    q (x + y) = q x + q y + polar q x y := by
  simp only [polar]; abel

lemma polar_symm (h : IsQuadraticForm q) (x y : A) : polar q x y = polar q y x := by
  simp only [polar]; rw [add_comm x y]; abel

lemma polar_zero_left (h : IsQuadraticForm q) (y : A) : polar q 0 y = 0 := by
  have h1 := h.polar_add_left 0 0 y
  simp only [zero_add] at h1
  exact (add_left_cancel (a := polar q 0 y) (by simpa using h1)).symm

lemma polar_zero_right (h : IsQuadraticForm q) (x : A) : polar q x 0 = 0 := by
  rw [h.polar_symm, h.polar_zero_left]

end IsQuadraticForm

/-- A Lagrangian subgroup: totally isotropic and self-orthogonal. -/
def IsLagrangian (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

end Quadratic

/-! ## Character sums over finite metric groups -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The exponential character attached to an additive homomorphism `φ : A →+ QZ`. -/
noncomputable def cexpChar (φ : A →+ QZ) : AddChar A ℂ where
  toFun := fun a => cexp (φ a)
  map_zero_eq_one' := by simp [φ.map_zero]
  map_add_eq_mul' := by
    intro a b
    simp [map_add, cexp_add]

lemma cexpChar_eq_zero_iff (φ : A →+ QZ) : cexpChar φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    ext a
    have h1 : cexpChar φ a = 1 := by
      have := DFunLike.congr_fun h a
      simpa [cexpChar] using this
    exact (cexp_eq_one_iff (φ a)).mp (by simpa [cexpChar] using h1)
  · intro h
    ext a
    simp [cexpChar, h]

lemma sum_cexp_hom_eq_card (φ : A →+ QZ) (hφ : φ = 0) :
    ∑ a : A, cexp (φ a) = (Fintype.card A : ℂ) := by
  have h1 : ∀ a : A, cexp (φ a) = 1 := by
    intro a
    rw [hφ]
    simp
  simp [h1]

lemma sum_cexp_hom_eq_zero (φ : A →+ QZ) (hφ : φ ≠ 0) :
    ∑ a : A, cexp (φ a) = 0 := by
  classical
  have hchar : cexpChar φ ≠ 0 := fun hc => hφ ((cexpChar_eq_zero_iff φ).mp hc)
  have h := AddChar.sum_eq_ite (cexpChar φ)
  have h2 : (if cexpChar φ = 0 then (Fintype.card A : ℂ) else 0) = 0 := if_neg hchar
  exact h.trans h2

/-- Sum over a subgroup of the character `k ↦ cexp (polar q x k)`. -/
lemma sum_cexp_polar_sub (hq : IsQuadraticForm q) (K : AddSubgroup A) (x : A)
    [Fintype K] :
    ∑ k : K, cexp (polar q x k.1) =
      if (∀ y ∈ K, polar q x y = 0) then (Fintype.card K : ℂ) else 0 := by
  classical
  let φ : K →+ QZ :=
    { toFun := fun k => polar q x k.1
      map_zero' := hq.polar_zero_right x
      map_add' := fun a b => hq.polar_add_right x a.1 b.1 }
  have hφ : φ = 0 ↔ (∀ y ∈ K, polar q x y = 0) := by
    constructor
    · intro h y hy
      have := DFunLike.congr_fun h ⟨y, hy⟩
      simpa [φ] using this
    · intro h
      ext k
      simpa [φ] using h k.1 k.2
  by_cases hc : (∀ y ∈ K, polar q x y = 0)
  · rw [if_pos hc]
    exact sum_cexp_hom_eq_card φ (hφ.mpr hc)
  · rw [if_neg hc]
    exact sum_cexp_hom_eq_zero φ (fun h => hc (hφ.mp h))

end GaussSum

/-! ## The cardinality identity for a Lagrangian -/

section Lagrangian

variable {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}

/-- Double counting: for a non-degenerate finite metric group and a Lagrangian subgroup
`L`, one has `|A| = |L|²`. -/
theorem card_eq_sq_of_lagrangian (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) [Fintype L] : Fintype.card A = Fintype.card L ^ 2 := by
  classical
  have hA : (∑ a : A, ∑ l : L, cexp (polar q a l.1)) = (Fintype.card A : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ l : L,
        ∑ a : A, cexp (polar q a l.1) =
          if l.1 = 0 then (Fintype.card A : ℂ) else 0 := by
      intro l
      let ψ : A →+ QZ :=
        { toFun := fun a => polar q a l.1
          map_zero' := hq.1.polar_zero_left l.1
          map_add' := fun a b => hq.1.polar_add_left a b l.1 }
      have hψ : ψ = 0 ↔ l.1 = 0 := by
        constructor
        · intro h
          apply hq.2 l.1
          intro y
          have hy := DFunLike.congr_fun h y
          have hy' : polar q y l.1 = 0 := by simpa [ψ] using hy
          rw [hq.1.polar_symm]
          exact hy'
        · intro h
          ext a
          simp [ψ, h, hq.1.polar_zero_right]
      by_cases hc : l.1 = 0
      · rw [if_pos hc]
        exact sum_cexp_hom_eq_card ψ (hψ.mpr hc)
      · rw [if_neg hc]
        exact sum_cexp_hom_eq_zero ψ (fun h => hc (hψ.mp h))
    rw [Finset.sum_congr rfl (fun l _ => hinner l)]
    rw [Finset.sum_eq_single (⟨0, L.zero_mem⟩ : L)]
    · simp
    · intro l _ hne
      have hl : l.1 ≠ 0 := fun h => hne (Subtype.ext h)
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hL' : (∑ a : A, ∑ l : L, cexp (polar q a l.1)) =
      (Fintype.card L : ℂ) ^ 2 := by
    have hcond : ∀ a : A, (∀ y ∈ L, polar q a y = 0) ↔ a ∈ L := by
      intro a
      constructor
      · exact hL.2.2 a
      · intro ha y hy
        exact hL.2.1 a ha y hy
    have hinner : ∀ a : A,
        ∑ l : L, cexp (polar q a l.1) =
          if (∀ y ∈ L, polar q a y = 0) then (Fintype.card L : ℂ) else 0 :=
      fun a => sum_cexp_polar_sub hq.1 L a
    rw [Finset.sum_congr rfl (fun a _ => hinner a)]
    simp_rw [hcond]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun a : A => a ∈ L)).card = Fintype.card L := by
      rw [← Fintype.card_subtype]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  have hcomplex : (Fintype.card A : ℂ) = (Fintype.card L : ℂ) ^ 2 := by
    rw [← hA, hL']
  exact_mod_cast hcomplex

end Lagrangian

/-! ## The `C_r(t)` forms (copied verbatim from `PaperA_PropN.lean`) -/

/-- Equality in `QZ` of rationals with common denominator `n ≠ 0` is congruence mod `n`. -/
lemma QZ.coe_div_eq_iff {a b : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (((a : ℝ) / n : ℝ) : QZ) = (((b : ℝ) / n : ℝ) : QZ) ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hR : (a : ℝ) - (b : ℝ) = (m : ℝ) * (n : ℝ) := by
      field_simp [hnR] at hm
      linarith
    have hZ : a - b = m * (n : ℤ) := by exact_mod_cast hR
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-m, by linarith⟩
  · intro h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨-t, ?_⟩
    have hZ : a - b = (-t) * (n : ℤ) := by
      have : (b : ℤ) - a = (n : ℤ) * t := ht
      linarith
    have hR : (a : ℝ) - (b : ℝ) = ((-t : ℤ) : ℝ) * (n : ℝ) := by exact_mod_cast hZ
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnR]
    linarith

lemma QZ.coe_div_two_pow_eq_iff {K : ℕ} {a b : ℤ} :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (2 ^ K)) = (b : ZMod (2 ^ K)) := by
  have hcast : ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K (by norm_num))

lemma QZ.coe_div_add2' (K : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) + ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_zero2' (K : ℕ) :
    (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = 0 := by
  simp

/-- The `C_r(t)` quadratic form written directly on `ZMod (2^r)`. -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)

lemma polar_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (x y : ZMod (2 ^ r)) :
    polar (Cform r t) x y =
      ((((t * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have hS0 : (x + y).val = (x.val + y.val) % (2 ^ r) := ZMod.val_add x y
  have hdm : (2 ^ r) * ((x.val + y.val) / (2 ^ r)) + (x.val + y.val) % (2 ^ r) = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) (2 ^ r)
  let k : ℕ := (x.val + y.val) / (2 ^ r)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) - (k : ℤ) * (2 : ℤ) ^ r := by
    have hval : (x + y).val + (2 ^ r) * k = x.val + y.val := by
      rw [hS0]; dsimp [k]; rw [add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + ((2 ^ r : ℕ) : ℤ) * (k : ℤ) = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    push_cast at hvalZ
    linarith
  simp only [polar, Cform]
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [QZ.coe_eq_iff]
  let m : ℤ := - t * (k : ℤ) * (((x.val : ℤ) + (y.val : ℤ)) - (k : ℤ) * (2 : ℤ) ^ (r - 1))
  refine ⟨m, ?_⟩
  have hN : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr']
    rw [pow_succ]
    ring
  have hD : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by
    rw [pow_succ]
    ring
  have keyZ : t * (((x + y).val : ℤ)) ^ 2 - t * (x.val : ℤ) ^ 2 - t * (y.val : ℤ) ^ 2
      - 2 * t * (x.val : ℤ) * (y.val : ℤ) = m * (2 : ℤ) ^ (r + 1) := by
    dsimp [m]
    rw [hS, hD, hN]
    ring
  have keyR : (t : ℝ) * ((((x + y).val : ℤ) : ℝ)) ^ 2 - (t : ℝ) * (((x.val : ℤ) : ℝ)) ^ 2
      - (t : ℝ) * (((y.val : ℤ) : ℝ)) ^ 2
      - 2 * (t : ℝ) * (((x.val : ℤ) : ℝ)) * (((y.val : ℤ) : ℝ))
      = (m : ℝ) * ((2 : ℝ) ^ (r + 1)) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) keyZ
    push_cast at h
    exact h
  have hDr : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hDpos : ((2 : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hDpos, hDr]
  have keyR2 := congrArg (fun z : ℝ => z * (2 : ℝ) ^ r) keyR
  push_cast at keyR2 ⊢
  ring_nf at keyR2 ⊢
  exact keyR2.symm

lemma isQuadraticForm_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) :
    IsQuadraticForm (Cform r t) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Cform r t 0 = 0
    simp [Cform]
  · intro x
    simp only [Cform]
    rw [QZ.coe_div_two_pow_eq_iff (K := r + 1)]
    by_cases hx : x = 0
    · simp [hx]
    · have hval : ((-x).val : ℤ) = ((2 ^ r : ℕ) : ℤ) - (x.val : ℤ) := by
        have h := ZMod.neg_val x
        simp only [hx, if_false] at h
        have hxlt : x.val < 2 ^ r := ZMod.val_lt x
        have h2 : ((2 ^ r - x.val : ℕ) : ℤ) = ((2 ^ r : ℕ) : ℤ) - (x.val : ℤ) := by omega
        rw [h, h2]
      have hfac : t * (((2 ^ r : ℕ) : ℤ) - (x.val : ℤ)) ^ 2 - t * (x.val : ℤ) ^ 2
          = ((2 ^ (r + 1) : ℕ) : ℤ) * (t * (((2 ^ (r - 1) : ℕ) : ℤ) - (x.val : ℤ))) := by
        have hN : ((2 ^ r : ℕ) : ℤ) = 2 * ((2 ^ (r - 1) : ℕ) : ℤ) := by
          have hr' : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr']
          rw [pow_succ]
          push_cast
          ring
        have hD : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * ((2 ^ r : ℕ) : ℤ) := by
          rw [pow_succ]
          push_cast
          ring
        rw [hD, hN]
        ring
      have hzero : ((t * ((-x).val : ℤ) ^ 2 - t * (x.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) = 0 := by
        rw [hval, hfac]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_, rfl⟩
      have hsub : ((t * ((-x).val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) -
          ((t * (x.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) = 0 := by
        simpa [Int.cast_sub] using hzero
      exact sub_eq_zero.mp hsub
  · intro x y z
    rw [polar_C_block r hr t (x + y) z, polar_C_block r hr t x z, polar_C_block r hr t y z]
    rw [QZ.coe_div_add2' (K := r) (A := t * (x.val : ℤ) * (z.val : ℤ)) (B := t * (y.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    have hvaladd : (((x + y).val : ℕ) : ZMod (2 ^ r)) =
        (x : ZMod (2 ^ r)) + (y : ZMod (2 ^ r)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_C_block r hr t x (y + z), polar_C_block r hr t x y, polar_C_block r hr t x z]
    rw [QZ.coe_div_add2' (K := r) (A := t * (x.val : ℤ) * (y.val : ℤ)) (B := t * (x.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    have hvaladd : (((y + z).val : ℕ) : ZMod (2 ^ r)) =
        (y : ZMod (2 ^ r)) + (z : ZMod (2 ^ r)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring

/-- Non-degeneracy of `C_1(1)` on `ZMod 2`. -/
lemma isNonDegenerate_Cform_one : IsNonDegenerate (Cform 1 1) := by
  intro x hx
  have h1 := hx 1
  change polar (Cform 1 1) x 1 = 0 at h1
  rw [polar_C_block 1 (by norm_num) 1 x 1] at h1
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 1
  rw [← h0] at h1
  have hmod : (((1 * (x.val : ℤ) * 1 : ℤ) : ZMod (2 ^ 1))) = ((0 : ℤ) : ZMod (2 ^ 1)) :=
    (QZ.coe_div_two_pow_eq_iff (K := 1)).mp h1
  have hmod' : ((x.val : ℕ) : ZMod 2) = 0 := by
    simpa using hmod
  rw [ZMod.natCast_zmod_val] at hmod'
  exact hmod'

/-- Non-degeneracy of `C_2(1)` on `ZMod 4`. -/
lemma isNonDegenerate_Cform_two : IsNonDegenerate (Cform 2 1) := by
  intro x hx
  have h1 := hx 1
  change polar (Cform 2 1) x 1 = 0 at h1
  rw [polar_C_block 2 (by norm_num) 1 x 1] at h1
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 2
  rw [← h0] at h1
  have hmod : (((1 * (x.val : ℤ) * 1 : ℤ) : ZMod (2 ^ 2))) = ((0 : ℤ) : ZMod (2 ^ 2)) :=
    (QZ.coe_div_two_pow_eq_iff (K := 2)).mp h1
  have hmod' : ((x.val : ℕ) : ZMod 4) = 0 := by
    simpa using hmod
  rw [ZMod.natCast_zmod_val] at hmod'
  exact hmod'

end PaperA


namespace PaperA

/-! ## Orthogonal sums of quadratic forms -/

/-- Orthogonal sum of two quadratic forms. -/
def orth {A B : Type*} (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

lemma polar_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q₁ : A → QZ) (q₂ : B → QZ) (x z : A × B) :
    polar (orth q₁ q₂) x z = polar q₁ x.1 z.1 + polar q₂ x.2 z.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsQuadraticForm (orth q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [orth, h₁.map_zero, h₂.map_zero]
  · intro p
    simp [orth, h₁.map_neg, h₂.map_neg]
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_left, h₂.polar_add_left]
    abel
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_right, h₂.polar_add_right]
    abel

lemma isNonDegenerate_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q₁ : A → QZ} {q₂ : B → QZ}
    (hq₁ : IsQuadraticForm q₁) (hq₂ : IsQuadraticForm q₂)
    (hnd₁ : IsNonDegenerate q₁) (hnd₂ : IsNonDegenerate q₂) :
    IsNonDegenerate (orth q₁ q₂) := by
  intro x hx
  have hx1 : x.1 = 0 := by
    apply hnd₁ x.1
    intro y
    have h := hx (y, 0)
    rw [polar_orth] at h
    simpa [hq₂.polar_zero_right x.2] using h
  have hx2 : x.2 = 0 := by
    apply hnd₂ x.2
    intro y
    have h := hx (0, y)
    rw [polar_orth] at h
    simpa [hq₁.polar_zero_right x.1] using h
  exact Prod.ext hx1 hx2

/-- Isometry of quadratic forms: an additive equivalence identifying them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-! ## Finite metric 2-groups (copied verbatim from `PaperA_Core.lean`) -/

/-- A finite metric 2-group: a finite abelian group of power-of-two order with a
non-degenerate `QZ`-valued quadratic form. -/
structure FMG2 where
  A : Type
  addGroup : AddCommGroup A
  fintype : Fintype A
  q : A → QZ
  hq : IsFiniteMetricGroup q
  twoPow : ∃ r : ℕ, Fintype.card A = 2 ^ r

attribute [instance] FMG2.addGroup FMG2.fintype

section FMG2Helpers

variable {A : Type*} [AddCommGroup A]

lemma polar_negForm (q : A → QZ) (x y : A) :
    polar (fun x => - q x) x y = - polar q x y := by
  simp only [polar]; abel

lemma isQuadraticForm_negForm {q : A → QZ} (hq : IsQuadraticForm q) :
    IsQuadraticForm (fun x => - q x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hq.map_zero]
  · intro x
    simp [hq.map_neg]
  · intro x y z
    rw [polar_negForm, polar_negForm, polar_negForm, hq.polar_add_left]
    abel
  · intro x y z
    rw [polar_negForm, polar_negForm, polar_negForm, hq.polar_add_right]
    abel

lemma isNonDegenerate_negForm {q : A → QZ} (hq : IsNonDegenerate q) :
    IsNonDegenerate (fun x => - q x) := by
  intro x hx
  apply hq x
  intro y
  have h := hx y
  rw [polar_negForm] at h
  exact neg_eq_zero.mp h

end FMG2Helpers

namespace FMG2

/-- Orthogonal sum of two finite metric 2-groups. -/
@[reducible] def orth (f g : FMG2) : FMG2 where
  A := f.A × g.A
  addGroup := inferInstance
  fintype := inferInstance
  q := PaperA.orth f.q g.q
  hq := ⟨isQuadraticForm_orth f.hq.1 g.hq.1,
    isNonDegenerate_orth f.hq.1 g.hq.1 f.hq.2 g.hq.2⟩
  twoPow := by
    obtain ⟨r, hr⟩ := f.twoPow
    obtain ⟨s, hs⟩ := g.twoPow
    refine ⟨r + s, ?_⟩
    rw [Fintype.card_prod, hr, hs, pow_add]

/-- Negation of the quadratic form (same underlying group). -/
@[reducible] def neg (f : FMG2) : FMG2 where
  A := f.A
  addGroup := f.addGroup
  fintype := f.fintype
  q := fun x => - f.q x
  hq := ⟨isQuadraticForm_negForm f.hq.1, isNonDegenerate_negForm f.hq.2⟩
  twoPow := f.twoPow

/-- The trivial finite metric 2-group on `PUnit`. -/
@[reducible] def zero : FMG2 where
  A := PUnit
  addGroup := inferInstance
  fintype := inferInstance
  q := fun _ => 0
  hq := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [polar]
    · intro x
      simp [polar]
    · intro x y z
      simp [polar]
    · intro x y z
      simp [polar]
    · intro x hx
      exact Subsingleton.elim x 0
  twoPow := ⟨0, by simp⟩

end FMG2

/-- The block `C_1(1) = (Z/2, x²/4)`. -/
abbrev uBlock : FMG2 :=
  { A := ZMod (2 ^ 1)
    addGroup := inferInstance
    fintype := inferInstance
    q := Cform 1 1
    hq := ⟨isQuadraticForm_C_block 1 (by norm_num) 1, isNonDegenerate_Cform_one⟩
    twoPow := ⟨1, by rw [ZMod.card]⟩ }

/-- The block `C_2(1) = (Z/4, x²/8)`. -/
abbrev vBlock : FMG2 :=
  { A := ZMod (2 ^ 2)
    addGroup := inferInstance
    fintype := inferInstance
    q := Cform 2 1
    hq := ⟨isQuadraticForm_C_block 2 (by norm_num) 1, isNonDegenerate_Cform_two⟩
    twoPow := ⟨2, by rw [ZMod.card]⟩ }

/-- A metabolic finite metric 2-group: one admitting a Lagrangian subgroup. -/
def Metabolic (f : FMG2) : Prop := ∃ L : AddSubgroup f.A, IsLagrangian f.q L

/-- Generating relations for the free presentation of `W_pt(2)`. -/
noncomputable def W2Rel : Set (FMG2 →₀ ℤ) :=
  {x | (∃ f g : FMG2,
        x = Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f g : FMG2, Isometric f.q g.q ∧ x = Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f : FMG2, Metabolic f ∧ x = Finsupp.single f 1)}

noncomputable def W2Sub : AddSubgroup (FMG2 →₀ ℤ) := AddSubgroup.closure W2Rel

abbrev W2 : Type 1 := (FMG2 →₀ ℤ) ⧸ W2Sub

noncomputable instance : AddCommGroup W2 := by
  unfold W2
  infer_instance

noncomputable def W2.mk (f : FMG2) : W2 := QuotientAddGroup.mk' W2Sub (Finsupp.single f 1)

lemma W2.mk_eq_zero_iff {f : FMG2} :
    W2.mk f = 0 ↔ Finsupp.single f 1 ∈ W2Sub := by
  unfold W2.mk
  rw [QuotientAddGroup.mk'_apply]
  exact QuotientAddGroup.eq_zero_iff (N := W2Sub) (Finsupp.single f 1)

lemma W2.single_mem_of_rel {x : FMG2 →₀ ℤ} (hx : x ∈ W2Rel) : x ∈ W2Sub :=
  AddSubgroup.subset_closure hx

lemma W2.mk_sub_mk {f g : FMG2} (h : Finsupp.single f 1 - Finsupp.single g 1 ∈ W2Sub) :
    W2.mk f = W2.mk g := by
  have hzero : ((Finsupp.single f 1 - Finsupp.single g 1 : FMG2 →₀ ℤ) : W2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr h
  have hzero' : W2.mk f - W2.mk g = 0 := by
    unfold W2.mk
    simpa [map_sub] using hzero
  exact sub_eq_zero.mp hzero'

theorem W2.mk_orth (f g : FMG2) : W2.mk (FMG2.orth f g) = W2.mk f + W2.mk g := by
  have hmem : Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1 ∈ W2Sub :=
    W2.single_mem_of_rel (Or.inl ⟨f, g, rfl⟩)
  have hzero : ((Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1 : FMG2 →₀ ℤ) : W2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have hzero' : W2.mk (FMG2.orth f g) - W2.mk f - W2.mk g = 0 := by
    unfold W2.mk
    simpa [map_sub] using hzero
  calc W2.mk (FMG2.orth f g) = (W2.mk (FMG2.orth f g) - W2.mk f - W2.mk g)
        + (W2.mk f + W2.mk g) := by abel
    _ = W2.mk f + W2.mk g := by rw [hzero']; simp

theorem W2.mk_congr {f g : FMG2} (h : Isometric f.q g.q) : W2.mk f = W2.mk g := by
  have hmem : Finsupp.single f 1 - Finsupp.single g 1 ∈ W2Sub :=
    W2.single_mem_of_rel (Or.inr (Or.inl ⟨f, g, h, rfl⟩))
  exact W2.mk_sub_mk hmem

theorem W2.mk_metabolic {f : FMG2} (hf : Metabolic f) : W2.mk f = 0 := by
  have hmem : Finsupp.single f 1 ∈ W2Sub :=
    W2.single_mem_of_rel (Or.inr (Or.inr ⟨f, hf, rfl⟩))
  exact W2.mk_eq_zero_iff.mpr hmem

/-- Universal property: `W2` is the universal group receiving an orth-additive,
isometry-invariant, metabolic-killing map from `FMG2`. -/
theorem W2.universal {G : Type*} [AddCommGroup G] (φ : FMG2 → G)
    (horth : ∀ f g : FMG2, φ (FMG2.orth f g) = φ f + φ g)
    (hcongr : ∀ {f g : FMG2}, Isometric f.q g.q → φ f = φ g)
    (hmet : ∀ {f : FMG2}, Metabolic f → φ f = 0) :
    ∃ Φ : W2 →+ G, ∀ f : FMG2, Φ (W2.mk f) = φ f := by
  let ψl : (FMG2 →₀ ℤ) →+ G :=
    Finsupp.liftAddHom (fun f : FMG2 => zmultiplesHom G (φ f))
  have hψl : ∀ f : FMG2, ψl (Finsupp.single f 1) = φ f := by
    intro f
    unfold ψl
    rw [Finsupp.liftAddHom_apply_single]
    simp [zmultiplesHom]
  have hker : W2Sub ≤ ψl.ker := by
    change AddSubgroup.closure W2Rel ≤ ψl.ker
    rw [AddSubgroup.closure_le]
    rintro x (⟨f, g, rfl⟩ | ⟨f, g, hfg, rfl⟩ | ⟨f, hf, rfl⟩)
    · change ψl (Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1
          - Finsupp.single g 1) = 0
      rw [map_sub, map_sub, hψl, hψl, hψl, horth, add_sub_cancel_left, sub_self]
    · change ψl (Finsupp.single f 1 - Finsupp.single g 1) = 0
      rw [map_sub, hψl, hψl, hcongr hfg, sub_self]
    · change ψl (Finsupp.single f 1) = 0
      rw [hψl, hmet hf]
  refine ⟨QuotientAddGroup.lift W2Sub ψl hker, fun f => ?_⟩
  unfold W2.mk
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
  exact hψl f

end PaperA

namespace PaperA

/-! ## The classes `u = [C_1(1)]`, `v = [C_2(1)]`, `k = v - u` in `W_pt(2)` -/

noncomputable def u : W2 := W2.mk uBlock

noncomputable def v : W2 := W2.mk vBlock

noncomputable def k : W2 := v - u

/-! ## The order-parity invariant `ρ : W_pt(2) → Z/2`

For a finite metric 2-group `f`, `log₂ |A| mod 2` is additive under orthogonal sums,
isometry invariant, and vanishes on metabolic forms (because `|A| = |L|²`). -/

noncomputable def log2CardF (f : FMG2) : ℕ := f.twoPow.choose

lemma card_eq_two_pow_log2CardF (f : FMG2) : Fintype.card f.A = 2 ^ log2CardF f :=
  f.twoPow.choose_spec

lemma log2CardF_eq_of_card {f : FMG2} {r : ℕ} (h : Fintype.card f.A = 2 ^ r) :
    log2CardF f = r := by
  have h1 := card_eq_two_pow_log2CardF f
  have h2 : (2 : ℕ) ^ log2CardF f = 2 ^ r := by rw [← h1, h]
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2

noncomputable def rhoF (f : FMG2) : ZMod 2 := (log2CardF f : ZMod 2)

lemma rhoF_orth (f g : FMG2) : rhoF (FMG2.orth f g) = rhoF f + rhoF g := by
  simp only [rhoF]
  have hcard : Fintype.card (FMG2.orth f g).A = 2 ^ (log2CardF f + log2CardF g) := by
    show Fintype.card (f.A × g.A) = _
    rw [Fintype.card_prod, card_eq_two_pow_log2CardF f, card_eq_two_pow_log2CardF g, pow_add]
  have hr : log2CardF (FMG2.orth f g) = log2CardF f + log2CardF g :=
    log2CardF_eq_of_card hcard
  rw [hr]
  push_cast
  ring

lemma rhoF_congr {f g : FMG2} (h : Isometric f.q g.q) : rhoF f = rhoF g := by
  obtain ⟨e, _⟩ := h
  have hnat : log2CardF f = log2CardF g := by
    apply log2CardF_eq_of_card
    rw [← card_eq_two_pow_log2CardF g]
    exact Fintype.card_congr e.toEquiv
  simp only [rhoF, hnat]

lemma rhoF_metabolic {f : FMG2} (hf : Metabolic f) : rhoF f = 0 := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨r, hr⟩ := f.twoPow
  have hcard : Fintype.card f.A = Fintype.card L ^ 2 := card_eq_sq_of_lagrangian f.hq hL
  have hdvd : Fintype.card L ∣ 2 ^ r := by
    refine ⟨Fintype.card L, ?_⟩
    rw [← sq, ← hcard, hr]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hr_eq : r = 2 * s := by
    have h2 : (2 : ℕ) ^ r = (2 : ℕ) ^ (2 * s) := by
      rw [← hr, hcard, hs, ← pow_mul]
      congr 1
      ring
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2
  simp only [rhoF]
  rw [log2CardF_eq_of_card hr, hr_eq]
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Nat.cast_mul, h2z, zero_mul]

noncomputable def rho : W2 →+ ZMod 2 :=
  (W2.universal rhoF rhoF_orth (fun h => rhoF_congr h) (fun h => rhoF_metabolic h)).choose

lemma rho_mk (f : FMG2) : rho (W2.mk f) = rhoF f :=
  (W2.universal rhoF rhoF_orth (fun h => rhoF_congr h) (fun h => rhoF_metabolic h)).choose_spec f

lemma rho_u : rho u = 1 := by
  rw [u, rho_mk]
  simp only [rhoF]
  have hc : Fintype.card uBlock.A = 2 ^ 1 := by rw [ZMod.card]
  rw [log2CardF_eq_of_card hc]
  norm_num

lemma rho_v : rho v = 0 := by
  rw [v, rho_mk]
  simp only [rhoF]
  have hc : Fintype.card vBlock.A = 2 ^ 2 := by rw [ZMod.card]
  rw [log2CardF_eq_of_card hc]
  decide

lemma rho_k : rho k = 1 := by
  rw [k, map_sub, rho_v, rho_u]
  decide

/-- `C_1(1)` and `C_2(1)` are distinct in `W_pt(2)` (unconditional). -/
lemma v_ne_u : v ≠ u := by
  intro h
  have h2 := congrArg rho h
  rw [rho_v, rho_u] at h2
  exact absurd h2 (by decide)

lemma k_ne_zero : k ≠ 0 := by
  intro h
  have h2 := congrArg rho h
  rw [rho_k, map_zero] at h2
  exact absurd h2 (by decide)

end PaperA

namespace PaperA

/-! ## Finite bilinear metric 2-groups and `W_bil(2)` -/

/-- A finite bilinear metric 2-group: a finite abelian group of power-of-two order
with a non-degenerate symmetric bilinear form into `QZ = ℝ/ℤ`. -/
structure BMG2 where
  A : Type
  addGroup : AddCommGroup A
  fintype : Fintype A
  b : A → A → QZ
  symm : ∀ x y, b x y = b y x
  add_left : ∀ x y z, b (x + y) z = b x z + b y z
  add_right : ∀ x y z, b x (y + z) = b x y + b x z
  nondeg : ∀ x, (∀ y, b x y = 0) → x = 0
  twoPow : ∃ r : ℕ, Fintype.card A = 2 ^ r

attribute [instance] BMG2.addGroup BMG2.fintype

namespace BMG2

lemma b_zero_right (f : BMG2) (x : f.A) : f.b x 0 = 0 := by
  have h := f.add_right x 0 0
  rw [add_zero] at h
  have h2 : f.b x 0 + 0 = f.b x 0 + f.b x 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma b_zero_left (f : BMG2) (y : f.A) : f.b 0 y = 0 := by
  rw [f.symm 0 y]
  exact f.b_zero_right y

@[reducible] def orth (f g : BMG2) : BMG2 where
  A := f.A × g.A
  addGroup := inferInstance
  fintype := inferInstance
  b := fun x y => f.b x.1 y.1 + g.b x.2 y.2
  symm := fun x y => by
    rw [f.symm x.1 y.1, g.symm x.2 y.2, add_comm]
  add_left := fun x y z => by
    simp only [Prod.fst_add, Prod.snd_add, f.add_left, g.add_left]
    abel
  add_right := fun x y z => by
    simp only [Prod.fst_add, Prod.snd_add, f.add_right, g.add_right]
    abel
  nondeg := fun x hx => by
    have h1 : x.1 = 0 := f.nondeg x.1 (fun y => by
      have h := hx (y, 0)
      change f.b x.1 y + g.b x.2 0 = 0 at h
      rw [g.b_zero_right, add_zero] at h
      exact h)
    have h2 : x.2 = 0 := g.nondeg x.2 (fun y => by
      have h := hx (0, y)
      change f.b x.1 0 + g.b x.2 y = 0 at h
      rw [f.b_zero_right, zero_add] at h
      exact h)
    exact Prod.ext h1 h2
  twoPow := by
    obtain ⟨r, hr⟩ := f.twoPow
    obtain ⟨s, hs⟩ := g.twoPow
    refine ⟨r + s, ?_⟩
    rw [Fintype.card_prod, hr, hs, pow_add]

@[reducible] def neg (f : BMG2) : BMG2 where
  A := f.A
  addGroup := f.addGroup
  fintype := f.fintype
  b := fun x y => - f.b x y
  symm := fun x y => by rw [f.symm x y]
  add_left := fun x y z => by rw [f.add_left, neg_add]
  add_right := fun x y z => by rw [f.add_right, neg_add]
  nondeg := fun x hx => f.nondeg x (fun y => neg_eq_zero.mp (hx y))
  twoPow := f.twoPow

@[reducible] def zero : BMG2 where
  A := PUnit
  addGroup := inferInstance
  fintype := inferInstance
  b := fun _ _ => 0
  symm := fun _ _ => rfl
  add_left := fun _ _ _ => by simp
  add_right := fun _ _ _ => by simp
  nondeg := fun x _ => Subsingleton.elim x 0
  twoPow := ⟨0, by simp⟩

end BMG2

/-- Isometry of bilinear forms: an additive equivalence preserving the pairings. -/
def BilIsometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (b : A → A → QZ) (b' : B → B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x y, b' (e x) (e y) = b x y

/-- A Lagrangian subgroup for a bilinear form: `L = L^⊥`. -/
def BilLagrangian (f : BMG2) (L : AddSubgroup f.A) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, f.b x y = 0) ∧
    (∀ x : f.A, (∀ y ∈ L, f.b x y = 0) → x ∈ L)

/-- A metabolic bilinear metric 2-group. -/
def BilMetabolic (f : BMG2) : Prop := ∃ L : AddSubgroup f.A, BilLagrangian f L

/-- The cardinality identity `|A| = |L|²` for a Lagrangian `L` of a bilinear metric group. -/
theorem card_eq_sq_of_bilLagrangian (f : BMG2) {L : AddSubgroup f.A}
    (hL : BilLagrangian f L) [Fintype L] :
    Fintype.card f.A = Fintype.card L ^ 2 := by
  classical
  have hA : (∑ a : f.A, ∑ l : L, cexp (f.b a l.1)) = (Fintype.card f.A : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ l : L,
        ∑ a : f.A, cexp (f.b a l.1) =
          if l.1 = 0 then (Fintype.card f.A : ℂ) else 0 := by
      intro l
      let ψ : f.A →+ QZ :=
        { toFun := fun a => f.b a l.1
          map_zero' := f.b_zero_left l.1
          map_add' := fun a b => f.add_left a b l.1 }
      have hψ : ψ = 0 ↔ l.1 = 0 := by
        constructor
        · intro h
          apply f.nondeg l.1
          intro y
          have hy := DFunLike.congr_fun h y
          have hy' : f.b y l.1 = 0 := by simpa [ψ] using hy
          rw [f.symm]
          exact hy'
        · intro h
          ext a
          simp [ψ, h, f.b_zero_right]
      by_cases hc : l.1 = 0
      · rw [if_pos hc]
        exact sum_cexp_hom_eq_card ψ (hψ.mpr hc)
      · rw [if_neg hc]
        exact sum_cexp_hom_eq_zero ψ (fun h => hc (hψ.mp h))
    rw [Finset.sum_congr rfl (fun l _ => hinner l)]
    rw [Finset.sum_eq_single (⟨0, L.zero_mem⟩ : L)]
    · simp
    · intro l _ hne
      have hl : l.1 ≠ 0 := fun h => hne (Subtype.ext h)
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hL' : (∑ a : f.A, ∑ l : L, cexp (f.b a l.1)) =
      (Fintype.card L : ℂ) ^ 2 := by
    have hcond : ∀ a : f.A, (∀ y ∈ L, f.b a y = 0) ↔ a ∈ L := by
      intro a
      constructor
      · exact hL.2 a
      · intro ha y hy
        exact hL.1 a ha y hy
    have hinner : ∀ a : f.A,
        ∑ l : L, cexp (f.b a l.1) =
          if (∀ y ∈ L, f.b a y = 0) then (Fintype.card L : ℂ) else 0 := by
      intro a
      let φ : L →+ QZ :=
        { toFun := fun k => f.b a k.1
          map_zero' := f.b_zero_right a
          map_add' := fun b c => f.add_right a b.1 c.1 }
      have hφ : φ = 0 ↔ (∀ y ∈ L, f.b a y = 0) := by
        constructor
        · intro h y hy
          have := DFunLike.congr_fun h ⟨y, hy⟩
          simpa [φ] using this
        · intro h
          ext k
          simpa [φ] using h k.1 k.2
      by_cases hc : (∀ y ∈ L, f.b a y = 0)
      · rw [if_pos hc]
        exact sum_cexp_hom_eq_card φ (hφ.mpr hc)
      · rw [if_neg hc]
        exact sum_cexp_hom_eq_zero φ (fun h => hc (hφ.mp h))
    rw [Finset.sum_congr rfl (fun a _ => hinner a)]
    simp_rw [hcond]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun a : f.A => a ∈ L)).card = Fintype.card L := by
      rw [← Fintype.card_subtype]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  have hcomplex : (Fintype.card f.A : ℂ) = (Fintype.card L : ℂ) ^ 2 := by
    rw [← hA, hL']
  exact_mod_cast hcomplex

end PaperA

namespace PaperA

/-! ## The Witt group `W_bil(2)` and the polar forgetful map -/

/-- Generating relations for the free presentation of `W_bil(2)`. -/
noncomputable def WBilRel : Set (BMG2 →₀ ℤ) :=
  {x | (∃ f g : BMG2,
        x = Finsupp.single (BMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f g : BMG2, BilIsometric f.b g.b ∧ x = Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f : BMG2, BilMetabolic f ∧ x = Finsupp.single f 1)}

noncomputable def WBilSub : AddSubgroup (BMG2 →₀ ℤ) := AddSubgroup.closure WBilRel

abbrev WBil2 : Type 1 := (BMG2 →₀ ℤ) ⧸ WBilSub

noncomputable instance : AddCommGroup WBil2 := by
  unfold WBil2
  infer_instance

noncomputable def WBil2.mk (f : BMG2) : WBil2 := QuotientAddGroup.mk' WBilSub (Finsupp.single f 1)

lemma WBil2.mk_eq_zero_iff {f : BMG2} :
    WBil2.mk f = 0 ↔ Finsupp.single f 1 ∈ WBilSub := by
  unfold WBil2.mk
  rw [QuotientAddGroup.mk'_apply]
  exact QuotientAddGroup.eq_zero_iff (N := WBilSub) (Finsupp.single f 1)

lemma WBil2.single_mem_of_rel {x : BMG2 →₀ ℤ} (hx : x ∈ WBilRel) : x ∈ WBilSub :=
  AddSubgroup.subset_closure hx

lemma WBil2.mk_sub_mk {f g : BMG2} (h : Finsupp.single f 1 - Finsupp.single g 1 ∈ WBilSub) :
    WBil2.mk f = WBil2.mk g := by
  have hzero : ((Finsupp.single f 1 - Finsupp.single g 1 : BMG2 →₀ ℤ) : WBil2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr h
  have hzero' : WBil2.mk f - WBil2.mk g = 0 := by
    unfold WBil2.mk
    simpa [map_sub] using hzero
  exact sub_eq_zero.mp hzero'

theorem WBil2.mk_orth (f g : BMG2) :
    WBil2.mk (BMG2.orth f g) = WBil2.mk f + WBil2.mk g := by
  have hmem : Finsupp.single (BMG2.orth f g) 1 - Finsupp.single f 1
      - Finsupp.single g 1 ∈ WBilSub :=
    WBil2.single_mem_of_rel (Or.inl ⟨f, g, rfl⟩)
  have hzero : ((Finsupp.single (BMG2.orth f g) 1 - Finsupp.single f 1
      - Finsupp.single g 1 : BMG2 →₀ ℤ) : WBil2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have hzero' : WBil2.mk (BMG2.orth f g) - WBil2.mk f - WBil2.mk g = 0 := by
    unfold WBil2.mk
    simpa [map_sub] using hzero
  calc WBil2.mk (BMG2.orth f g)
        = (WBil2.mk (BMG2.orth f g) - WBil2.mk f - WBil2.mk g)
          + (WBil2.mk f + WBil2.mk g) := by abel
    _ = WBil2.mk f + WBil2.mk g := by rw [hzero']; simp

theorem WBil2.mk_congr {f g : BMG2} (h : BilIsometric f.b g.b) :
    WBil2.mk f = WBil2.mk g := by
  have hmem : Finsupp.single f 1 - Finsupp.single g 1 ∈ WBilSub :=
    WBil2.single_mem_of_rel (Or.inr (Or.inl ⟨f, g, h, rfl⟩))
  exact WBil2.mk_sub_mk hmem

theorem WBil2.mk_metabolic {f : BMG2} (hf : BilMetabolic f) : WBil2.mk f = 0 := by
  have hmem : Finsupp.single f 1 ∈ WBilSub :=
    WBil2.single_mem_of_rel (Or.inr (Or.inr ⟨f, hf, rfl⟩))
  exact WBil2.mk_eq_zero_iff.mpr hmem

/-- Universal property of `W_bil(2)`. -/
theorem WBil2.universal {G : Type*} [AddCommGroup G] (φ : BMG2 → G)
    (horth : ∀ f g : BMG2, φ (BMG2.orth f g) = φ f + φ g)
    (hcongr : ∀ {f g : BMG2}, BilIsometric f.b g.b → φ f = φ g)
    (hmet : ∀ {f : BMG2}, BilMetabolic f → φ f = 0) :
    ∃ Φ : WBil2 →+ G, ∀ f : BMG2, Φ (WBil2.mk f) = φ f := by
  let ψl : (BMG2 →₀ ℤ) →+ G :=
    Finsupp.liftAddHom (fun f : BMG2 => zmultiplesHom G (φ f))
  have hψl : ∀ f : BMG2, ψl (Finsupp.single f 1) = φ f := by
    intro f
    unfold ψl
    rw [Finsupp.liftAddHom_apply_single]
    simp [zmultiplesHom]
  have hker : WBilSub ≤ ψl.ker := by
    change AddSubgroup.closure WBilRel ≤ ψl.ker
    rw [AddSubgroup.closure_le]
    rintro x (⟨f, g, rfl⟩ | ⟨f, g, hfg, rfl⟩ | ⟨f, hf, rfl⟩)
    · change ψl (Finsupp.single (BMG2.orth f g) 1 - Finsupp.single f 1
          - Finsupp.single g 1) = 0
      rw [map_sub, map_sub, hψl, hψl, hψl, horth, add_sub_cancel_left, sub_self]
    · change ψl (Finsupp.single f 1 - Finsupp.single g 1) = 0
      rw [map_sub, hψl, hψl, hcongr hfg, sub_self]
    · change ψl (Finsupp.single f 1) = 0
      rw [hψl, hmet hf]
  refine ⟨QuotientAddGroup.lift WBilSub ψl hker, fun f => ?_⟩
  unfold WBil2.mk
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
  exact hψl f

/-! ## The polar forgetful map `F : W_pt(2) → W_bil(2)` -/

/-- The polar form of a finite metric 2-group, as a bilinear metric 2-group. -/
abbrev polarBMG (f : FMG2) : BMG2 :=
  { A := f.A
    addGroup := f.addGroup
    fintype := f.fintype
    b := fun x y => polar f.q x y
    symm := fun x y => f.hq.1.polar_symm x y
    add_left := fun x y z => f.hq.1.polar_add_left x y z
    add_right := fun x y z => f.hq.1.polar_add_right x y z
    nondeg := f.hq.2
    twoPow := f.twoPow }

lemma polarBMG_orth (f g : FMG2) :
    BilIsometric (polarBMG (FMG2.orth f g)).b (BMG2.orth (polarBMG f) (polarBMG g)).b := by
  refine ⟨AddEquiv.refl (f.A × g.A), fun x y => ?_⟩
  exact (polar_orth f.q g.q x y).symm

lemma polarBMG_congr {f g : FMG2} (h : Isometric f.q g.q) :
    BilIsometric (polarBMG f).b (polarBMG g).b := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x y => ?_⟩
  change polar g.q (e x) (e y) = polar f.q x y
  simp only [polar]
  rw [← map_add e x y, he (x + y), he x, he y]

lemma polarBMG_metabolic {f : FMG2} (hf : Metabolic f) : BilMetabolic (polarBMG f) := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨L, hL.2.1, fun x hx => hL.2.2 x hx⟩

/-- The polar forgetful homomorphism `F : W_pt(2) → W_bil(2)`. -/
noncomputable def polarMap : W2 →+ WBil2 :=
  (W2.universal (fun f : FMG2 => WBil2.mk (polarBMG f))
    (fun f g => by
      rw [← WBil2.mk_orth]
      exact WBil2.mk_congr (polarBMG_orth f g))
    (fun {f g} hfg => WBil2.mk_congr (polarBMG_congr hfg))
    (fun {f} hf => WBil2.mk_metabolic (polarBMG_metabolic hf))).choose

lemma polarMap_mk (f : FMG2) : polarMap (W2.mk f) = WBil2.mk (polarBMG f) :=
  (W2.universal (fun f : FMG2 => WBil2.mk (polarBMG f))
    (fun f g => by
      rw [← WBil2.mk_orth]
      exact WBil2.mk_congr (polarBMG_orth f g))
    (fun {f g} hfg => WBil2.mk_congr (polarBMG_congr hfg))
    (fun {f} hf => WBil2.mk_metabolic (polarBMG_metabolic hf))).choose_spec f

/-- The bilinear block `A₁ = (Z/2, xy/2) = polar(C₁(1))`. -/
abbrev A1 : BMG2 := polarBMG uBlock

/-- The bilinear block `A₂ = (Z/4, xy/4) = polar(C₂(1))`. -/
abbrev A2 : BMG2 := polarBMG vBlock

lemma polarMap_u : polarMap u = WBil2.mk A1 := by
  rw [u, polarMap_mk]

lemma polarMap_v : polarMap v = WBil2.mk A2 := by
  rw [v, polarMap_mk]

end PaperA

namespace PaperA

/-! ## Polar values of the `C`-blocks and the order-parity invariant on `W_bil(2)` -/

lemma polar_Cform_one_eq (x y : ZMod (2 ^ 1)) :
    polar (Cform 1 1) x y =
      (((((x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : QZ) := by
  have h : ((1 * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1)
      = (((x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1) := by
    push_cast; ring
  rw [polar_C_block 1 (by norm_num) 1 x y, h]

lemma polar_Cform_two_eq (x y : ZMod (2 ^ 2)) :
    polar (Cform 2 1) x y =
      (((((x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
  have h : ((1 * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 2)
      = (((x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 2) := by
    push_cast; ring
  rw [polar_C_block 2 (by norm_num) 1 x y, h]

lemma QZ.int_coe_eq_zero (m : ℤ) : (((m : ℝ)) : QZ) = 0 := by
  have h0 : ((0 : ℝ) : QZ) = (0 : QZ) := by simp
  rw [← h0, QZ.coe_eq_iff]
  exact ⟨m, by simp⟩

lemma QZ.add_self_coe_div_two (a : ℤ) :
    ((((a : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) +
      ((((a : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) = 0 := by
  rw [← AddCircle.coe_add]
  have h0 : (0 : QZ) = ((0 : ℝ) : QZ) := by simp
  rw [h0, QZ.coe_eq_iff]
  refine ⟨a, ?_⟩
  push_cast
  ring

/-- The subgroup `{0, 2} ⊆ Z/4`. -/
def L4 : AddSubgroup (ZMod (2 ^ 2)) where
  carrier := {x | x = 0 ∨ x = 2}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by decide)
  neg_mem' := by
    intro a ha
    rcases ha with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by decide)

/-- The block `A₂ = (Z/4, xy/4)` is metabolic. -/
lemma bilLagrangian_L4 : BilLagrangian A2 L4 := by
  constructor
  · intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact A2.b_zero_left 0
    · exact A2.b_zero_left 2
    · exact A2.b_zero_right 2
    · simp only [A2, polarBMG]
      rw [polar_Cform_two_eq]
      have h2v : ((2 : ZMod (2 ^ 2)).val : ℤ) = 2 := by decide
      rw [h2v]
      have h1 : ((((2 * 2 : ℤ) : ℝ)) / ((2 : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by norm_num
      rw [h1]
      exact QZ.int_coe_eq_zero 1
  · intro x hx
    have h2 := hx 2 (Or.inr rfl)
    have hx2 : x * 2 = 0 := by
      simp only [A2, polarBMG] at h2
      rw [polar_Cform_two_eq] at h2
      have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 2
      rw [← h0, QZ.coe_div_two_pow_eq_iff (K := 2)] at h2
      have h2v : ((2 : ZMod (2 ^ 2)).val : ℤ) = 2 := by decide
      rw [h2v] at h2
      push_cast at h2
      have hxcast : ((ZMod.val (n := 2 ^ 2) x : ℕ) : ZMod (2 ^ 2)) = x :=
        ZMod.natCast_zmod_val (n := 2 ^ 2) x
      rw [hxcast] at h2
      simpa using h2
    fin_cases x
    · exact Or.inl rfl
    · exfalso; exact absurd hx2 (by decide)
    · exact Or.inr rfl
    · exfalso; exact absurd hx2 (by decide)

lemma bilMetabolic_A2 : BilMetabolic A2 := ⟨L4, bilLagrangian_L4⟩

lemma polarMap_v_eq_zero : polarMap v = 0 := by
  rw [polarMap_v]
  exact WBil2.mk_metabolic bilMetabolic_A2

/-- The diagonal subgroup `{(t,t)} ⊆ (Z/2)²`. -/
def Ldiag2 : AddSubgroup (ZMod (2 ^ 1) × ZMod (2 ^ 1)) where
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    show a.1 + b.1 = a.2 + b.2
    rw [show a.1 = a.2 from ha, show b.1 = b.2 from hb]
  neg_mem' := by
    intro a ha
    show -a.1 = -a.2
    rw [show a.1 = a.2 from ha]

/-- `A₁ ⊕ A₁ = (Z/2)²` with the diagonal form is metabolic. -/
lemma bilLagrangian_Ldiag2 : BilLagrangian (BMG2.orth A1 A1) Ldiag2 := by
  constructor
  · intro x hx y hy
    have hx' : x.1 = x.2 := hx
    have hy' : y.1 = y.2 := hy
    simp only [BMG2.orth, A1, polarBMG]
    rw [polar_Cform_one_eq, polar_Cform_one_eq, hx', hy']
    exact QZ.add_self_coe_div_two _
  · intro x hx
    have h1 : x.1 = x.2 := by
      have h := hx (1, 1) (by rfl)
      simp only [BMG2.orth, A1, polarBMG] at h
      rw [polar_Cform_one_eq, polar_Cform_one_eq] at h
      have h1v : ((1 : ZMod (2 ^ 1)).val : ℤ) = 1 := by decide
      rw [h1v, mul_one, mul_one] at h
      have hsum : (((((ZMod.val (n := 2 ^ 1) x.1 : ℤ) : ℝ) / ((2 : ℝ) ^ 1))
          + (((ZMod.val (n := 2 ^ 1) x.2 : ℤ) : ℝ) / ((2 : ℝ) ^ 1))) : ℝ)
          = ((((ZMod.val (n := 2 ^ 1) x.1 : ℤ) + (ZMod.val (n := 2 ^ 1) x.2 : ℤ) : ℤ) : ℝ)
            / ((2 : ℝ) ^ 1)) := by
        push_cast; ring
      rw [← AddCircle.coe_add, hsum] at h
      have h0 : (0 : QZ) = ((0 : ℝ) : QZ) := by simp
      rw [h0, QZ.coe_eq_iff] at h
      obtain ⟨m, hm⟩ := h
      have hR : (((ZMod.val (n := 2 ^ 1) x.1 : ℤ) + (ZMod.val (n := 2 ^ 1) x.2 : ℤ) : ℤ) : ℝ)
          = 2 * (m : ℝ) := by
        rw [hm]
        ring
      have h2m : ((ZMod.val (n := 2 ^ 1) x.1 : ℤ) + (ZMod.val (n := 2 ^ 1) x.2 : ℤ)) = 2 * m := by
        exact_mod_cast hR
      have hv1 : ZMod.val (n := 2 ^ 1) x.1 < 2 := ZMod.val_lt (n := 2 ^ 1) x.1
      have hv2 : ZMod.val (n := 2 ^ 1) x.2 < 2 := ZMod.val_lt (n := 2 ^ 1) x.2
      have hval : ZMod.val (n := 2 ^ 1) x.1 = ZMod.val (n := 2 ^ 1) x.2 := by omega
      calc x.1 = ((ZMod.val (n := 2 ^ 1) x.1 : ℕ) : ZMod (2 ^ 1)) :=
            (ZMod.natCast_zmod_val (n := 2 ^ 1) x.1).symm
        _ = ((ZMod.val (n := 2 ^ 1) x.2 : ℕ) : ZMod (2 ^ 1)) := by rw [hval]
        _ = x.2 := ZMod.natCast_zmod_val (n := 2 ^ 1) x.2
    exact h1

lemma two_A1 : (2 : ℕ) • WBil2.mk A1 = 0 := by
  rw [two_nsmul, ← WBil2.mk_orth]
  exact WBil2.mk_metabolic ⟨Ldiag2, bilLagrangian_Ldiag2⟩

lemma polarMap_k : polarMap k = WBil2.mk A1 := by
  rw [k, map_sub, polarMap_v_eq_zero, polarMap_u, zero_sub]
  have hxx : WBil2.mk A1 + WBil2.mk A1 = 0 := by
    simpa [two_nsmul] using two_A1
  have hneg : - WBil2.mk A1 = WBil2.mk A1 := by
    have h1 : WBil2.mk A1 = - WBil2.mk A1 := (eq_neg_iff_add_eq_zero).mpr hxx
    exact h1.symm
  exact hneg

/-! ### `ρ_bil : W_bil(2) → Z/2` and `[A₁] ≠ 0` -/

noncomputable def log2CardB (f : BMG2) : ℕ := f.twoPow.choose

lemma card_eq_two_pow_log2CardB (f : BMG2) : Fintype.card f.A = 2 ^ log2CardB f :=
  f.twoPow.choose_spec

lemma log2CardB_eq_of_card {f : BMG2} {r : ℕ} (h : Fintype.card f.A = 2 ^ r) :
    log2CardB f = r := by
  have h1 := card_eq_two_pow_log2CardB f
  have h2 : (2 : ℕ) ^ log2CardB f = 2 ^ r := by rw [← h1, h]
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2

noncomputable def rhoBF (f : BMG2) : ZMod 2 := (log2CardB f : ZMod 2)

lemma rhoBF_orth (f g : BMG2) : rhoBF (BMG2.orth f g) = rhoBF f + rhoBF g := by
  simp only [rhoBF]
  have hcard : Fintype.card (BMG2.orth f g).A = 2 ^ (log2CardB f + log2CardB g) := by
    show Fintype.card (f.A × g.A) = _
    rw [Fintype.card_prod, card_eq_two_pow_log2CardB f, card_eq_two_pow_log2CardB g, pow_add]
  have hr : log2CardB (BMG2.orth f g) = log2CardB f + log2CardB g :=
    log2CardB_eq_of_card hcard
  rw [hr]
  push_cast
  ring

lemma rhoBF_congr {f g : BMG2} (h : BilIsometric f.b g.b) : rhoBF f = rhoBF g := by
  obtain ⟨e, _⟩ := h
  have hnat : log2CardB f = log2CardB g := by
    apply log2CardB_eq_of_card
    rw [← card_eq_two_pow_log2CardB g]
    exact Fintype.card_congr e.toEquiv
  simp only [rhoBF, hnat]

lemma rhoBF_metabolic {f : BMG2} (hf : BilMetabolic f) : rhoBF f = 0 := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨r, hr⟩ := f.twoPow
  have hcard : Fintype.card f.A = Fintype.card L ^ 2 := card_eq_sq_of_bilLagrangian f hL
  have hdvd : Fintype.card L ∣ 2 ^ r := by
    refine ⟨Fintype.card L, ?_⟩
    rw [← sq, ← hcard, hr]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hr_eq : r = 2 * s := by
    have h2 : (2 : ℕ) ^ r = (2 : ℕ) ^ (2 * s) := by
      rw [← hr, hcard, hs, ← pow_mul]
      congr 1
      ring
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2
  simp only [rhoBF]
  rw [log2CardB_eq_of_card hr, hr_eq]
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Nat.cast_mul, h2z, zero_mul]

noncomputable def rhoBil : WBil2 →+ ZMod 2 :=
  (WBil2.universal rhoBF rhoBF_orth (fun h => rhoBF_congr h) (fun h => rhoBF_metabolic h)).choose

lemma rhoBil_mk (f : BMG2) : rhoBil (WBil2.mk f) = rhoBF f :=
  (WBil2.universal rhoBF rhoBF_orth (fun h => rhoBF_congr h) (fun h => rhoBF_metabolic h)).choose_spec f

/-- `[A₁] ≠ 0` in `W_bil(2)` (unconditional). -/
lemma WBil2_mk_A1_ne_zero : WBil2.mk A1 ≠ 0 := by
  intro h
  have h2 := congrArg rhoBil h
  rw [rhoBil_mk, map_zero] at h2
  have hc : Fintype.card A1.A = 2 ^ 1 := by
    show Fintype.card (ZMod (2 ^ 1)) = 2 ^ 1
    rw [ZMod.card]
  simp only [rhoBF] at h2
  rw [log2CardB_eq_of_card hc] at h2
  exact absurd h2 (by decide)

end PaperA

namespace PaperA

/-! ## The presentation `⟨u,v | 8u = 0, 2v = 2u⟩ ≅ Z/8 ⊕ Z/2` -/

/-- Universal property of `ZMod 8 × ZMod 2` with `ū = (1,1)` and `v̄ = (1,0)`:
`(ZMod 8 × ZMod 2)` is the abelian group presented by `⟨u,v | 8u = 0, 2v = 2u⟩`,
and every element `(r,s)` equals `r • v̄ + s • (v̄ - ū)` in the presentation. -/
theorem presentation_universal {G : Type*} [AddCommGroup G] (a b : G)
    (h8 : (8 : ℤ) • a = 0) (h2 : (2 : ℤ) • b = (2 : ℤ) • a) :
    ∃ Φ : (ZMod 8 × ZMod 2) →+ G, Φ (1, 1) = a ∧ Φ (1, 0) = b ∧
      ∀ (r : ZMod 8) (s : ZMod 2),
        Φ (r, s) = ((r.val : ℕ) : ℤ) • b + ((s.val : ℕ) : ℤ) • (b - a) := by
  have hbb : b + b = a + a := by simpa [two_zsmul] using h2
  have h8b : (8 : ℤ) • b = 0 := by
    have h1 : (8 : ℤ) • b = (4 : ℤ) • ((2 : ℤ) • b) := by
      rw [← mul_zsmul]; norm_num
    rw [h1, h2]
    have h2' : (4 : ℤ) • ((2 : ℤ) • a) = (8 : ℤ) • a := by
      rw [← mul_zsmul]; norm_num
    rw [h2', h8]
  let k : G := b - a
  have h2k : (2 : ℤ) • k = 0 := by
    show (2 : ℤ) • (b - a) = 0
    rw [smul_sub]
    have h2' : (2 : ℤ) • b = (2 : ℤ) • a := h2
    rw [h2', sub_self]
  let φ1 : ZMod 8 →+ G :=
    ZMod.lift 8 ⟨zmultiplesHom G b, by simpa [zmultiplesHom] using h8b⟩
  let φ2 : ZMod 2 →+ G :=
    ZMod.lift 2 ⟨zmultiplesHom G k, by simpa [zmultiplesHom] using h2k⟩
  let Φ : (ZMod 8 × ZMod 2) →+ G :=
    φ1.comp (AddMonoidHom.fst (ZMod 8) (ZMod 2)) +
      φ2.comp (AddMonoidHom.snd (ZMod 8) (ZMod 2))
  have hφ1 : ∀ m : ℤ, φ1 (m : ZMod 8) = m • b := by
    intro m
    simp only [φ1, ZMod.lift_coe]
    simp [zmultiplesHom]
  have hφ2 : ∀ m : ℤ, φ2 (m : ZMod 2) = m • k := by
    intro m
    simp only [φ2, ZMod.lift_coe]
    simp [zmultiplesHom]
  have hφ1_one : φ1 1 = b := by
    have h := hφ1 1
    simpa using h
  have hφ2_one : φ2 1 = k := by
    have h := hφ2 1
    simpa using h
  have hΦeval : ∀ (r : ZMod 8) (s : ZMod 2),
      Φ (r, s) = ((r.val : ℕ) : ℤ) • b + ((s.val : ℕ) : ℤ) • k := by
    intro r s
    have hr : (((r.val : ℕ) : ℤ) : ZMod 8) = r := by
      push_cast
      exact ZMod.natCast_zmod_val r
    have hs : (((s.val : ℕ) : ℤ) : ZMod 2) = s := by
      push_cast
      exact ZMod.natCast_zmod_val s
    have h : Φ (r, s) = φ1 r + φ2 s := rfl
    have h1 : φ1 r = ((r.val : ℕ) : ℤ) • b := by
      conv_lhs => rw [← hr]
      exact hφ1 _
    have h2 : φ2 s = ((s.val : ℕ) : ℤ) • k := by
      conv_lhs => rw [← hs]
      exact hφ2 _
    rw [h, h1, h2]
  refine ⟨Φ, ?_, ?_, hΦeval⟩
  · have h : Φ (1, 1) = φ1 1 + φ2 1 := rfl
    rw [h, hφ1_one, hφ2_one]
    show b + k = a
    show b + (b - a) = a
    calc b + (b - a) = (b + b) - a := by abel
      _ = (a + a) - a := by rw [hbb]
      _ = a := by abel
  · have h : Φ (1, 0) = φ1 1 + φ2 0 := rfl
    rw [h, hφ1_one]
    simp

/-- **Structure of `W_pt(2)` from the presentation.**  If `W` is generated by
`a, b` with `8a = 0`, `2b = 2a`, and `c : W → Z/8` is a homomorphism with
`c a = c b = 1`, and `b ≠ a`, then `W ≅ Z/8 ⊕ Z/2` with `a ↦ (1,1)`,
`b ↦ (1,0)`, `k = b - a ↦ (0,1)`; moreover `c x` is the first coordinate and
`ker c = {0, b - a}`. -/
theorem w_pt_2_structure {W : Type*} [AddCommGroup W] (a b : W)
    (h8 : (8 : ℤ) • a = 0) (h2 : (2 : ℤ) • b = (2 : ℤ) • a)
    (hgen : ∀ x : W, ∃ m n : ℤ, x = m • a + n • b)
    (c : W →+ ZMod 8) (hca : c a = 1) (hcb : c b = 1) (hne : b ≠ a) :
    ∃ e : W ≃+ (ZMod 8 × ZMod 2),
      e a = (1, 1) ∧ e b = (1, 0) ∧ e (b - a) = (0, 1) ∧
        (∀ x : W, c x = (e x).1) ∧
        (∀ x : W, c x = 0 ↔ x = 0 ∨ x = b - a) := by
  classical
  obtain ⟨Φ, hΦa, hΦb, hΦeval⟩ := presentation_universal a b h8 h2
  have hck : c (b - a) = 0 := by rw [map_sub, hcb, hca, sub_self]
  -- `c ∘ Φ` is the first projection
  have hcf : ∀ p : ZMod 8 × ZMod 2, c (Φ p) = p.1 := by
    intro p
    obtain ⟨r, s⟩ := p
    rw [hΦeval r s, map_add, map_zsmul, map_zsmul, hcb, hck]
    simp only [zsmul_zero, add_zero]
    have h1 : (((r.val : ℕ) : ℤ) • (1 : ZMod 8)) = r := by
      rw [zsmul_eq_mul, mul_one]
      push_cast
      exact ZMod.natCast_zmod_val r
    exact h1
  -- surjectivity
  have hsurj : Function.Surjective Φ := by
    intro x
    have hx : x ∈ Φ.range := by
      obtain ⟨m, n, rfl⟩ := hgen x
      have ha : a ∈ Φ.range := ⟨(1, 1), hΦa⟩
      have hb : b ∈ Φ.range := ⟨(1, 0), hΦb⟩
      exact Φ.range.add_mem (Φ.range.zsmul_mem ha m) (Φ.range.zsmul_mem hb n)
    rwa [AddMonoidHom.mem_range] at hx
  -- injectivity
  have hk : b - a ≠ 0 := sub_ne_zero.mpr hne
  have hΦ01 : Φ (0, 1) = b - a := by
    have h := hΦeval 0 1
    have h0v : ((0 : ZMod 8).val : ℕ) = 0 := rfl
    have h1v : ((1 : ZMod 2).val : ℕ) = 1 := rfl
    rw [h0v, h1v] at h
    simpa using h
  have hinj : Function.Injective Φ := by
    intro p q hpq
    have h1 : p.1 = q.1 := by
      rw [← hcf p, ← hcf q, hpq]
    by_contra hne'
    have hsub : p - q = (0, 1) := by
      apply Prod.ext
      · simp [h1]
      · have hp2 : p.2 ≠ q.2 := fun h => hne' (Prod.ext h1 h)
        have hpq2 : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hp2
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h01 (p.2 - q.2) with h | h
        · exact absurd h hpq2
        · exact h
    have hzero : Φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    rw [hsub, hΦ01] at hzero
    exact hk hzero
  let φ : (ZMod 8 × ZMod 2) ≃+ W := AddEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  let e : W ≃+ (ZMod 8 × ZMod 2) := φ.symm
  have hea : e a = (1, 1) := by
    change φ.symm a = (1, 1)
    rw [← hΦa]
    exact φ.symm_apply_apply (1, 1)
  have heb : e b = (1, 0) := by
    change φ.symm b = (1, 0)
    rw [← hΦb]
    exact φ.symm_apply_apply (1, 0)
  have hek : e (b - a) = (0, 1) := by
    rw [map_sub, hea, heb]
    decide
  have hce : ∀ x : W, c x = (e x).1 := by
    intro x
    have hx : Φ (e x) = x := by
      change φ (φ.symm x) = x
      exact φ.apply_symm_apply x
    have h2 := hcf (e x)
    rw [hx] at h2
    exact h2
  refine ⟨e, hea, heb, hek, hce, ?_⟩
  intro x
  constructor
  · intro hx
    have h0 : (e x).1 = 0 := by rw [← hce x, hx]
    have hmem : ((e x).2 = 0 ∨ (e x).2 = 1) := by
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact h01 (e x).2
    have hpair : e x = (0, 0) ∨ e x = (0, 1) := by
      rcases hmem with h | h
      · left; ext <;> simp [h0, h]
      · right; ext <;> simp [h0, h]
    rcases hpair with h | h
    · left
      have h3 := congrArg e.symm h
      rw [e.symm_apply_apply] at h3
      have h4 : e.symm (0, 0) = 0 := by
        change φ (0, 0) = 0
        exact map_zero φ
      rw [h4] at h3
      exact h3
    · right
      have h3 : e.symm (0, 1) = b - a := by
        rw [← hek, e.symm_apply_apply]
      calc x = e.symm (e x) := (e.symm_apply_apply x).symm
        _ = e.symm (0, 1) := by rw [h]
        _ = b - a := h3
  · rintro (rfl | rfl)
    · simp
    · exact hck

end PaperA

namespace PaperA

/-! ## The splitting `W_pt(2) ≅ W_bil(2) ⊕ Z/8` -/

lemma zsmul_one_zmod2 (m : ℤ) : m • (1 : ZMod 2) = (m : ZMod 2) := by
  rw [zsmul_eq_mul, mul_one]

lemma two_A1_z : (2 : ℤ) • WBil2.mk A1 = 0 := by
  simpa [two_zsmul, two_nsmul] using two_A1

lemma zsmul_A1_eq_zero_iff (m : ℤ) :
    m • WBil2.mk A1 = 0 ↔ (m : ZMod 2) = 0 := by
  constructor
  · intro h
    by_contra hm
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hm1 : (m : ZMod 2) = 1 := by
      rcases h01 (m : ZMod 2) with h0 | h1
      · exact absurd h0 hm
      · exact h1
    have hdvd : (2 : ℤ) ∣ (m - 1) := by
      have hzero : ((m - 1 : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [hm1]
        decide
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    obtain ⟨t, ht⟩ := hdvd
    have hm2 : m = 2 * t + 1 := by linarith
    have hmX : m • WBil2.mk A1 = WBil2.mk A1 := by
      rw [hm2, add_zsmul, mul_comm, mul_zsmul, one_zsmul]
      rw [two_A1_z, smul_zero, zero_add]
    rw [hmX] at h
    exact WBil2_mk_A1_ne_zero h
  · intro hm
    have hdvd : (2 : ℤ) ∣ m := by
      have hzero : ((m : ℤ) : ZMod 2) = 0 := hm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, mul_comm, mul_zsmul, two_A1_z, smul_zero]

lemma zsmul_A1_eq_A1_of_ne_zero {m : ℤ} (h : m • WBil2.mk A1 ≠ 0) :
    m • WBil2.mk A1 = WBil2.mk A1 := by
  have hm0 : (m : ZMod 2) ≠ 0 := fun h0 => h ((zsmul_A1_eq_zero_iff m).mpr h0)
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hm1 : (m : ZMod 2) = 1 := by
    rcases h01 (m : ZMod 2) with h0 | h1
    · exact absurd h0 hm0
    · exact h1
  have hdvd : (2 : ℤ) ∣ (m - 1) := by
    have hzero : ((m - 1 : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hm1]
      decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  obtain ⟨t, ht⟩ := hdvd
  have hm2 : m = 2 * t + 1 := by linarith
  rw [hm2, add_zsmul, mul_comm, mul_zsmul, one_zsmul, two_A1_z, smul_zero, zero_add]

lemma polarMap_eq_zero_iff
    (hgen : ∀ x : W2, ∃ m n : ℤ, x = m • u + n • v)
    (h2 : (2 : ℤ) • v = (2 : ℤ) • u) (x : W2) :
    polarMap x = 0 ↔ ∃ n : ℤ, x = n • v := by
  constructor
  · intro hx
    obtain ⟨m, n, rfl⟩ := hgen x
    rw [map_add, map_zsmul, map_zsmul, polarMap_u, polarMap_v_eq_zero] at hx
    simp only [smul_zero, add_zero] at hx
    have hm0 : (m : ZMod 2) = 0 := (zsmul_A1_eq_zero_iff m).mp hx
    have hdvd : (2 : ℤ) ∣ m := by
      have hzero : ((m : ℤ) : ZMod 2) = 0 := hm0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    obtain ⟨t, ht⟩ := hdvd
    have h2uv : (2 : ℤ) • u = (2 : ℤ) • v := h2.symm
    refine ⟨2 * t + n, ?_⟩
    calc m • u + n • v = (2 * t) • u + n • v := by rw [ht]
      _ = t • ((2 : ℤ) • u) + n • v := by rw [mul_comm 2 t, mul_zsmul]
      _ = t • ((2 : ℤ) • v) + n • v := by rw [h2uv]
      _ = (2 * t) • v + n • v := by rw [mul_comm 2 t, mul_zsmul]
      _ = (2 * t + n) • v := by rw [add_zsmul]
  · rintro ⟨n, rfl⟩
    rw [map_zsmul, polarMap_v_eq_zero, smul_zero]

/-- **Paper A §2, splitting form of the structure theorem.**  Under the two Wall
inputs — `W_pt(2)` is generated by `u = [C₁(1)]`, `v = [C₂(1)]` with `8u = 0`,
`2v = 2u`, and the Gauss-sum phase `c : W_pt(2) → Z/8` satisfies `c u = c v = 1`;
and `W_bil(2)` is generated by `[A₁]` — one has:
* `W_pt(2) ≅ Z/8 ⊕ Z/2` via `u ↦ (1,1)`, `v ↦ (1,0)`, `k = v - u ↦ (0,1)`,
  with `c` the first coordinate;
* `ker F = ⟨v⟩` and `F` takes only the values `0` and `[A₁]`;
* `x ↦ (F x, c x)` is an isomorphism `W_pt(2) ≅ W_bil(2) ⊕ Z/8` with `F` the
  projection onto `W_bil(2)`. -/
theorem splitting_W2
    (hgen : ∀ x : W2, ∃ m n : ℤ, x = m • u + n • v)
    (h8 : (8 : ℤ) • u = 0) (h2 : (2 : ℤ) • v = (2 : ℤ) • u)
    (c : W2 →+ ZMod 8) (hcu : c u = 1) (hcv : c v = 1)
    (hbilgen : ∀ y : WBil2, y = 0 ∨ y = WBil2.mk A1) :
    (∃ e : W2 ≃+ (ZMod 8 × ZMod 2),
      e u = (1, 1) ∧ e v = (1, 0) ∧ e (v - u) = (0, 1) ∧
        (∀ x : W2, c x = (e x).1)) ∧
    (∀ x : W2, polarMap x = 0 ↔ ∃ n : ℤ, x = n • v) ∧
    (∀ x : W2, polarMap x = 0 ∨ polarMap x = WBil2.mk A1) ∧
    (∃ e : W2 ≃+ (WBil2 × ZMod 8),
      (∀ x : W2, (e x).1 = polarMap x) ∧ (∀ x : W2, (e x).2 = c x)) := by
  classical
  have hvne : v ≠ u := v_ne_u
  obtain ⟨e0, heu, hev, hek, hce, hc0⟩ := w_pt_2_structure u v h8 h2 hgen c hcu hcv hvne
  have h8v : (8 : ℤ) • v = 0 := by
    have h1 : (8 : ℤ) • v = (4 : ℤ) • ((2 : ℤ) • v) := by
      rw [← mul_zsmul]; norm_num
    rw [h1, h2]
    have h2' : (4 : ℤ) • ((2 : ℤ) • u) = (8 : ℤ) • u := by
      rw [← mul_zsmul]; norm_num
    rw [h2', h8]
  have hk_eq : v - u = v - u := rfl
  have hpk : polarMap (v - u) = WBil2.mk A1 := by
    rw [← k]
    exact polarMap_k
  refine ⟨⟨e0, heu, hev, ?_, hce⟩, ?_, ?_, ?_⟩
  · exact hek
  · intro x
    exact polarMap_eq_zero_iff hgen h2 x
  · intro x
    by_cases hx : polarMap x = 0
    · exact Or.inl hx
    · right
      obtain ⟨m, n, rfl⟩ := hgen x
      rw [map_add, map_zsmul, map_zsmul, polarMap_u, polarMap_v_eq_zero] at hx ⊢
      simp only [smul_zero, add_zero] at hx ⊢
      exact zsmul_A1_eq_A1_of_ne_zero hx
  · -- the comparison isomorphism `x ↦ (F x, c x)`
    let G : W2 →+ (WBil2 × ZMod 8) :=
      { toFun := fun x => (polarMap x, c x)
        map_zero' := by simp
        map_add' := fun x y => by simp [map_add] }
    have hcvu : c (v - u) = 0 := by rw [map_sub, hcv, hcu, sub_self]
    have hG_surj : Function.Surjective G := by
      intro y
      obtain ⟨y1, y2⟩ := y
      rcases hbilgen y1 with h0 | h1
      · refine ⟨((y2.val : ℕ) : ℤ) • v, ?_⟩
        change (polarMap (((y2.val : ℕ) : ℤ) • v), c (((y2.val : ℕ) : ℤ) • v)) = (y1, y2)
        have hp : polarMap (((y2.val : ℕ) : ℤ) • v) = 0 := by
          rw [map_zsmul, polarMap_v_eq_zero, smul_zero]
        have hc : c (((y2.val : ℕ) : ℤ) • v) = y2 := by
          rw [map_zsmul, hcv]
          have h1' : (((y2.val : ℕ) : ℤ) • (1 : ZMod 8)) = y2 := by
            rw [zsmul_eq_mul, mul_one]
            push_cast
            exact ZMod.natCast_zmod_val y2
          exact h1'
        rw [hp, hc, h0]
      · refine ⟨((y2.val : ℕ) : ℤ) • v + (v - u), ?_⟩
        change (polarMap (((y2.val : ℕ) : ℤ) • v + (v - u)),
          c (((y2.val : ℕ) : ℤ) • v + (v - u))) = (y1, y2)
        have hp : polarMap (((y2.val : ℕ) : ℤ) • v + (v - u)) = WBil2.mk A1 := by
          rw [map_add, map_zsmul, polarMap_v_eq_zero, smul_zero, zero_add, hpk]
        have hc : c (((y2.val : ℕ) : ℤ) • v + (v - u)) = y2 := by
          rw [map_add, map_zsmul, hcv, hcvu, add_zero]
          have h1' : (((y2.val : ℕ) : ℤ) • (1 : ZMod 8)) = y2 := by
            rw [zsmul_eq_mul, mul_one]
            push_cast
            exact ZMod.natCast_zmod_val y2
          exact h1'
        rw [hp, hc, h1]
    have hG_inj : Function.Injective G := by
      intro x x' hxx
      have hp : polarMap x = polarMap x' := congrArg Prod.fst hxx
      have hc' : c x = c x' := congrArg Prod.snd hxx
      have hpz : polarMap (x - x') = 0 := by rw [map_sub, hp, sub_self]
      have hcz : c (x - x') = 0 := by rw [map_sub, hc', sub_self]
      obtain ⟨n, hn⟩ := (polarMap_eq_zero_iff hgen h2 (x - x')).mp hpz
      have hcn : c (n • v) = 0 := by rw [← hn]; exact hcz
      rw [map_zsmul, hcv, zsmul_eq_mul, mul_one] at hcn
      have hndvd : (8 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcn
      obtain ⟨t, ht⟩ := hndvd
      rw [ht, mul_comm, mul_zsmul, h8v, smul_zero] at hn
      exact sub_eq_zero.mp hn
    exact ⟨AddEquiv.ofBijective G ⟨hG_inj, hG_surj⟩, fun x => rfl, fun x => rfl⟩

end PaperA

open PaperA

#print axioms PaperA.card_eq_sq_of_lagrangian
#print axioms PaperA.card_eq_sq_of_bilLagrangian
#print axioms PaperA.v_ne_u
#print axioms PaperA.polarMap_u
#print axioms PaperA.polarMap_v_eq_zero
#print axioms PaperA.polarMap_k
#print axioms PaperA.WBil2_mk_A1_ne_zero
#print axioms PaperA.presentation_universal
#print axioms PaperA.w_pt_2_structure
#print axioms PaperA.polarMap_eq_zero_iff
#print axioms PaperA.splitting_W2
