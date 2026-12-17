/-
  Paper B, §8 (exact section counts and conjugacy), Proposition 8.1(1)–(2):
  group-theoretic section counts for the models `S_m × C_2` (the `A_{m-1}` case)
  and `B_n = SignedPerm n` (the `D_n` case).

  Formalised:
  * `invCount m` (involutions of `S_m`), `invCount_eq_sum`: the formula
    `∑_t m! / (2^t t! (m-2t)!)`, and the values `m = 2,3,4,12` (`prop_8_1_An_values`);
  * for `O(A_{m-1}) = S_m × C_2` with `N = S_m` (`projC2`), the sections of
    `projC2` are the pairs `(w, -1)` with `w` an involution: `card_sections_prodC2`
    (the group-theoretic form of Prop. 8.1(1));
  * the signed-permutation model `SignedPerm n` for `O(D_n) = B_n`: the count of
    "odd" signed-permutation involutions `oddInvCount n`, its closed sum
    `oddInvCount_eq_sum` / `oddInvCount_eq_sum_paper`, and the values
    `oddInvCount 6 = 632`, `7 = 3256`, `8 = 15360` (`prop_8_1_Dn_values`).

  Not formalised here: the identification of `O(A_n)`, `O(D_n)` with these models
  (i.e. the actual isometry groups of the root lattices), and the remaining items
  of Proposition 8.1.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaperB

open Equiv Finset

/-- Number of involutions in the symmetric group `S_n = Perm (Fin n)`. -/
noncomputable def invCount (n : ℕ) : ℕ :=
  Fintype.card {σ : Perm (Fin n) // σ ^ 2 = 1}

lemma invCount_eq_finset (n : ℕ) :
    invCount n = #({σ : Perm (Fin n) | σ ^ 2 = 1} : Finset (Perm (Fin n))) := by
  rw [invCount, Fintype.card_subtype]

/-- The cycle type of an involution is a power of `2`. -/
lemma cycleType_involution {n : ℕ} {σ : Perm (Fin n)} (hσ : σ ^ 2 = 1) :
    σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
  Equiv.Perm.cycleType_of_pow_prime_eq_one hσ

lemma involution_of_cycleType {n : ℕ} {σ : Perm (Fin n)} {t : ℕ}
    (h : σ.cycleType = Multiset.replicate t 2) : σ ^ 2 = 1 := by
  rw [Equiv.Perm.pow_prime_eq_one_iff]
  intro c hc
  rw [h] at hc
  exact Multiset.eq_of_mem_replicate hc

/-- The number of involutions in `S_n` with exactly `t` transpositions. -/
lemma card_involutions_cycleType (n t : ℕ) :
    #({σ : Perm (Fin n) | σ.cycleType = Multiset.replicate t 2} : Finset (Perm (Fin n)))
      = if 2 * t ≤ n then n.factorial / (2 ^ t * t.factorial * (n - 2 * t).factorial) else 0 := by
  classical
  rw [Equiv.Perm.card_of_cycleType]
  have hsum : (Multiset.replicate t 2 : Multiset ℕ).sum = 2 * t := by
    simp [Multiset.sum_replicate, mul_comm]
  have hprod : (Multiset.replicate t 2 : Multiset ℕ).prod = 2 ^ t := by
    simp [Multiset.prod_replicate]
  have hmem : ∀ a ∈ (Multiset.replicate t 2 : Multiset ℕ), 2 ≤ a := by
    intro a ha
    have := Multiset.eq_of_mem_replicate ha
    omega
  have hcount : (∏ a ∈ (Multiset.replicate t 2 : Multiset ℕ).toFinset,
      Nat.factorial ((Multiset.replicate t 2 : Multiset ℕ).count a)) = t.factorial := by
    by_cases ht : t = 0
    · subst ht; simp
    · have htof : (Multiset.replicate t 2 : Multiset ℕ).toFinset = {2} := by
        ext a
        simp only [Multiset.mem_toFinset, Finset.mem_singleton, Multiset.mem_replicate]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; exact ⟨ht, h⟩
      rw [htof]
      simp [Multiset.count_replicate_self]
  rw [hsum, hprod, hcount]
  simp only [Fintype.card_fin]
  by_cases h : 2 * t ≤ n
  · rw [if_pos ⟨h, hmem⟩, if_pos h]
    congr 1
    ring
  · rw [if_neg (fun hh => h hh.1), if_neg h]

/-- **Image of the cycle-type map.** The number of distinct cycle types of involutions is
`⌊n/2⌋+1`, equivalently (via `Equiv.Perm.isConj_iff_cycleType_eq`) the number of conjugacy
classes of involutions in `S_n`. -/
theorem card_inv_cycleType_image (n : ℕ) :
    ((Finset.univ : Finset {σ : Perm (Fin n) // σ ^ 2 = 1}).image
      (fun σ => σ.1.cycleType)).card = n / 2 + 1 := by
  classical
  have himg : ((Finset.univ : Finset {σ : Perm (Fin n) // σ ^ 2 = 1}).image
      (fun σ => σ.1.cycleType))
      = (Finset.range (n / 2 + 1)).image (fun t => Multiset.replicate t 2) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_range, true_and, Subtype.exists,
      exists_and_left, exists_prop]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ.cycleType.card, ?_, (cycleType_involution hσ).symm⟩
      have := σ.sum_cycleType_le
      rw [cycleType_involution hσ, Multiset.sum_replicate] at this
      simp only [smul_eq_mul, Fintype.card_fin] at this
      omega
    · rintro ⟨t, ht, rfl⟩
      have h2t : 2 * t ≤ n := by omega
      have hne : ∃ σ : Perm (Fin n), σ.cycleType = Multiset.replicate t 2 := by
        have hcond : ((Multiset.replicate t 2 : Multiset ℕ).sum ≤ Fintype.card (Fin n) ∧
            ∀ a ∈ (Multiset.replicate t 2 : Multiset ℕ), 2 ≤ a) := by
          refine ⟨?_, ?_⟩
          · simp [Multiset.sum_replicate]; omega
          · intro a ha
            have := Multiset.eq_of_mem_replicate ha
            omega
        exact (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).mpr hcond
      obtain ⟨σ, hσ⟩ := hne
      exact ⟨σ, involution_of_cycleType hσ, hσ⟩
  rw [himg]
  have hinj : Function.Injective (fun t : ℕ => (Multiset.replicate t 2 : Multiset ℕ)) := by
    intro a b hab
    have := congrArg Multiset.card hab
    simpa using this
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- **Proposition 8.1(1)**: the number of involutions in `S_n`. -/
theorem invCount_eq_sum (n : ℕ) :
    invCount n = ∑ t ∈ Finset.range (n / 2 + 1),
      n.factorial / (2 ^ t * t.factorial * (n - 2 * t).factorial) := by
  classical
  rw [invCount_eq_finset]
  have hfiber : ∀ σ ∈ ({σ : Perm (Fin n) | σ ^ 2 = 1} : Finset (Perm (Fin n))),
      σ.cycleType.card ∈ Finset.range (n / 2 + 1) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hsum := σ.sum_cycleType_le
    rw [cycleType_involution hσ, Multiset.sum_replicate] at hsum
    simp only [smul_eq_mul, Fintype.card_fin] at hsum
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hfiber]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hfib : ({σ : Perm (Fin n) | σ ^ 2 = 1} : Finset (Perm (Fin n))).filter
      (fun σ => σ.cycleType.card = t)
      = ({σ : Perm (Fin n) | σ.cycleType = Multiset.replicate t 2} : Finset (Perm (Fin n))) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hσ, ht⟩
      rw [cycleType_involution hσ, ht]
    · intro h
      exact ⟨involution_of_cycleType h, by rw [h]; simp⟩
  rw [hfib, card_involutions_cycleType]
  have h2t : 2 * t ≤ n := by
    simp only [Finset.mem_range] at ht
    omega
  rw [if_pos h2t]

/-- Numerical values of Proposition 8.1(1): `A_n` has `#(involutions of S_{n+1})` sections. -/
theorem prop_8_1_An_values :
    invCount 3 = 4 ∧ invCount 4 = 10 ∧ invCount 5 = 26 ∧ invCount 13 = 568504 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [invCount_eq_sum]; norm_num [Finset.sum_range_succ])

end PaperB


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaperB

open Equiv Finset

section SignFibres

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Sol (σ : Perm X) := {a : X → ℤˣ // ∀ i, a (σ i) = a i}

abbrev OddSol (σ : Perm X) :=
  {a : X → ℤˣ // (∀ i, a (σ i) = a i) ∧ (∏ i, a i) = -1}

lemma units_sq (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma sq_apply' {σ : Perm X} (hσ : σ * σ = 1) (x : X) : σ (σ x) = x := by
  simpa [Equiv.Perm.mul_apply] using congr_fun (congr_arg DFunLike.coe hσ) x

lemma ne_iff_of_fixes' {σ : Perm X} (hσ : σ * σ = 1) {x : X} (hx : σ x = x) (y : X) :
    (σ y ≠ x) ↔ (y ≠ x) := by
  constructor
  · intro h hy; exact h (by rw [hy, hx])
  · intro hy h
    have := sq_apply' hσ y
    rw [h, hx] at this
    exact hy this.symm

lemma ne_ne_iff_of_moves' {σ : Perm X} (hσ : σ * σ = 1) {x y : X} (hxy : σ x = y) (z : X) :
    (σ z ≠ x ∧ σ z ≠ y) ↔ (z ≠ x ∧ z ≠ y) := by
  have hyx : σ y = x := by rw [← hxy, sq_apply' hσ]
  constructor
  · intro h; exact ⟨fun hx => h.2 (by rw [hx, hxy]), fun hz => h.1 (by rw [hz, hyx])⟩
  · intro h
    exact ⟨fun hx => h.2 (by rw [← sq_apply' hσ z, hx, hxy]),
      fun hy => h.1 (by rw [← sq_apply' hσ z, hy, hyx])⟩

lemma subtypePerm_sq_one' {p : X → Prop} (f : Perm X) (h : ∀ x, p (f x) ↔ p x)
    (hf : f * f = 1) : f.subtypePerm h * f.subtypePerm h = 1 := by
  rw [Equiv.Perm.subtypePerm_mul]
  simp only [hf]
  exact Equiv.Perm.subtypePerm_one p _

lemma mem_erase_erase {z x y : X} :
    z ∈ (Finset.univ.erase x).erase y ↔ z ≠ x ∧ z ≠ y := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

lemma prod_eq_mul_prod_compl {x : X} (a : X → ℤˣ) :
    (∏ y : X, a y) = a x * ∏ y : {y : X // y ≠ x}, a y.1 := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ x)]
  congr 1
  refine Finset.prod_bij (fun y hy => (⟨y, by
    rw [Finset.mem_erase] at hy
    exact hy.1⟩ : {y : X // y ≠ x})) ?_ ?_ ?_ ?_
  · intro y hy; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ h; exact congrArg Subtype.val h
  · intro y hy
    exact ⟨y.1, by rw [Finset.mem_erase]; exact ⟨y.2, Finset.mem_univ _⟩, by simp⟩
  · intro y hy; rfl

lemma prod_eq_mul_mul_prod_compl {x y : X} (hxy : y ≠ x) (a : X → ℤˣ) :
    (∏ z : X, a z) = a x * a y * ∏ z : {z : X // z ≠ x ∧ z ≠ y}, a z.1 := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ x)]
  have hy : y ∈ Finset.univ.erase x := by simp [hxy]
  rw [← Finset.mul_prod_erase (Finset.univ.erase x) a hy]
  rw [mul_assoc (a x) (a y), mul_left_cancel_iff, mul_left_cancel_iff]
  refine Finset.prod_bij (fun z hz => (⟨z, mem_erase_erase.mp hz⟩ : {z : X // z ≠ x ∧ z ≠ y})) ?_ ?_ ?_ ?_
  · intro z hz; exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ h; exact congrArg Subtype.val h
  · intro z hz
    exact ⟨z.1, mem_erase_erase.mpr z.2, by simp⟩
  · intro z hz; rfl

/-- A fixed point gives a free sign and leaves the remaining sign vector. -/
noncomputable def solFixedEquiv {σ : Perm X} (hσ : σ * σ = 1) {x : X} (hx : σ x = x) :
    Sol σ ≃ ℤˣ × Sol (σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)) where
  toFun a := ⟨a.1 x, ⟨fun y => a.1 y.1, fun y => by
    simpa [Equiv.Perm.subtypePerm_apply] using a.2 y.1⟩⟩
  invFun p := ⟨fun y => if hy : y = x then p.1 else p.2.1 ⟨y, hy⟩, by
    intro y
    by_cases hy : y = x
    · simp [hy, hx]
    · have hy' : σ y ≠ x := (ne_iff_of_fixes' hσ hx y).mpr hy
      simp only [dif_neg hy', dif_neg hy]
      exact p.2.2 ⟨y, hy⟩⟩
  left_inv := by
    intro a
    apply Subtype.ext
    funext y
    by_cases hy : y = x <;> simp [hy]
  right_inv := by
    intro p
    obtain ⟨c, a'⟩ := p
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext y
      simp [y.2]

/-- In the fixed-point case, odd-product sign vectors correspond to unrestricted sign
vectors on the complement. -/
noncomputable def oddSolFixedEquiv {σ : Perm X} (hσ : σ * σ = 1) {x : X} (hx : σ x = x) :
    OddSol σ ≃ Sol (σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)) where
  toFun a := ⟨fun y => a.1 y.1, fun y => by
    simpa [Equiv.Perm.subtypePerm_apply] using a.2.1 y.1⟩
  invFun a' :=
    let P : ℤˣ := ∏ z : {z : X // z ≠ x}, a'.1 z
    ⟨fun y => if hy : y = x then (-1 * P⁻¹) else a'.1 ⟨y, hy⟩, by
      constructor
      · intro y
        by_cases hy : y = x
        · simp [hy, hx]
        · have hy' : σ y ≠ x := (ne_iff_of_fixes' hσ hx y).mpr hy
          simp only [dif_neg hy', dif_neg hy]
          exact a'.2 ⟨y, hy⟩
      · have hsplit := prod_eq_mul_prod_compl (x := x)
            (fun y => if hy : y = x then (-1 * P⁻¹) else a'.1 ⟨y, hy⟩)
        rw [hsplit]
        have hP : (∏ y : {y : X // y ≠ x},
            (if hy : y.1 = x then (-1 * P⁻¹) else a'.1 ⟨y.1, hy⟩)) = P := by
          refine Finset.prod_congr rfl fun y _ => ?_
          rw [dif_neg y.2]
        rw [hP, dif_pos rfl]
        rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  left_inv := by
    intro a
    apply Subtype.ext
    funext y
    by_cases hy : y = x
    · rw [hy]
      simp only [dif_pos rfl]
      have ha : a.1 x * (∏ z : {z : X // z ≠ x}, a.1 z.1) = -1 := by
        rw [← prod_eq_mul_prod_compl (x := x) a.1]
        exact a.2.2
      show -1 * (∏ z : {z : X // z ≠ x}, a.1 z.1)⁻¹ = a.1 x
      calc -1 * (∏ z : {z : X // z ≠ x}, a.1 z.1)⁻¹
          = (a.1 x * (∏ z : {z : X // z ≠ x}, a.1 z.1)) * (∏ z : {z : X // z ≠ x}, a.1 z.1)⁻¹ := by
              rw [ha]
        _ = a.1 x := by rw [mul_assoc, mul_inv_cancel, mul_one]
    · simp [hy]
  right_inv := by
    intro a'
    apply Subtype.ext
    funext y
    simp [y.2]

/-- Moving `x` to `y` gives two free signs (one for the pair) and leaves the complement. -/
noncomputable def solMoveEquiv {σ : Perm X} (hσ : σ * σ = 1) {x y : X} (hxy : σ x = y)
    (hne : y ≠ x) :
    Sol σ ≃ ℤˣ × Sol (σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y)
      (ne_ne_iff_of_moves' hσ hxy)) where
  toFun a := ⟨a.1 x, ⟨fun z => a.1 z.1, fun z => by
    simpa [Equiv.Perm.subtypePerm_apply] using a.2 z.1⟩⟩
  invFun p := ⟨fun z => if hz : z = x then p.1 else if hz2 : z = y then p.1
      else p.2.1 ⟨z, hz, hz2⟩, by
    intro z
    have hyx : σ y = x := by rw [← hxy, sq_apply' hσ]
    by_cases hzx : z = x
    · rw [hzx]
      simp [hxy, hne]
    · by_cases hzy : z = y
      · rw [hzy]
        simp [hyx, hzx]
      · have hmem : σ z ≠ x ∧ σ z ≠ y := (ne_ne_iff_of_moves' hσ hxy z).mpr ⟨hzx, hzy⟩
        simp only [dif_neg hzx, dif_neg hzy, dif_neg hmem.1, dif_neg hmem.2]
        exact p.2.2 ⟨z, hzx, hzy⟩⟩
  left_inv := by
    intro a
    apply Subtype.ext
    funext z
    dsimp only
    by_cases hzx : z = x
    · simp [hzx]
    · by_cases hzy : z = y
      · simp only [dif_neg hzx, dif_pos hzy]
        rw [hzy, ← hxy]
        exact (a.2 x).symm
      · simp [hzx, hzy]
  right_inv := by
    intro p
    obtain ⟨c, a'⟩ := p
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext z
      dsimp only
      simp [z.2.1, z.2.2]

/-- Moving `x` to `y`: odd-product sign vectors correspond to `ℤˣ × OddSol` on the
complement. -/
noncomputable def oddSolMoveEquiv {σ : Perm X} (hσ : σ * σ = 1) {x y : X} (hxy : σ x = y)
    (hne : y ≠ x) :
    OddSol σ ≃ ℤˣ × OddSol (σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y)
      (ne_ne_iff_of_moves' hσ hxy)) where
  toFun a := ⟨a.1 x, ⟨fun z => a.1 z.1, ⟨fun z => by
    simpa [Equiv.Perm.subtypePerm_apply] using a.2.1 z.1, by
      have hsplit := prod_eq_mul_mul_prod_compl (x := x) (y := y) hne a.1
      have hpair : a.1 x * a.1 y = 1 := by
        have hxy' : a.1 x = a.1 y := by
          rw [← hxy]; exact (a.2.1 x).symm
        rw [hxy']
        exact units_sq _
      have := a.2.2
      rw [hsplit, hpair, one_mul] at this
      exact this⟩⟩⟩
  invFun p :=
    ⟨fun z => if hz : z = x then p.1 else if hz2 : z = y then p.1
        else p.2.1 ⟨z, hz, hz2⟩, by
      constructor
      · intro z
        have hyx : σ y = x := by rw [← hxy, sq_apply' hσ]
        by_cases hzx : z = x
        · rw [hzx]
          simp [hxy, hne]
        · by_cases hzy : z = y
          · rw [hzy]
            simp [hyx, hzx]
          · have hmem : σ z ≠ x ∧ σ z ≠ y := (ne_ne_iff_of_moves' hσ hxy z).mpr ⟨hzx, hzy⟩
            simp only [dif_neg hzx, dif_neg hzy, dif_neg hmem.1, dif_neg hmem.2]
            exact p.2.2.1 ⟨z, hzx, hzy⟩
      · have hsplit := prod_eq_mul_mul_prod_compl (x := x) (y := y) hne
            (fun z => if hz : z = x then p.1 else if hz2 : z = y then p.1
              else p.2.1 ⟨z, hz, hz2⟩)
        rw [hsplit]
        have hx : (if hz : x = x then p.1 else if hz2 : x = y then p.1
            else p.2.1 ⟨x, hz, hz2⟩) = p.1 := by simp
        have hy : (if hz : y = x then p.1 else if hz2 : y = y then p.1
            else p.2.1 ⟨y, hz, hz2⟩) = p.1 := by simp [hne]
        have hP : (∏ z : {z : X // z ≠ x ∧ z ≠ y},
            (if hz : z.1 = x then p.1 else if hz2 : z.1 = y then p.1
              else p.2.1 ⟨z.1, hz, hz2⟩)) = ∏ z : {z : X // z ≠ x ∧ z ≠ y}, p.2.1 z := by
          refine Finset.prod_congr rfl fun z _ => ?_
          rw [dif_neg z.2.1, dif_neg z.2.2]
        rw [hx, hy, hP, units_sq, one_mul]
        exact p.2.2.2⟩
  left_inv := by
    intro a
    apply Subtype.ext
    funext z
    dsimp only
    by_cases hzx : z = x
    · simp [hzx]
    · by_cases hzy : z = y
      · simp only [dif_neg hzx, dif_pos hzy]
        rw [hzy, ← hxy]
        exact (a.2.1 x).symm
      · simp [hzx, hzy]
  right_inv := by
    intro p
    obtain ⟨c, a'⟩ := p
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext z
      dsimp only
      simp [z.2.1, z.2.2]

end SignFibres

end PaperB

namespace PaperB

open Equiv Finset

section CardCounts

lemma card_units_int : Fintype.card ℤˣ = 2 := by
  have h : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [← Finset.card_univ, h]
  decide

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma card_subtype_ne (x : X) : Fintype.card {y : X // y ≠ x} = Fintype.card X - 1 := by
  rw [Fintype.card_subtype_compl (p := fun y : X => y = x)]
  rw [Fintype.card_subtype_eq x]

lemma card_subtype_ne_ne {x y : X} (hxy : y ≠ x) :
    Fintype.card {z : X // z ≠ x ∧ z ≠ y} = Fintype.card X - 2 := by
  have e : {z : X // z ≠ x ∧ z ≠ y} ≃ {z : {z : X // z ≠ x} // z ≠ ⟨y, hxy⟩} :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
      invFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  rw [Fintype.card_congr e, card_subtype_ne (x := (⟨y, hxy⟩ : {z : X // z ≠ x}))]
  rw [card_subtype_ne x]
  omega

lemma card_support_subtypePerm_fix {σ : Perm X} (hσ : σ * σ = 1) {x : X} (hx : σ x = x) :
    #(σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)).support = #σ.support := by
  classical
  refine Finset.card_bij
    (s := (σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)).support)
    (t := σ.support) (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [Equiv.Perm.mem_support] at hy ⊢
    intro he
    exact hy (Subtype.ext he)
  · intro y₁ _ y₂ _ h; exact Subtype.ext h
  · intro z hz
    simp only [Equiv.Perm.mem_support] at hz
    have hzx : z ≠ x := by rintro rfl; exact hz hx
    refine ⟨⟨z, hzx⟩, ?_, rfl⟩
    rw [Equiv.Perm.mem_support]
    simpa using hz

lemma mem_support_subtypePerm_iff {σ : Perm X} {p : X → Prop} [Fintype {y : X // p y}]
    (h : ∀ x, p (σ x) ↔ p x) (y : {y : X // p y}) :
    y ∈ (σ.subtypePerm h).support ↔ σ y.1 ≠ y.1 := by
  rw [Equiv.Perm.mem_support, Equiv.Perm.subtypePerm_apply]
  constructor
  · intro h' he; exact h' (Subtype.ext he)
  · intro h' he; exact h' (congrArg Subtype.val he)

lemma card_support_subtypePerm_move {σ : Perm X} (hσ : σ * σ = 1) {x y : X} (hxy : σ x = y)
    (hne : y ≠ x) :
    #(σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y) (ne_ne_iff_of_moves' hσ hxy)).support
      = #σ.support - 2 := by
  classical
  have hyx : σ y = x := by rw [← hxy, sq_apply' hσ]
  have hxsupp : x ∈ σ.support := by
    simp only [Equiv.Perm.mem_support]; rw [hxy]; exact hne
  have hysupp : y ∈ σ.support := by
    simp only [Equiv.Perm.mem_support]; rw [hyx]; exact hne.symm
  have hy' : y ∈ σ.support.erase x := Finset.mem_erase.mpr ⟨hne, hysupp⟩
  have hcard : #((σ.support.erase x).erase y) = #σ.support - 2 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxsupp]; omega
  rw [← hcard]
  refine Finset.card_bij
    (s := (σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y) (ne_ne_iff_of_moves' hσ hxy)).support)
    (t := (σ.support.erase x).erase y) (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    rw [mem_support_subtypePerm_iff] at hz
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨z.2.2, z.2.1, by simpa [Equiv.Perm.mem_support] using hz⟩
  · intro z₁ _ z₂ _ h; exact Subtype.ext h
  · intro w hw
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    obtain ⟨hwy, hwx, hwsupp⟩ := hw
    refine ⟨⟨w, hwx, hwy⟩, ?_, rfl⟩
    rw [mem_support_subtypePerm_iff]
    simpa [Equiv.Perm.mem_support] using hwsupp

/-- Cardinalities of the sign fibres: `Sol` and `OddSol`. -/
theorem card_sol_oddSol_aux (n : ℕ) :
    ∀ (X : Type*) [Fintype X] [DecidableEq X], Fintype.card X = n →
      ∀ (σ : Perm X), σ * σ = 1 →
        Fintype.card (Sol σ) = 2 ^ (n - #σ.support / 2) ∧
        Fintype.card (OddSol σ) =
          (if #σ.support = n then 0 else 2 ^ (n - #σ.support / 2 - 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ _ hX σ hσ
    by_cases hn0 : n = 0
    · subst hn0
      haveI : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
      have hsupp : #σ.support = 0 := by
        have : σ.support = ∅ := by ext z; exact isEmptyElim z
        rw [this]; rfl
      constructor
      · haveI : Unique (Sol σ) :=
          { default := ⟨fun x => isEmptyElim x, fun i => isEmptyElim i⟩
            uniq := fun a => Subtype.ext (funext fun x => isEmptyElim x) }
        rw [Fintype.card_unique, hsupp]; simp
      · haveI : IsEmpty (OddSol σ) := ⟨fun a => by
          have h := a.2.2
          simp at h⟩
        rw [Fintype.card_eq_zero, hsupp]
        simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hXpos : 0 < Fintype.card X := by omega
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp hXpos
      by_cases hx : σ x = x
      · -- fixed point
        let X' := {y : X // y ≠ x}
        let σ' : Perm X' := σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)
        have hσ' : σ' * σ' = 1 := subtypePerm_sq_one' σ _ hσ
        have hX' : Fintype.card X' = n - 1 := by
          show Fintype.card {y : X // y ≠ x} = n - 1
          rw [card_subtype_ne x, hX]
        have hsupp' : #σ'.support = #σ.support := card_support_subtypePerm_fix hσ hx
        have ih' := ih (n - 1) (by omega) X' hX' σ' hσ'
        have hcard1 : Fintype.card (Sol σ) = 2 * Fintype.card (Sol σ') := by
          rw [Fintype.card_congr (solFixedEquiv hσ hx), Fintype.card_prod, card_units_int]
        have hcard2 : Fintype.card (OddSol σ) = Fintype.card (Sol σ') :=
          Fintype.card_congr (oddSolFixedEquiv hσ hx)
        have hsle : #σ.support ≤ n - 1 := by
          -- support excludes x
          have : σ.support ⊆ Finset.univ.erase x := by
            intro z hz
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            rintro rfl
            rw [Equiv.Perm.mem_support] at hz
            exact hz hx
          calc #σ.support ≤ #(Finset.univ.erase x : Finset X) := Finset.card_le_card this
            _ = Fintype.card X - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            _ = n - 1 := by rw [hX]
        constructor
        · rw [hcard1, ih'.1, hsupp']
          have h1 : n - #σ.support / 2 = (n - 1 - #σ.support / 2) + 1 := by omega
          rw [h1, pow_succ']
        · rw [hcard2, ih'.1, hsupp']
          have hsn : #σ.support ≠ n := by omega
          rw [if_neg hsn]
          congr 1
          omega
      · -- moved point
        let y := σ x
        have hxy : σ x = y := rfl
        have hne : y ≠ x := hx
        let X'' := {z : X // z ≠ x ∧ z ≠ y}
        let σ'' : Perm X'' := σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y) (ne_ne_iff_of_moves' hσ hxy)
        have hσ'' : σ'' * σ'' = 1 := subtypePerm_sq_one' σ _ hσ
        have hX'' : Fintype.card X'' = n - 2 := by
          show Fintype.card {z : X // z ≠ x ∧ z ≠ y} = n - 2
          rw [card_subtype_ne_ne hne, hX]
        have hsupp'' : #σ''.support = #σ.support - 2 := card_support_subtypePerm_move hσ hxy hne
        have ih'' := ih (n - 2) (by omega) X'' hX'' σ'' hσ''
        have hcard1 : Fintype.card (Sol σ) = 2 * Fintype.card (Sol σ'') := by
          rw [Fintype.card_congr (solMoveEquiv hσ hxy hne), Fintype.card_prod, card_units_int]
        have hcard2 : Fintype.card (OddSol σ) = 2 * Fintype.card (OddSol σ'') := by
          rw [Fintype.card_congr (oddSolMoveEquiv hσ hxy hne), Fintype.card_prod, card_units_int]
        have hyx : σ y = x := by rw [← hxy, sq_apply' hσ]
        have hs2 : 2 ≤ #σ.support := by
          have : ({x, y} : Finset X) ⊆ σ.support := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simp only [Equiv.Perm.mem_support]; rw [hxy]; exact hne
            · simp only [Equiv.Perm.mem_support]; rw [hyx]; exact hne.symm
          have h2 : ({x, y} : Finset X).card = 2 :=
            Finset.card_pair_eq_two_iff.mpr (Ne.symm hne)
          calc 2 = ({x, y} : Finset X).card := h2.symm
            _ ≤ #σ.support := Finset.card_le_card this
        have heven : 2 ∣ #σ.support := Equiv.Perm.two_dvd_card_support hσ
        have hsle : #σ.support ≤ n := by
          calc #σ.support ≤ Fintype.card X := Finset.card_le_univ _
            _ = n := hX
        have hdiv : (#σ.support - 2) / 2 = #σ.support / 2 - 1 := by
          obtain ⟨k, hk⟩ := heven
          omega
        constructor
        · rw [hcard1, ih''.1, hsupp'', hdiv]
          have hexp : n - #σ.support / 2 = (n - 2 - (#σ.support / 2 - 1)) + 1 := by omega
          rw [hexp, pow_succ']
        · rw [hcard2, ih''.2, hsupp'', hdiv]
          by_cases hsn : #σ.support = n
          · rw [if_pos hsn, if_pos (by omega), mul_zero]
          · rw [if_neg hsn, if_neg (by omega)]
            have hexp : n - #σ.support / 2 - 1 = (n - 2 - (#σ.support / 2 - 1) - 1) + 1 := by omega
            rw [hexp, pow_succ']

end CardCounts

end PaperB

namespace PaperB

open Equiv Finset

section SignedPerm

/-- The action of `S_n` on sign vectors by permuting coordinates. -/
def signAction (n : ℕ) : Perm (Fin n) →* MulAut (Fin n → ℤˣ) where
  toFun σ :=
    { toFun := fun v i => v (σ.symm i)
      invFun := fun v i => v (σ i)
      left_inv := by intro v; ext i; simp
      right_inv := by intro v; ext i; simp
      map_mul' := by intro v w; ext i; simp }
  map_one' := by ext v i; rfl
  map_mul' := by intro σ τ; ext v i; rfl

/-- The hyperoctahedral group `B_n` of signed permutations. -/
abbrev SignedPerm (n : ℕ) := (Fin n → ℤˣ) ⋊[signAction n] Perm (Fin n)

def signedPermEquivProd (n : ℕ) : SignedPerm n ≃ (Fin n → ℤˣ) × Perm (Fin n) where
  toFun g := (g.left, g.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := rfl

instance (n : ℕ) : Fintype (SignedPerm n) :=
  Fintype.ofEquiv ((Fin n → ℤˣ) × Perm (Fin n)) (signedPermEquivProd n).symm

lemma signedPerm_ext_iff {n : ℕ} {g h : SignedPerm n} :
    g = h ↔ g.left = h.left ∧ g.right = h.right := by
  constructor
  · intro e; subst e; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact SemidirectProduct.ext h1 h2

lemma signedPerm_mul_self_eq_one_iff {n : ℕ} (g : SignedPerm n) :
    g * g = 1 ↔ g.right * g.right = 1 ∧ ∀ i, g.left i * g.left (g.right.symm i) = 1 := by
  rw [signedPerm_ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun i => ?_⟩
    have := congr_fun h1 i
    simpa [signAction] using this
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    funext i
    simpa [signAction] using h1 i

/-- Number of odd-signed involutions in `B_n`. -/
noncomputable def oddInvCount (n : ℕ) : ℕ :=
  Fintype.card {g : SignedPerm n // g * g = 1 ∧ (∏ i, g.left i) = -1}

lemma units_mul_eq_one_iff_eq (u v : ℤˣ) : u * v = 1 ↔ v = u := by
  constructor
  · intro h
    calc v = (u * u) * v := by rw [units_sq, one_mul]
      _ = u * (u * v) := by rw [mul_assoc]
      _ = u := by rw [h, mul_one]
  · intro h; rw [h]; exact units_sq u

/-- Odd-signed involutions of `B_n` fibre over involutions of `S_n` with `OddSol` fibres. -/
noncomputable def oddInvEquivSigma (n : ℕ) :
    {g : SignedPerm n // g * g = 1 ∧ (∏ i, g.left i) = -1}
      ≃ Σ σ : {σ : Perm (Fin n) // σ ^ 2 = 1}, OddSol σ.1 where
  toFun g := by
    refine ⟨⟨g.1.right, ?_⟩, ⟨g.1.left, ?_, g.2.2⟩⟩
    · have h := (signedPerm_mul_self_eq_one_iff g.1).mp g.2.1
      simpa [pow_two] using h.1
    · intro i
      have h := (signedPerm_mul_self_eq_one_iff g.1).mp g.2.1
      have h2 : g.1.right.symm = g.1.right := inv_eq_of_mul_eq_one_right h.1
      have hi := h.2 i
      rw [h2] at hi
      exact (units_mul_eq_one_iff_eq _ _).mp hi
  invFun p := by
    obtain ⟨σ, a⟩ := p
    refine ⟨⟨a.1, σ.1⟩, ?_, a.2.2⟩
    rw [signedPerm_mul_self_eq_one_iff]
    refine ⟨by simpa [pow_two] using σ.2, fun i => ?_⟩
    have hinv : σ.1.symm = σ.1 := by
      have h2 := σ.2
      rw [pow_two] at h2
      exact inv_eq_of_mul_eq_one_right h2
    rw [hinv]
    rw [units_mul_eq_one_iff_eq]
    exact a.2.1 i
  left_inv := by
    intro g
    apply Subtype.ext
    ext <;> rfl
  right_inv := by
    intro p
    obtain ⟨σ, a⟩ := p
    rfl

lemma card_oddInv_eq_sum_aux (n : ℕ) :
    oddInvCount n = ∑ σ : {σ : Perm (Fin n) // σ ^ 2 = 1}, Fintype.card (OddSol σ.1) := by
  rw [oddInvCount, Fintype.card_congr (oddInvEquivSigma n), Fintype.card_sigma]

/-- For an involution, the support has cardinality twice the number of transpositions. -/
lemma support_eq_two_mul_cycleType_card {n : ℕ} {σ : Perm (Fin n)} (hσ : σ ^ 2 = 1) :
    #σ.support = 2 * σ.cycleType.card := by
  rw [← σ.sum_cycleType, Equiv.Perm.cycleType_of_pow_prime_eq_one hσ, Multiset.sum_replicate]
  simp [smul_eq_mul, mul_comm]

end SignedPerm

end PaperB

namespace PaperB

open Equiv Finset

section OddInvFormula

/-- Multiplicative form of the cycle-type count for involutions of `S_n`. -/
lemma card_involutions_cycleType_mul (n t : ℕ) (h : 2 * t ≤ n) :
    #({σ : Perm (Fin n) | σ.cycleType = Multiset.replicate t 2} : Finset (Perm (Fin n)))
        * (2 ^ t * t.factorial * (n - 2 * t).factorial) = n.factorial := by
  classical
  have hsum : (Multiset.replicate t 2 : Multiset ℕ).sum = 2 * t := by
    simp [Multiset.sum_replicate, mul_comm]
  have hprod : (Multiset.replicate t 2 : Multiset ℕ).prod = 2 ^ t := by
    simp [Multiset.prod_replicate]
  have hmem : ∀ a ∈ (Multiset.replicate t 2 : Multiset ℕ), 2 ≤ a := by
    intro a ha; have := Multiset.eq_of_mem_replicate ha; omega
  have hcount : (∏ a ∈ (Multiset.replicate t 2 : Multiset ℕ).toFinset,
      Nat.factorial ((Multiset.replicate t 2 : Multiset ℕ).count a)) = t.factorial := by
    by_cases ht : t = 0
    · subst ht; simp
    · have htof : (Multiset.replicate t 2 : Multiset ℕ).toFinset = {2} := by
        ext a
        simp only [Multiset.mem_toFinset, Finset.mem_singleton, Multiset.mem_replicate]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; exact ⟨ht, h⟩
      rw [htof]; simp [Multiset.count_replicate_self]
  have h := Equiv.Perm.card_of_cycleType_mul_eq (α := Fin n) (Multiset.replicate t 2)
  rw [hsum, hprod, hcount] at h
  simp only [Fintype.card_fin] at h
  rw [if_pos ⟨by omega, hmem⟩] at h
  rw [← h]
  ring

/-- **Proposition 8.1(2)**, first form: the number of sections of `D_n` is `S(n)`. -/
theorem oddInvCount_eq_sum (n : ℕ) :
    oddInvCount n = ∑ t ∈ Finset.range (n / 2 + 1),
      (if 2 * t = n then 0 else 2 ^ (n - t - 1)) *
        (n.factorial / (2 ^ t * t.factorial * (n - 2 * t).factorial)) := by
  classical
  rw [card_oddInv_eq_sum_aux]
  -- rewrite each summand via the sign fibre formula
  have hterm : ∀ σ : {σ : Perm (Fin n) // σ ^ 2 = 1},
      Fintype.card (OddSol σ.1) =
        (if 2 * σ.1.cycleType.card = n then 0 else 2 ^ (n - σ.1.cycleType.card - 1)) := by
    intro σ
    have h := (card_sol_oddSol_aux n (Fin n) (by simp) σ.1 σ.2).2
    rw [support_eq_two_mul_cycleType_card σ.2] at h
    have hdiv : 2 * σ.1.cycleType.card / 2 = σ.1.cycleType.card := by omega
    rw [hdiv] at h
    convert h using 2
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  have hfiber : ∀ σ : {σ : Perm (Fin n) // σ ^ 2 = 1},
      σ.1.cycleType.card ∈ Finset.range (n / 2 + 1) := by
    intro σ
    simp only [Finset.mem_range]
    have := σ.1.sum_cycleType_le
    rw [Equiv.Perm.cycleType_of_pow_prime_eq_one σ.2, Multiset.sum_replicate] at this
    simp only [smul_eq_mul, Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : {σ : Perm (Fin n) // σ ^ 2 = 1} => σ.1.cycleType.card)
    (t := Finset.range (n / 2 + 1)) (fun σ _ => hfiber σ)
    (fun σ : {σ : Perm (Fin n) // σ ^ 2 = 1} =>
      if 2 * σ.1.cycleType.card = n then (0 : ℕ) else 2 ^ (n - σ.1.cycleType.card - 1))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hcard : ((Finset.univ : Finset {σ : Perm (Fin n) // σ ^ 2 = 1}).filter
      (fun σ => σ.1.cycleType.card = t)).card
      = #({σ : Perm (Fin n) | σ.cycleType = Multiset.replicate t 2} : Finset (Perm (Fin n))) := by
    refine Finset.card_bij
      (s := (Finset.univ : Finset {σ : Perm (Fin n) // σ ^ 2 = 1}).filter
        (fun σ => σ.1.cycleType.card = t))
      (t := ({σ : Perm (Fin n) | σ.cycleType = Multiset.replicate t 2} : Finset (Perm (Fin n))))
      (fun σ _ => σ.1) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [cycleType_involution σ.2, hσ]
    · intro σ₁ _ σ₂ _ h; exact Subtype.ext h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨⟨σ, involution_of_cycleType hσ⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hσ]; simp⟩
  have hsumconst : ∑ σ ∈ (Finset.univ : Finset {σ : Perm (Fin n) // σ ^ 2 = 1}).filter
      (fun σ => σ.1.cycleType.card = t),
      (if 2 * σ.1.cycleType.card = n then (0 : ℕ) else 2 ^ (n - σ.1.cycleType.card - 1))
      = ((Finset.univ : Finset {σ : Perm (Fin n) // σ ^ 2 = 1}).filter
          (fun σ => σ.1.cycleType.card = t)).card *
        (if 2 * t = n then 0 else 2 ^ (n - t - 1)) := by
    rw [Finset.sum_congr rfl (g := fun _ => (if 2 * t = n then (0 : ℕ) else 2 ^ (n - t - 1)))
      (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
    rw [Finset.sum_const, smul_eq_mul]
  rw [hsumconst, hcard]
  have h2t : 2 * t ≤ n := by
    simp only [Finset.mem_range] at ht
    omega
  rw [card_involutions_cycleType, if_pos h2t]
  ring

end OddInvFormula

end PaperB

namespace PaperB

open Equiv Finset

section PaperFormula

lemma term_identity (n t : ℕ) (ht : 2 * t < n) :
    2 ^ (n - t - 1) * (n.factorial / (2 ^ t * t.factorial * (n - 2 * t).factorial))
      = n.factorial * 2 ^ (n - 2 * t - 1) / (t.factorial * (n - 2 * t).factorial) := by
  set E := t.factorial * (n - 2 * t).factorial with hE
  have h2t : 2 * t ≤ n := le_of_lt ht
  have hfac : #({σ : Perm (Fin n) | σ.cycleType = Multiset.replicate t 2} : Finset (Perm (Fin n)))
      * (2 ^ t * E) = n.factorial := by
    have h := card_involutions_cycleType_mul n t h2t
    simpa [hE, mul_assoc] using h
  have hdvd : 2 ^ t * E ∣ n.factorial := ⟨_, by rw [mul_comm]; exact hfac.symm⟩
  have hq : n.factorial / (2 ^ t * E) * (2 ^ t * E) = n.factorial := Nat.div_mul_cancel hdvd
  have hEpos : 0 < E := by
    have h1 : 0 < t.factorial := Nat.factorial_pos t
    have h2 : 0 < (n - 2 * t).factorial := Nat.factorial_pos _
    positivity
  have hpow : 2 ^ t * 2 ^ (n - 2 * t - 1) = 2 ^ (n - t - 1) := by
    rw [← pow_add]; congr 1; omega
  have key : n.factorial * 2 ^ (n - 2 * t - 1)
      = E * ((n.factorial / (2 ^ t * E)) * 2 ^ (n - t - 1)) := by
    conv_lhs => rw [← hq]
    rw [← hpow]
    ring
  have hden : 2 ^ t * t.factorial * (n - 2 * t).factorial = 2 ^ t * E := by
    rw [hE]; ring
  rw [hden, key, Nat.mul_div_cancel_left _ hEpos, mul_comm]

/-- **Proposition 8.1(2)**: the number of sections of `D_n` is
`S(n) = Σ_{t=0}^{⌊(n-1)/2⌋} n! 2^{n-2t-1} / (t! (n-2t)!)`. -/
theorem oddInvCount_eq_sum_paper (n : ℕ) (hn : 1 ≤ n) :
    oddInvCount n = ∑ t ∈ Finset.range ((n - 1) / 2 + 1),
      n.factorial * 2 ^ (n - 2 * t - 1) / (t.factorial * (n - 2 * t).factorial) := by
  rw [oddInvCount_eq_sum]
  have hsplit : ∑ t ∈ Finset.range (n / 2 + 1),
      (if 2 * t = n then (0 : ℕ) else 2 ^ (n - t - 1)) *
        (n.factorial / (2 ^ t * t.factorial * (n - 2 * t).factorial))
      = ∑ t ∈ Finset.range ((n - 1) / 2 + 1),
      (if 2 * t = n then (0 : ℕ) else 2 ^ (n - t - 1)) *
        (n.factorial / (2 ^ t * t.factorial * (n - 2 * t).factorial)) := by
    by_cases hpar : n % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have h1 : (2 * k) / 2 + 1 = k + 1 := by omega
      have h2 : (2 * k - 1) / 2 + 1 = k := by omega
      rw [hk, h1, h2, Finset.sum_range_succ]
      have hzero : (if 2 * k = 2 * k then (0 : ℕ) else 2 ^ (2 * k - k - 1)) *
          ((2 * k).factorial / (2 ^ k * k.factorial * (2 * k - 2 * k).factorial)) = 0 := by
        simp
      rw [hzero, add_zero]
    · have h1 : n / 2 = (n - 1) / 2 := by omega
      rw [h1]
  rw [hsplit]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_range] at ht
  have htlt : 2 * t < n := by omega
  rw [if_neg (by omega), term_identity n t htlt]

/-- Numerical values of Proposition 8.1(2). -/
theorem prop_8_1_Dn_values :
    oddInvCount 6 = 632 ∧ oddInvCount 7 = 3256 ∧ oddInvCount 8 = 15360 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [oddInvCount_eq_sum_paper _ (by norm_num)]; norm_num [Finset.sum_range_succ])

end PaperFormula

end PaperB

namespace PaperB

open Equiv Finset

section SectionCounting

variable {G Q : Type*} [Group G] [Group Q]

/-- A section of a group homomorphism `π : G →* Q`. -/
def IsSection (π : G →* Q) (s : Q →* G) : Prop := ∀ q, π (s q) = q

/-- The type of sections of `π`. -/
abbrev SectionSet (π : G →* Q) := {s : Q →* G // IsSection π s}

noncomputable instance instFintypeSectionSet (π : G →* Q) [Fintype G] [Fintype Q] :
    Fintype (SectionSet π) := by
  classical
  haveI h1 : Fintype (Q →* G) :=
    Fintype.ofInjective (fun f : Q →* G => (f : Q → G)) DFunLike.coe_injective
  exact Subtype.fintype _

/-- **Lemma 2.1** (the `Q = C_2` case): for `Q = C_2 = ℤˣ`, sections of `π`
correspond to involutions `g ∈ G` with `π g = -1`. -/
noncomputable def sectionEquivInv (π : G →* ℤˣ) :
    SectionSet π ≃ {g : G // g * g = 1 ∧ π g = -1} where
  toFun s := ⟨s.1 (-1), by
    constructor
    · rw [← map_mul, show (-1 : ℤˣ) * (-1) = 1 by decide, map_one]
    · exact s.2 (-1)⟩
  invFun g := ⟨MonoidHom.mk' (fun u => if u = 1 then 1 else g.1) (by
      intro u v
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp [g.2.1]), fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp [g.2.2]⟩
  left_inv := by
    intro s
    apply Subtype.ext
    ext u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  right_inv := by
    intro g
    apply Subtype.ext
    simp

/-- The projection `S_m × C_2 → C_2`, i.e. the Aut-lift sequence for `A_{m-1}`. -/
def projC2 (m : ℕ) : (Equiv.Perm (Fin m) × ℤˣ) →* ℤˣ := MonoidHom.snd _ _

/-- **Proposition 8.1(1)**, group-theoretic form: for the model
`O(A_{m-1}) = S_m × C_2`, `N = S_m`, the sections of `π : O(A_{m-1}) → C_2`
are the pairs `(w, -1)` with `w` an involution of `S_m`; their number is
`invCount m`. -/
theorem card_sections_prodC2 (m : ℕ) :
    Fintype.card (SectionSet (projC2 m)) = invCount m := by
  classical
  rw [invCount]
  refine Fintype.card_congr ((sectionEquivInv (projC2 m)).trans ?_)
  exact
    { toFun := fun g => ⟨g.1.1, by
        have h := congrArg Prod.fst g.2.1
        simpa [pow_two] using h⟩
      invFun := fun w => ⟨(w.1, -1), by
        refine ⟨?_, rfl⟩
        rw [Prod.ext_iff]
        exact ⟨by rw [← pow_two]; exact w.2, by simp⟩⟩
      left_inv := by
        intro g
        apply Subtype.ext
        ext
        · rfl
        · have h := g.2.2
          change g.1.2 = -1 at h
          have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h.symm
          simpa using h'
      right_inv := by
        intro w
        rfl }

end SectionCounting

#print axioms invCount_eq_sum
#print axioms card_inv_cycleType_image
#print axioms prop_8_1_An_values
#print axioms card_sol_oddSol_aux
#print axioms card_sections_prodC2
#print axioms oddInvCount_eq_sum
#print axioms oddInvCount_eq_sum_paper
#print axioms prop_8_1_Dn_values

end PaperB
