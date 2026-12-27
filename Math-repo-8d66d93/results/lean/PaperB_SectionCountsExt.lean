/-
  Self-contained extension of PaperB_SectionCounts.lean: Paper B §8, Proposition 8.1.
  Contains a copy of results/lean/PaperB_SectionCounts.lean followed by
  - DnClasses content: class count C(n) for B_n = SignedPerm n (Prop. 8.1(2));
  - E8Wreath content: wreath product involution/class counts, E8^r values (Prop. 8.1(4)),
    and abstract reductions for Prop. 8.1(3).
-/
import Mathlib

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


end PaperB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PaperB

open Equiv Finset

section SignedPermConj

variable {n : ℕ}

@[simp] lemma signedPerm_mul_left_apply (g h : SignedPerm n) (i : Fin n) :
    (g * h).left i = g.left i * h.left (g.right.symm i) := rfl

@[simp] lemma signedPerm_mul_right_apply (g h : SignedPerm n) :
    (g * h).right = g.right * h.right := rfl

@[simp] lemma signAction_apply (π : Perm (Fin n)) (v : Fin n → ℤˣ) (i : Fin n) :
    (signAction n π v) i = v (π.symm i) := rfl

lemma signAction_inv_apply (σ : Perm (Fin n)) (v : Fin n → ℤˣ) (i : Fin n) :
    (((signAction n σ)⁻¹) v) i = v (σ i) := by
  have hw : (signAction n σ) (fun j => v (σ j)) = v := by
    funext j
    simp [signAction_apply]
  have h2 : ((signAction n σ)⁻¹) v = fun j => v (σ j) := by
    rw [← hw]
    funext j
    simp [signAction_apply]
  exact congrFun h2 i

@[simp] lemma signedPerm_inv_left_apply (g : SignedPerm n) (i : Fin n) :
    g⁻¹.left i = (g.left (g.right i))⁻¹ := by
  rw [SemidirectProduct.inv_left]
  simp only [map_inv, signAction_inv_apply, Pi.inv_apply]

@[simp] lemma signedPerm_inv_right_apply (g : SignedPerm n) :
    g⁻¹.right = g.right⁻¹ := rfl

lemma perm_symm_mul_apply (f g : Perm (Fin n)) (i : Fin n) :
    (f * g).symm i = g.symm (f.symm i) := by
  simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- Conjugation formula in `B_n = SignedPerm n`. -/
lemma signedPerm_conj_left_apply (c g : SignedPerm n) (i : Fin n) :
    (c * g * c⁻¹).left i =
      c.left i * g.left (c.right.symm i) *
        (c.left ((c.right * g.right * c.right⁻¹).symm i))⁻¹ := by
  change (c.left * signAction n c.right g.left *
      signAction n (c.right * g.right) (signAction n c.right⁻¹ c.left⁻¹)) i = _
  simp only [Pi.mul_apply, map_inv, signAction_inv_apply, signAction_apply, Pi.inv_apply]
  rw [perm_symm_mul_apply c.right g.right i]
  have harg : c.right (g.right.symm (c.right.symm i)) =
      (c.right * g.right * c.right⁻¹).symm i := by
    simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [harg]

lemma signedPerm_conj_right_apply (c g : SignedPerm n) :
    (c * g * c⁻¹).right = c.right * g.right * c.right⁻¹ := rfl

lemma signedPerm_sq_right {g : SignedPerm n} (hg : g * g = 1) :
    g.right * g.right = 1 :=
  ((signedPerm_mul_self_eq_one_iff g).mp hg).1

lemma signedPerm_sq_left_apply {g : SignedPerm n} (hg : g * g = 1) (i : Fin n) :
    g.left i * g.left (g.right i) = 1 := by
  have h := ((signedPerm_mul_self_eq_one_iff g).mp hg).2 i
  have hsymm : g.right.symm = g.right := inv_eq_of_mul_eq_one_right (signedPerm_sq_right hg)
  rwa [hsymm] at h

lemma signedPerm_right_involutive {g : SignedPerm n} (hg : g * g = 1) (i : Fin n) :
    g.right (g.right i) = i := by
  have h := DFunLike.congr_fun (signedPerm_sq_right hg) i
  simpa [Equiv.Perm.mul_apply] using h

lemma signedPerm_right_symm_eq {g : SignedPerm n} (hg : g * g = 1) :
    g.right.symm = g.right :=
  inv_eq_of_mul_eq_one_right (signedPerm_sq_right hg)

/-- Product of sign coordinates is invariant under conjugation. -/
lemma prod_signAction (π : Perm (Fin n)) (v : Fin n → ℤˣ) :
    (∏ i, (signAction n π v) i) = ∏ i, v i := by
  simp only [signAction_apply]
  simpa using Equiv.Perm.prod_comp π.symm Finset.univ v (by intro x _; exact Finset.mem_univ x)

lemma prod_comp_symm (π : Perm (Fin n)) (f : Fin n → ℤˣ) :
    (∏ i, f (π.symm i)) = ∏ i, f i := by
  simpa using Equiv.Perm.prod_comp π.symm Finset.univ f (by intro x _; exact Finset.mem_univ x)

lemma prod_sign_conj (c g : SignedPerm n) :
    (∏ i, (c * g * c⁻¹).left i) = ∏ i, g.left i := by
  classical
  rw [Finset.prod_congr rfl (fun i _ => signedPerm_conj_left_apply c g i)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hb : (∏ i, g.left (c.right.symm i)) = ∏ i, g.left i :=
    prod_comp_symm c.right g.left
  have hc : (∏ i, (c.left ((c.right * g.right * c.right⁻¹).symm i))⁻¹)
      = (∏ i, c.left i)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    exact prod_comp_symm (c.right * g.right * c.right⁻¹) c.left
  rw [hb, hc, mul_assoc, mul_comm (∏ i, g.left i), ← mul_assoc, mul_inv_cancel, one_mul]

/-- Number of negative fixed points of a signed permutation. -/
def negFixedCount (g : SignedPerm n) : ℕ :=
  #(Finset.univ.filter fun i => g.right i = i ∧ g.left i = -1)

lemma conj_right_fixed_iff (c g : SignedPerm n) (j : Fin n) :
    (c * g * c⁻¹).right j = j ↔ g.right (c.right.symm j) = c.right.symm j := by
  rw [signedPerm_conj_right_apply]
  constructor
  · intro h
    have := congrArg c.right.symm h
    simpa [Equiv.Perm.mul_apply] using this
  · intro h
    simp [Equiv.Perm.mul_apply, h]

lemma signedPerm_conj_left_of_fixed (c g : SignedPerm n) {j : Fin n}
    (hj : g.right j = j) :
    (c * g * c⁻¹).left (c.right j) = g.left j := by
  rw [signedPerm_conj_left_apply]
  have h1 : c.right.symm (c.right j) = j := by simp
  have hτ : (c.right * g.right * c.right⁻¹).symm (c.right j) = c.right j := by
    have harg : (c.right * g.right * c.right⁻¹).symm (c.right j)
        = c.right (g.right.symm (c.right.symm (c.right j))) := by
      simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm]
    rw [harg, h1]
    have hgj : g.right.symm j = j := by
      have := Equiv.symm_apply_apply g.right j
      rwa [hj] at this
    rw [hgj]
  rw [h1, hτ]
  rw [mul_assoc, mul_comm (g.left j), ← mul_assoc, mul_inv_cancel, one_mul]

lemma units_mul_mul_inv_eq (a b : ℤˣ) : a * (a * b)⁻¹ = b := by
  have h1 : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [mul_inv_rev, mul_comm]
  rw [h1, inv_eq_of_mul_eq_one_right (units_sq a), inv_eq_of_mul_eq_one_right (units_sq b),
    ← mul_assoc, units_sq, one_mul]

/-- Generic helper: an involution of a permutation group. -/
lemma perm_mul_self_apply {α : Type*} {σ : Perm α} (h : σ * σ = 1) (x : α) :
    σ (σ x) = x := by
  have := DFunLike.congr_fun h x
  simpa [Equiv.Perm.mul_apply] using this

/-- Fixed points of an involution on `Fin n`. -/
lemma card_fixed_perm (σ : Perm (Fin n)) (hσ : σ * σ = 1) :
    #(Finset.univ.filter fun i => σ i = i) = n - 2 * σ.cycleType.card := by
  classical
  have hσpow : σ ^ 2 = 1 := by simpa [pow_two] using hσ
  have hsupp := support_eq_two_mul_cycleType_card hσpow
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => σ i = i)
  have hnot : (Finset.univ.filter fun i => ¬ σ i = i) = σ.support := by
    ext i; simp [Equiv.Perm.mem_support]
  have hcarduniv : #(Finset.univ : Finset (Fin n)) = n := by simp
  rw [hnot, hcarduniv, hsupp] at hsum
  omega

lemma card_fixed_eq (g : SignedPerm n) (hg : g * g = 1) :
    #(Finset.univ.filter fun i => g.right i = i) = n - 2 * g.right.cycleType.card :=
  card_fixed_perm g.right (signedPerm_sq_right hg)

/-- Product of all sign coordinates equals the product over the fixed points. -/
lemma prod_left_eq_prod_fixed (g : SignedPerm n) (hg : g * g = 1) :
    (∏ i, g.left i) =
      ∏ i ∈ Finset.univ.filter (fun i => g.right i = i), g.left i := by
  classical
  have hM : (∏ x ∈ g.right.support, g.left x) = 1 := by
    refine Finset.prod_involution (fun a _ => g.right a) ?_ ?_ ?_ ?_
    · intro a ha
      exact signedPerm_sq_left_apply hg a
    · intro a ha hne
      exact Equiv.Perm.mem_support.mp ha
    · intro a ha
      exact Equiv.Perm.apply_mem_support.mpr ha
    · intro a ha
      exact signedPerm_right_involutive hg a
  have hsupp : (Finset.univ.filter fun i => ¬ g.right i = i) = g.right.support := by
    ext i; simp [Equiv.Perm.mem_support]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => g.right i = i) (f := g.left)
  rw [hsupp, hM, mul_one] at hsplit
  exact hsplit.symm

lemma units_neg_one_pow_eq_neg_one_iff (q : ℕ) :
    ((-1 : ℤˣ) ^ q = -1) ↔ q % 2 = 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    by_cases h : q % 2 = 1
    · have hq : ((-1 : ℤˣ) ^ q) = -1 := ih.mpr h
      have hq' : ¬ (q + 1) % 2 = 1 := by omega
      rw [hq]
      simp only [hq', iff_false]
      decide
    · have hq : ((-1 : ℤˣ) ^ q) = 1 := by
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ q) with h1 | h1
        · exact h1
        · exact absurd (ih.mp h1) h
      have hq' : (q + 1) % 2 = 1 := by omega
      rw [hq]
      simp [hq']

lemma prod_left_eq_negFixed (g : SignedPerm n) (hg : g * g = 1) :
    (∏ i, g.left i) = (-1 : ℤˣ) ^ negFixedCount g := by
  classical
  rw [prod_left_eq_prod_fixed g hg]
  unfold negFixedCount
  set F := Finset.univ.filter (fun i => g.right i = i) with hF
  set N := F.filter (fun i => g.left i = -1) with hN
  have hNdef : (Finset.univ.filter fun i => g.right i = i ∧ g.left i = -1) = N := by
    rw [hN, hF, Finset.filter_filter]
  rw [hNdef]
  have hcongr : (∏ i ∈ F, g.left i) =
      ∏ i ∈ F, (if i ∈ N then (-1 : ℤˣ) else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    by_cases h : i ∈ N
    · have hli : g.left i = -1 := (Finset.mem_filter.mp h).2
      simp [h, hli]
    · have hli : g.left i ≠ -1 := fun hc => h (Finset.mem_filter.mpr ⟨hi, hc⟩)
      rcases Int.units_eq_one_or (g.left i) with h1 | h1
      · simp [h, h1]
      · exact absurd h1 hli
  rw [hcongr]
  have hsub : N ⊆ F := Finset.filter_subset _ _
  rw [← Finset.prod_subset hsub (fun i hi hni => by simp [hni])]
  have hconst : (∏ i ∈ N, (if i ∈ N then (-1 : ℤˣ) else 1)) = ∏ i ∈ N, (-1 : ℤˣ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_pos hi]
  rw [hconst, Finset.prod_const]

end SignedPermConj

section SignedPermInvariants

variable {n : ℕ}

lemma negFixedCount_conj (c g : SignedPerm n) :
    negFixedCount (c * g * c⁻¹) = negFixedCount g := by
  classical
  have hAmem : ∀ x, x ∈ (Finset.univ.filter fun i => (c * g * c⁻¹).right i = i ∧
      (c * g * c⁻¹).left i = -1) ↔
      c.right.symm x ∈ (Finset.univ.filter fun i => g.right i = i ∧ g.left i = -1) := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hfix : g.right (c.right.symm x) = c.right.symm x := (conj_right_fixed_iff c g x).mp hx1
      refine ⟨hfix, ?_⟩
      have h := signedPerm_conj_left_of_fixed c g hfix
      simp only [Equiv.apply_symm_apply] at h
      exact h.symm.trans hx2
    · rintro ⟨hx1, hx2⟩
      refine ⟨(conj_right_fixed_iff c g x).mpr hx1, ?_⟩
      have h := signedPerm_conj_left_of_fixed c g hx1
      simp only [Equiv.apply_symm_apply] at h
      exact h.trans hx2
  unfold negFixedCount
  refine Finset.card_bij (fun x _ => c.right.symm x) ?_ ?_ ?_
  · intro x hx
    exact (hAmem x).mp hx
  · intro x₁ _ x₂ _ h
    exact c.right.symm.injective h
  · intro y hy
    refine ⟨c.right y, (hAmem (c.right y)).mpr ?_, by simp⟩
    simpa using hy

lemma cycleType_card_conj (c g : SignedPerm n) :
    (c * g * c⁻¹).right.cycleType.card = g.right.cycleType.card := by
  rw [signedPerm_conj_right_apply, Equiv.Perm.cycleType_conj]

/-- **Conjugacy classification for involutions in `B_n`**: two involutions are
`B_n`-conjugate iff they have the same number of `2`-cycles and the same number of
negative fixed points. -/
theorem signedPerm_conj_iff (g h : SignedPerm n)
    (hg : g * g = 1) (hh : h * h = 1) :
    (∃ c : SignedPerm n, c * g * c⁻¹ = h) ↔
      g.right.cycleType.card = h.right.cycleType.card ∧
        negFixedCount g = negFixedCount h := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(cycleType_card_conj c g).symm, (negFixedCount_conj c g).symm⟩
  · rintro ⟨ht, hq⟩
    -- explicit conjugation
    classical
    have hσ : g.right * g.right = 1 := signedPerm_sq_right hg
    have hτ : h.right * h.right = 1 := signedPerm_sq_right hh
    have hσinv : ∀ i, g.right (g.right i) = i := signedPerm_right_involutive hg
    have hσsymm : g.right.symm = g.right := signedPerm_right_symm_eq hg
    have hleftpair : ∀ i, h.left (h.right i) = h.left i := by
      intro i
      have h1 := signedPerm_sq_left_apply hh i
      calc h.left (h.right i) = (h.left i)⁻¹ := eq_inv_of_mul_eq_one_right h1
        _ = h.left i := inv_eq_of_mul_eq_one_right (units_sq (h.left i))
    have hcyc : g.right.cycleType = h.right.cycleType := by
      have h1 := cycleType_involution (n := n) (σ := g.right) (by simpa [pow_two] using hσ)
      have h2 := cycleType_involution (n := n) (σ := h.right) (by simpa [pow_two] using hτ)
      rw [h1, h2, ht]
    obtain ⟨π0, hπ0⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hcyc)
    -- hπ0 : π0 * g.right * π0⁻¹ = h.right
    set Fg : Finset (Fin n) := Finset.univ.filter fun i => g.right i = i with hFg
    set Fh : Finset (Fin n) := Finset.univ.filter fun i => h.right i = i with hFh
    have mem_Fg : ∀ x, x ∈ Fg ↔ g.right x = x := by
      intro x; rw [hFg]; simp
    have mem_Fh : ∀ x, x ∈ Fh ↔ h.right x = x := by
      intro x; rw [hFh]; simp
    have hπ0_fixed : ∀ j ∈ Fg, π0 j ∈ Fh := by
      intro j hj
      rw [mem_Fh]
      have hj' : g.right j = j := (mem_Fg j).mp hj
      rw [← hπ0]
      simp [Equiv.Perm.mul_apply, hj']
    have hπ0_fixed_inv : ∀ i ∈ Fh, π0.symm i ∈ Fg := by
      intro i hi
      rw [mem_Fg]
      have hi' : h.right i = i := (mem_Fh i).mp hi
      have h2 : h.right i = π0 (g.right (π0.symm i)) := by
        rw [← hπ0]; simp [Equiv.Perm.mul_apply]
      have h3 : π0 (g.right (π0.symm i)) = i := h2 ▸ hi'
      have := congrArg π0.symm h3
      simpa using this
    set A : Finset (Fin n) := Fg.filter (fun j => g.left j = -1) with hA
    set B : Finset (Fin n) := Fg.filter (fun j => g.left j ≠ -1) with hB
    set C : Finset (Fin n) := Fg.filter (fun j => h.left (π0 j) = -1) with hC
    set D : Finset (Fin n) := Fg.filter (fun j => h.left (π0 j) ≠ -1) with hD
    have mem_A : ∀ x, x ∈ A ↔ x ∈ Fg ∧ g.left x = -1 := by intro x; rw [hA]; simp
    have mem_B : ∀ x, x ∈ B ↔ x ∈ Fg ∧ g.left x ≠ -1 := by intro x; rw [hB]; simp
    have mem_C : ∀ x, x ∈ C ↔ x ∈ Fg ∧ h.left (π0 x) = -1 := by intro x; rw [hC]; simp
    have mem_D : ∀ x, x ∈ D ↔ x ∈ Fg ∧ h.left (π0 x) ≠ -1 := by intro x; rw [hD]; simp
    have hA_sub : A ⊆ Fg := by rw [hA]; exact Finset.filter_subset _ _
    have hB_sub : B ⊆ Fg := by rw [hB]; exact Finset.filter_subset _ _
    have hC_sub : C ⊆ Fg := by rw [hC]; exact Finset.filter_subset _ _
    have hD_sub : D ⊆ Fg := by rw [hD]; exact Finset.filter_subset _ _
    have hAcard : #A = negFixedCount g := by
      unfold negFixedCount
      congr 1
      rw [hA, hFg, Finset.filter_filter]
    have hCimage : C.image π0 = Fh.filter (fun i => h.left i = -1) := by
      ext i
      constructor
      · intro hi
        rw [Finset.mem_image] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have hjC := hj
        rw [mem_C] at hjC
        have hjF := hπ0_fixed j hjC.1
        simp only [Finset.mem_filter]
        exact ⟨hjF, hjC.2⟩
      · intro hi
        rw [Finset.mem_filter] at hi
        refine Finset.mem_image.mpr ⟨π0.symm i, ?_, by simp⟩
        rw [mem_C]
        refine ⟨hπ0_fixed_inv i hi.1, ?_⟩
        simpa using hi.2
    have hCcard : #C = negFixedCount h := by
      have hcard := Finset.card_image_of_injective C π0.injective
      rw [hCimage] at hcard
      rw [← hcard]
      unfold negFixedCount
      congr 1
      rw [hFh, Finset.filter_filter]
    have hAC : #A = #C := by rw [hAcard, hCcard]; exact hq
    have hBA : #A + #B = #Fg := by
      rw [hA, hB]
      exact Finset.card_filter_add_card_filter_not (s := Fg) (p := fun j => g.left j = -1)
    have hCD : #C + #D = #Fg := by
      rw [hC, hD]
      exact Finset.card_filter_add_card_filter_not (s := Fg) (p := fun j => h.left (π0 j) = -1)
    have hBD : #B = #D := by omega
    let eA : A ≃ C := Finset.equivOfCardEq (s := A) (t := C) hAC
    let eB : B ≃ D := Finset.equivOfCardEq (s := B) (t := D) hBD
    have hAB_cases : ∀ x ∈ Fg, x ∈ A ∨ x ∈ B := by
      intro x hx
      by_cases h : g.left x = -1
      · exact Or.inl ((mem_A x).mpr ⟨hx, h⟩)
      · exact Or.inr ((mem_B x).mpr ⟨hx, h⟩)
    have hCD_cases : ∀ x ∈ Fg, x ∈ C ∨ x ∈ D := by
      intro x hx
      by_cases h : h.left (π0 x) = -1
      · exact Or.inl ((mem_C x).mpr ⟨hx, h⟩)
      · exact Or.inr ((mem_D x).mpr ⟨hx, h⟩)
    let ρfun : Fin n → Fin n := fun x =>
      if hx : x ∈ A then (eA ⟨x, hx⟩).1
      else if hx2 : x ∈ B then (eB ⟨x, hx2⟩).1
      else x
    let ρinv : Fin n → Fin n := fun x =>
      if hx : x ∈ C then (eA.symm ⟨x, hx⟩).1
      else if hx2 : x ∈ D then (eB.symm ⟨x, hx2⟩).1
      else x
    have hρleft : Function.LeftInverse ρinv ρfun := by
      intro x
      by_cases hxA : x ∈ A
      · have hxC : (eA ⟨x, hxA⟩).1 ∈ C := (eA ⟨x, hxA⟩).2
        have hval : (eA.symm ⟨(eA ⟨x, hxA⟩).1, hxC⟩).1 = x := by
          have hsub : (⟨(eA ⟨x, hxA⟩).1, hxC⟩ : C) = eA ⟨x, hxA⟩ := Subtype.ext rfl
          rw [hsub]
          exact congrArg Subtype.val (eA.symm_apply_apply ⟨x, hxA⟩)
        simp only [ρfun, dif_pos hxA, ρinv, dif_pos hxC]
        exact hval
      · by_cases hxB : x ∈ B
        · have hxD : (eB ⟨x, hxB⟩).1 ∈ D := (eB ⟨x, hxB⟩).2
          have hxCnot : (eB ⟨x, hxB⟩).1 ∉ C := by
            intro hmem
            have h1 := (mem_C _).mp hmem
            have h2 := (mem_D _).mp hxD
            exact h2.2 h1.2
          have hval : (eB.symm ⟨(eB ⟨x, hxB⟩).1, hxD⟩).1 = x := by
            have hsub : (⟨(eB ⟨x, hxB⟩).1, hxD⟩ : D) = eB ⟨x, hxB⟩ := Subtype.ext rfl
            rw [hsub]
            exact congrArg Subtype.val (eB.symm_apply_apply ⟨x, hxB⟩)
          simp only [ρfun, dif_neg hxA, dif_pos hxB, ρinv, dif_neg hxCnot, dif_pos hxD]
          exact hval
        · have hxnotF : x ∉ Fg := by
            intro hxF
            rcases hAB_cases x hxF with h | h
            · exact absurd h hxA
            · exact absurd h hxB
          have hxCnot : x ∉ C := fun hc => hxnotF (hC_sub hc)
          have hxDnot : x ∉ D := fun hd => hxnotF (hD_sub hd)
          simp only [ρfun, dif_neg hxA, dif_neg hxB, ρinv, dif_neg hxCnot, dif_neg hxDnot]
    have hρright : Function.RightInverse ρinv ρfun := by
      intro x
      by_cases hxC : x ∈ C
      · have hxA : (eA.symm ⟨x, hxC⟩).1 ∈ A := (eA.symm ⟨x, hxC⟩).2
        have hval : (eA ⟨(eA.symm ⟨x, hxC⟩).1, hxA⟩).1 = x := by
          have hsub : (⟨(eA.symm ⟨x, hxC⟩).1, hxA⟩ : A) = eA.symm ⟨x, hxC⟩ := Subtype.ext rfl
          rw [hsub]
          exact congrArg Subtype.val (eA.apply_symm_apply ⟨x, hxC⟩)
        simp only [ρinv, dif_pos hxC, ρfun, dif_pos hxA]
        exact hval
      · by_cases hxD : x ∈ D
        · have hxB : (eB.symm ⟨x, hxD⟩).1 ∈ B := (eB.symm ⟨x, hxD⟩).2
          have hxA_not : (eB.symm ⟨x, hxD⟩).1 ∉ A := by
            intro hmem
            have h1 := (mem_A _).mp hmem
            have h2 := (mem_B _).mp hxB
            exact h2.2 h1.2
          have hval : (eB ⟨(eB.symm ⟨x, hxD⟩).1, hxB⟩).1 = x := by
            have hsub : (⟨(eB.symm ⟨x, hxD⟩).1, hxB⟩ : B) = eB.symm ⟨x, hxD⟩ := Subtype.ext rfl
            rw [hsub]
            exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxD⟩)
          simp only [ρinv, dif_neg hxC, dif_pos hxD, ρfun, dif_neg hxA_not, dif_pos hxB]
          exact hval
        · have hxnotF : x ∉ Fg := by
            intro hxF
            rcases hCD_cases x hxF with h | h
            · exact absurd h hxC
            · exact absurd h hxD
          have hxA_not : x ∉ A := fun h => hxnotF (hA_sub h)
          have hxB_not : x ∉ B := fun h => hxnotF (hB_sub h)
          simp only [ρinv, dif_neg hxC, dif_neg hxD, ρfun, dif_neg hxA_not, dif_neg hxB_not]
    let ρ : Perm (Fin n) := ⟨ρfun, ρinv, hρleft, hρright⟩
    have hρ_mem_Fg : ∀ x ∈ Fg, ρ x ∈ Fg := by
      intro x hx
      by_cases hxA : x ∈ A
      · have hval : ρ x = (eA ⟨x, hxA⟩).1 := by
          change ρfun x = _; simp [ρfun, hxA]
        rw [hval]; exact hC_sub (eA ⟨x, hxA⟩).2
      · by_cases hxB : x ∈ B
        · have hval : ρ x = (eB ⟨x, hxB⟩).1 := by
            change ρfun x = _; simp [ρfun, hxA, hxB]
          rw [hval]; exact hD_sub (eB ⟨x, hxB⟩).2
        · rcases hAB_cases x hx with h | h
          · exact absurd h hxA
          · exact absurd h hxB
    have hρ_eq_self_of_notMem : ∀ x ∉ Fg, ρ x = x := by
      intro x hx
      have hxA : x ∉ A := fun h => hx (hA_sub h)
      have hxB : x ∉ B := fun h => hx (hB_sub h)
      change ρfun x = x
      simp [ρfun, hxA, hxB]
    have hρcomm : ∀ x, ρ (g.right x) = g.right (ρ x) := by
      intro x
      by_cases hx : x ∈ Fg
      · have hgx : g.right x = x := (mem_Fg x).mp hx
        rw [hgx]
        exact ((mem_Fg (ρ x)).mp (hρ_mem_Fg x hx)).symm
      · have hne : g.right x ≠ x := fun h => hx ((mem_Fg x).mpr h)
        have hσx_notF : g.right x ∉ Fg := by
          intro hmem
          have hfix := (mem_Fg (g.right x)).mp hmem
          have := hσinv x
          rw [this] at hfix
          exact hne hfix.symm
        rw [hρ_eq_self_of_notMem x hx, hρ_eq_self_of_notMem (g.right x) hσx_notF]
    let π : Perm (Fin n) := π0 * ρ
    have hπ_conj : π * g.right * π⁻¹ = h.right := by
      have hcomm : ρ * g.right = g.right * ρ := by
        apply Equiv.ext
        intro x
        simpa [Equiv.Perm.mul_apply] using hρcomm x
      have hρconj : ρ * g.right * ρ⁻¹ = g.right := by
        rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
      calc π * g.right * π⁻¹ = π0 * (ρ * g.right * ρ⁻¹) * π0⁻¹ := by
            simp only [π]; group
        _ = π0 * g.right * π0⁻¹ := by rw [hρconj]
        _ = h.right := hπ0
    have hsign_fixed : ∀ j ∈ Fg, h.left (π0 (ρ j)) = g.left j := by
      intro j hj
      have hρj : ρ j ∈ Fg := hρ_mem_Fg j hj
      by_cases hneg : g.left j = -1
      · have hjA : j ∈ A := (mem_A j).mpr ⟨hj, hneg⟩
        have hρC : ρ j ∈ C := by
          have hval : ρ j = (eA ⟨j, hjA⟩).1 := by
            change ρfun j = _; simp [ρfun, hjA]
          rw [hval]; exact (eA ⟨j, hjA⟩).2
        have hh := (mem_C (ρ j)).mp hρC
        rw [hh.2, hneg]
      · have hpos : g.left j = 1 := by
          rcases Int.units_eq_one_or (g.left j) with h | h
          · exact h
          · exact absurd h hneg
        have hjB : j ∈ B := (mem_B j).mpr ⟨hj, hneg⟩
        have hρD : ρ j ∈ D := by
          have hval : ρ j = (eB ⟨j, hjB⟩).1 := by
            change ρfun j = _
            have hAnot : j ∉ A := fun h => hneg ((mem_A j).mp h).2
            simp [ρfun, hAnot, hjB]
          rw [hval]; exact (eB ⟨j, hjB⟩).2
        have hh := (mem_D (ρ j)).mp hρD
        have hne : h.left (π0 (ρ j)) ≠ -1 := hh.2
        rcases Int.units_eq_one_or (h.left (π0 (ρ j))) with h1 | h1
        · rw [h1, hpos]
        · exact absurd h1 hne
    have hsign_fixed_π : ∀ j ∈ Fg, h.left (π j) = g.left j := by
      intro j hj
      have := hsign_fixed j hj
      simpa [π, Equiv.Perm.mul_apply] using this
    -- define the sign correction `e`
    let e : Fin n → ℤˣ := fun j =>
      if g.right j = j then 1
      else if j < g.right j then 1
      else g.left (g.right j) * h.left (π (g.right j))
    have he_key : ∀ j, h.left (π j) = e j * g.left j * (e (g.right j))⁻¹ := by
      intro j
      by_cases hfix : g.right j = j
      · have hsignj : h.left (π j) = g.left j := hsign_fixed_π j ((mem_Fg j).mpr hfix)
        have hej : e j = 1 := by simp [e, hfix]
        have hek : e (g.right j) = 1 := by simp [e, hfix]
        rw [hej, hek, hsignj]
        simp
      · by_cases hlt : j < g.right j
        · have hk_fix : ¬ g.right (g.right j) = g.right j := by
            rw [hσinv j]
            exact fun h => hfix h.symm
          have hk_lt : ¬ g.right j < g.right (g.right j) := by
            rw [hσinv j]
            omega
          have hej : e j = 1 := by simp [e, hfix, hlt]
          have hek : e (g.right j) = g.left j * h.left (π j) := by
            simp only [e]
            rw [if_neg (by rw [hσinv j]; exact fun h => hfix h.symm)]
            rw [if_neg (by rw [hσinv j]; omega)]
            rw [hσinv j]
          rw [hej, hek, one_mul]
          exact (units_mul_mul_inv_eq (g.left j) (h.left (π j))).symm
        · have hklt : g.right j < j := by
            rcases lt_trichotomy (g.right j) j with h | h | h
            · exact h
            · exact absurd h hfix
            · exact absurd h hlt
          have hk_fix : ¬ g.right (g.right j) = g.right j := by
            rw [hσinv j]
            exact fun h => hfix h.symm
          have hk_lt : g.right j < g.right (g.right j) := by
            rw [hσinv j]; exact hklt
          have hej : e j = g.left (g.right j) * h.left (π (g.right j)) := by
            simp only [e]
            rw [if_neg hfix, if_neg hlt]
          have hek : e (g.right j) = 1 := by
            simp only [e]
            rw [if_neg hk_fix, if_pos hk_lt]
          rw [hej, hek, inv_one, mul_one]
          have hlink : h.left (π j) = h.left (π (g.right j)) := by
            have := hleftpair (π (g.right j))
            have harg : h.right (π (g.right j)) = π j := by
              rw [← hπ_conj]
              simp [Equiv.Perm.mul_apply, hσinv j]
            rw [harg] at this
            exact this
          have hprod : g.left (g.right j) * g.left j = 1 := by
            have := signedPerm_sq_left_apply hg (g.right j)
            rwa [hσinv j] at this
          have hfinal : (g.left (g.right j) * h.left (π (g.right j))) * g.left j
              = h.left (π (g.right j)) := by
            rw [mul_assoc, mul_comm (h.left (π (g.right j))) (g.left j), ← mul_assoc, hprod, one_mul]
          rw [hlink, hfinal]
    refine ⟨⟨fun i => e (π.symm i), π⟩, ?_⟩
    apply signedPerm_ext_iff.mpr
    constructor
    · funext i
      have hleft_eval : ∀ j,
          ((⟨fun i => e (π.symm i), π⟩ : SignedPerm n) * g *
            (⟨fun i => e (π.symm i), π⟩ : SignedPerm n)⁻¹).left (π j) = h.left (π j) := by
        intro j
        rw [signedPerm_conj_left_apply]
        have hc1 : (⟨fun i => e (π.symm i), π⟩ : SignedPerm n).left (π j) = e j := by simp
        have hc2 : (⟨fun i => e (π.symm i), π⟩ : SignedPerm n).left
            ((π * g.right * π⁻¹).symm (π j)) = e (g.right j) := by
          have harg : (π * g.right * π⁻¹).symm (π j) = π (g.right j) := by
            simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
              Equiv.symm_symm, hσsymm]
          rw [harg]
          simp
        rw [hc1, hc2]
        have hsymm : π.symm (π j) = j := by simp
        rw [hsymm]
        exact (he_key j).symm
      have := hleft_eval (π.symm i)
      simpa using this
    · -- right component
      change π * g.right * π⁻¹ = h.right
      exact hπ_conj

end SignedPermInvariants

section OddInvCounting

/-- Odd-signed involutions in `B_n = SignedPerm n`. -/
abbrev OddInv (n : ℕ) := {g : SignedPerm n // g * g = 1 ∧ (∏ i, g.left i) = -1}

instance signedPermSMulOddInv (n : ℕ) : SMul (SignedPerm n) (OddInv n) where
  smul c g := ⟨c * g.1 * c⁻¹, by
    refine ⟨?_, ?_⟩
    · calc c * g.1 * c⁻¹ * (c * g.1 * c⁻¹) = c * (g.1 * g.1) * c⁻¹ := by group
        _ = c * 1 * c⁻¹ := by rw [g.2.1]
        _ = 1 := by group
    · rw [prod_sign_conj, g.2.2]⟩

instance signedPermMulActionOddInv (n : ℕ) : MulAction (SignedPerm n) (OddInv n) where
  one_smul g := Subtype.ext (by
    change (1 : SignedPerm n) * g.1 * 1⁻¹ = g.1
    simp)
  mul_smul a b g := Subtype.ext (by
    change (a * b) * g.1 * (a * b)⁻¹ = a * (b * g.1 * b⁻¹) * a⁻¹
    group)

/-- Number of `B_n`-conjugacy classes of odd-signed involutions (conjugacy orbits). -/
noncomputable def oddInvClassCount (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (SignedPerm n) (OddInv n))

/-- Pairs `(t,s)` parametrising the conjugacy classes: `t` two-cycles and
`q = 2s+1` negative fixed points, with `2t + q ≤ n`. -/
abbrev ClassTriple (n : ℕ) := {p : ℕ × ℕ // 2 * p.1 + (2 * p.2 + 1) ≤ n}

lemma negFixedCount_odd {n : ℕ} (g : OddInv n) : negFixedCount g.1 % 2 = 1 := by
  have h := prod_left_eq_negFixed g.1 g.2.1
  rw [g.2.2] at h
  exact (units_neg_one_pow_eq_neg_one_iff (negFixedCount g.1)).mp h.symm

lemma negFixedCount_le_fixed (g : SignedPerm n) :
    negFixedCount g ≤ #(Finset.univ.filter fun i => g.right i = i) := by
  unfold negFixedCount
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

noncomputable def oddInvTriple {n : ℕ} (g : OddInv n) : ℕ × ℕ :=
  (g.1.right.cycleType.card, (negFixedCount g.1 - 1) / 2)

lemma oddInvTriple_mem {n : ℕ} (g : OddInv n) :
    2 * (oddInvTriple g).1 + (2 * (oddInvTriple g).2 + 1) ≤ n := by
  have hq := negFixedCount_odd g
  have hfix := card_fixed_eq g.1 g.2.1
  have hle := negFixedCount_le_fixed g.1
  have hqpos : 0 < negFixedCount g.1 := by omega
  have h2tq : 2 * g.1.right.cycleType.card + negFixedCount g.1 ≤ n := by omega
  simp only [oddInvTriple]
  omega

noncomputable def oddInvClassToTriple (n : ℕ) :
    MulAction.orbitRel.Quotient (SignedPerm n) (OddInv n) → ClassTriple n := by
  classical
  refine Quotient.lift (fun g => ⟨oddInvTriple g, oddInvTriple_mem g⟩) ?_
  intro g h hrel
  have hrel' : g ∈ MulAction.orbit (SignedPerm n) h := hrel
  rw [MulAction.mem_orbit_iff] at hrel'
  obtain ⟨c, hc⟩ := hrel'
  rw [← hc]
  apply Subtype.ext
  apply Prod.ext
  · exact cycleType_card_conj c h.1
  · simp only [oddInvTriple]
    change (negFixedCount (c * h.1 * c⁻¹) - 1) / 2 = (negFixedCount h.1 - 1) / 2
    rw [negFixedCount_conj]

theorem oddInvClassToTriple_bijective (n : ℕ) :
    Function.Bijective (oddInvClassToTriple n) := by
  classical
  constructor
  · intro x y hxy
    revert hxy
    refine Quotient.inductionOn₂ x y ?_
    intro g h hgh
    have hval : oddInvTriple g = oddInvTriple h := by
      have := congrArg Subtype.val hgh
      simpa [oddInvClassToTriple] using this
    have ht : g.1.right.cycleType.card = h.1.right.cycleType.card := congrArg Prod.fst hval
    have hs : (negFixedCount g.1 - 1) / 2 = (negFixedCount h.1 - 1) / 2 :=
      congrArg Prod.snd hval
    have hqg := negFixedCount_odd g
    have hqh := negFixedCount_odd h
    have hq : negFixedCount g.1 = negFixedCount h.1 := by omega
    obtain ⟨c, hc⟩ := (signedPerm_conj_iff g.1 h.1 g.2.1 h.2.1).mpr ⟨ht, hq⟩
    apply Quotient.sound
    refine ⟨c⁻¹, ?_⟩
    apply Subtype.ext
    show c⁻¹ * h.1 * (c⁻¹)⁻¹ = g.1
    rw [inv_inv, ← hc]
    group
  · intro z
    set t := z.1.1 with ht_def
    set s := z.1.2 with hs_def
    have hz : 2 * t + (2 * s + 1) ≤ n := z.2
    have hsum : (Multiset.replicate t 2).sum ≤ Fintype.card (Fin n) := by
      simp [Multiset.sum_replicate]
      omega
    have h2 : ∀ a ∈ (Multiset.replicate t 2 : Multiset ℕ), 2 ≤ a := by
      intro a ha
      have := Multiset.eq_of_mem_replicate ha
      omega
    obtain ⟨σ, hσcyc⟩ :=
      (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).mpr ⟨hsum, h2⟩
    have hσsq : σ * σ = 1 := by
      have := involution_of_cycleType hσcyc
      simpa [pow_two] using this
    have hfixcard : #(Finset.univ.filter fun i => σ i = i) = n - 2 * t := by
      rw [card_fixed_perm σ hσsq, hσcyc]
      simp
    let q := 2 * s + 1
    have hqle : q ≤ #(Finset.univ.filter fun i => σ i = i) := by
      rw [hfixcard]
      omega
    obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun i => σ i = i) hqle
    let a : Fin n → ℤˣ := fun i => if i ∈ S then (-1 : ℤˣ) else 1
    let g : SignedPerm n := ⟨a, σ⟩
    have hσinv : ∀ i, σ (σ i) = i := fun i => perm_mul_self_apply hσsq i
    have hg_sq : g * g = 1 := by
      rw [signedPerm_mul_self_eq_one_iff]
      refine ⟨hσsq, fun i => ?_⟩
      have hσsymm : σ.symm = σ := inv_eq_of_mul_eq_one_right hσsq
      simp only [g]
      rw [hσsymm]
      by_cases hfix : σ i = i
      · have : a i * a i = 1 := units_sq (a i)
        simpa [hfix] using this
      · have hiS : i ∉ S := fun h => by
          have hmem := hSF h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hfix hmem
        have hσiS : σ i ∉ S := fun h => by
          have hmem := hSF h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [hσinv i] at hmem
          exact hfix hmem.symm
        simp [a, hiS, hσiS]
    have hprod_g : (∏ i, g.left i) = -1 := by
      have h1 : (∏ i, g.left i) = (-1 : ℤˣ) ^ #S := by
        show (∏ i, a i) = _
        simp only [a]
        rw [Finset.prod_ite_mem_eq S (fun _ => (-1 : ℤˣ))]
        simp [Finset.prod_const]
      rw [h1, hScard]
      exact (units_neg_one_pow_eq_neg_one_iff (2 * s + 1)).mpr (by omega)
    let gO : OddInv n := ⟨g, hg_sq, hprod_g⟩
    refine ⟨Quotient.mk'' gO, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · show g.right.cycleType.card = t
      show σ.cycleType.card = t
      rw [hσcyc]
      simp
    · show (negFixedCount g - 1) / 2 = s
      have hneg : negFixedCount g = q := by
        unfold negFixedCount
        have hS_eq : (Finset.univ.filter fun i => g.right i = i ∧ g.left i = -1) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hfix, hminus⟩
            by_contra hiS
            have : a i = 1 := by simp [a, hiS]
            rw [show g.right = σ from rfl] at hfix
            simp only [g] at hminus
            rw [this] at hminus
            exact absurd hminus (by decide)
          · intro hiS
            have hiF := hSF hiS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiF
            refine ⟨by show σ i = i; exact hiF, ?_⟩
            simp [g, a, hiS]
        rw [hS_eq, hScard]
      rw [hneg]
      simp only [q]
      omega

end OddInvCounting

section ClassCountFormula

/-- The finset of pairs of natural numbers with sum at most `N`. -/
def sumLeFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => p.1 + p.2 ≤ N)

lemma sumLeFinset_card_eq (N : ℕ) :
    #(sumLeFinset N) = ∑ t ∈ Finset.range (N + 1), (N - t + 1) := by
  classical
  let T : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (N + 1)).sigma (fun t => Finset.range (N - t + 1))
  have hcardT : #T = ∑ t ∈ Finset.range (N + 1), (N - t + 1) := by
    show #((Finset.range (N + 1)).sigma (fun t => Finset.range (N - t + 1))) = _
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp
  rw [← hcardT]
  refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
  · intro p hp
    simp only [sumLeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    change (⟨p.1, p.2⟩ : Σ _ : ℕ, ℕ) ∈
      (Finset.range (N + 1)).sigma (fun t => Finset.range (N - t + 1))
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_range]; omega
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1 = p₂.1 := congrArg (fun x : Σ _ : ℕ, ℕ => x.1) h
    have h2 : p₁.2 = p₂.2 := by
      have := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
      simpa using this
    exact Prod.ext h1 h2
  · intro q hq
    obtain ⟨t, s⟩ := q
    simp only [T, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨(t, s), ?_, rfl⟩
    simp only [sumLeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

lemma sum_range_sub_add_one (N : ℕ) :
    (∑ t ∈ Finset.range (N + 1), (N - t + 1)) = (N + 1) * (N + 2) / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hcongr : (∑ t ∈ Finset.range (N + 1), (N + 1 - t + 1))
        = (∑ t ∈ Finset.range (N + 1), (N - t + 1)) + (N + 1) := by
      have h1 : (∑ t ∈ Finset.range (N + 1), (N + 1 - t + 1))
          = ∑ t ∈ Finset.range (N + 1), ((N - t + 1) + 1) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have := Finset.mem_range.mp ht
        omega
      rw [h1, Finset.sum_add_distrib]
      simp
    rw [hcongr]
    have hlast : N + 1 - (N + 1) + 1 = 1 := by omega
    rw [hlast, ih]
    have hstep : (N + 1) * (N + 2) / 2 + (N + 1) + 1 = (N + 2) * (N + 3) / 2 := by
      have h1 : (N + 2) * (N + 3) = (N + 1) * (N + 2) + 2 * (N + 2) := by ring
      have h2 : (N + 1) + 1 = N + 2 := by omega
      rw [h2, h1, Nat.add_div_of_dvd_left (dvd_mul_right 2 (N + 2))]
      simp [Nat.mul_div_right, Nat.mul_comm, Nat.add_assoc]
    rw [hstep]

lemma card_pairs_sum_le (N : ℕ) :
    Nat.card {p : ℕ × ℕ // p.1 + p.2 ≤ N} = (N + 1) * (N + 2) / 2 := by
  classical
  have e : {p : ℕ × ℕ // p.1 + p.2 ≤ N} ≃ sumLeFinset N :=
  { toFun := fun p => ⟨p.1, by
      simp only [sumLeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have := p.2
      omega⟩
    invFun := fun p => ⟨p.1, by
      have hp := p.2
      simp only [sumLeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      omega⟩
    left_inv := fun p => by apply Subtype.ext; rfl
    right_inv := fun p => by apply Subtype.ext; rfl }
  calc Nat.card {p : ℕ × ℕ // p.1 + p.2 ≤ N} = Nat.card (sumLeFinset N) := Nat.card_congr e
    _ = Fintype.card (sumLeFinset N) := Nat.card_eq_fintype_card
    _ = #(sumLeFinset N) := Fintype.card_coe (sumLeFinset N)
    _ = _ := by rw [sumLeFinset_card_eq, sum_range_sub_add_one]

lemma card_classTriple (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (ClassTriple n) = ((n - 1) / 2 + 1) * ((n - 1) / 2 + 2) / 2 := by
  classical
  have e : ClassTriple n ≃ {p : ℕ × ℕ // p.1 + p.2 ≤ (n - 1) / 2} :=
  { toFun := fun p => ⟨(p.1.1, p.1.2), by have := p.2; omega⟩
    invFun := fun p => ⟨(p.1.1, p.1.2), by have := p.2; omega⟩
    left_inv := fun p => by apply Subtype.ext; rfl
    right_inv := fun p => by apply Subtype.ext; rfl }
  rw [Nat.card_congr e]
  exact card_pairs_sum_le ((n - 1) / 2)

/-- **Proposition 8.1(2)**, conjugacy-class part: the number of `B_n`-conjugacy
classes of odd-signed involutions is `C(n) = ((n-1)/2 + 1) * ((n-1)/2 + 2) / 2`. -/
theorem oddInvClassCount_eq_C (n : ℕ) (hn : 1 ≤ n) :
    oddInvClassCount n = ((n - 1) / 2 + 1) * ((n - 1) / 2 + 2) / 2 := by
  classical
  unfold oddInvClassCount
  have e : MulAction.orbitRel.Quotient (SignedPerm n) (OddInv n) ≃ ClassTriple n :=
    Equiv.ofBijective _ (oddInvClassToTriple_bijective n)
  rw [Nat.card_congr e]
  exact card_classTriple n hn

theorem oddInvClassCount_even (h : ℕ) (hh : 1 ≤ h) :
    oddInvClassCount (2 * h) = h * (h + 1) / 2 := by
  rw [oddInvClassCount_eq_C (2 * h) (by omega)]
  have h1 : (2 * h - 1) / 2 = h - 1 := by omega
  rw [h1]
  have h2 : h - 1 + 1 = h := by omega
  have h3 : h - 1 + 2 = h + 1 := by omega
  rw [h2, h3]

theorem oddInvClassCount_odd (h : ℕ) :
    oddInvClassCount (2 * h + 1) = (h + 1) * (h + 2) / 2 := by
  rw [oddInvClassCount_eq_C (2 * h + 1) (by omega)]
  have h1 : (2 * h + 1 - 1) / 2 = h := by omega
  rw [h1]

/-- Numerical values of Proposition 8.1(2): `D_6: 632/6`, `D_7: 3256/10`,
`D_8: 15360/10` (the first entries are the section counts `prop_8_1_Dn_values`,
the second entries are the class counts proved here). -/
theorem prop_8_1_Dn_class_values :
    oddInvClassCount 6 = 6 ∧ oddInvClassCount 7 = 10 ∧ oddInvClassCount 8 = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oddInvClassCount_even 3 (by norm_num)]
  · rw [oddInvClassCount_odd 3]
  · rw [oddInvClassCount_even 4 (by norm_num)]

/-- The product-of-signs character `B_n → C_2 = ℤˣ`. -/
def prodSign (n : ℕ) : SignedPerm n →* ℤˣ where
  toFun g := ∏ i, g.left i
  map_one' := by simp
  map_mul' g h := by
    simp only [signedPerm_mul_left_apply, Finset.prod_mul_distrib]
    congr 1
    exact prod_comp_symm g.right h.left

/-- Sections of `prodSign : B_n → C_2` are odd-signed involutions. -/
noncomputable def sectionEquivOddInv (n : ℕ) :
    SectionSet (prodSign n) ≃ OddInv n :=
  (sectionEquivInv (prodSign n)).trans
  { toFun := fun g => ⟨g.1, g.2.1, by simpa [prodSign] using g.2.2⟩
    invFun := fun g => ⟨g.1, g.2.1, by simpa [prodSign] using g.2.2⟩
    left_inv := fun g => by apply Subtype.ext; rfl
    right_inv := fun g => by apply Subtype.ext; rfl }

theorem card_sections_prodSign (n : ℕ) :
    Fintype.card (SectionSet (prodSign n)) = oddInvCount n := by
  classical
  rw [Fintype.card_congr (sectionEquivOddInv n)]
  rfl

end ClassCountFormula

end PaperB


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PaperB

open Equiv Finset

lemma perm_symm_mul_apply' {α : Type*} (f g : Perm α) (i : α) :
    (f * g).symm i = g.symm (f.symm i) := by
  simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_symm]

section WreathDefs

variable {H : Type*} [Group H] {r : ℕ}

/-- The permutation action on `Fin r → H` by permuting coordinates. -/
def permAction (H : Type*) [Group H] (r : ℕ) : Perm (Fin r) →* MulAut (Fin r → H) where
  toFun σ :=
    { toFun := fun v i => v (σ.symm i)
      invFun := fun v i => v (σ i)
      left_inv := by intro v; funext i; simp
      right_inv := by intro v; funext i; simp
      map_mul' := by intro v w; funext i; simp }
  map_one' := by ext v i; rfl
  map_mul' := by intro σ τ; ext v i; rfl

/-- The wreath product `H^r ⋊ S_r`. -/
abbrev Wreath (H : Type*) [Group H] (r : ℕ) :=
  (Fin r → H) ⋊[permAction H r] Perm (Fin r)

@[simp] lemma permAction_apply (σ : Perm (Fin r)) (v : Fin r → H) (i : Fin r) :
    (permAction H r σ v) i = v (σ.symm i) := rfl

lemma permAction_inv_apply (σ : Perm (Fin r)) (v : Fin r → H) (i : Fin r) :
    (((permAction H r σ)⁻¹) v) i = v (σ i) := by
  have hw : (permAction H r σ) (fun j => v (σ j)) = v := by
    funext j
    simp [permAction_apply]
  have h2 : ((permAction H r σ)⁻¹) v = fun j => v (σ j) := by
    rw [← hw]
    funext j
    simp [permAction_apply]
  exact congrFun h2 i

@[simp] lemma wreath_mul_left (g h : Wreath H r) (i : Fin r) :
    (g * h).left i = g.left i * h.left (g.right.symm i) := rfl

@[simp] lemma wreath_mul_right (g h : Wreath H r) :
    (g * h).right = g.right * h.right := rfl

@[simp] lemma wreath_inv_left_apply (g : Wreath H r) (i : Fin r) :
    g⁻¹.left i = (g.left (g.right i))⁻¹ := by
  rw [SemidirectProduct.inv_left, map_inv]
  let w : Fin r → H := fun j => (g.left (g.right j))⁻¹
  have hw : (permAction H r g.right) w = g.left⁻¹ := by
    funext j
    simp [w, permAction_apply]
  have h2 : (((permAction H r) g.right)⁻¹) g.left⁻¹ = w := by
    rw [← hw]
    funext j
    simp [permAction_apply]
  exact congrFun h2 i

lemma wreath_ext_iff {g h : Wreath H r} :
    g = h ↔ g.left = h.left ∧ g.right = h.right := by
  constructor
  · intro e; subst e; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact SemidirectProduct.ext h1 h2

lemma wreath_mul_self_eq_one_iff (g : Wreath H r) :
    g * g = 1 ↔ g.right * g.right = 1 ∧
      ∀ i, g.left i * g.left (g.right.symm i) = 1 := by
  rw [wreath_ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun i => ?_⟩
    have := congr_fun h1 i
    simpa [permAction_apply] using this
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    funext i
    simpa [permAction_apply] using h1 i

lemma wreath_conj_left_apply (c g : Wreath H r) (i : Fin r) :
    (c * g * c⁻¹).left i =
      c.left i * g.left (c.right.symm i) *
        (c.left ((c.right * g.right * c.right⁻¹).symm i))⁻¹ := by
  change (c.left * permAction H r c.right g.left *
      permAction H r (c.right * g.right)
        (permAction H r c.right⁻¹ c.left⁻¹)) i = _
  simp only [Pi.mul_apply, map_inv, permAction_inv_apply, permAction_apply, Pi.inv_apply]
  rw [perm_symm_mul_apply' c.right g.right i]
  have harg : c.right (g.right.symm (c.right.symm i)) =
      (c.right * g.right * c.right⁻¹).symm i := by
    simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [harg]

lemma wreath_conj_right_apply (c g : Wreath H r) :
    (c * g * c⁻¹).right = c.right * g.right * c.right⁻¹ := rfl

lemma wreath_sq_right {g : Wreath H r} (hg : g * g = 1) :
    g.right * g.right = 1 :=
  ((wreath_mul_self_eq_one_iff g).mp hg).1

lemma wreath_sq_left_apply {g : Wreath H r} (hg : g * g = 1) (i : Fin r) :
    g.left i * g.left (g.right i) = 1 := by
  have h := ((wreath_mul_self_eq_one_iff g).mp hg).2 i
  have hsymm : g.right.symm = g.right := inv_eq_of_mul_eq_one_right (wreath_sq_right hg)
  rwa [hsymm] at h

lemma wreath_right_involutive {g : Wreath H r} (hg : g * g = 1) (i : Fin r) :
    g.right (g.right i) = i := by
  have h := DFunLike.congr_fun (wreath_sq_right hg) i
  simpa [Equiv.Perm.mul_apply] using h

/-- The fibre over a permutation `σ`: coordinate functions making an involution. -/
abbrev InvFib (H : Type*) [Group H] {X : Type*} (σ : Perm X) :=
  {a : X → H // ∀ i, a i * a (σ.symm i) = 1}

/-- Involutions of a group `H`. -/
abbrev InvH (H : Type*) [Group H] := {h : H // h * h = 1}

instance invHSMul (H : Type*) [Group H] : SMul H (InvH H) where
  smul c h := ⟨c * h.1 * c⁻¹, by
    calc c * h.1 * c⁻¹ * (c * h.1 * c⁻¹) = c * (h.1 * h.1) * c⁻¹ := by group
      _ = c * 1 * c⁻¹ := by rw [h.2]
      _ = 1 := by group⟩

instance invHMulAction (H : Type*) [Group H] : MulAction H (InvH H) where
  one_smul h := Subtype.ext (by
    change (1 : H) * h.1 * 1⁻¹ = h.1
    simp)
  mul_smul a b h := Subtype.ext (by
    change (a * b) * h.1 * (a * b)⁻¹ = a * (b * h.1 * b⁻¹) * a⁻¹
    group)

/-- Number of involutions in a group `H`. -/
noncomputable def invCountH (H : Type*) [Group H] : ℕ :=
  Nat.card (InvH H)

/-- Number of conjugacy classes of involutions of a group `H`. -/
noncomputable def invClassCountH (H : Type*) [Group H] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient H (InvH H))

end WreathDefs

section InvFibre

variable {H : Type*} [Group H]

@[simp] lemma subtypePerm_symm_apply_coe {X : Type*} {σ : Perm X} {p : X → Prop}
    (h : ∀ x, p (σ x) ↔ p x) (y : {x // p x}) :
    ((σ.subtypePerm h).symm y).1 = σ.symm y.1 := rfl

lemma perm_mul_self_apply' {α : Type*} {σ : Perm α} (h : σ * σ = 1) (x : α) :
    σ (σ x) = x := by
  have := DFunLike.congr_fun h x
  simpa [Equiv.Perm.mul_apply] using this

noncomputable def invFibreFixedEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (hσ : σ * σ = 1) {x : X} (hx : σ x = x) :
    InvFib H σ ≃ InvH H ×
      InvFib H (σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)) where
  toFun a := by
    refine ⟨⟨a.1 x, ?_⟩, ⟨fun y => a.1 y.1, fun y => ?_⟩⟩
    · have h := a.2 x
      have hsymm : σ.symm x = x := by simpa [hx] using Equiv.symm_apply_apply σ x
      have h1 : a.1 (σ.symm x) = a.1 x := congrArg a.1 hsymm
      rw [h1] at h
      exact h
    · have h := a.2 y.1
      simpa [subtypePerm_symm_apply_coe] using h
  invFun p := by
    refine ⟨fun z => if hz : z = x then p.1.1 else p.2.1 ⟨z, hz⟩, fun z => ?_⟩
    by_cases hz : z = x
    · rw [hz]
      have hsymm : σ.symm x = x := by simpa [hx] using Equiv.symm_apply_apply σ x
      simp [hsymm, p.1.2]
    · have hz' : σ.symm z ≠ x := by
        intro h
        have h2 : z = σ x := by
          have := congrArg σ h
          simpa using this
        exact hz (by rw [h2, hx])
      simp only [dif_neg hz, dif_neg hz']
      have h := p.2.2 ⟨z, hz⟩
      have hcoe : (σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)).symm ⟨z, hz⟩
          = ⟨σ.symm z, hz'⟩ := Subtype.ext rfl
      simpa [hcoe] using h
  left_inv := by
    intro a
    apply Subtype.ext
    funext z
    by_cases hz : z = x
    · rw [hz]; simp
    · simp [hz]
  right_inv := by
    intro p
    obtain ⟨h, a'⟩ := p
    apply Prod.ext
    · apply Subtype.ext; simp
    · apply Subtype.ext
      funext z
      simp [z.2]

noncomputable def invFibreMoveEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (hσ : σ * σ = 1) {x y : X} (hxy : σ x = y) (hne : y ≠ x) :
    InvFib H σ ≃ H ×
      InvFib H (σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y)
        (ne_ne_iff_of_moves' hσ hxy)) where
  toFun a := ⟨a.1 x, ⟨fun z => a.1 z.1, fun z => by
    have h := a.2 z.1
    simpa [subtypePerm_symm_apply_coe] using h⟩⟩
  invFun p := by
    refine ⟨fun z => if hz : z = x then p.1 else if hz2 : z = y then p.1⁻¹
        else p.2.1 ⟨z, hz, hz2⟩, fun z => ?_⟩
    have hσsymm : σ.symm = σ := inv_eq_of_mul_eq_one_right hσ
    have hyx : σ y = x := by
      have h := congrArg σ hxy
      rw [perm_mul_self_apply' hσ x] at h
      exact h.symm
    by_cases hzx : z = x
    · rw [hzx]
      have hsx : σ.symm x = y := by rw [hσsymm]; exact hxy
      simp [hsx, hne]
    · by_cases hzy : z = y
      · rw [hzy]
        have hsy : σ.symm y = x := by rw [hσsymm]; exact hyx
        simp [hsy, hne, hzx]
      · have hmem : σ.symm z ≠ x ∧ σ.symm z ≠ y := by
          rw [hσsymm]
          exact (ne_ne_iff_of_moves' hσ hxy z).mpr ⟨hzx, hzy⟩
        simp only [dif_neg hzx, dif_neg hzy, dif_neg hmem.1, dif_neg hmem.2]
        have h := p.2.2 ⟨z, hzx, hzy⟩
        have hcoe : (σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y)
            (ne_ne_iff_of_moves' hσ hxy)).symm ⟨z, hzx, hzy⟩
            = ⟨σ.symm z, hmem.1, hmem.2⟩ := Subtype.ext rfl
        simpa [hcoe] using h
  left_inv := by
    intro a
    apply Subtype.ext
    funext z
    by_cases hzx : z = x
    · rw [hzx]; simp
    · by_cases hzy : z = y
      · rw [hzy]
        have hσsymm : σ.symm = σ := inv_eq_of_mul_eq_one_right hσ
        have hσx : σ.symm x = y := by rw [hσsymm]; exact hxy
        have h1 : a.1 (σ.symm x) = a.1 y := congrArg a.1 hσx
        have h := a.2 x
        have h2 : a.1 x * a.1 y = 1 := by rw [← h1]; exact h
        have hay : a.1 y = (a.1 x)⁻¹ := eq_inv_of_mul_eq_one_right h2
        simp [hne, hay]
      · simp [hzx, hzy]
  right_inv := by
    intro p
    obtain ⟨c, a'⟩ := p
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext z
      simp [z.2.1, z.2.2]

/-- Cardinality of the involution fibre over a permutation `σ`. -/
lemma invFib_card_aux (H : Type*) [Group H] :
    ∀ (n : ℕ) (X : Type*) [Fintype X] [DecidableEq X], Fintype.card X = n →
      ∀ (σ : Perm X), σ * σ = 1 →
        Nat.card (InvFib H σ) =
          (Nat.card H) ^ (#σ.support / 2) * (invCountH H) ^ (n - #σ.support) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ _ hX σ hσ
    by_cases hn0 : n = 0
    · subst hn0
      haveI : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
      have hsupp : #σ.support = 0 := by
        have : σ.support = ∅ := by ext z; exact isEmptyElim z
        rw [this]; rfl
      haveI : Unique (InvFib H σ) :=
        { default := ⟨fun x => isEmptyElim x, fun i => isEmptyElim i⟩
          uniq := fun a => Subtype.ext (funext fun x => isEmptyElim x) }
      rw [Nat.card_unique, hsupp]
      simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hXpos : 0 < Fintype.card X := by omega
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp hXpos
      by_cases hx : σ x = x
      · let X' := {y : X // y ≠ x}
        let σ' : Perm X' := σ.subtypePerm (p := fun y => y ≠ x) (ne_iff_of_fixes' hσ hx)
        have hσ' : σ' * σ' = 1 := subtypePerm_sq_one' σ _ hσ
        have hX' : Fintype.card X' = n - 1 := by
          show Fintype.card {y : X // y ≠ x} = n - 1
          rw [card_subtype_ne x, hX]
        have hsupp' : #σ'.support = #σ.support := card_support_subtypePerm_fix hσ hx
        have ih' := ih (n - 1) (by omega) X' hX' σ' hσ'
        have hcard : Nat.card (InvFib H σ) =
            Nat.card (InvH H × InvFib H σ') :=
          Nat.card_congr (invFibreFixedEquiv σ hσ hx)
        have hsle : #σ.support ≤ n - 1 := by
          have : σ.support ⊆ Finset.univ.erase x := by
            intro z hz
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            rintro rfl
            rw [Equiv.Perm.mem_support] at hz
            exact hz hx
          calc #σ.support ≤ #(Finset.univ.erase x : Finset X) := Finset.card_le_card this
            _ = Fintype.card X - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            _ = n - 1 := by rw [hX]
        rw [hcard, Nat.card_prod, ih', hsupp']
        have hexp : n - #σ.support = (n - 1 - #σ.support) + 1 := by omega
        rw [hexp, pow_succ]
        rw [show invCountH H = Nat.card (InvH H) from rfl]
        ring
      · let y := σ x
        have hxy : σ x = y := rfl
        have hne : y ≠ x := hx
        let X'' := {z : X // z ≠ x ∧ z ≠ y}
        let σ'' : Perm X'' :=
          σ.subtypePerm (p := fun z => z ≠ x ∧ z ≠ y) (ne_ne_iff_of_moves' hσ hxy)
        have hσ'' : σ'' * σ'' = 1 := subtypePerm_sq_one' σ _ hσ
        have hX'' : Fintype.card X'' = n - 2 := by
          show Fintype.card {z : X // z ≠ x ∧ z ≠ y} = n - 2
          rw [card_subtype_ne_ne hne, hX]
        have hsupp'' : #σ''.support = #σ.support - 2 :=
          card_support_subtypePerm_move hσ hxy hne
        have ih'' := ih (n - 2) (by omega) X'' hX'' σ'' hσ''
        have hcard : Nat.card (InvFib H σ) =
            Nat.card (H × InvFib H σ'') :=
          Nat.card_congr (invFibreMoveEquiv σ hσ hxy hne)
        have hyx : σ y = x := by
          change σ (σ x) = x
          exact perm_mul_self_apply' hσ x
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
        rw [hcard, Nat.card_prod, ih'', hsupp'', hdiv]
        have hexp2 : n - 2 - (#σ.support - 2) = n - #σ.support := by omega
        rw [hexp2]
        have hk : #σ.support / 2 - 1 + 1 = #σ.support / 2 := by omega
        calc Nat.card H * (Nat.card H ^ (#σ.support / 2 - 1) * invCountH H ^ (n - #σ.support))
            = (Nat.card H * Nat.card H ^ (#σ.support / 2 - 1)) * invCountH H ^ (n - #σ.support) := by
                ring
          _ = Nat.card H ^ (#σ.support / 2) * invCountH H ^ (n - #σ.support) := by
                rw [← pow_succ', hk]

lemma invFib_card {r : ℕ} (σ : Perm (Fin r)) (hσ : σ * σ = 1) :
    Nat.card (InvFib H σ) =
      (Nat.card H) ^ (#σ.support / 2) * (invCountH H) ^ (r - #σ.support) :=
  invFib_card_aux H r (Fin r) (by simp) σ hσ

end InvFibre

section WreathInvCount

variable {H : Type*} [Group H] [Fintype H]

/-- Splitting `Wreath H r` into the permutation part and the fibre. -/
noncomputable def wreathInvEquivSigma (H : Type*) [Group H] (r : ℕ) :
    {g : Wreath H r // g * g = 1} ≃
      Σ σ : {σ : Perm (Fin r) // σ * σ = 1}, InvFib H σ.1 where
  toFun g := ⟨⟨g.1.right, ((wreath_mul_self_eq_one_iff g.1).mp g.2).1⟩,
      ⟨g.1.left, fun i => ((wreath_mul_self_eq_one_iff g.1).mp g.2).2 i⟩⟩
  invFun p := ⟨⟨p.2.1, p.1.1⟩, by
    rw [wreath_mul_self_eq_one_iff]
    exact ⟨p.1.2, p.2.2⟩⟩
  left_inv := by
    intro g
    apply Subtype.ext
    apply SemidirectProduct.ext <;> rfl
  right_inv := by
    intro p
    obtain ⟨⟨σ, hσ⟩, ⟨a, ha⟩⟩ := p
    rfl

/-- **Proposition 8.1(4)**, involution-count formula for the wreath product `H^r ⋊ S_r`. -/
theorem wreath_invCount (H : Type*) [Group H] [Fintype H] (r : ℕ) :
    Nat.card {g : Wreath H r // g * g = 1} =
      ∑ t ∈ Finset.range (r / 2 + 1),
        (if 2 * t ≤ r then
            r.factorial / (2 ^ t * t.factorial * (r - 2 * t).factorial) else 0)
          * (Nat.card H) ^ t * (invCountH H) ^ (r - 2 * t) := by
  classical
  have e : {g : Wreath H r // g * g = 1} ≃
      Σ σ : {σ : Perm (Fin r) // σ * σ = 1}, InvFib H σ.1 :=
    wreathInvEquivSigma H r
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ σ : {σ : Perm (Fin r) // σ * σ = 1},
      Nat.card (InvFib H σ.1) =
        (Nat.card H) ^ σ.1.cycleType.card *
          (invCountH H) ^ (r - 2 * σ.1.cycleType.card) := by
    intro σ
    rw [invFib_card σ.1 σ.2]
    have hsupp := support_eq_two_mul_cycleType_card σ.2
    have hdiv : #σ.1.support / 2 = σ.1.cycleType.card := by omega
    have hexp : r - #σ.1.support = r - 2 * σ.1.cycleType.card := by omega
    rw [hdiv, hexp]
  have hsum : (∑ σ : {σ : Perm (Fin r) // σ * σ = 1}, Fintype.card (InvFib H σ.1))
      = ∑ σ : {σ : Perm (Fin r) // σ * σ = 1}, Nat.card (InvFib H σ.1) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Nat.card_eq_fintype_card]
  rw [hsum, Finset.sum_congr rfl (fun σ _ => hterm σ)]
  -- group by the number `t` of transpositions
  have hfiber : ∀ σ : {σ : Perm (Fin r) // σ * σ = 1},
      σ.1.cycleType.card ∈ Finset.range (r / 2 + 1) := by
    intro σ
    simp only [Finset.mem_range]
    have hσpow : σ.1 ^ 2 = 1 := by rw [pow_two]; exact σ.2
    have := σ.1.sum_cycleType_le
    rw [Equiv.Perm.cycleType_of_pow_prime_eq_one hσpow, Multiset.sum_replicate] at this
    simp only [smul_eq_mul, Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : {σ : Perm (Fin r) // σ * σ = 1} => σ.1.cycleType.card)
    (t := Finset.range (r / 2 + 1)) (fun σ _ => hfiber σ)
    (fun σ : {σ : Perm (Fin r) // σ * σ = 1} =>
      (Nat.card H) ^ σ.1.cycleType.card *
        (invCountH H) ^ (r - 2 * σ.1.cycleType.card))]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hconst : (∑ σ ∈ (Finset.univ : Finset {σ : Perm (Fin r) // σ * σ = 1}).filter
      (fun σ => σ.1.cycleType.card = t),
      (Nat.card H) ^ σ.1.cycleType.card *
        (invCountH H) ^ (r - 2 * σ.1.cycleType.card))
      = ((Finset.univ : Finset {σ : Perm (Fin r) // σ * σ = 1}).filter
          (fun σ => σ.1.cycleType.card = t)).card *
        ((Nat.card H) ^ t * (invCountH H) ^ (r - 2 * t)) := by
    rw [Finset.sum_congr rfl (g := fun _ =>
        ((Nat.card H) ^ t * (invCountH H) ^ (r - 2 * t)))
      (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
    rw [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  have hcard : ((Finset.univ : Finset {σ : Perm (Fin r) // σ * σ = 1}).filter
      (fun σ => σ.1.cycleType.card = t)).card
      = #({σ : Perm (Fin r) | σ.cycleType = Multiset.replicate t 2} :
          Finset (Perm (Fin r))) := by
    refine Finset.card_bij
      (s := (Finset.univ : Finset {σ : Perm (Fin r) // σ * σ = 1}).filter
        (fun σ => σ.1.cycleType.card = t))
      (t := ({σ : Perm (Fin r) | σ.cycleType = Multiset.replicate t 2} :
        Finset (Perm (Fin r))))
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
  rw [hcard, card_involutions_cycleType]
  have h2t : 2 * t ≤ r := by
    simp only [Finset.mem_range] at ht
    omega
  rw [if_pos h2t]
  ring

end WreathInvCount

section WreathClass

variable {H : Type*} [Group H] {r : ℕ}

lemma wreath_conj_left_of_fixed (c g : Wreath H r) {j : Fin r} (hj : g.right j = j) :
    (c * g * c⁻¹).left (c.right j) =
      c.left (c.right j) * g.left j * (c.left (c.right j))⁻¹ := by
  rw [wreath_conj_left_apply]
  have h1 : c.right.symm (c.right j) = j := by simp
  have hτ : (c.right * g.right * c.right⁻¹).symm (c.right j) = c.right j := by
    have harg : (c.right * g.right * c.right⁻¹).symm (c.right j)
        = c.right (g.right.symm (c.right.symm (c.right j))) := by
      simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [harg, h1]
    have hgj : g.right.symm j = j := by
      have := Equiv.symm_apply_apply g.right j
      rwa [hj] at this
    rw [hgj]
  rw [h1, hτ]

lemma wreath_conj_right_fixed_iff (c g : Wreath H r) (j : Fin r) :
    (c * g * c⁻¹).right j = j ↔ g.right (c.right.symm j) = c.right.symm j := by
  rw [wreath_conj_right_apply]
  constructor
  · intro h
    have := congrArg c.right.symm h
    simpa [Equiv.Perm.mul_apply] using this
  · intro h
    simp [Equiv.Perm.mul_apply, h]

/-- Multiset of conjugacy classes of the values at the fixed points of `g.right`. -/
noncomputable def fixedClasses (g : Wreath H r) : Multiset (ConjClasses H) :=
  (Finset.univ : Finset {i : Fin r // g.right i = i}).val.map
    (fun i => ConjClasses.mk (g.left i.1))

lemma fixedClasses_conj (c g : Wreath H r) :
    fixedClasses (c * g * c⁻¹) = fixedClasses g := by
  classical
  rw [Multiset.ext]
  intro a
  unfold fixedClasses
  rw [Multiset.count_map, Multiset.count_map]
  let S : Finset {i : Fin r // (c * g * c⁻¹).right i = i} :=
    Finset.univ.filter (fun i => ConjClasses.mk ((c * g * c⁻¹).left i.1) = a)
  let T : Finset {i : Fin r // g.right i = i} :=
    Finset.univ.filter (fun i => ConjClasses.mk (g.left i.1) = a)
  have hS : #S = #T := by
    refine Finset.card_bij
      (fun i _ => (⟨c.right.symm i.1,
        (wreath_conj_right_fixed_iff c g i.1).mp i.2⟩ : {i : Fin r // g.right i = i}))
      ?_ ?_ ?_
    · intro i hi
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hfix : g.right (c.right.symm i.1) = c.right.symm i.1 :=
        (wreath_conj_right_fixed_iff c g i.1).mp i.2
      have hconj : ConjClasses.mk (g.left (c.right.symm i.1)) =
          ConjClasses.mk ((c * g * c⁻¹).left i.1) := by
        apply ConjClasses.mk_eq_mk_iff_isConj.mpr
        apply isConj_iff.mpr
        refine ⟨c.left i.1, ?_⟩
        have h := wreath_conj_left_of_fixed c g hfix
        have h' : c.right (c.right.symm i.1) = i.1 := by simp
        rw [h'] at h
        exact h.symm
      rw [hconj]
      exact hi
    · intro i₁ _ i₂ _ h
      exact Subtype.ext (c.right.symm.injective (congrArg Subtype.val h))
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨c.right j.1, ?_⟩, ?_, ?_⟩
      · rw [wreath_conj_right_fixed_iff c g (c.right j.1)]
        simpa using j.2
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := wreath_conj_left_of_fixed c g j.2
        rw [h]
        exact (ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_iff.mpr ⟨c.left (c.right j.1), rfl⟩)).symm.trans hj
      · exact Subtype.ext (by simp)
  have hSm : Multiset.card (Finset.univ.val.filter fun i :
      {i : Fin r // (c * g * c⁻¹).right i = i} =>
        a = ConjClasses.mk ((c * g * c⁻¹).left i.1)) = #S := by
    rw [← Finset.filter_val (s := Finset.univ) (p := fun i :
      {i : Fin r // (c * g * c⁻¹).right i = i} =>
        a = ConjClasses.mk ((c * g * c⁻¹).left i.1)), ← Finset.card_def]
    congr 1
    ext i
    simp [S, eq_comm]
  have hTm : Multiset.card (Finset.univ.val.filter fun i :
      {i : Fin r // g.right i = i} => a = ConjClasses.mk (g.left i.1)) = #T := by
    rw [← Finset.filter_val (s := Finset.univ) (p := fun i :
      {i : Fin r // g.right i = i} => a = ConjClasses.mk (g.left i.1)), ← Finset.card_def]
    congr 1
    ext i
    simp [T, eq_comm]
  rw [hSm, hTm, hS]

/-- Extend a permutation of a decidable subtype to the whole type, fixing the rest. -/
noncomputable def permExtendSubtype {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (e : Perm {x // p x}) : Perm α where
  toFun x := if h : p x then (e ⟨x, h⟩).1 else x
  invFun x := if h : p x then (e.symm ⟨x, h⟩).1 else x
  left_inv := by
    intro x
    by_cases h : p x
    · have he : p (e ⟨x, h⟩).1 := (e ⟨x, h⟩).2
      simp only [dif_pos h, dif_pos he]
      have hsub : (⟨(e ⟨x, h⟩).1, he⟩ : {x // p x}) = e ⟨x, h⟩ := Subtype.ext rfl
      rw [hsub]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, h⟩)
    · simp [h]
  right_inv := by
    intro x
    by_cases h : p x
    · have he : p (e.symm ⟨x, h⟩).1 := (e.symm ⟨x, h⟩).2
      simp only [dif_pos h, dif_pos he]
      have hsub : (⟨(e.symm ⟨x, h⟩).1, he⟩ : {x // p x}) = e.symm ⟨x, h⟩ := Subtype.ext rfl
      rw [hsub]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, h⟩)
    · simp [h]

lemma permExtendSubtype_apply_of_pos {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (e : Perm {x // p x}) {x : α} (h : p x) :
    permExtendSubtype p e x = (e ⟨x, h⟩).1 := by
  simp [permExtendSubtype, h]

lemma permExtendSubtype_apply_of_neg {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (e : Perm {x // p x}) {x : α} (h : ¬ p x) :
    permExtendSubtype p e x = x := by
  simp [permExtendSubtype, h]

/-- From equality of the multisets of values of `f` and `g` on finite types, extract a
value-preserving equivalence. -/
lemma exists_equiv_of_multiset_map_eq {X Y α : Type*} [Fintype X] [Fintype Y] [DecidableEq α]
    (f : X → α) (g : Y → α)
    (h : (Finset.univ.val.map f) = (Finset.univ.val.map g)) :
    ∃ e : X ≃ Y, ∀ x, f x = g (e x) := by
  classical
  have hcount : ∀ a, Fintype.card {x : X // f x = a} = Fintype.card {y : Y // g y = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hc := congrArg (fun m : Multiset α => Multiset.count a m) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    have h1 : Finset.card (Finset.univ.filter (fun x : X => f x = a))
        = Multiset.card (Finset.univ.val.filter (fun x : X => a = f x)) := by
      rw [← Finset.filter_val (s := Finset.univ) (p := fun x : X => a = f x), ← Finset.card_def]
      congr 1
      ext x
      simp [eq_comm]
    have h2 : Finset.card (Finset.univ.filter (fun y : Y => g y = a))
        = Multiset.card (Finset.univ.val.filter (fun y : Y => a = g y)) := by
      rw [← Finset.filter_val (s := Finset.univ) (p := fun y : Y => a = g y), ← Finset.card_def]
      congr 1
      ext y
      simp [eq_comm]
    rw [h1, h2]
    exact hc
  let eFib (a : α) : {x : X // f x = a} ≃ {y : Y // g y = a} :=
    Fintype.equivOfCardEq (hcount a)
  let Φe : X ≃ Σ a : α, {y : Y // g y = a} :=
    (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight eFib)
  refine ⟨Φe.trans (Equiv.sigmaFiberEquiv g), ?_⟩
  intro x
  have hz := (Φe x).2.2
  have h1 : (Φe x).1 = f x := rfl
  change f x = g ((Equiv.sigmaFiberEquiv g) (Φe x))
  change f x = g ((Φe x).2.1)
  rw [← h1]
  exact hz.symm

lemma wreath_fixed_left_pair {g : Wreath H r} (hg : g * g = 1) (i : Fin r) :
    g.left (g.right i) = (g.left i)⁻¹ :=
  eq_inv_of_mul_eq_one_right (wreath_sq_left_apply hg i)

/-- **Conjugacy classification for involutions in the wreath product `H^r ⋊ S_r`**:
two involutions are conjugate iff their permutation parts have the same cycle type and
the multisets of conjugacy classes of their values at the fixed points agree. -/
theorem wreath_conj_iff {g h : Wreath H r} (hg : g * g = 1) (hh : h * h = 1) :
    (∃ c : Wreath H r, c * g * c⁻¹ = h) ↔
      g.right.cycleType = h.right.cycleType ∧ fixedClasses g = fixedClasses h := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [wreath_conj_right_apply, Equiv.Perm.cycleType_conj]
    · exact (fixedClasses_conj c g).symm
  · rintro ⟨hcyc, hfc⟩
    classical
    have hσ : g.right * g.right = 1 := wreath_sq_right hg
    have hτ : h.right * h.right = 1 := wreath_sq_right hh
    have hσinv : ∀ i, g.right (g.right i) = i := wreath_right_involutive hg
    have hτinv : ∀ i, h.right (h.right i) = i := wreath_right_involutive hh
    have hσsymm : g.right.symm = g.right := inv_eq_of_mul_eq_one_right hσ
    obtain ⟨π0, hπ0⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hcyc)
    -- hπ0 : π0 * g.right * π0⁻¹ = h.right
    let Fg := {i : Fin r // g.right i = i}
    let Fh := {i : Fin r // h.right i = i}
    have hhformula : ∀ x : Fin r, h.right x = π0 (g.right (π0.symm x)) := by
      intro x
      rw [← hπ0]
      simp [Equiv.Perm.mul_apply]
    let π0F : Fg → Fh := fun j => ⟨π0 j.1, by
      have h := hhformula (π0 j.1)
      rw [h, Equiv.symm_apply_apply, j.2]⟩
    let π0FInv : Fh → Fg := fun i => ⟨π0.symm i.1, by
      have h := hhformula i.1
      have h3 : π0 (g.right (π0.symm i.1)) = i.1 := by rw [← h, i.2]
      have := congrArg π0.symm h3
      simpa using this⟩
    let π0FEquiv : Fg ≃ Fh :=
      { toFun := π0F
        invFun := π0FInv
        left_inv := fun j => Subtype.ext (by simp [π0F, π0FInv])
        right_inv := fun i => Subtype.ext (by simp [π0F, π0FInv]) }
    -- value-preserving equivalence of fixed point sets
    have hmap : (Finset.univ : Finset Fg).val.map (fun j => ConjClasses.mk (g.left j.1)) =
        (Finset.univ : Finset Fh).val.map (fun i => ConjClasses.mk (h.left i.1)) := by
      simpa [fixedClasses, Fg, Fh] using hfc
    obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq
      (fun j : Fg => ConjClasses.mk (g.left j.1))
      (fun i : Fh => ConjClasses.mk (h.left i.1)) hmap
    -- adjust π0 by a permutation of the fixed points
    let δ : Perm Fg := e.trans π0FEquiv.symm
    let ρ : Perm (Fin r) := permExtendSubtype (p := fun i => g.right i = i) δ
    have hρ_pos : ∀ x (hx : g.right x = x), ρ x = (δ ⟨x, hx⟩).1 := by
      intro x hx
      exact permExtendSubtype_apply_of_pos (p := fun i => g.right i = i) δ hx
    have hρ_neg : ∀ x, ¬ g.right x = x → ρ x = x := by
      intro x hx
      exact permExtendSubtype_apply_of_neg (p := fun i => g.right i = i) δ hx
    have hρ_mem : ∀ x, g.right x = x → g.right (ρ x) = ρ x := by
      intro x hx
      rw [hρ_pos x hx]
      exact (δ ⟨x, hx⟩).2
    have hρ_comm : ∀ x, ρ (g.right x) = g.right (ρ x) := by
      intro x
      by_cases hx : g.right x = x
      · rw [hx]
        exact (hρ_mem x hx).symm
      · have hσx_ne : ¬ g.right (g.right x) = g.right x := by
          intro h
          apply hx
          have h2 := congrArg g.right h
          rwa [hσinv (g.right x), hσinv x] at h2
        rw [hρ_neg x hx, hρ_neg (g.right x) hσx_ne]
    let π : Perm (Fin r) := π0 * ρ
    have hπ_conj : π * g.right * π⁻¹ = h.right := by
      have hcomm : ρ * g.right = g.right * ρ := by
        apply Equiv.ext
        intro x
        simpa [Equiv.Perm.mul_apply] using hρ_comm x
      have hρconj : ρ * g.right * ρ⁻¹ = g.right := by
        rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
      calc π * g.right * π⁻¹ = π0 * (ρ * g.right * ρ⁻¹) * π0⁻¹ := by
            simp only [π]; group
        _ = π0 * g.right * π0⁻¹ := by rw [hρconj]
        _ = h.right := hπ0
    have hπ_on_Fg : ∀ j (hj : g.right j = j),
        π j = (e ⟨j, hj⟩).1 := by
      intro j hj
      have hρ : ρ j = (δ ⟨j, hj⟩).1 := hρ_pos j hj
      have hδ : δ ⟨j, hj⟩ = π0FEquiv.symm (e ⟨j, hj⟩) := rfl
      have hδval : (δ ⟨j, hj⟩).1 = π0.symm (e ⟨j, hj⟩).1 := by
        rw [hδ]
        rfl
      simp only [π, Equiv.Perm.mul_apply, hρ, hδval]
      simp
    -- conjugators at fixed points
    have hconj_fixed : ∀ j : Fin r, g.right j = j →
        ∃ c : H, c * g.left j * c⁻¹ = h.left (π j) := by
      intro j hj
      have hcl := he ⟨j, hj⟩
      have hπj : π j = (e ⟨j, hj⟩).1 := hπ_on_Fg j hj
      rw [← hπj] at hcl
      exact isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcl)
    -- define the coordinate conjugators
    let efun : Fin r → H := fun j =>
      if hj : g.right j = j then Classical.choose (hconj_fixed j hj)
      else if hlt : j < g.right j then 1
      else (h.left (π (g.right j)))⁻¹ * g.left (g.right j)
    have hefun_fixed : ∀ j (hj : g.right j = j),
        efun j * g.left j * (efun j)⁻¹ = h.left (π j) := by
      intro j hj
      simp only [efun, dif_pos hj]
      exact Classical.choose_spec (hconj_fixed j hj)
    have he_key : ∀ j, h.left (π j) = efun j * g.left j * (efun (g.right j))⁻¹ := by
      intro j
      by_cases hj : g.right j = j
      · have h1 := hefun_fixed j hj
        have h2 : efun (g.right j) = efun j := by rw [hj]
        rw [h2]
        exact h1.symm
      · by_cases hlt : j < g.right j
        · have hk_ne : g.right (g.right j) ≠ g.right j := by
            rw [hσinv j]; exact fun h => hj h.symm
          have hk_not_lt : ¬ g.right j < g.right (g.right j) := by
            rw [hσinv j]; omega
          have hej : efun j = 1 := by simp [efun, hj, hlt]
          have hek : efun (g.right j) = (h.left (π j))⁻¹ * g.left j := by
            simp only [efun]
            rw [dif_neg hk_ne, dif_neg hk_not_lt, hσinv j]
          rw [hej, hek, one_mul]
          -- a * (b⁻¹ * a)⁻¹ = b
          rw [mul_inv_rev]
          simp only [inv_inv]
          group
        · have hklt : g.right j < j := by
            rcases lt_trichotomy (g.right j) j with h | h | h
            · exact h
            · exact absurd h hj
            · exact absurd h hlt
          have hk_ne : g.right (g.right j) ≠ g.right j := by
            rw [hσinv j]; exact fun h => hj h.symm
          have hk_lt : g.right j < g.right (g.right j) := by
            rw [hσinv j]; exact hklt
          have hej : efun j = (h.left (π (g.right j)))⁻¹ * g.left (g.right j) := by
            simp only [efun]
            rw [dif_neg hj, dif_neg hlt]
          have hek : efun (g.right j) = 1 := by
            simp only [efun]
            rw [dif_neg hk_ne, dif_pos hk_lt]
          rw [hej, hek, inv_one, mul_one]
          -- h.left (π j) = (b_k⁻¹ * a_k) * a_j
          have hleftj : h.left (π j) = (h.left (π (g.right j)))⁻¹ := by
            have := wreath_sq_left_apply hh (π (g.right j))
            have harg : h.right (π (g.right j)) = π j := by
              rw [← hπ_conj]
              simp [Equiv.Perm.mul_apply, hσinv j]
            rw [harg] at this
            exact eq_inv_of_mul_eq_one_right this
          have hprod : g.left (g.right j) * g.left j = 1 := by
            have := wreath_sq_left_apply hg (g.right j)
            rwa [hσinv j] at this
          rw [hleftj, mul_assoc, hprod, mul_one]
    refine ⟨⟨fun i => efun (π.symm i), π⟩, ?_⟩
    apply wreath_ext_iff.mpr
    constructor
    · funext i
      have hleft_eval : ∀ j,
          ((⟨fun i => efun (π.symm i), π⟩ : Wreath H r) * g *
            (⟨fun i => efun (π.symm i), π⟩ : Wreath H r)⁻¹).left (π j) = h.left (π j) := by
        intro j
        rw [wreath_conj_left_apply]
        have hc1 : (⟨fun i => efun (π.symm i), π⟩ : Wreath H r).left (π j) = efun j := by simp
        have hc2 : (⟨fun i => efun (π.symm i), π⟩ : Wreath H r).left
            ((π * g.right * π⁻¹).symm (π j)) = efun (g.right j) := by
          have harg : (π * g.right * π⁻¹).symm (π j) = π (g.right j) := by
            simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_symm, hσsymm]
          rw [harg]
          simp
        rw [hc1, hc2]
        have hsymm : π.symm (π j) = j := by simp
        rw [hsymm]
        exact (he_key j).symm
      have := hleft_eval (π.symm i)
      simpa using this
    · change π * g.right * π⁻¹ = h.right
      exact hπ_conj

end WreathClass

section WreathClassCount

variable {H : Type*} [Group H] {r : ℕ}

lemma multiset_map_univ_equiv' {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : β → γ) :
    (Finset.univ : Finset α).val.map (fun a => f (e a)) =
      (Finset.univ : Finset β).val.map f := by
  have h := Finset.map_univ_equiv (f := e)
  have hv := congrArg Finset.val h
  rw [Finset.map_val] at hv
  rw [← hv, Multiset.map_map]
  rfl

lemma multiset_map_fin_get {α : Type*} (l : List α) :
    (Finset.univ : Finset (Fin l.length)).val.map (fun k : Fin l.length => l.get k) =
      (l : Multiset α) := by
  rw [Finset.val_univ_fin]
  simp only [Multiset.map_coe]
  rw [← List.ofFn_eq_map, List.ofFn_get]

/-- Conjugacy classes of `H` that contain an involution. -/
abbrev InvClass (H : Type*) [Group H] :=
  {C : ConjClasses H // ∃ h : H, h * h = 1 ∧ ConjClasses.mk h = C}

/-- The number of involution conjugacy classes equals the number of `InvClass H`. -/
theorem invClassCountH_eq_card (H : Type*) [Group H] :
    invClassCountH H = Nat.card (InvClass H) := by
  classical
  unfold invClassCountH
  refine Nat.card_congr ?_
  let Φ : InvH H → InvClass H := fun h => ⟨ConjClasses.mk h.1, ⟨h.1, h.2, rfl⟩⟩
  have hΦsurj : Function.Surjective Φ := by
    intro C
    obtain ⟨h, hh, hC⟩ := C.2
    refine ⟨⟨h, hh⟩, Subtype.ext ?_⟩
    exact hC
  have hΦ : Quotient (MulAction.orbitRel H (InvH H)) ≃ InvClass H := by
    refine Equiv.ofBijective (Quotient.lift Φ ?_) ⟨?_, ?_⟩
    · intro a b hab
      have hab' : a ∈ MulAction.orbit H b := hab
      rw [MulAction.mem_orbit_iff] at hab'
      obtain ⟨c, hc⟩ := hab'
      apply Subtype.ext
      change ConjClasses.mk a.1 = ConjClasses.mk b.1
      have hval : a.1 = c * b.1 * c⁻¹ := (congrArg Subtype.val hc).symm
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c⁻¹, by rw [hval]; group⟩)
    · intro x y hxy
      revert hxy
      refine Quotient.inductionOn₂ x y ?_
      intro a b hxy
      have hxy' : ConjClasses.mk a.1 = ConjClasses.mk b.1 := by
        have := congrArg (fun z : InvClass H => z.1) hxy
        simpa [Φ] using this
      have hconj : IsConj a.1 b.1 := ConjClasses.mk_eq_mk_iff_isConj.mp hxy'
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      apply Quotient.sound
      refine ⟨c⁻¹, ?_⟩
      apply Subtype.ext
      show c⁻¹ * b.1 * (c⁻¹)⁻¹ = a.1
      rw [inv_inv, ← hc]
      group
    · intro C
      obtain ⟨x, hx⟩ := hΦsurj C
      exact ⟨Quotient.mk'' x, hx⟩
  exact hΦ

/-- Fixed points of an involution on `Fin r`. -/
lemma card_fixed_perm_wreath (σ : Perm (Fin r)) (hσ : σ * σ = 1) :
    #(Finset.univ.filter fun i => σ i = i) = r - 2 * σ.cycleType.card := by
  classical
  have hσpow : σ ^ 2 = 1 := by simpa [pow_two] using hσ
  have hsupp := support_eq_two_mul_cycleType_card hσpow
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r))) (p := fun i => σ i = i)
  have hnot : (Finset.univ.filter fun i => ¬ σ i = i) = σ.support := by
    ext i; simp [Equiv.Perm.mem_support]
  have hcarduniv : #(Finset.univ : Finset (Fin r)) = r := by simp
  rw [hnot, hcarduniv, hsupp] at hsum
  omega

/-- Involutions in `Wreath H r`. -/
abbrev WreathInv (H : Type*) [Group H] (r : ℕ) := {g : Wreath H r // g * g = 1}

instance wreathInvSMul (H : Type*) [Group H] (r : ℕ) : SMul (Wreath H r) (WreathInv H r) where
  smul c g := ⟨c * g.1 * c⁻¹, by
    calc c * g.1 * c⁻¹ * (c * g.1 * c⁻¹) = c * (g.1 * g.1) * c⁻¹ := by group
      _ = c * 1 * c⁻¹ := by rw [g.2]
      _ = 1 := by group⟩

instance wreathInvMulAction (H : Type*) [Group H] (r : ℕ) :
    MulAction (Wreath H r) (WreathInv H r) where
  one_smul g := Subtype.ext (by
    change (1 : Wreath H r) * g.1 * 1⁻¹ = g.1
    simp)
  mul_smul a b g := Subtype.ext (by
    change (a * b) * g.1 * (a * b)⁻¹ = a * (b * g.1 * b⁻¹) * a⁻¹
    group)

/-- Number of conjugacy classes of involutions in `Wreath H r`. -/
noncomputable def wreathInvClassCount (H : Type*) [Group H] (r : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Wreath H r) (WreathInv H r))

lemma wreath_fixed_left_sq {g : Wreath H r} (hg : g * g = 1) {i : Fin r}
    (hi : g.right i = i) : g.left i * g.left i = 1 := by
  have h := wreath_sq_left_apply hg i
  have h1 : g.left (g.right i) = g.left i := congrArg g.left hi
  rwa [h1] at h

/-- Multiset of involution conjugacy classes at the fixed points of an involution. -/
noncomputable def fixedClassesInv (g : Wreath H r) (hg : g * g = 1) : Multiset (InvClass H) :=
  (Finset.univ : Finset {i : Fin r // g.right i = i}).val.map
    (fun i => (⟨ConjClasses.mk (g.left i.1),
      ⟨g.left i.1, wreath_fixed_left_sq hg i.2, rfl⟩⟩ : InvClass H))

lemma fixedClassesInv_val {g : Wreath H r} (hg : g * g = 1) :
    (fixedClassesInv g hg).map Subtype.val = fixedClasses g := by
  unfold fixedClassesInv fixedClasses
  rw [Multiset.map_map]
  rfl

/-- Class data of an involution: the number of transpositions and the multiset of
involution classes at the fixed points. -/
abbrev WreathClassData (H : Type*) [Group H] (r : ℕ) :=
  {p : ℕ × Multiset (InvClass H) // 2 * p.1 ≤ r ∧ Multiset.card p.2 = r - 2 * p.1}

noncomputable def wreathInvData (x : WreathInv H r) : WreathClassData H r := by
  classical
  let t := x.1.right.cycleType.card
  have ht : 2 * t ≤ r := by
    have hσpow : x.1.right ^ 2 = 1 := by
      rw [pow_two]; exact wreath_sq_right x.2
    have hsupp := support_eq_two_mul_cycleType_card hσpow
    have hle : #x.1.right.support ≤ r := by
      simpa using Finset.card_le_univ x.1.right.support
    omega
  have hcard : Multiset.card (fixedClassesInv x.1 x.2) = r - 2 * t := by
    unfold fixedClassesInv
    rw [Multiset.card_map]
    have h1 : (Finset.univ : Finset {i : Fin r // x.1.right i = i}).card =
        r - 2 * t := by
      rw [Finset.card_univ, Fintype.card_subtype]
      exact card_fixed_perm_wreath x.1.right (wreath_sq_right x.2)
    rw [← Finset.card_def]
    exact h1
  exact ⟨(t, fixedClassesInv x.1 x.2), ht, hcard⟩

noncomputable def wreathInvClassToData (H : Type*) [Group H] (r : ℕ) :
    MulAction.orbitRel.Quotient (Wreath H r) (WreathInv H r) → WreathClassData H r := by
  classical
  refine Quotient.lift (fun x => wreathInvData x) ?_
  intro x y hrel
  have hrel' : x ∈ MulAction.orbit (Wreath H r) y := hrel
  rw [MulAction.mem_orbit_iff] at hrel'
  obtain ⟨c, hc⟩ := hrel'
  have hxeq : x.1 = c * y.1 * c⁻¹ := (congrArg Subtype.val hc).symm
  have hcyc : x.1.right.cycleType = y.1.right.cycleType := by
    rw [hxeq, wreath_conj_right_apply, Equiv.Perm.cycleType_conj]
  have hfc : fixedClasses x.1 = fixedClasses y.1 := by
    rw [hxeq, fixedClasses_conj]
  have hfcInv : fixedClassesInv x.1 x.2 = fixedClassesInv y.1 y.2 := by
    apply Multiset.map_injective Subtype.val_injective
    rw [fixedClassesInv_val, fixedClassesInv_val, hfc]
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Multiset.card hcyc
  · exact hfcInv

theorem wreathInvClassToData_injective (H : Type*) [Group H] (r : ℕ) :
    Function.Injective (wreathInvClassToData H r) := by
  classical
  intro x y hxy
  revert hxy
  refine Quotient.inductionOn₂ x y ?_
  intro a b hab
  have hdata : (a.1.right.cycleType.card, fixedClassesInv a.1 a.2) =
      (b.1.right.cycleType.card, fixedClassesInv b.1 b.2) := by
    have := congrArg Subtype.val hab
    simpa [wreathInvClassToData, wreathInvData] using this
  have ht : a.1.right.cycleType.card = b.1.right.cycleType.card := congrArg Prod.fst hdata
  have hfcInv : fixedClassesInv a.1 a.2 = fixedClassesInv b.1 b.2 := congrArg Prod.snd hdata
  have hfc : fixedClasses a.1 = fixedClasses b.1 := by
    have := congrArg (Multiset.map Subtype.val) hfcInv
    simpa [fixedClassesInv_val] using this
  have hcyc : a.1.right.cycleType = b.1.right.cycleType := by
    have h1 := cycleType_involution (n := r) (σ := a.1.right)
      (by simpa [pow_two] using wreath_sq_right a.2)
    have h2 := cycleType_involution (n := r) (σ := b.1.right)
      (by simpa [pow_two] using wreath_sq_right b.2)
    rw [h1, h2, ht]
  obtain ⟨c, hc⟩ := (wreath_conj_iff a.2 b.2).mpr ⟨hcyc, hfc⟩
  apply Quotient.sound
  refine ⟨c⁻¹, ?_⟩
  apply Subtype.ext
  show c⁻¹ * b.1 * (c⁻¹)⁻¹ = a.1
  rw [inv_inv, ← hc]
  group

theorem wreathInvClassToData_surjective (H : Type*) [Group H] [Fintype H] (r : ℕ) :
    Function.Surjective (wreathInvClassToData H r) := by
  classical
  intro z
  obtain ⟨⟨t, s⟩, h2t, hcard⟩ := z
  have hsum : (Multiset.replicate t 2).sum ≤ Fintype.card (Fin r) := by
    simp [Multiset.sum_replicate]; omega
  have h2 : ∀ a ∈ (Multiset.replicate t 2 : Multiset ℕ), 2 ≤ a := by
    intro a ha
    have := Multiset.eq_of_mem_replicate ha
    omega
  obtain ⟨σ, hσcyc⟩ :=
    (Equiv.Perm.exists_with_cycleType_iff (α := Fin r)).mpr ⟨hsum, h2⟩
  have hσsq : σ * σ = 1 := by
    have := involution_of_cycleType hσcyc
    simpa [pow_two] using this
  let F := {i : Fin r // σ i = i}
  have hcardF : Fintype.card F = s.card := by
    rw [Fintype.card_subtype, card_fixed_perm_wreath σ hσsq, hσcyc, hcard]
    simp
  let l : List (InvClass H) := s.toList
  have hlen : l.length = Fintype.card F := by
    rw [hcardF, Multiset.length_toList]
  let eL : Fin l.length ≃ F :=
    Fintype.equivOfCardEq (α := Fin l.length) (β := F) (by rw [Fintype.card_fin]; exact hlen)
  let rep : InvClass H → H := fun C => Classical.choose C.2
  have rep_sq : ∀ C, rep C * rep C = 1 := fun C => (Classical.choose_spec C.2).1
  have rep_mk : ∀ C, ConjClasses.mk (rep C) = C.1 := fun C => (Classical.choose_spec C.2).2
  let a : Fin r → H := fun i =>
    if hi : σ i = i then rep (l.get (eL.symm ⟨i, hi⟩)) else 1
  let g : Wreath H r := ⟨a, σ⟩
  have hg : g * g = 1 := by
    rw [wreath_mul_self_eq_one_iff]
    refine ⟨hσsq, fun i => ?_⟩
    have hσsymm : σ.symm = σ := inv_eq_of_mul_eq_one_right hσsq
    simp only [g]
    rw [hσsymm]
    by_cases hi : σ i = i
    · have h1 : a i = rep (l.get (eL.symm ⟨i, hi⟩)) := by simp [a, hi]
      have h2 : a (σ i) = a i := by rw [hi]
      rw [h2, h1, rep_sq]
    · have hσi_ne : ¬ σ (σ i) = σ i := by
        intro h
        exact hi (σ.injective h)
      simp [a, hi, hσi_ne]
  have hfixed : fixedClassesInv g hg = s := by
    have hclass : ∀ i : F,
        (⟨ConjClasses.mk (a i.1),
          ⟨a i.1, wreath_fixed_left_sq hg (by simpa [g] using i.2), rfl⟩⟩ : InvClass H) = l.get (eL.symm i) := by
      intro i
      apply Subtype.ext
      change ConjClasses.mk (a i.1) = (l.get (eL.symm i)).1
      have hai : a i.1 = rep (l.get (eL.symm i)) := by simp [a, i.2]
      rw [hai]
      exact rep_mk _
    have h1 : (Finset.univ : Finset F).val.map (fun i : F =>
        (⟨ConjClasses.mk (a i.1),
          ⟨a i.1, wreath_fixed_left_sq hg (by simpa [g] using i.2), rfl⟩⟩ : InvClass H)) =
        (Finset.univ : Finset F).val.map (fun i : F => l.get (eL.symm i)) := by
      refine Multiset.map_congr rfl fun i _ => hclass i
    show (Finset.univ : Finset {i : Fin r // g.right i = i}).val.map _ = s
    change (Finset.univ : Finset F).val.map (fun i : F =>
        (⟨ConjClasses.mk (a i.1),
          ⟨a i.1, wreath_fixed_left_sq hg (by simpa [g] using i.2), rfl⟩⟩ : InvClass H)) = s
    rw [h1]
    rw [multiset_map_univ_equiv' eL.symm (fun k : Fin l.length => l.get k)]
    rw [multiset_map_fin_get l]
    exact Multiset.coe_toList s
  refine ⟨Quotient.mk'' (⟨g, hg⟩ : WreathInv H r), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change g.right.cycleType.card = t
    show σ.cycleType.card = t
    rw [hσcyc]; simp
  · exact hfixed

/-- **Proposition 8.1(4)**, conjugacy-class count for the wreath product `H^r ⋊ S_r`:
with `c_1` the number of involution classes of `H`, the number of conjugacy classes of
involutions of `H^r ⋊ S_r` is `∑_t choose(c_1 + r - 2t - 1, r - 2t)`. -/
theorem wreath_invClassCount (H : Type*) [Group H] [Fintype H] (r : ℕ) :
    wreathInvClassCount H r =
      ∑ t ∈ Finset.range (r / 2 + 1),
        Nat.choose (invClassCountH H + (r - 2 * t) - 1) (r - 2 * t) := by
  classical
  have eQ : MulAction.orbitRel.Quotient (Wreath H r) (WreathInv H r) ≃
      WreathClassData H r :=
    Equiv.ofBijective _ ⟨wreathInvClassToData_injective H r,
      wreathInvClassToData_surjective H r⟩
  unfold wreathInvClassCount
  rw [Nat.card_congr eQ]
  have eD : WreathClassData H r ≃
      Σ t : Fin (r / 2 + 1), Sym (InvClass H) (r - 2 * t.1) :=
  { toFun := fun p => ⟨⟨p.1.1, by have := p.2.1; omega⟩,
      ⟨p.1.2, p.2.2⟩⟩
    invFun := fun q => ⟨(q.1.1, q.2.1), by
      have hq := q.1.2
      exact ⟨by omega, q.2.2⟩⟩
    left_inv := fun p => by apply Subtype.ext; rfl
    right_inv := fun q => rfl }
  rw [Nat.card_congr eD, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcardInv : Fintype.card (InvClass H) = invClassCountH H := by
    rw [← Nat.card_eq_fintype_card]
    exact (invClassCountH_eq_card H).symm
  have hterm : ∀ t : Fin (r / 2 + 1),
      Fintype.card (Sym (InvClass H) (r - 2 * t.1)) =
        Nat.choose (invClassCountH H + (r - 2 * t.1) - 1) (r - 2 * t.1) := by
    intro t
    rw [Sym.card_sym_eq_choose, hcardInv]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun t : ℕ => Nat.choose (invClassCountH H + (r - 2 * t) - 1) (r - 2 * t))]

/-- **Proposition 8.1(4)**, numerical values for `H = W(E_8)`: if a finite group `H` has
`|H| = 696729600`, `I_1 = 199952` involutions and `c_1 = 10` involution classes, then the
involution counts are `I_1 = 199952`, `I_2 = 40677531904`, `I_3 = 8412178813227008` and
the class counts are `c_1 = 10`, `c_2 = 56`, `c_3 = 230`, `c_4 = 771`. -/
theorem prop_8_1_E8_values (H : Type*) [Group H] [Fintype H]
    (hcard : Nat.card H = 696729600) (hI : invCountH H = 199952)
    (hc : invClassCountH H = 10) :
    Nat.card {g : Wreath H 1 // g * g = 1} = 199952 ∧
    Nat.card {g : Wreath H 2 // g * g = 1} = 40677531904 ∧
    Nat.card {g : Wreath H 3 // g * g = 1} = 8412178813227008 ∧
    wreathInvClassCount H 1 = 10 ∧
    wreathInvClassCount H 2 = 56 ∧
    wreathInvClassCount H 3 = 230 ∧
    wreathInvClassCount H 4 = 771 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wreath_invCount, hcard, hI]; norm_num
  · rw [wreath_invCount, hcard, hI]; norm_num [Finset.sum_range_succ]
  · rw [wreath_invCount, hcard, hI]; norm_num [Finset.sum_range_succ]
  · rw [wreath_invClassCount, hc]; norm_num
  · rw [wreath_invClassCount, hc]; norm_num [Finset.sum_range_succ]; decide
  · rw [wreath_invClassCount, hc]; norm_num [Finset.sum_range_succ]; decide
  · rw [wreath_invClassCount, hc]; norm_num [Finset.sum_range_succ]; decide

end WreathClassCount

section Prop813Abstract

/-- Abstract form of the `E_7, E_8` case of Proposition 8.1(3): when `Q` is trivial,
the Aut-lift extension has a unique section. -/
theorem card_sections_of_subsingleton_Q (G Q : Type*) [Group G] [Group Q]
    [Fintype G] [Fintype Q] [Subsingleton Q] (π : G →* Q) :
    Fintype.card (SectionSet π) = 1 := by
  classical
  haveI : Unique (SectionSet π) :=
    { default := ⟨1, fun q => by
        have hq : q = 1 := Subsingleton.elim q 1
        rw [hq]
        exact π.map_one⟩
      uniq := fun s => by
        apply Subtype.ext
        ext q
        have hq : q = 1 := Subsingleton.elim q 1
        rw [hq]
        simp }
  exact Fintype.card_unique

/-- Abstract form of the `E_6` case of Proposition 8.1(3): for the model
`O(E_6) = W(E_6) × ⟨-I⟩`, sections of `snd : W × C_2 → C_2` are the involutions of `W`. -/
theorem card_sections_prodC2_group (W : Type*) [Group W] :
    Nat.card (SectionSet (MonoidHom.snd W ℤˣ)) = invCountH W := by
  classical
  have e1 := sectionEquivInv (MonoidHom.snd W ℤˣ)
  have e2 : {g : W × ℤˣ // g * g = 1 ∧ MonoidHom.snd W ℤˣ g = -1} ≃ InvH W :=
  { toFun := fun g => ⟨g.1.1, by
      have h := congrArg Prod.fst g.2.1
      simpa using h⟩
    invFun := fun w => ⟨(w.1, -1), by
      refine ⟨?_, rfl⟩
      rw [Prod.ext_iff]
      exact ⟨w.2, by simp⟩⟩
    left_inv := fun g => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · have h := g.2.2
        exact h.symm
    right_inv := fun w => rfl }
  calc Nat.card (SectionSet (MonoidHom.snd W ℤˣ))
      = Nat.card {g : W × ℤˣ // g * g = 1 ∧ MonoidHom.snd W ℤˣ g = -1} :=
        Nat.card_congr e1
    _ = Nat.card (InvH W) := Nat.card_congr e2
    _ = invCountH W := rfl

end Prop813Abstract

end PaperB

#print axioms PaperB.oddInvClassCount_eq_C
#print axioms PaperB.prop_8_1_Dn_class_values
#print axioms PaperB.wreath_invCount
#print axioms PaperB.wreath_conj_iff
#print axioms PaperB.wreath_invClassCount
#print axioms PaperB.prop_8_1_E8_values
#print axioms PaperB.card_sections_of_subsingleton_Q
#print axioms PaperB.card_sections_prodC2_group
