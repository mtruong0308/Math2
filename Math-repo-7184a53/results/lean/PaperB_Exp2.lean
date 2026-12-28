/-
  Paper B, §7: Theorem `thm:exp2` — exponent-2 finite quadratic forms with
  `|Aut(A,q)| = 2` are `(Z/2)^n` and there are exactly five isometry classes.

  Self-contained Lean 4 file (imports Mathlib only).

  The definitions `QZ`, `polar`, `IsQuadraticForm`, `IsNonDegenerate`,
  `IsExpTwo`, `IsQIsometry`, `QAut` and the elementary lemmas in
  `IsQuadraticForm` are copied verbatim from `results/lean/PaperB_CarryExt.lean`
  (and the `QAut` block from `results/lean/PaperB_Setup.lean`).
-/
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace PaperB

/-- The additive circle `ℝ / ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The polar form `b(x,y) = q(x+y) - q(x) - q(y)` of a quadratic form. -/
def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ := q (x + y) - q x - q y

/-- A quadratic form on an abelian group with values in `ℝ/ℤ`. -/
structure IsQuadraticForm {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z

/-- Non-degeneracy of the polar form. -/
def IsNonDegenerate {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∀ x : A, (∀ y : A, polar q x y = 0) → x = 0

/-- A finite metric group: a finite abelian group with a non-degenerate quadratic form. -/
def IsFiniteMetricGroup {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q

/-- `A` has exponent `2`. -/
def IsExpTwo (A : Type*) [AddCommGroup A] : Prop := ∀ x : A, 2 • x = 0

namespace IsQuadraticForm

variable {A : Type*} [AddCommGroup A] {q : A → QZ}

lemma quad_add (h : IsQuadraticForm q) (x y : A) :
    q (x + y) = q x + q y + polar q x y := by
  simp only [polar]
  abel

lemma polar_symm (h : IsQuadraticForm q) (x y : A) : polar q x y = polar q y x := by
  simp only [polar]
  rw [add_comm x y]
  abel

lemma polar_zero_left (h : IsQuadraticForm q) (y : A) : polar q 0 y = 0 := by
  have h1 := h.polar_add_left 0 0 y
  simp only [zero_add] at h1
  exact (add_left_cancel (a := polar q 0 y) (by simpa using h1)).symm

lemma polar_zero_right (h : IsQuadraticForm q) (x : A) : polar q x 0 = 0 := by
  rw [h.polar_symm, h.polar_zero_left]

lemma polar_neg_left (h : IsQuadraticForm q) (x y : A) : polar q (-x) y = -polar q x y := by
  have h1 := h.polar_add_left (-x) x y
  rw [neg_add_cancel, h.polar_zero_left] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

lemma polar_neg_right (h : IsQuadraticForm q) (x y : A) : polar q x (-y) = -polar q x y := by
  rw [h.polar_symm, h.polar_neg_left, h.polar_symm]

lemma polar_nsmul_left (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  induction n with
  | zero => simp [h.polar_zero_left]
  | succ n ih =>
    rw [succ_nsmul, h.polar_add_left, ih, succ_nsmul]

lemma polar_nsmul_right (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  rw [h.polar_symm, h.polar_nsmul_left, h.polar_symm]

lemma polar_zsmul_left (h : IsQuadraticForm q) (n : ℤ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  cases n with
  | ofNat n => simpa using h.polar_nsmul_left n x y
  | negSucc n =>
    rw [negSucc_zsmul, negSucc_zsmul, h.polar_neg_left, h.polar_nsmul_left]

lemma polar_self (h : IsQuadraticForm q) (x : A) : polar q x x = 2 • q x := by
  have h0 : q (x + (-x)) = q x + q (-x) + polar q x (-x) := h.quad_add x (-x)
  rw [add_neg_cancel, h.map_zero, h.map_neg, h.polar_neg_right] at h0
  have h1 : polar q x x = q x + q x := by
    have := congrArg (fun t : QZ => t + polar q x x) h0
    simpa [add_assoc] using this
  rw [h1]
  exact (two_nsmul (q x)).symm

lemma quad_nsmul (h : IsQuadraticForm q) (n : ℕ) (x : A) :
    q (n • x) = (n : ℕ) ^ 2 • q x := by
  induction n with
  | zero => simp [h.map_zero]
  | succ n ih =>
    rw [succ_nsmul, h.quad_add, ih, h.polar_nsmul_left, h.polar_self, ← mul_nsmul']
    have hkey : n ^ 2 • q x + q x + (n * 2) • q x = (n ^ 2 + (1 + n * 2)) • q x := by
      rw [add_nsmul, add_nsmul, one_nsmul]
      abel
    rw [hkey]
    congr 1
    ring

lemma quad_zsmul (h : IsQuadraticForm q) (n : ℤ) (x : A) :
    q (n • x) = (n : ℤ) ^ 2 • q x := by
  cases n with
  | ofNat n =>
    show q ((n : ℤ) • x) = ((n : ℤ) ^ 2) • q x
    rw [natCast_zsmul, h.quad_nsmul]
    norm_cast
  | negSucc n =>
    have h1 : Int.negSucc n • x = -((n + 1 : ℕ) • x) := by
      rw [negSucc_zsmul]
    rw [h1, h.map_neg, h.quad_nsmul]
    have h2 : (Int.negSucc n) ^ 2 = ((n + 1 : ℕ) ^ 2 : ℕ) := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [h2, natCast_zsmul]

end IsQuadraticForm

/-- An additive automorphism is an isometry of `q`. -/
def IsQIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : AddAut A) : Prop :=
  ∀ x, q (e x) = q x

/-- The automorphism group `Q = Aut(A,q)` as an additive subgroup of `AddAut A`. -/
def QAut {A : Type*} [AddCommGroup A] (q : A → QZ) : AddSubgroup (AddAut A) where
  carrier := {e | IsQIsometry q e}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro e f he hf x
    simp only [AddAut.add_apply]
    rw [he, hf]
  neg_mem' := by
    intro e he x
    have h2 : e ((AddEquiv.symm e) x) = x := by simp
    have := he ((AddEquiv.symm e) x)
    rw [h2] at this
    simp only [AddAut.neg_apply]
    exact this.symm

end PaperB

namespace PaperBExp2

open PaperB

/-! ## The ZMod 4 model of exponent-2 forms -/

/-- The map `ZMod 2 → ZMod 4` sending `b ↦ 2b`. -/
def dbl (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 2

@[simp] lemma dbl_zero : dbl 0 = 0 := rfl
@[simp] lemma dbl_one : dbl 1 = 2 := rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have ha := ZMod.natCast_zmod_val a
  have h2 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h2 with h0 | h1
  · left; rw [← ha, h0]; simp
  · right; rw [← ha, h1]; simp

lemma zmod4_cases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  have h := ZMod.val_lt z
  have ha := ZMod.natCast_zmod_val z
  have h2 : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 := by omega
  rcases h2 with h0 | h1 | h2 | h3
  · left; rw [← ha, h0]; simp
  · right; left; rw [← ha, h1]; simp
  · right; right; left; rw [← ha, h2]; simp
  · right; right; right; rw [← ha, h3]; simp

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma zmod2_neg_self (a : ZMod 2) : -a = a := ZMod.neg_eq_self_mod_two a

lemma dbl_add (a b : ZMod 2) : dbl (a + b) = dbl a + dbl b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [dbl, CharTwo.add_self_eq_zero] <;> decide

lemma dbl_injective : Function.Injective dbl := by
  intro a b h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [dbl] at h ⊢
  all_goals first | rfl | exact absurd h (by decide)

lemma dbl_eq_zero_iff (a : ZMod 2) : dbl a = 0 ↔ a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [dbl] <;> decide

/-- Reduction `ZMod 4 → ZMod 2`. -/
def mod2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

lemma dbl_mod2 (z : ZMod 4) : dbl (mod2 z) = 2 * z := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> decide

lemma mod2_dbl (b : ZMod 2) : mod2 (dbl b) = 0 := by
  rcases zmod2_cases b with rfl | rfl <;> decide

/-- `ZMod 4 → ℝ/ℤ`, `k ↦ k/4`. -/
noncomputable def toQZ4 : ZMod 4 →+ QZ := ZMod.toAddCircle (N := 4)

/-- `ZMod 2 → ℝ/ℤ`, `b ↦ b/2`. -/
noncomputable def toQZ2 : ZMod 2 →+ QZ := ZMod.toAddCircle (N := 2)

lemma toQZ4_injective : Function.Injective toQZ4 := ZMod.toAddCircle_injective (N := 4)

lemma toQZ2_injective : Function.Injective toQZ2 := ZMod.toAddCircle_injective (N := 2)

lemma toQZ4_dbl (b : ZMod 2) : toQZ4 (dbl b) = toQZ2 b := by
  rcases zmod2_cases b with rfl | rfl
  · simp [dbl, toQZ4, toQZ2]
  · rw [dbl_one]
    have h4 : ((2 : ℤ) : ZMod 4) = (2 : ZMod 4) := by decide
    have h2 : ((1 : ℤ) : ZMod 2) = (1 : ZMod 2) := by decide
    show toQZ4 (2 : ZMod 4) = toQZ2 (1 : ZMod 2)
    rw [toQZ4, toQZ2, ← h4, ← h2, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
    congr 1
    norm_num

lemma zmod_toAddCircle_surj (N : ℕ) [NeZero N] {z : QZ} (hz : N • z = 0) :
    ∃ k : ZMod N, ZMod.toAddCircle (N := N) k = z := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hcoeeq : (QuotientAddGroup.mk ((N : ℝ) * r) : QZ) =
      (N : ℕ) • (QuotientAddGroup.mk r : QZ) := by
    rw [show ((N : ℝ) * r) = (N : ℕ) • r by simp [nsmul_eq_mul]]
    exact AddCircle.coe_nsmul (1 : ℝ) (n := N) (x := r)
  have h4 : (QuotientAddGroup.mk ((N : ℝ) * r) : QZ) = (0 : QZ) := by rw [hcoeeq, hz]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h4
  refine ⟨(n : ZMod N), ?_⟩
  rw [ZMod.toAddCircle_intCast]
  congr 1
  have hn' : (n : ℝ) = (N : ℝ) * r := by simpa [zsmul_eq_mul] using hn
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [div_eq_iff hN]
  linarith

lemma four_smul_eq_zero {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x : A) : (4 : ℕ) • q x = 0 := by
  have h := hq.quad_nsmul 2 x
  rw [hexp x, hq.map_zero] at h
  norm_num at h
  exact h.symm

lemma two_smul_polar {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x y : A) : (2 : ℕ) • polar q x y = 0 := by
  have h := hq.polar_nsmul_left 2 x y
  rw [hexp x, hq.polar_zero_left] at h
  exact h.symm

/-- The `ZMod 4`-valued form attached to an exponent-2 `ℝ/ℤ`-valued form. -/
noncomputable def z4Q {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x : A) : ZMod 4 :=
  Classical.choose (zmod_toAddCircle_surj 4 (four_smul_eq_zero hq hexp x))

lemma toQZ4_z4Q {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x : A) : toQZ4 (z4Q q hq hexp x) = q x :=
  Classical.choose_spec (zmod_toAddCircle_surj 4 (four_smul_eq_zero hq hexp x))

/-- The `ZMod 2`-valued polar form attached to an exponent-2 form. -/
noncomputable def z2B {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x y : A) : ZMod 2 :=
  Classical.choose (zmod_toAddCircle_surj 2 (two_smul_polar hq hexp x y))

lemma toQZ2_z2B {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x y : A) : toQZ2 (z2B q hq hexp x y) = polar q x y :=
  Classical.choose_spec (zmod_toAddCircle_surj 2 (two_smul_polar hq hexp x y))

lemma z4Q_zero {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) : z4Q q hq hexp 0 = 0 := by
  apply toQZ4_injective
  rw [toQZ4_z4Q, hq.map_zero, map_zero]

lemma z4Q_add {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x y : A) :
    z4Q q hq hexp (x + y) =
      z4Q q hq hexp x + z4Q q hq hexp y + dbl (z2B q hq hexp x y) := by
  apply toQZ4_injective
  rw [toQZ4_z4Q]
  simp only [map_add, toQZ4_z4Q, toQZ4_dbl, toQZ2_z2B]
  rw [hq.quad_add x y]

lemma z2B_add_left {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x y z : A) :
    z2B q hq hexp (x + y) z = z2B q hq hexp x z + z2B q hq hexp y z := by
  apply toQZ2_injective
  simp only [map_add, toQZ2_z2B]
  rw [hq.polar_add_left]

lemma z2B_add_right {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (x y z : A) :
    z2B q hq hexp x (y + z) = z2B q hq hexp x y + z2B q hq hexp x z := by
  apply toQZ2_injective
  simp only [map_add, toQZ2_z2B]
  rw [hq.polar_add_right]

lemma z2B_nondeg {A : Type*} [AddCommGroup A] (q : A → QZ) (hq : IsQuadraticForm q)
    (hexp : IsExpTwo A) (hnd : IsNonDegenerate q) (x : A)
    (hx : ∀ y, z2B q hq hexp x y = 0) : x = 0 := by
  apply hnd x
  intro y
  have h' : toQZ2 (z2B q hq hexp x y) = 0 := by rw [hx y, map_zero]
  rwa [toQZ2_z2B q hq hexp x y] at h'

/-! ## The ZMod 4 forms on `(Fin n → ZMod 2)` -/

/-- The standard `F_2`-vector space `(Z/2)^n`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- A quadratic form of exponent `2` on `(Z/2)^n`, encoded by its
`ZMod 4`-valued values and its `ZMod 2`-valued polar form. -/
structure Z4Form (n : ℕ) where
  Q : V n → ZMod 4
  B : V n → V n → ZMod 2
  Q_zero : Q 0 = 0
  Q_add : ∀ x y, Q (x + y) = Q x + Q y + dbl (B x y)
  B_add_left : ∀ x y z, B (x + y) z = B x z + B y z
  B_add_right : ∀ x y z, B x (y + z) = B x y + B x z

namespace Z4Form

variable {n : ℕ} (F : Z4Form n)

lemma B_zero_left (y : V n) : F.B 0 y = 0 := by
  have h := F.B_add_left 0 0 y
  simp only [zero_add] at h
  exact add_left_cancel (show F.B 0 y + F.B 0 y = F.B 0 y + 0 by simpa using h.symm)

lemma B_zero_right (x : V n) : F.B x 0 = 0 := by
  have h := F.B_add_right x 0 0
  simp only [add_zero] at h
  exact add_left_cancel (show F.B x 0 + F.B x 0 = F.B x 0 + 0 by simpa using h.symm)

lemma B_symm (x y : V n) : F.B x y = F.B y x := by
  have h1 := F.Q_add x y
  have h2 := F.Q_add y x
  rw [add_comm y x] at h2
  have hEq : F.Q x + F.Q y + dbl (F.B x y) = F.Q x + F.Q y + dbl (F.B y x) := by
    calc F.Q x + F.Q y + dbl (F.B x y) = F.Q (x + y) := h1.symm
      _ = F.Q y + F.Q x + dbl (F.B y x) := h2
      _ = F.Q x + F.Q y + dbl (F.B y x) := by rw [add_comm (F.Q y) (F.Q x)]
  exact dbl_injective (add_left_cancel hEq)

/-- The linear form `λ(x) = Q(x) mod 2 = B(x,x)`. -/
def lam (x : V n) : ZMod 2 := mod2 (F.Q x)

lemma lam_add (x y : V n) : F.lam (x + y) = F.lam x + F.lam y := by
  simp [lam, F.Q_add, map_add, mod2_dbl]

lemma lam_eq_B (x : V n) : F.lam x = F.B x x := by
  have h := F.Q_add x x
  have hx : x + x = 0 := by
    funext i
    exact zmod2_add_self (x i)
  rw [hx, F.Q_zero] at h
  have h2 : dbl (F.B x x) = 2 * F.Q x := by
    have h' : dbl (F.B x x) = -(F.Q x + F.Q x) := eq_neg_of_add_eq_zero_right h.symm
    rw [h']
    have h4 : (F.Q x + F.Q x) + (F.Q x + F.Q x) = 0 := by
      have h4' : (4 : ZMod 4) = 0 := by decide
      rw [show (F.Q x + F.Q x) + (F.Q x + F.Q x) = (4 : ZMod 4) * F.Q x by ring, h4',
        zero_mul]
    rw [← eq_neg_of_add_eq_zero_left h4]
    ring
  have h3 : dbl (F.B x x) = dbl (mod2 (F.Q x)) := by
    rw [dbl_mod2, h2]
  exact dbl_injective h3.symm

end Z4Form

/-! ## Isometries and automorphism counts -/

/-- Non-degeneracy of a `Z4Form`: the polar form is non-degenerate. -/
def Z4Form.IsNonDeg {n : ℕ} (F : Z4Form n) : Prop :=
  ∀ x : V n, (∀ y : V n, F.B x y = 0) → x = 0

/-- Isometry of two `Z4Form`s (possibly on spaces of different dimensions). -/
def Z4Form.Isometry {n m : ℕ} (F : Z4Form n) (G : Z4Form m) : Prop :=
  ∃ e : V n ≃+ V m, ∀ x, G.Q (e x) = F.Q x

/-- The number of automorphisms of a `Z4Form`. -/
noncomputable def Z4Form.autCard {n : ℕ} (F : Z4Form n) : ℕ :=
  Nat.card {e : V n ≃+ V n // ∀ x, F.Q (e x) = F.Q x}

lemma Z4Form.autCard_congr {n m : ℕ} {F : Z4Form n} {G : Z4Form m}
    (h : F.Isometry G) : F.autCard = G.autCard := by
  obtain ⟨e, he⟩ := h
  have hQ : ∀ x, G.Q (e x) = F.Q x := he
  refine Nat.card_congr ?_
  refine
    { toFun := fun f =>
        ⟨(e.symm.trans (f.1.trans e)), ?_⟩
      invFun := fun g =>
        ⟨(e.trans (g.1.trans e.symm)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hf : F.Q (f.1 x) = F.Q x := f.2 x
    simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rw [hQ, hf, hQ]
  · intro x
    have hg : G.Q (g.1 (e x)) = G.Q (e x) := g.2 (e x)
    have hQ' : ∀ z, G.Q z = F.Q (e.symm z) := fun z => by
      simpa using hQ (e.symm z)
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    rw [← hQ' (g.1 (e x)), hg, hQ]
  · intro f
    ext x
    simp
  · intro g
    ext x
    simp

/-! ## Explicit forms -/

/-- `bit1 a = 0` if `a = 0` and `1` if `a = 1` (in `ZMod 4`). -/
def bit1 (a : ZMod 2) : ZMod 4 := if a = 0 then 0 else 1

/-- `bit3 a = 0` if `a = 0` and `3` if `a = 1` (in `ZMod 4`). -/
def bit3 (a : ZMod 2) : ZMod 4 := if a = 0 then 0 else 3

lemma bit1_add (a b : ZMod 2) : bit1 (a + b) = bit1 a + bit1 b + dbl (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bit1, dbl, CharTwo.add_self_eq_zero] <;> decide

lemma bit3_add (a b : ZMod 2) : bit3 (a + b) = bit3 a + bit3 b + dbl (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [bit3, dbl, CharTwo.add_self_eq_zero] <;> decide

lemma dbl_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    dbl (∑ i ∈ s, f i) = ∑ i ∈ s, dbl (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dbl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dbl_add, ih]

/-- The quadratic form `Q_{n,r}(x) = ∑_{i<r} 3 x_i + ∑_{i≥r} x_i` on `(Z/2)^n`. -/
def Qstd (n r : ℕ) (x : V n) : ZMod 4 :=
  ∑ i : Fin n, (if i.val < r then bit3 (x i) else bit1 (x i))

/-- The standard dot product on `(Z/2)^n`. -/
def Bstd (n : ℕ) (x y : V n) : ZMod 2 := ∑ i : Fin n, x i * y i

/-- The standard `Z4Form` `Q_{n,r}` with polar form the dot product. -/
def stdForm (n r : ℕ) : Z4Form n where
  Q := Qstd n r
  B := Bstd n
  Q_zero := by simp [Qstd, bit1, bit3]
  Q_add := by
    intro x y
    unfold Qstd Bstd
    have hterm : ∀ i : Fin n,
        (if i.val < r then bit3 ((x + y) i) else bit1 ((x + y) i)) =
          (if i.val < r then bit3 (x i) else bit1 (x i)) +
            (if i.val < r then bit3 (y i) else bit1 (y i)) + dbl (x i * y i) := by
      intro i
      by_cases h : i.val < r
      · simp only [h, if_true, Pi.add_apply, bit3_add]
      · simp only [h, if_false, Pi.add_apply, bit1_add]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, dbl_sum]
  B_add_left := by
    intro x y z
    unfold Bstd
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  B_add_right := by
    intro x y z
    unfold Bstd
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The hyperbolic plane form `H_2 = E_1` on `(Z/2)^2`. -/
def H2Form : Z4Form 2 where
  Q x := dbl (x 0 * x 1)
  B x y := x 0 * y 1 + x 1 * y 0
  Q_zero := by simp
  Q_add := by
    intro x y
    have h : (x + y) 0 * (x + y) 1 =
        x 0 * x 1 + y 0 * y 1 + (x 0 * y 1 + x 1 * y 0) := by
      simp only [Pi.add_apply]
      ring
    rw [h, dbl_add, dbl_add]
  B_add_left := by
    intro x y z
    simp only [Pi.add_apply]
    ring
  B_add_right := by
    intro x y z
    simp only [Pi.add_apply]
    ring

/-- The anisotropic plane form `F_1` on `(Z/2)^2`. -/
def F1Form : Z4Form 2 where
  Q x := dbl (x 0 + x 0 * x 1 + x 1)
  B x y := x 0 * y 1 + x 1 * y 0
  Q_zero := by simp
  Q_add := by
    intro x y
    have h : (x + y) 0 + (x + y) 0 * (x + y) 1 + (x + y) 1 =
        (x 0 + x 0 * x 1 + x 1) + (y 0 + y 0 * y 1 + y 1) +
          (x 0 * y 1 + x 1 * y 0) := by
      simp only [Pi.add_apply]
      ring
    rw [h, dbl_add, dbl_add]
  B_add_left := by
    intro x y z
    simp only [Pi.add_apply]
    ring
  B_add_right := by
    intro x y z
    simp only [Pi.add_apply]
    ring

/-- The five forms of Theorem `thm:exp2` (as `Z4Form`s). -/
def A1sqPlusForm : Z4Form 2 := stdForm 2 0
def A1sqMinusForm : Z4Form 2 := stdForm 2 2
def Delta31Form : Z4Form 3 := stdForm 3 1
def Delta32Form : Z4Form 3 := stdForm 3 2

/-! ## Converting `Z4Form` to `QZ`-valued forms -/

/-- The `ℝ/ℤ`-valued form attached to a `Z4Form`. -/
noncomputable def Z4Form.toQZ {n : ℕ} (F : Z4Form n) : V n → QZ :=
  fun x => toQZ4 (F.Q x)

namespace Z4Form

lemma toQZ_polar {n : ℕ} (F : Z4Form n) (x y : V n) :
    polar F.toQZ x y = toQZ2 (F.B x y) := by
  simp only [polar, toQZ]
  rw [← map_sub, ← map_sub, ← toQZ4_dbl, F.Q_add x y]
  abel

lemma toQZ_isQuadraticForm {n : ℕ} (F : Z4Form n) : IsQuadraticForm F.toQZ where
  map_zero := by simp [toQZ, F.Q_zero]
  map_neg := by
    intro x
    have hx : -x = x := by
      funext i
      exact zmod2_neg_self (x i)
    rw [hx]
  polar_add_left := by
    intro x y z
    rw [toQZ_polar, toQZ_polar, toQZ_polar, F.B_add_left, map_add]
  polar_add_right := by
    intro x y z
    rw [toQZ_polar, toQZ_polar, toQZ_polar, F.B_add_right, map_add]

lemma toQZ_isNonDegenerate {n : ℕ} (F : Z4Form n) (hnd : F.IsNonDeg) :
    IsNonDegenerate F.toQZ := by
  intro x hx
  apply hnd x
  intro y
  have h := hx y
  rw [toQZ_polar] at h
  exact toQZ2_injective (by rw [h, map_zero])

lemma toQZ_isExpTwo (n : ℕ) : IsExpTwo (V n) := by
  intro x
  rw [show (2 : ℕ) • x = x + x from two_nsmul x]
  funext i
  exact zmod2_add_self (x i)

/-- Automorphisms of `F.toQZ` are exactly the automorphisms of `F`. -/
noncomputable def toQZAutEquiv {n : ℕ} (F : Z4Form n) :
    QAut F.toQZ ≃ {e : V n ≃+ V n // ∀ x, F.Q (e x) = F.Q x} where
  toFun e := ⟨e.1, fun x => by
    have h := e.2 x
    simp only [toQZ] at h
    exact toQZ4_injective h⟩
  invFun e := ⟨e.1, fun x => by
    simp only [toQZ]
    rw [e.2 x]⟩
  left_inv e := by rfl
  right_inv e := by rfl

lemma autCard_toQZ {n : ℕ} (F : Z4Form n) :
    Nat.card (QAut F.toQZ) = F.autCard := by
  rw [Z4Form.autCard]
  exact Nat.card_congr (toQZAutEquiv F)

end Z4Form

/-! ## Small counting lemmas -/

lemma natCard_subtype_eq_two {α : Type*} [Finite α] (P : α → Prop) (a b : α) (hab : a ≠ b)
    (h : ∀ x, P x ↔ x = a ∨ x = b) : Nat.card {x // P x} = 2 := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  have hfin : Fintype {x // P x} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf : Finset.univ.filter P = {a, b} := by
    ext x
    simp [h x]
  rw [hf]
  rw [show ({a, b} : Finset α) = insert a {b} from rfl,
    Finset.card_insert_of_notMem (by simpa using hab)]
  simp

lemma natCard_ne_two_of_three {α : Type*} [Finite α] (P : α → Prop) (a b c : α)
    (ha : P a) (hb : P b) (hc : P c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card {x // P x} ≠ 2 := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  have hfin : Fintype {x // P x} := Fintype.ofFinite _
  intro h
  have hcard2 : (Finset.univ.filter P).card = 2 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact h
  have hsub : ({a, b, c} : Finset α) ⊆ Finset.univ.filter P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    rw [show ({a, b, c} : Finset α) = insert a (insert b {c}) from rfl,
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc])]
    simp
  have h3 : 3 ≤ (Finset.univ.filter P).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

namespace Z4Form

lemma isAut_preserves_B {n : ℕ} (F : Z4Form n) (e : V n ≃+ V n)
    (he : ∀ x, F.Q (e x) = F.Q x) (x y : V n) :
    F.B (e x) (e y) = F.B x y := by
  apply dbl_injective
  have h1 := F.Q_add x y
  have h2 := F.Q_add (e x) (e y)
  have h4 : F.Q x + F.Q y + dbl (F.B x y) =
      F.Q (e x) + F.Q (e y) + dbl (F.B (e x) (e y)) := by
    rw [← h1, ← he (x + y), e.map_add, h2]
  rw [he x, he y] at h4
  exact (add_left_cancel h4).symm

lemma mod2_zero : mod2 0 = 0 := by decide
lemma mod2_one : mod2 1 = 1 := by decide
lemma mod2_two : mod2 2 = 0 := by decide
lemma mod2_three : mod2 3 = 1 := by decide

lemma mod2_eq_zero_cases (z : ZMod 4) (h : mod2 z = 0) : z = 0 ∨ z = 2 := by
  rcases zmod4_cases z with rfl | rfl | rfl | rfl
  · left; rfl
  · exfalso; rw [mod2_one] at h; exact one_ne_zero h
  · right; rfl
  · exfalso; rw [mod2_three] at h; exact one_ne_zero h

/-- Halving a value known to lie in `{0,2}`. -/
def half (z : ZMod 4) : ZMod 2 := if z = 0 then 0 else 1

lemma dbl_half {z : ZMod 4} (h : z = 0 ∨ z = 2) : dbl (half z) = z := by
  rcases h with rfl | rfl
  · simp [half, dbl]
  · have h20 : (2 : ZMod 4) ≠ 0 := by decide
    simp only [half, if_neg h20, dbl_one]

end Z4Form

/-! ## Coordinate vectors and the standard dot product -/

/-- The `i`-th standard basis vector of `(Z/2)^n`. -/
def singleVec (n : ℕ) (i : Fin n) : V n := Pi.single i 1

@[simp] lemma singleVec_self (n : ℕ) (i : Fin n) : singleVec n i i = 1 := by
  simp [singleVec]

lemma singleVec_ne (n : ℕ) {i j : Fin n} (h : j ≠ i) : singleVec n i j = 0 := by
  simp [singleVec, Pi.single_apply, h]

@[simp] lemma singleVec_self' (n : ℕ) (i : Fin n) : singleVec n i i = 1 := by
  simp [singleVec]

lemma sum_singleVec {n : ℕ} (x : V n) : ∑ i : Fin n, x i • singleVec n i = x := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [singleVec]
  · intro i _ hij
    simp [singleVec, Pi.single_apply, Ne.symm hij]
  · intro hj
    simp at hj

@[simp] lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma dot_self_eq_sum {n : ℕ} (x : V n) : Bstd n x x = ∑ i : Fin n, x i := by
  simp [Bstd, zmod2_mul_self]

lemma dot_singleVec {n : ℕ} (i j : Fin n) :
    Bstd n (singleVec n i) (singleVec n j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [Bstd, singleVec, Pi.single_apply]
  · simp [Bstd, singleVec, Pi.single_apply, h, Ne.symm h]

lemma Bstd_add_left {n : ℕ} (x y z : V n) :
    Bstd n (x + y) z = Bstd n x z + Bstd n y z := by
  simp only [Bstd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma Bstd_add_right {n : ℕ} (x y z : V n) :
    Bstd n x (y + z) = Bstd n x y + Bstd n x z := by
  simp only [Bstd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma V2_dot_self_eq_one (x : V 2) (h : Bstd 2 x x = 1) :
    x = singleVec 2 0 ∨ x = singleVec 2 1 := by
  have hx0 := zmod2_cases (x 0)
  have hx1 := zmod2_cases (x 1)
  rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
  · exfalso
    have h' : (0 : ZMod 2) = 1 := by
      simpa [dot_self_eq_sum, Fin.sum_univ_two, h0, h1] using h
    exact absurd h' (by decide)
  · right
    funext i
    fin_cases i <;> simp [singleVec, h0, h1]
  · left
    funext i
    fin_cases i <;> simp [singleVec, h0, h1]
  · exfalso
    have h' : (0 : ZMod 2) = 1 := by
      simpa [dot_self_eq_sum, Fin.sum_univ_two, h0, h1, CharTwo.add_self_eq_zero] using h
    exact absurd h' (by decide)

lemma V3_dot_self_eq_one (x : V 3) (h : Bstd 3 x x = 1) :
    x = singleVec 3 0 ∨ x = singleVec 3 1 ∨ x = singleVec 3 2 ∨
      x = (fun _ : Fin 3 => (1 : ZMod 2)) := by
  have hx0 := zmod2_cases (x 0)
  have hx1 := zmod2_cases (x 1)
  have hx2 := zmod2_cases (x 2)
  rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
  · exfalso
    have h' : (0 : ZMod 2) = 1 := by
      simpa [dot_self_eq_sum, Fin.sum_univ_three, h0, h1, h2] using h
    exact absurd h' (by decide)
  · right; right; left
    funext i; fin_cases i <;> simp [singleVec, h0, h1, h2]
  · right; left
    funext i; fin_cases i <;> simp [singleVec, h0, h1, h2]
  · exfalso
    have h' : (0 : ZMod 2) = 1 := by
      simpa [dot_self_eq_sum, Fin.sum_univ_three, h0, h1, h2, CharTwo.add_self_eq_zero] using h
    exact absurd h' (by decide)
  · left
    funext i; fin_cases i <;> simp [singleVec, h0, h1, h2]
  · exfalso
    have h' : (0 : ZMod 2) = 1 := by
      simpa [dot_self_eq_sum, Fin.sum_univ_three, h0, h1, h2, CharTwo.add_self_eq_zero] using h
    exact absurd h' (by decide)
  · exfalso
    have h' : (0 : ZMod 2) = 1 := by
      simpa [dot_self_eq_sum, Fin.sum_univ_three, h0, h1, h2, CharTwo.add_self_eq_zero] using h
    exact absurd h' (by decide)
  · right; right; right
    funext i; fin_cases i <;> simp [h0, h1, h2]

lemma dot_allOnes {n : ℕ} (x : V n) :
    Bstd n (fun _ => (1 : ZMod 2)) x = Bstd n x x := by
  rw [dot_self_eq_sum]
  simp only [Bstd]
  apply Finset.sum_congr rfl
  intro i _
  simp [zmod2_mul_self]

/-- Coordinate permutation of `(Z/2)^n`. -/
def coordPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : V n ≃+ V n where
  toFun x := fun i => x (σ.symm i)
  invFun x := fun i => x (σ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := by funext i; simp

@[simp] lemma coordPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : V n) (i : Fin n) :
    coordPerm σ x i = x (σ.symm i) := rfl

lemma coordPerm_singleVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    coordPerm σ (singleVec n i) = singleVec n (σ i) := by
  funext j
  simp only [coordPerm_apply, singleVec, Pi.single_apply]
  by_cases h : j = σ i
  · subst h
    simp
  · have h' : σ.symm j ≠ i := fun hh => h (by rw [← hh]; simp)
    simp [h, h']

lemma addEquiv_zmod2_smul {n : ℕ} (e : V n ≃+ V n) (c : ZMod 2) (x : V n) :
    e (c • x) = c • e x := by
  rcases zmod2_cases c with rfl | rfl <;> simp

lemma addEquiv_sum {n : ℕ} (e : V n ≃+ V n) {ι : Type*} (s : Finset ι) (g : ι → V n) :
    e (∑ i ∈ s, g i) = ∑ i ∈ s, e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, e.map_add, ih, Finset.sum_insert ha]

lemma addEquiv_ext_singleVec {n : ℕ} {e f : V n ≃+ V n}
    (h : ∀ i, e (singleVec n i) = f (singleVec n i)) : e = f := by
  apply AddEquiv.ext
  intro x
  conv_lhs => rw [← sum_singleVec x]
  conv_rhs => rw [← sum_singleVec x]
  rw [addEquiv_sum e, addEquiv_sum f]
  apply Finset.sum_congr rfl
  intro i _
  rw [addEquiv_zmod2_smul, addEquiv_zmod2_smul, h i]

lemma aut_dot_two (e : V 2 ≃+ V 2)
    (he : ∀ x y, Bstd 2 (e x) (e y) = Bstd 2 x y) :
    e = AddEquiv.refl (V 2) ∨ e = coordPerm (Equiv.swap 0 1) := by
  have hv0 : e (singleVec 2 0) = singleVec 2 0 ∨ e (singleVec 2 0) = singleVec 2 1 :=
    V2_dot_self_eq_one _ (by rw [he, dot_singleVec]; simp)
  have hv1 : e (singleVec 2 1) = singleVec 2 0 ∨ e (singleVec 2 1) = singleVec 2 1 :=
    V2_dot_self_eq_one _ (by rw [he, dot_singleVec]; simp)
  have hne : e (singleVec 2 0) ≠ e (singleVec 2 1) := by
    intro h
    have h01 := he (singleVec 2 0) (singleVec 2 1)
    rw [h, dot_singleVec] at h01
    rcases hv1 with h1 | h1 <;> rw [h1, dot_singleVec] at h01 <;>
      simp only [if_true, if_false] at h01 <;> exact absurd h01 (by decide)
  rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1
  · exfalso; exact hne (by rw [h0, h1])
  · left
    apply addEquiv_ext_singleVec
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · right
    apply addEquiv_ext_singleVec
    intro i
    fin_cases i
    · simpa [coordPerm_singleVec] using h0
    · simpa [coordPerm_singleVec] using h1
  · exfalso; exact hne (by rw [h0, h1])

lemma aut_dot_three (e : V 3 ≃+ V 3)
    (he : ∀ x y, Bstd 3 (e x) (e y) = Bstd 3 x y) :
    ∃ σ : Equiv.Perm (Fin 3), e = coordPerm σ := by
  have hself : ∀ i, Bstd 3 (e (singleVec 3 i)) (e (singleVec 3 i)) = 1 := by
    intro i
    rw [he, dot_singleVec]
    simp
  have hv : ∀ i, e (singleVec 3 i) = singleVec 3 0 ∨ e (singleVec 3 i) = singleVec 3 1 ∨
      e (singleVec 3 i) = singleVec 3 2 ∨ e (singleVec 3 i) = (fun _ : Fin 3 => 1) :=
    fun i => V3_dot_self_eq_one _ (hself i)
  -- rule out the all-ones vector
  have hone : ∀ i, e (singleVec 3 i) ≠ (fun _ : Fin 3 => (1 : ZMod 2)) := by
    intro i hi
    -- pick j ≠ i in Fin 3
    have hj : ∃ j : Fin 3, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hj⟩ := hj
    have h1 := he (singleVec 3 i) (singleVec 3 j)
    rw [hi, dot_allOnes, hself j, dot_singleVec] at h1
    have hij : ¬ (i = j) := fun h => hj h.symm
    rw [if_neg hij] at h1
    exact absurd h1 (by decide)
  -- every image is a standard basis vector
  have hv' : ∀ i, ∃ j : Fin 3, e (singleVec 3 i) = singleVec 3 j := by
    intro i
    rcases hv i with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact absurd h (hone i)
  choose f hf using hv'
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h := he (singleVec 3 i) (singleVec 3 j)
    rw [hf i, hf j, dot_singleVec, dot_singleVec] at h
    rw [if_pos hij, if_neg hne] at h
    exact absurd h (by decide)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f hf_inj.bijective_of_finite
  refine ⟨σ, ?_⟩
  apply addEquiv_ext_singleVec
  intro i
  simpa [coordPerm_singleVec, σ] using hf i

lemma dot_singleVec_right {n : ℕ} (x : V n) (i : Fin n) :
    Bstd n x (singleVec n i) = x i := by
  unfold Bstd
  rw [Finset.sum_eq_single i]
  · simp [singleVec]
  · intro j _ hji
    simp [singleVec, Pi.single_apply, hji]
  · intro hi
    simp at hi

lemma stdForm_nondeg (n r : ℕ) : (stdForm n r).IsNonDeg := by
  intro x hx
  funext i
  have h := hx (singleVec n i)
  simp only [stdForm] at h
  rwa [dot_singleVec_right] at h

lemma H2Form_nondeg : H2Form.IsNonDeg := by
  intro x hx
  have h0 := hx (singleVec 2 0)
  have h1 := hx (singleVec 2 1)
  simp [H2Form, singleVec] at h0 h1
  funext i
  fin_cases i
  · simpa using h1
  · simpa using h0

lemma F1Form_nondeg : F1Form.IsNonDeg := by
  intro x hx
  have h0 := hx (singleVec 2 0)
  have h1 := hx (singleVec 2 1)
  simp [F1Form, singleVec] at h0 h1
  funext i
  fin_cases i
  · simpa using h1
  · simpa using h0

/-- A non-degenerate finite quadratic form of exponent `2`. -/
def IsExp2Form {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q ∧ IsExpTwo A

theorem five_models_exp2 :
    IsExp2Form H2Form.toQZ ∧ IsExp2Form F1Form.toQZ ∧
      IsExp2Form A1sqPlusForm.toQZ ∧ IsExp2Form A1sqMinusForm.toQZ ∧
      IsExp2Form Delta31Form.toQZ ∧ IsExp2Form Delta32Form.toQZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨H2Form.toQZ_isQuadraticForm, H2Form.toQZ_isNonDegenerate H2Form_nondeg,
      Z4Form.toQZ_isExpTwo 2⟩
  · exact ⟨F1Form.toQZ_isQuadraticForm, F1Form.toQZ_isNonDegenerate F1Form_nondeg,
      Z4Form.toQZ_isExpTwo 2⟩
  · exact ⟨(stdForm 2 0).toQZ_isQuadraticForm,
      (stdForm 2 0).toQZ_isNonDegenerate (stdForm_nondeg 2 0), Z4Form.toQZ_isExpTwo 2⟩
  · exact ⟨(stdForm 2 2).toQZ_isQuadraticForm,
      (stdForm 2 2).toQZ_isNonDegenerate (stdForm_nondeg 2 2), Z4Form.toQZ_isExpTwo 2⟩
  · exact ⟨(stdForm 3 1).toQZ_isQuadraticForm,
      (stdForm 3 1).toQZ_isNonDegenerate (stdForm_nondeg 3 1), Z4Form.toQZ_isExpTwo 3⟩
  · exact ⟨(stdForm 3 2).toQZ_isQuadraticForm,
      (stdForm 3 2).toQZ_isNonDegenerate (stdForm_nondeg 3 2), Z4Form.toQZ_isExpTwo 3⟩

#print axioms five_models_exp2
#print axioms aut_dot_two
#print axioms aut_dot_three
#print axioms Z4Form.autCard_congr
#print axioms Z4Form.autCard_toQZ
#print axioms natCard_subtype_eq_two
#print axioms natCard_ne_two_of_three

end PaperBExp2
