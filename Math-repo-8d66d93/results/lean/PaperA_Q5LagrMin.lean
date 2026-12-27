import Mathlib

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open scoped BigOperators

/-!
# Paper A, §9, Theorem `q5lagr` — remaining clauses

Self-contained Lean 4 formalisation (import Mathlib only; no `sorry`, `admit`,
`native_decide`, or new axioms) of the remaining clauses of Paper A §9,
Theorem "Lagrangians" (`thm:q5lagr`, signature-mod8.tex lines 1100--1116) and
its proof sketch.

1. **Root count `2^{ω(m)}`** (proof sketch of `thm:q5lagr`):
   `card_sq_eq_neg_one_zmod`: for odd `m`, the number of `a : ZMod m` with
   `a^2 = -1` is `2^{ω(m)}` (`ω(m) = m.primeFactors.card`) if every prime
   divisor of `m` is `1 mod 4`, and `0` otherwise.  Ingredients:
   `card_roots_zmod_prime` (`ZMod.exists_sq_eq_neg_one_iff`,
   factorisation in the field `ZMod p`), the Hensel bijection
   `rootNat_prime_pow_step` (explicit lifts `b + t p^k`), CRT multiplicativity
   `card_roots_zmod_mul` (`ZMod.chineseRemainder`), and strong induction
   `card_roots_zmod_eq_prod`.

2. **Non-characteristic order-16 example on `(Z/2)^4`**:
   `q4 x = (x_1^2+x_2^2+3x_3^2+3x_4^2)/4`.  Proved `isFiniteMetricGroup_q4`,
   `q4_isReal` (explicit anti-isometry `revEquiv`), the two Lagrangians
   `L1 = {(a,b,a,b)}`, `L2 = {(a,b,b,a)}` (`L1_isLagrangian`,
   `L2_isLagrangian`, `L1_ne_L2`), `L1_not_characteristic` (coordinate swap
   `3 ↔ 4` is an isometry moving `L1` to `L2`), and the Lagrangian failure
   `q5lagr_Z2_4_failure`: the 3-cycle `phiEquiv` of `L1` does not extend to
   any anti-isometry of `A = (Z/2)^4` (short dot-product contradiction in
   `polar q4 = Q2 (dot4 · ·)`).

3. **Minimality at orders 4 and 9** (direct proof, no form classification):
   * `zmod4_no_lagrangian`: `ZMod 4` has no Lagrangian for any finite metric
     group structure.
   * `lagrangian_extension_A2`: on `A = (Z/2)^2`, every Lagrangian of a real
     finite metric group admits extension of all its automorphisms to
     anti-isometries (an anti-isometry fixing the unique nonzero element of
     `L` is built by composing with the transposition `swapEquiv`).
   * `zmod9_not_real`: `ZMod 9` admits no real finite metric group structure.
   * `lagrangian_extension_std` and `lagrangian_extension_V3`: on
     `A = (Z/3)^2`, every Lagrangian of any finite metric group admits
     extension of all its automorphisms to anti-isometries; the proof
     classifies the Lagrangians of the standard model `qStd(x,y) = [x y/3]`
     as the coordinate axes, determines `Aut(L) = {±1}`, uses the anti-isometries
     `antiT(x,y) = (x,-y)`, `antiU(x,y) = (-x,y)` (and their conjugates by the
     explicit isometry `e = basisEquiv ≫ scaleEquiv` to the standard model).
   * `minimality_orders_4_9`: bundling theorem.

Not formalised in this file: the classification of all finite abelian groups
of order 4 and 9 (only the four groups `Z/4`, `(Z/2)^2`, `Z/9`, `(Z/3)^2`
are treated), the classification of all Lagrangians of the `(Z/2)^4`
example (two are exhibited), and the characteristic `E_2` example (already in
`PaperA_Q5LagrExt.lean`).
-/

namespace PaperA

abbrev QZ := AddCircle (1 : ℝ)

def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ := q (x + y) - q x - q y

structure IsQuadraticForm {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z

def IsNonDegenerate {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∀ x : A, (∀ y : A, polar q x y = 0) → x = 0

def IsFiniteMetricGroup {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q

def IsAntiIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

def IsReal {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∃ e : A ≃+ A, IsAntiIsometry q e

def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

namespace IsQuadraticForm

variable {A : Type*} [AddCommGroup A] {q : A → QZ}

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

lemma polar_neg_left (h : IsQuadraticForm q) (x y : A) : polar q (-x) y = -polar q x y := by
  have h1 := h.polar_add_left (-x) x y
  rw [neg_add_cancel, h.polar_zero_left] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

lemma polar_neg_right (h : IsQuadraticForm q) (x y : A) : polar q x (-y) = -polar q x y := by
  rw [h.polar_symm, h.polar_neg_left, h.polar_symm]

lemma polar_self (h : IsQuadraticForm q) (x : A) : polar q x x = (2 : ℕ) • q x := by
  have h0 : q x + q (-x) + polar q x (-x) = 0 := by
    rw [← h.quad_add x (-x), add_neg_cancel, h.map_zero]
  rw [h.map_neg x, h.polar_neg_right] at h0
  have h1 : q x + q x = polar q x x := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
  rw [← h1, two_nsmul]

lemma polar_nsmul_left (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact h.polar_zero_left y
  | succ n ih =>
    rw [succ_nsmul, h.polar_add_left, ih, succ_nsmul]

lemma polar_nsmul_right (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  rw [h.polar_symm, h.polar_nsmul_left, h.polar_symm]

lemma q_nsmul (h : IsQuadraticForm q) (n : ℕ) (x : A) :
    q (n • x) = (n ^ 2 : ℕ) • q x := by
  induction n with
  | zero => simp [h.map_zero]
  | succ n ih =>
    rw [succ_nsmul, h.quad_add, ih, h.polar_nsmul_left, h.polar_self, ← mul_nsmul]
    have e1 : n ^ 2 • q x + q x = (n ^ 2 + 1) • q x := by
      rw [add_nsmul, one_nsmul]
    have e2 : (n ^ 2 + 1) • q x + (2 * n) • q x = (n ^ 2 + 1 + 2 * n) • q x := by
      rw [add_nsmul, add_nsmul, one_nsmul, ← e1]
    rw [e1, e2]
    congr 1
    ring

end IsQuadraticForm

lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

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

abbrev V4 := Fin 4 → ZMod 2

def Q4int (v : V4) : ℕ := (v 0).val + (v 1).val + 3 * (v 2).val + 3 * (v 3).val

noncomputable def q4 (v : V4) : QZ :=
  ((((((Q4int v : ℕ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ))

lemma q4_eq_zero_iff (v : V4) : q4 v = 0 ↔ Q4int v % 4 = 0 := by
  have h0 : (0 : QZ) = (((((0 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ)) : QZ) := by simp
  rw [h0, q4, QZ.coe_div_eq_iff (by norm_num)]
  push_cast
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_iff_mod_eq_zero

def dot4 (v w : V4) : ZMod 2 := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

noncomputable def Q2 (a : ZMod 2) : QZ :=
  ((((((a.val : ℕ) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : QZ))

lemma Q2_zero : Q2 0 = 0 := by
  simp [Q2]

lemma Q2_eq_zero_iff (a : ZMod 2) : Q2 a = 0 ↔ a = 0 := by
  have h := QZ.coe_div_eq_iff (a := (a.val : ℤ)) (b := 0) (n := 2) (by norm_num)
  have h' : Q2 a = 0 ↔ (a.val : ZMod 2) = (0 : ZMod 2) := by
    rw [Q2]
    have h0 : (0 : QZ) = (((((0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ)) : QZ) := by simp
    rw [h0]
    exact h
  rw [h']
  constructor
  · intro hh; simpa using hh
  · intro hh; simpa using hh

lemma Q2_add (a b : ZMod 2) : Q2 (a + b) = Q2 a + Q2 b := by
  have h1 : Q2 (a + b) = (((((a.val + b.val : ℕ) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : QZ) := by
    unfold Q2
    rw [QZ.coe_div_eq_iff (n := 2) (by norm_num)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1]
  unfold Q2
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma Q2_sub (a b : ZMod 2) : Q2 (a - b) = Q2 a - Q2 b := by
  have h := Q2_add (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; abel

lemma Q2_neg_eq (a : ZMod 2) : Q2 (-a) = - Q2 a := by
  rw [← sub_eq_zero, sub_neg_eq_add, ← Q2_add, neg_add_cancel, Q2_zero]

lemma zmod2_val_add (a b : ZMod 2) :
    ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 2 * ((a.val : ℤ) * (b.val : ℤ)) := by
  have h : (a + b).val = a.val + b.val - 2 * (a.val * b.val) := by
    fin_cases a <;> fin_cases b <;> decide
  rw [h]
  have hle : 2 * (a.val * b.val) ≤ a.val + b.val := by
    fin_cases a <;> fin_cases b <;> decide
  omega

lemma polar_q4 (v w : V4) : polar q4 v w = Q2 (dot4 v w) := by
  set B : ℤ := (v 0).val * (w 0).val + (v 1).val * (w 1).val
      + 3 * ((v 2).val * (w 2).val) + 3 * ((v 3).val * (w 3).val) with hB
  have hnum : ((Q4int (v + w) : ℕ) : ℤ) - ((Q4int v : ℕ) : ℤ) - ((Q4int w : ℕ) : ℤ) = -2 * B := by
    simp only [Q4int, Pi.add_apply]
    push_cast
    rw [zmod2_val_add (v 0) (w 0), zmod2_val_add (v 1) (w 1),
        zmod2_val_add (v 2) (w 2), zmod2_val_add (v 3) (w 3)]
    rw [hB]
    push_cast
    ring
  have hpol : polar q4 v w = ((((-2 * B : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) := by
    have h := congrArg (fun z : ℤ => (((z : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ)) hnum
    rw [← h]
    simp only [polar, q4]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  rw [hpol]
  have h2 : ((((-2 * B : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ)
      = (((((-B) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : QZ) := by
    congr 1
    push_cast
    ring
  rw [h2]
  unfold Q2
  rw [QZ.coe_div_eq_iff (n := 2) (by norm_num)]
  have hB2 : (B : ZMod 2) = dot4 v w := by
    rw [hB]
    simp only [dot4]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have h3 : (3 : ZMod 2) = 1 := by decide
    rw [h3]
    ring
  rw [← hB2]
  simp


/-! ## The order-16 example `A = (Z/2)^4`, `q = (x_1^2+x_2^2+3x_3^2+3x_4^2)/4` -/

lemma dot4_add_left (x y z : V4) : dot4 (x + y) z = dot4 x z + dot4 y z := by
  simp only [dot4, Pi.add_apply, add_mul]
  ring

lemma dot4_add_right (x y z : V4) : dot4 x (y + z) = dot4 x y + dot4 x z := by
  simp only [dot4, Pi.add_apply, mul_add]
  ring

lemma isQuadraticForm_q4 : IsQuadraticForm q4 where
  map_zero := by simp [q4, Q4int]
  map_neg := by
    intro x
    have hx : -x = x := by ext i; simp
    rw [hx]
  polar_add_left := by
    intro x y z
    rw [polar_q4, polar_q4, polar_q4, dot4_add_left, Q2_add]
  polar_add_right := by
    intro x y z
    rw [polar_q4, polar_q4, polar_q4, dot4_add_right, Q2_add]

lemma Q2_neg_self (a : ZMod 2) : - Q2 a = Q2 a := by
  rw [← Q2_neg_eq]
  congr 1
  exact CharTwo.neg_eq a

lemma Q2_inj {a b : ZMod 2} (h : Q2 a = Q2 b) : a = b := by
  unfold Q2 at h
  rw [QZ.coe_div_eq_iff (n := 2) (by norm_num)] at h
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact h

lemma isNonDegenerate_q4 : IsNonDegenerate q4 := by
  intro x hx
  have hxi : ∀ i : Fin 4, x i = 0 := by
    intro i
    let y : V4 := fun j => if j = i then 1 else 0
    have h := hx y
    rw [polar_q4] at h
    have hdot := (Q2_eq_zero_iff (dot4 x y)).mp h
    have hy : dot4 x y = x i := by
      fin_cases i <;> simp [dot4, y]
    rw [hy] at hdot
    exact hdot
  funext i
  exact hxi i

lemma isFiniteMetricGroup_q4 : IsFiniteMetricGroup q4 :=
  ⟨isQuadraticForm_q4, isNonDegenerate_q4⟩

def va : V4 := ![1, 0, 1, 0]
def vb : V4 := ![0, 1, 0, 1]
def vc : V4 := ![1, 1, 1, 1]
def va' : V4 := ![1, 0, 0, 1]
def vb' : V4 := ![0, 1, 1, 0]
def e0 : V4 := ![1, 0, 0, 0]

lemma Q4int_zero_iff :
    ∀ v : V4, Q4int v % 4 = 0 ↔
      v = 0 ∨ v = vc ∨ v = va ∨ v = vb ∨ v = va' ∨ v = vb' := by
  decide

lemma q4_eq_zero_iff_iso (v : V4) :
    q4 v = 0 ↔ v = 0 ∨ v = vc ∨ v = va ∨ v = vb ∨ v = va' ∨ v = vb' := by
  rw [q4_eq_zero_iff]
  exact Q4int_zero_iff v


/-! ### The two Lagrangian subgroups `L1`, `L2` -/

def homL1 : V4 →+ ZMod 2 × ZMod 2 where
  toFun v := (v 0 + v 2, v 1 + v 3)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> ring

def L1 : AddSubgroup V4 := homL1.ker

def homL2 : V4 →+ ZMod 2 × ZMod 2 where
  toFun v := (v 0 + v 3, v 1 + v 2)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> ring

def L2 : AddSubgroup V4 := homL2.ker

lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b :=
  CharTwo.add_eq_zero

lemma mem_L1_iff (v : V4) : v ∈ L1 ↔ v 0 = v 2 ∧ v 1 = v 3 := by
  simp only [L1, AddMonoidHom.mem_ker, homL1, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.mk_eq_zero, zmod2_add_eq_zero_iff]

lemma mem_L2_iff (v : V4) : v ∈ L2 ↔ v 0 = v 3 ∧ v 1 = v 2 := by
  simp only [L2, AddMonoidHom.mem_ker, homL2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.mk_eq_zero, zmod2_add_eq_zero_iff]

lemma L1_isotropic : ∀ x ∈ L1, q4 x = 0 := by
  intro x hx
  rw [mem_L1_iff] at hx
  rw [q4_eq_zero_iff]
  simp only [Q4int, hx.1, hx.2]
  omega

lemma L2_isotropic : ∀ x ∈ L2, q4 x = 0 := by
  intro x hx
  rw [mem_L2_iff] at hx
  rw [q4_eq_zero_iff]
  simp only [Q4int, hx.1, hx.2]
  omega


lemma dot4_va (x : V4) : dot4 x va = x 0 + x 2 := by
  simp [dot4, va]
lemma dot4_vb (x : V4) : dot4 x vb = x 1 + x 3 := by
  simp [dot4, vb]
lemma dot4_va' (x : V4) : dot4 x va' = x 0 + x 3 := by
  simp [dot4, va']
lemma dot4_vb' (x : V4) : dot4 x vb' = x 1 + x 2 := by
  simp [dot4, vb']

lemma L1_maximal : ∀ x : V4, (∀ y ∈ L1, polar q4 x y = 0) → x ∈ L1 := by
  intro x hx
  rw [mem_L1_iff]
  have h1 := hx va (by rw [mem_L1_iff]; decide)
  have h2 := hx vb (by rw [mem_L1_iff]; decide)
  rw [polar_q4, dot4_va] at h1
  rw [polar_q4, dot4_vb] at h2
  exact ⟨(zmod2_add_eq_zero_iff _ _).mp ((Q2_eq_zero_iff _).mp h1),
    (zmod2_add_eq_zero_iff _ _).mp ((Q2_eq_zero_iff _).mp h2)⟩

lemma L2_maximal : ∀ x : V4, (∀ y ∈ L2, polar q4 x y = 0) → x ∈ L2 := by
  intro x hx
  rw [mem_L2_iff]
  have h1 := hx va' (by rw [mem_L2_iff]; decide)
  have h2 := hx vb' (by rw [mem_L2_iff]; decide)
  rw [polar_q4, dot4_va'] at h1
  rw [polar_q4, dot4_vb'] at h2
  exact ⟨(zmod2_add_eq_zero_iff _ _).mp ((Q2_eq_zero_iff _).mp h1),
    (zmod2_add_eq_zero_iff _ _).mp ((Q2_eq_zero_iff _).mp h2)⟩

theorem L1_isLagrangian : IsLagrangian q4 L1 :=
  ⟨L1_isotropic, L1_maximal⟩

theorem L2_isLagrangian : IsLagrangian q4 L2 :=
  ⟨L2_isotropic, L2_maximal⟩

/-- The two Lagrangians are distinct. -/
lemma L1_ne_L2 : L1 ≠ L2 := by
  intro h
  have hmem : va ∈ L2 := by rw [← h]; rw [mem_L1_iff]; decide
  rw [mem_L2_iff] at hmem
  exact absurd hmem.1 (by decide)

/-! ### The form is real and `L1` is not characteristic -/

def tauFun (v : V4) : V4 := ![v 0, v 1, v 3, v 2]

def tauEquiv : V4 ≃+ V4 where
  toFun := tauFun
  invFun := tauFun
  left_inv := by intro v; ext i; fin_cases i <;> simp [tauFun]
  right_inv := by intro v; ext i; fin_cases i <;> simp [tauFun]
  map_add' := by intro x y; ext i; fin_cases i <;> simp [tauFun]

lemma tauEquiv_isometry : ∀ x, q4 (tauEquiv x) = q4 x := by
  intro v
  have h : Q4int (tauFun v) = Q4int v := by
    simp [Q4int, tauFun]
    ring
  change q4 (tauFun v) = q4 v
  simp only [q4, h]

theorem L1_not_characteristic :
    ∃ e : V4 ≃+ V4, (∀ x, q4 (e x) = q4 x) ∧ ∃ x ∈ L1, e x ∉ L1 := by
  refine ⟨tauEquiv, tauEquiv_isometry, va, ?_, ?_⟩
  · rw [mem_L1_iff]; decide
  · intro h
    rw [mem_L1_iff] at h
    exact absurd h.1 (by decide)

def revFun (v : V4) : V4 := ![v 3, v 2, v 1, v 0]

def revEquiv : V4 ≃+ V4 where
  toFun := revFun
  invFun := revFun
  left_inv := by intro v; ext i; fin_cases i <;> simp [revFun]
  right_inv := by intro v; ext i; fin_cases i <;> simp [revFun]
  map_add' := by intro x y; ext i; fin_cases i <;> simp [revFun]

lemma QZ.neg_div4 (a : ℤ) :
    - ((((a : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ))
      = ((((-a : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) := by
  rw [← AddCircle.coe_neg]
  congr 1
  push_cast
  ring

lemma revEquiv_anti : IsAntiIsometry q4 revEquiv := by
  intro v
  change ((((((Q4int (revFun v) : ℕ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ))
      = - ((((((Q4int v : ℕ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ))
  rw [QZ.neg_div4 ((Q4int v : ℕ) : ℤ)]
  rw [QZ.coe_div_eq_iff (n := 4) (by norm_num)]
  have hsum : Q4int (revFun v) + Q4int v
      = 4 * ((v 0).val + (v 1).val + (v 2).val + (v 3).val) := by
    simp [Q4int, revFun]
    ring
  push_cast
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact ⟨(v 0).val + (v 1).val + (v 2).val + (v 3).val, hsum⟩

theorem q4_isReal : IsReal q4 := ⟨revEquiv, revEquiv_anti⟩

/-! ### The failure of the Lagrangian criterion at order 16 -/

lemma polar_antiIsometry {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) {e : A ≃+ A} (he : IsAntiIsometry q e) (x y : A) :
    polar q (e x) (e y) = - polar q x y := by
  have h1 : e x + e y = e (x + y) := (e.map_add x y).symm
  simp only [polar, h1, he (x + y), he x, he y]
  abel

lemma dot4_self_vc (w : V4) : dot4 w vc = dot4 w w := by
  have h : ∀ a : ZMod 2, a * a = a := by
    intro a; fin_cases a <;> rfl
  simp [dot4, vc, h]

def cycFun (v : V4) : V4 := ![v 1, v 0 + v 1, v 1, v 0 + v 1]

lemma cycFun_mem_L1 (v : V4) : cycFun v ∈ L1 := by
  rw [mem_L1_iff]
  simp [cycFun]

def phi : L1 →+ L1 where
  toFun x := ⟨cycFun x.1, cycFun_mem_L1 x.1⟩
  map_zero' := by ext i; fin_cases i <;> simp [cycFun]
  map_add' := by intro x y; ext i; fin_cases i <;> simp [cycFun] <;> ring

lemma zmod2_add_cancel_self (a b : ZMod 2) : b + (a + b) = a := by
  rw [add_comm b (a + b), add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma phi_cube (x : L1) : phi (phi (phi x)) = x := by
  have hx := (mem_L1_iff x.1).mp x.2
  ext i
  fin_cases i <;> simp [phi, cycFun, hx.1, hx.2] <;> exact zmod2_add_cancel_self _ _

def phiEquiv : L1 ≃+ L1 where
  toFun := phi
  invFun := fun x => phi (phi x)
  left_inv := by intro x; exact phi_cube x
  right_inv := by intro x; exact phi_cube x
  map_add' := phi.map_add

lemma phi_va : phiEquiv ⟨va, by rw [mem_L1_iff]; decide⟩
    = ⟨vb, by rw [mem_L1_iff]; decide⟩ := by
  ext i; fin_cases i <;> simp [phiEquiv, phi, cycFun, va, vb]

lemma phi_vb : phiEquiv ⟨vb, by rw [mem_L1_iff]; decide⟩
    = ⟨vc, by rw [mem_L1_iff]; decide⟩ := by
  ext i; fin_cases i <;> simp [phiEquiv, phi, cycFun, vb, vc]

/-- **Theorem `thm:q5lagr`, non-characteristic order-16 example.** On
`A = (Z/2)^4` with `q = (x_1^2+x_2^2+3x_3^2+3x_4^2)/4`, the 3-cycle of the
Lagrangian `L1 = {(a,b,a,b)}` does not extend to an anti-isometry of `A`. -/
theorem q5lagr_Z2_4_failure :
    ∃ φ : L1 ≃+ L1, ¬ ∃ σ : V4 ≃+ V4,
      IsAntiIsometry q4 σ ∧ ∀ l : L1, σ l.1 = (φ l).1 := by
  refine ⟨phiEquiv, ?_⟩
  rintro ⟨σ, hanti, hrest⟩
  have hpolar := polar_antiIsometry isQuadraticForm_q4 hanti
  have hvb : σ vb = vc := by
    have h := hrest ⟨vb, by rw [mem_L1_iff]; decide⟩
    have h2 : (phiEquiv ⟨vb, by rw [mem_L1_iff]; decide⟩).1 = vc := by
      rw [phi_vb]
    rw [← h2]
    exact h
  -- Step 1: dot (σ e0) vc = 0
  have hd1 : dot4 (σ e0) vc = 0 := by
    have h := hpolar e0 vb
    rw [hvb] at h
    rw [polar_q4, polar_q4] at h
    have h0 : dot4 e0 vb = 0 := by simp [dot4, e0, vb]
    rw [h0, Q2_zero, neg_zero] at h
    exact (Q2_eq_zero_iff _).mp h
  -- Step 2: dot (σ e0) (σ e0) = 1
  have hd2 : dot4 (σ e0) (σ e0) = 1 := by
    have h := hpolar e0 e0
    rw [polar_q4, polar_q4, Q2_neg_self] at h
    have h' : dot4 (σ e0) (σ e0) = dot4 e0 e0 := Q2_inj h
    rw [h']
    simp [dot4, e0]
  have hsame := dot4_self_vc (σ e0)
  rw [hd1, hd2] at hsame
  exact absurd hsame (by decide)


/-! ## Number of roots of `a^2 = -1` in `ZMod m` -/

section RootCount

/-- The natural-number roots of `a^2 + 1 ≡ 0` mod `n` in `[0, n)`. -/
def RootNat (n : ℕ) := {a : ℕ // a < n ∧ n ∣ a ^ 2 + 1}

lemma rootNat_card_eq_zmod (n : ℕ) (hn : n ≠ 0) :
    Nat.card (RootNat n) = Nat.card {a : ZMod n // a ^ 2 = -1} := by
  haveI : NeZero n := ⟨hn⟩
  refine Nat.card_congr ?_
  refine
    { toFun := fun a => ⟨(a.1 : ZMod n), ?_⟩
      invFun := fun a => ⟨a.1.val, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h : ((a.1 ^ 2 + 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr a.2.2
    push_cast at h
    linear_combination h
  · exact ZMod.val_lt a.1
  · have h : ((a.1.val ^ 2 + 1 : ℕ) : ZMod n) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, a.2]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  · intro a
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt a.2.1
  · intro a
    apply Subtype.ext
    exact ZMod.natCast_zmod_val a.1

/-- The number of roots of `a^2 = -1` in `ZMod p`, `p` an odd prime. -/
lemma card_roots_zmod_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {a : ZMod p // a ^ 2 = -1} = if p % 4 = 1 then 2 else 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hodd := hp.odd_of_ne_two hp2
    rw [Nat.odd_iff] at hodd
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h4 : p % 4 = 1
  · rw [if_pos h4]
    have hsq : IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    obtain ⟨r, hr⟩ := hsq
    have hset : (Finset.univ.filter (fun a : ZMod p => a ^ 2 = -1)) = {r, -r} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ha
        have h2 : a ^ 2 = r ^ 2 := by rw [ha, hr, sq]
        have h : (a - r) * (a + r) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h with h1 | h1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
      · rintro (h | h)
        · rw [h]; rw [sq]; exact hr.symm
        · rw [h, neg_sq]; rw [sq]; exact hr.symm
    rw [hset, Finset.card_eq_two]
    refine ⟨r, -r, ?_, rfl⟩
    intro hrr
    have h3 : r + r = 0 := by linear_combination hrr
    have h2 : (2 : ZMod p) * r = 0 := by linear_combination h3
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hle := Nat.le_of_dvd (by norm_num) h'
      have h2le := hp.two_le
      omega
    have hr0 : r = 0 := (mul_eq_zero.mp h2).resolve_left h2ne
    rw [hr0, zero_mul] at hr
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg Neg.neg hr)
  · rw [if_neg h4]
    have hns : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ha
    exact hns ⟨a, by rw [← sq]; exact ha.symm⟩

/-- Existence of a Hensel lift of a root of `a^2 = -1` from `ZMod (p^k)` to `ZMod (p^(k+1))`
(to a natural number `b + t p^k`). -/
lemma exists_lift_t (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (b : RootNat (p ^ k)) :
    ∃ t < p, p ∣ (b.1 ^ 2 + 1) / p ^ k + 2 * b.1 * t := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpk_dvd_p : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
  have hbd : p ∣ b.1 ^ 2 + 1 := dvd_trans hpk_dvd_p b.2.2
  have hpb : ¬ p ∣ b.1 := by
    intro h
    have h1 : p ∣ b.1 ^ 2 := dvd_pow h (by norm_num)
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hbd
    exact hp.not_dvd_one h2
  have hp2b : ¬ p ∣ 2 * b.1 := by
    intro h
    rcases hp.dvd_mul.mp h with h2 | hb
    · have hle := Nat.le_of_dvd (by norm_num) h2
      have h2le := hp.two_le
      omega
    · exact hpb hb
  let u : ZMod p := ((2 * b.1 : ℕ) : ZMod p)
  have hu : u ≠ 0 := by
    simp only [u]
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  let tz : ZMod p := -(((b.1 ^ 2 + 1) / p ^ k : ℕ) : ZMod p) * u⁻¹
  refine ⟨tz.val, ZMod.val_lt tz, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show ((tz.val : ℕ) : ZMod p) = tz from ZMod.natCast_zmod_val tz]
  show (((b.1 ^ 2 + 1) / p ^ k : ℕ) : ZMod p) + 2 * (b.1 : ZMod p) * tz = 0
  have hu2 : 2 * (b.1 : ZMod p) = u := by
    simp only [u]; push_cast; ring
  rw [hu2]
  have hmul : u * ((((b.1 ^ 2 + 1) / p ^ k : ℕ) : ZMod p) * u⁻¹)
      = (((b.1 ^ 2 + 1) / p ^ k : ℕ) : ZMod p) := by
    rw [← mul_assoc, mul_comm u, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  simp only [tz]
  rw [neg_mul, mul_neg, hmul, add_neg_cancel]

lemma lift_exists (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (b : RootNat (p ^ k)) :
    ∃ a : RootNat (p ^ (k + 1)), a.1 % p ^ k = b.1 := by
  obtain ⟨t, ht, hdvd⟩ := exists_lift_t p k hp hp2 hk b
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hbq : p ^ k * ((b.1 ^ 2 + 1) / p ^ k) = b.1 ^ 2 + 1 := Nat.mul_div_cancel' b.2.2
  refine ⟨⟨b.1 + t * p ^ k, ?_, ?_⟩, ?_⟩
  · have ht1 : t ≤ p - 1 := by omega
    have h1 : t * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ ht1
    have h2 : b.1 < p ^ k := b.2.1
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc b.1 + t * p ^ k < p ^ k + (p - 1) * p ^ k := by omega
      _ = p ^ (k + 1) := by
        rw [pow_succ]
        have h : p ^ k + (p - 1) * p ^ k = (1 + (p - 1)) * p ^ k := by rw [add_mul, one_mul]
        rw [h, show 1 + (p - 1) = p by omega, mul_comm]
  · have hexp : (b.1 + t * p ^ k) ^ 2 + 1
        = p ^ k * (((b.1 ^ 2 + 1) / p ^ k + 2 * b.1 * t) + t ^ 2 * p ^ k) := by
      rw [mul_add, mul_add, hbq]
      ring
    rw [hexp, pow_succ]
    apply mul_dvd_mul_left
    have hpk_dvd : p ∣ t ^ 2 * p ^ k :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega : k ≠ 0)) _
    exact dvd_add hdvd hpk_dvd
  · rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt b.2.1

lemma rootNat_mod_inj (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    {a a' : RootNat (p ^ (k + 1))} (h : a.1 % p ^ k = a'.1 % p ^ k) : a = a' := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpk_dvd_p : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
  have hha : a.1 = a.1 % p ^ k + (a.1 / p ^ k) * p ^ k := by
    have hdiv := Nat.div_add_mod a.1 (p ^ k)
    calc a.1 = p ^ k * (a.1 / p ^ k) + a.1 % p ^ k := hdiv.symm
      _ = a.1 % p ^ k + (a.1 / p ^ k) * p ^ k := by ring
  have hha' : a'.1 = a.1 % p ^ k + (a'.1 / p ^ k) * p ^ k := by
    have hdiv := Nat.div_add_mod a'.1 (p ^ k)
    calc a'.1 = p ^ k * (a'.1 / p ^ k) + a'.1 % p ^ k := hdiv.symm
      _ = a'.1 % p ^ k + (a'.1 / p ^ k) * p ^ k := by ring
      _ = a.1 % p ^ k + (a'.1 / p ^ k) * p ^ k := by rw [h]
  have hta : a.1 / p ^ k < p := by
    rw [Nat.div_lt_iff_lt_mul hpk]
    calc a.1 < p ^ (k + 1) := a.2.1
      _ = p * p ^ k := by rw [pow_succ, mul_comm]
  have hta' : a'.1 / p ^ k < p := by
    rw [Nat.div_lt_iff_lt_mul hpk]
    calc a'.1 < p ^ (k + 1) := a'.2.1
      _ = p * p ^ k := by rw [pow_succ, mul_comm]
  have hb_dvd : p ^ k ∣ (a.1 % p ^ k) ^ 2 + 1 := by
    have h1 : p ^ k ∣ a.1 ^ 2 + 1 := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) a.2.2
    have hmod : a.1 % p ^ k ≡ a.1 [MOD p ^ k] := Nat.mod_modEq a.1 (p ^ k)
    have hsq : (a.1 % p ^ k) ^ 2 ≡ a.1 ^ 2 [MOD p ^ k] := hmod.pow 2
    have hsum : (a.1 % p ^ k) ^ 2 + 1 ≡ a.1 ^ 2 + 1 [MOD p ^ k] :=
      hsq.add (Nat.ModEq.refl 1)
    rw [Nat.ModEq] at hsum
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [hsum, Nat.dvd_iff_mod_eq_zero.mp h1]
  have hcongr : ∀ t : ℕ,
      p ^ (k + 1) ∣ (a.1 % p ^ k + t * p ^ k) ^ 2 + 1 →
      p ∣ ((a.1 % p ^ k) ^ 2 + 1) / p ^ k + 2 * (a.1 % p ^ k) * t := by
    intro t ht
    have hbq : p ^ k * (((a.1 % p ^ k) ^ 2 + 1) / p ^ k)
        = (a.1 % p ^ k) ^ 2 + 1 := Nat.mul_div_cancel' hb_dvd
    have hexp : (a.1 % p ^ k + t * p ^ k) ^ 2 + 1
        = p ^ k * ((((a.1 % p ^ k) ^ 2 + 1) / p ^ k + 2 * (a.1 % p ^ k) * t)
            + t ^ 2 * p ^ k) := by
      rw [mul_add, mul_add, hbq]
      ring
    have ht2 : p ^ k * p ∣ p ^ k * ((((a.1 % p ^ k) ^ 2 + 1) / p ^ k
        + 2 * (a.1 % p ^ k) * t) + t ^ 2 * p ^ k) := by
      rw [← pow_succ, ← hexp]
      exact ht
    have ht' : p ∣ (((a.1 % p ^ k) ^ 2 + 1) / p ^ k + 2 * (a.1 % p ^ k) * t)
        + t ^ 2 * p ^ k := Nat.dvd_of_mul_dvd_mul_left hpk ht2
    have hY : p ∣ t ^ 2 * p ^ k := dvd_mul_of_dvd_right hpk_dvd_p _
    rw [add_comm] at ht'
    exact (Nat.dvd_add_right hY).mp ht'
  have hroot1 : p ^ (k + 1) ∣ (a.1 % p ^ k + (a.1 / p ^ k) * p ^ k) ^ 2 + 1 := by
    rw [← hha]; exact a.2.2
  have hroot2 : p ^ (k + 1) ∣ (a.1 % p ^ k + (a'.1 / p ^ k) * p ^ k) ^ 2 + 1 := by
    rw [← hha']; exact a'.2.2
  have h1 := hcongr (a.1 / p ^ k) hroot1
  have h2 := hcongr (a'.1 / p ^ k) hroot2
  have hta_eq : a.1 / p ^ k = a'.1 / p ^ k := by
    have hu : ((2 * (a.1 % p ^ k) : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hh
      rcases hp.dvd_mul.mp hh with h2 | hb
      · have hle := Nat.le_of_dvd (by norm_num) h2
        have h2le := hp.two_le
        omega
      · have h1' : p ∣ (a.1 % p ^ k) ^ 2 := dvd_pow hb (by norm_num)
        have hb' : p ∣ (a.1 % p ^ k) ^ 2 + 1 := dvd_trans hpk_dvd_p hb_dvd
        exact hp.not_dvd_one ((Nat.dvd_add_right h1').mp hb')
    have e1 : ((((a.1 % p ^ k) ^ 2 + 1) / p ^ k : ℕ) : ZMod p)
        + ((2 * (a.1 % p ^ k) : ℕ) : ZMod p) * ((a.1 / p ^ k : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h1
    have e2 : ((((a.1 % p ^ k) ^ 2 + 1) / p ^ k : ℕ) : ZMod p)
        + ((2 * (a.1 % p ^ k) : ℕ) : ZMod p) * ((a'.1 / p ^ k : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h2
    have hsub : ((2 * (a.1 % p ^ k) : ℕ) : ZMod p)
        * (((a.1 / p ^ k : ℕ) : ZMod p) - ((a'.1 / p ^ k : ℕ) : ZMod p)) = 0 := by
      linear_combination e1 - e2
    have hzero : ((a.1 / p ^ k : ℕ) : ZMod p) - ((a'.1 / p ^ k : ℕ) : ZMod p) = 0 :=
      (mul_eq_zero.mp hsub).resolve_left hu
    have heq : ((a.1 / p ^ k : ℕ) : ZMod p) = ((a'.1 / p ^ k : ℕ) : ZMod p) :=
      sub_eq_zero.mp hzero
    have hmodp : (a.1 / p ^ k) % p = (a'.1 / p ^ k) % p :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
    rwa [Nat.mod_eq_of_lt hta, Nat.mod_eq_of_lt hta'] at hmodp
  apply Subtype.ext
  rw [hha, hha', hta_eq]

lemma rootNat_prime_pow_step (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    Nat.card (RootNat (p ^ (k + 1))) = Nat.card (RootNat (p ^ k)) := by
  let f : RootNat (p ^ (k + 1)) → RootNat (p ^ k) := fun a =>
    ⟨a.1 % p ^ k, by
      have hpk : 0 < p ^ k := pow_pos hp.pos k
      refine ⟨Nat.mod_lt _ hpk, ?_⟩
      have h1 : p ^ k ∣ a.1 ^ 2 + 1 := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) a.2.2
      have hmod : a.1 % p ^ k ≡ a.1 [MOD p ^ k] := Nat.mod_modEq _ _
      have hsq : (a.1 % p ^ k) ^ 2 ≡ a.1 ^ 2 [MOD p ^ k] := hmod.pow 2
      have hsum : (a.1 % p ^ k) ^ 2 + 1 ≡ a.1 ^ 2 + 1 [MOD p ^ k] :=
        hsq.add (Nat.ModEq.refl 1)
      rw [Nat.ModEq] at hsum
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [hsum, Nat.dvd_iff_mod_eq_zero.mp h1]⟩
  have hf_surj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := lift_exists p k hp hp2 hk b
    exact ⟨a, by apply Subtype.ext; exact ha⟩
  have hf_inj : Function.Injective f := by
    intro a a' h
    exact rootNat_mod_inj p k hp hp2 hk (congrArg Subtype.val h)
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

lemma card_roots_zmod_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    Nat.card {a : ZMod (p ^ k) // a ^ 2 = -1} = if p % 4 = 1 then 2 else 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  induction k' with
  | zero =>
    rw [pow_one]
    exact card_roots_zmod_prime p hp hp2
  | succ k' ih =>
    have hstep : Nat.card (RootNat (p ^ (k' + 2))) = Nat.card (RootNat (p ^ (k' + 1))) :=
      rootNat_prime_pow_step p (k' + 1) hp hp2 (by omega)
    have hz1 := rootNat_card_eq_zmod (p ^ (k' + 2)) (pow_ne_zero _ hp.ne_zero)
    have hz2 := rootNat_card_eq_zmod (p ^ (k' + 1)) (pow_ne_zero _ hp.ne_zero)
    rw [← hz1, hstep, hz2]
    exact ih (by omega)

lemma card_roots_zmod_mul (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    Nat.card {a : ZMod (m * n) // a ^ 2 = -1}
      = Nat.card {a : ZMod m // a ^ 2 = -1} * Nat.card {a : ZMod n // a ^ 2 = -1} := by
  haveI : NeZero m := ⟨hm⟩
  haveI : NeZero n := ⟨hn⟩
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero hm hn⟩
  let e := ZMod.chineseRemainder hcop
  have key : ∀ (x : ZMod m × ZMod n), x ^ 2 = -1 ↔ x.1 ^ 2 = -1 ∧ x.2 ^ 2 = -1 := by
    intro x
    rw [Prod.ext_iff]
    simp [pow_two]
  have eqv : {a : ZMod (m * n) // a ^ 2 = -1} ≃
      ({a : ZMod m // a ^ 2 = -1} × {a : ZMod n // a ^ 2 = -1}) :=
  { toFun := fun a =>
      (⟨(e a.1).1, ((key (e a.1)).mp (by rw [← map_pow, a.2, map_neg, map_one])).1⟩,
       ⟨(e a.1).2, ((key (e a.1)).mp (by rw [← map_pow, a.2, map_neg, map_one])).2⟩)
    invFun := fun b =>
      ⟨e.symm (b.1.1, b.2.1), by
        rw [← map_pow, (key (b.1.1, b.2.1)).mpr ⟨b.1.2, b.2.2⟩, map_neg, map_one]⟩
    left_inv := by
      intro a
      apply Subtype.ext
      simp only
      rw [RingEquiv.symm_apply_apply]
    right_inv := by
      intro b
      ext <;> simp }
  rw [Nat.card_congr eqv, Nat.card_prod]

lemma card_roots_zmod_eq_prod (m : ℕ) (hm : Odd m) :
    Nat.card {a : ZMod m // a ^ 2 = -1} =
      ∏ p ∈ m.primeFactors, (if p % 4 = 1 then 2 else 0) := by
  have hm0 : m ≠ 0 := by
    rcases hm with ⟨k, hk⟩
    omega
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hcard : Nat.card {a : ZMod 1 // a ^ 2 = -1} = 1 := by
        rw [Nat.card_eq_fintype_card]
        have hs : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
        haveI : Unique {a : ZMod 1 // a ^ 2 = -1} :=
          { default := ⟨0, hs.elim _ _⟩
            uniq := fun x => Subtype.ext (hs.elim _ _) }
        exact Fintype.card_unique
      rw [hcard, Nat.primeFactors_one, Finset.prod_empty]
    · have hm2 : 1 < m := by omega
      obtain ⟨p, hpmem⟩ := Nat.nonempty_primeFactors.mpr hm2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpmem
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        obtain ⟨t, ht⟩ := hpdvd
        rw [ht] at hm
        simp [Nat.odd_iff] at hm
      have hfact : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm0 hpdvd
      set e := m.factorization p
      set q := p ^ e
      set r := m / q
      have hqr : q * r = m := by
        have hd : q ∣ m := by
          simpa using Nat.ordProj_dvd m p
        exact Nat.mul_div_cancel' hd
      have hq0 : q ≠ 0 := pow_ne_zero e hp.ne_zero
      have hr0 : r ≠ 0 := by
        intro h
        rw [h, mul_zero] at hqr
        exact hm0 hqr.symm
      have hq1 : 1 < q := by
        have hle : p ≤ q := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hfact
        have h2le := hp.two_le
        omega
      have hcop : q.Coprime r := by
        have hp_cop : p.Coprime r := by
          simpa [r] using Nat.coprime_ordCompl hp hm0
        exact hp_cop.pow_left e
      have hq_odd : Odd q := (hp.odd_of_ne_two hp2).pow
      have hr_odd : Odd r := by
        have hmul : Odd (q * r) := by rw [hqr]; exact hm
        exact (Nat.odd_mul.mp hmul).2
      have hpnr : p ∉ r.primeFactors := by
        intro hmem
        have hdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hmem
        exact Nat.not_dvd_ordCompl hp hm0 (by simpa [r] using hdvd)
      have hpfq : q.primeFactors = {p} := by
        rw [show q = p ^ e from rfl, Nat.primeFactors_pow p (by omega : e ≠ 0)]
        exact hp.primeFactors
      have hpfm : m.primeFactors = insert p r.primeFactors := by
        have hmul : m.primeFactors = q.primeFactors ∪ r.primeFactors := by
          rw [← hqr]; exact Nat.primeFactors_mul hq0 hr0
        rw [hmul, hpfq]
        ext x
        simp [Finset.mem_insert, Finset.mem_union]
      by_cases hr1 : r = 1
      · have hmq : m = p ^ e := by rw [← hqr, hr1, mul_one]
        rw [hmq, card_roots_zmod_prime_pow p e hp hp2 (by omega : 1 ≤ e)]
        rw [hpfq]
        simp
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        have hr1lt : 1 < r := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hrpos) (Ne.symm hr1)
        have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        have hq_lt : q < m := by
          rw [← hqr]
          calc q = q * 1 := (mul_one q).symm
            _ < q * r := Nat.mul_lt_mul_of_pos_left hr1lt hqpos
        have hr_lt : r < m := by
          rw [← hqr]
          calc r = 1 * r := (one_mul r).symm
            _ < q * r := Nat.mul_lt_mul_of_pos_right hq1 hrpos
        have hsplit : Nat.card {a : ZMod m // a ^ 2 = -1}
            = Nat.card {a : ZMod q // a ^ 2 = -1} * Nat.card {a : ZMod r // a ^ 2 = -1} := by
          rw [← hqr]
          exact card_roots_zmod_mul q r hq0 hr0 hcop
        rw [hsplit, ih q hq_lt hq_odd hq0, ih r hr_lt hr_odd hr0,
          hpfm, Finset.prod_insert hpnr]
        have hprodq : ∏ x ∈ q.primeFactors, (if x % 4 = 1 then 2 else 0)
            = (if p % 4 = 1 then 2 else 0) := by
          rw [hpfq]
          simp
        rw [hprodq]

/-- **The root count `2^{ω(m)}`.** For odd `m`, the number of `a : ZMod m` with
`a^2 = -1` is `2^{ω(m)}` if every prime divisor of `m` is `1 mod 4`, and `0` otherwise. -/
theorem card_sq_eq_neg_one_zmod (m : ℕ) (hm : Odd m) :
    Nat.card {a : ZMod m // a ^ 2 = -1} =
      if ∀ p ∈ m.primeFactors, p % 4 = 1 then 2 ^ m.primeFactors.card else 0 := by
  rw [card_roots_zmod_eq_prod m hm]
  by_cases hall : ∀ p ∈ m.primeFactors, p % 4 = 1
  · rw [if_pos hall]
    have h : ∀ p ∈ m.primeFactors, (if p % 4 = 1 then 2 else 0) = 2 := by
      intro p hp
      exact if_pos (hall p hp)
    rw [Finset.prod_congr rfl h]
    simp
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨p, hp, hp4⟩ := hall
    exact Finset.prod_eq_zero hp (if_neg hp4)

end RootCount




/-! ## Minimality of the Lagrangian failure at order 16: orders 4 and 9 -/

section Minimality

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

/-- `ZMod 4` has no Lagrangian for any finite metric group structure. -/
theorem zmod4_no_lagrangian (q : ZMod 4 → QZ) (hq : IsFiniteMetricGroup q)
    (L : AddSubgroup (ZMod 4)) : ¬ IsLagrangian q L := by
  intro hL
  obtain ⟨hform, hnd⟩ := hq
  have hq1 : q 1 ≠ 0 := by
    intro h1
    have hrad : ∀ y : ZMod 4, polar q 1 y = 0 := by
      intro y
      have hy : y = (y.val : ℕ) • (1 : ZMod 4) := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hy, hform.polar_nsmul_right, hform.polar_self, h1]
      simp
    exact absurd (hnd 1 hrad) (by decide)
  have hq2 : q 2 ≠ 0 := by
    intro h2
    have hb : polar q 2 1 = q 2 := by
      have h2eq : (2 : ℕ) • (1 : ZMod 4) = (2 : ZMod 4) := by
        rw [nsmul_eq_mul]; norm_num
      have h21 : polar q 2 1 = (2 : ℕ) • polar q 1 1 := by
        conv_lhs => rw [← h2eq]
        exact hform.polar_nsmul_left 2 1 1
      have hL : polar q 2 1 = (4 : ℕ) • q 1 := by
        rw [h21, hform.polar_self, ← mul_nsmul]
      have hR : q 2 = (4 : ℕ) • q 1 := by
        rw [← h2eq, hform.q_nsmul]
        norm_num
      rw [hL, hR]
    have hrad : ∀ y : ZMod 4, polar q 2 y = 0 := by
      intro y
      have hy : y = (y.val : ℕ) • (1 : ZMod 4) := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hy, hform.polar_nsmul_right, hb, h2, nsmul_zero]
    exact absurd (hnd 2 hrad) (by decide)
  have h2not : (2 : ZMod 4) ∉ L := fun h2mem => hq2 (hL.1 2 h2mem)
  have hmem0 : ∀ x ∈ L, x = 0 := by
    intro x hx
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := zmod4_cases x
    rcases hcases with h | h | h | h
    · exact h
    · rw [h] at hx
      exact absurd (hL.1 1 hx) hq1
    · rw [h] at hx
      exact absurd hx h2not
    · rw [h] at hx
      have h3 : (3 : ZMod 4) = -1 := by decide
      have hq3 : q 3 = q 1 := by rw [h3, hform.map_neg]
      have hq30 : q 3 = 0 := hL.1 3 hx
      rw [hq3] at hq30
      exact absurd hq30 hq1
  have h1mem : (1 : ZMod 4) ∈ L := by
    apply hL.2 1
    intro y hy
    rw [hmem0 y hy]
    exact hform.polar_zero_right 1
  exact absurd (hmem0 1 h1mem) (by decide)

/-- `ZMod 9` admits no real finite metric group structure: every anti-isometry is
impossible. -/
theorem zmod9_not_real (q : ZMod 9 → QZ) (hq : IsFiniteMetricGroup q) : ¬ IsReal q := by
  rintro ⟨σ, hanti⟩
  obtain ⟨hform, hnd⟩ := hq
  have hq1_ne : q 1 ≠ 0 := by
    intro h1
    have hrad : ∀ y : ZMod 9, polar q 1 y = 0 := by
      intro y
      have hy : y = (y.val : ℕ) • (1 : ZMod 9) := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hy, hform.polar_nsmul_right, hform.polar_self, h1]
      simp
    exact absurd (hnd 1 hrad) (by decide)
  let u : ZMod 9 := σ 1
  have hqu : q u = - q 1 := hanti 1
  have hqu2 : q u = ((u.val : ℕ) ^ 2) • q 1 := by
    have hu : u = (u.val : ℕ) • (1 : ZMod 9) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hu]
    exact hform.q_nsmul u.val 1
  have hsum : ((u.val : ℕ) ^ 2 + 1) • q 1 = 0 := by
    rw [add_nsmul, one_nsmul, ← hqu2, hqu]
    abel
  have h9 : (9 : ℕ) • q 1 = 0 := by
    have h81 : (81 : ℕ) • q 1 = 0 := by
      have h := hform.q_nsmul 9 (1 : ZMod 9)
      rw [show (9 : ℕ) • (1 : ZMod 9) = 0 by decide, hform.map_zero] at h
      exact h.symm
    have h18 : (18 : ℕ) • q 1 = 0 := by
      have h := hform.polar_nsmul_right 9 (1 : ZMod 9) 1
      rw [show (9 : ℕ) • (1 : ZMod 9) = 0 by decide, hform.polar_zero_right] at h
      rw [hform.polar_self, ← mul_nsmul] at h
      exact h.symm
    have hsplit : (81 : ℕ) • q 1 = (9 : ℕ) • q 1 + (4 : ℕ) • ((18 : ℕ) • q 1) := by
      rw [← mul_nsmul, ← add_nsmul]
    rw [h81, h18, nsmul_zero, add_zero] at hsplit
    exact hsplit.symm
  -- write `q 1 = [m / k]` with `k = u.val^2 + 1` and `m < k`
  have hkpos : 0 < (u.val : ℕ) ^ 2 + 1 := Nat.succ_pos _
  obtain ⟨m, hmk, hmq⟩ :=
    (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (u := q 1) (n := (u.val : ℕ) ^ 2 + 1)
      hkpos).mp hsum
  have hmq' : q 1 = ((((m : ℝ) / (((u.val : ℕ) ^ 2 + 1 : ℕ) : ℝ)) : ℝ) : QZ) := by
    rw [← hmq]
    push_cast
    ring
  -- from `9 • q 1 = 0` get `k ∣ 9 * m`
  have hdvd : (((u.val : ℕ) ^ 2 + 1) : ℕ) ∣ 9 * m := by
    have h9' : (9 : ℕ) • q 1 = 0 := h9
    rw [hmq'] at h9'
    rw [← AddCircle.coe_nsmul] at h9'
    have hzero : (((((9 * m : ℕ) : ℝ) / (((u.val : ℕ) ^ 2 + 1 : ℕ) : ℝ)) : ℝ) : QZ) = 0 := by
      convert h9' using 1
      push_cast
      ring
    have h0 : (((9 * m : ℕ) : ℤ) : ZMod (((u.val : ℕ) ^ 2 + 1 : ℕ))) = 0 := by
      have h := (QZ.coe_div_eq_iff (a := ((9 * m : ℕ) : ℤ)) (b := 0)
        (n := ((u.val : ℕ) ^ 2 + 1 : ℕ)) (by omega)).mp ?_
      · simpa using h
      · have h0' : ((((0 : ℤ) : ℝ) / (((u.val : ℕ) ^ 2 + 1 : ℕ) : ℝ) : ℝ) : QZ) = 0 := by simp
        exact hzero.trans h0'.symm
    exact (ZMod.natCast_eq_zero_iff (9 * m) ((u.val : ℕ) ^ 2 + 1)).mp (by simpa using h0)
  have hcop : Nat.Coprime (((u.val : ℕ) ^ 2 + 1)) 9 := by
    have hlt := u.val_lt
    interval_cases u.val <;> decide
  have hk_dvd_m : ((u.val : ℕ) ^ 2 + 1) ∣ m := by
    rw [mul_comm] at hdvd
    exact (hcop.dvd_mul_right).mp hdvd
  have hm0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hk_dvd_m hmk
  rw [hm0] at hmq'
  refine hq1_ne ?_
  simpa using hmq'

abbrev A2 := ZMod 2 × ZMod 2

lemma A2_four (v w x : A2) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    x = 0 ∨ x = v ∨ x = w ∨ x = v + w := by
  obtain ⟨a, b⟩ := x
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  fin_cases v1 <;> fin_cases v2 <;> fin_cases w1 <;> fin_cases w2 <;>
    fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hv | exact absurd rfl hw | exact absurd rfl hvw | decide

lemma A2_add_self (z : A2) : z + z = 0 := by
  ext
  · exact CharTwo.add_self_eq_zero z.1
  · exact CharTwo.add_self_eq_zero z.2

lemma A2_add_add_self_left (a b : A2) : a + (a + b) = b := by
  rw [← add_assoc, A2_add_self, zero_add]

lemma A2_add_add_self_right (a b : A2) : a + (b + a) = b := by
  rw [add_comm a (b + a), add_assoc, A2_add_self, add_zero]

def swapVW (v w : A2) (x : A2) : A2 :=
  if x = v then w else if x = w then v else x

lemma swapVW_zero (v w : A2) (hv : v ≠ 0) (hw : w ≠ 0) : swapVW v w 0 = 0 := by
  simp [swapVW, Ne.symm hv, Ne.symm hw]

lemma swapVW_invol (v w : A2) (hvw : v ≠ w) : ∀ x, swapVW v w (swapVW v w x) = x := by
  intro x
  by_cases hx1 : x = v
  · subst hx1; simp [swapVW, Ne.symm hvw]
  · by_cases hx2 : x = w
    · subst hx2; simp [swapVW, hvw]
    · simp [swapVW, hx1, hx2]

lemma swapVW_add (v w : A2) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    ∀ x y, swapVW v w (x + y) = swapVW v w x + swapVW v w y := by
  intro x y
  have hx := A2_four v w x hv hw hvw
  have hy := A2_four v w y hv hw hvw
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    subst hx <;> subst hy <;>
    simp [swapVW, hv, hw, hvw, Ne.symm hv, Ne.symm hw, Ne.symm hvw, A2_add_self,
      A2_add_add_self_left, A2_add_add_self_right, add_comm, add_left_comm, add_assoc]

def swapEquiv (v w : A2) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) : A2 ≃+ A2 where
  toFun := swapVW v w
  invFun := swapVW v w
  left_inv := swapVW_invol v w hvw
  right_inv := swapVW_invol v w hvw
  map_add' := swapVW_add v w hv hw hvw

lemma swapVW_isometry (q : A2 → QZ) (v w : A2) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hvq : q v = 0) (hwq : q w = 0) :
    ∀ x, q (swapVW v w x) = q x := by
  intro x
  have hx := A2_four v w x hv hw hvw
  rcases hx with h | h | h | h <;> rw [h]
  · simp [swapVW_zero v w hv hw]
  · simp [swapVW, hvq, hwq]
  · simp [swapVW, hvq, hwq, Ne.symm hvw]
  · have hfix : swapVW v w (v + w) = v + w := by
      simp [swapVW, hv, hw, hvw, Ne.symm hv, Ne.symm hw, Ne.symm hvw]
    rw [hfix]

/-- **Order-4 minimum**: on `A = (Z/2)^2`, every Lagrangian of a real finite metric
group admits extension of all its automorphisms to anti-isometries. -/
theorem lagrangian_extension_A2 (q : A2 → QZ) (hq : IsFiniteMetricGroup q)
    (hreal : IsReal q) (L : AddSubgroup A2) (hL : IsLagrangian q L) (φ : L ≃+ L) :
    ∃ σ : A2 ≃+ A2, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1 := by
  obtain ⟨hform, hnd⟩ := hq
  have hex : ∃ v ∈ L, v ≠ 0 := by
    by_contra h
    push Not at h
    have h1mem : (1, 0) ∈ L := by
      apply hL.2 (1, 0)
      intro y hy
      rw [h y hy]
      exact hform.polar_zero_right (1, 0)
    exact absurd (h (1, 0) h1mem) (by decide)
  obtain ⟨v, hvL, hv0⟩ := hex
  have hvq : q v = 0 := hL.1 v hvL
  have hLform : ∀ x, x ∈ L ↔ x = 0 ∨ x = v := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push Not at hcon
      obtain ⟨hx0, hxv⟩ := hcon
      have hall : ∀ z : A2, z ∈ L := by
        intro z
        have hz := A2_four v x z hv0 hx0 (Ne.symm hxv)
        rcases hz with hz | hz | hz | hz
        · rw [hz]; exact L.zero_mem
        · rw [hz]; exact hvL
        · rw [hz]; exact hx
        · rw [hz]; exact L.add_mem hvL hx
      have hqzero : ∀ z : A2, q z = 0 := fun z => hL.1 z (hall z)
      have hrad : ∀ y : A2, polar q (1, 0) y = 0 := by
        intro y
        rw [polar, hqzero ((1, 0) + y), hqzero (1, 0), hqzero y]
        simp
      exact absurd (hnd (1, 0) hrad) (by decide)
    · rintro (rfl | rfl)
      · exact L.zero_mem
      · exact hvL
  have hφ : ∀ l : L, φ l = l := by
    intro l
    have hl := (hLform l.1).mp l.2
    rcases hl with hl | hl
    · have hl0 : l = 0 := Subtype.ext hl
      rw [hl0]
      exact φ.map_zero
    · have hlne : l ≠ 0 := by
        intro h0
        apply hv0
        rw [← hl, h0]
        rfl
      have hφne : φ l ≠ 0 := by
        intro h0
        apply hlne
        have := congrArg φ.symm h0
        simpa using this
      have hmem := (hLform (φ l).1).mp (φ l).2
      rcases hmem with h0 | hv
      · exact absurd (Subtype.ext h0 : φ l = 0) hφne
      · apply Subtype.ext
        rw [hv, hl]
  obtain ⟨σ0, hσ0⟩ := hreal
  have hσ_exists : ∃ σ : A2 ≃+ A2, IsAntiIsometry q σ ∧ σ v = v := by
    by_cases hfix : σ0 v = v
    · exact ⟨σ0, hσ0, hfix⟩
    · have hw0 : σ0 v ≠ 0 := by
        intro hw
        apply hv0
        have := congrArg σ0.symm hw
        simpa using this
      have hwq : q (σ0 v) = 0 := by
        rw [hσ0 v, hvq, neg_zero]
      have hvw : v ≠ σ0 v := fun h => hfix h.symm
      refine ⟨σ0.trans (swapEquiv v (σ0 v) hv0 hw0 hvw), ?_, ?_⟩
      · intro x
        change q (swapVW v (σ0 v) (σ0 x)) = - q x
        rw [swapVW_isometry q v (σ0 v) hv0 hw0 hvw hvq hwq (σ0 x), hσ0 x]
      · change swapVW v (σ0 v) (σ0 v) = v
        simp [swapVW, hvw]
  obtain ⟨σ, hσanti, hσv⟩ := hσ_exists
  refine ⟨σ, hσanti, fun l => ?_⟩
  rw [hφ l]
  have hl := (hLform l.1).mp l.2
  rcases hl with hl | hl
  · rw [hl]
    exact σ.map_zero
  · rw [hl, hσv]

end Minimality


/-! ## Standard hyperbolic model on `(Z/3)^2` and its Lagrangian extension property -/

section Order9

abbrev V3 := ZMod 3 × ZMod 3

noncomputable def Q3 (a : ZMod 3) : QZ :=
  ((((((a.val : ℕ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ) : QZ))

lemma Q3_zero : Q3 0 = 0 := by simp [Q3]

lemma Q3_eq_zero_iff (a : ZMod 3) : Q3 a = 0 ↔ a = 0 := by
  have h := QZ.coe_div_eq_iff (a := (a.val : ℤ)) (b := 0) (n := 3) (by norm_num)
  have h' : Q3 a = 0 ↔ (a.val : ZMod 3) = (0 : ZMod 3) := by
    rw [Q3]
    have h0 : (0 : QZ) = (((((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ)) : QZ) := by simp
    rw [h0]
    exact h
  rw [h']
  constructor
  · intro hh; simpa using hh
  · intro hh; simpa using hh

lemma Q3_add (a b : ZMod 3) : Q3 (a + b) = Q3 a + Q3 b := by
  have h1 : Q3 (a + b) = (((((a.val + b.val : ℕ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ) : QZ) := by
    unfold Q3
    rw [QZ.coe_div_eq_iff (n := 3) (by norm_num)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1]
  unfold Q3
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma Q3_nsmul (n : ℕ) (a : ZMod 3) : Q3 (n • a) = n • Q3 a := by
  induction n with
  | zero => simp [Q3_zero]
  | succ n ih => rw [succ_nsmul, Q3_add, ih, succ_nsmul]

lemma Q3_three (a : ZMod 3) : (3 : ℕ) • Q3 a = 0 := by
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have h3a : (3 : ℕ) • a = 0 := by
    rw [nsmul_eq_mul, h3, zero_mul]
  rw [← Q3_nsmul, h3a, Q3_zero]

lemma Q3_two_mul (a : ZMod 3) : Q3 (2 * a) = - Q3 a := by
  have h : Q3 (2 * a) = Q3 (a + a) := by congr 1; ring
  rw [h, Q3_add]
  have h3' : (Q3 a + Q3 a) + Q3 a = 0 := by
    have h3 := Q3_three a
    rwa [show (3 : ℕ) • Q3 a = (Q3 a + Q3 a) + Q3 a from by
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]] at h3
  exact eq_neg_iff_add_eq_zero.mpr h3'

lemma Q3_neg (a : ZMod 3) : Q3 (-a) = - Q3 a := by
  have h : -a = 2 * a := by
    rw [show (2 : ZMod 3) = -1 by decide]; ring
  rw [h, Q3_two_mul]

lemma Q3_sub (a b : ZMod 3) : Q3 (a - b) = Q3 a - Q3 b := by
  rw [sub_eq_add_neg, Q3_add, Q3_neg]
  abel

lemma Q3_one_ne_zero : Q3 1 ≠ 0 := by
  intro h
  have := (Q3_eq_zero_iff 1).mp h
  exact absurd this (by decide)

/-- Every 3-torsion element of `QZ` is `Q3 k` for some `k : ZMod 3`. -/
lemma QZ_three_torsion_repr (b : QZ) (hb : (3 : ℕ) • b = 0) :
    ∃ k : ZMod 3, Q3 k = b := by
  obtain ⟨m, hm, hmb⟩ :=
    (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (u := b) (n := 3) (by norm_num)).mp hb
  refine ⟨(m : ZMod 3), ?_⟩
  have hmb' : b = (((((m : ℤ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ)) : QZ) := by
    rw [← hmb]
    push_cast
    ring
  rw [hmb']
  unfold Q3
  rw [QZ.coe_div_eq_iff (n := 3) (by norm_num)]
  push_cast
  rw [ZMod.natCast_zmod_val]

noncomputable def qStd (x : V3) : QZ := Q3 (x.1 * x.2)

lemma polar_qStd (x y : V3) :
    polar qStd x y = Q3 (x.1 * y.2 + x.2 * y.1) := by
  simp only [polar, qStd]
  rw [← Q3_sub, ← Q3_sub]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma isQuadraticForm_qStd : IsQuadraticForm qStd where
  map_zero := by simp [qStd, Q3_zero]
  map_neg := by
    intro x
    simp only [qStd, Prod.fst_neg, Prod.snd_neg]
    congr 1
    ring
  polar_add_left := by
    intro x y z
    rw [polar_qStd, polar_qStd, polar_qStd]
    rw [← Q3_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  polar_add_right := by
    intro x y z
    rw [polar_qStd, polar_qStd, polar_qStd]
    rw [← Q3_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ring

lemma isNonDegenerate_qStd : IsNonDegenerate qStd := by
  intro x hx
  have h1 := hx (1, 0)
  have h2 := hx (0, 1)
  rw [polar_qStd] at h1 h2
  have hx2 : x.2 = 0 := by
    have := (Q3_eq_zero_iff (x.1 * 0 + x.2 * 1)).mp h1
    simpa using this
  have hx1 : x.1 = 0 := by
    have := (Q3_eq_zero_iff (x.1 * 1 + x.2 * 0)).mp h2
    simpa using this
  exact Prod.ext hx1 hx2

lemma isFiniteMetricGroup_qStd : IsFiniteMetricGroup qStd :=
  ⟨isQuadraticForm_qStd, isNonDegenerate_qStd⟩

lemma qStd_eq_zero_iff (x : V3) : qStd x = 0 ↔ x.1 = 0 ∨ x.2 = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [qStd, Q3_eq_zero_iff]
  exact mul_eq_zero

def Lx : AddSubgroup V3 where
  carrier := {x | x.2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    change a.2 + b.2 = 0
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change a.2 = 0 at ha
    change -a.2 = 0
    rw [ha, neg_zero]

def Ly : AddSubgroup V3 where
  carrier := {x | x.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1 = 0 at ha
    change b.1 = 0 at hb
    change a.1 + b.1 = 0
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change a.1 = 0 at ha
    change -a.1 = 0
    rw [ha, neg_zero]

lemma mem_Lx_iff (x : V3) : x ∈ Lx ↔ x.2 = 0 := Iff.rfl
lemma mem_Ly_iff (x : V3) : x ∈ Ly ↔ x.1 = 0 := Iff.rfl

lemma card_Lx : Nat.card Lx = 3 := by
  haveI : NeZero 3 := ⟨by norm_num⟩
  have e : ZMod 3 ≃ Lx :=
  { toFun := fun a => ⟨(a, 0), by change (a, 0).2 = 0; rfl⟩
    invFun := fun x => x.1.1
    left_inv := by intro a; rfl
    right_inv := by
      intro x
      obtain ⟨⟨a, b⟩, hx⟩ := x
      change b = 0 at hx
      subst b
      rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact ZMod.card 3

lemma card_Ly : Nat.card Ly = 3 := by
  haveI : NeZero 3 := ⟨by norm_num⟩
  have e : ZMod 3 ≃ Ly :=
  { toFun := fun a => ⟨(0, a), by change (0, a).1 = 0; rfl⟩
    invFun := fun x => x.1.2
    left_inv := by intro a; rfl
    right_inv := by
      intro x
      obtain ⟨⟨a, b⟩, hx⟩ := x
      change a = 0 at hx
      subst a
      rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  exact ZMod.card 3

lemma lagrangian_qStd_classified (L : AddSubgroup V3) (hL : IsLagrangian qStd L) :
    L = Lx ∨ L = Ly := by
  have hcardV : Nat.card V3 = 9 := by
    haveI : NeZero 3 := ⟨by norm_num⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card 3]
  have hne_top : L ≠ ⊤ := by
    intro htop
    have hq11 : qStd (1, 1) = 0 := hL.1 (1, 1) (by rw [htop]; exact trivial)
    rw [qStd, Q3_eq_zero_iff] at hq11
    norm_num at hq11
  have hne_bot : L ≠ ⊥ := by
    intro hbot
    have h1mem : (1, 0) ∈ L := by
      apply hL.2 (1, 0)
      intro y hy
      rw [hbot] at hy
      rw [AddSubgroup.mem_bot.mp hy]
      exact isQuadraticForm_qStd.polar_zero_right (1, 0)
    rw [hbot] at h1mem
    exact absurd (AddSubgroup.mem_bot.mp h1mem) (by decide)
  have hcardL : Nat.card L = 3 := by
    have hdvd : Nat.card L ∣ 9 := by
      rw [← hcardV]; exact AddSubgroup.card_addSubgroup_dvd_card L
    have h1 : Nat.card L ≠ 1 := fun h => hne_bot (AddSubgroup.eq_bot_of_card_eq L h)
    have h9 : Nat.card L ≠ 9 := fun h =>
      hne_top (AddSubgroup.eq_top_of_card_eq L (by rw [h, hcardV]))
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num] at hdvd
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
    interval_cases k
    · rw [pow_zero] at hkeq; exact absurd hkeq h1
    · rw [pow_one] at hkeq; exact hkeq
    · rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hkeq; exact absurd hkeq h9
  have hex : ∃ v ∈ L, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne_bot
    exact le_antisymm (fun x hx => by rw [AddSubgroup.mem_bot]; exact h x hx) bot_le
  obtain ⟨v, hvL, hv0⟩ := hex
  have hvq : qStd v = 0 := hL.1 v hvL
  have hv_cases : v.1 = 0 ∨ v.2 = 0 := (qStd_eq_zero_iff v).mp hvq
  -- L equals Lx or Ly according to which coordinate of v vanishes
  rcases hv_cases with hv1 | hv2
  · right
    -- v = (0, v2), v2 ≠ 0
    have hv2ne : v.2 ≠ 0 := by
      intro h
      apply hv0
      exact Prod.ext hv1 h
    have hsub : L ≤ Ly := by
      intro w hw
      rw [mem_Ly_iff]
      by_contra hw1
      have hwq : qStd w = 0 := hL.1 w hw
      have hw2 : w.2 = 0 := by
        rcases (qStd_eq_zero_iff w).mp hwq with h | h
        · exact absurd h hw1
        · exact h
      -- v + w ∈ L is isotropic, forcing w.1 = 0
      have hvw : v + w ∈ L := L.add_mem hvL hw
      have hvwq : qStd (v + w) = 0 := hL.1 (v + w) hvw
      have hprod : (v + w).1 * (v + w).2 = 0 := (Q3_eq_zero_iff _).mp (by
        simpa [qStd] using hvwq)
      have hw1z : w.1 = 0 := by
        have h1' : (v + w).1 = w.1 := by simp [Prod.fst_add, hv1]
        have h2' : (v + w).2 = v.2 := by simp [Prod.snd_add, hw2]
        rw [h1', h2'] at hprod
        haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        rcases mul_eq_zero.mp hprod with h | h
        · exact h
        · exact absurd h hv2ne
      exact absurd hw1z hw1
    exact AddSubgroup.eq_of_le_of_card_ge hsub (by rw [card_Ly, hcardL])
  · left
    have hv1ne : v.1 ≠ 0 := by
      intro h
      apply hv0
      exact Prod.ext h hv2
    have hsub : L ≤ Lx := by
      intro w hw
      rw [mem_Lx_iff]
      by_contra hw2
      have hwq : qStd w = 0 := hL.1 w hw
      have hw1 : w.1 = 0 := by
        rcases (qStd_eq_zero_iff w).mp hwq with h | h
        · exact h
        · exact absurd h hw2
      have hvw : v + w ∈ L := L.add_mem hvL hw
      have hvwq : qStd (v + w) = 0 := hL.1 (v + w) hvw
      have hprod : (v + w).1 * (v + w).2 = 0 := (Q3_eq_zero_iff _).mp (by
        simpa [qStd] using hvwq)
      have hw2z : w.2 = 0 := by
        have h1' : (v + w).2 = w.2 := by simp [Prod.snd_add, hv2]
        have h2' : (v + w).1 = v.1 := by simp [Prod.fst_add, hw1]
        rw [h1', h2'] at hprod
        haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        rcases mul_eq_zero.mp hprod with h | h
        · exact absurd h hv1ne
        · exact h
      exact absurd hw2z hw2
    exact AddSubgroup.eq_of_le_of_card_ge hsub (by rw [card_Lx, hcardL])

/-! ### The anti-isometries `antiT`, `antiU` of the standard model -/

def antiT : V3 ≃+ V3 where
  toFun x := (x.1, 2 * x.2)
  invFun x := (x.1, 2 * x.2)
  left_inv := by
    intro x
    refine Prod.ext rfl ?_
    show 2 * (2 * x.2) = x.2
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  right_inv := by
    intro x
    refine Prod.ext rfl ?_
    show 2 * (2 * x.2) = x.2
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  map_add' := by
    intro x y
    refine Prod.ext rfl ?_
    show 2 * (x.2 + y.2) = 2 * x.2 + 2 * y.2
    ring

def antiU : V3 ≃+ V3 where
  toFun x := (2 * x.1, x.2)
  invFun x := (2 * x.1, x.2)
  left_inv := by
    intro x
    refine Prod.ext ?_ rfl
    show 2 * (2 * x.1) = x.1
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  right_inv := by
    intro x
    refine Prod.ext ?_ rfl
    show 2 * (2 * x.1) = x.1
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  map_add' := by
    intro x y
    refine Prod.ext ?_ rfl
    show 2 * (x.1 + y.1) = 2 * x.1 + 2 * y.1
    ring

lemma antiT_anti : IsAntiIsometry qStd antiT := by
  intro x
  change Q3 (x.1 * (2 * x.2)) = - Q3 (x.1 * x.2)
  have h : x.1 * (2 * x.2) = 2 * (x.1 * x.2) := by ring
  rw [h, Q3_two_mul]

lemma antiU_anti : IsAntiIsometry qStd antiU := by
  intro x
  change Q3 (2 * x.1 * x.2) = - Q3 (x.1 * x.2)
  have h : 2 * x.1 * x.2 = 2 * (x.1 * x.2) := by ring
  rw [h, Q3_two_mul]

lemma antiT_on_Lx : ∀ l : Lx, antiT l.1 = l.1 := by
  intro l
  obtain ⟨⟨a, b⟩, hb⟩ := l
  change b = 0 at hb
  subst b
  change antiT (a, 0) = (a, 0)
  simp [antiT]

lemma antiT_on_Ly : ∀ l : Ly, antiT l.1 = - l.1 := by
  intro l
  obtain ⟨⟨a, b⟩, ha⟩ := l
  change a = 0 at ha
  subst a
  refine Prod.ext ?_ ?_
  · simp [antiT]
  · show 2 * b = - b
    rw [show (2 : ZMod 3) = -1 by decide]
    ring

lemma antiU_on_Lx : ∀ l : Lx, antiU l.1 = - l.1 := by
  intro l
  obtain ⟨⟨a, b⟩, hb⟩ := l
  change b = 0 at hb
  subst b
  refine Prod.ext ?_ ?_
  · show 2 * a = - a
    rw [show (2 : ZMod 3) = -1 by decide]
    ring
  · simp [antiU]

lemma antiU_on_Ly : ∀ l : Ly, antiU l.1 = l.1 := by
  intro l
  obtain ⟨⟨a, b⟩, ha⟩ := l
  change a = 0 at ha
  subst a
  change antiU (0, b) = (0, b)
  simp [antiU]

/-! ### Automorphisms of `Lx` and `Ly` -/

lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

lemma aut_Lx_eq_id_or_neg (φ : Lx ≃+ Lx) :
    (∀ l : Lx, φ l = l) ∨ (∀ l : Lx, φ l = -l) := by
  let e : Lx := ⟨(1, 0), by rw [mem_Lx_iff]⟩
  have he : ∀ l : Lx, l = (l.1.1).val • e := by
    intro l
    obtain ⟨⟨a, b⟩, hb⟩ := l
    change b = 0 at hb
    subst b
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> simp [e, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hu2 : (φ e).1.2 = 0 := (φ e).2
  have hu1 : (φ e).1.1 ≠ 0 := by
    intro h
    have hφe0 : φ e = 0 := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact h
      · exact hu2
    have he0 : e = 0 := φ.injective (by rw [hφe0, map_zero])
    have hc := congrArg (fun z : Lx => z.1.1) he0
    simp [e] at hc
  rcases zmod3_cases (φ e).1.1 with h | h | h
  · exact absurd h hu1
  · left
    have hu : φ e = e := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact h
      · exact hu2
    intro l
    rw [he l, map_nsmul, hu]
  · right
    have hu : φ e = -e := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · show (φ e).1.1 = -(1 : ZMod 3)
        rw [h]; decide
      · show (φ e).1.2 = -(0 : ZMod 3)
        rw [hu2]; simp
    intro l
    rw [he l, map_nsmul, hu]
    have hneg : (l.1.1).val • (-e) = -((l.1.1).val • e) := by
      induction (l.1.1).val with
      | zero => simp
      | succ n ih => rw [succ_nsmul, succ_nsmul, ih]; abel
    rw [hneg, he l]

lemma aut_Ly_eq_id_or_neg (φ : Ly ≃+ Ly) :
    (∀ l : Ly, φ l = l) ∨ (∀ l : Ly, φ l = -l) := by
  let e : Ly := ⟨(0, 1), by rw [mem_Ly_iff]⟩
  have he : ∀ l : Ly, l = (l.1.2).val • e := by
    intro l
    obtain ⟨⟨a, b⟩, ha⟩ := l
    change a = 0 at ha
    subst a
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;> simp [e, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hu1 : (φ e).1.1 = 0 := (φ e).2
  have hu2 : (φ e).1.2 ≠ 0 := by
    intro h
    have hφe0 : φ e = 0 := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact hu1
      · exact h
    have he0 : e = 0 := φ.injective (by rw [hφe0, map_zero])
    have hc := congrArg (fun z : Ly => z.1.2) he0
    simp [e] at hc
  rcases zmod3_cases (φ e).1.2 with h | h | h
  · exact absurd h hu2
  · left
    have hu : φ e = e := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact hu1
      · exact h
    intro l
    rw [he l, map_nsmul, hu]
  · right
    have hu : φ e = -e := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · show (φ e).1.1 = -(0 : ZMod 3)
        rw [hu1]; simp
      · show (φ e).1.2 = -(1 : ZMod 3)
        rw [h]; decide
    intro l
    rw [he l, map_nsmul, hu]
    have hneg : (l.1.2).val • (-e) = -((l.1.2).val • e) := by
      induction (l.1.2).val with
      | zero => simp
      | succ n ih => rw [succ_nsmul, succ_nsmul, ih]; abel
    rw [hneg, he l]

theorem lagrangian_extension_std (L : AddSubgroup V3) (hL : IsLagrangian qStd L)
    (φ : L ≃+ L) :
    ∃ σ : V3 ≃+ V3, IsAntiIsometry qStd σ ∧ ∀ l : L, σ l.1 = (φ l).1 := by
  rcases lagrangian_qStd_classified L hL with hLx | hLy
  · subst hLx
    rcases aut_Lx_eq_id_or_neg φ with hφ | hφ
    · refine ⟨antiT, antiT_anti, fun l => ?_⟩
      rw [hφ l]
      exact antiT_on_Lx l
    · refine ⟨antiU, antiU_anti, fun l => ?_⟩
      rw [hφ l]
      exact antiU_on_Lx l
  · subst hLy
    rcases aut_Ly_eq_id_or_neg φ with hφ | hφ
    · refine ⟨antiU, antiU_anti, fun l => ?_⟩
      rw [hφ l]
      exact antiU_on_Ly l
    · refine ⟨antiT, antiT_anti, fun l => ?_⟩
      rw [hφ l]
      exact antiT_on_Ly l

end Order9


/-! ### Reduction of every `(Z/3)^2` form with a Lagrangian to the standard model -/

section Order9General

lemma v3_three_nsmul (x : V3) : (3 : ℕ) • x = 0 := by
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  refine Prod.ext ?_ ?_
  · show (3 : ℕ) • x.1 = 0
    rw [nsmul_eq_mul, h3, zero_mul]
  · show (3 : ℕ) • x.2 = 0
    rw [nsmul_eq_mul, h3, zero_mul]

lemma v3_smul_add_coords (α β : ZMod 3) (v w : V3) :
    α • v + β • w = (α * v.1 + β * w.1, α * v.2 + β * w.2) := by
  refine Prod.ext ?_ ?_ <;> simp [smul_eq_mul]

lemma v3_smul_eq_nsmul (α : ZMod 3) (v : V3) : α • v = α.val • v := by
  refine Prod.ext ?_ ?_
  · show α * v.1 = (α.val : ℕ) • v.1
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  · show α * v.2 = (α.val : ℕ) • v.2
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

lemma q_comb_zero (q : V3 → QZ) (hform : IsQuadraticForm q) (v w : V3)
    (hv : q v = 0) (hw : q w = 0) (α β : ZMod 3) :
    q (α • v + β • w) = (α.val * β.val : ℕ) • polar q v w := by
  rw [v3_smul_eq_nsmul, v3_smul_eq_nsmul, hform.quad_add, hform.q_nsmul, hform.q_nsmul,
    hv, hw, hform.polar_nsmul_left, hform.polar_nsmul_right]
  simp only [nsmul_zero, zero_add]
  rw [← mul_nsmul]
  congr 1
  ring

lemma q_shift_zero (q : V3 → QZ) (hform : IsQuadraticForm q) (v w : V3) (hv : q v = 0)
    (N : ℕ) : q (w + N • v) = q w + N • polar q v w := by
  rw [hform.quad_add, hform.q_nsmul, hv, hform.polar_nsmul_right, hform.polar_symm w v]
  simp

noncomputable def basisEquiv (v w : V3) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0) : V3 ≃+ V3 where
  toFun x := ((x.1 * w.2 - x.2 * w.1) * (v.1 * w.2 - v.2 * w.1)⁻¹,
              (v.1 * x.2 - v.2 * x.1) * (v.1 * w.2 - v.2 * w.1)⁻¹)
  invFun y := (y.1 * v.1 + y.2 * w.1, y.1 * v.2 + y.2 * w.2)
  left_inv := by
    intro x
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hdet2 : v.1 * w.2 - w.1 * v.2 ≠ 0 := by
      rw [show v.1 * w.2 - w.1 * v.2 = v.1 * w.2 - v.2 * w.1 by ring]; exact hdet
    have hdet3 : w.2 * v.1 - w.1 * v.2 ≠ 0 := by
      rw [show w.2 * v.1 - w.1 * v.2 = v.1 * w.2 - v.2 * w.1 by ring]; exact hdet
    refine Prod.ext ?_ ?_
    · field_simp [hdet, hdet2, hdet3]; ring
    · field_simp [hdet, hdet2, hdet3]; ring
  right_inv := by
    intro y
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hdet2 : v.1 * w.2 - w.1 * v.2 ≠ 0 := by
      rw [show v.1 * w.2 - w.1 * v.2 = v.1 * w.2 - v.2 * w.1 by ring]; exact hdet
    have hdet3 : w.2 * v.1 - w.1 * v.2 ≠ 0 := by
      rw [show w.2 * v.1 - w.1 * v.2 = v.1 * w.2 - v.2 * w.1 by ring]; exact hdet
    refine Prod.ext ?_ ?_
    · field_simp [hdet, hdet2, hdet3]; ring
    · field_simp [hdet, hdet2, hdet3]; ring
  map_add' := by
    intro x y
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

lemma basisEquiv_symm_apply (v w : V3) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    (α β : ZMod 3) :
    (basisEquiv v w hdet).symm (α, β) = α • v + β • w := by
  rw [v3_smul_add_coords]
  rfl

noncomputable def scaleEquiv (k : ZMod 3) (hk : k ≠ 0) : V3 ≃+ V3 where
  toFun x := (x.1, k * x.2)
  invFun x := (x.1, k⁻¹ * x.2)
  left_inv := by
    intro x
    refine Prod.ext rfl ?_
    change k⁻¹ * (k * x.2) = x.2
    rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  right_inv := by
    intro x
    refine Prod.ext rfl ?_
    change k * (k⁻¹ * x.2) = x.2
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  map_add' := by
    intro x y
    refine Prod.ext rfl ?_
    show k * (x.2 + y.2) = k * x.2 + k * y.2
    ring

/-- **Order-9 extension property.** On `A = (Z/3)^2`, every Lagrangian of a
finite metric group admits extension of all its automorphisms to anti-isometries. -/
theorem lagrangian_extension_V3 (q : V3 → QZ) (hq : IsFiniteMetricGroup q)
    (L : AddSubgroup V3) (hL : IsLagrangian q L) (φ : L ≃+ L) :
    ∃ σ : V3 ≃+ V3, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1 := by
  obtain ⟨hform, hnd⟩ := hq
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero 3 := ⟨by norm_num⟩
  have h10 : ((1, 0) : V3) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  have hcardV : Nat.card V3 = 9 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card 3]
  have hne_top : L ≠ ⊤ := by
    intro htop
    have hq0 : ∀ z : V3, q z = 0 := fun z => hL.1 z (by rw [htop]; exact trivial)
    have hrad : ∀ y : V3, polar q (1, 0) y = 0 := by
      intro y
      rw [polar, hq0 ((1, 0) + y), hq0 (1, 0), hq0 y]
      simp
    exact absurd (hnd (1, 0) hrad) h10
  have hne_bot : L ≠ ⊥ := by
    intro hbot
    have h1mem : (1, 0) ∈ L := by
      apply hL.2 (1, 0)
      intro y hy
      rw [hbot] at hy
      rw [AddSubgroup.mem_bot.mp hy]
      exact hform.polar_zero_right (1, 0)
    rw [hbot] at h1mem
    exact absurd (AddSubgroup.mem_bot.mp h1mem) h10
  have hcardL : Nat.card L = 3 := by
    have hdvd : Nat.card L ∣ 9 := by
      rw [← hcardV]; exact AddSubgroup.card_addSubgroup_dvd_card L
    have h1 : Nat.card L ≠ 1 := fun h => hne_bot (AddSubgroup.eq_bot_of_card_eq L h)
    have h9 : Nat.card L ≠ 9 := fun h =>
      hne_top (AddSubgroup.eq_top_of_card_eq L (by rw [h, hcardV]))
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num] at hdvd
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
    interval_cases k
    · rw [pow_zero] at hkeq; exact absurd hkeq h1
    · rw [pow_one] at hkeq; exact hkeq
    · rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hkeq; exact absurd hkeq h9
  have hex : ∃ v ∈ L, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne_bot
    exact le_antisymm (fun x hx => by rw [AddSubgroup.mem_bot]; exact h x hx) bot_le
  obtain ⟨v, hvL, hv0⟩ := hex
  have hw_ex : ∃ w : V3, w ∉ L := by
    by_contra h
    push Not at h
    exact hne_top (le_antisymm le_top (fun x _ => h x))
  obtain ⟨w, hwL⟩ := hw_ex
  have hvq : q v = 0 := hL.1 v hvL
  have hv3 : (3 : ℕ) • v = 0 := v3_three_nsmul v
  -- L is spanned by v
  have hv2ne : (2 : ℕ) • v ≠ 0 := by
    intro h
    apply hv0
    have h1 : v + (2 : ℕ) • v = 0 := by
      have h' := add_nsmul v 1 2
      simp only [one_nsmul] at h'
      exact h'.symm.trans hv3
    rw [h, add_zero] at h1
    exact h1
  have hv2v : (2 : ℕ) • v ≠ v := by
    intro h
    rw [two_nsmul] at h
    have hvzero : v = 0 := add_left_cancel (a := v) (by rw [add_zero]; exact h)
    exact hv0 hvzero
  classical
  have hSsub : ({0, v, (2 : ℕ) • v} : Finset V3) ⊆ (Finset.univ.filter (fun x => x ∈ L)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact L.zero_mem
    · exact hvL
    · exact L.nsmul_mem hvL 2
  have hScard : ({0, v, (2 : ℕ) • v} : Finset V3).card = 3 := by
    have h1 : (0 : V3) ∉ ({v, (2 : ℕ) • v} : Finset V3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hv0, Ne.symm hv2ne⟩
    have h2 : v ∉ ({(2 : ℕ) • v} : Finset V3) := by
      simp only [Finset.mem_singleton]
      exact Ne.symm hv2v
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hLfilt_card : (Finset.univ.filter (fun x => x ∈ L)).card = 3 := by
    rw [← Fintype.card_subtype]
    simpa [Nat.card_eq_fintype_card] using hcardL
  have hLeqS : (Finset.univ.filter (fun x => x ∈ L)) = {0, v, (2 : ℕ) • v} :=
    (Finset.eq_of_subset_of_card_le hSsub (by rw [hScard, hLfilt_card])).symm
  have hL_cases : ∀ x ∈ L, x = 0 ∨ x = v ∨ x = (2 : ℕ) • v := by
    intro x hx
    have hmem : x ∈ (Finset.univ.filter (fun x => x ∈ L)) := by simp [hx]
    rw [hLeqS] at hmem
    simpa using hmem
  -- `b = polar q v w` is nonzero of order 3
  have hb_ne : polar q v w ≠ 0 := by
    intro hb0
    apply hwL
    apply hL.2 w
    intro y hy
    rcases hL_cases y hy with h | h | h
    · rw [h]; exact hform.polar_zero_right w
    · rw [h, hform.polar_symm w v, hb0]
    · rw [h, hform.polar_nsmul_right, hform.polar_symm w v, hb0, nsmul_zero]
  have hb3 : (3 : ℕ) • polar q v w = 0 := by
    rw [← hform.polar_nsmul_left 3 v w, hv3, hform.polar_zero_left]
  have hqw3 : (3 : ℕ) • q w = 0 := by
    have h9 : (9 : ℕ) • q w = 0 := by
      have h := hform.q_nsmul 3 w
      rw [v3_three_nsmul w, hform.map_zero] at h
      exact h.symm
    have h6 : (6 : ℕ) • q w = 0 := by
      have h := hform.polar_nsmul_left 3 w w
      rw [v3_three_nsmul w, hform.polar_zero_left, hform.polar_self] at h
      rw [← mul_nsmul] at h
      exact h.symm
    have hsplit : (9 : ℕ) • q w = (6 : ℕ) • q w + (3 : ℕ) • q w := by
      rw [← add_nsmul]
    rw [h9, h6, zero_add] at hsplit
    exact hsplit.symm
  obtain ⟨kb, hkb⟩ := QZ_three_torsion_repr (polar q v w) hb3
  obtain ⟨km, hkm⟩ := QZ_three_torsion_repr (q w) hqw3
  have hkb_ne : kb ≠ 0 := by
    intro h
    apply hb_ne
    rw [← hkb, h]; simp [Q3_zero]
  -- shift `w` to an isotropic vector `w'`
  let t : ZMod 3 := (-km) * kb⁻¹
  let w' : V3 := w + t.val • v
  have hw'q : q w' = 0 := by
    have h := q_shift_zero q hform v w hvq t.val
    rw [show w' = w + t.val • v from rfl, h, ← hkm, ← hkb]
    have ht : t.val • Q3 kb = Q3 (t * kb) := by
      rw [← Q3_nsmul]
      congr 1
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [ht]
    have htk : t * kb = -km := by
      simp only [t]
      rw [mul_assoc, inv_mul_cancel₀ hkb_ne, mul_one]
    rw [htk, Q3_neg]
    abel
  have hw'L : w' ∉ L := by
    intro hmem
    apply hwL
    have htv : t.val • v ∈ L := L.nsmul_mem hvL t.val
    have hsub := L.sub_mem hmem htv
    convert hsub using 1
    simp only [w']
    abel
  have hb' : polar q v w' = polar q v w := by
    simp only [w', hform.polar_add_right, hform.polar_nsmul_right, hform.polar_self, hvq,
      nsmul_zero, add_zero]
  -- linear independence of `v` and `w'`
  have hdet : v.1 * w'.2 - v.2 * w'.1 ≠ 0 := by
    intro hdet
    apply hw'L
    by_cases hv1 : v.1 = 0
    · have hv2ne : v.2 ≠ 0 := by
        intro h2; apply hv0; exact Prod.ext hv1 h2
      have hw1 : w'.1 = 0 := by
        rw [hv1, zero_mul, zero_sub, neg_eq_zero] at hdet
        rcases mul_eq_zero.mp hdet with h | h
        · exact absurd h hv2ne
        · exact h
      have hc : w' = (w'.2 / v.2) • v := by
        refine Prod.ext ?_ ?_
        · show w'.1 = (w'.2 / v.2) * v.1
          rw [hv1, mul_zero, hw1]
        · show w'.2 = (w'.2 / v.2) * v.2
          field_simp [hv2ne]
      rw [hc, v3_smul_eq_nsmul]
      exact L.nsmul_mem hvL _
    · have h1 : v.1 * w'.2 = v.2 * w'.1 := by linear_combination hdet
      have hc : w' = (w'.1 / v.1) • v := by
        refine Prod.ext ?_ ?_
        · show w'.1 = (w'.1 / v.1) * v.1
          field_simp [hv1]
        · show w'.2 = (w'.1 / v.1) * v.2
          field_simp [hv1]
          linear_combination h1
      rw [hc, v3_smul_eq_nsmul]
      exact L.nsmul_mem hvL _
  -- the isometry to the standard model
  let b0 : V3 ≃+ V3 := basisEquiv v w' hdet
  have hq_basis : ∀ α β : ZMod 3, q (b0.symm (α, β)) = Q3 (kb * α * β) := by
    intro α β
    rw [show b0.symm (α, β) = α • v + β • w' from basisEquiv_symm_apply v w' hdet α β,
      q_comb_zero q hform v w' hvq hw'q α β, hb', ← hkb]
    rw [← Q3_nsmul]
    congr 1
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  let e : V3 ≃+ V3 := b0.trans (scaleEquiv kb hkb_ne)
  have he : ∀ x : V3, qStd (e x) = q x := by
    intro x
    have hx : x = b0.symm (b0 x) := (b0.symm_apply_apply x).symm
    conv_rhs => rw [hx]
    rw [hq_basis (b0 x).1 (b0 x).2]
    change Q3 ((e x).1 * (e x).2) = Q3 (kb * (b0 x).1 * (b0 x).2)
    have he1 : (e x).1 = (b0 x).1 := rfl
    have he2 : (e x).2 = kb * (b0 x).2 := rfl
    rw [he1, he2]
    congr 1
    ring
  -- transport the extension property from `qStd` along `e`
  let L' : AddSubgroup V3 := L.map e.toAddMonoidHom
  have hL' : IsLagrangian qStd L' := by
    constructor
    · intro z hz
      rw [AddSubgroup.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      change qStd (e x) = 0
      rw [he x]
      exact hL.1 x hx
    · intro z hz
      rw [AddSubgroup.mem_map]
      have hmem : e.symm z ∈ L := by
        apply hL.2 (e.symm z)
        intro y hy
        have h := hz (e y) ⟨y, hy, rfl⟩
        have h' : polar qStd (e (e.symm z)) (e y) = 0 := by simpa using h
        have hp : polar qStd (e (e.symm z)) (e y) = polar q (e.symm z) y := by
          simp only [polar]
          rw [← e.map_add, he, he, he]
        rw [hp] at h'
        exact h'
      exact ⟨e.symm z, hmem, by simp⟩
  have hmem_iff : ∀ z : V3, z ∈ L' ↔ e.symm z ∈ L := by
    intro z
    constructor
    · intro hz
      rw [AddSubgroup.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      simpa using hx
    · intro hz
      exact ⟨e.symm z, hz, by simp⟩
  let eL : L ≃+ L' :=
  { toFun := fun l => ⟨e l.1, ⟨l.1, l.2, rfl⟩⟩
    invFun := fun z => ⟨e.symm z.1, (hmem_iff z.1).mp z.2⟩
    left_inv := by intro l; apply Subtype.ext; simp
    right_inv := by intro z; apply Subtype.ext; simp
    map_add' := by intro l1 l2; apply Subtype.ext; simp }
  let φ' : L' ≃+ L' := eL.symm.trans (φ.trans eL)
  obtain ⟨τ, hτanti, hτrest⟩ := lagrangian_extension_std L' hL' φ'
  let σ : V3 ≃+ V3 := e.trans (τ.trans e.symm)
  refine ⟨σ, ?_, ?_⟩
  · intro x
    have h1 : q (σ x) = qStd (τ (e x)) := by
      change q (e.symm (τ (e x))) = qStd (τ (e x))
      rw [← he (e.symm (τ (e x)))]
      simp
    rw [h1, hτanti (e x), ← he x]
  · intro l
    have hτl : τ (e l.1) = e (φ l).1 := by
      have h := hτrest (eL l)
      have hφ' : φ' (eL l) = eL (φ l) := by
        simp [φ', AddEquiv.trans_apply, eL]
      rw [hφ'] at h
      exact h
    change e.symm (τ (e l.1)) = (φ l).1
    rw [hτl]
    simp


/-- Bundling of the order-4 and order-9 minimality statements. -/
theorem minimality_orders_4_9 :
    (∀ q : ZMod 4 → QZ, IsFiniteMetricGroup q →
        ∀ L : AddSubgroup (ZMod 4), ¬ IsLagrangian q L) ∧
    (∀ q : A2 → QZ, IsFiniteMetricGroup q → IsReal q →
        ∀ (L : AddSubgroup A2), IsLagrangian q L → ∀ φ : L ≃+ L,
          ∃ σ : A2 ≃+ A2, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1) ∧
    (∀ q : ZMod 9 → QZ, IsFiniteMetricGroup q → ¬ IsReal q) ∧
    (∀ q : V3 → QZ, IsFiniteMetricGroup q →
        ∀ (L : AddSubgroup V3), IsLagrangian q L → ∀ φ : L ≃+ L,
          ∃ σ : V3 ≃+ V3, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1) :=
  ⟨zmod4_no_lagrangian, lagrangian_extension_A2, zmod9_not_real,
    lagrangian_extension_V3⟩

end Order9General

end PaperA

/-! ## Axiom audit -/
#print axioms PaperA.q5lagr_Z2_4_failure
#print axioms PaperA.card_sq_eq_neg_one_zmod
#print axioms PaperA.zmod4_no_lagrangian
#print axioms PaperA.zmod9_not_real
#print axioms PaperA.lagrangian_extension_A2
#print axioms PaperA.lagrangian_extension_std
#print axioms PaperA.lagrangian_extension_V3
#print axioms PaperA.minimality_orders_4_9
#print axioms PaperA.L1_isLagrangian
#print axioms PaperA.L2_isLagrangian
#print axioms PaperA.L1_not_characteristic
#print axioms PaperA.q4_isReal
