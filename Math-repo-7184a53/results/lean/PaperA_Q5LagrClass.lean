import Mathlib

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open scoped BigOperators

/-!
# Paper A, §9, Theorem `q5lagr` — classification of the Lagrangians of the
  non-characteristic order-16 example on `(Z/2)^4`

Self-contained Lean 4 formalisation (import Mathlib only; no `sorry`, `admit`,
`native_decide`, or new axioms).

The paper (`results/tex/signature-mod8.tex`, Theorem `thm:q5lagr`, lines
1100--1116, and Appendix `app:q5`, lines 1385--1390) exhibits the real
order-16 form on `A = (Z/2)^4`,
  q4(x) = (x_1^2 + x_2^2 + 3 x_3^2 + 3 x_4^2)/4,
together with two Lagrangians L1 = {(a,b,a,b)} and L2 = {(a,b,b,a)}, and
verifies that it is a non-characteristic example of the Lagrangian obstruction.
This file formalises the complete classification of all Lagrangians of this
example:

* `q4_isotropic_subgroup_subset_L1_or_L2`: every isotropic subgroup of `q4`
  is contained in `L1` or in `L2`.
* `q4_lagrangians_classification`: a subgroup `L ≤ (Z/2)^4` is a Lagrangian
  of `q4` if and only if `L = L1` or `L = L2`; in particular `q4` has exactly
  two Lagrangians (`q4_exactly_two_lagrangians`).
* `tauEquiv_swaps_L1_L2`: the coordinate-swap isometry `tauEquiv`
  interchanges `L1` and `L2`.
* `q4_no_characteristic_lagrangian`: no Lagrangian of `q4` is characteristic
  (invariant under every isometry); `IsCharacteristicLagrangian` is the
  corresponding predicate and `q4_no_characteristic_lagrangian_exists` says
  that no characteristic Lagrangian exists.
* `q4_isometry_group_transitive_on_lagrangians`: the isometry group of `q4`
  acts transitively on its two Lagrangians.
* `q5lagr_Z2_4_failure`: the 3-cycle `phiEquiv` of `L1` does not extend to an
  anti-isometry of `q4` (recopied verbatim from `PaperA_Q5LagrMin.lean`).

All definitions and auxiliary lemmas are copied verbatim from the committed
`results/lean/PaperA_Q5LagrMin.lean`.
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

/-! ## Classification of all Lagrangians of the `(Z/2)^4` example -/

/-- Two vectors of `L1 = {(a,b,a,b)}` are orthogonal for `dot4`. -/
lemma dot4_eq_zero_of_mem_L1 {x y : V4} (hx : x ∈ L1) (hy : y ∈ L1) :
    dot4 x y = 0 := by
  rw [mem_L1_iff] at hx hy
  simp only [dot4]
  rw [hx.1, hx.2, hy.1, hy.2]
  have h : ∀ a b c d : ZMod 2, a * c + b * d + a * c + b * d = 0 := by decide
  exact h (x 2) (x 3) (y 2) (y 3)

/-- Two vectors of `L2 = {(a,b,b,a)}` are orthogonal for `dot4`. -/
lemma dot4_eq_zero_of_mem_L2 {x y : V4} (hx : x ∈ L2) (hy : y ∈ L2) :
    dot4 x y = 0 := by
  rw [mem_L2_iff] at hx hy
  simp only [dot4]
  rw [hx.1, hx.2, hy.1, hy.2]
  have h : ∀ a b c d : ZMod 2, a * b + c * d + c * d + a * b = 0 := by decide
  exact h (x 3) (y 3) (x 2) (y 2)

/-- The sum of an isotropic vector in `{va', vb'}` and one in `{va, vb}` is
not isotropic. -/
lemma q4_add_ne_zero_of_cross {y z : V4}
    (hy : y = va' ∨ y = vb') (hz : z = va ∨ z = vb) : q4 (y + z) ≠ 0 := by
  intro h
  rw [q4_eq_zero_iff] at h
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    exact absurd h (by decide)

/-- If `y` is an isotropic vector of `q4` and `y ∉ L1`, then
`y = va'` or `y = vb'`. -/
lemma eq_va'_or_vb'_of_iso_not_mem_L1 {y : V4}
    (hy : y = 0 ∨ y = vc ∨ y = va ∨ y = vb ∨ y = va' ∨ y = vb')
    (hy1 : y ∉ L1) : y = va' ∨ y = vb' := by
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by rw [mem_L1_iff]; decide) hy1
  · exact absurd (by rw [mem_L1_iff]; decide) hy1
  · exact absurd (by rw [mem_L1_iff]; decide) hy1
  · exact absurd (by rw [mem_L1_iff]; decide) hy1
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If `z` is an isotropic vector of `q4` and `z ∉ L2`, then
`z = va` or `z = vb`. -/
lemma eq_va_or_vb_of_iso_not_mem_L2 {z : V4}
    (hz : z = 0 ∨ z = vc ∨ z = va ∨ z = vb ∨ z = va' ∨ z = vb')
    (hz2 : z ∉ L2) : z = va ∨ z = vb := by
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by rw [mem_L2_iff]; decide) hz2
  · exact absurd (by rw [mem_L2_iff]; decide) hz2
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (by rw [mem_L2_iff]; decide) hz2
  · exact absurd (by rw [mem_L2_iff]; decide) hz2

/-- Every isotropic subgroup of the `(Z/2)^4` example is contained in `L1` or
in `L2`. -/
theorem q4_isotropic_subgroup_subset_L1_or_L2 (L : AddSubgroup V4)
    (hL : ∀ x ∈ L, q4 x = 0) :
    (∀ x ∈ L, x ∈ L1) ∨ (∀ x ∈ L, x ∈ L2) := by
  have hS : ∀ x ∈ L, x = 0 ∨ x = vc ∨ x = va ∨ x = vb ∨ x = va' ∨ x = vb' := by
    intro x hx
    exact (q4_eq_zero_iff_iso x).mp (hL x hx)
  by_contra h
  push Not at h
  obtain ⟨⟨y, hyL, hy1⟩, ⟨z, hzL, hz2⟩⟩ := h
  have hy' : y = va' ∨ y = vb' := eq_va'_or_vb'_of_iso_not_mem_L1 (hS y hyL) hy1
  have hz' : z = va ∨ z = vb := eq_va_or_vb_of_iso_not_mem_L2 (hS z hzL) hz2
  have hsum : y + z ∈ L := L.add_mem hyL hzL
  exact q4_add_ne_zero_of_cross hy' hz' (hL (y + z) hsum)

/-- **Classification of all Lagrangians of the `(Z/2)^4` example.**
A subgroup `L ≤ (Z/2)^4` is a Lagrangian of `q4` if and only if it is one of
the two exhibited Lagrangians `L1 = {(a,b,a,b)}` and `L2 = {(a,b,b,a)}`. -/
theorem q4_lagrangians_classification (L : AddSubgroup V4) :
    IsLagrangian q4 L ↔ L = L1 ∨ L = L2 := by
  constructor
  · intro hL
    rcases q4_isotropic_subgroup_subset_L1_or_L2 L hL.1 with h1 | h2
    · left
      apply le_antisymm
      · intro x hx
        exact h1 x hx
      · intro z hz
        apply hL.2 z
        intro y hy
        rw [polar_q4, dot4_eq_zero_of_mem_L1 hz (h1 y hy)]
        exact Q2_zero
    · right
      apply le_antisymm
      · intro x hx
        exact h2 x hx
      · intro z hz
        apply hL.2 z
        intro y hy
        rw [polar_q4, dot4_eq_zero_of_mem_L2 hz (h2 y hy)]
        exact Q2_zero
  · rintro (rfl | rfl)
    · exact L1_isLagrangian
    · exact L2_isLagrangian

/-- The form `q4` has exactly two Lagrangians, `L1` and `L2`. -/
theorem q4_exactly_two_lagrangians :
    L1 ≠ L2 ∧ IsLagrangian q4 L1 ∧ IsLagrangian q4 L2 ∧
      ∀ L : AddSubgroup V4, IsLagrangian q4 L → L = L1 ∨ L = L2 :=
  ⟨L1_ne_L2, L1_isLagrangian, L2_isLagrangian,
    fun L hL => (q4_lagrangians_classification L).mp hL⟩

/-- The coordinate-swap isometry `tauEquiv` sends `L1` to `L2`. -/
lemma tauEquiv_mem_L2_iff (x : V4) : tauEquiv x ∈ L2 ↔ x ∈ L1 := by
  rw [mem_L2_iff, mem_L1_iff]
  change ((tauFun x) 0 = (tauFun x) 3 ∧ (tauFun x) 1 = (tauFun x) 2) ↔ _
  simp [tauFun]

/-- The coordinate-swap isometry `tauEquiv` sends `L2` to `L1`. -/
lemma tauEquiv_mem_L1_iff (x : V4) : tauEquiv x ∈ L1 ↔ x ∈ L2 := by
  rw [mem_L1_iff, mem_L2_iff]
  change ((tauFun x) 0 = (tauFun x) 2 ∧ (tauFun x) 1 = (tauFun x) 3) ↔ _
  simp [tauFun]

/-- `tauEquiv` maps `L1` onto `L2` and `L2` onto `L1`. -/
theorem tauEquiv_swaps_L1_L2 :
    (∀ x, x ∈ L1 → tauEquiv x ∈ L2) ∧ (∀ x, x ∈ L2 → tauEquiv x ∈ L1) :=
  ⟨fun x hx => (tauEquiv_mem_L2_iff x).mpr hx,
    fun x hx => (tauEquiv_mem_L1_iff x).mpr hx⟩

/-- No Lagrangian of `q4` is characteristic: for every Lagrangian `L` there is
an isometry of `q4` that moves some element of `L` out of `L`. -/
theorem q4_no_characteristic_lagrangian (L : AddSubgroup V4)
    (hL : IsLagrangian q4 L) :
    ∃ e : V4 ≃+ V4, (∀ x, q4 (e x) = q4 x) ∧ ∃ x ∈ L, e x ∉ L := by
  rcases (q4_lagrangians_classification L).mp hL with rfl | rfl
  · exact ⟨tauEquiv, tauEquiv_isometry, va, by rw [mem_L1_iff]; decide, by
      intro h
      rw [mem_L1_iff] at h
      exact absurd h.1 (by decide)⟩
  · exact ⟨tauEquiv, tauEquiv_isometry, va', by rw [mem_L2_iff]; decide, by
      intro h
      rw [mem_L2_iff] at h
      exact absurd h.1 (by decide)⟩

/-- A Lagrangian is *characteristic* if it is preserved by every isometry of
the metric group. -/
def IsCharacteristicLagrangian (L : AddSubgroup V4) : Prop :=
  IsLagrangian q4 L ∧
    ∀ e : V4 ≃+ V4, (∀ x, q4 (e x) = q4 x) → ∀ x, x ∈ L → e x ∈ L

/-- The `(Z/2)^4` example has no characteristic Lagrangian. -/
theorem q4_no_characteristic_lagrangian_exists :
    ¬ ∃ L : AddSubgroup V4, IsCharacteristicLagrangian L := by
  rintro ⟨L, hL, hchar⟩
  obtain ⟨e, he, x, hxL, hxout⟩ := q4_no_characteristic_lagrangian L hL
  exact hxout (hchar e he x hxL)

/-- The isometry group of `q4` acts transitively on the set of its two
Lagrangians. -/
theorem q4_isometry_group_transitive_on_lagrangians
    (L L' : AddSubgroup V4) (hL : IsLagrangian q4 L) (hL' : IsLagrangian q4 L') :
    ∃ e : V4 ≃+ V4, (∀ x, q4 (e x) = q4 x) ∧ ∀ x, x ∈ L ↔ e x ∈ L' := by
  rcases (q4_lagrangians_classification L).mp hL with rfl | rfl <;>
    rcases (q4_lagrangians_classification L').mp hL' with rfl | rfl
  · exact ⟨AddEquiv.refl V4, fun x => rfl, fun x => Iff.rfl⟩
  · exact ⟨tauEquiv, tauEquiv_isometry, fun x => (tauEquiv_mem_L2_iff x).symm⟩
  · exact ⟨tauEquiv, tauEquiv_isometry, fun x => (tauEquiv_mem_L1_iff x).symm⟩
  · exact ⟨AddEquiv.refl V4, fun x => rfl, fun x => Iff.rfl⟩

end PaperA

#print axioms PaperA.q4_isotropic_subgroup_subset_L1_or_L2
#print axioms PaperA.q4_lagrangians_classification
#print axioms PaperA.q4_exactly_two_lagrangians
#print axioms PaperA.tauEquiv_swaps_L1_L2
#print axioms PaperA.q4_no_characteristic_lagrangian
#print axioms PaperA.q4_no_characteristic_lagrangian_exists
#print axioms PaperA.q4_isometry_group_transitive_on_lagrangians
#print axioms PaperA.q5lagr_Z2_4_failure
#print axioms PaperA.q4_isReal
#print axioms PaperA.L1_isLagrangian
#print axioms PaperA.L2_isLagrangian
