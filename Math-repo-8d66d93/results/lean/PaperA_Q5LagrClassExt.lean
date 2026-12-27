import Mathlib

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open scoped BigOperators

/-!
# Paper A, §9, Theorem `q5lagr` — Lagrangian classification on `(Z/2)^4` and
# the minimal failure order `16`

Self-contained Lean 4 formalisation (import Mathlib only; no `sorry`, `admit`,
`native_decide`, or new axioms).  The file contains:

* the material of the committed `PaperA_Q5LagrMin.lean` (verbatim, with the
  standalone root-count section omitted): the order-16 non-characteristic
  example `q4 x = (x_1^2+x_2^2+3x_3^2+3x_4^2)/4` on `V4 = (Z/2)^4` with its
  two Lagrangians `L1 = {(a,b,a,b)}`, `L2 = {(a,b,b,a)}`, its reality
  `q4_isReal`, and the non-extendable 3-cycle `q5lagr_Z2_4_failure`; the
  orders 4 and 9 model theorems `zmod4_no_lagrangian`,
  `lagrangian_extension_A2`, `zmod9_not_real`, `lagrangian_extension_std`,
  `lagrangian_extension_V3`;

* **new: classification of all Lagrangians of the `(Z/2)^4` example**
  (`q4_lagrangian_classification`, `q4_lagrangians_exactly_two`): every
  Lagrangian of `q4` is `L1` or `L2`, and `q4_lagrangian_card` gives
  `|L| = 4`.  The proof reduces to the finite list of nonzero isotropic
  vectors `{va, vb, vc, va', vb'}` and the combinatorial lemma
  `q4_triple_fin`;

* **new: the minimality lower bound** (`lagrangian_extension_of_card_lt_sixteen`):
  for every real finite metric group `A` with `|A| < 16`, every Lagrangian
  `L <= A` has all automorphisms extend to anti-isometries.  This uses
  `card_eq_sq_of_lagrangian` (`|A| = |L|^2`, double counting with
  characters), the group classification lemmas `card_four_equiv` and
  `card_nine_equiv` (every abelian group of order 4 is `ZMod 4` or `(Z/2)^2`;
  every abelian group of order 9 is `ZMod 9` or `(Z/3)^2`), and transport
  along additive equivalences (`isFiniteMetricGroup_comp`, `isReal_comp`,
  `isLagrangian_map`, `extends_transport`);

* **new: the bundled minimality statement** `q5lagr_minimality_16`:
  the lower bound holds for all real finite metric groups of order `< 16`, and
  the `(Z/2)^4` example `q4, L1, phiEquiv` attains order `16`.

Not formalised here: the characteristic `E_2` order-16 example (it is in
`PaperA_Q5LagrExt.lean`), the root count `2^{omega(m)}` of `a^2 = -1`
(committed `PaperA_Q5LagrMin.lean`), and the general Milgram/Nikulin inputs
that the paper's `thm:q5lat` carries as hypotheses.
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

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

open scoped BigOperators

attribute [local instance] Classical.propDecidable


/-! ## The character-sum identity `|A| = |L|²` for a Lagrangian -/

noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by simp [cexp]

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

section CharSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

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

lemma sum_cexp_polar_sub {q : A → QZ} (hq : IsQuadraticForm q) (K : AddSubgroup A) (x : A)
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

/-- Double counting: for a non-degenerate finite metric group and a Lagrangian subgroup
`L`, one has `|A| = |L|²`. -/
theorem card_eq_sq_of_lagrangian (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) [Fintype L] : Fintype.card A = Fintype.card L ^ 2 := by
  classical
  have hpol : ∀ x ∈ L, ∀ y ∈ L, polar q x y = 0 := by
    intro x hx y hy
    have hxy : q (x + y) = 0 := hL.1 (x + y) (L.add_mem hx hy)
    simp [polar, hL.1 x hx, hL.1 y hy, hxy]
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
      · exact hL.2 a
      · intro ha y hy
        exact hpol a ha y hy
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

end CharSum

/-! ## Isomorphism classification of the abelian groups of order 4 and 9 -/

/-- `(Fin 2 → R) ≃+ R × R`. -/
def finTwoArrowEquivAdd (R : Type*) [AddCommGroup R] : (Fin 2 → R) ≃+ (R × R) where
  toFun f := (f 0, f 1)
  invFun x := ![x.1, x.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv x := rfl
  map_add' f g := rfl

/-- Every abelian group of order `4` is cyclic (`ZMod 4`) or elementary (`(Z/2)^2`). -/
lemma card_four_equiv (A : Type*) [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 4) :
    Nonempty (A ≃+ ZMod 4) ∨ Nonempty (A ≃+ A2) := by
  classical
  by_cases h : ∃ a : A, addOrderOf a = 4
  · left
    obtain ⟨a, ha⟩ := h
    have htop : AddSubgroup.zmultiples a = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_zmultiples, ha, Nat.card_eq_fintype_card, hA]
    have hgen : ∀ x : A, x ∈ AddSubgroup.zmultiples a := fun x => by
      rw [htop]; exact AddSubgroup.mem_top x
    have hcard : Nat.card A = 4 := by rw [Nat.card_eq_fintype_card, hA]
    exact ⟨(zmodAddEquivOfGenerator (G := A) (g := a) hgen hcard).symm⟩
  · right
    push Not at h
    have h2 : ∀ x : A, (2 : ℕ) • x = 0 := by
      intro x
      have hdvd : addOrderOf x ∣ 4 := by
        rw [← hA]; exact addOrderOf_dvd_card
      have hne : addOrderOf x ≠ 4 := fun hx => h x hx
      have hdvd2 : addOrderOf x ∣ 2 := by
        have hd' : addOrderOf x ∣ 2 ^ 2 := by simpa using hdvd
        obtain ⟨k, hk, hke⟩ :=
          (Nat.dvd_prime_pow (p := 2) (m := 2) (i := addOrderOf x) (by norm_num)).mp hd'
        interval_cases k
        · rw [pow_zero] at hke
          rw [hke]; exact one_dvd 2
        · rw [pow_one] at hke
          rw [hke]
        · rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hke
          exact absurd hke hne
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hdvd2
    letI : Module (ZMod 2) A := AddCommGroup.zmodModule h2
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hcardA : Nat.card A = 4 := by rw [Nat.card_eq_fintype_card, hA]
    have hpow : 2 ^ Module.finrank (ZMod 2) A = 4 := by
      have hh := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A)
      rw [hcardA, Nat.card_zmod] at hh
      exact hh.symm
    have hfr : Module.finrank (ZMod 2) A = 2 := by
      have h2 : 2 ^ Module.finrank (ZMod 2) A = 2 ^ 2 := by rw [hpow]; norm_num
      exact Nat.pow_right_injective (by norm_num : (2 : ℕ) ≤ 2) h2
    let lin : A ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      LinearEquiv.ofFinrankEq (R := ZMod 2) (M := A) (M' := Fin 2 → ZMod 2)
        (by rw [hfr, Module.finrank_fin_fun])
    exact ⟨lin.toAddEquiv.trans (finTwoArrowEquivAdd (ZMod 2))⟩

/-- Every abelian group of order `9` is cyclic (`ZMod 9`) or elementary (`(Z/3)^2`). -/
lemma card_nine_equiv (A : Type*) [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 9) :
    Nonempty (A ≃+ ZMod 9) ∨ Nonempty (A ≃+ V3) := by
  classical
  by_cases h : ∃ a : A, addOrderOf a = 9
  · left
    obtain ⟨a, ha⟩ := h
    have htop : AddSubgroup.zmultiples a = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_zmultiples, ha, Nat.card_eq_fintype_card, hA]
    have hgen : ∀ x : A, x ∈ AddSubgroup.zmultiples a := fun x => by
      rw [htop]; exact AddSubgroup.mem_top x
    have hcard : Nat.card A = 9 := by rw [Nat.card_eq_fintype_card, hA]
    exact ⟨(zmodAddEquivOfGenerator (G := A) (g := a) hgen hcard).symm⟩
  · right
    push Not at h
    have h3 : ∀ x : A, (3 : ℕ) • x = 0 := by
      intro x
      have hdvd : addOrderOf x ∣ 9 := by
        rw [← hA]; exact addOrderOf_dvd_card
      have hne : addOrderOf x ≠ 9 := fun hx => h x hx
      have hdvd3 : addOrderOf x ∣ 3 := by
        have hd' : addOrderOf x ∣ 3 ^ 2 := by simpa using hdvd
        obtain ⟨k, hk, hke⟩ :=
          (Nat.dvd_prime_pow (p := 3) (m := 2) (i := addOrderOf x) (by norm_num)).mp hd'
        interval_cases k
        · rw [pow_zero] at hke
          rw [hke]; exact one_dvd 3
        · rw [pow_one] at hke
          rw [hke]
        · rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hke
          exact absurd hke hne
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hdvd3
    letI : Module (ZMod 3) A := AddCommGroup.zmodModule h3
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hcardA : Nat.card A = 9 := by rw [Nat.card_eq_fintype_card, hA]
    have hpow : 3 ^ Module.finrank (ZMod 3) A = 9 := by
      have hh := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := A)
      rw [hcardA, Nat.card_zmod] at hh
      exact hh.symm
    have hfr : Module.finrank (ZMod 3) A = 2 := by
      have h2 : 3 ^ Module.finrank (ZMod 3) A = 3 ^ 2 := by rw [hpow]; norm_num
      exact Nat.pow_right_injective (by norm_num : (2 : ℕ) ≤ 3) h2
    let lin : A ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
      LinearEquiv.ofFinrankEq (R := ZMod 3) (M := A) (M' := Fin 2 → ZMod 3)
        (by rw [hfr, Module.finrank_fin_fun])
    exact ⟨lin.toAddEquiv.trans (finTwoArrowEquivAdd (ZMod 3))⟩

/-! ## Transport of the Lagrangian extension property along additive equivalences -/

section Transport

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma isFiniteMetricGroup_comp (e : B ≃+ A) (q : A → QZ)
    (hq : IsFiniteMetricGroup q) : IsFiniteMetricGroup (fun b => q (e b)) := by
  obtain ⟨hform, hnd⟩ := hq
  have hpol : ∀ x y : B, polar (fun b => q (e b)) x y = polar q (e x) (e y) := by
    intro x y
    simp only [polar]
    rw [e.map_add]
  constructor
  · refine { map_zero := ?_, map_neg := ?_, polar_add_left := ?_, polar_add_right := ?_ }
    · simp [hform.map_zero]
    · intro x; simp [hform.map_neg]
    · intro x y z
      rw [hpol, hpol, hpol, e.map_add, hform.polar_add_left]
    · intro x y z
      rw [hpol, hpol, hpol, e.map_add, hform.polar_add_right]
  · intro b hb
    apply e.injective
    rw [e.map_zero]
    apply hnd (e b)
    intro y
    have h := hb (e.symm y)
    rw [hpol] at h
    simpa [e.apply_symm_apply] using h

lemma isReal_comp (e : B ≃+ A) (q : A → QZ) (h : IsReal q) :
    IsReal (fun b => q (e b)) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨(e.trans σ).trans e.symm, ?_⟩
  intro b
  change q (e (e.symm (σ (e b)))) = - q (e b)
  rw [e.apply_symm_apply]
  exact hσ (e b)

lemma isLagrangian_map (e : B ≃+ A) (q : A → QZ) (L : AddSubgroup A)
    (hL : IsLagrangian q L) :
    IsLagrangian (fun b => q (e b)) (L.map e.symm.toAddMonoidHom) := by
  have hpol : ∀ x y : B, polar (fun b => q (e b)) x y = polar q (e x) (e y) := by
    intro x y
    simp only [polar]
    rw [e.map_add]
  constructor
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := (AddSubgroup.mem_map (f := e.symm.toAddMonoidHom)).mp hx
    change q (e (e.symm l)) = 0
    rw [e.apply_symm_apply]
    exact hL.1 l hl
  · intro x hx
    have hex : e x ∈ L := by
      apply hL.2 (e x)
      intro y hy
      have hy' : e.symm y ∈ L.map e.symm.toAddMonoidHom :=
        (AddSubgroup.mem_map (f := e.symm.toAddMonoidHom)).mpr ⟨y, hy, rfl⟩
      have h := hx (e.symm y) hy'
      rw [hpol] at h
      simpa [e.apply_symm_apply] using h
    exact (AddSubgroup.mem_map (f := e.symm.toAddMonoidHom)).mpr ⟨e x, hex, by simp⟩

/-- If the Lagrangian extension property holds on a model space `B`, it holds on any
space `A` additively equivalent to `B`. -/
private lemma extends_transport (e : B ≃+ A) (q : A → QZ) (L : AddSubgroup A)
    (φ : L ≃+ L) (hL : IsLagrangian q L)
    (hbase : ∀ (qB : B → QZ), IsFiniteMetricGroup qB → IsReal qB →
      ∀ (L' : AddSubgroup B), IsLagrangian qB L' → ∀ (φ' : L' ≃+ L'),
        ∃ σ : B ≃+ B, IsAntiIsometry qB σ ∧ ∀ l : L', σ l.1 = (φ' l).1)
    (hq : IsFiniteMetricGroup q) (hreal : IsReal q) :
    ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1 := by
  classical
  let qB : B → QZ := fun b => q (e b)
  let L' : AddSubgroup B := L.map e.symm.toAddMonoidHom
  have hqB : IsFiniteMetricGroup qB := isFiniteMetricGroup_comp e q hq
  have hrealB : IsReal qB := isReal_comp e q hreal
  have hL' : IsLagrangian qB L' := isLagrangian_map e q L hL
  let eL : L' ≃+ L :=
    { toFun := fun x => ⟨e x.1, by
        obtain ⟨l, hl, hxl⟩ := (AddSubgroup.mem_map (f := e.symm.toAddMonoidHom)).mp x.2
        rw [← hxl]
        simpa using hl⟩
      invFun := fun l => ⟨e.symm l.1,
        (AddSubgroup.mem_map (f := e.symm.toAddMonoidHom)).mpr ⟨l.1, l.2, rfl⟩⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro l; apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp }
  let φ' : L' ≃+ L' := (eL.trans φ).trans eL.symm
  obtain ⟨σB, hσBanti, hσBrest⟩ := hbase qB hqB hrealB L' hL' φ'
  refine ⟨(e.symm.trans σB).trans e, ?_, ?_⟩
  · intro a
    change q (e (σB (e.symm a))) = - q a
    have h := hσBanti (e.symm a)
    change q (e (σB (e.symm a))) = - q (e (e.symm a)) at h
    simpa [e.apply_symm_apply] using h
  · intro l
    set x : L' := eL.symm l with hx
    have hxl : eL x = l := by simp [x]
    have hσx : σB x.1 = (φ' x).1 := hσBrest x
    have hφ'x : eL (φ' x) = φ (eL x) := by
      simp [φ', AddEquiv.trans_apply]
    have hval : e x.1 = l.1 := by rw [← hxl]; rfl
    have he : e.symm l.1 = x.1 := by rw [← hval]; simp
    change e (σB (e.symm l.1)) = (φ l).1
    rw [he, hσx]
    have h2 := congrArg Subtype.val hφ'x
    rw [hxl] at h2
    exact h2

end Transport

/-! ## The lower bound: every Lagrangian extends below order `16` -/

/-- For every real finite metric group of order `< 16` and every Lagrangian `L`, every
automorphism of `L` extends to an anti-isometry. -/
theorem lagrangian_extension_of_card_lt_sixteen
    {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ)
    (hq : IsFiniteMetricGroup q) (hreal : IsReal q) (hcard : Fintype.card A < 16)
    (L : AddSubgroup A) (hL : IsLagrangian q L) (φ : L ≃+ L) :
    ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1 := by
  classical
  have hsq : Fintype.card A = Fintype.card L ^ 2 := card_eq_sq_of_lagrangian hq hL
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card L = n := ⟨_, rfl⟩
  rw [hn] at hsq
  have hpos : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos
  have hle : n ≤ 3 := by
    by_contra hc
    have h4 : 4 ≤ n := by omega
    have h16 : 16 ≤ n ^ 2 := by nlinarith
    omega
  have hcases : Fintype.card A = 1 ∨ Fintype.card A = 4 ∨ Fintype.card A = 9 := by
    interval_cases n
    · left; rw [hsq]; norm_num
    · right; left; rw [hsq]; norm_num
    · right; right; rw [hsq]; norm_num
  rcases hcases with h1 | h4 | h9
  · haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    refine ⟨AddEquiv.refl A, ?_, ?_⟩
    · intro x
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      simp [hq.1.map_zero]
    · intro l
      exact Subsingleton.elim _ _
  · rcases card_four_equiv A h4 with h | h
    · obtain ⟨e4⟩ := h
      exfalso
      have hq4 : IsFiniteMetricGroup (fun z : ZMod 4 => q (e4.symm z)) :=
        isFiniteMetricGroup_comp e4.symm q hq
      have hL4 : IsLagrangian (fun z : ZMod 4 => q (e4.symm z))
          (L.map e4.toAddMonoidHom) := by
        simpa using isLagrangian_map e4.symm q L hL
      exact zmod4_no_lagrangian _ hq4 _ hL4
    · obtain ⟨e2⟩ := h
      exact extends_transport e2.symm q L φ hL
        (fun qB hqB hrealB => lagrangian_extension_A2 qB hqB hrealB) hq hreal
  · rcases card_nine_equiv A h9 with h | h
    · obtain ⟨e9⟩ := h
      exfalso
      have hq9 : IsFiniteMetricGroup (fun z : ZMod 9 => q (e9.symm z)) :=
        isFiniteMetricGroup_comp e9.symm q hq
      have hreal9 : IsReal (fun z : ZMod 9 => q (e9.symm z)) :=
        isReal_comp e9.symm q hreal
      exact zmod9_not_real _ hq9 hreal9
    · obtain ⟨e3⟩ := h
      exact extends_transport e3.symm q L φ hL
        (fun qB hqB _ => lagrangian_extension_V3 qB hqB) hq hreal

/-! ## Classification of all Lagrangians of the `(Z/2)^4` example -/

lemma V4_add_self (z : V4) : z + z = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (z i)

/-- Finite combinatorial input for the classification: the only triples of distinct
nonzero isotropic vectors of `q4` closed under sum are `{va, vb, vc}` and
`{va', vb', vc}`. -/
lemma q4_triple_fin (x y : V4) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x = 0 ∨ x = vc ∨ x = va ∨ x = vb ∨ x = va' ∨ x = vb')
    (hy : y = 0 ∨ y = vc ∨ y = va ∨ y = vb ∨ y = va' ∨ y = vb')
    (hxy : x ≠ y)
    (hsum : x + y = 0 ∨ x + y = vc ∨ x + y = va ∨ x + y = vb ∨ x + y = va' ∨ x + y = vb') :
    ({x, y, x + y} : Finset V4) = {va, vb, vc} ∨
    ({x, y, x + y} : Finset V4) = {va', vb', vc} := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hx0
  all_goals rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hy0
    | exact absurd rfl hxy
    | (exfalso; revert hsum; decide)
    | decide

lemma q4_lagrangian_card (L : AddSubgroup V4) (hL : IsLagrangian q4 L) :
    Fintype.card L = 4 := by
  have hcard : Fintype.card V4 = 16 := by simp [V4, ZMod.card]
  have hsq := card_eq_sq_of_lagrangian isFiniteMetricGroup_q4 hL
  rw [hcard] at hsq
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card L = n := ⟨_, rfl⟩
  rw [hn] at hsq
  have hpos : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos
  have hle : n ≤ 4 := by
    by_contra hc
    have h5 : 5 ≤ n := by omega
    have h25 : 25 ≤ n ^ 2 := by nlinarith
    omega
  rw [hn]
  interval_cases n
  · omega
  · omega
  · omega
  · rfl

/-- **Classification of all Lagrangians of the `(Z/2)^4` example.** For
`q4(x) = (x₁²+x₂²+3x₃²+3x₄²)/4`, the only Lagrangians are `L1 = {(a,b,a,b)}` and
`L2 = {(a,b,b,a)}`. -/
theorem q4_lagrangian_classification (L : AddSubgroup V4) (hL : IsLagrangian q4 L) :
    L = L1 ∨ L = L2 := by
  classical
  have hcardL : Fintype.card L = 4 := q4_lagrangian_card L hL
  have hex : ∃ x ∈ L, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset L) = {0} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (hcon z.1 z.2)
    have hc1 : Fintype.card L = 1 := by
      rw [← Finset.card_univ, hsub]
      simp
    omega
  obtain ⟨x, hxL, hx0⟩ := hex
  have hy_ex : ∃ y ∈ L, y ≠ 0 ∧ y ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset L).image (fun z : L => z.1) ⊆ ({0, x} : Finset V4) := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨z, _, rfl⟩ := hw
      by_cases h0 : z.1 = 0
      · simp [h0]
      · have hx_eq : z.1 = x := hcon z.1 z.2 h0
        simp [hx_eq]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.coe_injective] at hc
    have hc4 : (Finset.univ : Finset L).card = 4 := by simpa using hcardL
    rw [hc4] at hc
    have hc2 : ({0, x} : Finset V4).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨y, hyL, hy0, hyx⟩ := hy_ex
  have hsumL : x + y ∈ L := L.add_mem hxL hyL
  have hxS := (q4_eq_zero_iff_iso x).mp (hL.1 x hxL)
  have hyS := (q4_eq_zero_iff_iso y).mp (hL.1 y hyL)
  have hsumS := (q4_eq_zero_iff_iso (x + y)).mp (hL.1 (x + y) hsumL)
  have hxye : x ≠ y := fun h => hyx h.symm
  have htriple := q4_triple_fin x y hx0 hy0 hxS hyS hxye hsumS
  -- distinctness of `0, x, y, x + y`
  have hxy0 : x + y ≠ 0 := by
    intro h0
    have h : y = x := by
      calc y = 0 + y := (zero_add y).symm
        _ = (x + x) + y := by rw [V4_add_self x]
        _ = x + (x + y) := by rw [add_assoc]
        _ = x + 0 := by rw [h0]
        _ = x := add_zero x
    exact hxye h.symm
  have hxyx : x + y ≠ x := by
    intro h
    have h' : x + y = x + 0 := by rw [h, add_zero]
    exact hy0 (add_left_cancel h')
  have hxyy : x + y ≠ y := by
    intro h
    have h' : x + y = 0 + y := by rw [h, zero_add]
    exact hx0 (add_right_cancel h')
  have hcardS : ({0, x, y, x + y} : Finset V4).card = 4 := by
    have h1 : (0 : V4) ∉ ({x, y, x + y} : Finset V4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hx0, Ne.symm hy0, Ne.symm hxy0⟩
    have h2 : x ∉ ({y, x + y} : Finset V4) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxye, Ne.symm hxyx⟩
    have h3 : y ∉ ({x + y} : Finset V4) := by
      simp only [Finset.mem_singleton]
      exact Ne.symm hxyy
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hfcard : (Finset.univ.filter (fun w : V4 => w ∈ L)).card = 4 := by
    rw [← Fintype.card_subtype, hcardL]
  have hsub : ({0, x, y, x + y} : Finset V4) ⊆ Finset.univ.filter (fun w : V4 => w ∈ L) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl
    · exact L.zero_mem
    · exact hxL
    · exact hyL
    · exact hsumL
  have heq : ({0, x, y, x + y} : Finset V4) = Finset.univ.filter (fun w : V4 => w ∈ L) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardS, hfcard])
  have hLset : ∀ z : V4, z ∈ L ↔ z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
    intro z
    constructor
    · intro hz
      have hmem : z ∈ Finset.univ.filter (fun w : V4 => w ∈ L) := by simp [hz]
      rw [← heq] at hmem
      simpa using hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact L.zero_mem
      · exact hxL
      · exact hyL
      · exact hsumL
  have hL1mem : ∀ z : V4, z ∈ L1 ↔ z = 0 ∨ z = va ∨ z = vb ∨ z = vc := by
    intro z
    rw [mem_L1_iff]
    revert z
    decide
  have hL2mem : ∀ z : V4, z ∈ L2 ↔ z = 0 ∨ z = va' ∨ z = vb' ∨ z = vc := by
    intro z
    rw [mem_L2_iff]
    revert z
    decide
  rcases htriple with h | h
  · left
    apply AddSubgroup.ext
    intro z
    have hz : (z = x ∨ z = y ∨ z = x + y) ↔ (z = va ∨ z = vb ∨ z = vc) := by
      have hz' : z ∈ ({x, y, x + y} : Finset V4) ↔ z ∈ ({va, vb, vc} : Finset V4) := by rw [h]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hz'
    rw [hLset z, hL1mem z, hz]
  · right
    apply AddSubgroup.ext
    intro z
    have hz : (z = x ∨ z = y ∨ z = x + y) ↔ (z = va' ∨ z = vb' ∨ z = vc) := by
      have hz' : z ∈ ({x, y, x + y} : Finset V4) ↔ z ∈ ({va', vb', vc} : Finset V4) := by rw [h]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hz'
    rw [hLset z, hL2mem z, hz]

theorem q4_lagrangians_exactly_two (L : AddSubgroup V4) :
    IsLagrangian q4 L ↔ L = L1 ∨ L = L2 :=
  ⟨q4_lagrangian_classification L,
    by rintro (rfl | rfl); exact L1_isLagrangian; exact L2_isLagrangian⟩

/-- **Minimal order 16 for a Lagrangian failure.** The lower bound holds for all real
finite metric groups of order `< 16`, and the `(Z/2)^4` example `q4` with its Lagrangian
`L1` attains order `16`. -/
theorem q5lagr_minimality_16 :
    (∀ {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ),
      IsFiniteMetricGroup q → IsReal q → Fintype.card A < 16 →
      ∀ (L : AddSubgroup A), IsLagrangian q L → ∀ φ : L ≃+ L,
        ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1) ∧
    (∃ (q : V4 → QZ) (L : AddSubgroup V4) (φ : L ≃+ L),
      Fintype.card V4 = 16 ∧ IsFiniteMetricGroup q ∧ IsReal q ∧ IsLagrangian q L ∧
      ¬ ∃ σ : V4 ≃+ V4, IsAntiIsometry q σ ∧ ∀ l : L, σ l.1 = (φ l).1) := by
  constructor
  · intro A _ _ q hq hreal hcard L hL φ
    exact lagrangian_extension_of_card_lt_sixteen q hq hreal hcard L hL φ
  · obtain ⟨φ0, hφ0⟩ := q5lagr_Z2_4_failure
    refine ⟨q4, L1, φ0, ?_, isFiniteMetricGroup_q4, q4_isReal, L1_isLagrangian, hφ0⟩
    simp [V4, ZMod.card]

end PaperA


/-! ## Axiom audit -/
#print axioms PaperA.card_eq_sq_of_lagrangian
#print axioms PaperA.card_four_equiv
#print axioms PaperA.card_nine_equiv
#print axioms PaperA.lagrangian_extension_of_card_lt_sixteen
#print axioms PaperA.q4_lagrangian_card
#print axioms PaperA.q4_lagrangian_classification
#print axioms PaperA.q4_lagrangians_exactly_two
#print axioms PaperA.q5lagr_minimality_16
#print axioms PaperA.q5lagr_Z2_4_failure
#print axioms PaperA.L1_isLagrangian
#print axioms PaperA.L2_isLagrangian
#print axioms PaperA.q4_isReal
