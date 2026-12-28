/-
  Paper A, §8 ("The 2-adic Hermitian/Brown lift (Q3)"): the Z/4 reading.

  Over R = Z/4 with identity involution, M = (Z/4)^n with det H odd,
  Q(x) = x^T H x mod 4 factors through V = M/2M ≅ F_2^n and is a nonsingular
  Brown Z/4-valued quadratic form.  Its Brown invariant equals c(A,q) for the
  exponent-2 module A = V, q = Q/4.  Consequently all exponent-2 finite metric
  groups lift, all eight Brown values occur, and modules with an element of
  order ≥ 4 or odd order do not lift.

  Self-contained (imports Mathlib only).
-/
import Mathlib

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped BigOperators
open Matrix

namespace PaperA

/-! ## Value group, quadratic forms, Gauss sums and phases
    (definitions and lemmas copied verbatim from `PaperA_Core.lean`) -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The canonical character `ℝ/ℤ → ℂ`, `x ↦ exp(2π i x)`. -/
noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by
  simp [cexp]

lemma cexp_add (x y : QZ) : cexp (x + y) = cexp x * cexp y := by
  simp [cexp, AddCircle.toCircle_add]

lemma cexp_nsmul (n : ℕ) (x : QZ) : cexp (n • x) = cexp x ^ n := by
  unfold cexp
  rw [AddCircle.toCircle_nsmul]
  simp only [Circle.coe_pow]

/-- `[a] = [b]` in `QZ = ℝ/ℤ` iff `a - b` is an integer. -/
lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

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

end IsQuadraticForm

end Quadratic

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

end GaussSum

noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

lemma zeta8_pow_eq_exp (n : ℕ) :
    zeta8 ^ n = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I / 8)) := by
  rw [zeta8, ← Complex.exp_nat_mul]

lemma zeta8_pow_eight : zeta8 ^ 8 = 1 := by
  rw [zeta8_pow_eq_exp]
  have : ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_eq_one_iff]
  exact ⟨1, by ring⟩

lemma zeta8_pow_add_eight (n : ℕ) : zeta8 ^ (n + 8) = zeta8 ^ n := by
  rw [pow_add, zeta8_pow_eight, mul_one]

lemma zeta8_pow_mod (n : ℕ) : zeta8 ^ n = zeta8 ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add, pow_mul, zeta8_pow_eight, one_pow, one_mul]

lemma zeta8_pow_inj {a b : ℕ} (ha : a < 8) (hb : b < 8)
    (h : zeta8 ^ a = zeta8 ^ b) : a = b := by
  rw [zeta8_pow_eq_exp, zeta8_pow_eq_exp] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hdiv : (a : ℂ) * (2 * Real.pi * Complex.I / 8)
      = (b : ℂ) * (2 * Real.pi * Complex.I / 8) + n * (2 * Real.pi * Complex.I) := hn
  have h2 : ((a : ℂ) - b) = 8 * n := by
    have : ((a : ℂ) - b) * (2 * Real.pi * Complex.I / 8) = n * (2 * Real.pi * Complex.I) := by
      linear_combination hdiv
    have h3 : ((a : ℂ) - b) * (1/8) = n := by
      have := congrArg (fun z : ℂ => z / (2 * Real.pi * Complex.I)) this
      field_simp at this ⊢
      linear_combination this
    linear_combination 8 * h3
  have h3 : (a : ℂ) = b + 8 * n := by linear_combination h2
  have hint : (a : ℤ) = b + 8 * n := by
    have h4 : ((a : ℤ) : ℂ) = ((b + 8 * n : ℤ) : ℂ) := by
      push_cast
      exact h3
    exact_mod_cast h4
  have ha' : (a : ℤ) < 8 := by exact_mod_cast ha
  have hb'' : (b : ℤ) < 8 := by exact_mod_cast hb
  have : n = 0 := by omega
  rw [this] at hint
  omega

section Phases

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- `c` is a Gauss-sum phase of `q` if `τ(q) = ζ₈^c`. -/
def HasPhase (q : A → QZ) (c : ZMod 8) : Prop :=
  tau q = zeta8 ^ c.val

lemma hasPhase_unique {q : A → QZ} (hq : IsFiniteMetricGroup q) {c c' : ZMod 8}
    (h : HasPhase q c) (h' : HasPhase q c') : c = c' := by
  have heq : zeta8 ^ c.val = zeta8 ^ c'.val := by
    rw [← h, ← h']
  have hv := zeta8_pow_inj (ZMod.val_lt c) (ZMod.val_lt c') heq
  exact ZMod.val_injective 8 hv

end Phases

/-! ## Elementary `ZMod 2` / `ZMod 4` arithmetic -/

@[simp] lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := by decide
@[simp] lemma zmod2_val_one : (1 : ZMod 2).val = 1 := by decide
@[simp] lemma zmod4_val_zero : (0 : ZMod 4).val = 0 := by decide
@[simp] lemma zmod4_val_one : (1 : ZMod 4).val = 1 := by decide
@[simp] lemma zmod4_val_two : (2 : ZMod 4).val = 2 := by decide
@[simp] lemma zmod4_val_three : (3 : ZMod 4).val = 3 := by decide
@[simp] lemma zmod8_val_zero : (0 : ZMod 8).val = 0 := by decide
@[simp] lemma zmod8_val_one : (1 : ZMod 8).val = 1 := by decide
@[simp] lemma zmod8_val_two : (2 : ZMod 8).val = 2 := by decide
@[simp] lemma zmod8_val_three : (3 : ZMod 8).val = 3 := by decide
@[simp] lemma zmod8_val_four : (4 : ZMod 8).val = 4 := by decide
@[simp] lemma zmod8_val_five : (5 : ZMod 8).val = 5 := by decide
@[simp] lemma zmod8_val_six : (6 : ZMod 8).val = 6 := by decide
@[simp] lemma zmod8_val_seven : (7 : ZMod 8).val = 7 := by decide

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma zmod4_eq_zero_or_one_or_two_or_three (x : ZMod 4) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

lemma zmod2_val_eq_zero_or_one (x : ZMod 2) : x.val = 0 ∨ x.val = 1 := by
  have := ZMod.val_lt x
  omega

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma zmod2_val_add_val (a b : ZMod 2) :
    (((a + b).val : ℕ) : ZMod 4) =
      ((a.val : ℕ) : ZMod 4) + ((b.val : ℕ) : ZMod 4) + 2 * (((a * b).val : ℕ) : ZMod 4) := by
  revert a b; decide

lemma zmod2_two_mul_val_inj {a b : ZMod 2}
    (h : (2 : ZMod 4) * ((a.val : ℕ) : ZMod 4)
        = (2 : ZMod 4) * ((b.val : ℕ) : ZMod 4)) : a = b := by
  revert a b; decide

lemma zmod2_two_mul_val_add (a b : ZMod 2) :
    (2 : ZMod 4) * (((a + b).val : ℕ) : ZMod 4)
      = (2 : ZMod 4) * ((a.val : ℕ) : ZMod 4)
        + (2 : ZMod 4) * ((b.val : ℕ) : ZMod 4) := by
  revert a b; decide

/-- Reduction `ZMod 4 → ZMod 2`. -/
def red42 : ZMod 4 →+* ZMod 2 where
  toFun x := ((x.val % 2 : ℕ) : ZMod 2)
  map_one' := by decide
  map_mul' := by intro x y; revert x y; decide
  map_zero' := by decide
  map_add' := by intro x y; revert x y; decide

lemma red42_apply (x : ZMod 4) : red42 x = ((x.val % 2 : ℕ) : ZMod 2) := rfl

@[simp] lemma red42_zero : red42 0 = 0 := by decide
@[simp] lemma red42_one : red42 1 = 1 := by decide
@[simp] lemma red42_two : red42 2 = 0 := by decide
@[simp] lemma red42_three : red42 3 = 1 := by decide

lemma red42_val_zmod2 (v : ZMod 2) : red42 ((v.val : ℕ) : ZMod 4) = v := by
  revert v; decide

lemma two_mul_eq_two_mul_val_red42 (x : ZMod 4) :
    (2 : ZMod 4) * x = (2 : ZMod 4) * ((red42 x).val : ℕ) := by
  revert x; decide

lemma red42_eq_one_of_isUnit {x : ZMod 4} (hx : IsUnit x) : red42 x = 1 := by
  have hcop : Nat.Coprime x.val 4 := by
    have h := (ZMod.isUnit_iff_coprime x.val 4).mp ?_
    · exact h
    simpa [ZMod.natCast_zmod_val x] using hx
  have hv := ZMod.val_lt x
  have hxval : x.val = 1 ∨ x.val = 3 := by
    interval_cases x.val <;> simp_all [Nat.coprime_iff_gcd_eq_one]
  have hx' : x = 1 ∨ x = 3 := by
    rw [← ZMod.natCast_zmod_val x]
    rcases hxval with h | h <;> [left; right] <;> rw [h] <;> simp
  rcases hx' with rfl | rfl <;> decide

/-! ## Brown forms: `Z/4`-valued quadratic forms on exponent-2 groups -/

/-- A nonsingular Brown form on an exponent-2 abelian group `V`:
`Q : V → Z/4` is a quadratic refinement of the `F_2`-valued bilinear form `B`. -/
structure BrownForm (V : Type*) [AddCommGroup V] where
  Q : V → ZMod 4
  B : V → V → ZMod 2
  exp_two : ∀ x : V, x + x = 0
  map_zero : Q 0 = 0
  add_left : ∀ x y z : V, B (x + y) z = B x z + B y z
  add_right : ∀ x y z : V, B x (y + z) = B x y + B x z
  quad_add : ∀ x y : V, Q (x + y) = Q x + Q y + 2 * (((B x y).val : ℕ) : ZMod 4)

/-- `c • x` for `c ∈ Z/2` and `x ∈ V` (using the `0/1` representatives). -/
def smul2 {V : Type*} [AddCommGroup V] (c : ZMod 2) (x : V) : V := c.val • x

lemma BrownForm.neg_eq_self {V : Type*} [AddCommGroup V] (F : BrownForm V) (x : V) : -x = x := by
  have h := F.exp_two x
  calc -x = -x + 0 := by rw [add_zero]
    _ = -x + (x + x) := by rw [h]
    _ = (-x + x) + x := by rw [add_assoc]
    _ = x := by simp

lemma smul2_zero {V : Type*} [AddCommGroup V] (x : V) : smul2 0 x = 0 := by
  simp [smul2]

lemma smul2_one {V : Type*} [AddCommGroup V] (x : V) : smul2 1 x = x := by
  simp [smul2]

lemma smul2_add_self {V : Type*} [AddCommGroup V] (hV : ∀ x : V, x + x = 0)
    (c : ZMod 2) (x : V) : smul2 c x + smul2 c x = 0 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [smul2, hV x]

lemma smul2_add {V : Type*} [AddCommGroup V] (hV : ∀ x : V, x + x = 0)
    (c d : ZMod 2) (x : V) : smul2 (c + d) x = smul2 c x + smul2 d x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
  simp [smul2, hV x, zmod2_add_self]

lemma smul2_add_right {V : Type*} [AddCommGroup V] (c : ZMod 2) (x y : V) :
    smul2 c (x + y) = smul2 c x + smul2 c y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [smul2]

namespace BrownForm

variable {V : Type*} [AddCommGroup V] (F : BrownForm V)

/-- Non-degeneracy of the associated `F_2`-bilinear form. -/
def Nondegenerate (F : BrownForm V) : Prop :=
  ∀ x : V, (∀ y : V, F.B x y = 0) → x = 0

lemma B_zero_right (x : V) : F.B x 0 = 0 := by
  have h := F.add_right x 0 0
  simp only [add_zero] at h
  have h' := congrArg (fun t : ZMod 2 => t - F.B x 0) h
  simpa using h'.symm

lemma B_zero_left (y : V) : F.B 0 y = 0 := by
  have h := F.add_left 0 0 y
  simp only [zero_add] at h
  have h' := congrArg (fun t : ZMod 2 => t - F.B 0 y) h
  simpa using h'.symm

lemma B_neg_right (x y : V) : F.B x (-y) = F.B x y := by rw [F.neg_eq_self y]

lemma B_neg_left (x y : V) : F.B (-x) y = F.B x y := by rw [F.neg_eq_self x]

lemma B_symm (x y : V) : F.B x y = F.B y x := by
  have h1 := F.quad_add x y
  have h2 := F.quad_add y x
  rw [add_comm y x] at h2
  have h3 : (2 : ZMod 4) * ((F.B x y).val : ℕ)
      = (2 : ZMod 4) * ((F.B y x).val : ℕ) := by
    have h4 : F.Q x + F.Q y + 2 * (((F.B x y).val : ℕ) : ZMod 4)
        = F.Q y + F.Q x + 2 * (((F.B y x).val : ℕ) : ZMod 4) := by
      rw [← h1, ← h2]
    have h5 : (F.Q x + F.Q y) + 2 * (((F.B x y).val : ℕ) : ZMod 4)
        = (F.Q x + F.Q y) + 2 * (((F.B y x).val : ℕ) : ZMod 4) := by
      rw [h4]; abel
    exact add_left_cancel h5
  exact zmod2_two_mul_val_inj h3

lemma B_add_left (x y z : V) : F.B (x + y) z = F.B x z + F.B y z := F.add_left x y z

lemma B_add_right (x y z : V) : F.B x (y + z) = F.B x y + F.B x z := F.add_right x y z

/-- `B x x` is the parity of `Q x`. -/
lemma red42_Q_eq_B_self (x : V) : red42 (F.Q x) = F.B x x := by
  have h := F.quad_add x x
  rw [F.exp_two x, F.map_zero] at h
  revert h
  generalize F.Q x = q
  generalize F.B x x = b
  revert q b
  decide

/-- Restriction of `F` to the kernel of `y ↦ B x y`. -/
def kerB (x : V) : AddSubgroup V where
  carrier := {y | F.B x y = 0}
  zero_mem' := F.B_zero_right x
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [F.add_right, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [F.neg_eq_self a, ha]

/-- Restriction of `F` to `kerB x`. -/
def restrict (x : V) : BrownForm (F.kerB x) where
  Q y := F.Q y.1
  B y z := F.B y.1 z.1
  exp_two y := Subtype.ext (by simpa using F.exp_two y.1)
  map_zero := by simpa using F.map_zero
  add_left y z w := by simpa using F.add_left y.1 z.1 w.1
  add_right y z w := by simpa using F.add_right y.1 z.1 w.1
  quad_add y z := by simpa using F.quad_add y.1 z.1

/-- The joint kernel of `B e` and `B f`. -/
def orth2 (e f : V) : AddSubgroup V where
  carrier := {y | F.B e y = 0 ∧ F.B f y = 0}
  zero_mem' := ⟨F.B_zero_right e, F.B_zero_right f⟩
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    constructor
    · rw [F.add_right, ha.1, hb.1, add_zero]
    · rw [F.add_right, ha.2, hb.2, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    constructor
    · rw [F.neg_eq_self a]; exact ha.1
    · rw [F.neg_eq_self a]; exact ha.2

/-- Restriction of `F` to `orth2 e f`. -/
def restrict2 (e f : V) : BrownForm (F.orth2 e f) where
  Q y := F.Q y.1
  B y z := F.B y.1 z.1
  exp_two y := Subtype.ext (by simpa using F.exp_two y.1)
  map_zero := by simpa using F.map_zero
  add_left y z w := by simpa using F.add_left y.1 z.1 w.1
  add_right y z w := by simpa using F.add_right y.1 z.1 w.1
  quad_add y z := by simpa using F.quad_add y.1 z.1

/-- Orthogonal sum of two Brown forms. -/
def sum {W : Type*} [AddCommGroup W] (F : BrownForm V) (G : BrownForm W) :
    BrownForm (V × W) where
  Q p := F.Q p.1 + G.Q p.2
  B p q := F.B p.1 q.1 + G.B p.2 q.2
  exp_two p := by
    ext <;> simp [F.exp_two, G.exp_two]
  map_zero := by simp [F.map_zero, G.map_zero]
  add_left p q r := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [F.add_left, G.add_left]
    ring
  add_right p q r := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [F.add_right, G.add_right]
    ring
  quad_add p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [F.quad_add, G.quad_add, zmod2_two_mul_val_add]
    abel

lemma nondegenerate_sum {W : Type*} [AddCommGroup W] {F : BrownForm V} {G : BrownForm W}
    (hF : F.Nondegenerate) (hG : G.Nondegenerate) : (F.sum G).Nondegenerate := by
  intro x hx
  apply Prod.ext
  · apply hF
    intro y
    have h := hx (y, 0)
    simpa [sum, F.B_zero_right, G.B_zero_right] using h
  · apply hG
    intro z
    have h := hx (0, z)
    simpa [sum, F.B_zero_right, G.B_zero_left] using h

end BrownForm

/-! ## `ZMod 4 → ℝ/ℤ` and `ZMod 2 → ℝ/ℤ` -/

/-- `ZMod 4 → ℝ/ℤ`, `k ↦ k/4`. -/
noncomputable def zmod4ToQZ : ZMod 4 →+ QZ where
  toFun k := ((((k.val : ℤ) : ℝ) / 4 : ℝ) : QZ)
  map_zero' := by simp
  map_add' a b := by
    have hsum : ((((a.val : ℤ) : ℝ) / 4 : ℝ) : QZ) + ((((b.val : ℤ) : ℝ) / 4 : ℝ) : QZ)
        = (((((a.val : ℤ) + (b.val : ℤ) : ℤ) : ℝ) / 4 : ℝ) : QZ) := by
      rw [← AddCircle.coe_add]
      congr 1
      push_cast
      ring
    rw [hsum]
    exact (QZ.coe_div_eq_iff (a := ((a + b).val : ℤ))
      (b := ((a.val : ℤ) + (b.val : ℤ))) (n := 4) (by norm_num)).mpr (by
        have h1 : (((a + b).val : ℤ) : ZMod 4) = a + b := by
          push_cast
          exact ZMod.natCast_zmod_val (a + b)
        have h2 : (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod 4) = a + b := by
          push_cast
          rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b]
        rw [h1, h2])

/-- `ZMod 2 → ℝ/ℤ`, `k ↦ k/2`. -/
noncomputable def zmod2ToQZ : ZMod 2 →+ QZ where
  toFun k := ((((k.val : ℤ) : ℝ) / 2 : ℝ) : QZ)
  map_zero' := by simp
  map_add' a b := by
    have hsum : ((((a.val : ℤ) : ℝ) / 2 : ℝ) : QZ) + ((((b.val : ℤ) : ℝ) / 2 : ℝ) : QZ)
        = (((((a.val : ℤ) + (b.val : ℤ) : ℤ) : ℝ) / 2 : ℝ) : QZ) := by
      rw [← AddCircle.coe_add]
      congr 1
      push_cast
      ring
    rw [hsum]
    exact (QZ.coe_div_eq_iff (a := ((a + b).val : ℤ))
      (b := ((a.val : ℤ) + (b.val : ℤ))) (n := 2) (by norm_num)).mpr (by
        have h1 : (((a + b).val : ℤ) : ZMod 2) = a + b := by
          push_cast
          exact ZMod.natCast_zmod_val (a + b)
        have h2 : (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod 2) = a + b := by
          push_cast
          rw [ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b]
        rw [h1, h2])

@[simp] lemma zmod2ToQZ_zero : zmod2ToQZ 0 = 0 := by
  change (((((0 : ZMod 2).val : ℤ) : ℝ) / 2 : ℝ) : QZ) = 0
  rw [zmod2_val_zero]
  simp

@[simp] lemma zmod2ToQZ_one : zmod2ToQZ 1 = (((1 : ℝ) / 2 : ℝ) : QZ) := by
  change (((((1 : ZMod 2).val : ℤ) : ℝ) / 2 : ℝ) : QZ) = _
  rw [zmod2_val_one]
  norm_num

lemma zmod2ToQZ_eq_zero_iff (b : ZMod 2) : zmod2ToQZ b = 0 ↔ b = 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · rw [zmod2ToQZ_one]
    constructor
    · intro h
      have h' : (((1 : ℝ) / 2 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h
      rw [QZ.coe_eq_iff] at h'
      obtain ⟨m, hm⟩ := h'
      have hm' : (m : ℝ) = 1 / 2 := by simpa using hm
      have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
      have h2' : 2 * m = 1 := by exact_mod_cast h2
      omega
    · intro h
      exact absurd h (by decide)

lemma zmod2ToQZ_inj {a b : ZMod 2} (h : zmod2ToQZ a = zmod2ToQZ b) : a = b := by
  have hsub : zmod2ToQZ (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((zmod2ToQZ_eq_zero_iff (a - b)).mp hsub)

@[simp] lemma zmod4ToQZ_zero : zmod4ToQZ 0 = 0 := by
  change (((((0 : ZMod 4).val : ℤ) : ℝ) / 4 : ℝ) : QZ) = 0
  rw [zmod4_val_zero]
  simp

@[simp] lemma zmod4ToQZ_one : zmod4ToQZ 1 = (((1 : ℝ) / 4 : ℝ) : QZ) := by
  change (((((1 : ZMod 4).val : ℤ) : ℝ) / 4 : ℝ) : QZ) = _
  rw [zmod4_val_one]
  norm_num

@[simp] lemma zmod4ToQZ_two : zmod4ToQZ 2 = (((1 : ℝ) / 2 : ℝ) : QZ) := by
  change (((((2 : ZMod 4).val : ℤ) : ℝ) / 4 : ℝ) : QZ) = _
  rw [zmod4_val_two]
  norm_num

@[simp] lemma zmod4ToQZ_three : zmod4ToQZ 3 = (((3 : ℝ) / 4 : ℝ) : QZ) := by
  change (((((3 : ZMod 4).val : ℤ) : ℝ) / 4 : ℝ) : QZ) = _
  rw [zmod4_val_three]
  norm_num

lemma zmod4ToQZ_eq_zero_iff (k : ZMod 4) : zmod4ToQZ k = 0 ↔ k = 0 := by
  rcases zmod4_eq_zero_or_one_or_two_or_three k with rfl | rfl | rfl | rfl
  · simp
  · rw [zmod4ToQZ_one]
    constructor
    · intro h
      have h' : (((1 : ℝ) / 4 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h
      rw [QZ.coe_eq_iff] at h'
      obtain ⟨m, hm⟩ := h'
      have hm' : (m : ℝ) = 1 / 4 := by simpa using hm
      have h2 : ((4 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
      have h2' : 4 * m = 1 := by exact_mod_cast h2
      omega
    · intro h; exact absurd h (by decide)
  · rw [zmod4ToQZ_two]
    constructor
    · intro h
      have h' : (((1 : ℝ) / 2 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h
      rw [QZ.coe_eq_iff] at h'
      obtain ⟨m, hm⟩ := h'
      have hm' : (m : ℝ) = 1 / 2 := by simpa using hm
      have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
      have h2' : 2 * m = 1 := by exact_mod_cast h2
      omega
    · intro h; exact absurd h (by decide)
  · rw [zmod4ToQZ_three]
    constructor
    · intro h
      have h' : (((3 : ℝ) / 4 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h
      rw [QZ.coe_eq_iff] at h'
      obtain ⟨m, hm⟩ := h'
      have hm' : (m : ℝ) = 3 / 4 := by simpa using hm
      have h2 : ((4 * m : ℤ) : ℝ) = 3 := by push_cast; linarith
      have h2' : 4 * m = 3 := by exact_mod_cast h2
      omega
    · intro h; exact absurd h (by decide)

lemma zmod4ToQZ_inj {a b : ZMod 4} (h : zmod4ToQZ a = zmod4ToQZ b) : a = b := by
  have hsub : zmod4ToQZ (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((zmod4ToQZ_eq_zero_iff (a - b)).mp hsub)

lemma zmod4ToQZ_two_mul_val (b : ZMod 2) :
    zmod4ToQZ ((2 : ZMod 4) * ((b.val : ℕ) : ZMod 4)) = zmod2ToQZ b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [zmod4ToQZ_two, zmod2ToQZ_one]

/-! ## The character `Ipow` on `Z/4` -/

noncomputable def Ipow (a : ZMod 4) : ℂ := Complex.I ^ a.val

@[simp] lemma Ipow_zero : Ipow 0 = 1 := by simp [Ipow]
@[simp] lemma Ipow_one : Ipow 1 = Complex.I := by simp [Ipow]
@[simp] lemma Ipow_two : Ipow 2 = -1 := by simp [Ipow, Complex.I_sq]
@[simp] lemma Ipow_three : Ipow 3 = -Complex.I := by simp [Ipow, Complex.I_pow_three]

lemma cexp_quarter : cexp ((((1 : ℝ) / 4 : ℝ) : QZ)) = Complex.I := by
  unfold cexp
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : 2 * Real.pi / (1 : ℝ) * (1 / 4 : ℝ) = (Real.pi / 2 : ℝ) := by ring
  rw [h]
  have h2 : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) := by push_cast; ring
  rw [h2, Complex.exp_pi_div_two_mul_I]

lemma zmod4ToQZ_eq_nsmul (k : ZMod 4) :
    zmod4ToQZ k = k.val • ((((1 : ℝ) / 4 : ℝ) : QZ)) := by
  change ((((k.val : ℤ) : ℝ) / 4 : ℝ) : QZ) = _
  rw [← AddCircle.coe_nsmul (p := (1 : ℝ)) (n := k.val) (x := (1 / 4 : ℝ))]
  congr 1
  simp [nsmul_eq_mul]
  push_cast
  ring

lemma cexp_zmod4ToQZ (k : ZMod 4) : cexp (zmod4ToQZ k) = Ipow k := by
  rw [zmod4ToQZ_eq_nsmul, cexp_nsmul, cexp_quarter]
  rfl

lemma Ipow_add (a b : ZMod 4) : Ipow (a + b) = Ipow a * Ipow b := by
  calc Ipow (a + b) = cexp (zmod4ToQZ (a + b)) := (cexp_zmod4ToQZ (a + b)).symm
    _ = cexp (zmod4ToQZ a + zmod4ToQZ b) := by rw [map_add]
    _ = cexp (zmod4ToQZ a) * cexp (zmod4ToQZ b) := cexp_add _ _
    _ = Ipow a * Ipow b := by rw [cexp_zmod4ToQZ, cexp_zmod4ToQZ]

lemma Ipow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    Ipow (∑ i ∈ s, f i) = ∏ i ∈ s, Ipow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Ipow_add, ih]

/-! ## From Brown forms to `ℝ/ℤ`-valued quadratic forms -/

/-- The exponent-2 finite metric group attached to a Brown form: `q(x) = Q(x)/4`. -/
noncomputable def qOfQ {V : Type*} [AddCommGroup V] (F : BrownForm V) : V → QZ :=
  fun x => zmod4ToQZ (F.Q x)

lemma polar_qOfQ {V : Type*} [AddCommGroup V] (F : BrownForm V) (x y : V) :
    polar (qOfQ F) x y = zmod2ToQZ (F.B x y) := by
  unfold polar qOfQ
  rw [← map_sub, ← map_sub]
  have hsub : F.Q (x + y) - F.Q x - F.Q y = (2 : ZMod 4) * ((F.B x y).val : ℕ) := by
    rw [F.quad_add]
    abel
  rw [hsub, zmod4ToQZ_two_mul_val]

lemma isQuadraticForm_qOfQ {V : Type*} [AddCommGroup V] (F : BrownForm V) :
    IsQuadraticForm (qOfQ F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [qOfQ, F.map_zero]
  · intro x
    rw [F.neg_eq_self x]
  · intro x y z
    rw [polar_qOfQ, polar_qOfQ, polar_qOfQ, F.add_left, map_add]
  · intro x y z
    rw [polar_qOfQ, polar_qOfQ, polar_qOfQ, F.add_right, map_add]

lemma isFiniteMetricGroup_qOfQ {V : Type*} [AddCommGroup V] (F : BrownForm V)
    (hnd : F.Nondegenerate) : IsFiniteMetricGroup (qOfQ F) := by
  refine ⟨isQuadraticForm_qOfQ F, ?_⟩
  intro x hx
  apply hnd x
  intro y
  have h := hx y
  rw [polar_qOfQ] at h
  exact (zmod2ToQZ_eq_zero_iff (F.B x y)).mp h

/-! ## The Brown invariant via the Gauss sum -/

/-- The unnormalised Brown Gauss sum `∑_x i^{Q(x)}`. -/
noncomputable def brownSum {V : Type*} [AddCommGroup V] [Fintype V] (F : BrownForm V) : ℂ :=
  ∑ x : V, Ipow (F.Q x)

lemma brownSum_eq_gaussSum_qOfQ {V : Type*} [AddCommGroup V] [Fintype V] (F : BrownForm V) :
    gaussSum (qOfQ F) = brownSum F := by
  simp [gaussSum, brownSum, qOfQ, cexp_zmod4ToQZ]

lemma sum_zmod_two (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h0 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  have huniv : (Finset.univ : Finset (ZMod 2)) = insert 0 {1} := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_singleton]

lemma brownSum_equiv_prod {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W] [Fintype U]
    (F : BrownForm V) (G : BrownForm W) (f : U → ZMod 4) (e : V ≃ W × U)
    (hQ : ∀ x, F.Q x = G.Q (e x).1 + f (e x).2) :
    brownSum F = brownSum G * (∑ u : U, Ipow (f u)) := by
  simp only [brownSum]
  calc ∑ x : V, Ipow (F.Q x)
      = ∑ x : V, Ipow (G.Q (e x).1 + f (e x).2) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hQ x]
    _ = ∑ x : V, Ipow (G.Q (e x).1) * Ipow (f (e x).2) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Ipow_add]
    _ = ∑ p : W × U, Ipow (G.Q p.1) * Ipow (f p.2) := by
          rw [Equiv.sum_comp e (fun p : W × U => Ipow (G.Q p.1) * Ipow (f p.2))]
    _ = (∑ w : W, Ipow (G.Q w)) * (∑ u : U, Ipow (f u)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ## The four rank ≤ 2 blocks and their Gauss sums -/

/-- The rank-1 block `Q(c) = a c`, `a ∈ {1,3}`, on `Z/2`. -/
noncomputable def unitForm (a : ZMod 4) (ha : a = 1 ∨ a = 3) : BrownForm (ZMod 2) where
  Q c := a * ((c.val : ℕ) : ZMod 4)
  B c d := c * d
  exp_two c := zmod2_add_self c
  map_zero := by simp
  add_left c d e := by ring
  add_right c d e := by ring
  quad_add c d := by
    rcases ha with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one d with rfl | rfl <;> decide

@[simp] lemma unitForm_Q_zero (a : ZMod 4) (ha : a = 1 ∨ a = 3) :
    (unitForm a ha).Q 0 = 0 := by
  change a * ((((0 : ZMod 2).val : ℕ) : ZMod 4)) = 0
  rw [show (0 : ZMod 2).val = 0 by decide]
  simp

@[simp] lemma unitForm_Q_one (a : ZMod 4) (ha : a = 1 ∨ a = 3) :
    (unitForm a ha).Q 1 = a := by
  change a * ((((1 : ZMod 2).val : ℕ) : ZMod 4)) = a
  rw [show (1 : ZMod 2).val = 1 by decide]
  simp

lemma sqrt2_sq_complex : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : ((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) = 2 := by
    rw [← sq]; exact h
  exact_mod_cast h2

lemma sqrt2_ne_zero_complex : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h0
  have := congrArg (fun z : ℂ => z * z) h0
  simp [sqrt2_sq_complex] at this

lemma zeta8_eq_one_add_I : zeta8 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [zeta8]
  have h : 2 * Real.pi * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [show ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 by push_cast; ring]
    linear_combination (1 / 2 : ℂ) * hsq
  field_simp
  linear_combination Complex.I * hhalf + hhalf

lemma sqrt2_mul_zeta8 : (Real.sqrt 2 : ℂ) * zeta8 = 1 + Complex.I := by
  rw [zeta8_eq_one_add_I]
  field_simp [sqrt2_ne_zero_complex]

lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  rw [zeta8_pow_eq_exp]
  have h : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, zeta8_sq, Complex.I_sq]

lemma star_zeta8 : star zeta8 = zeta8 ^ 7 := by
  have h1 : zeta8 * star zeta8 = 1 := by
    have hnorm : ‖zeta8‖ = 1 := by
      rw [zeta8]
      have h : 2 * Real.pi * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    have h := Complex.mul_conj zeta8
    rw [Complex.normSq_eq_norm_sq, hnorm] at h
    simpa using h
  have hzero : zeta8 ≠ 0 := by
    intro h0
    have := zeta8_pow_eight
    rw [h0] at this
    norm_num at this
  have hpow : zeta8 * zeta8 ^ 7 = 1 := by
    rw [mul_comm, ← pow_succ, show 7 + 1 = 8 by norm_num, zeta8_pow_eight]
  exact mul_left_cancel₀ hzero (h1.trans hpow.symm)

lemma one_sub_I_eq_sqrt2_mul_zeta8_seven :
    1 - Complex.I = (Real.sqrt 2 : ℂ) * zeta8 ^ 7 := by
  have hstar : star zeta8 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [zeta8_eq_one_add_I]
    rw [star_div₀]
    have hnum : star (1 + Complex.I) = 1 - Complex.I := by
      rw [star_add, star_one, Complex.star_def, Complex.conj_I]
      ring
    rw [hnum, Complex.star_def, Complex.conj_ofReal]
  rw [← star_zeta8, hstar]
  field_simp [sqrt2_ne_zero_complex]

lemma brownSum_unitForm_one (ha : (1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) :
    brownSum (unitForm 1 ha) = (Real.sqrt 2 : ℂ) * zeta8 := by
  have hsum : brownSum (unitForm 1 ha) = 1 + Complex.I := by
    rw [brownSum, sum_zmod_two, unitForm_Q_zero, unitForm_Q_one]
    simp [Ipow]
  rw [hsum, ← sqrt2_mul_zeta8]

lemma brownSum_unitForm_three (ha : (3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) :
    brownSum (unitForm 3 ha) = (Real.sqrt 2 : ℂ) * zeta8 ^ 7 := by
  have hsum : brownSum (unitForm 3 ha) = 1 - Complex.I := by
    rw [brownSum, sum_zmod_two, unitForm_Q_zero, unitForm_Q_one]
    simp [Ipow]
    ring
  rw [hsum, one_sub_I_eq_sqrt2_mul_zeta8_seven]

lemma brownSum_unitForm_phase (a : ZMod 4) (ha : a = 1 ∨ a = 3) :
    ∃ c : ZMod 8, brownSum (unitForm a ha) = (Real.sqrt 2 : ℂ) * zeta8 ^ c.val := by
  rcases ha with rfl | rfl
  · refine ⟨1, ?_⟩
    simpa using brownSum_unitForm_one _
  · refine ⟨7, ?_⟩
    simpa using brownSum_unitForm_three _

/-- The rank-2 even block `Q(a,b) = a q_1 + b q_2 + 2 a b`. -/
noncomputable def blockQ (q1 q2 : ZMod 4) (p : ZMod 2 × ZMod 2) : ZMod 4 :=
  ((p.1.val : ℕ) : ZMod 4) * q1 + ((p.2.val : ℕ) : ZMod 4) * q2
    + 2 * (((p.1 * p.2).val : ℕ) : ZMod 4)

lemma sum_zmod2_prod (f : ZMod 2 × ZMod 2 → ℂ) :
    ∑ p : ZMod 2 × ZMod 2, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod_two]
  ring

@[simp] lemma blockQ_zero_zero (q1 q2 : ZMod 4) : blockQ q1 q2 (0, 0) = 0 := by
  simp [blockQ]

@[simp] lemma blockQ_one_zero (q1 q2 : ZMod 4) : blockQ q1 q2 (1, 0) = q1 := by
  simp [blockQ]

@[simp] lemma blockQ_zero_one (q1 q2 : ZMod 4) : blockQ q1 q2 (0, 1) = q2 := by
  simp [blockQ]

@[simp] lemma blockQ_one_one (q1 q2 : ZMod 4) : blockQ q1 q2 (1, 1) = q1 + q2 + 2 := by
  simp [blockQ]

lemma blockSum_phase (q1 q2 : ZMod 4) (h1 : q1 = 0 ∨ q1 = 2) (h2 : q2 = 0 ∨ q2 = 2) :
    ∃ c : ZMod 8,
      (∑ p : ZMod 2 × ZMod 2, Ipow (blockQ q1 q2 p))
        = (Real.sqrt (Fintype.card (ZMod 2 × ZMod 2)) : ℂ) * zeta8 ^ c.val := by
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by
    simp [Fintype.card_prod, ZMod.card]
  have hsqrt4 : (Real.sqrt (Fintype.card (ZMod 2 × ZMod 2)) : ℂ) = 2 := by
    rw [hcard]
    have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast h4
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · refine ⟨0, ?_⟩
    have h00 : blockQ 0 0 (0, 0) = 0 := by decide
    have h01 : blockQ 0 0 (0, 1) = 0 := by decide
    have h10 : blockQ 0 0 (1, 0) = 0 := by decide
    have h11 : blockQ 0 0 (1, 1) = 2 := by decide
    rw [sum_zmod2_prod, h00, h01, h10, h11, hsqrt4]
    simp [Ipow]
    norm_num
  · refine ⟨0, ?_⟩
    have h00 : blockQ 0 2 (0, 0) = 0 := by decide
    have h01 : blockQ 0 2 (0, 1) = 2 := by decide
    have h10 : blockQ 0 2 (1, 0) = 0 := by decide
    have h11 : blockQ 0 2 (1, 1) = 0 := by decide
    rw [sum_zmod2_prod, h00, h01, h10, h11, hsqrt4]
    simp [Ipow]
    norm_num
  · refine ⟨0, ?_⟩
    have h00 : blockQ 2 0 (0, 0) = 0 := by decide
    have h01 : blockQ 2 0 (0, 1) = 0 := by decide
    have h10 : blockQ 2 0 (1, 0) = 2 := by decide
    have h11 : blockQ 2 0 (1, 1) = 0 := by decide
    rw [sum_zmod2_prod, h00, h01, h10, h11, hsqrt4]
    simp [Ipow]
    norm_num
  · refine ⟨4, ?_⟩
    have h00 : blockQ 2 2 (0, 0) = 0 := by decide
    have h01 : blockQ 2 2 (0, 1) = 2 := by decide
    have h10 : blockQ 2 2 (1, 0) = 2 := by decide
    have h11 : blockQ 2 2 (1, 1) = 2 := by decide
    rw [sum_zmod2_prod, h00, h01, h10, h11, hsqrt4]
    simp [Ipow, zeta8_pow_four]
    norm_num

lemma sqrt_card_mul (a b : ℕ) :
    (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ)
      = (Real.sqrt (a : ℝ) : ℂ) * (Real.sqrt (b : ℝ) : ℂ) := by
  rw [Nat.cast_mul, ← Complex.ofReal_mul, Real.sqrt_mul (Nat.cast_nonneg a)]

lemma zeta8_pow_zmod_add (a b : ZMod 8) :
    zeta8 ^ (a + b).val = zeta8 ^ a.val * zeta8 ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  exact (zeta8_pow_mod (a.val + b.val)).symm

/-! ## Splitting lemmas -/

lemma BrownForm.B_smul2_right {V : Type*} [AddCommGroup V] (F : BrownForm V)
    (x : V) (c : ZMod 2) (y : V) : F.B x (smul2 c y) = c * F.B x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [smul2, F.B_zero_right]

lemma BrownForm.B_smul2_left {V : Type*} [AddCommGroup V] (F : BrownForm V)
    (c : ZMod 2) (x y : V) : F.B (smul2 c x) y = c * F.B x y := by
  calc F.B (smul2 c x) y = F.B y (smul2 c x) := F.B_symm _ _
    _ = c * F.B y x := F.B_smul2_right y c x
    _ = c * F.B x y := by rw [F.B_symm y x]

lemma BrownForm.Q_smul2 {V : Type*} [AddCommGroup V] (F : BrownForm V)
    (c : ZMod 2) (x : V) :
    F.Q (smul2 c x) = ((c.val : ℕ) : ZMod 4) * F.Q x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [smul2, F.map_zero]

lemma BrownForm.B_self_eq_one_of_Q_odd {V : Type*} [AddCommGroup V] (F : BrownForm V) {x : V}
    (hx : F.Q x = 1 ∨ F.Q x = 3) : F.B x x = 1 := by
  have h := F.quad_add x x
  rw [F.exp_two x, F.map_zero] at h
  rcases hx with hx | hx <;> rw [hx] at h
  · rcases zmod2_eq_zero_or_one (F.B x x) with hb | hb
    · exfalso; rw [hb] at h; exact absurd h (by decide)
    · exact hb
  · rcases zmod2_eq_zero_or_one (F.B x x) with hb | hb
    · exfalso; rw [hb] at h; exact absurd h (by decide)
    · exact hb

lemma BrownForm.B_self_eq_zero_of_Q_even {V : Type*} [AddCommGroup V] (F : BrownForm V) {x : V}
    (hx : F.Q x = 0 ∨ F.Q x = 2) : F.B x x = 0 := by
  have h := F.red42_Q_eq_B_self x
  rcases hx with hx | hx <;> rw [hx] at h <;> simpa using h.symm

/-- Splitting off a rank-1 summand at an element with odd `Q`-value. -/
noncomputable def splitOddEquiv {V : Type*} [AddCommGroup V] (F : BrownForm V) (x : V)
    (hBxx : F.B x x = 1) : V ≃ (F.kerB x) × ZMod 2 where
  toFun y :=
    (⟨y + smul2 (F.B x y) x, by
      show F.B x (y + smul2 (F.B x y) x) = 0
      rw [F.add_right, F.B_smul2_right, hBxx, mul_one]
      exact zmod2_add_self (F.B x y)⟩, F.B x y)
  invFun p := p.1.1 + smul2 p.2 x
  left_inv y := by
    show (y + smul2 (F.B x y) x) + smul2 (F.B x y) x = y
    rw [add_assoc, smul2_add_self F.exp_two, add_zero]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      show (p.1.1 + smul2 p.2 x)
          + smul2 (F.B x (p.1.1 + smul2 p.2 x)) x = p.1.1
      have hval : F.B x (p.1.1 + smul2 p.2 x) = p.2 := by
        rw [F.add_right, p.1.2, zero_add, F.B_smul2_right, hBxx, mul_one]
      rw [hval]
      rw [add_assoc, smul2_add_self F.exp_two, add_zero]
    · show F.B x (p.1.1 + smul2 p.2 x) = p.2
      rw [F.add_right, p.1.2, zero_add, F.B_smul2_right, hBxx, mul_one]

lemma BrownForm.Q_split_odd {V : Type*} [AddCommGroup V] (F : BrownForm V) (x : V)
    (hBxx : F.B x x = 1) (y : V) :
    F.Q y = F.Q (y + smul2 (F.B x y) x)
      + F.Q x * (((F.B x y).val : ℕ) : ZMod 4) := by
  set c := F.B x y
  set A := smul2 c x
  have hy : y = (y + A) + A := by
    have hA : A + A = 0 := smul2_add_self F.exp_two c x
    calc y = y + 0 := by simp
      _ = y + (A + A) := by rw [hA]
      _ = (y + A) + A := by abel
  have hw : F.B x (y + A) = 0 := by
    dsimp only [A]
    rw [F.add_right, F.B_smul2_right, hBxx, mul_one]
    exact zmod2_add_self c
  have horth : F.B (y + A) A = 0 := by
    dsimp only [A]
    rw [F.B_smul2_right]
    have hxw : F.B (y + A) x = 0 := by rw [F.B_symm]; exact hw
    rw [hxw, mul_zero]
  calc F.Q y = F.Q ((y + A) + A) := congrArg F.Q hy
    _ = F.Q (y + A) + F.Q A
          + 2 * (((F.B (y + A) A).val : ℕ) : ZMod 4) := F.quad_add (y + A) A
    _ = F.Q (y + A) + F.Q x * (((F.B x y).val : ℕ) : ZMod 4) := by
          rw [horth, F.Q_smul2]
          simp only [show ((0 : ZMod 2).val : ℕ) = 0 by decide, Nat.cast_zero, mul_zero,
            add_zero]
          change F.Q (y + A) + ((c.val : ℕ) : ZMod 4) * F.Q x
            = F.Q (y + A) + F.Q x * ((c.val : ℕ) : ZMod 4)
          ring

lemma BrownForm.Q_split_even {V : Type*} [AddCommGroup V] (F : BrownForm V) (e f : V)
    (hBe : F.B e e = 0) (hBf : F.B f f = 0) (hBef : F.B e f = 1) (y : V) :
    F.Q y = F.Q (y + smul2 (F.B f y) e + smul2 (F.B e y) f)
      + blockQ (F.Q e) (F.Q f) (F.B f y, F.B e y) := by
  set a := F.B f y
  set b := F.B e y
  set A := smul2 a e
  set B := smul2 b f
  have hy : y = (y + A + B) + (A + B) := by
    have hA : A + A = 0 := smul2_add_self F.exp_two a e
    have hB : B + B = 0 := smul2_add_self F.exp_two b f
    calc y = y + 0 + 0 := by simp
      _ = y + (A + A) + (B + B) := by rw [hA, hB]
      _ = (y + A + B) + (A + B) := by abel
  have hw_e : F.B e (y + A + B) = 0 := by
    dsimp only [A, B]
    rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right, hBe, hBef]
    simp only [mul_zero, mul_one, add_zero]
    change b + b = 0
    exact zmod2_add_self b
  have hw_f : F.B f (y + A + B) = 0 := by
    dsimp only [A, B]
    rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
    rw [F.B_symm f e, hBef, hBf]
    simp only [mul_zero, mul_one, add_zero]
    change a + a = 0
    exact zmod2_add_self a
  have horth : F.B (y + A + B) (A + B) = 0 := by
    rw [F.add_right]
    have h1 : F.B (y + A + B) A = 0 := by
      dsimp only [A]
      rw [F.B_smul2_right]
      have hxe : F.B (y + A + B) e = 0 := by rw [F.B_symm]; exact hw_e
      rw [hxe, mul_zero]
    have h2 : F.B (y + A + B) B = 0 := by
      dsimp only [B]
      rw [F.B_smul2_right]
      have hxf : F.B (y + A + B) f = 0 := by rw [F.B_symm]; exact hw_f
      rw [hxf, mul_zero]
    rw [h1, h2, add_zero]
  have hQAB : F.Q (A + B) = blockQ (F.Q e) (F.Q f) (a, b) := by
    dsimp only [A, B]
    rw [F.quad_add, F.Q_smul2, F.Q_smul2]
    have hBAB : F.B (smul2 a e) (smul2 b f) = a * b := by
      rw [F.B_smul2_left, F.B_smul2_right, hBef, mul_one]
    rw [hBAB]
    simp [blockQ]
  calc F.Q y = F.Q ((y + A + B) + (A + B)) := congrArg F.Q hy
    _ = F.Q (y + A + B) + F.Q (A + B)
          + 2 * (((F.B (y + A + B) (A + B)).val : ℕ) : ZMod 4) :=
          F.quad_add (y + A + B) (A + B)
    _ = F.Q (y + A + B) + blockQ (F.Q e) (F.Q f) (a, b) := by
          rw [horth, hQAB]
          simp only [show ((0 : ZMod 2).val : ℕ) = 0 by decide, Nat.cast_zero, mul_zero,
            add_zero]

lemma BrownForm.nondegenerate_restrict {V : Type*} [AddCommGroup V] (F : BrownForm V)
    (hnd : F.Nondegenerate) (x : V) (hBxx : F.B x x = 1) :
    (F.restrict x).Nondegenerate := by
  intro w hw
  apply Subtype.ext
  apply hnd
  intro y
  set c := F.B x y
  let y' : F.kerB x := ⟨y + smul2 c x, by
      show F.B x (y + smul2 c x) = 0
      rw [F.add_right, F.B_smul2_right, hBxx, mul_one]
      exact zmod2_add_self c⟩
  have hy : y = y'.1 + smul2 c x := by
    show y = (y + smul2 c x) + smul2 c x
    rw [add_assoc, smul2_add_self F.exp_two, add_zero]
  have hwy : F.B w.1 y'.1 = 0 := hw y'
  have hwx : F.B w.1 x = 0 := by
    rw [F.B_symm]; exact w.2
  calc F.B w.1 y = F.B w.1 (y'.1 + smul2 c x) := by rw [← hy]
    _ = F.B w.1 y'.1 + F.B w.1 (smul2 c x) := F.add_right _ _ _
    _ = 0 + c * F.B w.1 x := by rw [hwy, F.B_smul2_right]
    _ = 0 := by rw [hwx, mul_zero, add_zero]

lemma BrownForm.nondegenerate_restrict2 {V : Type*} [AddCommGroup V] (F : BrownForm V)
    (hnd : F.Nondegenerate) (e f : V)
    (hBe : F.B e e = 0) (hBf : F.B f f = 0) (hBef : F.B e f = 1) :
    (F.restrict2 e f).Nondegenerate := by
  intro w hw
  apply Subtype.ext
  apply hnd
  intro y
  set a := F.B f y
  set b := F.B e y
  let y' : F.orth2 e f := ⟨y + smul2 a e + smul2 b f, by
      constructor
      · show F.B e (y + smul2 a e + smul2 b f) = 0
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right, hBe, hBef]
        simp only [mul_zero, mul_one, add_zero]
        change b + b = 0
        exact zmod2_add_self b
      · show F.B f (y + smul2 a e + smul2 b f) = 0
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
        rw [F.B_symm f e, hBef, hBf]
        simp only [mul_zero, mul_one, add_zero]
        change a + a = 0
        exact zmod2_add_self a⟩
  have hy : y = y'.1 + (smul2 a e + smul2 b f) := by
    show y = (y + smul2 a e + smul2 b f) + (smul2 a e + smul2 b f)
    have hA : smul2 a e + smul2 a e = 0 := smul2_add_self F.exp_two a e
    have hB : smul2 b f + smul2 b f = 0 := smul2_add_self F.exp_two b f
    calc y = y + 0 + 0 := by simp
      _ = y + (smul2 a e + smul2 a e) + (smul2 b f + smul2 b f) := by rw [hA, hB]
      _ = (y + smul2 a e + smul2 b f) + (smul2 a e + smul2 b f) := by abel
  have hwy : F.B w.1 y'.1 = 0 := hw y'
  have hwe : F.B w.1 e = 0 := by rw [F.B_symm]; exact w.2.1
  have hwf : F.B w.1 f = 0 := by rw [F.B_symm]; exact w.2.2
  calc F.B w.1 y = F.B w.1 (y'.1 + (smul2 a e + smul2 b f)) := by rw [← hy]
    _ = F.B w.1 y'.1 + F.B w.1 (smul2 a e + smul2 b f) := F.add_right _ _ _
    _ = 0 + (F.B w.1 (smul2 a e) + F.B w.1 (smul2 b f)) := by
          rw [hwy, F.add_right]
    _ = 0 := by
          rw [F.B_smul2_right, F.B_smul2_right, hwe, hwf]
          simp

noncomputable def splitEvenEquiv {V : Type*} [AddCommGroup V] (F : BrownForm V) (e f : V)
    (hBe : F.B e e = 0) (hBf : F.B f f = 0) (hBef : F.B e f = 1) :
    V ≃ (ZMod 2 × ZMod 2) × (F.orth2 e f) where
  toFun y :=
    let a := F.B f y
    let b := F.B e y
    ((a, b), ⟨y + smul2 a e + smul2 b f, by
      constructor
      · show F.B e (y + smul2 a e + smul2 b f) = 0
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right, hBe, hBef]
        simp only [mul_zero, mul_one, add_zero]
        exact zmod2_add_self b
      · show F.B f (y + smul2 a e + smul2 b f) = 0
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
        rw [F.B_symm f e, hBef, hBf]
        simp only [mul_zero, mul_one, add_zero]
        exact zmod2_add_self a⟩)
  invFun p := p.2.1 + smul2 p.1.1 e + smul2 p.1.2 f
  left_inv y := by
    show (y + smul2 (F.B f y) e + smul2 (F.B e y) f)
        + smul2 (F.B f y) e + smul2 (F.B e y) f = y
    have hA : smul2 (F.B f y) e + smul2 (F.B f y) e = 0 :=
      smul2_add_self F.exp_two _ _
    have hB : smul2 (F.B e y) f + smul2 (F.B e y) f = 0 :=
      smul2_add_self F.exp_two _ _
    calc (y + smul2 (F.B f y) e + smul2 (F.B e y) f)
          + smul2 (F.B f y) e + smul2 (F.B e y) f
        = y + (smul2 (F.B f y) e + smul2 (F.B f y) e)
            + (smul2 (F.B e y) f + smul2 (F.B e y) f) := by abel
      _ = y + 0 + 0 := by rw [hA, hB]
      _ = y := by simp
  right_inv p := by
    obtain ⟨⟨a, b⟩, w⟩ := p
    apply Prod.ext
    · apply Prod.ext
      · -- first coordinate
        show F.B f (w.1 + smul2 a e + smul2 b f) = a
        have hwf : F.B f w.1 = 0 := w.2.2
        have hwe : F.B e w.1 = 0 := w.2.1
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
        rw [F.B_symm f e, hBef, hwf, hBf]
        simp
      · -- second coordinate
        show F.B e (w.1 + smul2 a e + smul2 b f) = b
        have hwf : F.B f w.1 = 0 := w.2.2
        have hwe : F.B e w.1 = 0 := w.2.1
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
        rw [hwe, hBe, hBef]
        simp
    · apply Subtype.ext
      -- second component of pair
      show (w.1 + smul2 a e + smul2 b f)
          + smul2 (F.B f (w.1 + smul2 a e + smul2 b f)) e
          + smul2 (F.B e (w.1 + smul2 a e + smul2 b f)) f = w.1
      have hwf : F.B f w.1 = 0 := w.2.2
      have hwe : F.B e w.1 = 0 := w.2.1
      have h1 : F.B f (w.1 + smul2 a e + smul2 b f) = a := by
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
        rw [F.B_symm f e, hBef, hwf, hBf]
        simp
      have h2 : F.B e (w.1 + smul2 a e + smul2 b f) = b := by
        rw [F.add_right, F.add_right, F.B_smul2_right, F.B_smul2_right]
        rw [hwe, hBe, hBef]
        simp
      rw [h1, h2]
      have hA : smul2 a e + smul2 a e = 0 := smul2_add_self F.exp_two _ _
      have hB : smul2 b f + smul2 b f = 0 := smul2_add_self F.exp_two _ _
      calc (w.1 + smul2 a e + smul2 b f) + smul2 a e + smul2 b f
          = w.1 + (smul2 a e + smul2 a e) + (smul2 b f + smul2 b f) := by abel
        _ = w.1 + 0 + 0 := by rw [hA, hB]
        _ = w.1 := by simp

/-! ## The Gauss-sum phase for every nonsingular Brown form -/

universe u

theorem brownSum_phase {V : Type u} [AddCommGroup V] [Fintype V] (F : BrownForm V)
    (hnd : F.Nondegenerate) :
    ∃ β : ZMod 8, brownSum F = (Real.sqrt (Fintype.card V) : ℂ) * zeta8 ^ β.val := by
  classical
  let P : ℕ → Prop := fun N => ∀ (W : Type u) [AddCommGroup W] [Fintype W] (G : BrownForm W),
      Fintype.card W = N → G.Nondegenerate →
        ∃ β : ZMod 8, brownSum G = (Real.sqrt (Fintype.card W) : ℂ) * zeta8 ^ β.val
  have hP : ∀ N, P N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro W _ _ G hcard hG
      by_cases hN : N ≤ 1
      · refine ⟨0, ?_⟩
        have hpos0 : 0 < Fintype.card W := Fintype.card_pos
        have hcard1 : Fintype.card W = 1 := by omega
        have hle1 : Fintype.card W ≤ 1 := by omega
        haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hle1
        have hsum : brownSum G = 1 := by
          have huniv : (Finset.univ : Finset W) = {0} := by
            ext x
            simp [Subsingleton.elim x 0]
          rw [brownSum, huniv, Finset.sum_singleton]
          simp [G.map_zero]
        rw [hsum, hcard1]
        simp
      · have hN2 : 2 ≤ N := by omega
        have hne : ∃ x : W, x ≠ 0 := by
          by_contra h
          push_neg at h
          haveI : Subsingleton W := ⟨fun a b => by rw [h a, h b]⟩
          have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
          omega
        by_cases hodd : ∃ x : W, G.Q x = 1 ∨ G.Q x = 3
        · rcases hodd with ⟨x, hx⟩
          have hBxx : G.B x x = 1 := G.B_self_eq_one_of_Q_odd hx
          let W1 := G.kerB x
          let G1 := G.restrict x
          have hG1 : G1.Nondegenerate := G.nondegenerate_restrict hG x hBxx
          let e := splitOddEquiv G x hBxx
          have hcard_eq : Fintype.card W = Fintype.card W1 * 2 := by
            rw [Fintype.card_congr e]
            simp only [W1, Fintype.card_prod, ZMod.card]
          have hcardW1 : Fintype.card W1 < N := by
            have hpos : 0 < Fintype.card W1 := Fintype.card_pos
            omega
          obtain ⟨β, hβ⟩ := ih (Fintype.card W1) hcardW1 W1 G1 rfl hG1
          obtain ⟨c, hc⟩ := brownSum_unitForm_phase (G.Q x) hx
          have hQrel : ∀ y : W,
              G.Q y = G1.Q (e y).1 + (unitForm (G.Q x) hx).Q (e y).2 := by
            intro y
            have h := G.Q_split_odd x hBxx y
            simpa [e, splitOddEquiv, G1, BrownForm.restrict, unitForm, mul_comm] using h
          have hGsum : brownSum G = brownSum G1 * brownSum (unitForm (G.Q x) hx) := by
            have h := brownSum_equiv_prod (F := G) (G := G1)
              (f := fun c => (unitForm (G.Q x) hx).Q c) (e := e) hQrel
            simpa [brownSum] using h
          refine ⟨β + c, ?_⟩
          have hsqrt : (Real.sqrt (Fintype.card W) : ℂ)
              = (Real.sqrt (Fintype.card W1) : ℂ) * (Real.sqrt 2 : ℂ) := by
            rw [hcard_eq]
            exact sqrt_card_mul (Fintype.card W1) 2
          rw [hGsum, hβ, hc, hsqrt, zeta8_pow_zmod_add]
          ring
        · push_neg at hodd
          have heven : ∀ x : W, G.Q x = 0 ∨ G.Q x = 2 := by
            intro x
            have h := hodd x
            rcases zmod4_eq_zero_or_one_or_two_or_three (G.Q x) with hq | hq | hq | hq
            · left; exact hq
            · exact absurd hq h.1
            · right; exact hq
            · exact absurd hq h.2
          rcases hne with ⟨x0, hx0⟩
          have hBe : G.B x0 x0 = 0 := G.B_self_eq_zero_of_Q_even (heven x0)
          have hex : ∃ y : W, G.B x0 y ≠ 0 := by
            by_contra h
            push_neg at h
            exact hx0 (hG x0 h)
          rcases hex with ⟨f, hf⟩
          have hBef : G.B x0 f = 1 := by
            rcases zmod2_eq_zero_or_one (G.B x0 f) with h0 | h1
            · exact absurd h0 hf
            · exact h1
          have hBf : G.B f f = 0 := G.B_self_eq_zero_of_Q_even (heven f)
          let W2 := G.orth2 x0 f
          let G2 := G.restrict2 x0 f
          have hG2 : G2.Nondegenerate := G.nondegenerate_restrict2 hG x0 f hBe hBf hBef
          let e := splitEvenEquiv G x0 f hBe hBf hBef
          let e' : W ≃ W2 × (ZMod 2 × ZMod 2) :=
            { toFun := fun y => ((e y).2, (e y).1)
              invFun := fun p => e.symm (p.2, p.1)
              left_inv := fun y => by simp
              right_inv := fun p => by simp }
          have hcard_eq : Fintype.card W = Fintype.card W2 * 4 := by
            rw [Fintype.card_congr e]
            simp only [W2, Fintype.card_prod, ZMod.card]
            ring
          have hcardW2 : Fintype.card W2 < N := by
            have hpos : 0 < Fintype.card W2 := Fintype.card_pos
            omega
          obtain ⟨β, hβ⟩ := ih (Fintype.card W2) hcardW2 W2 G2 rfl hG2
          obtain ⟨c, hc⟩ := blockSum_phase (G.Q x0) (G.Q f) (heven x0) (heven f)
          have hQrel : ∀ y : W,
              G.Q y = G2.Q (e' y).1 + blockQ (G.Q x0) (G.Q f) (e' y).2 := by
            intro y
            have h := G.Q_split_even x0 f hBe hBf hBef y
            simpa [e', e, splitEvenEquiv, G2, BrownForm.restrict2] using h
          have hGsum : brownSum G
              = brownSum G2 * (∑ u : ZMod 2 × ZMod 2, Ipow (blockQ (G.Q x0) (G.Q f) u)) := by
            exact brownSum_equiv_prod (F := G) (G := G2)
              (f := blockQ (G.Q x0) (G.Q f)) e' hQrel
          refine ⟨β + c, ?_⟩
          have hsqrt : (Real.sqrt (Fintype.card W) : ℂ)
              = (Real.sqrt (Fintype.card W2) : ℂ)
                  * (Real.sqrt (Fintype.card (ZMod 2 × ZMod 2)) : ℂ) := by
            rw [hcard_eq]
            have hcard4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by
              simp [Fintype.card_prod, ZMod.card]
            rw [hcard4]
            exact sqrt_card_mul (Fintype.card W2) 4
          rw [hGsum, hβ, hc, hsqrt, zeta8_pow_zmod_add]
          ring
  exact hP (Fintype.card V) V F rfl hnd

/-- The Brown invariant `β ∈ Z/8` of a nonsingular Brown form. -/
noncomputable def brownInvariant {V : Type*} [AddCommGroup V] [Fintype V] (F : BrownForm V)
    (hnd : F.Nondegenerate) : ZMod 8 :=
  Classical.choose (brownSum_phase F hnd)

lemma brownSum_eq_sqrt_mul_zeta8_brownInvariant {V : Type*} [AddCommGroup V] [Fintype V]
    (F : BrownForm V) (hnd : F.Nondegenerate) :
    brownSum F = (Real.sqrt (Fintype.card V) : ℂ) * zeta8 ^ (brownInvariant F hnd).val :=
  Classical.choose_spec (brownSum_phase F hnd)

lemma hasPhase_qOfQ {V : Type*} [AddCommGroup V] [Fintype V] (F : BrownForm V)
    (hnd : F.Nondegenerate) :
    HasPhase (qOfQ F) (brownInvariant F hnd) := by
  unfold HasPhase tau
  rw [brownSum_eq_gaussSum_qOfQ F, brownSum_eq_sqrt_mul_zeta8_brownInvariant F hnd]
  have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsqrtR : Real.sqrt (Fintype.card V) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsqrt : (Real.sqrt (Fintype.card V) : ℂ) ≠ 0 := by
    intro h0
    have h0' : Real.sqrt (Fintype.card V) = 0 := by exact_mod_cast h0
    exact hsqrtR h0'
  field_simp [hsqrt]

lemma brownInvariant_eq_of_hasPhase {V : Type*} [AddCommGroup V] [Fintype V]
    (F : BrownForm V) (hnd : F.Nondegenerate) {c : ZMod 8}
    (hc : HasPhase (qOfQ F) c) : c = brownInvariant F hnd :=
  hasPhase_unique (isFiniteMetricGroup_qOfQ F hnd) hc (hasPhase_qOfQ F hnd)

/-! ## The diagonal forms and the surjectivity of the Brown invariant -/

/-- The `0/1` section `Z/2 → Z/4`. -/
def liftZ2 (v : ZMod 2) : ZMod 4 := ((v.val : ℕ) : ZMod 4)

@[simp] lemma liftZ2_zero : liftZ2 0 = 0 := by decide
@[simp] lemma liftZ2_one : liftZ2 1 = 1 := by decide

lemma liftZ2_add (a b : ZMod 2) :
    liftZ2 (a + b) = liftZ2 a + liftZ2 b + 2 * liftZ2 (a * b) :=
  zmod2_val_add_val a b

lemma two_mul_val_sum_zmod2 {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (2 : ZMod 4) * (((∑ i ∈ s, f i).val : ℕ) : ZMod 4)
      = ∑ i ∈ s, (2 : ZMod 4) * ((f i).val : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, zmod2_two_mul_val_add, ih]

/-- The diagonal form `∑_i x_i` on `(Z/2)^n` (matrix `H = 1`). -/
noncomputable def diagForm (n : ℕ) : BrownForm (Fin n → ZMod 2) where
  Q v := ∑ i : Fin n, liftZ2 (v i)
  B v w := ∑ i : Fin n, v i * w i
  exp_two v := by
    ext i
    exact zmod2_add_self (v i)
  map_zero := by
    simp [liftZ2]
  add_left v w z := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  add_right v w z := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  quad_add v w := by
    simp only [Pi.add_apply]
    calc ∑ i : Fin n, liftZ2 (v i + w i)
        = ∑ i : Fin n, (liftZ2 (v i) + liftZ2 (w i) + 2 * liftZ2 (v i * w i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [liftZ2_add]
      _ = (∑ i : Fin n, liftZ2 (v i)) + (∑ i : Fin n, liftZ2 (w i))
            + ∑ i : Fin n, (2 * liftZ2 (v i * w i)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i : Fin n, liftZ2 (v i)) + (∑ i : Fin n, liftZ2 (w i))
            + 2 * (((∑ i : Fin n, v i * w i).val : ℕ) : ZMod 4) := by
            rw [two_mul_val_sum_zmod2]
            simp [liftZ2]

lemma diagForm_nondegenerate (n : ℕ) : (diagForm n).Nondegenerate := by
  intro v hv
  funext j
  have h := hv (Pi.single j (1 : ZMod 2))
  simp only [diagForm] at h
  simpa [Pi.single_apply] using h

lemma sqrt_two_pow : ∀ n : ℕ,
    ((Real.sqrt 2 : ℂ) ^ n) = (Real.sqrt (((2 : ℕ) ^ n : ℕ) : ℝ) : ℂ)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, sqrt_two_pow n, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (((2 : ℕ) ^ n : ℕ) : ℝ))]
      congr 2
      push_cast
      rw [pow_succ]

lemma brownSum_diagForm (n : ℕ) :
    brownSum (diagForm n) = (Real.sqrt (((2 : ℕ) ^ n : ℕ) : ℝ) : ℂ) * zeta8 ^ ((n : ZMod 8).val) := by
  have h1 : brownSum (diagForm n)
      = ∑ v : Fin n → ZMod 2, ∏ i : Fin n, Ipow (liftZ2 (v i)) := by
    simp only [brownSum, diagForm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Ipow_sum]
  have hsum : brownSum (diagForm n) = (1 + Complex.I) ^ n := by
    calc brownSum (diagForm n)
        = ∑ v : Fin n → ZMod 2, ∏ i : Fin n, Ipow (liftZ2 (v i)) := h1
      _ = ∏ i : Fin n, ∑ c : ZMod 2, Ipow (liftZ2 c) := by
            rw [← Fintype.prod_sum (fun (i : Fin n) (c : ZMod 2) => Ipow (liftZ2 c))]
      _ = (∑ c : ZMod 2, Ipow (liftZ2 c)) ^ n := by simp
      _ = (1 + Complex.I) ^ n := by
            congr 1
            rw [sum_zmod_two]
            simp [liftZ2, Ipow]
  rw [hsum, ← sqrt2_mul_zeta8, mul_pow, sqrt_two_pow n]
  congr 1
  rw [zeta8_pow_mod, ZMod.val_natCast]

theorem all_eight_values_occur (β : ZMod 8) :
    ∃ (n : ℕ) (F : BrownForm (Fin n → ZMod 2)), F.Nondegenerate ∧
      HasPhase (qOfQ F) β := by
  refine ⟨β.val, diagForm β.val, diagForm_nondegenerate β.val, ?_⟩
  rw [HasPhase, tau, brownSum_eq_gaussSum_qOfQ, brownSum_diagForm]
  have hcard : Fintype.card (Fin β.val → ZMod 2) = 2 ^ β.val := by
    simp [Fintype.card_fun, ZMod.card]
  rw [hcard]
  have hβ : ((β.val : ℕ) : ZMod 8) = β := ZMod.natCast_zmod_val β
  have hexp : ((β.val : ℕ) : ZMod 8).val = β.val := by
    rw [hβ]
  have hpos : (0 : ℝ) < (((2 : ℕ) ^ β.val : ℕ) : ℝ) := by positivity
  have hsqrtR : Real.sqrt ((((2 : ℕ) ^ β.val : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsqrt : (Real.sqrt ((((2 : ℕ) ^ β.val : ℕ) : ℝ)) : ℂ) ≠ 0 := by
    intro h0
    have h0' : Real.sqrt ((((2 : ℕ) ^ β.val : ℕ) : ℝ)) = 0 := by exact_mod_cast h0
    exact hsqrtR h0'
  rw [hexp]
  field_simp [hsqrt]

/-! ## Lifting exponent-2 finite metric groups to Brown forms -/

lemma QZ.exists_div_four {x : QZ} (hx : (4 : ℕ) • x = 0) :
    ∃ k : ZMod 4, x = zmod4ToQZ k := by
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val
  have htx : (t : QZ) = x := by
    simpa [t] using (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x))
  have hbounds := (AddCircle.equivIco (1 : ℝ) 0 x).2
  have h0 : 0 ≤ t := by simpa [t] using hbounds.1
  have h1 : t < 1 := by simpa [t] using hbounds.2
  have h4 : (((4 : ℝ) * t : ℝ) : QZ) = 0 := by
    have h := hx
    rw [← htx] at h
    rw [← AddCircle.coe_nsmul (p := (1 : ℝ)) (n := 4) (x := t)] at h
    have hval : (4 : ℕ) • t = (4 : ℝ) * t := by rw [nsmul_eq_mul]; norm_num
    rwa [hval] at h
  rw [AddCircle.coe_eq_zero_iff] at h4
  obtain ⟨m, hm⟩ := h4
  have hm' : (m : ℝ) = 4 * t := by simpa using hm
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) := by rw [hm']; nlinarith
    exact_mod_cast this
  have hm4 : m < 4 := by
    have : (m : ℝ) < 4 := by rw [hm']; nlinarith
    exact_mod_cast this
  refine ⟨(m.toNat : ZMod 4), ?_⟩
  have hkval : ((m.toNat : ZMod 4)).val = m.toNat := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  rw [← htx, zmod4ToQZ_eq_nsmul, hkval]
  have hmnR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  have hquarter : (m.toNat : ℕ) • ((((1 : ℝ) / 4 : ℝ) : QZ)) = ((((m : ℝ) / 4 : ℝ) : QZ)) := by
    rw [← hmnR, ← AddCircle.coe_nsmul (p := (1 : ℝ)) (n := m.toNat) (x := (1 / 4 : ℝ))]
    congr 1
    simp [nsmul_eq_mul]
    ring
  rw [hquarter, hm']
  congr 1
  ring

lemma zmod2ToQZ_eq_nsmul (k : ZMod 2) :
    zmod2ToQZ k = k.val • ((((1 : ℝ) / 2 : ℝ) : QZ)) := by
  rw [zmod2ToQZ]
  change ((((k.val : ℤ) : ℝ) / 2 : ℝ) : QZ) = _
  rw [← AddCircle.coe_nsmul (p := (1 : ℝ)) (n := k.val) (x := (1 / 2 : ℝ))]
  congr 1
  simp [nsmul_eq_mul]
  push_cast
  ring

lemma QZ.exists_div_two {x : QZ} (hx : (2 : ℕ) • x = 0) :
    ∃ k : ZMod 2, x = zmod2ToQZ k := by
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val
  have htx : (t : QZ) = x := by
    simpa [t] using (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x))
  have hbounds := (AddCircle.equivIco (1 : ℝ) 0 x).2
  have h0 : 0 ≤ t := by simpa [t] using hbounds.1
  have h1 : t < 1 := by simpa [t] using hbounds.2
  have h2 : (((2 : ℝ) * t : ℝ) : QZ) = 0 := by
    have h := hx
    rw [← htx] at h
    rw [← AddCircle.coe_nsmul (p := (1 : ℝ)) (n := 2) (x := t)] at h
    have hval : (2 : ℕ) • t = (2 : ℝ) * t := by rw [nsmul_eq_mul]; norm_num
    rwa [hval] at h
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := h2
  have hm' : (m : ℝ) = 2 * t := by simpa using hm
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) := by rw [hm']; nlinarith
    exact_mod_cast this
  have hm2 : m < 2 := by
    have : (m : ℝ) < 2 := by rw [hm']; nlinarith
    exact_mod_cast this
  refine ⟨(m.toNat : ZMod 2), ?_⟩
  have hkval : ((m.toNat : ZMod 2)).val = m.toNat := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  rw [← htx, zmod2ToQZ_eq_nsmul, hkval]
  have hmnR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    exact_mod_cast this
  have hhalf : (m.toNat : ℕ) • ((((1 : ℝ) / 2 : ℝ) : QZ)) = ((((m : ℝ) / 2 : ℝ) : QZ)) := by
    rw [← hmnR, ← AddCircle.coe_nsmul (p := (1 : ℝ)) (n := m.toNat) (x := (1 / 2 : ℝ))]
    congr 1
    simp [nsmul_eq_mul]
    ring
  rw [hhalf, hm']
  congr 1
  ring

lemma metric_exists_div_four {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) (x : V) :
    ∃ k : ZMod 4, q x = zmod4ToQZ k := by
  apply QZ.exists_div_four
  have h := hq.1.quad_nsmul 2 x
  rw [two_nsmul, hV x, hq.1.map_zero] at h
  norm_num at h
  exact h.symm

noncomputable def metricQ {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) (x : V) : ZMod 4 :=
  Classical.choose (metric_exists_div_four q hq hV x)

lemma metricQ_spec {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) (x : V) :
    q x = zmod4ToQZ (metricQ q hq hV x) :=
  Classical.choose_spec (metric_exists_div_four q hq hV x)

lemma metric_exists_div_two {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) (x y : V) :
    ∃ b : ZMod 2, polar q x y = zmod2ToQZ b := by
  apply QZ.exists_div_two
  have h := hq.1.polar_nsmul_left 2 x y
  rw [two_nsmul, hV x, hq.1.polar_zero_left] at h
  exact h.symm

noncomputable def metricB {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) (x y : V) : ZMod 2 :=
  Classical.choose (metric_exists_div_two q hq hV x y)

lemma metricB_spec {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) (x y : V) :
    polar q x y = zmod2ToQZ (metricB q hq hV x y) :=
  Classical.choose_spec (metric_exists_div_two q hq hV x y)

/-- Every exponent-2 finite metric group carries a nonsingular Brown form with `q = Q/4`. -/
noncomputable def brownFormOfMetric {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) : BrownForm V where
  Q := metricQ q hq hV
  B := metricB q hq hV
  exp_two := hV
  map_zero := by
    have h := metricQ_spec q hq hV 0
    rw [hq.1.map_zero] at h
    exact (zmod4ToQZ_eq_zero_iff (metricQ q hq hV 0)).mp h.symm
  add_left x y z := by
    apply zmod2ToQZ_inj
    rw [map_add, ← metricB_spec q hq hV x z, ← metricB_spec q hq hV y z,
      ← metricB_spec q hq hV (x + y) z]
    exact hq.1.polar_add_left x y z
  add_right x y z := by
    apply zmod2ToQZ_inj
    rw [map_add, ← metricB_spec q hq hV x y, ← metricB_spec q hq hV x z,
      ← metricB_spec q hq hV x (y + z)]
    exact hq.1.polar_add_right x y z
  quad_add x y := by
    apply zmod4ToQZ_inj
    rw [map_add, map_add, zmod4ToQZ_two_mul_val, ← metricQ_spec q hq hV (x + y),
      ← metricQ_spec q hq hV x, ← metricQ_spec q hq hV y, ← metricB_spec q hq hV x y]
    exact hq.1.quad_add x y

lemma qOfQ_brownFormOfMetric {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) :
    qOfQ (brownFormOfMetric q hq hV) = q := by
  funext x
  exact (metricQ_spec q hq hV x).symm

lemma brownFormOfMetric_nondegenerate {V : Type*} [AddCommGroup V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) :
    (brownFormOfMetric q hq hV).Nondegenerate := by
  intro x hx
  apply hq.2 x
  intro y
  have h := metricB_spec q hq hV x y
  have hB : metricB q hq hV x y = 0 := hx y
  rw [hB, map_zero] at h
  exact h

/-- Every exponent-2 finite metric group lifts to a Brown form on the same group,
with the same Gauss-sum phase. -/
theorem all_exponent_two_lift {V : Type*} [AddCommGroup V] [Fintype V] (q : V → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : V, x + x = 0) :
    ∃ (F : BrownForm V) (hF : F.Nondegenerate), qOfQ F = q ∧ HasPhase q (brownInvariant F hF) := by
  let F := brownFormOfMetric q hq hV
  have hF : F.Nondegenerate := brownFormOfMetric_nondegenerate q hq hV
  refine ⟨F, hF, qOfQ_brownFormOfMetric q hq hV, ?_⟩
  rw [← qOfQ_brownFormOfMetric q hq hV]
  exact hasPhase_qOfQ F hF

/-! ## The `Z/4` matrix model `Q(x) = xᵀ H x mod 4` -/

noncomputable def matrixQ4 {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (x : Fin n → ZMod 4) : ZMod 4 :=
  ∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j

lemma matrixQ4_add {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4)) (hH : H.IsSymm)
    (x y : Fin n → ZMod 4) :
    matrixQ4 H (x + y) = matrixQ4 H x + matrixQ4 H y
      + 2 * (∑ i : Fin n, ∑ j : Fin n, x i * H i j * y j) := by
  simp only [matrixQ4, Pi.add_apply]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (x i + y i) * H i j * (x j + y j)
      = ∑ i : Fin n, ∑ j : Fin n, (x i * H i j * x j + y i * H i j * y j
          + x i * H i j * y j + y i * H i j * x j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (x i * H i j * x j + y i * H i j * y j
          + x i * H i j * y j + y i * H i j * x j)
      = (∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j)
        + (∑ i : Fin n, ∑ j : Fin n, y i * H i j * y j)
        + (∑ i : Fin n, ∑ j : Fin n, x i * H i j * y j)
        + (∑ i : Fin n, ∑ j : Fin n, y i * H i j * x j) := by
    simp only [Finset.sum_add_distrib]
  rw [h2]
  have hcross : (∑ i : Fin n, ∑ j : Fin n, y i * H i j * x j)
      = ∑ i : Fin n, ∑ j : Fin n, x i * H i j * y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hH.apply i j]
    ring
  rw [hcross]
  ring

lemma matrixQ4_add_two {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4)) (hH : H.IsSymm)
    (x y : Fin n → ZMod 4) :
    matrixQ4 H (fun i => x i + 2 * y i) = matrixQ4 H x := by
  have h := matrixQ4_add H hH x (fun i : Fin n => 2 * y i)
  have hz : x + (fun i : Fin n => 2 * y i) = fun i => x i + 2 * y i := by
    funext i; simp [Pi.add_apply]
  rw [hz] at h
  have hQ2 : matrixQ4 H (fun i => 2 * y i) = 0 := by
    have : matrixQ4 H (fun i => 2 * y i) = 4 * matrixQ4 H y := by
      simp only [matrixQ4, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [this, show (4 : ZMod 4) = 0 by decide, zero_mul]
  have hcross : (2 : ZMod 4) * (∑ i : Fin n, ∑ j : Fin n, x i * H i j * (2 * y j)) = 0 := by
    have : (∑ i : Fin n, ∑ j : Fin n, x i * H i j * (2 * y j))
        = 2 * (∑ i : Fin n, ∑ j : Fin n, x i * H i j * y j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [this, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
  rw [h]
  simp only [hQ2, hcross, add_zero]

noncomputable def matrixQ (n : ℕ) (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (v : Fin n → ZMod 2) : ZMod 4 :=
  matrixQ4 H (fun i => liftZ2 (v i))

noncomputable def matrixB (n : ℕ) (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (v w : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, v i * red42 (H i j) * w j

lemma matrixQ_quad_add {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4)) (hH : H.IsSymm)
    (v w : Fin n → ZMod 2) :
    matrixQ n H (v + w) = matrixQ n H v + matrixQ n H w
      + 2 * (((matrixB n H v w).val : ℕ) : ZMod 4) := by
  have hlift : (fun i : Fin n => liftZ2 ((v + w) i))
      = fun i : Fin n => (liftZ2 (v i) + liftZ2 (w i)) + 2 * liftZ2 (v i * w i) := by
    funext i
    rw [Pi.add_apply]
    exact liftZ2_add (v i) (w i)
  have h1 : matrixQ n H (v + w)
      = matrixQ4 H (fun i : Fin n => liftZ2 (v i) + liftZ2 (w i)) := by
    rw [matrixQ, hlift, matrixQ4_add_two H hH]
  have h2 : matrixQ4 H (fun i : Fin n => liftZ2 (v i) + liftZ2 (w i))
      = matrixQ4 H (fun i => liftZ2 (v i)) + matrixQ4 H (fun i => liftZ2 (w i))
        + 2 * (∑ i : Fin n, ∑ j : Fin n, liftZ2 (v i) * H i j * liftZ2 (w j)) := by
    have h := matrixQ4_add H hH (fun i : Fin n => liftZ2 (v i)) (fun i : Fin n => liftZ2 (w i))
    have hz : (fun i : Fin n => liftZ2 (v i)) + (fun i : Fin n => liftZ2 (w i))
        = fun i : Fin n => liftZ2 (v i) + liftZ2 (w i) := by
      funext i; simp [Pi.add_apply]
    rw [hz] at h
    exact h
  have hred : red42 (∑ i : Fin n, ∑ j : Fin n, liftZ2 (v i) * H i j * liftZ2 (w j))
      = matrixB n H v w := by
    simp [matrixB, liftZ2]
  have h3 : (2 : ZMod 4)
        * (∑ i : Fin n, ∑ j : Fin n, liftZ2 (v i) * H i j * liftZ2 (w j))
      = 2 * (((matrixB n H v w).val : ℕ) : ZMod 4) := by
    rw [two_mul_eq_two_mul_val_red42, hred]
  rw [h1, h2, h3]
  simp [matrixQ]

noncomputable def matrixBrownForm (n : ℕ) (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (hH : H.IsSymm) : BrownForm (Fin n → ZMod 2) where
  Q := matrixQ n H
  B := matrixB n H
  exp_two v := by
    ext i
    exact zmod2_add_self (v i)
  map_zero := by
    simp [matrixQ, matrixQ4, liftZ2]
  add_left v w z := by
    simp only [matrixB, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  add_right v w z := by
    simp only [matrixB, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  quad_add v w := matrixQ_quad_add H hH v w

lemma matrixB_eq_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (v w : Fin n → ZMod 2) :
    matrixB n H v w = ∑ i : Fin n, v i * (∑ j : Fin n, red42 (H i j) * w j) := by
  simp only [matrixB, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma matrixBrownForm_nondegenerate {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (hH : H.IsSymm) (hdet : IsUnit H.det) :
    (matrixBrownForm n H hH).Nondegenerate := by
  classical
  intro v hv
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := H.map red42
  have hMdet : M.det ≠ 0 := by
    have hmap : red42 H.det = M.det := RingHom.map_det red42 H
    rw [← hmap, red42_eq_one_of_isUnit hdet]
    decide
  have hvM : Mᵀ.mulVec v = 0 := by
    funext j
    show (Mᵀ.mulVec v) j = 0
    have h := hv (Pi.single j (1 : ZMod 2))
    change matrixB n H v (Pi.single j (1 : ZMod 2)) = 0 at h
    rw [matrixB_eq_sum] at h
    have h2 : ∑ i : Fin n, v i * red42 (H i j) = 0 := by
      simpa [Pi.single_apply, M] using h
    calc (Mᵀ.mulVec v) j
        = ∑ i : Fin n, M i j * v i := by
          rw [Matrix.mulVec_apply_eq_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.transpose_apply]
      _ = ∑ i : Fin n, v i * M i j := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i : Fin n, v i * red42 (H i j) := by rfl
      _ = 0 := h2
  have hMdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  exact Matrix.eq_zero_of_mulVec_eq_zero hMdetT hvM

/-- The quotient map `(Z/4)^n → (Z/2)^n = M/2M`. -/
def redVec (n : ℕ) : (Fin n → ZMod 4) →+ (Fin n → ZMod 2) where
  toFun x := fun i => red42 (x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

lemma redVec_apply (n : ℕ) (x : Fin n → ZMod 4) (i : Fin n) :
    redVec n x i = red42 (x i) := rfl

lemma redVec_surjective (n : ℕ) : Function.Surjective (redVec n) := by
  intro v
  refine ⟨fun i => liftZ2 (v i), ?_⟩
  funext i
  simp [redVec, liftZ2, red42_val_zmod2]

lemma red42_two_mul (x : ZMod 4) : red42 (2 * x) = 0 := by
  revert x; decide

lemma redVec_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 4) :
    redVec n x = 0 ↔ ∃ y : Fin n → ZMod 4, x = fun i => 2 * y i := by
  constructor
  · intro hx
    have hxi : ∀ i, red42 (x i) = 0 := by
      intro i
      have := congrFun hx i
      simpa [redVec] using this
    refine ⟨fun i => if x i = 2 then 1 else 0, ?_⟩
    funext i
    have h := hxi i
    rcases zmod4_eq_zero_or_one_or_two_or_three (x i) with h0 | h1 | h2 | h3
    · simp [h0]
    · exfalso; rw [h1] at h; exact absurd h (by decide)
    · simp [h2]
    · exfalso; rw [h3] at h; exact absurd h (by decide)
  · rintro ⟨y, rfl⟩
    funext i
    show red42 (2 * y i) = 0
    exact red42_two_mul (y i)

/-- `Q_H(x) = xᵀ H x mod 4` factors through `V = M/2M`. -/
lemma matrixQ4_eq_matrixQ_red {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4)) (hH : H.IsSymm)
    (x : Fin n → ZMod 4) :
    matrixQ4 H x = matrixQ n H (redVec n x) := by
  have hdecomp : ∀ z : ZMod 4,
      z = liftZ2 (red42 z) + 2 * (((z.val / 2 : ℕ) : ZMod 4)) := by
    intro z; revert z; decide
  have hx : x = fun i : Fin n => liftZ2 (red42 (x i)) + 2 * (((x i).val / 2 : ℕ) : ZMod 4) := by
    funext i
    exact hdecomp (x i)
  calc matrixQ4 H x
      = matrixQ4 H (fun i : Fin n => liftZ2 (red42 (x i)) + 2 * (((x i).val / 2 : ℕ) : ZMod 4)) :=
          congrArg (matrixQ4 H) hx
    _ = matrixQ4 H (fun i : Fin n => liftZ2 (red42 (x i))) :=
          matrixQ4_add_two H hH _ _
    _ = matrixQ n H (redVec n x) := rfl

/-- The Brown invariant of the `Z/4` matrix model is the Gauss-sum phase `c(A,q)`. -/
theorem z4_brownInvariant_is_phase {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (hH : H.IsSymm) (hdet : IsUnit H.det) :
    HasPhase (qOfQ (matrixBrownForm n H hH))
      (brownInvariant (matrixBrownForm n H hH)
        (matrixBrownForm_nondegenerate H hH hdet)) :=
  hasPhase_qOfQ _ _

theorem z4_brownInvariant_unique {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4))
    (hH : H.IsSymm) (hdet : IsUnit H.det) {c : ZMod 8}
    (hc : HasPhase (qOfQ (matrixBrownForm n H hH)) c) :
    c = brownInvariant (matrixBrownForm n H hH)
      (matrixBrownForm_nondegenerate H hH hdet) :=
  brownInvariant_eq_of_hasPhase _ _ hc

/-! ## Exponent and order obstruction -/

theorem z4_discriminant_exponent_two (n : ℕ) :
    (∀ v : Fin n → ZMod 2, v + v = 0) ∧
    Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  constructor
  · intro v
    ext i
    exact zmod2_add_self (v i)
  · simp [Fintype.card_fun, ZMod.card]

theorem z4_no_lift_order_ge_four_or_odd {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (e : A ≃+ (Fin n → ZMod 2)) :
    (∀ x : A, x + x = 0) ∧ (n ≠ 0 → ¬ Odd (Fintype.card A)) := by
  constructor
  · intro x
    apply e.injective
    rw [e.map_add, map_zero]
    ext i
    exact zmod2_add_self ((e x) i)
  · intro hn hodd
    have hcard : Fintype.card A = Fintype.card (Fin n → ZMod 2) := Fintype.card_congr e.toEquiv
    rw [hcard] at hodd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [Fintype.card_fun, ZMod.card] at hodd
    rw [pow_succ] at hodd
    rw [Nat.odd_iff] at hodd
    simp [Nat.mul_mod] at hodd


/-! ## Matrix representation of Brown forms on `(Z/2)^n` -/

/-- The standard basis vector `e_i` of `(Z/2)^n`. -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1

lemma sum_basisVec {n : ℕ} (v : Fin n → ZMod 2) :
    v = ∑ i : Fin n, smul2 (v i) (basisVec i) := by
  funext j
  rw [Finset.sum_apply]
  have hterm : ∀ i : Fin n, (smul2 (v i) (basisVec i)) j = if i = j then v j else 0 := by
    intro i
    by_cases h : i = j
    · subst h
      simp [smul2, basisVec, Pi.single_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
    · simp [smul2, basisVec, Pi.single_apply, h]
  simp only [hterm]
  simp

lemma BrownForm.B_sum_left {V : Type*} [AddCommGroup V] (F : BrownForm V) {ι : Type*}
    (s : Finset ι) (f : ι → V) (y : V) :
    F.B (∑ i ∈ s, f i) y = ∑ i ∈ s, F.B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F.B_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, F.add_left, ih]

lemma BrownForm.B_sum_right {V : Type*} [AddCommGroup V] (F : BrownForm V) {ι : Type*}
    (s : Finset ι) (x : V) (g : ι → V) :
    F.B x (∑ j ∈ s, g j) = ∑ j ∈ s, F.B x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F.B_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, F.add_right, ih]

lemma BrownForm.B_eq_sum_basis {n : ℕ} (F : BrownForm (Fin n → ZMod 2))
    (v w : Fin n → ZMod 2) :
    F.B v w = ∑ i : Fin n, ∑ j : Fin n, v i * w j * F.B (basisVec i) (basisVec j) := by
  calc F.B v w
      = F.B (∑ i : Fin n, smul2 (v i) (basisVec i)) w := by
          conv_lhs => rw [sum_basisVec v]
    _ = F.B (∑ i : Fin n, smul2 (v i) (basisVec i))
            (∑ j : Fin n, smul2 (w j) (basisVec j)) := by
          conv_lhs => rw [sum_basisVec w]
    _ = ∑ i : Fin n, F.B (smul2 (v i) (basisVec i))
            (∑ j : Fin n, smul2 (w j) (basisVec j)) := by
          rw [F.B_sum_left]
    _ = ∑ i : Fin n, ∑ j : Fin n,
            F.B (smul2 (v i) (basisVec i)) (smul2 (w j) (basisVec j)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [F.B_sum_right]
    _ = ∑ i : Fin n, ∑ j : Fin n, v i * w j * F.B (basisVec i) (basisVec j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [F.B_smul2_left, F.B_smul2_right]
          ring

/-- The `Z/4` matrix attached to a Brown form on `(Z/2)^n`. -/
noncomputable def matrixOfBrown {n : ℕ} (F : BrownForm (Fin n → ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 4) :=
  fun i j => if i = j then F.Q (basisVec i) else ((F.B (basisVec i) (basisVec j)).val : ℕ)

lemma matrixOfBrown_isSymm {n : ℕ} (F : BrownForm (Fin n → ZMod 2)) :
    (matrixOfBrown F).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases h : i = j
  · subst h
    simp [matrixOfBrown]
  · have hji : j ≠ i := fun hh => h hh.symm
    simp only [matrixOfBrown, h, hji, if_false]
    rw [F.B_symm (basisVec j) (basisVec i)]

lemma red42_matrixOfBrown {n : ℕ} (F : BrownForm (Fin n → ZMod 2)) (i j : Fin n) :
    red42 (matrixOfBrown F i j) = F.B (basisVec i) (basisVec j) := by
  by_cases h : i = j
  · subst h
    simp only [matrixOfBrown, if_pos rfl]
    exact F.red42_Q_eq_B_self (basisVec i)
  · simp only [matrixOfBrown, if_neg h]
    exact red42_val_zmod2 (F.B (basisVec i) (basisVec j))

lemma matrixB_matrixOfBrown {n : ℕ} (F : BrownForm (Fin n → ZMod 2))
    (v w : Fin n → ZMod 2) :
    matrixB n (matrixOfBrown F) v w = F.B v w := by
  rw [F.B_eq_sum_basis]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [red42_matrixOfBrown F i j]
  ring

lemma matrixQ_basisVec {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 4)) (i : Fin n) :
    matrixQ n H (basisVec i) = H i i := by
  unfold matrixQ matrixQ4
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [basisVec, liftZ2]
    · intro l _ hl
      simp [basisVec, liftZ2, Pi.single_apply, hl]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro k _ hk
    have hk0 : liftZ2 (basisVec i k) = 0 := by
      simp [basisVec, liftZ2, Pi.single_apply, hk]
    simp [hk0]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma matrixQ_matrixOfBrown {n : ℕ} (F : BrownForm (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) :
    matrixQ n (matrixOfBrown F) v = F.Q v := by
  let H := matrixOfBrown F
  let hH : H.IsSymm := matrixOfBrown_isSymm F
  let G : BrownForm (Fin n → ZMod 2) := matrixBrownForm n H hH
  have hGB : G.B = F.B := by
    funext x y
    exact matrixB_matrixOfBrown F x y
  have hGbasis : ∀ i, G.Q (basisVec i) = F.Q (basisVec i) := by
    intro i
    change matrixQ n H (basisVec i) = F.Q (basisVec i)
    rw [matrixQ_basisVec]
    simp [H, matrixOfBrown]
  let δ : (Fin n → ZMod 2) → ZMod 4 := fun x => F.Q x - G.Q x
  have hδ0 : δ 0 = 0 := by simp [δ, F.map_zero, G.map_zero]
  have hδadd : ∀ x y, δ (x + y) = δ x + δ y := by
    intro x y
    have hF := F.quad_add x y
    have hG := G.quad_add x y
    have hB := congrFun (congrFun hGB x) y
    simp only [δ]
    rw [hF, hG, hB]
    abel
  have hδbasis : ∀ i, δ (basisVec i) = 0 := by
    intro i
    simp only [δ]
    rw [hGbasis i, sub_self]
  have hδsum : ∀ (s : Finset (Fin n)) (g : Fin n → Fin n → ZMod 2),
      δ (∑ i ∈ s, g i) = ∑ i ∈ s, δ (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hδ0]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hδadd, ih]
  have hδv : δ v = 0 := by
    have hv := sum_basisVec v
    have h1 : δ v = δ (∑ i : Fin n, smul2 (v i) (basisVec i)) := congrArg δ hv
    rw [h1, hδsum (Finset.univ) (fun i => smul2 (v i) (basisVec i))]
    apply Finset.sum_eq_zero
    intro i _
    rcases zmod2_eq_zero_or_one (v i) with h0 | h1
    · simp [h0, smul2, hδ0]
    · simp [h1, smul2, hδbasis i]
  exact (sub_eq_zero.mp hδv).symm

lemma isUnit_of_red42_ne_zero {x : ZMod 4} (hx : red42 x ≠ 0) : IsUnit x := by
  rcases zmod4_eq_zero_or_one_or_two_or_three x with h | h | h | h
  · exfalso; rw [h] at hx; exact hx red42_zero
  · rw [h]; exact isUnit_one
  · exfalso; rw [h] at hx; exact hx red42_two
  · rw [h]
    exact (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)

lemma matrixOfBrown_det_isUnit {n : ℕ} (F : BrownForm (Fin n → ZMod 2))
    (hnd : F.Nondegenerate) : IsUnit (matrixOfBrown F).det := by
  let H := matrixOfBrown F
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := H.map red42
  have hMval : ∀ i j, M i j = F.B (basisVec i) (basisVec j) := by
    intro i j
    exact red42_matrixOfBrown F i j
  have hMdet : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hvne, hvM⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet0
    have hBzero : ∀ w, F.B v w = 0 := by
      intro w
      rw [F.B_eq_sum_basis v w]
      calc ∑ i : Fin n, ∑ j : Fin n, v i * w j * F.B (basisVec i) (basisVec j)
          = ∑ j : Fin n, w j * (M.mulVec v) j := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [hMval j i, F.B_symm (basisVec j) (basisVec i)]
              ring
        _ = 0 := by rw [hvM]; simp
    exact hvne (hnd v hBzero)
  have hred : red42 H.det = M.det := RingHom.map_det red42 H
  exact isUnit_of_red42_ne_zero (by rw [hred]; exact hMdet)

theorem exists_matrix_of_brownForm {n : ℕ} (F : BrownForm (Fin n → ZMod 2))
    (hnd : F.Nondegenerate) :
    ∃ (H : Matrix (Fin n) (Fin n) (ZMod 4)) (hH : H.IsSymm), IsUnit H.det ∧
      F.Q = matrixQ n H ∧ F.B = matrixB n H := by
  refine ⟨matrixOfBrown F, matrixOfBrown_isSymm F, matrixOfBrown_det_isUnit F hnd, ?_, ?_⟩
  · funext v
    exact (matrixQ_matrixOfBrown F v).symm
  · funext v w
    exact (matrixB_matrixOfBrown F v w).symm

/-- Every exponent-2 finite metric group on `(Z/2)^n = M/2M` lifts to the `Z/4`
matrix model `Q(x) = xᵀ H x mod 4` with `H` symmetric and `det H` odd. -/
theorem exponent_two_lift_matrix {n : ℕ} (q : (Fin n → ZMod 2) → QZ)
    (hq : IsFiniteMetricGroup q) (hV : ∀ x : Fin n → ZMod 2, x + x = 0) :
    ∃ (H : Matrix (Fin n) (Fin n) (ZMod 4)) (hH : H.IsSymm) (hdet : IsUnit H.det)
      (hF : (matrixBrownForm n H hH).Nondegenerate),
      qOfQ (matrixBrownForm n H hH) = q ∧
      HasPhase q (brownInvariant (matrixBrownForm n H hH) hF) := by
  let F := brownFormOfMetric q hq hV
  have hFnd : F.Nondegenerate := brownFormOfMetric_nondegenerate q hq hV
  have hqeq : qOfQ F = q := qOfQ_brownFormOfMetric q hq hV
  obtain ⟨H, hH, hdet, hQ, hB⟩ := exists_matrix_of_brownForm F hFnd
  have hF' : (matrixBrownForm n H hH).Nondegenerate := by
    intro v hv
    apply hFnd v
    intro w
    have h1 : matrixB n H v w = 0 := hv w
    rw [← hB] at h1
    exact h1
  have hq' : qOfQ (matrixBrownForm n H hH) = q := by
    have hqo : qOfQ (matrixBrownForm n H hH) = qOfQ F := by
      unfold qOfQ matrixBrownForm
      rw [hQ]
    rw [hqo, hqeq]
  refine ⟨H, hH, hdet, hF', hq', ?_⟩
  have hph := hasPhase_qOfQ (matrixBrownForm n H hH) hF'
  rwa [hq'] at hph


end PaperA

#print axioms PaperA.brownSum_phase
#print axioms PaperA.hasPhase_qOfQ
#print axioms PaperA.all_eight_values_occur
#print axioms PaperA.all_exponent_two_lift
#print axioms PaperA.matrixBrownForm_nondegenerate
#print axioms PaperA.z4_brownInvariant_is_phase
#print axioms PaperA.z4_brownInvariant_unique
#print axioms PaperA.matrixQ4_eq_matrixQ_red
#print axioms PaperA.redVec_surjective
#print axioms PaperA.redVec_eq_zero_iff
#print axioms PaperA.z4_discriminant_exponent_two
#print axioms PaperA.z4_no_lift_order_ge_four_or_odd
#print axioms PaperA.exists_matrix_of_brownForm
#print axioms PaperA.exponent_two_lift_matrix
