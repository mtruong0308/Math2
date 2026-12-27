/-
  Paper A, §2 (finite metric groups), odd-prime case p = 5.

  This file is self-contained (imports Mathlib only).  It formalises the
  finite classification of non-degenerate quadratic forms on the elementary
  abelian 5-group `(ZMod 5)^2` up to isometry, together with the resulting
  order-5 (level-1) certificate for the odd-prime Witt group statement
  `W_phi(5) ≅ (Z/2)^2` of Paper A §2.

  Main results:
  * `Q5`, `qPoly`, `qH = qPoly 1 0 1`, `qA = qPoly 1 0 2`;
  * `polar_qPoly`, `isQuadraticForm_qPoly`, `isNonDegenerate_qPoly_iff`;
  * `exists_coeffs_of_finiteMetricGroup`: every finite metric group on
    `(ZMod 5)^2` (values in `Q/Z`) is a polynomial form `qPoly a b c`;
  * `classification_V5`: every finite metric group on `(ZMod 5)^2` is
    isometric to `qH` or `qA`;
  * `qA_eq_zero_iff`: `qA` is anisotropic, hence `qA` is not isometric to
    `qH` and is not metabolic;
  * `isLagrangian_qH`: `qH` is hyperbolic (metabolic);
  * `classification_zmod5`: every non-degenerate 1-dimensional form on
    `ZMod 5` is isometric to `qOne` or `qTwo`, and these are non-isometric;
  * `witt_five_certificate`: the four order-5 classes `0`, `qOne`, `qTwo`,
    `qOne ⊕ qTwo` behave as `0`, the two nonzero elements of `(Z/2)^2`
    and their sum (the sum is anisotropic, the doubles are metabolic).

  Not formalised: the higher-order 5-primary forms on `ZMod (5^k)` and the
  full quotient construction of the Witt group `W_phi`; the statements here
  concern the level-1 (order 5 and order 25) part explicitly.
-/
import Mathlib

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace PaperA

instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## Basic finite metric group API (as in Paper A §2) -/

abbrev QZ := AddCircle (1 : ℝ)

def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ :=
  q (x + y) - q x - q y

structure IsQuadraticForm {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  map_neg : ∀ x, q (-x) = q x
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z

def IsNonDegenerate {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∀ x : A, (∀ y : A, polar q x y = 0) → x = 0

def IsFiniteMetricGroup {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  IsQuadraticForm q ∧ IsNonDegenerate q

def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-- Isometry of quadratic forms on a fixed group. -/
def Iso5 {A : Type*} [AddCommGroup A] (q q' : A → QZ) : Prop :=
  ∃ e : A ≃+ A, ∀ x, q (e x) = q' x

lemma iso5_refl {A : Type*} [AddCommGroup A] (q : A → QZ) : Iso5 q q :=
  ⟨AddEquiv.refl A, fun _ => rfl⟩

lemma iso5_symm {A : Type*} [AddCommGroup A] {q q' : A → QZ} (h : Iso5 q q') :
    Iso5 q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  have h := he (e.symm y)
  simpa using h.symm

lemma iso5_trans {A : Type*} [AddCommGroup A] {q q' q'' : A → QZ}
    (h : Iso5 q q') (h' : Iso5 q' q'') : Iso5 q q'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨f.trans e, fun x => ?_⟩
  simp only [AddEquiv.trans_apply, he, hf]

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

lemma q_nsmul (h : IsQuadraticForm q) (n : ℕ) (x : A) : q (n • x) = (n ^ 2 : ℕ) • q x := by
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

/-! ## The map `ZMod 5 → Q/Z` and the level-1 forms -/

section Five

noncomputable def Q5 (a : ZMod 5) : QZ :=
  ((((((a.val : ℕ) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) : ℝ) : QZ))

lemma Q5_zero : Q5 0 = 0 := by simp [Q5]

lemma Q5_eq_zero_iff (a : ZMod 5) : Q5 a = 0 ↔ a = 0 := by
  have h := QZ.coe_div_eq_iff (a := (a.val : ℤ)) (b := 0) (n := 5) (by norm_num)
  have h' : Q5 a = 0 ↔ (a.val : ZMod 5) = (0 : ZMod 5) := by
    rw [Q5]
    have h0 : (0 : QZ) = (((((0 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) : ℝ)) : QZ) := by simp
    rw [h0]
    exact h
  rw [h']
  constructor
  · intro hh; simpa using hh
  · intro hh; simpa using hh

lemma Q5_add (a b : ZMod 5) : Q5 (a + b) = Q5 a + Q5 b := by
  have h1 : Q5 (a + b) = (((((a.val + b.val : ℕ) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) : ℝ) : QZ) := by
    unfold Q5
    rw [QZ.coe_div_eq_iff (n := 5) (by norm_num)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1]
  unfold Q5
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma Q5_nsmul (n : ℕ) (a : ZMod 5) : Q5 (n • a) = n • Q5 a := by
  induction n with
  | zero => simp [Q5_zero]
  | succ n ih => rw [succ_nsmul, Q5_add, ih, succ_nsmul]

lemma Q5_five (a : ZMod 5) : (5 : ℕ) • Q5 a = 0 := by
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  have h5a : (5 : ℕ) • a = 0 := by
    rw [nsmul_eq_mul, h5, zero_mul]
  rw [← Q5_nsmul, h5a, Q5_zero]

lemma Q5_neg (a : ZMod 5) : Q5 (-a) = - Q5 a := by
  have h2 : Q5 (-a) + Q5 a = 0 := by
    rw [add_comm, ← Q5_add, add_neg_cancel, Q5_zero]
  exact eq_neg_of_add_eq_zero_left h2

lemma Q5_sub (a b : ZMod 5) : Q5 (a - b) = Q5 a - Q5 b := by
  rw [sub_eq_add_neg, Q5_add, Q5_neg]
  abel

lemma Q5_nsmul_eq (n : ℕ) (a : ZMod 5) : n • Q5 a = Q5 ((n : ZMod 5) * a) := by
  rw [← Q5_nsmul n a]
  congr 1
  rw [nsmul_eq_mul]

/-- Every 5-torsion element of `QZ` is `Q5 k` for some `k : ZMod 5`. -/
lemma QZ_five_torsion_repr (b : QZ) (hb : (5 : ℕ) • b = 0) :
    ∃ k : ZMod 5, Q5 k = b := by
  obtain ⟨m, hm, hmb⟩ :=
    (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (u := b) (n := 5) (by norm_num)).mp hb
  refine ⟨(m : ZMod 5), ?_⟩
  have hmb' : b = (((((m : ℤ) : ℝ) / ((5 : ℕ) : ℝ) : ℝ)) : QZ) := by
    rw [← hmb]
    push_cast
    ring
  rw [hmb']
  unfold Q5
  rw [QZ.coe_div_eq_iff (n := 5) (by norm_num)]
  push_cast
  rw [ZMod.natCast_zmod_val]

abbrev V5 := ZMod 5 × ZMod 5

/-- The homogeneous quadratic polynomial form with coefficients `a b c : ZMod 5`. -/
noncomputable def qPoly (a b c : ZMod 5) (x : V5) : QZ :=
  Q5 (a * x.1 ^ 2 + b * x.1 * x.2 + c * x.2 ^ 2)

lemma polar_qPoly (a b c : ZMod 5) (x y : V5) :
    polar (qPoly a b c) x y =
      Q5 (2 * a * x.1 * y.1 + b * (x.1 * y.2 + x.2 * y.1) + 2 * c * x.2 * y.2) := by
  simp only [polar, qPoly]
  rw [← Q5_sub, ← Q5_sub]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma isQuadraticForm_qPoly (a b c : ZMod 5) : IsQuadraticForm (qPoly a b c) where
  map_zero := by simp [qPoly, Q5_zero]
  map_neg := by
    intro x
    simp only [qPoly, Prod.fst_neg, Prod.snd_neg]
    congr 1
    ring
  polar_add_left := by
    intro x y z
    rw [polar_qPoly, polar_qPoly, polar_qPoly, ← Q5_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  polar_add_right := by
    intro x y z
    rw [polar_qPoly, polar_qPoly, polar_qPoly, ← Q5_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ring

end Five

end PaperA

namespace PaperA

lemma det_eq_zero_iff_exists_radical (a b c : ZMod 5) :
    (4 * a * c - b ^ 2 = 0) ↔
      ∃ x : V5, x ≠ 0 ∧ ∀ y : V5, polar (qPoly a b c) x y = 0 := by
  constructor
  · intro hdet
    by_cases ha : a = 0
    · subst a
      have hb2 : b ^ 2 = 0 := by
        have h : 4 * 0 * c - b ^ 2 = 0 := hdet
        simpa using h
      have hb : b = 0 := by
        have hbb : b * b = 0 := by simpa [sq] using hb2
        exact (mul_eq_zero.mp hbb).elim id id
      refine ⟨(1, 0), by decide, fun y => ?_⟩
      rw [polar_qPoly, Q5_eq_zero_iff]
      simp [hb]
    · refine ⟨(b, -2 * a), ?_, fun y => ?_⟩
      · intro hx
        apply ha
        have h2 : -2 * a = 0 := by simpa using congrArg Prod.snd hx
        have h2' : 2 * a = 0 := by linear_combination -h2
        exact (mul_eq_zero.mp h2').resolve_left (by decide : (2 : ZMod 5) ≠ 0)
      · rw [polar_qPoly, Q5_eq_zero_iff]
        have hdet0 : 4 * a * c - b ^ 2 = 0 := hdet
        linear_combination (-y.2) * hdet0
  · rintro ⟨x, hxne, hx⟩
    have hq1 := hx (1, 0)
    have hq2 := hx (0, 1)
    rw [polar_qPoly, Q5_eq_zero_iff] at hq1 hq2
    simp only [mul_one, mul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at hq1 hq2
    have hdetx : (4 * a * c - b ^ 2) * x.1 = 0 := by
      linear_combination (2 * c) * hq1 - b * hq2
    have hdety : (4 * a * c - b ^ 2) * x.2 = 0 := by
      linear_combination (2 * a) * hq2 - b * hq1
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := by
        intro hx2
        apply hxne
        exact Prod.ext hx1 hx2
      exact (mul_eq_zero.mp hdety).resolve_right hx2
    · exact (mul_eq_zero.mp hdetx).resolve_right hx1

lemma isNonDegenerate_qPoly_iff (a b c : ZMod 5) :
    IsNonDegenerate (qPoly a b c) ↔ 4 * a * c - b ^ 2 ≠ 0 := by
  have h := det_eq_zero_iff_exists_radical a b c
  constructor
  · intro hnd hdet0
    obtain ⟨x, hx, hr⟩ := h.mp hdet0
    exact hx (hnd x hr)
  · intro hdet x hr
    by_contra hx
    exact hdet (h.mpr ⟨x, hx, hr⟩)

/-! ## Every finite metric group on `(ZMod 5)^2` is a polynomial form -/

lemma five_smul_V5 (x : V5) : (5 : ℕ) • x = 0 := by
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  refine Prod.ext ?_ ?_
  · show (5 : ℕ) • x.1 = 0
    rw [nsmul_eq_mul, h5, zero_mul]
  · show (5 : ℕ) • x.2 = 0
    rw [nsmul_eq_mul, h5, zero_mul]

lemma exists_coeffs_of_finiteMetricGroup (q : V5 → QZ) (hq : IsFiniteMetricGroup q) :
    ∃ a b c : ZMod 5, ∀ x : V5, q x = qPoly a b c x := by
  obtain ⟨hform, hnd⟩ := hq
  have hpolar5 : ∀ x y : V5, (5 : ℕ) • polar q x y = 0 := by
    intro x y
    rw [← hform.polar_nsmul_left 5 x y, five_smul_V5 x, hform.polar_zero_left]
  have hq5 : ∀ x : V5, (5 : ℕ) • q x = 0 := by
    intro x
    have h25 : (25 : ℕ) • q x = 0 := by
      have h := hform.q_nsmul 5 x
      rw [five_smul_V5 x, hform.map_zero] at h
      exact h.symm
    have h10 : (10 : ℕ) • q x = 0 := by
      have h := hpolar5 x x
      rw [hform.polar_self, ← mul_nsmul] at h
      norm_num at h
      exact h
    have hdvd : addOrderOf (q x) ∣ 5 := by
      have h1 : addOrderOf (q x) ∣ 25 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h25
      have h2 : addOrderOf (q x) ∣ 10 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h10
      have h12 := Nat.dvd_gcd h1 h2
      norm_num at h12
      exact h12
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp hdvd
  obtain ⟨a, ha⟩ := QZ_five_torsion_repr (q (1, 0)) (hq5 (1, 0))
  obtain ⟨c, hc⟩ := QZ_five_torsion_repr (q (0, 1)) (hq5 (0, 1))
  obtain ⟨b, hb⟩ := QZ_five_torsion_repr (polar q (1, 0) (0, 1)) (hpolar5 (1, 0) (0, 1))
  refine ⟨a, b, c, fun x => ?_⟩
  let n1 : ℕ := x.1.val
  let n2 : ℕ := x.2.val
  have hx : x = n1 • ((1, 0) : V5) + n2 • ((0, 1) : V5) := by
    refine Prod.ext ?_ ?_
    · show x.1 = n1 • (1 : ZMod 5) + n2 • (0 : ZMod 5)
      rw [nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_zero, add_zero]
      exact (ZMod.natCast_zmod_val x.1).symm
    · show x.2 = n1 • (0 : ZMod 5) + n2 • (1 : ZMod 5)
      rw [nsmul_eq_mul, mul_zero, zero_add, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_zmod_val x.2).symm
  have hq_x : q x = (n1 ^ 2 : ℕ) • q (1, 0) + (n2 ^ 2 : ℕ) • q (0, 1)
      + n1 • (n2 • polar q (1, 0) (0, 1)) := by
    rw [hx, hform.quad_add, hform.q_nsmul, hform.q_nsmul,
      hform.polar_nsmul_left, hform.polar_nsmul_right]
  rw [hq_x]
  unfold qPoly
  have ha' : q (1, 0) = Q5 a := ha.symm
  have hc' : q (0, 1) = Q5 c := hc.symm
  have hb' : polar q (1, 0) (0, 1) = Q5 b := hb.symm
  rw [ha', hc', hb']
  have h1 : (n1 ^ 2 : ℕ) • Q5 a = Q5 (a * x.1 ^ 2) := by
    rw [Q5_nsmul_eq]
    congr 1
    have hx1 : (x.1.val : ZMod 5) = x.1 := ZMod.natCast_zmod_val x.1
    show ((n1 ^ 2 : ℕ) : ZMod 5) * a = a * x.1 ^ 2
    rw [show ((n1 ^ 2 : ℕ) : ZMod 5) = (n1 : ZMod 5) ^ 2 by push_cast; ring]
    rw [show (n1 : ZMod 5) = x.1 from hx1]
    ring
  have h2 : (n2 ^ 2 : ℕ) • Q5 c = Q5 (c * x.2 ^ 2) := by
    rw [Q5_nsmul_eq]
    congr 1
    have hx2 : (x.2.val : ZMod 5) = x.2 := ZMod.natCast_zmod_val x.2
    show ((n2 ^ 2 : ℕ) : ZMod 5) * c = c * x.2 ^ 2
    rw [show ((n2 ^ 2 : ℕ) : ZMod 5) = (n2 : ZMod 5) ^ 2 by push_cast; ring]
    rw [show (n2 : ZMod 5) = x.2 from hx2]
    ring
  have h3 : n1 • (n2 • Q5 b) = Q5 (b * x.1 * x.2) := by
    rw [Q5_nsmul_eq, Q5_nsmul_eq]
    congr 1
    have hx1 : (x.1.val : ZMod 5) = x.1 := ZMod.natCast_zmod_val x.1
    have hx2 : (x.2.val : ZMod 5) = x.2 := ZMod.natCast_zmod_val x.2
    show (n1 : ZMod 5) * ((n2 : ZMod 5) * b) = b * x.1 * x.2
    rw [show (n1 : ZMod 5) = x.1 from hx1, show (n2 : ZMod 5) = x.2 from hx2]
    ring
  rw [h1, h2, h3]
  rw [← Q5_add, ← Q5_add]
  congr 1
  ring

end PaperA

namespace PaperA

/-! ## Linear changes of variables and matrix congruence -/

def linFun (p q r s : ZMod 5) (x : V5) : V5 :=
  (p * x.1 + q * x.2, r * x.1 + s * x.2)

def linHom (p q r s : ZMod 5) : V5 →+ V5 where
  toFun := linFun p q r s
  map_zero' := by
    refine Prod.ext ?_ ?_ <;> simp [linFun]
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> simp only [linFun, Prod.fst_add, Prod.snd_add] <;> ring

lemma linHom_injective (p q r s : ZMod 5) (hdet : p * s - q * r ≠ 0) :
    Function.Injective (linHom p q r s) := by
  intro x y hxy
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [linHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, linFun, Prod.mk.injEq] at hxy ⊢
  obtain ⟨h1, h2⟩ := hxy
  have e1 : p * (x1 - y1) + q * (x2 - y2) = 0 := by linear_combination h1
  have e2 : r * (x1 - y1) + s * (x2 - y2) = 0 := by linear_combination h2
  have dx : (p * s - q * r) * (x1 - y1) = 0 := by
    linear_combination s * e1 - q * e2
  have dy : (p * s - q * r) * (x2 - y2) = 0 := by
    linear_combination p * e2 - r * e1
  have hx1 : x1 - y1 = 0 := (mul_eq_zero.mp dx).resolve_left hdet
  have hx2 : x2 - y2 = 0 := (mul_eq_zero.mp dy).resolve_left hdet
  exact ⟨sub_eq_zero.mp hx1, sub_eq_zero.mp hx2⟩

noncomputable def linEquiv (p q r s : ZMod 5) (hdet : p * s - q * r ≠ 0) : V5 ≃+ V5 :=
  AddEquiv.ofBijective (linHom p q r s)
    ((Fintype.bijective_iff_injective_and_card (linHom p q r s)).mpr
      ⟨linHom_injective p q r s hdet, rfl⟩)

lemma qPoly_linFun_apply (a b c p q r s : ZMod 5) (x : V5) :
    qPoly a b c (linFun p q r s x) =
      Q5 ((a * p ^ 2 + b * p * r + c * r ^ 2) * x.1 ^ 2
        + (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) * x.1 * x.2
        + (a * q ^ 2 + b * q * s + c * s ^ 2) * x.2 ^ 2) := by
  unfold qPoly linFun
  congr 1
  ring

lemma iso_of_linEquiv (a b c a' b' c' p q r s : ZMod 5)
    (hdet : p * s - q * r ≠ 0)
    (ha : a' = a * p ^ 2 + b * p * r + c * r ^ 2)
    (hb : b' = 2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s)
    (hc : c' = a * q ^ 2 + b * q * s + c * s ^ 2) :
    Iso5 (qPoly a b c) (qPoly a' b' c') := by
  refine ⟨linEquiv p q r s hdet, fun x => ?_⟩
  change qPoly a b c (linFun p q r s x) = qPoly a' b' c' x
  rw [qPoly_linFun_apply, ha, hb, hc]
  simp only [qPoly]

/-! ## Scaling a nonzero coefficient to `1` or `2` -/

lemma zmod5_five : (5 : ZMod 5) = 0 := by decide
lemma zmod5_inv_two : (2 : ZMod 5)⁻¹ = 3 := by
  apply mul_left_cancel₀ (a := (2 : ZMod 5)) (by decide : (2 : ZMod 5) ≠ 0)
  rw [mul_inv_cancel₀ (by decide : (2 : ZMod 5) ≠ 0)]
  decide
lemma zmod5_inv_four : (4 : ZMod 5)⁻¹ = 4 := by
  apply mul_left_cancel₀ (a := (4 : ZMod 5)) (by decide : (4 : ZMod 5) ≠ 0)
  rw [mul_inv_cancel₀ (by decide : (4 : ZMod 5) ≠ 0)]
  decide

lemma scale_sq_class (u : ZMod 5) (hu : u ≠ 0) :
    ∃ α : ZMod 5, (α = 1 ∨ α = 2) ∧ ∃ s : ZMod 5, s ≠ 0 ∧ u * s ^ 2 = α := by
  revert u
  decide

lemma iso_diag_scale (u v α β s1 s2 : ZMod 5)
    (hu : u * s1 ^ 2 = α) (hv : v * s2 ^ 2 = β) (hs : s1 * s2 ≠ 0) :
    Iso5 (qPoly u 0 v) (qPoly α 0 β) := by
  refine iso_of_linEquiv u 0 v α 0 β s1 0 0 s2 ?_ ?_ ?_ ?_
  · simpa using hs
  · simpa [hu]
  · ring
  · simpa [hv]

/-! ## Diagonalisation over `ZMod 5` -/

lemma exists_diag_iso (a b c : ZMod 5) (hdet : 4 * a * c - b ^ 2 ≠ 0) :
    ∃ α β : ZMod 5, (α = 1 ∨ α = 2) ∧ (β = 1 ∨ β = 2) ∧
      Iso5 (qPoly a b c) (qPoly α 0 β) := by
  -- first obtain a diagonal form with nonzero entries
  have hdiag : ∃ u v : ZMod 5, u ≠ 0 ∧ v ≠ 0 ∧ Iso5 (qPoly a b c) (qPoly u 0 v) := by
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · subst a; subst c
        have hb : b ≠ 0 := by
          intro hb
          apply hdet
          rw [hb]
          ring
        refine ⟨b, b, hb, hb, ?_⟩
        · refine iso_of_linEquiv 0 b 0 b 0 b 1 2 1 3 ?_ ?_ ?_ ?_
          · decide
          · ring
          · have h5 : (5 : ZMod 5) = 0 := by decide
            linear_combination (-b) * h5
          · have h5 : (5 : ZMod 5) = 0 := by decide
            linear_combination (-b) * h5
      · subst a
        have h4c : (4 * c) ≠ 0 := mul_ne_zero (by decide : (4 : ZMod 5) ≠ 0) hc
        have hb : b ≠ 0 := by
          intro hb
          apply hdet
          rw [hb]
          ring
        have hb2 : b ^ 2 ≠ 0 := by
          have hbb : b * b ≠ 0 := mul_ne_zero hb hb
          simpa [sq] using hbb
        refine ⟨-b ^ 2 / (4 * c), c, ?_, hc, ?_⟩
        · exact div_ne_zero (neg_ne_zero.mpr hb2) h4c
        · refine iso_of_linEquiv 0 b c (-b ^ 2 / (4 * c)) 0 c 1 0 (-b / (2 * c)) 1 ?_ ?_ ?_ ?_
          · simpa using (one_ne_zero : (1 : ZMod 5) ≠ 0)
          · field_simp [hc]
            ring_nf
            rw [zmod5_inv_four, zmod5_inv_two]
            linear_combination (-(b ^ 2)) * zmod5_five
          · field_simp [hc]
            ring_nf
            rw [zmod5_inv_two]
            linear_combination (c * b) * zmod5_five
          · field_simp [hc]
            ring_nf
    · have h4a : (4 * a) ≠ 0 := mul_ne_zero (by decide : (4 : ZMod 5) ≠ 0) ha
      refine ⟨a, (4 * a * c - b ^ 2) / (4 * a), ha, ?_, ?_⟩
      · exact div_ne_zero hdet h4a
      · refine iso_of_linEquiv a b c a 0 ((4 * a * c - b ^ 2) / (4 * a)) 1 (-b / (2 * a)) 0 1 ?_ ?_ ?_ ?_
        · simpa using (one_ne_zero : (1 : ZMod 5) ≠ 0)
        · ring
        · field_simp [ha]
          ring_nf
          rw [zmod5_inv_two]
          linear_combination (a * b) * zmod5_five
        · field_simp [ha]
          ring_nf
          rw [zmod5_inv_four]
          linear_combination (3 * a * c) * zmod5_five
  obtain ⟨u, v, hu, hv, hiso⟩ := hdiag
  obtain ⟨α, hα12, s1, hs1, huα⟩ := scale_sq_class u hu
  obtain ⟨β, hβ12, s2, hs2, hvβ⟩ := scale_sq_class v hv
  refine ⟨α, β, hα12, hβ12, ?_⟩
  refine iso5_trans hiso (iso_diag_scale u v α β s1 s2 huα hvβ ?_)
  exact mul_ne_zero hs1 hs2

lemma iso_diag_11 : Iso5 (qPoly (1 : ZMod 5) 0 1) (qPoly 1 0 1) := iso5_refl _

lemma iso_diag_22 : Iso5 (qPoly (2 : ZMod 5) 0 2) (qPoly 1 0 1) := by
  have h : Iso5 (qPoly (1 : ZMod 5) 0 1) (qPoly 2 0 2) := by
    refine iso_of_linEquiv 1 0 1 2 0 2 1 1 1 (-1) ?_ ?_ ?_ ?_
    · show (1 : ZMod 5) * (-1) - 1 * 1 ≠ 0
      decide
    · ring
    · ring
    · ring
  exact iso5_symm h

lemma iso_diag_12 : Iso5 (qPoly (1 : ZMod 5) 0 2) (qPoly 1 0 2) := iso5_refl _

lemma iso_diag_21 : Iso5 (qPoly (2 : ZMod 5) 0 1) (qPoly 1 0 2) := by
  have h : Iso5 (qPoly (1 : ZMod 5) 0 2) (qPoly 2 0 1) := by
    refine iso_of_linEquiv 1 0 2 2 0 1 0 1 1 0 ?_ ?_ ?_ ?_
    · show (0 : ZMod 5) * 0 - 1 * 1 ≠ 0
      decide
    · ring
    · ring
    · ring
  exact iso5_symm h

lemma classification_qPoly (a b c : ZMod 5) (hdet : 4 * a * c - b ^ 2 ≠ 0) :
    Iso5 (qPoly a b c) (qPoly 1 0 1) ∨ Iso5 (qPoly a b c) (qPoly 1 0 2) := by
  obtain ⟨α, β, hα, hβ, hiso⟩ := exists_diag_iso a b c hdet
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · exact Or.inl (iso5_trans hiso iso_diag_11)
  · exact Or.inr (iso5_trans hiso iso_diag_12)
  · exact Or.inr (iso5_trans hiso iso_diag_21)
  · exact Or.inl (iso5_trans hiso iso_diag_22)

end PaperA

namespace PaperA

noncomputable def qH : V5 → QZ := qPoly 1 0 1
noncomputable def qA : V5 → QZ := qPoly 1 0 2

lemma isFiniteMetricGroup_qH : IsFiniteMetricGroup qH :=
  ⟨isQuadraticForm_qPoly 1 0 1,
    (isNonDegenerate_qPoly_iff 1 0 1).mpr (by decide : 4 * (1 : ZMod 5) * 1 - 0 ^ 2 ≠ 0)⟩

lemma isFiniteMetricGroup_qA : IsFiniteMetricGroup qA :=
  ⟨isQuadraticForm_qPoly 1 0 2,
    (isNonDegenerate_qPoly_iff 1 0 2).mpr (by decide : 4 * (1 : ZMod 5) * 2 - 0 ^ 2 ≠ 0)⟩

/-- The classification of all finite metric groups on `(ZMod 5)^2`. -/
theorem classification_V5 (q : V5 → QZ) (hq : IsFiniteMetricGroup q) :
    Iso5 q qH ∨ Iso5 q qA := by
  obtain ⟨a, b, c, hqeq⟩ := exists_coeffs_of_finiteMetricGroup q hq
  have hpolar_eq : ∀ x y : V5, polar q x y = polar (qPoly a b c) x y := by
    intro x y
    simp only [polar, hqeq x, hqeq y, hqeq (x + y)]
  have hnd_poly : IsNonDegenerate (qPoly a b c) := by
    intro x hx
    apply hq.2 x
    intro y
    rw [hpolar_eq]
    exact hx y
  have hdet : 4 * a * c - b ^ 2 ≠ 0 := (isNonDegenerate_qPoly_iff a b c).mp hnd_poly
  have hqiso : Iso5 q (qPoly a b c) :=
    ⟨AddEquiv.refl V5, fun x => by simpa using hqeq x⟩
  rcases classification_qPoly a b c hdet with h | h
  · exact Or.inl (iso5_trans hqiso h)
  · exact Or.inr (iso5_trans hqiso h)

/-! ## Anisotropy of `qA` and metabolicity of `qH` -/

lemma qA_eq_zero_iff (x : V5) : qA x = 0 ↔ x = 0 := by
  unfold qA qPoly
  rw [Q5_eq_zero_iff]
  revert x
  decide

lemma qH_iso_vector : qH (2, 1) = 0 := by
  unfold qH qPoly
  rw [Q5_eq_zero_iff]
  decide

lemma not_iso_qA_qH : ¬ Iso5 qA qH := by
  rintro ⟨e, he⟩
  have h0 : qA (e (2, 1)) = 0 := by
    rw [he (2, 1)]
    exact qH_iso_vector
  have he0 : e (2, 1) = 0 := (qA_eq_zero_iff _).mp h0
  have hx0 : ((2, 1) : V5) = 0 := by
    apply e.injective
    rw [he0, map_zero]
  exact absurd hx0 (by decide : ((2, 1) : V5) ≠ 0)

lemma not_iso_qH_qA : ¬ Iso5 qH qA := fun h => not_iso_qA_qH (iso5_symm h)

/-- The line `{(2t, t)}` in `(ZMod 5)^2`. -/
def Lh : AddSubgroup V5 where
  carrier := {x : V5 | x.1 = 2 * x.2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Prod.fst_add, Prod.snd_add, hx, hy]
    ring
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Prod.fst_neg, Prod.snd_neg, hx]
    ring

lemma isLagrangian_qH : IsLagrangian qH Lh := by
  constructor
  · intro x hx
    have hx1 : x.1 = 2 * x.2 := hx
    unfold qH qPoly
    rw [Q5_eq_zero_iff]
    have hone : ∀ z : V5, z.1 = 2 * z.2 → z.1 ^ 2 + z.2 ^ 2 = 0 := by decide
    simpa using hone x hx1
  · intro x hx
    have h := hx (2, 1) (by show (2 : ZMod 5) = 2 * 1; decide)
    unfold qH at h
    rw [polar_qPoly, Q5_eq_zero_iff] at h
    show x.1 = 2 * x.2
    have hmem : ∀ z : V5,
        2 * 1 * z.1 * 2 + 0 * (z.1 * 1 + z.2 * 2) + 2 * 1 * z.2 * 1 = 0 → z.1 = 2 * z.2 := by
      decide
    exact hmem x h

/-- A form on `(ZMod 5)^2` is metabolic if it admits a Lagrangian. -/
def IsMetabolic5 (q : V5 → QZ) : Prop := ∃ L : AddSubgroup V5, IsLagrangian q L

lemma metabolic_qH : IsMetabolic5 qH := ⟨Lh, isLagrangian_qH⟩

lemma not_metabolic_qA : ¬ IsMetabolic5 qA := by
  rintro ⟨L, hL⟩
  have hmem : ((1, 0) : V5) ∈ L := by
    apply hL.2 (1, 0)
    intro y hy
    have hy0 : y = 0 := (qA_eq_zero_iff y).mp (hL.1 y hy)
    rw [hy0]
    exact (isQuadraticForm_qPoly 1 0 2).polar_zero_right (1, 0)
  have hq0 : qA (1, 0) = 0 := hL.1 (1, 0) hmem
  have hzero : ((1, 0) : V5) = 0 := (qA_eq_zero_iff _).mp hq0
  exact absurd hzero (by decide : ((1, 0) : V5) ≠ 0)

/-! ## One-dimensional forms on `ZMod 5` and the order-5 Witt certificate -/

noncomputable def q1d (u : ZMod 5) (x : ZMod 5) : QZ := Q5 (u * x ^ 2)

noncomputable def qOne : ZMod 5 → QZ := q1d 1
noncomputable def qTwo : ZMod 5 → QZ := q1d 2

lemma polar_q1d (u x y : ZMod 5) : polar (q1d u) x y = Q5 (2 * u * x * y) := by
  simp only [polar, q1d]
  rw [← Q5_sub, ← Q5_sub]
  congr 1
  ring

lemma isQuadraticForm_q1d (u : ZMod 5) : IsQuadraticForm (q1d u) where
  map_zero := by simp [q1d, Q5_zero]
  map_neg := by
    intro x
    simp [q1d, neg_sq]
  polar_add_left := by
    intro x y z
    rw [polar_q1d, polar_q1d, polar_q1d, ← Q5_add]
    congr 1
    ring
  polar_add_right := by
    intro x y z
    rw [polar_q1d, polar_q1d, polar_q1d, ← Q5_add]
    congr 1
    ring

lemma isNonDegenerate_q1d {u : ZMod 5} (hu : u ≠ 0) : IsNonDegenerate (q1d u) := by
  intro x hx
  have h := hx 1
  rw [polar_q1d, Q5_eq_zero_iff] at h
  simp only [mul_one] at h
  rcases mul_eq_zero.mp h with h2 | hx0
  · exact absurd h2 (mul_ne_zero (by decide : (2 : ZMod 5) ≠ 0) hu)
  · exact hx0

lemma isFiniteMetricGroup_q1d {u : ZMod 5} (hu : u ≠ 0) :
    IsFiniteMetricGroup (q1d u) :=
  ⟨isQuadraticForm_q1d u, isNonDegenerate_q1d hu⟩

lemma Q5_inj {a b : ZMod 5} (h : Q5 a = Q5 b) : a = b := by
  have hsub : Q5 (a - b) = 0 := by
    rw [Q5_sub, h, sub_self]
  exact sub_eq_zero.mp ((Q5_eq_zero_iff (a - b)).mp hsub)

noncomputable def mulEquiv5 (s : ZMod 5) (hs : s ≠ 0) : ZMod 5 ≃+ ZMod 5 where
  toFun x := s * x
  invFun x := s⁻¹ * x
  left_inv x := by
    change s⁻¹ * (s * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  right_inv x := by
    change s * (s⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  map_add' x y := by
    show s * (x + y) = s * x + s * y
    ring

lemma iso_q1d_scale (u α s : ZMod 5) (hs : s ≠ 0) (huα : u * s ^ 2 = α) :
    Iso5 (q1d u) (q1d α) := by
  refine ⟨mulEquiv5 s hs, fun x => ?_⟩
  unfold q1d
  change Q5 (u * (s * x) ^ 2) = Q5 (α * x ^ 2)
  congr 1
  linear_combination (x ^ 2) * huα

lemma q1d_eq_zero_iff {u : ZMod 5} (hu : u ≠ 0) (x : ZMod 5) :
    q1d u x = 0 ↔ x = 0 := by
  unfold q1d
  rw [Q5_eq_zero_iff]
  constructor
  · intro h
    have hx2 : x ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hu
    have hxx : x * x = 0 := by simpa [sq] using hx2
    exact (mul_eq_zero.mp hxx).elim id id
  · intro h
    simp [h]

/-- Every non-degenerate 1-dimensional form on `ZMod 5` is isometric to
`x ↦ x²/5` or `x ↦ 2x²/5`. -/
theorem classification_zmod5 (q : ZMod 5 → QZ) (hq : IsFiniteMetricGroup q) :
    Iso5 q qOne ∨ Iso5 q qTwo := by
  obtain ⟨hform, hnd⟩ := hq
  have hpolar5 : ∀ x y : ZMod 5, (5 : ℕ) • polar q x y = 0 := by
    intro x y
    have hx5 : (5 : ℕ) • x = 0 := by
      rw [nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
    rw [← hform.polar_nsmul_left 5 x y, hx5, hform.polar_zero_left]
  have hq5 : ∀ x : ZMod 5, (5 : ℕ) • q x = 0 := by
    intro x
    have hx5 : (5 : ℕ) • x = 0 := by
      rw [nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
    have h25 : (25 : ℕ) • q x = 0 := by
      have h := hform.q_nsmul 5 x
      rw [hx5, hform.map_zero] at h
      exact h.symm
    have h10 : (10 : ℕ) • q x = 0 := by
      have h := hpolar5 x x
      rw [hform.polar_self, ← mul_nsmul] at h
      norm_num at h
      exact h
    have hdvd : addOrderOf (q x) ∣ 5 := by
      have h1 : addOrderOf (q x) ∣ 25 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h25
      have h2 : addOrderOf (q x) ∣ 10 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h10
      have h12 := Nat.dvd_gcd h1 h2
      norm_num at h12
      exact h12
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp hdvd
  obtain ⟨u, hu⟩ := QZ_five_torsion_repr (q 1) (hq5 1)
  have hq_u : ∀ x : ZMod 5, q x = q1d u x := by
    intro x
    let n : ℕ := x.val
    have hx : x = n • (1 : ZMod 5) := by
      rw [nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_zmod_val x).symm
    have hqx : q x = (n ^ 2 : ℕ) • q 1 := by
      rw [hx, hform.q_nsmul]
    rw [hqx, hu.symm]
    unfold q1d
    rw [Q5_nsmul_eq]
    congr 1
    have hx1 : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val x
    show ((n ^ 2 : ℕ) : ZMod 5) * u = u * x ^ 2
    rw [show ((n ^ 2 : ℕ) : ZMod 5) = (n : ZMod 5) ^ 2 by push_cast; ring]
    rw [show (n : ZMod 5) = x from hx1]
    ring
  have hu0 : u ≠ 0 := by
    intro hu0
    have hq1 : q 1 = 0 := by
      rw [hq_u 1]
      simp [q1d, hu0, Q5_zero]
    have hrad : ∀ y : ZMod 5, polar q 1 y = 0 := by
      intro y
      simp only [polar]
      rw [hq_u (1 + y), hq_u 1, hq_u y]
      simp [q1d, hu0, Q5_zero]
    exact absurd (hnd 1 hrad) (by decide : (1 : ZMod 5) ≠ 0)
  obtain ⟨α, hα12, s, hs, huα⟩ := scale_sq_class u hu0
  have hqiso : Iso5 q (q1d u) :=
    ⟨AddEquiv.refl (ZMod 5), fun x => by simpa using hq_u x⟩
  have hiso : Iso5 (q1d u) (q1d α) := iso_q1d_scale u α s hs huα
  rcases hα12 with rfl | rfl
  · exact Or.inl (by simpa [qOne] using iso5_trans hqiso hiso)
  · exact Or.inr (by simpa [qTwo] using iso5_trans hqiso hiso)

lemma not_iso_qOne_qTwo : ¬ Iso5 qOne qTwo := by
  rintro ⟨e, he⟩
  have h := he 1
  simp only [qOne, qTwo, q1d, one_mul, mul_one] at h
  have hs : (e 1) ^ 2 = (2 : ZMod 5) := Q5_inj h
  have hno : ∀ s : ZMod 5, s ^ 2 ≠ 2 := by decide
  exact hno (e 1) hs

/-- Bundled order-5 certificate for the level-1 part of Paper A §2's
`W_phi(5) ≅ (Z/2)^2`: `qOne`, `qTwo` are anisotropic and non-isometric, their
doubles are metabolic (`qOne² ≅ qH`, `qTwo² ≅ qH`), and their sum `qA` is
anisotropic (hence a nonzero class). -/
theorem witt_five_certificate :
    IsFiniteMetricGroup qH ∧ IsFiniteMetricGroup qA ∧
    IsMetabolic5 qH ∧ ¬ IsMetabolic5 qA ∧
    (∀ x : V5, qA x = 0 ↔ x = 0) ∧
    ¬ Iso5 qH qA ∧
    Iso5 (qPoly (2 : ZMod 5) 0 2) qH ∧
    IsFiniteMetricGroup qOne ∧ IsFiniteMetricGroup qTwo ∧
    ¬ Iso5 qOne qTwo ∧
    (∀ x : ZMod 5, qOne x = 0 ↔ x = 0) ∧
    (∀ x : ZMod 5, qTwo x = 0 ↔ x = 0) :=
  ⟨isFiniteMetricGroup_qH, isFiniteMetricGroup_qA, metabolic_qH, not_metabolic_qA,
    qA_eq_zero_iff, not_iso_qH_qA, iso_diag_22,
    isFiniteMetricGroup_q1d (by decide : (1 : ZMod 5) ≠ 0),
    isFiniteMetricGroup_q1d (by decide : (2 : ZMod 5) ≠ 0),
    not_iso_qOne_qTwo, q1d_eq_zero_iff (by decide : (1 : ZMod 5) ≠ 0),
    q1d_eq_zero_iff (by decide : (2 : ZMod 5) ≠ 0)⟩

end PaperA

#print axioms PaperA.polar_qPoly
#print axioms PaperA.isQuadraticForm_qPoly
#print axioms PaperA.isNonDegenerate_qPoly_iff
#print axioms PaperA.exists_coeffs_of_finiteMetricGroup
#print axioms PaperA.classification_V5
#print axioms PaperA.classification_qPoly
#print axioms PaperA.qA_eq_zero_iff
#print axioms PaperA.isLagrangian_qH
#print axioms PaperA.not_metabolic_qA
#print axioms PaperA.not_iso_qH_qA
#print axioms PaperA.classification_zmod5
#print axioms PaperA.not_iso_qOne_qTwo
#print axioms PaperA.witt_five_certificate
