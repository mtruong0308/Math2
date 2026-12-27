import Mathlib

/-!
# Paper A: errata witnesses at HEAD

Self-contained Lean 4 formalisation (import Mathlib only) of two finite
statements recorded as errata in `results/lean/paperAB-lean-audit.md`, against
`results/tex/signature-mod8.tex`:

1. **Metric isometry group of `E_2 = ((Z/4)^2, xy/4)` has order 4.**
   `card_metricIsom_E2` proves
   `Fintype.card {e : E2 ≃+ E2 // ∀ x, qE2 (e x) = qE2 x} = 4`, with the
   explicit classification `metricIsom_E2_classification`: the four isometries
   are `id`, `-id`, the coordinate swap and its negative.  Separately
   `card_GL2_ZMod4` proves `|GL_2(Z/4)| = 96`.  Thus the paper's displayed
   `|Aut(E_2)| = 96` is the order of `GL_2(Z/4)`, while the metric isometry
   group has order 4.

2. **The §7 matrix `[[2,3],[3,6]] mod 8` is an isometry of quadratic forms.**
   With `C_3(t) = (Z/8, t x^2/16)` (`Cform 3 t`), `matC3Equiv` is the
   additive automorphism `v ↦ (2 v₁ + 3 v₂, 3 v₁ + 6 v₂)` of `(Z/8)^2` and
   `C3_matrix_isometry` proves
   `(C_3(5) ⊕ C_3(5))(M v) = (C_3(1) ⊕ C_3(1))(v)` for every `v`.  Hence
   `isometric_C3_one_sq_C3_five_sq_matrix`:
   `C_3(1)^2 ≅ C_3(5)^2`.  The individual blocks are not isometric
   (`not_isometric_Cform_3_1_3_5`).
-/

open scoped BigOperators

namespace PaperA

/-! ## Elementary API for finite metric groups

Definitions copied verbatim from `results/lean/PaperA_Q5LagrExt.lean` /
`results/lean/PaperA_Core.lean`. -/

/-- The circle group `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The polar form `b(x,y) = q(x+y) - q(x) - q(y)` of a quadratic form. -/
def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ :=
  q (x + y) - q x - q y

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

/-- Orthogonal sum of two quadratic forms on `A × B`. -/
def orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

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

/-- Equality in `QZ` of dyadic rationals with denominator `2^K`. -/
lemma QZ.coe_div_two_pow_eq_iff {K : ℕ} {a b : ℤ} :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (2 ^ K)) = (b : ZMod (2 ^ K)) := by
  have hcast : ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K (by norm_num))

/-- Addition of dyadic rationals with a common denominator `2^K`. -/
lemma QZ.coe_div_add2' (K : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) + ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-! ## 1. The metric isometry group of `E_2 = ((Z/4)^2, xy/4)` -/

section E2Section

/-- The underlying group `(Z/4)^2` of `E_2`. -/
abbrev E2 := ZMod 4 × ZMod 4

/-- The quadratic form `q(x,y) = xy/4` on `(Z/4)^2`. -/
noncomputable def qE2 (x : E2) : QZ :=
  ((((((x.1 * x.2).val : ℕ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ)

lemma intCast_val_zmod4 (z : ZMod 4) : (((z.val : ℤ)) : ZMod 4) = z := by
  simpa using ZMod.natCast_zmod_val z

lemma qE2_div_eq_zero_iff (a : ℤ) :
    ((((a : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) = 0) ↔ ((a : ZMod 4) = 0) := by
  have h0 : ((((0 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) = 0 := by simp
  rw [← h0]
  exact QZ.coe_div_eq_iff (n := 4) (a := a) (b := 0) (by norm_num)

/-- The polar form of `E_2`: `b((x1,x2),(y1,y2)) = (x1 y2 + x2 y1)/4`. -/
lemma polar_qE2 (x y : E2) :
    polar qE2 x y =
      ((((((x.1 * y.2 + x.2 * y.1).val : ℕ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) := by
  have h1 : polar qE2 x y =
      ((((((((x + y).1 * (x + y).2).val : ℕ) : ℤ)
        - (((x.1 * x.2).val : ℕ) : ℤ)
        - (((y.1 * y.2).val : ℕ) : ℤ)) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) := by
    simp only [polar, qE2]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  rw [h1]
  simp only [← Int.cast_sub]
  rw [QZ.coe_div_eq_iff (n := 4) (by norm_num)]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma qE2_frac_add (a b : ℤ) :
    ((((a : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) + (((b : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ))
      = ((((a + b : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : QZ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- Equality of values of `qE2` is congruence of the products mod 4. -/
lemma qE2_eq_iff (x y : E2) : qE2 x = qE2 y ↔ x.1 * x.2 = y.1 * y.2 := by
  simp only [qE2]
  rw [QZ.coe_div_eq_iff (n := 4) (by norm_num)]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `qE2 x + qE2 y = 0` iff the ZMod-4 product sum vanishes. -/
lemma qE2_add_eq_zero_iff (x y : E2) :
    qE2 x + qE2 y = 0 ↔ x.1 * x.2 + y.1 * y.2 = 0 := by
  have h1 : qE2 x + qE2 y =
      ((((((((x.1 * x.2).val : ℕ) : ℤ) + (((y.1 * y.2).val : ℕ) : ℤ)) : ℤ) : ℝ) /
        ((4 : ℕ) : ℝ) : ℝ) : QZ) := by
    simp only [qE2]
    rw [qE2_frac_add]
  rw [h1, qE2_div_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma isQuadraticForm_qE2 : IsQuadraticForm qE2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [qE2]
  · intro x
    simp only [qE2]
    rw [QZ.coe_div_eq_iff (n := 4) (by norm_num)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  · intro x y z
    rw [polar_qE2 (x + y) z, polar_qE2 x z, polar_qE2 y z, qE2_frac_add]
    rw [QZ.coe_div_eq_iff (n := 4) (by norm_num)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  · intro x y z
    rw [polar_qE2 x (y + z), polar_qE2 x y, polar_qE2 x z, qE2_frac_add]
    rw [QZ.coe_div_eq_iff (n := 4) (by norm_num)]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [Prod.fst_add, Prod.snd_add]
    ring

lemma isNonDegenerate_qE2 : IsNonDegenerate qE2 := by
  intro x hx
  have h1 : polar qE2 x (1, 0) = 0 := hx (1, 0)
  have h2 : polar qE2 x (0, 1) = 0 := hx (0, 1)
  rw [polar_qE2] at h1 h2
  have hx2 : x.2 = 0 := by
    have h1z : ((x.1 * 0 + x.2 * 1 : ZMod 4)) = 0 := by
      have h1' := (qE2_div_eq_zero_iff (((x.1 * 0 + x.2 * 1).val : ℕ) : ℤ)).mp h1
      rw [intCast_val_zmod4] at h1'
      exact h1'
    simpa using h1z
  have hx1 : x.1 = 0 := by
    have h2z : ((x.1 * 1 + x.2 * 0 : ZMod 4)) = 0 := by
      have h2' := (qE2_div_eq_zero_iff (((x.1 * 1 + x.2 * 0).val : ℕ) : ℤ)).mp h2
      rw [intCast_val_zmod4] at h2'
      exact h2'
    simpa using h2z
  exact Prod.ext hx1 hx2

lemma isFiniteMetricGroup_qE2 : IsFiniteMetricGroup qE2 :=
  ⟨isQuadraticForm_qE2, isNonDegenerate_qE2⟩

/-- Matrix form of an additive automorphism of `E_2`. -/
lemma addEquiv_matrix_form (e : E2 ≃+ E2) (x : E2) :
    e x = (x.1 * (e (1, 0)).1 + x.2 * (e (0, 1)).1,
           x.1 * (e (1, 0)).2 + x.2 * (e (0, 1)).2) := by
  set p : E2 := e (1, 0)
  set q : E2 := e (0, 1)
  have hxdecomp : x = (x.1.val • ((1, 0) : E2)) + (x.2.val • ((0, 1) : E2)) := by
    ext
    · simp [nsmul_eq_mul]
    · simp [nsmul_eq_mul]
  have hx_eq : e x = e ((x.1.val • ((1, 0) : E2)) + (x.2.val • ((0, 1) : E2))) := by
    conv_lhs => rw [hxdecomp]
  calc e x = e ((x.1.val • ((1, 0) : E2)) + (x.2.val • ((0, 1) : E2))) := hx_eq
    _ = e (x.1.val • ((1, 0) : E2)) + e (x.2.val • ((0, 1) : E2)) := by rw [map_add]
    _ = x.1.val • p + x.2.val • q := by rw [map_nsmul, map_nsmul]
    _ = (x.1 * p.1 + x.2 * q.1, x.1 * p.2 + x.2 * q.2) := by
        ext
        · simp [nsmul_eq_mul]
        · simp [nsmul_eq_mul]

/-- Matrix condition for a quadratic-form isometry of `E_2`. -/
lemma isometryE2_matrix_iff (p1 p2 q1 q2 : ZMod 4) :
    (p1 * p2 = 0 ∧ q1 * q2 = 0 ∧ p1 * q2 + q1 * p2 = 1) ↔
      (p1 = 1 ∧ p2 = 0 ∧ q1 = 0 ∧ q2 = 1) ∨
      (p1 = 3 ∧ p2 = 0 ∧ q1 = 0 ∧ q2 = 3) ∨
      (p1 = 0 ∧ p2 = 1 ∧ q1 = 1 ∧ q2 = 0) ∨
      (p1 = 0 ∧ p2 = 3 ∧ q1 = 3 ∧ q2 = 0) := by
  revert p1 p2 q1 q2
  decide

/-- The identity isometry of `E_2`. -/
def idE2 : E2 ≃+ E2 := AddEquiv.refl E2

/-- Negation `x ↦ -x` of `E_2`. -/
def negIdE2 : E2 ≃+ E2 where
  toFun x := -x
  invFun x := -x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]

/-- Coordinate swap `(x,y) ↦ (y,x)` of `E_2`. -/
def swapE2 : E2 ≃+ E2 where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The negative swap `(x,y) ↦ (-y,-x)` of `E_2`. -/
def negSwapE2 : E2 ≃+ E2 where
  toFun x := (-x.2, -x.1)
  invFun x := (-x.2, -x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]

lemma idE2_isometry : ∀ x, qE2 (idE2 x) = qE2 x := fun _ => rfl

lemma negIdE2_isometry : ∀ x, qE2 (negIdE2 x) = qE2 x := by
  intro x
  rw [qE2_eq_iff]
  change (-x).1 * (-x).2 = x.1 * x.2
  rw [Prod.fst_neg, Prod.snd_neg]
  ring

lemma swapE2_isometry : ∀ x, qE2 (swapE2 x) = qE2 x := by
  intro x
  rw [qE2_eq_iff]
  change x.2 * x.1 = x.1 * x.2
  ring

lemma negSwapE2_isometry : ∀ x, qE2 (negSwapE2 x) = qE2 x := by
  intro x
  rw [qE2_eq_iff]
  change (-x.2) * (-x.1) = x.1 * x.2
  ring

/-- Classification of the metric isometries of `E_2`: they are exactly
`±id` and `±swap`. -/
theorem metricIsom_E2_classification (e : E2 ≃+ E2) :
    (∀ x, qE2 (e x) = qE2 x) ↔
      e = idE2 ∨ e = negIdE2 ∨ e = swapE2 ∨ e = negSwapE2 := by
  constructor
  · intro he
    set p1 := (e (1, 0)).1
    set p2 := (e (1, 0)).2
    set q1 := (e (0, 1)).1
    set q2 := (e (0, 1)).2
    have h10 : e (1, 0) = (p1, p2) := rfl
    have h01 : e (0, 1) = (q1, q2) := rfl
    have hp : p1 * p2 = 0 := by
      have h : qE2 (p1, p2) = 0 := by
        have h' := he (1, 0)
        rw [h10] at h'
        simpa [qE2] using h'
      have h2 := (qE2_eq_iff (p1, p2) (0, 0)).mp (by simpa [qE2] using h)
      simpa using h2
    have hq : q1 * q2 = 0 := by
      have h : qE2 (q1, q2) = 0 := by
        have h' := he (0, 1)
        rw [h01] at h'
        simpa [qE2] using h'
      have h2 := (qE2_eq_iff (q1, q2) (0, 0)).mp (by simpa [qE2] using h)
      simpa using h2
    have hpq : p1 * q2 + q1 * p2 = 1 := by
      have hsum : qE2 (p1 + q1, p2 + q2) = qE2 (1, 1) := by
        have h := he ((1, 1) : E2)
        have he11 : e (1, 1) = (p1 + q1, p2 + q2) := by
          have hsplit : ((1 : ZMod 4), (1 : ZMod 4)) = ((1, 0) : E2) + ((0, 1) : E2) := by
            ext <;> simp
          rw [hsplit, map_add]
          simp [h10, h01]
        rwa [he11] at h
      have h2 := (qE2_eq_iff (p1 + q1, p2 + q2) (1, 1)).mp hsum
      have hexp : (p1 + q1) * (p2 + q2) = p1 * p2 + (p1 * q2 + q1 * p2) + q1 * q2 := by ring
      rw [hexp, hp, hq] at h2
      simpa using h2
    have hm := (isometryE2_matrix_iff p1 p2 q1 q2).mp ⟨hp, hq, hpq⟩
    have h3 : (3 : ZMod 4) = -1 := by decide
    rcases hm with ⟨h1, h2, h3', h4⟩ | ⟨h1, h2, h3', h4⟩ |
        ⟨h1, h2, h3', h4⟩ | ⟨h1, h2, h3', h4⟩
    · left
      apply AddEquiv.ext
      intro x
      rw [addEquiv_matrix_form e x, h10, h01, h1, h2, h3', h4]
      ext <;> simp [idE2]
    · right; left
      apply AddEquiv.ext
      intro x
      rw [addEquiv_matrix_form e x, h10, h01, h1, h2, h3', h4]
      ext <;> simp [negIdE2, h3]
    · right; right; left
      apply AddEquiv.ext
      intro x
      rw [addEquiv_matrix_form e x, h10, h01, h1, h2, h3', h4]
      ext <;> simp [swapE2]
    · right; right; right
      apply AddEquiv.ext
      intro x
      rw [addEquiv_matrix_form e x, h10, h01, h1, h2, h3', h4]
      ext <;> simp [negSwapE2, h3]
  · rintro (rfl | rfl | rfl | rfl)
    · exact idE2_isometry
    · exact negIdE2_isometry
    · exact swapE2_isometry
    · exact negSwapE2_isometry

/-- The metric isometry group of `E_2 = ((Z/4)^2, xy/4)` has order `4`. -/
theorem card_metricIsom_E2 :
    Fintype.card { e : E2 ≃+ E2 // ∀ x, qE2 (e x) = qE2 x } = 4 := by
  classical
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter (fun e : E2 ≃+ E2 => ∀ x, qE2 (e x) = qE2 x))
      = {idE2, negIdE2, swapE2, negSwapE2} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact metricIsom_E2_classification e
  rw [hset]
  have d1 : idE2 ∉ ({negIdE2, swapE2, negSwapE2} : Finset (E2 ≃+ E2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; have h' := congrArg (fun e : E2 ≃+ E2 => e (1, 0)) h; revert h'; decide)
  have d2 : negIdE2 ∉ ({swapE2, negSwapE2} : Finset (E2 ≃+ E2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;>
      (intro h; have h' := congrArg (fun e : E2 ≃+ E2 => e (1, 0)) h; revert h'; decide)
  have d3 : swapE2 ∉ ({negSwapE2} : Finset (E2 ≃+ E2)) := by
    simp only [Finset.mem_singleton]
    intro h
    have h' := congrArg (fun e : E2 ≃+ E2 => e (1, 0)) h
    revert h'
    decide
  rw [Finset.card_insert_of_notMem d1, Finset.card_insert_of_notMem d2,
    Finset.card_insert_of_notMem d3, Finset.card_singleton]

end E2Section

/-! ## 2. The order of `GL_2(Z/4)` -/

section GL2Section

/-- The units of `ZMod 4` are `1` and `3`. -/
lemma zmod4_isUnit_iff (x : ZMod 4) : IsUnit x ↔ x = 1 ∨ x = 3 := by
  revert x
  decide

/-- The general linear group `GL_2(Z/4)` has order `96`. -/
theorem card_GL2_ZMod4 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) = 96 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let eGL : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4) ≃
      { M : Matrix (Fin 2) (Fin 2) (ZMod 4) // M.det = 1 ∨ M.det = 3 } :=
  { toFun := fun A => ⟨(A : Matrix (Fin 2) (Fin 2) (ZMod 4)), by
      have hA : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod 4)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
      exact (zmod4_isUnit_iff _).mp hA⟩
    invFun := fun M => by
      have hM : IsUnit M.1.det := (zmod4_isUnit_iff _).mpr M.2
      exact ((Matrix.isUnit_iff_isUnit_det _).mpr hM).unit
    left_inv := by
      intro A
      apply Units.ext
      simp
    right_inv := by
      intro M
      apply Subtype.ext
      simp }
  rw [Fintype.card_congr eGL]
  rw [Fintype.card_subtype]
  have hcard : (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod 4) =>
      M.det = 1 ∨ M.det = 3)).card = 96 := by
    decide +kernel
  exact hcard

end GL2Section

/-! ## 3. The §7 matrix `[[2,3],[3,6]] mod 8` is an isometry of quadratic forms -/

section C3Section

/-- The 2-primary Wall block `C_r(t) = (Z/2^r, t x^2 / 2^{r+1})`
(verbatim from `PaperA_HigherBlocks.lean`). -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)

/-- The matrix `[[2,3],[3,6]] mod 8` as an additive automorphism of `(Z/8)^2`,
with inverse `[[2,7],[7,6]] mod 8`. -/
noncomputable def matC3Equiv : (ZMod 8 × ZMod 8) ≃+ (ZMod 8 × ZMod 8) where
  toFun p := (2 * p.1 + 3 * p.2, 3 * p.1 + 6 * p.2)
  invFun q := (2 * q.1 + 7 * q.2, 7 * q.1 + 6 * q.2)
  left_inv p := by ext <;> decide +revert
  right_inv q := by ext <;> decide +revert
  map_add' p q := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- **The §7 matrix is an isometry of quadratic forms**:
`(C_3(5) ⊕ C_3(5))(M p) = (C_3(1) ⊕ C_3(1))(p)` for every `p ∈ (Z/8)^2`. -/
theorem C3_matrix_isometry (p : ZMod 8 × ZMod 8) :
    orth (Cform 3 5) (Cform 3 5) (matC3Equiv p) = orth (Cform 3 1) (Cform 3 1) p := by
  let D : ZMod 8 × ZMod 8 → ℤ := fun p =>
    5 * ((((2 * p.1 + 3 * p.2).val : ℤ)) ^ 2 + (((3 * p.1 + 6 * p.2).val : ℤ)) ^ 2)
      - (((p.1.val : ℤ)) ^ 2 + ((p.2.val : ℤ)) ^ 2)
  have hmod : ∀ p : ZMod 8 × ZMod 8, D p % 16 = 0 := by decide +revert
  have hd : (16 : ℤ) ∣ D p := (Int.dvd_iff_emod_eq_zero).mpr (hmod p)
  obtain ⟨m, hm⟩ := hd
  have he1 : (matC3Equiv p).1 = 2 * p.1 + 3 * p.2 := rfl
  have he2 : (matC3Equiv p).2 = 3 * p.1 + 6 * p.2 := rfl
  unfold orth Cform
  rw [he1, he2]
  rw [QZ.coe_div_add2' (K := 4), QZ.coe_div_add2' (K := 4)]
  rw [QZ.coe_eq_iff]
  refine ⟨m, ?_⟩
  have hmR : ((D p : ℤ) : ℝ) = 16 * (m : ℝ) := by exact_mod_cast hm
  simp only [D] at hmR ⊢
  push_cast at hmR ⊢
  field_simp
  linarith

/-- **The §7 matrix gives `C_3(1)^2 ≅ C_3(5)^2`.** -/
theorem isometric_C3_one_sq_C3_five_sq_matrix :
    Isometric (orth (Cform 3 1) (Cform 3 1)) (orth (Cform 3 5) (Cform 3 5)) :=
  ⟨matC3Equiv, C3_matrix_isometry⟩

/-- Any additive automorphism of `ZMod 8` is multiplication by its value at `1`. -/
lemma zmod8_addEquiv_apply (e : ZMod 8 ≃+ ZMod 8) (x : ZMod 8) :
    e x = x * e 1 := by
  have hx : ((x.val : ℕ) : ZMod 8) = x := ZMod.natCast_zmod_val x
  have h1 : x = (x.val : ℕ) • (1 : ZMod 8) := by
    rw [nsmul_eq_mul, mul_one, hx]
  calc e x = e ((x.val : ℕ) • (1 : ZMod 8)) := by rw [← h1]
    _ = (x.val : ℕ) • e (1 : ZMod 8) := by rw [map_nsmul]
    _ = ((x.val : ℕ) : ZMod 8) * e 1 := by rw [nsmul_eq_mul]
    _ = x * e 1 := by rw [ZMod.natCast_zmod_val]

lemma zmod8_odd_cases (u : ZMod 8) (h : 4 * u ≠ 0) :
    u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := by
  revert u
  decide

lemma five_mul_sq_ne_one_mod16 (u : ZMod 8)
    (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7) :
    (5 * (u.val : ℤ) ^ 2) % 16 ≠ 1 % 16 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

/-- The individual blocks `C_3(1)` and `C_3(5)` are not isometric. -/
theorem not_isometric_Cform_3_1_3_5 :
    ¬ Isometric (Cform 3 1) (Cform 3 5) := by
  rintro ⟨e, he⟩
  set u : ZMod 8 := e 1 with hu
  have he_apply : ∀ x : ZMod 8, e x = x * u := zmod8_addEquiv_apply e
  have h4u : 4 * u ≠ 0 := by
    intro h
    have h40 : e 4 = e 0 := by
      rw [he_apply 4, he_apply 0, h]
      simp
    have h40' : (4 : ZMod 8) = 0 := e.injective h40
    revert h40'
    decide
  have hu_odd : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := zmod8_odd_cases u h4u
  have h1 := he 1
  rw [show e 1 = u from rfl] at h1
  simp only [Cform] at h1
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)] at h1
  have hv : ((1 : ZMod 8).val : ℤ) = 1 := by decide
  rw [hv] at h1
  have h1' : ((5 * (u.val : ℤ) ^ 2 : ℤ) : ZMod 16) = ((1 : ℤ) : ZMod 16) := by
    simpa using h1
  have h1mod : (5 * (u.val : ℤ) ^ 2) % 16 = 1 % 16 :=
    (ZMod.intCast_eq_intCast_iff' (5 * (u.val : ℤ) ^ 2) 1 16).mp h1'
  exact five_mul_sq_ne_one_mod16 u hu_odd h1mod

end C3Section

/-! ## Combined erratum statements -/

/-- The two Paper A errata witnesses: the metric isometry group of `E_2` has
order `4` (not `96`), and `|GL_2(Z/4)| = 96`. -/
theorem E2_erratum :
    Fintype.card { e : E2 ≃+ E2 // ∀ x, qE2 (e x) = qE2 x } = 4 ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) = 96 :=
  ⟨card_metricIsom_E2, card_GL2_ZMod4⟩

/-- The §7 matrix `[[2,3],[3,6]] mod 8` is an isometry of the quadratic forms
`C_3(1)^2 ≅ C_3(5)^2`, while `C_3(1)` and `C_3(5)` are not isometric. -/
theorem C3_matrix_erratum :
    Isometric (orth (Cform 3 1) (Cform 3 1)) (orth (Cform 3 5) (Cform 3 5)) ∧
      ¬ Isometric (Cform 3 1) (Cform 3 5) :=
  ⟨isometric_C3_one_sq_C3_five_sq_matrix, not_isometric_Cform_3_1_3_5⟩

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.card_metricIsom_E2
#print axioms PaperA.metricIsom_E2_classification
#print axioms PaperA.card_GL2_ZMod4
#print axioms PaperA.C3_matrix_isometry
#print axioms PaperA.isometric_C3_one_sq_C3_five_sq_matrix
#print axioms PaperA.not_isometric_Cform_3_1_3_5
#print axioms PaperA.E2_erratum
#print axioms PaperA.C3_matrix_erratum
