import Mathlib

open Matrix

set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace PaperA


abbrev QZ := AddCircle (1 : ℝ)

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

/-- The additive character `b(x, ·)` attached to a fixed `x`. -/
def polarHom (q : A → QZ) (h : IsQuadraticForm q) (x : A) : A →+ QZ where
  toFun := fun y => polar q x y
  map_zero' := h.polar_zero_right x
  map_add' := h.polar_add_right x

end Quadratic

noncomputable def cyclicForm (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) : QZ :=
  (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ)

@[simp] lemma cyclicForm_zero (p k : ℕ) (u : ℤ) : cyclicForm p k u 0 = 0 := by
  unfold cyclicForm
  simp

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

/-- The pol` of `cyclicForm p k u` is `2 u x y / p^k`. -/
lemma polar_cyclicForm (p k : ℕ) (hp : p.Prime) (u : ℤ) (x y : ZMod (p ^ k)) :
    polar (cyclicForm p k u) x y =
      (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hnR : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  -- representative bookkeeping
  have hS0 : (x + y).val = (x.val + y.val) % (p ^ k) := ZMod.val_add x y
  have hdm : (p ^ k) * ((x.val + y.val) / (p ^ k)) + (x.val + y.val) % (p ^ k) = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) (p ^ k)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ)
      - ((x.val + y.val) / (p ^ k) : ℕ) * (p ^ k : ℤ) := by
    have hval : (x + y).val + (p ^ k) * ((x.val + y.val) / (p ^ k)) = x.val + y.val := by
      rw [hS0, add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + (p ^ k : ℤ) * (((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
        = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    linarith
  -- reduce to the integer identity
  have h1 : polar (cyclicForm p k u) x y =
      (((((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))
        - (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))
        - (((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))) : QZ) := by
    simp only [polar, cyclicForm]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [h1, QZ.coe_eq_iff]
  refine ⟨u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ) * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)), ?_⟩
  have hX : ((x.val : ℤ) : ℝ) = (x.val : ℝ) := by push_cast; rfl
  have key : (u : ℤ) * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2
      = 2 * u * (x.val : ℤ) * (y.val : ℤ)
        + (p ^ k : ℤ) * (u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ))) := by
    rw [hS]; ring
  have keyR : (u : ℝ) * (((x + y).val : ℤ) : ℝ) ^ 2 - u * ((x.val : ℤ) : ℝ) ^ 2
      - u * ((y.val : ℤ) : ℝ) ^ 2
      = 2 * u * ((x.val : ℤ) : ℝ) * ((y.val : ℤ) : ℝ)
        + ((p : ℝ) ^ k) * ((u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast key
  have e1 : (((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * (((x + y).val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e2 : (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * ((x.val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e3 : (((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * ((y.val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e4 : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ))
      = 2 * (u : ℝ) * ((x.val : ℕ) : ℝ) * ((y.val : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1, e2, e3, e4]
  have keyR' : (u : ℝ) * (((x + y).val : ℕ) : ℝ) ^ 2 - (u : ℝ) * ((x.val : ℕ) : ℝ) ^ 2
      - (u : ℝ) * ((y.val : ℕ) : ℝ) ^ 2
      = 2 * (u : ℝ) * ((x.val : ℕ) : ℝ) * ((y.val : ℕ) : ℝ)
        + ((p : ℝ) ^ k) * (u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)) : ℝ) := by
    exact_mod_cast key
  field_simp
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] at keyR' ⊢
  linarith [keyR']

/-- `cyclicForm p k u` is a quadratic form (for `p` prime). -/
lemma isQuadraticForm_cyclicForm (p k : ℕ) (hp : p.Prime) (u : ℤ) :
    IsQuadraticForm (cyclicForm p k u) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cyclicForm_zero p k u
  · intro x
    simp only [cyclicForm]
    rw [← Nat.cast_pow, ← Nat.cast_pow, QZ.coe_div_eq_iff hn]
    have hneg : (((-x).val : ℕ) : ZMod (p ^ k)) = -(((x.val : ℕ)) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    push_cast
    rw [hneg]
    ring
  · intro x y z
    rw [polar_cyclicForm p k hp u (x + y) z, polar_cyclicForm p k hp u x z,
      polar_cyclicForm p k hp u y z]
    simp only [← Nat.cast_pow]
    rw [← AddCircle.coe_add]
    have hR : (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)
        + (((2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
        = (((2 * u * (x.val : ℤ) * (z.val : ℤ) + 2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ)
            / ((p ^ k : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hR, QZ.coe_div_eq_iff hn]
    push_cast
    have hsum : ((((x + y).val : ℕ)) : ZMod (p ^ k)) = (((x.val : ℕ)) : ZMod (p ^ k))
        + (((y.val : ℕ)) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring
  · intro x y z
    rw [polar_cyclicForm p k hp u x (y + z), polar_cyclicForm p k hp u x y,
      polar_cyclicForm p k hp u x z]
    simp only [← Nat.cast_pow]
    rw [← AddCircle.coe_add]
    have hR : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)
        + (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)))
        = (((2 * u * (x.val : ℤ) * (y.val : ℤ) + 2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ)
            / ((p ^ k : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hR, QZ.coe_div_eq_iff hn]
    push_cast
    have hsum : ((((y + z).val : ℕ)) : ZMod (p ^ k)) = (((y.val : ℕ)) : ZMod (p ^ k))
        + (((z.val : ℕ)) : ZMod (p ^ k)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring

/-- `cyclicForm p k u` is non-degenerate for `p` odd prime, `p ∤ u` and `k > 0`. -/
lemma isNonDegenerate_cyclicForm (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : ℤ)
    (hu : ¬ (p : ℤ) ∣ u) (hk : 0 < k) :
    IsNonDegenerate (cyclicForm p k u) := by
  intro x hx
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  haveI : NeZero (p ^ k) := ⟨hn⟩
  -- test against `y = 1`
  have h1 := hx 1
  rw [polar_cyclicForm p k hp u x 1] at h1
  have hn1 : p ^ k ≠ 1 := by
    have : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  rw [ZMod.val_one'' hn1] at h1
  simp only [Nat.cast_one, mul_one] at h1
  have h0 : ((((0 : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) : QZ) = 0 := by simp
  rw [← Nat.cast_pow] at h1
  rw [← h0] at h1
  have h2eq : (((2 * u * (x.val : ℤ) : ℤ) : ZMod (p ^ k))) = 0 := by
    simpa using (QZ.coe_div_eq_iff hn).mp h1
  -- `p ∤ 2u`
  have hpdvd : ¬ (p : ℤ) ∣ (2 * u) := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd with h2' | h3'
    · have : p ∣ 2 := by exact_mod_cast h2'
      have hle := Nat.le_of_dvd (by norm_num) this
      have := hp.two_le
      exact hp2 (by omega)
    · exact hu h3'
  -- `IsCoprime (p^k) (2u)`
  have hnot : ¬ p ∣ (2 * u).natAbs := by
    intro hd
    apply hpdvd
    have hd' : (p : ℤ).natAbs ∣ (2 * u).natAbs := by simpa using hd
    exact Int.natAbs_dvd_natAbs.mp hd'
  have hcop1 : IsCoprime (p : ℤ) (2 * u) := by
    have h0' : IsCoprime (p : ℤ) (((2 * u).natAbs : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact hp.coprime_iff_not_dvd.mpr hnot
    rcases Int.natAbs_eq (2 * u) with h | h
    · rwa [h]
    · rw [h]; exact h0'.neg_right
  have hcop2 : IsCoprime ((p ^ k : ℕ) : ℤ) (2 * u) := by
    have hcast : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
    rw [hcast]
    exact hcop1.pow_left
  have hunit : IsUnit (((2 * u : ℤ)) : ZMod (p ^ k)) :=
    (ZMod.coe_int_isUnit_iff_isCoprime (2 * u) (p ^ k)).mpr hcop2
  -- multiply by the inverse of the unit
  have h3 : (((2 * u : ℤ)) : ZMod (p ^ k)) * ((x.val : ℕ) : ZMod (p ^ k)) = 0 := by
    rw [← h2eq]
    push_cast
    ring
  have h4 : ((x.val : ℕ) : ZMod (p ^ k)) = 0 := (IsUnit.mul_right_eq_zero hunit).mp h3
  have hx0 : x = 0 := by
    rw [← ZMod.natCast_zmod_val x, h4]
  exact hx0



def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

section IsometricAPI

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma isometric_refl (q : A → QZ) : Isometric q q :=
  ⟨AddEquiv.refl A, fun _ => rfl⟩

lemma isometric_symm {q : A → QZ} {q' : B → QZ} (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  have h1 := he (e.symm y)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

lemma isometric_trans {q : A → QZ} {q' : B → QZ} {q'' : C → QZ}
    (h : Isometric q q') (h' : Isometric q' q'') : Isometric q q'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun x => ?_⟩
  rw [AddEquiv.trans_apply, hf, he]

end IsometricAPI

structure EvenGram (n : ℕ) where
  G : Matrix (Fin n) (Fin n) ℤ
  isSymm : G.IsSymm
  even_diag : ∀ i, Even (G i i)
  det_ne_zero : G.det ≠ 0

/-- `v : Fin n → ℤ` viewed as a rational vector. -/
def zq {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ)

@[simp] lemma zq_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : zq v i = (v i : ℚ) := rfl
@[simp] lemma zq_add {n : ℕ} (v w : Fin n → ℤ) : zq (v + w) = zq v + zq w := by
  ext i; simp [zq]
@[simp] lemma zq_neg {n : ℕ} (v : Fin n → ℤ) : zq (-v) = -zq v := by
  ext i; simp [zq]
@[simp] lemma zq_zero {n : ℕ} : zq (0 : Fin n → ℤ) = 0 := by
  ext i; simp [zq]

lemma zq_injective {n : ℕ} : Function.Injective (@zq n) := by
  intro v w h
  ext i
  have h' := congrFun h i
  simp only [zq_apply] at h'
  exact_mod_cast h'

section Combinatorics

/-- For a symmetric pairing on `Fin n × Fin n`, the double sum is the diagonal sum plus
twice the sum over `i < j`. -/
lemma sum_offdiag_eq_two_mul {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  have hsplit : ∀ i : Fin n, (∑ j, f i j)
      = f i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), f i j)
            + (∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
    intro i
    have h1 : (∑ j, f i j) = f i i + ∑ j ∈ Finset.univ.erase i, f i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : Finset.univ.erase i
        = (Finset.univ.filter (fun j => i < j)) ∪ (Finset.univ.filter (fun j => j < i)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
        Finset.mem_filter]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
        (Finset.univ.filter (fun j : Fin n => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact lt_asymm hj hj'
    rw [h1, herase, Finset.sum_union hdisj]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
  simp only [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j)
      = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by
      split_ifs with h
      · exact hf i j
      · rfl))
  rw [hswap]
  ring

/-- Expansion of `v ⬝ (A w)` as a double sum. -/
lemma dotProduct_mulVec_eq_sum {n : ℕ} (v : Fin n → ℚ) (A : Matrix (Fin n) (Fin n) ℚ)
    (w : Fin n → ℚ) :
    dotProduct v (A.mulVec w) = ∑ i, ∑ j, v i * (A i j * w j) := by
  simp [dotProduct, mulVec, Finset.mul_sum]

/-- A symmetric integer matrix with even diagonal is even: `uᵀ G u` is even for all
`u : Fin n → ℤ`. -/
lemma even_dotProduct_mulVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.IsSymm)
    (he : ∀ i, Even (G i i)) (u : Fin n → ℤ) : Even (dotProduct u (G.mulVec u)) := by
  have h1 : dotProduct u (G.mulVec u) = ∑ i, ∑ j, u i * (G i j * u j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  have hf : ∀ i j : Fin n, u i * (G i j * u j) = u j * (G j i * u i) := by
    intro i j
    rw [hG.apply j i]
    ring
  have h2 := sum_offdiag_eq_two_mul (fun i j => u i * (G i j * u j)) hf
  rw [h2]
  have hdiag : Even (∑ i, u i * (G i i * u i)) := by
    apply Finset.even_sum
    intro i _
    obtain ⟨k, hk⟩ := he i
    exact ⟨k * u i * u i, by rw [hk]; ring⟩
  obtain ⟨m, hm⟩ := hdiag
  exact ⟨m + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), u i * (G i j * u j), by rw [hm]; ring⟩

end Combinatorics

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

/-- The Gram matrix, viewed over `ℚ`. -/
def Gq : Matrix (Fin n) (Fin n) ℚ := D.G.map (Int.cast : ℤ → ℚ)

/-- The inverse of the Gram matrix over `ℚ`. -/
noncomputable def Ginv : Matrix (Fin n) (Fin n) ℚ := D.Gq⁻¹

@[simp] lemma Gq_apply (i j : Fin n) : D.Gq i j = (D.G i j : ℚ) := rfl

lemma Gq_transpose : D.Gqᵀ = D.Gq := by
  ext i j
  simp [Gq, D.isSymm.apply j i]

lemma Gq_isSymm : D.Gq.IsSymm := D.Gq_transpose

lemma Gq_det_ne_zero : D.Gq.det ≠ 0 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) D.G
  have h2 : (Int.castRingHom ℚ).mapMatrix D.G = D.Gq := by
    ext i j; rfl
  rw [h2] at h
  rw [← h]
  exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr D.det_ne_zero

lemma Ginv_mul_Gq : D.Ginv * D.Gq = 1 := by
  rw [Ginv, Matrix.nonsing_inv_mul]
  exact isUnit_iff_ne_zero.mpr D.Gq_det_ne_zero

lemma Gq_mul_Ginv : D.Gq * D.Ginv = 1 := by
  rw [Ginv, Matrix.mul_nonsing_inv]
  exact isUnit_iff_ne_zero.mpr D.Gq_det_ne_zero

lemma Ginv_transpose : D.Ginvᵀ = D.Ginv := by
  rw [Ginv, Matrix.transpose_nonsing_inv, D.Gq_transpose]

lemma Ginv_isSymm : D.Ginv.IsSymm := D.Ginv_transpose

/-- The sublattice map `u ↦ G u` on dual coordinates. -/
def Gmul (u : Fin n → ℤ) : Fin n → ℤ := D.G.mulVec u

/-- The discriminant pairing `b(v,w) = vᵀ G⁻¹ w` in dual coordinates. -/
noncomputable def bform (v w : Fin n → ℤ) : ℚ :=
  dotProduct (zq v) (D.Ginv.mulVec (zq w))

/-- The discriminant quadratic form `q(v) = ½ vᵀ G⁻¹ v` in dual coordinates. -/
noncomputable def qform (v : Fin n → ℤ) : ℚ := (1 / 2) * D.bform v v

lemma bform_eq_sum (v w : Fin n → ℤ) :
    D.bform v w = ∑ i, ∑ j, (v i : ℚ) * (D.Ginv i j * (w j : ℚ)) := by
  rw [bform]
  exact dotProduct_mulVec_eq_sum _ _ _

lemma bform_comm (v w : Fin n → ℤ) : D.bform v w = D.bform w v := by
  rw [D.bform_eq_sum, D.bform_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [D.Ginv_isSymm.apply i j]; ring))

lemma bform_add_left (v v' w : Fin n → ℤ) :
    D.bform (v + v') w = D.bform v w + D.bform v' w := by
  simp only [bform, zq_add, add_dotProduct]

lemma bform_add_right (v w w' : Fin n → ℤ) :
    D.bform v (w + w') = D.bform v w + D.bform v w' := by
  simp only [bform, zq_add, mulVec_add, dotProduct_add]

lemma bform_neg_left (v w : Fin n → ℤ) : D.bform (-v) w = -D.bform v w := by
  simp only [bform, zq_neg, neg_dotProduct]

lemma bform_neg_right (v w : Fin n → ℤ) : D.bform v (-w) = -D.bform v w := by
  simp only [bform, zq_neg, mulVec_neg, dotProduct_neg]

lemma bform_zero_left (w : Fin n → ℤ) : D.bform 0 w = 0 := by
  simp [bform]

lemma bform_zero_right (v : Fin n → ℤ) : D.bform v 0 = 0 := by
  simp [bform]

lemma qform_add (v w : Fin n → ℤ) :
    D.qform (v + w) = D.qform v + D.qform w + D.bform v w := by
  have h1 : D.bform (v + w) (v + w)
      = D.bform v v + D.bform v w + D.bform w v + D.bform w w := by
    rw [D.bform_add_left, D.bform_add_right, D.bform_add_right]
    ring
  have h2 : D.bform v w = D.bform w v := D.bform_comm v w
  simp only [qform, h1, h2]
  ring

lemma qform_neg (v : Fin n → ℤ) : D.qform (-v) = D.qform v := by
  simp only [qform, D.bform_neg_left, D.bform_neg_right]
  ring

/-- `G u`, seen in `ℚⁿ`, is `Gq` applied to `u`. -/
lemma zq_Gmul (u : Fin n → ℤ) : zq (D.Gmul u) = D.Gq.mulVec (zq u) := by
  ext i
  simp only [zq_apply, Gmul, Gq, mulVec, Matrix.map_apply, dotProduct]
  push_cast
  rfl

lemma Ginv_mulVec_zq_Gmul (u : Fin n → ℤ) : D.Ginv.mulVec (zq (D.Gmul u)) = zq u := by
  rw [D.zq_Gmul, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, D.Ginv_mul_Gq]
  simp

/-- The pairing of an integral dual vector with `G u` is an integer. -/
lemma bform_Gmul_int (v u : Fin n → ℤ) : ∃ k : ℤ, D.bform v (D.Gmul u) = k := by
  refine ⟨v ⬝ᵥ u, ?_⟩
  rw [bform, D.Ginv_mulVec_zq_Gmul]
  simp [dotProduct, zq]

/-- `q(G u) = ½ uᵀ G u` is an integer because the Gram matrix `G` is even. -/
lemma qform_Gmul_int (u : Fin n → ℤ) : ∃ k : ℤ, D.qform (D.Gmul u) = k := by
  obtain ⟨k, hk⟩ := even_dotProduct_mulVec D.G D.isSymm D.even_diag u
  refine ⟨k, ?_⟩
  have h1 : D.bform (D.Gmul u) (D.Gmul u) = ((u ⬝ᵥ D.G.mulVec u : ℤ) : ℚ) := by
    rw [bform, D.Ginv_mulVec_zq_Gmul]
    simp only [dotProduct, zq_apply]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [qform, h1, hk]
  push_cast
  ring

lemma bform_single (v : Fin n → ℤ) (j : Fin n) :
    D.bform v (Pi.single j (1 : ℤ)) = ∑ i, (v i : ℚ) * D.Ginv i j := by
  rw [D.bform_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk]
    simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma Ginv_mulVec_apply (v : Fin n → ℤ) (j : Fin n) :
    (D.Ginv.mulVec (zq v)) j = D.bform v (Pi.single j (1 : ℤ)) := by
  rw [D.bform_single]
  simp only [mulVec, dotProduct, zq_apply]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [D.Ginv_isSymm.apply j i]; ring)

end EvenGram

/-! ### The discriminant group `A_L = ℤⁿ/Gℤⁿ` and the discriminant form -/

/-- The subgroup `G ℤⁿ ⊆ ℤⁿ` in dual coordinates (the image of the Gram matrix). -/
def discRel {n : ℕ} (D : EvenGram n) : AddSubgroup (Fin n → ℤ) :=
  (LinearMap.range (Matrix.mulVecLin D.G)).toAddSubgroup

lemma mem_discRel_iff {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    v ∈ discRel D ↔ ∃ u : Fin n → ℤ, D.G.mulVec u = v := by
  simp only [discRel, Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply]

/-- The discriminant group `A_L = L^∨/L`, in dual coordinates `ℤⁿ/Gℤⁿ`. -/
abbrev discGroup {n : ℕ} (D : EvenGram n) : Type := (Fin n → ℤ) ⧸ discRel D

/-- The discriminant quadratic form `q(v) = ½ vᵀ G⁻¹ v mod ℤ` in dual coordinates. -/
noncomputable def discFormQ {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) : QZ :=
  (((D.qform v : ℚ) : ℝ) : QZ)

lemma discFormQ_add_gmul {n : ℕ} (D : EvenGram n) (v u : Fin n → ℤ) :
    discFormQ D (v + D.Gmul u) = discFormQ D v := by
  obtain ⟨k1, hk1⟩ := D.qform_Gmul_int u
  obtain ⟨k2, hk2⟩ := D.bform_Gmul_int v u
  have hq : D.qform (v + D.Gmul u) = D.qform v + ((k1 + k2 : ℤ) : ℚ) := by
    rw [D.qform_add, hk1, hk2]
    push_cast
    ring
  rw [discFormQ, discFormQ, hq]
  rw [QZ.coe_eq_iff]
  refine ⟨k1 + k2, ?_⟩
  push_cast
  ring

lemma discFormQ_eq_of_mem_discRel {n : ℕ} (D : EvenGram n) {v w : Fin n → ℤ}
    (h : -v + w ∈ discRel D) : discFormQ D v = discFormQ D w := by
  obtain ⟨u, hu⟩ := (mem_discRel_iff D _).mp h
  have hw : w = v + D.Gmul u := by
    rw [EvenGram.Gmul, hu]
    abel
  rw [hw, discFormQ_add_gmul]

/-- The discriminant quadratic form on `A_L = ℤⁿ/Gℤⁿ` (well defined by
`discFormQ_eq_of_mem_discRel`). -/
noncomputable def discForm {n : ℕ} (D : EvenGram n) : discGroup D → QZ :=
  Quotient.lift (discFormQ D)
    (fun _v _w hvw => discFormQ_eq_of_mem_discRel D (QuotientAddGroup.leftRel_apply.mp hvw))

@[simp] lemma discForm_mk {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk v) = discFormQ D v := rfl

lemma discForm_apply {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk v) = (((D.qform v : ℚ) : ℝ) : QZ) := rfl

/-! ### The discriminant form is a finite metric group -/

lemma polar_discForm_mk {n : ℕ} (D : EvenGram n) (v w : Fin n → ℤ) :
    polar (discForm D) (QuotientAddGroup.mk v) (QuotientAddGroup.mk w)
      = (((D.bform v w : ℚ) : ℝ) : QZ) := by
  rw [polar, ← QuotientAddGroup.mk_add, discForm_mk, discForm_mk, discForm_mk]
  simp only [discFormQ]
  rw [D.qform_add]
  have h1 : (((D.qform v + D.qform w + D.bform v w : ℚ) : ℝ) : QZ)
      = (((D.qform v : ℚ) : ℝ) : QZ) + (((D.qform w : ℚ) : ℝ) : QZ)
        + (((D.bform v w : ℚ) : ℝ) : QZ) := by
    push_cast
    rw [AddCircle.coe_add, AddCircle.coe_add]
  rw [h1]
  abel

theorem isQuadraticForm_discForm {n : ℕ} (D : EvenGram n) : IsQuadraticForm (discForm D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← QuotientAddGroup.mk_zero (discRel D), discForm_mk]
    simp [discFormQ, EvenGram.qform, EvenGram.bform]
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      rw [← QuotientAddGroup.mk_neg, discForm_mk, discForm_mk]
      simp only [discFormQ]
      rw [D.qform_neg]
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      induction y using QuotientAddGroup.induction_on with
      | H v' =>
        induction z using QuotientAddGroup.induction_on with
        | H w =>
          rw [← QuotientAddGroup.mk_add, polar_discForm_mk, polar_discForm_mk,
            polar_discForm_mk, D.bform_add_left]
          push_cast
          rw [AddCircle.coe_add]
  · intro x y z
    induction x using QuotientAddGroup.induction_on with
    | H v =>
      induction y using QuotientAddGroup.induction_on with
      | H v' =>
        induction z using QuotientAddGroup.induction_on with
        | H w =>
          rw [← QuotientAddGroup.mk_add, polar_discForm_mk, polar_discForm_mk,
            polar_discForm_mk, D.bform_add_right]
          push_cast
          rw [AddCircle.coe_add]

theorem isNonDegenerate_discForm {n : ℕ} (D : EvenGram n) : IsNonDegenerate (discForm D) := by
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H v =>
    have hint : ∀ w : Fin n → ℤ, ∃ k : ℤ, D.bform v w = k := by
      intro w
      have h0 := hx (QuotientAddGroup.mk w)
      rw [polar_discForm_mk] at h0
      have h0' : (((D.bform v w : ℚ) : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h0
      rw [QZ.coe_eq_iff] at h0'
      obtain ⟨m, hm⟩ := h0'
      refine ⟨m, ?_⟩
      have hm' : (m : ℝ) = ((D.bform v w : ℚ) : ℝ) := by simpa using hm
      exact_mod_cast hm'.symm
    choose u hu using fun j : Fin n => hint (Pi.single j (1 : ℤ))
    have hzu : zq u = D.Ginv.mulVec (zq v) := by
      ext j
      rw [zq_apply, D.Ginv_mulVec_apply, hu j]
    have hv : zq v = D.Gq.mulVec (zq u) := by
      rw [hzu, Matrix.mulVec_mulVec, D.Gq_mul_Ginv, Matrix.one_mulVec]
    have hv' : zq v = zq (D.Gmul u) := by rw [hv, D.zq_Gmul]
    have hmem : v ∈ discRel D := by
      rw [mem_discRel_iff]
      exact ⟨u, (zq_injective hv').symm⟩
    exact (QuotientAddGroup.eq_zero_iff v).mpr hmem

theorem discForm_isFiniteMetricGroup {n : ℕ} (D : EvenGram n) :
    IsFiniteMetricGroup (discForm D) :=
  ⟨isQuadraticForm_discForm D, isNonDegenerate_discForm D⟩

/-! ### Cardinality of the discriminant group -/

lemma mulVecLin_injective {n : ℕ} (D : EvenGram n) : Function.Injective (Matrix.mulVecLin D.G) := by
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  have h1 : zq v = 0 := by
    have h3 := D.Ginv_mulVec_zq_Gmul v
    rw [EvenGram.Gmul, hv, zq_zero] at h3
    simpa using h3.symm
  exact zq_injective (by rw [h1, zq_zero])

lemma det_mulVecLin {n : ℕ} (D : EvenGram n) :
    LinearMap.det (Matrix.mulVecLin D.G) = D.G.det := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin n)) (Matrix.mulVecLin D.G)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp [Pi.basisFun_apply, Pi.basisFun_repr]

theorem card_discGroup {n : ℕ} (D : EvenGram n) : Nat.card (discGroup D) = D.G.det.natAbs := by
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.mulVecLin D.G)
  have hinj : Function.Injective (Matrix.mulVecLin D.G) := mulVecLin_injective D
  let e : (Fin n → ℤ) ≃ₗ[ℤ] ↥N := LinearEquiv.ofInjective _ hinj
  have h := Submodule.natAbs_det_equiv N e
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ ↥N) =
      Matrix.mulVecLin D.G := by
    ext x
    rfl
  rw [hcomp, det_mulVecLin D] at h
  exact h.symm

theorem finite_discGroup {n : ℕ} (D : EvenGram n) : Finite (discGroup D) := by
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.mulVecLin D.G)
  have hinj : Function.Injective (Matrix.mulVecLin D.G) := mulVecLin_injective D
  let e : (Fin n → ℤ) ≃ₗ[ℤ] ↥N := LinearEquiv.ofInjective _ hinj
  have hrank : Module.finrank ℤ ↥N = Module.finrank ℤ (Fin n → ℤ) := e.finrank_eq.symm
  exact Submodule.finiteQuotientOfFreeOfRankEq N hrank

noncomputable instance instFintypeDiscGroup {n : ℕ} (D : EvenGram n) : Fintype (discGroup D) :=
  @Fintype.ofFinite _ (finite_discGroup D)

/-! ### Basic API for the discriminant form -/

lemma discForm_eq_of_sub_mem {n : ℕ} (D : EvenGram n) {v w : Fin n → ℤ}
    (h : v - w ∈ discRel D) :
    discForm D (QuotientAddGroup.mk v) = discForm D (QuotientAddGroup.mk w) := by
  rw [QuotientAddGroup.eq_iff_sub_mem.mpr h]

lemma discForm_add_gmul {n : ℕ} (D : EvenGram n) (v u : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk (v + D.Gmul u)) = discForm D (QuotientAddGroup.mk v) := by
  rw [discForm_mk, discForm_mk, discFormQ_add_gmul]

lemma polar_discForm_add_left {n : ℕ} (D : EvenGram n) (x y z : discGroup D) :
    polar (discForm D) (x + y) z = polar (discForm D) x z + polar (discForm D) y z :=
  (isQuadraticForm_discForm D).polar_add_left x y z

lemma polar_discForm_add_right {n : ℕ} (D : EvenGram n) (x y z : discGroup D) :
    polar (discForm D) x (y + z) = polar (discForm D) x y + polar (discForm D) x z :=
  (isQuadraticForm_discForm D).polar_add_right x y z

lemma discForm_neg {n : ℕ} (D : EvenGram n) (x : discGroup D) :
    discForm D (-x) = discForm D x :=
  (isQuadraticForm_discForm D).map_neg x

lemma discForm_zero {n : ℕ} (D : EvenGram n) : discForm D 0 = 0 :=
  (isQuadraticForm_discForm D).map_zero

lemma discForm_add {n : ℕ} (D : EvenGram n) (x y : discGroup D) :
    discForm D (x + y) = discForm D x + discForm D y + polar (discForm D) x y :=
  (isQuadraticForm_discForm D).quad_add x y

lemma card_discGroup_fintype {n : ℕ} (D : EvenGram n) :
    Fintype.card (discGroup D) = D.G.det.natAbs := by
  rw [← Nat.card_eq_fintype_card]
  exact card_discGroup D

lemma discForm_gmul_mk {n : ℕ} (D : EvenGram n) (u : Fin n → ℤ) :
    discForm D (QuotientAddGroup.mk (D.Gmul u)) = 0 := by
  obtain ⟨k, hk⟩ := D.qform_Gmul_int u
  rw [discForm_mk]
  simp only [discFormQ]
  rw [hk]
  have h2 : (((k : ℚ) : ℝ) : QZ) = ((0 : ℝ) : QZ) := by
    rw [QZ.coe_eq_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [h2]
  simp






/-! ## Cyclic forms with an explicit denominator and a realization criterion -/

/-- The cyclic form `x ↦ u x² / N` on `ℤ/N`, for arbitrary `N`. -/
noncomputable def cyclicFormN (N : ℕ) (u : ℤ) (x : ZMod N) : QZ :=
  ((((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / (N : ℝ)) : QZ)

lemma cyclicFormN_eq_cyclicForm (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) :
    cyclicFormN (p ^ k) u x = cyclicForm p k u x := by
  unfold cyclicFormN cyclicForm
  congr 1
  push_cast
  ring

lemma QZ.nsmul_coe_div (m : ℕ) (a : ℤ) (N : ℕ) :
    m • (((((a : ℤ) : ℝ) / (N : ℝ)) : ℝ) : QZ) =
      ((((((m : ℤ) * a : ℤ) : ℝ) / (N : ℝ)) : ℝ) : QZ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [succ_nsmul, ih, ← AddCircle.coe_add]
      congr 1
      push_cast
      ring

lemma cyclicFormN_one {N : ℕ} [NeZero N] (hN : N ≠ 1) (u : ℤ) :
    cyclicFormN N u (1 : ZMod N) = ((((u : ℤ) : ℝ) / (N : ℝ)) : QZ) := by
  unfold cyclicFormN
  rw [ZMod.val_one'' hN]
  norm_num

/-- The additive functional `v ↦ ∑ v_i c_i` on `ℤⁿ` with values in `ℤ/N`. -/
def linHom {n : ℕ} (N : ℕ) (c : Fin n → ℤ) : (Fin n → ℤ) →+ ZMod N where
  toFun v := ∑ i, ((v i : ℤ) : ZMod N) * ((c i : ℤ) : ZMod N)
  map_zero' := by simp
  map_add' := by
    intro v w
    simp [add_mul, Finset.sum_add_distrib]

/-- A column divisibility certificate makes `linHom` vanish on `G ℤⁿ`. -/
lemma linHom_gmul_eq_zero_of_dvd {n : ℕ} (D : EvenGram n) (N : ℕ) (c : Fin n → ℤ)
    (h : ∀ j : Fin n, (N : ℤ) ∣ ∑ i : Fin n, c i * D.G i j) :
    ∀ u : Fin n → ℤ, linHom N c (D.Gmul u) = 0 := by
  intro u
  have hN0 : (((N : ℤ)) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (N : ℤ) N).mpr (dvd_refl _)
  have hcol : ∀ j : Fin n, (((∑ i : Fin n, c i * D.G i j : ℤ)) : ZMod N) = 0 := by
    intro j
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  have h1 : ∑ i : Fin n, ((D.Gmul u i : ℤ) : ZMod N) * (c i : ZMod N)
      = ∑ j : Fin n, (((∑ i : Fin n, c i * D.G i j : ℤ)) : ZMod N) * (u j : ZMod N) := by
    calc ∑ i : Fin n, ((D.Gmul u i : ℤ) : ZMod N) * (c i : ZMod N)
        = ∑ i : Fin n, (∑ j : Fin n, ((D.G i j : ℤ) : ZMod N) * ((u j : ℤ) : ZMod N))
            * (c i : ZMod N) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          change (((D.G.mulVec u i : ℤ)) : ZMod N) = _
          simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      _ = ∑ j : Fin n,
            (∑ i : Fin n, ((c i : ℤ) : ZMod N) * ((D.G i j : ℤ) : ZMod N))
              * ((u j : ℤ) : ZMod N) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ j : Fin n, (((∑ i : Fin n, c i * D.G i j : ℤ)) : ZMod N) * (u j : ZMod N) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast
          ring
  unfold linHom
  change ∑ i, ((D.Gmul u i : ℤ) : ZMod N) * (c i : ZMod N) = 0
  rw [h1]
  simp [hcol]

/-- A vector `c0` with `G c0 = N v` computes `q(v) = (v ⬝ c0)/(2N)`. -/
lemma qform_eq_of_Gmul_eq {n : ℕ} (D : EvenGram n) (v c0 : Fin n → ℤ) (N : ℕ) (hN : N ≠ 0)
    (h : D.G.mulVec c0 = (N : ℤ) • v) :
    D.qform v = (((v ⬝ᵥ c0 : ℤ) : ℚ) / (2 * (N : ℚ))) := by
  have hG : D.Gq.mulVec (zq c0) = (N : ℚ) • zq v := by
    have hz : zq (D.G.mulVec c0) = D.Gq.mulVec (zq c0) := D.zq_Gmul c0
    rw [← hz, h]
    ext i
    simp [zq, Pi.smul_apply]
  have hc : zq c0 = (N : ℚ) • D.Ginv.mulVec (zq v) := by
    have h2 := congrArg (fun w : Fin n → ℚ => D.Ginv.mulVec w) hG
    rw [Matrix.mulVec_mulVec, D.Ginv_mul_Gq, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
    exact h2
  have hdot : ((v ⬝ᵥ c0 : ℤ) : ℚ) = (N : ℚ) * D.bform v v := by
    have hdc : dotProduct (zq v) (zq c0) = ((v ⬝ᵥ c0 : ℤ) : ℚ) := by
      simp [dotProduct, zq]
    have hd : dotProduct (zq v) (zq c0) =
        (N : ℚ) * dotProduct (zq v) (D.Ginv.mulVec (zq v)) := by
      calc dotProduct (zq v) (zq c0)
          = dotProduct (zq v) ((N : ℚ) • D.Ginv.mulVec (zq v)) := by rw [hc]
        _ = (N : ℚ) * dotProduct (zq v) (D.Ginv.mulVec (zq v)) := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    calc ((v ⬝ᵥ c0 : ℤ) : ℚ)
        = dotProduct (zq v) (zq c0) := hdc.symm
      _ = (N : ℚ) * dotProduct (zq v) (D.Ginv.mulVec (zq v)) := hd
      _ = (N : ℚ) * D.bform v v := rfl
  rw [show D.qform v = (1 / 2) * D.bform v v from rfl, hdot]
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  field_simp [hNQ]
  try ring

/-- **Cyclic realization criterion.** If `D` has a discriminant group of order `N`,
`linHom N c` vanishes on `G ℤⁿ` and takes value `1` at `v₀`, and
`q([v₀]) = u/N`, then `discForm D ≃ cyclicFormN N u`. -/
lemma isometric_cyclicFormN_of_witness {n : ℕ} (D : EvenGram n) (N : ℕ) (hN : 1 < N)
    (hdet : D.G.det.natAbs = N) (c v0 : Fin n → ℤ) (u : ℤ)
    (hker : ∀ u' : Fin n → ℤ, linHom N c (D.Gmul u') = 0)
    (hv0 : linHom N c v0 = 1)
    (hq : discForm D (QuotientAddGroup.mk v0) = cyclicFormN N u (1 : ZMod N)) :
    Isometric (discForm D) (cyclicFormN N u) := by
  haveI : NeZero N := ⟨by omega⟩
  let lbar : discGroup D →+ ZMod N :=
    QuotientAddGroup.lift (discRel D) (linHom N c) (by
      intro v hv
      obtain ⟨u', hu'⟩ := (mem_discRel_iff D v).mp hv
      rw [← hu']
      exact hker u')
  have hlbar_mk : ∀ v : Fin n → ℤ, lbar (QuotientAddGroup.mk v) = linHom N c v := by
    intro v; rfl
  have h1mem : (1 : ZMod N) ∈ lbar.range := by
    refine ⟨QuotientAddGroup.mk v0, ?_⟩
    rw [hlbar_mk, hv0]
  have hsurj : Function.Surjective lbar := by
    intro y
    have hy : y = y.val • (1 : ZMod N) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact hy ▸ AddSubgroup.nsmul_mem lbar.range h1mem y.val
  have hbij : Function.Bijective lbar := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    rw [card_discGroup_fintype D, hdet, ZMod.card]
  let e : discGroup D ≃+ ZMod N := AddEquiv.ofBijective lbar hbij
  have he_apply : ∀ x, e x = lbar x := fun x => rfl
  refine ⟨e, ?_⟩
  intro x
  have hx : x = (e x).val • (QuotientAddGroup.mk v0 : discGroup D) := by
    apply hbij.1
    rw [map_nsmul]
    have hl0 : lbar (QuotientAddGroup.mk v0) = 1 := by rw [hlbar_mk, hv0]
    rw [hl0, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  have hquad : cyclicFormN N u (e x) =
      (e x).val ^ 2 • cyclicFormN N u (1 : ZMod N) := by
    rw [cyclicFormN_one (N := N) (by omega : N ≠ 1) u]
    rw [QZ.nsmul_coe_div]
    unfold cyclicFormN
    congr 1
    push_cast
    ring
  calc cyclicFormN N u (e x)
      = (e x).val ^ 2 • cyclicFormN N u (1 : ZMod N) := hquad
    _ = (e x).val ^ 2 • discForm D (QuotientAddGroup.mk v0) := by rw [hq]
    _ = discForm D ((e x).val • QuotientAddGroup.mk v0) := by
          rw [← (isQuadraticForm_discForm D).quad_nsmul]
    _ = discForm D x := by rw [← hx]

/-! ## Positive definiteness from integer `L D Lᵀ` certificates (over `ℚ`) -/

def PosDefInt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ v : Fin n → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (((G i j : ℤ) : ℚ) * v j)

lemma sum_quad_eq_dotProduct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (∑ i, ∑ j, x i * (((G i j : ℤ) : ℚ) * x j)) =
      x ⬝ᵥ ((G.map (Int.cast : ℤ → ℚ)).mulVec x) := by
  simp [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

lemma mulVec_transpose_ne_zero_of_lowerTriangular_rat {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℚ) (hL : ∀ i j, i < j → L i j = 0)
    (hdiag : ∀ i, L i i ≠ 0) {v : Fin n → ℚ} (hv : v ≠ 0) :
    Lᵀ.mulVec v ≠ 0 := by
  intro h
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hS : (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).Nonempty :=
    ⟨i₀, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀⟩
  let j := (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).max' hS
  have hjmem : j ∈ Finset.univ.filter (fun i : Fin n => v i ≠ 0) := Finset.max'_mem _ hS
  have hj : v j ≠ 0 := by simpa using hjmem
  have hmax : ∀ k, j < k → v k = 0 := by
    intro k hk
    by_contra hkne
    have hkmem : k ∈ Finset.univ.filter (fun i : Fin n => v i ≠ 0) := by simp [hkne]
    have hle : k ≤ j := Finset.le_max' _ k hkmem
    exact not_lt_of_ge hle hk
  have hwj : (Lᵀ.mulVec v) j = 0 := by rw [h]; rfl
  simp only [Matrix.mulVec, dotProduct] at hwj
  have hsum : ∑ i, (Lᵀ) j i * v i = L j j * v j := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [Matrix.transpose_apply, hL i j hlt, zero_mul]
      · rw [hmax i hgt, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsum] at hwj
  exact mul_ne_zero (hdiag j) hj hwj

lemma dotProduct_mulVec_ldl_rat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (v : Fin n → ℚ) :
    v ⬝ᵥ ((L * Matrix.diagonal d * Lᵀ).mulVec v)
      = ∑ i, d i * ((Lᵀ.mulVec v) i) ^ 2 := by
  set w := Lᵀ.mulVec v
  have h1 : (L * Matrix.diagonal d * Lᵀ).mulVec v
      = L.mulVec ((Matrix.diagonal d).mulVec w) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1]
  have h2 : v ⬝ᵥ (L.mulVec ((Matrix.diagonal d).mulVec w))
      = w ⬝ᵥ ((Matrix.diagonal d).mulVec w) := by
    have h := Matrix.dotProduct_transpose_mulVec (A := Lᵀ) (x := v)
      (y := (Matrix.diagonal d).mulVec w)
    simp only [Matrix.transpose_transpose] at h
    rw [h, dotProduct_comm]
  rw [h2]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma posDefInt_of_integer_ldl_certificate {n : ℕ}
    (G L : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (m : ℤ)
    (hm : 0 < m) (hd : ∀ i, 0 < d i)
    (hL : ∀ i j, i < j → L i j = 0) (hdiag : ∀ i, L i i ≠ 0)
    (hcert : m • G = L * Matrix.diagonal d * Lᵀ) :
    PosDefInt G := by
  intro v hv
  let Lr : Matrix (Fin n) (Fin n) ℚ := L.map (Int.cast : ℤ → ℚ)
  let dr : Fin n → ℚ := fun i => (d i : ℚ) / (m : ℚ)
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hdr : ∀ i, 0 < dr i := fun i => div_pos (by exact_mod_cast hd i) hmQ
  have hLr : ∀ i j, i < j → Lr i j = 0 := by
    intro i j hij
    simp [Lr, hL i j hij]
  have hdiagr : ∀ i, Lr i i ≠ 0 := by
    intro i
    have := hdiag i
    simpa [Lr] using (Int.cast_ne_zero.mpr this : ((L i i : ℤ) : ℚ) ≠ 0)
  have hcertQ : G.map (Int.cast : ℤ → ℚ) = Lr * Matrix.diagonal dr * Lrᵀ := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (Int.cast : ℤ → ℚ)) hcert
    have hLHS : ((m : ℤ) • G).map (Int.cast : ℤ → ℚ)
        = (m : ℚ) • G.map (Int.cast : ℤ → ℚ) := by
      rw [Matrix.map_smul' (Int.cast : ℤ → ℚ) m G (fun a b => by push_cast; ring)]
    have hRHS : (L * Matrix.diagonal d * Lᵀ).map (Int.cast : ℤ → ℚ)
        = Lr * Matrix.diagonal (fun i => (d i : ℚ)) * Lrᵀ := by
      change (Int.castRingHom ℚ).mapMatrix (L * Matrix.diagonal d * Lᵀ) = _
      rw [map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply, Matrix.diagonal_map (f := Int.castRingHom ℚ) (by simp),
        Matrix.transpose_map]
      rfl
    rw [hLHS, hRHS] at h
    have hD : Matrix.diagonal dr = (1 / (m : ℚ)) • Matrix.diagonal (fun i => (d i : ℚ)) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [dr, Pi.smul_apply, div_eq_inv_mul]
    rw [hD]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [← h, smul_smul]
    field_simp
    simp
  have hw : Lrᵀ.mulVec v ≠ 0 :=
    mulVec_transpose_ne_zero_of_lowerTriangular_rat Lr hLr hdiagr hv
  have hpos : 0 < ∑ i, dr i * ((Lrᵀ.mulVec v) i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    have hnonneg : ∀ i, 0 ≤ dr i * ((Lrᵀ.mulVec v) i) ^ 2 := by
      intro i
      have h1 : 0 < dr i := hdr i
      have h2 : 0 ≤ ((Lrᵀ.mulVec v) i) ^ 2 := sq_nonneg _
      positivity
    have hpos' : 0 < dr i₀ * ((Lrᵀ.mulVec v) i₀) ^ 2 := by
      have h2 : 0 < ((Lrᵀ.mulVec v) i₀) ^ 2 := by
        rw [pow_two]
        exact mul_self_pos.mpr hi₀
      exact mul_pos (hdr i₀) h2
    exact lt_of_lt_of_le hpos' (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i₀))
  rw [sum_quad_eq_dotProduct, hcertQ, dotProduct_mulVec_ldl_rat]
  exact hpos

/-! ## The rank-two family for `N = 4a+3` -/

def rank2Matrix (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, 1; 1, (2 * (a : ℤ) + 2)]

noncomputable def rank2Gram (a : ℕ) : EvenGram 2 where
  G := rank2Matrix a
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rank2Matrix]
  even_diag := by
    intro i
    fin_cases i
    · refine ⟨1, ?_⟩
      simp [rank2Matrix]
    · refine ⟨1 + (a : ℤ), ?_⟩
      simp [rank2Matrix]
      ring
  det_ne_zero := by
    rw [Matrix.det_fin_two]
    simp [rank2Matrix]
    omega

lemma rank2Gram_det (a : ℕ) : (rank2Gram a).G.det.natAbs = 4 * a + 3 := by
  unfold rank2Gram
  rw [Matrix.det_fin_two]
  simp [rank2Matrix]
  have h : 2 * (2 * (a : ℤ) + 2) - 1 = ((4 * a + 3 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.natAbs_natCast]

lemma rank2Gram_posDef (a : ℕ) : PosDefInt (rank2Gram a).G := by
  intro v hv
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, v i * ((((rank2Gram a).G i j : ℤ) : ℚ) * v j))
      = 2 * (v 0 + v 1 / 2) ^ 2 + ((2 * (a : ℚ) + 3 / 2)) * (v 1) ^ 2 := by
    simp [rank2Gram, rank2Matrix, Fin.sum_univ_two]
    ring
  rw [hsum]
  rcases eq_or_ne (v 1) 0 with h1 | h1
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have hcoef : (0 : ℚ) ≤ 2 * (a : ℚ) + 3 / 2 := by positivity
    rw [h1]
    have hv0sq : 0 < (v 0) ^ 2 := by
      rw [pow_two]
      exact mul_self_pos.mpr hv0
    nlinarith [hv0sq]
  · have hsq : 0 < (v 1) ^ 2 := by
      rw [pow_two]
      exact mul_self_pos.mpr h1
    have hcoef : 0 < 2 * (a : ℚ) + 3 / 2 := by positivity
    nlinarith [sq_nonneg (v 0 + v 1 / 2)]

theorem realizes_rank2_3mod4 (a : ℕ) :
    PosDefInt (rank2Gram a).G ∧
      Isometric (discForm (rank2Gram a)) (cyclicFormN (4 * a + 3) 1) := by
  refine ⟨rank2Gram_posDef a, ?_⟩
  let N := 4 * a + 3
  let D := rank2Gram a
  have hN : 1 < N := by omega
  have hdet : D.G.det.natAbs = N := rank2Gram_det a
  let c : Fin 2 → ℤ := ![2 * (a : ℤ) + 2, -1]
  let v0 : Fin 2 → ℤ := ![2, 0]
  have hker : ∀ u' : Fin 2 → ℤ, linHom N c (D.Gmul u') = 0 := by
    apply linHom_gmul_eq_zero_of_dvd D N c
    intro j
    fin_cases j
    · refine ⟨1, ?_⟩
      simp [c, D, rank2Gram, rank2Matrix, N, Fin.sum_univ_two] <;> ring
    · refine ⟨0, ?_⟩
      simp [c, D, rank2Gram, rank2Matrix, Fin.sum_univ_two] <;> ring
  have hv0 : linHom N c v0 = 1 := by
    have hNcast : (((N : ℕ) : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (N : ℤ) N).mpr (dvd_refl _)
    have hmain : (((2 : ℤ) * (2 * (a : ℤ) + 2) : ℤ) : ZMod N) = 1 := by
      have h1 : ((2 : ℤ) * (2 * (a : ℤ) + 2) : ℤ) = 1 + ((N : ℕ) : ℤ) := by
        unfold N
        push_cast
        ring
      rw [h1, Int.cast_add, Int.cast_one, hNcast, add_zero]
    simp only [linHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_two, v0, c,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    simpa using hmain
  have hq : discForm D (QuotientAddGroup.mk v0) = cyclicFormN N 1 (1 : ZMod N) := by
    let c0 : Fin 2 → ℤ := ![(N : ℤ) + 1, -2]
    have hGeq : D.G.mulVec c0 = (N : ℤ) • v0 := by
      ext i
      fin_cases i <;>
        simp [D, rank2Gram, rank2Matrix, c0, v0, N, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
    have hqform := qform_eq_of_Gmul_eq D v0 c0 N (by omega) hGeq
    have hdot : (v0 ⬝ᵥ c0 : ℤ) = 2 * ((N : ℤ) + 1) := by
      simp [v0, c0, dotProduct, Fin.sum_univ_two] <;> ring
    rw [discForm_mk]
    simp only [discFormQ]
    rw [cyclicFormN_one (N := N) (by omega : N ≠ 1) 1]
    rw [QZ.coe_eq_iff]
    refine ⟨1, ?_⟩
    rw [hqform, hdot]
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp [hNQ]
    ring
  exact isometric_cyclicFormN_of_witness D N hN hdet c v0 1 hker hv0 hq

/-! ## The `E₈` family for `N = 4a+1` -/

def E8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
     5, 8, 10, 15, 12, 9, 6, 3;
     7, 10, 14, 20, 16, 12, 8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
     8, 12, 16, 24, 20, 15, 10, 5;
     6, 9, 12, 18, 15, 12, 8, 4;
     4, 6, 8, 12, 10, 8, 6, 3;
     2, 3, 4, 6, 5, 4, 3, 2]

lemma E8Inv_mul_E8 : E8Inv * CartanMatrix.E₈ = 1 := by decide
lemma E8_mul_E8Inv : CartanMatrix.E₈ * E8Inv = 1 := by decide

lemma E8Inv_det : E8Inv.det = 1 := by
  have h := congrArg Matrix.det E8Inv_mul_E8
  rw [Matrix.det_mul, CartanMatrix.E₈_det, Matrix.det_one, mul_one] at h
  exact h

/-- `E₈` Cartan matrix with the last diagonal entry increased by `2a`. -/
def E8mod (a : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => CartanMatrix.E₈ i j +
    (if i = j ∧ i.val = 7 then (2 * (a : ℤ)) else 0)

lemma E8mod_isSymm (a : ℕ) : (E8mod a).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E8mod, CartanMatrix.E₈] <;> ring

lemma E8mod_even_diag (a : ℕ) : ∀ i, Even (E8mod a i i) := by
  intro i
  fin_cases i <;> simp [E8mod, CartanMatrix.E₈_diag]
  exact ⟨1 + (a : ℤ), by ring⟩

/-- The matrix `E₈⁻¹ * E8mod a`; its columns `j < 7` are standard basis vectors. -/
def E8U (a : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    if j.val = 7 then
      (if i = j then 1 + 4 * (a : ℤ) else 2 * (a : ℤ) * E8Inv i j)
    else if i = j then 1 else 0

lemma E8Inv_mul_E8mod (a : ℕ) : E8Inv * E8mod a = E8U a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E8Inv, E8mod, E8U, CartanMatrix.E₈, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

lemma E8U_upper (a : ℕ) : (E8U a).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := by
    intro h
    subst h
    exact lt_irrefl _ hij
  have hj7 : j.val ≠ 7 := by
    have hi := i.isLt
    have hj : j.val < i.val := hij
    omega
  simp [E8U, hj7, hne]

lemma E8U_det (a : ℕ) : (E8U a).det = 4 * (a : ℤ) + 1 := by
  rw [Matrix.det_of_isUpperTriangular (E8U_upper a)]
  simp [E8U, Fin.prod_univ_eight]
  ring

lemma E8mod_det (a : ℕ) : (E8mod a).det = 4 * (a : ℤ) + 1 := by
  have h := congrArg Matrix.det (E8Inv_mul_E8mod a)
  rw [Matrix.det_mul, E8Inv_det, one_mul, E8U_det] at h
  exact h

def E8L : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 60,   0,   0,  0,  0,  0,  0,  0;
       0,  60,   0,  0,  0,  0,  0,  0;
     -30,   0,  60,  0,  0,  0,  0,  0;
       0, -30, -40, 60,  0,  0,  0,  0;
       0,   0,   0, -72, 60,  0,  0,  0;
       0,   0,   0,  0, -75, 60,  0,  0;
       0,   0,   0,  0,  0, -80, 60,  0;
       0,   0,   0,  0,  0,  0, -90, 60]

def E8D : Fin 8 → ℤ := ![120, 120, 90, 50, 48, 45, 40, 30]

lemma E8_ldl_int :
    (216000 : ℤ) • CartanMatrix.E₈ = E8L * Matrix.diagonal E8D * E8Lᵀ := by
  decide

lemma E8_posDefInt : PosDefInt CartanMatrix.E₈ := by
  apply posDefInt_of_integer_ldl_certificate (G := CartanMatrix.E₈)
    (L := E8L) (d := E8D) (m := 216000)
  · norm_num
  · intro i; fin_cases i <;> norm_num [E8D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [E8L]
  · intro i; fin_cases i <;> norm_num [E8L]
  · exact E8_ldl_int

lemma E8mod_posDefInt (a : ℕ) : PosDefInt (E8mod a) := by
  intro v hv
  have hbase := E8_posDefInt v hv
  have hsum : (∑ i : Fin 8, ∑ j : Fin 8, v i * (((E8mod a i j : ℤ) : ℚ) * v j))
      = (∑ i : Fin 8, ∑ j : Fin 8, v i * (((CartanMatrix.E₈ i j : ℤ) : ℚ) * v j))
        + (2 * (a : ℚ)) * (v 7) ^ 2 := by
    simp [E8mod, Fin.sum_univ_eight]
    ring
  rw [hsum]
  have hcoef : (0 : ℚ) ≤ 2 * (a : ℚ) := by positivity
  nlinarith [sq_nonneg (v 7)]

noncomputable def E8modGram (a : ℕ) : EvenGram 8 where
  G := E8mod a
  isSymm := E8mod_isSymm a
  even_diag := E8mod_even_diag a
  det_ne_zero := by
    rw [E8mod_det]
    omega

theorem realizes_E8_1mod4 (a : ℕ) (ha : 1 ≤ a) :
    PosDefInt (E8modGram a).G ∧
      Isometric (discForm (E8modGram a)) (cyclicFormN (4 * a + 1) 1) := by
  refine ⟨E8mod_posDefInt a, ?_⟩
  let N := 4 * a + 1
  let D := E8modGram a
  have hN : 1 < N := by omega
  have hdet : D.G.det.natAbs = N := by
    unfold D E8modGram
    rw [E8mod_det]
    have h : 4 * (a : ℤ) + 1 = ((N : ℕ) : ℤ) := by
      unfold N; push_cast; ring
    rw [h, Int.natAbs_natCast]
  let c8 : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]
  let w : Fin 8 → ℤ := fun i => (2 * (a : ℤ) + 1) * c8 i
  let v0 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]
  have hcol : ∀ j : Fin 8, (∑ i : Fin 8, c8 i * E8mod a i j) =
      if j.val = 7 then ((N : ℕ) : ℤ) else 0 := by
    intro j
    fin_cases j <;>
      simp [c8, E8mod, CartanMatrix.E₈, Fin.sum_univ_eight, N] <;> ring
  have hker : ∀ u' : Fin 8 → ℤ, linHom N w (D.Gmul u') = 0 := by
    apply linHom_gmul_eq_zero_of_dvd D N w
    intro j
    have hwcol : (∑ i : Fin 8, w i * D.G i j) =
        (2 * (a : ℤ) + 1) * (∑ i : Fin 8, c8 i * E8mod a i j) := by
      simp only [D, E8modGram, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hwcol, hcol j]
    split_ifs with hj
    · refine ⟨2 * (a : ℤ) + 1, ?_⟩
      have hNint : ((N : ℕ) : ℤ) = 4 * (a : ℤ) + 1 := by
        unfold N; push_cast; ring
      rw [hNint]
      ring
    · exact ⟨0, by ring⟩
  have hv0 : linHom N w v0 = 1 := by
    have hNcast : (((N : ℕ) : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (N : ℤ) N).mpr (dvd_refl _)
    have hmain : (((4 * (a : ℤ) + 2 : ℤ)) : ZMod N) = 1 := by
      have h1 : (4 * (a : ℤ) + 2 : ℤ) = 1 + ((N : ℕ) : ℤ) := by
        unfold N
        push_cast
        ring
      rw [h1, Int.cast_add, Int.cast_one, hNcast, add_zero]
    have hcalc : linHom N w v0 = (((4 * (a : ℤ) + 2 : ℤ)) : ZMod N) := by
      simp [linHom, v0, w, c8, Fin.sum_univ_eight]
      ring
    rw [hcalc, hmain]
  have hGeq : D.G.mulVec c8 = (N : ℤ) • v0 := by
    unfold D E8modGram
    ext i
    fin_cases i <;>
      simp [c8, E8mod, CartanMatrix.E₈, v0, N, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight] <;> ring
  have hq : discForm D (QuotientAddGroup.mk v0) = cyclicFormN N 1 (1 : ZMod N) := by
    have hqform := qform_eq_of_Gmul_eq D v0 c8 N (by omega) hGeq
    have hdot : (v0 ⬝ᵥ c8 : ℤ) = 2 := by
      simp [v0, c8, dotProduct, Fin.sum_univ_eight]
    rw [discForm_mk]
    simp only [discFormQ]
    rw [cyclicFormN_one (N := N) (by omega : N ≠ 1) 1]
    rw [QZ.coe_eq_iff]
    refine ⟨0, ?_⟩
    rw [hqform, hdot]
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp [hNQ]
    ring
  exact isometric_cyclicFormN_of_witness D N hN hdet w v0 1 hker hv0 hq

/-! ## Concrete non-square cyclic realizations -/

lemma isometric_cyclicFormN_concrete {n : ℕ} (D : EvenGram n) (N : ℕ) (hN : 1 < N)
    (hdet : D.G.det.natAbs = N) (w v0 c0 : Fin n → ℤ) (u : ℤ)
    (hker : ∀ j : Fin n, (N : ℤ) ∣ ∑ i : Fin n, w i * D.G i j)
    (hv0 : linHom N w v0 = 1)
    (hGeq : D.G.mulVec c0 = (N : ℤ) • v0)
    (hdot : (v0 ⬝ᵥ c0 : ℤ) = 2 * u) :
    Isometric (discForm D) (cyclicFormN N u) := by
  haveI : NeZero N := ⟨by omega⟩
  apply isometric_cyclicFormN_of_witness D N hN hdet w v0 u
  · exact linHom_gmul_eq_zero_of_dvd D N w hker
  · exact hv0
  · rw [discForm_mk]
    simp only [discFormQ]
    rw [cyclicFormN_one (N := N) (by omega : N ≠ 1) u]
    rw [QZ.coe_eq_iff]
    refine ⟨0, ?_⟩
    rw [qform_eq_of_Gmul_eq D v0 c0 N (by omega) hGeq, hdot]
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp [hNQ]
    ring

/-! ### `N = 5`: the `A₄` Cartan matrix (non-square class `u = 2`) -/

def A4G : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 3, 2 => -1 | 3, 3 => 2
  | _, _ => 0

lemma A4G_det : A4G.det = 5 := by decide
lemma A4G_symm : A4G.IsSymm := by decide
lemma A4G_even : ∀ i, Even (A4G i i) := by decide

def A4Gram : EvenGram 4 where
  G := A4G
  isSymm := A4G_symm
  even_diag := A4G_even
  det_ne_zero := by rw [A4G_det]; norm_num

def A4L : Matrix (Fin 4) (Fin 4) ℤ :=
  !![12, 0, 0, 0; -6, 12, 0, 0; 0, -8, 12, 0; 0, 0, -9, 12]
def A4D : Fin 4 → ℤ := ![24, 18, 16, 15]
lemma A4_ldl : (1728 : ℤ) • A4G = A4L * Matrix.diagonal A4D * A4Lᵀ := by decide

lemma A4Gram_posDef : PosDefInt A4Gram.G := by
  apply posDefInt_of_integer_ldl_certificate (G := A4G) (L := A4L) (d := A4D) (m := 1728)
  · norm_num
  · intro i; fin_cases i <;> norm_num [A4D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A4L]
  · intro i; fin_cases i <;> norm_num [A4L]
  · exact A4_ldl

theorem realizes_5_nonSquare :
    PosDefInt A4Gram.G ∧ Isometric (discForm A4Gram) (cyclicFormN 5 2) := by
  refine ⟨A4Gram_posDef, ?_⟩
  have hdet : A4Gram.G.det.natAbs = 5 := by
    change A4G.det.natAbs = 5
    rw [A4G_det]; norm_num
  let w : Fin 4 → ℤ := fun i => (i.val : ℤ) + 1
  let v0 : Fin 4 → ℤ := fun i => if i.val = 0 then 1 else 0
  let c0 : Fin 4 → ℤ := fun i => 4 - (i.val : ℤ)
  apply isometric_cyclicFormN_concrete A4Gram 5 (by norm_num) hdet w v0 c0 2
  · intro j; fin_cases j <;> simp [A4Gram, A4G, w, Fin.sum_univ_four] <;> norm_num
  · simp [linHom, w, v0, Fin.sum_univ_four]
  · ext i; fin_cases i <;>
      simp [A4Gram, A4G, c0, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  · simp [v0, c0, dotProduct, Fin.sum_univ_four]

/-! ### `N = 7`: the `A₆` Cartan matrix (non-square class `u = 3`) -/

def A6G : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 3, 2 => -1 | 3, 3 => 2
  | 3, 4 => -1 | 4, 3 => -1 | 4, 4 => 2 | 4, 5 => -1 | 5, 4 => -1 | 5, 5 => 2
  | _, _ => 0

lemma A6G_det : A6G.det = 7 := by decide
lemma A6G_symm : A6G.IsSymm := by decide
lemma A6G_even : ∀ i, Even (A6G i i) := by decide

def A6Gram : EvenGram 6 where
  G := A6G
  isSymm := A6G_symm
  even_diag := A6G_even
  det_ne_zero := by rw [A6G_det]; norm_num

def A6L : Matrix (Fin 6) (Fin 6) ℤ :=
  !![60, 0, 0, 0, 0, 0;
     -30, 60, 0, 0, 0, 0;
     0, -40, 60, 0, 0, 0;
     0, 0, -45, 60, 0, 0;
     0, 0, 0, -48, 60, 0;
     0, 0, 0, 0, -50, 60]
def A6D : Fin 6 → ℤ := ![120, 90, 80, 75, 72, 70]
lemma A6_ldl : (216000 : ℤ) • A6G = A6L * Matrix.diagonal A6D * A6Lᵀ := by decide

lemma A6Gram_posDef : PosDefInt A6Gram.G := by
  apply posDefInt_of_integer_ldl_certificate (G := A6G) (L := A6L) (d := A6D) (m := 216000)
  · norm_num
  · intro i; fin_cases i <;> norm_num [A6D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A6L]
  · intro i; fin_cases i <;> norm_num [A6L]
  · exact A6_ldl

theorem realizes_7_nonSquare :
    PosDefInt A6Gram.G ∧ Isometric (discForm A6Gram) (cyclicFormN 7 3) := by
  refine ⟨A6Gram_posDef, ?_⟩
  have hdet : A6Gram.G.det.natAbs = 7 := by
    change A6G.det.natAbs = 7
    rw [A6G_det]; norm_num
  let w : Fin 6 → ℤ := fun i => (i.val : ℤ) + 1
  let v0 : Fin 6 → ℤ := fun i => if i.val = 0 then 1 else 0
  let c0 : Fin 6 → ℤ := fun i => 6 - (i.val : ℤ)
  apply isometric_cyclicFormN_concrete A6Gram 7 (by norm_num) hdet w v0 c0 3
  · intro j; fin_cases j <;> norm_num [A6Gram, A6G, w, Fin.sum_univ_six]
  · simp [linHom, w, v0, Fin.sum_univ_six]
  · ext i; fin_cases i <;>
      simp [A6Gram, A6G, c0, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
      norm_num
  · simp [v0, c0, dotProduct, Fin.sum_univ_six]

/-! ### `N = 9`: `E₈` with the first diagonal entry increased by `2` (`u = 2`) -/

def E8firstG : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => CartanMatrix.E₈ i j + (if i = 0 ∧ j = 0 then 2 else 0)

def E8firstU : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    if j.val = 0 then (if i = 0 then 9 else 2 * E8Inv i 0)
    else if i = j then 1 else 0

lemma E8Inv_mul_E8first : E8Inv * E8firstG = E8firstU := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E8Inv, E8firstG, E8firstU, CartanMatrix.E₈, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    ring

lemma E8firstU_lower : E8firstU.IsLowerTriangular := by
  intro i j hij
  have hne : i ≠ j := by
    intro h; subst h; exact lt_irrefl _ hij
  have hj0 : j.val ≠ 0 := by
    have hi := i.isLt
    have hj : i.val < j.val := hij
    omega
  have hjne : j ≠ 0 := by
    intro h; apply hj0; simp [h]
  simp [E8firstU, hj0, hjne, hne]

lemma E8firstU_det : E8firstU.det = 9 := by
  rw [Matrix.det_of_isLowerTriangular _ E8firstU_lower]
  simp [E8firstU, Fin.prod_univ_eight]

lemma E8first_det : E8firstG.det = 9 := by
  have h := congrArg Matrix.det E8Inv_mul_E8first
  rw [Matrix.det_mul, E8Inv_det, one_mul, E8firstU_det] at h
  exact h

lemma E8first_symm : E8firstG.IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E8firstG, CartanMatrix.E₈]

lemma E8first_even : ∀ i, Even (E8firstG i i) := by
  intro i
  fin_cases i <;> norm_num [E8firstG, CartanMatrix.E₈_diag]

lemma E8first_posDef : PosDefInt E8firstG := by
  intro v hv
  have hbase := E8_posDefInt v hv
  have hsum : (∑ i : Fin 8, ∑ j : Fin 8, v i * (((E8firstG i j : ℤ) : ℚ) * v j))
      = (∑ i : Fin 8, ∑ j : Fin 8, v i * (((CartanMatrix.E₈ i j : ℤ) : ℚ) * v j))
        + 2 * (v 0) ^ 2 := by
    simp [E8firstG, Fin.sum_univ_eight]
    ring
  rw [hsum]
  nlinarith [sq_nonneg (v 0)]

def E8firstGram : EvenGram 8 where
  G := E8firstG
  isSymm := E8first_symm
  even_diag := E8first_even
  det_ne_zero := by rw [E8first_det]; norm_num

theorem realizes_9_nonSquare :
    PosDefInt E8firstGram.G ∧ Isometric (discForm E8firstGram) (cyclicFormN 9 2) := by
  refine ⟨E8first_posDef, ?_⟩
  have hdet : E8firstGram.G.det.natAbs = 9 := by
    change E8firstG.det.natAbs = 9
    rw [E8first_det]; norm_num
  let c0 : Fin 8 → ℤ := fun i => match i.val with
    | 0 => 4 | 1 => 5 | 2 => 7 | 3 => 10 | 4 => 8 | 5 => 6 | 6 => 4 | _ => 2
  let w : Fin 8 → ℤ := fun i => 7 * c0 i
  let v0 : Fin 8 → ℤ := fun i => if i.val = 0 then 1 else 0
  have hcol : ∀ j : Fin 8, (∑ i : Fin 8, c0 i * E8firstG i j) =
      if j.val = 0 then 9 else 0 := by
    intro j
    fin_cases j <;>
      simp [c0, E8firstG, CartanMatrix.E₈, Fin.sum_univ_eight]
  apply isometric_cyclicFormN_concrete E8firstGram 9 (by norm_num) hdet w v0 c0 2
  · intro j
    have hwcol : (∑ i : Fin 8, w i * E8firstGram.G i j) =
        7 * (∑ i : Fin 8, c0 i * E8firstG i j) := by
      simp only [E8firstGram, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hwcol, hcol j]
    split_ifs with hj
    · norm_num
    · norm_num
  · have hcalc : linHom 9 w v0 = (((28 : ℤ)) : ZMod 9) := by
      simp [linHom, w, v0, c0, Fin.sum_univ_eight] <;> norm_num
    rw [hcalc]
    decide
  · have hGeq : E8firstGram.G.mulVec c0 = (9 : ℤ) • v0 := by
      funext i
      have hrow : (E8firstGram.G.mulVec c0) i = ∑ j, c0 j * E8firstG j i := by
        simp only [E8firstGram, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [E8first_symm.apply j i]
        ring
      rw [hrow, hcol i]
      fin_cases i <;> simp [v0]
    exact hGeq
  · simp [v0, c0, dotProduct, Fin.sum_univ_eight] <;> norm_num

/-! ### `N = 11` (rank 6, `u = 10`) and `N = 13` (rank 4, `u = 5`) -/

def G11G : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 2, 4 => -1 | 3, 2 => -1
  | 3, 3 => 4 | 3, 4 => -1 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => 2
  | 4, 5 => 1 | 5, 4 => 1 | 5, 5 => 6
  | _, _ => 0

lemma G11G_det : G11G.det = 11 := by decide
lemma G11G_symm : G11G.IsSymm := by decide
lemma G11G_even : ∀ i, Even (G11G i i) := by decide

def G11Gram : EvenGram 6 where
  G := G11G
  isSymm := G11G_symm
  even_diag := G11G_even
  det_ne_zero := by rw [G11G_det]; norm_num

def G11L : Matrix (Fin 6) (Fin 6) ℤ :=
  !![156, 0, 0, 0, 0, 0;
     78, 156, 0, 0, 0, 0;
     0, -104, 156, 0, 0, 0;
     0, 0, -117, 156, 0, 0;
     0, 0, -117, -84, 156, 0;
     0, 0, 0, 0, 507, 156]
def G11D : Fin 6 → ℤ := ![312, 234, 208, 507, 48, 429]
lemma G11_ldl : (3796416 : ℤ) • G11G = G11L * Matrix.diagonal G11D * G11Lᵀ := by decide

lemma G11Gram_posDef : PosDefInt G11Gram.G := by
  apply posDefInt_of_integer_ldl_certificate (G := G11G) (L := G11L) (d := G11D) (m := 3796416)
  · norm_num
  · intro i; fin_cases i <;> norm_num [G11D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [G11L]
  · intro i; fin_cases i <;> norm_num [G11L]
  · exact G11_ldl

theorem realizes_11_nonSquare :
    PosDefInt G11Gram.G ∧ Isometric (discForm G11Gram) (cyclicFormN 11 10) := by
  refine ⟨G11Gram_posDef, ?_⟩
  have hdet : G11Gram.G.det.natAbs = 11 := by
    change G11G.det.natAbs = 11
    rw [G11G_det]; norm_num
  let w : Fin 6 → ℤ := fun i => match i.val with
    | 0 => 1 | 1 => 9 | 2 => 8 | 3 => 3 | 4 => 4 | _ => 3
  let v0 : Fin 6 → ℤ := fun i => if i.val = 0 then 1 else 0
  let c0 : Fin 6 → ℤ := fun i => match i.val with
    | 0 => 20 | 1 => -29 | 2 => -38 | 3 => -17 | 4 => -30 | _ => 5
  apply isometric_cyclicFormN_concrete G11Gram 11 (by norm_num) hdet w v0 c0 10
  · intro j; fin_cases j <;> norm_num [G11Gram, G11G, w, Fin.sum_univ_six]
  · simp [linHom, w, v0, Fin.sum_univ_six]
  · ext i; fin_cases i <;>
      simp [G11Gram, G11G, c0, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
      norm_num
  · simp [v0, c0, dotProduct, Fin.sum_univ_six]

def G13G : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => -1
  | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 3, 2 => -1 | 3, 3 => 4
  | _, _ => 0

lemma G13G_det : G13G.det = 13 := by decide
lemma G13G_symm : G13G.IsSymm := by decide
lemma G13G_even : ∀ i, Even (G13G i i) := by decide

def G13Gram : EvenGram 4 where
  G := G13G
  isSymm := G13G_symm
  even_diag := G13G_even
  det_ne_zero := by rw [G13G_det]; norm_num

def G13L : Matrix (Fin 4) (Fin 4) ℤ :=
  !![12, 0, 0, 0; 6, 12, 0, 0; 0, -8, 12, 0; 0, 0, -9, 12]
def G13D : Fin 4 → ℤ := ![24, 18, 16, 39]
lemma G13_ldl : (1728 : ℤ) • G13G = G13L * Matrix.diagonal G13D * G13Lᵀ := by decide

lemma G13Gram_posDef : PosDefInt G13Gram.G := by
  apply posDefInt_of_integer_ldl_certificate (G := G13G) (L := G13L) (d := G13D) (m := 1728)
  · norm_num
  · intro i; fin_cases i <;> norm_num [G13D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [G13L]
  · intro i; fin_cases i <;> norm_num [G13L]
  · exact G13_ldl

theorem realizes_13_nonSquare :
    PosDefInt G13Gram.G ∧ Isometric (discForm G13Gram) (cyclicFormN 13 5) := by
  refine ⟨G13Gram_posDef, ?_⟩
  have hdet : G13Gram.G.det.natAbs = 13 := by
    change G13G.det.natAbs = 13
    rw [G13G_det]; norm_num
  let w : Fin 4 → ℤ := fun i => match i.val with
    | 0 => 1 | 1 => 11 | 2 => 10 | _ => 9
  let v0 : Fin 4 → ℤ := fun i => if i.val = 0 then 1 else 0
  let c0 : Fin 4 → ℤ := fun i => match i.val with
    | 0 => 10 | 1 => -7 | 2 => -4 | _ => -1
  apply isometric_cyclicFormN_concrete G13Gram 13 (by norm_num) hdet w v0 c0 5
  · intro j; fin_cases j <;> norm_num [G13Gram, G13G, w, Fin.sum_univ_four]
  · simp [linHom, w, v0, Fin.sum_univ_four]
  · ext i; fin_cases i <;>
      simp [G13Gram, G13G, c0, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  · simp [v0, c0, dotProduct, Fin.sum_univ_four]

/-! ## The square-class realization for every odd `N > 1` -/

theorem exists_positive_definite_cyclicFormN_one {N : ℕ} (hN : 1 < N) (hodd : Odd N) :
    ∃ (n : ℕ) (D : EvenGram n), PosDefInt D.G ∧
      Isometric (discForm D) (cyclicFormN N 1) := by
  obtain ⟨k, hk⟩ := hodd
  have hmod : N % 4 = 1 ∨ N % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · let a := (N - 1) / 4
    have hNform : N = 4 * a + 1 := by omega
    have ha : 1 ≤ a := by omega
    rcases realizes_E8_1mod4 a ha with ⟨hpos, hiso⟩
    refine ⟨8, E8modGram a, hpos, ?_⟩
    rwa [hNform]
  · let a := (N - 3) / 4
    have hNform : N = 4 * a + 3 := by omega
    rcases realizes_rank2_3mod4 a with ⟨hpos, hiso⟩
    refine ⟨2, rank2Gram a, hpos, ?_⟩
    rwa [hNform]



/-! ## Axiom audit -/

#print axioms PaperA.isometric_cyclicFormN_of_witness
#print axioms PaperA.realizes_rank2_3mod4
#print axioms PaperA.realizes_E8_1mod4
#print axioms PaperA.exists_positive_definite_cyclicFormN_one
#print axioms PaperA.realizes_5_nonSquare
#print axioms PaperA.realizes_7_nonSquare
#print axioms PaperA.realizes_9_nonSquare
#print axioms PaperA.realizes_11_nonSquare
#print axioms PaperA.realizes_13_nonSquare

end PaperA
