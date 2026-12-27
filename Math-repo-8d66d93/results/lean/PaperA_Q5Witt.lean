/-
  Paper A, §9 (Q5), Theorem `thm:q5witt` ("Failure of Witt cancellation").

  Self-contained Lean 4 formalisation (imports Mathlib only).

  The theorem proved here is:
  * `B₂ = C₁(1) ⊕ C₂(7) ≅ (ℤ/2 × ℤ/4, x²/4 + 7y²/8)` is real;
  * `C = C₁(1) ⊕ C₃(3) ≅ (ℤ/2 × ℤ/8, x²/4 + 3y²/16)` is chiral
    (witness: `N_C(3/16) = 2`, `N_C(13/16) = 0`) and metabolic with `c(C) = 0`;
  * `C' = C₁(3) ⊕ C₃(1) ≅ -C`;
  * `B₂ ⊕ C ≅ B₂ ⊕ C'` via the explicit generator map
    `e₁ ↦ (0,2,1,0)`, `e₂ ↦ (0,1,1,2)`, `e₃ ↦ (1,0,0,0)`, `e₄ ↦ (0,1,1,3)`;
  * hence Witt cancellation fails while `C ≇ C'`.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open scoped Classical

namespace PaperA

/-! ## The value group `ℝ/ℤ` and the exponential map -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The canonical character `ℝ/ℤ → ℂ`, `x ↦ exp(2π i x)`. -/
noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by
  simp [cexp]

lemma cexp_add (x y : QZ) : cexp (x + y) = cexp x * cexp y := by
  simp [cexp, AddCircle.toCircle_add]

lemma cexp_neg (x : QZ) : cexp (-x) = star (cexp x) := by
  rw [cexp, cexp, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

lemma cexp_eq_one_iff (x : QZ) : cexp x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : AddCircle.toCircle x = (AddCircle.toCircle (0 : QZ)) := by
      apply Subtype.ext
      simpa [cexp] using h
    exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) h1
  · rintro rfl
    simp

lemma cexp_ne_zero (x : QZ) : cexp x ≠ 0 := by
  intro h
  have h1 := cexp_add x (-x)
  rw [add_neg_cancel, cexp_zero, h, zero_mul] at h1
  exact zero_ne_one h1.symm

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

end IsQuadraticForm

end Quadratic

/-! ## Orthogonal sums -/

/-- Orthogonal sum of two quadratic forms on `A × B`. -/
def orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

section Orth

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma polar_orth (q₁ : A → QZ) (q₂ : B → QZ) (x z : A × B) :
    polar (orth q₁ q₂) x z = polar q₁ x.1 z.1 + polar q₂ x.2 z.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsQuadraticForm (orth q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [orth, h₁.map_zero, h₂.map_zero]
  · intro x
    simp [orth, h₁.map_neg, h₂.map_neg]
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add, h₁.polar_add_left, h₂.polar_add_left]
    abel
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add, h₁.polar_add_right, h₂.polar_add_right]
    abel

lemma isNonDegenerate_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂)
    (hnd₁ : IsNonDegenerate q₁) (hnd₂ : IsNonDegenerate q₂) :
    IsNonDegenerate (orth q₁ q₂) := by
  intro x hx
  have hx1 : x.1 = 0 := by
    apply hnd₁ x.1
    intro y
    have h := hx (y, 0)
    rw [polar_orth] at h
    simpa [h₂.polar_zero_right] using h
  have hx2 : x.2 = 0 := by
    apply hnd₂ x.2
    intro y
    have h := hx (0, y)
    rw [polar_orth] at h
    simpa [h₁.polar_zero_right] using h
  exact Prod.ext hx1 hx2

end Orth

/-! ## Rational classes in `ℝ/ℤ` -/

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

lemma QZ.coe_div_two_pow_eq_iff {K : ℕ} {a b : ℤ} :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = ((((b : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (2 ^ K)) = (b : ZMod (2 ^ K)) := by
  have hcast : ((2 : ℝ) ^ K) = ((2 ^ K : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact QZ.coe_div_eq_iff (pow_ne_zero K (by norm_num))

lemma QZ.coe_div_add2' (K : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) + ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A + B : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma QZ.coe_div_zero2' (K : ℕ) :
    (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) = 0 := by
  simp

lemma QZ.neg_div_two_pow (a : ℤ) (K : ℕ) :
    - ((((a : ℝ) / ((2 : ℝ) ^ K)) : QZ)) =
      ((((-a : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  have hR : (((-a : ℤ) : ℝ) / ((2 : ℝ) ^ K)) = - ((a : ℝ) / ((2 : ℝ) ^ K)) := by
    push_cast
    ring
  rw [hR]
  exact (AddCircle.coe_neg (p := (1 : ℝ)) (x := ((a : ℝ) / ((2 : ℝ) ^ K)))).symm

lemma QZ.frac3_add (a b c : ℤ) (K : ℕ) :
    ((((a : ℝ) / ((2 : ℝ) ^ K)) : QZ)) +
        (((((b : ℝ) / ((2 : ℝ) ^ K)) : QZ)) + ((((c : ℝ) / ((2 : ℝ) ^ K)) : QZ)))
      = ((((a + b + c : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : QZ) := by
  rw [QZ.coe_div_add2' (K := K) (A := b) (B := c)]
  rw [QZ.coe_div_add2' (K := K) (A := a) (B := b + c)]
  congr 1
  push_cast
  ring

/-! ## Gauss sums and phases -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

lemma gaussSum_orth {B : Type*} [AddCommGroup B] [Fintype B]
    (q₁ : A → QZ) (q₂ : B → QZ) :
    gaussSum (orth q₁ q₂) = gaussSum q₁ * gaussSum q₂ := by
  simp only [gaussSum, orth, cexp_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma tau_orth {B : Type*} [AddCommGroup B] [Fintype B]
    (q₁ : A → QZ) (q₂ : B → QZ) :
    tau (orth q₁ q₂) = tau q₁ * tau q₂ := by
  simp only [tau, gaussSum_orth, Fintype.card_prod]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  field_simp

/-- Orthogonality of a nontrivial additive character: `∑_a cexp (φ a) = 0` for `φ ≠ 0`. -/
lemma sum_cexp_addHom_eq_zero {φ : A →+ QZ} (hφ : φ ≠ 0) :
    ∑ a : A, cexp (φ a) = 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (AddMonoidHom.ext h)
  have hshift : ∑ a : A, cexp (φ (a + x₀)) = ∑ a : A, cexp (φ a) :=
    Equiv.sum_comp (Equiv.addRight x₀) (fun a => cexp (φ a))
  have h2 : ∑ a : A, cexp (φ (a + x₀)) = (∑ a : A, cexp (φ a)) * cexp (φ x₀) := by
    simp only [map_add, cexp_add, Finset.sum_mul]
  rw [h2] at hshift
  have hne : cexp (φ x₀) ≠ 1 := fun h => hx₀ ((cexp_eq_one_iff _).mp h)
  have h3 : (∑ a : A, cexp (φ a)) * (cexp (φ x₀) - 1) = 0 := by
    rw [mul_sub, mul_one, hshift, sub_self]
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne)

end GaussSum

/-- `ζ₈ = exp(2πi/8)`. -/
noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

/-- `c` is a Gauss-sum phase of `q` if `τ(q) = ζ₈^c`. -/
def HasPhase {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (c : ZMod 8) : Prop :=
  tau q = zeta8 ^ c.val

/-! ## Isometries, anti-isometries and Lagrangians -/

/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-- An anti-isometry of a quadratic form: an additive automorphism negating `q`. -/
def IsAntiIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

/-- A Lagrangian subgroup: totally isotropic and maximal. -/
def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-! ## The `C_r(t)` blocks -/

lemma odd_iff_not_dvd_two_int {z : ℤ} : Odd z ↔ ¬ (2 : ℤ) ∣ z := by
  constructor
  · rintro ⟨k, rfl⟩ h
    obtain ⟨m, hm⟩ := h
    omega
  · intro h
    have h0 : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases h0 with h0 | h0
    · exfalso; apply h; exact ⟨z / 2, by omega⟩
    · exact Int.odd_iff.mpr h0

lemma exists_int_mul_sub_dvd_of_not_dvd_prime_pow {p K : ℕ} (hp : p.Prime)
    {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    ∃ t : ℤ, (p ^ K : ℤ) ∣ t * u - v := by
  classical
  have hnot : ¬ p ∣ u.natAbs := by
    intro h
    apply hu
    rw [← Int.natAbs_dvd_natAbs]
    simpa using h
  have hcop_nat : Nat.Coprime u.natAbs (p ^ K) := by
    exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hnot)).pow_right K
  have hcop : IsCoprime ((p ^ K : ℕ) : ℤ) u := by
    rw [Int.isCoprime_iff_nat_coprime]
    have hcomm : Nat.Coprime (p ^ K) u.natAbs := Nat.coprime_comm.mp hcop_nat
    simpa using hcomm
  set n : ℕ := p ^ K with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact pow_ne_zero K hp.ne_zero
  haveI : NeZero n := ⟨hn0⟩
  have hunit : IsUnit ((u : ZMod n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    simpa [hn] using hcop
  let z : ZMod n := (v : ZMod n) * ((u : ZMod n))⁻¹
  let t : ℤ := (z.val : ℤ)
  refine ⟨t, ?_⟩
  have hzt : ((t : ℤ) : ZMod n) = z := by
    simp only [t]
    push_cast
    exact ZMod.natCast_zmod_val z
  have hmul : ((t * u - v : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, hzt]
    have hu_inv : ((u : ZMod n))⁻¹ * (u : ZMod n) = 1 :=
      ZMod.inv_mul_of_unit _ hunit
    simp only [z]
    calc (v : ZMod n) * (u : ZMod n)⁻¹ * (u : ZMod n) - (v : ZMod n)
        = (v : ZMod n) * ((u : ZMod n)⁻¹ * (u : ZMod n)) - (v : ZMod n) := by ring
      _ = (v : ZMod n) * 1 - (v : ZMod n) := by rw [hu_inv]
      _ = 0 := by ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (t * u - v) n).mp hmul
  simpa [hn] using hdvd

noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)

lemma polar_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) (x y : ZMod (2 ^ r)) :
    polar (Cform r t) x y =
      ((((t * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have hS0 : (x + y).val = (x.val + y.val) % (2 ^ r) := ZMod.val_add x y
  have hdm : (2 ^ r) * ((x.val + y.val) / (2 ^ r)) + (x.val + y.val) % (2 ^ r) = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) (2 ^ r)
  let k : ℕ := (x.val + y.val) / (2 ^ r)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) - (k : ℤ) * (2 : ℤ) ^ r := by
    have hval : (x + y).val + (2 ^ r) * k = x.val + y.val := by
      rw [hS0]; dsimp [k]; rw [add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + ((2 ^ r : ℕ) : ℤ) * (k : ℤ) = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    push_cast at hvalZ
    linarith
  simp only [polar, Cform]
  rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [QZ.coe_eq_iff]
  let m : ℤ := - t * (k : ℤ) * (((x.val : ℤ) + (y.val : ℤ)) - (k : ℤ) * (2 : ℤ) ^ (r - 1))
  refine ⟨m, ?_⟩
  have hN : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr']
    rw [pow_succ]
    ring
  have hD : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by
    rw [pow_succ]
    ring
  have keyZ : t * (((x + y).val : ℤ)) ^ 2 - t * (x.val : ℤ) ^ 2 - t * (y.val : ℤ) ^ 2
      - 2 * t * (x.val : ℤ) * (y.val : ℤ) = m * (2 : ℤ) ^ (r + 1) := by
    dsimp [m]
    rw [hS, hD, hN]
    ring
  have keyR : (t : ℝ) * ((((x + y).val : ℤ) : ℝ)) ^ 2 - (t : ℝ) * (((x.val : ℤ) : ℝ)) ^ 2
      - (t : ℝ) * (((y.val : ℤ) : ℝ)) ^ 2
      - 2 * (t : ℝ) * (((x.val : ℤ) : ℝ)) * (((y.val : ℤ) : ℝ))
      = (m : ℝ) * ((2 : ℝ) ^ (r + 1)) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) keyZ
    push_cast at h
    exact h
  have hDr : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hDpos : ((2 : ℝ) ^ (r + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hDpos, hDr]
  have keyR2 := congrArg (fun z : ℝ => z * (2 : ℝ) ^ r) keyR
  push_cast at keyR2 ⊢
  ring_nf at keyR2 ⊢
  exact keyR2.symm

lemma isQuadraticForm_C_block (r : ℕ) (hr : 1 ≤ r) (t : ℤ) :
    IsQuadraticForm (Cform r t) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Cform r t 0 = 0
    simp [Cform]
  · intro x
    simp only [Cform]
    rw [QZ.coe_div_two_pow_eq_iff (K := r + 1)]
    by_cases hx : x = 0
    · simp [hx]
    · have hval : ((-x).val : ℤ) = ((2 ^ r : ℕ) : ℤ) - (x.val : ℤ) := by
        have h := ZMod.neg_val x
        simp only [hx, if_false] at h
        have hxlt : x.val < 2 ^ r := ZMod.val_lt x
        have h2 : ((2 ^ r - x.val : ℕ) : ℤ) = ((2 ^ r : ℕ) : ℤ) - (x.val : ℤ) := by omega
        rw [h, h2]
      have hfac : t * (((2 ^ r : ℕ) : ℤ) - (x.val : ℤ)) ^ 2 - t * (x.val : ℤ) ^ 2
          = ((2 ^ (r + 1) : ℕ) : ℤ) * (t * (((2 ^ (r - 1) : ℕ) : ℤ) - (x.val : ℤ))) := by
        have hN : ((2 ^ r : ℕ) : ℤ) = 2 * ((2 ^ (r - 1) : ℕ) : ℤ) := by
          have hr' : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr']
          rw [pow_succ]
          push_cast
          ring
        have hD : ((2 ^ (r + 1) : ℕ) : ℤ) = 2 * ((2 ^ r : ℕ) : ℤ) := by
          rw [pow_succ]
          push_cast
          ring
        rw [hD, hN]
        ring
      have hzero : ((t * ((-x).val : ℤ) ^ 2 - t * (x.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) = 0 := by
        rw [hval, hfac]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_, rfl⟩
      have hsub : ((t * ((-x).val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) -
          ((t * (x.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ (r + 1))) = 0 := by
        simpa [Int.cast_sub] using hzero
      exact sub_eq_zero.mp hsub
  · intro x y z
    rw [polar_C_block r hr t (x + y) z, polar_C_block r hr t x z, polar_C_block r hr t y z]
    rw [QZ.coe_div_add2' (K := r) (A := t * (x.val : ℤ) * (z.val : ℤ)) (B := t * (y.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    have hvaladd : (((x + y).val : ℕ) : ZMod (2 ^ r)) =
        (x : ZMod (2 ^ r)) + (y : ZMod (2 ^ r)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_C_block r hr t x (y + z), polar_C_block r hr t x y, polar_C_block r hr t x z]
    rw [QZ.coe_div_add2' (K := r) (A := t * (x.val : ℤ) * (y.val : ℤ)) (B := t * (x.val : ℤ) * (z.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    have hvaladd : (((y + z).val : ℕ) : ZMod (2 ^ r)) =
        (y : ZMod (2 ^ r)) + (z : ZMod (2 ^ r)) := by
      rw [ZMod.natCast_zmod_val]
    rw [hvaladd]
    simp only [ZMod.natCast_zmod_val]
    ring

lemma isNonDegenerate_C_block (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : Odd t) :
    IsNonDegenerate (Cform r t) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  intro x hx
  let one : ZMod (2 ^ r) := 1
  have h1 := hx one
  rw [polar_C_block r hr t x one] at h1
  have h2r : 2 ^ r ≠ 1 := by
    have hgt : 1 < 2 ^ r := Nat.one_lt_pow (n := r) (a := 2) (by omega) (by norm_num)
    omega
  have honeval : (one.val : ℤ) = 1 := by
    dsimp [one]
    rw [ZMod.val_one'' h2r]
    norm_num
  rw [honeval] at h1
  simp only [mul_one] at h1
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' r
  rw [← h0] at h1
  have hmod : ((t * (x.val : ℤ) : ℤ) : ZMod (2 ^ r)) = 0 := by
    simpa using (QZ.coe_div_two_pow_eq_iff (K := r)).mp h1
  have hxmod : (t : ZMod (2 ^ r)) * x = 0 := by
    have h := hmod
    push_cast at h
    rwa [ZMod.natCast_zmod_val] at h
  have hunit : IsUnit (t : ZMod (2 ^ r)) := by
    have hndvd : ¬ (2 : ℤ) ∣ t := odd_iff_not_dvd_two_int.mp ht
    obtain ⟨a, ha⟩ := exists_int_mul_sub_dvd_of_not_dvd_prime_pow
      (p := 2) (K := r) Nat.prime_two (u := t) (v := 1) hndvd
    have hz : (((a * t - 1 : ℤ)) : ZMod (2 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    have hcast : (((a * t - 1 : ℤ)) : ZMod (2 ^ r)) =
        (a : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) - 1 := by
      push_cast
      ring
    rw [hcast] at hz
    have hat : (a : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) = 1 := sub_eq_zero.mp hz
    exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact hat⟩
  exact (IsUnit.mul_right_eq_zero hunit).mp hxmod

lemma isFiniteMetricGroup_C_block (r : ℕ) (t : ℤ) (hr : 1 ≤ r) (ht : Odd t) :
    IsFiniteMetricGroup (Cform r t) :=
  ⟨isQuadraticForm_C_block r hr t, isNonDegenerate_C_block r t hr ht⟩


/-! ## The three forms of Theorem `thm:q5witt` -/

/-- `B₂ = C₁(1) ⊕ C₂(7)` on `ℤ/2 × ℤ/4`. -/
noncomputable abbrev B2Ty := ZMod 2 × ZMod 4
/-- `C = C₁(1) ⊕ C₃(3)` and its relatives on `ℤ/2 × ℤ/8`. -/
noncomputable abbrev CTy := ZMod 2 × ZMod 8
/-- The ambient group `B₂ × C` (source coordinates). -/
noncomputable abbrev AmbTy := B2Ty × CTy

noncomputable def qB2 : B2Ty → QZ := orth (Cform 1 1) (Cform 2 7)
noncomputable def qC : CTy → QZ := orth (Cform 1 1) (Cform 3 3)
noncomputable def qC' : CTy → QZ := orth (Cform 1 3) (Cform 3 1)

noncomputable def qAmbSrc : AmbTy → QZ := orth qB2 qC
noncomputable def qAmbTgt : AmbTy → QZ := orth qB2 qC'

lemma Cform1_eq_denom8 (t : ℤ) (x : ZMod 2) :
    Cform 1 t x = ((((2 * t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
  rw [Cform, QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  norm_num
  ring

lemma Cform1_eq_denom16 (t : ℤ) (x : ZMod 2) :
    Cform 1 t x = ((((4 * t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
  rw [Cform, QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  norm_num
  ring

lemma Cform2_eq_denom8 (t : ℤ) (x : ZMod 4) :
    Cform 2 t x = ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ) := by
  rw [Cform]
  norm_num

lemma Cform3_eq_denom16 (t : ℤ) (x : ZMod 8) :
    Cform 3 t x = ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
  rw [Cform]
  norm_num

lemma qB2_formula (x : B2Ty) :
    qB2 x = (((((2 * (x.1.val : ℤ) ^ 2 + 7 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 8 : ℝ) : QZ)) := by
  simp only [qB2, orth, Cform1_eq_denom8, Cform2_eq_denom8, mul_one]
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
  rw [← QZ.coe_div_add2' (K := 3) (A := 2 * (x.1.val : ℤ) ^ 2)
    (B := 7 * (x.2.val : ℤ) ^ 2)]

lemma qC_formula (x : CTy) :
    qC x = (((((4 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qC, orth, Cform1_eq_denom16, Cform3_eq_denom16, mul_one]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [← QZ.coe_div_add2' (K := 4) (A := 4 * (x.1.val : ℤ) ^ 2)
    (B := 3 * (x.2.val : ℤ) ^ 2)]

lemma qC'_formula (x : CTy) :
    qC' x = (((((12 * (x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2 : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  simp only [qC', orth, Cform1_eq_denom16, Cform3_eq_denom16, mul_one, one_mul]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [show (4 * 3 : ℤ) = 12 by norm_num]
  rw [← QZ.coe_div_add2' (K := 4) (A := 12 * (x.1.val : ℤ) ^ 2)
    (B := (x.2.val : ℤ) ^ 2)]

lemma isQuadraticForm_qB2 : IsQuadraticForm qB2 :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 2 (by norm_num) 7)

lemma isNonDegenerate_qB2 : IsNonDegenerate qB2 :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 2 (by norm_num) 7)
    (isNonDegenerate_C_block 1 1 (by norm_num) (by decide))
    (isNonDegenerate_C_block 2 7 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qB2 : IsFiniteMetricGroup qB2 :=
  ⟨isQuadraticForm_qB2, isNonDegenerate_qB2⟩

lemma isQuadraticForm_qC : IsQuadraticForm qC :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 3 (by norm_num) 3)

lemma isNonDegenerate_qC : IsNonDegenerate qC :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 1)
    (isQuadraticForm_C_block 3 (by norm_num) 3)
    (isNonDegenerate_C_block 1 1 (by norm_num) (by decide))
    (isNonDegenerate_C_block 3 3 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qC : IsFiniteMetricGroup qC :=
  ⟨isQuadraticForm_qC, isNonDegenerate_qC⟩

lemma isQuadraticForm_qC' : IsQuadraticForm qC' :=
  isQuadraticForm_orth (isQuadraticForm_C_block 1 (by norm_num) 3)
    (isQuadraticForm_C_block 3 (by norm_num) 1)

lemma isNonDegenerate_qC' : IsNonDegenerate qC' :=
  isNonDegenerate_orth (isQuadraticForm_C_block 1 (by norm_num) 3)
    (isQuadraticForm_C_block 3 (by norm_num) 1)
    (isNonDegenerate_C_block 1 3 (by norm_num) (by decide))
    (isNonDegenerate_C_block 3 1 (by norm_num) (by decide))

lemma isFiniteMetricGroup_qC' : IsFiniteMetricGroup qC' :=
  ⟨isQuadraticForm_qC', isNonDegenerate_qC'⟩

/-! ### `B₂` is real -/

def eB2 : B2Ty →+ B2Ty where
  toFun p := (p.1 + (p.2.val : ZMod 2), 2 * (p.1.val : ZMod 4) + p.2)
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp; decide +revert
    · dsimp; decide +revert

noncomputable def eB2Equiv : B2Ty ≃+ B2Ty := AddEquiv.ofBijective eB2 (by decide)

lemma qB2_formula16 (x : B2Ty) :
    qB2 x = (((((2 * (2 * (x.1.val : ℤ) ^ 2 + 7 * (x.2.val : ℤ) ^ 2) : ℤ) : ℝ) / 16 : ℝ) : QZ)) := by
  rw [qB2_formula]
  rw [QZ.coe_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

theorem B2_real : Isometric qB2 (-qB2) := by
  refine ⟨eB2Equiv, ?_⟩
  intro v
  change - qB2 (eB2Equiv v) = qB2 v
  have he : eB2Equiv v = eB2 v := rfl
  rw [he, qB2_formula (eB2 v), qB2_formula v]
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 3)]
  dsimp [eB2]
  decide +revert

/-! ### Value counts and chirality of `C` -/

/-- The fibre-count function `N_q(a) = #{x : q(x) = a/16}`. -/
noncomputable def N_C (a : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : CTy => qC x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ))).card

noncomputable def N_C' (a : ℤ) : ℕ :=
  (Finset.univ.filter (fun x : CTy => qC' x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ))).card

def numC (x : CTy) : ZMod 16 :=
  ((4 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 16)

def numC' (x : CTy) : ZMod 16 :=
  ((12 * (x.1.val : ℤ) ^ 2 + (x.2.val : ℤ) ^ 2 : ℤ) : ZMod 16)

lemma qC_eq_iff_num (x : CTy) (a : ℤ) :
    qC x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ) ↔ numC x = (a : ZMod 16) := by
  rw [qC_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  norm_num [numC]

lemma qC'_eq_iff_num (x : CTy) (a : ℤ) :
    qC' x = ((((a : ℤ) : ℝ) / 16 : ℝ) : QZ) ↔ numC' x = (a : ZMod 16) := by
  rw [qC'_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  norm_num [numC']

lemma N_C_eq (a : ℤ) :
    N_C a = (Finset.univ.filter (fun x : CTy => numC x = (a : ZMod 16))).card := by
  unfold N_C
  congr 1
  apply Finset.filter_congr
  intro x _
  exact qC_eq_iff_num x a

lemma N_C'_eq (a : ℤ) :
    N_C' a = (Finset.univ.filter (fun x : CTy => numC' x = (a : ZMod 16))).card := by
  unfold N_C'
  congr 1
  apply Finset.filter_congr
  intro x _
  exact qC'_eq_iff_num x a

lemma N_C_three : N_C 3 = 2 := by
  rw [N_C_eq]; decide

lemma N_C_thirteen : N_C 13 = 0 := by
  rw [N_C_eq]; decide

lemma N_C'_three : N_C' 3 = 0 := by
  rw [N_C'_eq]; decide

lemma N_C'_thirteen : N_C' 13 = 2 := by
  rw [N_C'_eq]; decide

lemma card_filter_eq_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q : A → QZ} {q' : B → QZ} (h : Isometric q q') (a : QZ) :
    (Finset.univ.filter (fun x : A => q x = a)).card =
      (Finset.univ.filter (fun y : B => q' y = a)).card := by
  classical
  obtain ⟨e, he⟩ := h
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [he x, hx.2]⟩
  · intro x1 x2 _ _ h
    exact e.injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := he (e.symm y)
    simp only [e.apply_symm_apply] at h
    rw [← h]
    exact hy.2

theorem C_chiral : ¬ Isometric qC (-qC) := by
  classical
  intro h
  have hcnt := card_filter_eq_of_isometric h (a := ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))
  have hleft : (Finset.univ.filter (fun x : CTy => qC x = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 2 :=
    N_C_three
  have hright : (Finset.univ.filter (fun y : CTy => (-qC) y = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 0 := by
    have h13 : - ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ) = ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
      rw [QZ.neg_div_two_pow]
      rw [QZ.coe_eq_iff]
      refine ⟨-1, ?_⟩
      push_cast
      ring
    have hf : (Finset.univ.filter (fun y : CTy => (-qC) y = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ)))
        = (Finset.univ.filter (fun y : CTy => qC y = ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ))) := by
      apply Finset.filter_congr
      intro y _
      simp only [Pi.neg_apply]
      constructor
      · intro hy
        calc qC y = - (- qC y) := by simp
          _ = - ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by rw [hy]
          _ = ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ) := h13
      · intro hy
        calc - qC y = - ((((13 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by rw [hy]
          _ = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ) := by
            rw [← h13, neg_neg]
    rw [hf]
    exact N_C_thirteen
  rw [hleft, hright] at hcnt
  exact absurd hcnt (by norm_num)

theorem C_not_iso_C' : ¬ Isometric qC qC' := by
  classical
  intro h
  have hcnt := card_filter_eq_of_isometric h (a := ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))
  have hleft : (Finset.univ.filter (fun x : CTy => qC x = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 2 :=
    N_C_three
  have hright : (Finset.univ.filter (fun y : CTy => qC' y = ((((3 : ℤ) : ℝ) / 16 : ℝ) : QZ))).card = 0 :=
    N_C'_three
  rw [hleft, hright] at hcnt
  exact absurd hcnt (by norm_num)

/-! ### `C' ≅ -C` -/

def eC' : CTy →+ CTy where
  toFun p := (p.1 + (p.2.val : ZMod 2), 4 * (p.1.val : ZMod 8) + p.2)
  map_zero' := by decide
  map_add' := by
    intro p q
    apply Prod.ext
    · dsimp; decide +revert
    · dsimp; decide +revert

noncomputable def eC'Equiv : CTy ≃+ CTy := AddEquiv.ofBijective eC' (by decide)

theorem C'_iso_neg_C : Isometric (-qC) qC' := by
  refine ⟨eC'Equiv, ?_⟩
  intro v
  change qC' (eC'Equiv v) = - qC v
  have he : eC'Equiv v = eC' v := rfl
  rw [he, qC'_formula (eC' v), qC_formula v]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  dsimp [eC']
  decide +revert

/-! ### The explicit Lagrangian of `C` and the phase `c(C) = 0` -/

lemma polar_qC_formula (x y : CTy) :
    polar qC x y =
      (((((4 * (x.1.val : ℤ) * (y.1.val : ℤ) + 3 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ℝ) / 8 : ℝ) : QZ)) := by
  simp only [qC, polar_orth]
  rw [polar_C_block 1 (by norm_num) 1 x.1 y.1, polar_C_block 3 (by norm_num) 3 x.2 y.2]
  have h1 : (((((1 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : QZ))
      = (((((4 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) : QZ)) := by
    have hR : (((1 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1))
        = (((4 * (x.1.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 3)) := by
      push_cast
      norm_num
      ring
    rw [hR]
  rw [h1, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← QZ.coe_div_add2' (K := 3)
    (A := 4 * (x.1.val : ℤ) * (y.1.val : ℤ))
    (B := 3 * (x.2.val : ℤ) * (y.2.val : ℤ))]

def lagHomFun (p : CTy) : ZMod 4 :=
  (p.2.val : ZMod 4) - 2 * (p.1.val : ZMod 4)

def lagHom : CTy →+ ZMod 4 where
  toFun := lagHomFun
  map_zero' := by decide
  map_add' := by
    intro p q
    dsimp [lagHomFun]
    decide +revert

/-- The Lagrangian subgroup `L = {(0,0),(0,4),(1,2),(1,6)} ≤ C`. -/
def L : AddSubgroup CTy := lagHom.ker

lemma mem_L_iff (x : CTy) : x ∈ L ↔ lagHom x = 0 :=
  AddMonoidHom.mem_ker

lemma qC_eq_zero_of_mem_L (x : CTy) (hx : x ∈ L) : qC x = 0 := by
  rw [mem_L_iff] at hx
  rw [qC_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [← QZ.coe_div_zero2' (K := 4)]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  have hchk : ∀ x : CTy, lagHomFun x = 0 →
      (((4 * (x.1.val : ℤ) ^ 2 + 3 * (x.2.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ 4)) = 0) := by
    decide
  exact hchk x (by simpa [lagHom] using hx)

lemma polar_qC_eq_zero_of_mem_L (x y : CTy) (hx : x ∈ L) (hy : y ∈ L) :
    polar qC x y = 0 := by
  rw [mem_L_iff] at hx hy
  rw [polar_qC_formula]
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
  rw [← QZ.coe_div_zero2' (K := 3)]
  rw [QZ.coe_div_two_pow_eq_iff (K := 3)]
  have hchk : ∀ x y : CTy, lagHomFun x = 0 → lagHomFun y = 0 →
      (((4 * (x.1.val : ℤ) * (y.1.val : ℤ) + 3 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ZMod (2 ^ 3)) = 0) := by
    decide
  exact hchk x y (by simpa [lagHom] using hx) (by simpa [lagHom] using hy)

lemma mem_L_of_polar_eq_zero (x : CTy) (hx : ∀ y ∈ L, polar qC x y = 0) : x ∈ L := by
  rw [mem_L_iff]
  have hchk : ∀ x : CTy, (∀ y : CTy, lagHomFun y = 0 →
      (((4 * (x.1.val : ℤ) * (y.1.val : ℤ) + 3 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ZMod (2 ^ 3)) = 0))
      → lagHomFun x = 0 := by
    decide
  apply hchk x
  intro y hy
  have hyL : y ∈ L := by
    rw [mem_L_iff]
    simpa [lagHom] using hy
  have h := hx y hyL
  rw [polar_qC_formula] at h
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
  rw [← QZ.coe_div_zero2' (K := 3)] at h
  exact (QZ.coe_div_two_pow_eq_iff (K := 3)).mp h

theorem isLagrangian_L : IsLagrangian qC L :=
  ⟨qC_eq_zero_of_mem_L, fun x hx y hy => polar_qC_eq_zero_of_mem_L x y hx hy, mem_L_of_polar_eq_zero⟩

lemma L_card : Fintype.card L = 4 := by
  classical
  let s : Finset CTy := {(0, 0), (0, 4), (1, 2), (1, 6)}
  have hs : s.card = 4 := by decide
  have H : ∀ x : CTy, x ∈ s ↔ x ∈ L := by
    intro x
    rw [mem_L_iff]
    change x ∈ s ↔ lagHomFun x = 0
    revert x
    decide
  have hc := Fintype.card_of_subtype (p := fun x : CTy => x ∈ L) s H
  rw [hc, hs]

lemma sum_L_cexp_polar (x : CTy) :
    ∑ l : L, cexp (polar qC x l.1) = if x ∈ L then (Fintype.card L : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ L
  · rw [if_pos hx]
    have h1 : ∀ l : L, cexp (polar qC x l.1) = 1 := by
      intro l
      rw [polar_qC_eq_zero_of_mem_L x l.1 hx l.2, cexp_zero]
    rw [Finset.sum_congr rfl (fun l _ => h1 l)]
    simp [Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hx]
    let φ : L →+ QZ := {
      toFun := fun l => polar qC x l.1,
      map_zero' := isQuadraticForm_qC.polar_zero_right x,
      map_add' := fun a b => isQuadraticForm_qC.polar_add_right x a.1 b.1 }
    have hφ : φ ≠ 0 := by
      intro h
      apply hx
      apply mem_L_of_polar_eq_zero x
      intro y hy
      have hyL : y ∈ L := hy
      have := DFunLike.congr_fun h ⟨y, hyL⟩
      simpa [φ] using this
    have := sum_cexp_addHom_eq_zero (A := L) hφ
    simpa [φ] using this

lemma qC_quad_add (x l : CTy) (hl : l ∈ L) :
    qC (x + l) = qC x + polar qC x l := by
  have h := isQuadraticForm_qC.quad_add x l
  rw [h, qC_eq_zero_of_mem_L l hl, add_zero]

lemma gaussSum_qC : gaussSum qC = 4 := by
  classical
  have hinner : ∀ x : CTy,
      ∑ l : L, cexp (qC (x + l.1)) = cexp (qC x) * ∑ l : L, cexp (polar qC x l.1) := by
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [qC_quad_add x l.1 l.2, cexp_add]
  have hleft : ∑ x : CTy, ∑ l : L, cexp (qC (x + l.1)) =
      (Fintype.card L : ℂ) * gaussSum qC := by
    rw [Finset.sum_comm]
    have hshift : ∀ l : L, ∑ x : CTy, cexp (qC (x + l.1)) = gaussSum qC := by
      intro l
      unfold gaussSum
      exact Equiv.sum_comp (Equiv.addRight l.1) (fun x : CTy => cexp (qC x))
    rw [Finset.sum_congr rfl (fun l _ => hshift l)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hright : ∑ x : CTy, ∑ l : L, cexp (qC (x + l.1)) = (Fintype.card L : ℂ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    have hterm : ∀ x : CTy,
        cexp (qC x) * ∑ l : L, cexp (polar qC x l.1) =
          if x ∈ L then (Fintype.card L : ℂ) else 0 := by
      intro x
      rw [sum_L_cexp_polar x]
      by_cases hx : x ∈ L
      · rw [if_pos hx, qC_eq_zero_of_mem_L x hx, cexp_zero, one_mul]
      · rw [if_neg hx, mul_zero]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun x : CTy => x ∈ L)).card = Fintype.card L := by
      rw [← Fintype.card_subtype (p := fun x : CTy => x ∈ L)]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  rw [hleft] at hright
  have hcL : (Fintype.card L : ℂ) = 4 := by
    rw [L_card]
    norm_num
  rw [hcL] at hright
  norm_num at hright
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [hright]
  norm_num

theorem hasPhase_qC_zero : HasPhase qC 0 := by
  unfold HasPhase tau
  rw [gaussSum_qC]
  have hcard : Fintype.card CTy = 16 := by
    simp [CTy, ZMod.card]
  rw [hcard]
  norm_num

/-! ### The explicit isometry `B₂ ⊕ C ≅ B₂ ⊕ C'` -/

/-- The generator map `T` in the coordinates `ℤ/2 × ℤ/4 × ℤ/2 × ℤ/8`
(flat coordinates `x₁,x₂,x₃,x₄`). -/
def Tfun (x : AmbTy) : AmbTy :=
  ( (x.2.1,
      (((2 * (x.1.1.val : ℤ) + (x.1.2.val : ℤ) + (x.2.2.val : ℤ) : ℤ) : ZMod 4))),
    ( x.1.1 + (x.1.2.val : ZMod 2) + (x.2.2.val : ZMod 2),
      (((2 * (x.1.2.val : ℤ) + 3 * (x.2.2.val : ℤ) : ℤ) : ZMod 8)) ) )

/-- The inverse of `Tfun`. -/
def Sfun (y : AmbTy) : AmbTy :=
  ( (((y.1.2.val : ZMod 2) + y.2.1),
      (y.1.2 + 2 * (y.2.1.val : ZMod 4) + 3 * (y.2.2.val : ZMod 4))),
    (y.1.1,
      (2 * (y.1.2.val : ZMod 8) + 4 * (y.2.1.val : ZMod 8) + y.2.2)) )

noncomputable def Teq : AmbTy ≃+ AmbTy where
  toFun := Tfun
  invFun := Sfun
  left_inv := by intro x; revert x; decide
  right_inv := by intro y; revert y; decide
  map_add' := by
    intro x y
    rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
    rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
    simp only [Tfun, Prod.mk_add_mk]
    apply Prod.ext
    · apply Prod.ext
      · dsimp
      · dsimp
        clear x3 y3
        decide +revert
    · apply Prod.ext
      · dsimp
        clear x3 y3
        decide +revert
      · dsimp
        clear x1 x3 y1 y3
        decide +revert

@[simp] lemma Teq_apply (x : AmbTy) : Teq x = Tfun x := rfl

lemma Tfun_e1 : Tfun (((1, 0) : B2Ty), ((0, 0) : CTy)) = (((0, 2) : B2Ty), ((1, 0) : CTy)) := by decide
lemma Tfun_e2 : Tfun (((0, 1) : B2Ty), ((0, 0) : CTy)) = (((0, 1) : B2Ty), ((1, 2) : CTy)) := by decide
lemma Tfun_e3 : Tfun (((0, 0) : B2Ty), ((1, 0) : CTy)) = (((1, 0) : B2Ty), ((0, 0) : CTy)) := by decide
lemma Tfun_e4 : Tfun (((0, 0) : B2Ty), ((0, 1) : CTy)) = (((0, 1) : B2Ty), ((1, 3) : CTy)) := by decide

lemma qB2_formula16_apply (x : B2Ty) :
    qB2 x = (((((2 * (2 * (x.1.val : ℤ) ^ 2 + 7 * (x.2.val : ℤ) ^ 2) : ℤ) : ℝ) / 16 : ℝ) : QZ)) :=
  qB2_formula16 x

lemma Teq_isometry (x : AmbTy) : qAmbTgt (Teq x) = qAmbSrc x := by
  rw [Teq_apply]
  simp only [qAmbTgt, qAmbSrc, orth, Tfun, qB2_formula16, qC'_formula, qC_formula]
  rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
  rw [QZ.coe_div_add2' (K := 4), QZ.coe_div_add2' (K := 4)]
  rw [QZ.coe_div_two_pow_eq_iff (K := 4)]
  decide +revert

theorem q5witt_isometry : Isometric qAmbSrc qAmbTgt := ⟨Teq, Teq_isometry⟩

/-! ## Theorem `thm:q5witt` -/

/-- **Theorem `thm:q5witt` (Failure of Witt cancellation).**  The conjunction
collects every clause of the printed theorem: `B₂` is real; `C` is chiral with
witness `N_C(3/16)=2`, `N_C(13/16)=0`; `C` is metabolic with `c(C)=0`;
`C' ≅ -C`; `B₂ ⊕ C ≅ B₂ ⊕ C'`; and `C ≇ C'`. -/
theorem q5witt :
    Isometric qB2 (-qB2) ∧
    (¬ Isometric qC (-qC)) ∧
    N_C 3 = 2 ∧ N_C 13 = 0 ∧
    (∃ L : AddSubgroup CTy, IsLagrangian qC L) ∧
    HasPhase qC 0 ∧
    Isometric (-qC) qC' ∧
    Isometric qAmbSrc qAmbTgt ∧
    (¬ Isometric qC qC') :=
  ⟨B2_real, C_chiral, N_C_three, N_C_thirteen, ⟨L, isLagrangian_L⟩,
    hasPhase_qC_zero, C'_iso_neg_C, q5witt_isometry, C_not_iso_C'⟩

#print axioms PaperA.B2_real
#print axioms PaperA.C_chiral
#print axioms PaperA.N_C_three
#print axioms PaperA.N_C_thirteen
#print axioms PaperA.C'_iso_neg_C
#print axioms PaperA.isLagrangian_L
#print axioms PaperA.hasPhase_qC_zero
#print axioms PaperA.q5witt_isometry
#print axioms PaperA.C_not_iso_C'
#print axioms PaperA.q5witt

/-! ### Ambient non-extension clause -/

lemma Isometric.symm' {A B : Type*} [AddCommGroup A] [AddCommGroup B] {q : A → QZ} {q' : B → QZ}
    (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  have hx := he (e.symm x)
  rw [e.apply_symm_apply] at hx
  exact hx.symm

lemma Isometric.trans' {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {q : A → QZ} {q' : B → QZ} {q'' : C → QZ}
    (h1 : Isometric q q') (h2 : Isometric q' q'') : Isometric q q'' := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  refine ⟨e1.trans e2, fun x => ?_⟩
  change q'' (e2 (e1 x)) = q x
  rw [he2 (e1 x), he1 x]

lemma C'_iso_neg_C' : Isometric qC' (-qC) := Isometric.symm' C'_iso_neg_C

lemma C'_not_iso_C : ¬ Isometric qC' qC := by
  intro h
  exact C_chiral (Isometric.symm' (Isometric.trans' C'_iso_neg_C h))

def Bsub : AddSubgroup AmbTy where
  carrier := {x | x.2 = 0}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb => by
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    change (a + b).2 = 0
    simp [ha, hb]
  neg_mem' := fun {a} ha => by
    change a.2 = 0 at ha
    change (-a).2 = 0
    simp [ha]

def Csub : AddSubgroup AmbTy where
  carrier := {x | x.1 = 0}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb => by
    change a.1 = 0 at ha
    change b.1 = 0 at hb
    change (a + b).1 = 0
    simp [ha, hb]
  neg_mem' := fun {a} ha => by
    change a.1 = 0 at ha
    change (-a).1 = 0
    simp [ha]

noncomputable def Bimg : AddSubgroup AmbTy := AddSubgroup.map Teq.toAddMonoidHom Bsub
noncomputable def Cimg : AddSubgroup AmbTy := AddSubgroup.map Teq.toAddMonoidHom Csub

lemma polar_qAmbSrc_eq (x y : AmbTy) :
    polar qAmbSrc x y = polar qB2 x.1 y.1 + polar qC x.2 y.2 :=
  polar_orth qB2 qC x y

lemma polar_qAmbTgt_eq (x y : AmbTy) :
    polar qAmbTgt x y = polar qB2 x.1 y.1 + polar qC' x.2 y.2 :=
  polar_orth qB2 qC' x y

lemma mem_Csub_of_polar_Bsub (x : AmbTy)
    (h : ∀ b ∈ Bsub, polar qAmbTgt x b = 0) : x ∈ Csub := by
  change x.1 = 0
  apply isNonDegenerate_qB2 x.1
  intro y
  have hb : (y, (0 : CTy)) ∈ Bsub := by simp [Bsub]
  have hh := h (y, (0 : CTy)) hb
  rw [polar_qAmbTgt_eq] at hh
  have hz : polar qC' x.2 (0 : CTy) = 0 := isQuadraticForm_qC'.polar_zero_right x.2
  rw [hz, add_zero] at hh
  exact hh

lemma mem_Csub_of_polar_Bsub_src (x : AmbTy)
    (h : ∀ b ∈ Bsub, polar qAmbSrc x b = 0) : x ∈ Csub := by
  change x.1 = 0
  apply isNonDegenerate_qB2 x.1
  intro y
  have hb : (y, (0 : CTy)) ∈ Bsub := by simp [Bsub]
  have hh := h (y, (0 : CTy)) hb
  rw [polar_qAmbSrc_eq] at hh
  have hz : polar qC x.2 (0 : CTy) = 0 := isQuadraticForm_qC.polar_zero_right x.2
  rw [hz, add_zero] at hh
  exact hh

lemma polar_Bsub_eq_zero_of_mem_Csub (x : AmbTy) (hx : x ∈ Csub) :
    ∀ b ∈ Bsub, polar qAmbTgt x b = 0 := by
  intro b hb
  have hx1 : x.1 = 0 := by simpa [Csub] using hx
  have hb2 : b.2 = 0 := by simpa [Bsub] using hb
  rw [polar_qAmbTgt_eq, hx1, hb2, isQuadraticForm_qB2.polar_zero_left,
    isQuadraticForm_qC'.polar_zero_right, add_zero]

lemma polar_Bsub_eq_zero_of_mem_Csub_src (x : AmbTy) (hx : x ∈ Csub) :
    ∀ b ∈ Bsub, polar qAmbSrc x b = 0 := by
  intro b hb
  have hx1 : x.1 = 0 := by simpa [Csub] using hx
  have hb2 : b.2 = 0 := by simpa [Bsub] using hb
  rw [polar_qAmbSrc_eq, hx1, hb2, isQuadraticForm_qB2.polar_zero_left,
    isQuadraticForm_qC.polar_zero_right, add_zero]

lemma mem_Csub_iff (x : AmbTy) :
    x ∈ Csub ↔ ∀ b ∈ Bsub, polar qAmbTgt x b = 0 :=
  ⟨polar_Bsub_eq_zero_of_mem_Csub x, mem_Csub_of_polar_Bsub x⟩

lemma Teq_polar (x y : AmbTy) :
    polar qAmbTgt (Teq x) (Teq y) = polar qAmbSrc x y := by
  unfold polar
  rw [← map_add Teq x y, Teq_isometry (x+y), Teq_isometry x, Teq_isometry y]

lemma Teq_symm_mem_Csub {y : AmbTy} (hy : y ∈ Cimg) : Teq.symm y ∈ Csub := by
  rw [Cimg, AddSubgroup.mem_map] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  change Teq.symm (Teq c) ∈ Csub
  rw [Teq.symm_apply_apply]
  exact hc

lemma mem_Cimg_of_polar_Bimg (y : AmbTy)
    (h : ∀ b ∈ Bimg, polar qAmbTgt y b = 0) : y ∈ Cimg := by
  let c : AmbTy := Teq.symm y
  have hcy : Teq c = y := Teq.apply_symm_apply y
  have hc : c ∈ Csub := by
    apply mem_Csub_of_polar_Bsub_src c
    intro b0 hb0
    have hbimg : Teq b0 ∈ Bimg := by
      rw [Bimg]
      exact AddSubgroup.mem_map_of_mem Teq.toAddMonoidHom hb0
    have hh := h (Teq b0) hbimg
    rw [← hcy] at hh
    rw [Teq_polar] at hh
    exact hh
  rw [← hcy, Cimg]
  exact AddSubgroup.mem_map_of_mem Teq.toAddMonoidHom hc

lemma polar_Bimg_eq_zero_of_mem_Cimg (y : AmbTy) (hy : y ∈ Cimg) :
    ∀ b ∈ Bimg, polar qAmbTgt y b = 0 := by
  intro b hb
  rw [Cimg, AddSubgroup.mem_map] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  rw [Bimg, AddSubgroup.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  change polar qAmbTgt (Teq c) (Teq b0) = 0
  rw [Teq_polar, polar_qAmbSrc_eq]
  have hc1 : c.1 = 0 := by simpa [Csub] using hc
  have hb2 : b0.2 = 0 := by simpa [Bsub] using hb0
  rw [hc1, hb2, isQuadraticForm_qB2.polar_zero_left,
    isQuadraticForm_qC.polar_zero_right, add_zero]

lemma mem_Cimg_iff (y : AmbTy) :
    y ∈ Cimg ↔ ∀ b ∈ Bimg, polar qAmbTgt y b = 0 :=
  ⟨polar_Bimg_eq_zero_of_mem_Cimg y, mem_Cimg_of_polar_Bimg y⟩

noncomputable def CsubEquivCTy : Csub ≃+ CTy where
  toFun x := x.val.2
  invFun c := ⟨((0 : B2Ty), c), by simp [Csub]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · have hx1 : x.val.1 = 0 := by simpa [Csub] using x.property
      change (0 : B2Ty) = x.val.1
      exact hx1.symm
    · rfl
  right_inv := fun c => rfl
  map_add' := by intro x y; rfl

noncomputable def CimgEquivCTy : Cimg ≃+ CTy where
  toFun y := (Teq.symm y.val).2
  invFun c := ⟨Teq ((0 : B2Ty), c), by
    rw [Cimg, AddSubgroup.mem_map]
    refine ⟨((0 : B2Ty), c), ?_, rfl⟩
    simp [Csub]⟩
  left_inv := by
    intro y
    apply Subtype.ext
    have hy : Teq.symm y.val ∈ Csub := Teq_symm_mem_Csub y.property
    have hy1 : (Teq.symm y.val).1 = 0 := by simpa [Csub] using hy
    have hc : Teq.symm y.val = ((0 : B2Ty), (Teq.symm y.val).2) := by
      apply Prod.ext
      · exact hy1
      · rfl
    change Teq ((0 : B2Ty), (Teq.symm y.val).2) = y.val
    rw [← hc]
    exact Teq.apply_symm_apply y.val
  right_inv := by
    intro c
    change (Teq.symm (Teq ((0 : B2Ty), c))).2 = c
    rw [Teq.symm_apply_apply]
  map_add' := by
    intro y1 y2
    change (Teq.symm (y1.val + y2.val)).2 = (Teq.symm y1.val).2 + (Teq.symm y2.val).2
    exact congrArg Prod.snd (map_add Teq.symm y1.val y2.val)

lemma qAmbTgt_Csub (x : Csub) : qAmbTgt x.val = qC' x.val.2 := by
  have hx1 : x.val.1 = 0 := by simpa [Csub] using x.property
  have h0 : qB2 0 = 0 := isQuadraticForm_qB2.map_zero
  simp [qAmbTgt, orth, hx1, h0]

lemma qAmbTgt_Cimg (y : Cimg) : qAmbTgt y.val = qC (CimgEquivCTy y) := by
  have h := Teq_isometry (Teq.symm y.val)
  rw [Teq.apply_symm_apply] at h
  rw [h]
  have hc : Teq.symm y.val ∈ Csub := Teq_symm_mem_Csub y.property
  have hc1 : (Teq.symm y.val).1 = 0 := by simpa [Csub] using hc
  have h0 : qB2 0 = 0 := isQuadraticForm_qB2.map_zero
  simp [qAmbSrc, orth, hc1, h0, CimgEquivCTy]

theorem no_ambient_isometry_Bsub_Bimg :
    ¬ ∃ e : AmbTy ≃+ AmbTy,
      (∀ x, qAmbTgt (e x) = qAmbTgt x) ∧
      (∀ x, x ∈ Bsub ↔ e x ∈ Bimg) := by
  rintro ⟨e, he, hmap⟩
  have he_polar : ∀ x y, polar qAmbTgt (e x) (e y) = polar qAmbTgt x y := by
    intro x y
    unfold polar
    rw [← map_add e x y, he, he, he]
  have heC : ∀ c ∈ Csub, e c ∈ Cimg := by
    intro c hc
    apply mem_Cimg_of_polar_Bimg
    intro b hb
    let a0 : AmbTy := e.symm b
    have ha0 : a0 ∈ Bsub := by
      apply (hmap a0).mpr
      have h : e a0 = b := e.apply_symm_apply b
      rw [h]
      exact hb
    have hbeq : e a0 = b := e.apply_symm_apply b
    rw [← hbeq, he_polar, polar_Bsub_eq_zero_of_mem_Csub c hc a0 ha0]
  have heC_symm : ∀ y ∈ Cimg, e.symm y ∈ Csub := by
    intro y hy
    apply mem_Csub_of_polar_Bsub
    intro b hb
    have heb : e b ∈ Bimg := (hmap b).mp hb
    have h := he_polar (e.symm y) b
    rw [e.apply_symm_apply] at h
    rw [← h]
    exact polar_Bimg_eq_zero_of_mem_Cimg y hy (e b) heb
  let eRestr : Csub ≃+ Cimg := {
    toFun := fun x => ⟨e x.val, heC x.val x.property⟩
    invFun := fun y => ⟨e.symm y.val, heC_symm y.val y.property⟩
    left_inv := by
      intro x
      apply Subtype.ext
      simp
    right_inv := by
      intro y
      apply Subtype.ext
      simp
    map_add' := by
      intro x y
      apply Subtype.ext
      exact map_add e x.val y.val }
  let F : CTy ≃+ CTy := (CsubEquivCTy.symm).trans (eRestr.trans CimgEquivCTy)
  have hF : ∀ x : CTy, qC (F x) = qC' x := by
    intro x
    let c : Csub := CsubEquivCTy.symm x
    have hc : c.val = ((0 : B2Ty), x) := by
      apply Prod.ext
      · have hc1 : c.val.1 = 0 := by simpa [Csub] using c.property
        exact hc1
      · rfl
    have h1 : CimgEquivCTy (eRestr c) = F x := rfl
    rw [← h1, ← qAmbTgt_Cimg (eRestr c)]
    change qAmbTgt (e c.val) = qC' x
    rw [hc, he]
    have hx : (((0 : B2Ty), x) : AmbTy) ∈ Csub := by
      change (0 : B2Ty) = 0
      rfl
    rw [qAmbTgt_Csub ⟨((0 : B2Ty), x), hx⟩]
  exact C'_not_iso_C ⟨F, hF⟩


#print axioms PaperA.Teq_isometry
#print axioms PaperA.C'_not_iso_C
#print axioms PaperA.no_ambient_isometry_Bsub_Bimg
#print axioms PaperA.C'_iso_neg_C'
