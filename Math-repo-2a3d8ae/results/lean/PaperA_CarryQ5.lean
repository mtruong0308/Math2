/-
  Paper A, §6: Theorem `thm:carry` items (2) and (5) — the carry defect on the
  blocks `E_1`, `C_1(3)` and `C_3(5)`.

  Self-contained (imports Mathlib only).  The first 1450 lines are a verbatim
  copy of `results/lean/PaperA_CarryExt.lean` (the `C_1(1)^{⊕ n}` base: finite
  metric groups, Gauss-sum phases, even Gram matrices, discriminant forms,
  `rank₂` and `s_min(C_1(1)^{⊕ n}) = n`).  The new part appended below proves:

  * the block `E_1 = ((ℤ/2)^2, xy/2)`, its Lagrangian `⟨(1,0)⟩` (`E1_lagrangian`),
    and the Gauss-sum phases `c(E_1) = 0`, `c(C_1(3)) = 7`,
    `c(E_1 ⊕ C_1(3)) = 7` (`hasPhase_E1`, `hasPhase_Cform_one_three`,
    `hasPhase_E1_orth_C13`);
  * the Milgram congruence as an explicit hypothesis `MilgramPD` and the rank
    lower bound `rank_mod8_of_milgram`, giving `s_min(E_1) = 8`,
    `s_min(C_1(3)) = 7`, `s_min(E_1 ⊕ C_1(3)) = 7` conditionally on explicit
    rank realisations (`sMin_E1_of_milgram`, `sMin_C13_of_milgram`,
    `sMin_E1_C13_of_milgram`);
  * Theorem 6.1(5) (`thm_carry_5`): `d(E_1, C_1(3)) = -1 ≠ 0 = d(0, C_1(3))`;
  * Theorem 6.1(2) (`defect_zero_occurs`, `defect_minus_one_occurs`,
    `defect_minus_two_occurs`): the values `0`, `-1`, `-2` all occur.

  The base's original header follows.
-/
/-
  Paper A, §6: minimal rank of `C_1(1)^{⊕ n}` and the defect `τ` on the family
  `C_1(1)^{⊕ n}` (Theorem 6.2(ii), (v) of `signature-mod8.tex`).

  Self-contained (imports Mathlib only).  The file develops the needed fragment
  of the finite-metric-group / Gauss-phase calculus, proves
  `s_min(C_1(1)^{⊕ n}) = n` for all `n ≥ 1` (via the rank bound `rank₂(A) ≤ rank L`
  and the diagonal even lattice `diag(2,…,2)`), and deduces the closed value
  `τ(C_1(1)^{⊕ n}) = ⌊(n-1)/8⌋`.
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

/-! ## The value group `ℝ/ℤ`, quadratic forms and Gauss sums -/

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

/-- `[a] = [b]` in `QZ = ℝ/ℤ` iff `a - b` is an integer. -/
lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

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

/-! ## Gauss sums and the phase `c(A,q) ∈ ℤ/8` -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

/-- Orthogonal sum of two quadratic forms on `A × B`. -/
def orth {B : Type*} (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

section Orth

variable {B : Type*} [AddCommGroup B] [Fintype B]

lemma gaussSum_orth (q₁ : A → QZ) (q₂ : B → QZ) :
    gaussSum (orth q₁ q₂) = gaussSum q₁ * gaussSum q₂ := by
  simp only [gaussSum, orth, cexp_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma tau_orth (q₁ : A → QZ) (q₂ : B → QZ) :
    tau (orth q₁ q₂) = tau q₁ * tau q₂ := by
  simp only [tau, gaussSum_orth, Fintype.card_prod]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  field_simp

lemma polar_orth (q₁ : A → QZ) (q₂ : B → QZ) (x z : A × B) :
    polar (orth q₁ q₂) x z = polar q₁ x.1 z.1 + polar q₂ x.2 z.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsQuadraticForm (orth q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show orth q₁ q₂ (0,0) = 0
    simp [orth, h₁.map_zero, h₂.map_zero]
  · intro x
    show orth q₁ q₂ (-x) = orth q₁ q₂ x
    simp only [orth, Prod.fst_neg, Prod.snd_neg]
    rw [h₁.map_neg, h₂.map_neg]
  · intro x y z
    rw [polar_orth, polar_orth, polar_orth]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_left, h₂.polar_add_left]
    abel
  · intro x y z
    rw [polar_orth, polar_orth, polar_orth]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_right, h₂.polar_add_right]
    abel

lemma isNonDegenerate_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂)
    (hnd₁ : IsNonDegenerate q₁) (hnd₂ : IsNonDegenerate q₂) :
    IsNonDegenerate (orth q₁ q₂) := by
  intro x hx
  apply Prod.ext
  · apply hnd₁ x.1
    intro y
    have h := hx (y, 0)
    rw [polar_orth] at h
    simp only [h₂.polar_zero_right, add_zero] at h
    exact h
  · apply hnd₂ x.2
    intro y
    have h := hx (0, y)
    rw [polar_orth] at h
    simp only [h₁.polar_zero_right, zero_add] at h
    exact h

end Orth

end GaussSum

section PhaseCalc

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- `ζ₈ = exp(2πi/8)`. -/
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
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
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
  have hb' : (0 : ℤ) ≤ b := by exact_mod_cast Nat.zero_le b
  have hb'' : (b : ℤ) < 8 := by exact_mod_cast hb
  have : n = 0 := by omega
  rw [this] at hint
  omega

/-- `c` is a Gauss-sum phase of `q` if `τ(q) = ζ₈^c`. -/
def HasPhase (q : A → QZ) (c : ZMod 8) : Prop :=
  tau q = zeta8 ^ c.val

lemma hasPhase_unique {q : A → QZ} {c c' : ZMod 8}
    (h : HasPhase q c) (h' : HasPhase q c') : c = c' := by
  have heq : zeta8 ^ c.val = zeta8 ^ c'.val := by
    rw [← h, ← h']
  have hv := zeta8_pow_inj (ZMod.val_lt c) (ZMod.val_lt c') heq
  exact ZMod.val_injective 8 hv

lemma hasPhase_orth {B : Type*} [AddCommGroup B] [Fintype B] {q₁ : A → QZ} {q₂ : B → QZ}
    {c₁ c₂ : ZMod 8} (h₁ : HasPhase q₁ c₁) (h₂ : HasPhase q₂ c₂) :
    HasPhase (orth q₁ q₂) (c₁ + c₂) := by
  rw [HasPhase] at h₁ h₂ ⊢
  rw [tau_orth, h₁, h₂, ← pow_add, ZMod.val_add c₁ c₂]
  exact zeta8_pow_mod (c₁.val + c₂.val)

/-- The (normalised) Gauss-sum phase is invariant under an additive equivalence
preserving the form. -/
lemma hasPhase_congr {B : Type*} [AddCommGroup B] [Fintype B]
    (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) {c : ZMod 8} (hc : HasPhase q c) : HasPhase q' c := by
  unfold HasPhase at hc ⊢
  have htau : tau q' = tau q := by
    unfold tau
    have hsum : gaussSum q' = gaussSum q := by
      unfold gaussSum
      rw [← Equiv.sum_comp e.toEquiv (fun b => cexp (q' b))]
      exact Finset.sum_congr rfl fun a _ => by
        exact congrArg (fun z => cexp z) (h a)
    rw [hsum]
    have hcard : Fintype.card B = Fintype.card A := Fintype.card_congr e.symm.toEquiv
    rw [hcard]
  rw [htau]
  exact hc

end PhaseCalc

/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

lemma card_eq_of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q : A → QZ} {q' : B → QZ} (h : Isometric q q') :
    Fintype.card A = Fintype.card B := by
  obtain ⟨e, _⟩ := h
  exact Fintype.card_congr e.toEquiv

/-! ## The `C_1(1)` block and its `n`-fold orthogonal power -/

/-- The `C_r(t)` quadratic form `(ℤ/2^r, t x² / 2^(r+1))`. -/
noncomputable def Cform (r : ℕ) (t : ℤ) (x : ZMod (2 ^ r)) : QZ :=
  ((((t * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ (r + 1))) : QZ)

/-- The `n`-fold orthogonal power `C_1(1)^{⊕ n}` on `(ℤ/2)^n`. -/
noncomputable def C1pow (n : ℕ) (x : Fin n → ZMod 2) : QZ :=
  ∑ i : Fin n, Cform 1 1 (x i)

lemma zmod2_val_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_val_eq (x : ZMod 2) : x.val = 0 ∨ x.val = 1 := by
  have := ZMod.val_lt x
  omega

lemma Cform_one_one_val (x : ZMod 2) :
    Cform 1 1 x = (((((x.val : ℤ) : ℝ)) / 4 : ℝ) : QZ) := by
  unfold Cform
  have hx := zmod2_val_eq x
  rcases hx with h | h <;> simp [h] <;> norm_num

lemma Cform_one_one_zero : Cform 1 1 (0 : ZMod 2) = 0 := by
  rw [Cform_one_one_val]
  have h0 : (0 : ZMod 2).val = 0 := by decide
  simp [h0]

lemma Cform_one_one_one : Cform 1 1 (1 : ZMod 2) = (((1 : ℝ) / 4 : ℝ) : QZ) := by
  rw [Cform_one_one_val]
  have h1 : (1 : ZMod 2).val = 1 := by decide
  simp [h1]

lemma cexp_quarter : cexp ((((1 : ℝ) / 4 : ℝ) : QZ)) = Complex.I := by
  unfold cexp
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : 2 * Real.pi / (1 : ℝ) * (1 / 4 : ℝ) = (Real.pi / 2 : ℝ) := by ring
  rw [h]
  have h2 : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) := by push_cast; ring
  rw [h2, Complex.exp_pi_div_two_mul_I]

lemma zeta8_eq_one_add_I : zeta8 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [zeta8]
  have h : 2 * Real.pi * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h2 : ((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) = 2 := by
      rw [← sq]; exact this
    exact_mod_cast h2
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℂ => z * z) h0
    simp [hsq] at this
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [show ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ)/2 by push_cast; ring]
    linear_combination (1/2 : ℂ) * hsq
  field_simp
  linear_combination Complex.I * hhalf + hhalf

lemma sum_zmod_two (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h0 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  have huniv : (Finset.univ : Finset (ZMod 2)) = insert 0 {1} := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_singleton]

lemma gaussSum_Cform_one_one : gaussSum (Cform 1 1) = 1 + Complex.I := by
  unfold gaussSum
  change (∑ x : ZMod 2, cexp (Cform 1 1 x)) = 1 + Complex.I
  rw [sum_zmod_two]
  rw [Cform_one_one_zero, Cform_one_one_one, cexp_zero, cexp_quarter]

lemma tau_Cform_one_one : tau (Cform 1 1) = zeta8 := by
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  have hcard : Fintype.card (ZMod (2 ^ 1)) = 2 := by
    rw [ZMod.card]; norm_num
  rw [tau, gaussSum_Cform_one_one, hcard]
  have hsqrt : Real.sqrt ((2 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num
  rw [hsqrt]
  exact zeta8_eq_one_add_I.symm

lemma hasPhase_Cform_one_one : HasPhase (Cform 1 1) 1 := by
  rw [HasPhase, tau_Cform_one_one]
  rw [show ((1 : ZMod 8).val) = 1 by decide]
  simp

/-- Additive version of `Fin.consEquiv`: split off the zeroth coordinate. -/
def addEquivPiFinSucc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, Add (α i)] :
    α 0 × ((i : Fin n) → α i.succ) ≃+ ((i : Fin (n + 1)) → α i) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_add' p q := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma C1pow_succ_eq (n : ℕ) (p : ZMod 2 × (Fin n → ZMod 2)) :
    C1pow (n + 1) (addEquivPiFinSucc p) = orth (Cform 1 1) (C1pow n) p := by
  simp only [C1pow, orth, addEquivPiFinSucc, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_succ]
  rfl

/-- The Gauss-sum phase of `C_1(1)^{⊕ n}` is `n mod 8`. -/
theorem hasPhase_C1pow : ∀ n : ℕ, HasPhase (C1pow n) (n : ZMod 8)
  | 0 => by
      rw [HasPhase]
      have hcard : Fintype.card (Fin 0 → ZMod 2) = 1 := by simp
      have hsum : gaussSum (C1pow 0) = 1 := by
        unfold gaussSum
        rw [Fintype.sum_eq_single (0 : Fin 0 → ZMod 2)]
        · have h0 : C1pow 0 0 = 0 := by unfold C1pow; simp
          rw [h0, cexp_zero]
        · intro x hx
          exact absurd (Subsingleton.elim x 0) hx
      unfold tau
      rw [hsum, hcard]
      simp
  | n + 1 => by
      have horth : HasPhase (orth (Cform 1 1) (C1pow n)) (1 + (n : ZMod 8)) :=
        hasPhase_orth hasPhase_Cform_one_one (hasPhase_C1pow n)
      have hcongr : HasPhase (C1pow (n + 1)) (1 + (n : ZMod 8)) := by
        refine hasPhase_congr (addEquivPiFinSucc (α := fun _ : Fin (n+1) => ZMod 2)) ?_ horth
        intro p
        exact C1pow_succ_eq n p
      convert hcongr using 1
      push_cast
      ring

/-! ## `rank₂` (number of cyclic summands of the 2-primary part) -/

/-! ## Proposition 2.3: the parity law `c(A,q) ≡ rank₂(A) (mod 2)` -/

/-- Multiplication by `n` as an additive endomorphism. -/
def nsmulHom (A : Type*) [AddCommGroup A] (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := nsmul_zero n
  map_add' x y := nsmul_add x y n

/-- The `ZMod 2`-module structure on `A / 2A` (exponent-2 quotient). -/
noncomputable instance instModuleZModTwoQuot (A : Type*) [AddCommGroup A] :
    Module (ZMod 2) (A ⧸ (nsmulHom A 2).range) :=
  QuotientAddGroup.zmodModule (n := 2) (H := (nsmulHom A 2).range) (fun x => ⟨x, rfl⟩)

/-- `rank₂(A)`: the `F₂`-dimension of `A / 2A` (the number of cyclic summands of the
2-primary part of `A`). -/
noncomputable def rank2 (A : Type*) [AddCommGroup A] : ℕ :=
  Module.finrank (ZMod 2) (A ⧸ (nsmulHom A 2).range)

section Rank2Basic

variable {A : Type*} [AddCommGroup A]

lemma mem_range_nsmulHom_two_iff (x : A) :
    x ∈ (nsmulHom A 2).range ↔ ∃ y : A, 2 • y = x := by
  simp [AddMonoidHom.mem_range, nsmulHom]

/-- Cardinality form of `rank₂`: `|A / 2A| = 2 ^ rank₂(A)`. -/
lemma pow_rank2_eq_card [Fintype A] :
    2 ^ rank2 A = Nat.card (A ⧸ (nsmulHom A 2).range) := by
  classical
  haveI : Fintype (A ⧸ (nsmulHom A 2).range) :=
    AddSubgroup.fintypeQuotientOfFiniteIndex (H := (nsmulHom A 2).range)
  unfold rank2
  rw [Nat.card_eq_fintype_card]
  have hcf := Module.card_eq_pow_finrank (K := ZMod 2) (V := A ⧸ (nsmulHom A 2).range)
  rw [show Fintype.card (ZMod 2) = 2 by simp [ZMod.card]] at hcf
  exact hcf.symm

/-- `rank₂` is invariant under additive equivalences. -/
lemma rank2_congr {B : Type*} [AddCommGroup B] [Fintype A] [Fintype B] (e : A ≃+ B) :
    rank2 A = rank2 B := by
  classical
  have hmap : AddSubgroup.map (e : A →+ B) (nsmulHom A 2).range = (nsmulHom B 2).range := by
    ext b
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_range_nsmulHom_two_iff] at ha ⊢
      obtain ⟨y, hy⟩ := ha
      exact ⟨e y, by simpa [hy] using (map_nsmul (e : A →+ B) 2 y).symm⟩
    · intro hb
      rw [mem_range_nsmulHom_two_iff] at hb
      obtain ⟨y, rfl⟩ := hb
      refine ⟨e.symm (2 • y), ?_, e.apply_symm_apply (2 • y)⟩
      exact (mem_range_nsmulHom_two_iff _).mpr ⟨e.symm y, by rw [map_nsmul]⟩
  let q := QuotientAddGroup.congr (nsmulHom A 2).range (nsmulHom B 2).range e hmap
  have hcard : Nat.card (A ⧸ (nsmulHom A 2).range) = Nat.card (B ⧸ (nsmulHom B 2).range) :=
    Nat.card_congr q.toEquiv
  have h1 := pow_rank2_eq_card (A := A)
  have h2 := pow_rank2_eq_card (A := B)
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
    change 2 ^ rank2 A = 2 ^ rank2 B
    rw [h1, h2, hcard])

/-- `rank₂` is additive over direct products. -/
lemma rank2_prod (B : Type*) [AddCommGroup B] [Fintype A] [Fintype B] :
    rank2 (A × B) = rank2 A + rank2 B := by
  classical
  let f : A × B →+ (A ⧸ (nsmulHom A 2).range) × (B ⧸ (nsmulHom B 2).range) :=
    ((QuotientAddGroup.mk' (nsmulHom A 2).range).comp (AddMonoidHom.fst A B)).prod
      ((QuotientAddGroup.mk' (nsmulHom B 2).range).comp (AddMonoidHom.snd A B))
  have hfker : f.ker = (nsmulHom (A × B) 2).range := by
    ext p
    simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    constructor
    · intro h
      have h1 : p.1 ∈ (nsmulHom A 2).range :=
        (QuotientAddGroup.eq_zero_iff p.1).mp (congrArg Prod.fst h)
      have h2 : p.2 ∈ (nsmulHom B 2).range :=
        (QuotientAddGroup.eq_zero_iff p.2).mp (congrArg Prod.snd h)
      rw [mem_range_nsmulHom_two_iff] at h1 h2 ⊢
      obtain ⟨y1, hy1⟩ := h1
      obtain ⟨y2, hy2⟩ := h2
      exact ⟨(y1, y2), Prod.ext (by simpa using hy1) (by simpa using hy2)⟩
    · intro hp
      rw [mem_range_nsmulHom_two_iff] at hp
      obtain ⟨y, hy⟩ := hp
      rw [← hy]
      ext
      · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y.1, by simp [nsmulHom]⟩
      · exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y.2, by simp [nsmulHom]⟩
  have hsurj : Function.Surjective f := by
    intro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulHom A 2).range a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulHom B 2).range b
    exact ⟨(x, y), rfl⟩
  let q := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
  have hcard : Nat.card ((A × B) ⧸ (nsmulHom (A × B) 2).range)
      = Nat.card (A ⧸ (nsmulHom A 2).range) * Nat.card (B ⧸ (nsmulHom B 2).range) := by
    rw [← hfker, Nat.card_congr q.toEquiv, Nat.card_prod]
  have h1 := pow_rank2_eq_card (A := A × B)
  have h2 := pow_rank2_eq_card (A := A)
  have h3 := pow_rank2_eq_card (A := B)
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
    change 2 ^ rank2 (A × B) = 2 ^ (rank2 A + rank2 B)
    rw [h1, hcard, ← h2, ← h3, ← pow_add])

/-- If `|A|` is odd then `rank₂(A) = 0`. -/
lemma rank2_eq_zero_of_odd_card [Fintype A] (h : Odd (Fintype.card A)) : rank2 A = 0 := by
  classical
  have hinj : Function.Injective (fun y : A => 2 • y) := by
    intro y1 y2 h12
    have hzero : 2 • (y1 - y2) = 0 := by
      rw [smul_sub, sub_eq_zero]; exact h12
    have hord : addOrderOf (y1 - y2) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    have hord2 : addOrderOf (y1 - y2) ∣ Fintype.card A := addOrderOf_dvd_card
    rcases (Nat.dvd_prime Nat.prime_two).mp hord with h1 | h2
    · exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h1)
    · exact absurd (h2 ▸ hord2) h.not_two_dvd_nat
  have hsurj : Function.Surjective (fun y : A => 2 • y) :=
    Finite.injective_iff_surjective.mp hinj
  have htop : (nsmulHom A 2).range = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    exact (mem_range_nsmulHom_two_iff x).mpr ⟨y, hy⟩
  have hcard1 : Nat.card (A ⧸ (nsmulHom A 2).range) = 1 := by
    rw [htop]
    haveI : Subsingleton (A ⧸ (⊤ : AddSubgroup A)) := QuotientAddGroup.subsingleton_quotient_top
    haveI : Fintype (A ⧸ (⊤ : AddSubgroup A)) := Fintype.ofSubsingleton 0
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_one_iff.mpr ⟨0, fun x => Subsingleton.elim x 0⟩
  have h2 := pow_rank2_eq_card (A := A)
  rw [hcard1] at h2
  by_contra hk
  have hk1 : 1 ≤ rank2 A := Nat.one_le_iff_ne_zero.mpr hk
  have hge : 2 ≤ 2 ^ rank2 A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ rank2 A := Nat.pow_le_pow_right (by norm_num) hk1
  omega

end Rank2Basic

/-- `rank₂` of a finite dependent product is the sum of the `rank₂` of the factors. -/
lemma rank2_pi {n : ℕ} {α : Fin n → Type*} [∀ i, AddCommGroup (α i)] [∀ i, Fintype (α i)] :
    rank2 (∀ i, α i) = ∑ i, rank2 (α i) := by
  classical
  induction n with
  | zero =>
      have hsub : Subsingleton (∀ i : Fin 0, α i) :=
        ⟨fun a b => funext fun i => i.elim0⟩
      have hcard : Fintype.card (∀ i : Fin 0, α i) = 1 := by
        haveI := hsub
        exact Fintype.card_eq_one_iff.mpr ⟨0, fun x => hsub.elim x 0⟩
      rw [rank2_eq_zero_of_odd_card (by rw [hcard]; norm_num)]
      simp
  | succ n ih =>
      rw [← rank2_congr (addEquivPiFinSucc (α := α))]
      rw [rank2_prod (A := α 0) (B := (j : Fin n) → α j.succ)]
      rw [ih]
      rw [Fin.sum_univ_succ]

section Rank2Computations

/-- `rank₂(ZMod (2^r)) = 1` for `r ≥ 1`. -/
lemma rank2_zmod_two_pow (r : ℕ) (hr : 1 ≤ r) : rank2 (ZMod (2 ^ r)) = 1 := by
  classical
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hdvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  let φ : ZMod (2 ^ r) →+ ZMod 2 := (ZMod.castHom hdvd (ZMod 2)).toAddMonoidHom
  have hφ : ∀ x : ZMod (2 ^ r), φ x = ((x.val : ℕ) : ZMod 2) := by
    intro x
    change (ZMod.castHom hdvd (ZMod 2)) x = _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hker : φ.ker = (nsmulHom (ZMod (2 ^ r)) 2).range := by
    ext x
    rw [AddMonoidHom.mem_ker, mem_range_nsmulHom_two_iff]
    constructor
    · intro hx
      rw [hφ] at hx
      have hdvd2 : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp hx
      obtain ⟨k, hk⟩ := hdvd2
      refine ⟨((k : ℕ) : ZMod (2 ^ r)), ?_⟩
      rw [← ZMod.natCast_zmod_val x, hk]
      push_cast
      rw [nsmul_eq_mul]
      ring
    · rintro ⟨y, rfl⟩
      change φ (2 • y) = 0
      rw [map_nsmul, two_nsmul]
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc φ y + φ y = (2 : ZMod 2) * φ y := by ring
        _ = 0 := by rw [h2, zero_mul]
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨((c.val : ℕ) : ZMod (2 ^ r)), ?_⟩
    rw [hφ, ZMod.val_natCast]
    have hlt : c.val < 2 ^ r := by
      have h1 : c.val < 2 := ZMod.val_lt c
      have h2 : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      omega
    rw [Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
  have hq : ZMod (2 ^ r) ⧸ (nsmulHom (ZMod (2 ^ r)) 2).range ≃+ ZMod 2 := by
    rw [← hker]
    exact QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have hcard : Nat.card (ZMod (2 ^ r) ⧸ (nsmulHom (ZMod (2 ^ r)) 2).range) = 2 := by
    rw [Nat.card_congr hq.toEquiv, Nat.card_zmod]
  have h2 := pow_rank2_eq_card (A := ZMod (2 ^ r))
  rw [hcard] at h2
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by
    change 2 ^ rank2 (ZMod (2 ^ r)) = 2 ^ 1
    rw [h2])

end Rank2Computations

/-! ## Even Gram matrices and their discriminant forms -/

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



/-! ## The rank bound `rank₂(A_L) ≤ rank L` -/

lemma rank2_le_of_surjective {A : Type*} [AddCommGroup A] [Fintype A]
    {n : ℕ} (φ : (Fin n → ℤ) →+ A) (hφ : Function.Surjective φ) :
    rank2 A ≤ n := by
  classical
  let q : A →+ A ⧸ (nsmulHom A 2).range := QuotientAddGroup.mk' (nsmulHom A 2).range
  let v : Fin n → A ⧸ (nsmulHom A 2).range := fun i => q (φ (Pi.single i (1 : ℤ)))
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (s := (nsmulHom A 2).range) b
    obtain ⟨u, rfl⟩ := hφ a
    have hu : u = ∑ i : Fin n, Pi.single i (u i) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsingle : ∀ i : Fin n, (Pi.single i (u i) : Fin n → ℤ) = u i • Pi.single i (1 : ℤ) := by
      intro i
      funext j
      by_cases h : j = i <;> simp [Pi.smul_apply, Pi.single_apply, h]
    have hb_eq : q (φ u) = ∑ i : Fin n, (u i : ZMod 2) • v i := by
      calc q (φ u) = q (φ (∑ i : Fin n, Pi.single i (u i))) :=
              congrArg (fun w => q (φ w)) hu
        _ = q (∑ i : Fin n, φ (Pi.single i (u i))) := by rw [map_sum]
        _ = ∑ i : Fin n, q (φ (Pi.single i (u i))) := by rw [map_sum]
        _ = ∑ i : Fin n, (u i : ZMod 2) • v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsingle i]
            simp only [map_zsmul]
            exact (Int.cast_smul_eq_zsmul (R := ZMod 2) (u i) (v i)).symm
    change q (φ u) ∈ Submodule.span (ZMod 2) (Set.range v)
    rw [hb_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle := finrank_le_of_span_eq_top (R := ZMod 2) hspan
  simpa [rank2] using hle

lemma rank2_discGroup_le {n : ℕ} (D : EvenGram n) : rank2 (discGroup D) ≤ n := by
  refine rank2_le_of_surjective (φ := QuotientAddGroup.mk' (discRel D)) ?_
  intro x
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (s := discRel D) x
  exact ⟨v, by simpa [QuotientAddGroup.mk'_apply] using hv⟩

lemma rank2_C1pow (n : ℕ) : rank2 (Fin n → ZMod 2) = n := by
  rw [rank2_pi]
  have h : ∀ i : Fin n, rank2 (ZMod 2) = 1 := fun _ => by
    simpa using rank2_zmod_two_pow 1 (by norm_num : 1 ≤ 1)
  calc ∑ i : Fin n, rank2 (ZMod 2) = ∑ i : Fin n, (1 : ℕ) :=
        Finset.sum_congr rfl fun i _ => h i
    _ = n := by simp

/-! ## The diagonal even lattice `diag(2,…,2)` and its discriminant form -/

/-- Positive definiteness of an integral Gram matrix (in the elementary form used here). -/
def PosDefGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, (G i j : ℝ) * v i * v j

/-- The diagonal even lattice with Gram matrix `diag(2,…,2)` of rank `n`. -/
noncomputable def diag2 (n : ℕ) : EvenGram n where
  G := Matrix.diagonal (fun _ : Fin n => (2 : ℤ))
  isSymm := by
    rw [Matrix.IsSymm]
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h, eq_comm]
  even_diag := by
    intro i
    change Even ((Matrix.diagonal (fun _ : Fin n => (2 : ℤ))) i i)
    rw [Matrix.diagonal_apply_eq]
    exact ⟨1, by norm_num⟩
  det_ne_zero := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by norm_num

lemma diag2_posDef (n : ℕ) : PosDefGram (diag2 n).G := by
  intro v hv
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ((diag2 n).G i j : ℝ) * v i * v j
      = ∑ i : Fin n, ((2 : ℝ) * (v i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [diag2, Matrix.diagonal_apply]
      ring
    · intro j _ hji
      simp [diag2, Matrix.diagonal_apply, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hpos : 0 < (2 : ℝ) * (v i) ^ 2 := by
    have := sq_pos_of_ne_zero hi
    positivity
  refine Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, hpos⟩

lemma diag2_Gq (n : ℕ) :
    (diag2 n).Gq = Matrix.diagonal (fun _ : Fin n => (2 : ℚ)) := by
  ext i j
  by_cases h : i = j <;> simp [EvenGram.Gq, diag2, Matrix.diagonal_apply, h]

lemma diag2_Ginv (n : ℕ) :
    (diag2 n).Ginv = Matrix.diagonal (fun _ : Fin n => ((2 : ℚ))⁻¹) := by
  unfold EvenGram.Ginv
  rw [diag2_Gq]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i : Fin n => ((2 : ℚ))⁻¹ * (2 : ℚ)) = fun _ => (1 : ℚ) := by
    funext i; norm_num
  rw [hfun, Matrix.diagonal_one]

lemma diag2_qform (n : ℕ) (v : Fin n → ℤ) :
    (diag2 n).qform v = ∑ i : Fin n, (((v i : ℤ) ^ 2 : ℚ) / 4) := by
  unfold EvenGram.qform
  rw [EvenGram.bform_eq_sum, diag2_Ginv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The additive map `A_{diag(2,…,2)} → (ℤ/2)^n`, reducing coordinates mod 2. -/
noncomputable def diag2ToPi (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod 2) where
  toFun v i := (v i : ZMod 2)
  map_zero' := by funext i; simp
  map_add' := by intro v w; funext i; simp

lemma diag2ToPi_mem_discRel (n : ℕ) {v : Fin n → ℤ} (hv : v ∈ discRel (diag2 n)) :
    diag2ToPi n v = 0 := by
  obtain ⟨u, hu⟩ := (mem_discRel_iff (diag2 n) v).mp hv
  funext i
  have h := congrFun hu i
  have h2 : 2 * u i = v i := by
    simpa [EvenGram.Gmul, diag2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using h
  change (v i : ZMod 2) = 0
  rw [← h2, Int.cast_mul]
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2z, zero_mul]

/-- The additive map `A_{diag(2,…,2)} → (ℤ/2)^n`, reducing coordinates mod 2. -/
noncomputable def diag2Hom (n : ℕ) :
    discGroup (diag2 n) →+ (Fin n → ZMod 2) :=
  QuotientAddGroup.lift (discRel (diag2 n)) (diag2ToPi n)
    (fun v hv => diag2ToPi_mem_discRel n hv)

@[simp] lemma diag2Hom_mk (n : ℕ) (v : Fin n → ℤ) :
    diag2Hom n (QuotientAddGroup.mk v) = fun i => (v i : ZMod 2) := by
  simp [diag2Hom, diag2ToPi]

lemma diag2Hom_injective (n : ℕ) : Function.Injective (diag2Hom n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    rw [QuotientAddGroup.eq_zero_iff]
    rw [mem_discRel_iff]
    have hvi : ∀ i, (v i : ZMod 2) = 0 := by
      intro i
      have h := congrFun hx i
      simpa [diag2Hom_mk] using h
    have hdvd : ∀ i, (2 : ℤ) ∣ v i := by
      intro i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp (hvi i)
    choose u hu using hdvd
    refine ⟨u, ?_⟩
    funext i
    rw [hu i]
    simp [EvenGram.Gmul, diag2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

lemma diag2Hom_surjective (n : ℕ) : Function.Surjective (diag2Hom n) := by
  intro y
  refine ⟨QuotientAddGroup.mk (fun i => ((y i).val : ℤ)), ?_⟩
  funext i
  rw [diag2Hom_mk]
  change (((y i).val : ℤ) : ZMod 2) = y i
  simp

/-- The additive equivalence `A_{diag(2,…,2)} ≃+ (ℤ/2)^n`. -/
noncomputable def diag2Equiv (n : ℕ) :
    discGroup (diag2 n) ≃+ (Fin n → ZMod 2) :=
  AddEquiv.ofBijective (diag2Hom n)
    ⟨diag2Hom_injective n, diag2Hom_surjective n⟩

@[simp] lemma diag2Equiv_mk (n : ℕ) (v : Fin n → ℤ) :
    diag2Equiv n (QuotientAddGroup.mk v) = fun i => (v i : ZMod 2) := by
  change diag2Hom n (QuotientAddGroup.mk v) = _
  exact diag2Hom_mk n v

lemma QZ.sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (((∑ i ∈ s, f i : ℝ) : QZ)) = ∑ i ∈ s, ((f i : ℝ) : QZ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih]

/-- Evaluation of `C_1(1)` on a residue `z ∈ ℤ/2` with a lift `a ∈ ℤ`. -/
lemma Cform_one_one_of_intCast (z : ZMod 2) (a : ℤ) (hza : (a : ZMod 2) = z) :
    Cform 1 1 z = (((((a : ℤ) ^ 2 : ℤ) : ℝ) / 4 : ℝ) : QZ) := by
  rw [Cform_one_one_val z]
  have hdvd : (2 : ℤ) ∣ (z.val : ℤ) - a := by
    have h1 : (a : ZMod 2) = ((z.val : ℤ) : ZMod 2) := by
      rw [hza]
      have := ZMod.natCast_zmod_val z
      have hcast : ((z.val : ℕ) : ZMod 2) = ((z.val : ℤ) : ZMod 2) := by push_cast; ring
      rw [← hcast, this]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub a (z.val : ℤ) 2).mp h1
  obtain ⟨k, hk⟩ := hdvd
  -- z.val - a = 2k, so a = z.val - 2k
  have ha : a = (z.val : ℤ) - 2 * k := by linarith
  rw [ha]
  rw [QZ.coe_eq_iff]
  refine ⟨k * ((z.val : ℤ) - k), ?_⟩
  have hz : (z.val : ℤ) = 0 ∨ (z.val : ℤ) = 1 := by
    have := ZMod.val_lt z
    omega
  rcases hz with hz | hz <;> rw [hz] <;> push_cast <;> ring

/-- **The discriminant form of `diag(2,…,2)` is `C_1(1)^{⊕ n}`.** -/
theorem isometric_disc_diag2 (n : ℕ) :
    Isometric (discForm (diag2 n)) (C1pow n) := by
  refine ⟨diag2Equiv n, ?_⟩
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ v =>
    rw [diag2Equiv_mk, discForm_apply, diag2_qform]
    rw [show (((∑ i : Fin n, (((v i : ℤ) ^ 2 : ℚ) / 4) : ℚ) : ℝ) : QZ)
        = ∑ i : Fin n, (((((v i : ℤ) ^ 2 : ℚ) / 4 : ℚ) : ℝ) : QZ) by
      have h := QZ.sum_coe (Finset.univ)
        (fun i : Fin n => ((((v i : ℤ) ^ 2 : ℚ) / 4) : ℚ))
      simpa using h]
    unfold C1pow
    apply Finset.sum_congr rfl
    intro i _
    rw [Cform_one_one_of_intCast ((v i : ZMod 2)) (v i) rfl]
    congr 3
    push_cast
    ring



/-! ## Minimal rank of `C_1(1)^{⊕ n}` and the defect `τ` -/

/-- Minimal rank of an even positive definite lattice with a given discriminant form. -/
def IsMinimalRank {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (n : ℕ) : Prop :=
  (∃ D : EvenGram n, PosDefGram D.G ∧ Isometric (discForm D) q) ∧
    ∀ m : ℕ, (∃ D : EvenGram m, PosDefGram D.G ∧ Isometric (discForm D) q) → n ≤ m

lemma IsMinimalRank.unique {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ} {n m : ℕ}
    (hn : IsMinimalRank q n) (hm : IsMinimalRank q m) : n = m :=
  le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

/-- **`s_min(C_1(1)^{⊕ n}) = n`** (Paper A §4 block value, extended to all `n ≥ 1`);
realised by the diagonal lattice `diag(2,…,2)`, with the lower bound from
`rank₂(A) ≤ rank L`. -/
theorem sMin_C1pow (n : ℕ) (hn : 1 ≤ n) : IsMinimalRank (C1pow n) n := by
  refine ⟨⟨diag2 n, diag2_posDef n, isometric_disc_diag2 n⟩, ?_⟩
  intro m hm
  obtain ⟨D, hpos, hiso⟩ := hm
  obtain ⟨e, he⟩ := hiso
  have hrank : rank2 (discGroup D) = n := by
    rw [rank2_congr e, rank2_C1pow]
  have hle := rank2_discGroup_le D
  omega

/-- `ĉ(c)`: the representative of `c ∈ ℤ/8` in `{1,…,8}` (`ĉ(0)=8`). -/
def cHat (c : ZMod 8) : ℤ := if c = 0 then 8 else (c.val : ℤ)

/-- The defect `τ = (s_min - ĉ(c))/8`. -/
def tauValue (s : ℕ) (c : ZMod 8) : ℤ := (((s : ℤ) - cHat c) / 8)

lemma cHat_natCast (n : ℕ) :
    cHat (n : ZMod 8) = if n % 8 = 0 then 8 else ((n % 8 : ℕ) : ℤ) := by
  unfold cHat
  have hval : (n : ZMod 8).val = n % 8 := ZMod.val_natCast 8 n
  by_cases h : n % 8 = 0
  · have hz : (n : ZMod 8) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h
    simp [hz, h]
  · have hz : (n : ZMod 8) ≠ 0 := by
      intro h0
      exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n 8).mp h0))
    simp [hz, hval, h]

lemma nat_pred_div_eight_of_eq_zero {n q : ℕ} (h : n = 8 * q) (hq : 1 ≤ q) :
    (n - 1) / 8 = q - 1 := by
  subst h
  have h1 : 8 * q - 1 = 8 * (q - 1) + 7 := by omega
  rw [h1, Nat.mul_add_div (by norm_num : 0 < 8)]
  rw [Nat.div_eq_of_lt (by norm_num : 7 < 8)]
  simp

lemma nat_pred_div_eight_of_eq_succ {n q a : ℕ} (h : n = 8 * q + a)
    (ha1 : 1 ≤ a) (ha8 : a < 8) : (n - 1) / 8 = q := by
  subst h
  have h1 : 8 * q + a - 1 = 8 * q + (a - 1) := by omega
  rw [h1, Nat.mul_add_div (by norm_num : 0 < 8)]
  rw [Nat.div_eq_of_lt (by omega)]
  simp

/-- **Paper A Theorem 6.2(v)**: `τ(C_1(1)^{⊕ n}) = ⌊(n-1)/8⌋`. -/
theorem tau_C1pow (n : ℕ) (hn : 1 ≤ n) (c : ZMod 8) (hc : HasPhase (C1pow n) c) :
    tauValue n c = (((n - 1) / 8 : ℕ) : ℤ) := by
  have hc_eq : c = (n : ZMod 8) := hasPhase_unique hc (hasPhase_C1pow n)
  subst hc_eq
  unfold tauValue
  rw [cHat_natCast]
  have hq : n / 8 = 0 ∨ 1 ≤ n / 8 := by omega
  have hlt : n % 8 < 8 := Nat.mod_lt n (by norm_num)
  by_cases h0 : n % 8 = 0
  · rw [if_pos h0]
    have hn_eq : n = 8 * (n / 8) := by
      have := Nat.div_add_mod n 8
      rw [h0, add_zero] at this
      omega
    have hqpos : 1 ≤ n / 8 := by
      by_contra h; push Not at h
      have : n = 0 := by omega
      omega
    have hnZ : (n : ℤ) = 8 * ((n / 8 : ℕ) : ℤ) := by exact_mod_cast hn_eq
    have hdivZ : (((n : ℤ) - 8) / 8) = ((n / 8 : ℕ) : ℤ) - 1 := by
      have h8 : (n : ℤ) - 8 = 8 * (((n / 8 : ℕ) : ℤ) - 1) := by linarith
      rw [h8, Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]
    rw [hdivZ, nat_pred_div_eight_of_eq_zero hn_eq hqpos, Nat.cast_sub hqpos]
    ring
  · rw [if_neg h0]
    have hn_eq : n = 8 * (n / 8) + n % 8 := by
      have := Nat.div_add_mod n 8
      omega
    have ha1 : 1 ≤ n % 8 := by
      have := Nat.pos_of_ne_zero h0
      exact this
    have hnZ : (n : ℤ) = 8 * ((n / 8 : ℕ) : ℤ) + ((n % 8 : ℕ) : ℤ) := by
      exact_mod_cast hn_eq
    have hdivZ : (((n : ℤ) - ((n % 8 : ℕ) : ℤ)) / 8) = ((n / 8 : ℕ) : ℤ) := by
      have hsub : (n : ℤ) - ((n % 8 : ℕ) : ℤ) = 8 * ((n / 8 : ℕ) : ℤ) := by
        linarith
      rw [hsub, Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]
    rw [hdivZ, nat_pred_div_eight_of_eq_succ hn_eq ha1 hlt]

/-- **Paper A Theorem 6.2(ii)**: `C_1(1)^{⊕8}` and `C_1(1)^{⊕16}` have the same
`ℓ mod 8 = 0` and `c = 0`, but defects `τ = 0` and `τ = 1`. -/
theorem theorem62_ii :
    HasPhase (C1pow 8) 0 ∧ HasPhase (C1pow 16) 0 ∧
    rank2 (Fin 8 → ZMod 2) = 8 ∧ rank2 (Fin 16 → ZMod 2) = 16 ∧
    tauValue 8 0 = 0 ∧ tauValue 16 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (8 : ZMod 8) = 0 := by decide
    simpa [h] using hasPhase_C1pow 8
  · have h : (16 : ZMod 8) = 0 := by decide
    simpa [h] using hasPhase_C1pow 16
  · simpa using rank2_C1pow 8
  · simpa using rank2_C1pow 16
  · norm_num [tauValue, cHat]
  · norm_num [tauValue, cHat]

/-- **Paper A Theorem 6.2(v)**: the defect `τ` is unbounded on the family
`C_1(1)^{⊕ n}` (it takes the value `K` at `n = 8K+8`). -/
theorem theorem62_v_unbounded (K : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ c : ZMod 8, HasPhase (C1pow n) c → tauValue n c = K := by
  refine ⟨8 * K + 8, by omega, ?_⟩
  intro c hc
  rw [tau_C1pow _ (by omega) c hc]
  have h1 : 8 * K + 8 - 1 = 8 * K + 7 := by omega
  rw [h1, Nat.mul_add_div (by norm_num : 0 < 8)]
  rw [Nat.div_eq_of_lt (by norm_num : 7 < 8)]
  simp

end PaperA

#print axioms PaperA.hasPhase_C1pow
#print axioms PaperA.rank2_discGroup_le
#print axioms PaperA.diag2_posDef
#print axioms PaperA.isometric_disc_diag2
#print axioms PaperA.sMin_C1pow
#print axioms PaperA.tau_C1pow
#print axioms PaperA.theorem62_ii
#print axioms PaperA.theorem62_v_unbounded

/-! ============================================================================
  Paper A §6, Theorem `thm:carry` items (2) and (5): the carry defect on the
  blocks `E_1`, `C_1(3)` and `C_3(5)`.

  This file extends the `PaperA_CarryExt.lean` base (copied verbatim above) with:
  * the block `E_1 = ((ℤ/2)^2, xy/2)`, its Lagrangian, and the Gauss-sum phases
    `c(E_1) = 0`, `c(C_1(3)) = 7`, `c(E_1 ⊕ C_1(3)) = 7`;
  * the Milgram congruence as an explicit hypothesis `MilgramPD` and the
    resulting rank lower bound, giving `s_min(E_1) = 8`, `s_min(C_1(3)) = 7`,
    `s_min(E_1 ⊕ C_1(3)) = 7` conditionally on explicit rank realisations;
  * Theorem 6.1(5): `d(E_1, C_1(3)) = -1 ≠ 0 = d(0, C_1(3))`;
  * Theorem 6.1(2): the values `0` (unconditional), `-1`, and `-2` occur.
============================================================================ -/

namespace PaperA

/-! ## Auxiliary facts copied from the core development -/

/-- Equality in `QZ` of half-integers is congruence mod `2`. -/
lemma QZ.coe_div_two_eq_iff {a b : ℤ} :
    (((a : ℝ) / 2 : ℝ) : QZ) = (((b : ℝ) / 2 : ℝ) : QZ) ↔ (a : ZMod 2) = (b : ZMod 2) := by
  rw [QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hZ : a - b = m * 2 := by
      have h2 : ((a - b : ℤ) : ℝ) = ((m * 2 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-m, by omega⟩
  · intro h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    have hZ : a - b = (-t) * 2 := by omega
    refine ⟨-t, ?_⟩
    have hR : (a : ℝ) - (b : ℝ) = -(t : ℝ) * 2 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hZ
      push_cast at h
      linarith [h]
    push_cast
    linarith [hR]

section IsotropicDef

variable {A : Type*} [AddCommGroup A]

/-- An isotropic subgroup for the quadratic form `q`: `q` vanishes on it and its polar form
vanishes on it. -/
def IsIsotropic (q : A → QZ) (K : AddSubgroup A) : Prop :=
  (∀ k ∈ K, q k = 0) ∧ (∀ k ∈ K, ∀ k' ∈ K, polar q k k' = 0)

end IsotropicDef

/-! ## The block `E_r = ((ℤ/2^r)², xy/2^r)` -/

/-- The `2`-primary block `E_r = ((ℤ/2^r)^2, xy/2^r)` of Paper A §2. -/
noncomputable def Eform (r : ℕ) (x : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  (((((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : QZ)

/-- The block `E_1 = ((ℤ/2)^2, xy/2)`. -/
noncomputable def E1 : (ZMod 2 × ZMod 2) → QZ := Eform 1

/-- The additive character `ℤ/2 → ℚ/ℤ`, `z ↦ z/2`. -/
noncomputable def z2QZ : ZMod 2 →+ QZ where
  toFun x := ((((x.val : ℤ) : ℝ) / 2 : ℝ) : QZ)
  map_zero' := by
    have h0 : (0 : ZMod 2).val = 0 := by decide
    simp [h0]
  map_add' x y := by
    have hdvd : ((2 : ℕ) : ℤ) ∣ ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) := by
      fin_cases x <;> fin_cases y <;> decide
    obtain ⟨k, hk⟩ := hdvd
    have hk' : ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) = 2 * k := hk
    have hkR : ((x + y).val : ℝ) - ((x.val : ℝ) + (y.val : ℝ)) = 2 * (k : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hk'
      push_cast at h
      linarith [h]
    rw [← AddCircle.coe_add, QZ.coe_eq_iff]
    refine ⟨k, ?_⟩
    push_cast
    linarith [hkR]

lemma z2QZ_apply (x : ZMod 2) : z2QZ x = ((((x.val : ℤ) : ℝ) / 2 : ℝ) : QZ) := rfl

lemma z2QZ_zero : z2QZ (0 : ZMod 2) = 0 := by
  rw [z2QZ_apply]
  have h : (0 : ZMod 2).val = 0 := by decide
  rw [h]
  simp

lemma z2QZ_one : z2QZ (1 : ZMod 2) = (((1 : ℝ) / 2 : ℝ) : QZ) := by
  rw [z2QZ_apply]
  have h : (1 : ZMod 2).val = 1 := by decide
  rw [h]
  norm_num

lemma E1_eq (x : ZMod 2 × ZMod 2) : E1 x = z2QZ (x.1 * x.2) := by
  have hL : E1 x = (((((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ℝ) / 2 : ℝ) : QZ) := by
    simp [E1, Eform]
  have hR : z2QZ (x.1 * x.2) = (((((x.1 * x.2).val : ℤ) : ℝ) / 2 : ℝ) : QZ) := rfl
  rw [hL, hR, QZ.coe_div_two_eq_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma polar_E1 (x y : ZMod 2 × ZMod 2) :
    polar E1 x y = z2QZ (x.1 * y.2 + x.2 * y.1) := by
  have hsub : ∀ a b : ZMod 2, z2QZ a - z2QZ b = z2QZ (a - b) := by
    intro a b
    rw [sub_eq_add_neg, ← map_neg, ← map_add, sub_eq_add_neg]
  simp only [polar, E1_eq]
  rw [hsub, hsub]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma z2QZ_zero_iff (x : ZMod 2) : z2QZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rcases zmod2_val_cases x with h0 | h1
    · exact hx h0
    · rw [h1, z2QZ_one] at h
      have h2 : (((1 : ℝ) / 2 : ℝ) : QZ) = ((0 : ℝ) : QZ) := by simpa using h
      rw [QZ.coe_eq_iff] at h2
      obtain ⟨m, hm⟩ := h2
      have hm2 : (2 : ℝ) * (m : ℝ) = 1 := by linarith [hm]
      have hmZ : (2 : ℤ) * m = 1 := by exact_mod_cast hm2
      omega
  · rintro rfl
    exact z2QZ_zero

lemma E1_zero_zero : E1 (0, 0) = 0 := by
  rw [E1_eq]
  have h : (0 : ZMod 2) * 0 = 0 := by decide
  rw [h, z2QZ_zero]

lemma E1_zero_one : E1 (0, 1) = 0 := by
  rw [E1_eq]
  have h : (0 : ZMod 2) * 1 = 0 := by decide
  rw [h, z2QZ_zero]

lemma E1_one_zero : E1 (1, 0) = 0 := by
  rw [E1_eq]
  have h : (1 : ZMod 2) * 0 = 0 := by decide
  rw [h, z2QZ_zero]

lemma E1_one_one : E1 (1, 1) = (((1 : ℝ) / 2 : ℝ) : QZ) := by
  rw [E1_eq]
  have h : (1 : ZMod 2) * 1 = 1 := by decide
  rw [h, z2QZ_one]

lemma cexp_half : cexp ((((1 : ℝ) / 2 : ℝ) : QZ)) = -1 := by
  unfold cexp
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : 2 * Real.pi / (1 : ℝ) * (1 / 2 : ℝ) = (Real.pi : ℝ) := by ring
  rw [h]
  have h2 : ((Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by push_cast; ring
  rw [h2, Complex.exp_pi_mul_I]

theorem isFiniteMetricGroup_E1 : IsFiniteMetricGroup E1 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [E1_eq]; simp [z2QZ_zero]
    · intro x; rw [E1_eq, E1_eq]; congr 1
      simp only [Prod.fst_neg, Prod.snd_neg]
      ring
    · intro x y z
      rw [polar_E1, polar_E1, polar_E1, ← map_add]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro x y z
      rw [polar_E1, polar_E1, polar_E1, ← map_add]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add]
      ring
  · intro x hx
    have h1 : z2QZ x.1 = 0 := by
      have h := hx (0, 1)
      rw [polar_E1] at h
      simpa using h
    have h2 : z2QZ x.2 = 0 := by
      have h := hx (1, 0)
      rw [polar_E1] at h
      simpa using h
    exact Prod.ext ((z2QZ_zero_iff x.1).mp h1) ((z2QZ_zero_iff x.2).mp h2)

lemma gaussSum_E1 : gaussSum E1 = 2 := by
  unfold gaussSum
  change (∑ x : ZMod 2 × ZMod 2, cexp (E1 x)) = 2
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod_two, E1_zero_zero, E1_zero_one, E1_one_zero, E1_one_one,
    cexp_zero, cexp_half]
  norm_num

lemma tau_E1 : tau E1 = 1 := by
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Fintype.card_prod, ZMod.card]
  rw [tau, gaussSum_E1, hcard]
  have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

lemma hasPhase_E1 : HasPhase E1 0 := by
  rw [HasPhase, tau_E1]
  have h0 : (0 : ZMod 8).val = 0 := by decide
  rw [h0, pow_zero]

/-- The subgroup `⟨(1,0)⟩ ≤ (ℤ/2)^2`. -/
def e1Line : AddSubgroup (ZMod 2 × ZMod 2) where
  carrier := {x | x.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 + y.2 = 0
    rw [show x.2 = 0 from hx, show y.2 = 0 from hy, add_zero]
  neg_mem' := by
    intro x hx
    change -x.2 = 0
    rw [show x.2 = 0 from hx, neg_zero]

/-- `E_1` is metabolic: `⟨(1,0)⟩ ≤ (ℤ/2)^2` is a Lagrangian. -/
theorem E1_lagrangian :
    IsIsotropic E1 e1Line ∧ ∀ x : ZMod 2 × ZMod 2, (∀ y ∈ e1Line, polar E1 x y = 0) → x ∈ e1Line := by
  constructor
  · constructor
    · intro k hk
      have hk' : k.2 = 0 := hk
      rw [E1_eq, hk', mul_zero, z2QZ_zero]
    · intro k hk k' hk'
      have hk1 : k.2 = 0 := hk
      have hk2 : k'.2 = 0 := hk'
      rw [polar_E1, hk1, hk2]
      simp [z2QZ_zero]
  · intro x hx
    have hmem : (1, 0) ∈ e1Line := by
      change (0 : ZMod 2) = 0
      rfl
    have h := hx (1, 0) hmem
    rw [polar_E1] at h
    have h' : z2QZ x.2 = 0 := by simpa using h
    exact (z2QZ_zero_iff x.2).mp h'

/-! ## The block `C_1(3) = (ℤ/2, 3x²/4)` and its phase `c = 7` -/

lemma Cform_one_three_zero : Cform 1 3 (0 : ZMod 2) = 0 := by
  unfold Cform
  have h0 : (0 : ZMod 2).val = 0 := by decide
  simp [h0]

lemma Cform_one_three_one : Cform 1 3 (1 : ZMod 2) = (((3 : ℝ) / 4 : ℝ) : QZ) := by
  unfold Cform
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [h1]
  congr 1
  norm_num

lemma cexp_three_quarters : cexp ((((3 : ℝ) / 4 : ℝ) : QZ)) = -Complex.I := by
  unfold cexp
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : 2 * Real.pi / (1 : ℝ) * (3 / 4 : ℝ) = (3 * Real.pi / 2 : ℝ) := by ring
  rw [h]
  have h2 : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I
      = (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h2, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

lemma gaussSum_Cform_one_three : gaussSum (Cform 1 3) = 1 - Complex.I := by
  unfold gaussSum
  change (∑ x : ZMod 2, cexp (Cform 1 3 x)) = 1 - Complex.I
  rw [sum_zmod_two, Cform_one_three_zero, Cform_one_three_one, cexp_zero, cexp_three_quarters]
  ring

lemma zeta8_pow_seven : zeta8 ^ 7 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h2 : ((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) = 2 := by
      rw [← sq]; exact this
    exact_mod_cast h2
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℂ => z * z) h0
    simp [hsq] at this
  have hmul : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * zeta8 = 1 := by
    rw [zeta8_eq_one_add_I, div_mul_div_comm]
    have hnum : (1 - Complex.I) * (1 + Complex.I) = (2 : ℂ) := by
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -hi
    rw [hnum]
    rw [div_eq_one_iff_eq (mul_ne_zero hne hne)]
    exact hsq.symm
  have h7 : zeta8 ^ 7 * zeta8 = 1 := by
    rw [← pow_succ, zeta8_pow_eight]
  have hz : zeta8 ≠ 0 := by
    intro h0
    rw [h0] at h7
    simp at h7
  exact mul_right_cancel₀ hz (h7.trans hmul.symm)

lemma tau_Cform_one_three : tau (Cform 1 3) = zeta8 ^ 7 := by
  haveI : NeZero (2 ^ 1) := ⟨by norm_num⟩
  have hcard : Fintype.card (ZMod (2 ^ 1)) = 2 := by rw [ZMod.card]; norm_num
  rw [tau, gaussSum_Cform_one_three, hcard, zeta8_pow_seven]
  have hsqrt : Real.sqrt ((2 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num
  rw [hsqrt]

lemma hasPhase_Cform_one_three : HasPhase (Cform 1 3) 7 := by
  rw [HasPhase, tau_Cform_one_three]
  have h7 : (7 : ZMod 8).val = 7 := by decide
  rw [h7]

/-- `c(E_1 ⊕ C_1(3)) = 7`. -/
theorem hasPhase_E1_orth_C13 : HasPhase (orth E1 (Cform 1 3)) 7 := by
  have h := hasPhase_orth (q₁ := E1) (q₂ := Cform 1 3) hasPhase_E1 hasPhase_Cform_one_three
  have h0 : (0 : ZMod 8) + 7 = 7 := by decide
  rw [h0] at h
  exact h

/-! ## Isometries and minimal rank -/

lemma Isometric.symm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → QZ} {q' : B → QZ} (h : Isometric q q') : Isometric q' q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  have hx := he (e.symm x)
  rw [e.apply_symm_apply] at hx
  exact hx.symm

lemma Isometric.trans {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {q : A → QZ} {q' : B → QZ} {q'' : C → QZ} (h : Isometric q q') (h' : Isometric q' q'') :
    Isometric q q'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun x => ?_⟩
  rw [AddEquiv.trans_apply, he', he]

lemma IsMinimalRank.of_isometric {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [Fintype B] {q : A → QZ} {q' : B → QZ} (h : Isometric q q')
    {n : ℕ} (hn : IsMinimalRank q n) : IsMinimalRank q' n := by
  constructor
  · obtain ⟨D, hpos, hiso⟩ := hn.1
    exact ⟨D, hpos, Isometric.trans hiso h⟩
  · intro m hm
    obtain ⟨D, hpos, hiso⟩ := hm
    exact hn.2 m ⟨D, hpos, Isometric.trans hiso (Isometric.symm h)⟩

/-! ## The Milgram congruence as an explicit hypothesis and its lower bound -/

/-- Milgram's congruence for even positive definite lattices as an explicit
hypothesis: `n ≡ c(discForm D) (mod 8)` for every `D : EvenGram n` with positive
definite Gram matrix. -/
def MilgramPD : Prop :=
  ∀ (n : ℕ) (D : EvenGram n) (c : ZMod 8),
    PosDefGram D.G → HasPhase (discForm D) c → (n : ZMod 8) = c

/-- An even positive definite lattice of rank `n` with discriminant form `q`. -/
def RealisedAt {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) (n : ℕ) : Prop :=
  ∃ D : EvenGram n, PosDefGram D.G ∧ Isometric (discForm D) q

lemma hasPhase_of_isometric_discForm {n : ℕ} (D : EvenGram n)
    {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hiso : Isometric (discForm D) q) {c : ZMod 8} (hc : HasPhase q c) :
    HasPhase (discForm D) c := by
  obtain ⟨e, he⟩ := hiso
  refine hasPhase_congr e.symm (fun x => ?_) hc
  have h := he (e.symm x)
  rw [e.apply_symm_apply] at h
  exact h.symm

lemma rank_mod8_of_milgram (hmil : MilgramPD) {n : ℕ} (D : EvenGram n)
    (hpos : PosDefGram D.G) {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hiso : Isometric (discForm D) q) {c : ZMod 8} (hc : HasPhase q c) :
    (n : ZMod 8) = c :=
  hmil n D c hpos (hasPhase_of_isometric_discForm D hiso hc)

lemma rank2_le_of_realised {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    {n : ℕ} (h : RealisedAt q n) : rank2 A ≤ n := by
  obtain ⟨D, _, hiso⟩ := h
  obtain ⟨e, _⟩ := hiso
  rw [← rank2_congr e]
  exact rank2_discGroup_le D

lemma rank2_ZMod2 : rank2 (ZMod 2) = 1 := by
  simpa using rank2_zmod_two_pow 1 (by norm_num : 1 ≤ 1)

lemma rank2_ZMod2_prod : rank2 (ZMod 2 × ZMod 2) = 2 := by
  rw [rank2_prod (A := ZMod 2) (B := ZMod 2), rank2_ZMod2]

lemma rank2_ZMod2_prod_prod : rank2 ((ZMod 2 × ZMod 2) × ZMod 2) = 3 := by
  rw [rank2_prod (A := ZMod 2 × ZMod 2) (B := ZMod 2), rank2_ZMod2_prod, rank2_ZMod2]

/-- `s_min(E_1) = 8` modulo `MilgramPD` and a rank-`8` realisation. -/
theorem sMin_E1_of_milgram (hmil : MilgramPD) (h : RealisedAt E1 8) :
    IsMinimalRank E1 8 := by
  refine ⟨h, ?_⟩
  intro m hm
  obtain ⟨D, hpos, hiso⟩ := hm
  have hmod := rank_mod8_of_milgram hmil D hpos hiso hasPhase_E1
  have hle : rank2 (ZMod 2 × ZMod 2) ≤ m := rank2_le_of_realised ⟨D, hpos, hiso⟩
  rw [rank2_ZMod2_prod] at hle
  have hdvd : 8 ∣ m := by
    rw [ZMod.natCast_eq_zero_iff] at hmod
    exact hmod
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- `s_min(C_1(3)) = 7` modulo `MilgramPD` and a rank-`7` realisation. -/
theorem sMin_C13_of_milgram (hmil : MilgramPD) (h : RealisedAt (Cform 1 3) 7) :
    IsMinimalRank (Cform 1 3) 7 := by
  refine ⟨h, ?_⟩
  intro m hm
  obtain ⟨D, hpos, hiso⟩ := hm
  have hmod := rank_mod8_of_milgram hmil D hpos hiso hasPhase_Cform_one_three
  have hle : rank2 (ZMod 2) ≤ m := rank2_le_of_realised ⟨D, hpos, hiso⟩
  rw [rank2_ZMod2] at hle
  have hval : m % 8 = 7 := by
    have h1 := congrArg ZMod.val hmod
    rw [ZMod.val_natCast] at h1
    have h7 : (7 : ZMod 8).val = 7 := by decide
    rw [h7] at h1
    exact h1
  omega

/-- `s_min(E_1 ⊕ C_1(3)) = 7` modulo `MilgramPD` and a rank-`7` realisation. -/
theorem sMin_E1_C13_of_milgram (hmil : MilgramPD)
    (h : RealisedAt (orth E1 (Cform 1 3)) 7) :
    IsMinimalRank (orth E1 (Cform 1 3)) 7 := by
  refine ⟨h, ?_⟩
  intro m hm
  obtain ⟨D, hpos, hiso⟩ := hm
  have hmod := rank_mod8_of_milgram hmil D hpos hiso hasPhase_E1_orth_C13
  have hle : rank2 ((ZMod 2 × ZMod 2) × ZMod 2) ≤ m := rank2_le_of_realised ⟨D, hpos, hiso⟩
  rw [rank2_ZMod2_prod_prod] at hle
  have hval : m % 8 = 7 := by
    have h1 := congrArg ZMod.val hmod
    rw [ZMod.val_natCast] at h1
    have h7 : (7 : ZMod 8).val = 7 := by decide
    rw [h7] at h1
    exact h1
  omega

/-! ## The carry defect `d` of Paper A §6 -/

/-- The carry defect `d(A,B) = (s_min(A ⊕ B) - s_min(A) - s_min(B)) / 8`. -/
def carryDefect (sA sB sAB : ℤ) : ℤ := (sAB - sA - sB) / 8

/-! ## The trivial form: `s_min(0) = 0` -/

/-- The trivial quadratic form on the trivial group `(ℤ/2)^0`. -/
def zeroForm : (Fin 0 → ZMod 2) → QZ := fun _ => 0

lemma polar_zeroForm (x y : Fin 0 → ZMod 2) : polar zeroForm x y = 0 := by
  simp [polar, zeroForm]

theorem isFiniteMetricGroup_zeroForm : IsFiniteMetricGroup zeroForm := by
  haveI : Subsingleton (Fin 0 → ZMod 2) := ⟨fun a b => funext fun i => i.elim0⟩
  refine ⟨⟨rfl, fun x => rfl, ?_, ?_⟩, ?_⟩
  · intro x y z; simp [polar_zeroForm]
  · intro x y z; simp [polar_zeroForm]
  · intro x _
    exact Subsingleton.elim x 0

/-- The empty even lattice (rank `0`). -/
noncomputable def zeroEvenGram : EvenGram 0 where
  G := 0
  isSymm := by simp [Matrix.IsSymm]
  even_diag := by
    intro i
    exact i.elim0
  det_ne_zero := by
    rw [Matrix.det_fin_zero]
    norm_num

lemma zeroEvenGram_posDef : PosDefGram zeroEvenGram.G := by
  intro v hv
  exact absurd (funext fun i => i.elim0) hv

lemma subsingleton_discGroup_zero : Subsingleton (discGroup zeroEvenGram) := by
  haveI : Fintype (discGroup zeroEvenGram) := instFintypeDiscGroup zeroEvenGram
  have hcard : Fintype.card (discGroup zeroEvenGram) = 1 := by
    rw [← Nat.card_eq_fintype_card, card_discGroup]
    have hdet : zeroEvenGram.G.det = 1 := by
      simp [zeroEvenGram, Matrix.det_fin_zero]
    rw [hdet]
    simp
  exact Fintype.card_le_one_iff_subsingleton.mp (by omega)

noncomputable def zeroEquiv : discGroup zeroEvenGram ≃+ (Fin 0 → ZMod 2) where
  toFun := fun _ => 0
  invFun := fun _ => 0
  left_inv := fun x => by
    haveI := subsingleton_discGroup_zero
    exact Subsingleton.elim _ _
  right_inv := fun x => by
    haveI : Subsingleton (Fin 0 → ZMod 2) := ⟨fun a b => funext fun i => i.elim0⟩
    exact Subsingleton.elim _ _
  map_add' := fun x y => by
    haveI := subsingleton_discGroup_zero
    exact Subsingleton.elim _ _

theorem isometric_disc_zero : Isometric (discForm zeroEvenGram) zeroForm := by
  haveI := subsingleton_discGroup_zero
  haveI : Subsingleton (Fin 0 → ZMod 2) := ⟨fun a b => funext fun i => i.elim0⟩
  refine ⟨zeroEquiv, fun x => ?_⟩
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx]
  show (0 : QZ) = discForm zeroEvenGram 0
  rw [← QuotientAddGroup.mk_zero (discRel zeroEvenGram), discForm_mk]
  simp [discFormQ, EvenGram.qform, EvenGram.bform]

theorem sMin_zero : IsMinimalRank zeroForm 0 :=
  ⟨⟨zeroEvenGram, zeroEvenGram_posDef, isometric_disc_zero⟩, fun m _ => Nat.zero_le m⟩

/-! ## Theorem 6.1(5): `d` does not descend to the Witt group -/

/-- **Theorem 6.1(5)** (Paper A §6), modulo `MilgramPD` and the three explicit rank
realisations: `E_1` is metabolic, `s_min(E_1) = 8`, `s_min(C_1(3)) = 7`,
`s_min(E_1 ⊕ C_1(3)) = 7`, hence
`d(E_1, C_1(3)) = (7 - 8 - 7)/8 = -1 ≠ 0 = (7 - 0 - 7)/8 = d(0, C_1(3))`. -/
theorem thm_carry_5 (hmil : MilgramPD)
    (hE1 : RealisedAt E1 8) (hC : RealisedAt (Cform 1 3) 7)
    (hsum : RealisedAt (orth E1 (Cform 1 3)) 7) :
    (IsIsotropic E1 e1Line ∧
      ∀ x : ZMod 2 × ZMod 2, (∀ y ∈ e1Line, polar E1 x y = 0) → x ∈ e1Line) ∧
    IsMinimalRank E1 8 ∧ IsMinimalRank (Cform 1 3) 7 ∧
    IsMinimalRank (orth E1 (Cform 1 3)) 7 ∧
    IsMinimalRank zeroForm 0 ∧
    carryDefect 8 7 7 = -1 ∧ carryDefect 0 7 7 = 0 ∧
    carryDefect 8 7 7 ≠ carryDefect 0 7 7 := by
  refine ⟨E1_lagrangian, sMin_E1_of_milgram hmil hE1, sMin_C13_of_milgram hmil hC,
    sMin_E1_C13_of_milgram hmil hsum, sMin_zero, ?_⟩
  norm_num [carryDefect]

/-! ## Theorem 6.1(2): the three values `0`, `-1`, `-2` occur -/

/-- `C_1(1)` is `C1pow 1` under a reindexing. -/
noncomputable def evalZeroEquiv : (Fin 1 → ZMod 2) ≃+ ZMod 2 where
  toFun x := x 0
  invFun a := fun _ => a
  left_inv x := by funext i; fin_cases i; simp
  right_inv a := by simp
  map_add' x y := rfl

lemma isometric_C1pow_one_Cform : Isometric (C1pow 1) (Cform 1 1) := by
  refine ⟨evalZeroEquiv, fun x => ?_⟩
  simp [C1pow, evalZeroEquiv]

/-- The additive equivalence `(ℤ/2)^2 ≃+ (ℤ/2)^{⊕ 2}`. -/
noncomputable def pi2Equiv : (ZMod 2 × ZMod 2) ≃+ (Fin 2 → ZMod 2) where
  toFun p := fun i : Fin 2 => if i = 0 then p.1 else p.2
  invFun f := (f 0, f 1)
  left_inv p := by simp
  right_inv f := by
    funext i
    fin_cases i <;> simp
  map_add' p q := by
    funext i
    by_cases h : i = 0 <;> simp [h]

lemma isometric_orth_C11_C11_C1pow2 :
    Isometric (orth (Cform 1 1) (Cform 1 1)) (C1pow 2) := by
  refine ⟨pi2Equiv, fun p => ?_⟩
  simp [C1pow, pi2Equiv, orth, Fin.sum_univ_two]

theorem sMin_Cform_one_one : IsMinimalRank (Cform 1 1) 1 :=
  (sMin_C1pow 1 (by norm_num)).of_isometric isometric_C1pow_one_Cform

theorem sMin_orth_C11_C11 : IsMinimalRank (orth (Cform 1 1) (Cform 1 1)) 2 :=
  (sMin_C1pow 2 (by norm_num)).of_isometric (Isometric.symm isometric_orth_C11_C11_C1pow2)

/-- The value `d = 0` occurs unconditionally: `d(C_1(1), C_1(1)) = (2 - 1 - 1)/8 = 0`. -/
theorem defect_zero_occurs :
    IsMinimalRank (Cform 1 1) 1 ∧
    IsMinimalRank (orth (Cform 1 1) (Cform 1 1)) 2 ∧
    carryDefect 1 1 2 = 0 :=
  ⟨sMin_Cform_one_one, sMin_orth_C11_C11, by norm_num [carryDefect]⟩

/-- The value `d = -2` occurs (conditionally on the two block values
`s_min(C_3(5)) = 9`, `s_min(C_3(5)^2) = 2`):
`d(C_3(5), C_3(5)) = (2 - 9 - 9)/8 = -2`. -/
theorem defect_minus_two_occurs (hC : IsMinimalRank (Cform 3 5) 9)
    (hCC : IsMinimalRank (orth (Cform 3 5) (Cform 3 5)) 2) :
    IsMinimalRank (Cform 3 5) 9 ∧
    IsMinimalRank (orth (Cform 3 5) (Cform 3 5)) 2 ∧
    carryDefect 9 9 2 = -2 :=
  ⟨hC, hCC, by norm_num [carryDefect]⟩

/-- The value `d = -1` occurs (conditionally on the rank realisations and `MilgramPD`):
`d(E_1, C_1(3)) = (7 - 8 - 7)/8 = -1`. -/
theorem defect_minus_one_occurs (hmil : MilgramPD)
    (hE1 : RealisedAt E1 8) (hC : RealisedAt (Cform 1 3) 7)
    (hsum : RealisedAt (orth E1 (Cform 1 3)) 7) :
    IsMinimalRank E1 8 ∧ IsMinimalRank (Cform 1 3) 7 ∧
    IsMinimalRank (orth E1 (Cform 1 3)) 7 ∧ carryDefect 8 7 7 = -1 :=
  ⟨sMin_E1_of_milgram hmil hE1, sMin_C13_of_milgram hmil hC,
    sMin_E1_C13_of_milgram hmil hsum, by norm_num [carryDefect]⟩

end PaperA

#print axioms PaperA.hasPhase_E1
#print axioms PaperA.hasPhase_Cform_one_three
#print axioms PaperA.hasPhase_E1_orth_C13
#print axioms PaperA.E1_lagrangian
#print axioms PaperA.sMin_E1_of_milgram
#print axioms PaperA.sMin_C13_of_milgram
#print axioms PaperA.sMin_E1_C13_of_milgram
#print axioms PaperA.sMin_zero
#print axioms PaperA.thm_carry_5
#print axioms PaperA.defect_zero_occurs
#print axioms PaperA.defect_minus_two_occurs
#print axioms PaperA.defect_minus_one_occurs
