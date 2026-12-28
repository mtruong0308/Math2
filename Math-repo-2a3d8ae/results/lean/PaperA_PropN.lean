import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Paper A, §3, Proposition N (Non-injectivity): the metabolic clause

Self-contained Lean 4 formalisation (import Mathlib only) of the final clauses of
Paper A Proposition N:

* `IsLagrangian q L`: a Lagrangian subgroup of a finite metric group `(A,q)`:
  `q` vanishes on `L`, `L` is polar-isotropic and `L = L^⊥`.
* `Metabolic q`: `q` carries a Lagrangian subgroup.
* `card_eq_sq_of_lagrangian`: `|A| = |L|²` for a Lagrangian `L` (double counting
  with characters `cexp (polar q a l)`).
* `gaussSum_eq_card_of_lagrangian`: for a Lagrangian `L`,
  `G(q) = ∑_{a∈A} exp(2πi q(a)) = |L|`.
* `hasPhase_zero_of_lagrangian` / `hasPhase_zero_of_metabolic`:
  `τ(q) = 1`, i.e. `HasPhase q 0`, so every metabolic form lies in `ker c`.

Not formalised from Proposition N: the order-4 assertion for the Witt class of
`A₀`, the positive definite realisation `A₁² ⊕ E₆` of rank 8, and the consequence
`|W_pt| > 8`.
-/

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PaperA

/-! ## The value group `ℝ/ℤ` and the exponential character -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-- The canonical character `ℝ/ℤ → ℂ`, `x ↦ exp(2π i x)`. -/
noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

@[simp] lemma cexp_zero : cexp 0 = 1 := by
  simp [cexp]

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

lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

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
  simp only [polar]; abel

lemma polar_symm (h : IsQuadraticForm q) (x y : A) : polar q x y = polar q y x := by
  simp only [polar]; rw [add_comm x y]; abel

lemma polar_zero_left (h : IsQuadraticForm q) (y : A) : polar q 0 y = 0 := by
  have h1 := h.polar_add_left 0 0 y
  simp only [zero_add] at h1
  exact (add_left_cancel (a := polar q 0 y) (by simpa using h1)).symm

lemma polar_zero_right (h : IsQuadraticForm q) (x : A) : polar q x 0 = 0 := by
  rw [h.polar_symm, h.polar_zero_left]

end IsQuadraticForm

/-- A Lagrangian subgroup: totally isotropic and self-orthogonal. -/
def IsLagrangian (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-- A metabolic finite metric group: one carrying a Lagrangian subgroup. -/
def Metabolic (q : A → QZ) : Prop := ∃ L : AddSubgroup A, IsLagrangian q L

end Quadratic

/-! ## Gauss sums and phases -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a∈A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

/-- `ζ₈ = exp(2πi/8)`. -/
noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

/-- `c` is a Gauss-sum phase of `q` if `τ(q) = ζ₈^c`. -/
def HasPhase (q : A → QZ) (c : ZMod 8) : Prop :=
  tau q = zeta8 ^ c.val

/-! ### Character sums -/

/-- The exponential character attached to an additive homomorphism `φ : A →+ QZ`. -/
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

/-- Sum over a subgroup of the character `k ↦ cexp (polar q x k)`. -/
lemma sum_cexp_polar_sub (hq : IsQuadraticForm q) (K : AddSubgroup A) (x : A)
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

end GaussSum

/-! ## The cardinality and Gauss-sum identities for a Lagrangian -/

section Lagrangian

variable {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}

/-- Double counting: for a non-degenerate finite metric group and a Lagrangian subgroup
`L`, one has `|A| = |L|²`. -/
theorem card_eq_sq_of_lagrangian (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) [Fintype L] : Fintype.card A = Fintype.card L ^ 2 := by
  classical
  -- Step 1: summing first over `l ∈ L`, the double sum is `|A|`.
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
  -- Step 2: summing first over `a ∈ A`, only `a ∈ L^⊥ = L` survives.
  have hL' : (∑ a : A, ∑ l : L, cexp (polar q a l.1)) =
      (Fintype.card L : ℂ) ^ 2 := by
    have hcond : ∀ a : A, (∀ y ∈ L, polar q a y = 0) ↔ a ∈ L := by
      intro a
      constructor
      · exact hL.2.2 a
      · intro ha y hy
        exact hL.2.1 a ha y hy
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

/-- For a Lagrangian subgroup `L`, the Gauss sum equals `|L|`. -/
theorem gaussSum_eq_card_of_lagrangian (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) [Fintype L] : gaussSum q = (Fintype.card L : ℂ) := by
  classical
  have hmul : (Fintype.card L : ℂ) * gaussSum q =
      ∑ a : A, ∑ l : L, cexp (q a) * cexp (polar q a l.1) := by
    calc (Fintype.card L : ℂ) * gaussSum q
        = ∑ l : L, ∑ a : A, cexp (q a) := by
          rw [gaussSum, Finset.sum_const, nsmul_eq_mul]
          simp
      _ = ∑ l : L, ∑ a : A, cexp (q (a + l.1)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          exact (Equiv.sum_comp (Equiv.addRight l.1) (fun a : A => cexp (q a))).symm
      _ = ∑ l : L, ∑ a : A, cexp (q a) * cexp (polar q a l.1) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← cexp_add]
          congr 1
          rw [hq.1.quad_add a l.1, hL.1 l.1 l.2]
          simp
      _ = ∑ a : A, ∑ l : L, cexp (q a) * cexp (polar q a l.1) :=
          Finset.sum_comm
  have hlhs : (∑ a : A, ∑ l : L, cexp (q a) * cexp (polar q a l.1)) =
      (Fintype.card L : ℂ) ^ 2 := by
    have hcond : ∀ a : A, (∀ y ∈ L, polar q a y = 0) ↔ a ∈ L := by
      intro a
      constructor
      · exact hL.2.2 a
      · intro ha y hy
        exact hL.2.1 a ha y hy
    have hinner : ∀ a : A,
        ∑ l : L, cexp (q a) * cexp (polar q a l.1) =
          cexp (q a) * (if (∀ y ∈ L, polar q a y = 0) then (Fintype.card L : ℂ) else 0) := by
      intro a
      rw [← Finset.mul_sum]
      congr 1
      exact sum_cexp_polar_sub hq.1 L a
    rw [Finset.sum_congr rfl (fun a _ => hinner a)]
    simp_rw [hcond]
    have hval : ∀ a : A, cexp (q a) * (if a ∈ L then (Fintype.card L : ℂ) else 0) =
        if a ∈ L then (Fintype.card L : ℂ) else 0 := by
      intro a
      by_cases ha : a ∈ L
      · simp [ha, hL.1 a ha]
      · simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => hval a)]
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun a : A => a ∈ L)).card = Fintype.card L := by
      rw [← Fintype.card_subtype]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  have hfull : (Fintype.card L : ℂ) * gaussSum q = (Fintype.card L : ℂ) ^ 2 := by
    rw [hmul, hlhs]
  have hcardC : (Fintype.card L : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcancel : gaussSum q = (Fintype.card L : ℂ) := by
    have h2 : (Fintype.card L : ℂ) * gaussSum q =
        (Fintype.card L : ℂ) * (Fintype.card L : ℂ) := by
      rw [hfull]; ring
    exact mul_left_cancel₀ hcardC h2
  exact hcancel

/-- A Lagrangian finite metric group is metabolic; its phase is zero. -/
theorem hasPhase_zero_of_lagrangian (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) [Fintype L] : HasPhase q 0 := by
  have hcard := card_eq_sq_of_lagrangian hq hL
  have hsqrt : (Real.sqrt (Fintype.card A) : ℂ) = (Fintype.card L : ℂ) := by
    rw [hcard]
    have hcast : ((Fintype.card L ^ 2 : ℕ) : ℝ) = ((Fintype.card L : ℝ)) ^ 2 := by
      push_cast
      ring
    rw [hcast, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  rw [HasPhase, ZMod.val_zero, pow_zero, tau, gaussSum_eq_card_of_lagrangian hq hL, hsqrt]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- **Proposition N, final clause**: all metabolic forms lie in `ker c`. -/
theorem hasPhase_zero_of_metabolic (hq : IsFiniteMetricGroup q) (hmet : Metabolic q) :
    HasPhase q 0 := by
  obtain ⟨L, hL⟩ := hmet
  exact hasPhase_zero_of_lagrangian hq hL

/-- The normalised Gauss sum of a Lagrangian form equals `1`. -/
theorem tau_eq_one_of_lagrangian (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) [Fintype L] : tau q = 1 := by
  have hcard := card_eq_sq_of_lagrangian hq hL
  have hsqrt : (Real.sqrt (Fintype.card A) : ℂ) = (Fintype.card L : ℂ) := by
    rw [hcard]
    have hcast : ((Fintype.card L ^ 2 : ℕ) : ℝ) = ((Fintype.card L : ℝ)) ^ 2 := by
      push_cast
      ring
    rw [hcast, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  rw [tau, gaussSum_eq_card_of_lagrangian hq hL, hsqrt]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- The normalised Gauss sum of a metabolic form equals `1`. -/
theorem tau_eq_one_of_metabolic (hq : IsFiniteMetricGroup q) (hmet : Metabolic q) :
    tau q = 1 := by
  obtain ⟨L, hL⟩ := hmet
  exact tau_eq_one_of_lagrangian hq hL

end Lagrangian

/-! ## The order-12 form `A₀ = (ℤ/2)² × ℤ/3` -/

/-- The cyclic form `O(p,k,u)` on `ℤ/p^k` with values in `ℚ/ℤ`: `x ↦ u x²/p^k`. -/
noncomputable def cyclicForm (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) : QZ :=
  (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ)

@[simp] lemma cyclicForm_zero (p k : ℕ) (u : ℤ) : cyclicForm p k u 0 = 0 := by
  unfold cyclicForm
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

/-- The `C_r(t)` quadratic form written directly on `ZMod (2^r)`. -/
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

namespace PropN

open scoped BigOperators

/-- Rational-to-`QZ` coercion. -/
noncomputable def ratQZ (q : ℚ) : QZ := ((q : ℝ) : QZ)

lemma ratQZ_zero : ratQZ 0 = 0 := by
  simp [ratQZ]

lemma ratQZ_add (a b : ℚ) : ratQZ (a + b) = ratQZ a + ratQZ b := by
  unfold ratQZ
  have h : ((a + b : ℚ) : ℝ) = (a : ℝ) + (b : ℝ) := by
    push_cast
    ring
  rw [h]
  simp [AddCircle.coe_add]

lemma ratQZ_neg (a : ℚ) : ratQZ (-a) = -ratQZ a := by
  unfold ratQZ
  have h : ((-a : ℚ) : ℝ) = -(a : ℝ) := by
    push_cast
    ring
  rw [h]
  simp

lemma ratQZ_sub (a b : ℚ) : ratQZ (a - b) = ratQZ a - ratQZ b := by
  rw [sub_eq_add_neg, ratQZ_add, ratQZ_neg, sub_eq_add_neg]

lemma ratQZ_eq_iff (a b : ℚ) : ratQZ a = ratQZ b ↔ ∃ m : ℤ, (m : ℚ) = a - b := by
  unfold ratQZ
  rw [QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    exact_mod_cast hm
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    exact_mod_cast hm

lemma ratQZ_eq_of_den_eq_one {a b : ℚ} (h : (a - b).den = 1) : ratQZ a = ratQZ b := by
  rw [ratQZ_eq_iff]
  exact ⟨(a - b).num, Rat.coe_int_num_of_den_eq_one h⟩

lemma ratQZ_eq_zero_iff (a : ℚ) : ratQZ a = 0 ↔ a.den = 1 := by
  constructor
  · intro h
    have h' : ratQZ a = ratQZ 0 := by simpa [ratQZ] using h
    obtain ⟨m, hm⟩ := (ratQZ_eq_iff a 0).mp h'
    have hma : a = (m : ℚ) := by linarith
    rw [hma]
    exact Rat.den_intCast m
  · intro h
    have h' : ratQZ a = ratQZ 0 := by
      apply ratQZ_eq_of_den_eq_one
      simpa using h
    simpa [ratQZ] using h'

lemma cexp_ratQZ (q : ℚ) :
    cexp (ratQZ q) = Complex.exp ((2 * Real.pi * (q : ℝ) : ℂ) * Complex.I) := by
  unfold cexp ratQZ
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

lemma exp_four_pi_div_three_mul_I :
    Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
      = (-1/2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hsplit : (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
      = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_mul_I, Complex.exp_pi_mul_I]
  have hcos : Complex.cos (((Real.pi / 3 : ℝ) : ℂ)) = (1/2 : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have hsin : Complex.sin (((Real.pi / 3 : ℝ) : ℂ)) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

lemma cexp_ratQZ_one_four : cexp (ratQZ (1/4)) = Complex.I := by
  rw [cexp_ratQZ]
  have h : ((2 * Real.pi * ((1/4 : ℚ) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma cexp_ratQZ_two_thirds :
    cexp (ratQZ (2/3)) = (-1/2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [cexp_ratQZ]
  have h : ((2 * Real.pi * ((2/3 : ℚ) : ℝ) : ℂ) * Complex.I)
      = (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, exp_four_pi_div_three_mul_I]

/-- The cyclic factor `x ↦ x²/4` on `ℤ/2`. -/
noncomputable def q1 : ZMod 2 → QZ := Cform 1 1

/-- The cyclic factor `z ↦ 2z²/3` on `ℤ/3`. -/
noncomputable def q3 : ZMod 3 → QZ := cyclicForm 3 1 2

lemma q1_apply (x : ZMod 2) : q1 x = ratQZ (((x.val : ℚ) ^ 2) / 4) := by
  unfold q1 ratQZ Cform
  apply congrArg (fun r : ℝ => (r : QZ))
  have h : (((1 * ((x.val : ℤ) ^ 2) : ℤ) : ℝ) / ((2 : ℝ) ^ (1 + 1)))
      = ((((x.val : ℚ) ^ 2 / 4) : ℚ) : ℝ) := by
    push_cast
    norm_num
  exact h

lemma q3_apply (z : ZMod 3) : q3 z = ratQZ (2 * ((z.val : ℚ) ^ 2) / 3) := by
  unfold q3 ratQZ cyclicForm
  apply congrArg (fun r : ℝ => (r : QZ))
  have h : (((2 * ((z.val : ℤ) ^ 2) : ℤ) : ℝ) / ((3 : ℝ) ^ 1))
      = (((2 * ((z.val : ℚ) ^ 2) / 3 : ℚ) : ℝ)) := by
    push_cast
    ring
  exact h

lemma isQuadraticForm_q1 : IsQuadraticForm q1 :=
  isQuadraticForm_C_block 1 (by norm_num) 1

lemma isQuadraticForm_q3 : IsQuadraticForm q3 :=
  isQuadraticForm_cyclicForm 3 1 (by norm_num) 2

lemma isNonDegenerate_q1 : IsNonDegenerate q1 := by
  intro x hx
  have h1 := hx 1
  change polar (Cform 1 1) x 1 = 0 at h1
  rw [polar_C_block 1 (by norm_num) 1 x 1] at h1
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 1
  rw [← h0] at h1
  have hmod : (((1 * (x.val : ℤ) * 1 : ℤ) : ZMod (2 ^ 1))) = ((0 : ℤ) : ZMod (2 ^ 1)) :=
    (QZ.coe_div_two_pow_eq_iff (K := 1)).mp h1
  have hmod' : ((x.val : ℕ) : ZMod 2) = 0 := by
    simpa using hmod
  rw [ZMod.natCast_zmod_val] at hmod'
  exact hmod'

lemma isNonDegenerate_q3 : IsNonDegenerate q3 := by
  have h := isNonDegenerate_cyclicForm 3 1 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  exact h

/-- `A₀ = (ℤ/2)² × ℤ/3`. -/
abbrev A0 := (ZMod 2 × ZMod 2) × ZMod 3

/-- The order-12 form `q = (x²+y²)/4 + 2z²/3`. -/
noncomputable def qA0 : A0 → QZ := fun p =>
  ratQZ (((p.1.1.val : ℚ) ^ 2) / 4 + ((p.1.2.val : ℚ) ^ 2) / 4
    + 2 * ((p.2.val : ℚ) ^ 2) / 3)

/-! ### Orthogonal sums -/

/-- Orthogonal sum of two quadratic forms. -/
def orth {A B : Type*} (q₁ : A → QZ) (q₂ : B → QZ) : A × B → QZ :=
  fun p => q₁ p.1 + q₂ p.2

lemma polar_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q₁ : A → QZ) (q₂ : B → QZ) (x z : A × B) :
    polar (orth q₁ q₂) x z = polar q₁ x.1 z.1 + polar q₂ x.2 z.2 := by
  simp only [polar, orth, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsQuadraticForm q₁) (h₂ : IsQuadraticForm q₂) :
    IsQuadraticForm (orth q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [orth, h₁.map_zero, h₂.map_zero]
  · intro p
    simp [orth, h₁.map_neg, h₂.map_neg]
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_left, h₂.polar_add_left]
    abel
  · intro x y z
    simp only [polar_orth, Prod.fst_add, Prod.snd_add]
    rw [h₁.polar_add_right, h₂.polar_add_right]
    abel

lemma isNonDegenerate_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q₁ : A → QZ} {q₂ : B → QZ}
    (hq₁ : IsQuadraticForm q₁) (hq₂ : IsQuadraticForm q₂)
    (hnd₁ : IsNonDegenerate q₁) (hnd₂ : IsNonDegenerate q₂) :
    IsNonDegenerate (orth q₁ q₂) := by
  intro x hx
  have hx1 : x.1 = 0 := by
    apply hnd₁ x.1
    intro y
    have h := hx (y, 0)
    rw [polar_orth] at h
    simpa [hq₂.polar_zero_right x.2] using h
  have hx2 : x.2 = 0 := by
    apply hnd₂ x.2
    intro y
    have h := hx (0, y)
    rw [polar_orth] at h
    simpa [hq₁.polar_zero_right x.1] using h
  exact Prod.ext hx1 hx2

lemma gaussSum_orth {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [Fintype B] (q₁ : A → QZ) (q₂ : B → QZ) :
    gaussSum (orth q₁ q₂) = gaussSum q₁ * gaussSum q₂ := by
  simp only [gaussSum, orth, cexp_add, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma qA0_eq_orth : qA0 = orth (orth q1 q1) q3 := by
  funext p
  simp only [qA0, orth]
  have h1 := q1_apply p.1.1
  have h2 := q1_apply p.1.2
  have h3 := q3_apply p.2
  rw [h1, h2, h3]
  rw [← ratQZ_add, ← ratQZ_add]

lemma isFiniteMetricGroup_qA0 : IsFiniteMetricGroup qA0 := by
  rw [qA0_eq_orth]
  exact ⟨isQuadraticForm_orth (isQuadraticForm_orth isQuadraticForm_q1 isQuadraticForm_q1)
      isQuadraticForm_q3,
    isNonDegenerate_orth (isQuadraticForm_orth isQuadraticForm_q1 isQuadraticForm_q1)
      isQuadraticForm_q3
      (isNonDegenerate_orth isQuadraticForm_q1 isQuadraticForm_q1
        isNonDegenerate_q1 isNonDegenerate_q1) isNonDegenerate_q3⟩

lemma card_A0 : Fintype.card A0 = 12 := by
  simp [A0, ZMod.card]

lemma gaussSum_q1 : gaussSum q1 = 1 + Complex.I := by
  unfold gaussSum
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : q1 0 = 0 := by
    rw [q1_apply]
    change ratQZ ((((0 : ZMod 2).val : ℚ) ^ 2) / 4) = 0
    have hv : ((0 : ZMod 2).val : ℚ) = 0 := by
      norm_num [ZMod.cast]
    rw [hv]
    simp [ratQZ]
  have h1 : q1 1 = ratQZ (1/4) := by
    rw [q1_apply]
    have hv : ((1 : ZMod 2).val : ℚ) = 1 := by
      change (((1 : Fin 2).val : ℕ) : ℚ) = 1
      norm_num
    rw [hv]
    norm_num
  rw [h0, h1, cexp_zero, cexp_ratQZ_one_four]

lemma gaussSum_q3 : gaussSum q3 = 0 - (Real.sqrt 3 : ℂ) * Complex.I := by
  unfold gaussSum
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : q3 0 = 0 := by
    rw [q3_apply]
    change ratQZ (2 * (((0 : ZMod 3).val : ℚ) ^ 2) / 3) = 0
    have hv : ((0 : ZMod 3).val : ℚ) = 0 := by
      norm_num [ZMod.cast]
    rw [hv]
    simp [ratQZ]
  have h1 : q3 1 = ratQZ (2/3) := by
    rw [q3_apply]
    have hv : ((1 : ZMod 3).val : ℚ) = 1 := by
      change (((1 : Fin 3).val : ℕ) : ℚ) = 1
      norm_num
    rw [hv]
    norm_num
  have h2 : q3 2 = ratQZ (2/3) := by
    rw [q3_apply]
    apply ratQZ_eq_of_den_eq_one
    have hv : ((2 : ZMod 3).val : ℚ) = 2 := by
      change (((2 : Fin 3).val : ℕ) : ℚ) = 2
      norm_num
    rw [hv]
    norm_num
  rw [h0, h1, h2, cexp_zero, cexp_ratQZ_two_thirds]
  have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ring_nf

lemma gaussSum_qA0 : gaussSum qA0 = 2 * (Real.sqrt 3 : ℂ) := by
  rw [qA0_eq_orth, gaussSum_orth, gaussSum_orth, gaussSum_q1, gaussSum_q3]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h1 : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
    calc (1 + Complex.I) * (1 + Complex.I) = 1 + 2 * Complex.I + Complex.I * Complex.I := by ring
      _ = 2 * Complex.I := by rw [hI]; ring
  rw [h1]
  calc (2 * Complex.I) * (0 - (Real.sqrt 3 : ℂ) * Complex.I)
      = -(2 * (Real.sqrt 3 : ℂ)) * (Complex.I * Complex.I) := by ring
    _ = 2 * (Real.sqrt 3 : ℂ) := by rw [hI]; ring

lemma tau_qA0 : tau qA0 = 1 := by
  rw [tau, gaussSum_qA0]
  have hsqrt12 : (Real.sqrt (12 : ℝ) : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num), h4]
    rw [h]
    push_cast
    ring
  have hcardR : ((Fintype.card A0 : ℕ) : ℝ) = (12 : ℝ) := by
    rw [card_A0]
    norm_num
  have hden : (Real.sqrt (Fintype.card A0) : ℂ) = 2 * (Real.sqrt 3 : ℂ) := by
    rw [hcardR]
    exact hsqrt12
  rw [hden]
  have h3 : (2 * (Real.sqrt 3 : ℂ)) ≠ 0 := by
    have : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (by norm_num) (by exact_mod_cast this)
  exact div_self h3

lemma hasPhase_qA0 : HasPhase qA0 0 := by
  rw [HasPhase, ZMod.val_zero, pow_zero]
  exact tau_qA0

lemma not_metabolic_qA0 : ¬ Metabolic qA0 := by
  intro hmet
  obtain ⟨L, hL⟩ := hmet
  have hcard := card_eq_sq_of_lagrangian isFiniteMetricGroup_qA0 hL
  rw [card_A0] at hcard
  set k := Fintype.card L with hk
  have hk2 : k ^ 2 = 12 := hcard.symm
  have hk3 : k ≤ 3 := by
    by_contra h
    push_neg at h
    have : 4 ≤ k := h
    nlinarith
  interval_cases k <;> norm_num at hk2

/-- **Proposition N, non-injectivity clause**: `c` kills a non-metabolic class. -/
theorem exists_nonmetabolic_phase_zero :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (q : A → QZ),
      IsFiniteMetricGroup q ∧ ¬ Metabolic q ∧ HasPhase q 0 :=
  ⟨A0, inferInstance, inferInstance, qA0, isFiniteMetricGroup_qA0, not_metabolic_qA0, hasPhase_qA0⟩

end PropN

end PaperA

#print axioms PaperA.card_eq_sq_of_lagrangian
#print axioms PaperA.gaussSum_eq_card_of_lagrangian
#print axioms PaperA.hasPhase_zero_of_lagrangian
#print axioms PaperA.hasPhase_zero_of_metabolic
#print axioms PaperA.tau_eq_one_of_metabolic
#print axioms PaperA.PropN.isFiniteMetricGroup_qA0
#print axioms PaperA.PropN.card_A0
#print axioms PaperA.PropN.gaussSum_qA0
#print axioms PaperA.PropN.tau_qA0
#print axioms PaperA.PropN.hasPhase_qA0
#print axioms PaperA.PropN.not_metabolic_qA0
#print axioms PaperA.PropN.exists_nonmetabolic_phase_zero
