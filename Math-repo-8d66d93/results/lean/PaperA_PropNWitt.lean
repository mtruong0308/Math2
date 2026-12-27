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

Appended part (`PaperA_PropNWitt`): the remaining clauses of Proposition N —
the Witt class of `A₀` has order `4` in the Witt group of finite metric groups
(`wittEquiv_A0pow_four`, `not_wittEquiv_A0pow_zero`, `wittEquiv_A0pow_iff`),
the Witt group has more than `8` elements (`nine_witt_classes`), and `τ`/`c`
is not injective (`phase_not_injective_on_witt`).  The positive definite
realisation `A₁² ⊕ E₆` of rank 8 is already in `PaperA_Core.lean`
(`exists_positive_definite_gram_realizing_A0`); here we prove directly that
`A₀^{⊕4}` is metabolic by exhibiting explicit Lagrangians in `C₁(1)^{⊕8}`
(the extended Hamming code) and in `O(3,1,2)^{⊕4}`.  The separation invariant
is the 3-primary normalised Gauss sum `τ₃` (`tau3`).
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

/-! ## Appended part: the remaining clauses of Proposition N -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PaperA

open PropN

/-! ## `nsmul` compatibilities of the polar form -/

section NsmulPolar
variable {A : Type*} [AddCommGroup A] {q : A → QZ}

lemma IsQuadraticForm.polar_nsmul_left (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  induction n with
  | zero =>
      simp only [zero_nsmul]
      exact h.polar_zero_left y
  | succ n ih =>
      rw [succ_nsmul, h.polar_add_left, ih, succ_nsmul]

lemma IsQuadraticForm.polar_nsmul_right (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  induction n with
  | zero =>
      simp only [zero_nsmul]
      exact h.polar_zero_right x
  | succ n ih =>
      rw [succ_nsmul, h.polar_add_right, ih, succ_nsmul]

end NsmulPolar

/-! ## Primary components and CRT splittings -/

section Primary
variable {A : Type*} [AddCommGroup A] [Fintype A]

lemma eq_zero_of_coprime_nsmul_eq_zero {G : Type*} [AddCommGroup G] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : G} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have h1 : addOrderOf x ∣ a := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  have h2 : addOrderOf x ∣ b := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb
  have hd : addOrderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h1 h2
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hd
  simpa using h3

lemma polar_primaryComponent_eq_zero {q : A → QZ} (hq : IsQuadraticForm q)
    {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    {x y : A} (hx : x ∈ AddCommGroup.primaryComponent A p)
    (hy : y ∈ AddCommGroup.primaryComponent A p') : polar q x y = 0 := by
  rw [AddCommGroup.mem_primaryComponent] at hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hpx : p ^ k • polar q x y = 0 := by
    rw [← hq.polar_nsmul_left, hk, hq.polar_zero_left]
  have hpy : p' ^ l • polar q x y = 0 := by
    rw [← hq.polar_nsmul_right, hl, hq.polar_zero_right]
  have h1 : addOrderOf (polar q x y) ∣ p ^ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
  have h2 : addOrderOf (polar q x y) ∣ p' ^ l := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpy
  have hcop : Nat.Coprime (p ^ k) (p' ^ l) := Nat.coprime_pow_primes k l hp hp' hne
  have hdvd : addOrderOf (polar q x y) ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop.gcd_eq_one] at h
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := polar q x y) (n := 1)).mp hdvd
  simpa using h3

/-- The subgroup of elements killed by `m`. -/
def kerSmul (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x | m • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show m • (x + y) = 0
    rw [smul_add, show m • x = 0 from hx, show m • y = 0 from hy, add_zero]
  neg_mem' := by
    intro x hx
    show m • (-x) = 0
    rw [smul_neg, show m • x = 0 from hx, neg_zero]

@[simp] lemma mem_kerSmul {A : Type*} [AddCommGroup A] {m : ℕ} {x : A} :
    x ∈ kerSmul A m ↔ m • x = 0 := Iff.rfl

lemma exists_crt_idem {p k m : ℕ} (hcop : Nat.Coprime (p ^ k) m) :
    ∃ e : ℕ, e ≡ 1 [MOD p ^ k] ∧ e ≡ 0 [MOD m] := by
  obtain ⟨e, he⟩ := Nat.chineseRemainder hcop 1 0
  exact ⟨e, he.1, he.2⟩

theorem sup_primaryComponent_kerSmul {p k m : ℕ} (hcop : Nat.Coprime (p ^ k) m)
    (hN : p ^ k * m = Fintype.card A) :
    AddCommGroup.primaryComponent A p ⊔ kerSmul A m = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  obtain ⟨e, he1, he0⟩ := exists_crt_idem hcop
  have h1 : (p ^ k : ℤ) ∣ (1 : ℤ) - (e : ℤ) := Nat.modEq_iff_dvd.mp he1
  have h0 : (m : ℤ) ∣ (0 : ℤ) - (e : ℤ) := Nat.modEq_iff_dvd.mp he0
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h0
  have heA : (e : ℤ) = 1 - a * (p ^ k : ℤ) := by linarith
  have heB : (e : ℤ) = -b * (m : ℤ) := by linarith
  have hNcast : ((Fintype.card A : ℕ) : ℤ) = (p ^ k : ℤ) * (m : ℤ) := by
    rw [← hN]; push_cast; ring
  have hx : x = (e : ℤ) • x + (x - (e : ℤ) • x) := by abel
  rw [hx]
  refine AddSubgroup.mem_sup.mpr ⟨(e : ℤ) • x, ?_, x - (e : ℤ) • x, ?_, rfl⟩
  · rw [AddCommGroup.mem_primaryComponent]
    refine ⟨k, ?_⟩
    have hcard : ((Fintype.card A : ℕ) : ℤ) • x = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    have hcoef : ((p ^ k : ℕ) : ℤ) * (e : ℤ) = (-b) * ((Fintype.card A : ℕ) : ℤ) := by
      rw [heB, hNcast]; push_cast; ring
    rw [← natCast_zsmul, ← mul_zsmul x ((p ^ k : ℕ) : ℤ) (e : ℤ), hcoef,
      mul_zsmul x (-b) ((Fintype.card A : ℕ) : ℤ), hcard, zsmul_zero]
  · show m • (x - (e : ℤ) • x) = 0
    have hcard : ((Fintype.card A : ℕ) : ℤ) • x = 0 := by
      rw [natCast_zsmul, card_nsmul_eq_zero]
    have hsub : x - (e : ℤ) • x = ((1 : ℤ) - (e : ℤ)) • x := by
      rw [sub_smul, one_zsmul]
    rw [hsub, ← natCast_zsmul, ← mul_zsmul x ((m : ℕ) : ℤ) ((1 : ℤ) - (e : ℤ))]
    have hcoef : ((m : ℕ) : ℤ) * ((1 : ℤ) - (e : ℤ)) = a * ((Fintype.card A : ℕ) : ℤ) := by
      rw [heA, hNcast]; push_cast; ring
    rw [hcoef, mul_zsmul x a ((Fintype.card A : ℕ) : ℤ), hcard, zsmul_zero]

theorem disjoint_primaryComponent_kerSmul {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hcop : Nat.Coprime (p ^ k) m) :
    Disjoint (AddCommGroup.primaryComponent A p) (kerSmul A m) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rw [AddSubgroup.mem_inf] at hx
  obtain ⟨hxp, hxm⟩ := hx
  rw [AddCommGroup.mem_primaryComponent] at hxp
  obtain ⟨j, hj⟩ := hxp
  have hxm' : m • x = 0 := hxm
  have h1 : addOrderOf x ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj
  have h2 : addOrderOf x ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hxm'
  have hpm : Nat.Coprime p m := (Nat.coprime_pow_left_iff hk p m).mp hcop
  have hcop' : Nat.Coprime (p ^ j) m := hpm.pow_left j
  have hdvd : addOrderOf x ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop'.gcd_eq_one] at h
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hdvd
  rw [AddSubgroup.mem_bot]
  simpa using h3

theorem polar_eq_zero_of_primaryComponent_kerSmul {q : A → QZ} (hq : IsQuadraticForm q)
    {p k m : ℕ} (hk : 0 < k) (hcop : Nat.Coprime (p ^ k) m)
    {x y : A} (hx : x ∈ AddCommGroup.primaryComponent A p) (hy : m • y = 0) :
    polar q x y = 0 := by
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨j, hj⟩ := hx
  have hpx : p ^ j • polar q x y = 0 := by
    rw [← hq.polar_nsmul_left, hj, hq.polar_zero_left]
  have hpy : m • polar q x y = 0 := by
    rw [← hq.polar_nsmul_right, hy, hq.polar_zero_right]
  have h1 : addOrderOf (polar q x y) ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
  have h2 : addOrderOf (polar q x y) ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpy
  have hpm : Nat.Coprime p m := (Nat.coprime_pow_left_iff hk p m).mp hcop
  have hcop' : Nat.Coprime (p ^ j) m := hpm.pow_left j
  have hdvd : addOrderOf (polar q x y) ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop'.gcd_eq_one] at h
  have h3 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := polar q x y) (n := 1)).mp hdvd
  simpa using h3

lemma isQuadraticForm_primaryComponent {q : A → QZ} (hq : IsQuadraticForm q) (p : ℕ) :
    IsQuadraticForm (fun x : AddCommGroup.primaryComponent A p => q x.1) :=
  ⟨hq.map_zero, fun x => hq.map_neg x.1,
    fun x y z => hq.polar_add_left x.1 y.1 z.1,
    fun x y z => hq.polar_add_right x.1 y.1 z.1⟩

lemma isFiniteMetricGroup_primaryComponent {q : A → QZ} (hq : IsFiniteMetricGroup q) (p : ℕ)
    (hp : p.Prime) :
    IsFiniteMetricGroup (fun x : AddCommGroup.primaryComponent A p => q x.1) := by
  classical
  refine ⟨isQuadraticForm_primaryComponent hq.1 p, ?_⟩
  set N : ℕ := Fintype.card A with hNdef
  by_cases hpdvd : p ∣ N
  · set k : ℕ := N.factorization p
    set m : ℕ := N / p ^ k
    have hN0 : N ≠ 0 := Fintype.card_ne_zero
    have hpk_mul : p ^ k * m = N := by
      rw [show k = N.factorization p from rfl, show m = N / p ^ k from rfl]
      exact Nat.ordProj_mul_ordCompl_eq_self N p
    have hcop_pm : Nat.Coprime p m := by
      rw [show m = N / p ^ k from rfl, show k = N.factorization p from rfl]
      exact Nat.coprime_ordCompl hp hN0
    have hcop : Nat.Coprime (p ^ k) m := hcop_pm.pow_left k
    have hk : 0 < k := by
      rw [show k = N.factorization p from rfl]
      exact hp.factorization_pos_of_dvd hN0 hpdvd
    have hcardHK : p ^ k * m = Fintype.card A := by
      rw [← hNdef]; exact hpk_mul
    let H : AddSubgroup A := AddCommGroup.primaryComponent A p
    let K : AddSubgroup A := kerSmul A m
    have hsup : H ⊔ K = ⊤ := sup_primaryComponent_kerSmul hcop hcardHK
    have horth : ∀ x ∈ H, ∀ y ∈ K, polar q x y = 0 := by
      intro x hx y hy
      exact polar_eq_zero_of_primaryComponent_kerSmul hq.1 hk hcop hx (mem_kerSmul.mp hy)
    intro x hx
    have hx0 : x.1 = 0 := by
      apply hq.2 x.1
      intro z
      have hz : z ∈ H ⊔ K := by rw [hsup]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hz
      have h1 : polar q x.1 a = 0 := hx ⟨a, ha⟩
      have h2 : polar q x.1 b = 0 := horth x.1 x.2 b hb
      rw [hq.1.polar_add_right, h1, h2, add_zero]
    exact Subtype.ext hx0
  · have hHbot : AddCommGroup.primaryComponent A p = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      intro x hx
      rw [AddCommGroup.mem_primaryComponent] at hx
      obtain ⟨j, hj⟩ := hx
      have h1 : addOrderOf x ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj
      have h2 : addOrderOf x ∣ N := by rw [hNdef]; exact addOrderOf_dvd_card
      have hcop : Nat.Coprime (p ^ j) N :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpdvd).pow_left j
      have hd : addOrderOf x ∣ 1 := by
        have h := Nat.dvd_gcd h1 h2
        rwa [hcop.gcd_eq_one] at h
      have hx0 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hd
      simpa using hx0
    intro x _hx
    exact Subtype.ext (AddSubgroup.mem_bot.mp (by rw [← hHbot]; exact x.2))

end Primary

/-! ## Isometries and multiplicativity of the normalised Gauss sum -/

section Isometric
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Isometry of quadratic forms (an additive equivalence preserving the form). -/
def Isometric (q : A → QZ) (r : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, r (e x) = q x

lemma Isometric.refl (q : A → QZ) : Isometric q q :=
  ⟨AddEquiv.refl A, fun x => rfl⟩

lemma Isometric.symm {q : A → QZ} {r : B → QZ} (h : Isometric q r) : Isometric r q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  have := he (e.symm y)
  simpa using this.symm

lemma Isometric.trans {q : A → QZ} {r : B → QZ} {s : C → QZ}
    (h1 : Isometric q r) (h2 : Isometric r s) : Isometric q s := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  refine ⟨e.trans f, fun x => ?_⟩
  rw [AddEquiv.trans_apply, hf, he]

lemma polar_isometric {q : A → QZ} {r : B → QZ} (e : A ≃+ B)
    (h : ∀ x, r (e x) = q x) (x y : A) :
    polar r (e x) (e y) = polar q x y := by
  rw [polar, polar, ← e.map_add x y, h, h, h]

lemma isFiniteMetricGroup_of_isometric {q : A → QZ} {r : B → QZ} (h : Isometric q r)
    (hq : IsFiniteMetricGroup q) : IsFiniteMetricGroup r := by
  obtain ⟨e, he⟩ := h
  have hr : ∀ x, r x = q (e.symm x) := by
    intro x
    have := he (e.symm x)
    simpa using this
  have hpol : ∀ x y : B, polar r x y = polar q (e.symm x) (e.symm y) := by
    intro x y
    simp only [polar, hr, map_add]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hr, map_zero e.symm, hq.1.map_zero]
  · intro x
    rw [hr, hr]
    have h1 : e.symm (-x) = -(e.symm x) := map_neg e.symm x
    rw [h1, hq.1.map_neg]
  · intro x y z
    rw [hpol, hpol, hpol]
    have h1 : e.symm (x + y) = e.symm x + e.symm y := map_add e.symm x y
    rw [h1]
    exact hq.1.polar_add_left _ _ _
  · intro x y z
    rw [hpol, hpol, hpol]
    have h1 : e.symm (y + z) = e.symm y + e.symm z := map_add e.symm y z
    rw [h1]
    exact hq.1.polar_add_right _ _ _
  · intro x hx
    have h0 : e.symm x = 0 := hq.2 (e.symm x) (fun y => by
      have h := hx (e y)
      rw [hpol] at h
      simpa using h)
    exact e.symm.injective (by simpa using h0)

lemma tau_congr [Fintype A] [Fintype B] {q : A → QZ} {r : B → QZ}
    (e : A ≃+ B) (h : ∀ x, r (e x) = q x) :
    tau r = tau q := by
  unfold tau gaussSum
  have hsum : (∑ b : B, cexp (r b)) = ∑ a : A, cexp (q a) := by
    rw [← Equiv.sum_comp e.toEquiv (fun b => cexp (r b))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    change cexp (r (e a)) = cexp (q a)
    rw [h a]
  have hcard : Fintype.card B = Fintype.card A := Fintype.card_congr e.symm.toEquiv
  rw [hsum, hcard]

end Isometric

/-! ## Orthogonal sums of forms, multiplicativity of `tau`, and `sumForm` -/

section SumForm
variable {B : Type*} [AddCommGroup B]

lemma tau_orth {A : Type*} [AddCommGroup A] [Fintype A]
    (q : A → QZ) {C : Type*} [AddCommGroup C] [Fintype C] (r : C → QZ) :
    tau (orth q r) = tau q * tau r := by
  unfold tau
  rw [PropN.gaussSum_orth (q₁ := q) (q₂ := r)]
  have hcard : Fintype.card (A × C) = Fintype.card A * Fintype.card C := Fintype.card_prod A C
  rw [hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hC : (0 : ℝ) < (Fintype.card C : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hAne : ((Real.sqrt (Fintype.card A) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hA).ne'
  have hCne : ((Real.sqrt (Fintype.card C) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hC).ne'
  have hcast : (((Real.sqrt (Fintype.card A) * Real.sqrt (Fintype.card C) : ℝ)) : ℂ) =
      ((Real.sqrt (Fintype.card A) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card C) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast]
  field_simp

lemma tau_eq_one_of_subsingleton {A : Type*} [AddCommGroup A] [Fintype A] {q : A → QZ}
    (hq : IsQuadraticForm q) [Subsingleton A] : tau q = 1 := by
  have hcard : Fintype.card A = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨0, fun x => Subsingleton.elim x 0⟩
  have hsum : ∑ a : A, cexp (q a) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hq.map_zero]
    · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
    · intro h; exact absurd (Finset.mem_univ 0) h
  unfold tau gaussSum
  rw [hsum, hcard]
  norm_num

/-- The orthogonal sum of a finite family of forms, indexed by `ι`. -/
def sumForm {ι : Type*} [Fintype ι] (q : B → QZ) : (ι → B) → QZ :=
  fun x => ∑ i, q (x i)

lemma polar_sumForm {ι : Type*} [Fintype ι] {q : B → QZ} (hq : IsQuadraticForm q)
    (x y : ι → B) :
    polar (sumForm q) x y = ∑ i, polar q (x i) (y i) := by
  unfold polar sumForm
  simp only [Pi.add_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

lemma isQuadraticForm_sumForm {ι : Type*} [Fintype ι] {q : B → QZ}
    (hq : IsQuadraticForm q) : IsQuadraticForm (sumForm (ι := ι) q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sumForm
    simp [hq.map_zero]
  · intro x
    unfold sumForm
    exact Finset.sum_congr rfl (fun i _ => hq.map_neg (x i))
  · intro x y z
    rw [polar_sumForm hq, polar_sumForm hq, polar_sumForm hq]
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hq.polar_add_left (x i) (y i) (z i))
  · intro x y z
    rw [polar_sumForm hq, polar_sumForm hq, polar_sumForm hq]
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hq.polar_add_right (x i) (y i) (z i))

lemma isNonDegenerate_sumForm {ι : Type*} [Fintype ι] {q : B → QZ}
    (hq : IsFiniteMetricGroup q) : IsNonDegenerate (sumForm (ι := ι) q) := by
  classical
  intro x hx
  funext i
  apply hq.2 (x i)
  intro b
  have h1 := hx (Pi.single i b)
  rw [polar_sumForm hq.1, Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, hq.1.polar_zero_right]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma isFiniteMetricGroup_sumForm {ι : Type*} [Fintype ι] {q : B → QZ}
    (hq : IsFiniteMetricGroup q) : IsFiniteMetricGroup (sumForm (ι := ι) q) :=
  ⟨isQuadraticForm_sumForm hq.1, isNonDegenerate_sumForm hq⟩

lemma real_sqrt_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = (Real.sqrt a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih, pow_succ]

lemma gaussSum_sumForm {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] (q : B → QZ) :
    gaussSum (sumForm (ι := ι) q) = (gaussSum q) ^ Fintype.card ι := by
  classical
  unfold gaussSum sumForm
  have hcexp_sum : ∀ (s : Finset ι) (f : ι → QZ),
      cexp (∑ i ∈ s, f i) = ∏ i ∈ s, cexp (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, cexp_add, ih]
  have h1 : ∀ x : ι → B, cexp (∑ i, q (x i)) = ∏ i, cexp (q (x i)) := by
    intro x; rw [hcexp_sum]
  simp_rw [h1]
  have h2 : ∑ x : ι → B, ∏ i, cexp (q (x i)) = ∏ i : ι, ∑ a : B, cexp (q a) := by
    rw [← Fintype.prod_sum (f := fun (_ : ι) (a : B) => cexp (q a))]
  rw [h2]
  simp [Finset.prod_const]

lemma tau_sumForm {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype B] (q : B → QZ) :
    tau (sumForm (ι := ι) q) = (tau q) ^ Fintype.card ι := by
  unfold tau
  rw [gaussSum_sumForm]
  have hcardR : ((Fintype.card (ι → B) : ℕ) : ℝ) =
      (Fintype.card B : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun]
    push_cast
    ring
  rw [hcardR]
  have hsqrt : Real.sqrt ((Fintype.card B : ℝ) ^ Fintype.card ι) =
      (Real.sqrt (Fintype.card B : ℝ)) ^ Fintype.card ι :=
    real_sqrt_pow (Fintype.card B : ℝ) (Nat.cast_nonneg _) _
  rw [hsqrt]
  simp only [Complex.ofReal_pow]
  rw [div_pow]

end SumForm

/-! ## The families `C₁(1)^{⊕k}`, `O(3,1,2)^{⊕k}`, `A₀^{⊕k}` and their `tau`-values -/

section Powers
variable {B : Type*} [AddCommGroup B]

lemma isFiniteMetricGroup_q1 : IsFiniteMetricGroup q1 :=
  ⟨isQuadraticForm_q1, isNonDegenerate_q1⟩

lemma isFiniteMetricGroup_q3 : IsFiniteMetricGroup q3 :=
  ⟨isQuadraticForm_q3, isNonDegenerate_q3⟩

def C1pow (k : ℕ) : (Fin k → ZMod 2) → QZ := sumForm (ι := Fin k) q1

def q3pow (k : ℕ) : (Fin k → ZMod 3) → QZ := sumForm (ι := Fin k) q3

def A0pow (k : ℕ) : (Fin k → A0) → QZ := sumForm (ι := Fin k) qA0

lemma isFiniteMetricGroup_C1pow (k : ℕ) : IsFiniteMetricGroup (C1pow k) :=
  isFiniteMetricGroup_sumForm isFiniteMetricGroup_q1

lemma isFiniteMetricGroup_q3pow (k : ℕ) : IsFiniteMetricGroup (q3pow k) :=
  isFiniteMetricGroup_sumForm isFiniteMetricGroup_q3

lemma isFiniteMetricGroup_A0pow (k : ℕ) : IsFiniteMetricGroup (A0pow k) :=
  isFiniteMetricGroup_sumForm isFiniteMetricGroup_qA0

lemma gaussSum_C1pow (k : ℕ) : gaussSum (C1pow k) = (1 + Complex.I) ^ k := by
  unfold C1pow
  rw [gaussSum_sumForm (ι := Fin k) (q := q1), Fintype.card_fin, gaussSum_q1]

lemma gaussSum_q3pow (k : ℕ) :
    gaussSum (q3pow k) = (0 - (Real.sqrt 3 : ℂ) * Complex.I) ^ k := by
  unfold q3pow
  rw [gaussSum_sumForm (ι := Fin k) (q := q3), Fintype.card_fin, gaussSum_q3]

/-- `α = (1+i)/√2 = ζ₈`. -/
def alpha : ℂ := (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)

lemma alpha_ne_zero : alpha ≠ 0 := by
  unfold alpha
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast hpos.ne'
  refine div_ne_zero ?_ hden
  intro h
  have := congrArg Complex.im h
  simp at this

lemma alpha_sq : alpha ^ 2 = Complex.I := by
  unfold alpha
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast hpos.ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  rw [div_pow, hsq, hnum]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  field_simp

lemma tau_C1pow (k : ℕ) : tau (C1pow k) = alpha ^ k := by
  unfold C1pow
  rw [tau_sumForm (ι := Fin k) (q := q1), Fintype.card_fin]
  congr 1
  unfold tau
  rw [gaussSum_q1]
  have hc : Fintype.card (ZMod 2) = 2 := by simp [ZMod.card]
  rw [hc]
  simp [alpha]

lemma tau_q3pow (k : ℕ) : tau (q3pow k) = (-Complex.I) ^ k := by
  unfold q3pow
  rw [tau_sumForm (ι := Fin k) (q := q3), Fintype.card_fin]
  congr 1
  unfold tau
  rw [gaussSum_q3]
  have hc : Fintype.card (ZMod 3) = 3 := by simp [ZMod.card]
  rw [hc]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast hpos.ne'
  field_simp
  ring

lemma I_pow_inj {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (h : Complex.I ^ a = Complex.I ^ b) : a = b := by
  interval_cases a <;> interval_cases b <;>
    simp_all [pow_succ, Complex.I_sq, Complex.ext_iff]
  all_goals norm_num [Complex.ext_iff] at *

lemma alpha_pow_inj {k l : ℕ} (hk : k < 8) (hl : l < 8)
    (h : alpha ^ k = alpha ^ l) : k = l := by
  have hsq : Complex.I ^ k = Complex.I ^ l := by
    have h2 := congrArg (fun z : ℂ => z ^ 2) h
    have hk2 : (alpha ^ k) ^ 2 = Complex.I ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, alpha_sq]
    have hl2 : (alpha ^ l) ^ 2 = Complex.I ^ l := by
      rw [← pow_mul, mul_comm, pow_mul, alpha_sq]
    rw [hk2, hl2] at h2
    exact h2
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
    norm_num
  have hmodI : ∀ m : ℕ, Complex.I ^ m = Complex.I ^ (m % 4) := fun m =>
    pow_eq_pow_mod (a := Complex.I) (n := 4) m hI4
  rw [hmodI k, hmodI l] at hsq
  have hmod : k % 4 = l % 4 := I_pow_inj (by omega) (by omega) hsq
  by_contra hne
  have h4 : alpha ^ 4 = -1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, alpha_sq, Complex.I_sq]
  have hkalpha : alpha ^ k ≠ 0 := pow_ne_zero k alpha_ne_zero
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hl' : l = k + 4 := by omega
    rw [hl', pow_add, h4] at h
    have h2 : alpha ^ k = - alpha ^ k := by
      calc alpha ^ k = alpha ^ k * (-1) := h
        _ = - alpha ^ k := by ring
    have hzero : (2 : ℂ) * alpha ^ k = 0 := by
      have := congrArg (fun z : ℂ => z + alpha ^ k) h2
      have hsimp : - alpha ^ k + alpha ^ k = 0 := by ring
      rw [hsimp] at this
      rw [two_mul]
      exact this
    exact hkalpha ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
  · have hk' : k = l + 4 := by omega
    rw [hk', pow_add, h4] at h
    have h2 : - alpha ^ l = alpha ^ l := by
      calc - alpha ^ l = alpha ^ l * (-1) := by ring
        _ = alpha ^ l := h
    have hzero : (2 : ℂ) * alpha ^ l = 0 := by
      have := congrArg (fun z : ℂ => z + alpha ^ l) h2
      have hsimp : - alpha ^ l + alpha ^ l = 0 := by ring
      rw [hsimp] at this
      rw [two_mul]
      exact this.symm
    exact pow_ne_zero l alpha_ne_zero ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

lemma tau_C1pow_inj {k l : ℕ} (hk : k < 8) (hl : l < 8)
    (h : tau (C1pow k) = tau (C1pow l)) : k = l := by
  rw [tau_C1pow, tau_C1pow] at h
  exact alpha_pow_inj hk hl h

end Powers

/-! ## The 3-primary Gauss-sum invariant `tau3` -/

section PrimaryThree

lemma nsmul_mul_nsmul {G : Type*} [AddCommGroup G] (m n : ℕ) (x : G) :
    m • (n • x) = (m * n) • x := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [succ_nsmul, ih, ← add_nsmul]
      congr 1
      ring

lemma nsmul_prod_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (p : A × B) :
    (n • p).1 = n • p.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, Prod.fst_add, ih, succ_nsmul]

lemma nsmul_prod_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (p : A × B) :
    (n • p).2 = n • p.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, Prod.snd_add, ih, succ_nsmul]

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {B : Type*} [AddCommGroup B] [Fintype B]

def prim3Form (q : A → QZ) : (AddCommGroup.primaryComponent A 3) → QZ := fun x => q x.1

def tau3 (q : A → QZ) : ℂ := tau (prim3Form q)

lemma isFiniteMetricGroup_prim3 {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    IsFiniteMetricGroup (prim3Form q) :=
  isFiniteMetricGroup_primaryComponent hq 3 (by norm_num)

lemma addEquiv_map_nsmul (e : A ≃+ B) (k : ℕ) (x : A) : e (k • x) = k • e x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, map_add, ih, succ_nsmul]

lemma tau3_congr {q : A → QZ} {r : B → QZ} (e : A ≃+ B) (h : ∀ x, r (e x) = q x) :
    tau3 r = tau3 q := by
  have hmem : ∀ x : A, x ∈ AddCommGroup.primaryComponent A 3 →
      e x ∈ AddCommGroup.primaryComponent B 3 := by
    intro x hx
    rw [AddCommGroup.mem_primaryComponent] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [← addEquiv_map_nsmul e (3 ^ k) x, hk, map_zero]⟩
  have hmem' : ∀ y : B, y ∈ AddCommGroup.primaryComponent B 3 →
      e.symm y ∈ AddCommGroup.primaryComponent A 3 := by
    intro y hy
    rw [AddCommGroup.mem_primaryComponent] at hy ⊢
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, by rw [← addEquiv_map_nsmul e.symm (3 ^ k) y, hk, map_zero]⟩
  let e3 : AddCommGroup.primaryComponent A 3 ≃+ AddCommGroup.primaryComponent B 3 :=
    { toFun := fun x => ⟨e x.1, hmem x.1 x.2⟩
      invFun := fun y => ⟨e.symm y.1, hmem' y.1 y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  unfold tau3 prim3Form
  apply tau_congr e3
  intro x
  exact h x.1

lemma tau3_orth {q : A → QZ} {r : B → QZ} :
    tau3 (orth q r) = tau3 q * tau3 r := by
  have hfst : ∀ x : A × B, x ∈ AddCommGroup.primaryComponent (A × B) 3 →
      x.1 ∈ AddCommGroup.primaryComponent A 3 := by
    intro x hx
    rw [AddCommGroup.mem_primaryComponent] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by simpa using congrArg Prod.fst hk⟩
  have hsnd : ∀ x : A × B, x ∈ AddCommGroup.primaryComponent (A × B) 3 →
      x.2 ∈ AddCommGroup.primaryComponent B 3 := by
    intro x hx
    rw [AddCommGroup.mem_primaryComponent] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by simpa using congrArg Prod.snd hk⟩
  have hpair : ∀ (a : A) (b : B),
      a ∈ AddCommGroup.primaryComponent A 3 →
      b ∈ AddCommGroup.primaryComponent B 3 →
      (a, b) ∈ AddCommGroup.primaryComponent (A × B) 3 := by
    intro a b ha hb
    rw [AddCommGroup.mem_primaryComponent] at ha hb ⊢
    obtain ⟨ka, hka⟩ := ha
    obtain ⟨kb, hkb⟩ := hb
    refine ⟨ka + kb, ?_⟩
    have h1 : 3 ^ (ka + kb) • a = 0 := by
      rw [show 3 ^ (ka + kb) = 3 ^ kb * 3 ^ ka by rw [add_comm, pow_add],
        ← nsmul_mul_nsmul (3 ^ kb) (3 ^ ka) a, hka, nsmul_zero]
    have h2 : 3 ^ (ka + kb) • b = 0 := by
      rw [show 3 ^ (ka + kb) = 3 ^ ka * 3 ^ kb by rw [pow_add],
        ← nsmul_mul_nsmul (3 ^ ka) (3 ^ kb) b, hkb, nsmul_zero]
    ext
    · simpa using h1
    · simpa using h2
  let e : AddCommGroup.primaryComponent (A × B) 3 ≃+
      (AddCommGroup.primaryComponent A 3 × AddCommGroup.primaryComponent B 3) :=
    { toFun := fun x => (⟨x.1.1, hfst x.1 x.2⟩, ⟨x.1.2, hsnd x.1 x.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), hpair p.1.1 p.2.1 p.1.2 p.2.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun p => by rcases p with ⟨p1, p2⟩; rfl
      map_add' := fun x y => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hform : ∀ x : AddCommGroup.primaryComponent (A × B) 3,
      orth (prim3Form q) (prim3Form r) (e x) = prim3Form (orth q r) x := by
    intro x
    rfl
  have h := tau_congr e hform
  calc tau3 (orth q r) = tau (orth (prim3Form q) (prim3Form r)) := h.symm
    _ = tau (prim3Form q) * tau (prim3Form r) := tau_orth _ _
    _ = tau3 q * tau3 r := rfl

lemma primaryComponent_eq_bot_of_not_dvd {p : ℕ} (hp : p.Prime)
    (hpdvd : ¬ p ∣ Fintype.card A) :
    AddCommGroup.primaryComponent A p = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  rw [AddCommGroup.mem_primaryComponent] at hx
  obtain ⟨j, hj⟩ := hx
  have h1 : addOrderOf x ∣ p ^ j := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj
  have h2 : addOrderOf x ∣ Fintype.card A := addOrderOf_dvd_card
  have hcop : Nat.Coprime (p ^ j) (Fintype.card A) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpdvd).pow_left j
  have hd : addOrderOf x ∣ 1 := by
    have h := Nat.dvd_gcd h1 h2
    rwa [hcop.gcd_eq_one] at h
  have hx0 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := x) (n := 1)).mp hd
  simpa using hx0

/-- In a group of exponent `2`, an odd multiple of any element is the element itself. -/
lemma nsmul_eq_self_of_two_nsmul_eq_zero {G : Type*} [AddCommGroup G] {x : G}
    (h2 : (2 : ℕ) • x = 0) {n : ℕ} (hn : Odd n) : n • x = x := by
  obtain ⟨m, rfl⟩ := hn
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, add_nsmul, ih, h2, add_zero]

lemma two_nsmul_eq_zero_zmod2 (x : ZMod 2) : (2 : ℕ) • x = 0 := by
  fin_cases x <;> decide

lemma two_nsmul_eq_zero_pi_zmod2 {ι : Type*} (x : ι → ZMod 2) : (2 : ℕ) • x = 0 := by
  funext i
  exact two_nsmul_eq_zero_zmod2 (x i)

lemma zmod2_eq_zero_of_odd_nsmul {n : ℕ} (hn : Odd n) {u : ZMod 2} (h : n • u = 0) :
    u = 0 := by
  have h2 : (2 : ℕ) • u = 0 := two_nsmul_eq_zero_zmod2 u
  have heq : n • u = u := nsmul_eq_self_of_two_nsmul_eq_zero h2 hn
  rwa [heq] at h

/-- The 3-primary component of `C₁(1)^{⊕k}` is trivial, hence `tau3 = 1`. -/
lemma tau3_C1pow (k : ℕ) : tau3 (C1pow k) = 1 := by
  unfold tau3
  have hsub : Subsingleton (AddCommGroup.primaryComponent (Fin k → ZMod 2) 3) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx0 : x.1 = 0 := by
      have hx := x.2
      rw [AddCommGroup.mem_primaryComponent] at hx
      obtain ⟨n, hn⟩ := hx
      have hodd : Odd (3 ^ n) := by exact Odd.pow (by decide : Odd 3)
      have heq : 3 ^ n • x.1 = x.1 :=
        nsmul_eq_self_of_two_nsmul_eq_zero (two_nsmul_eq_zero_pi_zmod2 x.1) hodd
      rw [← heq, hn]
    have hy0 : y.1 = 0 := by
      have hy := y.2
      rw [AddCommGroup.mem_primaryComponent] at hy
      obtain ⟨n, hn⟩ := hy
      have hodd : Odd (3 ^ n) := by exact Odd.pow (by decide : Odd 3)
      have heq : 3 ^ n • y.1 = y.1 :=
        nsmul_eq_self_of_two_nsmul_eq_zero (two_nsmul_eq_zero_pi_zmod2 y.1) hodd
      rw [← heq, hn]
    rw [hx0, hy0]
  haveI := hsub
  exact tau_eq_one_of_subsingleton (isQuadraticForm_primaryComponent (isFiniteMetricGroup_C1pow k).1 3)

lemma tau3_eq_one_of_metabolic {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (hmet : Metabolic q) : tau3 q = 1 := by
  classical
  obtain ⟨L, hL⟩ := hmet
  set N : ℕ := Fintype.card A with hNdef
  by_cases h3dvd : 3 ∣ Fintype.card A
  · have h3N : 3 ∣ N := by rwa [hNdef]
    set k : ℕ := N.factorization 3
    set m : ℕ := N / 3 ^ k
    have hN0 : N ≠ 0 := Fintype.card_ne_zero
    have hk3_mul : 3 ^ k * m = N := by
      rw [show k = N.factorization 3 from rfl, show m = N / 3 ^ k from rfl]
      exact Nat.ordProj_mul_ordCompl_eq_self N 3
    have hcop_pm : Nat.Coprime 3 m := by
      rw [show m = N / 3 ^ k from rfl, show k = N.factorization 3 from rfl]
      exact Nat.coprime_ordCompl (by norm_num : Nat.Prime 3) hN0
    have hcop : Nat.Coprime (3 ^ k) m := hcop_pm.pow_left k
    have hkpos : 0 < k := by
      rw [show k = N.factorization 3 from rfl]
      exact (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hN0 h3N
    obtain ⟨e, he1, he0⟩ := exists_crt_idem hcop
    have h1int : (3 ^ k : ℤ) ∣ (1 : ℤ) - (e : ℤ) := Nat.modEq_iff_dvd.mp he1
    have h0int : (m : ℤ) ∣ (0 : ℤ) - (e : ℤ) := Nat.modEq_iff_dvd.mp he0
    obtain ⟨a, ha⟩ := h1int
    obtain ⟨b, hb⟩ := h0int
    have heA : (e : ℤ) = 1 - a * (3 ^ k : ℤ) := by linarith
    have heB : (e : ℤ) = -b * (m : ℤ) := by linarith
    have hNcast : ((Fintype.card A : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) * (m : ℤ) := by
      rw [← hNdef, ← hk3_mul]; push_cast; ring
    -- the 3-primary component is an additive subgroup
    let H := AddCommGroup.primaryComponent A 3
    let L3 : AddSubgroup H :=
      { carrier := {x : H | x.1 ∈ L}
        zero_mem' := L.zero_mem
        add_mem' := fun {x y} hx hy => L.add_mem hx hy
        neg_mem' := fun {x} hx => L.neg_mem hx }
    have hlag : IsLagrangian (prim3Form q) L3 := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact hL.1 x.1 hx
      · intro x hx y hy
        exact hL.2.1 x.1 hx y.1 hy
      · intro x hx
        change x.1 ∈ L
        apply hL.2.2 x.1
        intro l hl
        -- decompose l = e • l + (l - e • l)
        have hmemH : (e : ℤ) • l ∈ H := by
          rw [AddCommGroup.mem_primaryComponent]
          refine ⟨k, ?_⟩
          have hcard : ((Fintype.card A : ℕ) : ℤ) • l = 0 := by
            rw [natCast_zsmul, card_nsmul_eq_zero]
          have hcoef : ((3 ^ k : ℕ) : ℤ) * (e : ℤ) = (-b) *
              ((Fintype.card A : ℕ) : ℤ) := by
            rw [heB, hNcast]; push_cast; ring
          rw [← natCast_zsmul, ← mul_zsmul l ((3 ^ k : ℕ) : ℤ) (e : ℤ), hcoef,
            mul_zsmul l _ ((Fintype.card A : ℕ) : ℤ), hcard, zsmul_zero]
        have hmemL : (e : ℤ) • l ∈ L := L.zsmul_mem hl e
        have h1 : polar q x.1 ((e : ℤ) • l) = 0 :=
          hx ⟨(e : ℤ) • l, hmemH⟩ hmemL
        have hker : l - (e : ℤ) • l ∈ kerSmul A m := by
          show m • (l - (e : ℤ) • l) = 0
          have hcard : ((Fintype.card A : ℕ) : ℤ) • l = 0 := by
            rw [natCast_zsmul, card_nsmul_eq_zero]
          have hsub : l - (e : ℤ) • l = ((1 : ℤ) - (e : ℤ)) • l := by
            rw [sub_smul, one_zsmul]
          rw [hsub, ← natCast_zsmul, ← mul_zsmul l ((m : ℕ) : ℤ) ((1 : ℤ) - (e : ℤ))]
          have hcoef : ((m : ℕ) : ℤ) * ((1 : ℤ) - (e : ℤ)) =
              a * ((Fintype.card A : ℕ) : ℤ) := by
            rw [heA, hNcast]; push_cast; ring
          rw [hcoef, mul_zsmul l _ ((Fintype.card A : ℕ) : ℤ), hcard, zsmul_zero]
        have h2 : polar q x.1 (l - (e : ℤ) • l) = 0 :=
          polar_eq_zero_of_primaryComponent_kerSmul hq.1 hkpos hcop x.2 (mem_kerSmul.mp hker)
        have hdecomp : l = (e : ℤ) • l + (l - (e : ℤ) • l) := by abel
        rw [hdecomp, hq.1.polar_add_right, h1, h2, add_zero]
    have htau : tau (prim3Form q) = 1 :=
      tau_eq_one_of_lagrangian (isFiniteMetricGroup_prim3 hq) hlag
    unfold tau3
    exact htau
  · have hHbot : AddCommGroup.primaryComponent A 3 = ⊥ :=
      primaryComponent_eq_bot_of_not_dvd (by norm_num : Nat.Prime 3) h3dvd
    have hsub : Subsingleton (AddCommGroup.primaryComponent A 3) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = 0 := AddSubgroup.mem_bot.mp (by rw [← hHbot]; exact x.2)
      have hy : y.1 = 0 := AddSubgroup.mem_bot.mp (by rw [← hHbot]; exact y.2)
      rw [hx, hy]
    haveI := hsub
    unfold tau3
    exact tau_eq_one_of_subsingleton (isQuadraticForm_primaryComponent hq.1 3)

/-- The 3-primary component of `A₀^{⊕k}` is `(ℤ/3)^k` with the form `q₃^{⊕k}`. -/
def prim3A0powEquiv (k : ℕ) :
    AddCommGroup.primaryComponent (Fin k → A0) 3 ≃+ (Fin k → ZMod 3) where
  toFun x i := (x.1 i).2
  invFun z := ⟨fun i => ((0, 0), z i), by
    rw [AddCommGroup.mem_primaryComponent]
    refine ⟨1, ?_⟩
    funext i
    simp [A0, show (3 : ZMod 3) = 0 from by decide]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    obtain ⟨n, hn⟩ := x.2
    have hcoord : 3 ^ n • (x.1 i) = 0 := by
      have := congrFun hn i
      simpa using this
    have hodd : Odd (3 ^ n) := by exact Odd.pow (by decide : Odd 3)
    have ha : (x.1 i).1.1 = 0 := by
      apply zmod2_eq_zero_of_odd_nsmul hodd
      have h := congrArg (fun p : A0 => p.1.1) hcoord
      rw [nsmul_prod_fst, nsmul_prod_fst] at h
      change 3 ^ n • (x.1 i).1.1 = 0 at h
      exact h
    have hb : (x.1 i).1.2 = 0 := by
      apply zmod2_eq_zero_of_odd_nsmul hodd
      have h := congrArg (fun p : A0 => p.1.2) hcoord
      rw [nsmul_prod_fst, nsmul_prod_snd] at h
      change 3 ^ n • (x.1 i).1.2 = 0 at h
      exact h
    exact Prod.ext (Prod.ext ha.symm hb.symm) rfl
  right_inv z := by funext i; rfl
  map_add' x y := by funext i; rfl

lemma prim3Form_A0pow_eq (k : ℕ) (x : AddCommGroup.primaryComponent (Fin k → A0) 3) :
    q3pow k (prim3A0powEquiv k x) = prim3Form (A0pow k) x := by
  unfold q3pow sumForm prim3Form A0pow
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨n, hn⟩ := x.2
  have hcoord : 3 ^ n • (x.1 i) = 0 := by
    have := congrFun hn i
    simpa using this
  have hodd : Odd (3 ^ n) := by exact Odd.pow (by decide : Odd 3)
  have ha : (x.1 i).1.1 = 0 := by
    apply zmod2_eq_zero_of_odd_nsmul hodd
    have h := congrArg (fun p : A0 => p.1.1) hcoord
    rw [nsmul_prod_fst, nsmul_prod_fst] at h
    change 3 ^ n • (x.1 i).1.1 = 0 at h
    exact h
  have hb : (x.1 i).1.2 = 0 := by
    apply zmod2_eq_zero_of_odd_nsmul hodd
    have h := congrArg (fun p : A0 => p.1.2) hcoord
    rw [nsmul_prod_fst, nsmul_prod_snd] at h
    change 3 ^ n • (x.1 i).1.2 = 0 at h
    exact h
  have hz : (prim3A0powEquiv k x) i = (x.1 i).2 := rfl
  have hx : x.1 i = ((0, 0), (x.1 i).2) := Prod.ext (Prod.ext ha hb) rfl
  rw [q3_apply, hz, hx]
  unfold qA0 ratQZ
  congr 1
  have h0v : (((0 : ZMod 2).val : ℚ)) = 0 := by norm_num [ZMod.cast]
  simp [h0v]

lemma tau3_A0pow (k : ℕ) : tau3 (A0pow k) = (-Complex.I) ^ k := by
  have h := tau_congr (prim3A0powEquiv k) (prim3Form_A0pow_eq k)
  unfold tau3
  rw [← h, tau_q3pow]

end PrimaryThree

/-! ## Orthogonal sums of metabolic forms and isometries -/

section Metabolic
variable {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]

lemma isFiniteMetricGroup_orth {q : A → QZ} {r : B → QZ}
    (hq : IsFiniteMetricGroup q) (hr : IsFiniteMetricGroup r) :
    IsFiniteMetricGroup (orth q r) :=
  ⟨isQuadraticForm_orth hq.1 hr.1, isNonDegenerate_orth hq.1 hr.1 hq.2 hr.2⟩

lemma metabolic_orth {q : A → QZ} {r : B → QZ}
    (hq : IsQuadraticForm q) (hr : IsQuadraticForm r)
    (hqm : Metabolic q) (hrm : Metabolic r) : Metabolic (orth q r) := by
  obtain ⟨L, hL⟩ := hqm
  obtain ⟨K, hK⟩ := hrm
  let P : AddSubgroup (A × B) :=
    { carrier := {p | p.1 ∈ L ∧ p.2 ∈ K}
      zero_mem' := ⟨L.zero_mem, K.zero_mem⟩
      add_mem' := fun {x y} hx hy => ⟨L.add_mem hx.1 hy.1, K.add_mem hx.2 hy.2⟩
      neg_mem' := fun {x} hx => ⟨L.neg_mem hx.1, K.neg_mem hx.2⟩ }
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p hp
    simp [orth, hL.1 p.1 hp.1, hK.1 p.2 hp.2]
  · intro p hp q' hq'
    rw [polar_orth, hL.2.1 p.1 hp.1 q'.1 hq'.1, hK.2.1 p.2 hp.2 q'.2 hq'.2, add_zero]
  · intro p hp
    constructor
    · apply hL.2.2 p.1
      intro l hl
      have h := hp (l, 0) ⟨hl, K.zero_mem⟩
      rw [polar_orth] at h
      simpa [hr.polar_zero_right] using h
    · apply hK.2.2 p.2
      intro k hk
      have h := hp (0, k) ⟨L.zero_mem, hk⟩
      rw [polar_orth] at h
      simpa [hq.polar_zero_right] using h

lemma metabolic_of_isometric {q : A → QZ} {r : B → QZ} (h : Isometric q r)
    (hq : Metabolic q) : Metabolic r := by
  obtain ⟨e, he⟩ := h
  obtain ⟨L, hL⟩ := hq
  let L' : AddSubgroup B :=
    { carrier := {y | e.symm y ∈ L}
      zero_mem' := by
        show e.symm 0 ∈ L
        rw [map_zero]
        exact L.zero_mem
      add_mem' := fun {x y} hx hy => by
        show e.symm (x + y) ∈ L
        rw [map_add]
        exact L.add_mem hx hy
      neg_mem' := fun {x} hx => by
        show e.symm (-x) ∈ L
        rw [map_neg]
        exact L.neg_mem hx }
  refine ⟨L', ?_, ?_, ?_⟩
  · intro y hy
    have hfy := he (e.symm y)
    rw [e.apply_symm_apply] at hfy
    rw [hfy]
    exact hL.1 (e.symm y) hy
  · intro x hx y hy
    have hp := polar_isometric e he (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hp
    rw [hp]
    exact hL.2.1 (e.symm x) hx (e.symm y) hy
  · intro y hy
    show e.symm y ∈ L
    apply hL.2.2 (e.symm y)
    intro l hl
    have hmem : e l ∈ L' := by
      show e.symm (e l) ∈ L
      rwa [e.symm_apply_apply]
    have h := hy (e l) hmem
    have hp := polar_isometric e he (e.symm y) l
    rw [e.apply_symm_apply] at hp
    rw [← hp]
    exact h

end Metabolic

/-! ## The Lagrangian certificate for `C₁(1)^{⊕8}` -/

section C1pow8

lemma QZ.sum_coe_div_two_pow {ι : Type*} (s : Finset ι) (f : ι → ℤ) (K : ℕ) :
    ∑ i ∈ s, ((((f i : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ)
      = (((((∑ i ∈ s, f i : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, QZ.coe_div_add2', Finset.sum_insert ha]

lemma zmod2_val_sq (z : ZMod 2) : (z.val : ℤ) ^ 2 = (z.val : ℤ) := by
  revert z; decide

def numQA (x : Fin 8 → ZMod 2) : ℤ := ∑ i : Fin 8, ((x i).val : ℤ)

def numBA (x y : Fin 8 → ZMod 2) : ℤ :=
  ∑ i : Fin 8, ((x i).val : ℤ) * ((y i).val : ℤ)

lemma C1pow8_formula (x : Fin 8 → ZMod 2) :
    C1pow 8 x = ((((numQA x : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
  unfold C1pow sumForm numQA
  have hterm : ∀ i : Fin 8, q1 (x i) =
      ((((((x i).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
    intro i
    simp [q1, Cform]
  calc ∑ i : Fin 8, q1 (x i)
      = ∑ i : Fin 8, ((((((x i).val : ℤ) ^ 2 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
        apply Finset.sum_congr rfl; intro i _; exact hterm i
    _ = ((((∑ i : Fin 8, (((x i).val : ℤ) ^ 2) : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : QZ) := by
        rw [QZ.sum_coe_div_two_pow (Finset.univ)
          (fun i : Fin 8 => ((x i).val : ℤ) ^ 2) 2]
    _ = ((((numQA x : ℝ) / (4 : ℝ)) : ℝ) : QZ) := by
        have hsq : (∑ i : Fin 8, (((x i).val : ℤ) ^ 2) : ℤ) = numQA x := by
          unfold numQA
          apply Finset.sum_congr rfl; intro i _; exact zmod2_val_sq (x i)
        rw [hsq]; norm_num

lemma polar_C1pow8_formula (x y : Fin 8 → ZMod 2) :
    polar (C1pow 8) x y = ((((numBA x y : ℝ) / (2 : ℝ)) : ℝ) : QZ) := by
  unfold C1pow
  rw [polar_sumForm isQuadraticForm_q1]
  have hterm : ∀ i : Fin 8, polar q1 (x i) (y i) =
      ((((((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : QZ) := by
    intro i
    have h := polar_C_block 1 (by norm_num) 1 (x i) (y i)
    simpa [q1] using h
  calc ∑ i : Fin 8, polar q1 (x i) (y i)
      = ∑ i : Fin 8, ((((((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℝ) /
          ((2 : ℝ) ^ 1)) : QZ) := by
        apply Finset.sum_congr rfl; intro i _; exact hterm i
    _ = ((((numBA x y : ℝ) / (2 : ℝ)) : ℝ) : QZ) := by
        rw [QZ.sum_coe_div_two_pow (Finset.univ)
          (fun i : Fin 8 => ((x i).val : ℤ) * ((y i).val : ℤ)) 1]
        unfold numBA
        norm_num

lemma C1pow8_eq_zero_iff (x : Fin 8 → ZMod 2) :
    C1pow 8 x = 0 ↔ (numQA x : ZMod 4) = 0 := by
  rw [C1pow8_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 2
  have h4 : ((((numQA x : ℝ) / (4 : ℝ)) : ℝ) : QZ) =
      ((((numQA x : ℝ) / ((2 : ℝ) ^ 2)) : ℝ) : QZ) := by norm_num
  rw [h4, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

lemma polar_C1pow8_eq_zero_iff (x y : Fin 8 → ZMod 2) :
    polar (C1pow 8) x y = 0 ↔ (numBA x y : ZMod 2) = 0 := by
  rw [polar_C1pow8_formula]
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' 1
  have h2 : ((((numBA x y : ℝ) / (2 : ℝ)) : ℝ) : QZ) =
      ((((numBA x y : ℝ) / ((2 : ℝ) ^ 1)) : ℝ) : QZ) := by norm_num
  rw [h2, ← h0, QZ.coe_div_two_pow_eq_iff]
  norm_num

def genA : Fin 4 → (Fin 8 → ZMod 2)
  | 0 => fun j => if j.val < 4 then 1 else 0
  | 1 => fun j => if j.val % 4 < 2 then 1 else 0
  | 2 => fun j => if j.val % 2 = 0 then 1 else 0
  | 3 => fun _ => 1

def phiA : (Fin 4 → ZMod 2) →+ (Fin 8 → ZMod 2) where
  toFun c := fun j => ∑ i : Fin 4, c i * genA i j
  map_zero' := by funext j; simp
  map_add' := by intro c d; funext j; simp [add_mul, Finset.sum_add_distrib]

lemma maximalityA_check :
    ∀ x : Fin 8 → ZMod 2,
      (∀ c : Fin 4 → ZMod 2, (numBA x (phiA c) : ZMod 2) = 0) →
        ∃ c : Fin 4 → ZMod 2, ∀ j : Fin 8, phiA c j = x j := by
  set_option maxRecDepth 40000 in
  decide

lemma isLagrangian_C1pow8 : IsLagrangian (C1pow 8) phiA.range := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [AddMonoidHom.mem_range] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [C1pow8_eq_zero_iff]
    revert c
    decide
  · intro x hx y hy
    rw [AddMonoidHom.mem_range] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    rw [polar_C1pow8_eq_zero_iff]
    revert c d
    decide
  · intro x hx
    rw [AddMonoidHom.mem_range]
    have hcond : ∀ c : Fin 4 → ZMod 2, (numBA x (phiA c) : ZMod 2) = 0 := by
      intro c
      have hmem : phiA c ∈ phiA.range := AddMonoidHom.mem_range.mpr ⟨c, rfl⟩
      have h := hx (phiA c) hmem
      rwa [polar_C1pow8_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := maximalityA_check x hcond
    exact ⟨c, funext hc⟩

lemma metabolic_C1pow8 : Metabolic (C1pow 8) :=
  ⟨phiA.range, isLagrangian_C1pow8⟩

end C1pow8

/-! ## The Lagrangian certificate for `O(3,1,2)^{⊕4}` -/

section Q3pow4

lemma QZ.coe_div_three_eq_iff {a b : ℤ} :
    ((((a : ℝ) / 3 : ℝ)) : QZ) = ((((b : ℝ) / 3 : ℝ)) : QZ) ↔
      (a : ZMod 3) = (b : ZMod 3) := by
  have h := QZ.coe_div_eq_iff (a := a) (b := b) (n := 3) (by norm_num)
  simpa using h

lemma ratQZ_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ∑ i ∈ s, ratQZ (f i) = ratQZ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratQZ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ratQZ_add, ih]

def sumSq3 (z : Fin 4 → ZMod 3) : ℤ := ∑ i : Fin 4, ((z i).val : ℤ) ^ 2

def dot3 (z w : Fin 4 → ZMod 3) : ℤ :=
  ∑ i : Fin 4, ((z i).val : ℤ) * ((w i).val : ℤ)

lemma q3pow4_formula (z : Fin 4 → ZMod 3) :
    q3pow 4 z = ((((2 * sumSq3 z : ℤ) : ℝ) / (3 : ℝ)) : QZ) := by
  unfold q3pow sumForm
  calc ∑ i : Fin 4, q3 (z i)
      = ∑ i : Fin 4, ratQZ (2 * ((z i).val : ℚ) ^ 2 / 3) := by
        apply Finset.sum_congr rfl; intro i _; exact q3_apply (z i)
    _ = ratQZ (∑ i : Fin 4, 2 * ((z i).val : ℚ) ^ 2 / 3) :=
        ratQZ_sum Finset.univ _
    _ = ((((2 * sumSq3 z : ℤ) : ℝ) / (3 : ℝ)) : QZ) := by
        have hq : (∑ i : Fin 4, 2 * ((z i).val : ℚ) ^ 2 / 3 : ℚ) =
            ((2 * ∑ i : Fin 4, ((z i).val : ℤ) ^ 2 : ℤ) : ℚ) / 3 := by
          push_cast
          rw [Finset.mul_sum]
          rw [← Finset.sum_div Finset.univ
            (fun i : Fin 4 => 2 * ((z i).val : ℚ) ^ 2) (3 : ℚ)]
        rw [hq]
        unfold ratQZ sumSq3
        have hcast : ((((2 * ∑ i : Fin 4, ((z i).val : ℤ) ^ 2 : ℤ) : ℚ) / 3 : ℚ) : ℝ) =
            ((2 * ∑ i : Fin 4, ((z i).val : ℤ) ^ 2 : ℤ) : ℝ) / 3 := by
          push_cast; ring
        rw [hcast]

lemma polar_q3pow4_formula (z w : Fin 4 → ZMod 3) :
    polar (q3pow 4) z w = ((((4 * dot3 z w : ℤ) : ℝ) / (3 : ℝ)) : QZ) := by
  unfold q3pow
  rw [polar_sumForm isQuadraticForm_q3]
  calc ∑ i : Fin 4, polar q3 (z i) (w i)
      = ∑ i : Fin 4, ((((2 * 2 * ((z i).val : ℤ) * ((w i).val : ℤ) : ℤ) : ℝ) /
          (3 : ℝ)) : QZ) := by
        apply Finset.sum_congr rfl
        intro i _
        have h := polar_cyclicForm 3 1 (by norm_num) 2 (z i) (w i)
        simpa [q3] using h
    _ = ratQZ (∑ i : Fin 4, 4 * ((z i).val : ℚ) * ((w i).val : ℚ) / 3) := by
        rw [show (∑ i : Fin 4, ((((2 * 2 * ((z i).val : ℤ) * ((w i).val : ℤ) : ℤ) : ℝ) /
            (3 : ℝ)) : QZ)) = ∑ i : Fin 4, ratQZ (4 * ((z i).val : ℚ) * ((w i).val : ℚ) / 3) from ?_]
        · exact ratQZ_sum Finset.univ _
        · apply Finset.sum_congr rfl
          intro i _
          unfold ratQZ
          congr 1
          push_cast
          ring
    _ = ((((4 * dot3 z w : ℤ) : ℝ) / (3 : ℝ)) : QZ) := by
        have hq : (∑ i : Fin 4, 4 * ((z i).val : ℚ) * ((w i).val : ℚ) / 3 : ℚ) =
            ((4 * ∑ i : Fin 4, ((z i).val : ℤ) * ((w i).val : ℤ) : ℤ) : ℚ) / 3 := by
          push_cast
          rw [Finset.mul_sum]
          rw [← Finset.sum_div Finset.univ
            (fun i : Fin 4 => 4 * ((z i).val : ℚ) * ((w i).val : ℚ)) (3 : ℚ)]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hq]
        unfold ratQZ dot3
        have hcast : ((((4 * ∑ i : Fin 4, ((z i).val : ℤ) * ((w i).val : ℤ) : ℤ) : ℚ) / 3 : ℚ) : ℝ) =
            ((4 * ∑ i : Fin 4, ((z i).val : ℤ) * ((w i).val : ℤ) : ℤ) : ℝ) / 3 := by
          push_cast; ring
        rw [hcast]

def genB : Fin 2 → (Fin 4 → ZMod 3)
  | 0 => fun i => if i.val < 3 then 1 else 0
  | 1 => fun i => if i = 0 then 1 else if i = 1 then -1 else if i = 2 then 0 else 1

def phiB : (Fin 2 → ZMod 3) →+ (Fin 4 → ZMod 3) where
  toFun d := fun j => ∑ i : Fin 2, d i * genB i j
  map_zero' := by funext j; simp
  map_add' := by intro c d; funext j; simp [add_mul, Finset.sum_add_distrib]

lemma q3pow4_phiB_zero (d : Fin 2 → ZMod 3) : q3pow 4 (phiB d) = 0 := by
  rw [q3pow4_formula]
  have h0 : ((((0 : ℤ) : ℝ) / (3 : ℝ)) : QZ) = 0 := by
    have : (((0 : ℤ) : ℝ) / (3 : ℝ)) = 0 := by norm_num
    rw [this]; simp
  rw [← h0, QZ.coe_div_three_eq_iff]
  revert d
  decide

lemma polar_q3pow4_phiB_zero (c d : Fin 2 → ZMod 3) :
    polar (q3pow 4) (phiB c) (phiB d) = 0 := by
  rw [polar_q3pow4_formula]
  have h0 : ((((0 : ℤ) : ℝ) / (3 : ℝ)) : QZ) = 0 := by
    have : (((0 : ℤ) : ℝ) / (3 : ℝ)) = 0 := by norm_num
    rw [this]; simp
  rw [← h0, QZ.coe_div_three_eq_iff]
  revert c d
  decide

lemma maximalityB_check :
    ∀ z : Fin 4 → ZMod 3,
      (∀ d : Fin 2 → ZMod 3, ((dot3 z (phiB d) : ℤ) : ZMod 3) = 0) →
        ∃ d : Fin 2 → ZMod 3, ∀ i : Fin 4, phiB d i = z i := by
  set_option maxRecDepth 60000 in
  decide

lemma isLagrangian_q3pow4 : IsLagrangian (q3pow 4) phiB.range := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [AddMonoidHom.mem_range] at hx
    obtain ⟨d, rfl⟩ := hx
    exact q3pow4_phiB_zero d
  · intro x hx y hy
    rw [AddMonoidHom.mem_range] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact polar_q3pow4_phiB_zero c d
  · intro z hz
    rw [AddMonoidHom.mem_range]
    have hcond : ∀ d : Fin 2 → ZMod 3, ((dot3 z (phiB d) : ℤ) : ZMod 3) = 0 := by
      intro d
      have hmem : phiB d ∈ phiB.range := AddMonoidHom.mem_range.mpr ⟨d, rfl⟩
      have h := hz (phiB d) hmem
      rw [polar_q3pow4_formula] at h
      have h0 : ((((0 : ℤ) : ℝ) / (3 : ℝ)) : QZ) = 0 := by
        have : (((0 : ℤ) : ℝ) / (3 : ℝ)) = 0 := by norm_num
        rw [this]; simp
      rw [← h0, QZ.coe_div_three_eq_iff] at h
      have h' : ((4 : ℤ) : ZMod 3) * ((dot3 z (phiB d) : ℤ) : ZMod 3) = 0 := by
        rw [← Int.cast_mul]
        exact h
      have h4 : ((4 : ℤ) : ZMod 3) = 1 := by decide
      rwa [h4, one_mul] at h'
    obtain ⟨d, hd⟩ := maximalityB_check z hcond
    exact ⟨d, funext hd⟩

lemma metabolic_q3pow4 : Metabolic (q3pow 4) :=
  ⟨phiB.range, isLagrangian_q3pow4⟩

end Q3pow4

/-! ## `A₀^{⊕4}` is isometric to `C₁(1)^{⊕8} ⊕ O(3,1,2)^{⊕4}` -/

section A0pow4

def piEquiv {ι κ : Type*} (e : ι ≃ κ) (B : Type*) [AddCommGroup B] :
    (ι → B) ≃+ (κ → B) where
  toFun x k := x (e.symm k)
  invFun y i := y (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext k; simp
  map_add' x y := by funext k; rfl

lemma sumForm_piEquiv {B : Type*} [AddCommGroup B] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (q : B → QZ) (x : ι → B) :
    sumForm q (piEquiv e B x) = sumForm q x := by
  unfold sumForm
  exact Equiv.sum_comp e.symm (fun i => q (x i))

def sumArrowAddEquiv (α β γ : Type*) [AddCommGroup γ] :
    ((α ⊕ β) → γ) ≃+ (α → γ) × (β → γ) where
  toFun f := (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
  invFun p := fun s => Sum.elim p.1 p.2 s
  left_inv f := by funext s; cases s <;> rfl
  right_inv p := by rcases p with ⟨p1, p2⟩; rfl
  map_add' f g := rfl

lemma sumForm_sumArrow {B : Type*} [AddCommGroup B] {α β : Type*} [Fintype α] [Fintype β]
    (q : B → QZ) (a : α → B) (b : β → B) :
    sumForm q (fun s : α ⊕ β => Sum.elim a b s) = sumForm q a + sumForm q b := by
  unfold sumForm
  rw [Fintype.sum_sum_type]
  rfl

def splitPiEquiv {ι : Type*} [Fintype ι] (α β : ι → Type*)
    [∀ i, AddCommGroup (α i)] [∀ i, AddCommGroup (β i)] :
    (∀ i, α i × β i) ≃+ (∀ i, α i) × (∀ i, β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun p := fun i => (p.1 i, p.2 i)
  left_inv x := by funext i; rfl
  right_inv p := by rcases p with ⟨p1, p2⟩; rfl
  map_add' x y := rfl

def pairTo8Equiv : ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ≃+ (Fin 8 → ZMod 2) :=
  (sumArrowAddEquiv (Fin 4) (Fin 4) (ZMod 2)).symm.trans
    (piEquiv finSumFinEquiv (ZMod 2))

def A0pow4Equiv : (Fin 4 → A0) ≃+ ((Fin 8 → ZMod 2) × (Fin 4 → ZMod 3)) :=
  (splitPiEquiv (fun _ : Fin 4 => ZMod 2 × ZMod 2) (fun _ : Fin 4 => ZMod 3)).trans
    (((splitPiEquiv (fun _ : Fin 4 => ZMod 2) (fun _ : Fin 4 => ZMod 2)).prodCongr
        (AddEquiv.refl (Fin 4 → ZMod 3))).trans
      (pairTo8Equiv.prodCongr (AddEquiv.refl (Fin 4 → ZMod 3))))

lemma C1pow8_pair (a b : Fin 4 → ZMod 2) :
    C1pow 8 (pairTo8Equiv (a, b)) = (∑ i, q1 (a i)) + (∑ i, q1 (b i)) := by
  have h1 : C1pow 8 (pairTo8Equiv (a, b)) =
      sumForm (ι := Fin 4 ⊕ Fin 4) q1 (fun s => Sum.elim a b s) := by
    unfold C1pow pairTo8Equiv
    rw [AddEquiv.trans_apply]
    exact sumForm_piEquiv finSumFinEquiv q1 (fun s => Sum.elim a b s)
  rw [h1]
  exact sumForm_sumArrow q1 a b

lemma A0pow4Equiv_form (p : Fin 4 → A0) :
    orth (C1pow 8) (q3pow 4) (A0pow4Equiv p) = A0pow 4 p := by
  have hpair : A0pow4Equiv p =
      (pairTo8Equiv ((fun i => (p i).1.1), (fun i => (p i).1.2)), (fun i => (p i).2)) := rfl
  rw [hpair]
  unfold orth
  rw [C1pow8_pair]
  unfold q3pow A0pow sumForm
  have hterm : ∀ i : Fin 4, qA0 (p i) =
      q1 (p i).1.1 + q1 (p i).1.2 + q3 (p i).2 := by
    intro i
    calc qA0 (p i) = ratQZ (((p i).1.1.val : ℚ) ^ 2 / 4 +
          ((p i).1.2.val : ℚ) ^ 2 / 4 + 2 * ((p i).2.val : ℚ) ^ 2 / 3) := rfl
      _ = ratQZ (((p i).1.1.val : ℚ) ^ 2 / 4) + ratQZ (((p i).1.2.val : ℚ) ^ 2 / 4) +
          ratQZ (2 * ((p i).2.val : ℚ) ^ 2 / 3) := by
            rw [← ratQZ_add, ← ratQZ_add]
            try ring
      _ = q1 (p i).1.1 + q1 (p i).1.2 + q3 (p i).2 := by
            rw [q1_apply, q1_apply, q3_apply]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  try abel

lemma isometric_A0pow4 :
    Isometric (A0pow 4) (orth (C1pow 8) (q3pow 4)) :=
  ⟨A0pow4Equiv, fun p => A0pow4Equiv_form p⟩

lemma metabolic_A0pow4 : Metabolic (A0pow 4) := by
  have h : Metabolic (orth (C1pow 8) (q3pow 4)) :=
    metabolic_orth (isFiniteMetricGroup_C1pow 8).1 (isFiniteMetricGroup_q3pow 4).1
      metabolic_C1pow8 metabolic_q3pow4
  exact metabolic_of_isometric (Isometric.symm isometric_A0pow4) h

end A0pow4

/-! ## The Witt group of finite metric groups and the remaining clauses of Proposition N -/

section WittGroup

/-- Bundled finite metric groups (in `Type 0`). -/
structure FMG where
  A : Type
  addGroup : AddCommGroup A
  fintype : Fintype A
  q : A → QZ
  hq : IsFiniteMetricGroup q

attribute [instance] FMG.addGroup FMG.fintype

namespace FMG

def zeroForm : PUnit → QZ := fun _ => 0

lemma isFiniteMetricGroup_zeroForm : IsFiniteMetricGroup zeroForm := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [zeroForm]
  · intro x; simp [zeroForm]
  · intro x y z; simp [polar, zeroForm]
  · intro x y z; simp [polar, zeroForm]
  · intro x hx; exact Subsingleton.elim x 0

def zero : FMG where
  A := PUnit
  addGroup := inferInstance
  fintype := inferInstance
  q := zeroForm
  hq := isFiniteMetricGroup_zeroForm

def orth (X Y : FMG) : FMG where
  A := X.A × Y.A
  addGroup := inferInstance
  fintype := inferInstance
  q := PropN.orth X.q Y.q
  hq := isFiniteMetricGroup_orth X.hq Y.hq

def C1powFMG (k : ℕ) : FMG where
  A := Fin k → ZMod 2
  addGroup := inferInstance
  fintype := inferInstance
  q := C1pow k
  hq := isFiniteMetricGroup_C1pow k

def A0powFMG (k : ℕ) : FMG where
  A := Fin k → A0
  addGroup := inferInstance
  fintype := inferInstance
  q := A0pow k
  hq := isFiniteMetricGroup_A0pow k

lemma metabolic_zero : Metabolic (zero.q) := by
  refine ⟨⊤, ?_, ?_, ?_⟩
  · intro x _; rfl
  · intro x _ y _; simp [zero, zeroForm, polar]
  · intro x _; trivial

end FMG

def WittEquiv (X Y : FMG) : Prop :=
  ∃ M N : FMG, Metabolic M.q ∧ Metabolic N.q ∧
    Isometric (FMG.orth X M).q (FMG.orth Y N).q

lemma wittEquiv_refl (X : FMG) : WittEquiv X X :=
  ⟨FMG.zero, FMG.zero, FMG.metabolic_zero, FMG.metabolic_zero,
    Isometric.refl (FMG.orth X FMG.zero).q⟩

lemma wittEquiv_symm {X Y : FMG} (h : WittEquiv X Y) : WittEquiv Y X := by
  obtain ⟨M, N, hM, hN, hiso⟩ := h
  exact ⟨N, M, hN, hM, Isometric.symm hiso⟩

def prodCongrEquiv {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] (e : A ≃+ A') (f : B ≃+ B') :
    A × B ≃+ A' × B' where
  toFun p := (e p.1, f p.2)
  invFun p := (e.symm p.1, f.symm p.2)
  left_inv p := by rcases p with ⟨a, b⟩; simp
  right_inv p := by rcases p with ⟨a, b⟩; simp
  map_add' p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp only [Prod.mk_add_mk, map_add]

lemma isometric_orth_congr {A A' B B' : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] {q : A → QZ} {q' : A' → QZ}
    {r : B → QZ} {r' : B' → QZ} (hq : Isometric q q') (hr : Isometric r r') :
    Isometric (orth q r) (orth q' r') := by
  obtain ⟨e, he⟩ := hq
  obtain ⟨f, hf⟩ := hr
  refine ⟨prodCongrEquiv e f, fun x => ?_⟩
  rcases x with ⟨a, b⟩
  change q' (e a) + r' (f b) = q a + r b
  rw [he a, hf b]

def prodSwapEquiv (A B C : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
    (A × B) × C ≃+ (A × C) × B where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl

def prodAssocEquiv (A B C : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
    (A × B) × C ≃+ A × (B × C) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl

def prodCommEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    A × B ≃+ B × A where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl

lemma isometric_orth_assoc {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (q : A → QZ) (r : B → QZ) (s : C → QZ) :
    Isometric (orth (orth q r) s) (orth q (orth r s)) := by
  refine ⟨prodAssocEquiv A B C, fun x => ?_⟩
  rcases x with ⟨⟨a, b⟩, c⟩
  change q a + (r b + s c) = (q a + r b) + s c
  abel

lemma isometric_orth_comm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A → QZ) (r : B → QZ) :
    Isometric (orth q r) (orth r q) := by
  refine ⟨prodCommEquiv A B, fun x => ?_⟩
  rcases x with ⟨a, b⟩
  change r b + q a = q a + r b
  abel

lemma isometric_swap_second {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (q : A → QZ) (r : B → QZ) (s : C → QZ) :
    Isometric (orth (orth q r) s) (orth (orth q s) r) := by
  refine ⟨prodSwapEquiv A B C, fun x => ?_⟩
  rcases x with ⟨⟨a, b⟩, c⟩
  change (q a + s c) + r b = (q a + r b) + s c
  abel

theorem wittEquiv_trans {X Y Z : FMG} (h1 : WittEquiv X Y) (h2 : WittEquiv Y Z) :
    WittEquiv X Z := by
  obtain ⟨M, N, hM, hN, hiso1⟩ := h1
  obtain ⟨M', N', hM', hN', hiso2⟩ := h2
  refine ⟨FMG.orth M M', FMG.orth N' N,
    metabolic_orth M.hq.1 M'.hq.1 hM hM',
    metabolic_orth N'.hq.1 N.hq.1 hN' hN, ?_⟩
  have step1 : Isometric (FMG.orth X (FMG.orth M M')).q
      (FMG.orth (FMG.orth X M) M').q :=
    Isometric.symm (isometric_orth_assoc X.q M.q M'.q)
  have step2 : Isometric (FMG.orth (FMG.orth X M) M').q
      (FMG.orth (FMG.orth Y N) M').q :=
    isometric_orth_congr hiso1 (Isometric.refl M'.q)
  have step3 : Isometric (FMG.orth (FMG.orth Y N) M').q
      (FMG.orth (FMG.orth Y M') N).q :=
    isometric_swap_second Y.q N.q M'.q
  have step4 : Isometric (FMG.orth (FMG.orth Y M') N).q
      (FMG.orth (FMG.orth Z N') N).q :=
    isometric_orth_congr hiso2 (Isometric.refl N.q)
  have step5 : Isometric (FMG.orth (FMG.orth Z N') N).q
      (FMG.orth Z (FMG.orth N' N)).q :=
    isometric_orth_assoc Z.q N'.q N.q
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

def wittSetoid : Setoid FMG where
  r := WittEquiv
  iseqv := ⟨wittEquiv_refl, fun h => wittEquiv_symm h, fun h1 h2 => wittEquiv_trans h1 h2⟩

abbrev WittClass := Quotient wittSetoid

lemma tau_wittEquiv (X Y : FMG) (h : WittEquiv X Y) : tau X.q = tau Y.q := by
  obtain ⟨M, N, hM, hN, hiso⟩ := h
  obtain ⟨e, he⟩ := hiso
  have hcard := tau_congr e he
  have h1 : tau (FMG.orth X M).q = tau X.q * tau M.q := tau_orth X.q M.q
  have h2 : tau (FMG.orth Y N).q = tau Y.q * tau N.q := tau_orth Y.q N.q
  have hM1 : tau M.q = 1 := tau_eq_one_of_metabolic M.hq hM
  have hN1 : tau N.q = 1 := tau_eq_one_of_metabolic N.hq hN
  rw [h1, hM1, mul_one] at hcard
  rw [h2, hN1, mul_one] at hcard
  exact hcard.symm

lemma tau3_wittEquiv (X Y : FMG) (h : WittEquiv X Y) : tau3 X.q = tau3 Y.q := by
  obtain ⟨M, N, hM, hN, hiso⟩ := h
  obtain ⟨e, he⟩ := hiso
  have hcard := tau3_congr e he
  have h1 : tau3 (FMG.orth X M).q = tau3 X.q * tau3 M.q :=
    tau3_orth (q := X.q) (r := M.q)
  have h2 : tau3 (FMG.orth Y N).q = tau3 Y.q * tau3 N.q :=
    tau3_orth (q := Y.q) (r := N.q)
  have hM1 : tau3 M.q = 1 := tau3_eq_one_of_metabolic M.hq hM
  have hN1 : tau3 N.q = 1 := tau3_eq_one_of_metabolic N.hq hN
  rw [h1, hM1, mul_one] at hcard
  rw [h2, hN1, mul_one] at hcard
  exact hcard.symm

lemma wittEquiv_zero_of_metabolic {X : FMG} (h : Metabolic X.q) : WittEquiv X FMG.zero :=
  ⟨FMG.zero, X, FMG.metabolic_zero, h, isometric_orth_comm X.q FMG.zero.q⟩

theorem wittEquiv_A0pow_four : WittEquiv (FMG.A0powFMG 4) FMG.zero :=
  wittEquiv_zero_of_metabolic metabolic_A0pow4

theorem tau3_FMG_zero : tau3 (FMG.zero.q) = 1 := by
  change tau3 (fun _ : PUnit => (0 : QZ)) = 1
  unfold tau3 prim3Form
  have hq0 : IsQuadraticForm (fun _ : PUnit => (0 : QZ)) := by
    refine ⟨by simp, by intro x; simp, by intro x y z; simp [polar],
      by intro x y z; simp [polar]⟩
  haveI : Subsingleton (AddCommGroup.primaryComponent PUnit 3) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    exact Subsingleton.elim x.1 y.1
  exact tau_eq_one_of_subsingleton (isQuadraticForm_primaryComponent hq0 3)

theorem not_wittEquiv_A0pow_zero {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    ¬ WittEquiv (FMG.A0powFMG k) FMG.zero := by
  intro h
  have ht := tau3_wittEquiv _ _ h
  change tau3 (A0pow k) = tau3 FMG.zero.q at ht
  rw [tau3_A0pow, tau3_FMG_zero] at ht
  have h1ne : (-Complex.I) ^ 1 ≠ (1 : ℂ) := by
    intro hh; have := congrArg Complex.re hh; norm_num at this
  have h2ne : (-Complex.I) ^ 2 ≠ (1 : ℂ) := by
    intro hh; have := congrArg Complex.re hh; norm_num [Complex.I_sq] at this
  have h3ne : (-Complex.I) ^ 3 ≠ (1 : ℂ) := by
    intro hh; have := congrArg Complex.im hh; norm_num [pow_succ, Complex.I_sq] at this
  interval_cases k
  · exact h1ne ht
  · exact h2ne ht
  · exact h3ne ht

theorem wittEquiv_A0pow_iff {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    WittEquiv (FMG.A0powFMG i) (FMG.A0powFMG j) ↔ i = j := by
  constructor
  · intro h
    have ht := tau3_wittEquiv _ _ h
    change tau3 (A0pow i) = tau3 (A0pow j) at ht
    rw [tau3_A0pow, tau3_A0pow] at ht
    interval_cases i <;> interval_cases j <;>
      first | rfl | (exfalso; norm_num [pow_succ, Complex.I_sq, Complex.ext_iff] at ht)
  · intro h
    rw [h]
    exact wittEquiv_refl _

theorem nine_witt_classes :
    ∃ f : Fin 9 → WittClass, Function.Injective f := by
  classical
  let f : Fin 9 → WittClass := fun i =>
    if h : (i : ℕ) < 8 then Quotient.mk wittSetoid (FMG.C1powFMG i)
    else Quotient.mk wittSetoid (FMG.A0powFMG 1)
  refine ⟨f, ?_⟩
  intro i j hij
  by_cases hi : (i : ℕ) < 8 <;> by_cases hj : (j : ℕ) < 8
  · simp only [f, dif_pos hi, dif_pos hj] at hij
    have h := Quotient.exact hij
    have ht := tau_wittEquiv _ _ h
    change tau (C1pow (i : ℕ)) = tau (C1pow (j : ℕ)) at ht
    exact Fin.ext (tau_C1pow_inj hi hj ht)
  · simp only [f, dif_pos hi, dif_neg hj] at hij
    have h := Quotient.exact hij
    have ht := tau3_wittEquiv _ _ h
    have h1 : tau3 (FMG.C1powFMG i).q = 1 := by
      change tau3 (C1pow (i : ℕ)) = 1
      exact tau3_C1pow (i : ℕ)
    have h2 : tau3 (FMG.A0powFMG 1).q = -Complex.I := by
      change tau3 (A0pow 1) = -Complex.I
      rw [tau3_A0pow]
      norm_num
    rw [h1, h2] at ht
    exfalso
    have him := congrArg Complex.im ht
    norm_num at him
  · simp only [f, dif_neg hi, dif_pos hj] at hij
    have h := Quotient.exact hij.symm
    have ht := tau3_wittEquiv _ _ h
    have h1 : tau3 (FMG.C1powFMG j).q = 1 := by
      change tau3 (C1pow (j : ℕ)) = 1
      exact tau3_C1pow (j : ℕ)
    have h2 : tau3 (FMG.A0powFMG 1).q = -Complex.I := by
      change tau3 (A0pow 1) = -Complex.I
      rw [tau3_A0pow]
      norm_num
    rw [h1, h2] at ht
    exfalso
    have him := congrArg Complex.im ht
    norm_num at him
  · simp only [f, dif_neg hi, dif_neg hj] at hij
    have hi8 : i.val = 8 := by omega
    have hj8 : j.val = 8 := by omega
    exact Fin.ext (by rw [hi8, hj8])

theorem phase_not_injective_on_witt :
    ∃ X Y : FMG, tau X.q = tau Y.q ∧ ¬ WittEquiv X Y := by
  refine ⟨FMG.A0powFMG 1, FMG.zero, ?_, ?_⟩
  · have h1 : tau (FMG.A0powFMG 1).q = 1 := by
      change tau (sumForm (ι := Fin 1) qA0) = 1
      rw [tau_sumForm (ι := Fin 1) (q := qA0), Fintype.card_fin, tau_qA0]
      simp
    have h2 : tau (FMG.zero.q) = 1 := by
      change tau (fun _ : PUnit => (0 : QZ)) = 1
      haveI : Subsingleton PUnit := inferInstance
      exact tau_eq_one_of_subsingleton (by
        refine ⟨by simp, by intro x; simp, by intro x y z; simp [polar],
          by intro x y z; simp [polar]⟩)
    rw [h1, h2]
  · exact not_wittEquiv_A0pow_zero (k := 1) (by norm_num) (by norm_num)

/-- The remaining clauses of Proposition N: the Witt class of `A₀` has order `4`,
the Witt group has more than `8` elements, and `c` is not injective on it. -/
theorem propN_remaining :
    WittEquiv (FMG.A0powFMG 4) FMG.zero ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ¬ WittEquiv (FMG.A0powFMG k) FMG.zero) ∧
      (∃ f : Fin 9 → WittClass, Function.Injective f) ∧
      (∃ X Y : FMG, tau X.q = tau Y.q ∧ ¬ WittEquiv X Y) :=
  ⟨wittEquiv_A0pow_four, fun k h1 h2 => not_wittEquiv_A0pow_zero h1 h2,
    nine_witt_classes, phase_not_injective_on_witt⟩

end WittGroup

end PaperA

#print axioms PaperA.isFiniteMetricGroup_primaryComponent
#print axioms PaperA.tau3_orth
#print axioms PaperA.tau3_eq_one_of_metabolic
#print axioms PaperA.tau3_C1pow
#print axioms PaperA.tau3_A0pow
#print axioms PaperA.metabolic_C1pow8
#print axioms PaperA.metabolic_q3pow4
#print axioms PaperA.metabolic_A0pow4
#print axioms PaperA.wittEquiv_A0pow_four
#print axioms PaperA.not_wittEquiv_A0pow_zero
#print axioms PaperA.nine_witt_classes
#print axioms PaperA.phase_not_injective_on_witt
#print axioms PaperA.propN_remaining
