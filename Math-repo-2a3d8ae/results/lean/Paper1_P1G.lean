/-
  Paper 1, §5 ("All Z_2^T structures on centres"):

  * Proposition 5.1 (BrPic torsor reduction): group-theoretic core of the coset
    reduction and the swap-type fixed-subgroup computation.
  * Theorem 5.2 (pointed centres): counting zero-sum fixed tuples in terms of
    |K_σ|; the signature multiset formula.
  * Theorem 5.3 (odd order is blind): decomposition M = K ⊕ K_- for an
    anti-isometry involution on a finite metric group of odd order, isotropy of
    K and K_-, and |K|^2 = |M|; application to the centre (A × A, q ⊕ (-q)).
  * Theorem 5.4 (2-primary census): the general swap-type clause
    |Fix(τ_0 (α^{-1} ⊠ α))| = |A|; explicit exotic |K|=8 witnesses for
    q_hyp and q_ch; the preserve-type separation for Z_2^2 (exact block-diagonal
    classification, no preserve-type anti-involution for q_ch, |K|=16 identity
    for q_hyp, preserve-type |K| in {4,8,16}); the full numerical census itself
    is recorded as a computational certificate (see REPORT.md), not as a Lean
    proof.

  Standalone file: `import Mathlib` only.  Core definitions (`QZ`, `polar`,
  `IsQuadraticForm`, `IsNonDegenerate`, `IsFiniteMetricGroup`) follow
  `results/lean/PaperA_Core.lean` verbatim.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace Paper1

/-! ## Value group and quadratic forms (from `PaperA_Core.lean`) -/

/-- The value group of a quadratic form: `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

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

/-- The additive character `b(x, ·)` attached to a fixed `x`. -/
def polarHom (q : A → QZ) (h : IsQuadraticForm q) (x : A) : A →+ QZ where
  toFun := fun y => polar q x y
  map_zero' := h.polar_zero_right x
  map_add' := h.polar_add_right x

end Quadratic

/-! ## Cardinality of the character group `Hom(A, QZ)` -/

/-- `QZ = ℝ/ℤ` is additively equivalent to (the additive group of) the unit circle. -/
noncomputable def qzEquivCircle : QZ ≃+ Additive Circle where
  toFun x := Additive.ofMul ((AddCircle.homeomorphCircle (T := 1) one_ne_zero) x)
  invFun y := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm (Additive.toMul y)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    apply Additive.toMul.injective
    simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

/-- Postcomposition with `QZ ≃+ Additive Circle`. -/
noncomputable def postCompQZ (A : Type*) [AddCommGroup A] :
    (A →+ QZ) ≃+ (A →+ Additive Circle) where
  toFun f := (qzEquivCircle : QZ →+ Additive Circle).comp f
  invFun g := (qzEquivCircle.symm : Additive Circle →+ QZ).comp g
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_add' f g := by ext x; simp

/-- Additive homomorphisms `A →+ QZ` are additively equivalent to `Circle`-valued
additive characters of `A`. -/
noncomputable def homQZEquivAddChar (A : Type*) [AddCommGroup A] :
    (A →+ QZ) ≃ AddChar A Circle :=
  (postCompQZ A).toEquiv.trans <|
    ((AddChar.toAddMonoidAddEquiv (A := A) (M := Circle)).symm.toEquiv).trans
      (Additive.toMul (α := AddChar A Circle))

/-- **Character-group cardinality**: `|Hom(A, ℝ/ℤ)| = |A|` for a finite abelian group `A`. -/
theorem card_hom_qz (A : Type*) [AddCommGroup A] [Fintype A] :
    Nat.card (A →+ QZ) = Nat.card A := by
  classical
  rw [Nat.card_congr (homQZEquivAddChar A)]
  rw [Nat.card_congr (AddChar.circleEquivComplex (α := A)).toEquiv]
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]

/-- Homomorphisms from a finite abelian group into `QZ` form a finite type. -/
noncomputable instance homQZFinite (A : Type*) [AddCommGroup A] [Finite A] :
    Finite (A →+ QZ) := by
  classical
  let e : (A →+ QZ) ≃ AddChar A ℂ :=
    (homQZEquivAddChar A).trans (AddChar.circleEquivComplex (α := A)).toEquiv
  exact (Equiv.finite_iff e).mpr inferInstance

/-! ## An elementary odd-order lemma -/

/-- If `2 • x = 0` and `n • x = 0` with `n` odd, then `x = 0`. -/
lemma eq_zero_of_two_nsmul_eq_zero_and_odd {G : Type*} [AddCommGroup G]
    (x : G) {n : ℕ} (hn : Odd n) (hnx : n • x = 0) (h2 : (2 : ℕ) • x = 0) : x = 0 := by
  rcases hn with ⟨k, rfl⟩
  have h : (2 * k + 1) • x = x := by
    rw [add_nsmul, mul_nsmul, one_nsmul, h2, nsmul_zero, zero_add]
  exact h.symm.trans hnx

/-! ## Fixed and anti-fixed subgroups of an involution -/

section Involution

variable {M : Type*} [AddCommGroup M]

/-- The doubling endomorphism `x ↦ x + x`. -/
def dblHom (M : Type*) [AddCommGroup M] : M →+ M where
  toFun x := x + x
  map_zero' := by simp
  map_add' x y := by abel

@[simp] lemma dblHom_apply (x : M) : dblHom M x = x + x := rfl

/-- Fixed subgroup `K = ker(σ - 1)` of an additive equivalence `σ`. -/
def fixSubgroup (σ : M ≃+ M) : AddSubgroup M where
  carrier := {x | σ x = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show σ (x + y) = x + y
    rw [map_add, hx, hy]
  neg_mem' := by
    intro x hx
    show σ (-x) = -x
    rw [map_neg, hx]

/-- Anti-fixed subgroup `K_- = ker(σ + 1)` of an additive equivalence `σ`. -/
def antiFixSubgroup (σ : M ≃+ M) : AddSubgroup M where
  carrier := {x | σ x = -x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show σ (x + y) = -(x + y)
    rw [map_add, hx, hy]
    abel
  neg_mem' := by
    intro x hx
    show σ (-x) = -(-x)
    rw [map_neg, hx]

@[simp] lemma mem_fixSubgroup {σ : M ≃+ M} {x : M} :
    x ∈ fixSubgroup σ ↔ σ x = x := Iff.rfl

@[simp] lemma mem_antiFixSubgroup {σ : M ≃+ M} {x : M} :
    x ∈ antiFixSubgroup σ ↔ σ x = -x := Iff.rfl

end Involution

/-! ## Theorem 5.3: odd order is blind to chirality -/

section OddOrder

variable {M : Type*} [AddCommGroup M] [Fintype M]

/-- **Theorem 5.3 (odd order decomposition).**
Let `(M, q)` be a finite metric group of odd order and let `σ` be an
anti-isometry involution (`q (σ x) = -q x`, `σ² = 1`).  Then
`M = K ⊕ K_-` with `K = ker(σ - 1)`, `K_- = ker(σ + 1)`, both `K` and `K_-`
are isotropic for `q` and its polar form, and `|K|² = |M|`. -/
theorem theorem_5_3_odd_order
    (q : M → QZ) (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    (σ : M ≃+ M) (hσ2 : ∀ x, σ (σ x) = x) (hanti : ∀ x, q (σ x) = -q x)
    (hodd : Odd (Fintype.card M)) :
    (∀ x ∈ fixSubgroup σ, q x = 0) ∧
    (∀ x ∈ antiFixSubgroup σ, q x = 0) ∧
    (∀ x ∈ fixSubgroup σ, ∀ y ∈ fixSubgroup σ, polar q x y = 0) ∧
    (∀ x ∈ antiFixSubgroup σ, ∀ y ∈ antiFixSubgroup σ, polar q x y = 0) ∧
    Nat.card (fixSubgroup σ) * Nat.card (antiFixSubgroup σ) = Fintype.card M ∧
    (Nat.card (fixSubgroup σ)) ^ 2 = Fintype.card M ∧
    Nat.card (antiFixSubgroup σ) = Nat.card (fixSubgroup σ) ∧
    fixSubgroup σ ⊓ antiFixSubgroup σ = ⊥ ∧
    fixSubgroup σ ⊔ antiFixSubgroup σ = ⊤ := by
  classical
  -- Doubling is bijective because the order is odd.
  have hdbl_inj : Function.Injective (dblHom M) := by
    intro x y hxy
    have hxy' : x + x = y + y := by simpa [dblHom] using hxy
    have h2 : (2 : ℕ) • (x - y) = 0 := by
      rw [two_nsmul]
      calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
        _ = 0 := by rw [hxy', sub_self]
    have hcard : Fintype.card M • (x - y) = 0 := card_nsmul_eq_zero
    exact sub_eq_zero.mp (eq_zero_of_two_nsmul_eq_zero_and_odd (x - y) hodd hcard h2)
  have hdbl : Function.Bijective (dblHom M) :=
    ⟨hdbl_inj, (Finite.injective_iff_surjective).mp hdbl_inj⟩
  let dblEquiv : M ≃+ M := AddEquiv.ofBijective (dblHom M) hdbl
  let halve : M → M := fun y => dblEquiv.symm y
  have hhalve : ∀ y : M, halve y + halve y = y := by
    intro y
    have h := dblEquiv.apply_symm_apply y
    change dblEquiv (dblEquiv.symm y) = y at h
    exact h
  let projFix : M → M := fun x => halve (x + σ x)
  let projAnti : M → M := fun x => x - projFix x
  have hprojFix_mem : ∀ x, projFix x ∈ fixSubgroup σ := by
    intro x
    rw [mem_fixSubgroup]
    apply hdbl_inj
    change σ (projFix x) + σ (projFix x) = projFix x + projFix x
    rw [← map_add]
    rw [show projFix x + projFix x = x + σ x from hhalve (x + σ x)]
    rw [map_add, hσ2 x]
    exact add_comm (σ x) x
  have hprojAnti_mem : ∀ x, projAnti x ∈ antiFixSubgroup σ := by
    intro x
    rw [mem_antiFixSubgroup]
    change σ (x - projFix x) = -(x - projFix x)
    apply hdbl_inj
    change σ (x - projFix x) + σ (x - projFix x) =
      -(x - projFix x) + -(x - projFix x)
    have hp : σ (projFix x) = projFix x := hprojFix_mem x
    have h2p : projFix x + projFix x = x + σ x := hhalve (x + σ x)
    have hkey : σ x - projFix x = projFix x - x := by
      calc σ x - projFix x = (projFix x + projFix x) - x - projFix x := by
            rw [h2p]; abel
        _ = projFix x - x := by abel
    calc σ (x - projFix x) + σ (x - projFix x)
        = (σ x - projFix x) + (σ x - projFix x) := by
          rw [map_sub, hp]
      _ = (projFix x - x) + (projFix x - x) := by rw [hkey]
      _ = -(x - projFix x) + -(x - projFix x) := by abel
  have hdecomp : ∀ x, x = projFix x + projAnti x := by
    intro x; simp only [projAnti]; abel
  -- Intersection of K and K_- is zero.
  have hinter : ∀ x : M, x ∈ fixSubgroup σ → x ∈ antiFixSubgroup σ → x = 0 := by
    intro x hx hx'
    have h1 : σ x = x := hx
    have h2 : σ x = -x := hx'
    have hxeq : x = -x := by
      calc x = σ x := h1.symm
        _ = -x := h2
    have h3 : (2 : ℕ) • x = 0 := by
      rw [two_nsmul]
      exact eq_neg_iff_add_eq_zero.mp hxeq
    have hcard : Fintype.card M • x = 0 := card_nsmul_eq_zero
    exact eq_zero_of_two_nsmul_eq_zero_and_odd x hodd hcard h3
  -- The addition map K × K_- → M is bijective.
  have hadd_inj : Function.Injective
      (fun p : fixSubgroup σ × antiFixSubgroup σ => (p.1 : M) + (p.2 : M)) := by
    intro p q hpq
    have hpq' : (p.1 : M) + p.2 = q.1 + q.2 := hpq
    have hmemK : (p.1 : M) - q.1 ∈ fixSubgroup σ :=
      (fixSubgroup σ).sub_mem p.1.2 q.1.2
    have hmemA : (q.2 : M) - p.2 ∈ antiFixSubgroup σ :=
      (antiFixSubgroup σ).sub_mem q.2.2 p.2.2
    have heq : (p.1 : M) - q.1 = (q.2 : M) - p.2 := by
      calc (p.1 : M) - q.1 = (p.1 + p.2) - (q.1 + p.2) := by abel
        _ = (q.1 + q.2) - (q.1 + p.2) := by rw [hpq']
        _ = q.2 - p.2 := by abel
    have hzero : (p.1 : M) - q.1 = 0 :=
      hinter _ hmemK (by rw [heq]; exact hmemA)
    have hp1 : (p.1 : M) = q.1 := sub_eq_zero.mp hzero
    have hp2 : (p.2 : M) = q.2 := by
      have h := hpq'
      rw [hp1] at h
      exact add_left_cancel h
    exact Prod.ext (Subtype.ext hp1) (Subtype.ext hp2)
  have hadd_surj : Function.Surjective
      (fun p : fixSubgroup σ × antiFixSubgroup σ => (p.1 : M) + (p.2 : M)) := by
    intro x
    refine ⟨(⟨projFix x, hprojFix_mem x⟩, ⟨projAnti x, hprojAnti_mem x⟩), ?_⟩
    show projFix x + projAnti x = x
    exact (hdecomp x).symm
  have hcard_prod : Nat.card M =
      Nat.card (fixSubgroup σ) * Nat.card (antiFixSubgroup σ) := by
    let e : (fixSubgroup σ × antiFixSubgroup σ) ≃ M :=
      Equiv.ofBijective _ ⟨hadd_inj, hadd_surj⟩
    calc Nat.card M = Nat.card (fixSubgroup σ × antiFixSubgroup σ) :=
          (Nat.card_congr e).symm
      _ = Nat.card (fixSubgroup σ) * Nat.card (antiFixSubgroup σ) := by
          rw [Nat.card_prod]
  -- Isotropy of K.
  have hfix_iso : ∀ x ∈ fixSubgroup σ, q x = 0 := by
    intro x hx
    have hσx : σ x = x := hx
    have h2 : (2 : ℕ) • q x = 0 := by
      rw [two_nsmul]
      have h : q x = -q x := by
        calc q x = q (σ x) := by rw [hσx]
          _ = -q x := hanti x
      exact eq_neg_iff_add_eq_zero.mp h
    have hcard : Fintype.card M • x = 0 := card_nsmul_eq_zero
    have hquad := hq.quad_nsmul (Fintype.card M) x
    rw [hcard, hq.map_zero] at hquad
    have hsq : (Fintype.card M) ^ 2 • q x = 0 := hquad.symm
    have hodd2 : Odd ((Fintype.card M) ^ 2) := by
      rcases hodd with ⟨k, hk⟩
      refine ⟨2 * k ^ 2 + 2 * k, ?_⟩
      rw [hk]; ring
    exact eq_zero_of_two_nsmul_eq_zero_and_odd (q x) hodd2 hsq h2
  -- Isotropy of K_-.
  have hanti_iso : ∀ x ∈ antiFixSubgroup σ, q x = 0 := by
    intro x hx
    have hσx : σ x = -x := hx
    have h2 : (2 : ℕ) • q x = 0 := by
      rw [two_nsmul]
      have h : q x = -q x := by
        calc q x = q (-x) := (hq.map_neg x).symm
          _ = q (σ x) := by rw [hσx]
          _ = -q x := hanti x
      exact eq_neg_iff_add_eq_zero.mp h
    have hcard : Fintype.card M • x = 0 := card_nsmul_eq_zero
    have hquad := hq.quad_nsmul (Fintype.card M) x
    rw [hcard, hq.map_zero] at hquad
    have hsq : (Fintype.card M) ^ 2 • q x = 0 := hquad.symm
    have hodd2 : Odd ((Fintype.card M) ^ 2) := by
      rcases hodd with ⟨k, hk⟩
      refine ⟨2 * k ^ 2 + 2 * k, ?_⟩
      rw [hk]; ring
    exact eq_zero_of_two_nsmul_eq_zero_and_odd (q x) hodd2 hsq h2
  have hfix_polar : ∀ x ∈ fixSubgroup σ, ∀ y ∈ fixSubgroup σ, polar q x y = 0 := by
    intro x hx y hy
    have hxy : x + y ∈ fixSubgroup σ := (fixSubgroup σ).add_mem hx hy
    simp only [polar]
    rw [hfix_iso (x + y) hxy, hfix_iso x hx, hfix_iso y hy]
    simp
  have hanti_polar : ∀ x ∈ antiFixSubgroup σ, ∀ y ∈ antiFixSubgroup σ,
      polar q x y = 0 := by
    intro x hx y hy
    have hxy : x + y ∈ antiFixSubgroup σ := (antiFixSubgroup σ).add_mem hx hy
    simp only [polar]
    rw [hanti_iso (x + y) hxy, hanti_iso x hx, hanti_iso y hy]
    simp
  -- Cardinality bound from the perfect pairing K × K_- → QZ.
  have hle : Nat.card (fixSubgroup σ) ≤ Nat.card (antiFixSubgroup σ) := by
    classical
    let Φ : fixSubgroup σ → (antiFixSubgroup σ →+ QZ) := fun k =>
      { toFun := fun l => polar q (k : M) (l : M)
        map_zero' := hq.polar_zero_right _
        map_add' := fun l1 l2 => hq.polar_add_right _ _ _ }
    have hΦinj : Function.Injective Φ := by
      intro k1 k2 hk
      apply Subtype.ext
      let d : M := (k1 : M) - (k2 : M)
      have hdK : d ∈ fixSubgroup σ := (fixSubgroup σ).sub_mem k1.2 k2.2
      have hdzero : ∀ m : M, polar q d m = 0 := by
        intro m
        have hm : m = projFix m + projAnti m := hdecomp m
        rw [hm]
        have h1 : polar q d (projFix m) = 0 :=
          hfix_polar d hdK (projFix m) (hprojFix_mem m)
        have h2 : polar q d (projAnti m) = 0 := by
          have hk' : polar q (k1 : M) (projAnti m) =
              polar q (k2 : M) (projAnti m) :=
            congrFun (congrArg DFunLike.coe hk) ⟨projAnti m, hprojAnti_mem m⟩
          have hsub : polar q d (projAnti m) =
              polar q (k1 : M) (projAnti m) - polar q (k2 : M) (projAnti m) := by
            have hlin := hq.polar_add_left (k1 : M) (-(k2 : M)) (projAnti m)
            have hneg := hq.polar_neg_left (k2 : M) (projAnti m)
            simp only [d, sub_eq_add_neg]
            rw [hlin, hneg]
          rw [hsub, hk']
          abel
        rw [hq.polar_add_right, h1, h2, add_zero]
      have hdd : d = 0 := hnd d hdzero
      exact sub_eq_zero.mp hdd
    calc Nat.card (fixSubgroup σ) ≤ Nat.card (antiFixSubgroup σ →+ QZ) :=
          Nat.card_le_card_of_injective Φ hΦinj
      _ = Nat.card (antiFixSubgroup σ) := card_hom_qz _
  have hle' : Nat.card (antiFixSubgroup σ) ≤ Nat.card (fixSubgroup σ) := by
    classical
    let Ψ : antiFixSubgroup σ → (fixSubgroup σ →+ QZ) := fun l =>
      { toFun := fun k => polar q (k : M) (l : M)
        map_zero' := hq.polar_zero_left _
        map_add' := fun k1 k2 => hq.polar_add_left _ _ _ }
    have hΨinj : Function.Injective Ψ := by
      intro l1 l2 hl
      apply Subtype.ext
      let d : M := (l1 : M) - (l2 : M)
      have hdA : d ∈ antiFixSubgroup σ := (antiFixSubgroup σ).sub_mem l1.2 l2.2
      have hdzero : ∀ m : M, polar q d m = 0 := by
        intro m
        have hm : m = projFix m + projAnti m := hdecomp m
        rw [hm]
        have h1 : polar q d (projFix m) = 0 := by
          rw [hq.polar_symm]
          have hl' : polar q (projFix m) (l1 : M) =
              polar q (projFix m) (l2 : M) :=
            congrFun (congrArg DFunLike.coe hl) ⟨projFix m, hprojFix_mem m⟩
          have hsub : polar q (projFix m) d =
              polar q (projFix m) (l1 : M) - polar q (projFix m) (l2 : M) := by
            have hlin := hq.polar_add_right (projFix m) (l1 : M) (-(l2 : M))
            have hneg := hq.polar_neg_right (projFix m) (l2 : M)
            simp only [d, sub_eq_add_neg]
            rw [hlin, hneg]
          rw [hsub, hl']
          abel
        have h2 : polar q d (projAnti m) = 0 :=
          hanti_polar d hdA (projAnti m) (hprojAnti_mem m)
        rw [hq.polar_add_right, h1, h2, add_zero]
      have hdd : d = 0 := hnd d hdzero
      exact sub_eq_zero.mp hdd
    calc Nat.card (antiFixSubgroup σ) ≤ Nat.card (fixSubgroup σ →+ QZ) :=
          Nat.card_le_card_of_injective Ψ hΨinj
      _ = Nat.card (fixSubgroup σ) := card_hom_qz _
  have heqcard : Nat.card (antiFixSubgroup σ) = Nat.card (fixSubgroup σ) :=
    le_antisymm hle' hle
  have hcardN : Nat.card (fixSubgroup σ) * Nat.card (antiFixSubgroup σ) =
      Fintype.card M := by
    rw [← Nat.card_eq_fintype_card, ← hcard_prod]
  have hsquare : (Nat.card (fixSubgroup σ)) ^ 2 = Fintype.card M := by
    rw [← hcardN, heqcard, sq]
  have hcompl_inf : fixSubgroup σ ⊓ antiFixSubgroup σ = ⊥ := by
    ext x
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
    exact ⟨fun h => hinter x h.1 h.2, fun h => by simp [h]⟩
  have hcompl_sup : fixSubgroup σ ⊔ antiFixSubgroup σ = ⊤ := by
    ext x
    simp only [AddSubgroup.mem_sup, AddSubgroup.mem_top, iff_true]
    exact ⟨projFix x, hprojFix_mem x, projAnti x, hprojAnti_mem x, (hdecomp x).symm⟩
  exact ⟨hfix_iso, hanti_iso, hfix_polar, hanti_polar,
    hcardN, hsquare, heqcard, hcompl_inf, hcompl_sup⟩

/-- The hyperbolic double (centre form) `Q((x,y)) = q(x) - q(y)` on `A × A`. -/
def centreForm {A : Type*} [AddCommGroup A] (q : A → QZ) : A × A → QZ :=
  fun p => q p.1 - q p.2

lemma polar_centreForm {A : Type*} [AddCommGroup A] (q : A → QZ) (p p' : A × A) :
    polar (centreForm q) p p' = polar q p.1 p'.1 - polar q p.2 p'.2 := by
  simp only [polar, centreForm, Prod.fst_add, Prod.snd_add]
  abel

lemma isQuadraticForm_centreForm {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) : IsQuadraticForm (centreForm q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [centreForm, hq.map_zero]
  · intro p
    simp [centreForm, hq.map_neg]
  · intro p q' r
    rw [polar_centreForm, polar_centreForm, polar_centreForm]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [hq.polar_add_left p.1 q'.1 r.1, hq.polar_add_left p.2 q'.2 r.2]
    abel
  · intro p q' r
    rw [polar_centreForm, polar_centreForm, polar_centreForm]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [hq.polar_add_right p.1 q'.1 r.1, hq.polar_add_right p.2 q'.2 r.2]
    abel

lemma isNonDegenerate_centreForm {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q) :
    IsNonDegenerate (centreForm q) := by
  intro p hp
  apply Prod.ext
  · apply hnd p.1
    intro y
    have h := hp (y, 0)
    rw [polar_centreForm] at h
    simpa [hq.polar_zero_right] using h
  · apply hnd p.2
    intro y
    have h := hp (0, y)
    rw [polar_centreForm] at h
    simp only [hq.polar_zero_right, zero_sub, neg_eq_zero] at h
    exact h

/-- **Theorem 5.3, centre corollary.**  For a pointed category `(A, q)` with `|A|` odd,
every anti-isometry involution of the centre `(A × A, q ⊕ (-q))` has fixed subgroup
of order `|A|`. -/
theorem theorem_5_3_centre_odd {A : Type*} [AddCommGroup A] [Fintype A]
    (q : A → QZ) (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    (hodd : Odd (Fintype.card A))
    (σ : (A × A) ≃+ (A × A)) (hσ2 : ∀ x, σ (σ x) = x)
    (hanti : ∀ x, centreForm q (σ x) = -centreForm q x) :
    Nat.card (fixSubgroup σ) = Fintype.card A ∧
    (Nat.card (fixSubgroup σ)) ^ 2 = Fintype.card (A × A) := by
  classical
  have hqQ := isQuadraticForm_centreForm hq
  have hndQ := isNonDegenerate_centreForm hq hnd
  have hcardA : Odd (Fintype.card (A × A)) := by
    rw [Fintype.card_prod]
    rcases hodd with ⟨k, hk⟩
    refine ⟨2 * k ^ 2 + 2 * k, ?_⟩
    rw [hk]; ring
  obtain ⟨_, _, _, _, _, hsquare, _, _, _⟩ :=
    theorem_5_3_odd_order (centreForm q) hqQ hndQ σ hσ2 hanti hcardA
  have hsqA : (Nat.card (fixSubgroup σ)) ^ 2 = (Fintype.card A) ^ 2 := by
    rw [hsquare, Fintype.card_prod]
    ring
  have heq : Nat.card (fixSubgroup σ) = Fintype.card A :=
    Nat.pow_left_injective (n := 2) (by norm_num) hsqA
  exact ⟨heq, hsquare⟩

end OddOrder

/-! ## Theorem 5.2: pointed centres and the signature multiset -/

section PointedCentre

variable {M : Type*} [AddCommGroup M] [Fintype M] [DecidableEq M]

/-- Bijection between zero-sum fixed `(m+1)`-tuples and arbitrary `m`-tuples in `K_σ`. -/
noncomputable def zeroSumTupleEquiv (σ : M ≃+ M) (m : ℕ) :
    {x : Fin (m + 1) → M // (∀ i, σ (x i) = x i) ∧ ∑ i, x i = 0} ≃
      (Fin m → fixSubgroup σ) where
  toFun x j := ⟨x.1 j.succ, x.2.1 j.succ⟩
  invFun y :=
    ⟨Fin.cons (-(∑ j : Fin m, (y j : M))) (fun j => (y j : M)), by
      constructor
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          rw [map_neg, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (y j).2
        · intro j
          simp only [Fin.cons_succ]
          exact (y j).2
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact neg_add_cancel _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      have hsum : x.1 0 + ∑ j : Fin m, x.1 j.succ = 0 := by
        simpa [Fin.sum_univ_succ] using x.2.2
      exact (eq_neg_of_add_eq_zero_left hsum).symm
    · intro j
      rfl
  right_inv y := by
    funext j
    rfl

/-- Number of fixed zero-sum tuples of length `n ≥ 1` is `|K_σ|^{n-1}`. -/
theorem theorem_5_2_zeroSumTupleCount (σ : M ≃+ M) (m : ℕ) :
    (Finset.univ.filter (fun x : Fin (m + 1) → M =>
      (∀ i, σ (x i) = x i) ∧ ∑ i, x i = 0)).card =
      (Nat.card (fixSubgroup σ)) ^ m := by
  classical
  haveI : Fintype (fixSubgroup σ) := inferInstance
  have hcard := Fintype.card_congr (zeroSumTupleEquiv σ m)
  rw [Fintype.card_subtype] at hcard
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

/-- Signature assigned to a fixed tuple in the pointed model: `(1,0)` when the
sum vanishes (`dim V = 1`, `U = +id`) and `(0,0)` otherwise. -/
def fixedTupleSignature {n : ℕ} (x : Fin n → M) : ℕ × ℕ :=
  if (∑ i, x i) = 0 then (1, 0) else (0, 0)

@[simp] lemma fixedTupleSignature_eq_one_zero_iff {n : ℕ} (x : Fin n → M) :
    fixedTupleSignature x = (1, 0) ↔ ∑ i, x i = 0 := by
  unfold fixedTupleSignature
  split_ifs with h <;> simp [h]

@[simp] lemma fixedTupleSignature_eq_zero_zero_iff {n : ℕ} (x : Fin n → M) :
    fixedTupleSignature x = (0, 0) ↔ ∑ i, x i ≠ 0 := by
  unfold fixedTupleSignature
  split_ifs with h <;> simp [h]

/-- Dimension of the fixed-tuple space in the strict pointed model `Vec_M^Q`:
`1` iff the tuple sums to `0`, else `0`. -/
def fixedTupleDim {n : ℕ} (x : Fin n → M) : ℕ :=
  if (∑ i, x i) = 0 then 1 else 0

lemma fixedTupleDim_eq_one_iff {n : ℕ} (x : Fin n → M) :
    fixedTupleDim x = 1 ↔ ∑ i, x i = 0 := by
  unfold fixedTupleDim
  split_ifs with h <;> simp [h]

/-- The operator `U` is `+id` on a one-dimensional zero-sum tuple space (this is the
scalar input whose cohomological proof is recorded as a gap in REPORT.md). -/
def fixedTupleTrace {n : ℕ} (x : Fin n → M) : ℤ :=
  if (∑ i, x i) = 0 then 1 else 0

/-- **Theorem 5.2 (signature multiset).**  For an anti-isometry involution `σ` on a
finite metric group `(M, q)` and every `n ≥ 1`, the fixed `n`-tuples carry
`|K_σ|^{n-1}` copies of the signature `(1,0)` and `|K_σ|^n - |K_σ|^{n-1}`
copies of `(0,0)`. -/
theorem theorem_5_2_signature_multiset
    (q : M → QZ) (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    (σ : M ≃+ M) (hσ2 : ∀ x, σ (σ x) = x) (hanti : ∀ x, q (σ x) = -q x)
    (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → M =>
      (∀ i, σ (x i) = x i) ∧ fixedTupleSignature x = (1, 0))).card =
        (Nat.card (fixSubgroup σ)) ^ (n - 1) ∧
    (Finset.univ.filter (fun x : Fin n → M =>
      (∀ i, σ (x i) = x i) ∧ fixedTupleSignature x = (0, 0))).card =
        (Nat.card (fixSubgroup σ)) ^ n - (Nat.card (fixSubgroup σ)) ^ (n - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  haveI : Fintype (fixSubgroup σ) := inferInstance
  have hK : Fintype.card (fixSubgroup σ) = Nat.card (fixSubgroup σ) :=
    Nat.card_eq_fintype_card.symm
  -- the number of all fixed tuples
  let S : Finset (Fin (m + 1) → M) :=
    Finset.univ.filter (fun x : Fin (m + 1) → M => ∀ i, σ (x i) = x i)
  have hS : S.card = (Nat.card (fixSubgroup σ)) ^ (m + 1) := by
    have e : {x : Fin (m + 1) → M // ∀ i, σ (x i) = x i} ≃
        (Fin (m + 1) → fixSubgroup σ) :=
      { toFun := fun x i => ⟨x.1 i, x.2 i⟩
        invFun := fun y => ⟨fun i => (y i : M), fun i => (y i).2⟩
        left_inv := fun x => by apply Subtype.ext; funext i; rfl
        right_inv := fun y => by funext i; rfl }
    have h := Fintype.card_congr e
    rw [Fintype.card_subtype] at h
    have hSdef : S = Finset.univ.filter (fun x : Fin (m + 1) → M => ∀ i, σ (x i) = x i) := rfl
    rw [hSdef, h, Fintype.card_fun, hK]
    simp
  -- zero-sum fixed tuples
  have hA : (S.filter (fun x : Fin (m + 1) → M => ∑ i, x i = 0)).card =
      (Nat.card (fixSubgroup σ)) ^ m := by
    have heq : S.filter (fun x : Fin (m + 1) → M => ∑ i, x i = 0) =
        Finset.univ.filter (fun x : Fin (m + 1) → M =>
          (∀ i, σ (x i) = x i) ∧ ∑ i, x i = 0) := by
      ext x; simp [S, and_assoc]
    rw [heq]
    exact theorem_5_2_zeroSumTupleCount σ m
  have hsig1 : (Finset.univ.filter (fun x : Fin (m + 1) → M =>
      (∀ i, σ (x i) = x i) ∧ fixedTupleSignature x = (1, 0))).card =
        (Nat.card (fixSubgroup σ)) ^ m := by
    rw [← hA]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hfix, hsig⟩
      refine ⟨hfix, ?_⟩
      unfold fixedTupleSignature at hsig
      by_contra h
      simp [h] at hsig
    · rintro ⟨hfix, hsum⟩
      refine ⟨hfix, ?_⟩
      simp [fixedTupleSignature, hsum]
  have hsig0 : (Finset.univ.filter (fun x : Fin (m + 1) → M =>
      (∀ i, σ (x i) = x i) ∧ fixedTupleSignature x = (0, 0))).card =
        (S.filter (fun x : Fin (m + 1) → M => ¬ (∑ i, x i = 0))).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hfix, hsig⟩
      refine ⟨hfix, ?_⟩
      unfold fixedTupleSignature at hsig
      by_contra h
      simp [h] at hsig
    · rintro ⟨hfix, hne⟩
      refine ⟨hfix, ?_⟩
      simp [fixedTupleSignature, hne]
  refine ⟨hsig1, ?_⟩
  rw [hsig0]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun x : Fin (m + 1) → M => ∑ i, x i = 0)
  rw [hA, hS] at hcompl
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  omega

end PointedCentre

/-- **Theorem 5.3, signature-multiset corollary.**  For a pointed category `(A, q)`
with `|A|` odd, every anti-isometry involution of the centre has at length `n` the
full signature multiset `|A|^{n-1} × (1,0)` and `|A|^n - |A|^{n-1} × (0,0)`,
independent of the form `q` and of the particular structure. -/
theorem theorem_5_3_signature_multiset {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A]
    (q : A → QZ) (hq : IsQuadraticForm q) (hnd : IsNonDegenerate q)
    (hodd : Odd (Fintype.card A))
    (σ : (A × A) ≃+ (A × A)) (hσ2 : ∀ x, σ (σ x) = x)
    (hanti : ∀ x, centreForm q (σ x) = -centreForm q x)
    (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → (A × A) =>
      (∀ i, σ (x i) = x i) ∧ fixedTupleSignature x = (1, 0))).card =
        (Fintype.card A) ^ (n - 1) ∧
    (Finset.univ.filter (fun x : Fin n → (A × A) =>
      (∀ i, σ (x i) = x i) ∧ fixedTupleSignature x = (0, 0))).card =
        (Fintype.card A) ^ n - (Fintype.card A) ^ (n - 1) := by
  classical
  have hqQ := isQuadraticForm_centreForm hq
  have hndQ := isNonDegenerate_centreForm hq hnd
  have hantiQ : ∀ x, centreForm q (σ x) = -centreForm q x := hanti
  have hcount := theorem_5_2_signature_multiset (centreForm q) hqQ hndQ σ hσ2 hantiQ n hn
  have hK := (theorem_5_3_centre_odd q hq hnd hodd σ hσ2 hanti).1
  rwa [hK] at hcount


/-! ## Proposition 5.1: torsor reduction and monomial types -/

section TorsorReduction

/-- Multiplication in the semidirect product `G ⋊_θ (ℤ/2)` represented on `G × Bool`. -/
def sdMul {G : Type*} [Group G] (θ : G ≃* G) (p q : G × Bool) : G × Bool :=
  (p.1 * (if p.2 then θ q.1 else q.1), xor p.2 q.2)

/-- Abstract group-theoretic core of Proposition 5.1.

In the split semidirect product `G ⋊_θ ℤ/2`, with `τ₀ = (1, true)` and
`θ = Ad(τ₀)`, every anti element is uniquely `(h, false) * τ₀ = (h, true)`, and
`((h, false) * τ₀)^2 = 1` iff `h * θ h = 1`. -/
theorem prop_5_1_coset_criterion {G : Type*} [Group G] (θ : G ≃* G) (h : G) :
    sdMul θ (sdMul θ (h, false) (1, true)) (sdMul θ (h, false) (1, true)) =
        (1, false) ↔ h * θ h = 1 := by
  simp [sdMul, Prod.ext_iff]

/-- The swap-type anti-isometry `τ₀ (α^{-1} ⊠ α)` of the centre `(A × A, q ⊕ (-q))`. -/
noncomputable def swapTypeEquiv {A : Type*} [AddCommGroup A] (α : A ≃+ A) :
    (A × A) ≃+ (A × A) where
  toFun p := (α p.2, α.symm p.1)
  invFun p := (α p.2, α.symm p.1)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [α.symm_apply_apply, α.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp [α.symm_apply_apply, α.apply_symm_apply]
  map_add' p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    simp

@[simp] lemma swapTypeEquiv_apply {A : Type*} [AddCommGroup A] (α : A ≃+ A) (a b : A) :
    swapTypeEquiv α (a, b) = (α b, α.symm a) := rfl

lemma swapTypeEquiv_invol {A : Type*} [AddCommGroup A] (α : A ≃+ A) (p : A × A) :
    swapTypeEquiv α (swapTypeEquiv α p) = p := by
  rcases p with ⟨a, b⟩
  simp [swapTypeEquiv_apply, α.symm_apply_apply, α.apply_symm_apply]

lemma swapTypeEquiv_anti {A : Type*} [AddCommGroup A] (q : A → QZ) (α : A ≃+ A)
    (hα : ∀ a, q (α a) = q a) (p : A × A) :
    centreForm q (swapTypeEquiv α p) = -centreForm q p := by
  have hαsymm : ∀ a, q (α.symm a) = q a := by
    intro a
    have := hα (α.symm a)
    simpa using this.symm
  rcases p with ⟨a, b⟩
  simp only [swapTypeEquiv_apply, centreForm]
  rw [hα b, hαsymm a]
  abel

/-- Fixed points of the swap-type anti-involution are the graph `a = α b`. -/
lemma mem_fixSubgroup_swapTypeEquiv {A : Type*} [AddCommGroup A] (α : A ≃+ A) (p : A × A) :
    p ∈ fixSubgroup (swapTypeEquiv α) ↔ p.1 = α p.2 := by
  constructor
  · intro h
    have h1 : swapTypeEquiv α p = p := h
    rcases p with ⟨a, b⟩
    simp only [swapTypeEquiv_apply, Prod.mk.injEq] at h1
    exact h1.1.symm
  · intro h
    rw [mem_fixSubgroup]
    rcases p with ⟨a, b⟩
    simp only at h
    apply Prod.ext
    · simp [h]
    · rw [h]; simp

/-- **Theorem 5.4, general swap-type clause.**  For every finite abelian group `A`
and every automorphism `α` of `A`, the swap-type anti-involution
`τ₀(α^{-1} ⊠ α)` has `|K_σ| = |A|`. -/
theorem theorem_5_4_swapType_fixed_card {A : Type*} [AddCommGroup A] [Fintype A]
    (α : A ≃+ A) :
    Nat.card (fixSubgroup (swapTypeEquiv α)) = Nat.card A := by
  classical
  let e : fixSubgroup (swapTypeEquiv α) ≃ A :=
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, α.symm a), by
        rw [mem_fixSubgroup_swapTypeEquiv]
        simp⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have h : p.1.1 = α p.1.2 :=
            (mem_fixSubgroup_swapTypeEquiv α p.1).mp p.2
          show α.symm p.1.1 = p.1.2
          rw [h]
          simp
      right_inv := fun a => rfl }
  exact Nat.card_congr e

/-- **Proposition 5.1, preserve-type linear algebra.**  For a tensor product
`V ⊗ W` of finite-dimensional complex vector spaces and endomorphisms `f, g`, the
dimension and trace of `f ⊗ g` are the products `dim V · dim W` and
`tr f · tr g` (the `d_a d_b` and `t_a t_b` formulae of the preserve-type case). -/
theorem prop_5_1_preserve_type_dim_trace
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] V) (g : W →ₗ[ℂ] W) :
    Module.finrank ℂ (TensorProduct ℂ V W) =
        Module.finrank ℂ V * Module.finrank ℂ W ∧
    LinearMap.trace ℂ (TensorProduct ℂ V W) (TensorProduct.map f g) =
        LinearMap.trace ℂ V f * LinearMap.trace ℂ W g :=
  ⟨Module.finrank_tensorProduct, LinearMap.trace_tensorProduct' f g⟩

end TorsorReduction


/-! ## Concrete `Z_2^2` witnesses for Theorem 5.4 (checked by `decide`) -/

section Z22Witnesses

open Matrix

/-- The group `A = Z_2^2`. -/
abbrev A2 := ZMod 2 × ZMod 2

/-- The centre group `A × A = Z_2^4`. -/
abbrev M2 := A2 × A2

/-- Coordinate model `(Z_2)^4` of the centre. -/
abbrev V4 := Fin 4 → ZMod 2

def bitZ4 (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 2
def bit1Z4 (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 1

/-- `4 Q_hyp` in `Z/4` for the centre form of `q_hyp(a_1,a_2) = a_1 a_2 / 2`. -/
def qHyp4 (v : V4) : ZMod 4 := bitZ4 (v 0 * v 1) - bitZ4 (v 2 * v 3)

/-- `4 Q_ch` in `Z/4` for the centre form of `q_ch(a_1,a_2) = (a_1^2+a_2^2)/4`. -/
def qCh4 (v : V4) : ZMod 4 :=
  (bit1Z4 (v 0) + bit1Z4 (v 1)) - (bit1Z4 (v 2) + bit1Z4 (v 3))

/-- `q_hyp` on `Z_2^2`, valued in `ℝ/ℤ`. -/
noncomputable def qHypZ : A2 → QZ := fun a => ZMod.toAddCircle (bitZ4 (a.1 * a.2))

/-- `q_ch` on `Z_2^2`, valued in `ℝ/ℤ`. -/
noncomputable def qChZ : A2 → QZ := fun a => ZMod.toAddCircle (bit1Z4 a.1 + bit1Z4 a.2)

noncomputable def QZof4 (q4 : V4 → ZMod 4) (v : V4) : QZ := ZMod.toAddCircle (q4 v)

/-- Explicit exotic matrix for `q_hyp` (from the independent certificate). -/
def MmatHyp : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 1, 0, 1; 1, 0, 0, 1; 1, 1, 1, 1; 0, 0, 0, 1]

/-- Explicit exotic matrix for `q_ch`. -/
def MmatCh : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]

def matVec (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (v : V4) : V4 :=
  fun i => ∑ j : Fin 4, M i j * v j

/-- Matrix preserves both factor subgroups `A × 0` and `0 × A`. -/
def preserves (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Prop :=
  (∀ v : V4, v 2 = 0 → v 3 = 0 → matVec M v 2 = 0 ∧ matVec M v 3 = 0) ∧
  (∀ v : V4, v 0 = 0 → v 1 = 0 → matVec M v 0 = 0 ∧ matVec M v 1 = 0)

/-- Matrix swaps the two factor subgroups `A × 0` and `0 × A`. -/
def swaps (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Prop :=
  (∀ v : V4, v 2 = 0 → v 3 = 0 → matVec M v 0 = 0 ∧ matVec M v 1 = 0) ∧
  (∀ v : V4, v 0 = 0 → v 1 = 0 → matVec M v 2 = 0 ∧ matVec M v 3 = 0)

/-- Coordinate equivalence `V4 ≃+ A × A`. -/
noncomputable def vecToM : V4 ≃+ M2 where
  toFun v := ((v 0, v 1), (v 2, v 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  map_add' v w := by
    ext <;> rfl

lemma QZof4_qHyp4 (v : V4) : QZof4 qHyp4 v = centreForm qHypZ (vecToM v) := by
  simp [QZof4, qHyp4, centreForm, qHypZ, vecToM]

lemma QZof4_qCh4 (v : V4) : QZof4 qCh4 v = centreForm qChZ (vecToM v) := by
  simp [QZof4, qCh4, centreForm, qChZ, vecToM]

lemma matVec_add (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (v w : V4) :
    matVec M (v + w) = matVec M v + matVec M w := by
  funext i
  simp [matVec, mul_add, Finset.sum_add_distrib]

noncomputable def matEquiv (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : ∀ v : V4, matVec M (matVec M v) = v) : V4 ≃+ V4 where
  toFun := matVec M
  invFun := matVec M
  left_inv := hM
  right_inv := hM
  map_add' := matVec_add M

/-- The anti-involution of the centre `A × A` attached to a matrix `M`. -/
noncomputable def σOf (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : ∀ v : V4, matVec M (matVec M v) = v) : M2 ≃+ M2 :=
  (vecToM.symm.trans (matEquiv M hM)).trans vecToM

lemma σOf_invol (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : ∀ v : V4, matVec M (matVec M v) = v) (x : M2) :
    σOf M hM (σOf M hM x) = x := by
  change vecToM (matVec M (vecToM.symm (vecToM (matVec M (vecToM.symm x))))) = x
  simp [hM]

noncomputable def fixEquivMat (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : ∀ v : V4, matVec M (matVec M v) = v) :
    fixSubgroup (σOf M hM) ≃ {v : V4 // matVec M v = v} where
  toFun x := ⟨vecToM.symm (x : M2), by
    have hx : σOf M hM (x : M2) = (x : M2) := x.2
    have h := congrArg vecToM.symm hx
    simpa [σOf, matEquiv] using h⟩
  invFun v := ⟨vecToM v, by
    show σOf M hM (vecToM v) = vecToM v
    change vecToM (matVec M v) = vecToM v
    rw [v.2]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv v := by apply Subtype.ext; simp

lemma card_fixSubgroup_σOf (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : ∀ v : V4, matVec M (matVec M v) = v)
    (hfix : (Finset.univ.filter (fun v : V4 => matVec M v = v)).card = 8) :
    Nat.card (fixSubgroup (σOf M hM)) = 8 := by
  rw [Nat.card_congr (fixEquivMat M hM)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hfix

-- Matrix checks for the two explicit exotic matrices.

lemma hyp_mat_invol : ∀ v : V4, matVec MmatHyp (matVec MmatHyp v) = v := by decide
lemma hyp_mat_anti : ∀ v : V4, qHyp4 (matVec MmatHyp v) = -qHyp4 v := by decide
lemma hyp_mat_fix : (Finset.univ.filter (fun v : V4 => matVec MmatHyp v = v)).card = 8 := by
  decide
lemma hyp_mat_not_preserve : ¬ preserves MmatHyp := by unfold preserves; decide
lemma hyp_mat_not_swap : ¬ swaps MmatHyp := by unfold swaps; decide

lemma ch_mat_invol : ∀ v : V4, matVec MmatCh (matVec MmatCh v) = v := by decide
lemma ch_mat_anti : ∀ v : V4, qCh4 (matVec MmatCh v) = -qCh4 v := by decide
lemma ch_mat_fix : (Finset.univ.filter (fun v : V4 => matVec MmatCh v = v)).card = 8 := by
  decide
lemma ch_mat_not_preserve : ¬ preserves MmatCh := by unfold preserves; decide
lemma ch_mat_not_swap : ¬ swaps MmatCh := by unfold swaps; decide

/-- **Theorem 5.4, concrete exotic witness for `q_hyp`.**
There exists an anti-isometry involution of the centre `(A × A, q_hyp ⊕ (-q_hyp))`
whose fixed subgroup has order `8`. -/
theorem theorem_5_4_exotic_qHyp :
    ∃ σ : M2 ≃+ M2,
      (∀ x, σ (σ x) = x) ∧
      (∀ x, centreForm qHypZ (σ x) = -centreForm qHypZ x) ∧
      Nat.card (fixSubgroup σ) = 8 := by
  refine ⟨σOf MmatHyp hyp_mat_invol, σOf_invol MmatHyp hyp_mat_invol, ?_,
    card_fixSubgroup_σOf MmatHyp hyp_mat_invol hyp_mat_fix⟩
  intro x
  change centreForm qHypZ (vecToM (matVec MmatHyp (vecToM.symm x))) =
    -centreForm qHypZ x
  rw [← QZof4_qHyp4 (matVec MmatHyp (vecToM.symm x)), QZof4, hyp_mat_anti (vecToM.symm x),
    map_neg, ← QZof4, QZof4_qHyp4 (vecToM.symm x)]
  simp

/-- **Theorem 5.4, concrete exotic witness for `q_ch`.**
There exists an anti-isometry involution of the centre `(A × A, q_ch ⊕ (-q_ch))`
whose fixed subgroup has order `8`. -/
theorem theorem_5_4_exotic_qCh :
    ∃ σ : M2 ≃+ M2,
      (∀ x, σ (σ x) = x) ∧
      (∀ x, centreForm qChZ (σ x) = -centreForm qChZ x) ∧
      Nat.card (fixSubgroup σ) = 8 := by
  refine ⟨σOf MmatCh ch_mat_invol, σOf_invol MmatCh ch_mat_invol, ?_,
    card_fixSubgroup_σOf MmatCh ch_mat_invol ch_mat_fix⟩
  intro x
  change centreForm qChZ (vecToM (matVec MmatCh (vecToM.symm x))) =
    -centreForm qChZ x
  rw [← QZof4_qCh4 (matVec MmatCh (vecToM.symm x)), QZof4, ch_mat_anti (vecToM.symm x),
    map_neg, ← QZof4, QZof4_qCh4 (vecToM.symm x)]
  simp

end Z22Witnesses


/-! ## Preserve-type signature arithmetic (Proposition 5.1) -/

/-- If `d_a = p_a + q_a`, `t_a = p_a - q_a` and similarly for `b`, then the
paper's preserve-type signature formula `((d_a d_b + t_a t_b)/2,
(d_a d_b - t_a t_b)/2)` equals `(p_a p_b + q_a q_b, p_a q_b + q_a p_b)`. -/
theorem preserve_signature_formula (pa qa pb qb : ℤ) :
    (((pa + qa) * (pb + qb) + (pa - qa) * (pb - qb)) / 2,
     ((pa + qa) * (pb + qb) - (pa - qa) * (pb - qb)) / 2) =
    (pa * pb + qa * qb, pa * qb + qa * pb) := by
  have h1 : (pa + qa) * (pb + qb) + (pa - qa) * (pb - qb) =
      2 * (pa * pb + qa * qb) := by ring
  have h2 : (pa + qa) * (pb + qb) - (pa - qa) * (pb - qb) =
      2 * (pa * qb + qa * pb) := by ring
  rw [h1, h2]
  simp

/-! ## Preserve-type separation for `Z_2^2` (Theorem 5.4, Lean `decide` part) -/

section Z22Preserve

open Matrix

/-- The `2 × 2` identity matrix over `ZMod 2`. -/
def mat2I : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]

/-- The swap matrix `[[0,1],[1,0]]` over `ZMod 2`. -/
def mat2S : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

/-- Block-diagonal `4 × 4` matrix `diag(A, B)` over `ZMod 2`. -/
def blockDiag (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![A 0 0, A 0 1, 0, 0;
     A 1 0, A 1 1, 0, 0;
     0, 0, B 0 0, B 0 1;
     0, 0, B 1 0, B 1 1]

/-- Top-left `2 × 2` block of a `4 × 4` matrix. -/
def topLeft2 (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![M 0 0, M 0 1; M 1 0, M 1 1]

/-- Bottom-right `2 × 2` block of a `4 × 4` matrix. -/
def bottomRight2 (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![M 2 2, M 2 3; M 3 2, M 3 3]

lemma blockDiag_preserves (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    preserves (blockDiag A B) := by
  constructor
  · intro v hv2 hv3
    constructor <;>
      simp [matVec, blockDiag, Fin.sum_univ_four, hv2, hv3]
  · intro v hv0 hv1
    constructor <;>
      simp [matVec, blockDiag, Fin.sum_univ_four, hv0, hv1]

lemma eq_blockDiag_of_preserves (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : preserves M) : M = blockDiag (topLeft2 M) (bottomRight2 M) := by
  have h20 : M 2 0 = 0 := by
    have h := (hM.1 ![1, 0, 0, 0] (by decide) (by decide)).1
    simpa [matVec, Fin.sum_univ_four] using h
  have h30 : M 3 0 = 0 := by
    have h := (hM.1 ![1, 0, 0, 0] (by decide) (by decide)).2
    simpa [matVec, Fin.sum_univ_four] using h
  have h21 : M 2 1 = 0 := by
    have h := (hM.1 ![0, 1, 0, 0] (by decide) (by decide)).1
    simpa [matVec, Fin.sum_univ_four] using h
  have h31 : M 3 1 = 0 := by
    have h := (hM.1 ![0, 1, 0, 0] (by decide) (by decide)).2
    simpa [matVec, Fin.sum_univ_four] using h
  have h02 : M 0 2 = 0 := by
    have h := (hM.2 ![0, 0, 1, 0] (by decide) (by decide)).1
    simpa [matVec, Fin.sum_univ_four] using h
  have h12 : M 1 2 = 0 := by
    have h := (hM.2 ![0, 0, 1, 0] (by decide) (by decide)).2
    simpa [matVec, Fin.sum_univ_four] using h
  have h03 : M 0 3 = 0 := by
    have h := (hM.2 ![0, 0, 0, 1] (by decide) (by decide)).1
    simpa [matVec, Fin.sum_univ_four] using h
  have h13 : M 1 3 = 0 := by
    have h := (hM.2 ![0, 0, 0, 1] (by decide) (by decide)).2
    simpa [matVec, Fin.sum_univ_four] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag, topLeft2, bottomRight2, h20, h30, h21, h31, h02, h12, h03, h13]

/-- Predicate: `(A, B)` is a block-diagonal anti-isometry involution for `q4`. -/
abbrev blockPairPred (q4 : V4 → ZMod 4)
    (p : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) : Prop :=
  (∀ v : V4, matVec (blockDiag p.1 p.2) (matVec (blockDiag p.1 p.2) v) = v) ∧
  (∀ v : V4, q4 (matVec (blockDiag p.1 p.2) v) = -q4 v)

/-- The four preserve-type anti-involution blocks for `q_hyp`. -/
def qHypPreservePairs : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  {(mat2I, mat2I), (mat2I, mat2S), (mat2S, mat2I), (mat2S, mat2S)}

lemma qHyp_preserve_filter_eq :
    Finset.univ.filter (blockPairPred qHyp4) = qHypPreservePairs := by
  decide

lemma qHyp_preserve_classification (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    blockPairPred qHyp4 (A, B) ↔
      (A = mat2I ∧ B = mat2I) ∨ (A = mat2I ∧ B = mat2S) ∨
      (A = mat2S ∧ B = mat2I) ∨ (A = mat2S ∧ B = mat2S) := by
  have h := qHyp_preserve_filter_eq
  have hmem : (A, B) ∈ Finset.univ.filter (blockPairPred qHyp4) ↔
      (A, B) ∈ qHypPreservePairs := by rw [h]
  simpa [qHypPreservePairs, or_assoc, or_left_comm, or_comm] using hmem

lemma qCh_preserve_filter_eq :
    Finset.univ.filter (blockPairPred qCh4) = ∅ := by
  decide

lemma qCh_no_preserve_classification (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ¬ blockPairPred qCh4 (A, B) := by
  have h := qCh_preserve_filter_eq
  intro hAB
  have hmem : (A, B) ∈ Finset.univ.filter (blockPairPred qCh4) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB⟩
  rw [h] at hmem
  simp at hmem


/-- The matrix of an additive self-equivalence of `V4 = (Z_2)^4` in the standard basis. -/
def matOfAddEquiv (f : V4 ≃+ V4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => f (Pi.single j (1 : ZMod 2)) i

lemma Pi_single_sum_V4 (v : V4) :
    v = ∑ j : Fin 4, v j • (Pi.single j (1 : ZMod 2) : V4) := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma matVec_matOfAddEquiv (f : V4 ≃+ V4) (v : V4) :
    matVec (matOfAddEquiv f) v = f v := by
  funext i
  have hv := Pi_single_sum_V4 v
  have hfv : f v = ∑ j : Fin 4, v j • f (Pi.single j (1 : ZMod 2)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      rcases hc (v j) with h | h <;> simp [h]
  rw [hfv]
  simp [matVec, matOfAddEquiv, Finset.sum_apply, mul_comm]

/-- Factor-preservation for an additive automorphism of `A2 × A2`. -/
def PreservesFactors (σ : M2 ≃+ M2) : Prop :=
  (∀ a : A2, (σ (a, 0)).2 = 0) ∧ (∀ b : A2, (σ (0, b)).1 = 0)

/-- The `V4`-equivalence attached to an additive automorphism of `M2 = A2 × A2`. -/
noncomputable def v4EquivOf (σ : M2 ≃+ M2) : V4 ≃+ V4 :=
  (vecToM.trans σ).trans vecToM.symm

lemma vecToM_v4EquivOf (σ : M2 ≃+ M2) (v : V4) :
    vecToM (v4EquivOf σ v) = σ (vecToM v) := by
  simp [v4EquivOf]

lemma matOf_v4EquivOf_preserves (σ : M2 ≃+ M2) (hpres : PreservesFactors σ) :
    preserves (matOfAddEquiv (v4EquivOf σ)) := by
  have hvec : ∀ v : V4,
      vecToM (matVec (matOfAddEquiv (v4EquivOf σ)) v) = σ (vecToM v) := by
    intro v
    rw [matVec_matOfAddEquiv]
    exact vecToM_v4EquivOf σ v
  constructor
  · intro v hv2 hv3
    have hv : vecToM v = ((v 0, v 1), 0) := by
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> simp [vecToM, hv2, hv3]
    have h := congrArg (fun z : M2 => z.2) (hvec v)
    have h2 : (σ (vecToM v)).2 = 0 := by
      rw [hv]
      exact hpres.1 (v 0, v 1)
    rw [h2] at h
    have hpair : (matVec (matOfAddEquiv (v4EquivOf σ)) v 2,
        matVec (matOfAddEquiv (v4EquivOf σ)) v 3) = 0 := by
      simpa [vecToM] using h
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · intro v hv0 hv1
    have hv : vecToM v = (0, (v 2, v 3)) := by
      apply Prod.ext
      · apply Prod.ext <;> simp [vecToM, hv0, hv1]
      · rfl
    have h := congrArg (fun z : M2 => z.1) (hvec v)
    have h1 : (σ (vecToM v)).1 = 0 := by
      rw [hv]
      exact hpres.2 (v 2, v 3)
    rw [h1] at h
    have hpair : (matVec (matOfAddEquiv (v4EquivOf σ)) v 0,
        matVec (matOfAddEquiv (v4EquivOf σ)) v 1) = 0 := by
      simpa [vecToM] using h
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

lemma matOf_v4EquivOf_anti (q4 : V4 → ZMod 4) (qZ : A2 → QZ)
    (hQZ : ∀ v : V4, QZof4 q4 v = centreForm qZ (vecToM v))
    (σ : M2 ≃+ M2) (hanti : ∀ x, centreForm qZ (σ x) = -centreForm qZ x) :
    ∀ v : V4, q4 (matVec (matOfAddEquiv (v4EquivOf σ)) v) = -q4 v := by
  intro v
  apply ZMod.toAddCircle_injective
  calc ZMod.toAddCircle (q4 (matVec (matOfAddEquiv (v4EquivOf σ)) v))
      = QZof4 q4 (matVec (matOfAddEquiv (v4EquivOf σ)) v) := rfl
    _ = centreForm qZ (vecToM (matVec (matOfAddEquiv (v4EquivOf σ)) v)) := hQZ _
    _ = centreForm qZ (σ (vecToM v)) := by
        rw [matVec_matOfAddEquiv]
        exact congrArg (centreForm qZ) (vecToM_v4EquivOf σ v)
    _ = -centreForm qZ (vecToM v) := hanti _
    _ = -QZof4 q4 v := by rw [hQZ v]
    _ = ZMod.toAddCircle (-q4 v) := by simp [QZof4]

/-- **Theorem 5.4 (preserve-type separation, `q_ch` side).** For `A = Z_2^2`,
there is no preserve-type anti-isometry involution of the centre
`(A × A, q_ch ⊕ (-q_ch))`. -/
theorem theorem_5_4_qCh_no_preserve_anti_involution
    (σ : M2 ≃+ M2) (hσ2 : ∀ x, σ (σ x) = x)
    (hanti : ∀ x, centreForm qChZ (σ x) = -centreForm qChZ x)
    (hpres : PreservesFactors σ) : False := by
  let M : Matrix (Fin 4) (Fin 4) (ZMod 2) := matOfAddEquiv (v4EquivOf σ)
  have hpresM : preserves M := matOf_v4EquivOf_preserves σ hpres
  have hinvM : ∀ v : V4, matVec M (matVec M v) = v := by
    intro v
    dsimp [M]
    rw [matVec_matOfAddEquiv, matVec_matOfAddEquiv]
    simp [v4EquivOf, hσ2]
  have hantiM : ∀ v : V4, qCh4 (matVec M v) = -qCh4 v :=
    matOf_v4EquivOf_anti qCh4 qChZ QZof4_qCh4 σ hanti
  have hEq := eq_blockDiag_of_preserves M hpresM
  have hpred : blockPairPred qCh4 (topLeft2 M, bottomRight2 M) := by
    constructor
    · intro v
      rw [← hEq]
      exact hinvM v
    · intro v
      rw [← hEq]
      exact hantiM v
  exact qCh_no_preserve_classification (topLeft2 M) (bottomRight2 M) hpred

lemma qHyp4_self_neg (v : V4) : qHyp4 v = -qHyp4 v := by
  revert v
  decide

/-- **Theorem 5.4 (`q_hyp` side).** The centre `(A × A, q_hyp ⊕ (-q_hyp))` for
`A = Z_2^2` has a preserve-type anti-isometry involution with `|K_σ| = 16`
(the identity). -/
theorem theorem_5_4_qHyp_preserve_K16 :
    ∃ σ : M2 ≃+ M2, PreservesFactors σ ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x, centreForm qHypZ (σ x) = -centreForm qHypZ x) ∧
      Nat.card (fixSubgroup σ) = 16 := by
  refine ⟨AddEquiv.refl M2, ?_, fun x => rfl, ?_, ?_⟩
  · constructor <;> intro a <;> rfl
  · intro x
    have hw := qHyp4_self_neg (vecToM.symm x)
    calc centreForm qHypZ x = QZof4 qHyp4 (vecToM.symm x) :=
          (QZof4_qHyp4 (vecToM.symm x)).symm
      _ = ZMod.toAddCircle (qHyp4 (vecToM.symm x)) := rfl
      _ = ZMod.toAddCircle (-qHyp4 (vecToM.symm x)) := congrArg ZMod.toAddCircle hw
      _ = -ZMod.toAddCircle (qHyp4 (vecToM.symm x)) := map_neg _ _
      _ = -QZof4 qHyp4 (vecToM.symm x) := rfl
      _ = -centreForm qHypZ x := by
            rw [QZof4_qHyp4]
            simp
  · have h : fixSubgroup (AddEquiv.refl M2) = ⊤ := by
      ext x
      simp [fixSubgroup]
    rw [h]
    simp


lemma blockDiag_fixed_cards :
    (Finset.univ.filter (fun v : V4 => matVec (blockDiag mat2I mat2I) v = v)).card = 16 ∧
    (Finset.univ.filter (fun v : V4 => matVec (blockDiag mat2I mat2S) v = v)).card = 8 ∧
    (Finset.univ.filter (fun v : V4 => matVec (blockDiag mat2S mat2I) v = v)).card = 8 ∧
    (Finset.univ.filter (fun v : V4 => matVec (blockDiag mat2S mat2S) v = v)).card = 4 := by
  decide

lemma card_fixSubgroup_σOf_general (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM : ∀ v : V4, matVec M (matVec M v) = v) :
    Nat.card (fixSubgroup (σOf M hM)) =
      (Finset.univ.filter (fun v : V4 => matVec M v = v)).card := by
  rw [Nat.card_congr (fixEquivMat M hM), Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma σOf_matOf_v4EquivOf (σ : M2 ≃+ M2)
    (hM : ∀ v : V4, matVec (matOfAddEquiv (v4EquivOf σ))
      (matVec (matOfAddEquiv (v4EquivOf σ)) v) = v) :
    σOf (matOfAddEquiv (v4EquivOf σ)) hM = σ := by
  apply AddEquiv.ext
  intro x
  calc σOf (matOfAddEquiv (v4EquivOf σ)) hM x
      = vecToM (matVec (matOfAddEquiv (v4EquivOf σ)) (vecToM.symm x)) := rfl
    _ = vecToM (v4EquivOf σ (vecToM.symm x)) := by rw [matVec_matOfAddEquiv]
    _ = vecToM (vecToM.symm (σ (vecToM (vecToM.symm x)))) := rfl
    _ = σ (vecToM (vecToM.symm x)) := by simp
    _ = σ x := by simp

/-- **Theorem 5.4 (`q_hyp` preserve-type profile).** Every preserve-type
anti-isometry involution of the centre `(A × A, q_hyp ⊕ (-q_hyp))` for
`A = Z_2^2` has `|K_σ| ∈ {4, 8, 16}`. -/
theorem theorem_5_4_qHyp_preserve_card_cases
    (σ : M2 ≃+ M2) (hσ2 : ∀ x, σ (σ x) = x)
    (hanti : ∀ x, centreForm qHypZ (σ x) = -centreForm qHypZ x)
    (hpres : PreservesFactors σ) :
    Nat.card (fixSubgroup σ) = 4 ∨ Nat.card (fixSubgroup σ) = 8 ∨
      Nat.card (fixSubgroup σ) = 16 := by
  let M : Matrix (Fin 4) (Fin 4) (ZMod 2) := matOfAddEquiv (v4EquivOf σ)
  have hpresM : preserves M := matOf_v4EquivOf_preserves σ hpres
  have hinvM : ∀ v : V4, matVec M (matVec M v) = v := by
    intro v
    dsimp [M]
    rw [matVec_matOfAddEquiv, matVec_matOfAddEquiv]
    simp [v4EquivOf, hσ2]
  have hantiM : ∀ v : V4, qHyp4 (matVec M v) = -qHyp4 v :=
    matOf_v4EquivOf_anti qHyp4 qHypZ QZof4_qHyp4 σ hanti
  have hEq := eq_blockDiag_of_preserves M hpresM
  have hpred : blockPairPred qHyp4 (topLeft2 M, bottomRight2 M) := by
    constructor
    · intro v
      rw [← hEq]
      exact hinvM v
    · intro v
      rw [← hEq]
      exact hantiM v
  have hcls := (qHyp_preserve_classification (topLeft2 M) (bottomRight2 M)).mp hpred
  have hσM : σ = σOf M hinvM := (σOf_matOf_v4EquivOf σ hinvM).symm
  rcases hcls with h | h | h | h
  · obtain ⟨hA, hB⟩ := h
    have hcard : Nat.card (fixSubgroup σ) = 16 := by
      rw [hσM, card_fixSubgroup_σOf_general M hinvM, hEq, hA, hB]
      exact blockDiag_fixed_cards.1
    exact Or.inr (Or.inr hcard)
  · obtain ⟨hA, hB⟩ := h
    have hcard : Nat.card (fixSubgroup σ) = 8 := by
      rw [hσM, card_fixSubgroup_σOf_general M hinvM, hEq, hA, hB]
      exact blockDiag_fixed_cards.2.1
    exact Or.inr (Or.inl hcard)
  · obtain ⟨hA, hB⟩ := h
    have hcard : Nat.card (fixSubgroup σ) = 8 := by
      rw [hσM, card_fixSubgroup_σOf_general M hinvM, hEq, hA, hB]
      exact blockDiag_fixed_cards.2.2.1
    exact Or.inr (Or.inl hcard)
  · obtain ⟨hA, hB⟩ := h
    have hcard : Nat.card (fixSubgroup σ) = 4 := by
      rw [hσM, card_fixSubgroup_σOf_general M hinvM, hEq, hA, hB]
      exact blockDiag_fixed_cards.2.2.2
    exact Or.inl hcard

end Z22Preserve



end Paper1
