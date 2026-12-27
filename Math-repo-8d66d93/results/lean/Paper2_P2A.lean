/-
  Paper 2, §2.1–2.2 (batch P2-A): anti-isometry extension and realification.

  Statements formalised in this file:

  * **Theorem 2.1 (extension criterion).**  All four clauses are proved:
    - `q5crit_extend_iff_real`: an anti-isometry `φ` of a polar-non-degenerate
      subgroup `B ≤ A` extends to an anti-isometry of `A` iff `C = B^⊥` is real;
    - `q5crit_all_iff_real`: if `C` is real then every anti-isometry of `B` extends;
    - `q5crit_characteristic`: if `B` is non-degenerate and characteristic in `A`
      and `A` is real, then `C` is real and every anti-isometry of `B` extends;
    - `q5crit_prime_by_prime`: the criterion is prime-by-prime on Sylow components;
    - `theorem21_extension_criterion` bundles the four clauses.
    (This part is a verbatim copy of `results/lean/PaperA_Q5CritPrime.lean`.)

  * **Theorem 2.2 (minimal failure order 128).**  The explicit order-128 data is
    proved in the companion file `Paper2_P2A_Order128.lean`; the minimality and
    the classification clause are recorded there as a proposition
    (`Theorem22_minimal_failure_order128_statement`).

  * **Theorem 2.3 (realification theorem).**  The full statement is recorded as
    `Theorem23_realification_statement : Prop` (statement only).  The following
    unconditional parts are proved:
    - `hasPhase_of_isReal`: a real finite metric group has Gauss-sum phase
      `c ∈ {0,4} mod 8` (`tau_eq_one_or_neg_one_of_isReal`);
    - `realifiable_hasPhase`: if `B` and `B ⊕ C` are real then `c(C) ∈ {0,4}`
      (the whole `2`-primary half of (i) ⇒ (ii));
    - `phase_orth_iff_of_isReal`: the equivalence (ii) ⇔ (iii) for an orthogonal
      decomposition with real odd factor;
    - `E_block_real`, `F_block_real`: the `E_r` and `F_r` blocks are real
      (the `F_r` anti-isometry is built from a Hensel lift `froot` of
      `y₀² + y₀ + 2 ≡ 0 (mod 2^{r+1})`, `hensel_step`, `froot_spec`);
    - `isReal_orth`, `isReal_piOrth`, `isReal_of_isometric_piOrth_EF`: finite
      orthogonal sums of real forms are real, so a finite metric group isometric
      to a sum of `E`- and `F`-blocks is real (the `occ(C₂) = ∅` case of
      (ii) ⇒ (i)).

  Not formalised (see `REPORT.md`): the odd-order theorem, the block criterion
  (BC′), the Wall–Durfee classification and the structure of `W_pt(2)`.
-/
import Mathlib

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace PaperA

/-- The circle group `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℝ)

/-! ## Quadratic forms on a finite abelian group -/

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

lemma quad_add (_h : IsQuadraticForm q) (x y : A) :
    q (x + y) = q x + q y + polar q x y := by
  simp only [polar]; abel

lemma polar_symm (_h : IsQuadraticForm q) (x y : A) : polar q x y = polar q y x := by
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

end IsQuadraticForm

end Quadratic

/-! ## The character `x ↦ (y ↦ exp(2πi b(x,y)))` -/

section Characters

variable {A : Type*} [AddCommGroup A]

/-- `AddCircle.toCircle x = 1` iff `x = 0`. -/
lemma toCircle_eq_one_iff (x : QZ) : AddCircle.toCircle x = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
    rw [h]
    simp
  · rintro rfl
    simp

/-- The character of `B` attached to `a ∈ A` via the polar form. -/
noncomputable def polarChar {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A)
    (a : A) : AddChar B ℂ where
  toFun := fun b => ((AddCircle.toCircle (polar q a b.1) : Circle) : ℂ)
  map_zero_eq_one' := by
    simp [hq.polar_zero_right]
  map_add_eq_mul' := by
    intro b₁ b₂
    simp [hq.polar_add_right, AddCircle.toCircle_add, Circle.coe_mul]

lemma polarChar_apply {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A) (a : A)
    (b : B) :
    polarChar hq B a b = ((AddCircle.toCircle (polar q a b.1) : Circle) : ℂ) := rfl

lemma polarChar_eq_zero_iff {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A) (a : A) :
    polarChar hq B a = 0 ↔ ∀ b ∈ B, polar q a b = 0 := by
  constructor
  · intro h b hb
    have h1 := DFunLike.congr_fun h ⟨b, hb⟩
    rw [polarChar_apply] at h1
    simp only [AddChar.zero_apply] at h1
    have h2 : AddCircle.toCircle (polar q a b) = 1 := by
      apply Subtype.ext
      simpa using h1
    exact (toCircle_eq_one_iff _).mp h2
  · intro h
    ext b
    rw [polarChar_apply]
    have h0 : polar q a b.1 = 0 := h b.1 b.2
    rw [h0]
    simp

/-- The map `a ↦ polarChar q B a` is an additive homomorphism into the dual group. -/
noncomputable def polarCharHom {q : A → QZ} (hq : IsQuadraticForm q) (B : AddSubgroup A) :
    A →+ AddChar B ℂ where
  toFun := polarChar hq B
  map_zero' := by
    ext b
    rw [polarChar_apply]
    simp [hq.polar_zero_left]
  map_add' := by
    intro a₁ a₂
    ext b
    simp [polarChar_apply, hq.polar_add_left, AddCircle.toCircle_add, Circle.coe_mul]

end Characters

/-! ## The orthogonal complement and the orthogonal splitting -/

section OrthogonalSplitting

variable {A : Type*} [AddCommGroup A]

/-- Non-degeneracy of the restriction of the polar form to a subgroup `B ≤ A`. -/
def IsNonDegenerateOn (q : A → QZ) (B : AddSubgroup A) : Prop :=
  ∀ x ∈ B, (∀ y ∈ B, polar q x y = 0) → x = 0

/-- The orthogonal complement `B^⊥ = {x : A | ∀ b ∈ B, polar q x b = 0}`. -/
def orthCompl (q : A → QZ) (hq : IsQuadraticForm q) (B : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∀ b ∈ B, polar q x b = 0}
  zero_mem' := by intro b _; exact hq.polar_zero_left b
  add_mem' := by
    intro x y hx hy b hb
    rw [hq.polar_add_left, hx b hb, hy b hb, add_zero]
  neg_mem' := by
    intro x hx b hb
    rw [hq.polar_neg_left, hx b hb, neg_zero]

lemma mem_orthCompl_iff {q : A → QZ} {hq : IsQuadraticForm q} {B : AddSubgroup A} {x : A} :
    x ∈ orthCompl q hq B ↔ ∀ b ∈ B, polar q x b = 0 := Iff.rfl

lemma disjoint_orthCompl {q : A → QZ} (hq : IsQuadraticForm q) {B : AddSubgroup A}
    (hB : IsNonDegenerateOn q B) : Disjoint B (orthCompl q hq B) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have hxB : x ∈ B := (AddSubgroup.mem_inf.mp hx).1
  have hxC : x ∈ orthCompl q hq B := (AddSubgroup.mem_inf.mp hx).2
  have hzero : x = 0 := by
    apply hB x hxB
    intro y hy
    exact hxC y hy
  exact AddSubgroup.mem_bot.mpr hzero

lemma orth_orthCompl {q : A → QZ} (hq : IsQuadraticForm q) {B : AddSubgroup A} {x y : A}
    (hx : x ∈ B) (hy : y ∈ orthCompl q hq B) : polar q x y = 0 := by
  rw [hq.polar_symm]
  exact hy x hx

/-- **Orthogonal splitting.** If `B ≤ A` is non-degenerate for the polar form, then
`A = B ⊕ B^⊥` and the decomposition is orthogonal. -/
theorem sup_orthCompl {q : A → QZ} (hq : IsQuadraticForm q) [Fintype A] {B : AddSubgroup A}
    (hB : IsNonDegenerateOn q B) :
    B ⊔ orthCompl q hq B = ⊤ := by
  classical
  -- the restriction of `polarCharHom` to `B` is injective
  let res : B →+ AddChar B ℂ := (polarCharHom hq B).comp B.subtype
  have hres_inj : Function.Injective res := by
    intro b₁ b₂ h
    have h1 : res (b₁ - b₂) = 0 := by
      rw [map_sub, h, sub_self]
    have h2 : polarChar hq B (b₁ - b₂).1 = 0 := h1
    have h3 : ∀ y ∈ B, polar q (b₁ - b₂).1 y = 0 := (polarChar_eq_zero_iff hq B _).mp h2
    have hzero : (b₁ - b₂).1 = 0 := hB (b₁ - b₂).1 (b₁ - b₂).2 h3
    have : b₁ - b₂ = 0 := Subtype.ext hzero
    exact sub_eq_zero.mp this
  have hcard : Fintype.card B = Fintype.card (AddChar B ℂ) :=
    (AddChar.card_eq (α := B)).symm
  have hbij : Function.Bijective res :=
    (Fintype.bijective_iff_injective_and_card res).mpr ⟨hres_inj, hcard⟩
  rw [eq_top_iff]
  intro a _
  obtain ⟨b, hb⟩ := hbij.2 (polarChar hq B a)
  have hmem : a - b.1 ∈ orthCompl q hq B := by
    rw [mem_orthCompl_iff]
    intro y hy
    have h1 : polarChar hq B b.1 ⟨y, hy⟩ = polarChar hq B a ⟨y, hy⟩ := by
      have h := congrArg (fun χ : AddChar B ℂ => χ ⟨y, hy⟩) hb
      simpa [res, polarCharHom] using h
    have h2 : AddCircle.toCircle (polar q b.1 y) = AddCircle.toCircle (polar q a y) := by
      apply Subtype.ext
      simpa [polarChar] using h1
    have h3 : polar q b.1 y = polar q a y :=
      AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) h2
    have h4 : polar q (a - b.1) y = polar q a y - polar q b.1 y := by
      rw [sub_eq_add_neg, hq.polar_add_left, hq.polar_neg_left]
      abel
    rw [h4, h3, sub_self]
  have hdecomp : a = b.1 + (a - b.1) := by abel
  rw [hdecomp]
  exact AddSubgroup.mem_sup.mpr ⟨b.1, b.2, a - b.1, hmem, rfl⟩

/-- The additive equivalence `B × B^⊥ ≃+ A`, `(b,c) ↦ b + c`. -/
noncomputable def orthSplitEquiv {q : A → QZ} (hq : IsQuadraticForm q) [Fintype A]
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B) :
    B × orthCompl q hq B ≃+ A := by
  classical
  let f : B × orthCompl q hq B →+ A :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := by
        intro p r
        change (p.1.1 + r.1.1) + (p.2.1 + r.2.1) = p.1.1 + p.2.1 + (r.1.1 + r.2.1)
        abel }
  have hf_inj : Function.Injective f := by
    intro p r hpr
    have hmem : p.1.1 - r.1.1 ∈ B := B.sub_mem p.1.2 r.1.2
    have hmem' : p.1.1 - r.1.1 ∈ orthCompl q hq B := by
      have hrw : p.1.1 - r.1.1 = r.2.1 - p.2.1 := by
        have h := hpr
        simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
        have h' := congrArg (fun t => t - r.1.1 - p.2.1) h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'
      rw [hrw]
      exact (orthCompl q hq B).sub_mem r.2.2 p.2.2
    have hzero : p.1.1 - r.1.1 = 0 := by
      have h := (disjoint_iff_inf_le.mp (disjoint_orthCompl hq hB))
        (AddSubgroup.mem_inf.mpr ⟨hmem, hmem'⟩)
      exact AddSubgroup.mem_bot.mp h
    have h1 : p.1 = r.1 := by
      apply Subtype.ext
      exact sub_eq_zero.mp hzero
    have h2 : p.2 = r.2 := by
      apply Subtype.ext
      have h := hpr
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
      rw [h1] at h
      exact add_left_cancel h
    exact Prod.ext h1 h2
  have hf_surj : Function.Surjective f := by
    intro a
    have ha : a ∈ B ⊔ orthCompl q hq B := by rw [sup_orthCompl hq hB]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.mp ha
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  exact AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

lemma q_orthSplitEquiv {q : A → QZ} (hq : IsQuadraticForm q) [Fintype A]
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B) (p : B × orthCompl q hq B) :
    q (orthSplitEquiv hq hB p) = q p.1.1 + q p.2.1 := by
  change q (p.1.1 + p.2.1) = q p.1.1 + q p.2.1
  rw [hq.quad_add, orth_orthCompl hq p.1.2 p.2.2, add_zero]

end OrthogonalSplitting


/-! ## Anti-isometries and reality -/

section AntiIsometry

variable {A : Type*} [AddCommGroup A]

/-- An anti-isometry of a quadratic form: an additive automorphism negating `q`. -/
def IsAntiIsometry (q : A → QZ) (e : A ≃+ A) : Prop := ∀ x, q (e x) = - q x

/-- A quadratic form is real if it admits an anti-isometry. -/
def IsReal (q : A → QZ) : Prop := ∃ e : A ≃+ A, IsAntiIsometry q e

/-- An anti-isometry negates the polar form. -/
lemma antiIsometry_polar {q : A → QZ} (_hq : IsQuadraticForm q) {e : A ≃+ A}
    (he : IsAntiIsometry q e) (x y : A) :
    polar q (e x) (e y) = - polar q x y := by
  have h1 : e x + e y = e (x + y) := (e.map_add x y).symm
  simp only [polar, h1, he (x + y), he x, he y]
  abel

/-- An anti-isometry preserves orthogonality. -/
lemma antiIsometry_orthogonal {q : A → QZ} (hq : IsQuadraticForm q) {e : A ≃+ A}
    (he : IsAntiIsometry q e) {x y : A} (h : polar q x y = 0) :
    polar q (e x) (e y) = 0 := by
  rw [antiIsometry_polar hq he, h, neg_zero]

end AntiIsometry

/-! ## Theorem `q5crit`: extension criterion for anti-isometries -/

section Q5Crit

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **Step (i) ⇒ (ii).** If an anti-isometry `σ` of `A` extends an anti-isometry `φ`
of `B`, then `C = B^⊥` is real (restriction of `σ` to `C`). -/
theorem extends_imp_real {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (_hB : IsNonDegenerateOn q B)
    {φ : B ≃+ B} (_hφ : IsAntiIsometry (fun b : B => q b.1) φ)
    {σ : A ≃+ A} (hσ : IsAntiIsometry q σ)
    (hext : ∀ b : B, σ b.1 = (φ b).1) :
    IsReal (fun c : orthCompl q hq.1 B => q c.1) := by
  classical
  let C := orthCompl q hq.1 B
  -- `σ` maps `C` into `C`
  have hmapC : ∀ c : C, σ c.1 ∈ C := by
    intro c
    rw [mem_orthCompl_iff]
    intro b hb
    -- `b = σ b'` for some `b' ∈ B`
    let b' : B := φ.symm ⟨b, hb⟩
    have hb' : σ b'.1 = b := by
      have := hext b'
      simpa [b'] using this
    have h := antiIsometry_orthogonal hq.1 hσ (c.2 b' b'.2)
    rw [hb'] at h
    exact h
  -- restriction of `σ` to `C`
  let res : C →+ C :=
    { toFun := fun c => ⟨σ c.1, hmapC c⟩
      map_zero' := by
        apply Subtype.ext
        change σ (0 : A) = (0 : A)
        simp
      map_add' := by
        intro c₁ c₂
        apply Subtype.ext
        change σ (c₁.1 + c₂.1) = σ c₁.1 + σ c₂.1
        exact σ.map_add _ _ }
  have hres_inj : Function.Injective res := by
    intro c₁ c₂ h
    have h' : σ c₁.1 = σ c₂.1 := congrArg Subtype.val h
    exact Subtype.ext (σ.injective h')
  have hres_surj : Function.Surjective res :=
    Finite.injective_iff_surjective.mp hres_inj
  let eC : C ≃+ C := AddEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  refine ⟨eC, ?_⟩
  intro c
  change q (σ c.1) = - q c.1
  exact hσ c.1

/-- **Step (ii) ⇒ (iii).** If `C = B^⊥` is real, then every anti-isometry of `B`
extends to an anti-isometry of `A`. -/
theorem real_imp_exists_extension {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (hC : IsReal (fun c : orthCompl q hq.1 B => q c.1))
    (φ : B ≃+ B) (_hφ : IsAntiIsometry (fun b : B => q b.1) φ) :
    ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1 := by
  classical
  let C := orthCompl q hq.1 B
  let e := orthSplitEquiv hq.1 hB
  obtain ⟨τ, hτ⟩ := hC
  let σ : A ≃+ A := e.symm.trans ((φ.prodCongr τ).trans e)
  refine ⟨σ, ?_, ?_⟩
  · -- anti-isometry
    intro a
    set p := e.symm a with hp
    have ha : a = e p := (e.apply_symm_apply a).symm
    have hqsplit : q (e p) = q p.1.1 + q p.2.1 := q_orthSplitEquiv hq.1 hB p
    have hqsplit' : q (e (φ p.1, τ p.2)) = q (φ p.1).1 + q (τ p.2).1 :=
      q_orthSplitEquiv hq.1 hB (φ p.1, τ p.2)
    have h1 : q (σ a) = q (φ p.1).1 + q (τ p.2).1 := by
      change q (e (φ p.1, τ p.2)) = _
      exact hqsplit'
    have hφ' : q (φ p.1).1 = - q p.1.1 := _hφ p.1
    have hτ' : q (τ p.2).1 = - q p.2.1 := hτ p.2
    rw [h1, hφ', hτ', ha, hqsplit]
    abel
  · -- extends `φ`
    intro b
    have hb : e (b, 0) = b.1 := by
      change b.1 + 0 = b.1
      simp
    have hsymm : e.symm b.1 = (b, 0) := by
      apply e.injective
      rw [AddEquiv.apply_symm_apply]
      exact hb.symm
    change e (φ (e.symm b.1).1, τ (e.symm b.1).2) = (φ b).1
    rw [hsymm]
    change e (φ b, τ 0) = (φ b).1
    rw [show τ 0 = 0 from map_zero τ]
    change (φ b).1 + 0 = (φ b).1
    simp

/-- **Theorem `q5crit` (Paper A §9), (i) ⇔ (ii).** For an anti-isometry `φ` of a
polar-non-degenerate subgroup `B ≤ A`, `φ` extends to an anti-isometry of `A`
iff `C = B^⊥` is real. -/
theorem q5crit_extend_iff_real {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (φ : B ≃+ B) (hφ : IsAntiIsometry (fun b : B => q b.1) φ) :
    (∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1)
      ↔ IsReal (fun c : orthCompl q hq.1 B => q c.1) := by
  constructor
  · rintro ⟨σ, hσ, hext⟩
    exact extends_imp_real hq hB hφ hσ hext
  · intro hC
    exact real_imp_exists_extension hq hB hC φ hφ

/-- **Theorem `q5crit` (Paper A §9), (ii) ⇔ (iii).** Every anti-isometry of `B`
extends to an anti-isometry of `A` iff `C = B^⊥` is real. -/
theorem q5crit_all_iff_real {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (φ₀ : B ≃+ B) (hφ₀ : IsAntiIsometry (fun b : B => q b.1) φ₀) :
    (∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
        ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1)
      ↔ IsReal (fun c : orthCompl q hq.1 B => q c.1) := by
  constructor
  · intro hall
    obtain ⟨σ, hσ, hext⟩ := hall φ₀ hφ₀
    exact (q5crit_extend_iff_real hq hB φ₀ hφ₀).mp ⟨σ, hσ, hext⟩
  · intro hC φ hφ
    exact (q5crit_extend_iff_real hq hB φ hφ).mpr hC

/-- **Theorem `q5crit` (Paper A §9), three-way form.** For an anti-isometry `φ` of a
polar-non-degenerate subgroup `B ≤ A`, the three conditions (i) `φ` extends to an
anti-isometry of `A`, (ii) `C = B^⊥` is real, (iii) every anti-isometry of `B`
extends, are equivalent. -/
theorem q5crit {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (φ : B ≃+ B) (hφ : IsAntiIsometry (fun b : B => q b.1) φ) :
    ((∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1)
        ↔ IsReal (fun c : orthCompl q hq.1 B => q c.1)) ∧
      ((∀ ψ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) ψ →
          ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (ψ b).1)
        ↔ IsReal (fun c : orthCompl q hq.1 B => q c.1)) :=
  ⟨q5crit_extend_iff_real hq hB φ hφ, q5crit_all_iff_real hq hB φ hφ⟩

/-- Extension of an anti-isometry of `B` is independent of the chosen anti-isometry. -/
theorem q5crit_independent {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (φ φ' : B ≃+ B) (hφ : IsAntiIsometry (fun b : B => q b.1) φ)
    (hφ' : IsAntiIsometry (fun b : B => q b.1) φ') :
    (∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1)
      ↔ (∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ' b).1) :=
  (q5crit_extend_iff_real hq hB φ hφ).trans (q5crit_extend_iff_real hq hB φ' hφ').symm

/-- **Theorem `q5crit` (Paper A §9), real form.** If `B` and `A` are real, then
every anti-isometry of `B` extends iff `C = B^⊥` is real. -/
theorem q5crit_real_iff {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (_hAreal : IsReal q) (hBreal : IsReal (fun b : B => q b.1)) :
    (∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
        ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1)
      ↔ IsReal (fun c : orthCompl q hq.1 B => q c.1) := by
  obtain ⟨φ₀, hφ₀⟩ := hBreal
  exact q5crit_all_iff_real hq hB φ₀ hφ₀

/-- A subgroup is characteristic if it is invariant under all additive automorphisms. -/
def IsCharacteristic {A : Type*} [AddCommGroup A] (B : AddSubgroup A) : Prop :=
  ∀ e : A ≃+ A, ∀ b ∈ B, e b ∈ B

/-- **Theorem `q5crit` (Paper A §9), characteristic case.** If `B` is non-degenerate
and characteristic in `A` and `A` is real, then `C = B^⊥` is real and every
anti-isometry of `B` extends to an anti-isometry of `A`. -/
theorem q5crit_characteristic {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B)
    (hchar : IsCharacteristic B) (hAreal : IsReal q) :
    IsReal (fun c : orthCompl q hq.1 B => q c.1) ∧
      ∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
        ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1 := by
  classical
  let C := orthCompl q hq.1 B
  obtain ⟨σ, hσ⟩ := hAreal
  -- `σ` maps `C` into `C`
  have hmapC : ∀ c : C, σ c.1 ∈ C := by
    intro c
    rw [mem_orthCompl_iff]
    intro b hb
    let b' : B := ⟨σ.symm b, hchar σ.symm b hb⟩
    have hb' : σ b'.1 = b := by
      simp [b']
    have h := antiIsometry_orthogonal hq.1 hσ (c.2 b' b'.2)
    rw [hb'] at h
    exact h
  let res : C →+ C :=
    { toFun := fun c => ⟨σ c.1, hmapC c⟩
      map_zero' := by
        apply Subtype.ext
        change σ (0 : A) = (0 : A)
        simp
      map_add' := by
        intro c₁ c₂
        apply Subtype.ext
        change σ (c₁.1 + c₂.1) = σ c₁.1 + σ c₂.1
        exact σ.map_add _ _ }
  have hres_inj : Function.Injective res := by
    intro c₁ c₂ h
    have h' : σ c₁.1 = σ c₂.1 := congrArg Subtype.val h
    exact Subtype.ext (σ.injective h')
  have hres_surj : Function.Surjective res :=
    Finite.injective_iff_surjective.mp hres_inj
  let eC : C ≃+ C := AddEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  have hCreal : IsReal (fun c : C => q c.1) := by
    refine ⟨eC, ?_⟩
    intro c
    change q (σ c.1) = - q c.1
    exact hσ c.1
  refine ⟨hCreal, ?_⟩
  intro φ hφ
  exact real_imp_exists_extension hq hB hCreal φ hφ

end Q5Crit

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.sup_orthCompl
#print axioms PaperA.disjoint_orthCompl
#print axioms PaperA.orthSplitEquiv
#print axioms PaperA.q_orthSplitEquiv
#print axioms PaperA.q5crit
#print axioms PaperA.q5crit_extend_iff_real
#print axioms PaperA.q5crit_all_iff_real
#print axioms PaperA.q5crit_independent
#print axioms PaperA.q5crit_real_iff
#print axioms PaperA.q5crit_characteristic


/-!
## Supplementary: Theorem `q5crit` is prime-by-prime on Sylow components

The paper's Theorem `q5crit` (Paper A §9) ends with the sentence
"The criterion is prime-by-prime on Sylow components."

This section proves that clause.  For a finite metric group `(A,q)` and a finite
set `P` of primes containing all prime divisors of `|A|` (e.g.
`P = (Fintype.card A).primeFactors`), every element of `A` is a sum of its
primary components `A_p` (`p ∈ P`), and we show:

* `isReal_iff_primary`: `(A,q)` is real iff every primary component `A_p` is real;
* `q5crit_primaryComponents`: for a polar-non-degenerate subgroup `B ≤ A` and an
  anti-isometry `φ` of `B`,
  - `φ` extends to an anti-isometry of `A` iff for every `p ∈ P` its restriction
    to `B ∩ A_p` extends to an anti-isometry of `A_p`;
  - `C = B^⊥` is real iff every primary component `C_p` of `C` is real.

Together with `q5crit_extend_iff_real` this gives the prime-by-prime criterion.
-/

namespace PaperA

section PrimaryAux

variable {A : Type*} [AddCommGroup A]

lemma IsQuadraticForm.polar_nsmul_left {q : A → QZ} (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q (n • x) y = n • polar q x y := by
  induction n with
  | zero => simp [h.polar_zero_left]
  | succ n ih => rw [succ_nsmul, h.polar_add_left, ih, succ_nsmul]

lemma IsQuadraticForm.polar_nsmul_right {q : A → QZ} (h : IsQuadraticForm q) (n : ℕ) (x y : A) :
    polar q x (n • y) = n • polar q x y := by
  rw [h.polar_symm, h.polar_nsmul_left, h.polar_symm]

lemma polar_sum_left {q : A → QZ} (hq : IsQuadraticForm q) {ι : Type*} (s : Finset ι)
    (f : ι → A) (y : A) :
    polar q (∑ i ∈ s, f i) y = ∑ i ∈ s, polar q (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.polar_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hq.polar_add_left, ih]

lemma polar_sum_right {q : A → QZ} (hq : IsQuadraticForm q) {ι : Type*} (s : Finset ι)
    (f : ι → A) (x : A) :
    polar q x (∑ i ∈ s, f i) = ∑ i ∈ s, polar q x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.polar_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hq.polar_add_right, ih]

end PrimaryAux

section PrimaryDecomposition

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Distinct primary components are orthogonal for the polar form. -/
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

/-- CRT idempotent: for coprime `p^k` and `m` there is `e : ℕ` with
`e ≡ 1 (mod p^k)` and `e ≡ 0 (mod m)`. -/
lemma exists_crt_idem {p k m : ℕ} (hcop : Nat.Coprime (p ^ k) m) :
    ∃ e : ℕ, e ≡ 1 [MOD p ^ k] ∧ e ≡ 0 [MOD m] := by
  obtain ⟨e, he⟩ := Nat.chineseRemainder hcop 1 0
  exact ⟨e, he.1, he.2⟩

/-- **CRT splitting of a finite abelian group.** If `p^k` and `m` are coprime and
`p^k * m = |A|`, then `A = A_p + A[m]`, where `A_p` is the `p`-primary component
and `A[m] = {x : m • x = 0}`. -/
theorem sup_primaryComponent_kerSmul {A : Type*} [AddCommGroup A] [Fintype A]
    {p k m : ℕ} (hcop : Nat.Coprime (p ^ k) m)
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

/-- The `p`-primary component and `A[m]` are disjoint when `p ∤ m`. -/
theorem disjoint_primaryComponent_kerSmul {A : Type*} [AddCommGroup A] [Fintype A]
    {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hcop : Nat.Coprime (p ^ k) m) :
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

/-- Orthogonality of the CRT pieces: `A_p` and `A[m]` are polar-orthogonal. -/
theorem polar_eq_zero_of_primaryComponent_kerSmul {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsQuadraticForm q)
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

/-- Every element of a finite abelian group is a sum of its primary components,
for any finite set `P` of primes containing all prime divisors of `|A|`. -/
lemma exists_primary_sum_aux (P : Finset ℕ) :
    ∀ (A : Type*) [AddCommGroup A] [Fintype A],
      (∀ p ∈ P, p.Prime) →
      (∀ p, p.Prime → p ∣ Fintype.card A → p ∈ P) →
      ∀ x : A, ∃ f : ℕ → A,
        (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧
        ∑ p ∈ P, f p = x := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      intro A _ _ hp hP x
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro p hpP; simp at hpP
      · simp only [Finset.sum_empty]
        by_contra hx
        have hx' : x ≠ 0 := fun h => hx h.symm
        have hord : addOrderOf x ≠ 1 := by
          intro h
          exact hx' ((AddMonoid.addOrderOf_eq_one_iff).mp h)
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hord
        exact absurd (hP q hq (hqd.trans (addOrderOf_dvd_card (x := x)))) (by simp)
  | insert p P hpnotin ih =>
      intro A _ _ hpP hP x
      by_cases hpdiv : p ∣ Fintype.card A
      · let N := Fintype.card A
        let k := N.factorization p
        let m := N / p ^ k
        have hNpos : N ≠ 0 := (Fintype.card_pos (α := A)).ne'
        have hpprime : p.Prime := hpP p (Finset.mem_insert_self p P)
        have hkpos : 0 < k := by
          have h := (Nat.Prime.dvd_iff_one_le_factorization hpprime hNpos).mp hpdiv
          have hk' : 1 ≤ k := by simpa [k, N] using h
          omega
        have hmul : p ^ k * m = N := by
          simpa [k, m, N] using Nat.ordProj_mul_ordCompl_eq_self N p
        have hcop : Nat.Coprime (p ^ k) m := by
          have h := Nat.coprime_ordCompl hpprime hNpos
          simpa [k, m, N] using h.pow_left k
        have hsup : AddCommGroup.primaryComponent A p ⊔ kerSmul A m = ⊤ :=
          sup_primaryComponent_kerSmul (A := A) hcop hmul
        have hxmem : x ∈ AddCommGroup.primaryComponent A p ⊔ kerSmul A m := by
          rw [hsup]; trivial
        obtain ⟨y, hyA, z, hzK, hyzx⟩ := AddSubgroup.mem_sup.mp hxmem
        have hPK : ∀ q, q.Prime → q ∣ Fintype.card (kerSmul A m) → q ∈ P := by
          intro q hq hqK
          have hqA : q ∣ Fintype.card A := by
            have h1 : Nat.card (kerSmul A m) ∣ Nat.card A :=
              AddSubgroup.card_addSubgroup_dvd_card (kerSmul A m)
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
            exact hqK.trans h1
          have hqmem : q ∈ insert p P := hP q hq hqA
          rcases Finset.mem_insert.mp hqmem with hqp | hqP
          · exfalso
            have hpK : p ∣ Fintype.card (kerSmul A m) := by rw [hqp] at hqK; exact hqK
            haveI : Fact p.Prime := ⟨hpprime⟩
            obtain ⟨w, hw⟩ := exists_prime_addOrderOf_dvd_card p hpK
            have hwzero : p • w = 0 :=
              (addOrderOf_dvd_iff_nsmul_eq_zero (x := w) (n := p)).mp (by rw [hw])
            have hwA : (w : A) ∈ AddCommGroup.primaryComponent A p := by
              rw [AddCommGroup.mem_primaryComponent]
              refine ⟨1, ?_⟩
              rw [pow_one]
              have h := congrArg (fun u : kerSmul A m => (u : A)) hwzero
              simpa using h
            have hdisj := disjoint_primaryComponent_kerSmul (A := A) hpprime hkpos hcop
            have hmeminf : (w : A) ∈ AddCommGroup.primaryComponent A p ⊓ kerSmul A m :=
              ⟨hwA, w.2⟩
            have hzeroA : (w : A) = 0 :=
              AddSubgroup.mem_bot.mp ((disjoint_iff_inf_le.mp hdisj) hmeminf)
            have hw0 : w = 0 := Subtype.ext hzeroA
            have h1 : addOrderOf w = 1 := by rw [hw0]; exact addOrderOf_zero
            rw [hw] at h1
            exact hpprime.ne_one h1
          · exact hqP
        obtain ⟨g, hgmem, hgsum⟩ := ih (kerSmul A m)
          (fun q hqP => hpP q (Finset.mem_insert_of_mem hqP)) hPK ⟨z, hzK⟩
        have hgA : ∀ q, q ∈ P → (g q : A) ∈ AddCommGroup.primaryComponent A q := by
          intro q hqP
          obtain ⟨j, hj⟩ := AddCommGroup.mem_primaryComponent.mp (hgmem q hqP)
          rw [AddCommGroup.mem_primaryComponent]
          refine ⟨j, ?_⟩
          have h := congrArg (fun u : kerSmul A m => (u : A)) hj
          simpa using h
        let f : ℕ → A := fun q => if q = p then y else (g q : A)
        refine ⟨f, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqP
          · simp [f, hyA]
          · have hqp : q ≠ p := fun h => hpnotin (h ▸ hqP)
            simp [f, hqp, hgA q hqP]
        · rw [Finset.sum_insert hpnotin]
          have hfp : f p = y := by simp [f]
          have hrest : ∑ q ∈ P, f q = z := by
            have hfeq : ∀ q ∈ P, f q = (g q : A) := by
              intro q hqP
              have hqp : q ≠ p := fun h => hpnotin (h ▸ hqP)
              simp [f, hqp]
            rw [Finset.sum_congr rfl hfeq]
            have hval := congrArg (fun u : kerSmul A m => (u : A)) hgsum
            simpa using hval
          rw [hfp, hrest, hyzx]
      · have hP' : ∀ q, q.Prime → q ∣ Fintype.card A → q ∈ P := by
          intro q hq hqd
          rcases Finset.mem_insert.mp (hP q hq hqd) with hqp | hqP
          · exact absurd (hqp ▸ hqd) hpdiv
          · exact hqP
        obtain ⟨f, hf, hsum⟩ := ih A (fun q hqP => hpP q (Finset.mem_insert_of_mem hqP)) hP' x
        refine ⟨fun q => if q = p then 0 else f q, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqP
          · simp
          · have hqp : q ≠ p := fun h => hpnotin (h ▸ hqP)
            simp [hqp, hf q hqP]
        · rw [Finset.sum_insert hpnotin]
          have hzero : (if p = p then (0 : A) else f p) = 0 := by simp
          rw [hzero, zero_add]
          have hcongr : ∀ q ∈ P, (if q = p then (0 : A) else f q) = f q := by
            intro q hqP
            have hqp : q ≠ p := fun h => hpnotin (h ▸ hqP)
            simp [hqp]
          rw [Finset.sum_congr rfl hcongr]
          exact hsum

/-- Restriction of a finite metric form to a non-degenerate subgroup. -/
lemma isFiniteMetricGroup_restrict {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (B : AddSubgroup A) (hB : IsNonDegenerateOn q B) :
    IsFiniteMetricGroup (fun b : B => q b.1) := by
  refine ⟨⟨hq.1.map_zero, fun b => hq.1.map_neg b.1, fun x y z => hq.1.polar_add_left x.1 y.1 z.1,
    fun x y z => hq.1.polar_add_right x.1 y.1 z.1⟩, ?_⟩
  intro x hx
  apply Subtype.ext
  exact hB x.1 x.2 (fun y hy => hx ⟨y, hy⟩)

/-- Non-degeneracy of the restriction to each primary component. -/
lemma isNonDegenerate_primaryComponent {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hspan : ∀ x : A, ∃ f : ℕ → A,
      (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧ ∑ p ∈ P, f p = x)
    (p₀ : ℕ) (hp₀ : p₀ ∈ P) :
    IsNonDegenerate (fun x : AddCommGroup.primaryComponent A p₀ => q x.1) := by
  intro x hx
  apply Subtype.ext
  apply hq.2 x.1
  intro z
  obtain ⟨f, hf, hsum⟩ := hspan z
  rw [← hsum, polar_sum_right hq.1]
  apply Finset.sum_eq_zero
  intro p hpP
  by_cases hpp : p = p₀
  · subst hpp
    have hmem : f p ∈ AddCommGroup.primaryComponent A p := hf p hpP
    have h := hx ⟨f p, hmem⟩
    simpa [polar] using h
  · exact polar_primaryComponent_eq_zero hq.1 (hp p₀ hp₀) (hp p hpP) (Ne.symm hpp)
      x.2 (hf p hpP)

/-- Sum of the components over the subtype of primes `P`. -/
noncomputable def prodToA (P : Finset ℕ) :
    ((p : P) → AddCommGroup.primaryComponent A p.1) →+ A where
  toFun := fun f => ∑ p : P, (f p : A)
  map_zero' := by simp
  map_add' := by
    intro f g
    simp only [Pi.add_apply, AddSubgroup.coe_add]
    exact Finset.sum_add_distrib

lemma prodToA_surjective (P : Finset ℕ)
    (hspan : ∀ x : A, ∃ f : ℕ → A,
      (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧ ∑ p ∈ P, f p = x) :
    Function.Surjective (prodToA (A := A) P) := by
  intro x
  obtain ⟨f, hf, hsum⟩ := hspan x
  refine ⟨fun p : P => ⟨f p.1, hf p.1 p.2⟩, ?_⟩
  show ∑ p : P, f p.1 = x
  rw [Finset.sum_coe_sort]
  exact hsum

lemma prodToA_injective (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hspan : ∀ x : A, ∃ f : ℕ → A,
      (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧ ∑ p ∈ P, f p = x)
    {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    Function.Injective (prodToA (A := A) P) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  funext p₀
  have hnd := isNonDegenerate_primaryComponent hq P hp hspan p₀.1 p₀.2
  apply hnd (f p₀)
  intro y
  have hsum0 : ∑ p : P, (f p : A) = 0 := hf
  have hzero : polar q (∑ p : P, (f p : A)) y.1 = 0 := by
    rw [hsum0]
    exact hq.1.polar_zero_left y.1
  rw [polar_sum_left hq.1] at hzero
  have hsingle : ∑ p : P, polar q (f p : A) y.1 = polar q (f p₀ : A) y.1 :=
    Finset.sum_eq_single p₀
      (fun p _ hne => polar_primaryComponent_eq_zero hq.1 (hp p p.2) (hp p₀ p₀.2)
        (fun h => hne (Subtype.ext h)) (f p).2 y.2)
      (fun hnot => absurd (Finset.mem_univ p₀) hnot)
  have hterm : polar q (f p₀ : A) y.1 = 0 := by
    rw [← hsingle, hzero]
  simpa [polar] using hterm

/-- Primary decomposition equivalence `A ≃+ ∏_p A_p`. -/
noncomputable def prodEquiv (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hspan : ∀ x : A, ∃ f : ℕ → A,
      (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧ ∑ p ∈ P, f p = x)
    {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    ((p : P) → AddCommGroup.primaryComponent A p.1) ≃+ A :=
  AddEquiv.ofBijective (prodToA (A := A) P)
    ⟨prodToA_injective P hp hspan hq, prodToA_surjective P hspan⟩

/-- Additivity of `q` over a sum of pairwise polar-orthogonal primary components. -/
lemma q_sum_primary_finset {q : A → QZ} (hq : IsQuadraticForm q) :
    ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (f : ℕ → A)
      (hf : ∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p),
      q (∑ p ∈ P, f p) = ∑ p ∈ P, q (f p) := by
  classical
  intro P
  induction P using Finset.induction_on with
  | empty =>
      intro hp f hf
      simp [hq.map_zero]
  | insert a s ha ih =>
      intro hp f hf
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hq.quad_add]
      have horth : polar q (f a) (∑ p ∈ s, f p) = 0 := by
        rw [polar_sum_right hq]
        apply Finset.sum_eq_zero
        intro p hp_s
        exact polar_primaryComponent_eq_zero hq (hp a (Finset.mem_insert_self a s))
          (hp p (Finset.mem_insert_of_mem hp_s))
          (fun h => ha (by simpa [h] using hp_s))
          (hf a (Finset.mem_insert_self a s))
          (hf p (Finset.mem_insert_of_mem hp_s))
      rw [horth, add_zero, ih
        (fun p hp_s => hp p (Finset.mem_insert_of_mem hp_s)) f
        (fun p hp_s => hf p (Finset.mem_insert_of_mem hp_s))]

lemma q_prodEquiv_apply {q : A → QZ} (hq : IsFiniteMetricGroup q) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (hspan : ∀ x : A, ∃ f : ℕ → A,
      (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧ ∑ p ∈ P, f p = x)
    (f : (p : P) → AddCommGroup.primaryComponent A p.1) :
    q (prodEquiv P hp hspan hq f) = ∑ p : P, q (f p).1 := by
  have hval : (prodEquiv P hp hspan hq f : A) = ∑ p : P, (f p : A) := rfl
  let g : ℕ → A := fun p => if h : p ∈ P then (f ⟨p, h⟩ : A) else 0
  have hsum_eq : ∑ p : P, (f p : A) = ∑ p ∈ P, g p := by
    have h1 : ∑ p : P, (f p : A) = ∑ p : P, g p := by
      apply Finset.sum_congr rfl
      intro p _
      simp [g, p.2]
    rw [h1, Finset.sum_coe_sort]
  have hR : ∑ p : P, q (f p).1 = ∑ p ∈ P, q (g p) := by
    have h1 : ∑ p : P, q (f p).1 = ∑ p : P, q (g p.1) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [g, p.2]
    rw [h1]
    exact Finset.sum_coe_sort P (fun p => q (g p))
  rw [hval, hsum_eq, q_sum_primary_finset hq.1 P hp g (fun p hpP => by
    simp only [g, dif_pos hpP]; exact (f ⟨p, hpP⟩).2)]
  exact hR.symm

/-- `(A,q)` is real iff every primary component is real. -/
theorem isReal_iff_primary {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hspan : ∀ x : A, ∃ f : ℕ → A,
      (∀ p ∈ P, f p ∈ AddCommGroup.primaryComponent A p) ∧ ∑ p ∈ P, f p = x) :
    IsReal q ↔ ∀ p : P, IsReal (fun x : AddCommGroup.primaryComponent A p.1 => q x.1) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ p
    have hmap : ∀ x : AddCommGroup.primaryComponent A p.1,
        σ x.1 ∈ AddCommGroup.primaryComponent A p.1 := by
      intro x
      have hxmem : x.1 ∈ AddCommGroup.primaryComponent A p.1 := x.2
      rw [AddCommGroup.mem_primaryComponent] at hxmem
      obtain ⟨k, hk⟩ := hxmem
      rw [AddCommGroup.mem_primaryComponent]
      refine ⟨k, ?_⟩
      rw [← map_nsmul σ ((p : ℕ) ^ k) x.1, hk, map_zero]
    let f : AddCommGroup.primaryComponent A p.1 →+
        AddCommGroup.primaryComponent A p.1 :=
      { toFun := fun x => ⟨σ x.1, hmap x⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := by intro x y; apply Subtype.ext; exact σ.map_add x.1 y.1 }
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      exact σ.injective (congrArg (fun u : AddCommGroup.primaryComponent A p.1 => (u : A)) hxy)
    let σp : AddCommGroup.primaryComponent A p.1 ≃+
        AddCommGroup.primaryComponent A p.1 :=
      AddEquiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    refine ⟨σp, ?_⟩
    intro x
    exact hσ x.1
  · intro h
    choose σ hσ using h
    let e := prodEquiv P hp hspan hq
    let π : ((p : P) → AddCommGroup.primaryComponent A p.1) ≃+
        ((p : P) → AddCommGroup.primaryComponent A p.1) :=
      AddEquiv.piCongrRight (fun p : P => σ p)
    let σA : A ≃+ A := e.symm.trans (π.trans e)
    refine ⟨σA, ?_⟩
    intro x
    change q (e (π (e.symm x))) = - q x
    rw [q_prodEquiv_apply hq P hp hspan (π (e.symm x))]
    conv_rhs => rw [← e.apply_symm_apply x]
    rw [q_prodEquiv_apply hq P hp hspan (e.symm x)]
    have hterm : ∀ p : P, q ((π (e.symm x) p)).1 = - q ((e.symm x) p).1 := by
      intro p
      exact hσ p (e.symm x p)
    calc ∑ p : P, q ((π (e.symm x) p)).1
        = ∑ p : P, (- q ((e.symm x) p).1) := Finset.sum_congr rfl (fun p _ => hterm p)
      _ = - ∑ p : P, q ((e.symm x) p).1 := by
            simpa using Finset.sum_neg_distrib (s := Finset.univ)
              (f := fun p : P => q ((e.symm x) p).1)

/-- **Prime-by-prime form of Theorem `q5crit`.**  For a finite metric group `(A,q)`,
a polar-non-degenerate subgroup `B ≤ A` and an anti-isometry `φ` of `B`:

* `φ` extends to an anti-isometry of `A` iff for every `p ∈ P` its restriction to
  `B ∩ A_p` extends to an anti-isometry of the primary component `A_p`;
* `C = B^⊥` is real iff every primary component `C_p` of `C` is real. -/
theorem q5crit_primaryComponents {q : A → QZ} (hq : IsFiniteMetricGroup q)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hP : ∀ p, p.Prime → p ∣ Fintype.card A → p ∈ P)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B) (φ : B ≃+ B)
    (hφ : IsAntiIsometry (fun b : B => q b.1) φ) :
    ((∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1) ↔
        ∀ p : P, ∃ σp : AddCommGroup.primaryComponent A p.1 ≃+
            AddCommGroup.primaryComponent A p.1,
          IsAntiIsometry (fun x : AddCommGroup.primaryComponent A p.1 => q x.1) σp ∧
          ∀ (b : B) (hb : b.1 ∈ AddCommGroup.primaryComponent A p.1),
            (σp ⟨b.1, hb⟩).1 = (φ b).1) ∧
      (IsReal (fun c : orthCompl q hq.1 B => q c.1) ↔
        ∀ p : P, IsReal (fun c : AddCommGroup.primaryComponent (orthCompl q hq.1 B) p.1
          => q c.1.1)) := by
  classical
  have hspanA := exists_primary_sum_aux P A hp hP
  constructor
  · constructor
    · intro hext p
      obtain ⟨σ, hσ, hσext⟩ := hext
      have hmap : ∀ x : AddCommGroup.primaryComponent A p.1,
          σ x.1 ∈ AddCommGroup.primaryComponent A p.1 := by
        intro x
        have hxmem : x.1 ∈ AddCommGroup.primaryComponent A p.1 := x.2
        rw [AddCommGroup.mem_primaryComponent] at hxmem
        obtain ⟨k, hk⟩ := hxmem
        rw [AddCommGroup.mem_primaryComponent]
        refine ⟨k, ?_⟩
        rw [← map_nsmul σ ((p : ℕ) ^ k) x.1, hk, map_zero]
      let f : AddCommGroup.primaryComponent A p.1 →+
          AddCommGroup.primaryComponent A p.1 :=
        { toFun := fun x => ⟨σ x.1, hmap x⟩
          map_zero' := by apply Subtype.ext; simp
          map_add' := by intro x y; apply Subtype.ext; exact σ.map_add x.1 y.1 }
      have hinj : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        exact σ.injective (congrArg (fun u : AddCommGroup.primaryComponent A p.1 => (u : A)) hxy)
      let σp : AddCommGroup.primaryComponent A p.1 ≃+
          AddCommGroup.primaryComponent A p.1 :=
        AddEquiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
      refine ⟨σp, ?_, ?_⟩
      · intro x
        exact hσ x.1
      · intro b hb
        have h1 : (σp ⟨b.1, hb⟩).1 = σ b.1 := rfl
        rw [h1, hσext b]
    · intro hall
      choose σp hσp using hall
      let eA := prodEquiv (A := A) P hp hspanA hq
      let π : ((p : P) → AddCommGroup.primaryComponent A p.1) ≃+
          ((p : P) → AddCommGroup.primaryComponent A p.1) :=
        AddEquiv.piCongrRight (fun p : P => σp p)
      let σ : A ≃+ A := eA.symm.trans (π.trans eA)
      refine ⟨σ, ?_, ?_⟩
      · intro x
        change q (eA (π (eA.symm x))) = - q x
        rw [q_prodEquiv_apply hq P hp hspanA (π (eA.symm x))]
        conv_rhs => rw [← eA.apply_symm_apply x]
        rw [q_prodEquiv_apply hq P hp hspanA (eA.symm x)]
        have hterm : ∀ p : P, q ((π (eA.symm x) p)).1 = - q ((eA.symm x p)).1 := by
          intro p
          exact (hσp p).1 (eA.symm x p)
        calc ∑ p : P, q ((π (eA.symm x) p)).1
            = ∑ p : P, (- q ((eA.symm x p)).1) := Finset.sum_congr rfl (fun p _ => hterm p)
          _ = - ∑ p : P, q ((eA.symm x p)).1 := by
                simpa using Finset.sum_neg_distrib (s := Finset.univ)
                  (f := fun p : P => q ((eA.symm x p)).1)
      · intro b
        have hPB : ∀ q, q.Prime → q ∣ Fintype.card B → q ∈ P := by
          intro q hq' hqd
          have h1 : Nat.card B ∣ Nat.card A := AddSubgroup.card_addSubgroup_dvd_card B
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
          exact hP q hq' (hqd.trans h1)
        have hspanB := exists_primary_sum_aux P B hp hPB
        have hqB : IsFiniteMetricGroup (fun b : B => q b.1) :=
          isFiniteMetricGroup_restrict hq B hB
        let eB := prodEquiv (A := B) P hp hspanB hqB
        let g : (p : P) → AddCommGroup.primaryComponent B p.1 := eB.symm b
        have hbdec : (∑ p : P, (g p : B)) = b := eB.apply_symm_apply b
        have hgb : ∀ p : P, (g p : B).1 ∈ AddCommGroup.primaryComponent A p.1 := by
          intro p
          obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (g p).2
          rw [AddCommGroup.mem_primaryComponent]
          refine ⟨k, ?_⟩
          have h := congrArg (fun u : B => (u : A)) hk
          simpa using h
        have heA_symm : eA.symm b.1 = (fun p : P =>
            (⟨(g p : B).1, hgb p⟩ : AddCommGroup.primaryComponent A p.1)) := by
          apply eA.injective
          rw [eA.apply_symm_apply]
          show b.1 = (∑ p : P, ((⟨(g p : B).1, hgb p⟩ :
              AddCommGroup.primaryComponent A p.1) : A))
          have hcongr : (fun p : P => ((⟨(g p : B).1, hgb p⟩ :
              AddCommGroup.primaryComponent A p.1) : A)) = (fun p : P => ((g p : B) : A)) := rfl
          rw [hcongr]
          have h2 := congrArg (fun u : B => (u : A)) hbdec
          simpa using h2.symm
        change eA (π (eA.symm b.1)) = (φ b).1
        rw [heA_symm]
        show (∑ p : P, ((σp p ⟨(g p : B).1, hgb p⟩ :
            AddCommGroup.primaryComponent A p.1) : A)) = (φ b).1
        have hterm : ∀ p : P, ((σp p ⟨(g p : B).1, hgb p⟩ :
            AddCommGroup.primaryComponent A p.1) : A) =
            (φ ⟨(g p : B).1, (g p : B).2⟩).1 := by
          intro p
          exact (hσp p).2 ⟨(g p : B).1, (g p : B).2⟩ (hgb p)
        rw [Finset.sum_congr rfl (fun p _ => hterm p)]
        have hsum := map_sum φ (fun p : P => g p) Finset.univ
        rw [hbdec] at hsum
        have hval := congrArg (fun u : B => (u : A)) hsum
        simpa using hval.symm
  · have hCnd : IsNonDegenerateOn q (orthCompl q hq.1 B) := by
      intro x hx hxorth
      apply hq.2 x
      intro z
      have hz : z ∈ B ⊔ orthCompl q hq.1 B := by
        rw [sup_orthCompl hq.1 hB]; trivial
      obtain ⟨b, hb, c, hc, hbc⟩ := AddSubgroup.mem_sup.mp hz
      rw [← hbc, hq.1.polar_add_right, hxorth c hc]
      have hxb : polar q x b = 0 := hx b hb
      rw [hxb, zero_add]
    have hCmetric : IsFiniteMetricGroup (fun c : orthCompl q hq.1 B => q c.1) :=
      isFiniteMetricGroup_restrict hq (orthCompl q hq.1 B) hCnd
    have hPC : ∀ p, p.Prime → p ∣ Fintype.card (orthCompl q hq.1 B) → p ∈ P := by
      intro p hp' hpd
      have h1 : Nat.card (orthCompl q hq.1 B) ∣ Nat.card A :=
        AddSubgroup.card_addSubgroup_dvd_card (orthCompl q hq.1 B)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact hP p hp' (hpd.trans h1)
    have hspanC := exists_primary_sum_aux P (orthCompl q hq.1 B) hp hPC
    exact isReal_iff_primary hCmetric P hp hspanC

/-- **Theorem `q5crit`, prime-by-prime on Sylow components** (with `P` the set of
prime divisors of `|A|`). -/
theorem q5crit_prime_by_prime {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {B : AddSubgroup A} (hB : IsNonDegenerateOn q B) (φ : B ≃+ B)
    (hφ : IsAntiIsometry (fun b : B => q b.1) φ) :
    ((∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1) ↔
        ∀ p : (Fintype.card A).primeFactors, ∃ σp :
            AddCommGroup.primaryComponent A p.1 ≃+
            AddCommGroup.primaryComponent A p.1,
          IsAntiIsometry (fun x : AddCommGroup.primaryComponent A p.1 => q x.1) σp ∧
          ∀ (b : B) (hb : b.1 ∈ AddCommGroup.primaryComponent A p.1),
            (σp ⟨b.1, hb⟩).1 = (φ b).1) ∧
      (IsReal (fun c : orthCompl q hq.1 B => q c.1) ↔
        ∀ p : (Fintype.card A).primeFactors,
          IsReal (fun c : AddCommGroup.primaryComponent (orthCompl q hq.1 B) p.1
            => q c.1.1)) :=
  q5crit_primaryComponents hq _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp hd => Nat.mem_primeFactors.mpr ⟨hp, hd, (Fintype.card_pos (α := A)).ne'⟩)
    hB φ hφ

end PrimaryDecomposition

/-! ## Axiom audit (new declarations) -/

#print axioms PaperA.isReal_iff_primary
#print axioms PaperA.q5crit_primaryComponents
#print axioms PaperA.q5crit_prime_by_prime
#print axioms PaperA.prodEquiv
#print axioms PaperA.exists_primary_sum_aux

end PaperA


/-! ======================================================================
    ADDED: Gauss sums, phases, orthogonal sums and Theorem 2.3 partial results
    ====================================================================== -/

namespace PaperA

open scoped Classical

/-! ### The exponential character `ℝ/ℤ → ℂ` (copied from `PaperA_Core`) -/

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

lemma cexp_zsmul (n : ℤ) (x : QZ) : cexp (n • x) = cexp x ^ n := by
  unfold cexp
  rw [AddCircle.toCircle_zsmul]
  simp only [Circle.coe_zpow]

lemma cexp_nsmul (n : ℕ) (x : QZ) : cexp (n • x) = cexp x ^ n := by
  unfold cexp
  rw [AddCircle.toCircle_nsmul]
  simp only [Circle.coe_pow]

/-! ### The additive character `b(x, ·)` -/

def polarHom {A : Type*} [AddCommGroup A] (q : A → QZ) (h : IsQuadraticForm q) (x : A) :
    A →+ QZ where
  toFun := fun y => polar q x y
  map_zero' := h.polar_zero_right x
  map_add' := h.polar_add_right x

/-! ### Two forms are isometric -/

/-- Two quadratic forms are isometric if an additive equivalence identifies them. -/
def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-! ### Gauss sums, orthogonal sums, phases (copied from `PaperA_Core`) -/

/-! ## Gauss sums -/

section GaussSum

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The (unnormalised) Gauss sum `G(q) = ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def gaussSum (q : A → QZ) : ℂ :=
  ∑ a : A, cexp (q a)

/-- The normalised Gauss sum `τ(q) = |A|^{-1/2} ∑_{a ∈ A} exp(2πi q(a))`. -/
noncomputable def tau (q : A → QZ) : ℂ :=
  gaussSum q / (Real.sqrt (Fintype.card A) : ℂ)

lemma gaussSum_neg (q : A → QZ) : gaussSum (-q) = star (gaussSum q) := by
  simp only [gaussSum, Pi.neg_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cexp_neg]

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

/-- The bijection `(a, b) ↦ (a - b, b)` of `A × A`. -/
def subBotEquiv (A : Type*) [AddCommGroup A] : A × A ≃ A × A where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- **Unit modulus of the Gauss sum** (the identity behind the definition of `c(A,q)`):
for a non-degenerate quadratic form, `G(q) * conj G(q) = |A|`, i.e. `|τ(q)| = 1`. -/
theorem gaussSum_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    gaussSum q * star (gaussSum q) = (Fintype.card A : ℂ) := by
  obtain ⟨hform, hnd⟩ := hq
  have hstar : star (gaussSum q) = ∑ b : A, cexp (-q b) := by
    simp only [gaussSum, star_sum]
    exact Finset.sum_congr rfl fun b _ => (cexp_neg (q b)).symm
  calc gaussSum q * star (gaussSum q)
      = ∑ a : A, ∑ b : A, cexp (q a) * cexp (-q b) := by
          rw [hstar, gaussSum]
          simp only [Finset.sum_mul_sum]
    _ = ∑ a : A, ∑ b : A, cexp (q a - q b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← cexp_add]
          congr 1
          abel
    _ = ∑ u : A, ∑ b : A, cexp (q u + polar q u b) := by
          rw [← Fintype.sum_prod_type (f := fun p : A × A => cexp (q p.1 - q p.2)),
            ← Fintype.sum_prod_type (f := fun p : A × A => cexp (q p.1 + polar q p.1 p.2))]
          refine Fintype.sum_equiv (subBotEquiv A) _ _ fun p => ?_
          simp only [subBotEquiv, Equiv.coe_fn_mk, Function.comp_apply]
          have hqadd := hform.quad_add (p.1 - p.2) p.2
          rw [sub_add_cancel] at hqadd
          rw [hqadd]
          congr 1
          abel
    _ = ∑ u : A, cexp (q u) * ∑ b : A, cexp (polar q u b) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => cexp_add _ _
    _ = (Fintype.card A : ℂ) := by
          have hzero : ∀ u : A, u ≠ 0 → ∑ b : A, cexp (polar q u b) = 0 := by
            intro u hu
            refine sum_cexp_addHom_eq_zero (φ := polarHom q hform u) ?_
            intro hφ
            apply hu
            apply hnd u
            intro y
            have := congrArg (fun f : A →+ QZ => f y) hφ
            simpa [polarHom] using this
          rw [Finset.sum_eq_single (0 : A)]
          · simp [hform.polar_zero_left, hform.map_zero]
          · intro u _ hu
            rw [hzero u hu, mul_zero]
          · simp

lemma tau_mul_star {q : A → QZ} (hq : IsFiniteMetricGroup q) :
    tau q * star (tau q) = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card A) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hcard).ne'
  have hstar : star (tau q) = star (gaussSum q) / (Real.sqrt (Fintype.card A) : ℂ) := by
    simp [tau]
  rw [hstar, tau, div_mul_div_comm, gaussSum_mul_star hq]
  have hsq2 : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ)
      = (Fintype.card A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  rw [hsq2]
  push_cast
  exact div_self (by exact_mod_cast (Fintype.card_ne_zero))

lemma tau_ne_zero {q : A → QZ} (hq : IsFiniteMetricGroup q) : tau q ≠ 0 := by
  intro h
  have := tau_mul_star hq
  rw [h, zero_mul] at this
  exact zero_ne_one this

lemma norm_tau {q : A → QZ} (hq : IsFiniteMetricGroup q) : ‖tau q‖ = 1 := by
  have h := tau_mul_star hq
  have h2 : ‖tau q‖ ^ 2 = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at this
    calc ‖tau q‖ ^ 2 = ‖tau q‖ * ‖tau q‖ := by ring
      _ = 1 := by simpa [sq] using this
  have h3 : 0 ≤ ‖tau q‖ := norm_nonneg _
  nlinarith

/-! ## The Gauss-sum phase `c(A,q) ∈ ℤ/8` -/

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

lemma hasPhase_unique {q : A → QZ} (hq : IsFiniteMetricGroup q) {c c' : ZMod 8}
    (h : HasPhase q c) (h' : HasPhase q c') : c = c' := by
  have heq : zeta8 ^ c.val = zeta8 ^ c'.val := by
    rw [← h, ← h']
  have hv := zeta8_pow_inj (ZMod.val_lt c) (ZMod.val_lt c') heq
  exact ZMod.val_injective 8 hv

/-- Additivity of the Gauss-sum phase under orthogonal sums (Paper A, after Def. 2.1):
`c(A ⊕ A') = c(A) + c(A')`. -/
lemma hasPhase_orth {B : Type*} [AddCommGroup B] [Fintype B] {q₁ : A → QZ} {q₂ : B → QZ}
    {c₁ c₂ : ZMod 8} (h₁ : HasPhase q₁ c₁) (h₂ : HasPhase q₂ c₂) :
    HasPhase (orth q₁ q₂) (c₁ + c₂) := by
  rw [HasPhase] at h₁ h₂ ⊢
  rw [tau_orth, h₁, h₂, ← pow_add, ZMod.val_add c₁ c₂]
  exact zeta8_pow_mod (c₁.val + c₂.val)

/-- `star ζ₈ = ζ₈ ^ 7`. -/
lemma star_zeta8 : star zeta8 = zeta8 ^ 7 := by
  have hz : zeta8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [zeta8]
    congr 1
    push_cast
    ring
  have hnorm : ‖zeta8‖ = 1 := by
    rw [hz]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  have hmul : zeta8 * star zeta8 = 1 := by
    have h := Complex.mul_conj zeta8
    rw [Complex.normSq_eq_norm_sq, hnorm] at h
    simpa using h
  rw [(inv_eq_of_mul_eq_one_right hmul).symm]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact zeta8_pow_eight)

/-- Negation: `c(A, -q) = -c(A, q)`. -/
lemma hasPhase_neg {q : A → QZ} {c : ZMod 8} (h : HasPhase q c) : HasPhase (-q) (-c) := by
  rw [HasPhase] at h ⊢
  have hτ : tau (-q) = star (tau q) := by
    simp only [tau, gaussSum_neg, star_div₀]
    simp
  rw [hτ, h]
  by_cases hc : c = 0
  · subst hc
    simp
  · haveI : NeZero c := ⟨hc⟩
    rw [ZMod.val_neg_of_ne_zero c, star_pow, star_zeta8, ← pow_mul]
    rw [zeta8_pow_mod (7 * c.val), zeta8_pow_mod (8 - c.val)]
    have hlt : c.val < 8 := ZMod.val_lt c
    have hpos : 0 < c.val := by
      rcases Nat.eq_zero_or_pos c.val with h0 | h0
      · exact absurd (ZMod.val_injective 8 (by simpa using h0)) hc
      · exact h0
    congr 1
    omega

/-! ## WP1 of the Milgram roadmap: invariance under isometries and the product rule -/

section WP1

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]

/-- The (unnormalised) Gauss sum is invariant under an additive equivalence that
preserves the quadratic form. -/
lemma gaussSum_congr (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) : gaussSum q' = gaussSum q := by
  unfold gaussSum
  rw [← Equiv.sum_comp e.toEquiv (fun b => cexp (q' b))]
  exact Finset.sum_congr rfl fun a _ => by
    exact congrArg (fun z => cexp z) (h a)

/-- The normalised Gauss sum `τ` is invariant under an additive equivalence that
preserves the quadratic form. -/
lemma tau_congr (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) : tau q' = tau q := by
  unfold tau
  rw [gaussSum_congr e h]
  have hcard : Fintype.card B = Fintype.card A := Fintype.card_congr e.symm.toEquiv
  rw [hcard]

/-- The Gauss-sum phase is invariant under an additive equivalence preserving the
form. -/
lemma hasPhase_congr (e : A ≃+ B) {q : A → QZ} {q' : B → QZ}
    (h : ∀ x, q' (e x) = q x) {c : ZMod 8} (hc : HasPhase q c) : HasPhase q' c := by
  unfold HasPhase at hc ⊢
  rw [tau_congr e h]
  exact hc

/-- Existence of a Gauss-sum phase is stable under orthogonal sums. -/
lemma hasPhase_exists_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : ∃ c, HasPhase q₁ c) (h₂ : ∃ c, HasPhase q₂ c) :
    ∃ c, HasPhase (orth q₁ q₂) c := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  exact ⟨c₁ + c₂, hasPhase_orth hc₁ hc₂⟩

/-- `τ(q)^8 = 1` is stable under orthogonal sums. -/
lemma tau_pow_eight_orth {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : tau q₁ ^ 8 = 1) (h₂ : tau q₂ ^ 8 = 1) : tau (orth q₁ q₂) ^ 8 = 1 := by
  rw [tau_orth, mul_pow, h₁, h₂, mul_one]

end WP1

end GaussSum

/-! ### Orthogonal sums of finite metric groups -/

lemma isFiniteMetricGroup_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {q₁ : A → QZ} {q₂ : B → QZ}
    (h₁ : IsFiniteMetricGroup q₁) (h₂ : IsFiniteMetricGroup q₂) :
    IsFiniteMetricGroup (orth q₁ q₂) :=
  ⟨isQuadraticForm_orth h₁.1 h₂.1, isNonDegenerate_orth h₁.1 h₂.1 h₁.2 h₂.2⟩

/-! ### Unconditional parts of Theorem 2.3 (realification) -/

/-- `τ(-q) = conj τ(q)`. -/
lemma tau_neg {A : Type*} [AddCommGroup A] [Fintype A] (q : A → QZ) :
    tau (-q) = star (tau q) := by
  simp only [tau, gaussSum_neg, star_div₀]
  simp

/-- **A real finite metric group has `τ = ±1`.** -/
theorem tau_eq_one_or_neg_one_of_isReal {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) (hreal : IsReal q) :
    tau q = 1 ∨ tau q = -1 := by
  obtain ⟨e, he⟩ := hreal
  have hcongr : tau (-q) = tau q := tau_congr e (fun x => by simp [he x])
  have hre : star (tau q) = tau q := by rw [← tau_neg, hcongr]
  have hnorm : ‖tau q‖ = 1 := norm_tau hq
  have him : (tau q).im = 0 := by
    have h := congrArg Complex.im hre
    simp at h
    linarith
  have hz : tau q = ((tau q).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  have habs : |(tau q).re| = 1 := by
    have h := hnorm
    rw [hz] at h
    simpa [Complex.norm_real] using h
  have hsq : (tau q).re ^ 2 = 1 := by
    have h := sq_abs (tau q).re
    rw [habs] at h
    linarith [h]
  have hpm : (tau q).re = 1 ∨ (tau q).re = -1 := by
    have h1 : ((tau q).re - 1) * ((tau q).re + 1) = 0 := by nlinarith [hsq]
    rcases mul_eq_zero.mp h1 with h | h
    · left; linarith
    · right; linarith
  rcases hpm with h | h
  · left; rw [hz, h]; simp
  · right; rw [hz, h]; simp

/-- `ζ₈ ^ 4 = -1`. -/
lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8_pow_eq_exp]
  have h : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- If `τ(q) = ±1` then the Gauss-sum phase of `q` is `0` or `4` mod `8`. -/
lemma hasPhase_eq_zero_or_four_of_pm_one {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} {c : ZMod 8} (hc : HasPhase q c) (hpm : tau q = 1 ∨ tau q = -1) :
    c = 0 ∨ c = 4 := by
  rw [HasPhase] at hc
  rcases hpm with h | h
  · left
    have h0 : zeta8 ^ c.val = zeta8 ^ 0 := by rw [← hc, h, pow_zero]
    have hv := zeta8_pow_inj (ZMod.val_lt c) (by norm_num) h0
    refine ZMod.val_injective 8 ?_
    simpa using hv
  · right
    have h0 : zeta8 ^ c.val = zeta8 ^ 4 := by rw [← hc, h, zeta8_pow_four]
    have hv := zeta8_pow_inj (ZMod.val_lt c) (by norm_num) h0
    refine ZMod.val_injective 8 ?_
    rw [hv]
    decide

/-- **Theorem 2.3, support identity: a real form has phase `0` or `4` mod `8`.** -/
theorem hasPhase_of_isReal {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) (hreal : IsReal q)
    {c : ZMod 8} (hc : HasPhase q c) : c = 0 ∨ c = 4 :=
  hasPhase_eq_zero_or_four_of_pm_one hc (tau_eq_one_or_neg_one_of_isReal hq hreal)

/-- **Theorem 2.3, (i) ⇒ (ii) for the Gauss phase.** If `B` is a finite metric group
and both `B` and `B ⊕ C` are real, then the Gauss-sum phase of `C` is `0` or `4`
mod `8` (no hypothesis on `C`; for `2`-primary `C` this is the `c(C_2) ∈ {0,4}`
clause of Theorem 2.3). -/
theorem realifiable_hasPhase {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    [Fintype B] [Fintype C] {qB : B → QZ} {qC : C → QZ}
    (hB : IsFiniteMetricGroup qB) (hC : IsFiniteMetricGroup qC)
    (hrealB : IsReal qB) (hrealBC : IsReal (orth qB qC))
    {c : ZMod 8} (hc : HasPhase qC c) :
    c = 0 ∨ c = 4 := by
  have hBC : IsFiniteMetricGroup (orth qB qC) := isFiniteMetricGroup_orth hB hC
  have h1 := tau_eq_one_or_neg_one_of_isReal hBC hrealBC
  have h2 := tau_eq_one_or_neg_one_of_isReal hB hrealB
  have hmul : tau (orth qB qC) = tau qB * tau qC := tau_orth qB qC
  have hne : tau qB ≠ 0 := by rcases h2 with h2 | h2 <;> simp [h2]
  have h3 : tau qC = tau (orth qB qC) * (tau qB)⁻¹ := by
    rw [hmul]
    field_simp
  have hpm : tau qC = 1 ∨ tau qC = -1 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h3, h1, h2]
  exact hasPhase_eq_zero_or_four_of_pm_one hc hpm

/-- **Theorem 2.3, (ii) ⇔ (iii).** For an orthogonal decomposition `C ≅ C₂ ⊕ C_odd`
with `C_odd` real, the phase of `C` lies in `{0,4}` iff the phase of `C₂` does. -/
theorem phase_orth_iff_of_isReal {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {qA : A → QZ} {qB : B → QZ}
    (hA : IsFiniteMetricGroup qA) (hB : IsFiniteMetricGroup qB) (hBreal : IsReal qB)
    {cA cB c : ZMod 8} (hcA : HasPhase qA cA) (hcB : HasPhase qB cB)
    (hc : HasPhase (orth qA qB) c) :
    (c = 0 ∨ c = 4) ↔ (cA = 0 ∨ cA = 4) := by
  have hsum : c = cA + cB :=
    hasPhase_unique (isFiniteMetricGroup_orth hA hB) hc (hasPhase_orth hcA hcB)
  have hb := hasPhase_of_isReal hB hBreal hcB
  rw [hsum]
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · rw [hb]
    have hcase : ∀ x : ZMod 8, (x + 4 = 0 ∨ x + 4 = 4) ↔ (x = 0 ∨ x = 4) := by
      intro x
      have hx := ZMod.val_lt x
      have val4 : (4 : ZMod 8).val = 4 := by decide
      have e0 : ∀ y : ZMod 8, y = 0 ↔ y.val = 0 := fun y => (ZMod.val_eq_zero y).symm
      have e4 : ∀ y : ZMod 8, y = 4 ↔ y.val = 4 := fun y => by
        constructor
        · intro h; rw [h]; exact val4
        · intro h; exact ZMod.val_injective 8 (by rw [h, val4])
      rw [e0, e4, e0, e4, ZMod.val_add, val4]
      omega
    exact hcase cA

end PaperA

/-! ## Axiom audit (new declarations) -/

#print axioms PaperA.hasPhase_of_isReal
#print axioms PaperA.tau_eq_one_or_neg_one_of_isReal
#print axioms PaperA.realifiable_hasPhase
#print axioms PaperA.phase_orth_iff_of_isReal
#print axioms PaperA.isFiniteMetricGroup_orth
#print axioms PaperA.q5crit
#print axioms PaperA.q5crit_extend_iff_real
#print axioms PaperA.q5crit_all_iff_real
#print axioms PaperA.q5crit_characteristic
#print axioms PaperA.q5crit_prime_by_prime


namespace PaperA

open scoped Classical

/-! ### Theorem 2.1, bundled statement (all four clauses) -/

/-- **Theorem 2.1 (extension criterion), all four clauses bundled.** -/
theorem theorem21_extension_criterion {A : Type*} [AddCommGroup A] [Fintype A]
    {q : A → QZ} (hq : IsFiniteMetricGroup q) {B : AddSubgroup A}
    (hB : IsNonDegenerateOn q B) :
    (∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
      ((∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1) ↔
        IsReal (fun c : orthCompl q hq.1 B => q c.1))) ∧
    (IsReal (fun c : orthCompl q hq.1 B => q c.1) →
      ∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
        ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1) ∧
    (IsCharacteristic B → IsReal q →
      IsReal (fun c : orthCompl q hq.1 B => q c.1) ∧
        ∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
          ∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1) ∧
    (∀ φ : B ≃+ B, IsAntiIsometry (fun b : B => q b.1) φ →
      ((∃ σ : A ≃+ A, IsAntiIsometry q σ ∧ ∀ b : B, σ b.1 = (φ b).1) ↔
        ∀ p : (Fintype.card A).primeFactors, ∃ σp :
            AddCommGroup.primaryComponent A p.1 ≃+
            AddCommGroup.primaryComponent A p.1,
          IsAntiIsometry (fun x : AddCommGroup.primaryComponent A p.1 => q x.1) σp ∧
          ∀ (b : B) (hb : b.1 ∈ AddCommGroup.primaryComponent A p.1),
            (σp ⟨b.1, hb⟩).1 = (φ b).1) ∧
      (IsReal (fun c : orthCompl q hq.1 B => q c.1) ↔
        ∀ p : (Fintype.card A).primeFactors,
          IsReal (fun c : AddCommGroup.primaryComponent (orthCompl q hq.1 B) p.1
            => q c.1.1))) :=
  ⟨fun φ hφ => q5crit_extend_iff_real hq hB φ hφ,
   fun hC φ hφ => (q5crit_extend_iff_real hq hB φ hφ).mpr hC,
   fun hchar hreal => q5crit_characteristic hq hB hchar hreal,
   fun φ hφ => q5crit_prime_by_prime hq hB φ hφ⟩

/-! ### The Witt group `W_pt(2)` (free presentation, copied from `PaperA_Core`) -/

structure FMG2 where
  A : Type
  addGroup : AddCommGroup A
  fintype : Fintype A
  q : A → QZ
  hq : IsFiniteMetricGroup q
  twoPow : ∃ r : ℕ, Fintype.card A = 2 ^ r

attribute [instance] FMG2.addGroup FMG2.fintype

section FMG2Helpers

variable {A : Type*} [AddCommGroup A]

lemma polar_negForm (q : A → QZ) (x y : A) :
    polar (fun x => - q x) x y = - polar q x y := by
  simp only [polar]; abel

lemma isQuadraticForm_negForm {q : A → QZ} (hq : IsQuadraticForm q) :
    IsQuadraticForm (fun x => - q x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hq.map_zero]
  · intro x
    simp [hq.map_neg]
  · intro x y z
    rw [polar_negForm, polar_negForm, polar_negForm, hq.polar_add_left]
    abel
  · intro x y z
    rw [polar_negForm, polar_negForm, polar_negForm, hq.polar_add_right]
    abel

lemma isNonDegenerate_negForm {q : A → QZ} (hq : IsNonDegenerate q) :
    IsNonDegenerate (fun x => - q x) := by
  intro x hx
  apply hq x
  intro y
  have h := hx y
  rw [polar_negForm] at h
  exact neg_eq_zero.mp h

end FMG2Helpers

namespace FMG2

/-- Orthogonal sum of two finite metric 2-groups. -/
@[reducible] def orth (f g : FMG2) : FMG2 where
  A := f.A × g.A
  addGroup := inferInstance
  fintype := inferInstance
  q := PaperA.orth f.q g.q
  hq := ⟨isQuadraticForm_orth f.hq.1 g.hq.1,
    isNonDegenerate_orth f.hq.1 g.hq.1 f.hq.2 g.hq.2⟩
  twoPow := by
    obtain ⟨r, hr⟩ := f.twoPow
    obtain ⟨s, hs⟩ := g.twoPow
    refine ⟨r + s, ?_⟩
    rw [Fintype.card_prod, hr, hs, pow_add]

/-- Negation of the quadratic form (same underlying group). -/
@[reducible] def neg (f : FMG2) : FMG2 where
  A := f.A
  addGroup := f.addGroup
  fintype := f.fintype
  q := fun x => - f.q x
  hq := ⟨isQuadraticForm_negForm f.hq.1, isNonDegenerate_negForm f.hq.2⟩
  twoPow := f.twoPow

/-- The trivial finite metric 2-group on `PUnit`. -/
@[reducible] def zero : FMG2 where
  A := PUnit
  addGroup := inferInstance
  fintype := inferInstance
  q := fun _ => 0
  hq := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [polar]
    · intro x
      simp [polar]
    · intro x y z
      simp [polar]
    · intro x y z
      simp [polar]
    · intro x hx
      exact Subsingleton.elim x 0
  twoPow := ⟨0, by simp⟩

end FMG2

/-- A Lagrangian subgroup: totally isotropic and maximal. -/
def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-- A metabolic finite metric 2-group: one admitting a Lagrangian subgroup. -/
def Metabolic (f : FMG2) : Prop := ∃ L : AddSubgroup f.A, IsLagrangian f.q L

/-- Generating relations for the free presentation of `W_pt(2)`. -/
noncomputable def W2Rel : Set (FMG2 →₀ ℤ) :=
  {x | (∃ f g : FMG2,
        x = Finsupp.single (FMG2.orth f g) 1 - Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f g : FMG2, Isometric f.q g.q ∧ x = Finsupp.single f 1 - Finsupp.single g 1)
    ∨ (∃ f : FMG2, Metabolic f ∧ x = Finsupp.single f 1)}

noncomputable def W2Sub : AddSubgroup (FMG2 →₀ ℤ) := AddSubgroup.closure W2Rel

/-- The Witt group `W_pt(2)` of finite metric 2-groups. -/
abbrev W2 : Type 1 := (FMG2 →₀ ℤ) ⧸ W2Sub

noncomputable instance : AddCommGroup W2 := by
  unfold W2
  infer_instance

/-- The class of a finite metric 2-group in `W_pt(2)`. -/
noncomputable def W2.mk (f : FMG2) : W2 := QuotientAddGroup.mk' W2Sub (Finsupp.single f 1)

/-! ### Statement of Theorem 2.3 (realification theorem) -/

/-- The `2`-primary component of a finite abelian group. -/
noncomputable abbrev twoPrimary (C : Type*) [AddCommGroup C] [Fintype C] : AddSubgroup C :=
  AddCommGroup.primaryComponent C 2

/-- The odd part of a finite abelian group. -/
noncomputable def oddPart (C : Type*) [AddCommGroup C] [Fintype C] : AddSubgroup C :=
  kerSmul C (Fintype.card C / 2 ^ (Fintype.card C).factorization 2)

/-- `C` is *realifiable* if there is a real finite metric group `B` with `B ⊕ C` real. -/
def Realifiable {C : Type*} [AddCommGroup C] [Fintype C] (qC : C → QZ) : Prop :=
  ∃ (B : Type) (_ : AddCommGroup B) (_ : Fintype B) (qB : B → QZ),
    IsFiniteMetricGroup qB ∧ IsReal qB ∧ IsReal (orth qB qC)

/-- `c(C) ∈ {0,4} mod 8`. -/
def PhaseIn04 {C : Type*} [AddCommGroup C] [Fintype C] (q : C → QZ) : Prop :=
  ∃ c : ZMod 8, HasPhase q c ∧ (c = 0 ∨ c = 4)

/-- Bundling a `2`-primary finite metric group as an `FMG2`. -/
def FMG2.ofTwoPrimary {C : Type} [AddCommGroup C] [Fintype C] (q : C → QZ)
    (hq : IsFiniteMetricGroup q) (h2 : ∃ r : ℕ, Fintype.card C = 2 ^ r) : FMG2 :=
  ⟨C, inferInstance, inferInstance, q, hq, h2⟩

/-- **Theorem 2.3 (realification theorem): full statement as a proposition.**
`C` admits a real `B` with `B ⊕ C` real iff `C_odd` is real and `c(C_2) ∈ {0,4}`;
for `2`-primary `C` this holds iff `c(C) ∈ {0,4}`, iff `2[C] = 0` in `W_pt(2)`. -/
def Theorem23_realification_statement : Prop :=
  ∀ (C : Type) [AddCommGroup C] [Fintype C] (q : C → QZ) (hq : IsFiniteMetricGroup q),
    (Realifiable q ↔
      (IsReal (fun x : oddPart C => q x.1) ∧
        PhaseIn04 (fun x : twoPrimary C => q x.1))) ∧
    (∀ (h2 : ∃ r : ℕ, Fintype.card C = 2 ^ r),
      (Realifiable q ↔ PhaseIn04 q) ∧
      (PhaseIn04 q ↔ (2 : ℤ) • W2.mk (FMG2.ofTwoPrimary q hq h2) = 0))

end PaperA

/-! ## Additional axiom audit -/

#print axioms PaperA.theorem21_extension_criterion
#print axioms PaperA.Theorem23_realification_statement
#print axioms PaperA.Realifiable
#print axioms PaperA.W2
#print axioms PaperA.W2.mk
#print axioms PaperA.FMG2.orth
#print axioms PaperA.FMG2.neg
#print axioms PaperA.FMG2.zero

namespace PaperA

open scoped Classical

/-! ## The `E`- and `F`-blocks are real (base case of Theorem 2.3)

The proof of Theorem 2.3 (`occ(C₂) = ∅` case) and of Theorem 2.2 (Step 2) uses
that the `E`- and `F`-blocks of the Wall–Durfee decomposition are real.  We prove
this here unconditionally:

* `E_block_real`: `E_r = ((ℤ/2^r)^2, xy/2^r)` is real via `(x,y) ↦ (x,-y)`;
* `F_block_real`: `F_r = ((ℤ/2^r)^2, (x²+xy+y²)/2^r)` is real via the matrix
  `[[1, -y₀], [y₀, 1+y₀]]` where `y₀² + y₀ + 2 ≡ 0 (mod 2^{r+1})` (Hensel lift);
* `isReal_piOrth`: a finite orthogonal sum of real forms is real.
-/

/-! ### Rational classes in `ℝ/ℤ` (copied from `PaperA_Q5Min`) -/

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

lemma QZ.coe_div_sub2' (K : ℕ) (A B : ℤ) :
    ((((A : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) - ((((B : ℝ) / ((2 : ℝ) ^ K)) : ℝ) : QZ) =
      ((((A - B : ℤ) : ℝ) / ((2 : ℝ) ^ K)) : ℝ) := by
  have hAB : (A - B : ℤ) = A + (-B) := by ring
  have h := QZ.coe_div_add2' (K := K) (A := A) (B := -B)
  rw [hAB, ← h, ← QZ.neg_div_two_pow]
  abel

/-! ### The `E_r` block -/

/-- The `E_r` block `((ℤ/2^r)^2, xy/2^r)`. -/
noncomputable def Eform (r : ℕ) (x : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  ((((x.1.val : ℤ) * (x.2.val : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ r) : QZ)

lemma polar_Eform (r : ℕ) (x y : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    polar (Eform r) x y =
      ((((x.1.val : ℤ) * (y.2.val : ℤ) + (x.2.val : ℤ) * (y.1.val : ℤ) : ℤ) : ℝ)
        / ((2 : ℝ) ^ r) : QZ) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  simp only [polar, Eform]
  rw [QZ.coe_div_sub2', QZ.coe_div_sub2', QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  simp only [Prod.fst_add, Prod.snd_add]
  simp only [ZMod.natCast_zmod_val]
  ring

lemma isQuadraticForm_Eform (r : ℕ) : IsQuadraticForm (Eform r) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Eform r 0 = 0
    simp [Eform]
  · intro x
    simp only [Eform]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    simp only [Prod.fst_neg, Prod.snd_neg]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_Eform, polar_Eform, polar_Eform]
    rw [QZ.coe_div_add2' (K := r)
      (A := (x.1.val : ℤ) * (z.2.val : ℤ) + (x.2.val : ℤ) * (z.1.val : ℤ))
      (B := (y.1.val : ℤ) * (z.2.val : ℤ) + (y.2.val : ℤ) * (z.1.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    simp only [Prod.fst_add, Prod.snd_add]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_Eform, polar_Eform, polar_Eform]
    rw [QZ.coe_div_add2' (K := r)
      (A := (x.1.val : ℤ) * (y.2.val : ℤ) + (x.2.val : ℤ) * (y.1.val : ℤ))
      (B := (x.1.val : ℤ) * (z.2.val : ℤ) + (x.2.val : ℤ) * (z.1.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    simp only [Prod.fst_add, Prod.snd_add]
    simp only [ZMod.natCast_zmod_val]
    ring

lemma isNonDegenerate_Eform (r : ℕ) (hr : 1 ≤ r) : IsNonDegenerate (Eform r) := by
  intro x hx
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have h2 : 2 ^ r ≠ 1 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hone : ((1 : ZMod (2 ^ r)).val : ℤ) = 1 := by
    rw [ZMod.val_one'' h2]; norm_num
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' r
  -- first coordinate
  have h1 := hx ((1 : ZMod (2 ^ r)), 0)
  rw [polar_Eform] at h1
  have hv2 : ((((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ r))).2).val : ℤ) = 0 := by
    simp
  have hv1 : ((((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ r))).1).val : ℤ) = 1 := hone
  rw [hv1, hv2] at h1
  simp only [mul_zero, mul_one, add_zero] at h1
  rw [← h0] at h1
  have hmod : (((x.2.val : ℤ)) : ZMod (2 ^ r)) = 0 := by
    simpa using (QZ.coe_div_two_pow_eq_iff (K := r)).mp h1
  have hx2 : x.2 = 0 := by
    have h := hmod
    rw [← ZMod.natCast_zmod_val x.2] at h
    simpa using h
  -- second coordinate
  have h2' := hx (0, (1 : ZMod (2 ^ r)))
  rw [polar_Eform] at h2'
  have hw1 : ((((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ r))).1).val : ℤ) = 0 := by
    simp
  have hw2 : ((((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ r))).2).val : ℤ) = 1 := hone
  rw [hw1, hw2] at h2'
  simp only [mul_zero, mul_one, zero_mul, zero_add, add_zero] at h2'
  rw [← h0] at h2'
  have hmod2 : (((x.1.val : ℤ)) : ZMod (2 ^ r)) = 0 := by
    simpa using (QZ.coe_div_two_pow_eq_iff (K := r)).mp h2'
  have hx1 : x.1 = 0 := by
    have h := hmod2
    rw [← ZMod.natCast_zmod_val x.1] at h
    simpa using h
  exact Prod.ext hx1 hx2

lemma isFiniteMetricGroup_Eform (r : ℕ) (hr : 1 ≤ r) : IsFiniteMetricGroup (Eform r) :=
  ⟨isQuadraticForm_Eform r, isNonDegenerate_Eform r hr⟩

/-- The anti-isometry `(x, y) ↦ (x, -y)` of `E_r`. -/
noncomputable def eE (r : ℕ) :
    (ZMod (2 ^ r) × ZMod (2 ^ r)) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [neg_add, add_comm]

lemma Eform_anti (r : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    Eform r (eE r p) = - Eform r p := by
  show Eform r (p.1, -p.2) = - Eform r p
  unfold Eform
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

/-- **The `E_r` block is real.** -/
theorem E_block_real (r : ℕ) (hr : 1 ≤ r) : IsReal (Eform r) :=
  ⟨eE r, fun p => Eform_anti r p⟩

end PaperA

namespace PaperA

open scoped Classical

/-! ### The `F_r` block -/

/-- `f(y) = y² + y + 2`. -/
def hf (y : ℕ) : ℕ := y ^ 2 + y + 2

/-- Hensel lifting step for `y² + y + 2 ≡ 0 (mod 2^{k+1})`. -/
lemma hensel_step (k y : ℕ) (hk : 0 < k) (h : 2 ^ (k + 1) ∣ hf y) :
    ∃ t : ℕ, t < 2 ∧ 2 ^ (k + 2) ∣ hf (y + t * 2 ^ (k + 1)) := by
  obtain ⟨u, hu⟩ := h
  by_cases heven : 2 ∣ u
  · obtain ⟨v, rfl⟩ := heven
    refine ⟨0, by norm_num, ?_⟩
    have hfy : hf (y + 0 * 2 ^ (k + 1)) = hf y := by simp
    rw [hfy, hu]
    refine ⟨v, ?_⟩
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    ring
  · refine ⟨1, by norm_num, ?_⟩
    have hexp : hf (y + 1 * 2 ^ (k + 1))
        = hf y + 2 ^ (k + 1) * (2 * y + 1) + (2 ^ (k + 1)) ^ 2 := by
      unfold hf; ring
    rw [hexp, hu]
    have hfac : 2 ^ (k + 1) * u + 2 ^ (k + 1) * (2 * y + 1) + (2 ^ (k + 1)) ^ 2
        = 2 ^ (k + 1) * (u + (2 * y + 1) + 2 ^ (k + 1)) := by ring
    rw [hfac]
    have huodd : u % 2 = 1 := by omega
    obtain ⟨u', hu'⟩ : ∃ u', u = 2 * u' + 1 := ⟨u / 2, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ (k + 1) = 2 * w := by
      refine ⟨2 ^ k, ?_⟩
      rw [show k + 1 = k + 1 by rfl, pow_succ]
      ring
    have h2 : 2 ∣ (u + (2 * y + 1) + 2 ^ (k + 1)) := by
      refine ⟨u' + y + w + 1, ?_⟩
      rw [hu', hw]
      ring
    obtain ⟨z, hz⟩ := h2
    refine ⟨z, ?_⟩
    rw [hz]
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    ring

/-- A compatible sequence of solutions of `y² + y + 2 ≡ 0 (mod 2^{k+2})`. -/
noncomputable def froot : ℕ → ℕ
  | 0 => 1
  | k + 1 => if 2 ^ (k + 3) ∣ hf (froot k) then froot k else froot k + 2 ^ (k + 2)

lemma froot_spec (k : ℕ) : 2 ^ (k + 2) ∣ hf (froot k) := by
  induction k with
  | zero => norm_num [froot, hf]
  | succ k ih =>
    obtain ⟨t, ht2, hdiv⟩ := hensel_step (k + 1) (froot k) (Nat.succ_pos k) ih
    have ht : t = 0 ∨ t = 1 := by omega
    rw [froot]
    split_ifs with h
    · exact h
    · rcases ht with rfl | rfl
      · have hdiv' : 2 ^ (k + 3) ∣ hf (froot k) := by simpa using hdiv
        exact absurd hdiv' h
      · have hdiv' : 2 ^ (k + 3) ∣ hf (froot k + 2 ^ (k + 2)) := by simpa using hdiv
        exact hdiv'

/-- The `F_r` block `((ℤ/2^r)^2, (x² + xy + y²)/2^r)`. -/
noncomputable def Fform (r : ℕ) (x : ZMod (2 ^ r) × ZMod (2 ^ r)) : QZ :=
  (((((x.1.val : ℤ) ^ 2 + (x.1.val : ℤ) * (x.2.val : ℤ) + (x.2.val : ℤ) ^ 2 : ℤ) : ℝ)
    / ((2 : ℝ) ^ r)) : QZ)

/-- `N(x,y) = x² + xy + y²`. -/
def Npoly (x y : ℤ) : ℤ := x ^ 2 + x * y + y ^ 2

lemma polar_Fform (r : ℕ) (x y : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    polar (Fform r) x y =
      (((2 * (x.1.val : ℤ) * (y.1.val : ℤ) + (x.1.val : ℤ) * (y.2.val : ℤ)
        + (x.2.val : ℤ) * (y.1.val : ℤ) + 2 * (x.2.val : ℤ) * (y.2.val : ℤ) : ℤ) : ℝ)
        / ((2 : ℝ) ^ r) : QZ) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  simp only [polar, Fform]
  rw [QZ.coe_div_sub2', QZ.coe_div_sub2', QZ.coe_div_two_pow_eq_iff (K := r)]
  push_cast
  simp only [Prod.fst_add, Prod.snd_add]
  simp only [ZMod.natCast_zmod_val]
  ring

lemma isQuadraticForm_Fform (r : ℕ) : IsQuadraticForm (Fform r) := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Fform r 0 = 0
    simp [Fform]
  · intro x
    simp only [Fform]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    simp only [Prod.fst_neg, Prod.snd_neg]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_Fform, polar_Fform, polar_Fform]
    rw [QZ.coe_div_add2' (K := r)
      (A := 2 * (x.1.val : ℤ) * (z.1.val : ℤ) + (x.1.val : ℤ) * (z.2.val : ℤ)
        + (x.2.val : ℤ) * (z.1.val : ℤ) + 2 * (x.2.val : ℤ) * (z.2.val : ℤ))
      (B := 2 * (y.1.val : ℤ) * (z.1.val : ℤ) + (y.1.val : ℤ) * (z.2.val : ℤ)
        + (y.2.val : ℤ) * (z.1.val : ℤ) + 2 * (y.2.val : ℤ) * (z.2.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    simp only [Prod.fst_add, Prod.snd_add]
    simp only [ZMod.natCast_zmod_val]
    ring
  · intro x y z
    rw [polar_Fform, polar_Fform, polar_Fform]
    rw [QZ.coe_div_add2' (K := r)
      (A := 2 * (x.1.val : ℤ) * (y.1.val : ℤ) + (x.1.val : ℤ) * (y.2.val : ℤ)
        + (x.2.val : ℤ) * (y.1.val : ℤ) + 2 * (x.2.val : ℤ) * (y.2.val : ℤ))
      (B := 2 * (x.1.val : ℤ) * (z.1.val : ℤ) + (x.1.val : ℤ) * (z.2.val : ℤ)
        + (x.2.val : ℤ) * (z.1.val : ℤ) + 2 * (x.2.val : ℤ) * (z.2.val : ℤ))]
    rw [QZ.coe_div_two_pow_eq_iff (K := r)]
    push_cast
    simp only [Prod.fst_add, Prod.snd_add]
    simp only [ZMod.natCast_zmod_val]
    ring

/-- In `ℤ/2^r`, `3x = 0` implies `x = 0`. -/
lemma zmod_two_pow_eq_zero_of_three_mul {r : ℕ} {x : ZMod (2 ^ r)}
    (h : (3 : ZMod (2 ^ r)) * x = 0) : x = 0 := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have h2 : (((3 * x.val : ℤ)) : ZMod (2 ^ r)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, h]
  have hdvd : (2 ^ r : ℤ) ∣ (3 * (x.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  have hdvdN : 2 ^ r ∣ 3 * x.val := by exact_mod_cast hdvd
  have hcop : Nat.Coprime (2 ^ r) 3 := (by decide : Nat.Coprime 2 3).pow_left r
  have hdvd' : 2 ^ r ∣ x.val := (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvdN)
  have hlt := ZMod.val_lt x
  have hval0 : x.val = 0 := by
    obtain ⟨k, hk⟩ := hdvd'
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, mul_zero] at hk; exact hk
    · exfalso
      have hle : 2 ^ r ≤ 2 ^ r * k := Nat.le_mul_of_pos_right _ hkpos
      omega
  exact (ZMod.val_eq_zero x).mp hval0

lemma isNonDegenerate_Fform (r : ℕ) (hr : 1 ≤ r) : IsNonDegenerate (Fform r) := by
  intro x hx
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have h2 : 2 ^ r ≠ 1 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hone : ((1 : ZMod (2 ^ r)).val : ℤ) = 1 := by
    rw [ZMod.val_one'' h2]; norm_num
  have h0 : (((((0 : ℤ) : ℝ) / ((2 : ℝ) ^ r)) : ℝ) : QZ) = 0 := QZ.coe_div_zero2' r
  -- equation at `y = (1, 0)`
  have h1 := hx ((1 : ZMod (2 ^ r)), 0)
  rw [polar_Fform] at h1
  have hv2 : ((((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ r))).2).val : ℤ) = 0 := by simp
  have hv1 : ((((1 : ZMod (2 ^ r)), (0 : ZMod (2 ^ r))).1).val : ℤ) = 1 := hone
  rw [hv1, hv2] at h1
  simp only [mul_zero, mul_one, add_zero] at h1
  rw [← h0] at h1
  have e1' : (((2 * (x.1.val : ℤ) + (x.2.val : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0 := by
    simpa using (QZ.coe_div_two_pow_eq_iff (K := r)).mp h1
  have e1 : (2 : ZMod (2 ^ r)) * x.1 + x.2 = 0 := by
    have hx1 : (((x.1.val : ℤ)) : ZMod (2 ^ r)) = x.1 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hx2 : (((x.2.val : ℤ)) : ZMod (2 ^ r)) = x.2 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hx1, ← hx2]
    simpa using e1'
  -- equation at `y = (0, 1)`
  have h2' := hx (0, (1 : ZMod (2 ^ r)))
  rw [polar_Fform] at h2'
  have hw1 : ((((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ r))).1).val : ℤ) = 0 := by simp
  have hw2 : ((((0 : ZMod (2 ^ r)), (1 : ZMod (2 ^ r))).2).val : ℤ) = 1 := hone
  rw [hw1, hw2] at h2'
  simp only [mul_zero, mul_one, zero_mul, zero_add, add_zero] at h2'
  rw [← h0] at h2'
  have e2' : ((((x.1.val : ℤ) + 2 * (x.2.val : ℤ)) : ℤ) : ZMod (2 ^ r)) = 0 := by
    simpa using (QZ.coe_div_two_pow_eq_iff (K := r)).mp h2'
  have e2 : x.1 + (2 : ZMod (2 ^ r)) * x.2 = 0 := by
    have hx1 : (((x.1.val : ℤ)) : ZMod (2 ^ r)) = x.1 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hx2 : (((x.2.val : ℤ)) : ZMod (2 ^ r)) = x.2 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hx1, ← hx2]
    simpa using e2'
  have hx1 : x.1 = 0 := by
    apply zmod_two_pow_eq_zero_of_three_mul
    linear_combination 2 * e1 - e2
  have hx2 : x.2 = 0 := by
    apply zmod_two_pow_eq_zero_of_three_mul
    linear_combination 2 * e2 - e1
  exact Prod.ext hx1 hx2

lemma isFiniteMetricGroup_Fform (r : ℕ) (hr : 1 ≤ r) : IsFiniteMetricGroup (Fform r) :=
  ⟨isQuadraticForm_Fform r, isNonDegenerate_Fform r hr⟩

/-! #### The explicit anti-isometry of `F_r` -/

/-- The matrix `[[1, -y₀], [y₀, 1+y₀]]`. -/
noncomputable def fMat (r : ℕ) (y0 : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    ZMod (2 ^ r) × ZMod (2 ^ r) :=
  (p.1 - (y0 : ZMod (2 ^ r)) * p.2,
   (y0 : ZMod (2 ^ r)) * p.1 + (1 + (y0 : ZMod (2 ^ r))) * p.2)

/-- Its inverse `[[-(1+y₀), -y₀], [y₀, -1]]` (mod `2^r`). -/
noncomputable def fMatInv (r : ℕ) (y0 : ℕ) (p : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    ZMod (2 ^ r) × ZMod (2 ^ r) :=
  (-(1 + (y0 : ZMod (2 ^ r))) * p.1 - (y0 : ZMod (2 ^ r)) * p.2,
   (y0 : ZMod (2 ^ r)) * p.1 - p.2)

lemma fMat_key (r : ℕ) (y0 : ℕ) (h : 2 ^ (r + 1) ∣ hf y0) :
    (1 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) ^ 2 = -1 := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  have h0 : ((hf y0 : ℕ) : ZMod (2 ^ r)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    obtain ⟨k, hk⟩ := h
    exact ⟨2 * k, by rw [hk]; ring⟩
  have h1 : ((y0 : ZMod (2 ^ r)) ^ 2 + (y0 : ZMod (2 ^ r)) + 2 = 0) := by
    simpa [hf] using h0
  calc (1 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) ^ 2
      = ((y0 : ZMod (2 ^ r)) ^ 2 + (y0 : ZMod (2 ^ r)) + 2) - 1 := by ring
    _ = -1 := by rw [h1]; ring

lemma fMat_left_inv (r : ℕ) (y0 : ℕ) (h : 2 ^ (r + 1) ∣ hf y0)
    (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : fMatInv r y0 (fMat r y0 p) = p := by
  have hkey := fMat_key r y0 h
  apply Prod.ext
  · simp only [fMatInv, fMat]
    have h1 : -(1 + (y0 : ZMod (2 ^ r))) * (p.1 - (y0 : ZMod (2 ^ r)) * p.2)
        - (y0 : ZMod (2 ^ r)) * ((y0 : ZMod (2 ^ r)) * p.1 + (1 + (y0 : ZMod (2 ^ r))) * p.2)
        = -(1 + (y0 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) ^ 2) * p.1 := by ring
    rw [h1, hkey]; simp
  · simp only [fMatInv, fMat]
    have h2 : (y0 : ZMod (2 ^ r)) * (p.1 - (y0 : ZMod (2 ^ r)) * p.2)
        - ((y0 : ZMod (2 ^ r)) * p.1 + (1 + (y0 : ZMod (2 ^ r))) * p.2)
        = -(1 + (y0 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) ^ 2) * p.2 := by ring
    rw [h2, hkey]; simp

lemma fMat_right_inv (r : ℕ) (y0 : ℕ) (h : 2 ^ (r + 1) ∣ hf y0)
    (p : ZMod (2 ^ r) × ZMod (2 ^ r)) : fMat r y0 (fMatInv r y0 p) = p := by
  have hkey := fMat_key r y0 h
  apply Prod.ext
  · simp only [fMatInv, fMat]
    have h1 : (-(1 + (y0 : ZMod (2 ^ r))) * p.1 - (y0 : ZMod (2 ^ r)) * p.2)
        - (y0 : ZMod (2 ^ r)) * ((y0 : ZMod (2 ^ r)) * p.1 - p.2)
        = -(1 + (y0 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) ^ 2) * p.1 := by ring
    rw [h1, hkey]; simp
  · simp only [fMatInv, fMat]
    have h2 : (y0 : ZMod (2 ^ r)) * (-(1 + (y0 : ZMod (2 ^ r))) * p.1 - (y0 : ZMod (2 ^ r)) * p.2)
        + (1 + (y0 : ZMod (2 ^ r))) * ((y0 : ZMod (2 ^ r)) * p.1 - p.2)
        = -(1 + (y0 : ZMod (2 ^ r)) + (y0 : ZMod (2 ^ r)) ^ 2) * p.2 := by ring
    rw [h2, hkey]; simp

/-- The anti-isometry `[[1, -y₀], [y₀, 1+y₀]]` of `F_r`. -/
noncomputable def fEquiv (r : ℕ) (y0 : ℕ) (h : 2 ^ (r + 1) ∣ hf y0) :
    (ZMod (2 ^ r) × ZMod (2 ^ r)) ≃+ (ZMod (2 ^ r) × ZMod (2 ^ r)) where
  toFun := fMat r y0
  invFun := fMatInv r y0
  left_inv := fMat_left_inv r y0 h
  right_inv := fMat_right_inv r y0 h
  map_add' p q := by
    apply Prod.ext <;> simp only [fMat, Prod.fst_add, Prod.snd_add] <;> ring

lemma Npoly_identity (x y y0 : ℤ) :
    Npoly (x - y0 * y) (y0 * x + (1 + y0) * y) + Npoly x y
      = (y0 ^ 2 + y0 + 2) * Npoly x y := by
  unfold Npoly
  ring

lemma Fform_anti (r : ℕ) (y0 : ℕ) (h : 2 ^ (r + 1) ∣ hf y0)
    (p : ZMod (2 ^ r) × ZMod (2 ^ r)) :
    Fform r (fMat r y0 p) = - Fform r p := by
  have hN0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r (by norm_num)
  haveI : NeZero (2 ^ r) := ⟨hN0⟩
  set X : ℤ := (p.1.val : ℤ) with hXdef
  set Y : ℤ := (p.2.val : ℤ) with hYdef
  have hX : ((X : ℤ) : ZMod (2 ^ r)) = p.1 := by
    rw [hXdef, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hY : ((Y : ℤ) : ZMod (2 ^ r)) = p.2 := by
    rw [hYdef, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hx : (((fMat r y0 p).1.val : ℕ) : ZMod (2 ^ r))
      = ((X - (y0 : ℤ) * Y : ℤ) : ZMod (2 ^ r)) := by
    rw [ZMod.natCast_zmod_val]
    simp only [fMat]
    push_cast
    rw [hX, hY]
  have hy : (((fMat r y0 p).2.val : ℕ) : ZMod (2 ^ r))
      = (((y0 : ℤ) * X + (1 + (y0 : ℤ)) * Y : ℤ) : ZMod (2 ^ r)) := by
    rw [ZMod.natCast_zmod_val]
    simp only [fMat]
    push_cast
    rw [hX, hY]
  have hcong : ((((fMat r y0 p).1.val : ℤ) ^ 2 + ((fMat r y0 p).1.val : ℤ) * ((fMat r y0 p).2.val : ℤ)
        + ((fMat r y0 p).2.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r))
      = - (((X ^ 2 + X * Y + Y ^ 2 : ℤ)) : ZMod (2 ^ r)) := by
    have step1 : ((((fMat r y0 p).1.val : ℤ) ^ 2 + ((fMat r y0 p).1.val : ℤ) * ((fMat r y0 p).2.val : ℤ)
          + ((fMat r y0 p).2.val : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r))
        = ((Npoly (X - (y0 : ℤ) * Y) ((y0 : ℤ) * X + (1 + (y0 : ℤ)) * Y) : ℤ) : ZMod (2 ^ r)) := by
      unfold Npoly
      push_cast
      simp only [hx, hy]
      push_cast
      ring
    have hy0 : ((y0 : ZMod (2 ^ r)) ^ 2 + (y0 : ZMod (2 ^ r)) + 2 = 0) := by
      have h0 : ((hf y0 : ℕ) : ZMod (2 ^ r)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        obtain ⟨k, hk⟩ := h
        exact ⟨2 * k, by rw [hk]; ring⟩
      simpa [hf] using h0
    have step2 : ((Npoly (X - (y0 : ℤ) * Y) ((y0 : ℤ) * X + (1 + (y0 : ℤ)) * Y) : ℤ) : ZMod (2 ^ r))
        = - (((X ^ 2 + X * Y + Y ^ 2 : ℤ)) : ZMod (2 ^ r)) := by
      have hid := Npoly_identity X Y (y0 : ℤ)
      have hcast : ((Npoly (X - (y0 : ℤ) * Y) ((y0 : ℤ) * X + (1 + (y0 : ℤ)) * Y) : ℤ) : ZMod (2 ^ r))
          = (((((y0 : ℤ) ^ 2 + (y0 : ℤ) + 2) * Npoly X Y : ℤ)) : ZMod (2 ^ r))
            - ((Npoly X Y : ℤ) : ZMod (2 ^ r)) := by
        rw [← hid]
        push_cast
        ring
      rw [hcast]
      push_cast
      rw [hy0]
      unfold Npoly
      push_cast
      ring
    rw [step1, step2]
  unfold Fform
  rw [QZ.neg_div_two_pow]
  rw [QZ.coe_div_two_pow_eq_iff (K := r)]
  simpa [hXdef, hYdef, Int.cast_neg] using hcong

/-- **The `F_r` block is real** (Hensel-lifted anti-isometry). -/
theorem F_block_real (r : ℕ) (hr : 1 ≤ r) : IsReal (Fform r) := by
  have h := froot_spec (r - 1)
  have h' : 2 ^ (r + 1) ∣ hf (froot (r - 1)) := by
    have : r - 1 + 2 = r + 1 := by omega
    rwa [this] at h
  exact ⟨fEquiv r (froot (r - 1)) h', fun p => Fform_anti r (froot (r - 1)) h' p⟩

end PaperA

namespace PaperA

open scoped Classical

/-! ### Orthogonal sums of real forms and the `occ = ∅` base case of Theorem 2.3 -/

/-- A form isometric to a real form is real. -/
theorem IsReal.of_isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {qA : A → QZ} {qB : B → QZ} (e : A ≃+ B) (he : ∀ x, qB (e x) = qA x)
    (h : IsReal qB) : IsReal qA := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨(e.trans σ).trans e.symm, fun x => ?_⟩
  have h2 : qB (e (e.symm (σ (e x)))) = qA (e.symm (σ (e x))) := he _
  rw [AddEquiv.apply_symm_apply] at h2
  change qA (e.symm (σ (e x))) = - qA x
  rw [← h2, hσ, he x]

/-- A finite orthogonal sum of real forms is real. -/
theorem isReal_orth {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    {qA : A → QZ} {qB : B → QZ} (hrA : IsReal qA) (hrB : IsReal qB) :
    IsReal (orth qA qB) := by
  obtain ⟨eA, heA⟩ := hrA
  obtain ⟨eB, heB⟩ := hrB
  refine ⟨eA.prodCongr eB, fun p => ?_⟩
  have hp : (eA.prodCongr eB) p = (eA p.1, eB p.2) := rfl
  rw [hp]
  simp only [orth]
  rw [heA, heB]
  abel

/-- The orthogonal sum of a finite family of forms: `(x_i) ↦ ∑_i q_i(x_i)`. -/
noncomputable def piOrth {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (q : ∀ i, A i → QZ) : ((i : ι) → A i) → QZ := fun x => ∑ i, q i (x i)

/-- A finite orthogonal sum of real finite metric groups is real. -/
theorem isReal_piOrth {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Fintype (A i)] {q : ∀ i, A i → QZ} (hreal : ∀ i, IsReal (q i)) :
    IsReal (piOrth q) := by
  choose σ hσ using hreal
  refine ⟨AddEquiv.piCongrRight σ, fun x => ?_⟩
  simp only [piOrth, AddEquiv.piCongrRight_apply]
  rw [Finset.sum_congr rfl (fun i _ => hσ i (x i)), Finset.sum_neg_distrib]

/-- **Theorem 2.3, base case `occ(C₂) = ∅`.**  If a finite metric group `C` is
isometric to a finite orthogonal sum of `E`- and `F`-blocks, then `C` is real
(so `B = 0` is a realifier: `0 ⊕ C ≅ C` is real). -/
theorem isReal_of_isometric_piOrth_EF {C : Type*} [AddCommGroup C] [Fintype C]
    {qC : C → QZ}
    {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (q : ∀ i, A i → QZ)
    (hEF : ∀ i, (∃ r : ℕ, 1 ≤ r ∧ Isometric (q i) (Eform r)) ∨
      (∃ r : ℕ, 1 ≤ r ∧ Isometric (q i) (Fform r)))
    (e : C ≃+ ((i : ι) → A i)) (he : ∀ x, piOrth q (e x) = qC x) :
    IsReal qC := by
  have hreal : ∀ i, IsReal (q i) := by
    intro i
    rcases hEF i with ⟨r, hr, hiso⟩ | ⟨r, hr, hiso⟩
    · obtain ⟨ee, hee⟩ := hiso
      exact IsReal.of_isometric ee hee (E_block_real r hr)
    · obtain ⟨ee, hee⟩ := hiso
      exact IsReal.of_isometric ee hee (F_block_real r hr)
  obtain ⟨σ, hσ⟩ := isReal_piOrth hreal
  refine ⟨(e.trans σ).trans e.symm, fun x => ?_⟩
  have hx : qC (e.symm (σ (e x))) = piOrth q (e (e.symm (σ (e x)))) := (he _).symm
  change qC (e.symm (σ (e x))) = - qC x
  rw [hx, AddEquiv.apply_symm_apply, hσ, he x]

end PaperA

/-! ## Axiom audit (E/F blocks and the `occ = ∅` base case) -/

#print axioms PaperA.E_block_real
#print axioms PaperA.F_block_real
#print axioms PaperA.isQuadraticForm_Fform
#print axioms PaperA.isNonDegenerate_Fform
#print axioms PaperA.hensel_step
#print axioms PaperA.froot_spec
#print axioms PaperA.Fform_anti
#print axioms PaperA.isReal_orth
#print axioms PaperA.isReal_piOrth
#print axioms PaperA.isReal_of_isometric_piOrth_EF

#print axioms PaperA.isQuadraticForm_Eform
#print axioms PaperA.isNonDegenerate_Eform
#print axioms PaperA.IsReal.of_isometric
