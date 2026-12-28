import Mathlib

/-!
# Paper A, §9, Theorem `thm:q5crit` (Criterion for extension of anti-isometries)

Self-contained Lean 4 formalisation (import Mathlib only) of the criterion for
extending anti-isometries of finite metric groups:

* `QZ = ℝ/ℤ`, `polar`, `IsQuadraticForm`, `IsNonDegenerate`,
  `IsFiniteMetricGroup` — as in Paper A §2 and `results/lean/PaperA_Core.lean`.
* `IsAntiIsometry q e`, `IsReal q`.
* `orthCompl q B` for a subgroup `B` and the orthogonal splitting
  `A ≃ B × B^⊥` when `B` is non-degenerate for the polar form (character duality
  `AddChar.card_eq`).
* `q5crit_extend_iff_real`: for an anti-isometry `φ` of `B`, `φ` extends to an
  anti-isometry of `A` iff `C = B^⊥` is real.
* `q5crit_all_iff_real`: every anti-isometry of `B` extends iff `C` is real.
* `q5crit_characteristic`: if `B` is characteristic in `A` and `A` is real, then
  `C` is real and every anti-isometry of `B` extends.
* `q5crit`: the three-way equivalence (i) ⇔ (ii) ⇔ (iii).

Not formalised: the closing sentence "The criterion is prime-by-prime on Sylow
components" (a remark whose proof would need the primary decomposition of finite
abelian groups).
-/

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
