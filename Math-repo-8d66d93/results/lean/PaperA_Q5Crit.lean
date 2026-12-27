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
