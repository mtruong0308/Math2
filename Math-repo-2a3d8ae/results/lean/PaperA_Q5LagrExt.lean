import Mathlib

/-!
# Paper A, §9, Theorem `thm:q5lagr` (Lagrangians)

Self-contained Lean 4 formalisation (import Mathlib only) of the Lagrangian
extension criterion of Paper A §9 (Theorem `thm:q5lagr`):

* `QZ = ℝ/ℤ`, `polar`, `IsQuadraticForm`, `IsNonDegenerate`,
  `IsFiniteMetricGroup`, `IsAntiIsometry`, `IsReal` — as in Paper A §2 and
  `results/lean/PaperA_Q5Crit.lean`.
* `IsLagrangian q L`: `L` is totally isotropic and maximal isotropic.
* For a Lagrangian `L ≤ A` and a section `s : (L →+ QZ) → A`
  (`polar q (s f) l = f l`), the cocycle `c f g = s f + s g - s (f+g) ∈ L`
  and `Q f = q (s f)`.
* `q5lagr_of_cocycle` / `q5lagr_cocycle_of_extend` / `q5lagr_criterion`:
  an additive automorphism `φ` of `L` extends to an anti-isometry of `A`
  iff there is `t : (L →+ QZ) → L` satisfying the two displayed equations
  of Theorem `thm:q5lagr`, with `σ̄ = -φ^{-*}` (`dualNeg φ`).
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

/-! ## Anti-isometries -/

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

/-! ## Lagrangians and the extension criterion -/

section Lagrangian

variable {A : Type*} [AddCommGroup A]

/-- A Lagrangian subgroup: totally isotropic and maximal isotropic. -/
def IsLagrangian (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-- A set-theoretic section of the duality map `A → (L →+ QZ)`,
`a ↦ (l ↦ polar q a l)`. -/
def IsSection (q : A → QZ) (L : AddSubgroup A) (s : (L →+ QZ) → A) : Prop :=
  ∀ (f : L →+ QZ) (l : L), polar q (s f) l.1 = f l

/-- The duality map `a ↦ (l ↦ polar q a l)` from `A` to the dual of `L`. -/
noncomputable def polarMap (q : A → QZ) (hq : IsQuadraticForm q) (L : AddSubgroup A) :
    A →+ (L →+ QZ) where
  toFun := fun a =>
    { toFun := fun l => polar q a l.1
      map_zero' := hq.polar_zero_right a
      map_add' := fun l₁ l₂ => by
        simpa using hq.polar_add_right a l₁.1 l₂.1 }
  map_zero' := by
    ext l
    simp [hq.polar_zero_left]
  map_add' := by
    intro a b
    ext l
    exact hq.polar_add_left a b l.1

@[simp] lemma polarMap_apply (q : A → QZ) (hq : IsQuadraticForm q) (L : AddSubgroup A)
    (a : A) (l : L) : polarMap q hq L a l = polar q a l.1 := rfl

lemma polarMap_eq_zero_iff_mem {q : A → QZ} (hq : IsQuadraticForm q)
    {L : AddSubgroup A} (hLag : IsLagrangian q L) (a : A) :
    polarMap q hq L a = 0 ↔ a ∈ L := by
  constructor
  · intro h
    apply hLag.2
    intro y hy
    have h1 : polarMap q hq L a ⟨y, hy⟩ = 0 := by rw [h]; rfl
    simpa using h1
  · intro ha
    ext l
    have hsum : a + l.1 ∈ L := L.add_mem ha l.2
    have h1 : q (a + l.1) = 0 := hLag.1 _ hsum
    have h2 : q a = 0 := hLag.1 a ha
    have h3 : q l.1 = 0 := hLag.1 _ l.2
    simp [polarMap_apply, polar, h1, h2, h3]

/-- The `L`-component `c(f,g) = s f + s g - s(f+g)` of a section `s`. -/
noncomputable def cocycle {q : A → QZ} (hq : IsQuadraticForm q) {L : AddSubgroup A}
    (hLag : IsLagrangian q L) (s : (L →+ QZ) → A) (hs : IsSection q L s)
    (f g : L →+ QZ) : L :=
  ⟨s f + s g - s (f + g), by
    apply hLag.2
    intro y hy
    have hf : polar q (s f) y = f ⟨y, hy⟩ := hs f ⟨y, hy⟩
    have hg : polar q (s g) y = g ⟨y, hy⟩ := hs g ⟨y, hy⟩
    have hfg : polar q (s (f + g)) y = (f + g) ⟨y, hy⟩ := hs (f + g) ⟨y, hy⟩
    have h : polar q (s f + s g - s (f + g)) y
        = polar q (s f) y + polar q (s g) y - polar q (s (f + g)) y := by
      rw [sub_eq_add_neg, hq.polar_add_left, hq.polar_add_left, hq.polar_neg_left]
      abel
    rw [h, hf, hg, hfg]
    simp⟩

@[simp] lemma cocycle_val {q : A → QZ} (hq : IsQuadraticForm q) {L : AddSubgroup A}
    (hLag : IsLagrangian q L) (s : (L →+ QZ) → A) (hs : IsSection q L s)
    (f g : L →+ QZ) :
    (cocycle hq hLag s hs f g).1 = s f + s g - s (f + g) := rfl

lemma sub_section_mem {q : A → QZ} (hq : IsQuadraticForm q) {L : AddSubgroup A}
    (hLag : IsLagrangian q L) (s : (L →+ QZ) → A) (hs : IsSection q L s) (a : A) :
    a - s (polarMap q hq L a) ∈ L := by
  apply hLag.2
  intro y hy
  let f := polarMap q hq L a
  have hsf : polar q (s f) y = f ⟨y, hy⟩ := hs f ⟨y, hy⟩
  have hfa : f ⟨y, hy⟩ = polar q a y := rfl
  have h : polar q (a - s f) y = polar q a y - polar q (s f) y := by
    rw [sub_eq_add_neg, hq.polar_add_left, hq.polar_neg_left]
    abel
  rw [h, hsf, hfa, sub_self]

/-- The dual anti-automorphism `σ̄ = -φ^{-*}` of `L* = (L →+ QZ)`. -/
noncomputable def dualNeg {L : AddSubgroup A} (φ : L ≃+ L) :
    (L →+ QZ) →+ (L →+ QZ) where
  toFun := fun f => -(f.comp φ.symm.toAddMonoidHom)
  map_zero' := by
    ext l
    simp
  map_add' := by
    intro f g
    ext l
    simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply]
    abel

@[simp] lemma dualNeg_apply {L : AddSubgroup A} (φ : L ≃+ L) (f : L →+ QZ) (l : L) :
    dualNeg φ f l = - f (φ.symm l) := rfl

lemma dualNeg_eq_zero_iff {L : AddSubgroup A} (φ : L ≃+ L) (f : L →+ QZ) :
    dualNeg φ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext l
    have h1 := congrArg (fun f : L →+ QZ => f (φ l)) h
    simp only [dualNeg_apply, AddMonoidHom.zero_apply, φ.symm_apply_apply] at h1
    exact neg_eq_zero.mp h1
  · intro h
    rw [h]
    exact map_zero _

@[simp] lemma dualNeg_zero {L : AddSubgroup A} (φ : L ≃+ L) :
    dualNeg φ (0 : L →+ QZ) = 0 := map_zero _

/-- **Theorem `q5lagr`, converse direction.** Given a solution `t` of the two
cocycle equations, `φ ∈ Aut(L)` extends to an anti-isometry of `A`. -/
theorem q5lagr_of_cocycle {q : A → QZ} (hq : IsFiniteMetricGroup q) [Fintype A]
    {L : AddSubgroup A} (hLag : IsLagrangian q L)
    (s : (L →+ QZ) → A) (hs : IsSection q L s)
    (φ : L ≃+ L) (t : (L →+ QZ) → L)
    (ht1 : ∀ f g : L →+ QZ,
      t (f + g) + φ (cocycle hq.1 hLag s hs f g) =
        t f + t g + cocycle hq.1 hLag s hs (dualNeg φ f) (dualNeg φ g))
    (ht2 : ∀ f : L →+ QZ,
      q (s (dualNeg φ f)) + (dualNeg φ f) (t f) = - q (s f)) :
    ∃ Φ : A ≃+ A, IsAntiIsometry q Φ ∧ ∀ l : L, Φ l.1 = (φ l).1 := by
  classical
  have hqform : IsQuadraticForm q := hq.1
  set fmap : A →+ (L →+ QZ) := polarMap q hqform L with hfmap
  let lpart : A → L := fun a => ⟨a - s (fmap a), sub_section_mem hqform hLag s hs a⟩
  let F : A → A := fun a =>
    s (dualNeg φ (fmap a)) + (t (fmap a)).1 + (φ (lpart a)).1
  have hkey : ∀ (f g : L →+ QZ) (u v : L),
      s (dualNeg φ (f + g)) + (t (f + g)).1 +
        (φ (u + v + cocycle hqform hLag s hs f g)).1 =
      (s (dualNeg φ f) + (t f).1 + (φ u).1) +
        (s (dualNeg φ g) + (t g).1 + (φ v).1) := by
    intro f g u v
    have hφc : (φ (u + v + cocycle hqform hLag s hs f g)).1 =
        (φ u).1 + (φ v).1 + (φ (cocycle hqform hLag s hs f g)).1 := by
      rw [map_add, map_add]
      rfl
    have hsv : s (dualNeg φ (f + g)) =
        s (dualNeg φ f) + s (dualNeg φ g) -
          (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1 := by
      rw [map_add (dualNeg φ) f g]
      rw [cocycle_val hqform hLag s hs (dualNeg φ f) (dualNeg φ g)]
      abel
    have ht1v : (t (f + g)).1 + (φ (cocycle hqform hLag s hs f g)).1 =
        (t f).1 + (t g).1 +
          (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1 := by
      simpa using congrArg Subtype.val (ht1 f g)
    rw [hφc, hsv]
    calc (s (dualNeg φ f) + s (dualNeg φ g) -
            (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1) +
          (t (f + g)).1 +
          ((φ u).1 + (φ v).1 + (φ (cocycle hqform hLag s hs f g)).1)
        = (s (dualNeg φ f) + s (dualNeg φ g) -
            (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1) +
          ((t (f + g)).1 + (φ (cocycle hqform hLag s hs f g)).1) +
          ((φ u).1 + (φ v).1) := by abel
      _ = (s (dualNeg φ f) + s (dualNeg φ g) -
            (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1) +
          ((t f).1 + (t g).1 +
            (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1) +
          ((φ u).1 + (φ v).1) := by rw [ht1v]
      _ = (s (dualNeg φ f) + (t f).1 + (φ u).1) +
            (s (dualNeg φ g) + (t g).1 + (φ v).1) := by abel
  have hFadd : ∀ a b : A, F (a + b) = F a + F b := by
    intro a b
    have hmap : fmap (a + b) = fmap a + fmap b := map_add fmap a b
    have hl : lpart (a + b) = lpart a + lpart b + cocycle hqform hLag s hs (fmap a) (fmap b) := by
      apply Subtype.ext
      change a + b - s (fmap (a + b)) =
        ((a - s (fmap a)) + (b - s (fmap b))) +
          (s (fmap a) + s (fmap b) - s (fmap a + fmap b))
      rw [hmap]
      abel
    change s (dualNeg φ (fmap (a + b))) + (t (fmap (a + b))).1 + (φ (lpart (a + b))).1 =
      (s (dualNeg φ (fmap a)) + (t (fmap a)).1 + (φ (lpart a)).1) +
        (s (dualNeg φ (fmap b)) + (t (fmap b)).1 + (φ (lpart b)).1)
    rw [hl, hmap]
    exact hkey (fmap a) (fmap b) (lpart a) (lpart b)
  have hFzero : F 0 = 0 := by
    have h := hFadd 0 0
    simp only [zero_add] at h
    have h2 : F 0 + F 0 = F 0 + 0 := by simpa using h.symm
    exact add_left_cancel h2
  let Φhom : A →+ A :=
    { toFun := F
      map_zero' := hFzero
      map_add' := hFadd }
  have hanti : ∀ x : A, q (Φhom x) = - q x := by
    intro a
    set f := fmap a
    set l := lpart a
    have ha : a = l.1 + s f := by
      change a = (a - s (fmap a)) + s (fmap a)
      abel
    have hqa : q a = q (s f) + f l := by
      rw [ha, hqform.quad_add]
      have hql : q l.1 = 0 := hLag.1 _ l.2
      have hp : polar q l.1 (s f) = f l := by
        rw [hqform.polar_symm]
        exact hs f l
      rw [hql, zero_add, hp]
    have hΦa : Φhom a = s (dualNeg φ f) + (t f + φ l).1 := by
      change F a = _
      simp only [F]
      rw [show (t f + φ l).1 = (t f).1 + (φ l).1 from rfl]
      abel
    have hqΦ : q (Φhom a) =
        q (s (dualNeg φ f)) + (dualNeg φ f) (t f) + (dualNeg φ f) (φ l) := by
      rw [hΦa, hqform.quad_add]
      have hqL : q (t f + φ l).1 = 0 := hLag.1 _ (t f + φ l).2
      have hp : polar q (s (dualNeg φ f)) (t f + φ l).1 =
          (dualNeg φ f) (t f + φ l) := hs (dualNeg φ f) (t f + φ l)
      rw [hqL, hp, map_add]
      abel
    have hφl : (dualNeg φ f) (φ l) = - f l := by
      simp [dualNeg_apply]
    have hsub : q (s (dualNeg φ f)) = - q (s f) - (dualNeg φ f) (t f) := by
      have ht := ht2 f
      rw [← ht]
      abel
    rw [hqΦ, hφl, hsub, hqa]
    abel
  -- restriction to `L`
  have hs0mem : s (0 : L →+ QZ) ∈ L := by
    apply hLag.2
    intro y hy
    have h := hs (0 : L →+ QZ) ⟨y, hy⟩
    simpa using h
  let s0L : L := ⟨s (0 : L →+ QZ), hs0mem⟩
  have hc00 : cocycle hqform hLag s hs (0 : L →+ QZ) 0 = s0L := by
    apply Subtype.ext
    simp [cocycle, s0L]
  have ht0 : t 0 = φ s0L - s0L := by
    apply Subtype.ext
    have h := congrArg Subtype.val (ht1 (0 : L →+ QZ) 0)
    simp only [zero_add, dualNeg_zero, hc00] at h
    change (t 0).1 + (φ s0L).1 = (t 0).1 + (t 0).1 + (s0L).1 at h
    rw [add_assoc] at h
    have h1 : (t 0).1 + (s0L).1 = (φ s0L).1 := (add_left_cancel h).symm
    change (t 0).1 = (φ s0L).1 - (s0L).1
    rw [eq_sub_iff_add_eq]
    exact h1
  have hext : ∀ l : L, Φhom l.1 = (φ l).1 := by
    intro l
    have hf0 : fmap l.1 = 0 := by
      rw [polarMap_eq_zero_iff_mem hqform hLag]
      exact l.2
    have hlpart : lpart l.1 = l - s0L := by
      apply Subtype.ext
      change l.1 - s (fmap l.1) = l.1 - s 0
      rw [hf0]
    have hd0 : dualNeg φ (fmap l.1) = 0 := by rw [hf0, map_zero]
    change F l.1 = (φ l).1
    simp only [F, hd0, hlpart, ht0, hf0, dualNeg_zero]
    have hs0 : s 0 = (s0L).1 := rfl
    rw [hs0]
    change (s0L).1 + ((φ s0L).1 - (s0L).1) + (φ (l - s0L)).1 = (φ l).1
    rw [map_sub]
    change (s0L).1 + ((φ s0L).1 - (s0L).1) +
      ((φ l).1 - (φ s0L).1) = (φ l).1
    abel
  have hΦeq0 : ∀ x : A, Φhom x = 0 → x = 0 := by
    intro x hx
    have hΦx : Φhom x = s (dualNeg φ (fmap x)) + (t (fmap x) + φ (lpart x)).1 := by
      change F x = _
      simp only [F]
      rw [show (t (fmap x) + φ (lpart x)).1 =
        (t (fmap x)).1 + (φ (lpart x)).1 from rfl]
      abel
    have hpol : fmap (Φhom x) = dualNeg φ (fmap x) := by
      rw [hΦx, map_add]
      have h1 : fmap (s (dualNeg φ (fmap x))) = dualNeg φ (fmap x) := by
        ext l
        exact hs (dualNeg φ (fmap x)) l
      have h2 : fmap ((t (fmap x) + φ (lpart x)).1) = 0 := by
        rw [polarMap_eq_zero_iff_mem hqform hLag]
        exact (t (fmap x) + φ (lpart x)).2
      rw [h1, h2, add_zero]
    rw [hx, map_zero] at hpol
    have hdual0 : dualNeg φ (fmap x) = 0 := hpol.symm
    have hf0 : fmap x = 0 := (dualNeg_eq_zero_iff φ (fmap x)).mp hdual0
    have hxL : x ∈ L := (polarMap_eq_zero_iff_mem hqform hLag x).mp hf0
    have hxe : Φhom x = (φ ⟨x, hxL⟩).1 := hext ⟨x, hxL⟩
    rw [hx] at hxe
    have hφx0 : φ ⟨x, hxL⟩ = 0 := Subtype.ext hxe.symm
    have hsub0 : (⟨x, hxL⟩ : L) = 0 := φ.injective (by simpa using hφx0)
    simpa using congrArg Subtype.val hsub0
  have hΦinj : Function.Injective Φhom := by
    intro a b hab
    have hsub : Φhom (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have hz := hΦeq0 (a - b) hsub
    exact sub_eq_zero.mp hz
  have hΦsurj : Function.Surjective Φhom := Finite.injective_iff_surjective.mp hΦinj
  let Φ : A ≃+ A := AddEquiv.ofBijective Φhom ⟨hΦinj, hΦsurj⟩
  refine ⟨Φ, ?_, ?_⟩
  · intro x
    change q (Φhom x) = - q x
    exact hanti x
  · intro l
    change Φhom l.1 = (φ l).1
    exact hext l

/-- **Theorem `q5lagr`, forward direction.** If `φ ∈ Aut(L)` extends to an
anti-isometry `Φ` of `A`, then the cocycle equations admit a solution `t`. -/
theorem q5lagr_cocycle_of_extend {q : A → QZ} (hq : IsFiniteMetricGroup q)
    {L : AddSubgroup A} (hLag : IsLagrangian q L)
    (s : (L →+ QZ) → A) (hs : IsSection q L s)
    (φ : L ≃+ L) (Φ : A ≃+ A) (hΦ : IsAntiIsometry q Φ)
    (hext : ∀ l : L, Φ l.1 = (φ l).1) :
    ∃ t : (L →+ QZ) → L,
      (∀ f g : L →+ QZ,
        t (f + g) + φ (cocycle hq.1 hLag s hs f g) =
          t f + t g + cocycle hq.1 hLag s hs (dualNeg φ f) (dualNeg φ g)) ∧
      (∀ f : L →+ QZ,
        q (s (dualNeg φ f)) + (dualNeg φ f) (t f) = - q (s f)) := by
  classical
  have hqform : IsQuadraticForm q := hq.1
  have hmem : ∀ f : L →+ QZ, Φ (s f) - s (dualNeg φ f) ∈ L := by
    intro f
    apply hLag.2
    intro y hy
    let l : L := ⟨y, hy⟩
    let l' : L := φ.symm l
    have hφl' : (φ l').1 = y := by
      exact congrArg Subtype.val (φ.apply_symm_apply l)
    have hsub : polar q (Φ (s f) - s (dualNeg φ f)) y
        = polar q (Φ (s f)) y - polar q (s (dualNeg φ f)) y := by
      rw [sub_eq_add_neg, hqform.polar_add_left, hqform.polar_neg_left]
      abel
    rw [hsub]
    have h1 : polar q (Φ (s f)) y = - f l' := by
      rw [← hφl', ← hext l']
      rw [antiIsometry_polar hqform hΦ (s f) l'.1]
      rw [hs f l']
    have h2 : polar q (s (dualNeg φ f)) y = (dualNeg φ f) l := hs (dualNeg φ f) l
    have h3 : (dualNeg φ f) l = - f l' := rfl
    rw [h1, h2, h3, sub_self]
  let t : (L →+ QZ) → L := fun f => ⟨Φ (s f) - s (dualNeg φ f), hmem f⟩
  have ht_val : ∀ f : L →+ QZ, (t f).1 = Φ (s f) - s (dualNeg φ f) := fun f => rfl
  refine ⟨t, ?_, ?_⟩
  · intro f g
    apply Subtype.ext
    change (t (f + g)).1 + (φ (cocycle hqform hLag s hs f g)).1 =
      (t f).1 + (t g).1 +
        (cocycle hqform hLag s hs (dualNeg φ f) (dualNeg φ g)).1
    have hdg : dualNeg φ (f + g) = dualNeg φ f + dualNeg φ g := map_add (dualNeg φ) f g
    have hce : (φ (cocycle hqform hLag s hs f g)).1 = Φ (s f + s g - s (f + g)) := by
      rw [← hext (cocycle hqform hLag s hs f g)]
      rw [cocycle_val hqform hLag s hs f g]
    have hcadd : Φ (s f + s g - s (f + g)) = Φ (s f) + Φ (s g) - Φ (s (f + g)) := by
      rw [map_sub, map_add]
    rw [ht_val (f + g), ht_val f, ht_val g, hce, hcadd]
    change (Φ (s (f + g)) - s (dualNeg φ (f + g))) +
        (Φ (s f) + Φ (s g) - Φ (s (f + g))) =
      (Φ (s f) - s (dualNeg φ f)) + (Φ (s g) - s (dualNeg φ g)) +
        (s (dualNeg φ f) + s (dualNeg φ g) - s (dualNeg φ f + dualNeg φ g))
    rw [hdg]
    abel
  · intro f
    have hΦsf : Φ (s f) = s (dualNeg φ f) + (t f).1 := by
      rw [ht_val f]
      abel
    have hqL : q ((t f).1) = 0 := hLag.1 _ (t f).2
    have hp : polar q (s (dualNeg φ f)) (t f).1 = (dualNeg φ f) (t f) :=
      hs (dualNeg φ f) (t f)
    have h := hΦ (s f)
    rw [hΦsf, hqform.quad_add, hqL, hp] at h
    simpa using h

/-- **Theorem `q5lagr` (Paper A §9), extension criterion.** For a Lagrangian
`L ≤ A` with section `s : L* → A`, an automorphism `φ ∈ Aut(L)` extends to an
anti-isometry of `A` iff there is `t : L* → L` satisfying the cocycle and
anti-invariance equations. -/
theorem q5lagr_criterion {q : A → QZ} (hq : IsFiniteMetricGroup q) [Fintype A]
    {L : AddSubgroup A} (hLag : IsLagrangian q L)
    (s : (L →+ QZ) → A) (hs : IsSection q L s)
    (φ : L ≃+ L) :
    (∃ Φ : A ≃+ A, IsAntiIsometry q Φ ∧ ∀ l : L, Φ l.1 = (φ l).1) ↔
      ∃ t : (L →+ QZ) → L,
        (∀ f g : L →+ QZ,
          t (f + g) + φ (cocycle hq.1 hLag s hs f g) =
            t f + t g + cocycle hq.1 hLag s hs (dualNeg φ f) (dualNeg φ g)) ∧
        (∀ f : L →+ QZ,
          q (s (dualNeg φ f)) + (dualNeg φ f) (t f) = - q (s f)) := by
  constructor
  · rintro ⟨Φ, hΦ, hext⟩
    exact q5lagr_cocycle_of_extend hq hLag s hs φ Φ hΦ hext
  · rintro ⟨t, ht1, ht2⟩
    exact q5lagr_of_cocycle hq hLag s hs φ t ht1 ht2

/-- The solvability of the cocycle system is independent of the choice of
section `s : L* → A` (changing the section changes `t` by a coboundary). -/
theorem q5lagr_section_independent {q : A → QZ} (hq : IsFiniteMetricGroup q) [Fintype A]
    {L : AddSubgroup A} (hLag : IsLagrangian q L)
    (s s' : (L →+ QZ) → A) (hs : IsSection q L s) (hs' : IsSection q L s')
    (φ : L ≃+ L) :
    (∃ t : (L →+ QZ) → L,
        (∀ f g : L →+ QZ,
          t (f + g) + φ (cocycle hq.1 hLag s hs f g) =
            t f + t g + cocycle hq.1 hLag s hs (dualNeg φ f) (dualNeg φ g)) ∧
        (∀ f : L →+ QZ,
          q (s (dualNeg φ f)) + (dualNeg φ f) (t f) = - q (s f)))
      ↔ ∃ t : (L →+ QZ) → L,
        (∀ f g : L →+ QZ,
          t (f + g) + φ (cocycle hq.1 hLag s' hs' f g) =
            t f + t g + cocycle hq.1 hLag s' hs' (dualNeg φ f) (dualNeg φ g)) ∧
        (∀ f : L →+ QZ,
          q (s' (dualNeg φ f)) + (dualNeg φ f) (t f) = - q (s' f)) :=
  (q5lagr_criterion hq hLag s hs φ).symm.trans (q5lagr_criterion hq hLag s' hs' φ)

end Lagrangian

/-! ## The cyclic odd-group clause of Theorem `q5lagr` -/

section CyclicOdd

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

/-- The cyclic form `A = (Z/m², u x²/m²)`. -/
noncomputable def cyclicFormSq (m : ℕ) (u : ℤ) (x : ZMod (m ^ 2)) : QZ :=
  (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ)

/-- The polar form of `cyclicFormSq m u` is `2 u x y / m²`. -/
lemma polar_cyclicFormSq (m : ℕ) (hm : m ≠ 0) (u : ℤ) (x y : ZMod (m ^ 2)) :
    polar (cyclicFormSq m u) x y =
      (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
  haveI : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm⟩
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hnR : ((m ^ 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
  have hS0 : (x + y).val = (x.val + y.val) % (m ^ 2) := ZMod.val_add x y
  have hdm : (m ^ 2) * ((x.val + y.val) / (m ^ 2)) + (x.val + y.val) % (m ^ 2) =
      x.val + y.val := Nat.div_add_mod (x.val + y.val) (m ^ 2)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ)
      - ((x.val + y.val) / (m ^ 2) : ℕ) * (m ^ 2 : ℤ) := by
    have hval : (x + y).val + (m ^ 2) * ((x.val + y.val) / (m ^ 2)) = x.val + y.val := by
      rw [hS0, add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + (m ^ 2 : ℤ) * (((x.val + y.val) / (m ^ 2) : ℕ) : ℤ)
        = (x.val : ℤ) + (y.val : ℤ) := by exact_mod_cast hval
    linarith
  have h1 : polar (cyclicFormSq m u) x y =
      (((u * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) /
        ((m ^ 2 : ℕ) : ℝ) : QZ) := by
    simp only [polar, cyclicFormSq]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
    congr 1
    field_simp [hnR]
    push_cast
    ring
  rw [h1, QZ.coe_div_eq_iff hn]
  have hS' : (((x + y).val : ℕ) : ZMod (m ^ 2)) =
      ((x.val : ℕ) : ZMod (m ^ 2)) + ((y.val : ℕ) : ZMod (m ^ 2)) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  push_cast
  rw [hS']
  ring

/-- `cyclicFormSq m u` is a quadratic form. -/
lemma isQuadraticForm_cyclicFormSq (m : ℕ) (hm : m ≠ 0) (u : ℤ) :
    IsQuadraticForm (cyclicFormSq m u) := by
  haveI : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm⟩
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cyclicFormSq]
  · intro x
    simp only [cyclicFormSq]
    rw [QZ.coe_div_eq_iff hn]
    have hneg : (((-x).val : ℕ) : ZMod (m ^ 2)) = -(((x.val : ℕ)) : ZMod (m ^ 2)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    push_cast
    rw [hneg]
    ring
  · intro x y z
    rw [polar_cyclicFormSq m hm u (x + y) z, polar_cyclicFormSq m hm u x z,
      polar_cyclicFormSq m hm u y z]
    rw [← AddCircle.coe_add]
    have hR : (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ)
        + (((2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ)))
        = (((2 * u * (x.val : ℤ) * (z.val : ℤ) + 2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ)
            / ((m ^ 2 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hR, QZ.coe_div_eq_iff hn]
    push_cast
    have hsum : ((((x + y).val : ℕ)) : ZMod (m ^ 2)) =
        (((x.val : ℕ)) : ZMod (m ^ 2)) + (((y.val : ℕ)) : ZMod (m ^ 2)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring
  · intro x y z
    rw [polar_cyclicFormSq m hm u x (y + z), polar_cyclicFormSq m hm u x y,
      polar_cyclicFormSq m hm u x z]
    rw [← AddCircle.coe_add]
    have hR : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ)
        + (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ)))
        = (((2 * u * (x.val : ℤ) * (y.val : ℤ) + 2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ)
            / ((m ^ 2 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hR, QZ.coe_div_eq_iff hn]
    push_cast
    have hsum : ((((y + z).val : ℕ)) : ZMod (m ^ 2)) =
        (((y.val : ℕ)) : ZMod (m ^ 2)) + (((z.val : ℕ)) : ZMod (m ^ 2)) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hsum]
    ring

/-- `cyclicFormSq m u` is non-degenerate when `m` is odd and `u` is coprime to `m`. -/
lemma isNonDegenerate_cyclicFormSq (m : ℕ) (hm : Odd m) (u : ℤ)
    (hu : Nat.Coprime (Int.natAbs u) m) :
    IsNonDegenerate (cyclicFormSq m u) := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  haveI : NeZero (m ^ 2) := ⟨hn⟩
  by_cases hm1 : m = 1
  · subst hm1
    intro x _
    haveI : Subsingleton (ZMod (1 ^ 2)) := by
      simpa using (ZMod.subsingleton_iff.mpr rfl : Subsingleton (ZMod 1))
    exact Subsingleton.elim x 0
  · have hm2_ne : m ^ 2 ≠ 1 := by
      rcases hm with ⟨k, rfl⟩
      have hk : k ≠ 0 := by intro h; apply hm1; rw [h]; norm_num
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
    intro x hx
    have h1 : polar (cyclicFormSq m u) x 1 = 0 := hx 1
    rw [polar_cyclicFormSq m hm0 u x 1, ZMod.val_one'' hm2_ne] at h1
    simp only [Nat.cast_one, mul_one] at h1
    have h2eq : (((2 * u * (x.val : ℤ) : ℤ) : ZMod (m ^ 2)) = 0) := by
      have h1' : (((2 * u * (x.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
          (((0 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        rw [show (((0 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) = 0 by simp]
        exact h1
      simpa using (QZ.coe_div_eq_iff (n := m ^ 2) (a := 2 * u * (x.val : ℤ)) (b := 0) hn).mp h1'
    have hcop2 : Nat.Coprime 2 m := by
      rcases hm with ⟨k, rfl⟩
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hnat : Int.natAbs (2 * u) = 2 * Int.natAbs u := by rw [Int.natAbs_mul]; norm_num
    have hcop : IsCoprime (((m ^ 2 : ℕ) : ℤ)) ((2 * u : ℤ)) := by
      rw [Int.isCoprime_iff_nat_coprime, hnat, Int.natAbs_natCast]
      exact ((hcop2.mul_left hu).pow_right 2).symm
    have hunit : IsUnit (((2 * u : ℤ)) : ZMod (m ^ 2)) :=
      (ZMod.coe_int_isUnit_iff_isCoprime (2 * u) (m ^ 2)).mpr hcop
    have h3 : (((2 * u : ℤ)) : ZMod (m ^ 2)) * ((x.val : ℕ) : ZMod (m ^ 2)) = 0 := by
      rw [← h2eq]
      push_cast
      ring
    have h4 : ((x.val : ℕ) : ZMod (m ^ 2)) = 0 := (IsUnit.mul_right_eq_zero hunit).mp h3
    rw [← ZMod.natCast_zmod_val x, h4]

/-- The sum of two values of `cyclicFormSq` is again a single fraction. -/
lemma cyclicFormSq_add (m : ℕ) (hm : m ≠ 0) (u : ℤ) (x y : ZMod (m ^ 2)) :
    cyclicFormSq m u x + cyclicFormSq m u y =
      (((u * ((x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
  haveI : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm⟩
  simp only [cyclicFormSq]
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- Multiplication by an element `k` with `k² = -1` in `ZMod (m²)` is an
anti-isometry of `cyclicFormSq m u`. -/
lemma cyclicFormSq_mul_anti (m : ℕ) (hm : m ≠ 0) (u : ℤ) (k : ZMod (m ^ 2))
    (hk : k ^ 2 = -1) (x : ZMod (m ^ 2)) :
    cyclicFormSq m u (k * x) = - cyclicFormSq m u x := by
  haveI : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm⟩
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hkx : ((((k * x).val : ℤ) : ZMod (m ^ 2))) = k * x := by
    rw [← ZMod.natCast_zmod_val (k * x)]
    simp
  have hx : (((x.val : ℤ) : ZMod (m ^ 2))) = x := by
    rw [← ZMod.natCast_zmod_val x]
    simp
  have hsq : ((((k * x).val : ℤ) : ZMod (m ^ 2)) ^ 2 + (((x.val : ℤ) : ZMod (m ^ 2))) ^ 2) = 0 := by
    rw [hkx, hx]
    calc (k * x) ^ 2 + x ^ 2 = (k ^ 2 + 1) * x ^ 2 := by ring
      _ = 0 := by rw [hk]; ring
  have hzero : (((u * (((k * x).val : ℤ) ^ 2 + (x.val : ℤ) ^ 2) : ℤ)) : ZMod (m ^ 2)) = 0 := by
    have hcast : (((u * (((k * x).val : ℤ) ^ 2 + (x.val : ℤ) ^ 2) : ℤ)) : ZMod (m ^ 2))
        = (u : ZMod (m ^ 2)) *
            ((((k * x).val : ℤ) : ZMod (m ^ 2)) ^ 2 + (((x.val : ℤ) : ZMod (m ^ 2))) ^ 2) := by
      push_cast; ring
    rw [hcast, hsq, mul_zero]
  have hsum : cyclicFormSq m u (k * x) + cyclicFormSq m u x = 0 := by
    rw [cyclicFormSq_add m hm u]
    rw [← show (((0 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) = 0 by simp]
    exact (QZ.coe_div_eq_iff (n := m ^ 2)
      (a := u * (((k * x).val : ℤ) ^ 2 + (x.val : ℤ) ^ 2)) (b := 0) hn).mpr (by simpa using hzero)
  exact eq_neg_of_add_eq_zero_left hsum

/-- Hensel-style lifting: `a² ≡ -1 (mod m)` lifts to `k² ≡ -1 (mod m²)` with
`k ≡ a (mod m)` for odd `m`. -/
lemma exists_sqrt_neg_one_lift (m : ℕ) (hm : Odd m) (a : ℤ)
    (ha : (a : ZMod m) ^ 2 = -1) :
    ∃ k : ℤ, (k : ZMod m) = (a : ZMod m) ∧ (k : ZMod (m ^ 2)) ^ 2 = -1 := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨t, rfl⟩; omega
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm0⟩
  have hdvd : (m : ℤ) ∣ a ^ 2 + 1 := by
    have h : ((a ^ 2 : ℤ) : ZMod m) = ((-1 : ℤ) : ZMod m) := by
      simpa [map_pow] using ha
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    rcases h with ⟨t, ht⟩
    exact ⟨-t, by linarith⟩
  obtain ⟨c, hc⟩ := hdvd
  have hAunit : IsUnit (a : ZMod m) := by
    refine isUnit_iff_exists_inv.mpr ⟨-(a : ZMod m), ?_⟩
    rw [mul_neg, ← pow_two, ha]; ring
  have hcop_a : IsCoprime (a : ℤ) (m : ℤ) := by
    have h := (ZMod.coe_int_isUnit_iff_isCoprime a m).mp hAunit
    exact h.symm
  have hcop_2 : IsCoprime (2 : ℤ) (m : ℤ) := by
    have hmZ : Odd (m : ℤ) := by exact_mod_cast hm
    exact Int.isCoprime_two_left.mpr hmZ
  have hcop_2a : IsCoprime (2 * a : ℤ) (m : ℤ) := IsCoprime.mul_left hcop_2 hcop_a
  obtain ⟨xcoef, ycoef, hxy⟩ := hcop_2a
  let b : ℤ := -c * xcoef
  have hdvd_b : (m : ℤ) ∣ c + 2 * a * b := by
    refine ⟨c * ycoef, ?_⟩
    have h1 : xcoef * (2 * a) = 1 - ycoef * m := by linarith
    have hb : b = -c * xcoef := rfl
    calc c + 2 * a * b = c * (1 - xcoef * (2 * a)) := by rw [hb]; ring
      _ = c * (ycoef * m) := by rw [h1]; ring
      _ = (m : ℤ) * (c * ycoef) := by ring
  obtain ⟨t, ht⟩ := hdvd_b
  let k : ℤ := a + (m : ℤ) * b
  refine ⟨k, ?_, ?_⟩
  · show ((k : ℤ) : ZMod m) = (a : ZMod m)
    dsimp [k]
    push_cast
    simp
  · have hdvd2 : ((m ^ 2 : ℕ) : ℤ) ∣ k ^ 2 + 1 := by
      refine ⟨t + b ^ 2, ?_⟩
      have hk : k = a + (m : ℤ) * b := rfl
      have hc' : a ^ 2 + 1 = (m : ℤ) * c := hc
      have ht' : c + 2 * a * b = (m : ℤ) * t := ht
      calc k ^ 2 + 1 = (a + (m : ℤ) * b) ^ 2 + 1 := by rw [hk]
        _ = (a ^ 2 + 1) + 2 * a * (m : ℤ) * b + (m : ℤ) ^ 2 * b ^ 2 := by ring
        _ = (m : ℤ) * c + 2 * a * (m : ℤ) * b + (m : ℤ) ^ 2 * b ^ 2 := by rw [hc']
        _ = (m : ℤ) * (c + 2 * a * b) + (m : ℤ) ^ 2 * b ^ 2 := by ring
        _ = (m : ℤ) * ((m : ℤ) * t) + (m : ℤ) ^ 2 * b ^ 2 := by rw [ht']
        _ = ((m ^ 2 : ℕ) : ℤ) * (t + b ^ 2) := by push_cast; ring
    have hzero : ((k ^ 2 + 1 : ℤ) : ZMod (m ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hdvd2
    have hk2 : ((k : ZMod (m ^ 2)) ^ 2 + 1) = 0 := by
      have : ((k ^ 2 + 1 : ℤ) : ZMod (m ^ 2)) = (k : ZMod (m ^ 2)) ^ 2 + 1 := by push_cast; ring
      rw [this] at hzero
      exact hzero
    exact eq_neg_of_add_eq_zero_left hk2

/-- **Theorem `q5lagr`, cyclic odd-group clause.** For `m` odd and `u` coprime
to `m`, the automorphism `x ↦ a x` of the Lagrangian `L = m·Z/m²` extends to
an anti-isometry of `A = (Z/m², u x²/m²)` iff `a² ≡ -1 (mod m)`. -/
theorem q5lagr_cyclic_odd (m : ℕ) (hm : Odd m) (u : ℤ)
    (hu : Nat.Coprime (Int.natAbs u) m) (a : ℤ) :
    (∃ Φ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cyclicFormSq m u) Φ ∧
        ∀ x ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)),
          Φ x = (a : ZMod (m ^ 2)) * x)
      ↔ ((a : ZMod m) ^ 2 = -1) := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  haveI : NeZero (m ^ 2) := ⟨hn⟩
  by_cases hm1 : m = 1
  · subst hm1
    constructor
    · intro _
      haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
      exact Subsingleton.elim _ _
    · intro _
      refine ⟨AddEquiv.refl (ZMod (1 ^ 2)), ?_, ?_⟩
      · intro x
        haveI : Subsingleton (ZMod (1 ^ 2)) := by
          simpa using (ZMod.subsingleton_iff.mpr rfl : Subsingleton (ZMod 1))
        have hx : x = 0 := Subsingleton.elim x 0
        simp [hx, cyclicFormSq]
      · intro x _
        haveI : Subsingleton (ZMod (1 ^ 2)) := by
          simpa using (ZMod.subsingleton_iff.mpr rfl : Subsingleton (ZMod 1))
        exact Subsingleton.elim _ _
  · have hm2_ne : m ^ 2 ≠ 1 := by
      rcases hm with ⟨k, rfl⟩
      have hk : k ≠ 0 := by intro h; apply hm1; rw [h]; norm_num
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
    constructor
    · rintro ⟨Φ, hΦ, hext⟩
      let k : ZMod (m ^ 2) := Φ 1
      have hΦ_mul : ∀ x : ZMod (m ^ 2), Φ x = x * k := by
        intro x
        have hx : ((x.val : ℕ) : ZMod (m ^ 2)) = x := ZMod.natCast_zmod_val x
        calc Φ x = Φ (((x.val : ℕ)) : ZMod (m ^ 2)) := by rw [hx]
          _ = Φ ((x.val : ℕ) • (1 : ZMod (m ^ 2))) := by rw [nsmul_eq_mul, mul_one]
          _ = (x.val : ℕ) • Φ 1 := by rw [map_nsmul]
          _ = ((x.val : ℕ) : ZMod (m ^ 2)) * k := by rw [nsmul_eq_mul]
          _ = x * k := by rw [hx]
      -- anti-isometry at `1`
      have hsum : cyclicFormSq m u k + cyclicFormSq m u 1 = 0 := by
        have h := hΦ 1
        change cyclicFormSq m u (Φ 1) = - cyclicFormSq m u 1 at h
        change cyclicFormSq m u k + cyclicFormSq m u 1 = 0
        rw [show k = Φ 1 from rfl, h]
        abel
      rw [cyclicFormSq_add m hm0 u k 1] at hsum
      simp only [ZMod.val_one'' hm2_ne, Nat.cast_one, one_pow] at hsum
      -- convert to congruence `u(k.val² + 1) ≡ 0 mod m²`
      have hzero : (((u * ((k.val : ℤ) ^ 2 + 1) : ℤ)) : ZMod (m ^ 2)) = 0 := by
        have hsum' : (((u * ((k.val : ℤ) ^ 2 + (1 : ℤ) ^ 2) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
            (((0 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
          rw [show (((0 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) = 0 by simp]
          exact hsum
        have := (QZ.coe_div_eq_iff (n := m ^ 2)
          (a := u * ((k.val : ℤ) ^ 2 + (1 : ℤ) ^ 2)) (b := 0) hn).mp hsum'
        simpa using this
      -- `u` is a unit mod `m²`
      have hnat : Int.natAbs u = Int.natAbs u := rfl
      have hcop_u : IsCoprime (((m ^ 2 : ℕ) : ℤ)) (u : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
        exact (hu.pow_right 2).symm
      have hunit : IsUnit ((u : ℤ) : ZMod (m ^ 2)) :=
        (ZMod.coe_int_isUnit_iff_isCoprime u (m ^ 2)).mpr hcop_u
      have hdvd_k : ((m ^ 2 : ℕ) : ℤ) ∣ (k.val : ℤ) ^ 2 + 1 := by
        have hmul : ((u : ZMod (m ^ 2)) * ((((k.val : ℤ) ^ 2 + 1 : ℤ)) : ZMod (m ^ 2))) = 0 := by
          rw [← hzero]
          push_cast
          ring
        have h2 := (IsUnit.mul_right_eq_zero hunit).mp hmul
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
        exact h2
      -- extension gives `k.val ≡ a (mod m)`
      have hmem : (m : ZMod (m ^ 2)) ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) := by
        rw [AddSubgroup.mem_zmultiples_iff]
        exact ⟨1, by simp⟩
      have hextm := hext (m : ZMod (m ^ 2)) hmem
      rw [hΦ_mul] at hextm
      have hmeq : ((k * (m : ZMod (m ^ 2))) - (a : ZMod (m ^ 2)) * (m : ZMod (m ^ 2))) = 0 := by
        rw [← hextm]; ring
      have hdvd_ka : (m : ℤ) ∣ (k.val : ℤ) - a := by
        have hkcast : ((k.val : ℤ) : ZMod (m ^ 2)) = k := by
          rw [← ZMod.natCast_zmod_val k]; simp
        have hmeq' : ((((k.val : ℤ) * (m : ℤ) - a * (m : ℤ)) : ℤ) : ZMod (m ^ 2)) = 0 := by
          have h2 : (((k.val : ℤ) * (m : ℤ) - a * (m : ℤ) : ℤ) : ZMod (m ^ 2))
              = ((k.val : ℤ) : ZMod (m ^ 2)) * (m : ZMod (m ^ 2))
                - (a : ZMod (m ^ 2)) * (m : ZMod (m ^ 2)) := by push_cast; ring
          rw [h2, hkcast]
          exact hmeq
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmeq'
        have hfac : (k.val : ℤ) * (m : ℤ) - a * (m : ℤ) = (m : ℤ) * ((k.val : ℤ) - a) := by ring
        rw [hfac] at hmeq'
        obtain ⟨s, hs⟩ := hmeq'
        refine ⟨s, ?_⟩
        have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
        have hs' : (k.val : ℤ) * (m : ℤ) - a * (m : ℤ) = (m : ℤ) * ((m : ℤ) * s) := by
          rw [hfac, hs]
          push_cast
          ring
        exact mul_left_cancel₀ hmZ (by rwa [hfac] at hs')
      -- reduce `k² ≡ -1 (mod m²)` to `k ≡ a (mod m)`
      have hkmod_val : ((k.val : ℤ) : ZMod m) = (a : ZMod m) := by
        obtain ⟨s, hs⟩ := hdvd_ka
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        exact ⟨-s, by linarith⟩
      have hk2m : ((k.val : ℤ) : ZMod m) ^ 2 = -1 := by
        have hdvd_m : (m : ℤ) ∣ (k.val : ℤ) ^ 2 + 1 := by
          obtain ⟨s, hs⟩ := hdvd_k
          refine ⟨(m : ℤ) * s, ?_⟩
          have hm2cast : ((m ^ 2 : ℕ) : ℤ) = (m : ℤ) * (m : ℤ) := by push_cast; ring
          rw [hs, hm2cast]
          ring
        have h1 : (((k.val : ℤ) : ZMod m) ^ 2) = ((-1 : ℤ) : ZMod m) := by
          have hcast : (((k.val : ℤ) : ZMod m) ^ 2) = (((k.val : ℤ) ^ 2 : ℤ) : ZMod m) := by
            push_cast; ring
          rw [hcast, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          rcases hdvd_m with ⟨s, hs⟩
          exact ⟨-s, by linarith⟩
        have hneg : ((-1 : ℤ) : ZMod m) = -1 := by norm_num
        rw [hneg] at h1
        exact h1
      rw [← hkmod_val]
      exact hk2m
    · intro ha
      obtain ⟨k, hkmod, hk2⟩ := exists_sqrt_neg_one_lift m hm a ha
      have hkunit : IsUnit (k : ZMod (m ^ 2)) := by
        refine isUnit_iff_exists_inv.mpr ⟨-(k : ZMod (m ^ 2)), ?_⟩
        rw [mul_neg, ← pow_two, hk2]; ring
      have hinj : Function.Injective (fun x : ZMod (m ^ 2) => x * k) := by
        intro x y h
        have h' : x * k = y * k := h
        have hsub : (x - y) * k = 0 := by rw [sub_mul, h', sub_self]
        have h'' : k * (x - y) = 0 := by rwa [mul_comm] at hsub
        have : x - y = 0 := (IsUnit.mul_right_eq_zero hkunit).mp h''
        exact sub_eq_zero.mp this
      let fmul : ZMod (m ^ 2) →+ ZMod (m ^ 2) := AddMonoidHom.mulRight k
      have hfmul_apply : ∀ x, fmul x = x * k := fun x => rfl
      have hfmul_inj : Function.Injective fmul := by
        intro x y h
        exact hinj (by simpa only [hfmul_apply] using h)
      have hbi : Function.Bijective fmul :=
        ⟨hfmul_inj, Finite.injective_iff_surjective.mp hfmul_inj⟩
      let Φ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2) := AddEquiv.ofBijective fmul hbi
      refine ⟨Φ, ?_, ?_⟩
      · intro x
        change cyclicFormSq m u (fmul x) = - cyclicFormSq m u x
        rw [hfmul_apply]
        simpa [mul_comm] using cyclicFormSq_mul_anti m hm0 u k hk2 x
      · intro x hx
        change fmul x = (a : ZMod (m ^ 2)) * x
        rw [hfmul_apply]
        obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        have hxeq : j • (m : ZMod (m ^ 2)) = ((j * (m : ℤ) : ℤ) : ZMod (m ^ 2)) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [hxeq]
        have hdvd : (m : ℤ) ∣ k - a := by
          rw [ZMod.intCast_eq_intCast_iff] at hkmod
          have h' := Int.modEq_iff_dvd.mp hkmod
          rcases h' with ⟨s, hs⟩
          exact ⟨-s, by linarith⟩
        obtain ⟨s, hs⟩ := hdvd
        have hdiff : (((j * (m : ℤ) : ℤ) : ZMod (m ^ 2)) * k -
            (a : ZMod (m ^ 2)) * ((j * (m : ℤ) : ℤ) : ZMod (m ^ 2))) = 0 := by
          have h1 : (((j * (m : ℤ) : ℤ) : ZMod (m ^ 2)) * k -
              (a : ZMod (m ^ 2)) * ((j * (m : ℤ) : ℤ) : ZMod (m ^ 2)))
              = (((j * (m : ℤ) * (k - a) : ℤ)) : ZMod (m ^ 2)) := by
            push_cast; ring
          rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨j * s, ?_⟩
          rw [hs]; push_cast; ring
        exact sub_eq_zero.mp hdiff

end CyclicOdd

/-- **Theorem `q5lagr`, cyclic odd-group clause, identity.** For `m` odd and
`u` coprime to `m`, the identity of `L = m·Z/m²` extends to an anti-isometry
of `A = (Z/m², u x²/m²)` iff `m = 1`. -/
theorem q5lagr_cyclic_odd_identity (m : ℕ) (hm : Odd m) (u : ℤ)
    (hu : Nat.Coprime (Int.natAbs u) m) :
    (∃ Φ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cyclicFormSq m u) Φ ∧
        ∀ x ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)), Φ x = x)
      ↔ m = 1 := by
  have h := q5lagr_cyclic_odd m hm u hu (1 : ℤ)
  simp only [Int.cast_one] at h
  have hrew : (∃ Φ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cyclicFormSq m u) Φ ∧
        ∀ x ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)), Φ x = 1 * x)
      ↔ ∃ Φ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cyclicFormSq m u) Φ ∧
        ∀ x ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)), Φ x = x := by
    constructor <;> rintro ⟨Φ, hΦ, hext⟩ <;> refine ⟨Φ, hΦ, ?_⟩ <;> intro x hx
    · simpa using hext x hx
    · simpa using hext x hx
  rw [← hrew, h]
  constructor
  · intro h1
    have h2 : (2 : ZMod m) = 0 := by
      have h1' : (1 : ZMod m) = -1 := by
        simpa using h1
      have hsum := congrArg (fun z : ZMod m => z + 1) h1'
      have hL : (2 : ZMod m) = 1 + 1 := by norm_num
      have hR : (-1 : ZMod m) + 1 = 0 := by ring
      rw [hL, hsum, hR]
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h' | h'
    · exact h'
    · subst h'
      rcases hm with ⟨k, hk⟩
      omega
  · intro hm1
    subst hm1
    haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _

/-! ## The order-16 example `E_2 = ((Z/4)^2, xy/4)` -/

section E2Example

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

/-- The doubling map on `E_2`. -/
def dblE2 : E2 →+ E2 where
  toFun := fun x => (2 * x.1, 2 * x.2)
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp [mul_add]

/-- The characteristic Lagrangian `L_0 = 2E_2 ≅ (Z/2)^2`. -/
noncomputable def L0 : AddSubgroup E2 := dblE2.ker

private lemma zmod4_two_mul_eq_zero (z : ZMod 4) : 2 * z = 0 → z = 0 ∨ z = 2 := by
  revert z; decide

private lemma zmod4_mul_two_eq_zero (z : ZMod 4) : z * 2 = 0 → z = 0 ∨ z = 2 := by
  revert z; decide

lemma mem_L0_iff (x : E2) :
    x ∈ L0 ↔ (x.1 = 0 ∨ x.1 = 2) ∧ (x.2 = 0 ∨ x.2 = 2) := by
  rw [L0, AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h1 : 2 * x.1 = 0 := by simpa [dblE2] using congrArg Prod.fst h
    have h2 : 2 * x.2 = 0 := by simpa [dblE2] using congrArg Prod.snd h
    exact ⟨zmod4_two_mul_eq_zero x.1 h1, zmod4_two_mul_eq_zero x.2 h2⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [dblE2, h1, h2] <;> decide

lemma L0_isotropic : ∀ x ∈ L0, qE2 x = 0 := by
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_L0_iff x).mp hx
  have hprod : x.1 * x.2 = 0 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h1, h2] <;> decide
  rw [qE2, hprod]
  simp

lemma L0_maximal : ∀ x : E2, (∀ y ∈ L0, polar qE2 x y = 0) → x ∈ L0 := by
  intro x hx
  have h20 : ((2 : ZMod 4), (0 : ZMod 4)) ∈ L0 := by
    rw [mem_L0_iff]; norm_num
  have h02 : ((0 : ZMod 4), (2 : ZMod 4)) ∈ L0 := by
    rw [mem_L0_iff]; norm_num
  have h1 : polar qE2 x (2, 0) = 0 := hx _ h20
  have h2 : polar qE2 x (0, 2) = 0 := hx _ h02
  rw [polar_qE2] at h1 h2
  have hx2 : x.2 = 0 ∨ x.2 = 2 := by
    have h1z : (x.1 * 0 + x.2 * 2 : ZMod 4) = 0 := by
      have h1' := (qE2_div_eq_zero_iff (((x.1 * 0 + x.2 * 2).val : ℕ) : ℤ)).mp h1
      rw [intCast_val_zmod4] at h1'
      exact h1'
    apply zmod4_mul_two_eq_zero
    simpa using h1z
  have hx1 : x.1 = 0 ∨ x.1 = 2 := by
    have h2z : (x.1 * 2 + x.2 * 0 : ZMod 4) = 0 := by
      have h2' := (qE2_div_eq_zero_iff (((x.1 * 2 + x.2 * 0).val : ℕ) : ℤ)).mp h2
      rw [intCast_val_zmod4] at h2'
      exact h2'
    apply zmod4_mul_two_eq_zero
    simpa using h2z
  rw [mem_L0_iff]
  exact ⟨hx1, hx2⟩

lemma isLagrangian_L0 : IsLagrangian qE2 L0 :=
  ⟨L0_isotropic, L0_maximal⟩

lemma L0_characteristic : ∀ e : E2 ≃+ E2, ∀ x ∈ L0, e x ∈ L0 := by
  intro e x hx
  have hdbl : ∀ y : E2, dblE2 y = y + y := by
    intro y; ext <;> simp [dblE2] <;> ring
  have hx0 : dblE2 x = 0 := by
    rwa [L0, AddMonoidHom.mem_ker] at hx
  rw [L0, AddMonoidHom.mem_ker]
  rw [hdbl (e x), ← e.map_add, ← hdbl x, hx0, map_zero]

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

/-- Anti-isometry condition in matrix entries over `ZMod 4`. -/
lemma antiE2_matrix_iff (p1 p2 q1 q2 : ZMod 4) :
    (p1 * p2 = 0 ∧ q1 * q2 = 0 ∧ p1 * q2 + q1 * p2 = 3) ↔
      (p1 = 0 ∧ p2 = 1 ∧ q1 = 3 ∧ q2 = 0) ∨
      (p1 = 0 ∧ p2 = 3 ∧ q1 = 1 ∧ q2 = 0) ∨
      (p1 = 1 ∧ p2 = 0 ∧ q1 = 0 ∧ q2 = 3) ∨
      (p1 = 3 ∧ p2 = 0 ∧ q1 = 0 ∧ q2 = 1) := by
  revert p1 p2 q1 q2
  decide

/-- Every anti-isometry of `E_2` is one of the four explicit maps. -/
lemma antiE2_classification_matrices (e : E2 ≃+ E2) (he : IsAntiIsometry qE2 e) :
    ((e (1, 0)).1 = 0 ∧ (e (1, 0)).2 = 1 ∧ (e (0, 1)).1 = 3 ∧ (e (0, 1)).2 = 0) ∨
    ((e (1, 0)).1 = 0 ∧ (e (1, 0)).2 = 3 ∧ (e (0, 1)).1 = 1 ∧ (e (0, 1)).2 = 0) ∨
    ((e (1, 0)).1 = 1 ∧ (e (1, 0)).2 = 0 ∧ (e (0, 1)).1 = 0 ∧ (e (0, 1)).2 = 3) ∨
    ((e (1, 0)).1 = 3 ∧ (e (1, 0)).2 = 0 ∧ (e (0, 1)).1 = 0 ∧ (e (0, 1)).2 = 1) := by
  set p1 := (e (1, 0)).1
  set p2 := (e (1, 0)).2
  set q1 := (e (0, 1)).1
  set q2 := (e (0, 1)).2
  have h10 : e (1, 0) = (p1, p2) := rfl
  have h01 : e (0, 1) = (q1, q2) := rfl
  have hA : qE2 (e (1, 0)) = - qE2 (1, 0) := he (1, 0)
  have hB : qE2 (e (0, 1)) = - qE2 (0, 1) := he (0, 1)
  have hC : qE2 (e (1, 1)) = - qE2 (1, 1) := he (1, 1)
  have hq10 : qE2 (1, 0) = 0 := by simp [qE2]
  have hq01 : qE2 (0, 1) = 0 := by simp [qE2]
  have hp : p1 * p2 = 0 := by
    have h : qE2 (p1, p2) = 0 := by
      have h' := hA
      rwa [h10, hq10, neg_zero] at h'
    have h' := (qE2_div_eq_zero_iff (((p1 * p2).val : ℕ) : ℤ)).mp (by simpa [qE2] using h)
    rwa [intCast_val_zmod4] at h'
  have hq : q1 * q2 = 0 := by
    have h : qE2 (q1, q2) = 0 := by
      have h' := hB
      rwa [h01, hq01, neg_zero] at h'
    have h' := (qE2_div_eq_zero_iff (((q1 * q2).val : ℕ) : ℤ)).mp (by simpa [qE2] using h)
    rwa [intCast_val_zmod4] at h'
  have hpq : p1 * q2 + q1 * p2 = 3 := by
    have he11 : e (1, 1) = (p1 + q1, p2 + q2) := by
      have hsum : ((1 : ZMod 4), (1 : ZMod 4)) = ((1, 0) : E2) + ((0, 1) : E2) := by
        ext <;> simp
      rw [hsum, map_add]
      simp [h10, h01]
    have hsum : qE2 (p1 + q1, p2 + q2) + qE2 (1, 1) = 0 := by
      have h := hC
      rw [he11] at h
      rw [h]; abel
    have hprod := (qE2_add_eq_zero_iff (p1 + q1, p2 + q2) (1, 1)).mp hsum
    have hz : (p1 + q1) * (p2 + q2) + 1 = 0 := by
      simpa using hprod
    have hexp : (p1 + q1) * (p2 + q2) = p1 * p2 + (p1 * q2 + q1 * p2) + q1 * q2 := by ring
    rw [hexp, hp, hq] at hz
    have h2 : p1 * q2 + q1 * p2 = -1 := by linear_combination hz
    have h3 : (-1 : ZMod 4) = 3 := by decide
    rw [h2, h3]
  exact (antiE2_matrix_iff p1 p2 q1 q2).mp ⟨hp, hq, hpq⟩

/-- The four explicit anti-isometries of `E_2`. -/
def anti1 : E2 ≃+ E2 where
  toFun := fun x => (x.2, -x.1)
  invFun := fun x => (-x.2, x.1)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring

def anti2 : E2 ≃+ E2 where
  toFun := fun x => (-x.2, x.1)
  invFun := fun x => (x.2, -x.1)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring

def anti3 : E2 ≃+ E2 where
  toFun := fun x => (x.1, -x.2)
  invFun := fun x => (x.1, -x.2)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring

def anti4 : E2 ≃+ E2 where
  toFun := fun x => (-x.1, x.2)
  invFun := fun x => (-x.1, x.2)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  map_add' := by intro x y; ext <;> simp <;> ring

lemma anti1_isAnti : IsAntiIsometry qE2 anti1 := by
  intro x
  have hsum : qE2 (anti1 x) + qE2 x = 0 := by
    apply (qE2_add_eq_zero_iff (anti1 x) x).mpr
    change x.2 * (-x.1) + x.1 * x.2 = 0
    ring
  exact eq_neg_of_add_eq_zero_left hsum

lemma anti2_isAnti : IsAntiIsometry qE2 anti2 := by
  intro x
  have hsum : qE2 (anti2 x) + qE2 x = 0 := by
    apply (qE2_add_eq_zero_iff (anti2 x) x).mpr
    change (-x.2) * x.1 + x.1 * x.2 = 0
    ring
  exact eq_neg_of_add_eq_zero_left hsum

lemma anti3_isAnti : IsAntiIsometry qE2 anti3 := by
  intro x
  have hsum : qE2 (anti3 x) + qE2 x = 0 := by
    apply (qE2_add_eq_zero_iff (anti3 x) x).mpr
    change x.1 * (-x.2) + x.1 * x.2 = 0
    ring
  exact eq_neg_of_add_eq_zero_left hsum

lemma anti4_isAnti : IsAntiIsometry qE2 anti4 := by
  intro x
  have hsum : qE2 (anti4 x) + qE2 x = 0 := by
    apply (qE2_add_eq_zero_iff (anti4 x) x).mpr
    change (-x.1) * x.2 + x.1 * x.2 = 0
    ring
  exact eq_neg_of_add_eq_zero_left hsum

/-- Every anti-isometry of `E_2` is one of the four explicit maps. -/
lemma antiE2_classification (e : E2 ≃+ E2) (he : IsAntiIsometry qE2 e) :
    e = anti1 ∨ e = anti2 ∨ e = anti3 ∨ e = anti4 := by
  have hm := antiE2_classification_matrices e he
  have h3 : (3 : ZMod 4) = -1 := by decide
  rcases hm with ⟨h1, h2, h3', h4⟩ | ⟨h1, h2, h3', h4⟩ | ⟨h1, h2, h3', h4⟩ | ⟨h1, h2, h3', h4⟩
  · -- (0,1,3,0) is anti2
    right; left
    apply AddEquiv.ext
    intro x
    rw [addEquiv_matrix_form e x, h1, h2, h3', h4]
    change (x.1 * 0 + x.2 * 3, x.1 * 1 + x.2 * 0) = anti2 x
    simp [anti2, h3]
  · -- (0,3,1,0) is anti1
    left
    apply AddEquiv.ext
    intro x
    rw [addEquiv_matrix_form e x, h1, h2, h3', h4]
    change (x.1 * 0 + x.2 * 1, x.1 * 3 + x.2 * 0) = anti1 x
    simp [anti1, h3]
  · -- (1,0,0,3) is anti3
    right; right; left
    apply AddEquiv.ext
    intro x
    rw [addEquiv_matrix_form e x, h1, h2, h3', h4]
    change (x.1 * 1 + x.2 * 0, x.1 * 0 + x.2 * 3) = anti3 x
    simp [anti3, h3]
  · -- (3,0,0,1) is anti4
    right; right; right
    apply AddEquiv.ext
    intro x
    rw [addEquiv_matrix_form e x, h1, h2, h3', h4]
    change (x.1 * 3 + x.2 * 0, x.1 * 0 + x.2 * 1) = anti4 x
    simp [anti4, h3]

lemma antiE2_distinct :
    anti1 ≠ anti2 ∧ anti1 ≠ anti3 ∧ anti1 ≠ anti4 ∧
    anti2 ≠ anti3 ∧ anti2 ≠ anti4 ∧ anti3 ≠ anti4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have h' := congrArg (fun e : E2 ≃+ E2 => e (1, 0)) h; revert h'; decide)

/-- There are exactly four anti-isometries of `E_2`, namely the four explicit maps. -/
theorem antiE2_exactly_four :
    (∀ e : E2 ≃+ E2, IsAntiIsometry qE2 e ↔
      e = anti1 ∨ e = anti2 ∨ e = anti3 ∨ e = anti4) ∧
    anti1 ≠ anti2 ∧ anti1 ≠ anti3 ∧ anti1 ≠ anti4 ∧
    anti2 ≠ anti3 ∧ anti2 ≠ anti4 ∧ anti3 ≠ anti4 := by
  refine ⟨fun e => ⟨antiE2_classification e, ?_⟩, antiE2_distinct⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact anti1_isAnti
  · exact anti2_isAnti
  · exact anti3_isAnti
  · exact anti4_isAnti

/-- Coordinate swap on `E_2`. -/
def swapE2 : E2 ≃+ E2 where
  toFun := fun x => (x.2, x.1)
  invFun := fun x => (x.2, x.1)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp
  map_add' := by intro x y; ext <;> simp [add_comm]

/-- Restriction of an additive automorphism of `E_2` to the characteristic
Lagrangian `L_0`. -/
def restrictL0 (e : E2 ≃+ E2) : L0 ≃+ L0 where
  toFun := fun x => ⟨e x.1, L0_characteristic e x.1 x.2⟩
  invFun := fun x => ⟨e.symm x.1, L0_characteristic e.symm x.1 x.2⟩
  left_inv := by intro x; apply Subtype.ext; simp
  right_inv := by intro x; apply Subtype.ext; simp
  map_add' := by intro x y; apply Subtype.ext; simp

/-- The swap automorphism of `L_0`. -/
noncomputable def swapL0 : L0 ≃+ L0 := restrictL0 swapE2

/-- The 3-cycle `(x,y) ↦ (y, x+y)` of `E_2`; its restriction to `L_0` has
order `3`. -/
def threeCycleE2 : E2 ≃+ E2 where
  toFun := fun x => (x.2, x.1 + x.2)
  invFun := fun x => (x.2 - x.1, x.1)
  left_inv := by intro x; ext <;> simp <;> ring
  right_inv := by intro x; ext <;> simp <;> ring
  map_add' := by intro x y; ext <;> simp <;> ring

private lemma restrict_anti1 : restrictL0 anti1 = swapL0 := by
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  rcases x with ⟨⟨a, b⟩, hx⟩
  obtain ⟨h1, h2⟩ := (mem_L0_iff (a, b)).mp hx
  change anti1 (a, b) = swapE2 (a, b)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private lemma restrict_anti2 : restrictL0 anti2 = swapL0 := by
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  rcases x with ⟨⟨a, b⟩, hx⟩
  obtain ⟨h1, h2⟩ := (mem_L0_iff (a, b)).mp hx
  change anti2 (a, b) = swapE2 (a, b)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private lemma restrict_anti3 : restrictL0 anti3 = AddEquiv.refl L0 := by
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  rcases x with ⟨⟨a, b⟩, hx⟩
  obtain ⟨h1, h2⟩ := (mem_L0_iff (a, b)).mp hx
  change anti3 (a, b) = (a, b)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private lemma restrict_anti4 : restrictL0 anti4 = AddEquiv.refl L0 := by
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  rcases x with ⟨⟨a, b⟩, hx⟩
  obtain ⟨h1, h2⟩ := (mem_L0_iff (a, b)).mp hx
  change anti4 (a, b) = (a, b)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

/-- The restrictions of the anti-isometries of `E_2` to `L_0` are only the
identity and the coordinate swap. -/
lemma restrictL0_anti (e : E2 ≃+ E2) (he : IsAntiIsometry qE2 e) :
    restrictL0 e = AddEquiv.refl L0 ∨ restrictL0 e = swapL0 := by
  rcases antiE2_classification e he with rfl | rfl | rfl | rfl
  · right; exact restrict_anti1
  · right; exact restrict_anti2
  · left; exact restrict_anti3
  · left; exact restrict_anti4

private def l20 : L0 := ⟨(2, 0), by rw [mem_L0_iff]; norm_num⟩
private def l02 : L0 := ⟨(0, 2), by rw [mem_L0_iff]; norm_num⟩

private lemma l20_ne_l02 : l20 ≠ l02 := by
  intro h
  have h' := congrArg (fun x : L0 => x.1.1) h
  simp [l20, l02] at h'
  revert h'
  decide

private lemma swapL0_ne_refl : swapL0 ≠ AddEquiv.refl L0 := by
  intro h
  have h' := congrArg (fun e : L0 ≃+ L0 => e l02) h
  have h1 : swapL0 l02 = l20 := by
    apply Subtype.ext
    change swapE2 (0, 2) = (2, 0)
    simp [swapE2]
  have h2 : (AddEquiv.refl L0) l02 = l02 := rfl
  rw [h1, h2] at h'
  exact l20_ne_l02 h'

private lemma threeCycle_ne_refl : restrictL0 threeCycleE2 ≠ AddEquiv.refl L0 := by
  intro h
  have h' := congrArg (fun e : L0 ≃+ L0 => e l20) h
  have h1 : restrictL0 threeCycleE2 l20 = l02 := by
    apply Subtype.ext
    change threeCycleE2 (2, 0) = (0, 2)
    simp [threeCycleE2]
  have h2 : (AddEquiv.refl L0) l20 = l20 := rfl
  rw [h1, h2] at h'
  exact l20_ne_l02 h'.symm

private lemma threeCycle_ne_swap : restrictL0 threeCycleE2 ≠ swapL0 := by
  intro h
  have h' := congrArg (fun e : L0 ≃+ L0 => e l02) h
  have h1 : restrictL0 threeCycleE2 l02 = ⟨(2, 2), by rw [mem_L0_iff]; norm_num⟩ := by
    apply Subtype.ext
    change threeCycleE2 (0, 2) = (2, 2)
    simp [threeCycleE2]
  have h2 : swapL0 l02 = l20 := by
    apply Subtype.ext
    change swapE2 (0, 2) = (2, 0)
    simp [swapE2]
  rw [h1, h2] at h'
  -- compare first coordinates: 2 ≠ 2? both first coord 2; compare second: 2 ≠ 0
  have h'' := congrArg (fun x : L0 => x.1.2) h'
  simp at h''
  revert h''
  decide

/-- The image of the restriction map `Anti(E_2) → Aut(L_0)` is exactly
`{id, swap}`, a subgroup of order `2`. -/
theorem restrictL0_image :
    restrictL0 anti1 = swapL0 ∧ restrictL0 anti3 = AddEquiv.refl L0 ∧
      swapL0 ≠ AddEquiv.refl L0 :=
  ⟨restrict_anti1, restrict_anti3, swapL0_ne_refl⟩

/-- **Theorem `q5lagr`, order-16 failure.** The characteristic Lagrangian
`L_0 = 2E_2` of `E_2 = ((Z/4)^2, xy/4)` admits an automorphism (the 3-cycle
`(x,y) ↦ (y, x+y)`) which does not extend to an anti-isometry of `E_2`. The
restrictions of all anti-isometries of `E_2` to `L_0` are only the identity
and the swap. -/
theorem q5lagr_E2_failure :
    (∀ e : E2 ≃+ E2, IsAntiIsometry qE2 e →
        restrictL0 e = AddEquiv.refl L0 ∨ restrictL0 e = swapL0) ∧
      ∃ φ : L0 ≃+ L0,
        ¬ ∃ Φ : E2 ≃+ E2, IsAntiIsometry qE2 Φ ∧ ∀ l : L0, Φ l.1 = (φ l).1 := by
  refine ⟨restrictL0_anti, restrictL0 threeCycleE2, ?_⟩
  rintro ⟨Φ, hΦ, hext⟩
  have hres : restrictL0 Φ = restrictL0 threeCycleE2 := by
    apply AddEquiv.ext
    intro l
    apply Subtype.ext
    exact hext l
  rcases restrictL0_anti Φ hΦ with h | h
  · rw [h] at hres
    exact threeCycle_ne_refl hres.symm
  · rw [h] at hres
    exact threeCycle_ne_swap hres.symm


end E2Example

end PaperA

/-! ## Axiom audit -/

#print axioms PaperA.q5lagr_of_cocycle
#print axioms PaperA.q5lagr_cocycle_of_extend
#print axioms PaperA.q5lagr_criterion
#print axioms PaperA.q5lagr_section_independent
#print axioms PaperA.polar_qE2
#print axioms PaperA.isQuadraticForm_qE2
#print axioms PaperA.isNonDegenerate_qE2
#print axioms PaperA.mem_L0_iff
#print axioms PaperA.anti1_isAnti
#print axioms PaperA.anti2_isAnti
#print axioms PaperA.anti3_isAnti
#print axioms PaperA.anti4_isAnti
#print axioms PaperA.q5lagr_cyclic_odd
#print axioms PaperA.q5lagr_cyclic_odd_identity
#print axioms PaperA.isFiniteMetricGroup_qE2
#print axioms PaperA.isLagrangian_L0
#print axioms PaperA.antiE2_classification
#print axioms PaperA.antiE2_exactly_four
#print axioms PaperA.restrictL0_anti
#print axioms PaperA.restrictL0_image
#print axioms PaperA.swapL0_ne_refl
#print axioms PaperA.q5lagr_E2_failure
#print axioms PaperA.L0_characteristic
