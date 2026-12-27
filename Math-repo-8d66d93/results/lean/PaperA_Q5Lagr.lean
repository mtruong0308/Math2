/-
  Paper A, §9 ("Anti-isometries, Witt cancellation and lifting (Q5)"), Theorem
  "Lagrangians" (`thm:q5lagr`, signature-mod8.tex lines 1100--1116).

  Formalised clauses:
  * `q5lagr_criterion` (the general criterion): for a finite metric group `(A,q)`,
    an isotropic Lagrangian `L ≤ A`, a set-theoretic section `s : L^* → A`
    (`L^* = Hom(L, ℝ/ℤ)`) with cocycle `c(f,g) = s(f)+s(g)-s(f+g) ∈ L` and
    `Q(f) = q(s(f))`, an automorphism `φ ∈ Aut(L)` extends to an anti-isometry of
    `A` iff there is `t : L^* → L` solving the two displayed equations with
    `σ̄ = -φ^{-*}`;
  * `q5lagr_cyclic_odd`: the cyclic odd clause: for `A = (ℤ/m², u x²/m²)` (`m` odd,
    `u` a unit mod `m`), multiplication by `a` on `L = m ℤ/m²` extends to an
    anti-isometry of `A` iff `a² ≡ -1 (mod m)` (`(m : ℤ) ∣ a² + 1`);
  * `q5lagr_cyclic_odd_identity`: the identity of `L` extends iff `m = 1`.

  Not formalised: the minimality clause (minimal order 16, `E_2 = ((ℤ/4)^2, xy/4)`,
  `|Aut(E_2)| = 96`, `|Anti(E_2)| = 4`, and the non-characteristic order-16 example).
  The Lagrangian property of `L = m ℤ/m²` is not separately stated (the cyclic clause
  is proved directly from the definition of extension).
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped BigOperators

namespace PaperA

attribute [local instance] Classical.propDecidable

/-! ## The value group `ℝ/ℤ`, quadratic forms and finite metric groups -/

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

end IsQuadraticForm

/-- A subgroup is a Lagrangian if `q` vanishes on it, its polar form vanishes on it,
and it is maximal with this property (`L = L^⊥`). -/
def IsLagrangian (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

/-- The restricted form on a subgroup is a quadratic form. -/
lemma isQuadraticForm_restrict (q : A → QZ) (hq : IsQuadraticForm q) (L : AddSubgroup A) :
    IsQuadraticForm (fun l : L => q l.1) where
  map_zero := by simp [hq.map_zero]
  map_neg := by intro x; simp [hq.map_neg]
  polar_add_left := by
    intro x y z
    exact hq.polar_add_left x.1 y.1 z.1
  polar_add_right := by
    intro x y z
    exact hq.polar_add_right x.1 y.1 z.1

end Quadratic

/-! ## Isometries and anti-isometries -/

section Isometry

variable {A : Type*} [AddCommGroup A]

/-- Two forms are isometric if an additive equivalence identifies them. -/
def Isometric {B : Type*} [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

/-- An anti-isometry of a quadratic form: an additive automorphism negating `q`. -/
def IsAntiIsometry (q : A → QZ) (e : A ≃+ A) : Prop :=
  ∀ x, q (e x) = - q x

/-- An anti-isometry negates the polar form. -/
lemma polar_antiIsometry {q : A → QZ} (hq : IsQuadraticForm q) {e : A ≃+ A}
    (he : IsAntiIsometry q e) (x y : A) :
    polar q (e x) (e y) = - polar q x y := by
  have hmul : q (e x + e y) = - q (x + y) := by
    rw [← map_add, he (x + y)]
  simp only [polar, hmul, he x, he y]
  abel

end Isometry

/-! ## The dual `L^* = Hom(L, ℝ/ℤ)` and the restriction map `A → L^*` -/

section Dual

variable {A : Type*} [AddCommGroup A]

/-- Restriction of the character `b(x, ·)` to a subgroup `L`, as an additive map
`A →+ Hom(L, ℝ/ℤ)`. -/
def polarRestrict (q : A → QZ) (hq : IsQuadraticForm q) (L : AddSubgroup A) :
    A →+ (L →+ QZ) where
  toFun := fun x =>
    { toFun := fun l => polar q x l.1
      map_zero' := hq.polar_zero_right x
      map_add' := fun l1 l2 => hq.polar_add_right x l1.1 l2.1 }
  map_zero' := by
    ext l
    simp [hq.polar_zero_left]
  map_add' := fun x y => by
    ext l
    simp [hq.polar_add_left]

@[simp] lemma polarRestrict_apply (q : A → QZ) (hq : IsQuadraticForm q)
    (L : AddSubgroup A) (x : A) (l : L) :
    polarRestrict q hq L x l = polar q x l.1 := rfl

/-- The kernel of `A → L^*` is `L` when `L` is a Lagrangian. -/
lemma polarRestrict_eq_zero_iff (q : A → QZ) (hq : IsQuadraticForm q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) (a : A) :
    polarRestrict q hq L a = 0 ↔ a ∈ L := by
  constructor
  · intro h
    apply hL.2.2 a
    intro l hl
    have := DFunLike.congr_fun h ⟨l, hl⟩
    simpa using this
  · intro ha
    ext l
    exact hL.2.1 a ha l.1 l.2

end Dual

/-! ## The general Lagrangian criterion (`thm:q5lagr`) -/

section Criterion

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The dual automorphism `σ̄ = -φ^{-*}` of `L^* = Hom(L, ℝ/ℤ)`: `(σ̄ f)(l) = -f(φ^{-1} l)`. -/
def sigmaBar {L : AddSubgroup A} (φ : L ≃+ L) (f : L →+ QZ) : L →+ QZ :=
  -(f.comp φ.symm.toAddMonoidHom)

@[simp] lemma sigmaBar_apply {L : AddSubgroup A} (φ : L ≃+ L) (f : L →+ QZ) (l : L) :
    sigmaBar φ f l = - f (φ.symm l) := rfl

lemma sigmaBar_add {L : AddSubgroup A} (φ : L ≃+ L) (f g : L →+ QZ) :
    sigmaBar φ (f + g) = sigmaBar φ f + sigmaBar φ g := by
  ext l
  simp [sigmaBar_apply, add_comm]

lemma sigmaBar_zero {L : AddSubgroup A} (φ : L ≃+ L) :
    sigmaBar φ (0 : L →+ QZ) = 0 := by
  ext l
  simp [sigmaBar_apply]

lemma sigmaBar_injective {L : AddSubgroup A} (φ : L ≃+ L) :
    Function.Injective (sigmaBar φ) := by
  intro f g h
  ext l
  have hl := DFunLike.congr_fun h (φ l)
  simp only [sigmaBar_apply, AddEquiv.symm_apply_apply] at hl
  exact neg_inj.mp hl

lemma sigmaBar_eval_phi {L : AddSubgroup A} (φ : L ≃+ L) (f : L →+ QZ) (l : L) :
    sigmaBar φ f (φ l) = - f l := by
  simp [sigmaBar_apply]

/-- The cocycle of a set-theoretic section `s : L^* → A`:
`c(f,g) = s(f) + s(g) - s(f+g) ∈ L`. -/
noncomputable def cocycle (q : A → QZ) (hq : IsQuadraticForm q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) (s : (L →+ QZ) → A)
    (hs : ∀ f, polarRestrict q hq L (s f) = f) (f g : L →+ QZ) : L :=
  ⟨s f + s g - s (f + g), (polarRestrict_eq_zero_iff q hq hL _).mp (by
    rw [map_sub, map_add, hs f, hs g, hs (f + g)]
    abel)⟩

@[simp] lemma cocycle_coe (q : A → QZ) (hq : IsQuadraticForm q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) (s : (L →+ QZ) → A)
    (hs : ∀ f, polarRestrict q hq L (s f) = f) (f g : L →+ QZ) :
    (cocycle q hq hL s hs f g).1 = s f + s g - s (f + g) := rfl

/-- `Q(f) = q(s(f))`. -/
def Qval (q : A → QZ) {L : AddSubgroup A} (s : (L →+ QZ) → A) (f : L →+ QZ) : QZ :=
  q (s f)

private lemma q5lagr_rearrange {M : Type*} [AddCommGroup M]
    (sf sg sfg c1 c2 tf tg tfg phic1 phia phib : M)
    (hsc : sfg = sf + sg - c2) (hc : tfg + phic1 = tf + tg + c2) :
    sfg + tfg + (phic1 + phia + phib) = (sf + tf + phia) + (sg + tg + phib) := by
  rw [hsc]
  calc sf + sg - c2 + tfg + (phic1 + phia + phib)
      = (sf + sg - c2) + (tfg + phic1) + (phia + phib) := by abel
    _ = (sf + sg - c2) + (tf + tg + c2) + (phia + phib) := by rw [hc]
    _ = (sf + tf + phia) + (sg + tg + phib) := by abel

private lemma q5lagr_forward_cancel {M : Type*} [AddCommGroup M]
    (a b c2 tfg phic tfa tga : M)
    (h : a + b - c2 + tfg + phic = (a + tfa) + (b + tga)) :
    tfg + phic = tfa + tga + c2 := by
  have h1 : -c2 + tfg + phic = tfa + tga := by
    have h2 : (a + b - c2 + tfg + phic) - (a + b) = tfa + tga := by
      rw [h]; abel
    have h3 : (a + b - c2 + tfg + phic) - (a + b) = -c2 + tfg + phic := by abel
    rw [h3] at h2
    exact h2
  calc tfg + phic = (-c2 + tfg + phic) + c2 := by abel
    _ = (tfa + tga) + c2 := by rw [h1]
    _ = tfa + tga + c2 := rfl

/-- **Theorem `thm:q5lagr` (Lagrangians), general criterion.**  Let `(A,q)` be a finite
metric group, `L ≤ A` an isotropic Lagrangian, and `s : L^* → A` a set-theoretic
section with cocycle `c` and `Q(f) = q(s(f))`.  An automorphism `φ ∈ Aut(L)` extends
to an anti-isometry of `A` iff there is `t : L^* → L` satisfying
`t(f+g) + φ(c(f,g)) = t(f) + t(g) + c(σ̄f, σ̄g)` and
`Q(σ̄f) + σ̄(f)(t(f)) = -Q(f)`, where `σ̄ = -φ^{-*}`. -/
theorem q5lagr_criterion (hq : IsFiniteMetricGroup q) {L : AddSubgroup A}
    (hL : IsLagrangian q L) (s : (L →+ QZ) → A)
    (hs : ∀ f, polarRestrict q hq.1 L (s f) = f) (φ : L ≃+ L) :
    (∃ ψ : A ≃+ A, IsAntiIsometry q ψ ∧ ∀ l : L, ψ l.1 = (φ l).1) ↔
      ∃ t : (L →+ QZ) → L,
        (∀ f g : L →+ QZ,
          t (f + g) + φ (cocycle q hq.1 hL s hs f g) =
            t f + t g + cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)) ∧
        (∀ f : L →+ QZ, Qval q s (sigmaBar φ f) + (sigmaBar φ f) (t f) = - Qval q s f) := by
  constructor
  · rintro ⟨ψ, hψ, hext⟩
    have hψsymm : ∀ l : L, ψ.symm l.1 = (φ.symm l).1 := by
      intro l
      have h : ψ (φ.symm l).1 = l.1 := by
        rw [hext (φ.symm l)]
        simp
      calc ψ.symm l.1 = ψ.symm (ψ (φ.symm l).1) := by rw [h]
        _ = (φ.symm l).1 := ψ.symm_apply_apply _
    have hmem : ∀ f : L →+ QZ, ψ (s f) - s (sigmaBar φ f) ∈ L := by
      intro f
      rw [← polarRestrict_eq_zero_iff q hq.1 hL]
      ext l
      have h1 : polar q (ψ (s f)) l.1 = (sigmaBar φ f) l := by
        have hp := polar_antiIsometry hq.1 hψ (s f) (ψ.symm l.1)
        rw [ψ.apply_symm_apply] at hp
        rw [hp, hψsymm l, sigmaBar_apply]
        have h2 : polar q (s f) (φ.symm l).1 = f (φ.symm l) := by
          simpa using DFunLike.congr_fun (hs f) (φ.symm l)
        rw [h2]
      have h2 : polar q (s (sigmaBar φ f)) l.1 = (sigmaBar φ f) l := by
        have := DFunLike.congr_fun (hs (sigmaBar φ f)) l
        simpa using this
      show polar q (ψ (s f) - s (sigmaBar φ f)) l.1 = 0
      rw [sub_eq_add_neg, hq.1.polar_add_left, hq.1.polar_neg_left, h1, h2, add_neg_cancel]
    let tf : (L →+ QZ) → L := fun f => ⟨ψ (s f) - s (sigmaBar φ f), hmem f⟩
    have htf : ∀ f : L →+ QZ, (tf f).1 = ψ (s f) - s (sigmaBar φ f) := fun f => rfl
    refine ⟨tf, ?_, ?_⟩
    · intro f g
      apply Subtype.ext
      have h1 : ψ (s f) = s (sigmaBar φ f) + (tf f).1 := by rw [htf]; abel
      have h2 : ψ (s g) = s (sigmaBar φ g) + (tf g).1 := by rw [htf]; abel
      have h3 : ψ (s (f + g)) = s (sigmaBar φ (f + g)) + (tf (f + g)).1 := by
        rw [htf]; abel
      have h4 : ψ (cocycle q hq.1 hL s hs f g).1 =
          (φ (cocycle q hq.1 hL s hs f g)).1 :=
        hext (cocycle q hq.1 hL s hs f g)
      have h5 : ψ (s (f + g)) + ψ (cocycle q hq.1 hL s hs f g).1 = ψ (s f) + ψ (s g) := by
        rw [← map_add, ← map_add]
        congr 1
        show s (f + g) + (s f + s g - s (f + g)) = s f + s g
        abel
      have h6 : s (sigmaBar φ (f + g)) =
          s (sigmaBar φ f) + s (sigmaBar φ g) -
            (cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)).1 := by
        rw [sigmaBar_add φ f g]
        show s (sigmaBar φ f + sigmaBar φ g) =
          s (sigmaBar φ f) + s (sigmaBar φ g) -
            (s (sigmaBar φ f) + s (sigmaBar φ g) - s (sigmaBar φ f + sigmaBar φ g))
        abel
      rw [h3, h4, h1, h2, h6] at h5
      show (tf (f + g)).1 + (φ (cocycle q hq.1 hL s hs f g)).1 =
        (tf f).1 + (tf g).1 +
          (cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)).1
      exact q5lagr_forward_cancel (s (sigmaBar φ f)) (s (sigmaBar φ g))
        (cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)).1
        (tf (f + g)).1 (φ (cocycle q hq.1 hL s hs f g)).1
        (tf f).1 (tf g).1 h5
    · intro f
      have hqψ := hψ (s f)
      have h1 : ψ (s f) = s (sigmaBar φ f) + (tf f).1 := by rw [htf]; abel
      rw [h1, hq.1.quad_add] at hqψ
      have hq0 : q (tf f).1 = 0 := hL.1 _ (tf f).2
      have hp : polar q (s (sigmaBar φ f)) (tf f).1 = (sigmaBar φ f) (tf f) := by
        have := DFunLike.congr_fun (hs (sigmaBar φ f)) (tf f)
        simpa using this
      rw [hq0, hp, add_zero] at hqψ
      exact hqψ
  · -- converse: construct the anti-isometry from `t`
    rintro ⟨t, ht1, ht2⟩
    let π : A →+ (L →+ QZ) := polarRestrict q hq.1 L
    have hπ : ∀ f : L →+ QZ, π (s f) = f := hs
    have hker : ∀ a : A, π a = 0 ↔ a ∈ L := fun a =>
      polarRestrict_eq_zero_iff q hq.1 hL a
    -- normalized element `s 0 ∈ L`
    let s0L : L := ⟨s 0, (hker _).mp (by rw [hπ])⟩
    have hs0L : (s0L : A) = s 0 := rfl
    have hc00 : cocycle q hq.1 hL s hs 0 0 = s0L := by
      apply Subtype.ext
      show s 0 + s 0 - s (0 + 0) = s 0
      abel
    have hphi_s0 : (φ s0L : L) = t 0 + s0L := by
      have h := ht1 0 0
      rw [hc00, sigmaBar_zero] at h
      rw [hc00, zero_add] at h
      -- h : t 0 + φ s0L = t 0 + t 0 + s0L
      rw [add_assoc] at h
      exact add_left_cancel h
    have hphi_s0_A : (φ s0L : A) = (t 0).1 + s 0 := by
      have := congrArg Subtype.val hphi_s0
      simpa [hs0L] using this
    -- remainder map
    let lOf : A → L := fun a => ⟨a - s (π a), (hker _).mp (by rw [map_sub, hπ]; abel)⟩
    have hlOf : ∀ a : A, (lOf a).1 = a - s (π a) := fun a => rfl
    have hdecomp : ∀ a : A, s (π a) + (lOf a).1 = a := by
      intro a; rw [hlOf]; abel
    have hlOf_pi : ∀ l : L, π l.1 = 0 := by
      intro l
      ext l'
      exact hL.2.1 l.1 l.2 l'.1 l'.2
    have hlOf_L : ∀ l : L, lOf l.1 = l - s0L := by
      intro l
      apply Subtype.ext
      rw [hlOf]
      show l.1 - s (π l.1) = (l - s0L : L).1
      rw [hlOf_pi l]
      simp [hs0L]
    have hlOf_add : ∀ a a' : A,
        lOf (a + a') = cocycle q hq.1 hL s hs (π a) (π a') + lOf a + lOf a' := by
      intro a a'
      apply Subtype.ext
      rw [hlOf, map_add]
      simp only [AddSubgroup.coe_add, cocycle_coe, hlOf]
      rw [show π a + π a' = π (a + a') from (map_add π a a').symm]
      abel
    have hlOf_s : ∀ f : L →+ QZ, lOf (s f) = 0 := by
      intro f
      apply Subtype.ext
      rw [hlOf]
      show s f - s (π (s f)) = 0
      rw [hπ]
      abel
    -- define the map
    let ψf : A → A := fun a =>
      s (sigmaBar φ (π a)) + (t (π a)).1 + (φ (lOf a)).1
    have hψL : ∀ l : L, ψf l.1 = (φ l).1 := by
      intro l
      have hπl : π l.1 = 0 := hlOf_pi l
      show s (sigmaBar φ (π l.1)) + (t (π l.1)).1 + (φ (lOf l.1)).1 = (φ l).1
      rw [hπl, sigmaBar_zero, hlOf_L]
      have : ((φ (-(s0L) + l) : L) : A) = -(φ s0L : A) + (φ l).1 := by
        rw [add_comm, map_add, map_neg]
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
        abel
      -- rewrite φ(l - s0L) = φ(l - s0L)
      have hls : l - s0L = -(s0L) + l := by abel
      rw [hls, this, hphi_s0_A]
      abel
    have hψzero : ψf 0 = 0 := by
      have h1 : π (0 : A) = 0 := map_zero π
      show s (sigmaBar φ (π 0)) + (t (π 0)).1 + (φ (lOf 0)).1 = 0
      rw [h1, sigmaBar_zero]
      have hl0 : lOf 0 = - s0L := by
        have := hlOf_L 0
        -- lOf (0) = lOf (0 : L).1
        simpa using hlOf_L (0 : L)
      rw [hl0]
      simp only [map_neg, AddSubgroup.coe_neg]
      rw [hphi_s0_A]
      abel
    have hψadd : ∀ a a' : A, ψf (a + a') = ψf a + ψf a' := by
      intro a a'
      set f := π a
      set g := π a'
      have hsum : π (a + a') = f + g := map_add π a a'
      have hc : (t (f + g)).1 + (φ (cocycle q hq.1 hL s hs f g)).1 =
          (t f).1 + (t g).1 +
            (cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)).1 := by
        have := congrArg Subtype.val (ht1 f g)
        simpa only [AddSubgroup.coe_add] using this
      have hsc : s (sigmaBar φ f + sigmaBar φ g) =
          s (sigmaBar φ f) + s (sigmaBar φ g) -
            (cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)).1 := by
        simp only [cocycle_coe]
        abel
      have hlrem : (lOf (a + a')).1 = (cocycle q hq.1 hL s hs f g).1 +
          (lOf a).1 + (lOf a').1 := by
        simp only [hlOf, cocycle_coe, hsum]
        abel
      have hlremL : lOf (a + a') = cocycle q hq.1 hL s hs f g + lOf a + lOf a' :=
        Subtype.ext hlrem
      show s (sigmaBar φ (π (a + a'))) + (t (π (a + a'))).1 + (φ (lOf (a + a'))).1 =
        (s (sigmaBar φ (π a)) + (t (π a)).1 + (φ (lOf a)).1) +
          (s (sigmaBar φ (π a')) + (t (π a')).1 + (φ (lOf a')).1)
      rw [hsum, hlremL, sigmaBar_add φ f g]
      simp only [map_add, AddSubgroup.coe_add]
      exact q5lagr_rearrange (s (sigmaBar φ f)) (s (sigmaBar φ g))
        (s (sigmaBar φ f + sigmaBar φ g))
        (cocycle q hq.1 hL s hs f g).1
        (cocycle q hq.1 hL s hs (sigmaBar φ f) (sigmaBar φ g)).1
        (t f).1 (t g).1 (t (f + g)).1
        (φ (cocycle q hq.1 hL s hs f g)).1
        (φ (lOf a)).1 (φ (lOf a')).1 hsc hc
    let ψadd : A →+ A :=
      { toFun := ψf
        map_zero' := hψzero
        map_add' := hψadd }
    -- injectivity
    have hπψ : ∀ a : A, π (ψadd a) = sigmaBar φ (π a) := by
      intro a
      have hm : (t (π a)).1 + (φ (lOf a)).1 ∈ L :=
        L.add_mem (t (π a)).2 (φ (lOf a)).2
      have hsplit : ψadd a = s (sigmaBar φ (π a)) + ((t (π a)).1 + (φ (lOf a)).1) := by
        show ψf a = _
        simp only [ψf]
        abel
      rw [hsplit, map_add, hπ, (hker _).mpr hm, add_zero]
    have hψinj : Function.Injective ψadd := by
      intro a a' haa'
      have hfeq : π a = π a' := by
        apply sigmaBar_injective φ
        rw [← hπψ a, ← hπψ a', haa']
      have hmem : a - a' ∈ L := by
        rw [← hker, map_sub, hfeq, sub_self]
      have h0 : ψadd (a - a') = 0 := by
        have hsub : ψadd (a - a') = ψadd a - ψadd a' := map_sub ψadd a a'
        rw [hsub, haa']; abel
      have hLmem : ψadd (a - a') = (φ ⟨a - a', hmem⟩).1 := hψL ⟨a - a', hmem⟩
      rw [hLmem] at h0
      have : (φ ⟨a - a', hmem⟩ : L) = 0 := Subtype.ext h0
      have hz : (⟨a - a', hmem⟩ : L) = 0 := φ.injective (by simpa using this)
      exact sub_eq_zero.mp (congrArg Subtype.val hz)
    have hψbij : Function.Bijective ψadd :=
      (Fintype.bijective_iff_injective_and_card ψadd).mpr ⟨hψinj, rfl⟩
    let ψ : A ≃+ A := AddEquiv.ofBijective ψadd hψbij
    refine ⟨ψ, ?_, ?_⟩
    · intro a
      change q (ψadd a) = - q a
      have hm : (t (π a)).1 + (φ (lOf a)).1 ∈ L :=
        L.add_mem (t (π a)).2 (φ (lOf a)).2
      -- q(ψadd a) via splitting
      have hleft : q (ψadd a) =
          Qval q s (sigmaBar φ (π a)) +
            (sigmaBar φ (π a)) ((t (π a)) + φ (lOf a)) := by
        show q (s (sigmaBar φ (π a)) + (t (π a)).1 + (φ (lOf a)).1) = _
        rw [show s (sigmaBar φ (π a)) + (t (π a)).1 + (φ (lOf a)).1 =
            s (sigmaBar φ (π a)) + ((t (π a)).1 + (φ (lOf a)).1) by abel]
        rw [hq.1.quad_add]
        have hq0 : q ((t (π a)).1 + (φ (lOf a)).1) = 0 := hL.1 _ hm
        have hpol : polar q (s (sigmaBar φ (π a))) ((t (π a)).1 + (φ (lOf a)).1) =
            (sigmaBar φ (π a)) ((t (π a)) + φ (lOf a)) := by
          have := DFunLike.congr_fun (hs (sigmaBar φ (π a))) ((t (π a)) + φ (lOf a))
          simpa using this
        rw [hq0, hpol, add_zero]
        rfl
      have hright : q a = Qval q s (π a) + (π a) (lOf a) := by
        have h := hdecomp a
        conv_lhs => rw [← h]
        rw [hq.1.quad_add]
        have hq0 : q (lOf a).1 = 0 := hL.1 _ (lOf a).2
        have hpol : polar q (s (π a)) (lOf a).1 = (π a) (lOf a) := by
          have := DFunLike.congr_fun (hs (π a)) (lOf a)
          simpa using this
        rw [hq0, hpol, add_zero]
        rfl
      have hev : (sigmaBar φ (π a)) (φ (lOf a)) = - (π a) (lOf a) :=
        sigmaBar_eval_phi φ (π a) (lOf a)
      rw [hleft, hright, map_add, hev, ← add_assoc, ht2 (π a)]
      abel
    · intro l
      exact hψL l

end Criterion

/-! ## The cyclic odd clause of `thm:q5lagr` -/

section CyclicOdd

/-- Equality in `QZ` of rationals with a common denominator. -/
lemma QZ.coe_eq_iff' (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

lemma QZ.coe_div_eq_iff' {a b : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (((a : ℝ) / n : ℝ) : QZ) = (((b : ℝ) / n : ℝ) : QZ) ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [QZ.coe_eq_iff']
  constructor
  · rintro ⟨k, hk⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hR : (a : ℝ) - (b : ℝ) = (k : ℝ) * (n : ℝ) := by
      field_simp [hnR] at hk
      linarith
    have hZ : a - b = k * (n : ℤ) := by exact_mod_cast hR
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-k, by linarith⟩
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

/-- The cyclic odd form `q(x) = u x²/m²` on `ℤ/m²`. -/
noncomputable def cycForm (m : ℕ) (u : ℤ) (x : ZMod (m ^ 2)) : QZ :=
  ((((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ))

lemma zmod_val_cast_eq {N : ℕ} [NeZero N] (x : ZMod N) : (((x.val : ℤ) : ZMod N)) = x := by
  have := ZMod.natCast_zmod_val x
  simpa using this

lemma zmod_val_add_cast {N : ℕ} [NeZero N] (x y : ZMod N) :
    (((x + y).val : ℤ) : ZMod N) = ((x.val : ℤ) : ZMod N) + ((y.val : ℤ) : ZMod N) := by
  rw [zmod_val_cast_eq, zmod_val_cast_eq, zmod_val_cast_eq, add_comm]

lemma cyc_num_add {N : ℕ} [NeZero N] (u : ℤ) (x y : ZMod N) :
    ((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ZMod N) =
      ((u * (x.val : ℤ) ^ 2 : ℤ) : ZMod N) + ((u * (y.val : ℤ) ^ 2 : ℤ) : ZMod N) +
        ((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod N) := by
  have hc := zmod_val_add_cast x y
  calc ((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ZMod N)
      = (u : ZMod N) * ((((x + y).val : ℤ) : ZMod N)) ^ 2 := by push_cast; ring
    _ = (u : ZMod N) * (((x.val : ℤ) : ZMod N) + ((y.val : ℤ) : ZMod N)) ^ 2 := by rw [hc]
    _ = ((u * (x.val : ℤ) ^ 2 : ℤ) : ZMod N) + ((u * (y.val : ℤ) ^ 2 : ℤ) : ZMod N) +
        ((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod N) := by push_cast; ring

/-- The polar form of the cyclic odd form is `2 u x y / m²`. -/
lemma polar_cycForm {m : ℕ} (hm0 : 0 < m) (u : ℤ) (x y : ZMod (m ^ 2)) :
    polar (cycForm m u) x y =
      (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
  have hn : (m ^ 2 : ℕ) ≠ 0 := by positivity
  haveI : NeZero (m ^ 2) := ⟨hn⟩
  have hnum := cyc_num_add (N := m ^ 2) u x y
  have hnum' : ((u * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2 : ℤ) :
      ZMod (m ^ 2)) = ((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod (m ^ 2)) := by
    have h := hnum
    push_cast at h ⊢
    rw [h]; ring
  have hA : polar (cycForm m u) x y =
      (((u * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) /
        ((m ^ 2 : ℕ) : ℝ) : QZ) := by
    have hN : (((m ^ 2 : ℕ)) : ℝ) ≠ 0 := by exact_mod_cast hn
    have hR : ((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ) / (((m ^ 2 : ℕ)) : ℝ) -
        ((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / (((m ^ 2 : ℕ)) : ℝ) -
        ((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / (((m ^ 2 : ℕ)) : ℝ) =
        (((u * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) /
          (((m ^ 2 : ℕ)) : ℝ)) := by
      push_cast
      field_simp
    have hlift := congrArg (fun r : ℝ => (r : QZ)) hR
    simpa [polar, cycForm, AddCircle.coe_sub] using hlift
  rw [hA]
  exact (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mpr hnum'

/-- For `m` odd and `u` coprime to `m`, the cyclic odd form is a finite metric group. -/
theorem isFiniteMetricGroup_cycForm {m : ℕ} (hm : Odd m) (u : ℤ)
    (hu : IsCoprime u (m : ℤ)) :
    IsFiniteMetricGroup (cycForm m u) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by
    intro h; subst h; simp [Odd] at hm)
  have hn : (m ^ 2 : ℕ) ≠ 0 := by positivity
  haveI : NeZero (m ^ 2) := ⟨hn⟩
  have h2m : IsCoprime (2 : ℤ) (m : ℤ) := by
    obtain ⟨k, hk⟩ := hm
    refine ⟨-(k : ℤ), 1, ?_⟩
    omega
  have hu2m : IsCoprime (2 * u) ((m : ℤ) ^ 2) := by
    simpa using (IsCoprime.mul_left h2m hu).pow_right (n := 2)
  constructor
  · constructor
    · simp [cycForm, ZMod.val_zero]
    · -- map_neg
      intro x
      have hneg : (((-x).val : ℤ) : ZMod (m ^ 2)) = -((x.val : ℤ) : ZMod (m ^ 2)) := by
        rw [zmod_val_cast_eq, zmod_val_cast_eq]
      have hsq : ((((-x).val : ℤ) : ZMod (m ^ 2)) ^ 2) =
          (((x.val : ℤ) : ZMod (m ^ 2)) ^ 2) := by
        have hs := congrArg (fun z : ZMod (m ^ 2) => z ^ 2) hneg
        simpa using hs
      have hnum : (((u * ((-x).val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2))) =
          ((u * (x.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) := by
        calc ((u * ((-x).val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2))
            = (u : ZMod (m ^ 2)) * ((((-x).val : ℤ) : ZMod (m ^ 2)) ^ 2) := by push_cast; ring
          _ = (u : ZMod (m ^ 2)) * (((x.val : ℤ) : ZMod (m ^ 2)) ^ 2) := by rw [hsq]
          _ = ((u * (x.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) := by push_cast; ring
      have := (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mpr hnum
      simpa [cycForm] using this
    · -- polar_add_left
      intro x y z
      rw [polar_cycForm hm0, polar_cycForm hm0, polar_cycForm hm0]
      have hcong : (((2 * u * ((x + y).val : ℤ) * (z.val : ℤ) : ℤ) : ZMod (m ^ 2))) =
          (((2 * u * (x.val : ℤ) * (z.val : ℤ) + 2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) :
            ZMod (m ^ 2))) := by
        have hc := zmod_val_add_cast (N := m ^ 2) x y
        calc ((2 * u * ((x + y).val : ℤ) * (z.val : ℤ) : ℤ) : ZMod (m ^ 2))
            = (2 : ZMod (m ^ 2)) * u * (((x + y).val : ℤ) : ZMod (m ^ 2)) *
                ((z.val : ℤ) : ZMod (m ^ 2)) := by push_cast; ring
          _ = (2 : ZMod (m ^ 2)) * u * (((x.val : ℤ) : ZMod (m ^ 2)) +
                ((y.val : ℤ) : ZMod (m ^ 2))) * ((z.val : ℤ) : ZMod (m ^ 2)) := by rw [hc]
          _ = _ := by push_cast; ring
      have hsum : (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) +
            (((2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
          (((2 * u * (x.val : ℤ) * (z.val : ℤ) + 2 * u * (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) /
            ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        rw [← AddCircle.coe_add]
        congr 1
        push_cast
        ring
      rw [hsum]
      exact (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mpr hcong
    · -- polar_add_right
      intro x y z
      rw [polar_cycForm hm0, polar_cycForm hm0, polar_cycForm hm0]
      have hcong : (((2 * u * (x.val : ℤ) * ((y + z).val : ℤ) : ℤ) : ZMod (m ^ 2))) =
          (((2 * u * (x.val : ℤ) * (y.val : ℤ) + 2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) :
            ZMod (m ^ 2))) := by
        have hc := zmod_val_add_cast (N := m ^ 2) y z
        calc ((2 * u * (x.val : ℤ) * ((y + z).val : ℤ) : ℤ) : ZMod (m ^ 2))
            = (2 : ZMod (m ^ 2)) * u * ((x.val : ℤ) : ZMod (m ^ 2)) *
                (((y + z).val : ℤ) : ZMod (m ^ 2)) := by push_cast; ring
          _ = (2 : ZMod (m ^ 2)) * u * ((x.val : ℤ) : ZMod (m ^ 2)) *
                (((y.val : ℤ) : ZMod (m ^ 2)) + ((z.val : ℤ) : ZMod (m ^ 2))) := by rw [hc]
          _ = _ := by push_cast; ring
      have hsum : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) +
            (((2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
          (((2 * u * (x.val : ℤ) * (y.val : ℤ) + 2 * u * (x.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) /
            ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        rw [← AddCircle.coe_add]
        congr 1
        push_cast
        ring
      rw [hsum]
      exact (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mpr hcong
  · -- non-degeneracy
    intro x hx
    by_cases hm1 : m = 1
    · subst hm1
      have hx0 : x.val = 0 := by
        have := x.val_lt
        omega
      exact (ZMod.val_eq_zero x).mp hx0
    · have h1val : (1 : ZMod (m ^ 2)).val = 1 := by
        apply ZMod.val_one''
        intro h
        have hdm : m ∣ 1 := ⟨m, by simpa [sq] using h.symm⟩
        exact hm1 (Nat.dvd_one.mp hdm)
      have hx1 := hx (1 : ZMod (m ^ 2))
      rw [polar_cycForm hm0] at hx1
      simp only [h1val, Nat.cast_one, mul_one] at hx1
      have hzero : (((2 * u * (x.val : ℤ) : ℤ) : ZMod (m ^ 2))) = 0 := by
        have hx1' : (((2 * u * (x.val : ℤ) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
            (((0 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
          simpa using hx1
        simpa using (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mp hx1'
      have hdvd0 : (m : ℤ) ^ 2 ∣ 2 * u * (x.val : ℤ) := by
        have h0 : (((2 * u * (x.val : ℤ) : ℤ) : ZMod (m ^ 2)) = ((0 : ℤ) : ZMod (m ^ 2))) := by
          simpa using hzero
        rw [ZMod.intCast_eq_intCast_iff] at h0
        rw [Int.modEq_iff_dvd] at h0
        rw [zero_sub, dvd_neg] at h0
        simpa using h0
      have hdvd : (m : ℤ) ^ 2 ∣ (x.val : ℤ) := by
        obtain ⟨a, b, hab⟩ := hu2m
        have hxeq : (x.val : ℤ) = a * (2 * u * (x.val : ℤ)) + b * (m : ℤ) ^ 2 * (x.val : ℤ) := by
          calc (x.val : ℤ) = (a * (2 * u) + b * (m : ℤ) ^ 2) * (x.val : ℤ) := by
                rw [hab]; ring
            _ = a * (2 * u * (x.val : ℤ)) + b * (m : ℤ) ^ 2 * (x.val : ℤ) := by ring
        rw [hxeq]
        exact dvd_add (dvd_mul_of_dvd_right hdvd0 a) ⟨b * (x.val : ℤ), by ring⟩
      have hval0 : x.val = 0 := by
        obtain ⟨t, ht⟩ := hdvd
        have hlt : (x.val : ℤ) < ((m ^ 2 : ℕ) : ℤ) := by exact_mod_cast x.val_lt
        have hnonneg : (0 : ℤ) ≤ (x.val : ℤ) := by positivity
        have hm2pos : (0 : ℤ) < ((m ^ 2 : ℕ) : ℤ) := by
          have : 0 < m ^ 2 := by positivity
          exact_mod_cast this
        have ht0 : t = 0 := by
          have htge : 0 ≤ t := by
            by_contra hneg
            have hneg' : t ≤ -1 := by omega
            have hmulneg : ((m ^ 2 : ℕ) : ℤ) * t ≤ ((m ^ 2 : ℕ) : ℤ) * (-1) :=
              mul_le_mul_of_nonneg_left hneg' (le_of_lt hm2pos)
            nlinarith
          by_contra htne
          have ht1 : 1 ≤ t := by omega
          have hmul : ((m ^ 2 : ℕ) : ℤ) * 1 ≤ ((m ^ 2 : ℕ) : ℤ) * t :=
            mul_le_mul_of_nonneg_left ht1 (le_of_lt hm2pos)
          rw [mul_one] at hmul
          have hge : ((m ^ 2 : ℕ) : ℤ) ≤ (x.val : ℤ) := by
            calc ((m ^ 2 : ℕ) : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) * t := hmul
              _ = (x.val : ℤ) := ht.symm
          linarith
        rw [ht0, mul_zero] at ht
        exact_mod_cast ht
      exact (ZMod.val_eq_zero x).mp hval0


lemma zmod_val_mul_cast {N : ℕ} [NeZero N] (x y : ZMod N) :
    (((x * y).val : ℤ) : ZMod N) = ((x.val : ℤ) : ZMod N) * ((y.val : ℤ) : ZMod N) := by
  rw [zmod_val_cast_eq, zmod_val_cast_eq, zmod_val_cast_eq]

/-- `q(k x) = u k² x² / m²` for the cyclic odd form. -/
lemma cycForm_mul {m : ℕ} (hm0 : 0 < m) (u : ℤ) (k x : ZMod (m ^ 2)) :
    cycForm m u (k * x) =
      (((u * (k.val : ℤ) ^ 2 * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
  have hn : (m ^ 2 : ℕ) ≠ 0 := by positivity
  haveI : NeZero (m ^ 2) := ⟨hn⟩
  have hv := zmod_val_mul_cast (N := m ^ 2) k x
  have hcong : ((u * ((k * x).val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) =
      ((u * (k.val : ℤ) ^ 2 * (x.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) := by
    calc ((u * ((k * x).val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2))
        = (u : ZMod (m ^ 2)) * ((((k * x).val : ℤ) : ZMod (m ^ 2))) ^ 2 := by push_cast; ring
      _ = (u : ZMod (m ^ 2)) * ((((k.val : ℤ) : ZMod (m ^ 2)) *
            ((x.val : ℤ) : ZMod (m ^ 2)))) ^ 2 := by rw [hv]
      _ = ((u * (k.val : ℤ) ^ 2 * (x.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) := by push_cast; ring
  exact (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mpr hcong

/-- Every additive automorphism of `ℤ/N` is multiplication by its value at `1`. -/
lemma addEquiv_zmod_apply {N : ℕ} [NeZero N] (ψ : ZMod N ≃+ ZMod N) (x : ZMod N) :
    ψ x = x * ψ 1 := by
  have hx : x = x.val • (1 : ZMod N) := by
    rw [nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_zmod_val x).symm
  calc ψ x = ψ (x.val • (1 : ZMod N)) := by rw [← hx]
    _ = x.val • ψ 1 := map_nsmul ψ x.val 1
    _ = ((x.val : ℕ) : ZMod N) * ψ 1 := by rw [nsmul_eq_mul]
    _ = x * ψ 1 := by rw [ZMod.natCast_zmod_val]

/-- `m • x = m • y` in `ℤ/m²` implies `m ∣ x.val - y.val`. -/
lemma dvd_of_zmod_mul_eq {m : ℕ} (hm0 : 0 < m) {x y : ZMod (m ^ 2)}
    (h : (m : ZMod (m ^ 2)) * x = (m : ZMod (m ^ 2)) * y) :
    (m : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
  haveI : NeZero (m ^ 2) := ⟨by positivity⟩
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hm0)
  have hcast : (((m : ℤ) * (x.val : ℤ) : ℤ) : ZMod (m ^ 2)) =
      (((m : ℤ) * (y.val : ℤ) : ℤ) : ZMod (m ^ 2)) := by
    rw [Int.cast_mul, Int.cast_mul, zmod_val_cast_eq x, zmod_val_cast_eq y]
    push_cast
    exact h
  rw [ZMod.intCast_eq_intCast_iff] at hcast
  rw [Int.modEq_iff_dvd] at hcast
  have hfac : (m : ℤ) * (m : ℤ) ∣ (m : ℤ) * ((y.val : ℤ) - (x.val : ℤ)) := by
    have hc := hcast
    push_cast at hc
    rw [pow_two] at hc
    simpa [mul_sub] using hc
  have hmul : (m : ℤ) ∣ (y.val : ℤ) - (x.val : ℤ) := (mul_dvd_mul_iff_left hmZ).mp hfac
  have := dvd_neg.mpr hmul
  simpa [sub_eq_add_neg, neg_sub] using this

/-- Anti-isometries of the cyclic odd form are exactly multiplications by `k` with
`k² = -1` in `ℤ/m²`. -/
lemma isAntiIsometry_iff_sq_neg_one {m : ℕ} (hm : Odd m) (hm0 : 0 < m) (u : ℤ)
    (hu : IsCoprime u (m : ℤ)) (ψ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2)) :
    IsAntiIsometry (cycForm m u) ψ ↔ (ψ 1) ^ 2 = -1 := by
  have hn : (m ^ 2 : ℕ) ≠ 0 := by positivity
  haveI : NeZero (m ^ 2) := ⟨hn⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hsub : Subsingleton (ZMod (1 ^ 2)) := by
      constructor
      intro x y
      have hx : x.val = 0 := by have := x.val_lt; omega
      have hy : y.val = 0 := by have := y.val_lt; omega
      exact (ZMod.val_eq_zero x).mp hx ▸ (ZMod.val_eq_zero y).mp hy ▸ rfl
    have hzero : ∀ x : ZMod (1 ^ 2), cycForm 1 u x = 0 := by
      intro x
      have hx : x.val = 0 := by have := x.val_lt; omega
      simp [cycForm, hx]
    constructor
    · intro _
      exact hsub.elim _ _
    · intro _
      intro x
      rw [hzero, hzero, neg_zero]
  · have h1val : (1 : ZMod (m ^ 2)).val = 1 := by
      apply ZMod.val_one''
      intro h
      have hdm : m ∣ 1 := ⟨m, by simpa [sq] using h.symm⟩
      exact hm1 (Nat.dvd_one.mp hdm)
    have hu2 : IsCoprime u ((m : ℤ) ^ 2) := by
      simpa using hu.pow_right (n := 2)
    constructor
    · intro hψ
      set k : ZMod (m ^ 2) := ψ 1 with hk
      have h1 : cycForm m u k = - cycForm m u (1 : ZMod (m ^ 2)) := by
        rw [hk]; exact hψ 1
      have hq1 : cycForm m u (1 : ZMod (m ^ 2)) =
          (((u : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        simp [cycForm, h1val]
      have hkform : cycForm m u k =
          (((u * (k.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := rfl
      have h1' : (((u * (k.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
          - (((u : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        rw [← hkform, h1, hq1]
      have hneg : (((u * (k.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
          (((-(u) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        rw [h1', ← AddCircle.coe_neg]
        congr 1
        push_cast
        ring
      have hmod := (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mp hneg
      have hdvd : (m : ℤ) ^ 2 ∣ u * ((k.val : ℤ) ^ 2 + 1) := by
        have h0 : (((u * (k.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) =
            (((-(u) : ℤ) : ZMod (m ^ 2)))) := hmod
        rw [ZMod.intCast_eq_intCast_iff] at h0
        rw [Int.modEq_iff_dvd] at h0
        have hfac : (m : ℤ) ^ 2 ∣ ((-u) - u * (k.val : ℤ) ^ 2) := by
          simpa using h0
        have : (-u) - u * (k.val : ℤ) ^ 2 = -(u * ((k.val : ℤ) ^ 2 + 1)) := by ring
        rw [this] at hfac
        exact dvd_neg.mp hfac
      have hdvd' : (m : ℤ) ^ 2 ∣ ((k.val : ℤ) ^ 2 + 1) := by
        obtain ⟨a, b, hab⟩ := hu2
        have hx : (k.val : ℤ) ^ 2 + 1 =
            a * (u * ((k.val : ℤ) ^ 2 + 1)) + b * (m : ℤ) ^ 2 * ((k.val : ℤ) ^ 2 + 1) := by
          calc (k.val : ℤ) ^ 2 + 1 =
                (a * u + b * (m : ℤ) ^ 2) * ((k.val : ℤ) ^ 2 + 1) := by
                rw [hab]; ring
            _ = a * (u * ((k.val : ℤ) ^ 2 + 1)) +
                  b * (m : ℤ) ^ 2 * ((k.val : ℤ) ^ 2 + 1) := by ring
        rw [hx]
        exact dvd_add (dvd_mul_of_dvd_right hdvd a) ⟨b * ((k.val : ℤ) ^ 2 + 1), by ring⟩
      have hkZ : (((k.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) = ((-1 : ℤ) : ZMod (m ^ 2)) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        push_cast
        rw [show (-1 : ℤ) - (k.val : ℤ) ^ 2 = -((k.val : ℤ) ^ 2 + 1) by ring]
        exact dvd_neg.mpr hdvd'
      calc k ^ 2 = (((k.val : ℤ) : ZMod (m ^ 2))) ^ 2 := by
            conv_lhs => rw [← zmod_val_cast_eq k]
        _ = (((k.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) := by push_cast; ring
        _ = -1 := by simpa using hkZ
    · intro hk
      intro x
      set k : ZMod (m ^ 2) := ψ 1 with hkdef
      have hψx : ψ x = x * k := addEquiv_zmod_apply ψ x
      rw [hψx, mul_comm x k, cycForm_mul hm0 u k x]
      -- show QZ(u k² x² /m²) = - QZ(u x²/m²)
      have hkZ : (((k.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) = ((-1 : ℤ) : ZMod (m ^ 2)) := by
        have h1 : (((k.val : ℤ) : ZMod (m ^ 2))) ^ 2 = ((k.val : ℤ) ^ 2 : ℤ) := by push_cast; ring
        rw [← h1]
        rw [zmod_val_cast_eq k]
        simpa using hk
      have hnum : ((u * (k.val : ℤ) ^ 2 * (x.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) =
          ((-(u * (x.val : ℤ) ^ 2) : ℤ) : ZMod (m ^ 2)) := by
        have hxcast : ((x.val : ℤ) : ZMod (m ^ 2)) = x := zmod_val_cast_eq x
        calc ((u * (k.val : ℤ) ^ 2 * (x.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2))
            = ((u : ℤ) : ZMod (m ^ 2)) * (((k.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) *
                (((x.val : ℤ) : ZMod (m ^ 2)) ^ 2) := by push_cast; ring
          _ = ((u : ℤ) : ZMod (m ^ 2)) * ((-1 : ℤ) : ZMod (m ^ 2)) *
                (((x.val : ℤ) : ZMod (m ^ 2)) ^ 2) := by rw [hkZ]
          _ = ((-(u * (x.val : ℤ) ^ 2) : ℤ) : ZMod (m ^ 2)) := by push_cast; ring
      have hQ := (QZ.coe_div_eq_iff' (n := m ^ 2) hn).mpr hnum
      rw [hQ]
      -- cycForm x = QZ(u x²/m²), and -QZ(u x²/m²) = QZ(-u x²/m²)
      have hcx : cycForm m u x = (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := rfl
      rw [hcx]
      have hneg : (((-(u * (x.val : ℤ) ^ 2) : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) =
          - (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((m ^ 2 : ℕ) : ℝ) : QZ) := by
        rw [← AddCircle.coe_neg]
        congr 1
        push_cast
        ring
      rw [hneg]

/-- Hensel lifting for the congruence `a² ≡ -1 (mod m)` with `m` odd. -/
lemma exists_lift_sq_neg_one {m : ℕ} (hm : Odd m) {a : ℤ}
    (ha : IsCoprime a (m : ℤ)) (hdiv : (m : ℤ) ∣ a ^ 2 + 1) :
    ∃ k : ℤ, (m : ℤ) ∣ k - a ∧ (m : ℤ) ^ 2 ∣ k ^ 2 + 1 := by
  obtain ⟨B, hB⟩ := hdiv
  have h2 : IsCoprime (2 : ℤ) (m : ℤ) := by
    obtain ⟨c, hc⟩ := hm
    refine ⟨-(c : ℤ), 1, ?_⟩
    omega
  have h2a : IsCoprime (2 * a) (m : ℤ) := IsCoprime.mul_left h2 ha
  obtain ⟨x, y, hxy⟩ := h2a
  refine ⟨a + (m : ℤ) * (-B * x), ⟨-B * x, by ring⟩, ⟨y * B + (-B * x) ^ 2, ?_⟩⟩
  have hxy' : (2 * a) * x = 1 - y * (m : ℤ) := by linarith [hxy]
  have hEq1 : (a + (m : ℤ) * (-B * x)) ^ 2 + 1 =
      (a ^ 2 + 1) + (m : ℤ) * (2 * a * (-B * x) + (m : ℤ) * (-B * x) ^ 2) := by ring
  calc (a + (m : ℤ) * (-B * x)) ^ 2 + 1
      = (a ^ 2 + 1) + (m : ℤ) * (2 * a * (-B * x) + (m : ℤ) * (-B * x) ^ 2) := hEq1
    _ = (m : ℤ) * B + (m : ℤ) * (2 * a * (-B * x) + (m : ℤ) * (-B * x) ^ 2) := by rw [hB]
    _ = (m : ℤ) * (B + 2 * a * (-B * x) + (m : ℤ) * (-B * x) ^ 2) := by ring
    _ = (m : ℤ) * (B * (1 - (2 * a) * x) + (m : ℤ) * (-B * x) ^ 2) := by ring
    _ = (m : ℤ) * (B * (y * (m : ℤ)) + (m : ℤ) * (-B * x) ^ 2) := by rw [hxy']; ring
    _ = (m : ℤ) ^ 2 * (y * B + (-B * x) ^ 2) := by ring

/-- Extension of the automorphism multiplication by `a` of `L = m ℤ/m²` to an
anti-isometry of `ℤ/m²` is equivalent to `m ∣ k - a` for the multiplier `k` of the
anti-isometry. -/
lemma extends_iff_dvd {m : ℕ} (hm0 : 0 < m) (a : ℤ) (k : ZMod (m ^ 2)) :
    (∀ l : ZMod (m ^ 2), l ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) → l * k = a • l) ↔
      (m : ℤ) ∣ (k.val : ℤ) - a := by
  haveI : NeZero (m ^ 2) := ⟨by positivity⟩
  constructor
  · intro h
    have hmL : (m : ZMod (m ^ 2)) ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) := by
      rw [AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by simp⟩
    have hkm : (m : ZMod (m ^ 2)) * k = (m : ZMod (m ^ 2)) * (a : ZMod (m ^ 2)) := by
      rw [h (m : ZMod (m ^ 2)) hmL, zsmul_eq_mul]
      ring
    have h1 : (m : ℤ) ∣ (k.val : ℤ) - ((a : ZMod (m ^ 2)).val : ℤ) :=
      dvd_of_zmod_mul_eq hm0 hkm
    have h2 : (m : ℤ) ∣ ((a : ZMod (m ^ 2)).val : ℤ) - a := by
      have hcast : ((((a : ZMod (m ^ 2)).val : ℤ) : ZMod (m ^ 2))) = ((a : ℤ) : ZMod (m ^ 2)) := by
        rw [zmod_val_cast_eq]
      rw [ZMod.intCast_eq_intCast_iff] at hcast
      rw [Int.modEq_iff_dvd] at hcast
      -- hcast : (m²:ℤ) ∣ a - (a:ZMod).val
      have hdvd : (m : ℤ) ∣ (m : ℤ) ^ 2 := ⟨(m : ℤ), by ring⟩
      have h3 : (m : ℤ) ∣ a - ((a : ZMod (m ^ 2)).val : ℤ) :=
        dvd_trans hdvd (by push_cast at hcast; exact hcast)
      have := dvd_neg.mpr h3
      simpa [neg_sub] using this
    have hsum := dvd_add h1 h2
    have heq : ((k.val : ℤ) - ((a : ZMod (m ^ 2)).val : ℤ)) +
        (((a : ZMod (m ^ 2)).val : ℤ) - a) = (k.val : ℤ) - a := by ring
    rwa [heq] at hsum
  · intro hdiv l hl
    rw [AddSubgroup.mem_zmultiples_iff] at hl
    obtain ⟨j, rfl⟩ := hl
    have hmk : (m : ZMod (m ^ 2)) * k = (m : ZMod (m ^ 2)) * (a : ZMod (m ^ 2)) := by
      have hcast : (((m : ℤ) * (k.val : ℤ) : ℤ) : ZMod (m ^ 2)) =
          (((m : ℤ) * a : ℤ) : ZMod (m ^ 2)) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        obtain ⟨c, hc⟩ := hdiv
        refine ⟨-c, ?_⟩
        have hc' : (k.val : ℤ) - a = (m : ℤ) * c := hc
        rw [show (m : ℤ) * a - (m : ℤ) * (k.val : ℤ) =
            -((m : ℤ) * ((k.val : ℤ) - a)) by ring, hc']
        push_cast
        ring
      rw [Int.cast_mul, Int.cast_mul] at hcast
      rw [zmod_val_cast_eq k] at hcast
      have hmcast : ((m : ℤ) : ZMod (m ^ 2)) = (m : ZMod (m ^ 2)) := by push_cast; ring
      rwa [hmcast] at hcast
    rw [zsmul_eq_mul, zsmul_eq_mul]
    calc ((j : ZMod (m ^ 2)) * (m : ZMod (m ^ 2))) * k
        = (j : ZMod (m ^ 2)) * ((m : ZMod (m ^ 2)) * k) := by ring
      _ = (j : ZMod (m ^ 2)) * ((m : ZMod (m ^ 2)) * (a : ZMod (m ^ 2))) := by rw [hmk]
      _ = (a : ZMod (m ^ 2)) * ((j : ZMod (m ^ 2)) * (m : ZMod (m ^ 2))) := by ring

/-- **Theorem `thm:q5lagr` (Lagrangians), cyclic odd clause.**  For `m` odd, `u` coprime
to `m`, and `a` coprime to `m`, the automorphism `x ↦ a x` of `L = m ℤ/m²` extends to
an anti-isometry of `(ℤ/m², u x²/m²)` iff `a² ≡ -1 (mod m)`. -/
theorem q5lagr_cyclic_odd {m : ℕ} (hm : Odd m) (hm0 : 0 < m) (u : ℤ)
    (hu : IsCoprime u (m : ℤ)) (a : ℤ) (ha : IsCoprime a (m : ℤ)) :
    (∃ ψ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cycForm m u) ψ ∧
          ∀ l : ZMod (m ^ 2), l ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) →
            ψ l = a • l) ↔
      (m : ℤ) ∣ a ^ 2 + 1 := by
  haveI : NeZero (m ^ 2) := ⟨by positivity⟩
  constructor
  · rintro ⟨ψ, hψ, hext⟩
    set k : ZMod (m ^ 2) := ψ 1 with hk
    have hksq : k ^ 2 = -1 :=
      (isAntiIsometry_iff_sq_neg_one hm hm0 u hu ψ).mp hψ
    have hdiv : (m : ℤ) ∣ (k.val : ℤ) - a := by
      apply (extends_iff_dvd hm0 a k).mp
      intro l hl
      rw [← addEquiv_zmod_apply ψ l]
      exact hext l hl
    have hkval : (m : ℤ) ^ 2 ∣ (k.val : ℤ) ^ 2 + 1 := by
      have hkZ : (((k.val : ℤ) ^ 2 : ℤ) : ZMod (m ^ 2)) = ((-1 : ℤ) : ZMod (m ^ 2)) := by
        have h1 : (((k.val : ℤ) : ZMod (m ^ 2))) ^ 2 = ((k.val : ℤ) ^ 2 : ℤ) := by push_cast; ring
        rw [← h1, zmod_val_cast_eq k]
        simpa using hksq
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hkZ
      push_cast at hkZ
      rw [show (-1 : ℤ) - (k.val : ℤ) ^ 2 = -((k.val : ℤ) ^ 2 + 1) by ring] at hkZ
      exact dvd_neg.mp hkZ
    have hm2 : (m : ℤ) ∣ (k.val : ℤ) ^ 2 + 1 :=
      dvd_trans ⟨(m : ℤ), by ring⟩ hkval
    have hm1 : (m : ℤ) ∣ (k.val : ℤ) ^ 2 - a ^ 2 := by
      have : (k.val : ℤ) ^ 2 - a ^ 2 = ((k.val : ℤ) - a) * ((k.val : ℤ) + a) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hdiv _
    have hsub := dvd_sub hm2 hm1
    have heq : ((k.val : ℤ) ^ 2 + 1) - ((k.val : ℤ) ^ 2 - a ^ 2) = a ^ 2 + 1 := by ring
    rwa [heq] at hsub
  · intro hdiv
    obtain ⟨k, hka, hk2⟩ := exists_lift_sq_neg_one hm ha hdiv
    let κ : ZMod (m ^ 2) := (k : ZMod (m ^ 2))
    have hκsq : κ ^ 2 = -1 := by
      have h0 : ((k ^ 2 + 1 : ℤ) : ZMod (m ^ 2)) = 0 := by
        have h0' : ((k ^ 2 + 1 : ℤ) : ZMod (m ^ 2)) = ((0 : ℤ) : ZMod (m ^ 2)) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          push_cast
          rw [zero_sub]
          exact dvd_neg.mpr hk2
        simpa using h0'
      have h0' : κ ^ 2 + 1 = 0 := by simpa [κ] using h0
      exact eq_neg_of_add_eq_zero_left h0'
    have hκsq' : κ * κ = -1 := by simpa [sq] using hκsq
    let ψ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2) :=
      { toFun := fun x => x * κ
        invFun := fun x => x * (-κ)
        left_inv := fun x => by
          change (x * κ) * (-κ) = x
          rw [mul_assoc, mul_neg, hκsq']; ring
        right_inv := fun x => by
          change (x * (-κ)) * κ = x
          rw [mul_assoc, neg_mul, hκsq']; ring
        map_add' := fun x y => by ring }
    refine ⟨ψ, ?_, ?_⟩
    · apply (isAntiIsometry_iff_sq_neg_one hm hm0 u hu ψ).mpr
      show (ψ 1) ^ 2 = -1
      change (1 * κ) ^ 2 = -1
      rw [one_mul, hκsq]
    · apply (extends_iff_dvd hm0 a κ).mpr
      -- κ.val ≡ k mod m², hence mod m
      have hκval : (m : ℤ) ∣ (κ.val : ℤ) - k := by
        have hcast : (((κ.val : ℤ) : ZMod (m ^ 2))) = ((k : ℤ) : ZMod (m ^ 2)) := by
          simp [κ]
        rw [ZMod.intCast_eq_intCast_iff] at hcast
        rw [Int.modEq_iff_dvd] at hcast
        have hdvd : (m : ℤ) ∣ (m : ℤ) ^ 2 := ⟨(m : ℤ), by ring⟩
        have h3 : (m : ℤ) ∣ k - (κ.val : ℤ) :=
          dvd_trans hdvd (by push_cast at hcast; exact hcast)
        have := dvd_neg.mpr h3
        simpa [neg_sub] using this
      have hsum := dvd_add hκval hka
      have heq : ((κ.val : ℤ) - k) + (k - a) = (κ.val : ℤ) - a := by ring
      rwa [heq] at hsum

/-- **Theorem `thm:q5lagr` (Lagrangians), identity clause**: the identity of
`L = m ℤ/m²` extends to an anti-isometry of `(ℤ/m², u x²/m²)` iff `m = 1`. -/
theorem q5lagr_cyclic_odd_identity {m : ℕ} (hm : Odd m) (hm0 : 0 < m) (u : ℤ)
    (hu : IsCoprime u (m : ℤ)) :
    (∃ ψ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cycForm m u) ψ ∧
          ∀ l : ZMod (m ^ 2), l ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) →
            ψ l = l) ↔
      m = 1 := by
  have h1 : IsCoprime (1 : ℤ) (m : ℤ) := ⟨1, 0, by ring⟩
  have h := q5lagr_cyclic_odd hm hm0 u hu 1 h1
  have hL : (∃ ψ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cycForm m u) ψ ∧
          ∀ l : ZMod (m ^ 2), l ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) →
            ψ l = (1 : ℤ) • l) ↔
      ∃ ψ : ZMod (m ^ 2) ≃+ ZMod (m ^ 2),
        IsAntiIsometry (cycForm m u) ψ ∧
          ∀ l : ZMod (m ^ 2), l ∈ AddSubgroup.zmultiples (m : ZMod (m ^ 2)) →
            ψ l = l := by
    simp
  rw [hL] at h
  rw [h]
  constructor
  · intro hdvd
    have hdvdN : m ∣ 2 := by
      have h2 : (m : ℤ) ∣ (2 : ℤ) := by simpa using hdvd
      exact Int.natCast_dvd_natCast.mp h2
    exact (Nat.Coprime.eq_one_of_dvd (Nat.coprime_two_right.mpr hm) hdvdN)
  · intro hm1
    subst hm1
    simp
end CyclicOdd

/-! ## Axiom check -/

#print axioms PaperA.q5lagr_criterion
#print axioms PaperA.q5lagr_cyclic_odd
#print axioms PaperA.q5lagr_cyclic_odd_identity
#print axioms PaperA.isFiniteMetricGroup_cycForm
#print axioms PaperA.isAntiIsometry_iff_sq_neg_one
#print axioms PaperA.extends_iff_dvd
#print axioms PaperA.exists_lift_sq_neg_one
#print axioms PaperA.cocycle
#print axioms PaperA.sigmaBar
#print axioms PaperA.polarRestrict_eq_zero_iff

end PaperA
