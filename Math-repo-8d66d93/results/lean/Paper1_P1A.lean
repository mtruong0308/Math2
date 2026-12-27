import Mathlib

open CategoryTheory MonoidalCategory BraidedCategory

set_option linter.unusedSectionVars false

namespace Paper1Reversal

universe u v

section MonoidalOnly

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

@[reducible] def tensorList : List C → C
  | [] => 𝟙_ C
  | X :: xs => X ⊗ tensorList xs

lemma tensorList_nil : tensorList ([] : List C) = 𝟙_ C := rfl
lemma tensorList_cons (X : C) (xs : List C) :
    tensorList (X :: xs) = X ⊗ tensorList xs := rfl

/-- Swap positions `i` and `i+1`; empty and singleton lists are fixed for every index. -/
@[reducible] def swapAt : List C → ℕ → List C
  | [], _ => []
  | [X], _ => [X]
  | X :: Y :: xs, 0 => Y :: X :: xs
  | X :: Y :: xs, i + 1 => X :: swapAt (Y :: xs) i

@[simp] lemma swapAt_nil (i : ℕ) : swapAt ([] : List C) i = [] := rfl
@[simp] lemma swapAt_single (X : C) (i : ℕ) : swapAt [X] i = [X] := rfl
@[simp] lemma swapAt_zero (X Y : C) (xs : List C) :
    swapAt (X :: Y :: xs) 0 = Y :: X :: xs := rfl
@[simp] lemma swapAt_succ (X Y : C) (xs : List C) (i : ℕ) :
    swapAt (X :: Y :: xs) (i + 1) = X :: swapAt (Y :: xs) i := rfl

lemma swapAt_length : ∀ (L : List C) (i : ℕ), (swapAt L i).length = L.length
  | [], i => by simp
  | [X], i => by simp
  | X :: Y :: xs, 0 => by simp
  | X :: Y :: xs, i + 1 => by
      rw [swapAt_succ, List.length_cons, List.length_cons]
      exact congrArg Nat.succ (swapAt_length (Y :: xs) i)

lemma swapAt_perm : ∀ (L : List C) (i : ℕ), List.Perm (swapAt L i) L
  | [], i => by simp
  | [X], i => by simp
  | X :: Y :: xs, 0 => by
      rw [swapAt_zero]
      exact List.Perm.swap X Y xs
  | X :: Y :: xs, i + 1 => by
      rw [swapAt_succ]
      exact List.Perm.cons X (swapAt_perm (Y :: xs) i)

lemma swapAt_swapAt : ∀ (L : List C) (i : ℕ), swapAt (swapAt L i) i = L
  | [], i => by simp
  | [X], i => by simp
  | X :: Y :: xs, 0 => by simp
  | X :: Y :: xs, k + 1 => by
      cases k with
      | zero =>
          cases xs with
          | nil => simp
          | cons Z zs => simp
      | succ k =>
          cases xs with
          | nil => simp
          | cons Z zs =>
              rw [swapAt_succ]
              change X :: swapAt (Y :: swapAt (Z :: zs) k) (k + 1) = X :: Y :: Z :: zs
              rw [← swapAt_succ Y Z zs k]
              rw [swapAt_swapAt (Y :: Z :: zs) (k + 1)]

end MonoidalOnly

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

def swapAtMor : (L : List C) → (i : ℕ) → tensorList L ⟶ tensorList (swapAt L i)
  | [], _ => 𝟙 (tensorList ([] : List C))
  | [X], _ => 𝟙 (tensorList [X])
  | X :: Y :: xs, 0 =>
      (α_ X Y (tensorList xs)).inv ≫
        ((β_ X Y).hom ▷ tensorList xs) ≫
          (α_ Y X (tensorList xs)).hom
  | X :: Y :: xs, i + 1 => X ◁ swapAtMor (Y :: xs) i

def swapAtMorBack : (L : List C) → (i : ℕ) → tensorList L ⟶ tensorList (swapAt L i)
  | [], _ => 𝟙 (tensorList ([] : List C))
  | [X], _ => 𝟙 (tensorList [X])
  | X :: Y :: xs, 0 =>
      (α_ X Y (tensorList xs)).inv ≫
        ((β_ Y X).inv ▷ tensorList xs) ≫
          (α_ Y X (tensorList xs)).hom
  | X :: Y :: xs, i + 1 => X ◁ swapAtMorBack (Y :: xs) i

@[simp] lemma swapAtMor_nil (i : ℕ) :
    swapAtMor (C := C) [] i = 𝟙 (tensorList ([] : List C)) := rfl
@[simp] lemma swapAtMor_single (X : C) (i : ℕ) :
    swapAtMor (C := C) [X] i = 𝟙 (tensorList [X]) := rfl
@[simp] lemma swapAtMor_zero (X Y : C) (xs : List C) :
    swapAtMor (C := C) (X :: Y :: xs) 0 =
      (α_ X Y (tensorList xs)).inv ≫
        ((β_ X Y).hom ▷ tensorList xs) ≫
          (α_ Y X (tensorList xs)).hom := rfl
@[simp] lemma swapAtMor_succ (X Y : C) (xs : List C) (i : ℕ) :
    swapAtMor (C := C) (X :: Y :: xs) (i + 1) =
      X ◁ swapAtMor (Y :: xs) i := rfl

@[simp] lemma swapAtMorBack_nil (i : ℕ) :
    swapAtMorBack (C := C) [] i = 𝟙 (tensorList ([] : List C)) := rfl
@[simp] lemma swapAtMorBack_single (X : C) (i : ℕ) :
    swapAtMorBack (C := C) [X] i = 𝟙 (tensorList [X]) := rfl
@[simp] lemma swapAtMorBack_zero (X Y : C) (xs : List C) :
    swapAtMorBack (C := C) (X :: Y :: xs) 0 =
      (α_ X Y (tensorList xs)).inv ≫
        ((β_ Y X).inv ▷ tensorList xs) ≫
          (α_ Y X (tensorList xs)).hom := rfl
@[simp] lemma swapAtMorBack_succ (X Y : C) (xs : List C) (i : ℕ) :
    swapAtMorBack (C := C) (X :: Y :: xs) (i + 1) =
      X ◁ swapAtMorBack (Y :: xs) i := rfl

lemma eqToHom_whiskerLeft (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by
  cases h
  simp

/-- Base case of the forward/inverse cancellation at index `0`. -/
lemma swapAtMor_comp_back_zero (X Y : C) (xs : List C) :
    swapAtMor (X :: Y :: xs) 0 ≫ swapAtMorBack (Y :: X :: xs) 0 =
      eqToHom (congrArg tensorList
        (show X :: Y :: xs = X :: Y :: xs from rfl)) := by
  simp only [swapAtMor_zero, swapAtMorBack_zero]
  rw [eqToHom_refl]
  simp [Category.assoc]

lemma swapAtMor_comp_back_aux : ∀ (L : List C) (i : ℕ),
    swapAtMor L i ≫ swapAtMorBack (swapAt L i) i =
      eqToHom (congrArg tensorList (swapAt_swapAt L i).symm)
  | [], i => by
      have h : swapAt_swapAt ([] : List C) i = rfl := rfl
      simp
  | [X], i => by simp
  | X :: Y :: xs, 0 => by
      change swapAtMor (X :: Y :: xs) 0 ≫ swapAtMorBack (Y :: X :: xs) 0 =
        eqToHom (congrArg tensorList (swapAt_swapAt (X :: Y :: xs) 0).symm)
      have h : (swapAt_swapAt (X :: Y :: xs) 0).symm = rfl := rfl
      rw [h]
      simpa using swapAtMor_comp_back_zero X Y xs
  | X :: Y :: xs, k + 1 => by
      cases k with
      | zero =>
          cases xs with
          | nil =>
              change swapAtMor [X, Y] 1 ≫ swapAtMorBack (swapAt [X, Y] 1) 1 = _
              simp
          | cons Z zs =>
              change swapAtMor (X :: Y :: Z :: zs) 1 ≫
                swapAtMorBack (swapAt (X :: Y :: Z :: zs) 1) 1 = _
              simp
      | succ k =>
          cases xs with
          | nil =>
              change swapAtMor [X, Y] (k + 2) ≫
                swapAtMorBack (swapAt [X, Y] (k + 2)) (k + 2) = _
              simp
          | cons Z zs =>
              change swapAtMor (X :: Y :: Z :: zs) (k + 2) ≫
                swapAtMorBack (swapAt (X :: Y :: Z :: zs) (k + 2)) (k + 2) = _
              simp only [swapAtMor_succ]
              change (X ◁ swapAtMor (Y :: Z :: zs) (k + 1)) ≫
                swapAtMorBack (X :: swapAt (Y :: Z :: zs) (k + 1)) (k + 2) = _
              rw [swapAtMorBack_succ]
              rw [← whiskerLeft_comp]
              have h := swapAtMor_comp_back_aux (Y :: Z :: zs) (k + 1)
              rw [h]
              rw [eqToHom_whiskerLeft]

/-- Reverse braiding at a single adjacent swap equals the backward morphism. -/
lemma swapAtMor_reverse : ∀ (L : List C) (i : ℕ),
    @swapAtMor C _ _ (reverseBraiding C) L i = swapAtMorBack (C := C) L i
  | [], i => rfl
  | [X], i => rfl
  | X :: Y :: xs, 0 => by
      simp only [swapAtMor, swapAtMorBack, reverseBraiding]
      rfl
  | X :: Y :: xs, i + 1 => by
      change X ◁ @swapAtMor C _ _ (reverseBraiding C) (Y :: xs) i =
        X ◁ swapAtMorBack (C := C) (Y :: xs) i
      rw [swapAtMor_reverse (Y :: xs) i]

/-- Applying the reverse braiding twice gives the forward morphism. -/
lemma swapAtMorBack_reverse : ∀ (L : List C) (i : ℕ),
    @swapAtMorBack C _ _ (reverseBraiding C) L i = swapAtMor (C := C) L i
  | [], i => rfl
  | [X], i => rfl
  | X :: Y :: xs, 0 => by
      simp only [swapAtMor, swapAtMorBack, reverseBraiding]
      rfl
  | X :: Y :: xs, i + 1 => by
      change X ◁ @swapAtMorBack C _ _ (reverseBraiding C) (Y :: xs) i =
        X ◁ swapAtMor (C := C) (Y :: xs) i
      rw [swapAtMorBack_reverse (Y :: xs) i]

lemma swapAtMorBack_comp_aux : ∀ (L : List C) (i : ℕ),
    swapAtMorBack L i ≫ swapAtMor (swapAt L i) i =
      eqToHom (congrArg tensorList (swapAt_swapAt L i).symm)
  | [], i => by simp
  | [X], i => by simp
  | X :: Y :: xs, 0 => by
      change swapAtMorBack (X :: Y :: xs) 0 ≫
        swapAtMor (Y :: X :: xs) 0 =
          eqToHom (congrArg tensorList (swapAt_swapAt (X :: Y :: xs) 0).symm)
      have h : (swapAt_swapAt (X :: Y :: xs) 0).symm = rfl := rfl
      rw [h]
      change ((α_ X Y (tensorList xs)).inv ≫
          ((β_ Y X).inv ▷ tensorList xs) ≫
            (α_ Y X (tensorList xs)).hom) ≫
        ((α_ Y X (tensorList xs)).inv ≫
          ((β_ Y X).hom ▷ tensorList xs) ≫
            (α_ X Y (tensorList xs)).hom) = 𝟙 _
      simp [Category.assoc]
  | X :: Y :: xs, k + 1 => by
      cases k with
      | zero =>
          cases xs with
          | nil =>
              change swapAtMorBack [X, Y] 1 ≫
                swapAtMor (swapAt [X, Y] 1) 1 = _
              simp
          | cons Z zs =>
              change swapAtMorBack (X :: Y :: Z :: zs) 1 ≫
                swapAtMor (swapAt (X :: Y :: Z :: zs) 1) 1 = _
              simp
      | succ k =>
          cases xs with
          | nil =>
              change swapAtMorBack [X, Y] (k + 2) ≫
                swapAtMor (swapAt [X, Y] (k + 2)) (k + 2) = _
              simp
          | cons Z zs =>
              change swapAtMorBack (X :: Y :: Z :: zs) (k + 2) ≫
                swapAtMor (swapAt (X :: Y :: Z :: zs) (k + 2)) (k + 2) = _
              simp only [swapAtMorBack_succ]
              change (X ◁ swapAtMorBack (Y :: Z :: zs) (k + 1)) ≫
                swapAtMor (X :: swapAt (Y :: Z :: zs) (k + 1)) (k + 2) = _
              rw [swapAtMor_succ]
              rw [← whiskerLeft_comp]
              have h := swapAtMorBack_comp_aux (Y :: Z :: zs) (k + 1)
              rw [h]
              rw [eqToHom_whiskerLeft]


section Words

/-- A signed generator: `pos = true` is `s_i`, `pos = false` is `s_i⁻¹`. -/
structure Letter where
  idx : ℕ
  pos : Bool := true
  deriving DecidableEq, Repr

/-- A braid word (free word in the signed generators). -/
abbrev Word := List Letter

/-- The sign-flip involution `ι` of the braid generators. -/
def Letter.flip (g : Letter) : Letter := ⟨g.idx, !g.pos⟩
def iota (w : Word) : Word := w.map Letter.flip

@[simp] lemma iota_length (w : Word) : (iota w).length = w.length := by
  simp [iota]

@[simp] lemma iota_nil : iota ([] : Word) = [] := rfl
@[simp] lemma iota_cons (g : Letter) (w : Word) :
    iota (g :: w) = g.flip :: iota w := rfl
@[simp] lemma Letter.flip_flip (g : Letter) : g.flip.flip = g := by
  cases g; simp [Letter.flip]
@[simp] lemma iota_iota (w : Word) : iota (iota w) = w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
      simp only [iota_cons, Letter.flip_flip, ih]

/-- Object reached after applying a single letter. -/
@[reducible] def actLetter (L : List C) (g : Letter) : List C := swapAt L g.idx

/-- Object reached after applying a word (left-to-right composition). -/
@[reducible] def actWord (L : List C) : Word → List C
  | [] => L
  | g :: w => actWord (actLetter L g) w

@[simp] lemma actLetter_flip (L : List C) (g : Letter) :
    actLetter L g.flip = actLetter L g := rfl
@[simp] lemma actWord_nil (L : List C) : actWord L [] = L := rfl
@[simp] lemma actWord_cons (L : List C) (g : Letter) (w : Word) :
    actWord L (g :: w) = actWord (actLetter L g) w := rfl
@[simp] lemma actWord_iota (L : List C) (w : Word) :
    actWord L (iota w) = actWord L w := by
  induction w generalizing L with
  | nil => rfl
  | cons g w ih =>
      rw [iota_cons, actWord_cons, actWord_cons, actLetter_flip]
      exact ih (actLetter L g)

lemma actLetter_length (L : List C) (g : Letter) :
    (actLetter L g).length = L.length := swapAt_length L g.idx

lemma actWord_length (L : List C) (w : Word) :
    (actWord L w).length = L.length := by
  induction w generalizing L with
  | nil => rfl
  | cons g w ih =>
      rw [actWord_cons, ih, actLetter_length]

lemma actLetter_perm (L : List C) (g : Letter) :
    List.Perm (actLetter L g) L := swapAt_perm L g.idx

lemma actWord_perm (L : List C) (w : Word) :
    List.Perm (actWord L w) L := by
  induction w generalizing L with
  | nil => exact List.Perm.refl _
  | cons g w ih =>
      rw [actWord_cons]
      exact (ih (actLetter L g)).trans (actLetter_perm L g)

/-- Morphism associated with one signed letter: forward braiding for `s`, backward
braiding (the inverse groupoid morphism) for `s⁻¹`. -/
noncomputable def letterMor (L : List C) (g : Letter) :
    tensorList L ⟶ tensorList (actLetter L g) :=
  if g.pos then swapAtMor L g.idx else swapAtMorBack L g.idx

/-- The groupoid action of a braid word on the iterated tensor product. -/
noncomputable def braidMor (L : List C) : (w : Word) →
    tensorList L ⟶ tensorList (actWord L w)
  | [] => 𝟙 (tensorList L)
  | g :: w => letterMor L g ≫ braidMor (actLetter L g) w

@[simp] lemma braidMor_nil (L : List C) :
    braidMor L [] = 𝟙 (tensorList L) := rfl
@[simp] lemma braidMor_cons (L : List C) (g : Letter) (w : Word) :
    braidMor L (g :: w) = letterMor L g ≫ braidMor (actLetter L g) w := rfl

/-- The braid action in the category with reversed braiding. -/
noncomputable def braidMorRev (L : List C) (w : Word) :
    tensorList L ⟶ tensorList (actWord L w) :=
  @braidMor C _ _ (reverseBraiding C) L w

lemma letterMor_reverse (L : List C) (g : Letter) :
    @letterMor C _ _ (reverseBraiding C) L g = letterMor L g.flip := by
  cases g with
  | mk idx pos =>
    cases pos with
    | false =>
        change @swapAtMorBack C _ _ (reverseBraiding C) L idx = swapAtMor L idx
        exact swapAtMorBack_reverse L idx
    | true =>
        change @swapAtMor C _ _ (reverseBraiding C) L idx = swapAtMorBack L idx
        exact swapAtMor_reverse L idx

/-- Gauge-free reversal invariance at the level of every braid word:
the action of `w` in the category with reversed braiding is heterogeneously
equal (the targets are `actWord L w` and `actWord L (ι w)`, which agree by
`actWord_iota`) to the action of `ι(w)` in the original category. -/
theorem braidMor_reverse_eq (L : List C) (w : Word) :
    braidMorRev L w ≍ braidMor L (iota w) := by
  induction w generalizing L with
  | nil => exact HEq.rfl
  | cons g w ih =>
      have h1 : @letterMor C _ _ (reverseBraiding C) L g ≍ letterMor L g.flip :=
        heq_of_eq (letterMor_reverse L g)
      have h2 : braidMorRev (actLetter L g) w ≍
          braidMor (actLetter L g.flip) (iota w) := ih (actLetter L g)
      have e3 : tensorList (actWord L (g :: w)) =
          tensorList (actWord L (g.flip :: iota w)) :=
        congrArg tensorList (actWord_iota (actLetter L g) w).symm
      exact heq_comp rfl rfl e3 h1 h2

/-- States in the canonical braid groupoid on orderings of a fixed tuple. -/
abbrev State (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] :=
  Σ L : List C, (𝟙_ C ⟶ tensorList L)

/-- The braid orbit of a state in `C`. -/
def orbit (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) : Set (State C) :=
  {x | ∃ w : Word, x = ⟨actWord L0 w, ψ ≫ braidMor L0 w⟩}

/-- The braid orbit of a state in the category with reversed braiding. -/
def orbitRev (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) : Set (State C) :=
  {x | ∃ w : Word, x = ⟨actWord L0 w, ψ ≫ braidMorRev L0 w⟩}

/-- The length-bounded braid orbit. -/
def orbitLe (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) (D : ℕ) : Set (State C) :=
  {x | ∃ w : Word, w.length ≤ D ∧ x = ⟨actWord L0 w, ψ ≫ braidMor L0 w⟩}

def orbitRevLe (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) (D : ℕ) : Set (State C) :=
  {x | ∃ w : Word, w.length ≤ D ∧ x = ⟨actWord L0 w, ψ ≫ braidMorRev L0 w⟩}

/-- State equality after replacing `actWord L0 w` by `actWord L0 (iota w)`. -/
lemma state_eq_iota (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) (w : Word) :
    (⟨actWord L0 w, ψ ≫ braidMorRev L0 w⟩ : State C) =
      ⟨actWord L0 (iota w), ψ ≫ braidMor L0 (iota w)⟩ := by
  apply Sigma.ext (actWord_iota L0 w).symm
  have e3 : tensorList (actWord L0 w) = tensorList (actWord L0 (iota w)) :=
    congrArg tensorList (actWord_iota L0 w).symm
  exact heq_comp rfl rfl e3 HEq.rfl (braidMor_reverse_eq L0 w)

theorem orbit_rev_eq (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) :
    orbitRev L0 ψ = orbit L0 ψ := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨iota w, ?_⟩
    exact state_eq_iota L0 ψ w
  · rintro ⟨w, rfl⟩
    refine ⟨iota w, ?_⟩
    have h := state_eq_iota L0 ψ (iota w)
    rw [iota_iota] at h
    exact h.symm

theorem orbitRevLe_eq (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) (D : ℕ) :
    orbitRevLe L0 ψ D = orbitLe L0 ψ D := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨iota w, ?_, ?_⟩
    · simpa [iota_length] using hw
    · exact state_eq_iota L0 ψ w
  · rintro ⟨w, hw, rfl⟩
    refine ⟨iota w, ?_, ?_⟩
    · simpa [iota_length] using hw
    · have h := state_eq_iota L0 ψ (iota w)
      rw [iota_iota] at h
      exact h.symm

/-- Any state function (in particular any Schmidt-spectrum function) has the same
set of values on the two orbits. -/
theorem orbit_spectrum_values_eq {α : Type*} (spec : State C → α)
    (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) :
    spec '' orbitRev L0 ψ = spec '' orbit L0 ψ := by
  rw [orbit_rev_eq]

theorem orbitLe_spectrum_values_eq {α : Type*} (spec : State C → α) (D : ℕ)
    (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) :
    spec '' orbitRevLe L0 ψ D = spec '' orbitLe L0 ψ D := by
  rw [orbitRevLe_eq]

end Words

end Braided

end Paper1Reversal

namespace Paper1Reversal

namespace Doubling

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-! ## The product braided category `C × C` with second factor `C^rev` -/

noncomputable instance prodBraided : BraidedCategory (C × C) where
  braiding X Y :=
    (β_ X.1 Y.1).prod (@BraidedCategory.braiding C _ _ (reverseBraiding C) X.2 Y.2)
  braiding_naturality_right X {Y Z} f := by
    apply Prod.hom_ext_iff.mpr
    constructor <;> simp [BraidedCategory.braiding_naturality_right]
  braiding_naturality_left {X Y} f Z := by
    apply Prod.hom_ext_iff.mpr
    constructor <;> simp [BraidedCategory.braiding_naturality_left]
  hexagon_forward X Y Z := by
    apply Prod.hom_ext_iff.mpr
    constructor <;> simp
  hexagon_reverse X Y Z := by
    apply Prod.hom_ext_iff.mpr
    constructor <;> simp

/-- Embedding `a ↦ (a, 1)` of objects into the doubled category. -/
def pairUnit (X : C) : C × C := (X, 𝟙_ C)

@[simp] lemma tensorList_prod (L : List (C × C)) :
    tensorList L = (tensorList (L.map Prod.fst), tensorList (L.map Prod.snd)) := by
  induction L with
  | nil => rfl
  | cons X xs ih =>
      rw [tensorList_cons, ih]
      rfl

@[simp] lemma tensorList_map_pairUnit_fst (L : List C) :
    (tensorList (C := C × C) (L.map pairUnit)).1 = tensorList L := by
  induction L with
  | nil => rfl
  | cons X xs ih =>
      simp only [List.map_cons]
      change X ⊗ (tensorList (C := C × C) (xs.map pairUnit)).1 = X ⊗ tensorList xs
      rw [ih]

@[simp] lemma tensorList_map_pairUnit_snd (L : List C) :
    (tensorList (C := C × C) (L.map pairUnit)).2 =
      tensorList (List.replicate L.length (𝟙_ C)) := by
  induction L with
  | nil => rfl
  | cons X xs ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      change 𝟙_ C ⊗ (tensorList (C := C × C) (xs.map pairUnit)).2 =
        𝟙_ C ⊗ tensorList (List.replicate xs.length (𝟙_ C))
      rw [ih]

@[simp] lemma swapAt_map_pairUnit (L : List C) (i : ℕ) :
    swapAt (C := C × C) (L.map pairUnit) i = (swapAt (C := C) L i).map pairUnit := by
  induction L generalizing i with
  | nil => rfl
  | cons X xs ih =>
      cases xs with
      | nil => rfl
      | cons Y ys =>
          cases i with
          | zero => rfl
          | succ i =>
              simp only [List.map_cons]
              rw [swapAt_succ (C := C × C)]
              congr 1
              exact ih i

@[simp] lemma actLetter_map_pairUnit (L : List C) (g : Letter) :
    actLetter (C := C × C) (L.map pairUnit) g = (actLetter (C := C) L g).map pairUnit := by
  change swapAt (C := C × C) (L.map pairUnit) g.idx = (swapAt (C := C) L g.idx).map pairUnit
  exact swapAt_map_pairUnit L g.idx

@[simp] lemma actWord_map_pairUnit (L : List C) (w : Word) :
    actWord (C := C × C) (L.map pairUnit) w = (actWord (C := C) L w).map pairUnit := by
  induction w generalizing L with
  | nil => rfl
  | cons g w ih =>
      change actWord (C := C × C) (actLetter (C := C × C) (L.map pairUnit) g) w =
        (actWord (C := C) (actLetter (C := C) L g) w).map pairUnit
      rw [actLetter_map_pairUnit]
      exact ih (actLetter (C := C) L g)

@[simp] lemma list_map_fst_map_pairUnit (L : List C) :
    (L.map pairUnit).map Prod.fst = L := by
  induction L with
  | nil => rfl
  | cons X xs ih => simp [pairUnit, ih]

@[simp] lemma list_map_snd_map_pairUnit (L : List C) :
    (L.map pairUnit).map Prod.snd = List.replicate L.length (𝟙_ C) := by
  induction L with
  | nil => rfl
  | cons X xs ih => simp [pairUnit, ih, List.replicate_succ]

/-! ## Componentwise descriptions of `swapAtMor` on a product -/

@[simp] lemma swapAt_map_fst (L : List (C × C)) (i : ℕ) :
    (swapAt L i).map Prod.fst = swapAt (C := C) (L.map Prod.fst) i := by
  induction L generalizing i with
  | nil => rfl
  | cons X xs ih =>
      cases xs with
      | nil => rfl
      | cons Y ys =>
          cases i with
          | zero => rfl
          | succ i =>
              simp only [List.map_cons]
              change X.1 :: List.map Prod.fst (swapAt (Y :: ys) i) =
                X.1 :: swapAt (Y.1 :: List.map Prod.fst ys) i
              congr 1
              exact ih i

@[simp] lemma swapAt_map_snd (L : List (C × C)) (i : ℕ) :
    (swapAt L i).map Prod.snd = swapAt (C := C) (L.map Prod.snd) i := by
  induction L generalizing i with
  | nil => rfl
  | cons X xs ih =>
      cases xs with
      | nil => rfl
      | cons Y ys =>
          cases i with
          | zero => rfl
          | succ i =>
              simp only [List.map_cons]
              change X.2 :: List.map Prod.snd (swapAt (Y :: ys) i) =
                X.2 :: swapAt (Y.2 :: List.map Prod.snd ys) i
              congr 1
              exact ih i

@[simp] lemma actLetter_map_fst (L : List (C × C)) (g : Letter) :
    actLetter (C := C) (L.map Prod.fst) g = (actLetter (C := C × C) L g).map Prod.fst := by
  change swapAt (C := C) (L.map Prod.fst) g.idx = (swapAt (C := C × C) L g.idx).map Prod.fst
  exact (swapAt_map_fst L g.idx).symm

@[simp] lemma actLetter_map_snd (L : List (C × C)) (g : Letter) :
    actLetter (C := C) (L.map Prod.snd) g = (actLetter (C := C × C) L g).map Prod.snd := by
  change swapAt (C := C) (L.map Prod.snd) g.idx = (swapAt (C := C × C) L g.idx).map Prod.snd
  exact (swapAt_map_snd L g.idx).symm

@[simp] lemma actWord_map_fst (L : List (C × C)) (w : Word) :
    actWord (C := C) (L.map Prod.fst) w = (actWord (C := C × C) L w).map Prod.fst := by
  induction w generalizing L with
  | nil => rfl
  | cons g w ih =>
      change actWord (C := C) (actLetter (C := C) (L.map Prod.fst) g) w =
        (actWord (C := C × C) (actLetter (C := C × C) L g) w).map Prod.fst
      rw [actLetter_map_fst]
      exact ih (actLetter (C := C × C) L g)

@[simp] lemma actWord_map_snd (L : List (C × C)) (w : Word) :
    actWord (C := C) (L.map Prod.snd) w = (actWord (C := C × C) L w).map Prod.snd := by
  induction w generalizing L with
  | nil => rfl
  | cons g w ih =>
      change actWord (C := C) (actLetter (C := C) (L.map Prod.snd) g) w =
        (actWord (C := C × C) (actLetter (C := C × C) L g) w).map Prod.snd
      rw [actLetter_map_snd]
      exact ih (actLetter (C := C × C) L g)

lemma tensorList_prod_fst_eq (L : List (C × C)) :
    (tensorList L).1 = tensorList (L.map Prod.fst) := by
  simpa using congrArg Prod.fst (tensorList_prod L)

lemma tensorList_prod_snd_eq (L : List (C × C)) :
    (tensorList L).2 = tensorList (L.map Prod.snd) := by
  simpa using congrArg Prod.snd (tensorList_prod L)

lemma tensorList_swapAt_prod_fst_eq (L : List (C × C)) (i : ℕ) :
    (tensorList (swapAt L i)).1 = tensorList (swapAt (L.map Prod.fst) i) := by
  rw [tensorList_prod_fst_eq, swapAt_map_fst]

lemma tensorList_swapAt_prod_snd_eq (L : List (C × C)) (i : ℕ) :
    (tensorList (swapAt L i)).2 = tensorList (swapAt (L.map Prod.snd) i) := by
  rw [tensorList_prod_snd_eq, swapAt_map_snd]

lemma tensorList_actWord_prod_fst_eq (L : List (C × C)) (w : Word) :
    (tensorList (actWord (C := C × C) L w)).1 =
      tensorList (actWord (C := C) (L.map Prod.fst) w) := by
  rw [tensorList_prod_fst_eq, actWord_map_fst]

lemma tensorList_actWord_prod_snd_eq (L : List (C × C)) (w : Word) :
    (tensorList (actWord (C := C × C) L w)).2 =
      tensorList (actWord (C := C) (L.map Prod.snd) w) := by
  rw [tensorList_prod_snd_eq, actWord_map_snd]

lemma heq_id_of_eq {X Y : C} (h : X = Y) : HEq (𝟙 X) (𝟙 Y) := by
  cases h; exact HEq.rfl

lemma heq_whiskerLeft (W : C) {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (hf : HEq f g) : HEq (W ◁ f) (W ◁ g) := by
  cases hX; cases hY
  rw [eq_of_heq hf]

lemma heq_braidZero_expr {A B : C} (h : A = B) (x y : C) :
    HEq ((α_ x y A).inv ≫ ((β_ x y).hom ▷ A) ≫ (α_ y x A).hom)
        ((α_ x y B).inv ≫ ((β_ x y).hom ▷ B) ≫ (α_ y x B).hom) := by
  cases h; exact HEq.rfl

lemma heq_braidBack_zero_expr {A B : C} (h : A = B) (x y : C) :
    HEq ((α_ x y A).inv ≫ ((β_ y x).inv ▷ A) ≫ (α_ y x A).hom)
        ((α_ x y B).inv ≫ ((β_ y x).inv ▷ B) ≫ (α_ y x B).hom) := by
  cases h; exact HEq.rfl

lemma swapAtMor_prod_fst_heq (L : List (C × C)) (i : ℕ) :
    HEq (swapAtMor (C := C × C) L i).1 (swapAtMor (C := C) (L.map Prod.fst) i) := by
  induction L generalizing i with
  | nil => exact HEq.rfl
  | cons X xs ih =>
      cases xs with
      | nil => exact HEq.rfl
      | cons Y ys =>
          cases i with
          | zero =>
              simp only [List.map_cons, swapAtMor_zero]
              exact heq_braidZero_expr (tensorList_prod_fst_eq ys) X.1 Y.1
          | succ i =>
              simp only [List.map_cons, swapAtMor_succ]
              exact heq_whiskerLeft X.1 (tensorList_prod_fst_eq (Y :: ys))
                (tensorList_swapAt_prod_fst_eq (Y :: ys) i) (ih i)

lemma swapAtMorBack_prod_fst_heq (L : List (C × C)) (i : ℕ) :
    HEq (swapAtMorBack (C := C × C) L i).1 (swapAtMorBack (C := C) (L.map Prod.fst) i) := by
  induction L generalizing i with
  | nil => exact HEq.rfl
  | cons X xs ih =>
      cases xs with
      | nil => exact HEq.rfl
      | cons Y ys =>
          cases i with
          | zero =>
              simp only [List.map_cons, swapAtMorBack_zero]
              exact heq_braidBack_zero_expr (tensorList_prod_fst_eq ys) X.1 Y.1
          | succ i =>
              simp only [List.map_cons, swapAtMorBack_succ]
              exact heq_whiskerLeft X.1 (tensorList_prod_fst_eq (Y :: ys))
                (tensorList_swapAt_prod_fst_eq (Y :: ys) i) (ih i)

lemma swapAtMor_prod_snd_heq (L : List (C × C)) (i : ℕ) :
    HEq (swapAtMor (C := C × C) L i).2 (swapAtMorBack (C := C) (L.map Prod.snd) i) := by
  induction L generalizing i with
  | nil => exact HEq.rfl
  | cons X xs ih =>
      cases xs with
      | nil => exact HEq.rfl
      | cons Y ys =>
          cases i with
          | zero =>
              simp only [List.map_cons, swapAtMor_zero]
              exact heq_braidBack_zero_expr (tensorList_prod_snd_eq ys) X.2 Y.2
          | succ i =>
              simp only [List.map_cons, swapAtMor_succ]
              exact heq_whiskerLeft X.2 (tensorList_prod_snd_eq (Y :: ys))
                (tensorList_swapAt_prod_snd_eq (Y :: ys) i) (ih i)

lemma swapAtMorBack_prod_snd_heq (L : List (C × C)) (i : ℕ) :
    HEq (swapAtMorBack (C := C × C) L i).2 (swapAtMor (C := C) (L.map Prod.snd) i) := by
  induction L generalizing i with
  | nil => exact HEq.rfl
  | cons X xs ih =>
      cases xs with
      | nil => exact HEq.rfl
      | cons Y ys =>
          cases i with
          | zero =>
              simp only [List.map_cons, swapAtMorBack_zero]
              exact heq_braidZero_expr (tensorList_prod_snd_eq ys) X.2 Y.2
          | succ i =>
              simp only [List.map_cons, swapAtMorBack_succ]
              exact heq_whiskerLeft X.2 (tensorList_prod_snd_eq (Y :: ys))
                (tensorList_swapAt_prod_snd_eq (Y :: ys) i) (ih i)

/-- `letterMor` in the reversed braiding. -/
noncomputable abbrev letterMorRev (L : List C) (g : Letter) :=
  @letterMor C _ _ (reverseBraiding C) L g

lemma letterMor_prod_fst_heq (L : List (C × C)) (g : Letter) :
    HEq (letterMor (C := C × C) L g).1 (letterMor (C := C) (L.map Prod.fst) g) := by
  cases g with
  | mk idx pos =>
    cases pos with
    | false =>
        simp only [letterMor, Bool.false_eq_true, if_false]
        exact swapAtMorBack_prod_fst_heq L idx
    | true =>
        simp only [letterMor, if_true]
        exact swapAtMor_prod_fst_heq L idx

lemma letterMor_prod_snd_heq (L : List (C × C)) (g : Letter) :
    HEq (letterMor (C := C × C) L g).2 (letterMorRev (L.map Prod.snd) g) := by
  cases g with
  | mk idx pos =>
    cases pos with
    | false =>
        simp only [letterMor, letterMorRev, Bool.false_eq_true, if_false]
        -- need: HEq swapAtMorBack(prod).2 swapAtMorBack(reverse)
        -- swapAtMorBack_prod_snd_heq gives swapAtMor (C) ; swapAtMorBack_reverse relates reverse to swapAtMor C
        have h := swapAtMorBack_prod_snd_heq L idx
        -- target is @swapAtMorBack C _ _ (reverseBraiding C)
        rw [swapAtMorBack_reverse]
        exact h
    | true =>
        simp only [letterMor, letterMorRev, if_true]
        have h := swapAtMor_prod_snd_heq L idx
        rw [swapAtMor_reverse]
        exact h

lemma braidMor_prod_fst_heq (L : List (C × C)) (w : Word) :
    HEq (braidMor (C := C × C) L w).1
        (braidMor (C := C) (L.map Prod.fst) w) := by
  induction w generalizing L with
  | nil => exact heq_id_of_eq (tensorList_prod_fst_eq L)
  | cons g w ih =>
      change HEq
        ((letterMor (C := C × C) L g).1 ≫
          (braidMor (C := C × C) (actLetter (C := C × C) L g) w).1)
        (letterMor (C := C) (L.map Prod.fst) g ≫
          braidMor (C := C) (actLetter (C := C) (L.map Prod.fst) g) w)
      have h1 := letterMor_prod_fst_heq L g
      have h2 : HEq (braidMor (C := C × C) (actLetter (C := C × C) L g) w).1
          (braidMor (C := C) (actLetter (C := C) (L.map Prod.fst) g) w) := by
        have h := ih (actLetter (C := C × C) L g)
        -- rewrite actLetter_map_fst on RHS
        rw [← actLetter_map_fst] at h
        exact h
      have hmid : (tensorList (actLetter (C := C × C) L g)).1 =
          tensorList (actLetter (C := C) (L.map Prod.fst) g) := by
        rw [tensorList_prod_fst_eq, ← actLetter_map_fst]
      exact heq_comp (tensorList_prod_fst_eq L) hmid
        (tensorList_actWord_prod_fst_eq L (g :: w)) h1 h2

lemma braidMor_prod_snd_heq (L : List (C × C)) (w : Word) :
    HEq (braidMor (C := C × C) L w).2 (braidMorRev (L.map Prod.snd) w) := by
  induction w generalizing L with
  | nil =>
      exact heq_id_of_eq (tensorList_prod_snd_eq L)
  | cons g w ih =>
      change HEq
        ((letterMor (C := C × C) L g).2 ≫
          (braidMor (C := C × C) (actLetter (C := C × C) L g) w).2)
        (@letterMor C _ _ (reverseBraiding C) (L.map Prod.snd) g ≫
          @braidMor C _ _ (reverseBraiding C)
            (actLetter (C := C) (L.map Prod.snd) g) w)
      have h1 := letterMor_prod_snd_heq L g
      have h2 : HEq (braidMor (C := C × C) (actLetter (C := C × C) L g) w).2
          (@braidMor C _ _ (reverseBraiding C)
            (actLetter (C := C) (L.map Prod.snd) g) w) := by
        have h := ih (actLetter (C := C × C) L g)
        have hact : actLetter (C := C) (L.map Prod.snd) g =
            (actLetter (C := C × C) L g).map Prod.snd := by
          change swapAt (C := C) (L.map Prod.snd) g.idx =
            (swapAt (C := C × C) L g.idx).map Prod.snd
          exact (swapAt_map_snd L g.idx).symm
        rw [hact]
        exact h
      have hmid : (tensorList (actLetter (C := C × C) L g)).2 =
          tensorList (actLetter (C := C) (L.map Prod.snd) g) := by
        rw [tensorList_prod_snd_eq, ← actLetter_map_snd]
      exact heq_comp (tensorList_prod_snd_eq L) hmid
        (tensorList_actWord_prod_snd_eq L (g :: w)) h1 h2

/-! ## The braid action on a tuple of units is trivial -/

lemma braiding_unit_unit_hom :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal]
  exact (ρ_ (𝟙_ C)).hom_inv_id

lemma braiding_unit_unit_inv :
    (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  have h := Iso.inv_hom_id (β_ (𝟙_ C) (𝟙_ C))
  rw [braiding_unit_unit_hom] at h
  simpa using h

lemma swapAt_replicate_unit (n i : ℕ) :
    swapAt (C := C) (List.replicate n (𝟙_ C)) i = List.replicate n (𝟙_ C) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => cases i <;> rfl
      | succ n =>
          cases i with
          | zero => rfl
          | succ i =>
              change 𝟙_ C :: swapAt (C := C) (List.replicate (n + 1) (𝟙_ C)) i =
                𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C)
              rw [ih i]
              rw [List.replicate_succ]

lemma swapAtMor_replicate_unit_heq (n i : ℕ) :
    HEq (swapAtMor (C := C) (List.replicate n (𝟙_ C)) i)
        (𝟙 (tensorList (List.replicate n (𝟙_ C)))) := by
  induction n generalizing i with
  | zero => simp [swapAtMor]
  | succ n ih =>
      cases n with
      | zero => simp [swapAtMor]
      | succ n =>
          cases i with
          | zero =>
              have hlist : List.replicate (n + 2) (𝟙_ C) =
                  𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C) := by
                simp [List.replicate_succ, Nat.add_comm]
              rw [hlist]
              simp only [swapAtMor_zero, braiding_unit_unit_hom]
              -- now identity on iterated tensor of units
              change HEq ((α_ (𝟙_ C) (𝟙_ C) (tensorList (List.replicate n (𝟙_ C)))).inv ≫
                  (𝟙 (𝟙_ C ⊗ 𝟙_ C) ▷ tensorList (List.replicate n (𝟙_ C))) ≫
                  (α_ (𝟙_ C) (𝟙_ C) (tensorList (List.replicate n (𝟙_ C)))).hom)
                (𝟙 (tensorList (𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C))))
              simp [Category.assoc]
          | succ i =>
              have hlist : List.replicate (n + 2) (𝟙_ C) =
                  𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C) := by
                simp [List.replicate_succ, Nat.add_comm]
              rw [hlist]
              simp only [swapAtMor_succ]
              have h := heq_whiskerLeft (C := C) (𝟙_ C) (by rfl)
                (congrArg tensorList (swapAt_replicate_unit (n + 1) i)) (ih i)
              refine h.trans ?_
              exact heq_of_eq (whiskerLeft_id (𝟙_ C) (tensorList (List.replicate (n + 1) (𝟙_ C))))

lemma swapAtMorBack_replicate_unit_heq (n i : ℕ) :
    HEq (swapAtMorBack (C := C) (List.replicate n (𝟙_ C)) i)
        (𝟙 (tensorList (List.replicate n (𝟙_ C)))) := by
  induction n generalizing i with
  | zero => simp [swapAtMorBack]
  | succ n ih =>
      cases n with
      | zero => simp [swapAtMorBack]
      | succ n =>
          cases i with
          | zero =>
              have hlist : List.replicate (n + 2) (𝟙_ C) =
                  𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C) := by
                simp [List.replicate_succ, Nat.add_comm]
              rw [hlist]
              simp only [swapAtMorBack_zero, braiding_unit_unit_inv]
              change HEq ((α_ (𝟙_ C) (𝟙_ C) (tensorList (List.replicate n (𝟙_ C)))).inv ≫
                  (𝟙 (𝟙_ C ⊗ 𝟙_ C) ▷ tensorList (List.replicate n (𝟙_ C))) ≫
                  (α_ (𝟙_ C) (𝟙_ C) (tensorList (List.replicate n (𝟙_ C)))).hom)
                (𝟙 (tensorList (𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C))))
              simp [Category.assoc]
          | succ i =>
              have hlist : List.replicate (n + 2) (𝟙_ C) =
                  𝟙_ C :: 𝟙_ C :: List.replicate n (𝟙_ C) := by
                simp [List.replicate_succ, Nat.add_comm]
              rw [hlist]
              simp only [swapAtMorBack_succ]
              have h := heq_whiskerLeft (C := C) (𝟙_ C) (by rfl)
                (congrArg tensorList (swapAt_replicate_unit (n + 1) i)) (ih i)
              refine h.trans ?_
              exact heq_of_eq (whiskerLeft_id (𝟙_ C) (tensorList (List.replicate (n + 1) (𝟙_ C))))

lemma letterMor_replicate_unit_heq (n : ℕ) (g : Letter) :
    HEq (letterMor (C := C) (List.replicate n (𝟙_ C)) g)
        (𝟙 (tensorList (List.replicate n (𝟙_ C)))) := by
  cases g with
  | mk idx pos =>
    cases pos with
    | false =>
        simp only [letterMor, Bool.false_eq_true, if_false]
        exact swapAtMorBack_replicate_unit_heq n idx
    | true =>
        simp only [letterMor, if_true]
        exact swapAtMor_replicate_unit_heq n idx

lemma actWord_replicate_unit (n : ℕ) (w : Word) :
    actWord (C := C) (List.replicate n (𝟙_ C)) w = List.replicate n (𝟙_ C) := by
  induction w generalizing n with
  | nil => rfl
  | cons g w ih =>
      change actWord (C := C) (actLetter (C := C) (List.replicate n (𝟙_ C)) g) w =
        List.replicate n (𝟙_ C)
      rw [show actLetter (C := C) (List.replicate n (𝟙_ C)) g =
          List.replicate n (𝟙_ C) from swapAt_replicate_unit n g.idx]
      exact ih n

lemma braidMor_replicate_unit_heq (n : ℕ) (w : Word) :
    HEq (braidMor (C := C) (List.replicate n (𝟙_ C)) w)
        (𝟙 (tensorList (List.replicate n (𝟙_ C)))) := by
  induction w generalizing n with
  | nil => simp [braidMor]
  | cons g w ih =>
      change HEq
        (letterMor (C := C) (List.replicate n (𝟙_ C)) g ≫
          braidMor (C := C) (actLetter (C := C) (List.replicate n (𝟙_ C)) g) w)
        (𝟙 (tensorList (List.replicate n (𝟙_ C))))
      have hact : actLetter (C := C) (List.replicate n (𝟙_ C)) g =
          List.replicate n (𝟙_ C) := swapAt_replicate_unit n g.idx
      have h1 := letterMor_replicate_unit_heq (C := C) n g
      have h2 : HEq (braidMor (C := C)
          (actLetter (C := C) (List.replicate n (𝟙_ C)) g) w)
          (𝟙 (tensorList (List.replicate n (𝟙_ C)))) := by
        rw [hact]; exact ih n
      have hcomp := heq_comp (C := C)
        (X := tensorList (List.replicate n (𝟙_ C)))
        (Y := tensorList (actLetter (C := C) (List.replicate n (𝟙_ C)) g))
        (Z := tensorList (actWord (C := C) (List.replicate n (𝟙_ C)) (g :: w)))
        (X' := tensorList (List.replicate n (𝟙_ C)))
        (Y' := tensorList (List.replicate n (𝟙_ C)))
        (Z' := tensorList (List.replicate n (𝟙_ C)))
        rfl (by rw [hact]) (by rw [actWord_replicate_unit]) h1 h2
      simpa using hcomp

end Doubling

end Paper1Reversal

namespace Paper1Reversal

namespace Doubling

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- **Theorem 2.3 (doubling no-go), braid-morphism form.**
In the product category `C × C` with braiding `(β^C, β^{C^rev})`, the braid
morphism attached to a word `w` and the tuple `((a_i, 1))_i` has first component
heterogeneously equal to the braid morphism of `C` on `a`, and second component
heterogeneously equal to the identity on the tensor power of units.  The
heterogeneous equalities are precisely the canonical identifications of the
source and target objects with those of `C` and `C^rev`. -/
theorem theorem23_doubling_components (L0 : List C) (w : Word) :
    HEq (braidMor (C := C × C) (L0.map pairUnit) w).1
        (braidMor (C := C) L0 w) ∧
      HEq (braidMor (C := C × C) (L0.map pairUnit) w).2
        (𝟙 (tensorList (List.replicate L0.length (𝟙_ C)))) := by
  constructor
  · have h := braidMor_prod_fst_heq (C := C) (L0.map pairUnit) w
    rw [list_map_fst_map_pairUnit] at h
    exact h
  · have h := braidMor_prod_snd_heq (C := C) (L0.map pairUnit) w
    rw [list_map_snd_map_pairUnit] at h
    have hrev := braidMor_reverse_eq (C := C) (List.replicate L0.length (𝟙_ C)) w
    have hunit := braidMor_replicate_unit_heq (C := C) L0.length (iota w)
    exact h.trans (hrev.trans hunit)

/-- The same statement at the level of the braiding isomorphism on a single
generator: `β_{(a,1),(b,1)} = (β^C_{a,b}, 𝟙)`. -/
lemma braiding_pairUnit (a b : C) :
    (BraidedCategory.braiding (C := C × C) (pairUnit a) (pairUnit b)).hom =
      ((BraidedCategory.braiding (C := C) a b).hom,
       𝟙 (𝟙_ C ⊗ 𝟙_ C)) := by
  apply Prod.hom_ext_iff.mpr
  constructor
  · rfl
  · change (@BraidedCategory.braiding C _ _ (reverseBraiding C) (𝟙_ C) (𝟙_ C)).hom =
      𝟙 (𝟙_ C ⊗ 𝟙_ C)
    change (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C)
    exact braiding_unit_unit_inv

end Doubling

end Paper1Reversal

/-! # Proposition 2.2 (fixed-word mixed-tuple detection in `D(S_3)`) -/

namespace Paper1P1A

namespace Prop22

open Matrix
open scoped Matrix

/-! ## The two `2 × 2` matrices over `ℚ` -/

/-- The matrix `M_ℂ` of `s_2` on `V_{(A,B,B,C)}` in `D(S_3)`. -/
def MC : Matrix (Fin 2) (Fin 2) ℚ := !![(-1/2 : ℚ), 1; (-3/4 : ℚ), (-1/2 : ℚ)]

/-- The matrix `M_{ℂ^{rev}}` of `s_2` in the reversed category. -/
def MCrev : Matrix (Fin 2) (Fin 2) ℚ := !![(-1/2 : ℚ), -1; (3/4 : ℚ), (-1/2 : ℚ)]

lemma MC_sq : MC * MC = MCrev := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MC, MCrev, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma MC_mul_MCrev : MC * MCrev = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MC, MCrev, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma MCrev_mul_MC : MCrev * MC = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MC, MCrev, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma MC_cube : MC ^ 3 = 1 := by
  rw [pow_succ, pow_two, MC_sq, MCrev_mul_MC]

lemma MCrev_eq_inv : MCrev = MC⁻¹ :=
  (Matrix.inv_eq_right_inv MC_mul_MCrev).symm

lemma MC_charpoly : MC.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two]
  have htr : MC.trace = -1 := by
    rw [Matrix.trace_fin_two]; simp [MC]
  have hdet : MC.det = 1 := by
    rw [Matrix.det_fin_two]; simp [MC]; norm_num
  rw [htr, hdet]
  have hc1 : Polynomial.C (-1 : ℚ) = -1 := by simp
  have hc2 : Polynomial.C (1 : ℚ) = 1 := by simp
  rw [hc1, hc2]
  ring

/-- Action of a `2 × 2` matrix on a column vector `(a,b)`. -/
def mulVec2 (M : Matrix (Fin 2) (Fin 2) ℚ) (a b : ℚ) : ℚ × ℚ :=
  (M 0 0 * a + M 0 1 * b, M 1 0 * a + M 1 1 * b)

lemma MC_mulVec_psi0 : mulVec2 MC 1 1 = (1/2, -5/4) := by
  simp [mulVec2, MC]; norm_num

lemma MCrev_mulVec_psi0 : mulVec2 MCrev 1 1 = (-3/2, 1/4) := by
  simp [mulVec2, MCrev]; norm_num

lemma MC_mulVec_v6 : mulVec2 MC 1 0 = (-1/2, -3/4) := by
  simp [mulVec2, MC]

lemma MC_mulVec_v7 : mulVec2 MC 0 1 = (1, -1/2) := by
  simp [mulVec2, MC]

lemma MCrev_mulVec_v6 : mulVec2 MCrev 1 0 = (-1/2, 3/4) := by
  simp [mulVec2, MCrev]

lemma MCrev_mulVec_v7 : mulVec2 MCrev 0 1 = (-1, -1/2) := by
  simp [mulVec2, MCrev]

/-! ## Gram matrix `diag(6,8)` and the quadratic form -/

/-- The Gram matrix `diag(6,8)` of the basis `(v_6, v_7)`. -/
def gram : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![6, 8]

/-- Squared norm `6|a|^2 + 8|b|^2` of `a v_6 + b v_7` for rational coefficients. -/
def normSq (a b : ℚ) : ℚ := 6 * a^2 + 8 * b^2

lemma gram_diag : gram = Matrix.diagonal ![6, 8] := rfl

lemma gram_quadratic (a b : ℚ) :
    (![a, b] : Fin 2 → ℚ) ⬝ᵥ (gram *ᵥ ![a, b]) = normSq a b := by
  simp [gram, normSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-! ## The `6 × 6` orthogonal projectors `P_6, P_7` in the diagonal model -/

def P6 : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.diagonal (fun i => if i.1 < 3 then 1 else 0)

def P7 : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.diagonal (fun i => if i.1 < 3 then 0 else 1)

lemma P6_sq : P6 * P6 = P6 := by
  rw [P6, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma P7_sq : P7 * P7 = P7 := by
  rw [P7, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma P6_mul_P7 : P6 * P7 = 0 := by
  rw [P6, P7, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 =>
      (if i.1 < 3 then (1:ℚ) else 0) * (if i.1 < 3 then 0 else 1)) = 0 from ?_]
  · simp
  · funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma P7_mul_P6 : P7 * P6 = 0 := by
  rw [P6, P7, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 =>
      (if i.1 < 3 then (0:ℚ) else 1) * (if i.1 < 3 then 1 else 0)) = 0 from ?_]
  · simp
  · funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma P6_add_P7 : P6 + P7 = 1 := by
  rw [P6, P7, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1; funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma P6_transpose : P6ᵀ = P6 := by rw [P6, Matrix.diagonal_transpose]
lemma P7_transpose : P7ᵀ = P7 := by rw [P7, Matrix.diagonal_transpose]

lemma trace_P6 : Matrix.trace P6 = 3 := by
  rw [P6, Matrix.trace_diagonal, Fin.sum_univ_six]
  norm_num

lemma trace_P7 : Matrix.trace P7 = 3 := by
  rw [P7, Matrix.trace_diagonal, Fin.sum_univ_six]
  norm_num

lemma rank_P6 : P6.rank = 3 := by
  rw [P6, Matrix.rank_diagonal]
  have he : {i : Fin 6 // (if i.1 < 3 then (1 : ℚ) else 0) ≠ 0} ≃ Fin 3 :=
    { toFun := fun i => ⟨i.1.1, by
        have hi := i.2
        by_contra h
        exact hi (by simp [h])⟩
      invFun := fun n => ⟨⟨n.1, by omega⟩, by simp [n.2]⟩
      left_inv := by intro i; ext; rfl
      right_inv := by intro n; ext; rfl }
  rw [Fintype.card_congr he, Fintype.card_fin]

lemma rank_P7 : P7.rank = 3 := by
  rw [P7, Matrix.rank_diagonal]
  have he : {i : Fin 6 // (if i.1 < 3 then (0 : ℚ) else 1) ≠ 0} ≃ Fin 3 :=
    { toFun := fun i => ⟨i.1.1 - 3, by
        have hi := i.2
        have hge : ¬ i.1.1 < 3 := by intro h; exact hi (by simp [h])
        omega⟩
      invFun := fun n => ⟨⟨n.1 + 3, by omega⟩, by simp⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        have hi := i.2
        have hge : ¬ i.1.1 < 3 := by intro h; exact hi (by simp [h])
        simp
        omega
      right_inv := by intro n; apply Fin.ext; simp }
  rw [Fintype.card_congr he, Fintype.card_fin]

/-! ## Coefficient matrices `A_6, A_7` over `ℝ` -/

noncomputable def A6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun i => if i.1 < 3 then Real.sqrt 2 else 0)

noncomputable def A7 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun i => if i.1 < 3 then 0 else Real.sqrt (8/3))

noncomputable def P6R : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun i => if i.1 < 3 then 1 else 0)

noncomputable def P7R : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun i => if i.1 < 3 then 0 else 1)

lemma sqrt2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← sq, Real.sq_sqrt (by norm_num)]

lemma sqrt83_mul : Real.sqrt (8/3) * Real.sqrt (8/3) = (8/3 : ℝ) := by
  rw [← sq, Real.sq_sqrt (by norm_num)]

lemma A6_gram : A6 * A6ᵀ =
    Matrix.diagonal (fun i => if i.1 < 3 then (2 : ℝ) else 0) := by
  rw [A6, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : i.1 < 3
  · rw [if_pos h, if_pos h, sqrt2_mul]
  · rw [if_neg h, if_neg h, mul_zero]

lemma A7_gram : A7 * A7ᵀ =
    Matrix.diagonal (fun i => if i.1 < 3 then (0 : ℝ) else (8/3)) := by
  rw [A7, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : i.1 < 3
  · rw [if_pos h, if_pos h, zero_mul]
  · rw [if_neg h, if_neg h, sqrt83_mul]

lemma A6_A7_transpose : A6 * A7ᵀ = 0 := by
  rw [A6, A7, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 =>
      (if i.1 < 3 then Real.sqrt 2 else 0) *
        (if i.1 < 3 then 0 else Real.sqrt (8/3))) = 0 from ?_]
  · simp
  · funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma A7_A6_transpose : A7 * A6ᵀ = 0 := by
  rw [A6, A7, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun i : Fin 6 =>
      (if i.1 < 3 then 0 else Real.sqrt (8/3)) *
        (if i.1 < 3 then Real.sqrt 2 else 0)) = 0 from ?_]
  · simp
  · funext i; by_cases h : i.1 < 3 <;> simp [h]

lemma rank_A6 : A6.rank = 3 := by
  classical
  rw [A6, Matrix.rank_diagonal]
  have he : {i : Fin 6 // (if i.1 < 3 then Real.sqrt 2 else 0) ≠ 0} ≃ Fin 3 :=
    { toFun := fun i => ⟨i.1.1, by
        have hi := i.2
        by_contra h
        exact hi (by simp [h])⟩
      invFun := fun n => ⟨⟨n.1, by omega⟩, by
        simp [n.2, Real.sqrt_ne_zero']⟩
      left_inv := by intro i; ext; rfl
      right_inv := by intro n; ext; rfl }
  rw [Fintype.card_congr he, Fintype.card_fin]

lemma rank_A7 : A7.rank = 3 := by
  classical
  rw [A7, Matrix.rank_diagonal]
  have he : {i : Fin 6 // (if i.1 < 3 then (0 : ℝ) else Real.sqrt (8/3)) ≠ 0} ≃ Fin 3 :=
    { toFun := fun i => ⟨i.1.1 - 3, by
        have hi := i.2
        have hge : ¬ i.1.1 < 3 := by intro h; exact hi (by simp [h])
        omega⟩
      invFun := fun n => ⟨⟨n.1 + 3, by omega⟩, by
        simp [Real.sqrt_ne_zero']⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        have hi := i.2
        have hge : ¬ i.1.1 < 3 := by intro h; exact hi (by simp [h])
        simp
        omega
      right_inv := by intro n; apply Fin.ext; simp }
  rw [Fintype.card_congr he, Fintype.card_fin]


/-- The coefficient matrix of `a v_6 + b v_7` in the diagonal model. -/
noncomputable def coeff (a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal (fun i => if i.1 < 3 then a * Real.sqrt 2 else b * Real.sqrt (8/3))

lemma coeff_eq_smul_add (a b : ℝ) : coeff a b = a • A6 + b • A7 := by
  rw [coeff, A6, A7]
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1; funext i
  by_cases h : i.1 < 3 <;> simp [h, Pi.smul_apply]

lemma coeff_mul_transpose (a b : ℝ) :
    coeff a b * (coeff a b)ᵀ =
      Matrix.diagonal (fun i => if i.1 < 3 then 2 * a^2 else (8/3) * b^2) := by
  rw [coeff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : i.1 < 3
  · rw [if_pos h, if_pos h]
    calc (a * Real.sqrt 2) * (a * Real.sqrt 2)
        = a^2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = a^2 * 2 := by rw [sqrt2_mul]
      _ = 2 * a^2 := by ring
  · rw [if_neg h, if_neg h]
    calc (b * Real.sqrt (8/3)) * (b * Real.sqrt (8/3))
        = b^2 * (Real.sqrt (8/3) * Real.sqrt (8/3)) := by ring
      _ = b^2 * (8/3) := by rw [sqrt83_mul]
      _ = (8/3) * b^2 := by ring

noncomputable def normSqR (a b : ℝ) : ℝ := 6 * a^2 + 8 * b^2

/-- The normalized reduced density matrix `ρ_ψ` of `ψ = a v_6 + b v_7`. -/
noncomputable def rho (a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / normSqR a b) • (coeff a b * (coeff a b)ᵀ)

lemma rho_diagonal (a b : ℝ) :
    rho a b = Matrix.diagonal (fun i =>
      if i.1 < 3 then (2 * a^2) / normSqR a b
      else ((8/3) * b^2) / normSqR a b) := by
  rw [rho, coeff_mul_transpose, ← Matrix.diagonal_smul]
  congr 1; funext i
  by_cases h : i.1 < 3 <;> simp [h, div_eq_mul_inv, mul_comm]

/-- The squared Schmidt spectrum (multiset of eigenvalues of `ρ_ψ`) for real `a,b`. -/
noncomputable def schmidtSpectrumR (a b : ℝ) : Multiset ℝ :=
  Multiset.replicate 3 ((2 * a^2) / normSqR a b) +
    Multiset.replicate 3 (((8/3) * b^2) / normSqR a b)

/-- Squared Schmidt spectrum in the rational normalization, for rational `a,b`. -/
def schmidtSpectrumQ (a b : ℚ) : Multiset ℚ :=
  Multiset.replicate 3 ((2 * a^2) / normSq a b) +
    Multiset.replicate 3 (((8/3) * b^2) / normSq a b)

lemma schmidtSpectrumQ_psi0 :
    schmidtSpectrumQ (1/2) (-5/4) =
      Multiset.replicate 3 (25/84) + Multiset.replicate 3 (1/28) := by
  simp only [schmidtSpectrumQ, normSq]
  have h1 : (2 * (1/2:ℚ)^2) / (6 * (1/2)^2 + 8 * (-5/4)^2) = 1/28 := by norm_num
  have h2 : ((8/3) * (-5/4:ℚ)^2) / (6 * (1/2)^2 + 8 * (-5/4)^2) = 25/84 := by norm_num
  rw [h1, h2]
  exact add_comm _ _

lemma schmidtSpectrumQ_psi0_rev :
    schmidtSpectrumQ (-3/2) (1/4) =
      Multiset.replicate 3 (9/28) + Multiset.replicate 3 (1/84) := by
  simp only [schmidtSpectrumQ, normSq]
  have h1 : (2 * (-3/2:ℚ)^2) / (6 * (-3/2)^2 + 8 * (1/4)^2) = 9/28 := by norm_num
  have h2 : ((8/3) * (1/4:ℚ)^2) / (6 * (-3/2)^2 + 8 * (1/4)^2) = 1/84 := by norm_num
  rw [h1, h2]

lemma schmidtSpectrumR_psi0 :
    schmidtSpectrumR (1/2) (-5/4) =
      Multiset.replicate 3 (25/84 : ℝ) + Multiset.replicate 3 (1/28 : ℝ) := by
  simp only [schmidtSpectrumR, normSqR]
  have h1 : (2 * (1/2:ℝ)^2) / (6 * (1/2)^2 + 8 * (-5/4)^2) = 1/28 := by norm_num
  have h2 : ((8/3) * (-5/4:ℝ)^2) / (6 * (1/2)^2 + 8 * (-5/4)^2) = 25/84 := by norm_num
  rw [h1, h2]
  exact add_comm _ _

lemma schmidtSpectrumR_psi0_rev :
    schmidtSpectrumR (-3/2) (1/4) =
      Multiset.replicate 3 (9/28 : ℝ) + Multiset.replicate 3 (1/84 : ℝ) := by
  simp only [schmidtSpectrumR, normSqR]
  have h1 : (2 * (-3/2:ℝ)^2) / (6 * (-3/2)^2 + 8 * (1/4)^2) = 9/28 := by norm_num
  have h2 : ((8/3) * (1/4:ℝ)^2) / (6 * (-3/2)^2 + 8 * (1/4)^2) = 1/84 := by norm_num
  rw [h1, h2]

lemma ratio_C : (25/84 : ℚ) / (1/28) = 25/3 := by norm_num
lemma ratio_Crev : (9/28 : ℚ) / (1/84) = 27 := by norm_num

/-- Applying `M_ℂ` to the individual basis vectors gives the same spectrum
`(1/4)^{×3}, (1/12)^{×3}`. -/
lemma individual_v6 :
    schmidtSpectrumQ (-1/2) (-3/4) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) := by
  simp only [schmidtSpectrumQ, normSq]
  have h1 : (2 * (-1/2:ℚ)^2) / (6 * (-1/2)^2 + 8 * (-3/4)^2) = 1/12 := by norm_num
  have h2 : ((8/3) * (-3/4:ℚ)^2) / (6 * (-1/2)^2 + 8 * (-3/4)^2) = 1/4 := by norm_num
  rw [h1, h2]
  exact add_comm _ _

lemma individual_v7 :
    schmidtSpectrumQ 1 (-1/2) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) := by
  simp only [schmidtSpectrumQ, normSq]
  have h1 : (2 * (1:ℚ)^2) / (6 * (1)^2 + 8 * (-1/2)^2) = 1/4 := by norm_num
  have h2 : ((8/3) * (-1/2:ℚ)^2) / (6 * (1)^2 + 8 * (-1/2)^2) = 1/12 := by norm_num
  rw [h1, h2]

lemma individual_v6_rev :
    schmidtSpectrumQ (-1/2) (3/4) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) := by
  simp only [schmidtSpectrumQ, normSq]
  have h1 : (2 * (-1/2:ℚ)^2) / (6 * (-1/2)^2 + 8 * (3/4)^2) = 1/12 := by norm_num
  have h2 : ((8/3) * (3/4:ℚ)^2) / (6 * (-1/2)^2 + 8 * (3/4)^2) = 1/4 := by norm_num
  rw [h1, h2]
  exact add_comm _ _

lemma individual_v7_rev :
    schmidtSpectrumQ (-1) (-1/2) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) := by
  simp only [schmidtSpectrumQ, normSq]
  have h1 : (2 * (-1:ℚ)^2) / (6 * (-1)^2 + 8 * (-1/2)^2) = 1/4 := by norm_num
  have h2 : ((8/3) * (-1/2:ℚ)^2) / (6 * (-1)^2 + 8 * (-1/2)^2) = 1/12 := by norm_num
  rw [h1, h2]

/-- **Proposition 2.2, core algebraic content.**  The two `D(S_3)` matrices satisfy
`M_ℂ² = M_{ℂ^rev}`, `M_ℂ M_{ℂ^rev} = 1`, `M_ℂ³ = 1`, `M_{ℂ^rev} = M_ℂ⁻¹` and
characteristic polynomial `X² + X + 1`; the vector `(1,1)` is sent to `(1/2,-5/4)` and
`(-3/2,1/4)`; the corresponding squared Schmidt spectra and their ratios are as stated;
and the individual basis vectors have equal spectra in both categories. -/
theorem proposition22_core :
    MC * MCrev = 1 ∧ MCrev * MC = 1 ∧ MC * MC = MCrev ∧ MC ^ 3 = 1 ∧
    MCrev = MC⁻¹ ∧ MC.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
    mulVec2 MC 1 1 = (1/2, -5/4) ∧ mulVec2 MCrev 1 1 = (-3/2, 1/4) ∧
    schmidtSpectrumQ (1/2) (-5/4) =
      Multiset.replicate 3 (25/84) + Multiset.replicate 3 (1/28) ∧
    schmidtSpectrumQ (-3/2) (1/4) =
      Multiset.replicate 3 (9/28) + Multiset.replicate 3 (1/84) ∧
    (25/84 : ℚ) / (1/28) = 25/3 ∧ (9/28 : ℚ) / (1/84) = 27 ∧
    schmidtSpectrumQ (-1/2) (-3/4) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) ∧
    schmidtSpectrumQ 1 (-1/2) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) ∧
    schmidtSpectrumQ (-1/2) (3/4) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) ∧
    schmidtSpectrumQ (-1) (-1/2) =
      Multiset.replicate 3 (1/4) + Multiset.replicate 3 (1/12) := by
  exact ⟨MC_mul_MCrev, MCrev_mul_MC, MC_sq, MC_cube, MCrev_eq_inv, MC_charpoly,
    MC_mulVec_psi0, MCrev_mulVec_psi0, schmidtSpectrumQ_psi0, schmidtSpectrumQ_psi0_rev,
    ratio_C, ratio_Crev, individual_v6, individual_v7, individual_v6_rev, individual_v7_rev⟩

end Prop22

end Paper1P1A


namespace Paper1Reversal

universe u₂ v₂

/-- **Theorem 2.1 (gauge-free reversal invariance), summary form.**
For a braided monoidal category `C`, a tuple `L0` and a state `ψ`, the braid
orbit in `C` and in `C` with reversed braiding coincide, as do every
length-filtered orbit and the image of every state function (in particular any
Schmidt-spectrum function) on those orbits. -/
theorem theorem21_orbit_invariance {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory.{v₂} C] [BraidedCategory C]
    (L0 : List C) (ψ : 𝟙_ C ⟶ tensorList L0) :
    orbitRev L0 ψ = orbit L0 ψ ∧
    (∀ D : ℕ, orbitRevLe L0 ψ D = orbitLe L0 ψ D) ∧
    (∀ {α : Type*} (spec : State C → α),
      spec '' orbitRev L0 ψ = spec '' orbit L0 ψ) ∧
    (∀ {α : Type*} (spec : State C → α) (D : ℕ),
      spec '' orbitRevLe L0 ψ D = spec '' orbitLe L0 ψ D) :=
  ⟨orbit_rev_eq L0 ψ, orbitRevLe_eq L0 ψ,
    fun spec => orbit_spectrum_values_eq spec L0 ψ,
    fun spec D => orbitLe_spectrum_values_eq spec D L0 ψ⟩

end Paper1Reversal
