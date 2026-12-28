/-
  Paper B, §2--§3: finite metric groups and the abstract form of the `Q ≅ C₂`
  splitting criterion.

  Paper items formalised in this file:
  * §1--§2: a finite metric group is an abelian group `A` with a quadratic form
    `q : A → ℚ/ℤ` (here `QZ := AddCircle (1 : ℚ)`) whose polar form
    `polar q x y = q (x+y) - q x - q y` is biadditive and satisfies
    `polar q x x = 2 • q x` (`IsQuadQZ`).
  * `IsQuadQZ.neg_apply`: `q (-x) = q x`, hence `negAut A : AddAut A` (`x ↦ -x`)
    is an isometry (`neg_mem_QAut`).
  * `negAut_eq_zero_iff`: `-I` acts trivially on `A` iff `A` has exponent `2`
    (the first elementary fact of §2, in the abstract form).
  * `splits_of_C2`: Proposition 3.1 (group-theoretic core): if `Q ≅ C₂` and
    `z ∈ G` is an involution whose image in `Q` is nontrivial, then `π : G → Q`
    splits.
  * `v4_split_iff`: Proposition 3.2 (group-theoretic core): if `Q ≅ V₄`, `z ∈ G`
    is central with `z² = 0` (i.e. `2z = 0`) and `π z ≠ 0`, then
    `(∃ s, π ∘ s = id) ↔ ∃ h, h + h = 0 ∧ π h ≠ 0 ∧ π h ≠ π z`.
    (The forward direction takes a section and a `u ∈ V₄` different from `0` and
    `π z`; the converse constructs the section by transporting along the
    automorphism of `V₄` that sends `(1,0) ↦ hQ (π z)`, `(0,1) ↦ hQ (π h)`.)

  Not formalised here: non-degeneracy of `q`, and the identification of
  `QAut q` with the discriminant-form automorphism group `Aut(A_L, q_L)`.

  Additive notation is used for the automorphism groups: `AddAut A` is an additive
  group with `e + f = e ∘ f`, `0 = id`, `-e = e⁻¹`, and `2 • e = e + e`.
-/
import Mathlib

set_option linter.unusedSimpArgs false

namespace PaperB

/-- The rational circle `ℚ / ℤ`. -/
abbrev QZ : Type := AddCircle (1 : ℚ)

/-- The polar (bilinear) form of a quadratic form `q : A → ℚ/ℤ`. -/
def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ :=
  q (x + y) - q x - q y

/-- A quadratic form on an abelian group with values in `ℚ / ℤ`. -/
structure IsQuadQZ {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop where
  map_zero : q 0 = 0
  polar_add_left : ∀ x y z, polar q (x + y) z = polar q x z + polar q y z
  polar_add_right : ∀ x y z, polar q x (y + z) = polar q x y + polar q x z
  polar_self : ∀ x, polar q x x = 2 • q x

namespace IsQuadQZ

variable {A : Type*} [AddCommGroup A] {q : A → QZ}

lemma polar_zero_left (hq : IsQuadQZ q) (y : A) : polar q 0 y = 0 := by
  have h := hq.polar_add_left 0 0 y
  rw [zero_add] at h
  have h' : polar q 0 y + 0 = polar q 0 y + polar q 0 y := by simpa using h.symm
  simpa using (add_left_cancel h').symm

lemma polar_zero_right (hq : IsQuadQZ q) (x : A) : polar q x 0 = 0 := by
  have h := hq.polar_add_right x 0 0
  rw [add_zero] at h
  have h' : polar q x 0 + 0 = polar q x 0 + polar q x 0 := by simpa using h.symm
  simpa using (add_left_cancel h').symm

lemma polar_neg_left (hq : IsQuadQZ q) (x y : A) : polar q (-x) y = - polar q x y := by
  have h := hq.polar_add_left (-x) x y
  rw [neg_add_cancel, hq.polar_zero_left] at h
  have h' : polar q (-x) y + polar q x y = 0 := h.symm
  calc polar q (-x) y = (polar q (-x) y + polar q x y) - polar q x y := by abel
    _ = - polar q x y := by rw [h']; simp

lemma polar_neg_right (hq : IsQuadQZ q) (x y : A) : polar q x (-y) = - polar q x y := by
  have h := hq.polar_add_right x (-y) y
  rw [neg_add_cancel, hq.polar_zero_right] at h
  have h' : polar q x (-y) + polar q x y = 0 := h.symm
  calc polar q x (-y) = (polar q x (-y) + polar q x y) - polar q x y := by abel
    _ = - polar q x y := by rw [h']; simp

/-- A quadratic form is even: `q (-x) = q x`. -/
lemma neg_apply (hq : IsQuadQZ q) (x : A) : q (-x) = q x := by
  have key : q (x + -x) = q x + q (-x) + polar q x (-x) := by
    simp [polar]
  rw [add_neg_cancel, hq.map_zero, hq.polar_neg_right, hq.polar_self] at key
  rw [two_nsmul] at key
  have h2 : q x + q (-x) = q x + q x :=
    sub_eq_zero.mp (by simpa [sub_eq_add_neg] using key.symm)
  exact add_left_cancel h2

end IsQuadQZ

/-- `A` has exponent `2`. -/
def IsExpTwo (A : Type*) [AddCommGroup A] : Prop := ∀ x : A, 2 • x = 0

/-- The negation automorphism `x ↦ -x`. -/
def negAut (A : Type*) [AddCommGroup A] : AddAut A := AddEquiv.neg A

lemma negAut_eq_zero_iff {A : Type*} [AddCommGroup A] :
    negAut A = 0 ↔ IsExpTwo A := by
  constructor
  · intro h x
    have hx : -x = x := by
      have := congrArg (fun e : AddAut A => e x) h
      simpa [negAut] using this
    calc 2 • x = x + x := two_nsmul x
      _ = x + (-x) := by
        congr 1
        exact hx.symm
      _ = 0 := add_neg_cancel x
  · intro h
    ext x
    have hx : x + x = 0 := by simpa [two_nsmul] using h x
    simp only [negAut, AddEquiv.neg_apply, AddAut.zero_apply]
    exact (eq_neg_of_add_eq_zero_left hx).symm

/-- An additive automorphism is an isometry of `q`. -/
def IsQIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : AddAut A) : Prop :=
  ∀ x, q (e x) = q x

/-- The automorphism group `Q = Aut(A,q)` as an additive subgroup of `AddAut A`. -/
def QAut {A : Type*} [AddCommGroup A] (q : A → QZ) : AddSubgroup (AddAut A) where
  carrier := {e | IsQIsometry q e}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro e f he hf x
    simp only [AddAut.add_apply]
    rw [he, hf]
  neg_mem' := by
    intro e he x
    have h2 : e ((AddEquiv.symm e) x) = x := by simp
    have := he ((AddEquiv.symm e) x)
    rw [h2] at this
    simp only [AddAut.neg_apply]
    exact this.symm

lemma neg_mem_QAut {A : Type*} [AddCommGroup A] {q : A → QZ} (hq : IsQuadQZ q) :
    negAut A ∈ QAut q := by
  intro x
  exact hq.neg_apply x

lemma QAut.neg_ne_zero {A : Type*} [AddCommGroup A] {q : A → QZ}
    (hq : IsQuadQZ q) (hA : ¬ IsExpTwo A) :
    (⟨negAut A, neg_mem_QAut hq⟩ : QAut q) ≠ 0 := by
  intro h
  have h' : negAut A = 0 := congrArg Subtype.val h
  exact hA ((negAut_eq_zero_iff).mp h')

/-! ## Elementary finite-group lemmas for `C₂` and `V₄` -/

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma zmod2_add_one_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma zmod2x2_ext (u : ZMod 2 × ZMod 2) :
    u = 0 ∨ u = (1, 0) ∨ u = (0, 1) ∨ u = (1, 1) := by
  rcases u with ⟨a, b⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp

/-- The homomorphism `ZMod 2 →+ G` sending `1` to `z` (when `2z = 0`). -/
def zmod2Hom {G : Type*} [AddGroup G] (z : G) (hz : z + z = 0) : ZMod 2 →+ G where
  toFun x := if x = 0 then 0 else z
  map_zero' := by simp
  map_add' := by
    intro x y
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [zmod2_add_one_one, hz]

/-- The homomorphism `ZMod 2 × ZMod 2 →+ G` sending the two generators to commuting
involutions `A` and `B`. -/
def zmod2x2Hom {G : Type*} [AddGroup G] (A B : G) (hA : A + A = 0) (hB : B + B = 0)
    (hAB : A + B = B + A) : (ZMod 2 × ZMod 2) →+ G where
  toFun x := if x = 0 then 0 else if x = (1, 0) then A else if x = (0, 1) then B else A + B
  map_zero' := by simp
  map_add' := by
    intro x y
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    have hA' : ∀ X, A + (A + X) = X := fun X => by rw [← add_assoc, hA, zero_add]
    have hB' : ∀ X, B + (B + X) = X := fun X => by rw [← add_assoc, hB, zero_add]
    have hABA : A + (B + A) = B := by
      rw [← hAB, ← add_assoc, hA, zero_add]
    have hBAB : B + (A + B) = A := by
      rw [hAB, ← add_assoc, hB, zero_add]
    rcases zmod2_eq_zero_or_one x1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one x2 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y2 with rfl | rfl <;>
    simp [zmod2_add_one_one, hA, hB, hAB, hA', hB', hABA, hBAB, add_assoc]

/-- **Proposition 3.1 (abstract splitting criterion for `Q ≅ C₂`).**
If `Q ≅ C₂` and `z ∈ G` has `2z = 0` with `π z ≠ 0`, then `π` admits a section. -/
theorem splits_of_C2 {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ ZMod 2) (z : G) (hz : z + z = 0) (hzπ : π z ≠ 0) :
    ∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q := by
  classical
  let c : Q := hQ.symm 1
  have hc0 : c ≠ 0 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := by
      have := congrArg hQ h
      simpa [c] using this
    exact zmod2_one_ne_zero h1
  have hπz : π z = c := by
    have hne : hQ (π z) ≠ 0 := by
      intro h
      apply hzπ
      apply hQ.injective
      simpa using h
    rcases zmod2_eq_zero_or_one (hQ (π z)) with h | h
    · exact (hne h).elim
    · have : hQ (π z) = hQ c := by simpa [c] using h
      exact hQ.injective this
  let f : ZMod 2 →+ G := zmod2Hom z hz
  refine ⟨f.comp (hQ : Q →+ ZMod 2), ?_⟩
  ext q
  have hq : hQ q = 0 ∨ hQ q = 1 := zmod2_eq_zero_or_one _
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  rcases hq with h | h
  · have hq0 : q = 0 := by
      have := congrArg hQ.symm h
      simpa using this
    simp [f, h, hq0]
  · have hq1 : q = c := by
      have := congrArg hQ.symm h
      simpa [c] using this
    subst hq1
    have hf1 : f 1 = z := by simp [f, zmod2Hom]
    change π (f (hQ c)) = c
    rw [h, hf1, hπz]

/-- **Proposition 3.2 (abstract `V₄` involution criterion).**
Let `Q ≅ V₄`, `π : G →+ Q`, `z ∈ G` central with `2z = 0` and `π z ≠ 0`.  Write
`-1 := π z`.  Then `π` splits iff `G` contains an involution `h` with
`π h ∉ {0, -1}`. -/
theorem v4_split_iff {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ (ZMod 2 × ZMod 2)) (z : G) (hz : z + z = 0)
    (hzc : ∀ g : G, z + g = g + z) (hzπ : π z ≠ 0) :
    (∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q) ↔
      ∃ h : G, h + h = 0 ∧ π h ≠ 0 ∧ π h ≠ π z := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    let c : ZMod 2 × ZMod 2 := hQ (π z)
    have hc0 : c ≠ 0 := by
      intro h
      apply hzπ
      apply hQ.injective
      rw [map_zero]
      exact h
    have hex : ∃ u : ZMod 2 × ZMod 2, u ≠ 0 ∧ u ≠ c := by
      rcases zmod2x2_ext c with h0 | h10 | h01 | h11
      · exact absurd h0 hc0
      · exact ⟨(0, 1), by decide, by rw [h10]; decide⟩
      · exact ⟨(1, 0), by decide, by rw [h01]; decide⟩
      · exact ⟨(1, 0), by decide, by rw [h11]; decide⟩
    obtain ⟨u, hu0, huc⟩ := hex
    let q0 : Q := hQ.symm u
    let h : G := s q0
    have hQq0 : hQ q0 = u := by simp [q0]
    have hq0 : q0 + q0 = 0 := by
      apply hQ.injective
      rw [map_add, map_zero, hQq0]
      rcases zmod2x2_ext u with h | h | h | h <;> rw [h] <;> decide
    have hh2 : h + h = 0 := by
      have h' := map_add s q0 q0
      rw [hq0, map_zero] at h'
      exact h'.symm
    have hπh : π h = q0 := by
      have h' := congrArg (fun f => f q0) hs
      simpa [h] using h'
    refine ⟨h, hh2, ?_, ?_⟩
    · intro h0
      apply hu0
      rw [← hQq0, ← hπh, h0, map_zero]
    · intro hc
      apply huc
      rw [← hQq0, ← hπh, hc]
  · rintro ⟨h, hh2, hπ0, hπc⟩
    let c : ZMod 2 × ZMod 2 := hQ (π z)
    let d : ZMod 2 × ZMod 2 := hQ (π h)
    have hc0 : c ≠ 0 := by
      intro hh
      apply hzπ
      apply hQ.injective
      rw [map_zero]
      exact hh
    have hd0 : d ≠ 0 := by
      intro hh
      apply hπ0
      apply hQ.injective
      rw [map_zero]
      exact hh
    have hcd : c ≠ d := by
      intro hh
      exact hπc (hQ.injective hh).symm
    have hc2 : c + c = 0 := by
      rcases zmod2x2_ext c with h | h | h | h <;> rw [h] <;> decide
    have hd2 : d + d = 0 := by
      rcases zmod2x2_ext d with h | h | h | h <;> rw [h] <;> decide
    have hcd0 : c + d ≠ 0 := by
      intro hh
      have : d = c := by
        calc d = 0 + d := by rw [zero_add]
          _ = (c + c) + d := by rw [hc2]
          _ = c + (c + d) := by rw [add_assoc]
          _ = c + 0 := by rw [hh]
          _ = c := by rw [add_zero]
      exact hcd this.symm
    have hcdc : c + d ≠ c := by
      intro hh
      have : d = 0 := by
        calc d = 0 + d := by rw [zero_add]
          _ = (c + c) + d := by rw [hc2]
          _ = c + (c + d) := by rw [add_assoc]
          _ = c + c := by rw [hh]
          _ = 0 := hc2
      exact hd0 this
    have hcdd : c + d ≠ d := by
      intro hh
      have : c = 0 := by
        calc c = c + 0 := by rw [add_zero]
          _ = c + (d + d) := by rw [hd2]
          _ = (c + d) + d := by rw [add_assoc]
          _ = d + d := by rw [hh]
          _ = 0 := hd2
      exact hc0 this
    -- the additive endomorphism `V₄ →+ V₄` with `(1,0) ↦ c`, `(0,1) ↦ d`
    let α : (ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2) :=
      zmod2x2Hom c d hc2 hd2 (add_comm c d)
    have hα0 : α 0 = 0 := map_zero α
    have hα10 : α (1, 0) = c := by simp [α, zmod2x2Hom]
    have hα01 : α (0, 1) = d := by simp [α, zmod2x2Hom]
    have hα11 : α (1, 1) = c + d := by simp [α, zmod2x2Hom]
    have hα_ker : ∀ w : ZMod 2 × ZMod 2, α w = 0 → w = 0 := by
      intro w hw
      rcases zmod2x2_ext w with h | h | h | h
      · exact h
      · rw [h, hα10] at hw
        exact absurd hw hc0
      · rw [h, hα01] at hw
        exact absurd hw hd0
      · rw [h, hα11] at hw
        exact absurd hw hcd0
    have hα_inj : Function.Injective α := by
      intro u v huv
      have hzero : u + (-v) = 0 := by
        apply hα_ker
        rw [map_add, map_neg, huv, add_neg_cancel]
      have h1 : u + (-v) + v = 0 + v := by rw [hzero]
      simpa using h1
    have hα_bij : Function.Bijective α :=
      ⟨hα_inj, Finite.injective_iff_surjective.mp hα_inj⟩
    let e : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) := AddEquiv.ofBijective α hα_bij
    let ψ : (ZMod 2 × ZMod 2) →+ G := zmod2x2Hom z h hz hh2 (hzc h)
    -- `π ∘ ψ = hQ.symm ∘ α`
    have hπψ : ∀ u : ZMod 2 × ZMod 2, π (ψ u) = hQ.symm (α u) := by
      intro u
      apply hQ.injective
      rw [hQ.apply_symm_apply]
      rcases zmod2x2_ext u with hu | hu | hu | hu
      · rw [hu]; simp [ψ, zmod2x2Hom]
      · rw [hu, hα10]; simp [ψ, zmod2x2Hom, c]
      · rw [hu, hα01]; simp [ψ, zmod2x2Hom, d]
      · rw [hu, hα11]
        simp only [ψ, zmod2x2Hom, if_neg (by decide : (1, 1) ≠ (0 : ZMod 2 × ZMod 2)),
          if_neg (by decide : (1, 1) ≠ (1, 0)), if_neg (by decide : (1, 1) ≠ (0, 1))]
        simp [map_add, c, d]
    refine ⟨ψ.comp (e.symm.toAddMonoidHom.comp (hQ : Q →+ ZMod 2 × ZMod 2)), ?_⟩
    ext q
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    rw [hπψ]
    simp [e]


/-! ## §3 and Lemma 1.1, strengthened: sections, obstructions, counting

The results below sharpen the abstract cores of Lemma 1.1 (`Q ≅ C₂`) and
Propositions 3.1–3.2 of `splitting-autlift.tex` as formalised in this file:

* `splits_of_C2_strong`: Proposition 3.1 with the value of the section at the
  nontrivial element recorded (`s (hQ.symm 1) = z`) and surjectivity of `π`
  derived rather than assumed;
* `sectionsC2Equiv` / `sectionsC2EquivInvolutions`: Lemma 1.1's `Q ≅ C₂` clause
  as an explicit bijection between sections and involutions with prescribed image;
* `v4_not_splits_of_involutions` / `v4_not_splits_iff`: the "in particular"
  obstruction clause of Proposition 3.2 (non-splitting when every involution maps
  into `{0, π z}`);
* `sectionsV4Equiv`: sections of `π` for `Q ≅ V₄` are exactly commuting pairs of
  involutions `(h, k)` with prescribed images `c = hQ.symm (1,0)`,
  `d = hQ.symm (0,1)` (a counting refinement of Proposition 3.2);
* `splits_implies_surjective`: splitting forces surjectivity.
-/

/-- The type of sections of an additive homomorphism `π : G →+ Q`. -/
def SectionSet {G Q : Type*} [AddGroup G] [AddGroup Q] (π : G →+ Q) : Type _ :=
  {s : Q →+ G // π.comp s = AddMonoidHom.id Q}

/-! ### Evaluation lemmas for `zmod2x2Hom` -/

lemma zmod2x2Hom_apply_zero {G : Type*} [AddGroup G] (A B : G)
    (hA : A + A = 0) (hB : B + B = 0) (hAB : A + B = B + A) :
    zmod2x2Hom A B hA hB hAB 0 = 0 := by
  change (if (0 : ZMod 2 × ZMod 2) = 0 then (0 : G)
    else if (0 : ZMod 2 × ZMod 2) = (1, 0) then A
    else if (0 : ZMod 2 × ZMod 2) = (0, 1) then B else A + B) = 0
  rw [if_pos rfl]

lemma zmod2x2Hom_apply_10 {G : Type*} [AddGroup G] (A B : G)
    (hA : A + A = 0) (hB : B + B = 0) (hAB : A + B = B + A) :
    zmod2x2Hom A B hA hB hAB (1, 0) = A := by
  change (if (1, 0) = (0 : ZMod 2 × ZMod 2) then (0 : G)
    else if (1, 0) = (1, 0) then A
    else if (1, 0) = (0, 1) then B else A + B) = A
  rw [if_neg (by decide : (1, 0) ≠ (0 : ZMod 2 × ZMod 2)), if_pos rfl]

lemma zmod2x2Hom_apply_01 {G : Type*} [AddGroup G] (A B : G)
    (hA : A + A = 0) (hB : B + B = 0) (hAB : A + B = B + A) :
    zmod2x2Hom A B hA hB hAB (0, 1) = B := by
  change (if (0, 1) = (0 : ZMod 2 × ZMod 2) then (0 : G)
    else if (0, 1) = (1, 0) then A
    else if (0, 1) = (0, 1) then B else A + B) = B
  rw [if_neg (by decide : (0, 1) ≠ (0 : ZMod 2 × ZMod 2)),
    if_neg (by decide : (0, 1) ≠ (1, 0)), if_pos rfl]

lemma zmod2x2Hom_apply_11 {G : Type*} [AddGroup G] (A B : G)
    (hA : A + A = 0) (hB : B + B = 0) (hAB : A + B = B + A) :
    zmod2x2Hom A B hA hB hAB (1, 1) = A + B := by
  change (if (1, 1) = (0 : ZMod 2 × ZMod 2) then (0 : G)
    else if (1, 1) = (1, 0) then A
    else if (1, 1) = (0, 1) then B else A + B) = A + B
  rw [if_neg (by decide : (1, 1) ≠ (0 : ZMod 2 × ZMod 2)),
    if_neg (by decide : (1, 1) ≠ (1, 0)), if_neg (by decide : (1, 1) ≠ (0, 1))]

/-- **Proposition 3.1, strengthened.** If `Q ≅ C₂` and `z ∈ G` satisfies
`2z = 0` with `π z ≠ 0`, then there is a section `s` of `π` with
`s (hQ.symm 1) = z`; moreover `π` is automatically surjective.

This sharpens `splits_of_C2` (the group-theoretic core of Proposition 3.1) in two
ways: it records the value of the section at the nontrivial element of `Q`, and it
shows that the hypothesis "whenever `π` is surjective" in Proposition 3.1 is
automatic when `Q ≅ C₂` and `π(-I) ≠ 0`. -/
theorem splits_of_C2_strong {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ ZMod 2) (z : G) (hz : z + z = 0) (hzπ : π z ≠ 0) :
    (∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q ∧ s (hQ.symm 1) = z) ∧
      Function.Surjective π := by
  classical
  let c : Q := hQ.symm 1
  have hc' : (hQ : Q →+ ZMod 2) (hQ.symm 1) = 1 := by simp
  have hπz : π z = c := by
    have hne : hQ (π z) ≠ 0 := by
      intro h
      apply hzπ
      apply hQ.injective
      simpa using h
    rcases zmod2_eq_zero_or_one (hQ (π z)) with h | h
    · exact (hne h).elim
    · have : hQ (π z) = hQ c := by simpa [c] using h
      exact hQ.injective this
  let f : ZMod 2 →+ G := zmod2Hom z hz
  let s : Q →+ G := f.comp (hQ : Q →+ ZMod 2)
  have hs : π.comp s = AddMonoidHom.id Q := by
    ext q
    have hq : hQ q = 0 ∨ hQ q = 1 := zmod2_eq_zero_or_one _
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, s]
    rcases hq with h | h
    · have hq0 : q = 0 := by
        have := congrArg hQ.symm h
        simpa using this
      simp [f, h, hq0]
    · have hq1 : q = c := by
        have := congrArg hQ.symm h
        simpa [c] using this
      subst hq1
      have hf1 : f 1 = z := by simp [f, zmod2Hom]
      change π (f ((hQ : Q →+ ZMod 2) c)) = c
      rw [show (hQ : Q →+ ZMod 2) c = 1 from hc', hf1, hπz]
  have hsc : s c = z := by
    change f ((hQ : Q →+ ZMod 2) (hQ.symm 1)) = z
    rw [hc']
    simp [f, zmod2Hom]
  refine ⟨⟨s, hs, hsc⟩, ?_⟩
  intro q
  refine ⟨s q, ?_⟩
  have h := congrArg (fun g : Q →+ Q => g q) hs
  simpa using h

/-- **Lemma 1.1, `Q ≅ C₂` clause, sharpened.** For any `π : G →+ Q` with
`Q ≅ C₂`, the sections of `π` are in bijection with the involutions `z ∈ G` with
`π z = hQ.symm 1`. No surjectivity of `π` is assumed. -/
noncomputable def sectionsC2Equiv {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ ZMod 2) :
    SectionSet π ≃ {z : G // z + z = 0 ∧ π z = hQ.symm 1} where
  toFun s := ⟨s.1 (hQ.symm 1), by
    have hc2 : hQ.symm 1 + hQ.symm 1 = 0 := by
      apply hQ.injective
      rw [map_add, hQ.apply_symm_apply, map_zero]
      decide
    refine ⟨?_, ?_⟩
    · have hm : s.1 (hQ.symm 1) + s.1 (hQ.symm 1) =
          s.1 (hQ.symm 1 + hQ.symm 1) :=
        (s.1.map_add (hQ.symm 1) (hQ.symm 1)).symm
      rw [hm, hc2, s.1.map_zero]
    · have h := congrArg (fun g : Q →+ Q => g (hQ.symm 1)) s.2
      simpa using h⟩
  invFun z := ⟨(zmod2Hom z.1 z.2.1).comp (hQ : Q →+ ZMod 2), by
    ext q
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    rcases zmod2_eq_zero_or_one (hQ q) with h | h
    · have hq0 : q = 0 := by
        have := congrArg hQ.symm h
        simpa using this
      subst hq0
      simp [zmod2Hom]
    · have hq1 : q = hQ.symm 1 := by
        have := congrArg hQ.symm h
        simpa using this
      subst hq1
      rw [show (hQ : Q →+ ZMod 2) (hQ.symm 1) = 1 from by simp]
      simp [zmod2Hom, z.2.2]⟩
  left_inv s := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro q
    rcases zmod2_eq_zero_or_one (hQ q) with h | h
    · have hq0 : q = 0 := by
        have := congrArg hQ.symm h
        simpa using this
      subst hq0
      simp
    · have hq1 : q = hQ.symm 1 := by
        have := congrArg hQ.symm h
        simpa using this
      subst hq1
      have hc2' : hQ.symm 1 + hQ.symm 1 = 0 := by
        apply hQ.injective
        rw [map_add, hQ.apply_symm_apply, map_zero]
        decide
      have hz : s.1 (hQ.symm 1) + s.1 (hQ.symm 1) = 0 := by
        have hm : s.1 (hQ.symm 1) + s.1 (hQ.symm 1) =
            s.1 (hQ.symm 1 + hQ.symm 1) :=
          (s.1.map_add (hQ.symm 1) (hQ.symm 1)).symm
        rw [hm, hc2', s.1.map_zero]
      change zmod2Hom (s.1 (hQ.symm 1)) hz ((hQ : Q →+ ZMod 2) (hQ.symm 1)) =
        s.1 (hQ.symm 1)
      rw [show (hQ : Q →+ ZMod 2) (hQ.symm 1) = 1 from by simp]
      simp [zmod2Hom]
  right_inv z := by
    apply Subtype.ext
    change zmod2Hom z.1 z.2.1 ((hQ : Q →+ ZMod 2) (hQ.symm 1)) = z.1
    rw [show (hQ : Q →+ ZMod 2) (hQ.symm 1) = 1 from by simp]
    simp [zmod2Hom]

/-- **Lemma 1.1, `Q ≅ C₂` clause** (paper wording): with `Q ≅ C₂`, sections
correspond bijectively to the involutions of `G` outside `N = ker π`. (When
`N = G` both sides are empty; otherwise surjectivity is automatic.) -/
noncomputable def sectionsC2EquivInvolutions {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ ZMod 2) :
    SectionSet π ≃ {z : G // z + z = 0 ∧ z ∉ π.ker} := by
  classical
  let c : Q := hQ.symm 1
  have hc0 : c ≠ 0 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := by
      have := congrArg hQ h
      simpa [c] using this
    exact zmod2_one_ne_zero h1
  let e1 : SectionSet π ≃ {z : G // z + z = 0 ∧ π z = c} := sectionsC2Equiv π hQ
  let e2 : {z : G // z + z = 0 ∧ π z = c} ≃ {z : G // z + z = 0 ∧ z ∉ π.ker} :=
    { toFun := fun z => ⟨z.1, z.2.1, by
        intro hmem
        have h0 : π z.1 = 0 := by simpa using hmem
        exact hc0 (by rw [← z.2.2]; exact h0)⟩
      invFun := fun z => ⟨z.1, z.2.1, by
        have hne : π z.1 ≠ 0 := by
          intro h0
          exact z.2.2 (by simpa using h0)
        have hne' : hQ (π z.1) ≠ 0 := by
          intro h
          apply hne
          apply hQ.injective
          rw [h, map_zero]
        rcases zmod2_eq_zero_or_one (hQ (π z.1)) with h | h
        · exact (hne' h).elim
        · have := congrArg hQ.symm h
          simpa [c] using this⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun z => Subtype.ext rfl }
  exact e1.trans e2

/-- A splitting of `π` forces `π` to be surjective. -/
theorem splits_implies_surjective {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (h : ∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q) :
    Function.Surjective π := by
  obtain ⟨s, hs⟩ := h
  intro q
  refine ⟨s q, ?_⟩
  have h' := congrArg (fun g : Q →+ Q => g q) hs
  simpa using h'

/-- **Proposition 3.2, "in particular" obstruction clause.** If `Q ≅ V₄`, `z ∈ G`
is a central involution with `π z ≠ 0`, and every involution of `G` has image in
`{0, π z}`, then `π` does not split.

This is the abstract form of the sentence in the proof of Proposition 3.2: the
obstruction is realised when every involution of `G` is `±I` or `±` a reflection
acting on `A_L` by `±1`. -/
theorem v4_not_splits_of_involutions {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ (ZMod 2 × ZMod 2)) (z : G) (hz : z + z = 0)
    (hzc : ∀ g : G, z + g = g + z) (hzπ : π z ≠ 0)
    (h : ∀ g : G, g + g = 0 → π g = 0 ∨ π g = π z) :
    ¬ ∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q := by
  intro hs
  obtain ⟨g, hg2, hg0, hgz⟩ := (v4_split_iff π hQ z hz hzc hzπ).mp hs
  rcases h g hg2 with h0 | hz'
  · exact hg0 h0
  · exact hgz hz'

/-- Proposition 3.2 in obstruction form: failure of splitting is equivalent to
every involution of `G` mapping into `{0, π z}`. -/
theorem v4_not_splits_iff {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ (ZMod 2 × ZMod 2)) (z : G) (hz : z + z = 0)
    (hzc : ∀ g : G, z + g = g + z) (hzπ : π z ≠ 0) :
    (¬ ∃ s : Q →+ G, π.comp s = AddMonoidHom.id Q) ↔
      ∀ g : G, g + g = 0 → π g = 0 ∨ π g = π z := by
  have h := v4_split_iff π hQ z hz hzc hzπ
  constructor
  · intro hns g hg
    by_contra hcon
    simp only [not_or] at hcon
    exact hns (h.mpr ⟨g, hg, hcon.1, hcon.2⟩)
  · intro hall hs
    exact v4_not_splits_of_involutions π hQ z hz hzc hzπ hall hs

/-- **Proposition 3.2, counting refinement.** Fix the basis
`c = hQ.symm (1,0)`, `d = hQ.symm (0,1)` of `Q ≅ V₄`. Sections of `π` are in
bijection with pairs `(h, k)` of commuting involutions of `G` with `π h = c` and
`π k = d`. -/
noncomputable def sectionsV4Equiv {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ (ZMod 2 × ZMod 2)) :
    SectionSet π ≃
      {p : G × G // p.1 + p.1 = 0 ∧ p.2 + p.2 = 0 ∧
        π p.1 = hQ.symm (1, 0) ∧ π p.2 = hQ.symm (0, 1) ∧
          p.1 + p.2 = p.2 + p.1} := by
  classical
  have hc' : (hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (1, 0)) = (1, 0) := by simp
  have hd' : (hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (0, 1)) = (0, 1) := by simp
  have hcd' : (hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (1, 1)) = (1, 1) := by simp
  have hc2 : hQ.symm (1, 0) + hQ.symm (1, 0) = 0 := by
    apply hQ.injective
    rw [map_add, hQ.apply_symm_apply, map_zero]
    decide
  have hd2 : hQ.symm (0, 1) + hQ.symm (0, 1) = 0 := by
    apply hQ.injective
    rw [map_add, hQ.apply_symm_apply, map_zero]
    decide
  have hcd : hQ.symm (1, 0) + hQ.symm (0, 1) = hQ.symm (1, 1) := by
    apply hQ.injective
    rw [map_add, hQ.apply_symm_apply, hQ.apply_symm_apply, hQ.apply_symm_apply]
    decide
  have hcd_comm : hQ.symm (1, 0) + hQ.symm (0, 1) = hQ.symm (0, 1) + hQ.symm (1, 0) := by
    apply hQ.injective
    simp only [map_add, hQ.apply_symm_apply]
    decide
  refine
    { toFun := fun s => ⟨(s.1 (hQ.symm (1, 0)), s.1 (hQ.symm (0, 1))), ?_⟩
      invFun := fun p => ?_
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨s, hs⟩ := s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hm : s (hQ.symm (1, 0)) + s (hQ.symm (1, 0)) =
          s (hQ.symm (1, 0) + hQ.symm (1, 0)) :=
        (s.map_add (hQ.symm (1, 0)) (hQ.symm (1, 0))).symm
      rw [hm, hc2, s.map_zero]
    · have hm : s (hQ.symm (0, 1)) + s (hQ.symm (0, 1)) =
          s (hQ.symm (0, 1) + hQ.symm (0, 1)) :=
        (s.map_add (hQ.symm (0, 1)) (hQ.symm (0, 1))).symm
      rw [hm, hd2, s.map_zero]
    · have h := congrArg (fun g : Q →+ Q => g (hQ.symm (1, 0))) hs
      simpa using h
    · have h := congrArg (fun g : Q →+ Q => g (hQ.symm (0, 1))) hs
      simpa using h
    · have hm : s (hQ.symm (1, 0)) + s (hQ.symm (0, 1)) =
          s (hQ.symm (1, 0) + hQ.symm (0, 1)) :=
        (s.map_add (hQ.symm (1, 0)) (hQ.symm (0, 1))).symm
      have hm' : s (hQ.symm (0, 1)) + s (hQ.symm (1, 0)) =
          s (hQ.symm (0, 1) + hQ.symm (1, 0)) :=
        (s.map_add (hQ.symm (0, 1)) (hQ.symm (1, 0))).symm
      rw [hm, hm', hcd_comm]
  · obtain ⟨⟨h, k⟩, hh, hk, hπh, hπk, hcomm⟩ := p
    refine ⟨(zmod2x2Hom h k hh hk hcomm).comp (hQ : Q →+ (ZMod 2 × ZMod 2)), ?_⟩
    ext q
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    rcases zmod2x2_ext (hQ q) with h0 | h10 | h01 | h11
    · have hq0 : q = 0 := by
        have := congrArg hQ.symm h0
        simpa using this
      subst hq0
      simp
    · have hqc : q = hQ.symm (1, 0) := by
        have := congrArg hQ.symm h10
        simpa using this
      subst hqc
      rw [hc', zmod2x2Hom_apply_10, hπh]
    · have hqd : q = hQ.symm (0, 1) := by
        have := congrArg hQ.symm h01
        simpa using this
      subst hqd
      rw [hd', zmod2x2Hom_apply_01, hπk]
    · have hqcd : q = hQ.symm (1, 1) := by
        have := congrArg hQ.symm h11
        simpa using this
      subst hqcd
      rw [hcd', zmod2x2Hom_apply_11, map_add, hπh, hπk, hcd]
  · intro s
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro q
    have hA : s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (1, 0)) = 0 := by
      have hm : s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (1, 0)) =
          s.1 (hQ.symm (1, 0) + hQ.symm (1, 0)) :=
        (s.1.map_add (hQ.symm (1, 0)) (hQ.symm (1, 0))).symm
      rw [hm, hc2, s.1.map_zero]
    have hB : s.1 (hQ.symm (0, 1)) + s.1 (hQ.symm (0, 1)) = 0 := by
      have hm : s.1 (hQ.symm (0, 1)) + s.1 (hQ.symm (0, 1)) =
          s.1 (hQ.symm (0, 1) + hQ.symm (0, 1)) :=
        (s.1.map_add (hQ.symm (0, 1)) (hQ.symm (0, 1))).symm
      rw [hm, hd2, s.1.map_zero]
    have hAB : s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (0, 1)) =
        s.1 (hQ.symm (0, 1)) + s.1 (hQ.symm (1, 0)) := by
      have hm : s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (0, 1)) =
          s.1 (hQ.symm (1, 0) + hQ.symm (0, 1)) :=
        (s.1.map_add (hQ.symm (1, 0)) (hQ.symm (0, 1))).symm
      have hm' : s.1 (hQ.symm (0, 1)) + s.1 (hQ.symm (1, 0)) =
          s.1 (hQ.symm (0, 1) + hQ.symm (1, 0)) :=
        (s.1.map_add (hQ.symm (0, 1)) (hQ.symm (1, 0))).symm
      rw [hm, hm', hcd_comm]
    rcases zmod2x2_ext (hQ q) with h0 | h10 | h01 | h11
    · have hq0 : q = 0 := by
        have := congrArg hQ.symm h0
        simpa using this
      subst hq0
      simp
    · have hqc : q = hQ.symm (1, 0) := by
        have := congrArg hQ.symm h10
        simpa using this
      subst hqc
      change zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB
        ((hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (1, 0))) = s.1 (hQ.symm (1, 0))
      rw [hc', zmod2x2Hom_apply_10]
    · have hqd : q = hQ.symm (0, 1) := by
        have := congrArg hQ.symm h01
        simpa using this
      subst hqd
      change zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB
        ((hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (0, 1))) = s.1 (hQ.symm (0, 1))
      rw [hd', zmod2x2Hom_apply_01]
    · have hqcd : q = hQ.symm (1, 1) := by
        have := congrArg hQ.symm h11
        simpa using this
      have hqsum : q = hQ.symm (1, 0) + hQ.symm (0, 1) := by
        rw [hqcd, ← hcd]
      have h11' : (hQ : Q →+ (ZMod 2 × ZMod 2)) q = (1, 1) := h11
      have hL : ((zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB).comp
          (hQ : Q →+ (ZMod 2 × ZMod 2))) q =
          s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (0, 1)) := by
        calc ((zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB).comp
              (hQ : Q →+ (ZMod 2 × ZMod 2))) q
            = zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB
                ((hQ : Q →+ (ZMod 2 × ZMod 2)) q) := rfl
          _ = zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB (1, 1) := by
              rw [h11']
          _ = s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (0, 1)) :=
              zmod2x2Hom_apply_11 _ _ _ _ _
      have hR : s.1 q = s.1 (hQ.symm (1, 0)) + s.1 (hQ.symm (0, 1)) := by
        rw [hqsum]
        exact s.1.map_add _ _
      change ((zmod2x2Hom (s.1 (hQ.symm (1, 0))) (s.1 (hQ.symm (0, 1))) hA hB hAB).comp
          (hQ : Q →+ (ZMod 2 × ZMod 2))) q = s.1 q
      rw [hL, hR]
  · intro p
    obtain ⟨⟨h, k⟩, hh, hk, hπh, hπk, hcomm⟩ := p
    apply Subtype.ext
    apply Prod.ext
    · change zmod2x2Hom h k hh hk hcomm
        ((hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (1, 0))) = h
      rw [hc', zmod2x2Hom_apply_10]
    · change zmod2x2Hom h k hh hk hcomm
        ((hQ : Q →+ (ZMod 2 × ZMod 2)) (hQ.symm (0, 1))) = k
      rw [hd', zmod2x2Hom_apply_01]

/-- Counting form of Lemma 1.1, `Q ≅ C₂` clause. -/
theorem card_sections_C2 {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ ZMod 2) :
    Nat.card (SectionSet π) =
      Nat.card {z : G // z + z = 0 ∧ π z = hQ.symm 1} :=
  Nat.card_congr (sectionsC2Equiv π hQ)

/-- Counting form of Proposition 3.2: sections are counted by commuting pairs of
involutions with the two prescribed images. -/
theorem card_sections_V4 {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hQ : Q ≃+ (ZMod 2 × ZMod 2)) :
    Nat.card (SectionSet π) =
      Nat.card {p : G × G // p.1 + p.1 = 0 ∧ p.2 + p.2 = 0 ∧
        π p.1 = hQ.symm (1, 0) ∧ π p.2 = hQ.symm (0, 1) ∧
          p.1 + p.2 = p.2 + p.1} :=
  Nat.card_congr (sectionsV4Equiv π hQ)

end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.splits_of_C2_strong
#print axioms PaperB.sectionsC2Equiv
#print axioms PaperB.sectionsC2EquivInvolutions
#print axioms PaperB.splits_implies_surjective
#print axioms PaperB.v4_not_splits_of_involutions
#print axioms PaperB.v4_not_splits_iff
#print axioms PaperB.sectionsV4Equiv
#print axioms PaperB.card_sections_C2
#print axioms PaperB.card_sections_V4
#print axioms PaperB.zmod2x2Hom_apply_zero
#print axioms PaperB.zmod2x2Hom_apply_10
#print axioms PaperB.zmod2x2Hom_apply_01
#print axioms PaperB.zmod2x2Hom_apply_11
#print axioms PaperB.IsQuadQZ.neg_apply
#print axioms PaperB.negAut_eq_zero_iff
#print axioms PaperB.neg_mem_QAut
#print axioms PaperB.QAut.neg_ne_zero
#print axioms PaperB.splits_of_C2
#print axioms PaperB.v4_split_iff
