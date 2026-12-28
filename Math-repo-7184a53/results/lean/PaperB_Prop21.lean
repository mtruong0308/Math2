import Mathlib

/-!
# Paper B, Proposition 2.1 (full-root structural criterion)

Self-contained formalisation of Proposition 2.1 of `splitting-autlift.tex`.
-/

noncomputable section

open scoped Classical

namespace PaperBProp21

variable {n : ℕ}

/-- The ambient rational vector space `ℚ^n` of the lattice. -/
abbrev V (n : ℕ) := Fin n → ℚ

/-- A lattice `L ≤ V` is integral and even for the symmetric bilinear form `b`. -/
structure IsEvenLattice (b : V n →ₗ[ℚ] V n →ₗ[ℚ] ℚ) (L : AddSubgroup (V n)) : Prop where
  integral : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, b x y = (m : ℚ)
  even : ∀ x ∈ L, ∃ m : ℤ, b x x = 2 * (m : ℚ)

/-- Positive definiteness of `b`. -/
def IsPosDef (b : V n →ₗ[ℚ] V n →ₗ[ℚ] ℚ) : Prop := ∀ x : V n, x ≠ 0 → 0 < b x x

variable (b : V n →ₗ[ℚ] V n →ₗ[ℚ] ℚ)

/-- The roots of `L`: vectors of squared length `2` inside `L`. -/
def IsRoot (L : AddSubgroup (V n)) (r : V n) : Prop := r ∈ L ∧ b r r = 2

/-- The full root lattice `R(L)`: the ℤ-span of all roots of `L`. -/
def rootLat (L : AddSubgroup (V n)) : AddSubgroup (V n) :=
  AddSubgroup.closure {r : V n | IsRoot b L r}

lemma rootLat_le (L : AddSubgroup (V n)) : rootLat b L ≤ L := by
  rw [rootLat, AddSubgroup.closure_le]
  intro r hr
  exact hr.1

lemma isRoot_mem_rootLat {L : AddSubgroup (V n)} {r : V n} (hr : IsRoot b L r) :
    r ∈ rootLat b L :=
  AddSubgroup.subset_closure hr

/-- The dual lattice `L^∨ = {x ∈ V : b(x,L) ⊆ ℤ}`. -/
def dualLat (L : AddSubgroup (V n)) : AddSubgroup (V n) where
  carrier := {x : V n | ∀ y ∈ L, ∃ m : ℤ, b x y = (m : ℚ)}
  zero_mem' := by
    intro y _
    exact ⟨0, by simp⟩
  add_mem' := by
    intro x z hx hz y hy
    obtain ⟨m, hm⟩ := hx y hy
    obtain ⟨k, hk⟩ := hz y hy
    refine ⟨m + k, ?_⟩
    rw [map_add, LinearMap.add_apply, hm, hk]
    push_cast
    ring
  neg_mem' := by
    intro x hx y hy
    obtain ⟨m, hm⟩ := hx y hy
    refine ⟨-m, ?_⟩
    rw [map_neg, LinearMap.neg_apply, hm]
    push_cast
    ring

lemma le_dualLat {L : AddSubgroup (V n)} (hL : IsEvenLattice b L) : L ≤ dualLat b L :=
  fun x hx y hy => hL.integral x hx y hy

/-- The subgroup `L ⊂ L^∨` viewed inside `L^∨`. -/
def intSub (L : AddSubgroup (V n)) : AddSubgroup (dualLat b L) :=
  L.comap (dualLat b L).subtype

/-- The discriminant group `A_L = L^∨/L`. -/
abbrev AL (L : AddSubgroup (V n)) := dualLat b L ⧸ intSub b L

/-- The class of `x ∈ L^∨` in `A_L`. -/
def mkA {L : AddSubgroup (V n)} (x : V n) (hx : x ∈ dualLat b L) : AL b L :=
  QuotientAddGroup.mk (⟨x, hx⟩ : dualLat b L)

lemma mkA_eq_iff {L : AddSubgroup (V n)} (x : V n) (hx : x ∈ dualLat b L) (y : V n)
    (hy : y ∈ dualLat b L) : mkA b x hx = mkA b y hy ↔ x - y ∈ L := by
  constructor
  · intro h
    have h' : (⟨x, hx⟩ : dualLat b L) - ⟨y, hy⟩ ∈ intSub b L :=
      QuotientAddGroup.eq_iff_sub_mem.mp h
    exact h'
  · intro h
    exact QuotientAddGroup.eq_iff_sub_mem.mpr h

lemma mkA_add {L : AddSubgroup (V n)} (x y : V n) (hx : x ∈ dualLat b L)
    (hy : y ∈ dualLat b L) (hxy : x + y ∈ dualLat b L) :
    mkA b (x + y) hxy = mkA b x hx + mkA b y hy := by
  change QuotientAddGroup.mk (⟨x + y, hxy⟩ : dualLat b L) =
    QuotientAddGroup.mk (⟨x, hx⟩ : dualLat b L) +
      QuotientAddGroup.mk (⟨y, hy⟩ : dualLat b L)
  rw [← QuotientAddGroup.mk_add]
  congr 1

lemma mkA_zero {L : AddSubgroup (V n)} : mkA b 0 (dualLat b L).zero_mem = 0 := by
  change ((0 : dualLat b L) : AL b L) = 0
  exact QuotientAddGroup.mk_zero (N := intSub b L)

/-! ## Isometries of `V` preserving a lattice -/

/-- `f` is an isometry of `(V, b)`. -/
def IsBIsom (f : V n ≃ₗ[ℚ] V n) : Prop := ∀ x y : V n, b (f x) (f y) = b x y

lemma isBIsom_refl : IsBIsom b (LinearEquiv.refl ℚ (V n)) := by
  intro x y
  simp

lemma isBIsom_symm {f : V n ≃ₗ[ℚ] V n} (hf : IsBIsom b f) : IsBIsom b f⁻¹ := by
  intro x y
  have h := hf (f⁻¹ x) (f⁻¹ y)
  simpa using h.symm

lemma isBIsom_trans {f g : V n ≃ₗ[ℚ] V n} (hf : IsBIsom b f) (hg : IsBIsom b g) :
    IsBIsom b (f * g) := by
  intro x y
  simp only [LinearEquiv.mul_apply]
  rw [hf, hg]

/-- The orthogonal group `O(L)` of the lattice `L`, as a subgroup of `GL(V)`. -/
def OL (L : AddSubgroup (V n)) : Subgroup (V n ≃ₗ[ℚ] V n) where
  carrier := {f | IsBIsom b f ∧ ∀ x : V n, f x ∈ L ↔ x ∈ L}
  one_mem' := by
    refine ⟨isBIsom_refl b, ?_⟩
    intro x
    simp
  mul_mem' := by
    intro f g hf hg
    refine ⟨isBIsom_trans b hf.1 hg.1, ?_⟩
    intro x
    simp only [LinearEquiv.mul_apply]
    rw [hf.2, hg.2]
  inv_mem' := by
    intro f hf
    refine ⟨isBIsom_symm b hf.1, ?_⟩
    intro x
    have h := hf.2 (f⁻¹ x)
    simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h
    exact h.symm

@[simp] lemma OL_apply_mem {L : AddSubgroup (V n)} {f : OL b L} {x : V n} :
    f.1 x ∈ L ↔ x ∈ L := f.2.2 x

lemma OL_isBIsom {L : AddSubgroup (V n)} (f : OL b L) : IsBIsom b f.1 := f.2.1

/-- Every root of `L` is sent to a root by an isometry of `L`. -/
lemma OL_map_isRoot {L : AddSubgroup (V n)} (f : OL b L) {r : V n} (hr : IsRoot b L r) :
    IsRoot b L (f.1 r) := by
  refine ⟨(OL_apply_mem (f := f)).mpr hr.1, ?_⟩
  rw [f.2.1 r r, hr.2]

/-- An isometry preserving `L` maps the root lattice `R(L)` into itself. -/
lemma map_mem_rootLat {L : AddSubgroup (V n)} (f : V n ≃ₗ[ℚ] V n) (hf : IsBIsom b f)
    (hfmem : ∀ x : V n, f x ∈ L ↔ x ∈ L) :
    ∀ x ∈ rootLat b L, f x ∈ rootLat b L := by
  intro x hx
  let H : AddSubgroup (V n) :=
    { carrier := {y : V n | f y ∈ rootLat b L}
      zero_mem' := by
        change f 0 ∈ rootLat b L
        rw [map_zero]
        exact (rootLat b L).zero_mem
      add_mem' := by
        intro y z hy hz
        change f (y + z) ∈ rootLat b L
        rw [map_add]
        exact (rootLat b L).add_mem hy hz
      neg_mem' := by
        intro y hy
        change f (-y) ∈ rootLat b L
        rw [map_neg]
        exact (rootLat b L).neg_mem hy }
  have hle : rootLat b L ≤ H := by
    rw [rootLat, AddSubgroup.closure_le]
    intro r hr
    change f r ∈ rootLat b L
    refine isRoot_mem_rootLat b ?_
    exact ⟨(hfmem r).mpr hr.1, by rw [hf r r, hr.2]⟩
  exact hle hx

/-- An isometry of `L` maps the root lattice `R(L)` onto itself. -/
lemma OL_le_OL_rootLat (L : AddSubgroup (V n)) : OL b L ≤ OL b (rootLat b L) := by
  intro f hf
  obtain ⟨hfiso, hfmem⟩ := hf
  have hfinvmem : ∀ x : V n, f⁻¹ x ∈ L ↔ x ∈ L := by
    intro x
    have h := hfmem (f⁻¹ x)
    simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hmap := map_mem_rootLat b f hfiso hfmem
  have hinvmap := map_mem_rootLat b f⁻¹ (isBIsom_symm b hfiso) hfinvmem
  have hfR : ∀ x : V n, f x ∈ rootLat b L ↔ x ∈ rootLat b L := by
    intro x
    constructor
    · intro hfx
      have h := hinvmap (f x) hfx
      simpa using h
    · intro hx
      exact hmap x hx
  exact ⟨hfiso, hfR⟩

/-- The stabiliser `Stab_{O(R)}(H)`, written as the subgroup of `O(R)` preserving
`L` (equivalently preserving the glue `H = L/R ⊂ R^∨/R`). -/
def stabO (R L : AddSubgroup (V n)) : Subgroup (V n ≃ₗ[ℚ] V n) where
  carrier := {g | g ∈ OL b R ∧ ∀ x : V n, g x ∈ L ↔ x ∈ L}
  one_mem' := by
    refine ⟨(OL b R).one_mem, ?_⟩
    intro x
    simp
  mul_mem' := by
    intro f g hf hg
    refine ⟨(OL b R).mul_mem hf.1 hg.1, ?_⟩
    intro x
    simp only [LinearEquiv.mul_apply]
    rw [hf.2, hg.2]
  inv_mem' := by
    intro f hf
    refine ⟨(OL b R).inv_mem hf.1, ?_⟩
    intro x
    have h := hf.2 (f⁻¹ x)
    simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- Proposition 2.1, first display: `O(L) ≅ Stab_{O(R)}(H)` with `R = R(L)`. -/
theorem OL_eq_stabO (L : AddSubgroup (V n)) :
    OL b L = stabO b (rootLat b L) L := by
  ext f
  constructor
  · intro hf
    exact ⟨OL_le_OL_rootLat b L hf, hf.2⟩
  · intro hf
    exact ⟨hf.1.1, hf.2⟩

/-! ## The Weyl group, root reflections and the discriminant kernel -/

/-- An isometry preserving `L` maps `L^∨` into itself. -/
lemma mem_dualLat_map {L : AddSubgroup (V n)} (f : V n ≃ₗ[ℚ] V n) (hf : IsBIsom b f)
    (hfmem : ∀ x : V n, f x ∈ L ↔ x ∈ L) {x : V n} (hx : x ∈ dualLat b L) :
    f x ∈ dualLat b L := by
  intro y hy
  have hfy : f⁻¹ y ∈ L := by
    have h := hfmem (f⁻¹ y)
    simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h
    exact h.mp hy
  obtain ⟨m, hm⟩ := hx (f⁻¹ y) hfy
  refine ⟨m, ?_⟩
  have hfy' : f (f⁻¹ y) = y := by simp
  calc b (f x) y = b (f x) (f (f⁻¹ y)) := by rw [hfy']
    _ = b x (f⁻¹ y) := hf x (f⁻¹ y)
    _ = (m : ℚ) := hm

/-- The root reflection `s_r(x) = x - b(x,r) r` for a root `r` with `b r r = 2`. -/
def reflLin (r : V n) (hr : b r r = 2) : V n ≃ₗ[ℚ] V n where
  toFun := fun x => x - b x r • r
  invFun := fun x => x - b x r • r
  map_add' := by
    intro x y
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' := by
    intro c x
    simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub,
      smul_smul]
  left_inv := by
    intro x
    have hc : b (x - b x r • r) r = - b x r := by
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hr]
      ring
    change (x - b x r • r) - b (x - b x r • r) r • r = x
    rw [hc, neg_smul]
    abel
  right_inv := by
    intro x
    have hc : b (x - b x r • r) r = - b x r := by
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hr]
      ring
    change (x - b x r • r) - b (x - b x r • r) r • r = x
    rw [hc, neg_smul]
    abel

@[simp] lemma reflLin_apply (r : V n) (hr : b r r = 2) (x : V n) :
    reflLin b r hr x = x - b x r • r := rfl

lemma reflLin_isBIsom (hsymm : ∀ x y : V n, b x y = b y x) (r : V n) (hr : b r r = 2) :
    IsBIsom b (reflLin b r hr) := by
  intro x y
  rw [reflLin_apply, reflLin_apply]
  have hsym : b r y = b y r := hsymm r y
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym, hr]
  ring

lemma reflLin_mem {L : AddSubgroup (V n)} (hL : IsEvenLattice b L)
    {r : V n} (hr : b r r = 2) (hrL : r ∈ L) {x : V n} (hx : x ∈ L) :
    reflLin b r hr x ∈ L := by
  rw [reflLin_apply]
  obtain ⟨m, hm⟩ := hL.integral x hx r hrL
  have hmem : b x r • r ∈ L := by
    rw [hm, Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem hrL m
  exact L.sub_mem hx hmem

lemma reflLin_mem_OL (hsymm : ∀ x y : V n, b x y = b y x) {L : AddSubgroup (V n)}
    (hL : IsEvenLattice b L) {r : V n} (hr : b r r = 2) (hrL : r ∈ L) :
    reflLin b r hr ∈ OL b L := by
  refine ⟨reflLin_isBIsom b hsymm r hr, ?_⟩
  intro x
  constructor
  · intro hx
    have h := reflLin_mem b hL hr hrL hx
    have hinv : reflLin b r hr (reflLin b r hr x) = x := (reflLin b r hr).left_inv x
    rwa [hinv] at h
  · exact reflLin_mem b hL hr hrL

lemma isEvenLattice_of_le {L R : AddSubgroup (V n)} (hL : IsEvenLattice b L) (hRL : R ≤ L) :
    IsEvenLattice b R :=
  ⟨fun x hx y hy => hL.integral x (hRL hx) y (hRL hy),
   fun x hx => hL.even x (hRL hx)⟩

/-- The set of root reflections in `R`. -/
def reflSet (R : AddSubgroup (V n)) : Set (V n ≃ₗ[ℚ] V n) :=
  {g | ∃ r ∈ R, ∃ hr : b r r = 2, g = reflLin b r hr}

/-- The Weyl group `W(R)` generated by all root reflections in `R`. -/
def WR (R : AddSubgroup (V n)) : Subgroup (V n ≃ₗ[ℚ] V n) :=
  Subgroup.closure (reflSet b R)

lemma reflSet_mem_WR {R : AddSubgroup (V n)} {r : V n} (hrR : r ∈ R) (hr : b r r = 2) :
    reflLin b r hr ∈ WR b R :=
  Subgroup.subset_closure ⟨r, hrR, hr, rfl⟩

lemma WR_le_OL (hsymm : ∀ x y : V n, b x y = b y x) {L : AddSubgroup (V n)}
    (hL : IsEvenLattice b L) {R : AddSubgroup (V n)} (hRL : R ≤ L) :
    WR b R ≤ OL b L := by
  rw [WR, Subgroup.closure_le]
  rintro g ⟨r, hrR, hr, rfl⟩
  exact reflLin_mem_OL b hsymm hL hr (hRL hrR)

/-- The discriminant kernel `O_#(L) = ker(O(L) → Aut(A_L,q_L))`. -/
def Osh (L : AddSubgroup (V n)) : Subgroup (V n ≃ₗ[ℚ] V n) where
  carrier := {f | f ∈ OL b L ∧ ∀ x ∈ dualLat b L, f x - x ∈ L}
  one_mem' := by
    refine ⟨(OL b L).one_mem, ?_⟩
    intro x _
    simp
  mul_mem' := by
    intro f g hf hg
    refine ⟨(OL b L).mul_mem hf.1 hg.1, ?_⟩
    intro x hx
    have hgx : g x ∈ dualLat b L := mem_dualLat_map b g hg.1.1 hg.1.2 hx
    have h1 : g x - x ∈ L := hg.2 x hx
    have h2 : f (g x) - g x ∈ L := hf.2 (g x) hgx
    have hsum : f (g x) - x = (f (g x) - g x) + (g x - x) := by abel
    rw [LinearEquiv.mul_apply, hsum]
    exact L.add_mem h2 h1
  inv_mem' := by
    intro f hf
    refine ⟨(OL b L).inv_mem hf.1, ?_⟩
    intro x hx
    have hfinv : f⁻¹ ∈ OL b L := (OL b L).inv_mem hf.1
    have hmem : f⁻¹ x ∈ dualLat b L := mem_dualLat_map b f⁻¹ hfinv.1 hfinv.2 hx
    have h := hf.2 (f⁻¹ x) hmem
    simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h
    have hneg := L.neg_mem h
    simpa [neg_sub] using hneg

/-- Proposition 2.1, second display: `W(R) ≤ O_#(L)`. -/
theorem WR_le_Osh (hsymm : ∀ x y : V n, b x y = b y x) {L : AddSubgroup (V n)}
    (hL : IsEvenLattice b L) :
    WR b (rootLat b L) ≤ Osh b L := by
  rw [WR, Subgroup.closure_le]
  rintro g ⟨r, hrR, hr, rfl⟩
  have hrL : r ∈ L := rootLat_le b L hrR
  refine ⟨reflLin_mem_OL b hsymm hL hr hrL, ?_⟩
  intro x hx
  rw [reflLin_apply]
  obtain ⟨m, hm⟩ := hx r hrL
  have hc : x - b x r • r - x = -(b x r • r) := by abel
  rw [hc]
  have hmem : b x r • r ∈ L := by
    rw [hm, Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem hrL m
  exact L.neg_mem hmem

/-! ## Normality of `W(R)` in `O(R)` and the quotient `Out(R)` -/

/-- Conjugation of a root reflection. -/
lemma conj_reflLin {g : V n ≃ₗ[ℚ] V n} (hg : IsBIsom b g) {r : V n} (hr : b r r = 2) :
    g * reflLin b r hr * g⁻¹ = reflLin b (g r) (by rw [hg r r, hr]) := by
  ext x
  have hb : b (g.symm x) r = b x (g r) := by
    have h := hg (g.symm x) r
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  simp only [LinearEquiv.mul_apply, LinearEquiv.coe_inv, reflLin_apply, map_sub, map_smul,
    LinearEquiv.apply_symm_apply]
  rw [hb]

lemma WR_conj_mem {R : AddSubgroup (V n)} {g f : V n ≃ₗ[ℚ] V n}
    (hg : g ∈ OL b R) (hf : f ∈ WR b R) :
    g * f * g⁻¹ ∈ WR b R := by
  refine Subgroup.closure_induction (p := fun f _ => g * f * g⁻¹ ∈ WR b R) ?_ ?_ ?_ ?_ hf
  · intro x hxmem
    obtain ⟨r, hrR, hr, rfl⟩ := hxmem
    rw [conj_reflLin b hg.1 hr]
    exact reflSet_mem_WR b (R := R) ((hg.2 r).mpr hrR) _
  · simp
  · intro x y hx hy hxP hyP
    have hxy : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [hxy]
    exact (WR b R).mul_mem hxP hyP
  · intro x hx hxP
    have hx' : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [hx']
    exact (WR b R).inv_mem hxP

/-- `W(R)` viewed as a subgroup of `O(R)`. -/
def NR (R : AddSubgroup (V n)) : Subgroup (OL b R) :=
  (WR b R).comap (OL b R).subtype

instance NR_normal (R : AddSubgroup (V n)) : (NR b R).Normal :=
  ⟨fun x hx g => by
    change (g : V n ≃ₗ[ℚ] V n) * (x : V n ≃ₗ[ℚ] V n) * (g : V n ≃ₗ[ℚ] V n)⁻¹ ∈ WR b R
    exact WR_conj_mem b g.2 hx⟩

/-- `Out(R) = Aut(R)/W(R) = O(R)/W(R)`. -/
abbrev OutR (R : AddSubgroup (V n)) := OL b R ⧸ NR b R

/-- The stabiliser `Stab_{O(R)}(H)`, as a subgroup of `O(R)`. -/
def StabR (R L : AddSubgroup (V n)) : Subgroup (OL b R) where
  carrier := {g | ∀ x : V n, (g : V n ≃ₗ[ℚ] V n) x ∈ L ↔ x ∈ L}
  one_mem' := by
    intro x
    change x ∈ L ↔ x ∈ L
    exact Iff.rfl
  mul_mem' := by
    intro f g hf hg x
    change f.1 (g.1 x) ∈ L ↔ x ∈ L
    rw [hf, hg]
  inv_mem' := by
    intro f hf x
    have h := hf (f.1⁻¹ x)
    have h2 : f.1 (f.1⁻¹ x) = x := LinearEquiv.apply_symm_apply f.1 x
    rw [h2] at h
    have hval : (f⁻¹ : OL b R).1 x = f.1⁻¹ x := rfl
    rw [hval]
    exact h.symm

/-- `Stab_{Out(R)}(H)`, the image of `Stab_{O(R)}(H)` in `Out(R)`. -/
abbrev StabOut (R L : AddSubgroup (V n)) : Subgroup (OutR b R) :=
  (StabR b R L).map (QuotientGroup.mk' (NR b R))

/-- Inclusion homomorphism between subgroups. -/
def inclHom {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) : H →* K where
  toFun x := ⟨x.1, h x.2⟩
  map_one' := by ext; rfl
  map_mul' := by intro x y; ext; rfl

/-- The natural map `O(L) → Out(R)` for `R = R(L)`. -/
def phiOut (L : AddSubgroup (V n)) :
    OL b L →* OutR b (rootLat b L) :=
  (QuotientGroup.mk' (NR b (rootLat b L))).comp (inclHom (OL_le_OL_rootLat b L))

lemma phiOut_range (L : AddSubgroup (V n)) :
    (phiOut b L).range = StabOut b (rootLat b L) L := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    refine Subgroup.mem_map.mpr ⟨inclHom (OL_le_OL_rootLat b L) f, ?_, rfl⟩
    intro y
    exact f.2.2 y
  · intro hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨g, hgS, rfl⟩ := hx
    refine ⟨⟨g.1, ⟨g.2.1, hgS⟩⟩, ?_⟩
    rfl

/-- The subgroup `W(R) ⊂ O(L)`. -/
def NL (L : AddSubgroup (V n)) : Subgroup (OL b L) :=
  (WR b (rootLat b L)).comap (OL b L).subtype

instance NL_normal (L : AddSubgroup (V n)) : (NL b L).Normal :=
  ⟨fun x hx g => by
    change (g : V n ≃ₗ[ℚ] V n) * (x : V n ≃ₗ[ℚ] V n) * (g : V n ≃ₗ[ℚ] V n)⁻¹ ∈
      WR b (rootLat b L)
    exact WR_conj_mem b (OL_le_OL_rootLat b L g.2) hx⟩

lemma phiOut_ker (hsymm : ∀ x y : V n, b x y = b y x) {L : AddSubgroup (V n)}
    (hL : IsEvenLattice b L) :
    (phiOut b L).ker = NL b L := by
  ext f
  rw [MonoidHom.mem_ker]
  show QuotientGroup.mk' (NR b (rootLat b L)) (inclHom (OL_le_OL_rootLat b L) f) = 1 ↔
    f.1 ∈ WR b (rootLat b L)
  have h1 : QuotientGroup.mk' (NR b (rootLat b L)) (inclHom (OL_le_OL_rootLat b L) f) = 1 ↔
      inclHom (OL_le_OL_rootLat b L) f ∈ NR b (rootLat b L) := by
    simpa using (QuotientGroup.eq_one_iff (N := NR b (rootLat b L))
      (x := inclHom (OL_le_OL_rootLat b L) f))
  rw [h1]
  rfl

/-- Proposition 2.1, third display: `O(L)/W(R) ≅ Stab_{Out(R)}(H)`. -/
noncomputable def quotientIso (hsymm : ∀ x y : V n, b x y = b y x)
    {L : AddSubgroup (V n)} (hL : IsEvenLattice b L) :
    (OL b L ⧸ NL b L) ≃* StabOut b (rootLat b L) L := by
  let φ : OL b L →* StabOut b (rootLat b L) L :=
    { toFun := fun f => ⟨(phiOut b L) f, by
        rw [← phiOut_range b L]
        exact MonoidHom.mem_range.mpr ⟨f, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        exact map_one (phiOut b L)
      map_mul' := by
        intro f g
        apply Subtype.ext
        exact map_mul (phiOut b L) f g }
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x.1 ∈ (phiOut b L).range := by
      rw [phiOut_range b L]
      exact x.2
    rw [MonoidHom.mem_range] at hx
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext hf⟩
  have hker : NL b L = φ.ker := by
    ext f
    rw [← phiOut_ker b hsymm hL]
    have hmem1 : f ∈ (phiOut b L).ker ↔ (phiOut b L) f = 1 := MonoidHom.mem_ker
    have hmem2 : f ∈ φ.ker ↔ φ f = 1 := MonoidHom.mem_ker
    rw [hmem1, hmem2]
    constructor
    · intro hf
      apply Subtype.ext
      exact hf
    · intro hf
      exact congrArg Subtype.val hf
  exact QuotientGroup.liftEquiv (N := NL b L) (φ := φ) hsurj hker

/-- Proposition 2.1, first three displays, packaged. -/
theorem prop_2_1_structural (hsymm : ∀ x y : V n, b x y = b y x)
    {L : AddSubgroup (V n)} (hL : IsEvenLattice b L) :
    OL b L = stabO b (rootLat b L) L ∧
    WR b (rootLat b L) ≤ Osh b L ∧
    Nonempty ((OL b L ⧸ NL b L) ≃* StabOut b (rootLat b L) L) :=
  ⟨OL_eq_stabO b L, WR_le_Osh b hsymm hL, ⟨quotientIso b hsymm hL⟩⟩

/-! ## The discriminant quadratic form `q_L` and `Q = Aut(A_L, q_L)` -/

/-- The rational circle `ℚ/ℤ`. -/
abbrev QZ : Type := AddCircle (1 : ℚ)

lemma intCast_eq_zero_addCircle (m : ℤ) : ((m : ℚ) : QZ) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

lemma addCircle_eq_of_sub_int {a c : ℚ} (m : ℤ) (h : a - c = (m : ℚ)) :
    (a : QZ) = (c : QZ) := by
  have h0 : ((a - c : ℚ) : QZ) = 0 := by
    rw [h]
    exact intCast_eq_zero_addCircle m
  rwa [AddCircle.coe_sub, sub_eq_zero] at h0

/-- The discriminant quadratic form `q_L(a) = x²/2 mod 1` on `A_L = L∨/L`. -/
def qL {L : AddSubgroup (V n)} (hsymm : ∀ x y : V n, b x y = b y x)
    (hL : IsEvenLattice b L) : AL b L → QZ :=
  Quotient.lift (fun x : dualLat b L => ((b x.1 x.1 / 2 : ℚ) : QZ)) (by
    intro x y hxy
    have hxy' : -x + y ∈ intSub b L := QuotientAddGroup.leftRel_apply.mp hxy
    have hmem : y.1 - x.1 ∈ L := by
      have h : (-x + y).1 ∈ L := hxy'
      have hval : (-x + y).1 = -(x.1) + y.1 := rfl
      rw [hval] at h
      have h' : -(x.1) + y.1 = y.1 - x.1 := by abel
      rwa [h'] at h
    obtain ⟨m, hm⟩ := x.2 (y.1 - x.1) hmem
    obtain ⟨k, hk⟩ := hL.even (y.1 - x.1) hmem
    have hyx : y.1 = x.1 + (y.1 - x.1) := by abel
    have hbb : b y.1 y.1 =
        b x.1 x.1 + 2 * b x.1 (y.1 - x.1) + b (y.1 - x.1) (y.1 - x.1) := by
      calc b y.1 y.1 = b (x.1 + (y.1 - x.1)) (x.1 + (y.1 - x.1)) := by rw [← hyx]
        _ = b x.1 x.1 + 2 * b x.1 (y.1 - x.1) + b (y.1 - x.1) (y.1 - x.1) := by
              simp only [map_add, LinearMap.add_apply]
              rw [hsymm (y.1 - x.1) x.1]
              ring
    apply addCircle_eq_of_sub_int (-(m + k))
    rw [hbb, hm, hk]
    push_cast
    ring)

@[simp] lemma qL_mk {L : AddSubgroup (V n)} (hsymm : ∀ x y : V n, b x y = b y x)
    (hL : IsEvenLattice b L) (x : dualLat b L) :
    qL b hsymm hL (QuotientAddGroup.mk x) = ((b x.1 x.1 / 2 : ℚ) : QZ) := rfl

/-- An additive automorphism preserving the discriminant form `q`. -/
def IsQIsometry {A : Type*} [AddCommGroup A] (q : A → QZ) (e : AddAut A) : Prop :=
  ∀ x, q (e x) = q x

/-- `Q = Aut(A_L, q_L)` as an additive subgroup of `AddAut A_L`. -/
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
    have h := he ((AddEquiv.symm e) x)
    rw [h2] at h
    simp only [AddAut.neg_apply]
    exact h.symm

/-! ## The natural map `O(L) → Aut(A_L,q_L)` -/

def actDualHom {L : AddSubgroup (V n)} (f : OL b L) : dualLat b L →+ dualLat b L where
  toFun x := ⟨f.1 x.1, mem_dualLat_map b f.1 f.2.1 f.2.2 x.2⟩
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

def actALHom {L : AddSubgroup (V n)} (f : OL b L) : AL b L →+ AL b L :=
  QuotientAddGroup.map (N := intSub b L) (M := intSub b L) (actDualHom b f) (by
    intro x hx
    change f.1 x.1 ∈ L
    exact (f.2.2 x.1).mpr hx)

lemma actALHom_mk {L : AddSubgroup (V n)} (f : OL b L) (x : dualLat b L) :
    actALHom b f (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (actDualHom b f x) := by
  rw [actALHom, QuotientAddGroup.map_mk]

def actALEquiv {L : AddSubgroup (V n)} (f : OL b L) : AddAut (AL b L) where
  toFun := actALHom b f
  invFun := actALHom b f⁻¹
  left_inv := by
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      rw [actALHom_mk, actALHom_mk]
      congr 1
      ext i
      simp [actDualHom]
  right_inv := by
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      rw [actALHom_mk, actALHom_mk]
      congr 1
      ext i
      simp [actDualHom]
  map_add' := map_add (actALHom b f)

/-- The action of `O(L)` on `A_L`, as an additive automorphism. -/
def piA {L : AddSubgroup (V n)} (f : OL b L) : AddAut (AL b L) := actALEquiv b f

@[simp] lemma piA_apply_mk {L : AddSubgroup (V n)} (f : OL b L) (x : dualLat b L) :
    piA b f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (actDualHom b f x) :=
  actALHom_mk b f x

lemma piA_mkA {L : AddSubgroup (V n)} (f : OL b L) {x : V n} (hx : x ∈ dualLat b L) :
    piA b f (mkA b x hx) =
      mkA b (f.1 x) (mem_dualLat_map b f.1 f.2.1 f.2.2 hx) := by
  change actALHom b f (QuotientAddGroup.mk (⟨x, hx⟩ : dualLat b L)) =
    QuotientAddGroup.mk (⟨f.1 x, mem_dualLat_map b f.1 f.2.1 f.2.2 hx⟩ : dualLat b L)
  rw [actALHom_mk]
  rfl

lemma piA_one {L : AddSubgroup (V n)} : piA b (1 : OL b L) = 0 := by
  ext a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    simp [piA_apply_mk, actDualHom]

lemma piA_mul {L : AddSubgroup (V n)} (f g : OL b L) :
    piA b (f * g) = piA b f + piA b g := by
  ext a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    rw [piA_apply_mk, AddAut.add_apply, piA_apply_mk, piA_apply_mk]
    congr 1

lemma piA_mem_QAut {L : AddSubgroup (V n)} (hsymm : ∀ x y : V n, b x y = b y x)
    (hL : IsEvenLattice b L) (f : OL b L) : piA b f ∈ QAut (qL b hsymm hL) := by
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    rw [piA_apply_mk, qL_mk, qL_mk]
    simp only [actDualHom]
    exact congrArg (fun t : ℚ => ((t / 2 : ℚ) : QZ)) (f.2.1 x.1 x.1)

lemma piA_eq_zero_of_mem_Osh {L : AddSubgroup (V n)} (f : OL b L) (hf : f.1 ∈ Osh b L) :
    piA b f = 0 := by
  ext a
  simp only [AddAut.zero_apply]
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    rw [piA_apply_mk]
    change mkA b (f.1 x.1) (mem_dualLat_map b f.1 f.2.1 f.2.2 x.2) = mkA b x.1 x.2
    exact (mkA_eq_iff b (f.1 x.1) _ x.1 x.2).mpr (hf.2 x.1 x.2)

/-! ## The glue subgroup `H = L/R ⊂ A_R = R^∨/R` -/

/-- The glue subgroup `H = L/R` inside `A_R = R^∨/R`. -/
def Hsub (R L : AddSubgroup (V n)) : AddSubgroup (AL b R) :=
  (L.comap (dualLat b R).subtype).map (QuotientAddGroup.mk' (intSub b R))

lemma mk_mem_Hsub_iff {R L : AddSubgroup (V n)} (hRL : R ≤ L) {x : dualLat b R} :
    QuotientAddGroup.mk x ∈ Hsub b R L ↔ x.1 ∈ L := by
  constructor
  · intro hx
    rw [Hsub, AddSubgroup.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hrel : y - x ∈ intSub b R := QuotientAddGroup.eq_iff_sub_mem.mp hyx
    have hyL : y.1 ∈ L := hy
    have hmem : y.1 - x.1 ∈ L := by
      have hR : ((y - x : dualLat b R) : V n) ∈ R := hrel
      have hRL' := hRL hR
      simpa using hRL'
    have hsub : y.1 - (y.1 - x.1) ∈ L := L.sub_mem hyL hmem
    have h' : y.1 - (y.1 - x.1) = x.1 := by abel
    rwa [h'] at hsub
  · intro hx
    refine AddSubgroup.mem_map.mpr ⟨⟨x.1, x.2⟩, ?_, rfl⟩
    exact hx

lemma mem_stabO_iff_stabilizes_Hsub {R L : AddSubgroup (V n)}
    (hint : IsEvenLattice b L) (hRL : R ≤ L) (g : OL b R) :
    g.1 ∈ stabO b R L ↔
      ∀ a : AL b R, a ∈ Hsub b R L ↔ piA b g a ∈ Hsub b R L := by
  have hLle : L ≤ dualLat b R := by
    intro x hx y hy
    exact hint.integral x hx y (hRL hy)
  constructor
  · intro hstab a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      rw [mk_mem_Hsub_iff b hRL, piA_apply_mk, mk_mem_Hsub_iff b hRL]
      change x.1 ∈ L ↔ g.1 x.1 ∈ L
      exact (hstab.2 x.1).symm
  · intro hH
    have hmem_iff : ∀ x (hx : x ∈ dualLat b R), x ∈ L ↔ g.1 x ∈ L := by
      intro x hxmem
      have h := hH (QuotientAddGroup.mk ⟨x, hxmem⟩)
      rw [mk_mem_Hsub_iff b hRL] at h
      have h' : (piA b g (QuotientAddGroup.mk (⟨x, hxmem⟩ : dualLat b R))) ∈
          Hsub b R L ↔ g.1 x ∈ L := by
        rw [piA_apply_mk]
        have hval : actDualHom b g (⟨x, hxmem⟩ : dualLat b R) =
            ⟨g.1 x, mem_dualLat_map b g.1 g.2.1 g.2.2 hxmem⟩ := by
          ext i
          rfl
        rw [hval, mk_mem_Hsub_iff b hRL]
      exact h.trans h'
    refine ⟨g.2, ?_⟩
    intro x
    constructor
    · intro hgx
      by_contra hx
      by_cases hxmem : x ∈ dualLat b R
      · exact hx ((hmem_iff x hxmem).mpr hgx)
      · have hgxmem : g.1 x ∈ dualLat b R := hLle hgx
        have hmem' : (g⁻¹).1 (g.1 x) ∈ dualLat b R :=
          mem_dualLat_map b (g⁻¹).1 (g⁻¹).2.1 (g⁻¹).2.2 hgxmem
        have hval : (g⁻¹).1 (g.1 x) = x := by
          change (g.1)⁻¹ (g.1 x) = x
          exact LinearEquiv.symm_apply_apply g.1 x
        rw [hval] at hmem'
        exact hxmem hmem'
    · intro hx
      exact (hmem_iff x (hLle hx)).mp hx

/-! ## The natural map `O(L) → Aut(A_L,q_L)` -/

/-- `π : O(L) → Q` is surjective. -/
def PiSurjective {L : AddSubgroup (V n)} (hsymm : ∀ x y : V n, b x y = b y x)
    (hL : IsEvenLattice b L) : Prop :=
  ∀ e : AddAut (AL b L), e ∈ QAut (qL b hsymm hL) → ∃ f : OL b L, piA b f = e

/-- The extension `1 → O_#(L) → O(L) → Q → 1` splits. -/
def Splits {L : AddSubgroup (V n)} (hsymm : ∀ x y : V n, b x y = b y x)
    (hL : IsEvenLattice b L) : Prop :=
  ∃ s : QAut (qL b hsymm hL) → OL b L,
    (∀ e : QAut (qL b hsymm hL), piA b (s e) = e.1) ∧
    (∀ e1 e2 : QAut (qL b hsymm hL), s (e1 + e2) = s e1 * s e2)

/-- Proposition 2.1, final clause (lattice form). -/
theorem prop_2_1_final (hsymm : ∀ x y : V n, b x y = b y x) {L : AddSubgroup (V n)}
    (hL : IsEvenLattice b L) (_hpd : IsPosDef b) (τ : OL b L) (hτ2 : τ * τ = 1)
    (hgen : ∀ g : OL b L,
      g.1 ∈ WR b (rootLat b L) ∨ g.1 * τ.1 ∈ WR b (rootLat b L))
    (hnontriv : ∃ x : V n, ∃ hx : x ∈ dualLat b L, τ.1 x - x ∉ L) :
    Osh b L = WR b (rootLat b L) ∧
    (∀ f : OL b L, piA b f = 0 ∨ piA b f = piA b τ) ∧
    ((∀ e ∈ QAut (qL b hsymm hL), e = 0 ∨ e = piA b τ) →
      PiSurjective b hsymm hL ∧ Splits b hsymm hL) := by
  have hWle : WR b (rootLat b L) ≤ Osh b L := WR_le_Osh b hsymm hL
  have hτ2' : τ.1 * τ.1 = 1 := congrArg Subtype.val hτ2
  have hOshW : Osh b L ≤ WR b (rootLat b L) := by
    intro f hf
    let F : OL b L := ⟨f, hf.1⟩
    rcases hgen F with hW | hW
    · exact hW
    · exfalso
      have hW' : f * τ.1 ∈ WR b (rootLat b L) := hW
      have hFτ : f * τ.1 ∈ Osh b L := hWle hW'
      have hfinv : f⁻¹ ∈ Osh b L := (Osh b L).inv_mem hf
      have hτOsh : τ.1 ∈ Osh b L := by
        have h : f⁻¹ * (f * τ.1) = τ.1 := by group
        rw [← h]
        exact (Osh b L).mul_mem hfinv hFτ
      obtain ⟨x, hx, hcon⟩ := hnontriv
      exact hcon (hτOsh.2 x hx)
  have hEq : Osh b L = WR b (rootLat b L) := le_antisymm hOshW hWle
  refine ⟨hEq, ?_, ?_⟩
  · intro f
    rcases hgen f with hW | hW
    · left
      exact piA_eq_zero_of_mem_Osh b f (hWle hW)
    · right
      let w : OL b L :=
        ⟨f.1 * τ.1, WR_le_OL b hsymm hL (rootLat_le b L) hW⟩
      have hfw : f = w * τ := by
        apply Subtype.ext
        change f.1 = (f.1 * τ.1) * τ.1
        rw [mul_assoc, hτ2', mul_one]
      rw [hfw, piA_mul, piA_eq_zero_of_mem_Osh b w (hWle hW), zero_add]
  · intro hQ
    have hpiτ : piA b τ ∈ QAut (qL b hsymm hL) := piA_mem_QAut b hsymm hL τ
    have hpiτ_ne : piA b τ ≠ 0 := by
      intro h0
      obtain ⟨x, hx, hcon⟩ := hnontriv
      have hx0 : piA b τ (mkA b x hx) = mkA b x hx := by
        rw [h0]
        rfl
      rw [piA_mkA b τ hx] at hx0
      have hmem : τ.1 x - x ∈ L :=
        (mkA_eq_iff b (τ.1 x) (mem_dualLat_map b τ.1 τ.2.1 τ.2.2 hx) x hx).mp hx0
      exact hcon hmem
    let qτ : QAut (qL b hsymm hL) := ⟨piA b τ, hpiτ⟩
    have hqτ_val : qτ.1 = piA b τ := rfl
    have hqτ_ne : qτ.1 ≠ 0 := hpiτ_ne
    constructor
    · intro e he
      rcases hQ e he with h0 | hτ
      · exact ⟨1, by rw [piA_one, h0]⟩
      · exact ⟨τ, hτ.symm⟩
    · classical
      let s : QAut (qL b hsymm hL) → OL b L :=
        fun e => if (e.1 = 0) then 1 else τ
      have hs0 : s 0 = 1 := by
        dsimp only [s]
        exact if_pos rfl
      have hsτ : s qτ = τ := by
        dsimp only [s]
        exact if_neg hqτ_ne
      refine ⟨s, ?_, ?_⟩
      · intro e
        by_cases h0 : e.1 = 0
        · have hs : s e = 1 := by
            dsimp only [s]
            exact if_pos h0
          rw [hs, piA_one]
          exact h0.symm
        · have heτ : e.1 = piA b τ := (hQ e.1 e.2).resolve_left h0
          have hs : s e = τ := by
            dsimp only [s]
            exact if_neg h0
          rw [hs]
          exact heτ.symm
      · intro e1 e2
        by_cases h1 : e1.1 = 0 <;> by_cases h2 : e2.1 = 0
        · have h1e : e1 = 0 := Subtype.ext h1
          have h2e : e2 = 0 := Subtype.ext h2
          have hsum : e1 + e2 = 0 := by rw [h1e, h2e]; simp
          rw [hsum, h1e, h2e, hs0]
          simp
        · have h2τ : e2.1 = piA b τ := (hQ e2.1 e2.2).resolve_left h2
          have h1e : e1 = 0 := Subtype.ext h1
          have h2e : e2 = qτ := Subtype.ext h2τ
          have hsum : e1 + e2 = qτ := by rw [h1e, h2e]; simp
          rw [hsum, h1e, h2e, hs0, hsτ]
          simp
        · have h1τ : e1.1 = piA b τ := (hQ e1.1 e1.2).resolve_left h1
          have h1e : e1 = qτ := Subtype.ext h1τ
          have h2e : e2 = 0 := Subtype.ext h2
          have hsum : e1 + e2 = qτ := by rw [h1e, h2e]; simp
          rw [hsum, h1e, h2e, hs0, hsτ]
          simp
        · have h1τ : e1.1 = piA b τ := (hQ e1.1 e1.2).resolve_left h1
          have h2τ : e2.1 = piA b τ := (hQ e2.1 e2.2).resolve_left h2
          have h1e : e1 = qτ := Subtype.ext h1τ
          have h2e : e2 = qτ := Subtype.ext h2τ
          have hsum : e1 + e2 = 0 := by
            rw [h1e, h2e]
            apply Subtype.ext
            change piA b τ + piA b τ = 0
            have hh : piA b τ + piA b τ = piA b (τ * τ) := by rw [piA_mul]
            rw [hh, hτ2, piA_one]
          rw [hsum, h1e, h2e, hs0, hsτ, hτ2]

end PaperBProp21

#print axioms PaperBProp21.OL_eq_stabO
#print axioms PaperBProp21.WR_le_Osh
#print axioms PaperBProp21.quotientIso
#print axioms PaperBProp21.mem_stabO_iff_stabilizes_Hsub
#print axioms PaperBProp21.prop_2_1_structural
#print axioms PaperBProp21.prop_2_1_final
