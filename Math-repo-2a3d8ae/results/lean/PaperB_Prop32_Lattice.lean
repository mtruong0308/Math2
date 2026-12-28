import Mathlib

/-
  Paper B ("Splitting the Aut-lift for even lattices"), §1 Preliminaries —
  core lattice and discriminant-form definitions.

  Formalises:
  * even integral lattice `L` in a ℤ-basis (`EvenLattice`), with bilinear form `b = bilinZ`
    and its ℚ-extension `bilinQ` on `L ⊗ ℚ = VQ`;
  * the dual lattice `L^∨ = dualLattice`, the lattice `L ⊆ L^∨` (`intLattice`),
    and the discriminant group `A_L = L^∨ / L` (`A`);
  * the discriminant quadratic form `q_L : A_L → ℚ/ℤ`, `q_L(x) = x²/2 mod 1`
    (`discForm`), its polar form (`polar`), and the identities
    `q(x+y) = q(x) + q(y) + b(x,y)` (`discForm_add`, `discForm_polar_eq`) and
    biadditivity of `polar` (`polar_add_left`, `polar_add_right`, `polar_symm`,
    `polar_neg_left`, `polar_neg_right`).

  Not formalised here: non-degeneracy of the polar form, the orthogonal group
  `O(L)`, `Q = Aut(A_L, q_L)`, the homomorphism `π : O(L) → Q`, `O#(L) = ker π`,
  the exact sequence (1.1), the predicates `PiSurjective` / `Splits`, and the
  action of `-I` and of root reflections.
-/

set_option linter.unusedVariables false

open Matrix

namespace AutLiftCore

/-! ## Sums of a symmetric function over `Fin n × Fin n` are even off the diagonal -/

lemma sum_lt_swap {n : ℕ} (f : Fin n → Fin n → ℤ) (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0)
      = ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h : i < j
  · simp [h, hsym j i]
  · simp [h]

lemma even_sum_symm {n : ℕ} (f : Fin n → Fin n → ℤ) (hsym : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, Even (f i i)) : Even (∑ i, ∑ j, f i j) := by
  have hpart : ∀ i : Fin n,
      (∑ j : Fin n, f i j)
        = (∑ j : Fin n, if j = i then f i j else 0)
          + (∑ j : Fin n, if i < j then f i j else 0)
          + (∑ j : Fin n, if j < i then f i j else 0) := by
    intro i
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j
    rcases lt_trichotomy j i with h | h | h
    · have h' : ¬ i < j := lt_asymm h
      simp [h, ne_of_lt h, h']
    · subst h; simp
    · have h' : ¬ j < i := lt_asymm h
      simp [h, ne_of_gt h, h']
  have hdiagsum : (∑ i : Fin n, ∑ j : Fin n, if j = i then f i j else 0)
      = ∑ i : Fin n, f i i := by
    apply Finset.sum_congr rfl; intro i _
    simp
  rw [Finset.sum_congr rfl (fun i _ => hpart i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    hdiagsum, sum_lt_swap f hsym]
  have h2 : ∀ i : Fin n, f i i = 2 * (f i i / 2) := by
    intro i; obtain ⟨k, hk⟩ := hdiag i; omega
  rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.mul_sum]
  refine ⟨∑ i, f i i / 2 + ∑ i, ∑ j : Fin n, if i < j then f i j else 0, ?_⟩
  ring

/-! ## Even lattices and their bilinear forms -/

/-- An even integral lattice in a fixed ℤ-basis: the Gram matrix `G` is symmetric,
has even diagonal entries, and is non-degenerate (`det G ≠ 0`). -/
structure EvenLattice where
  n : ℕ
  G : Matrix (Fin n) (Fin n) ℤ
  symm : G.IsSymm
  even_diag : ∀ i, Even (G i i)
  det_ne_zero : G.det ≠ 0

namespace EvenLattice

variable (L : EvenLattice)

/-- The underlying free ℤ-module. -/
abbrev LZ := Fin L.n → ℤ

/-- The ambient rational vector space `L ⊗ ℚ`. -/
abbrev VQ := Fin L.n → ℚ

/-- The Gram matrix viewed over ℚ. -/
def GQ : Matrix (Fin L.n) (Fin L.n) ℚ := L.G.map (Int.castRingHom ℚ)

/-- The bilinear form over ℤ, `b(x,y) = xᵀ G y`. -/
def bilinZ : L.LZ →ₗ[ℤ] L.LZ →ₗ[ℤ] ℤ := Matrix.toBilin' L.G

/-- The bilinear form over ℚ, extended from `bilinZ`. -/
def bilinQ : L.VQ →ₗ[ℚ] L.VQ →ₗ[ℚ] ℚ := Matrix.toBilin' L.GQ

@[simp] lemma bilinZ_apply (x y : L.LZ) :
    L.bilinZ x y = ∑ i, ∑ j, x i * L.G i j * y j := by
  simp [bilinZ, Matrix.toBilin'_apply]

@[simp] lemma bilinQ_apply (x y : L.VQ) :
    L.bilinQ x y = ∑ i, ∑ j, x i * (L.G i j : ℚ) * y j := by
  simp [bilinQ, GQ, Matrix.toBilin'_apply]

lemma bilinQ_apply' (x y : L.VQ) : L.bilinQ x y = x ⬝ᵥ (L.GQ *ᵥ y) := by
  simpa [bilinQ] using Matrix.toBilin'_apply' L.GQ x y

lemma bilinZ_apply' (x y : L.LZ) : L.bilinZ x y = x ⬝ᵥ (L.G *ᵥ y) := by
  simpa [bilinZ] using Matrix.toBilin'_apply' L.G x y

lemma GQ_transpose : L.GQᵀ = L.GQ := by
  ext i j
  simp only [GQ, Matrix.transpose_apply, Matrix.map_apply]
  have h := congr_fun (congr_fun L.symm i) j
  simp only [Matrix.transpose_apply] at h
  rw [h]

lemma bilinQ_symm (x y : L.VQ) : L.bilinQ x y = L.bilinQ y x := by
  simp only [bilinQ_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have h : L.G j i = L.G i j := congr_fun (congr_fun L.symm i) j
  rw [h]; ring

lemma bilinZ_symm (x y : L.LZ) : L.bilinZ x y = L.bilinZ y x := by
  simp only [bilinZ_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have h : L.G j i = L.G i j := congr_fun (congr_fun L.symm i) j
  rw [h]; ring

/-- `b(x,x)` is even for every `x ∈ L`: the lattice is even. -/
lemma bilinZ_self_even (x : L.LZ) : Even (L.bilinZ x x) := by
  rw [bilinZ_apply]
  apply even_sum_symm (fun i j => x i * L.G i j * x j)
  · intro i j
    have h : L.G j i = L.G i j := congr_fun (congr_fun L.symm i) j
    rw [h]; ring
  · intro i
    obtain ⟨k, hk⟩ := L.even_diag i
    exact ⟨k * x i * x i, by rw [hk]; ring⟩

/-- The coercion `L ↪ L ⊗ ℚ`, `v ↦ v ⊗ 1`. -/
def ofInt : L.LZ → L.VQ := fun v i => (v i : ℚ)

@[simp] lemma ofInt_apply (v : L.LZ) (i : Fin L.n) : L.ofInt v i = (v i : ℚ) := rfl

lemma ofInt_add (v w : L.LZ) : L.ofInt (v + w) = L.ofInt v + L.ofInt w := by
  ext i; simp

lemma ofInt_zero : L.ofInt 0 = 0 := by ext i; simp

/-- Compatibility of the ℤ- and ℚ-valued forms on integral vectors. -/
lemma bilinQ_ofInt (v w : L.LZ) :
    L.bilinQ (L.ofInt v) (L.ofInt w) = (L.bilinZ v w : ℚ) := by
  simp only [bilinQ_apply, bilinZ_apply, ofInt_apply, Int.cast_sum, Int.cast_mul]

lemma bilinQ_ofInt_left (v : L.LZ) (y : L.VQ) :
    L.bilinQ (L.ofInt v) y = ∑ i, ∑ j, (v i : ℚ) * (L.G i j : ℚ) * y j := by
  simp [bilinQ_apply]

lemma bilinQ_ofInt_right (x : L.VQ) (w : L.LZ) :
    L.bilinQ x (L.ofInt w) = ∑ i, ∑ j, x i * (L.G i j : ℚ) * (w j : ℚ) := by
  simp [bilinQ_apply]

/-! ## The dual lattice, the lattice `L`, and the discriminant group -/

/-- `L^∨ = {x ∈ L ⊗ ℚ : b(x, L) ⊆ ℤ}`. -/
def dualLattice : AddSubgroup L.VQ where
  carrier := {x | ∀ y : L.LZ, ∃ m : ℤ, L.bilinQ x (L.ofInt y) = (m : ℚ)}
  zero_mem' := by
    intro y
    refine ⟨0, ?_⟩
    simp
  add_mem' := by
    intro x x' hx hx' y
    obtain ⟨m, hm⟩ := hx y
    obtain ⟨m', hm'⟩ := hx' y
    refine ⟨m + m', ?_⟩
    rw [map_add, LinearMap.add_apply, hm, hm', Int.cast_add]
  neg_mem' := by
    intro x hx y
    obtain ⟨m, hm⟩ := hx y
    refine ⟨-m, ?_⟩
    rw [map_neg, LinearMap.neg_apply, hm, Int.cast_neg]

/-- `L` viewed inside `L ⊗ ℚ`. -/
def intLattice : AddSubgroup L.VQ where
  carrier := {x | ∃ v : L.LZ, x = L.ofInt v}
  zero_mem' := ⟨0, by ext i; simp⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v + w, (L.ofInt_add v w).symm⟩
  neg_mem' := by
    intro x hx
    obtain ⟨v, rfl⟩ := hx
    refine ⟨-v, ?_⟩
    ext i; simp

lemma mem_dualLattice_iff (x : L.VQ) :
    x ∈ L.dualLattice ↔ ∀ y : L.LZ, ∃ m : ℤ, L.bilinQ x (L.ofInt y) = (m : ℚ) := Iff.rfl

lemma mem_intLattice_iff (x : L.VQ) :
    x ∈ L.intLattice ↔ ∃ v : L.LZ, x = L.ofInt v := Iff.rfl

/-- `L ⊆ L^∨`, because `b` is integral on `L`. -/
lemma intLattice_le_dualLattice : L.intLattice ≤ L.dualLattice := by
  intro x hx
  obtain ⟨v, rfl⟩ := hx
  intro y
  refine ⟨L.bilinZ v y, ?_⟩
  rw [L.bilinQ_ofInt]

/-- The image of `L` in `L^∨`. -/
def intSubgroup : AddSubgroup L.dualLattice :=
  L.intLattice.comap L.dualLattice.subtype

lemma mem_intSubgroup_iff (x : L.dualLattice) :
    x ∈ L.intSubgroup ↔ x.1 ∈ L.intLattice := Iff.rfl

/-- The discriminant group `A_L = L^∨ / L`. -/
abbrev A := L.dualLattice ⧸ L.intSubgroup

/-- The class in `A_L` of a vector `x ∈ L^∨`. -/
def mkA (x : L.dualLattice) : L.A := QuotientAddGroup.mk x

/-- The class in `A_L` of a rational vector lying in `L^∨`. -/
def classOf (x : L.VQ) (hx : x ∈ L.dualLattice) : L.A :=
  QuotientAddGroup.mk ⟨x, hx⟩

lemma classOf_eq_mkA (x : L.VQ) (hx : x ∈ L.dualLattice) :
    L.classOf x hx = L.mkA ⟨x, hx⟩ := rfl

lemma mkA_eq_iff (x y : L.dualLattice) :
    L.mkA x = L.mkA y ↔ x - y ∈ L.intSubgroup := by
  exact QuotientAddGroup.eq_iff_sub_mem

lemma classOf_eq_iff (x y : L.VQ) (hx : x ∈ L.dualLattice) (hy : y ∈ L.dualLattice) :
    L.classOf x hx = L.classOf y hy ↔ x - y ∈ L.intLattice := by
  constructor
  · intro h
    have h' := (QuotientAddGroup.eq_iff_sub_mem).mp h
    exact (mem_intSubgroup_iff L _).mp h'
  · intro h
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact (mem_intSubgroup_iff L _).mpr h

/-- `L` maps to `0` in `A_L`. -/
lemma classOf_ofInt (v : L.LZ) (hv : L.ofInt v ∈ L.dualLattice := L.intLattice_le_dualLattice ⟨v, rfl⟩) :
    L.classOf (L.ofInt v) hv = 0 := by
  show (QuotientAddGroup.mk (⟨L.ofInt v, hv⟩ : L.dualLattice) : L.A) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨v, rfl⟩

lemma classOf_zero : L.classOf 0 L.dualLattice.zero_mem = 0 := by
  show (QuotientAddGroup.mk (⟨0, L.dualLattice.zero_mem⟩ : L.dualLattice) : L.A) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact L.intLattice.zero_mem

lemma classOf_add (x y : L.VQ) (hx : x ∈ L.dualLattice) (hy : y ∈ L.dualLattice) :
    L.classOf (x + y) (L.dualLattice.add_mem hx hy) = L.classOf x hx + L.classOf y hy := by
  rfl

end EvenLattice

end AutLiftCore

namespace AutLiftCore

namespace EvenLattice

variable (L : EvenLattice)

/-! ## The discriminant quadratic form `q_L` and its polar form -/

/-- The `ℚ/ℤ`-valued quadratic form on the ambient space, `x ↦ x²/2 mod 1`. -/
def qQ (L : EvenLattice) (x : L.VQ) : AddCircle (1 : ℚ) :=
  ((L.bilinQ x x / 2 : ℚ) : AddCircle (1 : ℚ))

/-- The same on `L^∨`, before descending to `A_L`. -/
def qD (x : L.dualLattice) : AddCircle (1 : ℚ) := L.qQ x.1

/-- The polar form on `L^∨`, before descending to `A_L`. -/
def polarQ (x y : L.VQ) : AddCircle (1 : ℚ) := ((L.bilinQ x y : ℚ) : AddCircle (1 : ℚ))

/-- The polar form on `L^∨`. -/
def polarD (x y : L.dualLattice) : AddCircle (1 : ℚ) := L.polarQ x.1 y.1

lemma intCast_eq_zero_addCircle (m : ℤ) : ((m : ℚ) : AddCircle (1 : ℚ)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

lemma addCircle_eq_of_sub_int {a b : ℚ} (m : ℤ) (h : a - b = (m : ℚ)) :
    (a : AddCircle (1 : ℚ)) = (b : AddCircle (1 : ℚ)) := by
  have h0 : ((a - b : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [h]; exact intCast_eq_zero_addCircle m
  rwa [AddCircle.coe_sub, sub_eq_zero] at h0

/-- The quadratic identity `q(x+y) = q(x) + q(y) + b(x,y)` on the ambient space. -/
lemma qQ_add (x y : L.VQ) :
    L.qQ (x + y) = L.qQ x + L.qQ y + L.polarQ x y := by
  have h : L.bilinQ (x + y) (x + y) = L.bilinQ x x + L.bilinQ y y + 2 * L.bilinQ x y := by
    simp only [map_add, LinearMap.add_apply]
    rw [L.bilinQ_symm x y]
    ring
  simp only [qQ, polarQ]
  rw [h, show (L.bilinQ x x + L.bilinQ y y + 2 * L.bilinQ x y) / 2
      = L.bilinQ x x / 2 + L.bilinQ y y / 2 + L.bilinQ x y by ring]
  rw [AddCircle.coe_add, AddCircle.coe_add]

lemma polarQ_add_left (x x' y : L.VQ) :
    L.polarQ (x + x') y = L.polarQ x y + L.polarQ x' y := by
  simp only [polarQ, map_add, LinearMap.add_apply, AddCircle.coe_add]

lemma polarQ_add_right (x y y' : L.VQ) :
    L.polarQ x (y + y') = L.polarQ x y + L.polarQ x y' := by
  simp only [polarQ, map_add, AddCircle.coe_add]

lemma polarQ_symm (x y : L.VQ) : L.polarQ x y = L.polarQ y x := by
  simp only [polarQ, L.bilinQ_symm x y]

lemma polarQ_neg_left (x y : L.VQ) : L.polarQ (-x) y = -L.polarQ x y := by
  simp only [polarQ, map_neg, LinearMap.neg_apply, AddCircle.coe_neg]

lemma polarQ_neg_right (x y : L.VQ) : L.polarQ x (-y) = -L.polarQ x y := by
  simp only [polarQ, map_neg, AddCircle.coe_neg]

/-- `q` is unchanged when adding a vector of `L` to a vector of `L^∨`. -/
lemma qQ_add_ofInt_congr (x : L.VQ) (hx : x ∈ L.dualLattice) (v : L.LZ) :
    L.qQ (x + L.ofInt v) = L.qQ x := by
  obtain ⟨m, hm⟩ := hx v
  obtain ⟨k, hk⟩ := L.bilinZ_self_even v
  apply addCircle_eq_of_sub_int (m + k)
  have h' : L.bilinQ x (L.ofInt v) = (m : ℚ) := hm
  have hsym : L.bilinQ (L.ofInt v) x = (m : ℚ) := by rw [L.bilinQ_symm, h']
  show L.bilinQ (x + L.ofInt v) (x + L.ofInt v) / 2 - L.bilinQ x x / 2 = ((m + k : ℤ) : ℚ)
  simp only [map_add, LinearMap.add_apply]
  rw [hsym, L.bilinQ_ofInt, h', hk]
  push_cast
  ring

/-- The polar form is unchanged when adding a vector of `L` to a vector of `L^∨`. -/
lemma polarQ_add_ofInt_left (x y : L.VQ) (hy : y ∈ L.dualLattice) (v : L.LZ) :
    L.polarQ (x + L.ofInt v) y = L.polarQ x y := by
  obtain ⟨m, hm⟩ := hy v
  have hm' : L.bilinQ (L.ofInt v) y = (m : ℚ) := by
    rw [L.bilinQ_symm, hm]
  simp only [polarQ, map_add, LinearMap.add_apply, AddCircle.coe_add, hm']
  rw [intCast_eq_zero_addCircle, add_zero]

lemma polarQ_add_ofInt_right (x y : L.VQ) (hx : x ∈ L.dualLattice) (v : L.LZ) :
    L.polarQ x (y + L.ofInt v) = L.polarQ x y := by
  rw [L.polarQ_symm, L.polarQ_add_ofInt_left y x hx v, L.polarQ_symm]

/-- The discriminant form `q_L : A_L → ℚ/ℤ`, well defined by the invariance above. -/
def discForm : L.A → AddCircle (1 : ℚ) :=
  Quotient.lift (fun x : L.dualLattice => L.qD x) (by
    intro x y hxy
    have hxy' : -x + y ∈ L.intSubgroup := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨v, hv⟩ := (mem_intLattice_iff L (-x + y).1).mp
      ((mem_intSubgroup_iff L (-x + y)).mp hxy')
    have hy : y.1 = x.1 + L.ofInt v := by
      calc y.1 = x.1 + (-x + y).1 := by
            have h' : (-x + y).1 = -(x.1) + y.1 := by simp
            rw [h']; abel
        _ = x.1 + L.ofInt v := by rw [hv]
    unfold qD
    rw [hy]
    exact (L.qQ_add_ofInt_congr x.1 x.2 v).symm)

/-- The polar form `b_L : A_L × A_L → ℚ/ℤ` induced by `b`. -/
def polar : L.A → L.A → AddCircle (1 : ℚ) :=
  Quotient.lift (fun x : L.dualLattice =>
    Quotient.lift (fun y : L.dualLattice => L.polarD x y) (by
      intro y y' hyy'
      have hyy'' : -y + y' ∈ L.intSubgroup := QuotientAddGroup.leftRel_apply.mp hyy'
      obtain ⟨v, hv⟩ := (mem_intLattice_iff L (-y + y').1).mp
        ((mem_intSubgroup_iff L (-y + y')).mp hyy'')
      have hy : y'.1 = y.1 + L.ofInt v := by
        calc y'.1 = y.1 + (-y + y').1 := by
              have h' : (-y + y').1 = -(y.1) + y'.1 := by simp
              rw [h']; abel
          _ = y.1 + L.ofInt v := by rw [hv]
      unfold polarD
      rw [hy]
      exact (L.polarQ_add_ofInt_right x.1 y.1 x.2 v).symm)) (by
    intro x x' hxx'
    have hxx'' : -x + x' ∈ L.intSubgroup := QuotientAddGroup.leftRel_apply.mp hxx'
    obtain ⟨v, hv⟩ := (mem_intLattice_iff L (-x + x').1).mp
      ((mem_intSubgroup_iff L (-x + x')).mp hxx'')
    have hx : x'.1 = x.1 + L.ofInt v := by
      calc x'.1 = x.1 + (-x + x').1 := by
            have h' : (-x + x').1 = -(x.1) + x'.1 := by simp
            rw [h']; abel
        _ = x.1 + L.ofInt v := by rw [hv]
    funext y
    induction y using QuotientAddGroup.induction_on with
    | H w =>
      change L.polarD x w = L.polarD x' w
      unfold polarD
      rw [hx]
      exact (L.polarQ_add_ofInt_left x.1 w.1 w.2 v).symm)

@[simp] lemma discForm_classOf (x : L.VQ) (hx : x ∈ L.dualLattice) :
    L.discForm (L.classOf x hx) = L.qQ x := rfl

@[simp] lemma polar_classOf (x y : L.VQ) (hx : x ∈ L.dualLattice) (hy : y ∈ L.dualLattice) :
    L.polar (L.classOf x hx) (L.classOf y hy) = L.polarQ x y := rfl

lemma discForm_zero : L.discForm 0 = 0 := by
  rw [← L.classOf_zero, L.discForm_classOf]
  simp [qQ]

/-- The quadratic identity on `A_L`: `q(a+b) = q(a) + q(b) + polar(a,b)`. -/
lemma discForm_add (a b : L.A) :
    L.discForm (a + b) = L.discForm a + L.discForm b + L.polar a b := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      change L.qD (x + y) = L.qD x + L.qD y + L.polarD x y
      exact L.qQ_add x.1 y.1

lemma polar_add_left (a b c : L.A) : L.polar (a + b) c = L.polar a c + L.polar b c := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      induction c using QuotientAddGroup.induction_on with
      | H z =>
        exact L.polarQ_add_left x.1 y.1 z.1

lemma polar_add_right (a b c : L.A) : L.polar a (b + c) = L.polar a b + L.polar a c := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      induction c using QuotientAddGroup.induction_on with
      | H z =>
        exact L.polarQ_add_right x.1 y.1 z.1

lemma polar_symm (a b : L.A) : L.polar a b = L.polar b a := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      exact L.polarQ_symm x.1 y.1

lemma polar_neg_left (a b : L.A) : L.polar (-a) b = -L.polar a b := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      exact L.polarQ_neg_left x.1 y.1

lemma polar_neg_right (a b : L.A) : L.polar a (-b) = -L.polar a b := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      exact L.polarQ_neg_right x.1 y.1

/-- The polarization formula: `q(a+b) - q(a) - q(b) = polar(a,b)`. -/
lemma discForm_polar_eq (a b : L.A) :
    L.discForm (a + b) - L.discForm a - L.discForm b = L.polar a b := by
  rw [L.discForm_add]; abel

end EvenLattice

end AutLiftCore

/-! ## Axiom audit -/

#print axioms AutLiftCore.EvenLattice.discForm_add
#print axioms AutLiftCore.EvenLattice.discForm_polar_eq
#print axioms AutLiftCore.EvenLattice.polar_add_left
#print axioms AutLiftCore.EvenLattice.polar_add_right
#print axioms AutLiftCore.EvenLattice.polar_symm
#print axioms AutLiftCore.EvenLattice.qQ_add_ofInt_congr
#print axioms AutLiftCore.EvenLattice.polarQ_add_ofInt_left
#print axioms AutLiftCore.EvenLattice.polarQ_add_ofInt_right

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
If `Q ≅ C₂` and `z ∈ G` has `2z = 0` with `π z ≠ 0`, then `π` has a section. -/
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

end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.IsQuadQZ.neg_apply
#print axioms PaperB.negAut_eq_zero_iff
#print axioms PaperB.neg_mem_QAut
#print axioms PaperB.QAut.neg_ne_zero
#print axioms PaperB.splits_of_C2
#print axioms PaperB.v4_split_iff

/-!
  Extension of `PaperB_Core.lean` (Paper B §1): non-degeneracy of the polar form,
  `O(L)`, `Q = Aut(A_L,q_L)`, `π_L`, `O_#(L) = ker π_L`, exact sequence (1.1),
  `PiSurjective`, `Splits`, `-I`, root reflections, and the lattice-level
  `Q ≅ C₂` / `Q ≅ V₄` splitting criteria (Props 3.1–3.2).
-/

open Matrix

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

/-! ## Dual basis via the adjugate and non-degeneracy -/

/-- The `j`-th column of the adjugate of `G`, divided by `det G`. -/
def dualColVec (j : Fin L.n) : L.VQ :=
  fun i => ((L.G.adjugate i j : ℤ) : ℚ) / (L.G.det : ℚ)

lemma GQ_mulVec_dualColVec (j : Fin L.n) :
    L.GQ *ᵥ L.dualColVec j = Pi.single j (1 : ℚ) := by
  ext i
  have hD : (L.G.det : ℚ) ≠ 0 := by exact_mod_cast L.det_ne_zero
  rw [Matrix.mulVec_apply_eq_sum]
  have hsum : (∑ k, L.GQ i k * L.dualColVec j k)
      = (∑ k, ((L.G i k * L.G.adjugate k j : ℤ) : ℚ)) / (L.G.det : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have hGQ : L.GQ i k = ((L.G i k : ℤ) : ℚ) := rfl
    have hdual : L.dualColVec j k = ((L.G.adjugate k j : ℤ) : ℚ) / (L.G.det : ℚ) := rfl
    rw [hGQ, hdual, Int.cast_mul]
    exact mul_div _ _ _
  rw [hsum]
  have hmul : (∑ k, L.G i k * L.G.adjugate k j : ℤ) = (L.G * L.G.adjugate) i j := by
    rw [Matrix.mul_apply]
  have hcastsum : (∑ k, ((L.G i k * L.G.adjugate k j : ℤ) : ℚ))
      = ((∑ k, L.G i k * L.G.adjugate k j : ℤ) : ℚ) := by
    rw [Int.cast_sum]
  rw [hcastsum, hmul, Matrix.mul_adjugate]
  by_cases hij : i = j
  · subst hij
    have hsimp : ((L.G.det • (1 : Matrix (Fin L.n) (Fin L.n) ℤ)) i i : ℤ) = L.G.det := by
      simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hsimp, Pi.single_eq_same]
    exact div_self hD
  · have hsimp : ((L.G.det • (1 : Matrix (Fin L.n) (Fin L.n) ℤ)) i j : ℤ) = 0 := by
      simp [Matrix.smul_apply, Matrix.one_apply, hij, smul_eq_mul]
    rw [hsimp]
    simp [Pi.single_eq_of_ne, hij]

lemma dualColVec_mem (j : Fin L.n) : L.dualColVec j ∈ L.dualLattice := by
  intro y
  refine ⟨y j, ?_⟩
  rw [L.bilinQ_symm, L.bilinQ_apply', L.GQ_mulVec_dualColVec]
  simp [dotProduct_single_one, EvenLattice.ofInt_apply]

/-- A dual basis column, as an element of `L^∨`. -/
noncomputable def dualCol (j : Fin L.n) : L.dualLattice :=
  ⟨L.dualColVec j, L.dualColVec_mem j⟩

lemma bilinQ_dualColVec (x : L.VQ) (j : Fin L.n) :
    L.bilinQ x (L.dualColVec j) = x j := by
  rw [L.bilinQ_apply', L.GQ_mulVec_dualColVec, dotProduct_single_one]

/-- Non-degeneracy of the polar form on `A_L = L^∨/L`. -/
theorem polar_nondegenerate (a : L.A)
    (h : ∀ b : L.A, L.polar a b = 0) : a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    rw [QuotientAddGroup.eq_zero_iff, L.mem_intSubgroup_iff, L.mem_intLattice_iff]
    have hx : ∀ j : Fin L.n, ∃ m : ℤ, x.1 j = (m : ℚ) := by
      intro j
      have h1 := h (L.mkA (L.dualCol j))
      have h2 : L.polarQ x.1 (L.dualCol j).1 = 0 := h1
      rw [EvenLattice.polarQ, AddCircle.coe_eq_zero_iff] at h2
      obtain ⟨m, hm⟩ := h2
      refine ⟨m, ?_⟩
      have hm' : (m : ℚ) * 1 = L.bilinQ x.1 (L.dualColVec j) := by
        simpa [EvenLattice.dualCol, zsmul_eq_mul] using hm
      rw [mul_one, L.bilinQ_dualColVec] at hm'
      exact hm'.symm
    choose v hv using hx
    exact ⟨v, by funext j; exact hv j⟩

/-! ## A basis of `L^∨` and finiteness of the discriminant group -/

/-- The quotient map `L^∨ → A_L = L^∨/L` as an additive homomorphism. -/
noncomputable def mkAHom : L.dualLattice →+ L.A :=
  QuotientAddGroup.mk' L.intSubgroup

lemma mkAHom_apply (x : L.dualLattice) : L.mkAHom x = L.mkA x := rfl

/-- The `j`-th coordinate of `G x` equals `b(x, e_j)`. -/
lemma GQ_mulVec_eq_bilinQ_single (x : L.VQ) (j : Fin L.n) :
    (L.GQ *ᵥ x) j = L.bilinQ x (L.ofInt (Pi.single j (1 : ℤ))) := by
  rw [Matrix.mulVec_apply_eq_sum, EvenLattice.bilinQ_apply]
  simp only [EvenLattice.GQ, Matrix.map_apply, EvenLattice.ofInt_apply]
  have hsym : ∀ i, L.G j i = L.G i j := fun i => congr_fun (congr_fun L.symm i) j
  calc (∑ i, (L.G j i : ℚ) * x i)
      = ∑ i, x i * (L.G i j : ℚ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsym i, mul_comm]
    _ = ∑ i, ∑ k, x i * (L.G i k : ℚ) * (((Pi.single j (1 : ℤ) : L.LZ) k : ℤ) : ℚ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have h' : (Pi.single j (1 : ℤ) : L.LZ) k = 0 := Pi.single_eq_of_ne hkj 1
          rw [h']
          simp
        · intro hj
          simp at hj

lemma GQ_mulVec_injective : Function.Injective (fun x : L.VQ => L.GQ *ᵥ x) := by
  have hd : L.GQ.det ≠ 0 := by
    have hd' : L.GQ.det = (L.G.det : ℚ) := by
      simpa [EvenLattice.GQ] using (Int.cast_det (R := ℚ) L.G).symm
    rw [hd']
    exact_mod_cast L.det_ne_zero
  exact Matrix.mulVec_injective_of_det_ne_zero hd

lemma GQ_mulVec_ofInt (y : L.LZ) :
    L.GQ *ᵥ L.ofInt y = L.ofInt (L.G *ᵥ y) := by
  funext i
  have hh := RingHom.map_mulVec (Int.castRingHom ℚ) L.G y i
  have hcomp : L.ofInt y = Int.castRingHom ℚ ∘ y := rfl
  rw [hcomp]
  simpa [EvenLattice.GQ, EvenLattice.ofInt] using hh.symm

/-- Compatibility of `L.ofInt` with integer scalar multiplication. -/
lemma ofInt_zsmul (a : ℤ) (x : L.LZ) :
    L.ofInt (a • x) = (a : ℚ) • L.ofInt x := by
  funext i
  have h1 : (a • x) i = a * x i := by simp [Pi.smul_apply, zsmul_eq_mul]
  rw [EvenLattice.ofInt_apply, h1]
  simp only [Pi.smul_apply, EvenLattice.ofInt_apply, smul_eq_mul, Int.cast_mul]

/-- `det G · L^∨ ⊆ L`. -/
lemma smul_det_mem_intLattice (x : L.dualLattice) :
    (L.G.det • x.1) ∈ L.intLattice := by
  rw [L.mem_intLattice_iff]
  let k : L.LZ := fun j => Classical.choose (x.2 (Pi.single j (1 : ℤ)))
  have hk : ∀ j, L.bilinQ x.1 (L.ofInt (Pi.single j (1 : ℤ))) = (k j : ℚ) :=
    fun j => Classical.choose_spec (x.2 (Pi.single j (1 : ℤ)))
  have hGx : L.GQ *ᵥ x.1 = L.ofInt k := by
    funext j
    rw [L.GQ_mulVec_eq_bilinQ_single x.1 j, hk j]
    rfl
  refine ⟨L.G.adjugate *ᵥ k, ?_⟩
  apply L.GQ_mulVec_injective
  change L.GQ *ᵥ (L.G.det • x.1) = L.GQ *ᵥ L.ofInt (L.G.adjugate *ᵥ k)
  rw [Matrix.mulVec_smul, hGx, L.GQ_mulVec_ofInt, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [L.ofInt_zsmul]
  ext i
  simp [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]

/-- The determinant kills `A_L`. -/
lemma det_smul_eq_zero (a : L.A) : L.G.det • a = 0 := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    have hx := L.smul_det_mem_intLattice x
    have hzero : L.mkAHom (L.G.det • x) = 0 := by
      change L.mkA (L.G.det • x) = 0
      change (QuotientAddGroup.mk (L.G.det • x) : L.A) = 0
      rw [QuotientAddGroup.eq_zero_iff, L.mem_intSubgroup_iff]
      exact hx
    have hm := map_zsmul L.mkAHom L.G.det x
    change L.G.det • L.mkA x = 0
    rw [← L.mkAHom_apply x, ← hm]
    exact hzero

lemma natAbs_det_smul_eq_zero (a : L.A) : L.G.det.natAbs • a = 0 := by
  rw [natAbs_nsmul_eq_zero]
  exact L.det_smul_eq_zero a

/-- The map `ℤⁿ → A_L`, `k ↦ ∑ k_j [u_j]` (where `u_j` is the `j`-th dual basis vector). -/
noncomputable def toAHom : L.LZ →+ L.A where
  toFun k := ∑ j : Fin L.n, k j • L.mkA (L.dualCol j)
  map_zero' := by simp
  map_add' := by
    intro k l
    simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

lemma toAHom_surjective : Function.Surjective L.toAHom := by
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    classical
    let k : L.LZ := fun j => Classical.choose (x.2 (Pi.single j (1 : ℤ)))
    have hk : ∀ j, L.bilinQ x.1 (L.ofInt (Pi.single j (1 : ℤ))) = (k j : ℚ) :=
      fun j => Classical.choose_spec (x.2 (Pi.single j (1 : ℤ)))
    have hsum : ∑ j : Fin L.n, (k j : ℚ) • L.dualColVec j = x.1 := by
      apply L.GQ_mulVec_injective
      change L.GQ *ᵥ (∑ j : Fin L.n, (k j : ℚ) • L.dualColVec j) = L.GQ *ᵥ x.1
      have hleft : L.GQ *ᵥ (∑ j : Fin L.n, (k j : ℚ) • L.dualColVec j)
          = ∑ j : Fin L.n, (k j : ℚ) • Pi.single j (1 : ℚ) := by
        rw [show (∑ j : Fin L.n, (k j : ℚ) • L.dualColVec j)
            = ∑ j ∈ Finset.univ, (k j : ℚ) • L.dualColVec j from by simp]
        rw [Matrix.mulVec_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mulVec_smul, L.GQ_mulVec_dualColVec]
      have hright : L.GQ *ᵥ x.1 = ∑ j : Fin L.n, (k j : ℚ) • Pi.single j (1 : ℚ) := by
        funext i
        rw [L.GQ_mulVec_eq_bilinQ_single x.1 i, hk i, Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have h' : (Pi.single j (1 : ℚ) : L.VQ) i = 0 :=
            Pi.single_eq_of_ne (Ne.symm hji) 1
          simp [Pi.smul_apply, smul_eq_mul, h']
        · intro hi
          simp at hi
      rw [hleft, ← hright]
    have hx : x = ∑ j : Fin L.n, k j • L.dualCol j := by
      apply Subtype.ext
      funext i
      rw [← congrFun hsum i]
      simp [EvenLattice.dualCol, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]
    refine ⟨k, ?_⟩
    have hmk : L.mkA x = L.toAHom k := by
      rw [hx]
      change L.mkAHom (∑ j : Fin L.n, k j • L.dualCol j)
        = ∑ j : Fin L.n, k j • L.mkA (L.dualCol j)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_zsmul, L.mkAHom_apply]
    exact hmk.symm

/-- The discriminant group `A_L = L^∨/L` is finite. -/
theorem finite_A : Finite L.A := by
  classical
  let n := L.G.det.natAbs
  haveI : NeZero n := ⟨fun h => L.det_ne_zero (Int.natAbs_eq_zero.mp h)⟩
  let H : AddSubgroup L.LZ :=
    (LinearMap.range (LinearMap.lsmul ℤ L.LZ (n : ℤ))).toAddSubgroup
  have hH : H ≤ L.toAHom.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker]
    obtain ⟨y, rfl⟩ := hx
    have hxy : (LinearMap.lsmul ℤ L.LZ (n : ℤ)) y = (n : ℤ) • y := by
      rw [LinearMap.lsmul_apply]
    rw [hxy, map_zsmul]
    simpa [n] using L.natAbs_det_smul_eq_zero (L.toAHom y)
  let g : ModN L.LZ n →+ L.A := QuotientAddGroup.lift H L.toAHom hH
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨k, rfl⟩ := L.toAHom_surjective a
    refine ⟨ModN.mkQ (G := L.LZ) n k, ?_⟩
    change QuotientAddGroup.lift H L.toAHom hH (QuotientAddGroup.mk k) = L.toAHom k
    simp [QuotientAddGroup.lift_mk]
  exact Finite.of_surjective g hg

/-! ## The orthogonal group `O(L)` and its matrix model -/

/-- The orthogonal group `O(L)`: additive automorphisms of `L = ℤⁿ` preserving `b`. -/
def OL (M : EvenLattice) : AddSubgroup (AddAut M.LZ) where
  carrier := {e | ∀ x y : M.LZ, M.bilinZ (e x) (e y) = M.bilinZ x y}
  zero_mem' := by
    intro x y
    simp
  add_mem' := by
    intro e f he hf x y
    simp only [AddAut.add_apply]
    rw [he, hf]
  neg_mem' := by
    intro e he x y
    have h := he (e.symm x) (e.symm y)
    simp only [AddAut.neg_apply]
    simpa using h.symm

/-- The matrix of an additive automorphism of `L = ℤⁿ`. -/
def autMatrix (e : AddAut L.LZ) : Matrix (Fin L.n) (Fin L.n) ℤ :=
  LinearMap.toMatrix' (e.toAddMonoidHom.toIntLinearMap)

lemma autMatrix_mulVec (e : AddAut L.LZ) (x : L.LZ) :
    L.autMatrix e *ᵥ x = e x := by
  simpa [autMatrix] using LinearMap.toMatrix'_mulVec (e.toAddMonoidHom.toIntLinearMap) x

lemma bilinZ_mulVec (M : Matrix (Fin L.n) (Fin L.n) ℤ) (x y : L.LZ) :
    L.bilinZ (M *ᵥ x) (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * L.G * M) *ᵥ y) := by
  rw [EvenLattice.bilinZ_apply']
  calc (M *ᵥ x) ⬝ᵥ (L.G *ᵥ (M *ᵥ y))
      = (M *ᵥ x) ⬝ᵥ ((L.G * M) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = ((M *ᵥ x) ᵥ* (L.G * M)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* (Mᵀ * (L.G * M))) ⬝ᵥ y := by rw [Matrix.vecMul_mulVec]
    _ = (x ᵥ* ((Mᵀ * L.G) * M)) ⬝ᵥ y := by rw [Matrix.mul_assoc]
    _ = x ⬝ᵥ (((Mᵀ * L.G) * M) *ᵥ y) := by rw [Matrix.dotProduct_mulVec]

/-- `e ∈ O(L)` iff its matrix is an isometry of the Gram matrix: `Mᵀ G M = G`. -/
lemma mem_OL_iff (e : AddAut L.LZ) :
    e ∈ OL L ↔ (L.autMatrix e)ᵀ * L.G * L.autMatrix e = L.G := by
  constructor
  · intro he
    ext i j
    have h := he (Pi.single i 1) (Pi.single j 1)
    rw [← L.autMatrix_mulVec e (Pi.single i 1),
      ← L.autMatrix_mulVec e (Pi.single j 1)] at h
    rw [L.bilinZ_mulVec] at h
    have hR : L.bilinZ (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ)) = L.G i j := by
      rw [EvenLattice.bilinZ_apply', Matrix.mulVec_single_one]
      simp [single_one_dotProduct, Matrix.col_apply]
    rw [hR] at h
    have hL : (Pi.single i (1 : ℤ)) ⬝ᵥ
        (((L.autMatrix e)ᵀ * L.G * L.autMatrix e) *ᵥ Pi.single j (1 : ℤ))
        = ((L.autMatrix e)ᵀ * L.G * L.autMatrix e) i j := by
      rw [Matrix.mulVec_single_one]
      simp [single_one_dotProduct, Matrix.col_apply]
    exact hL.symm.trans h
  · intro hM x y
    rw [← L.autMatrix_mulVec e x, ← L.autMatrix_mulVec e y, L.bilinZ_mulVec, hM,
      ← EvenLattice.bilinZ_apply']

lemma autMatrix_injective : Function.Injective (L.autMatrix) := by
  intro e f h
  apply AddEquiv.ext
  intro x
  have hx := congrArg (fun M : Matrix (Fin L.n) (Fin L.n) ℤ => M *ᵥ x) h
  simpa [L.autMatrix_mulVec] using hx

/-- Every integral matrix satisfying `Mᵀ G M = G` is the matrix of a unique element of `O(L)`. -/
theorem exists_OL_of_matrix (M : Matrix (Fin L.n) (Fin L.n) ℤ)
    (hM : Mᵀ * L.G * M = L.G) :
    ∃ e : OL L, L.autMatrix e.1 = M := by
  have hdet : M.det * M.det = 1 := by
    have hdetG : (Mᵀ * L.G * M).det = L.G.det := by rw [hM]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdetG
    have hsq : M.det * M.det * L.G.det = L.G.det := by
      calc M.det * M.det * L.G.det = M.det * L.G.det * M.det := by ring
        _ = L.G.det := hdetG
    have hsub : (M.det * M.det - 1) * L.G.det = 0 := by
      rw [sub_mul, one_mul, hsq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right L.det_ne_zero)
  let N : Matrix (Fin L.n) (Fin L.n) ℤ := M.det • M.adjugate
  have hMN : M * N = 1 := by
    rw [show N = M.det • M.adjugate from rfl, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, hdet, one_smul]
  have hNM : N * M = 1 := by
    rw [show N = M.det • M.adjugate from rfl, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, hdet, one_smul]
  let e : AddAut L.LZ :=
    { toFun := fun x => M *ᵥ x
      invFun := fun x => N *ᵥ x
      left_inv := by
        intro x
        change N *ᵥ (M *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
      right_inv := by
        intro x
        change M *ᵥ (N *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
      map_add' := fun x y => Matrix.mulVec_add M x y }
  have heM : L.autMatrix e = M := by
    ext i j
    rw [autMatrix, LinearMap.toMatrix'_apply]
    change (M *ᵥ Pi.single j (1 : ℤ)) i = M i j
    rw [Matrix.mulVec_single_one]
    rfl
  have heOL : e ∈ OL L := by
    rw [L.mem_OL_iff, heM]
    exact hM
  exact ⟨⟨e, heOL⟩, heM⟩

/-! ## Rational extension of an integral isometry -/

noncomputable def autMatrixQ (e : AddAut L.LZ) : Matrix (Fin L.n) (Fin L.n) ℚ :=
  (L.autMatrix e).map (Int.castRingHom ℚ)

noncomputable def autQ (e : AddAut L.LZ) : L.VQ →ₗ[ℚ] L.VQ :=
  (L.autMatrixQ e).mulVecLin

lemma autQ_apply (e : AddAut L.LZ) (x : L.VQ) :
    L.autQ e x = L.autMatrixQ e *ᵥ x := by
  rw [autQ, Matrix.mulVecLin_apply]

lemma autQ_ofInt (e : AddAut L.LZ) (x : L.LZ) :
    L.autQ e (L.ofInt x) = L.ofInt (e x) := by
  funext i
  rw [L.autQ_apply]
  have hh := RingHom.map_mulVec (Int.castRingHom ℚ) (L.autMatrix e) x i
  have hcomp : L.ofInt x = Int.castRingHom ℚ ∘ x := rfl
  have h1 : (L.autMatrixQ e *ᵥ L.ofInt x) i = ((L.autMatrix e *ᵥ x) i : ℚ) := by
    rw [hcomp]
    simpa [autMatrixQ] using hh.symm
  rw [h1, L.autMatrix_mulVec e x]
  rfl

lemma autQ_bilinQ (e : AddAut L.LZ) (he : e ∈ OL L) (x y : L.VQ) :
    L.bilinQ (L.autQ e x) (L.autQ e y) = L.bilinQ x y := by
  have hMG : (L.autMatrix e)ᵀ * L.G * L.autMatrix e = L.G := (L.mem_OL_iff e).mp he
  have hMGQ : (L.autMatrixQ e)ᵀ * L.GQ * L.autMatrixQ e = L.GQ := by
    calc (L.autMatrixQ e)ᵀ * L.GQ * L.autMatrixQ e
        = (((L.autMatrix e)ᵀ * L.G * L.autMatrix e).map (Int.castRingHom ℚ)) := by
            unfold autMatrixQ GQ
            rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
      _ = L.GQ := by
            rw [hMG]
            rfl
  rw [L.bilinQ_apply', L.bilinQ_apply', L.autQ_apply, L.autQ_apply]
  set MQ := L.autMatrixQ e
  calc (MQ *ᵥ x) ⬝ᵥ (L.GQ *ᵥ (MQ *ᵥ y))
      = (MQ *ᵥ x) ⬝ᵥ ((L.GQ * MQ) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = ((MQ *ᵥ x) ᵥ* (L.GQ * MQ)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* (MQᵀ * (L.GQ * MQ))) ⬝ᵥ y := by rw [Matrix.vecMul_mulVec]
    _ = (x ᵥ* L.GQ) ⬝ᵥ y := by
          have h' : MQᵀ * (L.GQ * MQ) = L.GQ := by
            rw [← Matrix.mul_assoc]
            exact hMGQ
          rw [h']
    _ = x ⬝ᵥ (L.GQ *ᵥ y) := by rw [Matrix.dotProduct_mulVec]

lemma autMatrix_add (e f : AddAut L.LZ) :
    L.autMatrix (e + f) = L.autMatrix e * L.autMatrix f := by
  unfold autMatrix
  have hcomp : ((e + f : AddAut L.LZ).toAddMonoidHom.toIntLinearMap)
      = (e.toAddMonoidHom.toIntLinearMap).comp (f.toAddMonoidHom.toIntLinearMap) := by
    apply LinearMap.ext
    intro x
    simp [AddAut.add_apply]
  rw [hcomp, LinearMap.toMatrix'_comp]

lemma autQ_add (e f : AddAut L.LZ) (x : L.VQ) :
    L.autQ (e + f) x = L.autQ e (L.autQ f x) := by
  rw [L.autQ_apply, L.autQ_apply, L.autQ_apply]
  have hM : L.autMatrixQ (e + f) = L.autMatrixQ e * L.autMatrixQ f := by
    unfold autMatrixQ
    rw [L.autMatrix_add, Matrix.map_mul]
  rw [hM]
  exact (Matrix.mulVec_mulVec x (L.autMatrixQ e) (L.autMatrixQ f)).symm

lemma autMatrix_zero : L.autMatrix (0 : AddAut L.LZ) = 1 := by
  unfold autMatrix
  have h : ((0 : AddAut L.LZ).toAddMonoidHom.toIntLinearMap)
      = (LinearMap.id : L.LZ →ₗ[ℤ] L.LZ) := by
    ext x
    simp
  rw [h, LinearMap.toMatrix'_id]

lemma autQ_zero (x : L.VQ) : L.autQ 0 x = x := by
  rw [L.autQ_apply]
  have hM : L.autMatrixQ (0 : AddAut L.LZ) = 1 := by
    unfold autMatrixQ
    rw [L.autMatrix_zero]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  rw [hM, Matrix.one_mulVec]

/-! ## Action on `L^∨` and on `A_L = L^∨/L` -/

noncomputable def dualMap (e : AddAut L.LZ) (he : e ∈ OL L) :
    L.dualLattice →+ L.dualLattice where
  toFun x :=
    ⟨L.autQ e x.1, by
      intro y
      obtain ⟨m, hm⟩ := x.2 (e.symm y)
      refine ⟨m, ?_⟩
      have hy : L.ofInt y = L.autQ e (L.ofInt (e.symm y)) := by
        rw [L.autQ_ofInt]
        simp
      rw [hy, L.autQ_bilinQ e he]
      exact hm⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' := by
    intro x y
    apply Subtype.ext
    simp

noncomputable def discMap (e : AddAut L.LZ) (he : e ∈ OL L) : L.A →+ L.A :=
  QuotientAddGroup.lift (N := L.intSubgroup)
    ((QuotientAddGroup.mk' L.intSubgroup).comp (L.dualMap e he)) (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change (QuotientAddGroup.mk (L.dualMap e he x) : L.A) = 0
      rw [QuotientAddGroup.eq_zero_iff, L.mem_intSubgroup_iff]
      rw [L.mem_intSubgroup_iff] at hx
      obtain ⟨v, hv⟩ := (L.mem_intLattice_iff x.1).mp hx
      rw [L.mem_intLattice_iff]
      refine ⟨e v, ?_⟩
      show L.autQ e x.1 = L.ofInt (e v)
      rw [hv, L.autQ_ofInt])

noncomputable def discHom (e : OL L) : L.A →+ L.A :=
  L.discMap e.1 e.2

lemma discHom_mkA (e : OL L) (x : L.dualLattice) :
    L.discHom e (L.mkA x) = L.mkA (L.dualMap e.1 e.2 x) := by
  simp [EvenLattice.discHom, EvenLattice.discMap, EvenLattice.mkA]

lemma dualMap_add (e f : OL L) (x : L.dualLattice) :
    L.dualMap (e + f).1 (e + f).2 x
      = L.dualMap e.1 e.2 (L.dualMap f.1 f.2 x) := by
  apply Subtype.ext
  change L.autQ (e + f).1 x.1 = L.autQ e.1 (L.autQ f.1 x.1)
  exact L.autQ_add e.1 f.1 x.1

lemma discHom_add (e f : OL L) :
    L.discHom (e + f) = (L.discHom e).comp (L.discHom f) := by
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change L.discHom (e + f) (L.mkA x)
        = L.discHom e (L.discHom f (L.mkA x))
    rw [L.discHom_mkA (e + f) x]
    rw [show L.discHom f (L.mkA x) = L.mkA (L.dualMap f.1 f.2 x) from L.discHom_mkA f x]
    rw [L.discHom_mkA e (L.dualMap f.1 f.2 x)]
    rw [L.dualMap_add]

lemma discHom_zero : L.discHom 0 = AddMonoidHom.id L.A := by
  apply AddMonoidHom.ext
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change L.discHom (0 : OL L) (L.mkA x) = L.mkA x
    rw [L.discHom_mkA]
    have hx : L.dualMap (0 : OL L).1 (0 : OL L).2 x = x := by
      apply Subtype.ext
      change L.autQ (0 : AddAut L.LZ) x.1 = x.1
      exact L.autQ_zero x.1
    rw [hx]

noncomputable def discAut (e : OL L) : AddAut L.A where
  toFun := L.discHom e
  invFun := L.discHom (-e)
  left_inv := by
    intro a
    have h : (L.discHom (-e)).comp (L.discHom e) = AddMonoidHom.id L.A := by
      rw [← L.discHom_add, neg_add_cancel, L.discHom_zero]
    exact congrArg (fun g : L.A →+ L.A => g a) h
  right_inv := by
    intro a
    have h : (L.discHom e).comp (L.discHom (-e)) = AddMonoidHom.id L.A := by
      rw [← L.discHom_add, add_neg_cancel, L.discHom_zero]
    exact congrArg (fun g : L.A →+ L.A => g a) h
  map_add' := (L.discHom e).map_add

lemma discAut_mkA (e : OL L) (x : L.dualLattice) :
    L.discAut e (L.mkA x) = L.mkA (L.dualMap e.1 e.2 x) := by
  change L.discHom e (L.mkA x) = L.mkA (L.dualMap e.1 e.2 x)
  exact L.discHom_mkA e x

lemma discAut_isQIsometry (e : OL L) :
    PaperB.IsQIsometry L.discForm (L.discAut e) := by
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change L.discForm (L.discAut e (L.mkA x)) = L.discForm (L.mkA x)
    rw [L.discAut_mkA]
    change L.qQ (L.autQ e.1 x.1) = L.qQ x.1
    simp only [EvenLattice.qQ]
    rw [L.autQ_bilinQ e.1 e.2 x.1 x.1]

/-- The natural homomorphism `π_L : O(L) → Q = Aut(A_L, q_L)`. -/
noncomputable def pi : OL L →+ PaperB.QAut L.discForm where
  toFun e := ⟨L.discAut e, L.discAut_isQIsometry e⟩
  map_zero' := by
    apply Subtype.ext
    ext a
    have h := congrArg (fun g : L.A →+ L.A => g a) L.discHom_zero
    simpa [EvenLattice.discAut] using h
  map_add' := by
    intro e f
    apply Subtype.ext
    ext a
    have h := congrArg (fun g : L.A →+ L.A => g a) (L.discHom_add e f)
    simpa [EvenLattice.discAut, AddAut.add_apply] using h

/-- The discriminant kernel `O_#(L) = ker π_L`. -/
noncomputable abbrev Osh : AddSubgroup (OL L) := L.pi.ker

/-- `π_L` is surjective. -/
noncomputable def PiSurjective : Prop := Function.Surjective L.pi

/-- The sequence (1.1) splits: there is a section `s : Q → O(L)` with `π ∘ s = id`. -/
noncomputable def Splits : Prop :=
  ∃ s : PaperB.QAut L.discForm →+ OL L, L.pi.comp s = AddMonoidHom.id _

lemma ker_pi_eq_Osh : L.pi.ker = L.Osh := rfl

lemma range_osh_subtype_eq_ker_pi :
    L.Osh.subtype.range = L.pi.ker := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro he
    exact ⟨⟨e, he⟩, rfl⟩

lemma range_pi_eq_top_iff : L.pi.range = ⊤ ↔ L.PiSurjective := by
  rw [AddMonoidHom.range_eq_top]
  rfl

lemma splits_implies_piSurjective (h : L.Splits) : L.PiSurjective := by
  rcases h with ⟨s, hs⟩
  intro q
  refine ⟨s q, ?_⟩
  have h' := congrArg (fun g : PaperB.QAut L.discForm →+ PaperB.QAut L.discForm => g q) hs
  simpa using h'

/-- The short exact sequence (1.1) `1 → O_#(L) → O(L) → Q`, exact at `Q` iff `π_L`
is surjective. -/
theorem exact_sequence_1_1 :
    Function.Injective L.Osh.subtype ∧
      L.Osh.subtype.range = L.pi.ker ∧
      (L.pi.range = ⊤ ↔ L.PiSurjective) :=
  ⟨fun _ _ h => Subtype.ext h, L.range_osh_subtype_eq_ker_pi, L.range_pi_eq_top_iff⟩

/-! ## The quadratic form `q_L` as an abstract finite metric form -/

lemma polar_discForm (a b : L.A) :
    PaperB.polar L.discForm a b = L.polar a b := by
  rw [PaperB.polar, L.discForm_add]
  abel

lemma isQuadQZ_discForm : PaperB.IsQuadQZ L.discForm where
  map_zero := L.discForm_zero
  polar_add_left := by
    intro x y z
    rw [L.polar_discForm, L.polar_discForm, L.polar_discForm, L.polar_add_left]
  polar_add_right := by
    intro x y z
    rw [L.polar_discForm, L.polar_discForm, L.polar_discForm, L.polar_add_right]
  polar_self := by
    intro x
    rw [L.polar_discForm]
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      change L.polarQ z.1 z.1 = 2 • L.qQ z.1
      simp only [EvenLattice.polarQ, EvenLattice.qQ]
      rw [two_nsmul, ← AddCircle.coe_add]
      congr 1
      ring

/-- Non-degeneracy of the polar form of `q_L` in the `PaperB.polar` convention. -/
theorem polar_nondegenerate_paper (a : L.A)
    (h : ∀ b : L.A, PaperB.polar L.discForm a b = 0) : a = 0 := by
  apply L.polar_nondegenerate
  intro b
  rw [← L.polar_discForm]
  exact h b

/-- `(A_L, q_L)` is a finite metric group in the sense of Paper B §1--§2. -/
theorem discForm_isFiniteMetricGroup :
    PaperB.IsQuadQZ L.discForm ∧ Finite L.A ∧
      (∀ a : L.A, (∀ b : L.A, PaperB.polar L.discForm a b = 0) → a = 0) :=
  ⟨L.isQuadQZ_discForm, L.finite_A, L.polar_nondegenerate_paper⟩

/-! ## `-I` and the action of `O(L)` on `A_L` -/

/-- `-I ∈ O(L)`. -/
def negI : OL L :=
  ⟨PaperB.negAut L.LZ, by
    intro x y
    simp [PaperB.negAut]⟩

lemma autMatrix_negAut :
    L.autMatrix (PaperB.negAut L.LZ) = -1 := by
  ext i j
  simp [autMatrix, LinearMap.toMatrix'_apply, PaperB.negAut, Matrix.neg_apply,
    Matrix.one_apply, Pi.single_apply]

lemma autQ_negAut (x : L.VQ) :
    L.autQ (PaperB.negAut L.LZ) x = -x := by
  rw [L.autQ_apply]
  have hM : L.autMatrixQ (PaperB.negAut L.LZ) = -1 := by
    unfold autMatrixQ
    rw [L.autMatrix_negAut]
    ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  rw [hM, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma pi_negI :
    L.pi L.negI =
      (⟨PaperB.negAut L.A, PaperB.neg_mem_QAut L.isQuadQZ_discForm⟩ :
        PaperB.QAut L.discForm) := by
  apply Subtype.ext
  ext a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change L.discAut L.negI (L.mkA x) = PaperB.negAut L.A (L.mkA x)
    rw [L.discAut_mkA]
    have hdual : L.dualMap L.negI.1 L.negI.2 x = -x := by
      apply Subtype.ext
      change L.autQ (PaperB.negAut L.LZ) x.1 = (-x).1
      rw [L.autQ_negAut]
      rfl
    rw [hdual]
    change L.mkA (-x) = -(L.mkA x)
    simp [EvenLattice.mkA]

lemma pi_negI_eq_zero_iff : L.pi L.negI = 0 ↔ PaperB.IsExpTwo L.A := by
  constructor
  · intro h
    have h1 : (⟨PaperB.negAut L.A, PaperB.neg_mem_QAut L.isQuadQZ_discForm⟩ :
        PaperB.QAut L.discForm) = 0 := by
      rw [← L.pi_negI]
      exact h
    have h2 : PaperB.negAut L.A = 0 := congrArg Subtype.val h1
    exact (PaperB.negAut_eq_zero_iff).mp h2
  · intro hexp
    have h1 : (⟨PaperB.negAut L.A, PaperB.neg_mem_QAut L.isQuadQZ_discForm⟩ :
        PaperB.QAut L.discForm) = 0 := by
      apply Subtype.ext
      exact (PaperB.negAut_eq_zero_iff).mpr hexp
    rw [L.pi_negI]
    exact h1

lemma pi_negI_ne_zero_iff : L.pi L.negI ≠ 0 ↔ ¬ PaperB.IsExpTwo L.A := by
  rw [Ne, L.pi_negI_eq_zero_iff]

/-- Under `Q ≅ C₂`, `π(-I)` is the unique nontrivial isometry of `(A_L,q_L)`. -/
theorem pi_negI_eq_unique_of_C2
    (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) :
    L.pi L.negI ≠ 0 ∧
      ∀ e : PaperB.QAut L.discForm, e ≠ 0 → e = L.pi L.negI := by
  have hneg : L.pi L.negI ≠ 0 := (L.pi_negI_ne_zero_iff).mpr hnexp
  refine ⟨hneg, ?_⟩
  intro e he
  have h1 : hQ e ≠ 0 := by
    intro h
    apply he
    apply hQ.injective
    simpa using h
  have h2 : hQ (L.pi L.negI) ≠ 0 := by
    intro h
    apply hneg
    apply hQ.injective
    simpa using h
  rcases PaperB.zmod2_eq_zero_or_one (hQ e) with h | h
  · exact (h1 h).elim
  · rcases PaperB.zmod2_eq_zero_or_one (hQ (L.pi L.negI)) with h' | h'
    · exact (h2 h').elim
    · apply hQ.injective
      rw [h, h']

/-! ## Root reflections -/

lemma bilinZ_add_left (x x' y : L.LZ) :
    L.bilinZ (x + x') y = L.bilinZ x y + L.bilinZ x' y := by
  rw [show L.bilinZ (x + x') = L.bilinZ x + L.bilinZ x' from map_add L.bilinZ x x']
  rfl

lemma bilinZ_add_right (x y y' : L.LZ) :
    L.bilinZ x (y + y') = L.bilinZ x y + L.bilinZ x y' :=
  map_add (L.bilinZ x) y y'

lemma bilinZ_sub_left (x x' y : L.LZ) :
    L.bilinZ (x - x') y = L.bilinZ x y - L.bilinZ x' y := by
  rw [show L.bilinZ (x - x') = L.bilinZ x - L.bilinZ x' from map_sub L.bilinZ x x']
  rfl

lemma bilinZ_sub_right (x y y' : L.LZ) :
    L.bilinZ x (y - y') = L.bilinZ x y - L.bilinZ x y' :=
  map_sub (L.bilinZ x) y y'

lemma bilinZ_zsmul_left (a : ℤ) (x y : L.LZ) :
    L.bilinZ (a • x) y = a * L.bilinZ x y := by
  rw [show L.bilinZ (a • x) = a • L.bilinZ x from map_smul L.bilinZ a x]
  simp [smul_eq_mul]

lemma bilinZ_zsmul_right (a : ℤ) (x y : L.LZ) :
    L.bilinZ x (a • y) = a * L.bilinZ x y := by
  rw [L.bilinZ_symm, L.bilinZ_zsmul_left, L.bilinZ_symm]

/-- The reflection `s_r(x) = x - b(x,r) r`. -/
def reflHom (r : L.LZ) : L.LZ →+ L.LZ where
  toFun x := x - L.bilinZ x r • r
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [bilinZ_add_left, add_zsmul]
    abel

lemma reflHom_involutive (r : L.LZ) (hr : L.bilinZ r r = 2) (x : L.LZ) :
    L.reflHom r (L.reflHom r x) = x := by
  have hx : L.reflHom r x = x - L.bilinZ x r • r := rfl
  have h1 : L.bilinZ (L.reflHom r x) r = - L.bilinZ x r := by
    rw [hx]
    rw [bilinZ_sub_left, bilinZ_zsmul_left, hr]
    ring
  calc L.reflHom r (L.reflHom r x)
      = L.reflHom r x - L.bilinZ (L.reflHom r x) r • r := rfl
    _ = (x - L.bilinZ x r • r) - (- L.bilinZ x r) • r := by rw [h1, hx]
    _ = x := by
      rw [neg_zsmul]
      abel

/-- The reflection as an additive automorphism of `L`. -/
def reflAut (r : L.LZ) (hr : L.bilinZ r r = 2) : AddAut L.LZ where
  toFun := L.reflHom r
  invFun := L.reflHom r
  left_inv := L.reflHom_involutive r hr
  right_inv := L.reflHom_involutive r hr
  map_add' := (L.reflHom r).map_add

lemma reflAut_apply (r : L.LZ) (hr : L.bilinZ r r = 2) (x : L.LZ) :
    L.reflAut r hr x = x - L.bilinZ x r • r := rfl

lemma reflAut_mem_OL (r : L.LZ) (hr : L.bilinZ r r = 2) :
    L.reflAut r hr ∈ OL L := by
  intro x y
  change L.bilinZ (x - L.bilinZ x r • r) (y - L.bilinZ y r • r) = L.bilinZ x y
  simp only [bilinZ_sub_left, bilinZ_sub_right, bilinZ_zsmul_left, bilinZ_zsmul_right]
  rw [L.bilinZ_symm r y, hr]
  ring

/-- The reflection `s_r` as an element of `O(L)`. -/
def refl (r : L.LZ) (hr : L.bilinZ r r = 2) : OL L :=
  ⟨L.reflAut r hr, L.reflAut_mem_OL r hr⟩

lemma autMatrix_reflAut (r : L.LZ) (hr : L.bilinZ r r = 2) :
    L.autMatrix (L.reflAut r hr) = 1 - Matrix.vecMulVec r (L.G *ᵥ r) := by
  ext i j
  have hb : L.bilinZ (Pi.single j (1 : ℤ)) r = (L.G *ᵥ r) j := by
    rw [EvenLattice.bilinZ_apply', single_one_dotProduct]
  rw [autMatrix, LinearMap.toMatrix'_apply]
  change (L.reflAut r hr (Pi.single j (1 : ℤ))) i
      = (1 - Matrix.vecMulVec r (L.G *ᵥ r)) i j
  rw [L.reflAut_apply r hr]
  rw [hb, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.single_apply]
  simp only [Int.zsmul_eq_mul]
  ring

lemma autMatrixQ_reflAut (r : L.LZ) (hr : L.bilinZ r r = 2) :
    L.autMatrixQ (L.reflAut r hr)
      = 1 - Matrix.vecMulVec (L.ofInt r) (L.GQ *ᵥ L.ofInt r) := by
  ext i j
  have hcast : ∀ j, ((L.G *ᵥ r) j : ℚ) = (L.GQ *ᵥ L.ofInt r) j := by
    intro j
    have hh := RingHom.map_mulVec (Int.castRingHom ℚ) L.G r j
    have hcomp : L.ofInt r = Int.castRingHom ℚ ∘ r := rfl
    rw [hcomp]
    simpa [EvenLattice.GQ] using hh
  have h1 : L.autMatrixQ (L.reflAut r hr) i j
      = ((1 - Matrix.vecMulVec r (L.G *ᵥ r)) i j : ℚ) := by
    unfold autMatrixQ
    rw [Matrix.map_apply, L.autMatrix_reflAut r hr]
    rfl
  rw [h1]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, EvenLattice.ofInt_apply]
  push_cast
  rw [hcast j]

lemma autQ_reflAut_apply (r : L.LZ) (hr : L.bilinZ r r = 2) (x : L.VQ) :
    L.autQ (L.reflAut r hr) x
      = x - (L.bilinQ x (L.ofInt r)) • L.ofInt r := by
  rw [L.autQ_apply, L.autMatrixQ_reflAut r hr]
  have hdot : (L.GQ *ᵥ L.ofInt r) ⬝ᵥ x = L.bilinQ x (L.ofInt r) := by
    rw [dotProduct_comm, EvenLattice.bilinQ_apply']
  funext i
  have h2 : (Matrix.vecMulVec (L.ofInt r) (L.GQ *ᵥ L.ofInt r) *ᵥ x) i
      = L.ofInt r i * ((L.GQ *ᵥ L.ofInt r) ⬝ᵥ x) := by
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.vecMulVec_apply, dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hvec : ((1 - Matrix.vecMulVec (L.ofInt r) (L.GQ *ᵥ L.ofInt r)) *ᵥ x) i
      = (x - ((L.GQ *ᵥ L.ofInt r) ⬝ᵥ x) • L.ofInt r) i := by
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, h2,
      smul_eq_mul]
    ring
  rw [hvec, hdot]

lemma pi_refl_eq_zero (r : L.LZ) (hr : L.bilinZ r r = 2) :
    L.pi (L.refl r hr) = 0 := by
  apply Subtype.ext
  ext a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change L.discAut (L.refl r hr) (L.mkA x) = L.mkA x
    rw [L.discAut_mkA, L.mkA_eq_iff]
    rw [L.mem_intSubgroup_iff, L.mem_intLattice_iff]
    obtain ⟨m, hm⟩ := x.2 r
    refine ⟨(-m) • r, ?_⟩
    show L.autQ (L.reflAut r hr) x.1 - x.1 = L.ofInt ((-m) • r)
    rw [L.autQ_reflAut_apply r hr x.1, hm]
    have hof : L.ofInt ((-m) • r) = - ((m : ℚ) • L.ofInt r) := by
      rw [L.ofInt_zsmul]
      rw [show ((-m : ℤ) : ℚ) = -(m : ℚ) by push_cast; ring]
      rw [neg_smul]
    rw [hof]
    abel

lemma refl_mem_Osh (r : L.LZ) (hr : L.bilinZ r r = 2) :
    L.refl r hr ∈ L.Osh := by
  rw [EvenLattice.Osh, AddMonoidHom.mem_ker]
  exact L.pi_refl_eq_zero r hr

/-- The subgroup of `O(L)` generated by all root reflections (`r ∈ L` with `b(r,r)=2`). -/
noncomputable def rootReflSubgroup : AddSubgroup (OL L) :=
  AddSubgroup.closure
    { e : OL L | ∃ r : L.LZ, ∃ hr : L.bilinZ r r = 2, e = L.refl r hr }

/-- Every root reflection lies in `O_#(L)`, hence so does the subgroup they generate. -/
lemma rootReflSubgroup_le_Osh : L.rootReflSubgroup ≤ L.Osh := by
  rw [EvenLattice.rootReflSubgroup, AddSubgroup.closure_le]
  rintro e ⟨r, hr, rfl⟩
  exact L.refl_mem_Osh r hr

/-! ## Splitting criteria for lattices (Props 3.1–3.2) -/

lemma negI_add_negI : L.negI + L.negI = 0 := by
  apply Subtype.ext
  ext x
  simp [EvenLattice.negI, PaperB.negAut, AddAut.add_apply]

lemma negI_add_comm (g : OL L) : L.negI + g = g + L.negI := by
  apply Subtype.ext
  ext x
  simp [EvenLattice.negI, PaperB.negAut, AddAut.add_apply]

/-- The elementary identity `(-I g)^2 = g^2` used in Prop. 3.2. -/
lemma negI_add_square (g : OL L) :
    (L.negI + g) + (L.negI + g) = g + g := by
  apply Subtype.ext
  ext x
  simp [EvenLattice.negI, PaperB.negAut, AddAut.add_apply]

/-- Paper B, Proposition 3.1 (lattice form): if `Q ≅ C₂` and `A_L` is not of
exponent `2`, then every surjective `π_L` splits, with a section sending the
nontrivial element of `Q` to `-I`. -/
theorem splits_of_C2_lattice_with_negI
    (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) (_hsurj : L.PiSurjective) :
    ∃ s : PaperB.QAut L.discForm →+ OL L,
      L.pi.comp s = AddMonoidHom.id _ ∧ s (hQ.symm 1) = L.negI := by
  classical
  let z : OL L := L.negI
  have hz2 : z + z = 0 := L.negI_add_negI
  have hzπ : L.pi z ≠ 0 := by
    have h' : L.pi L.negI ≠ 0 := (L.pi_negI_ne_zero_iff).mpr hnexp
    simpa [z] using h'
  let c : PaperB.QAut L.discForm := hQ.symm 1
  have hc0 : c ≠ 0 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := by
      have := congrArg hQ h
      simpa [c] using this
    exact PaperB.zmod2_one_ne_zero h1
  have hπz : L.pi z = c := by
    have hne : hQ (L.pi z) ≠ 0 := by
      intro h
      apply hzπ
      apply hQ.injective
      simpa using h
    rcases PaperB.zmod2_eq_zero_or_one (hQ (L.pi z)) with h | h
    · exact (hne h).elim
    · have : hQ (L.pi z) = hQ c := by simpa [c] using h
      exact hQ.injective this
  let f : ZMod 2 →+ OL L := PaperB.zmod2Hom z hz2
  let s : PaperB.QAut L.discForm →+ OL L :=
    f.comp (hQ : PaperB.QAut L.discForm →+ ZMod 2)
  refine ⟨s, ?_, ?_⟩
  · apply AddMonoidHom.ext
    intro q
    have hq : hQ q = 0 ∨ hQ q = 1 := PaperB.zmod2_eq_zero_or_one _
    rcases hq with h | h
    · have hq0 : q = 0 := by
        have := congrArg hQ.symm h
        simpa using this
      subst hq0
      simp [s, f, h]
    · have hq1 : q = c := by
        have := congrArg hQ.symm h
        simpa [c] using this
      subst hq1
      have hf1 : f 1 = z := by simp [f, PaperB.zmod2Hom]
      have hsc : s c = z := by simp [s, f, c, PaperB.zmod2Hom]
      change L.pi (s c) = c
      rw [hsc, hπz]
  · change s c = z
    simp [s, f, c, PaperB.zmod2Hom]

/-- Paper B, Proposition 3.1 (lattice form), full statement: if `Q ≅ C₂` and `A_L`
is not of exponent `2`, then `π(-I)` is the unique nontrivial isometry of `(A_L,q_L)`
and every surjective `π_L` splits with section `-I`. -/
theorem prop_3_1_lattice
    (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) (hsurj : L.PiSurjective) :
    L.pi L.negI ≠ 0 ∧
      (∀ e : PaperB.QAut L.discForm, e ≠ 0 → e = L.pi L.negI) ∧
      ∃ s : PaperB.QAut L.discForm →+ OL L,
        L.pi.comp s = AddMonoidHom.id _ ∧ s (hQ.symm 1) = L.negI := by
  refine ⟨(L.pi_negI_ne_zero_iff).mpr hnexp, ?_, ?_⟩
  · exact (L.pi_negI_eq_unique_of_C2 hQ hnexp).2
  · exact L.splits_of_C2_lattice_with_negI hQ hnexp hsurj

/-- Paper B, Proposition 3.1 (lattice form), existence form. -/
theorem splits_of_C2_lattice
    (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) (hsurj : L.PiSurjective) :
    L.Splits := by
  rcases L.splits_of_C2_lattice_with_negI hQ hnexp hsurj with ⟨s, hs, -⟩
  exact ⟨s, hs⟩

/-- Paper B, Proposition 3.2 (lattice form): if `Q ≅ V₄`, `A_L` is not of
exponent `2` and `π_L` is surjective, then (1.1) splits iff `O(L)` contains an
involution whose image is not `0` or `π(-I)`. -/
theorem v4_split_iff_lattice
    (hQ : PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2))
    (hnexp : ¬ PaperB.IsExpTwo L.A) (_hsurj : L.PiSurjective) :
    L.Splits ↔
      ∃ h : OL L, h + h = 0 ∧ L.pi h ≠ 0 ∧ L.pi h ≠ L.pi L.negI := by
  have hz2 : L.negI + L.negI = 0 := L.negI_add_negI
  have hzc : ∀ g : OL L, L.negI + g = g + L.negI := L.negI_add_comm
  have hzπ : L.pi L.negI ≠ 0 := (L.pi_negI_ne_zero_iff).mpr hnexp
  exact PaperB.v4_split_iff L.pi hQ L.negI hz2 hzc hzπ

/-- Paper B, Proposition 3.2 (lattice form), full statement. -/
theorem prop_3_2_lattice
    (hQ : PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2))
    (hnexp : ¬ PaperB.IsExpTwo L.A) (hsurj : L.PiSurjective) :
    L.pi L.negI ≠ 0 ∧
      (∀ g : OL L, (L.negI + g) + (L.negI + g) = g + g) ∧
      (L.Splits ↔
        ∃ h : OL L, h + h = 0 ∧ L.pi h ≠ 0 ∧ L.pi h ≠ L.pi L.negI) :=
  ⟨(L.pi_negI_ne_zero_iff).mpr hnexp, L.negI_add_square,
    L.v4_split_iff_lattice hQ hnexp hsurj⟩

end EvenLattice
end AutLiftCore

/-!
  ## Trust-audit strengthenings of Propositions 3.1–3.2 at the lattice level

  `PaperB_Setup.lean` proves Propositions 3.1–3.2 only with an explicit
  surjectivity hypothesis (`prop_3_1_lattice`, `v4_split_iff_lattice`,
  `prop_3_2_lattice`).  Here we remove that redundant hypothesis and formalise
  the "in particular" sentence of the proof of Proposition 3.2:
  the obstruction is realised whenever every involution of `O(L)` is `±I` or
  `±` a root reflection (acting trivially on `A_L`).
-/

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

/-- In the setting of Proposition 3.1, surjectivity of `π_L` is automatic:
if `Q = Aut(A_L, q_L) ≅ C₂` and `A_L` is not of exponent `2`, then `π(-I) ≠ 0`
fills the two-element group `Q`. -/
theorem piSurjective_of_C2 (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) : L.PiSurjective := by
  have huniq := L.pi_negI_eq_unique_of_C2 hQ hnexp
  intro q
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  · exact ⟨L.negI, (huniq.2 q hq).symm⟩

/-- **Proposition 3.1, lattice form, strengthened**: no surjectivity hypothesis is
needed; the section sends the nontrivial element of `Q` to `-I`. -/
theorem prop_3_1_lattice_strong (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) :
    L.pi L.negI ≠ 0 ∧
      (∀ e : PaperB.QAut L.discForm, e ≠ 0 → e = L.pi L.negI) ∧
      ∃ s : PaperB.QAut L.discForm →+ OL L,
        L.pi.comp s = AddMonoidHom.id _ ∧ s (hQ.symm 1) = L.negI :=
  L.prop_3_1_lattice hQ hnexp (L.piSurjective_of_C2 hQ hnexp)

/-- **Proposition 3.1, lattice form, existence form, strengthened** (no surjectivity
hypothesis). -/
theorem splits_of_C2_lattice_strong (hQ : PaperB.QAut L.discForm ≃+ ZMod 2)
    (hnexp : ¬ PaperB.IsExpTwo L.A) : L.Splits :=
  L.splits_of_C2_lattice hQ hnexp (L.piSurjective_of_C2 hQ hnexp)

/-- **Proposition 3.2, lattice form, strengthened**: the splitting equivalence
holds without assuming `π_L` surjective. -/
theorem v4_split_iff_lattice_strong
    (hQ : PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2))
    (hnexp : ¬ PaperB.IsExpTwo L.A) :
    L.Splits ↔
      ∃ h : OL L, h + h = 0 ∧ L.pi h ≠ 0 ∧ L.pi h ≠ L.pi L.negI := by
  have hz2 : L.negI + L.negI = 0 := L.negI_add_negI
  have hzc : ∀ g : OL L, L.negI + g = g + L.negI := L.negI_add_comm
  have hzπ : L.pi L.negI ≠ 0 := (L.pi_negI_ne_zero_iff).mpr hnexp
  exact PaperB.v4_split_iff L.pi hQ L.negI hz2 hzc hzπ

/-- **Proposition 3.2, "in particular" obstruction clause** (lattice form): if every
involution of `O(L)` maps under `π_L` into `{0, π_L(-I)}`, then (1.1) does not
split. -/
theorem v4_not_splits_of_involutions
    (hQ : PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2))
    (hnexp : ¬ PaperB.IsExpTwo L.A)
    (h : ∀ g : OL L, g + g = 0 → L.pi g = 0 ∨ L.pi g = L.pi L.negI) :
    ¬ L.Splits := by
  intro hs
  obtain ⟨g, hg2, hg0, hgz⟩ := (L.v4_split_iff_lattice_strong hQ hnexp).mp hs
  rcases h g hg2 with h0 | hz
  · exact hg0 h0
  · exact hgz hz

/-- **Proposition 3.2, "in particular" clause, explicit form**: the obstruction is
realised when every involution of `O(L)` is `±I` or `±` a root reflection
`refl r` (`b(r,r) = 2`), which acts trivially on `A_L`. -/
theorem v4_not_splits_of_pm_negI_or_refl
    (hQ : PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2))
    (hnexp : ¬ PaperB.IsExpTwo L.A)
    (h : ∀ g : OL L, g + g = 0 →
      g = 0 ∨ g = L.negI ∨
        (∃ r : L.LZ, ∃ hr : L.bilinZ r r = 2, g = L.refl r hr) ∨
        (∃ r : L.LZ, ∃ hr : L.bilinZ r r = 2, g = L.negI + L.refl r hr)) :
    ¬ L.Splits := by
  apply L.v4_not_splits_of_involutions hQ hnexp
  intro g hg2
  rcases h g hg2 with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact Or.inl (map_zero L.pi)
  · exact Or.inr rfl
  · exact Or.inl (L.pi_refl_eq_zero r hr)
  · rw [map_add, L.pi_refl_eq_zero r hr, add_zero]
    exact Or.inr rfl

end EvenLattice
end AutLiftCore

/-! ## Axiom audit -/

#print axioms AutLiftCore.EvenLattice.polar_nondegenerate
#print axioms AutLiftCore.EvenLattice.polar_nondegenerate_paper
#print axioms AutLiftCore.EvenLattice.finite_A
#print axioms AutLiftCore.EvenLattice.toAHom_surjective
#print axioms AutLiftCore.EvenLattice.det_smul_eq_zero
#print axioms AutLiftCore.EvenLattice.mem_OL_iff
#print axioms AutLiftCore.EvenLattice.exists_OL_of_matrix
#print axioms AutLiftCore.EvenLattice.discAut_isQIsometry
#print axioms AutLiftCore.EvenLattice.exact_sequence_1_1
#print axioms AutLiftCore.EvenLattice.range_osh_subtype_eq_ker_pi
#print axioms AutLiftCore.EvenLattice.splits_implies_piSurjective
#print axioms AutLiftCore.EvenLattice.discForm_isFiniteMetricGroup
#print axioms AutLiftCore.EvenLattice.isQuadQZ_discForm
#print axioms AutLiftCore.EvenLattice.pi_negI_eq_zero_iff
#print axioms AutLiftCore.EvenLattice.pi_negI_eq_unique_of_C2
#print axioms AutLiftCore.EvenLattice.pi_refl_eq_zero
#print axioms AutLiftCore.EvenLattice.rootReflSubgroup_le_Osh
#print axioms AutLiftCore.EvenLattice.prop_3_1_lattice
#print axioms AutLiftCore.EvenLattice.splits_of_C2_lattice_with_negI
#print axioms AutLiftCore.EvenLattice.splits_of_C2_lattice
#print axioms AutLiftCore.EvenLattice.v4_split_iff_lattice
#print axioms AutLiftCore.EvenLattice.prop_3_2_lattice

/-! ## Axiom audit (audit strengthenings) -/
#print axioms AutLiftCore.EvenLattice.piSurjective_of_C2
#print axioms AutLiftCore.EvenLattice.prop_3_1_lattice_strong
#print axioms AutLiftCore.EvenLattice.splits_of_C2_lattice_strong
#print axioms AutLiftCore.EvenLattice.v4_split_iff_lattice_strong
#print axioms AutLiftCore.EvenLattice.v4_not_splits_of_involutions
#print axioms AutLiftCore.EvenLattice.v4_not_splits_of_pm_negI_or_refl

namespace PaperB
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

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

/-- **Lemma 1.1, `Q ≅ C₂` clause, at the lattice level**: sections of
`π_L : O(L) → Aut(A_L, q_L)` correspond bijectively to involutions `z ∈ O(L)`
with `π_L z = hQ.symm 1`. -/
noncomputable def sectionsC2Equiv_pi (hQ : PaperB.QAut L.discForm ≃+ ZMod 2) :
    PaperB.SectionSet L.pi ≃
      {z : OL L // z + z = 0 ∧ L.pi z = hQ.symm 1} :=
  PaperB.sectionsC2Equiv L.pi hQ

/-- **Lemma 1.1, `Q ≅ C₂` clause, lattice wording**: sections of `π_L` are in
bijection with the involutions of `O(L)` outside `O_#(L) = ker π_L`. -/
noncomputable def sectionsC2EquivInvolutions_pi (hQ : PaperB.QAut L.discForm ≃+ ZMod 2) :
    PaperB.SectionSet L.pi ≃ {z : OL L // z + z = 0 ∧ z ∉ L.Osh} :=
  PaperB.sectionsC2EquivInvolutions L.pi hQ

/-- **Proposition 3.2, counting refinement at the lattice level**: fixing the
basis `c = hQ.symm (1,0)`, `d = hQ.symm (0,1)` of `Q ≅ V₄`, sections of `π_L`
correspond bijectively to commuting pairs of involutions of `O(L)` with
`π_L h = c`, `π_L k = d`. -/
noncomputable def sectionsV4Equiv_pi (hQ : PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2)) :
    PaperB.SectionSet L.pi ≃
      {p : OL L × OL L // p.1 + p.1 = 0 ∧ p.2 + p.2 = 0 ∧
        L.pi p.1 = hQ.symm (1, 0) ∧ L.pi p.2 = hQ.symm (0, 1) ∧
          p.1 + p.2 = p.2 + p.1} :=
  PaperB.sectionsV4Equiv L.pi hQ

end EvenLattice
end AutLiftCore

/-! ## Axiom audit (lattice-level section bijections) -/
#print axioms AutLiftCore.EvenLattice.sectionsC2Equiv_pi
#print axioms AutLiftCore.EvenLattice.sectionsC2EquivInvolutions_pi
#print axioms AutLiftCore.EvenLattice.sectionsV4Equiv_pi
