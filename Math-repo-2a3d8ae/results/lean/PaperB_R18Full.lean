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

/-!
  Paper B §1–§3 remaining gaps: cardinality `|A_L| = |det G|`, the matrix/GL_n
  model of `O(L)`, and the quotient form of the exact sequence (1.1).
-/

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

/-! ### The discriminant group and the Gram determinant -/

/-- The element of `L^∨` represented by `∑ k_j u_j`, where `u_j` is the dual basis. -/
noncomputable def sumDual (k : L.LZ) : L.dualLattice :=
  ∑ j : Fin L.n, k j • L.dualCol j

lemma sumDual_coe_apply (k : L.LZ) (j : Fin L.n) :
    (L.sumDual k).1 j = ∑ l : Fin L.n, (k l : ℚ) * L.dualColVec l j := by
  simp [sumDual, EvenLattice.dualCol, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]

lemma toAHom_apply_eq_mkA_sumDual (k : L.LZ) :
    L.toAHom k = L.mkA (L.sumDual k) := by
  change (∑ j : Fin L.n, k j • L.mkA (L.dualCol j))
    = L.mkAHom (∑ j : Fin L.n, k j • L.dualCol j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  rfl

lemma GQ_mulVec_sumDual (k : L.LZ) :
    L.GQ *ᵥ (L.sumDual k).1 = L.ofInt k := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [EvenLattice.ofInt_apply]
  calc (∑ j : Fin L.n, L.GQ i j * (L.sumDual k).1 j)
      = ∑ j : Fin L.n, L.GQ i j * ∑ l : Fin L.n, (k l : ℚ) * L.dualColVec l j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [L.sumDual_coe_apply k j]
    _ = ∑ j : Fin L.n, ∑ l : Fin L.n, L.GQ i j * ((k l : ℚ) * L.dualColVec l j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
    _ = ∑ l : Fin L.n, ∑ j : Fin L.n, L.GQ i j * ((k l : ℚ) * L.dualColVec l j) :=
        Finset.sum_comm
    _ = ∑ l : Fin L.n, (k l : ℚ) * ∑ j : Fin L.n, L.GQ i j * L.dualColVec l j := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ l : Fin L.n, (k l : ℚ) * (Pi.single l (1 : ℚ) : L.VQ) i := by
        apply Finset.sum_congr rfl
        intro l _
        have h := congrFun (L.GQ_mulVec_dualColVec l) i
        rw [Matrix.mulVec_apply_eq_sum] at h
        rw [h]
    _ = (k i : ℚ) := by
        simp [Pi.single_apply]

lemma mem_ker_toAHom_iff (k : L.LZ) :
    k ∈ L.toAHom.ker ↔ ∃ v : L.LZ, L.G *ᵥ v = k := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hk
    have hzero : L.mkA (L.sumDual k) = 0 := by
      rw [← L.toAHom_apply_eq_mkA_sumDual k]
      exact hk
    have hmem : (L.sumDual k).1 ∈ L.intLattice := by
      change (QuotientAddGroup.mk (L.sumDual k) : L.A) = 0 at hzero
      rw [QuotientAddGroup.eq_zero_iff, L.mem_intSubgroup_iff] at hzero
      exact hzero
    obtain ⟨v, hv⟩ := (L.mem_intLattice_iff (L.sumDual k).1).mp hmem
    refine ⟨v, ?_⟩
    have hEq : L.ofInt (L.G *ᵥ v) = L.ofInt k := by
      rw [← L.GQ_mulVec_ofInt v, ← hv, L.GQ_mulVec_sumDual]
    funext i
    have hi := congrFun hEq i
    simpa [EvenLattice.ofInt_apply] using hi
  · rintro ⟨v, hv⟩
    rw [← hv, L.toAHom_apply_eq_mkA_sumDual]
    have hsum : (L.sumDual (L.G *ᵥ v)).1 = L.ofInt v := by
      apply L.GQ_mulVec_injective
      simp [L.GQ_mulVec_sumDual, L.GQ_mulVec_ofInt]
    change (QuotientAddGroup.mk (L.sumDual (L.G *ᵥ v)) : L.A) = 0
    rw [QuotientAddGroup.eq_zero_iff, L.mem_intSubgroup_iff, L.mem_intLattice_iff]
    exact ⟨v, hsum⟩

/-- The kernel of `toAHom : ℤⁿ → A_L` is exactly the column lattice `G ℤⁿ`. -/
theorem ker_toAHom_eq_range_mulVec :
    L.toAHom.ker = (LinearMap.range (Matrix.mulVecLin L.G)).toAddSubgroup := by
  ext k
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  constructor
  · intro hk
    obtain ⟨v, hv⟩ := (L.mem_ker_toAHom_iff k).mp hk
    exact ⟨v, by simpa [Matrix.mulVecLin_apply] using hv⟩
  · rintro ⟨v, hv⟩
    exact (L.mem_ker_toAHom_iff k).mpr ⟨v, by simpa [Matrix.mulVecLin_apply] using hv⟩

lemma mulVecLin_injective : Function.Injective (Matrix.mulVecLin L.G) := by
  intro v w hvw
  have hvw' : L.G *ᵥ v = L.G *ᵥ w := by simpa [Matrix.mulVecLin_apply] using hvw
  have hsub : L.G *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw', sub_self]
  have h1 : L.GQ *ᵥ L.ofInt (v - w) = 0 := by
    rw [L.GQ_mulVec_ofInt, hsub]
    ext i
    simp [EvenLattice.ofInt_apply]
  have h2 : L.ofInt (v - w) = 0 := by
    apply L.GQ_mulVec_injective
    simpa using h1
  funext i
  have hi := congrFun h2 i
  have hi' : (v i : ℚ) - (w i : ℚ) = 0 := by
    simpa [EvenLattice.ofInt_apply, Pi.sub_apply] using hi
  have hi'' : (v i : ℚ) = (w i : ℚ) := sub_eq_zero.mp hi'
  exact_mod_cast hi''

lemma det_mulVecLin :
    LinearMap.det (Matrix.mulVecLin L.G) = L.G.det := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin L.n)) (Matrix.mulVecLin L.G)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp [Pi.basisFun_apply, Pi.basisFun_repr]

/-- Paper B §1: the discriminant group has order `|det G|`. -/
theorem card_A_eq_det_natAbs : Nat.card L.A = L.G.det.natAbs := by
  let N : Submodule ℤ L.LZ := LinearMap.range (Matrix.mulVecLin L.G)
  have hinj : Function.Injective (Matrix.mulVecLin L.G) := L.mulVecLin_injective
  let e : L.LZ ≃ₗ[ℤ] ↥N := LinearEquiv.ofInjective _ hinj
  have h := Submodule.natAbs_det_equiv N e
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : L.LZ →+ ↥N) =
      Matrix.mulVecLin L.G := by
    ext x
    rfl
  rw [hcomp, L.det_mulVecLin] at h
  have hker : N.toAddSubgroup = L.toAHom.ker := L.ker_toAHom_eq_range_mulVec.symm
  have h1 : Nat.card (L.LZ ⧸ L.toAHom.ker) = Nat.card L.A :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective L.toAHom L.toAHom_surjective).toEquiv
  have h2 : Nat.card (L.LZ ⧸ N.toAddSubgroup) = Nat.card (L.LZ ⧸ L.toAHom.ker) :=
    Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv
  have hcard : Nat.card L.A = Nat.card (L.LZ ⧸ N.toAddSubgroup) :=
    (h2.trans h1).symm
  rw [hcard]
  exact h.symm

/-- `Fintype.card` form of `|A_L| = |det G|`. -/
theorem card_A_eq_det_natAbs_fintype [Fintype L.A] :
    Fintype.card L.A = L.G.det.natAbs := by
  rw [← Nat.card_eq_fintype_card]
  exact L.card_A_eq_det_natAbs

end EvenLattice
end AutLiftCore

/-! ## Axiom audit for the new cardinality theorem -/
#print axioms AutLiftCore.EvenLattice.ker_toAHom_eq_range_mulVec
#print axioms AutLiftCore.EvenLattice.card_A_eq_det_natAbs
#print axioms AutLiftCore.EvenLattice.card_A_eq_det_natAbs_fintype

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

/-! ### `O(L)` as a matrix / `GL_n(ℤ)` subgroup -/

/-- Every integral Gram-isometry matrix has unit determinant (`det = ±1`). -/
lemma isUnit_det_of_gram (M : Matrix (Fin L.n) (Fin L.n) ℤ)
    (hM : Mᵀ * L.G * M = L.G) : IsUnit M.det := by
  have hdetG : (Mᵀ * L.G * M).det = L.G.det := by rw [hM]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdetG
  have hsq : M.det * M.det * L.G.det = L.G.det := by
    calc M.det * M.det * L.G.det = M.det * L.G.det * M.det := by ring
      _ = L.G.det := hdetG
  have hsub : (M.det * M.det - 1) * L.G.det = 0 := by
    rw [sub_mul, one_mul, hsq, sub_self]
  have hdet : M.det * M.det = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right L.det_ne_zero)
  exact IsUnit.of_mul_eq_one M.det hdet

/-- The matrix model of `O(L)`: matrices `M` with `Mᵀ G M = G`. -/
noncomputable def OLMatrixEquiv :
    OL L ≃ { M : Matrix (Fin L.n) (Fin L.n) ℤ // Mᵀ * L.G * M = L.G } where
  toFun e := ⟨L.autMatrix e.1, (L.mem_OL_iff e.1).mp e.2⟩
  invFun M := Classical.choose (L.exists_OL_of_matrix M.1 M.2)
  left_inv e := by
    apply Subtype.ext
    apply L.autMatrix_injective
    exact Classical.choose_spec (L.exists_OL_of_matrix (L.autMatrix e.1)
      ((L.mem_OL_iff e.1).mp e.2))
  right_inv M := by
    apply Subtype.ext
    exact Classical.choose_spec (L.exists_OL_of_matrix M.1 M.2)

/-- The `GL_n(ℤ)` model of `O(L)`: invertible matrices preserving the Gram matrix. -/
noncomputable def OLMatrixEquivGL :
    OL L ≃ { M : Matrix.GeneralLinearGroup (Fin L.n) ℤ //
      (M : Matrix (Fin L.n) (Fin L.n) ℤ)ᵀ * L.G *
        (M : Matrix (Fin L.n) (Fin L.n) ℤ) = L.G } where
  toFun e :=
    let hM : (L.autMatrix e.1)ᵀ * L.G * L.autMatrix e.1 = L.G :=
      (L.mem_OL_iff e.1).mp e.2
    ⟨Matrix.GeneralLinearGroup.mk'' (L.autMatrix e.1) (L.isUnit_det_of_gram _ hM),
      by simpa using hM⟩
  invFun M :=
    Classical.choose (L.exists_OL_of_matrix (M.1 : Matrix (Fin L.n) (Fin L.n) ℤ) M.2)
  left_inv e := by
    apply Subtype.ext
    apply L.autMatrix_injective
    have hM : (L.autMatrix e.1)ᵀ * L.G * L.autMatrix e.1 = L.G :=
      (L.mem_OL_iff e.1).mp e.2
    exact Classical.choose_spec (L.exists_OL_of_matrix (L.autMatrix e.1) hM)
  right_inv M := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hspec := Classical.choose_spec
      (L.exists_OL_of_matrix (M.1 : Matrix (Fin L.n) (Fin L.n) ℤ) M.2)
    exact congrFun (congrFun hspec i) j

/-- Every matrix in `O(L)` has determinant `±1`. -/
theorem det_autMatrix_eq_one_or_neg_one (e : OL L) :
    (L.autMatrix e.1).det = 1 ∨ (L.autMatrix e.1).det = -1 := by
  have hM : (L.autMatrix e.1)ᵀ * L.G * L.autMatrix e.1 = L.G :=
    (L.mem_OL_iff e.1).mp e.2
  have hdetG : ((L.autMatrix e.1)ᵀ * L.G * L.autMatrix e.1).det = L.G.det := by rw [hM]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdetG
  have hsq : (L.autMatrix e.1).det * (L.autMatrix e.1).det * L.G.det = L.G.det := by
    calc (L.autMatrix e.1).det * (L.autMatrix e.1).det * L.G.det
        = (L.autMatrix e.1).det * L.G.det * (L.autMatrix e.1).det := by ring
      _ = L.G.det := hdetG
  have hsub : ((L.autMatrix e.1).det * (L.autMatrix e.1).det - 1) * L.G.det = 0 := by
    rw [sub_mul, one_mul, hsq, sub_self]
  have hdet : (L.autMatrix e.1).det * (L.autMatrix e.1).det = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right L.det_ne_zero)
  have hfactor : ((L.autMatrix e.1).det - 1) * ((L.autMatrix e.1).det + 1) = 0 := by
    calc ((L.autMatrix e.1).det - 1) * ((L.autMatrix e.1).det + 1)
        = (L.autMatrix e.1).det * (L.autMatrix e.1).det - 1 := by ring
      _ = 0 := by rw [hdet]; ring
  rcases mul_eq_zero.mp hfactor with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

/-! ### Quotient form of the exact sequence (1.1) -/

/-- Unconditional first isomorphism theorem for `π_L : O(L) → Q`:
`O(L)/O_#(L)` is the image `π_L(O(L))`. -/
noncomputable def quotientOshEquivRange :
    (OL L ⧸ L.Osh) ≃+ L.pi.range :=
  QuotientAddGroup.quotientKerEquivRange L.pi

/-- Under surjectivity, `O(L)/O_#(L) ≃+ Q = Aut(A_L, q_L)`. -/
noncomputable def quotientOshEquivQ (h : L.PiSurjective) :
    (OL L ⧸ L.Osh) ≃+ PaperB.QAut L.discForm :=
  QuotientAddGroup.quotientKerEquivOfSurjective L.pi h

end EvenLattice
end AutLiftCore

namespace PaperB
namespace SectionsH1

variable {G Q : Type*} [Group G] [Group Q]

/-- A section of a group homomorphism `π : G →* Q`. -/
def IsSection (π : G →* Q) (s : Q →* G) : Prop :=
  π.comp s = MonoidHom.id Q

/-- Non-abelian 1-cocycles for the section-parametrisation
`s(q) = s₀(q) n(q)` of Paper B, Lemma 1.1: the cocycle identity is
`n(q₁ q₂) = s₀(q₂)⁻¹ n(q₁) s₀(q₂) n(q₂)` (a cocycle for the right action
`n · q = s₀(q)⁻¹ n s₀(q)` of `Q` on `N = ker π`). -/
def IsCocycle (π : G →* Q) (s0 : Q →* G) (n : Q → π.ker) : Prop :=
  (n 1 : G) = 1 ∧ ∀ q₁ q₂ : Q,
    (n (q₁ * q₂) : G) =
      (s0 q₂)⁻¹ * (n q₁ : G) * s0 q₂ * (n q₂ : G)

/-- The cocycle attached to a section `s` by `n(q) = s₀(q)⁻¹ s(q)`. -/
noncomputable def sectionToCocycle (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (s : Q →* G) (hs : IsSection π s) :
    Q → π.ker :=
  fun q => ⟨(s0 q)⁻¹ * s q, by
    change π ((s0 q)⁻¹ * s q) = 1
    have h0 : π (s0 q) = q := by
      have := congrArg (fun f : Q →* Q => f q) hs0
      simpa [IsSection] using this
    have h1 : π (s q) = q := by
      have := congrArg (fun f : Q →* Q => f q) hs
      simpa [IsSection] using this
    rw [map_mul, map_inv, h0, h1, inv_mul_cancel]⟩

lemma sectionToCocycle_isCocycle (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (s : Q →* G) (hs : IsSection π s) :
    IsCocycle π s0 (sectionToCocycle π s0 hs0 s hs) := by
  constructor
  · change (s0 1)⁻¹ * s 1 = 1
    simp
  · intro q₁ q₂
    change (s0 (q₁ * q₂))⁻¹ * s (q₁ * q₂) =
      (s0 q₂)⁻¹ * ((s0 q₁)⁻¹ * s q₁) * s0 q₂ *
        ((s0 q₂)⁻¹ * s q₂)
    rw [map_mul s0 q₁ q₂, map_mul s q₁ q₂]
    group

/-- The section attached to a cocycle `n` by `s(q) = s₀(q) n(q)`. -/
def cocycleToSection (π : G →* Q) (s0 : Q →* G) (n : Q → π.ker)
    (hn : IsCocycle π s0 n) : Q →* G where
  toFun q := s0 q * (n q : G)
  map_one' := by
    rw [hn.1, mul_one, map_one]
  map_mul' q₁ q₂ := by
    rw [map_mul s0 q₁ q₂, hn.2 q₁ q₂]
    group

lemma cocycleToSection_isSection (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (n : Q → π.ker) (hn : IsCocycle π s0 n) :
    IsSection π (cocycleToSection π s0 n hn) := by
  apply MonoidHom.ext
  intro q
  change π (s0 q * (n q : G)) = q
  have h0 : π (s0 q) = q := by
    have := congrArg (fun f : Q →* Q => f q) hs0
    simpa [IsSection] using this
  have hnq : π (n q : G) = 1 := (n q).2
  rw [map_mul, h0, hnq, mul_one]

/-- Paper B, Lemma 1.1 (first claim, group-theoretic form): after fixing a
section `s₀`, sections of `π` are in bijection with `Z¹(Q,N)`, via
`s(q) = s₀(q) n(q)`. -/
noncomputable def sectionEquivCocycle (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) :
    {s : Q →* G // IsSection π s} ≃
      {n : Q → π.ker // IsCocycle π s0 n} where
  toFun s :=
    ⟨sectionToCocycle π s0 hs0 s.1 s.2,
      sectionToCocycle_isCocycle π s0 hs0 s.1 s.2⟩
  invFun n :=
    ⟨cocycleToSection π s0 n.1 n.2,
      cocycleToSection_isSection π s0 hs0 n.1 n.2⟩
  left_inv s := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    change s0 q * ((s0 q)⁻¹ * s.1 q) = s.1 q
    group
  right_inv n := by
    apply Subtype.ext
    funext q
    apply Subtype.ext
    change (s0 q)⁻¹ * (s0 q * (n.1 q : G)) = (n.1 q : G)
    group

/-- Evaluation identity for the bijection: the cocycle of `s` at `q` is
`s₀(q)⁻¹ s(q)`. -/
@[simp] lemma sectionEquivCocycle_apply (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (s : {s : Q →* G // IsSection π s}) (q : Q) :
    ((sectionEquivCocycle π s0 hs0 s).1 q : G) = (s0 q)⁻¹ * s.1 q := rfl

/-- The section built from a cocycle evaluates as `s(q) = s₀(q) n(q)`. -/
@[simp] lemma sectionEquivCocycle_symm_apply (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (n : {n : Q → π.ker // IsCocycle π s0 n}) (q : Q) :
    ((sectionEquivCocycle π s0 hs0).symm n).1 q = s0 q * (n.1 q : G) := rfl

/-! ### The `Q ≅ C₂` clause -/

/-- For `Q` of order `2` with nontrivial element `t`, sections of `π` are in
bijection with involutions `g ∈ G \ ker π`. -/
noncomputable def sectionsEquivInvolutions
    (π : G →* Q) (t : Q) (ht : t ≠ 1) (ht2 : t * t = 1)
    (hQ : ∀ q : Q, q = 1 ∨ q = t) :
    {s : Q →* G // IsSection π s} ≃
      {g : G // g * g = 1 ∧ g ∉ π.ker} where
  toFun s :=
    ⟨s.1 t, by
      constructor
      · rw [← map_mul s.1 t t, ht2, map_one]
      · intro hg
        have hπ : π (s.1 t) = t := by
          have := congrArg (fun f : Q →* Q => f t) s.2
          simpa [IsSection] using this
        rw [MonoidHom.mem_ker] at hg
        exact ht (by rw [← hπ, hg])⟩
  invFun g := by
    classical
    refine ⟨{
      toFun := fun q => if q = 1 then 1 else g.1,
      map_one' := by simp,
      map_mul' := by
        intro q1 q2
        rcases hQ q1 with h1 | h1 <;> rcases hQ q2 with h2 | h2
        · rw [h1, h2]; simp
        · rw [h1, h2]; simp [ht]
        · rw [h1, h2]; simp [g.2.1, ht]
        · rw [h1, h2]; simp [g.2.1, ht2, ht] }, ?_⟩
    apply MonoidHom.ext
    intro q
    rcases hQ q with h | h
    · rw [h]
      simp
    · rw [h]
      have hπg : π g.1 ≠ 1 := by
        intro h0
        exact g.2.2 (by rw [MonoidHom.mem_ker]; exact h0)
      have hπg' : π g.1 = t := by
        rcases hQ (π g.1) with h0 | h0
        · exact (hπg h0).elim
        · exact h0
      simp [ht, hπg']
  left_inv s := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    rcases hQ q with h | h
    · rw [h]; simp
    · rw [h]; simp [ht]
  right_inv g := by
    apply Subtype.ext
    simp [ht]

/-- For `Q ≅ C₂` and `N = ker π ≠ G`, `N`-conjugacy and `G`-conjugacy agree
on the set of sections (identified with involutions outside `N`). -/
theorem conj_equiv_of_C2
    (π : G →* Q) (t : Q) (ht : t ≠ 1) (ht2 : t * t = 1)
    (hQ : ∀ q : Q, q = 1 ∨ q = t)
    (g₁ g₂ : G) (hg₁ : g₁ * g₁ = 1) (hg₁N : g₁ ∉ π.ker)
    (hg₂ : g₂ * g₂ = 1) (hg₂N : g₂ ∉ π.ker) :
    (∃ h : G, g₁ = h * g₂ * h⁻¹) ↔
      (∃ n : π.ker, g₁ = (n : G) * g₂ * (n : G)⁻¹) := by
  constructor
  · rintro ⟨h, hh⟩
    by_cases hN : h ∈ π.ker
    · exact ⟨⟨h, hN⟩, hh⟩
    · have hπh : π h = t := by
        have hne : π h ≠ 1 := by
          intro h1
          exact hN (by rw [MonoidHom.mem_ker]; exact h1)
        rcases hQ (π h) with h0 | h0
        · exact (hne h0).elim
        · exact h0
      have hπg₂ : π g₂ = t := by
        have hne : π g₂ ≠ 1 := by
          intro h1
          exact hg₂N (by rw [MonoidHom.mem_ker]; exact h1)
        rcases hQ (π g₂) with h0 | h0
        · exact (hne h0).elim
        · exact h0
      let n : π.ker := ⟨h * g₂, by
        rw [MonoidHom.mem_ker, map_mul, hπh, hπg₂, ht2]⟩
      refine ⟨n, ?_⟩
      change g₁ = (h * g₂) * g₂ * (h * g₂)⁻¹
      rw [hh]
      group
  · rintro ⟨n, hn⟩
    exact ⟨n.1, hn⟩

end SectionsH1
end PaperB

namespace PaperB
namespace SectionsH1

variable {G Q : Type*} [Group G] [Group Q]

/-! ### The right action of `Q` on `N = ker π` and coboundaries -/

/-- The right action of `Q` on `N = ker π` induced by a section `s₀`:
`n · q = s₀(q)⁻¹ n s₀(q)`. -/
def actRight (π : G →* Q) (s0 : Q →* G) (n : π.ker) (q : Q) : π.ker :=
  ⟨(s0 q)⁻¹ * (n : G) * s0 q, by
    rw [MonoidHom.mem_ker]
    change π ((s0 q)⁻¹ * (n : G) * s0 q) = 1
    rw [map_mul, map_mul, map_inv]
    have hn : π (n : G) = 1 := n.2
    rw [hn]
    group⟩

@[simp] lemma actRight_coe (π : G →* Q) (s0 : Q →* G) (n : π.ker) (q : Q) :
    ((actRight π s0 n q : π.ker) : G) = (s0 q)⁻¹ * (n : G) * s0 q := rfl

lemma actRight_one (π : G →* Q) (s0 : Q →* G) (n : π.ker) :
    actRight π s0 n 1 = n := by
  apply Subtype.ext
  simp

lemma actRight_mul (π : G →* Q) (s0 : Q →* G) (n : π.ker) (q₁ q₂ : Q) :
    actRight π s0 (actRight π s0 n q₁) q₂ = actRight π s0 n (q₁ * q₂) := by
  apply Subtype.ext
  simp only [actRight_coe, map_mul]
  group

lemma actRight_mul_arg (π : G →* Q) (s0 : Q →* G) (n₁ n₂ : π.ker) (q : Q) :
    actRight π s0 (n₁ * n₂) q = actRight π s0 n₁ q * actRight π s0 n₂ q := by
  apply Subtype.ext
  simp only [actRight_coe, Subgroup.coe_mul]
  group

/-- A coboundary relation between two cocycles: `n' = δ_k n` where
`n'(q) = (k · q)⁻¹ n(q) k`. This is precisely conjugation of the associated
sections by `k⁻¹ ∈ N`. -/
def IsCoboundary (π : G →* Q) (s0 : Q →* G) (n n' : Q → π.ker) : Prop :=
  ∃ k : π.ker, ∀ q : Q,
    (n' q : G) = ((actRight π s0 k q : π.ker) : G)⁻¹ * (n q : G) * (k : G)

/-- A coboundary transform of a cocycle is again a cocycle. -/
lemma isCocycle_of_coboundary (π : G →* Q) (s0 : Q →* G) {n n' : Q → π.ker}
    (hn : IsCocycle π s0 n) (h : IsCoboundary π s0 n n') :
    IsCocycle π s0 n' := by
  rcases h with ⟨k, hk⟩
  constructor
  · rw [hk 1]
    simp [hn.1, actRight_coe]
  · intro q₁ q₂
    rw [hk (q₁ * q₂), hk q₁, hk q₂, hn.2 q₁ q₂]
    simp only [actRight_coe, map_mul]
    group

/-- Conjugation by an element of `N` on sections: `s'(q) = k s(q) k⁻¹`. -/
def SectionNConj (π : G →* Q) (s s' : {s : Q →* G // IsSection π s}) : Prop :=
  ∃ k : π.ker, ∀ q : Q, s'.1 q = (k : G) * s.1 q * (k : G)⁻¹

lemma sectionNConj_equivalence (π : G →* Q) :
    Equivalence (SectionNConj π) := by
  constructor
  · intro s
    refine ⟨1, ?_⟩
    intro q
    simp
  · intro s₁ s₂ ⟨k, hk⟩
    refine ⟨k⁻¹, ?_⟩
    intro q
    rw [hk q]
    simp only [Subgroup.coe_inv]
    group
  · intro s₁ s₂ s₃ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨k₂ * k₁, ?_⟩
    intro q
    rw [h₂ q, h₁ q]
    simp only [Subgroup.coe_mul]
    group

/-- The setoid of `N`-conjugacy classes of sections. -/
def sectionNConjSetoid (π : G →* Q) : Setoid {s : Q →* G // IsSection π s} :=
  ⟨SectionNConj π, sectionNConj_equivalence π⟩

lemma sectionToCocycle_conj (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (s s' : Q →* G) (hs : IsSection π s) (hs' : IsSection π s') (k : π.ker)
    (h : ∀ q, s' q = (k : G) * s q * (k : G)⁻¹) :
    IsCoboundary π s0 (sectionToCocycle π s0 hs0 s hs)
      (sectionToCocycle π s0 hs0 s' hs') := by
  refine ⟨k⁻¹, ?_⟩
  intro q
  change (s0 q)⁻¹ * s' q =
    ((actRight π s0 k⁻¹ q : π.ker) : G)⁻¹ * ((s0 q)⁻¹ * s q) * (k⁻¹ : G)
  rw [h q]
  simp only [actRight_coe, Subgroup.coe_inv]
  group

lemma cocycle_conj_section (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (s s' : Q →* G) (hs : IsSection π s) (hs' : IsSection π s')
    (h : IsCoboundary π s0 (sectionToCocycle π s0 hs0 s hs)
      (sectionToCocycle π s0 hs0 s' hs')) :
    SectionNConj π ⟨s, hs⟩ ⟨s', hs'⟩ := by
  rcases h with ⟨k0, hk0⟩
  refine ⟨k0⁻¹, ?_⟩
  intro q
  have hq := hk0 q
  change (s0 q)⁻¹ * s' q =
    ((actRight π s0 k0 q : π.ker) : G)⁻¹ * ((s0 q)⁻¹ * s q) * (k0 : G) at hq
  simp only [actRight_coe] at hq
  have hcalc : s' q = (k0⁻¹ : G) * s q * ((k0⁻¹ : G)⁻¹) := by
    calc s' q = s0 q * ((s0 q)⁻¹ * s' q) := by group
      _ = s0 q * ((((s0 q)⁻¹ * (k0 : G) * s0 q)⁻¹) *
            ((s0 q)⁻¹ * s q) * (k0 : G)) := by rw [hq]
      _ = (k0⁻¹ : G) * s q * ((k0⁻¹ : G)⁻¹) := by group
  simpa [Subgroup.coe_inv] using hcalc

/-- The setoid of non-abelian `H¹(Q,N)` for the right action determined by
`s₀`: cocycles modulo coboundaries. -/
def h1Setoid (π : G →* Q) (s0 : Q →* G) :
    Setoid {n : Q → π.ker // IsCocycle π s0 n} :=
  { r := fun n n' => IsCoboundary π s0 n.1 n'.1
    iseqv := by
      constructor
      · intro n
        refine ⟨1, ?_⟩
        intro q
        simp [actRight_coe]
      · intro n n' ⟨k, hk⟩
        refine ⟨k⁻¹, ?_⟩
        intro q
        have hkq := hk q
        simp only [actRight_coe, Subgroup.coe_inv] at hkq ⊢
        rw [hkq]
        group
      · intro n n' n'' ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
        refine ⟨k₁ * k₂, ?_⟩
        intro q
        have h1 := h₁ q
        have h2 := h₂ q
        have harg : ((actRight π s0 (k₁ * k₂) q : π.ker) : G) =
            ((actRight π s0 k₁ q : π.ker) : G) *
              ((actRight π s0 k₂ q : π.ker) : G) := by
          simpa using congrArg Subtype.val (actRight_mul_arg π s0 k₁ k₂ q)
        rw [h2, h1, harg]
        simp only [_root_.mul_inv_rev, Subgroup.coe_mul]
        group }

/-- The non-abelian cohomology set `H¹(Q,N)` (as a quotient type). -/
def H1 (π : G →* Q) (s0 : Q →* G) : Type _ :=
  Quotient (h1Setoid π s0)

/-- Paper B, Lemma 1.1 (second claim): after fixing a section `s₀`, the set of
sections modulo `N`-conjugacy is `H¹(Q,N)` (the quotient of `Z¹(Q,N)` by
coboundaries). -/
noncomputable def sectionsModNConjEquivH1
    (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0) :
    Quotient (sectionNConjSetoid π) ≃ H1 π s0 :=
  Quotient.congr (sectionEquivCocycle π s0 hs0) (by
    intro s s'
    constructor
    · rintro ⟨k, hk⟩
      exact sectionToCocycle_conj π s0 hs0 s.1 s'.1 s.2 s'.2 k hk
    · intro h
      exact cocycle_conj_section π s0 hs0 s.1 s'.1 s.2 s'.2 h)

end SectionsH1
end PaperB

namespace PaperB
namespace SectionsH1

variable {G Q : Type*} [Group G] [Group Q]

lemma IsSection.apply {π : G →* Q} {s : Q →* G} (hs : IsSection π s) (q : Q) :
    π (s q) = q := by
  have := congrArg (fun f : Q →* Q => f q) hs
  simpa [IsSection] using this

/-! ### The `Q`-action on sections and on `H¹` -/

/-- The `Q`-action on sections: `q₀` acts by conjugating the values of `s`
according to the inner automorphism `q ↦ q₀⁻¹ q q₀` of `Q`. -/
noncomputable def actSectionQ (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (q0 : Q) (s : {s : Q →* G // IsSection π s}) :
    {s : Q →* G // IsSection π s} :=
  ⟨{ toFun := fun q => s0 q0 * s.1 (q0⁻¹ * q * q0) * (s0 q0)⁻¹,
     map_one' := by
       have h1 : q0⁻¹ * (1 : Q) * q0 = 1 := by group
       rw [h1, map_one s.1]
       group
     map_mul' := by
       intro q1 q2
       have harg : q0⁻¹ * (q1 * q2) * q0 =
           (q0⁻¹ * q1 * q0) * (q0⁻¹ * q2 * q0) := by group
       rw [harg, map_mul s.1]
       group },
   by
     apply MonoidHom.ext
     intro q
     change π (s0 q0 * s.1 (q0⁻¹ * q * q0) * (s0 q0)⁻¹) = q
     rw [map_mul, map_mul, map_inv, hs0.apply q0,
       s.2.apply (q0⁻¹ * q * q0)]
     group⟩

@[simp] lemma actSectionQ_apply (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (q0 : Q) (s : {s : Q →* G // IsSection π s}) (q : Q) :
    (actSectionQ π s0 hs0 q0 s).1 q = s0 q0 * s.1 (q0⁻¹ * q * q0) * (s0 q0)⁻¹ := rfl

/-- The cocycle action corresponding to `actSectionQ`. -/
def actCocycle (π : G →* Q) (s0 : Q →* G) (q0 : Q) (n : Q → π.ker) :
    Q → π.ker :=
  fun q => ⟨s0 q0 * (n (q0⁻¹ * q * q0) : G) * (s0 q0)⁻¹, by
    rw [MonoidHom.mem_ker]
    change π (s0 q0 * (n (q0⁻¹ * q * q0) : G) * (s0 q0)⁻¹) = 1
    rw [map_mul, map_mul, map_inv]
    have hn : π (n (q0⁻¹ * q * q0) : G) = 1 := (n (q0⁻¹ * q * q0)).2
    rw [hn]
    group⟩

@[simp] lemma actCocycle_coe (π : G →* Q) (s0 : Q →* G) (q0 : Q)
    (n : Q → π.ker) (q : Q) :
    ((actCocycle π s0 q0 n q : π.ker) : G) =
      s0 q0 * (n (q0⁻¹ * q * q0) : G) * (s0 q0)⁻¹ := rfl

lemma sectionToCocycle_actSectionQ (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (q0 : Q) (s : {s : Q →* G // IsSection π s}) :
    sectionToCocycle π s0 hs0 (actSectionQ π s0 hs0 q0 s).1
        (actSectionQ π s0 hs0 q0 s).2 =
      actCocycle π s0 q0 (sectionToCocycle π s0 hs0 s.1 s.2) := by
  funext q
  apply Subtype.ext
  simp only [sectionToCocycle, actSectionQ_apply, actCocycle_coe]
  -- unfold the section values and simplify
  change (s0 q)⁻¹ * (s0 q0 * s.1 (q0⁻¹ * q * q0) * (s0 q0)⁻¹) =
    s0 q0 * ((s0 (q0⁻¹ * q * q0))⁻¹ * s.1 (q0⁻¹ * q * q0)) * (s0 q0)⁻¹
  -- use s0(q0⁻¹ q q0) = s0 q0⁻¹ * s0 q * s0 q0
  have hs0q : s0 (q0⁻¹ * q * q0) = (s0 q0)⁻¹ * s0 q * s0 q0 := by
    rw [map_mul, map_mul, map_inv]
  rw [hs0q]
  group

lemma sectionToCocycle_actSectionQ_isCocycle (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) (q0 : Q) (s : {s : Q →* G // IsSection π s}) :
    IsCocycle π s0 (actCocycle π s0 q0 (sectionToCocycle π s0 hs0 s.1 s.2)) := by
  rw [← sectionToCocycle_actSectionQ π s0 hs0 q0 s]
  exact sectionToCocycle_isCocycle π s0 hs0 _ _

end SectionsH1
end PaperB

namespace PaperB
namespace SectionsH1

variable {G Q : Type*} [Group G] [Group Q]

/-- A coboundary transform commutes with the `Q`-action on cocycles. -/
lemma isCoboundary_actCocycle (π : G →* Q) (s0 : Q →* G) (q0 : Q)
    {n n' : Q → π.ker} (h : IsCoboundary π s0 n n') :
    IsCoboundary π s0 (actCocycle π s0 q0 n) (actCocycle π s0 q0 n') := by
  rcases h with ⟨k, hk⟩
  let k' : π.ker := ⟨s0 q0 * (k : G) * (s0 q0)⁻¹, by
    rw [MonoidHom.mem_ker]
    change π (s0 q0 * (k : G) * (s0 q0)⁻¹) = 1
    rw [map_mul, map_mul, map_inv]
    have hk1 : π (k : G) = 1 := k.2
    rw [hk1]
    group⟩
  refine ⟨k', ?_⟩
  intro q
  change s0 q0 * (n' (q0⁻¹ * q * q0) : G) * (s0 q0)⁻¹ =
    ((actRight π s0 k' q : π.ker) : G)⁻¹ *
      (s0 q0 * (n (q0⁻¹ * q * q0) : G) * (s0 q0)⁻¹) * (k' : G)
  rw [show (n' (q0⁻¹ * q * q0) : G) =
      ((actRight π s0 k (q0⁻¹ * q * q0) : π.ker) : G)⁻¹ *
        (n (q0⁻¹ * q * q0) : G) * (k : G) from hk _]
  have hs0q : s0 (q0⁻¹ * q * q0) = (s0 q0)⁻¹ * s0 q * s0 q0 := by
    rw [map_mul, map_mul, map_inv]
  simp only [actRight_coe, k', hs0q]
  group

/-- The `Q`-action on cocycles preserves the cocycle identity. -/
lemma isCocycle_actCocycle (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (q0 : Q) {n : Q → π.ker} (hn : IsCocycle π s0 n) :
    IsCocycle π s0 (actCocycle π s0 q0 n) := by
  let s : {s : Q →* G // IsSection π s} :=
    ⟨cocycleToSection π s0 n hn, cocycleToSection_isSection π s0 hs0 n hn⟩
  have hs : sectionToCocycle π s0 hs0 s.1 s.2 = n := by
    funext q
    apply Subtype.ext
    change (s0 q)⁻¹ * (s0 q * (n q : G)) = (n q : G)
    group
  rw [← hs]
  exact sectionToCocycle_actSectionQ_isCocycle π s0 hs0 q0 s

/-- The induced `Q`-action on the cohomology set `H¹(Q,N)`. -/
noncomputable def actH1 (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (q0 : Q) : H1 π s0 → H1 π s0 :=
  Quotient.map
    (fun n : {n : Q → π.ker // IsCocycle π s0 n} =>
      ⟨actCocycle π s0 q0 n.1, isCocycle_actCocycle π s0 hs0 q0 n.2⟩)
    (by
      intro n n' h
      exact isCoboundary_actCocycle π s0 q0 h)

/-- A section maps to its class in `H¹(Q,N)`. -/
noncomputable def sectionToH1 (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (s : {s : Q →* G // IsSection π s}) : H1 π s0 :=
  Quotient.mk (h1Setoid π s0)
    ⟨sectionToCocycle π s0 hs0 s.1 s.2,
      sectionToCocycle_isCocycle π s0 hs0 s.1 s.2⟩

lemma actH1_sectionToH1 (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (q0 : Q) (s : {s : Q →* G // IsSection π s}) :
    actH1 π s0 hs0 q0 (sectionToH1 π s0 hs0 s) =
      sectionToH1 π s0 hs0 (actSectionQ π s0 hs0 q0 s) := by
  apply Quotient.sound
  refine ⟨1, ?_⟩
  intro q
  have hfun := congrFun (sectionToCocycle_actSectionQ π s0 hs0 q0 s) q
  have hval := congrArg (fun x : π.ker => (x : G)) hfun
  simpa [actH1, Quotient.map, actRight_coe] using hval

/-- The `Q`-orbit relation on `H¹(Q,N)`. -/
def H1OrbitRel (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (x y : H1 π s0) : Prop :=
  ∃ q : Q, y = actH1 π s0 hs0 q x

end SectionsH1
end PaperB

namespace PaperB
namespace SectionsH1

variable {G Q : Type*} [Group G] [Group Q]

@[simp] lemma actH1_mk (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (q0 : Q) (n : {n : Q → π.ker // IsCocycle π s0 n}) :
    actH1 π s0 hs0 q0 (Quotient.mk (h1Setoid π s0) n) =
      Quotient.mk (h1Setoid π s0)
        ⟨actCocycle π s0 q0 n.1, isCocycle_actCocycle π s0 hs0 q0 n.2⟩ := rfl

lemma actCocycle_one (π : G →* Q) (s0 : Q →* G) (n : Q → π.ker) :
    actCocycle π s0 1 n = n := by
  funext q
  apply Subtype.ext
  simp [actCocycle_coe]

lemma actCocycle_mul (π : G →* Q) (s0 : Q →* G) (q1 q0 : Q) (n : Q → π.ker) :
    actCocycle π s0 q1 (actCocycle π s0 q0 n) = actCocycle π s0 (q1 * q0) n := by
  funext q
  apply Subtype.ext
  simp only [actCocycle_coe, map_mul, map_inv]
  group

lemma actH1_one (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (x : H1 π s0) : actH1 π s0 hs0 1 x = x := by
  induction x using Quotient.inductionOn with
  | h n =>
    rw [actH1_mk]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    intro q
    simp [actCocycle_one, actRight_coe]

lemma actH1_mul (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (q1 q0 : Q) (x : H1 π s0) :
    actH1 π s0 hs0 q1 (actH1 π s0 hs0 q0 x) = actH1 π s0 hs0 (q1 * q0) x := by
  induction x using Quotient.inductionOn with
  | h n =>
    rw [actH1_mk, actH1_mk, actH1_mk]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    intro q
    simp [actCocycle_mul, actRight_coe]

/-- The `Q`-orbit relation on `H¹(Q,N)` is an equivalence relation. -/
lemma h1OrbitRel_equivalence (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0) :
    Equivalence (H1OrbitRel π s0 hs0) := by
  constructor
  · intro x
    refine ⟨1, ?_⟩
    exact (actH1_one π s0 hs0 x).symm
  · rintro x y ⟨q, rfl⟩
    refine ⟨q⁻¹, ?_⟩
    rw [actH1_mul, inv_mul_cancel, actH1_one]
  · rintro x y z ⟨q1, rfl⟩ ⟨q2, rfl⟩
    refine ⟨q2 * q1, ?_⟩
    rw [actH1_mul]

/-- The action of `G` on sections of `π` by conjugating the image subgroup and
compensating the inner automorphism of `Q`. -/
def SectionGConj (π : G →* Q) (s s' : {s : Q →* G // IsSection π s}) : Prop :=
  ∃ g : G, ∀ q : Q,
    s'.1 q = g * s.1 ((π g)⁻¹ * q * (π g)) * g⁻¹

lemma sectionGConj_equivalence (π : G →* Q) :
    Equivalence (SectionGConj π) := by
  constructor
  · intro s
    refine ⟨1, ?_⟩
    intro q
    simp
  · rintro s s' ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    intro q
    have hq := hg ((π g) * q * (π g)⁻¹)
    have hπ : π (g⁻¹) = (π g)⁻¹ := map_inv π g
    rw [hπ]
    simp only [inv_inv]
    rw [hq]
    group
  · rintro s₁ s₂ s₃ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    refine ⟨g₂ * g₁, ?_⟩
    intro q
    rw [h₂ q, h₁ ((π g₂)⁻¹ * q * (π g₂))]
    have hπ : π (g₂ * g₁) = π g₂ * π g₁ := map_mul π g₂ g₁
    rw [hπ]
    group

lemma sectionToH1_eq_of_sectionNConj (π : G →* Q) (s0 : Q →* G)
    (hs0 : IsSection π s0) {s s' : {s : Q →* G // IsSection π s}}
    (h : SectionNConj π s s') :
    sectionToH1 π s0 hs0 s = sectionToH1 π s0 hs0 s' := by
  rcases h with ⟨k, hk⟩
  apply Quotient.sound
  exact sectionToCocycle_conj π s0 hs0 s.1 s'.1 s.2 s'.2 k hk

/-- Paper B, Lemma 1.1 (third claim): `G`-conjugacy classes of sections are the
`Q`-orbits on `H¹(Q,N)`. -/
theorem sectionGConj_iff_H1Orbit (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (s s' : {s : Q →* G // IsSection π s}) :
    SectionGConj π s s' ↔
      H1OrbitRel π s0 hs0 (sectionToH1 π s0 hs0 s) (sectionToH1 π s0 hs0 s') := by
  constructor
  · rintro ⟨g, hg⟩
    let q : Q := π g
    let h : π.ker := ⟨g * (s0 q)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs0.apply q]
      change π g * (π g)⁻¹ = 1
      group⟩
    have hN : SectionNConj π (actSectionQ π s0 hs0 q s) s' := by
      refine ⟨h, ?_⟩
      intro r
      change s'.1 r = (g * (s0 q)⁻¹ : G) *
        (s0 q * s.1 (q⁻¹ * r * q) * (s0 q)⁻¹) * ((g * (s0 q)⁻¹ : G))⁻¹
      rw [show s'.1 r = g * s.1 ((π g)⁻¹ * r * (π g)) * g⁻¹ from hg r]
      simp only [q]
      group
    refine ⟨q, ?_⟩
    rw [actH1_sectionToH1]
    exact (sectionToH1_eq_of_sectionNConj π s0 hs0 hN).symm
  · rintro ⟨q, hq⟩
    rw [actH1_sectionToH1] at hq
    have hB : IsCoboundary π s0
        (sectionToCocycle π s0 hs0 s'.1 s'.2)
        (sectionToCocycle π s0 hs0 (actSectionQ π s0 hs0 q s).1
          (actSectionQ π s0 hs0 q s).2) := Quotient.exact hq
    have hN : SectionNConj π s' (actSectionQ π s0 hs0 q s) :=
      cocycle_conj_section π s0 hs0 s'.1 (actSectionQ π s0 hs0 q s).1
        s'.2 (actSectionQ π s0 hs0 q s).2 hB
    rcases hN with ⟨k, hk⟩
    refine ⟨(k : G)⁻¹ * s0 q, ?_⟩
    have hπg : π ((k : G)⁻¹ * s0 q) = q := by
      rw [map_mul, map_inv, k.2, inv_one, one_mul, hs0.apply q]
    intro r
    rw [hπg]
    have hkr := hk r
    rw [actSectionQ_apply] at hkr
    calc s'.1 r = (k : G)⁻¹ * ((k : G) * s'.1 r * (k : G)⁻¹) * (k : G) := by group
      _ = (k : G)⁻¹ * (s0 q * s.1 (q⁻¹ * r * q) * (s0 q)⁻¹) * (k : G) := by
            rw [← hkr]
      _ = ((k : G)⁻¹ * s0 q) * s.1 (q⁻¹ * r * q) * ((k : G)⁻¹ * s0 q)⁻¹ := by
            group

/-- If `Q` acts trivially on `H¹(Q,N)`, then `G`-conjugacy and `N`-conjugacy
of sections agree (the final parenthetical clause of Lemma 1.1). -/
theorem sectionGConj_iff_sectionNConj_of_trivial
    (π : G →* Q) (s0 : Q →* G) (hs0 : IsSection π s0)
    (htriv : ∀ (q : Q) (x : H1 π s0), actH1 π s0 hs0 q x = x)
    (s s' : {s : Q →* G // IsSection π s}) :
    SectionGConj π s s' ↔ SectionNConj π s s' := by
  rw [sectionGConj_iff_H1Orbit]
  constructor
  · rintro ⟨q, hq⟩
    rw [htriv q] at hq
    have hEq : sectionToH1 π s0 hs0 s = sectionToH1 π s0 hs0 s' := hq.symm
    exact cocycle_conj_section π s0 hs0 s.1 s'.1 s.2 s'.2 (Quotient.exact hEq)
  · intro h
    refine ⟨1, ?_⟩
    rw [htriv 1]
    exact (sectionToH1_eq_of_sectionNConj π s0 hs0 h).symm

end SectionsH1
end PaperB

/-! ## Axiom audit for Lemma 1.1 -/
#print axioms PaperB.SectionsH1.sectionEquivCocycle
#print axioms PaperB.SectionsH1.sectionsEquivInvolutions
#print axioms PaperB.SectionsH1.conj_equiv_of_C2
#print axioms PaperB.SectionsH1.sectionsModNConjEquivH1
#print axioms PaperB.SectionsH1.sectionGConj_iff_H1Orbit
#print axioms PaperB.SectionsH1.sectionGConj_iff_sectionNConj_of_trivial

namespace PaperB
namespace SectionsH1

variable {G Q : Type*} [Group G] [Group Q]

/-- For `Q` of order `2`, `G`-conjugacy and `N`-conjugacy agree on sections. -/
theorem sectionGConj_iff_sectionNConj_of_C2
    (π : G →* Q) (t : Q) (ht : t ≠ 1) (ht2 : t * t = 1)
    (hQ : ∀ q : Q, q = 1 ∨ q = t)
    (s s' : {s : Q →* G // IsSection π s}) :
    SectionGConj π s s' ↔ SectionNConj π s s' := by
  have hcomm : ∀ a b : Q, a * b = b * a := by
    intro a b
    rcases hQ a with ha | ha <;> rcases hQ b with hb | hb <;>
      simp [ha, hb, ht2]
  have hconj : ∀ a q : Q, a⁻¹ * q * a = q := by
    intro a q
    rw [hcomm a⁻¹ q, mul_assoc, inv_mul_cancel, mul_one]
  have hG : SectionGConj π s s' ↔ ∃ g : G, s'.1 t = g * s.1 t * g⁻¹ := by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      have h := hg t
      rw [h]
      rw [hconj (π g) t]
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      intro q
      rw [hconj (π g) q]
      rcases hQ q with rfl | rfl
      · simp
      · exact hg
  have hN : SectionNConj π s s' ↔ ∃ n : π.ker, s'.1 t = (n : G) * s.1 t * (n : G)⁻¹ := by
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, hn t⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      intro q
      rcases hQ q with rfl | rfl
      · simp
      · exact hn
  have hg₁ : s'.1 t * s'.1 t = 1 := by
    rw [← map_mul s'.1 t t, ht2, map_one]
  have hg₂ : s.1 t * s.1 t = 1 := by
    rw [← map_mul s.1 t t, ht2, map_one]
  have hg₁N : s'.1 t ∉ π.ker := by
    intro hmem
    rw [MonoidHom.mem_ker] at hmem
    have h := s'.2.apply t
    rw [hmem] at h
    exact ht h.symm
  have hg₂N : s.1 t ∉ π.ker := by
    intro hmem
    rw [MonoidHom.mem_ker] at hmem
    have h := s.2.apply t
    rw [hmem] at h
    exact ht h.symm
  rw [hG, hN]
  exact conj_equiv_of_C2 π t ht ht2 hQ (s'.1 t) (s.1 t) hg₁ hg₁N hg₂ hg₂N

end SectionsH1
end PaperB

#print axioms PaperB.SectionsH1.sectionGConj_iff_sectionNConj_of_C2
/-! ## Axiom audit for the §1–§3 matrix and quotient additions -/
#print axioms AutLiftCore.EvenLattice.ker_toAHom_eq_range_mulVec
#print axioms AutLiftCore.EvenLattice.card_A_eq_det_natAbs
#print axioms AutLiftCore.EvenLattice.card_A_eq_det_natAbs_fintype
#print axioms AutLiftCore.EvenLattice.isUnit_det_of_gram
#print axioms AutLiftCore.EvenLattice.OLMatrixEquiv
#print axioms AutLiftCore.EvenLattice.OLMatrixEquivGL
#print axioms AutLiftCore.EvenLattice.det_autMatrix_eq_one_or_neg_one
#print axioms AutLiftCore.EvenLattice.quotientOshEquivRange
#print axioms AutLiftCore.EvenLattice.quotientOshEquivQ

/-!
  Paper B, Theorem `thm:r18` and Appendix A.8 (`app:r18`): explicit
  isometry matrix certificate for the rank-18 lattice `L = R + Z h`.
-/

set_option maxHeartbeats 0
set_option linter.unusedVariables false

open Matrix
open scoped BigOperators

namespace PaperB.R18Cert

/-! ### Fast finite sums and matrix multiplication lemmas -/

def sumFin {R : Type*} [AddCommMonoid R] : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

lemma sumFin_eq_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
      simp only [sumFin, Fin.sum_univ_succ]
      rw [ih]

lemma mul_apply_sumFin18 {R : Type*} [Semiring R]
    (A B : Matrix (Fin 18) (Fin 18) R) (i j : Fin 18) :
    (A * B) i j = sumFin 18 (fun k => A i k * B k j) := by
  rw [Matrix.mul_apply, ← sumFin_eq_sum]

lemma mul_apply_sumFin9 {R : Type*} [Semiring R]
    (A B : Matrix (Fin 9) (Fin 9) R) (i j : Fin 9) :
    (A * B) i j = sumFin 9 (fun k => A i k * B k j) := by
  rw [Matrix.mul_apply, ← sumFin_eq_sum]

lemma mulVec_apply_sumFin18 {R : Type*} [Semiring R]
    (A : Matrix (Fin 18) (Fin 18) R) (v : Fin 18 → R) (i : Fin 18) :
    (A *ᵥ v) i = sumFin 18 (fun j => A i j * v j) := by
  rw [Matrix.mulVec, dotProduct, ← sumFin_eq_sum]

lemma dotProduct_eq_sumFin18 (u v : Fin 18 → ℤ) :
    u ⬝ᵥ v = sumFin 18 (fun i => u i * v i) := by
  rw [dotProduct, ← sumFin_eq_sum]

/-! ### The matrices -/

def GRm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

def GLm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![4, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, -1, 1, -1, 0, 1, -1, 1;
     0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

def Cmatm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0;
     3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0;
     3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]

def PC1m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0, 0, 0, 5, -5, 0, 0, 0, 5, 0, 5, -5, 5, -5, 0, 5, -5, 5;
     -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -5, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 10, -5, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10, -5;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 10]

def PC2m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![100, 0, 0, 25, -25, 0, 0, 0, 25, 0, 25, -25, 25, -25, 0, 25, -25, 25;
     0, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     25, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -25, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     25, 0, 0, 0, 0, 0, 0, -25, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 50, -25, 0, 0, 0, 0, 0, 0, 0;
     25, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0, 0;
     -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0, 0;
     25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0, 0;
     -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0, 0;
     25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25, 0;
     -25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50, -25;
     25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -25, 50]

def M4m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3;
     -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -4;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -3;
     -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -4;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
     -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
     -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
     -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -3]

def PM1m : Matrix (Fin 18) (Fin 18) ℤ :=
  !![2, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2;
     1, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def M4sqm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -2, 0, 0, 0, 0, 0, 1, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -3, 0, 0, 0, 0, 1, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -2, 1, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -3, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -3, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -2, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -3, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -2, 0, 0, 0, 0, 0, 0, 0, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0]


def hInt : Fin 18 → ℤ := ![1, 2, 3, 4, 0, 1, 2, 3, 4, 2, 4, 1, 3, 0, 2, 4, 1, 3]

def wInt : Fin 18 → ℤ := ![0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, -1, 1, -1, 0, 1, -1, 1]


def sigList : Fin 18 → Fin 18 := ![0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 8, 7, 6, 5, 4, 3, 2, 1]

def tauList : Fin 18 → Fin 18 := ![0, 17, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def A2m : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ 3, 5;
     -1, -2]

def C2m : Matrix (Fin 16) (Fin 2) ℤ :=
  !![ -2, -4;
     0, -1;
     -1, -3;
     0, 0;
     -1, -2;
     -2, -4;
     0, -1;
     -1, -3;
     -2, -4;
     -1, -3;
     -1, -2;
     0, -1;
     0, 0;
     -2, -4;
     -1, -3;
     -1, -2]


/-! ### Determinant of the A_9 Cartan matrix -/

def A9int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 2, -1, 0, 0, 0, 0, 0, 0, 0;
      -1, 2, -1, 0, 0, 0, 0, 0, 0;
      0, -1, 2, -1, 0, 0, 0, 0, 0;
      0, 0, -1, 2, -1, 0, 0, 0, 0;
      0, 0, 0, -1, 2, -1, 0, 0, 0;
      0, 0, 0, 0, -1, 2, -1, 0, 0;
      0, 0, 0, 0, 0, -1, 2, -1, 0;
      0, 0, 0, 0, 0, 0, -1, 2, -1;
      0, 0, 0, 0, 0, 0, 0, -1, 2]

def L9int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 2520, 0, 0, 0, 0, 0, 0, 0, 0;
      -1260, 2520, 0, 0, 0, 0, 0, 0, 0;
      0, -1680, 2520, 0, 0, 0, 0, 0, 0;
      0, 0, -1890, 2520, 0, 0, 0, 0, 0;
      0, 0, 0, -2016, 2520, 0, 0, 0, 0;
      0, 0, 0, 0, -2100, 2520, 0, 0, 0;
      0, 0, 0, 0, 0, -2160, 2520, 0, 0;
      0, 0, 0, 0, 0, 0, -2205, 2520, 0;
      0, 0, 0, 0, 0, 0, 0, -2240, 2520]

def U9int : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 5040, -2520, 0, 0, 0, 0, 0, 0, 0;
      0, 3780, -2520, 0, 0, 0, 0, 0, 0;
      0, 0, 3360, -2520, 0, 0, 0, 0, 0;
      0, 0, 0, 3150, -2520, 0, 0, 0, 0;
      0, 0, 0, 0, 3024, -2520, 0, 0, 0;
      0, 0, 0, 0, 0, 2940, -2520, 0, 0;
      0, 0, 0, 0, 0, 0, 2880, -2520, 0;
      0, 0, 0, 0, 0, 0, 0, 2835, -2520;
      0, 0, 0, 0, 0, 0, 0, 0, 2800]

lemma L9U9 : L9int * U9int = (2520 ^ 2 : ℤ) • A9int := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin9, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> decide

lemma L9int_lower : L9int.IsLowerTriangular := by decide

lemma U9int_upper : U9int.IsUpperTriangular := by decide

lemma det_L9int : L9int.det = 2520 ^ 9 := by
  rw [Matrix.det_of_isLowerTriangular L9int L9int_lower]
  simp [L9int, Fin.prod_univ_succ]

lemma det_U9int : U9int.det = 10 * 2520 ^ 9 := by
  rw [Matrix.det_of_isUpperTriangular U9int_upper]
  simp [U9int, Fin.prod_univ_succ]

lemma det_A9int : A9int.det = 10 := by
  have h := congrArg Matrix.det L9U9
  rw [Matrix.det_mul, Matrix.det_smul, det_L9int, det_U9int] at h
  simp only [Fintype.card_fin] at h
  norm_num at h
  omega

/-! ### Permutations reducing M4m to block form -/

def sigPerm : Equiv.Perm (Fin 18) :=
  Equiv.swap 1 17 * Equiv.swap 1 9 *
  Equiv.swap 2 16 * Equiv.swap 2 8 * Equiv.swap 2 10 *
  Equiv.swap 3 15 * Equiv.swap 3 7 * Equiv.swap 3 11 *
  Equiv.swap 4 14 * Equiv.swap 4 6 * Equiv.swap 4 12 *
  Equiv.swap 5 13

def tauPerm : Equiv.Perm (Fin 18) :=
  Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 4 * Equiv.swap 1 5 *
  Equiv.swap 1 6 * Equiv.swap 1 7 * Equiv.swap 1 8 * Equiv.swap 1 9 *
  Equiv.swap 1 10 * Equiv.swap 1 11 * Equiv.swap 1 12 * Equiv.swap 1 13 *
  Equiv.swap 1 14 * Equiv.swap 1 15 * Equiv.swap 1 16 * Equiv.swap 1 17

lemma sigPerm_apply (i : Fin 18) : sigPerm i = sigList i := by
  fin_cases i <;> decide

lemma tauPerm_apply (i : Fin 18) : tauPerm i = tauList i := by
  fin_cases i <;> decide

lemma sign_sigPerm : Equiv.Perm.sign sigPerm = 1 := by
  simp [sigPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

lemma sign_tauPerm : Equiv.Perm.sign tauPerm = 1 := by
  simp [tauPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

def Bblock : Matrix (Fin 2 ⊕ Fin 16) (Fin 2 ⊕ Fin 16) ℤ :=
  Matrix.fromBlocks A2m 0 C2m 1

def e18 : Fin 18 ≃ Fin 2 ⊕ Fin 16 := (finSumFinEquiv (m := 2) (n := 16)).symm

lemma block_eq : M4m.submatrix sigPerm tauPerm = Bblock.submatrix e18 e18 := by
  refine Matrix.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Bblock, Matrix.fromBlocks, e18, finSumFinEquiv,
      sigPerm_apply, tauPerm_apply, sigList, tauList, A2m, C2m, M4m]
  all_goals decide

lemma det_block : (M4m.submatrix sigPerm tauPerm).det = -1 := by
  rw [block_eq, Matrix.det_submatrix_equiv_self e18 Bblock]
  simp [Bblock, Matrix.det_fromBlocks_zero₁₂, A2m, Matrix.det_fin_two]

lemma det_M4 : M4m.det = -1 := by
  have hsub : M4m.submatrix sigPerm tauPerm =
      (M4m.submatrix sigPerm id).submatrix id tauPerm := by
    ext i j; simp [Matrix.submatrix]
  have h := congrArg Matrix.det hsub
  rw [Matrix.det_permute' tauPerm (M4m.submatrix sigPerm id),
      Matrix.det_permute sigPerm M4m] at h
  rw [sign_tauPerm, sign_sigPerm] at h
  simp at h
  rw [det_block] at h
  exact h.symm

/-! ### The lattice basis and the Gram matrix G_L -/

lemma PC1_eq : PC1m = Cmatmᵀ * GRm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma PC2_eq : PC2m = PC1m * Cmatm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma PC2_scaled : PC2m = (25 : ℤ) • GLm := by
  refine Matrix.ext ?_
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> decide

lemma C_gram : Cmatmᵀ * GRm * Cmatm = (25 : ℤ) • GLm := by
  calc Cmatmᵀ * GRm * Cmatm = PC1m * Cmatm := by rw [← PC1_eq]
    _ = PC2m := by rw [← PC2_eq]
    _ = (25 : ℤ) • GLm := PC2_scaled

lemma GR_mulVec_hInt : GRm *ᵥ hInt = (5 : ℤ) • wInt := by
  ext i
  simp only [mulVec_apply_sumFin18, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> decide

lemma h_mem_dual : ∃ w : Fin 18 → ℤ, GRm *ᵥ hInt = (5 : ℤ) • w :=
  ⟨wInt, GR_mulVec_hInt⟩

lemma h_q : hInt ⬝ᵥ (GRm *ᵥ hInt) = 100 := by
  rw [dotProduct_eq_sumFin18]
  simp only [mulVec_apply_sumFin18]
  decide

/-- The glue vector `h = hInt / 5` is not integral (its first coordinate is `1/5`). -/
lemma hVec_not_mem_R : ¬ ∃ v : Fin 18 → ℤ, ∀ i, (hInt i : ℚ) / 5 = (v i : ℚ) := by
  rintro ⟨v, hv⟩
  have h0 := hv 0
  simp [hInt] at h0
  have h1 : ((1 : ℤ) : ℚ) = ((5 * v 0 : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (1 : ℤ) = 5 * v 0 := by exact_mod_cast h1
  omega

/-! ### Determinants of G_R and G_L -/

def e9 : Fin 18 ≃ Fin 9 ⊕ Fin 9 := (finSumFinEquiv (m := 9) (n := 9)).symm

lemma GR_block :
    GRm = (Matrix.fromBlocks A9int 0 0 A9int).submatrix e9 e9 := by
  refine Matrix.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Matrix.fromBlocks, e9, finSumFinEquiv, GRm, A9int]
  all_goals decide

lemma det_GR : GRm.det = 100 := by
  rw [GR_block, Matrix.det_submatrix_equiv_self e9 (Matrix.fromBlocks A9int 0 0 A9int)]
  simp [Matrix.det_fromBlocks_zero₂₁, det_A9int]

lemma Cmat_lower : Cmatm.IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := by simpa using hij
  fin_cases i <;> fin_cases j <;> simp_all [Cmatm]

lemma det_Cmat : Cmatm.det = 5 ^ 17 := by
  rw [Matrix.det_of_isLowerTriangular Cmatm Cmat_lower]
  simp [Cmatm, Fin.prod_univ_succ]

lemma det_GL : GLm.det = 4 := by
  have h := congrArg Matrix.det C_gram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_smul, det_Cmat, det_GR] at h
  simp only [Fintype.card_fin] at h
  norm_num at h
  omega

/-! ### M4m is an isometry of G_L of order 4 -/

lemma PM1_eq : PM1m = M4mᵀ * GLm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma M4_iso : M4mᵀ * GLm * M4m = GLm := by
  rw [← PM1_eq]
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma M4_sq : M4m * M4m = M4sqm := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma M4sq_sq : M4sqm * M4sqm = 1 := by
  refine Matrix.ext ?_
  intro i j
  simp only [mul_apply_sumFin18, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma M4_pow4 : M4m ^ 4 = 1 := by
  have h : M4m ^ 4 = (M4m * M4m) * (M4m * M4m) := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two]
  rw [h, M4_sq, M4sq_sq]

lemma M4sq_00 : M4sqm 0 0 = 4 := by decide

lemma M4sq_ne_one : M4sqm ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [M4sq_00] at h00
  norm_num at h00

lemma M4_sq_ne_one : M4m ^ 2 ≠ 1 := by
  intro h
  refine M4sq_ne_one ?_
  rw [← M4_sq]
  simpa [pow_two] using h

lemma GL_symm : GLmᵀ = GLm := by
  refine Matrix.ext ?_
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma GL_even : ∀ i : Fin 18, Even (GLm i i) := by
  intro i
  fin_cases i <;> decide

/-- Paper B, Theorem 7.5 (`thm:r18`) / Appendix A.8: the explicit order-4 isometry
certificate for the rank-18 lattice `L`. -/
theorem main_certificate :
    M4m.det = -1 ∧ M4m ^ 4 = 1 ∧ M4m ^ 2 ≠ 1 ∧ M4mᵀ * GLm * M4m = GLm ∧
    GLm.det = 4 ∧ Cmatmᵀ * GRm * Cmatm = (25 : ℤ) • GLm ∧ GRm.det = 100 ∧
    A9int.det = 10 ∧ hInt ⬝ᵥ (GRm *ᵥ hInt) = 100 :=
  ⟨det_M4, M4_pow4, M4_sq_ne_one, M4_iso, det_GL, C_gram, det_GR, det_A9int, h_q⟩

#print axioms det_M4
#print axioms det_GL
#print axioms M4_iso
#print axioms M4_pow4
#print axioms M4_sq_ne_one
#print axioms C_gram
#print axioms h_mem_dual
#print axioms h_q
#print axioms hVec_not_mem_R
#print axioms GL_symm
#print axioms GL_even
#print axioms main_certificate

end PaperB.R18Cert

/-!
  Paper B, Theorem `thm:r18` (§7) — the rank-18 surjective non-split class with `Q = C₂`.

  `R = A₉ ⊕ A₉` with simple-root basis `e₁,…,e₁₈`, `h = (1/5)(1,2,3,4,0,1,2,3,4,2,4,1,3,0,2,4,1,3)`,
  `L = R + ℤh`; `G_L` is the Gram matrix of `L` in the basis `(h, e₂, …, e₁₈)`.

  Formalised in this file:
  * `L18 : EvenLattice`, the lattice `L` with Gram matrix `G_L`;
  * positive definiteness of `G_L` (sum-of-squares decomposition `E₀ᵀE₀ = 25 G_L` with `E₀` injective);
  * determinant `4`, evenness, rank `18`;
  * the discriminant group `A_L` has exactly the four classes `0, cA, cB, cA+cB` (explicitly,
    via the dual basis `H = 2 G_L⁻¹`), with `q`-values `0, 1/4, 1/4, 1/2` (`A_L ≅ A₁²⁺`);
  * `Q = Aut(A_L, q_L)` has exactly two elements, `0` and `π(M)`, where `M` is the explicit
    order-`4` isometry `M4m` with `det M = -1`, `M⁴ = 1`, `M² ≠ 1` (from `PaperB_R18Cert`);
  * `π : O(L) → Q` is surjective;
  * reduction of splitting to the existence of an involution `g ∈ O(L)` with `π(g) = π(M)`.

  NOT formalised here (see `REPORT.md`): the root count `180` / `R(L) = R`, the structure
  `Out(R) ≅ D₈`, `Stab_{Out(R)}(H) ≅ C₄` and its action, `|W(R)| = (10!)²`,
  `|O(L)| = 4(10!)²`, `|O#(L)| = 2(10!)²`, and the non-splitting `¬ L.Splits`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace PaperB.R18

open Matrix AutLiftCore PaperB.R18Cert

/-! ## The integral matrix `E₀` and the sum-of-squares decomposition of `G_L` -/

/-- A `20 × 18` integral matrix with `E₀ᵀ E₀ = 25 G_L`. -/
def E0m : Matrix (Fin 20) (Fin 18) ℤ :=
  !![ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -4, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -4, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0, 0;
      -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0, 0;
      -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0, 0;
      2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0, 0;
      -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5, 0;
      2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5;
      -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5]

/-- A left inverse up to `50`: `Linv0 * E₀ = 50 I`. -/
def Linv0 : Matrix (Fin 18) (Fin 20) ℤ :=
  !![ 45, -5, -5, -5, -5, -5, -5, -5, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -20, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -30, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      5, 5, 5, 5, 5, -5, -5, -5, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -5, 5, 5, 5, 5, 5, -5, -5, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -15, 5, 5, 5, 5, 5, 5, -5, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -25, 5, 5, 5, 5, 5, 5, 5, -5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -35, 5, 5, 5, 5, 5, 5, 5, 5, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
      -18, 2, 2, 2, 2, 2, 2, 2, 2, 2, 9, -1, -1, -1, -1, -1, -1, -1, -1, -1;
      -36, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, -2, -2, -2, -2, -2, -2, -2, -2;
      -9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 7, -3, -3, -3, -3, -3, -3, -3;
      -27, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, -4, -4, -4, -4, -4, -4;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, -5, -5, -5, -5, -5;
      -18, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, -6, -6, -6, -6;
      -36, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, -7, -7, -7;
      -9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, -8, -8;
      -27, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, -9]

lemma mul_apply_sumFin20 {R : Type*} [Semiring R]
    (A : Matrix (Fin 18) (Fin 20) R) (B : Matrix (Fin 20) (Fin 18) R) (i j : Fin 18) :
    (A * B) i j = sumFin 20 (fun k => A i k * B k j) := by
  rw [Matrix.mul_apply, ← sumFin_eq_sum]

lemma E0_gram_apply (i j : Fin 18) : (E0mᵀ * E0m) i j = 25 * GLm i j := by
  rw [mul_apply_sumFin20]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> decide

lemma Linv0_E0_apply (i j : Fin 18) : (Linv0 * E0m) i j = if i = j then 50 else 0 := by
  rw [mul_apply_sumFin20]
  fin_cases i <;> fin_cases j <;> decide

def GLQ : Matrix (Fin 18) (Fin 18) ℚ := GLm.map (Int.castRingHom ℚ)
def E0Q : Matrix (Fin 20) (Fin 18) ℚ := E0m.map (Int.castRingHom ℚ)
def Linv0Q : Matrix (Fin 18) (Fin 20) ℚ := Linv0.map (Int.castRingHom ℚ)

lemma E0Q_gram_apply (i j : Fin 18) : (E0Qᵀ * E0Q) i j = 25 * GLQ i j := by
  have h : (∑ k : Fin 20, E0m k i * E0m k j : ℤ) = 25 * GLm i j := by
    simpa [Matrix.mul_apply] using E0_gram_apply i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, E0Q, GLQ, Matrix.map_apply]
  calc ∑ k : Fin 20, (E0m k i : ℚ) * (E0m k j : ℚ)
      = ((∑ k : Fin 20, E0m k i * E0m k j : ℤ) : ℚ) := by push_cast; rfl
    _ = ((25 * GLm i j : ℤ) : ℚ) := by rw [h]
    _ = 25 * (GLm i j : ℚ) := by push_cast; rfl

lemma E0Q_gram : E0Qᵀ * E0Q = (25 : ℚ) • GLQ := by
  ext i j
  rw [E0Q_gram_apply, Matrix.smul_apply, smul_eq_mul]

lemma Linv0Q_E0Q_apply (i j : Fin 18) :
    (Linv0Q * E0Q) i j = if i = j then 50 else 0 := by
  have h : (∑ k : Fin 20, Linv0 i k * E0m k j : ℤ) = if i = j then 50 else 0 := by
    simpa [Matrix.mul_apply] using Linv0_E0_apply i j
  have hcast : (∑ k : Fin 20, (Linv0 i k : ℚ) * (E0m k j : ℚ))
      = ((∑ k : Fin 20, Linv0 i k * E0m k j : ℤ) : ℚ) := by push_cast; rfl
  simp only [Matrix.mul_apply, Linv0Q, E0Q, Matrix.map_apply, Int.coe_castRingHom]
  rw [hcast, h]
  by_cases hh : i = j
  · rw [if_pos hh, if_pos hh]; norm_num
  · rw [if_neg hh, if_neg hh]; norm_num

lemma Linv0Q_E0Q : Linv0Q * E0Q = (50 : ℚ) • (1 : Matrix (Fin 18) (Fin 18) ℚ) := by
  ext i j
  rw [Linv0Q_E0Q_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

/-- Positive definiteness of the Gram matrix `G_L`. -/
theorem GLQ_posDef (x : Fin 18 → ℚ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (GLQ *ᵥ x) := by
  have hE : E0Q *ᵥ x ≠ 0 := by
    intro h0
    have h2 : Linv0Q *ᵥ (E0Q *ᵥ x) = (50 : ℚ) • x := by
      rw [Matrix.mulVec_mulVec, Linv0Q_E0Q, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h2
    apply hx
    funext i
    have hi := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have h50 : (50 : ℚ) * x i = 0 := hi.symm
    exact (mul_eq_zero.mp h50).resolve_left (by norm_num)
  have hquad : (E0Q *ᵥ x) ⬝ᵥ (E0Q *ᵥ x) = 25 * (x ⬝ᵥ (GLQ *ᵥ x)) := by
    calc (E0Q *ᵥ x) ⬝ᵥ (E0Q *ᵥ x)
        = ((E0Q *ᵥ x) ᵥ* E0Q) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (E0Qᵀ *ᵥ (E0Q *ᵥ x)) ⬝ᵥ x := by
            have hv : (E0Q *ᵥ x) ᵥ* E0Q = E0Qᵀ *ᵥ (E0Q *ᵥ x) := by
              simpa using Matrix.vecMul_transpose (A := E0Qᵀ) (x := E0Q *ᵥ x)
            rw [hv]
      _ = x ⬝ᵥ (E0Qᵀ *ᵥ (E0Q *ᵥ x)) := by rw [dotProduct_comm]
      _ = x ⬝ᵥ ((E0Qᵀ * E0Q) *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (((25 : ℚ) • GLQ) *ᵥ x) := by rw [E0Q_gram]
      _ = x ⬝ᵥ ((25 : ℚ) • (GLQ *ᵥ x)) := by rw [Matrix.smul_mulVec]
      _ = 25 * (x ⬝ᵥ (GLQ *ᵥ x)) := by rw [dotProduct_smul, smul_eq_mul]
  have hpos : 0 < (E0Q *ᵥ x) ⬝ᵥ (E0Q *ᵥ x) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hE
    have hi' : (E0Q *ᵥ x) i ≠ 0 := hi
    have hsq : (E0Q *ᵥ x) ⬝ᵥ (E0Q *ᵥ x) = ∑ k : Fin 20, ((E0Q *ᵥ x) k) ^ 2 := by
      simp [dotProduct, sq]
    rw [hsq]
    exact Finset.sum_pos' (fun k _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi'⟩
  nlinarith

/-! ## The lattice `L` and its invariants -/

/-- The rank-18 lattice `L = R + ℤh` with Gram matrix `G_L` in the basis `(h, e₂, …, e₁₈)`. -/
abbrev L18 : EvenLattice :=
  { n := 18
    G := GLm
    symm := GL_symm
    even_diag := GL_even
    det_ne_zero := by rw [det_GL]; norm_num }

theorem L18_rank : L18.n = 18 := rfl

theorem L18_det : L18.G.det = 4 := det_GL

theorem L18_posDef (x : L18.VQ) (hx : x ≠ 0) : 0 < L18.bilinQ x x := by
  rw [EvenLattice.bilinQ_apply']
  exact GLQ_posDef x hx

/-- Every vector of `L` has even squared norm. -/
theorem L18_even (x : L18.LZ) : Even (L18.bilinZ x x) := L18.bilinZ_self_even x

/-- The dual basis vector `vQ j = G_L⁻¹ e_j = H e_j / 2`. -/
def Hm : Matrix (Fin 18) (Fin 18) ℤ :=
  !![ 45, -10, -20, -30, 5, -5, -15, -25, -35, -18, -36, -9, -27, 0, -18, -36, -9, -27;
      -10, 4, 6, 8, 0, 2, 4, 6, 8, 4, 8, 2, 6, 0, 4, 8, 2, 6;
      -20, 6, 12, 16, 0, 4, 8, 12, 16, 8, 16, 4, 12, 0, 8, 16, 4, 12;
      -30, 8, 16, 24, 0, 6, 12, 18, 24, 12, 24, 6, 18, 0, 12, 24, 6, 18;
      5, 0, 0, 0, 5, 3, 1, -1, -3, -2, -4, -1, -3, 0, -2, -4, -1, -3;
      -5, 2, 4, 6, 3, 5, 5, 5, 5, 2, 4, 1, 3, 0, 2, 4, 1, 3;
      -15, 4, 8, 12, 1, 5, 9, 11, 13, 6, 12, 3, 9, 0, 6, 12, 3, 9;
      -25, 6, 12, 18, -1, 5, 11, 17, 21, 10, 20, 5, 15, 0, 10, 20, 5, 15;
      -35, 8, 16, 24, -3, 5, 13, 21, 29, 14, 28, 7, 21, 0, 14, 28, 7, 21;
      -18, 4, 8, 12, -2, 2, 6, 10, 14, 9, 16, 5, 12, 1, 8, 15, 4, 11;
      -36, 8, 16, 24, -4, 4, 12, 20, 28, 16, 32, 10, 24, 2, 16, 30, 8, 22;
      -9, 2, 4, 6, -1, 1, 3, 5, 7, 5, 10, 6, 9, 3, 6, 9, 3, 6;
      -27, 6, 12, 18, -3, 3, 9, 15, 21, 12, 24, 9, 21, 4, 14, 24, 7, 17;
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 4, 3, 2, 1;
      -18, 4, 8, 12, -2, 2, 6, 10, 14, 8, 16, 6, 14, 4, 12, 18, 6, 12;
      -36, 8, 16, 24, -4, 4, 12, 20, 28, 15, 30, 9, 24, 3, 18, 33, 10, 23;
      -9, 2, 4, 6, -1, 1, 3, 5, 7, 4, 8, 3, 7, 2, 6, 10, 5, 7;
      -27, 6, 12, 18, -3, 3, 9, 15, 21, 11, 22, 6, 17, 1, 12, 23, 7, 18]

def vQ (j : Fin 18) : Fin 18 → ℚ := fun i => (Hm i j : ℚ) / 2

lemma GL_mul_H_apply (i j : Fin 18) : (GLm * Hm) i j = if i = j then 2 else 0 := by
  rw [mul_apply_sumFin18]
  fin_cases i <;> fin_cases j <;> decide

lemma GLQ_mulVec_vQ (j : Fin 18) : GLQ *ᵥ vQ j = Pi.single j (1 : ℚ) := by
  funext i
  have hsum : (GLQ *ᵥ vQ j) i
      = (1/2) * ∑ k : Fin 18, (GLm i k : ℚ) * (Hm k j : ℚ) := by
    simp only [Matrix.mulVec, dotProduct, vQ, GLQ, Matrix.map_apply, Int.coe_castRingHom]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hcast : (∑ k : Fin 18, (GLm i k : ℚ) * (Hm k j : ℚ))
      = (((GLm * Hm) i j : ℤ) : ℚ) := by
    rw [Matrix.mul_apply]; push_cast; rfl
  rw [hsum, hcast, GL_mul_H_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Pi.single_apply]

lemma L18_GQ : L18.GQ = GLQ := rfl

lemma vQ_mem_dual (j : Fin 18) : vQ j ∈ L18.dualLattice := by
  intro y
  refine ⟨y j, ?_⟩
  rw [EvenLattice.bilinQ_symm, EvenLattice.bilinQ_apply', L18_GQ]
  change (L18.ofInt y) ⬝ᵥ (GLQ *ᵥ vQ j) = ((y j : ℤ) : ℚ)
  rw [GLQ_mulVec_vQ, dotProduct_single, mul_one]
  rfl

noncomputable def cA : L18.A := L18.classOf (vQ 0) (vQ_mem_dual 0)
noncomputable def cB : L18.A := L18.classOf (vQ 9) (vQ_mem_dual 9)
noncomputable def cC : L18.A :=
  L18.classOf (vQ 0 + vQ 9) (L18.dualLattice.add_mem (vQ_mem_dual 0) (vQ_mem_dual 9))

lemma cC_eq : cC = cA + cB :=
  (L18.classOf_add (vQ 0) (vQ 9) (vQ_mem_dual 0) (vQ_mem_dual 9)).symm

/-! ### The `q`-values of the four classes -/

lemma bilinQ_vQ0 : L18.bilinQ (vQ 0) (vQ 0) = 45 / 2 := by
  rw [EvenLattice.bilinQ_apply', L18_GQ, GLQ_mulVec_vQ, dotProduct_single, mul_one]
  have h00 : Hm 0 0 = 45 := by decide
  simp [vQ, h00]

lemma bilinQ_vQ9 : L18.bilinQ (vQ 9) (vQ 9) = 9 / 2 := by
  rw [EvenLattice.bilinQ_apply', L18_GQ, GLQ_mulVec_vQ, dotProduct_single, mul_one]
  have h99 : Hm 9 9 = 9 := by decide
  simp [vQ, h99]

lemma bilinQ_vQ0_vQ9 : L18.bilinQ (vQ 0) (vQ 9) = -9 := by
  rw [EvenLattice.bilinQ_apply', L18_GQ, GLQ_mulVec_vQ, dotProduct_single, mul_one]
  have h90 : Hm 9 0 = -18 := by decide
  simp [vQ, h90]
  norm_num

lemma bilinQ_vQsum : L18.bilinQ (vQ 0 + vQ 9) (vQ 0 + vQ 9) = 9 := by
  rw [EvenLattice.bilinQ_apply', L18_GQ, Matrix.mulVec_add, GLQ_mulVec_vQ, GLQ_mulVec_vQ]
  simp only [dotProduct_add, dotProduct_single, mul_one, Pi.add_apply, vQ]
  have h00 : Hm 0 0 = 45 := by decide
  have h09 : Hm 0 9 = -18 := by decide
  have h90 : Hm 9 0 = -18 := by decide
  have h99 : Hm 9 9 = 9 := by decide
  rw [h00, h09, h90, h99]
  norm_num

lemma addCircle_quarter_ne_zero : ((1/4 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1 : (1 : ℚ) = 4 * (m : ℚ) := by linarith
  have h2 : (1 : ℤ) = 4 * m := by exact_mod_cast h1
  omega

lemma addCircle_half_ne_zero : ((1/2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1 : (1 : ℚ) = 2 * (m : ℚ) := by linarith
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

lemma addCircle_half_ne_quarter :
    ((1/2 : ℚ) : AddCircle (1 : ℚ)) ≠ ((1/4 : ℚ) : AddCircle (1 : ℚ)) := by
  intro h
  have hsub : (((1/2 - 1/4 : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  rw [show (1/2 - 1/4 : ℚ) = 1/4 by norm_num] at hsub
  exact addCircle_quarter_ne_zero hsub

lemma discForm_cA : L18.discForm cA = ((1/4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [cA, EvenLattice.discForm_classOf]
  show (((L18.bilinQ (vQ 0) (vQ 0) / 2 : ℚ) : AddCircle (1 : ℚ))) = _
  rw [bilinQ_vQ0]
  exact EvenLattice.addCircle_eq_of_sub_int 11 (by norm_num)

lemma discForm_cB : L18.discForm cB = ((1/4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [cB, EvenLattice.discForm_classOf]
  show (((L18.bilinQ (vQ 9) (vQ 9) / 2 : ℚ) : AddCircle (1 : ℚ))) = _
  rw [bilinQ_vQ9]
  exact EvenLattice.addCircle_eq_of_sub_int 2 (by norm_num)

lemma discForm_cC : L18.discForm cC = ((1/2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [cC, EvenLattice.discForm_classOf]
  show (((L18.bilinQ (vQ 0 + vQ 9) (vQ 0 + vQ 9) / 2 : ℚ) : AddCircle (1 : ℚ))) = _
  rw [bilinQ_vQsum]
  exact EvenLattice.addCircle_eq_of_sub_int 4 (by norm_num)

/-! ### The four classes are distinct and exhaust `A_L` -/

lemma classOf_eq_zero_of_mem (x : L18.VQ) (hx : x ∈ L18.dualLattice)
    (hmem : x ∈ L18.intLattice) : L18.classOf x hx = 0 := by
  rw [← EvenLattice.classOf_zero (L := L18)]
  exact (EvenLattice.classOf_eq_iff L18 x 0 hx L18.dualLattice.zero_mem).mpr (by
    simpa using hmem)

lemma cA_ne_zero : cA ≠ 0 := by
  intro h
  have h' : L18.classOf (vQ 0) (vQ_mem_dual 0) = L18.classOf 0 L18.dualLattice.zero_mem := by
    rw [EvenLattice.classOf_zero]; exact h
  rw [EvenLattice.classOf_eq_iff] at h'
  obtain ⟨v, hv⟩ := (EvenLattice.mem_intLattice_iff L18 _).mp h'
  have h0 : ((45 : ℚ) / 2) = (v 0 : ℚ) := by
    have := congrFun hv 0
    have h00 : Hm 0 0 = 45 := by decide
    simpa [vQ, EvenLattice.ofInt, h00] using this
  have h2 : (45 : ℤ) = 2 * v 0 := by
    have h1 : (45 : ℚ) = 2 * (v 0 : ℚ) := by linarith
    exact_mod_cast h1
  omega

lemma cB_ne_zero : cB ≠ 0 := by
  intro h
  have h' : L18.classOf (vQ 9) (vQ_mem_dual 9) = L18.classOf 0 L18.dualLattice.zero_mem := by
    rw [EvenLattice.classOf_zero]; exact h
  rw [EvenLattice.classOf_eq_iff] at h'
  obtain ⟨v, hv⟩ := (EvenLattice.mem_intLattice_iff L18 _).mp h'
  have h0 : ((9 : ℚ) / 2) = (v 9 : ℚ) := by
    have := congrFun hv 9
    have h99 : Hm 9 9 = 9 := by decide
    simpa [vQ, EvenLattice.ofInt, h99] using this
  have h2 : (9 : ℤ) = 2 * v 9 := by
    have h1 : (9 : ℚ) = 2 * (v 9 : ℚ) := by linarith
    exact_mod_cast h1
  omega

lemma cA_ne_cB : cA ≠ cB := by
  intro h
  have h' : L18.classOf (vQ 0) (vQ_mem_dual 0)
      = L18.classOf (vQ 9) (vQ_mem_dual 9) := h
  rw [EvenLattice.classOf_eq_iff] at h'
  obtain ⟨v, hv⟩ := (EvenLattice.mem_intLattice_iff L18 _).mp h'
  have h0 : ((45 : ℚ) / 2) - ((Hm 0 9 : ℚ) / 2) = (v 0 : ℚ) := by
    have := congrFun hv 0
    have h00 : Hm 0 0 = 45 := by decide
    simpa [vQ, EvenLattice.ofInt, h00] using this
  have h09 : Hm 0 9 = -18 := by decide
  rw [h09] at h0
  have h2 : (63 : ℤ) = 2 * v 0 := by
    have h1 : (63 : ℚ) = 2 * (v 0 : ℚ) := by linarith
    exact_mod_cast h1
  omega

lemma cC_ne_zero : cC ≠ 0 := by
  intro h
  have h' : L18.classOf (vQ 0 + vQ 9)
      (L18.dualLattice.add_mem (vQ_mem_dual 0) (vQ_mem_dual 9))
      = L18.classOf 0 L18.dualLattice.zero_mem := by
    rw [EvenLattice.classOf_zero]; exact h
  rw [EvenLattice.classOf_eq_iff] at h'
  obtain ⟨v, hv⟩ := (EvenLattice.mem_intLattice_iff L18 _).mp h'
  have h0 : ((45 : ℚ) / 2) + ((-18 : ℚ) / 2) = (v 0 : ℚ) := by
    have := congrFun hv 0
    have h00 : Hm 0 0 = 45 := by decide
    have h09 : Hm 0 9 = -18 := by decide
    simpa [vQ, EvenLattice.ofInt, Pi.add_apply, sub_eq_add_neg, h00, h09] using this
  have h2 : (27 : ℤ) = 2 * v 0 := by
    have h1 : (27 : ℚ) = 2 * (v 0 : ℚ) := by linarith
    exact_mod_cast h1
  omega

/-- The cardinality `|A_L| = |det G_L| = 4`. -/
theorem card_A_L18 : Nat.card L18.A = 4 := by
  rw [EvenLattice.card_A_eq_det_natAbs]
  show GLm.det.natAbs = 4
  rw [det_GL]; norm_num

/-- Every element of `A_L` is one of `0, cA, cB, cA + cB`. -/
theorem A_L_eq_four (a : L18.A) : a = 0 ∨ a = cA ∨ a = cB ∨ a = cA + cB := by
  classical
  haveI : Finite L18.A := L18.finite_A
  haveI : Fintype L18.A := Fintype.ofFinite L18.A
  have hcard : Fintype.card L18.A = 4 := by
    rw [← Nat.card_eq_fintype_card, card_A_L18]
  let S : Finset L18.A := {0, cA, cB, cA + cB}
  have hAB0 : cA + cB ≠ 0 := fun h => cC_ne_zero (by rw [cC_eq]; exact h)
  have hAAB : cA ≠ cA + cB := fun h => cB_ne_zero (by
    have := congrArg (fun x => x - cA) h
    simpa using this.symm)
  have hBAB : cB ≠ cA + cB := fun h => cA_ne_zero (by
    have := congrArg (fun x => x - cB) h
    simpa [add_comm] using this.symm)
  have h0 : (0 : L18.A) ∉ ({cA, cB, cA + cB} : Finset L18.A) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cA_ne_zero.symm, cB_ne_zero.symm, fun h => hAB0 h.symm⟩
  have hA : cA ∉ ({cB, cA + cB} : Finset L18.A) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cA_ne_cB, hAAB⟩
  have hB : cB ∉ ({cA + cB} : Finset L18.A) := by
    simp only [Finset.mem_singleton]
    exact hBAB
  have hScard : S.card = 4 := by
    rw [show S = insert (0 : L18.A) (insert cA (insert cB {cA + cB})) from rfl]
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem hA,
      Finset.card_insert_of_notMem hB, Finset.card_singleton]
  have hSuniv : S = Finset.univ :=
    (Finset.card_eq_iff_eq_univ S).mp (by rw [hScard, hcard])
  have ha : a ∈ S := by rw [hSuniv]; exact Finset.mem_univ a
  simpa only [S, Finset.mem_insert, Finset.mem_singleton] using ha

/-! ### The order-4 isometry `M = M4m` and surjectivity of `π` -/

noncomputable def eM4 : EvenLattice.OL L18 :=
  Classical.choose (L18.exists_OL_of_matrix M4m M4_iso)

lemma eM4_spec : L18.autMatrix eM4.1 = M4m :=
  Classical.choose_spec (L18.exists_OL_of_matrix M4m M4_iso)

def wA : Fin 18 → ℤ := ![9, -2, -4, -6, 1, -1, -3, -5, -7, 0, -4, 1, -3, 2, -2, -6, -1, -5]
def wB : Fin 18 → ℤ := ![-22, 5, 10, 15, -2, 3, 8, 13, 18, 7, 16, 3, 12, -1, 8, 17, 4, 13]

lemma M4_H_col0_eq :
    M4m *ᵥ (fun k => Hm k 0) = (fun k => Hm k 9 + 2 * wA k) := by
  funext i
  rw [mulVec_apply_sumFin18]
  fin_cases i <;> decide

lemma M4_H_col9_eq :
    M4m *ᵥ (fun k => Hm k 9) = (fun k => Hm k 0 + 2 * wB k) := by
  funext i
  rw [mulVec_apply_sumFin18]
  fin_cases i <;> decide

lemma mulVec_map_half (M : Matrix (Fin 18) (Fin 18) ℤ) (h : Fin 18 → ℤ) :
    (M.map (Int.castRingHom ℚ)) *ᵥ (fun i => (h i : ℚ) / 2)
      = fun i => ((M *ᵥ h) i : ℚ) / 2 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  calc ∑ k : Fin 18, (M i k : ℚ) * ((h k : ℚ) / 2)
      = ∑ k : Fin 18, ((M i k : ℚ) * (h k : ℚ)) / 2 :=
          Finset.sum_congr rfl (fun k _ => by ring)
    _ = (∑ k : Fin 18, (M i k : ℚ) * (h k : ℚ)) / 2 := by rw [Finset.sum_div]
    _ = ((∑ k : Fin 18, M i k * h k : ℤ) : ℚ) / 2 := by push_cast; rfl
    _ = (((M *ᵥ h) i : ℤ) : ℚ) / 2 := by rw [Matrix.mulVec, dotProduct]

lemma autQ_eM4_vQ0 : L18.autQ eM4.1 (vQ 0) = vQ 9 + L18.ofInt wA := by
  rw [EvenLattice.autQ_apply]
  have hmat : L18.autMatrixQ eM4.1 = M4m.map (Int.castRingHom ℚ) := by
    simp only [EvenLattice.autMatrixQ, eM4_spec]
  rw [hmat]
  change (M4m.map (Int.castRingHom ℚ)) *ᵥ (fun i => ((fun k => Hm k 0) i : ℚ) / 2)
      = vQ 9 + L18.ofInt wA
  rw [mulVec_map_half M4m (fun k => Hm k 0), M4_H_col0_eq]
  funext i
  simp [vQ, EvenLattice.ofInt]
  ring

lemma autQ_eM4_vQ9 : L18.autQ eM4.1 (vQ 9) = vQ 0 + L18.ofInt wB := by
  rw [EvenLattice.autQ_apply]
  have hmat : L18.autMatrixQ eM4.1 = M4m.map (Int.castRingHom ℚ) := by
    simp only [EvenLattice.autMatrixQ, eM4_spec]
  rw [hmat]
  change (M4m.map (Int.castRingHom ℚ)) *ᵥ (fun i => ((fun k => Hm k 9) i : ℚ) / 2)
      = vQ 0 + L18.ofInt wB
  rw [mulVec_map_half M4m (fun k => Hm k 9), M4_H_col9_eq]
  funext i
  simp [vQ, EvenLattice.ofInt]
  ring

lemma discAut_classOf (e : EvenLattice.OL L18) (x : L18.VQ) (hx : x ∈ L18.dualLattice) :
    L18.discAut e (L18.classOf x hx)
      = L18.classOf (L18.autQ e.1 x) (L18.dualMap e.1 e.2 ⟨x, hx⟩).2 := by
  show L18.discAut e (L18.mkA ⟨x, hx⟩) = L18.mkA (L18.dualMap e.1 e.2 ⟨x, hx⟩)
  exact L18.discAut_mkA e ⟨x, hx⟩

lemma classOf_congr (x y : L18.VQ) (hx : x ∈ L18.dualLattice) (hy : y ∈ L18.dualLattice)
    (hxy : x - y ∈ L18.intLattice) : L18.classOf x hx = L18.classOf y hy :=
  (EvenLattice.classOf_eq_iff L18 x y hx hy).mpr hxy

lemma discAut_eM4_cA : L18.discAut eM4 cA = cB := by
  unfold cA cB
  rw [discAut_classOf]
  exact classOf_congr (L18.autQ eM4.1 (vQ 0)) (vQ 9)
    (L18.dualMap eM4.1 eM4.2 ⟨vQ 0, vQ_mem_dual 0⟩).2 (vQ_mem_dual 9) (by
      refine ⟨wA, ?_⟩
      rw [autQ_eM4_vQ0]
      funext i
      simp [EvenLattice.ofInt])

lemma discAut_eM4_cB : L18.discAut eM4 cB = cA := by
  unfold cA cB
  rw [discAut_classOf]
  exact classOf_congr (L18.autQ eM4.1 (vQ 9)) (vQ 0)
    (L18.dualMap eM4.1 eM4.2 ⟨vQ 9, vQ_mem_dual 9⟩).2 (vQ_mem_dual 0) (by
      refine ⟨wB, ?_⟩
      rw [autQ_eM4_vQ9]
      funext i
      simp [EvenLattice.ofInt])

lemma pi_eM4_ne_zero : L18.pi eM4 ≠ 0 := by
  intro h
  have h1 : L18.discAut eM4 cA = cA := by
    have := congrArg (fun q : PaperB.QAut L18.discForm => (q : AddAut L18.A) cA) h
    simpa [EvenLattice.pi] using this
  rw [discAut_eM4_cA] at h1
  exact cA_ne_cB h1.symm

/-- `Q = Aut(A_L, q_L)` has exactly two elements: `0` and `π(M)`. -/
theorem QAut_eq_zero_or_theta (q : PaperB.QAut L18.discForm) :
    q = 0 ∨ q = L18.pi eM4 := by
  have hq : ∀ a : L18.A, L18.discForm (q.1 a) = L18.discForm a := q.2
  have hcA : q.1 cA = cA ∨ q.1 cA = cB := by
    have ha := A_L_eq_four (q.1 cA)
    have hqa : L18.discForm (q.1 cA) = ((1/4 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [hq cA, discForm_cA]
    rcases ha with h | h | h | h
    · exfalso
      rw [h, EvenLattice.discForm_zero] at hqa
      exact addCircle_quarter_ne_zero hqa.symm
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [h, ← cC_eq, discForm_cC] at hqa
      exact addCircle_half_ne_quarter hqa
  have hcB : q.1 cB = cA ∨ q.1 cB = cB := by
    have ha := A_L_eq_four (q.1 cB)
    have hqb : L18.discForm (q.1 cB) = ((1/4 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [hq cB, discForm_cB]
    rcases ha with h | h | h | h
    · exfalso
      rw [h, EvenLattice.discForm_zero] at hqb
      exact addCircle_quarter_ne_zero hqb.symm
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [h, ← cC_eq, discForm_cC] at hqb
      exact addCircle_half_ne_quarter hqb
  rcases hcA with hA | hA <;> rcases hcB with hB | hB
  · exfalso
    exact cA_ne_cB (q.1.injective (by rw [hA, hB]))
  · left
    apply Subtype.ext
    apply AddEquiv.ext
    intro a
    rcases A_L_eq_four a with rfl | rfl | rfl | rfl
    · simp
    · simpa using hA
    · simpa using hB
    · simp [map_add, hA, hB]
  · right
    apply Subtype.ext
    apply AddEquiv.ext
    intro a
    rcases A_L_eq_four a with rfl | rfl | rfl | rfl
    · simp
    · show q.1 cA = L18.discAut eM4 cA
      rw [hA, discAut_eM4_cA]
    · show q.1 cB = L18.discAut eM4 cB
      rw [hB, discAut_eM4_cB]
    · show q.1 (cA + cB) = L18.discAut eM4 (cA + cB)
      rw [map_add, map_add, hA, hB, discAut_eM4_cA, discAut_eM4_cB]
  · exfalso
    exact cA_ne_cB (q.1.injective (by rw [hA, hB]))

/-- `π : O(L) → Q` is surjective. -/
theorem L18_pi_surjective : L18.PiSurjective := by
  intro q
  rcases QAut_eq_zero_or_theta q with h | h
  · exact ⟨0, by rw [h]; exact map_zero L18.pi⟩
  · exact ⟨eM4, by rw [h]⟩

/-- `A_L` has exponent `2`. -/
lemma cA_add_cA : cA + cA = 0 := by
  have h : cA + cA = L18.classOf (vQ 0 + vQ 0)
      (L18.dualLattice.add_mem (vQ_mem_dual 0) (vQ_mem_dual 0)) :=
    (L18.classOf_add (vQ 0) (vQ 0) (vQ_mem_dual 0) (vQ_mem_dual 0)).symm
  rw [h]
  exact classOf_eq_zero_of_mem _ _
    ⟨fun i => Hm i 0, by funext i; simp [vQ, EvenLattice.ofInt]⟩

lemma cB_add_cB : cB + cB = 0 := by
  have h : cB + cB = L18.classOf (vQ 9 + vQ 9)
      (L18.dualLattice.add_mem (vQ_mem_dual 9) (vQ_mem_dual 9)) :=
    (L18.classOf_add (vQ 9) (vQ 9) (vQ_mem_dual 9) (vQ_mem_dual 9)).symm
  rw [h]
  exact classOf_eq_zero_of_mem _ _
    ⟨fun i => Hm i 9, by funext i; simp [vQ, EvenLattice.ofInt]⟩

/-- `A_L` is of exponent `2`. -/
theorem L18_A_expTwo : PaperB.IsExpTwo L18.A := by
  intro a
  rw [two_nsmul]
  rcases A_L_eq_four a with rfl | rfl | rfl | rfl
  · simp
  · exact cA_add_cA
  · exact cB_add_cB
  · calc cA + cB + (cA + cB) = cA + cA + (cB + cB) := by abel
      _ = 0 := by rw [cA_add_cA, cB_add_cB]; simp

/-- `|Q| = 2`. -/
theorem L18_QAut_card : Nat.card (PaperB.QAut L18.discForm) = 2 := by
  classical
  haveI : Finite L18.A := L18.finite_A
  haveI : Fintype (PaperB.QAut L18.discForm) := Fintype.ofFinite _
  have h : (Finset.univ : Finset (PaperB.QAut L18.discForm)) = {0, L18.pi eM4} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact QAut_eq_zero_or_theta q
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact fun h => pi_eM4_ne_zero h.symm), Finset.card_singleton]

/-- The two elements of `Q ≅ C₂`: `θ + θ = 0`. -/
lemma theta_add_theta : L18.pi eM4 + L18.pi eM4 = 0 := by
  rcases QAut_eq_zero_or_theta (L18.pi eM4 + L18.pi eM4) with h | h
  · exact h
  · exfalso
    have h' : L18.pi eM4 = 0 := by
      have h2 := congrArg (fun x => x + (-(L18.pi eM4))) h
      simpa [add_assoc] using h2
    exact pi_eM4_ne_zero h'

/-- Reduction of splitting to the existence of an involution with `π(g) = π(M)`. -/
theorem L18_splits_iff_involution :
    L18.Splits ↔ ∃ g : EvenLattice.OL L18, g + g = 0 ∧ L18.pi g = L18.pi eM4 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s (L18.pi eM4), ?_, ?_⟩
    · rw [← map_add, theta_add_theta, map_zero]
    · have := congrArg (fun f : PaperB.QAut L18.discForm →+ PaperB.QAut L18.discForm =>
        f (L18.pi eM4)) hs
      simpa using this
  · rintro ⟨g, hg, hπg⟩
    classical
    refine ⟨{
      toFun := fun q => if q = 0 then 0 else g
      map_zero' := by simp
      map_add' := by
        intro q₁ q₂
        rcases QAut_eq_zero_or_theta q₁ with h₁ | h₁ <;>
          rcases QAut_eq_zero_or_theta q₂ with h₂ | h₂
        · simp [h₁, h₂]
        · simp [h₁, h₂, pi_eM4_ne_zero]
        · simp [h₁, h₂, pi_eM4_ne_zero]
        · simp [h₁, h₂, theta_add_theta, hg, pi_eM4_ne_zero] }, ?_⟩
    apply AddMonoidHom.ext
    intro q
    rcases QAut_eq_zero_or_theta q with h | h
    · simpa [h] using (map_zero L18.pi)
    · simp [h, hπg, pi_eM4_ne_zero]

/-- If every involution of `O(L)` maps trivially under `π`, then the extension `(1.1)`
does not split. This is the exact final step of the paper's non-splitting proof for
`thm:r18` (the hypothesis itself is not proved here). -/
theorem not_splits_of_involutions_trivial
    (h : ∀ g : EvenLattice.OL L18, g + g = 0 → L18.pi g = 0) : ¬ L18.Splits := by
  intro hs
  rcases (L18_splits_iff_involution).mp hs with ⟨g, hg, hπg⟩
  have h0 := h g hg
  rw [hπg] at h0
  exact pi_eM4_ne_zero h0

end PaperB.R18

/-! ## Axiom audit for the new results -/
#print axioms PaperB.R18.E0_gram_apply
#print axioms PaperB.R18.Linv0_E0_apply
#print axioms PaperB.R18.GLQ_posDef
#print axioms PaperB.R18.L18_posDef
#print axioms PaperB.R18.L18_det
#print axioms PaperB.R18.L18_even
#print axioms PaperB.R18.GLQ_mulVec_vQ
#print axioms PaperB.R18.vQ_mem_dual
#print axioms PaperB.R18.bilinQ_vQ0
#print axioms PaperB.R18.bilinQ_vQ9
#print axioms PaperB.R18.bilinQ_vQ0_vQ9
#print axioms PaperB.R18.bilinQ_vQsum
#print axioms PaperB.R18.discForm_cA
#print axioms PaperB.R18.discForm_cB
#print axioms PaperB.R18.discForm_cC
#print axioms PaperB.R18.cA_ne_zero
#print axioms PaperB.R18.cB_ne_zero
#print axioms PaperB.R18.cA_ne_cB
#print axioms PaperB.R18.cC_ne_zero
#print axioms PaperB.R18.card_A_L18
#print axioms PaperB.R18.A_L_eq_four
#print axioms PaperB.R18.discAut_eM4_cA
#print axioms PaperB.R18.discAut_eM4_cB
#print axioms PaperB.R18.pi_eM4_ne_zero
#print axioms PaperB.R18.QAut_eq_zero_or_theta
#print axioms PaperB.R18.L18_pi_surjective
#print axioms PaperB.R18.L18_QAut_card
#print axioms PaperB.R18.theta_add_theta
#print axioms PaperB.R18.L18_splits_iff_involution

#print axioms PaperB.R18.cA_add_cA
#print axioms PaperB.R18.cB_add_cB
#print axioms PaperB.R18.L18_A_expTwo
#print axioms PaperB.R18.not_splits_of_involutions_trivial
