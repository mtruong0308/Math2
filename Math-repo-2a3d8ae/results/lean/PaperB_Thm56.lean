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
open Matrix

end EvenLattice

end AutLiftCore

/-!
  Paper B, §6: the family `L_p = U ⊕ ⟨16p⟩` (Theorem thm:lp) and its stabilisation
  (Theorem thm:stab).
-/

namespace PaperBThm56

set_option maxHeartbeats 2000000

open Matrix AutLiftCore

/-! ## The lattice `L_p = U ⊕ ⟨16p⟩` -/

/-- The Gram matrix `G_p = diag((0 1; 1 0), 16p)` of `L_p = U ⊕ ⟨16p⟩`. -/
def Gp (p : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 16 * (p : ℤ)]

lemma Gp_symm (p : ℕ) : (Gp p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gp]

lemma Gp_det (p : ℕ) : (Gp p).det = -(16 * (p : ℤ)) := by
  simp [Gp, Matrix.det_fin_three]

lemma Gp_even_diag (p : ℕ) : ∀ i, Even (Gp p i i) := by
  intro i; fin_cases i <;> simp [Gp]
  exact ⟨8 * (p : ℤ), by ring⟩

lemma Gp_det_ne_zero (p : ℕ) (hp : p ≠ 0) : (Gp p).det ≠ 0 := by
  rw [Gp_det]
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  simpa using hp'

/-- The even lattice `L_p = U ⊕ ⟨16p⟩` of rank 3, signature `(2,1)`, determinant `-16p`. -/
abbrev Lp (p : ℕ) (hp : p ≠ 0) : EvenLattice :=
  ⟨3, Gp p, Gp_symm p, Gp_even_diag p, Gp_det_ne_zero p hp⟩

/-- The vector `v = e₃` of `L_p ⊗ ℚ`. -/
def vvec : Fin 3 → ℚ := fun i => if i = 2 then 1 else 0

/-- The generator `x = v/(16p)` of `L_p^∨`. -/
def xgen (p : ℕ) : Fin 3 → ℚ :=
  fun i => if i = 2 then (((16 * (p : ℤ) : ℤ)) : ℚ)⁻¹ else 0

lemma xgen_apply_zero (p : ℕ) : xgen p 0 = 0 := rfl
lemma xgen_apply_one (p : ℕ) : xgen p 1 = 0 := rfl
lemma xgen_apply_two (p : ℕ) : xgen p 2 = (((16 * (p : ℤ) : ℤ)) : ℚ)⁻¹ := rfl

lemma xgen_den_ne_zero (p : ℕ) (hp : p ≠ 0) : (((16 * (p : ℤ) : ℤ)) : ℚ) ≠ 0 := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  push_cast
  positivity

/-- Coordinate formula for the bilinear form of `L_p`. -/
lemma bilinQ_Lp_apply (p : ℕ) (hp : p ≠ 0) (x y : Fin 3 → ℚ) :
    (Lp p hp).bilinQ x y = x 0 * y 1 + x 1 * y 0 + (16 * (p : ℚ)) * x 2 * y 2 := by
  rw [EvenLattice.bilinQ_apply]
  simp only [Fin.sum_univ_three, Lp, Gp, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val]
  push_cast
  ring

/-- Characterisation of `L_p^∨ = ℤ e ⊕ ℤ f ⊕ (1/16p) ℤ v`. -/
lemma mem_dualLattice_Lp_iff (p : ℕ) (hp : p ≠ 0) (x : Fin 3 → ℚ) :
    x ∈ (Lp p hp).dualLattice ↔
      (∃ a : ℤ, x 0 = a) ∧ (∃ b : ℤ, x 1 = b) ∧
        (∃ c : ℤ, (16 * (p : ℚ)) * x 2 = c) := by
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := hx (fun i : Fin 3 => if i = 0 then 1 else 0)
    obtain ⟨a, ha⟩ := hx (fun i : Fin 3 => if i = 1 then 1 else 0)
    obtain ⟨c, hc⟩ := hx (fun i : Fin 3 => if i = 2 then 1 else 0)
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨c, ?_⟩⟩
    · rw [← ha, bilinQ_Lp_apply]; simp
    · rw [← hb, bilinQ_Lp_apply]; simp
    · rw [← hc, bilinQ_Lp_apply]; simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ y
    refine ⟨a * y 1 + b * y 0 + c * y 2, ?_⟩
    rw [bilinQ_Lp_apply, ha, hb, hc]
    simp only [EvenLattice.ofInt_apply]
    push_cast
    ring

/-- `classOf` commutes with integer multiplication. -/
lemma classOf_zsmul (L : EvenLattice) (x : L.VQ) (hx : x ∈ L.dualLattice) (k : ℤ) :
    L.classOf (k • x) (L.dualLattice.zsmul_mem hx k) = k • L.classOf x hx := by
  change (QuotientAddGroup.mk' L.intSubgroup) (k • (⟨x, hx⟩ : L.dualLattice))
      = k • (QuotientAddGroup.mk' L.intSubgroup ⟨x, hx⟩)
  rw [map_zsmul]

/-- Every element of `Fin 3` is `0`, `1` or `2`. -/
lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- The vector `e₃ ∈ L_p`. -/
def vint : Fin 3 → ℤ := fun i => if i = 2 then 1 else 0

lemma xgen_smul_16p (p : ℕ) (hp : p ≠ 0) :
    (16 * (p : ℤ)) • xgen p = (Lp p hp).ofInt vint := by
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp [xgen, vint]
  · simp [xgen, vint]
  · simp only [vint, Pi.smul_apply, EvenLattice.ofInt_apply, xgen_apply_two, if_true,
      Int.cast_one]
    rw [zsmul_eq_mul]
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    push_cast
    exact mul_inv_cancel₀ (by positivity)

lemma xgen_mem (p : ℕ) (hp : p ≠ 0) : xgen p ∈ (Lp p hp).dualLattice := by
  rw [mem_dualLattice_Lp_iff]
  refine ⟨⟨0, by simp [xgen]⟩, ⟨0, by simp [xgen]⟩, ⟨1, ?_⟩⟩
  simp only [xgen_apply_two]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma zsmul_xgen_mem (p : ℕ) (hp : p ≠ 0) (k : ℤ) :
    k • xgen p ∈ (Lp p hp).dualLattice := by
  rw [mem_dualLattice_Lp_iff]
  refine ⟨⟨0, by simp [xgen]⟩, ⟨0, by simp [xgen]⟩, ⟨k, ?_⟩⟩
  simp only [Pi.smul_apply, xgen_apply_two, smul_eq_mul, zsmul_eq_mul]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp

/-- The distinguished generator `x_0 = v/(16p)` of `A_{L_p}`. -/
noncomputable def gen (p : ℕ) (hp : p ≠ 0) : (Lp p hp).A :=
  (Lp p hp).classOf (xgen p) (xgen_mem p hp)

/-- `(16p) • x_0 = 0` in `A_{L_p}`. -/
lemma gen_zsmul_16p (p : ℕ) (hp : p ≠ 0) : (16 * (p : ℤ)) • gen p hp = 0 := by
  rw [gen, ← classOf_zsmul, ← (Lp p hp).classOf_zero]
  rw [EvenLattice.classOf_eq_iff]
  refine ⟨vint, ?_⟩
  rw [sub_zero, xgen_smul_16p p hp]

/-- The map `ℤ → A_{L_p}`, `k ↦ k • x_0`. -/
noncomputable def genHom (p : ℕ) (hp : p ≠ 0) : ℤ →+ (Lp p hp).A where
  toFun k := k • gen p hp
  map_zero' := zero_zsmul _
  map_add' a b := add_zsmul _ a b

/-- The map `ℤ/16p → A_{L_p}`, `k ↦ k • x_0`. -/
noncomputable def zmodToA (p : ℕ) (hp : p ≠ 0) : ZMod (16 * p) →+ (Lp p hp).A :=
  ZMod.lift (16 * p) ⟨genHom p hp, by
    have h : ((16 * p : ℕ) : ℤ) = 16 * (p : ℤ) := by push_cast; ring
    show ((16 * p : ℕ) : ℤ) • gen p hp = 0
    rw [h]; exact gen_zsmul_16p p hp⟩

lemma zmodToA_intCast (p : ℕ) (hp : p ≠ 0) (k : ℤ) :
    zmodToA p hp (k : ZMod (16 * p)) = k • gen p hp := by
  rw [zmodToA, ZMod.lift_coe]
  rfl

lemma zmodToA_val (p : ℕ) (hp : p ≠ 0) (k : ZMod (16 * p)) :
    zmodToA p hp k = (k.val : ℤ) • gen p hp := by
  haveI : NeZero (16 * p) := ⟨by omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  have h : ((k.val : ℕ) : ZMod (16 * p)) = ((k.val : ℤ) : ZMod (16 * p)) := by push_cast; ring
  rw [h, zmodToA_intCast]

/-- `vab a b = a e₁ + b e₂` in coordinates. -/
def vab (a b : ℤ) : Fin 3 → ℤ := fun i => if i = 0 then a else if i = 1 then b else 0

lemma vab_apply_zero (a b : ℤ) : vab a b 0 = a := rfl
lemma vab_apply_one (a b : ℤ) : vab a b 1 = b := rfl
lemma vab_apply_two (a b : ℤ) : vab a b 2 = 0 := rfl

lemma zmodToA_surjective (p : ℕ) (hp : p ≠ 0) :
    Function.Surjective (zmodToA p hp) := by
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, ⟨c0, hc0⟩⟩ :=
      (mem_dualLattice_Lp_iff p hp x.1).mp x.2
    have hmem : x.1 - c0 • xgen p ∈ (Lp p hp).intLattice := by
      refine ⟨vab a0 b0, ?_⟩
      funext i
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [vab, xgen, ha0]
      · simp [vab, xgen, hb0]
      · have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
        have hx2 : (x.1 2 : ℚ) = (c0 : ℚ) / (16 * (p : ℚ)) := by
          field_simp
          linarith [hc0]
        have hcast : (((16 * (p : ℤ) : ℤ)) : ℚ) = 16 * (p : ℚ) := by push_cast; ring
        change x.1 2 - (c0 • xgen p) 2 = ((vab a0 b0 2 : ℤ) : ℚ)
        rw [Pi.smul_apply, zsmul_eq_mul, xgen_apply_two, hcast, vab_apply_two, Int.cast_zero,
          hx2, div_eq_mul_inv]
        ring
    have hcl : (Lp p hp).classOf x.1 x.2 = c0 • gen p hp := by
      have h2 : (Lp p hp).classOf x.1 x.2
          = (Lp p hp).classOf (c0 • xgen p) (zsmul_xgen_mem p hp c0) := by
        rw [EvenLattice.classOf_eq_iff]
        exact hmem
      rw [h2, gen]
      exact classOf_zsmul (Lp p hp) (xgen p) (xgen_mem p hp) c0
    refine ⟨(c0 : ZMod (16 * p)), ?_⟩
    show zmodToA p hp (c0 : ZMod (16 * p)) = (Lp p hp).classOf x.1 x.2
    rw [hcl, zmodToA_intCast]

lemma zmodToA_injective (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (zmodToA p hp) := by
  haveI : NeZero (16 * p) := ⟨by omega⟩
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [zmodToA_val] at hk
  have hk' : ((k.val : ℕ) : ℤ) • gen p hp = 0 := by
    have h : ((k.val : ℕ) : ℤ) = (k.val : ℤ) := by push_cast; ring
    rw [h]; exact hk
  rw [gen] at hk'
  rw [← classOf_zsmul] at hk'
  rw [← (Lp p hp).classOf_zero] at hk'
  rw [EvenLattice.classOf_eq_iff] at hk'
  obtain ⟨v, hv⟩ := hk'
  have h2 : (v 2 : ℚ) * (16 * (p : ℚ)) = (k.val : ℚ) := by
    have hvv := congrFun hv 2
    rw [Pi.sub_apply, Pi.zero_apply, sub_zero, Pi.smul_apply, zsmul_eq_mul, xgen_apply_two,
      EvenLattice.ofInt_apply] at hvv
    have hcast : (((16 * (p : ℤ) : ℤ)) : ℚ) = 16 * (p : ℚ) := by push_cast; ring
    rw [hcast] at hvv
    have hkcast : ((((k.val : ℕ) : ℤ)) : ℚ) = (k.val : ℚ) := by push_cast; ring
    rw [hkcast] at hvv
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    rw [← hvv]
    field_simp
  have hdvd : 16 * (p : ℤ) ∣ (k.val : ℤ) := by
    refine ⟨v 2, ?_⟩
    have h2' : (v 2 : ℚ) * ((16 * (p : ℤ) : ℤ) : ℚ) = ((k.val : ℤ) : ℚ) := by
      push_cast
      exact h2
    have h2i : (v 2 : ℤ) * (16 * (p : ℤ)) = (k.val : ℤ) := by exact_mod_cast h2'
    rw [← h2i]; ring
  have hlt : k.val < 16 * p := ZMod.val_lt k
  have hzero : k.val = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    have h1 : (k.val : ℤ) < 16 * (p : ℤ) := by exact_mod_cast hlt
    have hp0 : (0:ℤ) < (p:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    have ht0 : t = 0 := by
      rcases lt_trichotomy t 0 with hneg | hz | hpos
      · nlinarith
      · exact hz
      · nlinarith
    have hk0 : (k.val : ℤ) = 0 := by rw [ht, ht0, mul_zero]
    exact_mod_cast hk0
  rw [ZMod.val_eq_zero] at hzero
  exact hzero

/-- `ℤ/16p ≃+ A_{L_p}`, `k ↦ k x_0`. -/
noncomputable def zmodEquivA (p : ℕ) (hp : p ≠ 0) :
    ZMod (16 * p) ≃+ (Lp p hp).A :=
  AddEquiv.ofBijective (zmodToA p hp) ⟨zmodToA_injective p hp, zmodToA_surjective p hp⟩

lemma zmodEquivA_apply (p : ℕ) (hp : p ≠ 0) (k : ZMod (16 * p)) :
    zmodEquivA p hp k = zmodToA p hp k := rfl

/-- `q_{L_p}(x_0) = 1/(32p) mod 1`. -/
lemma discForm_gen (p : ℕ) (hp : p ≠ 0) :
    (Lp p hp).discForm (gen p hp) = ((1 / (32 * (p : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by
  rw [gen, EvenLattice.discForm_classOf]
  simp only [EvenLattice.qQ]
  rw [bilinQ_Lp_apply]
  simp only [xgen_apply_zero, xgen_apply_one, xgen_apply_two]
  refine congrArg (fun q : ℚ => (q : AddCircle (1 : ℚ))) ?_
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  ring

/-- `q_{L_p}(k x_0) = k²/(32p) mod 1`. -/
lemma discForm_zsmul_gen (p : ℕ) (hp : p ≠ 0) (k : ℤ) :
    (Lp p hp).discForm (k • gen p hp)
      = (((k : ℚ) ^ 2 / (32 * (p : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by
  have h : (k • gen p hp)
      = (Lp p hp).classOf (k • xgen p) (zsmul_xgen_mem p hp k) := by
    rw [gen]; exact (classOf_zsmul (Lp p hp) (xgen p) (xgen_mem p hp) k).symm
  rw [h, EvenLattice.discForm_classOf]
  simp only [EvenLattice.qQ]
  rw [bilinQ_Lp_apply]
  simp only [Pi.smul_apply, xgen_apply_zero, xgen_apply_one, xgen_apply_two, smul_eq_mul,
    zsmul_eq_mul]
  refine congrArg (fun q : ℚ => (q : AddCircle (1 : ℚ))) ?_
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hcast : (((16 * (p : ℤ) : ℤ)) : ℚ) = 16 * (p : ℚ) := by push_cast; ring
  simp only [hcast]
  field_simp
  ring

/-- Theorem thm:lp, clause (1): `A_{L_p} ≅ ℤ/16p`, generated by `x = v/(16p)` with
`q(x) = 1/(32p) mod 1`. -/
theorem thm_lp_clause1 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    ∃ e : ZMod (16 * p) ≃+ (Lp p hp.ne_zero).A,
      e 1 = gen p hp.ne_zero ∧
      (Lp p hp.ne_zero).discForm (e 1)
          = ((1 / (32 * (p : ℚ)) : ℚ) : AddCircle (1 : ℚ)) ∧
      (∀ k : ZMod (16 * p), (Lp p hp.ne_zero).discForm (e k)
          = (((k.val : ℚ) ^ 2 / (32 * (p : ℚ)) : ℚ) : AddCircle (1 : ℚ))) := by
  refine ⟨zmodEquivA p hp.ne_zero, ?_, ?_, ?_⟩
  · have h1 : ((1 : ℤ) : ZMod (16 * p)) = (1 : ZMod (16 * p)) := by simp
    rw [← h1, zmodEquivA_apply, zmodToA_intCast]
    simp
  · have h1 : ((1 : ℤ) : ZMod (16 * p)) = (1 : ZMod (16 * p)) := by simp
    rw [show zmodEquivA p hp.ne_zero 1 = gen p hp.ne_zero by
      rw [← h1, zmodEquivA_apply, zmodToA_intCast]; simp]
    exact discForm_gen p hp.ne_zero
  · intro k
    rw [zmodEquivA_apply, zmodToA_val]
    exact discForm_zsmul_gen p hp.ne_zero (k.val : ℤ)

/-! ### The discriminant form of `L_p` is a quadratic form -/

lemma polar_eq_polar (L : EvenLattice) (a b : L.A) :
    PaperB.polar L.discForm a b = L.polar a b := by
  rw [PaperB.polar, L.discForm_add]; abel

lemma isQuadQZ_discForm (L : EvenLattice) : PaperB.IsQuadQZ L.discForm where
  map_zero := L.discForm_zero
  polar_add_left x y z := by
    rw [polar_eq_polar, polar_eq_polar, polar_eq_polar, L.polar_add_left]
  polar_add_right x y z := by
    rw [polar_eq_polar, polar_eq_polar, polar_eq_polar, L.polar_add_right]
  polar_self x := by
    induction x using QuotientAddGroup.induction_on with
    | H w =>
      rw [polar_eq_polar]
      change ((L.bilinQ w.1 w.1 : ℚ) : AddCircle (1 : ℚ))
        = 2 • L.discForm (QuotientAddGroup.mk w)
      rw [show L.discForm (QuotientAddGroup.mk w)
          = ((L.bilinQ w.1 w.1 / 2 : ℚ) : AddCircle (1 : ℚ)) from rfl]
      rw [two_nsmul, ← AddCircle.coe_add]
      congr 1
      ring

/-! ### The multiplier of an endomorphism on the generator `x_0` -/

/-- The multiplier of an endomorphism of `A_{L_p}` on the generator `x_0 = v/(16p)`. -/
noncomputable def multIdx (p : ℕ) (hp : p ≠ 0)
    (f : (Lp p hp).A →+ (Lp p hp).A) : ZMod (16 * p) :=
  (zmodEquivA p hp).symm (f (gen p hp))

lemma zmodEquivA_multIdx (p : ℕ) (hp : p ≠ 0) (f : (Lp p hp).A →+ (Lp p hp).A) :
    zmodEquivA p hp (multIdx p hp f) = f (gen p hp) := by
  simp [multIdx]

lemma addMonoidHom_eq_of_gen (p : ℕ) (hp : p ≠ 0)
    {f g : (Lp p hp).A →+ (Lp p hp).A} (h : f (gen p hp) = g (gen p hp)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨k, hk⟩ := zmodToA_surjective p hp x
  rw [← hk, zmodToA_val, map_zsmul, map_zsmul, h]

lemma addMonoidHom_eq_smul (p : ℕ) (hp : p ≠ 0)
    (f : (Lp p hp).A →+ (Lp p hp).A) :
    f = ((multIdx p hp f).val : ℤ) • AddMonoidHom.id (Lp p hp).A := by
  symm
  apply addMonoidHom_eq_of_gen p hp
  show ((multIdx p hp f).val : ℤ) • gen p hp = f (gen p hp)
  rw [← zmodEquivA_multIdx p hp f, zmodEquivA_apply, zmodToA_val]

lemma apply_eq_smul (p : ℕ) (hp : p ≠ 0)
    (f : (Lp p hp).A →+ (Lp p hp).A) (x : (Lp p hp).A) :
    f x = ((multIdx p hp f).val : ℤ) • x := by
  conv_lhs => rw [addMonoidHom_eq_smul p hp f]
  simp

lemma zmodEquivA_multIdx_aut (p : ℕ) (hp : p ≠ 0) (f : AddAut (Lp p hp).A) :
    zmodEquivA p hp (multIdx p hp (f : (Lp p hp).A →+ (Lp p hp).A)) = f (gen p hp) :=
  zmodEquivA_multIdx p hp (f : (Lp p hp).A →+ (Lp p hp).A)

lemma aut_apply_eq_smul (p : ℕ) (hp : p ≠ 0) (f : AddAut (Lp p hp).A) (x : (Lp p hp).A) :
    f x = ((multIdx p hp (f : (Lp p hp).A →+ (Lp p hp).A)).val : ℤ) • x :=
  apply_eq_smul p hp (f : (Lp p hp).A →+ (Lp p hp).A) x

/-! ### Extracting an integer from an equality in `ℚ/ℤ` -/

lemma dvd_of_addCircle_eq (a b : ℚ)
    (h : (a : AddCircle (1 : ℚ)) = (b : AddCircle (1 : ℚ))) :
    ∃ m : ℤ, a - b = (m : ℚ) := by
  have h0 : ((a - b : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  exact ⟨m, by simpa using hm.symm⟩

lemma addCircle_eq_of_dvd_sub (p : ℕ) (hp : p ≠ 0) {m n : ℤ}
    (h : (32 * (p : ℤ)) ∣ m - n) :
    (((m : ℚ) / (32 * (p : ℚ)) : ℚ) : AddCircle (1 : ℚ))
      = (((n : ℚ) / (32 * (p : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨t, ht⟩ := h
  apply EvenLattice.addCircle_eq_of_sub_int t
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have htQ : ((m - n : ℤ) : ℚ) = ((32 * (p : ℤ) * t : ℤ) : ℚ) := by rw [ht]
  push_cast at htQ
  push_cast
  field_simp
  linarith

/-- `f ∈ Q_p` iff its multiplier `u` satisfies `u² ≡ 1 mod 32p`. -/
lemma mem_QAut_iff_dvd (p : ℕ) (hp : p ≠ 0) (f : AddAut (Lp p hp).A) :
    f ∈ PaperB.QAut (Lp p hp).discForm ↔
      (32 * (p : ℤ)) ∣ ((multIdx p hp (f : (Lp p hp).A →+ (Lp p hp).A)).val : ℤ) ^ 2 - 1 := by
  set u : ℤ := ((multIdx p hp (f : (Lp p hp).A →+ (Lp p hp).A)).val : ℤ)
  constructor
  · intro hf
    have h := hf (gen p hp)
    rw [← zmodEquivA_multIdx_aut p hp f, zmodEquivA_apply, zmodToA_val] at h
    rw [discForm_zsmul_gen, discForm_gen] at h
    obtain ⟨m, hm⟩ := dvd_of_addCircle_eq _ _ h
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    have h2 : ((u : ℚ) ^ 2 - 1) = (m : ℚ) * (32 * (p : ℚ)) := by
      have h3 := hm
      field_simp at h3
      linarith
    have h3 : (u ^ 2 - 1 : ℤ) = m * (32 * (p : ℤ)) := by exact_mod_cast h2
    refine ⟨m, ?_⟩
    rw [h3, mul_comm]
  · intro hf x
    obtain ⟨k, hk⟩ := zmodToA_surjective p hp x
    rw [← hk, aut_apply_eq_smul p hp f, zmodToA_val, ← mul_zsmul, discForm_zsmul_gen,
      discForm_zsmul_gen]
    apply addCircle_eq_of_dvd_sub p hp
    obtain ⟨t, ht⟩ := hf
    refine ⟨t * (k.val : ℤ) ^ 2, ?_⟩
    have hu : u ^ 2 - 1 = 32 * (p : ℤ) * t := ht
    calc (u * (k.val : ℤ)) ^ 2 - (k.val : ℤ) ^ 2
        = (u ^ 2 - 1) * (k.val : ℤ) ^ 2 := by ring
      _ = 32 * (p : ℤ) * t * (k.val : ℤ) ^ 2 := by rw [hu]
      _ = 32 * (p : ℤ) * (t * (k.val : ℤ) ^ 2) := by ring

/-! ### Arithmetic of `p ≡ 5 (mod 8)` -/

lemma emod_eq_of_eq_mul_add {n : ℤ} (hn : 0 < n) {a m k : ℤ} (h : a = n * m + k)
    (hk0 : 0 ≤ k) (hkn : k < n) : a % n = k := by
  rw [h, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hkn]

/-- `u² ≡ 1 mod 32` forces `u ≡ ±1 mod 16`. -/
lemma mod32_sq_eq_one (u : ℤ) (h : (32 : ℤ) ∣ u ^ 2 - 1) :
    u % 16 = 1 ∨ u % 16 = 15 := by
  have h0 : ((u : ZMod 32) ^ 2 - 1) = 0 := by
    rw [← Int.cast_pow, ← Int.cast_one, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
  have hsq : (u : ZMod 32) ^ 2 = 1 := by
    rw [← sub_eq_zero]; exact h0
  have hcases : ∀ x : ZMod 32, x ^ 2 = 1 → x = 1 ∨ x = 15 ∨ x = 17 ∨ x = 31 := by decide
  have hmem := hcases (u : ZMod 32) hsq
  rcases hmem with h1 | h1 | h1 | h1
  · left
    have hd : (32 : ℤ) ∣ u - 1 := by
      have h2 : ((u - 1 : ℤ) : ZMod 32) = 0 := by
        simp only [Int.cast_sub, Int.cast_one]
        exact sub_eq_zero.mpr (by simpa using h1)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 1) 32).mp h2
    obtain ⟨t, ht⟩ := hd
    exact emod_eq_of_eq_mul_add (by norm_num) (a := u) (m := 2 * t) (k := 1)
      (by linarith) (by norm_num) (by norm_num)
  · right
    have hd : (32 : ℤ) ∣ u - 15 := by
      have h2 : ((u - 15 : ℤ) : ZMod 32) = 0 := by
        simp only [Int.cast_sub, show ((15 : ℤ) : ZMod 32) = (15 : ZMod 32) by norm_num]
        exact sub_eq_zero.mpr (by simpa using h1)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 15) 32).mp h2
    obtain ⟨t, ht⟩ := hd
    exact emod_eq_of_eq_mul_add (by norm_num) (a := u) (m := 2 * t) (k := 15)
      (by linarith) (by norm_num) (by norm_num)
  · left
    have hd : (32 : ℤ) ∣ u - 17 := by
      have h2 : ((u - 17 : ℤ) : ZMod 32) = 0 := by
        simp only [Int.cast_sub, show ((17 : ℤ) : ZMod 32) = (17 : ZMod 32) by norm_num]
        exact sub_eq_zero.mpr (by simpa using h1)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 17) 32).mp h2
    obtain ⟨t, ht⟩ := hd
    exact emod_eq_of_eq_mul_add (by norm_num) (a := u) (m := 2 * t + 1) (k := 1)
      (by linarith) (by norm_num) (by norm_num)
  · right
    have hd : (32 : ℤ) ∣ u - 31 := by
      have h2 : ((u - 31 : ℤ) : ZMod 32) = 0 := by
        simp only [Int.cast_sub, show ((31 : ℤ) : ZMod 32) = (31 : ZMod 32) by norm_num]
        exact sub_eq_zero.mpr (by simpa using h1)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 31) 32).mp h2
    obtain ⟨t, ht⟩ := hd
    exact emod_eq_of_eq_mul_add (by norm_num) (a := u) (m := 2 * t + 1) (k := 15)
      (by linarith) (by norm_num) (by norm_num)

/-- For prime `p`, `p ∣ u² - 1` forces `u ≡ ±1 mod p`. -/
lemma prime_dvd_sq_sub_one (p : ℕ) (hp : p.Prime) (u : ℤ) (h : (p : ℤ) ∣ u ^ 2 - 1) :
    (p : ℤ) ∣ u - 1 ∨ (p : ℤ) ∣ u + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : ((u : ZMod p) ^ 2 - 1) = 0 := by
    rw [← Int.cast_pow, ← Int.cast_one, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have h1 : ((u : ZMod p) - 1) * ((u : ZMod p) + 1) = 0 := by
    rw [← h0]; ring
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using h2
  · right
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using h2

/-- `16 ∣ n` and `p ∣ n` for odd prime `p` give `16p ∣ n`. -/
lemma dvd_mul_of_dvd_mod (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) {n : ℤ}
    (h16 : (16 : ℤ) ∣ n) (hp' : (p : ℤ) ∣ n) : (16 * (p : ℤ)) ∣ n := by
  obtain ⟨t, rfl⟩ := h16
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h16ne : ((16 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ 16 := (ZMod.intCast_zmod_eq_zero_iff_dvd 16 p).mp (by simpa using h)
    have hd' : p ∣ 16 := by exact_mod_cast hd
    have h2 : p ∣ 2 := by
      have h24 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h24] at hd'
      exact hp.dvd_of_dvd_pow hd'
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have ht : ((t : ZMod p)) = 0 := by
    have h0 : ((16 * t : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp'
    simp only [Int.cast_mul, Int.cast_ofNat] at h0
    exact (mul_eq_zero.mp h0).resolve_left h16ne
  have hpd : (p : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp ht
  obtain ⟨s, rfl⟩ := hpd
  exact ⟨s, by ring⟩

/-- Divisible by 16 from equal residues mod 16. -/
lemma dvd16_of_emod_eq {a b : ℤ} (h : a % 16 = b % 16) : (16 : ℤ) ∣ a - b := by
  refine ⟨a / 16 - b / 16, ?_⟩
  have ha := Int.emod_add_mul_ediv a 16
  have hb := Int.emod_add_mul_ediv b 16
  rw [← h] at hb
  linarith

/-- The four possible residues of a solution of `u² ≡ 1 mod 32p` in `[0, 16p)`. -/
lemma four_values (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) (u : ℤ)
    (h0 : 0 ≤ u) (hlt : u < 16 * (p : ℤ))
    (h : (32 * (p : ℤ)) ∣ u ^ 2 - 1) :
    u = 1 ∨ u = 16 * (p : ℤ) - 1 ∨ u = 10 * (p : ℤ) - 1 ∨ u = 6 * (p : ℤ) + 1 := by
  have hp5 : (5 : ℤ) ≤ (p : ℤ) := by
    have h1 : 2 ≤ p := hp.two_le
    have h2 : p % 8 = 5 := h5
    omega
  have hp8 : (p : ℤ) % 8 = 5 := by
    have h2 : p % 8 = 5 := h5
    omega
  have hq : (p : ℤ) = 8 * ((p : ℤ) / 8) + 5 := by
    have := Int.emod_add_mul_ediv (p : ℤ) 8
    rw [hp8] at this; linarith
  have hp0 : (0:ℤ) < 16 * (p : ℤ) := by omega
  have h32 : (32 : ℤ) ∣ u ^ 2 - 1 := dvd_trans ⟨(p : ℤ), by ring⟩ h
  have hpd : (p : ℤ) ∣ u ^ 2 - 1 := dvd_trans ⟨32, by ring⟩ h
  have hm := mod32_sq_eq_one u h32
  have hpdiv := prime_dvd_sq_sub_one p hp u hpd
  have key16 : ∀ n : ℤ, (16 * (p : ℤ)) ∣ n → -(16 * (p : ℤ)) < n → n < 16 * (p : ℤ) → n = 0 := by
    intro n hn hgt hnlt
    obtain ⟨t, ht⟩ := hn
    rcases lt_trichotomy t 0 with hneg | hzero | hpos
    · have : 16 * (p : ℤ) * t ≤ - (16 * (p : ℤ)) := by nlinarith
      omega
    · rw [hzero, mul_zero] at ht; omega
    · have : 16 * (p : ℤ) * t ≥ 16 * (p : ℤ) := by nlinarith
      omega
  have key32 : ∀ n : ℤ, (16 * (p : ℤ)) ∣ n → 0 < n → n < 32 * (p : ℤ) → n = 16 * (p : ℤ) := by
    intro n hn hgt hnlt
    obtain ⟨t, ht⟩ := hn
    rcases lt_trichotomy t 1 with hneg | heq | hpos
    · have : 16 * (p : ℤ) * t ≤ 0 := by nlinarith
      omega
    · rw [heq] at ht; omega
    · have : 16 * (p : ℤ) * t ≥ 32 * (p : ℤ) := by nlinarith
      omega
  have hc16 : (10 * (p : ℤ) - 1) % 16 = 1 := by
    exact emod_eq_of_eq_mul_add (by norm_num) (a := 10 * (p:ℤ) - 1)
      (m := 5 * ((p:ℤ)/8) + 3) (k := 1) (by linarith [hq]) (by norm_num) (by norm_num)
  have hnegc16 : (-(10 * (p : ℤ) - 1)) % 16 = 15 := by
    exact emod_eq_of_eq_mul_add (by norm_num) (a := -(10 * (p:ℤ) - 1))
      (m := -(5 * ((p:ℤ)/8) + 4)) (k := 15) (by linarith [hq]) (by norm_num) (by norm_num)
  rcases hm with hm | hm
  · rcases hpdiv with hd | hd
    · left
      have h16 : (16 : ℤ) ∣ u - 1 := dvd16_of_emod_eq (by rw [hm]; norm_num)
      have hd' := dvd_mul_of_dvd_mod p hp h5 h16 hd
      have := key16 (u - 1) hd' (by omega) (by omega)
      omega
    · right; right; left
      have h16 : (16 : ℤ) ∣ u - (10 * (p : ℤ) - 1) :=
        dvd16_of_emod_eq (by rw [hm, hc16])
      have hp2' : (p : ℤ) ∣ u - (10 * (p : ℤ) - 1) := by
        have : u - (10 * (p : ℤ) - 1) = (u + 1) - 10 * (p : ℤ) := by ring
        rw [this]; exact dvd_sub hd ⟨10, by ring⟩
      have hd' := dvd_mul_of_dvd_mod p hp h5 h16 hp2'
      have := key16 (u - (10 * (p : ℤ) - 1)) hd' (by omega) (by omega)
      omega
  · rcases hpdiv with hd | hd
    · right; right; right
      have h16 : (16 : ℤ) ∣ u - (-(10 * (p : ℤ) - 1)) :=
        dvd16_of_emod_eq (by rw [hm, hnegc16])
      have h16' : (16 : ℤ) ∣ u + (10 * (p : ℤ) - 1) := by
        have : u + (10 * (p : ℤ) - 1) = u - (-(10 * (p : ℤ) - 1)) := by ring
        rw [this]; exact h16
      have hp2' : (p : ℤ) ∣ u + (10 * (p : ℤ) - 1) := by
        have : u + (10 * (p : ℤ) - 1) = (u - 1) + 10 * (p : ℤ) := by ring
        rw [this]; exact dvd_add hd ⟨10, by ring⟩
      have hd' := dvd_mul_of_dvd_mod p hp h5 h16' hp2'
      have := key32 (u + (10 * (p : ℤ) - 1)) hd' (by omega) (by omega)
      omega
    · right; left
      have h15 : (16 : ℤ) ∣ u - 15 := dvd16_of_emod_eq (by rw [hm]; norm_num)
      have h16 : (16 : ℤ) ∣ u + 1 := by
        have : u + 1 = (u - 15) + 16 := by ring
        rw [this]; exact dvd_add h15 ⟨1, by ring⟩
      have hd' := dvd_mul_of_dvd_mod p hp h5 h16 hd
      rcases lt_or_eq_of_le (show u + 1 ≤ 16 * (p : ℤ) by omega) with hlt' | heq'
      · have := key16 (u + 1) hd' (by omega) hlt'
        omega
      · omega

/-! ### Clause (2): the four elements of `Q_p` -/

/-- Every element of `A_{L_p}` is killed by `16p`. -/
lemma zsmul_16p_eq_zero (p : ℕ) (hp : p ≠ 0) (x : (Lp p hp).A) :
    (16 * (p : ℤ)) • x = 0 := by
  obtain ⟨k, hk⟩ := zmodToA_surjective p hp x
  rw [← hk, zmodToA_val, ← mul_zsmul, mul_comm (16 * (p : ℤ)) (k.val : ℤ), mul_zsmul,
    gen_zsmul_16p, smul_zero]

/-- Multiplication by `n` as an automorphism of `A_{L_p}`, when `16p ∣ n² - 1`. -/
noncomputable def mulAut (p : ℕ) (hp : p ≠ 0) (n : ℤ) (hn : 16 * (p : ℤ) ∣ n ^ 2 - 1) :
    AddAut (Lp p hp).A where
  toFun x := n • x
  invFun x := n • x
  left_inv x := by
    show n • (n • x) = x
    rw [← mul_zsmul]
    obtain ⟨t, ht⟩ := hn
    have hnn : n * n = 16 * (p : ℤ) * t + 1 := by linarith [ht]
    rw [hnn, add_zsmul, mul_zsmul, zsmul_16p_eq_zero p hp, zero_add, one_zsmul]
  right_inv x := by
    show n • (n • x) = x
    rw [← mul_zsmul]
    obtain ⟨t, ht⟩ := hn
    have hnn : n * n = 16 * (p : ℤ) * t + 1 := by linarith [ht]
    rw [hnn, add_zsmul, mul_zsmul, zsmul_16p_eq_zero p hp, zero_add, one_zsmul]
  map_add' x y := smul_add n x y

lemma mulAut_apply (p : ℕ) (hp : p ≠ 0) (n : ℤ) (hn) (x : (Lp p hp).A) :
    mulAut p hp n hn x = n • x := rfl

lemma multIdx_mulAut (p : ℕ) (hp : p ≠ 0) (n : ℤ) (hn : 16 * (p : ℤ) ∣ n ^ 2 - 1) :
    multIdx p hp (mulAut p hp n hn : (Lp p hp).A →+ (Lp p hp).A) = (n : ZMod (16 * p)) := by
  unfold multIdx
  have h : (mulAut p hp n hn : (Lp p hp).A →+ (Lp p hp).A) (gen p hp) = n • gen p hp := rfl
  rw [h, ← zmodToA_intCast p hp n]
  exact (zmodEquivA p hp).symm_apply_apply _

lemma cval_sq_dvd (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (32 * (p : ℤ)) ∣ (10 * (p : ℤ) - 1) ^ 2 - 1 := by
  have hp8 : (p : ℤ) % 8 = 5 := by have := h5; omega
  have hq : (p : ℤ) = 8 * ((p : ℤ) / 8) + 5 := by
    have := Int.emod_add_mul_ediv (p : ℤ) 8
    rw [hp8] at this; linarith
  refine ⟨5 * (5 * ((p : ℤ) / 8) + 3), ?_⟩
  have hq' : 5 * (p : ℤ) - 1 = 8 * (5 * ((p : ℤ) / 8) + 3) := by linarith [hq]
  have h1 : (10 * (p : ℤ) - 1) ^ 2 - 1 = 20 * (p : ℤ) * (5 * (p : ℤ) - 1) := by ring
  rw [h1, hq']
  ring

lemma cval_dvd_16 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (16 * (p : ℤ)) ∣ (10 * (p : ℤ) - 1) ^ 2 - 1 :=
  dvd_trans ⟨2, by ring⟩ (cval_sq_dvd p hp h5)

lemma cval_neg_dvd_16 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (16 * (p : ℤ)) ∣ (-(10 * (p : ℤ) - 1)) ^ 2 - 1 := by
  have h : (-(10 * (p : ℤ) - 1)) ^ 2 - 1 = (10 * (p : ℤ) - 1) ^ 2 - 1 := by ring
  rw [h]; exact cval_dvd_16 p hp h5

lemma val_sq_congr (p : ℕ) (hp : p ≠ 0) (n : ℤ) (hn : 32 * (p : ℤ) ∣ n ^ 2 - 1) :
    (32 * (p : ℤ)) ∣ (((n : ZMod (16 * p)).val : ℤ)) ^ 2 - 1 := by
  haveI : NeZero (16 * p) := ⟨by omega⟩
  have h1 : ((((n : ZMod (16 * p)).val : ℤ)) : ZMod (16 * p)) = (n : ZMod (16 * p)) := by
    push_cast
    exact ZMod.natCast_zmod_val _
  have hd : (16 * (p : ℤ)) ∣ (((n : ZMod (16 * p)).val : ℤ)) - n := by
    have hh : (((((n : ZMod (16 * p)).val : ℤ)) - n : ℤ) : ZMod (16 * p)) = 0 := by
      rw [Int.cast_sub, h1, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  obtain ⟨t, ht⟩ := hd
  obtain ⟨s, hs⟩ := hn
  have hval : ((n : ZMod (16 * p)).val : ℤ) = n + 16 * (p : ℤ) * t := by linarith [ht]
  refine ⟨s + t * n + 8 * (p : ℤ) * t ^ 2, ?_⟩
  rw [hval]
  have hexp : (n + 16 * (p : ℤ) * t) ^ 2 - 1
      = (n ^ 2 - 1) + 32 * (p : ℤ) * t * n + 256 * (p : ℤ) ^ 2 * t ^ 2 := by ring
  rw [hexp, hs]
  ring

/-- `k • gen = l • gen` iff `k ≡ l mod 16p`. -/
lemma zsmul_gen_eq_iff (p : ℕ) (hp : p ≠ 0) (k l : ℤ) :
    k • gen p hp = l • gen p hp ↔ (k : ZMod (16 * p)) = (l : ZMod (16 * p)) := by
  constructor
  · intro h
    apply zmodToA_injective p hp
    rw [zmodToA_intCast p hp k, zmodToA_intCast p hp l, h]
  · intro h
    have h2 := congrArg (zmodToA p hp) h
    rwa [zmodToA_intCast p hp k, zmodToA_intCast p hp l] at h2

lemma zmod_ne_of_not_dvd (p : ℕ) (hp : p ≠ 0) {k l : ℤ}
    (h : ¬ (16 * (p : ℤ)) ∣ k - l) :
    (k : ZMod (16 * p)) ≠ (l : ZMod (16 * p)) := by
  intro hkl
  apply h
  have h2 : k ≡ l [ZMOD (16 * (p : ℤ))] := (ZMod.intCast_eq_intCast_iff k l (16 * p)).mp hkl
  have h3 := Int.modEq_iff_dvd.mp h2
  have h4 : (16 * (p : ℤ)) ∣ k - l := by
    have := dvd_neg.mpr h3
    simpa using this
  exact h4

lemma not_dvd_of_pos_lt (p : ℕ) (hp : 5 ≤ p) {d : ℤ} (h0 : 0 < d) (hlt : d < 16 * (p : ℤ)) :
    ¬ (16 * (p : ℤ)) ∣ d := by
  intro hd
  obtain ⟨t, ht⟩ := hd
  have hp0 : (0:ℤ) < 16 * (p : ℤ) := by omega
  rcases lt_trichotomy t 0 with hneg | hz | hpos
  · have : 16 * (p : ℤ) * t ≤ -(16 * (p : ℤ)) := by nlinarith
    omega
  · rw [hz, mul_zero] at ht; omega
  · have : 16 * (p : ℤ) * t ≥ 16 * (p : ℤ) := by nlinarith
    omega

lemma gen_ne_zero_of_not_dvd (p : ℕ) (hp : p ≠ 0) {k l : ℤ}
    (h : ¬ (16 * (p : ℤ)) ∣ k - l) : k • gen p hp ≠ l • gen p hp := by
  intro hkl
  exact h (by
    have := (zsmul_gen_eq_iff p hp k l).mp hkl
    have h2 : k ≡ l [ZMOD (16 * (p : ℤ))] := (ZMod.intCast_eq_intCast_iff k l (16 * p)).mp this
    have h3 := Int.modEq_iff_dvd.mp h2
    have h4 : (16 * (p : ℤ)) ∣ k - l := by
      have := dvd_neg.mpr h3
      simpa using this
    exact h4)

/-- The identity element of `Q_p`. -/
noncomputable def qm0 (p : ℕ) (hp : p ≠ 0) : PaperB.QAut (Lp p hp).discForm := 0

/-- `-1 ∈ Q_p`. -/
noncomputable def qm1 (p : ℕ) (hp : p ≠ 0) : PaperB.QAut (Lp p hp).discForm :=
  ⟨PaperB.negAut (Lp p hp).A, PaperB.neg_mem_QAut (isQuadQZ_discForm _)⟩

/-- `c = 10p - 1 ∈ Q_p`. -/
noncomputable def qm2 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    PaperB.QAut (Lp p hp.ne_zero).discForm :=
  ⟨mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5),
   (mem_QAut_iff_dvd p hp.ne_zero _).mpr (by
      rw [multIdx_mulAut]
      exact val_sq_congr p hp.ne_zero _ (cval_sq_dvd p hp h5))⟩

/-- Every element of `Q_p` is `1`, `-1`, `c` or `-c`. -/
lemma QAut_eq_four (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) (f : AddAut (Lp p hp.ne_zero).A)
    (hf : f ∈ PaperB.QAut (Lp p hp.ne_zero).discForm) :
    f = 0 ∨ f = PaperB.negAut (Lp p hp.ne_zero).A ∨
      f = mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5) ∨
      f = mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5) := by
  have hdvd := (mem_QAut_iff_dvd p hp.ne_zero f).mp hf
  set u : ℤ := ((multIdx p hp.ne_zero (f : (Lp p hp.ne_zero).A →+ (Lp p hp.ne_zero).A)).val : ℤ)
    with hu
  have h0 : 0 ≤ u := by positivity
  have hlt : u < 16 * (p : ℤ) := by
    haveI : NeZero (16 * p) := ⟨by omega⟩
    have h2 : (multIdx p hp.ne_zero (f : (Lp p hp.ne_zero).A →+ (Lp p hp.ne_zero).A)).val
        < 16 * p := ZMod.val_lt _
    omega
  have hdvd' : (32 * (p : ℤ)) ∣ u ^ 2 - 1 := hdvd
  have hv := four_values p hp h5 u h0 hlt hdvd'
  have hfapply : ∀ x : (Lp p hp.ne_zero).A, f x = u • x := fun x =>
    aut_apply_eq_smul p hp.ne_zero f x
  rcases hv with h | h | h | h
  · left
    apply AddEquiv.ext; intro x
    rw [hfapply, h]; simp
  · right; left
    apply AddEquiv.ext; intro x
    rw [hfapply, h]
    show (16 * (p : ℤ) - 1) • x = PaperB.negAut (Lp p hp.ne_zero).A x
    rw [sub_zsmul, zsmul_16p_eq_zero p hp.ne_zero, one_zsmul]
    simp [PaperB.negAut]
  · right; right; left
    apply AddEquiv.ext; intro x
    rw [hfapply, h]
    rfl
  · right; right; right
    apply AddEquiv.ext; intro x
    rw [hfapply, h]
    show (6 * (p : ℤ) + 1) • x = (-(10 * (p : ℤ) - 1)) • x
    have h2 : (6 * (p : ℤ) + 1) = (-(10 * (p : ℤ) - 1)) + 16 * (p : ℤ) := by ring
    rw [h2, add_zsmul, zsmul_16p_eq_zero p hp.ne_zero, add_zero]

/-- A group with four elements `0, m1, m2, m1 + m2` is `V₄`. -/
lemma nonempty_addEquiv_zmod2_prod {G : Type*} [AddCommGroup G] (m1 m2 : G)
    (h1 : m1 + m1 = 0) (h2 : m2 + m2 = 0)
    (h10 : m1 ≠ 0) (h20 : m2 ≠ 0) (h12 : m1 ≠ m2)
    (hsurj : ∀ g : G, g = 0 ∨ g = m1 ∨ g = m2 ∨ g = m1 + m2) :
    Nonempty (G ≃+ (ZMod 2 × ZMod 2)) := by
  have lift2 : ∀ m : G, m + m = 0 → ∃ f : ZMod 2 →+ G, f 1 = m := by
    intro m hm
    have hf2 : (((2 : ℕ) : ℤ)) • m = 0 := by
      norm_num [two_zsmul, hm]
    let g : ℤ →+ G :=
      { toFun := fun n : ℤ => n • m
        map_zero' := zero_zsmul m
        map_add' := fun a b => add_zsmul m a b }
    refine ⟨ZMod.lift 2 ⟨g, ?_⟩, ?_⟩
    · show g ((2 : ℕ) : ℤ) = 0
      exact hf2
    · have h1 : ((1 : ℤ) : ZMod 2) = (1 : ZMod 2) := by norm_num
      rw [← h1, ZMod.lift_coe]
      show g 1 = m
      exact one_zsmul m
  obtain ⟨f1, hf1⟩ := lift2 m1 h1
  obtain ⟨f2, hf2⟩ := lift2 m2 h2
  let Φ : ZMod 2 × ZMod 2 →+ G :=
    (f1.comp (AddMonoidHom.fst (ZMod 2) (ZMod 2)))
      + (f2.comp (AddMonoidHom.snd (ZMod 2) (ZMod 2)))
  have hΦ : ∀ a b : ZMod 2, Φ (a, b) = f1 a + f2 b := by
    intro a b; simp [Φ]
  have hsurjΦ : Function.Surjective Φ := by
    intro g
    rcases hsurj g with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by simp [hΦ]⟩
    · exact ⟨(1, 0), by simp [hΦ, hf1]⟩
    · exact ⟨(0, 1), by simp [hΦ, hf2]⟩
    · exact ⟨(1, 1), by simp [hΦ, hf1, hf2]⟩
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => PaperB.zmod2_eq_zero_or_one a
  have hinjΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, b⟩ := x
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
    · rfl
    · exfalso
      have h := hΦ 0 1
      simp only [zero_add, hf2] at h
      rw [h] at hx
      exact h20 (by simpa using hx)
    · exfalso
      have h := hΦ 1 0
      simp only [add_zero, hf1] at h
      rw [h] at hx
      exact h10 (by simpa using hx)
    · exfalso
      have h := hΦ 1 1
      simp only [hf1, hf2] at h
      rw [h] at hx
      apply h12
      have h3 : m1 = -m2 := eq_neg_of_add_eq_zero_left hx
      have h4 : m2 = -m2 := eq_neg_of_add_eq_zero_left h2
      exact h3.trans h4.symm
  exact ⟨(AddEquiv.ofBijective Φ ⟨hinjΦ, hsurjΦ⟩).symm⟩

/-- Theorem thm:lp, clause (2): `Q_p = {u mod 16p : u² ≡ 1 mod 32p}` has four elements and
is isomorphic to `V₄`. -/
theorem thm_lp_clause2 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (∀ f : AddAut (Lp p hp.ne_zero).A,
        f ∈ PaperB.QAut (Lp p hp.ne_zero).discForm ↔
          (32 * (p : ℤ)) ∣
            ((multIdx p hp.ne_zero
              (f : (Lp p hp.ne_zero).A →+ (Lp p hp.ne_zero).A)).val : ℤ) ^ 2 - 1) ∧
    (∀ f : AddAut (Lp p hp.ne_zero).A, f ∈ PaperB.QAut (Lp p hp.ne_zero).discForm →
        f = 0 ∨ f = PaperB.negAut (Lp p hp.ne_zero).A ∨
          f = mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5) ∨
          f = mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5)) ∧
    Nat.card (PaperB.QAut (Lp p hp.ne_zero).discForm) = 4 ∧
    Nonempty (PaperB.QAut (Lp p hp.ne_zero).discForm ≃+ (ZMod 2 × ZMod 2)) := by
  have hp5 : 5 ≤ p := by
    have h1 : 2 ≤ p := hp.two_le
    have h2 : p % 8 = 5 := h5
    omega
  have h1 : qm1 p hp.ne_zero + qm1 p hp.ne_zero = 0 := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    simp [qm1, PaperB.negAut]
  have h2 : qm2 p hp h5 + qm2 p hp h5 = 0 := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    show mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5)
        (mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5) x) = x
    rw [mulAut_apply, mulAut_apply, ← mul_zsmul]
    obtain ⟨t, ht⟩ := cval_dvd_16 p hp h5
    have hcc : (10 * (p : ℤ) - 1) * (10 * (p : ℤ) - 1) = 16 * (p : ℤ) * t + 1 := by
      linarith [ht]
    rw [hcc, add_zsmul, mul_zsmul, zsmul_16p_eq_zero p hp.ne_zero, zero_add, one_zsmul]
  have h10 : qm1 p hp.ne_zero ≠ 0 := by
    intro h
    have hx : (-1 : ℤ) • gen p hp.ne_zero = (1 : ℤ) • gen p hp.ne_zero := by
      have hh := congrArg (fun f : PaperB.QAut (Lp p hp.ne_zero).discForm =>
        (f : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)) h
      have hleft : (qm1 p hp.ne_zero : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)
          = (-1 : ℤ) • gen p hp.ne_zero := by
        show PaperB.negAut (Lp p hp.ne_zero).A (gen p hp.ne_zero) = _
        simp [PaperB.negAut]
      have hright : ((0 : PaperB.QAut (Lp p hp.ne_zero).discForm) :
          AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero) = (1 : ℤ) • gen p hp.ne_zero := by
        simp
      rw [hleft, hright] at hh
      exact hh
    refine gen_ne_zero_of_not_dvd p hp.ne_zero (k := -1) (l := 1) ?_ hx
    have := not_dvd_of_pos_lt p hp5 (d := 2) (by norm_num) (by omega)
    have heq : -1 - 1 = -(2 : ℤ) := by ring
    rw [heq]
    simpa using this
  have h20 : qm2 p hp h5 ≠ 0 := by
    intro h
    have hx : (10 * (p : ℤ) - 1) • gen p hp.ne_zero = (1 : ℤ) • gen p hp.ne_zero := by
      have hh := congrArg (fun f : PaperB.QAut (Lp p hp.ne_zero).discForm =>
        (f : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)) h
      have hleft : (qm2 p hp h5 : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)
          = (10 * (p : ℤ) - 1) • gen p hp.ne_zero := rfl
      have hright : ((0 : PaperB.QAut (Lp p hp.ne_zero).discForm) :
          AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero) = (1 : ℤ) • gen p hp.ne_zero := by
        simp
      rw [hleft, hright] at hh
      exact hh
    refine gen_ne_zero_of_not_dvd p hp.ne_zero (k := 10 * (p : ℤ) - 1) (l := 1) ?_ hx
    have hpos : 0 < 10 * (p : ℤ) - 2 := by omega
    have hlt : 10 * (p : ℤ) - 2 < 16 * (p : ℤ) := by omega
    have hd := not_dvd_of_pos_lt p hp5 hpos hlt
    have heq : 10 * (p : ℤ) - 1 - 1 = 10 * (p : ℤ) - 2 := by ring
    rw [heq]; exact hd
  have h12 : qm1 p hp.ne_zero ≠ qm2 p hp h5 := by
    intro h
    have hx : (-1 : ℤ) • gen p hp.ne_zero = (10 * (p : ℤ) - 1) • gen p hp.ne_zero := by
      have hh := congrArg (fun f : PaperB.QAut (Lp p hp.ne_zero).discForm =>
        (f : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)) h
      have hleft : (qm1 p hp.ne_zero : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)
          = (-1 : ℤ) • gen p hp.ne_zero := by
        show PaperB.negAut (Lp p hp.ne_zero).A (gen p hp.ne_zero) = _
        simp [PaperB.negAut]
      have hright : (qm2 p hp h5 : AddAut (Lp p hp.ne_zero).A) (gen p hp.ne_zero)
          = (10 * (p : ℤ) - 1) • gen p hp.ne_zero := rfl
      rw [hleft, hright] at hh
      exact hh
    refine gen_ne_zero_of_not_dvd p hp.ne_zero (k := -1) (l := 10 * (p : ℤ) - 1) ?_ hx
    have hpos : 0 < 10 * (p : ℤ) := by omega
    have hlt : 10 * (p : ℤ) < 16 * (p : ℤ) := by omega
    have hd := not_dvd_of_pos_lt p hp5 hpos hlt
    have heq : -1 - (10 * (p : ℤ) - 1) = -(10 * (p : ℤ)) := by ring
    rw [heq]
    simpa using hd
  have hmc_mem : mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5) ∈
      PaperB.QAut (Lp p hp.ne_zero).discForm := by
    rw [mem_QAut_iff_dvd, multIdx_mulAut]
    have hneg : (-(10 * (p : ℤ) - 1)) ^ 2 - 1 = (10 * (p : ℤ) - 1) ^ 2 - 1 := by ring
    exact val_sq_congr p hp.ne_zero _ (by rw [hneg]; exact cval_sq_dvd p hp h5)
  have hsum : qm1 p hp.ne_zero + qm2 p hp h5 =
      ⟨mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5), hmc_mem⟩ := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    show PaperB.negAut (Lp p hp.ne_zero).A
        (mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5) x)
      = mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5) x
    rw [mulAut_apply, mulAut_apply]
    show -((10 * (p : ℤ) - 1) • x) = (-(10 * (p : ℤ) - 1)) • x
    rw [neg_zsmul]
  have hsurj : ∀ g : PaperB.QAut (Lp p hp.ne_zero).discForm,
      g = 0 ∨ g = qm1 p hp.ne_zero ∨ g = qm2 p hp h5 ∨
        g = qm1 p hp.ne_zero + qm2 p hp h5 := by
    intro g
    have hg := QAut_eq_four p hp h5 (g : AddAut (Lp p hp.ne_zero).A) g.2
    rcases hg with hg | hg | hg | hg
    · left; exact Subtype.ext hg
    · right; left
      apply Subtype.ext
      exact hg
    · right; right; left
      apply Subtype.ext
      exact hg
    · right; right; right
      rw [hsum]
      apply Subtype.ext
      exact hg
  have h21 : qm1 p hp.ne_zero + qm2 p hp h5 = qm2 p hp h5 + qm1 p hp.ne_zero := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    show PaperB.negAut (Lp p hp.ne_zero).A
        (mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5) x)
      = mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5)
          (PaperB.negAut (Lp p hp.ne_zero).A x)
    rw [mulAut_apply, mulAut_apply]
    show -((10 * (p : ℤ) - 1) • x) = (10 * (p : ℤ) - 1) • (-x)
    exact (smul_neg (10 * (p : ℤ) - 1) x).symm
  have hcomm : ∀ a b : PaperB.QAut (Lp p hp.ne_zero).discForm, a + b = b + a := by
    intro a b
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    show (a : AddAut (Lp p hp.ne_zero).A) ((b : AddAut (Lp p hp.ne_zero).A) x)
      = (b : AddAut (Lp p hp.ne_zero).A) ((a : AddAut (Lp p hp.ne_zero).A) x)
    simp only [aut_apply_eq_smul p hp.ne_zero]
    rw [← mul_zsmul, ← mul_zsmul, mul_comm]
  letI : AddCommGroup (PaperB.QAut (Lp p hp.ne_zero).discForm) :=
    { (inferInstance : AddGroup (PaperB.QAut (Lp p hp.ne_zero).discForm)) with
      add_comm := hcomm }
  have hv4 := nonempty_addEquiv_zmod2_prod (qm1 p hp.ne_zero) (qm2 p hp h5) h1 h2 h10 h20 h12 hsurj
  refine ⟨mem_QAut_iff_dvd p hp.ne_zero, QAut_eq_four p hp h5, ?_, hv4⟩
  obtain ⟨e⟩ := hv4
  rw [Nat.card_congr e.toEquiv]
  simp [Nat.card_prod, ZMod.card]


/-! ### Clause (3): `π_p : O(L_p) → Q_p` is surjective -/

/-- The matrix `M_p` of Theorem thm:lp (3): `M_p = M(p, s)` with `s = (5p-1)/8`. -/
def Mmat (P s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![P, -8, 16 * P; -8 * s ^ 2, 40 * s + 5, -80 * P * s; s, -5, 16 * s + 1]

/-- Existence of `s` with `5p = 8s + 1` when `p ≡ 5 (mod 8)`. -/
lemma exists_s (p : ℕ) (h5 : p % 8 = 5) : ∃ s : ℤ, 5 * (p : ℤ) = 8 * s + 1 := by
  refine ⟨5 * ((p : ℤ) / 8) + 3, ?_⟩
  have hp8 : (p : ℤ) % 8 = 5 := by omega
  have hq : (p : ℤ) = 8 * ((p : ℤ) / 8) + 5 := by
    have := Int.emod_add_mul_ediv (p : ℤ) 8
    rw [hp8] at this; linarith
  linarith [hq]

/-- `M_p` is an isometry of `G_p` when `5p = 8s + 1`. -/
lemma Mmat_mul (p : ℕ) (s : ℤ) (hps : 5 * (p : ℤ) = 8 * s + 1) :
    (Mmat (p : ℤ) s)ᵀ * Gp p * Mmat (p : ℤ) s = Gp p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Mmat, Gp, Matrix.of_apply,
    Fin.sum_univ_three, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.cons_val]
  all_goals
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hpQ : (p : ℚ) = (8 * (s : ℚ) + 1) / 5 := by
      have hpsQ : (5 : ℚ) * (p : ℚ) = 8 * (s : ℚ) + 1 := by exact_mod_cast hps
      linarith
    rw [hpQ]
    field_simp
    ring

/-- The reflection in `-x`: the image of `-1 ∈ Q_p` under `π_p`. -/
noncomputable def negI (p : ℕ) (hp : p ≠ 0) : (Lp p hp).OL :=
  ⟨PaperB.negAut (Lp p hp).LZ, by
    intro x y
    simp [PaperB.negAut, map_neg]⟩

lemma pi_negI (p : ℕ) (hp : p ≠ 0) :
    ((Lp p hp).pi (negI p hp) : AddAut (Lp p hp).A) = PaperB.negAut (Lp p hp).A := by
  apply AddEquiv.ext
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    show (Lp p hp).discAut (negI p hp) ((Lp p hp).mkA x) = -((Lp p hp).mkA x)
    rw [EvenLattice.discAut_mkA]
    congr 1
    apply Subtype.ext
    change (Lp p hp).autQ (negI p hp).1 x.1 = -x.1
    rw [EvenLattice.autQ_apply]
    have hmat : (Lp p hp).autMatrix (negI p hp).1 = -1 := by
      ext i j
      rw [Matrix.neg_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp [EvenLattice.autMatrix, negI, PaperB.negAut]
      · simp [EvenLattice.autMatrix, negI, PaperB.negAut, Pi.single_apply, h]
    rw [EvenLattice.autMatrixQ, hmat]
    have h2 : (-1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ)
        = -(1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      ext i j
      simp [Matrix.neg_apply, Matrix.one_apply]
    rw [h2, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma pi_negI_eq (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (Lp p hp.ne_zero).pi (negI p hp.ne_zero) = qm1 p hp.ne_zero := by
  apply Subtype.ext
  exact pi_negI p hp.ne_zero

/-- The vector `(1, -5s, 0) ∈ L_p`. -/
def v15 (s : ℤ) : Fin 3 → ℤ := ![1, -(5 * s), 0]

lemma v15_apply_zero (s : ℤ) : v15 s 0 = 1 := rfl
lemma v15_apply_one (s : ℤ) : v15 s 1 = -(5 * s) := rfl
lemma v15_apply_two (s : ℤ) : v15 s 2 = 0 := rfl

/-- The image of `M_p` under `π_p` is multiplication by `c = 10p - 1`. -/
theorem pi_Mmat (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    ∃ e : (Lp p hp.ne_zero).OL,
      (Lp p hp.ne_zero).pi e = qm2 p hp h5 := by
  obtain ⟨s, hs⟩ := exists_s p h5
  have hM := Mmat_mul p s hs
  obtain ⟨e, he⟩ := (Lp p hp.ne_zero).exists_OL_of_matrix (Mmat (p : ℤ) s) hM
  refine ⟨e, ?_⟩
  apply Subtype.ext
  have hc : 16 * s + 1 = 10 * (p : ℤ) - 1 := by linarith
  have hxmem := xgen_mem p hp.ne_zero
  have haut : (Lp p hp.ne_zero).autQ e.1 (xgen p) ∈ (Lp p hp.ne_zero).dualLattice :=
    ((Lp p hp.ne_zero).dualMap e.1 e.2 ⟨xgen p, hxmem⟩).2
  -- the action of `e` on the generator is multiplication by `c`
  have hgen : (Lp p hp.ne_zero).discAut e (gen p hp.ne_zero)
      = (10 * (p : ℤ) - 1) • gen p hp.ne_zero := by
    have hstep : (Lp p hp.ne_zero).discAut e (gen p hp.ne_zero)
        = (Lp p hp.ne_zero).classOf ((Lp p hp.ne_zero).autQ e.1 (xgen p)) haut := by
      rw [gen]
      exact EvenLattice.discAut_mkA (L := Lp p hp.ne_zero) e ⟨xgen p, hxmem⟩
    rw [hstep]
    have hmem2 : (10 * (p : ℤ) - 1) • xgen p ∈ (Lp p hp.ne_zero).dualLattice :=
      zsmul_xgen_mem p hp.ne_zero _
    have hvec : (Lp p hp.ne_zero).autQ e.1 (xgen p)
        = (10 * (p : ℤ) - 1) • xgen p + (Lp p hp.ne_zero).ofInt (v15 s) := by
      funext i
      rw [EvenLattice.autQ_apply, EvenLattice.autMatrixQ, he]
      rcases fin3_cases i with rfl | rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mmat, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val, xgen_apply_zero, xgen_apply_one, xgen_apply_two, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply, Matrix.map_apply, Int.coe_castRingHom,
          v15_apply_zero, Int.cast_one, Int.cast_zero, if_true]
        push_cast
        have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mmat, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val, xgen_apply_zero, xgen_apply_one, xgen_apply_two, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply, Matrix.map_apply, Int.coe_castRingHom,
          v15_apply_one, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_mul,
          Int.cast_ofNat, if_true]
        push_cast
        have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mmat, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val, xgen_apply_zero, xgen_apply_one, xgen_apply_two, Pi.add_apply,
          Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.intCast_apply,
          smul_eq_mul, zsmul_eq_mul, EvenLattice.ofInt_apply,
          Matrix.map_apply, Int.coe_castRingHom, v15_apply_two, Int.cast_one, Int.cast_zero, Int.cast_neg,
          Int.cast_mul, Int.cast_ofNat, if_true]
        push_cast
        have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hcQ : (16 * (s : ℚ) + 1) = 10 * (p : ℚ) - 1 := by exact_mod_cast hc
        rw [hcQ]
        field_simp
        ring
    have hcl : (Lp p hp.ne_zero).classOf ((Lp p hp.ne_zero).autQ e.1 (xgen p)) haut
        = (Lp p hp.ne_zero).classOf ((10 * (p : ℤ) - 1) • xgen p) hmem2 := by
      rw [EvenLattice.classOf_eq_iff]
      rw [hvec]
      have : (10 * (p : ℤ) - 1) • xgen p + (Lp p hp.ne_zero).ofInt (v15 s)
          - (10 * (p : ℤ) - 1) • xgen p = (Lp p hp.ne_zero).ofInt (v15 s) := by abel
      rw [this]
      exact ⟨v15 s, rfl⟩
    rw [hcl, gen]
    exact (classOf_zsmul (Lp p hp.ne_zero) (xgen p) (xgen_mem p hp.ne_zero) _).symm
  -- conclude the equality of automorphisms from the action on the generator
  have h1 : (Lp p hp.ne_zero).discAut e = mulAut p hp.ne_zero (10 * (p : ℤ) - 1)
      (cval_dvd_16 p hp h5) := by
    apply AddEquiv.ext
    intro x
    obtain ⟨k, hk⟩ := zmodToA_surjective p hp.ne_zero x
    rw [← hk, zmodToA_val, map_zsmul, hgen, mulAut_apply, ← mul_zsmul, ← mul_zsmul, mul_comm]
  exact h1

/-- Theorem thm:lp, clause (3): `π_p : O(L_p) → Q_p` is surjective. -/
theorem thm_lp_clause3 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (Lp p hp.ne_zero).PiSurjective := by
  obtain ⟨eM, heM⟩ := pi_Mmat p hp h5
  have hmc_mem : mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5) ∈
      PaperB.QAut (Lp p hp.ne_zero).discForm := by
    rw [mem_QAut_iff_dvd, multIdx_mulAut]
    have hneg : (-(10 * (p : ℤ) - 1)) ^ 2 - 1 = (10 * (p : ℤ) - 1) ^ 2 - 1 := by ring
    exact val_sq_congr p hp.ne_zero _ (by rw [hneg]; exact cval_sq_dvd p hp h5)
  have hsum : qm1 p hp.ne_zero + qm2 p hp h5 =
      ⟨mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5), hmc_mem⟩ := by
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    show PaperB.negAut (Lp p hp.ne_zero).A
        (mulAut p hp.ne_zero (10 * (p : ℤ) - 1) (cval_dvd_16 p hp h5) x)
      = mulAut p hp.ne_zero (-(10 * (p : ℤ) - 1)) (cval_neg_dvd_16 p hp h5) x
    rw [mulAut_apply, mulAut_apply]
    show -((10 * (p : ℤ) - 1) • x) = (-(10 * (p : ℤ) - 1)) • x
    rw [neg_zsmul]
  have hfour : ∀ g : PaperB.QAut (Lp p hp.ne_zero).discForm,
      g = 0 ∨ g = qm1 p hp.ne_zero ∨ g = qm2 p hp h5 ∨
        g = qm1 p hp.ne_zero + qm2 p hp h5 := by
    intro g
    have hg := QAut_eq_four p hp h5 (g : AddAut (Lp p hp.ne_zero).A) g.2
    rcases hg with hg | hg | hg | hg
    · left; exact Subtype.ext hg
    · right; left; exact Subtype.ext hg
    · right; right; left; exact Subtype.ext hg
    · right; right; right
      rw [hsum]
      exact Subtype.ext hg
  intro q
  rcases hfour q with rfl | rfl | rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨negI p hp.ne_zero, pi_negI_eq p hp h5⟩
  · exact ⟨eM, heM⟩
  · exact ⟨negI p hp.ne_zero + eM, by rw [map_add, pi_negI_eq p hp h5, heM]⟩


lemma dvd_mul_of_dvd_mod32 (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) {n : ℤ}
    (h32 : (32 : ℤ) ∣ n) (hp' : (p : ℤ) ∣ n) : (32 * (p : ℤ)) ∣ n := by
  obtain ⟨t, rfl⟩ := h32
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hne : ((32 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ 32 := (ZMod.intCast_zmod_eq_zero_iff_dvd 32 p).mp (by simpa using h)
    have hd' : p ∣ 32 := by exact_mod_cast hd
    have h2 : p ∣ 2 := by
      have h24 : (32 : ℕ) = 2 ^ 5 := by norm_num
      rw [h24] at hd'
      exact hp.dvd_of_dvd_pow hd'
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have ht : ((t : ZMod p)) = 0 := by
    have h0 : ((32 * t : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp'
    simp only [Int.cast_mul, Int.cast_ofNat] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hpd : (p : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp ht
  obtain ⟨s, rfl⟩ := hpd
  exact ⟨s, by ring⟩

/-- Congruence form of the solutions of `u² ≡ 1 (mod 32p)` in `ZMod (16p)`. -/
theorem sq_eq_one_mod_32p_iff (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) (u : ZMod (16 * p)) :
    ((32 * (p : ℤ)) ∣ (u.val : ℤ) ^ 2 - 1) ↔
      (((u.val : ℤ) % 16 = 1 ∨ (u.val : ℤ) % 16 = 15) ∧
        ((u.val : ℤ) % (p : ℤ) = 1 ∨ (u.val : ℤ) % (p : ℤ) = (p : ℤ) - 1)) := by
  have hp5 : 5 ≤ p := by
    have h1 : 2 ≤ p := hp.two_le
    have h2 : p % 8 = 5 := h5
    omega
  have hp0 : (0:ℤ) < (p:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have hp8 : (p : ℤ) % 8 = 5 := by
    have h2 : p % 8 = 5 := h5
    omega
  have hq : (p : ℤ) = 8 * ((p : ℤ) / 8) + 5 := by
    have := Int.emod_add_mul_ediv (p : ℤ) 8
    rw [hp8] at this; linarith
  have hval_lt : u.val < 16 * p := by
    haveI : NeZero (16 * p) := ⟨by omega⟩
    exact ZMod.val_lt u
  constructor
  · intro h
    have h0 : (0:ℤ) ≤ (u.val : ℤ) := by positivity
    have hlt : (u.val : ℤ) < 16 * (p : ℤ) := by exact_mod_cast hval_lt
    have hv := four_values p hp h5 (u.val : ℤ) h0 hlt h
    rcases hv with h1 | h1 | h1 | h1
    · refine ⟨Or.inl ?_, ?_⟩
      · rw [h1]; norm_num
      · rw [h1]
        exact Or.inl (Int.emod_eq_of_lt (a := (1:ℤ)) (b := (p:ℤ)) (by norm_num) (by omega))
    · refine ⟨Or.inr ?_, ?_⟩
      · rw [h1]
        exact emod_eq_of_eq_mul_add (n := 16) (by norm_num) (a := 16 * (p:ℤ) - 1)
          (m := (p:ℤ) - 1) (k := 15) (by ring) (by norm_num) (by norm_num)
      · rw [h1]
        have heq : 16 * (p : ℤ) - 1 = (p : ℤ) * 15 + ((p : ℤ) - 1) := by ring
        exact Or.inr (emod_eq_of_eq_mul_add hp0 (a := 16 * (p:ℤ) - 1) (m := 15)
          (k := (p:ℤ) - 1) heq (by omega) (by omega))
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · rw [h1]
        exact emod_eq_of_eq_mul_add (n := 16) (by norm_num) (a := 10 * (p:ℤ) - 1)
          (m := 5 * ((p:ℤ)/8) + 3) (k := 1) (by linarith [hq]) (by norm_num) (by norm_num)
      · rw [h1]
        have heq : 10 * (p : ℤ) - 1 = (p : ℤ) * 9 + ((p : ℤ) - 1) := by ring
        exact emod_eq_of_eq_mul_add hp0 (a := 10 * (p:ℤ) - 1) (m := 9)
          (k := (p:ℤ) - 1) heq (by omega) (by omega)
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · rw [h1]
        exact emod_eq_of_eq_mul_add (n := 16) (by norm_num) (a := 6 * (p:ℤ) + 1)
          (m := 3 * ((p:ℤ)/8) + 1) (k := 15) (by linarith [hq]) (by norm_num) (by norm_num)
      · rw [h1]
        have heq : 6 * (p : ℤ) + 1 = (p : ℤ) * 6 + 1 := by ring
        exact emod_eq_of_eq_mul_add hp0 (a := 6 * (p:ℤ) + 1) (m := 6) (k := 1)
          heq (by norm_num) (by omega)
  · rintro ⟨h16, hp'⟩
    have h32 : (32 : ℤ) ∣ (u.val : ℤ) ^ 2 - 1 := by
      have hq16 := Int.emod_add_mul_ediv (u.val : ℤ) 16
      rcases h16 with h | h
      · obtain ⟨q, hq'⟩ : ∃ q : ℤ, (u.val : ℤ) = 16 * q + 1 :=
          ⟨(u.val : ℤ) / 16, by linarith [hq16, h]⟩
        refine ⟨q + 8 * q ^ 2, ?_⟩
        rw [hq']; ring
      · obtain ⟨q, hq'⟩ : ∃ q : ℤ, (u.val : ℤ) = 16 * q + 15 :=
          ⟨(u.val : ℤ) / 16, by linarith [hq16, h]⟩
        refine ⟨(q + 1) * (8 * q + 7), ?_⟩
        rw [hq']; ring
    have hpd : (p : ℤ) ∣ (u.val : ℤ) ^ 2 - 1 := by
      have hqp := Int.emod_add_mul_ediv (u.val : ℤ) (p : ℤ)
      rcases hp' with h | h
      · obtain ⟨q, hq'⟩ : ∃ q : ℤ, (u.val : ℤ) = (p : ℤ) * q + 1 :=
          ⟨(u.val : ℤ) / (p : ℤ), by linarith [hqp, h]⟩
        refine ⟨q * ((u.val : ℤ) + 1), ?_⟩
        rw [hq']; ring
      · obtain ⟨q, hq'⟩ : ∃ q : ℤ, (u.val : ℤ) = (p : ℤ) * q + ((p : ℤ) - 1) :=
          ⟨(u.val : ℤ) / (p : ℤ), by linarith [hqp, h]⟩
        refine ⟨(q + 1) * ((u.val : ℤ) - 1), ?_⟩
        rw [hq']; ring
    exact dvd_mul_of_dvd_mod32 p hp h5 h32 hpd

/-- The worked example `p = 5` of Theorem thm:lp: `Q = {1, 31, 49, 79}` and the matrix
`M` of the paper. -/
theorem lp_example_p5 :
    Mmat 5 3 = !![5, -8, 80; -72, 125, -1200; 3, -5, 49] ∧
    Nat.Prime 5 ∧ 5 % 8 = 5 ∧
    (10 * (5 : ℤ) - 1) = 49 ∧ (16 * (5 : ℤ) - 1) = 79 ∧
    (16 * (5 : ℤ) - 49) = 31 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  decide


/-! ## Axiom audit -/

#print axioms PaperBThm56.thm_lp_clause1
#print axioms PaperBThm56.thm_lp_clause2
#print axioms PaperBThm56.thm_lp_clause3
#print axioms PaperBThm56.sq_eq_one_mod_32p_iff
#print axioms PaperBThm56.lp_example_p5
#print axioms PaperBThm56.pi_Mmat
#print axioms PaperBThm56.QAut_eq_four
#print axioms PaperBThm56.zmodEquivA


end PaperBThm56
