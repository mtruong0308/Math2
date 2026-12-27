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

namespace PaperBThm55Geom

/-! ## The real hyperbolic plane `H_2` and its orthogonal group -/

/-- The hyperbolic plane Gram matrix `!![0,1;1,0]`. -/
def H2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- `O(1,1;ℝ)` in the hyperbolic basis: invertible real matrices preserving `H2`. -/
def OH : Subgroup (GL (Fin 2) ℝ) where
  carrier := {M | (M : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (M : Matrix (Fin 2) (Fin 2) ℝ) = H2}
  one_mem' := by simp [H2]
  mul_mem' := by
    intro A B hA hB
    change (((A * B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * H2 *
      (((A * B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) = H2
    rw [Units.val_mul]
    rw [Matrix.transpose_mul]
    calc ((B : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * H2 *
          ((A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ))
        = (B : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            ((A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (A : Matrix (Fin 2) (Fin 2) ℝ)) *
            (B : Matrix (Fin 2) (Fin 2) ℝ) := by simp only [Matrix.mul_assoc]
      _ = (B : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (B : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hA]
      _ = H2 := hB
  inv_mem' := by
    intro A hA
    change (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * H2 *
      (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) = H2
    have hAA : (A : Matrix (Fin 2) (Fin 2) ℝ) * ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simpa using congrArg (fun u : GL (Fin 2) ℝ => (u : Matrix (Fin 2) (Fin 2) ℝ)) (A.mul_inv)
    have hA'A : ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simpa using congrArg (fun u : GL (Fin 2) ℝ => (u : Matrix (Fin 2) (Fin 2) ℝ)) (A.inv_mul)
    have hA'At : ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hAA, Matrix.transpose_one]
    calc ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 *
          (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
        = ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            ((A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (A : Matrix (Fin 2) (Fin 2) ℝ)) *
            (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hA]
      _ = H2 := by
            calc ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
                  ((A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (A : Matrix (Fin 2) (Fin 2) ℝ)) *
                  (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
                = ((((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
                    (A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) * H2) *
                    ((A : Matrix (Fin 2) (Fin 2) ℝ) *
                      (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))) := by
                    simp only [Matrix.mul_assoc]
              _ = H2 := by rw [hA'At, hAA]; simp

/-- The matrix underlying an element of `OH`. -/
def matOf (M : OH) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)

@[simp] lemma matOf_mul (A B : OH) : matOf (A * B) = matOf A * matOf B := rfl
@[simp] lemma matOf_one : matOf (1 : OH) = 1 := rfl

/-- Entrywise relations describing `O(1,1;ℝ)` in the hyperbolic basis. -/
lemma OH_eq_entries (M : OH) :
    2 * (matOf M 0 0 * matOf M 1 0) = 0 ∧
    2 * (matOf M 0 1 * matOf M 1 1) = 0 ∧
    matOf M 0 0 * matOf M 1 1 + matOf M 0 1 * matOf M 1 0 = 1 := by
  have hM : (matOf M)ᵀ * H2 * matOf M = H2 := M.2
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) hM
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) hM
  have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) hM
  have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 1) hM
  simp [Matrix.mul_apply, Fin.sum_univ_two, H2, Matrix.transpose_apply, matOf] at h00 h01 h10 h11
  unfold matOf
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Every element of `O(1,1;ℝ)` is diagonal or anti-diagonal. -/
lemma OH_classify (M : OH) :
    (∃ a : ℝ, a ≠ 0 ∧ matOf M = !![a, 0; 0, a⁻¹]) ∨
    (∃ a : ℝ, a ≠ 0 ∧ matOf M = !![0, a; a⁻¹, 0]) := by
  have ⟨hac0, hbd0, hadbc⟩ := OH_eq_entries M
  have hac : matOf M 0 0 * matOf M 1 0 = 0 := by nlinarith
  have hbd : matOf M 0 1 * matOf M 1 1 = 0 := by nlinarith
  by_cases ha : matOf M 0 0 = 0
  · have hbc : matOf M 0 1 * matOf M 1 0 = 1 := by
      rw [ha] at hadbc
      simpa using hadbc
    have hb : matOf M 0 1 ≠ 0 := by
      intro h; rw [h] at hbc; simp at hbc
    have hd : matOf M 1 1 = 0 := by
      rcases mul_eq_zero.mp hbd with h | h
      · exact absurd h hb
      · exact h
    have hc : matOf M 1 0 = (matOf M 0 1)⁻¹ := by
      field_simp [hb]
      nlinarith
    refine Or.inr ⟨matOf M 0 1, hb, ?_⟩
    rw [Matrix.eta_fin_two (matOf M)]
    simp [ha, hd, hc]
  · have hc : matOf M 1 0 = 0 := by
      rcases mul_eq_zero.mp hac with h | h
      · exact absurd h ha
      · exact h
    have had : matOf M 0 0 * matOf M 1 1 = 1 := by
      rw [hc] at hadbc
      simpa using hadbc
    have hd : matOf M 1 1 ≠ 0 := by
      intro h; rw [h] at had; simp at had
    have hb : matOf M 0 1 = 0 := by
      rcases mul_eq_zero.mp hbd with h | h
      · exact h
      · exact absurd h hd
    have hd_eq : matOf M 1 1 = (matOf M 0 0)⁻¹ := by
      field_simp [ha]
      nlinarith
    refine Or.inl ⟨matOf M 0 0, ha, ?_⟩
    rw [Matrix.eta_fin_two (matOf M)]
    simp [ha, hc, hb, hd_eq]

/-! ## The diagonal subgroup of `O(1,1;ℝ)` -/

noncomputable def diagGL (u : ℝˣ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : ℝ), 0; 0, ((u : ℝ)⁻¹)] (by
    rw [Matrix.det_fin_two]
    simp)

@[simp] lemma coe_diagGL (u : ℝˣ) :
    (diagGL u : Matrix (Fin 2) (Fin 2) ℝ) = !![(u : ℝ), 0; 0, ((u : ℝ)⁻¹)] := by
  simp [diagGL]

lemma diagGL_mem_OH (u : ℝˣ) : diagGL u ∈ OH := by
  change (diagGL u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (diagGL u : Matrix (Fin 2) (Fin 2) ℝ) = H2
  rw [coe_diagGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagGL_one : diagGL (1 : ℝˣ) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGL]

lemma diagGL_mul (u v : ℝˣ) : diagGL (u * v) = diagGL u * diagGL v := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  ring

noncomputable def diagHom : ℝˣ →* OH where
  toFun u := ⟨diagGL u, diagGL_mem_OH u⟩
  map_one' := by
    apply Subtype.ext
    exact diagGL_one
  map_mul' u v := by
    apply Subtype.ext
    exact diagGL_mul u v

@[simp] lemma matOf_diagHom (u : ℝˣ) :
    matOf (diagHom u) = !![(u : ℝ), 0; 0, ((u : ℝ)⁻¹)] := by
  simp [diagHom, matOf, diagGL]

lemma diagHom_injective : Function.Injective diagHom := by
  intro u v h
  have h' := congrArg matOf h
  simp [matOf_diagHom] at h'
  exact Units.ext h'

/-! ### The anti-diagonal coset -/

noncomputable def JGL : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero H2 (by
    rw [H2]; simp [Matrix.det_fin_two])

@[simp] lemma coe_JGL : (JGL : Matrix (Fin 2) (Fin 2) ℝ) = H2 := by
  simp [JGL]

lemma JGL_mem_OH : JGL ∈ OH := by
  change (JGL : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 * (JGL : Matrix (Fin 2) (Fin 2) ℝ) = H2
  rw [coe_JGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def J : OH := ⟨JGL, JGL_mem_OH⟩

@[simp] lemma matOf_J : matOf J = H2 := by
  simp [J, matOf, coe_JGL, H2]

lemma matOf_diagHom_mul_J (u : ℝˣ) :
    matOf (diagHom u * J) = !![0, (u : ℝ); ((u : ℝ)⁻¹), 0] := by
  rw [matOf_mul, matOf_J, matOf_diagHom]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Fin.sum_univ_two]

/-- `J * diag(u) * J = diag(u⁻¹)`. -/
lemma J_mul_diagHom_mul_J (u : ℝˣ) : J * diagHom u * J = diagHom u⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change matOf (J * diagHom u * J) = matOf (diagHom u⁻¹)
  rw [matOf_mul, matOf_mul, matOf_J, matOf_diagHom, matOf_diagHom]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_sq : J * J = 1 := by
  apply Subtype.ext
  apply Units.ext
  change matOf (J * J) = matOf 1
  rw [matOf_mul, matOf_J, matOf_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every element of `O(1,1;ℝ)` is diagonal or `diag(u) * J`. -/
lemma OH_eq_diag_or_diag_mul_J (M : OH) :
    (∃ u : ℝˣ, M = diagHom u) ∨ (∃ u : ℝˣ, M = diagHom u * J) := by
  rcases OH_classify M with ⟨a, ha, hM⟩ | ⟨a, ha, hM⟩
  · refine Or.inl ⟨Units.mk0 a ha, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change matOf M = matOf (diagHom (Units.mk0 a ha))
    rw [hM, matOf_diagHom]
    simp [Units.mk0]
  · refine Or.inr ⟨Units.mk0 a ha, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change matOf M = matOf (diagHom (Units.mk0 a ha) * J)
    rw [hM, matOf_diagHom_mul_J]
    simp [Units.mk0]

/-! ## Finite subgroups of `O(1,1;ℝ)` -/

/-- A finite subgroup of `ℝˣ` has at most `2` elements. -/
lemma finite_units_card_le_two (K : Subgroup ℝˣ) [Finite K] : Nat.card K ≤ 2 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hcardpos : 0 < Nat.card K := Nat.card_pos
  have hcardne : Nat.card K ≠ 0 := hcardpos.ne'
  have hpair : ∀ u : K, (u : ℝˣ) = 1 ∨ (u : ℝˣ) = -1 := by
    intro u
    have hu : (u : ℝˣ) ^ Nat.card K = 1 := by
      have h := congrArg (fun x : K => (x : ℝˣ)) (pow_card_eq_one' (G := K) (x := u))
      exact h
    have hreal : (((u : ℝˣ) : ℝ)) ^ Nat.card K = 1 := by
      have h := congrArg (fun y : ℝˣ => (y : ℝ)) hu
      simpa using h
    have h := (pow_eq_one_iff_of_ne_zero (a := ((u : ℝˣ) : ℝ)) hcardne).mp hreal
    rcases h with h | ⟨h, -⟩
    · left; exact Units.ext h
    · right; exact Units.ext h
  let f : K → Fin 2 := fun u => if (u : ℝˣ) = 1 then 0 else 1
  have hf : Function.Injective f := by
    intro u v huv
    rcases hpair u with hu | hu <;> rcases hpair v with hv | hv
    · exact Subtype.ext (by rw [hu, hv])
    · have hfu : f u = 0 := by
        dsimp [f]
        rw [if_pos hu]
      have hfv : f v = 1 := by
        dsimp [f]
        rw [if_neg]
        intro h
        rw [hv] at h
        norm_num at h
      rw [hfu, hfv] at huv
      exact absurd huv (by decide)
    · have hfu : f u = 1 := by
        dsimp [f]
        rw [if_neg]
        intro h
        rw [hu] at h
        norm_num at h
      have hfv : f v = 0 := by
        dsimp [f]
        rw [if_pos hv]
      rw [hfu, hfv] at huv
      exact absurd huv (by decide)
    · exact Subtype.ext (by rw [hu, hv])
  have := Fintype.card_le_of_injective f hf
  simpa [Nat.card_eq_fintype_card] using this

/-- An element of `O(1,1;ℝ)` of finite order is an involution. -/
lemma OH_sq_eq_one_of_finite_order (M : OH) (n : ℕ) (hn : 0 < n) (hMn : M ^ n = 1) :
    M * M = 1 := by
  rcases OH_eq_diag_or_diag_mul_J M with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hun : u ^ n = 1 := by
      apply diagHom_injective
      rw [map_pow, hMn, map_one]
    have hreal : ((u : ℝ)) ^ n = 1 := by
      have h := congrArg (fun y : ℝˣ => (y : ℝ)) hun
      simpa using h
    have hcases := (pow_eq_one_iff_of_ne_zero (a := (u : ℝ)) hn.ne').mp hreal
    have hu2 : u ^ 2 = 1 := by
      rcases hcases with h | ⟨h, -⟩
      · apply Units.ext; simp [h]
      · apply Units.ext; simp [h]
    calc diagHom u * diagHom u = diagHom (u * u) := by rw [map_mul]
      _ = diagHom (u ^ 2) := by rw [pow_two]
      _ = 1 := by rw [hu2, map_one]
  · calc (diagHom u * J) * (diagHom u * J)
        = diagHom u * (J * diagHom u * J) := by simp only [mul_assoc]
      _ = diagHom u * diagHom u⁻¹ := by rw [J_mul_diagHom_mul_J]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- Every finite subgroup of `O(1,1;ℝ)` has order `≤ 4` and exponent `2`. -/
theorem OH_finite_subgroup (F : Subgroup OH) [Finite F] :
    Nat.card F ≤ 4 ∧ ∀ g : F, g * g = 1 := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  let D : Subgroup OH := diagHom.range
  -- index of `D ∩ F` in `F` is at most `2`
  have hDindex : D.relIndex F ≤ 2 := by
    by_cases hFD : F ≤ D
    · have htop : D.subgroupOf F = ⊤ := Subgroup.subgroupOf_eq_top.mpr hFD
      rw [Subgroup.relIndex, htop, Subgroup.index_top]
      norm_num
    · have hex : ∃ g ∈ F, g ∉ D := by
        by_contra h
        apply hFD
        intro x hx
        by_contra hxD
        exact h ⟨x, hx, hxD⟩
      obtain ⟨g, hgF, hgD⟩ := hex
      have hrel : D.relIndex F = 2 := by
        rw [Subgroup.relIndex_eq_two_iff_exists_notMem_and']
        refine ⟨g, hgF, hgD, ?_⟩
        intro b hbF
        by_cases hbD : b ∈ D
        · exact Or.inr hbD
        · left
          rcases OH_eq_diag_or_diag_mul_J g with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact absurd (hu ▸ ⟨u, rfl⟩) hgD
          · rcases OH_eq_diag_or_diag_mul_J b with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact absurd (hv ▸ ⟨v, rfl⟩) hbD
            · rw [hu, hv]
              refine ⟨u * v⁻¹, ?_⟩
              symm
              calc diagHom u * J * (diagHom v * J)
                  = diagHom u * (J * diagHom v * J) := by simp only [mul_assoc]
                _ = diagHom u * diagHom v⁻¹ := by rw [J_mul_diagHom_mul_J]
                _ = diagHom (u * v⁻¹) := by rw [map_mul]
      rw [hrel]
  -- `D ∩ F` has at most two elements
  have hKcard : Nat.card (D.subgroupOf F) ≤ 2 := by
    haveI : Fintype (D.subgroupOf F) := Fintype.ofFinite _
    have hcardpos : 0 < Nat.card (D.subgroupOf F) := Nat.card_pos
    have hcardne : Nat.card (D.subgroupOf F) ≠ 0 := hcardpos.ne'
    -- choose a unit above each diagonal element
    let uOf : D.subgroupOf F → ℝˣ := fun x => Classical.choose x.2
    have huOf : ∀ x : D.subgroupOf F, diagHom (uOf x) = (x : F).1 := by
      intro x
      exact Classical.choose_spec x.2
    have hpair : ∀ x : D.subgroupOf F, uOf x = 1 ∨ uOf x = -1 := by
      intro x
      have hxpow : ((x : F).1) ^ Nat.card (D.subgroupOf F) = 1 := by
        have h := congrArg (fun y : D.subgroupOf F => ((y : F).1 : OH))
          (pow_card_eq_one' (G := D.subgroupOf F) (x := x))
        exact h
      have hupow : (uOf x) ^ Nat.card (D.subgroupOf F) = 1 := by
        apply diagHom_injective
        rw [map_pow, huOf x, hxpow, map_one]
      have hreal : (((uOf x) : ℝ)) ^ Nat.card (D.subgroupOf F) = 1 := by
        have h := congrArg (fun y : ℝˣ => (y : ℝ)) hupow
        simpa using h
      have hcases := (pow_eq_one_iff_of_ne_zero (a := ((uOf x) : ℝ)) hcardne).mp hreal
      rcases hcases with h | ⟨h, -⟩
      · left; exact Units.ext h
      · right; exact Units.ext h
    let f : D.subgroupOf F → Fin 2 := fun x => if uOf x = 1 then 0 else 1
    have hf : Function.Injective f := by
      intro x y hxy
      have huxy : uOf x = uOf y := by
        rcases hpair x with hx | hx <;> rcases hpair y with hy | hy
        · rw [hx, hy]
        · have hfx : f x = 0 := by simp [f, hx]
          have hfy : f y = 1 := by simp [f, hy]
          rw [hfx, hfy] at hxy
          exact absurd hxy (by decide)
        · have hfx : f x = 1 := by simp [f, hx]
          have hfy : f y = 0 := by simp [f, hy]
          rw [hfx, hfy] at hxy
          exact absurd hxy (by decide)
        · rw [hx, hy]
      apply Subtype.ext
      apply Subtype.ext
      rw [← huOf x, ← huOf y, huxy]
    have := Fintype.card_le_of_injective f hf
    simpa [Nat.card_eq_fintype_card] using this
  -- conclude
  have hmul := (D.subgroupOf F).index_mul_card
  have hcard : Nat.card F ≤ 4 := by
    rw [← hmul]
    exact Nat.mul_le_mul hDindex hKcard
  refine ⟨hcard, ?_⟩
  intro g
  have hgpow : ((g : F).1) ^ Nat.card F = 1 := by
    have h := congrArg (fun y : F => (y : OH)) (pow_card_eq_one' (G := F) (x := g))
    exact h
  have hexp := OH_sq_eq_one_of_finite_order (g : F).1 (Nat.card F) Nat.card_pos hgpow
  exact Subtype.ext hexp

end PaperBThm55Geom

namespace PaperBThm55Geom

open Matrix
open AutLiftCore

/-! ## Matrix calculations for the hyperbolic diagonalisation -/

lemma R1_calc : (!![1, -1/2; 1, 1/2] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![-1, 0; 0, 1] *
    !![1, -1/2; 1, 1/2] = H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> norm_num

lemma R2_calc : (!![1, 1/2; 1, -1/2] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, -1] *
    !![1, 1/2; 1, -1/2] = H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> norm_num

lemma P1_calc (a b c : ℝ) (ha : a ≠ 0) :
    (!![1, -b/a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![a, b; b, c] * !![1, -b/a; 0, 1]
      = !![a, 0; 0, c - b^2/a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  all_goals (field_simp [ha]; ring)

lemma S1_calc (a d α β : ℝ) (hα : α ^ 2 = -a) (hβ : β ^ 2 = d) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) :
    (!![1/α, 0; 0, 1/β] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![a, 0; 0, d] * !![1/α, 0; 0, 1/β]
      = !![-1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  · field_simp [hα0]; nlinarith
  · field_simp [hβ0]; nlinarith

lemma S2_calc (a d α β : ℝ) (hα : α ^ 2 = a) (hβ : β ^ 2 = -d) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) :
    (!![1/α, 0; 0, 1/β] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![a, 0; 0, d] * !![1/α, 0; 0, 1/β]
      = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  · field_simp [hα0]; nlinarith
  · field_simp [hβ0]; nlinarith

lemma P0_calc (b c : ℝ) (hb : b ≠ 0) :
    (!![1, -c/(2*b^2); 0, 1/b] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, b; b, c] *
      !![1, -c/(2*b^2); 0, 1/b] = H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  all_goals first
    | exact mul_inv_cancel₀ hb
    | exact inv_mul_cancel₀ hb
    | (field_simp [hb]; ring)

lemma congr_mul2 {G G' G'' A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Aᵀ * G * A = G') (hB : Bᵀ * G' * B = G'') :
    (A * B)ᵀ * G * (A * B) = G'' := by
  rw [Matrix.transpose_mul]
  calc (Bᵀ * Aᵀ) * G * (A * B)
      = Bᵀ * (Aᵀ * G * A) * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * G' * B := by rw [hA]
    _ = G'' := hB

lemma exists_hyperbolic_real (a b c : ℝ) (hdet : a * c - b * b < 0) :
    ∃ P : GL (Fin 2) ℝ,
      (P : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![a, b; b, c] * (P : Matrix (Fin 2) (Fin 2) ℝ) = H2 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb0; rw [ha, hb0] at hdet; norm_num at hdet
    let Pmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, -c/(2*b^2); 0, 1/b]
    have hdetP : Pmat.det ≠ 0 := by
      simp only [Pmat, Matrix.det_fin_two]
      norm_num
      exact hb
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hdetP, ?_⟩
    have hcoe : (Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hdetP : Matrix (Fin 2) (Fin 2) ℝ) = Pmat := by simp
    rw [hcoe]
    have h := P0_calc b c hb
    simpa [Pmat, ha] using h
  · let d : ℝ := c - b^2/a
    have hP1 : (!![1, -b/a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![a, b; b, c] * !![1, -b/a; 0, 1]
        = !![a, 0; 0, d] := by
      have h := P1_calc a b c ha
      simpa [d] using h
    have had : a * d = a * c - b * b := by
      dsimp only [d]
      field_simp [ha]
    have hd_neg : a * d < 0 := by rw [had]; exact hdet
    rcases mul_neg_iff.mp hd_neg with ⟨ha0, hd0⟩ | ⟨ha0, hd0⟩
    · -- 0 < a and d < 0
      let α : ℝ := Real.sqrt a
      let β : ℝ := Real.sqrt (-d)
      have hαpos : 0 < α := Real.sqrt_pos.2 ha0
      have hβpos : 0 < β := Real.sqrt_pos.2 (by linarith)
      have hα2 : α ^ 2 = a := Real.sq_sqrt (le_of_lt ha0)
      have hβ2 : β ^ 2 = -d := Real.sq_sqrt (by linarith)
      let S : Matrix (Fin 2) (Fin 2) ℝ := !![1/α, 0; 0, 1/β]
      let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1, -1/2]
      have hS : Sᵀ * !![a, 0; 0, d] * S = !![1, 0; 0, -1] := by
        have h := S2_calc a d α β hα2 hβ2 hαpos.ne' hβpos.ne'
        simpa [S] using h
      have hR : Rᵀ * !![(1 : ℝ), 0; 0, -1] * R = H2 := by
        simpa [R] using R2_calc
      have hP2 : (!![1, -b/a; 0, 1] * S * R)ᵀ * !![a, b; b, c] * (!![1, -b/a; 0, 1] * S * R) = H2 := by
        have h1 := congr_mul2 (G := !![a, b; b, c]) (G' := !![a, 0; 0, d]) (G'' := !![(1 : ℝ), 0; 0, -1])
          (A := !![1, -b/a; 0, 1]) (B := S) hP1 hS
        exact congr_mul2 (G := !![a, b; b, c]) (G' := !![(1 : ℝ), 0; 0, -1]) (G'' := H2)
          (A := !![1, -b/a; 0, 1] * S) (B := R) h1 hR
      have hdetP : (!![1, -b/a; 0, 1] * S * R : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_mul]
        have hd1 : (!![1, -b/a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
          rw [Matrix.det_fin_two]; norm_num
        have hdS : S.det ≠ 0 := by
          simp only [S, Matrix.det_fin_two]
          norm_num
          exact ⟨hαpos.ne', hβpos.ne'⟩
        have hdR : R.det ≠ 0 := by
          simp only [R, Matrix.det_fin_two]; norm_num
        exact mul_ne_zero (mul_ne_zero hd1 hdS) hdR
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, -b/a; 0, 1] * S * R) hdetP, ?_⟩
      have hcoe : (Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, -b/a; 0, 1] * S * R) hdetP :
          Matrix (Fin 2) (Fin 2) ℝ) = !![1, -b/a; 0, 1] * S * R := by simp
      rw [hcoe]
      exact hP2
    · -- a < 0 and 0 < d
      let α : ℝ := Real.sqrt (-a)
      let β : ℝ := Real.sqrt d
      have hαpos : 0 < α := Real.sqrt_pos.2 (by linarith)
      have hβpos : 0 < β := Real.sqrt_pos.2 hd0
      have hα2 : α ^ 2 = -a := Real.sq_sqrt (by linarith)
      have hβ2 : β ^ 2 = d := Real.sq_sqrt (le_of_lt hd0)
      let S : Matrix (Fin 2) (Fin 2) ℝ := !![1/α, 0; 0, 1/β]
      let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1/2; 1, 1/2]
      have hS : Sᵀ * !![a, 0; 0, d] * S = !![-1, 0; 0, 1] := by
        have h := S1_calc a d α β hα2 hβ2 hαpos.ne' hβpos.ne'
        simpa [S] using h
      have hR : Rᵀ * !![-1, 0; 0, 1] * R = H2 := by
        simpa [R] using R1_calc
      have hP2 : (!![1, -b/a; 0, 1] * S * R)ᵀ * !![a, b; b, c] * (!![1, -b/a; 0, 1] * S * R) = H2 := by
        have h1 := congr_mul2 (G := !![a, b; b, c]) (G' := !![a, 0; 0, d]) (G'' := !![-1, 0; 0, 1])
          (A := !![1, -b/a; 0, 1]) (B := S) hP1 hS
        exact congr_mul2 (G := !![a, b; b, c]) (G' := !![-1, 0; 0, 1]) (G'' := H2)
          (A := !![1, -b/a; 0, 1] * S) (B := R) h1 hR
      have hdetP : (!![1, -b/a; 0, 1] * S * R : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_mul]
        have hd1 : (!![1, -b/a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
          rw [Matrix.det_fin_two]; norm_num
        have hdS : S.det ≠ 0 := by
          simp only [S, Matrix.det_fin_two]
          norm_num
          exact ⟨hαpos.ne', hβpos.ne'⟩
        have hdR : R.det ≠ 0 := by
          simp only [R, Matrix.det_fin_two]; norm_num
        exact mul_ne_zero (mul_ne_zero hd1 hdS) hdR
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, -b/a; 0, 1] * S * R) hdetP, ?_⟩
      have hcoe : (Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, -b/a; 0, 1] * S * R) hdetP :
          Matrix (Fin 2) (Fin 2) ℝ) = !![1, -b/a; 0, 1] * S * R := by simp
      rw [hcoe]
      exact hP2

def Gmap (G : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  G.map (Int.castRingHom ℝ)

lemma Gmap_symm (G : Matrix (Fin 2) (Fin 2) ℤ) (hsym : G.IsSymm) :
    Gmap G 1 0 = Gmap G 0 1 := by
  have h := congr_fun (congr_fun hsym 0) 1
  simp [Matrix.transpose_apply] at h
  simp [Gmap, h]

lemma Gmap_det (G : Matrix (Fin 2) (Fin 2) ℤ) :
    (Gmap G).det = (G.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) G
  simpa [Gmap] using h.symm

lemma exists_hyperbolic (G : Matrix (Fin 2) (Fin 2) ℤ) (hsym : G.IsSymm) (hdet : G.det < 0) :
    ∃ P : GL (Fin 2) ℝ,
      (P : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Gmap G * (P : Matrix (Fin 2) (Fin 2) ℝ) = H2 := by
  have hsym' : Gmap G 1 0 = Gmap G 0 1 := Gmap_symm G hsym
  have hdetR : Gmap G 0 0 * Gmap G 1 1 - Gmap G 0 1 * Gmap G 0 1 < 0 := by
    have h := Gmap_det G
    rw [Matrix.det_fin_two] at h
    rw [hsym'] at h
    rw [h]
    exact_mod_cast hdet
  have hG : Gmap G = !![Gmap G 0 0, Gmap G 0 1; Gmap G 0 1, Gmap G 1 1] := by
    rw [Matrix.eta_fin_two (Gmap G)]
    simp [hsym']
  obtain ⟨P, hP⟩ := exists_hyperbolic_real (Gmap G 0 0) (Gmap G 0 1) (Gmap G 1 1) hdetR
  refine ⟨P, ?_⟩
  rw [hG]
  exact hP

/-! ## Conjugation of integral isometries into `O(1,1;ℝ)` -/

lemma map_orth (M G : Matrix (Fin 2) (Fin 2) ℤ) (h : Mᵀ * G * M = G) :
    (M.map (Int.castRingHom ℝ))ᵀ * Gmap G * (M.map (Int.castRingHom ℝ)) = Gmap G := by
  have h' := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X.map (Int.castRingHom ℝ)) h
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h'
  exact h'

lemma conj_preserves_H (G : Matrix (Fin 2) (Fin 2) ℤ) (P : GL (Fin 2) ℝ)
    (hP : (P : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Gmap G * (P : Matrix (Fin 2) (Fin 2) ℝ) = H2)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : Mᵀ * G * M = G) :
    let Pmat : Matrix (Fin 2) (Fin 2) ℝ := P
    let N : Matrix (Fin 2) (Fin 2) ℝ := Pmat⁻¹ * M.map (Int.castRingHom ℝ) * Pmat
    Nᵀ * H2 * N = H2 := by
  intro Pmat N
  have hPmul : Pmat * Pmat⁻¹ = 1 := by
    simpa [Pmat] using P.mul_inv
  have hPmul' : Pmat⁻¹ * Pmat = 1 := by
    simpa [Pmat] using P.inv_mul
  have hMℝ := map_orth M G hM
  have hcancel1 : Pmat⁻¹ᵀ * Pmatᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPmul, Matrix.transpose_one]
  have hG : Pmat⁻¹ᵀ * H2 * Pmat⁻¹ = Gmap G := by
    rw [← hP]
    calc Pmat⁻¹ᵀ * (Pmatᵀ * Gmap G * Pmat) * Pmat⁻¹
        = (Pmat⁻¹ᵀ * Pmatᵀ) * Gmap G * (Pmat * Pmat⁻¹) := by
            simp only [← Matrix.mul_assoc]
      _ = Gmap G := by rw [hcancel1, hPmul]; simp
  calc Nᵀ * H2 * N
      = (Pmatᵀ * (M.map (Int.castRingHom ℝ))ᵀ * Pmat⁻¹ᵀ) * H2 *
          (Pmat⁻¹ * M.map (Int.castRingHom ℝ) * Pmat) := by
          simp [N, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Pmatᵀ * (M.map (Int.castRingHom ℝ))ᵀ * (Pmat⁻¹ᵀ * H2 * Pmat⁻¹) *
          M.map (Int.castRingHom ℝ) * Pmat := by
          simp only [← Matrix.mul_assoc]
    _ = Pmatᵀ * (M.map (Int.castRingHom ℝ))ᵀ * (Gmap G) * M.map (Int.castRingHom ℝ) * Pmat := by rw [hG]
    _ = Pmatᵀ * ((M.map (Int.castRingHom ℝ))ᵀ * Gmap G * M.map (Int.castRingHom ℝ)) * Pmat := by
          simp only [← Matrix.mul_assoc]
    _ = Pmatᵀ * Gmap G * Pmat := by rw [hMℝ]
    _ = H2 := hP

lemma matrix_conj_mul (P : GL (Fin 2) ℝ) (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    let Pmat : Matrix (Fin 2) (Fin 2) ℝ := P
    Pmat⁻¹ * (A * B).map (Int.castRingHom ℝ) * Pmat =
      (Pmat⁻¹ * A.map (Int.castRingHom ℝ) * Pmat) * (Pmat⁻¹ * B.map (Int.castRingHom ℝ) * Pmat) := by
  intro Pmat
  have hPmul : Pmat * Pmat⁻¹ = 1 := by simpa [Pmat] using P.mul_inv
  rw [Matrix.map_mul]
  calc Pmat⁻¹ * (A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ)) * Pmat
      = Pmat⁻¹ * A.map (Int.castRingHom ℝ) * (Pmat * Pmat⁻¹) * B.map (Int.castRingHom ℝ) * Pmat := by
          rw [hPmul]
          simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = (Pmat⁻¹ * A.map (Int.castRingHom ℝ) * Pmat) * (Pmat⁻¹ * B.map (Int.castRingHom ℝ) * Pmat) := by
          simp only [Matrix.mul_assoc]

lemma matrix_conj_one (P : GL (Fin 2) ℝ) :
    let Pmat : Matrix (Fin 2) (Fin 2) ℝ := P
    Pmat⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) * Pmat = 1 := by
  intro Pmat
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [h1]
  calc Pmat⁻¹ * 1 * Pmat = Pmat⁻¹ * Pmat := by rw [Matrix.mul_one]
    _ = 1 := by simpa [Pmat] using P.inv_mul

lemma det_autMatrix_ne_zero (L : EvenLattice) (e : EvenLattice.OL L) :
    (L.autMatrix e.1).det ≠ 0 := by
  have h1 : L.autMatrix e.1 * L.autMatrix (-e.1) = 1 := by
    rw [← L.autMatrix_add, add_neg_cancel, L.autMatrix_zero]
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, zero_mul] at hd
  norm_num at hd

theorem exists_embedding_OH2
    (G : Matrix (Fin 2) (Fin 2) ℤ) (hsym : G.IsSymm)
    (heven : ∀ i, Even (G i i)) (hdetne : G.det ≠ 0) (hdet : G.det < 0) :
    ∃ φ : Multiplicative (EvenLattice.OL ⟨2, G, hsym, heven, hdetne⟩) →* OH,
      Function.Injective φ := by
  let L : EvenLattice := ⟨2, G, hsym, heven, hdetne⟩
  change ∃ φ : Multiplicative (EvenLattice.OL L) →* OH, Function.Injective φ
  obtain ⟨P, hP⟩ := exists_hyperbolic G hsym hdet
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := P
  have hPmul : Pmat * Pmat⁻¹ = 1 := by simpa [Pmat] using P.mul_inv
  have hPmul' : Pmat⁻¹ * Pmat = 1 := by simpa [Pmat] using P.inv_mul
  have hPdet : Pmat.det ≠ 0 := by simpa [Pmat] using P.det_ne_zero
  have hPinvdet : Pmat⁻¹.det ≠ 0 := by
    have h : ((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Pmat⁻¹ := by
      simp [Pmat]
    rw [← h]
    exact (P⁻¹).det_ne_zero
  let funMat : EvenLattice.OL L → Matrix (Fin 2) (Fin 2) ℝ := fun e =>
    Pmat⁻¹ * (L.autMatrix e.1).map (Int.castRingHom ℝ) * Pmat
  have hfunMat_det : ∀ e : EvenLattice.OL L, (funMat e).det ≠ 0 := by
    intro e
    have hdetM : (L.autMatrix e.1).det ≠ 0 := det_autMatrix_ne_zero L e
    have hmapdet : ((L.autMatrix e.1).map (Int.castRingHom ℝ)).det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℝ) (L.autMatrix e.1)
      have h' : ((L.autMatrix e.1).map (Int.castRingHom ℝ)).det = ((L.autMatrix e.1).det : ℝ) := by
        simpa using h.symm
      rw [h']
      exact_mod_cast hdetM
    dsimp only [funMat]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hPinvdet hmapdet) hPdet
  have hfunMat_OH : ∀ e : EvenLattice.OL L, (funMat e)ᵀ * H2 * funMat e = H2 := by
    intro e
    have hM : (L.autMatrix e.1)ᵀ * G * L.autMatrix e.1 = G := (L.mem_OL_iff e.1).mp e.2
    exact conj_preserves_H G P hP (L.autMatrix e.1) hM
  let φ : Multiplicative (EvenLattice.OL L) →* OH := {
    toFun := fun x =>
      ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat x.toAdd) (hfunMat_det x.toAdd), by
        change (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat x.toAdd) (hfunMat_det x.toAdd) :
            Matrix (Fin 2) (Fin 2) ℝ)ᵀ * H2 *
            (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat x.toAdd) (hfunMat_det x.toAdd) :
            Matrix (Fin 2) (Fin 2) ℝ) = H2
        have hcoe : (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat x.toAdd) (hfunMat_det x.toAdd) :
            Matrix (Fin 2) (Fin 2) ℝ) = funMat x.toAdd := by simp
        rw [hcoe]
        exact hfunMat_OH x.toAdd⟩
    map_one' := by
      apply Subtype.ext
      apply Units.ext
      change (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (funMat (1 : Multiplicative (EvenLattice.OL L)).toAdd)
          (hfunMat_det (1 : Multiplicative (EvenLattice.OL L)).toAdd) :
            Matrix (Fin 2) (Fin 2) ℝ) = 1
      have hcoe : (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (funMat (1 : Multiplicative (EvenLattice.OL L)).toAdd)
          (hfunMat_det (1 : Multiplicative (EvenLattice.OL L)).toAdd) :
            Matrix (Fin 2) (Fin 2) ℝ) =
          funMat (1 : Multiplicative (EvenLattice.OL L)).toAdd := by simp
      rw [hcoe]
      have hzero : (1 : Multiplicative (EvenLattice.OL L)).toAdd = 0 := by simp
      rw [hzero]
      have h0 : funMat (0 : EvenLattice.OL L) = 1 := by
        dsimp only [funMat]
        have h0' : (0 : EvenLattice.OL L).1 = (0 : AddAut L.LZ) := rfl
        rw [h0', L.autMatrix_zero]
        simpa [Pmat] using matrix_conj_one P
      exact h0
    map_mul' := by
      intro x y
      apply Subtype.ext
      apply Units.ext
      change (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat (x * y).toAdd)
          (hfunMat_det (x * y).toAdd) : Matrix (Fin 2) (Fin 2) ℝ) =
        (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat x.toAdd)
          (hfunMat_det x.toAdd) : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat y.toAdd)
          (hfunMat_det y.toAdd) : Matrix (Fin 2) (Fin 2) ℝ)
      have hcoe1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat (x * y).toAdd)
            (hfunMat_det (x * y).toAdd) : Matrix (Fin 2) (Fin 2) ℝ) = funMat (x * y).toAdd := by simp
      have hcoe2 : (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat x.toAdd)
            (hfunMat_det x.toAdd) : Matrix (Fin 2) (Fin 2) ℝ) = funMat x.toAdd := by simp
      have hcoe3 : (Matrix.GeneralLinearGroup.mkOfDetNeZero (funMat y.toAdd)
            (hfunMat_det y.toAdd) : Matrix (Fin 2) (Fin 2) ℝ) = funMat y.toAdd := by simp
      rw [hcoe1, hcoe2, hcoe3]
      have hxy : (x * y).toAdd = x.toAdd + y.toAdd := by simp
      have hmul : funMat (x * y).toAdd = funMat x.toAdd * funMat y.toAdd := by
        dsimp only [funMat]
        rw [hxy]
        have hadd : (x.toAdd + y.toAdd).1 = x.toAdd.1 + y.toAdd.1 := rfl
        rw [hadd, L.autMatrix_add]
        simpa [Pmat] using matrix_conj_mul P (L.autMatrix x.toAdd.1) (L.autMatrix y.toAdd.1)
      rw [hmul]
  }
  refine ⟨φ, ?_⟩
  intro x y hxy
  have hfun_eq : funMat x.toAdd = funMat y.toAdd := by
    have h := congrArg (fun z : OH => matOf z) hxy
    have hx : matOf (φ x) = funMat x.toAdd := by
      dsimp only [φ]
      simp [matOf]
    have hy : matOf (φ y) = funMat y.toAdd := by
      dsimp only [φ]
      simp [matOf]
    simpa [hx, hy] using h
  have hMℝ : (L.autMatrix x.toAdd.1).map (Int.castRingHom ℝ) =
      (L.autMatrix y.toAdd.1).map (Int.castRingHom ℝ) := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => Pmat * X * Pmat⁻¹) hfun_eq
    dsimp only [funMat] at h
    have hsimp : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, Pmat * (Pmat⁻¹ * M * Pmat) * Pmat⁻¹ = M := by
      intro M
      calc Pmat * (Pmat⁻¹ * M * Pmat) * Pmat⁻¹
          = (Pmat * Pmat⁻¹) * M * (Pmat * Pmat⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hPmul]; simp
    simpa [hsimp] using h
  have hMint : L.autMatrix x.toAdd.1 = L.autMatrix y.toAdd.1 := by
    ext i j
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) hMℝ
    simp only [Matrix.map_apply, Int.coe_castRingHom] at h
    exact_mod_cast h
  have hAut : x.toAdd.1 = y.toAdd.1 := L.autMatrix_injective hMint
  have htoAdd : x.toAdd = y.toAdd := Subtype.ext hAut
  exact Multiplicative.ext htoAdd

theorem exists_embedding_OH (L : EvenLattice) (hn : L.n = 2) (hdet : L.G.det < 0) :
    ∃ φ : Multiplicative (EvenLattice.OL L) →* OH, Function.Injective φ := by
  rcases L with ⟨n, G, hsym, heven, hdetne⟩
  subst hn
  exact exists_embedding_OH2 G hsym heven hdetne hdet

theorem finite_subgroup_OL2
    (G : Matrix (Fin 2) (Fin 2) ℤ) (hsym : G.IsSymm)
    (heven : ∀ i, Even (G i i)) (hdetne : G.det ≠ 0) (hdet : G.det < 0)
    (F : AddSubgroup (EvenLattice.OL ⟨2, G, hsym, heven, hdetne⟩)) [Finite F] :
    Nat.card F ≤ 4 ∧ ∀ f : F, f + f = 0 := by
  let L : EvenLattice := ⟨2, G, hsym, heven, hdetne⟩
  change Nat.card F ≤ 4 ∧ ∀ f : F, f + f = 0
  obtain ⟨φ, hφinj⟩ := exists_embedding_OH2 G hsym heven hdetne hdet
  let Fm : Subgroup (Multiplicative (EvenLattice.OL L)) := {
    carrier := {x | x.toAdd ∈ F}
    one_mem' := by
      change (1 : Multiplicative (EvenLattice.OL L)).toAdd ∈ F
      rw [show (1 : Multiplicative (EvenLattice.OL L)).toAdd = 0 by simp]
      exact F.zero_mem
    mul_mem' := by
      intro x y hx hy
      change (x * y).toAdd ∈ F
      rw [show (x * y).toAdd = x.toAdd + y.toAdd by simp]
      exact F.add_mem hx hy
    inv_mem' := by
      intro x hx
      change x⁻¹.toAdd ∈ F
      rw [show x⁻¹.toAdd = -x.toAdd by simp]
      exact F.neg_mem hx }
  let H : Subgroup OH := Fm.map φ
  let iFH : F → H := fun f =>
    ⟨φ (Multiplicative.ofAdd f.1), ⟨Multiplicative.ofAdd f.1, by
      change (Multiplicative.ofAdd f.1).toAdd ∈ F
      simpa using f.2, rfl⟩⟩
  have hiFH : Function.Injective iFH := by
    intro f g hfg
    have hφeq : φ (Multiplicative.ofAdd f.1) = φ (Multiplicative.ofAdd g.1) :=
      congrArg Subtype.val hfg
    have hxeq : Multiplicative.ofAdd f.1 = Multiplicative.ofAdd g.1 := hφinj hφeq
    have : f.1 = g.1 := by simpa using congrArg Multiplicative.toAdd hxeq
    exact Subtype.ext this
  have hHfinite : Finite H := by
    haveI : Finite Fm := by
      apply Finite.of_injective (fun x : Fm => (⟨x.1.toAdd, x.2⟩ : F))
      intro x y h
      have h1 : x.1.toAdd = y.1.toAdd := congrArg (fun z : F => z.1) h
      exact Subtype.ext (Multiplicative.ext h1)
    let ψ : Fm → H := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
    have hψsurj : Function.Surjective ψ := by
      intro y
      obtain ⟨x, hx, hxy⟩ := y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    exact Finite.of_surjective ψ hψsurj
  have hH := OH_finite_subgroup H
  have hcard_le : Nat.card F ≤ Nat.card H := Nat.card_le_card_of_injective iFH hiFH
  refine ⟨le_trans hcard_le hH.1, ?_⟩
  intro f
  let x : Multiplicative (EvenLattice.OL L) := Multiplicative.ofAdd f.1
  have hxmem : x ∈ Fm := by
    change x.toAdd ∈ F
    have hx : x.toAdd = f.1 := by simp [x]
    rw [hx]
    exact f.2
  let y : H := ⟨φ x, ⟨x, hxmem, rfl⟩⟩
  have hy : y * y = 1 := hH.2 y
  have hφxx : φ x * φ x = 1 := by
    have h := congrArg (fun z : H => (z : OH)) hy
    simpa [y] using h
  have hxx : x * x = 1 := hφinj (by rw [map_mul, hφxx, map_one])
  have hsum : f.1 + f.1 = 0 := by
    have h := congrArg Multiplicative.toAdd hxx
    simpa [x] using h
  exact Subtype.ext hsum

theorem finite_subgroup_OL (L : EvenLattice) (hn : L.n = 2) (hdet : L.G.det < 0)
    (F : AddSubgroup (EvenLattice.OL L)) [Finite F] :
    Nat.card F ≤ 4 ∧ ∀ f : F, f + f = 0 := by
  rcases L with ⟨n, G, hsym, heven, hdetne⟩
  subst hn
  exact finite_subgroup_OL2 G hsym heven hdetne hdet F

end PaperBThm55Geom

namespace PaperBThm55Geom

open AutLiftCore

/-- A group of exponent two is abelian. -/
lemma add_comm_of_two_eq_zero {Q : Type*} [AddGroup Q] (h : ∀ q : Q, q + q = 0) (x y : Q) :
    x + y = y + x := by
  have hx := h x
  have hy := h y
  have hxy := h (x + y)
  have h2 : x + (y + x + y) = 0 := by
    rw [show x + (y + x + y) = (x + y) + (x + y) by simp only [add_assoc]]
    exact hxy
  have h1 : y + x + y = x := by
    calc y + x + y = (x + x) + (y + x + y) := by rw [hx, zero_add]
      _ = x + (x + (y + x + y)) := by rw [add_assoc]
      _ = x + 0 := by rw [h2]
      _ = x := by rw [add_zero]
  have h3 : y + x = x + y := by
    calc y + x = y + x + (y + y) := by rw [hy, add_zero]
      _ = (y + x + y) + y := (add_assoc (y + x) y y).symm
      _ = x + y := by rw [h1]
  exact h3.symm

/-- A finite abelian group with `Q + Q = 0` and `|Q| ≤ 4` is `1`, `C₂` or `V₄`. -/
lemma three_cases_of_card_le_four_exp_two (Q : Type*) [AddGroup Q] [Finite Q]
    (hcard : Nat.card Q ≤ 4) (hexp : ∀ q : Q, q + q = 0) :
    Subsingleton Q ∨ Nonempty (Q ≃+ ZMod 2) ∨ Nonempty (Q ≃+ (ZMod 2 × ZMod 2)) := by
  classical
  haveI : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q ≤ 4 := by simpa [Nat.card_eq_fintype_card] using hcard
  by_cases hsub : Subsingleton Q
  · exact Or.inl hsub
  · have hexq : ∃ q : Q, q ≠ 0 := by
      by_contra h
      exact hsub ⟨fun a b => by
        have ha : a = 0 := by by_contra ha; exact h ⟨a, ha⟩
        have hb : b = 0 := by by_contra hb; exact h ⟨b, hb⟩
        rw [ha, hb]⟩
    obtain ⟨q, hq⟩ := hexq
    by_cases htwo : ∀ r : Q, r = 0 ∨ r = q
    · -- `Q ≃ C₂`
      right; left
      have hle2 : Fintype.card Q ≤ 2 := by
        have hsubs : (Finset.univ : Finset Q) ⊆ {0, q} := by
          intro x _
          rcases htwo x with rfl | rfl <;> simp
        calc Fintype.card Q = (Finset.univ : Finset Q).card := rfl
          _ ≤ ({0, q} : Finset Q).card := Finset.card_le_card hsubs
          _ ≤ 2 := Finset.card_le_two
      have hge2 : 2 ≤ Fintype.card Q := by
        let g : Fin 2 → Q := fun i => if i = 0 then 0 else q
        have hg : Function.Injective g := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
          all_goals first | exact hq hij | exact hq hij.symm
        have := Fintype.card_le_of_injective g hg
        simpa using this
      have hcard2 : Fintype.card Q = 2 := by omega
      let f : ZMod 2 →+ Q := PaperB.zmod2Hom q (hexp q)
      have hsurj : Function.Surjective f := by
        intro x
        rcases htwo x with rfl | rfl
        · exact ⟨0, by simp [f, PaperB.zmod2Hom]⟩
        · exact ⟨1, by simp [f, PaperB.zmod2Hom]⟩
      have hbij : Function.Bijective f := by
        rw [Fintype.bijective_iff_surjective_and_card]
        refine ⟨hsurj, ?_⟩
        simp [hcard2]
      exact ⟨(AddEquiv.ofBijective f hbij).symm⟩
    · -- `Q ≃ V₄`
      right; right
      have hnr : ∃ r : Q, r ≠ 0 ∧ r ≠ q := by
        by_contra h
        apply htwo
        intro r
        by_contra hr
        apply h
        exact ⟨r, fun h0 => hr (Or.inl h0), fun hq' => hr (Or.inr hq')⟩
      obtain ⟨r, hr0, hrq⟩ := hnr
      have hqr0 : q + r ≠ 0 := by
        intro h
        have h1 : q + r = q + q := by rw [h, hexp q]
        exact hrq (add_left_cancel h1)
      have hqrq : q + r ≠ q := by
        intro h
        have h1 : q + r = q + 0 := by rw [h, add_zero]
        exact hr0 (add_left_cancel h1)
      have hqrr : q + r ≠ r := by
        intro h
        have h1 : q + r = 0 + r := by rw [h, zero_add]
        exact hq (add_right_cancel h1)
      have h4 : 4 ≤ Fintype.card Q := by
        have h0not : (0 : Q) ∉ ({q, r, q + r} : Finset Q) := by
          simp [Ne.symm hq, Ne.symm hr0, Ne.symm hqr0]
        have hqnot : q ∉ ({r, q + r} : Finset Q) := by
          simp [Ne.symm hrq, Ne.symm hqrq]
        have hrnot : r ∉ ({q + r} : Finset Q) := by
          simp [Ne.symm hqrr]
        have hS : ({0, q, r, q + r} : Finset Q).card = 4 := by
          rw [Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem hqnot,
            Finset.card_insert_of_notMem hrnot]
          simp
        have hle := Finset.card_le_card (Finset.subset_univ ({0, q, r, q + r} : Finset Q))
        rw [hS] at hle
        simpa using hle
      have hcard4 : Fintype.card Q = 4 := le_antisymm hcardQ h4
      let f : (ZMod 2 × ZMod 2) →+ Q :=
        PaperB.zmod2x2Hom q r (hexp q) (hexp r) (add_comm_of_two_eq_zero hexp q r)
      have hf_ker : ∀ u : ZMod 2 × ZMod 2, f u = 0 → u = 0 := by
        intro u hu
        rcases PaperB.zmod2x2_ext u with rfl | rfl | rfl | rfl
        · rfl
        · simp [f, PaperB.zmod2x2Hom] at hu
          exact absurd hu hq
        · simp [f, PaperB.zmod2x2Hom] at hu
          exact absurd hu hr0
        · simp [f, PaperB.zmod2x2Hom] at hu
          exact absurd hu hqr0
      have hf_inj : Function.Injective f := by
        intro u v huv
        have hzero : f (u - v) = 0 := by rw [map_sub, huv, sub_self]
        have := hf_ker (u - v) hzero
        exact sub_eq_zero.mp this
      have hbij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hf_inj, ?_⟩
        simp [hcard4]
      exact ⟨(AddEquiv.ofBijective f hbij).symm⟩

/-- Paper B, Theorem 5.5, first clause (quantitative form): if `L` is a rank-2 indefinite
even lattice and `π_L` is surjective and splits, then `|Q| ≤ 4` and `Q` has exponent `2`. -/
theorem thm_5_5_first_clause_card_exp (L : EvenLattice) (hn : L.n = 2) (hdet : L.G.det < 0)
    (hsurj : L.PiSurjective) (hsplit : L.Splits) :
    Nat.card (PaperB.QAut L.discForm) ≤ 4 ∧
      ∀ q : PaperB.QAut L.discForm, q + q = 0 := by
  classical
  let Q := PaperB.QAut L.discForm
  change Nat.card Q ≤ 4 ∧ ∀ q : Q, q + q = 0
  obtain ⟨s, hs⟩ := hsplit
  have hs_inj : Function.Injective s := by
    have key : ∀ q : Q, L.pi (s q) = q := by
      intro q
      have h := congrArg (fun g : Q →+ Q => g q) hs
      simpa [Q] using h
    intro a b hab
    calc a = L.pi (s a) := (key a).symm
      _ = L.pi (s b) := by rw [hab]
      _ = b := key b
  haveI : Finite L.A := L.finite_A
  haveI : Finite (AddAut L.A) := by
    apply Finite.of_injective (fun e : AddAut L.A => (e : L.A → L.A))
    intro e f h
    exact AddEquiv.ext (congrFun h)
  haveI : Finite Q := Subtype.finite
  let F : AddSubgroup (EvenLattice.OL L) := AddMonoidHom.range s
  let eQF : Q ≃ F := {
    toFun := fun q => ⟨s q, ⟨q, rfl⟩⟩
    invFun := fun y => Classical.choose y.2
    left_inv := by
      intro q
      exact hs_inj (Classical.choose_spec (⟨q, rfl⟩ : s q ∈ AddMonoidHom.range s))
    right_inv := by
      intro y
      apply Subtype.ext
      exact Classical.choose_spec y.2 }
  haveI : Finite F := Finite.of_injective eQF.symm eQF.symm.injective
  have hF := finite_subgroup_OL L hn hdet F
  have hcardQF : Nat.card Q = Nat.card F := Nat.card_congr eQF
  refine ⟨?_, ?_⟩
  · rw [hcardQF]
    exact hF.1
  · intro q
    have hq := hF.2 (eQF q)
    have hsq : s q + s q = 0 := by
      have h := congrArg (fun z : F => z.1) hq
      simpa [eQF] using h
    apply hs_inj
    rw [map_add, map_zero]
    exact hsq

/-- Paper B, Theorem 5.5, first clause: if `L` is a rank-2 indefinite even lattice and
`π_L` is surjective and splits, then `Q ∈ {1, C₂, V₄}`. -/
theorem thm_5_5_first_clause (L : EvenLattice) (hn : L.n = 2) (hdet : L.G.det < 0)
    (hsurj : L.PiSurjective) (hsplit : L.Splits) :
    Subsingleton (PaperB.QAut L.discForm) ∨
      Nonempty (PaperB.QAut L.discForm ≃+ ZMod 2) ∨
      Nonempty (PaperB.QAut L.discForm ≃+ (ZMod 2 × ZMod 2)) := by
  have h := thm_5_5_first_clause_card_exp L hn hdet hsurj hsplit
  haveI : Finite L.A := L.finite_A
  haveI : Finite (AddAut L.A) := by
    apply Finite.of_injective (fun e : AddAut L.A => (e : L.A → L.A))
    intro e f h
    exact AddEquiv.ext (congrFun h)
  haveI : Finite (PaperB.QAut L.discForm) := Subtype.finite
  exact three_cases_of_card_le_four_exp_two (PaperB.QAut L.discForm) h.1 h.2

/-- Paper B, Theorem 5.5, first clause (consequence): every surjective rank-2 indefinite
even lattice with `|Q| > 4` is non-split. -/
theorem thm_5_5_non_split_of_card_gt_four (L : EvenLattice) (hn : L.n = 2)
    (hdet : L.G.det < 0) (hsurj : L.PiSurjective)
    (hcard : 4 < Nat.card (PaperB.QAut L.discForm)) : ¬ L.Splits := by
  intro hsplit
  exact absurd (thm_5_5_first_clause_card_exp L hn hdet hsurj hsplit).1 (by omega)

end PaperBThm55Geom

#print axioms PaperBThm55Geom.OH_finite_subgroup
#print axioms PaperBThm55Geom.exists_embedding_OH
#print axioms PaperBThm55Geom.finite_subgroup_OL
#print axioms PaperBThm55Geom.thm_5_5_first_clause_card_exp
#print axioms PaperBThm55Geom.thm_5_5_first_clause
#print axioms PaperBThm55Geom.thm_5_5_non_split_of_card_gt_four
