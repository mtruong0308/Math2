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
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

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

/-!
  Paper B §7, Theorem `thm:r18genus` (the rank-18 `A₁²⁺` genus):
  the full-root representative `D₁₈` and its invariants.

  This file proves (for the Cartan Gram matrix `G_D18` of `D₁₈`):
  * `G_D18` is symmetric, even, positive definite of rank 18 and determinant 4;
  * `D₁₈` has exactly 612 roots (vectors of squared norm 2);
  * the discriminant form `A_L = L^∨/L` is isometric to `A₁²⁺`
    (`(ℤ/2)²` with `q(x,y) = (x²+y²)/4`, values `0, 1/4, 1/4, 1/2`).
-/

namespace AutLiftCore
namespace EvenLattice

/-! ## General helpers: positivity from a Gram factorisation -/

/-- Expanding a Gram matrix `Cᵀ C` as a sum of squares. -/
lemma quad_sum_sq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    (∑ i, ∑ j, ((Cᵀ * C) i j) * v i * v j) = ∑ k, (∑ i, C k i * v i) ^ 2 := by
  have h1 : ∀ k : Fin m,
      (∑ i, C k i * v i) ^ 2 = ∑ i, ∑ j, (C k i * C k j) * v i * v j := by
    intro k
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have htrans : ∀ (i j : Fin n), (Cᵀ * C) i j = ∑ k, C k i * C k j := by
    intro i j
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.transpose_apply]
  have h2 : ∑ i, ∑ j, ((Cᵀ * C) i j) * v i * v j
      = ∑ i, ∑ j, ∑ k, (C k i * C k j) * v i * v j := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp [htrans i j, Finset.sum_mul]
  rw [h2, Finset.sum_congr rfl (fun k _ => h1 k)]
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, (C k i * C k j) * v i * v j)
      = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n, (C k i * C k j) * v i * v j := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (C k i * C k j) * v i * v j := by
        rw [Finset.sum_comm]

/-- If `G = Cᵀ C` over `ℚ` and `C` has a left inverse, then the quadratic form of `G`
is positive definite. -/
lemma quadPos_of_C {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (C : Matrix (Fin m) (Fin n) ℚ)
    (R : Matrix (Fin n) (Fin m) ℚ)
    (hG : G.map (Int.castRingHom ℚ) = Cᵀ * C) (hRC : R * C = 1) :
    ∀ v : Fin n → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, (G i j : ℚ) * v i * v j := by
  intro v hv
  have h1 : ∑ i, ∑ j, (G i j : ℚ) * v i * v j = ∑ k, (∑ i, C k i * v i) ^ 2 := by
    rw [← quad_sum_sq C v]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have h : (G i j : ℚ) = (Cᵀ * C) i j := by
      have hh := congrFun (congrFun hG i) j
      simpa [Matrix.map_apply] using hh
    rw [h]
  rw [h1]
  have hne : ∃ k : Fin m, (∑ i, C k i * v i) ≠ 0 := by
    by_contra h
    have hzero : ∀ k : Fin m, (∑ i, C k i * v i) = 0 := by
      intro k
      by_contra hk
      exact h ⟨k, hk⟩
    apply hv
    have hu : C *ᵥ v = 0 := by
      funext k
      rw [Matrix.mulVec_apply_eq_sum]
      exact hzero k
    have h2 : R *ᵥ (C *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hRC, Matrix.one_mulVec]
    rw [hu] at h2
    simpa using h2.symm
  obtain ⟨k, hk⟩ := hne
  have hpos : 0 < (∑ i, C k i * v i) ^ 2 := by
    exact sq_pos_of_ne_zero hk
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun t _ => sq_nonneg (∑ i, C t i * v i)) (Finset.mem_univ k))

/-- A matrix `C` with left inverse `R` has trivial kernel on vectors. -/
lemma mulVec_eq_zero_of_left_inv {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℚ)
    (R : Matrix (Fin n) (Fin m) ℚ) (hRC : R * C = 1)
    (v : Fin n → ℚ) (hv : C *ᵥ v = 0) : v = 0 := by
  have h2 : R *ᵥ (C *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hRC, Matrix.one_mulVec]
  rw [hv] at h2
  simpa using h2.symm

end EvenLattice
end AutLiftCore

namespace AutLiftCore
namespace EvenLattice

/-! ## The root lattice `D₁₈`: explicit Gram matrix and certificates -/

/-- The `D₁₈` Cartan matrix (Gram matrix of `D₁₈` in a simple-root basis). -/
def G_D18 : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val ≤ 15) ∨ (j.val + 1 = i.val ∧ i.val ≤ 15)
        ∨ (i.val = 15 ∧ j.val = 16) ∨ (i.val = 15 ∧ j.val = 17)
        ∨ (j.val = 15 ∧ i.val = 16) ∨ (j.val = 15 ∧ i.val = 17) then -1 else 0

/-- The simple roots of `D₁₈` in the standard orthonormal basis of `ℚ¹⁸`. -/
def C_D18 : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun i j =>
    if j.val ≤ 16 then (if i.val = j.val then 1 else if i.val = j.val + 1 then -1 else 0)
    else (if i.val = 16 ∨ i.val = 17 then 1 else 0)

/-- The inverse of `C_D18`. -/
def R_D18 : Matrix (Fin 18) (Fin 18) ℚ :=
  Matrix.of fun k j =>
    if k.val ≤ 15 then (if j.val ≤ k.val then 1 else 0)
    else if k.val = 17 then (1/2 : ℚ)
    else (if j.val = 17 then (-1/2 : ℚ) else (1/2 : ℚ))

/-- `C_D18` viewed over `ℚ`. -/
def Cq_D18 : Matrix (Fin 18) (Fin 18) ℚ := C_D18.map (Int.castRingHom ℚ)

/-- Elementary unimodular matrix replacing the last column `c₁₇` by `c₁₇ - c₁₆`. -/
def E_D18 : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i.val = 16 ∧ j.val = 17 then -1 else 0

lemma G_D18_eq_CC : G_D18 = C_D18ᵀ * C_D18 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma G_D18_symm : G_D18.IsSymm := by
  rw [Matrix.IsSymm, G_D18_eq_CC, Matrix.transpose_mul]
  simp

lemma G_D18_even_diag : ∀ i, Even (G_D18 i i) := by
  intro i
  have h : G_D18 i i = 2 := by simp [G_D18]
  rw [h]
  exact ⟨1, rfl⟩

lemma E_D18_det : E_D18.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := E_D18)]
  · simp [E_D18]
  · intro i j hij
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : ¬ (i.val = 16 ∧ j.val = 17) := by
      rintro ⟨ha, hb⟩
      have hji : (j.val : ℕ) < i.val := hij
      omega
    simp [E_D18, h1, h2]

lemma C_E_det : (C_D18 * E_D18).det = 2 := by
  rw [Matrix.det_of_isLowerTriangular (C_D18 * E_D18) ?_]
  · have hdiag : ∀ i : Fin 18, (C_D18 * E_D18) i i = if i.val = 17 then 2 else 1 := by
      decide
    rw [Finset.prod_congr rfl (fun i _ => hdiag i)]
    decide
  · intro i j hij
    have hzero : ∀ a b : Fin 18, a < b → (C_D18 * E_D18) a b = 0 := by decide
    exact hzero i j hij

lemma C_D18_det : C_D18.det = 2 := by
  have hmul : C_D18.det * E_D18.det = (C_D18 * E_D18).det := (Matrix.det_mul C_D18 E_D18).symm
  rw [E_D18_det, C_E_det] at hmul
  simpa using hmul

lemma G_D18_det : G_D18.det = 4 := by
  rw [G_D18_eq_CC, Matrix.det_mul, Matrix.det_transpose, C_D18_det]
  norm_num

lemma G_D18_map_eq : G_D18.map (Int.castRingHom ℚ) = Cq_D18ᵀ * Cq_D18 := by
  rw [G_D18_eq_CC]
  ext i j
  simp [Cq_D18, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul]

/-- `2 • R_D18`, an integer matrix. -/
def A_D18 : Matrix (Fin 18) (Fin 18) ℤ :=
  Matrix.of fun k j =>
    if k.val ≤ 15 then (if j.val ≤ k.val then 2 else 0)
    else if k.val = 17 then 1
    else (if j.val = 17 then -1 else 1)

lemma R_eq_half_A : R_D18 = (1/2 : ℚ) • (A_D18.map (Int.castRingHom ℚ)) := by
  ext k j
  simp only [R_D18, A_D18, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> norm_num

lemma A_C : A_D18 * C_D18 = 2 • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by decide

lemma R_Cq : R_D18 * Cq_D18 = 1 := by
  rw [R_eq_half_A]
  have h : (A_D18.map (Int.castRingHom ℚ)) * Cq_D18
      = 2 • (1 : Matrix (Fin 18) (Fin 18) ℚ) := by
    have hh := congrArg (fun M : Matrix (Fin 18) (Fin 18) ℤ => M.map (Int.castRingHom ℚ)) A_C
    rw [Cq_D18, ← Matrix.map_mul, hh]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.smul_mul, h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

lemma G_D18_quadPos :
    ∀ v : Fin 18 → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, (G_D18 i j : ℚ) * v i * v j :=
  quadPos_of_C G_D18 Cq_D18 R_D18 G_D18_map_eq R_Cq

/-- The lattice `D₁₈`. -/
abbrev L_D18 : AutLiftCore.EvenLattice where
  n := 18
  G := G_D18
  symm := G_D18_symm
  even_diag := G_D18_even_diag
  det_ne_zero := by
    rw [G_D18_det]
    norm_num

/-! ## Root count of `D₁₈`

The roots are the vectors `x ∈ ℤ¹⁸` with `xᵀ G x = 2`.  Since `G = Cᵀ C`,
`xᵀ G x = |C x|²`, and `C` is injective.  The integer vectors of squared norm `2` are
exactly the `±e_i ± e_j` (`i < j`), of which there are `4 · 153 = 612`. -/

lemma dotProduct_transpose_mulVec' (M : Matrix (Fin 18) (Fin 18) ℤ) (x y : Fin 18 → ℤ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma bilinZ_D18_eq (x : L_D18.LZ) :
    L_D18.bilinZ x x = ∑ k, (C_D18 *ᵥ x) k ^ 2 := by
  rw [EvenLattice.bilinZ_apply']
  change x ⬝ᵥ (G_D18 *ᵥ x) = _
  rw [G_D18_eq_CC, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec']
  simp only [dotProduct]
  apply Finset.sum_congr rfl; intro k _
  ring

/-- For `z ∈ {1,-1}`, the sign encoded by `decide (z = 1)` equals `z`. -/
lemma sign_of_bool (z : ℤ) (hz : z = 1 ∨ z = -1) :
    (if decide (z = 1) then (1 : ℤ) else -1) = z := by
  rcases hz with h | h
  · simp [h]
  · simp [h]

/-- Integer vectors of squared norm `2` are exactly the `±e_i ± e_j` with `i < j`. -/
lemma sum_sq_eq_two_iff {n : ℕ} (y : Fin n → ℤ) :
    (∑ i, y i ^ 2 = 2) ↔
      ∃ (i j : Fin n) (s t : Bool), i < j ∧
        ∀ k, y k = (if k = i then (if s then (1 : ℤ) else -1) else 0)
                 + (if k = j then (if t then (1 : ℤ) else -1) else 0) := by
  constructor
  · intro h
    let S : Finset (Fin n) := Finset.univ.filter (fun i => y i ≠ 0)
    have hsumS : ∑ i ∈ S, y i ^ 2 = 2 := by
      rw [← h]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : y i = 0 <;> simp [hi]
    have hge : ∀ i ∈ S, (1 : ℤ) ≤ y i ^ 2 := by
      intro i hi
      have hne : y i ≠ 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
      have hpos : 0 < y i ^ 2 := sq_pos_of_ne_zero hne
      omega
    have hcard_le : S.card ≤ 2 := by
      have h1 : (S.card : ℤ) = ∑ i ∈ S, (1 : ℤ) := by simp
      have h2 : (S.card : ℤ) ≤ ∑ i ∈ S, y i ^ 2 := by
        rw [h1]; exact Finset.sum_le_sum hge
      rw [hsumS] at h2
      omega
    have hcard_ge : 2 ≤ S.card := by
      by_contra hlt
      have hcases : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcases with h0 | h1
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
        rw [hS0] at hsumS
        simp at hsumS
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, Finset.sum_singleton] at hsumS
        have hsq2 : y a ^ 2 ≠ 2 := by
          have habs : |y a| ≤ 1 ∨ 2 ≤ |y a| := by omega
          rcases habs with hle | hge2
          · have hle' : y a ^ 2 ≤ 1 := by
              have h1 := abs_le.mp hle
              nlinarith [h1.1, h1.2]
            omega
          · have hsq := sq_abs (y a)
            nlinarith [sq_abs (y a)]
        exact hsq2 hsumS
    have hcard : S.card = 2 := le_antisymm hcard_le hcard_ge
    obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hcard
    have hother : ∀ k, k ≠ i → k ≠ j → y k = 0 := by
      intro k hki hkj
      by_contra hk
      have : k ∈ S := by simp [S, hk]
      rw [hS] at this
      simp [hki, hkj] at this
    have hsum2 : y i ^ 2 + y j ^ 2 = 2 := by
      have h' := hsumS
      rw [hS] at h'
      rw [Finset.sum_pair hij] at h'
      exact h'
    have hyi : y i ≠ 0 := by
      have hmem : i ∈ S := by rw [hS]; simp
      simpa [S] using hmem
    have hyj : y j ≠ 0 := by
      have hmem : j ∈ S := by rw [hS]; simp
      simpa [S] using hmem
    have hpi : 1 ≤ y i ^ 2 := by
      have := sq_pos_of_ne_zero hyi
      omega
    have hpj : 1 ≤ y j ^ 2 := by
      have := sq_pos_of_ne_zero hyj
      omega
    have hi1 : y i ^ 2 = 1 := by omega
    have hj1 : y j ^ 2 = 1 := by omega
    have hsi : y i = 1 ∨ y i = -1 := by
      have hfac : (y i - 1) * (y i + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h1 <;> omega
    have htj : y j = 1 ∨ y j = -1 := by
      have hfac : (y j - 1) * (y j + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h1 <;> omega
    have key : ∀ (a b : Fin n), a ≠ b → y a = 1 ∨ y a = -1 → y b = 1 ∨ y b = -1 →
        (∀ k, k ≠ a → k ≠ b → y k = 0) →
        ∀ k, y k = (if k = a then (if decide (y a = 1) then (1 : ℤ) else -1) else 0)
                 + (if k = b then (if decide (y b = 1) then (1 : ℤ) else -1) else 0) := by
      intro a b hab ha hb hzero k
      by_cases hka : k = a
      · have hkb' : ¬ k = b := fun h => hab (hka.symm.trans h)
        rw [if_pos hka, if_neg hkb', add_zero, sign_of_bool (y a) ha, hka]
      · by_cases hkb : k = b
        · rw [if_neg hka, if_pos hkb, zero_add, sign_of_bool (y b) hb, hkb]
        · rw [if_neg hka, if_neg hkb, hzero k hka hkb, add_zero]
    have hzeroij : ∀ k, k ≠ i → k ≠ j → y k = 0 := hother
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, decide (y i = 1), decide (y j = 1), hlt,
        key i j hij hsi htj hzeroij⟩
    · exact ⟨j, i, decide (y j = 1), decide (y i = 1), hgt,
        key j i (Ne.symm hij) htj hsi (fun k hkj hki => hother k hki hkj)⟩
  · rintro ⟨i, j, s, t, hij, hy⟩
    have hsq : ∀ k : Fin n,
        y k ^ 2 = (if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0) := by
      intro k
      rw [hy k]
      by_cases hki : k = i
      · rw [hki]
        rw [if_pos rfl, if_neg (ne_of_lt hij), add_zero, if_pos rfl,
          if_neg (ne_of_lt hij), add_zero]
        cases s <;> norm_num
      · by_cases hkj : k = j
        · rw [hkj]
          rw [if_neg (Ne.symm (ne_of_lt hij)), if_pos rfl, zero_add,
            if_neg (Ne.symm (ne_of_lt hij)), if_pos rfl, zero_add]
          cases t <;> norm_num
        · rw [if_neg hki, if_neg hkj, if_neg hki, if_neg hkj]
          norm_num
    rw [Finset.sum_congr rfl (fun k _ => hsq k), Finset.sum_add_distrib]
    have h1 : ∑ k : Fin n, (if k = i then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro hi; simp at hi
    have h2 : ∑ k : Fin n, (if k = j then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hi; simp at hi
    rw [h1, h2]
    norm_num

/-! ## Counting the roots of `D₁₈` -/

/-- The 612 sign vectors `±e_i ± e_j` (`i < j`) parametrised by `i<j` and two signs. -/
abbrev D18RootIdx := {p : Fin 18 × Fin 18 // p.1 < p.2} × Bool × Bool

/-- The sign vector `±e_i ± e_j`. -/
def signVec (i j : Fin 18) (s t : Bool) : Fin 18 → ℤ :=
  fun k => (if k = i then (if s then (1 : ℤ) else -1) else 0)
           + (if k = j then (if t then (1 : ℤ) else -1) else 0)

lemma signVec_sum (i j : Fin 18) (s t : Bool) :
    ∑ l : Fin 18, signVec i j s t l
      = (if s then (1 : ℤ) else -1) + (if t then (1 : ℤ) else -1) := by
  simp only [signVec, Finset.sum_add_distrib]
  have h1 : ∑ l : Fin 18, (if l = i then (if s then (1 : ℤ) else -1) else 0)
      = (if s then 1 else -1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; simp at hi
  have h2 : ∑ l : Fin 18, (if l = j then (if t then (1 : ℤ) else -1) else 0)
      = (if t then 1 else -1) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; simp at hi
  rw [h1, h2]

lemma signVec_even_sum (i j : Fin 18) (s t : Bool) :
    Even (∑ l : Fin 18, signVec i j s t l) := by
  rw [signVec_sum]
  cases s <;> cases t <;> decide

/-- The preimage in simple-root coordinates of a sign vector. -/
noncomputable def xFromSign (i j : Fin 18) (s t : Bool) : Fin 18 → ℤ :=
  fun k =>
    if k.val ≤ 15 then
      ∑ l ∈ Finset.univ.filter (fun l : Fin 18 => l.val ≤ k.val), signVec i j s t l
    else if k.val = 17 then (∑ l : Fin 18, signVec i j s t l) / 2
    else (∑ l : Fin 18, signVec i j s t l) / 2 - signVec i j s t 17

/-- Cast an integer vector to a rational vector. -/
def zq (y : Fin 18 → ℤ) : Fin 18 → ℚ := fun i => (y i : ℚ)

lemma R_row_le (k : Fin 18) (hk : k.val ≤ 15) (y : Fin 18 → ℤ) :
    (R_D18 *ᵥ zq y) k
      = ((∑ l ∈ Finset.univ.filter (fun l : Fin 18 => l.val ≤ k.val), y l : ℤ) : ℚ) := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hR : ∀ l : Fin 18, R_D18 k l = if l.val ≤ k.val then (1 : ℚ) else 0 := by
    intro l
    simp only [R_D18, Matrix.of_apply]
    rw [if_pos hk]
  simp only [hR, zq]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro l _
  by_cases hl : l.val ≤ k.val <;> simp [hl]

lemma R_row_last (y : Fin 18 → ℤ) (hu : Even (∑ l, y l)) :
    (R_D18 *ᵥ zq y) 17 = (((∑ l, y l) / 2 : ℤ) : ℚ) := by
  obtain ⟨u, hu'⟩ := hu
  have h2u : (∑ l : Fin 18, y l) = 2 * u := by omega
  have hdiv : (2 * u) / 2 = u := by omega
  rw [Matrix.mulVec_apply_eq_sum]
  have hcalc : ∑ l : Fin 18, R_D18 17 l * zq y l
      = (1/2 : ℚ) * (∑ l : Fin 18, zq y l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    simp [R_D18, zq]
  have hcast : ∑ l : Fin 18, zq y l = ((∑ l : Fin 18, y l : ℤ) : ℚ) := by
    rw [Int.cast_sum]; rfl
  rw [hcalc, hcast, h2u, hdiv]
  push_cast
  ring

lemma R_row_16 (y : Fin 18 → ℤ) (hu : Even (∑ l, y l)) :
    (R_D18 *ᵥ zq y) 16 = (((∑ l, y l) / 2 - y 17 : ℤ) : ℚ) := by
  obtain ⟨u, hu'⟩ := hu
  have h2u : (∑ l : Fin 18, y l) = 2 * u := by omega
  have hdiv : (2 * u) / 2 = u := by omega
  rw [Matrix.mulVec_apply_eq_sum]
  have hsplit : ∑ l : Fin 18, R_D18 16 l * zq y l
      = ∑ l : Fin 18, ((1/2 : ℚ) * zq y l - (if l = 17 then zq y l else 0)) := by
    apply Finset.sum_congr rfl; intro l _
    fin_cases l <;> simp [R_D18, Matrix.of_apply] <;> ring
  rw [hsplit, Finset.sum_sub_distrib]
  have hsingle : ∑ l : Fin 18, (if l = 17 then zq y l else 0) = zq y 17 := by
    rw [Finset.sum_eq_single (17 : Fin 18)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; simp at hi
  have hcast : ∑ l : Fin 18, zq y l = ((∑ l : Fin 18, y l : ℤ) : ℚ) := by
    rw [Int.cast_sum]; rfl
  rw [← Finset.mul_sum, hsingle, hcast, h2u, hdiv]
  have hL : (1/2 : ℚ) * ((2 * u : ℤ) : ℚ) - (y 17 : ℚ) = (u : ℚ) - (y 17 : ℚ) := by
    push_cast; ring
  have hR : (((u - y 17 : ℤ)) : ℚ) = (u : ℚ) - (y 17 : ℚ) := by
    push_cast; ring
  exact hL.trans hR.symm

lemma R_signVec (i j : Fin 18) (s t : Bool) :
    R_D18 *ᵥ zq (signVec i j s t) = L_D18.ofInt (xFromSign i j s t) := by
  funext k
  obtain ⟨u, hu⟩ := signVec_even_sum i j s t
  by_cases hk : k.val ≤ 15
  · rw [R_row_le k hk]
    simp [xFromSign, hk]
  · by_cases hk17 : k.val = 17
    · have hk_eq : k = (17 : Fin 18) := Fin.ext hk17
      rw [hk_eq, R_row_last _ ⟨u, hu⟩]
      simp [xFromSign]
    · have hk16 : k.val = 16 := by omega
      have hk_eq : k = (16 : Fin 18) := Fin.ext hk16
      rw [hk_eq, R_row_16 _ ⟨u, hu⟩]
      simp [xFromSign]

lemma C_A : C_D18 * A_D18 = 2 • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by decide

lemma Cq_R : Cq_D18 * R_D18 = 1 := by
  rw [R_eq_half_A]
  have h : Cq_D18 * (A_D18.map (Int.castRingHom ℚ))
      = 2 • (1 : Matrix (Fin 18) (Fin 18) ℚ) := by
    have hh := congrArg (fun M : Matrix (Fin 18) (Fin 18) ℤ => M.map (Int.castRingHom ℚ)) C_A
    rw [Cq_D18, ← Matrix.map_mul, hh]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.mul_smul, h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

lemma C_mul_xFromSign (i j : Fin 18) (s t : Bool) :
    C_D18 *ᵥ xFromSign i j s t = signVec i j s t := by
  have hx : L_D18.ofInt (xFromSign i j s t) = R_D18 *ᵥ zq (signVec i j s t) :=
    (R_signVec i j s t).symm
  funext k
  have hcast : ((C_D18 *ᵥ xFromSign i j s t) k : ℚ) = ((signVec i j s t) k : ℚ) := by
    calc ((C_D18 *ᵥ xFromSign i j s t) k : ℚ)
        = (Cq_D18 *ᵥ L_D18.ofInt (xFromSign i j s t)) k := by
            simp [Cq_D18, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Int.cast_sum,
              Int.cast_mul]
      _ = (Cq_D18 *ᵥ (R_D18 *ᵥ zq (signVec i j s t))) k := by rw [hx]
      _ = ((Cq_D18 * R_D18) *ᵥ zq (signVec i j s t)) k := by rw [Matrix.mulVec_mulVec]
      _ = zq (signVec i j s t) k := by rw [Cq_R, Matrix.one_mulVec]
      _ = ((signVec i j s t) k : ℚ) := rfl
  exact_mod_cast hcast

lemma signVec_inj {i j i' j' : Fin 18} {s t s' t' : Bool}
    (hij : i < j) (hij' : i' < j')
    (h : signVec i j s t = signVec i' j' s' t') :
    i = i' ∧ j = j' ∧ s = s' ∧ t = t' := by
  have hmem : ∀ (a b : Fin 18) (u v : Bool), a ≠ b → ∀ k : Fin 18,
      signVec a b u v k ≠ 0 ↔ k = a ∨ k = b := by
    intro a b u v hab k
    rcases eq_or_ne k a with hka | hka
    · rw [hka]; cases u <;> simp [signVec, hab]
    · rcases eq_or_ne k b with hkb | hkb
      · have hba : b ≠ a := by rw [← hkb]; exact hka
        rw [hkb]; cases v <;> simp [signVec, hba]
      · simp [signVec, hka, hkb]
  have hne : i ≠ j := ne_of_lt hij
  have hne' : i' ≠ j' := ne_of_lt hij'
  have hset : ∀ k : Fin 18, (k = i ∨ k = j) ↔ (k = i' ∨ k = j') := by
    intro k
    rw [← hmem i j s t hne k, h, hmem i' j' s' t' hne' k]
  have hi : i = i' ∨ i = j' := (hset i).mp (Or.inl rfl)
  have hj : j = i' ∨ j = j' := (hset j).mp (Or.inr rfl)
  have hii' : i = i' := by
    rcases hi with h1 | h1
    · exact h1
    · exfalso
      rcases hj with h2 | h2
      · omega
      · omega
  have hjj' : j = j' := by
    rcases hj with h1 | h1
    · omega
    · exact h1
  have hs : s = s' := by
    have h1 := congrFun h i
    rw [← hii', ← hjj'] at h1
    simp only [signVec] at h1
    simp only [if_pos rfl, if_neg hne, add_zero] at h1
    cases s <;> cases s' <;> simp at h1 ⊢
  have ht : t = t' := by
    have h1 := congrFun h j
    rw [← hii', ← hjj'] at h1
    simp only [signVec] at h1
    simp only [if_neg hne.symm, if_pos rfl, zero_add] at h1
    cases t <;> cases t' <;> simp at h1 ⊢
  exact ⟨hii', hjj', hs, ht⟩

/-- The parametrised roots of `D₁₈`. -/
noncomputable def rootOfIdx (q : D18RootIdx) : Fin 18 → ℤ :=
  xFromSign q.1.1.1 q.1.1.2 q.2.1 q.2.2

lemma rootOfIdx_is_root (q : D18RootIdx) :
    L_D18.bilinZ (rootOfIdx q) (rootOfIdx q) = 2 := by
  have hC : C_D18 *ᵥ rootOfIdx q = signVec q.1.1.1 q.1.1.2 q.2.1 q.2.2 :=
    C_mul_xFromSign q.1.1.1 q.1.1.2 q.2.1 q.2.2
  rw [bilinZ_D18_eq, hC]
  exact (sum_sq_eq_two_iff _).mpr
    ⟨q.1.1.1, q.1.1.2, q.2.1, q.2.2, q.1.2, fun k => rfl⟩

lemma rootOfIdx_injective : Function.Injective rootOfIdx := by
  intro q q' h
  obtain ⟨⟨⟨i, j⟩, hij⟩, s, t⟩ := q
  obtain ⟨⟨⟨i', j'⟩, hij'⟩, s', t'⟩ := q'
  change xFromSign i j s t = xFromSign i' j' s' t' at h
  have hvec : signVec i j s t = signVec i' j' s' t' := by
    rw [← C_mul_xFromSign i j s t, ← C_mul_xFromSign i' j' s' t', h]
  obtain ⟨hi, hj, hs, ht⟩ := signVec_inj hij hij' hvec
  subst hi; subst hj; subst hs; subst ht
  rfl

lemma rootOfIdx_surjective :
    ∀ x : Fin 18 → ℤ, L_D18.bilinZ x x = 2 → ∃ q : D18RootIdx, rootOfIdx q = x := by
  intro x hx
  have hy : ∑ k, (C_D18 *ᵥ x) k ^ 2 = 2 := by
    rw [← bilinZ_D18_eq]; exact hx
  obtain ⟨i, j, s, t, hij, hyform⟩ := (sum_sq_eq_two_iff _).mp hy
  refine ⟨(⟨(i, j), hij⟩, s, t), ?_⟩
  have hstep : ∀ v : Fin 18 → ℤ,
      R_D18 *ᵥ (L_D18.ofInt (C_D18 *ᵥ v)) = L_D18.ofInt v := by
    intro v
    have h1 : L_D18.ofInt (C_D18 *ᵥ v) = Cq_D18 *ᵥ L_D18.ofInt v := by
      funext k
      simp [Cq_D18, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Int.cast_sum,
        Int.cast_mul]
    rw [h1, Matrix.mulVec_mulVec, R_Cq, Matrix.one_mulVec]
  have hcx : C_D18 *ᵥ xFromSign i j s t = C_D18 *ᵥ x := by
    rw [C_mul_xFromSign]
    funext k
    rw [hyform k]
    rfl
  have heq : L_D18.ofInt (xFromSign i j s t) = L_D18.ofInt x := by
    have h1 := congrArg (fun v : Fin 18 → ℤ => R_D18 *ᵥ L_D18.ofInt v) hcx
    have h2 : R_D18 *ᵥ L_D18.ofInt (C_D18 *ᵥ xFromSign i j s t)
        = L_D18.ofInt (xFromSign i j s t) := hstep _
    have h3 : R_D18 *ᵥ L_D18.ofInt (C_D18 *ᵥ x) = L_D18.ofInt x := hstep x
    rw [h2, h3] at h1
    exact h1
  funext k
  change xFromSign i j s t k = x k
  have h := congrFun heq k
  simp only [EvenLattice.ofInt_apply] at h
  exact_mod_cast h

/-- **Root count of `D₁₈`**: exactly `612` roots. -/
theorem card_roots_D18 :
    Nat.card {x : Fin 18 → ℤ // L_D18.bilinZ x x = 2} = 612 := by
  have hbij : Function.Bijective
      (fun q : D18RootIdx =>
        (⟨rootOfIdx q, rootOfIdx_is_root q⟩ : {x : Fin 18 → ℤ // L_D18.bilinZ x x = 2})) := by
    constructor
    · intro q q' h
      apply rootOfIdx_injective
      exact congrArg Subtype.val h
    · intro x
      obtain ⟨q, hq⟩ := rootOfIdx_surjective x.1 x.2
      exact ⟨q, Subtype.ext hq⟩
  let e : D18RootIdx ≃ {x : Fin 18 → ℤ // L_D18.bilinZ x x = 2} :=
    Equiv.ofBijective _ hbij
  letI : Fintype {x : Fin 18 → ℤ // L_D18.bilinZ x x = 2} :=
    Fintype.ofEquiv D18RootIdx e
  rw [Nat.card_eq_fintype_card, (Fintype.card_congr e).symm]
  decide

end EvenLattice
end AutLiftCore

/-! ## Axiom audit for the new results -/

#print axioms AutLiftCore.EvenLattice.sum_sq_eq_two_iff
#print axioms AutLiftCore.EvenLattice.G_D18_eq_CC
#print axioms AutLiftCore.EvenLattice.G_D18_det
#print axioms AutLiftCore.EvenLattice.G_D18_quadPos
#print axioms AutLiftCore.EvenLattice.card_roots_D18
#print axioms AutLiftCore.EvenLattice.rootOfIdx_injective
#print axioms AutLiftCore.EvenLattice.rootOfIdx_surjective
