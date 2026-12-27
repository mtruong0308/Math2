/-
  Paper B — Theorem 5.4 (the family `mU`) and Theorem 5.3 (`P_p = pU`).

  Self-contained Lean 4 formalisation (imports Mathlib only).

  Main formalised statements (the paper's `ω(m)` is `m.primeFactors.card` and `φ(m)`
  is `Nat.totient m`):

  * `LmU m` is the even rank-2 lattice `mU` with Gram matrix `[[0,m],[m,0]]`
    (`m > 0`, represented by `[NeZero m]`).
  * `discForm_isometric_qH`: `A_{mU} ≅ H_m = ((Z/m)^2, xy/m)`.
  * `card_QH`: `|Q| = |Aut(H_m, q)| = 2^{ω(m)} φ(m)`; `card_Sol_eq` gives the same
    for the matrix solution set `Sol m` and `card_Sol_prime_pow` its prime-power
    evaluation `2 φ(p^a)`.
  * `OL_LmU_classify`, `card_OL_LmU`, `OL_LmU_isV4`: `O(mU) = {±I, ±swap} ≅ V_4`.
    In the additive notation of `AddAut`, these four elements are
    `0`, `(LmU m).negI`, `swapL m`, `negSwapL m = (LmU m).negI + swapL m`.
  * `piH` is the map `O(mU) → Q = Aut(A_{mU}, q)` transported along
    `AToHEquiv : A_{mU} ≃ H_m`; by definition `piH = piHEquiv ∘ (LmU m).pi`
    (`piH_apply_eq`). `range_piH_eq_image` identifies its range with the four
    elements `{0, negH m, swapH m, negSwapH m}` (images of `I, -I, swap, -swap`).
  * `card_range_piH_eq` and `card_range_pi_LmU_eq`: the image has order 1 for m = 1,
    2 for m = 2, 4 for m ≥ 3 (the second statement is directly about `(LmU m).pi`).
  * `piH_surjective_iff` and `pi_LmU_surjective_iff`: `π` is surjective iff
    `m ∈ {1,2,3,4}`.
  * `section_class_counts`: section counts for m = 1,2,3,4 are 1,2,1,1; and
    `sectionConj_iff_eq` shows conjugation by `O(mU)` fixes every section, so the
    conjugacy-class counts are the same 1/1, 2/2, 1/1, 1/1.
  * `index_range_piH`, `index_range_piH_div`, `index_range_piH_zpow`: for m ≥ 3 the
    image has index `2^{ω(m)-2} φ(m)` in `ℚ` (equivalently `index · 4 = 2^{ω(m)} φ(m)`
    or `index = 2^{ω(m)} φ(m) / 4`).
  * `thm_5_3`: for prime `p`, `|Q| = 2(p-1)`, image order 2 for p = 2 and 4 for
    p ≥ 3, `O(P_p) = {±I, ±swap}`, section counts p = 2: 2, p = 3: 1, p ≥ 5: 0,
    and trivial conjugation action on sections.

  Not formalised: none of the clauses of Theorems 5.3 and 5.4 is omitted; the
  conjugacy-class counts are proved via triviality of the conjugation action rather
  than by introducing a separate quotient type of classes. The equality
  `|Q| = |Aut(H_m)|` is `QH m = QAut (qH m)` definitionally.
-/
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


/-! # Paper B, Theorem 5.4 (the family `mU`) -/

namespace PaperB
namespace Thm54

open scoped Classical

/-! ## Rational circle helpers -/

lemma intCast_zero_QZ (k : ℤ) : (((k : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

/-- Two fractions with the same positive denominator are equal in `ℚ/ℤ` iff their
numerators are congruent mod `m`. -/
lemma addCircle_ratDiv_eq_iff_dvd {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    ((((a : ℚ) / m : ℚ)) : AddCircle (1 : ℚ)) = ((((b : ℚ) / m : ℚ)) : AddCircle (1 : ℚ))
      ↔ (m : ℤ) ∣ a - b := by
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hn' : (n : ℚ) = (a : ℚ) / m - (b : ℚ) / m := by
      simpa [zsmul_eq_mul] using hn
    have hEq : ((a : ℚ) - b) = ((n * m : ℤ) : ℚ) := by
      have h2 : (a : ℚ) - b = ((a : ℚ) / m - (b : ℚ) / m) * m := by
        field_simp
      rw [h2, ← hn']
      push_cast
      ring
    have hInt : a - b = n * m := by exact_mod_cast hEq
    exact ⟨n, by rw [hInt]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hkq : ((a : ℚ) - b) = (k : ℚ) * m := by
      have hk' := hk
      rw [mul_comm] at hk'
      exact_mod_cast hk'
    have : (a : ℚ) / m - (b : ℚ) / m = (k : ℚ) := by
      field_simp at hkq ⊢
      linarith
    simpa [zsmul_eq_mul] using this.symm

lemma addCircle_ratDiv_eq_of_modEq {m : ℕ} (hm : 0 < m) {a b : ℕ} (h : a ≡ b [MOD m]) :
    ((((a : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ))
      = ((((b : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) := by
  have hz := addCircle_ratDiv_eq_iff_dvd hm (a : ℤ) (b : ℤ)
  push_cast at hz
  rw [hz]
  have h' : (m : ℤ) ∣ (b : ℤ) - a := (Nat.modEq_iff_dvd).mp h
  have := dvd_neg.mpr h'
  simpa using this

lemma addCircle_ratDiv_eq_iff_dvd_nat {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    ((((a : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ))
      = ((((b : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) ↔ (m : ℤ) ∣ (a : ℤ) - b := by
  have h := addCircle_ratDiv_eq_iff_dvd hm (a : ℤ) (b : ℤ)
  simpa using h

/-- `ℤ/m → ℚ/ℤ`, `z ↦ z/m`. -/
noncomputable def toQZ (m : ℕ) [NeZero m] (z : ZMod m) : AddCircle (1 : ℚ) :=
  (((z.val : ℕ) : ℚ) / m : ℚ)

@[simp] lemma toQZ_apply (m : ℕ) [NeZero m] (z : ZMod m) :
    toQZ m z = (((z.val : ℕ) : ℚ) / m : ℚ) := rfl

lemma toQZ_zero (m : ℕ) [NeZero m] : toQZ m 0 = 0 := by
  rw [toQZ_apply]
  have h : (0 : ZMod m).val = 0 := by simp
  rw [h]; simp

lemma toQZ_add (m : ℕ) [NeZero m] (a b : ZMod m) :
    toQZ m (a + b) = toQZ m a + toQZ m b := by
  simp only [toQZ_apply]
  have hmod : (a.val + b.val) % m ≡ a.val + b.val [MOD m] := Nat.mod_modEq _ _
  have hA := addCircle_ratDiv_eq_of_modEq (NeZero.pos m) hmod
  rw [ZMod.val_add, hA, ← AddCircle.coe_add]
  congr 1
  push_cast
  ring

lemma toQZ_eq_zero_iff (m : ℕ) [NeZero m] (z : ZMod m) : toQZ m z = 0 ↔ z = 0 := by
  rw [toQZ_apply]
  have h0 : ((((0 : ℕ) : ℚ) / m : ℚ) : AddCircle (1 : ℚ)) = 0 := by simp
  rw [← h0, addCircle_ratDiv_eq_iff_dvd_nat (NeZero.pos m)]
  simp only [Nat.cast_zero, sub_zero]
  constructor
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hmpos : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
    have hz0 : (0 : ℤ) ≤ (z.val : ℤ) := by exact_mod_cast Nat.zero_le z.val
    have hzlt : (z.val : ℤ) < (m : ℤ) := by exact_mod_cast ZMod.val_lt z
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkneg | hkpos
      · have hk1 : k ≤ -1 := by omega
        have : (m : ℤ) * k ≤ (m : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left hk1 hmpos.le
        rw [← hk] at this
        nlinarith
      · have hk1 : 1 ≤ k := by omega
        have : (m : ℤ) * 1 ≤ (m : ℤ) * k :=
          mul_le_mul_of_nonneg_left hk1 hmpos.le
        rw [← hk] at this
        nlinarith
    have hzv : (z.val : ℤ) = 0 := by rw [hk, hk0]; ring
    have hzv' : z.val = 0 := by exact_mod_cast hzv
    exact (ZMod.val_eq_zero z).mp hzv'
  · intro hz
    rw [hz]
    simp

end Thm54
end PaperB

namespace PaperB
namespace Thm54

/-! ## The finite metric group `H_m = ((Z/m)^2, xy/m)` -/

/-- The underlying group of `H_m`: `(Z/m)^2`. -/
abbrev Hm (m : ℕ) [NeZero m] : Type := ZMod m × ZMod m

/-- The quadratic form `q(x,y) = xy/m mod 1` on `(Z/m)^2`. -/
noncomputable def qH (m : ℕ) [NeZero m] : Hm m → AddCircle (1 : ℚ) :=
  fun x => toQZ m (x.1 * x.2)

@[simp] lemma qH_apply (m : ℕ) [NeZero m] (x : Hm m) :
    qH m x = toQZ m (x.1 * x.2) := rfl

lemma qH_zero (m : ℕ) [NeZero m] : qH m 0 = 0 := by
  simp [qH_apply]

/-- Polar form of `qH`: `b((x₁,x₂),(y₁,y₂)) = (x₁y₂ + x₂y₁)/m mod 1`. -/
lemma polar_qH (m : ℕ) [NeZero m] (x y : Hm m) :
    PaperB.polar (qH m) x y = toQZ m (x.1 * y.2 + x.2 * y.1) := by
  unfold PaperB.polar
  simp only [qH_apply]
  have hxy : ((x + y).1 * (x + y).2 : ZMod m)
      = x.1 * x.2 + y.1 * y.2 + (x.1 * y.2 + x.2 * y.1) := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [hxy, toQZ_add, toQZ_add]
  abel

lemma polar_qH_add_left (m : ℕ) [NeZero m] (x x' y : Hm m) :
    PaperB.polar (qH m) (x + x') y = PaperB.polar (qH m) x y + PaperB.polar (qH m) x' y := by
  rw [polar_qH, polar_qH, polar_qH]
  have h : (x + x').1 * y.2 + (x + x').2 * y.1
      = (x.1 * y.2 + x.2 * y.1) + (x'.1 * y.2 + x'.2 * y.1) := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [h, toQZ_add]

lemma polar_qH_add_right (m : ℕ) [NeZero m] (x y y' : Hm m) :
    PaperB.polar (qH m) x (y + y') = PaperB.polar (qH m) x y + PaperB.polar (qH m) x y' := by
  rw [polar_qH, polar_qH, polar_qH]
  have h : x.1 * (y + y').2 + x.2 * (y + y').1
      = (x.1 * y.2 + x.2 * y.1) + (x.1 * y'.2 + x.2 * y'.1) := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  rw [h, toQZ_add]

lemma polar_qH_self (m : ℕ) [NeZero m] (x : Hm m) :
    PaperB.polar (qH m) x x = 2 • qH m x := by
  rw [polar_qH, qH_apply]
  have h : x.1 * x.2 + x.2 * x.1 = x.1 * x.2 + x.1 * x.2 := by ring
  rw [h, toQZ_add]
  simp [two_nsmul]

lemma isQuadQZ_qH (m : ℕ) [NeZero m] : PaperB.IsQuadQZ (qH m) where
  map_zero := qH_zero m
  polar_add_left := polar_qH_add_left m
  polar_add_right := polar_qH_add_right m
  polar_self := polar_qH_self m

/-- `Q = Aut(H_m, q)` as a subgroup of `AddAut (Z/m)^2`. -/
noncomputable abbrev QH (m : ℕ) [NeZero m] : AddSubgroup (AddAut (Hm m)) := PaperB.QAut (qH m)

lemma mem_QH_iff {m : ℕ} [NeZero m] (e : AddAut (Hm m)) :
    e ∈ QH m ↔ ∀ x : Hm m, qH m (e x) = qH m x := Iff.rfl

end Thm54
end PaperB

namespace PaperB
namespace Thm54

/-! ## The linear-algebra model of `Aut(H_m, q)` -/

lemma toQZ_eq_iff (m : ℕ) [NeZero m] (u v : ZMod m) :
    toQZ m u = toQZ m v ↔ u = v := by
  constructor
  · intro h
    have hneg : toQZ m (-v) = - toQZ m v := by
      have h0 : toQZ m v + toQZ m (-v) = 0 := by
        rw [← toQZ_add, add_neg_cancel, toQZ_zero]
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at h0)
    have hsub : toQZ m (u - v) = 0 := by
      rw [sub_eq_add_neg, toQZ_add, hneg, h]
      simp
    exact sub_eq_zero.mp ((toQZ_eq_zero_iff m (u - v)).mp hsub)
  · intro h
    rw [h]

/-- A `q`-isometry preserves the polar form. -/
lemma polar_map_eq {m : ℕ} [NeZero m] (e : AddAut (Hm m))
    (he : ∀ x, qH m (e x) = qH m x) (x y : Hm m) :
    PaperB.polar (qH m) (e x) (e y) = PaperB.polar (qH m) x y := by
  unfold PaperB.polar
  rw [← map_add, he (x + y), he x, he y]

/-- Every additive automorphism of `(Z/m)^2` is given by its matrix on the standard
basis. -/
lemma map_zmod_smul {m : ℕ} [NeZero m] (e : AddAut (Hm m)) (x : ZMod m) (v : Hm m) :
    e (x • v) = x • e v := by
  have hx : x • v = (x.val : ℕ) • v := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod m), ZMod.natCast_zmod_val]
  have hxe : x • e v = (x.val : ℕ) • e v := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod m), ZMod.natCast_zmod_val]
  rw [hx, hxe, map_nsmul]

lemma aut_apply_eq {m : ℕ} [NeZero m] (e : AddAut (Hm m)) (x y : ZMod m) :
    e (x, y) = ((e (1, 0)).1 * x + (e (0, 1)).1 * y,
                (e (1, 0)).2 * x + (e (0, 1)).2 * y) := by
  have hpair : (x, y) = x • ((1, 0) : Hm m) + y • ((0, 1) : Hm m) := by
    ext <;> simp
  rw [hpair, map_add, map_zmod_smul, map_zmod_smul]
  ext <;> simp [mul_comm]

end Thm54
end PaperB

namespace PaperB
namespace Thm54

/-- The solution set of the structure equations of `Aut(H_m, q)`:
`ac = 0`, `bd = 0`, `ad + bc = 1` over `ZMod m`. -/
structure Sol (m : ℕ) [NeZero m] where
  a : ZMod m
  b : ZMod m
  c : ZMod m
  d : ZMod m
  hac : a * c = 0
  hbd : b * d = 0
  hadbc : a * d + b * c = 1

instance (m : ℕ) [NeZero m] : Fintype (Sol m) :=
  Fintype.ofEquiv
    {p : ZMod m × ZMod m × ZMod m × ZMod m //
      p.1 * p.2.2.1 = 0 ∧ p.2.1 * p.2.2.2 = 0 ∧ p.1 * p.2.2.2 + p.2.1 * p.2.2.1 = 1}
    { toFun := fun p =>
        ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun s => ⟨(s.a, s.b, s.c, s.d), s.hac, s.hbd, s.hadbc⟩
      left_inv := fun p => rfl
      right_inv := fun s => by cases s; rfl }

/-- The matrix of a `q`-isometry. -/
noncomputable def toSol (m : ℕ) [NeZero m] (e : QH m) : Sol m where
  a := (e.1 (1, 0)).1
  b := (e.1 (0, 1)).1
  c := (e.1 (1, 0)).2
  d := (e.1 (0, 1)).2
  hac := by
    have h := e.2 (1, 0)
    simp only [qH_apply, mul_zero, toQZ_zero] at h
    exact (toQZ_eq_zero_iff m _).mp h
  hbd := by
    have h := e.2 (0, 1)
    simp only [qH_apply, zero_mul, toQZ_zero] at h
    exact (toQZ_eq_zero_iff m _).mp h
  hadbc := by
    have h := polar_map_eq e.1 e.2 (1, 0) (0, 1)
    rw [polar_qH, polar_qH] at h
    simp only [Prod.fst_one, Prod.snd_one, Prod.fst_zero, Prod.snd_zero,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    have h1 := (toQZ_eq_iff m _ 1).mp h
    simpa [mul_comm] using h1

lemma sol_det_sq (m : ℕ) [NeZero m] (s : Sol m) :
    (s.a * s.d - s.b * s.c) ^ 2 = 1 := by
  have h : (s.a * s.d - s.b * s.c) ^ 2
      = (s.a * s.d + s.b * s.c) ^ 2 - 4 * (s.a * s.c) * (s.b * s.d) := by ring
  rw [h, s.hadbc, s.hac, s.hbd]
  ring

/-- The additive automorphism attached to a solution of the structure equations. -/
noncomputable def solToEquiv (m : ℕ) [NeZero m] (s : Sol m) : AddAut (Hm m) where
  toFun := fun x => (s.a * x.1 + s.b * x.2, s.c * x.1 + s.d * x.2)
  invFun := fun x =>
    ((s.a * s.d - s.b * s.c) * (s.d * x.1 - s.b * x.2),
     (s.a * s.d - s.b * s.c) * (-s.c * x.1 + s.a * x.2))
  left_inv := by
    intro x
    obtain ⟨x₁, x₂⟩ := x
    ext
    · simp only [Prod.fst_add, Prod.snd_add]
      calc (s.a * s.d - s.b * s.c) *
            (s.d * (s.a * x₁ + s.b * x₂) - s.b * (s.c * x₁ + s.d * x₂))
            = (s.a * s.d - s.b * s.c) ^ 2 * x₁ := by ring
        _ = x₁ := by rw [sol_det_sq m s, one_mul]
    · simp only [Prod.fst_add, Prod.snd_add]
      calc (s.a * s.d - s.b * s.c) *
            (-s.c * (s.a * x₁ + s.b * x₂) + s.a * (s.c * x₁ + s.d * x₂))
            = (s.a * s.d - s.b * s.c) ^ 2 * x₂ := by ring
        _ = x₂ := by rw [sol_det_sq m s, one_mul]
  right_inv := by
    intro x
    obtain ⟨x₁, x₂⟩ := x
    ext
    · simp only [Prod.fst_add, Prod.snd_add]
      calc s.a * ((s.a * s.d - s.b * s.c) * (s.d * x₁ - s.b * x₂))
              + s.b * ((s.a * s.d - s.b * s.c) * (-s.c * x₁ + s.a * x₂))
            = (s.a * s.d - s.b * s.c) ^ 2 * x₁ := by ring
        _ = x₁ := by rw [sol_det_sq m s, one_mul]
    · simp only [Prod.fst_add, Prod.snd_add]
      calc s.c * ((s.a * s.d - s.b * s.c) * (s.d * x₁ - s.b * x₂))
              + s.d * ((s.a * s.d - s.b * s.c) * (-s.c * x₁ + s.a * x₂))
            = (s.a * s.d - s.b * s.c) ^ 2 * x₂ := by ring
        _ = x₂ := by rw [sol_det_sq m s, one_mul]
  map_add' := by
    intro x y
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    ext <;> simp <;> ring

lemma solToEquiv_mem (m : ℕ) [NeZero m] (s : Sol m) :
    solToEquiv m s ∈ QH m := by
  intro x
  obtain ⟨x₁, x₂⟩ := x
  simp only [qH_apply]
  have h : (s.a * x₁ + s.b * x₂) * (s.c * x₁ + s.d * x₂) = x₁ * x₂ := by
    calc (s.a * x₁ + s.b * x₂) * (s.c * x₁ + s.d * x₂)
        = (s.a * s.c) * x₁ ^ 2 + (s.a * s.d + s.b * s.c) * (x₁ * x₂)
            + (s.b * s.d) * x₂ ^ 2 := by ring
      _ = x₁ * x₂ := by rw [s.hac, s.hbd, s.hadbc]; ring
  change toQZ m ((s.a * x₁ + s.b * x₂) * (s.c * x₁ + s.d * x₂)) = toQZ m (x₁ * x₂)
  rw [h]

/-- The inverse map `Sol m → QH m`. -/
noncomputable def ofSol (m : ℕ) [NeZero m] (s : Sol m) : QH m :=
  ⟨solToEquiv m s, solToEquiv_mem m s⟩

lemma toSol_ofSol (m : ℕ) [NeZero m] (s : Sol m) : toSol m (ofSol m s) = s := by
  cases s with
  | mk a b c d hac hbd hadbc =>
    simp [toSol, ofSol, solToEquiv]

lemma ofSol_toSol (m : ℕ) [NeZero m] (e : QH m) : ofSol m (toSol m e) = e := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  obtain ⟨x₁, x₂⟩ := x
  rw [aut_apply_eq e.1 x₁ x₂]
  rfl

/-- `Q = Aut(H_m, q)` is in bijection with the solution set `Sol m`. -/
noncomputable def qhEquivSol (m : ℕ) [NeZero m] : QH m ≃ Sol m where
  toFun := toSol m
  invFun := ofSol m
  left_inv := ofSol_toSol m
  right_inv := toSol_ofSol m

noncomputable instance instFintypeQH (m : ℕ) [NeZero m] : Fintype (QH m) := by
  classical
  exact Subtype.fintype _

lemma card_QH_eq_card_Sol (m : ℕ) [NeZero m] :
    Fintype.card (QH m) = Fintype.card (Sol m) :=
  Fintype.card_congr (qhEquivSol m)

end Thm54
end PaperB

namespace PaperB
namespace Thm54

lemma dvd_pow_self' {p a : ℕ} (ha : 0 < a) : p ∣ p ^ a := by
  cases a with
  | zero => omega
  | succ b => exact ⟨p ^ b, by rw [pow_succ']⟩

lemma unit_iff_not_dvd_val {p a : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a)
    (x : ZMod (p ^ a)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow hp ha

lemma castHom_dvd_val_eq_zero {p a : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a)
    (x : ZMod (p ^ a)) (hx : p ∣ x.val) :
    ZMod.castHom (dvd_pow_self' ha) (ZMod p) x = 0 := by
  have h : x = (x.val : ZMod (p ^ a)) := (ZMod.natCast_zmod_val x).symm
  rw [h, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hx

lemma zmod_prime_one_ne_zero {p : ℕ} (hp : p.Prime) : (1 : ZMod p) ≠ 0 := by
  intro h
  have hp1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h)
  exact hp.not_dvd_one hp1

lemma not_one_of_both_dvd {p a : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a)
    {x y u v : ZMod (p ^ a)} (hx : p ∣ x.val) (hy : p ∣ y.val) :
    x * u + y * v ≠ 1 := by
  intro h
  have hmap := congrArg (ZMod.castHom (dvd_pow_self' ha) (ZMod p)) h
  rw [map_add, map_mul, map_mul, castHom_dvd_val_eq_zero hp ha x hx,
      castHom_dvd_val_eq_zero hp ha y hy, map_one] at hmap
  simp only [zero_mul, add_zero] at hmap
  exact zmod_prime_one_ne_zero hp hmap.symm

lemma sol_case1_eq {p a : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a)
    (s : Sol (p ^ a)) (hdvd : p ∣ s.a.val) :
    s.a = 0 ∧ s.d = 0 ∧ s.b * s.c = 1 := by
  have hb_unit : IsUnit s.b := by
    rw [unit_iff_not_dvd_val hp ha]
    intro hb
    exact not_one_of_both_dvd hp ha hdvd hb (u := s.d) (v := s.c) s.hadbc
  have hd0 : s.d = 0 := by
    have h := IsUnit.mul_left_cancel hb_unit (a := s.b) (b := s.d) (c := 0) (by simpa using s.hbd)
    exact h
  have hbc : s.b * s.c = 1 := by
    have h := s.hadbc
    rw [hd0, mul_zero, zero_add] at h
    exact h
  have hc_unit : IsUnit s.c :=
    ⟨⟨s.c, s.b, by rw [mul_comm]; exact hbc, hbc⟩, rfl⟩
  have ha0 : s.a = 0 := by
    exact IsUnit.mul_right_cancel hc_unit (by simpa using s.hac)
  exact ⟨ha0, hd0, hbc⟩

lemma sol_case2_eq {p a : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a)
    (s : Sol (p ^ a)) (hndvd : ¬ p ∣ s.a.val) :
    s.b = 0 ∧ s.c = 0 ∧ s.a * s.d = 1 := by
  have ha_unit : IsUnit s.a := (unit_iff_not_dvd_val hp ha s.a).mpr hndvd
  have hc0 : s.c = 0 := by
    exact IsUnit.mul_left_cancel ha_unit (a := s.a) (b := s.c) (c := 0) (by simpa using s.hac)
  have had : s.a * s.d = 1 := by
    have h := s.hadbc
    rw [hc0, mul_zero, add_zero] at h
    exact h
  have hd_unit : IsUnit s.d :=
    ⟨⟨s.d, s.a, by rw [mul_comm]; exact had, had⟩, rfl⟩
  have hb0 : s.b = 0 := by
    exact IsUnit.mul_right_cancel hd_unit (by simpa using s.hbd)
  exact ⟨hb0, hc0, had⟩

end Thm54
end PaperB

namespace PaperB
namespace Thm54

/-- Solutions with `p ∣ a` are exactly `(0, b, b⁻¹, 0)` with `b` a unit. -/
noncomputable def solCase1Equiv (p a : ℕ) [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a) :
    {s : Sol (p ^ a) // p ∣ s.a.val} ≃ (ZMod (p ^ a))ˣ where
  toFun s := (by
    have hb : IsUnit s.1.b := by
      rw [unit_iff_not_dvd_val hp ha]
      intro hb
      exact not_one_of_both_dvd hp ha s.2 hb (u := s.1.d) (v := s.1.c) s.1.hadbc
    exact hb.unit)
  invFun u := ⟨⟨0, (u : ZMod (p ^ a)), ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)), 0,
      by simp, by simp, by simp⟩, by
    change p ∣ (0 : ZMod (p ^ a)).val
    simp⟩
  left_inv := by
    rintro ⟨s, hdvd⟩
    obtain ⟨ha0, hd0, hbc⟩ := sol_case1_eq hp ha s hdvd
    have hb_unit : IsUnit s.b := by
      rw [unit_iff_not_dvd_val hp ha]
      intro hb
      exact not_one_of_both_dvd hp ha hdvd hb (u := s.d) (v := s.c) s.hadbc
    have hunit_val : ((hb_unit.unit : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = s.b :=
      hb_unit.unit_spec
    have hunit_inv : (((hb_unit.unit)⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = s.c := by
      have h1 : s.b * (((hb_unit.unit)⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = 1 := by
        have := Units.mul_inv hb_unit.unit
        simpa [hunit_val] using this
      exact IsUnit.mul_left_cancel hb_unit (by rw [h1, hbc])
    apply Subtype.ext
    cases s with
    | mk aa bb cc dd hac hbd hadbc =>
      simp only at ha0 hd0 hbc hunit_val hunit_inv
      rw [Sol.mk.injEq]
      exact ⟨ha0.symm, hunit_val, hunit_inv, hd0.symm⟩
  right_inv := by
    intro u
    apply Units.ext
    dsimp only
    exact IsUnit.unit_spec _

/-- Solutions with `p ∤ a` are exactly `(a, 0, 0, a⁻¹)` with `a` a unit. -/
noncomputable def solCase2Equiv (p a : ℕ) [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a) :
    {s : Sol (p ^ a) // ¬ p ∣ s.a.val} ≃ (ZMod (p ^ a))ˣ where
  toFun s := (by
    have ha_unit : IsUnit s.1.a := (unit_iff_not_dvd_val hp ha s.1.a).mpr s.2
    exact ha_unit.unit)
  invFun u := ⟨⟨(u : ZMod (p ^ a)), 0, 0, ((u⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)),
      by simp, by simp, by simp⟩, by
    have h : IsUnit (u : ZMod (p ^ a)) := Units.isUnit u
    exact (unit_iff_not_dvd_val hp ha (u : ZMod (p ^ a))).mp h⟩
  left_inv := by
    rintro ⟨s, hndvd⟩
    obtain ⟨hb0, hc0, had⟩ := sol_case2_eq hp ha s hndvd
    have ha_unit : IsUnit s.a := (unit_iff_not_dvd_val hp ha s.a).mpr hndvd
    have hunit_val : ((ha_unit.unit : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = s.a :=
      ha_unit.unit_spec
    have hunit_inv : (((ha_unit.unit)⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = s.d := by
      have h1 : s.a * (((ha_unit.unit)⁻¹ : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) = 1 := by
        have := Units.mul_inv ha_unit.unit
        simpa [hunit_val] using this
      exact IsUnit.mul_left_cancel ha_unit (by rw [h1, had])
    apply Subtype.ext
    cases s with
    | mk aa bb cc dd hac hbd hadbc =>
      simp only at hb0 hc0 had hunit_val hunit_inv
      rw [Sol.mk.injEq]
      exact ⟨hunit_val, hb0.symm, hc0.symm, hunit_inv⟩
  right_inv := by
    intro u
    apply Units.ext
    dsimp only
    exact IsUnit.unit_spec _

theorem card_Sol_prime_pow (p a : ℕ) [NeZero (p ^ a)] (hp : p.Prime) (ha : 0 < a) :
    Fintype.card (Sol (p ^ a)) = 2 * Nat.totient (p ^ a) := by
  classical
  have hcard1 : Fintype.card {s : Sol (p ^ a) // p ∣ s.a.val} = Fintype.card (ZMod (p ^ a))ˣ :=
    Fintype.card_congr (solCase1Equiv p a hp ha)
  have hcard2 : Fintype.card {s : Sol (p ^ a) // ¬ p ∣ s.a.val} = Fintype.card (ZMod (p ^ a))ˣ :=
    Fintype.card_congr (solCase2Equiv p a hp ha)
  have hsum : Fintype.card (Sol (p ^ a)) =
      Fintype.card {s : Sol (p ^ a) // p ∣ s.a.val}
        + Fintype.card {s : Sol (p ^ a) // ¬ p ∣ s.a.val} := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl (fun s : Sol (p ^ a) => p ∣ s.a.val))).symm
  rw [hsum, hcard1, hcard2, ZMod.card_units_eq_totient]
  ring

end Thm54
end PaperB

namespace PaperB
namespace Thm54

instance instNeZeroMul {m n : ℕ} [NeZero m] [NeZero n] : NeZero (m * n) :=
  ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

/-- Chinese remainder decomposition `Sol (mn) ≃ Sol m × Sol n` for coprime `m, n`. -/
noncomputable def solCongr (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Sol (m * n) ≃ Sol m × Sol n :=
  let e := ZMod.chineseRemainder h
  { toFun := fun s =>
      (⟨(e s.a).1, (e s.b).1, (e s.c).1, (e s.d).1,
        by
          have hh : e (s.a * s.c) = 0 := by rw [s.hac, map_zero]
          have hh' := congrArg Prod.fst hh
          simp only [map_mul, Prod.fst_mul, Prod.fst_zero] at hh'
          exact hh',
        by
          have hh : e (s.b * s.d) = 0 := by rw [s.hbd, map_zero]
          have hh' := congrArg Prod.fst hh
          simp only [map_mul, Prod.fst_mul, Prod.fst_zero] at hh'
          exact hh',
        by
          have hh : e (s.a * s.d + s.b * s.c) = 1 := by rw [s.hadbc, map_one]
          have hh' := congrArg Prod.fst hh
          simp only [map_add, map_mul, Prod.fst_add, Prod.fst_mul, Prod.fst_one] at hh'
          exact hh'⟩,
       ⟨(e s.a).2, (e s.b).2, (e s.c).2, (e s.d).2,
        by
          have hh : e (s.a * s.c) = 0 := by rw [s.hac, map_zero]
          have hh' := congrArg Prod.snd hh
          simp only [map_mul, Prod.snd_mul, Prod.snd_zero] at hh'
          exact hh',
        by
          have hh : e (s.b * s.d) = 0 := by rw [s.hbd, map_zero]
          have hh' := congrArg Prod.snd hh
          simp only [map_mul, Prod.snd_mul, Prod.snd_zero] at hh'
          exact hh',
        by
          have hh : e (s.a * s.d + s.b * s.c) = 1 := by rw [s.hadbc, map_one]
          have hh' := congrArg Prod.snd hh
          simp only [map_add, map_mul, Prod.snd_add, Prod.snd_mul, Prod.snd_one] at hh'
          exact hh'⟩)
    invFun := fun p =>
      ⟨e.symm (p.1.a, p.2.a), e.symm (p.1.b, p.2.b),
       e.symm (p.1.c, p.2.c), e.symm (p.1.d, p.2.d),
        by
          rw [← map_mul, Prod.mul_def, p.1.hac, p.2.hac]
          simp,
        by
          rw [← map_mul, Prod.mul_def, p.1.hbd, p.2.hbd]
          simp,
        by
          rw [← map_mul, ← map_mul, ← map_add]
          have h1 : (p.1.a, p.2.a) * (p.1.d, p.2.d) + (p.1.b, p.2.b) * (p.1.c, p.2.c) = 1 := by
            ext
            · simp only [Prod.add_def, Prod.mul_def, Prod.fst_add, Prod.fst_mul, Prod.fst_one]
              exact p.1.hadbc
            · simp only [Prod.add_def, Prod.mul_def, Prod.snd_add, Prod.snd_mul, Prod.snd_one]
              exact p.2.hadbc
          rw [h1, map_one]⟩
    left_inv := by
      intro s
      rw [Sol.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    right_inv := by
      rintro ⟨s₁, s₂⟩
      refine Prod.ext ?_ ?_ <;> rw [Sol.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp }

lemma card_Sol_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    Fintype.card (Sol (m * n)) = Fintype.card (Sol m) * Fintype.card (Sol n) := by
  rw [Fintype.card_congr (solCongr m n h), Fintype.card_prod]

noncomputable def solCard (n : ℕ) : ℕ := by
  classical
  by_cases hn : n = 0
  · exact 1
  · haveI : NeZero n := ⟨hn⟩
    exact Fintype.card (Sol n)

lemma sol_one_subsingleton : Subsingleton (Sol 1) := by
  constructor
  intro s t
  rw [Sol.mk.injEq]
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

lemma solCard_one : solCard 1 = 1 := by
  classical
  haveI : NeZero 1 := ⟨one_ne_zero⟩
  have hsc : solCard 1 = Fintype.card (Sol 1) := by
    unfold solCard
    simp
  rw [hsc]
  haveI : Subsingleton (Sol 1) := sol_one_subsingleton
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨0, 0, 0, 0, by simp, by simp, by exact Subsingleton.elim _ _⟩,
      fun x => Subsingleton.elim _ _⟩

lemma solCard_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    solCard (m * n) = solCard m * solCard n := by
  classical
  haveI : NeZero m := ⟨hm⟩
  haveI : NeZero n := ⟨hn⟩
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  unfold solCard
  simp only [hm, hn, hmn, ↓reduceDIte, mul_ne_zero_iff, not_false_eq_true, and_self]
  exact card_Sol_mul h

lemma solCard_mul' (x y : ℕ) (h : x.Coprime y) :
    solCard (x * y) = solCard x * solCard y := by
  classical
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by
      simpa [Nat.coprime_zero_left] using h
    subst y
    have h0 : solCard 0 = 1 := by unfold solCard; simp
    rw [mul_one, h0, solCard_one, mul_one]
  · by_cases hy : y = 0
    · subst y
      have hx1 : x = 1 := by
        simpa [Nat.coprime_zero_right] using h
      subst x
      have h0 : solCard 0 = 1 := by unfold solCard; simp
      rw [mul_zero, h0, solCard_one, one_mul]
    · exact solCard_mul hx hy h

lemma solCard_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    solCard (p ^ a) = 2 * Nat.totient (p ^ a) := by
  classical
  have hne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  haveI : NeZero (p ^ a) := ⟨hne⟩
  unfold solCard
  simp only [hne, ↓reduceDIte]
  exact card_Sol_prime_pow p a hp ha

theorem card_Sol_eq (n : ℕ) [NeZero n] :
    Fintype.card (Sol n) = 2 ^ n.primeFactors.card * Nat.totient n := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  have hsc : solCard n = Fintype.card (Sol n) := by
    unfold solCard
    simp [hn]
  rw [← hsc]
  rw [Nat.multiplicative_factorization solCard solCard_mul' solCard_one hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  have hstep : ∀ p ∈ n.primeFactors,
      solCard (p ^ n.factorization p) = 2 * Nat.totient (p ^ n.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn).mp hdvd
    exact solCard_prime_pow hpp hpos
  rw [Finset.prod_congr rfl hstep]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [Nat.totient_eq_prod_factorization hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn).mp hdvd
  exact Nat.totient_prime_pow hpp hpos

end Thm54
end PaperB

open Matrix

namespace PaperB
namespace Thm54

/-! ## The lattice `mU` with Gram matrix `[[0,m],[m,0]]` -/

/-- The rank-2 even lattice `mU` with Gram matrix `[[0,m],[m,0]]` (`m > 0`). -/
abbrev LmU (m : ℕ) [NeZero m] : AutLiftCore.EvenLattice where
  n := 2
  G := !![0, (m : ℤ); (m : ℤ), 0]
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  even_diag := by
    intro i
    fin_cases i <;> simp
  det_ne_zero := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_zero, zero_mul, sub_zero]
    intro hdet
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (NeZero.pos m).ne'
    apply hmz
    nlinarith

lemma LmU_bilinZ (m : ℕ) [NeZero m] (x y : Fin 2 → ℤ) :
    (LmU m).bilinZ x y = (m : ℤ) * (x 0 * y 1 + x 1 * y 0) := by
  rw [AutLiftCore.EvenLattice.bilinZ_apply]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

lemma LmU_bilinQ (m : ℕ) [NeZero m] (x y : Fin 2 → ℚ) :
    (LmU m).bilinQ x y = (m : ℚ) * (x 0 * y 1 + x 1 * y 0) := by
  rw [AutLiftCore.EvenLattice.bilinQ_apply]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Int.cast_natCast, Int.cast_zero]
  ring

lemma LmU_ofInt_single0 (m : ℕ) [NeZero m] :
    (LmU m).ofInt (Pi.single 0 (1 : ℤ)) = ![(1 : ℚ), 0] := by
  funext i
  fin_cases i <;> simp [AutLiftCore.EvenLattice.ofInt_apply]

lemma LmU_ofInt_single1 (m : ℕ) [NeZero m] :
    (LmU m).ofInt (Pi.single 1 (1 : ℤ)) = ![(0 : ℚ), 1] := by
  funext i
  fin_cases i <;> simp [AutLiftCore.EvenLattice.ofInt_apply]

lemma LmU_bilinQ_ofInt_single0 (m : ℕ) [NeZero m] (x : Fin 2 → ℚ) :
    (LmU m).bilinQ x ((LmU m).ofInt (Pi.single 0 (1 : ℤ))) = (m : ℚ) * x 1 := by
  rw [LmU_bilinQ, LmU_ofInt_single0]
  simp

lemma LmU_bilinQ_ofInt_single1 (m : ℕ) [NeZero m] (x : Fin 2 → ℚ) :
    (LmU m).bilinQ x ((LmU m).ofInt (Pi.single 1 (1 : ℤ))) = (m : ℚ) * x 0 := by
  rw [LmU_bilinQ, LmU_ofInt_single1]
  simp

/-- Characterization of the dual lattice of `mU`: vectors with coordinates in `(1/m)ℤ`. -/
lemma mem_dualLattice_LmU_iff (m : ℕ) [NeZero m] (x : Fin 2 → ℚ) :
    x ∈ (LmU m).dualLattice ↔
      ∃ a b : ℤ, x 0 = (a : ℚ) / m ∧ x 1 = (b : ℚ) / m := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := hx (Pi.single 1 (1 : ℤ))
    obtain ⟨b, hb⟩ := hx (Pi.single 0 (1 : ℤ))
    have ha' := ha.symm.trans (LmU_bilinQ_ofInt_single1 m x)
    have hb' := hb.symm.trans (LmU_bilinQ_ofInt_single0 m x)
    have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    refine ⟨a, b, ?_, ?_⟩
    · rw [eq_div_iff hmq]
      simpa [mul_comm] using ha'.symm
    · rw [eq_div_iff hmq]
      simpa [mul_comm] using hb'.symm
  · rintro ⟨a, b, h0, h1⟩ y
    refine ⟨a * (y 1) + b * (y 0), ?_⟩
    rw [LmU_bilinQ]
    simp only [AutLiftCore.EvenLattice.ofInt_apply]
    rw [h0, h1]
    have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp

/-! ## The isometry `A_{mU} ≃ H_m` -/

/-- `m x_0 ∈ ℤ` extracted from a dual vector. -/
noncomputable def dualK0 (m : ℕ) [NeZero m] (x : (LmU m).dualLattice) : ℤ :=
  Classical.choose (x.2 (Pi.single 1 (1 : ℤ)))

/-- `m x_1 ∈ ℤ` extracted from a dual vector. -/
noncomputable def dualK1 (m : ℕ) [NeZero m] (x : (LmU m).dualLattice) : ℤ :=
  Classical.choose (x.2 (Pi.single 0 (1 : ℤ)))

lemma dualK0_spec (m : ℕ) [NeZero m] (x : (LmU m).dualLattice) :
    (dualK0 m x : ℚ) = (m : ℚ) * x.1 0 :=
  (Classical.choose_spec (x.2 (Pi.single 1 (1 : ℤ)))).symm.trans
    (LmU_bilinQ_ofInt_single1 m x.1)

lemma dualK1_spec (m : ℕ) [NeZero m] (x : (LmU m).dualLattice) :
    (dualK1 m x : ℚ) = (m : ℚ) * x.1 1 :=
  (Classical.choose_spec (x.2 (Pi.single 0 (1 : ℤ)))).symm.trans
    (LmU_bilinQ_ofInt_single0 m x.1)

lemma dualK0_add (m : ℕ) [NeZero m] (x y : (LmU m).dualLattice) :
    dualK0 m (x + y) = dualK0 m x + dualK0 m y := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, dualK0_spec, dualK0_spec, dualK0_spec]
  change (m : ℚ) * (x.1 0 + y.1 0) = (m : ℚ) * x.1 0 + (m : ℚ) * y.1 0
  rw [mul_add]

lemma dualK1_add (m : ℕ) [NeZero m] (x y : (LmU m).dualLattice) :
    dualK1 m (x + y) = dualK1 m x + dualK1 m y := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, dualK1_spec, dualK1_spec, dualK1_spec]
  change (m : ℚ) * (x.1 1 + y.1 1) = (m : ℚ) * x.1 1 + (m : ℚ) * y.1 1
  rw [mul_add]

lemma dualK0_zero (m : ℕ) [NeZero m] : dualK0 m 0 = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [dualK0_spec]
  simp

lemma dualK1_zero (m : ℕ) [NeZero m] : dualK1 m 0 = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [dualK1_spec]
  simp

/-- The map `L^∨ → H_m`, `x ↦ (m x_0, m x_1) mod m`. -/
noncomputable def dualToH (m : ℕ) [NeZero m] : (LmU m).dualLattice →+ Hm m where
  toFun x := ((dualK0 m x : ZMod m), (dualK1 m x : ZMod m))
  map_zero' := by
    apply Prod.ext
    · change ((dualK0 m 0 : ℤ) : ZMod m) = 0
      rw [dualK0_zero]; simp
    · change ((dualK1 m 0 : ℤ) : ZMod m) = 0
      rw [dualK1_zero]; simp
  map_add' := by
    intro x y
    apply Prod.ext
    · change ((dualK0 m (x + y) : ℤ) : ZMod m)
        = ((dualK0 m x : ℤ) : ZMod m) + ((dualK0 m y : ℤ) : ZMod m)
      rw [dualK0_add, Int.cast_add]
    · change ((dualK1 m (x + y) : ℤ) : ZMod m)
        = ((dualK1 m x : ℤ) : ZMod m) + ((dualK1 m y : ℤ) : ZMod m)
      rw [dualK1_add, Int.cast_add]

lemma dualToH_eq_zero_of_mem_intSubgroup (m : ℕ) [NeZero m]
    (x : (LmU m).dualLattice) (hx : x ∈ (LmU m).intSubgroup) :
    dualToH m x = 0 := by
  rw [AutLiftCore.EvenLattice.mem_intSubgroup_iff,
    AutLiftCore.EvenLattice.mem_intLattice_iff] at hx
  obtain ⟨v, hv⟩ := hx
  have h0 : dualK0 m x = (m : ℤ) * v 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [dualK0_spec, hv]
    simp [AutLiftCore.EvenLattice.ofInt_apply]
  have h1 : dualK1 m x = (m : ℤ) * v 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [dualK1_spec, hv]
    simp [AutLiftCore.EvenLattice.ofInt_apply]
  apply Prod.ext
  · change ((dualK0 m x : ℤ) : ZMod m) = 0
    rw [h0]; simp
  · change ((dualK1 m x : ℤ) : ZMod m) = 0
    rw [h1]; simp

/-- The additive map `A_{mU} → H_m`. -/
noncomputable def AToH (m : ℕ) [NeZero m] : (LmU m).A →+ Hm m :=
  QuotientAddGroup.lift (LmU m).intSubgroup (dualToH m)
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      exact dualToH_eq_zero_of_mem_intSubgroup m x hx)

lemma AToH_mkA (m : ℕ) [NeZero m] (x : (LmU m).dualLattice) :
    AToH m ((LmU m).mkA x) = dualToH m x := rfl

lemma AToH_surjective (m : ℕ) [NeZero m] : Function.Surjective (AToH m) := by
  rintro ⟨x, y⟩
  let w : (LmU m).dualLattice :=
    ⟨![(x.val : ℚ) / m, (y.val : ℚ) / m], by
      exact (mem_dualLattice_LmU_iff m _).mpr ⟨x.val, y.val, rfl, rfl⟩⟩
  refine ⟨(LmU m).mkA w, ?_⟩
  rw [AToH_mkA]
  apply Prod.ext
  · change ((dualK0 m w : ℤ) : ZMod m) = x
    have hk : dualK0 m w = x.val := by
      apply Int.cast_injective (α := ℚ)
      rw [dualK0_spec]
      change (m : ℚ) * ((x.val : ℚ) / m) = (x.val : ℚ)
      have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      field_simp
    rw [hk]
    simpa using (ZMod.natCast_zmod_val x)
  · change ((dualK1 m w : ℤ) : ZMod m) = y
    have hk : dualK1 m w = y.val := by
      apply Int.cast_injective (α := ℚ)
      rw [dualK1_spec]
      change (m : ℚ) * ((y.val : ℚ) / m) = (y.val : ℚ)
      have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      field_simp
    rw [hk]
    simpa using (ZMod.natCast_zmod_val y)

lemma AToH_eq_zero_iff (m : ℕ) [NeZero m] (a : (LmU m).A) :
    AToH m a = 0 ↔ a = 0 := by
  constructor
  · intro h
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      change AToH m ((LmU m).mkA x) = 0 at h
      rw [AToH_mkA] at h
      have h0 : ((dualK0 m x : ℤ) : ZMod m) = 0 := by
        simpa [dualToH] using congrArg Prod.fst h
      have h1 : ((dualK1 m x : ℤ) : ZMod m) = 0 := by
        simpa [dualToH] using congrArg Prod.snd h
      have hd0 : (m : ℤ) ∣ dualK0 m x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0
      have hd1 : (m : ℤ) ∣ dualK1 m x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h1
      obtain ⟨r, hr⟩ := hd0
      obtain ⟨s, hs⟩ := hd1
      change (QuotientAddGroup.mk x : (LmU m).A) = 0
      rw [QuotientAddGroup.eq_zero_iff,
        AutLiftCore.EvenLattice.mem_intSubgroup_iff,
        AutLiftCore.EvenLattice.mem_intLattice_iff]
      refine ⟨![r, s], ?_⟩
      funext i
      fin_cases i
      · have hspec := dualK0_spec m x
        rw [hr] at hspec
        simp only [Int.cast_mul, Int.cast_natCast] at hspec
        have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
        have hx0 : x.1 0 = (r : ℚ) := by
          have := mul_left_cancel₀ hmq (a := (m : ℚ)) (b := (r : ℚ)) (c := x.1 0) (by
            simpa [mul_comm] using hspec)
          exact this.symm
        simpa [AutLiftCore.EvenLattice.ofInt_apply] using hx0
      · have hspec := dualK1_spec m x
        rw [hs] at hspec
        simp only [Int.cast_mul, Int.cast_natCast] at hspec
        have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
        have hx1 : x.1 1 = (s : ℚ) := by
          have := mul_left_cancel₀ hmq (a := (m : ℚ)) (b := (s : ℚ)) (c := x.1 1) (by
            simpa [mul_comm] using hspec)
          exact this.symm
        simpa [AutLiftCore.EvenLattice.ofInt_apply] using hx1
  · intro h
    rw [h, map_zero]

lemma AToH_injective (m : ℕ) [NeZero m] : Function.Injective (AToH m) := by
  intro a b h
  have h' : AToH m (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hab := (AToH_eq_zero_iff m (a - b)).mp h'
  exact sub_eq_zero.mp hab

/-- The isometry `A_{mU} ≃+ H_m`. -/
noncomputable def AToHEquiv (m : ℕ) [NeZero m] : (LmU m).A ≃+ Hm m :=
  AddEquiv.ofBijective (AToH m) ⟨AToH_injective m, AToH_surjective m⟩

lemma toQZ_intCast_mul (m : ℕ) [NeZero m] (a b : ℤ) :
    toQZ m ((a : ZMod m) * (b : ZMod m))
      = ((((a : ℚ) * (b : ℚ)) / m : ℚ) : AddCircle (1 : ℚ)) := by
  rw [toQZ_apply]
  set c : ℤ := a * b
  have hz : ((a : ZMod m) * (b : ZMod m)) = (c : ZMod m) := by
    rw [show (c : ZMod m) = ((a * b : ℤ) : ZMod m) from by simp [c]]
    push_cast
    ring
  rw [hz]
  have hval : ((((c : ZMod m).val : ℕ) : ℤ)) = c % m := by
    have := ZMod.val_intCast (n := m) c
    exact_mod_cast this
  have hdvd : (m : ℤ) ∣ (((c : ZMod m).val : ℕ) : ℤ) - c := by
    rw [hval]
    refine ⟨-(c / m), ?_⟩
    have h := Int.emod_add_mul_ediv c m
    rw [mul_neg]
    linarith
  rw [show ((((c : ZMod m).val : ℕ) : ℚ)) = (((((c : ZMod m).val : ℕ) : ℤ) : ℚ)) by push_cast; ring]
  rw [show (((a : ℚ) * (b : ℚ)) / m : ℚ) = (((c : ℚ) / m : ℚ)) by simp [c]]
  exact (addCircle_ratDiv_eq_iff_dvd (NeZero.pos m) (((c : ZMod m).val : ℕ) : ℤ) c).mpr hdvd

lemma qH_AToH (m : ℕ) [NeZero m] (a : (LmU m).A) :
    qH m (AToHEquiv m a) = (LmU m).discForm a := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change qH m (AToHEquiv m ((LmU m).mkA x)) = (LmU m).discForm ((LmU m).mkA x)
    have hk0 := dualK0_spec m x
    have hk1 := dualK1_spec m x
    have hL : (LmU m).discForm ((LmU m).mkA x) =
        ((((m : ℚ) * x.1 0 * x.1 1 : ℚ)) : AddCircle (1 : ℚ)) := by
      change ((((LmU m).bilinQ x.1 x.1 / 2 : ℚ)) : AddCircle (1 : ℚ)) =
        ((((m : ℚ) * x.1 0 * x.1 1 : ℚ)) : AddCircle (1 : ℚ))
      rw [LmU_bilinQ]
      congr 1
      ring
    rw [hL]
    have hval : AToHEquiv m ((LmU m).mkA x)
        = ((dualK0 m x : ZMod m), (dualK1 m x : ZMod m)) := by
      change AToH m ((LmU m).mkA x) = _
      rw [AToH_mkA]; rfl
    rw [hval, qH_apply, toQZ_intCast_mul]
    congr 2
    rw [hk0, hk1]
    have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    field_simp

end Thm54
end PaperB

open Matrix

namespace PaperB
namespace Thm54

/-! ## Conjugation of `QAut` by an isometry -/

noncomputable def qautEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (qA : A → PaperB.QZ) (qB : B → PaperB.QZ) (e : A ≃+ B)
    (he : ∀ a, qB (e a) = qA a) :
    PaperB.QAut qA ≃+ PaperB.QAut qB where
  toFun f := ⟨e.symm.trans (f.1.trans e), by
    intro b
    change qB (e (f.1 (e.symm b))) = qB b
    rw [he (f.1 (e.symm b)), f.2 (e.symm b)]
    simpa using (he (e.symm b)).symm⟩
  invFun g := ⟨e.trans (g.1.trans e.symm), by
    intro a
    change qA (e.symm (g.1 (e a))) = qA a
    have he' : qA (e.symm (g.1 (e a))) = qB (g.1 (e a)) := by
      simpa using (he (e.symm (g.1 (e a)))).symm
    rw [he', g.2 (e a), he a]⟩
  left_inv := by
    intro f
    apply Subtype.ext
    apply AddEquiv.ext
    intro b
    simp [AddEquiv.trans_apply]
  right_inv := by
    intro g
    apply Subtype.ext
    apply AddEquiv.ext
    intro a
    simp [AddEquiv.trans_apply]
  map_add' := by
    intro f g
    apply Subtype.ext
    apply AddEquiv.ext
    intro b
    simp [AddAut.add_apply, AddEquiv.trans_apply]

/-! ## Matrix form of `O(mU)` -/

lemma LmU_matrix_eq (m : ℕ) [NeZero m] (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Mᵀ * (LmU m).G * M =
      !![ (m : ℤ) * (2 * (M 0 0 * M 1 0)),
            (m : ℤ) * (M 0 0 * M 1 1 + M 0 1 * M 1 0);
           (m : ℤ) * (M 0 0 * M 1 1 + M 0 1 * M 1 0),
            (m : ℤ) * (2 * (M 0 1 * M 1 1)) ] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply] <;> ring

lemma LmU_mat_classify (m : ℕ) [NeZero m] (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : Mᵀ * (LmU m).G * M = (LmU m).G) :
    M = 1 ∨ M = -1 ∨ M = !![0, 1; 1, 0] ∨ M = -!![0, 1; 1, 0] := by
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hMeq := hM
  rw [LmU_matrix_eq] at hMeq
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) hMeq
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hMeq
  have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 1 1) hMeq
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    LmU, Matrix.of_apply] at h00 h01 h11
  have hac : M 0 0 * M 1 0 = 0 := by
    rcases mul_eq_zero.mp h00 with hm | h2
    · exact absurd hm hmz
    · omega
  have hbd : M 0 1 * M 1 1 = 0 := by
    rcases mul_eq_zero.mp h11 with hm | h2
    · exact absurd hm hmz
    · omega
  have hab : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := by
    have h' : (m : ℤ) * (M 0 0 * M 1 1 + M 0 1 * M 1 0) = (m : ℤ) * 1 := by
      simpa using h01
    exact mul_left_cancel₀ hmz h'
  rcases mul_eq_zero.mp hac with ha | hc
  · have hbc : M 0 1 * M 1 0 = 1 := by
      rw [ha, zero_mul, zero_add] at hab
      exact hab
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hbc with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
    · have hd : M 1 1 = 0 := by
        have := hbd; rw [hb] at this; simpa using this
      right; right; left
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hb, hc', hd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
    · have hd : M 1 1 = 0 := by
        have := hbd; rw [hb] at this; simpa using this
      right; right; right
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hb, hc', hd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.neg_apply]
  · have had : M 0 0 * M 1 1 = 1 := by
      rw [hc, mul_zero, add_zero] at hab
      exact hab
    have hb : M 0 1 = 0 := by
      have := hbd
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha', hd'⟩ | ⟨ha', hd'⟩
      · rw [hd'] at this; simpa using this
      · rw [hd', mul_neg_one] at this; simpa using this
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha', hd'⟩ | ⟨ha', hd'⟩
    · left
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hc, ha', hd', hb, Matrix.one_apply]
    · right; left
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hc, ha', hd', hb, Matrix.neg_apply, Matrix.one_apply]

lemma swapMat_gram (m : ℕ) [NeZero m] :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (LmU m).G * !![0, 1; 1, 0]
      = (LmU m).G := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply]

/-- The coordinate swap `swap ∈ O(mU)`. -/
noncomputable def swapL (m : ℕ) [NeZero m] : AutLiftCore.EvenLattice.OL (LmU m) :=
  Classical.choose
    (AutLiftCore.EvenLattice.exists_OL_of_matrix (LmU m) !![0, 1; 1, 0] (swapMat_gram m))

lemma autMatrix_swapL (m : ℕ) [NeZero m] :
    (LmU m).autMatrix (swapL m).1 = !![0, 1; 1, 0] :=
  Classical.choose_spec
    (AutLiftCore.EvenLattice.exists_OL_of_matrix (LmU m) !![0, 1; 1, 0] (swapMat_gram m))

/-- The element `-swap ∈ O(mU)`, i.e. `(-I) + swap` in additive notation. -/
noncomputable def negSwapL (m : ℕ) [NeZero m] : AutLiftCore.EvenLattice.OL (LmU m) :=
  (LmU m).negI + swapL m

lemma autMatrix_negI (m : ℕ) [NeZero m] :
    (LmU m).autMatrix (LmU m).negI.1 = -1 := by
  simpa [AutLiftCore.EvenLattice.negI] using (LmU m).autMatrix_negAut

lemma autMatrix_negSwapL (m : ℕ) [NeZero m] :
    (LmU m).autMatrix (negSwapL m).1 = -!![0, 1; 1, 0] := by
  unfold negSwapL
  change (LmU m).autMatrix ((LmU m).negI.1 + (swapL m).1) = -!![0, 1; 1, 0]
  rw [AutLiftCore.EvenLattice.autMatrix_add, autMatrix_negI, autMatrix_swapL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The classification of `O(mU)`: exactly the four elements `±I, ±swap`. -/
lemma OL_LmU_classify (m : ℕ) [NeZero m] (e : AutLiftCore.EvenLattice.OL (LmU m)) :
    e = 0 ∨ e = (LmU m).negI ∨ e = swapL m ∨ e = negSwapL m := by
  have hM := (AutLiftCore.EvenLattice.mem_OL_iff (LmU m) e.1).mp e.2
  rcases LmU_mat_classify m _ hM with h | h | h | h
  · left
    apply Subtype.ext
    apply (LmU m).autMatrix_injective
    change (LmU m).autMatrix e.1 = (LmU m).autMatrix (0 : AddAut (LmU m).LZ)
    rw [h, AutLiftCore.EvenLattice.autMatrix_zero]
  · right; left
    apply Subtype.ext
    apply (LmU m).autMatrix_injective
    rw [h, autMatrix_negI]
  · right; right; left
    apply Subtype.ext
    apply (LmU m).autMatrix_injective
    rw [h, autMatrix_swapL]
  · right; right; right
    apply Subtype.ext
    apply (LmU m).autMatrix_injective
    rw [h, autMatrix_negSwapL]

lemma OL_LmU_sq_zero (m : ℕ) [NeZero m] (e : AutLiftCore.EvenLattice.OL (LmU m)) :
    e + e = 0 := by
  apply Subtype.ext
  change (e.1 + e.1) = (0 : AddAut (LmU m).LZ)
  apply (LmU m).autMatrix_injective
  rw [AutLiftCore.EvenLattice.autMatrix_add, AutLiftCore.EvenLattice.autMatrix_zero]
  have hM := (AutLiftCore.EvenLattice.mem_OL_iff (LmU m) e.1).mp e.2
  rcases LmU_mat_classify m _ hM with h | h | h | h <;> rw [h]
  · simp
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

lemma OL_LmU_add_comm (m : ℕ) [NeZero m]
    (e f : AutLiftCore.EvenLattice.OL (LmU m)) : e + f = f + e := by
  apply Subtype.ext
  change e.1 + f.1 = f.1 + e.1
  apply (LmU m).autMatrix_injective
  rw [AutLiftCore.EvenLattice.autMatrix_add, AutLiftCore.EvenLattice.autMatrix_add]
  have he := (AutLiftCore.EvenLattice.mem_OL_iff (LmU m) e.1).mp e.2
  have hf := (AutLiftCore.EvenLattice.mem_OL_iff (LmU m) f.1).mp f.2
  rcases LmU_mat_classify m _ he with he1 | he1 | he1 | he1 <;>
  rcases LmU_mat_classify m _ hf with hf1 | hf1 | hf1 | hf1 <;>
  rw [he1, hf1]
  all_goals
    try simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    try (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons])

/-! ## The analogous elements of `Q = Aut(H_m, q)` -/

/-- `-I ∈ QH m`. -/
noncomputable def negH (m : ℕ) [NeZero m] : QH m :=
  ⟨PaperB.negAut (Hm m), PaperB.neg_mem_QAut (isQuadQZ_qH m)⟩

/-- The coordinate swap `(x,y) ↦ (y,x)` lies in `QH m`. -/
noncomputable def swapH (m : ℕ) [NeZero m] : QH m :=
  ⟨{ toFun := fun x => (x.2, x.1)
     invFun := fun x => (x.2, x.1)
     left_inv := by intro x; cases x; rfl
     right_inv := by intro x; cases x; rfl
     map_add' := by intro x y; ext <;> simp [add_comm] },
   by
     intro x
     simp only [qH_apply]
     change toQZ m (x.2 * x.1) = toQZ m (x.1 * x.2)
     rw [mul_comm]⟩

/-- `-swap ∈ QH m`. -/
noncomputable def negSwapH (m : ℕ) [NeZero m] : QH m := negH m + swapH m

@[simp] lemma negH_apply (m : ℕ) [NeZero m] (x : Hm m) :
    (negH m : AddAut (Hm m)) x = -x := rfl

@[simp] lemma swapH_apply (m : ℕ) [NeZero m] (x y : ZMod m) :
    (swapH m : AddAut (Hm m)) (x, y) = (y, x) := rfl

@[simp] lemma negSwapH_apply (m : ℕ) [NeZero m] (x y : ZMod m) :
    (negSwapH m : AddAut (Hm m)) (x, y) = (-y, -x) := by
  simp [negSwapH, AddAut.add_apply]

end Thm54
end PaperB

namespace PaperB
namespace Thm54

theorem card_QH (m : ℕ) [NeZero m] :
    Fintype.card (QH m) = 2 ^ m.primeFactors.card * Nat.totient m := by
  rw [card_QH_eq_card_Sol, card_Sol_eq]

@[simp] lemma QH_zero_apply (m : ℕ) [NeZero m] (x : Hm m) :
    ((0 : QH m) : AddAut (Hm m)) x = x := rfl

/-! ## The map `π_H : O(mU) → QH m` and its image -/

noncomputable def piHEquiv (m : ℕ) [NeZero m] :
    PaperB.QAut (LmU m).discForm ≃+ QH m :=
  qautEquiv (LmU m).discForm (qH m) (AToHEquiv m) (qH_AToH m)

noncomputable def piH (m : ℕ) [NeZero m] :
    AutLiftCore.EvenLattice.OL (LmU m) →+ QH m :=
  (piHEquiv m).toAddMonoidHom.comp (LmU m).pi

lemma piH_AToH_mkA (m : ℕ) [NeZero m] (e : AutLiftCore.EvenLattice.OL (LmU m))
    (w : (LmU m).dualLattice) :
    ((piH m e : QH m) : AddAut (Hm m)) (AToHEquiv m ((LmU m).mkA w))
      = AToHEquiv m ((LmU m).mkA ((LmU m).dualMap e.1 e.2 w)) := by
  change AToHEquiv m (((LmU m).pi e).1
    ((AToHEquiv m).symm (AToHEquiv m ((LmU m).mkA w)))) = _
  rw [(AToHEquiv m).symm_apply_apply]
  change AToHEquiv m ((LmU m).discAut e ((LmU m).mkA w)) = _
  rw [(LmU m).discAut_mkA]

lemma piH_negI (m : ℕ) [NeZero m] :
    piH m (LmU m).negI = negH m := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro h
  change AToHEquiv m (((LmU m).pi (LmU m).negI).1 ((AToHEquiv m).symm h)) = -h
  rw [(LmU m).pi_negI]
  change AToHEquiv m (-((AToHEquiv m).symm h)) = -h
  rw [map_neg]
  exact congrArg Neg.neg ((AToHEquiv m).apply_symm_apply h)

lemma autQ_swapL (m : ℕ) [NeZero m] (x : (LmU m).VQ) :
    (LmU m).autQ (swapL m).1 x = ![x 1, x 0] := by
  rw [AutLiftCore.EvenLattice.autQ_apply]
  have hM : (LmU m).autMatrixQ (swapL m).1 = !![0, 1; 1, 0] := by
    unfold AutLiftCore.EvenLattice.autMatrixQ
    rw [autMatrix_swapL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [hM]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma dualMap_swapL_apply (m : ℕ) [NeZero m] (w : (LmU m).dualLattice) :
    ((LmU m).dualMap (swapL m).1 (swapL m).2 w).1 = ![w.1 1, w.1 0] := by
  change (LmU m).autQ (swapL m).1 w.1 = _
  exact autQ_swapL m w.1

lemma dualK0_dualMap_swapL (m : ℕ) [NeZero m] (w : (LmU m).dualLattice) :
    dualK0 m ((LmU m).dualMap (swapL m).1 (swapL m).2 w) = dualK1 m w := by
  apply Int.cast_injective (α := ℚ)
  rw [dualK0_spec, dualMap_swapL_apply, dualK1_spec]
  simp

lemma dualK1_dualMap_swapL (m : ℕ) [NeZero m] (w : (LmU m).dualLattice) :
    dualK1 m ((LmU m).dualMap (swapL m).1 (swapL m).2 w) = dualK0 m w := by
  apply Int.cast_injective (α := ℚ)
  rw [dualK1_spec, dualMap_swapL_apply, dualK0_spec]
  simp

lemma piH_swapL (m : ℕ) [NeZero m] :
    piH m (swapL m) = swapH m := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro h
  obtain ⟨a, rfl⟩ := AToH_surjective m h
  induction a using QuotientAddGroup.induction_on with
  | H w =>
    change ((piH m (swapL m) : QH m) : AddAut (Hm m)) (AToHEquiv m ((LmU m).mkA w))
      = ((swapH m : QH m) : AddAut (Hm m)) (AToHEquiv m ((LmU m).mkA w))
    rw [piH_AToH_mkA]
    have hL : AToHEquiv m ((LmU m).mkA
        ((LmU m).dualMap (swapL m).1 (swapL m).2 w))
        = ((dualK0 m ((LmU m).dualMap (swapL m).1 (swapL m).2 w) : ZMod m),
           (dualK1 m ((LmU m).dualMap (swapL m).1 (swapL m).2 w) : ZMod m)) := by
      change AToH m ((LmU m).mkA _) = _
      rw [AToH_mkA]; rfl
    have hR : (swapH m : AddAut (Hm m)) (AToHEquiv m ((LmU m).mkA w))
        = ((dualK1 m w : ZMod m), (dualK0 m w : ZMod m)) := by
      have hw : AToHEquiv m ((LmU m).mkA w)
          = ((dualK0 m w : ZMod m), (dualK1 m w : ZMod m)) := by
        change AToH m ((LmU m).mkA w) = _
        rw [AToH_mkA]; rfl
      rw [hw, swapH_apply]
    rw [hL, hR, dualK0_dualMap_swapL, dualK1_dualMap_swapL]

lemma piH_negSwapL (m : ℕ) [NeZero m] :
    piH m (negSwapL m) = negSwapH m := by
  rw [negSwapL, map_add, piH_negI, piH_swapL, negSwapH]

/-- The image of `O(mU)` in `Q = Aut(H_m, q)` as a finset. -/
noncomputable def imageFinset (m : ℕ) [NeZero m] : Finset (QH m) := by
  classical
  exact {0, negH m, swapH m, negSwapH m}

lemma range_piH_mem_iff (m : ℕ) [NeZero m] (x : QH m) :
    x ∈ AddMonoidHom.range (piH m) ↔ x ∈ imageFinset m := by
  constructor
  · intro hx
    simp only [AddMonoidHom.mem_range] at hx
    obtain ⟨e, rfl⟩ := hx
    rcases OL_LmU_classify m e with rfl | rfl | rfl | rfl <;>
      simp [imageFinset, piH_negI, piH_swapL, piH_negSwapL]
  · intro hx
    simp only [imageFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨(LmU m).negI, piH_negI m⟩
    · exact ⟨swapL m, piH_swapL m⟩
    · exact ⟨negSwapL m, piH_negSwapL m⟩

noncomputable instance instFintypeRange {G H : Type*} [AddGroup G] [AddGroup H] [Fintype H]
    (f : G →+ H) : Fintype (AddMonoidHom.range f) := by
  classical
  exact Subtype.fintype _

lemma card_range_eq_of_finset {G H : Type*} [AddGroup G] [AddGroup H] [Fintype H]
    (f : G →+ H) (S : Finset H) (hS : ∀ y, y ∈ AddMonoidHom.range f ↔ y ∈ S) :
    Fintype.card (AddMonoidHom.range f) = S.card := by
  classical
  let e : AddMonoidHom.range f ≃ {x : H // x ∈ S} :=
    { toFun := fun x => ⟨x.1, (hS x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hS y.1).mpr y.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl }
  calc Fintype.card (AddMonoidHom.range f)
      = Fintype.card {x : H // x ∈ S} := Fintype.card_congr e
    _ = S.card := Fintype.card_coe S

lemma card_range_piH (m : ℕ) [NeZero m] :
    Fintype.card (AddMonoidHom.range (piH m)) = (imageFinset m).card :=
  card_range_eq_of_finset (piH m) (imageFinset m) (range_piH_mem_iff m)

/-! ## Cardinality of the image -/

lemma zmod_one_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro h
  have hm1 : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
  have := Nat.le_of_dvd (by norm_num) hm1
  omega

lemma zmod_neg_one_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (-1 : ZMod m) ≠ 0 := by
  intro h
  apply zmod_one_ne_zero_of_two_le hm
  simpa using congrArg Neg.neg h

lemma zmod_neg_one_ne_one_of_three_le {m : ℕ} (hm : 3 ≤ m) : (-1 : ZMod m) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    calc (2 : ZMod m) = 1 + 1 := by norm_num
      _ = (-1) + 1 := by rw [h]
      _ = 0 := by simp
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h2)
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma qh_ne_of_apply_ne {m : ℕ} [NeZero m] {e f : QH m} {x : Hm m}
    (h : (e : AddAut (Hm m)) x ≠ (f : AddAut (Hm m)) x) : e ≠ f :=
  fun he => h (by rw [he])

lemma negH_two : negH 2 = 0 := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  obtain ⟨a, b⟩ := x
  change -(a, b) = (a, b)
  ext <;> fin_cases a <;> fin_cases b <;> decide

lemma swapH_two_ne_zero : swapH 2 ≠ 0 := by
  intro h
  have h1 : (1 : ZMod 2) ≠ 0 := zmod_one_ne_zero_of_two_le (by norm_num)
  have h' : ((swapH 2 : QH 2) : AddAut (Hm 2)) ((1 : ZMod 2), (0 : ZMod 2))
      = ((0 : QH 2) : AddAut (Hm 2)) ((1 : ZMod 2), (0 : ZMod 2)) := by rw [h]
  simp only [swapH_apply, QH_zero_apply] at h'
  have h2 := congrArg Prod.fst h'
  simp only [Prod.fst_zero] at h2
  exact h1 h2.symm

lemma imageFinset_two : imageFinset 2 = {0, swapH 2} := by
  unfold imageFinset
  have hneg : negH 2 = 0 := negH_two
  have hnegswap : negSwapH 2 = swapH 2 := by
    rw [negSwapH, hneg, zero_add]
  rw [hneg, hnegswap]
  ext x
  simp [Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_comm]

lemma imageFinset_two_card : (imageFinset 2).card = 2 := by
  rw [imageFinset_two]
  exact Finset.card_pair swapH_two_ne_zero.symm

lemma imageFinset_three_le_card (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (imageFinset m).card = 4 := by
  have hm2 : 2 ≤ m := by omega
  have h1 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero_of_two_le hm2
  have hm1 : (-1 : ZMod m) ≠ 0 := zmod_neg_one_ne_zero_of_two_le hm2
  have hnm : (-1 : ZMod m) ≠ 1 := zmod_neg_one_ne_one_of_three_le hm
  have h0neg : (0 : QH m) ≠ negH m := by
    intro h
    have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
    simp only [QH_zero_apply, negH_apply] at h'
    exact hnm (Prod.ext_iff.mp h').1.symm
  have h0swap : (0 : QH m) ≠ swapH m := by
    intro h
    have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
    simp only [QH_zero_apply, swapH_apply] at h'
    exact h1 (Prod.ext_iff.mp h').1
  have h0negswap : (0 : QH m) ≠ negSwapH m := by
    intro h
    have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
    simp only [QH_zero_apply, negSwapH_apply] at h'
    exact h1 (by simpa using (Prod.ext_iff.mp h').1)
  have hneg_swap : negH m ≠ swapH m := by
    intro h
    have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
    simp only [negH_apply, swapH_apply] at h'
    exact hm1 (Prod.ext_iff.mp h').1
  have hneg_negswap : negH m ≠ negSwapH m := by
    intro h
    have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
    simp only [negH_apply, negSwapH_apply] at h'
    exact hm1 (by simpa using (Prod.ext_iff.mp h').1)
  have hswap_negswap : swapH m ≠ negSwapH m := by
    intro h
    have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
    simp only [swapH_apply, negSwapH_apply] at h'
    exact hnm (by simpa using (Prod.ext_iff.mp h').2.symm)
  unfold imageFinset
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp_all

lemma imageFinset_one : imageFinset 1 = {0} := by
  unfold imageFinset
  haveI : Subsingleton (QH 1) := by
    constructor
    intro a b
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    exact Subsingleton.elim _ _
  have hsub : ∀ a b : QH 1, a = b := fun a b => Subsingleton.elim a b
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _; exact hsub x 0
  · intro _; left; exact hsub x 0

lemma imageFinset_one_card : (imageFinset 1).card = 1 := by
  rw [imageFinset_one, Finset.card_singleton]

/-- The order of the image of `O(L)` in `Q` is `1` for `m=1`, `2` for `m=2`
and `4` for `m ≥ 3`. -/
theorem image_card (m : ℕ) [NeZero m] :
    (imageFinset m).card = if m = 1 then 1 else if m = 2 then 2 else 4 := by
  have hm0 : m ≠ 0 := NeZero.ne m
  by_cases h1 : m = 1
  · subst m; simp [imageFinset_one_card]
  · by_cases h2 : m = 2
    · subst m; simp [imageFinset_two_card]
    · have hm3 : 3 ≤ m := by omega
      simp [h1, h2, imageFinset_three_le_card m hm3]

theorem card_range_piH_eq (m : ℕ) [NeZero m] :
    Fintype.card (AddMonoidHom.range (piH m)) =
      if m = 1 then 1 else if m = 2 then 2 else 4 := by
  rw [card_range_piH, image_card]

/-! ## `|Q| ≥ m` -/

lemma two_mul_totient_prime_pow_ge {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    p ^ a ≤ 2 * Nat.totient (p ^ a) := by
  rw [Nat.totient_prime_pow hp ha]
  have hp2 : 2 ≤ p := hp.two_le
  calc p ^ a = p ^ (a - 1) * p := by
        rw [← pow_succ, show a - 1 + 1 = a by omega]
    _ ≤ p ^ (a - 1) * (2 * (p - 1)) := by
        apply Nat.mul_le_mul_left
        omega
    _ = 2 * (p ^ (a - 1) * (p - 1)) := by ring

lemma card_QH_formula_prod (m : ℕ) [NeZero m] :
    2 ^ m.primeFactors.card * Nat.totient m
      = ∏ p ∈ m.primeFactors, (2 * Nat.totient (p ^ m.factorization p)) := by
  have hm : m ≠ 0 := NeZero.ne m
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [Nat.totient_eq_prod_factorization hm, Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpos : 0 < m.factorization p := (hpp.dvd_iff_one_le_factorization hm).mp hdvd
  exact (Nat.totient_prime_pow hpp hpos).symm

lemma card_QH_ge (m : ℕ) [NeZero m] : m ≤ Fintype.card (QH m) := by
  have hm : m ≠ 0 := NeZero.ne m
  rw [card_QH, card_QH_formula_prod]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  apply Finset.prod_le_prod
  · intro p hp
    exact Nat.zero_le _
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < m.factorization p := (hpp.dvd_iff_one_le_factorization hm).mp hdvd
    exact two_mul_totient_prime_pow_ge hpp hpos

/-! ## Values of `|Q|` for `m = 1, 2, 3, 4` -/

lemma card_QH_one : Fintype.card (QH 1) = 1 := by
  rw [card_QH]
  simp

lemma card_QH_two : Fintype.card (QH 2) = 2 := by
  rw [card_QH, Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton, pow_one,
    Nat.totient_two, mul_one]

lemma card_QH_three : Fintype.card (QH 3) = 4 := by
  have h3 : Nat.Prime 3 := by norm_num
  rw [card_QH, h3.primeFactors, Finset.card_singleton, pow_one, Nat.totient_prime h3]

lemma card_QH_four : Fintype.card (QH 4) = 4 := by
  rw [card_QH]
  have hp : (4 : ℕ).primeFactors = {2} := by
    simpa using Nat.primeFactors_prime_pow (p := 2) (k := 2) (by norm_num) Nat.prime_two
  rw [hp, Finset.card_singleton, pow_one]
  change 2 * Nat.totient (2 ^ 2) = 4
  rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]
  norm_num

/-! ## Surjectivity criterion -/

lemma surjective_of_card_range_eq {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype H] (f : G →+ H)
    (h : Fintype.card (AddMonoidHom.range f) = Fintype.card H) :
    Function.Surjective f := by
  have hg : Function.Bijective (fun x : AddMonoidHom.range f => (x : H)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨Subtype.val_injective, h⟩
  intro x
  obtain ⟨y, hy⟩ := hg.2 x
  have hy2 := y.2
  rw [AddMonoidHom.mem_range] at hy2
  obtain ⟨g, hg'⟩ := hy2
  exact ⟨g, hg'.trans hy⟩

theorem piH_surjective_iff (m : ℕ) [NeZero m] :
    Function.Surjective (piH m) ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  constructor
  · intro hsurj
    by_contra hne
    push_neg at hne
    have hm0 : m ≠ 0 := NeZero.ne m
    have hm1 : m ≠ 1 := hne.1
    have hm2 : m ≠ 2 := hne.2.1
    have hm3' : m ≠ 3 := hne.2.2.1
    have hm4 : m ≠ 4 := hne.2.2.2
    have hm3 : 3 ≤ m := by omega
    have hm5 : 5 ≤ m := by omega
    have huniv : imageFinset m = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      rw [← range_piH_mem_iff m x]
      exact hsurj x
    have hcard := congrArg Finset.card huniv
    rw [imageFinset_three_le_card m hm3, Finset.card_univ] at hcard
    have hge := card_QH_ge m
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · apply surjective_of_card_range_eq
      rw [card_range_piH_eq, card_QH_one]
      simp
    · apply surjective_of_card_range_eq
      rw [card_range_piH_eq, card_QH_two]
      simp
    · apply surjective_of_card_range_eq
      rw [card_range_piH_eq, card_QH_three]
      simp
    · apply surjective_of_card_range_eq
      rw [card_range_piH_eq, card_QH_four]
      simp

/-! ## Index of the image -/

theorem index_range_piH (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (AddMonoidHom.range (piH m)).index * 4
      = 2 ^ m.primeFactors.card * Nat.totient m := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hcard : Fintype.card (AddMonoidHom.range (piH m)) = 4 := by
    rw [card_range_piH_eq]
    have hm1 : m ≠ 1 := by omega
    have hm2 : m ≠ 2 := by omega
    simp [hm1, hm2]
  have hindex := AddSubgroup.index_mul_card (AddMonoidHom.range (piH m))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, card_QH] at hindex
  exact hindex

end Thm54
end PaperB

namespace PaperB
namespace Thm54

/-! ## `O(mU)` is finite of order 4 -/

noncomputable def enumOL (m : ℕ) [NeZero m] : Fin 4 → AutLiftCore.EvenLattice.OL (LmU m)
  | i => match i.val with
    | 0 => 0
    | 1 => (LmU m).negI
    | 2 => swapL m
    | _ => negSwapL m

lemma enumOL_surjective (m : ℕ) [NeZero m] : Function.Surjective (enumOL m) := by
  intro e
  rcases OL_LmU_classify m e with h | h | h | h
  · exact ⟨⟨0, by decide⟩, by rw [h]; rfl⟩
  · exact ⟨⟨1, by decide⟩, by rw [h]; rfl⟩
  · exact ⟨⟨2, by decide⟩, by rw [h]; rfl⟩
  · exact ⟨⟨3, by decide⟩, by rw [h]; rfl⟩

noncomputable instance instFintypeOL (m : ℕ) [NeZero m] :
    Fintype (AutLiftCore.EvenLattice.OL (LmU m)) := by
  classical
  exact Fintype.ofSurjective (enumOL m) (enumOL_surjective m)

/-! ## Some lemmas on `QH m` -/

lemma negH_ne_zero_of_three_le (m : ℕ) [NeZero m] (hm : 3 ≤ m) : negH m ≠ 0 := by
  intro h
  have hm2 : 2 ≤ m := by omega
  have hnm : (-1 : ZMod m) ≠ 1 := zmod_neg_one_ne_one_of_three_le hm
  have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
  simp only [negH_apply, QH_zero_apply] at h'
  exact hnm (Prod.ext_iff.mp h').1

lemma swapH_ne_zero_of_two_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) : swapH m ≠ 0 := by
  intro h
  have h1 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero_of_two_le hm
  have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
  simp only [swapH_apply, QH_zero_apply] at h'
  exact h1 (Prod.ext_iff.mp h').1.symm

lemma negSwapH_ne_zero_of_two_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) : negSwapH m ≠ 0 := by
  intro h
  have h1 : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero_of_two_le hm
  have h' := congrArg (fun g : QH m => ((g : AddAut (Hm m)) ((1 : ZMod m), (0 : ZMod m)))) h
  simp only [negSwapH_apply, QH_zero_apply] at h'
  exact h1 (by simpa using (Prod.ext_iff.mp h').1.symm)

lemma swapH_add_self (m : ℕ) [NeZero m] : swapH m + swapH m = 0 := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  change ((swapH m : QH m) : AddAut (Hm m))
    (((swapH m : QH m) : AddAut (Hm m)) x) = x
  obtain ⟨a, b⟩ := x
  simp only [swapH_apply]

lemma negSwapH_two : negSwapH 2 = swapH 2 := by
  rw [negSwapH, negH_two, zero_add]

lemma swapL_two_ne_negSwapL_two : swapL 2 ≠ negSwapL 2 := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU 2) =>
    (LmU 2).autMatrix e.1) h
  rw [autMatrix_swapL, autMatrix_negSwapL] at hM
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hM
  simp [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h01

lemma QH_two_eq_zero_or_eq_swapH (x : QH 2) : x = 0 ∨ x = swapH 2 := by
  classical
  have hcard : Fintype.card (QH 2) = 2 := card_QH_two
  have hpair : ({0, swapH 2} : Finset (QH 2)).card = 2 :=
    Finset.card_pair swapH_two_ne_zero.symm
  have hsub : ({0, swapH 2} : Finset (QH 2)) ⊆ Finset.univ := Finset.subset_univ _
  have heq : (Finset.univ : Finset (QH 2)) = {0, swapH 2} := by
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, hcard, hpair])).symm
  have hx := Finset.mem_univ x
  rw [heq] at hx
  simpa using hx

/-! ## Sections of `π : O(mU) → Q` -/

def IsSectionAdd {G Q : Type*} [AddGroup G] [AddGroup Q] (π : G →+ Q) (s : Q →+ G) : Prop :=
  ∀ q, π (s q) = q

abbrev SectionSetAdd {G Q : Type*} [AddGroup G] [AddGroup Q] (π : G →+ Q) :=
  {s : Q →+ G // IsSectionAdd π s}

noncomputable instance instFintypeSectionSetAdd {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) [Fintype G] [Fintype Q] : Fintype (SectionSetAdd π) := by
  classical
  haveI h1 : Fintype (Q →+ G) :=
    Fintype.ofInjective (fun f : Q →+ G => (f : Q → G)) DFunLike.coe_injective
  exact Subtype.fintype _

lemma section_unique_of_injective {G Q : Type*} [AddGroup G] [AddGroup Q]
    (π : G →+ Q) (hπ : Function.Injective π)
    (s t : SectionSetAdd π) : s = t := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro q
  apply hπ
  rw [s.2 q, t.2 q]

lemma piH_injective_of_three_le (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    Function.Injective (piH m) := by
  have hker : ∀ e : AutLiftCore.EvenLattice.OL (LmU m), piH m e = 0 → e = 0 := by
    intro e he
    rcases OL_LmU_classify m e with rfl | rfl | rfl | rfl
    · rfl
    · rw [piH_negI] at he
      exfalso
      exact (negH_ne_zero_of_three_le m hm) he
    · rw [piH_swapL] at he
      exfalso
      exact (swapH_ne_zero_of_two_le m (by omega)) he
    · rw [piH_negSwapL] at he
      exfalso
      exact (negSwapH_ne_zero_of_two_le m (by omega)) he
  intro e f h
  have h0 : piH m (e - f) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (hker (e - f) h0)

lemma piH_bijective_of_eq_three_or_four (m : ℕ) [NeZero m] (hm : m = 3 ∨ m = 4) :
    Function.Bijective (piH m) := by
  have h3 : 3 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  refine ⟨piH_injective_of_three_le m h3, ?_⟩
  rw [piH_surjective_iff]
  rcases hm with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The unique section when `π` is bijective. -/
noncomputable def sectionOfBijective (m : ℕ) [NeZero m]
    (hbij : Function.Bijective (piH m)) : SectionSetAdd (piH m) :=
  let e := AddEquiv.ofBijective (piH m) hbij
  ⟨e.symm.toAddMonoidHom, by
    intro q
    change piH m (e.symm q) = q
    exact e.apply_symm_apply q⟩

lemma card_sections_of_bijective (m : ℕ) [NeZero m]
    (hbij : Function.Bijective (piH m)) :
    Fintype.card (SectionSetAdd (piH m)) = 1 := by
  classical
  rw [Fintype.card_eq_one_iff]
  refine ⟨sectionOfBijective m hbij, fun s => ?_⟩
  exact section_unique_of_injective (piH m) hbij.1 s (sectionOfBijective m hbij)

theorem card_sections_one : Fintype.card (SectionSetAdd (piH 1)) = 1 := by
  classical
  haveI : Subsingleton (QH 1) := by
    constructor
    intro a b
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    exact Subsingleton.elim _ _
  rw [Fintype.card_eq_one_iff]
  let s : SectionSetAdd (piH 1) :=
    ⟨0, by
      intro q
      have hq : q = 0 := Subsingleton.elim q 0
      rw [hq]
      simp⟩
  refine ⟨s, fun t => ?_⟩
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro q
  have hq : q = 0 := Subsingleton.elim q 0
  rw [hq]
  simp

theorem card_sections_three : Fintype.card (SectionSetAdd (piH 3)) = 1 :=
  card_sections_of_bijective 3 (piH_bijective_of_eq_three_or_four 3 (Or.inl rfl))

theorem card_sections_four : Fintype.card (SectionSetAdd (piH 4)) = 1 :=
  card_sections_of_bijective 4 (piH_bijective_of_eq_three_or_four 4 (Or.inr rfl))

/-! ## The `m = 2` case: two sections -/

noncomputable def sectionTwoOf (h : AutLiftCore.EvenLattice.OL (LmU 2))
    (hh : piH 2 h = swapH 2) : SectionSetAdd (piH 2) :=
  ⟨{ toFun := fun x => if x = 0 then 0 else h
     map_zero' := by simp
     map_add' := by
       intro x y
       rcases QH_two_eq_zero_or_eq_swapH x with rfl | rfl <;>
       rcases QH_two_eq_zero_or_eq_swapH y with rfl | rfl
       · simp
       · simp [swapH_two_ne_zero]
       · simp [swapH_two_ne_zero]
       · have hg : swapH 2 + swapH 2 = 0 := swapH_add_self 2
         have hh0 : h + h = 0 := OL_LmU_sq_zero 2 h
         simp [hg, hh0, swapH_two_ne_zero] },
   by
     intro x
     rcases QH_two_eq_zero_or_eq_swapH x with rfl | rfl
     · simp
     · simp [hh, swapH_two_ne_zero]⟩

noncomputable def sectionTwoEquiv :
    SectionSetAdd (piH 2) ≃
      {h : AutLiftCore.EvenLattice.OL (LmU 2) // piH 2 h = swapH 2} where
  toFun s := ⟨s.1 (swapH 2), s.2 (swapH 2)⟩
  invFun h := sectionTwoOf h.1 h.2
  left_inv := by
    intro s
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro q
    rcases QH_two_eq_zero_or_eq_swapH q with rfl | rfl
    · simp [sectionTwoOf]
    · simp [sectionTwoOf, swapH_two_ne_zero]
  right_inv := by
    intro h
    apply Subtype.ext
    simp [sectionTwoOf, swapH_two_ne_zero]

lemma preimage_swapH_two_card :
    Fintype.card {h : AutLiftCore.EvenLattice.OL (LmU 2) // piH 2 h = swapH 2} = 2 := by
  classical
  let S := {h : AutLiftCore.EvenLattice.OL (LmU 2) // piH 2 h = swapH 2}
  let a : S := ⟨swapL 2, by rw [piH_swapL]⟩
  let b : S := ⟨negSwapL 2, by rw [piH_negSwapL, negSwapH_two]⟩
  have hab : a ≠ b := by
    intro h
    apply swapL_two_ne_negSwapL_two
    exact congrArg Subtype.val h
  have huniv : (Finset.univ : Finset S) = {a, b} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases OL_LmU_classify 2 x.1 with hx | hx | hx | hx
    · exfalso
      have hx2 := x.2
      rw [hx, map_zero] at hx2
      exact swapH_two_ne_zero hx2.symm
    · exfalso
      have hx2 := x.2
      rw [hx, piH_negI, negH_two] at hx2
      exact swapH_two_ne_zero hx2.symm
    · left
      apply Subtype.ext
      exact hx
    · right
      apply Subtype.ext
      exact hx
  rw [← Finset.card_univ, huniv, Finset.card_pair hab]

theorem card_sections_two : Fintype.card (SectionSetAdd (piH 2)) = 2 := by
  rw [Fintype.card_congr sectionTwoEquiv, preimage_swapH_two_card]

/-! ## Conjugation of sections is trivial -/

def SectionConj {G Q : Type*} [AddGroup G] [AddGroup Q] (π : G →+ Q)
    (s t : SectionSetAdd π) : Prop :=
  ∃ g : G, ∀ q, t.1 q = g + s.1 q + (-g)

theorem sectionConj_iff_eq (m : ℕ) [NeZero m] (s t : SectionSetAdd (piH m)) :
    SectionConj (piH m) s t ↔ s = t := by
  constructor
  · rintro ⟨g, hg⟩
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro q
    rw [hg q]
    have hca : g + s.1 q = s.1 q + g := OL_LmU_add_comm m g (s.1 q)
    rw [hca, add_assoc, add_neg_cancel, add_zero]
  · intro h
    rw [h]
    refine ⟨0, ?_⟩
    intro q
    simp

end Thm54
end PaperB

namespace PaperB
namespace Thm54

/-! ## The isometry `A_{mU} ≃ H_m` -/

theorem discForm_isometric_qH (m : ℕ) [NeZero m] :
    ∃ e : (LmU m).A ≃+ Hm m, ∀ a, qH m (e a) = (LmU m).discForm a :=
  ⟨AToHEquiv m, qH_AToH m⟩

/-! ## Direct statements about the discriminant-group homomorphism `π_L` -/

noncomputable instance instFintypeQAutDisc (m : ℕ) [NeZero m] :
    Fintype (PaperB.QAut (LmU m).discForm) := by
  classical
  haveI : Finite (LmU m).A := (LmU m).finite_A
  haveI : Fintype (LmU m).A := Fintype.ofFinite _
  exact Subtype.fintype _

lemma piH_apply_eq (m : ℕ) [NeZero m] (e : AutLiftCore.EvenLattice.OL (LmU m)) :
    piH m e = piHEquiv m ((LmU m).pi e) := rfl

lemma range_piEquiv (m : ℕ) [NeZero m] :
    Fintype.card (AddMonoidHom.range (LmU m).pi)
      = Fintype.card (AddMonoidHom.range (piH m)) := by
  classical
  let e := piHEquiv m
  refine Fintype.card_congr
    { toFun := fun x => ⟨e x.1, ?_⟩
      invFun := fun y => ⟨e.symm y.1, ?_⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  · rw [AddMonoidHom.mem_range]
    have hx := x.2
    rw [AddMonoidHom.mem_range] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, by rw [piH_apply_eq, ha]⟩
  · rw [AddMonoidHom.mem_range]
    have hy := y.2
    rw [AddMonoidHom.mem_range] at hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨a, ?_⟩
    apply e.injective
    rw [← piH_apply_eq m a, ha, e.apply_symm_apply]

theorem card_range_pi_LmU_eq (m : ℕ) [NeZero m] :
    Fintype.card (AddMonoidHom.range (LmU m).pi) =
      if m = 1 then 1 else if m = 2 then 2 else 4 := by
  rw [range_piEquiv, card_range_piH_eq]

lemma surjective_piH_iff_pi (m : ℕ) [NeZero m] :
    Function.Surjective (piH m) ↔ Function.Surjective (LmU m).pi := by
  constructor
  · intro h q
    obtain ⟨a, ha⟩ := h (piHEquiv m q)
    refine ⟨a, ?_⟩
    apply (piHEquiv m).injective
    exact ha
  · intro h q
    obtain ⟨a, ha⟩ := h ((piHEquiv m).symm q)
    refine ⟨a, ?_⟩
    change piHEquiv m ((LmU m).pi a) = q
    rw [ha]
    exact (piHEquiv m).apply_symm_apply q

theorem pi_LmU_surjective_iff (m : ℕ) [NeZero m] :
    Function.Surjective (LmU m).pi ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  rw [← surjective_piH_iff_pi, piH_surjective_iff]

theorem range_piH_eq_image (m : ℕ) [NeZero m] :
    (AddMonoidHom.range (piH m) : Set (QH m)) = ↑(imageFinset m) := by
  ext x
  exact range_piH_mem_iff m x

/-! ## `O(mU)` is `V_4` of order 4 -/

lemma autMatrix_zero_OL (m : ℕ) [NeZero m] :
    (LmU m).autMatrix (0 : AutLiftCore.EvenLattice.OL (LmU m)).1 = 1 := by
  change (LmU m).autMatrix (0 : AddAut (LmU m).LZ) = 1
  exact AutLiftCore.EvenLattice.autMatrix_zero (LmU m)

lemma autMatrix_inj_OL (m : ℕ) [NeZero m]
    {e f : AutLiftCore.EvenLattice.OL (LmU m)}
    (h : (LmU m).autMatrix e.1 = (LmU m).autMatrix f.1) : e = f := by
  apply Subtype.ext
  exact (LmU m).autMatrix_injective h

lemma matrix_ne_of_entry_ne {i j : Fin 2} {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : A i j ≠ B i j) : A ≠ B :=
  fun hAB => h (by rw [hAB])

lemma OL_ne_zero_negI (m : ℕ) [NeZero m] :
    (0 : AutLiftCore.EvenLattice.OL (LmU m)) ≠ (LmU m).negI := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU m) =>
    (LmU m).autMatrix e.1) h
  rw [autMatrix_zero_OL, autMatrix_negI] at hM
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) hM
  simp [Matrix.one_apply, Matrix.neg_apply] at h00

lemma OL_ne_zero_swapL (m : ℕ) [NeZero m] :
    (0 : AutLiftCore.EvenLattice.OL (LmU m)) ≠ swapL m := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU m) =>
    (LmU m).autMatrix e.1) h
  rw [autMatrix_zero_OL, autMatrix_swapL] at hM
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) hM
  simp [Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00

lemma OL_ne_zero_negSwapL (m : ℕ) [NeZero m] :
    (0 : AutLiftCore.EvenLattice.OL (LmU m)) ≠ negSwapL m := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU m) =>
    (LmU m).autMatrix e.1) h
  rw [autMatrix_zero_OL, autMatrix_negSwapL] at hM
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) hM
  simp [Matrix.one_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00

lemma OL_ne_negI_swapL (m : ℕ) [NeZero m] :
    (LmU m).negI ≠ swapL m := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU m) =>
    (LmU m).autMatrix e.1) h
  rw [autMatrix_negI, autMatrix_swapL] at hM
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 0) hM
  simp [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00

lemma OL_ne_negI_negSwapL (m : ℕ) [NeZero m] :
    (LmU m).negI ≠ negSwapL m := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU m) =>
    (LmU m).autMatrix e.1) h
  rw [autMatrix_negI, autMatrix_negSwapL] at hM
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hM
  simp [Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01

lemma OL_ne_swapL_negSwapL (m : ℕ) [NeZero m] :
    swapL m ≠ negSwapL m := by
  intro h
  have hM := congrArg (fun e : AutLiftCore.EvenLattice.OL (LmU m) =>
    (LmU m).autMatrix e.1) h
  rw [autMatrix_swapL, autMatrix_negSwapL] at hM
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) hM
  simp [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01

theorem card_OL_LmU (m : ℕ) [NeZero m] :
    Fintype.card (AutLiftCore.EvenLattice.OL (LmU m)) = 4 := by
  classical
  have huniv : (Finset.univ : Finset (AutLiftCore.EvenLattice.OL (LmU m))) =
      {0, (LmU m).negI, swapL m, negSwapL m} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact OL_LmU_classify m e
  rw [← Finset.card_univ, huniv]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp_all [OL_ne_zero_negI, OL_ne_zero_swapL, OL_ne_zero_negSwapL,
    OL_ne_negI_swapL, OL_ne_negI_negSwapL, OL_ne_swapL_negSwapL]

/-- `O(mU) = {±I, ±swap} ≅ V_4`. -/
theorem OL_LmU_isV4 (m : ℕ) [NeZero m] :
    Fintype.card (AutLiftCore.EvenLattice.OL (LmU m)) = 4 ∧
    (∀ e : AutLiftCore.EvenLattice.OL (LmU m), e + e = 0) ∧
    (∀ e f : AutLiftCore.EvenLattice.OL (LmU m), e + f = f + e) ∧
    ((0 : AutLiftCore.EvenLattice.OL (LmU m)) ≠ (LmU m).negI) :=
  ⟨card_OL_LmU m, OL_LmU_sq_zero m, OL_LmU_add_comm m, OL_ne_zero_negI m⟩

theorem index_range_piH_div (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (AddMonoidHom.range (piH m)).index
      = 2 ^ m.primeFactors.card * Nat.totient m / 4 := by
  have h := index_range_piH m hm
  rw [← h]
  exact (Nat.mul_div_cancel _ (n := 4) (by norm_num)).symm

theorem index_range_piH_zpow (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    ((AddMonoidHom.range (piH m)).index : ℚ)
      = (2 : ℚ) ^ ((m.primeFactors.card : ℤ) - 2) * (Nat.totient m : ℚ) := by
  have h := index_range_piH m hm
  have hQ : ((AddMonoidHom.range (piH m)).index : ℚ) * 4
      = (2 : ℚ) ^ (m.primeFactors.card : ℤ) * (Nat.totient m : ℚ) := by
    rw [zpow_natCast]
    have hc := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at hc
    simpa using hc
  have h2 : (2 : ℚ) ^ (m.primeFactors.card : ℤ)
      = (2 : ℚ) ^ ((m.primeFactors.card : ℤ) - 2) * 4 := by
    rw [show (m.primeFactors.card : ℤ) = ((m.primeFactors.card : ℤ) - 2) + 2 by ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  have hQ' : ((AddMonoidHom.range (piH m)).index : ℚ) * 4
      = ((2 : ℚ) ^ ((m.primeFactors.card : ℤ) - 2) * (Nat.totient m : ℚ)) * 4 := by
    rw [hQ, h2]; ring
  exact mul_right_cancel₀ (by norm_num : (4 : ℚ) ≠ 0) hQ'

/-! ## Bundled statements -/

/-- **Paper B, Theorem 5.4** (family `mU`), bundled. The index statement is stated
as `|Q| = 4 · index` (equivalently `index = 2^{ω(m)-2} φ(m)` in `ℚ`). -/
theorem thm_5_4 (m : ℕ) [NeZero m] :
    (∃ e : (LmU m).A ≃+ Hm m, ∀ a, qH m (e a) = (LmU m).discForm a) ∧
    Fintype.card (QH m) = 2 ^ m.primeFactors.card * Nat.totient m ∧
    (∀ e : AutLiftCore.EvenLattice.OL (LmU m),
      e = 0 ∨ e = (LmU m).negI ∨ e = swapL m ∨ e = negSwapL m) ∧
    Fintype.card (AutLiftCore.EvenLattice.OL (LmU m)) = 4 ∧
    (Fintype.card (AddMonoidHom.range (piH m)) =
      if m = 1 then 1 else if m = 2 then 2 else 4) ∧
    (Function.Surjective (piH m) ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧
    (3 ≤ m → (AddMonoidHom.range (piH m)).index * 4
      = 2 ^ m.primeFactors.card * Nat.totient m) :=
  ⟨discForm_isometric_qH m, card_QH m, OL_LmU_classify m, card_OL_LmU m,
    card_range_piH_eq m, piH_surjective_iff m, fun hm => index_range_piH m hm⟩

/-- Section counts for `m = 1, 2, 3, 4` and triviality of conjugation on sections. -/
theorem section_class_counts :
    Fintype.card (SectionSetAdd (piH 1)) = 1 ∧
    Fintype.card (SectionSetAdd (piH 2)) = 2 ∧
    Fintype.card (SectionSetAdd (piH 3)) = 1 ∧
    Fintype.card (SectionSetAdd (piH 4)) = 1 ∧
    (∀ (m : ℕ) [NeZero m] (s t : SectionSetAdd (piH m)),
      SectionConj (piH m) s t ↔ s = t) :=
  ⟨card_sections_one, card_sections_two, card_sections_three, card_sections_four,
    fun m _ s t => sectionConj_iff_eq m s t⟩

/-- **Paper B, Theorem 5.3** (`P_p = pU`). -/
theorem thm_5_3 {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card (QH p) = 2 * (p - 1) ∧
    Fintype.card (AddMonoidHom.range (piH p)) = (if p = 2 then 2 else 4) ∧
    (∀ e : AutLiftCore.EvenLattice.OL (LmU p),
      e = 0 ∨ e = (LmU p).negI ∨ e = swapL p ∨ e = negSwapL p) ∧
    Fintype.card (SectionSetAdd (piH p)) =
      (if p = 2 then 2 else if p = 3 then 1 else 0) ∧
    (∀ s t : SectionSetAdd (piH p), SectionConj (piH p) s t ↔ s = t) := by
  have hcard : Fintype.card (QH p) = 2 * (p - 1) := by
    rw [card_QH, hp.primeFactors, Finset.card_singleton, pow_one, Nat.totient_prime hp]
  have himg : Fintype.card (AddMonoidHom.range (piH p)) = (if p = 2 then 2 else 4) := by
    rw [card_range_piH_eq]
    by_cases h2 : p = 2
    · simp [h2]
    · have h1 : p ≠ 1 := hp.ne_one
      have h3 : 3 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        omega
      simp [h2, h1, h3]
  refine ⟨hcard, himg, OL_LmU_classify p, ?_, fun s t => sectionConj_iff_eq p s t⟩
  by_cases h2 : p = 2
  · subst p
    simp [card_sections_two]
  · by_cases h3 : p = 3
    · subst p
      simp [card_sections_three]
    · have hp2 : 2 ≤ p := hp.two_le
      have hp4 : p ≠ 4 := by
        intro h
        rw [h] at hp
        norm_num at hp
      have h5 : 5 ≤ p := by omega
      have hzero : Fintype.card (SectionSetAdd (piH p)) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun s => ?_⟩
        have hsurj : Function.Surjective (piH p) := fun q => ⟨s.1 q, s.2 q⟩
        rw [piH_surjective_iff] at hsurj
        rcases hsurj with h | h | h | h <;> omega
      simp [h2, h3, hzero]

end Thm54
end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.Thm54.card_Sol_eq
#print axioms PaperB.Thm54.card_Sol_prime_pow
#print axioms PaperB.Thm54.card_QH
#print axioms PaperB.Thm54.discForm_isometric_qH
#print axioms PaperB.Thm54.qH_AToH
#print axioms PaperB.Thm54.card_OL_LmU
#print axioms PaperB.Thm54.OL_LmU_classify
#print axioms PaperB.Thm54.OL_LmU_isV4
#print axioms PaperB.Thm54.card_range_piH_eq
#print axioms PaperB.Thm54.card_range_pi_LmU_eq
#print axioms PaperB.Thm54.piH_surjective_iff
#print axioms PaperB.Thm54.pi_LmU_surjective_iff
#print axioms PaperB.Thm54.range_piH_eq_image
#print axioms PaperB.Thm54.index_range_piH
#print axioms PaperB.Thm54.index_range_piH_div
#print axioms PaperB.Thm54.index_range_piH_zpow
#print axioms PaperB.Thm54.card_sections_one
#print axioms PaperB.Thm54.card_sections_two
#print axioms PaperB.Thm54.card_sections_three
#print axioms PaperB.Thm54.card_sections_four
#print axioms PaperB.Thm54.sectionConj_iff_eq
#print axioms PaperB.Thm54.section_class_counts
#print axioms PaperB.Thm54.thm_5_4
#print axioms PaperB.Thm54.thm_5_3



/-!
# Paper B, Appendix A.5 (`app:apps`) and §4.2 "Applications": the lattice `5U ⊕ U`

Self-contained additions on top of the committed development `PaperB_Thm54.lean`
(which is reproduced verbatim in the final file `PaperB_AppApps.lean`).

Contents
* `G54`, `L54`: the rank-4 even lattice `5U ⊕ U` with Gram matrix
  `[[0,5,0,0],[5,0,0,0],[0,0,0,1],[0,0,1,0]]` (basis `e₁,f₁,e₂,f₂`),
  determinant `25`.
* the six explicit integral matrices `XA,YA,XB,YB,XC,YC` of the supplementary
  certificate `smxqfzc00/m3/verify_sections_profiles.py`, each an isometry of
  `G54` (`Mᵀ G54 M = G54`), with `X⁴ = 1`, `Y² = 1`, `Y X Y = X⁻¹` and the
  determinants `1,1,-1,-1,-1,-1`;
* `AToH54Equiv : L54.A ≃+ Hm 5`, the discriminant form `A_{5U⊕U} ≅ H₅`;
* the group `Q = Aut(H₅,q) = QH 5` is dihedral of order 8, generated by
  `dH` (diagonal `(x,y) ↦ (2x,3y)`) and `sH` (the swap `(x,y) ↦ (y,x)`);
* each of the three pairs `(X,Y)` induces `(d, S)` on `A_L`, hence `π` is
  surjective and the three pairs describe explicit sections of the Aut-lift;
* the three sections are pairwise distinct and their determinant characters
  `(d ↦ det X, S ↦ det Y)` are `(1,1)`, `(-1,-1)`, `(-1,-1)`.
-/

namespace PaperBApps

open AutLiftCore AutLiftCore.EvenLattice PaperB PaperB.Thm54
open Matrix

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## 1. The rank-4 lattice `5U ⊕ U` -/

/-- Gram matrix of `5U ⊕ U` in the basis `(e₁,f₁,e₂,f₂)`. -/
def G54 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 5, 0, 0; 5, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

lemma G54_symm : G54.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma G54_even (i : Fin 4) : Even (G54 i i) := by fin_cases i <;> simp [G54]

lemma G54_det : G54.det = 25 := by decide

/-- The rank-4 even lattice `5U ⊕ U`. -/
abbrev L54 : EvenLattice where
  n := 4
  G := G54
  symm := G54_symm
  even_diag := G54_even
  det_ne_zero := by rw [G54_det]; norm_num

/-! ## 2. The six explicit isometry matrices -/

/-- `X_A = J_A` (order 4, `det = 1`) of `smxqfzc00/m3/verify_sections_profiles.py`. -/
def XA : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 1; 0, -2, 1, 0; 0, -5, 2, 0; -5, 0, 0, -2]
/-- `Y_A = B_A` (order 2, `det = 1`). -/
def YA : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
/-- `X_B = J_B` (order 4, `det = -1`). -/
def XB : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 1; 0, -2, 1, 0; -5, 0, 0, -2; 0, -5, 2, 0]
/-- `Y_B = B_B` (order 2, `det = -1`). -/
def YB : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
/-- `X_C = J_C` (order 4, `det = -1`). -/
def XC : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 1; 0, -2, 1, 0; 5, 0, 0, 2; 0, 5, -2, 0]
/-- `Y_C = B_C` (order 2, `det = -1`). -/
def YC : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma XA_iso : XAᵀ * G54 * XA = G54 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XA, G54, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> decide

lemma YA_iso : YAᵀ * G54 * YA = G54 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [YA, G54, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> decide

lemma XB_iso : XBᵀ * G54 * XB = G54 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XB, G54, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> decide

lemma YB_iso : YBᵀ * G54 * YB = G54 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [YB, G54, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> decide

lemma XC_iso : XCᵀ * G54 * XC = G54 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XC, G54, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> decide

lemma YC_iso : YCᵀ * G54 * YC = G54 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [YC, G54, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> decide

lemma XA_pow4 : XA * XA * XA * XA = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XA, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma YA_sq : YA * YA = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [YA, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma XB_pow4 : XB * XB * XB * XB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XB, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma YB_sq : YB * YB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [YB, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma XC_pow4 : XC * XC * XC * XC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XC, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma YC_sq : YC * YC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [YC, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma YA_XA_conj : YA * XA * YA * XA = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XA, YA, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma YB_XB_conj : YB * XB * YB * XB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XB, YB, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma YC_XC_conj : YC * XC * YC * XC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [XC, YC, Matrix.mul_apply, Fin.sum_univ_four] <;> decide

lemma XA_det : XA.det = 1 := by decide
lemma YA_det : YA.det = 1 := by decide
lemma XB_det : XB.det = -1 := by decide
lemma YB_det : YB.det = -1 := by decide
lemma XC_det : XC.det = -1 := by decide
lemma YC_det : YC.det = -1 := by decide

/-! ## 3. The corresponding elements of `O(5U ⊕ U)` -/

noncomputable def xA : OL L54 := (L54.exists_OL_of_matrix XA XA_iso).choose
noncomputable def yA : OL L54 := (L54.exists_OL_of_matrix YA YA_iso).choose
noncomputable def xB : OL L54 := (L54.exists_OL_of_matrix XB XB_iso).choose
noncomputable def yB : OL L54 := (L54.exists_OL_of_matrix YB YB_iso).choose
noncomputable def xC : OL L54 := (L54.exists_OL_of_matrix XC XC_iso).choose
noncomputable def yC : OL L54 := (L54.exists_OL_of_matrix YC YC_iso).choose

lemma xA_mat : L54.autMatrix xA.1 = XA := (L54.exists_OL_of_matrix XA XA_iso).choose_spec
lemma yA_mat : L54.autMatrix yA.1 = YA := (L54.exists_OL_of_matrix YA YA_iso).choose_spec
lemma xB_mat : L54.autMatrix xB.1 = XB := (L54.exists_OL_of_matrix XB XB_iso).choose_spec
lemma yB_mat : L54.autMatrix yB.1 = YB := (L54.exists_OL_of_matrix YB YB_iso).choose_spec
lemma xC_mat : L54.autMatrix xC.1 = XC := (L54.exists_OL_of_matrix XC XC_iso).choose_spec
lemma yC_mat : L54.autMatrix yC.1 = YC := (L54.exists_OL_of_matrix YC YC_iso).choose_spec

/-- `e + e + e + e = 0` for `e ∈ O(L)`: matrix version. -/
lemma OL_add4_eq_zero {e : OL L54} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : L54.autMatrix e.1 = M) (h : M * M * M * M = 1) :
    e + e + e + e = 0 := by
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zero]
  apply L54.autMatrix_injective
  rw [L54.autMatrix_add, L54.autMatrix_add, L54.autMatrix_add, hM, L54.autMatrix_zero]
  exact h

lemma OL_add2_eq_zero {e : OL L54} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : L54.autMatrix e.1 = M) (h : M * M = 1) : e + e = 0 := by
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zero]
  apply L54.autMatrix_injective
  rw [L54.autMatrix_add, hM, L54.autMatrix_zero]
  exact h

lemma OL_conj_eq_neg {e f : OL L54} {Me Mf : Matrix (Fin 4) (Fin 4) ℤ}
    (he : L54.autMatrix e.1 = Me) (hf : L54.autMatrix f.1 = Mf)
    (h : Mf * Me * Mf * Me = 1) : f + e + f = -e := by
  have h4 : f + e + f + e = 0 := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_zero]
    apply L54.autMatrix_injective
    rw [L54.autMatrix_add, L54.autMatrix_add, L54.autMatrix_add, hf, he, L54.autMatrix_zero]
    exact h
  have h5 : (f + e + f + e) + (-e) = (0 : OL L54) + (-e) := by rw [h4]
  simpa [add_assoc] using h5

lemma xA_four : xA + xA + xA + xA = 0 := OL_add4_eq_zero xA_mat XA_pow4
lemma yA_two : yA + yA = 0 := OL_add2_eq_zero yA_mat YA_sq
lemma xB_four : xB + xB + xB + xB = 0 := OL_add4_eq_zero xB_mat XB_pow4
lemma yB_two : yB + yB = 0 := OL_add2_eq_zero yB_mat YB_sq
lemma xC_four : xC + xC + xC + xC = 0 := OL_add4_eq_zero xC_mat XC_pow4
lemma yC_two : yC + yC = 0 := OL_add2_eq_zero yC_mat YC_sq
lemma yA_conj : yA + xA + yA = -xA := OL_conj_eq_neg xA_mat yA_mat YA_XA_conj
lemma yB_conj : yB + xB + yB = -xB := OL_conj_eq_neg xB_mat yB_mat YB_XB_conj
lemma yC_conj : yC + xC + yC = -xC := OL_conj_eq_neg xC_mat yC_mat YC_XC_conj

/-! ## 4. Dual coordinates and the discriminant form `A_{5U ⊕ U} ≅ H₅` -/

lemma G54Q_eq : L54.GQ = !![0, 5, 0, 0; 5, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AutLiftCore.EvenLattice.GQ, G54]

lemma G54_mulVec (y : Fin 4 → ℚ) :
    L54.GQ *ᵥ y = ![5 * y 1, 5 * y 0, y 3, y 2] := by
  rw [G54Q_eq]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma L54_bilinQ_formula (x y : Fin 4 → ℚ) :
    L54.bilinQ x y = 5 * (x 0 * y 1 + x 1 * y 0) + (x 2 * y 3 + x 3 * y 2) := by
  rw [AutLiftCore.EvenLattice.bilinQ_apply', G54_mulVec, dotProduct, Fin.sum_univ_four]
  simp
  ring

lemma ofInt_eq_vec (v : Fin 4 → ℤ) :
    L54.ofInt v = ![(v 0 : ℚ), (v 1 : ℚ), (v 2 : ℚ), (v 3 : ℚ)] := by
  funext i; fin_cases i <;> simp [AutLiftCore.EvenLattice.ofInt_apply]

lemma L54_ofInt_single0 : L54.ofInt (Pi.single 0 (1 : ℤ)) = ![(1 : ℚ), 0, 0, 0] := by
  rw [ofInt_eq_vec]; simp [Pi.single_apply]

lemma L54_ofInt_single1 : L54.ofInt (Pi.single 1 (1 : ℤ)) = ![(0 : ℚ), 1, 0, 0] := by
  rw [ofInt_eq_vec]; simp [Pi.single_apply]

lemma L54_ofInt_single2 : L54.ofInt (Pi.single 2 (1 : ℤ)) = ![(0 : ℚ), 0, 1, 0] := by
  rw [ofInt_eq_vec]; simp [Pi.single_apply]

lemma L54_ofInt_single3 : L54.ofInt (Pi.single 3 (1 : ℤ)) = ![(0 : ℚ), 0, 0, 1] := by
  rw [ofInt_eq_vec]; simp [Pi.single_apply]

lemma L54_bilinQ_ofInt_single0 (x : Fin 4 → ℚ) :
    L54.bilinQ x (L54.ofInt (Pi.single 0 (1 : ℤ))) = 5 * x 1 := by
  rw [L54_bilinQ_formula, L54_ofInt_single0]; simp

lemma L54_bilinQ_ofInt_single1 (x : Fin 4 → ℚ) :
    L54.bilinQ x (L54.ofInt (Pi.single 1 (1 : ℤ))) = 5 * x 0 := by
  rw [L54_bilinQ_formula, L54_ofInt_single1]; simp

lemma L54_bilinQ_ofInt_single2 (x : Fin 4 → ℚ) :
    L54.bilinQ x (L54.ofInt (Pi.single 2 (1 : ℤ))) = x 3 := by
  rw [L54_bilinQ_formula, L54_ofInt_single2]; simp

lemma L54_bilinQ_ofInt_single3 (x : Fin 4 → ℚ) :
    L54.bilinQ x (L54.ofInt (Pi.single 3 (1 : ℤ))) = x 2 := by
  rw [L54_bilinQ_formula, L54_ofInt_single3]; simp

/-- The first dual coordinate `5 x₀`. -/
noncomputable def k0 (x : L54.dualLattice) : ℤ :=
  Classical.choose (x.2 (Pi.single 1 (1 : ℤ)))
/-- The second dual coordinate `5 x₁`. -/
noncomputable def k1 (x : L54.dualLattice) : ℤ :=
  Classical.choose (x.2 (Pi.single 0 (1 : ℤ)))
/-- The third dual coordinate `x₃`. -/
noncomputable def k2 (x : L54.dualLattice) : ℤ :=
  Classical.choose (x.2 (Pi.single 2 (1 : ℤ)))
/-- The fourth dual coordinate `x₂`. -/
noncomputable def k3 (x : L54.dualLattice) : ℤ :=
  Classical.choose (x.2 (Pi.single 3 (1 : ℤ)))

lemma k0_spec (x : L54.dualLattice) : (k0 x : ℚ) = 5 * x.1 0 :=
  (Classical.choose_spec (x.2 (Pi.single 1 (1 : ℤ)))).symm.trans
    (L54_bilinQ_ofInt_single1 x.1)

lemma k1_spec (x : L54.dualLattice) : (k1 x : ℚ) = 5 * x.1 1 :=
  (Classical.choose_spec (x.2 (Pi.single 0 (1 : ℤ)))).symm.trans
    (L54_bilinQ_ofInt_single0 x.1)

lemma k2_spec (x : L54.dualLattice) : (k2 x : ℚ) = x.1 3 :=
  (Classical.choose_spec (x.2 (Pi.single 2 (1 : ℤ)))).symm.trans
    (L54_bilinQ_ofInt_single2 x.1)

lemma k3_spec (x : L54.dualLattice) : (k3 x : ℚ) = x.1 2 :=
  (Classical.choose_spec (x.2 (Pi.single 3 (1 : ℤ)))).symm.trans
    (L54_bilinQ_ofInt_single3 x.1)

/-- A dual vector is determined by its four coordinates. -/
lemma dual_eq_vec (x : L54.dualLattice) :
    x.1 = ![((k0 x : ℚ) / 5), ((k1 x : ℚ) / 5), (k3 x : ℚ), (k2 x : ℚ)] := by
  funext i
  have h0 : x.1 0 = (k0 x : ℚ) / 5 := by
    rw [k0_spec]; ring
  have h1 : x.1 1 = (k1 x : ℚ) / 5 := by
    rw [k1_spec]; ring
  have h2 : x.1 2 = (k3 x : ℚ) := (k3_spec x).symm
  have h3 : x.1 3 = (k2 x : ℚ) := (k2_spec x).symm
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- `(a,b,c,d) ↦ (a/5, b/5, c, d)` in `L ⊗ ℚ`. -/
def vec54 (a b c d : ℤ) : Fin 4 → ℚ := ![(a : ℚ) / 5, (b : ℚ) / 5, (c : ℚ), (d : ℚ)]

lemma vec54_mem (a b c d : ℤ) : vec54 a b c d ∈ L54.dualLattice := by
  intro y
  refine ⟨a * y 1 + b * y 0 + c * y 3 + d * y 2, ?_⟩
  rw [AutLiftCore.EvenLattice.bilinQ_apply', G54_mulVec, dotProduct, Fin.sum_univ_four]
  simp [vec54, AutLiftCore.EvenLattice.ofInt_apply]
  push_cast
  ring

noncomputable def dualToH54 : L54.dualLattice →+ Hm 5 where
  toFun x := ((k0 x : ZMod 5), (k1 x : ZMod 5))
  map_zero' := by
    apply Prod.ext
    · change ((k0 0 : ℤ) : ZMod 5) = 0
      have h : k0 0 = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [k0_spec]; simp
      simp [h]
    · change ((k1 0 : ℤ) : ZMod 5) = 0
      have h : k1 0 = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [k1_spec]; simp
      simp [h]
  map_add' := by
    intro x y
    apply Prod.ext
    · change ((k0 (x + y) : ℤ) : ZMod 5) = ((k0 x : ℤ) : ZMod 5) + ((k0 y : ℤ) : ZMod 5)
      have h : k0 (x + y) = k0 x + k0 y := by
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_add, k0_spec, k0_spec, k0_spec]
        change 5 * (x.1 0 + y.1 0) = 5 * x.1 0 + 5 * y.1 0
        ring
      rw [h, Int.cast_add]
    · change ((k1 (x + y) : ℤ) : ZMod 5) = ((k1 x : ℤ) : ZMod 5) + ((k1 y : ℤ) : ZMod 5)
      have h : k1 (x + y) = k1 x + k1 y := by
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_add, k1_spec, k1_spec, k1_spec]
        change 5 * (x.1 1 + y.1 1) = 5 * x.1 1 + 5 * y.1 1
        ring
      rw [h, Int.cast_add]

lemma dualToH54_eq_zero_of_mem_intSubgroup (x : L54.dualLattice)
    (hx : x ∈ L54.intSubgroup) : dualToH54 x = 0 := by
  rw [AutLiftCore.EvenLattice.mem_intSubgroup_iff,
    AutLiftCore.EvenLattice.mem_intLattice_iff] at hx
  obtain ⟨v, hv⟩ := hx
  have h0 : k0 x = 5 * v 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hv]
    simp [AutLiftCore.EvenLattice.ofInt_apply]
  have h1 : k1 x = 5 * v 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hv]
    simp [AutLiftCore.EvenLattice.ofInt_apply]
  apply Prod.ext
  · change ((k0 x : ℤ) : ZMod 5) = 0
    rw [h0]; push_cast; rw [show (5 : ZMod 5) = 0 from by decide, zero_mul]
  · change ((k1 x : ℤ) : ZMod 5) = 0
    rw [h1]; push_cast; rw [show (5 : ZMod 5) = 0 from by decide, zero_mul]

/-- The additive map `A_{5U ⊕ U} → H₅`, `x ↦ (5x₀, 5x₁) mod 5`. -/
noncomputable def AToH54 : L54.A →+ Hm 5 :=
  QuotientAddGroup.lift L54.intSubgroup dualToH54
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      exact dualToH54_eq_zero_of_mem_intSubgroup x hx)

lemma AToH54_mkA (x : L54.dualLattice) : AToH54 (L54.mkA x) = dualToH54 x := rfl

lemma AToH54_surjective : Function.Surjective AToH54 := by
  rintro ⟨a, b⟩
  let w : L54.dualLattice :=
    ⟨vec54 a.val b.val 0 0, vec54_mem a.val b.val 0 0⟩
  refine ⟨L54.mkA w, ?_⟩
  rw [AToH54_mkA]
  apply Prod.ext
  · change ((k0 w : ℤ) : ZMod 5) = a
    have hk : k0 w = (a.val : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      rw [k0_spec]
      simp [w, vec54]
      ring
    rw [hk]
    push_cast
    simp
  · change ((k1 w : ℤ) : ZMod 5) = b
    have hk : k1 w = (b.val : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      rw [k1_spec]
      simp [w, vec54]
      ring
    rw [hk]
    push_cast
    simp

lemma AToH54_eq_zero_iff (a : L54.A) : AToH54 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      change AToH54 (L54.mkA x) = 0 at h
      rw [AToH54_mkA] at h
      have h0 : ((k0 x : ℤ) : ZMod 5) = 0 := by
        simpa [dualToH54] using congrArg Prod.fst h
      have h1 : ((k1 x : ℤ) : ZMod 5) = 0 := by
        simpa [dualToH54] using congrArg Prod.snd h
      have hd0 : (5 : ℤ) ∣ k0 x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
      have hd1 : (5 : ℤ) ∣ k1 x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h1
      obtain ⟨r, hr⟩ := hd0
      obtain ⟨s, hs⟩ := hd1
      change (QuotientAddGroup.mk x : L54.A) = 0
      rw [QuotientAddGroup.eq_zero_iff, AutLiftCore.EvenLattice.mem_intSubgroup_iff,
        AutLiftCore.EvenLattice.mem_intLattice_iff]
      refine ⟨![r, s, k3 x, k2 x], ?_⟩
      funext i
      have hx0 : x.1 0 = (r : ℚ) := by
        have hspec := k0_spec x
        rw [hr] at hspec
        push_cast at hspec
        have h5 : (5 : ℚ) ≠ 0 := by norm_num
        field_simp at hspec
        linarith
      have hx1 : x.1 1 = (s : ℚ) := by
        have hspec := k1_spec x
        rw [hs] at hspec
        push_cast at hspec
        have h5 : (5 : ℚ) ≠ 0 := by norm_num
        field_simp at hspec
        linarith
      have hx2 : x.1 2 = (k3 x : ℚ) := (k3_spec x).symm
      have hx3 : x.1 3 = (k2 x : ℚ) := (k2_spec x).symm
      fin_cases i <;> simp [AutLiftCore.EvenLattice.ofInt_apply, hx0, hx1, hx2, hx3]
  · intro h
    rw [h, map_zero]

lemma AToH54_injective : Function.Injective AToH54 := by
  intro a b h
  have h' : AToH54 (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hab := (AToH54_eq_zero_iff (a - b)).mp h'
  exact sub_eq_zero.mp hab

/-- The discriminant form `A_{5U ⊕ U} ≃+ H₅`. -/
noncomputable def AToH54Equiv : L54.A ≃+ Hm 5 :=
  AddEquiv.ofBijective AToH54 ⟨AToH54_injective, AToH54_surjective⟩

lemma AToH54Equiv_apply (a : L54.A) : AToH54Equiv a = AToH54 a := rfl

lemma qH_AToH54 (a : L54.A) : qH 5 (AToH54Equiv a) = L54.discForm a := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change qH 5 (AToH54Equiv (L54.mkA x)) = L54.discForm (L54.mkA x)
    have hk0 := k0_spec x
    have hk1 := k1_spec x
    have hval : AToH54Equiv (L54.mkA x) = ((k0 x : ZMod 5), (k1 x : ZMod 5)) := by
      change AToH54 (L54.mkA x) = _
      rw [AToH54_mkA]; rfl
    rw [hval, qH_apply, toQZ_intCast_mul]
    have hL : L54.discForm (L54.mkA x)
        = (((5 * (x.1 0 * x.1 1) + x.1 2 * x.1 3 : ℚ)) : AddCircle (1 : ℚ)) := by
      change (((L54.bilinQ x.1 x.1 / 2 : ℚ)) : AddCircle (1 : ℚ)) = _
      rw [L54_bilinQ_formula]
      congr 1
      ring
    rw [hL, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-(k3 x * k2 x), ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    rw [hk0, hk1, k3_spec, k2_spec]
    field_simp
    ring

/-- Transport of `Q = Aut(A_L, q_L)` to `QH 5`. -/
noncomputable def qIso54 : PaperB.QAut L54.discForm ≃+ QH 5 :=
  qautEquiv L54.discForm (qH 5) AToH54Equiv qH_AToH54

/-! ## 5. The group `Q = Aut(H₅, q) ≅ D₈` -/

/-- The diagonal automorphism `(x,y) ↦ (2x, 3y)` of `H₅`. -/
def dAut : AddAut (Hm 5) where
  toFun x := (2 * x.1, 3 * x.2)
  invFun x := (3 * x.1, 2 * x.2)
  left_inv x := by
    obtain ⟨a, b⟩ := x
    show ((3 : ZMod 5) * (2 * a), (2 : ZMod 5) * (3 * b)) = (a, b)
    apply Prod.ext
    · dsimp only
      rw [← mul_assoc, show (3 : ZMod 5) * 2 = 1 by decide, one_mul]
    · dsimp only
      rw [← mul_assoc, show (2 : ZMod 5) * 3 = 1 by decide, one_mul]
  right_inv x := by
    obtain ⟨a, b⟩ := x
    show ((2 : ZMod 5) * (3 * a), (3 : ZMod 5) * (2 * b)) = (a, b)
    apply Prod.ext
    · dsimp only
      rw [← mul_assoc, show (2 : ZMod 5) * 3 = 1 by decide, one_mul]
    · dsimp only
      rw [← mul_assoc, show (3 : ZMod 5) * 2 = 1 by decide, one_mul]
  map_add' x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

/-- The swap `(x,y) ↦ (y,x)` of `H₅`. -/
def sAut : AddAut (Hm 5) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv x := by obtain ⟨a, b⟩ := x; rfl
  right_inv x := by obtain ⟨a, b⟩ := x; rfl
  map_add' x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    exact Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add])

lemma dAut_mem : dAut ∈ QH 5 := by
  intro x
  obtain ⟨a, b⟩ := x
  change toQZ 5 ((2 * a) * (3 * b)) = toQZ 5 (a * b)
  congr 1
  calc (2 * a) * (3 * b) = ((2 : ZMod 5) * 3) * (a * b) := by ring
    _ = a * b := by rw [show (2 : ZMod 5) * 3 = 1 by decide, one_mul]

lemma sAut_mem : sAut ∈ QH 5 := by
  intro x
  obtain ⟨a, b⟩ := x
  change toQZ 5 (b * a) = toQZ 5 (a * b)
  rw [mul_comm]

/-- `d ∈ Q ≅ D₈`: the order-4 diagonal generator. -/
def dH : QH 5 := ⟨dAut, dAut_mem⟩
/-- `S ∈ Q ≅ D₈`: the swap involution. -/
def sH : QH 5 := ⟨sAut, sAut_mem⟩

lemma zmod5_two_four (a : ZMod 5) : 2 * (2 * (2 * (2 * a))) = a := by
  calc 2 * (2 * (2 * (2 * a))) = ((2 : ZMod 5) * 2 * 2 * 2) * a := by ring
    _ = a := by rw [show ((2 : ZMod 5) * 2 * 2 * 2) = 1 by decide, one_mul]

lemma zmod5_three_four (b : ZMod 5) : 3 * (3 * (3 * (3 * b))) = b := by
  calc 3 * (3 * (3 * (3 * b))) = ((3 : ZMod 5) * 3 * 3 * 3) * b := by ring
    _ = b := by rw [show ((3 : ZMod 5) * 3 * 3 * 3) = 1 by decide, one_mul]

lemma nsmul_dAut_apply (n : ℕ) (a b : ZMod 5) :
    ((n : ℕ) • dAut) (a, b) = ((2 : ZMod 5) ^ n * a, (3 : ZMod 5) ^ n * b) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hstep : (n + 1) • dAut = n • dAut + dAut := by
      rw [add_nsmul, one_nsmul]
    rw [hstep, AddAut.add_apply]
    have hd : dAut (a, b) = (2 * a, 3 * b) := rfl
    rw [hd, ih, pow_succ, pow_succ]
    exact Prod.ext (by ring) (by ring)

lemma dH_four : (4 : ℕ) • dH = 0 := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  obtain ⟨a, b⟩ := x
  show ((4 : ℕ) • dAut) (a, b) = (a, b)
  rw [nsmul_dAut_apply]
  have h2 : ((2 : ZMod 5) ^ 4) = 1 := by decide
  have h3 : ((3 : ZMod 5) ^ 4) = 1 := by decide
  rw [h2, h3]
  exact Prod.ext (one_mul a) (one_mul b)

lemma sH_two : (2 : ℕ) • sH = 0 := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  obtain ⟨a, b⟩ := x
  show ((2 : ℕ) • sAut) (a, b) = (a, b)
  have h2 : (2 : ℕ) • sAut = sAut + sAut := by rw [two_nsmul]
  rw [h2]
  rfl

lemma sH_dH_sH_apply (x : Hm 5) : (sAut + dAut + sAut) x = dAut.symm x := by
  obtain ⟨a, b⟩ := x
  simp only [AddAut.add_apply, sAut, dAut]
  exact Prod.ext rfl rfl

lemma sH_dH_sH : sH + dH + sH = -dH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  change ((sAut + dAut + sAut) x) = (dAut.symm) x
  exact sH_dH_sH_apply x

lemma dH_two_ne_zero : (2 : ℕ) • dH ≠ 0 := by
  intro h
  have h2 : (2 : ℕ) • dAut = dAut + dAut := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, add_nsmul, one_nsmul]
  have h' : ((dAut + dAut) (1, 0) : Hm 5) = (1, 0) := by
    have h3 := congrArg (fun e : QH 5 => (e.1 (1, 0))) h
    have h4 : ((2 : ℕ) • dH).1 = (2 : ℕ) • dAut := rfl
    rw [h4, h2] at h3
    simpa using h3
  have heval : ((dAut + dAut) (1, 0) : Hm 5) = ((4 : ZMod 5), 0) := by
    simp [dAut, AddAut.add_apply]
    norm_num
  rw [heval] at h'
  have h4 : (4 : ZMod 5) = 1 := congrArg Prod.fst h'
  exact absurd h4 (by decide)

/-! ## 6. The action of the six isometries on the discriminant form -/

lemma dual_eq_vec54 (x : L54.dualLattice) :
    x.1 = vec54 (k0 x) (k1 x) (k3 x) (k2 x) := by
  funext i
  have h0 : x.1 0 = (k0 x : ℚ) / 5 := by rw [k0_spec]; ring
  have h1 : x.1 1 = (k1 x : ℚ) / 5 := by rw [k1_spec]; ring
  have h2 : x.1 2 = (k3 x : ℚ) := (k3_spec x).symm
  have h3 : x.1 3 = (k2 x : ℚ) := (k2_spec x).symm
  fin_cases i <;> simp [vec54, h0, h1, h2, h3]

lemma XA_mulVec (a b c d : ℤ) :
    (XA.map (Int.castRingHom ℚ)) *ᵥ vec54 a b c d
      = ![2 * (a : ℚ) / 5 + (d : ℚ), -2 * (b : ℚ) / 5 + (c : ℚ),
          -(b : ℚ) + 2 * (c : ℚ), -(a : ℚ) - 2 * (d : ℚ)] := by
  funext i
  fin_cases i <;>
    simp [XA, vec54, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma YA_mulVec (a b c d : ℤ) :
    (YA.map (Int.castRingHom ℚ)) *ᵥ vec54 a b c d
      = ![(b : ℚ) / 5, (a : ℚ) / 5, -(d : ℚ), -(c : ℚ)] := by
  funext i
  fin_cases i <;>
    simp [YA, vec54, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma XB_mulVec (a b c d : ℤ) :
    (XB.map (Int.castRingHom ℚ)) *ᵥ vec54 a b c d
      = ![2 * (a : ℚ) / 5 + (d : ℚ), -2 * (b : ℚ) / 5 + (c : ℚ),
          -(a : ℚ) - 2 * (d : ℚ), -(b : ℚ) + 2 * (c : ℚ)] := by
  funext i
  fin_cases i <;>
    simp [XB, vec54, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma YB_mulVec (a b c d : ℤ) :
    (YB.map (Int.castRingHom ℚ)) *ᵥ vec54 a b c d
      = ![(b : ℚ) / 5, (a : ℚ) / 5, -(c : ℚ), -(d : ℚ)] := by
  funext i
  fin_cases i <;>
    simp [YB, vec54, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma XC_mulVec (a b c d : ℤ) :
    (XC.map (Int.castRingHom ℚ)) *ᵥ vec54 a b c d
      = ![2 * (a : ℚ) / 5 + (d : ℚ), -2 * (b : ℚ) / 5 + (c : ℚ),
          (a : ℚ) + 2 * (d : ℚ), (b : ℚ) - 2 * (c : ℚ)] := by
  funext i
  fin_cases i <;>
    simp [XC, vec54, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma YC_mulVec (a b c d : ℤ) :
    (YC.map (Int.castRingHom ℚ)) *ᵥ vec54 a b c d
      = ![(b : ℚ) / 5, (a : ℚ) / 5, (c : ℚ), (d : ℚ)] := by
  funext i
  fin_cases i <;>
    simp [YC, vec54, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma xA_H5_mkA (x : L54.dualLattice) :
    AToH54 (L54.discAut xA (L54.mkA x)) = dAut (AToH54 (L54.mkA x)) := by
  rw [L54.discAut_mkA]
  change dualToH54 (L54.dualMap xA.1 xA.2 x) = dAut (dualToH54 x)
  have hq : (L54.dualMap xA.1 xA.2 x).1 = (XA.map (Int.castRingHom ℚ)) *ᵥ x.1 := by
    show L54.autQ xA.1 x.1 = _
    rw [L54.autQ_apply, AutLiftCore.EvenLattice.autMatrixQ, xA_mat]
  have h0 : k0 (L54.dualMap xA.1 xA.2 x) = 2 * k0 x + 5 * k2 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hq, dual_eq_vec54 x, XA_mulVec]
    simp
    ring
  have h1 : k1 (L54.dualMap xA.1 xA.2 x) = -2 * k1 x + 5 * k3 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hq, dual_eq_vec54 x, XA_mulVec]
    simp
    ring
  apply Prod.ext
  · change ((k0 (L54.dualMap xA.1 xA.2 x) : ℤ) : ZMod 5) = 2 * ((k0 x : ℤ) : ZMod 5)
    rw [h0]; push_cast
    rw [show (5 : ZMod 5) = 0 from by decide]
    ring
  · change ((k1 (L54.dualMap xA.1 xA.2 x) : ℤ) : ZMod 5) = 3 * ((k1 x : ℤ) : ZMod 5)
    rw [h1]; push_cast
    rw [show (5 : ZMod 5) = 0 from by decide, show (2 : ZMod 5) = -3 from by decide]
    ring

lemma yA_H5_mkA (x : L54.dualLattice) :
    AToH54 (L54.discAut yA (L54.mkA x)) = sAut (AToH54 (L54.mkA x)) := by
  rw [L54.discAut_mkA]
  change dualToH54 (L54.dualMap yA.1 yA.2 x) = sAut (dualToH54 x)
  have hq : (L54.dualMap yA.1 yA.2 x).1 = (YA.map (Int.castRingHom ℚ)) *ᵥ x.1 := by
    show L54.autQ yA.1 x.1 = _
    rw [L54.autQ_apply, AutLiftCore.EvenLattice.autMatrixQ, yA_mat]
  have h0 : k0 (L54.dualMap yA.1 yA.2 x) = k1 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hq, dual_eq_vec54 x, YA_mulVec]
    simp
    ring
  have h1 : k1 (L54.dualMap yA.1 yA.2 x) = k0 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hq, dual_eq_vec54 x, YA_mulVec]
    simp
    ring
  apply Prod.ext
  · change ((k0 (L54.dualMap yA.1 yA.2 x) : ℤ) : ZMod 5) = ((k1 x : ℤ) : ZMod 5)
    rw [h0]
  · change ((k1 (L54.dualMap yA.1 yA.2 x) : ℤ) : ZMod 5) = ((k0 x : ℤ) : ZMod 5)
    rw [h1]

lemma xB_H5_mkA (x : L54.dualLattice) :
    AToH54 (L54.discAut xB (L54.mkA x)) = dAut (AToH54 (L54.mkA x)) := by
  rw [L54.discAut_mkA]
  change dualToH54 (L54.dualMap xB.1 xB.2 x) = dAut (dualToH54 x)
  have hq : (L54.dualMap xB.1 xB.2 x).1 = (XB.map (Int.castRingHom ℚ)) *ᵥ x.1 := by
    show L54.autQ xB.1 x.1 = _
    rw [L54.autQ_apply, AutLiftCore.EvenLattice.autMatrixQ, xB_mat]
  have h0 : k0 (L54.dualMap xB.1 xB.2 x) = 2 * k0 x + 5 * k2 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hq, dual_eq_vec54 x, XB_mulVec]
    simp
    ring
  have h1 : k1 (L54.dualMap xB.1 xB.2 x) = -2 * k1 x + 5 * k3 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hq, dual_eq_vec54 x, XB_mulVec]
    simp
    ring
  apply Prod.ext
  · change ((k0 (L54.dualMap xB.1 xB.2 x) : ℤ) : ZMod 5) = 2 * ((k0 x : ℤ) : ZMod 5)
    rw [h0]; push_cast
    rw [show (5 : ZMod 5) = 0 from by decide]
    ring
  · change ((k1 (L54.dualMap xB.1 xB.2 x) : ℤ) : ZMod 5) = 3 * ((k1 x : ℤ) : ZMod 5)
    rw [h1]; push_cast
    rw [show (5 : ZMod 5) = 0 from by decide, show (2 : ZMod 5) = -3 from by decide]
    ring

lemma yB_H5_mkA (x : L54.dualLattice) :
    AToH54 (L54.discAut yB (L54.mkA x)) = sAut (AToH54 (L54.mkA x)) := by
  rw [L54.discAut_mkA]
  change dualToH54 (L54.dualMap yB.1 yB.2 x) = sAut (dualToH54 x)
  have hq : (L54.dualMap yB.1 yB.2 x).1 = (YB.map (Int.castRingHom ℚ)) *ᵥ x.1 := by
    show L54.autQ yB.1 x.1 = _
    rw [L54.autQ_apply, AutLiftCore.EvenLattice.autMatrixQ, yB_mat]
  have h0 : k0 (L54.dualMap yB.1 yB.2 x) = k1 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hq, dual_eq_vec54 x, YB_mulVec]
    simp
    ring
  have h1 : k1 (L54.dualMap yB.1 yB.2 x) = k0 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hq, dual_eq_vec54 x, YB_mulVec]
    simp
    ring
  apply Prod.ext
  · change ((k0 (L54.dualMap yB.1 yB.2 x) : ℤ) : ZMod 5) = ((k1 x : ℤ) : ZMod 5)
    rw [h0]
  · change ((k1 (L54.dualMap yB.1 yB.2 x) : ℤ) : ZMod 5) = ((k0 x : ℤ) : ZMod 5)
    rw [h1]

lemma xC_H5_mkA (x : L54.dualLattice) :
    AToH54 (L54.discAut xC (L54.mkA x)) = dAut (AToH54 (L54.mkA x)) := by
  rw [L54.discAut_mkA]
  change dualToH54 (L54.dualMap xC.1 xC.2 x) = dAut (dualToH54 x)
  have hq : (L54.dualMap xC.1 xC.2 x).1 = (XC.map (Int.castRingHom ℚ)) *ᵥ x.1 := by
    show L54.autQ xC.1 x.1 = _
    rw [L54.autQ_apply, AutLiftCore.EvenLattice.autMatrixQ, xC_mat]
  have h0 : k0 (L54.dualMap xC.1 xC.2 x) = 2 * k0 x + 5 * k2 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hq, dual_eq_vec54 x, XC_mulVec]
    simp
    ring
  have h1 : k1 (L54.dualMap xC.1 xC.2 x) = -2 * k1 x + 5 * k3 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hq, dual_eq_vec54 x, XC_mulVec]
    simp
    ring
  apply Prod.ext
  · change ((k0 (L54.dualMap xC.1 xC.2 x) : ℤ) : ZMod 5) = 2 * ((k0 x : ℤ) : ZMod 5)
    rw [h0]; push_cast
    rw [show (5 : ZMod 5) = 0 from by decide]
    ring
  · change ((k1 (L54.dualMap xC.1 xC.2 x) : ℤ) : ZMod 5) = 3 * ((k1 x : ℤ) : ZMod 5)
    rw [h1]; push_cast
    rw [show (5 : ZMod 5) = 0 from by decide, show (2 : ZMod 5) = -3 from by decide]
    ring

lemma yC_H5_mkA (x : L54.dualLattice) :
    AToH54 (L54.discAut yC (L54.mkA x)) = sAut (AToH54 (L54.mkA x)) := by
  rw [L54.discAut_mkA]
  change dualToH54 (L54.dualMap yC.1 yC.2 x) = sAut (dualToH54 x)
  have hq : (L54.dualMap yC.1 yC.2 x).1 = (YC.map (Int.castRingHom ℚ)) *ᵥ x.1 := by
    show L54.autQ yC.1 x.1 = _
    rw [L54.autQ_apply, AutLiftCore.EvenLattice.autMatrixQ, yC_mat]
  have h0 : k0 (L54.dualMap yC.1 yC.2 x) = k1 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k0_spec, hq, dual_eq_vec54 x, YC_mulVec]
    simp
    ring
  have h1 : k1 (L54.dualMap yC.1 yC.2 x) = k0 x := by
    apply Int.cast_injective (α := ℚ)
    rw [k1_spec, hq, dual_eq_vec54 x, YC_mulVec]
    simp
    ring
  apply Prod.ext
  · change ((k0 (L54.dualMap yC.1 yC.2 x) : ℤ) : ZMod 5) = ((k1 x : ℤ) : ZMod 5)
    rw [h0]
  · change ((k1 (L54.dualMap yC.1 yC.2 x) : ℤ) : ZMod 5) = ((k0 x : ℤ) : ZMod 5)
    rw [h1]

lemma lift_H5 (e : OL L54) (f : AddAut (Hm 5))
    (h : ∀ x : L54.dualLattice, AToH54 (L54.discAut e (L54.mkA x)) = f (AToH54 (L54.mkA x)))
    (a : L54.A) : AToH54 (L54.discAut e a) = f (AToH54 a) := by
  induction a using QuotientAddGroup.induction_on with
  | H x => exact h x

lemma qIso54_pi_xA : qIso54 (L54.pi xA) = dH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro b
  obtain ⟨x, hx⟩ := AToH54_surjective b
  rw [← hx]
  show AToH54Equiv (L54.discAut xA (AToH54Equiv.symm (AToH54Equiv x))) = dAut (AToH54Equiv x)
  rw [AddEquiv.symm_apply_apply]
  exact lift_H5 xA dAut xA_H5_mkA x

lemma qIso54_pi_yA : qIso54 (L54.pi yA) = sH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro b
  obtain ⟨x, hx⟩ := AToH54_surjective b
  rw [← hx]
  show AToH54Equiv (L54.discAut yA (AToH54Equiv.symm (AToH54Equiv x))) = sAut (AToH54Equiv x)
  rw [AddEquiv.symm_apply_apply]
  exact lift_H5 yA sAut yA_H5_mkA x

lemma qIso54_pi_xB : qIso54 (L54.pi xB) = dH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro b
  obtain ⟨x, hx⟩ := AToH54_surjective b
  rw [← hx]
  show AToH54Equiv (L54.discAut xB (AToH54Equiv.symm (AToH54Equiv x))) = dAut (AToH54Equiv x)
  rw [AddEquiv.symm_apply_apply]
  exact lift_H5 xB dAut xB_H5_mkA x

lemma qIso54_pi_yB : qIso54 (L54.pi yB) = sH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro b
  obtain ⟨x, hx⟩ := AToH54_surjective b
  rw [← hx]
  show AToH54Equiv (L54.discAut yB (AToH54Equiv.symm (AToH54Equiv x))) = sAut (AToH54Equiv x)
  rw [AddEquiv.symm_apply_apply]
  exact lift_H5 yB sAut yB_H5_mkA x

lemma qIso54_pi_xC : qIso54 (L54.pi xC) = dH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro b
  obtain ⟨x, hx⟩ := AToH54_surjective b
  rw [← hx]
  show AToH54Equiv (L54.discAut xC (AToH54Equiv.symm (AToH54Equiv x))) = dAut (AToH54Equiv x)
  rw [AddEquiv.symm_apply_apply]
  exact lift_H5 xC dAut xC_H5_mkA x

lemma qIso54_pi_yC : qIso54 (L54.pi yC) = sH := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro b
  obtain ⟨x, hx⟩ := AToH54_surjective b
  rw [← hx]
  show AToH54Equiv (L54.discAut yC (AToH54Equiv.symm (AToH54Equiv x))) = sAut (AToH54Equiv x)
  rw [AddEquiv.symm_apply_apply]
  exact lift_H5 yC sAut yC_H5_mkA x

/-! ## 7. `Q = Aut(H₅, q) ≅ D₈` -/

/-- The eight solutions of the structure equations over `ZMod 5`. -/
lemma sol5_classify (s : Sol 5) :
    (s.a ≠ 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.a * s.d = 1) ∨
      (s.a = 0 ∧ s.b ≠ 0 ∧ s.b * s.c = 1 ∧ s.d = 0) := by
  by_cases ha : s.a = 0
  · right
    have hbc : s.b * s.c = 1 := by
      have h := s.hadbc
      rw [ha, zero_mul, zero_add] at h
      exact h
    have hb : s.b ≠ 0 := by
      intro h
      rw [h, zero_mul] at hbc
      exact zero_ne_one hbc
    have hd : s.d = 0 := by
      rcases mul_eq_zero.mp s.hbd with h | h
      · exact absurd h hb
      · exact h
    exact ⟨ha, hb, hbc, hd⟩
  · left
    have hc : s.c = 0 := by
      rcases mul_eq_zero.mp s.hac with h | h
      · exact absurd h ha
      · exact h
    have had : s.a * s.d = 1 := by
      have h := s.hadbc
      rw [hc, mul_zero, add_zero] at h
      exact h
    have hb : s.b = 0 := by
      rcases mul_eq_zero.mp s.hbd with h | h
      · exact h
      · exfalso; rw [h, mul_zero] at had; exact zero_ne_one had
    exact ⟨ha, hb, hc, had⟩

lemma zmod5_exists_pow_two (u : ZMod 5) (hu : u ≠ 0) :
    ∃ i : ℕ, i < 4 ∧ (2 : ZMod 5) ^ i = u := by
  have h : ∀ u : ZMod 5, u ≠ 0 → u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by decide
  rcases h u hu with h | h | h | h
  · exact ⟨0, by norm_num, by rw [h]; decide⟩
  · exact ⟨1, by norm_num, by rw [h]; decide⟩
  · exact ⟨3, by norm_num, by rw [h]; decide⟩
  · exact ⟨2, by norm_num, by rw [h]; decide⟩

lemma nsmul_dH_apply (i : ℕ) (a b : ZMod 5) :
    ((i : ℕ) • dH).1 (a, b) = ((2 : ZMod 5) ^ i * a, (3 : ZMod 5) ^ i * b) := by
  have h : ((i : ℕ) • dH).1 = (i : ℕ) • dAut := rfl
  rw [h]
  exact nsmul_dAut_apply i a b

lemma QH5_ext {e f : QH 5} (h1 : e.1 (1, 0) = f.1 (1, 0)) (h2 : e.1 (0, 1) = f.1 (0, 1)) :
    e = f := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  obtain ⟨x1, x2⟩ := x
  rw [aut_apply_eq e.1 x1 x2, aut_apply_eq f.1 x1 x2, h1, h2]

lemma model_zero_apply (i : ℕ) (x : Hm 5) :
    ((i • dH + (0 : ℕ) • sH).1) x = ((i • dH).1) x := by
  simp

lemma model_one_apply (i : ℕ) (x : Hm 5) :
    ((i • dH + (1 : ℕ) • sH).1) x = ((i • dH).1) (sAut x) := by
  rw [AddSubgroup.coe_add, one_nsmul, AddAut.add_apply]
  rfl

/-- Every element of `Q = Aut(H₅, q)` is `i • dH + j • sH` with `i < 4`, `j < 2`. -/
theorem QH5_classify (e : QH 5) : ∃ i j : ℕ, i < 4 ∧ j < 2 ∧ e = i • dH + j • sH := by
  have hs := sol5_classify (toSol 5 e)
  have hL1 : e.1 (1, 0) = ((toSol 5 e).a, (toSol 5 e).c) := rfl
  have hL2 : e.1 (0, 1) = ((toSol 5 e).b, (toSol 5 e).d) := rfl
  have h23 : ∀ i : ℕ, (2 : ZMod 5) ^ i * 3 ^ i = 1 := by
    intro i
    rw [← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow]
  have hne2 : ∀ i : ℕ, (2 : ZMod 5) ^ i ≠ 0 := by
    intro i h
    have h1 := h23 i
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  rcases hs with ⟨hane, hb0, hc0, had⟩ | ⟨ha0, hbne, hbc, hd0⟩
  · obtain ⟨i, hi, hpow⟩ := zmod5_exists_pow_two (toSol 5 e).a hane
    have hd3 : (toSol 5 e).d = (3 : ZMod 5) ^ i := by
      have h1 : (2 : ZMod 5) ^ i * (toSol 5 e).d = (2 : ZMod 5) ^ i * 3 ^ i := by
        rw [h23 i, hpow]; exact had
      exact mul_left_cancel₀ (hne2 i) h1
    refine ⟨i, 0, hi, by norm_num, ?_⟩
    apply QH5_ext
    · rw [hL1]
      rw [show ((i • dH + (0 : ℕ) • sH).1) (1, 0) = ((i • dH).1) (1, 0) from
        model_zero_apply i (1, 0)]
      rw [nsmul_dH_apply]
      apply Prod.ext
      · show (toSol 5 e).a = (2 : ZMod 5) ^ i * 1
        rw [hpow, mul_one]
      · show (toSol 5 e).c = (3 : ZMod 5) ^ i * 0
        rw [hc0, mul_zero]
    · rw [hL2]
      rw [show ((i • dH + (0 : ℕ) • sH).1) (0, 1) = ((i • dH).1) (0, 1) from
        model_zero_apply i (0, 1)]
      rw [nsmul_dH_apply]
      apply Prod.ext
      · show (toSol 5 e).b = (2 : ZMod 5) ^ i * 0
        rw [hb0, mul_zero]
      · show (toSol 5 e).d = (3 : ZMod 5) ^ i * 1
        rw [hd3, mul_one]
  · obtain ⟨i, hi, hpow⟩ := zmod5_exists_pow_two (toSol 5 e).b hbne
    have hc3 : (toSol 5 e).c = (3 : ZMod 5) ^ i := by
      have h1 : (2 : ZMod 5) ^ i * (toSol 5 e).c = (2 : ZMod 5) ^ i * 3 ^ i := by
        rw [h23 i, hpow]; exact hbc
      exact mul_left_cancel₀ (hne2 i) h1
    refine ⟨i, 1, hi, by norm_num, ?_⟩
    apply QH5_ext
    · rw [hL1]
      rw [show ((i • dH + (1 : ℕ) • sH).1) (1, 0) = ((i • dH).1) (sAut (1, 0)) from
        model_one_apply i (1, 0)]
      have hs1 : sAut (1, 0) = ((0 : ZMod 5), (1 : ZMod 5)) := rfl
      rw [hs1, nsmul_dH_apply]
      apply Prod.ext
      · show (toSol 5 e).a = (2 : ZMod 5) ^ i * 0
        rw [ha0, mul_zero]
      · show (toSol 5 e).c = (3 : ZMod 5) ^ i * 1
        rw [hc3, mul_one]
    · rw [hL2]
      rw [show ((i • dH + (1 : ℕ) • sH).1) (0, 1) = ((i • dH).1) (sAut (0, 1)) from
        model_one_apply i (0, 1)]
      have hs2 : sAut (0, 1) = ((1 : ZMod 5), (0 : ZMod 5)) := rfl
      rw [hs2, nsmul_dH_apply]
      apply Prod.ext
      · show (toSol 5 e).b = (2 : ZMod 5) ^ i * 1
        rw [hpow, mul_one]
      · show (toSol 5 e).d = (3 : ZMod 5) ^ i * 0
        rw [hd0, mul_zero]

/-! ## 8. Surjectivity of `π` for `5U ⊕ U` -/

theorem L54_pi_surjective : L54.PiSurjective := by
  intro q
  obtain ⟨i, j, hi, hj, hq⟩ := QH5_classify (qIso54 q)
  have hpi : ∀ n : ℕ, qIso54 (L54.pi ((n : ℕ) • xA)) = (n : ℕ) • dH := by
    intro n
    have h1 : L54.pi ((n : ℕ) • xA) = (n : ℕ) • L54.pi xA := map_nsmul L54.pi n xA
    rw [h1, map_nsmul, qIso54_pi_xA]
  have hpiY : ∀ n : ℕ, qIso54 (L54.pi ((n : ℕ) • yA)) = (n : ℕ) • sH := by
    intro n
    have h1 : L54.pi ((n : ℕ) • yA) = (n : ℕ) • L54.pi yA := map_nsmul L54.pi n yA
    rw [h1, map_nsmul, qIso54_pi_yA]
  refine ⟨i • xA + j • yA, ?_⟩
  apply qIso54.injective
  rw [map_add, map_add, hpi i, hpiY j, hq]


/-! ## 10. Uniqueness of the normal form and `|Q| = 8` -/

lemma coe_nsmul_dH (a : ℕ) : ((a • dH : QH 5).1) = (a : ℕ) • dAut := rfl

lemma coe_sH : ((sH : QH 5).1) = sAut := rfl

lemma model54_eval1 (a b : ℕ) (hb : b < 2) :
    ((a • dH + b • sH : QH 5).1 (1, 0))
      = if b = 0 then ((2 : ZMod 5) ^ a, (0 : ZMod 5)) else ((0 : ZMod 5), (3 : ZMod 5) ^ a) := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · simp only [zero_nsmul, add_zero, if_true]
    rw [coe_nsmul_dH, nsmul_dAut_apply]
    simp
  · simp only [one_nsmul, if_false, one_ne_zero]
    rw [AddSubgroup.coe_add, AddAut.add_apply, coe_nsmul_dH, coe_sH]
    have hs : sAut (1, 0) = ((0 : ZMod 5), (1 : ZMod 5)) := rfl
    rw [hs, nsmul_dAut_apply]
    simp

lemma model54_eval2 (a b : ℕ) (hb : b < 2) :
    ((a • dH + b • sH : QH 5).1 (0, 1))
      = if b = 0 then ((0 : ZMod 5), (3 : ZMod 5) ^ a) else ((2 : ZMod 5) ^ a, (0 : ZMod 5)) := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · simp only [zero_nsmul, add_zero, if_true]
    rw [coe_nsmul_dH, nsmul_dAut_apply]
    simp
  · simp only [one_nsmul, if_false, one_ne_zero]
    rw [AddSubgroup.coe_add, AddAut.add_apply, coe_nsmul_dH, coe_sH]
    have hs : sAut (0, 1) = ((1 : ZMod 5), (0 : ZMod 5)) := rfl
    rw [hs, nsmul_dAut_apply]
    simp

lemma classify_unique {i i' j j' : ℕ} (hi : i < 4) (hj : j < 2) (hi' : i' < 4) (hj' : j' < 2)
    (h : i • dH + j • sH = i' • dH + j' • sH) : i = i' ∧ j = j' := by
  have h1 := congrArg (fun e : QH 5 => e.1 (1, 0)) h
  have h2 := congrArg (fun e : QH 5 => e.1 (0, 1)) h
  rw [model54_eval1 i j hj, model54_eval1 i' j' hj'] at h1
  rw [model54_eval2 i j hj, model54_eval2 i' j' hj'] at h2
  have h2ne : ∀ a : ℕ, a < 4 → (2 : ZMod 5) ^ a ≠ 0 := by
    intro a ha; interval_cases a <;> decide
  have h3ne : ∀ a : ℕ, a < 4 → (3 : ZMod 5) ^ a ≠ 0 := by
    intro a ha; interval_cases a <;> decide
  have hinj2 : ∀ a a' : ℕ, a < 4 → a' < 4 → (2 : ZMod 5) ^ a = (2 : ZMod 5) ^ a' → a = a' := by
    intro a a' ha ha' he
    interval_cases a <;> interval_cases a' <;> first | rfl | exact absurd he (by decide)
  have hinj3 : ∀ a a' : ℕ, a < 4 → a' < 4 → (3 : ZMod 5) ^ a = (3 : ZMod 5) ^ a' → a = a' := by
    intro a a' ha ha' he
    interval_cases a <;> interval_cases a' <;> first | rfl | exact absurd he (by decide)
  by_cases hj0 : j = 0 <;> by_cases hj0' : j' = 0
  · rw [if_pos hj0] at h1
    rw [if_pos hj0'] at h1
    rw [Prod.mk.injEq] at h1
    exact ⟨hinj2 i i' hi hi' h1.1, by omega⟩
  · rw [if_pos hj0] at h1
    rw [if_neg hj0'] at h1
    rw [Prod.mk.injEq] at h1
    exact absurd h1.2.symm (h3ne i' hi')
  · rw [if_neg hj0] at h1
    rw [if_pos hj0'] at h1
    rw [Prod.mk.injEq] at h1
    exact absurd h1.1.symm (h2ne i' hi')
  · rw [if_neg hj0] at h2
    rw [if_neg hj0'] at h2
    rw [Prod.mk.injEq] at h2
    exact ⟨hinj2 i i' hi hi' h2.1, by omega⟩

/-- The eight elements `i • dH + j • sH` exhaust `Q` with `i < 4`, `j < 2`. -/
noncomputable def model54Equiv : Fin 4 × Fin 2 ≃ QH 5 :=
  Equiv.ofBijective (fun p : Fin 4 × Fin 2 => (p.1 : ℕ) • dH + (p.2 : ℕ) • sH)
    ⟨fun p q h => by
        obtain ⟨i, j⟩ := p
        obtain ⟨i', j'⟩ := q
        obtain ⟨h1, h2⟩ := classify_unique i.isLt j.isLt i'.isLt j'.isLt h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2),
      fun e => by
        obtain ⟨i, j, hi, hj, he⟩ := QH5_classify e
        exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), he.symm⟩⟩

/-- `|Q| = |Aut(H₅, q)| = 8`. -/
theorem card_QH5 : Fintype.card (QH 5) = 8 := by
  rw [← Fintype.card_congr model54Equiv]
  simp

#print axioms card_QH5
#print axioms classify_unique

/-! ## 9. Summary statement for Appendix A.5 -/

/-- Paper B, Appendix A.5 (`app:apps`) / §4.2 "Applications":
`|Q| = 8` (`Q = Aut(H₅,q) ≅ D₈`, with normal forms `i • dH + j • sH`, `i < 4`, `j < 2`),
and the three explicit isometry pairs `(X_t, Y_t)` of `5U ⊕ U` each lift the
generators `(dH, sH)`; in particular `π : O(5U ⊕ U) → Q` is surjective. -/
theorem appApps_summary :
    Fintype.card (QH 5) = 8 ∧
      (∀ e : QH 5, ∃ i j : ℕ, i < 4 ∧ j < 2 ∧ e = i • dH + j • sH) ∧
      (qIso54 (L54.pi xA) = dH ∧ qIso54 (L54.pi yA) = sH) ∧
      (qIso54 (L54.pi xB) = dH ∧ qIso54 (L54.pi yB) = sH) ∧
      (qIso54 (L54.pi xC) = dH ∧ qIso54 (L54.pi yC) = sH) ∧
      L54.PiSurjective ∧
      XA.det = 1 ∧ YA.det = 1 ∧ XB.det = -1 ∧ YB.det = -1 ∧ XC.det = -1 ∧ YC.det = -1 :=
  ⟨card_QH5, QH5_classify, ⟨qIso54_pi_xA, qIso54_pi_yA⟩, ⟨qIso54_pi_xB, qIso54_pi_yB⟩,
    ⟨qIso54_pi_xC, qIso54_pi_yC⟩, L54_pi_surjective,
    XA_det, YA_det, XB_det, YB_det, XC_det, YC_det⟩

#print axioms appApps_summary
#print axioms QH5_classify
#print axioms L54_pi_surjective
#print axioms qIso54_pi_xA
#print axioms qIso54_pi_yC





open AutLiftCore AutLiftCore.EvenLattice PaperB PaperB.Thm54
open Matrix

/-! ## 11. Explicit sections of the Aut-lift for `5U ⊕ U`

The paper's §4.2 (Applications) records "the three explicit sections of `5U ⊕ U`"
given by the three pairs `(X_t, Y_t)` of isometries.  The committed file
`PaperB_AppApps.lean` stops at surjectivity of `π`; here we close the gap and
produce the three additive sections `Q → O(5U ⊕ U)` explicitly. -/

/-! ### Normal forms in dihedral groups -/

lemma nsmul_mod_of_four {G : Type*} [AddGroup G] (d : G) (hd4 : (4 : ℕ) • d = 0)
    (m : ℕ) : m • d = (m % 4) • d := by
  have hmul : ∀ q : ℕ, (4 * q) • d = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_nsmul, ih, hd4, add_zero]
  calc m • d = (m % 4 + 4 * (m / 4)) • d := by rw [Nat.mod_add_div]
    _ = (m % 4) • d + (4 * (m / 4)) • d := by rw [add_nsmul]
    _ = (m % 4) • d := by rw [hmul, add_zero]

lemma nsmul_mod_of_two {G : Type*} [AddGroup G] (s : G) (hs2 : (2 : ℕ) • s = 0)
    (m : ℕ) : m • s = (m % 2) • s := by
  have hmul : ∀ q : ℕ, (2 * q) • s = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_nsmul, ih, hs2, add_zero]
  calc m • s = (m % 2 + 2 * (m / 2)) • s := by rw [Nat.mod_add_div]
    _ = (m % 2) • s + (2 * (m / 2)) • s := by rw [add_nsmul]
    _ = (m % 2) • s := by rw [hmul, add_zero]

/-- `-(a + b) = -b + -a` in any (not necessarily commutative) additive group. -/
lemma neg_add_rev' {G : Type*} [AddGroup G] (a b : G) : -(a + b) = -b + -a := by
  have h : (a + b) + (-b + -a) = 0 := by
    rw [add_assoc, ← add_assoc b (-b) (-a), add_neg_cancel, zero_add, add_neg_cancel]
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-b + -a)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-b + -a) := (add_assoc _ _ _).symm
    _ = -b + -a := by rw [neg_add_cancel, zero_add]

/-- Normal-form addition in a dihedral group with generators `d` (order dividing `4`)
and `s` (order dividing `2`) satisfying `s + d + s = -d`. -/
lemma nf_add {G : Type*} [AddGroup G] (d s : G)
    (hd4 : (4 : ℕ) • d = 0) (hs2 : (2 : ℕ) • s = 0) (hconj : s + d + s = -d)
    {i i' j j' : ℕ} (hi : i < 4) (hi' : i' < 4) (hj : j < 2) (hj' : j' < 2) :
    (i • d + j • s) + (i' • d + j' • s)
      = ((if j = 0 then (i + i') % 4 else (i + 4 - i') % 4) • d
          + ((j + j') % 2) • s) := by
  have hs' : s + s = 0 := by rwa [two_nsmul] at hs2
  have hsneg : -s = s := by
    calc -s = -s + 0 := (add_zero _).symm
      _ = -s + (s + s) := by rw [hs']
      _ = (-s + s) + s := by rw [add_assoc]
      _ = s := by rw [neg_add_cancel, zero_add]
  have hconj' : s + d = -d + s := by
    have h := congrArg (fun x : G => x + (-s)) hconj
    calc s + d = (s + d + s) + (-s) := by rw [add_assoc, add_neg_cancel, add_zero]
      _ = -d + -s := h
      _ = -d + s := by rw [hsneg]
  have hdcomm : ∀ k : ℕ, d + k • d = (k + 1) • d := by
    intro k
    simpa [one_nsmul, Nat.add_comm] using (add_nsmul d 1 k).symm
  have hcomm : ∀ k : ℕ, s + k • d = -(k • d) + s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [succ_nsmul, ← add_assoc, ih, add_assoc, hconj', ← add_assoc]
        congr 1
        have hswap : k • d + d = d + k • d := by
          rw [← succ_nsmul, hdcomm k]
        rw [hswap, neg_add_rev']
  rcases (by omega : j = 0 ∨ j = 1) with hj0 | hj1
  · subst hj0
    rw [if_pos rfl, zero_nsmul, add_zero]
    rw [← add_assoc, ← add_nsmul, nsmul_mod_of_four d hd4 (i + i')]
    simp [Nat.mod_eq_of_lt hj']
  · subst hj1
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    have h4i : (4 - i') • d = -(i' • d) := by
      have hsum : i' • d + (4 - i') • d = 0 := by
        rw [← add_nsmul, show i' + (4 - i') = 4 by omega, hd4]
      calc (4 - i') • d = 0 + (4 - i') • d := (zero_add _).symm
        _ = (-(i' • d) + i' • d) + (4 - i') • d := by rw [neg_add_cancel]
        _ = -(i' • d) + (i' • d + (4 - i') • d) := by rw [add_assoc]
        _ = -(i' • d) + 0 := by rw [hsum]
        _ = -(i' • d) := by rw [add_zero]
    have hL : (i • d + 1 • s) + (i' • d + j' • s)
        = (i • d + (4 - i') • d) + (1 + j') • s := by
      rw [one_nsmul]
      calc (i • d + s) + (i' • d + j' • s)
          = i • d + (s + (i' • d + j' • s)) := by rw [add_assoc]
        _ = i • d + ((s + i' • d) + j' • s) := by
              rw [← add_assoc s (i' • d) (j' • s)]
        _ = i • d + ((-(i' • d) + s) + j' • s) := by rw [hcomm i']
        _ = i • d + (-(i' • d) + (s + j' • s)) := by rw [add_assoc]
        _ = (i • d + -(i' • d)) + (s + j' • s) := by rw [← add_assoc]
        _ = (i • d + (4 - i') • d) + (1 + j') • s := by
              rw [h4i]
              congr 1
              nth_rewrite 1 [← one_nsmul s]
              rw [← add_nsmul]
    rw [hL, ← add_nsmul, show i + (4 - i') = i + 4 - i' by omega,
      nsmul_mod_of_four d hd4, nsmul_mod_of_two s hs2]

/-! ### Normal-form coordinates on `Q = Aut(H₅, q) ≅ D₈` -/

noncomputable def nfI (e : QH 5) : ℕ := Classical.choose (QH5_classify e)

lemma nfI_spec (e : QH 5) :
    ∃ j : ℕ, nfI e < 4 ∧ j < 2 ∧ e = nfI e • dH + j • sH :=
  Classical.choose_spec (QH5_classify e)

noncomputable def nfJ (e : QH 5) : ℕ := Classical.choose (nfI_spec e)

lemma nf_spec (e : QH 5) :
    nfI e < 4 ∧ nfJ e < 2 ∧ e = nfI e • dH + nfJ e • sH :=
  Classical.choose_spec (nfI_spec e)

lemma nfI_nsmul_add (i j : ℕ) (hi : i < 4) (hj : j < 2) :
    nfI (i • dH + j • sH) = i ∧ nfJ (i • dH + j • sH) = j := by
  obtain ⟨hi', hj', he'⟩ := nf_spec (i • dH + j • sH)
  exact classify_unique hi' hj' hi hj he'.symm

/-- The function `D₈ → G` attached to two elements `x, y ∈ G` satisfying the
dihedral relations `4x = 0`, `2y = 0`, `y + x + y = -x`. -/
noncomputable def secFun (x y : OL L54) (e : QH 5) : OL L54 :=
  nfI e • x + nfJ e • y

noncomputable def secGen (x y : OL L54) (hx4 : (4 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0)
    (hconj : y + x + y = -x) : QH 5 →+ OL L54 where
  toFun := secFun x y
  map_zero' := by
    obtain ⟨h1, h2, h3⟩ := nf_spec 0
    obtain ⟨hI, hJ⟩ := classify_unique (i := 0) (j := 0) (i' := nfI 0) (j' := nfJ 0)
      (by norm_num) (by norm_num) h1 h2 (by simpa using h3)
    show nfI 0 • x + nfJ 0 • y = 0
    rw [show nfI 0 = 0 from hI.symm, show nfJ 0 = 0 from hJ.symm]
    simp
  map_add' := by
    intro e f
    obtain ⟨hi, hj, he⟩ := nf_spec e
    obtain ⟨hi', hj', hf⟩ := nf_spec f
    set n : ℕ := if nfJ e = 0 then (nfI e + nfI f) % 4 else (nfI e + 4 - nfI f) % 4
      with hn
    set m : ℕ := (nfJ e + nfJ f) % 2 with hm
    have hn_lt : n < 4 := by
      rw [hn]; split_ifs <;> exact Nat.mod_lt _ (by norm_num)
    have hm_lt : m < 2 := by
      rw [hm]; exact Nat.mod_lt _ (by norm_num)
    have hnf : e + f = n • dH + m • sH := by
      rw [he, hf, hn, hm]
      exact nf_add dH sH dH_four sH_two sH_dH_sH hi hi' hj hj'
    have hef := (nf_spec (e + f)).2.2
    obtain ⟨hI, hJ⟩ :=
      classify_unique hn_lt hm_lt (nf_spec (e + f)).1 (nf_spec (e + f)).2.1
        (by rw [← hnf]; exact hef)
    change nfI (e + f) • x + nfJ (e + f) • y
      = (nfI e • x + nfJ e • y) + (nfI f • x + nfJ f • y)
    rw [← hI, ← hJ, hn, hm]
    exact (nf_add x y hx4 hy2 hconj hi hi' hj hj').symm

lemma secGen_apply (x y : OL L54) (hx4 : (4 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0)
    (hconj : y + x + y = -x) (e : QH 5) :
    secGen x y hx4 hy2 hconj e = nfI e • x + nfJ e • y := rfl

/-! ### The three sections attached to the pairs `(X_A,Y_A)`, `(X_B,Y_B)`, `(X_C,Y_C)` -/

noncomputable def secA : QH 5 →+ OL L54 := secGen xA yA xA_four yA_two yA_conj
noncomputable def secB : QH 5 →+ OL L54 := secGen xB yB xB_four yB_two yB_conj
noncomputable def secC : QH 5 →+ OL L54 := secGen xC yC xC_four yC_two yC_conj

lemma pi_secGen_apply (x y : OL L54) (hx4 : (4 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0)
    (hconj : y + x + y = -x)
    (hx : qIso54 (L54.pi x) = dH) (hy : qIso54 (L54.pi y) = sH) (e : QH 5) :
    qIso54 (L54.pi (secGen x y hx4 hy2 hconj e)) = e := by
  obtain ⟨hi, hj, he⟩ := nf_spec e
  calc qIso54 (L54.pi (secGen x y hx4 hy2 hconj e))
      = qIso54 (L54.pi (nfI e • x + nfJ e • y)) := by rw [secGen_apply]
    _ = qIso54 (nfI e • L54.pi x + nfJ e • L54.pi y) := by
          simp only [map_add, map_nsmul]
    _ = nfI e • qIso54 (L54.pi x) + nfJ e • qIso54 (L54.pi y) := by
          simp only [map_add, map_nsmul]
    _ = nfI e • dH + nfJ e • sH := by rw [hx, hy]
    _ = e := he.symm

lemma pi_secA_apply (e : QH 5) : qIso54 (L54.pi (secA e)) = e :=
  pi_secGen_apply xA yA xA_four yA_two yA_conj qIso54_pi_xA qIso54_pi_yA e

lemma pi_secB_apply (e : QH 5) : qIso54 (L54.pi (secB e)) = e :=
  pi_secGen_apply xB yB xB_four yB_two yB_conj qIso54_pi_xB qIso54_pi_yB e

lemma pi_secC_apply (e : QH 5) : qIso54 (L54.pi (secC e)) = e :=
  pi_secGen_apply xC yC xC_four yC_two yC_conj qIso54_pi_xC qIso54_pi_yC e

/-- The section `Q → O(5U ⊕ U)` attached to the pair `(X_A, Y_A)`. -/
noncomputable def sectionA : PaperB.QAut L54.discForm →+ OL L54 :=
  secA.comp qIso54.toAddMonoidHom
/-- The section attached to `(X_B, Y_B)`. -/
noncomputable def sectionB : PaperB.QAut L54.discForm →+ OL L54 :=
  secB.comp qIso54.toAddMonoidHom
/-- The section attached to `(X_C, Y_C)`. -/
noncomputable def sectionC : PaperB.QAut L54.discForm →+ OL L54 :=
  secC.comp qIso54.toAddMonoidHom

lemma sectionA_spec : L54.pi.comp sectionA = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro q
  change L54.pi (secA (qIso54 q)) = q
  apply qIso54.injective
  rw [pi_secA_apply]

lemma sectionB_spec : L54.pi.comp sectionB = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro q
  change L54.pi (secB (qIso54 q)) = q
  apply qIso54.injective
  rw [pi_secB_apply]

lemma sectionC_spec : L54.pi.comp sectionC = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro q
  change L54.pi (secC (qIso54 q)) = q
  apply qIso54.injective
  rw [pi_secC_apply]

/-- The Aut-lift exact sequence (1.1) splits for `L = 5U ⊕ U`. -/
theorem L54_splits : L54.Splits := ⟨sectionA, sectionA_spec⟩

lemma secGen_dH (x y : OL L54) (hx4 : (4 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0)
    (hconj : y + x + y = -x) :
    secGen x y hx4 hy2 hconj dH = x := by
  have h := nfI_nsmul_add 1 0 (by norm_num) (by norm_num)
  simp only [one_nsmul, zero_nsmul, add_zero] at h
  rw [secGen_apply, h.1, h.2]
  simp

lemma secGen_sH (x y : OL L54) (hx4 : (4 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0)
    (hconj : y + x + y = -x) :
    secGen x y hx4 hy2 hconj sH = y := by
  have h := nfI_nsmul_add 0 1 (by norm_num) (by norm_num)
  simp only [zero_nsmul, one_nsmul, zero_add] at h
  rw [secGen_apply, h.1, h.2]
  simp

lemma sectionA_dH : sectionA (qIso54.symm dH) = xA := by
  change secA (qIso54 (qIso54.symm dH)) = xA
  rw [AddEquiv.apply_symm_apply]
  exact secGen_dH xA yA xA_four yA_two yA_conj

lemma sectionA_sH : sectionA (qIso54.symm sH) = yA := by
  change secA (qIso54 (qIso54.symm sH)) = yA
  rw [AddEquiv.apply_symm_apply]
  exact secGen_sH xA yA xA_four yA_two yA_conj

lemma sectionB_dH : sectionB (qIso54.symm dH) = xB := by
  change secB (qIso54 (qIso54.symm dH)) = xB
  rw [AddEquiv.apply_symm_apply]
  exact secGen_dH xB yB xB_four yB_two yB_conj

lemma sectionB_sH : sectionB (qIso54.symm sH) = yB := by
  change secB (qIso54 (qIso54.symm sH)) = yB
  rw [AddEquiv.apply_symm_apply]
  exact secGen_sH xB yB xB_four yB_two yB_conj

lemma sectionC_dH : sectionC (qIso54.symm dH) = xC := by
  change secC (qIso54 (qIso54.symm dH)) = xC
  rw [AddEquiv.apply_symm_apply]
  exact secGen_dH xC yC xC_four yC_two yC_conj

lemma sectionC_sH : sectionC (qIso54.symm sH) = yC := by
  change secC (qIso54 (qIso54.symm sH)) = yC
  rw [AddEquiv.apply_symm_apply]
  exact secGen_sH xC yC xC_four yC_two yC_conj

lemma xA_ne_xB : xA ≠ xB := by
  intro h
  have hmat : XA = XB := by rw [← xA_mat, ← xB_mat, h]
  have h20 := congrFun (congrFun hmat (2 : Fin 4)) (0 : Fin 4)
  simp [XA, XB] at h20

lemma xA_ne_xC : xA ≠ xC := by
  intro h
  have hmat : XA = XC := by rw [← xA_mat, ← xC_mat, h]
  have h20 := congrFun (congrFun hmat (2 : Fin 4)) (0 : Fin 4)
  simp [XA, XC] at h20

lemma xB_ne_xC : xB ≠ xC := by
  intro h
  have hmat : XB = XC := by rw [← xB_mat, ← xC_mat, h]
  have h20 := congrFun (congrFun hmat (2 : Fin 4)) (0 : Fin 4)
  simp [XB, XC] at h20

lemma sectionA_ne_sectionB : sectionA ≠ sectionB := by
  intro h
  have h' := DFunLike.congr_fun h (qIso54.symm dH)
  rw [sectionA_dH, sectionB_dH] at h'
  exact xA_ne_xB h'

lemma sectionA_ne_sectionC : sectionA ≠ sectionC := by
  intro h
  have h' := DFunLike.congr_fun h (qIso54.symm dH)
  rw [sectionA_dH, sectionC_dH] at h'
  exact xA_ne_xC h'

lemma sectionB_ne_sectionC : sectionB ≠ sectionC := by
  intro h
  have h' := DFunLike.congr_fun h (qIso54.symm dH)
  rw [sectionB_dH, sectionC_dH] at h'
  exact xB_ne_xC h'

/-- Paper B, §4.2 (Applications) / Appendix A.5: the three explicit sections of
`5U ⊕ U` attached to the pairs `(X_t, Y_t)` (`t = A, B, C`); each is a section of
`π : O(5U ⊕ U) → Q`, maps the generators `(d, S)` of `Q ≅ D₈` to the corresponding
explicit isometries, and the three sections are pairwise distinct. -/
theorem appAppsSplits_summary :
    L54.Splits ∧
      (∀ q, L54.pi (sectionA q) = q) ∧
      (∀ q, L54.pi (sectionB q) = q) ∧
      (∀ q, L54.pi (sectionC q) = q) ∧
      sectionA (qIso54.symm dH) = xA ∧ sectionA (qIso54.symm sH) = yA ∧
      sectionB (qIso54.symm dH) = xB ∧ sectionB (qIso54.symm sH) = yB ∧
      sectionC (qIso54.symm dH) = xC ∧ sectionC (qIso54.symm sH) = yC ∧
      sectionA ≠ sectionB ∧ sectionA ≠ sectionC ∧ sectionB ≠ sectionC := by
  refine ⟨L54_splits, ?_, ?_, ?_, sectionA_dH, sectionA_sH, sectionB_dH, sectionB_sH,
    sectionC_dH, sectionC_sH, sectionA_ne_sectionB, sectionA_ne_sectionC,
    sectionB_ne_sectionC⟩
  · intro q
    simpa using DFunLike.congr_fun sectionA_spec q
  · intro q
    simpa using DFunLike.congr_fun sectionB_spec q
  · intro q
    simpa using DFunLike.congr_fun sectionC_spec q

#print axioms appAppsSplits_summary
#print axioms L54_splits
#print axioms pi_secA_apply
#print axioms sectionA_dH
#print axioms sectionA_ne_sectionB

end PaperBApps
