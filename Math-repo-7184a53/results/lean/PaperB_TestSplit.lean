/-
  Paper B, Theorem `thm:test` (§4.1, "Test forms") — the definite failures of surjectivity.

  Self-contained file (Mathlib only).  It formalises:

  (A) the `D_12` half of Theorem `thm:test`(2):
      * `qF1` : the test form `F_1` on `(ℤ/2)²`, `q(x,y) = (x²+xy+y²)/2`
        (`qF1_eq_half`: all nonzero values are `1/2`);
      * `D12` : the root lattice `D_12` (Cartan matrix `cartanD12`), the explicit
        integer matrix `D2 = 2 G^{-1}` (`cartanD12_mul_D2`) and the resulting four
        classes `cl j` of `A_{D_12}`;
      * `D12_discForm_isometric_F1 : ∀ u, D12.discForm (eD u) = qF1 u` for an additive
        equivalence `eD : (ZMod 2 × ZMod 2) ≃+ D12.A` — i.e. `A_{D_12} ≅ F_1`;
      * `D12_pi_fixes_aD` (every `g ∈ O(D_12)` fixes `aD = [e_1]`, proved via the
        ambient simple-root matrix `A` with `AᵀA = G` and `class_eq_aD_of_norm_one`:
        `e_1` is the unique coset representative of squared length `1`),
        `D12_pi_gSwap_cD` and `D12_pi_range_card : Nat.card D12.pi.range = 2`
        (the image is `{1, π(gSwap)}`, `gSwap` = diagram involution),
        `D12_not_surjective : ¬ D12.PiSurjective`.

  (B) the discriminant-form half of the `-E_7 ⊕ ⟨-6⟩` clause of Theorem `thm:test`(2):
      * `E7L` : the rank-8 lattice `-E_7 ⊕ ⟨-6⟩` (Gram matrix `gramE7`), with
        `D6 = 6 G^{-1}` (`gramE7_mul_D6`) and the classes `uE j`, `aE = uE 3`,
        `vE = uE 7` of `A_{E_7L}`, plus `bE = 3 vE`, `cE = 2 vE` and their q-values
        (`discForm_aE = 1/4`, `discForm_bE = 1/4`, `discForm_cE = 2/3`);
      * `qA` : the order-12 form on `(ℤ/2)² × ℤ/3`, `q = x²/4 + y²/4 + 2z²/3`;
      * `E7_discForm_isometric_A : ∀ u, E7L.discForm (eE u) = qA u` for
        `eE : (ZMod 2 × ZMod 2 × ZMod 3) ≃+ E7L.A` — i.e. `A_{-E_7 ⊕ ⟨-6⟩} ≅ A`.

  NOT formalised in this file (reported honestly): the signature `(12,0)` / rank-8
  definiteness statements; the identifications `Aut(F_1) ≅ S_3` (order 6) and
  `Aut(A) ≅ V_4` (order 4); the image computation `image = C_2 < V_4` for
  `-E_7 ⊕ ⟨-6⟩`; clause (3) of Theorem `thm:test` (the split lattices `D_4 ⊕ E_8` and
  `(-D_6) ⊕ (-A_2)`); clause (1) (indefinite lattices split — depends on Nikulin
  uniqueness); and Theorem `thm:h1` (§4.2; depends on Kneser–GHS).

  The first part of the file (before `namespace PaperB.TestForms` with `qF1`) is the
  committed PaperB_Setup.lean development (Paper B §1–§3: even lattices, discriminant
  form, `O(L)`, `QAut`, `π`, the exact sequence (1.1), Props 3.1–3.2), copied verbatim.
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



open Matrix

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

lemma bilinQ_ofInt_eq_dotProduct (v : L.VQ) (y : L.LZ) :
    L.bilinQ v (L.ofInt y) = L.ofInt y ⬝ᵥ (L.GQ *ᵥ v) := by
  have h1 : L.GQ *ᵥ L.ofInt y = fun i => ∑ j, (L.G i j : ℚ) * (y j : ℚ) := by
    funext i
    rw [L.GQ_mulVec_ofInt]
    simp only [ofInt_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  have h2 : ∀ j, (L.GQ *ᵥ v) j = ∑ i, (L.G j i : ℚ) * v i := by
    intro j; simp [Matrix.mulVec, dotProduct, GQ]
  rw [L.bilinQ_apply', h1]
  simp only [dotProduct, h2, Finset.mul_sum, ofInt_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hsym : L.G i j = L.G j i := (congr_fun (congr_fun L.symm i) j).symm
  rw [hsym]; ring

lemma mem_dualLattice_iff_int (v : L.VQ) :
    v ∈ L.dualLattice ↔ ∀ i, ∃ m : ℤ, (L.GQ *ᵥ v) i = (m : ℚ) := by
  constructor
  · intro hv i
    obtain ⟨m, hm⟩ := hv (Pi.single i (1 : ℤ))
    refine ⟨m, ?_⟩
    have h := L.bilinQ_ofInt_eq_dotProduct v (Pi.single i (1 : ℤ))
    rw [hm] at h
    have h2 : L.ofInt (Pi.single i (1 : ℤ)) ⬝ᵥ (L.GQ *ᵥ v) = (L.GQ *ᵥ v) i := by
      rw [dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [ofInt_apply, Pi.single_apply]
      · intro j _ hji
        simp [ofInt_apply, Pi.single_apply, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h2] at h
    exact_mod_cast h.symm
  · intro h y
    choose m hm using h
    refine ⟨∑ i, y i * m i, ?_⟩
    rw [L.bilinQ_ofInt_eq_dotProduct]
    simp only [dotProduct, ofInt_apply, hm]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul]

def halfVec (d : L.LZ) : L.VQ := fun i => (d i : ℚ) / 2

lemma GQ_mulVec_halfVec (d : L.LZ) :
    L.GQ *ᵥ L.halfVec d = (1/2 : ℚ) • L.ofInt (L.G *ᵥ d) := by
  have h : L.halfVec d = (1/2 : ℚ) • L.ofInt d := by
    ext i; simp [halfVec, ofInt_apply]; ring
  rw [h, Matrix.mulVec_smul, L.GQ_mulVec_ofInt]

def dualOfHalf (d : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i) : L.dualLattice :=
  ⟨L.halfVec d, by
    rw [L.mem_dualLattice_iff_int]
    intro i
    obtain ⟨m, hm⟩ := hd i
    refine ⟨m, ?_⟩
    rw [L.GQ_mulVec_halfVec]
    simp only [Pi.smul_apply, smul_eq_mul, ofInt_apply, hm]
    push_cast
    ring⟩

lemma GQ_mulVec_col (D : Matrix (Fin L.n) (Fin L.n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hGD : L.G * D = d • (1 : Matrix (Fin L.n) (Fin L.n) ℤ)) (j : Fin L.n) :
    L.GQ *ᵥ (fun i => (D i j : ℚ) / (d : ℚ)) = Pi.single j (1 : ℚ) := by
  have h1 : (fun i => (D i j : ℚ) / (d : ℚ)) = (d : ℚ)⁻¹ • L.ofInt (fun i => D i j) := by
    ext i; simp [ofInt_apply, div_eq_inv_mul]
  rw [h1, Matrix.mulVec_smul, L.GQ_mulVec_ofInt]
  have h2 : L.G *ᵥ (fun i => D i j) = (d : ℤ) • Pi.single j (1 : ℤ) := by
    funext i
    have h := congr_fun (congr_fun hGD i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply,
      Pi.smul_apply, Pi.single_apply] using h
  rw [h2]
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ofInt_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp only [if_true, mul_one, Int.cast_mul, Int.cast_one]
    exact inv_mul_cancel₀ hdq
  · simp [h]

lemma GQ_mulVec_halfVec_eq_single (d : L.LZ) (k : Fin L.n)
    (hd : L.G *ᵥ d = (2 : ℤ) • Pi.single k (1 : ℤ)) :
    L.GQ *ᵥ L.halfVec d = L.ofInt (Pi.single k (1 : ℤ) : L.LZ) := by
  rw [L.GQ_mulVec_halfVec, hd]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ofInt_apply, Pi.single_apply]
  split_ifs <;> simp

def clOf (d : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i) : L.A :=
  L.mkA (L.dualOfHalf d hd)

lemma clOf_eq_iff (d e : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i)
    (he : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ e) i) :
    L.clOf d hd = L.clOf e he ↔ ∀ i, (2 : ℤ) ∣ d i - e i := by
  rw [clOf, clOf, L.mkA_eq_iff, L.mem_intSubgroup_iff, L.mem_intLattice_iff]
  constructor
  · rintro ⟨v, hv⟩ i
    have hi := congrFun hv i
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, dualOfHalf, halfVec, ofInt_apply] at hi
    have h2 : ((d i - e i : ℤ) : ℚ) = ((2 * v i : ℤ) : ℚ) := by
      push_cast
      linarith
    exact ⟨v i, by exact_mod_cast h2⟩
  · intro h
    choose v hv using h
    refine ⟨v, ?_⟩
    ext i
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, dualOfHalf, halfVec, ofInt_apply]
    have hi := hv i
    have hi' : (d i : ℚ) - (e i : ℚ) = 2 * (v i : ℚ) := by
      have h2 : ((d i - e i : ℤ) : ℚ) = ((2 * v i : ℤ) : ℚ) := by rw [hi]
      exact_mod_cast h2
    linarith

lemma clOf_add (d e : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i)
    (he : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ e) i) (hde : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ (d + e)) i) :
    L.clOf (d + e) hde = L.clOf d hd + L.clOf e he := by
  have hx : L.dualOfHalf (d + e) hde = L.dualOfHalf d hd + L.dualOfHalf e he := by
    apply Subtype.ext
    funext i
    simp only [AddSubgroup.coe_add, Pi.add_apply, dualOfHalf, halfVec]
    push_cast
    ring
  show L.mkA (L.dualOfHalf (d + e) hde) = L.mkA (L.dualOfHalf d hd) + L.mkA (L.dualOfHalf e he)
  rw [hx, ← L.mkAHom_apply, ← L.mkAHom_apply, ← L.mkAHom_apply, map_add]

lemma clOf_zero_fun : L.clOf 0 (fun i => by simp) = 0 := by
  have h : L.dualOfHalf 0 (fun i => by simp) = 0 := by
    apply Subtype.ext
    funext i
    simp [dualOfHalf, halfVec]
  show L.mkA (L.dualOfHalf 0 _) = 0
  rw [h]
  rfl

lemma clOf_eq_zero_iff (d : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i) :
    L.clOf d hd = 0 ↔ ∀ i, (2 : ℤ) ∣ d i := by
  have h0 : L.clOf (0 : L.LZ) (fun i => by simp) = (0 : L.A) := L.clOf_zero_fun
  rw [← h0, L.clOf_eq_iff]
  constructor <;> intro h' i
  · simpa using h' i
  · simpa using h' i

lemma two_zsmul_clOf (d : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i) :
    (2 : ℤ) • L.clOf d hd = 0 := by
  have hmem : L.ofInt d ∈ L.dualLattice := L.intLattice_le_dualLattice ⟨d, rfl⟩
  have h : (2 : ℤ) • L.dualOfHalf d hd = ⟨L.ofInt d, hmem⟩ := by
    apply Subtype.ext
    funext i
    simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, dualOfHalf, halfVec, zsmul_eq_mul,
      ofInt_apply]
    push_cast
    ring
  calc (2 : ℤ) • L.clOf d hd = (2 : ℤ) • L.mkA (L.dualOfHalf d hd) := rfl
    _ = L.mkA ((2 : ℤ) • L.dualOfHalf d hd) := by
          rw [← L.mkAHom_apply, ← L.mkAHom_apply, map_zsmul]
    _ = L.mkA ⟨L.ofInt d, hmem⟩ := by rw [h]
    _ = 0 := L.classOf_ofInt d hmem

lemma discForm_clOf_single (d : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i) (k : Fin L.n)
    (h : L.G *ᵥ d = (2 : ℤ) • Pi.single k (1 : ℤ)) :
    L.discForm (L.clOf d hd) = ((d k : ℚ) / 4 : ℚ) := by
  have hq : L.discForm (L.clOf d hd) = L.qQ (L.halfVec d) := rfl
  rw [hq, EvenLattice.qQ, L.bilinQ_apply', L.GQ_mulVec_halfVec_eq_single d k h]
  have hsum : L.halfVec d ⬝ᵥ L.ofInt (Pi.single k (1 : ℤ) : L.LZ) = (d k : ℚ) / 2 := by
    rw [dotProduct]
    rw [Finset.sum_eq_single k]
    · simp [halfVec, ofInt_apply, Pi.single_eq_same]
    · intro j _ hjk
      have hz : (Pi.single k (1 : ℤ) : L.LZ) j = 0 := Pi.single_eq_of_ne hjk 1
      simp only [halfVec, ofInt_apply, hz, Int.cast_zero, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  congr 1
  ring

lemma zsmul_clOf (m : ℤ) (d : L.LZ) (hd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ d) i)
    (hmd : ∀ i, (2 : ℤ) ∣ (L.G *ᵥ (m • d)) i) :
    m • L.clOf d hd = L.clOf (m • d) hmd := by
  have h : m • L.dualOfHalf d hd = L.dualOfHalf (m • d) hmd := by
    apply Subtype.ext
    funext i
    simp only [AddSubgroup.coe_zsmul, dualOfHalf, halfVec, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul]
    ring
  calc m • L.clOf d hd = m • L.mkA (L.dualOfHalf d hd) := rfl
    _ = L.mkA (m • L.dualOfHalf d hd) := by rw [← L.mkAHom_apply, ← L.mkAHom_apply, map_zsmul]
    _ = L.mkA (L.dualOfHalf (m • d) hmd) := by rw [h]

end EvenLattice
end AutLiftCore

namespace PaperB
namespace TestForms

open Matrix AutLiftCore AutLiftCore.EvenLattice

lemma coe_QZ_eq_of_sub_int {a b : ℚ} (m : ℤ) (h : a - b = (m : ℚ)) :
    ((a : ℚ) : PaperB.QZ) = ((b : ℚ) : PaperB.QZ) := by
  have ha : a = b + (m : ℚ) := by linarith
  rw [ha, AddCircle.coe_add]
  have hm : ((m : ℚ) : PaperB.QZ) = 0 := by
    have h' : (m : ℚ) = ((m : ℤ) : ℚ) := by push_cast; ring
    rw [h']
    exact AutLiftCore.EvenLattice.intCast_eq_zero_addCircle m
  rw [hm, add_zero]

/-! ## The test form `F_1` -/

def qF1Q (x y : ZMod 2) : ℚ :=
  ((x.val : ℚ) ^ 2 + (x.val : ℚ) * (y.val : ℚ) + (y.val : ℚ) ^ 2) / 2

def qF1 (u : ZMod 2 × ZMod 2) : PaperB.QZ := ((qF1Q u.1 u.2 : ℚ) : PaperB.QZ)

lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

lemma qF1_zero : qF1 0 = 0 := by
  simp [qF1, qF1Q]

lemma qF1_eq_half (u : ZMod 2 × ZMod 2) (hu : u ≠ 0) :
    qF1 u = ((1/2 : ℚ) : PaperB.QZ) := by
  rcases u with ⟨x, y⟩
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rcases zmod2_eq_zero_or_one y with rfl | rfl
  · exact absurd rfl hu
  · simp [qF1, qF1Q, zmod2_val_zero, zmod2_val_one]
  · simp [qF1, qF1Q, zmod2_val_zero, zmod2_val_one]
  · have h : qF1Q 1 1 = 1/2 + 1 := by simp [qF1Q, zmod2_val_one]; ring
    rw [qF1, h, AddCircle.coe_add]
    have hone : ((1 : ℚ) : PaperB.QZ) = 0 := by
      have h' : (1 : ℚ) = ((1 : ℤ) : ℚ) := by simp
      rw [h']
      exact AutLiftCore.EvenLattice.intCast_eq_zero_addCircle 1
    rw [hone, add_zero]

/-! ## The root lattice `D_12` -/

def cartanD12 : Matrix (Fin 12) (Fin 12) ℤ := !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2]

/-- `2 G^{-1}` for the Cartan matrix of `D_12`. -/
def D2 : Matrix (Fin 12) (Fin 12) ℤ := !![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1; 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2; 2, 4, 6, 6, 6, 6, 6, 6, 6, 6, 3, 3; 2, 4, 6, 8, 8, 8, 8, 8, 8, 8, 4, 4; 2, 4, 6, 8, 10, 10, 10, 10, 10, 10, 5, 5; 2, 4, 6, 8, 10, 12, 12, 12, 12, 12, 6, 6; 2, 4, 6, 8, 10, 12, 14, 14, 14, 14, 7, 7; 2, 4, 6, 8, 10, 12, 14, 16, 16, 16, 8, 8; 2, 4, 6, 8, 10, 12, 14, 16, 18, 18, 9, 9; 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 10, 10; 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 5; 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5, 6]

lemma cartanD12_transpose : cartanD12ᵀ = cartanD12 := by decide

lemma cartanD12_diag : ∀ i : Fin 12, cartanD12 i i = 2 := by decide

lemma cartanD12_mul_D2 :
    cartanD12 * D2 = (2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide

lemma cartanD12_det_ne_zero : cartanD12.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det cartanD12_mul_D2
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  norm_num at h

/-- The root lattice `D_12`. -/
abbrev D12 : EvenLattice where
  n := 12
  G := cartanD12
  symm := cartanD12_transpose
  even_diag := fun i => ⟨1, by rw [cartanD12_diag i]; norm_num⟩
  det_ne_zero := cartanD12_det_ne_zero

def dcol (j : Fin 12) : Fin 12 → ℤ := fun i => D2 i j

lemma G_mulVec_dcol (j : Fin 12) :
    cartanD12 *ᵥ dcol j = (2 : ℤ) • Pi.single j (1 : ℤ) := by
  funext i
  have h := congr_fun (congr_fun cartanD12_mul_D2 i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, dcol, Matrix.smul_apply, Matrix.one_apply,
    Pi.smul_apply, Pi.single_apply] using h

lemma two_dvd_col (j : Fin 12) : ∀ i, (2 : ℤ) ∣ (D12.G *ᵥ dcol j) i := by
  intro i
  rw [G_mulVec_dcol j]
  exact ⟨(Pi.single j (1 : ℤ) : Fin 12 → ℤ) i, by simp [Pi.smul_apply, Pi.single_apply, mul_comm]⟩

noncomputable def cl (j : Fin 12) : D12.A := D12.clOf (dcol j) (two_dvd_col j)

lemma dualCol_eq_halfVec (j : Fin 12) :
    (D12.dualCol j).1 = D12.halfVec (dcol j) := by
  apply D12.GQ_mulVec_injective
  have hdc : (D12.dualCol j).1 = D12.dualColVec j := rfl
  rw [hdc]
  show D12.GQ *ᵥ D12.dualColVec j = D12.GQ *ᵥ D12.halfVec (dcol j)
  rw [D12.GQ_mulVec_dualColVec, D12.GQ_mulVec_halfVec, G_mulVec_dcol j]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ofInt_apply, Pi.single_apply]
  split_ifs <;> norm_num

lemma mkA_dualCol_eq_cl (j : Fin 12) : D12.mkA (D12.dualCol j) = cl j := by
  have h : D12.dualCol j = D12.dualOfHalf (dcol j) (two_dvd_col j) := by
    apply Subtype.ext
    exact dualCol_eq_halfVec j
  rw [h]
  rfl

lemma toAHom_eq_sum_cl (k : Fin 12 → ℤ) : D12.toAHom k = ∑ j, k j • cl j := by
  show ∑ j, k j • D12.mkA (D12.dualCol j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [mkA_dualCol_eq_cl]

noncomputable def bD : D12.A := cl 10
noncomputable def cD : D12.A := cl 11
noncomputable def aD : D12.A := cl 0

lemma cl_eq_zero_of_dvd (j : Fin 12) (hj : ∀ i, (2 : ℤ) ∣ dcol j i) : cl j = 0 := by
  rw [cl, D12.clOf_eq_zero_iff]
  exact hj

lemma bD_add_cD_eq (j : Fin 12) (h : ∀ i, (2 : ℤ) ∣ dcol j i - (dcol 10 i + dcol 11 i)) :
    cl j = bD + cD := by
  have hdvd : ∀ i, (2 : ℤ) ∣ (D12.G *ᵥ (dcol 10 + dcol 11)) i := by
    rw [Matrix.mulVec_add, G_mulVec_dcol 10, G_mulVec_dcol 11]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  have h1 : D12.clOf (dcol 10 + dcol 11) hdvd
      = D12.clOf (dcol 10) (two_dvd_col 10) + D12.clOf (dcol 11) (two_dvd_col 11) :=
    D12.clOf_add _ _ _ _ hdvd
  have h2 : D12.clOf (dcol j) (two_dvd_col j) = D12.clOf (dcol 10 + dcol 11) hdvd := by
    apply (D12.clOf_eq_iff _ _ _ _).mpr
    intro i
    simpa [Pi.add_apply] using h i
  show D12.clOf (dcol j) (two_dvd_col j)
      = D12.clOf (dcol 10) (two_dvd_col 10) + D12.clOf (dcol 11) (two_dvd_col 11)
  rw [h2, h1]

lemma bD_add_cD : bD + cD = aD :=
  (bD_add_cD_eq 0 (by decide)).symm

def tbD (j : Fin 12) : ℤ := if j.val ∈ ({0, 2, 4, 6, 8, 10} : Finset ℕ) then 1 else 0
def tcD (j : Fin 12) : ℤ := if j.val ∈ ({0, 2, 4, 6, 8, 11} : Finset ℕ) then 1 else 0

lemma cl_decomp (j : Fin 12) : cl j = tbD j • bD + tcD j • cD := by
  fin_cases j
  · change cl 0 = tbD 0 • bD + tcD 0 • cD
    rw [show tbD 0 = 1 from by decide, show tcD 0 = 1 from by decide, one_zsmul, one_zsmul]
    exact bD_add_cD_eq 0 (by decide)
  · change cl 1 = tbD 1 • bD + tcD 1 • cD
    rw [show tbD 1 = 0 from by decide, show tcD 1 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact cl_eq_zero_of_dvd 1 (by decide)
  · change cl 2 = tbD 2 • bD + tcD 2 • cD
    rw [show tbD 2 = 1 from by decide, show tcD 2 = 1 from by decide, one_zsmul, one_zsmul]
    exact bD_add_cD_eq 2 (by decide)
  · change cl 3 = tbD 3 • bD + tcD 3 • cD
    rw [show tbD 3 = 0 from by decide, show tcD 3 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact cl_eq_zero_of_dvd 3 (by decide)
  · change cl 4 = tbD 4 • bD + tcD 4 • cD
    rw [show tbD 4 = 1 from by decide, show tcD 4 = 1 from by decide, one_zsmul, one_zsmul]
    exact bD_add_cD_eq 4 (by decide)
  · change cl 5 = tbD 5 • bD + tcD 5 • cD
    rw [show tbD 5 = 0 from by decide, show tcD 5 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact cl_eq_zero_of_dvd 5 (by decide)
  · change cl 6 = tbD 6 • bD + tcD 6 • cD
    rw [show tbD 6 = 1 from by decide, show tcD 6 = 1 from by decide, one_zsmul, one_zsmul]
    exact bD_add_cD_eq 6 (by decide)
  · change cl 7 = tbD 7 • bD + tcD 7 • cD
    rw [show tbD 7 = 0 from by decide, show tcD 7 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact cl_eq_zero_of_dvd 7 (by decide)
  · change cl 8 = tbD 8 • bD + tcD 8 • cD
    rw [show tbD 8 = 1 from by decide, show tcD 8 = 1 from by decide, one_zsmul, one_zsmul]
    exact bD_add_cD_eq 8 (by decide)
  · change cl 9 = tbD 9 • bD + tcD 9 • cD
    rw [show tbD 9 = 0 from by decide, show tcD 9 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact cl_eq_zero_of_dvd 9 (by decide)
  · change cl 10 = tbD 10 • bD + tcD 10 • cD
    rw [show tbD 10 = 1 from by decide, show tcD 10 = 0 from by decide, one_zsmul, zero_zsmul,
      add_zero]
    rfl
  · change cl 11 = tbD 11 • bD + tcD 11 • cD
    rw [show tbD 11 = 0 from by decide, show tcD 11 = 1 from by decide, zero_zsmul, one_zsmul,
      zero_add]
    rfl

lemma sum_cl_eq (k : Fin 12 → ℤ) :
    ∑ j, k j • cl j = (∑ j, k j * tbD j) • bD + (∑ j, k j * tcD j) • cD := by
  have h : ∀ j, k j • cl j = (k j * tbD j) • bD + (k j * tcD j) • cD := by
    intro j
    rw [cl_decomp j, zsmul_add, ← smul_smul, ← smul_smul]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_smul]

lemma bD_add_self : bD + bD = 0 := by
  have h : (2 : ℤ) • bD = 0 := D12.two_zsmul_clOf (dcol 10) (two_dvd_col 10)
  rwa [two_zsmul] at h

lemma cD_add_self : cD + cD = 0 := by
  have h : (2 : ℤ) • cD = 0 := D12.two_zsmul_clOf (dcol 11) (two_dvd_col 11)
  rwa [two_zsmul] at h

noncomputable def phiD : (ZMod 2 × ZMod 2) →+ D12.A :=
  (zmod2Hom bD bD_add_self).comp (AddMonoidHom.fst _ _) +
    (zmod2Hom cD cD_add_self).comp (AddMonoidHom.snd _ _)

lemma phiD_apply (i j : ZMod 2) :
    phiD (i, j) = (if i = 0 then 0 else bD) + (if j = 0 then 0 else cD) := by
  simp [phiD, zmod2Hom]

lemma zsmul_eq_ite_zmod2 (x : D12.A) (hx : x + x = 0) (k : ℤ) :
    k • x = if (k : ZMod 2) = 0 then 0 else x := by
  have h2 : (2 : ℤ) • x = 0 := by rw [two_zsmul]; exact hx
  have h2q : ∀ q : ℤ, (2 * q) • x = 0 := by
    intro q
    rw [mul_comm, ← smul_smul, h2, smul_zero]
  by_cases hk : (k : ZMod 2) = 0
  · rw [if_pos hk]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk
    rw [hq]; exact h2q q
  · rw [if_neg hk]
    have hk1 : (k : ZMod 2) = 1 := by
      rcases zmod2_eq_zero_or_one (k : ZMod 2) with h | h
      · exact absurd h hk
      · exact h
    have hdvd : (2 : ℤ) ∣ (k - 1) := by
      have h' : ((k - 1 : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [hk1]
        simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mp h'
    obtain ⟨q, hq⟩ := hdvd
    have hk' : k = 2 * q + 1 := by linarith
    have hstep : (2 * q + 1) • x = x := by
      rw [add_zsmul, h2q q, zero_add]
      exact one_zsmul x
    rw [hk']; exact hstep

lemma phiD_surjective : Function.Surjective phiD := by
  intro a
  obtain ⟨k, hk⟩ := D12.toAHom_surjective a
  rw [← hk, toAHom_eq_sum_cl, sum_cl_eq]
  refine ⟨(((∑ j, k j * tbD j : ℤ) : ZMod 2), ((∑ j, k j * tcD j : ℤ) : ZMod 2)), ?_⟩
  rw [phiD_apply]
  rw [← zsmul_eq_ite_zmod2 bD bD_add_self, ← zsmul_eq_ite_zmod2 cD cD_add_self]

lemma half_ne_zero_QZ : ((1/2 : ℚ) : PaperB.QZ) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp at hn
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

lemma aD_eq : aD = bD + cD := bD_add_cD.symm

lemma discForm_aD : D12.discForm aD = ((1/2 : ℚ) : PaperB.QZ) := by
  have h := D12.discForm_clOf_single (dcol 0) (two_dvd_col 0) 0 (G_mulVec_dcol 0)
  have h00 : dcol 0 0 = 2 := by decide
  rw [show aD = D12.clOf (dcol 0) (two_dvd_col 0) from rfl, h, h00]
  exact coe_QZ_eq_of_sub_int 0 (by norm_num)

lemma discForm_bD : D12.discForm bD = ((1/2 : ℚ) : PaperB.QZ) := by
  have h := D12.discForm_clOf_single (dcol 10) (two_dvd_col 10) 10 (G_mulVec_dcol 10)
  have h10 : dcol 10 10 = 6 := by decide
  rw [show bD = D12.clOf (dcol 10) (two_dvd_col 10) from rfl, h, h10]
  exact coe_QZ_eq_of_sub_int 1 (by norm_num)

lemma discForm_cD : D12.discForm cD = ((1/2 : ℚ) : PaperB.QZ) := by
  have h := D12.discForm_clOf_single (dcol 11) (two_dvd_col 11) 11 (G_mulVec_dcol 11)
  have h11 : dcol 11 11 = 6 := by decide
  rw [show cD = D12.clOf (dcol 11) (two_dvd_col 11) from rfl, h, h11]
  exact coe_QZ_eq_of_sub_int 1 (by norm_num)

lemma bD_ne_zero : bD ≠ 0 := by
  intro h
  have h2 := discForm_bD
  rw [h, D12.discForm_zero] at h2
  exact half_ne_zero_QZ h2.symm

lemma cD_ne_zero : cD ≠ 0 := by
  intro h
  have h2 := discForm_cD
  rw [h, D12.discForm_zero] at h2
  exact half_ne_zero_QZ h2.symm

lemma aD_ne_zero : aD ≠ 0 := by
  intro h
  have h2 := discForm_aD
  rw [h, D12.discForm_zero] at h2
  exact half_ne_zero_QZ h2.symm

lemma bD_ne_cD : bD ≠ cD := by
  intro h
  have h2 : aD = 0 := by rw [aD_eq, h, cD_add_self]
  exact aD_ne_zero h2

lemma phiD_eq_zero_iff (u : ZMod 2 × ZMod 2) : phiD u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    rcases u with ⟨i, j⟩
    rw [phiD_apply] at hu
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
    · rfl
    · exfalso
      have h : cD = 0 := by simpa using hu
      exact cD_ne_zero h
    · exfalso
      have h : bD = 0 := by simpa using hu
      exact bD_ne_zero h
    · exfalso
      have h : bD + cD = 0 := by simpa using hu
      exact aD_ne_zero (by rw [aD_eq]; exact h)
  · rintro rfl
    simp [phiD]

lemma phiD_injective : Function.Injective phiD := by
  intro u v huv
  have h : u - v = 0 := by
    rw [← phiD_eq_zero_iff, map_sub, huv, sub_self]
  exact sub_eq_zero.mp h

noncomputable def eD : (ZMod 2 × ZMod 2) ≃+ D12.A :=
  AddEquiv.ofBijective phiD ⟨phiD_injective, phiD_surjective⟩

lemma eD_apply0 : eD 0 = 0 := by
  change phiD 0 = 0
  simp [phiD]

lemma eD_apply10 : eD (1, 0) = bD := by
  change phiD (1, 0) = bD
  rw [phiD_apply]
  simp

lemma eD_apply01 : eD (0, 1) = cD := by
  change phiD (0, 1) = cD
  rw [phiD_apply]
  simp

lemma eD_apply11 : eD (1, 1) = aD := by
  change phiD (1, 1) = aD
  rw [phiD_apply]
  simp [aD_eq]

theorem D12_discForm_isometric_F1 :
    ∀ u : ZMod 2 × ZMod 2, D12.discForm (eD u) = qF1 u := by
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [eD_apply0, D12.discForm_zero, qF1_zero]
  · rw [qF1_eq_half u hu]
    rcases u with ⟨i, j⟩
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
    · exact absurd rfl hu
    · rw [eD_apply01]; exact discForm_cD
    · rw [eD_apply10]; exact discForm_bD
    · rw [eD_apply11]; exact discForm_aD

/-! ## The image of `π` for `D_12` -/

/-- Matrix of the simple roots of `D_12` in the standard basis of `ℤ^12`. -/
def rootMatD12 : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  if j.val < 11 then (if i.val = j.val then 1 else 0) - (if i.val = j.val + 1 then 1 else 0)
  else (if i.val = 10 then 1 else 0) + (if i.val = 11 then 1 else 0)

lemma rootMatD12_gram : rootMatD12ᵀ * rootMatD12 = cartanD12 := by decide

abbrev AD : Matrix (Fin 12) (Fin 12) ℚ := rootMatD12.map (Int.castRingHom ℚ)

lemma AD_gram : ADᵀ * AD = D12.GQ := by
  have h1 : AD = rootMatD12.map (Int.castRingHom ℚ) := rfl
  rw [h1, ← Matrix.transpose_map, ← Matrix.map_mul, rootMatD12_gram]
  rfl

lemma dot_ite_sub (y : Fin 12 → ℚ) (a b : Fin 12) :
    (∑ k : Fin 12, ((if k = a then (1:ℚ) else 0) - (if k = b then 1 else 0)) * y k)
      = y a - y b := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ b) h

lemma rowA_lt (i j : Fin 12) (hj : j.val = i.val + 1) (hi : i.val ≤ 10) :
    (fun k : Fin 12 => (rootMatD12 k i : ℚ))
      = fun k => (if k = i then (1:ℚ) else 0) - (if k = j then 1 else 0) := by
  funext k
  have hi11 : i.val < 11 := by omega
  simp only [rootMatD12, if_pos hi11]
  have e1 : (if k = i then (1:ℚ) else 0) = (if k.val = i.val then (1:ℚ) else 0) := by
    by_cases h : k = i
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun hv => h (Fin.ext hv))]
  have e2 : (if k = j then (1:ℚ) else 0) = (if k.val = i.val + 1 then (1:ℚ) else 0) := by
    by_cases h : k = j
    · rw [if_pos h, if_pos (by rw [h]; exact hj)]
    · rw [if_neg h, if_neg (fun hv => h (Fin.ext (by rw [hv]; exact hj.symm)))]
  rw [e1, e2]
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]

lemma rowA_last :
    (fun k : Fin 12 => (rootMatD12 k 11 : ℚ))
      = fun k => (if k = 10 then (1:ℚ) else 0) + (if k = 11 then 1 else 0) := by
  funext k
  have h1 : ¬ ((11 : Fin 12).val < 11) := by decide
  simp only [rootMatD12, if_neg h1]
  have e1 : (if k = 10 then (1:ℚ) else 0) = (if k.val = 10 then (1:ℚ) else 0) := by
    by_cases h : k = 10
    · rw [if_pos h, if_pos (show k.val = 10 by rw [h]; rfl)]
    · rw [if_neg h, if_neg (fun hv : k.val = 10 => h (Fin.ext hv))]
  have e2 : (if k = 11 then (1:ℚ) else 0) = (if k.val = 11 then (1:ℚ) else 0) := by
    by_cases h : k = 11
    · rw [if_pos h, if_pos (show k.val = 11 by rw [h]; rfl)]
    · rw [if_neg h, if_neg (fun hv : k.val = 11 => h (Fin.ext hv))]
  rw [e1, e2]
  simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]

lemma ADT_mulVec_apply_lt (y : Fin 12 → ℚ) (i j : Fin 12) (hj : j.val = i.val + 1)
    (hi : i.val ≤ 10) :
    (ADᵀ *ᵥ y) i = y i - y j := by
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ k : Fin 12, (ADᵀ) i k = (if k = i then (1:ℚ) else 0) - (if k = j then 1 else 0) := by
    intro k
    have h := congrFun (rowA_lt i j hj hi) k
    simpa [AD, Matrix.transpose_apply] using h
  simp only [hrow]
  exact dot_ite_sub y i j

lemma ADT_mulVec_apply_last (y : Fin 12 → ℚ) :
    (ADᵀ *ᵥ y) 11 = y 10 + y 11 := by
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ k : Fin 12, (ADᵀ) 11 k
      = (if k = 10 then (1:ℚ) else 0) + (if k = 11 then 1 else 0) := by
    intro k
    have h := congrFun rowA_last k
    simpa [AD, Matrix.transpose_apply] using h
  simp only [hrow]
  have hsplit : (∑ k : Fin 12, ((if k = 10 then (1:ℚ) else 0) + (if k = 11 then 1 else 0)) * y k)
      = (∑ k : Fin 12, (if k = 10 then (1:ℚ) else 0) * y k)
        + (∑ k : Fin 12, (if k = 11 then (1:ℚ) else 0) * y k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsplit]
  have h1 : (∑ k : Fin 12, (if k = 10 then (1:ℚ) else 0) * y k) = y 10 := by
    rw [Finset.sum_eq_single 10]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ 10) h
  have h2 : (∑ k : Fin 12, (if k = 11 then (1:ℚ) else 0) * y k) = y 11 := by
    rw [Finset.sum_eq_single 11]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ 11) h
  rw [h1, h2]

/-- An integer vector of squared length one is `±e_k`. -/
lemma int_sq_sum_one (z : Fin 12 → ℤ) (h : ∑ i : Fin 12, ((z i : ℚ)) ^ 2 = 1) :
    ∃ k : Fin 12, (z k = 1 ∨ z k = -1) ∧ ∀ i, i ≠ k → z i = 0 := by
  have hzsq : ∀ i : Fin 12, (z i) ^ 2 = 0 ∨ (z i) ^ 2 = 1 := by
    intro i
    have h1 : ((z i : ℚ)) ^ 2 ≤ ∑ j : Fin 12, ((z j : ℚ)) ^ 2 := by
      have hsplit : ∑ j : Fin 12, ((z j : ℚ)) ^ 2
          = ((z i : ℚ)) ^ 2 + ∑ j ∈ Finset.univ.erase i, ((z j : ℚ)) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ((z j : ℚ)) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      linarith
    rw [h] at h1
    have h2 : ((z i : ℚ)) ^ 2 ≤ 1 := h1
    have h3 : (z i) ^ 2 ≤ 1 := by exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ (z i) ^ 2 := sq_nonneg _
    omega
  have hex : ∃ k : Fin 12, z k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hzero : ∑ i : Fin 12, ((z i : ℚ)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hcon i]
      simp
    linarith
  obtain ⟨k, hk⟩ := hex
  have hk1 : (z k) ^ 2 = 1 := by
    rcases hzsq k with h0 | h1
    · exfalso
      exact hk ((pow_eq_zero_iff (n := 2) (by norm_num)).mp h0)
    · exact h1
  have hzk : z k = 1 ∨ z k = -1 := by
    have hq : ((z k : ℚ)) ^ 2 = 1 := by exact_mod_cast hk1
    have h2 : (z k : ℚ) = 1 ∨ (z k : ℚ) = -1 := by
      have h3 : ((z k : ℚ) - 1) * ((z k : ℚ) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h3 with hh | hh
      · left; linarith
      · right; linarith
    rcases h2 with h' | h'
    · left; exact_mod_cast h'
    · right; exact_mod_cast h'
  refine ⟨k, hzk, ?_⟩
  intro i hik
  have hsum : ∑ j : Fin 12, ((z j : ℚ)) ^ 2
      = ((z k : ℚ)) ^ 2 + ∑ j ∈ Finset.univ.erase k, ((z j : ℚ)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hkq : ((z k : ℚ)) ^ 2 = 1 := by exact_mod_cast hk1
  have hrest : ∑ j ∈ Finset.univ.erase k, ((z j : ℚ)) ^ 2 = 0 := by linarith
  have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
  have hnonneg : ∀ j ∈ Finset.univ.erase k, (0 : ℚ) ≤ ((z j : ℚ)) ^ 2 := by
    intro j _; exact sq_nonneg _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest i hmem
  have hzi : z i = 0 := by
    have h' : (z i : ℚ) = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hzero
    exact_mod_cast h'
  exact hzi

lemma GQ_mul_D2Q : D12.GQ * (D2.map (Int.castRingHom ℚ)) = (2 : ℚ) • 1 := by
  ext i j
  have h := congr_fun (congr_fun cartanD12_mul_D2 i) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  simp only [D12, EvenLattice.GQ, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, Int.coe_castRingHom]
  have h' : (∑ k, (cartanD12 i k : ℚ) * (D2 k j : ℚ))
      = ((∑ k, cartanD12 i k * D2 k j : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_mul]
  rw [h', h]
  by_cases hij : i = j <;> simp [hij]

lemma GQ_mulVec_half_D2 (v : Fin 12 → ℚ) :
    D12.GQ *ᵥ ((1/2 : ℚ) • ((D2.map (Int.castRingHom ℚ)) *ᵥ v)) = v := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, GQ_mul_D2Q, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul]
  norm_num

lemma GQ_mulVec_c0 :
    D12.GQ *ᵥ D12.halfVec (dcol 0) = D12.ofInt (Pi.single (0 : Fin 12) (1 : ℤ) : Fin 12 → ℤ) :=
  D12.GQ_mulVec_halfVec_eq_single (dcol 0) 0 (G_mulVec_dcol 0)

/-- The only class with a representative of squared length `2q = 2` is `aD`. -/
lemma class_eq_aD_of_norm_one (x : D12.VQ) (hx : x ∈ D12.dualLattice)
    (hnorm : x ⬝ᵥ (D12.GQ *ᵥ x) = 1) :
    D12.classOf x hx = aD := by
  set y : Fin 12 → ℚ := AD *ᵥ x with hy_def
  have hy_norm : y ⬝ᵥ y = 1 := by
    calc y ⬝ᵥ y = ((AD *ᵥ x) ᵥ* AD) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (x ᵥ* (ADᵀ * AD)) ⬝ᵥ x := by rw [Matrix.vecMul_mulVec]
      _ = x ⬝ᵥ (D12.GQ *ᵥ x) := by rw [AD_gram, Matrix.dotProduct_mulVec]
      _ = 1 := hnorm
  have hint : ∀ i, ∃ m : ℤ, (D12.GQ *ᵥ x) i = (m : ℚ) := (D12.mem_dualLattice_iff_int x).mp hx
  have hAt : ADᵀ *ᵥ y = D12.GQ *ᵥ x := by
    rw [hy_def, Matrix.mulVec_mulVec, AD_gram]
  have hrel : ∀ i : Fin 11, ∃ m : ℤ, y ⟨i.val, by omega⟩ - y ⟨i.val + 1, by omega⟩ = (m : ℚ) := by
    intro i
    have hi11 : i.val < 11 := i.isLt
    have h1 : i.val < 12 := by omega
    have h2 : i.val + 1 < 12 := by omega
    have h3 : i.val ≤ 10 := by omega
    obtain ⟨m, hm⟩ := hint ⟨i.val, h1⟩
    rw [← ADT_mulVec_apply_lt y ⟨i.val, h1⟩ ⟨i.val + 1, h2⟩ rfl h3, hAt]
    exact ⟨m, hm⟩
  have hrel11 : ∃ m : ℤ, y 10 + y 11 = (m : ℚ) := by
    obtain ⟨m, hm⟩ := hint 11
    rw [← ADT_mulVec_apply_last y, hAt]
    exact ⟨m, hm⟩
  have hcongr : ∀ i : Fin 12, ∃ m : ℤ, y i - y 0 = (m : ℚ) := by
    have step : ∀ i : ℕ, (hi : i < 12) → ∃ m : ℤ, y ⟨i, hi⟩ - y 0 = (m : ℚ) := by
      intro i
      induction i with
      | zero => intro hi; exact ⟨0, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨m, hm⟩ := ih (by omega)
        obtain ⟨m', hm'⟩ := hrel ⟨k, by omega⟩
        have hr : y ⟨k, by omega⟩ - y ⟨k + 1, hk⟩ = (m' : ℚ) := hm'
        refine ⟨m - m', ?_⟩
        push_cast
        linarith
    intro i
    exact step i.val i.isLt
  have h2y0 : ∃ m : ℤ, 2 * y 0 = (m : ℚ) := by
    obtain ⟨a, ha⟩ := hrel11
    obtain ⟨b, hb⟩ := hcongr 10
    obtain ⟨c, hc⟩ := hcongr 11
    refine ⟨a - b - c, ?_⟩
    have hb' : y 10 = y 0 + (b : ℚ) := by linarith
    have hc' : y 11 = y 0 + (c : ℚ) := by linarith
    rw [hb', hc'] at ha
    push_cast at ha ⊢
    linarith
  by_cases hy0 : ∃ m : ℤ, y 0 = (m : ℚ)
  · have hyint : ∀ i : Fin 12, ∃ m : ℤ, y i = (m : ℚ) := by
      intro i
      obtain ⟨m, hm⟩ := hcongr i
      obtain ⟨m0, hm0⟩ := hy0
      refine ⟨m0 + m, ?_⟩
      push_cast
      linarith
    choose z hz using hyint
    have hzsq : ∑ i : Fin 12, ((z i : ℚ)) ^ 2 = 1 := by
      rw [← hy_norm]
      simp only [dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [hz i]
      ring
    obtain ⟨k, hzk, hother⟩ := int_sq_sum_one z hzsq
    have hy_eq : ∀ i, y i = if i = k then (z k : ℚ) else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [hz i]
      · rw [if_neg hik, hz i, hother i hik]
        simp
    have hGx : D12.GQ *ᵥ x = fun i => ((z k * rootMatD12 k i : ℤ) : ℚ) := by
      rw [← hAt]
      funext i
      rw [Matrix.mulVec, dotProduct]
      have hrow : ∀ j : Fin 12, (ADᵀ) i j = (rootMatD12 j i : ℚ) := by
        intro j; simp [AD, Matrix.transpose_apply]
      simp only [hrow]
      rw [Finset.sum_eq_single k]
      · simp [hy_eq]
        ring
      · intro j _ hjk
        simp [hy_eq, hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    set u : Fin 12 → ℤ := fun j => z k * rootMatD12 k j - (if j = 0 then 1 else 0) with hu_def
    have hpar1 : ∀ (k i : Fin 12), (2 : ℤ) ∣ (D2 *ᵥ (fun j : Fin 12 =>
        1 * rootMatD12 k j - (if j = 0 then 1 else 0))) i := by
      intro k i
      fin_cases k <;> fin_cases i <;> decide
    have hpar2 : ∀ (k i : Fin 12), (2 : ℤ) ∣ (D2 *ᵥ (fun j : Fin 12 =>
        -1 * rootMatD12 k j - (if j = 0 then 1 else 0))) i := by
      intro k i
      fin_cases k <;> fin_cases i <;> decide
    have hu_even : ∀ i, (2 : ℤ) ∣ (D2 *ᵥ u) i := by
      intro i
      rcases hzk with hk | hk
      · rw [hu_def, hk]
        exact hpar1 k i
      · rw [hu_def, hk]
        exact hpar2 k i
    choose v hv using hu_even
    have hxc : x - D12.halfVec (dcol 0) = D12.ofInt v := by
      have h1 : D12.GQ *ᵥ (x - D12.halfVec (dcol 0)) = D12.ofInt u := by
        rw [Matrix.mulVec_sub, hGx, GQ_mulVec_c0]
        funext i
        simp only [Pi.sub_apply, EvenLattice.ofInt_apply, hu_def, Pi.single_apply]
        split_ifs <;> simp
      have h2 : x - D12.halfVec (dcol 0)
          = (1/2 : ℚ) • ((D2.map (Int.castRingHom ℚ)) *ᵥ D12.ofInt u) := by
        apply D12.GQ_mulVec_injective
        show D12.GQ *ᵥ (x - D12.halfVec (dcol 0))
            = D12.GQ *ᵥ ((1/2 : ℚ) • ((D2.map (Int.castRingHom ℚ)) *ᵥ D12.ofInt u))
        rw [h1, GQ_mulVec_half_D2]
      rw [h2]
      have h3 : (D2.map (Int.castRingHom ℚ)) *ᵥ D12.ofInt u = D12.ofInt (D2 *ᵥ u) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, EvenLattice.ofInt_apply, Matrix.map_apply]
        rw [Int.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Int.cast_mul]
        rfl
      rw [h3]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply, hv i]
      push_cast
      ring
    have hmem : x - D12.halfVec (dcol 0) ∈ D12.intLattice := ⟨v, hxc⟩
    have h1 : D12.classOf x hx
        = D12.classOf (D12.halfVec (dcol 0)) (D12.dualOfHalf (dcol 0) (two_dvd_col 0)).2 :=
      (D12.classOf_eq_iff x (D12.halfVec (dcol 0)) hx _).mpr hmem
    rw [h1]
    rfl
  · exfalso
    push_neg at hy0
    obtain ⟨a, ha⟩ := h2y0
    have haodd : ¬ ((2 : ℤ) ∣ a) := by
      intro hd
      obtain ⟨q, hq⟩ := hd
      refine hy0 q ?_
      have h2 : (2 : ℚ) * y 0 = (2 * q : ℚ) := by
        rw [ha]
        exact_mod_cast hq
      push_cast at h2
      linarith
    have hge : ∀ i : Fin 12, (1/2 : ℚ) ^ 2 ≤ (y i) ^ 2 := by
      intro i
      obtain ⟨m, hm⟩ := hcongr i
      have hy0a : y 0 = (a : ℚ) / 2 := by
        have h2 : (a : ℚ) = 2 * y 0 := ha.symm
        linarith
      have hyi : y i = ((a + 2 * m : ℤ) : ℚ) / 2 := by
        have h' : y i = y 0 + (m : ℚ) := by linarith
        rw [h', hy0a]
        push_cast
        ring
      have hnodd : ¬ ((2 : ℤ) ∣ (a + 2 * m)) := by
        intro hd
        obtain ⟨q, hq⟩ := hd
        exact haodd ⟨q - m, by omega⟩
      have hmod : (a + 2 * m) % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one (a + 2 * m) with h | h
        · exfalso
          exact hnodd ⟨(a + 2 * m) / 2, by omega⟩
        · exact h
      have hq : a + 2 * m = 2 * ((a + 2 * m) / 2) + 1 := by omega
      rw [hyi, hq]
      have hsplit : ((2 * ((a + 2 * m) / 2) + 1 : ℤ) : ℚ) / 2
          = (((a + 2 * m) / 2 : ℤ) : ℚ) + 1 / 2 := by
        push_cast; ring
      rw [hsplit]
      set q : ℤ := (a + 2 * m) / 2 with hqdef
      by_cases hq0 : 0 ≤ q
      · have hq1 : (1/2 : ℚ) ≤ (q : ℚ) + 1/2 := by
          have : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq0
          linarith
        nlinarith
      · have hqm : q ≤ -1 := by omega
        have hq1 : (q : ℚ) + 1/2 ≤ -(1/2) := by
          have : (q : ℚ) ≤ -1 := by exact_mod_cast hqm
          linarith
        nlinarith
    have hsum : (∑ i : Fin 12, (y i) ^ 2) = 1 := by
      rw [← hy_norm]
      simp [dotProduct, sq]
    have hbig : ∑ i : Fin 12, ((1/2 : ℚ) ^ 2) ≤ ∑ i : Fin 12, (y i) ^ 2 :=
      Finset.sum_le_sum (fun i _ => hge i)
    have hconst : ∑ i : Fin 12, ((1/2 : ℚ) ^ 2) = 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith

theorem D12_pi_fixes_aD (g : D12.OL) : (D12.pi g : AddAut D12.A) aD = aD := by
  have key : (D12.pi g : AddAut D12.A) aD
      = D12.classOf (D12.autQ g.1 (D12.halfVec (dcol 0)))
          (D12.dualMap g.1 g.2 (D12.dualOfHalf (dcol 0) (two_dvd_col 0))).2 := by
    show D12.discAut g (D12.mkA (D12.dualOfHalf (dcol 0) (two_dvd_col 0))) = _
    rw [D12.discAut_mkA]
    rfl
  rw [key]
  apply class_eq_aD_of_norm_one
  have hb : D12.bilinQ (D12.autQ g.1 (D12.halfVec (dcol 0)))
      (D12.autQ g.1 (D12.halfVec (dcol 0)))
      = D12.bilinQ (D12.halfVec (dcol 0)) (D12.halfVec (dcol 0)) :=
    D12.autQ_bilinQ g.1 g.2 _ _
  rw [← D12.bilinQ_apply', hb, D12.bilinQ_apply', GQ_mulVec_c0]
  have h00 : dcol 0 0 = 2 := by decide
  rw [dotProduct]
  rw [Finset.sum_eq_single (0 : Fin 12)]
  · simp [EvenLattice.halfVec, EvenLattice.ofInt, Pi.single_eq_same, h00]
  · intro j _ hj
    have hz : (Pi.single (0 : Fin 12) (1 : ℤ) : Fin 12 → ℤ) j = 0 := Pi.single_eq_of_ne hj 1
    simp only [EvenLattice.halfVec, EvenLattice.ofInt, hz, Int.cast_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 12)) h

/-- The diagram involution of `D_12` (swapping the two fork nodes). -/
def permSwap12 (i : Fin 12) : Fin 12 :=
  if i = 10 then 11 else if i = 11 then 10 else i

def swapMat : Matrix (Fin 12) (Fin 12) ℤ := fun i j => if i = permSwap12 j then 1 else 0

lemma swapMat_gram : swapMatᵀ * cartanD12 * swapMat = cartanD12 := by decide

noncomputable def gSwap : D12.OL :=
  (D12.exists_OL_of_matrix swapMat swapMat_gram).choose

lemma gSwap_matrix : D12.autMatrix gSwap.1 = swapMat :=
  (D12.exists_OL_of_matrix swapMat swapMat_gram).choose_spec

lemma autQ_halfVec_of_matrix (g : D12.OL) (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : D12.autMatrix g.1 = M) (d : Fin 12 → ℤ) :
    D12.autQ g.1 (D12.halfVec d) = D12.halfVec (M *ᵥ d) := by
  rw [D12.autQ_apply]
  have hQ : D12.autMatrixQ g.1 = M.map (Int.castRingHom ℚ) := by
    simp [EvenLattice.autMatrixQ, hM]
  rw [hQ]
  funext i
  simp only [Matrix.mulVec, dotProduct, EvenLattice.halfVec, Matrix.map_apply]
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul]
  simp only [Int.coe_castRingHom]
  ring

lemma swapMat_dcol11 : swapMat *ᵥ dcol 11 = dcol 10 := by decide

theorem D12_pi_gSwap_cD : (D12.pi gSwap : AddAut D12.A) cD = bD := by
  show D12.discAut gSwap (D12.mkA (D12.dualOfHalf (dcol 11) (two_dvd_col 11))) = bD
  rw [D12.discAut_mkA]
  have hact : (D12.dualMap gSwap.1 gSwap.2 (D12.dualOfHalf (dcol 11) (two_dvd_col 11))).1
      = D12.halfVec (dcol 10) := by
    show D12.autQ gSwap.1 (D12.halfVec (dcol 11)) = D12.halfVec (dcol 10)
    rw [autQ_halfVec_of_matrix gSwap swapMat gSwap_matrix (dcol 11), swapMat_dcol11]
  have h : D12.dualMap gSwap.1 gSwap.2 (D12.dualOfHalf (dcol 11) (two_dvd_col 11))
      = D12.dualOfHalf (dcol 10) (two_dvd_col 10) := Subtype.ext hact
  rw [h]
  rfl

lemma D12_pi_gSwap_ne_zero : D12.pi gSwap ≠ 0 := by
  intro h0
  have h : (D12.pi gSwap : AddAut D12.A) cD = bD := D12_pi_gSwap_cD
  have h0' : (D12.pi gSwap : AddAut D12.A) = 0 := congrArg Subtype.val h0
  rw [h0'] at h
  have h2 : (0 : AddAut D12.A) cD = cD := rfl
  rw [h2] at h
  exact bD_ne_cD h.symm

lemma D12_pi_gSwap_bD : (D12.pi gSwap : AddAut D12.A) bD = cD := by
  have h1 : (D12.pi gSwap : AddAut D12.A) bD + (D12.pi gSwap : AddAut D12.A) cD = aD := by
    rw [← map_add, bD_add_cD, D12_pi_fixes_aD]
  rw [D12_pi_gSwap_cD] at h1
  have h2 : (D12.pi gSwap : AddAut D12.A) bD + bD = cD + bD := by
    rw [h1, ← bD_add_cD, add_comm]
  exact add_right_cancel h2

lemma D12_A_cases (x : D12.A) : x = 0 ∨ x = bD ∨ x = cD ∨ x = aD := by
  obtain ⟨u, rfl⟩ := eD.surjective x
  rcases u with ⟨i, j⟩
  rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
  · left; exact eD_apply0
  · right; right; left; exact eD_apply01
  · right; left; exact eD_apply10
  · right; right; right; exact eD_apply11

lemma D12_range_cases (g : D12.OL) :
    D12.pi g = 0 ∨ D12.pi g = D12.pi gSwap := by
  have hfix : (D12.pi g : AddAut D12.A) aD = aD := D12_pi_fixes_aD g
  have hsum : (D12.pi g : AddAut D12.A) bD + (D12.pi g : AddAut D12.A) cD = aD := by
    rw [← map_add, bD_add_cD, hfix]
  have hbne : (D12.pi g : AddAut D12.A) bD ≠ 0 := by
    intro h
    have h' : bD = 0 := (D12.pi g : AddAut D12.A).injective (by rw [h, map_zero])
    exact bD_ne_zero h'
  have hcne : (D12.pi g : AddAut D12.A) cD ≠ 0 := by
    intro h
    have h' : cD = 0 := (D12.pi g : AddAut D12.A).injective (by rw [h, map_zero])
    exact cD_ne_zero h'
  have hbnc : (D12.pi g : AddAut D12.A) bD ≠ aD := by
    intro h
    apply hcne
    have h3 := hsum
    rw [h] at h3
    exact add_left_cancel (by rw [add_zero]; exact h3)
  rcases D12_A_cases ((D12.pi g : AddAut D12.A) bD) with h | h | h | h
  · exact absurd h hbne
  · left
    apply Subtype.ext
    ext x
    have hc : (D12.pi g : AddAut D12.A) cD = cD := by
      have h3 := hsum
      rw [h] at h3
      exact add_left_cancel (by rw [h3, ← bD_add_cD])
    rcases D12_A_cases x with rfl | rfl | rfl | rfl
    · simp
    · exact h
    · exact hc
    · exact hfix
  · right
    apply Subtype.ext
    ext x
    have hc : (D12.pi g : AddAut D12.A) cD = bD := by
      have h3 := hsum
      rw [h] at h3
      exact add_left_cancel (by rw [h3, add_comm, ← bD_add_cD])
    rcases D12_A_cases x with rfl | rfl | rfl | rfl
    · simp
    · rw [h, D12_pi_gSwap_bD]
    · rw [hc, D12_pi_gSwap_cD]
    · rw [hfix, D12_pi_fixes_aD]
  · exact absurd h hbnc

theorem D12_pi_range_card : Nat.card D12.pi.range = 2 := by
  have hg0 : (D12.pi gSwap) ∈ D12.pi.range := ⟨gSwap, rfl⟩
  have hsub : ∀ x : D12.pi.range, (x : PaperB.QAut D12.discForm) = 0
      ∨ (x : PaperB.QAut D12.discForm) = D12.pi gSwap := by
    intro x
    obtain ⟨g, hg⟩ := x.2
    rw [← hg]
    exact D12_range_cases g
  have hne : (⟨D12.pi gSwap, hg0⟩ : D12.pi.range) ≠ 0 := by
    intro h
    exact D12_pi_gSwap_ne_zero (congrArg Subtype.val h)
  let f : Bool → D12.pi.range := fun b =>
    if b then ⟨D12.pi gSwap, hg0⟩ else 0
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      cases a
      · cases b
        · rfl
        · exfalso
          have h2 : (0 : D12.pi.range) = ⟨D12.pi gSwap, hg0⟩ := hab
          exact hne h2.symm
      · cases b
        · exfalso
          have h2 : (⟨D12.pi gSwap, hg0⟩ : D12.pi.range) = 0 := hab
          exact hne h2
        · rfl
    · intro x
      rcases hsub x with h | h
      · refine ⟨false, ?_⟩
        show (if false then (⟨D12.pi gSwap, hg0⟩ : D12.pi.range) else 0) = x
        simp only [Bool.false_eq_true, if_false]
        exact Subtype.ext h.symm
      · refine ⟨true, ?_⟩
        show (if true then (⟨D12.pi gSwap, hg0⟩ : D12.pi.range) else 0) = x
        simp only [if_true]
        exact Subtype.ext h.symm
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  simpa using hcard.symm

def tauF1Fun (u : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (u.1, u.1 + u.2)

def tauF1 : AddAut (ZMod 2 × ZMod 2) where
  toFun := tauF1Fun
  invFun := tauF1Fun
  left_inv := by
    intro u; rcases u with ⟨i, j⟩
    show (i, i + (i + j)) = (i, j)
    exact Prod.ext rfl (by fin_cases i <;> fin_cases j <;> decide)
  right_inv := by
    intro u; rcases u with ⟨i, j⟩
    show (i, i + (i + j)) = (i, j)
    exact Prod.ext rfl (by fin_cases i <;> fin_cases j <;> decide)
  map_add' := by
    intro u v
    rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩
    show (i + i', (i + i') + (j + j')) = (i, i + j) + (i', i' + j')
    rw [Prod.mk_add_mk]
    exact Prod.ext rfl (by abel)

lemma tauF1_zero : tauF1 0 = 0 := by
  show tauF1Fun (0, 0) = (0, 0)
  simp [tauF1Fun]

lemma tauF1_isQIsometry : PaperB.IsQIsometry qF1 tauF1 := by
  intro u
  have h0 : tauF1 u = 0 ↔ u = 0 := by
    constructor
    · intro h
      exact tauF1.injective (by rw [h, tauF1_zero])
    · intro h; rw [h, tauF1_zero]
  by_cases hu : u = 0
  · subst hu
    rw [tauF1_zero]
  · have h1 : tauF1 u ≠ 0 := fun h => hu (h0.mp h)
    rw [qF1_eq_half u hu, qF1_eq_half (tauF1 u) h1]

noncomputable def phiShear : PaperB.QAut D12.discForm :=
  ⟨eD.symm.trans (tauF1.trans eD), by
    intro x
    obtain ⟨u, rfl⟩ := eD.surjective x
    show D12.discForm (eD (tauF1 (eD.symm (eD u)))) = D12.discForm (eD u)
    rw [eD.symm_apply_apply, D12_discForm_isometric_F1 (tauF1 u),
      D12_discForm_isometric_F1 u, tauF1_isQIsometry u]⟩

lemma phiShear_aD : (phiShear : AddAut D12.A) aD = bD := by
  have h : aD = eD (1, 1) := eD_apply11.symm
  rw [h]
  show eD (tauF1 (eD.symm (eD (1, 1)))) = bD
  rw [eD.symm_apply_apply]
  have h2 : tauF1 (1, 1) = (1, 0) := by
    show tauF1Fun (1, 1) = (1, 0)
    exact Prod.ext rfl (by decide)
  rw [h2, eD_apply10]

lemma bD_ne_aD : bD ≠ aD := by
  intro h
  apply cD_ne_zero
  have h2 : bD + cD = bD + 0 := by rw [add_zero, ← aD_eq, ← h]
  exact add_left_cancel h2

/-- `π` is not surjective for `D_12`. -/
theorem D12_not_surjective : ¬ D12.PiSurjective := by
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj phiShear
  have hfix : (D12.pi g : AddAut D12.A) aD = aD := D12_pi_fixes_aD g
  have hg' : (D12.pi g : AddAut D12.A) = (phiShear : AddAut D12.A) := congrArg Subtype.val hg
  rw [hg', phiShear_aD] at hfix
  exact bD_ne_aD hfix

end TestForms
end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.TestForms.D12_discForm_isometric_F1
#print axioms PaperB.TestForms.D12_pi_fixes_aD
#print axioms PaperB.TestForms.D12_pi_gSwap_cD
#print axioms PaperB.TestForms.D12_pi_range_card
#print axioms PaperB.TestForms.D12_not_surjective
#print axioms PaperB.TestForms.class_eq_aD_of_norm_one

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

/-- The vector `d/6` in `L ⊗ ℚ`. -/
def sixthVec (d : L.LZ) : L.VQ := fun i => (d i : ℚ) / 6

lemma GQ_mulVec_sixthVec (d : L.LZ) :
    L.GQ *ᵥ L.sixthVec d = (1/6 : ℚ) • L.ofInt (L.G *ᵥ d) := by
  have h : L.sixthVec d = (1/6 : ℚ) • L.ofInt d := by
    ext i; simp [sixthVec, ofInt_apply]; ring
  rw [h, Matrix.mulVec_smul, L.GQ_mulVec_ofInt]

/-- `d/6 ∈ L^∨` when `G d` is divisible by `6`. -/
def dualOfSixth (d : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i) : L.dualLattice :=
  ⟨L.sixthVec d, by
    rw [L.mem_dualLattice_iff_int]
    intro i
    obtain ⟨m, hm⟩ := hd i
    refine ⟨m, ?_⟩
    rw [L.GQ_mulVec_sixthVec]
    simp only [Pi.smul_apply, smul_eq_mul, ofInt_apply, hm]
    push_cast
    ring⟩

/-- The class of `d/6` in `A_L`. -/
def cl6 (d : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i) : L.A :=
  L.mkA (L.dualOfSixth d hd)

lemma cl6_eq_iff (d e : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i)
    (he : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ e) i) :
    L.cl6 d hd = L.cl6 e he ↔ ∀ i, (6 : ℤ) ∣ d i - e i := by
  rw [cl6, cl6, L.mkA_eq_iff, L.mem_intSubgroup_iff, L.mem_intLattice_iff]
  constructor
  · rintro ⟨v, hv⟩ i
    have hi := congrFun hv i
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, dualOfSixth, sixthVec, ofInt_apply] at hi
    have h2 : ((d i - e i : ℤ) : ℚ) = ((6 * v i : ℤ) : ℚ) := by
      push_cast
      linarith
    exact ⟨v i, by exact_mod_cast h2⟩
  · intro h
    choose v hv using h
    refine ⟨v, ?_⟩
    ext i
    simp only [AddSubgroup.coe_sub, Pi.sub_apply, dualOfSixth, sixthVec, ofInt_apply]
    have hi := hv i
    have hi' : (d i : ℚ) - (e i : ℚ) = 6 * (v i : ℚ) := by
      have h2 : ((d i - e i : ℤ) : ℚ) = ((6 * v i : ℤ) : ℚ) := by rw [hi]
      exact_mod_cast h2
    linarith

lemma cl6_zero_fun : L.cl6 0 (fun i => by simp) = 0 := by
  have h : L.dualOfSixth 0 (fun i => by simp) = 0 := by
    apply Subtype.ext
    funext i
    simp [dualOfSixth, sixthVec]
  show L.mkA (L.dualOfSixth 0 _) = 0
  rw [h]
  rfl

lemma cl6_eq_zero_iff (d : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i) :
    L.cl6 d hd = 0 ↔ ∀ i, (6 : ℤ) ∣ d i := by
  have h0 : L.cl6 (0 : L.LZ) (fun i => by simp) = (0 : L.A) := L.cl6_zero_fun
  rw [← h0, L.cl6_eq_iff]
  constructor <;> intro h' i
  · simpa using h' i
  · simpa using h' i

lemma zsmul_cl6 (m : ℤ) (d : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i)
    (hmd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ (m • d)) i) :
    m • L.cl6 d hd = L.cl6 (m • d) hmd := by
  have h : m • L.dualOfSixth d hd = L.dualOfSixth (m • d) hmd := by
    apply Subtype.ext
    funext i
    simp only [AddSubgroup.coe_zsmul, dualOfSixth, sixthVec, Pi.smul_apply, smul_eq_mul,
      Int.cast_mul]
    ring
  calc m • L.cl6 d hd = m • L.mkA (L.dualOfSixth d hd) := rfl
    _ = L.mkA (m • L.dualOfSixth d hd) := by rw [← L.mkAHom_apply, ← L.mkAHom_apply, map_zsmul]
    _ = L.mkA (L.dualOfSixth (m • d) hmd) := by rw [h]

lemma discForm_cl6_eq (d : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i) :
    L.discForm (L.cl6 d hd)
      = ((∑ i, (d i : ℚ) * ((L.G *ᵥ d) i : ℚ)) / 72 : ℚ) := by
  have hq : L.discForm (L.cl6 d hd) = L.qQ (L.sixthVec d) := rfl
  rw [hq, EvenLattice.qQ, L.bilinQ_apply', L.GQ_mulVec_sixthVec, dotProduct]
  have hS : (∑ i : Fin L.n, L.sixthVec d i * ((1/6 : ℚ) • L.ofInt (L.G *ᵥ d)) i) * 36
      = ∑ i : Fin L.n, (d i : ℚ) * ((L.G *ᵥ d) i : ℚ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sixthVec, Pi.smul_apply, smul_eq_mul, ofInt_apply]
    ring
  rw [← hS]
  congr 1
  ring

end EvenLattice
end AutLiftCore

namespace PaperB
namespace TestForms

open Matrix AutLiftCore AutLiftCore.EvenLattice

/-- Gram matrix of `-E_7 ⊕ ⟨-6⟩` (`8 × 8`). -/
def gramE7 : Matrix (Fin 8) (Fin 8) ℤ := !![-2, 1, 0, 0, 0, 0, 0, 0; 1, -2, 1, 0, 0, 0, 0, 0; 0, 1, -2, 1, 0, 0, 1, 0; 0, 0, 1, -2, 1, 0, 0, 0; 0, 0, 0, 1, -2, 1, 0, 0; 0, 0, 0, 0, 1, -2, 0, 0; 0, 0, 1, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, 0, 0, -6]

/-- `6 G^{-1}` for `G = gramE7` (`8 × 8`, integer). -/
def D6 : Matrix (Fin 8) (Fin 8) ℤ := !![-12, -18, -24, -18, -12, -6, -12, 0; -18, -36, -48, -36, -24, -12, -24, 0; -24, -48, -72, -54, -36, -18, -36, 0; -18, -36, -54, -45, -30, -15, -27, 0; -12, -24, -36, -30, -24, -12, -18, 0; -6, -12, -18, -15, -12, -9, -9, 0; -12, -24, -36, -27, -18, -9, -21, 0; 0, 0, 0, 0, 0, 0, 0, -1]

lemma gramE7_transpose : gramE7ᵀ = gramE7 := by decide

lemma gramE7_even_diag : ∀ i : Fin 8, Even (gramE7 i i) := by decide

lemma gramE7_mul_D6 : gramE7 * D6 = (6 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

lemma gramE7_det_ne_zero : gramE7.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det gramE7_mul_D6
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  norm_num at h

/-- The lattice `-E_7 ⊕ ⟨-6⟩`. -/
abbrev E7L : EvenLattice where
  n := 8
  G := gramE7
  symm := gramE7_transpose
  even_diag := gramE7_even_diag
  det_ne_zero := gramE7_det_ne_zero

def dcol6 (j : Fin 8) : Fin 8 → ℤ := fun i => D6 i j

lemma E7_mulVec_dcol6 (j : Fin 8) :
    gramE7 *ᵥ dcol6 j = (6 : ℤ) • Pi.single j (1 : ℤ) := by
  funext i
  have h := congr_fun (congr_fun gramE7_mul_D6 i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, dcol6, Matrix.smul_apply, Matrix.one_apply,
    Pi.smul_apply, Pi.single_apply] using h

lemma six_dvd_col6 (j : Fin 8) : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ dcol6 j) i := by
  intro i
  rw [E7_mulVec_dcol6 j]
  exact ⟨(Pi.single j (1 : ℤ) : Fin 8 → ℤ) i, by simp [Pi.smul_apply, Pi.single_apply, mul_comm]⟩

noncomputable def uE (j : Fin 8) : E7L.A := E7L.cl6 (dcol6 j) (six_dvd_col6 j)

noncomputable def aE : E7L.A := uE 3
noncomputable def vE : E7L.A := uE 7
noncomputable def bE : E7L.A := (3 : ℤ) • vE
noncomputable def cE : E7L.A := (2 : ℤ) • vE

lemma uE_eq_zero : uE 0 = 0 ∧ uE 1 = 0 ∧ uE 2 = 0 ∧ uE 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [uE, E7L.cl6_eq_zero_iff]
    decide

lemma uE3 : uE 3 = aE := rfl
lemma uE7 : uE 7 = vE := rfl

lemma uE5 : uE 5 = aE := by
  rw [uE, aE, uE, E7L.cl6_eq_iff]
  decide

lemma uE6 : uE 6 = aE := by
  rw [uE, aE, uE, E7L.cl6_eq_iff]
  decide

lemma two_zsmul_aE : (2 : ℤ) • aE = 0 := by
  have hmd : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ (2 • dcol6 3)) i := by
    intro i
    rw [Matrix.mulVec_smul, E7_mulVec_dcol6 3]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨2 * (Pi.single 3 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h2 : (2 : ℤ) • aE = E7L.cl6 (2 • dcol6 3) hmd := by
    rw [aE, uE, E7L.zsmul_cl6 (2 : ℤ) (dcol6 3) (six_dvd_col6 3) hmd]
    rfl
  rw [h2, E7L.cl6_eq_zero_iff]
  decide

lemma six_zsmul_vE : (6 : ℤ) • vE = 0 := by
  have hmd : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ (6 • dcol6 7)) i := by
    intro i
    rw [Matrix.mulVec_smul, E7_mulVec_dcol6 7]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨6 * (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h2 : (6 : ℤ) • vE = E7L.cl6 (6 • dcol6 7) hmd := by
    rw [vE, uE, E7L.zsmul_cl6 (6 : ℤ) (dcol6 7) (six_dvd_col6 7) hmd]
    rfl
  rw [h2, E7L.cl6_eq_zero_iff]
  decide

lemma bE_add_self : bE + bE = 0 := by
  have h : (2 : ℤ) • bE = 0 := by
    rw [bE, smul_smul, show (2 : ℤ) * 3 = 6 from by norm_num, six_zsmul_vE]
  rwa [two_zsmul] at h

lemma cE_add_cE_add_cE : cE + cE + cE = 0 := by
  have h : (3 : ℤ) • cE = 0 := by
    rw [cE, smul_smul, show (3 : ℤ) * 2 = 6 from by norm_num, six_zsmul_vE]
  have h3 : (3 : ℤ) • cE = cE + cE + cE := by
    rw [show (3 : ℤ) = 2 + 1 from by norm_num, add_zsmul, two_zsmul, one_zsmul]
  rw [← h3, h]

lemma discForm_aE : E7L.discForm aE = ((1/4 : ℚ) : PaperB.QZ) := by
  have h := E7L.discForm_cl6_eq (dcol6 3) (six_dvd_col6 3)
  have hsumZ : (∑ i : Fin 8, dcol6 3 i * (gramE7 *ᵥ dcol6 3) i) = -270 := by decide
  have hsum : (∑ i : Fin 8, (dcol6 3 i : ℚ) * ((E7L.G *ᵥ dcol6 3) i : ℚ)) = ((-270 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  rw [show aE = E7L.cl6 (dcol6 3) (six_dvd_col6 3) from rfl, h, hsum]
  exact coe_QZ_eq_of_sub_int (-4) (by norm_num)

lemma discForm_vE : E7L.discForm vE = ((-1/12 : ℚ) : PaperB.QZ) := by
  have h := E7L.discForm_cl6_eq (dcol6 7) (six_dvd_col6 7)
  have hsumZ : (∑ i : Fin 8, dcol6 7 i * (gramE7 *ᵥ dcol6 7) i) = -6 := by decide
  have hsum : (∑ i : Fin 8, (dcol6 7 i : ℚ) * ((E7L.G *ᵥ dcol6 7) i : ℚ)) = ((-6 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  rw [show vE = E7L.cl6 (dcol6 7) (six_dvd_col6 7) from rfl, h, hsum]
  exact coe_QZ_eq_of_sub_int 0 (by norm_num)

lemma discForm_bE : E7L.discForm bE = ((1/4 : ℚ) : PaperB.QZ) := by
  have hdvd : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ (3 • dcol6 7)) i := by
    intro i
    rw [Matrix.mulVec_smul, E7_mulVec_dcol6 7]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨3 * (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h := E7L.discForm_cl6_eq (3 • dcol6 7) hdvd
  have hsumZ : (∑ i : Fin 8, (3 • dcol6 7) i * (gramE7 *ᵥ (3 • dcol6 7)) i) = -54 := by decide
  have hsum : (∑ i : Fin 8, ((3 • dcol6 7) i : ℚ) * ((E7L.G *ᵥ (3 • dcol6 7)) i : ℚ))
      = ((-54 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  have hc : bE = E7L.cl6 (3 • dcol6 7) hdvd := by
    rw [bE, vE, uE, E7L.zsmul_cl6 (3 : ℤ) (dcol6 7) (six_dvd_col6 7) hdvd]
    rfl
  have h2 : E7L.discForm (E7L.cl6 (3 • dcol6 7) hdvd) = ((1/4 : ℚ) : PaperB.QZ) := by
    rw [h, hsum]
    exact coe_QZ_eq_of_sub_int (-1) (by norm_num)
  rw [hc]
  exact h2

lemma discForm_cE : E7L.discForm cE = ((2/3 : ℚ) : PaperB.QZ) := by
  have hdvd : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ (2 • dcol6 7)) i := by
    intro i
    rw [Matrix.mulVec_smul, E7_mulVec_dcol6 7]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨2 * (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h := E7L.discForm_cl6_eq (2 • dcol6 7) hdvd
  have hsumZ : (∑ i : Fin 8, (2 • dcol6 7) i * (gramE7 *ᵥ (2 • dcol6 7)) i) = -24 := by decide
  have hsum : (∑ i : Fin 8, ((2 • dcol6 7) i : ℚ) * ((E7L.G *ᵥ (2 • dcol6 7)) i : ℚ))
      = ((-24 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  have hc : cE = E7L.cl6 (2 • dcol6 7) hdvd := by
    rw [cE, vE, uE, E7L.zsmul_cl6 (2 : ℤ) (dcol6 7) (six_dvd_col6 7) hdvd]
    rfl
  have h2 : E7L.discForm (E7L.cl6 (2 • dcol6 7) hdvd) = ((2/3 : ℚ) : PaperB.QZ) := by
    rw [h, hsum]
    exact coe_QZ_eq_of_sub_int (-1) (by norm_num)
  rw [hc]
  exact h2

end TestForms
end PaperB

#print axioms PaperB.TestForms.discForm_aE
#print axioms PaperB.TestForms.discForm_vE
#print axioms PaperB.TestForms.discForm_bE
#print axioms PaperB.TestForms.discForm_cE
#print axioms PaperB.TestForms.uE5
#print axioms PaperB.TestForms.uE6
#print axioms PaperB.TestForms.two_zsmul_aE
#print axioms PaperB.TestForms.six_zsmul_vE
#print axioms PaperB.TestForms.bE_add_self
#print axioms PaperB.TestForms.cE_add_cE_add_cE

namespace AutLiftCore
namespace EvenLattice

variable (L : EvenLattice)

lemma cl6_add (d e : L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ d) i)
    (he : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ e) i) (hde : ∀ i, (6 : ℤ) ∣ (L.G *ᵥ (d + e)) i) :
    L.cl6 (d + e) hde = L.cl6 d hd + L.cl6 e he := by
  have hx : L.dualOfSixth (d + e) hde = L.dualOfSixth d hd + L.dualOfSixth e he := by
    apply Subtype.ext
    funext i
    simp only [AddSubgroup.coe_add, Pi.add_apply, dualOfSixth, sixthVec]
    push_cast
    ring
  show L.mkA (L.dualOfSixth (d + e) hde) = L.mkA (L.dualOfSixth d hd) + L.mkA (L.dualOfSixth e he)
  rw [hx, ← L.mkAHom_apply, ← L.mkAHom_apply, ← L.mkAHom_apply, map_add]

end EvenLattice
end AutLiftCore

namespace PaperB
namespace TestForms

open Matrix AutLiftCore AutLiftCore.EvenLattice

/-- The order-`12` form `A = (ℤ/2)² × ℤ/3`, `q = x²/4 + y²/4 + 2z²/3`. -/
def qAQ (x y : ZMod 2) (z : ZMod 3) : ℚ :=
  (x.val : ℚ) ^ 2 / 4 + (y.val : ℚ) ^ 2 / 4 + 2 * (z.val : ℚ) ^ 2 / 3

def qA (u : ZMod 2 × ZMod 2 × ZMod 3) : PaperB.QZ := ((qAQ u.1 u.2.1 u.2.2 : ℚ) : PaperB.QZ)

lemma zmod3_val_zero : (0 : ZMod 3).val = 0 := rfl
lemma zmod3_val_one : (1 : ZMod 3).val = 1 := rfl
lemma zmod3_val_two : (2 : ZMod 3).val = 2 := rfl

lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h := a.val_lt
  have h2 : a = ((a.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val a).symm
  have h3 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h3 with h0 | h1 | h2'
  · left; rw [h2, h0]; simp
  · right; left; rw [h2, h1]; norm_num
  · right; right; rw [h2, h2']; norm_num

lemma qA_eq_zero_iff (u : ZMod 2 × ZMod 2 × ZMod 3) : qA u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [qA] at h
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    simp at hn
    have h12 : (n : ℚ) * 12 = (u.1.val : ℚ) ^ 2 * 3 + (u.2.1.val : ℚ) ^ 2 * 3
        + (u.2.2.val : ℚ) ^ 2 * 8 := by
      rw [hn]; simp [qAQ]; ring
    have hZ : n * 12 = (u.1.val : ℤ) ^ 2 * 3 + (u.2.1.val : ℤ) ^ 2 * 3
        + (u.2.2.val : ℤ) ^ 2 * 8 := by
      exact_mod_cast h12
    have hx := u.1.val_lt
    have hy := u.2.1.val_lt
    have hz := u.2.2.val_lt
    rcases zmod2_eq_zero_or_one u.1 with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one u.2.1 with h2 | h2 <;>
      rcases zmod3_cases u.2.2 with h3 | h3 | h3
    · exact Prod.ext h1 (Prod.ext h2 h3)
    all_goals
      exfalso
      simp [h1, h2, h3, zmod2_val_zero, zmod2_val_one, zmod3_val_zero, zmod3_val_one,
        zmod3_val_two] at hZ
      omega
  · rintro rfl
    simp [qA, qAQ]

noncomputable def intSmulHom {G : Type*} [AddCommGroup G] (z : G) : ℤ →+ G where
  toFun x := x • z
  map_zero' := zero_zsmul z
  map_add' := fun x y => add_zsmul z x y

noncomputable def zmod3Smul {G : Type*} [AddCommGroup G] (z : G) (hz : (3 : ℤ) • z = 0) :
    ZMod 3 →+ G :=
  ZMod.lift 3 ⟨intSmulHom z, hz⟩

lemma zmod3Smul_eq {G : Type*} [AddCommGroup G] (z : G) (hz : (3 : ℤ) • z = 0) (k : ZMod 3) :
    zmod3Smul z hz k = (k.val : ℤ) • z := by
  have hk : ((k.val : ℤ) : ZMod 3) = k := by
    push_cast
    exact ZMod.natCast_zmod_val k
  conv_lhs => rw [← hk]
  show ZMod.lift 3 ⟨intSmulHom z, hz⟩ ((k.val : ℤ) : ZMod 3) = (k.val : ℤ) • z
  rw [ZMod.lift_coe]
  rfl


lemma zmod3Smul_one {G : Type*} [AddCommGroup G] (z : G) (hz : (3 : ℤ) • z = 0) :
    zmod3Smul z hz 1 = z := by
  rw [zmod3Smul_eq, zmod3_val_one]
  simp

lemma zmod3Smul_two {G : Type*} [AddCommGroup G] (z : G) (hz : (3 : ℤ) • z = 0) :
    zmod3Smul z hz 2 = z + z := by
  rw [zmod3Smul_eq, zmod3_val_two]
  simp [two_zsmul]

lemma zmod2_ite_smul {G : Type*} [AddCommGroup G] (a : G) (i : ZMod 2) :
    (if i = 0 then 0 else a) = (i.val : ℤ) • a := by
  rcases zmod2_eq_zero_or_one i with rfl | rfl
  · simp
  · rw [if_neg (by decide : ¬ (1 : ZMod 2) = 0), zmod2_val_one]
    simp

lemma aE_add_self : aE + aE = 0 := by
  have h : (2 : ℤ) • aE = 0 := two_zsmul_aE
  rwa [two_zsmul] at h

lemma cE_three : (3 : ℤ) • cE = 0 := by
  have h : (3 : ℤ) • cE = cE + cE + cE := by
    rw [show (3 : ℤ) = 2 + 1 from by norm_num, add_zsmul, two_zsmul, one_zsmul]
  rw [h]
  exact cE_add_cE_add_cE

/-- The homomorphism `(ℤ/2)² × ℤ/3 → A_{-E_7 ⊕ ⟨-6⟩}`, `(i,j,k) ↦ i a + j b + k c`. -/
noncomputable def phiE : (ZMod 2 × ZMod 2 × ZMod 3) →+ E7L.A :=
  ((zmod2Hom aE aE_add_self).comp (AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 3)) +
    (zmod2Hom bE bE_add_self).comp
      ((AddMonoidHom.fst (ZMod 2) (ZMod 3)).comp
        (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 3)))) +
  (zmod3Smul cE cE_three).comp
    ((AddMonoidHom.snd (ZMod 2) (ZMod 3)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 3)))

lemma phiE_apply (i j : ZMod 2) (k : ZMod 3) :
    phiE (i, j, k) = (if i = 0 then 0 else aE) + (if j = 0 then 0 else bE)
      + zmod3Smul cE cE_three k := by
  simp [phiE, zmod2Hom]

lemma phiE_100 : phiE (1, 0, 0) = aE := by
  rw [phiE_apply]; simp

lemma phiE_010 : phiE (0, 1, 0) = bE := by
  rw [phiE_apply]; simp

lemma phiE_001 : phiE (0, 0, 1) = cE := by
  rw [phiE_apply]; simp [zmod3Smul_one]

lemma phiE_002 : phiE (0, 0, 2) = cE + cE := by
  rw [phiE_apply]; simp [zmod3Smul_two]

lemma phiE_012 : phiE (0, 1, 2) = vE := by
  rw [phiE_apply, if_pos rfl, if_neg (by decide : ¬ (1 : ZMod 2) = 0), zero_add, zmod3Smul_two]
  have h1 : cE + cE = (4 : ℤ) • vE := by
    rw [show cE = (2 : ℤ) • vE from rfl, ← add_zsmul]; norm_num
  rw [show bE = (3 : ℤ) • vE from rfl, h1, ← add_zsmul]
  rw [show (3 : ℤ) + 4 = 1 + 6 from by norm_num, add_zsmul, one_zsmul, six_zsmul_vE, add_zero]

lemma phiE_components (i j : ZMod 2) (k : ZMod 3) :
    phiE (i, j, k) = (i.val : ℤ) • aE + (j.val : ℤ) • bE + (k.val : ℤ) • cE := by
  rw [phiE_apply, zmod2_ite_smul aE i, zmod2_ite_smul bE j, zmod3Smul_eq cE cE_three k]

lemma polar_zero_left_E (y : E7L.A) : E7L.polar 0 y = 0 := by
  rw [← E7L.polar_discForm]
  simp [PaperB.polar, E7L.discForm_zero]

lemma polar_zero_right_E (x : E7L.A) : E7L.polar x 0 = 0 := by
  rw [← E7L.polar_discForm]
  simp [PaperB.polar, E7L.discForm_zero]

lemma polar_nsmul_left_E (x y : E7L.A) (n : ℕ) :
    E7L.polar (n • x) y = n • E7L.polar x y := by
  induction n with
  | zero => simp [polar_zero_left_E]
  | succ m ih => rw [succ_nsmul, E7L.polar_add_left, ih, succ_nsmul]

lemma polar_nsmul_right_E (x y : E7L.A) (n : ℕ) :
    E7L.polar x (n • y) = n • E7L.polar x y := by
  induction n with
  | zero => simp [polar_zero_right_E]
  | succ m ih => rw [succ_nsmul, E7L.polar_add_right, ih, succ_nsmul]

lemma discForm_nsmul_E (x : E7L.A) (n : ℕ) :
    E7L.discForm (n • x) = (n * n) • E7L.discForm x := by
  induction n with
  | zero => simp [E7L.discForm_zero]
  | succ m ih =>
    have hpol : E7L.polar x x = 2 • E7L.discForm x := by
      rw [← E7L.polar_discForm]
      exact (E7L.isQuadQZ_discForm).polar_self x
    rw [succ_nsmul, E7L.discForm_add, ih, polar_nsmul_left_E, hpol]
    have h1 : (m * m) • E7L.discForm x + E7L.discForm x
        = (m * m + 1) • E7L.discForm x := by
      rw [add_nsmul, one_nsmul]
    rw [h1, ← mul_nsmul, ← add_nsmul]
    congr 1
    ring

lemma polar_cl6_eq (d e : E7L.LZ) (hd : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ d) i)
    (he : ∀ i, (6 : ℤ) ∣ (E7L.G *ᵥ e) i) :
    E7L.polar (E7L.cl6 d hd) (E7L.cl6 e he)
      = E7L.polarQ (E7L.sixthVec d) (E7L.sixthVec e) := rfl

lemma polar_aE_vE : E7L.polar aE vE = 0 := by
  have h := polar_cl6_eq (dcol6 3) (dcol6 7) (six_dvd_col6 3) (six_dvd_col6 7)
  rw [show aE = E7L.cl6 (dcol6 3) (six_dvd_col6 3) from rfl,
    show vE = E7L.cl6 (dcol6 7) (six_dvd_col6 7) from rfl, h]
  rw [EvenLattice.polarQ, E7L.bilinQ_apply', E7L.GQ_mulVec_sixthVec, E7_mulVec_dcol6 7]
  have hvec : (1/6 : ℚ) • E7L.ofInt ((6 : ℤ) • Pi.single 7 (1 : ℤ) : Fin 8 → ℤ)
      = E7L.ofInt (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply]
    push_cast
    ring
  rw [hvec, dotProduct]
  have hsum : (∑ i : Fin 8, E7L.sixthVec (dcol6 3) i
      * E7L.ofInt (Pi.single 7 (1 : ℤ) : Fin 8 → ℤ) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h37 : dcol6 3 7 = 0 := by decide
    by_cases hi : i = 7
    · subst hi
      simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, Pi.single_apply, h37]
    · simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, Pi.single_apply, hi]
  rw [hsum]
  simp

lemma polar_aE_bE : E7L.polar aE bE = 0 := by
  have hv := polar_aE_vE
  have hb : bE = vE + vE + vE := by
    rw [show bE = (3 : ℤ) • vE from rfl, show (3 : ℤ) = 2 + 1 from by norm_num, add_zsmul,
      two_zsmul, one_zsmul]
  rw [hb, E7L.polar_add_right, E7L.polar_add_right, hv]
  simp

lemma polar_aE_cE : E7L.polar aE cE = 0 := by
  have hv := polar_aE_vE
  have hc : cE = vE + vE := by
    rw [show cE = (2 : ℤ) • vE from rfl, two_zsmul]
  rw [hc, E7L.polar_add_right, hv]
  simp

lemma polar_bE_cE : E7L.polar bE cE = 0 := by
  have hb3 : bE = (3 : ℕ) • vE := by
    rw [show bE = (3 : ℤ) • vE from rfl]
    exact natCast_zsmul vE 3
  have hc2 : cE = (2 : ℕ) • vE := by
    rw [show cE = (2 : ℤ) • vE from rfl]
    exact natCast_zsmul vE 2
  have hvv : E7L.polar vE vE = ((-1/6 : ℚ) : PaperB.QZ) := by
    rw [← E7L.polar_discForm, (E7L.isQuadQZ_discForm).polar_self, discForm_vE]
    rw [two_nsmul, ← AddCircle.coe_add]
    norm_num
  rw [hb3, hc2, polar_nsmul_left_E, polar_nsmul_right_E, hvv, ← mul_nsmul]
  rw [← AddCircle.coe_nsmul]
  norm_num

lemma discForm_phiE (u : ZMod 2 × ZMod 2 × ZMod 3) :
    E7L.discForm (phiE u) = qA u := by
  rcases u with ⟨i, j, k⟩
  rw [phiE_components]
  have h1 : (i.val : ℤ) • aE = i.val • aE := by rw [natCast_zsmul]
  have h2 : (j.val : ℤ) • bE = j.val • bE := by rw [natCast_zsmul]
  have h3 : (k.val : ℤ) • cE = k.val • cE := by rw [natCast_zsmul]
  rw [h1, h2, h3]
  have hp : E7L.polar (i.val • aE) (j.val • bE) = 0 := by
    rw [polar_nsmul_left_E, polar_nsmul_right_E, polar_aE_bE, smul_zero, smul_zero]
  have hp2 : E7L.polar (i.val • aE) (k.val • cE) = 0 := by
    rw [polar_nsmul_left_E, polar_nsmul_right_E, polar_aE_cE, smul_zero, smul_zero]
  have hp3 : E7L.polar (j.val • bE) (k.val • cE) = 0 := by
    rw [polar_nsmul_left_E, polar_nsmul_right_E, polar_bE_cE, smul_zero, smul_zero]
  have hsum1 : E7L.polar (i.val • aE + j.val • bE) (k.val • cE) = 0 := by
    rw [E7L.polar_add_left, hp2, hp3, add_zero]
  have hadd1 : E7L.discForm (i.val • aE + j.val • bE)
      = E7L.discForm (i.val • aE) + E7L.discForm (j.val • bE) := by
    rw [E7L.discForm_add, hp, add_zero]
  have hadd2 : E7L.discForm (i.val • aE + j.val • bE + k.val • cE)
      = E7L.discForm (i.val • aE + j.val • bE) + E7L.discForm (k.val • cE) := by
    rw [E7L.discForm_add, hsum1, add_zero]
  rw [hadd2, hadd1, discForm_nsmul_E, discForm_nsmul_E, discForm_nsmul_E, discForm_aE,
    discForm_bE, discForm_cE]
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]
  rw [← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  simp only [nsmul_eq_mul, qAQ]
  push_cast
  ring

lemma phiE_injective : Function.Injective phiE := by
  intro u v huv
  have h : phiE (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hq : qA (u - v) = 0 := by
    rw [← discForm_phiE, h, E7L.discForm_zero]
  exact sub_eq_zero.mp ((qA_eq_zero_iff (u - v)).mp hq)

lemma dualCol_eq_sixthVec (j : Fin 8) :
    (E7L.dualCol j).1 = E7L.sixthVec (dcol6 j) := by
  apply E7L.GQ_mulVec_injective
  have hdc : (E7L.dualCol j).1 = E7L.dualColVec j := rfl
  rw [hdc]
  show E7L.GQ *ᵥ E7L.dualColVec j = E7L.GQ *ᵥ E7L.sixthVec (dcol6 j)
  rw [E7L.GQ_mulVec_dualColVec, E7L.GQ_mulVec_sixthVec, E7_mulVec_dcol6 j]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply, Pi.single_apply]
  split_ifs <;> norm_num

lemma mkA_dualCol_eq_uE (j : Fin 8) : E7L.mkA (E7L.dualCol j) = uE j := by
  have h : E7L.dualCol j = E7L.dualOfSixth (dcol6 j) (six_dvd_col6 j) :=
    Subtype.ext (dualCol_eq_sixthVec j)
  rw [h]
  rfl

lemma toAHom_eq_sum_uE (k : Fin 8 → ℤ) : E7L.toAHom k = ∑ j, k j • uE j := by
  show ∑ j, k j • E7L.mkA (E7L.dualCol j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [mkA_dualCol_eq_uE]

lemma phiE_surjective : Function.Surjective phiE := by
  have hmem : ∀ j : Fin 8, ∃ t : ZMod 2 × ZMod 2 × ZMod 3, phiE t = uE j := by
    intro j
    fin_cases j
    · exact ⟨0, by change phiE 0 = uE 0; rw [map_zero, uE_eq_zero.1]⟩
    · exact ⟨0, by change phiE 0 = uE 1; rw [map_zero, uE_eq_zero.2.1]⟩
    · exact ⟨0, by change phiE 0 = uE 2; rw [map_zero, uE_eq_zero.2.2.1]⟩
    · exact ⟨(1, 0, 0), by change phiE (1, 0, 0) = uE 3; rw [phiE_100]; rfl⟩
    · exact ⟨0, by change phiE 0 = uE 4; rw [map_zero, uE_eq_zero.2.2.2]⟩
    · exact ⟨(1, 0, 0), by change phiE (1, 0, 0) = uE 5; rw [phiE_100, uE5]⟩
    · exact ⟨(1, 0, 0), by change phiE (1, 0, 0) = uE 6; rw [phiE_100, uE6]⟩
    · exact ⟨(0, 1, 2), by change phiE (0, 1, 2) = uE 7; rw [uE7, phiE_012]⟩
  intro x
  obtain ⟨k, hk⟩ := E7L.toAHom_surjective x
  rw [← hk, toAHom_eq_sum_uE]
  choose t ht using hmem
  refine ⟨∑ j, k j • t j, ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, ht j]

noncomputable def eE : (ZMod 2 × ZMod 2 × ZMod 3) ≃+ E7L.A :=
  AddEquiv.ofBijective phiE ⟨phiE_injective, phiE_surjective⟩

/-- `A_{-E_7 ⊕ ⟨-6⟩} ≃ A` as quadratic modules. -/
theorem E7_discForm_isometric_A :
    ∀ u : ZMod 2 × ZMod 2 × ZMod 3, E7L.discForm (eE u) = qA u := by
  intro u
  exact discForm_phiE u

end TestForms
end PaperB

#print axioms PaperB.TestForms.E7_discForm_isometric_A
#print axioms PaperB.TestForms.eE
#print axioms PaperB.TestForms.phiE_injective
#print axioms PaperB.TestForms.phiE_surjective
#print axioms PaperB.TestForms.discForm_phiE
#print axioms PaperB.TestForms.polar_bE_cE
#print axioms PaperB.TestForms.polar_aE_bE
#print axioms PaperB.TestForms.polar_aE_cE
#print axioms PaperB.TestForms.qA_eq_zero_iff

set_option linter.unusedVariables false

open Matrix

namespace PaperB
namespace TestSplit

open AutLiftCore AutLiftCore.EvenLattice
open PaperB.TestForms

/-! ## Cartan matrices and Gram matrices -/

/-- Cartan matrix of `A_2`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, -1; -1, 2]

/-- Cartan matrix of `D_4`. -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2]

/-- Cartan matrix of `D_6`. -/
def cartanD6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0; 0, -1, 2, -1, 0, 0; 0, 0, -1, 2, -1, -1; 0, 0, 0, -1, 2, 0; 0, 0, 0, -1, 0, 2]

/-- Cartan matrix of `E_8` (Bourbaki numbering: edges `1-3, 2-4, 3-4, 4-5, 5-6, 6-7, 7-8`). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

/-- Gram matrix of `D_4 ⊕ E_8`. -/
def gramD4E8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

/-- Gram matrix of `(-D_6) ⊕ (-A_2)`. -/
def gramDN : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, 1, 0, 0, 0, 0, 0, 0; 1, -2, 1, 0, 0, 0, 0, 0; 0, 1, -2, 1, 0, 0, 0, 0; 0, 0, 1, -2, 1, 1, 0, 0; 0, 0, 0, 1, -2, 0, 0, 0; 0, 0, 0, 1, 0, -2, 0, 0; 0, 0, 0, 0, 0, 0, -2, 1; 0, 0, 0, 0, 0, 0, 1, -2]

/-- `2 · (D_4 ⊕ E_8)^{-1}` (integral). -/
def D2F : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 2, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 8, 10, 14, 20, 16, 12, 8, 4; 0, 0, 0, 0, 10, 16, 20, 30, 24, 18, 12, 6; 0, 0, 0, 0, 14, 20, 28, 40, 32, 24, 16, 8; 0, 0, 0, 0, 20, 30, 40, 60, 48, 36, 24, 12; 0, 0, 0, 0, 16, 24, 32, 48, 40, 30, 20, 10; 0, 0, 0, 0, 12, 18, 24, 36, 30, 24, 16, 8; 0, 0, 0, 0, 8, 12, 16, 24, 20, 16, 12, 6; 0, 0, 0, 0, 4, 6, 8, 12, 10, 8, 6, 4]

/-- `6 · (-D_6 ⊕ -A_2)^{-1}` (integral). -/
def D6N : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-6, -6, -6, -6, -3, -3, 0, 0; -6, -12, -12, -12, -6, -6, 0, 0; -6, -12, -18, -18, -9, -9, 0, 0; -6, -12, -18, -24, -12, -12, 0, 0; -3, -6, -9, -12, -9, -6, 0, 0; -3, -6, -9, -12, -6, -9, 0, 0; 0, 0, 0, 0, 0, 0, -4, -2; 0, 0, 0, 0, 0, 0, -2, -4]

/-! ## The lattice `D_4 ⊕ E_8` -/

lemma gramD4E8_transpose : gramD4E8ᵀ = gramD4E8 := by decide

lemma gramD4E8_diag : ∀ i : Fin 12, gramD4E8 i i = 2 := by decide

lemma gramD4E8_mul_D2F :
    gramD4E8 * D2F = (2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide

lemma gramD4E8_det_ne_zero : gramD4E8.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det gramD4E8_mul_D2F
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  norm_num at h

/-- The test lattice `D_4 ⊕ E_8` of Theorem `thm:test`(3). -/
abbrev D4E8 : EvenLattice where
  n := 12
  G := gramD4E8
  symm := gramD4E8_transpose
  even_diag := fun i => ⟨1, by rw [gramD4E8_diag i]; norm_num⟩
  det_ne_zero := gramD4E8_det_ne_zero

def dcolF (j : Fin 12) : Fin 12 → ℤ := fun i => D2F i j

lemma G_mulVec_dcolF (j : Fin 12) :
    gramD4E8 *ᵥ dcolF j = (2 : ℤ) • Pi.single j (1 : ℤ) := by
  funext i
  have h := congr_fun (congr_fun gramD4E8_mul_D2F i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, dcolF, Matrix.smul_apply, Matrix.one_apply,
    Pi.smul_apply, Pi.single_apply] using h

lemma two_dvd_colF (j : Fin 12) : ∀ i, (2 : ℤ) ∣ (D4E8.G *ᵥ dcolF j) i := by
  intro i
  rw [G_mulVec_dcolF j]
  exact ⟨(Pi.single j (1 : ℤ) : Fin 12 → ℤ) i, by simp [Pi.smul_apply, Pi.single_apply, mul_comm]⟩

noncomputable def clF (j : Fin 12) : D4E8.A := D4E8.clOf (dcolF j) (two_dvd_colF j)

lemma dualCol_eq_halfVecF (j : Fin 12) :
    (D4E8.dualCol j).1 = D4E8.halfVec (dcolF j) := by
  apply D4E8.GQ_mulVec_injective
  have hdc : (D4E8.dualCol j).1 = D4E8.dualColVec j := rfl
  rw [hdc]
  show D4E8.GQ *ᵥ D4E8.dualColVec j = D4E8.GQ *ᵥ D4E8.halfVec (dcolF j)
  rw [D4E8.GQ_mulVec_dualColVec, D4E8.GQ_mulVec_halfVec, G_mulVec_dcolF j]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ofInt_apply, Pi.single_apply]
  split_ifs <;> norm_num

lemma mkA_dualCol_eq_clF (j : Fin 12) : D4E8.mkA (D4E8.dualCol j) = clF j := by
  have h : D4E8.dualCol j = D4E8.dualOfHalf (dcolF j) (two_dvd_colF j) := by
    apply Subtype.ext
    exact dualCol_eq_halfVecF j
  rw [h]
  rfl

lemma toAHom_eq_sum_clF (k : Fin 12 → ℤ) : D4E8.toAHom k = ∑ j, k j • clF j := by
  show ∑ j, k j • D4E8.mkA (D4E8.dualCol j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [mkA_dualCol_eq_clF]

noncomputable def bF : D4E8.A := clF 2
noncomputable def cF : D4E8.A := clF 3
noncomputable def aF : D4E8.A := clF 0

lemma clF_eq_zero_of_dvd (j : Fin 12) (hj : ∀ i, (2 : ℤ) ∣ dcolF j i) : clF j = 0 := by
  rw [clF, D4E8.clOf_eq_zero_iff]
  exact hj

lemma bF_add_cF_eq (j : Fin 12) (h : ∀ i, (2 : ℤ) ∣ dcolF j i - (dcolF 2 i + dcolF 3 i)) :
    clF j = bF + cF := by
  have hdvd : ∀ i, (2 : ℤ) ∣ (D4E8.G *ᵥ (dcolF 2 + dcolF 3)) i := by
    rw [Matrix.mulVec_add, G_mulVec_dcolF 2, G_mulVec_dcolF 3]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  have h1 : D4E8.clOf (dcolF 2 + dcolF 3) hdvd
      = D4E8.clOf (dcolF 2) (two_dvd_colF 2) + D4E8.clOf (dcolF 3) (two_dvd_colF 3) :=
    D4E8.clOf_add _ _ _ _ hdvd
  have h2 : D4E8.clOf (dcolF j) (two_dvd_colF j) = D4E8.clOf (dcolF 2 + dcolF 3) hdvd := by
    apply (D4E8.clOf_eq_iff _ _ _ _).mpr
    intro i
    simpa [Pi.add_apply] using h i
  show D4E8.clOf (dcolF j) (two_dvd_colF j)
      = D4E8.clOf (dcolF 2) (two_dvd_colF 2) + D4E8.clOf (dcolF 3) (two_dvd_colF 3)
  rw [h2, h1]

lemma bF_add_cF : bF + cF = aF :=
  (bF_add_cF_eq 0 (by decide)).symm

def tbF (j : Fin 12) : ℤ := if j.val ∈ ({0, 2} : Finset ℕ) then 1 else 0
def tcF (j : Fin 12) : ℤ := if j.val ∈ ({0, 3} : Finset ℕ) then 1 else 0

lemma clF_decomp (j : Fin 12) : clF j = tbF j • bF + tcF j • cF := by
  fin_cases j
  · change clF 0 = tbF 0 • bF + tcF 0 • cF
    rw [show tbF 0 = 1 from by decide, show tcF 0 = 1 from by decide, one_zsmul, one_zsmul]
    exact bF_add_cF_eq 0 (by decide)
  · change clF 1 = tbF 1 • bF + tcF 1 • cF
    rw [show tbF 1 = 0 from by decide, show tcF 1 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 1 (by decide)
  · change clF 2 = tbF 2 • bF + tcF 2 • cF
    rw [show tbF 2 = 1 from by decide, show tcF 2 = 0 from by decide, one_zsmul, zero_zsmul,
      add_zero]
    rfl
  · change clF 3 = tbF 3 • bF + tcF 3 • cF
    rw [show tbF 3 = 0 from by decide, show tcF 3 = 1 from by decide, zero_zsmul, one_zsmul,
      zero_add]
    rfl
  · change clF 4 = tbF 4 • bF + tcF 4 • cF
    rw [show tbF 4 = 0 from by decide, show tcF 4 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 4 (by decide)
  · change clF 5 = tbF 5 • bF + tcF 5 • cF
    rw [show tbF 5 = 0 from by decide, show tcF 5 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 5 (by decide)
  · change clF 6 = tbF 6 • bF + tcF 6 • cF
    rw [show tbF 6 = 0 from by decide, show tcF 6 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 6 (by decide)
  · change clF 7 = tbF 7 • bF + tcF 7 • cF
    rw [show tbF 7 = 0 from by decide, show tcF 7 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 7 (by decide)
  · change clF 8 = tbF 8 • bF + tcF 8 • cF
    rw [show tbF 8 = 0 from by decide, show tcF 8 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 8 (by decide)
  · change clF 9 = tbF 9 • bF + tcF 9 • cF
    rw [show tbF 9 = 0 from by decide, show tcF 9 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 9 (by decide)
  · change clF 10 = tbF 10 • bF + tcF 10 • cF
    rw [show tbF 10 = 0 from by decide, show tcF 10 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 10 (by decide)
  · change clF 11 = tbF 11 • bF + tcF 11 • cF
    rw [show tbF 11 = 0 from by decide, show tcF 11 = 0 from by decide, zero_zsmul, zero_zsmul,
      add_zero]
    exact clF_eq_zero_of_dvd 11 (by decide)

lemma sum_clF_eq (k : Fin 12 → ℤ) :
    ∑ j, k j • clF j = (∑ j, k j * tbF j) • bF + (∑ j, k j * tcF j) • cF := by
  have h : ∀ j, k j • clF j = (k j * tbF j) • bF + (k j * tcF j) • cF := by
    intro j
    rw [clF_decomp j, zsmul_add, ← smul_smul, ← smul_smul]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_smul]

lemma bF_add_self : bF + bF = 0 := by
  have h : (2 : ℤ) • bF = 0 := D4E8.two_zsmul_clOf (dcolF 2) (two_dvd_colF 2)
  rwa [two_zsmul] at h

lemma cF_add_self : cF + cF = 0 := by
  have h : (2 : ℤ) • cF = 0 := D4E8.two_zsmul_clOf (dcolF 3) (two_dvd_colF 3)
  rwa [two_zsmul] at h

noncomputable def phiF : (ZMod 2 × ZMod 2) →+ D4E8.A :=
  (zmod2Hom bF bF_add_self).comp (AddMonoidHom.fst _ _) +
    (zmod2Hom cF cF_add_self).comp (AddMonoidHom.snd _ _)

lemma phiF_apply (i j : ZMod 2) :
    phiF (i, j) = (if i = 0 then 0 else bF) + (if j = 0 then 0 else cF) := by
  simp [phiF, zmod2Hom]

lemma zsmul_eq_ite_zmod2_gen {G : Type*} [AddCommGroup G] (x : G) (hx : x + x = 0) (k : ℤ) :
    k • x = if (k : ZMod 2) = 0 then 0 else x := by
  have h2 : (2 : ℤ) • x = 0 := by rw [two_zsmul]; exact hx
  have h2q : ∀ q : ℤ, (2 * q) • x = 0 := by
    intro q
    rw [mul_comm, ← smul_smul, h2, smul_zero]
  by_cases hk : (k : ZMod 2) = 0
  · rw [if_pos hk]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk
    rw [hq]; exact h2q q
  · rw [if_neg hk]
    have hk1 : (k : ZMod 2) = 1 := by
      rcases zmod2_eq_zero_or_one (k : ZMod 2) with h | h
      · exact absurd h hk
      · exact h
    have hdvd : (2 : ℤ) ∣ (k - 1) := by
      have h' : ((k - 1 : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [hk1]
        simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mp h'
    obtain ⟨q, hq⟩ := hdvd
    have hk' : k = 2 * q + 1 := by linarith
    have hstep : (2 * q + 1) • x = x := by
      rw [add_zsmul, h2q q, zero_add]
      exact one_zsmul x
    rw [hk']; exact hstep

lemma phiF_surjective : Function.Surjective phiF := by
  intro a
  obtain ⟨k, hk⟩ := D4E8.toAHom_surjective a
  rw [← hk, toAHom_eq_sum_clF, sum_clF_eq]
  refine ⟨(((∑ j, k j * tbF j : ℤ) : ZMod 2), ((∑ j, k j * tcF j : ℤ) : ZMod 2)), ?_⟩
  rw [phiF_apply]
  rw [← zsmul_eq_ite_zmod2_gen bF bF_add_self, ← zsmul_eq_ite_zmod2_gen cF cF_add_self]

lemma half_ne_zero_QZ' : ((1/2 : ℚ) : PaperB.QZ) ≠ 0 := half_ne_zero_QZ

lemma aF_eq : aF = bF + cF := bF_add_cF.symm

lemma discForm_aF : D4E8.discForm aF = ((1/2 : ℚ) : PaperB.QZ) := by
  have h := D4E8.discForm_clOf_single (dcolF 0) (two_dvd_colF 0) 0 (G_mulVec_dcolF 0)
  have h00 : dcolF 0 0 = 2 := by decide
  rw [show aF = D4E8.clOf (dcolF 0) (two_dvd_colF 0) from rfl, h, h00]
  exact coe_QZ_eq_of_sub_int 0 (by norm_num)

lemma discForm_bF : D4E8.discForm bF = ((1/2 : ℚ) : PaperB.QZ) := by
  have h := D4E8.discForm_clOf_single (dcolF 2) (two_dvd_colF 2) 2 (G_mulVec_dcolF 2)
  have h22 : dcolF 2 2 = 2 := by decide
  rw [show bF = D4E8.clOf (dcolF 2) (two_dvd_colF 2) from rfl, h, h22]
  exact coe_QZ_eq_of_sub_int 0 (by norm_num)

lemma discForm_cF : D4E8.discForm cF = ((1/2 : ℚ) : PaperB.QZ) := by
  have h := D4E8.discForm_clOf_single (dcolF 3) (two_dvd_colF 3) 3 (G_mulVec_dcolF 3)
  have h33 : dcolF 3 3 = 2 := by decide
  rw [show cF = D4E8.clOf (dcolF 3) (two_dvd_colF 3) from rfl, h, h33]
  exact coe_QZ_eq_of_sub_int 0 (by norm_num)

lemma bF_ne_zero : bF ≠ 0 := by
  intro h
  have h2 := discForm_bF
  rw [h, D4E8.discForm_zero] at h2
  exact half_ne_zero_QZ h2.symm

lemma cF_ne_zero : cF ≠ 0 := by
  intro h
  have h2 := discForm_cF
  rw [h, D4E8.discForm_zero] at h2
  exact half_ne_zero_QZ h2.symm

lemma aF_ne_zero : aF ≠ 0 := by
  intro h
  have h2 := discForm_aF
  rw [h, D4E8.discForm_zero] at h2
  exact half_ne_zero_QZ h2.symm

lemma bF_ne_cF : bF ≠ cF := by
  intro h
  have h2 : aF = 0 := by rw [aF_eq, h, cF_add_self]
  exact aF_ne_zero h2

lemma phiF_eq_zero_iff (u : ZMod 2 × ZMod 2) : phiF u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    rcases u with ⟨i, j⟩
    rw [phiF_apply] at hu
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
    · rfl
    · exfalso
      have h : cF = 0 := by simpa using hu
      exact cF_ne_zero h
    · exfalso
      have h : bF = 0 := by simpa using hu
      exact bF_ne_zero h
    · exfalso
      have h : bF + cF = 0 := by simpa using hu
      exact aF_ne_zero (by rw [aF_eq]; exact h)
  · rintro rfl
    simp [phiF]

lemma phiF_injective : Function.Injective phiF := by
  intro u v huv
  have h : u - v = 0 := by
    rw [← phiF_eq_zero_iff, map_sub, huv, sub_self]
  exact sub_eq_zero.mp h

noncomputable def eF1 : (ZMod 2 × ZMod 2) ≃+ D4E8.A :=
  AddEquiv.ofBijective phiF ⟨phiF_injective, phiF_surjective⟩

lemma eF1_apply0 : eF1 0 = 0 := by
  change phiF 0 = 0
  simp [phiF]

lemma eF1_apply10 : eF1 (1, 0) = bF := by
  change phiF (1, 0) = bF
  rw [phiF_apply]
  simp

lemma eF1_apply01 : eF1 (0, 1) = cF := by
  change phiF (0, 1) = cF
  rw [phiF_apply]
  simp

lemma eF1_apply11 : eF1 (1, 1) = aF := by
  change phiF (1, 1) = aF
  rw [phiF_apply]
  simp [aF_eq]

/-- `A_{D_4 ⊕ E_8} ≅ F_1` (Theorem `thm:test`(3)). -/
theorem D4E8_discForm_isometric_F1 :
    ∀ u : ZMod 2 × ZMod 2, D4E8.discForm (eF1 u) = qF1 u := by
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [eF1_apply0, D4E8.discForm_zero, qF1_zero]
  · rw [qF1_eq_half u hu]
    rcases u with ⟨i, j⟩
    rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
    · exact absurd rfl hu
    · rw [eF1_apply01]; exact discForm_cF
    · rw [eF1_apply10]; exact discForm_bF
    · rw [eF1_apply11]; exact discForm_aF

end TestSplit
end PaperB


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open Matrix

namespace PaperB
namespace TestSplit

open AutLiftCore AutLiftCore.EvenLattice
open PaperB.TestForms

/-! ## The lattice `(-D_6) ⊕ (-A_2)` -/

lemma gramDN_transpose : gramDNᵀ = gramDN := by decide

lemma gramDN_diag : ∀ i : Fin 8, gramDN i i = -2 := by decide

lemma gramDN_mul_D6N :
    gramDN * D6N = (6 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

lemma gramDN_det_ne_zero : gramDN.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det gramDN_mul_D6N
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  norm_num at h

/-- The test lattice `(-D_6) ⊕ (-A_2)` of Theorem `thm:test`(3). -/
abbrev DN : EvenLattice where
  n := 8
  G := gramDN
  symm := gramDN_transpose
  even_diag := fun i => ⟨-1, by rw [gramDN_diag i]; norm_num⟩
  det_ne_zero := gramDN_det_ne_zero

def dcol6N (j : Fin 8) : Fin 8 → ℤ := fun i => D6N i j

lemma DN_mulVec_dcol6N (j : Fin 8) :
    gramDN *ᵥ dcol6N j = (6 : ℤ) • Pi.single j (1 : ℤ) := by
  funext i
  have h := congr_fun (congr_fun gramDN_mul_D6N i) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, dcol6N, Matrix.smul_apply, Matrix.one_apply,
    Pi.smul_apply, Pi.single_apply] using h

lemma six_dvd_col6N (j : Fin 8) : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ dcol6N j) i := by
  intro i
  rw [DN_mulVec_dcol6N j]
  exact ⟨(Pi.single j (1 : ℤ) : Fin 8 → ℤ) i, by simp [Pi.smul_apply, Pi.single_apply, mul_comm]⟩

noncomputable def cl6N (j : Fin 8) : DN.A := DN.cl6 (dcol6N j) (six_dvd_col6N j)

lemma mkA_dualCol_eq_cl6N (j : Fin 8) : DN.mkA (DN.dualCol j) = cl6N j := by
  have h : DN.dualCol j = DN.dualOfSixth (dcol6N j) (six_dvd_col6N j) := by
    apply Subtype.ext
    apply DN.GQ_mulVec_injective
    have hdc : (DN.dualCol j).1 = DN.dualColVec j := rfl
    rw [hdc]
    show DN.GQ *ᵥ DN.dualColVec j = DN.GQ *ᵥ DN.sixthVec (dcol6N j)
    rw [DN.GQ_mulVec_dualColVec, DN.GQ_mulVec_sixthVec, DN_mulVec_dcol6N j]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply, Pi.single_apply]
    split_ifs <;> norm_num
  rw [h]
  rfl

lemma toAHom_eq_sum_cl6N (k : Fin 8 → ℤ) : DN.toAHom k = ∑ j, k j • cl6N j := by
  show ∑ j, k j • DN.mkA (DN.dualCol j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [mkA_dualCol_eq_cl6N]

noncomputable def uN : DN.A := cl6N 4
noncomputable def vN : DN.A := cl6N 5
noncomputable def wN : DN.A := cl6N 6

lemma cl6N_zero_of_dvd (j : Fin 8) (h : ∀ i, (6 : ℤ) ∣ dcol6N j i) : cl6N j = 0 := by
  rw [cl6N, DN.cl6_eq_zero_iff]
  exact h

lemma cl6N_of_sum45 (j : Fin 8)
    (h : ∀ i, (6 : ℤ) ∣ dcol6N j i - (dcol6N 4 i + dcol6N 5 i)) :
    cl6N j = uN + vN := by
  have hdvd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (dcol6N 4 + dcol6N 5)) i := by
    rw [Matrix.mulVec_add, DN_mulVec_dcol6N 4, DN_mulVec_dcol6N 5]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp
  have h2 : DN.cl6 (dcol6N 4 + dcol6N 5) hdvd = uN + vN := DN.cl6_add _ _ _ _ hdvd
  rw [← h2, cl6N]
  exact (DN.cl6_eq_iff _ _ _ _).mpr h

lemma cl6N_0 : cl6N 0 = uN + vN := cl6N_of_sum45 0 (by decide)
lemma cl6N_2 : cl6N 2 = uN + vN := cl6N_of_sum45 2 (by decide)
lemma cl6N_1 : cl6N 1 = 0 := cl6N_zero_of_dvd 1 (by decide)
lemma cl6N_3 : cl6N 3 = 0 := cl6N_zero_of_dvd 3 (by decide)

lemma two_zsmul_uN : (2 : ℤ) • uN = 0 := by
  have hmd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (2 • dcol6N 4)) i := by
    rw [Matrix.mulVec_smul, DN_mulVec_dcol6N 4]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨2 * (Pi.single 4 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h2 : (2 : ℤ) • uN = DN.cl6 (2 • dcol6N 4) hmd := by
    rw [uN, cl6N, DN.zsmul_cl6 (2 : ℤ) (dcol6N 4) (six_dvd_col6N 4) hmd]
    rfl
  rw [h2, DN.cl6_eq_zero_iff]
  decide

lemma two_zsmul_vN : (2 : ℤ) • vN = 0 := by
  have hmd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (2 • dcol6N 5)) i := by
    rw [Matrix.mulVec_smul, DN_mulVec_dcol6N 5]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨2 * (Pi.single 5 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h2 : (2 : ℤ) • vN = DN.cl6 (2 • dcol6N 5) hmd := by
    rw [vN, cl6N, DN.zsmul_cl6 (2 : ℤ) (dcol6N 5) (six_dvd_col6N 5) hmd]
    rfl
  rw [h2, DN.cl6_eq_zero_iff]
  decide

lemma three_zsmul_wN : (3 : ℤ) • wN = 0 := by
  have hmd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (3 • dcol6N 6)) i := by
    rw [Matrix.mulVec_smul, DN_mulVec_dcol6N 6]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨3 * (Pi.single 6 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h2 : (3 : ℤ) • wN = DN.cl6 (3 • dcol6N 6) hmd := by
    rw [wN, cl6N, DN.zsmul_cl6 (3 : ℤ) (dcol6N 6) (six_dvd_col6N 6) hmd]
    rfl
  rw [h2, DN.cl6_eq_zero_iff]
  decide

lemma uN_add_self : uN + uN = 0 := by
  have h := two_zsmul_uN
  rwa [two_zsmul] at h

lemma vN_add_self : vN + vN = 0 := by
  have h := two_zsmul_vN
  rwa [two_zsmul] at h

lemma cl6N_7 : cl6N 7 = (2 : ℤ) • wN := by
  have hmd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (2 • dcol6N 6)) i := by
    rw [Matrix.mulVec_smul, DN_mulVec_dcol6N 6]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨2 * (Pi.single 6 (1 : ℤ) : Fin 8 → ℤ) i, by ring⟩
  have h1 : (2 : ℤ) • wN = DN.cl6 (2 • dcol6N 6) hmd := by
    rw [wN, cl6N, DN.zsmul_cl6 (2 : ℤ) (dcol6N 6) (six_dvd_col6N 6) hmd]
    rfl
  rw [h1]
  change DN.cl6 (dcol6N 7) (six_dvd_col6N 7) = DN.cl6 (2 • dcol6N 6) hmd
  exact (DN.cl6_eq_iff _ _ _ _).mpr (by decide)

def tbu (j : Fin 8) : ℤ := if j.val ∈ ({0, 2, 4} : Finset ℕ) then 1 else 0
def tbv (j : Fin 8) : ℤ := if j.val ∈ ({0, 2, 5} : Finset ℕ) then 1 else 0
def tbw (j : Fin 8) : ℤ := if j.val = 6 then 1 else if j.val = 7 then 2 else 0

lemma cl6N_decomp (j : Fin 8) : cl6N j = tbu j • uN + tbv j • vN + tbw j • wN := by
  fin_cases j
  · change cl6N 0 = tbu 0 • uN + tbv 0 • vN + tbw 0 • wN
    rw [cl6N_0, show tbu 0 = 1 from by decide, show tbv 0 = 1 from by decide,
      show tbw 0 = 0 from by decide, one_zsmul, one_zsmul, zero_zsmul, add_zero]
  · change cl6N 1 = tbu 1 • uN + tbv 1 • vN + tbw 1 • wN
    rw [cl6N_1, show tbu 1 = 0 from by decide, show tbv 1 = 0 from by decide,
      show tbw 1 = 0 from by decide, zero_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero]
  · change cl6N 2 = tbu 2 • uN + tbv 2 • vN + tbw 2 • wN
    rw [cl6N_2, show tbu 2 = 1 from by decide, show tbv 2 = 1 from by decide,
      show tbw 2 = 0 from by decide, one_zsmul, one_zsmul, zero_zsmul, add_zero]
  · change cl6N 3 = tbu 3 • uN + tbv 3 • vN + tbw 3 • wN
    rw [cl6N_3, show tbu 3 = 0 from by decide, show tbv 3 = 0 from by decide,
      show tbw 3 = 0 from by decide, zero_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero]
  · change cl6N 4 = tbu 4 • uN + tbv 4 • vN + tbw 4 • wN
    rw [show tbu 4 = 1 from by decide, show tbv 4 = 0 from by decide,
      show tbw 4 = 0 from by decide, one_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero]
    rfl
  · change cl6N 5 = tbu 5 • uN + tbv 5 • vN + tbw 5 • wN
    rw [show tbu 5 = 0 from by decide, show tbv 5 = 1 from by decide,
      show tbw 5 = 0 from by decide, zero_zsmul, one_zsmul, zero_zsmul, zero_add, add_zero]
    rfl
  · change cl6N 6 = tbu 6 • uN + tbv 6 • vN + tbw 6 • wN
    rw [show tbu 6 = 0 from by decide, show tbv 6 = 0 from by decide,
      show tbw 6 = 1 from by decide, zero_zsmul, zero_zsmul, one_zsmul, zero_add, zero_add]
    rfl
  · change cl6N 7 = tbu 7 • uN + tbv 7 • vN + tbw 7 • wN
    rw [cl6N_7, show tbu 7 = 0 from by decide, show tbv 7 = 0 from by decide,
      show tbw 7 = 2 from by decide, zero_zsmul, zero_zsmul, zero_add, zero_add]

lemma sum_cl6N_eq (k : Fin 8 → ℤ) :
    ∑ j, k j • cl6N j = (∑ j, k j * tbu j) • uN + (∑ j, k j * tbv j) • vN
      + (∑ j, k j * tbw j) • wN := by
  have h : ∀ j, k j • cl6N j
      = (k j * tbu j) • uN + (k j * tbv j) • vN + (k j * tbw j) • wN := by
    intro j
    rw [cl6N_decomp j, zsmul_add, zsmul_add, ← smul_smul, ← smul_smul, ← smul_smul]
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.sum_smul]

lemma zsmul_eq_zmod3Smul {G : Type*} [AddCommGroup G] (x : G) (hx : (3 : ℤ) • x = 0) (k : ℤ) :
    k • x = zmod3Smul x hx (k : ZMod 3) := by
  rw [zmod3Smul_eq x hx (k : ZMod 3)]
  set v : ℤ := (((k : ZMod 3).val : ℕ) : ℤ) with hv_def
  have hv : ((v : ℤ) : ZMod 3) = (k : ZMod 3) := by
    rw [hv_def]
    push_cast
    exact ZMod.natCast_zmod_val (k : ZMod 3)
  have hdvd : (3 : ℤ) ∣ k - v := by
    have h0 : ((k - v : ℤ) : ZMod 3) = 0 := by
      push_cast
      rw [hv]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k - v) 3).mp h0
  obtain ⟨m, hm⟩ := hdvd
  have hk : k = v + 3 * m := by linarith
  rw [hk, add_zsmul]
  have h3m : (3 * m) • x = 0 := by
    rw [mul_comm 3 m, ← smul_smul, hx, smul_zero]
  rw [h3m, add_zero]

noncomputable def phiN : (ZMod 2 × ZMod 2 × ZMod 3) →+ DN.A :=
  ((zmod2Hom uN uN_add_self).comp (AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 3)) +
    (zmod2Hom vN vN_add_self).comp
      ((AddMonoidHom.fst (ZMod 2) (ZMod 3)).comp
        (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 3)))) +
  (zmod3Smul wN three_zsmul_wN).comp
    ((AddMonoidHom.snd (ZMod 2) (ZMod 3)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 3)))

lemma phiN_apply (i j : ZMod 2) (k : ZMod 3) :
    phiN (i, j, k) = (if i = 0 then 0 else uN) + (if j = 0 then 0 else vN)
      + zmod3Smul wN three_zsmul_wN k := by
  simp [phiN, zmod2Hom]

lemma phiN_components (i j : ZMod 2) (k : ZMod 3) :
    phiN (i, j, k) = (i.val : ℤ) • uN + (j.val : ℤ) • vN + (k.val : ℤ) • wN := by
  rw [phiN_apply, zmod2_ite_smul uN i, zmod2_ite_smul vN j, zmod3Smul_eq wN three_zsmul_wN k]

lemma phiN_surjective : Function.Surjective phiN := by
  intro a
  obtain ⟨k, hk⟩ := DN.toAHom_surjective a
  rw [← hk, toAHom_eq_sum_cl6N, sum_cl6N_eq]
  refine ⟨(((∑ j, k j * tbu j : ℤ) : ZMod 2), ((∑ j, k j * tbv j : ℤ) : ZMod 2),
    ((∑ j, k j * tbw j : ℤ) : ZMod 3)), ?_⟩
  rw [phiN_components]
  rw [zsmul_eq_ite_zmod2_gen uN uN_add_self, zsmul_eq_ite_zmod2_gen vN vN_add_self,
    zsmul_eq_zmod3Smul wN three_zsmul_wN,
    zsmul_eq_ite_zmod2_gen uN uN_add_self, zsmul_eq_ite_zmod2_gen vN vN_add_self,
    zsmul_eq_zmod3Smul wN three_zsmul_wN]
  have hA : ((((∑ j, k j * tbu j : ℤ) : ZMod 2).val : ℤ) : ZMod 2) = ((∑ j, k j * tbu j : ℤ) : ZMod 2) := by
    push_cast; exact ZMod.natCast_zmod_val _
  have hB : ((((∑ j, k j * tbv j : ℤ) : ZMod 2).val : ℤ) : ZMod 2) = ((∑ j, k j * tbv j : ℤ) : ZMod 2) := by
    push_cast; exact ZMod.natCast_zmod_val _
  have hC : ((((∑ j, k j * tbw j : ℤ) : ZMod 3).val : ℤ) : ZMod 3) = ((∑ j, k j * tbw j : ℤ) : ZMod 3) := by
    push_cast; exact ZMod.natCast_zmod_val _
  simp only [hA, hB, hC]

lemma polar_zero_left_N (y : DN.A) : DN.polar 0 y = 0 := by
  rw [← DN.polar_discForm]
  simp [PaperB.polar, DN.discForm_zero]

lemma polar_zero_right_N (x : DN.A) : DN.polar x 0 = 0 := by
  rw [← DN.polar_discForm]
  simp [PaperB.polar, DN.discForm_zero]

lemma polar_nsmul_left_N (x y : DN.A) (n : ℕ) :
    DN.polar (n • x) y = n • DN.polar x y := by
  induction n with
  | zero => simp [polar_zero_left_N]
  | succ m ih => rw [succ_nsmul, DN.polar_add_left, ih, succ_nsmul]

lemma polar_nsmul_right_N (x y : DN.A) (n : ℕ) :
    DN.polar x (n • y) = n • DN.polar x y := by
  induction n with
  | zero => simp [polar_zero_right_N]
  | succ m ih => rw [succ_nsmul, DN.polar_add_right, ih, succ_nsmul]

lemma discForm_nsmul_N (x : DN.A) (n : ℕ) :
    DN.discForm (n • x) = (n * n) • DN.discForm x := by
  induction n with
  | zero => simp [DN.discForm_zero]
  | succ m ih =>
    have hpol : DN.polar x x = 2 • DN.discForm x := by
      rw [← DN.polar_discForm]
      exact (DN.isQuadQZ_discForm).polar_self x
    rw [succ_nsmul, DN.discForm_add, ih, polar_nsmul_left_N, hpol]
    have h1 : (m * m) • DN.discForm x + DN.discForm x
        = (m * m + 1) • DN.discForm x := by
      rw [add_nsmul, one_nsmul]
    rw [h1, ← mul_nsmul, ← add_nsmul]
    congr 1
    ring

lemma discForm_uN : DN.discForm uN = ((1/4 : ℚ) : PaperB.QZ) := by
  have h := DN.discForm_cl6_eq (dcol6N 4) (six_dvd_col6N 4)
  have hsumZ : (∑ i : Fin 8, dcol6N 4 i * (gramDN *ᵥ dcol6N 4) i) = -54 := by decide
  have hsum : (∑ i : Fin 8, (dcol6N 4 i : ℚ) * ((DN.G *ᵥ dcol6N 4) i : ℚ))
      = ((-54 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  rw [show uN = DN.cl6 (dcol6N 4) (six_dvd_col6N 4) from rfl, h, hsum]
  exact coe_QZ_eq_of_sub_int (-1) (by norm_num)

lemma discForm_vN : DN.discForm vN = ((1/4 : ℚ) : PaperB.QZ) := by
  have h := DN.discForm_cl6_eq (dcol6N 5) (six_dvd_col6N 5)
  have hsumZ : (∑ i : Fin 8, dcol6N 5 i * (gramDN *ᵥ dcol6N 5) i) = -54 := by decide
  have hsum : (∑ i : Fin 8, (dcol6N 5 i : ℚ) * ((DN.G *ᵥ dcol6N 5) i : ℚ))
      = ((-54 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  rw [show vN = DN.cl6 (dcol6N 5) (six_dvd_col6N 5) from rfl, h, hsum]
  exact coe_QZ_eq_of_sub_int (-1) (by norm_num)

lemma discForm_wN : DN.discForm wN = ((2/3 : ℚ) : PaperB.QZ) := by
  have h := DN.discForm_cl6_eq (dcol6N 6) (six_dvd_col6N 6)
  have hsumZ : (∑ i : Fin 8, dcol6N 6 i * (gramDN *ᵥ dcol6N 6) i) = -24 := by decide
  have hsum : (∑ i : Fin 8, (dcol6N 6 i : ℚ) * ((DN.G *ᵥ dcol6N 6) i : ℚ))
      = ((-24 : ℤ) : ℚ) := by
    rw [← hsumZ]
    push_cast
    rfl
  rw [show wN = DN.cl6 (dcol6N 6) (six_dvd_col6N 6) from rfl, h, hsum]
  exact coe_QZ_eq_of_sub_int (-1) (by norm_num)

lemma polar_cl6_eq_N (d e : DN.LZ) (hd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ d) i)
    (he : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ e) i) :
    DN.polar (DN.cl6 d hd) (DN.cl6 e he)
      = DN.polarQ (DN.sixthVec d) (DN.sixthVec e) := rfl

lemma polar_uN_vN : DN.polar uN vN = 0 := by
  have h := polar_cl6_eq_N (dcol6N 4) (dcol6N 5) (six_dvd_col6N 4) (six_dvd_col6N 5)
  rw [show uN = DN.cl6 (dcol6N 4) (six_dvd_col6N 4) from rfl,
    show vN = DN.cl6 (dcol6N 5) (six_dvd_col6N 5) from rfl, h]
  rw [EvenLattice.polarQ, DN.bilinQ_apply', DN.GQ_mulVec_sixthVec, DN_mulVec_dcol6N 5]
  have hvec : (1/6 : ℚ) • DN.ofInt ((6 : ℤ) • Pi.single 5 (1 : ℤ) : Fin 8 → ℤ)
      = DN.ofInt (Pi.single 5 (1 : ℤ) : Fin 8 → ℤ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply]
    push_cast
    ring
  rw [hvec, dotProduct]
  have h45 : dcol6N 4 5 = -6 := by decide
  have hsum : (∑ i : Fin 8, DN.sixthVec (dcol6N 4) i
      * DN.ofInt (Pi.single 5 (1 : ℤ) : Fin 8 → ℤ) i) = (-1 : ℚ) := by
    rw [Finset.sum_eq_single 5]
    · simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, h45]
    · intro i _ hi
      simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, Pi.single_apply, hi]
    · intro hmem
      exact absurd (Finset.mem_univ 5) hmem
  rw [hsum]
  simpa using AutLiftCore.EvenLattice.intCast_eq_zero_addCircle (-1)

lemma polar_uN_wN : DN.polar uN wN = 0 := by
  have h := polar_cl6_eq_N (dcol6N 4) (dcol6N 6) (six_dvd_col6N 4) (six_dvd_col6N 6)
  rw [show uN = DN.cl6 (dcol6N 4) (six_dvd_col6N 4) from rfl,
    show wN = DN.cl6 (dcol6N 6) (six_dvd_col6N 6) from rfl, h]
  rw [EvenLattice.polarQ, DN.bilinQ_apply', DN.GQ_mulVec_sixthVec, DN_mulVec_dcol6N 6]
  have hvec : (1/6 : ℚ) • DN.ofInt ((6 : ℤ) • Pi.single 6 (1 : ℤ) : Fin 8 → ℤ)
      = DN.ofInt (Pi.single 6 (1 : ℤ) : Fin 8 → ℤ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply]
    push_cast
    ring
  rw [hvec, dotProduct]
  have h46 : dcol6N 4 6 = 0 := by decide
  have hsum : (∑ i : Fin 8, DN.sixthVec (dcol6N 4) i
      * DN.ofInt (Pi.single 6 (1 : ℤ) : Fin 8 → ℤ) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 6
    · subst hi
      simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, h46]
    · simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, Pi.single_apply, hi]
  rw [hsum]
  simp

lemma polar_vN_wN : DN.polar vN wN = 0 := by
  have h := polar_cl6_eq_N (dcol6N 5) (dcol6N 6) (six_dvd_col6N 5) (six_dvd_col6N 6)
  rw [show vN = DN.cl6 (dcol6N 5) (six_dvd_col6N 5) from rfl,
    show wN = DN.cl6 (dcol6N 6) (six_dvd_col6N 6) from rfl, h]
  rw [EvenLattice.polarQ, DN.bilinQ_apply', DN.GQ_mulVec_sixthVec, DN_mulVec_dcol6N 6]
  have hvec : (1/6 : ℚ) • DN.ofInt ((6 : ℤ) • Pi.single 6 (1 : ℤ) : Fin 8 → ℤ)
      = DN.ofInt (Pi.single 6 (1 : ℤ) : Fin 8 → ℤ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, EvenLattice.ofInt_apply]
    push_cast
    ring
  rw [hvec, dotProduct]
  have h56 : dcol6N 5 6 = 0 := by decide
  have hsum : (∑ i : Fin 8, DN.sixthVec (dcol6N 5) i
      * DN.ofInt (Pi.single 6 (1 : ℤ) : Fin 8 → ℤ) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = 6
    · subst hi
      simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, h56]
    · simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply, Pi.single_apply, hi]
  rw [hsum]
  simp

lemma discForm_phiN (u : ZMod 2 × ZMod 2 × ZMod 3) : DN.discForm (phiN u) = qA u := by
  rcases u with ⟨i, j, k⟩
  rw [phiN_components]
  have h1 : (i.val : ℤ) • uN = i.val • uN := by rw [natCast_zsmul]
  have h2 : (j.val : ℤ) • vN = j.val • vN := by rw [natCast_zsmul]
  have h3 : (k.val : ℤ) • wN = k.val • wN := by rw [natCast_zsmul]
  rw [h1, h2, h3]
  have hp : DN.polar (i.val • uN) (j.val • vN) = 0 := by
    rw [polar_nsmul_left_N, polar_nsmul_right_N, polar_uN_vN, smul_zero, smul_zero]
  have hp2 : DN.polar (i.val • uN) (k.val • wN) = 0 := by
    rw [polar_nsmul_left_N, polar_nsmul_right_N, polar_uN_wN, smul_zero, smul_zero]
  have hp3 : DN.polar (j.val • vN) (k.val • wN) = 0 := by
    rw [polar_nsmul_left_N, polar_nsmul_right_N, polar_vN_wN, smul_zero, smul_zero]
  have hsum1 : DN.polar (i.val • uN + j.val • vN) (k.val • wN) = 0 := by
    rw [DN.polar_add_left, hp2, hp3, add_zero]
  have hadd1 : DN.discForm (i.val • uN + j.val • vN)
      = DN.discForm (i.val • uN) + DN.discForm (j.val • vN) := by
    rw [DN.discForm_add, hp, add_zero]
  have hadd2 : DN.discForm (i.val • uN + j.val • vN + k.val • wN)
      = DN.discForm (i.val • uN + j.val • vN) + DN.discForm (k.val • wN) := by
    rw [DN.discForm_add, hsum1, add_zero]
  rw [hadd2, hadd1, discForm_nsmul_N, discForm_nsmul_N, discForm_nsmul_N, discForm_uN,
    discForm_vN, discForm_wN]
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul]
  rw [← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  simp only [nsmul_eq_mul, qAQ]
  push_cast
  ring

lemma phiN_injective : Function.Injective phiN := by
  intro u v huv
  have h : phiN (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hq : qA (u - v) = 0 := by
    rw [← discForm_phiN, h, DN.discForm_zero]
  exact sub_eq_zero.mp ((qA_eq_zero_iff (u - v)).mp hq)

noncomputable def eN : (ZMod 2 × ZMod 2 × ZMod 3) ≃+ DN.A :=
  AddEquiv.ofBijective phiN ⟨phiN_injective, phiN_surjective⟩

/-- `A_{(-D_6) ⊕ (-A_2)} ≅ A` (Theorem `thm:test`(3)). -/
theorem DN_discForm_isometric_A :
    ∀ u : ZMod 2 × ZMod 2 × ZMod 3, DN.discForm (eN u) = qA u := by
  intro u
  exact discForm_phiN u

end TestSplit
end PaperB


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open Matrix

namespace PaperB
namespace TestSplit

open AutLiftCore AutLiftCore.EvenLattice
open PaperB.TestForms

/-! ## Conjugation of `QAut` by an isometry (copied from `PaperB_AppApps`) -/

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

/-! ## A rational-difference criterion for `QZ` -/

lemma coe_QZ_eq_iff_sub_int {a b : ℚ}
    (h : ((a : ℚ) : PaperB.QZ) = ((b : ℚ) : PaperB.QZ)) :
    ∃ m : ℤ, a - b = (m : ℚ) := by
  have h' : ((a - b : ℚ) : PaperB.QZ) = 0 := by
    have h1 : ((a - b : ℚ) : PaperB.QZ)
        = ((a : ℚ) : PaperB.QZ) - ((b : ℚ) : PaperB.QZ) := by
      rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, sub_eq_add_neg]
    rw [h1, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h'
  obtain ⟨m, hm⟩ := h'
  simp at hm
  exact ⟨m, by linarith⟩

/-! ## The order-`12` form `A` and its automorphism group `V_4` -/

/-- The group `P = (ℤ/2)² × ℤ/3` of the form `A`. -/
abbrev PA := ZMod 2 × ZMod 2 × ZMod 3

def e1A : PA := (1, 0, 0)
def e2A : PA := (0, 1, 0)
def e3A : PA := (0, 0, 1)

/-- The coordinate swap `(x,y,z) ↦ (y,x,z)`. -/
def alphaA : AddAut PA where
  toFun u := (u.2.1, u.1, u.2.2)
  invFun u := (u.2.1, u.1, u.2.2)
  left_inv u := by rcases u with ⟨x, y, z⟩; rfl
  right_inv u := by rcases u with ⟨x, y, z⟩; rfl
  map_add' u v := by
    rcases u with ⟨x, y, z⟩; rcases v with ⟨x', y', z'⟩
    simp [Prod.mk_add_mk]

/-- The negation `(x,y,z) ↦ (x,y,-z)` on the `ℤ/3` factor. -/
def betaA : AddAut PA where
  toFun u := (u.1, u.2.1, -u.2.2)
  invFun u := (u.1, u.2.1, -u.2.2)
  left_inv u := by rcases u with ⟨x, y, z⟩; simp
  right_inv u := by rcases u with ⟨x, y, z⟩; simp
  map_add' u v := by
    rcases u with ⟨x, y, z⟩; rcases v with ⟨x', y', z'⟩
    simp [Prod.mk_add_mk, neg_add, add_comm]

lemma alphaA_mem : alphaA ∈ PaperB.QAut qA := by
  intro u
  rcases u with ⟨x, y, z⟩
  change qA (y, x, z) = qA (x, y, z)
  simp only [qA, qAQ]
  congr 1
  ring

lemma betaA_mem : betaA ∈ PaperB.QAut qA := by
  intro u
  rcases u with ⟨x, y, z⟩
  change qA (x, y, -z) = qA (x, y, z)
  rcases zmod3_cases z with rfl | rfl | rfl
  · simp [qA, qAQ]
  · have hz : (-(1 : ZMod 3)) = 2 := by decide
    rw [hz]
    simp only [qA, qAQ, zmod3_val_two, zmod3_val_one]
    exact coe_QZ_eq_of_sub_int 2 (by ring)
  · have hz : (-(2 : ZMod 3)) = 1 := by decide
    rw [hz]
    simp only [qA, qAQ, zmod3_val_two, zmod3_val_one]
    exact coe_QZ_eq_of_sub_int (-2) (by ring)

noncomputable def alphaQ : PaperB.QAut qA := ⟨alphaA, alphaA_mem⟩
noncomputable def betaQ : PaperB.QAut qA := ⟨betaA, betaA_mem⟩

lemma alphaQ_add_self : alphaQ + alphaQ = 0 := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro u
  rcases u with ⟨x, y, z⟩
  show alphaA (alphaA (x, y, z)) = (x, y, z)
  rfl

lemma betaQ_add_self : betaQ + betaQ = 0 := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro u
  rcases u with ⟨x, y, z⟩
  show betaA (betaA (x, y, z)) = (x, y, z)
  simp [betaA]

@[simp] lemma alphaA_e1 : alphaA e1A = e2A := rfl
@[simp] lemma alphaA_e2 : alphaA e2A = e1A := rfl
@[simp] lemma alphaA_e3 : alphaA e3A = e3A := rfl
@[simp] lemma betaA_e1 : betaA e1A = e1A := rfl
@[simp] lemma betaA_e2 : betaA e2A = e2A := rfl
@[simp] lemma betaA_e3 : betaA e3A = (0, 0, 2) := by decide

lemma qA_e1A : qA e1A = ((1/4 : ℚ) : PaperB.QZ) := by
  have h : qAQ 1 0 0 = 1/4 := by
    simp only [qAQ, zmod2_val_one, zmod2_val_zero, zmod3_val_zero]
    norm_num
  change ((qAQ 1 0 0 : ℚ) : PaperB.QZ) = ((1/4 : ℚ) : PaperB.QZ)
  rw [h]

lemma qA_e2A : qA e2A = ((1/4 : ℚ) : PaperB.QZ) := by
  have h : qAQ 0 1 0 = 1/4 := by
    simp only [qAQ, zmod2_val_one, zmod2_val_zero, zmod3_val_zero]
    norm_num
  change ((qAQ 0 1 0 : ℚ) : PaperB.QZ) = ((1/4 : ℚ) : PaperB.QZ)
  rw [h]

lemma qA_e3A : qA e3A = ((2/3 : ℚ) : PaperB.QZ) := by
  have h : qAQ 0 0 1 = 2/3 := by
    simp only [qAQ, zmod2_val_one, zmod2_val_zero, zmod3_val_one, zmod3_val_zero]
    norm_num
  change ((qAQ 0 0 1 : ℚ) : PaperB.QZ) = ((2/3 : ℚ) : PaperB.QZ)
  rw [h]

lemma alphaQ_ne_zero : alphaQ ≠ 0 := by
  intro h
  have h' := congrArg (fun g : PaperB.QAut qA => g.1 e1A) h
  have h2 : alphaA e1A = e1A := by simpa [alphaQ] using h'
  rw [alphaA_e1] at h2
  exact absurd h2 (by decide)

lemma betaQ_ne_zero : betaQ ≠ 0 := by
  intro h
  have h' := congrArg (fun g : PaperB.QAut qA => g.1 e3A) h
  have h2 : betaA e3A = e3A := by simpa [betaQ] using h'
  rw [betaA_e3] at h2
  exact absurd h2 (by decide)

lemma alphaQ_betaQ_ne_zero : alphaQ + betaQ ≠ 0 := by
  intro h
  have h' := congrArg (fun g : PaperB.QAut qA => g.1 e3A) h
  have h2 : (alphaA + betaA) e3A = e3A := by simpa [alphaQ, betaQ] using h'
  have h3 : (alphaA + betaA) e3A = (0, 0, 2) := by
    show alphaA (betaA e3A) = (0, 0, 2)
    rw [betaA_e3]
    rfl
  rw [h3] at h2
  exact absurd h2 (by decide)

lemma alphaQ_comm : alphaQ + betaQ = betaQ + alphaQ := by
  apply Subtype.ext
  apply AddEquiv.ext
  intro u
  rcases u with ⟨x, y, z⟩
  show alphaA (betaA (x, y, z)) = betaA (alphaA (x, y, z))
  rfl

lemma alphaA_betaA_e1 : (alphaA + betaA) e1A = e2A := by
  show alphaA (betaA e1A) = e2A
  rw [betaA_e1]
  rfl

lemma alphaA_betaA_e2 : (alphaA + betaA) e2A = e1A := by
  show alphaA (betaA e2A) = e1A
  rw [betaA_e2]
  rfl

lemma alphaA_betaA_e3 : (alphaA + betaA) e3A = (0, 0, 2) := by
  show alphaA (betaA e3A) = (0, 0, 2)
  rw [betaA_e3]
  rfl

noncomputable def phiA : (ZMod 2 × ZMod 2) →+ PaperB.QAut qA :=
  zmod2x2Hom alphaQ betaQ alphaQ_add_self betaQ_add_self alphaQ_comm

lemma phiA_00 : phiA (0, 0) = 0 := by
  show (if ((0, 0) : ZMod 2 × ZMod 2) = 0 then (0 : PaperB.QAut qA)
    else if (0, 0) = (1, 0) then alphaQ
    else if (0, 0) = (0, 1) then betaQ else alphaQ + betaQ) = 0
  rw [if_pos (by decide : ((0, 0) : ZMod 2 × ZMod 2) = 0)]

lemma phiA_10 : phiA (1, 0) = alphaQ := by
  show (if ((1, 0) : ZMod 2 × ZMod 2) = 0 then (0 : PaperB.QAut qA)
    else if (1, 0) = (1, 0) then alphaQ
    else if (1, 0) = (0, 1) then betaQ else alphaQ + betaQ) = alphaQ
  rw [if_neg (by decide), if_pos rfl]

lemma phiA_01 : phiA (0, 1) = betaQ := by
  show (if ((0, 1) : ZMod 2 × ZMod 2) = 0 then (0 : PaperB.QAut qA)
    else if (0, 1) = (1, 0) then alphaQ
    else if (0, 1) = (0, 1) then betaQ else alphaQ + betaQ) = betaQ
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

lemma phiA_11 : phiA (1, 1) = alphaQ + betaQ := by
  show (if ((1, 1) : ZMod 2 × ZMod 2) = 0 then (0 : PaperB.QAut qA)
    else if (1, 1) = (1, 0) then alphaQ
    else if (1, 1) = (0, 1) then betaQ else alphaQ + betaQ) = alphaQ + betaQ
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]

lemma phiA_eq_zero_iff (u : ZMod 2 × ZMod 2) : phiA u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    rcases zmod2x2_ext u with rfl | rfl | rfl | rfl
    · rfl
    · rw [phiA_10] at hu
      exact absurd hu alphaQ_ne_zero
    · rw [phiA_01] at hu
      exact absurd hu betaQ_ne_zero
    · rw [phiA_11] at hu
      exact absurd hu alphaQ_betaQ_ne_zero
  · rintro rfl
    exact phiA_00

lemma phiA_injective : Function.Injective phiA := by
  intro u v huv
  have h : u - v = 0 := by
    rw [← phiA_eq_zero_iff, map_sub, huv, sub_self]
  exact sub_eq_zero.mp h

/-! ### Classification of the elements of `QAut qA` -/

lemma two_torsion_third (a : PA) (h : (2 : ℤ) • a = 0) : a.2.2 = 0 :=
  (by decide : ∀ a : PA, (2 : ℤ) • a = 0 → a.2.2 = 0) a h

lemma three_torsion_parts (a : PA) (h : (3 : ℤ) • a = 0) : a.1 = 0 ∧ a.2.1 = 0 :=
  (by decide : ∀ a : PA, (3 : ℤ) • a = 0 → a.1 = 0 ∧ a.2.1 = 0) a h

lemma classify_q14 (a : PA) (h2 : (2 : ℤ) • a = 0)
    (hq : qA a = ((1/4 : ℚ) : PaperB.QZ)) :
    a = e1A ∨ a = e2A := by
  have hz := two_torsion_third a h2
  rcases a with ⟨x, y, z⟩
  simp only at hz
  subst hz
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rcases zmod2_eq_zero_or_one y with rfl | rfl
  · exfalso
    rw [qA, qAQ] at hq
    obtain ⟨m, hm⟩ := coe_QZ_eq_iff_sub_int hq
    have h4 : (4 : ℚ) * (m : ℚ) = -1 := by
      rw [← hm]
      simp only [qAQ, zmod2_val_zero, zmod3_val_zero]
      norm_num
    have h4Z : (4 : ℤ) * m = -1 := by exact_mod_cast h4
    omega
  · right; rfl
  · left; rfl
  · exfalso
    rw [qA, qAQ] at hq
    obtain ⟨m, hm⟩ := coe_QZ_eq_iff_sub_int hq
    have h4 : (4 : ℚ) * (m : ℚ) = 1 := by
      rw [← hm]
      simp only [qAQ, zmod2_val_one, zmod3_val_zero]
      norm_num
    have h4Z : (4 : ℤ) * m = 1 := by exact_mod_cast h4
    omega

lemma classify_q23 (a : PA) (h3 : (3 : ℤ) • a = 0)
    (hq : qA a = ((2/3 : ℚ) : PaperB.QZ)) :
    a = e3A ∨ a = (0, 0, 2) := by
  obtain ⟨hx, hy⟩ := three_torsion_parts a h3
  rcases a with ⟨x, y, z⟩
  simp only at hx hy
  subst hx
  subst hy
  rcases zmod3_cases z with rfl | rfl | rfl
  · exfalso
    rw [qA, qAQ] at hq
    obtain ⟨m, hm⟩ := coe_QZ_eq_iff_sub_int hq
    have h3 : (3 : ℚ) * (m : ℚ) = -2 := by
      rw [← hm]
      simp only [qAQ, zmod3_val_zero]
      norm_num
    have h3Z : (3 : ℤ) * m = -2 := by exact_mod_cast h3
    omega
  · left; rfl
  · right; rfl

/-- An additive automorphism of `P` is determined by its values on `e1A, e2A, e3A`. -/
lemma aut_eq_of_agree (f h : AddAut PA) (h1 : f e1A = h e1A) (h2 : f e2A = h e2A)
    (h3 : f e3A = h e3A) : f = h := by
  apply AddEquiv.ext
  intro x
  have hx : x = (x.1.val : ℤ) • e1A + (x.2.1.val : ℤ) • e2A
      + (x.2.2.val : ℤ) • e3A := by
    rcases x with ⟨a, b, c⟩
    apply Prod.ext
    · simp [e1A, e2A, e3A, ZMod.natCast_zmod_val]
    · apply Prod.ext
      · simp [e1A, e2A, e3A, ZMod.natCast_zmod_val]
      · simp [e1A, e2A, e3A, ZMod.natCast_zmod_val]
  rw [hx, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
    map_add, map_add, map_zsmul, map_zsmul, map_zsmul, h1, h2, h3]

lemma phiA_surjective : Function.Surjective phiA := by
  intro g
  have hge1 : g.1 e1A = e1A ∨ g.1 e1A = e2A := by
    apply classify_q14
    · have h2e : (2 : ℤ) • e1A = 0 := by decide
      rw [← map_zsmul, h2e, map_zero]
    · rw [g.2 e1A, qA_e1A]
  have hge2 : g.1 e2A = e1A ∨ g.1 e2A = e2A := by
    apply classify_q14
    · have h2e : (2 : ℤ) • e2A = 0 := by decide
      rw [← map_zsmul, h2e, map_zero]
    · rw [g.2 e2A, qA_e2A]
  have hge3 : g.1 e3A = e3A ∨ g.1 e3A = (0, 0, 2) := by
    apply classify_q23
    · have h3e : (3 : ℤ) • e3A = 0 := by decide
      rw [← map_zsmul, h3e, map_zero]
    · rw [g.2 e3A, qA_e3A]
  have hne12 : g.1 e1A ≠ g.1 e2A := by
    intro h
    have h' : e1A = e2A := g.1.injective h
    exact absurd h' (by decide)
  have hcase : (g.1 e1A = e1A ∧ g.1 e2A = e2A) ∨ (g.1 e1A = e2A ∧ g.1 e2A = e1A) := by
    rcases hge1 with h1 | h1
    · rcases hge2 with h2 | h2
      · exfalso; exact hne12 (by rw [h1, h2])
      · exact Or.inl ⟨h1, h2⟩
    · rcases hge2 with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exfalso; exact hne12 (by rw [h1, h2])
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hge3 with h3 | h3
  · have hg : g.1 = 0 := aut_eq_of_agree g.1 0 (by rw [h1]; rfl) (by rw [h2]; rfl)
      (by rw [h3]; rfl)
    refine ⟨(0, 0), ?_⟩
    apply Subtype.ext
    rw [phiA_00]
    exact hg.symm
  · have hg : g.1 = betaA := aut_eq_of_agree g.1 betaA (by rw [h1]; rfl) (by rw [h2]; rfl)
      (by rw [h3]; exact (betaA_e3).symm)
    refine ⟨(0, 1), ?_⟩
    apply Subtype.ext
    rw [phiA_01]
    exact hg.symm
  · have hg : g.1 = alphaA := aut_eq_of_agree g.1 alphaA (by rw [h1]; rfl) (by rw [h2]; rfl)
      (by rw [h3]; rfl)
    refine ⟨(1, 0), ?_⟩
    apply Subtype.ext
    rw [phiA_10]
    exact hg.symm
  · have hg : g.1 = alphaA + betaA :=
      aut_eq_of_agree g.1 (alphaA + betaA) (by rw [h1]; exact alphaA_betaA_e1.symm)
        (by rw [h2]; exact alphaA_betaA_e2.symm)
        (by rw [h3]; exact alphaA_betaA_e3.symm)
    refine ⟨(1, 1), ?_⟩
    apply Subtype.ext
    rw [phiA_11]
    exact hg.symm

noncomputable def qA_autEquiv : PaperB.QAut qA ≃+ (ZMod 2 × ZMod 2) :=
  (AddEquiv.ofBijective phiA ⟨phiA_injective, phiA_surjective⟩).symm

noncomputable instance instFintypeQAutqA : Fintype (PaperB.QAut qA) :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) qA_autEquiv.symm.toEquiv

lemma card_QAut_qA : Fintype.card (PaperB.QAut qA) = 4 := by
  rw [Fintype.card_congr qA_autEquiv.toEquiv]
  decide

/-! ## The test form `F_1` and its automorphism group `S_3` -/

lemma mem_QAut_qF1 (e : AddAut (ZMod 2 × ZMod 2)) : e ∈ PaperB.QAut qF1 := by
  intro u
  by_cases hu : u = 0
  · subst hu
    simp [qF1_zero]
  · have he : e u ≠ 0 := by
      intro h
      exact hu (e.injective (by rw [h, map_zero]))
    rw [qF1_eq_half (e u) he, qF1_eq_half u hu]

noncomputable def qF1_autEquiv :
    PaperB.QAut qF1 ≃+ AddAut (ZMod 2 × ZMod 2) where
  toFun g := g.1
  invFun e := ⟨e, mem_QAut_qF1 e⟩
  left_inv g := by apply Subtype.ext; rfl
  right_inv e := rfl
  map_add' g h := rfl

noncomputable instance instFintypeQAutqF1 : Fintype (PaperB.QAut qF1) :=
  Fintype.ofEquiv (AddAut (ZMod 2 × ZMod 2)) qF1_autEquiv.symm.toEquiv

lemma card_QAut_qF1 : Fintype.card (PaperB.QAut qF1) = 6 := by
  rw [Fintype.card_congr qF1_autEquiv.toEquiv]
  decide

/-! ## Splitting of `(-D_6) ⊕ (-A_2)` -/

lemma wN_ne_zero : wN ≠ 0 := by
  have h001 : eN (0, 0, 1) = wN := by
    change phiN (0, 0, 1) = wN
    rw [phiN_apply]
    simp [zmod3Smul_one]
  intro h
  have h0 : eN (0, 0, 1) = 0 := by rw [h001, h]
  have h1 : ((0, 0, 1) : PA) = 0 := eN.injective (by rw [h0, map_zero])
  exact absurd h1 (by decide)

lemma DN_not_expTwo : ¬ PaperB.IsExpTwo DN.A := by
  intro h
  have h2 : (2 : ℤ) • wN = 0 := by
    rw [two_zsmul, ← two_nsmul]
    exact h wN
  have h3 : (3 : ℤ) • wN = wN := by
    rw [show (3 : ℤ) = 2 + 1 from by norm_num, add_zsmul, h2, zero_add, one_zsmul]
  rw [three_zsmul_wN] at h3
  exact wN_ne_zero h3.symm

/-- The matrix `diag(P_{D_6}, I_2)` swapping the two fork nodes `4,5` of `D_6`. -/
def M1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

lemma M1_gram : M1ᵀ * gramDN * M1 = gramDN := by decide

noncomputable def g1 : DN.OL := (DN.exists_OL_of_matrix M1 M1_gram).choose

lemma g1_matrix : DN.autMatrix g1.1 = M1 := (DN.exists_OL_of_matrix M1 M1_gram).choose_spec

lemma g1_add_self : g1 + g1 = 0 := by
  apply Subtype.ext
  apply DN.autMatrix_injective
  change DN.autMatrix (g1.1 + g1.1) = DN.autMatrix (0 : AddAut DN.LZ)
  rw [DN.autMatrix_add, g1_matrix, DN.autMatrix_zero]
  decide

lemma autQ_sixthVec (g : DN.OL) (M : Matrix (Fin 8) (Fin 8) ℤ)
    (hM : DN.autMatrix g.1 = M) (d : Fin 8 → ℤ) :
    DN.autQ g.1 (DN.sixthVec d) = DN.sixthVec (M *ᵥ d) := by
  rw [DN.autQ_apply]
  have hMq : DN.autMatrixQ g.1 = M.map (Int.castRingHom ℚ) := by
    unfold EvenLattice.autMatrixQ
    rw [hM]
  rw [hMq]
  have h1 : DN.sixthVec d = (1/6 : ℚ) • DN.ofInt d := by
    funext i
    simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply]
    ring
  rw [h1, Matrix.mulVec_smul]
  have h2 : (M.map (Int.castRingHom ℚ)) *ᵥ DN.ofInt d = DN.ofInt (M *ᵥ d) := by
    funext i
    have hh := RingHom.map_mulVec (Int.castRingHom ℚ) M d i
    have hcomp : DN.ofInt d = Int.castRingHom ℚ ∘ d := rfl
    rw [hcomp]
    simpa [EvenLattice.ofInt, Matrix.map_apply] using hh.symm
  rw [h2]
  funext i
  simp [EvenLattice.sixthVec, EvenLattice.ofInt_apply]
  ring

lemma pi_cl6N_eq_cl6 (g : DN.OL) (M : Matrix (Fin 8) (Fin 8) ℤ)
    (hM : DN.autMatrix g.1 = M) (d : Fin 8 → ℤ) (hd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ d) i)
    (hdM : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (M *ᵥ d)) i) :
    (DN.pi g : AddAut DN.A) (DN.cl6 d hd) = DN.cl6 (M *ᵥ d) hdM := by
  change DN.discAut g (DN.mkA (DN.dualOfSixth d hd)) = DN.mkA (DN.dualOfSixth (M *ᵥ d) hdM)
  rw [DN.discAut_mkA]
  congr 1
  apply Subtype.ext
  show DN.autQ g.1 (DN.sixthVec d) = DN.sixthVec (M *ᵥ d)
  exact autQ_sixthVec g M hM d

lemma gr_comm_M1 : gramDN * M1 = M1 * gramDN := by decide

lemma cl6N_M1_d4_dvd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (M1 *ᵥ dcol6N 4)) i := by
  intro i
  have h : DN.G *ᵥ (M1 *ᵥ dcol6N 4)
      = (6 : ℤ) • (M1 *ᵥ Pi.single 4 (1 : ℤ)) := by
    rw [Matrix.mulVec_mulVec, gr_comm_M1, ← Matrix.mulVec_mulVec, DN_mulVec_dcol6N 4,
      Matrix.mulVec_smul]
  rw [h]
  exact ⟨(M1 *ᵥ Pi.single 4 (1 : ℤ)) i, by simp [Pi.smul_apply, mul_comm]⟩

lemma pi_g1_ne_zero : DN.pi g1 ≠ 0 := by
  intro h0
  have h := pi_cl6N_eq_cl6 g1 M1 g1_matrix (dcol6N 4) (six_dvd_col6N 4) cl6N_M1_d4_dvd
  have h1 : (DN.pi g1 : AddAut DN.A) uN = uN := by rw [h0]; rfl
  rw [show uN = DN.cl6 (dcol6N 4) (six_dvd_col6N 4) from rfl, h] at h1
  have hd := (DN.cl6_eq_iff (M1 *ᵥ dcol6N 4) (dcol6N 4) cl6N_M1_d4_dvd (six_dvd_col6N 4)).mp h1
  have h4 := hd 4
  have hval : (M1 *ᵥ dcol6N 4) 4 - dcol6N 4 4 = 3 := by decide
  rw [hval] at h4
  norm_num at h4

lemma pi_g1_wN : (DN.pi g1 : AddAut DN.A) wN = wN := by
  have hdvd : ∀ i, (6 : ℤ) ∣ (DN.G *ᵥ (M1 *ᵥ dcol6N 6)) i := by
    intro i
    have hEq : M1 *ᵥ dcol6N 6 = dcol6N 6 := by decide
    rw [hEq]
    exact six_dvd_col6N 6 i
  have h := pi_cl6N_eq_cl6 g1 M1 g1_matrix (dcol6N 6) (six_dvd_col6N 6) hdvd
  rw [show wN = DN.cl6 (dcol6N 6) (six_dvd_col6N 6) from rfl, h]
  exact (DN.cl6_eq_iff (M1 *ᵥ dcol6N 6) (dcol6N 6) hdvd (six_dvd_col6N 6)).mpr (by decide)

lemma pi_negI_wN : (DN.pi DN.negI : AddAut DN.A) wN = -wN := by
  rw [DN.pi_negI]
  rfl

lemma wN_ne_neg : wN ≠ -wN := by
  intro h
  have h2 : (2 : ℤ) • wN = 0 := by
    have hsum : wN + wN = 0 := by
      have hh := congrArg (fun x => x + wN) h
      rw [hh, neg_add_cancel]
    rwa [two_zsmul]
  have h3 : (3 : ℤ) • wN = wN := by
    rw [show (3 : ℤ) = 2 + 1 from by norm_num, add_zsmul, h2, zero_add, one_zsmul]
  rw [three_zsmul_wN] at h3
  exact wN_ne_zero h3.symm

lemma pi_g1_ne_negI : DN.pi g1 ≠ DN.pi DN.negI := by
  intro h
  have hw : wN = -wN := by
    have h1 := congrArg (fun g : PaperB.QAut DN.discForm => (g.1 : AddAut DN.A) wN) h
    simpa [pi_g1_wN, pi_negI_wN] using h1
  exact wN_ne_neg hw

noncomputable def hQN : PaperB.QAut DN.discForm ≃+ (ZMod 2 × ZMod 2) :=
  (qautEquiv qA DN.discForm eN DN_discForm_isometric_A).symm.trans qA_autEquiv

lemma DN_splits : DN.Splits := by
  have hzπ : DN.pi DN.negI ≠ 0 := (DN.pi_negI_ne_zero_iff).mpr DN_not_expTwo
  have hiff := PaperB.v4_split_iff DN.pi hQN DN.negI DN.negI_add_negI DN.negI_add_comm hzπ
  exact hiff.mpr ⟨g1, g1_add_self, pi_g1_ne_zero, pi_g1_ne_negI⟩



/-! ## Splitting of `D_4 ⊕ E_8` (the `S_3` section) -/

abbrev P2 := ZMod 2 × ZMod 2

lemma zmod2_add_self (y : ZMod 2) : y + y = 0 := by
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

def f1Fun (u : P2) : P2 := (u.2, u.1)

def f1Aut : AddAut P2 where
  toFun := f1Fun
  invFun := f1Fun
  left_inv u := by rcases u with ⟨x, y⟩; rfl
  right_inv u := by rcases u with ⟨x, y⟩; rfl
  map_add' u v := by
    rcases u with ⟨x, y⟩; rcases v with ⟨x', y'⟩
    rfl

def f2Fun (u : P2) : P2 := (u.1 + u.2, u.2)

def f2Aut : AddAut P2 where
  toFun := f2Fun
  invFun := f2Fun
  left_inv u := by
    rcases u with ⟨x, y⟩
    show ((x + y) + y, y) = (x, y)
    exact Prod.ext (by rw [add_assoc, zmod2_add_self y, add_zero]) rfl
  right_inv u := by
    rcases u with ⟨x, y⟩
    show ((x + y) + y, y) = (x, y)
    exact Prod.ext (by rw [add_assoc, zmod2_add_self y, add_zero]) rfl
  map_add' u v := by
    rcases u with ⟨x, y⟩; rcases v with ⟨x', y'⟩
    exact Prod.ext (by simp only [f2Fun, Prod.mk_add_mk]; abel) rfl

def f3Fun (u : P2) : P2 := (u.1, u.1 + u.2)

def f3Aut : AddAut P2 where
  toFun := f3Fun
  invFun := f3Fun
  left_inv u := by
    rcases u with ⟨x, y⟩
    show (x, x + (x + y)) = (x, y)
    exact Prod.ext rfl (by rw [← add_assoc, zmod2_add_self x, zero_add])
  right_inv u := by
    rcases u with ⟨x, y⟩
    show (x, x + (x + y)) = (x, y)
    exact Prod.ext rfl (by rw [← add_assoc, zmod2_add_self x, zero_add])
  map_add' u v := by
    rcases u with ⟨x, y⟩; rcases v with ⟨x', y'⟩
    exact Prod.ext rfl (by simp only [f3Fun, Prod.mk_add_mk]; abel)

def f4Fun (u : P2) : P2 := (u.2, u.1 + u.2)

def f4Inv (u : P2) : P2 := (u.1 + u.2, u.1)

def f4Aut : AddAut P2 where
  toFun := f4Fun
  invFun := f4Inv
  left_inv u := by
    rcases u with ⟨x, y⟩
    show (y + (x + y), y) = (x, y)
    exact Prod.ext (by
      rw [← add_assoc, add_comm y x, add_assoc, zmod2_add_self y, add_zero]) rfl
  right_inv u := by
    rcases u with ⟨x, y⟩
    show (x, (x + y) + x) = (x, y)
    exact Prod.ext rfl (by
      rw [add_comm (x + y) x, ← add_assoc, zmod2_add_self x, zero_add])
  map_add' u v := by
    rcases u with ⟨x, y⟩; rcases v with ⟨x', y'⟩
    exact Prod.ext rfl (by simp only [f4Fun, Prod.mk_add_mk]; abel)

def f5Fun (u : P2) : P2 := (u.1 + u.2, u.1)

def f5Inv (u : P2) : P2 := (u.2, u.1 + u.2)

def f5Aut : AddAut P2 where
  toFun := f5Fun
  invFun := f5Inv
  left_inv u := by
    rcases u with ⟨x, y⟩
    show (x, (x + y) + x) = (x, y)
    exact Prod.ext rfl (by
      rw [add_comm (x + y) x, ← add_assoc, zmod2_add_self x, zero_add])
  right_inv u := by
    rcases u with ⟨x, y⟩
    show (y + (x + y), y) = (x, y)
    exact Prod.ext (by
      rw [← add_assoc, add_comm y x, add_assoc, zmod2_add_self y, add_zero]) rfl
  map_add' u v := by
    rcases u with ⟨x, y⟩; rcases v with ⟨x', y'⟩
    exact Prod.ext (by simp only [f5Fun, Prod.mk_add_mk]; abel) rfl

def flist : Fin 6 → AddAut P2 :=
  ![0, f1Aut, f2Aut, f3Aut, f4Aut, f5Aut]

lemma flist_injective : Function.Injective flist := by decide

lemma card_AddAut_P2 : Fintype.card (AddAut P2) = 6 := by decide

lemma flist_surjective : Function.Surjective flist := by
  have hbij : Function.Bijective flist :=
    (Fintype.bijective_iff_injective_and_card flist).mpr
      ⟨flist_injective, by rw [Fintype.card_fin, card_AddAut_P2]⟩
  exact hbij.surjective

/-! ### The six diagram automorphism matrices of `D_4 ⊕ E_8` -/

def H0 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H1 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H3 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H4 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def H5 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

lemma H0_gram : H0ᵀ * gramD4E8 * H0 = gramD4E8 := by decide
lemma H1_gram : H1ᵀ * gramD4E8 * H1 = gramD4E8 := by decide
lemma H2_gram : H2ᵀ * gramD4E8 * H2 = gramD4E8 := by decide
lemma H3_gram : H3ᵀ * gramD4E8 * H3 = gramD4E8 := by decide
lemma H4_gram : H4ᵀ * gramD4E8 * H4 = gramD4E8 := by decide
lemma H5_gram : H5ᵀ * gramD4E8 * H5 = gramD4E8 := by decide

noncomputable def secMat (f : AddAut P2) : Matrix (Fin 12) (Fin 12) ℤ :=
  if f = 0 then H0
  else if f = f1Aut then H1
  else if f = f2Aut then H2
  else if f = f3Aut then H3
  else if f = f4Aut then H4
  else H5

lemma secMat_gram (f : AddAut P2) :
    (secMat f)ᵀ * gramD4E8 * secMat f = gramD4E8 := by
  obtain ⟨i, rfl⟩ := flist_surjective f
  fin_cases i <;> decide

lemma secMat_zero : secMat 0 = 1 := by decide

set_option maxHeartbeats 2000000 in
lemma secMat_add (f g : AddAut P2) : secMat (f + g) = secMat f * secMat g := by
  obtain ⟨i, rfl⟩ := flist_surjective f
  obtain ⟨j, rfl⟩ := flist_surjective g
  fin_cases i <;> fin_cases j <;> decide

noncomputable def olOfMatF (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : Mᵀ * gramD4E8 * M = gramD4E8) : D4E8.OL :=
  (D4E8.exists_OL_of_matrix M hM).choose

lemma olOfMatF_matrix (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : Mᵀ * gramD4E8 * M = gramD4E8) :
    D4E8.autMatrix (olOfMatF M hM).1 = M :=
  (D4E8.exists_OL_of_matrix M hM).choose_spec

noncomputable def secOL (f : AddAut P2) : D4E8.OL := olOfMatF (secMat f) (secMat_gram f)

lemma secOL_matrix (f : AddAut P2) : D4E8.autMatrix (secOL f).1 = secMat f :=
  olOfMatF_matrix (secMat f) (secMat_gram f)

noncomputable def secHom : AddAut P2 →+ D4E8.OL where
  toFun := secOL
  map_zero' := by
    apply Subtype.ext
    apply D4E8.autMatrix_injective
    change D4E8.autMatrix (secOL 0).1 = D4E8.autMatrix (0 : AddAut D4E8.LZ)
    rw [secOL_matrix 0, D4E8.autMatrix_zero, secMat_zero]
  map_add' f g := by
    apply Subtype.ext
    apply D4E8.autMatrix_injective
    change D4E8.autMatrix (secOL (f + g)).1
      = D4E8.autMatrix ((secOL f).1 + (secOL g).1)
    rw [secOL_matrix (f + g), D4E8.autMatrix_add, secOL_matrix f, secOL_matrix g]
    exact secMat_add f g

lemma autQ_halfVecF (g : D4E8.OL) (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : D4E8.autMatrix g.1 = M) (d : Fin 12 → ℤ) :
    D4E8.autQ g.1 (D4E8.halfVec d) = D4E8.halfVec (M *ᵥ d) := by
  rw [D4E8.autQ_apply]
  have hMq : D4E8.autMatrixQ g.1 = M.map (Int.castRingHom ℚ) := by
    unfold EvenLattice.autMatrixQ
    rw [hM]
  rw [hMq]
  have h1 : D4E8.halfVec d = (1/2 : ℚ) • D4E8.ofInt d := by
    funext i
    simp [EvenLattice.halfVec, EvenLattice.ofInt_apply]
    ring
  rw [h1, Matrix.mulVec_smul]
  have h2 : (M.map (Int.castRingHom ℚ)) *ᵥ D4E8.ofInt d = D4E8.ofInt (M *ᵥ d) := by
    funext i
    have hh := RingHom.map_mulVec (Int.castRingHom ℚ) M d i
    have hcomp : D4E8.ofInt d = Int.castRingHom ℚ ∘ d := rfl
    rw [hcomp]
    simpa [EvenLattice.ofInt, Matrix.map_apply] using hh.symm
  rw [h2]
  funext i
  simp [EvenLattice.halfVec, EvenLattice.ofInt_apply]
  ring

lemma pi_clF_eq (g : D4E8.OL) (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : D4E8.autMatrix g.1 = M) (j : Fin 12)
    (hdM : ∀ i, (2 : ℤ) ∣ (D4E8.G *ᵥ (M *ᵥ dcolF j)) i) :
    (D4E8.pi g : AddAut D4E8.A) (clF j) = D4E8.clOf (M *ᵥ dcolF j) hdM := by
  change D4E8.discAut g (D4E8.mkA (D4E8.dualOfHalf (dcolF j) (two_dvd_colF j)))
    = D4E8.mkA (D4E8.dualOfHalf (M *ᵥ dcolF j) hdM)
  rw [D4E8.discAut_mkA]
  congr 1
  apply Subtype.ext
  show D4E8.autQ g.1 (D4E8.halfVec (dcolF j)) = D4E8.halfVec (M *ᵥ dcolF j)
  exact autQ_halfVecF g M hM (dcolF j)

lemma pi_olOfMatF_clF (M : Matrix (Fin 12) (Fin 12) ℤ)
    (hM : Mᵀ * gramD4E8 * M = gramD4E8) (j k : Fin 12)
    (hvec : M *ᵥ dcolF j = dcolF k) :
    (D4E8.pi (olOfMatF M hM) : AddAut D4E8.A) (clF j) = clF k := by
  have hd : ∀ i, (2 : ℤ) ∣ (D4E8.G *ᵥ (M *ᵥ dcolF j)) i := by
    intro i
    rw [hvec]
    exact two_dvd_colF k i
  have h := pi_clF_eq (olOfMatF M hM) M (olOfMatF_matrix M hM) j hd
  rw [h]
  exact (D4E8.clOf_eq_iff (M *ᵥ dcolF j) (dcolF k) hd (two_dvd_colF k)).mpr (by
    intro i
    rw [hvec]
    simp)

lemma secMat_f1Aut : secMat f1Aut = H1 := by decide
lemma secMat_f2Aut : secMat f2Aut = H2 := by decide

lemma secOL_f1Aut : secOL f1Aut = olOfMatF H1 H1_gram := by
  apply Subtype.ext
  apply D4E8.autMatrix_injective
  change D4E8.autMatrix (secOL f1Aut).1 = D4E8.autMatrix (olOfMatF H1 H1_gram).1
  rw [secOL_matrix, olOfMatF_matrix, secMat_f1Aut]

lemma secOL_f2Aut : secOL f2Aut = olOfMatF H2 H2_gram := by
  apply Subtype.ext
  apply D4E8.autMatrix_injective
  change D4E8.autMatrix (secOL f2Aut).1 = D4E8.autMatrix (olOfMatF H2 H2_gram).1
  rw [secOL_matrix, olOfMatF_matrix, secMat_f2Aut]

lemma pi_secOL_f1_bF : (D4E8.pi (secOL f1Aut) : AddAut D4E8.A) bF = cF := by
  rw [secOL_f1Aut]
  exact pi_olOfMatF_clF H1 H1_gram 2 3 (by decide)

lemma pi_secOL_f1_cF : (D4E8.pi (secOL f1Aut) : AddAut D4E8.A) cF = bF := by
  rw [secOL_f1Aut]
  exact pi_olOfMatF_clF H1 H1_gram 3 2 (by decide)

lemma pi_secOL_f2_bF : (D4E8.pi (secOL f2Aut) : AddAut D4E8.A) bF = bF := by
  rw [secOL_f2Aut]
  exact pi_olOfMatF_clF H2 H2_gram 2 2 (by decide)

lemma pi_secOL_f2_cF : (D4E8.pi (secOL f2Aut) : AddAut D4E8.A) cF = aF := by
  rw [secOL_f2Aut]
  exact pi_olOfMatF_clF H2 H2_gram 3 0 (by decide)

lemma autEq_of_bF_cF (g h : AddAut D4E8.A)
    (hb : g bF = h bF) (hc : g cF = h cF) : g = h := by
  apply AddEquiv.ext
  intro a
  obtain ⟨u, rfl⟩ := eF1.surjective a
  rcases zmod2x2_ext u with rfl | rfl | rfl | rfl
  · simp [eF1_apply0]
  · rw [eF1_apply10]; exact hb
  · rw [eF1_apply01]; exact hc
  · rw [eF1_apply11, aF_eq, map_add, map_add, hb, hc]

lemma action_f1 :
    (D4E8.pi (secOL f1Aut) : AddAut D4E8.A) = eF1.symm.trans (f1Aut.trans eF1) := by
  apply autEq_of_bF_cF
  · have h1 : (eF1.symm.trans (f1Aut.trans eF1)) bF = eF1 (f1Aut (eF1.symm bF)) := by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
    rw [h1]
    have hs : eF1.symm bF = (1, 0) := by
      rw [← eF1_apply10]
      exact eF1.symm_apply_apply (1, 0)
    rw [hs]
    have hf : f1Aut (1, 0) = (0, 1) := by decide
    rw [hf, eF1_apply01]
    exact pi_secOL_f1_bF
  · have h1 : (eF1.symm.trans (f1Aut.trans eF1)) cF = eF1 (f1Aut (eF1.symm cF)) := by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
    rw [h1]
    have hs : eF1.symm cF = (0, 1) := by
      rw [← eF1_apply01]
      exact eF1.symm_apply_apply (0, 1)
    rw [hs]
    have hf : f1Aut (0, 1) = (1, 0) := by decide
    rw [hf, eF1_apply10]
    exact pi_secOL_f1_cF

lemma action_f2 :
    (D4E8.pi (secOL f2Aut) : AddAut D4E8.A) = eF1.symm.trans (f2Aut.trans eF1) := by
  apply autEq_of_bF_cF
  · have h1 : (eF1.symm.trans (f2Aut.trans eF1)) bF = eF1 (f2Aut (eF1.symm bF)) := by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
    rw [h1]
    have hs : eF1.symm bF = (1, 0) := by
      rw [← eF1_apply10]
      exact eF1.symm_apply_apply (1, 0)
    rw [hs]
    have hf : f2Aut (1, 0) = (1, 0) := by decide
    rw [hf, eF1_apply10]
    exact pi_secOL_f2_bF
  · have h1 : (eF1.symm.trans (f2Aut.trans eF1)) cF = eF1 (f2Aut (eF1.symm cF)) := by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
    rw [h1]
    have hs : eF1.symm cF = (0, 1) := by
      rw [← eF1_apply01]
      exact eF1.symm_apply_apply (0, 1)
    rw [hs]
    have hf : f2Aut (0, 1) = (1, 1) := by decide
    rw [hf, eF1_apply11]
    exact pi_secOL_f2_cF

noncomputable def conjInv : PaperB.QAut D4E8.discForm ≃+ AddAut P2 :=
  (qautEquiv qF1 D4E8.discForm eF1 D4E8_discForm_isometric_F1).symm.trans qF1_autEquiv

lemma conjInv_symm_apply (f : AddAut P2) :
    (conjInv.symm f : AddAut D4E8.A) = eF1.symm.trans (f.trans eF1) := by
  simp [conjInv, qautEquiv, qF1_autEquiv]

noncomputable def piSec : AddAut P2 →+ AddAut D4E8.A :=
  (PaperB.QAut D4E8.discForm).subtype.comp (D4E8.pi.comp secHom)

noncomputable def conjHom : AddAut P2 →+ AddAut D4E8.A :=
  (PaperB.QAut D4E8.discForm).subtype.comp conjInv.symm.toAddMonoidHom

lemma piSec_f1 : piSec f1Aut = conjHom f1Aut := by
  change (D4E8.pi (secOL f1Aut) : AddAut D4E8.A) = (conjInv.symm f1Aut : AddAut D4E8.A)
  rw [action_f1, conjInv_symm_apply]

lemma piSec_f2 : piSec f2Aut = conjHom f2Aut := by
  change (D4E8.pi (secOL f2Aut) : AddAut D4E8.A) = (conjInv.symm f2Aut : AddAut D4E8.A)
  rw [action_f2, conjInv_symm_apply]

lemma piSec_eq_conj : piSec = conjHom := by
  apply AddMonoidHom.ext
  intro f
  obtain ⟨i, rfl⟩ := flist_surjective f
  fin_cases i
  · change piSec (flist 0) = conjHom (flist 0)
    rw [show flist 0 = 0 from rfl]
    simp [piSec, conjHom]
  · change piSec f1Aut = conjHom f1Aut
    exact piSec_f1
  · change piSec f2Aut = conjHom f2Aut
    exact piSec_f2
  · change piSec (flist 3) = conjHom (flist 3)
    rw [show flist 3 = f1Aut + f2Aut + f1Aut from by decide]
    rw [map_add, map_add, map_add, map_add, piSec_f1, piSec_f2]
  · change piSec (flist 4) = conjHom (flist 4)
    rw [show flist 4 = f1Aut + f2Aut from by decide]
    rw [map_add, map_add, piSec_f1, piSec_f2]
  · change piSec (flist 5) = conjHom (flist 5)
    rw [show flist 5 = f2Aut + f1Aut from by decide]
    rw [map_add, map_add, piSec_f1, piSec_f2]

lemma pi_secOL_eq_conj (f : AddAut P2) :
    (D4E8.pi (secOL f) : AddAut D4E8.A) = (conjInv.symm f : AddAut D4E8.A) :=
  congrArg (fun φ : AddAut P2 →+ AddAut D4E8.A => φ f) piSec_eq_conj

/-- `D_4 ⊕ E_8` splits (Theorem `thm:test`(3)), with an explicit `S_3` section. -/
theorem D4E8_splits : D4E8.Splits := by
  refine ⟨secHom.comp conjInv.toAddMonoidHom, ?_⟩
  apply AddMonoidHom.ext
  intro q
  apply Subtype.ext
  change (D4E8.pi (secOL (conjInv q)) : AddAut D4E8.A) = (q : AddAut D4E8.A)
  rw [pi_secOL_eq_conj (conjInv q)]
  simp



/-! ## Positive / negative definiteness (signatures of the four lattices) -/

-- 12: k = 4, d = 4
def M12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2]

def R12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0; 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0; 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0; 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0; 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0; 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0; 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0; 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1; 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]


-- D4E8: k = 4, d = 4
def MD4E8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 2, -2, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, 2, -2, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 2, -2, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 2, -2, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, -2, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, -2; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

def RD4E8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4; 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 5; 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, 1, 7; 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 10; 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 8; 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 6; 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2]


-- E7L: k = 4, d = 12
def ME7L : Matrix (Fin 11) (Fin 8) ℤ :=
  !![1, -2, 0, 0, 0, 0, 2, 0; -1, 2, -2, 0, 0, 0, 2, 0; -1, 0, 2, -2, 0, 0, 0, 0; -1, 0, 0, 2, -2, 0, 0, 0; -1, 0, 0, 0, 2, -2, 0, 0; -1, 0, 0, 0, 0, 2, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 4; 0, 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0, 2]

def RE7L : Matrix (Fin 8) (Fin 11) ℤ :=
  !![0, 0, 0, 0, 0, 0, -6, 6, 0, 0, 0; -3, 3, 3, 3, 3, 3, -9, 9, 0, 0, 0; 0, 0, 6, 6, 6, 6, -12, 12, 0, 0, 0; 0, 0, 0, 6, 6, 6, -9, 9, 0, 0, 0; 0, 0, 0, 0, 6, 6, -6, 6, 0, 0, 0; 0, 0, 0, 0, 0, 6, -3, 3, 0, 0, 0; 3, 3, 3, 3, 3, 3, -6, 6, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1]


-- DN: k = 4, d = 12
def MDN : Matrix (Fin 9) (Fin 8) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0; -2, 2, 0, 0, 0, 0, 0, 0; 0, -2, 2, 0, 0, 0, 0, 0; 0, 0, -2, 2, 0, 0, 0, 0; 0, 0, 0, -2, 2, 2, 0, 0; 0, 0, 0, 0, -2, 2, 0, 0; 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, -2, 2; 0, 0, 0, 0, 0, 0, 0, -2]

def RDN : Matrix (Fin 8) (Fin 9) ℤ :=
  !![6, 0, 0, 0, 0, 0, 0, 0, 0; 6, 6, 0, 0, 0, 0, 0, 0, 0; 6, 6, 6, 0, 0, 0, 0, 0, 0; 6, 6, 6, 6, 0, 0, 0, 0, 0; 3, 3, 3, 3, 3, -3, 0, 0, 0; 3, 3, 3, 3, 3, 3, 0, 0, 0; 0, 0, 0, 0, 0, 0, 4, -2, -2; 0, 0, 0, 0, 0, 0, 2, 2, -4]


lemma quad_sum_sq_Q {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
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

lemma posDef_of_int_factor {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (M : Matrix (Fin m) (Fin n) ℤ) (k : ℤ) (hk : 0 < k)
    (hG : Mᵀ * M = k • G) (R : Matrix (Fin n) (Fin m) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hR : R * M = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    ∀ v : Fin n → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, (G i j : ℚ) * v i * v j := by
  intro v hv
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hsum : (∑ i, ∑ j, (G i j : ℚ) * v i * v j)
      = (1 / (k : ℚ)) * ∑ l : Fin m, (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2 := by
    have hMG : ∀ i j : Fin n, (G i j : ℚ) = (1 / (k : ℚ)) * ((Mᵀ * M) i j : ℚ) := by
      intro i j
      have h := congr_fun (congr_fun hG i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      have hkq' : (k : ℚ) ≠ 0 := ne_of_gt hkq
      rw [h, Int.cast_mul]
      have h2 : (1 / (k : ℚ)) * ((k : ℚ) * (G i j : ℚ)) = (G i j : ℚ) := by
        field_simp
      exact h2.symm
    have h1 : (∑ i, ∑ j, (G i j : ℚ) * v i * v j)
        = (1 / (k : ℚ)) * (∑ i, ∑ j, (((Mᵀ * M) i j : ℚ)) * v i * v j) := by
      calc (∑ i, ∑ j, (G i j : ℚ) * v i * v j)
          = ∑ i, ∑ j, (1 / (k : ℚ)) * (((Mᵀ * M) i j : ℚ) * v i * v j) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [hMG i j]; ring
        _ = (1 / (k : ℚ)) * (∑ i, ∑ j, (((Mᵀ * M) i j : ℚ)) * v i * v j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
    rw [h1]
    congr 1
    let C : Matrix (Fin m) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
    have hCeq : ∀ i j : Fin n, (((Mᵀ * M) i j : ℚ)) = (Cᵀ * C) i j := by
      intro i j
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum,
        Int.cast_mul, Int.coe_castRingHom]
    calc (∑ i, ∑ j, (((Mᵀ * M) i j : ℚ)) * v i * v j)
        = ∑ i, ∑ j, ((Cᵀ * C) i j) * v i * v j := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hCeq i j]
      _ = ∑ l : Fin m, (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2 := by
          rw [quad_sum_sq_Q C v]
          simp [C, Matrix.map_apply, Int.coe_castRingHom]
  have hne : ∃ l : Fin m, (∑ i : Fin n, (M l i : ℚ) * v i) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hv
    have hvec : (M.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by
      funext l
      rw [Matrix.mulVec_apply_eq_sum]
      exact hcon l
    have hRM : (R.map (Int.castRingHom ℚ)) * (M.map (Int.castRingHom ℚ))
        = (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      ext i j
      have h := congr_fun (congr_fun hR i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hcast : (∑ x : Fin m, (Int.castRingHom ℚ) (R i x) * (Int.castRingHom ℚ) (M x j))
          = ((∑ x : Fin m, R i x * M x j : ℤ) : ℚ) := by
        push_cast
        rfl
      rw [hcast, h]
      split_ifs <;> push_cast <;> ring
    have h2 : (R.map (Int.castRingHom ℚ)) *ᵥ ((M.map (Int.castRingHom ℚ)) *ᵥ v) = 0 := by
      rw [hvec]
      simp
    rw [Matrix.mulVec_mulVec, hRM, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    funext i
    have hi := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdq
  obtain ⟨l, hl⟩ := hne
  have hpos : 0 < (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2 := sq_pos_of_ne_zero hl
  have hle : (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2
      ≤ ∑ l : Fin m, (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2 :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun l : Fin m => (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ l)
  have hpossum : 0 < ∑ l : Fin m, (∑ i : Fin n, (M l i : ℚ) * v i) ^ 2 :=
    lt_of_lt_of_le hpos hle
  rw [hsum]
  exact mul_pos (by positivity) hpossum

lemma cert12_M : M12ᵀ * M12 = (4 : ℤ) • cartanD12 := by decide
lemma cert12_R : R12 * M12 = (4 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide
lemma certD4E8_M : MD4E8ᵀ * MD4E8 = (4 : ℤ) • gramD4E8 := by decide
lemma certD4E8_R : RD4E8 * MD4E8 = (4 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide
lemma certE7L_M : ME7Lᵀ * ME7L = (4 : ℤ) • (-gramE7) := by decide
lemma certE7L_R : RE7L * ME7L = (12 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide
lemma certDN_M : MDNᵀ * MDN = (4 : ℤ) • (-gramDN) := by decide
lemma certDN_R : RDN * MDN = (12 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

theorem D12_posDef :
    ∀ v : Fin 12 → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, (cartanD12 i j : ℚ) * v i * v j :=
  posDef_of_int_factor cartanD12 M12 4 (by norm_num) cert12_M R12 4
    (by norm_num) cert12_R

theorem D4E8_posDef :
    ∀ v : Fin 12 → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, (gramD4E8 i j : ℚ) * v i * v j :=
  posDef_of_int_factor gramD4E8 MD4E8 4 (by norm_num) certD4E8_M RD4E8 4
    (by norm_num) certD4E8_R

theorem E7L_negDef :
    ∀ v : Fin 8 → ℚ, v ≠ 0 → ∑ i, ∑ j, (gramE7 i j : ℚ) * v i * v j < 0 := by
  intro v hv
  have h := posDef_of_int_factor (-gramE7) ME7L 4 (by norm_num) certE7L_M RE7L 12
    (by norm_num) certE7L_R v hv
  have hneg : ∀ i j, ((-gramE7) i j : ℚ) * v i * v j = - ((gramE7 i j : ℚ) * v i * v j) := by
    intro i j
    simp [Matrix.neg_apply]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hneg i j))] at h
  simp only [Finset.sum_neg_distrib] at h
  linarith

theorem DN_negDef :
    ∀ v : Fin 8 → ℚ, v ≠ 0 → ∑ i, ∑ j, (gramDN i j : ℚ) * v i * v j < 0 := by
  intro v hv
  have h := posDef_of_int_factor (-gramDN) MDN 4 (by norm_num) certDN_M RDN 12
    (by norm_num) certDN_R v hv
  have hneg : ∀ i j, ((-gramDN) i j : ℚ) * v i * v j = - ((gramDN i j : ℚ) * v i * v j) := by
    intro i j
    simp [Matrix.neg_apply]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hneg i j))] at h
  simp only [Finset.sum_neg_distrib] at h
  linarith

end TestSplit
end PaperB

/-! ## Axiom audit -/

#print axioms PaperB.TestSplit.D4E8_discForm_isometric_F1
#print axioms PaperB.TestSplit.DN_discForm_isometric_A
#print axioms PaperB.TestSplit.DN_splits
#print axioms PaperB.TestSplit.card_QAut_qA
#print axioms PaperB.TestSplit.card_QAut_qF1
#print axioms PaperB.TestSplit.qA_autEquiv
#print axioms PaperB.TestSplit.qF1_autEquiv
#print axioms PaperB.TestSplit.D4E8_splits
#print axioms PaperB.TestSplit.action_f1
#print axioms PaperB.TestSplit.action_f2
#print axioms PaperB.TestSplit.secMat_add
#print axioms PaperB.TestSplit.D12_posDef
#print axioms PaperB.TestSplit.D4E8_posDef
#print axioms PaperB.TestSplit.E7L_negDef
#print axioms PaperB.TestSplit.DN_negDef
