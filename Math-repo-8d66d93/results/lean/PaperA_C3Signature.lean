/-
  Paper A (`results/tex/signature-mod8.tex`), §3 Theorem C3 (condensation = even
  overlattice), **signature clause**: for an even lattice `L` with Gram matrix `D`
  and an isotropic `K ≤ A_L`, the intermediate lattice `M = π⁻¹(K) ⊃ L` has
  `M ⊗_ℤ ℝ = L ⊗_ℤ ℝ` and `σ(M) = σ(L)` exactly.

  Matrix model: `L = ℤⁿ ⊂ ℚⁿ` with Gram matrix `G` (`EvenGram n`), dual coordinates
  `A_L = ℤⁿ / G ℤⁿ`.  An isotropic subgroup `K` corresponds to `H = π⁻¹(K) ≤ ℤⁿ`
  with `G ℤⁿ ≤ H ≤ ℤⁿ` and `q(v) = ½ vᵀ G⁻¹ v ∈ ℤ` for `v ∈ H`
  (`IsEvenOverlattice`).  The overlattice is `M = G⁻¹ H ⊂ ℚⁿ` (`latSub D H`).

  Main theorem `exists_evenGram_signature_eq`: `M` admits a `ℤ`-basis whose Gram
  matrix `E` is an even Gram matrix of rank `n` with `E.signature = D.signature`.

  Self-contained (Mathlib only).  The base (real signature via Sylvester inertia,
  and the matrix model) is a trimmed copy of `results/lean/PaperA_Core.lean`.
-/
import Mathlib

open Matrix
open Module

namespace PaperA

/-! ## Real signature of integral Gram matrices via Sylvester inertia -/

/-- The real quadratic form `v ↦ vᵀ G v` associated to an integer matrix `G`. -/
noncomputable def realForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : QuadraticForm ℝ (Fin n → ℝ) :=
  Matrix.toQuadraticForm' (G.map (fun x : ℤ => (x : ℝ)))

lemma realForm_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    realForm G v = ∑ i, ∑ j, (G i j : ℝ) * v i * v j := by
  rw [realForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Positive inertia index of the real quadratic form attached to `G`. -/
noncomputable def realSigPos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℕ := sigPos (realForm G)
/-- Negative inertia index of the real quadratic form attached to `G`. -/
noncomputable def realSigNeg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℕ := sigNeg (realForm G)
/-- The real signature `p - q` of the quadratic form attached to `G`. -/
noncomputable def realSignature {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (realSigPos G : ℤ) - (realSigNeg G : ℤ)

/-! ### Congruence invariance (Sylvester's law of inertia) -/

lemma realForm_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    realForm (Pᵀ * G * P) v = realForm G ((P.map (fun x : ℤ => (x : ℝ))) *ᵥ v) := by
  set M : Matrix (Fin n) (Fin n) ℝ := G.map (Int.castRingHom ℝ)
  set Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (Int.castRingHom ℝ)
  have hmap : (Pᵀ * G * P).map (Int.castRingHom ℝ) = Pℝᵀ * M * Pℝ := by
    simp only [Pℝ, M]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have hcomp := Matrix.toLinearMap₂'_comp (R := ℝ) M Pℝ Pℝ
  have h2 := congrArg (fun f => f v v) hcomp
  simp only [LinearMap.compl₁₂_apply, Matrix.toLin'_apply] at h2
  rw [← hmap] at h2
  exact h2.symm

lemma realSigPos_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) :
    realSigPos (Pᵀ * G * P) = realSigPos G := by
  set Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (fun x : ℤ => (x : ℝ))
  have hPdet : Pℝ.det ≠ 0 := by
    have h1 : ((P.det : ℤ) : ℝ) = Pℝ.det := by
      simp only [Pℝ]
      have := RingHom.map_det (Int.castRingHom ℝ) P
      simpa using this
    rw [← h1]
    exact_mod_cast hP
  have hinj : Function.Injective Pℝ.mulVecLin := by
    intro x y hxy
    have hsub : Pℝ *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by simpa [Matrix.mulVecLin_apply] using hxy)
    have := Matrix.eq_zero_of_mulVec_eq_zero hPdet hsub
    exact sub_eq_zero.mp this
  have hbij : Function.Bijective Pℝ.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective Pℝ.mulVecLin hbij
  have hEq : (realForm (Pᵀ * G * P)).Equivalent (realForm G) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    change realForm G (Pℝ *ᵥ v) = realForm (Pᵀ * G * P) v
    rw [realForm_congruence P G v]
  rw [realSigPos, realSigPos]
  exact QuadraticMap.Equivalent.sigPos_eq hEq

lemma realSigNeg_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) :
    realSigNeg (Pᵀ * G * P) = realSigNeg G := by
  set Pℝ : Matrix (Fin n) (Fin n) ℝ := P.map (fun x : ℤ => (x : ℝ))
  have hPdet : Pℝ.det ≠ 0 := by
    have h1 : ((P.det : ℤ) : ℝ) = Pℝ.det := by
      simp only [Pℝ]
      have := RingHom.map_det (Int.castRingHom ℝ) P
      simpa using this
    rw [← h1]
    exact_mod_cast hP
  have hinj : Function.Injective Pℝ.mulVecLin := by
    intro x y hxy
    have hsub : Pℝ *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by simpa [Matrix.mulVecLin_apply] using hxy)
    have := Matrix.eq_zero_of_mulVec_eq_zero hPdet hsub
    exact sub_eq_zero.mp this
  have hbij : Function.Bijective Pℝ.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective Pℝ.mulVecLin hbij
  have hEq : (realForm (Pᵀ * G * P)).Equivalent (realForm G) := by
    refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
    intro v
    change realForm G (Pℝ *ᵥ v) = realForm (Pᵀ * G * P) v
    rw [realForm_congruence P G v]
  rw [realSigNeg, realSigNeg]
  exact QuadraticMap.Equivalent.sigNeg_eq hEq

lemma realSignature_congruence {n : ℕ} (P G : Matrix (Fin n) (Fin n) ℤ) (hP : P.det ≠ 0) :
    realSignature (Pᵀ * G * P) = realSignature G := by
  simp [realSignature, realSigPos_congruence P G hP, realSigNeg_congruence P G hP]

/-! ### Positive scaling and rational congruence -/

lemma realForm_nsmul {n : ℕ} (m : ℕ) (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) :
    realForm (m • G) v = (m : ℝ) * realForm G v := by
  simp only [realForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : ((m • G) i j : ℝ) = (m : ℝ) * (G i j : ℝ) := by
    rw [Matrix.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [h1]
  ring

lemma realForm_nsmul_equiv {n : ℕ} {m : ℕ} (hm : m ≠ 0) (G : Matrix (Fin n) (Fin n) ℤ) :
    (realForm (m • G)).Equivalent (realForm G) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let c : ℝ := Real.sqrt (m : ℝ)
  have hc : c ≠ 0 := by
    simp only [c]
    exact Real.sqrt_ne_zero'.mpr hmpos
  have hcm : c ^ 2 = (m : ℝ) := by
    simp only [c]
    exact Real.sq_sqrt hmpos.le
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := c • LinearMap.id
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext i
      have h := congrFun hxy i
      simp only [f, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hc h
    · intro y
      refine ⟨c⁻¹ • y, ?_⟩
      change c • (c⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective f hf
  refine ⟨QuadraticMap.IsometryEquiv.mk e ?_⟩
  intro v
  change realForm G (f v) = realForm (m • G) v
  rw [realForm_nsmul, realForm_apply, realForm_apply]
  simp only [f, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hcm]
  ring

lemma realSigPos_nsmul {n : ℕ} {m : ℕ} (hm : m ≠ 0) (G : Matrix (Fin n) (Fin n) ℤ) :
    realSigPos (m • G) = realSigPos G := by
  rw [realSigPos, realSigPos]
  exact QuadraticMap.Equivalent.sigPos_eq (realForm_nsmul_equiv hm G)

lemma realSigNeg_nsmul {n : ℕ} {m : ℕ} (hm : m ≠ 0) (G : Matrix (Fin n) (Fin n) ℤ) :
    realSigNeg (m • G) = realSigNeg G := by
  rw [realSigNeg, realSigNeg]
  exact QuadraticMap.Equivalent.sigNeg_eq (realForm_nsmul_equiv hm G)

lemma realSignature_nsmul {n : ℕ} {m : ℕ} (hm : m ≠ 0) (G : Matrix (Fin n) (Fin n) ℤ) :
    realSignature (m • G) = realSignature G := by
  unfold realSignature
  rw [realSigPos_nsmul hm G, realSigNeg_nsmul hm G]

/-- Sylvester inertia for a *rational* congruence: if `E` is an integer matrix and
`E = Bᵀ G B` with `B` rational invertible and `G` integer, then `σ(E) = σ(G)`. -/
lemma realSignature_congruence_rat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (G E : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hE : E.map (Int.cast : ℤ → ℚ) = Bᵀ * (G.map (Int.cast : ℤ → ℚ)) * B) :
    realSignature E = realSignature G := by
  let d : ℕ := B.den
  have hd : d ≠ 0 := Matrix.den_ne_zero B
  let P : Matrix (Fin n) (Fin n) ℤ := B.num
  have hB_eq : B = (d : ℚ)⁻¹ • P.map (Int.cast : ℤ → ℚ) :=
    (Matrix.inv_denom_smul_num B).symm
  have hPmapdet : (P.map (Int.cast : ℤ → ℚ)).det = (P.det : ℚ) := by
    have := RingHom.map_det (Int.castRingHom ℚ) P
    simpa using this.symm
  have hPdet : P.det ≠ 0 := by
    intro hP0
    have hdet : B.det = ((d : ℚ)⁻¹) ^ Fintype.card (Fin n) * (P.det : ℚ) := by
      rw [hB_eq, Matrix.det_smul, hPmapdet]
    rw [hdet, hP0] at hB
    simp at hB
  have hd2 : ((d : ℚ) ^ 2) ≠ 0 := by
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    positivity
  have hmul : E.map (Int.cast : ℤ → ℚ) =
      ((d : ℚ) ^ 2)⁻¹ • ((Pᵀ * G * P).map (Int.cast : ℤ → ℚ)) := by
    rw [hE, hB_eq]
    simp only [← Matrix.transpose_map, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.map_mul_intCast]
    congr 1
    ring_nf
  have hmul2 : ((d : ℚ) ^ 2) • E.map (Int.cast : ℤ → ℚ) =
      (Pᵀ * G * P).map (Int.cast : ℤ → ℚ) := by
    rw [hmul, smul_smul, mul_inv_cancel₀ hd2, one_smul]
  have hmap : ((d : ℚ) ^ 2) • E.map (Int.cast : ℤ → ℚ) =
      (((d : ℤ) ^ 2) • E).map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have hsq : ((d : ℤ) ^ 2) • E = Pᵀ * G * P := by
    ext i j
    have h2 := congrFun (congrFun hmul2 i) j
    have hthis := congrFun (congrFun hmap i) j
    have h2'0 : (((d : ℤ) ^ 2 • E).map (Int.cast : ℤ → ℚ)) i j =
        ((Pᵀ * G * P).map (Int.cast : ℤ → ℚ)) i j := by
      rw [← hthis]
      exact h2
    have h2'1 : ((((d : ℤ) ^ 2) • E) i j : ℚ) = (((Pᵀ * G * P) i j : ℤ) : ℚ) := h2'0
    exact_mod_cast h2'1
  have hd2n : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hmuln : ((d ^ 2 : ℕ) • E) = Pᵀ * G * P := by
    have h1 : ((d ^ 2 : ℕ) • E) = (((d : ℤ) ^ 2) • E) := by
      ext i j
      simp only [Matrix.smul_apply]
      rw [nsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [h1, hsq]
  calc realSignature E = realSignature ((d ^ 2 : ℕ) • E) :=
        (realSignature_nsmul hd2n E).symm
    _ = realSignature (Pᵀ * G * P) := by rw [hmuln]
    _ = realSignature G := realSignature_congruence P G hPdet

/-! ## The matrix model of an even lattice (dual coordinates) -/

/-- `v : Fin n → ℤ` viewed as a rational vector. -/
def zq {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ)

@[simp] lemma zq_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : zq v i = (v i : ℚ) := rfl
@[simp] lemma zq_add {n : ℕ} (v w : Fin n → ℤ) : zq (v + w) = zq v + zq w := by
  ext i; simp [zq]
@[simp] lemma zq_neg {n : ℕ} (v : Fin n → ℤ) : zq (-v) = -zq v := by
  ext i; simp [zq]
@[simp] lemma zq_zero {n : ℕ} : zq (0 : Fin n → ℤ) = 0 := by
  ext i; simp [zq]
@[simp] lemma zq_zsmul {n : ℕ} (k : ℤ) (v : Fin n → ℤ) : zq (k • v) = k • zq v := by
  ext i; simp [zq]
lemma zq_injective {n : ℕ} : Function.Injective (@zq n) := by
  intro v w h
  ext i
  have h' := congrFun h i
  simp only [zq_apply] at h'
  exact_mod_cast h'

/-- An even integral lattice of rank `n`, given by its Gram matrix. -/
structure EvenGram (n : ℕ) where
  G : Matrix (Fin n) (Fin n) ℤ
  isSymm : G.IsSymm
  even_diag : ∀ i, Even (G i i)
  det_ne_zero : G.det ≠ 0

namespace EvenGram

variable {n : ℕ} (D : EvenGram n)

/-- The Gram matrix, viewed over `ℚ`. -/
def Gq : Matrix (Fin n) (Fin n) ℚ := D.G.map (Int.cast : ℤ → ℚ)

/-- The inverse of the Gram matrix over `ℚ`. -/
noncomputable def Ginv : Matrix (Fin n) (Fin n) ℚ := D.Gq⁻¹

@[simp] lemma Gq_apply (i j : Fin n) : D.Gq i j = (D.G i j : ℚ) := rfl

lemma Gq_transpose : D.Gqᵀ = D.Gq := by
  ext i j
  simp [Gq, D.isSymm.apply j i]

lemma Gq_isSymm : D.Gq.IsSymm := D.Gq_transpose

lemma Gq_det_ne_zero : D.Gq.det ≠ 0 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) D.G
  have h2 : (Int.castRingHom ℚ).mapMatrix D.G = D.Gq := by
    ext i j; rfl
  rw [h2] at h
  rw [← h]
  exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr D.det_ne_zero

lemma Ginv_mul_Gq : D.Ginv * D.Gq = 1 := by
  rw [Ginv, Matrix.nonsing_inv_mul]
  exact isUnit_iff_ne_zero.mpr D.Gq_det_ne_zero

lemma Gq_mul_Ginv : D.Gq * D.Ginv = 1 := by
  rw [Ginv, Matrix.mul_nonsing_inv]
  exact isUnit_iff_ne_zero.mpr D.Gq_det_ne_zero

lemma Ginv_transpose : D.Ginvᵀ = D.Ginv := by
  rw [Ginv, Matrix.transpose_nonsing_inv, D.Gq_transpose]

lemma Ginv_isSymm : D.Ginv.IsSymm := D.Ginv_transpose

/-- The sublattice map `u ↦ G u` on dual coordinates. -/
def Gmul (u : Fin n → ℤ) : Fin n → ℤ := D.G.mulVec u

/-- The discriminant pairing `b(v,w) = vᵀ G⁻¹ w` in dual coordinates. -/
noncomputable def bform (v w : Fin n → ℤ) : ℚ :=
  dotProduct (zq v) (D.Ginv.mulVec (zq w))

/-- The discriminant quadratic form `q(v) = ½ vᵀ G⁻¹ v` in dual coordinates. -/
noncomputable def qform (v : Fin n → ℤ) : ℚ := (1 / 2) * D.bform v v

lemma bform_eq_sum (v w : Fin n → ℤ) :
    D.bform v w = ∑ i, ∑ j, (v i : ℚ) * (D.Ginv i j * (w j : ℚ)) := by
  rw [bform]
  simp [dotProduct, mulVec, Finset.mul_sum, mul_comm]

lemma bform_comm (v w : Fin n → ℤ) : D.bform v w = D.bform w v := by
  rw [D.bform_eq_sum, D.bform_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    rw [D.Ginv_isSymm.apply j i]; ring))

lemma bform_add_left (v v' w : Fin n → ℤ) :
    D.bform (v + v') w = D.bform v w + D.bform v' w := by
  simp only [bform, zq_add, add_dotProduct]

lemma bform_add_right (v w w' : Fin n → ℤ) :
    D.bform v (w + w') = D.bform v w + D.bform v w' := by
  simp only [bform, zq_add, mulVec_add, dotProduct_add]

lemma bform_neg_left (v w : Fin n → ℤ) : D.bform (-v) w = -D.bform v w := by
  simp only [bform, zq_neg, neg_dotProduct]

lemma bform_neg_right (v w : Fin n → ℤ) : D.bform v (-w) = -D.bform v w := by
  simp only [bform, zq_neg, mulVec_neg, dotProduct_neg]

lemma qform_add (v w : Fin n → ℤ) :
    D.qform (v + w) = D.qform v + D.qform w + D.bform v w := by
  have h1 : D.bform (v + w) (v + w)
      = D.bform v v + D.bform v w + D.bform w v + D.bform w w := by
    rw [D.bform_add_left, D.bform_add_right, D.bform_add_right]
    ring
  have h2 : D.bform v w = D.bform w v := D.bform_comm v w
  simp only [qform, h1, h2]
  ring

/-- `G u`, seen in `ℚⁿ`, is `Gq` applied to `u`. -/
lemma zq_Gmul (u : Fin n → ℤ) : zq (D.Gmul u) = D.Gq.mulVec (zq u) := by
  ext i
  simp only [zq_apply, Gmul, Gq, mulVec, Matrix.map_apply, dotProduct]
  push_cast
  rfl

lemma Ginv_mulVec_zq_Gmul (u : Fin n → ℤ) : D.Ginv.mulVec (zq (D.Gmul u)) = zq u := by
  rw [D.zq_Gmul, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, D.Ginv_mul_Gq]
  simp

lemma Ginv_mulVec_Gq_mulVec (x : Fin n → ℚ) :
    D.Ginv.mulVec (D.Gq.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, D.Ginv_mul_Gq, Matrix.one_mulVec]

lemma Gq_mulVec_Ginv_mulVec (x : Fin n → ℚ) :
    D.Gq.mulVec (D.Ginv.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, D.Gq_mul_Ginv, Matrix.one_mulVec]

end EvenGram

/-- The sublattice `G ℤⁿ ⊆ ℤⁿ` in dual coordinates (the image of the Gram matrix). -/
def discRel {n : ℕ} (D : EvenGram n) : AddSubgroup (Fin n → ℤ) :=
  (LinearMap.range (Matrix.mulVecLin D.G)).toAddSubgroup

lemma mem_discRel_iff {n : ℕ} (D : EvenGram n) (v : Fin n → ℤ) :
    v ∈ discRel D ↔ ∃ u : Fin n → ℤ, D.G.mulVec u = v := by
  simp only [discRel, Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply]

/-- The bilinear form `b(x,y) = xᵀ G y` on `V = ℚⁿ` (the bilinear form of the lattice
`L = ℤⁿ ⊂ V` with Gram matrix `G`). -/
noncomputable def bV {n : ℕ} (D : EvenGram n) (x y : Fin n → ℚ) : ℚ :=
  dotProduct x (D.Gq.mulVec y)

lemma bV_comm {n : ℕ} (D : EvenGram n) (x y : Fin n → ℚ) : bV D x y = bV D y x := by
  simp only [bV, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.Gq_isSymm.apply j i]
  ring

lemma bV_add_left {n : ℕ} (D : EvenGram n) (x x' y : Fin n → ℚ) :
    bV D (x + x') y = bV D x y + bV D x' y := by
  simp [bV, add_dotProduct]

lemma bV_add_right {n : ℕ} (D : EvenGram n) (x y y' : Fin n → ℚ) :
    bV D x (y + y') = bV D x y + bV D x y' := by
  simp [bV, mulVec_add, dotProduct_add]

lemma bV_ginv_ginv {n : ℕ} (D : EvenGram n) (h h' : Fin n → ℤ) :
    bV D (D.Ginv.mulVec (zq h)) (D.Ginv.mulVec (zq h')) = D.bform h h' := by
  have h1 : bV D (D.Ginv.mulVec (zq h)) (D.Ginv.mulVec (zq h')) =
      dotProduct (D.Ginv.mulVec (zq h)) (zq h') := by
    rw [bV, D.Gq_mulVec_Ginv_mulVec]
  rw [h1, EvenGram.bform]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, zq_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [D.Ginv_isSymm.apply i j]
  ring

/-- `zq : ℤⁿ → ℚⁿ` as an additive homomorphism. -/
def zqHom (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) where
  toFun := zq
  map_zero' := by ext i; simp [zq]
  map_add' := fun a b => by ext i; simp [zq_add]

/-- `x ↦ G x` on `ℚⁿ` as an additive homomorphism. -/
noncomputable def gqHom {n : ℕ} (D : EvenGram n) : (Fin n → ℚ) →+ (Fin n → ℚ) where
  toFun := fun x => D.Gq.mulVec x
  map_zero' := by simp
  map_add' := fun a b => by simp [Matrix.mulVec_add]

/-- The intermediate lattice `M = G⁻¹ H ⊂ ℚⁿ` attached to a subgroup `H ≤ ℤⁿ`
in dual coordinates. -/
noncomputable def latSub {n : ℕ} (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) :
    AddSubgroup (Fin n → ℚ) :=
  (H.map (zqHom n)).comap (gqHom D)

lemma mem_latSub_iff {n : ℕ} (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ))
    (x : Fin n → ℚ) :
    x ∈ latSub D H ↔ ∃ h ∈ H, x = D.Ginv.mulVec (zq h) := by
  constructor
  · intro hx
    rw [latSub, AddSubgroup.mem_comap] at hx
    change D.Gq.mulVec x ∈ H.map (zqHom n) at hx
    obtain ⟨h, hh, hxh⟩ := (AddSubgroup.mem_map).mp hx
    change zq h = D.Gq.mulVec x at hxh
    refine ⟨h, hh, ?_⟩
    rw [hxh, D.Ginv_mulVec_Gq_mulVec]
  · rintro ⟨h, hh, rfl⟩
    rw [latSub, AddSubgroup.mem_comap]
    change D.Gq.mulVec (D.Ginv.mulVec (zq h)) ∈ H.map (zqHom n)
    exact (AddSubgroup.mem_map).mpr ⟨h, hh, by
      show zq h = D.Gq.mulVec (D.Ginv.mulVec (zq h))
      rw [D.Gq_mulVec_Ginv_mulVec]⟩

/-- The signature of an even Gram matrix. -/
noncomputable def EvenGram.signature {n : ℕ} (D : EvenGram n) : ℤ := realSignature D.G

/-! ## Theorem C3, signature clause -/

section Overlattice

variable {n : ℕ} (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ))

/-- `H` is an even overlattice of `G ℤⁿ` in dual coordinates: `q(v) = ½vᵀG⁻¹v` is
integer valued on `H`.  This is the dual-coordinate expression of isotropy of
`K = H / G ℤⁿ ≤ A_L`. -/
def IsEvenOverlattice (D : EvenGram n) (H : AddSubgroup (Fin n → ℤ)) : Prop :=
  ∀ v ∈ H, ∃ k : ℤ, D.qform v = k

/-- `H` has full rank `n` over `ℤ`. -/
lemma finrank_H_eq (hH : discRel D ≤ H) :
    Module.finrank ℤ H.toIntSubmodule = n := by
  classical
  have h1 : Module.finrank ℤ H.toIntSubmodule ≤ n := by
    have hmono := Submodule.finrank_mono (s := H.toIntSubmodule)
      (t := (⊤ : Submodule ℤ (Fin n → ℤ))) le_top
    simpa using hmono
  have h2 : n ≤ Module.finrank ℤ H.toIntSubmodule := by
    let f : (Fin n → ℤ) →ₗ[ℤ] H.toIntSubmodule :=
      (Matrix.mulVecLin D.G).codRestrict H.toIntSubmodule (fun u => by
        change D.G.mulVec u ∈ H
        exact hH (by rw [mem_discRel_iff]; exact ⟨u, rfl⟩))
    have hf : Function.Injective f := by
      intro u v huv
      have h0 : D.G.mulVec u = D.G.mulVec v := by
        have := congrArg Subtype.val huv
        simpa [f] using this
      have h0' : D.Gmul u = D.Gmul v := h0
      have h1 : zq u = zq v := by
        calc zq u = D.Ginv.mulVec (D.Gq.mulVec (zq u)) :=
              (D.Ginv_mulVec_Gq_mulVec (zq u)).symm
          _ = D.Ginv.mulVec (D.Gq.mulVec (zq v)) := by
                rw [← D.zq_Gmul u, ← D.zq_Gmul v, h0']
          _ = zq v := D.Ginv_mulVec_Gq_mulVec (zq v)
      exact zq_injective h1
    have hrank : Module.finrank ℤ (LinearMap.range f) = n := by
      rw [LinearMap.finrank_range_of_inj hf]
      exact Module.finrank_fin_fun (R := ℤ) (n := n)
    have hle2 : Module.finrank ℤ (LinearMap.range f) ≤
        Module.finrank ℤ H.toIntSubmodule := by
      have := Submodule.finrank_mono (s := LinearMap.range f)
        (t := (⊤ : Submodule ℤ H.toIntSubmodule)) le_top
      simpa using this
    omega
  omega

/-- **Paper A §3, Theorem C3 (signature clause), matrix model.**  Let `D` be the Gram
matrix of an even lattice `L = ℤⁿ`, and `H ≤ ℤⁿ` an even overlattice containing
`G ℤⁿ` (the preimage of an isotropic `K ≤ A_L`).  Then the intermediate lattice
`M = G⁻¹ H ⊂ ℚⁿ` (`latSub D H`) is even, spans `ℚⁿ` over `ℚ` (so `M ⊗_ℤ ℝ = L ⊗_ℤ ℝ`),
and admits a `ℤ`-basis whose Gram matrix `E` is an even Gram matrix with
`E.signature = D.signature = σ(L)`. -/
theorem exists_evenGram_signature_eq (hH : discRel D ≤ H)
    (heven : IsEvenOverlattice D H) :
    ∃ (b : Basis (Fin n) ℤ (latSub D H)) (E : EvenGram n),
      (∀ i j, (E.G i j : ℚ) = bV D (b i).1 (b j).1) ∧
      E.signature = D.signature := by
  classical
  -- a `ℤ`-basis of `H` and its Smith-normal-form description
  have hrankH : Module.finrank ℤ H.toIntSubmodule = Module.finrank ℤ (Fin n → ℤ) := by
    rw [finrank_H_eq D H hH]
    exact (Module.finrank_fin_fun (R := ℤ) (n := n)).symm
  obtain ⟨b', a, bH, hbH⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (N := H.toIntSubmodule) (Pi.basisFun ℤ (Fin n)) hrankH
  -- the integer matrix `A` whose columns are the basis vectors of `H ⊂ ℤⁿ`
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => ((bH j : H.toIntSubmodule) : Fin n → ℤ) i
  have hA_det : A.det ≠ 0 := by
    let bstd : Basis (Fin n) ℤ (Fin n → ℤ) := Pi.basisFun ℤ (Fin n)
    have hAeq : A = bstd.toMatrix
        (fun j => ((bH j : H.toIntSubmodule) : Fin n → ℤ)) := by
      ext i j
      rw [Basis.toMatrix_apply]
      simp [A, bstd, Pi.basisFun_repr]
    have hA : A = bstd.toMatrix (fun j => (b' j : Fin n → ℤ)) * Matrix.diagonal a := by
      rw [hAeq]
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.diagonal_apply_eq, Basis.toMatrix_apply, Basis.toMatrix_apply]
        simp only [bstd, Pi.basisFun_repr]
        have h := congrFun (hbH j) i
        rw [show ((bH j : H.toIntSubmodule) : Fin n → ℤ) i =
          (a j • (b' j : Fin n → ℤ)) i from h]
        simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro k _ hk
        rw [Matrix.diagonal_apply_ne a hk]
        simp
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hB'det : (bstd.toMatrix (fun j => (b' j : Fin n → ℤ))).det ≠ 0 := by
      have hmul := Basis.toMatrix_mul_toMatrix_flip (b := bstd) (b' := b')
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      intro h0
      rw [h0, zero_mul] at hdet
      exact zero_ne_one hdet
    have ha_ne : ∀ i, a i ≠ 0 := by
      intro i hai
      have hne : bH i ≠ 0 := by
        intro h0
        have h1 := congrArg (fun f : Fin n →₀ ℤ => f i) (bH.repr_self i)
        rw [h0] at h1
        simp at h1
      apply hne
      apply Subtype.ext
      have h := hbH i
      rw [hai, zero_smul] at h
      exact h
    rw [hA, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hB'det (Finset.prod_ne_zero_iff.mpr (fun i _ => ha_ne i))
  -- the rational matrix `B = G⁻¹ A` (columns = `M`-basis in `ℚⁿ`)
  let B : Matrix (Fin n) (Fin n) ℚ :=
    fun k j => (D.Ginv.mulVec (zq ((bH j : H.toIntSubmodule) : Fin n → ℤ))) k
  have hB_eq : B = D.Ginv * A.map (Int.cast : ℤ → ℚ) := by
    ext k j
    rw [Matrix.mul_apply]
    simp only [B, Matrix.mulVec, dotProduct, zq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hBdet : B.det ≠ 0 := by
    have hGdet : D.Ginv.det ≠ 0 := by
      have h := congrArg Matrix.det D.Ginv_mul_Gq
      rw [Matrix.det_mul, Matrix.det_one] at h
      intro h0
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    have hAdet : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      have hmapdet : (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) := by
        have := RingHom.map_det (Int.castRingHom ℚ) A
        simpa using this.symm
      rw [hmapdet]
      exact_mod_cast hA_det
    rw [hB_eq, Matrix.det_mul]
    exact mul_ne_zero hGdet hAdet
  -- evenness / integrality of `b` on `M`
  have hbV_even : ∀ x ∈ latSub D H, ∃ k : ℤ, bV D x x = 2 * k := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := (mem_latSub_iff D H x).mp hx
    obtain ⟨k, hk⟩ := heven v hv
    refine ⟨k, ?_⟩
    rw [bV_ginv_ginv D]
    have hq : D.bform v v = 2 * D.qform v := by
      simp [EvenGram.qform]
    rw [hq, hk]
  have hbV_int : ∀ x ∈ latSub D H, ∀ y ∈ latSub D H, ∃ k : ℤ, bV D x y = k := by
    intro x hx y hy
    obtain ⟨m1, hm1⟩ := hbV_even (x + y) (AddSubgroup.add_mem _ hx hy)
    obtain ⟨m2, hm2⟩ := hbV_even x hx
    obtain ⟨m3, hm3⟩ := hbV_even y hy
    have h2 : 2 * bV D x y = bV D (x + y) (x + y) - bV D x x - bV D y y := by
      rw [bV_add_left D, bV_add_right D, bV_add_right D, bV_comm D y x]
      ring
    refine ⟨m1 - m2 - m3, ?_⟩
    have h2' : 2 * bV D x y = 2 * ((m1 - m2 - m3 : ℤ) : ℚ) := by
      rw [h2, hm1, hm2, hm3]
      push_cast
      ring
    have := congrArg (fun z : ℚ => z / 2) h2'
    field_simp at this
    exact this
  -- integral matrix `E` with `(E i j : ℚ) = bV (B col i) (B col j)`
  have hbform_int : ∀ i j : Fin n, ∃ k : ℤ,
      D.bform ((bH i : H.toIntSubmodule) : Fin n → ℤ)
        ((bH j : H.toIntSubmodule) : Fin n → ℤ) = k := by
    intro i j
    have hmem : ∀ i : Fin n, D.Ginv.mulVec (zq ((bH i : H.toIntSubmodule) : Fin n → ℤ)) ∈
        latSub D H := by
      intro i
      rw [mem_latSub_iff D H]
      exact ⟨((bH i : H.toIntSubmodule) : Fin n → ℤ),
        show ((bH i : H.toIntSubmodule) : Fin n → ℤ) ∈ H from (bH i).2, rfl⟩
    obtain ⟨k, hk⟩ := hbV_int _ (hmem i) _ (hmem j)
    refine ⟨k, ?_⟩
    rw [← hk]
    exact (bV_ginv_ginv D ((bH i : H.toIntSubmodule) : Fin n → ℤ)
      ((bH j : H.toIntSubmodule) : Fin n → ℤ)).symm
  let Edef : Matrix (Fin n) (Fin n) ℤ := fun i j => Classical.choose (hbform_int i j)
  have hEspec : ∀ i j, (Edef i j : ℚ) =
      D.bform ((bH i : H.toIntSubmodule) : Fin n → ℤ)
        ((bH j : H.toIntSubmodule) : Fin n → ℤ) := by
    intro i j
    simpa using (Classical.choose_spec (hbform_int i j)).symm
  have hEsymm : Edef.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have h1 := hEspec i j
    have h2 := hEspec j i
    rw [D.bform_comm] at h2
    exact_mod_cast (h2.trans h1.symm)
  have hEeven : ∀ i, Even (Edef i i) := by
    intro i
    have h := hEspec i i
    have hq : D.bform ((bH i : H.toIntSubmodule) : Fin n → ℤ)
        ((bH i : H.toIntSubmodule) : Fin n → ℤ) =
        2 * D.qform ((bH i : H.toIntSubmodule) : Fin n → ℤ) := by
      simp [EvenGram.qform]
    obtain ⟨k, hk⟩ := heven _ (show ((bH i : H.toIntSubmodule) : Fin n → ℤ) ∈ H from (bH i).2)
    have hii : (Edef i i : ℚ) = 2 * (k : ℚ) := by
      rw [h, hq, hk]
    have hiiZ : Edef i i = 2 * k := by exact_mod_cast hii
    exact ⟨k, by rw [hiiZ]; ring⟩
  have hEeq : Edef.map (Int.cast : ℤ → ℚ) =
      Bᵀ * (D.G.map (Int.cast : ℤ → ℚ)) * B := by
    ext i j
    rw [show (Edef.map (Int.cast : ℤ → ℚ)) i j = (Edef i j : ℚ) from rfl, hEspec i j]
    have hBcol : ∀ i, (fun k => B k i) =
        D.Ginv.mulVec (zq ((bH i : H.toIntSubmodule) : Fin n → ℤ)) := fun i => rfl
    have hright : (Bᵀ * (D.G.map (Int.cast : ℤ → ℚ)) * B) i j =
        bV D (fun k => B k i) (fun k => B k j) := by
      simp only [bV, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, EvenGram.Gq_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hright, hBcol i, hBcol j]
    exact (bV_ginv_ginv D _ _).symm
  have hEdet : Edef.det ≠ 0 := by
    have hmapdet : (Edef.map (Int.cast : ℤ → ℚ)).det = (Edef.det : ℚ) := by
      have := RingHom.map_det (Int.castRingHom ℚ) Edef
      simpa using this.symm
    have hprod : (Bᵀ * (D.G.map (Int.cast : ℤ → ℚ)) * B).det =
        B.det * D.Gq.det * B.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rfl
    have hne : (Edef.det : ℚ) ≠ 0 := by
      rw [← hmapdet, hEeq, hprod]
      exact mul_ne_zero (mul_ne_zero hBdet D.Gq_det_ne_zero) hBdet
    intro h0
    exact hne (by simp [h0])
  -- assemble the even Gram matrix `E`
  let E : EvenGram n :=
    { G := Edef
      isSymm := hEsymm
      even_diag := hEeven
      det_ne_zero := hEdet }
  have hEsig : E.signature = D.signature :=
    realSignature_congruence_rat B D.G Edef hBdet hEeq
  -- the basis of `M = G⁻¹ H`
  let φfun : H.toIntSubmodule → latSub D H := fun v =>
    ⟨D.Ginv.mulVec (zq (v : Fin n → ℤ)), by
      rw [mem_latSub_iff D H]
      exact ⟨(v : Fin n → ℤ), show (v : Fin n → ℤ) ∈ H from v.2, rfl⟩⟩
  let φ : H.toIntSubmodule →+ latSub D H :=
    { toFun := φfun
      map_zero' := by
        apply Subtype.ext
        simp [φfun, zq, Matrix.mulVec_zero]
      map_add' := fun v w => by
        apply Subtype.ext
        simp [φfun, zq, Matrix.mulVec_add] }
  have hφinj : Function.Injective φ := by
    intro v w hvw
    have h0 : D.Ginv.mulVec (zq (v : Fin n → ℤ)) =
        D.Ginv.mulVec (zq (w : Fin n → ℤ)) := by
      have := congrArg Subtype.val hvw
      simpa [φ, φfun] using this
    have h1 : zq (v : Fin n → ℤ) = zq (w : Fin n → ℤ) := by
      calc zq (v : Fin n → ℤ) = D.Gq.mulVec (D.Ginv.mulVec (zq (v : Fin n → ℤ))) :=
            (D.Gq_mulVec_Ginv_mulVec _).symm
        _ = D.Gq.mulVec (D.Ginv.mulVec (zq (w : Fin n → ℤ))) := by rw [h0]
        _ = zq (w : Fin n → ℤ) := D.Gq_mulVec_Ginv_mulVec _
    apply Subtype.ext
    exact zq_injective h1
  have hφsurj : Function.Surjective φ := by
    intro x
    obtain ⟨h, hh, hx⟩ := (mem_latSub_iff D H (x : Fin n → ℚ)).mp x.2
    refine ⟨⟨h, show h ∈ H from hh⟩, ?_⟩
    apply Subtype.ext
    show D.Ginv.mulVec (zq h) = (x : Fin n → ℚ)
    rw [hx]
  let e : H.toIntSubmodule ≃+ latSub D H := AddEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  let eL : H.toIntSubmodule ≃ₗ[ℤ] latSub D H := e.toIntLinearEquiv
  let b : Basis (Fin n) ℤ (latSub D H) := bH.map eL
  refine ⟨b, E, ?_, hEsig⟩
  intro i j
  have hbi : (b i).1 = D.Ginv.mulVec (zq ((bH i : H.toIntSubmodule) : Fin n → ℤ)) := by
    show (eL (bH i)).1 = _
    change (φ (bH i)).1 = _
    rfl
  have hbj : (b j).1 = D.Ginv.mulVec (zq ((bH j : H.toIntSubmodule) : Fin n → ℤ)) := by
    show (eL (bH j)).1 = _
    change (φ (bH j)).1 = _
    rfl
  rw [hbi, hbj, bV_ginv_ginv D]
  exact hEspec i j

/-- `M = G⁻¹ H` spans `ℚⁿ` over `ℚ`, i.e. `M ⊗_ℤ ℚ = L ⊗_ℤ ℚ` (they are the same
rational quadratic space `(ℚⁿ, b)`). -/
lemma latSub_spans_top (hH : discRel D ≤ H) :
    Submodule.span ℚ ((latSub D H : Set (Fin n → ℚ))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have he : ∀ i : Fin n, (fun j => if j = i then (1 : ℚ) else 0) ∈ latSub D H := by
    intro i
    rw [mem_latSub_iff D H]
    refine ⟨D.Gmul (Pi.single i (1 : ℤ)), hH ?_, ?_⟩
    · rw [mem_discRel_iff]
      exact ⟨Pi.single i (1 : ℤ), rfl⟩
    · rw [D.Ginv_mulVec_zq_Gmul]
      ext j
      simp [zq, Pi.single_apply]
  have hx : x = ∑ i, x i • (fun j : Fin n => if j = i then (1 : ℚ) else 0) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : ¬ (j = i) := fun h => hij h.symm
      simp [hji]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hx]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i)
    (Submodule.subset_span (he i)))

end Overlattice

#print axioms PaperA.realSignature_congruence_rat
#print axioms PaperA.realSignature_nsmul
#print axioms PaperA.finrank_H_eq
#print axioms PaperA.exists_evenGram_signature_eq
#print axioms PaperA.latSub_spans_top

end PaperA
