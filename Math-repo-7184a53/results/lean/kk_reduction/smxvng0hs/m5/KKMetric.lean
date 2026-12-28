/-
  Kaluza–Klein metric algebra (n = 1, spacelike or timelike circle).

  We work in coordinates `(x^0, …, x^{d-1}, z)` with the KK ansatz
      ĝ = g_{μν}(x) dx^μ dx^ν + ε e^{2σ(x)} (dz + A_μ(x) dx^μ)^2 ,
  i.e. in matrix form
      G = [[ g + c • A Aᵀ , c A ],
           [ c Aᵀ        , c   ]] ,      c = ε e^{2σ} .

  This file collects the exact matrix algebra of the ansatz:
  * `det G = c * det g` (so `√|det G| = e^σ √|det g|` for ε = ±1);
  * the explicit inverse `G⁻¹` and the two identities `G * G⁻¹ = 1`, `G⁻¹ * G = 1`;
  * the dual quadratic-form identity
        G⁻¹(p, q) = g⁻¹(p − q A, p − q A) + c⁻¹ q² ,
    which is the algebraic source of the gauge-covariant derivative
    `D_μ = ∂_μ − i k A_μ` and of the KK mass `k² e^{-2σ}` on the mode `e^{ikz}`.
-/
import Mathlib

open Matrix
open scoped BigOperators

namespace KK

/-- Index type for the `d+1` coordinates: `Sum.inl μ` are the `d` base coordinates
and `Sum.inr 0` is the circle coordinate. -/
abbrev Idx (d : ℕ) := Fin d ⊕ Fin 1

section Blocks

variable {d : ℕ}

/-- Column vector `A` as a `d × 1` matrix. -/
def Acol (A : Fin d → ℝ) : Matrix (Fin d) (Fin 1) ℝ := fun i _ => A i

/-- Row vector `Aᵀ` as a `1 × d` matrix. -/
def Arow (A : Fin d → ℝ) : Matrix (Fin 1) (Fin d) ℝ := fun _ j => A j

/-- The `1 × 1` matrix with entry `c`. -/
def c11 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => c

/-- The KK metric matrix `G` with `c = ε e^{2σ}`. -/
def kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (A : Fin d → ℝ) :
    Matrix (Idx d) (Idx d) ℝ :=
  Matrix.fromBlocks (n := Fin d) (l := Fin d) (o := Fin 1) (m := Fin 1)
    (g + c • Matrix.vecMulVec A A) (c • Acol A) (c • Arow A) (c11 c)

/-- The top-right block `−g⁻¹ A` of the inverse metric. -/
def invCol (ginv : Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ) :
    Matrix (Fin d) (Fin 1) ℝ :=
  fun i _ => -∑ k, ginv i k * A k

/-- The bottom-left block `−Aᵀ g⁻¹` of the inverse metric. -/
def invRow (ginv : Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ) :
    Matrix (Fin 1) (Fin d) ℝ :=
  fun _ j => -∑ k, A k * ginv k j

/-- The bottom-right block `c⁻¹ + Aᵀ g⁻¹ A` of the inverse metric. -/
def inv11 (ginv : Matrix (Fin d) (Fin d) ℝ) (cInv : ℝ) (A : Fin d → ℝ) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  c11 (cInv + ∑ k, ∑ l, A k * ginv k l * A l)

/-- The explicit inverse KK metric matrix. -/
def kkMetricInv (ginv : Matrix (Fin d) (Fin d) ℝ) (cInv : ℝ) (A : Fin d → ℝ) :
    Matrix (Idx d) (Idx d) ℝ :=
  Matrix.fromBlocks (n := Fin d) (l := Fin d) (o := Fin 1) (m := Fin 1) ginv
    (invCol ginv A) (invRow ginv A) (inv11 ginv cInv A)

/-- Determinant of the KK metric: `det G = c det g`. -/
theorem det_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (A : Fin d → ℝ) :
    Matrix.det (kkMetric g c A) = c * Matrix.det g := by
  unfold kkMetric
  have h : Matrix.fromBlocks (g + c • Matrix.vecMulVec A A) (c • Acol A) (c • Arow A)
      (c11 c) =
      Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) (c • Acol A) 0 (c11 c) *
      Matrix.fromBlocks g 0 (Arow A) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec, Matrix.smul_apply,
        c11, Acol, Arow]
  rw [h, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
  simp [c11]

/-- The explicit inverse metric is a right inverse: `G G⁻¹ = 1`. -/
theorem kkMetric_mul_inv (g ginv : Matrix (Fin d) (Fin d) ℝ) (c cInv : ℝ) (A : Fin d → ℝ)
    (hgg : g * ginv = 1) (hc : c * cInv = 1) :
    kkMetric g c A * kkMetricInv ginv cInv A = 1 := by
  have hgg_ij : ∀ i j, ∑ k, g i k * ginv k j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    intro i j
    have h := congr_fun (congr_fun hgg i) j
    simpa [Matrix.mul_apply] using h
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · -- (base, base)
    simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11,
      smul_eq_mul, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    have h1 : ∑ x : Fin d, (g i x + c * (A i * A x)) * ginv x j
        = (∑ x : Fin d, g i x * ginv x j) + c * A i * ∑ x : Fin d, A x * ginv x j := by
      have hmul : c * A i * ∑ x : Fin d, A x * ginv x j
          = ∑ x : Fin d, c * A i * (A x * ginv x j) := by
        rw [Finset.mul_sum]
      rw [hmul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [h1, hgg_ij i j]
    simp only [Matrix.one_apply]
    ring
  · -- (base, circle)
    have hgg_ik : ∀ k : Fin d, ∑ x, g i x * ginv x k = (1 : Matrix (Fin d) (Fin d) ℝ) i k := by
      intro k
      have h := congr_fun (congr_fun hgg i) k
      simpa [Matrix.mul_apply] using h
    have hsum1 : ∑ x : Fin d, g i x * (∑ k : Fin d, ginv x k * A k) = A i := by
      have hrew : ∑ x : Fin d, g i x * (∑ k : Fin d, ginv x k * A k)
          = ∑ x : Fin d, ∑ k : Fin d, g i x * (ginv x k * A k) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      rw [hrew, Finset.sum_comm]
      have : ∀ k : Fin d, ∑ x : Fin d, g i x * (ginv x k * A k)
          = (∑ x : Fin d, g i x * ginv x k) * A k := by
        intro k
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring
      simp_rw [this, hgg_ik]
      simp [Matrix.one_apply]
    have hsum2 : ∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k)
        = ∑ k : Fin d, ∑ l : Fin d, A k * ginv k l * A l := by
      have hrew : ∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k)
          = ∑ x : Fin d, ∑ k : Fin d, A x * (ginv x k * A k) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      rw [hrew]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11,
      smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    have hsplit : ∑ x : Fin d, (g i x + c * (A i * A x)) * (-∑ k : Fin d, ginv x k * A k)
        = - (∑ x : Fin d, g i x * (∑ k : Fin d, ginv x k * A k))
          - c * A i * (∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k)) := by
      have hterm : ∀ x : Fin d, (g i x + c * (A i * A x)) * (-∑ k : Fin d, ginv x k * A k)
          = -(g i x * (∑ k : Fin d, ginv x k * A k))
            - c * A i * (A x * (∑ k : Fin d, ginv x k * A k)) := by
        intro x
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_neg_distrib]
      · rw [Finset.mul_sum]
    rw [hsplit, hsum1, hsum2]
    calc -A i - c * A i * (∑ k : Fin d, ∑ l : Fin d, A k * ginv k l * A l)
          + c * A i * (cInv + ∑ k : Fin d, ∑ l : Fin d, A k * ginv k l * A l)
        = -A i + A i * (c * cInv) := by ring
      _ = 0 := by rw [hc]; ring
  · -- (circle, base)
    simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11,
      smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    have hsum : ∑ x : Fin d, c * A x * ginv x j = c * ∑ x : Fin d, A x * ginv x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsum]
    ring
  · -- (circle, circle)
    have hsum2 : ∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k)
        = ∑ k : Fin d, ∑ l : Fin d, A k * ginv k l * A l := by
      have hrew : ∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k)
          = ∑ x : Fin d, ∑ k : Fin d, A x * (ginv x k * A k) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
      rw [hrew]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11,
      smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [invCol, inv11, c11]
    have hmul : ∑ x : Fin d, c * A x * (∑ k : Fin d, ginv x k * A k)
        = c * ∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have hsplit : ∑ x : Fin d, c * A x * -(∑ k : Fin d, ginv x k * A k)
        = - c * (∑ x : Fin d, A x * (∑ k : Fin d, ginv x k * A k)) := by
      have hterm : ∀ x : Fin d, c * A x * -(∑ k : Fin d, ginv x k * A k)
          = -(c * A x * (∑ k : Fin d, ginv x k * A k)) := by
        intro x
        ring
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib, hmul]
      ring
    rw [hsplit, hsum2]
    ring_nf
    exact hc

/-- The explicit inverse metric is also a left inverse: `G⁻¹ G = 1`. -/
theorem kkMetric_inv_mul (g ginv : Matrix (Fin d) (Fin d) ℝ) (c cInv : ℝ) (A : Fin d → ℝ)
    (hgg : g * ginv = 1) (hc : c * cInv = 1) :
    kkMetricInv ginv cInv A * kkMetric g c A = 1 :=
  mul_eq_one_comm.mp (kkMetric_mul_inv g ginv c cInv A hgg hc)

/-- Determinant of the inverse: `det G⁻¹ = (c det g)⁻¹`. -/
theorem det_kkMetricInv (g ginv : Matrix (Fin d) (Fin d) ℝ) (c cInv : ℝ) (A : Fin d → ℝ)
    (hgg : g * ginv = 1) (hc : c * cInv = 1) :
    Matrix.det (kkMetricInv ginv cInv A) = cInv * Matrix.det ginv := by
  have h1 : Matrix.det (kkMetric g c A) * Matrix.det (kkMetricInv ginv cInv A) = 1 := by
    rw [← Matrix.det_mul, kkMetric_mul_inv g ginv c cInv A hgg hc, Matrix.det_one]
  have hgdet : Matrix.det g * Matrix.det ginv = 1 := by
    rw [← Matrix.det_mul, hgg, Matrix.det_one]
  rw [det_kkMetric] at h1
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact zero_ne_one hc
  have hg0 : Matrix.det g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hgdet
    exact zero_ne_one hgdet
  apply mul_left_cancel₀ (mul_ne_zero hc0 hg0)
  rw [h1]
  calc (1 : ℝ) = (c * cInv) * (Matrix.det g * Matrix.det ginv) := by
        rw [hc, hgdet, one_mul]
    _ = (c * Matrix.det g) * (cInv * Matrix.det ginv) := by ring

/-! ### Quadratic forms -/

/-- The quadratic form `vᵀ M v` of a matrix. -/
def qform (M : Matrix (Idx d) (Idx d) ℝ) (v : Idx d → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * v j

/-- The base quadratic form `vᵀ g v`. -/
def qbase (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * g i j * v j

/-- Embed `(v, w)` as a vector on `Idx d`. -/
def vecOf (v : Fin d → ℝ) (w : ℝ) : Idx d → ℝ := Sum.elim v (fun _ => w)

/-- The KK line element in components:
`g(v,v) + c (w + A·v)²`. -/
theorem qform_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (A : Fin d → ℝ)
    (v : Fin d → ℝ) (w : ℝ) :
    qform (kkMetric g c A) (vecOf v w)
      = qbase g v + c * (w + ∑ i, A i * v i) ^ 2 := by
  unfold qform kkMetric qbase vecOf
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type,
    Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    c11, Acol, Arow, Sum.elim_inl, Sum.elim_inr]
  simp only [smul_eq_mul, Finset.sum_add_distrib]
  -- split the four double sums
  have h11 : ∑ i : Fin d, ∑ j : Fin d,
        v i * (g i j + c * (A i * A j)) * v j
      = (∑ i : Fin d, ∑ j : Fin d, v i * g i j * v j)
        + c * (∑ i, A i * v i) ^ 2 := by
    have hsq : c * (∑ i : Fin d, A i * v i) ^ 2
        = ∑ i : Fin d, ∑ j : Fin d, c * (A i * v i * (A j * v j)) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hsq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h12 : ∑ x : Fin d, v x * (c * A x) * w = c * (∑ x, A x * v x) * w := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h21 : ∑ x : Fin d, w * (c * A x) * v x = c * (∑ x, A x * v x) * w := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h22 : w * c * w = c * w ^ 2 := by ring
  rw [h11, h12, h21, h22]
  ring

/-- The dual quadratic form of the inverse metric:
`G⁻¹(p,q) = g⁻¹(p − q A, p − q A) + c⁻¹ q²`. -/
theorem qform_kkMetricInv (ginv : Matrix (Fin d) (Fin d) ℝ) (cInv : ℝ) (A : Fin d → ℝ)
    (p : Fin d → ℝ) (q : ℝ) :
    qform (kkMetricInv ginv cInv A) (vecOf p q)
      = qbase ginv (fun i => p i - q * A i) + cInv * q ^ 2 := by
  unfold qform kkMetricInv qbase vecOf
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type,
    Fin.sum_univ_one, invCol, invRow, inv11, c11, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib]
  have h12 : ∑ x : Fin d, (p x * -∑ k : Fin d, ginv x k * A k) * q
      = -q * ∑ x : Fin d, ∑ k : Fin d, p x * ginv x k * A k := by
    have hstep : ∑ x : Fin d, (p x * -∑ k : Fin d, ginv x k * A k) * q
        = ∑ x : Fin d, -q * (p x * ∑ k : Fin d, ginv x k * A k) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hstep, ← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h21 : ∑ y : Fin d, (q * -∑ k : Fin d, A k * ginv k y) * p y
      = -q * ∑ y : Fin d, ∑ k : Fin d, A k * ginv k y * p y := by
    have hstep : ∑ y : Fin d, (q * -∑ k : Fin d, A k * ginv k y) * p y
        = ∑ y : Fin d, -q * (p y * ∑ k : Fin d, A k * ginv k y) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hstep, ← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h22 : q * (cInv + ∑ k : Fin d, ∑ l : Fin d, A k * ginv k l * A l) * q
      = cInv * q ^ 2
        + q ^ 2 * (∑ k : Fin d, ∑ l : Fin d, A k * ginv k l * A l) := by
    ring
  have hbase :
      (∑ x : Fin d, ∑ y : Fin d, (p x - q * A x) * ginv x y * (p y - q * A y))
        = (∑ x : Fin d, ∑ y : Fin d, p x * ginv x y * p y)
          - q * (∑ x : Fin d, ∑ y : Fin d, p x * ginv x y * A y)
          - q * (∑ x : Fin d, ∑ y : Fin d, A x * ginv x y * p y)
          + q ^ 2 * (∑ x : Fin d, ∑ y : Fin d, A x * ginv x y * A y) := by
    have hterm : ∀ x y : Fin d,
        (p x - q * A x) * ginv x y * (p y - q * A y)
        = p x * ginv x y * p y - q * (p x * ginv x y * A y)
          - q * (A x * ginv x y * p y) + q ^ 2 * (A x * ginv x y * A y) := by
      intro x y
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap : (∑ x : Fin d, ∑ y : Fin d, A y * ginv y x * p x)
      = (∑ x : Fin d, ∑ y : Fin d, A x * ginv x y * p y) := by
    rw [Finset.sum_comm]
  rw [h12, h21, h22, hbase, hswap]
  ring

/-! ### Volume element -/

/-- For `ε = ±1`, `√|det ĝ| = e^σ √|det g|`. -/
theorem sqrt_abs_det_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ)
    (ε σ : ℝ) (hε : ε * ε = 1) :
    Real.sqrt |Matrix.det (kkMetric g (ε * Real.exp (2 * σ)) A)|
      = Real.exp σ * Real.sqrt |Matrix.det g| := by
  rw [det_kkMetric]
  have hεabs : |ε| = 1 := by
    rcases sq_eq_one_iff.mp (by simpa [sq] using hε) with h | h <;> simp [h]
  have hexp : 0 < Real.exp (2 * σ) := Real.exp_pos _
  rw [abs_mul, abs_mul, hεabs, one_mul, abs_of_pos hexp]
  rw [Real.sqrt_mul (le_of_lt hexp)]
  congr 1
  rw [show (2 * σ) = σ + σ by ring, Real.exp_add]
  exact Real.sqrt_mul_self (le_of_lt (Real.exp_pos σ))

end Blocks

end KK
