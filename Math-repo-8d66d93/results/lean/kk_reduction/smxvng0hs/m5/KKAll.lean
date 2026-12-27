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

/-
  Kaluza–Klein gauge symmetry and invariance of the reduction ansatz.

  Coordinates: `x ∈ Base d = Fin d → ℝ` on the base and `θ ∈ ℝ` on the circle
  (period `2π`).  A KK datum is `(g, σ, A)` with line element
      ds² = g_{μν}(x) dx^μ dx^ν + ε e^{2σ(x)} (dθ + A_μ(x) dx^μ)² .

  The file formalises:
  * the U(1) gauge transformation `θ ↦ θ − lam(x)`, `A ↦ A + dlam` as a diffeomorphism
    of the total space, and the invariance of the KK line element;
  * the group law for gauge parameters and the inverse transformation;
  * gauge invariance of the field strength `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`
    (the closedness of `dlam`, via symmetry of second derivatives);
  * single-valuedness on the circle: `e^{iα(θ+2π)} = e^{iαθ} ↔ α ∈ ℤ`,
    hence quantisation of the KK charge `q_k = k ∈ ℤ`;
  * the large gauge transformation on a circle base and invariance of the holonomy;
  * gauge covariance of the KK covariant derivative `D_μ = ∂_μ − i k A_μ`
    and gauge invariance of the kinetic term and U(1) current.
-/

open Matrix
open scoped BigOperators

namespace KK

variable {d : ℕ}

/-- The base coordinate space `ℝ^d`. -/
abbrev Base (d : ℕ) := Fin d → ℝ

/-! ## Gauge transformations and the KK line element -/

/-- The gradient (coordinates of the differential) of a scalar function. -/
noncomputable def grad (lam : Base d → ℝ) (x : Base d) : Base d :=
  fun i => fderiv ℝ lam x (Pi.single i 1)

/-- Gauge action on the KK gauge field: `A ↦ A + dlam`. -/
noncomputable def gaugeA (lam : Base d → ℝ) (A : Base d → Base d) : Base d → Base d :=
  fun x => A x + grad lam x

/-- The diffeomorphism of the total space: `(x, θ) ↦ (x, θ − lam(x))`. -/
def gaugeMap (lam : Base d → ℝ) (p : Base d × ℝ) : Base d × ℝ :=
  (p.1, p.2 - lam p.1)

/-- The KK line element at `(x, θ)` on the tangent vector `(v, w)`. -/
noncomputable def lineElem (ε : ℝ) (g : Base d → Matrix (Fin d) (Fin d) ℝ)
    (σ : Base d → ℝ) (A : Base d → Base d) (p : Base d × ℝ) (v : Base d) (w : ℝ) : ℝ :=
  (∑ i, ∑ j, v i * g p.1 i j * v j)
    + ε * Real.exp (2 * σ p.1) * (w + ∑ i, A p.1 i * v i) ^ 2

/-- The differential as a sum over coordinate partial derivatives. -/
lemma fderiv_apply_eq_sum (lam : Base d → ℝ) (x v : Base d) :
    fderiv ℝ lam x v = ∑ i, grad lam x i * v i := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Base d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  simp [grad, mul_comm]

/-- **Gauge invariance of the KK line element.**  Under the diffeomorphism
`(x, θ) ↦ (x, θ − lam(x))` the metric with gauge field `A + dlam` pulls back to the
metric with gauge field `A`. -/
theorem lineElem_gauge_invariant (ε : ℝ) (g : Base d → Matrix (Fin d) (Fin d) ℝ)
    (σ : Base d → ℝ) (A : Base d → Base d) (lam : Base d → ℝ) (p : Base d × ℝ)
    (v : Base d) (w : ℝ) :
    lineElem ε g σ (gaugeA lam A) (gaugeMap lam p) v (w - fderiv ℝ lam p.1 v)
      = lineElem ε g σ A p v w := by
  unfold lineElem gaugeA gaugeMap
  dsimp only
  have hsum : fderiv ℝ lam p.1 v = ∑ i, grad lam p.1 i * v i := fderiv_apply_eq_sum lam p.1 v
  rw [hsum]
  have hinner : w - ∑ i, grad lam p.1 i * v i
      + ∑ i, (A p.1 + grad lam p.1) i * v i = w + ∑ i, A p.1 i * v i := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  rw [hinner]

/-- Additivity of the differential. -/
lemma grad_add (lam1 lam2 : Base d → ℝ) (x : Base d)
    (h₁ : DifferentiableAt ℝ lam1 x) (h₂ : DifferentiableAt ℝ lam2 x) :
    grad (fun y => lam1 y + lam2 y) x = grad lam1 x + grad lam2 x := by
  ext i
  change (fderiv ℝ (lam1 + lam2) x) (Pi.single i 1)
      = (fderiv ℝ lam1 x) (Pi.single i 1) + (fderiv ℝ lam2 x) (Pi.single i 1)
  rw [fderiv_add h₁ h₂]
  simp

/-- Linearity of the differential under negation. -/
lemma grad_neg (lam : Base d → ℝ) (x : Base d) :
    grad (-lam) x = -grad lam x := by
  ext i
  simp only [grad, Pi.neg_apply]
  rw [fderiv_neg]
  simp

/-- The differential of zero. -/
lemma grad_zero (x : Base d) : grad (0 : Base d → ℝ) x = 0 := by
  ext i
  simp [grad]

/-- Composition of gauge transformations: `A ↦ A + dlam1 ↦ A + dlam1 + dlam2 = A + d(lam1+lam2)`. -/
theorem gaugeA_comp (A : Base d → Base d) (lam1 lam2 : Base d → ℝ) (x : Base d)
    (h₁ : DifferentiableAt ℝ lam1 x) (h₂ : DifferentiableAt ℝ lam2 x) :
    gaugeA lam2 (gaugeA lam1 A) x = gaugeA (fun y => lam1 y + lam2 y) A x := by
  unfold gaugeA
  rw [grad_add lam1 lam2 x h₁ h₂]
  abel

/-- The gauge map is inverted by `θ ↦ θ + lam(x)`. -/
theorem gaugeMap_inv (lam : Base d → ℝ) (p : Base d × ℝ) :
    gaugeMap (-lam) (gaugeMap lam p) = p := by
  simp [gaugeMap]

/-- The gauge action on `A` is inverted by `lam ↦ −lam`. -/
theorem gaugeA_inv (lam : Base d → ℝ) (A : Base d → Base d) (x : Base d) :
    gaugeA (-lam) (gaugeA lam A) x = A x := by
  unfold gaugeA
  rw [grad_neg]
  abel

/-! ## Gauge invariance of the field strength -/

/-- The KK field strength `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`. -/
noncomputable def fieldStrength (A : Base d → Base d) (x : Base d) (μ ν : Fin d) : ℝ :=
  fderiv ℝ A x (Pi.single μ 1) ν - fderiv ℝ A x (Pi.single ν 1) μ

/-- A closed 1-form addition does not change the field strength. -/
theorem fieldStrength_add_closed (A B : Base d → Base d) (x : Base d)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hclosed : ∀ μ ν : Fin d,
      fderiv ℝ B x (Pi.single μ 1) ν = fderiv ℝ B x (Pi.single ν 1) μ) :
    fieldStrength (A + B) x = fieldStrength A x := by
  funext μ ν
  simp only [fieldStrength, Pi.add_apply, fderiv_add hA hB,
    ContinuousLinearMap.add_apply]
  rw [hclosed μ ν]
  ring

/-- The derivative of `grad lam` in the `ν`-th component. -/
lemma fderiv_grad_apply (lam : Base d → ℝ) (x : Base d)
    (hlam : DifferentiableAt ℝ (fderiv ℝ lam) x) (v : Base d) (ν : Fin d) :
    fderiv ℝ (grad lam) x v ν = fderiv ℝ (fderiv ℝ lam) x v (Pi.single ν 1) := by
  have hcomp : ∀ i : Fin d, DifferentiableAt ℝ
      (fun y => fderiv ℝ lam y (Pi.single i 1)) x := by
    intro i
    exact hlam.clm_apply (differentiableAt_const _)
  have hpi : fderiv ℝ (grad lam) x
      = ContinuousLinearMap.pi
          (fun i => fderiv ℝ (fun y => fderiv ℝ lam y (Pi.single i 1)) x) := by
    rw [show grad lam = fun y i => fderiv ℝ lam y (Pi.single i 1) from rfl, fderiv_pi hcomp]
  rw [hpi]
  simp only [ContinuousLinearMap.pi_apply]
  have hu : DifferentiableAt ℝ (fun _ : Base d => (Pi.single ν 1 : Base d)) x :=
    differentiableAt_const _
  rw [fderiv_clm_apply (𝕜 := ℝ) hlam hu]
  simp

/-- **Gauge invariance of `F_{μν}`.**  For a `C²` gauge parameter `lam`,
`F(A + dlam) = F(A)`. -/
theorem fieldStrength_gauge_invariant (A : Base d → Base d) (lam : Base d → ℝ) (x : Base d)
    (hA : DifferentiableAt ℝ A x) (hlam : ContDiffAt ℝ 2 lam x) :
    fieldStrength (gaugeA lam A) x = fieldStrength A x := by
  have hlam1 : DifferentiableAt ℝ lam x := hlam.differentiableAt (by norm_num)
  have hsymm := hlam.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ (2 : ℕ∞))
  have hfd : DifferentiableAt ℝ (fderiv ℝ lam) x := by
    have hC1 : ContDiffAt ℝ 1 (fderiv ℝ lam) x := by
      simpa using hlam.fderiv_right (m := 1) (by norm_num)
    exact hC1.differentiableAt (by norm_num)
  have hgrad : DifferentiableAt ℝ (grad lam) x := by
    have hcomp : ∀ i : Fin d, DifferentiableAt ℝ
        (fun y => fderiv ℝ lam y (Pi.single i 1)) x := by
      intro i
      exact hfd.clm_apply (differentiableAt_const _)
    have := differentiableAt_pi.2 (fun i => hcomp i)
    simpa [grad] using this
  have hclosed : ∀ μ ν : Fin d,
      fderiv ℝ (grad lam) x (Pi.single μ 1) ν = fderiv ℝ (grad lam) x (Pi.single ν 1) μ := by
    intro μ ν
    rw [fderiv_grad_apply lam x hfd (Pi.single μ 1) ν,
      fderiv_grad_apply lam x hfd (Pi.single ν 1) μ]
    exact hsymm (Pi.single μ 1) (Pi.single ν 1)
  have h := fieldStrength_add_closed A (grad lam) x hA hgrad hclosed
  exact h

/-! ## Single-valuedness and charge quantisation -/

/-- **Single-valuedness on the circle.**  The plane wave `e^{iαθ}` is `2π`-periodic
if and only if `α ∈ ℤ`. -/
theorem mode_periodic_iff (α θ : ℝ) :
    Complex.exp (Complex.I * (α : ℂ) * (θ + 2 * Real.pi))
      = Complex.exp (Complex.I * (α : ℂ) * θ) ↔ ∃ n : ℤ, α = n := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have h : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast h
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero h2pi Complex.I_ne_zero
    -- rewrite hn and cancel `2π I`
    have hEq : Complex.I * (α : ℂ) * (2 * Real.pi) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hn
    have hEq' : Complex.I * (α : ℂ) * (2 * Real.pi) = (n : ℂ) * (2 * Real.pi) * Complex.I := by
      linear_combination hEq
    have hcancelI : (α : ℂ) * (2 * Real.pi) = (n : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ hI
      linear_combination hEq'
    have hcancel : (α : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ h2pi
      simpa [mul_assoc] using hcancelI
    exact_mod_cast hcancel
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- Integers label genuine `2π`-periodic KK modes. -/
theorem mode_periodic_int (k : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * (θ + 2 * Real.pi))
      = Complex.exp (Complex.I * (k : ℂ) * θ) :=
  (mode_periodic_iff (k : ℝ) θ).2 ⟨k, rfl⟩

/-! ## Large gauge transformations on a circle base -/

/-- On a circle base, a constant gauge parameter with winding `n ∈ ℤ`,
`lam(x) = n x`, shifts the holonomy phase `e^{2π i a}` trivially. -/
theorem large_gauge_holonomy (a : ℝ) (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a + n : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) := by
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((a + n : ℝ) : ℂ)
      = 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I n, mul_one]


/-! ## Gauge-covariant derivative from the inverse metric -/

/-- The KK gauge-covariant derivative `D_μ = ∂_μ − i k A_μ` acting on the mode
with KK momentum `k`. -/
noncomputable def covDeriv (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (μ : Fin d) : ℂ :=
  fderiv ℝ φ x (Pi.single μ 1) - (k : ℂ) * Complex.I * (A x μ : ℂ) * φ x

/-- The gauge phase `e^{i k λ(x)}` multiplying a mode of charge `k`. -/
noncomputable def gaugePhi (k : ℤ) (lam : Base d → ℝ) (φ : Base d → ℂ) : Base d → ℂ :=
  (fun x => Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ))) * φ

/-- Derivative of the gauge phase times a field. -/
lemma fderiv_gaugePhi (k : ℤ) (lam : Base d → ℝ) (φ : Base d → ℂ) (x : Base d)
    (hlam : DifferentiableAt ℝ lam x) (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (gaugePhi k lam φ) x
      = Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) • fderiv ℝ φ x
        + φ x • (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) •
            ((Complex.I * (k : ℂ)) •
              (Complex.ofRealCLM.comp (fderiv ℝ lam x)))) := by
  have hcast : HasFDerivAt (fun y : Base d => (lam y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ lam x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hlam.hasFDerivAt
  have hlin : HasFDerivAt (fun y : Base d => Complex.I * (k : ℂ) * (lam y : ℂ))
      ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ lam x))) x := by
    simpa using hcast.const_mul (Complex.I * (k : ℂ))
  have hexp : HasFDerivAt
      (fun y : Base d => Complex.exp (Complex.I * (k : ℂ) * (lam y : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) •
        ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ lam x)))) x :=
    hlin.cexp
  have hprod : HasFDerivAt (gaugePhi k lam φ)
      (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) • fderiv ℝ φ x
        + φ x • (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) •
            ((Complex.I * (k : ℂ)) •
              (Complex.ofRealCLM.comp (fderiv ℝ lam x))))) x := by
    have hm := hexp.mul hφ.hasFDerivAt
    simpa only [gaugePhi] using hm
  exact hprod.fderiv

/-- **Gauge covariance of `D_μ = ∂_μ − i k A_μ`.** -/
theorem covDeriv_gauge (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (lam : Base d → ℝ) (x : Base d) (μ : Fin d)
    (hlam : DifferentiableAt ℝ lam x) (hφ : DifferentiableAt ℝ φ x) :
    covDeriv k (gaugeA lam A) (gaugePhi k lam φ) x μ
      = Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) * covDeriv k A φ x μ := by
  unfold covDeriv gaugeA
  rw [fderiv_gaugePhi k lam φ x hlam hφ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Pi.add_apply]
  have hgrad : fderiv ℝ lam x (Pi.single μ 1) = grad lam x μ := rfl
  rw [hgrad]
  simp only [gaugePhi, Pi.mul_apply, Pi.add_apply, Complex.ofReal_add]
  ring

/-- The gauge phase has unit modulus. -/
lemma normSq_gaugePhase (k : ℤ) (lam : Base d → ℝ) (x : Base d) :
    Complex.normSq (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ))) = 1 := by
  rw [Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
  have hre : (Complex.I * (k : ℂ) * (lam x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  have him : (Complex.I * (k : ℂ) * (lam x : ℂ)).im = (k : ℝ) * lam x := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, him]
  simp only [Real.exp_zero, one_mul]
  nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * lam x)]

/-- Gauge invariance of the kinetic term `|D_μ φ|²`. -/
theorem normSq_covDeriv_gauge (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (lam : Base d → ℝ) (x : Base d) (μ : Fin d)
    (hlam : DifferentiableAt ℝ lam x) (hφ : DifferentiableAt ℝ φ x) :
    Complex.normSq (covDeriv k (gaugeA lam A) (gaugePhi k lam φ) x μ)
      = Complex.normSq (covDeriv k A φ x μ) := by
  rw [covDeriv_gauge k A φ lam x μ hlam hφ, Complex.normSq_mul,
    normSq_gaugePhase k lam x, one_mul]

/-- The KK U(1) current `j^μ = i k (φ̄ D^μ φ − φ \overline{D^μ φ})`. -/
noncomputable def kkCurrent (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (μ : Fin d) : ℂ :=
  Complex.I * (k : ℂ) *
    (starRingEnd ℂ (φ x) * covDeriv k A φ x μ
      - φ x * starRingEnd ℂ (covDeriv k A φ x μ))

/-- Gauge invariance of the KK U(1) current. -/
theorem kkCurrent_gauge (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (lam : Base d → ℝ) (x : Base d) (μ : Fin d)
    (hlam : DifferentiableAt ℝ lam x) (hφ : DifferentiableAt ℝ φ x) :
    kkCurrent k (gaugeA lam A) (gaugePhi k lam φ) x μ
      = kkCurrent k A φ x μ := by
  unfold kkCurrent
  rw [covDeriv_gauge k A φ lam x μ hlam hφ]
  have hz : starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)))
      = Complex.exp (-(Complex.I * (k : ℂ) * (lam x : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hphase : Complex.exp (-(Complex.I * (k : ℂ) * (lam x : ℂ)))
      * Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -(Complex.I * (k : ℂ) * (lam x : ℂ))
        + Complex.I * (k : ℂ) * (lam x : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  simp only [gaugePhi, Pi.mul_apply, map_mul, hz]
  linear_combination (Complex.I * (k : ℂ) *
    (starRingEnd ℂ (φ x) * covDeriv k A φ x μ
      - φ x * starRingEnd ℂ (covDeriv k A φ x μ))) * hphase

/-! ## Mode mass from the inverse metric -/

/-- The dual quadratic form of the inverse metric evaluated at momentum
`(p, k)` equals `g⁻¹(p − k A, p − k A) + c⁻¹ k²`. -/
theorem inverse_metric_mode (ginv : Matrix (Fin d) (Fin d) ℝ) (cInv : ℝ)
    (A : Fin d → ℝ) (p : Fin d → ℝ) (k : ℝ) :
    qform (kkMetricInv ginv cInv A) (vecOf p k)
      = qbase ginv (fun μ => p μ - k * A μ) + cInv * k ^ 2 :=
  qform_kkMetricInv ginv cInv A p k

/-- For `c = e^{2σ}` (spacelike circle with radius `R = e^σ`), the mass term of
a mode with KK momentum `k` is `e^{-2σ} k² = k²/R²`. -/
theorem inverse_metric_mode_mass (ginv : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (A p : Base d) (k : ℝ) :
    qform (kkMetricInv ginv (Real.exp (2 * σ))⁻¹ A) (vecOf p k)
      = qbase ginv (fun μ => p μ - k * A μ) + Real.exp (-(2 * σ)) * k ^ 2 := by
  rw [qform_kkMetricInv]
  have h : (Real.exp (2 * σ))⁻¹ = Real.exp (-(2 * σ)) := by
    rw [← Real.exp_neg]
  rw [h]



/-- Specialisation of the inverse-metric identity to zero circle momentum. -/
theorem qform_kkMetricInv_zero (ginv : Matrix (Fin d) (Fin d) ℝ) (cInv : ℝ)
    (A : Base d) (p : Base d) :
    qform (kkMetricInv ginv cInv A) (vecOf p 0) = qbase ginv p := by
  rw [qform_kkMetricInv]
  simp

/-- Specialisation of the inverse-metric identity to zero base momentum and
`A = 0`: the circle component contributes `c⁻¹ q²`. -/
theorem qform_kkMetricInv_mass_zeroA (ginv : Matrix (Fin d) (Fin d) ℝ) (cInv : ℝ)
    (q : ℝ) :
    qform (kkMetricInv ginv cInv (0 : Base d)) (vecOf 0 q) = cInv * q ^ 2 := by
  rw [qform_kkMetricInv]
  simp [qbase]

/-- The winding gauge parameter `λ(x) = n x₀` on a circle base has constant
differential `dλ = n dx₀`. -/
lemma grad_winding (n : ℤ) (x : Base 1) :
    grad (fun y : Base 1 => (n : ℝ) * y 0) x = Pi.single 0 (n : ℝ) := by
  ext i
  fin_cases i
  have hlin : HasFDerivAt (fun y : Base 1 => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have hmul := hlin.const_mul (n : ℝ)
  simp [grad, hmul.fderiv]

end KK

/-
  Kaluza–Klein U(1) current and its conservation on-shell.

  On the flat base `Base d = Fin d → ℝ` with constant symmetric inverse metric
  `gInv`, and a background KK gauge field `A`, we define the gauge-covariant
  derivative `D_μ = ∂_μ − i k A_μ` and the gauge-invariant current
      j_ν = i k ( φ̄ D_ν φ − φ \overline{D_ν φ} ) .
  We prove the exact divergence identity
      ∂_μ j^μ = i k ( φ̄ □_D φ − φ \overline{□_D φ} ) ,
  where `□_D = gInv^{μν} D_μ D_ν`.  Hence the KK U(1) charge is conserved on-shell:
  if `□_D φ = 0` then `∂_μ j^μ = 0`.
-/

open Matrix
open scoped BigOperators

namespace KK

variable {d : ℕ}

/-- Coordinate partial derivative of a complex scalar function. -/
noncomputable def pd (f : Base d → ℂ) (x : Base d) (μ : Fin d) : ℂ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The covariant derivative as a vector-valued function of `x`. -/
noncomputable def Dvec (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (ν : Fin d) : ℂ :=
  covDeriv k A φ x ν

/-- The second covariant derivative `D_μ D_ν φ`. -/
noncomputable def DD (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (μ ν : Fin d) : ℂ :=
  covDeriv k A (fun y => Dvec k A φ y ν) x μ

/-- The gauged Klein–Gordon operator `□_D φ = gInv^{μν} D_μ D_ν φ`. -/
noncomputable def lapD (gInv : Matrix (Fin d) (Fin d) ℝ) (k : ℤ)
    (A : Base d → Base d) (φ : Base d → ℂ) (x : Base d) : ℂ :=
  ∑ μ, ∑ ν, (gInv μ ν : ℂ) * DD k A φ x μ ν

/-- The gauge-invariant U(1) current (lower index). -/
noncomputable def jcov (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (ν : Fin d) : ℂ :=
  Complex.I * (k : ℂ) *
    (starRingEnd ℂ (φ x) * Dvec k A φ x ν
      - φ x * starRingEnd ℂ (Dvec k A φ x ν))

/-- The current with upper index, `j^μ = g^{μν} j_ν`. -/
noncomputable def jUp (gInv : Matrix (Fin d) (Fin d) ℝ) (k : ℤ)
    (A : Base d → Base d) (φ : Base d → ℂ) (x : Base d) (μ : Fin d) : ℂ :=
  ∑ ν, (gInv μ ν : ℂ) * jcov k A φ x ν

/-- The divergence `∂_μ j^μ`. -/
noncomputable def divJ (gInv : Matrix (Fin d) (Fin d) ℝ) (k : ℤ)
    (A : Base d → Base d) (φ : Base d → ℂ) (x : Base d) : ℂ :=
  ∑ μ, pd (fun y => jUp gInv k A φ y μ) x μ

/-! ### Product and linearity rules for `pd` -/

lemma pd_add (f g : Base d → ℂ) (x : Base d) (μ : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y + g y) x μ = pd f x μ + pd g x μ := by
  unfold pd
  change (fderiv ℝ (f + g) x) (Pi.single μ 1) = _
  rw [fderiv_add hf hg]
  simp

lemma pd_sub (f g : Base d → ℂ) (x : Base d) (μ : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y - g y) x μ = pd f x μ - pd g x μ := by
  unfold pd
  change (fderiv ℝ (f - g) x) (Pi.single μ 1) = _
  rw [fderiv_sub hf hg]
  simp

lemma pd_const_mul (c : ℂ) (f : Base d → ℂ) (x : Base d) (μ : Fin d)
    (hf : DifferentiableAt ℝ f x) :
    pd (fun y => c * f y) x μ = c * pd f x μ := by
  unfold pd
  rw [fderiv_const_mul hf c]
  simp

lemma pd_mul (f g : Base d → ℂ) (x : Base d) (μ : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y * g y) x μ = pd f x μ * g x + f x * pd g x μ := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma pd_conj (f : Base d → ℂ) (x : Base d) (μ : Fin d)
    (hf : DifferentiableAt ℝ f x) :
    pd (fun y => starRingEnd ℂ (f y)) x μ = starRingEnd ℂ (pd f x μ) := by
  unfold pd
  have hcomp : HasFDerivAt (fun y : Base d => Complex.conjCLE (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  have hstar : (fun y : Base d => Complex.conjCLE (f y))
      = (fun y => starRingEnd ℂ (f y)) := by
    funext y
    exact Complex.conjCLE_apply (f y)
  rw [← hstar, hcomp.fderiv]
  simp [Complex.conjCLE_apply]

lemma pd_sum (s : Finset (Fin d)) (F : Fin d → Base d → ℂ) (x : Base d) (μ : Fin d)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd (fun y => ∑ i ∈ s, F i y) x μ = ∑ i ∈ s, pd (F i) x μ := by
  unfold pd
  rw [fderiv_fun_sum hF]
  simp [ContinuousLinearMap.sum_apply]

/-! ### Derivatives of the field and covariant derivative -/

lemma pd_eq_covDeriv_add (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (μ : Fin d) :
    pd φ x μ = covDeriv k A φ x μ + Complex.I * (k : ℂ) * (A x μ : ℂ) * φ x := by
  unfold pd covDeriv
  ring

lemma pd_Dvec_eq (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (μ ν : Fin d) :
    pd (fun y => Dvec k A φ y ν) x μ
      = DD k A φ x μ ν + Complex.I * (k : ℂ) * (A x μ : ℂ) * Dvec k A φ x ν := by
  unfold pd DD covDeriv Dvec
  ring

/-! ### The divergence identity -/


lemma differentiableAt_fderiv_apply (φ : Base d → ℂ) (hφ : ContDiff ℝ ⊤ φ)
    (x : Base d) (ν : Fin d) :
    DifferentiableAt ℝ (fun y => fderiv ℝ φ y (Pi.single ν 1)) x := by
  have hC : ContDiff ℝ ⊤ (fderiv ℝ φ) := by
    simpa using hφ.fderiv_right (m := ⊤) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hC.differentiable (by simp)).differentiableAt
  exact hd.clm_apply (differentiableAt_const _)

lemma differentiableAt_Dvec (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (ν : Fin d) (hφ : ContDiff ℝ ⊤ φ) (hA : ContDiff ℝ ⊤ A) :
    DifferentiableAt ℝ (fun y => Dvec k A φ y ν) x := by
  unfold Dvec covDeriv
  have hφd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
  have hAd : DifferentiableAt ℝ A x := (hA.differentiable (by simp)).differentiableAt
  have hAν : DifferentiableAt ℝ (fun y : Base d => A y ν) x :=
    (differentiableAt_pi.mp hAd) ν
  have hAνC : DifferentiableAt ℝ (fun y : Base d => (A y ν : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hAν
  have hfirst := differentiableAt_fderiv_apply φ hφ x ν
  have hAφ : DifferentiableAt ℝ (fun y : Base d => (A y ν : ℂ) * φ y) x := hAνC.mul hφd
  have hc : DifferentiableAt ℝ
      (fun y : Base d => ((k : ℂ) * Complex.I) * ((A y ν : ℂ) * φ y)) x :=
    hAφ.const_mul ((k : ℂ) * Complex.I)
  have hprod : DifferentiableAt ℝ
      (fun y : Base d => (k : ℂ) * Complex.I * (A y ν : ℂ) * φ y) x := by
    convert hc using 1
    ext y
    ring
  exact hfirst.sub hprod

lemma differentiableAt_jcov (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ)
    (x : Base d) (ν : Fin d) (hφ : ContDiff ℝ ⊤ φ) (hA : ContDiff ℝ ⊤ A) :
    DifferentiableAt ℝ (fun y => jcov k A φ y ν) x := by
  unfold jcov
  have hφd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
  have hconjφ : DifferentiableAt ℝ (fun y => starRingEnd ℂ (φ y)) x := by
    simpa using hφd.star
  have hD : DifferentiableAt ℝ (fun y => Dvec k A φ y ν) x :=
    differentiableAt_Dvec k A φ x ν hφ hA
  have hconjD : DifferentiableAt ℝ (fun y => starRingEnd ℂ (Dvec k A φ y ν)) x := by
    simpa using hD.star
  have hinside := (hconjφ.mul hD).sub (hφd.mul hconjD)
  exact hinside.const_mul (Complex.I * (k : ℂ))


/-- Derivative of the current density. -/
lemma pd_jcov (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ) (x : Base d)
    (μ ν : Fin d) (hφ : ContDiff ℝ ⊤ φ) (hA : ContDiff ℝ ⊤ A) :
    pd (fun y => jcov k A φ y ν) x μ
      = Complex.I * (k : ℂ) *
          (starRingEnd ℂ (Dvec k A φ x μ) * Dvec k A φ x ν
            - Dvec k A φ x μ * starRingEnd ℂ (Dvec k A φ x ν)
            + starRingEnd ℂ (φ x) * DD k A φ x μ ν
            - φ x * starRingEnd ℂ (DD k A φ x μ ν)) := by
  have hφd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
  have hconjφ : DifferentiableAt ℝ (fun y => starRingEnd ℂ (φ y)) x := by
    simpa using hφd.star
  have hDν : DifferentiableAt ℝ (fun y => Dvec k A φ y ν) x :=
    differentiableAt_Dvec k A φ x ν hφ hA
  have hconjDν : DifferentiableAt ℝ
      (fun y => starRingEnd ℂ (Dvec k A φ y ν)) x := by
    simpa using hDν.star
  have hinside : DifferentiableAt ℝ
      (fun y => starRingEnd ℂ (φ y) * Dvec k A φ y ν
        - φ y * starRingEnd ℂ (Dvec k A φ y ν)) x :=
    (hconjφ.mul hDν).sub (hφd.mul hconjDν)
  unfold jcov
  rw [pd_const_mul _ _ _ _ hinside]
  rw [pd_sub (f := fun y => starRingEnd ℂ (φ y) * Dvec k A φ y ν)
      (g := fun y => φ y * starRingEnd ℂ (Dvec k A φ y ν)) x μ
      (hconjφ.mul hDν) (hφd.mul hconjDν)]
  rw [pd_mul (f := fun y => starRingEnd ℂ (φ y))
      (g := fun y => Dvec k A φ y ν) x μ hconjφ hDν]
  rw [pd_mul (f := fun y => φ y)
      (g := fun y => starRingEnd ℂ (Dvec k A φ y ν)) x μ hφd hconjDν]
  rw [pd_conj φ x μ hφd, pd_conj (fun y => Dvec k A φ y ν) x μ hDν]
  rw [pd_eq_covDeriv_add k A φ x μ, pd_Dvec_eq k A φ x μ ν]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Dvec]
  ring

/-- A symmetric matrix contracted with an antisymmetric matrix gives zero. -/
lemma sum_gInv_antisym (gInv : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ μ ν, gInv μ ν = gInv ν μ) (B : Fin d → Fin d → ℂ)
    (hanti : ∀ μ ν, B ν μ = -B μ ν) :
    ∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν = 0 := by
  have hswap : ∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν
      = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * B ν μ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    rw [hsymm]
  have hSS : (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν)
        + (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν)
      = ∑ μ, ∑ ν, ((gInv μ ν : ℂ) * B μ ν + (gInv μ ν : ℂ) * B ν μ) := by
    have hsplit : ∑ μ, ∑ ν, ((gInv μ ν : ℂ) * B μ ν + (gInv μ ν : ℂ) * B ν μ)
        = (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν)
          + (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B ν μ) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, ← hswap]
  have h2 : (2 : ℂ) * (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν) = 0 := by
    calc (2 : ℂ) * (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν)
        = (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν)
            + (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν) := by ring
      _ = ∑ μ, ∑ ν, ((gInv μ ν : ℂ) * B μ ν + (gInv μ ν : ℂ) * B ν μ) := hSS
      _ = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * (B μ ν + B ν μ) := by
            apply Finset.sum_congr rfl
            intro μ _
            apply Finset.sum_congr rfl
            intro ν _
            ring
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro μ _
            apply Finset.sum_eq_zero
            intro ν _
            rw [hanti μ ν]
            ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Contraction of `gInv` with the EOM bracket. -/
lemma sum_gInv_eom (gInv : Matrix (Fin d) (Fin d) ℝ) (phi : ℂ)
    (D : Fin d → Fin d → ℂ) :
    ∑ μ, ∑ ν, (gInv μ ν : ℂ) *
        (starRingEnd ℂ phi * D μ ν - phi * starRingEnd ℂ (D μ ν))
      = starRingEnd ℂ phi * (∑ μ, ∑ ν, (gInv μ ν : ℂ) * D μ ν)
        - phi * starRingEnd ℂ (∑ μ, ∑ ν, (gInv μ ν : ℂ) * D μ ν) := by
  have hconj : starRingEnd ℂ (∑ μ, ∑ ν, (gInv μ ν : ℂ) * D μ ν)
      = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * starRingEnd ℂ (D μ ν) := by
    simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [hconj]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- **Divergence of the KK current.**  With flat base metric `gInv` symmetric,
`∂_μ j^μ = i k (φ̄ □_D φ − φ \overline{□_D φ})`. -/
theorem divJ_eq (gInv : Matrix (Fin d) (Fin d) ℝ) (hsymm : ∀ μ ν, gInv μ ν = gInv ν μ)
    (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ) (x : Base d)
    (hφ : ContDiff ℝ ⊤ φ) (hA : ContDiff ℝ ⊤ A) :
    divJ gInv k A φ x
      = Complex.I * (k : ℂ) * (starRingEnd ℂ (φ x) * lapD gInv k A φ x
          - φ x * starRingEnd ℂ (lapD gInv k A φ x)) := by
  have hdiff : ∀ ν : Fin d, DifferentiableAt ℝ (fun y => jcov k A φ y ν) x :=
    fun ν => differentiableAt_jcov k A φ x ν hφ hA
  have hstep : divJ gInv k A φ x
      = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * pd (fun y => jcov k A φ y ν) x μ := by
    unfold divJ jUp
    apply Finset.sum_congr rfl
    intro μ _
    have hsum := pd_sum Finset.univ
      (fun ν y => (gInv μ ν : ℂ) * jcov k A φ y ν) x μ
      (fun ν _ => (differentiableAt_const _).mul (hdiff ν))
    rw [hsum]
    apply Finset.sum_congr rfl
    intro ν _
    exact pd_const_mul (gInv μ ν : ℂ) (fun y => jcov k A φ y ν) x μ (hdiff ν)
  -- abbreviate the two pieces
  set B : Fin d → Fin d → ℂ := fun μ ν =>
    starRingEnd ℂ (Dvec k A φ x μ) * Dvec k A φ x ν
      - Dvec k A φ x μ * starRingEnd ℂ (Dvec k A φ x ν) with hB
  set E : Fin d → Fin d → ℂ := fun μ ν =>
    starRingEnd ℂ (φ x) * DD k A φ x μ ν
      - φ x * starRingEnd ℂ (DD k A φ x μ ν) with hE
  have hBanti : ∀ μ ν, B ν μ = -B μ ν := by
    intro μ ν
    simp only [hB]
    ring
  have hBsum : ∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν = 0 :=
    sum_gInv_antisym gInv hsymm B hBanti
  have hEsum : ∑ μ, ∑ ν, (gInv μ ν : ℂ) * E μ ν
      = starRingEnd ℂ (φ x) * lapD gInv k A φ x
        - φ x * starRingEnd ℂ (lapD gInv k A φ x) := by
    simp only [hE, lapD]
    exact sum_gInv_eom gInv (φ x) (fun μ ν => DD k A φ x μ ν)
  have hcombine : ∀ μ ν,
      pd (fun y => jcov k A φ y ν) x μ
        = Complex.I * (k : ℂ) * (B μ ν + E μ ν) := by
    intro μ ν
    rw [pd_jcov k A φ x μ ν hφ hA]
    simp only [hB, hE]
    ring
  calc divJ gInv k A φ x
      = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * pd (fun y => jcov k A φ y ν) x μ := hstep
    _ = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * (Complex.I * (k : ℂ) * (B μ ν + E μ ν)) := by
          apply Finset.sum_congr rfl
          intro μ _
          apply Finset.sum_congr rfl
          intro ν _
          rw [hcombine μ ν]
    _ = Complex.I * (k : ℂ) * (∑ μ, ∑ ν, (gInv μ ν : ℂ) * (B μ ν + E μ ν)) := by
          have hpull : ∀ (C : ℂ) (F : Fin d → Fin d → ℂ),
              ∑ μ, ∑ ν, (gInv μ ν : ℂ) * (C * F μ ν)
                = C * ∑ μ, ∑ ν, (gInv μ ν : ℂ) * F μ ν := by
            intro C F
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro μ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ν _
            ring
          exact hpull (Complex.I * (k : ℂ)) (fun μ ν => B μ ν + E μ ν)
    _ = Complex.I * (k : ℂ) *
          (∑ μ, ∑ ν, (gInv μ ν : ℂ) * B μ ν
            + ∑ μ, ∑ ν, (gInv μ ν : ℂ) * E μ ν) := by
          congr 1
          simp only [mul_add, Finset.sum_add_distrib]
    _ = Complex.I * (k : ℂ) *
          (0 + (starRingEnd ℂ (φ x) * lapD gInv k A φ x
            - φ x * starRingEnd ℂ (lapD gInv k A φ x))) := by
          rw [hBsum, hEsum]
    _ = Complex.I * (k : ℂ) * (starRingEnd ℂ (φ x) * lapD gInv k A φ x
          - φ x * starRingEnd ℂ (lapD gInv k A φ x)) := by ring

/-- **Conservation of the KK U(1) charge on-shell.**  If the scalar satisfies
the gauged Klein–Gordon equation `□_D φ = 0`, then `∂_μ j^μ = 0`. -/
theorem divJ_eq_zero (gInv : Matrix (Fin d) (Fin d) ℝ)
    (hsymm : ∀ μ ν, gInv μ ν = gInv ν μ)
    (k : ℤ) (A : Base d → Base d) (φ : Base d → ℂ) (x : Base d)
    (hφ : ContDiff ℝ ⊤ φ) (hA : ContDiff ℝ ⊤ A)
    (heom : lapD gInv k A φ x = 0) :
    divJ gInv k A φ x = 0 := by
  rw [divJ_eq gInv hsymm k A φ x hφ hA, heom]
  simp

end KK

/-! ## Axiom audit -/

#print axioms KK.det_kkMetric
#print axioms KK.kkMetric_mul_inv
#print axioms KK.kkMetric_inv_mul
#print axioms KK.det_kkMetricInv
#print axioms KK.qform_kkMetric
#print axioms KK.qform_kkMetricInv
#print axioms KK.sqrt_abs_det_kkMetric
#print axioms KK.lineElem_gauge_invariant
#print axioms KK.grad_add
#print axioms KK.grad_neg
#print axioms KK.gaugeA_comp
#print axioms KK.gaugeMap_inv
#print axioms KK.gaugeA_inv
#print axioms KK.fieldStrength_add_closed
#print axioms KK.fieldStrength_gauge_invariant
#print axioms KK.mode_periodic_iff
#print axioms KK.mode_periodic_int
#print axioms KK.large_gauge_holonomy
#print axioms KK.fderiv_gaugePhi
#print axioms KK.covDeriv_gauge
#print axioms KK.normSq_gaugePhase
#print axioms KK.normSq_covDeriv_gauge
#print axioms KK.kkCurrent_gauge
#print axioms KK.inverse_metric_mode
#print axioms KK.inverse_metric_mode_mass
#print axioms KK.qform_kkMetricInv_zero
#print axioms KK.qform_kkMetricInv_mass_zeroA
#print axioms KK.grad_winding
#print axioms KK.pd_jcov
#print axioms KK.sum_gInv_antisym
#print axioms KK.sum_gInv_eom
#print axioms KK.divJ_eq
#print axioms KK.divJ_eq_zero
