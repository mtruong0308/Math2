import Mathlib

/-!
# T-duality with winding and SL(2,ℤ) on T² (paper §2.3, Prop. 2.11; note Prop. 3.5)

This file formalises:
* (i) the circle mass formula `m²_{k,w} = k²/R² + w² R²/α'^2` and its invariance under
  `R ↦ α'/R`, `k ↔ w`;
* (ii) invariance of the KK mass `nᵀ γ⁻¹ n` under `γ ↦ Mᵀ γ M`, `n ↦ Mᵀ n` for `det M = 1`;
* the parametrisation `γ̄ = (1/τ₂) !![1, τ₁; τ₁, |τ|²]` of symmetric positive-definite
  unimodular metrics, and the trace identity
  `(1/4) Tr(γ̄⁻¹ dγ̄)² = (dτ₁² + dτ₂²)/(2 τ₂²)`;
* invariance of the metric `(dτ₁² + dτ₂²)/(2 τ₂²)` under the Möbius action
  `τ ↦ (aτ+b)/(cτ+d)` for `ad − bc = 1`.
-/

open Matrix Complex

namespace KK

noncomputable section

/-! ## (i) Circle with momentum and winding -/

/-- Mass squared of a state with momentum `k` and winding `w` on a circle of radius `R`. -/
noncomputable def m2Winding (R α' : ℝ) (k w : ℤ) : ℝ :=
  (k : ℝ) ^ 2 / R ^ 2 + (w : ℝ) ^ 2 * R ^ 2 / α' ^ 2

/-- T-duality `R ↦ α'/R`, `k ↔ w` leaves the mass squared invariant. -/
theorem m2Winding_tdual (R α' : ℝ) (hR : 0 < R) (hα' : 0 < α') (k w : ℤ) :
    m2Winding (α' / R) α' w k = m2Winding R α' k w := by
  unfold m2Winding
  field_simp [hR.ne', hα'.ne']
  ring

/-! ## (ii) SL(2,ℤ) invariance of the KK mass on T² -/

/-- `M (Mᵀ γ M)⁻¹ Mᵀ = γ⁻¹` when `det M = 1`. -/
lemma matrix_inv_conj (M γ : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    M * (Mᵀ * γ * M)⁻¹ * Mᵀ = γ⁻¹ := by
  have hMunit : IsUnit M.det := by
    rw [hM]; exact isUnit_one
  have hA : (Mᵀ * γ * M)⁻¹ = M⁻¹ * γ⁻¹ * (Mᵀ)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [hA]
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMunit
  have h2 : (Mᵀ)⁻¹ * Mᵀ = 1 := by
    rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv M hMunit, Matrix.transpose_one]
  calc M * (M⁻¹ * γ⁻¹ * (Mᵀ)⁻¹) * Mᵀ
      = (M * M⁻¹) * γ⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) := by noncomm_ring
    _ = γ⁻¹ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- The KK mass `nᵀ γ⁻¹ n` is invariant under `γ ↦ Mᵀ γ M`, `n ↦ Mᵀ n` when `det M = 1`. -/
theorem sl2_mass_invariant (M γ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ)
    (hM : M.det = 1) :
    (Mᵀ *ᵥ n) ⬝ᵥ ((Mᵀ * γ * M)⁻¹ *ᵥ (Mᵀ *ᵥ n)) = n ⬝ᵥ (γ⁻¹ *ᵥ n) := by
  have hkey : ∀ w : Fin 2 → ℝ, (Mᵀ *ᵥ n) ⬝ᵥ w = n ⬝ᵥ (M *ᵥ w) := by
    intro w
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  rw [hkey]
  have hvec : M *ᵥ ((Mᵀ * γ * M)⁻¹ *ᵥ (Mᵀ *ᵥ n))
      = (M * (Mᵀ * γ * M)⁻¹ * Mᵀ) *ᵥ n := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hvec, matrix_inv_conj M γ hM]

/-! ## Modular parameter and the trace metric (3.9) -/

/-- The unimodular symmetric metric `γ̄(τ₁, τ₂) = (1/τ₂) [[1, τ₁], [τ₁, |τ|²]]`. -/
noncomputable def gammaBar (τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / τ₂, τ₁ / τ₂; τ₁ / τ₂, (τ₁ ^ 2 + τ₂ ^ 2) / τ₂]

/-- The inverse matrix `γ̄⁻¹` (valid when `τ₂ ≠ 0`). -/
noncomputable def gammaBarInv (τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(τ₁ ^ 2 + τ₂ ^ 2) / τ₂, -τ₁ / τ₂; -τ₁ / τ₂, 1 / τ₂]

/-- The differential `dγ̄` for `dτ₁, dτ₂`. -/
noncomputable def dgammaBar (τ₁ τ₂ dτ₁ dτ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ -dτ₂ / τ₂ ^ 2, dτ₁ / τ₂ - τ₁ * dτ₂ / τ₂ ^ 2;
      dτ₁ / τ₂ - τ₁ * dτ₂ / τ₂ ^ 2,
      2 * τ₁ * dτ₁ / τ₂ + (1 - τ₁ ^ 2 / τ₂ ^ 2) * dτ₂]

lemma gammaBar_det (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (gammaBar τ₁ τ₂).det = 1 := by
  simp [gammaBar, Matrix.det_fin_two]
  field_simp [hτ₂]
  ring

lemma gammaBar_symm (τ₁ τ₂ : ℝ) : (gammaBar τ₁ τ₂)ᵀ = gammaBar τ₁ τ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaBar]

lemma gammaBar_mul_inv (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    gammaBar τ₁ τ₂ * gammaBarInv τ₁ τ₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gammaBar, gammaBarInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hτ₂] <;> ring

lemma gammaBar_inv (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (gammaBar τ₁ τ₂)⁻¹ = gammaBarInv τ₁ τ₂ :=
  Matrix.inv_eq_right_inv (gammaBar_mul_inv τ₁ τ₂ hτ₂)

/-- The quadratic form of `γ̄(τ₁,τ₂)` is positive definite for `τ₂ > 0`. -/
lemma gammaBar_dotProduct_pos (τ₁ τ₂ : ℝ) (hτ₂ : 0 < τ₂) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (gammaBar τ₁ τ₂ *ᵥ x) := by
  have hform : x ⬝ᵥ (gammaBar τ₁ τ₂ *ᵥ x) =
      ((x 0 + τ₁ * x 1) ^ 2 + τ₂ ^ 2 * (x 1) ^ 2) / τ₂ := by
    simp [gammaBar, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp
    ring
  rw [hform]
  apply div_pos _ hτ₂
  rcases eq_or_ne (x 1) 0 with h1 | h1
  · have h0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [h1]
    simpa using sq_pos_of_ne_zero h0
  · have hsq : 0 < τ₂ ^ 2 * (x 1) ^ 2 := by positivity
    nlinarith [sq_nonneg (x 0 + τ₁ * x 1)]

/-- Every symmetric matrix with determinant `1` and positive `(0,0)` entry is `γ̄(τ₁,τ₂)`. -/
lemma gammaBar_param (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : γᵀ = γ) (hdet : γ.det = 1) (ha : 0 < γ 0 0) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₂ ∧ γ = gammaBar τ₁ τ₂ := by
  have h10 : γ 1 0 = γ 0 1 := by
    have := congrFun (congrFun hsymm 0) 1
    simpa using this
  have hdet' : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  refine ⟨γ 0 1 / γ 0 0, 1 / γ 0 0, by positivity, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaBar, h10]
  all_goals field_simp [ha.ne']
  all_goals try ring_nf
  rw [h10] at hdet'
  linarith

/-- Equation (3.9): `(1/4) Tr(γ̄⁻¹ dγ̄)² = (dτ₁² + dτ₂²)/(2 τ₂²)`. -/
theorem trace_metric_gammaBar (τ₁ τ₂ dτ₁ dτ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (1 / 4) * Matrix.trace ((gammaBar τ₁ τ₂)⁻¹ * dgammaBar τ₁ τ₂ dτ₁ dτ₂ *
        (gammaBar τ₁ τ₂)⁻¹ * dgammaBar τ₁ τ₂ dτ₁ dτ₂)
      = (dτ₁ ^ 2 + dτ₂ ^ 2) / (2 * τ₂ ^ 2) := by
  rw [gammaBar_inv τ₁ τ₂ hτ₂]
  simp [gammaBarInv, dgammaBar, Matrix.trace, Fin.sum_univ_two]
  field_simp [hτ₂]
  ring

/-! ## Möbius invariance of the modular metric -/

/-- The conformal metric on the upper half-plane, written on tangent vectors `v : ℂ`. -/
noncomputable def tauMetric (τ v : ℂ) : ℝ := ‖v‖ ^ 2 / (2 * τ.im ^ 2)

lemma tauMetric_eq_real (τ₁ τ₂ dτ₁ dτ₂ : ℝ) :
    tauMetric (τ₁ + τ₂ * I) (dτ₁ + dτ₂ * I) =
      (dτ₁ ^ 2 + dτ₂ ^ 2) / (2 * τ₂ ^ 2) := by
  unfold tauMetric
  have him : (τ₁ + τ₂ * I).im = τ₂ := by simp
  rw [him]
  have hnorm : ‖(dτ₁ : ℂ) + dτ₂ * I‖ ^ 2 = dτ₁ ^ 2 + dτ₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [hnorm]

/-- Imaginary part of a Möbius transformation with `ad − bc = 1`. -/
lemma im_moebius (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (τ : ℂ) (hden : c * τ + d ≠ 0) :
    ((a * τ + b) / (c * τ + d)).im = τ.im / Complex.normSq (c * τ + d) := by
  rw [Complex.div_im]
  have hns : Complex.normSq (c * τ + d) ≠ 0 := (Complex.normSq_pos.mpr hden).ne'
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp [hns]
  linear_combination τ.im * hdet

/-- `τ ↦ (aτ+b)/(cτ+d)` is conformal for the metric `‖dτ‖²/(2 (Im τ)²)`. -/
theorem tauMetric_moebius_invariant (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (τ v : ℂ) (hτ : τ.im ≠ 0) (hden : c * τ + d ≠ 0) :
    tauMetric ((a * τ + b) / (c * τ + d)) ((1 / (c * τ + d) ^ 2) * v) = tauMetric τ v := by
  unfold tauMetric
  rw [im_moebius a b c d hdet τ hden]
  have hns : Complex.normSq (c * τ + d) ≠ 0 := (Complex.normSq_pos.mpr hden).ne'
  rw [norm_mul, norm_div, norm_one, norm_pow]
  have hns' : ‖c * τ + d‖ ^ 2 = Complex.normSq (c * τ + d) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [hns']
  field_simp [hns, hτ]

end

end KK

namespace KK

noncomputable section

/-- Injectivity of the modular parametrisation on the upper half-plane. -/
lemma gammaBar_injective {τ₁ τ₂ σ₁ σ₂ : ℝ} (hτ₂ : 0 < τ₂) (hσ₂ : 0 < σ₂)
    (h : gammaBar τ₁ τ₂ = gammaBar σ₁ σ₂) : τ₁ = σ₁ ∧ τ₂ = σ₂ := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [gammaBar] at h00 h01
  subst h00
  exact ⟨by field_simp [hτ₂.ne'] at h01; linarith, rfl⟩

/-- The action `γ ↦ Mᵀ γ M` of `M = !![a,b;c,d]` with `det M = 1` on `γ̄(τ)` is
`γ̄(τ')` with `τ' = (d τ + b)/(c τ + a)` (the transpose-inverse convention; replacing
`M` by `!![d,b;c,a]` gives the paper's `τ ↦ (aτ+b)/(cτ+d)`). -/
theorem gammaBar_SL2_action (a b c d τ₁ τ₂ : ℝ) (hdet : a * d - b * c = 1)
    (hτ₂ : τ₂ ≠ 0) (hden : c * (τ₁ + τ₂ * Complex.I) + a ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    let τ : ℂ := τ₁ + τ₂ * Complex.I
    let τ' : ℂ := (d * τ + b) / (c * τ + a)
    Mᵀ * gammaBar τ₁ τ₂ * M = gammaBar τ'.re τ'.im := by
  intro M τ τ'
  set D : ℝ := Complex.normSq (c * τ + a) with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef]
    exact (Complex.normSq_pos.mpr hden).ne'
  have hDexp : c * τ₁ * a * 2 + c ^ 2 * τ₁ ^ 2 + c ^ 2 * τ₂ ^ 2 + a ^ 2 ≠ 0 := by
    have hns : Complex.normSq (c * (τ₁ + τ₂ * I) + a) ≠ 0 :=
      (Complex.normSq_pos.mpr hden).ne'
    convert hns using 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have him' : τ'.im = τ₂ / D := by
    rw [hDdef]
    simp only [τ', τ]
    rw [Complex.div_im]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    have hD' : (c * τ₁ + a) * (c * τ₁ + a) + c * τ₂ * (c * τ₂) ≠ 0 := by
      have hns : Complex.normSq (c * (τ₁ + τ₂ * I) + a) ≠ 0 :=
        (Complex.normSq_pos.mpr hden).ne'
      convert hns using 1
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [hD', hDexp]
    field_simp [hD', hDexp]
    have hEq : d * (c * τ₁ + a) - c * (d * τ₁ + b) = 1 := by
      linear_combination hdet
    rw [hEq]
  have hre' : τ'.re = ((d * τ₁ + b) * (c * τ₁ + a) + d * c * τ₂ ^ 2) / D := by
    rw [hDdef]
    simp only [τ', τ]
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    field_simp [hDexp]
  have hDval : D = c * τ₁ * a * 2 + c ^ 2 * τ₁ ^ 2 + c ^ 2 * τ₂ ^ 2 + a ^ 2 := by
    rw [hDdef]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, τ]
    ring
  have hτ'im_ne : τ'.im ≠ 0 := by
    rw [him']
    exact div_ne_zero hτ₂ hD
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, gammaBar, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [him']
    field_simp [hτ₂, hD]
    rw [hDval]
    ring_nf
  · rw [hre', him']
    field_simp [hτ₂, hD]
    ring
  · rw [hre', him']
    field_simp [hτ₂, hD]
    ring
  · rw [hre', him']
    field_simp [hτ₂, hD]
    rw [hDval]
    linear_combination τ₂ ^ 2 * (a * d - b * c + 1) * hdet

end

end KK

namespace KK

noncomputable section

/-- `SL(2,ℤ)` form of `sl2_mass_invariant`: for an integer matrix `M` with `det M = 1`
(embedded in `M₂(ℝ)`), the KK mass `nᵀ γ⁻¹ n` is invariant under `γ ↦ Mᵀ γ M`, `n ↦ Mᵀ n`. -/
theorem sl2Z_mass_invariant (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1)
    (γ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ) :
    let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (fun z : ℤ => (z : ℝ))
    (MRᵀ *ᵥ n) ⬝ᵥ ((MRᵀ * γ * MR)⁻¹ *ᵥ (MRᵀ *ᵥ n)) = n ⬝ᵥ (γ⁻¹ *ᵥ n) := by
  intro MR
  apply sl2_mass_invariant MR γ n
  have h := RingHom.map_det (Int.castRingHom ℝ) M
  have hMR : MR = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    rfl
  rw [hMR, ← h, hM]
  simp

/-- Every positive-definite symmetric unimodular `2 × 2` matrix is `γ̄(τ₁, τ₂)` with `τ₂ > 0`. -/
theorem gammaBar_param_of_posdef (γ : Matrix (Fin 2) (Fin 2) ℝ) (hsymm : γᵀ = γ)
    (hdet : γ.det = 1) (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (γ *ᵥ x)) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₂ ∧ γ = gammaBar τ₁ τ₂ := by
  apply gammaBar_param γ hsymm hdet
  have h := hpos ![1, 0] (by intro h; simp at h)
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h

end

end KK
