import Mathlib

/-!
# Timelike circle and Wick rotation (paper §2.3, Prop. 2.12; note §4, Prop. 4.1)

The curvature identity (4.1) is the `ε = -1` case of the KK Ricci identity (Lemma 2.1),
formalised in the Ricci-identity file.  Here we formalise the spectral and sign consequences:
* the mode `e^{ikθ}` on the circle is periodic, has Laplacian eigenvalue `−k²`, and therefore
  the KK tower mass is `m_k² = m_0² + ε k²/R²` (`ε = +1` spacelike, `ε = −1` timelike);
* for `ε = −1`, every nonzero KK level is tachyonic when `m_0 = 0`;
* the Maxwell coefficient `−ε/4` changes sign (ghost vector) for `ε = −1`;
* Wick rotation `R = −iβ`, `z = i w` maps the timelike tower to the Euclidean Matsubara
  tower `m_k² = m_0² + k²/β²` and `−(i w)² = w²`.
-/

open Complex Real

namespace KK

noncomputable section

/-- KK tower mass squared with signature parameter `ε`: `m_k² = m_0² + ε (k/R)²`. -/
noncomputable def kkMassSq (ε m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  m0 ^ 2 + ε * ((k : ℝ) / R) ^ 2

/-- Spacelike circle (`ε = +1`): `m_k² = m_0² + k²/R²`. -/
theorem kkMassSq_spacelike (m0 : ℝ) (k : ℤ) (R : ℝ) :
    kkMassSq 1 m0 k R = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2 := by
  unfold kkMassSq
  ring

/-- Timelike circle (`ε = −1`): `m_k² = m_0² − k²/R²`. -/
theorem kkMassSq_timelike (m0 : ℝ) (k : ℤ) (R : ℝ) :
    kkMassSq (-1) m0 k R = m0 ^ 2 - (k : ℝ) ^ 2 / R ^ 2 := by
  unfold kkMassSq
  ring

/-- Massless timelike tower: `m_k² = −k²/R²`. -/
theorem kkMassSq_timelike_zero (k : ℤ) (R : ℝ) :
    kkMassSq (-1) 0 k R = -((k : ℝ) ^ 2 / R ^ 2) := by
  unfold kkMassSq
  ring

/-- Every nonzero level of the massless timelike tower is tachyonic. -/
theorem kkMassSq_timelike_neg (k : ℤ) (hk : k ≠ 0) (R : ℝ) (hR : R ≠ 0) :
    kkMassSq (-1) 0 k R < 0 := by
  rw [kkMassSq_timelike_zero]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hk'
  have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hpos : 0 < (k : ℝ) ^ 2 / R ^ 2 := div_pos hk2 hR2
  linarith

/-! ## Circle mode and Laplacian eigenvalue -/

/-- The KK mode `e^{ikθ}` on the unit circle (period `2π`). -/
noncomputable def circleMode (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

lemma circleMode_periodic (k : ℤ) (θ : ℝ) :
    circleMode k (θ + 2 * π) = circleMode k θ := by
  unfold circleMode
  rw [show Complex.I * (k : ℂ) * ((θ + 2 * π : ℝ) : ℂ)
      = Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma hasDerivAt_circleMode (k : ℤ) (θ : ℝ) :
    HasDerivAt (circleMode k) (Complex.I * (k : ℂ) * circleMode k θ) θ := by
  unfold circleMode
  have hlinC : HasDerivAt (fun z : ℂ => Complex.I * (k : ℂ) * z)
      (Complex.I * (k : ℂ)) (θ : ℂ) := by
    simpa using (hasDerivAt_id (θ : ℂ)).const_mul (Complex.I * (k : ℂ))
  have hlin : HasDerivAt (fun θ : ℝ => Complex.I * (k : ℂ) * (θ : ℂ))
      (Complex.I * (k : ℂ)) θ := hlinC.comp_ofReal
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

lemma deriv_circleMode (k : ℤ) (θ : ℝ) :
    deriv (circleMode k) θ = Complex.I * (k : ℂ) * circleMode k θ :=
  (hasDerivAt_circleMode k θ).deriv

/-- `∂_θ² e^{ikθ} = −k² e^{ikθ}`. -/
lemma deriv2_circleMode (k : ℤ) (θ : ℝ) :
    deriv (deriv (circleMode k)) θ = -((k : ℂ) ^ 2) * circleMode k θ := by
  have h : deriv (circleMode k) = fun θ => Complex.I * (k : ℂ) * circleMode k θ := by
    ext θ; exact deriv_circleMode k θ
  rw [h]
  have h2 : HasDerivAt (fun θ => Complex.I * (k : ℂ) * circleMode k θ)
      (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * circleMode k θ)) θ :=
    (hasDerivAt_circleMode k θ).const_mul (Complex.I * (k : ℂ))
  rw [h2.deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The timelike-circle fibre operator `−e^{−2σ} R^{−2} ∂_θ²` acts on `e^{ikθ}` by
`+e^{−2σ} k²/R²`. -/
lemma timelike_fibre_laplacian (k : ℤ) (R σ θ : ℝ) :
    (-(Complex.exp (-2 * (σ : ℂ)) / (R : ℂ) ^ 2)) * deriv (deriv (circleMode k)) θ
      = (Complex.exp (-2 * (σ : ℂ)) * ((k : ℂ) ^ 2) / (R : ℂ) ^ 2) * circleMode k θ := by
  rw [deriv2_circleMode]
  ring

/-- The spacelike-circle fibre operator `+e^{−2σ} R^{−2} ∂_θ²` acts on `e^{ikθ}` by
`−e^{−2σ} k²/R²`. -/
lemma spacelike_fibre_laplacian (k : ℤ) (R σ θ : ℝ) :
    ((Complex.exp (-2 * (σ : ℂ)) / (R : ℂ) ^ 2)) * deriv (deriv (circleMode k)) θ
      = -(Complex.exp (-2 * (σ : ℂ)) * ((k : ℂ) ^ 2) / (R : ℂ) ^ 2) * circleMode k θ := by
  rw [deriv2_circleMode]
  ring

/-! ## Maxwell sign and Wick rotation -/

/-- Coefficient of `e^{2σ} F_{μν}F^{μν}` in the reduced Ricci scalar. -/
noncomputable def maxwellCoeff (ε : ℝ) : ℝ := -ε / 4

lemma maxwellCoeff_timelike : maxwellCoeff (-1) = 1 / 4 := by
  norm_num [maxwellCoeff]

lemma maxwellCoeff_spacelike : maxwellCoeff 1 = -1 / 4 := by
  norm_num [maxwellCoeff]

/-- Complexified mass formula: substituting `R = −iβ` into the timelike tower
`m_0² − k²/R²` gives the Euclidean Matsubara tower `m_0² + k²/β²`. -/
lemma wickRotation_massSq (m0 : ℂ) (k : ℤ) (β : ℂ) (hβ : β ≠ 0) :
    m0 ^ 2 + (-1 : ℂ) * ((k : ℂ) / (-Complex.I * β)) ^ 2 = m0 ^ 2 + ((k : ℂ) / β) ^ 2 := by
  field_simp [hβ, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- Wick rotation of the fibre direction: `−(i w)² = w²`, i.e. `z = i w` turns the
timelike fibre `−dz²` into the Euclidean `+dw²`. -/
lemma wickRotation_fibre_sign (w : ℂ) :
    -((Complex.I * w) ^ 2) = w ^ 2 := by
  rw [mul_pow, Complex.I_sq]
  ring

end

end KK
