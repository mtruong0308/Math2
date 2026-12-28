/-
  Kaluza--Klein spectrum and frame rescaling, formalising §2 of
  `results/tex/kk-deep-dive-paper.tex` (Propositions 2.4--2.6) and
  `results/kk-classical-reduction.md` §2 (Propositions 2.1--2.3).

  The paper works with a 5D metric in the Kaluza--Klein form
      ĝ = g_{μν} dx^μ dx^ν + ε e^{2σ} (dz + A_μ dx^μ)^2
  and its mode expansion on the circle.  Mathlib has no Riemann/Ricci tensor
  and no manifold Laplacian, so the finite-dimensional linear algebra of the
  KK metric and the Fourier/mode analysis on the circle are defined explicitly
  below.  The only definitions introduced beyond Mathlib are:
    * `kkMetric`, `coframe`, `coframeInv`, `diagMetric`, `kkMetricInv`
      (the 5D KK metric matrix in (x^μ,z) coordinates, its coframe shear,
      and its inverse);
    * `mode`, `momentumOp`, `pd`, `pdReal`, `covD`, `boxBase`, `boxKK`
      (circle Fourier modes, momentum operator, coordinate partial
      derivatives, gauge-covariant derivative and the d'Alembertian);
    * `kkCharge`, `towerMassSq`, `towerMass`, `R_E`, `einsteinMass`,
      `fourDMassSq` (the KK charge, the tower mass, the Einstein-frame
      radius/mass and the 4D invariant mass squared).

  All arithmetic identities are proved in Lean 4.33.1 with Mathlib.
-/
import Mathlib

open Complex Real Matrix BigOperators

namespace KKSpectrum

/-! ## 1. The Kaluza--Klein metric, its coframe, determinant and inverse -/

section MatrixModel

variable {d : ℕ}

/-- The `(d+1)×(d+1)` matrix of the Kaluza--Klein metric
`g_{μν} dx^μ dx^ν + lam (dz + A_μ dx^μ)^2` in the coordinates `(x^μ, z)`.
The index `Sum.inl μ` is a base index and `Sum.inr 0` is the fibre index `z`.
Its entries are `ĝ_{μν} = g_{μν} + lam A_μ A_ν`, `ĝ_{μz} = lam A_μ`,
`ĝ_{zz} = lam`. -/
def kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun μ ν => g μ ν + lam * A μ * A ν)
    (Matrix.of fun μ _ => lam * A μ)
    (Matrix.of fun _ ν => lam * A ν)
    (Matrix.of fun _ _ => lam)

/-- The shear matrix relating the coframe `(dx^μ, θ)` with `θ = dz + A_μ dx^μ`
to the coordinate coframe `(dx^μ, dz)`. -/
def coframe (A : Fin d → ℝ) : Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin d) (Fin d) ℝ)
    (0 : Matrix (Fin d) (Fin 1) ℝ)
    (Matrix.of fun _ ν => A ν)
    (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- The inverse shear matrix `(dx^μ, θ) ↦ (dx^μ, dz - A_μ dx^μ)`. -/
def coframeInv (A : Fin d → ℝ) : Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin d) (Fin d) ℝ)
    (0 : Matrix (Fin d) (Fin 1) ℝ)
    (Matrix.of fun _ ν => -A ν)
    (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- The block-diagonal metric `diag(g, lam)` in the coframe `(dx^μ, θ)`. -/
def diagMetric (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ :=
  Matrix.fromBlocks g
    (0 : Matrix (Fin d) (Fin 1) ℝ)
    (0 : Matrix (Fin 1) (Fin d) ℝ)
    (Matrix.of fun _ _ => lam)

/-- The inverse of the Kaluza--Klein metric matrix, written in the coframe. -/
noncomputable def kkMetricInv (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ :=
  coframeInv A * diagMetric gInv lam⁻¹ * (coframeInv A)ᵀ

lemma coframe_mul_inv (A : Fin d → ℝ) : coframe A * coframeInv A = 1 := by
  rw [coframe, coframeInv, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with μ | i <;> rcases j with ν | j <;>
    simp [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]

lemma coframeInv_mul (A : Fin d → ℝ) : coframeInv A * coframe A = 1 := by
  rw [coframe, coframeInv, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with μ | i <;> rcases j with ν | j <;>
    simp [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]

lemma diagMetric_mul (g gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (hg : g * gInv = 1) (hlam : lam ≠ 0) :
    diagMetric g lam * diagMetric gInv lam⁻¹ = 1 := by
  rw [diagMetric, diagMetric, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with μ | i <;> rcases j with ν | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
    have := congr_fun (congr_fun hg μ) ν
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · simp
  · simp
  · fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, hlam]

/-- The KK metric is the shear conjugate of the block-diagonal coframe metric. -/
lemma kkMetric_eq (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    kkMetric g lam A = (coframe A)ᵀ * diagMetric g lam * coframe A := by
  rw [kkMetric, coframe, diagMetric, Matrix.fromBlocks_transpose]
  rw [Matrix.mul_assoc, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with μ | i <;> rcases j with ν | j <;>
    simp [Matrix.mul_apply, Matrix.of_apply] <;> ring

lemma det_coframe (A : Fin d → ℝ) : (coframe A).det = 1 := by
  simp [coframe]

lemma det_diagMetric (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    (diagMetric g lam).det = g.det * lam := by
  simp [diagMetric]

/-- Determinant of the Kaluza--Klein metric: `det ĝ = det g · lam`. -/
lemma det_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    (kkMetric g lam A).det = g.det * lam := by
  rw [kkMetric_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_coframe,
    det_diagMetric]
  ring

/-- The KK metric and its inverse multiply to the identity. -/
lemma kkMetric_mul_inv (g gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ)
    (hg : g * gInv = 1) (hlam : lam ≠ 0) :
    kkMetric g lam A * kkMetricInv gInv lam A = 1 := by
  rw [kkMetric_eq, kkMetricInv]
  have hC := coframe_mul_inv A
  have hC' := coframeInv_mul A
  have hD := diagMetric_mul g gInv lam hg hlam
  calc (coframe A)ᵀ * diagMetric g lam * coframe A *
        (coframeInv A * diagMetric gInv lam⁻¹ * (coframeInv A)ᵀ)
      = (coframe A)ᵀ * diagMetric g lam *
          (coframe A * coframeInv A) * diagMetric gInv lam⁻¹ * (coframeInv A)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (coframe A)ᵀ * diagMetric g lam * diagMetric gInv lam⁻¹ * (coframeInv A)ᵀ := by
            rw [hC, Matrix.mul_one]
      _ = (coframe A)ᵀ * (diagMetric g lam * diagMetric gInv lam⁻¹) * (coframeInv A)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (coframe A)ᵀ * (coframeInv A)ᵀ := by rw [hD, Matrix.mul_one]
      _ = 1 := by
            rw [← Matrix.transpose_mul, hC', Matrix.transpose_one]

/-- The volume factor `√|det ĝ| = e^σ √|det g|` for `lam = ε e^{2σ}`, `|ε|=1`. -/
lemma sqrt_abs_det_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (ε σ : ℝ) (A : Fin d → ℝ)
    (hε : |ε| = 1) :
    Real.sqrt |(kkMetric g (ε * Real.exp (2 * σ)) A).det|
      = Real.exp σ * Real.sqrt |g.det| := by
  rw [det_kkMetric]
  have hpos : 0 < Real.exp σ := Real.exp_pos σ
  have hexp : Real.exp (2 * σ) = (Real.exp σ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  have habs : |g.det * (ε * (Real.exp σ) ^ 2)| = (Real.exp σ) ^ 2 * |g.det| := by
    have hsqabs : |(Real.exp σ) ^ 2| = (Real.exp σ) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_mul, abs_mul, hε, one_mul, hsqabs]
    ring
  rw [habs]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]

/-- At the background `e^σ = R`, the volume factor is `√|det ĝ| = R √|det g|`. -/
lemma sqrt_abs_det_kkMetric_eq_R (g : Matrix (Fin d) (Fin d) ℝ) (ε σ R : ℝ) (A : Fin d → ℝ)
    (hε : |ε| = 1) (hσ : Real.exp σ = R) :
    Real.sqrt |(kkMetric g (ε * Real.exp (2 * σ)) A).det| = R * Real.sqrt |g.det| := by
  rw [sqrt_abs_det_kkMetric g ε σ A hε, hσ]

lemma kkMetric_zero (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    kkMetric g lam 0 = diagMetric g lam := by
  ext i j
  rcases i with μ | i <;> rcases j with ν | j <;>
    simp [kkMetric, diagMetric, Matrix.of_apply]

lemma kkMetricInv_zero (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    kkMetricInv gInv lam 0 = diagMetric gInv lam⁻¹ := by
  rw [kkMetricInv, coframeInv, diagMetric, Matrix.fromBlocks_transpose]
  simp only [Pi.zero_apply, neg_zero, Matrix.of_apply, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.transpose_transpose]
  rw [Matrix.mul_assoc, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with μ | i <;> rcases j with ν | j <;>
    simp [diagMetric, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]

lemma kkMetricInv_zero_apply_fiber (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (i j : Fin 1) :
    kkMetricInv gInv lam 0 (Sum.inr i) (Sum.inr j) = lam⁻¹ := by
  rw [kkMetricInv_zero]
  simp [diagMetric]

lemma kkMetricInv_zero_apply_base (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (μ ν : Fin d) :
    kkMetricInv gInv lam 0 (Sum.inl μ) (Sum.inl ν) = gInv μ ν := by
  rw [kkMetricInv_zero]
  simp [diagMetric]

end MatrixModel

/-! ## 2. Circle modes, charge quantisation and the gauge-covariant derivative -/

section Modes

/-- The Fourier mode `e^{ikθ}` on the KK circle, with `k ∈ ℤ`. -/
noncomputable def mode (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

/-- The integer KK charge `q_k = k`. -/
def kkCharge (k : ℤ) : ℤ := k

/-- Momentum operator on the circle, `p_θ = -i ∂_θ`. -/
noncomputable def momentumOp (Φ : ℝ → ℂ) : ℝ → ℂ :=
  fun θ => -Complex.I * deriv Φ θ

lemma mode_periodic (k : ℤ) : Function.Periodic (mode k) (2 * Real.pi) := by
  intro θ
  simp only [mode]
  have h : Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)
      = Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma hasDerivAt_mode (k : ℤ) (θ : ℝ) :
    HasDerivAt (mode k) (Complex.I * (k : ℂ) * mode k θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ))
      (Complex.I * (k : ℂ)) θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
  have h := hlin.cexp
  change HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
    (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

lemma deriv_mode (k : ℤ) (θ : ℝ) :
    deriv (mode k) θ = Complex.I * (k : ℂ) * mode k θ :=
  (hasDerivAt_mode k θ).deriv

/-- The momentum eigenvector equation `p_θ e^{ikθ} = k e^{ikθ}`. -/
lemma momentum_eigenvalue (k : ℤ) (θ : ℝ) :
    (-Complex.I) * deriv (mode k) θ = (k : ℂ) * mode k θ := by
  rw [deriv_mode]
  have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
  calc (-Complex.I) * (Complex.I * (k : ℂ) * mode k θ)
      = ((-Complex.I) * Complex.I) * (k : ℂ) * mode k θ := by ring
    _ = (k : ℂ) * mode k θ := by rw [hI, one_mul]

/-- Single-valued plane waves on the circle with period `2π` have integer
frequency: this is the quantisation `q_k = k ∈ ℤ` of the KK charge. -/
lemma periodic_mode_iff_int (α : ℝ) :
    Function.Periodic (fun θ : ℝ => Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ)))
        (2 * Real.pi)
      ↔ ∃ k : ℤ, α = k := by
  constructor
  · intro h
    have h0 := h 0
    have h1 : Complex.exp (Complex.I * (α : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      simpa using h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have hfac : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hL : Complex.I * (α : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
        = ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) * (α : ℂ) := by
      push_cast; ring
    have hR : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        = ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
    rw [hL, hR] at hn
    have h2 : (α : ℂ) = (n : ℂ) := mul_left_cancel₀ hfac hn
    exact_mod_cast h2
  · rintro ⟨k, rfl⟩ θ
    change Complex.exp (Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ))
        = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    have h : Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)
        = Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Charge quantisation in the form used in the paper: a single-valued mode
momentum is an integer KK charge `q_k = k`. -/
theorem charge_quantisation (α : ℝ) :
    Function.Periodic (fun θ : ℝ => Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ)))
        (2 * Real.pi)
      ↔ ∃ k : ℤ, α = (kkCharge k : ℝ) := by
  simpa only [kkCharge] using periodic_mode_iff_int α

/-- Momentum operator eigenvalue on the mode `e^{ikθ}`: `p_θ = k = q_k`. -/
theorem momentumOp_mode (k : ℤ) :
    momentumOp (mode k) = fun θ => (kkCharge k : ℂ) * mode k θ := by
  funext θ
  simp only [momentumOp, kkCharge]
  exact momentum_eigenvalue k θ

/-! ### Coordinate partial derivatives and the gauge-covariant derivative -/

variable {d : ℕ}

/-- Coordinate partial derivative `∂_μ` on functions `(Fin d → ℝ) → ℂ`. -/
noncomputable def pd (μ : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Coordinate partial derivative `∂_μ` on real-valued functions. -/
noncomputable def pdReal (μ : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

lemma pd_const_mul (μ : Fin d) (c : ℂ) {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pd μ (fun y => c * f y) x = c * pd μ f x := by
  simp only [pd]
  rw [fderiv_const_mul hf c]
  simp

/-- The KK gauge-covariant derivative `D_μ = ∂_μ - i k A_μ` on the mode of
integer charge `k`. -/
noncomputable def covD (k : ℤ) (A : Fin d → (Fin d → ℝ) → ℝ) (μ : Fin d)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  pd μ f x - Complex.I * (k : ℂ) * (A μ x : ℂ) * f x

/-- Gauge covariance of `D_μ = ∂_μ - i k A_μ` under
`A_μ ↦ A_μ + ∂_μ λ`, `f ↦ e^{i k λ} f`.  The integer `k` is the KK charge. -/
lemma gauge_covariant (k : ℤ) (A : Fin d → (Fin d → ℝ) → ℝ) (μ : Fin d)
    {lam : (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hlam : DifferentiableAt ℝ lam x) (hf : DifferentiableAt ℝ f x) :
    let A' : Fin d → (Fin d → ℝ) → ℝ := fun ν y => A ν y + pdReal ν lam y
    let f' : (Fin d → ℝ) → ℂ := fun y => Complex.exp (Complex.I * (k : ℂ) * (lam y : ℂ)) * f y
    covD k A' μ f' x
      = Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) * covD k A μ f x := by
  intro A' f'
  have h1 : HasFDerivAt (fun y : Fin d → ℝ => (lam y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ lam x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hlam.hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin d → ℝ => Complex.I * (k : ℂ) * (lam y : ℂ))
      ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ lam x))) x :=
    h1.const_mul (Complex.I * (k : ℂ))
  have h3 : HasFDerivAt (fun y : Fin d → ℝ => Complex.exp (Complex.I * (k : ℂ) * (lam y : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) •
        ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ lam x)))) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.cexp
  have h4 : HasFDerivAt (fun y : Fin d → ℝ =>
        Complex.exp (Complex.I * (k : ℂ) * (lam y : ℂ)) * f y)
      (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) • fderiv ℝ f x
        + f x • (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) •
          ((Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ lam x))))) x :=
    h3.mul hf.hasFDerivAt
  have hfd : pd μ f' x =
      Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) * pd μ f x
        + f x * (Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) *
          (Complex.I * (k : ℂ) * (pdReal μ lam x : ℂ))) := by
    simp only [pd, pdReal, f', A']
    rw [h4.fderiv]
    simp [ContinuousLinearMap.comp_apply, mul_comm, mul_left_comm, mul_assoc]
  simp only [covD]
  rw [hfd]
  simp only [A', pdReal, f']
  push_cast
  ring

end Modes

/-! ## 3. The reduced Maxwell term and Newton's constants -/

section Action

/-- Matching the Einstein--Hilbert coefficients in the circle reduction:
`G₄ = G₅ / (2πR)`. -/
theorem G4_relation (G4 G5 R : ℝ) (hR : 0 < R) (hG5 : G5 ≠ 0) :
    (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) = 1 / (16 * Real.pi * G4)
      ↔ G4 = G5 / (2 * Real.pi * R) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have hG4 : G4 ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
      rcases h with hG5' | hR'
      · exact hG5 hG5'
      · exact (ne_of_gt hR) hR'
    field_simp at h ⊢
    linarith [h]
  · intro h
    rw [h]
    field_simp

/-- The reduced Maxwell coefficient `(1/(16πG₅))·2πR·R²/4` equals
`1/(4g₄²)` for `g₄² = 16πG₄/R²`. -/
theorem reduced_maxwell_action_normalisation (G5 R : ℝ) (hR : 0 < R) (hG5 : G5 ≠ 0) :
    let G4 : ℝ := G5 / (2 * Real.pi * R)
    let g4sq : ℝ := 16 * Real.pi * G4 / R ^ 2
    1 / (4 * g4sq) = (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) * (R ^ 2 / 4) := by
  intro G4 g4sq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG4 : G4 ≠ 0 := by
    simp only [G4]
    exact div_ne_zero hG5 (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (ne_of_gt hR))
  simp only [g4sq, G4]
  field_simp

/-- The same matching written as an equivalence for `g₄²`: the reduced
Maxwell action has `g₄² = 16πG₄/R²`. -/
theorem gauge_coupling_characterisation (G4 G5 R g4 : ℝ) (hR : 0 < R) (hG5 : G5 ≠ 0)
    (hG4 : G4 = G5 / (2 * Real.pi * R)) (hg4 : 0 < g4) :
    1 / (4 * g4 ^ 2) = (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) * (R ^ 2 / 4)
      ↔ g4 ^ 2 = 16 * Real.pi * G4 / R ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG4ne : G4 ≠ 0 := by
    rw [hG4]
    exact div_ne_zero hG5 (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (ne_of_gt hR))
  have hcoeff : (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) * (R ^ 2 / 4)
      = R ^ 2 / (64 * Real.pi * G4) := by
    rw [hG4]
    field_simp
    ring
  rw [hcoeff]
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith [h]
  · intro h
    rw [h]
    field_simp
    ring

end Action

/-! ## 4. Mode equation, tower masses and the Einstein frame -/

section Tower

variable {d : ℕ}

/-- The d'Alembertian `g^{μν} ∂_μ ∂_ν` in coordinates. -/
noncomputable def boxBase (gInv : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ μ, ∑ ν, (gInv μ ν : ℂ) * pd μ (pd ν f) x

/-- The 5D KK d'Alembertian at `A = 0` in the coframe `(x^μ, θ)`:
`g^{μν} ∂_μ ∂_ν + lam⁻¹ ∂_θ²`. -/
noncomputable def boxKK (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (Φ : (Fin d → ℝ) → ℝ → ℂ) (x : Fin d → ℝ) (θ : ℝ) : ℂ :=
  boxBase gInv (fun y => Φ y θ) x
    + (lam⁻¹ : ℂ) * deriv (fun t => deriv (fun s => Φ x s) t) θ

lemma deriv2_mode (k : ℤ) (θ : ℝ) :
    deriv (fun t => deriv (mode k) t) θ = -((k : ℂ) ^ 2) * mode k θ := by
  have hfun : (fun t => deriv (mode k) t) = fun t => Complex.I * (k : ℂ) * mode k t := by
    funext t
    exact deriv_mode k t
  rw [hfun]
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * mode k t)
      (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * mode k θ)) θ :=
    (hasDerivAt_mode k θ).const_mul (Complex.I * (k : ℂ))
  rw [h2.deriv]
  calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * mode k θ)
      = (Complex.I * Complex.I) * (k : ℂ) ^ 2 * mode k θ := by ring
    _ = -((k : ℂ) ^ 2) * mode k θ := by rw [Complex.I_mul_I]; ring

lemma deriv2_const_mul_mode (c : ℂ) (k : ℤ) (θ : ℝ) :
    deriv (fun t => deriv (fun s => c * mode k s) t) θ
      = -((k : ℂ) ^ 2) * c * mode k θ := by
  have h1 : (fun t => deriv (fun s => c * mode k s) t)
      = fun t => c * (Complex.I * (k : ℂ) * mode k t) := by
    funext t
    exact ((hasDerivAt_mode k t).const_mul c).deriv
  rw [h1]
  have h2 : HasDerivAt (fun t : ℝ => c * (Complex.I * (k : ℂ) * mode k t))
      (c * (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * mode k θ))) θ := by
    have hbase : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * mode k t)
        (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * mode k θ)) θ :=
      (hasDerivAt_mode k θ).const_mul (Complex.I * (k : ℂ))
    exact hbase.const_mul c
  rw [h2.deriv]
  calc c * (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * mode k θ))
      = (Complex.I * Complex.I) * (c * (k : ℂ) ^ 2) * mode k θ := by ring
    _ = -((k : ℂ) ^ 2) * c * mode k θ := by rw [Complex.I_mul_I]; ring

lemma boxBase_const_mul (gInv : Matrix (Fin d) (Fin d) ℝ) {f : (Fin d → ℝ) → ℂ}
    {x : Fin d → ℝ} (c : ℂ) (hf : Differentiable ℝ f)
    (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y)) :
    boxBase gInv (fun y => c * f y) x = c * boxBase gInv f x := by
  simp only [boxBase]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have h1 : pd ν (fun z => c * f z) = fun y => c * pd ν f y := by
    funext y
    exact pd_const_mul ν c (hf y)
  rw [h1]
  rw [pd_const_mul μ c (hpd ν x)]
  ring

/-- The KK mode equation: on `f(x) e^{ikθ}` the 5D operator at `A=0` is
`□̂ = □_g - k²/lam`, with `lam = R²` in the background. -/
theorem boxKK_mode (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y)) :
    boxKK gInv lam (fun y t => f y * mode k t) x θ
      = (boxBase gInv f x - ((k : ℂ) ^ 2 / (lam : ℂ)) * f x) * mode k θ := by
  simp only [boxKK]
  have hx : boxBase gInv (fun y => f y * mode k θ) x = boxBase gInv f x * mode k θ := by
    have h := boxBase_const_mul gInv (x := x) (mode k θ) hf hpd
    have hfun : (fun y => f y * mode k θ) = fun y => mode k θ * f y := by
      funext y; ring
    rw [hfun, h]
    ring
  have hθ : deriv (fun t => deriv (fun s => f x * mode k s) t) θ
      = -((k : ℂ) ^ 2) * f x * mode k θ := by
    have := deriv2_const_mul_mode (f x) k θ
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  rw [hx, hθ]
  ring

/-- Specialisation of the mode equation to `lam = R²` (i.e. `e^{2σ} = R²`):
the 5D operator gives `(□_g - k²/R²)` on the mode `e^{ikθ}`. -/
theorem boxKK_mode_R (gInv : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y)) :
    boxKK gInv (R ^ 2) (fun y t => f y * mode k t) x θ
      = (boxBase gInv f x - ((k : ℂ) ^ 2 / (R : ℂ) ^ 2) * f x) * mode k θ := by
  have h := boxKK_mode (gInv := gInv) (lam := R ^ 2) (k := k) (f := f) (x := x) (θ := θ) hf hpd
  simpa [pow_two] using h

/-- Eigenvalue form of the mode equation: if `□_g f = m_k² f`, then on the
5D mode `f e^{ikθ}` the operator `□̂` is multiplication by `m_k² - k²/R²`. -/
theorem boxKK_mode_eigenvalue (gInv : Matrix (Fin d) (Fin d) ℝ) (R mK : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y))
    (hbase : boxBase gInv f x = (mK ^ 2 : ℂ) * f x) :
    boxKK gInv (R ^ 2) (fun y t => f y * mode k t) x θ
      = (((mK ^ 2 - (k : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) * (f x * mode k θ) := by
  rw [boxKK_mode_R gInv R k hf hpd, hbase]
  push_cast
  ring

/-- Putting the 4D and 5D eigenvalue equations together: if `□_g f = m_k² f`
and the 5D mode `f e^{ikθ}` has `□̂ = m₀²`, then `m_k² = m₀² + k²/R²`. -/
theorem mode_mass_relation (gInv : Matrix (Fin d) (Fin d) ℝ) (R m0 mK : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y))
    (hbase : boxBase gInv f x = (mK ^ 2 : ℂ) * f x)
    (h5 : boxKK gInv (R ^ 2) (fun y t => f y * mode k t) x θ
      = (m0 ^ 2 : ℂ) * (f x * mode k θ))
    (hnonzero : f x * mode k θ ≠ 0) :
    mK ^ 2 = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2 := by
  have h1 := boxKK_mode_eigenvalue (gInv := gInv) (R := R) (mK := mK) (k := k)
    (f := f) (x := x) (θ := θ) hf hpd hbase
  have h2 : (((mK ^ 2 - (k : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) * (f x * mode k θ)
      = ((m0 ^ 2 : ℝ) : ℂ) * (f x * mode k θ) := by
    rw [← h1, h5]
    push_cast
    ring
  have h3 : (((mK ^ 2 - (k : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) = ((m0 ^ 2 : ℝ) : ℂ) :=
    mul_right_cancel₀ hnonzero h2
  have h4 : mK ^ 2 - (k : ℝ) ^ 2 / R ^ 2 = m0 ^ 2 := by
    exact_mod_cast h3
  linarith

/-- The 4D tower mass squared `m_k² = m₀² + k²/R²`. -/
noncomputable def towerMassSq (m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  m0 ^ 2 + ((k : ℝ) / R) ^ 2

/-- The 4D tower mass `m_k = √(m₀² + k²/R²)`. -/
noncomputable def towerMass (m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  Real.sqrt (towerMassSq m0 k R)

lemma towerMassSq_eq (m0 : ℝ) (k : ℤ) (R : ℝ) :
    towerMassSq m0 k R = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2 := by
  simp only [towerMassSq, div_pow]

/-- Proposition 2.5 (tower mass formula): `m_k² = m₀² + k²/R²`, `k ∈ ℤ`. -/
theorem tower_mass_formula (m0 : ℝ) (k : ℤ) (R : ℝ) (hR : 0 < R) :
    towerMass m0 k R ^ 2 = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2 := by
  have hnonneg : 0 ≤ towerMassSq m0 k R := by
    simp only [towerMassSq]
    positivity
  rw [towerMass, Real.sq_sqrt hnonneg]
  exact towerMassSq_eq m0 k R

lemma towerMass_nonneg (m0 : ℝ) (k : ℤ) (R : ℝ) : 0 ≤ towerMass m0 k R :=
  Real.sqrt_nonneg _

/-- For a massless 5D field (`m₀ = 0`), `m_k = |k|/R`. -/
theorem towerMass_zero_mass (k : ℤ) (R : ℝ) (hR : 0 < R) :
    towerMass 0 k R = |(k : ℝ)| / R := by
  simp only [towerMass, towerMassSq, zero_pow two_ne_zero, zero_add, div_pow]
  rw [Real.sqrt_div (sq_nonneg (k : ℝ)), Real.sqrt_sq hR.le, Real.sqrt_sq_eq_abs]

/-- The Einstein-frame radius `R_E = R^{3/2}` (for `d=4`, `n=1`). -/
noncomputable def R_E (R : ℝ) : ℝ := R * Real.sqrt R

lemma R_E_eq_rpow (R : ℝ) (hR : 0 < R) : R_E R = R ^ (3 / 2 : ℝ) := by
  simp only [R_E]
  rw [show (3 / 2 : ℝ) = (3 : ℝ) / 2 by norm_num]
  rw [Real.rpow_div_two_eq_sqrt 3 hR.le]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
  calc R * Real.sqrt R = Real.sqrt R ^ 2 * Real.sqrt R := by rw [hsq]
    _ = Real.sqrt R ^ 3 := by ring

/-- `R_E = e^{σ₀/2} R` with `e^{σ₀} = R`, hence `R_E = R^{3/2}`. -/
lemma einstein_radius (R σ0 : ℝ) (hσ : Real.exp σ0 = R) :
    Real.exp (σ0 / 2) * R = R_E R := by
  rw [R_E]
  have hsqrt : Real.sqrt R = Real.exp (σ0 / 2) := by
    rw [← hσ, ← Real.exp_half σ0]
  rw [hsqrt]
  ring

/-- The Einstein-frame mass for a massless 5D mode: `m_k^{(E)} = |k|/R_E`. -/
theorem einstein_frame_mass (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    Real.exp (-(σ0 / 2)) * (|(k : ℝ)| / R) = |(k : ℝ)| / R_E R := by
  have hsqrt : Real.sqrt R = Real.exp (σ0 / 2) := by
    rw [← hσ, ← Real.exp_half σ0]
  have hexp : Real.exp (-(σ0 / 2)) = (Real.exp (σ0 / 2))⁻¹ := by
    rw [← Real.exp_neg]
  rw [R_E, hsqrt, hexp]
  field_simp [Real.exp_ne_zero]

/-- The Einstein-frame mass in the explicit form `|k|/R^{3/2}`. -/
theorem einstein_frame_mass_rpow (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    Real.exp (-(σ0 / 2)) * (|(k : ℝ)| / R) = |(k : ℝ)| / R ^ (3 / 2 : ℝ) := by
  rw [einstein_frame_mass k R σ0 hR hσ, R_E_eq_rpow R hR]

/-- The Einstein-frame mass of a general KK mode, `m^{(E)} = e^{-σ₀/2} m^{(g)}`. -/
noncomputable def einsteinMass (m0 : ℝ) (k : ℤ) (R σ0 : ℝ) : ℝ :=
  Real.exp (-(σ0 / 2)) * towerMass m0 k R

lemma einsteinMass_sq (m0 : ℝ) (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) :
    einsteinMass m0 k R σ0 ^ 2
      = Real.exp (-σ0) * (m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2) := by
  simp only [einsteinMass]
  rw [mul_pow, tower_mass_formula m0 k R hR]
  have hexp : Real.exp (-(σ0 / 2)) ^ 2 = Real.exp (-σ0) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp]

theorem einsteinMass_zero_mass (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    einsteinMass 0 k R σ0 = |(k : ℝ)| / R_E R := by
  simp only [einsteinMass, towerMass_zero_mass k R hR]
  exact einstein_frame_mass k R σ0 hR hσ

theorem einsteinMass_zero_mass_rpow (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    einsteinMass 0 k R σ0 = |(k : ℝ)| / R ^ (3 / 2 : ℝ) := by
  rw [einsteinMass_zero_mass k R σ0 hR hσ, R_E_eq_rpow R hR]

/-- Background shift `R → R e^{δσ₀}` in the g-frame: `m_k^{(g)} = |k| e^{-δ}/R`. -/
lemma towerMass_shift (k : ℤ) (R δ : ℝ) (hR : 0 < R) :
    |(k : ℝ)| / (R * Real.exp δ) = |(k : ℝ)| * Real.exp (-δ) / R := by
  have hexp : Real.exp (-δ) = (Real.exp δ)⁻¹ := by rw [Real.exp_neg]
  rw [hexp]
  field_simp [Real.exp_ne_zero]

lemma R_E_shift (R δ : ℝ) (hR : 0 < R) :
    R_E (R * Real.exp δ) = R_E R * Real.exp (3 * δ / 2) := by
  simp only [R_E]
  have hsqrt : Real.sqrt (R * Real.exp δ) = Real.sqrt R * Real.exp (δ / 2) := by
    rw [Real.sqrt_mul hR.le]
    congr 1
    rw [← Real.exp_half δ]
  rw [hsqrt]
  have hexp : Real.exp δ * Real.exp (δ / 2) = Real.exp (3 * δ / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc R * Real.exp δ * (Real.sqrt R * Real.exp (δ / 2))
      = R * Real.sqrt R * (Real.exp δ * Real.exp (δ / 2)) := by ring
    _ = R * Real.sqrt R * Real.exp (3 * δ / 2) := by rw [hexp]

/-- Background shift in the Einstein frame:
`m_k^{(E)} = |k| e^{-3δ/2}/(R √R)`. -/
lemma einsteinMass_shift (k : ℤ) (R δ : ℝ) (hR : 0 < R) :
    |(k : ℝ)| / R_E (R * Real.exp δ)
      = |(k : ℝ)| * Real.exp (-(3 * δ / 2)) / (R * Real.sqrt R) := by
  rw [R_E_shift R δ hR]
  have hexp : Real.exp (-(3 * δ / 2)) = (Real.exp (3 * δ / 2))⁻¹ := by rw [Real.exp_neg]
  rw [hexp, R_E]
  field_simp [Real.exp_ne_zero, ne_of_gt (Real.sqrt_pos.mpr hR), ne_of_gt hR]

/-- Background shift in the Einstein frame:
`m_k^{(E)} = |k| e^{-3δ/2}/R^{3/2}`. -/
lemma einsteinMass_shift_rpow (k : ℤ) (R δ : ℝ) (hR : 0 < R) :
    |(k : ℝ)| / R_E (R * Real.exp δ)
      = |(k : ℝ)| * Real.exp (-(3 * δ / 2)) / R ^ (3 / 2 : ℝ) := by
  rw [einsteinMass_shift k R δ hR]
  have hsqrt : R * Real.sqrt R = R ^ (3 / 2 : ℝ) := by
    rw [← R_E_eq_rpow R hR]
    rfl
  rw [hsqrt]

end Tower

/-! ## 5. BPS / null bound -/

section BPS

/-- Four-dimensional invariant mass squared `m_k² = E₅² - |p⃗₄|²`. -/
noncomputable def fourDMassSq (E5 : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  E5 ^ 2 - ∑ i : Fin 3, p i ^ 2

/-- 5D null bound: a massless 5D mode with momentum `p_θ` along the circle has
`E₅ ≥ |p_θ|/R`. -/
theorem null_bound (E5 : ℝ) (p : Fin 3 → ℝ) (pθ R : ℝ) (hR : 0 < R) (hE : 0 ≤ E5)
    (hmassless : E5 ^ 2 = (∑ i : Fin 3, p i ^ 2) + pθ ^ 2 / R ^ 2) :
    |pθ| / R ≤ E5 := by
  have hsum : 0 ≤ ∑ i : Fin 3, p i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : (|pθ| / R) ^ 2 ≤ E5 ^ 2 := by
    have hdiv : (|pθ| / R) ^ 2 = pθ ^ 2 / R ^ 2 := by
      rw [div_pow, sq_abs]
    rw [hdiv, hmassless]
    linarith
  have hnonneg : 0 ≤ |pθ| / R := by positivity
  nlinarith [sq_nonneg (E5 - |pθ| / R), hsq, hE, hnonneg]

/-- Proposition 2.6 (BPS / null bound): the KK tower mass is `|k|/R`, so the
tower saturates the 5D null bound `m_k = |q_k|/R` with `q_k = k`. -/
theorem bps_mass (k : ℤ) (E5 : ℝ) (p : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R)
    (hmassless : E5 ^ 2 = (∑ i : Fin 3, p i ^ 2) + (k : ℝ) ^ 2 / R ^ 2) :
    fourDMassSq E5 p = ((k : ℝ) / R) ^ 2 ∧
      Real.sqrt (fourDMassSq E5 p) = |(k : ℝ)| / R := by
  have hfour : fourDMassSq E5 p = ((k : ℝ) / R) ^ 2 := by
    simp only [fourDMassSq]
    rw [hmassless]
    ring
  constructor
  · exact hfour
  · rw [hfour, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hR]

/-- The BPS relation written with the integer KK charge `q_k = k`. -/
theorem bps_mass_eq_charge (k : ℤ) (E5 : ℝ) (p : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R)
    (hmassless : E5 ^ 2 = (∑ i : Fin 3, p i ^ 2) + (k : ℝ) ^ 2 / R ^ 2) :
    Real.sqrt (fourDMassSq E5 p) = |(kkCharge k : ℝ)| / R := by
  rw [(bps_mass k E5 p R hR hmassless).2]
  simp only [kkCharge]

/-- Saturation at rest: the mode `E₅ = |k|/R`, `p⃗₄ = 0` saturates the bound. -/
theorem bps_null_bound_saturated (k : ℤ) (R : ℝ) (hR : 0 < R) :
    let E5 : ℝ := |(k : ℝ)| / R
    E5 ^ 2 = (∑ i : Fin 3, (0 : ℝ) ^ 2) + (k : ℝ) ^ 2 / R ^ 2 ∧
      |(k : ℝ)| / R ≤ E5 := by
  intro E5
  constructor
  · simp only [E5, div_pow, sq_abs]
    ring
  · simp only [E5]
    exact le_rfl

end BPS

end KKSpectrum

#print axioms KKSpectrum.sqrt_abs_det_kkMetric_eq_R
#print axioms KKSpectrum.charge_quantisation
#print axioms KKSpectrum.momentumOp_mode
#print axioms KKSpectrum.gauge_covariant
#print axioms KKSpectrum.G4_relation
#print axioms KKSpectrum.reduced_maxwell_action_normalisation
#print axioms KKSpectrum.gauge_coupling_characterisation
#print axioms KKSpectrum.boxKK_mode
#print axioms KKSpectrum.boxKK_mode_R
#print axioms KKSpectrum.boxKK_mode_eigenvalue
#print axioms KKSpectrum.mode_mass_relation
#print axioms KKSpectrum.tower_mass_formula
#print axioms KKSpectrum.towerMass_zero_mass
#print axioms KKSpectrum.R_E_eq_rpow
#print axioms KKSpectrum.einstein_radius
#print axioms KKSpectrum.einstein_frame_mass
#print axioms KKSpectrum.einstein_frame_mass_rpow
#print axioms KKSpectrum.einsteinMass_sq
#print axioms KKSpectrum.einsteinMass_zero_mass
#print axioms KKSpectrum.einsteinMass_zero_mass_rpow
#print axioms KKSpectrum.towerMass_shift
#print axioms KKSpectrum.einsteinMass_shift
#print axioms KKSpectrum.einsteinMass_shift_rpow
#print axioms KKSpectrum.null_bound
#print axioms KKSpectrum.bps_mass
#print axioms KKSpectrum.bps_mass_eq_charge
#print axioms KKSpectrum.bps_null_bound_saturated
