# REPORT — member m7, swarm smxvng0hs (board direction d5: elementary KK spectrum / Props 2.4–2.6)

## Deliverable and rebuild

* File: `KKSpectrum.lean` (self-contained; `import Mathlib` only).
* Rebuild command (run from this member directory):
  ```
  LEAN_PATH="$PWD:$LEAN_PATH" lean KKSpectrum.lean
  ```
  Exit status: `0` (Lean 4.33.1, prebuilt Mathlib on `LEAN_PATH`).
* No `sorry`, `admit`, `native_decide`, or `axiom` occurs in `KKSpectrum.lean`.
* Every `#print axioms` line printed by the file is contained in
  `[propext, Classical.choice, Quot.sound]` (verbatim transcript below).
* `lean_output.txt` is the captured output of the rebuild command.

## Scope and mapping to the paper / note

The file formalises paper §2 Propositions 2.4–2.6 (equivalently note
`results/kk-classical-reduction.md` §2, Propositions 2.1–2.3), together with the
finite-dimensional KK-metric algebra behind them:

| paper / note statement | Lean declarations |
|---|---|
| n=1 KK metric, coframe shear, determinant, inverse, volume factor `√|ĝ| = R√|g|` | `kkMetric`, `coframe`, `coframeInv`, `diagMetric`, `kkMetricInv`, `kkMetric_eq`, `det_kkMetric`, `kkMetric_mul_inv`, `sqrt_abs_det_kkMetric`, `sqrt_abs_det_kkMetric_eq_R`, `kkMetric_zero`, `kkMetricInv_zero`, `kkMetricInv_zero_apply_fiber`, `kkMetricInv_zero_apply_base` |
| Prop. 2.4: mode expansion, `q_k = k ∈ ℤ`, momentum eigenvalue | `mode`, `kkCharge`, `momentumOp`, `mode_periodic`, `deriv_mode`, `momentum_eigenvalue`, `periodic_mode_iff_int`, `charge_quantisation`, `momentumOp_mode` |
| Prop. 2.4: `D_μ = ∂_μ − i k A_μ` and its gauge covariance | `pd`, `pdReal`, `covD`, `gauge_covariant` |
| Prop. 2.4: reduced 4D Maxwell action, `G₄ = G₅/(2πR)`, `g₄² = 16πG₄/R²` | `G4_relation`, `reduced_maxwell_action_normalisation`, `gauge_coupling_characterisation` |
| Prop. 2.5: `□̂` on a KK mode, `m_k² = m₀² + k²/R²` | `boxBase`, `boxKK`, `deriv2_mode`, `boxKK_mode`, `boxKK_mode_R`, `boxKK_mode_eigenvalue`, `mode_mass_relation`, `towerMassSq`, `towerMass`, `tower_mass_formula`, `towerMass_zero_mass` |
| Prop. 2.5: Einstein frame `g̃ = e^σ g = R g`, `R_E = R^{3/2}`, `m_k^(E) = |k|/R_E` | `R_E`, `R_E_eq_rpow`, `einstein_radius`, `einstein_frame_mass`, `einstein_frame_mass_rpow`, `einsteinMass`, `einsteinMass_sq`, `einsteinMass_zero_mass`, `einsteinMass_zero_mass_rpow`; background-shift forms `towerMass_shift`, `einsteinMass_shift`, `einsteinMass_shift_rpow` |
| Prop. 2.6: BPS / 5D null bound `E₅ ≥ |p_θ|/R`, `m_k = |q_k|/R`, saturation | `fourDMassSq`, `null_bound`, `bps_mass`, `bps_mass_eq_charge`, `bps_null_bound_saturated` |

## Definitions introduced (Mathlib has no KK metric / manifold Laplacian)

* `kkMetric g lam A : Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ` is
  the matrix of `g_{μν} dx^μ dx^ν + lam (dz + A_μ dx^μ)^2` in the coordinate
  order `(x^μ, z)`, with `Sum.inl μ` the base index and `Sum.inr 0` the fibre
  index `z`: entries `g_{μν} + lam A_μ A_ν`, `lam A_μ`, `lam A_ν`, `lam`.
* `coframe`/`coframeInv` are the shear matrices `(dx, θ=dz+A dx)` and its
  inverse; `diagMetric g lam` is `diag(g, lam)` in the coframe; `kkMetricInv`
  is `C⁻¹ diag(g⁻¹, lam⁻¹) C⁻ᵀ`.
* `mode k θ = exp(I k θ)`, `kkCharge k = k`, `momentumOp Φ = -I ∂_θ Φ`.
* `pd μ f x = fderiv ℝ f x (Pi.single μ 1)` and `pdReal` its real-valued
  version; `covD k A μ f x = ∂_μ f(x) − i k A_μ(x) f(x)`.
* `boxBase gInv f x = ∑_{μν} g^{μν} ∂_μ ∂_ν f(x)` and
  `boxKK gInv lam Φ x θ = boxBase gInv (Φ · θ) x + lam⁻¹ ∂_θ² Φ(x,θ)`.
* `towerMassSq m0 k R = m0² + (k/R)²`, `towerMass = √(towerMassSq)`,
  `R_E R = R √R`, `einsteinMass m0 k R σ0 = e^{−σ0/2} towerMass m0 k R`,
  `fourDMassSq E5 p = E5² − ∑_{i=1}^3 p_i²`.

## Exact statements proved

### 1. KK metric algebra and volume factor

```lean
def kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    Matrix (Sum (Fin d) (Fin 1)) (Sum (Fin d) (Fin 1)) ℝ

lemma kkMetric_eq (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    kkMetric g lam A = (coframe A)ᵀ * diagMetric g lam * coframe A

lemma det_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ) :
    (kkMetric g lam A).det = g.det * lam

lemma kkMetric_mul_inv (g gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (A : Fin d → ℝ)
    (hg : g * gInv = 1) (hlam : lam ≠ 0) :
    kkMetric g lam A * kkMetricInv gInv lam A = 1

lemma sqrt_abs_det_kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (ε σ : ℝ) (A : Fin d → ℝ)
    (hε : |ε| = 1) :
    Real.sqrt |(kkMetric g (ε * Real.exp (2 * σ)) A).det|
      = Real.exp σ * Real.sqrt |g.det|

lemma sqrt_abs_det_kkMetric_eq_R (g : Matrix (Fin d) (Fin d) ℝ) (ε σ R : ℝ) (A : Fin d → ℝ)
    (hε : |ε| = 1) (hσ : Real.exp σ = R) :
    Real.sqrt |(kkMetric g (ε * Real.exp (2 * σ)) A).det| = R * Real.sqrt |g.det|

lemma kkMetric_zero (g : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    kkMetric g lam 0 = diagMetric g lam

lemma kkMetricInv_zero (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    kkMetricInv gInv lam 0 = diagMetric gInv lam⁻¹

lemma kkMetricInv_zero_apply_fiber (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (i j : Fin 1) :
    kkMetricInv gInv lam 0 (Sum.inr i) (Sum.inr j) = lam⁻¹

lemma kkMetricInv_zero_apply_base (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (μ ν : Fin d) :
    kkMetricInv gInv lam 0 (Sum.inl μ) (Sum.inl ν) = gInv μ ν
```

### 2. Proposition 2.4 — modes, charge quantisation, gauge covariance, Maxwell coupling

```lean
noncomputable def mode (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

def kkCharge (k : ℤ) : ℤ := k

noncomputable def momentumOp (Φ : ℝ → ℂ) : ℝ → ℂ :=
  fun θ => -Complex.I * deriv Φ θ

lemma mode_periodic (k : ℤ) : Function.Periodic (mode k) (2 * Real.pi)

lemma deriv_mode (k : ℤ) (θ : ℝ) :
    deriv (mode k) θ = Complex.I * (k : ℂ) * mode k θ

lemma momentum_eigenvalue (k : ℤ) (θ : ℝ) :
    (-Complex.I) * deriv (mode k) θ = (k : ℂ) * mode k θ

lemma periodic_mode_iff_int (α : ℝ) :
    Function.Periodic (fun θ : ℝ => Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ)))
        (2 * Real.pi)
      ↔ ∃ k : ℤ, α = k

theorem charge_quantisation (α : ℝ) :
    Function.Periodic (fun θ : ℝ => Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ)))
        (2 * Real.pi)
      ↔ ∃ k : ℤ, α = (kkCharge k : ℝ)

theorem momentumOp_mode (k : ℤ) :
    momentumOp (mode k) = fun θ => (kkCharge k : ℂ) * mode k θ

lemma gauge_covariant (k : ℤ) (A : Fin d → (Fin d → ℝ) → ℝ) (μ : Fin d)
    {lam : (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hlam : DifferentiableAt ℝ lam x) (hf : DifferentiableAt ℝ f x) :
    let A' : Fin d → (Fin d → ℝ) → ℝ := fun ν y => A ν y + pdReal ν lam y
    let f' : (Fin d → ℝ) → ℂ := fun y => Complex.exp (Complex.I * (k : ℂ) * (lam y : ℂ)) * f y
    covD k A' μ f' x
      = Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) * covD k A μ f x

theorem G4_relation (G4 G5 R : ℝ) (hR : 0 < R) (hG5 : G5 ≠ 0) :
    (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) = 1 / (16 * Real.pi * G4)
      ↔ G4 = G5 / (2 * Real.pi * R)

theorem reduced_maxwell_action_normalisation (G5 R : ℝ) (hR : 0 < R) (hG5 : G5 ≠ 0) :
    let G4 : ℝ := G5 / (2 * Real.pi * R)
    let g4sq : ℝ := 16 * Real.pi * G4 / R ^ 2
    1 / (4 * g4sq) = (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) * (R ^ 2 / 4)

theorem gauge_coupling_characterisation (G4 G5 R g4 : ℝ) (hR : 0 < R) (hG5 : G5 ≠ 0)
    (hG4 : G4 = G5 / (2 * Real.pi * R)) (hg4 : 0 < g4) :
    1 / (4 * g4 ^ 2) = (1 / (16 * Real.pi * G5)) * (2 * Real.pi * R) * (R ^ 2 / 4)
      ↔ g4 ^ 2 = 16 * Real.pi * G4 / R ^ 2
```

### 3. Proposition 2.5 — mode equation, tower mass, Einstein frame

```lean
noncomputable def boxBase (gInv : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ μ, ∑ ν, (gInv μ ν : ℂ) * pd μ (pd ν f) x

noncomputable def boxKK (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (Φ : (Fin d → ℝ) → ℝ → ℂ) (x : Fin d → ℝ) (θ : ℝ) : ℂ :=
  boxBase gInv (fun y => Φ y θ) x
    + (lam⁻¹ : ℂ) * deriv (fun t => deriv (fun s => Φ x s) t) θ

theorem boxKK_mode (gInv : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y)) :
    boxKK gInv lam (fun y t => f y * mode k t) x θ
      = (boxBase gInv f x - ((k : ℂ) ^ 2 / (lam : ℂ)) * f x) * mode k θ

theorem boxKK_mode_R (gInv : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y)) :
    boxKK gInv (R ^ 2) (fun y t => f y * mode k t) x θ
      = (boxBase gInv f x - ((k : ℂ) ^ 2 / (R : ℂ) ^ 2) * f x) * mode k θ

theorem boxKK_mode_eigenvalue (gInv : Matrix (Fin d) (Fin d) ℝ) (R mK : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y))
    (hbase : boxBase gInv f x = (mK ^ 2 : ℂ) * f x) :
    boxKK gInv (R ^ 2) (fun y t => f y * mode k t) x θ
      = (((mK ^ 2 - (k : ℝ) ^ 2 / R ^ 2 : ℝ)) : ℂ) * (f x * mode k θ)

theorem mode_mass_relation (gInv : Matrix (Fin d) (Fin d) ℝ) (R m0 mK : ℝ) (k : ℤ)
    {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} {θ : ℝ}
    (hf : Differentiable ℝ f) (hpd : ∀ ν, Differentiable ℝ (fun y => pd ν f y))
    (hbase : boxBase gInv f x = (mK ^ 2 : ℂ) * f x)
    (h5 : boxKK gInv (R ^ 2) (fun y t => f y * mode k t) x θ
      = (m0 ^ 2 : ℂ) * (f x * mode k θ))
    (hnonzero : f x * mode k θ ≠ 0) :
    mK ^ 2 = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2

noncomputable def towerMassSq (m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  m0 ^ 2 + ((k : ℝ) / R) ^ 2

noncomputable def towerMass (m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  Real.sqrt (towerMassSq m0 k R)

theorem tower_mass_formula (m0 : ℝ) (k : ℤ) (R : ℝ) (hR : 0 < R) :
    towerMass m0 k R ^ 2 = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2

theorem towerMass_zero_mass (k : ℤ) (R : ℝ) (hR : 0 < R) :
    towerMass 0 k R = |(k : ℝ)| / R

noncomputable def R_E (R : ℝ) : ℝ := R * Real.sqrt R

lemma R_E_eq_rpow (R : ℝ) (hR : 0 < R) : R_E R = R ^ (3 / 2 : ℝ)

lemma einstein_radius (R σ0 : ℝ) (hσ : Real.exp σ0 = R) :
    Real.exp (σ0 / 2) * R = R_E R

theorem einstein_frame_mass (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    Real.exp (-(σ0 / 2)) * (|(k : ℝ)| / R) = |(k : ℝ)| / R_E R

theorem einstein_frame_mass_rpow (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    Real.exp (-(σ0 / 2)) * (|(k : ℝ)| / R) = |(k : ℝ)| / R ^ (3 / 2 : ℝ)

noncomputable def einsteinMass (m0 : ℝ) (k : ℤ) (R σ0 : ℝ) : ℝ :=
  Real.exp (-(σ0 / 2)) * towerMass m0 k R

lemma einsteinMass_sq (m0 : ℝ) (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) :
    einsteinMass m0 k R σ0 ^ 2
      = Real.exp (-σ0) * (m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2)

theorem einsteinMass_zero_mass (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    einsteinMass 0 k R σ0 = |(k : ℝ)| / R_E R

theorem einsteinMass_zero_mass_rpow (k : ℤ) (R σ0 : ℝ) (hR : 0 < R) (hσ : Real.exp σ0 = R) :
    einsteinMass 0 k R σ0 = |(k : ℝ)| / R ^ (3 / 2 : ℝ)

lemma towerMass_shift (k : ℤ) (R δ : ℝ) (hR : 0 < R) :
    |(k : ℝ)| / (R * Real.exp δ) = |(k : ℝ)| * Real.exp (-δ) / R

lemma einsteinMass_shift (k : ℤ) (R δ : ℝ) (hR : 0 < R) :
    |(k : ℝ)| / R_E (R * Real.exp δ)
      = |(k : ℝ)| * Real.exp (-(3 * δ / 2)) / (R * Real.sqrt R)

lemma einsteinMass_shift_rpow (k : ℤ) (R δ : ℝ) (hR : 0 < R) :
    |(k : ℝ)| / R_E (R * Real.exp δ)
      = |(k : ℝ)| * Real.exp (-(3 * δ / 2)) / R ^ (3 / 2 : ℝ)
```

### 4. Proposition 2.6 — BPS / null bound

```lean
noncomputable def fourDMassSq (E5 : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  E5 ^ 2 - ∑ i : Fin 3, p i ^ 2

theorem null_bound (E5 : ℝ) (p : Fin 3 → ℝ) (pθ R : ℝ) (hR : 0 < R) (hE : 0 ≤ E5)
    (hmassless : E5 ^ 2 = (∑ i : Fin 3, p i ^ 2) + pθ ^ 2 / R ^ 2) :
    |pθ| / R ≤ E5

theorem bps_mass (k : ℤ) (E5 : ℝ) (p : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R)
    (hmassless : E5 ^ 2 = (∑ i : Fin 3, p i ^ 2) + (k : ℝ) ^ 2 / R ^ 2) :
    fourDMassSq E5 p = ((k : ℝ) / R) ^ 2 ∧
      Real.sqrt (fourDMassSq E5 p) = |(k : ℝ)| / R

theorem bps_mass_eq_charge (k : ℤ) (E5 : ℝ) (p : Fin 3 → ℝ) (R : ℝ) (hR : 0 < R)
    (hmassless : E5 ^ 2 = (∑ i : Fin 3, p i ^ 2) + (k : ℝ) ^ 2 / R ^ 2) :
    Real.sqrt (fourDMassSq E5 p) = |(kkCharge k : ℝ)| / R

theorem bps_null_bound_saturated (k : ℤ) (R : ℝ) (hR : 0 < R) :
    let E5 : ℝ := |(k : ℝ)| / R
    E5 ^ 2 = (∑ i : Fin 3, (0 : ℝ) ^ 2) + (k : ℝ) ^ 2 / R ^ 2 ∧
      |(k : ℝ)| / R ≤ E5
```

## Conventions and caveats

* Signature is not assumed in the matrix/determinant algebra; `ε = ±1`
  (`|ε| = 1`) is used only in the volume factor. `e^{σ₀} = R` is the
  background convention of note §2 (`R` is the physical `g`-frame radius).
* The mode equation is formalised at the level of the coordinate d'Alembertian
  `boxBase gInv = g^{μν} ∂_μ ∂_ν` on `(Fin d → ℝ) → ℂ` and the circle
  derivative `∂_θ` on `(Fin d → ℝ) → ℝ → ℂ`; this is exactly the note's
  equation `□̂ Φ = (□_g − R⁻² k²) Φ` at `A = 0` in the coframe `(x^μ, θ)`.
  Differentiability hypotheses (`Differentiable ℝ f`, and differentiability of
  its first partial derivatives) are explicit.
* The Fourier expansion of an arbitrary periodic field is not proved here; what
  is proved is that single-valued plane-wave modes on the circle are exactly
  the integer-frequency modes (`periodic_mode_iff_int`, `charge_quantisation`),
  with `p_θ = −i∂_θ` eigenvalue `k = q_k`. (The L² Fourier-basis direction is
  covered separately by member m4.)
* The curvature identities Lemma 2.1/Theorem 2.2 and the Weyl rescaling
  Theorem 2.3 are not in this direction (covered by d2/m2 and d4/m8).
  No zeta-regularised sums or eta modularity are proved here (d3/m3, d6/m6).

## Axiom transcript (verbatim from `lean_output.txt`)

```
'KKSpectrum.sqrt_abs_det_kkMetric_eq_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.charge_quantisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.momentumOp_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.gauge_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.G4_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.reduced_maxwell_action_normalisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.gauge_coupling_characterisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.boxKK_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.boxKK_mode_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.boxKK_mode_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.mode_mass_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.tower_mass_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.towerMass_zero_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.R_E_eq_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einstein_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einstein_frame_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einstein_frame_mass_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einsteinMass_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einsteinMass_zero_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einsteinMass_zero_mass_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.towerMass_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einsteinMass_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.einsteinMass_shift_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.null_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.bps_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.bps_mass_eq_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'KKSpectrum.bps_null_bound_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
```
