# Report — swarm `smxvng0hs`, member m6

## Direction

**d6: thermal circle / Dedekind eta / T-duality / timelike circle** (paper §2.3, Props. 2.10–2.12
and the algebraic part of Thm. 2.9; note §3 Props. 3.4–3.5 and Thm. 3.3, plus Prop. 4.1's
spectral/ghost/Wick consequences).

The Ricci identities Lemma 2.1 / Theorem 2.2 and the Weyl rescaling Theorem 2.3 are left to the
directions that own them (d2/d4).  In `Timelike.lean` the curvature sign (4.1) is used only through
the coefficient `maxwellCoeff ε = -ε/4`.

All files are standalone (`import Mathlib` only), compile with `lean File.lean` (exit 0), and contain
no `sorry`, `admit`, `native_decide`, or `axiom`.

## Files

* `TowerPartition.lean` — Prop. 2.10 / note Prop. 3.4: KK tower partition function, Dedekind eta
  identity, exact modular high-temperature form, asymptotic (3.7).
* `Tdual.lean` — Prop. 2.11 / note Prop. 3.5: circle mass formula and T-duality; `SL(2,ℤ)`
  invariance of the KK mass on `T²`; unimodular positive-definite metric parametrisation; trace
  metric identity (3.9); Möbius invariance and induced action on `τ`.
* `Timelike.lean` — Prop. 2.12 / note Prop. 4.1: mode `e^{ikθ}`, Laplacian eigenvalue, tower mass
  `m_k² = m₀² + ε k²/R²`, tachyon for `ε = −1`, Maxwell sign `−ε/4`, Wick rotation identities.
* `ThermalCircle.lean` — algebraic part of Thm. 2.9 / note Thm. 3.3: `C_D`, Stefan–Boltzmann
  `F/V = C_D T^D`, `log Z/V`, and thermal–spatial symmetry `βF(β,L) = LF(L,β)` for the
  Poisson-resummed two-circle effective action.
* `KKsection2OneLoop.lean` — all four modules concatenated into one standalone file (also
  compiles with `lean` exit 0); convenient if a single file is preferred.

## Definitions introduced

* `KK.qPochInv (q : ℝ) : ℝ := ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹`.
* `KK.etaI (y : ℝ) : ℝ := Real.exp (-π*y/12) / qPochInv (Real.exp (-2*π*y))` — Dedekind eta on
  the imaginary axis, proved equal to Mathlib's `ModularForm.eta (I*y)` (`ofReal_etaI`).
* `KK.Ztower (β R : ℝ) : ℝ := (qPochInv (Real.exp (-(β/R)))) ^ 2`.
  (The `k = 0` factor of the paper's `∏_{k∈ℤ}` is divergent; the product is taken over `k ≠ 0`
  and written explicitly in `Ztower_eq_int_prod`.)
* `KK.m2Winding`, `KK.gammaBar`, `KK.gammaBarInv`, `KK.dgammaBar`, `KK.tauMetric`.
* `KK.kkMassSq (ε m0 : ℝ) (k : ℤ) (R : ℝ) := m0^2 + ε*((k:ℝ)/R)^2`.
* `KK.circleMode k θ := Complex.exp (I * k * θ)`.
* `KK.realZeta (s : ℝ) := (riemannZeta (s : ℂ)).re`, `KK.casimirCoeff`,
  `KK.thermalFreeEnergyDensity`, `KK.thermalLogZOverV`, `KK.epstein2`, `KK.twoCircleGamma`,
  `KK.twoCircleFreeEnergy`.

## Exact statements proved

### `TowerPartition.lean`

```lean
noncomputable def qPochInv (q : ℝ) : ℝ := ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹
noncomputable def etaI (y : ℝ) : ℝ := Real.exp (-π * y / 12) / qPochInv (Real.exp (-2 * π * y))
noncomputable def Ztower (β R : ℝ) : ℝ := (qPochInv (Real.exp (-(β / R)))) ^ 2

lemma Ztower_eq_int_prod (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R = ∏' k : ℤ, if k = 0 then 1
      else (1 - (Real.exp (-(β / R))) ^ k.natAbs)⁻¹

lemma Ztower_eq_int_prod' (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R = ∏' k : ℤ, if k = 0 then 1
      else (1 - Real.exp (-(β / R) * (k.natAbs : ℝ)))⁻¹

lemma ofReal_etaI {y : ℝ} (hy : 0 < y) :
    (etaI y : ℂ) = ModularForm.eta (Complex.I * (y : ℂ))

lemma eta_imaginary_modular (y : ℝ) (hy : 0 < y) :
    ModularForm.eta (Complex.I * (y : ℂ)) =
      (Real.sqrt (1 / y) : ℂ) * ModularForm.eta (Complex.I * ((1 / y : ℝ) : ℂ))

lemma etaI_modular (y : ℝ) (hy : 0 < y) :
    etaI y = Real.sqrt (1 / y) * etaI (1 / y)

lemma Ztower_eq_etaI (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R = Real.exp (-β / (12 * R)) / (etaI (β / (2 * π * R))) ^ 2

theorem Ztower_eq_eta_complex (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    (Ztower β R : ℂ) =
      Complex.exp (-(β : ℂ) / (12 * (R : ℂ))) /
        (ModularForm.eta (Complex.I * ((β / (2 * π * R) : ℝ) : ℂ))) ^ 2

lemma Ztower_eq_high_temp (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Ztower β R = (β / (2 * π * R)) *
      Real.exp (π ^ 2 * R / (3 * β) - β / (12 * R)) *
      (qPochInv (Real.exp (-4 * π ^ 2 * R / β))) ^ 2

lemma Ztower_log_eq (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    Real.log (Ztower β R) =
      Real.log (β / (2 * π * R)) + (π ^ 2 * R / (3 * β) - β / (12 * R))
        + 2 * Real.log (qPochInv (Real.exp (-4 * π ^ 2 * R / β)))

theorem Ztower_log_asymptotic (R : ℝ) (hR : 0 < R) :
    (fun β : ℝ => Real.log (Ztower β R) -
        (π ^ 2 * R / (3 * β) - β / (12 * R) + Real.log (β / (2 * π * R))))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun β : ℝ => Real.exp (-4 * π ^ 2 * R / β))
```

Auxiliary log estimates: `log_qPochInv_eq`, `log_qPochInv_nonneg`,
`log_qPochInv_exp_neg_le (x : ℝ) (hx : 0 < x) :
  Real.log (qPochInv (Real.exp (-x))) ≤ Real.exp (-x) / (1 - Real.exp (-x)) ^ 2`.

### `Tdual.lean`

```lean
noncomputable def m2Winding (R α' : ℝ) (k w : ℤ) : ℝ :=
  (k : ℝ) ^ 2 / R ^ 2 + (w : ℝ) ^ 2 * R ^ 2 / α' ^ 2

theorem m2Winding_tdual (R α' : ℝ) (hR : 0 < R) (hα' : 0 < α') (k w : ℤ) :
    m2Winding (α' / R) α' w k = m2Winding R α' k w

theorem sl2_mass_invariant (M γ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ)
    (hM : M.det = 1) :
    (Mᵀ *ᵥ n) ⬝ᵥ ((Mᵀ * γ * M)⁻¹ *ᵥ (Mᵀ *ᵥ n)) = n ⬝ᵥ (γ⁻¹ *ᵥ n)

theorem sl2Z_mass_invariant (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1)
    (γ : Matrix (Fin 2) (Fin 2) ℝ) (n : Fin 2 → ℝ) :
    let MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (fun z : ℤ => (z : ℝ))
    (MRᵀ *ᵥ n) ⬝ᵥ ((MRᵀ * γ * MR)⁻¹ *ᵥ (MRᵀ *ᵥ n)) = n ⬝ᵥ (γ⁻¹ *ᵥ n)

noncomputable def gammaBar (τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / τ₂, τ₁ / τ₂; τ₁ / τ₂, (τ₁ ^ 2 + τ₂ ^ 2) / τ₂]

lemma gammaBar_det (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) : (gammaBar τ₁ τ₂).det = 1
lemma gammaBar_symm (τ₁ τ₂ : ℝ) : (gammaBar τ₁ τ₂)ᵀ = gammaBar τ₁ τ₂
lemma gammaBar_inv (τ₁ τ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) : (gammaBar τ₁ τ₂)⁻¹ = gammaBarInv τ₁ τ₂
lemma gammaBar_dotProduct_pos (τ₁ τ₂ : ℝ) (hτ₂ : 0 < τ₂) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (gammaBar τ₁ τ₂ *ᵥ x)

lemma gammaBar_param (γ : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : γᵀ = γ) (hdet : γ.det = 1) (ha : 0 < γ 0 0) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₂ ∧ γ = gammaBar τ₁ τ₂

lemma gammaBar_param_of_posdef (γ : Matrix (Fin 2) (Fin 2) ℝ) (hsymm : γᵀ = γ)
    (hdet : γ.det = 1) (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (γ *ᵥ x)) :
    ∃ τ₁ τ₂ : ℝ, 0 < τ₂ ∧ γ = gammaBar τ₁ τ₂

lemma gammaBar_injective {τ₁ τ₂ σ₁ σ₂ : ℝ} (hτ₂ : 0 < τ₂) (hσ₂ : 0 < σ₂)
    (h : gammaBar τ₁ τ₂ = gammaBar σ₁ σ₂) : τ₁ = σ₁ ∧ τ₂ = σ₂

theorem trace_metric_gammaBar (τ₁ τ₂ dτ₁ dτ₂ : ℝ) (hτ₂ : τ₂ ≠ 0) :
    (1 / 4) * Matrix.trace ((gammaBar τ₁ τ₂)⁻¹ * dgammaBar τ₁ τ₂ dτ₁ dτ₂ *
        (gammaBar τ₁ τ₂)⁻¹ * dgammaBar τ₁ τ₂ dτ₁ dτ₂)
      = (dτ₁ ^ 2 + dτ₂ ^ 2) / (2 * τ₂ ^ 2)

noncomputable def tauMetric (τ v : ℂ) : ℝ := ‖v‖ ^ 2 / (2 * τ.im ^ 2)

lemma tauMetric_eq_real (τ₁ τ₂ dτ₁ dτ₂ : ℝ) :
    tauMetric (τ₁ + τ₂ * I) (dτ₁ + dτ₂ * I) =
      (dτ₁ ^ 2 + dτ₂ ^ 2) / (2 * τ₂ ^ 2)

theorem tauMetric_moebius_invariant (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (τ v : ℂ) (hτ : τ.im ≠ 0) (hden : c * τ + d ≠ 0) :
    tauMetric ((a * τ + b) / (c * τ + d)) ((1 / (c * τ + d) ^ 2) * v) = tauMetric τ v

theorem gammaBar_SL2_action (a b c d τ₁ τ₂ : ℝ) (hdet : a * d - b * c = 1)
    (hτ₂ : τ₂ ≠ 0) (hden : c * (τ₁ + τ₂ * Complex.I) + a ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    let τ : ℂ := τ₁ + τ₂ * Complex.I
    let τ' : ℂ := (d * τ + b) / (c * τ + a)
    Mᵀ * gammaBar τ₁ τ₂ * M = gammaBar τ'.re τ'.im
```

(With `M = !![a,b;c,d]` the induced action is `τ ↦ (dτ+b)/(cτ+a)`; the paper's
`τ ↦ (aτ+b)/(cτ+d)` is the same family with `M` replaced by `!![d,b;c,a]`.)

### `Timelike.lean`

```lean
noncomputable def kkMassSq (ε m0 : ℝ) (k : ℤ) (R : ℝ) : ℝ :=
  m0 ^ 2 + ε * ((k : ℝ) / R) ^ 2

theorem kkMassSq_spacelike (m0 : ℝ) (k : ℤ) (R : ℝ) :
    kkMassSq 1 m0 k R = m0 ^ 2 + (k : ℝ) ^ 2 / R ^ 2
theorem kkMassSq_timelike (m0 : ℝ) (k : ℤ) (R : ℝ) :
    kkMassSq (-1) m0 k R = m0 ^ 2 - (k : ℝ) ^ 2 / R ^ 2
theorem kkMassSq_timelike_zero (k : ℤ) (R : ℝ) :
    kkMassSq (-1) 0 k R = -((k : ℝ) ^ 2 / R ^ 2)
theorem kkMassSq_timelike_neg (k : ℤ) (hk : k ≠ 0) (R : ℝ) (hR : R ≠ 0) :
    kkMassSq (-1) 0 k R < 0

noncomputable def circleMode (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

lemma circleMode_periodic (k : ℤ) (θ : ℝ) :
    circleMode k (θ + 2 * π) = circleMode k θ
lemma deriv2_circleMode (k : ℤ) (θ : ℝ) :
    deriv (deriv (circleMode k)) θ = -((k : ℂ) ^ 2) * circleMode k θ
lemma timelike_fibre_laplacian (k : ℤ) (R σ θ : ℝ) :
    (-(Complex.exp (-2 * (σ : ℂ)) / (R : ℂ) ^ 2)) * deriv (deriv (circleMode k)) θ
      = (Complex.exp (-2 * (σ : ℂ)) * ((k : ℂ) ^ 2) / (R : ℂ) ^ 2) * circleMode k θ
lemma spacelike_fibre_laplacian (k : ℤ) (R σ θ : ℝ) :
    ((Complex.exp (-2 * (σ : ℂ)) / (R : ℂ) ^ 2)) * deriv (deriv (circleMode k)) θ
      = -(Complex.exp (-2 * (σ : ℂ)) * ((k : ℂ) ^ 2) / (R : ℂ) ^ 2) * circleMode k θ

noncomputable def maxwellCoeff (ε : ℝ) : ℝ := -ε / 4
lemma maxwellCoeff_timelike : maxwellCoeff (-1) = 1 / 4
lemma maxwellCoeff_spacelike : maxwellCoeff 1 = -1 / 4

lemma wickRotation_massSq (m0 : ℂ) (k : ℤ) (β : ℂ) (hβ : β ≠ 0) :
    m0 ^ 2 + (-1 : ℂ) * ((k : ℂ) / (-Complex.I * β)) ^ 2 = m0 ^ 2 + ((k : ℂ) / β) ^ 2
lemma wickRotation_fibre_sign (w : ℂ) :
    -((Complex.I * w) ^ 2) = w ^ 2
```

### `ThermalCircle.lean`

```lean
noncomputable def realZeta (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re
noncomputable def casimirCoeff (D : ℝ) : ℝ :=
  -Real.Gamma (D / 2) * realZeta D / Real.pi ^ (D / 2)
noncomputable def thermalFreeEnergyDensity (D β : ℝ) : ℝ := casimirCoeff D * (1 / β) ^ D
noncomputable def thermalLogZOverV (D T : ℝ) : ℝ :=
  Real.Gamma (D / 2) * realZeta D / Real.pi ^ (D / 2) * T ^ (D - 1)

theorem thermal_freeEnergy (D T : ℝ) (hT : 0 < T) :
    thermalFreeEnergyDensity D (1 / T) = casimirCoeff D * T ^ D
theorem thermal_logZ (D T : ℝ) (hT : 0 < T) :
    thermalLogZOverV D T = -(1 / T) * thermalFreeEnergyDensity D (1 / T)

noncomputable def epstein2 (D β L : ℝ) : ℝ :=
  ∑' w : ℤ × ℤ, if w = (0, 0) then 0
    else (((w.1 : ℝ) ^ 2 * β ^ 2 + (w.2 : ℝ) ^ 2 * L ^ 2) ^ (-(D / 2)))
theorem epstein2_swap (D β L : ℝ) : epstein2 D L β = epstein2 D β L

noncomputable def twoCircleGamma (D β L : ℝ) : ℝ :=
  (1 / 2) * β * L * Real.pi ^ (-(D / 2)) * Real.Gamma (D / 2) * epstein2 D β L
noncomputable def twoCircleFreeEnergy (D β L : ℝ) : ℝ := twoCircleGamma D β L / β

theorem thermal_spatial_symmetry (D β L : ℝ) (hβ : β ≠ 0) (hL : L ≠ 0) :
    β * twoCircleFreeEnergy D β L = L * twoCircleFreeEnergy D L β
```

## Rebuild

Each file is standalone; from `.ultramath/smxvng0hs/m6/`:

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean TowerPartition.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Tdual.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Timelike.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean ThermalCircle.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean KKsection2OneLoop.lean
```

All four exit 0 with no warnings and no `sorry`.  (Lean 4.33.1; Mathlib on `LEAN_PATH`.)

## Axiom transcript

`#print axioms` was run for every theorem/lemma above (in a temporary check file importing the four
modules).  Every line is contained in `[propext, Classical.choice, Quot.sound]`; the complete
transcript is:

```text
'KK.qPochInv_eq_inv_tprod' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.qPochInv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.qPochInv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.ofReal_etaI' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.etaI_modular' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_eq_etaI' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_eq_high_temp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_eq_int_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_eq_int_prod'' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_eq_eta_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.log_qPochInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_log_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.Ztower_log_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.m2Winding_tdual' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.sl2_mass_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.sl2Z_mass_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_dotProduct_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_param_of_posdef' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.trace_metric_gammaBar' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.tauMetric_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.tauMetric_moebius_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gammaBar_SL2_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkMassSq_spacelike' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkMassSq_timelike' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkMassSq_timelike_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkMassSq_timelike_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.circleMode_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.deriv2_circleMode' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.timelike_fibre_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.wickRotation_massSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.wickRotation_fibre_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.thermal_freeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.thermal_logZ' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.epstein2_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.thermal_spatial_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Caveats / scope

* Dedekind eta is Mathlib's `ModularForm.eta`; the modular transformation used is Mathlib's
  `ModularForm.eta_comp_eq_csqrt_I_inv` specialised to the imaginary axis (`eta_imaginary_modular`).
* The literal equality of quotient spaces `SL(2,ℤ)\SL(2,ℝ)/SO(2)` is not formalised as a quotient
  homeomorphism.  Instead `Tdual.lean` proves the bijection between positive-definite symmetric
  unimodular `2×2` matrices and the upper half-plane (`gammaBar_param_of_posdef`,
  `gammaBar_injective`), the `SL(2,ℝ)` action (`gammaBar_SL2_action`), and the Möbius invariance of
  the metric (`tauMetric_moebius_invariant`).
* `ThermalCircle.lean` takes the Poisson-resummed two-circle effective action as its definition
  (`twoCircleGamma`); deriving that representation from Prop. 2.7 is the Poisson direction's task.
* The curvature identity (4.1) itself is not reproved in `Timelike.lean`; only its sign
  consequences (`maxwellCoeff (-1) = 1/4`) and the mode/tachyon/Wick algebra are proved there.
