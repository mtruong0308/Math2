# Direction d5 (m3): Zeta regularisation and the massless Casimir energy (Theorem 2.8)

**Swarm** smxvng0hs, **member** m3, **direction** d5 (registered as d3).
**File:** `KKCasimir.lean` (self-contained, `import Mathlib` only, ~780 lines).
**Target:** paper §2.3, Theorem 2.8 (`thm:casimir`, eq. (2.8)); companion note
`results/kk-classical-reduction.md` §3, Theorem 3.2 (eq. (3.2)), together with the
1-D case of Proposition 2.7 (eq. (3.1)) and the exact numerical values of `C_D`
for `D = 2, 4, 6, 8` displayed after eq. (3.2).

---

## 1. Rebuild and axiom check

From this directory (`.ultramath/smxvng0hs/m3/`):

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean KKCasimir.lean
```

Exit status 0. No `sorry`, `admit`, `native_decide` or `axiom` occurs.
The `#print axioms` lines at the end of the file produce (verbatim):

```
'KK.poisson_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.poisson_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.integral_rpow_exp_neg_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirCoeff_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirCoeff_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirCoeff_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirCoeff_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.circleSpectralZeta_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_two_eq_spectralZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_eq_half_kkSpectralZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.thermalFreeEnergyDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.thermalLogZDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.directModeSum_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.casimirEnergyDensity_two_eq_modeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 2. Definitions introduced (all in namespace `KK`)

The paper/note statements involve two objects that do not exist in Mathlib
(Riemannian curvature is not formalised there; neither is a zeta-regularised
sum).  We define them explicitly as follows.

```lean
/-- Real Riemann zeta on the reals (Mathlib has only `riemannZeta : ℂ → ℂ`). -/
noncomputable def zetaR (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

/-- The coefficient `C_D = -Γ(D/2) ζ(D) / π^(D/2)` of Theorem 2.8 (eq. (3.2)). -/
noncomputable def casimirCoeff (D : ℝ) : ℝ :=
  -Real.Gamma (D / 2) * zetaR D / Real.pi ^ (D / 2)

/-- The zeta-regularised one-loop effective action per unit volume `Γ/V_{D-1}`
on `ℝ^{1,D-2} × S¹_L` (equivalently `E_Cas/V_{D-2}` after dividing by the
Euclidean time extent), obtained from the proper-time representation after
Poisson resummation with the `w = 0` scaleless (non-compact vacuum) term
subtracted. -/
noncomputable def casimirEnergyDensity (D L : ℝ) : ℝ :=
  -(1 / 2) * L * (4 * Real.pi) ^ (-(D / 2)) *
    ∑' w : ℤ, (if w = 0 then 0 else
      ∫ t : ℝ in Set.Ioi 0, t ^ (-(D / 2) - 1) *
        Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))))

/-- The Casimir energy with non-compact spatial volume `V_{D-2}`. -/
noncomputable def casimirEnergy (D L V : ℝ) : ℝ := V * casimirEnergyDensity D L

/-- The Poisson-resummed one-loop integrand at proper time `t`, with the
scaleless `w = 0` term removed. -/
noncomputable def oneLoopDensityIntegrand (D L t : ℝ) : ℝ :=
  -(1 / 2) * L * (4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2) - 1) *
    ∑' w : ℤ, (if w = 0 then 0 else Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t))))

/-- Circle spectral zeta `ζ_L(s) = Σ_{k ≠ 0} ((2πk/L)²)^{-s}` in its
analytically continued form `2 (L/2π)^{2s} ζ_R(2s)`. -/
noncomputable def circleSpectralZeta (L s : ℝ) : ℝ :=
  2 * (L / (2 * Real.pi)) ^ (2 * s) * zetaR (2 * s)

/-- Spectral zeta function of `-Δ` on `ℝ^{D-2} × S¹_L` per unit volume of
`ℝ^{D-2}`, in the meromorphic-continuation form obtained from the heat kernel
by Poisson resummation and Mellin transform (the `w = 0` scaleless term set to 0). -/
noncomputable def kkSpectralZeta (D L s : ℝ) : ℝ :=
  2 ^ (1 - 2 * s) * Real.pi ^ (-(D - 1) / 2) *
    (Real.Gamma ((D - 1) / 2 - s) / Real.Gamma s) *
    L ^ (2 * s - D + 2) * zetaR (D - 1 - 2 * s)
```

**Why this is the zeta-regularised energy.**  In the note's proof of Theorem 3.2
the one-loop effective action is
`Γ = -(1/2) ∫₀^∞ ds/s V_{D-1} (4πs)^{-(D-1)/2} Σ_k exp(-s (2πk/L)²)`.
`poisson_trace_eq` below rewrites the trace exactly as
`L (4π)^{-D/2} t^{-D/2} Σ_w exp(-w²L²/(4t))`; the `w = 0` term gives the
scaleless integral `∫₀^∞ t^{-D/2-1} dt`, which is zero in zeta/dimensional
regularisation, and the remaining `w ≠ 0` terms are absolutely convergent and
give exactly `casimirEnergyDensity`.  The interchange of the `t`-integral and
the `w`-sum is proved (`casimirEnergyDensity_eq_integral`), not assumed.

---

## 3. Exact statements proved

Line numbers refer to `KKCasimir.lean`.

### 3.1 1-D Gaussian Poisson identity (Prop. 2.7 at n = 1)

```lean
lemma poisson_circle (L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    (∑' k : ℤ, Real.exp (-(s * (2 * Real.pi * (k : ℝ) / L) ^ 2))) =
      L / (2 * Real.sqrt (Real.pi * s)) *
        ∑' w : ℤ, Real.exp (-((w : ℝ) ^ 2 * L ^ 2) / (4 * s))
```
(line 113).  Proved from Mathlib's `Real.tsum_exp_neg_mul_int_sq`
(`Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`) with
`a = 4πs/L² > 0`.

### 3.2 Proper-time integral and the interchange

```lean
lemma integral_rpow_exp_neg_div {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (-(D / 2) - 1) * Real.exp (-a / t)) =
      Real.Gamma (D / 2) * a ^ (-(D / 2))
```
(line 83; substitution `t = a/y` + Mathlib `Real.integral_rpow_mul_exp_neg_mul_Ioi`).

```lean
theorem casimirEnergyDensity_eq_integral {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L =
      ∫ t : ℝ in Set.Ioi 0, oneLoopDensityIntegrand D L t
```
(line 276; dominated/Tonelli exchange via
`MeasureTheory.integral_tsum_of_summable_integral_norm`, using summability of
`|w|^{-D}` from `Real.summable_abs_int_rpow`).

```lean
lemma poisson_trace_eq {D L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(D - 1) / 2) *
        (∑' k : ℤ, Real.exp (-(t * (2 * Real.pi * (k : ℝ) / L) ^ 2)))
      = L * (4 * Real.pi) ^ (-(D / 2)) * t ^ (-(D / 2)) *
        ∑' w : ℤ, Real.exp (-((w : ℝ) ^ 2 * L ^ 2 / (4 * t)))
```
(line 368; the Poisson resummation of the circle heat trace used in the note's
proof).

### 3.3 Theorem 2.8 / note Theorem 3.2 (main result)

```lean
theorem casimirEnergyDensity_eq {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L = casimirCoeff D * L ^ (-(D - 1))
```
(line 175).  In the paper's notation this is
`E_Cas / V_{D-2} = C_D L^{-(D-1)}`, `C_D = -Γ(D/2) ζ(D) / π^{D/2}`.
Equivalently:

```lean
theorem casimirEnergy_eq {D L V : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergy D L V = casimirCoeff D * V * L ^ (-(D - 1))
```
(line 632), i.e. `E_Cas = C_D V_{D-2} L^{-(D-1)}`, and the energy is negative:

```lean
theorem casimirEnergyDensity_neg {D L : ℝ} (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L < 0
```
(line 622).

Proof chain in Lean (faithful to the note):
1. `hterm`: for `w ≠ 0`, `∫₀^∞ t^{-D/2-1} exp(-w²L²/(4t)) dt = Γ(D/2) · 2^D |w|^{-D} L^{-D}`
   (`integral_rpow_exp_neg_div` + `rpow_div_four`).
2. `∑' w : ℤ, |w|^{-D} = 2 ζ(D)` for `D > 1` (`tsum_abs_int_rpow_eq`,
   line 68, via Mathlib's `tsum_int_eq_zero_add_two_mul_tsum_pnat` and
   `zeta_eq_tsum_one_div_nat_add_one_cpow`).
3. Collect: `-(1/2)·L·(4π)^{-D/2}·Γ(D/2)·2^D·L^{-D}·2ζ(D) = -Γ(D/2)ζ(D)π^{-D/2}L^{-(D-1)}`.

### 3.4 Exact values displayed after eq. (3.2)

```lean
theorem casimirCoeff_two   : casimirCoeff 2 = -Real.pi / 6
theorem casimirCoeff_four  : casimirCoeff 4 = -Real.pi ^ 2 / 90
theorem casimirCoeff_six   : casimirCoeff 6 = -2 * Real.pi ^ 3 / 945
theorem casimirCoeff_eight : casimirCoeff 8 = -Real.pi ^ 4 / 1575
```
(lines 440, 448, 461, 474), using Mathlib's `riemannZeta_two`,
`riemannZeta_four`, `riemannZeta_two_mul_nat` + Bernoulli values
`bernoulli 6 = 1/42`, `bernoulli 8 = -1/30` (both by kernel reduction
`decide +kernel`, no trust axiom).  This matches the note's
`C_2 = -π/6`, `C_4 = -π²/90`, `C_6 = -2π³/945`, and
`C_8 = -0.0618470419… = -π⁴/1575`.

### 3.5 Spectral-zeta formulation (`D = 2`, and general `D`)

```lean
lemma circleSpectralZeta_eq_tsum {L s : ℝ} (hL : 0 < L) (hs : 1 / 2 < s) :
    circleSpectralZeta L s =
      ∑' k : ℤ, if k = 0 then 0 else
        ((2 * Real.pi * (k : ℝ) / L) ^ 2) ^ (-s)
```
(line 498): for `Re s > 1/2` the analytic-continuation formula is the
convergent spectral sum over `k ≠ 0`.

```lean
theorem casimirEnergyDensity_two_eq_spectralZeta (L : ℝ) (hL : 0 < L) :
    casimirEnergyDensity 2 L = (1 / 2) * circleSpectralZeta L (-1 / 2)
theorem circleSpectralZeta_neg_half (L : ℝ) (hL : 0 < L) :
    circleSpectralZeta L (-1 / 2) = -Real.pi / (3 * L)
theorem casimirEnergyDensity_two (L : ℝ) (hL : 0 < L) :
    casimirEnergyDensity 2 L = -Real.pi / (6 * L)
theorem directModeSum_two (L : ℝ) :
    (2 * Real.pi / L) * zetaR (-1) = -Real.pi / (6 * L)
theorem casimirEnergyDensity_two_eq_modeSum (L : ℝ) (hL : 0 < L) :
    casimirEnergyDensity 2 L = (2 * Real.pi / L) * zetaR (-1)
```
(lines 527, 542, 637, 691, 698).  Here `ζ_L(-1/2) = 2·(L/2π)^{-1}·ζ(-1) = -π/(3L)`
using `zetaR (-1) = -1/12` (line 432), so
`(1/2) ζ_L(-1/2) = -π/(6L) = C_2 / L`: the direct zeta-regularised mode sum of
the note matches `C_2`.

For general `D`, the meromorphic continuation obtained from the heat kernel by
Poisson + Mellin (see the definition of `kkSpectralZeta`) evaluates to

```lean
theorem casimirEnergyDensity_eq_half_kkSpectralZeta {D L : ℝ}
    (hD : 1 < D) (hL : 0 < L) :
    casimirEnergyDensity D L = (1 / 2) * kkSpectralZeta D L (-1 / 2)
```
(line 571), using `Real.Gamma (-1/2) = -2√π` (`Gamma_neg_one_half`, line 554).

### 3.6 Thermal-circle corollaries (Theorem 2.9, first two identities)

```lean
noncomputable def thermalFreeEnergyDensity (D T : ℝ) : ℝ :=
  T * casimirEnergyDensity D (1 / T)

noncomputable def thermalLogZDensity (D T : ℝ) : ℝ :=
  -casimirEnergyDensity D (1 / T)

theorem thermalFreeEnergyDensity_eq {D T : ℝ} (hD : 1 < D) (hT : 0 < T) :
    thermalFreeEnergyDensity D T = casimirCoeff D * T ^ D

theorem thermalLogZDensity_eq {D T : ℝ} (hD : 1 < D) (hT : 0 < T) :
    thermalLogZDensity D T =
      Real.Gamma (D / 2) * zetaR D / Real.pi ^ (D / 2) * T ^ (D - 1)
```
These are `F/V_{D-1} = C_D T^D` and
`log Z/V_{D-1} = Γ(D/2) ζ(D) T^{D-1}/π^{D/2}` with `β = 1/T`, i.e. the first
two statements of Theorem 2.9.  The thermal–spatial symmetry
`β F(β,L) = L F(L,β)` is not formalised here.

---

### 3.7 A remark on the formula as stated in the task prompt

The task prompt writes `E_Cas/(V_{D-2} L^{D-1}) = C_D`.  The paper (eq. (2.8))
and the note (eq. (3.2)) state `E_Cas/V_{D-2} = C_D L^{-(D-1)}`, equivalently
`E_Cas = C_D V_{D-2} L^{-(D-1)}` — the Casimir energy of a massless scalar in
`D` dimensions scales as `L^{-(D-1)}`.  The formalised theorem is the paper/note
statement (`casimirEnergyDensity_eq` and `casimirEnergy_eq` above).

---

## 4. What is not formalised / limitations

* The general-`n` Poisson identity (Proposition 2.7 for `n ≥ 1`) is not in this
  file; only the `n = 1` case needed for the Casimir computation is proved here.
  (The `n`-dimensional statement is being formalised in direction d4 by m1.)
* The general-`D` spectral zeta function `kkSpectralZeta` is *defined* by its
  meromorphic-continuation formula (the result of the heat-kernel Poisson + Mellin
  computation), not as an integral over `ℝ^{D-2}` momentum.  The Poisson
  resummation of the heat trace and the proper-time integrals from which the
  formula follows are proved (`poisson_trace_eq`, `integral_rpow_exp_neg_div`),
  and the value at `s = -1/2` is proved to equal `C_D L^{-(D-1)}`.  The
  momentum-space integral `∫_{ℝ^m} (p²+M²)^{-s} dp = π^{m/2}Γ(s-m/2)/Γ(s)M^{m-2s}`
  that would identify `kkSpectralZeta` with the literal momentum sum is not
  formalised.
* The `w = 0` term is removed by the standard zeta-regularisation convention
  (scaleless power divergence `∫₀^∞ t^{-D/2-1} dt = 0`); this removal is part of
  the definition of `casimirEnergyDensity` and `oneLoopDensityIntegrand`.
* The thermal–spatial symmetry `β F(β,L) = L F(L,β)` of Theorem 2.9 and
  eta/T-duality (Props 2.10–2.12) are not included; direction d6 covers them.
  Only the first two identities of Theorem 2.9 are recorded in §3.6.
