# Kaluza–Klein gauge symmetry, invariance of the reduction ansatz, and current conservation (direction d8)

**Member m5, swarm smxvng0hs.**  Files: `KKAll.lean` (complete self-contained development),
`KKMetric.lean` (standalone matrix algebra part), `axioms_transcript.txt` (verbatim `#print axioms`
output from `lean KKAll.lean`).

All results are in the namespace `KK`, Lean 4.33.1, prebuilt Mathlib.  No `sorry`, `admit`,
`native_decide` or `axiom` declaration is used.  Every `#print axioms` line is
`[propext, Classical.choice, Quot.sound]`; the full transcript is at the end of this report.

## Rebuild command

```bash
cd .ultramath/smxvng0hs/m5
timeout 600 lean KKAll.lean > axioms_transcript.txt 2>&1
echo $?     # 0
# optional standalone matrix-algebra file:
timeout 600 lean KKMetric.lean   # exit 0
```

Both files import only Mathlib, so the plain `lean File.lean` command works in the project's
configured environment.  (`KKAll.lean` is the concatenation of the former modular files
`KKMetric.lean`, `KKGauge.lean`, `KKNoether.lean`; the modular sources were removed after
consolidation so that every remaining `.lean` file is self-contained.)

## What is formalised (mapping to paper §2 / companion note §1–§3)

This direction formalises the **gauge/diffeomorphism symmetry of the Kaluza–Klein ansatz**, its
kinematic consequences (field-strength invariance, single-valuedness/charge quantisation, the
gauge-covariant derivative as the inverse-metric quadratic form), and the **Noether current
conservation** for the KK U(1) charge.  It complements d1–d7 (curvature jets, Weyl rescaling,
Poisson/Casimir zeta sums, thermal/eta/T-duality, elementary spectrum, L² Fourier analysis).

### 1. KK metric matrix algebra (n = 1)

We introduce the KK matrix in coordinates `(x, θ)`, with base index `Fin d` and fibre index
`Fin 1` (sum index `Idx d = Fin d ⊕ Fin 1`):

```lean
def kkMetric (g : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (A : Fin d → ℝ) :
    Matrix (Idx d) (Idx d) ℝ :=
  fromBlocks (g + c • vecMulVec A A) (c • Acol A) (c • Arow A) (c11 c)
```

i.e. `c = ε e^{2σ}` and
`ĝ = [[g + c A Aᵀ, c A], [c Aᵀ, c]]`, the matrix of
`g_{μν} dx^μ dx^ν + ε e^{2σ}(dθ + A_μ dx^μ)²`.

Proved statements (exact Lean signatures in `KKAll.lean`):

* `det_kkMetric`:
  `Matrix.det (kkMetric g c A) = c * Matrix.det g`.
* `kkMetric_mul_inv` and `kkMetric_inv_mul`: for explicit
  `kkMetricInv ginv cInv A = [[ginv, −ginv A], [−Aᵀ ginv, cInv + Aᵀ ginv A]]`,
  ```
  kkMetric g c A * kkMetricInv ginv cInv A = 1
  kkMetricInv ginv cInv A * kkMetric g c A = 1
  ```
  assuming `g * ginv = 1` and `c * cInv = 1`.
* `det_kkMetricInv`: `det (kkMetricInv ginv cInv A) = cInv * det ginv`.
* `qform_kkMetric`:
  `qform (kkMetric g c A) (vecOf v w) = qbase g v + c * (w + ∑ i, A i * v i)^2`.
* `qform_kkMetricInv`:
  `qform (kkMetricInv ginv cInv A) (vecOf p q) = qbase ginv (fun i => p i - q * A i) + cInv * q^2`.
  This is the algebraic source of the KK covariant derivative
  `D_μ = ∂_μ − i k A_μ` and of the mode mass `k² e^{−2σ}`.
* `sqrt_abs_det_kkMetric`: for `ε * ε = 1`,
  `Real.sqrt |Matrix.det (kkMetric g (ε * Real.exp (2 * σ)) A)| = Real.exp σ * Real.sqrt |Matrix.det g|`.
  (For `ε = +1` this is `√|ĝ| = e^σ √|g|`.)
* Specialisations: `qform_kkMetricInv_zero`,
  `qform_kkMetricInv_mass_zeroA`, `inverse_metric_mode`,
  `inverse_metric_mode_mass`:
  ```
  qform (kkMetricInv ginv (Real.exp (2 * σ))⁻¹ A) (vecOf p k)
    = qbase ginv (fun μ => p μ - k * A μ) + Real.exp (-(2 * σ)) * k ^ 2
  ```

### 2. Gauge transformations and invariance of the KK line element

Definitions: `Base d = Fin d → ℝ`,
`grad lam x i = fderiv ℝ lam x (Pi.single i 1)`,
`gaugeA lam A = fun x => A x + grad lam x`,
`gaugeMap lam (x, θ) = (x, θ − lam x)`, and the line element

```lean
lineElem ε g σ A p v w =
  (∑ i, ∑ j, v i * g p.1 i j * v j)
    + ε * Real.exp (2 * σ p.1) * (w + ∑ i, A p.1 i * v i) ^ 2
```

* `lineElem_gauge_invariant`:
  ```
  lineElem ε g σ (gaugeA lam A) (gaugeMap lam p) v (w - fderiv ℝ lam p.1 v)
    = lineElem ε g σ A p v w
  ```
  (the diffeomorphism `θ ↦ θ − λ(x)` pulls back the metric with `A + dλ` to the metric with `A`).
* `grad_add`, `grad_neg`, `grad_zero`, `gaugeA_comp`, `gaugeMap_inv`, `gaugeA_inv`:
  the gauge parameters compose by addition and invert by negation.

### 3. Gauge invariance of the field strength

`fieldStrength A x μ ν = fderiv ℝ A x (Pi.single μ 1) ν − fderiv ℝ A x (Pi.single ν 1) μ`
(the components of `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`).

* `fieldStrength_add_closed`: adding a closed 1-form does not change `F`.
* `fderiv_grad_apply`: derivative of `grad lam` in component `ν`.
* `fieldStrength_gauge_invariant`:
  ```
  fieldStrength (gaugeA lam A) x = fieldStrength A x
  ```
  assuming `DifferentiableAt ℝ A x` and `ContDiffAt ℝ 2 lam x` (using
  `ContDiffAt.isSymmSndFDerivAt`, symmetry of second derivatives).

### 4. Single-valuedness, charge quantisation, large gauge transformations

* `mode_periodic_iff`:
  ```
  Complex.exp (Complex.I * (α : ℂ) * (θ + 2 * Real.pi))
      = Complex.exp (Complex.I * (α : ℂ) * θ) ↔ ∃ n : ℤ, α = n
  ```
  (the single-valuedness condition on the circle forces `α ∈ ℤ`; this is the mode
  quantisation `q_k = k ∈ ℤ` of paper Prop. 2.1 / note Prop. 2.1).
* `mode_periodic_int`: integer `k` indeed gives a `2π`-periodic mode.
* `large_gauge_holonomy`: for `a : ℝ`, `n : ℤ`,
  ```
  Complex.exp (2 * Real.pi * Complex.I * ((a + n : ℝ) : ℂ))
    = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))
  ```
* `grad_winding`: on a circle base (`d = 1`),
  `grad (fun y : Base 1 => (n : ℝ) * y 0) x = Pi.single 0 (n : ℝ)`.

### 5. Gauge-covariant derivative, current, and conservation

Definitions: `covDeriv k A φ x μ = fderiv ℝ φ x (Pi.single μ 1) − (k : ℂ) * I * (A x μ : ℂ) * φ x`
(i.e. `D_μ = ∂_μ − i k A_μ`), `gaugePhi k lam φ = e^{i k λ} φ`, and

```lean
kkCurrent k A φ x μ =
  Complex.I * (k : ℂ) * (starRingEnd ℂ (φ x) * covDeriv k A φ x μ
    - φ x * starRingEnd ℂ (covDeriv k A φ x μ))
```

* `fderiv_gaugePhi`: derivative of the gauge phase times a field.
* `covDeriv_gauge`:
  ```
  covDeriv k (gaugeA lam A) (gaugePhi k lam φ) x μ
    = Complex.exp (Complex.I * (k : ℂ) * (lam x : ℂ)) * covDeriv k A φ x μ
  ```
  assuming `DifferentiableAt ℝ lam x`, `DifferentiableAt ℝ φ x`.
* `normSq_gaugePhase` and `normSq_covDeriv_gauge`: `|e^{ikλ}|² = 1` and
  `|D_μ φ|²` is gauge invariant.
* `kkCurrent_gauge`: the KK U(1) current is gauge invariant.

Finally, for a flat base with constant symmetric inverse metric `gInv`, put
```
pd f x μ = fderiv ℝ f x (Pi.single μ 1),
Dvec k A φ x ν = covDeriv k A φ x ν,
DD k A φ x μ ν = covDeriv k A (fun y => Dvec k A φ y ν) x μ,
lapD gInv k A φ x = ∑ μ, ∑ ν, (gInv μ ν : ℂ) * DD k A φ x μ ν,
jUp gInv k A φ x μ = ∑ ν, (gInv μ ν : ℂ) * jcov k A φ x ν,
divJ gInv k A φ x = ∑ μ, pd (fun y => jUp gInv k A φ y μ) x μ.
```

* `pd_jcov`: the exact derivative of the current density (product rule and the
  identities `∂φ = Dφ + i k A φ`, `∂(D_ν φ) = D_μ D_ν φ + i k A_μ D_ν φ`).
* `sum_gInv_antisym`, `sum_gInv_eom`: contraction identities.
* `divJ_eq` (**divergence identity**):
  ```
  divJ gInv k A φ x
    = Complex.I * (k : ℂ) * (starRingEnd ℂ (φ x) * lapD gInv k A φ x
        - φ x * starRingEnd ℂ (lapD gInv k A φ x))
  ```
  assuming `∀ μ ν, gInv μ ν = gInv ν μ`, `ContDiff ℝ ⊤ φ`, `ContDiff ℝ ⊤ A`.
* `divJ_eq_zero` (**conservation of the KK U(1) charge on-shell**):
  if `lapD gInv k A φ x = 0` (the gauged Klein–Gordon equation `□_D φ = 0`), then
  `divJ gInv k A φ x = 0`.

## Definitions introduced (all explicit)

`Idx`, `Acol`, `Arow`, `c11`, `kkMetric`, `invCol`, `invRow`, `inv11`, `kkMetricInv`,
`qform`, `qbase`, `vecOf`, `Base`, `grad`, `gaugeA`, `gaugeMap`, `lineElem`, `fieldStrength`,
`covDeriv`, `gaugePhi`, `kkCurrent`, `pd`, `Dvec`, `DD`, `lapD`, `jcov`, `jUp`, `divJ`.
The matrix/line-element definitions are the paper's KK ansatz in coordinates; `qform` is `vᵀ M v`;
`pd` is the coordinate partial derivative; all others are the standard gauge-theoretic objects
named above.

## Not covered by this direction

The curvature/Ricci identities (Lemma 2.1, Theorem 2.2 and their jet certificates), Weyl
rescaling (Theorem 2.3), Poisson summation and Casimir/thermal/eta/T-duality sums (Props.
2.7–2.12), and the elementary algebraic spectrum identities (Props. 2.4–2.6) are the objects of
the other swarm directions d1–d7 and are not claimed here.  In particular, `KKMetric.lean` is
matrix algebra of the KK ansatz, not a computation of the Ricci scalar.

## Axiom transcript (`lean KKAll.lean`)

```
KKAll.lean:97:33: warning: This simp argument is unused:
  Matrix.fromBlocks_apply₂₂

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:99:48: warning: This simp argument is unused:
  c11

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Acol, Arow, invCol, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:99:59: warning: This simp argument is unused:
  Arow

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, invCol, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:99:65: warning: This simp argument is unused:
  invCol

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:100:34: warning: This simp argument is unused:
  reduceCtorEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inl.injEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:100:48: warning: This simp argument is unused:
  ↓reduceIte

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inl.injEq, reduceCtorEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:148:6: warning: This simp argument is unused:
  Matrix.fromBlocks_apply₂₁

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:150:59: warning: This simp argument is unused:
  Arow

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, invCol, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:150:73: warning: This simp argument is unused:
  invRow

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, inv11,
    smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:151:19: warning: This simp argument is unused:
  Sum.inl.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:151:34: warning: This simp argument is unused:
  Sum.inr.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:170:65: warning: This simp argument is unused:
  Matrix.fromBlocks_apply₁₂

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:172:46: warning: This simp argument is unused:
  Matrix.add_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:173:6: warning: This simp argument is unused:
  Matrix.vecMulVec_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:173:53: warning: This simp argument is unused:
  Acol

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Arow, invCol, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:173:65: warning: This simp argument is unused:
  invCol

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:174:19: warning: This simp argument is unused:
  Sum.inl.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:174:34: warning: This simp argument is unused:
  Sum.inr.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:196:38: warning: This simp argument is unused:
  Matrix.fromBlocks_apply₁₁

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:198:46: warning: This simp argument is unused:
  Matrix.add_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:199:6: warning: This simp argument is unused:
  Matrix.vecMulVec_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow, inv11, smul_eq_mul,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:199:53: warning: This simp argument is unused:
  Acol

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Arow, invCol, invRow, inv11,
    smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:199:73: warning: This simp argument is unused:
  invRow

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, inv11,
    smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:200:19: warning: This simp argument is unused:
  Sum.inl.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:200:49: warning: This simp argument is unused:
  reduceCtorEq

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, ↓reduceIte]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:200:63: warning: This simp argument is unused:
  ↓reduceIte

Hint: Omit it from the simp argument list.
  [apply] simp only [kkMetric, kkMetricInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, c11, Acol, Arow, invCol, invRow,
    inv11, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:203:15: warning: This simp argument is unused:
  invCol

Hint: Omit it from the simp argument list.
  [apply] simp only [inv11, c11]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:203:23: warning: This simp argument is unused:
  inv11

Hint: Omit it from the simp argument list.
  [apply] simp only [invCol, c11]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:203:30: warning: This simp argument is unused:
  c11

Hint: Omit it from the simp argument list.
  [apply] simp only [invCol, inv11]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:534:4: warning: `ContinuousLinearMap.add_apply` has been deprecated: Use `_root_.add_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.add_apply` to `_root_.add_apply x`).
KKAll.lean:686:13: warning: `ContinuousLinearMap.add_apply` has been deprecated: Use `_root_.add_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.add_apply` to `_root_.add_apply x`).
KKAll.lean:686:44: warning: `ContinuousLinearMap.smul_apply` has been deprecated: Use `_root_.smul_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.smul_apply` to `_root_.smul_apply x`).
KKAll.lean:690:37: warning: This simp argument is unused:
  Pi.add_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [gaugePhi, Pi.mul_apply, Complex.ofReal_add]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:883:8: warning: `ContinuousLinearMap.add_apply` has been deprecated: Use `_root_.add_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.add_apply` to `_root_.add_apply x`).
KKAll.lean:883:39: warning: `ContinuousLinearMap.smul_apply` has been deprecated: Use `_root_.smul_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.smul_apply` to `_root_.smul_apply x`).
KKAll.lean:883:8: warning: This simp argument is unused:
  ContinuousLinearMap.add_apply

Hint: Omit it from the simp argument list.
  [apply] simp [ContinuousLinearMap.smul_apply, smul_eq_mul]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:883:39: warning: This simp argument is unused:
  ContinuousLinearMap.smul_apply

Hint: Omit it from the simp argument list.
  [apply] simp [ContinuousLinearMap.add_apply, smul_eq_mul]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:898:8: warning: This simp argument is unused:
  Complex.conjCLE_apply

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
KKAll.lean:905:8: warning: `ContinuousLinearMap.sum_apply` has been deprecated: Use `_root_.sum_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.sum_apply` to `_root_.sum_apply x`).
KKAll.lean:905:8: warning: This simp argument is unused:
  ContinuousLinearMap.sum_apply

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'KK.det_kkMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkMetric_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkMetric_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.det_kkMetricInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.qform_kkMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.qform_kkMetricInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.sqrt_abs_det_kkMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.lineElem_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.grad_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.grad_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gaugeA_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gaugeMap_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.gaugeA_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.fieldStrength_add_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.fieldStrength_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.mode_periodic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.mode_periodic_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.large_gauge_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.fderiv_gaugePhi' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.covDeriv_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.normSq_gaugePhase' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.normSq_covDeriv_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.kkCurrent_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.inverse_metric_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.inverse_metric_mode_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.qform_kkMetricInv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.qform_kkMetricInv_mass_zeroA' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.grad_winding' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.pd_jcov' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.sum_gInv_antisym' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.sum_gInv_eom' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.divJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KK.divJ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
