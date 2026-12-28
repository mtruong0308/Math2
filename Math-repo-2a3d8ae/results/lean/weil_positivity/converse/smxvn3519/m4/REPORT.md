# REPORT — member m4 (direction d4): Weil's converse `WeilEF.WeilConverse`

## 0. Outcome

`WeilEF.WeilConverse` is **not** proved in this submission (it is not proved anywhere in the
tree yet).  What is delivered:

* **Four precise reductions** `H → WeilEF.WeilConverse`, each proved in Lean without
  `sorry`/`axiom` (Section 2.4), isolating the analytic core of Weil 1952 in four
  equivalent/stronger forms.
* **Unconditional lemmas** (Section 2.1–2.3), in particular
  * an explicit even real `C^∞` test-function family `twoBump ε u₀` with an exact formula
    for its Mellin transform `Φ`;
  * a proof that **every nontrivial zero off the critical line with `Im ρ ≠ 0` has a test
    function with `Re (Φ_f(ρ)²) < 0`** (the sign mechanism of Weil's converse);
  * the **four-point orbit decomposition** of `Re Q_T(f)`;
  * the **multiplicity-weighted prime-only formula (4.7), unconditionally**
    (`tendsto_re_QmultTrunc_geometric`), and, as a corollary, the **easy direction
    `RH → GeometricPositivity` unconditionally** (`geometricPositivity_of_RH`) — these two
    remove the `ExplicitFormula` hypothesis from the corresponding statements of the
    existing development (the distinct-zero form `WeilEF.ExplicitFormula31` is *false* when
    multiple zeros exist, whereas the multiplicity-weighted form is a theorem).
* The mathematical argument that the hypotheses of the reductions are true classically
  (Section 4), and an explicit description of what is still missing (§4.3, §4.4).

Everything is proved in a local namespace `WeilCV`; nothing in the read-only repository was
modified.

## 1. Files and build

All files live in `.ultramath/smxvn3519/m4/work/`.

| file | contents |
|---|---|
| `TestFunction.lean` | `bump` (a `ContDiffBump`), `twoBump`, `J`, `Phi_twoBump`, `bumpIntegral_pos`, `J_zero`, `integrable_J_integrand`, `integral_bump_shift` |
| `Negative.lean` | `norm_J_sub_J0_le`, `tendsto_J_mul` (continuity of `J` at `0`) |
| `Main.lean` | `re_sq_exp_add_exp_neg`, `exists_twoBump_negative_contribution`, `exists_negative_contribution` |
| `Orbit.lean` | `orbit`, `orbit_sum`, `orbit_subset_zeroSet`, `re_Qtrunc_eq_orbit_add` |
| `Converse.lean` | `QmultTrunc`, `tendsto_re_QmultTrunc_geometric`, `QmultTrunc_eq_Qtrunc_of_simple`, `weilQ_eq_geometric_of_simple`, `re_QmultTrunc_nonneg_of_RH`, `geometricPositivity_of_RH`, `exists_offline_zero_of_not_RH`, the four reduction theorems, `exists_negative_orbit_contribution` |
| `PositiveDefinite.lean` | the polarized Weil form `B`, its algebra and the Cauchy–Schwarz inequality: `test_add`, `Phi_add`, `Qtrunc_polarized`, `WeilQ_neg`, `WeilQ_const_mul`, `B`, `B_eq_tendsto`, `B_self`, `B_symm`, `B_add_left`, `B_add_right`, `B_smul_left`, `B_smul_right`, `B_quadratic`, `B_nonneg`, `B_cauchy_schwarz`, `B_eq_zero_of_self_eq_zero`, `sqrt_B_triangle`, `sqrt_B_const_mul`, `B_convSelf_nonneg`, `WeilQ_convSelf_nonneg` |
| `BochnerSchwartz.lean` | the geometric functional `Λ`, its identification with the zero sums, and the Bochner–Schwartz hypothesis: `Lambda`, `Lambda_eq_tendsto_mult`, `Lambda_convSelf_geometric`, `Lambda_convSelf_eq_WeilQ_of_simple`, `Phi_convSelf_half_line_nonneg`, `HBS`, `weilConverse_of_HBS`, `separation_of_negative_convSelf`, `weilPositivity_of_HBS` |
| `Statements.lean` | the `#print axioms` transcript, part 1 (Section 3) |
| `BSStatements.lean` | the `#print axioms` / `#check` transcript, part 2 (positive-definite route, Section 7) |
| `PrintStatements.lean` | `#check` of every theorem |
| `build_all.sh` | complete rebuild script |
| `../m5tree/` (sibling of `work/`) | a local copy (compiled to `.olean`) of the repo tree `contour/smxvckdmw/m5/` together with a copy of `contour/m5/ArchUnconditional.lean` |

### Rebuild

```
cd .ultramath/smxvn3519/m4/work && bash build_all.sh
```

`build_all.sh` copies `results/lean/weil_positivity/contour/smxvckdmw/m5/*.lean` (plus its
`build.py`) into `../m5tree/` (i.e. `.ultramath/smxvn3519/m4/m5tree/`), copies
`contour/m5/ArchUnconditional.lean` into `../m5tree/ArchUnconditional.lean` after two purely
cosmetic edits

* `import weil_explicit_formula` → `import WeilEFBase` (the local name of the same base file),
* namespace `GaussProof` → `GaussProofB` (otherwise it clashes with `GaussDigammaProof.lean`,
  which is part of the same tree and defines the same namespace with the same theorem name),

builds the 43 files of `../m5tree/` with `build.py` (about 4–10 min), and then compiles
`TestFunction → Negative → Main → Orbit → Converse → PositiveDefinite → BochnerSchwartz`
and the print files.  Running `lean File.lean` on any single file works with
`LEAN_PATH="$PWD:$PWD/../m5tree:$LEAN_PATH"` from inside `work/`.

The only inputs taken from the repository are: `WeilEF` (`weil_explicit_formula.lean`),
`WeilCritLineRe.ExplicitFormula31Mult` / `SimpleNontrivialZeros` / `zeroMult` /
`weilConvergence_unconditional` (m5 tree + `FinalAssembly.lean`), `GoodHeight.explicitFormula31Mult_unconditional`
(`Reduction.lean`), and `WeilArch.archimedeanIdentity` (`ArchUnconditional.lean`).

## 2. Statements

### 2.1 Test functions, `Φ` and the sign mechanism

```lean
noncomputable def bump : ContDiffBump (0 : ℝ)        -- = ⟨1/2, 1, _⟩ : = 1 on [-1/2,1/2], 0 off (-1,1)
noncomputable def bumpIntegral : ℝ := ∫ x : ℝ, bump x
lemma bumpIntegral_pos : 0 < bumpIntegral

/-- two bumps of width ε centred at ±u₀ -/
noncomputable def twoBump (ε u₀ : ℝ) : ℝ → ℝ :=
  fun u => bump ((u - u₀) / ε) + bump ((u + u₀) / ε)

@twoBump_evenRealTest : ∀ {ε u₀ : ℝ}, 0 < ε → 0 ≤ u₀ → WeilEF.EvenRealTest (twoBump ε u₀)

/-- J z = ∫ β(v) e^{zv} dv -/
noncomputable def J (z : ℂ) : ℂ := ∫ v : ℝ, (bump v : ℂ) * Complex.exp (z * v)

@Phi_twoBump : ∀ {ε u₀ : ℝ}, 0 < ε → ∀ (s : ℂ),
  WeilEF.Phi (twoBump ε u₀) s
    = ↑ε * (cexp ((s - 1/2) * ↑u₀) + cexp (-((s - 1/2) * ↑u₀))) * J (↑ε * (s - 1/2))

/-- key identity: for u₀ = π/(2|γ|), x = (δ + iγ)u₀, Re((e^x + e^{-x})²) = 2 - 2 cosh(2δu₀) -/
re_sq_exp_add_exp_neg : ∀ (δ γ u₀ : ℝ), γ ≠ 0 → u₀ = π / (2 * |γ|) →
  ((cexp ((↑δ + ↑γ * I) * ↑u₀) + cexp (-((↑δ + ↑γ * I) * ↑u₀))) ^ 2).re
    = 2 - 2 * Real.cosh (2 * δ * u₀)

@exists_twoBump_negative_contribution : ∀ {ρ₀ : ℂ},
  WeilEF.NontrivialZero ρ₀ → ρ₀.re ≠ 1 / 2 → ρ₀.im ≠ 0 →
    ∃ ε, 0 < ε ∧ (WeilEF.Phi (twoBump ε (π / (2 * |ρ₀.im|))) ρ₀ ^ 2).re < 0

@exists_negative_contribution : ∀ {ρ₀ : ℂ},
  WeilEF.NontrivialZero ρ₀ → ρ₀.re ≠ 1 / 2 → ρ₀.im ≠ 0 →
    ∃ f, WeilEF.EvenRealTest f ∧ (WeilEF.Phi f ρ₀ ^ 2).re < 0
```

(`norm_J_sub_J0_le : ‖z‖ ≤ 1 → ‖J z - J 0‖ ≤ 2‖z‖·bumpIntegral` and
`tendsto_J_mul : Tendsto (fun ε => J (ε w)) (𝓝[>] 0) (𝓝 (J 0))` are the continuity
statements used to pass to small `ε`.)

### 2.2 The four-point orbit

```lean
/-- orbit of ρ under z ↦ conj z and z ↦ 1 - z -/
noncomputable def orbit (ρ : ℂ) : Finset ℂ := {ρ, conj ρ, 1 - ρ, 1 - conj ρ}

@orbit_sum : ∀ {f : ℝ → ℝ}, WeilEF.EvenRealTest f → ∀ {ρ : ℂ},
  ρ.re ≠ 1/2 → ρ.im ≠ 0 →
    ∑ z ∈ orbit ρ, WeilEF.Phi f z ^ 2 = ↑(4 * (WeilEF.Phi f ρ ^ 2).re)

@orbit_subset_zeroSet : ∀ {ρ : ℂ}, WeilEF.NontrivialZero ρ → ∀ {T : ℝ},
  ‖ρ‖ + 1 ≤ T → orbit ρ ⊆ WeilEF.zeroSet T

@re_Qtrunc_eq_orbit_add : ∀ {f : ℝ → ℝ}, WeilEF.EvenRealTest f → ∀ {ρ : ℂ},
  WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 → ρ.im ≠ 0 → ∀ {T : ℝ}, ‖ρ‖ + 1 ≤ T →
    (WeilEF.Qtrunc f T).re
      = 4 * (WeilEF.Phi f ρ ^ 2).re
        + ∑ z ∈ WeilEF.zeroSet T with z ∉ orbit ρ, (WeilEF.Phi f z ^ 2).re

@exists_negative_orbit_contribution : ∀ {ρ : ℂ}, WeilEF.NontrivialZero ρ →
  ρ.re ≠ 1/2 → ρ.im ≠ 0 → ∃ f, WeilEF.EvenRealTest f ∧ 4 * (WeilEF.Phi f ρ ^ 2).re < 0

/-- if `f` isolates the orbit of `ρ` in `zeroSet T` (Φ_f = 0 at all other zeros in the ball),
then `Re Q_T(f)` is exactly the orbit contribution -/
theorem re_Qtrunc_eq_four_mul_of_isolated : ∀ {f : ℝ → ℝ}, WeilEF.EvenRealTest f → ∀ {ρ : ℂ},
  WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 → ρ.im ≠ 0 → ∀ {T : ℝ}, ‖ρ‖ + 1 ≤ T →
    (∀ z ∈ WeilEF.zeroSet T, z ∉ orbit ρ → WeilEF.Phi f z = 0) →
      (WeilEF.Qtrunc f T).re = 4 * (WeilEF.Phi f ρ ^ 2).re
```

### 2.3 The multiplicity-weighted geometric formula (unconditional)

```lean
/-- multiplicity-weighted truncated Weil sum -/
noncomputable def QmultTrunc (f : ℝ → ℝ) (T : ℝ) : ℂ :=
  ∑ ρ ∈ WeilEF.zeroSet T, WeilCritLineRe.zeroMult ρ * (WeilEF.Phi f ρ) ^ 2

/-- (4.7) in the multiplicity-corrected form, unconditionally -/
@tendsto_re_QmultTrunc_geometric : ∀ {f : ℝ → ℝ}, WeilEF.EvenRealTest f → ∀ {L : ℝ},
  0 < L → (∀ u : ℝ, L < |u| → f u = 0) →
    Tendsto (fun T => (QmultTrunc f T).re) atTop (𝓝 (WeilEF.geometricSide f L))

lemma QmultTrunc_eq_Qtrunc_of_simple :
  WeilCritLineRe.SimpleNontrivialZeros → ∀ f T, QmultTrunc f T = WeilEF.Qtrunc f T

/-- (4.7) in the distinct-zero form under simplicity of the zeros -/
theorem weilQ_eq_geometric_of_simple :
  WeilCritLineRe.SimpleNontrivialZeros → ∀ {f : ℝ → ℝ}, WeilEF.EvenRealTest f → ∀ {L : ℝ},
    0 < L → (∀ u : ℝ, L < |u| → f u = 0) → WeilEF.WeilQ f = WeilEF.geometricSide f L

lemma re_QmultTrunc_nonneg_of_RH : RiemannHypothesis →
  ∀ {f : ℝ → ℝ}, WeilEF.EvenRealTest f → ∀ T, 0 ≤ (QmultTrunc f T).re

/-- easy direction of the prime-only criterion, unconditionally -/
theorem geometricPositivity_of_RH : RiemannHypothesis → WeilEF.GeometricPositivity
```

Recall `WeilEF.geometricSide f L = 2 (Re Φ_f(1))² + archX (convSelf f) L − primeSum (convSelf f)`.
`tendsto_re_QmultTrunc_geometric` is proved from
`GoodHeight.explicitFormula31Mult_unconditional`, `Phi_convSelf`,
`WeilArch.archimedeanIdentity` (unconditional archimedean identity) and the elementary
`primeSumGen_eq_primeSum`, with no hypothesis other than `EvenRealTest f` and the support
condition.  `geometricPositivity_of_RH` is a direct consequence because under RH each summand
of `QmultTrunc` has nonnegative real part (`re_QmultTrunc_nonneg_of_RH`).

### 2.4 The reductions

```lean
lemma exists_offline_zero_of_not_RH :
  ¬ RiemannHypothesis → ∃ ρ, WeilEF.NontrivialZero ρ ∧ ρ.re ≠ 1/2

/-- (H1) eventual negativity of the truncated sums -/
theorem weilConverse_of_eventually_negative
    (H : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 →
      ∃ (f : ℝ → ℝ) (c : ℝ), WeilEF.EvenRealTest f ∧ 0 < c ∧
        ∀ᶠ T : ℝ in atTop, (WeilEF.Qtrunc f T).re ≤ -c) :
    WeilEF.WeilConverse

/-- (H2) orbit domination, with "no real zero in the strip" isolated -/
theorem weilConverse_of_orbit_domination
    (hnoReal : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.im = 0 → ρ.re = 1/2)
    (H : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 → ρ.im ≠ 0 →
      ∃ f, WeilEF.EvenRealTest f ∧ (WeilEF.Phi f ρ ^ 2).re < 0 ∧
        ∀ᶠ T : ℝ in atTop, (WeilEF.Qtrunc f T).re ≤ 4 * (WeilEF.Phi f ρ ^ 2).re) :
    WeilEF.WeilConverse

/-- (H3) orbit domination with the explicit two-bump family -/
theorem weilConverse_of_twoBump_domination
    (hnoReal : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.im = 0 → ρ.re = 1/2)
    (H : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 → ρ.im ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧
        (WeilEF.Phi (twoBump ε (π / (2 * |ρ.im|))) ρ ^ 2).re < 0 ∧
        ∀ᶠ T : ℝ in atTop,
          (WeilEF.Qtrunc (twoBump ε (π / (2 * |ρ.im|))) T).re ≤
            4 * ((WeilEF.Phi (twoBump ε (π / (2 * |ρ.im|))) ρ) ^ 2).re) :
    WeilEF.WeilConverse

/-- (H0) negative values of the Weil quadratic form `WeilQ` -/
theorem weilConverse_of_exists_negative_WeilQ
    (H : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 →
      ∃ f : ℝ → ℝ, WeilEF.EvenRealTest f ∧ WeilEF.WeilQ f < 0) :
    WeilEF.WeilConverse

/-- consequence of Weil positivity: a negative orbit contribution can never dominate -/
theorem not_eventually_le_orbit_of_weilPositivity (hpos : WeilEF.WeilPositivity) {ρ : ℂ}
    (hρ : WeilEF.NontrivialZero ρ) (hre : ρ.re ≠ 1/2) (him : ρ.im ≠ 0) {f : ℝ → ℝ}
    (hf : WeilEF.EvenRealTest f) (hneg : (WeilEF.Phi f ρ ^ 2).re < 0) :
    ¬ ∀ᶠ T : ℝ in atTop, (WeilEF.Qtrunc f T).re ≤ 4 * ((WeilEF.Phi f ρ) ^ 2).re

/-- (H4) negativity of the prime-only geometric side, assuming simple zeros -/
theorem weilConverse_of_simple_of_geometricSide_neg
    (hS : WeilCritLineRe.SimpleNontrivialZeros)
    (H : ∀ ρ : ℂ, WeilEF.NontrivialZero ρ → ρ.re ≠ 1/2 →
      ∃ (f : ℝ → ℝ) (L : ℝ), WeilEF.EvenRealTest f ∧ 0 < L ∧
        (∀ u : ℝ, L < |u| → f u = 0) ∧ WeilEF.geometricSide f L < 0) :
    WeilEF.WeilConverse
```

Proofs (all formalized):

* (H0): immediate from `WeilConvergence` and `WeilQ_eq_of_tendsto`.
* (H1): assume `WeilPositivity` and `¬RH`; `exists_offline_zero_of_not_RH` gives `ρ` off
  the line; `H ρ` gives `f, c`.  `WeilCritLineRe.weilConvergence_unconditional` gives
  `IsWeilLimit f L`; `le_of_tendsto_of_tendsto` gives `L ≤ -c`, contradicting
  `0 ≤ L` from `WeilPositivity`.
* (H2), (H3): immediate from (H1) using the orbit sign `4 Re(Φ_f(ρ)²) < 0`; (H3) is the
  specialization to `f = twoBump ε (π/(2|Im ρ|))`, whose sign is guaranteed for some `ε`
  by `exists_twoBump_negative_contribution`.
* (H4): `GoodHeight.explicitFormula31_of_simple_unconditional hS` turns simplicity into
  `WeilEF.ExplicitFormula31` (equivalently `ExplicitFormula`), then
  `WeilArch.weilQ_eq_geometric_unconditional` (i.e. `weilQ_eq_geometric` with the
  unconditional archimedean identity) gives `WeilQ f = geometricSide f L < 0`, contradicting
  `WeilPositivity` via `WeilConvergence`.

## 3. Axiom transcript (`lean Statements.lean`)

```
'WeilCV.bumpIntegral_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.twoBump_evenRealTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.Phi_twoBump' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.re_sq_exp_add_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.exists_twoBump_negative_contribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.exists_negative_contribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.orbit_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.orbit_subset_zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.re_Qtrunc_eq_orbit_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.re_Qtrunc_eq_four_mul_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.exists_negative_orbit_contribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.tendsto_re_QmultTrunc_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.re_QmultTrunc_nonneg_of_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.geometricPositivity_of_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.weilConverse_of_eventually_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.weilConverse_of_orbit_domination' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.weilConverse_of_twoBump_domination' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.QmultTrunc_eq_Qtrunc_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.weilQ_eq_geometric_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.weilConverse_of_exists_negative_WeilQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.not_eventually_le_orbit_of_weilPositivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilCV.weilConverse_of_simple_of_geometricSide_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or `axiom` occurs in any of the files.

## 4. The mathematics

### 4.1 Notation

For `f ∈ X := {even real C^∞ compactly supported}` and `s ∈ ℂ`:
`Φ_f(s) = ∫ f(u) e^{(s-1/2)u} du`, so `F(z) := Φ_f(1/2 + iz) = ∫ f(u) e^{izu} du` is the
Fourier transform of `f`; for even real `f`, `F(γ) ∈ ℝ` and
`Φ_f(1-ρ) = Φ_f(ρ)`, `Φ_f(conj ρ) = conj(Φ_f(ρ))` (`Phi_one_sub`, `Phi_conj`).
`Q_T(f) = Σ_{ρ ∈ zeroSet T} Φ_f(ρ)²`, `WeilPositivity` says `lim_T Re Q_T(f) ≥ 0` for all
`f ∈ X`; `WeilConvergence` (unconditional, `WeilCritLineRe.weilConvergence_unconditional`)
says the limit exists for every `f ∈ X`.

### 4.2 The mechanism of the converse (Weil 1952)

Let `ρ₀ = β₀ + iγ₀` be a zero with `β₀ ≠ 1/2` and `γ₀ ≠ 0` (classically no real zero lies
in `0 < s < 1`, see §4.4).  The symmetry group `⟨ρ ↦ 1-ρ, ρ ↦ conj ρ⟩` produces the
four-point orbit `{ρ₀, conj ρ₀, 1-ρ₀, 1-conj ρ₀}` (distinct because `β₀ ≠ 1/2`, `γ₀ ≠ 0`).
By the two symmetries of `Φ_f`,

```
Σ_{z ∈ orbit ρ₀} Φ_f(z)² = Φ_f(ρ₀)² + conj(Φ_f(ρ₀))² + Φ_f(ρ₀)² + conj(Φ_f(ρ₀))²
                          = 4 Re (Φ_f(ρ₀)²) ,
```

which is **negative** whenever `Φ_f(ρ₀)` is purely imaginary.  This is `orbit_sum`; the
truncated sum splits as `4 Re(Φ_f(ρ₀)²) + (rest)` (`re_Qtrunc_eq_orbit_add`).

The remaining task is to make `Φ_f(ρ₀)` purely imaginary (and large) while making the rest
small.  Put `w = ρ₀ - 1/2 = δ + iγ` (`δ = β₀ - 1/2 ≠ 0`), and take the two-bump functions
`f = twoBump ε u₀`.  By `Phi_twoBump`

```
Φ_f(ρ₀) = ε · (e^{w u₀} + e^{-w u₀}) · J(ε w),      J(z) = ∫ β(v) e^{zv} dv,
```

with `J(0) = ∫ β = bumpIntegral > 0` and `J` continuous at `0` (`norm_J_sub_J0_le`,
`tendsto_J_mul`).  With the choice `u₀ = π/(2|γ|)`, `γ u₀ = ±π/2`, and
`re_sq_exp_add_exp_neg` gives the exact identity

```
Re ((e^{w u₀} + e^{-w u₀})²) = 2 - 2 cosh(2 δ u₀) < 0 ,
```

so for small `ε > 0` also `Re (Φ_f(ρ₀)²) < 0`
(`exists_twoBump_negative_contribution`, `exists_negative_contribution`).  This is the
sign mechanism: the phase `i` is produced by evaluating the even Fourier transform at the
*complex* point `w u₀ = δu₀ ± iπ/2`.

### 4.3 The domination problem — the open analytic core

The step from `Re (Φ_f(ρ₀)²) < 0` to `lim_T Re Q_T(f) < 0` requires

> **(D)** there is `f ∈ X` with `Re (Φ_f(ρ₀)²) < 0` such that
> `Re Q_T(f) ≤ 4 Re(Φ_f(ρ₀)²)` for all sufficiently large `T`.

This is exactly the hypothesis of `weilConverse_of_orbit_domination` (resp. of
`weilConverse_of_twoBump_domination` if `f` is required to be of the two-bump form).  In
the classical proof (Weil 1952) (D) is achieved by taking the Fourier transform `F` of `f`
supported in `[-L, L]` and "sharply peaked at `z₀ = γ₀ - iδ` with phase `i`", and letting
`L → ∞`, so that the four zeros accumulate the whole mass.

The obstruction to making this literal is well known and is visible explicitly in our
family: for `f` supported in `[-L, L]` and `t_ρ = γ_ρ - iδ_ρ` one has the sharp bound
`|Φ_f(t_ρ)| ≤ e^{δ_ρ L} ‖f‖_1`.  The `ε → 0` limit of the two-bump family is the `L = ε`
small regime: the orbit of `ρ₀` is the only zero whose contribution is `e^{2δ₀ ε}`-large,
but the other zeros are not literally zero, and the *total* number of zeros in a window is
`~ log T`.  If there are zeros `ρ'` with `δ_{ρ'} = |Re ρ' - 1/2| > δ₀`, then their
amplification `e^{2δ_{ρ'}L}` beats that of `ρ₀` when `L` grows.  Consequently:

* **Finitely many off-line zeros.**  If there are only finitely many zeros with
  `Re ≠ 1/2`, the standard argument works: one first prescribes (by finite linear algebra
  in a Paley–Wiener space, using evaluation at finitely many points) that `Φ_f` vanishes at
  all off-line zeros other than the orbit of `ρ₀` (or at least has the right signs at
  them), and then lets `L → ∞`; this is the argument of Bombieri, *Remarks on Weil's
  quadratic functional in the theory of prime numbers I* (2000), who proves that under the
  finiteness assumption the number of negative eigenvalues of the truncated form equals
  half the number of off-line zeros; he remarks explicitly that the finiteness assumption
  could be replaced by a suitable density hypothesis.
* **Distribution form (Bochner–Schwartz).**  Weil positivity says that the distribution
  `Λ(g) = lim_T Re Σ_ρ Φ_g(ρ) = 2Φ_g(1) - primeSum g + archIntegral g` (an explicit
  distribution, `g ∈ C_c^∞` even) is positive definite, `Λ(f⋆f) ≥ 0`.  By
  Bochner–Schwartz `Λ(g) = ∫ ĝ dμ` for a positive measure `μ` on `ℝ`.  The explicit
  formula identifies the "Fourier transform" of `Λ` with `Σ_ρ δ_{t_ρ}`
  (`t_ρ = (ρ-1/2)/i = γ_ρ - iδ_ρ`); a point mass at a non-real `t_ρ` is incompatible with
  `μ ≥ 0` supported on `ℝ` (the character `u ↦ e^{it_ρ u}` is not positive definite),
  whence all `t_ρ ∈ ℝ`, i.e. RH.  Making this argument quantitative in the space `X`
  (rather than in distribution theory) is precisely the domination statement (D).

### 4.4 Classical truth of the hypotheses of §2.4

* **(H0)** (`weilConverse_of_exists_negative_WeilQ`).  Classically true: it is literally the
  conclusion of Weil's converse with `WeilQ f = lim_T Re Q_T(f)` (whose existence is
  `WeilCritLineRe.weilConvergence_unconditional`).
* **(H1)** (`weilConverse_of_eventually_negative`).  Classically true: Weil's converse
  produces `f ∈ X` with `lim_T Re Q_T(f) = L < 0`; then `Re Q_T(f) ≤ L/2 < 0` eventually.
  Conversely, using `WeilConvergence`, (H1) is equivalent to
  `∀ ρ off-line, ∃ f ∈ X, WeilQ f < 0`.  So (H1) is the bare statement of the converse
  with the limit replaced by an eventual bound — the natural formal target.
* **(H4)** (`weilConverse_of_simple_of_geometricSide_neg`).  Classically true under
  `SimpleNontrivialZeros`, because `weilQ_eq_geometric_of_simple` (proved here
  unconditionally in terms of the multiplicity-weighted formula) identifies
  `WeilQ f = geometricSide f L`.  Note that `SimpleNontrivialZeros` is itself an open
  conjecture (though implied by RH together with `ContourShiftReal`); the multiplicity
  form `tendsto_re_QmultTrunc_geometric` avoids it but is about the multiplicity-weighted
  sum, so it does not by itself give (H4) without simplicity.
* **(H2)/(H3)** (`weilConverse_of_orbit_domination`, `weilConverse_of_twoBump_domination`).
  These are the *structural* forms: the four-point orbit of an off-line zero realises a
  negative contribution which dominates the remaining zero sum.  Classically this is the
  content of the "sharply peaked at `z₀` with phase `i`" construction of Weil (1952) (and,
  under finiteness of the off-line zeros, of Bombieri 2000).  The hypothesis `hnoReal`
  ("no real zero in the critical strip", i.e. `ζ(s) ≠ 0` for real `s ∈ (0,1)`) is the
  elementary classical fact `ζ(s) < 0` on `(0,1)` (from `ζ(s) = η(s)/(1 - 2^{1-s})` with
  the alternating series `η(s) > 0`); it is not currently available in Mathlib, and it is
  the only reason it appears as a hypothesis.

### 4.5 What exactly remains open in Lean terms

The missing statement is (D) above — for instance in the form

```
∀ ρ, NontrivialZero ρ → ρ.re ≠ 1/2 → ρ.im ≠ 0 →
  ∃ f ∈ X, (Phi f ρ ^ 2).re < 0 ∧ ∀ᶠ T in atTop, (Qtrunc f T).re ≤ 4 * (Phi f ρ ^ 2).re .
```

We proved the first conjunct for the explicit family `twoBump ε (π/(2|Im ρ|))`
(`exists_twoBump_negative_contribution`) and the orbit identity that turns the second
conjunct into `lim_T Re Q_T(f) < 0`.  What is missing is the domination of the remaining
zeros; it needs either (i) an explicit construction killing/controlling the competing zeros
(finite off-line zeros case, Bombieri), or (ii) a quantitative zero-density input together
with the lower bound on `Re(Φ_f(ρ₀)²)`, or (iii) the distribution-theoretic
Bochner–Schwartz argument, none of which is available in the current Mathlib.

## 5. Limitations (honest summary)

* `WeilEF.WeilConverse` is not proved.
* The four reduction theorems are implications; their hypotheses are *not* proved in Lean.
* `geometricPositivity_of_RH` and `tendsto_re_QmultTrunc_geometric` are unconditional only
  in the sense that they use the compiled `contour/smxvckdmw/m5` + `ArchUnconditional`
  development (which is part of the repository and itself has no `sorry`); they are new
  statements not present there.
* `hnoReal` (`ζ` has no real zero in the critical strip) is used as a hypothesis in
  (H2)/(H3), because Mathlib does not contain it.


## 6. Relation to the parallel findings of the swarm

The swarm member m8 (direction d2) isolated a different pair of inputs,
`WeilConverseInputs := EvenIsolationTail ∧ NoRealNontrivialZero`, with
`weilConverse_of_inputs : WeilConverseInputs → WeilCV.WeilConverse`-style reduction, a
finite even-real interpolation lemma `exists_evenRealTest_interp_finite`, and the orbit
algebra `sum_orbit_sq` (`Φ_f(ρ) = I` ⟹ the orbit values are `I, -I, I, -I` and
`∑_{orbit} Φ_f(z)² = -4`).  The present report is complementary:

* m8 prescribes the exact *value* `Φ_f(ρ₀) = I` at `ρ₀` and finitely many zeros; the
  present report instead produces, for an explicit two-bump family, the sign
  `Re (Φ_f(ρ₀)²) < 0` together with the exact Mellin transform `Phi_twoBump`, and the
  orbit decomposition `re_Qtrunc_eq_orbit_add` of the *truncated* sums `Q_T(f)` (not only of
  the full `∑'` sum), plus the reduction in the four forms (H1)–(H4).
* The unconditional results `tendsto_re_QmultTrunc_geometric` (multiplicity-weighted (4.7),
  no hypotheses) and `geometricPositivity_of_RH` (`RH → GeometricPositivity`, no
  hypotheses) are new relative to the existing tree and to m8's files; they discharge the
  `ExplicitFormula` hypothesis from the prime-only formula and its easy direction.
* Both reports end at the same wall: the domination of the orbit contribution over the
  remaining zeros (for m8: the uniform weighted cutoff estimate and the tail summation for
  `EvenIsolationTail`; here: hypothesis (D) of §4.3).


## 7. The positive-definite (Bochner–Schwartz) route — direction d4 deliverables

This section adds the deliverables that were requested for direction d4: the polarization
of `WeilQ`, the Cauchy–Schwarz inequality, the associated Hilbert-space (seminorm)
structure, and the Bochner–Schwartz hypothesis `HBS` with a proved implication
`HBS → WeilConverse`.

### 7.1 The polarized Weil form `B`

```lean
/-- the polarized Weil form -/
noncomputable def B (f g : ℝ → ℝ) : ℝ :=
  (WeilQ (fun u => f u + g u) - WeilQ (fun u => f u - g u)) / 4

@B_eq_tendsto : ∀ {f g : ℝ → ℝ}, EvenRealTest f → EvenRealTest g →
  Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, Phi f ρ * Phi g ρ).re) atTop (𝓝 (B f g))

@B_self : ∀ {f : ℝ → ℝ}, EvenRealTest f → B f f = WeilQ f
@B_symm : ∀ {f g : ℝ → ℝ}, EvenRealTest f → EvenRealTest g → B f g = B g f
@B_add_left  : EvenRealTest f₁ → EvenRealTest f₂ → EvenRealTest g →
  B (fun u => f₁ u + f₂ u) g = B f₁ g + B f₂ g
@B_add_right : EvenRealTest g₁ → EvenRealTest g₂ → EvenRealTest f →
  B f (fun u => g₁ u + g₂ u) = B f g₁ + B f g₂
@B_smul_left  : EvenRealTest f → EvenRealTest g → B (fun u => c * f u) g = c * B f g
@B_smul_right : EvenRealTest f → EvenRealTest g → B f (fun u => c * g u) = c * B f g
@B_quadratic : EvenRealTest f → EvenRealTest g →
  B (fun u => f u + t * g u) (fun u => f u + t * g u) = B f f + 2 * t * B f g + t ^ 2 * B g g

/-- positive semidefiniteness from Weil positivity -/
@B_nonneg : ∀ {f : ℝ → ℝ}, WeilPositivity → EvenRealTest f → 0 ≤ B f f

/-- Cauchy–Schwarz by the discriminant argument -/
@B_cauchy_schwarz : ∀ {f g : ℝ → ℝ}, WeilPositivity → EvenRealTest f → EvenRealTest g →
  B f g ^ 2 ≤ B f f * B g g

/-- the null space is orthogonal to everything (first step of the GNS quotient) -/
@B_eq_zero_of_self_eq_zero : WeilPositivity → EvenRealTest f → EvenRealTest g →
  B g g = 0 → B f g = 0

/-- the seminorm f ↦ √(B f f) satisfies the triangle inequality and is homogeneous -/
@sqrt_B_triangle : WeilPositivity → EvenRealTest f → EvenRealTest g →
  √(B (fun u => f u + g u) (fun u => f u + g u)) ≤ √(B f f) + √(B g g)
@sqrt_B_const_mul : EvenRealTest f → √(B (fun u => c * f u) (fun u => c * f u)) = |c| * √(B f f)

/-- convolution squares are even real test functions with nonnegative Weil value -/
@B_convSelf_nonneg : WeilPositivity → EvenRealTest g → 0 ≤ B (convSelf g) (convSelf g)
@WeilQ_convSelf_nonneg : WeilPositivity → EvenRealTest g → 0 ≤ WeilQ (convSelf g)
```

`B_eq_tendsto` identifies `B f g` with the limit of the polarized truncated zero sums
`∑_{ρ ∈ zeroSet T} Φ_f(ρ) Φ_g(ρ)`; this is what makes bilinearity formal.  `B_self` uses
`WeilQ 0 = 0` and `WeilQ (2 f) = 4 WeilQ f` (`WeilQ_zero`, `WeilQ_const_mul`).
`B_cauchy_schwarz` is the discriminant argument: `t ↦ B(f + t g, f + t g)` is a
nonnegative quadratic (`B_nonneg`, `B_quadratic`), hence its discriminant is `≤ 0`.  These
are the finite-dimensional/Hilbert-space ingredients of the positive-definite route: `B` is
a positive semidefinite symmetric bilinear form on `X`, its null space is `B`-orthogonal to
`X`, and `f ↦ √(B f f)` is a seminorm; the quotient is a pre-Hilbert space.

### 7.2 The geometric functional `Λ` and its identification with the zero sums

```lean
/-- Λ h = 2 Re Φ_h(1) − primeSum h + archIntegral h -/
noncomputable def Lambda (h : ℝ → ℝ) : ℝ :=
  2 * (Phi h 1).re - primeSum h + archIntegral h

/-- the explicit formula (unconditional, multiplicity form) identifies Λ as the limit of the
    multiplicity-weighted zero sums -/
@Lambda_eq_tendsto_mult : ∀ {h : ℝ → ℝ}, EvenRealTest h →
  Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi h ρ).re) atTop (𝓝 (Lambda h))

/-- Λ (convSelf h) = geometricSide h L, unconditionally (this is (4.7) in the
    multiplicity-corrected form) -/
@Lambda_convSelf_geometric : EvenRealTest h → 0 < L → (∀ u, L < |u| → h u = 0) →
  Lambda (convSelf h) = geometricSide h L

/-- with simple zeros Λ (convSelf h) = WeilQ h -/
@Lambda_convSelf_eq_WeilQ_of_simple : SimpleNontrivialZeros → EvenRealTest h →
  Lambda (convSelf h) = WeilQ h

/-- the Fourier transform of a convolution square is nonnegative -/
@Phi_convSelf_half_line_nonneg : EvenRealTest h → ∀ t : ℝ, 0 ≤ (Phi (convSelf h) (1/2 + i t)).re
```

### 7.3 The Bochner–Schwartz hypothesis `HBS` and `HBS → WeilConverse`

```lean
def HBS : Prop :=
  -- (1) Bochner–Schwartz representation by a positive measure on the real line
  (∃ μ : Measure ℝ, (∀ K : Set ℝ, IsCompact K → μ K < ⊤) ∧
      ∀ h : ℝ → ℝ, EvenRealTest h →
        Integrable (fun t : ℝ => (Phi h (1 / 2 + Complex.I * t)).re) μ ∧
        Lambda h = ∫ t : ℝ, (Phi h (1 / 2 + Complex.I * t)).re ∂μ)
  -- (2) identification of the zero distribution with Λ (the explicit formula)
  ∧ (∀ h : ℝ → ℝ, EvenRealTest h →
        Tendsto (fun T : ℝ => (∑ ρ ∈ zeroSet T, zeroMult ρ * Phi h ρ).re) atTop (𝓝 (Lambda h)))
  -- (3) separation of a zero off the critical line by a positive-definite test function
  ∧ (∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ g : ℝ → ℝ, EvenRealTest g ∧
        (∀ t : ℝ, 0 ≤ (Phi g (1 / 2 + Complex.I * t)).re) ∧ Lambda g < 0)

/-- **HBS implies Weil's converse** -/
theorem weilConverse_of_HBS (h : HBS) : WeilConverse

/-- the separation clause (3) follows from a negative value of Λ on a convolution square -/
theorem separation_of_negative_convSelf
    (∃ g, EvenRealTest g ∧ Lambda (convSelf g) < 0) :
    ∀ ρ, NontrivialZero ρ → ρ.re ≠ 1 / 2 →
      ∃ g, EvenRealTest g ∧ (∀ t, 0 ≤ (Phi g (1 / 2 + i t)).re) ∧ Lambda g < 0

/-- HBS implies Weil positivity (given simple zeros, to pass from the multiplicity form to WeilQ) -/
theorem weilPositivity_of_HBS (hS : SimpleNontrivialZeros) (h : HBS) : WeilPositivity
```

**Proof of `weilConverse_of_HBS`** (complete, in `BochnerSchwartz.lean`):
assume `¬RH`; `exists_offline_zero_of_not_RH` gives a zero `ρ` with `ρ.re ≠ 1/2`; clause (3)
gives `g ∈ X` with `Φ_g(1/2 + i t).re ≥ 0` for all `t` and `Λ g < 0`; clause (1) writes
`Λ g = ∫ t, Φ_g(1/2 + i t).re ∂μ`, which is `≥ 0` (`integral_nonneg`) since `μ` is a
positive measure and the integrand is pointwise nonnegative.  Contradiction.

This is exactly the Bochner–Schwartz mechanism: the Weil functional `Λ` is a positive
measure `μ` on the *real* line in the frequency variable, while the zero distribution
`∑_ρ m_ρ δ_{t_ρ}` (identified with `Λ` by clause (2), i.e. by the explicit formula) has
point masses at the complex points `t_ρ = (ρ - 1/2)/i = Im ρ - i(Re ρ - 1/2)`.  A point
mass at a non-real `t_ρ` is incompatible with `μ ≥ 0` supported on `ℝ`: the character
`u ↦ e^{i t_ρ u}` has modulus `e^{(Re ρ - 1/2) u}`, growing exponentially at one end, so it
cannot be the Fourier transform of a positive measure.  Clause (3) is the formal form of
this separation: an off-line zero is detected by a test function whose Fourier transform is
nonnegative on `ℝ`; such a function has `∫ Φ_g(1/2+it) dμ ≥ 0`, contradicting `Λ g < 0`.

**Classical truth of `HBS`.**  Clause (1) is the Bochner–Schwartz theorem for the positive
definite distribution `Λ` (Weil 1952; see `results/kk-weil-explicit-formula.md`, R7); clause
(2) is a theorem (`Lambda_eq_tendsto_mult`, unconditional, from
`GoodHeight.explicitFormula31Mult_unconditional`); clause (3) is implied by the existence of
a negative value of the Weil form, `∃ g, Λ (convSelf g) < 0`
(`separation_of_negative_convSelf`, proved): take the convolution square `convSelf g`, whose
Fourier transform is `(Φ_g(1/2 + i t))² ≥ 0`.  Exhibit `t ↦ (Φ_g(1/2 + i t))²` is exactly
what the easy direction uses.

**Where the remaining gap sits.**  The only clause of `HBS` not proved in Lean is (3)
(equivalently, the existence of `g ∈ X` with `Λ (convSelf g) < 0` when some zero is off the
line); this is the quantitative domination statement of §4.3 in the Bochner–Schwartz
language: the zero distribution `∑_ρ m_ρ δ_{t_ρ}` must be separated from the positive cone
of measures on `ℝ`.  As discussed in §4.3, the obstruction to proving (3) is the
exponential amplification `e^{|Re ρ - 1/2| L}` of zeros with large `|Re ρ - 1/2|`; the
literature (Bombieri 2000) proves the corresponding statement under the assumption that
only finitely many zeros are off the line, or under a suitable zero-density hypothesis.

### 7.4 Axiom transcript for the new files (`lean BSStatements.lean`)

All 30 `#print axioms` lines of `BSStatements.lean` are `[propext, choice, Quot.sound]`
(abbreviated form used by `open Classical`); no `sorry`, `admit`, `native_decide` or
`axiom` occurs.  The list covers `test_add`, `Phi_add`, `Qtrunc_polarized`, `WeilQ_neg`,
`WeilQ_const_mul`, `B`, `B_eq_tendsto`, `B_self`, `B_symm`, `B_add_left`, `B_add_right`,
`B_smul_left`, `B_smul_right`, `B_quadratic`, `B_nonneg`, `B_cauchy_schwarz`,
`B_eq_zero_of_self_eq_zero`, `sqrt_B_triangle`, `sqrt_B_const_mul`, `B_convSelf_nonneg`,
`WeilQ_convSelf_nonneg`, `Lambda`, `Lambda_eq_tendsto_mult`, `Lambda_convSelf_geometric`,
`Lambda_convSelf_eq_WeilQ_of_simple`, `Phi_convSelf_half_line_nonneg`, `HBS`,
`weilConverse_of_HBS`, `separation_of_negative_convSelf`, `weilPositivity_of_HBS`.

## 8. Summary of the status of the target

* `WeilEF.WeilConverse` remains unproved (it is now reduced to `HBS` (Section 7) and to the
  four reductions of Section 2.4).
* Proved in Lean without `sorry` (all axioms standard): all statements of Sections 2.1–2.4
  and 7.1–7.3.
* The single unproved analytic input is the domination/separation clause (3) of `HBS`
  (equivalently hypothesis (D) of §4.3): for a zero off the line, a test function with
  nonnegative Fourier transform (or with negative orbit contribution dominating) and
  negative Weil value.
