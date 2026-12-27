# T2 — Theorem 5.7 (`thm:torus`): additive characters (i)–(iv)

Member m6, swarm `smxp9dhba`.  Deliverable: `TwistedOpenTorus.lean` (self-contained,
starts with `import Mathlib`), plus this report.

## Outcome

Theorem 5.7 of `results/tex/twisted-open.tex`, all four clauses (i)–(iv), is formalised
in Lean 4 / Mathlib, including the previously missing clause (ii) (pointwise Birkhoff
averages of `Re H` under `U`).  The bundle is `T7.T7.thm_torus`; a real-coordinate
version in the vocabulary of `twisted_open_defs.lean` is `T7.T7.thm_torus_real`.
The individual clauses are `T7.T7.thm_torus_i`, `T7.T7.ae_mem_S_amp_zero`
(= clause (ii)), `T7.T7.thm_torus_iii`, `T7.T7.thm_torus_iv`.

Checks run in the project VM (Lean 4.33.1, prebuilt Mathlib, preset `LEAN_PATH`):

* `lean TwistedOpenTorus.lean` exits 0 (about 25–30 s; no output on stdout/stderr
  besides deprecation/linter warnings).
* No `sorry`, `admit`, `native_decide` or new `axiom` occurs in the file
  (`grep` over the whole file returns nothing).
* `#print axioms` on every headline theorem prints exactly
  `[propext, Classical.choice, Quot.sound]`:
  `TestD4.ae_tendsto_birkhoffAverage_of_bounded`, `BirkhoffTO.hopf`,
  `T7.T7.ae_tendsto_B_zero`, `T7.T7.ae_mem_S_amp_zero`, `T7.T7.thm_torus_i`,
  `T7.T7.thm_torus_iii`, `T7.T7.thm_torus_iv`, `T7.T7.thm_torus`,
  `T7.T7.thm_torus_real`.

## What was missing and what was added

The audited torus development `results/lean/twisted_open_torus/` (19 files, 6469 lines)
already proved:

* Lemma 5.4 (`TwistedTorus.dual_identity`),
* the identity of Corollary 5.6 (`TwistedTorus.Sigma_varepsilonTorus_eq`) and the
  bridges `T7.T7.TwistedOpen_S_iff`, `T7.T7.amplitude_iff_CesaroG`,
  `T7.T7.B_eq_CesaroG`, `T7.T7.mem_S_iff_CesaroG`,
* Theorem 5.7(i) in reduction form (`TwistedTorus.rational_torus_convergence`),
* Theorem 5.7(iii) at the level of `B_K` (`T7.T7.tendsto_B_thetaStar`),
* Theorem 5.7(iv) (`T7.T7.DivSet_isGδ`, `T7.T7.DivSet_dense`,
  `T7.T7.not_mem_S_of_divSet`), and ergodicity (`T7.T7.ergodic_U`).

It did **not** prove Theorem 5.7(ii), and did not package (i)–(iv) with the
`a_η`/`ρ` normalisations.  This file adds:

1. **Pointwise Birkhoff ergodic theorem** (1495 lines, namespaces `BirkhoffTO`,
   `TestD`, `TestD2`, `TestD3`, `TestD4`), proved from scratch because Mathlib has no
   pointwise ergodic theorem.  A grep in `/opt/mathlib/Mathlib` for `birkhoff`
   returns only `Dynamics/BirkhoffSum/{Basic,Average,NormedSpace,QuasiMeasurePreserving}.lean`
   (definitions and basic lemmas on `birkhoffSum`/`birkhoffAverage`, no a.e. convergence),
   `Analysis/InnerProductSpace/MeanErgodic.lean` (von Neumann's mean ergodic theorem),
   and unrelated files (`Analysis/Convex/Birkhoff.lean`, `Order/Birkhoff.lean`, etc.).
   The proof formalises:
   * Hopf's maximal ergodic inequality (`BirkhoffTO.hopf`),
   * the weak `(1,1)` maximal inequality for one-sided and two-sided Birkhoff averages
     (`BirkhoffTO.measure_exists_bavg_gt_le`,
     `BirkhoffTO.measure_exists_abs_bavg_gt_le`),
   * the convergence class is `L¹`-closed (`TestD3.ae_tendsto_of_tendsto_L1`),
   * constants and `L²`-coboundaries are dense in `L¹`
     (`TestD3.dense_const_coboundary_L1`, using Mathlib's von Neumann mean ergodic
     theorem on `Lp ℝ 2 μ` and the ergodicity hypothesis),
   * the resulting theorem `TestD4.ae_tendsto_birkhoffAverage_of_bounded`:
     for a probability space `(X, μ)`, a measure-preserving ergodic `T` and a bounded
     measurable `f`, `bavg T f K x → ∫ f dμ` for a.e. `x`.
2. **Bridge to the `TwistedOpen` vocabulary** (`T7.T7.ptR_Uact_iter`,
   `T7.T7.ptR_sigmaDual`, `T7.T7.chi_eq_torusChar`,
   `T7.T7.epsTheta_eq_varepsilonTorus`, `T7.T7.TwistedOpen_F_eq`,
   `T7.T7.Hred_eq_tsum`, `T7.T7.Hred_eq_tsum_wO`,
   `T7.T7.Hred_finset_eq`, `T7.T7.w_eq_wO`, `T7.T7.Bred_eq`).
3. **Clause (ii)**: `T7.T7.ae_tendsto_B_zero` and `T7.T7.ae_mem_S_amp_zero`.
4. **Bundling and normalisations**: `T7.T7.rhoTorus`,
   `T7.T7.hasAmplitude_of_tendsto_B`, `T7.T7.thm_torus_i`,
   `T7.T7.thetaStar_not_rational`, `T7.T7.thm_torus_iii`,
   `T7.T7.thm_torus_iv`, `T7.T7.thm_torus`, `T7.T7.thm_torus_real`.

The definitions of `results/lean/twisted_open_defs.lean` and all 19 files of
`results/lean/twisted_open_torus/` are copied verbatim (concatenated in dependency
order, imports removed) into `TwistedOpenTorus.lean`; no definitions were changed.

## Formalised statements (verbatim from Lean)

```lean
T7.T7.thm_torus : ∀ (P : TwistedTorus.PellData),
  (∀ (θ : TwistedTorus.Torus),
      TwistedTorus.IsRationalTorus θ →
        ∃ h,
          1 ≤ h ∧
            (TwistedTorus.U P)^[h] θ = θ ∧
              (TwistedTorus.U P)^[h] (TwistedTorus.sigT θ) = TwistedTorus.sigT θ ∧
                TwistedTorus.varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
                  TwistedOpen.HasAmplitude P.r (TwistedTorus.varepsilonTorus θ)
                    ((P.Delta * ↑h)⁻¹ * ∑ j ∈ Finset.range h, TwistedTorus.Bsummand P θ j)) ∧
    (∀ᵐ (θ : TwistedTorus.Torus) ∂TwistedTorus.μT2,
        TwistedTorus.varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
          TwistedOpen.HasAmplitude P.r (TwistedTorus.varepsilonTorus θ) 0) ∧
      (¬TwistedTorus.IsRationalTorus (T7.T7.thetaStar P) ∧
          T7.T7.rhoTorus P (T7.T7.thetaStar P) = 1 ∧
            TwistedOpen.HasAmplitude P.r (TwistedTorus.varepsilonTorus (T7.T7.thetaStar P))
              (2 * T7.T7.H0 P / P.Delta)) ∧
        IsGδ (T7.T7.DivSet P) ∧
          Dense (T7.T7.DivSet P) ∧ ∀ θ ∈ T7.T7.DivSet P, TwistedTorus.varepsilonTorus θ ∉ TwistedOpen.S P.r
```

```lean
T7.T7.thm_torus_real : ∀ (P : TwistedTorus.PellData),
  (∀ (w : ℝ × ℝ),
      TwistedTorus.IsRationalTorus (T7.T7.ptR w) →
        ∃ h,
          1 ≤ h ∧
            T7.T7.ptR ((TwistedOpen.Uact (↑P.D) P.u P.v)^[h] w) = T7.T7.ptR w ∧
              T7.T7.ptR ((TwistedOpen.Uact (↑P.D) P.u P.v)^[h] (TwistedOpen.sigmaDual w)) =
                  T7.T7.ptR (TwistedOpen.sigmaDual w) ∧
                TwistedOpen.epsTheta w ∈ TwistedOpen.S P.r ∧
                  TwistedOpen.HasAmplitude P.r (TwistedOpen.epsTheta w)
                    ((P.Delta * ↑h)⁻¹ *
                      ∑ j ∈ Finset.range h,
                        (T7.T7.Hred P ((TwistedOpen.Uact (↑P.D) P.u P.v)^[j] w) +
                            T7.T7.Hred P ((TwistedOpen.Uact (↑P.D) P.u P.v)^[j] (TwistedOpen.sigmaDual w))).re)) ∧
    (∀ (w : ℝ × ℝ), TwistedOpen.epsTheta w = TwistedTorus.varepsilonTorus (T7.T7.ptR w)) ∧
      ¬TwistedTorus.IsRationalTorus (T7.T7.thetaStar P) ∧ T7.T7.rhoTorus P (T7.T7.thetaStar P) = 1
```

Key clauses separately:

```lean
T7.T7.thm_torus_i : ∀ (P : TwistedTorus.PellData) {θ : TwistedTorus.Torus},
  TwistedTorus.IsRationalTorus θ →
    ∃ h,
      1 ≤ h ∧
        (TwistedTorus.U P)^[h] θ = θ ∧
          (TwistedTorus.U P)^[h] (TwistedTorus.sigT θ) = TwistedTorus.sigT θ ∧
            TwistedTorus.varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
              TwistedOpen.HasAmplitude P.r (TwistedTorus.varepsilonTorus θ)
                ((P.Delta * ↑h)⁻¹ * ∑ j ∈ Finset.range h, TwistedTorus.Bsummand P θ j)
```

```lean
T7.T7.ae_tendsto_B_zero : ∀ (P : TwistedTorus.PellData),
  ∀ᵐ (θ : TwistedTorus.Torus) ∂TwistedTorus.μT2,
    Filter.Tendsto (fun K => TwistedTorus.B P K θ) Filter.atTop (nhds 0)

T7.T7.ae_mem_S_amp_zero : ∀ (P : TwistedTorus.PellData),
  ∀ᵐ (θ : TwistedTorus.Torus) ∂TwistedTorus.μT2,
    TwistedTorus.varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
      TwistedOpen.HasAmplitude P.r (TwistedTorus.varepsilonTorus θ) 0
```

```lean
T7.T7.thm_torus_iii : ∀ (P : TwistedTorus.PellData),
  ¬TwistedTorus.IsRationalTorus (T7.T7.thetaStar P) ∧
    T7.T7.rhoTorus P (T7.T7.thetaStar P) = 1 ∧
      TwistedOpen.HasAmplitude P.r (TwistedTorus.varepsilonTorus (T7.T7.thetaStar P)) (2 * T7.T7.H0 P / P.Delta)

T7.T7.thm_torus_iv : ∀ (P : TwistedTorus.PellData),
  IsGδ (T7.T7.DivSet P) ∧
    Dense (T7.T7.DivSet P) ∧ ∀ θ ∈ T7.T7.DivSet P, TwistedTorus.varepsilonTorus θ ∉ TwistedOpen.S P.r
```

```lean
TestD4.ae_tendsto_birkhoffAverage_of_bounded : ∀ {X : Type u_1} [inst : MeasurableSpace X]
  {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] {T : X → X},
  MeasureTheory.MeasurePreserving T μ μ →
    Ergodic T μ →
      ∀ {f : X → ℝ},
        Measurable f →
          ∀ {C : ℝ},
            (∀ (x : X), |f x| ≤ C) →
              ∀ᵐ (x : X) ∂μ,
                Filter.Tendsto (fun K => BirkhoffTO.bavg T f K x) Filter.atTop (nhds (∫ (x : X), f x ∂μ))
```

## Line-by-line comparison with `results/tex/twisted-open.tex`, Theorem 5.7

Paper statement (lines 492–517 of `results/tex/twisted-open.tex`):

> Let $\varepsilon_\theta=\Re\chi_\theta$ and $B_K(\theta)$ be as in Corollary 5.6.
> (i) If $\theta\in\mathbb Q^2/\mathbb Z^2$, then $\theta$ is periodic under $U$ with
> some period $h\ge1$, and $\varepsilon_\theta\in\mathcal S$ with
> $a_\eta(\varepsilon_\theta)=\frac1{\Delta h}\sum_{k<h}\Re(H(U^k\theta)+H(U^k\sigma\theta))$.
> (ii) For Lebesgue-a.e. $\theta\in\mathbb T^2$, $\varepsilon_\theta\in\mathcal S$ and
> $a_\eta(\varepsilon_\theta)=0$.
> (iii) For $\theta_*=(1/2,\sqrt D/2)$ one has $\theta_*\notin\mathbb Q^2/\mathbb Z^2$
> and $\rho(\varepsilon_{\theta_*})=1$.
> (iv) The set $\mathcal D=\{\theta\in\mathbb T^2:\limsup_KB_K(\theta)\ge H(0),\ \liminf_KB_K(\theta)\le0\}$
> is a dense $G_\delta$, and every $\theta\in\mathcal D$ has $\varepsilon_\theta\notin\mathcal S$.

Correspondence (`P : TwistedTorus.PellData` packages `D,u,v` with `D>1` non-square,
`u,v>0`, `u²−Dv²=1`; `P.r = √D`, `P.Delta = log(u+v√D) = log ε_r`,
`Torus = (ℝ/ℤ)²`, `μT2` = Haar probability measure = Lebesgue on `𝕋²`,
`U P = Mᵀ` acting on `𝕋²`, `sigT = σ`, `varepsilonTorus θ = ε_θ`,
`B P K θ = B_K(θ)`, `H P x = H(x)`):

* **(i)** `IsRationalTorus θ` is `IsOfFinAddOrder θ.1 ∧ IsOfFinAddOrder θ.2`, i.e.
  exactly `θ ∈ ℚ²/ℤ²` in `𝕋² = (ℝ/ℤ)²`.  The conclusion provides `h ≥ 1` with
  `(U P)^[h] θ = θ` (periodicity; we also record `(U P)^[h] (sigT θ) = sigT θ`, used in
  the proof), membership `varepsilonTorus θ ∈ TwistedOpen.S P.r`, and
  `TwistedOpen.HasAmplitude P.r (varepsilonTorus θ) ((P.Delta * h)⁻¹ * Σ_{j<h} Bsummand P θ j)`.
  Here `TwistedOpen.HasAmplitude r ε L` is definitionally
  `Tendsto (fun T : ℝ => TwistedOpen.Phi r T ε / T) atTop (𝓝 L)`, i.e. `a_η(ε)=L`, and
  `Bsummand P θ j = (H P ((U P)^[j] θ) + H P ((U P)^[j] (sigT θ))).re`, so the displayed
  sum is exactly `Σ_{k<h} Re(H(U^k θ) + H(U^k σ θ))`.  The scalar `(P.Delta * (h:ℝ))⁻¹`
  equals `(Δ h)⁻¹`.  No shortfall.
* **(ii)** `T7.T7.ae_mem_S_amp_zero` states: for `μT2`-a.e. `θ`, `ε_θ ∈ S` and
  `a_η(ε_θ) = 0`, i.e. `∀ᵐ θ ∂μT2, varepsilonTorus θ ∈ TwistedOpen.S P.r ∧
  TwistedOpen.HasAmplitude P.r (varepsilonTorus θ) 0`.  This is the new clause; the
  proof is `T7.T7.ae_tendsto_B_zero` (a.e. `B_K(θ) → 0`) combined with the Corollary 5.6
  bridges, and `ae_tendsto_B_zero` uses the pointwise Birkhoff theorem twice (for `U`
  and `Re H`, and for `U⁻¹` and `(Re H) ∘ σ`).  No shortfall.
* **(iii)** `thetaStar P := ptR (1/2, P.r/2)`, whose second coordinate is
  `P.r/2 = √D/2` in `ℝ/ℤ`; `T7.T7.thetaStar_not_rational` proves
  `¬ IsRationalTorus (thetaStar P)` using irrationality of `√D` (Mathlib's
  `AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div` and `T7.T7.PellData_irrational_r`).
  `rhoTorus P θ := (2 * H0 P)⁻¹ * Filter.limUnder atTop (fun K => B P K θ)` where
  `H0 P = zeta6 * P.W = H(0)` (with `H_zero : H P 0 = (zeta6 * P.W : ℂ)`); this is
  exactly `(2H(0))⁻¹ lim_K B_K(θ)` whenever the limit exists (Corollary 5.6).
  `tendsto_B_thetaStar` gives `B_K(θ_*) → 2 H0 P`, hence
  `rhoTorus P (thetaStar P) = 1`.  We also record the resulting amplitude
  `HasAmplitude ... ((2 * H0 P) / P.Delta)` (`a_η(ε_{θ_*}) = 2H(0)/Δ`).  No shortfall.
* **(iv)** `DivSet P = {θ : Torus | H0 P ≤ limsup (B P · θ) ∧ liminf (B P · θ) ≤ 0}`
  (`H0 P = H(0)`), and `T7.T7.thm_torus_iv` gives `IsGδ (DivSet P)`,
  `Dense (DivSet P)` and `∀ θ ∈ DivSet P, varepsilonTorus θ ∉ TwistedOpen.S P.r`.
  No shortfall.

### Vocabulary and `TwistedOpen` definitions

The shared definitions of `twisted_open_defs.lean` are copied verbatim (as
`TwistedDefs.lean` in the audited chain).  The bundle uses `TwistedOpen.S` and
`TwistedOpen.HasAmplitude` directly, and the real-coordinate bundle
`T7.T7.thm_torus_real` additionally uses `TwistedOpen.epsTheta`, `TwistedOpen.Uact`,
`TwistedOpen.sigmaDual`; the finite-family bridge `T7.T7.Hred_finset_eq` identifies
finite partial sums of `Hred` with `TwistedOpen.H P.r (Q.image natToInt)`.  The lemmas

* `T7.T7.chi_eq_torusChar`, `T7.T7.epsTheta_eq_varepsilonTorus`,
* `T7.T7.ptR_Uact_iter`, `T7.T7.ptR_sigmaDual`,
* `T7.T7.Hred_eq_tsum_wO`, `T7.T7.Hred_finset_eq` (finite partial sums of the
  reduced-direction series equal `TwistedOpen.H P.r (Q.image natToInt) x` on reduced
  `Q`), `T7.T7.w_eq_wO`, `T7.T7.Bred_eq`

identify the `TwistedOpen` vocabulary with the torus development's infinite sums.

Two honest remarks on the definitions:

1. `TwistedOpen.H` and `TwistedOpen.BK` in `twisted_open_defs.lean` are stated for a
   finite family `P : Finset Pt`; the paper's `H` and `B_K` sum over the infinite set
   of reduced directions.  Our bundle uses the infinite sums `TwistedTorus.H` and
   `TwistedTorus.B` (which are the paper's sums), and `Hred_eq_tsum_wO` /
   `Hred_finset_eq` / `Bred_eq` connect them to the `TwistedOpen` finite-family
   definitions.
2. `TwistedOpen.BK` places `sigmaDual` after `Uact^[k]` (`H(σ U^k θ)`), whereas the
   paper's `B_K(θ)` is `Σ Re(H(U^k θ) + H(U^k σ θ))`.  Our bundle uses the paper's
   `B` and `Bred_eq` records the formula with `Uact^[k] (sigmaDual θ)`; the two
   agreements differ only by the reversal `k ↦ K−1−k` of the finite Cesàro sum, so
   they have the same limit (and the same asymptotics up to `O(1/K)`).  This is a
   notational discrepancy of the definitions file, not a gap in the theorem.

## Reuse from committed files (precise)

Reused unchanged (copied into the single file): all definitions of
`results/lean/twisted_open_defs.lean` and the entire audited development
`results/lean/twisted_open_torus/` (19 files): `TwistedTorus.dual_identity` (Lemma 5.4),
`TwistedTorus.continuous_H`, `TwistedTorus.H_zero`, `TwistedTorus.norm_H_le`,
`TwistedTorus.integral_H_zero` / `T7.T7.integral_re_H_zero` (Lemma 5.5),
`TwistedTorus.Sigma_varepsilonTorus_eq` (Corollary 5.6 identity),
`T7.T7.rational_torus_convergence` (Theorem 5.7(i) reduction),
`T7.T7.tendsto_B_thetaStar` (Theorem 5.7(iii) at the level of `B`),
`T7.T7.DivSet_isGδ`, `T7.T7.DivSet_dense`, `T7.T7.not_mem_S_of_divSet`
(Theorem 5.7(iv)), `T7.T7.ergodic_U`, `T7.T7.measurePreserving_U`,
`T7.T7.UPEquiv`, `T7.T7.B_eq_CesaroG`, `T7.T7.mem_S_iff_CesaroG`,
`T7.T7.TwistedOpen_S_iff`, `T7.T7.amplitude_iff_CesaroG`.

New in this file: the pointwise Birkhoff ergodic theorem (Section "Outcome" item 1),
the bridges 2, clause (ii) 3, and the bundled statements and normalisations 4.
Nothing from the committed files was modified; the original files are untouched.
