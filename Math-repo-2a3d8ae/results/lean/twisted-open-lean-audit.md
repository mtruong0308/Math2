# Lean audit: `results/tex/twisted-open.tex` against `results/lean/`

Audit of commit `0caaac5` of `results/tex/twisted-open.tex` (14 pp.) against all 56 `.lean` files
in `results/lean/` (Lean 4.33.1, prebuilt Mathlib, `LEAN_PATH` preset).

**Method.** All numbered items of the note were listed (16 theorems, 3 lemmas, 5 corollaries and
9 remarks = 33 numbered items). The seven files cited below were recompiled in this audit with
`lean results/lean/<file>.lean`: all exit 0, none has a `sorry`/`admit`/new `axiom` in code.
"No counterpart" means no `results/lean` declaration states the item, its special case, or a
clearly matching definition.

## Bottom line

* **Update (this commit):** the missing definitions listed in the gaps below are now
  collected in `results/lean/twisted_open_defs.lean` (definitions only; compiles, exit 0,
  no `sorry`, no axioms; see the companion `twisted_open_defs.md`).  The theorems of the
  note remain unproved there.
* **No numbered theorem of `twisted-open.tex` is formalised at the paper's strength in
  `results/lean/`.**
* The one item essentially covered is **Lemma 3.1** (`lem:f2`, bounded rapidity of reduced
  directions), via `Thm134.PellData.etaR_le_Delta` in `thm_13_4_orbit.lean`.
* **Partial** formalisations exist for **Theorem 8.4** (`thm:rung`, untwisted axis-free case,
  `A1_lem_onet.lean`) and **Theorem 7.3** (`thm:phi3`, finite four-atom algebra at φ,
  `twisted_T2.lean`), with definition-level / algebraic fragments for 3.2, 3.3, 3.5, 4.1, 7.1,
  7.2.
* The remaining 18 of the 24 theorems/lemmas/corollaries have no counterpart. In particular the
  analytic objects on which they depend — `Φ_C(T;ε)`, `a_η(ε)`, `Σ_ε(K)`, `g_O`, `c_O`, `w_O`,
  `W`, `S`, the dual-torus `χ_θ`, `F`, `H`, `U`, `B_K`, `AP`, the φ norm-form ladder and its
  L-values — are **not defined in `results/lean/`**.

## Status by item

| # | label | content | Lean coverage in `results/lean/` | status |
|---|---|---|---|---|
| 3.1 | `lem:f2` | reduced directions have `0 < ϑ(d) ≤ Δ` | `thm_13_4_orbit.lean`: `PellData.etaR_le_Delta` (`ϑ ≤ Δ`), `reduced_iff` (`Reduced ↔ u q ≤ v p`), `etaR`; `PellData` is general Pell data | **essentially proved** (stronger: no primitivity needed; `0 < ϑ` is immediate from `Chamber` but is not a named lemma) |
| 3.2 | `thm:A` | liminf/limsup of `Φ_C(T;ε)/T` = those of `Σ_ε(K)`; closed-interval limit set; existence ↔ `Σ_ε` converges | ingredients only: `orbit_decomp`, `orbit_bijection`, `orbit_count_eq_max`, `chamber_sum_below` (`thm_13_4_orbit.lean`); `lem_onet` (`A1_lem_onet.lean`, ε=1) | **not formalised** |
| 3.3 | `cor:shell` | shell partition `E_k`, weight `C₀ = 2ζ(6)W`, `G_ε(k)`, bound, criterion | only the orbit bijection (partition of chamber points with `n₀ ≥ 1`); constant-weight identity not proved | **not formalised** |
| 3.4 | `rem:shellmass` | constant shell mass sharpness; alphabet | none | **not formalised** |
| 3.5 | `thm:B` | every closed `[A,B] ⊆ [-a_η,a_η]` is a limit-point set; sup defect `2a_η` attained | none (adjacent: block law `running_mean_limsup/liminf` for `b_k`, `twisted_T4.lean`) | **not formalised** |
| 3.6 | remark | companion's example: defect `4/(3Δ)`, 28.9 %, cluster set `[-1/3,1/3]` | `twisted_T4.lean` proves the block law (`limsup = -liminf = 1/3`) and the Pell arithmetic; the 28.9 % numbers not | **ingredients** |
| 4.1 | `thm:defect` | (i)–(iii): defect is one ladder-mean functional; not positive; `σMσ = M⁻¹` | finite-algebra fragments in `twisted_T2.lean` (a 4-line model defect `(728/729)(P−½)`, `−121/243`, `61/243`) and `twisted_T1.lean` (M mod 2/3); the functionals `T_Θ`, `ρ` are not defined | **not formalised** |
| 4.2 | remark | values at φ; `c = −727/729`, `ρ(ε*∘M) = −121/243` exact | `twisted_T2.lean` shears the rational values (`cPhi`, `symmetrised_value_at_cPhi`); `twisted_T3.lean` proves the q=3 ray average (`ray_average_normalised`); the decimal limits `−0.9877249…`, `+0.4897825…` not verified | **ingredients / finite identities** |
| 4.3 | remark | defect is a property of `ρ`, not of the amplitude | none | **not formalised** |
| 5.1 | `thm:S` | `S` closed linear subspace, `c₀`-stable, positive norm-one, meager, not an algebra | none | **not formalised** |
| 5.2 | `thm:radial` | radial twists `a_η(f∘Q_r) = (2/Δ)Σ A(k)k⁻³f(k)`, Euler product at `D=2` | none (only the multiples law `Σ_{q|m} m⁻⁶ = q⁻⁶ζ(6)` in `twisted_T3.lean`) | **not formalised** |
| 5.3 | `thm:extension` | extensions of `ρ` | none | **not formalised** |
| 5.4 | `lem:dual` | dual-torus identity `Σ_O w_O g_O^{χ_θ}(k) = H(U^kθ)+H(U^kσθ)` | none | **not formalised** |
| 5.5 | `lem:H` | `H` continuous, `∫H = 0`, `H(0)=ζ(6)W`, `|H| ≤ ζ(6)W` | none | **not formalised** |
| 5.6 | `cor:dual` | `Σ_{ε_θ}(K) = Δ⁻¹B_K(θ)`, criterion, `ρ` formula | none | **not formalised** |
| 5.7 | `thm:torus` | additive characters (i)–(iv) | none | **not formalised** |
| 5.8 | `cor:AP` | real-analytic twist ∉ `S`; `S∩AP` proper closed meager in `AP` | none | **not formalised** |
| 6.1 | `thm:scale` | value realisation by bounded `C^∞` or entire `F∘v` | none | **not formalised** |
| 6.2 | `rem:scale-means` | `|c_O(K+1)−c_O(K)| ≤ 4ζ(6)‖ε‖/(K+1)` | none | **not formalised** |
| 6.3 | `thm:logper` | log-periodic law `G(L)`, asymptotic `O(log K/K)` | none | **not formalised** |
| 6.4 | remark | bounded variation remark | none | **not formalised** |
| 7.1 | `thm:phi1` | exact φ ladder decomposition for the norm form `N_R` | `twisted_T1.lean` proves `N_R(Mx) = N_R(x)` (`N_MactZ`, `Nv_pow_mulVec`, `N_pow`) and `M ∈ SL₂(ℤ)`; no decomposition/primitivity/reduced range | **invariance only** |
| 7.2 | `thm:phi2` | `a_η(φ) = 2ζ_{Z[φ]}(3)/Δ_φ = ζ(3)L(3,χ₅)/log φ = 2.1353340841…` | only the Dirichlet-series identity `Σ_{e|N}χ₅(e)` and `ζ(3)L(3,χ₅)` in `step5_chi5.lean`/`genus_lvalue.lean` (rapidity paper); the order zeta `ζ_{Z[φ]}` (class number 1) and the norm-form staircase are not formalised | **not formalised** |
| 7.3 | `thm:phi3` | ladder mean `−1/3` at φ; `ρ(χ_e) = −5/16`; atom law `(1/64,21/64,21/64,21/64)`; `ρ((−1)^{Q₀}) = −31/32` | `twisted_T2.lean` Part 3: atom law, `rho_character = −5/16`, `phi_rho_Q0 = −31/32`, `qavg p g = 1/3` for `g ≠ 0`, `M` order 3 mod 2; conditional on a probability `p` on `(Z/2)²` with `p 0 = 0`; the explicit ladder mean `−1/3` is derivable from the cycle facts but not stated | **finite core proved; analytic identification open** |
| 7.4 | `thm:phi4` | `ψ∘N_R` amplitudes are Hecke `L`-values at `s=3`; `ρ(χ₅∘N_R) = 1−5⁻³ = 0.992` | none | **not formalised** |
| 7.5 | remark | normalisation factor `((r−r')/(2r))³ = 0.329915…` | none | **not formalised** |
| 8.1 | `thm:graph` | graph twists identity | none | **not formalised** |
| 8.2 | `cor:bv` | bounded variation; exact telescoping identity | none | **not formalised** |
| 8.3 | remark | moment laws vs exponential law | none | **not formalised** |
| 8.4 | `thm:rung` | rung reduction for bounded `ε`; `A_ε`; bound `B(r) < 2ζ(3)²(2r)⁻³`; optimality | `A1_lem_onet.lean` `lem_onet`: the **ε ≡ 1, axis-free** case, `0 ≤ Φ_r(T) − 2Σ_q W_r(q)1{η_r(q)<T} ≤ 2ζ(3)²(2r)⁻³` for irrational `r > 1`; no general `ε`, no axis `A_ε`, no `B(r)` optimality | **partial (untwisted case)** |
| 8.5 | `cor:rungS` | `R(T;ε) → R_∞`, `S` criterion | none | **not formalised** |
| 8.6 | `thm:o1` | exact `O(1)` term at quadratic irrational, `B_r^per`, mean | none | **not formalised** |
| 8.7 | `rem:unbounded` | twist in `S` with unbounded remainder | none | **not formalised** |

## What in `results/lean/` is relevant, and what it is

* `thm_13_4_orbit.lean` (rapidity paper Thm 13.4): orbit decomposition at `√m` — `orbit_bijection`,
  `orbit_decomp`, `reduced_iff`, `etaR_le_Delta`, `etaR_sigma`, `orbit_count_eq_max`,
  `chamber_sum_below` (finite reduced set `R`), `ncard_reducedNorm_le`. This is the main supplier
  for 3.1 and the counting input for 3.2–3.3. What it explicitly does **not** contain: summability
  of the reduced orbit sum `Σ_ρ N_ρ⁻³` and the infinite passage.
* `A1_lem_onet.lean` (rapidity paper Lemma A.1): `lem_onet` = the untwisted one-term-per-denominator
  bound `0 ≤ Φ_r(T) − 2Σ_q W_r(q)1{η_r(q)<T} ≤ 2ζ(3)²(2r)⁻³` for irrational `r > 1`, plus the
  per-denominator regrouping (`term`, `W`, `eta`, `mainSum`, `per_q_bound`). Closest existing
  result to 8.4.
* `twisted_T1.lean` (companion `twisted.tex`, target T1): φ-ladder algebra — `N(Mx)=N(x)`,
  `M ∈ SL₂(ℤ)`, `M² = −1`, `M⁴ = 1` over `ℤ/3`, `M` order 3 over `ℤ/2`, the four lines of
  `(ℤ/3)²`. Ingredients for 7.1, 7.3, 4.1.
* `twisted_T2.lean` (T2): finite `φ` values — four-line partition, `c = −727/729`,
  `(1+3c)/4 = −121/243`, `61/243`, defect family `(728/729)(P−½)`, `cor:phi` four-atom law and
  character values. Ingredient for 7.3 and 4.2.
* `twisted_T3.lean` (T3): multiples law `Σ_{q|m} m⁻⁶ = q⁻⁶ζ(6)`, even-ray law, `q=3` ray average
  (`ray_average_normalised`). Ingredient for 4.2 and the `q⁻⁶` structure behind 5.2.
* `twisted_T4.lean` (T4): `√2` arithmetic — `P_k² − 2Q_k² = 1`, `N₂(3,1)=N₂(5,3)=7`, weights equal,
  block law for `b_k` with `limsup = 1/3`, `liminf = −1/3`, sharp `mean_bound`. Ingredient for 3.6
  (and the companion's example in 3.5).
* `twisted_T5.lean` is marked PARTIAL and concerns `prop:subcone` of the companion `twisted.tex`
  (not a theorem of `twisted-open.tex`); its target is not proved there.
* Rapidity-paper φ files (`amplitude_phi.lean`, `Step4_complete.lean`, `A2_summable.lean`,
  `A3_orbit_tail.lean`, `ray_zeta_step1.lean`, `phi_rapidity.lean`, `rider_12_2.lean`,
  `rapidity_ladder.lean`, `abel_tauberian.lean`, `rapidity_kappa.lean`, `phi_reciprocity.lean`,
  `phi_refuted.lean`, `sparsity_reduction.lean`) concern the symmetric form `Q_φ = n₄²−φ²n₀²` and
  the rapidity paper's statements, not the norm form `N_R` or the twisted-open items. Reusable as
  analysis (tsum manipulation, `artanh` identities, staircase limits), but no twisted-open theorem
  is stated there.
* `step5_chi5.lean`, `genus_lvalue.lean`: Dirichlet-series identity for `χ₅` / genus characters
  (`ζ(3)L(3,χ₅)`); an ingredient for 7.2/7.4, not the statements.
* Everything else (`krein_*`, `KreinConeTwist`, `TowerVanish`, `m5_local_maps`,
  `marginal_charges`, `moment_identities`, `nonclosure`, `hnf`, `prop31_unconditional`, …) belongs
  to other papers.

## Gaps

### 1. Missing definitions (blocking the analytic theorems)

*Before this commit* no `results/lean` file defined any of the following; they are now in
`results/lean/twisted_open_defs.lean`:

* `Φ_C(T;ε)` at `r = √D`, `a_η(ε)`, `Σ_ε(K)`, `g_O(k)`, `c_O(K)`, `w_O`, `W`, `S`, `ρ`, `T_Θ`,
  `D(ε)`;
* the dual-torus objects `χ_θ`, `F(t)`, `H(x)`, `U = Mᵀ`, `B_K(θ)`, `𝒟`, `AP`, `m_f`;
* the φ norm-form `N_R`, its reduced directions, its ladder decomposition, its ideal zeta
  `ζ_{Z[φ]}`, or Hecke `L`-functions `L_{Z[φ]}(s;ψ∘N)`.

The only amplitude-type definitions present are `A1_lem_onet.lean`'s `Phi` (untwisted, irrational
`r > 1`, axis excluded) and the rapidity paper's `Q_φ` definitions (different quadratic form).

### 2. Per-theorem gaps

* **3.2, 3.3**: need the infinite-sum interchange over the ladder family (uniform tail bounds,
  `limsup`/`liminf` identification with `Σ_ε`); only the finite-`R` orbit identity
  (`chamber_sum_below`) and the orbit-count formula exist.
* **3.4, 3.5**: the construction of `{±1}` twists whose limit-point set is a prescribed interval
  (alternating blocks) and the sharpness/alphabet arguments; nothing yet.
* **4.1, 4.2**: the functionals `T_Θ`, `ρ`, `D` and the sign-change argument; the finite φ values
  exist only inside the 4-line model of `twisted_T2`.
* **5.1–5.8**: all eight items; besides the missing definitions, 5.7(ii) needs a pointwise
  Birkhoff ergodic theorem, which Mathlib does not have (it has `Ergodic`/`MeasurePreserving`
  and Birkhoff sums/averages, and the Hilbert-space mean ergodic theorem, not the a.e. theorem).
* **6.1**: bounded `C^∞` bump interpolation and the entire-function interpolation theorem
  (Weierstrass; not in Mathlib as far as found). **6.2, 6.3, 6.4**: nothing.
* **7.1**: the unique φ-ladder decomposition for `N_R` (only `N_R`-invariance of `M` is proved in
  `twisted_T1.lean`); primitivity and the reduced range `0 < d₀ ≤ d₄` are not treated.
* **7.2**: `ζ_{Z[φ]}(3) = ζ(3)L(3,χ₅)` requires the ideal/zeta dictionary for `Z[φ]` (class number
  one); only the Dirichlet-series factorisation is in `step5_chi5.lean`. `ζ_{Z[φ]}` itself is
  absent.
* **7.3**: the ladder mean `−1/3` of `χ_e` along the φ ladders (follows from the cycle facts in
  `twisted_T2.lean` but is not stated) and the identification of the probability `p` with the
  φ ladder weights.
* **7.4**: Hecke `L`-functions at `s = 3` (vertical parameter `2πin/Δ`), Euler-factor ratio
  `1 − 5⁻³`; nothing.
* **8.1, 8.2**: graph-twist identities and the bounded-variation telescoping identity; nothing.
* **8.4, 8.5**: general bounded twist `ε` (the two signs and `A_ε`), the optimal constant `B(r)`,
  the sharpness as `r → N⁻`, and `R(T;ε) → R_∞`; only the untwisted axis-free bound is proved.
* **8.6, 8.7**: the exact `O(1)` term (`W, A_1, E, α_O, λ_O, η_{O,k}, I_O, B_r^per`) and the
  unbounded-remainder twist; nothing.

### 3. Mathlib gaps noted

* no pointwise Birkhoff ergodic theorem (needed by 5.7(ii), hence 5.8);
* no Weierstrass interpolation for entire functions (6.1);
* no Dedekind zeta / class-number-one dictionary for real quadratic orders, no Hecke `L`-functions
  (7.2, 7.4); Mathlib does have Dirichlet `L`-series (`LSeries`), used in `step5_chi5.lean`;
* `Filter.limsup`/`liminf` exist (used in `twisted_T4.lean`), so 3.5/3.2 are not blocked on
  foundational limits, only on the missing definitions and summation estimates.
