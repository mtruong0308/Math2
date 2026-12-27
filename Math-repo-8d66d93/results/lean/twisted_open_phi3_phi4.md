# T11 — `thm:phi3` and `thm:phi4` (§7 of `results/tex/twisted-open.tex`)

## Deliverable and verification

* Main file: `Phi3Phi4.lean` (self-contained, starts with `import Mathlib`, 5244 lines).
* Command: `LEAN_PATH="$LEAN_PATH" lean Phi3Phi4.lean` — **exit 0** (about 41 s; no errors; only unused-variable linter warnings).
* No `sorry`, `admit` or new `axiom`.  The audit at the end of the file was run by Lean and every listed theorem depends only on
  `[propext, Classical.choice, Quot.sound]` (see `final.out` for the transcript).
* All definitions used are copied/adapted in the file; it is self-contained.  The base ladder/staircase development reuses and repairs round-1 `m7/PhiAtPhi.lean` (3 small errors fixed: `chi5_mul`, two `Summable.of_norm_bounded` calls).

## What is proved (paper statements)

The paper's notation is mapped as follows: `V = ℤ × ℤ`, `Nf n = NR n = n₄²+n₄n₀−n₀²`, `Mact = Mphi` (`(n₄,n₀)↦(n₄+n₀,n₄+2n₀)`), `rap = φRap`, `D = {d : V // Reduced d ∧ Primitive d}` (reduced primitive `0<d₀≤d₄`), `Delta = Δ_φ = 2 log φ`, `wt d = NR(d)^{-3}`, `W = Σ_{d∈D} wt d = ζ_{ℤ[φ]}(3)/ζ(6)`, `G2 = (ℤ/2)²`, `classOf n = n mod 2`, `chi a g = (-1)^{a·g}`, `Q0 g = (-1)^{N_R(g)}`, `atomC 0 = 1/64`, `atomC g = 21/64 (g≠0)`.

### Theorem 7.3 (`thm:phi3`)

* `thm_phi3_ladderMean` (primitive ladder mean):
  for every `a : G2`, `a ≠ 0`, and every `d : D`,
  `(1/N) Σ_{k<N} χ_a(classOf(M^k d)) → −1/3`.
* `thm_phi3_ladderMean_full_char` (full ray/ladder mean including the `m`-sum):
  `(1/K) Σ_{k<K} ζ(6)^{-1} Σ_{m≥1} m^{-6} χ_a(classOf(m M^k d)) → −5/16`.
* The amplitude/`ρ` functional is defined by
  `PhiEps ε T = Σ'_{0<NR n, 0<ϑ(n)<T} ε(n) NR(n)^{-3}`, `HasAmplitudePhi`,
  `aEtaPhiValue ε` (the limit when it exists), and `rhoPhi ε = aEtaPhiValue ε / (2 ζ(6) W / Δ_φ)`.
  `thm_phi3_rho_char : rhoPhi (χ_a ∘ classOf) = −5/16` for `a ≠ 0`.
  The connection to the paper's weighted ladder-mean definition is
  `rhoPhi_twistClass_eq_ladderAverage` and `ladderMean_class`.
* `thm_phi3_atom_law`:
  `atomC 0 = 1/64`, `atomC (1,0)=atomC (0,1)=atomC (1,1)=21/64`, `atomC ≥ 0`,
  `Σ_g atomC g = 1`, and for every class function `f : G2 → ℝ`,
  `rhoPhi (f ∘ classOf) = Σ_g atomC g · f g`.
* `thm_phi3_rho_Q0` and its literal form `thm_phi3_rho_neg_one_pow`:
  `rhoPhi (fun v => Q0 (classOf v)) = −31/32` and
  `rhoPhi (fun v => (-1)^{NR(v)}) = −31/32` (with `Q0_classOf_eq_neg_one_pow`).

### Theorem 7.4 (`thm:phi4`)

A real Dirichlet character is a multiplicative `ψ : ℕ → ℝ` with `ψ(0)=0`, `ψ(1)=1`, `|ψ n| ≤ 1`, periodic (`DirichletChar`); the complex version is `DirichletCharC` (`ℕ → ℂ`).  For `ψ`, the twist is `epsDir ψ v = ψ(|NR v|)` (on the chamber `NR v>0` this is `ψ(NR v)`), and
`heckeA ψ = Σ_{m≥1} m^{-6} ψ(m²)`, `heckeB ψ = Σ_{d∈D} wt d · ψ(N_R(d))`,
`heckeL ψ = heckeA ψ · heckeB ψ` — the class-number-one principal-ideal form of `L_{ℤ[φ]}(3; ψ∘N)`.  Also `zetaOrder3 = ζ(6) W = ζ_{ℤ[φ]}(3)`.

* `thm_phi4_amplitude (ψ : DirichletChar)`:
  `aEtaPhiValue (epsDir ψ) = 2 * heckeL ψ / Δ_φ`.
* `thm_phi4_rho (ψ)`:
  `rhoPhi (epsDir ψ) = heckeL ψ / zetaOrder3`.
  The ladder-average form `rhoPhi_epsDir_eq_ladderAverage` is proved as well.
* Complex version: `thm_phi4_amplitude_complex`, `thm_phi4_rho_complex` for all `ψ : DirichletCharC`.
* `χ_5` specialization:
  `chi5Char`/`chi5CharC`; `heckeA χ5 = (1−5^{-6}) ζ(6)`,
  `heckeB χ5 = (125/126) W` (proved in `chi5V_weight_sum` via the explicit bijection `dEquiv : D0 ≃ D5`
  induced by multiplication by `2+φ`, with `NR` multiplied by `5`),
  hence `thm_phi4_chi5 : rhoPhi (epsDir chi5Char) = 124/125`,
  `thm_phi4_chi5_eq : ... = 1 − 5^{-3}`, and the complex analogue `thm_phi4_chi5_complex`.

## Proof outline

1. **Class-twist staircase** (`Add.lean` part of the file): for any `f : G2 → ℝ`,
   `PhiClass f T = 2 Φ^+_f(T)` decomposes over the ladder coordinates `(m,k,d)`; the ray sums
   `rayC f d k` are 3-periodic in `k` with block sum `3 ζ(6) ρ(f)` (`rayC_block`).
   This gives the exact staircase `PhiClassPlus_eq_staircase_Kc`, the error bound
   `|Σ_{k<K} rayC − K ζ(6) ρ(f)| ≤ 4 ζ(6) ‖f‖_1` (`rayC_sum_error`), and the limit
   `PhiClass_tendsto f : Φ_φ(T; f∘classOf)/T → 2 ζ(6) ρ(f) W / Δ_φ`.
   `ladderMean_class` gives the weighted ladder-mean interpretation.
2. **Scalar staircase for `ψ ∘ N_R`** (`Final.lean`): for bounded `ψ`, the exact identity
   `PhiDir ψ T = 2 (Σ_m m^{-6} ψ(m²)) (Σ_d wt d ψ(N_R(d)) Kc(T,d))` (for `T>0`) is proved by
   the decomposition `n = m M^k d` and `N_R(mM^k d) = m² N_R(d)`.  `Kc(T,d) = T/Δ + O(1)`
   uniformly (`Kc_bounds`) and `Σ_d wt d < ∞` give the limit.
3. **Theorem 7.3 evaluation**: the orbit of a primitive direction under `M mod 2` is the
   3-cycle on `(ℤ/2)² \ {0}`; summing any nontrivial character over the cycle gives `−1`,
   hence primitive mean `−1/3`.  Including the even `m` contribution gives atom weights
   `c(0)=1/64`, `c(g)=21/64` (`g≠0`), `ρ(χ)=−5/16`, and
   `ρ((−1)^{Q_0}) = ½(3·(−5/16)−1) = −31/32`.
4. **Theorem 7.4 and `χ_5`**: the factorisation `heckeL = heckeA · heckeB` follows from
   multiplicativity of `ψ`; the complex case is reduced to the real staircase for `Re ψ`,
   `Im ψ` and reassembled with `Complex.re_tsum`/`im_tsum` and
   `tsum_mul_tsum_of_summable_norm` (`complex_Aw_sum_eq`).  For `χ_5`, the identity
   `heckeB χ5 = (125/126)W` is proved without Euler products by the explicit bijection
   `upPhi`/`downPsi` between `D0 = {d : 5∤N_R(d)}` and `D5 = {d : 5|N_R(d)}`:
   `upPhi (a,b) = (2a+b, a+3b)` if `2b≤a`, else `(3a−b, 2b−a)`; it multiplies `N_R` by `5`
   and preserves reducedness/primitivity, hence `Σ_{D5} wt = 5^{-3} Σ_{D0} wt`.

## Convention note

The shared `twisted_open_defs.lean` defines `TwistedOpen.PhiNorm` summing over
`0 < N_R(n) ∧ |ϑ(n)| < T` (both signs of `ϑ`).  For even twists that is twice the paper's
chamber sum over `{N_R>0, ϑ>0}`; our `PhiEps`/`PhiScalarFull` is the latter, which is the
normalisation in which `Φ_C(T;1)/T → 2 ζ(6) W / Δ_φ = 2 ζ_{ℤ[φ]}(3)/Δ_φ` as stated in
Theorem 7.2 (`aEtaPhi_limit`).  The Galois conjugate `τ : (n₄,n₀) ↦ (n₄+n₀,−n₀)` flips `ϑ`
and preserves `N_R`, so `TwistedOpen.PhiNorm = 2 * PhiEps` on even twists.

## What remains unproved / gaps

* **Ideal-theoretic Hecke L dictionary.** Mathlib has `NumberField.dedekindZeta` and
  Dirichlet `LSeries`, but no Hecke `L`-functions for finite-order characters on ideals of
  a real quadratic order and no formal proof that `ℤ[φ]` has class number one.  Our
  `heckeL ψ` is *defined* as the absolutely convergent principal-ideal series
  `Σ_{m≥1} Σ_{d∈D} ψ(m² N_R(d)) (m² N_R(d))^{-3}` (factorised as `heckeA ψ * heckeB ψ`),
  which is exactly the class-number-one form used in the paper's proof of Theorem 7.4.
  The equality with a sum over all nonzero ideals of `ℤ[φ]` is therefore not separately
  formalised.  For the `χ_5` specialisation the ratio `124/125` is proved directly from the
  explicit `D0 ↔ D5` bijection, so it does not depend on that dictionary.
* The shared definitions use different names (`Nf` vs `NR`, `Mact` vs `Mphi`, `rap` vs
  `phiRap`); the correspondence is listed above.  No statement is conditional and no extra
  unproven hypothesis is assumed.
