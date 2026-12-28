# Unconditional fibre identity (12.6) and the r = φ amplitude theorem in Lean 4

Provenance: swarm `smxv2sf9t` member m2 (direction d3), assembled from
`results/lean/kk_fibre/` (m1), `results/lean/AmplitudePhi.lean`, `results/lean/step5_chi5.lean`,
the repaired `Legendre.lean` / `Hensel.lean` (m1/m5), and m2's glue files.
Verified by a clean rebuild on 19 Dec 2026: `bash build.sh` (after deleting all
`.olean`) exits 0 in ~1 min 30 s.

## Build

```bash
cd results/lean/kk_fibre_complete
bash build.sh
```

`build.sh` sets `LEAN_PATH="$PWD:$PWD/kk_fibre:$LEAN_PATH"` and compiles in order:
`kk_fibre/{Euclid,HNF,GenLat,Bijection,Count,TripleCount,SigmaCount,Arith}`,
`step5_chi5`, `Legendre`, `Hensel`, `AmplitudePhi`, `Glue`, `Compare`, `Local`,
`Core`, `LegendreA`, `HenselA`, `Completion`, `PrimePowers`, `Final`.
No `sorry`/`admit`/`native_decide`/`axiom`; all `#print axioms` lines in
`Completion.out`/`Final.out` are `[propext, choice, Quot.sound]`
(`choice` = `Classical.choice`).

## Main unconditional theorems (namespace `FibreGlue`, file `Completion.lean`)

* `fibreIdentity_final : GoldenAmplitude.FibreIdentity` — the fibre identity (12.6)
  `∀ N, Nat.card {d // Fund d ∧ Nform d = N} = Σ_{e|N} χ5(e)` (real form).
* `fibreIdentity_int_final` — integer form for all `N : ℕ` (including `N = 0`).
* `squareDivSum_eq_fibreCount_final` — `Σ_{u|N, N/u square} ρ(u) = Σ_{e|N} χ5(e)`
  for `N ≥ 1`, with `ρ(u) = #{v mod u : v² − v − 1 = 0}`.
* `orbitZ_eq_zetaL_final : orbitZ = Lchi5 * Lzeta3` — `Σ_{d∈D} N(d)^{-3} = ζ(3)L(3,χ5)`.
* `amplitude_phi_Phi_final : Tendsto (fun T => 2 * (Phi T / T)) atTop (𝓝 aEtaPhi)`
  with `aEtaPhi = 5√5/(8φ³ log φ) · (Lzeta3 · Lchi5)`.
* `Phi_div_tendsto_aEtaPhi_final : Φ(T)/T → aEtaPhi/2` (one-sign slope).
* `step4_closed_paper_final :
  ∃ C₀ ≥ 0, ∀ T ≥ 1, |chamberSum T − T/(2 log φ)·(5√5/(8φ³))·(Lchi5·Lzeta3)| ≤ C₀`.
* `Ssum_asymptotic_final : ∃ C ≥ 0, ∀ k > φ,
  |Ssum k − (π⁶/945 + aEtaPhi · Tcoef k)| ≤ C` — `S(k) = ζ(6) + a_η artanh(φ/k) + O(1)`.
* `amplitude_summary_final` — all of the above bundled, no hypotheses.

## Arithmetic inputs proved in the chain

* `Fibre.rho_prime_eq : (rho p : ℤ) = 1 + chi5 p` for prime `p ≠ 2, 5`
  (`v ↦ 2v−1` gives roots of `X²−X−1` ↔ square roots of 5 in `ZMod p`;
  `legendreSym.card_sqrts`; reciprocity via `interval_cases`/`decide` on `p % 5`).
* `Fibre.rho_two : rho 2 = 0`; `Fibre.rho_pow_eq : rho (p^a) = rho p` for prime
  `p ≠ 5`, `a ≥ 1` (Hensel lift/retract equivalence `VSet (p^(k+1)) ≃ VSet (p^k)`).
* `FibreGlue.rho_five : rho 5 = 1`; `rho_five_pow_zero : 2 ≤ a → rho (5^a) = 0`.
* `squareDivSum_mul_coprime`, `fibreCount_mul_coprime` and the comparison at prime
  powers (`local_eq`, `ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers`).

## Scope limits (as reported by m2)

* Only the `r = φ` case of `kk-rphi-cone-sums.md` Theorem 5 is formalised
  (general real-quadratic `r`: see `results/lean/GeneralConeSum.lean` for `a_η(r)=2W_r/log ε`).
* The explicit numerical constants `0.404104` / `0.808209` are not certified; the
  formal statements are existential (`∃ C₀`, `∃ C`).
* The ideal-theoretic (class number 1) proof of (12.6) is not formalised; the
  `ZMod` root-count route above is used instead.
