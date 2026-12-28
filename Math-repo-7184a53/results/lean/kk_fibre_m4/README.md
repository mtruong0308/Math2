# m4's independent chain for the fibre identity (12.6) at D = 5 (swarm `smxv2sf9t`, direction d5)

A complete, unconditional proof of `GoldenAmplitude.FibreIdentity` and the
r = φ amplitude theorem by a route independent of
`../kk_fibre_complete/` (no Legendre symbol, no quadratic reciprocity, no
Hensel lift): local root counts in `ZMod p^a` are obtained by an explicit
Hensel-free lifting argument (T4) and by a group-theoretic square-root count,
then the two multiplicative functions `squareDivSum` and `fibreCount` are
compared through `ArithmeticFunction` convolution (T8).

| file | contents |
|---|---|
| `T1.lean` | `rootEquivSqrt5 : roots of X²−X−1 ↔ square roots of 5 in ZMod u` (u odd); `rho_eq_card_sqrt5`, `card_sqrt5_eq` |
| `T2.lean` | `legendreSym_five_eq_chi5`, `rho_prime : rho p = 1 + chi5 p` for prime `p ≠ 2, 5` |
| `T3.lean` | `lift_exists_unique` — unique lift of a simple root (explicit, works for every prime `p ≠ 5`, including 2) |
| `T4.lean` | `redVSet`, `liftVSet`, inverse laws, `vsetEquiv : VSet (p^(k+1)) ≃ VSet (p^k)`, `rho_pow_succ : rho (p^(k+1)) = rho (p^k)` |
| `T5.lean` | `rho_zero`, `rho_two`, `rho_two_pow`, `no_root_25`, `rho_five : rho 5 = 1`, `rho_five_pow : 2 ≤ a → rho (5^a) = 0` |
| `T6.lean` | prime-power formulas for `squareDivSum` and `fibreCount` (`squareDivSum_prime_pow_formula`, `fibreCount_prime_pow_formula`, `sqDS_step`, `fibreCount_step`) |
| `T7.lean` | induction on `k`; `rho_pow_eq`, `rho_prime_pow`; `local_two_sqDS/local_two_fc`, `local_five_sqDS/local_five_fc` |
| `T8.lean` | `local_other`, `local_prime_pow`; `rhoZ`, `sqZ`, `chi5Z` and multiplicativity; `squareDivSum_eq_conv`, `fibreCount_eq_conv`, **`squareDivSum_eq_fibreCount : ∀ N ≥ 1, squareDivSum N = fibreCount N`**, `card_fibre_eq_fibreCount`, `card_fibre_zero`, `fibreCount_zero` |
| `Unconditional.lean` | **`FibreLocal.fibreIdentity : GoldenAmplitude.FibreIdentity`** (no hypothesis), `amplitude_phi_Phi_unconditional`, `Phi_div_tendsto_aEtaPhi_unconditional`, `amplitude_phi_Phi_re_unconditional`, `orbitZ_eq_zetaL_unconditional`, `orbitZ_eq_re_unconditional`, `step4_closed_paper_unconditional`, `Ssum_asymptotic_zetaL_unconditional`, `amplitude_summary_unconditional` |
| `FibreIdentityComplete.lean` | the whole chain T1–T8 + `Unconditional.lean` concatenated into one file (43 KB; 9 `#print axioms` lines) |

Compilation (verified 20 Dec 2026, ~87 s): `bash build.sh` stages
`../kk_fibre/{Euclid,…,Arith}`, `../AmplitudePhi.lean` and the T-files in a
throwaway `.build/` directory, compiles them in dependency order, then
compiles `FibreIdentityComplete.lean`; it prints `M4 BUILD OK` and exit 0.
No `sorry`/`admit`/`native_decide`/`axiom`; all `#print axioms` lines are
`[propext, Classical.choice, Quot.sound]`.

Note: importing `step5_chi5.lean` and `AmplitudePhi.lean` together clashes
on `GoldenStep5.*` (AmplitudePhi already contains that namespace), so T1
imports `AmplitudePhi` only.
