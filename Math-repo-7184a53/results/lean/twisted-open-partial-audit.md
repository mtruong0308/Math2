# Audit of the abandoned partial files (m4, m5, m6 of swarm `smxp5ywq2`)

These three members exhausted their step/time budget without submitting a report. Their
directories under `.ultramath/smxp5ywq2/` were audited by compiling the sources, checking
`#print axioms`, and comparing statements line by line with `results/tex/twisted-open.tex`.

## m4 — target T10, `thm:phi2` (Theorem 7.3)

Files: `m4/ThmPhi2.lean` (2037 lines, self-contained, `import Mathlib`), `m4/Arith.lean`
(arithmetic fragments, local imports).

Audit: `lean ThmPhi2.lean` exit 0 (~5 s), no `sorry`/`admit`/new axiom; axioms of
`Phi2.PhiChamberSum_div_tendsto`, `Phi2.thm_phi2_conditional`, `Phi2.thm_phi1_corrected`,
`Phi2.counterexample_phi1_literal` are exactly `[propext, Classical.choice, Quot.sound]`.

Proved and committed as `results/lean/twisted_open_phi1.lean`:

* `thm_phi1_corrected`: Theorem 7.1 (ladder decomposition at `φ`: every `n` with `N_R(n)>0`,
  `n_0>0`, `n_4>0` is uniquely `m M^k d` with `m ≥ 1`, `k ≥ 0`, `d` primitive reduced,
  `0 < d_0 ≤ d_4`), and `counterexample_phi1_literal` (Remark 7.2: the literal statement
  without `n_4>0` fails at `n = (-2,1)`).
* `PhiChamberSum_div_tendsto`: the unconditional limit
  `Φ_φ(T)/T → (2/Δ_φ) · ζ(6) · Σ_d N_R(d)^{-3}` over primitive reduced directions.
* `thm_phi2_conditional`: `a_η(φ) = ζ(3)L(3,χ_5)/log φ` conditional on the single identity
  `ζ(6) · Σ_d N_R(d)^{-3} = ζ(3)L(3,χ_5)` (the class-number-one Dedekind-zeta evaluation).

Gap: the identity `ζ(6)·Σ_d N_R(d)^{-3} = ζ(3)L(3,χ_5)` itself is not proved (Arith.lean has
prime-splitting fragments only). Theorem 7.3 therefore remains conditional.

## m5 — target T5, `thm:radial` (Theorem 5.2)

Files: `m5/Radial.lean` (4432 lines, self-contained), `m5/Arith*.lean` (D = 2 arithmetic,
local imports), etc.

Audit: `lean Radial.lean` exit 0 (~14 s), no `sorry`/`admit`/new axiom; axioms of
`TwistedOpen3.Setup.radial_hasAmplitude`, `TwistedOpen.thm_radial_official`,
`g_radial_eq_zero`, `c_radial_tendsto`, `summable_A_mul` are `[propext, choice,
Quot.sound]` (same three standard axioms, `choice` = `Classical.choice`).

Proved and committed as `results/lean/twisted_open_radial.lean`:

* `thm_radial_official`: for `r = √D` (`D ≥ 2` nonsquare, `u,v>0`, `u²−Dv²=1`) and bounded
  `f`, the radial twist `f ∘ Q_r` has amplitude
  `a_η(f∘Q_r) = (2/Δ) Σ_{k≥1} A(k) k^{-3} f(k)`, `A(k) = Σ_{m²|k} a(k/m²)`, the series
  absolutely convergent;
* `g_radial_eq_zero` / `c_radial_tendsto` / `ladderMean_radial`: constancy on ladders and
  existence of all ladder means.

Gap: the final sentence of Theorem 5.2 (at `D = 2` the counting function `a` is
multiplicative, so for multiplicative `f` the amplitude is an Euler product) is not
assembled. Partial ingredients: `Arith6.lean` (`a_mul_of_coprime`) and `Arith7.lean`
(`aAF_multiplicative`, `sqAF_multiplicative`, `AAF_multiplicative`, `AAF_eq_A`) prove the
multiplicativity of `a` and of the kernel `A` at `D = 2`.

## m6 — target T7, `thm:torus` (Theorem 5.7) + `cor:AP` (Corollary 5.8)

Files: a 19-file local-import chain ending in `m6/Final.lean`:
`TorusCore, TW3, TwistedDefs, Base, Shell, Next, Amp, Amp2, Link, Erg, Orbit, Erg2, Hom,
Dense, Dense2, Dense3, IntB, Leta, Final` (6469 lines). A further file `Lin.lean` does not
compile (a failing `ring` rewrite at line 68) and is excluded.

Audit: the 19 files compile from clean in dependency order with
`LEAN_PATH="$PWD:$LEAN_PATH"` and `lean -o <f>.olean <f>.lean` (about 68 s total);
axioms of the main theorems (`TwistedTorus.dual_identity`,
`TwistedTorus.Sigma_varepsilonTorus_eq`, `TwistedTorus.rational_torus_convergence`,
`TwistedTorus.continuous_H/H_zero/norm_H_le/integral_H_zero`, `T7.tendsto_B_thetaStar`,
`T7.DivSet_isGδ`, `T7.DivSet_dense`, `T7.not_mem_S_of_divSet`,
`T7.exists_analytic_twist_not_mem_S`, `T7.ergodic_U`) are exactly `[propext,
Classical.choice, Quot.sound]`. Committed as `results/lean/twisted_open_torus/`.

Proved:

* `dual_identity`: Lemma 5.4 (dual-torus identity `Σ_O w_O g_O^{χ_θ}(k) = H(U^k θ)+H(U^k σθ)`).
* `Sigma_varepsilonTorus_eq`: Corollary 5.6, displayed identity `Σ_{ε_θ}(K) = Δ^{-1} B_K(θ)`;
  with `TwistedOpen_S_iff`, `amplitude_iff_CesaroG`, `B_eq_CesaroG` the "hence" clauses are
  within reach but not bundled.
* Theorem 5.7(i) in reduction form (`rational_torus_convergence`: `∃ h ≥ 1` with `U^h θ = θ`
  and `Σ_{ε_θ}(K) → Δ^{-1} h^{-1} Σ_{j<h} Re(H(U^j θ)+H(U^j σθ))`).
* Theorem 5.7(iii) for `B`: `tendsto_B_thetaStar : B_K(θ_*) → 2 ζ(6) W = 2 H(0)` (so `ρ = 1`
  after the normalisation of Corollary 5.6).
* Theorem 5.7(iv): `DivSet_isGδ`, `DivSet_dense` and `not_mem_S_of_divSet` for
  `DivSet P = {θ : H(0) ≤ limsup B_K(θ) ∧ liminf B_K(θ) ≤ 0}`, i.e. every `θ` in a dense
  `G_δ` has `ε_θ ∉ S`.
* Corollary 5.8, first sentence: `exists_analytic_twist_not_mem_S` (a real-analytic twist
  `ε ∉ S`).
* Auxiliary: `ergodic_U` (ergodicity of the toral automorphism `U`), continuity/Borel
  properties of `B_K`, estimates on `H` and `B`.

Gaps: Theorem 5.7(ii) (a.e. `θ` has `a_η(ε_θ) = 0`), the bundled form of Corollary 5.6, and
the second sentence of Corollary 5.8 (the almost-periodic Banach-space statement) are not
proved. `Hom.lean` has the homoclinic point `θ_* = (1/2, √D/2)` and its orbit tending to 0.
