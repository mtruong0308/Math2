# Twisted-open, §5 dual-torus development (audited partial of member m6, swarm `smxp5ywq2`)

19 Lean 4 files with local imports (all start from Mathlib through the chain). Compile in
dependency order with the directory on `LEAN_PATH`:

```
LEAN_PATH="$PWD:$LEAN_PATH" bash compile.sh
```

Compile order: `TorusCore TW3 TwistedDefs Base Shell Next Amp Amp2 Link Erg Orbit Erg2 Hom
Dense Dense2 Dense3 IntB Leta Final` (about 68 s). All theorems audited to depend only on
`[propext, Classical.choice, Quot.sound]`.

Main results (see `../twisted-open-partial-audit.md` for the paper correspondence):

* `TwistedTorus.dual_identity` — Lemma 5.4.
* `TwistedTorus.Sigma_varepsilonTorus_eq` — Corollary 5.6, displayed identity.
* `TwistedTorus.rational_torus_convergence` — Theorem 5.7(i), reduction form.
* `T7.tendsto_B_thetaStar` — Theorem 5.7(iii), `B_K(θ_*) → 2ζ(6)W`.
* `T7.DivSet_isGδ`, `T7.DivSet_dense`, `T7.not_mem_S_of_divSet` — Theorem 5.7(iv).
* `T7.exists_analytic_twist_not_mem_S` — Corollary 5.8, first sentence.
* `T7.ergodic_U` — ergodicity of `U`; `TwistedTorus.continuous_H`, `H_zero`,
  `norm_H_le`, `integral_H_zero` — properties of `H`.

Not proved: Theorem 5.7(ii), the bundled Corollary 5.6, the AP sentence of Corollary 5.8.
`m6/Lin.lean` from the original directory does not compile and is not included.
