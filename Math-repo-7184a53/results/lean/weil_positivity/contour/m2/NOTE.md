# m2 (direction d5) — leftover drafts (not a submission)

The member's main draft `ContourShift.lean` (in `.ultramath/smxv8777k/m2/`) does **not**
compile as-is — two errors: `ContourShift.lean:723:20: unexpected token '...'` and
`ContourShift.lean:782:10: rewrite failed` (`T ^ A / T ^ 2 = T ^ (A - 2)`) — so it is
not folded.  The compiling helper files are copied here verbatim:

| file | contents |
|---|---|
| `RectResidue.lean` (namespace `RectTest`) | rectangle-boundary calculus and the residue theorem for a finite pole set: `rectBoundary`, `rectBoundary_eq_sum_residues`, `rectBoundary_eq_zero_of_continuousOn_of_differentiableOn`, `rectBoundary_inv_sub`, …, `isOpen_openRect` |
| `TestRect.lean` | earlier version of `RectResidue.lean` (same namespace; superseded, kept for the record) |
| `ZetaLocal.lean` (namespace `ZetaLocal`) | local factorization of ζ at ρ ≠ 1 (`riemannZeta_local_factor`), `zetaAtOneFactor`, `neg_logDeriv_zeta_eventuallyEq_one` |
| `Exp.lean` | two derivative lemmas for affine complex maps |

All four import `Mathlib` only, compile (exit 0) with no `sorry`/`admit`/`native_decide`/
`axiom`; `#print axioms` of `RectTest.rectBoundary_eq_sum_residues`,
`ZetaLocal.riemannZeta_local_factor` and `ZetaLocal.neg_logDeriv_zeta_eventuallyEq_one`
is `[propext, Classical.choice, Quot.sound]`.  Rebuild:
`LEAN_PATH="$PWD:$LEAN_PATH" lean RectResidue.lean` (and similarly for `ZetaLocal.lean`,
`Exp.lean`, `TestRect.lean`).
