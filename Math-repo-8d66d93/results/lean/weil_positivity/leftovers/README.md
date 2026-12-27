# Leftovers from swarm `smxv585ng` (the explicit-formula round)

Files left by members whose run ended without a submission (the swarm's only accepted
submission was m5's half-line form, in `../halfline/`).  They are recorded here as found;
each was recompiled from a clean copy (exit 0) and all `#print axioms` lines are
`[propext, Classical.choice, Quot.sound]`.  None of these is an accepted submission.

| directory | member (direction) | files and main declarations |
|---|---|---|
| `m3_archimedean/` | m3 (d1) | `WeilArchimedeanIdentity.lean` (2503 lines, `import Mathlib` only, standalone): `WeilArch.archimedeanIdentity_from_gauss : GaussDigamma → WeilEF.ArchimedeanIdentity`, `archimedeanIdentity_general`, `archimedeanIdentity_from_arch_gauss`, `weilQ_eq_geometric_of_gauss`, `weil_criterion_geometric_of_gauss`; 60 `#print axioms` lines. `GaussDigamma` (the real-part form (4.5)) is the only hypothesis. `REPORT.md` |
| `m4_contour/` | m4 (d3) | `Contour.lean` (711 lines; imports `WeilEFBase` = copy of `../weil_explicit_formula.lean`): `re_neg_logDeriv_zeta_critical_line` — (3.5) unconditionally; `im_neg_logDeriv_zeta_critical_line_odd`; `two_mul_critLineIntegral_eq_archIntegral` — (3.6) given integrability; `sum_strip_weighted`; `explicitFormula31_of_hypotheses : MellinPerron → ContourShiftStrip → BallStripAgreement → CritLineIntegrable → WeilEF.ExplicitFormula31` |
| `m1_convergence/` | m1 (d4) | `WeilZeroConv.lean` + `ZeroCounting.lean` (imports `weil_explicit_formula`): `ZeroCountingBound := ∃ C > 0, ∀ T ≥ 2, #(zeroSet T) ≤ C T log T`; `norm_Phi_le`; `norm_Qtrunc_sub_le`; `tendsto_Qtrunc`; `weilConvergence_of_zeroCounting : ZeroCountingBound → WeilEF.WeilConvergence` |
| `m6_gaussian/` | m6 (d6) | `GaussianWeil.lean` (925 lines, imports `weil_explicit_formula`): Gaussian test function $e^{-au^2}$ — `phi_eq_exp`, `integral_archK_phi`, `archIntegral_gauss` (from `GaussDigammaCosine`), `gaussianGeometricSide_eq`, `gaussianExplicitFormula31_iff`, `gaussianExplicitFormula_iff_archXFull`, `tendsto_Qtrunc_gauss`; 17 `#print axioms` lines. `REPORT.md` |

Rebuild (from the respective directory; the base copy must be compiled first where it is
imported):

    cd m3_archimedean && lean WeilArchimedeanIdentity.lean
    cd m4_contour && lean -o WeilEFBase.olean WeilEFBase.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean Contour.lean
    cd m1_convergence && lean -o weil_explicit_formula.olean weil_explicit_formula.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean WeilZeroConv.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean ZeroCounting.lean
    cd m6_gaussian && lean -o weil_explicit_formula.olean weil_explicit_formula.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean GaussianWeil.lean
