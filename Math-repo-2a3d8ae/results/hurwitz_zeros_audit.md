# Audit report — swarm `smxih6wry` (m6 / d4, piece F)

Auditor's rule throughout: **a claim counts only if `lean <file>.lean` exits 0 and every
`#print axioms` in it reads exactly `[propext, Classical.choice, Quot.sound]`.** A file that exists,
or that mentions `#print axioms` in a comment, counts for nothing. Every file was compiled on a
**copy inside `audit/`**, so no teammate's directory was written to.

Tools here: `audit.py` (comment-stripping placeholder scan — `sorry`/`admit`/`axiom` searched in
*code*, nested `/- -/` and `--` comments removed), `crosscheck.py` (my own independent 40-digit
recomputation), `bridge.lean` (machine-checked comparison of the two reductions).

## 1. Static scan of the whole repository

**All 18 files in `results/` are clean**: no `sorry`, no `admit`, no `axiom` in code. Every textual
hit for those words is prose inside a docstring (the files' own audit notes). This corroborates the
project's header claim independently.

Of the swarm files, exactly one contains a placeholder in code: `.ultramath/smxih6wry/m4/probe4.lean`
line 12, a scratch probe — **not** a deliverable and not to be cited as evidence. Everything else is
clean.

## 2. Dynamic audit — compilation and axioms

| file | author | exit | time | `#print axioms` |
|---|---|---|---|---|
| `results/hurwitz_zeros_zeta18.lean` | project | **0** | 4.1 s | 4 lines, all clean |
| `.ultramath/smxih6wry/m1/lower_bound.lean` | m1 / d3 | **0** | 2.8 s | 6 lines: `six_le_N_of_six_zeros`, `N_mono`, `N_zero`, `six_le_N_of_six_windows`, `one_le_divisor_toNat`, `meromorphicOn_riemannZeta` — clean |
| `.ultramath/smxih6wry/m2/Certificate.lean` | m2 / d5 | **0** | 2.5 s | 6 lines: `ordinate_intervals_ordered`, `six_disjoint_intervals_below_T₀`, `cancellation`, `cancellation_one_percent`, `raw_branch_refutes_rvm`, `branch_shift` — clean |
| `.ultramath/smxih6wry/m3/rvm_reduction.lean` | m3 / d1 | **0** | 2.3 s | 5 lines: `theta_zero`, `RvM_branch_unique`, `N_thirtynine_five`, `RvM_iff_log`, `N_thirtynine_five_of_obligations` — clean |
| `.ultramath/smxih6wry/m3/zeta18_rvm.lean` | m3 / d1 | **0** | 5.2 s | 7 lines incl. `Z_one_eq_18_of_enclosures` — clean |
| `.ultramath/smxih6wry/m4/theta_branch.lean` | m4 / d2 | **0** | 2.6 s | 8 lines incl. `theta_hasDerivAt`, `theta_continuous`, `theta_eq_thetaPrincipal_of_avoids` — clean |
| `.ultramath/smxih6wry/m5/xi.lean` | m5 / d6 | **0** | 2.6 s | **no `#print axioms` in the file**; added on my copy: `xi_one_sub`, `xi_critical_line_real`, `xi_eq_zero_iff`, `differentiable_xi` — all clean |
| `.ultramath/smxih6wry/m6/N_thirtynine_five.lean` | m6 / d4 | **0** | 2.5 s | 9 lines, all clean |
| `.ultramath/smxih6wry/m6/bridge.lean` | m6 / d4 | **0** | 2.0 s | 6 lines, all clean |

## 3. The project file, re-verified

* exit 0, warnings only (deprecation/linter).
* `#print axioms HurwitzConcrete.Z_one_eq_18_of_rvm` → `[propext, Classical.choice, Quot.sound]`.
* Headline statement, line 1854, verbatim:
  `theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18 := Z_one_eq_18' Zreal_eq_six hRvM`.
* `N` at lines 449–451; `W` at line 82 (`HurwitzZerosAudit.W`; `open Set` at line 77; identical text
  also at `results/hurwitz_zeros_stability.lean:1342`).

## 4. The assembled chain (m3 / d1)

`m3/zeta18_rvm.lean` is the project file plus the piece-B+C tail. Verified by `diff`: the **only**
difference is that the three `#print axioms` lines at 1859–1861 of the project file are replaced by
the appended block (1859–2071). Nothing was weakened; the copy is otherwise byte-identical, so
`Z_one_eq_18_of_enclosures` really is about the project's own `Z`, `N`, `W`, `ZetaA_one`:

```lean
theorem Z_one_eq_18_of_enclosures
    (hθ : theta 39.5 6 / Real.pi ∈ Set.Ioo (5.1 : ℝ) 5.2)
    (ha : Complex.arg (zetaCritical 39.5) / Real.pi ∈ Set.Ioo (-0.2 : ℝ) (-0.1))
    (hrvm : RvM 6 39.5) : Z 1 = 18
```

**That is the swarm's answer to the brief**: `Z 1 = 18` now follows from Riemann–von Mangoldt at
`T = 39.5` plus two 1 %-accuracy enclosures, with the arithmetic proved and no placeholders.

## 5. The two reductions are the same statement (machine-checked)

`bridge.lean` imports m3's file and mine (as `.olean`s) and proves by definitional equality:

* `N_agrees : @HurwitzRvM.N = @HurwitzConcrete.N := rfl` — the two verbatim copies of the project's
  `N` are the **same function**; `W_agrees := rfl` likewise.
* `RvM_agrees (k T) : HurwitzConcrete.RvM (fun T => HurwitzRvM.theta T k) T ↔ HurwitzRvM.RvM k T :=
  Iff.rfl` — the same proposition at the same branch.
* `cross_check (hθ) (ha) (hrvm : HurwitzRvM.RvM 6 39.5) : HurwitzConcrete.N 39.5 = 6` — m3's theorem
  transported gives my `N`.
* `theta_zero_agrees : HurwitzConcrete.thetaPV 0 = HurwitzRvM.theta 0 0` (both `= 0`).

Caveat found while bridging (harmless, worth recording): `HurwitzRvM.theta`'s argument is written
`(1/4 : ℝ) + …`, mine `1/4 + …` at type `ℂ`. Equal (`push_cast; ring`) but **not** definitionally
equal, so a future cross-file `rfl` needs that cast step.

## 6. Statement-fidelity spot checks

* **m5's `xi` is Riemann's ξ, despite appearances.** The definition is
  `xi s = s*(s-1)/2 * completedRiemannZeta₀ s - (s-1)/2 + s/2`, and `-(s-1)/2 + s/2 = 1/2`, which
  looks like ξ + ½. It is not: Mathlib has
  `completedRiemannZeta s = completedRiemannZeta₀ s - 1/s - 1/(1-s)`, so the corrections are exactly
  the pole-removal terms and `s(s-1)/2 * (1/s + 1/(1-s)) = -1/2`. Hence
  `xi s = s*(s-1)/2 * completedRiemannZeta s` for `s ≠ 0,1` (m5's own
  `xi_eq_mul_completedRiemannZeta`) and `xi 0 = xi 1 = 1/2`, Riemann's normalisation. Faithful.
* **m2's `raw_branch_refutes_rvm` is not vacuous**: its hypothesis `thetaRaw/π < −6.85` is true
  (`−6.85398…`), and the theorem correctly shows that the raw principal branch would give
  `N 39.5 = −6`, contradicting `0 ≤ N`. That is the sharpest statement of why the branch matters.
* **m1's `six_le_N_of_six_zeros`** takes six *distinct* real ordinates in `(0, T]`, each an actual
  zero of `ζ` on the critical line, and concludes `6 ≤ N T` for `T ≤ 79/2`. Faithful to what the
  six-disc programme must produce; the discs themselves are not certified in Lean.
* **m4's `theta_branch.lean`** proves the derivative and the branch dictionary where the path avoids
  the slit plane — the honest version of piece A.

## 7. Independent numerical cross-check (mine, not a substitute for d5's certificate)

`crosscheck.py`, 40 digits, 400 000-point scan:

```
k (crossings of Γ(1/4+iT/2) with the negative real axis on (0,39.5]) = 6
thetaPV(39.5)/pi            = -6.8539812905751408084833577857414
thetaPV(39.5)/pi + 2k       =  5.14601870942485919151664221426  (= classical theta/pi)
arg zeta(1/2+39.5i)/pi      = -0.14601870942485919151664221425
theta(0), principal branch  =  0            (Gamma(1/4) = 3.62560990822)
|zeta(1/2+39.5i)|           =  1.73085191155
theta/pi + 1 + arg/pi       =  6.00000000000000000000000000000
```

Both enclosures hold with margin `0.046`/`0.054`, and the principal-branch form
`thetaPV 39.5/π ∈ (−6.9, −6.8)` holds with the same margins. The exact cancellation to 40 digits is
itself a consistency check: by Riemann–von Mangoldt that sum *is* `N 39.5 = 6`.

## 8. Verdicts

| piece | owner | verdict |
|---|---|---|
| A — theta, branch, derivative, `θ(0)=0` | m4 / d2 | **holds** (clean) |
| B — RvM as a statement | m3 / d1 | **holds as a statement**; proving it is Backlund |
| C — the arithmetic | m3 / d1, m6 / d4 | **holds twice, independently**, machine-checked to be the same statement |
| D — numerical certificate | m2 / d5 | certificate + `Certificate.lean` clean |
| E — `6 ≤ N 39.5` | m1 / d3 | **reduction holds**; the six discs are not certified in Lean |
| F — audit and assembly | m6 / d4 | this report, `bridge.lean`, `N_thirtynine_five.lean` |
| G — xi as the real form | m5 / d6 | **holds**, faithful to Riemann's ξ |

## 9. Two cautions for whoever writes the final summary

1. **`RvM 6 39.5` is not literally Backlund's theorem.** The `6` is branch *data*
   (`theta T k = thetaPrincipal T + 2πk`), so it carries both Backlund and the winding number `k = 6`.
   Same for `ThetaBound := theta 39.5 6/π ∈ (5.1,5.2)`, whose content is
   `thetaPrincipal 39.5/π + 12 ∈ (5.1,5.2)`. My `thetaPV_hypothesis_iff` splits the two explicitly.
2. **`Z 1 = 18` is conditional.** Nothing in this run proves `RvM` or either enclosure, so nothing
   proves `Z 1 = 18` unconditionally. A summary that drops the hypotheses would be false.

## 10. Remaining work, in full

(i) Backlund's theorem at `T = 39.5`; (ii) rigorous Lean enclosures of `Γ(1/4+19.75i)` and
`ζ(1/2+39.5i)`; (iii) the winding number `k = 6`; (iv) six Rouché discs — needed only if one wants
to replace the *lower* halves of the enclosures by an explicit-zero lower bound, which
`N_thirtynine_five_of_lower` shows suffices.
