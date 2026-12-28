# Independent audit report — Task A4 / B4

> **Addendum (19 December 2026).** This audit was written when the fibre identity (12.6) was still the single missing Lean input. It has since been proved unconditionally in Lean (`results/lean/kk_fibre_complete/Completion.lean`, `FibreGlue.fibreIdentity_final`), and the statements listed below as conditional on `hcard` are now unconditional (`FibreGlue.amplitude_phi_Phi_final`, `FibreGlue.amplitude_summary_final`, `FibreGlue.orbitZ_eq_zetaL_final`). Task B (Weil positivity) was statement-only in Lean at the time of writing; it has since been formalised (zero-side core, 20 December 2026, swarm `smxv44sf4`, `results/lean/weil_positivity/`: `weil_explicit_formula.lean`, `zero_structure.lean`, `weil_positivity_mult.lean`, `Audit.lean`, `Legendre16.lean`) — see the §8 "Lean status" in `kk-weil-explicit-formula.md`. The explicit formula (3.1)/(3.2), convergence of the zero sum and Weil's converse remain named hypotheses; the archimedean identity (4.3) was proved unconditionally on 20 December 2026 (swarm `smxv6hr2s`, five independent proofs in `results/lean/weil_positivity/unconditional/`), and hence so is the half-line form (3.7).


**Member:** m5 (direction d4), swarm `smxuwhn05`.
**Scope:** statement audit and numerical falsification of the Task A (r = φ amplitude)
and Task B (Weil positivity) claims in the kk notes against the Lean files in
`results/lean/`.  This is an audit-only deliverable: no new main theorem is claimed here.

**Environment.** Lean 4.33.1 (`x86_64-unknown-linux-gnu`, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), repo HEAD `ef81062`, 4 cores / 15 GB.
All Lean files were copied verbatim into `lean_audit/` (SHA-256 equal to the
originals, see `compile_summary.txt`) and compiled there with `lean <file>.lean`.

**Files produced** (copies in `results/kk_audit_lean/`; the `lean_audit/` copies of the 13 audited files are not duplicated — they are verbatim copies of `results/lean/*.lean`).**

| file | contents |
|---|---|
| `REPORT.md` | this audit report |
| `audit_numerics.py`, `audit_numerics.out` | independent mpmath/numpy audit of Task A constants, sums, fibre count, orbit law, Φ/S bounds |
| `audit_weil.py`, `audit_weil.out` | independent mpmath audit of the Task B explicit formula, Q(f) Gaussian identities, archimedean identity (4.3), half-line formula (3.7) |
| `compile_summary.txt` | machine-generated compile/sha/axiom table |
| `audit_orbit.lean`, `audit_orbit.out` | copy of `amplitude_phi.lean` plus machine-checked corrected Result 9 (4.3): `V`, `V_pos_of_chamber`, `X_mul_V`, `A_add_X_div_sqrt5`, `Z_shift`, `eta_iter_corrected`, `inv_sqrt5_ne_inv_two_phi` (exit 0, standard axioms) |
| `lean_audit/` (not copied here) | verbatim copies of the 13 audited `results/lean/*.lean` files, their `.out` compile logs (with `#print axioms`), and `compile_summary.txt` |
| `k1_rerun.out`, `k2_rerun.out`, `k3_rerun.out`, `weil_certificates_rerun.out`, `positivity_matrix_rerun.out` | reruns of the committed scripts; byte-identical to `results/kphi_out/*` and `results/kk_weil_*_output.txt` (modulo timing lines) |

---

## 0. Executive summary

1. **All 13 relevant Lean files in `results/lean/` compile with exit 0** under Lean
   4.33.1, contain no `sorry`/`admit`/`native_decide`/`axiom`, and every `#print axioms`
   block is a subset of `[propext, Classical.choice, Quot.sound]` (a few declarations
   use strictly smaller subsets: `propext` or `propext, Quot.sound`).  Details in §1.
2. **The task premise "the existing material does not prove the O(1) remainder nor the
   orbit-sum identity" is correct for `amplitude_phi.lean` alone, but incomplete for
   the repository.**  `results/lean/` also contains files committed on 2026-12-13 by
   the earlier swarm `smxls1zqg`:
   * `Step4_closed.lean` and `Step4_complete.lean` prove **Step 4 unconditionally**
     (`step4_closed`, `step4_one_theorem`): an explicit existence statement of the
     constant `C₀` in `|Φ(T) − (T/2logφ)·Σ_*| ≤ C₀`;
   * `ray_zeta_step1.lean` proves **Step 1** (`Φ = (π⁶/945)·raySum`, the axis sum
     `= π⁶/945`, and the both-signs identity `PhiTwo = 2·Phi`);
   * `step5_chi5.lean` proves the **analytic half of Step 5** (`L(3,χ₅)ζ(3)` as the
     Dirichlet series of the divisor sum) and reduces the lattice-sum identity
     `Σ_{d∈D} N(d)^{-3} = ζ(3)L(3,χ₅)` to the single **geometric fibre identity (12.6)**
     `#{d∈D : N(d)=N} = Σ_{e|N} χ₅(e)`, which is still an explicit *hypothesis*
     `hcard` in `sum_over_D_inv_cube`;
   * `A1_fibre_bound.lean`, `A2_summable.lean`, `A3_orbit_tail.lean`,
     `A1_lem_onet.lean`, `Step4Assembly.lean` are the pieces merged into Step 4.
   **Consequently the exact amplitude value is not yet a single unconditional Lean
   theorem**, but the only missing arithmetic input is (12.6) (or an equivalent direct
   proof of the orbit sum).  The numerical evidence for (12.6) and for the orbit sum
   is overwhelming: exhaustive verification for all `N ≤ 200000` (0 mismatches) and a
   direct lattice sum agreeing with `ζ(3)L(3,χ₅)` to `1.6·10⁻¹⁷` with rigorous tail
   `2.5·10⁻¹⁷` (§2.6).
3. **Task B has no committed Lean formalisation in `results/lean/`**: a grep for
   `RiemannHypothesis`, `riemannZetaZeros`, or `riemannZeta` finds no file about the
   Weil form (only `step5_chi5.lean` uses `riemannZeta 3` for ζ(3) and the
   `twisted_open_*` files belong to a different project).  The B1–B4 statements are
   therefore "statement only / not formalised in the audited repository"; a
   current-swarm file by m1 was still being written during this audit (snapshot in §4).
4. **Every numerical certificate in the notes was independently reproduced.**
   * Constants: `ζ(3)L(3,χ₅) = 1.027548011741670448121483…`,
     `A = 5√5/(8φ³) = 0.32991502812526287948853…`,
     `Σ_* = 0.33900353119381115742225…`,
     `a_η = 0.70447880442634964755768…` (55 dps; all agree with the notes except the
     typos in §2.7).
   * `Φ(T)`/`S(k)` table and the bounds `0.404104…`, `0.808208…` verified on the grid
     and against the constants `c_φ, E_drift, Θ, E_extra`.
   * Weil explicit formula (3.1)/(3.2): residuals `7.4·10⁻³⁵`, `1.1·10⁻⁴⁴`,
     `7.0·10⁻⁴⁶` for `a = 0.5, 1, 2` (matching Table 3.1).
   * Prime-only formula (4.7) vs zeros (4.10): agreement to `10⁻⁴⁵` for
     `a = 2, 3, 5, 10` (matching Table 4.1).
   * Archimedean identity (4.3): residual `4.5·10⁻³³` with a compactly supported
     C¹⁵ test function; Gaussian (4.6): residual `1.1·10⁻⁴⁵`.
   * Half-line formula (3.7): residual `8.0·10⁻¹⁷`.
   * The positivity-matrix script and the Weil-certificate script rerun byte-identically.
5. **Errata found in the notes** (details §2.7 and §3.5):
   * `kk-rphi-cone-sums.md` eq. (4.3): denominator `√5(p₀−ψq₀)` must be
     `2φ(p₀−ψq₀)`; the printed formula is inconsistent with
     Result 2 (2.5), with the note's own `|δ₁| ≤ 0.0230664591` in (3.10), and with the
     exact orbit law.
   * `kk-rphi-normalisation.md` lines 40–42 and 96: last 2–4 digits of `ζ_K(3)`,
     `a_η`, `Σ_*`, `4a_η` are wrong (e.g. `a_η` printed `…96622` instead of
     `…964755768…`).
   * `kk-modular.md` line 104 says the zero sum is "not absolutely convergent",
     contradicting `kk-weil-explicit-formula.md` line 122 ("absolutely convergent for
     `F ∈ C_c^∞`"); the latter is correct for smooth compactly supported (and
     Schwartz) test functions.
   * `kk-rh.md` lines 74–75 claim `P(s)` is real on the real axis because a continuous
     branch of `log ζ` is real on `(0,∞)`; actually `ζ(s) < 0` on `(0,1)`, so the
     analytic continuation of `P` has a nonzero imaginary part.  The tables in
     `kk-rh.md` and `kk-weil-explicit-formula.md` are **real parts** `Re P(s)`
     (verified: principal/continued values differ by `+iπ` on `(1/2,1)`, and by
     `+iπ/6` at `s = 1/4`).
   * Normalisation factor 2 and the `Σ_*` typo: `kk-rphi`'s correction (i) about
     a missing `φ^{-3}` in `kk-phi-lean.md` is **stale** — the current
     `kk-phi-lean.md` line 181 has `5√5/(8φ³)`, which is correct.
   * `kk-phi-lean.md` line 184 wording on the `0.42` bound vs threshold `1.1242` is
     imprecise (see E4).
   * `kk-weil-explicit-formula.md` R9 says "unconditionally, Q(f)>0" for the 16-mode
     Legendre matrix; §7.3 correctly calls it a numerical certificate; no interval
     proof is supplied (see F4).

---

## 1. Lean inventory, compile and axiom audit

**Command used for every file:** `cd lean_audit && lean <file>.lean > <file>.out 2>&1`
(copies are SHA-256 identical to `results/lean/<file>`).
**Exit status: 0 for every file.**  No `sorry`, `admit`, `native_decide`, or `axiom`
occurs in any audited source (comments excluded, see `compile_summary.txt`).

| file | lines | origin (commit, 2026-12-13 unless noted) | `#print axioms` blocks | distinct axiom sets |
|---|---:|---|---:|---|
| `phi_rapidity.lean` | 276 | pre-existing (Dec 9/11) | 11 | `[propext, Classical.choice, Quot.sound]` |
| `amplitude_phi.lean` | 768 | `6413183` | 32 | allowed; `M_bijective: [propext, Quot.sound]`, `N_M: [propext]` |
| `phi_reciprocity.lean` | 351 | `097d9cf` | 15 | allowed |
| `phi_refuted.lean` | 418 | `097d9cf` | 29 | allowed |
| `A1_fibre_bound.lean` | 335 | `smxls1zqg` | 22 | allowed |
| `A1_lem_onet.lean` | 633 | `097d9cf` | 35 | allowed |
| `A2_summable.lean` | 667 | `smxls1zqg` | 54 | allowed; `mem_fibre: [propext]` |
| `A3_orbit_tail.lean` | 1331 | `smxls1zqg` | 41 | allowed |
| `Step4Assembly.lean` | 1442 | `smxls1zqg` | 67 | allowed; `M_bijective`, `N_M` as above |
| `Step4_closed.lean` | 1957 | `7d140ab` | 14 | allowed |
| `Step4_complete.lean` | 2018 | `0077913` | 40 | allowed; `M_bijective`, `N_M` as above |
| `ray_zeta_step1.lean` | 1311 | `06ce5db` | 71 | allowed |
| `step5_chi5.lean` | 438 | `32e63ee` | 20 | allowed |

The full per-declaration `#print axioms` output is in `lean_audit/*.out`; the
machine summary (including SHA-256 comparison with the originals) is
`compile_summary.txt`.  All axiom sets are subsets of
`{propext, Classical.choice, Quot.sound}`; the only smaller ones are
`GoldenAmplitude.M_bijective` (`[propext, Quot.sound]`), `GoldenAmplitude.N_M`
(`[propext]`), and `GoldenAmplitude.mem_fibre` (`[propext]`).

**Structural caveat (important for composition).**  `results/lean/` has no Lake
module path and the files cannot be imported together: every file re-declares the same
`GoldenAmplitude`/`GoldenAmplitude` namespace names and copies the definitions from
`amplitude_phi.lean` verbatim.  Each file is individually checked, but the full
Theorem 13.1 statement is not the statement of any single file; a glue file is needed
to compose Step 1, Step 4, Step 5, the factor 2 and the `T ↔ k` dictionary.  (At audit
time m3 was building such a glue file; see §4.)

---

## 2. Task A — statement audit against `kk-phi-lean.md` §4 and `kk-rphi-cone-sums.md`

### 2.1 Normalisation dictionary (all identities checked numerically, 55 dps)

Definitions used in the notes and in the Lean files:

* `q(n₀,n₄) = n₄² − φ² n₀²`, `η = artanh(φ n₀/n₄)`; in Lean `(p,q)=(n₄,n₀)`,
  `Q(p,q) = p² − φ² q²`, `X = p − φq`, `A = p + φq`, `Z = A/X = e^{2η}`,
  `eta = log Z / 2`, `Nform(p,q) = p² − pq − q²`, `Qinf = Q + X²/√5`.
* One-sign chamber `C = {q ≥ 1, p > φq}` (Lean `Chamber`), both-sign chamber
  `n₄ > φ|n₀|`, axis `n₀ = 0`; literal cone `n₄ > k|n₀|` with `k > φ`.
* Fundamental domain `D = {q ≥ 1, p ≥ 2q}` (Lean `Fund`), `M(p,q) = (2p+q, p+q)`.

| quantity | value / identity | check |
|---|---|---|
| `φ = (1+√5)/2` | `1.61803398874989484820…` | — |
| `log φ` | `0.48121182505960344750…` | — |
| `ζ(3)` | `1.20205690315959428540…` | — |
| `L(3,χ₅)` | `5⁻³[ζ(3,1/5)−ζ(3,2/5)−ζ(3,3/5)+ζ(3,4/5)] = 0.85482476664854301024…` | Hurwitz = period-5 block sum to 55 dps |
| `ζ(6)` | `π⁶/945 = 1.01734306198444913971…` | exact |
| `𝒵 := ζ(3)L(3,χ₅)` | `1.02754801174167044812…` | exact identity |
| `A := (2φ/√5)⁻³ = 5√5/(8φ³)` | `0.3299150281252628794885…` | identity |
| `Σ_* := A𝒵` | `0.3390035311938111574223…` | identity |
| `a_η := Σ_*/log φ` | `0.7044788044263496475577…` | identity |
| `4a_η` | `2.81791521770539859023…` | identity |
| `4A/log φ = 5√5/(2φ³ log φ)` | `2.74236842026398022492…` | identity |
| `A/log φ` (single primitive orbit `(2,1)`) | `0.68559210506599505623…` | identity |
| Fibonacci stratum `ζ(6)A/log φ` | `0.697482371440204…` | identity; fraction `ζ(6)/𝒵 = 0.990068639…` |

**Factor-2 / normalisation dictionary (the main source of error in this subject).**

| object | definition | asymptotic | slope |
|---|---|---|---|
| `Φ(T)` (Lean `chamberSum T`, `Phi T`) | `Σ_{q≥1, p>φq, η(p,q)<T} Q(p,q)^{-3}` (one sign) | `T·Σ_*/(2 log φ) + O(1)` | `a_η/2 = Σ_*/(2 log φ) = 0.3522394022…` |
| both-signs chamber `Φ^{ch}(T)` | `ζ(6) + 2Φ(T)` | `a_η T + O(1)` | `a_η = 0.7044788044…` |
| literal cone `S(k)` | `Σ_{n₄>k|n₀|} q(n₀,n₄)^{-3}` | `ζ(6) + a_η·artanh(φ/k) + O(1)` | `a_η` |
| `k ↔ T` | `T = artanh(φ/k) = ½ log((k+φ)/(k−φ))`; `k = φ coth T` | `T→∞ ⇔ k↓φ` | — |
| `Φ` vs `S` | `S(k) = ζ(6) + 2Φ(artanh(φ/k))` for `k > φ` | — | factor 2 |

The axis `n₀ = 0` contributes `Σ_{m≥1} m^{-6} = ζ(6)`.  The note's `Σ_*` is the
`Q_∞`-sum `Σ_{d∈D} Q_∞(d)^{-3} = (2φ/√5)^{-3} Σ_{d∈D} N(d)^{-3}`; `a_η = Σ_*/log φ`
is the slope of the **both-sign** chamber/cone sum, while the one-sign `Φ` has slope
`Σ_*/(2log φ)`.  All Lean files in `results/lean` define `chamberSum`/`Phi` as the
**one-sign** sum; the factor 2 is supplied separately by `ray_zeta_step1.PhiTwo_eq_two_mul_Phi`.
No double-counting of `ζ(6)` occurs when `Σ_{d∈D}` includes all pairs (the ray
multiplicity is already inside `Σ_D N(d)^{-3} = ζ(6) Σ_{primitive} N^{-3}`).

### 2.2 Claim-by-claim matrix for `kk-phi-lean.md` §4

Line numbers refer to the current `results/kk-phi-lean.md`.

| # | claim in the note (line) | Lean declaration (file) | status | verdict |
|---|---|---|---|---|
| 1 | `q = n₄² − φ²n₀²`, chamber `n₄ > φ|n₀|`, `η = artanh(φ|n₀|/n₄)` (169–171) | `Q`, `Chamber`, `eta` (`amplitude_phi.lean`) | proved defs | matches for one sign; `|n₀|` handled by `mirror` in `ray_zeta_step1` |
| 2 | `a_η = lim_T T⁻¹Σ_{0<η<T}q⁻³ = 5√5/(8φ³logφ)ζ(3)L(3,χ₅) = 0.704478…` (169–175) | algebraic constant `amplitude_constant`; limit only via `chamberSum_div_tendsto_closed` + `sum_over_D_inv_cube` with hypothesis `hcard` | **conditional / split** | no single unconditional theorem states the exact value; see §2.5 |
| 3 | `Φ(T) = T/(2logφ)Σ_* + O(1)` (180–181) | `step4_closed`, `step4_one_theorem`, `chamberSum_div_tendsto_closed` (`Step4_closed.lean`, `Step4_complete.lean`) | **proved** (existence of `C₀`; one-sign) | statement matches exactly (one-sign `Φ`, `Delta = 2 log φ`); no numerical value of `C₀` is claimed by these Lean theorems |
| 4 | `S(k) = ζ(6) + a_η T + O(1)`, `T = artanh(φ/k)` (182) | not in `results/lean`; m3's `glue.lean` in progress | **not formalised** in committed files | `ray_zeta_step1` has `PhiTwo = 2 Phi`, `hasSum_axis_zeta_six`; T↔k and literal `S(k)` missing |
| 5 | `O(1)` bounded by `0.42` for `T ≥ 1.1242`, by `1.6` throughout (184) | not in Lean | **not formalised** | mathematically proved in `kk-rphi` Result 7 (0.404104/0.808209); see E4 for the wording of the threshold |
| 6 | partition `C = ⊔_{k≥0} M^k D` (186–190) | `chamber_decomposition`, `M_chamber`, `Fund.not_M_chamber`, `exists_fund_iter`, `fund_iter_unique` (`amplitude_phi.lean`) | **proved** | exact statement, `∃! w` form |
| 7 | orbit law `x_k = xφ^{-2k}`, `z_k + 1/√5 = φ^{4k}(z+1/√5)`, `Q_k = x²(z + 1/√5(1−φ^{-4k})) → Q∞ = (2φ/√5)N` (190–198) | `X_iter`, `E_M`, `E_iter`, `Z_iter`, `Z_iter_formula`, `Q_iter`, `Qinf_eq`, `Qinf_eq_paper`, `Q_monotone`, `Q_tendsto` (`amplitude_phi.lean`) | **proved** | exact; `Q_iter` is the exact error form `Qinf − X²/(√5 φ^{4k})` |
| 8 | counting: orbit meets `{η<T}` in `T/(2logφ)+O(1)` points uniformly in `d` (199–200) | `eta_bounds`, `eta_strictMono`, `count_bounds` (`amplitude_phi.lean`); `Fund.eta_le` (`A3_orbit_tail.lean`) | **proved** | `count_bounds` gives error `[(T−η_d)/(2logφ)−2, (T−η_d)/(2logφ)+1]`; boundedness of `η_d` on `D` gives the uniform `T/(2logφ)+O(1)` |
| 9 | arithmetic `#{d∈D : N(d)=N} = Σ_{e|N}χ₅(e)` (203–206) | only hypothesis `hcard` in `step5_chi5.sum_over_D_inv_cube`; no proof | **not proved in Lean** (numerically verified to `N≤200000`, §2.6) | missing arithmetic input (12.6) |
| 10 | orbit sum `Σ_{d∈D}N(d)^{-3} = ζ(3)L(3,χ₅)` (206–207) | not proved; `step5_chi5.sum_over_D_inv_cube` conditional on `hcard` + `hsumm` (`hsumm` is proved by `A2_summable.summable_nform_inv_cube`) | **conditional** | analytic half `ζ(3)L` is proved (`hasSum_fibreCount_w`, `tsum_divisorSum_inv_cube`); geometric half missing; numerical verification §2.6 |
| 11 | combining `a_η = (2φ/√5)^{-3}ζ(3)L(3,χ₅)/logφ` (208–209) | `amplitude_constant`, `Qinf_cube_eq`; no assembled theorem | **conditional on #9/#10** | algebra checked; see §2.5 |
| 12 | Fibonacci stratum `p=2q` contributes `ζ(6)(2φ/√5)^{-3}/logφ = 0.6974824`, remaining 1.0% (211–213) | `Q_smul_inv_cube`, `eta_smul`; numerical only | partially proved / cosmetic | `ζ(6)` factor is inside `Σ_D`; fraction `1−ζ(6)/𝒵 = 0.993…%` |
| 13 | tables of `q_{2m}`, `η` spacing (§2–§3) | `qFib_closed`, `qFib_exact`, `qFib_bound`, `E_eq`, `E_closed`, `Epos`, `Etwo_ratio`, `rapidity_spacing`, `eta_spacing`, `sub_G`, `abs_sub_G` (`phi_rapidity.lean`) | **proved** | table values reproduced by `audit_numerics.py` §F; note `qFib_exact` is the 11th theorem |
| 14 | `a_η = 0.7044788044263496` "proved to 10⁻²⁰" (247) | no Lean numeric theorem | **not formalised** | numeric true (`…964755768…`); `phi_refuted.numeric_value` only checks a product |

### 2.3 Claim-by-claim matrix for `kk-rphi-cone-sums.md`

| result | statement | Lean status in `results/lean` | verdict |
|---|---|---|---|
| Result 1 (2.1) | exact model/norm identity `q_mod = (2r/(r−r'))Q − ((r+r')/(r−r'))(p−rq)²` | special case implicit in `Q_eq_A_mul_X`, `Qinf_eq` (`r=φ`); general `r` not formalised | φ-case proved; general case m2 `GeneralConeSum.lean` in progress |
| Result 2 (2.2)–(2.5) | orbit law, `Q_k`, `η_k = k log ε + θ_d + δ_k` | φ-case `X_iter`, `E_iter`, `Z_iter`, `Q_iter`; `η_k` formula not in Lean | φ-case identities proved; `δ_k` formula has typo (E1) |
| Result 3 | fundamental-domain partition `C = ⊔ M^k D` | φ-case `chamber_decomposition` | proved at φ; general partition in progress (m2) |
| Result 4 (2.6)–(2.8) | `Φ^one = W_r/logε · T + O(1)`, `a_η=2W_r/logε`, box sums | φ-case limit `chamberSum_div_tendsto_closed`; `W_r` general not formalised | φ-case limit proved; general not |
| Theorem 5 (3.3)–(3.6) | general quadratic `Φ^one_r(T) − (W/logε)T = −c_r+F_r+D_r`, `a_η(r)=2W/logε` | not formalised | m2 in progress (d5); φ specialisation follows from Step4 |
| Theorem 6 (3.8)–(3.9) | Mellin/Abel pole `sZ_r(s) → W/logε = a_η/2` | not formalised | statement only |
| Result 7 (3.10)–(3.12) | explicit constants `0.404104`, `0.808209`, `c_φ, E_drift, Θ, E_extra` | not formalised; `step4_closed` gives only `∃C₀` | analytic proof + numerics in note; numbers reproduced |
| Result 8 (4.1) | `Σ_{d∈D}Q(d)^{-3} = ζ(3)L(3,χ₅)` | not proved; analytic half `step5_chi5`; numeric checked | missing (12.6); m4/d2 in progress |
| Result 9 (4.2)–(4.3) | exact orbit law at φ, `θ_d`, `δ_k` | (4.2) matches `Q_iter`/`X_iter`; (4.3) not in Lean and printed with a wrong constant | (4.2) proved; (4.3) typo E1 |
| Result 10 (5.1) | staircase envelope `|S(k)−ζ(6)−a_η artanh(φ/k)| ≤ 0.808209` | `PhiTwo_eq_two_mul_Phi` + `step4_closed` gives O(1) without explicit constant; jump formula not Lean | conditional / not fully formalised |
| Result 11 (6.1)–(6.4) | exact `√D` identity and oscillation bound `ζ(6) ≤ osc Ψ_D ≤ S_D` | not formalised | statement only; note itself labels `osc = ζ(6)` numerical |
| Result 12 (6.5) | certified table for 16 `√D`, tail bound | not formalised | script output reproduced byte-identically (`k3_rerun.out`) |
| Result 13 (6.6) | closed forms `S_D` | not formalised (some labelled numerical) | statement only |
| Result 14 (6.7) | shift identity `a_η(r+k) = (r/(r+k))³ a_η(r)` | `phi_refuted.lean` proves the arithmetic `φ ↔ 3−φ` ratio meta-statement, not the analytic shift law | general statement not formalised |
| Result 15 | three non-square-root examples | not formalised | statement only |

### 2.4 Exact Lean statements of the headline results (quoted from the audited files)

* `amplitude_phi.lean` (Steps 2–3): `chamber_decomposition :
  ∀ v, Chamber v → ∃! w : ℕ × (ℤ × ℤ), Fund w.2 ∧ v = M^[w.1] w.2`;
  `Q_iter : Q (M^[k] v) = Qinf v − X v ^ 2 * invS5 / φ ^ (4 * k)`;
  `Qinf_eq : Qinf v = 2 * φ * (Nform v : ℝ) * invS5`;
  `count_bounds` (error between `−2` and `+1` around `(T − eta v)/(2 log φ)`);
  `Q_smul_inv_cube : (Q (m*v))⁻¹^3 = ((m:ℝ)⁻¹)^6 * (Q v)⁻¹^3`;
  `amplitude_constant : (2*φ/√5)⁻¹^3 * (2/(2*log φ)) = 5√5/(8φ³ log φ)`.
* `A1_fibre_bound.lean`: `fibreCount_le_sqrt_add_one :
  (fibreCount N : ℝ) ≤ Real.sqrt N + 1` (and sharper `≤ Nat.sqrt N`).
* `A2_summable.lean`: `summable_nform_inv_cube`,
  `summable_Qinf_inv_cube`, `tsum_Qinf_inv_cube_eq` (factor `(2φ/√5)⁻³`).
* `A3_orbit_tail.lean`: `orbit_tail_bound_T` (per-orbit error
  `≤ (3·invS5·φ⁴/(φ⁴−1)+2)·Q(d)⁻³`), `summable_Nform_inv_cube`,
  `step4_per_orbit_tail` (bundles the bound and all three summabilities).
* `Step4_closed.lean`: `step4_closed :
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
    |chamberSum T − T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)| ≤ C₀`,
  `step4_closed_Nform` (same with `(2φ/√5)⁻³ * Σ_D N(d)⁻³`),
  `chamberSum_div_tendsto_closed` (limit `Φ/T → (Σ Qinf⁻³)/Delta`).
* `Step4_complete.lean`: `step4_one_theorem` (same as `step4_closed_Nform`, one
  theorem, no hypotheses); `step4_assembly_Nform_input` (conditional version).
* `ray_zeta_step1.lean`: `hasSum_axis_zeta_six` (axis weight `= π⁶/945`),
  `Phi_eq_zeta_six_mul_raySum_unconditional :
    Phi T = (π^6/945) * raySum T`,
  `PhiTwo_eq_two_mul_Phi : 0 < T → PhiTwo T = 2 * Phi T`.
* `step5_chi5.lean`: `hasSum_fibreCount_w`,
  `tsum_divisorSum_inv_cube : ∑' N, (∑ e ∈ N.divisors, χ₅ e) * w N = Lchi5 * Lzeta3`,
  `sum_over_D_inv_cube` **with hypotheses**
  `(hcard : ∀ N, Nat.card {d // Fund d ∧ Nform d = N} = fibreCountR N)`
  and `(hsumm : Summable (fun d => ((Nform d)^3)⁻¹))`.

### 2.5 Precisely what is proved, conditional, and not formalised (Task A)

**Proved unconditionally in `results/lean`:**

* Steps 2–3 of Theorem 13.1 at `r=φ`: chamber decomposition, orbit laws, rapidity
  bounds/counting, finiteness (Steps 2–3 in `amplitude_phi.lean`, `A1`–`A3`).
* Step 1: ray decomposition `Φ = ζ(6)·raySum`, the axis `ζ(6)`, and
  `PhiTwo = 2Φ` (`ray_zeta_step1.lean`).  (The literal `S(k)` and `T=artanh(φ/k)`
  dictionary are not in committed files.)
* Step 4: the `O(1)` remainder `|Φ(T) − T/(2logφ)·Σ_D Q∞(d)⁻³| ≤ C₀` for `T ≥ 1`,
  **unconditionally** in `Step4_closed.lean` / `Step4_complete.lean` (existence of
  `C₀`; no numerical value).
* The analytic half of Step 5: `L(3,χ₅)ζ(3)` is the Dirichlet series of
  `N ↦ Σ_{e|N}χ₅(e)` (`step5_chi5.lean`).
* Fibonacci/rapidity identities (`phi_rapidity.lean`); algebraic constant
  `amplitude_constant`.

**Conditional (explicit hypotheses):**

* The exact amplitude value
  `a_η = 5√5/(8φ³logφ) ζ(3)L(3,χ₅)` and the limit `Φ(T)/T → Σ_*/(2logφ)` follow
  from Step 4 + Step 1 + the orbit-sum identity `Σ_D N(d)⁻³ = ζ(3)L(3,χ₅)`.  In
  `step5_chi5.lean` the orbit-sum identity is `sum_over_D_inv_cube` with the single
  geometric hypothesis `hcard` (12.6) (and `hsumm`, which A2 proves unconditionally).
  No single Lean theorem assembles the final number.

**Not formalised at all in `results/lean` (at audit time):**

* (12.6) `#{d∈D : N(d)=N} = Σ_{e|N}χ₅(e)` (the class-number-one/ideal count);
  numerically verified exhaustively here to `N ≤ 200000`.
* The numerical constants `0.404104…`, `0.808209…` (and `0.42`, `1.6`) in Lean.
* The literal cone statement `S(k) = ζ(6) + a_η artanh(φ/k) + O(1)` with `k` and
  the `T ↔ k` dictionary (m3 `glue.lean` in progress).
* The general real-quadratic Theorem 5, Theorem 6, Results 1–4, 10–15 of
  `kk-rphi-cone-sums.md` (m2 `GeneralConeSum.lean` in progress covers part).
* `phi_reciprocity`/`phi_refuted` are about Proposition 14.5(ii)/Corollary 14.6
  (other results of the rapidity paper), not about Theorem 13.1; they compile and are
  clean but do not prove the amplitude value.

**Verdict on Task A statement fidelity.**  With all 13 files counted, the Lean
statements that exist are faithful to the notes (no silent weakening found), but the
note `kk-phi-lean.md` §4 Theorem is **not yet fully machine-checked as a single
statement**: the proof is split across files, the `O(1)` is existence-only, and the
exact arithmetic evaluation of the orbit sum is conditional on (12.6).  This matches
the careful wording of `amplitude_phi.lean`'s header and §5's table; it does not match
a casual reading of the "proved" row at line 246 without knowing the repository also
contains Step 4/Step 1/Step 5 files.  If one insists on a single Lean declaration of
the note's exact theorem, it is **not proved**.

### 2.6 Numerical audit (Task A) — independent computations

All output in `audit_numerics.out`; script `audit_numerics.py` (mpmath 55 dps and
numpy `longdouble`).

1. **Constants.**  All identities of §2.1 pass at 50+ digits; quoted decimals in
   `kk-phi-lean.md` and `kk-rphi-cone-sums.md` agree to their printed precision.
   `kk-rphi-normalisation.md` lines 40–42/96 fail beyond rounding (see E2).
2. **Direct orbit sum `Σ_D N^{-3}`.**  With `N = q² + 3qs + s²` (`p=2q+s`,
   `D={p≥2q,q≥1}`) summed over `q+s ≤ 10000` (50 028 501 pairs), with rigorous tail
   `Σ_{n>10000} n^{-5} ≤ 2.501·10⁻¹⁷`:
   `Σ = 1.0275480117416704321`, `ζ(3)L(3,χ₅) = 1.0275480117416704481`,
   difference `−1.60·10⁻¹⁷` (inside the tail bound).  `A·Σ_D N^{-3}` agrees with
   `Σ_*` to `5·10⁻¹⁸`.
3. **Fibre identity (12.6).**  Exhaustive enumeration of all `d ∈ D` with
   `N(d) ≤ 200000` (86 095 pairs): `#{d: N(d)=N} = Σ_{e|N}χ₅(e)` for **every**
   `1 ≤ N ≤ 200000` (0 mismatches); also `#{...} ≤ ⌊√N⌋` for all `N` (A1 sharp
   bound), with empty fibres exactly at `N = 2,3,6,7,8,10,12,13,14,15,17,18,…`.
4. **Orbit law.**  For `d = (2,1),(3,1),(4,1),(5,2),(7,3),(8,1),(11,2)` the identities
   `X_k = Xφ^{-2k}`, `Q_k = Qinf − X²/(√5 φ^{4k}) = (2φ/√5)N − φ^{-4k}X²/√5`, and
   `η_k = 2k logφ + θ_d + ½log(1−β_d φ^{-4k})` hold to `10⁻⁴⁰` with
   `β_d = x/(2φ(p₀−ψq₀))`.  Using the printed formula `x/(√5(p₀−ψq₀))` of Result 9
   (4.3) gives disagreement (e.g. `d=(2,1)`: `−δ₀ = 0.0230664591` correct vs
   `0.0337367904` printed) — see E1.
5. **`Φ(T)` and `S(k)`.**  Independent one-term-per-denominator evaluation reproduces
   every row of the note's tables at `T=0.5,…,6` and `k=2,…,100` to the printed
   digits.  E.g. `Φ(1.1242)=0.3904032224`, `E(1.1242)=−0.00558431`; at the strict
   jump point `k=2` (`T=atanh(φ/2)`), `(2,1)` is excluded and
   `S(2)=1.027236566`, `diff=−0.7820655`; above the jump
   `Φ(1.1242)=0.3904032224` vs `0.0049459356` just below.  The global observed
   `max|E|` is `0.39103` just below `T=η(2,1)=1.1241772157…` (note: 0.39103167),
   consistent with the proved box `0.4041044262`.
6. **Result 7 constants.**  Recomputing with `p ≤ 2000` and the rigorous tails:
   `Σw_d = 0.339003531193790` (tail `≤1.12·10⁻¹²`), `Σw_dθ_d = 0.387299529154763`,
   `c_φ = 0.402421043070`, `E_drift = 0.059458299797` (bound `0.066324279911`),
   `Θ = 1.147243674820456`, `|δ₁|max = 0.0230664591`, `E_extra ≤ 0.0081249158`,
   upper endpoint `0.0110316838`, `bound_all = 0.4041044262`, `2·bound_all = 0.8082088524`.
   All pass `<0.42` / `<0.808209`.
7. **Fibonacci identities.**  `qFib_closed`/`qFib_exact` values agree at
   `m=1,4,8,12,16,20` to `10⁻³⁰`; the table entries in `kk-phi-lean.md` §2–§3 are
   reproduced.

### 2.7 Task A errata and discrepancies (file/line references)

* **E1 (formula error).**  `kk-rphi-cone-sums.md` line 513, eq. (4.3): the argument
  of `log` is printed as
  `1 − x/(√5(p₀−ψq₀)) φ^{-4k}`.  The correct constant is
  `β_d = (r+r')/(2r)·x/v₀ = x/(2φ(p₀−ψq₀))` (Result 2, eq. (2.5), line 198–200).
  Evidence: the note's own (3.10) prints `|δ₁| ≤ 0.0230664591`, which equals
  `−½log(1 − x/(2φv₀))` at `d=(2,1)`, not `−½log(1 − x/(√5v₀)) = 0.0337367904`;
  `audit_numerics.py` §D verifies the exact orbit law with `2φ` to `10⁻⁴⁰`.
  (The paper/Lean `Q_iter`/`Z_iter` identities are unaffected; only the displayed
  `δ_k` formula in Result 9 is wrong.)  **Machine-checked:** `audit_orbit.lean`
  (a copy of `amplitude_phi.lean` plus an audit section) proves the corrected
  identity `eta_iter_corrected` (exit 0; all new declarations depend only on
  `[propext, Classical.choice, Quot.sound]`) and the coefficient inequality
  `inv_sqrt5_ne_inv_two_phi : 1/√5 ≠ 1/(2φ)`.
* **E2 (numerical typos).**  `kk-rphi-normalisation.md` line 40:
  `ζ_{ℚ(√5)}(3) = 1.0275480117416704695…` → correct `1.0275480117416704481…`;
  line 41: `a_η = 0.7044788044263496622…` → correct `0.7044788044263496476…`;
  line 42: `Σ_* = 0.3390035311938111645…` → correct `0.3390035311938111574…`;
  line 96: `4a_η = 2.8179152177053986…` → correct `2.8179152177053985902…`.
* **E3 (stale correction).**  `kk-rphi-cone-sums.md` lines 95–104 and
  `kk-rphi-normalisation.md` lines 101–105 say `kk-phi-lean.md` displays `Σ_* = 5√5/8 ζ(3)L`
  missing `φ^{-3}`.  In the current `kk-phi-lean.md` line 181 the display is
  `5√5/(8φ³) ζ(3)L(3,χ₅)` — already correct.  The correction is historical, not an
  error in the current note.
* **E4 (imprecise threshold/wording).**  `kk-phi-lean.md` line 184: "the `O(1)` being
  bounded by `0.42` for `T ≥ 1.1242` and by `1.6` throughout."  Result 7 proves
  `|Φ(T) − TΣ_*/(2logφ)| ≤ 0.4041044263` for **all** `T ≥ 0` (so `0.42` holds for
  `T ≥ 1.1242` but also below), while `1.6` is the bound for the **both-sign**
  `S(k)` (`k > φ`), obtained by doubling; for `T ≥ Θ = 1.1472436748…` the sharper
  bound is `0.01103168`.  `1.1242 = η(2,1)` is the first jump location, not the
  threshold `Θ` used in the proof.  No false inequality, but the sentence conflates
  `Φ` and `S` and the thresholds.
* **E5 (minor reference).**  `kk-rphi-cone-sums.md` line 551 cites "(Result 3)" for
  the jump formula; the jump formula is (2.9) in the Corollary after Result 4.
* **E6 (wording of "proved").**  `kk-phi-lean.md` line 246 marks the exact amplitude
  "**proved** (this section)" and adds that `amplitude_phi.lean` covers only Steps
  2–3.  In Lean this is not a single proved theorem (see §2.5); the paper proof is
  complete, but the machine-checked form is split and conditional on (12.6).
* **E7 (exponent convention in 4.3/3.10).**  `kk-rphi-cone-sums.md` line 424 quotes
  `E_drift ≤ 0.066324279912` and line 426 `E_extra ≤ 0.0081249158`; our recomputation
  gives `0.066324279911` (tail `2.53·10⁻¹⁰`) and `0.0081249158`, so the quoted
  values are consistent within their tails (rounding of the last digit).

---

## 3. Task B — statement audit against `kk-weil-explicit-formula.md`, `kk-rh.md`, `kk-modular.md`

### 3.1 Existing Lean formalisation in `results/lean`

None.  A grep over all `results/lean/*.lean` for `RiemannHypothesis`,
`riemannZetaZeros`, or `riemannZeta` returns only `step5_chi5.lean` (which uses
`riemannZeta 3` to identify `L(1,3) = ζ(3)`) and the unrelated `twisted_open_*`
project files.  In particular there is **no** Lean definition of `Q(f)`, no proof of
`RH ⇒ Q(f) ≥ 0`, no statement of Weil's criterion, and no formalisation of the
explicit formula (3.1)/(3.2), the archimedean identity (4.3) or the prime-only formula
(4.7) in the audited repository.  The current swarm member m1 has a work-in-progress
`weil_positivity.lean`; a snapshot is reported in §4.

### 3.2 Statement and normalisation checklist (B1–B4)

Notation of the note: `f̂(t) = ∫_ℝ f(u)e^{itu}du`, inverse
`f(u) = (1/2π)∫ f̂(t)e^{−itu}dt`; `Φ(s) = f̂((s−1/2)/i)`, so
`Φ(1/2+it) = f̂(t)`; `G(s)=Φ(s)=∫_0^∞ g(x)x^{s−1}dx` for `g(x)=x^{-1/2}F(log x)`.

| item | note formula / convention | audit verdict and Lean requirements |
|---|---|---|
| Fourier normalisation | `f̂(t)=∫ f(u)e^{itu}du`, inversion with `1/(2π)` (kk-weil §1) | **Mismatch hazard with Mathlib.** Mathlib's `Real.fourierIntegral`/`𝓕` uses the character `e^{2πix}` and `e^{−2πivx}`; to match the note one must either define `fhat f z = ∫ u, f u * exp (I*z*u)` (as m1's snapshot does) or rescale `t ↔ t/(2π)`. The factor `2π` is the single most likely normalisation error. |
| `Φ(s)` | `Φ(s)=f̂((s−1/2)/i)=∫ f(u)e^{(s−1/2)u}du`; `Φ(1/2+it)=f̂(t)` | consistent; verified numerically in W4 (`Φ(1)=Φ(0)=f̂(i/2)=f̂(−i/2)` for even real `f`, `a=2`: `1.29309859870069249655…`). In Lean `Φ(1)` and `Φ(0)` are `∫ f(u)exp(±u/2)du`; evenness gives equality. |
| pole terms | (3.1) has `Φ(1)+Φ(0)`; via evenness `Φ(1)=Φ(0)`, so `2Φ(1)`; (4.7) has `2F(i/2)²` | **Note terminology.** Only `s=1` is a pole of `ζ` (residue `+1` in `−ζ'/ζ`). `ζ(0)=−1/2 ≠ 0`, so `Φ(0)` is *not* a pole at `s=0`; it is the reflection `s↦1−s` of the `s=1` pole term (via `Φ(1−s)=Φ(s)` for even `f`). Both terms must appear as `Φ(1)+Φ(0)=2Φ(1)`; omitting `Φ(0)` halves the pole term. |
| trivial zeros | excluded from the sum over `ρ` in (3.1)/(4.1); they appear only in the `ψ` formula (2.1) as `−½log(1−x^{−2})` | **Mathlib hazard.** `riemannZetaZeros : Set ℂ := riemannZeta ⁻¹' {0}` includes the trivial zeros `−2(n+1)`; a faithful `NontrivialZero` must filter `¬∃ n : ℕ, ρ = −2*(n+1)` (and `ρ ≠ 1`; `riemannZeta_one_ne_zero` holds in Mathlib). `RiemannHypothesis` itself excludes trivial zeros and `s=1`. |
| `s=1` | excluded from zero sum; represented by `Φ(1)` | Mathlib `RiemannHypothesis` also excludes `s=1`; the Weil sum is over zeros only. |
| `s=0` | `Φ(0)` appears in (3.1) | `ζ(0)≠0`, so no pole; included by symmetry. |
| multiplicity | standard sums over zeros count multiplicity (Riemann–von Mangoldt `N(T)` counts multiplicity) | **Mathlib hazard.** `riemannZetaZeros` is a `Set`, so it loses multiplicity. `Q(f)=Σ_ρ Φ(ρ)` in the note is the standard sum with multiplicity; under RH simplicity is not known. A faithful formalisation needs a multiset/divisor or an explicit multiplicity convention/hypothesis. |
| absolute convergence vs symmetric limit | §1 defines `Σ_ρ` as symmetric limit `lim_T Σ_{|γ|≤T}`; R3 line 122 says the zero sum is absolutely convergent for `F∈C_c^∞` | **Both are consistent for `C_c^∞`/Schwartz**: integration by parts gives `|Φ(σ+iT)| ≤ C_N(1+|T|)^{-N}` for all `N`, while the number of zeros up to `T` is `O(T log T)` unconditionally, so `Σ_ρ|Φ(ρ)|<∞`. The symmetric limit is therefore unnecessary for `C_c^∞`; it is needed for rough test functions. Mathlib only has local finiteness (`IsCompact.inter_riemannZetaZeros_finite`), not `O(T log T)`; a Lean definition via symmetric truncation `Qtrunc f T` is the safe choice, with absolute convergence isolated/optional. |
| `Q(f)` definition | (4.1) `Q(f)=Σ_ρ ĝ((ρ−1/2)/i)`, `g=f⋆f̃`, `f̃(x)=conj f(−x)`; for even real `f`, `g=f*f`, `ĝ(z)=F(z)²` (`F=f̂`) | exact. For complex `f` and complex `z`, `ĝ(z)=f̂(z)·conj(f̂(conj z))`, so `ĝ(γ)=|f̂(γ)|²` only on the real axis (RH). For even real `f`, `Φ_g(ρ)=F((ρ−1/2)/i)²`, matching the task's `F((ρ−1/2)/i)²`. |
| `RH ⇒ Q(f) ≥ 0` | (4.2) under RH `ρ=1/2+iγ`, `γ∈ℝ`, `Q(f)=Σ_ρF(γ)²=2Σ_{γ>0}F(γ)²≥0` | proof is elementary once `Q` is defined: RH gives real `γ`, evenness gives `F(−γ)=F(γ)`, conjugate pairing gives factor 2; a zero at `γ=0` would contribute `F(0)²` once (no factor 2), still ≥0; for complex `f`, `Q=Σ_ρ|F(γ_ρ)|²≥0`. No zero-counting is needed if the sum is absolutely convergent/symmetrically truncated; the pairing argument needs the zero set to be conjugation-invariant (`ζ(conj s)=conj ζ(s)`). |
| Weil criterion | (4.8) `RH ↔ Q(f)≥0` for every even real `f∈C_c^∞`; equivalently complex/Schwartz | **Statement/hypothesis only in the note**: `RH⇒` is proved in R7; the converse is Weil (1952), cited with a sketch (`Paley–Wiener` peak at an off-line zero / Bochner–Schwartz positivity). It must be a named hypothesis/theorem in Lean, not claimed as proved. Note R7 itself says "Standard theorem; easy direction proved completely; converse cited". |
| archimedean term | (3.1)/(3.2) `−(1/2π)∫φ(t)[−logπ+Reψ(1/4+it/2)]dt`; (4.3) identity; (4.5) Gauss representation; (4.6) Gaussian limit | sign and `1/2π` verified numerically: (3.2) residuals `7.4·10⁻³⁵`, `1.1·10⁻⁴⁴`, `7.0·10⁻⁴⁶`; (4.3) residual `4.5·10⁻³³`; (4.6) residual `1.1·10⁻⁴⁵`; integrand at `x→0` is `−3/2 g(0)` verified. |
| prime-only formula | (4.7): `Q(f)=2F(i/2)²−(γ+logπ+log(1−e^{−4L}))g(0)+∫_0^{2L}2[e^{−2x}g(0)−e^{−x/2}g(x)]/(1−e^{−2x})dx−2Σ_{n≥2,log n<2L}Λ(n)/√n g(log n)` | verified against zeros for Gaussian `a=2,3,5,10` to `≤5·10⁻⁴⁵`; Table 4.1 matched. The tail term `log(1−e^{−4L})` and the split at `2L` are essential; it was verified with a compactly supported `g=(1−x²)^16` on `[−1,1]` and `L=1`. |
| even real vs complex `f` | (4.1)/(4.2) real even: `g=f*f`, `Q=ΣF²=2ΣF(γ)²`; complex: `g=f⋆f̃`, `Q=Σ|f̂(γ)|²` under RH | distinction is correct; `kk-rh.md` writes `W(f*\bar f)` without the `f̃` convention (see F2). |
| half-line form (3.7) | `Σ_n Λ(n)φ(log n)=∫φ(u)e^u du−Σ_ρ∫φ(u)e^{ρu}du−∫φ(u)/(e^{2u}−1)du` | verified on `φ(u)=u⁴e^{−(u−4)²}` with 80 zeros: residual `8.0·10⁻¹⁷` (matches the note). Boundary warning `φ(0)≠0` is correct; (3.7) is distributional on `(0,∞)`. |

### 3.3 Mathematical audit of the Task B notes

* **R3 (Weil explicit formula).**  The contour proof (3.3)–(3.6) is correct under the
  standard symmetric prescription.  `ξ(s)=½s(s−1)π^{−s/2}Γ(s/2)ζ(s)` and (3.5)
  (`Re(−ζ'/ζ(1/2+it)) = −½logπ + ½Reψ(1/4+it/2)`) are consistent with the functional
  equation.  The zero sum is absolutely convergent for `F∈C_c^∞` (decay of `Φ`
  faster than any power, `N(T)=O(T log T)`); this is what makes the symmetric
  prescription harmless.
* **R5/R6 (archimedean and prime-only).**  The Gauss representation (4.4)/(4.5),
  Fourier inversion step (4.6), tail split at `2L` giving
  `−log(1−e^{−4L})g(0)`, and the final sign of (4.7) are all correct and numerically
  confirmed.  The integral extends continuously to `x=0` with value `−3g(0)/2`.
* **R7 (Weil criterion).**  Easy direction is a complete proof modulo definitions.
  Converse is the deep 1952 theorem; the sketch (symmetric quadruple
  `{±z₀,±conj z₀}` and `F(z₀)=iA, F(−z₀)=iA, F(conj z₀)=−iA, F(−conj z₀)=−iA`
  giving `−4A²`) is consistent.  It must remain a hypothesis/labelled theorem in Lean.
* **R8/R9 (Gaussian and finite-dimensional positivity).**  Gaussian formulas (4.9)–
  (4.11) verified to `10⁻⁴⁵`; Table 5.1 reproduced exactly by rerunning
  `kk_weil_positivity_matrix.py` (`positivity_matrix_rerun.out`; only timing lines
  differ).  The 16 eigenvalues are a numerical floating-point certificate, not an
  interval proof; see F4.
* **R10–R12.**  The zero-counting/non-lattice and prime-zeta singularity statements
  are standard; the branch/real-part issue in the numerical values is F3.  Estermann's
  natural boundary, PNT/RH characterisations, and the `P(s)=Σ μ(k)/k log ζ(ks)`
  representation are cited/re-derived correctly (for `Re s>1` the series is absolutely
  convergent).
* **kk-rh.md.**  The equivalence `RH ⇔ P` analytic on `1/2<Re s<1` is correct
  (proof via the Möbius sum and the fact that `k≥2` terms are analytic for
  `Re s>1/2`).  The `s→1` and `s→1/2` expansions and `P(2),P(1.5)` values are
  reproduced by the committed certificate script (real parts; see F3).  The statement
  `P(s) real on the real axis` is false for `0<s<1`.
* **kk-modular.md.**  The finite-sieve Poisson formula (1) (with the corrected
  `1/(2P)` factor for `P>1`) and the no-go statements (complete multiplicativity ⇒
  full lattice; no scaling symmetry of primes; second-quantisation `Z(b)=ζ(b)`) are
  correct.  The explicit-formula discussion contains the absolute-convergence
  misstatement F1.

### 3.4 Numerical audit (Task B) — independent computations

All output in `audit_weil.out`; script `audit_weil.py` (mpmath 45 dps, prime powers
≤ 400 000, `mp.zetazero`).

| check | result |
|---|---|
| Table 3.1 / eq. (3.2), `a=0.5` | LHS `5.68076390362337220081537235074368134`, residual `7.45·10⁻³⁵` |
| Table 3.1 / eq. (3.2), `a=1` | LHS `3.77353460595308714641657530819035434`, residual `1.05·10⁻⁴⁴` |
| Table 3.1 / eq. (3.2), `a=2` | LHS `2.58619719736564919997392108109003292`, residual `7.01·10⁻⁴⁶` |
| Table 4.1 / (4.7) vs (4.10), `a=10` | `Q_geom = Q_zeros = 2.8826217768961026285540553986375·10⁻⁵`, diff `6.4·10⁻⁴⁷` |
| `a=5` | diff `1.8·10⁻⁴⁵` |
| `a=3` | diff `1.4·10⁻⁴⁵` |
| `a=2` | diff `5.2·10⁻⁴⁵` |
| factor 2 | `Q_zeros = 2Σ_{γ>0}F(γ)²` to `10⁻⁴⁰` (a=2) |
| archimedean (4.3), `g=(1−x²)^16`, `L=1` | LHS = RHS = `−0.831385116922757249949650149533`, residual `−4.5·10⁻³³` |
| integrand limit `x→0` | `−1.5` exactly (`−3/2 g(0)`) |
| Gaussian (4.6) | residual `1.05·10⁻⁴⁵` |
| half-line (3.7) | residual `8.01·10⁻¹⁷` |
| Table 5.1 rerun | smallest eigenvalues `9.4039239445199651836·10⁻⁷` (`L=0.5`) and `5.7498743820626852453·10⁻¹⁶` (`L=0.8`), identical to committed output and note |
| `kk_weil_certificates.py` rerun | byte-identical to `kk_weil_certificates_output.txt` |
| `k1/k2/k3` reruns | byte-identical to `results/kphi_out/*` |

### 3.5 Task B errata / mismatches (file/line references)

* **F1 (absolute convergence).**  `kk-modular.md` line 104 says the dual zero sum
  "is not absolutely convergent, so the 'dual description' is an asymptotic statement
  with a floor".  This contradicts `kk-weil-explicit-formula.md` line 122 ("absolutely
  convergent for `F∈C_c^∞`") and is false for smooth compactly supported or Schwartz
  test functions: `|Φ(σ+iT)| ≤ C_N(1+|T|)^{-N}` and `N(T)=O(T log T)` give
  `Σ_ρ|Φ(ρ)|<∞`.  Conditional convergence occurs for sharp-cutoff/step test
  functions (the classical `ψ(x)`/`li(x^ρ)` formulas), not for `C_c^∞`.  The note
  should distinguish these classes.
* **F2 (complex test function).**  `kk-rh.md` line 144 writes Weil positivity as
  `W(f*\\bar f) ≥ 0`.  The note `kk-weil` (4.1) uses `g=f⋆f̃` with
  `f̃(x)=conj f(−x)`; `f*conj f` is the same only for even `f` (for even `f`,
  `f̃ = conj f`).  For general complex `f` the correct quadratic form is
  `W(f⋆f̃)`.  (For even real `f`, all conventions agree: `f⋆f̃=f*f`.)
* **F3 (prime zeta branch / real part).**  `kk-rh.md` lines 74–75 state "`P` is real
  on the real axis (because `ζ` has no zero on `(0,∞)`, so the continuous branch of
  `log ζ` is real there)".  For `0<s<1`, `ζ(s)<0`; `exp(log ζ(s))=ζ(s)` cannot be
  real, so no logarithm of `ζ` is real there.  The values tabulated in `kk-rh.md`
  (`P(0.9)=1.83883…`, `P(0.75)=0.61497…`, `P(0.6)=−0.42976…`) and in
  `kk-weil-explicit-formula.md` line 439/491 (`P(1/4)=−1.04161…`, `C_{1/2}`) are
  **real parts** `Re P(s)`.  Verified with the principal Möbius branch: for
  `s=0.9, 0.75, 0.6`, `P_principal(s) = Re P(s) + iπ`; at `s=0.25`,
  `P_principal(0.25) = −1.04161068017572690… + iπ/6` (`π/6 = 0.523598775598…`,
  exactly the imaginary part printed in `kk_weil_certificates_output.txt`).  The
  `kk-weil` "branch remark" (line 491) notes the `iπ` but then calls `Re P` "the real
  part is P(s)"; the text should say these are `Re P(s)` or define a branch explicitly.
* **F4 (numerical positivity vs "unconditionally").**  `kk-weil-explicit-formula.md`
  R9 says "Therefore, unconditionally, `Q(f)>0` for every nonzero `f` in the
  16-dimensional even polynomial subspace…".  The eigenvalues come from 50-digit
  floating-point evaluation of (4.7), with no interval-arithmetic error bound; §7.3
  correctly calls this a "finite-dimensional numerical certificate".  The word
  "unconditionally" should be qualified: the identity (4.7) is unconditional, but the
  numerical positivity of the 16×16 matrix is not a formal proof without error
  bounds.  (Rerun reproduces the numbers exactly to displayed digits.)
* **F5 (zero multiplicity).**  `kk-weil-explicit-formula.md` R10(2) and the sum
  notation `Σ_ρ` use the standard counting with multiplicity (`N(T)` in Riemann–von
  Mangoldt).  `riemannZetaZeros` in Mathlib is a `Set` and counts distinct zeros; the
  multiplicity convention should be stated explicitly in any Lean statement (see
  §3.2).
* **F6 (Mathlib API facts relevant to B1/B3).**  `RiemannHypothesis` is
  `∀ s, riemannZeta s = 0 → ¬∃ n, s = −2(n+1) → s ≠ 1 → s.re = 1/2`
  (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185`); `riemannZetaZeros` is
  `riemannZeta ⁻¹' {0}` including trivial zeros (`ZetaZeros.lean:35`);
  `IsCompact.inter_riemannZetaZeros_finite` gives local finiteness only; Mathlib's
  Fourier transform uses `e^{−2πi v x}`; there is no Hadamard product/contour explicit
  formula for ζ in Mathlib.  Therefore (3.1)/(3.2)/(4.3)/(4.7) must be treated as
  named hypotheses/axioms if used, while B1's definition and B2's elementary direction
  can be proved directly from definitions.
* **F7 (R9 normalisation cross-check).**  The note says the Table 5.1 eigenvalues
  reproduce `[Zhu26, §2.1]` (`9.4039·10⁻⁷`, `5.7499·10⁻¹⁶`); our rerun confirms the
  internal computation, but the external reference was not re-checked here.

### 3.6 Verdict for B1–B4

* **B1 (definition of `Q(f)`):** **statement only / not formalised** in
  `results/lean`.  The note definition is mathematically well posed; a faithful Lean
  version needs the explicit Fourier convention, `NontrivialZero` filtering trivial
  zeros, a multiplicity convention or hypothesis, and either absolute summability or a
  symmetric truncation/limit.  All these are documented in §3.2.
* **B2 (`RH ⇒ Q(f) ≥ 0`):** **not formalised** in committed `results/lean`; the note
  proof (4.2) is correct and elementary; a Lean proof is feasible from the definitions
  plus conjugation symmetry of zeros and evenness of `f` (m1's snapshot attempts it).
* **B3 (Weil criterion):** **statement/hypothesis only**; the easy direction is B2,
  the converse is Weil's deep theorem and must be a named hypothesis (`WeilConverse`)
  in any Lean statement, exactly as the task requests.
* **B4 (audit):** normalisation factors (Fourier `2π`, `Φ(1)+Φ(0)=2Φ(1)`, archimedean
  sign, factor 2, exclusion of trivial zeros/`s=1`, even vs complex) are all checked
  and recorded above; errata F1–F6 listed; numerical certificates reproduced.

---

## 4. Snapshot of current-swarm artifacts (21:50 UTC; not part of `results/lean`)

These files are being written by other members of swarm `smxuwhn05`; they are
**not** part of the audited committed repository and may change before submission.
A snapshot was taken only to record the state of Task B/A formalisation at audit
time.

* **m1 `weil_positivity.lean` (Task B).**  Copied to
  `snapshots/m1_weil_positivity.lean`, compiled with `lean`: **exit 0 in 2 s**;
  no `sorry`/`admit`/`native_decide`/`axiom`; 18 `#print axioms` blocks, all
  `[propext, choice, Quot.sound]` (in this file `open Classical` makes the pretty
  printer display `Classical.choice` as `choice`; verified `Classical.choice` depends
  on `[choice]`), i.e. the allowed standard set.  One cosmetic linter warning:
  duplicate namespace `WeilPositivity.WeilPositivity`.
  Main declarations (statements checked against `kk-weil-explicit-formula.md`):
  * `EvenRealTest f` = `ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧ Function.Even f`
    (matches `C_c^∞` even real; note: complex test functions / Schwartz not included);
  * `fhat f z = ∫ u, f u * exp (I*z*u)` — the note's convention directly
    (no `2π`, no Mathlib `𝓕` rescaling);
  * `Phi f s = ∫ u, f u * exp ((s−1/2)*u)` and
    `Phi_eq_fhat : Phi f s = fhat f ((s−1/2)/I)`; `Phi_one_eq_Phi_zero` (Φ(1)=Φ(0));
    `Phi_critical_line` (Φ(1/2+iγ)=∫f(u)cos(γu)∈ℝ) — all faithful;
  * `NontrivialZero ρ := ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬∃ n, ρ = −2(n+1)` —
    correctly excludes trivial zeros and `s=1`;
  * `Qtrunc f T = ∑_{ρ ∈ zerosInBall T, NontrivialZero ρ} (Phi f ρ)^2` — the
    symmetric truncation with **closed ball** `|ρ|≤T`;
  * `Phi_sq_eq_of_RH`, `re_Qtrunc_nonneg_of_RH`, `im_Qtrunc_eq_zero_of_RH`,
    `Qtrunc_re_mono_of_RH`, `RH_implies_WeilSum_nonneg` (`WeilSum f L := Tendsto
    Qtrunc f T atTop (𝓝 L)` ⇒ `L.im=0 ∧ 0≤L.re`), `weilPositivity_of_RH`;
  * `WeilPositivity`, `WeilQ` (total function = limit if exists else 0),
    `WeilConvergence` (explicitly unproved), `WeilPositivityQ`,
    `weil_criterion_mp : RiemannHypothesis → WeilPositivityQ`;
  * `WeilConverse : Prop := WeilPositivity → RiemannHypothesis` — **explicit
    hypothesis**, not proved; `weil_criterion_of_converse (hconv) : RH ↔ WeilPositivity`
    and `weil_criterion_Q_of_converse (hconv) (hlim) : RH ↔ WeilPositivityQ`.
  * **Audit caveats for this snapshot:** (i) `Qtrunc` sums over the `Finset` of
    distinct zeros, so a multiple zero is counted once, whereas the standard explicit
    formula sums with multiplicity (RH does not imply simple zeros); (ii) truncation is
    by the ball `|ρ|≤T`, while the note §1 defines `lim_{T→∞}Σ_{|γ|≤T}` (vertical
    strip); the two differ only in the cutoff convention and agree under absolute
    convergence, which is left as the hypothesis `WeilConvergence`; (iii) the explicit
    formula (3.1)/(3.2), archimedean identity (4.3), prime-only formula (4.7) and
    complex-`f` case are not formalised in the snapshot; (iv) `WeilConvergence` is
    explicitly not proved (the comment says the `C_c^∞` absolute-convergence proof is
    not formalised).
* **m1 `amplitude_phi_limit.lean` (Task A reduction).**  Imports `amplitude_phi`
  (local `.olean`), defines fundamental-domain sums, isolates `OrbitSumIdentity` and
  `RemainderBound` as explicit hypotheses, proves the conditional limit; still
  in progress (a `test_main.lean` and a 40 KB version exist at 21:44).
* **m2 `GeneralConeSum.lean` (Task A general real-quadratic).**  89 KB at 21:48;
  `import Mathlib`; `Setup`, `Qint`, chamber/fundamental domain for general quadratic
  `r`; in progress (likely covers Results 1–3/Theorem 5).
* **m3 `SkExt.lean` + `glue.lean`.**  `build.py` concatenates a prefix of
  `Step4_closed_copy.lean`, auxiliary lemmas from `ray_zeta_step1_copy.lean`, and
  `glue.lean` into `SkExt.lean`; `skext.out` shows warnings only (no errors); glue
  contains `Tcoef k = Real.artanh (φ/k)`, `Tcoef_eq_log`, `Tcoef_pos` and the
  factor-2/literal `S(k)` programme.  Not audited as final.
* **m4 `Euclid.lean`.**  45 KB at 21:41, `QuadraticAlgebra ℤ 1 1`; likely the
  orbit-sum identity proof (in progress).
* **m6.**  No file yet in `.ultramath/smxuwhn05/m6/` at 21:49 (Task B modular/theta
  direction).

The committed `results/lean/` inventory and all statements in §1–§3 are unaffected by
these snapshots.

---

## 5. Reproduction

All commands were run from
`/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxuwhn05/m5/`.

```bash
# 1. Independent Task A numerical audit (~4 s)
python3 audit_numerics.py > audit_numerics.out

# 2. Independent Task B numerical audit (~60 s; composite quadrature for (4.3))
python3 audit_weil.py > audit_weil.out

# 3. Compile all audited copies and record #print axioms
#    (copies are SHA-256 identical to results/lean/*.lean; see compile_summary.txt)
cd lean_audit
for f in *.lean; do lean "$f" > "${f%.lean}.out" 2>&1; echo "$f exit=$?"; done
cd ..

# 4. Rerun the committed numerical certificates (from results/), diff against committed outputs
(cd ../../../results && python3 k1_normalisation.py)  > k1_rerun.out
(cd ../../../results && python3 k2_phi_certificate.py) > k2_rerun.out
(cd ../../../results && python3 k3_quadratic.py)       > k3_rerun.out
(cd ../../../results && python3 kk_weil_certificates.py) > weil_certificates_rerun.out
(cd ../../../results && python3 kk_weil_positivity_matrix.py) > positivity_matrix_rerun.out
# diffs: k1/k2/k3 and certificates byte-identical; positivity matrix identical modulo timing lines.
```

Exit codes and timings: all 13 `lean` compilations exit 0 (2–23 s each in this
VM); all Python scripts exit 0.  `audit_numerics.py` and `audit_weil.py` end with
`FAILURES: none`.

---

## 6. Bottom line per deliverable

| deliverable | status in audited `results/lean/` | evidence / caveat |
|---|---|---|
| **A1** one-sign/chamber amplitude theorem | **split & conditional**: Steps 1–4 proved (Step 4 only as `∃C₀`), exact value conditional on (12.6) / orbit-sum identity; no single Lean theorem of the note's exact formula | §2.2–2.5; `Step4_closed`, `Step4_complete`, `ray_zeta_step1`, `step5_chi5.sum_over_D_inv_cube` (`hcard`) |
| **A2** `Σ_{d∈D} N(d)⁻³ = ζ(3)L(3,χ₅)` | **not proved** in Lean; analytic half proved; geometric fibre identity (12.6) unproved hypothesis | `step5_chi5.lean` (`hasSum_fibreCount_w`, `tsum_divisorSum_inv_cube`, `sum_over_D_inv_cube`); numerical exhaustive `N≤200000` + direct sum 1e-17 |
| **A3** O(1) remainder | **proved unconditionally as existence** (`step4_closed`, `step4_one_theorem`); explicit `0.404104/0.808209` not formalised | §2.4–2.6; note proof reproduced numerically |
| **A4** audit | **this report** | §2.2–2.7 (tables, norms/factors, errata E1–E7) |
| **B1** Q(f) definition | **not in committed results/lean**; m1 snapshot defines `Qtrunc`/`WeilSum`/`WeilQ` | §3.2, §4; caveats: truncation ball vs vertical strip, zero multiplicity, convergence as hypothesis |
| **B2** RH ⇒ Q(f)≥0 | **not in committed results/lean**; note proof correct; m1 snapshot proves `RH_implies_WeilSum_nonneg`/`weilPositivity_of_RH` | §3.2–3.3, §4 |
| **B3** Weil criterion | **statement/hypothesis only** (converse Weil 1952); m1 snapshot isolates `WeilConverse` and proves conditional equivalence | §3.2–3.3, §4 |
| **B4** audit | **this report** | §3.2–3.6 (normalisation, poles, archimedean, factor 2, trivial zeros/s=1, even vs complex, errata F1–F7) |

**What was not verified/formalised here.**  This audit did not itself produce a new
Lean proof of (12.6), the exact amplitude value, the explicit numerical `O(1)`
constant, or any Task B theorem.  It verified existing Lean statements by compilation
and axiom inspection, reproduced all committed numerical certificates, independently
recomputed the constants/identities, and checked the notes line by line; it did not
re-run any interval-arithmetic positivity certification for R9 (the committed
floating-point matrix was rerun), and did not verify the external reference [Zhu26].
