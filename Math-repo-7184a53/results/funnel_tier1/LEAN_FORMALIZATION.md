# Lean 4 formalization of the 31 headline statements of `NEW_THEOREMS.tex`

**Date:** 28 December 2026.
**Source paper:** `results/funnel_tier1/NEW_THEOREMS.tex` (37 pp): six reports
(B05-04 §2, B02-10 §3, B08-01 §4, B03-31 §5, B08-15 §6, B03-30 §7),
20 VERIFIED + 11 VERIFIED WITH CORRECTION = 31 labelled headline statements.
**Produced by:** Ultramath swarm `smy6knuxp` (8 members, model
`deepseek/deepseek-v4.1-flash`; 8/8 submissions accepted, swarm ended solved).
**Where the files are:** the 21 Lean files listed below were copied verbatim from
`.ultramath/smy6knuxp/m1…m8/` into `results/lean/` and are committed there. Each
member's full report (`report.md`), compile log (`check.txt`) and per-member copies
remain under `.ultramath/smy6knuxp/m<k>/` (gitignored).

Totals: **21 files, 10,246 lines, 525 `theorem`/`lemma` declarations, 147 `#print axioms` lines.**

---

## 1. Verification standard

Every file in `results/lean/` listed here is self-contained (`import Mathlib` only,
no local imports, no lake), and was compiled with `lean <file>.lean` under Lean 4.33.1
with the project `LEAN_PATH` (Mathlib prebuilt). Verification was repeated from
`results/lean/` on 28 Dec 2026: **all 21 files exit 0**. In every file:

* no `sorry`, `admit`, `native_decide`, `axiom` declaration, `opaque` or `unsafe`
  occurs (`rg -n '\b(sorry|admit|native_decide|axiom|opaque|unsafe)\b'` → 0 hits;
  the only `axioms` strings are the `#print axioms` commands);
* every `#print axioms` line prints exactly `[propext, Classical.choice, Quot.sound]`
  (no `badaxioms` in any file);
* the only diagnostics are linter warnings, no errors and no `sorry` warnings:
  unused variables and two `push_neg` deprecations in `B08_15_FractionalPointLens.lean`,
  and eight `simp argument is unused` warnings in `B0504_Thm6.lean`; all other files
  compile warning-free.

Re-run from the repository root (per-file exit status and axiom audit; a `FAIL`
line or any printed `depends on axioms` line that is not the standard triple is an error):

```bash
cd results/lean
for f in AuditB05 AuditOther B02_10_Coeff B0331_Thm51 B03_30_Roots \
         B0504_Thm2 B0504_Thm6 B0504_Thm7i B05_04_FiniteCycle B05_04_Theorem1 \
         B05_04_Theorem7ii B08_01_FiniteLattice B08_01_Prop43 B08_01_WardAbstract \
         B08_15_FractionalPointLens CycleCheb CycleDet CycleLaplacian \
         FiniteFourierToolkit MatrixToolkit OddGradedIndex; do
  lean "$f.lean" > /dev/null 2>&1 && echo "OK   $f" || echo "FAIL $f"
done
# per-file axiom audit (prints the #print axioms output of a single file):
lean B08_15_FractionalPointLens.lean 2>&1 | grep 'depends on axioms'
# forbidden-token scan (prints nothing when clean):
rg -n '\b(sorry|admit|native_decide|axiom|opaque|unsafe)\b' *.lean
```

---

## 2. Status of the 31 headline statements

Legend. **PROVED** = the paper's statement is proved as written in the finite-dimensional,
abstract or coefficient model named in the Scope column (where the paper's object is an
analytic operator on a function space, the model is the formal counterpart and the passage
to the continuum is listed in §5). **PARTIAL** = only the stated special case or
sub-identity is proved. **NOT FORMALIZED** = no Lean declaration.

| # | Statement (paper number) | Status | Scope / Lean declarations |
|---:|---|---|---|
| 1 | B05-04 Thm 1 (fractional superalgebra) | PARTIAL | Abstract finite-dimensional matrix form only: `B0504Abstract.theorem1_abstract` (`B05_04_Theorem1.lean`); matrix identities `AuditB05.Q2_hermitian`, `Q1_Q2_anticomm`, `Q2_sq`, `R_Q2_anticomm`, `Qc_sq`, `Qc_anticomm`, `Qc_comm_H` (`AuditB05.lean`). Circle `L²(T)` superalgebra not formalized. |
| 2 | B05-04 Thm 2 (spectrum, parity pairing, Witten index) | PROVED (coefficient model) | `B0504.theorem2_parity_pairing`, `theorem2_spectrum`, `theorem2_supertrace_eq_one`, `theorem2_graded_kernel` (`B0504_Thm2.lean`): `ℤ → ℂ` Fourier-coefficient model; Plancherel `ℓ²(ℤ) ≅ L²(T)` and trace-class not formalized. Abstract finite form: `AuditB05.finite_witten_index`, `GradedIndex.graded_index_eq_trace`. |
| 3 | B05-04 Cor 3 (equivariant index) | PROVED (coefficient model) | `B0504.corollary3_equivariant_trace_eq_one` (`B0504_Thm2.lean`); abstract `AuditB05.finite_equivariant_witten_index`. |
| 4 | B05-04 Thm 6 (index rigidity) | PARTIAL | Abstract: `B0504.thm6_algebra`, `thm6_complex_supercharge`, `finrank_graded_kernel_rigidity` (`B0504_Thm6.lean`), `GradedIndex.graded_index_eq_of_odd_deformation` (`OddGradedIndex.lean`); truncated circle (modes −K..K): `B0504.thm6_truncated_index_one` (arbitrary symmetric odd `F`), `thm6_truncated_index_one_diag`. Continuum trace-class step not formalized. |
| 5 | B05-04 Thm 7 (`s=1` pure gauge; `s≠1` not) | PARTIAL | (i) pointwise gauge: `B0504.gauge_conjugation`, `gauge_zero_mode`, `gauge_intertwines`, `exists_periodic_primitive`, `thm7i_gauge` (`B0504_Thm7i.lean`); (ii) Kato coefficient on modes −2..2: `B0504Kato.kato_second_order`, `kato_coefficient_vanish_iff` (`B05_04_Theorem7ii.lean`), also `AuditB05.B0504_c2_vanishes_iff`, `B0504_truncation_breaks_gauge`. Full `L²(T)` Kato expansion not formalized. |
| 6 | B05-04 Thm 8 (odd-cycle finite-dimensional fractional SUSY) | PROVED (full) | `B0504.theorem8_odd_cycle` (`B05_04_FiniteCycle.lean`): eigenrelation, `Lap = Diag λ`, `λ_k = 4 sin²(πk/N)`, `refl`, self-adjoint `Q_s`, `R Q_s R = −Q_s`, `Q_s² = fracLap`, `Tr(R e^{−β Q_s²}) = 1`, `Tr e^{−β Q_s²} = 1 + 2Σ e^{−βλ^s}`, `∏λ = N²`, `det' = N^{2s}`. Determinants independently: `CycleDet.prod_lam`, `prod_lam_rpow`, `prod_lam_odd`, `prod_lam_odd_rpow` (`CycleDet.lean`); Chebyshev identity `CycleCheb.prod_lam_charpoly` (`CycleCheb.lean`). |
| 7 | B05-04 Prop 9 (even-cycle obstruction) | PROVED (full) | `B0504.prop9_even_cycle_obstruction`, `even_cycle_no_supercharge` (`B05_04_FiniteCycle.lean`); abstract boundary: `AuditB05.even_obstruction_abstract`, `even_cycle_N2_obstruction`, `odd_cycle_N3_instance`. |
| 8 | B02-10 Thm 3.3 (Mellin expansion) | PARTIAL | Displayed coefficient identity: `B0210.coeff_identity` (`B02_10_Coeff.lean`); shell sum `AuditOther.B0210_zetaD_geometric`. Mellin inversion / residues / log-periodic profile not formalized. |
| 9 | B02-10 Thm 6.1 (profinite Ihara zeta) | NOT FORMALIZED | Needs `ℚ_p` convergence and Teichmüller lift analysis. |
| 10 | B02-10 Thm 7.2 (first Newton slope, `ℓ` odd) | NOT FORMALIZED | Needs `ℓ`-adic valuations of Eulerian polynomials. |
| 11 | B02-10 Thm 7.4 (pole trichotomy) | NOT FORMALIZED | Same `ℓ`-adic input as row 10. |
| 12 | B08-01 Thm 1.1 (exact finite-volume strain Ward identity) | PARTIAL | Finite-discrete special case over an arbitrary finite configuration set `X`: `B0801Ward.theorem_1_1_finite`, `theorem_1_1_logZ_finite` (`B08_01_WardAbstract.lean`). Lebesgue integral version not formalized. |
| 13 | B08-01 Cor 1.2 (exact trace identity) | PROVED (full, finite torus) | `B0801.corollary_1_2` (`B08_01_FiniteLattice.lean`) for every finite torus and `N = M/ε ≥ 1`, `s > 0`, pointwise in `φ : Site N → ℝ`; extras `B0801.sum_bii`, `quadForm_eq`, `quadForm_lam_eq_Skin`, `quadForm_eq_complex`, `Lfrac_eq_complex`, `Bc_even_real`, `Bii_eq_re`. |
| 14 | B08-01 Thm 2.2 (exact infinite-lattice tail) | NOT FORMALIZED | Needs homogeneous-distribution Fourier asymptotics / Riesz kernel. |
| 15 | B08-01 Cor 4.2 (first-order strain response) | NOT FORMALIZED | Needs the renormalized Gaussian/quartic measure and continuum limit. |
| 16 | B08-01 Prop 4.3 (one-loop translation-Ward source pure trace) | PROVED (algebraic content) | `B0801Prop43.prop_4_3_ward_source`, `prop_4_3_pure_trace_solution` (`B08_01_Prop43.lean`); `AuditOther.B0801_prop43_algebra`, `B0801_prop43_pure_trace`. The prose interpretations are not formal assertions. |
| 17 | B03-31 Thm 5.1 (fractional Lambert expansion) | PARTIAL | `s = 1` resummation `B0331.lambert_resummation` with `tsum_pow_mul_odd`, `tsum_alternating_geom`, `summable_lambertKernel` (`B0331_Thm51.lean`). Theta triple product and the general-`s` coefficients not formalized. |
| 18 | B03-31 Thm 6.1 (Mellin transform, rational twists, cusp asymptotics) | NOT FORMALIZED | Needs Mellin inversion for Hurwitz zeta and cusp asymptotics. |
| 19 | B03-31 Thm 7.1 (no scalar `S`-modular weight) | NOT FORMALIZED | Needs theta modularity and cusp asymptotics. |
| 20 | B08-15 Thm 2.1 (transport identity) | PROVED (full) | `FractionalLens.theorem_2_1`, `transport_identity` (`B08_15_FractionalPointLens.lean`), `d ≥ 2`, `0 < s ≤ d`, nonnegative `I` with the explicit `IntegrableOn` branch hypotheses. |
| 21 | B08-15 Thm 3.1 (exact centered-ball magnification) | PROVED (full) | `FractionalLens.theorem_3_1`, `Mball_eq_ball_formula`: `Mball d s R = (Y(R)^d − X(R)^d)/R^d`. |
| 22 | B08-15 Cor 3.2 (annular sources) | PROVED (full) | `FractionalLens.corollary_3_2`, `Mannulus_eq_formula` (annulus profile `1_{(R₁,R₂]}`, equal a.e. to the paper's). |
| 23 | B08-15 Thm 4.1 (small-`R` expansion) | PARTIAL | Algebraic inverse-Taylor core `FractionalLens.small_R_coefficients` (`a₁,a₂,a₃`, `A = 2d/(p+1)`, `B/A = ((d+p−2)(d+2p−1))/(6(p+1)²)`). Analytic `O(R⁴)` remainder not formalized. |
| 24 | B08-15 Thm 4.3 (large-`R` master expansion) | PROVED (full) | `FractionalLens.large_R_master` (`O(R^{−2p−2}) + O(R^{−d(1+1/p)−1})`), `large_R_case_low` (`0<s<1`), `large_R_case_critical` (`s=1`), `large_R_case_high` (`1<s≤d`). |
| 25 | B08-15 Cor 4.4 (explicit demagnification radius for `0<s<1`) | PROVED (full) | `FractionalLens.demagnification_radius` with `demagRadius d s = max 1 (d·2^{d−1+d/p})^{p/((p+1)(p−d))}`, strict `< 1` for `R ≥ R₀`. |
| 26 | B08-15 Prop 5.2 (strict decay at `p = d`) | PROVED (full) | `FractionalLens.proposition_5_2`: `StrictAntiOn (fun R => Mball d 1 R) (Ioi 0)` and `∀ R > 0, 1 < Mball d 1 R`. |
| 27 | B08-15 Thm 5.3 (global magnification for `s ≥ 1`) | PARTIAL | `FractionalLens.dM_dp_partial_sign` (`∂_p Y < 0`, `∂_p X > 0`, `∂_p(Y^d − X^d) < 0` at the roots) and `global_magnification_abstract` (strict antitonicity + `M(d) > 1` ⇒ `M(p) > 1`). Differentiability of `p ↦ Yroot p R, Xroot p R` not formalized. |
| 28 | B08-15 Cor 5.4 (demagnification and minimum for `0<s<1`) | PARTIAL | Only `M_{d,s}(R) < 1` for `R ≥ R₀` (`FractionalLens.demagnification_radius`). Divergence as `R↓0`, the crossing interval, unimodality and the global minimum are not formalized. |
| 29 | B03-30 Thm 3.2 (resonance `s = m ∈ ℤ≥1`) | NOT FORMALIZED | Needs Mellin–Barnes expansion and triple-pole residue with Stieltjes constants. |
| 30 | B03-30 Prop 4.4 (failure of finite modular termination) | NOT FORMALIZED | Needs Mellin–Barnes expansion and nonvanishing at negative half-integers. |
| 31 | B03-30 Thm 5.2 (radial asymptotics at roots of unity) | PARTIAL | Finite root-of-unity identity `C₀ = 1/m`: `B0330.theorem_5_2_C0` (`B03_30_Roots.lean`), `AuditOther.B0330_C0`. Hurwitz/Mellin asymptotics not formalized. |

**Tally: 12 PROVED** (rows 2, 3, 6, 7, 13, 16, 20, 21, 22, 24, 25, 26; rows 2–3 in the
Fourier-coefficient model), **10 PARTIAL** (rows 1, 4, 5, 8, 12, 17, 23, 27, 28, 31),
**9 NOT FORMALIZED** (rows 9, 10, 11, 14, 15, 18, 19, 29, 30).

The toolkit files (`AuditB05.lean`, `AuditOther.lean`, `CycleLaplacian.lean`,
`MatrixToolkit.lean`, `OddGradedIndex.lean`, `FiniteFourierToolkit.lean`) also contain
finite cross-checks and sharpness witnesses for some of these statements; they are not
alternative proofs of the headline statements and are counted only in the inventory.

---

## 3. File inventory

`theorem`/`lemma` = count of top-level `theorem` and `lemma` declarations in the file;
`#print axioms` = number of printed axiom-audit lines (all exactly
`[propext, Classical.choice, Quot.sound]`).

| File (`results/lean/`) | Member (direction) | Lines | `theorem`/`lemma` | `#print axioms` | Content |
|---|---|---:|---:|---:|---|
| `B05_04_FiniteCycle.lean` | m2 (d1) | 1173 | 71 | 3 | B05-04 Thm 8 (full odd cycle), Prop 9 (even-cycle obstruction) |
| `B05_04_Theorem1.lean` | m2 (d1) | 222 | 5 | 1 | B05-04 Thm 1 abstract finite-dimensional matrix form |
| `B05_04_Theorem7ii.lean` | m2 (d1) | 197 | 6 | 2 | B05-04 Thm 7(ii) Kato computation on modes −2..2 |
| `B0504_Thm2.lean` | m3 (d2) | 599 | 43 | 7 | B05-04 Thm 2 + Cor 3 in the Fourier-coefficient model `ℤ → ℂ` |
| `B0504_Thm6.lean` | m3 (d2) | 735 | 42 | 9 | B05-04 Thm 6: abstract, finite-dim rigidity, truncated-circle index 1 |
| `B0504_Thm7i.lean` | m3 (d2) | 216 | 7 | 7 | B05-04 Thm 7(i): gauge conjugation, zero mode, periodic primitive |
| `B0331_Thm51.lean` | m3 (d2) | 123 | 4 | 4 | B03-31 Thm 5.1 `s = 1` Lambert resummation |
| `B02_10_Coeff.lean` | m1 (d3) | 96 | 2 | 1 | B02-10 Thm 3.3 coefficient identity |
| `B03_30_Roots.lean` | m1 (d3) | 105 | 5 | 2 | B03-30 Thm 5.2 `C₀ = 1/m` root-of-unity identity |
| `B08_01_FiniteLattice.lean` | m1 (d3) | 471 | 27 | 8 | B08-01 Cor 1.2 full finite-torus trace identity + symbol lemmas |
| `B08_01_Prop43.lean` | m1 (d3) | 65 | 2 | 2 | B08-01 Prop 4.3 algebraic Ward source / pure-trace solution |
| `B08_01_WardAbstract.lean` | m1 (d3) | 124 | 6 | 2 | B08-01 Thm 1.1 finite-discrete Ward identity |
| `AuditB05.lean` | m4 (d5) | 697 | 60 | 25 | Abstract B05-04 superalgebra, finite Witten/equivariant index, sharpness witnesses, even-cycle obstruction |
| `AuditOther.lean` | m4 (d5) | 230 | 8 | 7 | Finite cores for B08-01 Cor 1.2 / Prop 4.3, B08-15 transport Jacobians, B03-30, B02-10 |
| `FiniteFourierToolkit.lean` | m5 (d8) | 934 | 48 | 27 | Finite abelian group characters, orthogonality, DFT inversion/Parseval/convolution, Poisson summation, cycle Laplacian diagonalisation |
| `CycleDet.lean` | m6 (d6) | 204 | 17 | 4 | `∏_{k=1}^{N−1} 4 sin²(πk/N) = N²`, `^s → N^{2s}` (all `N ≥ 1`) |
| `CycleCheb.lean` | m6 (d6) | 285 | 9 | 1 | Chebyshev characteristic polynomial `∏(X − λ_k) = 2(T_N(X/2 − 1) − (−1)^N)` |
| `MatrixToolkit.lean` | m7 (d7) | 360 | 31 | 10 | PSD square root existence/uniqueness, kernel projectors, spectral sign, odd-operator identities |
| `OddGradedIndex.lean` | m7 (d7) | 227 | 15 | 4 | Graded index `dim ker(D on E₊) − dim ker(D on E₋) = Tr R`; finite-dimensional index rigidity |
| `CycleLaplacian.lean` | m7 (d7) | 240 | 16 | 6 | Cycle Laplacian energy identity, Hermiticity, PSD, kernel criterion, PSD square root |
| `B08_15_FractionalPointLens.lean` | m8 (d4) | 2943 | 101 | 15 | B08-15: transport identity, magnification formulas, large/small-`R` asymptotics, demagnification radius, monotonicity |

Sum: 10,246 lines / 525 declarations / 147 `#print axioms` lines.

---

## 4. Selected exact Lean statements

The full types of all declarations are in the member reports and in the source files;
the headline signatures are below (namespace qualification omitted where unambiguous).

### B05-04 Theorem 8 — `B0504.theorem8_odd_cycle` (m2)

```lean
theorem theorem8_odd_cycle (M : ℕ) (s : ℝ) (hs : 0 < s) :
    (∀ k : ZMod (2 * M + 1), Lap (2 * M + 1) (e k) = (lam (2 * M + 1) k : ℂ) • e k) ∧
    (Lap (2 * M + 1) = Diag (fun k : ZMod (2 * M + 1) => (lam (2 * M + 1) k : ℂ))) ∧
    (∀ k : ZMod (2 * M + 1), refl (2 * M + 1) (e k) = e (-k)) ∧
    (∀ u v : V (2 * M + 1), ip (Qs M s u) v = ip u (Qs M s v)) ∧
    ((refl (2 * M + 1)).comp ((Qs M s).comp (refl (2 * M + 1))) = -Qs M s) ∧
    ((Qs M s).comp (Qs M s) = fracLap (2 * M + 1) s) ∧
    (∀ β : ℝ, LinearMap.trace ℂ (V (2 * M + 1))
      ((refl (2 * M + 1)).comp (heat (2 * M + 1) s β)) = 1) ∧
    (∀ β : ℝ, LinearMap.trace ℂ (V (2 * M + 1)) (heat (2 * M + 1) s β) =
      (1 : ℂ) + 2 * ∑ m ∈ Finset.range M,
        (Real.exp (-β * (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1))) ^ s) : ℂ)) ∧
    (∏ k ∈ Finset.univ.erase (0 : ZMod (2 * M + 1)), lam (2 * M + 1) k = ((2 * M + 1 : ℝ)) ^ 2) ∧
    (∏ m ∈ Finset.range (2 * M),
        lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1)) = ((2 * M + 1 : ℝ)) ^ 2) ∧
    (detPrime (2 * M + 1) s = ((2 * M + 1 : ℝ)) ^ (2 * s)) ∧
    (∏ m ∈ Finset.range (2 * M),
        (lam (2 * M + 1) ((m + 1 : ℕ) : ZMod (2 * M + 1))) ^ s = ((2 * M + 1 : ℝ)) ^ (2 * s))
```

### B08-01 Corollary 1.2 — `B0801.corollary_1_2` (m1)

```lean
theorem corollary_1_2 {N : ℕ} [NeZero N] (ε s m2 r lamc : ℝ) (hs : 0 < s)
    (φ : B0801.Site N → ℝ) :
  ∑ i, B0801.Qii ε s m2 r lamc φ i
    = (s - 3 / 2) * B0801.Skin ε s φ - 3 / 2 * B0801.Spot ε m2 r lamc φ
```

with `Site N := Fin 3 → ZMod N`, `v ε k i = (2/ε) sin(π k_i/N)`, `q2 ε k = ∑_i v_i²`,
`lam ε s k = (q2 ε k)^s`, `bii ε s k i = s (q2 ε k)^{s−1} v_i²`, `Qii = quadForm φ (b_ii) − ½(Skin + Spot)`.

### B05-04 Theorem 2 — `B0504.theorem2_supertrace_eq_one` (m3)

```lean
theorem theorem2_supertrace_eq_one {s β : ℝ} (hs : 0 < s) (_hβ : 0 < β) :
    supertrace s β = 1
-- supertrace s β = ∑' n : ℤ, ip (e n) (Rop (heat s β (e n)))
```

### B08-15 Theorem 2.1 / Theorem 3.1 (m8)

```lean
theorem theorem_2_1 (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d)
    {I : ℝ → ℝ} (hI : ∀ u : ℝ, 0 ≤ I u)
    (hIp : IntegrableOn (fun y : ℝ => I (y - y ^ (-(pLens d s))) * y ^ (d - 1)) (Set.Ioi (1 : ℝ)))
    (hIm : IntegrableOn (fun x : ℝ => I (x ^ (-(pLens d s)) - x) * x ^ (d - 1)) (Set.Ioo (0 : ℝ) 1)) :
    (∫ u in Set.Ioi (0 : ℝ), I u * muTot d s u * u ^ (d - 1))
      = (∫ y in Set.Ioi (1 : ℝ), I (y - y ^ (-(pLens d s))) * y ^ (d - 1))
        + (∫ x in Set.Ioo (0 : ℝ) 1, I (x ^ (-(pLens d s)) - x) * x ^ (d - 1))

theorem theorem_3_1 (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d)
    {R : ℝ} (hR : 0 < R) :
    Mball d s R = ((Yroot (pLens d s) R) ^ d - (Xroot (pLens d s) R) ^ d) / R ^ d
```

### B08-15 Theorem 4.3 — `FractionalLens.large_R_master` (m8)

```lean
theorem large_R_master (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 < s) (hsd : s ≤ d) :
    (fun R : ℝ => Mball d s R -
        (1 + (d : ℝ) * R ^ (-(pLens d s + 1)) - R ^ (-((d : ℝ) * (1 + 1 / pLens d s)))))
      =O[atTop]
    (fun R : ℝ => R ^ (-(2 * pLens d s + 2)) + R ^ (-((d : ℝ) * (1 + 1 / pLens d s) + 1)))
```

### Cycle determinant — `CycleDet.prod_lam`, `CycleCheb.prod_lam_charpoly` (m6)

```lean
theorem CycleDet.prod_lam (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Ico 1 N, CycleDet.lam N k = (N : ℝ) ^ 2

theorem CycleCheb.prod_lam_charpoly (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (CycleCheb.lam N k)) =
      2 * ((Polynomial.Chebyshev.T ℝ (N : ℤ)).comp (Polynomial.X / 2 - 1) -
        Polynomial.C ((-1 : ℝ) ^ N))
```

---

## 5. What is not formalized and why

| Area | Statements | Blocking input |
|---|---|---|
| B02-10 §3 | Thm 6.1, 7.2, 7.4 | `ℚ_p` convergence / Teichmüller lift (6.1); `ℓ`-adic valuations of Eulerian polynomials and Newton polygon (7.2, 7.4); Mellin inversion for Thm 3.3 |
| B08-01 §4 | Thm 1.1 (integral form), Thm 2.2, Cor 4.2 | Lebesgue measure on `ℝ^{N³}` with quartic Boltzmann weight and differentiation under the integral; Fourier transform of homogeneous distributions; perturbative continuum limit |
| B03-31 §5 | Thm 5.1 (general `s`), Thm 6.1, Thm 7.1 | Jacobi triple product / theta series (not in Mathlib); Mellin inversion for Hurwitz zeta; modular transformation and cusp asymptotics |
| B05-04 §2 | Thm 1, Thm 6, Thm 7 (continuum parts), Thm 2/Cor 3 (Plancherel step) | `L²(T)` operator theory: fractional Sobolev domains `H^s(T)`, spectral theorem, trace-class `R e^{−βH_s}`, heat-trace continuity; Kato `O(a⁴)` expansion |
| B08-15 §6 | Thm 4.1 (analytic remainder), Thm 5.3 (differentiability in `p`), Cor 5.4 | Inverse-function analyticity at `y = 1`; differentiability of the roots in the exponent `p`; strict unimodality analysis |
| B03-30 §7 | Thm 3.2, Prop 4.4, Thm 5.2 (asymptotic part) | Mellin–Barnes contour and triple-pole residue; nonvanishing at negative half-integers; Hurwitz zeta asymptotics |

No claim in the paper was refuted; where a finite/abstract model was formalized the
paper's hypotheses were respected and boundary cases (even cycle `N = 2`, self-adjointness
of `Q_s`, oddness of the perturbation `M_f`) are witnessed in `AuditB05.lean` as
necessary (`AuditB05.B0504_selfadjoint_needed_supertrace`,
`AuditB05.B0504_selfadjoint_R_needed`, `AuditB05.Qhalf_det`, `AuditB05.Qhalf_ker_trivial`).

---

## 6. Provenance

* Swarm `smy6knuxp`: 8 members, `deepseek/deepseek-v4.1-flash`, reasoning effort `max`,
  300 steps per member, 720 min budget; 8/8 accepted.
* Member directories (gitignored): `.ultramath/smy6knuxp/m1` (d3: B08-01, B02-10, B03-30),
  `m2` (d1: B05-04 finite), `m3` (d2: B05-04 analytic/abstract + B03-31),
  `m4` (d5: audit/sharpness), `m5` (d8: finite Fourier toolkit), `m6` (d6: determinant
  via Chebyshev/root-of-unity), `m7` (d7: matrix-analysis toolkit), `m8` (d4: B08-15).
  Each contains `report.md` (status table for all 31 statements), `check.txt` and the
  original `.lean` files.
* The copies in `results/lean/` are byte-identical (`cmp`) to the submitted files.
