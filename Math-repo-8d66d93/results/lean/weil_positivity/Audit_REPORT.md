# REPORT — member m4 (swarm `smxv44sf4`), direction d3

## Audit of the m1 Weil-positivity snapshot + kernel-checked 16-mode Legendre certificate

Repository: `/workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo`
Working directory (all files below): `.ultramath/smxv44sf4/m4/`.
No file outside this directory was modified; nothing was committed.

---

## 0. Files delivered

| file | contents |
|---|---|
| `Snapshot.lean` | verbatim copy of `.ultramath/smxuwhn05/m1/weil_positivity.lean` (391 lines), the object of the audit |
| `Audit.lean` | new independent audit lemmas on top of `Snapshot.lean`: pole-term convention, conjugation pairing, zero at `γ=0`, ball-vs-strip reparametrisation, multiplicity weights, real-vs-complex convergence, junk-value documentation |
| `Legendre16.lean` | kernel-checked finite-dimensional perturbation lemmas + concrete rational Cholesky certificates `L05`,`L08` (`B05`,`B08`), and the conditional 16-mode Legendre positivity theorems |
| `dump_matrix.py`, `dump_matrix100.py` | recomputation of the 16-mode Legendre matrix `A^(L)` (note Table 5.1) at 50 and 100 decimal digits |
| `gen_cert.py`, `gen_lean.py` | generation of the rational Cholesky certificates and of `Legendre16.lean` |
| `verify_legendre16.py` | external high-precision check of the entrywise hypothesis `|A^(L)_ij − B_ij| ≤ η` used by `Legendre16.lean` |
| `matrices_50dps.pkl`, `matrices_100dps.pkl`, `cert_0_5.*`, `cert_0_8.*` | cached numerical/rational data |
| `snapshot_compile.out`, `audit_compile.out`, `legendre_compile.out`, `verify_legendre16.out` | recorded outputs quoted below |

---

## 1. Rebuild commands and verified outputs

Run from the working directory `.ultramath/smxv44sf4/m4/`:

```bash
# snapshot (2.9 s)
lean Snapshot.lean
# produces Snapshot.olean needed by Audit.lean
lean -o Snapshot.olean Snapshot.lean
# audit lemmas (2.7 s)
LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean
# finite-dimensional certificate (2.7 s)
LEAN_PATH="$PWD:$LEAN_PATH" lean Legendre16.lean

# regenerate the numerical input and the certificate (optional; slow: ~63 s + ~76 s)
python3 dump_matrix.py        # writes matrices_50dps.pkl
python3 dump_matrix100.py     # writes matrices_100dps.pkl
python3 gen_cert.py           # writes cert_0_5.txt, cert_0_8.txt
python3 gen_lean.py           # writes Legendre16.lean
# fast external check (0.1 s, uses saved pickles)
python3 verify_legendre16.py
```

All three `lean` commands exit 0. No `sorry`/`admit`/`native_decide`/`axiom`
declarations occur in any of the three Lean files (`grep` returns none for
`sorry|admit|native_decide`, and no `axiom` declaration; `#print axioms` is
used only for auditing).

Axioms output:

* `Snapshot.lean` — 18 `#print axioms` lines, all
  `[propext, choice, Quot.sound]` in the pretty-printer of
  `open Classical` (i.e. `Classical.choice`; the audit
  `results/kk-lean-audit.md` §4 verified `choice` is `Classical.choice`).
  One cosmetic linter warning: duplicate namespace
  `WeilPositivity.WeilPositivity` at `Snapshot.lean:295`.
* `Audit.lean` — 18 `#print axioms` lines, all
  `[propext, choice, Quot.sound]` (`choice` = `Classical.choice`, same
  `open Classical`).
* `Legendre16.lean` — 12 `#print axioms` lines, all
  `[propext, Classical.choice, Quot.sound]`:
  `sq_sum_abs_le_card_mul_sum_sq`, `abs_quad_sub_le`,
  `bound_conjTranspose_mul_self_add`, `posDef_of_entrywise_close`,
  `bound_L05`, `B05_isHermitian`, `B05_posDef`,
  `legendre16_L05_posDef_of_entrywise_bound`, `bound_L08`,
  `B08_isHermitian`, `B08_posDef`,
  `legendre16_L08_posDef_of_entrywise_bound`.

The full recorded outputs are in `snapshot_compile.out`,
`audit_compile.out`, `legendre_compile.out`.

---

## 2. Line-by-line audit of `Snapshot.lean` against note §4 and `kk-lean-audit.md` §3.2

Notation of the note: `fhat f z = ∫_ℝ f(u) e^{izu} du`,
`Φ(s) = fhat f ((s−1/2)/i) = ∫_ℝ f(u) e^{(s−1/2)u} du`,
`Q(f) = Σ_ρ Φ(ρ)^2 = Σ_ρ F((ρ−1/2)/i)^2` over nontrivial zeros, with the
symmetric prescription `lim_{T→∞} Σ_{|γ|≤T}` in §1 and `F = fhat f`.

### 2.1 Checklist items

| item | note target | snapshot status | audit verdict / correction |
|---|---|---|---|
| Fourier normalisation | `f̂(t)=∫f(u)e^{itu}du`, inversion `1/(2π)` | `fhat f z = ∫ u, f u * exp (I*z*u)`; `Phi f s = ∫ u, f u * exp ((s−1/2)*u)` | **matches the note directly**; no 2π rescaling and no Mathlib `Real.fourierIntegral` is used. `Phi_eq_fhat` checked by us; correct. |
| `Φ(s)` and critical line | `Φ(1/2+it)=f̂(t)` | `Phi_critical_line` proves `Φ(1/2+iγ) = ∫ f(u) cos(γu) du ∈ ℝ` for `EvenRealTest f` | correct; uses evenness of `f` to kill the sine part. |
| pole terms | (3.1) has `Φ(1)+Φ(0)`; for even `f`, `Φ(1)=Φ(0)=F(i/2)=F(−i/2)`, (4.7) has `2F(i/2)^2` | `Phi_one_sub`, `Phi_one_eq_Phi_zero` | **correct**, but the comment in `Snapshot.lean:117-118` calling both “pole terms” is terminology: only `s=1` is a pole of `ζ`; `Φ(0)` is its reflection `1−s`. Audit.lean adds exact identities `fhat_I_div_two_eq_Phi_zero : F(i/2)=Φ(0)`, `Phi_one_eq_fhat_neg_I_div_two : Φ(1)=F(−i/2)`, `fhat_I_div_two_eq_fhat_neg_I_div_two : F(i/2)=F(−i/2)` for even `f`. |
| trivial zeros | excluded from the sum over `ρ` | `NontrivialZero ρ := ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬∃ n, ρ = −2(n+1)` | **correct**. `ρ ≠ 1` is redundant (`riemannZeta_one_ne_zero`), harmless. Mathlib `riemannZetaZeros` includes trivial zeros, so the filter is necessary and present. (d4 investigates the full zero-structure equivalence.) |
| `s=1`, `s=0` | `s=1` excluded from zero sum; `Φ(0)` present by reflection; `ζ(0)=−1/2≠0` | `NontrivialZero` excludes `ρ≠1`; `Phi_one_eq_Phi_zero` | correct. No zero at `0` is possible; not part of the snapshot sum. |
| multiplicity | note `Σ_ρ` counts zeros **with multiplicity** (Riemann–von Mangoldt convention) | `Qtrunc` sums over the `Finset` `(zerosInBall T).filter NontrivialZero`, i.e. **distinct** zeros | **mismatch in value**: a multiple zero is counted once. Under RH the sign/positivity survives because every summand is a nonnegative square; `Audit.weighted_Qtrunc_re_nonneg_of_RH` proves the nonnegativity for any nonnegative weight `w : ℂ → ℝ` (e.g. the multiplicity function), and `weighted_Qtrunc_im_eq_zero_of_RH` proves reality. The distinct-zero sum is the special case `w = 1`. The actual multiplicity-weighted definition is the object of direction d1. |
| absolute convergence vs symmetric limit | §1 symmetric `lim_{T→∞} Σ_{|γ|≤T}`; R3 says absolute for `C_c^∞` | `Qtrunc f T = ∑_{ρ∈zerosInBall T, nontrivial} Φ(ρ)^2`; `WeilSum f L := Tendsto (fun T => Qtrunc f T) atTop (𝓝 L)`; `WeilConvergence` explicitly unproved | **correctly left unproved**. Mathlib has only local finiteness (`IsCompact.inter_riemannZetaZeros_finite`), not the zero-counting bound `N(T)=O(T log T)` nor absolute summability; the note's absolute convergence is not formalised. |
| `Q(f)` definition | (4.1) `Q(f)=Σ_ρ ĝ((ρ−1/2)/i)`; for even real `f`, `g=f*f` and `ĝ(z)=F(z)^2`, i.e. `Σ_ρ F((ρ−1/2)/i)^2` | `Qtrunc f T = ∑ (Phi f ρ)^2` | **correct for even real `f`** modulo distinct-zero/multiplicity and ball-vs-strip caveats above. No convolution theorem `fhat (f*f) = (fhat f)^2` is proved, but the task statement itself writes `Q(f)=Σ Φ(ρ)^2`, so this is definitionally faithful. |
| complex `f` / Schwartz class | note §4.1 defines `g=f⋆f̃`, `f̃(x)=conj f(−x)`; under RH `Q(f)=Σ|f̂(γ)|^2`; R7 says complex and Schwartz equivalently | `EvenRealTest f = ContDiff ℝ ⊤ ∧ HasCompactSupport ∧ Even`, with `f : ℝ → ℝ` only | **restriction**: complex-valued test functions, the `f̃` convention (audit F2), and Schwartz class are not formalised. All snapshot claims must be read as “even real `C_c^∞`” only. |
| `RH ⇒ Q(f) ≥ 0` | (4.2): under RH `Q(f)=Σ F(γ_ρ)^2=2Σ_{γ>0}F(γ)^2≥0` | `Phi_sq_eq_of_RH`, `re_Qtrunc_nonneg_of_RH`, `im_Qtrunc_eq_zero_of_RH`, `Qtrunc_re_mono_of_RH`, `RH_implies_WeilSum_nonneg`, `weilSum_of_isWeilLimit`, `weilPositivity_of_RH` | **correct**; proves the limit form unconditionally in the limit (`RH → WeilPositivity`). However the snapshot never states the pairing `Q = 2Σ_{γ>0}F(γ)^2` nor the zero at `γ=0`. Audit.lean supplies both: `NontrivialZero.conj`, `conj_mem_zerosInBall`, `Qtrunc_eq_ofReal_sum_of_RH`, `sum_neg_eq_sum_pos_of_RH`, `eq_half_of_im_eq_zero_of_RH`, `sum_im_eq_zero_of_RH`, `Qtrunc_eq_pair_of_RH`. |
| zero at `γ=0` | contributes `F(0)^2` once (no factor 2) | not treated in snapshot | Audit.lean proves: under RH the only nontrivial zero with `Im ρ = 0` is `ρ = 1/2`; the zero-imaginary part of the truncation equals `if 1/2 ∈ zBall T then Φ(1/2)^2 else 0` (`sum_im_eq_zero_of_RH`). |
| ball vs vertical strip | §1 cutoff is `|γ|≤T`; snapshot uses closed ball `|ρ|≤T` | `zerosInBall T` = zeros in `Metric.closedBall 0 T` | **convention difference**. Under RH, `|ρ|² = 1/4+(Im ρ)²`, so ball radius `√(T²+1/4)` is exactly strip `|Im ρ|≤T` (`T≥0`). Audit.lean defines `Qstrip` and proves `Qstrip_eq_Qtrunc_of_RH : Qstrip f T = Qtrunc f (√(T²+1/4))`. Without RH the ball cutoff implies the strip cutoff (`|ρ|≤T ⇒ |Im ρ|≤T`), while the converse needs a bound on `Re ρ`; limits agree under the unproved absolute convergence. |
| Weil criterion (4.8) | `RH ↔ ∀ f even real C_c^∞, Q(f)≥0`; converse Weil 1952 cited, not proved | `WeilPositivity`, `WeilPositivityQ`, `WeilConverse`, `weil_criterion_of_converse`, `weil_criterion_Q_of_converse` | correct architecture: forward direction proved; **converse is an explicit named hypothesis, never proved**. See corrections C4–C5 below on the exact form of `WeilConvergence` / `WeilQ` / `WeilConverse`. |
| archimedean (4.3), prime-only (4.7), explicit formula (3.1)/(3.2), half-line (3.7), Gaussian (4.9)–(4.11) | note R3/R5/R6/R8 | **not formalised** | remain named hypotheses (direction d2). Mathlib has no Hadamard product/contour explicit formula for `ζ` (audit F6). Do not claim any of these identities in Lean. |
| 16-mode Legendre positivity (R9 / Table 5.1) | numerical 50-digit matrix `A^(L)` positive definite for `L=0.5,0.8` | **not formalised** | direction of this report: kernel-checked perturbation algebra and rational certificate matrices, plus external high-precision verification; see §4. Not an unconditional Lean proof of R9 (the explicit formula and quadrature bounds are not in Lean). |

### 2.2 Declaration-by-declaration map of `Snapshot.lean`

| snapshot declaration | line | matches note | audit note |
|---|---:|---|---|
| `EvenRealTest` | 43 | `C_c^∞(ℝ)` even real | restriction of note’s complex test class; correct for (4.2) real case |
| `fhat` | 59 | `f̂(z)=∫f(u)e^{izu}du` | exact note convention |
| `Phi` | 64 | `Φ(s)=∫f(u)e^{(s−1/2)u}du` | exact |
| `Phi_eq_fhat` | 78 | `Φ(s)=f̂((s−1/2)/i)` | proved |
| `Phi_conj` | 87 | `conj Φ(s)=Φ(conj s)` for real `f` | proved; feeds conjugation pairing |
| `Phi_one_sub` | 99 | `Φ(1−s)=Φ(s)` for even `f` | proved |
| `Phi_one_eq_Phi_zero` | 113 | `Φ(1)=Φ(0)` | proved; terminology comment see C7 |
| `Phi_critical_line` | 120 | `Φ(1/2+iγ)=∫f(u)cos(γu)du` | proved |
| `NontrivialZero` | 161 | zeros excluding trivial zeros and `1` | correct; `ρ≠1` redundant |
| `zerosInBall` | 169 | closed ball `|ρ|≤T` | ball cutoff, not strip (C2) |
| `Qtrunc` | 179 | truncated (4.1) | distinct zeros only (C1) |
| `Phi_sq_eq_of_RH` | 184 | (4.2) summand `Φ(ρ)^2=ofReal(F(γ)^2)` | proved |
| `re_Qtrunc_nonneg_of_RH` | 200 | (4.2) truncation positivity | proved |
| `im_Qtrunc_eq_zero_of_RH` | 211 | reality on critical line | proved |
| `Qtrunc_re_mono_of_RH` | 222 | monotone truncations | proved |
| `WeilSum` | 244 | symmetric limit `T→∞` | complex `Tendsto`; correct |
| `RH_implies_WeilSum_nonneg` | 249 | (4.2) limit form | proved |
| `IsWeilLimit` | 269 | real-part limit | weaker than `WeilSum` without RH (C3) |
| `weilSum_of_isWeilLimit` | 274 | real limit + RH → complex limit | proved |
| `WeilPositivity` | 295 | limit form of (4.8) side | no existence requirement (C5) |
| `weilPositivity_of_RH` | 300 | (4.2)/R7 easy direction | proved |
| `WeilQ` | 307 | total function `Q(f)` | junk value `0` if no real limit (C4) |
| `WeilQ_eq_of_tendsto` | 310 | uniqueness of limit | proved |
| `WeilConvergence` | 318 | existence of real limits | real parts only; complex equivalent under RH (C3) |
| `WeilPositivityQ` | 322 | `∀ f, 0 ≤ Q(f)` | depends on `WeilQ` junk value (C4) |
| `weilQ_nonneg_of_WeilPositivity` | 326 | `WeilConvergence ∧ WeilPositivity → WeilPositivityQ` | proved |
| `weil_criterion_mp` | 335 | RH ⇒ positivity | proved, but vacuous on nonconvergent `f` because of `WeilQ` junk value (C4) |
| `WeilConverse` | 346 | Weil 1952 converse | named hypothesis, NOT proved |
| `weil_criterion_of_converse` | 351 | `RH ↔ WeilPositivity` | conditional on `WeilConverse`, correct |
| `weil_criterion_Q_of_converse` | 357 | `RH ↔ WeilPositivityQ` | conditional on `WeilConverse` + `WeilConvergence`, correct |

---

## 3. `Audit.lean`: new proved audit lemmas

All theorems below are proved (no hypotheses beyond the explicit arguments;
axioms `[propext, Classical.choice, Quot.sound]`). `zBall T` is the same
filtered finset as in `Qtrunc`:
`zBall T := (zerosInBall T).filter (fun ρ => NontrivialZero ρ)`.

| declaration | statement (informal) | note match |
|---|---|---|
| `fhat_I_div_two_eq_Phi_zero` | `F(i/2) = Φ(0)` | pole term `F(i/2)^2` of (4.7) |
| `Phi_one_eq_fhat_neg_I_div_two` | `Φ(1) = F(−i/2)` | (3.1) `Φ(1)` |
| `fhat_I_div_two_eq_fhat_neg_I_div_two` | even `f`: `F(i/2)=F(−i/2)` | `Φ(1)+Φ(0)=2Φ(1)=2F(i/2)` |
| `NontrivialZero.conj` | `ρ` nontrivial zero ⇒ `conj ρ` nontrivial zero | (4.2) conjugation pairing; uses `riemannZeta_conj` |
| `conj_mem_zerosInBall` | `ρ ∈ zerosInBall T ⇒ conj ρ ∈ zerosInBall T` | ball invariance |
| `conj_mem_zBall` | same for `zBall T` | filtered set invariance |
| `Phi_sq_conj_eq_of_RH` | RH ⇒ `(Φ(conj ρ))^2 = (Φ(ρ))^2` for nontrivial `ρ` | (4.2) pair equality |
| `Qtrunc_eq_ofReal_sum_of_RH` | under RH, `Qtrunc f T = ↑(Σ_{ρ∈zBall T} (∫ f(u)cos(Im ρ·u)du)^2)` | (4.2) real-square sum |
| `sum_neg_eq_sum_pos_of_RH` | under RH, sum over `Im ρ<0` = sum over `Im ρ>0` | (4.2) factor 2 |
| `eq_half_of_im_eq_zero_of_RH` | under RH, nontrivial zero with `Im ρ=0` equals `1/2` | zero at `γ=0` |
| `sum_im_eq_zero_of_RH` | under RH, `Im ρ=0` part equals `if 1/2∈zBall T then Φ(1/2)^2 else 0` | (4.2) zero-at-origin once |
| `Qtrunc_eq_pair_of_RH` | under RH, `Qtrunc f T = (if 1/2∈zBall T then Φ(1/2)^2 else 0) + 2 Σ_{Im ρ>0} Φ(ρ)^2` | **statement of (4.2) with pairing and zero at 0** |
| `Qstrip`, `Qstrip_eq_Qtrunc_of_RH` | for `T≥0`, under RH, strip truncation `|Im ρ|≤T` equals ball truncation `Qtrunc f (√(T²+1/4))` | audit caveat (ii): ball vs strip |
| `weighted_Qtrunc_re_nonneg_of_RH`, `weighted_Qtrunc_im_eq_zero_of_RH` | under RH, `Σ w(ρ)Φ(ρ)^2` is real and has nonnegative real part for any `w≥0` | audit caveat (i): multiplicity weights preserve positivity |
| `WeilConvergenceC`, `weilConvergenceC_iff_of_RH` | complex convergence `∃ L:ℂ, WeilSum f L`; under RH equivalent to snapshot’s real-part `WeilConvergence` | audit caveat (iii)/C3 |
| `WeilQ_eq_zero_of_no_limit` | if no real limit exists then `WeilQ f = 0` | documents junk-value vacuity C4 |

---

## 4. Finite-dimensional 16-mode Legendre positivity certificate (`Legendre16.lean`)

### 4.1 What is kernel-checked in Lean

`Legendre16.lean` contains:

* generic inequalities:
  * `sq_sum_abs_le_card_mul_sum_sq`: Chebyshev/Cauchy–Schwarz
    `(Σ|x_i|)^2 ≤ n Σ x_i^2`;
  * `abs_quad_sub_le`: for real matrices `A,B` with
    `|A_ij − B_ij| ≤ η`, `|xᵀ(A−B)x| ≤ η · n · (xᵀx)`;
  * `bound_conjTranspose_mul_self_add`: for `B = LᴴL + c•1` with `c>0`,
    `c (xᵀx) ≤ xᵀBx` (using `Matrix.posSemidef_conjTranspose_mul_self`);
  * `posDef_of_entrywise_close`: if `A` is Hermitian, `B` satisfies
    `c (xᵀx) ≤ xᵀBx`, `|A_ij−B_ij| ≤ η`, and `n η < c`, then `A.PosDef`.
* concrete rational data, generated from the note’s matrix `A^(L)`:
  * `L05 : Matrix (Fin 16) (Fin 16) ℚ` — lower-triangular Cholesky factor
    of `A^(0.5) − 10^{-8} I` rounded to denominator `10^12`;
    `c05 = 1/10^8`, `eta05 = 1/10^11`,
    `B05 = L05ᴴ L05 + c05 • 1` (cast to `ℝ`);
  * `L08` — lower-triangular Cholesky factor of `A^(0.8) − 2·10^{-16} I`
    rounded to denominator `10^20`; `c08 = 1/5·10^{15} = 2·10^{-16}`,
    `eta08 = 1/10^19`, `B08 = L08ᴴ L08 + c08 • 1`.
* proved theorems:
  * `B05_isHermitian`, `B05_posDef`, `B08_isHermitian`, `B08_posDef`;
  * `legendre16_L05_posDef_of_entrywise_bound`:
    any Hermitian `A : Matrix (Fin 16) (Fin 16) ℝ` with
    `∀ i j, |A i j − B05 i j| ≤ 10^{-11}` is `A.PosDef`;
  * `legendre16_L08_posDef_of_entrywise_bound`:
    the analogue with tolerance `10^{-19}` for `B08`.

The proofs use no analytic input and no computation on the 256 entries:
positivity of `B05`,`B08` comes from `LᴴL ≽ 0` plus `c•1 ≻ 0`; the
entrywise hypothesis is the only bridge to the note’s matrix.

### 4.2 External verification of the entrywise hypothesis (`verify_legendre16.out`)

The matrices `A^(0.5)`, `A^(0.8)` are recomputed with the exact formula of
note §5 / `results/kk_weil_positivity_matrix.py` at 50 and 100 decimal digits
(no zeros, formula (4.7), prime powers up to `n < e^{2L}`: `n=2` for `L=0.5`,
`n=2,3,4` for `L=0.8`). `verify_legendre16.py` prints:

```
L=0.5: max|A50-A100|=3.2544007e-34
  c=1e-8 eta=1.0e-11  max|A-B|=1.4829733e-12  16*eta=1.6e-10  eta_actual<=eta: True  16*eta<c: True
  min eigenvalue(A) = 0.0000009403923944519965183600324  >0: True
  rational entries of L: lower triangular with positive diagonal: True
L=0.8: max|A50-A100|=3.1672984e-32
  c=2e-16 eta=1.0e-19  max|A-B|=1.3583641e-20  16*eta=1.6e-18  eta_actual<=eta: True  16*eta<c: True
  min eigenvalue(A) = 5.749874382062685245348211e-16  >0: True
  rational entries of L: lower triangular with positive diagonal: True
PASS
```

The smallest eigenvalues reproduce note Table 5.1 / audit §3.4:
`9.4039239445199651836·10^{-7}` (`L=0.5`) and
`5.7498743820626852453·10^{-16}` (`L=0.8`).

### 4.3 What is hypothesised / not proved here (important)

* The explicit formula (4.7) that identifies `Q(f_m,f_n)` with the computed
  matrix `A^(L)` is **not formalised in Mathlib** (audit F6) and is not proved
  in `Legendre16.lean`. It remains a named hypothesis/direction d2.
* The numerical evaluation uses high-precision floating-point quadrature
  (`mpmath` 50 and 100 dps, agreement `<3.3·10^{-32}`), **not**
  interval-arithmetic error bounds and not a Lean proof of quadrature error.
  Therefore the statement “the note’s analytical matrix `A^(L)` is positive
  definite” is **not** an unconditional Lean theorem here; only the
  conditional theorem of §4.1 plus the external high-precision check is
  supplied. In particular audit errata F4 (“unconditionally” in R9) is not
  repaired by this file.
* No claim is made about `Q(f)` for general `f ∈ C_c^∞`, only for the
  finite-dimensional Legendre subspace and only under the entrywise bound.

---

## 5. Concrete correction list for the m1 snapshot (and note)

Numbered corrections, with what was proved in `Audit.lean` where applicable:

* **C1 (multiplicity).** `Qtrunc` sums distinct zeros; the note’s `Σ_ρ`
  counts multiplicity. For the positivity claim this is harmless
  (`weighted_Qtrunc_re_nonneg_of_RH` covers arbitrary nonnegative weights),
  but it changes the value of `Q(f)` whenever a zero is multiple. Add a
  multiplicity-weighted definition (direction d1) or state the distinct-zero
  convention explicitly. Do not present `Qtrunc` as literally equal to the
  note’s `Q(f)` without that convention.
* **C2 (ball vs strip).** The snapshot truncates by `|ρ|≤T`; the note §1 uses
  `|γ|≤T`. Under RH they agree after `T ↦ √(T²+1/4)`
  (`Qstrip_eq_Qtrunc_of_RH`); without RH the ball cutoff implies the strip
  cutoff, and equality of limits requires the unproved absolute convergence.
  State the cutoff convention in every theorem name/report line.
* **C3 (real vs complex convergence).** `WeilConvergence` is convergence of
  the real parts `IsWeilLimit`; complex convergence is the faithful
  `WeilSum f L`. Under RH they coincide
  (`weilConvergenceC_iff_of_RH`); without RH the snapshot’s hypothesis is
  weaker than the note’s symmetric-limit definition.
* **C4 (junk value).** `WeilQ` is defined as the limit if it exists and `0`
  otherwise. Consequently `weil_criterion_mp : RiemannHypothesis →
  WeilPositivityQ` is formally true but **vacuous on non-convergent `f`**
  (`WeilQ_eq_zero_of_no_limit` records this). Use the limit form
  `weilPositivity_of_RH` or assume `WeilConvergence`/`WeilConvergenceC`.
* **C5 (form of the converse).** `WeilConverse := WeilPositivity →
  RiemannHypothesis` uses the limit-only `WeilPositivity` (no existence
  requirement). The faithful “(4.8) ⇒ RH” should require convergence of the
  sums for every test function; `weil_criterion_Q_of_converse` correctly
  takes `hlim : WeilConvergence` for the `Q` form. State this distinction
  wherever the criterion is quoted.
* **C6 (pairing and zero at `γ=0`).** The snapshot proves termwise positivity
  but does not state the note’s pairing `Q=2Σ_{γ>0}F(γ)^2`, nor the single
  contribution `F(0)^2` if `ζ(1/2)=0`. Added and proved in
  `Qtrunc_eq_pair_of_RH` (uses `riemannZeta_conj`; under RH any zero with
  `Im=0` is `1/2`).
* **C7 (pole terminology).** Only `s=1` is a pole of `ζ`; `Φ(0)` is the
  reflection `s↦1−s` of the pole term. Values are correct
  (`Phi_one_eq_Phi_zero`, plus Audit identities `F(i/2)=Φ(0)` and
  `Φ(1)=F(−i/2)`), but comments should say “reflected pole term”, not
  “two poles”.
* **C8 (test-function class).** Snapshot covers only real-valued even
  `C_c^∞`. The note’s complex case uses `g = f⋆f̃` with
  `f̃(x)=conj f(−x)` (audit F2); under RH it gives
  `Q(f)=Σ|f̂(γ)|²≥0`. Schwartz class and complex `f` are not formalised.
  Restrict all snapshot claims to `EvenRealTest` in reports.
* **C9 (normalisation).** No correction needed: `fhat`/`Phi` use the note’s
  `e^{izu}` convention directly, not Mathlib’s `e^{−2πivx}`; verified by
  `Phi_eq_fhat`. Record this explicitly because it is the main mismatch
  hazard (audit checklist §3.2).
* **C10 (trivial zeros / `s=1`).** Correct: `NontrivialZero` filters
  `riemannZetaZeros` to exclude `−2(n+1)` and `1`. `ρ ≠ 1` is redundant
  (`riemannZeta_one_ne_zero`), harmless. No correction needed.
* **C11 (missing analytic formulas).** (3.1)/(3.2)/(4.3)/(4.7)/(4.9)–(4.11)
  and half-line (3.7) are not formalised; keep them as named hypotheses
  (direction d2). `WeilConvergence` (absolute summability of the zero sum)
  is likewise unproved; Mathlib lacks `N(T)=O(T log T)`. Complies with the
  task rule: never claim the converse (Weil 1952) proved.
* **C12 (minor).** `Snapshot.lean:295` duplicate namespace linter warning;
  `fhat` integrability is not separately proved (only `Phi` integrand),
  harmless because `fhat` is used through `Phi_eq_fhat`. `WeilQ` chooses
  `Classical.choose` of a real limit; uniqueness is `WeilQ_eq_of_tendsto`.

---

## 6. Honest summary of proved vs hypothesised

**Proved / kernel-checked in this directory**

* Verbatim snapshot compiles, 18 axiom lines standard.
* 18 new audit lemmas in `Audit.lean`, all standard axioms: pole-term
  identities, conjugation invariance, real-square sum, conjugation pairing,
  zero at `γ=0` once, ball-vs-strip reparametrisation under RH,
  nonnegative multiplicity weights, real-vs-complex convergence equivalence
  under RH, junk-value lemma.
* Finite-dimensional algebra in `Legendre16.lean`: perturbation lemma,
  quantitative bound for `LᴴL+c•1`, concrete rational matrices `B05`,`B08`
  positive definite, conditional 16-mode positivity theorems.
* External numerical verification (`verify_legendre16.py`) at 50/100 dps:
  entrywise closeness and `16η<c` pass; eigenvalues match note Table 5.1.

**Hypothesised / not proved**

* Riemann Hypothesis is used only as an explicit argument `hRH :
  RiemannHypothesis`; no proof of RH.
* Weil’s converse (1952) is the named hypothesis `WeilConverse`; never
  proved.
* Convergence/existence of the symmetric zero limits (`WeilConvergence`,
  `WeilConvergenceC`) is unproved.
* Explicit formula (3.1)/(3.2), archimedean (4.3), prime-only (4.7),
  Gaussian (4.9)–(4.11), half-line (3.7) are not formalised.
* The bridge from the note’s analytic matrix `A^(L)` to the rational
  certificate `B05`/`B08` is the external high-precision computation
  (not a formal interval proof) plus the unproved explicit formula (4.7).
* Multiplicity-weighted zero sums, complex test functions, Schwartz class,
  zero-counting `N(T)`, absolute convergence are not formalised here
  (directions d1/d2/d4).
