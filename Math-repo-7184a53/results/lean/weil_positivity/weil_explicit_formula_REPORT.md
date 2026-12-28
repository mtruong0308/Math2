# REPORT — Direction d2 (member m6): Explicit-formula hypothesis and test-function analytic core

**Swarm:** `smxv44sf4` — **Member:** m6 — **Direction:** d2
**File:** `.ultramath/smxv44sf4/m6/weil_explicit_formula.lean` (1238 lines, `import Mathlib`)
**Status:** compiles with `lean weil_explicit_formula.lean` (exit 0); no `sorry`, `admit`,
`native_decide` or `axiom`; all 52 `#print axioms` lines are
`[propext, choice, Quot.sound]` (with `open Classical`, `choice` = `Classical.choice`).

## 0. What this file does (summary)

Builds on the m1 snapshot (`WeilPositivity`, swarm `smxuwhn05`) and adds:

1. **Test-function analytic core:** a corrected test-function class `EvenRealTest`
   (`ContDiff ℝ ∞`, compact support, even), the transforms `fhat` and `Phi`, their
   normalisation identities, the **entireness** of `Phi` (`Phi_differentiable`), the
   convolution identity `Phi_convSelf : Phi (f * f) s = (Phi f s)^2`, and the
   Fourier-transform form `Qtrunc_eq_fhat_sum` of (4.1).
2. **Zero symmetries and the conjugation pairing (4.2):** conjugation symmetry of
   `NontrivialZero`; functional-equation symmetry `ρ ↦ 1 - ρ`
   (`NontrivialZero.one_sub`, using a proof that `ζ(-k) ≠ 0` for odd `k`); and the
   exact pairing identity `Qtrunc_pairing_of_RH` / `re_Qtrunc_eq_of_RH`:
   `Q_T(f) = 2 Σ_{ρ ∈ zeroSet T, Im ρ > 0} Φ(ρ)^2 + [1/2 ∈ zeroSet T] Φ(1/2)^2`,
   i.e. `2 Σ_{γ>0} F(γ)^2` plus a single `F(0)^2 = (∫ f)^2` if `ζ(1/2) = 0`.
3. **Weil's explicit formula (3.1)/(3.2) as named hypotheses** `ExplicitFormula31`
   and `ExplicitFormula`, with a proof of their equivalence for even real `f`.
4. **Derivation of the prime-only formula (4.7)** from (3.2) + convergence of the
   zero sum + the archimedean identity (4.3): `weilQ_eq_geometric`.
5. **Weil's criterion in the prime-only form:** conditional on the explicit formula,
   convergence, the archimedean identity and Weil's converse, `RH ↔ (4.7) ≥ 0`
   (`weil_criterion_geometric`), and the equivalence of the zero-side and prime-side
   positivity statements (`weilPositivityQ_iff_geometric`).
6. **Supplements:** `Phi(0) = f̂(i/2)`, evenness of `f̂`, summability of the prime
   sum, and the archimedean integral written with `Φ` on the critical line.

Everything that the note obtains by contour integration, Hadamard products, the
Gauss representation of the digamma function, or zero counting is **not proved
here**; it is isolated as a named `Prop` (see §2).

## 1. Normalisation vs the note (kk-weil-explicit-formula.md §1, §3, §4)

| note | Lean | note equation |
|---|---|---|
| `f : ℝ → ℝ` even, `C_c^∞` | `EvenRealTest f := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Function.Even f` | §1, §4.1 |
| `f̂(z) = ∫_ℝ f(u) e^{izu} du` | `fhat f z = ∫ u, (f u : ℂ) * Complex.exp (I * z * u)` | §1 (no `2π`; Mathlib's `𝓕` is not used) |
| `Φ(s) = ∫_ℝ f(u) e^{(s−1/2)u} du = f̂((s−1/2)/i)` | `Phi f s = ∫ u, (f u : ℂ) * exp ((s − 1/2) * u)`; `Phi_eq_fhat` | §1 |
| `Φ(1−s) = Φ(s)` for even `f` | `Phi_one_sub` | proof of (3.1) |
| `Φ(1) = Φ(0)` | `Phi_one_eq_Phi_zero` | (3.1) → (3.2) |
| `Φ(1/2+it) = φ(t) = ∫ f(u) cos(tu) du ∈ ℝ` | `Phi_critical_line`, `Phi_critical_line_neg`, `Phi_one_im`, `Phi_zero_im`, `Phi_half_eq` | §1, (3.2) |
| `Φ` entire | `Phi_differentiable` | §1 (entire `f̂`) |
| `g = f * f`, `ĝ(z) = F(z)^2` | `convSelf f u = ∫ x, f x * f (u−x)`; `Phi_convSelf : Phi (convSelf f) s = (Phi f s)^2` | (4.1) |
| `NontrivialZero ρ`: zero, `ρ ≠ 1`, `ρ ≠ −2(n+1)` | `NontrivialZero ρ := ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬∃ n : ℕ, ρ = −2*(n+1)` | §1, task statement |
| `Q(f) = Σ_ρ ĝ((ρ−1/2)/i)` | `Qtrunc f T = ∑ ρ ∈ zeroSet T, (Phi f ρ)^2`; `Qtrunc_eq_fhat_sum` | (4.1) |
| `Q(f) = Σ_ρ F((ρ−1/2)/i)^2` | `Qtrunc_eq_fhat_sum : Qtrunc f T = ∑ ρ ∈ zeroSet T, (fhat f ((ρ−1/2)/I))^2` | (4.1) |
| `Q(f) = Σ_ρ F(γ_ρ)^2 = 2 Σ_{γ>0} F(γ)^2 ≥ 0` under RH | `Phi_sq_eq_of_RH`, `re_Qtrunc_nonneg_of_RH`, `im_Qtrunc_eq_zero_of_RH`, `Qtrunc_re_mono_of_RH`, `Qtrunc_pairing_of_RH`, `re_Qtrunc_eq_of_RH` | (4.2) |
| `2Φ(1) − Σ_ρ Φ(ρ) = 2Σ Λ(n)/√n g(log n) − arch` | `ExplicitFormula` (hypothesis) | (3.2) |
| `Φ(1)+Φ(0) − Σ_ρ Φ(ρ) = Σ Λ(n)/√n (g(log n)+g(−log n)) − arch` | `ExplicitFormula31` (hypothesis); `explicitFormula31_iff` | (3.1) |
| archimedean term `(1/2π)∫ φ(t)[−log π + Re ψ(1/4+it/2)] dt` | `archIntegral g`; `archIntegral_eq_Phi`; `Complex.digamma` = Mathlib's `ψ = Γ'/Γ` | (3.2), (3.6) |
| archimedean `x`-space identity | `archX g L`; `ArchimedeanIdentity` (hypothesis) | (4.3)/(4.6) |
| prime-only formula | `geometricSide f L`; `weilQ_eq_geometric` (conditional) | (4.7) |
| Weil criterion | `weil_criterion_mp` (unconditional forward), `weil_criterion_Q_of_converse`, `weil_criterion_of_converse`, `weil_criterion_geometric` | (4.2), (4.8), R7 |

**Pole terms.** `2 Φ(1) = Φ(1)+Φ(0)` and `Phi_zero_eq_fhat` gives `Φ(0) = f̂(i/2)`, so
the term `2F(i/2)^2` of (4.7) is literally `2 Φ(1)^2 = 2 Φ(0)^2` (`Phi_one_eq_Phi_zero`,
`Phi_one_sq_re`).

**`n = 0` term in the `tsum`.** `primeSum` is a `tsum` over `n : ℕ`; the `n = 0` term
is `0` (`Λ 0 = 0` and Lean's `x / 0 = 0`), the `n = 1` term is `0` (`Λ 1 = 0`), and
`summable_primeSum` shows the sum is finite (compactly supported `g`). Hence it equals
the note's `Σ_{n≥1}`.

## 2. Named hypotheses (NOT proved in this file)

| name | statement | note | why not proved |
|---|---|---|---|
| `ExplicitFormula31` | ∀ even real `g`, `zeroSide31 g T = Φg(1)+Φg(0) − Σ_{ρ∈zeroSet T} Φg(ρ)` tends to `(primeSumGen g − archIntegral g : ℂ)` | (3.1) | no contour integration of `−ζ'/ζ` / Hadamard product in Mathlib (audit F6) |
| `ExplicitFormula` | ∀ even real `g`, `zeroSide g T = 2Φg(1) − Σ_{ρ∈zeroSet T} Φg(ρ)` tends to `(primeSum g − archIntegral g : ℂ)` | (3.2) | same; `explicitFormula31_iff` proves the two forms equivalent |
| `ArchimedeanIdentity` | ∀ even real `f`, `L > 0`, `supp f ⊆ [−L,L]`: `archIntegral (convSelf f) = archX (convSelf f) L` | (4.3)/(4.6) | Mathlib has `Complex.digamma` but not Gauss's representation (4.4)/(4.5); Fourier inversion not set up in this normalisation |
| `WeilConvergence` | ∀ even real `f`, `∃ L, Tendsto (fun T => (Qtrunc f T).re) atTop (𝓝 L)` | §1 symmetric limit of (4.1) | needs `|Φ(σ+iT)| ≤ C_N(1+|T|)^{−N}` (integration by parts) **and** zero counting `N(T)=O(T log T)` (not in Mathlib; direction d5) |
| `WeilConverse` | `WeilPositivity → RiemannHypothesis` | R7 converse | Weil 1952 (Paley–Wiener / Bochner–Schwartz); deep, cited in the note |

A sixth implicit choice: the truncation is by the **closed ball** `|ρ| ≤ T`
(`zerosInBall`), not the note's vertical strip `|γ| ≤ T`. The two agree under absolute
convergence; the strip version would need zero-free regions and zero counting and is
not formalised (audit caveat (ii), cf. direction d5).

## 3. Main results — exact statements

### Test functions and transforms
* `EvenRealTest f := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Function.Even f`.
  **Correction to the m1 snapshot:** m1 wrote `ContDiff ℝ ⊤ f`; in the current Mathlib
  `ContDiff` takes `n : ℕ∞ω = WithTop ℕ∞`, where `⊤ = ω` means **analytic** and
  `∞ = ((⊤ : ℕ∞) : ℕ∞ω)` means `C^∞` (`open scoped ContDiff`). The snapshot therefore
  restricted to analytic test functions; this file uses `∞`.
* `fhat f z = ∫ u, (f u : ℂ) * exp (I * z * u)`;
  `Phi f s = ∫ u, (f u : ℂ) * exp ((s − 1/2) * u)`.
* `Phi_eq_fhat : Phi f s = fhat f ((s − 1/2) / I)`.
* `Phi_conj : starRingEnd ℂ (Phi f s) = Phi f (starRingEnd ℂ s)` (real `f`).
* `Phi_one_sub (hf : Function.Even f) s : Phi f (1 − s) = Phi f s`.
* `Phi_one_eq_Phi_zero (hf : Function.Even f) : Phi f 1 = Phi f 0`.
* `Phi_critical_line (hf : EvenRealTest f) γ : Phi f (1/2 + I*γ) = ofReal (∫ u, f u * cos (γ*u))`.
* `Phi_critical_line_neg`, `Phi_one_im f : (Phi f 1).im = 0` (any real `f`),
  `Phi_zero_im f : (Phi f 0).im = 0`, `Phi_half_eq`.
* `hasDerivAt_Phi` and `Phi_differentiable (hf) : Differentiable ℂ (fun s => Phi f s)`
  (entireness; derivative formula `∫ u, (f u) * (u * exp ((s−1/2)u))`).
* `convSelf f u = ∫ x, f x * f (u − x)`; `convSelf_even`;
  `Phi_convSelf (hf) s : Phi (convSelf f) s = (Phi f s)^2`;
  `convSelf_contDiff`, `convSelf_hasCompactSupport`, `convSelf_evenRealTest`.
* `Phi_zero_eq_fhat : Phi f 0 = fhat f (I/2)`; `Phi_one_eq_fhat` (`Φ(1) = f̂(i/2)` for even `f`, so `2Φ(1)^2 = 2F(i/2)^2`); `fhat_neg`.

### Zeros, truncation, pairing
* `NontrivialZero ρ := ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬∃ n : ℕ, ρ = −2*(n+1)`.
* `NontrivialZero.conj : NontrivialZero ρ → NontrivialZero (starRingEnd ℂ ρ)`.
* `riemannZeta_neg_odd_ne_zero (hk : Odd k) : riemannZeta (−(k:ℂ)) ≠ 0`
  (from `riemannZeta_one_sub` at `s = k+1`: the factors `(2π)^{−s}`, `Γ(s)`,
  `cos(πs/2)`, `ζ(s)` are nonzero).
* `NontrivialZero.ne_neg_nat : ∀ n, ρ ≠ −(n:ℂ)`; `NontrivialZero.one_sub : NontrivialZero (1 − ρ)`.
* `zerosInBall T` (finite by `IsCompact.inter_riemannZetaZeros_finite`),
  `mem_zerosInBall`, `zeroSet T = (zerosInBall T).filter NontrivialZero`, `mem_zeroSet`,
  `zerosInBall_conj`.
* `Qtrunc f T = ∑ ρ ∈ zeroSet T, (Phi f ρ)^2`.
* `Phi_sq_eq_of_RH (hRH) (hf) (hρ : NontrivialZero ρ) :
    (Phi f ρ)^2 = ofReal ((∫ u, f u * cos (ρ.im * u))^2)`.
* `re_Qtrunc_nonneg_of_RH : 0 ≤ (Qtrunc f T).re`;
  `im_Qtrunc_eq_zero_of_RH : (Qtrunc f T).im = 0`;
  `Qtrunc_re_mono_of_RH : T₁ ≤ T₂ → (Qtrunc f T₁).re ≤ (Qtrunc f T₂).re`.
* `sum_conj_pairing` (combinatorial): for a conjugation-invariant `Finset S` with at
  most one real point `1/2`, `∑_{ρ∈S} g ρ = 2 ∑_{ρ∈S, 0<Im ρ} g ρ + [1/2∈S] g(1/2)`.
* `Qtrunc_pairing_of_RH (hRH) (hf) T :
    Qtrunc f T = 2 * ∑ ρ ∈ (zeroSet T).filter (fun ρ => 0 < ρ.im), (Phi f ρ)^2
                  + (if (1/2 : ℂ) ∈ zeroSet T then (Phi f (1/2))^2 else 0)`.
* `re_Qtrunc_eq_of_RH (hRH) (hf) T :
    (Qtrunc f T).re = 2 * ∑ ρ ∈ (zeroSet T).filter (0 < ρ.im), (∫ u, f u * cos (ρ.im*u))^2
                       + (if 1/2 ∈ zeroSet T then (∫ u, f u)^2 else 0)`.
  This is the exact finite-level form of (4.2): twice the sum of squares over positive
  ordinates, plus `F(0)^2` **once** if there is a zero at `γ = 0` (i.e. `ρ = 1/2`).

### Limits and Weil's criterion (zero side)
* `WeilSum f L := Tendsto (fun T => Qtrunc f T) atTop (𝓝 L)`.
* `RH_implies_WeilSum_nonneg : WeilSum f L → L.im = 0 ∧ 0 ≤ L.re`.
* `IsWeilLimit f L := Tendsto (fun T => (Qtrunc f T).re) atTop (𝓝 L)`;
  `weilSum_of_isWeilLimit` (under RH, real convergence upgrades to complex).
* `WeilPositivity := ∀ f L, EvenRealTest f → IsWeilLimit f L → 0 ≤ L`;
  `weilPositivity_of_RH : RiemannHypothesis → WeilPositivity`.
* `WeilQ f := if h : ∃ L, IsWeilLimit f L then Classical.choose h else 0`;
  `WeilQ_eq_of_tendsto`; `WeilConvergence := ∀ f, EvenRealTest f → ∃ L, IsWeilLimit f L`;
  `WeilPositivityQ := ∀ f, EvenRealTest f → 0 ≤ WeilQ f`.
* `weil_criterion_mp (hRH) : WeilPositivityQ` (proved, unconditional).
* `WeilConverse := WeilPositivity → RiemannHypothesis` (hypothesis).
* `weil_criterion_of_converse (h : WeilConverse) : RiemannHypothesis ↔ WeilPositivity`.
* `weil_criterion_Q_of_converse (h : WeilConverse) (hlim : WeilConvergence) :
    RiemannHypothesis ↔ WeilPositivityQ`.
* `weilPositivityQ_iff_weilPositivity (hconv) : WeilPositivityQ ↔ WeilPositivity`.

### Explicit formula and prime-only form
* `primeSum g = 2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * g (Real.log n)`.
* `primeSumGen g = ∑' n : ℕ, Λ n / √n * (g (log n) + g (−log n))`.
* `archIntegral g = (1/(2π)) * ∫ t, (∫ u, g u * cos (t*u)) * (−log π + Re (Complex.digamma (1/4 + I*t/2)))`.
  `archIntegral_eq_Phi` rewrites it with `(Phi g (1/2 + I*t)).re`, matching (3.2).
* `zeroSide g T = 2 * Phi g 1 − ∑ ρ ∈ zeroSet T, Phi g ρ`;
  `zeroSide31 g T = Phi g 1 + Phi g 0 − ∑ ρ ∈ zeroSet T, Phi g ρ`.
* `ExplicitFormula31`, `ExplicitFormula` (see §2) and
  `explicitFormula31_iff : ExplicitFormula31 ↔ ExplicitFormula`.
* `zeroSide_convSelf (hf) T : zeroSide (convSelf f) T = 2 * (Phi f 1)^2 − Qtrunc f T`.
* `Phi_one_sq_re f : ((Phi f 1)^2).re = (Phi f 1).re ^ 2`.
* `archX g L = −(γ + log π + log(1 − e^{−4L})) g(0) + ∫ x ∈ [0, 2L], 2(e^{−2x}g(0) − e^{−x/2}g(x))/(1 − e^{−2x}) dx`.
* `geometricSide f L = 2 * (Phi f 1).re^2 + archX (convSelf f) L − primeSum (convSelf f)`
  — the right-hand side of (4.7) with `g = f * f`.
* `ArchimedeanIdentity` (see §2).
* **`weilQ_eq_geometric`** `(hEF : ExplicitFormula) (hconv : WeilConvergence) (hArch : ArchimedeanIdentity) (hf : EvenRealTest f) (hL : 0 < L) (hsupp : ∀ u, L < |u| → f u = 0) : WeilQ f = geometricSide f L`.
  (Prime-only formula (4.7) derived from (3.2) + (4.3) + convergence.)
* `GeometricPositivity := ∀ f L, EvenRealTest f → 0 < L → (∀ u, L < |u| → f u = 0) → 0 ≤ geometricSide f L`.
* **`weil_criterion_geometric`** `(hEF) (hconv) (hArch) (hconverse : WeilConverse) : RiemannHypothesis ↔ GeometricPositivity`.
* `geometricSide_nonneg_of_RH` (RH ⇒ (4.7) RHS ≥ 0 under the hypotheses).
* `weilPositivityQ_iff_geometric (hEF) (hconv) (hArch) : WeilPositivityQ ↔ GeometricPositivity`.

## 4. What is proved unconditionally vs conditionally

**Unconditional (no named hypothesis, only Mathlib axioms `[propext, choice, Quot.sound]`):**
all definitions; all identities of §3.1 (normalisation, conjugation, `Φ(1−s)=Φ(s)`,
`Φ(1)=Φ(0)`, `Phi_critical_line`, entireness, `Phi_convSelf`, `convSelf_*`,
`Phi_zero_eq_fhat`, `fhat_neg`, `Qtrunc_eq_fhat_sum`, `archIntegral_eq_Phi`,
`summable_primeSum`); all zero symmetry lemmas (`NontrivialZero.conj`,
`riemannZeta_neg_odd_ne_zero`, `NontrivialZero.ne_neg_nat`, `NontrivialZero.one_sub`);
finiteness of `zerosInBall`/`zeroSet`; the pairing and positivity results under RH
(`Phi_sq_eq_of_RH`, `re_Qtrunc_nonneg_of_RH`, `im_Qtrunc_eq_zero_of_RH`,
`Qtrunc_re_mono_of_RH`, `Qtrunc_pairing_of_RH`, `re_Qtrunc_eq_of_RH`);
`RH_implies_WeilSum_nonneg`, `weilSum_of_isWeilLimit`, `weilPositivity_of_RH`,
`weil_criterion_mp`; `weilPositivityQ_iff_weilPositivity`.

Wait — `weilPositivityQ_iff_weilPositivity` takes `hconv : WeilConvergence`
(so it is conditional on `WeilConvergence`); all other statements in the list above are
unconditional.

**Conditional on named hypotheses:**
* `explicitFormula31_iff` is unconditional (equivalence of the two hypothesis forms).
* `weilQ_eq_geometric` : on `ExplicitFormula`, `WeilConvergence`, `ArchimedeanIdentity`.
* `weilPositivityQ_iff_geometric` : on `ExplicitFormula`, `WeilConvergence`, `ArchimedeanIdentity`.
* `weil_criterion_geometric` : on `ExplicitFormula`, `WeilConvergence`, `ArchimedeanIdentity`, `WeilConverse`.
* `geometricSide_nonneg_of_RH` : on `ExplicitFormula`, `WeilConvergence`, `ArchimedeanIdentity` + `RiemannHypothesis`.
* `weil_criterion_Q_of_converse` : on `WeilConverse`, `WeilConvergence`.

## 5. Limitations and honest caveats

1. **Multiplicity.** `Qtrunc` sums over the `Finset` `zeroSet T` of **distinct** zeros.
   The note's `Σ_ρ` counts zeros with multiplicity; under RH simplicity is not known.
   This is audit caveat (i). Multiplicity is the subject of direction d1 (m1); it is
   not addressed in this file. All RH-conditional positivity results are valid for the
   distinct-zero sum, and `Qtrunc_pairing_of_RH` is its exact pairing form.
2. **Truncation.** `Qtrunc` truncates by the closed ball `|ρ| ≤ T`; the note §1 writes
   the vertical strip `|γ| ≤ T`. The two cutoffs agree under absolute convergence,
   which is not proved here (needs `N(T)=O(T log T)` and exponential-type decay of
   `Φ`; direction d5). The named hypothesis `ExplicitFormula` is stated for the ball
   cutoff, so the derivation is internally consistent; a strip version would require
   redoing the limit comparison.
3. **Test functions are real-valued and even.** The complex-`f` version
   (`g = f ⋆ f̃`, `Q(f) = Σ_ρ |f̂(γ_ρ)|^2`) and Schwartz-class test functions are not
   formalised; the note's (4.8) is stated for even real `C_c^∞`, which is what is here.
4. **`σ = 1`, trivial zeros.** `NontrivialZero` excludes `ρ = 1` and the trivial zeros
   `−2(n+1)` exactly as required. `riemannZeta_neg_odd_ne_zero`/`ne_neg_nat` ensure the
   functional equation `riemannZeta_one_sub` can be applied at a nontrivial zero.
5. **The archimedean identity (4.3)** is a hypothesis in this file. Direction d6 (m2)
   is attempting a direct proof; `Complex.digamma` exists in Mathlib but Gauss's
   representation (4.4) is listed as a TODO in Mathlib's `Digamma.lean`.
6. **The explicit formula (3.1)/(3.2)** is a hypothesis; Mathlib has no Hadamard
   product / contour integration for `ζ` (audit F6). The derivation (4.7) from (3.2)
   uses only the convolution identity `Phi_convSelf` and the archimedean identity.
7. **Finite-level vs limit statement of (4.2).** `re_Qtrunc_eq_of_RH` is the exact
   truncated identity. Its limit form (`Q(f) = 2Σ_{γ>0} F(γ)^2` with an infinite sum)
   requires `WeilConvergence` and is not separately stated; `weilPositivity_of_RH`
   gives the limit-form positivity `WeilPositivity`.
8. **Warnings.** The file compiles with 0 warnings. (The earlier iteration had 9
   linter warnings, all fixed.)

## 6. Axiom audit

Command: `cd .ultramath/smxv44sf4/m6 && lean weil_explicit_formula.lean`.

All 52 `#print axioms` lines (names in §3) output exactly:

```
[propext, choice, Quot.sound]
```

(`choice` is `Classical.choice` because the file has `open Classical`; verified to be
`[propext, Classical.choice, Quot.sound]` as in the m1 snapshot). No other axioms,
no `sorryAx`, no `Lean.ofReduceBool`/`native_decide`.

## 7. Rebuild command

```bash
cd /workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxv44sf4/m6
lean weil_explicit_formula.lean
```

(Lean 4.33.1, prebuilt Mathlib on `LEAN_PATH`; `import Mathlib` only. Expected exit 0
in ~4 s warm.)

## 8. Files in this directory

* `weil_explicit_formula.lean` — the formalisation (main deliverable, 1238 lines).
* `REPORT.md` — this report.
* `lean_output.txt` — the exact stdout of `timeout 600 lean weil_explicit_formula.lean`
  (52 `#print axioms` lines, all `[propext, choice, Quot.sound]`, no errors/warnings).

## 9. Audit-checklist mapping (kk-lean-audit.md §3.2)

| checklist item | status in this file |
|---|---|
| Fourier normalisation `f̂(t)=∫f(u)e^{itu}du`, no `2π` | `fhat` is defined directly by this formula; `Real.fourierIntegral` is not used. `Phi_eq_fhat` connects to `Φ`. |
| `Φ(s)=f̂((s−1/2)/i)=∫f(u)e^{(s−1/2)u}du`, `Φ(1/2+it)=φ(t)` | `Phi`, `Phi_eq_fhat`, `Phi_critical_line` (gives `∫ f cos(γu)`, real). |
| pole terms `Φ(1)+Φ(0)=2Φ(1)` | `Phi_one_eq_Phi_zero`; `Phi_zero_eq_fhat` (`Φ(0)=f̂(i/2)`), `Phi_one_eq_fhat` (`Φ(1)=f̂(i/2)` for even `f`); `geometricSide` uses `2*(Phi f 1).re^2 = 2F(i/2)^2`. |
| trivial zeros excluded | `NontrivialZero` has `¬∃ n : ℕ, ρ = −2*(n+1)`; `riemannZeta_neg_odd_ne_zero`, `NontrivialZero.ne_neg_nat` show the only non-positive-integer zeros are the trivial ones. |
| `s = 1` excluded | `NontrivialZero` has `ρ ≠ 1`. |
| `s = 0` is not a pole; `Φ(0)` included by symmetry | `Phi_zero_eq_fhat`, `Phi_one_eq_Phi_zero`. |
| multiplicity | **Not addressed here** (distinct zeros; `zeroSet` is a `Finset`); audit caveat (i), direction d1 (m1). Report §5.1. |
| absolute convergence vs symmetric limit | Symmetric ball truncation `Qtrunc f T` is defined; convergence is the named hypothesis `WeilConvergence`; absolute convergence / zero counting not proved (direction d5). |
| `Q(f)` definition (4.1) | `Qtrunc`, `Qtrunc_eq_fhat_sum`, `zeroSide_convSelf`, `Phi_convSelf`. |
| `RH ⇒ Q(f) ≥ 0` (4.2) | `Phi_sq_eq_of_RH`, `re_Qtrunc_nonneg_of_RH`, `im_Qtrunc_eq_zero_of_RH`, `Qtrunc_re_mono_of_RH`, `Qtrunc_pairing_of_RH`, `re_Qtrunc_eq_of_RH`, `RH_implies_WeilSum_nonneg`, `weilPositivity_of_RH`, `weil_criterion_mp`. |
| Weil criterion (4.8) | `WeilConverse` is a named hypothesis; `weil_criterion_of_converse`, `weil_criterion_Q_of_converse`, `weil_criterion_geometric`, `weilPositivityQ_iff_geometric`. |
| archimedean term (3.2), (4.3) | `archIntegral`, `archIntegral_eq_Phi`, `archX`; identity (4.3) is the named hypothesis `ArchimedeanIdentity` (direction d6 attacks it). |
| prime-only formula (4.7) | `geometricSide`; `weilQ_eq_geometric` (conditional); `geometricSide_nonneg_of_RH`. |
| even real vs complex `f` | Only real-valued even `f` (`EvenRealTest`); complex `f`/Schwartz not formalised (report §5.3). |
| half-line form (3.7) | **Not formalised** (not needed for (4.8)); would be a further named hypothesis. |
| normalisation factor `1/(2π)` in the archimedean integral | `archIntegral` has `(1/(2*Real.pi)) * ∫ ...`; `Real.log Real.pi`, `Complex.digamma` (`ψ = Γ'/Γ`). |
