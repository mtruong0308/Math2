# T7 — Corollary 8.2 (`cor:bv`), Lean 4 / Mathlib formalisation

## Deliverable

* `T7_cor_bv.lean` — self-contained file starting with `import Mathlib` (6233 lines).
* `REPORT.md` — this report.

The file copies `results/lean/twisted_open_defs.lean` (inside the copied prefix of
`results/lean/twisted_open_shell.lean`) and then adds the T7 development in
`namespace TwistedOpen.T7`.  In particular it copies the whole accepted
`twisted_open_shell.lean` development (the `√D` ladder setup, ladder decomposition,
reduced-direction summability and the `T2` bridges such as
`TwistedOpen.T2.reduced_iff_isReduced` and `TwistedOpen.T2.wO_eq_w`), because local
imports are not on `LEAN_PATH`.  No theorem from another accepted file is assumed
without proof: everything needed is present in the one file.

## Verification

```text
$ lean T7_cor_bv.lean
exit 0   (about 36–40 s on the VM)
```

No `sorry`, `admit`, `native_decide` or new `axiom` occurs in the file (`grep` empty).
`#print axioms` on all headline theorems reports exactly
`[propext, Classical.choice, Quot.sound]`:

```text
'TwistedOpen.T7.graph_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.graph_expansion_isReduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.graph_expansion_summable_isReduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.cor_bv_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.cor_bv_explicit_isReduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.cor_bv_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.cor_bv_exact_isReduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.cor_bv_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.cor_bv_power_isReduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.hasAmplitude_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen.T7.aEta_eq_tsum_wO' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Paper statement quoted verbatim

From `results/tex/twisted-open.tex`, §8, Corollary `cor:bv`:

```latex
\begin{corollary}\label{cor:bv}
If $f_e$ has bounded variation, the constant in $\Phi_{\CC}(T;f\circ\vartheta)=a_\eta\int_0^Tf_e+O(1)$
is explicit; for $f_e=F(\cdot+\Delta)-F(\cdot)$ the identity
$\Phi=f(0)\zeta(6)+2\zeta(6)\sum_dw_d[F(\vartheta_d+K_d\Delta)-F(\vartheta_d)]$ is exact. In particular
$\Phi_{\CC}(T;\vartheta^{2p})=a_\eta T^{2p+1}/(2p+1)+O(T^{2p})$.
\end{corollary}
```

Its prerequisite Theorem 8.1 (`thm:graph`) is also proved in the file:

```latex
Let $\varepsilon=f\circ\vartheta$ with $|f(v)|\le C(1+|v|)^p$, $f_e=\frac12(f(v)+f(-v))$.
Then
\[
  \Phi_{\CC}(T;f\circ\vartheta)=f(0)\zeta(6)+2\zeta(6)\sum_{d\in\PP}w_d
  \sum_{k<K_d(T)}f_e(\vartheta_d+k\Delta),
\]
absolutely convergent.
```

## Formalised statements (verbatim from `T7_cor_bv.lean`)

The setup is `S : TwistedOpen3.Setup` (so `D ≥ 2` is a non-square integer,
`u,v > 0`, `u² − Dv² = 1`, `S.r = √D`, `S.Delta = log(u+v√D)`).  Write

```lean
def PolyGrowth (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ v : ℝ, |f v| ≤ C * (1 + |v|) ^ p

noncomputable def fe (f : ℝ → ℝ) (v : ℝ) : ℝ := (f v + f (-v)) / 2

noncomputable def Kd (S : TwistedOpen3.Setup) (T v : ℝ) : ℕ :=
  if 0 < (T - v) / S.Delta then Nat.ceil ((T - v) / S.Delta) else 0

noncomputable def aEta (S : TwistedOpen3.Setup) : ℝ :=
  2 * TwistedOpen3.Setup.Z6 * S.W / S.Delta

noncomputable def bvVar (g : ℝ → ℝ) : ℝ :=
  (eVariationOn g (Set.Ici 0)).toReal
```

with `DIdxIR S = {d : Pt // IsReduced S.r S.Delta d}` and `wO S.r d = (Q S.r d)⁻¹ ^ 3`.
The lemmas `lt_Kd_iff`, `aEta_eq_tsum_wO`, `hasAmplitude_one` identify `Kd` with
`max(0, ⌈(T−ϑ_d)/Δ⌉)`, `aEta` with `(2ζ(6)/Δ) Σ_d w_d`, and `aEta S` with
`a_η(1)` (the amplitude of the untwisted staircase).

### Theorem 8.1 (proved as prerequisite)

```lean
theorem graph_expansion_isReduced (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n)) =
      f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdxIR S, wO S.r d.1 *
            ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
              fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta)
```

Its absolute convergence is the separate lemma

```lean
lemma graph_expansion_summable_isReduced (S : TwistedOpen3.Setup) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : PolyGrowth f) :
    Summable (fun d : DIdxIR S => |wO S.r d.1 *
      ∑ k ∈ Finset.range (Kd S T (TwistedOpen.vartheta S.r d.1)),
        fe f (TwistedOpen.vartheta S.r d.1 + (k : ℝ) * S.Delta)|)
```

### Corollary 8.2, clause 1 — bounded variation, explicit constant

```lean
theorem cor_bv_explicit_isReduced (S : TwistedOpen3.Setup) {f : ℝ → ℝ} (hf : PolyGrowth f)
    (hBV : BoundedVariationOn (fe f) (Set.Ici 0)) {T : ℝ} (hT : 0 < T) :
    |TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
        - aEta S * (∫ t in (0 : ℝ)..T, fe f t)
        - (f 0 * TwistedOpen3.Setup.Z6
            - (2 * TwistedOpen3.Setup.Z6 / S.Delta) *
              (∑' d : DIdxIR S, wO S.r d.1 *
                (∫ t in (0 : ℝ)..(TwistedOpen.vartheta S.r d.1), fe f t)))|
      ≤ 2 * TwistedOpen3.Setup.Z6 * S.W * (|fe f 0| + 2 * bvVar (fe f))
```

Thus the constant is explicitly
`f(0) ζ(6) − (2 ζ(6)/Δ) Σ_d w_d ∫_0^{ϑ_d} f_e`, and the error is explicitly bounded
by `2 ζ(6) W (|f_e(0)| + 2 Var(f_e))` (so in particular
`Φ_C(T; f∘ϑ) = a_η ∫_0^T f_e + C_explicit + O(1)`).

### Corollary 8.2, clause 2 — exact telescoping identity

```lean
theorem cor_bv_exact_isReduced (S : TwistedOpen3.Setup) {f F : ℝ → ℝ} (hf : PolyGrowth f)
    {T : ℝ} (hT : 0 < T)
    (hF : ∀ v : ℝ, 0 ≤ v → fe f v = F (v + S.Delta) - F v) :
    TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))
      = f 0 * TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' d : DIdxIR S, wO S.r d.1 *
            (F (TwistedOpen.vartheta S.r d.1
                + (Kd S T (TwistedOpen.vartheta S.r d.1) : ℝ) * S.Delta)
              - F (TwistedOpen.vartheta S.r d.1))
```

No regularity or growth condition on `F` is needed: the series is summable because,
term by term, it equals the finite sum of `fe f` in the graph expansion.

### Corollary 8.2, clause 3 — moment law

```lean
theorem cor_bv_power_isReduced (S : TwistedOpen3.Setup) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |TwistedOpen.Phi S.r T (fun n => (TwistedOpen.vartheta S.r n) ^ (2 * p))
        - aEta S * T ^ (2 * p + 1) / ((2 * p : ℕ) + 1 : ℝ)|
      ≤ C * (1 + T) ^ (2 * p)
```

(For large `T` this is exactly `O(T^{2p})`; the estimate is uniform for all `T > 0`.)

## Line-by-line comparison with `twisted-open.tex`

* **`Φ_C(T; f∘ϑ)`**: literally `TwistedOpen.Phi S.r T (fun n => f (TwistedOpen.vartheta S.r n))`, using the shared `Q`, `Chamber`, `vartheta` from `twisted_open_defs.lean`.  Match.
* **`f_e = ½(f(v)+f(-v))`**: `fe f`.  Match.
* **`PP`, `w_d`, `ϑ_d`, `Δ`**: `DIdxIR S = {d // IsReduced S.r S.Delta d}`, `wO S.r d`, `TwistedOpen.vartheta S.r d`, `S.Delta = log(u+v√D)`.  Match.
* **`K_d(T) = max(0, ⌈(T−ϑ_d)/Δ⌉)`**: `Kd S T (vartheta S.r d)`; `lt_Kd_iff` proves
  `k < Kd S T v ↔ v + k Δ < T`.  Match.
* **`a_η`**: `aEta S = 2 ζ(6) W / Δ`; `hasAmplitude_one` proves this is `a_η(1)`, and
  `aEta_eq_tsum_wO` writes it as `2 ζ(6)/Δ · Σ_d w_d`.  Match.
* **"If f_e has bounded variation, the constant ... is explicit"**: `cor_bv_explicit_isReduced` gives the explicit constant and the explicit uniform error bound.  Match (and stronger than the qualitative `O(1)`).
* **"for f_e = F(·+Δ)−F(·) the identity ... is exact"**: `cor_bv_exact_isReduced`.  Match, *provided* the equality `fe f v = F(v+Δ)−F(v)` is supplied for `v ≥ 0` (which is all that the displayed sum evaluates; if the paper assumes it for all `v`, that implies our hypothesis).
* **"In particular Φ_C(T; ϑ^{2p}) = a_η T^{2p+1}/(2p+1) + O(T^{2p})"**: `cor_bv_power_isReduced`, with `p : ℕ` and explicit `C (1+T)^{2p}`.  Match for integer `p`.

## Reuse from committed files

* The entire prefix `results/lean/twisted_open_shell.lean` is copied verbatim (this supplies
  the shared definitions and `TwistedOpen3.Setup`: `Mact`, `Minv`, `Mpow`, `rap`,
  `Reduced`, `w`, `W`, ladder decomposition `ladder_decomp_pos/neg`, `rap_Mpow`,
  `Qr_Mpow`, `w_scale`, `summable_w`, and the `TwistedOpen.T2` bridges
  `reduced_iff_isReduced`, `wO_eq_w`, `w_eq_inv_cube`, `Phi_eq`).
* No theorem is taken from `twisted_open_block_law.lean`, `twisted_open_thm_B.lean`,
  `twisted_open_defect.lean`, `twisted_open_thm_S.lean`, `twisted_open_radial.lean`,
  `twisted_open_lem_H.lean`, `twisted_open_scale.lean`, `twisted_open_logper.lean`,
  `twisted_open_phi1.lean`, `twisted_open_phi3_phi4.lean` or `twisted_open_rung.lean`.

## Explicit shortfalls / caveats

1. **Natural polynomial exponent.** `PolyGrowth` is formulated with `p : ℕ`, whereas the
   paper writes `|f(v)| ≤ C(1+|v|)^p` with real `p`.  For a real `p`, replacing it by
   `⌈p⌉` gives a natural exponent at the cost of changing `C`; that elementary reduction is
   not formalised in Lean, so the Lean statement literally covers natural exponents only.
   This applies to the prerequisite Theorem 8.1 and to the BV/exact clauses, which both
   assume `PolyGrowth f`.
2. **BV on the half-line.** `cor_bv_explicit_isReduced` assumes
   `BoundedVariationOn (fe f) (Set.Ici 0)`.  Since `fe f` is even, this is equivalent to
   bounded variation on all of `ℝ`; the equivalence to `BoundedVariationOn _ Set.univ`
   is routine and was not separately added as a named lemma.
3. **Moment law exponent.** `cor_bv_power_isReduced` is stated for `p : ℕ`, with the
   explicit bound `C (1+T)^{2p}` rather than the asymptotic `O(T^{2p})`.  For natural
   `p` these are equivalent as `T → ∞`; real `p` is not formalised.
4. **Exact identity.** `cor_bv_exact_isReduced` assumes `fe f v = F(v+Δ)−F(v)` only for
   `v ≥ 0`; this is slightly weaker than an identity on all of `ℝ`, and covers the
   displayed formula (whose arguments are `ϑ_d + kΔ ≥ 0`).
5. **No unproved mathematical statement remains in the three clauses** (given the above
   hypotheses): the proofs of `graph_expansion`, the telescoping identity, the BV
   Riemann-sum estimate via `eVariationOn`, and the power-sum estimate are complete in
   Lean and use only the standard three axioms.
