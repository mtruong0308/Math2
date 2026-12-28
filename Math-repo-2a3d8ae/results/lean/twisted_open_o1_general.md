# T2 — Theorem 8.7 (`thm:o1`) for a general quadratic algebraic integer

## Deliverable

* `Theorem87.lean` — self-contained Lean 4 / Mathlib file (`import Mathlib`, 4316 lines).
* Compilation: `lean Theorem87.lean` exits `0` (~14 s in this environment).
* No `sorry`, `admit`, `native_decide`, or new `axiom`.
* `#print axioms` on `T2G.QSetup.thm_o1_all`, `thm_o1_general`, `thm_o1_periodic`,
  `PhiOne_eq_sum`, `series_eq_all`, `ladder_decomp_pos`, `Bper_mean`,
  `Bper_add_Delta`, `aEta_eq_paper` prints
  `[propext, choice, Quot.sound]` (`choice = Classical.choice`).

The file imports nothing from `results/lean/`; the only copied material is the four
official definitions `TwistedOpen.Q`, `Chamber`, `vartheta`, `Phi` from
`results/lean/twisted_open_defs.lean` (verbatim, at the end of `Theorem87.lean`), and
`PhiOne_eq_official` proves that our `PhiOne` is definitionally the same sum as
`TwistedOpen.Phi S.r T (fun _ => 1)`.

## Formalised setting

`QSetup` contains integers `tr, nm, d, c` with

* `0 < tr^2 - 4*nm` (positive discriminant),
* `c > 0`, `d^2 + d*c*tr + c^2*nm = 1` (unit of norm 1),
* `1 < r` and `1 < d + c*r`,

where `r, r' = ((tr) ± √(tr^2-4nm))/2` are the two roots.  Then `r+r'=tr`, `rr'=nm`
and `ε := d + c*r`, `ε' := d + c*r' = ε⁻¹`, `Δ := log ε > 0`.  The matrix is
`M(p,q) = ((d+c·tr)p − c·nm·q, c·p + d·q)` (`Mact`) and
`M⁻¹(p,q) = (d·p + c·nm·q, −c·p + (d+c·tr)q)` (`Minv`), both in `SL_2(ℤ)`.

This covers the paper's data (a quadratic algebraic integer with integer trace and
norm and a totally positive unit `d+cr>1`); the "fundamental" assumption is not needed
by the argument, so the formalisation is slightly more general.  Irrationality of `r`
is not needed.

Reduced directions are defined by the canonical fundamental domain
`Reduced d := primitive d ∧ chamber d ∧ 0 < d.2 ∧ v(d) ≤ ε^2 u(d)`, where
`u(p,q)=p−rq`, `v(p,q)=p−r'q`.  This is exactly "`M⁻¹d` leaves the positive
half-chamber".  `ladder_decomp_pos` proves that every primitive chamber point with
`n₀ > 0` is uniquely `m M^k d` with `m ≥ 1`, `k ≥ 0`, `d` reduced; the negative half
is `ladder_decomp_neg`.

For a reduced `d` we define (as in the paper)

* `mO d = u d * v d`, `wO d = ((r−r')/(2 r mO d))³`,
  `alpha d = ½ log(2 r v d / ((r−r') u d))`,
  `lam d = tr * (u d)² / (2 r mO d)`,
* `epow k = (ε^(2k))⁻¹`, `eta d k = k Δ + alpha d + ½ log(1 − lam d · epow k)`,
  `Wk d k = wO d / (1 − lam d · epow k)^3`,
* `W = Σ_O wO d`, `A1 = Σ_O wO d · alpha d`,
  `E = Σ_O Σ_{k≥0} (Wk d k − wO d)`,
  `aSη (aEta) = 2 ζ(6) W / Δ`, where `Z6` is the Dirichlet series
  `Σ_{n≥1} n⁻⁶` (we use `Z6 := ∑' m:ℕ, ((m+1 : ℕ) : ℝ)^(-6:ℤ)`; this is the
  paper's `ζ(6)`, not Mathlib's `riemannZeta 6` — no functional-equation evaluation
  is involved).

The file proves the algebraic identities
`u(M^k d) = ε^{-k} u(d)`, `v(M^k d) = ε^k v(d)`,
`Q_r(M^k d) = (2 r m_O/(r−r'))(1 − λ_O ε^{-2k})`,
`rap(M^k d) = η_{O,k}` (`rap = artanh(r n₀/n₁)`), and hence
`Wk d k = Q_r(M^k d)^{-3}` (`rap_Mpow_eq_eta`, `Wk_eq_inv_cube`,
`Qr_Mpow_formula`).

## Headline formalised statements (verbatim)

### Exact orbit decomposition of the staircase

```lean
theorem PhiOne_eq_sum (T : ℝ) (hT : 0 < T) :
    S.PhiOne T = Z6 + 2 * Z6 * S.Ssum T
```

where

```lean
noncomputable def PhiOne (T : ℝ) : ℝ :=
  ∑' n : Pt, if S.chamber n ∧ |S.rap n| < T then (S.Qr n)⁻¹ ^ 3 else 0

noncomputable def Wterm (T : ℝ) (d : RedIdx S) (k : ℕ) : ℝ :=
  if S.eta d.1 k < T then S.Wk d.1 k else 0

noncomputable def Ssum (T : ℝ) : ℝ :=
  ∑' d : RedIdx S, ∑' k : ℕ, S.Wterm T d k
```

This is the paper's exact ray decomposition
`Φ_C(T;1) = ζ(6) + 2ζ(6) Σ_O Σ_{k≥0} W_{O,k} 1{η_{O,k}<T}`.

### Main theorem, valid for all sufficiently large `T` (no exceptional set)

```lean
noncomputable def Icorr (d : RedIdx S) (T : ℝ) : ℝ :=
  if S.lam d.1 ≤ 0 then
    (if S.eta d.1 (S.mIndex d T) < T then 0 else 1)
  else
    (if S.eta d.1 (S.mIndex d T + 1) < T then -1 else 0)

theorem thm_o1_all :
    ∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 →
      |TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) -
        (S.aEta * T + Z6 + 2 * Z6 *
          (S.W - S.A1 / S.Delta + S.E
            - (∑' d : S.RedIdx, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta))
            - (∑' d : S.RedIdx, S.wO d.1 * S.Icorr d T)))| ≤ C * Real.exp (-2 * T)
```

with the explicit constant produced by the proof
`C = 2 * Z6 * (S.Ctail + S.Cextra) * S.W` and
`T0 = max 1 S.Tlarge`, where `Ctail`, `Cextra`, `Tlarge` are explicit in the setup
(`Ctail = Cdiff * exp(2(α_min+Δ)) / (1 − (ε²)⁻¹)`,
`Cextra = Cdiff * ε² * exp(2(α_min+Δ))`,
`Cdiff = (3+3Λ+Λ²)Λ/cLam³`, `Λ = |tr|/(2r)`, `cLam = min(1, 1 − tr/(2r))`).

### Amplitude identity and periodic part

```lean
theorem aEta_eq_paper :
    S.aEta = 2 * Z6 / S.Delta * S.W ∧
    S.W = ((S.r - S.r') / (2 * S.r)) ^ 3 *
      (∑' d : RedIdx S, ((S.mO d.1)⁻¹) ^ 3)

theorem Bper_add_Delta (T : ℝ) : S.Bper (T + S.Delta) = S.Bper T

theorem Bper_mean :
    (1 / S.Delta) * ∫ x in (0:ℝ)..S.Delta, S.Bper x
      = Z6 + 2 * Z6 * (S.W / 2 - S.A1 / S.Delta + S.E)
```

with

```lean
noncomputable def Bper (T : ℝ) : ℝ :=
  Z6 + 2 * Z6 * (S.W - S.A1 / S.Delta + S.E
    - (∑' d : RedIdx S, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta)))
```

and the "off boundary set" versions

```lean
theorem thm_o1_general :
    ∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 → T ∉ S.boundarySet →
      |TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) -
        (S.aEta * T + Z6 + 2 * Z6 *
          (S.W - S.A1 / S.Delta + S.E
            - (∑' d : S.RedIdx, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta))
            - (∑' d : S.RedIdx, S.wO d.1 * S.I d T)))| ≤ C * Real.exp (-2 * T)

theorem thm_o1_periodic (htr : 0 ≤ (S.tr : ℝ)) :
    (∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 → T ∉ S.boundarySet →
      |TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) - (S.aEta * T + S.Bper T)|
        ≤ C * Real.exp (-2 * T)) ∧
    (∀ T : ℝ, S.Bper (T + S.Delta) = S.Bper T) ∧
    ((1 / S.Delta) * ∫ x in (0 : ℝ)..S.Delta, S.Bper x
      = Z6 + 2 * Z6 * (S.W / 2 - S.A1 / S.Delta + S.E))
```

## Line-by-line comparison with `results/tex/twisted-open.tex` (Theorem 8.7)

Paper statement (lines 851–897 of `twisted-open.tex`):

* **`Φ_C(T;1)`** — formalised as `TwistedOpen.Phi S.r T (fun _ => 1)`,
  proved equal (`PhiOne_eq_official`) to `S.PhiOne T`.  Same sum over
  `chamber ∧ |ϑ|<T` of `Q_r(n)^{-3}`. ✔
* **`a_η(r) T`** — `S.aEta * T`, with `aEta` defined as `2 ζ(6) W / Δ` and
  `aEta_eq_paper` proving the paper's two displayed forms including the factor
  `((r−r')/(2r))³ Σ m_O^{-3}`. ✔
* **`ζ(6)`** — `Z6 = Σ_{n≥1} n^{-6}` (the paper's Dirichlet series). ✔
* **`2ζ(6)[W − A_1/Δ + E − Σ_O w_O{(T−α_O)/Δ} − Σ_O w_O I_O(T)]`** —
  exactly the expression in `thm_o1_all`/`thm_o1_general` with `W`, `A1`, `E`
  defined by the absolutely convergent series of the paper; absolute convergence is
  proved (`summable_w`, `summable_w_alpha`, `summable_abs_diff`, `summable_E_slices`,
  `summable_tail`, `summable_extraTerm`). ✔ (with the caveat on `I_O` below).
* **`+ O(e^{-2T})`** — proved as an explicit uniform inequality
  `≤ C * Real.exp (-2 * T)` for all `T ≥ T0` (`thm_o1_all`). ✔
* **`I_O(T) ∈ {0,1}` supported on boundary windows `{ (T−α_O)/Δ } ≤ C_r ε_r^{-2⌊…⌋}`
  when `λ_O < 0`** — `I_eq_one_imp` proves that, for `T > α_min + Δ`, if the unstretched
  indicator `I d T = 1` then
  `Int.fract ((T−α_d)/Δ) ≤ (Λ/(2Δ)) · epow (mIndex d T)` with `Λ = |tr|/(2r)`.
  For `λ_O ≤ 0`, `Icorr d T = I d T`.  For `λ_O ≥ 0`, `I_eq_zero_offBoundary`
  proves `I d T = 0` off `boundarySet`. ✔ for the `λ_O<0` clause; the `λ_O≥0`
  clause is provided by `I_eq_zero_offBoundary` with our explicit `boundarySet`.
* **`a_η(r) = (2ζ(6)/Δ) W = (2ζ(6)/Δ)((r−r')/(2r))³ Σ_O m_O^{-3}`** — proved
  verbatim by `aEta_eq_paper`. ✔
* **If `r+r' ≥ 0`: `Φ_C(T;1) = a_η(r)T + B_r^per(T) + O(e^{-2T})`,
  `B_r^per(T) = ζ(6) + 2ζ(6)[W − A_1/Δ + E − Σ_O w_O{(T−α_O)/Δ}]`,
  `Δ`-periodic of mean `ζ(6)+2ζ(6)[W/2 − A_1/Δ + E]`** — proved in
  `thm_o1_periodic`, `Bper_add_Delta`, `Bper_mean` (the hypothesis `0 ≤ tr` is
  accepted; the off-boundary estimate itself does not need it). ✔ with the boundary-set
  caveat below.

## Shortfall / correction: the boundary-window indicator

The paper writes "For `T` off the countable jump and boundary set" and states
`I_O(T) ∈ {0,1}`.  In the general (`r+r' ≠ 0`) case there are **two** kinds of
boundary windows for the floor grid `x = (T−α_O)/Δ`, `m = ⌊x⌋`:

1. `λ_O < 0`: `η_{O,k} = α_O+kΔ + β_k` with `β_k > 0`, so the index `k=m` can be
   **missed** when `{x}` is within `O(ε^{-2m})` of `0`.  Here the correction to the
   floor sum is `−w_O` (this is the paper's `I_O = 1`; `Icorr = 1`).
2. `λ_O > 0`: `β_k < 0`, so the index `k=m+1` can be **extra counted** when
   `{x}` is within `O(ε^{-2m})` of `1`.  The correction is `+w_O`; a `{0,1}`-valued
   indicator cannot represent it, so our `Icorr` takes the value `−1` there
   (and the formula subtracts `w_O·Icorr`, giving `+w_O`).

With `Icorr ∈ {−1,0,1}` the identity `thm_o1_all` holds for **all** sufficiently
large real `T`, with no exceptional set, uniformly in `O`.  For `tr = r+r' = 0`
one has `λ_O = 0`, so `Icorr` reduces to the paper's missed-index indicator at grid
points; the `{−1}` case disappears.  For `tr > 0`, `Icorr ≤ 0` (extra-index
windows only), whereas the paper's periodic formula `a_η T + B_r^per(T) + O(e^{-2T})`
does not contain the corresponding unavoidable `+w_O` jumps on those windows.

We also formalise the literal "off boundary set" version `thm_o1_general` /
`thm_o1_periodic`, where

```lean
noncomputable def boundarySet : Set ℝ :=
  {T | ∃ d : RedIdx S, ∃ k : ℕ,
    (S.eta d.1 k ≤ T ∧ T ≤ S.grid d k) ∨
    (S.grid d k ≤ T ∧ T ≤ S.eta d.1 k)}
```

and off `boundarySet` one has `I d T = 0` (`I_eq_zero_offBoundary`), so the formula
with the paper's unsigned `I` holds.  However `boundarySet` is the union of the
closed intervals between the `η_{O,k}` and the grid `α_O+kΔ`; we did **not** prove
that this set is countable (nor that its complement is nonempty: the values
`α_O mod Δ` are dense in the circle, so the literal union of windows may cover all
of `ℝ`).  The substantive, non-vacuous statement proved here is therefore
`thm_o1_all`, with the signed `Icorr`; `thm_o1_general` is its literal
"off boundary" corollary.  Controlling the aggregate weight of the boundary windows
(weighted equidistribution of the `α_O`) to remove `Icorr` or to prove the paper's
`{0,1}` statement off a countable set is the one remaining ingredient not formalised.

## What is reused from the committed files

Nothing is imported.  The committed `twisted_open_o1_sqrtD.lean` treats only
`r = √D` (`tr = 0, λ_O = 0, E = 0`); the file here proves the general trace/norm
case from scratch (the `√D` case is obtained by specialising `tr=0`).  The four
definitions `Q`, `Chamber`, `vartheta`, `Phi` are copied verbatim from
`twisted_open_defs.lean` solely to state `PhiOne_eq_official`.
