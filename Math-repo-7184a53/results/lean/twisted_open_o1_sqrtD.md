# Round 3 — member m2 — Target T8 (Theorem 8.7, `thm:o1`)

## Deliverable

* Lean file: `.ultramath/smxp9dhba/m2/Theorem87.lean` (self-contained, starts `import Mathlib`, 5279 lines).
* This report: `.ultramath/smxp9dhba/m2/REPORT.md`.

`LEAN_PATH` is the VM's Mathlib `LEAN_PATH`; compilation is

```
lean Theorem87.lean
```

and exits 0.  There is no `sorry`, `admit`, `native_decide` or new `axiom`.  `#print axioms` on all headline theorems prints exactly `[propext, choice, Quot.sound]` (with `choice = Classical.choice`), see §5.

The file is the verbatim committed `results/lean/twisted_open_shell.lean` (4034 lines, `diff` identical) followed by 1245 new lines in `namespace T8` proving the results below.  The base file already contains copies of the definitions of `twisted_open_defs.lean`, the `r = √D` setup, the ladder decomposition, the shell partition, summability of the reduced-direction weights, and the `T2` bridges.  No committed file was modified.

## 1. What is proved

Everything below is for the `r = √D` specialization of Theorem 8.7, for any
`S : TwistedOpen3.Setup`, i.e. `D ≥ 2` non-square, `u,v > 0`, `u² − Dv² = 1`,
`S.r = √D`, `S.epsr = u + v√D`, `S.Delta = log S.epsr`, `S.Mact = [[u, Dv],[v, u]]`.
This is the paper's `r = √D` case: `r' = −r`, `T = r+r' = 0`, `N = rr' = −D`, `d = u`, `c = v`, and `M = [[d+cT, −cN],[c,d]] = [[u,Dv],[v,u]]`.

1. **Exact staircase (paper's "at `r=√D` reduces to the exact staircase above").**
   For every `T > 0`:
   ```
   TwistedOpen.Phi S.r T (fun _ => 1) =
     Z6 + 2 Z6 * ∑' d : {d // IsReduced S.r S.Delta d},
       wO S.r d * max 0 (⌈(T − vartheta S.r d) / S.Delta⌉)
   ```
   (`T8.exact_staircase_paper`; internal form `T8.exact_staircase`).
   The reduced directions are the paper's `PP`: primitive `d`, `d₀ ≥ 1`, chamber `d₄ > √D d₀`,
   and `0 < ϑ(d) ≤ Δ` (`TwistedOpen.IsReduced`).  The sum over `d` is absolutely convergent for
   fixed `T > 0` (`T8.summable_w_Kd`); this is the paper's absolute convergence of `W` used at
   fixed `T`.

2. **Periodic expansion / exact `O(1)` term at `r = √D`.**
   With `Wpaper = Σ_O w_O`, `A1paper = Σ_O w_O ϑ_O`,
   ```
   BperPaper(T) = Z6 + 2 Z6 * (Wpaper − A1paper/Δ
                    − ∑_O w_O { (T − ϑ_O)/Δ })
   ```
   and `boundarySet = {T : ∃ O, (T − ϑ_O)/Δ ∈ ℤ}`, which is countable
   (`T8.boundarySet_countable`), for every `T > 0` with `T ∉ boundarySet`:
   ```
   TwistedOpen.Phi S.r T (fun _ => 1) = (2 Z6 / S.Delta) * Wpaper * T + BperPaper(T)
   ```
   (`T8.periodic_expansion_off_boundarySet`, and the equivalent
   `T8.periodic_expansion_paper`).  This is the paper's formula
   `Φ_C(T;1) = a_η(r) T + B_r^per(T) + O(e^{−2T})` at `r = √D`, with
   `E = 0`, `λ_O = 0`, `α_O = ϑ_O`, `I_O = 0`, and with the error term improved to **0**
   (equality, not merely `O(e^{−2T})`).

3. **Periodicity and mean of `BperPaper`.**
   `T8.BperPaper_add_Delta : BperPaper (T + Δ) = BperPaper T`, and
   ```
   (1/Δ) ∫_0^Δ BperPaper(x) dx = Z6 + 2 Z6 (Wpaper/2 − A1paper/Δ)
   ```
   (`T8.BperPaper_mean`), exactly the paper's mean with `E = 0`.

4. **Amplitude at `r = √D`.**
   ```
   TwistedOpen.HasAmplitude S.r (fun _ => 1)
     ((2 Z6 / S.Delta) * ∑' d : {d // IsReduced S.r S.Delta d}, wO S.r d)
   ```
   (`T8.hasAmplitude_one_paper`).  At `r = √D`, `((r−r')/(2r))³ = 1`
   (`T8.coef_sqrtD_eq_one`) and `m_O = u₀v₀ = Q_r(d_O)` (`T8.u0v0_eq_Q`), so
   `w_O = m_O^{−3}` (`T8.wO_eq_mO_inv_cube`); this is the paper's
   `a_η(r) = (2ζ(6)/Δ) W = (2ζ(6)/Δ)((r−r')/(2r))³ Σ_O m_O^{−3}`.

5. **Non-vacuity.**  `T8.sqrt2Setup` is the concrete Pell datum `D=2, u=3, v=2`
   (`ε = 3 + 2√2`), with `T8.exact_staircase_sqrt2` and `T8.hasAmplitude_one_sqrt2`.

`Z6` is `TwistedOpen3.Setup.Z6 = ∑_{m≥1} m^{−6}` (the paper's `ζ(6)`); the file does not
identify it with Mathlib's `riemannZeta 6` constant, but uses the defining series directly.

## 2. Formalised statements (verbatim `#check` output)

```lean
T8.exact_staircase : ∀ (S : TwistedOpen3.Setup) (T : ℝ),
  0 < T →
    (TwistedOpen.Phi S.r T fun x => 1) =
      TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * ∑' (d : T8.RedIdx S), S.w ↑d * T8.Kd S T ↑d

T8.exact_staircase_paper : ∀ (S : TwistedOpen3.Setup) (T : ℝ),
  0 < T →
    (TwistedOpen.Phi S.r T fun x => 1) =
      TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 *
          ∑' (d : { d // TwistedOpen.IsReduced S.r S.Delta d }),
            TwistedOpen.wO S.r ↑d * max 0 ↑⌈(T - TwistedOpen.vartheta S.r ↑d) / S.Delta⌉

T8.periodic_expansion_paper : ∀ (S : TwistedOpen3.Setup) (T : ℝ),
  0 < T →
    (∀ (d : T8.RedPaper S), Int.fract ((T - TwistedOpen.vartheta S.r ↑d) / S.Delta) ≠ 0) →
      (TwistedOpen.Phi S.r T fun x => 1) = 2 * TwistedOpen3.Setup.Z6 / S.Delta * T8.Wpaper S * T + T8.BperPaper S T

T8.periodic_expansion_off_boundarySet : ∀ (S : TwistedOpen3.Setup) (T : ℝ),
  0 < T →
    T ∉ T8.boundarySet S →
      (TwistedOpen.Phi S.r T fun x => 1) = 2 * TwistedOpen3.Setup.Z6 / S.Delta * T8.Wpaper S * T + T8.BperPaper S T

T8.BperPaper_add_Delta : ∀ (S : TwistedOpen3.Setup) (T : ℝ), T8.BperPaper S (T + S.Delta) = T8.BperPaper S T

T8.BperPaper_mean : ∀ (S : TwistedOpen3.Setup),
  1 / S.Delta * ∫ (x : ℝ) in 0..S.Delta, T8.BperPaper S x =
    TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 * (T8.Wpaper S / 2 - T8.A1paper S / S.Delta)

T8.hasAmplitude_one_paper : ∀ (S : TwistedOpen3.Setup),
  TwistedOpen.HasAmplitude S.r (fun x => 1)
    (2 * TwistedOpen3.Setup.Z6 / S.Delta * ∑' (d : { d // TwistedOpen.IsReduced S.r S.Delta d }), TwistedOpen.wO S.r ↑d)

T8.boundarySet_countable : ∀ (S : TwistedOpen3.Setup), (T8.boundarySet S).Countable

T8.summable_w_Kd : ∀ (S : TwistedOpen3.Setup) (T : ℝ), 0 < T → Summable fun d => S.w ↑d * T8.Kd S T ↑d

T8.exact_staircase_sqrt2 : ∀ (T : ℝ),
  0 < T →
    (TwistedOpen.Phi T8.sqrt2Setup.r T fun x => 1) =
      TwistedOpen3.Setup.Z6 +
        2 * TwistedOpen3.Setup.Z6 * ∑' (d : T8.RedIdx T8.sqrt2Setup), T8.sqrt2Setup.w ↑d * T8.Kd T8.sqrt2Setup T ↑d

T8.hasAmplitude_one_sqrt2 : TwistedOpen.HasAmplitude T8.sqrt2Setup.r (fun x => 1)
  (2 * TwistedOpen3.Setup.Z6 / T8.sqrt2Setup.Delta * T8.sqrt2Setup.W)
```

The auxiliary definitions used above are:

```lean
noncomputable def Kd (T : ℝ) (d : ℤ × ℤ) : ℝ :=
  max 0 ((Int.ceil ((T - S.rap d) / S.Delta) : ℤ) : ℝ)

abbrev RedPaper (S : TwistedOpen3.Setup) :=
  {d : TwistedOpen.Pt // TwistedOpen.IsReduced S.r S.Delta d}

noncomputable def Wpaper : ℝ :=
  ∑' d : RedPaper S, TwistedOpen.wO S.r d.1

noncomputable def A1paper : ℝ :=
  ∑' d : RedPaper S, TwistedOpen.wO S.r d.1 * TwistedOpen.vartheta S.r d.1

noncomputable def BperPaper (T : ℝ) : ℝ :=
  TwistedOpen3.Setup.Z6 + 2 * TwistedOpen3.Setup.Z6 *
    (Wpaper S - A1paper S / S.Delta -
      ∑' d : RedPaper S,
        TwistedOpen.wO S.r d.1 * Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta))

def boundarySet : Set ℝ :=
  {T : ℝ | ∃ d : RedPaper S,
    Int.fract ((T - TwistedOpen.vartheta S.r d.1) / S.Delta) = 0}
```

## 3. Line-by-line comparison with `results/tex/twisted-open.tex` (Theorem 8.7, lines 851–879)

Paper statement (verbatim):
> For $T$ off the countable jump and boundary set,
> \[
>   \Phi_{\CC}(T;1)=a_\eta(r)\,T+\zeta(6)+2\zeta(6)
>   \Bigl[W-\frac{A_1}{\Delta}+E
>   -\sum_{\mathcal O}w_{\mathcal O}\Bigl\{\frac{T-\alpha_{\mathcal O}}{\Delta}\Bigr\}
>   -\sum_{\mathcal O}w_{\mathcal O}I_{\mathcal O}(T)\Bigr]+O(e^{-2T}),
> \]
> \[
>   a_\eta(r)=\frac{2\zeta(6)}{\Delta}W
>   =\frac{2\zeta(6)}{\Delta}\Bigl(\frac{r-r'}{2r}\Bigr)^3\sum_{\mathcal O}m_{\mathcal O}^{-3}.
> \]
> Here $I_{\mathcal O}(T)\in\{0,1\}$ is supported on the boundary windows ... when $\lambda_{\mathcal O}<0$, and vanishes off the boundary set when $\lambda_{\mathcal O}\ge0$ (in particular when $r+r'\ge0$). Hence, if $r+r'\ge0$,
> \[
>   \Phi_{\CC}(T;1)=a_\eta(r)\,T+B_r^{\rm per}(T)+O(e^{-2T}),
> \]
> \[
>   B_r^{\rm per}(T)=\zeta(6)+2\zeta(6)\Bigl[W-\frac{A_1}{\Delta}+E
>   -\sum_{\mathcal O}w_{\mathcal O}\Bigl\{\frac{T-\alpha_{\mathcal O}}{\Delta}\Bigr\}\Bigr],
> \]
> a $\Delta$-periodic function of mean $\zeta(6)+2\zeta(6)\bigl[W/2-A_1/\Delta+E\bigr]$. At $r=\sqrt D$ ($r'=-r$, $\lambda_{\mathcal O}=0$, $E=0$, $\alpha_{\mathcal O}=\vartheta_{\mathcal O}$) the formula reduces to the exact staircase above.

| Paper clause | Formal status in `Theorem87.lean` |
|---|---|
| Setup `r>1` quadratic algebraic integer, conjugate `r'`, `T=r+r'∈ℤ`, `N=rr'∈ℤ`, `ε_r=d+cr` fundamental totally positive unit, `M=[[d+cT,−cN],[c,d]]∈SL₂(ℤ)` | **Proved only at `r=√D`**, parametrised by `S : TwistedOpen3.Setup` (`D≥2` non-square, `u,v>0`, `u²−Dv²=1`). Then `r'=−r`, trace `T=0`, norm `N=−D`, `d=u`, `c=v`, `M=[[u,Dv],[v,u]]`. Minimality of the unit is not required. General quadratic `r` with `r'≠−r` (e.g. `r=φ`) is **not** formalised. |
| `u=p−rq`, `v=p−r'q`, `m_O=u_0v_0`, `w_O=((r−r')/(2r m_O))³` | At `r=√D`: `u_0v_0 = p²−Dq² = Q_r(d)` (`T8.u0v0_eq_Q`), `wO = Q_r(d)^{−3} = m_O^{−3}` (`T8.wO_eq_mO_inv_cube`), and `((r−r')/(2r))³=1` (`T8.coef_sqrtD_eq_one`). The general `m_O` notation is not separately defined. |
| `α_O`, `λ_O`, `η_{O,k}`, `W_{O,k}`, `W`, `A_1`, `E` | At `r=√D`: `λ_O=0`, `E=0`, `α_O=ϑ_O`, `W_{O,k}=w_O`, `η_{O,k}=kΔ+ϑ_O`; `W`, `A_1` are formalised as `Wpaper`, `A1paper`. General `α_O,λ_O,η_{O,k},W_{O,k},E` are **not** formalised. |
| Exact staircase at `r=√D` | Proved unconditionally for all `T>0`: `T8.exact_staircase_paper` (and `T8.exact_staircase`). The summand is `max 0 ⌈(T−ϑ_d)/Δ⌉ = K_d(T)`; absolute convergence of the sum is `T8.summable_w_Kd`. |
| Formula `Φ_C(T;1)=a_η(r)T+ζ(6)+2ζ(6)[W−A_1/Δ+E−Σw_O{...}−Σw_O I_O(T)]+O(e^{−2T})` | At `r=√D` off `boundarySet` proved as an **exact equality** with error `0`: `T8.periodic_expansion_off_boundarySet`; the bracket is `BperPaper(T)` with `E=0`, `α_O=ϑ_O`, `I_O=0`. (This is stronger than the stated `O(e^{−2T})` error, but restricted to `r=√D`.) |
| `a_η(r)=(2ζ(6)/Δ)W=...` | Proved at `r=√D`: `T8.hasAmplitude_one_paper` (using `Wpaper`), together with the coefficient identities above. |
| `I_O(T)` boundary windows for `λ_O<0` | **Not formalised** (at `r=√D` one has `λ_O=0`, so `I_O=0`; the general negative-trace boundary-window definition and estimate are missing). |
| `B_r^per` Δ-periodic of mean `ζ(6)+2ζ(6)[W/2−A_1/Δ+E]` | Proved at `r=√D` with `E=0`: `T8.BperPaper_add_Delta` and `T8.BperPaper_mean`. (Periodicity is stated for shift by `Δ`; the mean is over `[0,Δ]`.) |
| Countable jump and boundary set | `T8.boundarySet_countable` proves countability of the boundary set `{T : ∃ O, (T−ϑ_O)/Δ ∈ ℤ}`; the jump set of the staircase is contained in this set. |
| "At `r=√D` the formula reduces to the exact staircase above" | Proved: `T8.exact_staircase_paper`. |

## 4. Reuse and what was added

* Lines 1–4034 of `Theorem87.lean` are a byte-for-byte copy of committed
  `results/lean/twisted_open_shell.lean` (verified with `diff`).  This base contributes the
  shared definitions of `twisted_open_defs.lean`, `TwistedOpen3.Setup`, the ladder
  decomposition `ladder_decomp_pos` / `ladder_decomp_neg`, the shell partition and uniqueness
  `mem_Ek_unique`, the summability `summable_w`, shell mass, and the `T2` bridges
  (`Phi_eq`, `wO_eq_w`, `wO_eq_w` direction, `Gpaper_eq_shell_w`, `shell_mass`,
  `hasAmplitude_of_tendsto_G`, `reduced_iff_isReduced`).
* Lines 4035–5279 are new, in `namespace T8`.  The new proof work is:
  * the `Kd` counting lemma `sum_indicator_range_eq_Kd` and `card_filter_range_lt`;
  * the pointwise shell decomposition `cutTerm_one_eq` and exact shell-sum lemma
    `tsum_shellIdx_cut` (factorisation of the `m`-sum and the two mirror signs);
  * the exact staircase `exact_staircase` / `exact_staircase_paper`, and absolute convergence
    `summable_w_Kd`;
  * the periodic expansion with `fract` and its boundary set, countability of the boundary,
    periodicity and mean of `BperPaper`;
  * the amplitude formula `hasAmplitude_one` / `hasAmplitude_one_paper` (via the shell
    convergence criterion `hasAmplitude_of_tendsto_G`);
  * the non-vacuous `√2` instance.
* No committed file in `results/lean/` was modified.  `results/lean/twisted_open_rung.lean`
  (Theorem 8.4 / Corollary 8.5) was not needed for the `√D` specialization because the shell
  base already contains the `√D` ladder/shell decomposition.

## 5. Verification log

Let `LEAN_PATH` be the VM's Mathlib path.  The final file was compiled from the directory
`.ultramath/smxp9dhba/m2/`:

```
$ lean Theorem87.lean
(exit 0; warnings only, no errors/sorries)
```

`grep -n "sorry\|admit\|native_decide\|axiom" Theorem87.lean` has no matching declaration.
`#print axioms` on the headline declarations gives:

```
'T8.exact_staircase' depends on axioms: [propext, choice, Quot.sound]
'T8.exact_staircase_paper' depends on axioms: [propext, choice, Quot.sound]
'T8.periodic_expansion_paper' depends on axioms: [propext, choice, Quot.sound]
'T8.periodic_expansion_off_boundarySet' depends on axioms: [propext, choice, Quot.sound]
'T8.BperPaper_add_Delta' depends on axioms: [propext, choice, Quot.sound]
'T8.BperPaper_mean' depends on axioms: [propext, choice, Quot.sound]
'T8.hasAmplitude_one_paper' depends on axioms: [propext, choice, Quot.sound]
'T8.boundarySet_countable' depends on axioms: [propext, choice, Quot.sound]
'T8.summable_w_Kd' depends on axioms: [propext, choice, Quot.sound]
'T8.exact_staircase_sqrt2' depends on axioms: [propext, choice, Quot.sound]
'T8.hasAmplitude_one_sqrt2' depends on axioms: [propext, choice, Quot.sound]
```

(where `choice = Classical.choice`; the list is exactly the three standard axioms).

## 6. Shortfall (explicit)

The full Theorem 8.7 at a general quadratic algebraic integer `r>1` with conjugate `r'<r` and
`r+r'∈ℤ`, `rr'∈ℤ` is **not** formalised.  In particular the cases `r'≠−r` (such as
`r=φ=(1+√5)/2`) and the negative-trace boundary windows `I_O(T)` for `λ_O<0` are missing.
The missing ingredients are:

1. the general quadratic-integer orbit decomposition under
   `M=[[d+cT,−cN],[c,d]]` and the summability of `Σ_O w_O`, `Σ_O w_O α_O`,
   `E=Σ_OΣ_{k≥0}(W_{O,k}−w_O)` over the resulting reduced directions;
2. uniform bounds on `α_O`, `λ_O`, `1−λ_O ε_r^{−2k}` over `O` and `k`, needed to turn the
   exact orbit sum into the stated `O(e^{−2T})` error and to define `I_O(T)` in the
   `λ_O<0` windows.

No Mathlib library gap was identified for this missing step; it is a substantial
formalisation of the general quadratic-order orbit geometry, not a missing named theorem.
At `r=√D` all of these steps collapse (`λ_O=0`, `E=0`, `α_O=ϑ_O`, `I_O=0`) and are proved
unconditionally in the file; the error is even `0` instead of `O(e^{−2T})`.
