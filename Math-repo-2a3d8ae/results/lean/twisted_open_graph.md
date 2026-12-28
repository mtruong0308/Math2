# T6 report — Theorem 8.1 (`thm:graph`), graph twists `ε = f ∘ ϑ`

## Deliverable

* `TwistedGraph.lean` — self-contained Lean 4 file, starts with `import Mathlib`, 4981 lines.
  It consists of a verbatim copy of `results/lean/twisted_open_shell.lean` (the committed
  development of Corollary 3.3 `cor:shell`, definitions + proofs) followed by the new §8
  graph-twist development (from line 4035 on).
* `REPORT.md` — this report.

## Verification

Run from this directory (Mathlib is prebuilt and `LEAN_PATH` is preset):

```
$ lean TwistedGraph.lean          # exit 0, about 20–42 s on the shared VM
```

No `sorry`, `admit`, `native_decide` or new `axiom` occurs in the file (grep empty).
Axioms via a wrapper `import TwistedGraph` (so that `Classical` is not open and names print
fully qualified):

```
$ LEAN_PATH=$PWD:$LEAN_PATH lean audit_tmp.lean
'TwistedOpen3.Setup.thm_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen3.Setup.thm_graph_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen3.Setup.thm_graph_abs_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen3.Setup.thm_graph_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen3.Setup.gO_graphTwist' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen3.Setup.thm_graph_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen3.Setup.thm_graph_abs_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(Inside `TwistedGraph.lean` the top-level `open Real Filter Classical` makes `#print axioms`
display `Classical.choice` as `choice`; it is the same constant.)

## Formalised statement (verbatim `#check` output)

```lean
TwistedOpen3.Setup.thm_graph (S : TwistedOpen3.Setup) {f : ℝ → ℝ} {C : ℝ} {p : ℕ}
  (hf : ∀ (v : ℝ), |f v| ≤ C * (1 + |v|) ^ p) {T : ℝ} (hT : 0 < T) :
  (TwistedOpen.Phi S.r T fun n => f (S.rap n)) =
    f 0 * TwistedOpen3.Setup.Z6 +
      2 * TwistedOpen3.Setup.Z6 *
        ∑' (d : { d // S.Reduced d }),
          S.w ↑d * ∑ k ∈ Finset.range (S.Kd T ↑d), TwistedOpen3.Setup.fe f (S.rap ↑d + ↑k * S.Delta)
```

The accompanying absolute-convergence statements are:

```lean
TwistedOpen3.Setup.thm_graph_abs (S : TwistedOpen3.Setup) {f : ℝ → ℝ} {C : ℝ} {p : ℕ}
  (hf : ∀ (v : ℝ), |f v| ≤ C * (1 + |v|) ^ p) {T : ℝ} (hT : 0 < T) :
  Summable fun d => S.w ↑d * ∑ k ∈ Finset.range (S.Kd T ↑d), |TwistedOpen3.Setup.fe f (S.rap ↑d + ↑k * S.Delta)|

TwistedOpen3.Setup.thm_graph_abs_double (S : TwistedOpen3.Setup) {f : ℝ → ℝ} {C : ℝ} {p : ℕ}
  (hf : ∀ (v : ℝ), |f v| ≤ C * (1 + |v|) ^ p) {T : ℝ} (hT : 0 < T) :
  Summable fun q => |S.w ↑q.fst * TwistedOpen3.Setup.fe f (S.rap ↑q.fst + ↑↑q.snd * S.Delta)|

TwistedOpen3.Setup.gO_graphTwist (S : TwistedOpen3.Setup) (f : ℝ → ℝ) (k : ℕ) (d : { d // S.Reduced d }) :
  TwistedOpen.gO (TwistedOpen.Mact S.D S.u S.v) TwistedOpen.sigma (fun n => f (S.rap n)) (↑d) k =
    TwistedOpen3.Setup.Z6 * (f (S.rap ↑d + ↑k * S.Delta) + f (-(S.rap ↑d + ↑k * S.Delta)))
```

`thm_graph_open` is the same identity rewritten in the shared `twisted_open_defs.lean`
vocabulary (`TwistedOpen.IsReduced S.r S.Delta`, `TwistedOpen.wO S.r`, `TwistedOpen.vartheta S.r`);
`thm_graph_real` / `thm_graph_abs_real` state it for a real exponent `p : ℝ`.

## Line-by-line comparison with `results/tex/twisted-open.tex` (lines 718–727)

The paper:

```latex
\begin{theorem}\label{thm:graph}
Let $\varepsilon=f\circ\vartheta$ with $|f(v)|\le C(1+|v|)^p$, $f_e=\frac12(f(v)+f(-v))$. Then
\[
  \Phi_{\CC}(T;f\circ\vartheta)=f(0)\zeta(6)+2\zeta(6)\sum_{d\in\PP}w_d
  \sum_{k<K_d(T)}f_e(\vartheta_d+k\Delta),
\]
absolutely convergent; the companion's Tonelli step needs $|\varepsilon|\le1$, but for graph twists
the $m$-sum factors and no boundedness is required.
\end{theorem}
```

| Paper phrase | Lean counterpart | Comment |
|---|---|---|
| `r = √D`, `ε_r = u+v√D`, `Δ = log ε_r` | `S : TwistedOpen3.Setup`, `S.r = √D`, `S.epsr = u+v√D`, `S.Delta = log S.epsr` | `Setup` has `D ≥ 2`, non-square, `u,v > 0`, `u² − Dv² = 1`. The paper's “fundamental totally positive unit” is one instance; the theorem is proved for every such `(D,u,v)`. |
| `ϑ(n) = artanh(r n₀/n₄)` | `S.rap n = Real.artanh (S.r * n.2 / n.1)` = `TwistedOpen.vartheta S.r n` (definitionally) | on the chamber `S.chamber n : S.r * |n.2| < n.1` |
| `Φ_C(T; f∘ϑ)` | `TwistedOpen.Phi S.r T (fun n => f (S.rap n))` | `= ∑' n, if Chamber S.r n ∧ |vartheta S.r n| < T then f (ϑ n) * (Q S.r n)⁻¹ ^ 3 else 0` |
| `|f(v)| ≤ C(1+|v|)^p` | `hf : ∀ v : ℝ, |f v| ≤ C * (1 + |v|) ^ p` | `p : ℕ` in `thm_graph`; `thm_graph_real` covers `p : ℝ` (no sign restriction on `C`; `hf 0` forces `C ≥ 0`). |
| `f_e = ½(f(v)+f(−v))` | `TwistedOpen3.Setup.fe f v = (f v + f (-v)) / 2` | line 4044 |
| `f(0) ζ(6)` | `f 0 * TwistedOpen3.Setup.Z6` | `Z6 = ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) = ∑_{m≥1} m⁻⁶`; the `m=0` summand is `0` in `ℤ`-power, and `tsum_mterm_eq_Z6` identifies `Z6 = ∑' n, ((n:ℝ)+1)⁻⁶`. |
| `d ∈ PP` (primitive reduced directions) | `d : {d : ℤ × ℤ // S.Reduced d}` | `S.Reduced d = primitive d ∧ chamber d ∧ 0 < rap d ∧ rap d ≤ Δ`; `TwistedOpen.T2.reduced_iff_isReduced` shows this is `TwistedOpen.IsReduced S.r S.Delta d`. |
| `w_d` | `S.w d.1 = 1/(S.Qr d.1)^3 = Q_r(d)⁻³` | `w_eq_inv_cube`, `wO_eq_w`; `q.1 = d`. |
| `ϑ_d = ϑ(d)` | `S.rap d.1` | |
| `K_d(T) = max(0, ⌈(T−ϑ_d)/Δ⌉)` | `S.Kd T d = ⌈(T − S.rap d)/S.Delta⌉₊` | `Nat.ceil x = max(0, ⌈x⌉)`; `Kd_lt_iff : k < Kd T d ↔ k·Δ + ϑ_d < T`. |
| `Σ_{k < K_d(T)} f_e(ϑ_d + kΔ)` | `∑ k ∈ Finset.range (S.Kd T d.1), fe f (S.rap d.1 + (k:ℝ)*S.Delta)` | |
| “absolutely convergent” | `thm_graph_abs` (summability of `Σ_d w_d Σ_{k<K_d} |f_e|`), `thm_graph_abs_double` (summability over the sigma type `Σ d, Fin (K_d(T))`), plus the identity itself is an equality of `tsum`s justified by summability | no boundedness of `ε` used |
| “for graph twists the m-sum factors” | `gO_graphTwist` | `TwistedOpen.gO … (f∘ϑ) d k = Z6 * (f(ϑ_d+kΔ) + f(−(ϑ_d+kΔ)))`, i.e. the sum over `m ≥ 1` of `m⁻⁶` factors out. |

No part of the printed statement is left unproved.  The only differences are formalisation
choices: the exponent `p` is a natural number in `thm_graph` (and a real number in
`thm_graph_real`), `ζ(6)` is represented by the explicit series `Z6`, and `PP` is represented
by the subtype `{d // S.Reduced d}` (proved equal to `TwistedOpen.IsReduced`).

## What is reused and what is new

**Reused (verbatim copy, lines 1–4034).**  The whole of
`results/lean/twisted_open_shell.lean`, in particular the shared definitions (`Pt`, `Q`,
`Chamber`, `vartheta`, `Phi`, `Mact`, `sigma`, `Primitive`, `IsReduced`, `wO`, …) and the
committed development of Corollary 3.3 `cor:shell`: `TwistedOpen3.Setup`, `lem_f2`,
`ladder_decomp_pos/neg`, `mem_Ek_unique`, `shellEquiv`, `shellMap`, `abs_rap_Ek`,
`summable_w`, `summable_phi_base`, `summable_mterm`, `tsum_mterm_eq_Z6`,
`Phi_eq_tsum_cut`, `TwistedOpen.T2.Phi_eq`, `TwistedOpen.T2.reduced_iff_isReduced`,
`TwistedOpen.T2.wO_eq_w`.

**New (lines 4035–4981).**

* Definitions: `fe`, `graphTwist`, `Kd`, `graphCut`, `graphShell`.
* Elementary lemmas: `Kd_lt_iff`, `rap_mul_zero`, `w_axis`, `graphCut_split`,
  `rap_shellMap_true`, `rap_shellMap_false`, `w_shellMap_true`, `w_shellMap_false`,
  `Kd_le_Nshell_add_one`, `abs_fe_le`.
* Summability: `summable_graphCut`, `summable_graphCut_axis`, `summable_graphCut_nonaxis`,
  `summable_graphShell`, `summable_graphShell_d`, `thm_graph_abs`, `thm_graph_abs_double`,
  `thm_graph_abs_real`.
* Evaluations: `graphCut_axis` (axis contribution `f(0)ζ(6)`),
  `graphNonaxis_eq_sum_shell` (non-axis part as a finite sum over shells),
  `graphShell_tsum` (each shell sum `= 2ζ(6) Σ_d w_d · 1{ϑ_d+kΔ<T} f_e(ϑ_d+kΔ)`),
  `gO_graphTwist` (m-sum factorisation), `thm_graph` (the theorem), `thm_graph_open`
  (same in shared `twisted_open_defs` vocabulary), `thm_graph_real`.

**Proof route (for the record).**  Unfold `Φ_C` into the `tsum` of `graphCut`.  Split the
summand into the axis contribution `n₀ = 0` (`graphCut_axis`; `rap (m,0) = 0` and
`w(m,0) = m⁻⁶`, giving `f(0)Z6`) and the non-axis part.  By `mem_Ek_unique` every chamber
point with `n₀ ≠ 0` lies in a unique shell `E_k`; by `abs_rap_Ek_bounds` and
`|rap n| < T` only the shells `k ≤ Nshell T` contribute, and `graphNonaxis_eq_sum_shell`
gives the exact pointwise decomposition.  Each shell sum is reindexed by `shellEquiv` to
`ℕ × (R × Bool)`: summing over the sign `Bool` produces
`f(v) + f(−v) = 2 f_e(v)`, and summing over the multiplicity `m` produces
`Σ_m (m+1)⁻⁶ = Z6` (at `v = ϑ_d + kΔ`).  Finally `∑_{k ≤ Nshell T}` and `∑_d` are interchanged
(`Summable.tsum_finsetSum`), and the condition `k < Nshell T + 1` with
`ϑ_d + kΔ < T` cuts down exactly to `k < Kd T d` by `Kd_lt_iff` and
`Kd_le_Nshell_add_one`.  Absolute convergence follows from `|f_e(v)| ≤ C(1+T)^p` on
`0 < v < T` (`abs_fe_le`) and `K_d(T) ≤ Nshell T + 1`.

## Sanity check

An independent numerical evaluation at `r = √2` (`u = 3, v = 2`), `T = 3`, of both sides of
Theorem 8.1 for `f(v) = v²` and for `f(v) = 1 + v²` agreed to about `10⁻¹¹` (the truncation
error of the partial sums), confirming the factor `2ζ(6)` and the axis term `f(0)ζ(6)`.
