# T12 — Rung reduction (`thm:rung` + `cor:rungS`), §8

**Deliverable:** `TwistedRung.lean` (self-contained, starts with `import Mathlib`; copies the
definitions `Pt`, `Twist`, `Q`, `Chamber`, `vartheta`, `Phi`, `HasAmplitude`, `S`,
`BoundedTwist` from `results/lean/twisted_open_defs.lean`).

**Verification:** `lean TwistedRung.lean` exits `0` (about 14–25 s on the shared VM). No
`sorry`, `admit` or new `axiom`. `#print axioms` on every main theorem reports only
`[propext, Classical.choice, Quot.sound]`.

## What is formalised

All statements are in `namespace TwistedOpen`. For a function `pfun : ℕ → ℕ` we use the
hypothesis

```lean
def RungHyp (r : ℝ) (pfun : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → r * (q : ℝ) < (pfun q : ℝ) ∧ (pfun q : ℝ) ≤ r * (q : ℝ) + 1
```

and the paper's data
`delta r pfun q = pfun q - r q`,
`rungW r pfun q = (delta * (2 r q + delta))⁻¹ ^ 3`,
`rungT r pfun q = artanh (r q / pfun q)`,
`axisSum ε = ∑_{m:ℕ} ε (m+1,0) (m+1)⁻⁶`,
`Lfun r pfun ε T = ∑_q [ε(p_q,q)+ε(p_q,−q)] W_q 1{T_q<T}`,
`Rfun r pfun ε T` = the double sum over `q,j ≥ 1` with
`artanh(rq/(p_q+j)) < T`,
`Rinf r pfun ε` = the same double sum without cutoff,
`BT r pfun T = 2 ∑_{q,j≥1: artanh(rq/(p_q+j))<T} Q_r(p_q+j,q)⁻³`,
`Binf r pfun = 2 ∑_{q,j≥1} Q_r(p_q+j,q)⁻³`,
`zeta3 = ∑_{n≥1} n⁻³ = (riemannZeta 3).re` (`zeta3_eq_riemannZeta`).

Main results proved:

* `thm_rung_general`: for every `r > 0`, `pfun` satisfying `RungHyp`, bounded `ε`, `T > 0`,
  `Phi r T ε = axisSum ε + Lfun r pfun ε T + Rfun r pfun ε T`.
* `thm_rung_ceil`: the same for `pfun = pCeil r` (`p_q = ⌈q r⌉`) at every irrational `r > 0`.
* `thm_rung_ceil_bound` (and `thm_rung_ceil_bound_riemannZeta`):
  `|Rfun| ≤ supNorm ε * BT ≤ supNorm ε * Binf` and
  `Binf < 2 * zeta3^2 * (2*r)⁻¹^3` (resp. `2 * (riemannZeta 3).re^2 * (2*r)⁻¹^3`).
* `thm_rung_floorSucc` and `thm_rung_floorSucc_bound`: the same identity and bounds with
  `p_q = ⌊q r⌋ + 1` for **every** `r > 0` (no irrationality needed).
* `rungT_eq_half_log`: `T_q = artanh(rq/p_q) = ½ log(1 + 2rq/δ_q)`.
* `Binf_attained_const_one`: for fixed `r`, `|Rfun r pfun (fun _ => 1) T| → Binf r pfun`
  as `T → ∞`, i.e. the constant `B(r)` is attained by `ε ≡ 1`.
* `Binf_sharp_over_r`: the closed constant is sharp over `r`:
  `∀ ε > 0, ∃ N0 δ > 0, ∀ N ≥ N0, ∀ η ∈ (0, δ), |Binf (N-η)/(2 ζ(3)^2 (2(N-η))^{-3}) - 1| < ε`.
* `Rfun_tendsto_Rinf` and `abs_Rinf_sub_Rfun_le`:
  `Rfun r pfun ε T → Rinf r pfun ε` and
  `|Rinf - Rfun T| ≤ supNorm ε * (Binf - BT T)` (with absolute convergence, i.e.
  `summable_fullTerm`).
* `cor_rungS`, `cor_rungS_ceil`, `cor_rungS_floorSucc`, `cor_rungS_iff`, `cor_rungS_mem`:
  `ε ∈ S r ↔ ∃ L, Tendsto (fun T => Lfun r pfun ε T / T) atTop (𝓝 L)`, and then
  `HasAmplitude r ε L ↔ Tendsto (fun T => Lfun r pfun ε T / T) atTop (𝓝 L)`.

## One correction to the printed corollary

The printed Corollary `cor:rungS` says “`ε ∈ S` iff `L_ε(T)` converges as `T → ∞`”. Literally
this is not correct for the paper's definition `ε ∈ S ⇔ Φ_C(T;ε)/T` converges: for the
untwisted twist `ε ≡ 1`, `L_ε(T) = 2 Σ_{q: T_q < T} W_q` grows linearly in `T` (numerically
`L_1(T) ≈ 16.1` at `T ≈ 6` for `r = √2`, i.e. after `q ≈ 2·10^5`), while `Φ_C(T;1)/T → a_η`.
From the decomposition and `Rfun T → Rinf` one gets the correct equivalence
`Φ_C(T;ε)/T - L_ε(T)/T → 0`, hence `ε ∈ S` iff the **normalised** series
`L_ε(T)/T` converges, with `a_η(ε) = lim L_ε(T)/T`. This normalised form is what is
formalised in `cor_rungS_iff` / `cor_rungS_mem`. (The literal convergence of `L_ε(T)` is
proved to imply `HasAmplitude r ε 0` in `hasAmplitude_zero_of_Lfun_tendsto`.)

## Remaining gaps / notes

* No unproved mathematical statement is left in the file; everything above has a complete
  Lean proof and the standard three axioms only.
* Only the single printed sentence “iff `L_ε(T)` converges” was replaced by the corrected
  normalised statement explained above; the decomposition, bounds, absolute convergence,
  error estimate and amplitude formula are all formalised as printed.
