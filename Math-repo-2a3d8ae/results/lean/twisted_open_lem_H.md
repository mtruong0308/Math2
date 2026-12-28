# T6 sub-target `lem:H` — dual-torus kernel regularity (infinite reduced family)

**Registered direction (d12).** T6 sub-target `lem:H`: for
`F(t)=Σ_{m≥1} m^{-6} e(mt)`, `w_O=Q_r(d_O)^{-3}` and
`H(x)=Σ_{\mathcal O} w_{\mathcal O} F(⟨x,d_{\mathcal O}⟩)` summed over **all**
reduced directions `d_O`, prove that `H` is continuous, has zero mean over `𝕋²`,
satisfies `H(0)=ζ(6)W` and `|H(x)|≤ζ(6)W`.

## Paper statement (`results/tex/twisted-open.tex`, Lemma `lem:H`, §5)

> **Lemma.** `H` is continuous on `𝕋²`, `∫_{𝕋²} H dx = 0`, `H(0) = ζ(6)W`, and
> `|H(x)| ≤ ζ(6)W` for every `x ∈ 𝕋²`.

## Deliverable

* File: `T6Kernel.lean` — self-contained (`import Mathlib`; copies the definitions from
  `results/lean/twisted_open_defs.lean`).
* Infinite-family definitions (inside `namespace TwistedOpen`):

```lean
noncomputable def Hinf (r Δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  ∑' d : {d : Pt // IsReduced r Δ d},
    (((wO r d.1 : ℝ) : ℂ)) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))

noncomputable def Winf (r Δ : ℝ) : ℝ :=
  ∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1
```

  `Hinf r Δ` is the paper's `H = Σ_O w_O F(⟨x,d_O⟩)` over the full infinite family of
  reduced directions; `Winf r Δ = Σ_O w_O = W`.
* Main theorem `TwistedOpen.lem_H`:

```lean
theorem TwistedOpen.lem_H (r Δ : ℝ) (hr : 0 < r) :
    Continuous (Hinf r Δ) ∧
    (∀ (x : ℝ × ℝ) (n : Pt),
      Hinf r Δ (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = Hinf r Δ x) ∧
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, Hinf r Δ x) = 0 ∧
    Hinf r Δ (0, 0) = riemannZeta (6:ℂ) * (Winf r Δ : ℂ) ∧
    (∀ x : ℝ × ℝ, ‖Hinf r Δ x‖ ≤ (riemannZeta (6:ℂ)).re * Winf r Δ)
```

  The only hypothesis is `0 < r` (the paper's setting `r=√D>0`).  The second conjunct
  proves ℤ²-periodicity, so continuity on `ℝ²` is continuity on `𝕋²=ℝ²/ℤ²` in the
  standard fundamental-domain model; the integral is over the unit cell `(0,1]²`, i.e.
  the Haar integral on `𝕋²`.  The finite-`Finset` version from the previous attempt is
  kept only as `lem_H_finite` (supplementary) and is **not** presented as the paper's
  lemma.

## Verification

* `lean T6Kernel.lean` exits 0 (clean invocation; ~6 s warm).
* No `sorry`, `admit` or new `axiom`.
* `#print axioms TwistedOpen.lem_H` = `[propext, Classical.choice, Quot.sound]`; the same
  for `summable_wO_reduced`, `reduced_w_bound`, `Hinf_continuous`, `Hinf_add_int`,
  `Hinf_integral_zero`, `Hinf_zero`, `Hinf_norm_le`.

## Proof of the infinite statement

1. **Summability of the reduced weights** (`reduced_w_bound`,
   `summable_wO_reduced`).  For `r>0`, `Δ>0` and `d` reduced, put
   `x = r d₂/d₁ ∈ (0,1)`.  Since `vartheta(d)=artanh x ≤ Δ = artanh(tanh Δ)` and
   `artanh` is strictly increasing, `x ≤ tanh Δ`; hence
   `Q_r(d)=d₁²(1-x²) ≥ d₁²/cosh²Δ`, so
   `wO r d ≤ cosh⁶Δ/d₁⁶ ≤ 64 cosh⁶Δ/(1+|d₁|)⁶`.  Using `d₂ < d₁/r` and
   `min(r,1)·(1+d₂) ≤ 1+d₁`, this gives the explicit bound
   `wO r d ≤ (64 cosh⁶Δ/(min r 1)³) * (1/(1+|d₁|)³)(1/(1+|d₂|)³)`.
   The product majorant is summable over `ℤ²` (`summable_hfun`, `summable_hfun_prod`,
   copied and checked from m11's `thm_B.lean`), hence the indicator sum over all of `ℤ²`
   is summable and restriction to `{d // IsReduced r Δ d}` gives summability of `w_O`.
   For `Δ≤0` the reduced family is empty (`isReduced_impossible_of_nonpos`), so the sum
   is trivially summable.
2. **Continuity and bound** (`Hinf_continuous`, `Hinf_norm_le`).  Each summand
   `wO r d * F(⟨x,d⟩)` is continuous and bounded in norm by `‖ζ(6)‖ * wO r d ≥ 0`
   (using `F_continuous`, `F_norm_le` and `wO r d ≥ 0`).  Since `wO r d` is summable over
   the subtype, the Weierstrass M-test (`continuous_tsum`) gives continuity of `Hinf`;
   `norm_tsum_le_tsum_norm` and `Summable.tsum_le_tsum` give
   `‖Hinf r Δ x‖ ≤ ‖ζ(6)‖ * Winf r Δ = (ζ(6)).re * Winf r Δ`.
3. **Value at zero** (`Hinf_zero`).  `F 0 = ζ(6)` (`F_zero`), so
   `Hinf r Δ (0,0) = ζ(6) * Σ'_d wO r d = ζ(6) * Winf r Δ`.
4. **Zero mean** (`Hinf_integral_zero`).  For each `d` and each `m`, the character term
   `exp(2πi (m+1)(x₁d₁+x₂d₂))` factors into one-variable exponentials, and at least one of
   `(m+1)d₁`, `(m+1)d₂` is nonzero.  `setIntegral_prod_mul` and
   `integral_exp_mul_complex` (with `exp(2πi n)=1`) give zero integral of each summand
   `F(⟨x,d⟩)` over `(0,1]²` (`F_lin_integral_zero`).  Termwise integration is justified by
   `MeasureTheory.integral_tsum`, using the summable majorant `‖ζ(6)‖ * wO r d` over the
   unit cell (whose volume is 1).  Summing over the subtype gives `∫ Hinf = 0`.
5. **Periodicity** (`Hinf_add_int`): immediate summand-wise from
   `F(t+n)=F(t)` for `n∈ℤ` (`F_add_int`).

## What remains unproved

This file proves the complete `lem:H` statement for the infinite family of reduced
directions.  It does **not** prove the other T6 clauses: (a) `lem:dual`
(`Σ_O w_O g_O^{χ_θ}(k)=H(U^kθ)+H(U^kσθ)`), (c) `cor:dual`
(`Σ_{ε_θ}(K)=Δ^{-1}B_K(θ)` and the convergence criterion/`ρ`), or (d) rational-period
and a.e. statements.  Those are outside this registered sub-target.  No Mathlib ingredient
is missing for `lem:H` itself.  (For T6(d): Mathlib has no pointwise Birkhoff ergodic
theorem; `Mathlib/Dynamics/Ergodic/` contains no pointwise ergodic average theorem.)
