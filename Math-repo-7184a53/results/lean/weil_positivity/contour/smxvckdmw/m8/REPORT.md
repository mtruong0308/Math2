# m8 (direction d5, zero-sum / paired Hadamard route) — report

Directory: `.ultramath/smxvckdmw/m8/`.  New files: `ZSBasic.lean`, `ZSBound.lean`,
`ZSTsum.lean`, `ZSTsumBound.lean`, `ZeroSumMain.lean`, `Axioms.lean` (plus verbatim copies
of the canonical dependency files from `results/lean/weil_positivity/contour/`, including
`HeightReduction.lean` from `smxva4tu4/m2/`).  Everything compiles with `lean File.lean`
(exit 0), no `sorry`/`admit`/`native_decide`/`axiom`; all `#print axioms` lines in
`Axioms.out` are exactly `[propext, Classical.choice, Quot.sound]`.

## Outcome

I did **not** prove `WeilCritLineRe.ContourShiftMult` unconditionally.  What is proved
(cleanly and unconditionally) is a reduction from a single, precisely stated, **true**
analytic hypothesis — the paired Hadamard logarithmic-derivative identity for the
completed zeta function — to the multiplicity-corrected contour shift and the explicit
formula, plus the intermediate corrected good-height formulation.

```lean
/-- Paired Hadamard logarithmic-derivative identity for
`ξ(s) = (1/2) s(s-1) π^{-s/2} Γ(s/2) ζ(s)` (namespace `WeilZeroSum`). -/
def XiLogDerivSum : Prop :=
  ∀ s : ℂ, (∀ ρ : ℂ, NontrivialZero ρ → s ≠ ρ) →
    logDeriv WeilHadamard.xi s =
      (2 * s - 1) / 2 * ∑' ρ : ℂ,
        if NontrivialZero ρ then zeroMult ρ / (s * (s - 1) + ρ * (1 - ρ)) else 0
```

The tsum is absolutely convergent for `s` not a zero (proved below from the
multiplicity-weighted zero counting and `∑ m_ρ/‖ρ‖² < ∞`).

**Why `XiLogDerivSum` is TRUE (classical, not in Mathlib).**  `ξ` is entire of order 1,
`ξ(1-s)=ξ(s)`, `ξ(0)=ξ(1)=1/2`, and its zeros are the nontrivial zeros `ρ` of `ζ`
(multiplicities equal, `WeilHadamard.analyticOrderNatAt_xi_eq`; `m_{1-ρ}=m_ρ`,
`MultOneSub.analyticOrderNatAt_riemannZeta_one_sub`).  Hadamard's factorization, paired
by `ρ ↔ 1-ρ`, is
`ξ(s) = (1/2) ∏_{pairs {ρ,1-ρ}} (1 + s(s-1)/(ρ(1-ρ)))^{m_ρ}`
(the factor `(1-s/ρ)(1-s/(1-ρ)) = 1 + s(s-1)/(ρ(1-ρ))`; the `e^{A+Bs}` constant is
killed by `ξ(1-s)=ξ(s)` and the value at `0`).  Taking `d/ds log` gives exactly
`ξ'/ξ(s) = ((2s-1)/2) ∑_ρ m_ρ/(s(s-1)+ρ(1-ρ))`.  This is the one analytic input absent
from Mathlib (Mathlib has no Hadamard factorization and no growth bound for `ζ'`/`ζ` in
`0 < Re s < 1`).  Unlike the literal `HorizontalGrowthBoundStrip`/`HorizontalGrowthHalf`
(refuted by m4 in this swarm from `ZeroInStrip c`), `XiLogDerivSum` has no pole
obstruction: it is an identity away from zeros and therefore unaffected by zeros of `ζ`
and by `|ζ|` being small.

## Theorems proved (exact statements)

### Corrected good-height formulation (`ZeroSumMain.lean`)

```lean
def GoodHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → T ^ (-10 : ℝ) ≤ |T - |ρ.im||

def GoodSequenceBound : Prop :=
  ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 4 ≤ T n ∧ GoodHeight (T n) ∧
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T n : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ) ∧
        ‖logDeriv riemannZeta ((σ : ℂ) + ((-T n : ℝ) : ℂ) * I)‖ ≤ C * |T n| ^ (13 : ℝ)
```

* `goodHeight_exists_ge : ∃ N, 4 ≤ N ∧ ∀ T0 ≥ N, ∃ T, T0 ≤ T ∧ T ≤ T0 + 1 ∧ GoodHeight T`
  (grid/pigeonhole argument: `N(T+3) ≪ T² < T^{10}/4` beats the total forbidden length).
* `goodSequenceBound_of_xiLogDerivSum : XiLogDerivSum → GoodSequenceBound`.
* **`contourShiftMult_of_goodSequenceBound : GoodSequenceBound → WeilCritLineRe.ContourShiftMult`**.
* **`contourShiftMult_of_xiLogDerivSum : XiLogDerivSum → WeilCritLineRe.ContourShiftMult`**.
* `explicitFormula31Mult_of_xiLogDerivSum : XiLogDerivSum → WeilCritLineRe.ExplicitFormula31Mult`.
* `explicitFormula31_of_xiLogDerivSum_simple : XiLogDerivSum → SimpleNontrivialZeros → WeilEF.ExplicitFormula31`.

Proof of `contourShiftMult_of_goodSequenceBound`: at each good height `T n` the
fixed-height critical-line rectangle identity `WeilCSM.contour_identity_half` (m8 draft,
folded) writes the contour error as `-(1/2πi)(∫_{1/2}^2 F(σ-iT_n) - ∫_{1/2}^2 F(σ+iT_n))`.
The polynomial bound on `ζ'/ζ` along the sequence together with the arbitrary-order decay
of `Φ_g` (`WeilFourier.tendsto_horizontal_of_poly_bound_gen`) sends both horizontal edges
to `0`; hence the contour error tends to `0` along `T n`.  The contour error has an
unconditional limit as `T → ∞` (`WeilCritLineRe.exists_tendsto_contourErrorMult`,
`AutomaticLimit.lean`), so that limit is `0`, which is `ContourShiftMult`.  Reducing
`c > 1` to `c = 2` is `WeilCritLineDV.contourShiftMult_of_at_two`.

### Pointwise strip bound from the zero sum (`ZSBasic.lean` → `ZSTsumBound.lean` → `ZeroSumMain.lean`)

* `exists_mult_sum_bound` : `∃ C > 0, ∀ T ≥ 2, ∑_{ρ ∈ zeroSet T} m_ρ ≤ C T log T`
  (from `WeilCritLineRe.multZeroCountingBound_unconditional`).
* `summable_zeroMult_inv_norm_sq` :
  `Summable (fun ρ => if NontrivialZero ρ then m_ρ / ‖ρ‖^2 else 0)` (dyadic shells,
  multiplicity-weighted version of m5's `summable_inv_norm_sq_zeros`).
* `norm_digamma_le_of_quarter_le_re : 1/4 ≤ Re w → ‖Complex.digamma w‖ ≤ ‖w‖ + 9`
  (from `GaussProof.digamma_eq_integral` and `Complex.digamma_apply_add_one`;
  `norm_digamma_le_of_one_le_re` is the `Re w ≥ 1` case).
* `logDeriv_xi_eq_of_re_pos : 0 < Re s → s ≠ 1 → ζ(s) ≠ 0 →`
  `logDeriv ξ s = 1/s + 1/(s-1) - (1/2)log π + (1/2)ψ(s/2) + logDeriv ζ s`
  (extends `WeilHadamard.logDeriv_xi_eq` from `Re s > 1` to the strip).
* **`exists_tsum_bound : ∃ C > 0, ∀ s, 1/2 ≤ Re s → Re s ≤ 2 → 4 ≤ |Im s| →`
  `(∀ ρ, NontrivialZero ρ → |Im s|^{-10} ≤ ‖s-ρ‖) →`
  `‖∑' ρ, (if NontrivialZero ρ then zeroMult ρ/(s(s-1)+ρ(1-ρ)) else 0)‖ ≤ C |Im s|^12`.**
  Proof: `s(s-1)+ρ(1-ρ) = (s-ρ)(s-(1-ρ))`; split zeros into (i) `‖s-ρ‖ ≤ 1` or
  `‖s-(1-ρ)‖ ≤ 1` (denominator `≥ |Im s|·|Im s|^{-10}` and `zeroSet (|Im s|+3)`),
  (ii) both `> 1` and `‖ρ‖ ≤ 2|Im s|+6` (denominator `> 1`, crude zero count),
  (iii) both `> 1` and `‖ρ‖ > 2|Im s|+6` (denominator `≥ ‖ρ‖²/8`, weighted summability).
* **`exists_logDeriv_zeta_good_bound : XiLogDerivSum → ∃ C > 0, ∀ s,`
  `1/2 ≤ Re s → Re s ≤ 2 → 4 ≤ |Im s| → (∀ ρ, NontrivialZero ρ → |Im s|^{-10} ≤ ‖s-ρ‖) →`
  `‖logDeriv riemannZeta s‖ ≤ C |Im s|^13`.**

### Elementary helper lemmas (`ZSTsum.lean`)

`abs_im_sub_le_norm_sub`, `abs_im_add_le_norm_sub_one_sub`,
`two_mul_abs_im_le_norm_two_mul_sub_one`, `norm_le_abs_im_add_one`,
`norm_sub_one_sub_ge`, `norm_sub_ge_of_norm_one_sub_le`, `denom_eq`, `norm_zeroMult`.

## Remaining hypothesis (exact)

The single missing ingredient is `WeilZeroSum.XiLogDerivSum` (equivalently: the paired
Hadamard product formula for `ξ`).  It is not proved here because Mathlib has no Hadamard
factorization theorem for entire functions of order 1; the rest of the route is fully
formalized.  No other hypothesis is used.  In particular `ContourShiftMult`,
`ExplicitFormula31Mult` and (under `SimpleNontrivialZeros`) `ExplicitFormula31` are proved
conditional only on `XiLogDerivSum`.

## Axioms

`Axioms.out` (from `lean Axioms.lean`) contains 12 lines, each exactly
`'WeilZeroSum.…' depends on axioms: [propext, Classical.choice, Quot.sound]`:
`exists_mult_sum_bound`, `summable_zeroMult_inv_norm_sq`, `logDeriv_xi_eq_of_re_pos`,
`norm_digamma_le_of_quarter_le_re`, `exists_tsum_bound`, `exists_logDeriv_zeta_good_bound`,
`goodHeight_exists_ge`, `goodSequenceBound_of_xiLogDerivSum`,
`contourShiftMult_of_goodSequenceBound`, `contourShiftMult_of_xiLogDerivSum`,
`explicitFormula31Mult_of_xiLogDerivSum`, `explicitFormula31_of_xiLogDerivSum_simple`.

## Rebuild

```bash
cd .ultramath/smxvckdmw/m8
./build.sh          # builds all dependency .oleans in order, then ZSBasic ZSBound ZSTsum
                    # ZSTsumBound ZeroSumMain, then runs Axioms.lean -> Axioms.out
```
(Equivalently `export LEAN_PATH="$PWD:$LEAN_PATH"` and
`lean -o X.olean X.lean` in the order listed in `build.sh`.)
