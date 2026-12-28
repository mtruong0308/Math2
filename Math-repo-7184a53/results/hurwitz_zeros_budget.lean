/-
  # d2 — ERROR BUDGET FOR `N 39.5 = 6`, AS MACHINE-CHECKED ARITHMETIC

  Swarm `smxihvm9k`, member m1, direction d2 (piece E of the plan, with the piece-D cost
  comparison folded in).  The deliverable of this direction is the *decision document*:
  for each route to `N 39.5 = 6`, the exact constants of the error budget, so that the
  implementation knows which enclosures to aim at and what each costs.

  `report.md` (next to this file) carries the full numerical record.  This file carries
  only what can be *proved* without any numerical analysis of ζ and Γ:

  * §0  the counting region, copied verbatim from `results/hurwitz_zeros_rectap.lean`
        (lines 365, 368, 373) so the budget talks in the consumer's vocabulary;
  * §1  `ζ(-1) = -1/12` exactly (Mathlib's Bernoulli formula) — the exact anchor for
        `min ‖ζ‖` on `∂R`, which is attained at the corner `s = -1`;
  * §2  the Riemann–von Mangoldt route: the two 19-digit constants `θ(39.5)/π` and
        `arg ζ(1/2+39.5i)/π`, the fact that they sum to exactly `5`, and the *budget*
        lemma: an enclosure error budget of `1/10` shared between the two slots already
        pins the count;
  * §3  the direct contour route: the three geometric atoms a sub-arc certificate needs
        (half-plane criterion, `‖·‖ ≥ ‖c‖/2` criterion, non-vanishing), and the
        accumulation budget `130` samples × relative weight `6` × `ε = 1/500 < π/2`;
  * §4  the η-route floor: `28.3/√K ≤ 10⁻⁶` forces `K ≥ 800 890 000 000 000` — the
        reason the η route is not costed further;
  * §5  Euler–Maclaurin as a `Prop` (statement only), with the exact remainder bound that
        §2–§3's constants were checked against numerically.

  Nothing here is proved about ζ or Γ beyond `ζ(-1)`; every genuinely analytic statement
  is a `Prop` or a comment.  What *is* proved is all arithmetic.

  `lean budget.lean` — exit 0, no `sorry`, no `admit`, no `axiom`.
-/
import Mathlib

open Set
open scoped Interval

namespace ZetaBudget

/-! ## §0. The counting region (copied verbatim from `results/hurwitz_zeros_rectap.lean`) -/

/-- **Copied verbatim** from `results/hurwitz_zeros_rectap.lean`, line 365. -/
noncomputable def openRect (z₁ z₂ : ℂ) : Set ℂ := Ioo z₁.re z₂.re ×ℂ Ioo z₁.im z₂.im

/-- **Copied verbatim** from `results/hurwitz_zeros_rectap.lean`, line 368. -/
noncomputable def closedRect (z₁ z₂ : ℂ) : Set ℂ := [[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]

/-- **Copied verbatim** from `results/hurwitz_zeros_rectap.lean`, line 373. -/
noncomputable def divSum (f : ℂ → ℂ) (U : Set ℂ) : ℤ := ∑ᶠ z, MeromorphicOn.divisor f U z

/-- The design's counting rectangle `[-1, 2] × [0, 39.5]`, with corners `-1` and `2 + 39.5 i`.

Note (`report.md` §2): `ζ` has a pole at `s = 1`, which lies on the *bottom side* of this
rectangle, so `rectArgumentPrinciple` cannot be applied to `ζ` here.  It is applied to
`f s = (s - 1) * ζ s` instead, which is entire, has `f 1 = 1`, and whose zeros are exactly
the zeros of `ζ`; its `divSum` over the open rectangle is then the zero count itself. -/
noncomputable def R : Set ℂ := closedRect (-1) (2 + 39.5 * Complex.I)

/-! ## §1. The exact value at the corner where `‖ζ‖` is smallest -/

/-- `ζ(-1) = -1/12`, from Mathlib's Bernoulli-number formula
`riemannZeta_neg_nat_eq_bernoulli'`.  This is exact, so the corner `s = -1` of `R` — where
the minimum of `‖ζ‖` over `∂R` is attained (`report.md`, §2, numerically `1/12`) — needs no
enclosure at all. -/
theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  rw [bernoulli'_two] at h
  norm_num at h ⊢
  exact h

/-- The corner value of `f s = (s - 1) * ζ s` at `s = -1`: exactly `1/6`. -/
theorem f_corner : ((-1 : ℂ) - 1) * riemannZeta (-1) = 1 / 6 := by
  rw [riemannZeta_neg_one]; norm_num

/-! ## §2. The Riemann–von Mangoldt route: two slots, one budget -/

/-- `θ(39.5)/π` to 19 digits, as a rational: `5.1460187094248591915…`. -/
def thetaOverPi : ℚ := 5146018709424859191 / 10 ^ 18

/-- `arg ζ(1/2+39.5i)/π` to 19 digits, as a rational: `-0.1460187094248591915…`. -/
def argOverPi : ℚ := -146018709424859191 / 10 ^ 18

/-- The two 19-digit approximations sum to **exactly** `5`.  This is not an accident: it is
`N 39.5 - 1 = 5` read through Riemann–von Mangoldt, `N = θ/π + 1 + arg ζ/π`; the equality of
the two numerical values is the definitional content of `N 39.5 = 6`.  (Verified at 40 digits
in `report.md`: `θ/π = 5.14601870942485919151664221425858…` and
`arg/π = -0.14601870942485919151664221425858…`.) -/
theorem thetaOverPi_add_argOverPi : thetaOverPi + argOverPi = 5 := by
  unfold thetaOverPi argOverPi; norm_num

/-- **The shared tolerance budget.**  If `a` approximates `θ(39.5)/π` and `b` approximates
`arg ζ(1/2+39.5i)/π` and the two errors add up to at most `1/10`, then the right-hand side of
Riemann–von Mangoldt lies in `(5.9, 6.1)`, hence — `N` being a natural number — equals `6`.
The `1/10` is the *whole* budget: it may be split between the `θ` slot and the `ζ` slot
any way one likes.  (The true margins are `0.054` on each side, so `1/10` is nearly tight
and `0.0539813` in `report.md` is the real limit.) -/
theorem rhs_slot {a b εa εb : ℝ}
    (ha : |a - (thetaOverPi : ℝ)| ≤ εa) (hb : |b - (argOverPi : ℝ)| ≤ εb)
    (hε : εa + εb < 1 / 10) :
    a + 1 + b ∈ Set.Ioo (5.9 : ℝ) 6.1 := by
  have h5 : (thetaOverPi : ℝ) + (argOverPi : ℝ) = 5 := by
    rw [← Rat.cast_add, thetaOverPi_add_argOverPi]; norm_num
  obtain ⟨h1a, h1b⟩ := abs_le.mp ha
  obtain ⟨h2a, h2b⟩ := abs_le.mp hb
  constructor <;> linarith

/-- A natural number in `(5.9, 6.1)` is `6` (the sharp form of the pinning step; compare
`HurwitzRvM.nat_eq_six_of_mem_Ioo` in `results/hurwitz_zeros_rvm_reduction.lean`, which uses
the same window). -/
theorem nat_eq_six_of_mem_Ioo {n : ℕ} (h : (n : ℝ) ∈ Set.Ioo (5.9 : ℝ) 6.1) : n = 6 := by
  obtain ⟨h1, h2⟩ := h
  have hle : n ≤ 6 := by
    by_contra hc
    have h7 : (7 : ℕ) ≤ n := by omega
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
    linarith
  have hge : 6 ≤ n := by
    by_contra hc
    have h5 : n ≤ 5 := by omega
    have : (n : ℝ) ≤ 5 := by exact_mod_cast h5
    linarith
  omega

/-- **The RvM route, end to end, at the level of budgets.**  Two rational approximations with
combined error at most `1/10`, plus the hypothesis that the count is given by
Riemann–von Mangoldt, pin `N 39.5 = 6`. -/
theorem count_eq_six_of_budget {a b εa εb : ℝ} {n : ℕ}
    (ha : |a - (thetaOverPi : ℝ)| ≤ εa) (hb : |b - (argOverPi : ℝ)| ≤ εb)
    (hε : εa + εb < 1 / 10) (hrvm : (n : ℝ) = a + 1 + b) : n = 6 := by
  refine nat_eq_six_of_mem_Ioo ?_
  rw [hrvm]
  exact rhs_slot ha hb hε

/-! ## §3. The contour route: geometric atoms and the accumulation budget -/

/-- **Half-plane atom.**  If `w` is within half the real part of `c` of `c`, then `w` lies in
the open right half-plane.  This is the elementary content of the sub-arc certificate for the
direct contour count: on a sub-arc whose image lies in such a disc, the argument of `f` has no
winding to resolve and its total variation is `< π`. -/
theorem re_pos_of_norm_sub_le {c w : ℂ} (hc : 0 < c.re) (h : ‖w - c‖ ≤ c.re / 2) : 0 < w.re := by
  have h0 : |w.re - c.re| ≤ ‖w - c‖ := by
    simpa using Complex.abs_re_le_norm (w - c)
  have h1 : |w.re - c.re| ≤ c.re / 2 := h0.trans h
  have h2 : -(c.re / 2) ≤ w.re - c.re := (abs_le.mp h1).1
  linarith

/-- **Non-vanishing atom.**  A disc of radius `‖c‖/2` around `c ≠ 0` misses `0`; moreover every
point of it has norm at least `‖c‖/2`.  This is the size statement the argument-principle
sub-arc certificate uses to bound `‖f‖` from below on the sub-arc. -/
theorem norm_ge_half_of_norm_sub_le {c w : ℂ} (h : ‖w - c‖ ≤ ‖c‖ / 2) : ‖c‖ / 2 ≤ ‖w‖ := by
  have h1 : ‖c‖ - ‖w‖ ≤ ‖c - w‖ := norm_sub_norm_le c w
  rw [norm_sub_rev c w] at h1
  linarith

/-- A point within `‖c‖/2` of a non-zero `c` is non-zero. -/
theorem ne_zero_of_norm_sub_le {c w : ℂ} (hc : c ≠ 0) (h : ‖w - c‖ ≤ ‖c‖ / 2) : w ≠ 0 := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 := norm_ge_half_of_norm_sub_le h
  intro hw
  rw [hw, norm_zero] at h1
  linarith

/-- **The accumulation budget of the direct contour count.**  With at most `130` boundary
samples, `‖f‖ ≥ 1/6` on the boundary (the value at the corner `s = -1`, where `‖f‖ = 1/6`
exactly, `f_corner`), and per-sample absolute error `ε = 1/500`, the argument error acquired
over the whole boundary is at most `130 · (1/500) / (1/6) = 130 · 6 · 1/500 = 1.56` radians,
which is less than `π/2`.  Since the true total is an integral multiple of `2π`, an error
below `π` already determines it: the count is certified.

(`1.56 < π/2` leaves a factor-2 margin against the `π` that would merely suffice.) -/
theorem contour_accumulation_budget :
    (130 : ℝ) * 6 * (1 / 500) < Real.pi / 2 := by
  have h : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  nlinarith

/-- The same budget with the design's numbers made explicit: `130` samples at absolute
accuracy `1/500` and `‖f‖ ≥ 1/6` accumulate at most `2` radians of argument error, which is
still below `π`. -/
theorem contour_accumulation_budget' :
    (130 : ℝ) * (1 / 500) / (1 / 6) < Real.pi := by
  have h : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-! ## §4. The η-route floor -/

/-- **The η route is not viable at `Re s = 1/2` for six digits.**  The pairwise-η tail
`Σ_{k>K} [(2k+1)^{-s} - (2k+2)^{-s}]` is bounded in absolute value by `28.3/√K` at
`s = 1/2 + 39.5i` (each term is `≈ |s| (2k)^{-3/2}`, and `|s|·2^{-3/2}·2 = 28.28`).  Requiring
`28.3/√K ≤ 10⁻⁶` therefore forces `K ≥ 800 890 000 000 000`, i.e. `8.0 · 10¹⁴` terms.
(The observed error is smaller — `0.354/√K` empirically, `report.md` §4 — because the term
directions rotate; even that floor is `1.25 · 10¹¹` terms.) -/
theorem eta_tail_floor {K : ℕ} (hK : 1 ≤ K)
    (h : (283 / 10 : ℝ) / Real.sqrt K ≤ 1 / 1000000) : 800890000000000 ≤ K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have h1 : (283 / 10 : ℝ) * 1000000 ≤ Real.sqrt K := by
    rw [div_le_iff₀ hs] at h
    nlinarith
  have h2 : ((283 / 10 : ℝ) * 1000000) ^ 2 ≤ (Real.sqrt K) ^ 2 := by
    nlinarith [h1, hs, sq_nonneg (Real.sqrt K - (283 / 10 : ℝ) * 1000000)]
  rw [Real.sq_sqrt hK0.le] at h2
  have h3 : (800890000000000 : ℝ) ≤ (K : ℝ) := by
    have : ((283 / 10 : ℝ) * 1000000) ^ 2 = 800890000000000 := by norm_num
    linarith
  exact_mod_cast h3

/-! ## §5. Euler–Maclaurin, as the target statement (not proved here) -/

/-- The Euler–Maclaurin partial sum for `ζ`, in exactly the form whose numerical accuracy is
tabulated in `report.md` §3:

`Σ_{n=1}^{N-1} n^{-s} + N^{-s}/2 + N^{1-s}/(s-1) + Σ_{k=1}^{K} (B_{2k}/(2k)!) (s)_{2k-1} N^{-s-2k+1}`

with `(s)_m = s(s+1)⋯(s+m-1)` the rising factorial, written as the product over
`Finset.range m` of `s + j`. -/
noncomputable def emSum (s : ℂ) (N K : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) / 2
    + (N : ℂ) ^ (1 - s) / (s - 1)
    + ∑ k ∈ Finset.Icc 1 K,
        ((bernoulli (2 * k) : ℚ) : ℂ) / (Nat.factorial (2 * k) : ℂ)
          * (∏ j ∈ Finset.range (2 * k - 1), (s + (j : ℂ))) * (N : ℂ) ^ (-s - 2 * k + 1)

/-- **The Euler–Maclaurin remainder bound for `ζ`** — the one numerical fact the whole
numerical layer rests on, in the exact form it was checked against (`report.md` §3: the
right-hand side exceeds the actual error in all ten test cases `(N,K)` tried, by a factor
`≈ 3`).  `(s)_{2K+2} = ∏_{j<2K+2} (s+j)`. -/
def EulerMaclaurinZeta : Prop :=
  ∀ (s : ℂ) (N K : ℕ), s ≠ 1 → 1 ≤ N →
    0 < s.re + (2 * (K : ℝ) + 1) →
      ‖riemannZeta s - emSum s N K‖ ≤
        ‖((bernoulli (2 * K + 2) : ℚ) : ℂ) / (Nat.factorial (2 * K + 2) : ℂ)‖
          * ‖∏ j ∈ Finset.range (2 * K + 2), (s + (j : ℂ))‖
          * (N : ℝ) ^ (-s.re - (2 * (K : ℝ) + 1)) / (s.re + (2 * (K : ℝ) + 1))

/-- The `(N, K)` choice recommended by the budget for the direct contour count: `N = 21`,
`K = 4` gives a *uniform* bound `6.807 · 10⁻⁴` on the whole rectangle `R`
(`Re s ∈ [-1,2]`, `Im s ∈ [0, 39.5]`; the maximum is attained at the corner `(-1, 39.5)`), which is
ample for the `1/500` tolerance of `contour_accumulation_budget`.  Recorded as data;
`report.md` §3 has the table and the cost metric. -/
def ContourEMChoice : ℕ × ℕ := (21, 4)

/-- The `(N, K)` choice for six correct digits uniformly on the whole rectangle, minimising
`N + K + K ^ 2`: `N = 32`, `K = 5`, uniform bound `7.64 · 10⁻⁷`.  (`(24, 6)` gives `8.42 · 10⁻⁷`
at cost 66, cheaper in multiplications and dearer in `exp`; both are in `report.md` §3.) -/
def SixDigitEMChoice : ℕ × ℕ := (32, 5)

end ZetaBudget

/-! ## Axiom audit -/

#print axioms ZetaBudget.riemannZeta_neg_one
#print axioms ZetaBudget.f_corner
#print axioms ZetaBudget.thetaOverPi_add_argOverPi
#print axioms ZetaBudget.rhs_slot
#print axioms ZetaBudget.nat_eq_six_of_mem_Ioo
#print axioms ZetaBudget.count_eq_six_of_budget
#print axioms ZetaBudget.re_pos_of_norm_sub_le
#print axioms ZetaBudget.norm_ge_half_of_norm_sub_le
#print axioms ZetaBudget.ne_zero_of_norm_sub_le
#print axioms ZetaBudget.contour_accumulation_budget
#print axioms ZetaBudget.contour_accumulation_budget'
#print axioms ZetaBudget.eta_tail_floor
