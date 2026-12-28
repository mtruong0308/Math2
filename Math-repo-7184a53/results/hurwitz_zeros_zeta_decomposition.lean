/-
# `Z 1 = 18`: the divisor / zero-count decomposition (piece C)

`results/hurwitz_zeros_stability.lean` defines

  `Z (a : ℝ) : ℕ := ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat`

a count of the zeros of `ζ(·,a)` in the window `W = [-25/2,5/2] × [-79/2,79/2]`, with
multiplicity, in which the pole at `s = 1` contributes `0` (because `Int.toNat` kills negative
integers).

This file supplies the **decomposition** piece of the reduction `Z 1 = 18`:

* `W`, `isClosed_W`, `isBounded_W`, `isCompact_W` are copied **verbatim** from
  `results/hurwitz_zeros_stability.lean`, lines 1342, 1346–1358 and 1360–1365.
* `Zf f` is `Z a` with `ZetaA a` replaced by an arbitrary `f : ℂ → ℂ` (`Zf (ZetaA a) = Z a`
  by `rfl` after unfolding, so nothing is lost).
* `Zf_eq_sum_of_zeros`: the `finsum` over *all* of `ℂ` of `(divisor f W z).toNat` equals the
  `Finset` sum over the *zeros of `f` in `W`* of their multiplicities.  This is the bridge between
  the divisor language in which `Z` is stated and the language of zeros which the rest of the
  reduction speaks.
* `Zf_riemannZeta_eq_sum`, `Zf_riemannZeta_eq_split`, `Zf_riemannZeta_eq_split_three`: the
  counting identity for `ζ` itself (using Mathlib's `IsCompact.inter_riemannZetaZeros_finite`),
  and its split into the regions `Re < 0`, `0 ≤ Re < 1`, `Re ≥ 1`.
* `zeta_zero_re_lt_one`: **no** zero of `ζ` has `Re ≥ 1` (Mathlib's
  `riemannZeta_ne_zero_of_one_le_re`), so the third region contributes nothing.  This needs no
  Riemann–von Mangoldt, and hence the `Re ≥ 1` region is empty unconditionally.
-/
import Mathlib

open Filter Topology Set

namespace HurwitzDecomp

/-! ## 1. The window

Copied verbatim from `results/hurwitz_zeros_stability.lean` (`namespace HurwitzZerosAudit`),
lines 1342, 1346–1358, 1360–1365. -/

/-- The window `W = [-25/2, 5/2] × [-79/2, 79/2]` of the note, as a set of complex numbers. -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

theorem isClosed_W : IsClosed W :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem isBounded_W : Bornology.IsBounded W := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 52)).subset ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im s
  simp only [W, mem_setOf_eq, mem_Icc] at hs
  have h1 : |s.re| ≤ 25 / 2 := abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have h2 : |s.im| ≤ 79 / 2 := abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  linarith

/-- The window is compact: a multiplicity count of its isolated zeros is a finite number. -/
theorem isCompact_W : IsCompact W :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_W, isBounded_W⟩

/-! ## 2. The count functional

Identical to `HurwitzConcrete.Z` (same body), with the fixed function `ZetaA a` replaced by an
arbitrary `f`; `Zf (ZetaA a)` is `Z a` by definitional unfolding. -/

/-- The number of zeros of `f` in the window, with multiplicity; poles contribute `0` because
`Int.toNat` of a negative integer is `0`. -/
noncomputable def Zf (f : ℂ → ℂ) : ℕ :=
  ∑ᶠ z, (MeromorphicOn.divisor f W z).toNat

/-! ## 3. The order ↔ zero dictionary

`MeromorphicAt` constrains only the *punctured* germ, so `0 < meromorphicOrderAt f z` does not by
itself give `f z = 0` (patch the value at `z` arbitrarily); an appeal to continuity *at* `z` is
genuinely needed.  Conversely, for a function analytic at `z` with `f z = 0` the order is positive.
-/

/-- A positive order makes `f` tend to `0` along the punctured neighbourhood of `z`; a function
continuous at `z` therefore vanishes at `z`. -/
theorem eq_zero_of_pos_order_of_continuousAt {f : ℂ → ℂ} {z : ℂ}
    (hcont : ContinuousAt f z) (h : 0 < meromorphicOrderAt f z) : f z = 0 := by
  have h1 : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := continuousAt_iff_punctured_nhds.1 hcont
  have h2 : Tendsto f (𝓝[≠] z) (𝓝 0) := tendsto_zero_of_meromorphicOrderAt_pos h
  exact tendsto_nhds_unique h1 h2

/-- An analytic function vanishing at `z` has positive order there. -/
theorem pos_order_of_analyticAt_of_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hana : AnalyticAt ℂ f z) (hmer : MeromorphicAt f z) (hz : f z = 0) :
    0 < meromorphicOrderAt f z := by
  refine (tendsto_zero_iff_meromorphicOrderAt_pos hmer).1 ?_
  have h1 : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := continuousAt_iff_punctured_nhds.1 hana.continuousAt
  rwa [hz] at h1

/-- `untop₀` of a nonpositive order has `toNat` zero: such a point is not a zero of `f`. -/
theorem toNat_untop₀_eq_zero_of_nonpos {a : WithTop ℤ} (h : a ≤ 0) : a.untop₀.toNat = 0 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ha
    rw [← hn] at h ⊢
    simp only [WithTop.untop₀_coe]
    exact Int.toNat_of_nonpos (WithTop.coe_le_coe.1 h)

/-! ## 4. The bridge: `Zf f` is a `Finset` sum over the zeros of `f` in `W`

The support of the divisor is contained in `W` (`Function.locallyFinsuppWithin.supportWithinDomain`),
and inside `W` the value of the divisor is `(meromorphicOrderAt f ·).untop₀`.  Its `toNat` is nonzero
only where the order is positive, which — given that positive order forces the value `0` at the
point — is a subset of the zeros of `f` in `W`.  Conversely at a zero in `W` the divisor *is* the
multiplicity, so the two sums agree termwise.
-/

theorem Zf_eq_sum_of_zeros {f : ℂ → ℂ} (hf : MeromorphicOn f W)
    (hzero : ∀ z, 0 < meromorphicOrderAt f z → f z = 0)
    (hfin : {z : ℂ | z ∈ W ∧ f z = 0}.Finite) :
    Zf f = ∑ z ∈ hfin.toFinset, (meromorphicOrderAt f z).untop₀.toNat := by
  classical
  have hsupp : Function.support (fun z => (MeromorphicOn.divisor f W z).toNat) ⊆
      ↑hfin.toFinset := by
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_cases hzW : z ∈ W
    · refine ⟨hzW, hzero z ?_⟩
      have hdiv : MeromorphicOn.divisor f W z = (meromorphicOrderAt f z).untop₀ :=
        MeromorphicOn.divisor_apply hf hzW
      rcases lt_trichotomy (meromorphicOrderAt f z) 0 with h | h | h
      · rw [hdiv, toNat_untop₀_eq_zero_of_nonpos (le_of_lt h)] at hz
        exact absurd rfl hz
      · rw [hdiv, h] at hz
        simp at hz
      · exact h
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
        (MeromorphicOn.divisor f W) hzW] at hz
      simp at hz
  rw [Zf, finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun z hzz => ?_
  have hzmem : z ∈ ({z : ℂ | z ∈ W ∧ f z = 0} : Set ℂ) := by
    simp only [Set.Finite.mem_toFinset] at hzz
    exact hzz
  obtain ⟨hzW, -⟩ := hzmem
  rw [MeromorphicOn.divisor_apply hf hzW]

/-! ## 5. Instantiation at `ζ` -/

/-- The zeros of `ζ` in the window. -/
def ZetaZerosW : Set ℂ := {z : ℂ | z ∈ W ∧ riemannZeta z = 0}

/-- Finiteness of the zeros in the window, straight from Mathlib's
`IsCompact.inter_riemannZetaZeros_finite`. -/
theorem finite_ZetaZerosW : ZetaZerosW.Finite :=
  (isCompact_W.inter_riemannZetaZeros_finite).subset (fun z hz => ⟨hz.1, hz.2⟩)

/-- The multiplicity of `z` as a zero of `ζ`. -/
noncomputable def zetaMult (z : ℂ) : ℕ := (meromorphicOrderAt riemannZeta z).untop₀.toNat

/-- **No zero of `ζ` has real part `≥ 1`** (Mathlib: `riemannZeta_ne_zero_of_one_le_re`).
This costs nothing beyond Mathlib and disposes of the whole `Re ≥ 1` region. -/
theorem zeta_zero_re_lt_one {z : ℂ} (hz : riemannZeta z = 0) : z.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 h) hz

theorem ZetaZerosW_re_lt_one {z : ℂ} (hz : z ∈ ZetaZerosW) : z.re < 1 :=
  zeta_zero_re_lt_one hz.2


/-! ## 6. `ζ` is meromorphic on the window, and its order at the pole `1` is `-1`

Everything rests on the standard decomposition of `ζ` near `s = 1`,

`ζ(s) = G(s) + 1/(s-1)/Γ_ℝ(s)`,   `G` analytic at `1`,

which is Mathlib's `HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div` together with
`HurwitzZeta.hurwitzZeta_zero : hurwitzZeta 0 = riemannZeta`.  Multiplying by `s - 1` gives the
analytic numerator `zetaPoleNum s = (s-1)G(s) + 1/Γ_ℝ(s)`, whose value at `1` is `1 ≠ 0`; hence
`ζ = (·-1)⁻¹ • zetaPoleNum` on a punctured neighbourhood, the order at `1` is `-1`, and `1` is a
pole rather than a zero (contributing `0` to `Zf`).
-/

open Complex in
/-- `ζ` minus its singular part `1/(s-1)/Γ_ℝ(s)` is analytic at `1`. -/
theorem analyticAt_zetaResidual_one :
    AnalyticAt ℂ (fun s : ℂ => riemannZeta s - 1 / (s - 1) / s.Gammaℝ) 1 := by
  have hd : DifferentiableAt ℂ
      (fun s : ℂ => HurwitzZeta.hurwitzZeta (0 : UnitAddCircle) s - 1 / (s - 1) / s.Gammaℝ) 1 :=
    HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div 0
  rw [HurwitzZeta.hurwitzZeta_zero] at hd
  refine DifferentiableOn.analyticAt (s := Set.univ) ?_ Filter.univ_mem
  intro x _
  by_cases hx : x = 1
  · subst hx
    exact hd.differentiableWithinAt
  · have h1 : DifferentiableAt ℂ riemannZeta x := differentiableAt_riemannZeta hx
    have h2 : DifferentiableAt ℂ (fun s : ℂ => 1 / (s - 1) / s.Gammaℝ) x := by
      have hinv : DifferentiableAt ℂ (fun s : ℂ => (s - 1)⁻¹) x :=
        (differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hx)
      have hg : DifferentiableAt ℂ (fun s : ℂ => (s.Gammaℝ)⁻¹) x :=
        Complex.differentiable_Gammaℝ_inv.differentiableAt
      refine (hinv.mul hg).congr_of_eventuallyEq ?_
      filter_upwards with s
      simp [div_eq_mul_inv]
    exact (h1.sub h2).differentiableWithinAt

open Complex in
/-- The analytic numerator `(s-1)·ζ(s)` near the pole:
`zetaPoleNum s = (s-1)(ζ(s) - 1/(s-1)/Γ_ℝ(s)) + 1/Γ_ℝ(s)`. -/
noncomputable def zetaPoleNum (s : ℂ) : ℂ :=
  (s - 1) * (riemannZeta s - 1 / (s - 1) / s.Gammaℝ) + (s.Gammaℝ)⁻¹

open Complex in
theorem analyticAt_zetaPoleNum_one : AnalyticAt ℂ zetaPoleNum 1 := by
  have hG : AnalyticAt ℂ (fun s : ℂ => riemannZeta s - 1 / (s - 1) / s.Gammaℝ) 1 :=
    analyticAt_zetaResidual_one
  have hΓ : AnalyticAt ℂ (fun s : ℂ => (s.Gammaℝ)⁻¹) 1 :=
    Complex.differentiable_Gammaℝ_inv.analyticAt 1
  have hid : zetaPoleNum = fun s : ℂ =>
      (s - 1) * (riemannZeta s - 1 / (s - 1) / s.Gammaℝ) + (s.Gammaℝ)⁻¹ := rfl
  rw [hid]
  exact ((analyticAt_id.sub analyticAt_const).mul hG).add hΓ

open Complex in
theorem zetaPoleNum_one : zetaPoleNum 1 = 1 := by
  simp [zetaPoleNum, Complex.Gammaℝ_one]

open Complex in
/-- On the punctured neighbourhood of `1`, `ζ` is `(s-1)⁻¹` times the analytic numerator. -/
theorem eventuallyEq_riemannZeta_inv_mul_zetaPoleNum :
    riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] fun s : ℂ => (s - 1) ^ (-1 : ℤ) • zetaPoleNum s := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
  simp only [zetaPoleNum, div_eq_mul_inv, zpow_neg_one, smul_eq_mul]
  field_simp
  ring

/-- `ζ` is meromorphic at `1`; the witness is `n = 2`, since `(s-1)^2 ζ(s) = (s-1)·zetaPoleNum s`
holds on *all* of `ℂ` (both sides vanish at `s = 1`). -/
theorem meromorphicAt_riemannZeta_one : MeromorphicAt riemannZeta 1 := by
  refine ⟨2, ?_⟩
  have hid : (fun s : ℂ => (s - 1) ^ 2 • riemannZeta s) = fun s : ℂ => (s - 1) * zetaPoleNum s := by
    funext s
    by_cases hs : s = 1
    · subst hs
      simp [zetaPoleNum]
    · have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
      simp only [zetaPoleNum, smul_eq_mul, div_eq_mul_inv]
      field_simp
      ring
  rw [hid]
  exact (analyticAt_id.sub analyticAt_const).mul analyticAt_zetaPoleNum_one

open Complex in
/-- **The order of `ζ` at the pole `1` is `-1`.** -/
theorem meromorphicOrderAt_riemannZeta_one : meromorphicOrderAt riemannZeta 1 = -1 := by
  have h := (meromorphicOrderAt_eq_int_iff meromorphicAt_riemannZeta_one).2
    ⟨zetaPoleNum, analyticAt_zetaPoleNum_one, by rw [zetaPoleNum_one]; norm_num,
      eventuallyEq_riemannZeta_inv_mul_zetaPoleNum⟩
  simpa using h

/-- The pole is `≤ 0`, so `1` is not a zero of `ζ`. -/
theorem meromorphicOrderAt_riemannZeta_one_nonpos : meromorphicOrderAt riemannZeta 1 ≤ 0 := by
  rw [meromorphicOrderAt_riemannZeta_one]
  exact WithTop.coe_le_coe.2 (by norm_num)

/-- `ζ` is analytic at every point other than `1`.  Copied from
`results/hurwitz_zeros_concrete_basecounts.lean`, lines 766–772. -/
theorem analyticAt_riemannZeta_of_ne {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ riemannZeta z :=
  DifferentiableOn.analyticAt
    (fun w hw => (differentiableAt_riemannZeta (by simpa using hw)).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds (by simpa using hz))

theorem continuousAt_riemannZeta_of_ne {z : ℂ} (hz : z ≠ 1) : ContinuousAt riemannZeta z :=
  (analyticAt_riemannZeta_of_ne hz).continuousAt

/-- `ζ` is meromorphic on the window (which contains the pole `1`). -/
theorem meromorphicOn_riemannZeta_W : MeromorphicOn riemannZeta W := by
  intro z _
  by_cases hz : z = 1
  · subst hz; exact meromorphicAt_riemannZeta_one
  · exact (analyticAt_riemannZeta_of_ne hz).meromorphicAt

/-- **Positive order implies vanishing, for `ζ`**: the only point where continuity fails is the
pole `1`, where the order is `-1`. -/
theorem zeta_eq_zero_of_pos_order {z : ℂ} (h : 0 < meromorphicOrderAt riemannZeta z) :
    riemannZeta z = 0 := by
  by_cases hz : z = 1
  · subst hz
    rw [meromorphicOrderAt_riemannZeta_one] at h
    exact absurd h (by norm_num)
  · exact eq_zero_of_pos_order_of_continuousAt (continuousAt_riemannZeta_of_ne hz) h

/-- `ζ` vanishes at `z ≠ 1` iff it has positive order there. -/
theorem zeta_order_pos_iff {z : ℂ} (hz : z ≠ 1) :
    0 < meromorphicOrderAt riemannZeta z ↔ riemannZeta z = 0 :=
  ⟨zeta_eq_zero_of_pos_order, fun h =>
    pos_order_of_analyticAt_of_eq_zero (analyticAt_riemannZeta_of_ne hz)
      (analyticAt_riemannZeta_of_ne hz).meromorphicAt h⟩

end HurwitzDecomp

namespace HurwitzDecomp

/-! ## 7. The counting identity for `ζ`, and its split by region

`Zf_riemannZeta_eq_sum` is the bridge: the `finsum` over all of `ℂ` of the divisor's `toNat` is
the `Finset` sum of the zero multiplicities over the zeros of `ζ` in `W`.  The next two theorems
split that finite set by `Re`, and `ZetaZerosW_re_lt_one` shows the region `Re ≥ 1` is empty.
-/

/-- **`Zf ζ` counts the zeros of `ζ` in `W` with multiplicity.** -/
theorem Zf_riemannZeta_eq_sum :
    Zf riemannZeta = ∑ z ∈ finite_ZetaZerosW.toFinset, zetaMult z :=
  Zf_eq_sum_of_zeros meromorphicOn_riemannZeta_W (fun z => zeta_eq_zero_of_pos_order) finite_ZetaZerosW

/-- **The `Re < 0` / `0 ≤ Re` split.** -/
theorem Zf_riemannZeta_eq_split :
    Zf riemannZeta
      = (∑ z ∈ finite_ZetaZerosW.toFinset.filter (fun z : ℂ => z.re < 0), zetaMult z)
      + (∑ z ∈ finite_ZetaZerosW.toFinset.filter (fun z : ℂ => 0 ≤ z.re), zetaMult z) := by
  rw [Zf_riemannZeta_eq_sum]
  have h := Finset.sum_filter_add_sum_filter_not finite_ZetaZerosW.toFinset
    (fun z : ℂ => z.re < 0) zetaMult
  have hfilter : finite_ZetaZerosW.toFinset.filter (fun z : ℂ => ¬ z.re < 0)
      = finite_ZetaZerosW.toFinset.filter (fun z : ℂ => 0 ≤ z.re) := by
    refine Finset.filter_congr fun x _ => ?_
    simp
  rw [← h, hfilter]

/-- **The `Re ≥ 1` region contains no zeros of `ζ`**, so it contributes nothing. -/
theorem ZetaZerosW_filter_re_ge_one :
    finite_ZetaZerosW.toFinset.filter (fun z : ℂ => 1 ≤ z.re) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro z hz h1
  have hzZ : z ∈ ZetaZerosW := by simpa using hz
  have h2 := ZetaZerosW_re_lt_one hzZ
  linarith

/-- **The three-region decomposition of `Zf ζ`**: negative real part, the critical strip
`0 ≤ Re < 1`, and nothing else.  The third region `Re ≥ 1` is empty unconditionally
(`ZetaZerosW_filter_re_ge_one`), and the second region is where Riemann–von Mangoldt lives. -/
theorem Zf_riemannZeta_eq_split_three :
    Zf riemannZeta
      = (∑ z ∈ finite_ZetaZerosW.toFinset.filter (fun z : ℂ => z.re < 0), zetaMult z)
      + (∑ z ∈ finite_ZetaZerosW.toFinset.filter
          (fun z : ℂ => 0 ≤ z.re ∧ z.re < 1), zetaMult z) := by
  rw [Zf_riemannZeta_eq_split]
  congr 1
  have h := Finset.sum_filter_add_sum_filter_not
    (finite_ZetaZerosW.toFinset.filter (fun z : ℂ => 0 ≤ z.re)) (fun z : ℂ => z.re < 1) zetaMult
  have hempty : (finite_ZetaZerosW.toFinset.filter (fun z : ℂ => 0 ≤ z.re)).filter
      (fun z : ℂ => ¬ z.re < 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro z hz hcon
    have hzS : z ∈ finite_ZetaZerosW.toFinset := (Finset.mem_filter.1 hz).1
    have hzZ : z ∈ ZetaZerosW := by simpa using hzS
    exact hcon (ZetaZerosW_re_lt_one hzZ)
  rw [← h, hempty, Finset.sum_empty, Nat.add_zero, Finset.filter_filter]

/-! ### Note on the `Re < 0` count

For `Re s < 0` the functional equation gives the zeros outright, but that classification (and the
matching of `{-2,…,-12}` with the six trivial zeros) is a different piece of the reduction; what is
recorded here is that `Zf_eq_sum_of_zeros` applies verbatim to it. -/

end HurwitzDecomp


namespace HurwitzDecomp

/-! ## 8. Glue: how this composes with pieces A, B, D, E

`ZetaA` and `Z` below are copies of `HurwitzConcrete.ZetaA` and `HurwitzConcrete.Z` from
`results/hurwitz_zeros_stability.lean` (lines 1767 and 1836–1837).  They are put in this file's
namespace only so that the file compiles against `Mathlib` alone; the *bodies are identical*, so
`HurwitzDecomp.Z a` and `HurwitzConcrete.Z a` are the same term once unfolded, and the two
`ZetaA`'s likewise.

Piece A of the swarm (`ZetaA 1 = riemannZeta`) is the only input needed to transport the counting
identity in this file to the project's `Z`.  It is taken here as an explicit hypothesis, never
assumed silently.
-/

/-- Copy of `HurwitzConcrete.ZetaA` (`results/hurwitz_zeros_stability.lean`, line 1767). -/
noncomputable def ZetaA (a : ℝ) : ℂ → ℂ := fun s => HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s

/-- Copy of `HurwitzConcrete.Z` (`results/hurwitz_zeros_stability.lean`, lines 1836–1837). -/
noncomputable def Z (a : ℝ) : ℕ :=
  ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat

theorem Z_eq_Zf (a : ℝ) : Z a = Zf (ZetaA a) := rfl

/-- With piece A (`ZetaA 1 = riemannZeta`), `Z 1` is the zero count of `ζ` on the window. -/
theorem Z_one_eq_Zf (h : ZetaA 1 = riemannZeta) : Z 1 = Zf riemannZeta := by
  rw [Z_eq_Zf, h]

/-- **The decomposition of `Z 1`** into the negative half-plane and the critical strip
`0 ≤ Re < 1` (the region `Re ≥ 1` is empty unconditionally).  The first summand is the trivial
zeros (piece B/D: `{-2,…,-12}`, each of multiplicity one); the second is where the Riemann–von
Mangoldt input is consumed (pieces E/F). -/
theorem Z_one_eq_split_three (h : ZetaA 1 = riemannZeta) :
    Z 1 = (∑ z ∈ finite_ZetaZerosW.toFinset.filter (fun z : ℂ => z.re < 0), zetaMult z)
      + (∑ z ∈ finite_ZetaZerosW.toFinset.filter
          (fun z : ℂ => 0 ≤ z.re ∧ z.re < 1), zetaMult z) := by
  rw [Z_one_eq_Zf h, Zf_riemannZeta_eq_split_three]

end HurwitzDecomp

#print axioms HurwitzDecomp.Z_one_eq_split_three

/-! ## 9. Audit -/

#print axioms HurwitzDecomp.Zf_eq_sum_of_zeros
#print axioms HurwitzDecomp.Zf_riemannZeta_eq_sum
#print axioms HurwitzDecomp.Zf_riemannZeta_eq_split
#print axioms HurwitzDecomp.Zf_riemannZeta_eq_split_three
#print axioms HurwitzDecomp.ZetaZerosW_filter_re_ge_one
#print axioms HurwitzDecomp.meromorphicAt_riemannZeta_one
#print axioms HurwitzDecomp.meromorphicOrderAt_riemannZeta_one
#print axioms HurwitzDecomp.zeta_order_pos_iff
#print axioms HurwitzDecomp.zeta_zero_re_lt_one
