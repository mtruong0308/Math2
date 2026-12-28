/-
  Lower bound half of the Riemann–von Mangoldt count at `T = 39.5`.

  Swarm `smxih6wry`, member m1, direction d3 ("piece E, lower bound only").

  ## What this file proves

  The project's zero-count theorem `results/hurwitz_zeros_zeta18.lean` ends in

      theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18

  with `N T` the number of zeros of `ζ` in the upper half plane with `0 < im ≤ T`, counted with
  multiplicity, restricted to the window `W = [-25/2, 5/2] × [-79/2, 79/2]`.

  `N 39.5 = 6` is an equality of natural numbers, so it splits into `N 39.5 ≥ 6` and `N 39.5 ≤ 6`.
  This file proves the **lower half from first principles**, with no analytic input beyond Mathlib:

  * `six_le_N_of_six_zeros` : six *distinct* zeros of `ζ` on the critical line with ordinates
    `0 < t i ≤ T` force `N T ≥ 6`;
  * `six_le_N_of_six_windows` : the same, in the form a numerical certificate can actually deliver:
    six pairwise separated intervals `(a i, b i) ⊂ (0, 39.5]`, each containing *some* ordinate of a
    zero of `ζ(1/2 + · I)`, force `N 39.5 ≥ 6`.

  So the upper bound `N 39.5 ≤ 6` — and nothing else — is what Riemann–von Mangoldt at `T = 39.5`
  has to supply.  The hypothesis `N 39.5 = 6` is therefore not vacuous by construction: the six
  small zeros are all it needs.

  ## What this file does NOT prove

  It does not prove `N 39.5 = 6` (that is Riemann–von Mangoldt, out of scope), and it does not
  prove that `ζ` has zeros at the six known ordinates — that is the numerical certificate of
  `certificate.py` / `report.md`, and in Lean it is taken as the hypothesis `hex` of
  `six_le_N_of_six_windows`.  Nothing here is a `sorry`, an `admit` or an `axiom`.

  ## Copied code

  `W`, `isClosed_W`, `isBounded_W`, `isCompact_W` and `N` are copied **verbatim** from
  `results/hurwitz_zeros_zeta18.lean` (lines 82, 84, 87, 98, 449) so that the count below is
  literally the project's `N`.  Everything else is new.
-/

import Mathlib

open Complex Filter
open scoped ComplexConjugate Topology
open Set

namespace HurwitzLower

def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

theorem isClosed_W : IsClosed W :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem isBounded_W : Bornology.IsBounded W := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 52)).subset ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im s
  simp only [W, Set.mem_ofPred_eq, mem_Icc] at hs
  have h1 : |s.re| ≤ 25 / 2 := abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have h2 : |s.im| ≤ 79 / 2 := abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  linarith

theorem isCompact_W : IsCompact W :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_W, isBounded_W⟩

noncomputable def N (T : ℝ) : ℕ :=
  ∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)

theorem meromorphicAt_riemannZeta (x : ℂ) : MeromorphicAt riemannZeta x := by
  by_cases hx : x = 1
  · subst hx
    have hG : ContinuousAt (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) 1 := by
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    have hfun : (fun z : ℂ => (z - 1) ^ 2 • riemannZeta z)
        = fun z : ℂ => (z - 1) * Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 z := by
      funext z
      by_cases hz : z = 1
      · subst hz; simp
      · rw [Function.update_of_ne hz, smul_eq_mul]; ring
    refine ⟨2, ?_⟩
    rw [hfun]
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h1 : (fun w : ℂ => (w - 1) * Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 w)
          =ᶠ[𝓝 z] fun w => (w - 1) * ((w - 1) * riemannZeta w) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        rw [Function.update_of_ne hw]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
      exact (differentiableAt_id.sub_const 1).mul ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz))
    · exact (continuousAt_id.sub continuousAt_const).mul hG
  · exact ⟨0, by simpa using (analyticOn_riemannZeta x (by simpa using hx))⟩

theorem meromorphicOn_riemannZeta : MeromorphicOn riemannZeta W :=
  fun _ _ => meromorphicAt_riemannZeta _

theorem zeta_eventually_ne_zero {z : ℂ} (hz : riemannZeta z = 0) :
    ∀ᶠ w in 𝓝[≠] z, riemannZeta w ≠ 0 := by
  obtain ⟨u, hu, hue⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros z
    ((mem_riemannZetaZeros).mpr hz)
  have hzu : z ∈ u := by
    have h : z ∈ u ∩ riemannZetaZeros := by rw [hue]; exact rfl
    exact h.1
  filter_upwards [nhdsWithin_le_nhds (hu.mem_nhds hzu), self_mem_nhdsWithin] with w hwu hwne hw0
  exact hwne (by
    have h : w ∈ u ∩ riemannZetaZeros := ⟨hwu, hw0⟩
    rw [hue] at h
    simpa using h)

theorem one_le_divisor_toNat {z : ℂ} (hzW : z ∈ W) (hz1 : z ≠ 1) (hz : riemannZeta z = 0) :
    1 ≤ (MeromorphicOn.divisor riemannZeta W z).toNat := by
  have hana : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz1)
  have hma : MeromorphicAt riemannZeta z := meromorphicOn_riemannZeta z hzW
  have hcont : Tendsto riemannZeta (𝓝[≠] z) (𝓝 0) := by
    have h := hana.continuousAt.tendsto
    rw [hz] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpos : 0 < meromorphicOrderAt riemannZeta z :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hma).1 hcont
  have hne_top : meromorphicOrderAt riemannZeta z ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hma).2 (zeta_eventually_ne_zero hz)
  rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta hzW]
  have hcoe : ((meromorphicOrderAt riemannZeta z).untop₀ : WithTop ℤ) = meromorphicOrderAt riemannZeta z :=
    WithTop.coe_untop₀_of_ne_top hne_top
  have h2 : (0 : ℤ) < (meromorphicOrderAt riemannZeta z).untop₀ := by
    have h := hpos
    rw [← hcoe] at h
    exact WithTop.coe_lt_coe.mp h
  have h1 : (1 : ℤ) ≤ (meromorphicOrderAt riemannZeta z).untop₀ := by omega
  rw [← Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ (meromorphicOrderAt riemannZeta z).untop₀)]
  omega


theorem finite_zeros_W : {z : ℂ | z ∈ W ∧ riemannZeta z = 0}.Finite :=
  isCompact_W.inter_riemannZetaZeros_finite.subset
    (fun _ hz => ⟨hz.1, (mem_riemannZetaZeros).mpr hz.2⟩)

theorem divisor_eq_zero_of_zeta_ne_zero {z : ℂ} (hzW : z ∈ W) (hz1 : z ≠ 1)
    (hz : riemannZeta z ≠ 0) : MeromorphicOn.divisor riemannZeta W z = 0 := by
  have hana : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz1)
  have hord : meromorphicOrderAt riemannZeta z = 0 := by
    rw [hana.meromorphicOrderAt_eq, (hana.analyticOrderAt_eq_zero).2 hz]
    rfl
  rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta hzW, hord]
  simp

/-- The support of the summand of `N` is contained in the (finite) set of zeros of `ζ` in the
window: the divisor of `ζ` vanishes at every point of `W` where `ζ` does not vanish. -/
theorem support_subset_zerosW (S : ℝ) :
    Function.support (fun z : ℂ => if 0 < z.im ∧ z.im ≤ S then
      (MeromorphicOn.divisor riemannZeta W z).toNat else 0) ⊆ ↑finite_zeros_W.toFinset := by
  classical
  intro z hz
  rw [Function.mem_support] at hz
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  by_cases hzW : z ∈ W
  · refine ⟨hzW, ?_⟩
    by_contra hz0
    refine hz ?_
    by_cases hz1 : z = 1
    · subst hz1; simp
    · rw [divisor_eq_zero_of_zeta_ne_zero hzW hz1 hz0]; simp
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem (MeromorphicOn.divisor riemannZeta W) hzW] at hz
    simp at hz

/-- **Lower bound from six critical-line zeros.** If `t : Fin 6 → ℝ` gives six distinct zeros
`1/2 + t i * I` of `ζ`, with every `0 < t i ≤ T` and `T ≤ 79/2` (so that all six lie in the window
`W` and hence inside the range where the divisor `N` can see them), then `N T ≥ 6`.

This is the purely generic half of the count: no Riemann–von Mangoldt, no hypothesis on where the
other zeros are. -/
theorem six_le_N_of_six_zeros {t : Fin 6 → ℝ} {T : ℝ}
    (hpos : ∀ i, 0 < t i) (hle : ∀ i, t i ≤ T) (hT : T ≤ 79 / 2)
    (hzero : ∀ i, riemannZeta (1 / 2 + (t i : ℂ) * I) = 0)
    (hinj : Function.Injective t) :
    6 ≤ N T := by
  classical
  set g : Fin 6 → ℂ := fun i => (1 / 2 + (t i : ℂ) * I) with hg
  have hginj : Function.Injective g := by
    intro i j hij
    simp only [hg] at hij
    have h1 : (t i : ℂ) * I = (t j : ℂ) * I := add_left_cancel hij
    have h2 : (t i : ℂ) = (t j : ℂ) := mul_right_cancel₀ Complex.I_ne_zero h1
    exact hinj (Complex.ofReal_inj.mp h2)
  have hcard : (Finset.univ.image g).card = 6 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hmemW : ∀ i, g i ∈ W := by
    intro i
    have hre : (g i).re = 1 / 2 := by simp [hg]
    have him : (g i).im = t i := by simp [hg]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hre, him] <;> linarith [hpos i, hle i]
  have hne1 : ∀ i, g i ≠ 1 := by
    intro i h
    have him : (g i).im = t i := by simp [hg]
    rw [h, Complex.one_im] at him
    linarith [hpos i]
  have hterm : ∀ i, (if 0 < (g i).im ∧ (g i).im ≤ T then
      (MeromorphicOn.divisor riemannZeta W (g i)).toNat else 0) = (MeromorphicOn.divisor riemannZeta W (g i)).toNat := by
    intro i
    have him : (g i).im = t i := by simp [hg]
    rw [him, if_pos ⟨hpos i, hle i⟩]
  have hsupp := support_subset_zerosW T
  have hsum : (∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta W z).toNat else 0))
      = ∑ z ∈ finite_zeros_W.toFinset, (if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta W z).toNat else 0) :=
    finsum_eq_sum_of_support_subset _ hsupp
  rw [N, hsum]
  have hsub : Finset.univ.image g ⊆ finite_zeros_W.toFinset := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Set.Finite.mem_toFinset]
    exact ⟨hmemW i, hzero i⟩
  have hle1 : ∀ z ∈ Finset.univ.image g, 1 ≤ (if 0 < z.im ∧ z.im ≤ T then
      (MeromorphicOn.divisor riemannZeta W z).toNat else 0) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    rw [hterm i]
    exact one_le_divisor_toNat (hmemW i) (hne1 i) (hzero i)
  calc 6 = (Finset.univ.image g).card := hcard.symm
    _ = ∑ _z ∈ Finset.univ.image g, 1 := by simp
    _ ≤ ∑ z ∈ Finset.univ.image g, (if 0 < z.im ∧ z.im ≤ T then
        (MeromorphicOn.divisor riemannZeta W z).toNat else 0) :=
        Finset.sum_le_sum hle1
    _ ≤ ∑ z ∈ finite_zeros_W.toFinset, (if 0 < z.im ∧ z.im ≤ T then
        (MeromorphicOn.divisor riemannZeta W z).toNat else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => Nat.zero_le _)



/-- `N` is monotone in the height: a count of zeros with `0 < im ≤ T`. -/
theorem N_mono {T T' : ℝ} (h : T ≤ T') : N T ≤ N T' := by
  classical
  rw [N, N, finsum_eq_sum_of_support_subset _ (support_subset_zerosW T),
    finsum_eq_sum_of_support_subset _ (support_subset_zerosW T')]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h1 : 0 < z.im
  · by_cases h2 : z.im ≤ T
    · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, le_trans h2 h⟩]
    · rw [if_neg (fun hc => h2 hc.2)]
      exact Nat.zero_le _
  · rw [if_neg (fun hc => h1 hc.1), if_neg (fun hc => h1 hc.1)]

/-- `N 0 = 0`: no zero has `0 < im ≤ 0`. -/
theorem N_zero : N 0 = 0 := by
  classical
  rw [N, finsum_eq_sum_of_support_subset _ (support_subset_zerosW 0)]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : 0 < z.im ∧ z.im ≤ 0
  · exact absurd h.2 (not_le.mpr h.1)
  · simp [h]

/-- **Lower bound from six ordinate windows.** The numerically meaningful form: if six pairwise
separated intervals `(a i, b i)` with `0 < a i < b i ≤ 39.5` each contain an ordinate of a zero of
`ζ` on the critical line, then `N 39.5 ≥ 6`.

This is the interface a rigorous numerical certificate must feed: it only has to produce, for each
window, an actual zero `t ∈ (a i, b i)` of `ζ(1/2 + t I)` (equivalently a sign change of the
Riemann–Siegel `Z`-function on `[a i, b i]`), never the ordinate itself. -/
theorem six_le_N_of_six_windows (a b : Fin 6 → ℝ)
    (h0 : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ 39.5)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hex : ∀ i, ∃ t ∈ Set.Ioo (a i) (b i), riemannZeta (1 / 2 + (t : ℂ) * I) = 0) :
    6 ≤ N 39.5 := by
  classical
  choose t ht using hex
  have htmem : ∀ i, t i ∈ Set.Ioo (a i) (b i) := fun i => (ht i).1
  have htzero : ∀ i, riemannZeta (1 / 2 + (t i : ℂ) * I) = 0 := fun i => (ht i).2
  have hpos : ∀ i, 0 < t i := fun i => lt_trans (h0 i) (htmem i).1
  have hle : ∀ i, t i ≤ 39.5 := fun i => le_trans (le_of_lt (htmem i).2) (hb i)
  refine six_le_N_of_six_zeros hpos hle (by norm_num) htzero ?_
  intro i j hij
  by_contra hne
  rcases hsep i j hne with h | h
  · have h1 := (htmem i).2
    have h2 := (htmem j).1
    rw [hij] at h1
    linarith
  · have h1 := (htmem j).2
    have h2 := (htmem i).1
    rw [hij] at h2
    linarith


/-- **The shape the final assembly wants.** The upper bound `N 39.5 ≤ 6` (Riemann–von Mangoldt at
`T = 39.5`) plus six ordinate windows pin the count down exactly: `N 39.5 = 6`. -/
theorem N_eq_six_of_six_windows (a b : Fin 6 → ℝ) (hup : N 39.5 ≤ 6)
    (h0 : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ 39.5)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hex : ∀ i, ∃ t ∈ Set.Ioo (a i) (b i), riemannZeta (1 / 2 + (t : ℂ) * I) = 0) :
    N 39.5 = 6 :=
  le_antisymm hup (six_le_N_of_six_windows a b h0 hb hsep hex)

#print axioms N_eq_six_of_six_windows

#print axioms six_le_N_of_six_zeros
#print axioms N_mono
#print axioms N_zero
#print axioms six_le_N_of_six_windows
#print axioms one_le_divisor_toNat
#print axioms meromorphicOn_riemannZeta

end HurwitzLower
