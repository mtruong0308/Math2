/-
# R6 / piece E — conjugation symmetry of ζ and the RvM pair-pairing

Swarm `smxic509i`, member m4, direction d2.

## What is proved here

1. `HurwitzConcrete.ZetaA_one` : `ZetaA 1 = riemannZeta` (piece A, re-derived as the linchpin;
   one line from `HurwitzZeta.hurwitzZeta_zero`).  m5/d1 owns the polished version.
2. `HurwitzConj.meromorphicOrderAt_conj_conj` and friends: for any `f : ℂ → ℂ`,
   `meromorphicOrderAt (conj ∘ f ∘ conj) x = meromorphicOrderAt f (conj x)`, hence for
   conjugation-equivariant `f`, `meromorphicOrderAt f (conj x) = meromorphicOrderAt f x`.
3. `HurwitzConj.divisor_riemannZeta_conj` : the divisor of ζ on the conjugation-invariant window
   `W` is conjugation-invariant.
4. `HurwitzConcrete.finsum_toNat_eq_real_add_two_upper` (pure combinatorics): for a finitely
   supported `d : ℂ → ℤ` with `d (conj z) = d z`,
   `∑ᶠ z, (d z).toNat = ∑ᶠ z, (if z.im = 0 then (d z).toNat else 0)
      + 2 * ∑ᶠ z, (if 0 < z.im then (d z).toNat else 0)`.
5. `HurwitzConcrete.Z_one_eq_Zreal_add_two_mul_N` : `Z 1 = Zreal + 2 * N (79/2)`, where `Zreal`
   is the real-axis part of the divisor sum and `N T` is the Riemann–von Mangoldt count
   (with multiplicity) of zeros with `0 < im ≤ T`.  `N (79/2)` is the single numerical
   hypothesis of the final theorem.
6. `HurwitzConcrete.Z_one_eq_18` : `Z 1 = 18` from `Zreal = 6` (pieces B/D) and `N (79/2) = 6`
   (Riemann–von Mangoldt at `T = 39.5`, OUT OF SCOPE for this run).

No `sorry`, no `admit`, no new `axiom`.

## Copied code

The blocks below are copied **verbatim** from `results/hurwitz_zeros_stability.lean`
(of swarm `smxggfi6k`), with the exact line numbers given at each copy site:
`W`, `isClosed_W`, `isBounded_W`, `isCompact_W` and the concreteness lemmas
`ZetaA`, `meromorphicAt_zetaA_ne`, `meromorphicAt_zetaA_one`, `meromorphicAt_zetaA`,
`meromorphicOn_zetaA`, `divisor_support_finite_zetaA`, `Z`, `Z_eq_sum_toNat`.

Compile: `lean m4_conj_pairing.lean` (≈ 25 s cold, ≈ 3 s warm).  See `report.md`.
-/
import Mathlib

open Complex
open scoped ComplexConjugate Topology

/-! ## Copied from `results/hurwitz_zeros_stability.lean`, lines 1335–1359 -/

namespace HurwitzZerosAudit

open Set

/-! ## 1. The window and the ladders of the certificate -/

/-- The window `W' = [-25/2, 5/2] × [-79/2, 79/2]` of the note, as a set of complex numbers. -/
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

end HurwitzZerosAudit

/-! ## Copied from `results/hurwitz_zeros_stability.lean`, lines 1762–1846 -/

namespace HurwitzConcrete

open HurwitzZeta HurwitzZerosAudit

/-- `ζ(·, a)` as a function of `s`, for a real parameter `a` in `[0,1]`. -/
noncomputable def ZetaA (a : ℝ) : ℂ → ℂ := fun s => hurwitzZeta (a : UnitAddCircle) s

/-- A function complex differentiable at a point of an open set is meromorphic there. -/
theorem meromorphicAt_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ f U) {s : ℂ} (hs : s ∈ U) : MeromorphicAt f s :=
  ((DifferentiableOn.analyticOnNhd hd hU) s hs).meromorphicAt

theorem meromorphicAt_zetaA_ne {a : ℝ} {s : ℂ} (hs : s ≠ 1) : MeromorphicAt (ZetaA a) s := by
  refine meromorphicAt_of_differentiableOn (U := {1}ᶜ) isClosed_singleton.isOpen_compl ?_ ?_
  · intro z hz
    exact (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle)
      (by simpa using hz)).differentiableWithinAt
  · simpa using hs

theorem meromorphicAt_zetaA_one (a : ℝ) : MeromorphicAt (ZetaA a) 1 := by
  have hgam : MeromorphicAt (fun s : ℂ => (s.Gammaℝ)⁻¹) 1 :=
    meromorphicAt_of_differentiableOn isOpen_univ
      (fun z _ => (Complex.differentiable_Gammaℝ_inv z).differentiableWithinAt) trivial
  have hinv : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹) 1 :=
    ((MeromorphicAt.id (x := (1 : ℂ))).sub (MeromorphicAt.const (1 : ℂ) 1)).inv
  have hmain : MeromorphicAt (fun s : ℂ => 1 / (s - 1) / s.Gammaℝ) 1 := by
    have hm : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹ * (s.Gammaℝ)⁻¹) 1 := hinv.mul hgam
    refine hm.congr ?_
    filter_upwards with z
    ring
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ => hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1) / s.Gammaℝ) Set.univ := by
    intro z _
    by_cases hz : z = 1
    · subst hz
      exact (HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div
        (a : UnitAddCircle)).differentiableWithinAt
    · have h1 : DifferentiableAt ℂ (fun s : ℂ => hurwitzZeta (a : UnitAddCircle) s) z :=
        HurwitzZeta.differentiableAt_hurwitzZeta _ hz
      have h2 : DifferentiableAt ℂ (fun s : ℂ => 1 / (s - 1) / s.Gammaℝ) z := by
        have hinv' : DifferentiableAt ℂ (fun s : ℂ => (s - 1)⁻¹) z :=
          (differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hz)
        have hg : DifferentiableAt ℂ (fun s : ℂ => (s.Gammaℝ)⁻¹) z :=
          Complex.differentiable_Gammaℝ_inv z
        have hm : DifferentiableAt ℂ (fun s : ℂ => (s - 1)⁻¹ * (s.Gammaℝ)⁻¹) z := hinv'.mul hg
        refine hm.congr_of_eventuallyEq ?_
        filter_upwards with s
        simp [div_eq_mul_inv]
      exact (h1.sub h2).differentiableWithinAt
  have hana : MeromorphicAt
      (fun s : ℂ => hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1) / s.Gammaℝ) 1 :=
    meromorphicAt_of_differentiableOn isOpen_univ hdiff trivial
  have hsum := hana.add hmain
  refine hsum.congr ?_
  filter_upwards with z
  simp only [Pi.add_apply, ZetaA]
  ring

/-- **`ζ(·, a)` is meromorphic at every point**, hence meromorphic on the window. -/
theorem meromorphicAt_zetaA (a : ℝ) (s : ℂ) : MeromorphicAt (ZetaA a) s := by
  by_cases hs : s = 1
  · subst hs; exact meromorphicAt_zetaA_one a
  · exact meromorphicAt_zetaA_ne hs

theorem meromorphicOn_zetaA (a : ℝ) : MeromorphicOn (ZetaA a) W :=
  fun s _ => meromorphicAt_zetaA a s

theorem divisor_support_finite_zetaA (a : ℝ) :
    (MeromorphicOn.divisor (ZetaA a) W).support.Finite :=
  (MeromorphicOn.divisor (ZetaA a) W).finiteSupport isCompact_W

/-- **The zero count, defined**: the number of zeros of `ζ(·, a)` in the window, with multiplicity.
`Int.toNat` is what makes this a count of zeros rather than of «zeros minus poles»: the simple pole
at `s = 1`, which lies in `W`, contributes `(-1).toNat = 0`. -/
noncomputable def Z (a : ℝ) : ℕ :=
  ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat

/-- `Z` as a finite sum over the (finite) support of the divisor. -/
theorem Z_eq_sum_toNat (a : ℝ) :
    Z a = ∑ z ∈ (divisor_support_finite_zetaA a).toFinset,
      (MeromorphicOn.divisor (ZetaA a) W z).toNat := by
  rw [Z]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  rw [Function.mem_support] at hz
  refine (Set.Finite.mem_toFinset (divisor_support_finite_zetaA a)).mpr ?_
  rw [Function.mem_support]
  intro h
  exact hz (by simp [h])


/-! ## Piece A, re-derived (m5/d1 owns the polished version): `ZetaA 1 = riemannZeta` -/

theorem ZetaA_one : ZetaA 1 = riemannZeta := by
  funext s
  have h : ((1 : ℝ) : UnitAddCircle) = 0 := by
    simpa using AddCircle.coe_period (p := (1 : ℝ))
  simp only [ZetaA, h, HurwitzZeta.hurwitzZeta_zero]

theorem meromorphicAt_riemannZeta (x : ℂ) : MeromorphicAt riemannZeta x := by
  have h := meromorphicAt_zetaA (a := 1) x
  rwa [ZetaA_one] at h

theorem meromorphicOn_riemannZeta : MeromorphicOn riemannZeta W :=
  fun _ _ => meromorphicAt_riemannZeta _

end HurwitzConcrete

/-! ## Conjugation symmetry: analyticity, meromorphy and order at a point -/

namespace HurwitzConj

open Complex Filter

/-- `conj ∘ f ∘ conj` is analytic at `x` when `f` is analytic at `conj x`.  The proof goes through
`differentiableAt_conj_conj_iff`: analyticity is a local differentiability statement, and
conjugation is only real differentiable, so it stays outside the derivative. -/
lemma analyticAt_conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f (conj x)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) x := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hf' : ∀ᶠ y in 𝓝 (conj x), DifferentiableAt ℂ f y := by
    rw [← Complex.analyticAt_iff_eventually_differentiableAt]; exact hf
  filter_upwards [Tendsto.eventually (continuous_conj.tendsto x) hf'] with w hw
  simpa [Function.comp_def] using differentiableAt_conj_conj_iff.mpr hw

lemma tendsto_conj_nhdsNE (x : ℂ) : Tendsto conj (𝓝[≠] x) (𝓝[≠] conj x) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(continuous_conj.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact fun h => hz ((starRingEnd ℂ).injective h)

lemma meromorphicAt_conj_conj {f : ℂ → ℂ} {x : ℂ}
    (h : MeromorphicAt (fun w => conj (f (conj w))) x) : MeromorphicAt f (conj x) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hn' : AnalyticAt ℂ (fun w => (w - x) ^ n • conj (f (conj w))) (conj (conj x)) := by
    simpa using hn
  have hc := analyticAt_conj_conj (x := conj x) (f := fun w => (w - x) ^ n • conj (f (conj w))) hn'
  refine hc.congr ?_
  filter_upwards with z
  simp only [smul_eq_mul, map_mul, map_pow, map_sub, conj_conj]

lemma meromorphicAt_conj_conj' {f : ℂ → ℂ} {x : ℂ} (h : MeromorphicAt f (conj x)) :
    MeromorphicAt (fun w => conj (f (conj w))) x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hc := analyticAt_conj_conj (x := x) (f := fun z => (z - conj x) ^ n • f z) hn
  refine hc.congr ?_
  filter_upwards with z
  simp only [smul_eq_mul, map_mul, map_pow, map_sub, conj_conj]

lemma meromorphicAt_conj_conj_iff {f : ℂ → ℂ} {x : ℂ} :
    MeromorphicAt (fun w => conj (f (conj w))) x ↔ MeromorphicAt f (conj x) :=
  ⟨meromorphicAt_conj_conj, meromorphicAt_conj_conj'⟩

/-- If `f` is meromorphic at `conj x` with order `n`, then `conj ∘ f ∘ conj` has order `n` at `x`. -/
lemma meromorphicOrderAt_conj_conj_of {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f (conj x)) {n : ℤ}
    (hn : meromorphicOrderAt f (conj x) = (n : WithTop ℤ)) :
    meromorphicOrderAt (fun w => conj (f (conj w))) x = (n : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphicAt_conj_conj' hf)]
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hn
  refine ⟨fun w => conj (g (conj w)), analyticAt_conj_conj hg_an, ?_, ?_⟩
  · simpa using hg_ne
  · have h1 : ∀ᶠ z in 𝓝[≠] x, f (conj z) = (conj z - conj x) ^ n • g (conj z) :=
      Tendsto.eventually (tendsto_conj_nhdsNE x) hg_eq
    filter_upwards [h1] with z hz
    simp only [hz, smul_eq_mul, map_mul, map_sub, map_zpow₀, conj_conj]

/-- **The order of `conj ∘ f ∘ conj` at `x` is the order of `f` at `conj x`.** -/
lemma meromorphicOrderAt_conj_conj {f : ℂ → ℂ} (x : ℂ) :
    meromorphicOrderAt (fun w => conj (f (conj w))) x = meromorphicOrderAt f (conj x) := by
  by_cases hf : MeromorphicAt f (conj x)
  · by_cases htop : meromorphicOrderAt f (conj x) = ⊤
    · rw [htop]
      rw [meromorphicOrderAt_eq_top_iff] at htop ⊢
      filter_upwards [Tendsto.eventually (tendsto_conj_nhdsNE x) htop] with w hw
      rw [hw, map_zero]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [meromorphicOrderAt_conj_conj_of hf hn.symm, hn]
  · have h0 : meromorphicOrderAt f (conj x) = 0 := meromorphicOrderAt_of_not_meromorphicAt hf
    have hF : ¬ MeromorphicAt (fun w => conj (f (conj w))) x :=
      fun h => hf (meromorphicAt_conj_conj h)
    rw [h0, meromorphicOrderAt_of_not_meromorphicAt hF]

/-- **The order of a conjugation-equivariant function at `x` and at `conj x` agree.** -/
lemma meromorphicOrderAt_conj {f : ℂ → ℂ} (hfc : ∀ z, f (conj z) = conj (f z)) (x : ℂ) :
    meromorphicOrderAt f (conj x) = meromorphicOrderAt f x := by
  have hfun : (fun w => conj (f (conj w))) = f := by
    funext w; rw [hfc w, conj_conj]
  rw [← meromorphicOrderAt_conj_conj (f := f) x, hfun]

end HurwitzConj

/-! ## The divisor of ζ on the window is conjugation-invariant -/

namespace HurwitzConcrete

open HurwitzZerosAudit

/-- The window `W = [-25/2,5/2] × [-79/2,79/2]` is invariant under conjugation. -/
theorem conj_mem_W_iff (z : ℂ) : conj z ∈ W ↔ z ∈ W := by
  simp only [W, Set.mem_ofPred_eq, Set.mem_Icc, Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩

/-- The order of `ζ` at `z` and at `conj z` agree. -/
theorem meromorphicOrderAt_riemannZeta_conj (z : ℂ) :
    meromorphicOrderAt riemannZeta (conj z) = meromorphicOrderAt riemannZeta z :=
  HurwitzConj.meromorphicOrderAt_conj (fun w => riemannZeta_conj w) z

/-- **The divisor of `ζ` on the window is conjugation-invariant.** -/
theorem divisor_riemannZeta_conj (z : ℂ) :
    MeromorphicOn.divisor riemannZeta W (conj z) = MeromorphicOn.divisor riemannZeta W z := by
  by_cases h : z ∈ W
  · have hc : conj z ∈ W := (conj_mem_W_iff z).mpr h
    rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta hc,
      MeromorphicOn.divisor_apply meromorphicOn_riemannZeta h, meromorphicOrderAt_riemannZeta_conj]
  · have hc : conj z ∉ W := fun hh => h ((conj_mem_W_iff z).mp hh)
    rw [MeromorphicOn.divisor_def, MeromorphicOn.divisor_def]
    simp [h, hc]

theorem divisor_support_finite_riemannZeta :
    (MeromorphicOn.divisor riemannZeta W).support.Finite :=
  (MeromorphicOn.divisor riemannZeta W).finiteSupport isCompact_W

/-- The zero set of `ζ` is conjugation-invariant (zeros come in conjugate pairs). -/
theorem riemannZeta_zero_conj_iff (z : ℂ) : riemannZeta (conj z) = 0 ↔ riemannZeta z = 0 := by
  rw [riemannZeta_conj, map_eq_zero]

/-- A zero and its mirror image have the same multiplicity. -/
theorem toNat_divisor_conj (z : ℂ) :
    (MeromorphicOn.divisor riemannZeta W (conj z)).toNat
      = (MeromorphicOn.divisor riemannZeta W z).toNat := by
  rw [divisor_riemannZeta_conj]

/-! ## The pairing lemma: real part plus twice the upper half plane -/

/-- **Pairing lemma, `Finset` form.**  For a conjugation-invariant `g : ℂ → ℕ` on a
conjugation-invariant finite set `S`, the sum is the real-axis part plus twice the upper half
plane: the lower half plane is the mirror image of the upper one. -/
theorem finset_sum_eq_real_add_two_upper {g : ℂ → ℕ} (hg : ∀ z, g (conj z) = g z) (S : Finset ℂ)
    (hS : ∀ z ∈ S, conj z ∈ S) :
    ∑ z ∈ S, g z
      = ∑ z ∈ S, (if z.im = 0 then g z else 0) + 2 * ∑ z ∈ S, (if 0 < z.im then g z else 0) := by
  have hsplit : ∀ z ∈ S, g z = (if 0 < z.im then g z else 0) + (if z.im = 0 then g z else 0)
      + (if z.im < 0 then g z else 0) := by
    intro z _
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [if_neg (by linarith), if_neg (ne_of_lt h), if_pos h]; ring
    · rw [if_neg (by linarith), if_pos h, if_neg (by linarith)]; ring
    · rw [if_pos h, if_neg (ne_of_gt h), if_neg (by linarith)]; ring
  have hlow : ∑ z ∈ S, (if z.im < 0 then g z else 0)
      = ∑ z ∈ S, (if 0 < z.im then g z else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have himage : S.filter (fun z => 0 < z.im) = (S.filter (fun z => z.im < 0)).image conj := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hzS, hz⟩
        exact ⟨conj z, ⟨hS z hzS, by simpa using hz⟩, conj_conj z⟩
      · rintro ⟨a, ⟨haS, ha⟩, rfl⟩
        exact ⟨hS a haS, by simpa using ha⟩
    rw [himage, Finset.sum_image]
    · exact Finset.sum_congr rfl fun z _ => (hg z).symm
    · intro x _ y _ hxy
      exact (starRingEnd ℂ).injective hxy
  calc ∑ z ∈ S, g z
      = ∑ z ∈ S, ((if 0 < z.im then g z else 0) + (if z.im = 0 then g z else 0)
          + (if z.im < 0 then g z else 0)) := Finset.sum_congr rfl hsplit
    _ = ∑ z ∈ S, (if 0 < z.im then g z else 0) + ∑ z ∈ S, (if z.im = 0 then g z else 0)
          + ∑ z ∈ S, (if z.im < 0 then g z else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ z ∈ S, (if z.im = 0 then g z else 0)
          + 2 * ∑ z ∈ S, (if 0 < z.im then g z else 0) := by
        rw [hlow]; ring

/-- **Pairing lemma, `finsum` form.**  For a finitely supported conjugation-invariant
`d : ℂ → ℤ`, the multiplicity sum of its positive parts splits as the real-axis part plus twice
the upper half plane. -/
theorem finsum_toNat_eq_real_add_two_upper (d : ℂ → ℤ) (hd : ∀ z, d (conj z) = d z)
    (hfin : d.support.Finite) :
    ∑ᶠ z, (d z).toNat
      = ∑ᶠ z, (if z.im = 0 then (d z).toNat else 0)
        + 2 * ∑ᶠ z, (if 0 < z.im then (d z).toNat else 0) := by
  have hS : ∀ z ∈ hfin.toFinset, conj z ∈ hfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hz ⊢
    rwa [hd]
  have hsupp1 : Function.support (fun z => (d z).toNat) ⊆ (hfin.toFinset : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    rw [hfin.coe_toFinset, Function.mem_support]
    exact fun h => hz (by simp [h])
  have hsupp2 : Function.support (fun z => if z.im = 0 then (d z).toNat else 0)
      ⊆ (hfin.toFinset : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    rw [hfin.coe_toFinset, Function.mem_support]
    intro h0
    by_cases h : z.im = 0
    · exact hz (by simp [h, h0])
    · exact hz (by simp [h])
  have hsupp3 : Function.support (fun z => if 0 < z.im then (d z).toNat else 0)
      ⊆ (hfin.toFinset : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    rw [hfin.coe_toFinset, Function.mem_support]
    intro h0
    by_cases h : 0 < z.im
    · exact hz (by simp [h, h0])
    · exact hz (by simp [h])
  have hgd : ∀ z : ℂ, (fun w => (d w).toNat) (conj z) = (fun w => (d w).toNat) z := by
    intro z
    simp only [hd]
  have key := finset_sum_eq_real_add_two_upper (g := fun w => (d w).toNat) hgd hfin.toFinset hS
  rw [finsum_eq_sum_of_support_subset (fun z => (d z).toNat) hsupp1,
    finsum_eq_sum_of_support_subset (fun z => if z.im = 0 then (d z).toNat else 0) hsupp2,
    finsum_eq_sum_of_support_subset (fun z => if 0 < z.im then (d z).toNat else 0) hsupp3, key]

end HurwitzConcrete

/-! ## The reduction `Z 1 = Zreal + 2 * N (79/2)`, and the final assembly -/

namespace HurwitzConcrete

open HurwitzZerosAudit

/-- `Z 1` is the divisor sum of `ζ` over the window (this is where piece A is consumed). -/
theorem Z_one_eq_divisor_sum :
    Z 1 = ∑ᶠ z, (MeromorphicOn.divisor riemannZeta W z).toNat := by
  rw [Z]
  simp only [ZetaA_one]

/-- The **real-axis part** of the divisor sum of `ζ` on the window.  Pieces B/D supply
`Zreal = 6` (the zeros `-2, -4, …, -12`, each simple); this file never assumes anything about it. -/
noncomputable def Zreal : ℕ :=
  ∑ᶠ z, (if z.im = 0 then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)

/-- **The Riemann–von Mangoldt count at height `T`, with multiplicity**: the number of zeros of `ζ`
in the upper half plane with `0 < im ≤ T`, counted with multiplicity.  `N (79/2)` is the
`N(39.5)` of Riemann–von Mangoldt; the final theorem takes `N (79/2) = 6` as its only numerical
hypothesis. -/
noncomputable def N (T : ℝ) : ℕ :=
  ∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)

/-- A point where the divisor of `ζ` on `W` is nonzero lies in `W`, so its height is `≤ 79/2`. -/
theorem im_le_of_divisor_ne_zero {z : ℂ}
    (hz : MeromorphicOn.divisor riemannZeta W z ≠ 0) : z.im ≤ 79 / 2 := by
  have hzW : z ∈ W := by
    by_contra h
    exact hz (by rw [MeromorphicOn.divisor_def]; simp [h])
  exact hzW.2.2

/-- **The RvM bridge.**  `Z 1` splits into the real-axis part plus twice the upper half plane: the
zeros below the real axis are the mirror images of those above it, and mirror images carry the same
multiplicity. -/
theorem Z_one_eq_Zreal_add_two_mul_N : Z 1 = Zreal + 2 * N (79 / 2) := by
  have hd : ∀ z : ℂ, MeromorphicOn.divisor riemannZeta W (conj z)
      = MeromorphicOn.divisor riemannZeta W z := divisor_riemannZeta_conj
  have hupper : (∑ᶠ z, (if 0 < z.im ∧ z.im ≤ 79 / 2 then
        (MeromorphicOn.divisor riemannZeta W z).toNat else 0))
      = ∑ᶠ z, (if 0 < z.im then (MeromorphicOn.divisor riemannZeta W z).toNat else 0) := by
    refine finsum_congr fun z => ?_
    by_cases h0 : MeromorphicOn.divisor riemannZeta W z = 0
    · rw [h0]; simp
    · have hle := im_le_of_divisor_ne_zero h0
      simp [hle]
  rw [Z_one_eq_divisor_sum, Zreal, N,
    finsum_toNat_eq_real_add_two_upper (MeromorphicOn.divisor riemannZeta W) hd
      divisor_support_finite_riemannZeta,
    hupper]

/-- **`Z 1 = 18`**, with the real-axis count and Riemann–von Mangoldt at `T = 39.5` as the only
remaining inputs.  `hZreal : Zreal = 6` is what pieces B/D prove (the six simple trivial zeros
`-2, -4, …, -12`); `hRvM : N (79/2) = 6` is Riemann–von Mangoldt at `T = 39.5`, which is OUT OF
SCOPE for this run.  Both are equalities of `Nat`s defined above. -/
theorem Z_one_eq_18 (hZreal : Zreal = 6) (hRvM : N (79 / 2) = 6) : Z 1 = 18 := by
  rw [Z_one_eq_Zreal_add_two_mul_N, hZreal, hRvM]

/-- The same theorem with Riemann–von Mangoldt stated at `T = 39.5 = 79/2` verbatim. -/
theorem Z_one_eq_18' (hZreal : Zreal = 6) (hRvM : N 39.5 = 6) : Z 1 = 18 := by
  refine Z_one_eq_18 hZreal ?_
  rwa [show (79 : ℝ) / 2 = 39.5 by norm_num]

/-- The hypothesis `hRvM` is *literally* Riemann–von Mangoldt at `T = 39.5`: the zeros of `ζ` with
`0 < im ≤ 39.5`, counted with multiplicity. -/
theorem N_eq_N_thirtyNine_five : N (79 / 2) = N 39.5 := by
  norm_num


/-- The six trivial zeros of ζ inside the window `W = [-25/2,5/2] × [-79/2,79/2]`. -/
noncomputable def trivialZeros : Finset ℂ := {-2, -4, -6, -8, -10, -12}

/-- **`Zreal = 6` from the trivial-zero data.**  `hsupp` says the real-axis part of the divisor sum
is supported on `{-2,-4,-6,-8,-10,-12}` (no real zeros of ζ in `W` besides the trivial ones, and the
pole at `s = 1` contributes `(-1).toNat = 0`), and `hone` says each of them is a simple zero.  This is
exactly what pieces B/D produce; everything left here is `Finset` bookkeeping over six explicit
points. -/
theorem Zreal_eq_six_of
    (hsupp : ∀ z : ℂ, z.im = 0 → (MeromorphicOn.divisor riemannZeta W z).toNat ≠ 0 →
      z ∈ trivialZeros)
    (hone : ∀ z ∈ trivialZeros, MeromorphicOn.divisor riemannZeta W z = 1) :
    Zreal = 6 := by
  have hsub : Function.support (fun z : ℂ =>
      if z.im = 0 then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)
      ⊆ (trivialZeros : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    by_cases h : z.im = 0
    · exact hsupp z h (by simpa [h] using hz)
    · exfalso
      exact hz (by simp [h])
  rw [Zreal, finsum_eq_sum_of_support_subset _ hsub]
  have hval : ∀ z ∈ trivialZeros,
      (if z.im = 0 then (MeromorphicOn.divisor riemannZeta W z).toNat else 0) = 1 := by
    intro z hz
    rw [hone z hz]
    have hz0 : z.im = 0 := by
      simp only [trivialZeros, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rw [if_pos hz0]
    norm_num
  rw [Finset.sum_congr rfl hval]
  simp [trivialZeros]


/-- **The assembly point.**  `Z 1 = 18` from Riemann–von Mangoldt at `T = 39.5` together with the
trivial-zero data of pieces B/D (`hsupp`, `hone`); nothing else. -/
theorem Z_one_eq_18_of_trivial
    (hsupp : ∀ z : ℂ, z.im = 0 → (MeromorphicOn.divisor riemannZeta W z).toNat ≠ 0 →
      z ∈ trivialZeros)
    (hone : ∀ z ∈ trivialZeros, MeromorphicOn.divisor riemannZeta W z = 1)
    (hRvM : N 39.5 = 6) : Z 1 = 18 :=
  Z_one_eq_18' (Zreal_eq_six_of hsupp hone) hRvM

end HurwitzConcrete

/-! ## Axiom audit -/

#print axioms HurwitzConcrete.ZetaA_one
#print axioms HurwitzConj.meromorphicOrderAt_conj_conj
#print axioms HurwitzConj.meromorphicOrderAt_conj
#print axioms HurwitzConcrete.divisor_riemannZeta_conj
#print axioms HurwitzConcrete.riemannZeta_zero_conj_iff
#print axioms HurwitzConcrete.toNat_divisor_conj
#print axioms HurwitzConcrete.finset_sum_eq_real_add_two_upper
#print axioms HurwitzConcrete.finsum_toNat_eq_real_add_two_upper
#print axioms HurwitzConcrete.Z_one_eq_divisor_sum
#print axioms HurwitzConcrete.Z_one_eq_Zreal_add_two_mul_N
#print axioms HurwitzConcrete.Z_one_eq_18
#print axioms HurwitzConcrete.Z_one_eq_18'
#print axioms HurwitzConcrete.N_eq_N_thirtyNine_five
#print axioms HurwitzConcrete.Zreal_eq_six_of
#print axioms HurwitzConcrete.Z_one_eq_18_of_trivial
