/-
  `Z 1 = 18` from Riemann–von Mangoldt alone.

  This file is the assembly. It concatenates four verified developments and adds the transport layer
  between them:

  * `.ultramath/smxic509i/m4/m4_conj_pairing.lean` — conjugation pairing,
    `Z_one_eq_Zreal_add_two_mul_N : Z 1 = Zreal + 2 * N (79/2)`, and `Z_one_eq_18'`.
  * `.ultramath/smxic509i/m1/trivial_zeros_orders.lean` — every zero of ζ with `Re ≤ 0` is `-2k`
    for some `k ≥ 1`, and the divisor at `-2(k+1)` is `1`.
  * `.ultramath/smxicy92b/m3/zeta_sign.lean` — `h01`: ζ has no zeros on `(0,1)`.
  * `.ultramath/smxic509i/m3/decomposition.lean` — a positive order forces the value to vanish.

  The new content, at the end, is `hsupp_trivial` and `hone_trivial` for `Zreal_eq_six_of`, and the
  two consequences:

      theorem Zreal_eq_six : Zreal = 6
      theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18

  **`N 39.5 = 6` is the only numerical hypothesis of the whole development.**

  Two naming hazards were the whole difficulty of the assembly, and they are recorded in
  `results/hurwitz_zeros_namespace_map.md`: `HurwitzConcrete` has no `W` of its own (it opens
  `HurwitzZerosAudit`), and there are two `meromorphicOn_riemannZeta_W` lemmas, one per window.
  Writing `HurwitzZerosAudit.W` explicitly and using `HurwitzConcrete.meromorphicOn_riemannZeta`
  removes both.

  `lean results/hurwitz_zeros_zeta18.lean` -- exit 0, no `sorry`, no `admit`, no `axiom`; every
  `#print axioms` reads [propext, Classical.choice, Quot.sound].
-/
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


/-
# The trivial zeros of `ζ` are **simple** (multiplicity one)

Swarm `smxic509i`, member `m1`, direction `d4` — piece **B** of
`Z 1 = 18`: the multiplicities of the trivial zeros `-2, -4, …, -12`.

The zero *set* `{-2, -4, -6, -8, -10, -12}` is a separate piece (direction `d1`).  Counting the
zeros inside the window with multiplicity, however, needs more: `Z` sums
`(MeromorphicOn.divisor ζ W z).toNat`, and for that sum to equal `6` on the trivial zeros each of
them must have order **exactly** `1`.  This file proves that:

* `meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one (n : ℕ)` :
  `meromorphicOrderAt riemannZeta (-2 * (n + 1)) = 1`  (all `n`, not just those in the window);
* `riemannZeta_neg_two_mul_nat_add_one` (Mathlib) gives `ζ (-2 * (n+1)) = 0`, so each of these is
  a zero of order exactly one;
* consequently the divisor of `ζ` on the window `W` takes the value `1` at `-2, -4, …, -12`, and
  the trivial part of the count is `6`
  (`divisor_riemannZeta_trivialZero`, `sum_toNat_divisor_trivialZeros_eq_six`).

Everything is reduced to the functional equation `riemannZeta_one_sub`:

  `ζ(σ) = 2 * (2π) ^ (-(1 - σ)) * Γ (1 - σ) * cos (π (1 - σ) / 2) * ζ (1 - σ)`

valid for `Re σ < 0`.  There `(2π)^(-(1-σ))`, `Γ (1-σ)` and `ζ (1-σ)` are analytic and non-zero
at `σ`, while `cos (π (1-σ)/2)` has a *simple* zero exactly at the points `σ = -2, -4, -6, …`
(`π(1-σ)/2` is then an odd multiple of `π/2`, where the derivative `-sin` is `±1 ≠ 0`).  Hence the
order of `ζ` there is `1`.

No `sorry`, no `admit`, no new `axiom`.
-/

open Complex Filter Topology Set

namespace ZetaTrivialZeros

/-! ## 0. Elementary facts -/

lemma two_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero two_ne_zero hp

/-- `(2π)^(-(1-σ))` is never zero. -/
lemma two_pi_cpow_ne_zero (σ : ℂ) : (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne_zero)

/-! ## 1. Analyticity of the three non-vanishing factors, near `↑x` with `x < 0` -/

lemma cpow_analytic (x : ℝ) :
    AnalyticAt ℂ (fun σ : ℂ => (2 * (Real.pi : ℂ)) ^ (-(1 - σ))) ((x : ℝ) : ℂ) := by
  have hfun : (fun σ : ℂ => (2 * (Real.pi : ℂ)) ^ (-(1 - σ)))
      = fun σ : ℂ => cexp (log (2 * (Real.pi : ℂ)) * (-(1 - σ))) := by
    funext σ
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero]
  rw [hfun]
  fun_prop

/-- The set of points with negative real part is a neighbourhood of `↑x` when `x < 0`. -/
lemma eventually_re_neg {x : ℝ} (hx : x < 0) :
    ∀ᶠ σ : ℂ in 𝓝 ((x : ℝ) : ℂ), σ.re < 0 :=
  IsOpen.mem_nhds (isOpen_lt continuous_re continuous_const) (by simpa using hx)

lemma gamma_analytic (x : ℝ) (hx : x < 0) :
    AnalyticAt ℂ (fun σ : ℂ => Gamma (1 - σ)) ((x : ℝ) : ℂ) := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_re_neg hx] with σ hσ
  have hcond : ∀ m : ℕ, (1 - σ : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hr : (1 - σ).re = 1 - σ.re := by simp
    have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
    linarith
  exact (Complex.differentiableAt_Gamma (1 - σ) hcond).comp σ (by fun_prop)

lemma gamma_ne_zero_of_re_neg {σ : ℂ} (hσ : σ.re < 0) : Gamma (1 - σ) ≠ 0 := by
  refine Complex.Gamma_ne_zero ?_
  intro m h
  have hr : (1 - σ).re = 1 - σ.re := by simp
  have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
  linarith

lemma zeta_analytic (x : ℝ) (hx : x < 0) :
    AnalyticAt ℂ (fun σ : ℂ => riemannZeta (1 - σ)) ((x : ℝ) : ℂ) := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_re_neg hx] with σ hσ
  have hne : (1 - σ : ℂ) ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  exact (differentiableAt_riemannZeta hne).comp σ (by fun_prop)

lemma zeta_ne_zero_of_re_neg {σ : ℂ} (hσ : σ.re < 0) : riemannZeta (1 - σ) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_lt_re ?_
  have hr : (1 - σ).re = 1 - σ.re := by simp
  linarith

/-! ## 2. `cos (π (1 - σ) / 2)` has a simple zero at `σ = -2, -4, -6, …` -/

lemma gamma_ne_zero_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) : Gamma (1 - σ) ≠ 0 := by
  refine Complex.Gamma_ne_zero ?_
  intro m h
  have hr : (1 - σ).re = 1 - σ.re := by simp
  have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
  linarith

lemma zeta_ne_zero_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) : riemannZeta (1 - σ) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  have hr : (1 - σ).re = 1 - σ.re := by simp
  linarith

/-- At `x = -2 (k+1)` the point `π (1-x)/2` is the odd multiple `(2k+3) π / 2` of `π/2`. -/
lemma pi_one_sub_div_two (k : ℕ) :
    (Real.pi : ℂ) * (1 - (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ)) / 2
      = (2 * (k : ℤ) + 3 : ℤ) * (Real.pi : ℂ) / 2 := by
  push_cast
  ring

/-- **`cos (π (1 - σ)/2)` has a simple zero at `σ = -2 (k+1)`.** -/
theorem meromorphicOrderAt_cos_neg_even (k : ℕ) :
    meromorphicOrderAt (fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2))
      (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
  set x : ℝ := -2 * ((k : ℝ) + 1) with hxdef
  set θ : ℂ := (Real.pi : ℂ) * (1 - ((x : ℝ) : ℂ)) / 2 with hθdef
  have hstep : meromorphicOrderAt (fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2)) ((x : ℝ) : ℂ)
      = meromorphicOrderAt (fun z : ℂ => cos z) θ := by
    have hg : AnalyticAt ℂ (fun σ : ℂ => (Real.pi : ℂ) * (1 - σ) / 2) ((x : ℝ) : ℂ) := by
      fun_prop
    have hg' : deriv (fun σ : ℂ => (Real.pi : ℂ) * (1 - σ) / 2) ((x : ℝ) : ℂ) ≠ 0 := by
      have h1 : HasDerivAt (fun σ : ℂ => (1 - σ)) (-1) ((x : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id ((x : ℝ) : ℂ)).const_sub (1 : ℂ)
      have h2 : HasDerivAt (fun σ : ℂ => (Real.pi : ℂ) * (1 - σ) / 2)
          ((Real.pi : ℂ) * (-1) / 2) ((x : ℝ) : ℂ) := by
        have := h1.const_mul ((Real.pi : ℂ) / 2)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      rw [h2.deriv]
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero hp (by norm_num)) two_ne_zero
    exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := fun z : ℂ => cos z) hg hg'
  rw [hstep]
  have hθ : θ = (2 * (k : ℤ) + 3 : ℤ) * (Real.pi : ℂ) / 2 := by
    rw [hθdef, hxdef]
    exact pi_one_sub_div_two k
  have hcos0 : cos θ = 0 := by
    rw [hθ, Complex.cos_eq_zero_iff]
    exact ⟨(k : ℤ) + 1, by push_cast; ring⟩
  have hderiv : deriv (fun z : ℂ => cos z) θ ≠ 0 := by
    have hd : deriv (fun z : ℂ => cos z) θ = -sin θ := Complex.deriv_cos
    rw [hd]
    intro h
    have hsin : sin θ = 0 := by simpa using h
    have hsq := Complex.sin_sq_add_cos_sq θ
    rw [hsin, hcos0] at hsq
    norm_num at hsq
  have hana : analyticOrderAt (fun z : ℂ => cos z) θ = 1 :=
    AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop) hcos0 hderiv
  rw [AnalyticAt.meromorphicOrderAt_eq (by fun_prop : AnalyticAt ℂ (fun z : ℂ => cos z) θ), hana]
  simp

/-! ## 3. The functional equation in the shape used below -/

/-- For `Re σ ≤ 0`, `σ ≠ 0`, the functional equation reads
`ζ(σ) = 2 (2π)^{-(1-σ)} Γ(1-σ) cos (π(1-σ)/2) ζ(1-σ)`. -/
theorem riemannZeta_eq_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) (h0 : σ ≠ 0) :
    riemannZeta σ = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
      * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ) := by
  have h1 : ∀ m : ℕ, (1 - σ : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have hr : (1 - σ).re = 1 - σ.re := by simp
    have h2 : (1 - σ).re = -((m : ℝ)) := by rw [h]; simp
    linarith
  have h2 : (1 - σ : ℂ) ≠ 1 := by
    intro h
    exact h0 (by linear_combination -h)
  simpa using riemannZeta_one_sub h1 h2

/-- For `Re σ < 0` the functional equation reads
`ζ(σ) = 2 (2π)^{-(1-σ)} Γ(1-σ) cos (π(1-σ)/2) ζ(1-σ)`. -/
theorem riemannZeta_eq_of_re_neg {σ : ℂ} (hσ : σ.re < 0) :
    riemannZeta σ = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
      * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ) := by
  have h0 : σ ≠ 0 := by
    intro h
    rw [h] at hσ
    simp at hσ
  exact riemannZeta_eq_of_re_nonpos hσ.le h0

theorem eventually_riemannZeta_eq {x : ℝ} (hx : x < 0) :
    ∀ᶠ σ : ℂ in 𝓝[≠] ((x : ℝ) : ℂ),
      riemannZeta σ = 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
        * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ) := by
  filter_upwards [nhdsWithin_le_nhds (eventually_re_neg hx)] with σ hσ
  exact riemannZeta_eq_of_re_neg hσ

/-! ## 4. The main theorem: the order of `ζ` at `-2 (k+1)` is `1` -/

theorem meromorphicOrderAt_riemannZeta_neg_even (k : ℕ) :
    meromorphicOrderAt riemannZeta (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
  set x : ℝ := -2 * ((k : ℝ) + 1) with hxdef
  have hx : x < 0 := by
    rw [hxdef]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  -- replace `ζ` by the right-hand side of the functional equation
  have hcongr : meromorphicOrderAt riemannZeta ((x : ℝ) : ℂ)
      = meromorphicOrderAt (fun σ : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
          * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ)) ((x : ℝ) : ℂ) :=
    meromorphicOrderAt_congr (eventually_riemannZeta_eq hx)
  rw [hcongr]
  -- collect the three analytic non-vanishing factors into one
  have hreassoc : ∀ᶠ σ : ℂ in 𝓝[≠] ((x : ℝ) : ℂ),
      (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * Gamma (1 - σ)
          * cos ((Real.pi : ℂ) * (1 - σ) / 2) * riemannZeta (1 - σ))
        = 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * (Gamma (1 - σ) * riemannZeta (1 - σ)))
          * cos ((Real.pi : ℂ) * (1 - σ) / 2) := by
    filter_upwards with σ
    ring
  rw [meromorphicOrderAt_congr hreassoc]
  have hG : AnalyticAt ℂ
      (fun σ : ℂ => 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ)) * (Gamma (1 - σ) * riemannZeta (1 - σ))))
      ((x : ℝ) : ℂ) :=
    (analyticAt_const (v := (2 : ℂ))).mul
      ((cpow_analytic x).mul ((gamma_analytic x hx).mul (zeta_analytic x hx)))
  have hGne : 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - ((x : ℝ) : ℂ)))
      * (Gamma (1 - ((x : ℝ) : ℂ)) * riemannZeta (1 - ((x : ℝ) : ℂ)))) ≠ 0 := by
    refine mul_ne_zero two_ne_zero (mul_ne_zero (two_pi_cpow_ne_zero _) (mul_ne_zero ?_ ?_))
    · exact gamma_ne_zero_of_re_neg (σ := ((x : ℝ) : ℂ)) (by simpa using hx)
    · exact zeta_ne_zero_of_re_neg (σ := ((x : ℝ) : ℂ)) (by simpa using hx)
  have hmul : meromorphicOrderAt
      (fun σ : ℂ => 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ))
        * (Gamma (1 - σ) * riemannZeta (1 - σ))) * cos ((Real.pi : ℂ) * (1 - σ) / 2))
      ((x : ℝ) : ℂ) = meromorphicOrderAt (fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2)) ((x : ℝ) : ℂ) :=
    meromorphicOrderAt_mul_of_ne_zero
      (g := fun σ : ℂ => 2 * ((2 * (Real.pi : ℂ)) ^ (-(1 - σ))
        * (Gamma (1 - σ) * riemannZeta (1 - σ))))
      (f := fun σ : ℂ => cos ((Real.pi : ℂ) * (1 - σ) / 2)) hG hGne
  rw [hmul]
  have hcos := meromorphicOrderAt_cos_neg_even k
  rw [← hxdef] at hcos
  exact hcos

/-- Restatement in the form of Mathlib's `riemannZeta_neg_two_mul_nat_add_one`. -/
theorem meromorphicOrderAt_riemannZeta_neg_two_mul_nat_add_one (n : ℕ) :
    meromorphicOrderAt riemannZeta (-2 * (n + 1)) = 1 := by
  have harg : (-2 * (n + 1) : ℂ) = (((-2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  exact meromorphicOrderAt_riemannZeta_neg_even n


/-! ## 4'. Every zero in the left half-plane is a trivial zero

This is the `Re σ < 0` half of "the trivial zeros are the only zeros off the critical strip",
proved from the same functional equation: for `Re σ < 0` the factors `2`, `(2π)^{-(1-σ)}`, `Γ(1-σ)`
and `ζ(1-σ)` are all analytic and non-zero, so `ζ(σ) = 0` exactly where `cos (π(1-σ)/2) = 0`, i.e.
exactly at the negative even integers. -/

theorem cos_pi_one_sub_div_two_eq_zero_iff (σ : ℂ) :
    cos ((Real.pi : ℂ) * (1 - σ) / 2) = 0 ↔ ∃ k : ℤ, σ = -2 * k := by
  rw [Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 : (1 - σ) = (2 * (k : ℂ) + 1) := by
      field_simp at hk
      exact hk
    linear_combination -h1
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- **Zeros in the left half-plane are exactly the negative even integers.** -/
theorem riemannZeta_eq_zero_iff_of_re_neg {σ : ℂ} (hσ : σ.re < 0) :
    riemannZeta σ = 0 ↔ ∃ k : ℤ, σ = -2 * k := by
  rw [riemannZeta_eq_of_re_neg hσ]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hA := two_pi_cpow_ne_zero σ
  have hΓ := gamma_ne_zero_of_re_neg hσ
  have hζ := zeta_ne_zero_of_re_neg hσ
  have hcos_iff := cos_pi_one_sub_div_two_eq_zero_iff σ
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · exact absurd h hA
        · exact absurd h hΓ
      · exact hcos_iff.mp h
    · exact absurd h hζ
  · rintro ⟨k, rfl⟩
    rw [hcos_iff.mpr ⟨k, rfl⟩]
    ring

/-- **All zeros in the closed left half-plane are the trivial zeros `-2, -4, -6, …`**, and
conversely. -/
theorem riemannZeta_eq_zero_iff_of_re_nonpos {σ : ℂ} (hσ : σ.re ≤ 0) :
    riemannZeta σ = 0 ↔ ∃ k : ℤ, 1 ≤ k ∧ σ = -2 * k := by
  rcases eq_or_ne σ 0 with h0 | h0
  · subst h0
    rw [riemannZeta_zero]
    constructor
    · intro hc
      norm_num at hc
    · rintro ⟨k, hk1, hk⟩
      have hk0 : (k : ℂ) = 0 := by
        rcases mul_eq_zero.mp hk.symm with h | h
        · norm_num at h
        · exact h
      have hkz : k = 0 := by exact_mod_cast hk0
      omega
  · rw [riemannZeta_eq_of_re_nonpos hσ h0]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hA := two_pi_cpow_ne_zero σ
    have hΓ := gamma_ne_zero_of_re_nonpos hσ
    have hζ := zeta_ne_zero_of_re_nonpos hσ
    have hcos_iff := cos_pi_one_sub_div_two_eq_zero_iff σ
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact absurd h h2
            · exact absurd h hA
          · exact absurd h hΓ
        · obtain ⟨k, hk⟩ := hcos_iff.mp h
          refine ⟨k, ?_, hk⟩
          have hkre : (-2 * (k : ℂ)).re = -2 * (k : ℝ) := by
            simp
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
            rw [hk, hkre] at hσ
            linarith
          have hkz : k ≠ 0 := by
            intro hh
            apply h0
            rw [hk, hh]
            norm_num
          have : (0 : ℤ) ≤ k := by exact_mod_cast hk0
          omega
      · exact absurd h hζ
    · rintro ⟨k, hk1, hk⟩
      rw [show cos ((Real.pi : ℂ) * (1 - σ) / 2) = 0 from hcos_iff.mpr ⟨k, hk⟩]
      ring

/-! ## 5. `ζ` is meromorphic at `1`, hence on the window `W` -/

lemma analyticAt_gamma_div_two (x : ℂ) (hx : 0 < x.re) :
    AnalyticAt ℂ (fun s : ℂ => Gamma (s / 2)) x := by
  rw [analyticAt_iff_eventually_differentiableAt]
  have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 x :=
    IsOpen.mem_nhds (isOpen_lt continuous_const continuous_re) hx
  filter_upwards [hmem] with z hz
  have hcond : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
    intro m h
    have hr : (z / 2).re = z.re / 2 := by simp
    have h2 : (z / 2).re = -((m : ℝ)) := by rw [h]; simp
    linarith
  exact (Complex.differentiableAt_Gamma (z / 2) hcond).comp z (by fun_prop)

lemma analyticAt_pi_cpow (x : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfun : (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      = fun s : ℂ => cexp (log (Real.pi : ℂ) * (-s / 2)) := by
    funext s
    rw [Complex.cpow_def_of_ne_zero hπ]
  rw [hfun]
  fun_prop

/-- `1 / (1 - s)` is meromorphic at `1`. -/
lemma meromorphicAt_one_div_one_sub : MeromorphicAt (fun s : ℂ => 1 / (1 - s)) 1 := by
  have h : AnalyticAt ℂ (fun s : ℂ => 1 - s) 1 := by fun_prop
  have h2 : MeromorphicAt (fun s : ℂ => (1 - s)⁻¹) 1 := h.meromorphicAt.inv
  have heq : (fun s : ℂ => (1 - s)⁻¹) = (fun s : ℂ => 1 / (1 - s)) := by
    funext s
    rw [one_div]
  rwa [heq] at h2

/-- **`ζ` is meromorphic at its pole `s = 1`.** Uses the representation
`ζ(s) = (Λ₀(s) - 1/s - 1/(1-s)) / (π^{-s/2} Γ(s/2))`, in which only `1/(1-s)` is singular. -/
theorem meromorphicAt_riemannZeta_one : MeromorphicAt riemannZeta 1 := by
  have hΛ : AnalyticAt ℂ completedRiemannZeta₀ 1 :=
    (analyticOnNhd_univ_iff_differentiable.mpr differentiable_completedZeta₀) 1 trivial
  have h1 : MeromorphicAt (fun s : ℂ => 1 / s) 1 := by
    have h : AnalyticAt ℂ (fun s : ℂ => 1 / s) 1 := by
      rw [analyticAt_iff_eventually_differentiableAt]
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
      fun_prop
    exact h.meromorphicAt
  have hnum : MeromorphicAt (fun s : ℂ => completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) 1 :=
    (hΛ.meromorphicAt.sub h1).sub meromorphicAt_one_div_one_sub
  have hden : MeromorphicAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) 1 :=
    ((analyticAt_pi_cpow 1).mul (analyticAt_gamma_div_two 1 (by simp))).meromorphicAt
  refine MeromorphicAt.congr (hnum.div hden) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with s hs1 hs0
  exact (riemannZeta_eq_completedRiemannZeta₀ hs0).symm

theorem meromorphicAt_riemannZeta (x : ℂ) : MeromorphicAt riemannZeta x := by
  rcases eq_or_ne x 1 with rfl | hx
  · exact meromorphicAt_riemannZeta_one
  · exact (analyticOn_riemannZeta x (by simpa using hx)).meromorphicAt

/-! ## 6. The divisor of `ζ` on the window at the trivial zeros is `1` -/

/-- The window `W = [-25/2, 5/2] × [-79/2, 79/2]`.
Copied verbatim from `results/hurwitz_zeros_stability.lean` (`namespace HurwitzConcrete`,
`def W`, line 1342 of that file) / `results/hurwitz_zeros_concrete_basecounts.lean` (line 573). -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

theorem meromorphicOn_riemannZeta_W : MeromorphicOn riemannZeta W :=
  fun _ _ => meromorphicAt_riemannZeta _

/-- The trivial zeros `-2, -4, …, -12` lie in the window. -/
theorem neg_even_mem_W (k : ℕ) (hk : k ≤ 5) :
    (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) ∈ W := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk5 : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_re]
    constructor <;> linarith
  · rw [Complex.ofReal_im]
    constructor <;> norm_num

/-- **Each trivial zero in the window contributes exactly `1` to the divisor of `ζ` on `W`.** -/
theorem divisor_riemannZeta_trivialZero (k : ℕ) (hk : k ≤ 5) :
    MeromorphicOn.divisor riemannZeta W (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
  rw [MeromorphicOn.divisor_apply meromorphicOn_riemannZeta_W (neg_even_mem_W k hk),
    meromorphicOrderAt_riemannZeta_neg_even k]
  rfl

/-- **The trivial part of the count is `6`**: summing `(divisor).toNat` over the six trivial
zeros of `ζ` in the window gives `6`. -/
theorem sum_toNat_divisor_trivialZeros_eq_six :
    ∑ k ∈ Finset.Icc (0 : ℕ) 5,
      (MeromorphicOn.divisor riemannZeta W (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ)).toNat
      = 6 := by
  have hterm : ∀ k ∈ Finset.Icc (0 : ℕ) 5,
      (MeromorphicOn.divisor riemannZeta W (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ)).toNat = 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [divisor_riemannZeta_trivialZero k hk.2]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  decide

end ZetaTrivialZeros



/-!
# `ζ(t) ≠ 0` for real `t` with `0 < t < 1`

Route: theta/Mellin ("completed zeta") representation.  The completed zeta function
`Λ₀ = completedRiemannZeta₀` is, by Mathlib's definition, the Mellin transform of the
modified even theta kernel.  We bound that integral crudely on the vertical line
`Re s = t/2` with `0 < t < 1`, and deduce `‖Λ₀ t‖ ≤ 4 < 1/t + 1/(1-t)`, whence the
numerator in Mathlib's explicit formula for `ζ` is nonzero.
-/

open MeasureTheory Set Filter Real HurwitzKernelBounds HurwitzZeta
open scoped Topology Real

noncomputable section

namespace ZetaRealSign

/-! ### An exponential bound -/

lemma exp_neg_le_two_div_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hquad : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy.le
  have hexp : Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg, one_div]
  rw [hexp]
  have h1 : (0 : ℝ) < y ^ 2 / 2 := by positivity
  have h2 : 1 / Real.exp y ≤ 1 / (y ^ 2 / 2) := one_div_le_one_div_of_le h1 (by linarith)
  refine h2.trans_eq ?_
  field_simp

/-! ### Bound on the even theta kernel -/

/-- For `u ≥ 1` the even theta kernel differs from `1` by at most `8/(π²u²)`. -/
lemma evenKernel_zero_sub_one_le {u : ℝ} (hu : 1 ≤ u) :
    ‖evenKernel (0 : UnitAddCircle) u - 1‖ ≤ 8 / (Real.pi ^ 2 * u ^ 2) := by
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  have hFI : evenKernel (0 : UnitAddCircle) u = F_int 0 ((0 : ℝ) : UnitAddCircle) u := by
    rw [F_int, Function.Periodic.lift_coe]
    refine ((hasSum_int_evenKernel (a := 0) hu0).tsum_eq).symm.trans (tsum_congr fun n => ?_)
    simp [f_int]
  have hsplit : F_int 0 ((0 : ℝ) : UnitAddCircle) u = F_nat 0 0 u + F_nat 0 1 u := by
    have h := F_int_eq_of_mem_Icc 0 (a := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ hu0
    simpa using h
  have h1 : ‖F_nat 0 0 u - 1‖ ≤ rexp (-π * u) / (1 - rexp (-π * u)) := F_nat_zero_zero_sub_le hu0
  have h2 : ‖F_nat 0 1 u‖ ≤ rexp (-π * u) / (1 - rexp (-π * u)) := by
    have := F_nat_zero_le (a := (1 : ℝ)) zero_le_one hu0
    simpa using this
  have hexp : rexp (-π * u) ≤ 1 / 2 := by
    have hle : rexp (-π * u) ≤ rexp (-1) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three, hu]
    have h2' : rexp (-1 : ℝ) ≤ 1 / 2 := by
      have h2e : (2 : ℝ) ≤ rexp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2e
    linarith
  have hden : (0 : ℝ) < 1 - rexp (-π * u) := by
    have := Real.exp_pos (-π * u)
    linarith
  have hq : rexp (-π * u) / (1 - rexp (-π * u)) ≤ 2 * rexp (-π * u) := by
    rw [div_le_iff₀ hden]
    nlinarith [Real.exp_pos (-π * u)]
  have hexpb : rexp (-π * u) ≤ 2 / (Real.pi * u) ^ 2 := by
    have h := exp_neg_le_two_div_sq (y := Real.pi * u) (by positivity)
    simpa [neg_mul] using h
  have hfin : 4 * rexp (-π * u) ≤ 8 / (Real.pi ^ 2 * u ^ 2) := by
    have hsq : (Real.pi * u) ^ 2 = Real.pi ^ 2 * u ^ 2 := by ring
    have h4 : 4 * rexp (-π * u) ≤ 4 * (2 / (Real.pi * u) ^ 2) := by linarith
    rw [hsq] at h4
    calc 4 * rexp (-π * u) ≤ 4 * (2 / (Real.pi ^ 2 * u ^ 2)) := h4
      _ = 8 / (Real.pi ^ 2 * u ^ 2) := by ring
  rw [hFI, hsplit]
  have htri : ‖F_nat 0 0 u + F_nat 0 1 u - 1‖ ≤ ‖F_nat 0 0 u - 1‖ + ‖F_nat 0 1 u‖ := by
    have heq : F_nat 0 0 u + F_nat 0 1 u - 1 = (F_nat 0 0 u - 1) + F_nat 0 1 u := by ring
    rw [heq]
    exact norm_add_le _ _
  linarith

/-! ### The modified kernel of the functional-equation pair -/

lemma f_modif_eq_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x
      = (↑(evenKernel (0 : UnitAddCircle) x) : ℂ) - (↑(x ^ (-(1 / 2) : ℝ)) : ℂ) := by
  rw [WeakFEPair.f_modif, Pi.add_apply,
    indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hx1.le), zero_add,
    indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, hx1⟩)]
  simp [hurwitzEvenFEPair]

lemma f_modif_eq_gt_one {x : ℝ} (hx1 : 1 < x) :
    (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x
      = (↑(evenKernel (0 : UnitAddCircle) x) : ℂ) - 1 := by
  rw [WeakFEPair.f_modif, Pi.add_apply,
    indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1),
    indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun h => absurd h.2 (not_lt.mpr hx1.le)),
    add_zero]
  simp [hurwitzEvenFEPair]

lemma norm_f_modif_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 * x ^ (3 / 2 : ℝ) := by
  have hnn : ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      = |evenKernel (0 : UnitAddCircle) x - x ^ (-(1 / 2) : ℝ)| := by
    rw [f_modif_eq_lt_one hx0 hx1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnn]
  have hFE : evenKernel (0 : UnitAddCircle) x - x ^ (-(1 / 2) : ℝ)
      = (x ^ (1 / 2 : ℝ))⁻¹ * (evenKernel (0 : UnitAddCircle) (1 / x) - 1) := by
    have hf : evenKernel (0 : UnitAddCircle) x
        = 1 / x ^ (1 / 2 : ℝ) * evenKernel (0 : UnitAddCircle) (1 / x) := by
      rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero]
    rw [hf, Real.rpow_neg hx0.le, one_div]
    ring
  rw [hFE, abs_mul]
  have hxp : (0 : ℝ) < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hinv : |(x ^ (1 / 2 : ℝ))⁻¹| = (x ^ (1 / 2 : ℝ))⁻¹ := abs_of_pos (inv_pos.mpr hxp)
  rw [hinv]
  have h1x : (1 : ℝ) ≤ 1 / x := by
    rw [le_div_iff₀ hx0]
    linarith
  have hE : |evenKernel (0 : UnitAddCircle) (1 / x) - 1| ≤ 8 / (Real.pi ^ 2 * (1 / x) ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact evenKernel_zero_sub_one_le h1x
  have hstep : (x ^ (1 / 2 : ℝ))⁻¹ * |evenKernel (0 : UnitAddCircle) (1 / x) - 1|
      ≤ (x ^ (1 / 2 : ℝ))⁻¹ * (8 / (Real.pi ^ 2 * (1 / x) ^ 2)) :=
    mul_le_mul_of_nonneg_left hE (le_of_lt (inv_pos.mpr hxp))
  refine hstep.trans_eq ?_
  have hsq : Real.pi ^ 2 * (1 / x) ^ 2 = Real.pi ^ 2 / x ^ 2 := by
    field_simp
  rw [hsq]
  have hkey : x ^ 2 = x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hxpne : x ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt hxp
  have hp2 : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  exact hkey

lemma norm_f_modif_gt_one {x : ℝ} (hx1 : 1 < x) :
    ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx1
  have hnn : ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      = |evenKernel (0 : UnitAddCircle) x - 1| := by
    rw [f_modif_eq_gt_one hx1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnn]
  have hE : |evenKernel (0 : UnitAddCircle) x - 1| ≤ 8 / (Real.pi ^ 2 * x ^ 2) := by
    rw [← Real.norm_eq_abs]
    exact evenKernel_zero_sub_one_le hx1.le
  refine hE.trans_eq ?_
  have hrw : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_two]
  rw [hrw]
  field_simp

/-! ### The pointwise bound for the Mellin integrand -/

lemma norm_cpow_smul_f_modif_lt_one {t x : ℝ} (h0 : 0 < t) (hx0 : 0 < x) (hx1 : x < 1) :
    ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 := by
  rw [norm_smul]
  have hc : ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1)‖ = x ^ (t / 2 - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  rw [hc]
  have hfm := norm_f_modif_lt_one hx0 hx1
  have hxp : (0 : ℝ) < x ^ (t / 2 - 1) := Real.rpow_pos_of_pos hx0 _
  have hstep : x ^ (t / 2 - 1) * ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hfm hxp.le
  refine hstep.trans ?_
  have hprod : x ^ (t / 2 - 1) * x ^ (3 / 2 : ℝ) = x ^ ((t / 2 - 1) + 3 / 2) :=
    (Real.rpow_add hx0 _ _).symm
  have hle1 : x ^ ((t / 2 - 1) + 3 / 2) ≤ 1 :=
    Real.rpow_le_one hx0.le hx1.le (by linarith)
  have h8 : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
  calc x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (3 / 2 : ℝ))
      = 8 / Real.pi ^ 2 * (x ^ (t / 2 - 1) * x ^ (3 / 2 : ℝ)) := by ring
    _ = 8 / Real.pi ^ 2 * x ^ ((t / 2 - 1) + 3 / 2) := by rw [hprod]
    _ ≤ 8 / Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 h8.le
    _ = 8 / Real.pi ^ 2 := by ring

lemma norm_cpow_smul_f_modif_le_one {t x : ℝ} (h0 : 0 < t) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 := by
  rcases lt_or_eq_of_le hx1 with h | rfl
  · exact norm_cpow_smul_f_modif_lt_one h0 hx0 h
  · have hz : (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif 1 = 0 := by
      rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (by simp),
        indicator_of_notMem (by simp), add_zero]
    rw [hz, smul_zero, norm_zero]
    positivity

lemma norm_cpow_smul_f_modif_gt_one {t : ℝ} (ht : t < 1) {x : ℝ} (hx1 : 1 < x) :
    ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx1
  rw [norm_smul]
  have hc : ‖(x : ℂ) ^ ((t : ℂ) / 2 - 1)‖ = x ^ (t / 2 - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  rw [hc]
  have hfm := norm_f_modif_gt_one hx1
  have hxp : (0 : ℝ) < x ^ (t / 2 - 1) := Real.rpow_pos_of_pos hx0 _
  have hstep : x ^ (t / 2 - 1) * ‖(hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x‖
      ≤ x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (-2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hfm hxp.le
  refine hstep.trans ?_
  have hprod : x ^ (t / 2 - 1) * x ^ (-2 : ℝ) = x ^ ((t / 2 - 1) + (-2)) :=
    (Real.rpow_add hx0 _ _).symm
  calc x ^ (t / 2 - 1) * (8 / Real.pi ^ 2 * x ^ (-2 : ℝ))
      = 8 / Real.pi ^ 2 * (x ^ (t / 2 - 1) * x ^ (-2 : ℝ)) := by ring
    _ = 8 / Real.pi ^ 2 * x ^ ((t / 2 - 1) + (-2)) := by rw [hprod]
    _ ≤ 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
        have hle := Real.rpow_le_rpow_of_exponent_le hx1.le
          (show (t / 2 - 1) + (-2) ≤ -2 by linarith)
        have h8 : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
        nlinarith

/-! ### Bound for the completed zeta on the interval -/

theorem norm_completedRiemannZeta₀_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖completedRiemannZeta₀ (t : ℂ)‖ ≤ 8 / Real.pi ^ 2 := by
  have hΛ₀ : completedRiemannZeta₀ (t : ℂ)
      = mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2) / 2 := rfl
  have hP : IsStrongFEPair (hurwitzEvenFEPair (0 : UnitAddCircle)).toStrongFEPair :=
    WeakFEPair.isStrongFEPair_toStrongFEPair _
  have hre1 : ((t : ℂ) / 2).re = t / 2 := by simp
  have hconv : MellinConvergent (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif
      ((t : ℂ) / 2) := by
    refine mellinConvergent_of_isBigO_rpow (a := 1) (b := -1) (WeakFEPair.hf_modif_int _)
      ?_ ?_ ?_ ?_
    · simpa [WeakFEPair.toStrongFEPair] using hP.hf_top (-1)
    · rw [hre1]; linarith
    · simpa [WeakFEPair.toStrongFEPair] using hP.hf_zero 1
    · rw [hre1]; linarith
  set F : ℝ → ℂ := fun x =>
    (x : ℂ) ^ ((t : ℂ) / 2 - 1) • (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif x with hF
  have hint0 : IntegrableOn F (Ioi (0 : ℝ)) := hconv
  have hint1 : IntegrableOn F (Ioi (1 : ℝ)) := hint0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : (∫ x in (0 : ℝ)..1, F x) + (∫ x in Ioi (1 : ℝ), F x)
      = ∫ x in Ioi (0 : ℝ), F x :=
    intervalIntegral.integral_interval_add_Ioi hint0 hint1
  have hA : ‖∫ x in (0 : ℝ)..1, F x‖ ≤ 8 / Real.pi ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 8 / Real.pi ^ 2) (f := F) ?_
    · simpa using h
    · intro x hx
      rw [uIoc_of_le zero_le_one] at hx
      exact norm_cpow_smul_f_modif_le_one h0 hx.1 hx.2
  have hB : ‖∫ x in Ioi (1 : ℝ), F x‖ ≤ 8 / Real.pi ^ 2 := by
    have hg : IntegrableOn (fun x : ℝ => 8 / Real.pi ^ 2 * x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) one_pos).const_mul _
    have hnorm : IntegrableOn (fun x : ℝ => ‖F x‖) (Ioi (1 : ℝ)) := hint1.norm
    have hmono : ∫ x in Ioi (1 : ℝ), ‖F x‖
        ≤ ∫ x in Ioi (1 : ℝ), 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := by
      apply setIntegral_mono_on hnorm hg measurableSet_Ioi
      intro x hx
      exact norm_cpow_smul_f_modif_gt_one h1 hx
    calc ‖∫ x in Ioi (1 : ℝ), F x‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖F x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (1 : ℝ), 8 / Real.pi ^ 2 * x ^ (-2 : ℝ) := hmono
      _ = 8 / Real.pi ^ 2 * ∫ x in Ioi (1 : ℝ), x ^ (-2 : ℝ) := integral_const_mul _ _
      _ = 8 / Real.pi ^ 2 * 1 := by
          rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) one_pos]
          norm_num
      _ = 8 / Real.pi ^ 2 := by ring
  have hmellin : ‖mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)‖
      ≤ 16 / Real.pi ^ 2 := by
    have hsum : mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)
        = (∫ x in (0 : ℝ)..1, F x) + (∫ x in Ioi (1 : ℝ), F x) := by
      rw [hsplit]
      rfl
    rw [hsum]
    calc ‖(∫ x in (0 : ℝ)..1, F x) + (∫ x in Ioi (1 : ℝ), F x)‖
        ≤ ‖∫ x in (0 : ℝ)..1, F x‖ + ‖∫ x in Ioi (1 : ℝ), F x‖ := norm_add_le _ _
      _ ≤ 8 / Real.pi ^ 2 + 8 / Real.pi ^ 2 := by linarith
      _ = 16 / Real.pi ^ 2 := by ring
  have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hΛ₀, norm_div, h2c]
  have hpi := Real.pi_gt_three
  have hpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hhalf : ‖mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)‖ / 2
      ≤ 8 / Real.pi ^ 2 := by
    have h := hmellin
    have e : (16 / Real.pi ^ 2) / 2 = 8 / Real.pi ^ 2 := by ring
    calc ‖mellin (hurwitzEvenFEPair (0 : UnitAddCircle)).f_modif ((t : ℂ) / 2)‖ / 2
        ≤ (16 / Real.pi ^ 2) / 2 := by linarith
      _ = 8 / Real.pi ^ 2 := e
  exact hhalf

/-! ### Nonvanishing of `ζ` on `(0,1)` -/

theorem riemannZeta_ofReal_ne_zero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    riemannZeta (t : ℂ) ≠ 0 := by
  have ht : (t : ℂ) ≠ 0 := by
    simpa using ne_of_gt h0
  rw [riemannZeta_eq_completedRiemannZeta₀ ht]
  apply div_ne_zero
  · intro hnum
    have hre := congrArg Complex.re hnum
    have h1t : ((1 : ℂ) / (t : ℂ)).re = 1 / t := by
      have h : ((1 : ℂ) / (t : ℂ)) = ↑((1 : ℝ) / t) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    have h2t : ((1 : ℂ) / (1 - (t : ℂ))).re = 1 / (1 - t) := by
      have h : ((1 : ℂ) / (1 - (t : ℂ))) = ↑((1 : ℝ) / (1 - t)) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.zero_re] at hre
    rw [h1t, h2t] at hre
    have hb : (completedRiemannZeta₀ (t : ℂ)).re ≤ 8 / Real.pi ^ 2 :=
      (Complex.re_le_norm _).trans (norm_completedRiemannZeta₀_le h0 h1)
    have hgap : (4 : ℝ) ≤ 1 / t + 1 / (1 - t) := by
      have ht1 : (0 : ℝ) < 1 - t := by linarith
      have hprod : t * (1 - t) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (2 * t - 1)]
      have hpp : (0 : ℝ) < t * (1 - t) := mul_pos h0 ht1
      have heq : 1 / t + 1 / (1 - t) = 1 / (t * (1 - t)) := by
        field_simp
        ring
      rw [heq, le_div_iff₀ hpp]
      nlinarith
    have h8 : 8 / Real.pi ^ 2 < 4 := by
      have hpi := Real.pi_gt_three
      have hpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith
    linarith
  · refine mul_ne_zero ?_ ?_
    · intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact (by simp [Real.pi_ne_zero] : (↑Real.pi : ℂ) ≠ 0) h.1
    · apply Complex.Gamma_ne_zero_of_re_pos
      have hre2 : ((t : ℂ) / 2).re = t / 2 := by simp
      rw [hre2]
      linarith

end ZetaRealSign

/-- Root-level form of the main theorem, with exactly the statement needed as `h01` in
`results/hurwitz_zeros_trivial_mult.lean`. -/
theorem riemannZeta_ofReal_ne_zero {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    riemannZeta (t : ℂ) ≠ 0 :=
  ZetaRealSign.riemannZeta_ofReal_ne_zero h0 h1

end

#check @ZetaRealSign.riemannZeta_ofReal_ne_zero
#check @ZetaRealSign.norm_completedRiemannZeta₀_le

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


/-! ## 9. Audit -/



/-! ## Glue: `Zreal = 6`, hence `Z 1 = 18` from Riemann–von Mangoldt

Namespace map:

* `HurwitzZerosAudit.W` — the window, and the only `W` this section mentions.
* `HurwitzConcrete.{Zreal, Z, N, trivialZeros, Zreal_eq_six_of, Z_one_eq_18'}`, and
  `HurwitzConcrete.meromorphicOn_riemannZeta : MeromorphicOn riemannZeta HurwitzZerosAudit.W`.
* `ZetaTrivialZeros.{riemannZeta_eq_zero_iff_of_re_nonpos, divisor_riemannZeta_trivialZero}`,
  stated for `ZetaTrivialZeros.W`, which is `rfl`-equal to `HurwitzZerosAudit.W`.
* `HurwitzDecomp.zeta_eq_zero_of_pos_order` and `ZetaRealSign.riemannZeta_ofReal_ne_zero` — no window.
-/

namespace HurwitzGlue

theorem W_eq_trivial : ZetaTrivialZeros.W = HurwitzZerosAudit.W := rfl
theorem W_eq_decomp : HurwitzDecomp.W = HurwitzZerosAudit.W := rfl

end HurwitzGlue

namespace HurwitzConcrete

/-- A real zero of `ζ` in the window is one of `-2, -4, …, -12`. -/
theorem hsupp_trivial :
    ∀ z : ℂ, z.im = 0 →
      (MeromorphicOn.divisor riemannZeta HurwitzZerosAudit.W z).toNat ≠ 0 →
      z ∈ trivialZeros := by
  intro z hz hd
  have hdiv : MeromorphicOn.divisor riemannZeta HurwitzZerosAudit.W z ≠ 0 := by
    intro h; rw [h] at hd; exact hd rfl
  have hzW : z ∈ HurwitzZerosAudit.W := by
    by_contra hc
    rw [MeromorphicOn.divisor_def] at hdiv
    simp [hc] at hdiv
  have hap : MeromorphicOn.divisor riemannZeta HurwitzZerosAudit.W z
      = (meromorphicOrderAt riemannZeta z).untop₀ :=
    MeromorphicOn.divisor_apply (U := HurwitzZerosAudit.W) (f := riemannZeta)
      HurwitzConcrete.meromorphicOn_riemannZeta hzW
  have hp : 0 < (meromorphicOrderAt riemannZeta z).untop₀ := by
    by_contra hle
    have h0 : (meromorphicOrderAt riemannZeta z).untop₀ ≤ 0 := not_lt.mp hle
    have hz0 : (MeromorphicOn.divisor riemannZeta HurwitzZerosAudit.W z).toNat = 0 := by
      rw [hap]; exact Int.toNat_of_nonpos h0
    exact hd hz0
  have hord : 0 < meromorphicOrderAt riemannZeta z := by
    cases hh : meromorphicOrderAt riemannZeta z with
    | top => rw [hh, WithTop.untop₀_top] at hp; exact absurd hp (lt_irrefl 0)
    | coe n => rw [hh, WithTop.untop₀_coe] at hp; exact_mod_cast hp
  have hζ : riemannZeta z = 0 := HurwitzDecomp.zeta_eq_zero_of_pos_order hord
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [hzr] at hζ
  have hinW : z.re ∈ Set.Icc (-25 / 2 : ℝ) (5 / 2) := hzW.1
  by_cases hle : z.re ≤ 0
  · obtain ⟨k, hk1, hk⟩ :=
      (ZetaTrivialZeros.riemannZeta_eq_zero_iff_of_re_nonpos (σ := (z.re : ℂ)) hle).mp hζ
    have hkR : z.re = -2 * (k : ℝ) := by
      have h2 := congrArg Complex.re hk
      simpa using h2
    have hk6 : k ≤ 6 := by
      have h3 : -25 / 2 ≤ z.re := hinW.1
      rw [hkR] at h3
      have h4 : (k : ℝ) < 7 := by linarith
      have h5 : k < 7 := by exact_mod_cast h4
      omega
    have hk1' : 1 ≤ k := hk1
    rw [hzr, hkR]
    interval_cases k <;> norm_num [trivialZeros]
  · have hgt : 0 < z.re := not_le.mp hle
    by_cases hlt : z.re < 1
    · exact absurd hζ (ZetaRealSign.riemannZeta_ofReal_ne_zero hgt hlt)
    · exact absurd hζ (riemannZeta_ne_zero_of_one_le_re (not_lt.mp hlt))

/-- Each of `-2, -4, …, -12` is a simple zero of `ζ`. -/
theorem hone_trivial :
    ∀ z ∈ trivialZeros, MeromorphicOn.divisor riemannZeta HurwitzZerosAudit.W z = 1 := by
  have hW : HurwitzZerosAudit.W = ZetaTrivialZeros.W := rfl
  have key : ∀ k : ℕ, k ≤ 5 →
      MeromorphicOn.divisor riemannZeta HurwitzZerosAudit.W
        (((-2 : ℝ) * ((k : ℝ) + 1) : ℝ) : ℂ) = 1 := by
    intro k hk
    rw [hW]
    exact ZetaTrivialZeros.divisor_riemannZeta_trivialZero k hk
  intro z hz
  simp only [trivialZeros, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := key 0 (by norm_num)
    convert h0 using 2 <;> norm_num
  · have h1 := key 1 (by norm_num)
    convert h1 using 2 <;> norm_num
  · have h2 := key 2 (by norm_num)
    convert h2 using 2 <;> norm_num
  · have h3 := key 3 (by norm_num)
    convert h3 using 2 <;> norm_num
  · have h4 := key 4 (by norm_num)
    convert h4 using 2 <;> norm_num
  · have h5 := key 5 (by norm_num)
    convert h5 using 2 <;> norm_num

theorem Zreal_eq_six : Zreal = 6 := Zreal_eq_six_of hsupp_trivial hone_trivial

/-- **`Z 1 = 18`, with Riemann–von Mangoldt as the only numerical hypothesis.** -/
theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18 :=
  Z_one_eq_18' Zreal_eq_six hRvM

end HurwitzConcrete

#print axioms HurwitzConcrete.hsupp_trivial
#print axioms HurwitzConcrete.hone_trivial
#print axioms HurwitzConcrete.Zreal_eq_six
#print axioms HurwitzConcrete.Z_one_eq_18_of_rvm
