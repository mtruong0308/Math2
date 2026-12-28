import BoundarySetup

open MeasureTheory Complex Real Filter
open scoped Topology BigOperators ContDiff
open Classical

namespace WeilCSM
open WeilEF WeilContour WeilCritLineRe

/-- The integrand `(-ζ'/ζ) · Φ` of the contour integral. -/
noncomputable def Flit (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  (-logDeriv riemannZeta s) * Phi g s

/-- The integrand with the principal parts at the critical-line zeros subtracted (in the
form `F s + ∑ m_ρ Φ(ρ)/(s - ρ)`, which is holomorphic across the critical-line zeros). -/
noncomputable def Glit (g : ℝ → ℝ) (T : ℝ) (s : ℂ) : ℂ :=
  Flit g s + ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) / (s - ρ)

/-- The limiting profile on the critical line; its value at the finitely many critical-line
zeros is irrelevant for the integral (set to `0`). -/
noncomputable def Glim (g : ℝ → ℝ) (T : ℝ) (t : ℝ) : ℂ :=
  if ∃ ρ ∈ critZeros T, ρ.im = t then 0
  else Flit g ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) +
    ∑ ρ ∈ critZeros T, (zeroMult ρ * Phi g ρ) / (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)

/-- `zeroMult ρ * Φ(ρ)` is real on the critical line. -/
lemma zeroMult_Phi_im_eq_zero {g : ℝ → ℝ} (hg : EvenRealTest g) {ρ : ℂ}
    (hre : ρ.re = 1 / 2) : (zeroMult ρ * Phi g ρ).im = 0 := by
  have hΦ : starRingEnd ℂ (Phi g ρ) = Phi g ρ := Phi_conj_eq_self_of_re_eq_half hg hre
  have hΦim : (Phi g ρ).im = 0 := Complex.conj_eq_iff_im.mp hΦ
  rw [zeroMult, Complex.mul_im]
  simp [hΦim]

/-- The elementary critical-line kernel `m Φ(ρ)/(1/2 + it - ρ)` is purely imaginary with
imaginary part `-m Φ(ρ).re / (t - Im ρ)`. -/
lemma crit_term_re_im {g : ℝ → ℝ} (hg : EvenRealTest g) {ρ : ℂ} (hre : ρ.re = 1 / 2)
    {t : ℝ} (ht : t ≠ ρ.im) :
    ((zeroMult ρ * Phi g ρ) / (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)).re = 0 ∧
    ((zeroMult ρ * Phi g ρ) / (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ)).im =
      - (zeroMult ρ * Phi g ρ).re / (t - ρ.im) := by
  set c := zeroMult ρ * Phi g ρ with hc
  have hcim : c.im = 0 := zeroMult_Phi_im_eq_zero hg hre
  have hce : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
  have hz : ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - ρ = Complex.I * ((t - ρ.im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.sub_re, Complex.mul_re, hre]
    · simp [Complex.sub_im, Complex.mul_im, hre]
  have hs : (t - ρ.im : ℝ) ≠ 0 := sub_ne_zero.mpr ht
  rw [hz, hce]
  have hEq : (c.re : ℂ) / (Complex.I * ((t - ρ.im : ℝ) : ℂ)) =
      Complex.I * ((-(c.re / (t - ρ.im)) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    · simp [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  rw [hEq]
  constructor
  · simp [Complex.div_im]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero, neg_mul, one_mul,
      Complex.div_im, Complex.div_re]
    rw [neg_div]

/-- Separation radius in a finite set of points. -/
lemma exists_radius_sep (C : Finset ℂ) (ρ : ℂ) (hρ : ρ ∈ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ' ∈ C, ρ' ≠ ρ → 2 * r ≤ ‖ρ - ρ'‖ := by
  classical
  by_cases h : (C.erase ρ).Nonempty
  · have himg : ((C.erase ρ).image (fun ρ' => ‖ρ - ρ'‖)).Nonempty := h.image _
    let d := ((C.erase ρ).image (fun ρ' => ‖ρ - ρ'‖)).min' himg
    have hdpos : 0 < d := by
      have hmem := Finset.min'_mem _ himg
      rcases Finset.mem_image.mp hmem with ⟨ρ', hρ', hdeq⟩
      have hne : ρ' ≠ ρ := (Finset.mem_erase.mp hρ').1
      have hd : d = ‖ρ - ρ'‖ := hdeq.symm
      rw [hd]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    refine ⟨d / 2, by positivity, ?_⟩
    intro ρ' hρ' hne
    have hmem : ‖ρ - ρ'‖ ∈ (C.erase ρ).image (fun ρ' => ‖ρ - ρ'‖) :=
      Finset.mem_image.mpr ⟨ρ', Finset.mem_erase.mpr ⟨hne, hρ'⟩, rfl⟩
    have := Finset.min'_le _ _ hmem
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro ρ' hρ' hne
    exfalso
    exact h ⟨ρ', Finset.mem_erase.mpr ⟨hne, hρ'⟩⟩

/-- Local boundedness of the subtracted integrand near a zero of `ζ`. -/
lemma local_bound_ball {g : ℝ → ℝ} (hg : EvenRealTest g) {p : ℂ} (hp1 : p ≠ 1)
    (hζ : riemannZeta p = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z ≠ p → ‖z - p‖ < r →
      ‖Flit g z + (zeroMult p * Phi g p) / (z - p)‖ ≤ M := by
  obtain ⟨C, hC⟩ := WeilContourShift.local_bound_at_zero hg hp1 hζ
  rw [eventually_nhdsWithin_iff] at hC
  rcases Metric.eventually_nhds_iff.mp hC with ⟨r, hr, hball⟩
  refine ⟨r, hr, max C 0, le_max_right _ _, ?_⟩
  intro z hzne hzdist
  have h := hball (by rwa [dist_eq_norm]) hzne
  have hEq : Flit g z + (zeroMult p * Phi g p) / (z - p) =
      (-logDeriv riemannZeta z) * Phi g z +
        ((analyticOrderNatAt riemannZeta p : ℕ) : ℂ) * Phi g p / (z - p) := by
    simp [Flit, zeroMult]
  rw [hEq]
  exact le_trans h (le_max_left _ _)

/-- Continuity of a finite sum of simple poles away from the poles. -/
lemma continuousAt_finset_sum_div (S : Finset ℂ) (c : ℂ → ℂ) {z : ℂ}
    (hz : ∀ ρ ∈ S, z ≠ ρ) :
    ContinuousAt (fun s : ℂ => ∑ ρ ∈ S, c ρ / (s - ρ)) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a S ha ih =>
      have h1 : ContinuousAt (fun s : ℂ => c a / (s - a)) z :=
        ContinuousAt.div continuousAt_const (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.mpr (hz a (Finset.mem_insert_self a S)))
      have h2 : ContinuousAt (fun s : ℂ => ∑ ρ ∈ S, c ρ / (s - ρ)) z :=
        ih (fun ρ hρ => hz ρ (Finset.mem_insert_of_mem hρ))
      have h12 := h1.add h2
      convert h12 using 1
      funext s
      simp [Finset.sum_insert ha]

/-- Uniform bound for `Glit g T` on the closed half-strip
`1/2 < Re z ≤ 1/2 + η/4`, `|Im z| ≤ T`. -/
lemma exists_bound_Glit {g : ℝ → ℝ} (hg : EvenRealTest g) {T η δ : ℝ}
    (hT : 0 < T) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hηgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => |ρ.im| ≤ T + 1),
      ρ.re ≠ 1 / 2 → η ≤ |ρ.re - 1 / 2|)
    (hδgap : ∀ ρ ∈ (zeroSet (T + 3)).filter (fun ρ => T ≤ |ρ.im| ∧ |ρ.im| ≤ T + 1),
      T + δ ≤ |ρ.im|)
    (hgood : ∀ ρ : ℂ, NontrivialZero ρ → |ρ.im| ≠ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 / 2 < z.re → z.re ≤ 1 / 2 + η / 4 → |z.im| ≤ T →
      ‖Glit g T z‖ ≤ M := by
  classical
  have hzero_mem : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 / 2 + η / 4 → |z.im| ≤ T →
      riemannZeta z = 0 → z ∈ critZeros T := by
    intro z hz1 hz2 hz3 hζ
    have hre : z.re = 1 / 2 := by
      apply zeta_zero_re_eq_half_of_gap hη0 hη1 hηgap hζ
      · rw [abs_le]
        have h3 := abs_le.mp hz3
        exact ⟨by linarith, by linarith⟩
      · rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    have him : |z.im| < T := by
      apply zeta_zero_im_lt hT hδ0 hδ1 hδgap hζ
      rw [abs_lt]
      have h3 := abs_le.mp hz3
      exact ⟨by linarith, by linarith⟩
    rw [mem_critZeros]
    refine ⟨?_, hre⟩
    rw [mem_stripSet]
    refine ⟨le_of_lt him, ?_⟩
    exact ZetaZeroStructure.nontrivialZero_iff.mpr ⟨hζ, by linarith, by linarith⟩
  -- local data at each point (trivial outside `critZeros T`)
  have hdata : ∀ ρ : ℂ, ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
      (ρ ∈ critZeros T →
        (∀ z : ℂ, z ≠ ρ → ‖z - ρ‖ < r →
          ‖Flit g z + (zeroMult ρ * Phi g ρ) / (z - ρ)‖ ≤ M) ∧
        (∀ ρ' ∈ critZeros T, ρ' ≠ ρ → 2 * r ≤ ‖ρ - ρ'‖)) := by
    intro ρ
    by_cases hρ : ρ ∈ critZeros T
    · have hρstrip := (mem_critZeros.mp hρ).1
      have hρnt : NontrivialZero ρ := (mem_stripSet.mp hρstrip).2
      obtain ⟨r1, hr1, M1, hM1, hb1⟩ := local_bound_ball hg hρnt.ne_one hρnt.zeta_eq_zero
      obtain ⟨r2, hr2, hb2⟩ := exists_radius_sep (critZeros T) ρ hρ
      refine ⟨min r1 r2, lt_min hr1 hr2, M1, hM1, fun _ => ⟨?_, ?_⟩⟩
      · intro z hzne hz
        exact hb1 z hzne (lt_of_lt_of_le hz (min_le_left _ _))
      · intro ρ' hρ' hne
        have h2 : 2 * min r1 r2 ≤ 2 * r2 := by
          have := min_le_right r1 r2
          linarith
        exact le_trans h2 (hb2 ρ' hρ' hne)
    · exact ⟨1, by norm_num, 0, le_refl 0, fun h => absurd h hρ⟩
  choose r hr0 Mloc hMloc hdata2 using hdata
  have hlocb : ∀ ρ ∈ critZeros T, ∀ z : ℂ, z ≠ ρ → ‖z - ρ‖ < r ρ →
      ‖Flit g z + (zeroMult ρ * Phi g ρ) / (z - ρ)‖ ≤ Mloc ρ :=
    fun ρ hρ => (hdata2 ρ hρ).1
  have hsep : ∀ ρ ∈ critZeros T, ∀ ρ' ∈ critZeros T, ρ' ≠ ρ → 2 * r ρ ≤ ‖ρ - ρ'‖ :=
    fun ρ hρ => (hdata2 ρ hρ).2
  -- compact set away from the small balls
  let K0 : Set ℂ := RectTest.closedRect (1 / 2) (1 / 2 + η / 4) T
  let B : Set ℂ := ⋃ ρ ∈ (critZeros T : Set ℂ), Metric.ball ρ (r ρ)
  have hBopen : IsOpen B := isOpen_biUnion (fun ρ _ => Metric.isOpen_ball)
  have hKcomp : IsCompact K0 := by
    have h := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1 / 2 + η / 4)).reProdIm
      (isCompact_Icc (a := -T) (b := T))
    have heq : K0 = (Set.Icc (1 / 2 : ℝ) (1 / 2 + η / 4)) ×ℂ (Set.Icc (-T) T) := by
      ext z
      simp only [K0, RectTest.closedRect, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_setOf_eq,
        and_assoc]
    rw [heq]
    exact h
  -- continuity off the critical-line zeros
  have hcont_off : ∀ z ∈ K0 \ B, ContinuousAt (Glit g T) z := by
    intro z hz
    obtain ⟨hzK, hzB⟩ := hz
    have hzK' : z.re ≤ 1 / 2 + η / 4 ∧ |z.im| ≤ T := by
      change z ∈ RectTest.closedRect (1 / 2) (1 / 2 + η / 4) T at hzK
      simp only [RectTest.closedRect, Set.mem_setOf_eq] at hzK
      exact ⟨hzK.2.1, abs_le.mpr ⟨hzK.2.2.1, hzK.2.2.2⟩⟩
    have hzK1 : 1 / 2 ≤ z.re := by
      change z ∈ RectTest.closedRect (1 / 2) (1 / 2 + η / 4) T at hzK
      simp only [RectTest.closedRect, Set.mem_setOf_eq] at hzK
      exact hzK.1
    have hzC : z ∉ critZeros T := by
      intro hC
      apply hzB
      refine Set.mem_biUnion hC ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_self, norm_zero]
      exact hr0 z
    have hζ : riemannZeta z ≠ 0 := by
      intro h0
      exact hzC (hzero_mem z hzK1 hzK'.1 hzK'.2 h0)
    have hz1' : z ≠ 1 := by
      intro h
      have h2 : z.re = 1 := by rw [h]; simp
      linarith
    have hzan : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz1')
    have hlog : ContinuousAt (fun s => -logDeriv riemannZeta s) z := by
      have h1 : AnalyticAt ℂ (logDeriv riemannZeta) z := by
        have hder : AnalyticAt ℂ (deriv riemannZeta) z := hzan.deriv
        have hdiv : AnalyticAt ℂ (fun w => deriv riemannZeta w / riemannZeta w) z :=
          hder.div hzan hζ
        have hEq : logDeriv riemannZeta = fun w => deriv riemannZeta w / riemannZeta w := by
          funext w; rw [logDeriv_apply]
        rw [hEq]; exact hdiv
      exact h1.continuousAt.neg
    have hΦ : ContinuousAt (fun s => Phi g s) z :=
      (Phi_differentiable hg).continuous.continuousAt
    have hF : ContinuousAt (Flit g) z := hlog.mul hΦ
    have hsum : ContinuousAt (fun s => ∑ ρ ∈ critZeros T,
        (zeroMult ρ * Phi g ρ) / (s - ρ)) z :=
      continuousAt_finset_sum_div (critZeros T) (fun ρ => zeroMult ρ * Phi g ρ)
        (fun ρ hρ h => hzC (h ▸ hρ))
    exact hF.add hsum
  have hbound_off : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ z ∈ K0 \ B, ‖Glit g T z‖ ≤ M0 := by
    have hcomp : IsCompact (K0 \ B) := hKcomp.diff hBopen
    have hcont : ContinuousOn (Glit g T) (K0 \ B) := by
      intro z hz
      exact (hcont_off z hz).continuousWithinAt
    obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn (f := Glit g T) hcont
    exact ⟨max M0 0, le_max_right _ _, fun z hz => le_trans (hM0 z hz) (le_max_left _ _)⟩
  obtain ⟨M0, hM0nn, hM0⟩ := hbound_off
  -- bound inside the balls
  let Sbound : ℝ := ∑ ρ ∈ critZeros T, ‖zeroMult ρ * Phi g ρ‖
  have hSbound0 : 0 ≤ Sbound := Finset.sum_nonneg (fun ρ _ => norm_nonneg _)
  let M1 : ℝ := ∑ ρ ∈ critZeros T, (Mloc ρ + Sbound / r ρ)
  have hM1_0 : 0 ≤ M1 := by
    apply Finset.sum_nonneg
    intro ρ hρ
    have hMr : 0 ≤ Mloc ρ := hMloc ρ
    have hr : 0 < r ρ := hr0 ρ
    positivity
  refine ⟨max M0 M1, le_trans hM0nn (le_max_left _ _), ?_⟩
  intro z hz1 hz2 hz3
  have hzK : z ∈ K0 := by
    change z ∈ RectTest.closedRect (1 / 2) (1 / 2 + η / 4) T
    simp only [RectTest.closedRect, Set.mem_setOf_eq]
    have h3 := abs_le.mp hz3
    exact ⟨le_of_lt hz1, hz2, by linarith, by linarith⟩
  by_cases hzB : z ∈ B
  · -- z lies in a ball around some ρ ∈ critZeros T
    rw [Set.mem_iUnion₂] at hzB
    obtain ⟨ρ, hρ, hzball⟩ := hzB
    have hzne : z ≠ ρ := by
      intro h
      rw [h] at hz1
      rw [(mem_critZeros.mp hρ).2] at hz1
      linarith
    have hzρ : ‖z - ρ‖ < r ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzball
    have hdecomp : Glit g T z =
        (Flit g z + (zeroMult ρ * Phi g ρ) / (z - ρ)) +
          ∑ ρ' ∈ (critZeros T).erase ρ, (zeroMult ρ' * Phi g ρ') / (z - ρ') := by
      simp only [Glit]
      rw [← Finset.add_sum_erase (critZeros T) (fun ρ' => (zeroMult ρ' * Phi g ρ') / (z - ρ')) hρ]
      ring
    rw [hdecomp]
    have h1 : ‖Flit g z + (zeroMult ρ * Phi g ρ) / (z - ρ)‖ ≤ Mloc ρ :=
      hlocb ρ hρ z hzne hzρ
    have h2 : ‖∑ ρ' ∈ (critZeros T).erase ρ, (zeroMult ρ' * Phi g ρ') / (z - ρ')‖ ≤
        Sbound / r ρ := by
      have hterm : ∀ ρ' ∈ (critZeros T).erase ρ,
          ‖(zeroMult ρ' * Phi g ρ') / (z - ρ')‖ ≤ ‖zeroMult ρ' * Phi g ρ'‖ / r ρ := by
        intro ρ' hρ'
        have hρ'C : ρ' ∈ critZeros T := Finset.mem_of_mem_erase hρ'
        have hne : ρ' ≠ ρ := (Finset.mem_erase.mp hρ').1
        have hsep' : 2 * r ρ ≤ ‖ρ - ρ'‖ := hsep ρ hρ ρ' hρ'C hne
        have hden : r ρ ≤ ‖z - ρ'‖ := by
          have htri : ‖ρ - ρ'‖ ≤ ‖ρ - z‖ + ‖z - ρ'‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (ρ - z) (z - ρ')
          have h1' : ‖ρ - z‖ = ‖z - ρ‖ := norm_sub_rev _ _
          linarith
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (hr0 ρ) hden
      calc ‖∑ ρ' ∈ (critZeros T).erase ρ, (zeroMult ρ' * Phi g ρ') / (z - ρ')‖
          ≤ ∑ ρ' ∈ (critZeros T).erase ρ, ‖(zeroMult ρ' * Phi g ρ') / (z - ρ')‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ' ∈ (critZeros T).erase ρ, ‖zeroMult ρ' * Phi g ρ'‖ / r ρ :=
            Finset.sum_le_sum hterm
        _ = (∑ ρ' ∈ (critZeros T).erase ρ, ‖zeroMult ρ' * Phi g ρ'‖) / r ρ := by
            rw [Finset.sum_div]
        _ ≤ Sbound / r ρ := by
            apply div_le_div_of_nonneg_right _ (le_of_lt (hr0 ρ))
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ρ _)
              (fun _ _ _ => norm_nonneg _)
    have h3 : Mloc ρ + Sbound / r ρ ≤ M1 := by
      apply Finset.single_le_sum (f := fun ρ => Mloc ρ + Sbound / r ρ)
      · intro ρ' hρ'
        have h := hMloc ρ'
        have hr := hr0 ρ'
        positivity
      · exact hρ
    calc ‖(Flit g z + (zeroMult ρ * Phi g ρ) / (z - ρ)) +
          ∑ ρ' ∈ (critZeros T).erase ρ, (zeroMult ρ' * Phi g ρ') / (z - ρ')‖
        ≤ ‖Flit g z + (zeroMult ρ * Phi g ρ) / (z - ρ)‖ +
            ‖∑ ρ' ∈ (critZeros T).erase ρ, (zeroMult ρ' * Phi g ρ') / (z - ρ')‖ :=
          norm_add_le _ _
      _ ≤ Mloc ρ + Sbound / r ρ := add_le_add h1 h2
      _ ≤ M1 := h3
      _ ≤ max M0 M1 := le_max_right _ _
  · have hmem : z ∈ K0 \ B := ⟨hzK, hzB⟩
    have h := hM0 z hmem
    exact le_trans h (le_max_left _ _)

end WeilCSM
