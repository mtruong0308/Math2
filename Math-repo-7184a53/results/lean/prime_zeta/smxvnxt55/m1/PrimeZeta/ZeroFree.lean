/-
  The zero-free half-plane of the prime zeta function (Theorem 3.3 of the
  KK deep-dive paper, first part).

  Let `P(σ)` be the real prime zeta function.  We prove that there is a unique
  `σ_* ∈ (1, ∞)` with `P(σ_*) = 2^{1 - σ_*}`, and that `P(s) ≠ 0` for
  `Re s ≥ σ_*`.  The proof uses the pointwise inequality
  `|P(s) - 2^{-s}| ≤ P(σ) - 2^{-σ}` and the strict monotonicity of
  `h(σ) = 2^{σ-1} P(σ) = (1/2) ∑_p (2/p)^σ`.
-/
import PrimeZeta.Defs

open Complex Filter Topology
open scoped Topology BigOperators

namespace PrimeZeta

/-! ### The threshold function `h(σ) = 2^{σ-1} P(σ)` -/

/-- `hSeries σ = ∑_p (2/p)^σ = 2^σ P(σ)`. -/
noncomputable def hSeries (σ : ℝ) : ℝ := ∑' p : Nat.Primes, (2 / (p : ℝ)) ^ σ

/-- `h σ = 2^{σ-1} P(σ)`. -/
noncomputable def h (σ : ℝ) : ℝ := (2 : ℝ) ^ (σ - 1) * Preal σ

lemma summable_hSeries {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => (2 / (p : ℝ)) ^ σ) := by
  have h := (summable_Preal hσ).mul_left ((2 : ℝ) ^ σ)
  refine h.congr fun p => ?_
  rw [Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv, Real.rpow_neg (by positivity)]

lemma h_eq_half_hSeries (σ : ℝ) : h σ = (1 / 2) * hSeries σ := by
  rw [h, hSeries, Preal, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv, Real.rpow_neg (by positivity)]
  have h2 : (2 : ℝ) ^ σ = 2 * 2 ^ (σ - 1) := by
    conv_lhs => rw [show σ = (1 : ℝ) + (σ - 1) by ring]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h2]
  ring

lemma hSeries_strictAntiOn : StrictAntiOn hSeries (Set.Ioi 1) := by
  intro a ha b hb hab
  have hs1 := summable_hSeries ha
  have hs2 := summable_hSeries hb
  have hle : (fun p : Nat.Primes => (2 / (p : ℝ)) ^ b) ≤
      fun p : Nat.Primes => (2 / (p : ℝ)) ^ a := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hx0 : 0 < (2 : ℝ) / (p : ℝ) := by positivity
    have hx1 : (2 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hp2
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (le_of_lt hab)
  have hlt : (fun p : Nat.Primes => (2 / (p : ℝ)) ^ b) ⟨3, Nat.prime_three⟩ <
      (fun p : Nat.Primes => (2 / (p : ℝ)) ^ a) ⟨3, Nat.prime_three⟩ := by
    simp only
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hab
  exact Summable.tsum_lt_tsum hle hlt hs2 hs1

lemma h_strictAntiOn : StrictAntiOn h (Set.Ioi 1) := by
  intro a ha b hb hab
  have := hSeries_strictAntiOn ha hb hab
  simp only [h_eq_half_hSeries]
  linarith

lemma continuousOn_h : ContinuousOn h (Set.Ioi 1) := by
  have h1 : ContinuousOn (fun σ : ℝ => (2 : ℝ) ^ (σ - 1)) (Set.Ioi 1) :=
    ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
      (continuous_id.sub continuous_const)).continuousOn
  exact h1.mul continuousOn_Preal

/-! ### Limits of `P(σ)` at `1^+` and at `+∞` -/

lemma tendsto_sum_primes_one_div_atTop :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) atTop atTop := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (if n.Prime then (1 : ℝ) / n else 0) := by
    intro n
    split_ifs with h
    · positivity
    · exact le_rfl
  have hnot : ¬ Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / n else 0) := by
    intro hs
    apply Nat.Primes.not_summable_one_div
    have hind : Summable (Set.indicator {n : ℕ | Nat.Prime n} (fun n : ℕ => (1 : ℝ) / n)) := by
      refine hs.congr fun n => ?_
      by_cases hp : Nat.Prime n <;> simp [hp, Set.indicator]
    exact (summable_subtype_iff_indicator (f := fun n : ℕ => (1 : ℝ) / n)
      (s := {n : ℕ | Nat.Prime n})).mpr hind
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hnot
  refine htend.congr fun N => ?_
  rw [Finset.sum_filter]

lemma Preal_tendsto_nhdsGT_one : Tendsto Preal (𝓝[>] (1 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have htend := tendsto_sum_primes_one_div_atTop
  rw [Filter.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (2 * max B 0 + 1))
  set M : ℕ := N + 1 with hMdef
  set S : Finset ℕ := (Finset.range M).filter Nat.Prime with hSdef
  have hMposN : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMposN
  have hS_large : 2 * max B 0 + 1 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := hN M (by omega)
  have hS_nonneg : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  -- the comparison factor `M^{-(σ-1)}` tends to `1` as `σ ↓ 1`
  have hfac : Tendsto (fun σ : ℝ => (M : ℝ) ^ (-(σ - 1))) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun σ : ℝ => (M : ℝ) ^ (-(σ - 1))) 1 :=
      ((Real.continuous_const_rpow (ne_of_gt hMpos)).comp
        (continuous_neg.comp (continuous_id.sub continuous_const))).continuousAt
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), (3 / 4 : ℝ) ≤ (M : ℝ) ^ (-(σ - 1)) :=
    hfac.eventually (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have hev2 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), σ < 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hev, hev2, self_mem_nhdsWithin] with σ hσfac hσ2 hσ1
  have hσ1' : (1 : ℝ) < σ := hσ1
  have htsum_eq : Preal σ = ∑' n : ℕ, (if Nat.Prime n then (n : ℝ) ^ (-σ) else 0) := by
    rw [Preal]
    change ∑' p : {n : ℕ // Nat.Prime n}, ((p : ℕ) : ℝ) ^ (-σ) = _
    have hind : (fun n : ℕ => if Nat.Prime n then (n : ℝ) ^ (-σ) else 0) =
        {n : ℕ | Nat.Prime n}.indicator (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      funext n
      by_cases h : Nat.Prime n <;> simp [Set.indicator, h]
    rw [hind, ← tsum_subtype]
    refine tsum_congr fun p => ?_
    simp
  have hsumm : Summable (fun n : ℕ => if Nat.Prime n then (n : ℝ) ^ (-σ) else 0) := by
    have h := (summable_subtype_iff_indicator (f := fun n : ℕ => (n : ℝ) ^ (-σ))
      (s := {n : ℕ | Nat.Prime n})).mp (summable_Preal hσ1')
    refine h.congr fun n => ?_
    by_cases hp : Nat.Prime n <;> simp [Set.indicator, hp]
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) * (M : ℝ) ^ (-(σ - 1)) ≤ Preal σ := by
    rw [htsum_eq]
    refine le_trans ?_ (hsumm.sum_le_tsum S (fun n _ => by split_ifs <;> positivity))
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_lt : p < M := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hle : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt hp_lt)
    have hsplit : (p : ℝ) ^ (-σ) = (1 : ℝ) / (p : ℝ) * (p : ℝ) ^ (-(σ - 1)) := by
      rw [show -σ = (-1 : ℝ) + (-(σ - 1)) by ring, Real.rpow_add hp_pos,
        Real.rpow_neg_one]
      ring
    have hge : (M : ℝ) ^ (-(σ - 1)) ≤ (p : ℝ) ^ (-(σ - 1)) := by
      have e1 : (p : ℝ) ^ (σ - 1) ≤ (M : ℝ) ^ (σ - 1) :=
        Real.rpow_le_rpow (by positivity) hle (by linarith)
      calc (M : ℝ) ^ (-(σ - 1)) = ((M : ℝ) ^ (σ - 1))⁻¹ := Real.rpow_neg (by positivity) _
        _ ≤ ((p : ℝ) ^ (σ - 1))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact e1
        _ = (p : ℝ) ^ (-(σ - 1)) := (Real.rpow_neg (by positivity) _).symm
    rw [if_pos hp_prime, hsplit]
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hbound : (M : ℝ) ^ (-(σ - 1)) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ Preal σ := by
    have h := hsum_le
    rw [← Finset.sum_mul] at h
    rwa [mul_comm] at h
  have hMnonneg : 0 ≤ (M : ℝ) ^ (-(σ - 1)) := Real.rpow_nonneg (by positivity) _
  have hS_bound : max B 0 + 1 / 2 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by linarith
  have hB : B ≤ (M : ℝ) ^ (-(σ - 1)) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have hmax : B ≤ max B 0 := le_max_left _ _
    have hprod : (1 / 2 : ℝ) * (max B 0 + 1 / 2) ≤
        (M : ℝ) ^ (-(σ - 1)) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      have hc : 0 ≤ max B 0 + 1 / 2 := by positivity
      have hmul := mul_le_mul hσfac hS_bound hc hMnonneg
      nlinarith
    nlinarith
  exact le_trans hB hbound

lemma h_tendsto_nhdsGT_one : Tendsto h (𝓝[>] (1 : ℝ)) atTop := by
  have hfac : Tendsto (fun σ : ℝ => (2 : ℝ) ^ (σ - 1)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun σ : ℝ => (2 : ℝ) ^ (σ - 1)) 1 :=
      ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
        (continuous_id.sub continuous_const)).continuousAt
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (σ - 1) :=
    hfac.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hhalf : Tendsto (fun σ : ℝ => (1 / 2 : ℝ) * Preal σ) (𝓝[>] (1 : ℝ)) atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) Preal_tendsto_nhdsGT_one
  refine Filter.tendsto_atTop_mono' (𝓝[>] (1 : ℝ)) ?_ hhalf
  filter_upwards [hev, self_mem_nhdsWithin] with σ hσ hσ1
  have hσ1' : (1 : ℝ) < σ := hσ1
  simp only [h]
  have hpos : 0 ≤ Preal σ := Preal_nonneg hσ1'
  nlinarith

/-! ### Limit of `h` at `+∞` -/

lemma hSeries_tendsto_atTop : Tendsto hSeries atTop (𝓝 1) := by
  set b : Nat.Primes := ⟨2, Nat.prime_two⟩
  let T : ℝ → ℝ := fun σ => ∑' p : {p : Nat.Primes // p ≠ b}, (2 / ((p.1 : ℕ) : ℝ)) ^ σ
  have hT : Tendsto T atTop (𝓝 0) := by
    have hbound : Summable (fun p : {p : Nat.Primes // p ≠ b} => (2 / ((p.1 : ℕ) : ℝ)) ^ (2 : ℝ)) :=
      (summable_hSeries (by norm_num : (1 : ℝ) < 2)).subtype (fun p => p ≠ b)
    have hmain : Tendsto (fun x : ℝ => ∑' k : {p : Nat.Primes // p ≠ b},
        (2 / ((k.1 : ℕ) : ℝ)) ^ x) atTop (𝓝 (∑' _k : {p : Nat.Primes // p ≠ b}, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (σ : ℝ) (p : {p : Nat.Primes // p ≠ b}) => (2 / ((p.1 : ℕ) : ℝ)) ^ σ)
        (g := fun _ : {p : Nat.Primes // p ≠ b} => (0 : ℝ))
        (bound := fun p : {p : Nat.Primes // p ≠ b} => (2 / ((p.1 : ℕ) : ℝ)) ^ (2 : ℝ))
        (𝓕 := atTop) hbound ?_ ?_
      · intro p
        have hp2 : (2 : ℝ) / ((p.1 : ℕ) : ℝ) < 1 := by
          have hpp : (2 : ℕ) < (p.1 : ℕ) := by
            have h2 : 2 ≤ (p.1 : ℕ) := p.1.prop.two_le
            have hne : (p.1 : ℕ) ≠ 2 := by
              intro h
              exact p.2 (Subtype.ext (by simpa [b] using h))
            omega
          rw [div_lt_one (by positivity)]
          exact_mod_cast hpp
        have hp0 : -1 < (2 : ℝ) / ((p.1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ (2 : ℝ) / ((p.1 : ℕ) : ℝ) := by positivity
          linarith
        exact tendsto_rpow_atTop_of_base_lt_one _ hp0 hp2
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ p
        have hp2 : (2 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.prop.two_le
        have hx0 : 0 < (2 : ℝ) / ((p.1 : ℕ) : ℝ) := by positivity
        have hx1 : (2 : ℝ) / ((p.1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact hp2
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hx0) _)]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hσ
    simpa [T] using hmain
  have hsplit : ∀ᶠ σ : ℝ in atTop, hSeries σ = 1 + T σ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
    have hsum := summable_hSeries hσ
    change (∑' p : Nat.Primes, (2 / (p : ℝ)) ^ σ) = 1 + T σ
    rw [hsum.tsum_eq_add_tsum_ite b]
    have hfb : (2 / ((b : Nat.Primes) : ℝ)) ^ σ = 1 := by
      have : ((b : Nat.Primes) : ℝ) = 2 := by simp [b]
      rw [this]
      norm_num
    rw [hfb]
    congr 1
    change (∑' p : Nat.Primes, if p = b then 0 else (2 / (p : ℝ)) ^ σ) = T σ
    have hind : (fun p : Nat.Primes => if p = b then 0 else (2 / (p : ℝ)) ^ σ) =
        {p : Nat.Primes | p ≠ b}.indicator (fun p : Nat.Primes => (2 / (p : ℝ)) ^ σ) := by
      funext p
      by_cases hp : p = b <;> simp [Set.indicator, hp]
    rw [hind, ← tsum_subtype]
    refine tsum_congr fun p => ?_
    simp
  have hlim : Tendsto (fun σ : ℝ => 1 + T σ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hT
  exact hlim.congr' (hsplit.mono fun σ hσ => hσ.symm)

lemma h_tendsto_atTop : Tendsto h atTop (𝓝 (1 / 2)) := by
  have := hSeries_tendsto_atTop.const_mul (1 / 2 : ℝ)
  change Tendsto (fun σ : ℝ => h σ) atTop (𝓝 (1 / 2))
  simpa [h_eq_half_hSeries] using this

/-! ### Existence and uniqueness of the threshold `σ_*` -/

lemma exists_sigmaStar : ∃ σ : ℝ, 1 < σ ∧ h σ = 1 := by
  have ha_ex : ∃ a : ℝ, 1 < a ∧ 1 < h a := by
    have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), (1 : ℝ) < h σ :=
      h_tendsto_nhdsGT_one.eventually (Ioi_mem_atTop 1)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨1 + ε / 2, by linarith, ?_⟩
    exact hε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      (by rw [Set.mem_Ioi]; linarith)
  obtain ⟨a, ha1, ha2⟩ := ha_ex
  have hb_ex : ∃ b : ℝ, a < b ∧ h b < 1 := by
    have hev : ∀ᶠ σ : ℝ in atTop, h σ < 1 :=
      h_tendsto_atTop.eventually (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rcases Filter.eventually_atTop.mp hev with ⟨b₀, hb₀⟩
    refine ⟨max b₀ a + 1, by linarith [le_max_right b₀ a], hb₀ _ ?_⟩
    linarith [le_max_left b₀ a]
  obtain ⟨b, hab, hb1⟩ := hb_ex
  have hcont : ContinuousOn h (Set.Icc a b) :=
    continuousOn_h.mono (fun x hx => by
      rw [Set.mem_Ioi]
      exact lt_of_lt_of_le ha1 hx.1)
  have hmem : (1 : ℝ) ∈ Set.Icc (h b) (h a) := ⟨le_of_lt hb1, le_of_lt ha2⟩
  obtain ⟨σ, hσmem, hσeq⟩ := intermediate_value_Icc' (le_of_lt hab) hcont hmem
  exact ⟨σ, lt_of_lt_of_le ha1 hσmem.1, hσeq⟩

/-- The unique root `σ_*` of `P(σ) = 2^{1-σ}`. -/
noncomputable def sigmaStar : ℝ := Classical.choose exists_sigmaStar

lemma sigmaStar_gt_one : 1 < sigmaStar := (Classical.choose_spec exists_sigmaStar).1

lemma h_sigmaStar : h sigmaStar = 1 := (Classical.choose_spec exists_sigmaStar).2

lemma Preal_sigmaStar : Preal sigmaStar = (2 : ℝ) ^ (1 - sigmaStar) := by
  have hmul : Preal sigmaStar * (2 : ℝ) ^ (sigmaStar - 1) = 1 := by
    rw [mul_comm]
    exact h_sigmaStar
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (sigmaStar - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have heq : (2 : ℝ) ^ (1 - sigmaStar) = ((2 : ℝ) ^ (sigmaStar - 1))⁻¹ := by
    rw [show (1 : ℝ) - sigmaStar = -(sigmaStar - 1) by ring, Real.rpow_neg (by norm_num)]
  rw [heq]
  exact eq_inv_of_mul_eq_one_left hmul

lemma sigmaStar_unique {σ : ℝ} (hσ : 1 < σ) (heq : Preal σ = (2 : ℝ) ^ (1 - σ)) :
    σ = sigmaStar := by
  have hσh : h σ = 1 := by
    rw [h, heq]
    rw [show (1 : ℝ) - σ = -(σ - 1) by ring, Real.rpow_neg (by norm_num)]
    exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
  have hs : h sigmaStar = 1 := h_sigmaStar
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h_strictAntiOn hσ sigmaStar_gt_one hlt
    rw [hs, hσh] at this
    exact lt_irrefl _ this
  · have := h_strictAntiOn sigmaStar_gt_one hσ hgt
    rw [hs, hσh] at this
    exact lt_irrefl _ this

/-! ### The pointwise inequality `|P(s) - 2^{-s}| ≤ P(σ) - 2^{-σ}` -/

lemma P_sub_two_cpow_eq {s : ℂ} (hs : 1 < s.re) (b : Nat.Primes) (hb : (b : ℕ) = 2) :
    P s - (2 : ℂ) ^ (-s) =
      ∑' p : Nat.Primes, if p = b then 0 else (((p : ℕ) : ℂ)) ^ (-s) := by
  have h := (summable_P hs).tsum_eq_add_tsum_ite b
  rw [P, h]
  have hb' : (((b : ℕ) : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) := by
    rw [hb]; norm_num
  rw [hb']
  ring

lemma tsum_ite_eq_subtype_complex (f : Nat.Primes → ℂ) (b : Nat.Primes) :
    (∑' p : Nat.Primes, if p = b then 0 else f p) =
      ∑' p : {p : Nat.Primes // p ≠ b}, f p.1 := by
  have hind : (fun p : Nat.Primes => if p = b then 0 else f p) =
      {p : Nat.Primes | p ≠ b}.indicator f := by
    funext p; by_cases hp : p = b <;> simp [Set.indicator, hp]
  rw [hind]
  exact (tsum_subtype {p : Nat.Primes | p ≠ b} f).symm

lemma tsum_ite_eq_subtype_real (f : Nat.Primes → ℝ) (b : Nat.Primes) :
    (∑' p : Nat.Primes, if p = b then 0 else f p) =
      ∑' p : {p : Nat.Primes // p ≠ b}, f p.1 := by
  have hind : (fun p : Nat.Primes => if p = b then 0 else f p) =
      {p : Nat.Primes | p ≠ b}.indicator f := by
    funext p; by_cases hp : p = b <;> simp [Set.indicator, hp]
  rw [hind]
  exact (tsum_subtype {p : Nat.Primes | p ≠ b} f).symm

lemma abs_P_sub_two_cpow_le {s : ℂ} (hs : 1 < s.re) :
    ‖P s - (2 : ℂ) ^ (-s)‖ ≤ Preal s.re - (2 : ℝ) ^ (-s.re) := by
  set b : Nat.Primes := ⟨2, Nat.prime_two⟩ with hbdef
  have hb : (b : ℕ) = 2 := rfl
  rw [P_sub_two_cpow_eq hs b hb, tsum_ite_eq_subtype_complex]
  have hbound : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s.re)) := summable_Preal hs
  have hbound' : Summable (fun p : {p : Nat.Primes // p ≠ b} => ((p.1 : ℕ) : ℝ) ^ (-s.re)) :=
    hbound.subtype (fun p => p ≠ b)
  have hsumm_norm : Summable (fun p : {p : Nat.Primes // p ≠ b} => ‖(((p.1 : ℕ) : ℂ)) ^ (-s)‖) := by
    refine hbound'.congr fun p => ?_
    exact (norm_P_term s p.1).symm
  calc ‖∑' p : {p : Nat.Primes // p ≠ b}, (((p.1 : ℕ) : ℂ)) ^ (-s)‖
      ≤ ∑' p : {p : Nat.Primes // p ≠ b}, ‖(((p.1 : ℕ) : ℂ)) ^ (-s)‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' p : {p : Nat.Primes // p ≠ b}, ((p.1 : ℕ) : ℝ) ^ (-s.re) := by
        refine tsum_congr fun p => ?_
        exact norm_P_term s p.1
    _ = Preal s.re - (2 : ℝ) ^ (-s.re) := by
        rw [Preal]
        have h := (summable_Preal hs).tsum_eq_add_tsum_ite b
        have hfc : (((b : ℕ) : ℝ)) ^ (-s.re) = (2 : ℝ) ^ (-s.re) := by rw [hb]; norm_num
        rw [h, hfc, ← tsum_ite_eq_subtype_real (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s.re)) b]
        ring

/-! ### The boundary case `Re s = σ_*` -/

lemma log_relation_int {k l : ℤ}
    (h : (k : ℝ) * Real.log (7 / 3) = (l : ℝ) * Real.log (5 / 3)) : k = 0 := by
  by_contra hk0
  have hkpos : 0 < k.natAbs := by
    rw [Nat.pos_iff_ne_zero, Int.natAbs_ne_zero]; exact hk0
  have hlog7 : 0 < Real.log (7 / 3) := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log (5 / 3) := Real.log_pos (by norm_num)
  have hl0 : l ≠ 0 := by
    intro hl
    rw [hl] at h
    simp only [Int.cast_zero, zero_mul] at h
    have : (k : ℝ) = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact absurd h' (ne_of_gt hlog7)
    exact hk0 (by exact_mod_cast this)
  have hlpos : 0 < l.natAbs := by
    rw [Nat.pos_iff_ne_zero, Int.natAbs_ne_zero]; exact hl0
  have habs : (k.natAbs : ℝ) * Real.log (7 / 3) = (l.natAbs : ℝ) * Real.log (5 / 3) := by
    have h1 : |(k : ℝ) * Real.log (7 / 3)| = |(l : ℝ) * Real.log (5 / 3)| := by rw [h]
    rw [abs_mul, abs_mul, abs_of_pos hlog7, abs_of_pos hlog5] at h1
    rwa [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h1
  have hexp : Real.exp ((k.natAbs : ℝ) * Real.log (7 / 3)) =
      Real.exp ((l.natAbs : ℝ) * Real.log (5 / 3)) := by rw [habs]
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 7 / 3),
    Real.exp_log (by norm_num : (0 : ℝ) < 5 / 3)] at hexp
  rw [div_pow, div_pow] at hexp
  have h3k : ((3 : ℝ) ^ k.natAbs) ≠ 0 := by positivity
  have h3l : ((3 : ℝ) ^ l.natAbs) ≠ 0 := by positivity
  have hcross : (7 : ℝ) ^ k.natAbs * (3 : ℝ) ^ l.natAbs =
      (5 : ℝ) ^ l.natAbs * (3 : ℝ) ^ k.natAbs := by
    field_simp at hexp ⊢
    linarith
  have hnat : (7 : ℕ) ^ k.natAbs * (3 : ℕ) ^ l.natAbs =
      (5 : ℕ) ^ l.natAbs * (3 : ℕ) ^ k.natAbs := by
    exact_mod_cast hcross
  have hdvd : (5 : ℕ) ∣ 7 ^ k.natAbs * 3 ^ l.natAbs := by
    rw [hnat]
    exact dvd_mul_of_dvd_left (dvd_pow_self 5 (Nat.pos_iff_ne_zero.mp hlpos)) _
  rcases Nat.prime_five.dvd_mul.mp hdvd with h5 | h5
  · have := Nat.prime_five.dvd_of_dvd_pow h5
    norm_num at this
  · have := Nat.prime_five.dvd_of_dvd_pow h5
    norm_num at this

lemma cpow_neg_eq_exp (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n : ℂ)) ^ (-s) = Complex.exp ((-s) * ((Real.log n : ℝ) : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
    rw [← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  rw [Complex.cpow_def_of_ne_zero hnC, hlog]
  congr 1
  ring

lemma ofReal_rpow_neg_eq_exp (n : ℕ) (hn : 0 < n) (σ : ℝ) :
    (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = Complex.exp (((-σ : ℝ) : ℂ) * ((Real.log n : ℝ) : ℂ)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma exp_relation_of_ratio_eq_one {s : ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : (((n : ℂ)) ^ (-s)) * ((((m : ℝ) ^ (-s.re) : ℝ) : ℂ)) =
         (((m : ℂ)) ^ (-s)) * ((((n : ℝ) ^ (-s.re) : ℝ) : ℂ))) :
    ∃ k : ℤ, s.im * Real.log ((m : ℝ) / n) = 2 * Real.pi * k := by
  rw [cpow_neg_eq_exp n hn s, cpow_neg_eq_exp m hm s,
      ofReal_rpow_neg_eq_exp n hn s.re, ofReal_rpow_neg_eq_exp m hm s.re] at h
  rw [← Complex.exp_add, ← Complex.exp_add] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp [Complex.log_re] at him
  have hlog : Real.log ((m : ℝ) / n) = Real.log m - Real.log n := by
    rw [Real.log_div (by positivity) (by positivity)]
  rw [hlog]
  linarith

lemma boundary_ne_zero {s : ℂ} (hs : 1 < s.re) (hre : s.re = sigmaStar) : P s ≠ 0 := by
  intro hP
  set b : Nat.Primes := ⟨2, Nat.prime_two⟩ with hbdef
  have hb : (b : ℕ) = 2 := rfl
  let T := {p : Nat.Primes // p ≠ b}
  let z : T → ℂ := fun p => (((p.1 : ℕ) : ℂ)) ^ (-s)
  have hzsumm : Summable z :=
    (summable_P hs).subtype (fun p : Nat.Primes => p ≠ b)
  have hsplit : (∑' p : T, z p) = -(2 : ℂ) ^ (-s) := by
    have h := P_sub_two_cpow_eq hs b hb
    rw [tsum_ite_eq_subtype_complex] at h
    rw [hP] at h
    rw [← h]
    ring
  have hnormS : ‖∑' p : T, z p‖ = (2 : ℝ) ^ (-s.re) := by
    rw [hsplit, norm_neg]
    change ‖(((2 : ℝ) : ℂ)) ^ (-s)‖ = (2 : ℝ) ^ (-s.re)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (-s)]
    simp
  have hnorm_tsum : ‖∑' p : T, z p‖ = ∑' p : T, ‖z p‖ := by
    rw [hnormS]
    have h1 : ∑' p : T, ‖z p‖ = ∑' p : T, ((p.1 : ℕ) : ℝ) ^ (-s.re) := by
      refine tsum_congr fun p => ?_
      exact norm_P_term s p.1
    rw [h1]
    have h2 : ∑' p : T, ((p.1 : ℕ) : ℝ) ^ (-s.re) = Preal s.re - (2 : ℝ) ^ (-s.re) := by
      rw [Preal]
      have h := (summable_Preal hs).tsum_eq_add_tsum_ite b
      have hfc : (((b : ℕ) : ℝ)) ^ (-s.re) = (2 : ℝ) ^ (-s.re) := by rw [hb]; norm_num
      rw [h, hfc, ← tsum_ite_eq_subtype_real (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s.re)) b]
      ring
    rw [h2]
    have hσP : Preal s.re = (2 : ℝ) ^ (1 - s.re) := by rw [hre]; exact Preal_sigmaStar
    rw [hσP]
    have hpow : (2 : ℝ) ^ (1 - s.re) = 2 * (2 : ℝ) ^ (-s.re) := by
      rw [show (1 : ℝ) - s.re = 1 + (-s.re) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hpow]
    ring
  set S : ℂ := ∑' p : T, z p with hSdef
  have hSne : ‖S‖ ≠ 0 := by
    rw [hSdef, hnormS]; positivity
  let u : ℂ := S / ((‖S‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg S)]
    field_simp [hSne]
  have huS : (starRingEnd ℂ) u * S = ((‖S‖ : ℝ) : ℂ) := by
    dsimp only [u]
    rw [map_div₀, Complex.conj_ofReal]
    field_simp [hSne]
    rw [Complex.conj_mul']
  have hre_summ : Summable (fun p : T => ((starRingEnd ℂ) u * z p).re) := by
    refine Summable.of_norm_bounded (g := fun p : T => ‖z p‖) hzsumm.norm (fun p => ?_)
    calc ‖((starRingEnd ℂ) u * z p).re‖ = |((starRingEnd ℂ) u * z p).re| := Real.norm_eq_abs _
      _ ≤ ‖(starRingEnd ℂ) u * z p‖ := Complex.abs_re_le_norm _
      _ = ‖z p‖ := by rw [norm_mul, norm_conj, hu_norm, one_mul]
  have hdef_nonneg : ∀ p : T, 0 ≤ ‖z p‖ - ((starRingEnd ℂ) u * z p).re := by
    intro p
    have h := Complex.re_le_norm ((starRingEnd ℂ) u * z p)
    have hnorm : ‖(starRingEnd ℂ) u * z p‖ = ‖z p‖ := by
      rw [norm_mul, norm_conj, hu_norm, one_mul]
    linarith
  have hdefsumm : Summable (fun p : T => ‖z p‖ - ((starRingEnd ℂ) u * z p).re) :=
    hzsumm.norm.sub hre_summ
  have hdefsum : ∑' p : T, (‖z p‖ - ((starRingEnd ℂ) u * z p).re) = 0 := by
    rw [Summable.tsum_sub hzsumm.norm hre_summ]
    have hre_eq : (∑' p : T, ((starRingEnd ℂ) u * z p).re) = ‖S‖ := by
      rw [← Complex.re_tsum (hzsumm.mul_left _)]
      have hts : (∑' p : T, (starRingEnd ℂ) u * z p) = (starRingEnd ℂ) u * S := by
        rw [hSdef, tsum_mul_left]
      rw [hts, huS, Complex.ofReal_re]
    rw [hre_eq, ← hnorm_tsum]
    ring
  have hdef_zero : ∀ p : T, ‖z p‖ - ((starRingEnd ℂ) u * z p).re = 0 := by
    intro p
    have hle := hdefsumm.le_tsum p (fun q _ => hdef_nonneg q)
    rw [hdefsum] at hle
    have hnn := hdef_nonneg p
    linarith
  have hz_eq : ∀ p : T, z p = ((‖z p‖ : ℝ) : ℂ) * u := by
    intro p
    have hre : ((starRingEnd ℂ) u * z p).re = ‖z p‖ := by
      have := hdef_zero p; linarith
    have hnorm_w : ‖(starRingEnd ℂ) u * z p‖ = ‖z p‖ := by
      rw [norm_mul, norm_conj, hu_norm, one_mul]
    have hw : (starRingEnd ℂ) u * z p = ((‖z p‖ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hre]
      · have hsq : ‖(starRingEnd ℂ) u * z p‖ ^ 2 =
            ((starRingEnd ℂ) u * z p).re ^ 2 + ((starRingEnd ℂ) u * z p).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hnorm_w, hre] at hsq
        have him : ((starRingEnd ℂ) u * z p).im = 0 := by
          nlinarith [sq_nonneg ((starRingEnd ℂ) u * z p).im, norm_nonneg (z p)]
        simp [him]
    calc z p = u * ((starRingEnd ℂ) u * z p) := by
          rw [← mul_assoc, Complex.mul_conj u, Complex.normSq_eq_norm_sq, hu_norm]
          simp
      _ = u * ((‖z p‖ : ℝ) : ℂ) := by rw [hw]
      _ = ((‖z p‖ : ℝ) : ℂ) * u := by ring
  have hp3 : (⟨3, Nat.prime_three⟩ : Nat.Primes) ≠ b := by simp [b]
  have hp5 : (⟨5, Nat.prime_five⟩ : Nat.Primes) ≠ b := by simp [b]
  have hp7 : (⟨7, Nat.prime_seven⟩ : Nat.Primes) ≠ b := by simp [b]
  let p3 : T := ⟨⟨3, Nat.prime_three⟩, hp3⟩
  let p5 : T := ⟨⟨5, Nat.prime_five⟩, hp5⟩
  let p7 : T := ⟨⟨7, Nat.prime_seven⟩, hp7⟩
  have hz3 : z p3 = ((3 : ℂ)) ^ (-s) := by simp [z, p3]
  have hz5 : z p5 = ((5 : ℂ)) ^ (-s) := by simp [z, p5]
  have hz7 : z p7 = ((7 : ℂ)) ^ (-s) := by simp [z, p7]
  have hzn3 : ‖z p3‖ = (3 : ℝ) ^ (-s.re) := by
    have := norm_P_term s p3.1
    simpa [z, p3] using this
  have hzn5 : ‖z p5‖ = (5 : ℝ) ^ (-s.re) := by
    have := norm_P_term s p5.1
    simpa [z, p5] using this
  have hzn7 : ‖z p7‖ = (7 : ℝ) ^ (-s.re) := by
    have := norm_P_term s p7.1
    simpa [z, p7] using this
  have h1 := hz_eq p3
  have h2 := hz_eq p5
  have h3 := hz_eq p7
  rw [hzn3, hz3] at h1
  rw [hzn5, hz5] at h2
  rw [hzn7, hz7] at h3
  have hmul35 : (((3 : ℂ)) ^ (-s)) * ((((5 : ℝ) ^ (-s.re) : ℝ) : ℂ)) =
      (((5 : ℂ)) ^ (-s)) * ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by
    calc (((3 : ℂ)) ^ (-s)) * ((((5 : ℝ) ^ (-s.re) : ℝ) : ℂ))
        = ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ) * u) * ((((5 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by rw [h1]
      _ = ((((5 : ℝ) ^ (-s.re) : ℝ) : ℂ) * u) * ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by ring
      _ = (((5 : ℂ)) ^ (-s)) * ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by rw [← h2]
  have hmul37 : (((3 : ℂ)) ^ (-s)) * ((((7 : ℝ) ^ (-s.re) : ℝ) : ℂ)) =
      (((7 : ℂ)) ^ (-s)) * ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by
    calc (((3 : ℂ)) ^ (-s)) * ((((7 : ℝ) ^ (-s.re) : ℝ) : ℂ))
        = ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ) * u) * ((((7 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by rw [h1]
      _ = ((((7 : ℝ) ^ (-s.re) : ℝ) : ℂ) * u) * ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by ring
      _ = (((7 : ℂ)) ^ (-s)) * ((((3 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by rw [← h3]
  have h35 := exp_relation_of_ratio_eq_one (s := s) (n := 3) (m := 5)
    (by norm_num) (by norm_num) hmul35
  have h37 := exp_relation_of_ratio_eq_one (s := s) (n := 3) (m := 7)
    (by norm_num) (by norm_num) hmul37
  obtain ⟨k, hk⟩ := h35
  obtain ⟨l, hl⟩ := h37
  norm_num at hk hl
  by_cases ht : s.im = 0
  · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [ht])
    rw [hs_eq, P_ofReal] at hP
    have hpos : 0 < Preal s.re := Preal_pos hs
    exact (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)) hP
  · have hlog53 : Real.log (5 / 3) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hlog73 : Real.log (7 / 3) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hrel : (k : ℝ) * Real.log (7 / 3) = (l : ℝ) * Real.log (5 / 3) := by
      have h2pi : (2 * Real.pi) ≠ 0 := by positivity
      have heq : (2 * Real.pi) * ((k : ℝ) * Real.log (7 / 3)) =
          (2 * Real.pi) * ((l : ℝ) * Real.log (5 / 3)) := by
        calc (2 * Real.pi) * ((k : ℝ) * Real.log (7 / 3))
            = (s.im * Real.log (5 / 3)) * Real.log (7 / 3) := by rw [hk]; ring
          _ = (s.im * Real.log (7 / 3)) * Real.log (5 / 3) := by ring
          _ = (2 * Real.pi * (l : ℝ)) * Real.log (5 / 3) := by rw [hl]
          _ = (2 * Real.pi) * ((l : ℝ) * Real.log (5 / 3)) := by ring
      exact mul_left_cancel₀ h2pi heq
    have hk0 : k = 0 := log_relation_int hrel
    rw [hk0] at hk
    simp only [Int.cast_zero, mul_zero] at hk
    rcases mul_eq_zero.mp hk with h0 | h0
    · exact ht h0
    · exact hlog53 h0

/-! ### The zero-free half-plane -/

/-- **Theorem 3.3 (zero-free half-plane)**: `P` is zero-free in `Re s ≥ σ_*`, where
`σ_*` is the unique root of `P(σ) = 2^{1-σ}`. -/
theorem primeZeta_ne_zero_of_sigmaStar_le {s : ℂ} (hs : sigmaStar ≤ s.re) : P s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · have h1 : 1 < s.re := lt_trans sigmaStar_gt_one hlt
    have hh : (2 : ℝ) ^ (s.re - 1) * Preal s.re < 1 := by
      have := h_strictAntiOn sigmaStar_gt_one h1 hlt
      rwa [h_sigmaStar] at this
    have hPbound : Preal s.re < (2 : ℝ) ^ (1 - s.re) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 - s.re) := Real.rpow_pos_of_pos (by norm_num) _
      have hident : (2 : ℝ) ^ (s.re - 1) * (2 : ℝ) ^ (1 - s.re) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hmul := mul_lt_mul_of_pos_left hh h2pos
      have hcollapse : (2 : ℝ) ^ (1 - s.re) * ((2 : ℝ) ^ (s.re - 1) * Preal s.re) =
          Preal s.re := by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (1 - s.re)) ((2 : ℝ) ^ (s.re - 1)), hident, one_mul]
      rw [hcollapse] at hmul
      simpa using hmul
    have hbound := abs_P_sub_two_cpow_le h1
    have hnorm2 : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
      change ‖(((2 : ℝ) : ℂ)) ^ (-s)‖ = (2 : ℝ) ^ (-s.re)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) (-s)]
      simp
    have hge : (2 : ℝ) ^ (-s.re) ≤ ‖P s - (2 : ℂ) ^ (-s)‖ + ‖P s‖ := by
      have h2 : ‖(2 : ℂ) ^ (-s)‖ = ‖P s - (P s - (2 : ℂ) ^ (-s))‖ := by
        congr 1
        ring
      rw [← hnorm2, h2]
      calc ‖P s - (P s - (2 : ℂ) ^ (-s))‖ ≤ ‖P s‖ + ‖P s - (2 : ℂ) ^ (-s)‖ :=
            norm_sub_le _ _
        _ = ‖P s - (2 : ℂ) ^ (-s)‖ + ‖P s‖ := by ring
    have hpow : (2 : ℝ) ^ (1 - s.re) = 2 * (2 : ℝ) ^ (-s.re) := by
      rw [show (1 : ℝ) - s.re = 1 + (-s.re) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hpos : 0 < ‖P s‖ := by linarith
    exact norm_pos_iff.mp hpos
  · exact boundary_ne_zero (by rw [← heq]; exact sigmaStar_gt_one) heq.symm
