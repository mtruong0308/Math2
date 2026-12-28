import Hom

set_option maxHeartbeats 900000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

lemma sigT_U (P : PellData) (x : Torus) :
    sigT (U P x) = Uinv P (sigT x) := by
  ext <;> simp [sigT, U, Uinv, smul_add, add_smul] <;> abel

lemma U_sigT (P : PellData) (x : Torus) :
    U P (sigT x) = sigT (Uinv P x) := by
  ext <;> simp [sigT, U, Uinv, smul_add, add_smul] <;> abel

lemma U_iter_Uinv (P : PellData) {k : ℕ} (hk : 1 ≤ k) (y : Torus) :
    (U P)^[k] (Uinv P y) = (U P)^[k - 1] y := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hm, show (m + 1) - 1 = m by omega, Function.iterate_succ_apply, U_Uinv]

lemma sum_iter_Uinv (P : PellData) (f : Torus → ℝ) (m : ℕ) (w : Torus) :
    (∑ k ∈ Finset.range (m + 1), f ((U P)^[k] (Uinv P w))) =
      f (Uinv P w) + ∑ k ∈ Finset.range m, f ((U P)^[k] w) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hterm : f ((U P)^[m + 1] (Uinv P w)) = f ((U P)^[m] w) := by
        simpa using congrArg f (U_iter_Uinv P (by omega : 1 ≤ m + 1) w)
      rw [hterm]
      ring

lemma B_shift_eq (P : PellData) (K : ℕ) (hK : 1 ≤ K) (θ : Torus) :
    B P K (U P θ) - B P K θ =
      (1 / (K : ℝ)) *
        (((H P ((U P)^[K] θ)).re - (H P θ).re) +
          ((H P (Uinv P (sigT θ))).re -
            (H P ((U P)^[K - 1] (sigT θ))).re)) := by
  unfold B
  simp_rw [Complex.add_re]
  have hfirst : (∑ k ∈ Finset.range K, (H P ((U P)^[k] (U P θ))).re) -
      (∑ k ∈ Finset.range K, (H P ((U P)^[k] θ)).re) =
      (H P ((U P)^[K] θ)).re - (H P θ).re := by
    have hstep : ∀ k : ℕ, (H P ((U P)^[k] (U P θ))).re =
        (H P ((U P)^[(k + 1)] θ)).re := by
      intro k
      rw [Function.iterate_succ_apply]
    simp_rw [hstep]
    have hsub := Finset.sum_range_sub (fun k : ℕ => (H P ((U P)^[k] θ)).re) K
    rw [Finset.sum_sub_distrib] at hsub
    simpa using hsub
  have hsecond : (∑ k ∈ Finset.range K, (H P ((U P)^[k] (sigT (U P θ)))).re) -
      (∑ k ∈ Finset.range K, (H P ((U P)^[k] (sigT θ))).re) =
      (H P (Uinv P (sigT θ))).re -
        (H P ((U P)^[K - 1] (sigT θ))).re := by
    rw [sigT_U P θ]
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rw [hm, show m + 1 - 1 = m by omega]
    rw [sum_iter_Uinv P (fun x => (H P x).re) m (sigT θ), Finset.sum_range_succ]
    ring
  have hsumdiff : (∑ k ∈ Finset.range K,
      ((H P ((U P)^[k] (U P θ))).re +
        (H P ((U P)^[k] (sigT (U P θ)))).re)) -
      (∑ k ∈ Finset.range K,
      ((H P ((U P)^[k] θ)).re +
        (H P ((U P)^[k] (sigT θ))).re)) =
      ((H P ((U P)^[K] θ)).re - (H P θ).re) +
      ((H P (Uinv P (sigT θ))).re -
        (H P ((U P)^[K - 1] (sigT θ))).re) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hfirst, hsecond]
  rw [← mul_sub, hsumdiff]
  rw [one_div]

lemma B_shift_bound (P : PellData) (K : ℕ) (hK : 1 ≤ K) (θ : Torus) :
    |B P K (U P θ) - B P K θ| ≤
      4 * (zeta6 * P.W) / (K : ℝ) := by
  rw [B_shift_eq P K hK θ]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hC : 0 ≤ zeta6 * P.W := by
    have hz : (0:ℝ) < zeta6 := zeta6_pos
    exact mul_nonneg hz.le P.W_pos.le
  have hbound : ∀ x : Torus, |(H P x).re| ≤ zeta6 * P.W := by
    intro x
    exact le_trans (Complex.abs_re_le_norm (H P x)) (norm_H_le P x)
  have h1 : |(H P ((U P)^[K] θ)).re - (H P θ).re| ≤ 2 * (zeta6 * P.W) := by
    calc |(H P ((U P)^[K] θ)).re - (H P θ).re|
        ≤ |(H P ((U P)^[K] θ)).re| + |(H P θ).re| := abs_sub _ _
      _ ≤ _ := by nlinarith [hbound ((U P)^[K] θ), hbound θ]
  have h2 : |(H P (Uinv P (sigT θ))).re -
      (H P ((U P)^[K - 1] (sigT θ))).re| ≤ 2 * (zeta6 * P.W) := by
    calc |(H P (Uinv P (sigT θ))).re -
          (H P ((U P)^[K - 1] (sigT θ))).re|
        ≤ |(H P (Uinv P (sigT θ))).re| +
          |(H P ((U P)^[K - 1] (sigT θ))).re| := abs_sub _ _
      _ ≤ _ := by nlinarith [hbound (Uinv P (sigT θ)), hbound ((U P)^[K - 1] (sigT θ))]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hKpos)]
  have hsum : |((H P ((U P)^[K] θ)).re - (H P θ).re) +
      ((H P (Uinv P (sigT θ))).re -
        (H P ((U P)^[K - 1] (sigT θ))).re)| ≤
      4 * (zeta6 * P.W) := by
    calc |((H P ((U P)^[K] θ)).re - (H P θ).re) +
          ((H P (Uinv P (sigT θ))).re -
            (H P ((U P)^[K - 1] (sigT θ))).re)|
        ≤ |(H P ((U P)^[K] θ)).re - (H P θ).re| +
          |(H P (Uinv P (sigT θ))).re -
            (H P ((U P)^[K - 1] (sigT θ))).re| := abs_add_le _ _
      _ ≤ 2 * (zeta6 * P.W) + 2 * (zeta6 * P.W) := add_le_add h1 h2
      _ = _ := by ring
  calc (1 / (K : ℝ)) * |((H P ((U P)^[K] θ)).re - (H P θ).re) +
        ((H P (Uinv P (sigT θ))).re -
          (H P ((U P)^[K - 1] (sigT θ))).re)|
      ≤ (1 / (K : ℝ)) * (4 * (zeta6 * P.W)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * (zeta6 * P.W) / (K : ℝ) := by ring

lemma B_bound (P : PellData) (K : ℕ) (θ : Torus) :
    |B P K θ| ≤ 2 * (zeta6 * P.W) := by
  by_cases hK : K = 0
  · subst K
    simp [B]
    have hz : (0:ℝ) < zeta6 := zeta6_pos
    have hW : 0 < P.W := P.W_pos
    positivity
  · have hKpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero hK)
    unfold B
    rw [abs_mul, abs_inv, abs_of_pos hKpos]
    have hC : 0 ≤ zeta6 * P.W := by
      have hz : (0:ℝ) < zeta6 := zeta6_pos
      exact mul_nonneg hz.le P.W_pos.le
    have hterm : ∀ k ∈ Finset.range K,
        |(H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re| ≤
          2 * (zeta6 * P.W) := by
      intro k hk
      have h1 : |(H P ((U P)^[k] θ)).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      have h2 : |(H P ((U P)^[k] (sigT θ))).re| ≤ zeta6 * P.W :=
        le_trans (Complex.abs_re_le_norm _) (norm_H_le P _)
      calc |(H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re|
          ≤ |(H P ((U P)^[k] θ)).re| + |(H P ((U P)^[k] (sigT θ))).re| :=
            abs_add_le _ _
        _ ≤ 2 * (zeta6 * P.W) := by nlinarith
    have hsum : |∑ k ∈ Finset.range K,
        ((H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re)| ≤
        (K : ℝ) * (2 * (zeta6 * P.W)) := by
      calc |∑ k ∈ Finset.range K,
            ((H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re)|
          ≤ ∑ k ∈ Finset.range K,
            |(H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, 2 * (zeta6 * P.W) :=
            Finset.sum_le_sum hterm
        _ = (K : ℝ) * (2 * (zeta6 * P.W)) := by simp
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K,
          ((H P ((U P)^[k] θ)).re + (H P ((U P)^[k] (sigT θ))).re)|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * (zeta6 * P.W))) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)
      _ = 2 * (zeta6 * P.W) := by field_simp [hKpos.ne']

lemma tendsto_eventually_abs_lt' {α : Type*} {l : Filter α} {f : α → ℝ} {c η : ℝ}
    (h : Tendsto f l (𝓝 c)) (hη : 0 < η) : ∀ᶠ x in l, |f x - c| < η := by
  rcases (tendsto_order.1 h) with ⟨hlo, hhi⟩
  filter_upwards [hlo (c - η) (by linarith), hhi (c + η) (by linarith)] with x h1 h2
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma liminf_eq_neg_limsup' {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ} {B : ℝ}
    (hu : ∀ᶠ x in l, |u x| ≤ B) :
    Filter.liminf u l = - Filter.limsup (fun x => -u x) l := by
  have hle : ∀ᶠ x in l, u x ≤ B := hu.mono fun x hx => (abs_le.mp hx).2
  have hge : ∀ᶠ x in l, -B ≤ u x := hu.mono fun x hx => (abs_le.mp hx).1
  have hbdd : l.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of_eventually_le hle
  have hcob : l.IsCoboundedUnder (· ≤ ·) u := isCoboundedUnder_le_of_eventually_le l hge
  have hbdd_ge : l.IsCoboundedUnder (· ≥ ·) u := isCoboundedUnder_ge_of_eventually_le l hle
  have hcob_ge : l.IsBoundedUnder (· ≥ ·) u := isBoundedUnder_of_eventually_ge hge
  have hle' : ∀ᶠ x in l, -u x ≤ B := hu.mono fun x hx => by rw [abs_le] at hx; linarith [hx.1]
  have hge' : ∀ᶠ x in l, -B ≤ -u x := hu.mono fun x hx => by rw [abs_le] at hx; linarith [hx.2]
  have hbu : l.IsBoundedUnder (· ≤ ·) (fun x => -u x) := isBoundedUnder_of_eventually_le hle'
  have hcu : l.IsCoboundedUnder (· ≤ ·) (fun x => -u x) :=
    isCoboundedUnder_le_of_eventually_le l hge'
  apply le_antisymm
  · rw [Filter.liminf_le_iff hbdd_ge hcob_ge]
    intro y hy
    have hx : (-y + Filter.limsup (fun x => -u x) l) / 2 ≤ Filter.limsup (fun x => -u x) l := by
      linarith
    have hf := (Filter.le_limsup_iff hcu hbu).1 hx (-y) (by linarith)
    exact hf.mono (fun x hx => by linarith)
  · rw [Filter.le_liminf_iff hbdd_ge hcob_ge]
    intro y hy
    have hlt : Filter.limsup (fun x => -u x) l < -y := by linarith
    have hev := eventually_lt_of_limsup_lt hlt hbu
    exact hev.mono (fun x hx => by linarith)

lemma limsup_eq_of_sub_tendsto_zero' {u v : ℕ → ℝ} {B C : ℝ}
    (h : Tendsto (fun T => u T - v T) atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, |u T| ≤ B) (hv : ∀ᶠ T in atTop, |v T| ≤ C) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hub : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (hu.mono fun T hT => (abs_le.mp hT).2)
  have huc : atTop.IsCoboundedUnder (· ≤ ·) u :=
    isCoboundedUnder_le_of_eventually_le atTop (hu.mono fun T hT => (abs_le.mp hT).1)
  have hvb : atTop.IsBoundedUnder (· ≤ ·) v :=
    isBoundedUnder_of_eventually_le (hv.mono fun T hT => (abs_le.mp hT).2)
  have hvc : atTop.IsCoboundedUnder (· ≤ ·) v :=
    isCoboundedUnder_le_of_eventually_le atTop (hv.mono fun T hT => (abs_le.mp hT).1)
  apply le_antisymm
  · rw [Filter.limsup_le_iff huc hub]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have hvz : ∀ᶠ T in atTop, v T < z := eventually_lt_of_limsup_lt hz1 hvb
    have huv : ∀ᶠ T in atTop, |(u T - v T) - 0| < y - z :=
      tendsto_eventually_abs_lt' h (by linarith)
    filter_upwards [hvz, huv] with T h1 h2
    have h3 := (abs_lt.mp h2).2
    simp only [sub_zero] at h3
    linarith
  · rw [Filter.limsup_le_iff hvc hvb]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := exists_between hy
    have huz : ∀ᶠ T in atTop, u T < z := eventually_lt_of_limsup_lt hz1 hub
    have hneg : Tendsto (fun T => v T - u T) atTop (𝓝 0) := by
      have := h.neg
      simpa [neg_sub] using this
    have hvu : ∀ᶠ T in atTop, |(v T - u T) - 0| < y - z :=
      tendsto_eventually_abs_lt' hneg (by linarith)
    filter_upwards [huz, hvu] with T h1 h2
    have h3 := (abs_lt.mp h2).2
    simp only [sub_zero] at h3
    linarith

lemma liminf_eq_of_sub_tendsto_zero' {u v : ℕ → ℝ} {B C : ℝ}
    (h : Tendsto (fun T => u T - v T) atTop (𝓝 0))
    (hu : ∀ᶠ T in atTop, |u T| ≤ B) (hv : ∀ᶠ T in atTop, |v T| ≤ C) :
    Filter.liminf u atTop = Filter.liminf v atTop := by
  have hneg0 : Tendsto (fun T => v T - u T) atTop (𝓝 0) := by
    have := h.neg
    simpa using this
  have hneg : Tendsto (fun T => (-u) T - (-v) T) atTop (𝓝 0) := by
    refine hneg0.congr' (Filter.Eventually.of_forall fun T => ?_)
    show v T - u T = -u T - -v T
    ring
  have hu' : ∀ᶠ T in atTop, |(-u) T| ≤ B := by
    filter_upwards [hu] with T hT
    simpa [abs_neg] using hT
  have hv' : ∀ᶠ T in atTop, |(-v) T| ≤ C := by
    filter_upwards [hv] with T hT
    simpa [abs_neg] using hT
  have hsup : Filter.limsup (fun T => -u T) atTop = Filter.limsup (fun T => -v T) atTop :=
    limsup_eq_of_sub_tendsto_zero' (u := fun T => -u T) (v := fun T => -v T) hneg hu' hv'
  have h1 := liminf_eq_neg_limsup' (l := atTop) hu
  have h2 := liminf_eq_neg_limsup' (l := atTop) hv
  rw [h1, h2, hsup]

lemma tendsto_B_shift_zero (P : PellData) (θ : Torus) :
    Tendsto (fun K : ℕ => B P K (U P θ) - B P K θ) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun K : ℕ =>
    4 * (zeta6 * P.W) / (K : ℝ)) ?_ (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  rw [Real.norm_eq_abs]
  exact B_shift_bound P K hK θ

lemma limsup_B_U_eq (P : PellData) (θ : Torus) :
    Filter.limsup (fun K : ℕ => B P K (U P θ)) atTop =
      Filter.limsup (fun K : ℕ => B P K θ) atTop := by
  refine limsup_eq_of_sub_tendsto_zero' (B := 2 * (zeta6 * P.W)) (C := 2 * (zeta6 * P.W)) (tendsto_B_shift_zero P θ) ?_ ?_
  · exact Filter.Eventually.of_forall fun K => B_bound P K (U P θ)
  · exact Filter.Eventually.of_forall fun K => B_bound P K θ

lemma liminf_B_U_eq (P : PellData) (θ : Torus) :
    Filter.liminf (fun K : ℕ => B P K (U P θ)) atTop =
      Filter.liminf (fun K : ℕ => B P K θ) atTop := by
  refine liminf_eq_of_sub_tendsto_zero' (B := 2 * (zeta6 * P.W)) (C := 2 * (zeta6 * P.W)) (tendsto_B_shift_zero P θ) ?_ ?_
  · exact Filter.Eventually.of_forall fun K => B_bound P K (U P θ)
  · exact Filter.Eventually.of_forall fun K => B_bound P K θ

end T7

end
