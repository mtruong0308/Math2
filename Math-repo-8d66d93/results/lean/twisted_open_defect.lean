import Mathlib

open Filter Finset
open scoped Topology BigOperators

namespace TwistedDefect

abbrev Lat := ℤ × ℤ

/-- Reflection σ(n₄,n₀) = (n₄,−n₀). -/
def sigmaZ : Lat → Lat := fun n => (n.1, -n.2)

/-- The φ-ladder matrix M = [[1,1],[1,2]] on coordinates (n₄,n₀) = (x,y). -/
def MphiZ : Lat → Lat := fun n => (n.1 + n.2, n.1 + 2 * n.2)

@[simp] lemma sigmaZ_apply (n : Lat) : sigmaZ n = (n.1, -n.2) := rfl
@[simp] lemma sigmaZ_sigmaZ (n : Lat) : sigmaZ (sigmaZ n) = n := by
  ext <;> simp [sigmaZ]

@[simp] lemma MphiZ_apply (n : Lat) : MphiZ n = (n.1 + n.2, n.1 + 2 * n.2) := rfl

/-- Pointwise difference of two twists. -/
def subTwist (f g : Lat → ℝ) : Lat → ℝ := fun n => f n - g n

/-! ## The p-series at 6 and ray averages -/

/-- `ζ(6) = ∑_{m ≥ 1} m⁻⁶` on `ℕ` (the `m = 0` term is zero). -/
noncomputable def zeta6 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)

lemma summable_pow6_inv : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  exact h.congr (fun m => by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast])

lemma one_le_tsum_pow6_inv : (1 : ℝ) ≤ ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  have h := Summable.sum_le_tsum (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) {1}
    (fun i hi => by positivity) summable_pow6_inv
  simpa using h

lemma zeta6_pos : (0 : ℝ) < zeta6 :=
  lt_of_lt_of_le one_pos one_le_tsum_pow6_inv

lemma zeta6_ne_zero : zeta6 ≠ 0 := ne_of_gt zeta6_pos

/-- `q^{-6}` times `ζ(6)`: the mass of the multiples of a positive integer `q`. -/
lemma tsum_dvd_indicator (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑' m : ℕ, if q ∣ m then f m else 0) = ∑' j : ℕ, f (q * j) := by
  let e : ℕ ≃ ↥{m : ℕ | q ∣ m} :=
  { toFun := fun j => ⟨q * j, dvd_mul_right q j⟩
    invFun := fun m => m.1 / q
    left_inv := fun j => by
      show q * j / q = j
      exact Nat.mul_div_cancel_left j hq
    right_inv := fun m => by
      apply Subtype.ext
      show q * (m.1 / q) = m.1
      exact Nat.mul_div_cancel' m.2 }
  have hset : (∑' m : ℕ, if q ∣ m then f m else 0)
      = ∑' m : ↥{m : ℕ | q ∣ m}, f (m : ℕ) := by
    have h := (tsum_subtype (s := {m : ℕ | q ∣ m}) (f := f)).symm
    rw [← h]
    refine tsum_congr (fun m => ?_)
    by_cases hm : q ∣ m <;> simp [Set.indicator, hm]
  rw [hset, ← Equiv.tsum_eq e (fun m : ↥{m : ℕ | q ∣ m} => f (m : ℕ))]
  exact tsum_congr (fun j => rfl)

lemma multiples_law (q : ℕ) (hq : 0 < q) :
    (∑' m : ℕ, if q ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0)
      = (q : ℝ) ^ (-6 : ℤ) * zeta6 := by
  rw [tsum_dvd_indicator q hq]
  unfold zeta6
  calc (∑' j : ℕ, ((q * j : ℕ) : ℝ) ^ (-6 : ℤ))
      = ∑' j : ℕ, (q : ℝ) ^ (-6 : ℤ) * ((j : ℝ) ^ (-6 : ℤ)) := by
          refine tsum_congr (fun j => ?_)
          rw [Nat.cast_mul, mul_zpow]
    _ = (q : ℝ) ^ (-6 : ℤ) * ∑' j : ℕ, ((j : ℝ) ^ (-6 : ℤ)) := tsum_mul_left

/-- The normalized ray average of a twist along the ray through `d`. -/
noncomputable def rayAverage (f : Lat → ℝ) (d : Lat) : ℝ :=
  (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
      f (((m : ℤ) * d.1), ((m : ℤ) * d.2))) / zeta6

lemma summable_ray_weighted {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (d : Lat) : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
      f (((m : ℤ) * d.1), ((m : ℤ) * d.2))) := by
  refine Summable.of_norm_bounded (summable_pow6_inv.mul_left C) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ))]
  calc (m : ℝ) ^ (-6 : ℤ) * |f (((m : ℤ) * d.1), ((m : ℤ) * d.2))|
      ≤ (m : ℝ) ^ (-6 : ℤ) * C :=
        mul_le_mul_of_nonneg_left (hf _) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ))
    _ = C * (m : ℝ) ^ (-6 : ℤ) := by ring

/-- A ray average of a bounded twist is bounded by the sup bound. -/
lemma abs_rayAverage_le {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (d : Lat) : |rayAverage f d| ≤ C := by
  have hsum := summable_ray_weighted hC hf d
  have hCsum : Summable (fun m : ℕ => C * (m : ℝ) ^ (-6 : ℤ)) :=
    summable_pow6_inv.mul_left C
  let g : ℕ → ℝ := fun m => (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) * d.1), ((m : ℤ) * d.2))
  have hgabs : Summable (fun m : ℕ => |g m|) := hsum.abs
  have h1 : |∑' m : ℕ, g m| ≤ ∑' m : ℕ, |g m| := by
    have hnorm : Summable (fun m : ℕ => ‖g m‖) := by
      simpa only [Real.norm_eq_abs] using hgabs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have h2 : (∑' m : ℕ, |g m|) ≤ ∑' m : ℕ, C * (m : ℝ) ^ (-6 : ℤ) := by
    refine Summable.tsum_le_tsum (fun m => ?_) hgabs hCsum
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ))]
    exact mul_le_mul_of_nonneg_left (hf _) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ)) |>.trans_eq (by ring)
  have h3 : (∑' m : ℕ, C * (m : ℝ) ^ (-6 : ℤ)) = C * zeta6 := tsum_mul_left
  change |(∑' m : ℕ, g m) / zeta6| ≤ C
  rw [abs_div, abs_of_pos zeta6_pos, div_le_iff₀ zeta6_pos]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

/-- The normalized ray average of the constant-one twist is one. -/
lemma rayAverage_one (d : Lat) : rayAverage (fun _ => (1 : ℝ)) d = 1 := by
  rw [rayAverage]
  have hfun : (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * (1 : ℝ)) =
      (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
    funext m; ring
  change (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * (1 : ℝ)) / zeta6 = 1
  rw [hfun]
  exact div_self zeta6_ne_zero

/-- The ray average of a pointwise difference is the difference of ray averages. -/
lemma rayAverage_sub {f g : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (hg : ∀ n, |g n| ≤ C) (d : Lat) :
    rayAverage (fun n => f n - g n) d = rayAverage f d - rayAverage g d := by
  have hsf := summable_ray_weighted hC hf d
  have hsg := summable_ray_weighted hC hg d
  have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * (f (((m : ℤ) * d.1), ((m : ℤ) * d.2)) -
      g (((m : ℤ) * d.1), ((m : ℤ) * d.2))) =
      (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) * d.1), ((m : ℤ) * d.2)) -
      (m : ℝ) ^ (-6 : ℤ) * g (((m : ℤ) * d.1), ((m : ℤ) * d.2)) := by
    intro m; ring
  rw [rayAverage, rayAverage, rayAverage]
  simp only [hpt]
  rw [Summable.tsum_sub hsf hsg]
  ring


/-! ## Ray averages commute with the linear maps `σ` and `M` -/

lemma rayAverage_comp_sigma (f : Lat → ℝ) (d : Lat) :
    rayAverage (fun n => f (sigmaZ n)) d = rayAverage f (sigmaZ d) := by
  unfold rayAverage
  congr 1
  refine tsum_congr (fun m => ?_)
  have h : sigmaZ (((m : ℤ) * d.1), ((m : ℤ) * d.2)) =
      (((m : ℤ) * (sigmaZ d).1), ((m : ℤ) * (sigmaZ d).2)) := by
    ext <;> simp [sigmaZ] <;> ring
  change (m : ℝ) ^ (-6 : ℤ) * f (sigmaZ (((m : ℤ) * d.1), ((m : ℤ) * d.2))) = _
  rw [h]

lemma rayAverage_comp_Mphi (f : Lat → ℝ) (d : Lat) :
    rayAverage (fun n => f (MphiZ n)) d = rayAverage f (MphiZ d) := by
  unfold rayAverage
  congr 1
  refine tsum_congr (fun m => ?_)
  have h : MphiZ (((m : ℤ) * d.1), ((m : ℤ) * d.2)) =
      (((m : ℤ) * (MphiZ d).1), ((m : ℤ) * (MphiZ d).2)) := by
    ext <;> simp [MphiZ] <;> ring
  change (m : ℝ) ^ (-6 : ℤ) * f (MphiZ (((m : ℤ) * d.1), ((m : ℤ) * d.2))) = _
  rw [h]

/-! ## The ray averages of the indicators `3 ∣ n₄`, `3 ∣ n₀` -/

/-- `A(n) = 1_{3 ∣ n₄}`. -/
def Aind : Lat → ℝ := fun n => if (3 : ℤ) ∣ n.1 then 1 else 0

/-- `B(n) = 1_{3 ∣ n₀}`. -/
def Bind : Lat → ℝ := fun n => if (3 : ℤ) ∣ n.2 then 1 else 0

lemma Aind_nonneg (n : Lat) : 0 ≤ Aind n := by
  unfold Aind; split_ifs <;> norm_num
lemma Bind_nonneg (n : Lat) : 0 ≤ Bind n := by
  unfold Bind; split_ifs <;> norm_num
lemma abs_Aind_le_one (n : Lat) : |Aind n| ≤ 1 := by
  unfold Aind; split_ifs <;> norm_num
lemma abs_Bind_le_one (n : Lat) : |Bind n| ≤ 1 := by
  unfold Bind; split_ifs <;> norm_num

lemma three_dvd_mul_iff_of_not {m : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) :
    ((3 : ℤ) ∣ (m : ℤ) * z) ↔ (3 : ℕ) ∣ m := by
  have hprime : Prime (3 : ℤ) := Int.prime_three
  constructor
  · intro h
    rcases hprime.dvd_mul.mp h with hm | hz'
    · exact_mod_cast hm
    · exact absurd hz' hz
  · intro hm
    obtain ⟨k, rfl⟩ := hm
    push_cast
    exact ⟨(k : ℤ) * z, by ring⟩

lemma rayAverage_Aind (d : Lat) :
    rayAverage Aind d = if (3 : ℤ) ∣ d.1 then 1 else (3 : ℝ) ^ (-6 : ℤ) := by
  unfold rayAverage
  by_cases hd : (3 : ℤ) ∣ d.1
  · rw [if_pos hd]
    have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * Aind (((m : ℤ) * d.1), ((m : ℤ) * d.2))
        = (m : ℝ) ^ (-6 : ℤ) := by
      intro m
      have hdiv : (3 : ℤ) ∣ (m : ℤ) * d.1 := dvd_mul_of_dvd_right hd _
      simp [Aind, hdiv]
    rw [tsum_congr hpt]
    unfold zeta6
    exact div_self zeta6_ne_zero
  · rw [if_neg hd]
    have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * Aind (((m : ℤ) * d.1), ((m : ℤ) * d.2))
        = if (3 : ℕ) ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0 := by
      intro m
      have hmul := three_dvd_mul_iff_of_not (m := m) (z := d.1) hd
      unfold Aind
      by_cases hm : (3 : ℕ) ∣ m
      · have hz : (3 : ℤ) ∣ (m : ℤ) * d.1 := hmul.mpr hm
        rw [if_pos hz, if_pos hm]; ring
      · have hz : ¬ (3 : ℤ) ∣ (m : ℤ) * d.1 := fun h => hm (hmul.mp h)
        rw [if_neg hz, if_neg hm]; ring
    rw [tsum_congr hpt, multiples_law 3 (by norm_num)]
    exact mul_div_cancel_right₀ _ zeta6_ne_zero

lemma rayAverage_Bind (d : Lat) :
    rayAverage Bind d = if (3 : ℤ) ∣ d.2 then 1 else (3 : ℝ) ^ (-6 : ℤ) := by
  unfold rayAverage
  by_cases hd : (3 : ℤ) ∣ d.2
  · rw [if_pos hd]
    have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * Bind (((m : ℤ) * d.1), ((m : ℤ) * d.2))
        = (m : ℝ) ^ (-6 : ℤ) := by
      intro m
      have hdiv : (3 : ℤ) ∣ (m : ℤ) * d.2 := dvd_mul_of_dvd_right hd _
      simp [Bind, hdiv]
    rw [tsum_congr hpt]
    unfold zeta6
    exact div_self zeta6_ne_zero
  · rw [if_neg hd]
    have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * Bind (((m : ℤ) * d.1), ((m : ℤ) * d.2))
        = if (3 : ℕ) ∣ m then (m : ℝ) ^ (-6 : ℤ) else 0 := by
      intro m
      have hmul := three_dvd_mul_iff_of_not (m := m) (z := d.2) hd
      unfold Bind
      by_cases hm : (3 : ℕ) ∣ m
      · have hz : (3 : ℤ) ∣ (m : ℤ) * d.2 := hmul.mpr hm
        rw [if_pos hz, if_pos hm]; ring
      · have hz : ¬ (3 : ℤ) ∣ (m : ℤ) * d.2 := fun h => hm (hmul.mp h)
        rw [if_neg hz, if_neg hm]; ring
    rw [tsum_congr hpt, multiples_law 3 (by norm_num)]
    exact mul_div_cancel_right₀ _ zeta6_ne_zero

/-- `A ∘ σ = A` and `B ∘ σ = B`. -/
lemma Aind_comp_sigma (n : Lat) : Aind (sigmaZ n) = Aind n := rfl

lemma Bind_comp_sigma (n : Lat) : Bind (sigmaZ n) = Bind n := by
  unfold Bind sigmaZ
  simp only
  by_cases h : (3 : ℤ) ∣ n.2
  · have h' : (3 : ℤ) ∣ -n.2 := dvd_neg.mpr h
    simp [h, h']
  · have h' : ¬ (3 : ℤ) ∣ -n.2 := by rwa [dvd_neg]
    simp [h, h']


/-! ## Cesàro limits of periodic sequences -/

/-- The running mean `K⁻¹ ∑_{k<K} a_k`. -/
noncomputable def cesaroSeq (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, a k) / (K : ℝ)

lemma periodic_add_mul {a : ℕ → ℝ} {p : ℕ} (hper : ∀ k, a (k + p) = a k) (q : ℕ) (k : ℕ) :
    a (k + p * q) = a k := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h1 : k + p * (q + 1) = (k + p * q) + p := by ring
      rw [h1, hper, ih]

lemma sum_range_periodic_mul {a : ℕ → ℝ} {p : ℕ}
    (hper : ∀ k, a (k + p) = a k) (q : ℕ) :
    ∑ k ∈ Finset.range (p * q), a k = (q : ℝ) * ∑ k ∈ Finset.range p, a k := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hsplit : p * (q + 1) = p * q + p := by ring
      rw [hsplit, Finset.sum_range_add, ih]
      have hblock : ∑ k ∈ Finset.range p, a (p * q + k) = ∑ k ∈ Finset.range p, a k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Nat.add_comm (p * q) k, periodic_add_mul hper q k]
      rw [hblock]
      push_cast
      ring

lemma sum_range_periodic {a : ℕ → ℝ} {p : ℕ}
    (hper : ∀ k, a (k + p) = a k) (q r : ℕ) :
    ∑ k ∈ Finset.range (p * q + r), a k
      = (q : ℝ) * ∑ k ∈ Finset.range p, a k + ∑ k ∈ Finset.range r, a k := by
  rw [Finset.sum_range_add, sum_range_periodic_mul hper q]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.add_comm (p * q) k, periodic_add_mul hper q k]

/-- **Cesàro limit of a periodic sequence.** If `a` has period `p ≥ 1`, its running means
converge to the average over one period. -/
theorem tendsto_cesaroSeq_periodic {a : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ k, a (k + p) = a k) :
    Tendsto (cesaroSeq a) atTop (𝓝 ((∑ k ∈ Finset.range p, a k) / (p : ℝ))) := by
  let S : ℝ := ∑ k ∈ Finset.range p, a k
  let A : ℝ := ∑ k ∈ Finset.range p, |a k|
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hSA : |S| ≤ A := by
    exact Finset.abs_sum_le_sum_abs a (Finset.range p)
  have hC0 : 0 ≤ 2 * A / (p : ℝ) := by positivity
  -- the quotient `K ↦ K / p` tends to infinity
  have hqtop : Tendsto (fun K : ℕ => K / p) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop (N * p)] with K hK
    rw [Nat.le_div_iff_mul_le hp]
    simpa [Nat.mul_comm] using hK
  have hqtopR : Tendsto (fun K : ℕ => ((K / p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hqtop
  have hinv : Tendsto (fun K : ℕ => (((K / p : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hqtopR
  have hlimC : Tendsto (fun K : ℕ => (2 * A / (p : ℝ)) * (((K / p : ℕ) : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * A / (p : ℝ))).mul hinv
  -- eventual bound
  have hbound : ∀ᶠ K : ℕ in atTop,
      ‖cesaroSeq a K - S / (p : ℝ)‖ ≤
        (2 * A / (p : ℝ)) * (((K / p : ℕ) : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop p] with K hKp
    set q : ℕ := K / p with hqdef
    set r : ℕ := K % p with hrdef
    have hKdecomp : p * q + r = K := Nat.div_add_mod K p
    have hrlt : r < p := Nat.mod_lt K hp
    have hrle : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hrlt
    have hqpos : 0 < q := by
      by_contra hq0
      have : q = 0 := Nat.eq_zero_of_not_pos hq0
      rw [this] at hKdecomp
      simp at hKdecomp
      omega
    have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    let R : ℝ := ∑ k ∈ Finset.range r, a k
    have hR_le : |R| ≤ A := by
      have h1 : |R| ≤ ∑ k ∈ Finset.range r, |a k| :=
        Finset.abs_sum_le_sum_abs a (Finset.range r)
      have h2 : ∑ k ∈ Finset.range r, |a k| ≤ ∑ k ∈ Finset.range p, |a k| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · exact Finset.range_subset_range.mpr (le_of_lt hrlt)
        · intro k _ _; exact abs_nonneg _
      exact le_trans h1 h2
    have hsumK : ∑ k ∈ Finset.range K, a k = (q : ℝ) * S + R := by
      rw [← hKdecomp]
      exact sum_range_periodic hper q r
    have hKposR : (0 : ℝ) < (K : ℝ) := by
      have : 0 < K := lt_of_lt_of_le hp hKp
      exact_mod_cast this
    have hces : cesaroSeq a K = ((q : ℝ) * S + R) / (K : ℝ) := by
      simp only [cesaroSeq, hsumK]
    have hdiff : cesaroSeq a K - S / (p : ℝ)
        = ((p : ℝ) * R - S * (r : ℝ)) / ((p : ℝ) * (K : ℝ)) := by
      rw [hces, ← hKdecomp]
      push_cast
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
      have hKne : ((p : ℝ) * (q : ℝ) + (r : ℝ)) ≠ 0 := by
        have hK' : (p : ℝ) * (q : ℝ) + (r : ℝ) = (K : ℝ) := by
          rw [← hKdecomp]; push_cast; ring
        rw [hK']; exact ne_of_gt hKposR
      field_simp
      ring
    have hnum : |(p : ℝ) * R - S * (r : ℝ)| ≤ 2 * (p : ℝ) * A := by
      have h1 : |(p : ℝ) * R - S * (r : ℝ)|
          ≤ |(p : ℝ) * R| + |S * (r : ℝ)| := abs_sub _ _
      rw [abs_mul, abs_mul, abs_of_pos hpR, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ))] at h1
      have h2 : (p : ℝ) * |R| ≤ (p : ℝ) * A :=
        mul_le_mul_of_nonneg_left hR_le (le_of_lt hpR)
      have h3 : |S| * (r : ℝ) ≤ A * (p : ℝ) := by
        exact mul_le_mul hSA hrle (by positivity) hA0
      nlinarith
    have hdenpos : 0 < (p : ℝ) * (K : ℝ) := mul_pos hpR hKposR
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hdenpos]
    have hdenge : (p : ℝ) * (K : ℝ) ≥ (p : ℝ) * ((p : ℝ) * (q : ℝ)) := by
      have hKq : (K : ℝ) ≥ (p : ℝ) * (q : ℝ) := by
        have : (q : ℝ) * (p : ℝ) ≤ (K : ℝ) := by
          have := Nat.div_mul_le_self K p
          -- q * p ≤ K
          exact_mod_cast this
        nlinarith
      exact mul_le_mul_of_nonneg_left hKq (le_of_lt hpR)
    calc |(p : ℝ) * R - S * (r : ℝ)| / ((p : ℝ) * (K : ℝ))
        ≤ (2 * (p : ℝ) * A) / ((p : ℝ) * (K : ℝ)) := by
            exact div_le_div_of_nonneg_right hnum (le_of_lt hdenpos)
      _ ≤ (2 * (p : ℝ) * A) / ((p : ℝ) * ((p : ℝ) * (q : ℝ))) := by
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (by positivity)) hdenge
      _ = (2 * A / (p : ℝ)) * ((q : ℝ))⁻¹ := by
            field_simp
  have hzero : Tendsto (fun K : ℕ => cesaroSeq a K - S / (p : ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hlimC
  have hfin := hzero.add_const (S / (p : ℝ))
  simpa [sub_add_cancel] using hfin


/-! ## Shifted Cesàro means and the ladder mean `μ_O` -/

lemma sum_range_shift (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a (k + 1) = ∑ k ∈ Finset.range K, a k + a K - a 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

lemma cesaroSeq_shift_eq (a : ℕ → ℝ) (K : ℕ) :
    cesaroSeq (fun k => a (k + 1)) K = cesaroSeq a K + (a K - a 0) / (K : ℝ) := by
  unfold cesaroSeq
  rw [sum_range_shift]
  by_cases hK : K = 0
  · subst hK; simp
  · have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    field_simp
    ring

/-- A bounded sequence whose Cesàro means converge has the same adjusted limit after a one-step
shift. -/
lemma tendsto_cesaroSeq_shift {a : ℕ → ℝ} {C L : ℝ} (hC0 : 0 ≤ C) (hb : ∀ k, |a k| ≤ C)
    (h : Tendsto (cesaroSeq a) atTop (𝓝 L)) :
    Tendsto (fun K => cesaroSeq (fun k => a (k + 1)) K) atTop (𝓝 L) := by
  have hlim : Tendsto (fun K : ℕ => (2 * C) / (K : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * C)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hbound : ∀ᶠ K : ℕ in atTop,
      ‖cesaroSeq (fun k => a (k + 1)) K - cesaroSeq a K‖ ≤ (2 * C) / (K : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKeq := cesaroSeq_shift_eq a K
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hnum : |a K - a 0| ≤ 2 * C := by
      have h1 := hb K
      have h0 := hb 0
      have h2 : |a K - a 0| ≤ |a K| + |a 0| := abs_sub _ _
      linarith
    have hnorm : ‖cesaroSeq (fun k => a (k + 1)) K - cesaroSeq a K‖
        = |a K - a 0| / (K : ℝ) := by
      rw [hKeq, add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hKpos]
    rw [hnorm]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hKpos)
  have hzero : Tendsto (fun K => cesaroSeq (fun k => a (k + 1)) K - cesaroSeq a K) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hlim
  have hsum := hzero.add h
  simpa using hsum

/-- The sequence whose Cesàro means define the ladder mean through `d`: the ray average at
`M^k d`. -/
noncomputable def ladderMeanSeq (f : Lat → ℝ) (d : Lat) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, rayAverage f ((MphiZ^[k]) d)) / (K : ℝ)

/-- The normalized ladder-ray mean `μ_d(f)`, defined as the limit of the Cesàro means when it
exists (`limUnder` returns a canonical value in all cases). -/
noncomputable def muPhi (d : Lat) (f : Lat → ℝ) : ℝ :=
  limUnder atTop (ladderMeanSeq f d)

lemma rayAverage_comp_M_at_iter (f : Lat → ℝ) (d : Lat) (k : ℕ) :
    rayAverage (fun n => f (MphiZ n)) ((MphiZ^[k]) d)
      = rayAverage f ((MphiZ^[k + 1]) d) := by
  rw [rayAverage_comp_Mphi, Function.iterate_succ_apply']

lemma ladderMeanSeq_comp_Mphi (f : Lat → ℝ) (d : Lat) (K : ℕ) :
    ladderMeanSeq (fun n => f (MphiZ n)) d K
      = cesaroSeq (fun k : ℕ => rayAverage f ((MphiZ^[k + 1]) d)) K := by
  unfold ladderMeanSeq cesaroSeq
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact rayAverage_comp_M_at_iter f d k

lemma abs_ladderMeanSeq_le {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (d : Lat) (K : ℕ) : |ladderMeanSeq f d K| ≤ C := by
  unfold ladderMeanSeq
  by_cases hK : K = 0
  · subst K; simp [hC]
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    calc |∑ k ∈ Finset.range K, rayAverage f ((MphiZ^[k]) d)|
        ≤ ∑ k ∈ Finset.range K, |rayAverage f ((MphiZ^[k]) d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, C := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact abs_rayAverage_le hC hf _
      _ = C * (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- If the ladder mean of a bounded twist exists, `μ_d(f∘M) = μ_d(f)`. -/
lemma muPhi_comp_Mphi_eq_of_tendsto {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) {d : Lat}
    (h : ∃ L : ℝ, Tendsto (ladderMeanSeq f d) atTop (𝓝 L)) :
    muPhi d (fun n => f (MphiZ n)) = muPhi d f := by
  rcases h with ⟨L, hL⟩
  have hb : ∀ k : ℕ, |rayAverage f ((MphiZ^[k]) d)| ≤ C := by
    intro k
    exact abs_rayAverage_le hC hf _
  let a : ℕ → ℝ := fun k => rayAverage f ((MphiZ^[k]) d)
  have hL' : Tendsto (cesaroSeq a) atTop (𝓝 L) := hL
  have hshift : Tendsto (fun K => cesaroSeq (fun k : ℕ => a (k + 1)) K) atTop (𝓝 L) :=
    tendsto_cesaroSeq_shift (a := a) (C := C) (L := L) hC hb hL'
  have hshift' : Tendsto (fun K => cesaroSeq
      (fun k : ℕ => rayAverage f ((MphiZ^[k + 1]) d)) K) atTop (𝓝 L) := by
    simpa [a] using hshift
  have hcomp : Tendsto (ladderMeanSeq (fun n => f (MphiZ n)) d) atTop (𝓝 L) := by
    refine hshift'.congr' ?_
    filter_upwards with K
    exact (ladderMeanSeq_comp_Mphi f d K).symm
  rw [muPhi, muPhi, Filter.Tendsto.limUnder_eq hL, Filter.Tendsto.limUnder_eq hcomp]

/-- If the ladder mean exists, it is bounded by the sup norm bound. -/
lemma abs_muPhi_le_of_tendsto {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) {d : Lat}
    (h : ∃ L : ℝ, Tendsto (ladderMeanSeq f d) atTop (𝓝 L)) :
    |muPhi d f| ≤ C := by
  rcases h with ⟨L, hL⟩
  have hmu : muPhi d f = L := Filter.Tendsto.limUnder_eq hL
  rw [hmu]
  have hnorm : Tendsto (fun K : ℕ => |ladderMeanSeq f d K|) atTop (𝓝 |L|) := by
    have := hL.norm
    simpa [Real.norm_eq_abs] using this
  exact le_of_tendsto hnorm (Eventually.of_forall (fun K => abs_ladderMeanSeq_le hC hf d K))


/-! ## The reduced directions at `φ`, their weights, and summability -/

/-- The norm form `N_R(x,y) = x² + xy − y²` of `ℤ[φ]` in `(n₄,n₀)` coordinates. -/
def NphiZ (x y : ℤ) : ℤ := x ^ 2 + x * y - y ^ 2

/-- Primitive reduced directions at `φ`: `0 < y ≤ x` and `gcd x y = 1`. -/
abbrev RedPhi := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1}

/-- The lattice vector of a reduced direction. -/
def redLat (d : RedPhi) : Lat := ((d.1.1 : ℤ), (d.1.2 : ℤ))

/-- The ladder weight `w_O = N_R(d_O)^{-3}`. -/
noncomputable def wPhi (d : RedPhi) : ℝ :=
  (((NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℤ) : ℝ) ^ 3)⁻¹

lemma NphiZ_pos_of_red (d : RedPhi) :
    0 < NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) := by
  have h1 : (1 : ℤ) ≤ (d.1.2 : ℤ) := by exact_mod_cast d.2.1
  have h2 : (d.1.2 : ℤ) ≤ (d.1.1 : ℤ) := by exact_mod_cast d.2.2.1
  unfold NphiZ
  nlinarith [sq_nonneg (d.1.1 : ℤ)]

lemma wPhi_pos (d : RedPhi) : 0 < wPhi d := by
  unfold wPhi
  have h : (0 : ℝ) < (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) := by
    exact_mod_cast NphiZ_pos_of_red d
  exact inv_pos.mpr (pow_pos h 3)

lemma wPhi_nonneg (d : RedPhi) : 0 ≤ wPhi d := le_of_lt (wPhi_pos d)

/-- `N_R(x,y) ≥ xy` for `1 ≤ y ≤ x`. -/
lemma NphiZ_ge_mul (d : RedPhi) :
    (d.1.1 : ℤ) * (d.1.2 : ℤ) ≤ NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) := by
  have h2 : (d.1.2 : ℤ) ≤ (d.1.1 : ℤ) := by exact_mod_cast d.2.2.1
  have h1 : (0 : ℤ) ≤ (d.1.2 : ℤ) := by exact_mod_cast Nat.zero_le _
  unfold NphiZ
  nlinarith

/-- A separable majorant on `ℕ × ℕ`. -/
noncomputable def majorPhi (p : ℕ × ℕ) : ℝ :=
  (((p.1 : ℝ) ^ 3)⁻¹) * (((p.2 : ℝ) ^ 3)⁻¹)

lemma summable_cube_inv : Summable (fun n : ℕ => (((n : ℝ) ^ 3)⁻¹)) :=
  (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)

lemma summable_majorPhi : Summable majorPhi := by
  have h := Summable.mul_of_nonneg (f := fun n : ℕ => (((n : ℝ) ^ 3)⁻¹))
    (g := fun n : ℕ => (((n : ℝ) ^ 3)⁻¹)) summable_cube_inv summable_cube_inv
    (fun n => by positivity) (fun n => by positivity)
  unfold majorPhi
  exact h

lemma wPhi_le_major (d : RedPhi) : wPhi d ≤ majorPhi (d.1.1, d.1.2) := by
  unfold wPhi majorPhi
  have hNpos : (0 : ℝ) < (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) := by
    exact_mod_cast NphiZ_pos_of_red d
  have hxypos : (0 : ℝ) < (d.1.1 : ℝ) * (d.1.2 : ℝ) := by
    have hx : (0 : ℝ) < (d.1.1 : ℝ) := by
      have : 0 < d.1.1 := lt_of_lt_of_le (by omega : 0 < d.1.2) d.2.2.1
      exact_mod_cast this
    have hy : (0 : ℝ) < (d.1.2 : ℝ) := by exact_mod_cast d.2.1
    positivity
  have hge : (d.1.1 : ℝ) * (d.1.2 : ℝ)
      ≤ (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) := by
    exact_mod_cast NphiZ_ge_mul d
  have hcube : ((d.1.1 : ℝ) * (d.1.2 : ℝ)) ^ 3
      ≤ (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt hxypos) hge 3
  calc ((NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) ^ 3)⁻¹
      ≤ (((d.1.1 : ℝ) * (d.1.2 : ℝ)) ^ 3)⁻¹ := inv_anti₀ (pow_pos hxypos 3) hcube
    _ = (((d.1.1 : ℝ) ^ 3)⁻¹) * (((d.1.2 : ℝ) ^ 3)⁻¹) := by
        rw [mul_pow, mul_inv]

lemma summable_wPhi : Summable wPhi := by
  have hcomp : Summable (fun d : RedPhi => majorPhi (d.1.1, d.1.2)) :=
    summable_majorPhi.comp_injective (fun a b h => by
      apply Subtype.ext
      simpa using h)
  exact Summable.of_nonneg_of_le (fun d => wPhi_nonneg d)
    (fun d => wPhi_le_major d) hcomp

/-- `W = ∑_O w_O` at `φ`. -/
noncomputable def WPhi : ℝ := ∑' d : RedPhi, wPhi d

lemma WPhi_pos : 0 < WPhi := by
  let d0 : RedPhi := ⟨(1, 1), by decide⟩
  have hterm : wPhi d0 = 1 := by
    norm_num [wPhi, NphiZ, d0]
  exact summable_wPhi.tsum_pos (fun d => wPhi_nonneg d) d0 (by rw [hterm]; norm_num)

lemma WPhi_ne_zero : WPhi ≠ 0 := ne_of_gt WPhi_pos


/-! ## The symmetrised ladder functional `ρ` and the defect `D` -/

/-- The weighted identity-type ladder functional `T_id`. -/
noncomputable def TId (f : Lat → ℝ) : ℝ :=
  (∑' d : RedPhi, wPhi d * muPhi (redLat d) f) / WPhi

/-- The weighted reflected ladder functional `T_σ`. -/
noncomputable def Tsigma (f : Lat → ℝ) : ℝ :=
  TId (fun n => f (sigmaZ n))

/-- The symmetrised functional `ρ = ½(T_id + T_σ)`. -/
noncomputable def rhoFun (f : Lat → ℝ) : ℝ :=
  (TId f + Tsigma f) / 2

/-- The symmetry defect `D(f) = ρ(f∘M) − ρ(f)`. -/
noncomputable def defect (f : Lat → ℝ) : ℝ :=
  rhoFun (fun n => f (MphiZ n)) - rhoFun f

lemma summable_weight_mu {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hmean : ∀ d : RedPhi,
      ∃ L : ℝ, Tendsto (ladderMeanSeq f (redLat d)) atTop (𝓝 L)) :
    Summable (fun d : RedPhi => wPhi d * muPhi (redLat d) f) := by
  refine Summable.of_norm_bounded (summable_wPhi.mul_left C) (fun d => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wPhi_nonneg d)]
  have hb := abs_muPhi_le_of_tendsto hC hf (hmean d)
  calc wPhi d * |muPhi (redLat d) f| ≤ wPhi d * C :=
        mul_le_mul_of_nonneg_left hb (wPhi_nonneg d)
    _ = C * wPhi d := by ring

/-- Linearity of `μ_d` on the domain where both ladder means exist. -/
lemma muPhi_sub_eq_of_tendsto {f g : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C) {d : Lat}
    (hfmean : ∃ L : ℝ, Tendsto (ladderMeanSeq f d) atTop (𝓝 L))
    (hgmean : ∃ L : ℝ, Tendsto (ladderMeanSeq g d) atTop (𝓝 L)) :
    muPhi d (fun n => f n - g n) = muPhi d f - muPhi d g := by
  rcases hfmean with ⟨Lf, hLf⟩
  rcases hgmean with ⟨Lg, hLg⟩
  have hseq : Tendsto (ladderMeanSeq (fun n => f n - g n) d) atTop (𝓝 (Lf - Lg)) := by
    have hdiff : ladderMeanSeq (fun n => f n - g n) d =
        fun K => ladderMeanSeq f d K - ladderMeanSeq g d K := by
      funext K
      unfold ladderMeanSeq
      have hsum : ∑ k ∈ Finset.range K, rayAverage (fun n => f n - g n) ((MphiZ^[k]) d)
          = (∑ k ∈ Finset.range K, rayAverage f ((MphiZ^[k]) d))
            - (∑ k ∈ Finset.range K, rayAverage g ((MphiZ^[k]) d)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact rayAverage_sub hC hf hg _
      rw [hsum, sub_div]
    rw [hdiff]
    exact hLf.sub hLg
  rw [muPhi, muPhi, muPhi, Filter.Tendsto.limUnder_eq hLf, Filter.Tendsto.limUnder_eq hLg,
    Filter.Tendsto.limUnder_eq hseq]

/-- `T_id` is linear on differences when the means exist. -/
lemma TId_sub_of_means {f g : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C)
    (hfm : ∀ d : RedPhi, ∃ L : ℝ, Tendsto (ladderMeanSeq f (redLat d)) atTop (𝓝 L))
    (hgm : ∀ d : RedPhi, ∃ L : ℝ, Tendsto (ladderMeanSeq g (redLat d)) atTop (𝓝 L))
    (hsubm : ∀ d : RedPhi,
      ∃ L : ℝ, Tendsto (ladderMeanSeq (fun n => f n - g n) (redLat d)) atTop (𝓝 L)) :
    TId (fun n => f n - g n) = TId f - TId g := by
  have hsf := summable_weight_mu hC hf hfm
  have hsg := summable_weight_mu hC hg hgm
  have h2C : 0 ≤ 2 * C := by positivity
  have hsub_bound : ∀ n, |f n - g n| ≤ 2 * C := by
    intro n
    calc |f n - g n| ≤ |f n| + |g n| := abs_sub _ _
      _ ≤ C + C := add_le_add (hf n) (hg n)
      _ = 2 * C := by ring
  have hsdiff := summable_weight_mu h2C hsub_bound hsubm
  unfold TId
  rw [← sub_div]
  congr 1
  calc (∑' d : RedPhi, wPhi d * muPhi (redLat d) (fun n => f n - g n))
      = ∑' d : RedPhi, (wPhi d * muPhi (redLat d) f - wPhi d * muPhi (redLat d) g) := by
        refine tsum_congr (fun d => ?_)
        rw [muPhi_sub_eq_of_tendsto hC hf hg (hfm d) (hgm d)]
        ring
    _ = (∑' d : RedPhi, wPhi d * muPhi (redLat d) f)
        - (∑' d : RedPhi, wPhi d * muPhi (redLat d) g) :=
        Summable.tsum_sub hsf hsg

lemma TId_comp_M_of_means {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C)
    (hfm : ∀ d : RedPhi, ∃ L : ℝ, Tendsto (ladderMeanSeq f (redLat d)) atTop (𝓝 L)) :
    TId (fun n => f (MphiZ n)) = TId f := by
  unfold TId
  congr 1
  refine tsum_congr (fun d => ?_)
  rw [muPhi_comp_Mphi_eq_of_tendsto hC hf (hfm d)]


/-- The defect twist `f_ε = ε∘Mσ − ε∘σ` has sup norm at most `2‖ε‖∞`. -/
lemma abs_defect_twist_le {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C) :
    ∀ n : Lat, |f (MphiZ (sigmaZ n)) - f (sigmaZ n)| ≤ 2 * C := by
  intro n
  calc |f (MphiZ (sigmaZ n)) - f (sigmaZ n)|
      ≤ |f (MphiZ (sigmaZ n))| + |f (sigmaZ n)| := abs_sub _ _
    _ ≤ C + C := add_le_add (hf _) (hf _)
    _ = 2 * C := by ring

lemma exists_tendsto_ladder_sub {f g : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C) {d : Lat}
    (hfmean : ∃ L : ℝ, Tendsto (ladderMeanSeq f d) atTop (𝓝 L))
    (hgmean : ∃ L : ℝ, Tendsto (ladderMeanSeq g d) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto (ladderMeanSeq (fun n => f n - g n) d) atTop (𝓝 L) := by
  rcases hfmean with ⟨Lf, hLf⟩
  rcases hgmean with ⟨Lg, hLg⟩
  refine ⟨Lf - Lg, ?_⟩
  have hdiff : ladderMeanSeq (fun n => f n - g n) d =
      fun K => ladderMeanSeq f d K - ladderMeanSeq g d K := by
    funext K
    unfold ladderMeanSeq
    have hsum : ∑ k ∈ Finset.range K, rayAverage (fun n => f n - g n) ((MphiZ^[k]) d)
        = (∑ k ∈ Finset.range K, rayAverage f ((MphiZ^[k]) d))
          - (∑ k ∈ Finset.range K, rayAverage g ((MphiZ^[k]) d)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact rayAverage_sub hC hf hg _
    rw [hsum, sub_div]
  rw [hdiff]
  exact hLf.sub hLg

/-- **Theorem 4.1(i)**: the defect decomposes as a single ladder-mean functional applied to
`f_ε = ε∘Mσ − ε∘σ`. -/
theorem thm_defect_i (f : Lat → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (hfm : ∀ d : RedPhi, ∃ L : ℝ,
      Tendsto (ladderMeanSeq f (redLat d)) atTop (𝓝 L))
    (hfs : ∀ d : RedPhi, ∃ L : ℝ,
      Tendsto (ladderMeanSeq (fun n => f (sigmaZ n)) (redLat d)) atTop (𝓝 L))
    (hfms : ∀ d : RedPhi, ∃ L : ℝ,
      Tendsto (ladderMeanSeq (fun n => f (MphiZ (sigmaZ n))) (redLat d)) atTop (𝓝 L)) :
    defect f = (1 / 2 : ℝ) *
      TId (fun n => f (MphiZ (sigmaZ n)) - f (sigmaZ n)) := by
  let Mf : Lat → ℝ := fun n => f (MphiZ n)
  let Sf : Lat → ℝ := fun n => f (sigmaZ n)
  let MSf : Lat → ℝ := fun n => f (MphiZ (sigmaZ n))
  let F : Lat → ℝ := fun n => MSf n - Sf n
  have hMf : ∀ n, |Mf n| ≤ C := fun n => hf (MphiZ n)
  have hSf : ∀ n, |Sf n| ≤ C := fun n => hf (sigmaZ n)
  have hMSf : ∀ n, |MSf n| ≤ C := fun n => hf (MphiZ (sigmaZ n))
  have hTidM : TId Mf = TId f := TId_comp_M_of_means hC hf hfm
  have hFmean : ∀ d : RedPhi,
      ∃ L : ℝ, Tendsto (ladderMeanSeq F (redLat d)) atTop (𝓝 L) := by
    intro d
    exact exists_tendsto_ladder_sub hC hMSf hSf (hfms d) (hfs d)
  have hTidSub : TId F = TId MSf - TId Sf :=
    TId_sub_of_means hC hMSf hSf hfms hfs hFmean
  unfold defect rhoFun Tsigma
  change (TId Mf + TId MSf) / 2 - (TId f + TId Sf) / 2 = (1 / 2 : ℝ) * TId F
  rw [hTidM, hTidSub]
  ring


/-! ## Reduction mod 3 and periodic ladder means for the indicators `A`, `B` -/

/-- Reduction of a lattice vector modulo `3`. -/
def mod3Lat (n : Lat) : ZMod 3 × ZMod 3 := ((n.1 : ZMod 3), (n.2 : ZMod 3))

/-- The action of `M_φ = [[1,1],[1,2]]` on `(ℤ/3)²`. -/
def M3pair (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (v.1 + v.2, v.1 + 2 * v.2)

/-- The action of `σ` on `(ℤ/3)²`. -/
def S3pair (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (v.1, -v.2)

/-- The off-line ray mass `3⁻⁶`. -/
noncomputable def q3 : ℝ := (3 : ℝ) ^ (-6 : ℤ)

/-- Decidable zero test on `ℤ/3`, represented as a computable boolean. -/
def isZeroZ3 (a : ZMod 3) : Bool := decide (a = 0)

/-- The ray-average value of `1_{3∣n₄}` as a function of the class mod `3`. -/
noncomputable def A3val (v : ZMod 3 × ZMod 3) : ℝ :=
  if isZeroZ3 v.1 then 1 else q3

/-- The ray-average value of `1_{3∣n₀}` as a function of the class mod `3`. -/
noncomputable def B3val (v : ZMod 3 × ZMod 3) : ℝ :=
  if isZeroZ3 v.2 then 1 else q3

lemma mod3_Mphi (n : Lat) : mod3Lat (MphiZ n) = M3pair (mod3Lat n) := by
  ext <;> simp [mod3Lat, MphiZ, M3pair] <;> ring

lemma mod3_sigma (n : Lat) : mod3Lat (sigmaZ n) = S3pair (mod3Lat n) := by
  ext <;> simp [mod3Lat, sigmaZ, S3pair]

lemma mod3_M_iter (n : Lat) (k : ℕ) :
    mod3Lat ((MphiZ^[k]) n) = (M3pair^[k]) (mod3Lat n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', mod3_Mphi, ih, Function.iterate_succ_apply']

lemma M3pair_four (v : ZMod 3 × ZMod 3) :
    M3pair (M3pair (M3pair (M3pair v))) = v := by
  decide +revert

lemma M3pair_iter_four (v : ZMod 3 × ZMod 3) : (M3pair^[4]) v = v := by
  have h : (M3pair^[4]) = M3pair^[3] ∘ M3pair := Function.iterate_succ _ 3
  rw [h]
  change M3pair (M3pair (M3pair (M3pair v))) = v
  exact M3pair_four v

lemma zmod3_eq_zero_iff_dvd (z : ℤ) : (z : ZMod 3) = 0 ↔ (3 : ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z 3

lemma rayAverage_Aind_eq_A3val (d : Lat) :
    rayAverage Aind d = A3val (mod3Lat d) := by
  rw [rayAverage_Aind]
  unfold A3val mod3Lat isZeroZ3 q3
  by_cases hd : ((d.1 : ZMod 3) = 0)
  · have hd' : (3 : ℤ) ∣ d.1 := (zmod3_eq_zero_iff_dvd d.1).mp hd
    simp [hd, hd']
  · have hd' : ¬ (3 : ℤ) ∣ d.1 := fun hh => hd ((zmod3_eq_zero_iff_dvd d.1).mpr hh)
    simp [hd, hd']

lemma rayAverage_Bind_eq_B3val (d : Lat) :
    rayAverage Bind d = B3val (mod3Lat d) := by
  rw [rayAverage_Bind]
  unfold B3val mod3Lat isZeroZ3 q3
  by_cases hd : ((d.2 : ZMod 3) = 0)
  · have hd' : (3 : ℤ) ∣ d.2 := (zmod3_eq_zero_iff_dvd d.2).mp hd
    simp [hd, hd']
  · have hd' : ¬ (3 : ℤ) ∣ d.2 := fun hh => hd ((zmod3_eq_zero_iff_dvd d.2).mpr hh)
    simp [hd, hd']

lemma rayAverage_Aind_iter (d : Lat) (k : ℕ) :
    rayAverage Aind ((MphiZ^[k]) d) = A3val ((M3pair^[k]) (mod3Lat d)) := by
  rw [rayAverage_Aind_eq_A3val, mod3_M_iter]

lemma rayAverage_Bind_iter (d : Lat) (k : ℕ) :
    rayAverage Bind ((MphiZ^[k]) d) = B3val ((M3pair^[k]) (mod3Lat d)) := by
  rw [rayAverage_Bind_eq_B3val, mod3_M_iter]

lemma periodic_apply_M3pair {g : ZMod 3 × ZMod 3 → ℝ} (v : ZMod 3 × ZMod 3) :
    (fun k : ℕ => g ((M3pair^[k]) v)) (k + 4) = (fun k : ℕ => g ((M3pair^[k]) v)) k := by
  simp only
  rw [Function.iterate_add_apply, M3pair_iter_four]

/-- The Cesàro limit of a period-4 sequence `k ↦ g(M^k v)`. -/
lemma tendsto_cesaro_M3pair (g : ZMod 3 × ZMod 3 → ℝ) (v : ZMod 3 × ZMod 3) :
    Tendsto (fun K => cesaroSeq (fun k : ℕ => g ((M3pair^[k]) v)) K) atTop
      (𝓝 ((g v + g (M3pair v) + g (M3pair (M3pair v))
        + g (M3pair (M3pair (M3pair v)))) / 4)) := by
  have hper : ∀ k : ℕ, (fun k : ℕ => g ((M3pair^[k]) v)) (k + 4)
      = (fun k : ℕ => g ((M3pair^[k]) v)) k :=
    fun k => periodic_apply_M3pair (g := g) v
  have h := tendsto_cesaroSeq_periodic (a := fun k : ℕ => g ((M3pair^[k]) v))
    (p := 4) (by norm_num) hper
  convert h using 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply',
    Function.iterate_one]
  ring

/-- Existence of the ladder means for `A` and their explicit value. -/
lemma tendsto_ladderMean_Aind (d : Lat) :
    Tendsto (ladderMeanSeq Aind d) atTop
      (𝓝 ((A3val (mod3Lat d) + A3val (M3pair (mod3Lat d))
        + A3val (M3pair (M3pair (mod3Lat d)))
        + A3val (M3pair (M3pair (M3pair (mod3Lat d))))) / 4)) := by
  have hfun : ladderMeanSeq Aind d
      = fun K => cesaroSeq (fun k : ℕ => A3val ((M3pair^[k]) (mod3Lat d))) K := by
    funext K
    unfold ladderMeanSeq cesaroSeq
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact rayAverage_Aind_iter d k
  rw [hfun]
  exact tendsto_cesaro_M3pair A3val (mod3Lat d)

lemma tendsto_ladderMean_Bind (d : Lat) :
    Tendsto (ladderMeanSeq Bind d) atTop
      (𝓝 ((B3val (mod3Lat d) + B3val (M3pair (mod3Lat d))
        + B3val (M3pair (M3pair (mod3Lat d)))
        + B3val (M3pair (M3pair (M3pair (mod3Lat d))))) / 4)) := by
  have hfun : ladderMeanSeq Bind d
      = fun K => cesaroSeq (fun k : ℕ => B3val ((M3pair^[k]) (mod3Lat d))) K := by
    funext K
    unfold ladderMeanSeq cesaroSeq
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact rayAverage_Bind_iter d k
  rw [hfun]
  exact tendsto_cesaro_M3pair B3val (mod3Lat d)


/-- The average over the four-element `M`-orbit of a class function. -/
noncomputable def orbitAvg4 (g : ZMod 3 × ZMod 3 → ℝ) (v : ZMod 3 × ZMod 3) : ℝ :=
  (g v + g (M3pair v) + g (M3pair (M3pair v))
    + g (M3pair (M3pair (M3pair v)))) / 4

/-- The mod-3 function induced by `f_A = A∘Mσ − A∘σ`. -/
noncomputable def fA3 (v : ZMod 3 × ZMod 3) : ℝ :=
  A3val (M3pair (S3pair v)) - A3val (S3pair v)

/-- The mod-3 function induced by `f_B = B∘Mσ − B∘σ`. -/
noncomputable def fB3 (v : ZMod 3 × ZMod 3) : ℝ :=
  B3val (M3pair (S3pair v)) - B3val (S3pair v)

/-- The two `M`-orbits on the nonzero classes modulo `3`, separated by the pair of lines
`x = 0` and `x + y = 0`. -/
def inOrbit0 (v : ZMod 3 × ZMod 3) : Prop := v.1 = 0 ∨ v.1 + v.2 = 0

instance decInOrbit0 (v : ZMod 3 × ZMod 3) : Decidable (inOrbit0 v) := by
  unfold inOrbit0
  infer_instance

/-- Boolean version of `inOrbit0`, used for finite evaluation. -/
def inOrbit0B (v : ZMod 3 × ZMod 3) : Bool := isZeroZ3 v.1 || isZeroZ3 (v.1 + v.2)

/-- Finite computation on `(ℤ/3)²`: the orbit average of `f_A3`. -/
lemma orbitAvg4_fA3 (v : ZMod 3 × ZMod 3) (hv : v ≠ 0) :
    orbitAvg4 fA3 v =
      if inOrbit0B v then -((1 - q3) / 2) else (1 - q3) / 2 := by
  obtain ⟨x, y⟩ := v
  fin_cases x <;> fin_cases y
  all_goals
    first
    | (exfalso; exact hv (by decide))
    | (simp (config := { decide := true }) [orbitAvg4, fA3, inOrbit0B,
        A3val, isZeroZ3, M3pair, S3pair]; ring)

/-- Finite computation on `(ℤ/3)²`: the orbit average of `f_B3` is the negative of that of
`f_A3`. -/
lemma orbitAvg4_fB3 (v : ZMod 3 × ZMod 3) (hv : v ≠ 0) :
    orbitAvg4 fB3 v =
      if inOrbit0B v then ((1 - q3) / 2) else -((1 - q3) / 2) := by
  obtain ⟨x, y⟩ := v
  fin_cases x <;> fin_cases y
  all_goals
    first
    | (exfalso; exact hv (by decide))
    | (simp (config := { decide := true }) [orbitAvg4, fB3, inOrbit0B,
        B3val, isZeroZ3, M3pair, S3pair]; ring)

lemma orbitAvg4_fB3_neg (v : ZMod 3 × ZMod 3) (hv : v ≠ 0) :
    orbitAvg4 fB3 v = - orbitAvg4 fA3 v := by
  rw [orbitAvg4_fB3 v hv, orbitAvg4_fA3 v hv]
  cases inOrbit0B v <;> simp <;> ring


/-! ## The special twists `f_A`, `f_B` and their ladder means -/

/-- `f_A = A∘Mσ − A∘σ` for `A = 1_{3∣n₄}`. -/
def fATwist : Lat → ℝ :=
  fun n => Aind (MphiZ (sigmaZ n)) - Aind (sigmaZ n)

/-- `f_B = B∘Mσ − B∘σ` for `B = 1_{3∣n₀}`. -/
def fBTwist : Lat → ℝ :=
  fun n => Bind (MphiZ (sigmaZ n)) - Bind (sigmaZ n)

lemma Aind_le_one (n : Lat) : Aind n ≤ 1 := by
  have h := abs_Aind_le_one n
  have hn := Aind_nonneg n
  rw [abs_of_nonneg hn] at h; exact h
lemma Bind_le_one (n : Lat) : Bind n ≤ 1 := by
  have h := abs_Bind_le_one n
  have hn := Bind_nonneg n
  rw [abs_of_nonneg hn] at h; exact h

lemma abs_fATwist_le_one (n : Lat) : |fATwist n| ≤ 1 := by
  unfold fATwist
  have h1a := Aind_nonneg (MphiZ (sigmaZ n)); have h1b := Aind_le_one (MphiZ (sigmaZ n))
  have h2a := Aind_nonneg (sigmaZ n); have h2b := Aind_le_one (sigmaZ n)
  rw [abs_le]
  constructor <;> linarith

lemma abs_fBTwist_le_one (n : Lat) : |fBTwist n| ≤ 1 := by
  unfold fBTwist
  have h1a := Bind_nonneg (MphiZ (sigmaZ n)); have h1b := Bind_le_one (MphiZ (sigmaZ n))
  have h2a := Bind_nonneg (sigmaZ n); have h2b := Bind_le_one (sigmaZ n)
  rw [abs_le]
  constructor <;> linarith

lemma rayAverage_fATwist (n : Lat) :
    rayAverage fATwist n = fA3 (mod3Lat n) := by
  unfold fATwist fA3
  rw [rayAverage_sub (f := fun x => Aind (MphiZ (sigmaZ x)))
    (g := fun x => Aind (sigmaZ x)) (C := 1) (by norm_num)
    (fun x => abs_Aind_le_one (MphiZ (sigmaZ x)))
    (fun x => abs_Aind_le_one (sigmaZ x))]
  have h1 : rayAverage (fun x => Aind (MphiZ (sigmaZ x))) n
      = rayAverage Aind (MphiZ (sigmaZ n)) := by
    change rayAverage ((fun y => Aind (MphiZ y)) ∘ sigmaZ) n = _
    rw [show rayAverage ((fun y => Aind (MphiZ y)) ∘ sigmaZ) n
        = rayAverage (fun y => Aind (MphiZ y)) (sigmaZ n) from
        rayAverage_comp_sigma (fun y => Aind (MphiZ y)) n]
    rw [rayAverage_comp_Mphi]
  have h2 : rayAverage (fun x => Aind (sigmaZ x)) n = rayAverage Aind (sigmaZ n) :=
    rayAverage_comp_sigma Aind n
  rw [h1, h2, rayAverage_Aind_eq_A3val, rayAverage_Aind_eq_A3val]
  have hm : mod3Lat (MphiZ (sigmaZ n)) = M3pair (S3pair (mod3Lat n)) := by
    rw [mod3_Mphi, mod3_sigma]
  have hs : mod3Lat (sigmaZ n) = S3pair (mod3Lat n) := mod3_sigma n
  rw [hm, hs]

lemma rayAverage_fBTwist (n : Lat) :
    rayAverage fBTwist n = fB3 (mod3Lat n) := by
  unfold fBTwist fB3
  rw [rayAverage_sub (f := fun x => Bind (MphiZ (sigmaZ x)))
    (g := fun x => Bind (sigmaZ x)) (C := 1) (by norm_num)
    (fun x => abs_Bind_le_one (MphiZ (sigmaZ x)))
    (fun x => abs_Bind_le_one (sigmaZ x))]
  have h1 : rayAverage (fun x => Bind (MphiZ (sigmaZ x))) n
      = rayAverage Bind (MphiZ (sigmaZ n)) := by
    change rayAverage ((fun y => Bind (MphiZ y)) ∘ sigmaZ) n = _
    rw [show rayAverage ((fun y => Bind (MphiZ y)) ∘ sigmaZ) n
        = rayAverage (fun y => Bind (MphiZ y)) (sigmaZ n) from
        rayAverage_comp_sigma (fun y => Bind (MphiZ y)) n]
    rw [rayAverage_comp_Mphi]
  have h2 : rayAverage (fun x => Bind (sigmaZ x)) n = rayAverage Bind (sigmaZ n) :=
    rayAverage_comp_sigma Bind n
  rw [h1, h2, rayAverage_Bind_eq_B3val, rayAverage_Bind_eq_B3val]
  have hm : mod3Lat (MphiZ (sigmaZ n)) = M3pair (S3pair (mod3Lat n)) := by
    rw [mod3_Mphi, mod3_sigma]
  have hs : mod3Lat (sigmaZ n) = S3pair (mod3Lat n) := mod3_sigma n
  rw [hm, hs]

lemma rayAverage_fATwist_iter (d : Lat) (k : ℕ) :
    rayAverage fATwist ((MphiZ^[k]) d) = fA3 ((M3pair^[k]) (mod3Lat d)) := by
  rw [rayAverage_fATwist, mod3_M_iter]

lemma rayAverage_fBTwist_iter (d : Lat) (k : ℕ) :
    rayAverage fBTwist ((MphiZ^[k]) d) = fB3 ((M3pair^[k]) (mod3Lat d)) := by
  rw [rayAverage_fBTwist, mod3_M_iter]

lemma tendsto_ladderMean_fATwist (d : Lat) :
    Tendsto (ladderMeanSeq fATwist d) atTop (𝓝 (orbitAvg4 fA3 (mod3Lat d))) := by
  have hfun : ladderMeanSeq fATwist d
      = fun K => cesaroSeq (fun k : ℕ => fA3 ((M3pair^[k]) (mod3Lat d))) K := by
    funext K
    unfold ladderMeanSeq cesaroSeq
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact rayAverage_fATwist_iter d k
  rw [hfun]
  have h := tendsto_cesaro_M3pair fA3 (mod3Lat d)
  simpa [orbitAvg4] using h

lemma tendsto_ladderMean_fBTwist (d : Lat) :
    Tendsto (ladderMeanSeq fBTwist d) atTop (𝓝 (orbitAvg4 fB3 (mod3Lat d))) := by
  have hfun : ladderMeanSeq fBTwist d
      = fun K => cesaroSeq (fun k : ℕ => fB3 ((M3pair^[k]) (mod3Lat d))) K := by
    funext K
    unfold ladderMeanSeq cesaroSeq
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact rayAverage_fBTwist_iter d k
  rw [hfun]
  have h := tendsto_cesaro_M3pair fB3 (mod3Lat d)
  simpa [orbitAvg4] using h

lemma muPhi_fATwist (d : Lat) :
    muPhi d fATwist = orbitAvg4 fA3 (mod3Lat d) :=
  Filter.Tendsto.limUnder_eq (tendsto_ladderMean_fATwist d)

lemma muPhi_fBTwist (d : Lat) :
    muPhi d fBTwist = orbitAvg4 fB3 (mod3Lat d) :=
  Filter.Tendsto.limUnder_eq (tendsto_ladderMean_fBTwist d)

/-- A primitive reduced direction is not `(0,0) mod 3`. -/
lemma mod3Lat_redLat_ne_zero (d : RedPhi) : mod3Lat (redLat d) ≠ 0 := by
  intro h0
  have hx0 : ((d.1.1 : ℤ) : ZMod 3) = 0 := by
    simpa [mod3Lat, redLat] using congrArg Prod.fst h0
  have hy0 : ((d.1.2 : ℤ) : ZMod 3) = 0 := by
    simpa [mod3Lat, redLat] using congrArg Prod.snd h0
  have hx : (3 : ℕ) ∣ d.1.1 := by
    have := (zmod3_eq_zero_iff_dvd (d.1.1 : ℤ)).mp hx0
    exact_mod_cast this
  have hy : (3 : ℕ) ∣ d.1.2 := by
    have := (zmod3_eq_zero_iff_dvd (d.1.2 : ℤ)).mp hy0
    exact_mod_cast this
  have hg : (3 : ℕ) ∣ Nat.gcd d.1.1 d.1.2 := Nat.dvd_gcd hx hy
  rw [d.2.2.2] at hg
  norm_num at hg


/-! ## A crude bound on `ζ(3)` (needed to locate the dominant ladder at `φ`) -/

/-- `ζ(3) = ∑_{n ≥ 1} n⁻³` on `ℕ`. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, (((n : ℝ) ^ 3)⁻¹)

lemma zeta3_eq_tsum : zeta3 = ∑' n : ℕ, (((n : ℝ) ^ 3)⁻¹) := rfl

lemma zeta3_le_11_over_8 : zeta3 ≤ 11 / 8 := by
  let a : ℕ → ℝ := fun n => (((n : ℝ) ^ 3)⁻¹)
  let b : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ) - 1 / ((n + 4 : ℕ) : ℝ))
  have ha : Summable a := summable_cube_inv
  -- partial sums of `b` telescope
  have hb_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, b n
      = (1 / 2 : ℝ) * (1 / 3 - 1 / ((N + 3 : ℕ) : ℝ)) := by
    intro N
    induction N with
    | zero => simp [b]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [b]
        push_cast
        ring
  have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    unfold b
    have h1 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 4 : ℕ) : ℝ) := by positivity
    have hlt : 1 / ((n + 4 : ℕ) : ℝ) ≤ 1 / ((n + 3 : ℕ) : ℝ) := by
      rw [one_div, one_div]
      exact inv_anti₀ h1 (by exact_mod_cast Nat.le_succ (n + 3))
    positivity
  have hb_tendsto : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b n) atTop (𝓝 (1 / 6)) := by
    have hcast : Tendsto (fun N : ℕ => ((N + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3)
    have hinv : Tendsto (fun N : ℕ => (((N + 3 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast
    have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ) * (1 / 3))).sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.mul hinv)
    have hval : (1 / 2 : ℝ) * (1 / 3) - (1 / 2 : ℝ) * 0 = 1 / 6 := by norm_num
    rw [hval] at hlim
    refine hlim.congr ?_
    intro N
    rw [hb_sum N]
    ring
  have hb_hasSum : HasSum b (1 / 6) :=
    (hasSum_iff_tendsto_nat_of_nonneg hb_nonneg (1 / 6)).mpr hb_tendsto
  have hb_summable : Summable b := hb_hasSum.summable
  -- pointwise domination of the tail `a (n+3)`
  have htail_le : ∀ n : ℕ, a (n + 3) ≤ b n := by
    intro n
    unfold a b
    set k : ℕ := n + 3 with hk
    have hk3 : 3 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hineq : (k : ℝ) ^ 2 ≥ 2 * (k : ℝ) + 2 := by
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    have hden : 2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1]
      nlinarith [hkpos]
    have hle : (((k : ℝ) ^ 3)⁻¹) ≤ (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hden
    have hbeq : (1 / 2 : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
        = (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1]
      field_simp
      ring
    have hn4 : n + 4 = k + 1 := by omega
    rw [hn4, hbeq]
    exact hle
  -- split `ζ(3)` into `a 0 + a 1 + a 2 + ∑ a(n+3)`
  have hsplit1 : ∑' n : ℕ, a n = a 0 + ∑' n : ℕ, a (n + 1) :=
    ha.tsum_eq_zero_add
  have ha1 : Summable (fun n : ℕ => a (n + 1)) := (summable_nat_add_iff 1).mpr ha
  have hsplit2 : ∑' n : ℕ, a (n + 1) = a 1 + ∑' n : ℕ, a (n + 2) := by
    have := ha1.tsum_eq_zero_add
    simpa [Nat.add_assoc] using this
  have ha2 : Summable (fun n : ℕ => a (n + 2)) := (summable_nat_add_iff 2).mpr ha
  have hsplit3 : ∑' n : ℕ, a (n + 2) = a 2 + ∑' n : ℕ, a (n + 3) := by
    have := ha2.tsum_eq_zero_add
    simpa [Nat.add_assoc] using this
  have htail_summable : Summable (fun n : ℕ => a (n + 3)) :=
    (summable_nat_add_iff 3).mpr ha
  have htail_tsum_le : (∑' n : ℕ, a (n + 3)) ≤ ∑' n : ℕ, b n :=
    Summable.tsum_le_tsum htail_le htail_summable hb_summable
  have hb_tsum : (∑' n : ℕ, b n) = 1 / 6 := hb_hasSum.tsum_eq
  have hzeta : zeta3 = a 0 + a 1 + a 2 + ∑' n : ℕ, a (n + 3) := by
    unfold zeta3
    change ∑' n : ℕ, a n = _
    rw [hsplit1, hsplit2, hsplit3]
    ring
  have hvals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1 / 8 := by
    unfold a
    norm_num
  have hbound : zeta3 ≤ 0 + 1 + 1 / 8 + 1 / 6 := by
    rw [hzeta, hvals.1, hvals.2.1, hvals.2.2]
    have := htail_tsum_le
    rw [hb_tsum] at this
    linarith
  have hconst : (0 + 1 + 1 / 8 + 1 / 6 : ℝ) ≤ 11 / 8 := by norm_num
  linarith

lemma zeta3_sq_lt_two : zeta3 ^ 2 < 2 := by
  have hz0 : 0 ≤ zeta3 := by
    unfold zeta3
    positivity
  have h := zeta3_le_11_over_8
  nlinarith


/-! ## The weight of the dominant ladder and the zero orbit at `φ` -/

lemma majorPhi_nonneg (p : ℕ × ℕ) : 0 ≤ majorPhi p := by
  unfold majorPhi; positivity

lemma tsum_majorPhi : (∑' p : ℕ × ℕ, majorPhi p) = zeta3 ^ 2 := by
  rw [summable_majorPhi.tsum_prod]
  have hinner : ∀ b : ℕ, (∑' c : ℕ, majorPhi (b, c))
      = (((b : ℝ) ^ 3)⁻¹) * zeta3 := by
    intro b
    unfold majorPhi zeta3
    exact tsum_mul_left (f := fun c : ℕ => ((c : ℝ) ^ 3)⁻¹) (a := ((b : ℝ) ^ 3)⁻¹)
  simp_rw [hinner]
  have hcomm : ∀ b : ℕ, (((b : ℝ) ^ 3)⁻¹) * zeta3 = zeta3 * (((b : ℝ) ^ 3)⁻¹) :=
    fun b => mul_comm _ _
  simp_rw [hcomm]
  rw [tsum_mul_left]
  change zeta3 * ∑' b : ℕ, (((b : ℝ) ^ 3)⁻¹) = zeta3 ^ 2
  rw [sq]
  rfl

lemma WPhi_le_zeta3_sq : WPhi ≤ zeta3 ^ 2 := by
  let S : Set (ℕ × ℕ) := {p | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1}
  have hmajor_sub : Summable (fun d : RedPhi => majorPhi (d.1.1, d.1.2)) :=
    summable_majorPhi.comp_injective (fun a b h => by
      apply Subtype.ext
      simpa using h)
  have hsum1 : WPhi = ∑' d : RedPhi, wPhi d := rfl
  rw [hsum1]
  calc (∑' d : RedPhi, wPhi d)
      ≤ ∑' d : RedPhi, majorPhi (d.1.1, d.1.2) :=
        Summable.tsum_le_tsum (fun d => wPhi_le_major d) summable_wPhi hmajor_sub
    _ = ∑' p : ℕ × ℕ, if p ∈ S then majorPhi p else 0 := by
        have hsub := tsum_subtype (s := S) (f := majorPhi)
        have hcomp : (∑' d : RedPhi, majorPhi (d.1.1, d.1.2))
            = ∑' d : ↥S, majorPhi (d : ℕ × ℕ) := by
          refine tsum_congr (fun d => ?_)
          simp [S, RedPhi]
        rw [hcomp, hsub]
        refine tsum_congr (fun p => ?_)
        by_cases hp : p ∈ S <;> simp [Set.indicator, hp]
    _ ≤ ∑' p : ℕ × ℕ, majorPhi p := by
        refine Summable.tsum_le_tsum (fun p => ?_) ?_ summable_majorPhi
        · by_cases hp : p ∈ S
          · simp [hp]
          · simp [hp, majorPhi_nonneg p]
        · refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) summable_majorPhi
          · by_cases hp : p ∈ S
            · simpa [hp] using majorPhi_nonneg p
            · simp [hp]
          · by_cases hp : p ∈ S
            · simp [hp]
            · simpa [hp] using majorPhi_nonneg p
    _ = zeta3 ^ 2 := tsum_majorPhi

lemma WPhi_lt_two : WPhi < 2 := by
  have h1 := WPhi_le_zeta3_sq
  have h2 := zeta3_sq_lt_two
  linarith

/-- The weight of the `M`-orbit `{L_x,L_{x+y}}` (the orbit containing `(0,1)`). -/
noncomputable def WPhi0 : ℝ :=
  ∑' d : RedPhi, if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0

lemma d0_red : (⟨(1, 1), by decide⟩ : RedPhi) = ⟨(1, 1), by decide⟩ := rfl

lemma not_inOrbit0_red_d0 :
    ¬ inOrbit0B (mod3Lat (redLat ⟨(1, 1), by decide⟩)) = true := by
  decide

lemma WPhi0_le_remaining :
    WPhi0 ≤ ∑' d : RedPhi, if d = ⟨(1, 1), by decide⟩ then 0 else wPhi d := by
  let d0 : RedPhi := ⟨(1, 1), by decide⟩
  have hterm : ∀ d : RedPhi,
      (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0)
        ≤ (if d = d0 then 0 else wPhi d) := by
    intro d
    by_cases hd : d = d0
    · subst hd
      have hnot : ¬ inOrbit0B (mod3Lat (redLat d0)) = true := by decide
      simp [hnot]
    · by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
      · simp [hb, hd]
      · simp [hb, hd, wPhi_nonneg d]
  have hsum_left : Summable (fun d : RedPhi =>
      if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) := by
    refine Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact wPhi_nonneg d; exact le_rfl])
      (fun d => by split_ifs <;> [exact le_rfl; exact wPhi_nonneg d]) summable_wPhi
  have hsum_right : Summable (fun d : RedPhi => if d = d0 then 0 else wPhi d) := by
    refine Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact le_rfl; exact wPhi_nonneg d])
      (fun d => by split_ifs <;> [exact wPhi_nonneg d; exact le_rfl]) summable_wPhi
  exact Summable.tsum_le_tsum hterm hsum_left hsum_right

lemma WPhi0_le_W_minus_one :
    WPhi0 ≤ WPhi - 1 := by
  let d0 : RedPhi := ⟨(1, 1), by decide⟩
  have hw0 : wPhi d0 = 1 := by norm_num [wPhi, NphiZ, d0]
  have hsplit := summable_wPhi.tsum_eq_add_tsum_ite d0
  have hrem : (∑' d : RedPhi, if d = d0 then 0 else wPhi d) = WPhi - 1 := by
    unfold WPhi
    rw [hsplit, hw0]
    ring
  have h := WPhi0_le_remaining
  rw [hrem] at h
  exact h

lemma WPhi0_lt_one : WPhi0 < 1 := by
  have h1 := WPhi0_le_W_minus_one
  have h2 := WPhi_lt_two
  linarith

lemma WPhi_sub_two_WPhi0_pos : 0 < WPhi - 2 * WPhi0 := by
  have h1 := WPhi0_le_W_minus_one
  have h2 := WPhi_lt_two
  linarith


/-! ## The evaluations of `D` on `A = 1_{3∣n₄}` and `B = 1_{3∣n₀}` -/

lemma rayAverage_Aind_Msigma (n : Lat) :
    rayAverage (fun x => Aind (MphiZ (sigmaZ x))) n
      = A3val (M3pair (S3pair (mod3Lat n))) := by
  calc rayAverage (fun x => Aind (MphiZ (sigmaZ x))) n
      = rayAverage (fun y => Aind (MphiZ y)) (sigmaZ n) :=
        rayAverage_comp_sigma (fun y => Aind (MphiZ y)) n
    _ = rayAverage Aind (MphiZ (sigmaZ n)) :=
        rayAverage_comp_Mphi Aind (sigmaZ n)
    _ = A3val (mod3Lat (MphiZ (sigmaZ n))) := rayAverage_Aind_eq_A3val _
    _ = A3val (M3pair (S3pair (mod3Lat n))) := by rw [mod3_Mphi, mod3_sigma]

lemma rayAverage_Bind_Msigma (n : Lat) :
    rayAverage (fun x => Bind (MphiZ (sigmaZ x))) n
      = B3val (M3pair (S3pair (mod3Lat n))) := by
  calc rayAverage (fun x => Bind (MphiZ (sigmaZ x))) n
      = rayAverage (fun y => Bind (MphiZ y)) (sigmaZ n) :=
        rayAverage_comp_sigma (fun y => Bind (MphiZ y)) n
    _ = rayAverage Bind (MphiZ (sigmaZ n)) :=
        rayAverage_comp_Mphi Bind (sigmaZ n)
    _ = B3val (mod3Lat (MphiZ (sigmaZ n))) := rayAverage_Bind_eq_B3val _
    _ = B3val (M3pair (S3pair (mod3Lat n))) := by rw [mod3_Mphi, mod3_sigma]

lemma rayAverage_Aind_Msigma_iter (d : Lat) (k : ℕ) :
    rayAverage (fun x => Aind (MphiZ (sigmaZ x))) ((MphiZ^[k]) d)
      = A3val (M3pair (S3pair ((M3pair^[k]) (mod3Lat d)))) := by
  rw [rayAverage_Aind_Msigma, mod3_M_iter]

lemma rayAverage_Bind_Msigma_iter (d : Lat) (k : ℕ) :
    rayAverage (fun x => Bind (MphiZ (sigmaZ x))) ((MphiZ^[k]) d)
      = B3val (M3pair (S3pair ((M3pair^[k]) (mod3Lat d)))) := by
  rw [rayAverage_Bind_Msigma, mod3_M_iter]

lemma tendsto_ladderMean_Aind_Msigma (d : Lat) :
    Tendsto (ladderMeanSeq (fun x => Aind (MphiZ (sigmaZ x))) d) atTop
      (𝓝 (orbitAvg4 (fun v => A3val (M3pair (S3pair v))) (mod3Lat d))) := by
  have hfun : ladderMeanSeq (fun x => Aind (MphiZ (sigmaZ x))) d
      = fun K => cesaroSeq (fun k : ℕ =>
          A3val (M3pair (S3pair ((M3pair^[k]) (mod3Lat d))))) K := by
    funext K
    unfold ladderMeanSeq cesaroSeq
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact rayAverage_Aind_Msigma_iter d k
  rw [hfun]
  simpa [orbitAvg4] using
    tendsto_cesaro_M3pair (fun v => A3val (M3pair (S3pair v))) (mod3Lat d)

lemma tendsto_ladderMean_Bind_Msigma (d : Lat) :
    Tendsto (ladderMeanSeq (fun x => Bind (MphiZ (sigmaZ x))) d) atTop
      (𝓝 (orbitAvg4 (fun v => B3val (M3pair (S3pair v))) (mod3Lat d))) := by
  have hfun : ladderMeanSeq (fun x => Bind (MphiZ (sigmaZ x))) d
      = fun K => cesaroSeq (fun k : ℕ =>
          B3val (M3pair (S3pair ((M3pair^[k]) (mod3Lat d))))) K := by
    funext K
    unfold ladderMeanSeq cesaroSeq
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact rayAverage_Bind_Msigma_iter d k
  rw [hfun]
  simpa [orbitAvg4] using
    tendsto_cesaro_M3pair (fun v => B3val (M3pair (S3pair v))) (mod3Lat d)

lemma muPhi_fATwist_red (d : RedPhi) :
    muPhi (redLat d) fATwist =
      if inOrbit0B (mod3Lat (redLat d)) then -((1 - q3) / 2) else (1 - q3) / 2 := by
  rw [muPhi_fATwist]
  exact orbitAvg4_fA3 _ (mod3Lat_redLat_ne_zero d)

lemma muPhi_fBTwist_red (d : RedPhi) :
    muPhi (redLat d) fBTwist =
      if inOrbit0B (mod3Lat (redLat d)) then ((1 - q3) / 2) else -((1 - q3) / 2) := by
  rw [muPhi_fBTwist]
  exact orbitAvg4_fB3 _ (mod3Lat_redLat_ne_zero d)

lemma summable_orbit0_weight :
    Summable (fun d : RedPhi =>
      if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) := by
  refine Summable.of_nonneg_of_le
    (fun d => by split_ifs <;> [exact wPhi_nonneg d; exact le_rfl])
    (fun d => by split_ifs <;> [exact le_rfl; exact wPhi_nonneg d]) summable_wPhi

lemma orbit0_tsum_eq_WPhi0 :
    (∑' d : RedPhi, if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) = WPhi0 := rfl

/-- Exact weighted sum for `f_A`: `∑ w_O μ_O(f_A) = ((1−3⁻⁶)/2)(W − 2W₀)`. -/
lemma tsum_weight_mu_fATwist :
    (∑' d : RedPhi, wPhi d * muPhi (redLat d) fATwist)
      = ((1 - q3) / 2) * (WPhi - 2 * WPhi0) := by
  let c : ℝ := (1 - q3) / 2
  have hsm := summable_orbit0_weight
  have hcw : Summable (fun d : RedPhi => c * wPhi d) := summable_wPhi.mul_left c
  have h2 := hsm.mul_left (2 * c)
  have hpt : ∀ d : RedPhi, wPhi d * muPhi (redLat d) fATwist
      = c * wPhi d - (2 * c) *
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) := by
    intro d
    rw [muPhi_fATwist_red]
    by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
    · simp only [if_pos hb]
      simp [c]
      ring
    · simp only [if_neg hb]
      simp [c]
      ring
  calc (∑' d : RedPhi, wPhi d * muPhi (redLat d) fATwist)
      = ∑' d : RedPhi, (c * wPhi d - (2 * c) *
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0)) :=
        tsum_congr hpt
    _ = (∑' d : RedPhi, c * wPhi d) - (∑' d : RedPhi, (2 * c) *
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0)) :=
        Summable.tsum_sub hcw h2
    _ = c * WPhi - (2 * c) * WPhi0 := by
        rw [tsum_mul_left, tsum_mul_left]
        rfl
    _ = ((1 - q3) / 2) * (WPhi - 2 * WPhi0) := by
        simp only [c]
        ring

/-- Exact weighted sum for `f_B`: the negative of that for `f_A`. -/
lemma tsum_weight_mu_fBTwist :
    (∑' d : RedPhi, wPhi d * muPhi (redLat d) fBTwist)
      = -(((1 - q3) / 2) * (WPhi - 2 * WPhi0)) := by
  let c : ℝ := (1 - q3) / 2
  have hsm := summable_orbit0_weight
  have hcw : Summable (fun d : RedPhi => c * wPhi d) := summable_wPhi.mul_left c
  have h2 := hsm.mul_left (2 * c)
  have hpt : ∀ d : RedPhi, wPhi d * muPhi (redLat d) fBTwist
      = -(c * wPhi d) + (2 * c) *
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) := by
    intro d
    rw [muPhi_fBTwist_red]
    by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
    · simp only [if_pos hb]
      simp [c]
      ring
    · simp only [if_neg hb]
      simp [c]
      ring
  have hneg : Summable (fun d : RedPhi => -(c * wPhi d)) := hcw.neg
  calc (∑' d : RedPhi, wPhi d * muPhi (redLat d) fBTwist)
      = ∑' d : RedPhi, (-(c * wPhi d) + (2 * c) *
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0)) :=
        tsum_congr hpt
    _ = (∑' d : RedPhi, -(c * wPhi d)) + (∑' d : RedPhi, (2 * c) *
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0)) :=
        Summable.tsum_add hneg h2
    _ = -(c * WPhi) + (2 * c) * WPhi0 := by
        rw [tsum_neg, tsum_mul_left, tsum_mul_left]
        rfl
    _ = -(((1 - q3) / 2) * (WPhi - 2 * WPhi0)) := by
        simp only [c]
        ring

/-- Formula for `D(A)`. -/
lemma defect_A_formula :
    defect Aind = ((1 - q3) / (4 * WPhi)) * (WPhi - 2 * WPhi0) := by
  have hAs : (fun n : Lat => Aind (sigmaZ n)) = Aind := funext Aind_comp_sigma
  have h1 : defect Aind = (1 / 2 : ℝ) * TId fATwist := by
    have h := thm_defect_i Aind (C := 1) (by norm_num) abs_Aind_le_one
      (fun d => ⟨_, tendsto_ladderMean_Aind (redLat d)⟩)
      (by
        intro d
        rw [hAs]
        exact ⟨_, tendsto_ladderMean_Aind (redLat d)⟩)
      (fun d => ⟨_, tendsto_ladderMean_Aind_Msigma (redLat d)⟩)
    exact h
  rw [h1]
  unfold TId
  rw [tsum_weight_mu_fATwist]
  have hWne : WPhi ≠ 0 := WPhi_ne_zero
  field_simp [hWne]
  ring

/-- Formula for `D(B)`. -/
lemma defect_B_formula :
    defect Bind = -(((1 - q3) / (4 * WPhi)) * (WPhi - 2 * WPhi0)) := by
  have hBs : (fun n : Lat => Bind (sigmaZ n)) = Bind := funext Bind_comp_sigma
  have h1 : defect Bind = (1 / 2 : ℝ) * TId fBTwist := by
    have h := thm_defect_i Bind (C := 1) (by norm_num) abs_Bind_le_one
      (fun d => ⟨_, tendsto_ladderMean_Bind (redLat d)⟩)
      (by
        intro d
        rw [hBs]
        exact ⟨_, tendsto_ladderMean_Bind (redLat d)⟩)
      (fun d => ⟨_, tendsto_ladderMean_Bind_Msigma (redLat d)⟩)
    exact h
  rw [h1]
  unfold TId
  rw [tsum_weight_mu_fBTwist]
  have hWne : WPhi ≠ 0 := WPhi_ne_zero
  field_simp [hWne]
  ring

lemma q3_lt_one : q3 < 1 := by
  unfold q3
  norm_num [zpow_neg]

lemma D_A_pos : 0 < defect Aind := by
  rw [defect_A_formula]
  have h1 : 0 < 1 - q3 := by linarith [q3_lt_one]
  have h2 : 0 < WPhi - 2 * WPhi0 := WPhi_sub_two_WPhi0_pos
  have h3 : 0 < 4 * WPhi := by have := WPhi_pos; positivity
  positivity

lemma D_B_neg : defect Bind < 0 := by
  rw [defect_B_formula]
  have hpos := D_A_pos
  rw [defect_A_formula] at hpos
  linarith

lemma D_A_eq_neg_D_B : defect Aind = - defect Bind := by
  rw [defect_A_formula, defect_B_formula]
  ring


/-! ## Sign obstruction, norm bound, and distance from states -/

/-- The three systems of ladder means needed to define the defect calculation for `f`. -/
def HasDefectMeans (f : Lat → ℝ) : Prop :=
  (∀ d : RedPhi, ∃ L : ℝ, Tendsto (ladderMeanSeq f (redLat d)) atTop (𝓝 L)) ∧
  (∀ d : RedPhi, ∃ L : ℝ,
    Tendsto (ladderMeanSeq (fun n => f (sigmaZ n)) (redLat d)) atTop (𝓝 L)) ∧
  (∀ d : RedPhi, ∃ L : ℝ,
    Tendsto (ladderMeanSeq (fun n => f (MphiZ (sigmaZ n))) (redLat d)) atTop (𝓝 L))

lemma abs_TId_le_of_means {g : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n, |g n| ≤ C)
    (hm : ∀ d : RedPhi, ∃ L : ℝ, Tendsto (ladderMeanSeq g (redLat d)) atTop (𝓝 L)) :
    |TId g| ≤ C := by
  have hsum := summable_weight_mu hC hg hm
  unfold TId
  rw [abs_div, abs_of_pos WPhi_pos, div_le_iff₀ WPhi_pos]
  have hnorm : |∑' d : RedPhi, wPhi d * muPhi (redLat d) g|
      ≤ ∑' d : RedPhi, |wPhi d * muPhi (redLat d) g| := by
    have hnormsum : Summable (fun d : RedPhi => ‖wPhi d * muPhi (redLat d) g‖) := by
      simpa only [Real.norm_eq_abs] using hsum.abs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnormsum
  have hterm : (∑' d : RedPhi, |wPhi d * muPhi (redLat d) g|)
      ≤ ∑' d : RedPhi, C * wPhi d := by
    refine Summable.tsum_le_tsum (fun d => ?_) hsum.abs (summable_wPhi.mul_left C)
    rw [abs_mul, abs_of_nonneg (wPhi_nonneg d)]
    have hb := abs_muPhi_le_of_tendsto hC hg (hm d)
    calc wPhi d * |muPhi (redLat d) g| ≤ wPhi d * C :=
          mul_le_mul_of_nonneg_left hb (wPhi_nonneg d)
      _ = C * wPhi d := by ring
  have htsumC : (∑' d : RedPhi, C * wPhi d) = C * WPhi := tsum_mul_left
  exact le_trans hnorm (le_trans hterm (le_of_eq htsumC))

/-- **Norm bound**: on its domain, `|D(f)| ≤ ‖f‖∞`. -/
theorem abs_defect_le_of_means {f : Lat → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : HasDefectMeans f) :
    |defect f| ≤ C := by
  rcases hm with ⟨hfm, hfs, hfms⟩
  have h := thm_defect_i f hC hf hfm hfs hfms
  let F : Lat → ℝ := fun n => f (MphiZ (sigmaZ n)) - f (sigmaZ n)
  have hFbound : ∀ n, |F n| ≤ 2 * C := by
    intro n
    calc |f (MphiZ (sigmaZ n)) - f (sigmaZ n)|
        ≤ |f (MphiZ (sigmaZ n))| + |f (sigmaZ n)| := abs_sub _ _
      _ ≤ C + C := add_le_add (hf _) (hf _)
      _ = 2 * C := by ring
  have h2C : 0 ≤ 2 * C := by positivity
  have hFmean : ∀ d : RedPhi, ∃ L : ℝ,
      Tendsto (ladderMeanSeq F (redLat d)) atTop (𝓝 L) := by
    intro d
    exact exists_tendsto_ladder_sub hC (fun n => hf (MphiZ (sigmaZ n)))
      (fun n => hf (sigmaZ n)) (hfms d) (hfs d)
  have hF := abs_TId_le_of_means h2C hFbound hFmean
  rw [h]
  have : |(1 / 2 : ℝ) * TId F| = (1 / 2 : ℝ) * |TId F| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [this]
  linarith

/-- **No non-negative functional can be `D` or a scalar multiple of `D`.** -/
theorem no_nonnegative_functional_eq_defect (Φ : (Lat → ℝ) → ℝ)
    (hpos : ∀ f : Lat → ℝ, (∀ n, 0 ≤ f n) → 0 ≤ Φ f) :
    ¬ ∃ c : ℝ, ∀ f : Lat → ℝ, defect f = c * Φ f := by
  rintro ⟨c, hc⟩
  have hA : 0 ≤ Φ Aind := hpos Aind Aind_nonneg
  have hB : 0 ≤ Φ Bind := hpos Bind Bind_nonneg
  have hDA : 0 < defect Aind := D_A_pos
  have hDB : defect Bind < 0 := D_B_neg
  have eA : defect Aind = c * Φ Aind := hc Aind
  have eB : defect Bind = c * Φ Bind := hc Bind
  rcases lt_trichotomy c 0 with hcneg | hc0 | hcpos
  · nlinarith
  · subst c
    rw [zero_mul] at eA
    linarith
  · nlinarith

/-- A state on bounded lattice functions: positive linear unital. -/
def IsState (Φ : (Lat → ℝ) → ℝ) : Prop :=
  (∀ f : Lat → ℝ, (∀ n, 0 ≤ f n) → 0 ≤ Φ f) ∧
  (∀ f g : Lat → ℝ, Φ (fun n => f n + g n) = Φ f + Φ g) ∧
  (∀ (a : ℝ) (f : Lat → ℝ), Φ (fun n => a * f n) = a * Φ f) ∧
  Φ (fun _ => 1) = 1

/-- The constant-one twist has Cesàro limit `1` along every ladder. -/
lemma tendsto_ladderMean_one (d : Lat) :
    Tendsto (ladderMeanSeq (fun _ : Lat => (1 : ℝ)) d) atTop (𝓝 1) := by
  have heq : ∀ᶠ K : ℕ in atTop, ladderMeanSeq (fun _ : Lat => (1 : ℝ)) d K = 1 := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    unfold ladderMeanSeq
    have hsum : ∑ k ∈ Finset.range K, rayAverage (fun _ : Lat => (1 : ℝ))
        ((MphiZ^[k]) d) = (K : ℝ) := by
      have hpt : ∀ k ∈ Finset.range K, rayAverage (fun _ : Lat => (1 : ℝ))
          ((MphiZ^[k]) d) = 1 := fun k _ => rayAverage_one _
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
    rw [hsum]
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hK
    exact div_self hKne
  exact tendsto_const_nhds.congr' (heq.mono (fun K hK => hK.symm))

lemma muPhi_one (d : Lat) : muPhi d (fun _ : Lat => (1 : ℝ)) = 1 :=
  Filter.Tendsto.limUnder_eq (tendsto_ladderMean_one d)

/-- The constant-one twist has all relevant ladder means. -/
lemma hasDefectMeans_one : HasDefectMeans (fun _ : Lat => (1 : ℝ)) := by
  have hsame_sigma : (fun n : Lat => (fun _ : Lat => (1 : ℝ)) (sigmaZ n))
      = (fun _ : Lat => (1 : ℝ)) := rfl
  have hsame_MS : (fun n : Lat => (fun _ : Lat => (1 : ℝ)) (MphiZ (sigmaZ n)))
      = (fun _ : Lat => (1 : ℝ)) := rfl
  refine ⟨fun d => ⟨1, tendsto_ladderMean_one (redLat d)⟩, ?_, ?_⟩
  · intro d
    rw [hsame_sigma]
    exact ⟨1, tendsto_ladderMean_one (redLat d)⟩
  · intro d
    rw [hsame_MS]
    exact ⟨1, tendsto_ladderMean_one (redLat d)⟩

lemma TId_one : TId (fun _ : Lat => (1 : ℝ)) = 1 := by
  unfold TId
  have hpt : ∀ d : RedPhi,
      wPhi d * muPhi (redLat d) (fun _ : Lat => (1 : ℝ)) = wPhi d := by
    intro d
    rw [muPhi_one]
    ring
  rw [tsum_congr hpt]
  exact div_self WPhi_ne_zero

lemma defect_one : defect (fun _ : Lat => (1 : ℝ)) = 0 := by
  unfold defect rhoFun Tsigma
  have hcomp : (fun n : Lat => (fun _ : Lat => (1 : ℝ)) (MphiZ n)) =
      (fun _ : Lat => (1 : ℝ)) := rfl
  rw [hcomp, TId_one]
  ring

/-- The operator norm of `D` on the unit ball of its domain. -/
noncomputable def opNormDefect : ENNReal :=
  ⨆ f : {f : Lat → ℝ // HasDefectMeans f ∧ ∀ n, |f n| ≤ 1},
    ENNReal.ofReal |defect f.1|

lemma opNormDefect_le_one : opNormDefect ≤ 1 := by
  unfold opNormDefect
  refine iSup_le (fun f => ?_)
  have h := abs_defect_le_of_means (C := 1) (by norm_num) f.2.2 f.2.1
  have h0 : 0 ≤ |defect f.1| := abs_nonneg _
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

/-- The `D`-versus-state distance on the unit ball of the domain. -/
noncomputable def distDefectState (Φ : (Lat → ℝ) → ℝ) : ENNReal :=
  ⨆ f : {f : Lat → ℝ // HasDefectMeans f ∧ ∀ n, |f n| ≤ 1},
    ENNReal.ofReal |defect f.1 - Φ f.1|

lemma one_le_distDefectState (Φ : (Lat → ℝ) → ℝ) (hΦ1 : Φ (fun _ => 1) = 1) :
    1 ≤ distDefectState Φ := by
  let one : {f : Lat → ℝ // HasDefectMeans f ∧ ∀ n, |f n| ≤ 1} :=
    ⟨fun _ => 1, hasDefectMeans_one, fun n => by norm_num⟩
  have hterm : ENNReal.ofReal |defect one.1 - Φ one.1| = 1 := by
    have hD1 : defect one.1 = 0 := defect_one
    rw [hD1, hΦ1]
    norm_num
  have hle : ENNReal.ofReal |defect one.1 - Φ one.1|
      ≤ distDefectState Φ := by
    unfold distDefectState
    exact le_iSup (fun f : {f : Lat → ℝ // HasDefectMeans f ∧ ∀ n, |f n| ≤ 1} =>
      ENNReal.ofReal |defect f.1 - Φ f.1|) one
  rw [hterm] at hle
  exact hle


/-! ## Conjugation identities and vanishing at the square-root locus -/

/-- General conjugation identity: for an involution `σ`, `σ M^k = (σMσ)^k σ`. -/
lemma sigma_comp_iter_conj {X : Type*} (σ M : X → X) (hσ : ∀ x, σ (σ x) = x) (k : ℕ) (x : X) :
    σ ((M^[k]) x) = ((fun y => σ (M (σ y)))^[k]) (σ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : σ (M ((M^[k]) x)) = (fun y => σ (M (σ y))) (σ ((M^[k]) x)) := by
        simp only [Function.comp_apply]
        rw [hσ]
      rw [h1, ih]

/-- The conjugated matrix `P = σ M_φ σ` at `φ`. -/
def PphiZ (n : Lat) : Lat := sigmaZ (MphiZ (sigmaZ n))

/-- `σ M_φ^k = P_φ^k σ` on `ℤ²`. -/
lemma sigmaZ_comp_Mphi_iter (k : ℕ) (n : Lat) :
    sigmaZ ((MphiZ^[k]) n) = (PphiZ^[k]) (sigmaZ n) := by
  exact sigma_comp_iter_conj sigmaZ MphiZ sigmaZ_sigmaZ k n

/-- The inverse action of `M_φ = [[1,1],[1,2]]`. -/
def MphiInvZ (n : Lat) : Lat := (2 * n.1 - n.2, -n.1 + n.2)

lemma MphiZ_comp_inv (n : Lat) : MphiZ (MphiInvZ n) = n := by
  ext <;> simp [MphiZ, MphiInvZ] <;> ring

lemma MphiInvZ_comp_Mphi (n : Lat) : MphiInvZ (MphiZ n) = n := by
  ext <;> simp [MphiZ, MphiInvZ] <;> ring

lemma PphiZ_ne_MphiInvZ : ¬ (∀ n : Lat, PphiZ n = MphiInvZ n) := by
  intro h
  have h10 := h (1, 0)
  have hp : PphiZ (1, 0) = (1, -1) := by
    simp [PphiZ, MphiZ, sigmaZ]
  have hi : MphiInvZ (1, 0) = (2, -1) := by
    simp [MphiInvZ]
  rw [hp, hi] at h10
  norm_num at h10

/-- Generic multiplication matrix for a quadratic algebraic integer `r` with trace `T` and
norm `N`: multiplication by `e + f r` on coordinates `(x,y)` with `r² = T r − N`. -/
def Mquad (T N e f : ℤ) (n : Lat) : Lat :=
  (e * n.1 - f * N * n.2, f * n.1 + (e + f * T) * n.2)

/-- `σ M_quad σ` is the conjugated action. -/
def Pquad (T N e f : ℤ) (n : Lat) : Lat :=
  sigmaZ (Mquad T N e f (sigmaZ n))

/-- The candidate inverse of `M_quad` when `e(e+fT)+f²N = 1`. -/
def MquadInv (T N e f : ℤ) (n : Lat) : Lat :=
  ((e + f * T) * n.1 + f * N * n.2, -f * n.1 + e * n.2)

lemma Mquad_comp_MquadInv (T N e f : ℤ)
    (hdet : e * (e + f * T) + f * f * N = 1) (n : Lat) :
    Mquad T N e f (MquadInv T N e f n) = n := by
  ext
  · simp [Mquad, MquadInv]
    linear_combination (n.1 : ℤ) * hdet
  · simp [Mquad, MquadInv]
    linear_combination (n.2 : ℤ) * hdet

lemma MquadInv_comp_Mquad (T N e f : ℤ)
    (hdet : e * (e + f * T) + f * f * N = 1) (n : Lat) :
    MquadInv T N e f (Mquad T N e f n) = n := by
  ext
  · simp [Mquad, MquadInv]
    linear_combination (n.1 : ℤ) * hdet
  · simp [Mquad, MquadInv]
    linear_combination (n.2 : ℤ) * hdet

/-- `P = σMσ` equals the matrix inverse `M^{-1}` exactly when `f(r+r')=0`, i.e. when
`r+r'=0` for a genuine irrational unit (`f ≠ 0`). -/
lemma Pquad_eq_MquadInv_iff (T N e f : ℤ) (hf : f ≠ 0)
    (hdet : e * (e + f * T) + f * f * N = 1) :
    (∀ n : Lat, Pquad T N e f n = MquadInv T N e f n) ↔ T = 0 := by
  constructor
  · intro h
    have h10 := congrArg Prod.fst (h (1, 0))
    simp [Pquad, Mquad, MquadInv, sigmaZ] at h10
    rcases h10 with hf0 | hT
    · exact absurd hf0 hf
    · exact hT
  · intro hT
    intro n
    ext
    · simp [Pquad, Mquad, MquadInv, sigmaZ, hT]
    · simp [Pquad, Mquad, MquadInv, sigmaZ, hT]
      ring

/-- For `det = e(e+fT)+f²N = 1` and `f ≠ 0`, `σ M_quad σ` is a left inverse of `M_quad`
exactly when `T = r+r' = 0`. -/
lemma Pquad_comp_Mquad_eq_id_iff (T N e f : ℤ) (hf : f ≠ 0)
    (hdet : e * (e + f * T) + f * f * N = 1) :
    (∀ n : Lat, Pquad T N e f (Mquad T N e f n) = n) ↔ T = 0 := by
  constructor
  · intro h
    have h10 := h (1, 0)
    -- the second coordinate of `P M (1,0)` is `f^2 T`
    have hsecond : (Pquad T N e f (Mquad T N e f (1, 0))).2 = f * f * T := by
      simp [Pquad, Mquad, sigmaZ]
      ring
    have hn : (Pquad T N e f (Mquad T N e f (1, 0))).2 = (0 : ℤ) := by
      rw [h10]
    rw [hsecond] at hn
    have hf2 : f * f ≠ 0 := mul_ne_zero hf hf
    exact (mul_eq_zero.mp hn).resolve_left hf2
  · intro hT
    intro n
    have hdeth : e * e + f * f * N = 1 := by
      rw [hT] at hdet
      simpa using hdet
    ext
    · simp [Pquad, Mquad, sigmaZ, hT]
      -- first coordinate = (e²+f²N)x
      linear_combination (n.1 : ℤ) * hdeth
    · simp [Pquad, Mquad, sigmaZ, hT]
      linear_combination (n.2 : ℤ) * hdeth

/-- At `φ` (`T = 1, N = -1, e = f = 1`) the matrix is `M_φ`, and `P_φ` is not `M_φ^{-1}`. -/
lemma phi_Pquad_ne_inv :
    ¬ (∀ n : Lat, Pquad 1 (-1) 1 1 n = MquadInv 1 (-1) 1 1 n) := by
  rw [Pquad_eq_MquadInv_iff 1 (-1) 1 1 (by norm_num) (by norm_num)]
  norm_num

/-- The `√D` matrix pair `M = [[u,Dv],[v,u]]` and its conjugate. -/
def MsqrtZ (D u v : ℤ) (n : Lat) : Lat :=
  (u * n.1 + D * v * n.2, v * n.1 + u * n.2)

/-- At `r = √D` (so `r + r' = 0`), conjugating by `σ` inverts `M`: `P M = id` when
`u² − Dv² = 1`. -/
lemma Psqrt_comp_Msqrt_id (D u v : ℤ) (hunit : u ^ 2 - D * v ^ 2 = 1) (n : Lat) :
    sigmaZ (MsqrtZ D u v (sigmaZ (MsqrtZ D u v n))) = n := by
  ext
  · simp [MsqrtZ, sigmaZ]
    linear_combination (n.1 : ℤ) * hunit
  · simp [MsqrtZ, sigmaZ]
    linear_combination (n.2 : ℤ) * hunit

lemma Msqrt_comp_Psqrt_id (D u v : ℤ) (hunit : u ^ 2 - D * v ^ 2 = 1) (n : Lat) :
    MsqrtZ D u v (sigmaZ (MsqrtZ D u v (sigmaZ n))) = n := by
  ext
  · simp [MsqrtZ, sigmaZ]
    linear_combination (n.1 : ℤ) * hunit
  · simp [MsqrtZ, sigmaZ]
    linear_combination (n.2 : ℤ) * hunit

/-- **Vanishing at the square-root locus (abstract ladder-mean form).** If `σ` is an involution
and `P = σMσ` is a left inverse of `M`, any weighted family of shift-invariant, linear ladder
means kills the defect twist `f∘Mσ − f∘σ`. -/
theorem weighted_defect_twist_tsum_zero {ι : Type*} (w : ι → ℝ)
    (μ : ι → (Lat → ℝ) → ℝ)
    (M σ : Lat → Lat) (hσ : ∀ n, σ (σ n) = n)
    (hPM : ∀ n, σ (M (σ (M n))) = n)
    (hlin : ∀ d f g, μ d (fun n => f n - g n) = μ d f - μ d g)
    (hshift : ∀ d g, μ d (fun n => g (M n)) = μ d g) (f : Lat → ℝ) :
    (∑' d : ι, w d * μ d (fun n => f (M (σ n)) - f (σ n))) = 0 := by
  have hpt : ∀ d : ι, μ d (fun n => f (M (σ n)) - f (σ n)) = 0 := by
    intro d
    -- `h = f ∘ σ ∘ P`, where `P = σ M σ`
    let P : Lat → Lat := fun n => σ (M (σ n))
    let h : Lat → ℝ := fun n => f (σ (P n))
    have hh_eq : h = fun n => f (M (σ n)) := by
      funext n
      change f (σ (σ (M (σ n)))) = f (M (σ n))
      rw [hσ (M (σ n))]
    have hcomp : (fun n => h (M n)) = fun n => f (σ n) := by
      funext n
      change f (σ (P (M n))) = f (σ n)
      rw [show P (M n) = n from hPM n]
    have hshift_h : μ d (fun n => f (σ n)) = μ d h := by
      rw [← hcomp]
      exact hshift d h
    have hμeq : μ d (fun n => f (M (σ n))) = μ d (fun n => f (σ n)) := by
      rw [← hh_eq]
      exact hshift_h.symm
    rw [hlin d (fun n => f (M (σ n))) (fun n => f (σ n)), hμeq, sub_self]
  rw [tsum_congr (fun d => by rw [hpt d, mul_zero])]
  simp



/-- Combined norm/distance statement from Thm 4.1(ii): `‖D‖ ≤ 1` and every state is at
distance at least `1` from `D`. -/
theorem defect_norm_and_distance_state (Φ : (Lat → ℝ) → ℝ) (hΦ : IsState Φ) :
    opNormDefect ≤ 1 ∧ (1 : ENNReal) ≤ distDefectState Φ := by
  refine ⟨opNormDefect_le_one, ?_⟩
  exact one_le_distDefectState Φ hΦ.2.2.2

/-- **Nonvanishing at `φ`**: the defect is not identically zero (witnessed by
`1_{3∣n₄}`). -/
theorem defect_nonzero_at_phi : ∃ f : Lat → ℝ, defect f ≠ 0 :=
  ⟨Aind, ne_of_gt D_A_pos⟩

/-- At `r = √D` the conjugated map is a left inverse of `M = [[u,Dv],[v,u]]`; consequently
any weighted family of shift-invariant linear ladder means along this `M` and its conjugate
twist has zero total. This is the mechanism behind the vanishing clause of Thm 4.1(iii). -/
theorem weighted_defect_twist_tsum_zero_sqrt {ι : Type*} (w : ι → ℝ)
    (μ : ι → (Lat → ℝ) → ℝ) (D u v : ℤ) (hunit : u ^ 2 - D * v ^ 2 = 1)
    (hlin : ∀ d f g, μ d (fun n => f n - g n) = μ d f - μ d g)
    (hshift : ∀ d g, μ d (fun n => g (MsqrtZ D u v n)) = μ d g)
    (f : Lat → ℝ) :
    (∑' d : ι, w d * μ d (fun n =>
      f (MsqrtZ D u v (sigmaZ n)) - f (sigmaZ n))) = 0 := by
  exact weighted_defect_twist_tsum_zero w μ (MsqrtZ D u v) sigmaZ sigmaZ_sigmaZ
    (Psqrt_comp_Msqrt_id D u v hunit) hlin hshift f


/-! ## General weighted ladder functional, its defect, and vanishing at `√D` -/

/-- Weighted symmetrised ladder functional for an arbitrary index type, weights and family of
means. -/
noncomputable def rhoWeighted {ι : Type*} (w : ι → ℝ) (μ : ι → (Lat → ℝ) → ℝ)
    (σ : Lat → Lat) (f : Lat → ℝ) : ℝ :=
  ((∑' d : ι, w d * μ d f)
    + (∑' d : ι, w d * μ d (fun n => f (σ n)))) / 2

/-- The corresponding defect `D(f) = ρ(f∘M) − ρ(f)`. -/
noncomputable def defectWeighted {ι : Type*} (w : ι → ℝ) (μ : ι → (Lat → ℝ) → ℝ)
    (σ M : Lat → Lat) (f : Lat → ℝ) : ℝ :=
  rhoWeighted w μ σ (fun n => f (M n)) - rhoWeighted w μ σ f

/-- General weighted form of Theorem 4.1(i): the defect is `½` of the weighted mean of
`f∘Mσ − f∘σ`. -/
theorem defectWeighted_eq {ι : Type*} (w : ι → ℝ) (μ : ι → (Lat → ℝ) → ℝ)
    (σ M : Lat → Lat) (f : Lat → ℝ)
    (hlin : ∀ d g h, μ d (fun n => g n - h n) = μ d g - μ d h)
    (hshift : ∀ d g, μ d (fun n => g (M n)) = μ d g)
    (hsum : ∀ g : Lat → ℝ, Summable (fun d : ι => w d * μ d g)) :
    defectWeighted w μ σ M f
      = (1 / 2 : ℝ) * (∑' d : ι,
          w d * μ d (fun n => f (M (σ n)) - f (σ n))) := by
  have hA : (∑' d : ι, w d * μ d (fun n => f (M n)))
      = ∑' d : ι, w d * μ d f := by
    refine tsum_congr (fun d => ?_)
    rw [hshift d f]
  have hMσ_sum : (∑' d : ι, w d * μ d (fun n => f (M (σ n))))
      - (∑' d : ι, w d * μ d (fun n => f (σ n)))
      = ∑' d : ι, w d * μ d (fun n => f (M (σ n)) - f (σ n)) := by
    rw [← Summable.tsum_sub (hsum _) (hsum _)]
    refine tsum_congr (fun d => ?_)
    rw [hlin d (fun n => f (M (σ n))) (fun n => f (σ n))]
    ring
  unfold defectWeighted rhoWeighted
  rw [hA]
  -- expand and use the subtraction identity for the two σ-sums
  have hdiff := congrArg (fun x => (1 / 2 : ℝ) * x) hMσ_sum
  have hsplit : (((∑' d : ι, w d * μ d f)
        + (∑' d : ι, w d * μ d (fun n => f (M (σ n))))) / 2)
      - (((∑' d : ι, w d * μ d f)
        + (∑' d : ι, w d * μ d (fun n => f (σ n)))) / 2)
      = (1 / 2 : ℝ) * ((∑' d : ι, w d * μ d (fun n => f (M (σ n))))
        - (∑' d : ι, w d * μ d (fun n => f (σ n)))) := by ring
  rw [hsplit]
  exact congrArg (fun x => (1 / 2 : ℝ) * x) hMσ_sum

/-- Abstract form of the square-root vanishing: when `P = σMσ` is a left inverse of `M` and
the ladder means are shift-invariant, the defect vanishes identically. -/
theorem defectWeighted_zero_of_PM_id {ι : Type*} (w : ι → ℝ)
    (μ : ι → (Lat → ℝ) → ℝ) (σ M : Lat → Lat)
    (hσ : ∀ n, σ (σ n) = n) (hPM : ∀ n, σ (M (σ (M n))) = n)
    (hlin : ∀ d g h, μ d (fun n => g n - h n) = μ d g - μ d h)
    (hshift : ∀ d g, μ d (fun n => g (M n)) = μ d g)
    (hsum : ∀ g : Lat → ℝ, Summable (fun d : ι => w d * μ d g))
    (f : Lat → ℝ) :
    defectWeighted w μ σ M f = 0 := by
  rw [defectWeighted_eq w μ σ M f hlin hshift hsum]
  rw [weighted_defect_twist_tsum_zero w μ M σ hσ hPM hlin hshift f]
  ring

/-- **Vanishing of the defect at `r = √D`** in the general weighted ladder formulation. -/
theorem defectWeighted_zero_sqrt {ι : Type*} (w : ι → ℝ)
    (μ : ι → (Lat → ℝ) → ℝ) (D u v : ℤ) (hunit : u ^ 2 - D * v ^ 2 = 1)
    (hlin : ∀ d g h, μ d (fun n => g n - h n) = μ d g - μ d h)
    (hshift : ∀ d g, μ d (fun n => g (MsqrtZ D u v n)) = μ d g)
    (hsum : ∀ g : Lat → ℝ, Summable (fun d : ι => w d * μ d g))
    (f : Lat → ℝ) :
    defectWeighted w μ sigmaZ (MsqrtZ D u v) f = 0 :=
  defectWeighted_zero_of_PM_id w μ sigmaZ (MsqrtZ D u v) sigmaZ_sigmaZ
    (Psqrt_comp_Msqrt_id D u v hunit) hlin hshift hsum f


lemma WPhi0_pos : 0 < WPhi0 := by
  let d1 : RedPhi := ⟨(2, 1), by decide⟩
  have hb : inOrbit0B (mod3Lat (redLat d1)) = true := by decide
  refine summable_orbit0_weight.tsum_pos (fun d => ?_) d1 ?_
  · by_cases h : inOrbit0B (mod3Lat (redLat d)) = true
    · simp [h, wPhi_nonneg d]
    · simp [h]
  · simp only [hb, if_true]
    exact wPhi_pos d1

lemma D_A_lt_quarter : defect Aind < 1 / 4 := by
  rw [defect_A_formula]
  have hq_lt : q3 < 1 := q3_lt_one
  have hq_nonneg : 0 ≤ q3 := by unfold q3; positivity
  have hq_pos : 0 < q3 := by unfold q3; positivity
  have hpos_num : 0 < 1 - q3 := by linarith
  have hWpos := WPhi_pos
  have hW0pos := WPhi0_pos
  have hdiff_pos : 0 < WPhi - 2 * WPhi0 := WPhi_sub_two_WPhi0_pos
  have hdiff_lt : WPhi - 2 * WPhi0 < WPhi := by linarith
  have hfrac_pos : 0 < (1 - q3) / (4 * WPhi) := by
    have : (0 : ℝ) < 4 * WPhi := by positivity
    positivity
  calc (1 - q3) / (4 * WPhi) * (WPhi - 2 * WPhi0)
      < (1 - q3) / (4 * WPhi) * WPhi :=
        mul_lt_mul_of_pos_left hdiff_lt hfrac_pos
    _ = (1 - q3) / 4 := by
        have hWne : WPhi ≠ 0 := WPhi_ne_zero
        field_simp [hWne]
    _ < 1 / 4 := by
        have h : (1 - q3) / 4 < 1 / 4 := by
          rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)]
          linarith
        exact h

end TwistedDefect

/-! ## Axiom audit -/

#print axioms TwistedDefect.thm_defect_i
#print axioms TwistedDefect.abs_defect_twist_le
#print axioms TwistedDefect.abs_defect_le_of_means
#print axioms TwistedDefect.defect_A_formula
#print axioms TwistedDefect.defect_B_formula
#print axioms TwistedDefect.D_A_pos
#print axioms TwistedDefect.D_B_neg
#print axioms TwistedDefect.D_A_eq_neg_D_B
#print axioms TwistedDefect.D_A_lt_quarter
#print axioms TwistedDefect.no_nonnegative_functional_eq_defect
#print axioms TwistedDefect.opNormDefect_le_one
#print axioms TwistedDefect.one_le_distDefectState
#print axioms TwistedDefect.defect_norm_and_distance_state
#print axioms TwistedDefect.sigma_comp_iter_conj
#print axioms TwistedDefect.Pquad_eq_MquadInv_iff
#print axioms TwistedDefect.phi_Pquad_ne_inv
#print axioms TwistedDefect.defectWeighted_zero_sqrt
#print axioms TwistedDefect.weighted_defect_twist_tsum_zero_sqrt
#print axioms TwistedDefect.defect_nonzero_at_phi


/-! ## Numerical bounds and assembled Theorem 4.1 statements (target T3) -/


open Filter Finset MeasureTheory
open scoped Topology BigOperators

namespace TwistedDefect

/-! ## Numerical bounds for `WPhi` and `WPhi0` -/

/-- The pair-level norm form, for numerical summation over `ℕ × ℕ`. -/
def Nnat (p : ℕ × ℕ) : ℤ :=
  (p.1 : ℤ) ^ 2 + (p.1 : ℤ) * (p.2 : ℤ) - (p.2 : ℤ) ^ 2

lemma wPhi_le_x_zpow (d : RedPhi) :
    wPhi d ≤ ((d.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) := by
  have hxpos_nat : 0 < d.1.1 := lt_of_lt_of_le (by omega) d.2.2.1
  have hxpos : (0 : ℝ) < (d.1.1 : ℝ) := by exact_mod_cast hxpos_nat
  have hy_le : (d.1.2 : ℤ) ≤ (d.1.1 : ℤ) := by exact_mod_cast d.2.2.1
  have hx0 : (0 : ℤ) ≤ (d.1.1 : ℤ) := by positivity
  have hy0 : (0 : ℤ) ≤ (d.1.2 : ℤ) := by positivity
  have hNge : (d.1.1 : ℤ) ^ 2 ≤ NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) := by
    unfold NphiZ
    nlinarith [mul_nonneg hy0 (show (0 : ℤ) ≤ (d.1.1 : ℤ) - (d.1.2 : ℤ) by linarith)]
  have hNpos : (0 : ℝ) < (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) := by
    exact_mod_cast NphiZ_pos_of_red d
  have hNgeR : ((d.1.1 : ℤ) : ℝ) ^ 2 ≤ (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) := by
    exact_mod_cast hNge
  have hcube : (((d.1.1 : ℤ) : ℝ) ^ 2) ^ 3
      ≤ (NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) hNgeR 3
  have hinv : ((NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) ^ 3)⁻¹
      ≤ ((((d.1.1 : ℤ) : ℝ) ^ 2) ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos (by positivity) 3) hcube
  calc wPhi d = ((NphiZ (d.1.1 : ℤ) (d.1.2 : ℤ) : ℝ) ^ 3)⁻¹ := rfl
    _ ≤ ((((d.1.1 : ℤ) : ℝ) ^ 2) ^ 3)⁻¹ := hinv
    _ = ((d.1.1 : ℕ) : ℝ) ^ (-6 : ℤ) := by
        push_cast
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        rw [show ((d.1.1 : ℝ) ^ 2) ^ 3 = (d.1.1 : ℝ) ^ 6 by ring]

/-- The ambient majorant on pairs `(x,y)` with `1 ≤ y ≤ x` and `x > N`. -/
noncomputable def tailMajor (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ N < p.1 then ((p.1 : ℝ) ^ (-6 : ℤ)) else 0

lemma tailMajor_nonneg (N : ℕ) (p : ℕ × ℕ) : 0 ≤ tailMajor N p := by
  unfold tailMajor
  split_ifs with h
  · positivity
  · exact le_rfl

lemma summable_tailMajor (N : ℕ) : Summable (tailMajor N) := by
  rw [summable_prod_of_nonneg (fun p => tailMajor_nonneg N p)]
  constructor
  · intro x
    have hfin : Summable (fun y : ℕ => tailMajor N (x, y)) := by
      refine summable_of_ne_finset_zero (s := Finset.range (x + 1)) ?_
      intro y hy
      simp only [Finset.mem_range] at hy
      unfold tailMajor
      have hnot : ¬ y ≤ x := by omega
      simp [hnot]
    exact hfin
  · -- the inner sum is x * x⁻⁶ when x > N, and 0 otherwise
    have hinner : ∀ x : ℕ,
        (∑' y : ℕ, tailMajor N (x, y))
          = if N < x ∧ 1 ≤ x then ((x : ℝ) ^ (-6 : ℤ)) * (x : ℝ) else 0 := by
      intro x
      by_cases hx : N < x ∧ 1 ≤ x
      · rw [if_pos hx]
        have hx1 : 1 ≤ x := hx.2
        let c : ℝ := (x : ℝ) ^ (-6 : ℤ)
        have hzero : ∀ y : ℕ, y ∉ Finset.range (x + 1) → tailMajor N (x, y) = 0 := by
          intro y hy
          simp only [Finset.mem_range] at hy
          unfold tailMajor
          have hnot : ¬ y ≤ x := by omega
          simp [hnot]
        rw [tsum_eq_sum hzero]
        have hsum : ∑ y ∈ Finset.range (x + 1), tailMajor N (x, y) = c * x := by
          have hfilter : ∑ y ∈ Finset.range (x + 1), tailMajor N (x, y)
              = ∑ y ∈ (Finset.range (x + 1)).filter (fun y => 1 ≤ y), c := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun y hy => ?_)
            have hyx : y ≤ x := by
              simp only [Finset.mem_range] at hy; omega
            unfold tailMajor
            simp [hx, c, hyx]
          have hcard : ((Finset.range (x + 1)).filter (fun y => 1 ≤ y)).card = x := by
            have hset : (Finset.range (x + 1)).filter (fun y => 1 ≤ y)
                = Finset.Ico 1 (x + 1) := by
              ext y; simp; omega
            rw [hset, Nat.card_Ico]
            omega
          rw [hfilter, Finset.sum_const, hcard, nsmul_eq_mul]
          ring
        simpa [c] using hsum
      · rw [if_neg hx]
        -- all terms vanish
        have hzero : ∀ y : ℕ, tailMajor N (x, y) = 0 := by
          intro y
          unfold tailMajor
          by_cases h1 : N < x
          · have hx0 : ¬ 1 ≤ x := by
              intro hge
              exact hx ⟨h1, hge⟩
            have hnot : ¬ (1 ≤ y ∧ y ≤ x ∧ N < x) := by
              intro hcon
              exact hx0 (le_trans hcon.1 hcon.2.1)
            simp [hnot]
          · have hnot : ¬ (1 ≤ y ∧ y ≤ x ∧ N < x) := by
              intro hcon
              exact h1 hcon.2.2
            simp [hnot]
        simp [hzero]
    simp_rw [hinner]
    -- show the remaining x-sum is summable
    have hsummable_x : Summable (fun x : ℕ =>
        if N < x ∧ 1 ≤ x then ((x : ℝ) ^ (-6 : ℤ)) * (x : ℝ) else 0) := by
      have hg : Summable (fun x : ℕ => (x : ℝ) ^ (-5 : ℤ)) := by
        have h : Summable (fun x : ℕ => ((x : ℝ) ^ 5)⁻¹) :=
          (Real.summable_nat_pow_inv (p := 5)).mpr (by norm_num)
        refine h.congr (fun x => ?_)
        rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      refine Summable.of_nonneg_of_le (f := fun x : ℕ => (x : ℝ) ^ (-5 : ℤ))
        (g := fun x : ℕ => if N < x ∧ 1 ≤ x then ((x : ℝ) ^ (-6 : ℤ)) * (x : ℝ) else 0)
        (fun x => ?_) (fun x => ?_) hg
      · split_ifs <;> positivity
      · split_ifs with h
        · have hx1 : 1 ≤ x := h.2
          have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
          have : ((x : ℝ) ^ (-6 : ℤ)) * (x : ℝ) = (x : ℝ) ^ (-5 : ℤ) := by
            rw [show (-5 : ℤ) = -6 + 1 by norm_num, zpow_add_one₀ (ne_of_gt hxpos)]
          rw [this]
        · positivity
    exact hsummable_x

end TwistedDefect

namespace TwistedDefect

lemma tsum_tailMajor_inner (N x : ℕ) :
    (∑' y : ℕ, tailMajor N (x, y))
      = if N < x ∧ 1 ≤ x then ((x : ℝ) ^ (-6 : ℤ)) * (x : ℝ) else 0 := by
  by_cases hx : N < x ∧ 1 ≤ x
  · rw [if_pos hx]
    have hx1 : 1 ≤ x := hx.2
    let c : ℝ := (x : ℝ) ^ (-6 : ℤ)
    have hzero : ∀ y : ℕ, y ∉ Finset.range (x + 1) → tailMajor N (x, y) = 0 := by
      intro y hy
      simp only [Finset.mem_range] at hy
      unfold tailMajor
      have hnot : ¬ y ≤ x := by omega
      simp [hnot]
    rw [tsum_eq_sum hzero]
    have hsum : ∑ y ∈ Finset.range (x + 1), tailMajor N (x, y) = c * x := by
      have hfilter : ∑ y ∈ Finset.range (x + 1), tailMajor N (x, y)
          = ∑ y ∈ (Finset.range (x + 1)).filter (fun y => 1 ≤ y), c := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        have hyx : y ≤ x := by
          simp only [Finset.mem_range] at hy; omega
        unfold tailMajor
        simp [hx, c, hyx]
      have hcard : ((Finset.range (x + 1)).filter (fun y => 1 ≤ y)).card = x := by
        have hset : (Finset.range (x + 1)).filter (fun y => 1 ≤ y)
            = Finset.Ico 1 (x + 1) := by
          ext y; simp; omega
        rw [hset, Nat.card_Ico]
        omega
      rw [hfilter, Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    simpa [c] using hsum
  · rw [if_neg hx]
    have hzero : ∀ y : ℕ, tailMajor N (x, y) = 0 := by
      intro y
      unfold tailMajor
      by_cases h1 : N < x
      · have hx0 : ¬ 1 ≤ x := by
          intro hge
          exact hx ⟨h1, hge⟩
        have hnot : ¬ (1 ≤ y ∧ y ≤ x ∧ N < x) := by
          intro hcon
          exact hx0 (le_trans hcon.1 hcon.2.1)
        simp [hnot]
      · have hnot : ¬ (1 ≤ y ∧ y ≤ x ∧ N < x) := by
          intro hcon
          exact h1 hcon.2.2
        simp [hnot]
    simp [hzero]

lemma tsum_tailMajor_eq (N : ℕ) :
    (∑' p : ℕ × ℕ, tailMajor N p)
      = ∑' x : ℕ, if N < x then (x : ℝ) ^ (-5 : ℤ) else 0 := by
  rw [(summable_tailMajor N).tsum_prod]
  refine tsum_congr (fun x => ?_)
  rw [tsum_tailMajor_inner N x]
  by_cases hx : N < x
  · have hx1 : 1 ≤ x := by omega
    rw [if_pos ⟨hx, hx1⟩, if_pos hx]
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    rw [show (-5 : ℤ) = -6 + 1 by norm_num, zpow_add_one₀ (ne_of_gt hxpos)]
  · rw [if_neg hx, if_neg (by tauto)]

lemma tsum_shift_zpow_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' j : ℕ, (((j + N + 1 : ℕ) : ℝ) ^ (-5 : ℤ)))
      ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (-4 : ℤ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-5 : ℝ)) (Set.Ici (N : ℝ)) := by
    refine (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-5 : ℝ) ≤ 0)).mono ?_
    intro t ht
    exact lt_of_lt_of_le hNpos ht
  have hint : IntegrableOn (fun t : ℝ => t ^ (-5 : ℝ)) (Set.Ioi (N : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hNpos
  have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ t ^ (-5 : ℝ) := by
    intro t ht
    exact Real.rpow_nonneg (le_of_lt (hNpos.trans ht)) _
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ => t ^ (-5 : ℝ))
    N hanti hint hnonneg
  have hL : (∑' n : ℕ, (((n + N + 1 : ℕ) : ℝ) ^ (-5 : ℝ)))
      = ∑' n : ℕ, (((n + N + 1 : ℕ) : ℝ) ^ (-5 : ℤ)) := by
    refine tsum_congr (fun n => ?_)
    rw [← Real.rpow_intCast]
    norm_num
  rw [hL] at h
  refine le_trans h ?_
  have hpow : (N : ℝ) ^ ((-5 : ℝ) + 1) = (N : ℝ) ^ (-4 : ℤ) := by
    rw [show (-5 : ℝ) + 1 = (-4 : ℤ) by norm_num, Real.rpow_intCast]
  rw [integral_Ioi_rpow_of_lt (a := (-5 : ℝ)) (by norm_num) hNpos, hpow]
  apply le_of_eq
  ring

lemma tsum_indicator_tail_zpow_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' x : ℕ, if N < x then (x : ℝ) ^ (-5 : ℤ) else 0)
      ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (-4 : ℤ)) := by
  let s : Set ℕ := {x | N < x}
  have h1 : (∑' x : ℕ, if N < x then (x : ℝ) ^ (-5 : ℤ) else 0)
      = ∑' x : ↑s, ((x.1 : ℕ) : ℝ) ^ (-5 : ℤ) := by
    have h := (_root_.tsum_subtype s (fun x : ℕ => (x : ℝ) ^ (-5 : ℤ))).symm
    simpa [s, Set.indicator] using h
  rw [h1]
  let e : ℕ ≃ ↑s :=
  { toFun := fun j => ⟨j + N + 1, by show N < j + N + 1; omega⟩
    invFun := fun x => x.1 - (N + 1)
    left_inv := fun j => by simp
    right_inv := fun x => by
      apply Subtype.ext
      have hx : N < x.1 := x.2
      show x.1 - (N + 1) + N + 1 = x.1
      omega }
  rw [← Equiv.tsum_eq e (fun x : ↑s => ((x.1 : ℕ) : ℝ) ^ (-5 : ℤ))]
  exact tsum_shift_zpow_le N hN

lemma tsum_tailMajor_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' p : ℕ × ℕ, tailMajor N p) ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (-4 : ℤ)) := by
  rw [tsum_tailMajor_eq]
  exact tsum_indicator_tail_zpow_le N hN

end TwistedDefect

namespace TwistedDefect

/-- The finite set of reduced directions with `d₄ ≤ N`. -/
noncomputable def boxRed (N : ℕ) : Finset RedPhi :=
  (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun p : ℕ × ℕ => p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1)).attach.image (fun pp =>
      ⟨pp.1, by
        have hmem := Finset.mem_filter.mp pp.2
        have hp2 := (Finset.mem_product.mp hmem.1).2
        have h1 := (Finset.mem_Icc.mp hp2).1
        exact ⟨h1, hmem.2.1, hmem.2.2⟩⟩)

lemma mem_boxRed_iff (N : ℕ) (d : RedPhi) :
    d ∈ boxRed N ↔ d.1.1 ≤ N := by
  constructor
  · intro hd
    simp only [boxRed, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      exists_prop] at hd
    rcases hd with ⟨p, hp, hpeq⟩
    have hmem := Finset.mem_filter.mp hp
    have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1).2
    have hval : p.1 = d.1.1 := by
      have := congrArg (fun d : RedPhi => d.1.1) hpeq
      simpa using this
    omega
  · intro hle
    simp only [boxRed, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      exists_prop]
    refine ⟨(d.1.1, d.1.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨le_trans d.2.1 d.2.2.1, hle⟩
      · exact Finset.mem_Icc.mpr ⟨d.2.1, le_trans d.2.2.1 hle⟩
      · exact ⟨d.2.2.1, d.2.2.2⟩
    · apply Subtype.ext
      simp

lemma summable_wPhi_tail_indicator (N : ℕ) :
    Summable (fun d : RedPhi => if N < d.1.1 then wPhi d else 0) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) summable_wPhi
  · split_ifs <;> [exact wPhi_nonneg d; exact le_rfl]
  · split_ifs <;> [exact le_rfl; exact wPhi_nonneg d]

end TwistedDefect

namespace TwistedDefect

/-- The weight extended to all pairs by `0` off the reduced cone. -/
noncomputable def wPair (p : ℕ × ℕ) : ℝ :=
  if h : 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1 then wPhi ⟨p, h⟩ else 0

lemma wPair_redPhi (d : RedPhi) : wPair d.1 = wPhi d := by
  simp [wPair, d.2]

lemma wPair_le_x_zpow {p : ℕ × ℕ}
    (hp : 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1) :
    wPair p ≤ (p.1 : ℝ) ^ (-6 : ℤ) := by
  have : wPair p = wPhi ⟨p, hp⟩ := by simp [wPair, hp]
  rw [this]
  simpa using wPhi_le_x_zpow ⟨p, hp⟩

lemma tailMajor_nonneg' (N : ℕ) (p : ℕ × ℕ) : 0 ≤ tailMajor N p := tailMajor_nonneg N p

lemma tsum_wPhi_tail_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' d : RedPhi, if N < d.1.1 then wPhi d else 0)
      ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (-4 : ℤ)) := by
  let F : ℕ × ℕ → ℝ := fun p => if N < p.1 then wPair p else 0
  have hRed : (∑' d : RedPhi, if N < d.1.1 then wPhi d else 0)
      = ∑' d : RedPhi, F d.1 := by
    refine tsum_congr (fun d => ?_)
    simp [F, wPair_redPhi d]
  rw [hRed]
  have hF_nonneg : ∀ p, 0 ≤ F p := by
    intro p
    unfold F
    split_ifs
    · unfold wPair
      split_ifs <;> [exact wPhi_nonneg _; exact le_rfl]
    · exact le_rfl
  have hF_le_tail : ∀ p, F p ≤ tailMajor N p := by
    intro p
    unfold F tailMajor
    by_cases hNp : N < p.1
    · rw [if_pos hNp]
      by_cases hp : 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1
      · rw [if_pos ⟨hp.1, hp.2.1, hNp⟩]
        exact wPair_le_x_zpow hp
      · have hzero : wPair p = 0 := by simp [wPair, hp]
        rw [hzero]
        split_ifs <;> positivity
    · rw [if_neg hNp]
      split_ifs <;> positivity
  have hF_summable : Summable F :=
    Summable.of_nonneg_of_le (f := tailMajor N) (g := F) hF_nonneg hF_le_tail
      (summable_tailMajor N)
  have hle_ambient : (∑' d : RedPhi, F d.1) ≤ ∑' p : ℕ × ℕ, F p := by
    have h := Summable.tsum_subtype_le (f := F)
      (β := {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1})
      (fun p => hF_nonneg p) hF_summable
    exact h
  have hle_tail : (∑' p : ℕ × ℕ, F p) ≤ ∑' p : ℕ × ℕ, tailMajor N p :=
    Summable.tsum_le_tsum (fun p => hF_le_tail p) hF_summable (summable_tailMajor N)
  exact le_trans (le_trans hle_ambient hle_tail) (tsum_tailMajor_le N hN)

end TwistedDefect

namespace TwistedDefect

lemma tsum_compl_boxRed_eq (N : ℕ) (f : RedPhi → ℝ) :
    (∑' d : {d : RedPhi // d ∉ boxRed N}, f d)
      = ∑' d : RedPhi, if N < d.1.1 then f d else 0 := by
  let s : Set RedPhi := {d | d ∉ boxRed N}
  change (∑' d : ↑s, f d) = ∑' d : RedPhi, if N < d.1.1 then f d else 0
  rw [_root_.tsum_subtype]
  refine tsum_congr (fun d => ?_)
  by_cases h : d ∈ boxRed N
  · have hle : ¬ N < d.1.1 := by
      have := (mem_boxRed_iff N d).mp h
      omega
    simp [s, Set.indicator, h, hle]
  · have hgt : N < d.1.1 := by
      have := (mem_boxRed_iff N d).not.mp h
      omega
    simp [s, Set.indicator, h, hgt]

lemma WPhi_eq_box_add_tail (N : ℕ) :
    WPhi = (∑ d ∈ boxRed N, wPhi d)
      + ∑' d : RedPhi, if N < d.1.1 then wPhi d else 0 := by
  unfold WPhi
  rw [← summable_wPhi.sum_add_tsum_subtype_compl (boxRed N)]
  congr 1
  exact tsum_compl_boxRed_eq N wPhi

lemma summable_wPhi0_indicator :
    Summable (fun d : RedPhi =>
      if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) :=
  summable_orbit0_weight

lemma WPhi0_eq_box_add_tail (N : ℕ) :
    WPhi0 = (∑ d ∈ boxRed N,
        if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0)
      + ∑' d : RedPhi, if N < d.1.1 then
          (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) else 0 := by
  unfold WPhi0
  rw [← summable_wPhi0_indicator.sum_add_tsum_subtype_compl (boxRed N)]
  congr 1
  let s : Set RedPhi := {d | d ∉ boxRed N}
  let g : RedPhi → ℝ := fun d =>
    if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0
  change (∑' d : ↑s, g d) = ∑' d : RedPhi, if N < d.1.1 then g d else 0
  rw [_root_.tsum_subtype]
  refine tsum_congr (fun d => ?_)
  by_cases h : d ∈ boxRed N
  · have hle : ¬ N < d.1.1 := by
      have := (mem_boxRed_iff N d).mp h
      omega
    simp [s, g, Set.indicator, h, hle]
  · have hgt : N < d.1.1 := by
      have := (mem_boxRed_iff N d).not.mp h
      omega
    simp [s, g, Set.indicator, h, hgt]

lemma WPhi0_tail_le_wPhi_tail (N : ℕ) :
    (∑' d : RedPhi, if N < d.1.1 then
        (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) else 0)
      ≤ ∑' d : RedPhi, if N < d.1.1 then wPhi d else 0 := by
  have hleft : Summable (fun d : RedPhi => if N < d.1.1 then
      (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) else 0) := by
    refine Summable.of_nonneg_of_le
      (f := fun d : RedPhi => if N < d.1.1 then wPhi d else 0)
      (fun d => ?_) (fun d => ?_) (summable_wPhi_tail_indicator N)
    · by_cases hN : N < d.1.1
      · rw [if_pos hN]
        by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
        · rw [if_pos hb]; exact wPhi_nonneg d
        · rw [if_neg hb]
      · rw [if_neg hN]
    · by_cases hN : N < d.1.1
      · rw [if_pos hN, if_pos hN]
        by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
        · rw [if_pos hb]
        · rw [if_neg hb]; exact wPhi_nonneg d
      · rw [if_neg hN, if_neg hN]
  refine Summable.tsum_le_tsum (fun d => ?_) hleft (summable_wPhi_tail_indicator N)
  by_cases hN : N < d.1.1
  · rw [if_pos hN, if_pos hN]
    by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
    · rw [if_pos hb]
    · rw [if_neg hb]; exact wPhi_nonneg d
  · rw [if_neg hN, if_neg hN]

end TwistedDefect

namespace TwistedDefect

lemma sum_boxRed_eq (N : ℕ) (g : RedPhi → ℝ) :
    (∑ d ∈ boxRed N, g d)
      = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
          if h : 1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1 then
            g ⟨(x, y), ⟨h.1, h.2.1, h.2.2⟩⟩ else 0 := by
  let isRed : ℕ × ℕ → Prop := fun p => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.gcd p.1 p.2 = 1
  let pairSet : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter isRed
  let G : ℕ × ℕ → ℝ := fun p => if h : isRed p then g ⟨p, h⟩ else 0
  -- Step 1: identify the box sum with a sum over `pairSet`.
  have hbox : (∑ d ∈ boxRed N, g d) = ∑ p ∈ pairSet, G p := by
    refine Finset.sum_bij (fun d _ => d.1) ?_ ?_ ?_ ?_
    · intro d hd
      have hd4 := (mem_boxRed_iff N d).mp hd
      have h1 : 1 ≤ d.1.1 := le_trans d.2.1 d.2.2.1
      have hp : isRed d.1 := d.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp⟩
      · exact Finset.mem_Icc.mpr ⟨h1, hd4⟩
      · exact Finset.mem_Icc.mpr ⟨d.2.1, le_trans d.2.2.1 hd4⟩
    · intro a _ b _ hab
      apply Subtype.ext
      simpa using hab
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hp1 : p.1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1).2
      refine ⟨⟨p, hmem.2⟩, ?_, rfl⟩
      exact (mem_boxRed_iff N ⟨p, hmem.2⟩).mpr hp1
    · intro d _
      simp [G, isRed, d.2]
  rw [hbox]
  -- Step 2: expand the sum over `pairSet` into an iterated sum.
  have hpairs : ∑ p ∈ pairSet, G p
      = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 N,
          if isRed (x, y) then G (x, y) else 0 := by
    unfold pairSet
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hpairs]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hxmem := Finset.mem_Icc.mp hx
  have hsub : Finset.Icc 1 x ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc le_rfl hxmem.2
  -- sum over Icc 1 N equals sum over Icc 1 x by vanishing outside
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun y hy => ?_)
    have hymem := Finset.mem_Icc.mp hy
    have hred : isRed (x, y) ↔ 1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1 := by
      simp [isRed, hymem.1, hymem.2]
    by_cases hcond : 1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1
    · have hred' : isRed (x, y) := hred.mpr hcond
      simp [G, hred', hcond]
    · have hred' : ¬ isRed (x, y) := fun h => hcond (hred.mp h)
      simp [G, hred', hcond]
  · intro y hy hynot
    have hymem := Finset.mem_Icc.mp hy
    have hyx : ¬ y ≤ x := by
      intro hle
      exact hynot (Finset.mem_Icc.mpr ⟨hymem.1, hle⟩)
    have hred : ¬ isRed (x, y) := by
      simp [isRed, hyx]
    simp [hred]

end TwistedDefect

namespace TwistedDefect

/-- The positive integer norm form on pairs with `y ≤ x`. -/
def nForm (x y : ℕ) : ℕ := x * x + x * y - y * y

lemma NphiZ_eq_nForm {x y : ℕ} (hy : y ≤ x) :
    NphiZ (x : ℤ) (y : ℤ) = (nForm x y : ℤ) := by
  have hx0 : (0 : ℤ) ≤ x := by positivity
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hleZ : (y : ℤ) * (y : ℤ) ≤ (x : ℤ) * (x : ℤ) + (x : ℤ) * (y : ℤ) := by
    have h1 : (0 : ℤ) ≤ (y : ℤ) * ((x : ℤ) - (y : ℤ)) :=
      mul_nonneg hy0 (by linarith [show (y : ℤ) ≤ x by exact_mod_cast hy])
    have h2 : (0 : ℤ) ≤ (x : ℤ) * (x : ℤ) := mul_nonneg hx0 hx0
    nlinarith
  have hleNat : y * y ≤ x * x + x * y := by exact_mod_cast hleZ
  unfold NphiZ nForm
  rw [Nat.cast_sub hleNat]
  push_cast
  ring

lemma inOrbit0B_iff_mod3 (d : RedPhi) :
    inOrbit0B (mod3Lat (redLat d)) = true
      ↔ d.1.1 % 3 = 0 ∨ (d.1.1 + d.1.2) % 3 = 0 := by
  unfold inOrbit0B isZeroZ3 mod3Lat redLat
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hx : (((d.1.1 : ℤ) : ZMod 3) = 0) ↔ d.1.1 % 3 = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d.1.1 : ℤ) 3).trans
      (by rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero])
  have hs : ((((d.1.1 + d.1.2 : ℕ) : ℤ) : ZMod 3) = 0)
      ↔ (d.1.1 + d.1.2) % 3 = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((d.1.1 + d.1.2 : ℕ) : ℤ) 3).trans
      (by rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero])
  have hcast : ((d.1.1 : ℤ) : ZMod 3) + ((d.1.2 : ℤ) : ZMod 3)
      = (((d.1.1 + d.1.2 : ℕ) : ℤ) : ZMod 3) := by
    push_cast; ring
  simp only [hcast, hx, hs]

/-- The finite double sum for `WPhi`. -/
noncomputable def Wbox (N : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
    if Nat.gcd x y = 1 then (((nForm x y : ℕ) : ℝ) ^ 3)⁻¹ else 0

/-- The finite double sum for `WPhi0`. -/
noncomputable def W0box (N : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
    if Nat.gcd x y = 1 then
      (if x % 3 = 0 ∨ (x + y) % 3 = 0 then
        (((nForm x y : ℕ) : ℝ) ^ 3)⁻¹ else 0)
    else 0

lemma sum_boxRed_wPhi_eq (N : ℕ) :
    (∑ d ∈ boxRed N, wPhi d) = Wbox N := by
  rw [sum_boxRed_eq]
  unfold Wbox
  refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
  have hymem := Finset.mem_Icc.mp hy
  by_cases hg : Nat.gcd x y = 1
  · have hv : 1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1 := ⟨hymem.1, hymem.2, hg⟩
    rw [dif_pos hv]
    simp only [if_pos hg]
    unfold wPhi
    rw [NphiZ_eq_nForm hymem.2]
    push_cast
    norm_num
  · have hv : ¬ (1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1) := by
      intro hcontra; exact hg hcontra.2.2
    rw [dif_neg hv]
    simp [hg]

lemma sum_boxRed_WPhi0_eq (N : ℕ) :
    (∑ d ∈ boxRed N,
        if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) = W0box N := by
  rw [sum_boxRed_eq]
  unfold W0box
  refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
  have hymem := Finset.mem_Icc.mp hy
  by_cases hg : Nat.gcd x y = 1
  · have hv : 1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1 := ⟨hymem.1, hymem.2, hg⟩
    have horb : inOrbit0B (mod3Lat (redLat ⟨(x, y), ⟨hv.1, hv.2.1, hv.2.2⟩⟩)) = true
        ↔ x % 3 = 0 ∨ (x + y) % 3 = 0 := inOrbit0B_iff_mod3 _
    rw [dif_pos hv]
    by_cases h3 : x % 3 = 0 ∨ (x + y) % 3 = 0
    · have hborb : inOrbit0B (mod3Lat (redLat ⟨(x, y), ⟨hv.1, hv.2.1, hv.2.2⟩⟩)) = true :=
        horb.mpr h3
      rw [if_pos hborb]
      simp only [if_pos hg, if_pos h3]
      unfold wPhi
      rw [NphiZ_eq_nForm hymem.2]
      push_cast
      norm_num
    · have hborb : ¬ inOrbit0B (mod3Lat (redLat ⟨(x, y), ⟨hv.1, hv.2.1, hv.2.2⟩⟩)) = true := by
        exact fun h => h3 (horb.mp h)
      rw [if_neg hborb]
      simp [hg, h3]
  · have hv : ¬ (1 ≤ y ∧ y ≤ x ∧ Nat.gcd x y = 1) := by
      intro hcontra; exact hg hcontra.2.2
    rw [dif_neg hv]
    simp [hg]

end TwistedDefect

namespace TwistedDefect

/-- Fixed-point scale for rigorous numerical summation. -/
def scaleD : ℕ := 10 ^ 10

/-- Floor of `scaleD / (x² + xy − y²)³`. -/
def qTerm (x y : ℕ) : ℕ := scaleD / (nForm x y) ^ 3

/-- Lower and upper fixed-point sums for `WPhi`. -/
def QloNat (N : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
    if Nat.gcd x y = 1 then qTerm x y else 0

def QhiNat (N : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
    if Nat.gcd x y = 1 then qTerm x y + 1 else 0

/-- Lower and upper fixed-point sums for `WPhi0`. -/
def Q0loNat (N : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
    if Nat.gcd x y = 1 then
      (if x % 3 = 0 ∨ (x + y) % 3 = 0 then qTerm x y else 0)
    else 0

def Q0hiNat (N : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
    if Nat.gcd x y = 1 then
      (if x % 3 = 0 ∨ (x + y) % 3 = 0 then qTerm x y + 1 else 0)
    else 0

lemma nForm_pos {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x) : 0 < nForm x y := by
  unfold nForm
  have hy2 : y * y ≤ x * x := Nat.mul_self_le_mul_self hyx
  have hx2 : 0 < x * x := Nat.mul_pos (by omega) (by omega)
  have hxy : 0 < x * y := Nat.mul_pos (by omega) (by omega)
  have hlt : y * y < x * x + x * y := by omega
  exact Nat.sub_pos_of_lt hlt

lemma nat_div_scale_bounds {m : ℕ} (hm : 0 < m) :
    ((scaleD / m : ℕ) : ℝ) / (scaleD : ℝ) ≤ 1 / (m : ℝ) ∧
    1 / (m : ℝ) ≤ (((scaleD / m + 1 : ℕ)) : ℝ) / (scaleD : ℝ) := by
  have hD : (0 : ℝ) < (scaleD : ℝ) := by unfold scaleD; norm_num
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdecomp : m * (scaleD / m) + scaleD % m = scaleD := Nat.div_add_mod scaleD m
  have hmod : scaleD % m < m := Nat.mod_lt scaleD hm
  have h1N : (scaleD / m) * m ≤ scaleD := by
    have := Nat.div_mul_le_self scaleD m
    simpa [Nat.mul_comm] using this
  have h2N : scaleD < (scaleD / m + 1) * m := by
    calc scaleD = m * (scaleD / m) + scaleD % m := hdecomp.symm
      _ < m * (scaleD / m) + m := by omega
      _ = (scaleD / m + 1) * m := by ring
  constructor
  · rw [div_le_iff₀ hD]
    rw [show (1 / (m : ℝ)) * (scaleD : ℝ) = (scaleD : ℝ) / (m : ℝ) by ring]
    rw [le_div_iff₀ hmR]
    have h1 : ((scaleD / m : ℕ) : ℝ) * (m : ℝ) ≤ (scaleD : ℝ) := by
      exact_mod_cast h1N
    simpa [mul_comm] using h1
  · rw [le_div_iff₀ hD]
    rw [show (1 / (m : ℝ)) * (scaleD : ℝ) = (scaleD : ℝ) / (m : ℝ) by ring]
    rw [div_le_iff₀ hmR]
    exact_mod_cast (le_of_lt h2N)

end TwistedDefect

namespace TwistedDefect

lemma Wbox_bounds (N : ℕ) :
    ((QloNat N : ℕ) : ℝ) / (scaleD : ℝ) ≤ Wbox N ∧
      Wbox N ≤ ((QhiNat N : ℕ) : ℝ) / (scaleD : ℝ) := by
  have hQlo : ((QloNat N : ℕ) : ℝ)
      = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
          if Nat.gcd x y = 1 then (qTerm x y : ℝ) else 0 := by
    unfold QloNat
    push_cast
    rfl
  have hQhi : ((QhiNat N : ℕ) : ℝ)
      = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
          if Nat.gcd x y = 1 then (qTerm x y : ℝ) + 1 else 0 := by
    unfold QhiNat
    push_cast
    rfl
  constructor
  · rw [hQlo]
    simp only [Finset.sum_div]
    refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
    by_cases hg : Nat.gcd x y = 1
    · simp only [if_pos hg]
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have hym := Finset.mem_Icc.mp hy
      have hnpos : 0 < nForm x y := nForm_pos hx1 hym.1 hym.2
      have hmpos : 0 < (nForm x y) ^ 3 := pow_pos hnpos 3
      have hb := (nat_div_scale_bounds (m := (nForm x y) ^ 3) hmpos).1
      simpa [qTerm, Nat.cast_pow, one_div] using hb
    · simp [hg]
  · rw [hQhi]
    unfold Wbox
    simp only [Finset.sum_div]
    refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
    by_cases hg : Nat.gcd x y = 1
    · simp only [if_pos hg]
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have hym := Finset.mem_Icc.mp hy
      have hnpos : 0 < nForm x y := nForm_pos hx1 hym.1 hym.2
      have hmpos : 0 < (nForm x y) ^ 3 := pow_pos hnpos 3
      have hb := (nat_div_scale_bounds (m := (nForm x y) ^ 3) hmpos).2
      have hb' : ((nForm x y : ℕ) : ℝ) ^ 3 = ((nForm x y) ^ 3 : ℕ) := by
        push_cast; ring
      rw [hb']
      simpa [qTerm, one_div] using hb
    · simp [hg]

lemma W0box_bounds (N : ℕ) :
    ((Q0loNat N : ℕ) : ℝ) / (scaleD : ℝ) ≤ W0box N ∧
      W0box N ≤ ((Q0hiNat N : ℕ) : ℝ) / (scaleD : ℝ) := by
  have hQlo : ((Q0loNat N : ℕ) : ℝ)
      = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
          if Nat.gcd x y = 1 then
            (if x % 3 = 0 ∨ (x + y) % 3 = 0 then (qTerm x y : ℝ) else 0)
          else 0 := by
    unfold Q0loNat
    push_cast
    rfl
  have hQhi : ((Q0hiNat N : ℕ) : ℝ)
      = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 x,
          if Nat.gcd x y = 1 then
            (if x % 3 = 0 ∨ (x + y) % 3 = 0 then (qTerm x y : ℝ) + 1 else 0)
          else 0 := by
    unfold Q0hiNat
    push_cast
    rfl
  constructor
  · rw [hQlo]
    simp only [Finset.sum_div]
    refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
    by_cases hg : Nat.gcd x y = 1
    · simp only [if_pos hg]
      by_cases h3 : x % 3 = 0 ∨ (x + y) % 3 = 0
      · simp only [if_pos h3]
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        have hym := Finset.mem_Icc.mp hy
        have hnpos : 0 < nForm x y := nForm_pos hx1 hym.1 hym.2
        have hmpos : 0 < (nForm x y) ^ 3 := pow_pos hnpos 3
        have hb := (nat_div_scale_bounds (m := (nForm x y) ^ 3) hmpos).1
        simpa [qTerm, Nat.cast_pow, one_div] using hb
      · simp [h3]
    · simp [hg]
  · rw [hQhi]
    unfold W0box
    simp only [Finset.sum_div]
    refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
    by_cases hg : Nat.gcd x y = 1
    · simp only [if_pos hg]
      by_cases h3 : x % 3 = 0 ∨ (x + y) % 3 = 0
      · simp only [if_pos h3]
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        have hym := Finset.mem_Icc.mp hy
        have hnpos : 0 < nForm x y := nForm_pos hx1 hym.1 hym.2
        have hmpos : 0 < (nForm x y) ^ 3 := pow_pos hnpos 3
        have hb := (nat_div_scale_bounds (m := (nForm x y) ^ 3) hmpos).2
        have hb' : ((nForm x y : ℕ) : ℝ) ^ 3 = ((nForm x y) ^ 3 : ℕ) := by
          push_cast; ring
        rw [hb']
        simpa [qTerm, one_div] using hb
      · simp [h3]
    · simp [hg]

end TwistedDefect

namespace TwistedDefect

lemma t40_eq : (1 / 4 : ℝ) * ((40 : ℝ) ^ (-4 : ℤ)) = 1 / 10240000 := by
  norm_num [zpow_neg]

lemma WPhi_bounds_40 :
    ((10100309200 : ℝ) / 10 ^ 10) ≤ WPhi ∧
      WPhi ≤ ((10100309690 : ℝ) / 10 ^ 10) + 1 / 10240000 := by
  have hsplit := WPhi_eq_box_add_tail 40
  have hboxeq := sum_boxRed_wPhi_eq 40
  have htail : (∑' d : RedPhi, if 40 < d.1.1 then wPhi d else 0) ≤ 1 / 10240000 := by
    have h := tsum_wPhi_tail_le 40 (by norm_num)
    norm_num [zpow_neg] at h
    exact h
  have hb := Wbox_bounds 40
  have hQlo : QloNat 40 = 10100309200 := by decide
  have hQhi : QhiNat 40 = 10100309690 := by decide
  rw [hQlo] at hb
  rw [hQhi] at hb
  norm_num [scaleD] at hb
  rw [hboxeq] at hsplit
  have htail_nonneg : 0 ≤ (∑' d : RedPhi, if 40 < d.1.1 then wPhi d else 0) :=
    tsum_nonneg (fun d => by
      split_ifs
      · exact wPhi_nonneg d
      · exact le_rfl)
  constructor
  · rw [hsplit]
    linarith [hb.1, htail_nonneg]
  · rw [hsplit]
    linarith [hb.2, htail]

lemma WPhi0_bounds_40 :
    ((96404010 : ℝ) / 10 ^ 10) ≤ WPhi0 ∧
      WPhi0 ≤ ((96404259 : ℝ) / 10 ^ 10) + 1 / 10240000 := by
  have hsplit := WPhi0_eq_box_add_tail 40
  have hboxeq := sum_boxRed_WPhi0_eq 40
  have htail0 := WPhi0_tail_le_wPhi_tail 40
  have htail : (∑' d : RedPhi, if 40 < d.1.1 then wPhi d else 0) ≤ 1 / 10240000 := by
    have h := tsum_wPhi_tail_le 40 (by norm_num)
    norm_num [zpow_neg] at h
    exact h
  have hb := W0box_bounds 40
  have hQlo : Q0loNat 40 = 96404010 := by decide
  have hQhi : Q0hiNat 40 = 96404259 := by decide
  rw [hQlo] at hb
  rw [hQhi] at hb
  norm_num [scaleD] at hb
  rw [hboxeq] at hsplit
  have htail0_nonneg : 0 ≤ (∑' d : RedPhi, if 40 < d.1.1 then
      (if inOrbit0B (mod3Lat (redLat d)) then wPhi d else 0) else 0) :=
    tsum_nonneg (fun d => by
      by_cases hN : 40 < d.1.1
      · rw [if_pos hN]
        by_cases hb : inOrbit0B (mod3Lat (redLat d)) = true
        · rw [if_pos hb]; exact wPhi_nonneg d
        · rw [if_neg hb]
      · rw [if_neg hN])
  constructor
  · rw [hsplit]
    linarith [hb.1, htail0_nonneg]
  · rw [hsplit]
    linarith [hb.2, le_trans htail0 htail]

lemma defect_Aind_numeric :
    (0.244891 : ℝ) < defect Aind ∧ defect Aind < 0.244892 := by
  obtain ⟨hWl, hWh⟩ := WPhi_bounds_40
  obtain ⟨hW0l, hW0h⟩ := WPhi0_bounds_40
  have hWpos : 0 < WPhi := WPhi_pos
  have hq3 : q3 = (3 : ℝ) ^ (-6 : ℤ) := rfl
  have hq3num : q3 = 1 / 729 := by
    rw [hq3]
    norm_num [zpow_neg]
  have hcpos : 0 < (1 - q3) / 4 := by rw [hq3num]; norm_num
  have hD : defect Aind = ((1 - q3) / 4) * (WPhi - 2 * WPhi0) / WPhi := by
    rw [defect_A_formula]
    have hWne : WPhi ≠ 0 := ne_of_gt hWpos
    field_simp [hWne]
  have hnum_low : ((1 - q3) / 4) * (((10100309200 : ℝ) / 10 ^ 10)
      - 2 * (((96404259 : ℝ) / 10 ^ 10) + 1 / 10240000))
      > (0.244891 : ℝ) * (((10100309690 : ℝ) / 10 ^ 10) + 1 / 10240000) := by
    rw [hq3num]; norm_num
  have hnum_high : ((1 - q3) / 4) * (((10100309690 : ℝ) / 10 ^ 10 + 1 / 10240000)
      - 2 * ((96404010 : ℝ) / 10 ^ 10))
      < (0.244892 : ℝ) * ((10100309200 : ℝ) / 10 ^ 10) := by
    rw [hq3num]; norm_num
  constructor
  · rw [hD, lt_div_iff₀ hWpos]
    have hstep : ((1 - q3) / 4) * (WPhi - 2 * WPhi0)
        ≥ ((1 - q3) / 4) * (((10100309200 : ℝ) / 10 ^ 10)
          - 2 * (((96404259 : ℝ) / 10 ^ 10) + 1 / 10240000)) := by
      apply mul_le_mul_of_nonneg_left _ hcpos.le
      linarith
    have hWle : WPhi ≤ ((10100309690 : ℝ) / 10 ^ 10) + 1 / 10240000 := hWh
    have hmul := mul_le_mul_of_nonneg_right hWle (by norm_num : (0 : ℝ) ≤ 0.244891)
    linarith
  · rw [hD, div_lt_iff₀ hWpos]
    have hstep : ((1 - q3) / 4) * (WPhi - 2 * WPhi0)
        ≤ ((1 - q3) / 4) * (((10100309690 : ℝ) / 10 ^ 10 + 1 / 10240000)
          - 2 * ((96404010 : ℝ) / 10 ^ 10)) := by
      apply mul_le_mul_of_nonneg_left _ hcpos.le
      linarith
    have hWge : ((10100309200 : ℝ) / 10 ^ 10) ≤ WPhi := hWl
    have hmul := mul_le_mul_of_nonneg_right hWge (by norm_num : (0 : ℝ) ≤ 0.244892)
    linarith

end TwistedDefect

namespace TwistedDefect

/-! ## Assembled statements of Theorem 4.1 -/

/-- Theorem 4.1(i), packaged: the defect is one half of the single ladder-mean functional
applied to the single twist `f_ε = ε∘Mσ − ε∘σ`, which is bounded by `2‖ε‖∞`. -/
theorem thm_defect_i_bounded (f : Lat → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : HasDefectMeans f) :
    defect f = (1 / 2 : ℝ) *
        TId (fun n => f (MphiZ (sigmaZ n)) - f (sigmaZ n)) ∧
      (∀ n : Lat, |f (MphiZ (sigmaZ n)) - f (sigmaZ n)| ≤ 2 * C) := by
  rcases hm with ⟨hfm, hfs, hfms⟩
  exact ⟨thm_defect_i f hC hf hfm hfs hfms, abs_defect_twist_le hC hf⟩

/-- Theorem 4.1(ii): the sign change and the numerical value on `1_{3∣n₄}` and `1_{3∣n₀}`. -/
theorem thm_defect_ii_value :
    defect Aind = -defect Bind ∧ 0 < defect Aind ∧ defect Bind < 0 ∧
      (0.244891 : ℝ) < defect Aind ∧ defect Aind < 0.244892 :=
  ⟨D_A_eq_neg_D_B, D_A_pos, D_B_neg, defect_Aind_numeric.1, defect_Aind_numeric.2⟩

lemma hasDefectMeans_Aind : HasDefectMeans Aind := by
  have hAs : (fun n : Lat => Aind (sigmaZ n)) = Aind := funext Aind_comp_sigma
  refine ⟨fun d => ⟨_, tendsto_ladderMean_Aind (redLat d)⟩, ?_, ?_⟩
  · intro d
    rw [hAs]
    exact ⟨_, tendsto_ladderMean_Aind (redLat d)⟩
  · intro d
    exact ⟨_, tendsto_ladderMean_Aind_Msigma (redLat d)⟩

lemma hasDefectMeans_Bind : HasDefectMeans Bind := by
  have hBs : (fun n : Lat => Bind (sigmaZ n)) = Bind := funext Bind_comp_sigma
  refine ⟨fun d => ⟨_, tendsto_ladderMean_Bind (redLat d)⟩, ?_, ?_⟩
  · intro d
    rw [hBs]
    exact ⟨_, tendsto_ladderMean_Bind (redLat d)⟩
  · intro d
    exact ⟨_, tendsto_ladderMean_Bind_Msigma (redLat d)⟩

/-- Theorem 4.1(ii): no non-negative functional (on the domain where `D` is defined) equals
`D` or a non-zero multiple of it. -/
theorem no_nonnegative_functional_eq_defect_domain
    (Φ : (Lat → ℝ) → ℝ) (hpos : ∀ f : Lat → ℝ, (∀ n, 0 ≤ f n) → 0 ≤ Φ f)
    (c : ℝ) (hc : c ≠ 0)
    (h : ∀ f : Lat → ℝ, HasDefectMeans f → defect f = c * Φ f) : False := by
  have hA := h Aind hasDefectMeans_Aind
  have hB := h Bind hasDefectMeans_Bind
  have hApos := hpos Aind Aind_nonneg
  have hBpos := hpos Bind Bind_nonneg
  have hDA := D_A_pos
  have hDB := D_B_neg
  rcases lt_trichotomy c 0 with hcneg | hc0 | hcpos
  · have : c * Φ Aind ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcneg) hApos
    linarith
  · exact hc hc0
  · have : 0 ≤ c * Φ Bind := mul_nonneg (le_of_lt hcpos) hBpos
    linarith

/-- Theorem 4.1(ii): norm bound and distance at least `1` from every state. -/
theorem thm_defect_ii_norm_distance (Φ : (Lat → ℝ) → ℝ) (hΦ : IsState Φ) :
    opNormDefect ≤ 1 ∧ (1 : ENNReal) ≤ distDefectState Φ :=
  defect_norm_and_distance_state Φ hΦ

/-- The distance clause only needs unitality `Φ(1) = 1` (which every state satisfies). -/
theorem thm_defect_ii_norm_distance_of_unital (Φ : (Lat → ℝ) → ℝ)
    (hΦ1 : Φ (fun _ => 1) = 1) :
    opNormDefect ≤ 1 ∧ (1 : ENNReal) ≤ distDefectState Φ :=
  ⟨opNormDefect_le_one, one_le_distDefectState Φ hΦ1⟩

/-- Theorem 4.1(iii): conjugation identity `σ M^k = P^k σ` at `φ`. -/
theorem thm_defect_iii_conj (k : ℕ) (n : Lat) :
    sigmaZ ((MphiZ^[k]) n) = (PphiZ^[k]) (sigmaZ n) :=
  sigmaZ_comp_Mphi_iter k n

/-- Theorem 4.1(iii): at `φ`, `P = σMσ` is not `M^{-1}`. -/
theorem thm_defect_iii_phi_not_inv :
    ¬ (∀ n : Lat, PphiZ n = MphiInvZ n) :=
  PphiZ_ne_MphiInvZ

/-- Theorem 4.1(iii): the conjugation criterion `P = M^{-1} ↔ r + r' = 0` (trace `T = 0`). -/
theorem thm_defect_iii_trace_criterion (T N e f : ℤ) (hf : f ≠ 0)
    (hdet : e * (e + f * T) + f * f * N = 1) :
    (∀ n : Lat, Pquad T N e f n = MquadInv T N e f n) ↔ T = 0 :=
  Pquad_eq_MquadInv_iff T N e f hf hdet

/-- Theorem 4.1(iii): vanishing of the defect at `r = √D` (abstract weighted ladder form). -/
theorem thm_defect_iii_zero_sqrt {ι : Type*} (w : ι → ℝ)
    (μ : ι → (Lat → ℝ) → ℝ) (D u v : ℤ) (hunit : u ^ 2 - D * v ^ 2 = 1)
    (hlin : ∀ d g h, μ d (fun n => g n - h n) = μ d g - μ d h)
    (hshift : ∀ d g, μ d (fun n => g (MsqrtZ D u v n)) = μ d g)
    (hsum : ∀ g : Lat → ℝ, Summable (fun d : ι => w d * μ d g)) (f : Lat → ℝ) :
    defectWeighted w μ sigmaZ (MsqrtZ D u v) f = 0 :=
  defectWeighted_zero_sqrt w μ D u v hunit hlin hshift hsum f

/-- Theorem 4.1(iii): the defect does not vanish identically at `φ`. -/
theorem thm_defect_iii_nonzero_phi : ∃ f : Lat → ℝ, defect f ≠ 0 :=
  defect_nonzero_at_phi

end TwistedDefect

#print axioms TwistedDefect.thm_defect_i_bounded
#print axioms TwistedDefect.thm_defect_ii_value
#print axioms TwistedDefect.no_nonnegative_functional_eq_defect_domain
#print axioms TwistedDefect.thm_defect_ii_norm_distance
#print axioms TwistedDefect.thm_defect_ii_norm_distance_of_unital
#print axioms TwistedDefect.thm_defect_iii_conj
#print axioms TwistedDefect.thm_defect_iii_phi_not_inv
#print axioms TwistedDefect.thm_defect_iii_trace_criterion
#print axioms TwistedDefect.thm_defect_iii_zero_sqrt
#print axioms TwistedDefect.thm_defect_iii_nonzero_phi
#print axioms TwistedDefect.defect_Aind_numeric
