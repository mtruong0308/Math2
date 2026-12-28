import Mathlib
import FinalAssembly
import GoodHeightBound

open Real Filter MeasureTheory Complex
open scoped Topology BigOperators

open Classical

namespace GoodHeight

set_option maxHeartbeats 1000000

/-- There is a good height between `X` and `2X`, with a uniform prescribed constant
`γ` in the distance `γ / log(T+2)`, as soon as `γ` is small compared with the
zero-counting constant. -/
lemma exists_good_height_between {Cz γ X : ℝ} (hCz : 0 < Cz) (hγ0 : 0 < γ)
    (hγle : γ ≤ 1 / 16) (hγC : 16 * γ * Cz ≤ 1 / 2)
    (hN : ∀ T : ℝ, 2 ≤ T → ((WeilEF.zeroSet T).card : ℝ) ≤ Cz * T * Real.log T)
    (hX : 2 ≤ X) :
    ∃ T' : ℝ, X < T' ∧ T' < 2 * X ∧
      GoodHeight (γ / Real.log (T' + 2)) T' := by
  set δ : ℝ := γ / Real.log (X + 2) with hδdef
  have hX2pos : 0 < X + 2 := by linarith
  have hlogXpos : 0 < Real.log (X + 2) := Real.log_pos (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log (X + 2) := by
    rw [Real.le_log_iff_exp_le hX2pos]
    have h := Real.exp_one_lt_three
    linarith
  have hδpos : 0 < δ := div_pos hγ0 hlogXpos
  have hδle : δ ≤ γ := by
    rw [hδdef]
    rw [div_le_iff₀ hlogXpos]
    nlinarith [hγ0, hlogX_ge1, hγle]
  have hδlt1 : δ < 1 := by linarith
  let S : Finset ℝ := (WeilEF.zeroSet (4 * X)).image (fun ρ : ℂ => |ρ.im|)
  -- cardinality bound for the ordinate set
  have hcard_zero : ((WeilEF.zeroSet (4 * X)).card : ℝ) ≤ Cz * (4 * X) * Real.log (4 * X) := by
    apply hN (4 * X)
    linarith
  have hlog4X_le : Real.log (4 * X) ≤ 2 * Real.log (X + 2) := by
    have hsq : 4 * X ≤ (X + 2) ^ 2 := by nlinarith
    have h1 : Real.log (4 * X) ≤ Real.log ((X + 2) ^ 2) := by
      apply Real.log_le_log (by linarith) hsq
    have h2 : Real.log ((X + 2) ^ 2) = 2 * Real.log (X + 2) := by
      rw [Real.log_pow]; push_cast; ring
    linarith
  have hSbound : (S.card : ℝ) ≤ 8 * Cz * X * Real.log (X + 2) := by
    have h1 : (S.card : ℝ) ≤ ((WeilEF.zeroSet (4 * X)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hposX : 0 ≤ X := by linarith
    have hlogXnn : 0 ≤ Real.log (X + 2) := le_trans zero_le_one hlogX_ge1
    calc (S.card : ℝ) ≤ ((WeilEF.zeroSet (4 * X)).card : ℝ) := h1
      _ ≤ Cz * (4 * X) * Real.log (4 * X) := hcard_zero
      _ ≤ Cz * (4 * X) * (2 * Real.log (X + 2)) := by
          apply mul_le_mul_of_nonneg_left hlog4X_le (by positivity)
      _ = 8 * Cz * X * Real.log (X + 2) := by ring
  -- suppose no good height in `(X, 2X)`
  by_contra hnex
  push Not at hnex
  let U : Set ℝ := ⋃ s ∈ S, Set.Ioo (s - δ) (s + δ)
  have hcover : Set.Ioo X (2 * X) ⊆ U := by
    intro t ht
    have hnot := hnex t ht.1 ht.2
    simp only [GoodHeight, not_forall] at hnot
    obtain ⟨ρ, hρ, hlt⟩ := hnot
    have hdist : abs (t - abs ρ.im) < γ / Real.log (t + 2) := not_le.mp hlt
    have ht2pos : 0 < t + 2 := by linarith [ht.1]
    have hlog_le : Real.log (X + 2) ≤ Real.log (t + 2) := by
      apply Real.log_le_log hX2pos
      linarith [ht.1]
    have hηle : γ / Real.log (t + 2) ≤ δ := by
      rw [hδdef]
      apply div_le_div_of_nonneg_left hγ0.le (Real.log_pos (by linarith))
      exact hlog_le
    have hdistδ : abs (t - abs ρ.im) < δ := lt_of_lt_of_le hdist hηle
    -- `ρ` lies in the ball used to define `S`
    have hρmem : ρ ∈ WeilEF.zeroSet (4 * X) := by
      rw [WeilEF.mem_zeroSet]
      refine ⟨?_, hρ⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre_lt : ρ.re < 1 := WeilContour.NontrivialZero.re_lt_one hρ
      have hre_pos : 0 < ρ.re := WeilContour.NontrivialZero.re_pos hρ
      have hre_abs : |ρ.re| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have him_lt : |ρ.im| < 2 * X + 1 := by
        have h1 : abs (abs ρ.im - t) < δ := by
          rwa [abs_sub_comm] at hdistδ
        have h2 : |ρ.im| - t < δ := (abs_lt.mp h1).2
        have h3 : |ρ.im| ≤ t + δ := by linarith
        have h4 : t + δ < 2 * X + 1 := by linarith [ht.2, hδlt1]
        linarith
      have hnorm_le : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := by
        calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ρ.re| + |ρ.im| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
      nlinarith
    refine Set.mem_iUnion₂.mpr ⟨|ρ.im|, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨ρ, hρmem, rfl⟩
    · rw [Set.mem_Ioo]
      have h := abs_lt.mp hdistδ
      constructor <;> linarith [h.1, h.2]
  -- volume contradiction
  have hvol_le : volume (Set.Ioo X (2 * X)) ≤ volume U := measure_mono hcover
  have hUbound : volume U ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * δ)) := by
    refine le_trans (measure_biUnion_finset_le S (fun s => Set.Ioo (s - δ) (s + δ))) ?_
    have hconst : ∀ s ∈ S, volume (Set.Ioo (s - δ) (s + δ)) = ENNReal.ofReal (2 * δ) := by
      intro s hs
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hvolIoo : volume (Set.Ioo X (2 * X)) = ENNReal.ofReal X := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hreal_le : X ≤ (S.card : ℝ) * (2 * δ) := by
    have h1 : ENNReal.ofReal X ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * δ)) := by
      rw [← hvolIoo]
      exact le_trans hvol_le hUbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h2δ : (2 * δ) = 2 * γ / Real.log (X + 2) := by
    rw [hδdef]; field_simp [ne_of_gt hlogXpos]
  have hmul_le : (S.card : ℝ) * (2 * δ) ≤ 16 * γ * Cz * X := by
    rw [h2δ]
    have hlogX_pos : 0 < Real.log (X + 2) := hlogXpos
    calc (S.card : ℝ) * (2 * γ / Real.log (X + 2))
        ≤ (8 * Cz * X * Real.log (X + 2)) * (2 * γ / Real.log (X + 2)) := by
          apply mul_le_mul_of_nonneg_right hSbound (by positivity)
      _ = 16 * γ * Cz * X := by
          field_simp [ne_of_gt hlogX_pos]
          ring
  have hfinal : X ≤ 16 * γ * Cz * X := le_trans hreal_le hmul_le
  have hfinal' : X ≤ (1 / 2) * X := by
    calc X ≤ 16 * γ * Cz * X := hfinal
      _ = (16 * γ * Cz) * X := by ring
      _ ≤ (1 / 2) * X := by
          apply mul_le_mul_of_nonneg_right hγC (by linarith)
  nlinarith [hX]

/-- Unconditionally, there is a sequence of good heights `T n → ∞` for some fixed
constant `γ > 0`. -/
theorem exists_good_height_seq :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 16 ∧ ∃ T : ℕ → ℝ,
      Tendsto T atTop atTop ∧ (∀ n : ℕ, 16 ≤ T n) ∧
      ∀ n : ℕ, GoodHeight (γ / Real.log (T n + 2)) (T n) := by
  obtain ⟨Cz, hCzpos, hCz⟩ := WeilCritLineRe.zeroCountingBound_unconditional
  let γ : ℝ := min (1 / 16) (1 / (64 * Cz))
  have hγ0 : 0 < γ := by
    apply lt_min (by norm_num) (by positivity)
  have hγle : γ ≤ 1 / 16 := min_le_left _ _
  have hγC : 16 * γ * Cz ≤ 1 / 2 := by
    have h1 : γ ≤ 1 / (64 * Cz) := min_le_right _ _
    have hpos : 0 < 64 * Cz := by positivity
    have h2 : γ * (64 * Cz) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [one_div_mul_cancel (ne_of_gt hpos)] at this
      exact this
    nlinarith [hCzpos]
  -- choose the sequence by applying the between lemma at `X = 2^(n+4)`
  have hpow16 : ∀ n : ℕ, (16 : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
    intro n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (n + 4) = 16 * (2 : ℝ) ^ n := by
      rw [pow_add]
      norm_num
      ring
    rw [h2]
    nlinarith
  have hex : ∀ n : ℕ, ∃ T' : ℝ, (2:ℝ)^(n+4) < T' ∧ T' < 2 * (2:ℝ)^(n+4) ∧
      (16 ≤ T') ∧ GoodHeight (γ / Real.log (T' + 2)) T' := by
    intro n
    have hX : (2:ℝ) ≤ (2:ℝ)^(n+4) := by linarith [hpow16 n]
    obtain ⟨T', hT1, hT2, hgood⟩ := exists_good_height_between hCzpos hγ0 hγle hγC
      (fun T hT => hCz T hT) hX
    exact ⟨T', hT1, hT2, by linarith [hpow16 n, hT1], hgood⟩
  choose T hTlo hThi hT16 hgood using hex
  refine ⟨γ, hγ0, hγle, T, ?_, hT16, hgood⟩
  -- `T n ≥ 2^(n+4) → ∞`
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨N, fun n hn => ?_⟩
  have hpow : (2:ℝ)^(N+4) ≤ (2:ℝ)^(n+4) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hNle : (N:ℝ) < (2:ℝ)^(N+4) := by
    have hlt : (N:ℝ) < (2:ℝ)^N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N))
    have h2 : (2:ℝ)^N ≤ (2:ℝ)^(N+4) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    exact lt_of_lt_of_le hlt h2
  have h1 : M < (2:ℝ)^(n+4) := lt_of_lt_of_le (lt_of_lt_of_le hN (le_of_lt hNle)) hpow
  exact le_of_lt (lt_trans h1 (hTlo n))

end GoodHeight
