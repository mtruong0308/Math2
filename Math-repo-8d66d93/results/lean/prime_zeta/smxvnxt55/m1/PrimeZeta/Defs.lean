/-
  The prime zeta function `P(s) = ∑_p p^{-s}`.

  Defines the complex and real prime zeta functions, proves absolute
  convergence on `Re s > 1`, holomorphy there, and the elementary
  real-variable properties of `σ ↦ P(σ)` used in §3 of the KK deep-dive
  paper (Proposition 3.1, Theorem 3.2, Theorem 3.3).
-/
import Mathlib

open Complex Filter Topology
open scoped Topology BigOperators

namespace PrimeZeta

/-- The prime zeta function `P(s) = ∑_p p^{-s}` (absolutely convergent for `Re s > 1`). -/
noncomputable def P (s : ℂ) : ℂ := ∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-s)

/-- The real prime zeta function `P(σ) = ∑_p p^{-σ}` for real `σ`. -/
noncomputable def Preal (σ : ℝ) : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)

/-! ### Absolute convergence -/

lemma norm_P_term (s : ℂ) (p : Nat.Primes) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos (-s)]
  simp

lemma summable_norm_P {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℂ) ^ (-s)‖) := by
  have h : (fun p : Nat.Primes => ‖((p : ℕ) : ℂ) ^ (-s)‖) =
      fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s.re) := by
    funext p; exact norm_P_term s p
  rw [h]
  exact (Nat.Primes.summable_rpow (r := -s.re)).mpr (by linarith)

lemma summable_P {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s)) :=
  (summable_norm_P hs).of_norm

lemma summable_norm_Preal {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℝ) ^ (-σ)‖) := by
  have h : (fun p : Nat.Primes => ‖((p : ℕ) : ℝ) ^ (-σ)‖) =
      fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := by
    funext p
    exact abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _)
  rw [h]
  exact (Nat.Primes.summable_rpow (r := -σ)).mpr (by linarith)

lemma summable_Preal {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) :=
  (summable_norm_Preal hσ).of_norm

/-! ### Relation between the complex and real versions -/

lemma cpow_ofReal_eq (σ : ℝ) (p : Nat.Primes) :
    ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  have hbase : ((p : ℕ) : ℂ) = ((((p : ℕ) : ℝ)) : ℂ) := by simp
  have hpow : (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) := by simp
  rw [hbase, hpow, Complex.ofReal_cpow (x := ((p : ℕ) : ℝ)) (by positivity) (-σ)]

lemma P_ofReal (σ : ℝ) : P (σ : ℂ) = (Preal σ : ℂ) := by
  rw [P, Preal, Complex.ofReal_tsum]
  exact tsum_congr fun p => cpow_ofReal_eq σ p

lemma re_P_ofReal (σ : ℝ) : (P (σ : ℂ)).re = Preal σ := by
  rw [P_ofReal, Complex.ofReal_re]

lemma im_P_ofReal (σ : ℝ) : (P (σ : ℂ)).im = 0 := by
  rw [P_ofReal, Complex.ofReal_im]

/-! ### Positivity and monotonicity on the real axis -/

lemma Preal_pos {σ : ℝ} (hσ : 1 < σ) : 0 < Preal σ := by
  have hs := summable_Preal hσ
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) _
  refine lt_of_lt_of_le h2 ?_
  exact hs.le_tsum (⟨2, Nat.prime_two⟩ : Nat.Primes) (fun p _ => by positivity)

lemma Preal_nonneg {σ : ℝ} (hσ : 1 < σ) : 0 ≤ Preal σ := le_of_lt (Preal_pos hσ)

lemma rpow_neg_succ_le {σ : ℝ} (_hσ : 1 < σ) (p : Nat.Primes) :
    ((p : ℕ) : ℝ) ^ (-(σ + 1)) ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
  have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  have h1 : ((p : ℕ) : ℝ) ^ (-(σ + 1)) =
      ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ (-1 : ℝ) := by
    rw [show -(σ + 1) = (-σ) + (-1 : ℝ) by ring, Real.rpow_add (by linarith)]
  rw [h1, mul_le_iff_le_one_right (Real.rpow_pos_of_pos (by linarith) _)]
  rw [Real.rpow_neg_one]
  exact inv_le_one_of_one_le₀ (by linarith)

lemma rpow_add_lt {σ δ : ℝ} (_hσ : 1 < σ) (hδ : 0 < δ) (p : Nat.Primes) :
    ((p : ℕ) : ℝ) ^ (-(σ + δ)) < ((p : ℕ) : ℝ) ^ (-σ) := by
  have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  have h1 : ((p : ℕ) : ℝ) ^ (-(σ + δ)) =
      ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ (-δ) := by
    rw [show -(σ + δ) = (-σ) + (-δ : ℝ) by ring, Real.rpow_add (by linarith)]
  rw [h1, mul_lt_iff_lt_one_right (Real.rpow_pos_of_pos (by linarith) _)]
  rw [Real.rpow_neg (by linarith)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp (by linarith))

lemma Preal_strictAntiOn : StrictAntiOn Preal (Set.Ioi 1) := by
  intro a ha b hb hab
  have hσ : 1 < a := ha
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ b = a + δ := ⟨b - a, by linarith, by ring⟩
  rw [hδ]
  have hs1 := summable_Preal hσ
  have hs2 := summable_Preal (by linarith : 1 < a + δ)
  have hle : (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(a + δ))) ≤
      fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-a) := by
    intro p
    exact le_of_lt (rpow_add_lt hσ hδpos p)
  have hlt : (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(a + δ))) ⟨2, Nat.prime_two⟩ <
      (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-a)) ⟨2, Nat.prime_two⟩ :=
    rpow_add_lt hσ hδpos ⟨2, Nat.prime_two⟩
  exact Summable.tsum_lt_tsum hle hlt hs2 hs1

/-! ### Continuity -/

lemma continuousAt_Preal {σ : ℝ} (hσ : 1 < σ) : ContinuousAt Preal σ := by
  set c := (1 + σ) / 2 with hcdef
  have hc : 1 < c := by rw [hcdef]; linarith
  have hcσ : c < σ := by rw [hcdef]; linarith
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-c)) := summable_Preal hc
  have hcont : ContinuousOn (fun x : ℝ => ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-x))
      (Set.Ioo c (σ + 1)) := by
    refine continuousOn_tsum (s := Set.Ioo c (σ + 1))
      (f := fun (p : Nat.Primes) (x : ℝ) => ((p : ℕ) : ℝ) ^ (-x))
      (u := fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-c)) ?_ hsum ?_
    · intro p
      have hp : ((p : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast p.prop.ne_zero
      exact ((Real.continuous_const_rpow hp).comp continuous_neg).continuousOn
    · intro p x hx
      have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hx.1])
  have hmem : Set.Ioo c (σ + 1) ∈ 𝓝 σ := Ioo_mem_nhds hcσ (by linarith)
  exact hcont.continuousAt hmem

lemma continuousOn_Preal : ContinuousOn Preal (Set.Ioi 1) :=
  fun _ hσ => (continuousAt_Preal hσ).continuousWithinAt

/-! ### Limit at infinity -/

lemma Preal_tendsto_atTop : Tendsto Preal atTop (𝓝 0) := by
  have hbound : Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℝ) ^ (-(2 : ℝ))‖) :=
    summable_norm_Preal (by norm_num)
  have hlim : ∀ p : Nat.Primes, Tendsto (fun σ : ℝ => ((p : ℕ) : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    intro p
    have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
    have h1 : Tendsto (fun σ : ℝ => ((p : ℕ) : ℝ) ^ σ) atTop atTop :=
      tendsto_rpow_atTop_of_base_gt_one _ hp
    have h2 : Tendsto (fun σ : ℝ => (((p : ℕ) : ℝ) ^ σ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp h1
    refine h2.congr' (Eventually.of_forall fun σ => ?_)
    show (((p : ℕ) : ℝ) ^ σ)⁻¹ = ((p : ℕ) : ℝ) ^ (-σ)
    rw [Real.rpow_neg (by positivity)]
  have h := tendsto_tsum_of_dominated_convergence (f := fun (σ : ℝ) (p : Nat.Primes) =>
      ((p : ℕ) : ℝ) ^ (-σ)) (g := fun _ => (0 : ℝ)) (bound := fun p => ‖((p : ℕ) : ℝ) ^ (-2 : ℝ)‖)
    hbound (fun p => hlim p) ?_
  · change Tendsto (fun x : ℝ => ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-x)) atTop (𝓝 0)
    simpa only [tsum_zero] using h
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ p
    have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
    have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
    have hpos2 : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, abs_of_pos hpos, Real.norm_eq_abs, abs_of_pos hpos2]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hp) (by linarith)

/-! ### Holomorphy on `Re s > 1` -/

lemma differentiableAt_P {s : ℂ} (hs : 1 < s.re) : DifferentiableAt ℂ P s := by
  set c := (1 + s.re) / 2 with hcdef
  have hc : 1 < c := by rw [hcdef]; linarith
  have hcs : c < s.re := by rw [hcdef]; linarith
  have hU : IsOpen {w : ℂ | c < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-c)) := summable_Preal hc
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-w))
      {w : ℂ | c < w.re} := by
    refine differentiableOn_tsum_of_summable_norm (u := fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-c))
      hsum (F := fun (p : Nat.Primes) (w : ℂ) => ((p : ℕ) : ℂ) ^ (-w)) ?_ hU ?_
    · intro p w _
      have hp : ((p : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast p.prop.ne_zero
      exact ((differentiableAt_id.neg).const_cpow (Or.inl hp)).differentiableWithinAt
    · intro p w hw
      rw [norm_P_term]
      have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
      have hw' : c < w.re := hw
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hp) (by linarith)
  have hmem : {w : ℂ | c < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hcs
  exact (hdiff.differentiableAt hmem)

lemma differentiableOn_P : DifferentiableOn ℂ P {s : ℂ | 1 < s.re} :=
  fun _ hs => (differentiableAt_P hs).differentiableWithinAt

lemma analyticOn_P : AnalyticOn ℂ P {s : ℂ | 1 < s.re} :=
  differentiableOn_P.analyticOn (isOpen_lt continuous_const Complex.continuous_re)

end PrimeZeta
