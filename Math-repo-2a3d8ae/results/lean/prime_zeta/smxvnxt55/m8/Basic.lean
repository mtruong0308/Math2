import Mathlib

/-!
# The prime zeta function: basic definitions and convergence

This file defines the prime zeta function `P(s) = ∑_p p^{-s}` on `ℂ` as an
absolutely convergent series for `Re s > 1`, together with its finite prime
truncations and the vertical-line functions `t ↦ P(σ + i t)`.

The formalisation is self-contained; all facts are proved from Mathlib.
-/

open Complex Filter Topology

noncomputable section

namespace KKPrimeZeta

/-- The summand `p^{-s} = exp(-s log p)` of the prime zeta series. -/
noncomputable def primeZetaTerm (s : ℂ) (p : Nat.Primes) : ℂ :=
  Complex.exp (-s * (Real.log (p : ℝ) : ℂ))

/-- The prime zeta function `P(s) = ∑_p p^{-s}`. -/
noncomputable def primeZeta (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, primeZetaTerm s p

/-- The real amplitude `p^{-σ}`. -/
noncomputable def primeAmp (σ : ℝ) (p : Nat.Primes) : ℝ :=
  (p : ℝ) ^ (-σ)

/-- The frequency `log p` attached to a prime `p`. -/
noncomputable def primeFreq (p : Nat.Primes) : ℝ :=
  Real.log (p : ℝ)

@[simp] lemma primeAmp_pos (σ : ℝ) (p : Nat.Primes) : 0 < primeAmp σ p := by
  unfold primeAmp
  exact Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _

@[simp] lemma primeAmp_nonneg (σ : ℝ) (p : Nat.Primes) : 0 ≤ primeAmp σ p :=
  le_of_lt (primeAmp_pos σ p)

lemma norm_primeZetaTerm (s : ℂ) (p : Nat.Primes) :
    ‖primeZetaTerm s p‖ = (p : ℝ) ^ (-s.re) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  rw [primeZetaTerm, Complex.norm_exp, Real.rpow_def_of_pos hp]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

lemma primeZetaTerm_eq_amp (σ t : ℝ) (p : Nat.Primes) :
    primeZetaTerm ((σ : ℂ) + Complex.I * (t : ℂ)) p =
      (primeAmp σ p : ℂ) * Complex.exp (Complex.I * (-(primeFreq p) : ℂ) * (t : ℂ)) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
  unfold primeZetaTerm primeAmp primeFreq
  have harg : -((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log (p : ℝ) : ℂ)
      = ((-σ * Real.log (p : ℝ) : ℝ) : ℂ) + Complex.I * (-(Real.log (p : ℝ) : ℂ)) * (t : ℂ) := by
    push_cast
    ring_nf
  rw [harg, Complex.exp_add]
  congr 1
  · rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hp]
    congr 1
    ring_nf

lemma summable_primeZetaTerm {s : ℂ} (hs : 1 < s.re) : Summable (primeZetaTerm s) := by
  have hsum : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-s.re)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded hsum (fun p => ?_)
  rw [norm_primeZetaTerm]

lemma tsum_norm_primeZetaTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖primeZetaTerm s p‖) := by
  have hsum : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-s.re)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  refine hsum.congr (fun p => ?_)
  rw [norm_primeZetaTerm]

/-- The reindexing of `P(s)` as a series over `ℕ` with the indicator of primes. -/
lemma primeZeta_eq_tsum_nat (s : ℂ) :
    primeZeta s = ∑' n : ℕ, if n.Prime then Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) else 0 := by
  unfold primeZeta primeZetaTerm
  exact Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ => Complex.exp (-s * (Real.log (n : ℝ) : ℂ)))

/-- Summability of the `ℕ`-indexed form for `Re s > 1`. -/
lemma summable_primeZeta_nat {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => if n.Prime then Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) else 0) := by
  have h : Summable (fun p : Nat.Primes =>
      Complex.exp (-s * (Real.log (p : ℝ) : ℂ))) := summable_primeZetaTerm hs
  exact (Nat.Primes.summable_iff_summable_ite
    (fun n : ℕ => Complex.exp (-s * (Real.log (n : ℝ) : ℂ)))).mp h

/-! ## Vertical-line functions and finite prime truncations -/

/-- The value `P(σ + i t)` on the vertical line `Re s = σ`. -/
noncomputable def primeZetaLine (σ t : ℝ) : ℂ :=
  primeZeta ((σ : ℂ) + Complex.I * (t : ℂ))

/-- The `n`-th summand of the `ℕ`-indexed vertical-line series. -/
noncomputable def primeTermLine (σ t : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then
    (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (Complex.I * (-(Real.log (n : ℝ)) : ℂ) * (t : ℂ))
  else 0

/-- The finite prime truncation `∑_{p ≤ N} p^{-σ} e^{-i t log p}`. -/
noncomputable def primeZetaLinePartial (σ : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), primeTermLine σ t n

lemma primeZetaLinePartial_eq_sum_primesBelow (σ : ℝ) (N : ℕ) (t : ℝ) :
    primeZetaLinePartial σ N t =
      ∑ n ∈ Nat.primesBelow (N + 1), (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-(Real.log (n : ℝ)) : ℂ) * (t : ℂ)) := by
  unfold primeZetaLinePartial primeTermLine
  rw [← Finset.sum_filter]
  congr 1

lemma norm_primeTermLine (σ t : ℝ) (n : ℕ) :
    ‖primeTermLine σ t n‖ = if n.Prime then (n : ℝ) ^ (-σ) else 0 := by
  unfold primeTermLine
  split_ifs with hn
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.pos
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnpos.le _),
      Complex.norm_exp]
    have hre : (Complex.I * (-(Real.log (n : ℝ)) : ℂ) * (t : ℂ)).re = 0 := by
      have h1 : Complex.I * (-(Real.log (n : ℝ)) : ℂ) * (t : ℂ)
          = (((-Real.log (n : ℝ) * t : ℝ)) : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      rw [h1, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    rw [hre, Real.exp_zero, mul_one]
  · simp

lemma summable_primeTermLine (σ : ℝ) (hσ : 1 < σ) (t : ℝ) :
    Summable (primeTermLine σ t) := by
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded hg (fun n => ?_)
  rw [norm_primeTermLine]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma summable_primeWeight (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n.Prime then (n : ℝ) ^ (-σ) else 0) := by
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_nonneg_of_le ?_ ?_ hg
  · intro n
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · exact le_rfl
  · intro n
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma primeZetaLine_eq_tsum (σ t : ℝ) :
    primeZetaLine σ t = ∑' n : ℕ, primeTermLine σ t n := by
  unfold primeZetaLine primeZeta primeZetaTerm
  rw [Nat.Primes.tsum_eq_tsum_ite
    (f := fun n : ℕ => Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log (n : ℝ) : ℂ)))]
  refine tsum_congr (fun n => ?_)
  unfold primeTermLine
  split_ifs with hn
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.pos
    have harg : -((σ : ℂ) + Complex.I * (t : ℂ)) * (Real.log (n : ℝ) : ℂ)
        = ((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + Complex.I * (-(Real.log (n : ℝ)) : ℂ) * (t : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    congr 1
    · rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hnpos]
      congr 1
      ring_nf
  · rfl

lemma primeZetaLine_eq_tsum_subtype (σ t : ℝ) :
    primeZetaLine σ t = ∑' p : Nat.Primes, primeZetaTerm ((σ : ℂ) + Complex.I * (t : ℂ)) p := rfl

lemma primeZetaLine_sub_partial (σ : ℝ) (hσ : 1 < σ) (N : ℕ) (t : ℝ) :
    primeZetaLine σ t - primeZetaLinePartial σ N t =
      ∑' k : ℕ, primeTermLine σ t (k + (N + 1)) := by
  have hsum := summable_primeTermLine σ hσ t
  have hsplit := (Summable.sum_add_tsum_nat_add (N + 1) hsum).symm
  rw [primeZetaLine_eq_tsum, hsplit]
  unfold primeZetaLinePartial
  rw [add_sub_cancel_left]


lemma norm_sub_partial_le_tail (σ : ℝ) (hσ : 1 < σ) (N : ℕ) (t : ℝ) :
    ‖primeZetaLine σ t - primeZetaLinePartial σ N t‖ ≤
      ∑' k : ℕ, (if (k + (N + 1)).Prime then ((k + (N + 1) : ℕ) : ℝ) ^ (-σ) else 0) := by
  rw [primeZetaLine_sub_partial σ hσ N t]
  have hw := summable_primeWeight σ hσ
  have hwshift := (summable_nat_add_iff (N + 1)).mpr hw
  have hnormsum : Summable (fun k : ℕ => ‖primeTermLine σ t (k + (N + 1))‖) :=
    hwshift.congr (fun k => (norm_primeTermLine σ t (k + (N + 1))).symm)
  refine le_trans (norm_tsum_le_tsum_norm hnormsum) ?_
  exact le_of_eq (tsum_congr (fun k => norm_primeTermLine σ t (k + (N + 1))))

/-- The prime zeta series on each vertical line converges uniformly in `t`. -/
lemma tendstoUniformly_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    TendstoUniformly (fun N t => primeZetaLinePartial σ N t) (fun t => primeZetaLine σ t) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hw := summable_primeWeight σ hσ
  have htail := (tendsto_sum_nat_add (fun n : ℕ => if n.Prime then (n : ℝ) ^ (-σ) else 0)).comp
      (tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N₀, hN₀⟩ := htail ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN t => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_sub_partial_le_tail σ hσ N t) ?_
  have h := hN₀ N hN
  have hdist : |(∑' k : ℕ, (if (k + (N + 1)).Prime then ((k + (N + 1) : ℕ) : ℝ) ^ (-σ) else 0))| < ε := by
    simpa [Real.dist_eq] using h
  exact lt_of_le_of_lt (le_abs_self _) hdist

end KKPrimeZeta
