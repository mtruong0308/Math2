import Basic
import BohrAP
import Transfer

/-!
# Bohr almost periodicity and spectrum of `t ↦ P(σ + it)`

This file combines the prime zeta series with the Bohr theory to prove Theorem 3.2(1):

* `t ↦ P(σ + i t)` is a uniform limit of trigonometric polynomials, hence Bohr almost
  periodic (`bohrAlmostPeriodic_primeZetaLine`);
* its Bohr coefficient at frequency `log p` is `p^{-σ}` and it vanishes at every frequency
  which is not `log p` for a prime `p` (`hasBohrCoeff_primeZetaLine_at_log`,
  `hasBohrCoeff_primeZetaLine_of_not_log`), so the Bohr spectrum is exactly `{log p}`.
-/

open Complex Filter Topology MeasureTheory

namespace KKPrimeZeta

/-! ## Trigonometric-polynomial approximation of the prime zeta partial sums -/

lemma isTrigPoly_primeTermLine (σ : ℝ) (n : ℕ) :
    IsTrigPoly (fun t : ℝ => primeTermLine σ t n) := by
  by_cases hn : n.Prime
  · have h : (fun t : ℝ => primeTermLine σ t n) =
        fun t : ℝ => (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((-(Real.log (n : ℝ)) : ℝ)) : ℂ) * (t : ℂ)) := by
      funext t
      simp [primeTermLine, hn, Complex.ofReal_neg]
    rw [h]
    exact isTrigPoly_exp_mul (-(Real.log (n : ℝ))) _
  · have h : (fun t : ℝ => primeTermLine σ t n) = fun _ : ℝ => (0 : ℂ) := by
      funext t
      simp [primeTermLine, hn]
    rw [h]
    exact isTrigPoly_zero

lemma isTrigPoly_primeZetaLinePartial (σ : ℝ) (N : ℕ) :
    IsTrigPoly (fun t : ℝ => primeZetaLinePartial σ N t) := by
  unfold primeZetaLinePartial
  exact IsTrigPoly.finset_sum (Finset.range (N + 1))
    (fun n _ => isTrigPoly_primeTermLine σ n)

lemma continuous_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    Continuous (primeZetaLine σ) := by
  refine TendstoUniformly.continuous (tendstoUniformly_primeZetaLine σ hσ) ?_
  exact Filter.Frequently.of_forall (fun N => (isTrigPoly_primeZetaLinePartial σ N).continuous)

/-! ## Bohr coefficients of the finite prime truncations -/

lemma hasBohrCoeff_primeTermLine (σ : ℝ) (n : ℕ) (lam : ℝ) :
    HasBohrCoeff (fun t : ℝ => primeTermLine σ t n) lam
      (if n.Prime ∧ Real.log (n : ℝ) = lam then (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) := by
  by_cases hn : n.Prime
  · have hfun : (fun t : ℝ => primeTermLine σ t n) =
        fun t : ℝ => (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((-(Real.log (n : ℝ)) : ℝ)) : ℂ) * (t : ℂ)) := by
      funext t
      simp [primeTermLine, hn, Complex.ofReal_neg]
    rw [hfun]
    have h := (hasBohrCoeff_exp (-(Real.log (n : ℝ))) lam).const_mul
      ((((n : ℝ) ^ (-σ) : ℝ) : ℂ))
    convert h using 1
    by_cases hl : Real.log (n : ℝ) = lam
    · have hsum : -(Real.log (n : ℝ)) + lam = 0 := by linarith
      simp [hn, hl]
    · have hsum : -(Real.log (n : ℝ)) + lam ≠ 0 := by
        intro hh; apply hl; linarith
      simp [hn, hl, hsum]
  · have hfun : (fun t : ℝ => primeTermLine σ t n) = fun _ : ℝ => (0 : ℂ) := by
      funext t
      simp [primeTermLine, hn]
    rw [hfun]
    have h := hasBohrCoeff_zero lam
    convert h using 1
    simp [hn]

lemma hasBohrCoeff_primeZetaLinePartial (σ : ℝ) (N : ℕ) (lam : ℝ) :
    HasBohrCoeff (fun t : ℝ => primeZetaLinePartial σ N t) lam
      (∑ n ∈ Finset.range (N + 1),
        if n.Prime ∧ Real.log (n : ℝ) = lam then (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) := by
  unfold primeZetaLinePartial
  refine HasBohrCoeff.finset_sum (s := Finset.range (N + 1))
    (f := fun (n : ℕ) (t : ℝ) => primeTermLine σ t n)
    (c := fun n => if n.Prime ∧ Real.log (n : ℝ) = lam then
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0)
    (lam := lam) ?_ ?_
  · intro n _
    exact hasBohrCoeff_primeTermLine σ n lam
  · intro n _
    exact (isTrigPoly_primeTermLine σ n).continuous

lemma hasBohrCoeff_partial_at_log (σ : ℝ) (N : ℕ) (p : Nat.Primes) (hpN : (p : ℕ) ≤ N) :
    HasBohrCoeff (fun t : ℝ => primeZetaLinePartial σ N t) (Real.log (p : ℝ))
      ((((p : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
  have h := hasBohrCoeff_primeZetaLinePartial σ N (Real.log (p : ℝ))
  have hsum : (∑ n ∈ Finset.range (N + 1),
        if n.Prime ∧ Real.log (n : ℝ) = Real.log (p : ℝ) then
          (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    have hmem : (p : ℕ) ∈ Finset.range (N + 1) := by
      simp [hpN]
    rw [Finset.sum_eq_single (p : ℕ)]
    · simp [p.2]
    · intro n _ hnp
      have hnot : ¬ (n.Prime ∧ Real.log (n : ℝ) = Real.log (p : ℝ)) := by
        rintro ⟨hnp', hlog⟩
        have h1 : (n : ℝ) = (p : ℝ) :=
          Real.log_injOn_pos (show (0 : ℝ) < (n : ℝ) from by exact_mod_cast hnp'.pos)
            (show (0 : ℝ) < (p : ℝ) from by exact_mod_cast p.2.pos) hlog
        have h2 : n = (p : ℕ) := by exact_mod_cast h1
        exact hnp h2
      simp [hnot]
    · intro h
      exact absurd hmem h
  simpa [hsum] using h

lemma hasBohrCoeff_partial_of_not_log (σ : ℝ) (N : ℕ) {lam : ℝ}
    (hlam : ∀ p : Nat.Primes, lam ≠ Real.log (p : ℝ)) :
    HasBohrCoeff (fun t : ℝ => primeZetaLinePartial σ N t) lam 0 := by
  have h := hasBohrCoeff_primeZetaLinePartial σ N lam
  have hsum : (∑ n ∈ Finset.range (N + 1),
        if n.Prime ∧ Real.log (n : ℝ) = lam then (((n : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun n _ => ?_)
    have hnot : ¬ (n.Prime ∧ Real.log (n : ℝ) = lam) := by
      rintro ⟨hnp, hlog⟩
      exact hlam ⟨n, hnp⟩ hlog.symm
    simp [hnot]
  simpa [hsum] using h

/-! ## Passage to the infinite series -/

lemma hasBohrCoeff_primeZetaLine_at_log (σ : ℝ) (hσ : 1 < σ) (p : Nat.Primes) :
    HasBohrCoeff (primeZetaLine σ) (Real.log (p : ℝ)) ((((p : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
  refine hasBohrCoeff_of_tendstoUniformly
    (F := fun (N : ℕ) (t : ℝ) => primeZetaLinePartial σ N t) (f := primeZetaLine σ)
    (lam := Real.log (p : ℝ)) (c := (((p : ℝ) ^ (-σ) : ℝ) : ℂ))
    (tendstoUniformly_primeZetaLine σ hσ) ?_ (continuous_primeZetaLine σ hσ) ?_
  · intro N
    exact (isTrigPoly_primeZetaLinePartial σ N).continuous
  · rw [Filter.eventually_atTop]
    exact ⟨(p : ℕ), fun N hN => hasBohrCoeff_partial_at_log σ N p hN⟩

lemma hasBohrCoeff_primeZetaLine_of_not_log (σ : ℝ) (hσ : 1 < σ) {lam : ℝ}
    (hlam : ∀ p : Nat.Primes, lam ≠ Real.log (p : ℝ)) :
    HasBohrCoeff (primeZetaLine σ) lam 0 := by
  refine hasBohrCoeff_of_tendstoUniformly
    (F := fun (N : ℕ) (t : ℝ) => primeZetaLinePartial σ N t) (f := primeZetaLine σ)
    (lam := lam) (c := 0)
    (tendstoUniformly_primeZetaLine σ hσ) ?_ (continuous_primeZetaLine σ hσ) ?_
  · intro N
    exact (isTrigPoly_primeZetaLinePartial σ N).continuous
  · exact Filter.Eventually.of_forall (fun N => hasBohrCoeff_partial_of_not_log σ N hlam)

/-! ## The main theorem (Theorem 3.2(1): Bohr almost periodicity and spectrum) -/

theorem bohrAlmostPeriodic_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    BohrAlmostPeriodic (primeZetaLine σ) := by
  intro eps heps
  have hunif := (Metric.tendstoUniformly_iff.mp (tendstoUniformly_primeZetaLine σ hσ)) eps heps
  rw [Filter.eventually_atTop] at hunif
  obtain ⟨N, hN⟩ := hunif
  refine ⟨fun t : ℝ => primeZetaLinePartial σ N t, isTrigPoly_primeZetaLinePartial σ N, fun t => ?_⟩
  have h := hN N le_rfl t
  rw [dist_eq_norm] at h
  exact h

theorem bohrSpectrum_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    BohrSpectrum (primeZetaLine σ) = {lam : ℝ | ∃ p : Nat.Primes, lam = Real.log (p : ℝ)} := by
  ext lam
  simp only [BohrSpectrum, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc0, hc⟩
    by_contra hnot
    have hzero : HasBohrCoeff (primeZetaLine σ) lam 0 := by
      refine hasBohrCoeff_primeZetaLine_of_not_log σ hσ (fun p hp => ?_)
      exact hnot ⟨p, hp⟩
    have hc_eq : c = 0 := tendsto_nhds_unique hc hzero
    exact hc0 hc_eq
  · rintro ⟨p, rfl⟩
    refine ⟨(((p : ℝ) ^ (-σ) : ℝ) : ℂ), ?_, hasBohrCoeff_primeZetaLine_at_log σ hσ p⟩
    have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.pos
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hp _
    exact_mod_cast hpos.ne'

/-- The exact content of Theorem 3.2(1) for the prime zeta function. -/
theorem theorem_3_2_part1 (σ : ℝ) (hσ : 1 < σ) :
    BohrAlmostPeriodic (primeZetaLine σ) ∧
    (∀ p : Nat.Primes,
      HasBohrCoeff (primeZetaLine σ) (Real.log (p : ℝ)) ((((p : ℝ) ^ (-σ) : ℝ) : ℂ))) ∧
    (∀ lam : ℝ, (∀ p : Nat.Primes, lam ≠ Real.log (p : ℝ)) →
      HasBohrCoeff (primeZetaLine σ) lam 0) ∧
    BohrSpectrum (primeZetaLine σ) = {lam : ℝ | ∃ p : Nat.Primes, lam = Real.log (p : ℝ)} := by
  refine ⟨bohrAlmostPeriodic_primeZetaLine σ hσ,
    fun p => hasBohrCoeff_primeZetaLine_at_log σ hσ p,
    fun lam hlam => hasBohrCoeff_primeZetaLine_of_not_log σ hσ hlam,
    bohrSpectrum_primeZetaLine σ hσ⟩


/-- The Bohr coefficient with the note's literal `e^{-i λ t}` integral convention. -/
def HasBohrCoeffMinus (f : ℝ → ℂ) (lam : ℝ) (c : ℂ) : Prop :=
  HasBohrCoeff f (-lam) c

/-- With the `e^{-i λ t}` convention of the note, the spectrum of `P(σ + i t)` is
`{-log p : p prime}`; the sign is the one difference from the paper's `{log p}` wording. -/
theorem bohrSpectrumMinus_primeZetaLine (σ : ℝ) (hσ : 1 < σ) :
    {lam : ℝ | ∃ c : ℂ, c ≠ 0 ∧ HasBohrCoeffMinus (primeZetaLine σ) lam c}
      = {lam : ℝ | ∃ p : Nat.Primes, lam = -Real.log (p : ℝ)} := by
  ext lam
  simp only [Set.mem_ofPred_eq, HasBohrCoeffMinus]
  constructor
  · rintro ⟨c, hc0, hc⟩
    have hmem : -lam ∈ BohrSpectrum (primeZetaLine σ) := ⟨c, hc0, hc⟩
    rw [bohrSpectrum_primeZetaLine σ hσ] at hmem
    simp only [Set.mem_ofPred_eq] at hmem
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, by linarith⟩
  · rintro ⟨p, rfl⟩
    have hmem : -(-Real.log (p : ℝ)) ∈ BohrSpectrum (primeZetaLine σ) := by
      rw [bohrSpectrum_primeZetaLine σ hσ]
      exact ⟨p, by ring⟩
    obtain ⟨c, hc0, hc⟩ := hmem
    exact ⟨c, hc0, hc⟩

end KKPrimeZeta
