import Basic
import Avg
import BohrAP
import Transfer
import PrimeAP
import LogIndependence
import MeanSquare

/-!
# Theorem 3.2(1) for the prime zeta function: Bohr almost periodicity and spectrum

This is the entry point for the formalisation of Theorem 3.2(1) of
`results/tex/kk-deep-dive-paper.tex` (and R1/R2 of
`results/kk-prime-zeta-value-distribution.md`).

We use the prime zeta function

`P(s) = ∑_p p^{-s}` (`KKPrimeZeta.primeZeta`),

the vertical-line function `f_σ(t) = P(σ + i t)` (`KKPrimeZeta.primeZetaLine`),
trigonometric polynomials (`KKPrimeZeta.IsTrigPoly`), Bohr almost periodicity in the
uniform-approximation sense (`KKPrimeZeta.BohrAlmostPeriodic`), and the Bohr coefficient
with the `+i λ t` convention (`KKPrimeZeta.HasBohrCoeff`, chosen so that the spectra of
`t ↦ ∑_p p^{-σ} e^{-i t log p}` are literally `{log p}`).
-/

open Complex Filter Topology MeasureTheory

namespace KKPrimeZeta

/-- Theorem 3.2(1) (paper) / R1 and R2(a),(b) (note), in one package:
for every `σ > 1`, `t ↦ P(σ + i t)` is Bohr almost periodic, has Bohr coefficients
`p^{-σ}` at frequencies `log p` and coefficient `0` at every other frequency, so its
Bohr spectrum is exactly `{log p : p prime}`; moreover the logarithms of the primes are
`ℚ`-linearly independent. -/
theorem theorem_3_2_part1_full (σ : ℝ) (hσ : 1 < σ) :
    BohrAlmostPeriodic (primeZetaLine σ) ∧
    (∀ p : Nat.Primes,
      HasBohrCoeff (primeZetaLine σ) (Real.log (p : ℝ)) ((((p : ℝ) ^ (-σ) : ℝ) : ℂ))) ∧
    (∀ lam : ℝ, (∀ p : Nat.Primes, lam ≠ Real.log (p : ℝ)) →
      HasBohrCoeff (primeZetaLine σ) lam 0) ∧
    BohrSpectrum (primeZetaLine σ) = {lam : ℝ | ∃ p : Nat.Primes, lam = Real.log (p : ℝ)} ∧
    LinearIndependent ℚ (fun p : Nat.Primes => (Real.log (p : ℝ) : ℝ)) := by
  refine ⟨bohrAlmostPeriodic_primeZetaLine σ hσ,
    fun p => hasBohrCoeff_primeZetaLine_at_log σ hσ p,
    fun lam hlam => hasBohrCoeff_primeZetaLine_of_not_log σ hσ hlam,
    bohrSpectrum_primeZetaLine σ hσ,
    log_primes_linearIndependent⟩

end KKPrimeZeta

#print axioms KKPrimeZeta.theorem_3_2_part1_full
#print axioms KKPrimeZeta.bohrAlmostPeriodic_primeZetaLine
#print axioms KKPrimeZeta.bohrSpectrum_primeZetaLine
#print axioms KKPrimeZeta.hasBohrCoeff_primeZetaLine_at_log
#print axioms KKPrimeZeta.log_primes_linearIndependent
#print axioms KKPrimeZeta.tendstoUniformly_primeZetaLine
#print axioms KKPrimeZeta.tendsto_meanSquare_primeZetaLine
#print axioms KKPrimeZeta.tendsto_finite_meanSquare
#print axioms KKPrimeZeta.bohrSpectrumMinus_primeZetaLine
#print axioms KKPrimeZeta.log_primes_int_combination_eq
