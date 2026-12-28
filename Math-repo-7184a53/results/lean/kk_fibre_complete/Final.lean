/-
  Final glue entry point for the fibre identity (12.6) and the unconditional
  r = φ amplitude theorem.  Swarm smxv2sf9t, member m2 (direction d3).

  Imports the compiled chain and exposes the headline statements with no
  hypotheses.
-/
import PrimePowers

open Classical
open Filter Real
open scoped Topology goldenRatio
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## The fibre identity (12.6) in its three forms -/

/-- **Unconditional fibre identity (12.6), real form.** -/
theorem fibreIdentity_final : GoldenAmplitude.FibreIdentity :=
  fibreIdentity_unconditional

/-- **Unconditional fibre identity (12.6), integer form** (all `N : ℕ`, including `N = 0`). -/
theorem fibreIdentity_int_final :
    ∀ N : ℕ, (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℤ)
      = GoldenStep5.fibreCount N :=
  GoldenAmplitude.fibreIdentity_iff_int.mp fibreIdentity_unconditional

/-- **Unconditional square-divisor identity**: `Σ_{u | N, N/u square} ρ(u) = Σ_{e | N} χ₅(e)`
for all `N ≥ 1`. -/
theorem squareDivSum_eq_fibreCount_final :
    ∀ N : ℕ, 1 ≤ N → (Fibre.squareDivSum N : ℤ) = GoldenStep5.fibreCount N :=
  squareDivCore_unconditional

/-- **Unconditional `TripleData` count**: the model `TripleData N` of the compiled
`kk_fibre` chain has cardinality `fibreCount N` (as an integer) for `N ≥ 1`. -/
theorem card_tripleData_eq_fibreCount_final (N : ℕ) (hN : 1 ≤ N) :
    (Nat.card (Fibre.TripleData N) : ℤ) = GoldenStep5.fibreCount N := by
  rw [Fibre.card_tripleData_eq N hN]
  exact squareDivCore_unconditional N hN

/-! ## Headline amplitude theorems, no hypotheses -/

/-- **The paper's `a_η(φ)` theorem**, both-signs vs one-sign convention:
`2 · lim_{T→∞} Φ(T)/T = a_η(φ)`. -/
theorem amplitude_phi_Phi_final :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi fibreIdentity_unconditional

/-- The one-sign limit `lim_{T→∞} Φ(T)/T = a_η(φ)/2`. -/
theorem Phi_div_tendsto_aEtaPhi_final :
    Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T) atTop
      (𝓝 (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi fibreIdentity_unconditional

/-- The amplitude theorem with `(riemannZeta 3).re · Lchi5`. -/
theorem amplitude_phi_Phi_re_final :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))) :=
  GoldenAmplitude.amplitude_phi_Phi_re fibreIdentity_unconditional

/-- The orbit sum `Σ_{d ∈ D} N(d)^{-3} = ζ(3) L(3, χ₅)` (Result 8). -/
theorem orbitZ_eq_zetaL_final :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 :=
  GoldenAmplitude.orbitZ_eq_zetaL fibreIdentity_unconditional

/-- Step 4 with explicit `O(1)` bound, paper form. -/
theorem step4_closed_paper_final :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀ :=
  GoldenAmplitude.step4_closed_paper fibreIdentity_unconditional

/-- The literal cone sum `S(k) = ζ(6) + a_η artanh(φ/k) + O(1)`. -/
theorem Ssum_asymptotic_final :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (π ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := GoldenAmplitude.Ssum_asymptotic_zetaL fibreIdentity_unconditional
  refine ⟨C, hC0, fun k hk => ?_⟩
  have hcoef : GoldenAmplitude.aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3)
      = GoldenAmplitude.aEtaPhi := by
    unfold GoldenAmplitude.aEtaPhi GoldenAmplitude.aEtaCoeff
    ring
  rw [hcoef] at hC
  exact hC k hk

/-- **Summary**: all forms of the `r = φ` amplitude theorem, with no hypothesis. -/
theorem amplitude_summary_final :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (π ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary fibreIdentity_unconditional

end FibreGlue

#print axioms FibreGlue.fibreIdentity_final
#print axioms FibreGlue.fibreIdentity_int_final
#print axioms FibreGlue.squareDivSum_eq_fibreCount_final
#print axioms FibreGlue.card_tripleData_eq_fibreCount_final
#print axioms FibreGlue.amplitude_phi_Phi_final
#print axioms FibreGlue.Phi_div_tendsto_aEtaPhi_final
#print axioms FibreGlue.amplitude_phi_Phi_re_final
#print axioms FibreGlue.orbitZ_eq_zetaL_final
#print axioms FibreGlue.step4_closed_paper_final
#print axioms FibreGlue.Ssum_asymptotic_final
#print axioms FibreGlue.amplitude_summary_final
#print axioms GoldenAmplitude.k_eq_phi_coth_Tcoef

#print axioms FibreGlue.primePowerValues_proved
#print axioms FibreGlue.fibreIdentity_unconditional
#print axioms FibreGlue.squareDivCore_unconditional
#print axioms FibreGlue.rho_five
#print axioms FibreGlue.rho_five_pow_zero
#print axioms FibreGlue.squareDivCore_of_primePowerValues
#print axioms FibreGlue.local_eq
#print axioms FibreGlue.squareDivSum_mul_coprime
#print axioms FibreGlue.fibreCount_mul_coprime
#print axioms Fibre.rho_prime_eq
#print axioms Fibre.rho_pow_eq
#print axioms Fibre.rho_two
