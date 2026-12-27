import T8

open PhiOrbit Filter
open scoped Topology goldenRatio

namespace FibreLocal

/-- **The fibre identity (12.6) of the paper, unconditional**:
`#{d ∈ D : N(d) = N} = Σ_{e | N} χ₅(e)` for every `N : ℕ`. -/
theorem fibreIdentity : GoldenAmplitude.FibreIdentity := by
  rw [GoldenAmplitude.fibreIdentity_iff_int]
  intro N
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [fibreCount_zero]
    have h0 : Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = ((0 : ℕ) : ℤ)} = 0 := card_fibre_zero
    rw [h0]
    simp
  · exact_mod_cast card_fibre_eq_fibreCount N hN

/-- **The headline theorem** (`kk-phi-lean.md` §4; `kk-rphi-cone-sums.md` Theorem 5 at
`r = φ`), with **no hypothesis**: `2 Φ(T)/T → a_η(φ)`. -/
theorem amplitude_phi_Phi_unconditional :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi fibreIdentity

theorem Phi_div_tendsto_aEtaPhi_unconditional :
    Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T) atTop
      (𝓝 (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi fibreIdentity

theorem amplitude_phi_Phi_re_unconditional :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))) :=
  GoldenAmplitude.amplitude_phi_Phi_re fibreIdentity

theorem orbitZ_eq_zetaL_unconditional :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 :=
  GoldenAmplitude.orbitZ_eq_zetaL fibreIdentity

theorem orbitZ_eq_re_unconditional :
    GoldenAmplitude.orbitZ = (riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5 :=
  GoldenAmplitude.orbitZ_eq_re fibreIdentity

theorem step4_closed_paper_unconditional :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) *
          (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀ :=
  GoldenAmplitude.step4_closed_paper fibreIdentity

theorem Ssum_asymptotic_zetaL_unconditional :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (Real.pi ^ 6 / 945 +
        GoldenAmplitude.aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) *
          GoldenAmplitude.Tcoef k)| ≤ C :=
  GoldenAmplitude.Ssum_asymptotic_zetaL fibreIdentity

/-- **Summary**: every form of the `r = φ` amplitude theorem proved in
`AmplitudePhi.lean`, now with no hypothesis. -/
theorem amplitude_summary_unconditional :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) *
          (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (Real.pi ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary fibreIdentity

#print axioms fibreIdentity
#print axioms amplitude_phi_Phi_unconditional
#print axioms Phi_div_tendsto_aEtaPhi_unconditional
#print axioms amplitude_phi_Phi_re_unconditional
#print axioms orbitZ_eq_zetaL_unconditional
#print axioms orbitZ_eq_re_unconditional
#print axioms step4_closed_paper_unconditional
#print axioms Ssum_asymptotic_zetaL_unconditional
#print axioms amplitude_summary_unconditional

end FibreLocal
