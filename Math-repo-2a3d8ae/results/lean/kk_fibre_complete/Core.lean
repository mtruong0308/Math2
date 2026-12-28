import Local

open Classical
open Filter Real
open scoped Topology
namespace FibreGlue
open Fibre GoldenStep5 GoldenAmplitude

/-! ## 5. From local values to the global identity -/

/-- `squareDivSum` packaged as an arithmetic function `ℕ → ℤ`. -/
noncomputable def fSD : ArithmeticFunction ℤ :=
  ⟨fun n => (Fibre.squareDivSum n : ℤ), by
    simp [Fibre.squareDivSum]⟩

/-- `fibreCount` packaged as an arithmetic function `ℕ → ℤ`. -/
def fFC : ArithmeticFunction ℤ :=
  ⟨fun n => GoldenStep5.fibreCount n, by
    simp [GoldenStep5.fibreCount]⟩

theorem fSD_apply (n : ℕ) : fSD n = (Fibre.squareDivSum n : ℤ) := rfl

theorem fFC_apply (n : ℕ) : fFC n = GoldenStep5.fibreCount n := rfl

theorem fSD_isMultiplicative : fSD.IsMultiplicative := by
  constructor
  · change (Fibre.squareDivSum 1 : ℤ) = 1
    rw [squareDivSum_one]
    norm_num
  · intro m n hcop
    change (Fibre.squareDivSum (m * n) : ℤ)
      = (Fibre.squareDivSum m : ℤ) * (Fibre.squareDivSum n : ℤ)
    rw [squareDivSum_mul_coprime hcop]
    push_cast
    ring

theorem fFC_isMultiplicative : fFC.IsMultiplicative := by
  constructor
  · change GoldenStep5.fibreCount 1 = 1
    exact GoldenStep5.fibreCount_one
  · intro m n hcop
    change GoldenStep5.fibreCount (m * n)
      = GoldenStep5.fibreCount m * GoldenStep5.fibreCount n
    exact fibreCount_mul_coprime hcop

/-- Local prime-power values as stated in the task: `(1a)-(1d)`. -/
def PrimePowerValues : Prop :=
  (∀ a : ℕ, 1 ≤ a → Fibre.rho (2 ^ a) = 0) ∧
  Fibre.rho 5 = 1 ∧
  (∀ a : ℕ, 2 ≤ a → Fibre.rho (5 ^ a) = 0) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
      (Fibre.rho p : ℤ) = 1 + GoldenStep5.chi5 p) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ∀ a : ℕ, 1 ≤ a →
      Fibre.rho (p ^ a) = Fibre.rho p)

theorem localValues_of_primePowerValues (h : PrimePowerValues) : LocalValues := by
  rcases h with ⟨h2a, h5, h5a, hpr, hstab⟩
  refine ⟨h2a, h5, h5a, ?_, ?_⟩
  · intro p hp hp2 hp5 hchi a ha
    have h1 : (Fibre.rho p : ℤ) = 2 := by
      rw [hpr p hp hp2 hp5, hchi]
      norm_num
    have hrp : Fibre.rho p = 2 := by exact_mod_cast h1
    rw [hstab p hp hp2 hp5 a ha, hrp]
  · intro p hp hp2 hp5 hchi a ha
    have h1 : (Fibre.rho p : ℤ) = 0 := by
      rw [hpr p hp hp2 hp5, hchi]
      norm_num
    have hrp : Fibre.rho p = 0 := by exact_mod_cast h1
    rw [hstab p hp hp2 hp5 a ha, hrp]

theorem squareDivCore_of_localValues (hv : LocalValues) : SquareDivCore := by
  have heq : fSD = fFC := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      fSD fSD_isMultiplicative fFC fFC_isMultiplicative).mpr
    intro p i hp
    exact local_eq hv hp i
  intro N hN
  have hpt : fSD N = fFC N := by
    rw [heq]
  simpa [fSD_apply, fFC_apply] using hpt

theorem squareDivCore_of_primePowerValues (h : PrimePowerValues) : SquareDivCore :=
  squareDivCore_of_localValues (localValues_of_primePowerValues h)

/-- The fibre identity (12.6) from the local prime-power values. -/
theorem fibreIdentity_of_primePowerValues (h : PrimePowerValues) :
    GoldenAmplitude.FibreIdentity :=
  fibreIdentity_of_core (squareDivCore_of_primePowerValues h)

/-! ### Headline corollaries with no `hcard` hypothesis, modulo `PrimePowerValues` -/

theorem amplitude_phi_Phi_unconditional (h : PrimePowerValues) :
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi (fibreIdentity_of_primePowerValues h)

theorem Phi_div_tendsto_aEtaPhi_unconditional (h : PrimePowerValues) :
    Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T) atTop
      (𝓝 (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi (fibreIdentity_of_primePowerValues h)

theorem amplitude_summary_unconditional (h : PrimePowerValues) :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log Real.goldenRatio) *
        (5 * Real.sqrt 5 / (8 * Real.goldenRatio ^ 3) *
          (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop
      (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, Real.goldenRatio < k →
      |GoldenAmplitude.Ssum k - (Real.pi ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary (fibreIdentity_of_primePowerValues h)

end FibreGlue
