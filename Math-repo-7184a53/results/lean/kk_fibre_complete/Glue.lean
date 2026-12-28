/-
  Glue layer for the fibre identity (12.6):  swarm smxv2sf9t, member m2 (direction d3).

  This file does *not* reprove the prime-power evaluation of `Fibre.rho`.
  It isolates the arithmetic core as an explicit proposition (`SquareDivCore`),
  proves that it is equivalent to `GoldenAmplitude.FibreIdentity` (using the
  already compiled `Fibre.card_tripleData_eq`), checks the `N = 0` case, and
  derives the unconditional headline theorems from the core.
-/
import AmplitudePhi
import Arith

open Classical

open Filter Real

namespace FibreGlue

open Fibre GoldenStep5 GoldenAmplitude

/-- The arithmetic core: the square-divisor sum `Σ_{u | N, N/u square} ρ(u)` of the
compiled `kk_fibre` chain equals the divisor sum `Σ_{e | N} χ₅(e)` of `step5_chi5`. -/
def SquareDivCore : Prop :=
  ∀ N : ℕ, 1 ≤ N → (Fibre.squareDivSum N : ℤ) = GoldenStep5.fibreCount N

/-- The same core with the left side written as the cardinality of the fibre
`{d : Fund d ∧ Nform d = N}` (definitionally the `Fibre` object and the
`GoldenAmplitude` object agree). -/
def FibreCore : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} : ℤ)
      = GoldenStep5.fibreCount N

/-- The compiled bijection `fibreEquivTriple` composed with `tripleEquivData` and
`card_tripleData_eq` identifies the fibre cardinality with `squareDivSum`. -/
theorem card_fibre_eq_squareDivSum (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)}
      = Fibre.squareDivSum N := by
  rw [Nat.card_congr (Fibre.fibreEquivTriple N)]
  rw [Nat.card_congr (Fibre.tripleEquivData N)]
  exact Fibre.card_tripleData_eq N hN

/-- `squareDivSum` and the fibre cardinality agree for `N ≥ 1`. -/
theorem core_iff_fibreCore : SquareDivCore ↔ FibreCore := by
  constructor
  · intro h N hN
    have h1 := card_fibre_eq_squareDivSum N hN
    have h2 := h N hN
    rw [h1]
    exact h2
  · intro h N hN
    have h1 := card_fibre_eq_squareDivSum N hN
    have h2 := h N hN
    rw [← h1]
    exact h2

/-- `GoldenStep5.fibreCount 0 = 0`. -/
theorem fibreCount_zero : GoldenStep5.fibreCount 0 = 0 := by
  simp [GoldenStep5.fibreCount]

/-- There is no fundamental pair of norm `0`. -/
theorem card_fibre_zero :
    Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧ GoldenAmplitude.Nform d = (0 : ℤ)} = 0 := by
  haveI : IsEmpty {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧ GoldenAmplitude.Nform d = (0 : ℤ)} :=
    ⟨fun d => by
      have h := GoldenStep5.Fund.one_le_Nform (d := d.1) d.2.1
      have h2 : GoldenStep5.Nform d.1 = 0 := d.2.2
      omega⟩
  simp

/-- The `N = 0` instance of `GoldenAmplitude.FibreIdentity`. -/
theorem fibreIdentity_zero :
    (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
      GoldenAmplitude.Nform d = ((0 : ℕ) : ℤ)} : ℝ)
      = GoldenStep5.fibreCountR 0 := by
  have h0 : ((0 : ℕ) : ℤ) = (0 : ℤ) := by norm_num
  rw [h0, card_fibre_zero]
  simp [GoldenStep5.fibreCountR, fibreCount_zero]

/-- The real fibre identity follows from the integer core, including `N = 0`. -/
theorem fibreIdentity_of_core (h : SquareDivCore) : GoldenAmplitude.FibreIdentity := by
  intro N
  by_cases hN : 1 ≤ N
  · have hcard := card_fibre_eq_squareDivSum N hN
    have hZ := h N hN
    have hZ' : (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℤ) = GoldenStep5.fibreCount N := by
      have e : (Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
          GoldenAmplitude.Nform d = (N : ℤ)} : ℕ)
          = Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} := rfl
      rw [e, hcard]
      exact hZ
    have h2 : ((Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℕ) : ℝ) = (GoldenStep5.fibreCount N : ℝ) := by
      exact_mod_cast hZ'
    simpa [GoldenStep5.fibreCountR] using h2
  · have hN0 : N = 0 := by omega
    subst hN0
    exact fibreIdentity_zero

/-- Conversely the real fibre identity gives the integer core. -/
theorem core_of_fibreIdentity (h : GoldenAmplitude.FibreIdentity) : SquareDivCore := by
  intro N hN
  have hN' := h N
  have hcard := card_fibre_eq_squareDivSum N hN
  have h2 : ((Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧
      PhiOrbit.Nform d = (N : ℤ)} : ℕ) : ℝ) = (GoldenStep5.fibreCount N : ℝ) := by
    have e : ((Nat.card {d : ℤ × ℤ // GoldenAmplitude.Fund d ∧
        GoldenAmplitude.Nform d = (N : ℤ)} : ℕ) : ℝ)
        = ((Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧
          PhiOrbit.Nform d = (N : ℤ)} : ℕ) : ℝ) := rfl
    rw [← e]
    simpa [GoldenStep5.fibreCountR] using hN'
  have hZ : (Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧
      PhiOrbit.Nform d = (N : ℤ)} : ℤ) = GoldenStep5.fibreCount N := by
    exact_mod_cast h2
  rw [← hcard]
  exact hZ

/-- The arithmetic core is equivalent to `GoldenAmplitude.FibreIdentity`. -/
theorem core_iff_fibreIdentity :
    SquareDivCore ↔ GoldenAmplitude.FibreIdentity :=
  ⟨fibreIdentity_of_core, core_of_fibreIdentity⟩

/-! ### Unconditional headline statements, conditional only on `SquareDivCore` -/

theorem amplitude_phi_Phi_of_core (h : SquareDivCore) :
    Filter.Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T))
      Filter.atTop (nhds GoldenAmplitude.aEtaPhi) :=
  GoldenAmplitude.amplitude_phi_Phi (fibreIdentity_of_core h)

theorem Phi_div_tendsto_aEtaPhi_of_core (h : SquareDivCore) :
    Filter.Tendsto (fun T : ℝ => GoldenAmplitude.Phi T / T)
      Filter.atTop (nhds (GoldenAmplitude.aEtaPhi / 2)) :=
  GoldenAmplitude.Phi_div_tendsto_aEtaPhi (fibreIdentity_of_core h)

open scoped goldenRatio Topology

theorem amplitude_summary_of_core (h : SquareDivCore) :
    GoldenAmplitude.orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |GoldenAmplitude.chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (GoldenAmplitude.Phi T / T)) atTop (𝓝 GoldenAmplitude.aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |GoldenAmplitude.Ssum k - (π ^ 6 / 945 + GoldenAmplitude.aEtaPhi *
        GoldenAmplitude.Tcoef k)| ≤ C) :=
  GoldenAmplitude.amplitude_summary (fibreIdentity_of_core h)

end FibreGlue
