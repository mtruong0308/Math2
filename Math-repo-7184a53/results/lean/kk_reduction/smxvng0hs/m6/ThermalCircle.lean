import Mathlib

/-!
# Thermal circle, Stefan–Boltzmann and thermal–spatial symmetry (paper §2.3, Thm 2.9; note Thm 3.3)

We define the Casimir coefficient
`C_D = −Γ(D/2) ζ(D) / π^{D/2}`
(with `ζ` the real part of Mathlib's complex `riemannZeta`) and the free-energy and
`log Z` densities on `ℝ^{D−1} × S¹_β`.  We prove:
* `F/V_{D−1} = C_D T^D` with `T = 1/β` (Stefan–Boltzmann);
* `log Z / V_{D−1} = Γ(D/2) ζ(D) / π^{D/2} · T^{D−1}`;
* the thermodynamic relation `log Z/V = −β F/V`;
* the two-circle one-loop effective action `Γ(β,L)` (Poisson-resummed form) is symmetric
  in `β` and `L`, hence `β F(β,L) = L F(L,β)` for `F = Γ/β`.
-/

open Real

namespace KK

noncomputable section

/-- The real Riemann zeta function on the real axis, as the real part of Mathlib's
complex `riemannZeta`. -/
noncomputable def realZeta (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

/-- The Casimir coefficient `C_D = −Γ(D/2) ζ(D) / π^{D/2}` (Theorem 2.8). -/
noncomputable def casimirCoeff (D : ℝ) : ℝ :=
  -Real.Gamma (D / 2) * realZeta D / Real.pi ^ (D / 2)

/-- Free-energy density `F / V_{D−1}` on the thermal circle of circumference `β`. -/
noncomputable def thermalFreeEnergyDensity (D β : ℝ) : ℝ :=
  casimirCoeff D * (1 / β) ^ D

/-- `log Z / V_{D−1}` on the thermal circle at temperature `T`. -/
noncomputable def thermalLogZOverV (D T : ℝ) : ℝ :=
  Real.Gamma (D / 2) * realZeta D / Real.pi ^ (D / 2) * T ^ (D - 1)

/-- Theorem 2.9: Stefan–Boltzmann law `F/V_{D−1} = C_D T^D` with `T = 1/β`. -/
theorem thermal_freeEnergy (D T : ℝ) (hT : 0 < T) :
    thermalFreeEnergyDensity D (1 / T) = casimirCoeff D * T ^ D := by
  unfold thermalFreeEnergyDensity
  field_simp [hT.ne']

/-- Theorem 2.9: `log Z / V_{D−1} = Γ(D/2) ζ(D) / π^{D/2} · T^{D−1}`. -/
theorem thermal_logZ (D T : ℝ) (hT : 0 < T) :
    thermalLogZOverV D T = -(1 / T) * thermalFreeEnergyDensity D (1 / T) := by
  unfold thermalLogZOverV thermalFreeEnergyDensity casimirCoeff
  field_simp [hT.ne']
  have hpow : T ^ (D - 1) * T = T ^ D := by
    have h := (Real.rpow_add hT (D - 1) 1).symm
    rw [Real.rpow_one] at h
    rw [show (D - 1) + 1 = D by ring] at h
    exact h
  linear_combination (Real.Gamma (D / 2) * realZeta D) * hpow

/-- The Poisson-resummed two-circle Epstein sum over nonzero winding pairs. -/
noncomputable def epstein2 (D β L : ℝ) : ℝ :=
  ∑' w : ℤ × ℤ,
    if w = (0, 0) then 0
    else (((w.1 : ℝ) ^ 2 * β ^ 2 + (w.2 : ℝ) ^ 2 * L ^ 2) ^ (-(D / 2)))

/-- Permutation symmetry of the two-circle Epstein sum in `β ↔ L`. -/
theorem epstein2_swap (D β L : ℝ) : epstein2 D L β = epstein2 D β L := by
  unfold epstein2
  let f : ℤ × ℤ → ℝ := fun w =>
    if w = (0, 0) then 0
    else (((w.1 : ℝ) ^ 2 * β ^ 2 + (w.2 : ℝ) ^ 2 * L ^ 2) ^ (-(D / 2)))
  have hfun : (fun c : ℤ × ℤ => f (Equiv.prodComm ℤ ℤ c)) =
      (fun w : ℤ × ℤ => if w = (0, 0) then 0
        else (((w.1 : ℝ) ^ 2 * L ^ 2 + (w.2 : ℝ) ^ 2 * β ^ 2) ^ (-(D / 2)))) := by
    funext c
    rcases c with ⟨m, n⟩
    simp only [f, Equiv.prodComm_apply, Prod.swap_prod_mk]
    by_cases hm : m = 0 <;> by_cases hn : n = 0
    · simp [hm, hn]
    · simp [hm, hn]
    · simp [hm, hn]
    · simp [hm, hn]
      rw [add_comm]
  rw [← hfun]
  exact Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) f

/-- One-loop effective action per volume `V_{D−2}` on `ℝ^{D−2} × S¹_β × S¹_L`,
in the Poisson-resummed representation. -/
noncomputable def twoCircleGamma (D β L : ℝ) : ℝ :=
  (1 / 2) * β * L * Real.pi ^ (-(D / 2)) * Real.Gamma (D / 2) * epstein2 D β L

/-- Free energy per volume `V_{D−2}`, `F = Γ/β`. -/
noncomputable def twoCircleFreeEnergy (D β L : ℝ) : ℝ :=
  twoCircleGamma D β L / β

lemma twoCircleGamma_swap (D β L : ℝ) : twoCircleGamma D L β = twoCircleGamma D β L := by
  unfold twoCircleGamma
  rw [epstein2_swap]
  ring

/-- Theorem 2.9: thermal–spatial symmetry `β F(β,L) = L F(L,β)`. -/
theorem thermal_spatial_symmetry (D β L : ℝ) (hβ : β ≠ 0) (hL : L ≠ 0) :
    β * twoCircleFreeEnergy D β L = L * twoCircleFreeEnergy D L β := by
  unfold twoCircleFreeEnergy
  rw [mul_div_cancel₀ _ hβ, mul_div_cancel₀ _ hL, twoCircleGamma_swap]

end

end KK
