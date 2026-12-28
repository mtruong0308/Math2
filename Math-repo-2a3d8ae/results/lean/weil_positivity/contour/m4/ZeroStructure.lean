/-
  Zero structure of Mathlib's `riemannZeta` (Task B support, direction d4).

  Everything here is proved unconditionally from Mathlib (no `sorry`, no new axioms):
  * the trivial zeros are exactly the negative even integers `-2*(n+1)`;
  * `ζ` has no zeros with `Re s ≥ 1`, hence every zero is either trivial or lies in
    the open critical strip `0 < Re s < 1`;
  * the note's `NontrivialZero` predicate (used by the m1 snapshot) is exactly
    `ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`;
  * the zero set is invariant under `ρ ↦ 1 - ρ` (functional equation) and
    `ρ ↦ conj ρ` (conjugation symmetry), hence under the Klein four-group
    `{ρ, 1-ρ, conj ρ, 1-conj ρ}`;
  * under `RiemannHypothesis` every nontrivial zero is `1/2 + i*γ` with
    `γ = ρ.im : ℝ`, and `1 - ρ = conj ρ`, i.e. conjugation pairs `1/2+iγ` and
    `1/2-iγ`;
  * the zeros with `|Im ρ| ≤ T` form a finite set (the note's vertical strip
    truncation `Σ_{|γ| ≤ T}`), proved from compactness of `zerosInBall` plus the
    critical-strip theorem.
-/
import Mathlib

open Complex Real Filter MeasureTheory
open scoped Topology ComplexConjugate

open Classical

namespace ZetaZeroStructure

/-! ## 1. Nontrivial zeros -/

/-- The nontrivial zeros of `ζ`: zeros of `ζ` other than `1` and the trivial zeros
`-2, -4, -6, …`.  This is the zero set summed over in the note
(`kk-weil-explicit-formula.md`, §1 and (4.1)–(4.2)); it matches the definition
`WeilPositivity.NontrivialZero` of the m1 snapshot. -/
def NontrivialZero (ρ : ℂ) : Prop :=
  ρ ∈ riemannZetaZeros ∧ ρ ≠ 1 ∧ ¬ ∃ n : ℕ, ρ = -2 * (n + 1)

lemma NontrivialZero.zeta_eq_zero {ρ : ℂ} (h : NontrivialZero ρ) : riemannZeta ρ = 0 :=
  mem_riemannZetaZeros.mp h.1

lemma NontrivialZero.ne_one {ρ : ℂ} (h : NontrivialZero ρ) : ρ ≠ 1 := h.2.1

lemma NontrivialZero.ne_trivial {ρ : ℂ} (h : NontrivialZero ρ) :
    ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := h.2.2

/-! ## 2. Location of the zeros: trivial zeros and the critical strip -/

/-- If `ζ s = 0` then either `s = -2*(n+1)` is a trivial zero, or `0 < Re s < 1`.
This is the zero-location theorem behind the note's "nontrivial zero" convention. -/
theorem zeta_eq_zero_imp_trivial_or_strip (s : ℂ) (hs : riemannZeta s = 0) :
    (∃ n : ℕ, s = -2 * (n + 1)) ∨ (0 < s.re ∧ s.re < 1) := by
  by_cases hge : 1 ≤ s.re
  · exact absurd hs (riemannZeta_ne_zero_of_one_le_re hge)
  · push Not at hge
    by_cases hpos : 0 < s.re
    · exact Or.inr ⟨hpos, hge⟩
    · push Not at hpos
      left
      -- `s ≠ 0` because `ζ 0 = -1/2 ≠ 0`
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [riemannZeta_zero] at hs
        norm_num at hs
      -- the functional equation with variable `1 - s` (which has `Re ≥ 1`)
      have hnat : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
        intro n h
        have hre : (1 - s).re = (-(n : ℂ)).re := by rw [h]
        have hre' : (-(n : ℂ)).re = -(n : ℝ) := by simp
        simp only [sub_re, one_re] at hre
        linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      have hne1 : (1 - s) ≠ 1 := by
        intro h
        exact hs0 (by linear_combination -h)
      have hfe := riemannZeta_one_sub (s := 1 - s) hnat hne1
      have h1s : (1 : ℂ) - (1 - s) = s := by ring
      rw [h1s] at hfe
      -- ζ(1-s) ≠ 0 since Re(1-s) ≥ 1
      have hzeta1s : riemannZeta (1 - s) ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re
        rw [sub_re, one_re]
        linarith
      have hbase : (2 * (π : ℂ)) ≠ 0 := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        norm_num [hpi]
      have hpow : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
        rw [Complex.cpow_ne_zero_iff]
        exact Or.inl hbase
      have hGamma : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hnat
      have hfac : (2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpow) hGamma
      have hprod :
          ((2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
            * Complex.cos (π * (1 - s) / 2)) * riemannZeta (1 - s) = 0 := by
        rw [← hfe, hs]
      have hcos : Complex.cos (π * (1 - s) / 2) = 0 := by
        rcases mul_eq_zero.mp hprod with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' hfac
          · exact h''
        · exact absurd h' hzeta1s
      -- `cos (π(1-s)/2) = 0` forces `s = -2k` for an integer `k`
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hs_eq : s = -2 * (k : ℂ) := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have h3 : (1 - s) = 2 * (k : ℂ) + 1 := by
          apply mul_left_cancel₀ hpi
          have h := congrArg (fun z : ℂ => 2 * z) hk
          field_simp at h
          rw [h, mul_comm]
        linear_combination -h3
      -- real part sign gives `k ≥ 1`
      have hkre : (s.re) = -2 * (k : ℝ) := by
        rw [hs_eq]
        simp
      have hk_nonneg : 0 ≤ k := by
        have hk_real : (0 : ℝ) ≤ (k : ℝ) := by linarith [hkre, hpos]
        exact_mod_cast hk_real
      have hk_ne : k ≠ 0 := by
        intro h
        apply hs0
        rw [hs_eq, h]
        simp
      have hk_one : 1 ≤ k := by omega
      refine ⟨(k - 1).toNat, ?_⟩
      have hcast : (k : ℂ) = ((k - 1).toNat : ℂ) + 1 := by
        have hk' : k = ((k - 1).toNat : ℤ) + 1 := by omega
        have := congrArg (fun z : ℤ => (z : ℂ)) hk'
        push_cast at this
        exact this
      rw [hs_eq, hcast]

/-- A zero of `ζ` with `Re s ≤ 0` is a trivial zero. -/
theorem zeta_eq_zero_of_re_nonpos {s : ℂ} (hs : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  rcases zeta_eq_zero_imp_trivial_or_strip s hs with h | ⟨h0, _⟩
  · exact h
  · linarith

/-- The trivial zeros, characterized among all zeros: for `Re s ≤ 0`,
`ζ s = 0 ↔ ∃ n, s = -2*(n+1)`. -/
theorem zeta_eq_zero_iff_of_re_nonpos {s : ℂ} (hre : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) := by
  constructor
  · intro h
    exact zeta_eq_zero_of_re_nonpos h hre
  · rintro ⟨n, rfl⟩
    exact riemannZeta_neg_two_mul_nat_add_one n

/-- `ζ` has no zeros in the closed half-plane `Re s ≤ 0` except the trivial ones. -/
theorem riemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hre : s.re ≤ 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : riemannZeta s ≠ 0 := by
  intro h
  exact htriv (zeta_eq_zero_of_re_nonpos h hre)

/-- The trivial zeros are exactly the negative even integers, and no others occur. -/
theorem trivial_zero_iff {s : ℂ} :
    riemannZeta s = 0 ∧ s.re ≤ 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) := by
  constructor
  · rintro ⟨h, hre⟩
    exact zeta_eq_zero_of_re_nonpos h hre
  · rintro ⟨n, rfl⟩
    refine ⟨riemannZeta_neg_two_mul_nat_add_one n, ?_⟩
    have h : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [h]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

/-- **Critical strip**: the note's `NontrivialZero` is exactly the set of zeros of `ζ`
in the open critical strip `0 < Re s < 1`. -/
theorem nontrivialZero_iff {ρ : ℂ} :
    NontrivialZero ρ ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · rintro ⟨hZ, _, htriv⟩
    have hzero : riemannZeta ρ = 0 := mem_riemannZetaZeros.mp hZ
    rcases zeta_eq_zero_imp_trivial_or_strip ρ hzero with ⟨n, hn⟩ | hstrip
    · exact absurd ⟨n, hn⟩ htriv
    · exact ⟨hzero, hstrip.1, hstrip.2⟩
  · rintro ⟨hzero, h0, h1⟩
    refine ⟨mem_riemannZetaZeros.mpr hzero, ?_, ?_⟩
    · intro h
      rw [h] at h1
      simp at h1
    · rintro ⟨n, hn⟩
      rw [hn] at h0
      have h : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [h] at h0
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

theorem NontrivialZero.re_pos {ρ : ℂ} (h : NontrivialZero ρ) : 0 < ρ.re :=
  (nontrivialZero_iff.mp h).2.1

theorem NontrivialZero.re_lt_one {ρ : ℂ} (h : NontrivialZero ρ) : ρ.re < 1 :=
  (nontrivialZero_iff.mp h).2.2

/-! ## 3. Symmetries of the zero set -/

/-- On the critical strip the functional equation of `ζ` is a zero-preserving symmetry
`s ↦ 1 - s` (the prefactor `2 (2π)^{-s} Γ(s) cos(πs/2)` is nonzero there). -/
theorem riemannZeta_one_sub_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  have hnat : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have hre : s.re = (-(n : ℂ)).re := by rw [h]
    have hre' : (-(n : ℂ)).re = -(n : ℝ) := by simp
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have hfe := riemannZeta_one_sub hnat hs1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase : (2 * (π : ℂ)) ≠ 0 := by
    norm_num [hpi]
  have hpow : (2 * (π : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl hbase
  have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hnat
  have hcos : Complex.cos (π * s / 2) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
    have hs_eq : s = 2 * (k : ℂ) + 1 := by
      apply mul_left_cancel₀ hpi
      have h := congrArg (fun z : ℂ => 2 * z) hk
      field_simp at h
      rw [h, mul_comm]
    have hre : s.re = 2 * (k : ℝ) + 1 := by
      rw [hs_eq]; simp
    have hk1 : k < 0 := by
      have : 2 * (k : ℝ) + 1 < 1 := by linarith
      have : (k : ℝ) < 0 := by linarith
      exact_mod_cast this
    have hk2 : 0 ≤ k := by
      by_contra hkneg
      have hk' : k ≤ -1 := by omega
      have hk'' : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
      linarith
    omega
  have hfac : (2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s
      * Complex.cos (π * s / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hGamma) hcos
  constructor
  · intro h
    rw [hfe] at h
    exact (mul_eq_zero.mp h).resolve_left hfac
  · intro h
    rw [hfe, h, mul_zero]

/-- `ρ ↦ 1 - ρ` preserves nontrivial zeros. -/
theorem NontrivialZero.one_sub {ρ : ℂ} (h : NontrivialZero ρ) : NontrivialZero (1 - ρ) := by
  have hz : riemannZeta ρ = 0 := h.zeta_eq_zero
  have h0 := h.re_pos
  have h1 := h.re_lt_one
  refine nontrivialZero_iff.mpr ⟨(riemannZeta_one_sub_eq_zero_iff h0 h1).mpr hz, ?_, ?_⟩
  · rw [sub_re, one_re]; linarith
  · rw [sub_re, one_re]; linarith

/-- `ρ ↦ 1 - ρ` is an involution on the nontrivial zeros. -/
theorem nontrivialZero_one_sub_iff {ρ : ℂ} :
    NontrivialZero (1 - ρ) ↔ NontrivialZero ρ := by
  constructor
  · intro h
    have := h.one_sub
    simpa using this
  · exact NontrivialZero.one_sub

/-- `ρ ↦ conj ρ` preserves nontrivial zeros (conjugation symmetry of `ζ`). -/
theorem NontrivialZero.conj {ρ : ℂ} (h : NontrivialZero ρ) :
    NontrivialZero (starRingEnd ℂ ρ) := by
  have hz : riemannZeta ρ = 0 := h.zeta_eq_zero
  have hcz : riemannZeta (starRingEnd ℂ ρ) = 0 := by
    rw [riemannZeta_conj, hz, map_zero]
  refine nontrivialZero_iff.mpr ⟨hcz, ?_, ?_⟩
  · simpa using h.re_pos
  · simpa using h.re_lt_one

/-- `ρ ↦ conj ρ` is an involution on the nontrivial zeros. -/
theorem nontrivialZero_conj_iff {ρ : ℂ} :
    NontrivialZero (starRingEnd ℂ ρ) ↔ NontrivialZero ρ := by
  constructor
  · intro h
    have := h.conj
    simpa using this
  · exact NontrivialZero.conj

/-- The fourth symmetry: `ρ ↦ 1 - conj ρ` preserves nontrivial zeros. -/
theorem NontrivialZero.one_sub_conj {ρ : ℂ} (h : NontrivialZero ρ) :
    NontrivialZero (1 - starRingEnd ℂ ρ) := by
  have := h.one_sub.conj
  simpa [map_sub, map_one] using this

/-! ## 4. Consequences of the Riemann hypothesis -/

/-- Under RH, every nontrivial zero has real part `1/2`. -/
theorem RiemannHypothesis.re_eq_half_of_nontrivialZero (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) : ρ.re = 1 / 2 :=
  hRH ρ hρ.zeta_eq_zero hρ.ne_trivial hρ.ne_one

/-- Under RH, every nontrivial zero is `1/2 + i γ` with `γ = ρ.im : ℝ`. -/
theorem RiemannHypothesis.eq_half_add_I_im (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) : ρ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by
  have hre := RiemannHypothesis.re_eq_half_of_nontrivialZero hRH hρ
  calc ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
    _ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by rw [hre]; norm_num
    _ = 1 / 2 + Complex.I * (ρ.im : ℂ) := by ring

/-- Under RH, the functional-equation involution `ρ ↦ 1 - ρ` is conjugation:
`1 - ρ = conj ρ`, i.e. the zero `1/2 + i γ` is paired with `1/2 - i γ`. -/
theorem RiemannHypothesis.one_sub_eq_conj (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) : 1 - ρ = starRingEnd ℂ ρ := by
  rw [RiemannHypothesis.eq_half_add_I_im hRH hρ]
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal]
  ring

/-- Under RH, the conjugate of a nontrivial zero is `1 - ρ`. -/
theorem RiemannHypothesis.conj_eq_one_sub (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) : starRingEnd ℂ ρ = 1 - ρ :=
  (RiemannHypothesis.one_sub_eq_conj hRH hρ).symm

/-- A nontrivial zero fixed by conjugation is the real zero `ρ = 1/2`. -/
theorem RiemannHypothesis.eq_half_of_conj_eq (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) (hfix : starRingEnd ℂ ρ = ρ) : ρ = 1 / 2 := by
  have him : ρ.im = 0 := Complex.conj_eq_iff_im.mp hfix
  have hre := RiemannHypothesis.re_eq_half_of_nontrivialZero hRH hρ
  apply Complex.ext
  · simpa using hre
  · simpa using him

/-- Under RH, zeros with vanishing imaginary part are exactly the possible zero at `1/2`. -/
theorem RiemannHypothesis.eq_half_of_im_eq_zero (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) (him : ρ.im = 0) : ρ = 1 / 2 :=
  RiemannHypothesis.eq_half_of_conj_eq hRH hρ (Complex.conj_eq_iff_im.mpr him)

/-- Equivalent form of Mathlib's `RiemannHypothesis` in terms of the note's zero split:
every zero of `ζ` is either trivial (`-2(n+1)`) or has real part `1/2`. -/
theorem riemannHypothesis_iff :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → (∃ n : ℕ, s = -2 * (n + 1)) ∨ s.re = 1 / 2 := by
  constructor
  · intro hRH s hs
    rcases zeta_eq_zero_imp_trivial_or_strip s hs with h | ⟨h0, h1⟩
    · exact Or.inl h
    · refine Or.inr ?_
      have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
        rintro ⟨n, rfl⟩
        simp at h0
        linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      have hs1 : s ≠ 1 := by
        intro h; rw [h] at h1; simp at h1
      exact hRH s hs htriv hs1
  · intro h s hs htriv hs1
    rcases h s hs with h' | h'
    · exact absurd h' htriv
    · exact h'

/-- Restatement of `riemannHypothesis_iff` using `NontrivialZero`. -/
theorem riemannHypothesis_iff_nontrivialZero :
    RiemannHypothesis ↔ ∀ ρ : ℂ, NontrivialZero ρ → ρ.re = 1 / 2 := by
  rw [riemannHypothesis_iff]
  constructor
  · intro h ρ hρ
    rcases h ρ hρ.zeta_eq_zero with h' | h'
    · exact absurd h' hρ.ne_trivial
    · exact h'
  · intro h s hs
    by_cases htriv : ∃ n : ℕ, s = -2 * (n + 1)
    · exact Or.inl htriv
    · right
      have hs1 : s ≠ 1 := by
        intro h1
        rw [h1] at hs
        exact riemannZeta_one_ne_zero hs
      exact h s ⟨mem_riemannZetaZeros.mpr hs, hs1, htriv⟩

/-! ## 5. Strip truncation: finiteness of the zeros with `|Im ρ| ≤ T` -/

/-- The zeros of `ζ` in the closed disc of radius `T`, a finite set by compactness. -/
noncomputable def zerosInBall (T : ℝ) : Finset ℂ :=
  ((isCompact_closedBall (0 : ℂ) T).inter_riemannZetaZeros_finite).toFinset

lemma mem_zerosInBall {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosInBall T ↔ ρ ∈ Metric.closedBall (0 : ℂ) T ∧ riemannZeta ρ = 0 := by
  simp only [zerosInBall, Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_riemannZetaZeros]

/-- The note's vertical strip truncation `|Im ρ| ≤ T` of the zero sum: the
nontrivial zeros with `|γ| ≤ T`.  This is a finite set because, by the critical-strip
theorem, every such zero lies in the closed ball of radius `max T 0 + 1`. -/
noncomputable def zerosInStrip (T : ℝ) : Finset ℂ :=
  (zerosInBall (max T 0 + 1)).filter (fun ρ => NontrivialZero ρ ∧ |ρ.im| ≤ T)

lemma mem_zerosInStrip {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosInStrip T ↔ NontrivialZero ρ ∧ |ρ.im| ≤ T := by
  simp only [zerosInStrip, Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hnt, him⟩
    refine ⟨?_, hnt, him⟩
    rw [mem_zerosInBall]
    refine ⟨?_, hnt.zeta_eq_zero⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre0 := hnt.re_pos
    have hre1 := hnt.re_lt_one
    have hre_abs : |ρ.re| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have him_abs : |ρ.im| ≤ max T 0 := le_trans him (le_max_left T 0)
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
      _ ≤ 1 + max T 0 := add_le_add hre_abs him_abs
      _ = max T 0 + 1 := by ring

/-- The set of nontrivial zeros with `|Im ρ| ≤ T` is finite (note §1: the symmetric
ordering `lim_{T→∞} Σ_{|γ| ≤ T}` has finite partial sums). -/
theorem finite_nontrivialZeros_im_le (T : ℝ) :
    Set.Finite {ρ : ℂ | NontrivialZero ρ ∧ |ρ.im| ≤ T} := by
  have h : (↑(zerosInStrip T) : Set ℂ) = {ρ : ℂ | NontrivialZero ρ ∧ |ρ.im| ≤ T} := by
    ext ρ
    simp [mem_zerosInStrip]
  rw [← h]
  exact (zerosInStrip T).finite_toSet

/-- Under RH, the nontrivial zeros are exactly the points `1/2 + i γ` (`γ : ℝ`) at
which `ζ` vanishes. -/
theorem RiemannHypothesis.nontrivialZero_iff_exists (hRH : RiemannHypothesis) (ρ : ℂ) :
    NontrivialZero ρ ↔
      ∃ γ : ℝ, ρ = 1 / 2 + Complex.I * (γ : ℂ) ∧
        riemannZeta (1 / 2 + Complex.I * (γ : ℂ)) = 0 := by
  constructor
  · intro hρ
    refine ⟨ρ.im, RiemannHypothesis.eq_half_add_I_im hRH hρ, ?_⟩
    rw [← RiemannHypothesis.eq_half_add_I_im hRH hρ]
    exact hρ.zeta_eq_zero
  · rintro ⟨γ, rfl, hzero⟩
    have hre : (1 / 2 + Complex.I * (γ : ℂ)).re = 1 / 2 := by simp
    refine nontrivialZero_iff.mpr ⟨hzero, ?_, ?_⟩
    · rw [hre]; norm_num
    · rw [hre]; norm_num

/-- Under RH, a nontrivial zero distinct from `1/2` is not fixed by conjugation, i.e.
`1/2 + i γ` with `γ ≠ 0` pairs with the distinct zero `1/2 - i γ = 1 - ρ`. -/
theorem RiemannHypothesis.conj_ne_self_of_ne_half (hRH : RiemannHypothesis)
    {ρ : ℂ} (hρ : NontrivialZero ρ) (h : ρ ≠ 1 / 2) : starRingEnd ℂ ρ ≠ ρ := by
  intro hfix
  exact h (RiemannHypothesis.eq_half_of_conj_eq hRH hρ hfix)

/-- The strip truncation `|Im ρ| ≤ T` is invariant under conjugation:
`ρ` and `conj ρ` enter or leave the strip together. -/
theorem mem_zerosInStrip_conj_iff {T : ℝ} {ρ : ℂ} :
    starRingEnd ℂ ρ ∈ zerosInStrip T ↔ ρ ∈ zerosInStrip T := by
  simp only [mem_zerosInStrip, nontrivialZero_conj_iff]
  have him : (starRingEnd ℂ ρ).im = -ρ.im := by simp
  rw [him, abs_neg]

/-- Under RH, the modulus of a nontrivial zero is `√(1/4 + γ²)` with `γ = ρ.im`. -/
theorem RiemannHypothesis.norm_sq_eq (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : NontrivialZero ρ) : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre := RiemannHypothesis.re_eq_half_of_nontrivialZero hRH hρ
  rw [hre]
  ring

/-- Under RH, the ball truncation `|ρ| ≤ T` of the m1 snapshot and the note's strip
truncation `|γ| ≤ √(T² - 1/4)` select exactly the same nontrivial zeros
(for `T ≥ 1/2`).  This reconciles audit caveat (ii) under RH. -/
theorem RiemannHypothesis.mem_zerosInBall_iff (hRH : RiemannHypothesis) {T : ℝ}
    (hT : 1 / 2 ≤ T) {ρ : ℂ} :
    ρ ∈ zerosInBall T ∧ NontrivialZero ρ ↔
      NontrivialZero ρ ∧ |ρ.im| ≤ Real.sqrt (T ^ 2 - 1 / 4) := by
  constructor
  · rintro ⟨hball, hnt⟩
    refine ⟨hnt, ?_⟩
    rw [mem_zerosInBall, Metric.mem_closedBall, dist_zero_right] at hball
    have hnorm : ‖ρ‖ ≤ T := hball.1
    have hsq : ρ.im ^ 2 ≤ T ^ 2 - 1 / 4 := by
      have h2 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := RiemannHypothesis.norm_sq_eq hRH hnt
      have h3 : ‖ρ‖ ^ 2 ≤ T ^ 2 := by
        nlinarith [norm_nonneg ρ, hT, hnorm]
      linarith
    exact Real.abs_le_sqrt hsq
  · rintro ⟨hnt, him⟩
    refine ⟨?_, hnt⟩
    rw [mem_zerosInBall]
    refine ⟨?_, hnt.zeta_eq_zero⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hT0 : 0 ≤ T := by linarith
    have hsq_le : ρ.im ^ 2 ≤ T ^ 2 - 1 / 4 := by
      have h2 : |ρ.im| ^ 2 ≤ (Real.sqrt (T ^ 2 - 1 / 4)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) him 2
      rwa [sq_abs, Real.sq_sqrt (by nlinarith)] at h2
    have h2 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := RiemannHypothesis.norm_sq_eq hRH hnt
    have hnorm_sq : ‖ρ‖ ^ 2 ≤ T ^ 2 := by linarith
    nlinarith [norm_nonneg ρ, hT0]

/-- Under RH, the ball-truncated zero Finset of the m1 snapshot equals the strip
truncation `zerosInStrip (√(T² - 1/4))` for `T ≥ 1/2`. -/
theorem RiemannHypothesis.zerosInBall_filter_eq_zerosInStrip (hRH : RiemannHypothesis)
    {T : ℝ} (hT : 1 / 2 ≤ T) :
    (zerosInBall T).filter (fun ρ => NontrivialZero ρ) =
      zerosInStrip (Real.sqrt (T ^ 2 - 1 / 4)) := by
  ext ρ
  simp only [Finset.mem_filter, mem_zerosInStrip]
  exact RiemannHypothesis.mem_zerosInBall_iff hRH hT

/-- Under RH, a nontrivial zero is fixed by conjugation iff it is `1/2` (the `γ = 0`
term, which enters the zero sum once rather than twice). -/
theorem RiemannHypothesis.conj_eq_self_iff (hRH : RiemannHypothesis) {ρ : ℂ}
    (hρ : NontrivialZero ρ) : starRingEnd ℂ ρ = ρ ↔ ρ = 1 / 2 := by
  constructor
  · exact RiemannHypothesis.eq_half_of_conj_eq hRH hρ
  · rintro rfl
    simp only [map_div₀, map_one, map_ofNat]

/-- Under RH, for `T < 1/2` the ball truncation contains no nontrivial zeros (all
nontrivial zeros have `|ρ| ≥ 1/2`). -/
theorem RiemannHypothesis.zerosInBall_filter_eq_empty (hRH : RiemannHypothesis) {T : ℝ}
    (hT : T < 1 / 2) :
    (zerosInBall T).filter (fun ρ => NontrivialZero ρ) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  obtain ⟨hball, hnt⟩ := hρ
  rw [mem_zerosInBall, Metric.mem_closedBall, dist_zero_right] at hball
  have hsq := RiemannHypothesis.norm_sq_eq hRH hnt
  have hge : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
    nlinarith [sq_nonneg ρ.im, norm_nonneg ρ, hsq]
  linarith [hball.1]

end ZetaZeroStructure

/-! ## Axiom audit -/

set_option pp.fullNames true
#print axioms ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip
#print axioms ZetaZeroStructure.zeta_eq_zero_of_re_nonpos
#print axioms ZetaZeroStructure.zeta_eq_zero_iff_of_re_nonpos
#print axioms ZetaZeroStructure.riemannZeta_ne_zero_of_re_nonpos
#print axioms ZetaZeroStructure.trivial_zero_iff
#print axioms ZetaZeroStructure.nontrivialZero_iff
#print axioms ZetaZeroStructure.NontrivialZero.re_pos
#print axioms ZetaZeroStructure.NontrivialZero.re_lt_one
#print axioms ZetaZeroStructure.riemannZeta_one_sub_eq_zero_iff
#print axioms ZetaZeroStructure.NontrivialZero.one_sub
#print axioms ZetaZeroStructure.nontrivialZero_one_sub_iff
#print axioms ZetaZeroStructure.NontrivialZero.conj
#print axioms ZetaZeroStructure.nontrivialZero_conj_iff
#print axioms ZetaZeroStructure.NontrivialZero.one_sub_conj
#print axioms ZetaZeroStructure.RiemannHypothesis.re_eq_half_of_nontrivialZero
#print axioms ZetaZeroStructure.RiemannHypothesis.eq_half_add_I_im
#print axioms ZetaZeroStructure.RiemannHypothesis.one_sub_eq_conj
#print axioms ZetaZeroStructure.RiemannHypothesis.conj_eq_one_sub
#print axioms ZetaZeroStructure.RiemannHypothesis.eq_half_of_conj_eq
#print axioms ZetaZeroStructure.RiemannHypothesis.eq_half_of_im_eq_zero
#print axioms ZetaZeroStructure.riemannHypothesis_iff
#print axioms ZetaZeroStructure.riemannHypothesis_iff_nontrivialZero
#print axioms ZetaZeroStructure.mem_zerosInBall
#print axioms ZetaZeroStructure.mem_zerosInStrip
#print axioms ZetaZeroStructure.finite_nontrivialZeros_im_le
#print axioms ZetaZeroStructure.RiemannHypothesis.nontrivialZero_iff_exists
#print axioms ZetaZeroStructure.RiemannHypothesis.conj_ne_self_of_ne_half
#print axioms ZetaZeroStructure.mem_zerosInStrip_conj_iff
#print axioms ZetaZeroStructure.RiemannHypothesis.norm_sq_eq
#print axioms ZetaZeroStructure.RiemannHypothesis.mem_zerosInBall_iff
#print axioms ZetaZeroStructure.RiemannHypothesis.zerosInBall_filter_eq_zerosInStrip
#print axioms ZetaZeroStructure.RiemannHypothesis.conj_eq_self_iff
#print axioms ZetaZeroStructure.RiemannHypothesis.zerosInBall_filter_eq_empty
