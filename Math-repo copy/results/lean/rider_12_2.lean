/-
  Corollary 12.2 of `results/tex/rapidity.tex` — the sharp form of the bound on
  `E_m = e^{2 η_m}`.

  Theorem 12.1 (`thm:Efib`, already machine-checked) gives, at even `k = 2m`,
      E_m = 2 φ^{2m+1} F_{2m} + 1 .
  Corollary 12.2 reads off the consequences

      E_m ≥ 1, with equality exactly at m = 0;
      η_m ≥ 0, and η_m > 0 for m ≥ 1,

  where `η_m = (1/2) log E_m`.  The existing file `results/lean/phi_rapidity.lean`
  proves only `0 < E_m` (`E_pos`); this file proves the sharp statements.

  Everything here is a direct consequence of `Nat.fib_pos` and `Nat.fib_eq_zero`
  together with monotonicity of `Real.log`; no Fibonacci identity beyond
  Theorem 12.1's displayed form (which is the *definition* of `E` used below,
  matching `GoldenRapidity.E`) is needed.
-/
import Mathlib

open Real
open scoped goldenRatio

namespace Rapidity122

/-- `E_m = 2 φ^{2m+1} F_{2m} + 1`.  This is verbatim `GoldenRapidity.E` of
`results/lean/phi_rapidity.lean`, and is the form of `e^{2 η_m}` produced by
Theorem 12.1 at `k = 2m`. -/
noncomputable def E (m : ℕ) : ℝ := 2 * φ ^ (2 * m + 1) * (Nat.fib (2 * m) : ℝ) + 1

/-- The rapidity: `η_m = (1/2) log E_m`, matching `GoldenRapidity.eta`. -/
noncomputable def eta (m : ℕ) : ℝ := Real.log (E m) / 2

theorem E_zero : E 0 = 1 := by
  simp [E]

/-- The non-negative part of Corollary 12.2: `E_m ≥ 1` for every `m`. -/
theorem one_le_E (m : ℕ) : 1 ≤ E m := by
  have hp : (0 : ℝ) ≤ 2 * φ ^ (2 * m + 1) * (Nat.fib (2 * m) : ℝ) := by
    have h1 : (0 : ℝ) < φ ^ (2 * m + 1) := pow_pos goldenRatio_pos _
    have h2 : (0 : ℝ) ≤ (Nat.fib (2 * m) : ℝ) := Nat.cast_nonneg _
    positivity
  unfold E
  linarith

/-- The equality case of Corollary 12.2: `E_m = 1` exactly at `m = 0`. -/
theorem E_eq_one_iff (m : ℕ) : E m = 1 ↔ m = 0 := by
  constructor
  · intro h
    unfold E at h
    have hp : (0 : ℝ) < φ ^ (2 * m + 1) := pow_pos goldenRatio_pos _
    have hfib : (Nat.fib (2 * m) : ℝ) = 0 := by
      have : 2 * φ ^ (2 * m + 1) * (Nat.fib (2 * m) : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · norm_num at h''
        · exact absurd h'' (ne_of_gt hp)
      · exact h'
    have : Nat.fib (2 * m) = 0 := by exact_mod_cast hfib
    have : 2 * m = 0 := Nat.fib_eq_zero.1 this
    omega
  · rintro rfl
    exact E_zero

/-- The strict form of Corollary 12.2: `E_m > 1` for `m ≥ 1`. -/
theorem one_lt_E {m : ℕ} (hm : 0 < m) : 1 < E m := by
  have h := one_le_E m
  rcases lt_or_eq_of_le h with h' | h'
  · exact h'
  · exact absurd ((E_eq_one_iff m).1 h'.symm) (by omega)

/-- `e^{2 η_m} = E_m`: the definition of the rapidity used in the paper. -/
theorem exp_two_eta (m : ℕ) : Real.exp (2 * eta m) = E m := by
  have h : 0 < E m := lt_of_lt_of_le zero_lt_one (one_le_E m)
  unfold eta
  rw [mul_div_cancel₀]
  · exact Real.exp_log h
  · norm_num

/-- `η_m ≥ 0` for every `m`. -/
theorem eta_nonneg (m : ℕ) : 0 ≤ eta m := by
  have h : 0 < E m := lt_of_lt_of_le zero_lt_one (one_le_E m)
  unfold eta
  have := Real.log_nonneg (one_le_E m)
  linarith

/-- `η_m > 0` for `m ≥ 1`. -/
theorem eta_pos {m : ℕ} (hm : 0 < m) : 0 < eta m := by
  have h : 0 < E m := lt_trans zero_lt_one (one_lt_E hm)
  unfold eta
  have := Real.log_pos (one_lt_E hm)
  linarith

/-- `η_m = 0` exactly at `m = 0`. -/
theorem eta_eq_zero_iff (m : ℕ) : eta m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have h2 : Real.exp (2 * eta m) = Real.exp 0 := by rw [h]; simp
    rw [exp_two_eta] at h2
    exact (E_eq_one_iff m).1 (by simpa using h2)
  · rintro rfl
    simp [eta, E_zero]

/-- **Corollary 12.2, verbatim.**  `E_m ≥ 1` with equality exactly at `m = 0`,
hence `η_m ≥ 0` and `η_m > 0` for `m ≥ 1`. -/
theorem cor_12_2 :
    (∀ m : ℕ, 1 ≤ E m) ∧ (∀ m : ℕ, E m = 1 ↔ m = 0) ∧
      (∀ m : ℕ, 0 ≤ eta m) ∧ (∀ m : ℕ, 0 < m → 0 < eta m) :=
  ⟨one_le_E, E_eq_one_iff, eta_nonneg, fun _ hm => eta_pos hm⟩

end Rapidity122

#print axioms Rapidity122.one_le_E
#print axioms Rapidity122.E_eq_one_iff
#print axioms Rapidity122.one_lt_E
#print axioms Rapidity122.exp_two_eta
#print axioms Rapidity122.eta_nonneg
#print axioms Rapidity122.eta_pos
#print axioms Rapidity122.eta_eq_zero_iff
#print axioms Rapidity122.cor_12_2
