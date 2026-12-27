/-
The two arithmetic counterexamples of paper E ("Entanglement on Krein spaces"), §10,
machine-checked in Lean 4 + Mathlib.

(a) At `r = 2/3`, `m = c = 1`, the mode energy `A(n₄,n₀) = m² + c²(n₄² − r²n₀²)` is
computed exactly at the four modes `(3,4)`, `(6,5)`, `(6,4)`, `(3,5)`, and the
"two circles are not a Krein bipartition" statement is proved in its honest finite
form: no pair of functions `s t : ℤ → ℚ` reproduces all four values as products
`s n₄ * t n₀`.  (The sign `η_n = sgn A(n₄,n₀)` does not factorise either: the
cross-products of the *signs* are `+1` and `−1`, which is the paper's argument.)

(b) At `r = φ` (golden ratio) the sign `κ_* = sgn(|k|² + M²)` is shown to differ on
two modes that are both ghosts, and paper E §10's two-ghost data at `|k|² = 20`,
`m = 0`, `c = 1` — the modes `(1,1)` and `(3,2)` with `M² = −φ`, `5 − 4φ` and
`ω² = 20 − φ`, `25 − 4φ` — are checked exactly (`paper_two_ghost_state`).  The mode
`(0,1)` of the original brief is not the paper's mode; its true value `M² = −φ²` is
recorded separately (`two_ghost_state`) together with the aside that `(0,1)` has
`M² = −φ` at `m = 1` (`paper_mass_m_eq_one`).

Everything is over `ℚ` and `ℝ`; no matrix / positivity API is used.
-/

import Mathlib

noncomputable section

namespace KreinArithmetic

/-! ## Part (a): the sign `η_n` does not factorise over the two circles -/

/-- Mode energy `A(n₄,n₀) = m² + c²(n₄² − r²n₀²)` at `r = 2/3`, `m = c = 1`,
i.e. `A(n₄,n₀) = 1 + (n₄² − (4/9)n₀²)`, as a rational number. -/
def energy (n4 n0 : ℤ) : ℚ := 1 + ((n4 : ℚ) ^ 2 - (4 / 9) * (n0 : ℚ) ^ 2)

/-- `A(3,4) = 26/9`. -/
theorem energy_34 : energy 3 4 = 26 / 9 := by norm_num [energy]

/-- `A(6,5) = 233/9`. -/
theorem energy_65 : energy 6 5 = 233 / 9 := by norm_num [energy]

/-- `A(6,4) = 269/9`. -/
theorem energy_64 : energy 6 4 = 269 / 9 := by norm_num [energy]

/-- `A(3,5) = −10/9`. -/
theorem energy_35 : energy 3 5 = -10 / 9 := by norm_num [energy]

/-- The two cross-products of energies: `A(3,4)·A(6,5) = 6058/81` and
`A(3,5)·A(6,4) = −2690/81`.  Any factorisation `A(n₄,n₀) = s(n₄)t(n₀)` would make
them equal. -/
theorem energy_cross_products :
    energy 3 4 * energy 6 5 = 6058 / 81 ∧ energy 3 5 * energy 6 4 = -2690 / 81 := by
  constructor <;> norm_num [energy]

/-- **No factorisation of the mode energy over the two circles.**
There are no `s t : ℤ → ℚ` with `A(n₄,n₀) = s(n₄)·t(n₀)` on the four modes
`(3,4), (6,5), (6,4), (3,5)`: multiplying the equations for `(3,4)` and `(6,5)`
and for `(3,5)` and `(6,4)` gives the same left-hand side by commutativity,
but `6058/81 ≠ −2690/81`. -/
theorem no_factorisation :
    ¬ ∃ s t : ℤ → ℚ, energy 3 4 = s 3 * t 4 ∧ energy 6 5 = s 6 * t 5 ∧
      energy 6 4 = s 6 * t 4 ∧ energy 3 5 = s 3 * t 5 := by
  rintro ⟨s, t, h34, h65, h64, h35⟩
  have key : energy 3 4 * energy 6 5 = energy 3 5 * energy 6 4 := by
    rw [h34, h65, h35, h64]; ring
  rw [energy_34, energy_65, energy_35, energy_64] at key
  norm_num at key

/-- No factorisation on *all* modes: already the four modes `(0,0), (1,1), (0,1), (1,0)`
refute a global product form `A(n₄,n₀) = s(n₄)t(n₀)`, since `1·14/9 ≠ 5/9·2`. -/
theorem no_global_factorisation :
    ¬ ∃ s t : ℤ → ℚ, ∀ n4 n0 : ℤ, energy n4 n0 = s n4 * t n0 := by
  rintro ⟨s, t, h⟩
  have key : energy 0 0 * energy 1 1 = energy 0 1 * energy 1 0 := by
    rw [h 0 0, h 1 1, h 0 1, h 1 0]; ring
  norm_num [energy] at key

/-- The sign `η_n = sgn A(n₄,n₀)` of the mode energy at `r = 2/3`, `m = c = 1`. -/
def eta (n4 n0 : ℤ) : ℚ := if 0 < energy n4 n0 then 1 else -1

theorem eta_34 : eta 3 4 = 1 := by rw [eta]; norm_num [energy]

theorem eta_65 : eta 6 5 = 1 := by rw [eta]; norm_num [energy]

theorem eta_64 : eta 6 4 = 1 := by rw [eta]; norm_num [energy]

theorem eta_35 : eta 3 5 = -1 := by rw [eta]; norm_num [energy]

/-- The paper's `+1 / −1`: the sign cross-products are `η(3,4)η(6,5) = +1` and
`η(3,5)η(6,4) = −1`. -/
theorem eta_cross_products : eta 3 4 * eta 6 5 = 1 ∧ eta 3 5 * eta 6 4 = -1 := by
  rw [eta_34, eta_65, eta_35, eta_64]; norm_num

/-- **The sign is not a product over the two circles** (paper E, §10): there are no
`s t : ℤ → ℚ` with `η(n₄,n₀) = s(n₄)·t(n₀)` on the four modes, because the two
cross-products would agree, whereas they are `+1` and `−1`. -/
theorem no_sign_factorisation :
    ¬ ∃ s t : ℤ → ℚ, eta 3 4 = s 3 * t 4 ∧ eta 6 5 = s 6 * t 5 ∧
      eta 6 4 = s 6 * t 4 ∧ eta 3 5 = s 3 * t 5 := by
  rintro ⟨s, t, h34, h65, h64, h35⟩
  have key : eta 3 4 * eta 6 5 = eta 3 5 * eta 6 4 := by
    rw [h34, h65, h35, h64]; ring
  rw [eta_34, eta_65, eta_35, eta_64] at key
  norm_num at key

/-! ## Part (b): `κ_*` is not the ghost parity -/

/-- `Q(n₄,n₀) = n₄² − r²n₀²` at `r = φ`. -/
def Q (n4 n0 : ℤ) : ℝ := (n4 : ℝ) ^ 2 - Real.goldenRatio ^ 2 * (n0 : ℝ) ^ 2

/-- `M² = m² + c² Q(n₄,n₀)`. -/
def M2 (m c : ℝ) (n4 n0 : ℤ) : ℝ := m ^ 2 + c ^ 2 * Q n4 n0

/-- `κ_* = sgn(|k|² + M²)`, with the convention `sgn 0 = −1`. -/
def kappa (k2 M : ℝ) : ℝ := if 0 < k2 + M then 1 else -1

theorem Q_01 : Q 0 1 = -(Real.goldenRatio ^ 2) := by rw [Q]; norm_num

theorem Q_12 : Q 1 2 = 1 - 4 * Real.goldenRatio ^ 2 := by
  rw [Q]; norm_num; ring

theorem Q_32 : Q 3 2 = 5 - 4 * Real.goldenRatio := by
  rw [Q]; norm_num; nlinarith [Real.goldenRatio_sq]

theorem Q_02 : Q 0 2 = -(4 * Real.goldenRatio ^ 2) := by rw [Q]; norm_num; ring

theorem Q_03 : Q 0 3 = -(9 * Real.goldenRatio ^ 2) := by rw [Q]; norm_num; ring

theorem M2_one_one (n4 n0 : ℤ) : M2 1 1 n4 n0 = 1 + Q n4 n0 := by
  rw [M2]; norm_num

theorem M2_01 : M2 0 1 0 1 = -(Real.goldenRatio ^ 2) := by
  rw [M2, Q_01]; norm_num

theorem M2_12 : M2 0 1 1 2 = 1 - 4 * Real.goldenRatio ^ 2 := by
  rw [M2, Q_12]; norm_num

theorem M2_32 : M2 0 1 3 2 = 5 - 4 * Real.goldenRatio := by
  rw [M2, Q_32]; norm_num

/-- `Q(0,1) < 0`, so `(0,1)` is a ghost at `r = φ`, `c = 1`, `m = 0`: `0 < −Q(0,1) = φ²`. -/
theorem ghost_01 : 0 < -(Q 0 1) := by
  rw [Q]; norm_num; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

/-- `(1,2)` is a ghost at `r = φ`, `c = 1`: `0 < −(1 − 4φ²)`. -/
theorem ghost_12 : 0 < -(1 - 4 * Real.goldenRatio ^ 2) := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

/-- `Q(1,2) < 0`, the same statement in the `Q` vocabulary. -/
theorem ghost_12_Q : Q 1 2 < 0 := by rw [Q_12]; linarith [ghost_12]

/-- At `|k|² = 5` the mode `(0,1)` (with `m = 0`) is not tachyonic:
`0 < 5 + M² = 5 − φ²`. -/
theorem kappa_01 : 0 < 5 + (-(Real.goldenRatio ^ 2)) := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

/-- At `|k|² = 5` the mode `(1,2)` (with `m = 0`) is tachyonic:
`5 + M² = 6 − 4φ² < 0`. -/
theorem kappa_12 : 5 + (1 - 4 * Real.goldenRatio ^ 2) < 0 := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

/-- `κ_*(0,1) = +1` at `|k|² = 5`, `r = φ`, `m = 0`, `c = 1`. -/
theorem kappa_value_01 : kappa 5 (M2 0 1 0 1) = 1 := by
  rw [kappa, M2_01]
  rw [if_pos (by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos])]

/-- `κ_*(1,2) = −1` at `|k|² = 5`, `r = φ`, `m = 0`, `c = 1`. -/
theorem kappa_value_12 : kappa 5 (M2 0 1 1 2) = -1 := by
  rw [kappa, M2_12]
  rw [if_neg (by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos])]

/-- Hence `κ_*` takes different values on two ghosts: it is not the ghost parity. -/
theorem kappa_differs : kappa 5 (M2 0 1 0 1) ≠ kappa 5 (M2 0 1 1 2) := by
  rw [kappa_value_01, kappa_value_12]; norm_num

/-- `Q(1,1) = 1 − φ² = −φ ≈ −1.6180339887`. -/
theorem Q_11 : Q 1 1 = -Real.goldenRatio := by
  rw [Q]; norm_num

/-- **Paper E, §10, mode `(1,1)`**: at `m = 0`, `c = 1`, `M²(1,1) = −φ = −1.6180339887…`. -/
theorem M2_11 : M2 0 1 1 1 = -Real.goldenRatio := by rw [M2, Q_11]; norm_num

/-- `(1,1)` is a ghost: `M² = −φ < 0`. -/
theorem ghost_11 : M2 0 1 1 1 < 0 := by
  rw [M2_11]; linarith [Real.goldenRatio_pos]

/-- At `|k|² = 20`, mode `(1,1)`: `ω² = 20 + M² = 20 − φ = 18.3819660112…`. -/
theorem omega_11_eq : 20 + M2 0 1 1 1 = 20 - Real.goldenRatio := by
  rw [M2_11]; ring

/-- `ω² = 20 − φ > 0`: the ghost `(1,1)` propagates at `|k|² = 20`. -/
theorem omega_11 : 0 < 20 + M2 0 1 1 1 := by
  rw [omega_11_eq]
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.goldenRatio_lt_two]

/-- At `|k|² = 20`, mode `(3,2)`: `ω² = 20 + M² = 25 − 4φ = 18.5278640450…`. -/
theorem omega_32_eq : 20 + M2 0 1 3 2 = 25 - 4 * Real.goldenRatio := by rw [M2_32]; ring

/-- `ω² = 25 − 4φ > 0`: the ghost `(3,2)` propagates at `|k|² = 20`. -/
theorem omega_32 : 0 < 20 + M2 0 1 3 2 := by
  rw [omega_32_eq]
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.goldenRatio_lt_two]

/-- **Paper E, §10, exactly as stated.**  At `r = φ`, `m = 0`, `c = 1`, `|k|² = 20` the
modes `(1,1)` and `(3,2)` have `M² = −φ` and `M² = 5 − 4φ`, both negative (ghosts),
while both frequency squares `ω² = 20 + M²` are positive, `20 − φ` and `25 − 4φ`
(numerically `−1.6180339887`, `−1.4721359550`, `18.3819660113`, `18.5278640450`). -/
theorem paper_two_ghost_state :
    M2 0 1 1 1 = -Real.goldenRatio ∧ M2 0 1 3 2 = 5 - 4 * Real.goldenRatio ∧
      0 < 20 + M2 0 1 1 1 ∧ 0 < 20 + M2 0 1 3 2 :=
  ⟨M2_11, M2_32, omega_11, omega_32⟩

/-- The same conjunction in closed form, `ω²(1,1) = 20 − φ` and `ω²(3,2) = 25 − 4φ`. -/
theorem paper_two_ghost_state_omega :
    20 + M2 0 1 1 1 = 20 - Real.goldenRatio ∧
      20 + M2 0 1 3 2 = 25 - 4 * Real.goldenRatio :=
  ⟨omega_11_eq, omega_32_eq⟩

/-- The mode `(0,1)` of the original brief is **not** the paper's mode (the paper's is
`(1,1)`): at `m = 0`, `c = 1` it has `M² = −φ² = −(φ+1) ≈ −2.618`, not `−φ`.  Recorded
here only because the brief asked for it; both modes are still ghosts with positive
`ω²` at `|k|² = 20`. -/
theorem two_ghost_state :
    M2 0 1 0 1 = -(Real.goldenRatio ^ 2) ∧ M2 0 1 3 2 = 5 - 4 * Real.goldenRatio ∧
      0 < 20 + M2 0 1 0 1 ∧ 0 < 20 + M2 0 1 3 2 := by
  refine ⟨M2_01, M2_32, ?_, ?_⟩
  · rw [M2_01]; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  · rw [M2_32]
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.one_lt_goldenRatio]

/-- Both modes of `two_ghost_state` (the brief's `(0,1)` and `(3,2)`) are ghosts. -/
theorem two_ghost_state_ghosts : M2 0 1 0 1 < 0 ∧ M2 0 1 3 2 < 0 := by
  constructor
  · rw [M2_01]; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
  · rw [M2_32]
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos, Real.one_lt_goldenRatio]

/-- Aside, **not** a paper claim: the mode `(0,1)` (the brief's label) at `m = 1` has
`M² = 1 − φ² = −φ`.  The paper's `−φ` belongs to the mode `(1,1)` at `m = 0`
(`M2_11`), not to this one. -/
theorem paper_mass_m_eq_one : M2 1 1 0 1 = -Real.goldenRatio := by
  rw [M2_one_one, Q_01]; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

/-! ### The sign `η` at `r = φ` is not a character of `ℤ²` -/

/-- The sign `η(n₄,n₀) = sgn(m² + c²(n₄² − φ²n₀²))` at `r = φ`, `m = c = 1`. -/
def etaPhi (n4 n0 : ℤ) : ℝ := if 0 < M2 1 1 n4 n0 then 1 else -1

theorem M2_phi_01_neg : M2 1 1 0 1 < 0 := by
  rw [M2_one_one, Q_01]; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

theorem M2_phi_02_neg : M2 1 1 0 2 < 0 := by
  rw [M2_one_one, Q_02]; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

theorem M2_phi_03_neg : M2 1 1 0 3 < 0 := by
  rw [M2_one_one, Q_03]; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

theorem eta_phi_01 : etaPhi 0 1 = -1 := by
  rw [etaPhi, if_neg (by linarith [M2_phi_01_neg])]

theorem eta_phi_02 : etaPhi 0 2 = -1 := by
  rw [etaPhi, if_neg (by linarith [M2_phi_02_neg])]

theorem eta_phi_03 : etaPhi 0 3 = -1 := by
  rw [etaPhi, if_neg (by linarith [M2_phi_03_neg])]

/-- `η(0,1) = −1`, so `η(0,1)² = +1`. -/
theorem eta_phi_sq : etaPhi 0 1 ^ 2 = 1 := by rw [eta_phi_01]; norm_num

/-- **`η` is not a character of `ℤ²`** at `r = φ`, `m = c = 1`: with
`η(0,1) = η(0,2) = −1` one has `η(0,1)·η(0,2) = +1 ≠ −1 = η(0,3) = η((0,1)+(0,2))`. -/
theorem eta_not_character : etaPhi 0 1 * etaPhi 0 2 ≠ etaPhi 0 3 := by
  rw [eta_phi_01, eta_phi_02, eta_phi_03]; norm_num

/-! ### Axiom audit -/

#print axioms energy_34
#print axioms energy_65
#print axioms energy_64
#print axioms energy_35
#print axioms energy_cross_products
#print axioms no_factorisation
#print axioms no_global_factorisation
#print axioms eta_34
#print axioms eta_65
#print axioms eta_64
#print axioms eta_35
#print axioms eta_cross_products
#print axioms no_sign_factorisation
#print axioms Q_01
#print axioms Q_12
#print axioms Q_32
#print axioms Q_02
#print axioms Q_03
#print axioms M2_one_one
#print axioms M2_01
#print axioms M2_12
#print axioms M2_32
#print axioms ghost_01
#print axioms ghost_12
#print axioms ghost_12_Q
#print axioms kappa_01
#print axioms kappa_12
#print axioms kappa_value_01
#print axioms kappa_value_12
#print axioms kappa_differs
#print axioms two_ghost_state
#print axioms two_ghost_state_ghosts
#print axioms Q_11
#print axioms M2_11
#print axioms ghost_11
#print axioms omega_11_eq
#print axioms omega_11
#print axioms omega_32_eq
#print axioms omega_32
#print axioms paper_two_ghost_state
#print axioms paper_two_ghost_state_omega
#print axioms paper_mass_m_eq_one
#print axioms M2_phi_01_neg
#print axioms M2_phi_02_neg
#print axioms M2_phi_03_neg
#print axioms eta_phi_01
#print axioms eta_phi_02
#print axioms eta_phi_03
#print axioms eta_phi_sq
#print axioms eta_not_character

end KreinArithmetic
