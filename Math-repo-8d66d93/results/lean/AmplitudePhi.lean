/-
  ==============================================================================
  AmplitudePhi.lean  --  the r = phi amplitude theorem, assembled

  Swarm smxuzhrtx, member m6.  Self-contained (only `import Mathlib`).

  Part 1  = results/lean/Step4_complete.lean  (Steps 2-4, unconditional O(1))
  Part 2  = Step 1 of results/lean/ray_zeta_step1.lean (non-duplicate part)
  Part 3  = results/lean/step5_chi5.lean      (Step 5 analytic half)
  Part 4  = glue_A.lean  : (12.6) FibreIdentity => orbitZ = L(3,chi5) zeta(3),
                           Step 4 / limit / amplitude theorem
  Part 5  = glue_B.lean  : literal cone S(k), T <-> k = phi coth T, factor 2, axis zeta(6)
  Part 6  = glue_C.lean  : headline statements + #print axioms

  Every headline theorem takes the fibre identity (12.6) as the explicit
  hypothesis `hcard : GoldenAmplitude.FibreIdentity`.
  ==============================================================================
-/

/- ============================================================================
    Part 1: `results/lean/Step4_complete.lean` verbatim (header comment replaced).

    Contents (all unconditional): Steps 2-3 of Theorem 13.1 at r = phi
    (chamber decomposition, orbit laws X_iter/E_iter/Z_iter/Q_iter/Qinf_eq,
    rapidity bounds eta_bounds/count_bounds), the finiteness input
    Fund.q_sq_le / Fund.p_unique / Fund.fibre_finite, the summability
    summable_Nform_inv_cube, and **Step 4 unconditionally** as
    `GoldenAmplitude.step4_one_theorem`:
      exists C0 >= 0, forall T >= 1,
        |chamberSum T - T/Delta * ((2 phi/sqrt 5)^(-1)^3 * sum' d : Ray, N(d)^(-1)^3)| <= C0.
    ============================================================================ -/

import Mathlib

set_option maxHeartbeats 800000

open Real Filter
open scoped goldenRatio Topology

namespace GoldenAmplitude

/-! ## 0. `φ`, `√5` and the division-free form of `1/√5` -/

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := by
  rw [sq]; exact Real.mul_self_sqrt (by norm_num)

theorem sqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt5_eq : Real.sqrt 5 = 2 * φ - 1 := by
  have h : φ = (1 + Real.sqrt 5) / 2 := rfl
  linarith

theorem sqrt5_ne_zero : (Real.sqrt 5 : ℝ) ≠ 0 := ne_of_gt sqrt5_pos

theorem phi_pos : (0 : ℝ) < φ := goldenRatio_pos

theorem phi_lt_two : φ < 2 := goldenRatio_lt_two

theorem one_lt_phi : (1 : ℝ) < φ := one_lt_goldenRatio

theorem phi_ne_zero : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero

theorem phi_sq' : φ ^ 2 = φ + 1 := goldenRatio_sq

/-- `1/√5` in the form `(2φ-1)/5`, which keeps every identity below division-free. -/
noncomputable def invS5 : ℝ := (2 * φ - 1) / 5

theorem invS5_eq : invS5 = 1 / Real.sqrt 5 := by
  rw [invS5, ← sqrt5_eq]
  field_simp
  exact sq5

theorem invS5_pos : 0 < invS5 := by
  rw [invS5_eq]; positivity

/-! ## 1. The renormalisation `M(p,q) = (2p+q, p+q)` and its inverse -/

/-- The matrix `M = [[2,1],[1,1]]` of the paper (Step 2 of the proof of Theorem 13.1). -/
def M (v : ℤ × ℤ) : ℤ × ℤ := (2 * v.1 + v.2, v.1 + v.2)

/-- The inverse of `M`: `M⁻¹(P,R) = (P-R, 2R-P)`. -/
def Mv (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - v.2, 2 * v.2 - v.1)

@[simp] theorem M_fst (p q : ℤ) : (M (p, q)).1 = 2 * p + q := rfl
@[simp] theorem M_snd (p q : ℤ) : (M (p, q)).2 = p + q := rfl
@[simp] theorem Mv_fst (p q : ℤ) : (Mv (p, q)).1 = p - q := rfl
@[simp] theorem Mv_snd (p q : ℤ) : (Mv (p, q)).2 = 2 * q - p := rfl

theorem Mv_M (v : ℤ × ℤ) : Mv (M v) = v := by
  obtain ⟨p, q⟩ := v
  simp only [Mv, M, Prod.mk.injEq]
  constructor <;> omega

theorem M_Mv (v : ℤ × ℤ) : M (Mv v) = v := by
  obtain ⟨p, q⟩ := v
  simp only [M, Mv, Prod.mk.injEq]
  constructor <;> omega

theorem M_injective : Function.Injective M := Function.LeftInverse.injective Mv_M

theorem M_surjective : Function.Surjective M := Function.RightInverse.surjective M_Mv

theorem M_bijective : Function.Bijective M := ⟨M_injective, M_surjective⟩

open Function in
theorem M_iter_succ' (k : ℕ) (v : ℤ × ℤ) : M^[k + 1] v = M (M^[k] v) :=
  Function.iterate_succ_apply' M k v

/-- `M` preserves the norm form `N(p,q) = p² - pq - q²` of the paper. -/
theorem N_M (p q : ℤ) :
    (2 * p + q) ^ 2 - (2 * p + q) * (p + q) - (p + q) ^ 2 = p ^ 2 - p * q - q ^ 2 := by
  ring

/-! ## 2. The chamber, the fundamental domain, and `C = ⊔_{k} M^k D` -/

/-- The chamber `C = {q ≥ 1, p > φq}`; the paper's cone `n₄ > φ|n₀|` in the
coordinates `(p,q) = (n₄,n₀)` with `n₀ > 0`. -/
def Chamber (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ φ * (v.2 : ℝ) < (v.1 : ℝ)

/-- The fundamental domain `D = {q ≥ 1, p ≥ 2q}` of the paper. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ 2 * v.2 ≤ v.1

/-- The paper's `x = p - φq`. -/
noncomputable def X (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - φ * (v.2 : ℝ)

theorem chamber_iff_X {v : ℤ × ℤ} : Chamber v ↔ 1 ≤ v.2 ∧ 0 < X v := by
  unfold Chamber X
  rw [sub_pos]

theorem Fund.chamber {v : ℤ × ℤ} (h : Fund v) : Chamber v := by
  obtain ⟨hq, hp⟩ := h
  have hqR : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast hq
  have hpR : 2 * (v.2 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hp
  refine ⟨hq, ?_⟩
  have h2 : φ * (v.2 : ℝ) < 2 * (v.2 : ℝ) := mul_lt_mul_of_pos_right phi_lt_two hqR
  linarith

/-- `M` multiplies the paper's `x = p - φq` by `φ⁻²`. -/
theorem X_M (v : ℤ × ℤ) : X (M v) = X v / φ ^ 2 := by
  obtain ⟨p, q⟩ := v
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  rw [eq_div_iff (pow_ne_zero 2 hp)]
  simp only [X, M_fst, M_snd]
  push_cast
  linear_combination (((p : ℝ) - (q : ℝ) - Real.sqrt 5 * ((p : ℝ) + (q : ℝ))) / 8) * sq5

/-- `M` maps the chamber into itself. -/
theorem M_chamber {v : ℤ × ℤ} (h : Chamber v) : Chamber (M v) := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq' : (1 : ℤ) ≤ q := hq
  have hx' : (0 : ℝ) < (p : ℝ) - φ * (q : ℝ) := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'
  constructor
  · have hp1 : (1 : ℝ) < (p : ℝ) + (q : ℝ) := by nlinarith [one_lt_phi, hqR]
    have h2 : (1 : ℝ) ≤ ((p + q : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · have hX : (0 : ℝ) < ((2 * p + q : ℤ) : ℝ) - φ * ((p + q : ℤ) : ℝ) := by
      have h := X_M (p, q)
      simp only [X, M_fst, M_snd] at h
      rw [h]
      exact div_pos hx' (by positivity)
    have hgoal : φ * ((p + q : ℤ) : ℝ) < ((2 * p + q : ℤ) : ℝ) := by linarith
    exact hgoal

/-- A point of the fundamental domain is never `M` of a chamber point:
`D ∩ M(C) = ∅`. -/
theorem Fund.not_M_chamber {v w : ℤ × ℤ} (hf : Fund v) (hc : Chamber w) : M w ≠ v := by
  intro h
  have hvq : 1 ≤ v.2 := hf.1
  have hv : 2 * v.2 ≤ v.1 := hf.2
  have hwq : 1 ≤ w.2 := hc.1
  have h2 : v.2 = w.1 + w.2 := by rw [← h]; rfl
  have h1 : v.1 = 2 * w.1 + w.2 := by rw [← h]; rfl
  omega

/-- The descent step: every chamber point either lies in `D` or is `M` of a
chamber point with strictly smaller second coordinate. -/
theorem chamber_step {v : ℤ × ℤ} (h : Chamber v) :
    Fund v ∨ ∃ w : ℤ × ℤ, Chamber w ∧ M w = v ∧ w.2 < v.2 := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq' : (1 : ℤ) ≤ q := hq
  have hx' : (0 : ℝ) < (p : ℝ) - φ * (q : ℝ) := by linarith
  by_cases hpq : 2 * q ≤ p
  · exact Or.inl ⟨hq', hpq⟩
  · push Not at hpq
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'
    have hp1 : (1 : ℝ) < (p : ℝ) := by nlinarith [one_lt_phi, hqR]
    have hpq' : (q : ℤ) < p := by
      have h1 : (q : ℝ) < φ * (q : ℝ) := by nlinarith [one_lt_phi, hqR]
      have h2 : (q : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast h2
    have hwM : M (p - q, 2 * q - p) = (p, q) := by
      apply Prod.ext
      · show 2 * (p - q) + (2 * q - p) = p
        ring
      · show (p - q) + (2 * q - p) = q
        ring
    have hwChamber : Chamber (p - q, 2 * q - p) := by
      have hpos : (0 : ℝ) < ((p - q : ℤ) : ℝ) - φ * ((2 * q - p : ℤ) : ℝ) := by
        have h := X_M (p - q, 2 * q - p)
        rw [hwM] at h
        simp only [X] at h
        rw [eq_div_iff (pow_ne_zero 2 phi_ne_zero)] at h
        rw [← h]
        exact mul_pos hx' (by positivity)
      refine ⟨by omega, ?_⟩
      linarith
    exact Or.inr ⟨(p - q, 2 * q - p), hwChamber, hwM, by omega⟩

theorem exists_fund_iter_aux : ∀ n : ℕ, ∀ v : ℤ × ℤ, Chamber v → v.2 ≤ (n : ℤ) →
    ∃ (k : ℕ) (d : ℤ × ℤ), Fund d ∧ v = M^[k] d := by
  intro n
  induction n with
  | zero =>
    intro v hv hle
    obtain ⟨hq, -⟩ := hv
    omega
  | succ n ih =>
    intro v hv hle
    rcases chamber_step hv with hD | ⟨w, hw, hMw, hlt⟩
    · exact ⟨0, v, hD, rfl⟩
    · have hwle : w.2 ≤ (n : ℤ) := by
        have h2 : ((n : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        omega
      obtain ⟨k, d, hd, hwd⟩ := ih w hw hwle
      exact ⟨k + 1, d, hd, by rw [← hMw, hwd, Function.iterate_succ_apply']⟩

/-- **Step 2 of Theorem 13.1**: every chamber point is `M^k` of a point of the
fundamental domain. -/
theorem exists_fund_iter (v : ℤ × ℤ) (h : Chamber v) :
    ∃ (k : ℕ) (d : ℤ × ℤ), Fund d ∧ v = M^[k] d := by
  have hv : (0 : ℤ) ≤ v.2 := by have := h.1; omega
  refine exists_fund_iter_aux v.2.toNat v h ?_
  rw [Int.toNat_of_nonneg hv]

/-- The `M`-orbit of a chamber point stays in the chamber. -/
theorem iter_chamber {d : ℤ × ℤ} (hd : Chamber d) (m : ℕ) : Chamber (M^[m] d) := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact M_chamber ih

private theorem fund_iter_unique_aux {k₁ k₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (h₁ : Fund d₁) (h₂ : Fund d₂) (hle : k₁ ≤ k₂) (h : M^[k₁] d₁ = M^[k₂] d₂) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hinj : Function.Injective (M^[k₁]) := M_injective.iterate k₁
  have hd : d₁ = M^[j] d₂ := by
    apply hinj
    rw [← Function.iterate_add_apply]
    exact h
  match j with
  | 0 =>
    refine ⟨rfl, ?_⟩
    simpa using hd
  | m + 1 =>
    exfalso
    have hch : Chamber (M^[m] d₂) := iter_chamber h₂.chamber m
    have hne := Fund.not_M_chamber h₁ hch
    apply hne
    rw [hd, Function.iterate_succ_apply']

/-- **Uniqueness of the orbit normal form** (Step 2 of Theorem 13.1). -/
theorem fund_iter_unique {k₁ k₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (h₁ : Fund d₁) (h₂ : Fund d₂) (h : M^[k₁] d₁ = M^[k₂] d₂) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · exact fund_iter_unique_aux h₁ h₂ hle h
  · obtain ⟨hkk, hdd⟩ := fund_iter_unique_aux h₂ h₁ hle h.symm
    exact ⟨hkk.symm, hdd.symm⟩

/-- **Theorem 13.1, Step 2, equation (12.1)**: the chamber is the disjoint union
`C = ⊔_{k ≥ 0} M^k(D)` of the `M`-orbits of the fundamental domain, each counted
exactly once. -/
theorem chamber_decomposition {v : ℤ × ℤ} (h : Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), Fund w.2 ∧ v = M^[w.1] w.2 := by
  obtain ⟨k, d, hd, hvd⟩ := exists_fund_iter v h
  refine ⟨(k, d), ⟨hd, hvd⟩, ?_⟩
  rintro ⟨k', d'⟩ ⟨hd', hvd'⟩
  have hEq : M^[k] d = M^[k'] d' := by rw [← hvd, hvd']
  obtain ⟨rfl, rfl⟩ := fund_iter_unique hd hd' hEq
  rfl


/-! ## 3. The exact orbit laws (12.2)-(12.3) -/

/-- `p + φq`, the paper's numerator in `z = (p+φq)/(p-φq)`. -/
noncomputable def A (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) + φ * (v.2 : ℝ)

/-- The paper's `z = (p+φq)/(p-φq)`. -/
noncomputable def Z (v : ℤ × ℤ) : ℝ := A v / X v

/-- The paper's `E = A + B/√5`, with `B = X = p - φq`; written division-free
using `1/√5 = (2φ-1)/5`. -/
noncomputable def E (v : ℤ × ℤ) : ℝ := A v + X v * invS5

/-- The paper's weight `q(p,q) = p² - φ²q²`, which is `A v * X v`. -/
noncomputable def Q (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 - φ ^ 2 * (v.2 : ℝ) ^ 2

/-- The paper's `Q_∞ = Q + x²/√5`, the limit of the weight along the orbit. -/
noncomputable def Qinf (v : ℤ × ℤ) : ℝ := Q v + X v ^ 2 * invS5

/-- The norm form `N(p,q) = p² - pq - q²` of `Z[φ]`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

theorem Q_eq_A_mul_X (v : ℤ × ℤ) : Q v = A v * X v := by
  simp only [Q, A, X]; ring

/-- **Equation (12.2), first identity**: `x_k = x/φ^{2k}`. -/
theorem X_iter (k : ℕ) (v : ℤ × ℤ) : X (M^[k] v) = X v / φ ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', X_M, ih]
    have h2 : (2 : ℕ) * (k + 1) = 2 * k + 2 := by ring
    rw [h2, pow_add]
    field_simp

/-- **Equation (12.2), second identity**: `E` is multiplied by `φ²` along the orbit. -/
theorem E_M (v : ℤ × ℤ) : E (M v) = φ ^ 2 * E v := by
  obtain ⟨p, q⟩ := v
  simp only [E, A, X, invS5, M_fst, M_snd]
  push_cast
  linear_combination (-((9 * (p : ℝ) + 3 * (q : ℝ)) / 20) + (Real.sqrt 5) ^ 2 * (q : ℝ) / 40
    - 11 * (q : ℝ) / 40 - Real.sqrt 5 * ((p : ℝ) + (q : ℝ)) / 20 + 3 * (q : ℝ) / 20) * sq5

/-- `E_k = φ^{2k} E`. -/
theorem E_iter (k : ℕ) (v : ℤ × ℤ) : E (M^[k] v) = φ ^ (2 * k) * E v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', E_M, ih]
    have h2 : (2 : ℕ) * (k + 1) = 2 * k + 2 := by ring
    rw [h2, pow_add]
    ring

/-- **Equation (12.2), second identity in the paper's form**:
`z_k + 1/√5 = φ^{4k}(z + 1/√5)`. -/
theorem Z_iter (k : ℕ) (v : ℤ × ℤ) (hX : X v ≠ 0) :
    Z (M^[k] v) + invS5 = φ ^ (4 * k) * (Z v + invS5) := by
  have hXk : X (M^[k] v) ≠ 0 := by
    rw [X_iter]
    exact div_ne_zero hX (pow_ne_zero _ phi_ne_zero)
  have h1 : Z (M^[k] v) + invS5 = E (M^[k] v) / X (M^[k] v) := by
    simp only [Z, E]
    field_simp
  have h2 : E v = X v * (Z v + invS5) := by
    simp only [Z, E]
    field_simp
  rw [h1, E_iter, X_iter, h2]
  have h4 : (4 : ℕ) * k = 2 * k + 2 * k := by ring
  rw [h4, pow_add]
  field_simp

/-- **Equation (12.2), third identity**: the weight along the orbit,
`Q_k = Q_∞ - x² φ^{-4k}/√5`. -/
theorem Q_iter (k : ℕ) (v : ℤ × ℤ) :
    Q (M^[k] v) = Qinf v - X v ^ 2 * invS5 / φ ^ (4 * k) := by
  have hQ : Q (M^[k] v) = E (M^[k] v) * X (M^[k] v) - X (M^[k] v) ^ 2 * invS5 := by
    rw [Q_eq_A_mul_X]
    simp only [E]
    ring
  have hQinf : Qinf v = E v * X v := by
    simp only [Qinf, Q_eq_A_mul_X, E]
    ring
  rw [hQ, E_iter, X_iter, hQinf]
  have h4 : (4 : ℕ) * k = 2 * k + 2 * k := by ring
  rw [h4, pow_add]
  rcases eq_or_ne (X v) 0 with h | h
  · simp [h]
  · field_simp

/-- **Equation (12.3)**: `Q_∞ = (2φ/√5)·N`. -/
theorem Qinf_eq (v : ℤ × ℤ) :
    Qinf v = 2 * φ * ((Nform v : ℤ) : ℝ) * invS5 := by
  obtain ⟨p, q⟩ := v
  simp only [Qinf, Q, X, Nform, invS5]
  push_cast
  linear_combination (-((p:ℝ)^2 / 5) + Real.sqrt 5 * (q:ℝ)^2 / 20 + (q:ℝ)^2 / 20) * sq5

theorem Qinf_pos {v : ℤ × ℤ} (h : Chamber v) : 0 < Qinf v := by
  have hX : 0 < X v := (chamber_iff_X.mp h).2
  have hq : (0:ℝ) < (v.2 : ℝ) := by have := h.1; exact_mod_cast (by omega : (0:ℤ) < v.2)
  have hp : X v < (v.1 : ℝ) := by simp only [X]; nlinarith [phi_pos, hq]
  have hA : 0 < A v := by simp only [A, X] at *; linarith
  rw [Qinf, Q_eq_A_mul_X]
  have hprod := mul_pos hA hX
  have hsq : 0 < X v ^ 2 * invS5 :=
    mul_pos (pow_pos hX 2) invS5_pos
  linarith

/-- The weight increases along an orbit (Step 3 of Theorem 13.1). -/
theorem Q_monotone (v : ℤ × ℤ) :
    Monotone (fun k : ℕ => Q (M^[k] v)) := by
  intro k l hkl
  show Q (M^[k] v) ≤ Q (M^[l] v)
  rw [Q_iter, Q_iter]
  have hφ1 : (1:ℝ) < φ := one_lt_phi
  have hmono : φ ^ (4 * k) ≤ φ ^ (4 * l) :=
    pow_le_pow_right₀ (le_of_lt hφ1) (by omega)
  have hpos : 0 < φ ^ (4 * k) := by positivity
  have hnum : 0 ≤ X v ^ 2 * invS5 := mul_nonneg (sq_nonneg _) (le_of_lt invS5_pos)
  have hdiv : X v ^ 2 * invS5 / φ ^ (4 * l) ≤ X v ^ 2 * invS5 / φ ^ (4 * k) :=
    div_le_div_of_nonneg_left hnum hpos hmono
  linarith

/-- The weight converges to `Q_∞` along the orbit. -/
theorem Q_tendsto (v : ℤ × ℤ) :
    Tendsto (fun k : ℕ => Q (M^[k] v)) atTop (𝓝 (Qinf v)) := by
  have hφ : (1:ℝ) < φ ^ 4 := one_lt_pow₀ one_lt_phi (by norm_num)
  have htop : Tendsto (fun k : ℕ => φ ^ (4 * k)) atTop atTop := by
    have := tendsto_pow_atTop_atTop_of_one_lt hφ
    simpa [Function.comp_def, ← pow_mul, mul_comm] using this
  have h0 : Tendsto (fun k : ℕ => X v ^ 2 * invS5 / φ ^ (4 * k)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => (φ ^ (4 * k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have := hinv.const_mul (X v ^ 2 * invS5)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hfinal : Tendsto (fun k : ℕ => Qinf v - X v ^ 2 * invS5 / φ ^ (4 * k)) atTop
      (𝓝 (Qinf v - 0)) := tendsto_const_nhds.sub h0
  simpa [Q_iter] using hfinal


/-! ## 4. The rapidity and the counting law (12.4) -/

/-- The rapidity `η(p,q) = artanh(φq/p) = ½ log z` of a chamber point. -/
noncomputable def eta (v : ℤ × ℤ) : ℝ := Real.log (Z v) / 2

theorem X_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < X v := (chamber_iff_X.mp h).2

theorem A_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < A v := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < φ * (q : ℝ) := by nlinarith [phi_pos, hq1]
  simp only [A]
  linarith

theorem Z_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < Z v :=
  div_pos (A_pos_of_chamber h) (X_pos_of_chamber h)

theorem one_le_Z {v : ℤ × ℤ} (h : Chamber v) : 1 ≤ Z v := by
  have hX := X_pos_of_chamber h
  have hq1 : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast h.1
  have hAX : X v ≤ A v := by
    simp only [A, X]
    nlinarith [phi_pos, hq1]
  rw [Z, le_div_iff₀ hX]
  linarith

/-- **Equation (12.2), third identity in the paper's form**: `z_k` is the `k`-th
iterate of `z + 1/√5`, up to the additive `1/√5`. -/
theorem Z_iter_formula (k : ℕ) (v : ℤ × ℤ) (hX : X v ≠ 0) :
    Z (M^[k] v) = φ ^ (4 * k) * (Z v + invS5) - invS5 := by
  have := Z_iter k v hX
  linarith

/-- **Equation (12.4), the two-sided bound on the rapidity**: along an orbit the
rapidity grows like `2k log φ`, with a bounded error. -/
theorem eta_bounds (k : ℕ) {v : ℤ × ℤ} (h : Chamber v) :
    eta v + (k : ℝ) * (2 * Real.log φ) ≤ eta (M^[k] v) ∧
      eta (M^[k] v) ≤ eta v + (k : ℝ) * (2 * Real.log φ) + Real.log (1 + invS5) / 2 := by
  have hX := X_pos_of_chamber h
  have hZ := Z_pos_of_chamber h
  have hZ1 := one_le_Z h
  have hφ4 : (1 : ℝ) ≤ φ ^ (4 * k) := one_le_pow₀ (le_of_lt one_lt_phi)
  have hZk := Z_iter_formula k v (ne_of_gt hX)
  have hpow : (0 : ℝ) < φ ^ (4 * k) := by positivity
  have h1 : φ ^ (4 * k) * Z v ≤ Z (M^[k] v) := by
    rw [hZk]
    have hnn : 0 ≤ (φ ^ (4 * k) - 1) * invS5 := mul_nonneg (by linarith) (le_of_lt invS5_pos)
    nlinarith
  have h2 : Z (M^[k] v) ≤ φ ^ (4 * k) * Z v * (1 + invS5) := by
    rw [hZk]
    have hprod : 1 ≤ φ ^ (4 * k) * Z v := by nlinarith [hZ1, hφ4, hpow]
    nlinarith [hprod, invS5_pos]
  have hpos : 0 < φ ^ (4 * k) * Z v := by positivity
  have hposZ : 0 < Z (M^[k] v) := by rw [hZk]; nlinarith
  have h3 : 0 < 1 + invS5 := by linarith [invS5_pos]
  have hlog1 := Real.log_le_log hpos h1
  have hlog2 := Real.log_le_log hposZ h2
  rw [Real.log_mul (ne_of_gt hpow) (ne_of_gt hZ), Real.log_pow] at hlog1
  rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt h3), Real.log_mul (ne_of_gt hpow) (ne_of_gt hZ),
    Real.log_pow] at hlog2
  constructor
  · simp only [eta]
    push_cast at hlog1 ⊢
    linarith
  · simp only [eta]
    push_cast at hlog2 ⊢
    linarith

/-- The rapidity is strictly increasing along an orbit, so `{k : η_k < T}` is an
initial segment. -/
theorem eta_strictMono {v : ℤ × ℤ} (h : Chamber v) :
    StrictMono (fun k : ℕ => eta (M^[k] v)) := by
  intro j k hjk
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  have hd : 1 ≤ d := by omega
  have hch : Chamber (M^[j] v) := iter_chamber h j
  have hb := (eta_bounds d hch).1
  have hcomm : M^[d] (M^[j] v) = M^[j + d] v := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [hcomm] at hb
  have hpos : (0 : ℝ) < (d : ℝ) * (2 * Real.log φ) := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : 0 < Real.log φ := Real.log_pos one_lt_phi
    nlinarith
  linarith

/-- `log(1+1/√5) ≤ 8 log φ`, the (crude) constant used in the counting law. -/
theorem log_one_add_invS5_le : Real.log (1 + invS5) ≤ 8 * Real.log φ := by
  have h1 : 0 < 1 + invS5 := by linarith [invS5_pos]
  have hs5 : (1 : ℝ) ≤ Real.sqrt 5 := by
    have h : (1 : ℝ) < 2 * φ - 1 := by nlinarith [one_lt_phi]
    rw [sqrt5_eq]; linarith
  have hinv : invS5 ≤ 1 := by
    rw [show invS5 = 1 / Real.sqrt 5 by rw [invS5, ← sqrt5_eq]; field_simp; exact sq5]
    calc 1 / Real.sqrt 5 ≤ 1 / 1 :=
          one_div_le_one_div_of_le (by norm_num) hs5
      _ = 1 := by norm_num
  have hφ1 : (1 : ℝ) ≤ φ := le_of_lt one_lt_phi
  have hφ2 : (2 : ℝ) ≤ φ ^ 2 := by nlinarith [phi_sq']
  have hφ8 : φ ^ 2 ≤ φ ^ 8 := pow_le_pow_right₀ (le_of_lt one_lt_phi) (by norm_num)
  have h2 : 1 + invS5 ≤ φ ^ 8 := by linarith
  have := Real.log_le_log h1 h2
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- **Equation (12.4)**: the number of points of an orbit below rapidity `T` is
`T/(2 log φ) + O(1)`, with an error bounded by `2`, uniformly in the orbit. -/
theorem count_bounds {v : ℤ × ℤ} (h : Chamber v) {T : ℝ} (hT : eta v < T) :
    ∃ n : ℕ, (∀ k : ℕ, eta (M^[k] v) < T ↔ k < n) ∧
      (T - eta v) / (2 * Real.log φ) - 2 ≤ (n : ℝ) ∧
      (n : ℝ) ≤ (T - eta v) / (2 * Real.log φ) + 1 := by
  have hlog : 0 < Real.log φ := Real.log_pos one_lt_phi
  have h2log : 0 < 2 * Real.log φ := by linarith
  have hC8 := log_one_add_invS5_le
  have hmono : ∀ j k : ℕ, j ≤ k → eta (M^[j] v) ≤ eta (M^[k] v) :=
    fun j k hjk => (eta_strictMono h).monotone hjk
  have hex : ∃ k : ℕ, T ≤ eta (M^[k] v) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((T - eta v) / (2 * Real.log φ))
    refine ⟨k, ?_⟩
    have hb := (eta_bounds k h).1
    have hk2 : (T - eta v) < (k : ℝ) * (2 * Real.log φ) := by
      rw [div_lt_iff₀ h2log] at hk
      linarith [hk]
    linarith
  refine ⟨Nat.find hex, ?_, ?_, ?_⟩
  · intro k
    constructor
    · intro hk
      by_contra hc
      push Not at hc
      have h1 : eta (M^[Nat.find hex] v) ≤ eta (M^[k] v) := hmono _ _ hc
      have h2 := Nat.find_spec hex
      linarith
    · intro hk
      have := Nat.find_min hex hk
      exact not_le.mp this
  · by_contra hcon
    push Not at hcon
    have hnb := (eta_bounds (Nat.find hex) h).2
    have hxn : ((Nat.find hex : ℕ) : ℝ) * (2 * Real.log φ) < T - eta v - 4 * Real.log φ := by
      have hml := mul_lt_mul_of_pos_right hcon h2log
      have h4 : ((T - eta v) / (2 * Real.log φ) - 2) * (2 * Real.log φ)
          = (T - eta v) - 4 * Real.log φ := by
        field_simp
        ring_nf
      linarith [hml, h4]
    have hlt : eta (M^[Nat.find hex] v) < T := by
      have hC4 : Real.log (1 + invS5) / 2 ≤ 4 * Real.log φ := by linarith
      linarith
    have hspec := Nat.find_spec hex
    linarith
  · have hn1 : 1 ≤ Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · exfalso
        have hlt : eta (M^[Nat.find hex] v) < T := by rw [h0]; simpa using hT
        have hspec := Nat.find_spec hex
        linarith
      · exact h0
    have hpred : eta (M^[Nat.find hex - 1] v) < T := by
      have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      exact not_le.mp this
    have hb := (eta_bounds (Nat.find hex - 1) h).1
    have hcast : ((Nat.find hex - 1 : ℕ) : ℝ) = (Nat.find hex : ℝ) - 1 := by
      simpa using Nat.cast_sub hn1 (R := ℝ)
    rw [hcast] at hb
    have hmul : ((Nat.find hex : ℝ) - 1) * (2 * Real.log φ) ≤ T - eta v := by linarith
    have hx : ((Nat.find hex : ℝ) - 1) ≤ (T - eta v) / (2 * Real.log φ) := by
      rw [le_div_iff₀ h2log]
      linarith
    linarith

/-! ## 5. Step 1 of Theorem 13.1: the ray scaling (the factor `ζ(6)`) -/

/-- **Step 1 of Theorem 13.1**: the rapidity is unchanged under scaling a pair by a
positive integer, `η(mp,mq) = η(p,q)`. -/
theorem eta_smul (m : ℤ) (hm : 0 < m) (v : ℤ × ℤ) :
    eta (m * v.1, m * v.2) = eta v := by
  have hm' : ((m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  simp only [eta, Z, A, X]
  have h1 : ((m * v.1 : ℤ) : ℝ) + φ * ((m * v.2 : ℤ) : ℝ)
      = (m : ℝ) * ((v.1 : ℝ) + φ * (v.2 : ℝ)) := by push_cast; ring
  have h2 : ((m * v.1 : ℤ) : ℝ) - φ * ((m * v.2 : ℤ) : ℝ)
      = (m : ℝ) * ((v.1 : ℝ) - φ * (v.2 : ℝ)) := by push_cast; ring
  rw [h1, h2, mul_div_mul_left _ _ hm']

/-- **Step 1 of Theorem 13.1**: the weight scales by `m²`, `q(mp,mq) = m²q(p,q)`. -/
theorem Q_smul (m : ℤ) (v : ℤ × ℤ) :
    Q (m * v.1, m * v.2) = (m : ℝ) ^ 2 * Q v := by
  simp only [Q]
  push_cast
  ring

/-- Hence the weight to the power `-3` scales by `m^{-6}`, the `ζ(6)` of Step 1. -/
theorem Q_smul_inv_cube (m : ℤ) (hm : 0 < m) (v : ℤ × ℤ) :
    (Q (m * v.1, m * v.2))⁻¹ ^ 3 = ((m : ℝ)⁻¹) ^ 6 * (Q v)⁻¹ ^ 3 := by
  have hm' : ((m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  rw [Q_smul]
  have key : (((m : ℝ) ^ 2 * Q v))⁻¹ = (Q v)⁻¹ * (((m : ℝ) ^ 2)⁻¹) := mul_inv_rev _ _
  rw [key, mul_pow]
  have h2 : ((((m : ℝ) ^ 2)⁻¹)) ^ 3 = ((m : ℝ)⁻¹) ^ 6 := by
    rw [inv_pow, ← pow_mul]
    norm_num
  rw [h2]
  ring

/-! ## 6. The finiteness input for Step 4 of Theorem 13.1 -/

/-- A reduced pair of norm `N` has `q² ≤ N`: the paper's "a reduced pair of norm `n`
has `q ≤ √n`". -/
theorem Fund.q_sq_le {d : ℤ × ℤ} (hd : Fund d) {N : ℤ} (hN : Nform d = N) : d.2 ^ 2 ≤ N := by
  obtain ⟨hq, hpq⟩ := hd
  have hfac : Nform d - d.2 ^ 2 = (d.1 - 2 * d.2) * (d.1 + d.2) := by
    simp only [Nform]; ring
  rw [hN] at hfac
  have h1 : 0 ≤ d.1 - 2 * d.2 := by omega
  have h2 : 0 ≤ d.1 + d.2 := by omega
  have h3 : 0 ≤ (d.1 - 2 * d.2) * (d.1 + d.2) := mul_nonneg h1 h2
  linarith [hfac, h3]

/-- The paper's "at most one `p` per `q`": in the fundamental domain the norm is
strictly increasing in `p`. -/
theorem Fund.p_unique {d d' : ℤ × ℤ} (hd : Fund d) (hd' : Fund d') (hq : d.2 = d'.2)
    (hN : Nform d = Nform d') : d.1 = d'.1 := by
  obtain ⟨hq1, hp1⟩ := hd
  obtain ⟨hq2, hp2⟩ := hd'
  rcases lt_trichotomy d.1 d'.1 with h | h | h
  · exfalso
    have key : Nform d' - Nform d = (d'.1 - d.1) * (d'.1 + d.1 - d.2) := by
      simp only [Nform]; rw [hq]; ring
    have h1 : 0 < d'.1 - d.1 := by omega
    have h2 : 0 < d'.1 + d.1 - d.2 := by omega
    have h3 : 0 < (d'.1 - d.1) * (d'.1 + d.1 - d.2) := mul_pos h1 h2
    rw [hN] at key
    linarith [key, h3]
  · exact h
  · exfalso
    have key : Nform d - Nform d' = (d.1 - d'.1) * (d.1 + d'.1 - d'.2) := by
      simp only [Nform]; rw [← hq]; ring
    have h1 : 0 < d.1 - d'.1 := by omega
    have h2 : 0 < d.1 + d'.1 - d'.2 := by omega
    have h3 : 0 < (d.1 - d'.1) * (d.1 + d'.1 - d'.2) := mul_pos h1 h2
    rw [hN] at key
    linarith [key, h3]

/-- The fibre of the norm over a value `N` in the fundamental domain is finite: the
paper's justification that "summing over the orbits is legitimate". -/
theorem Fund.fibre_finite (N : ℤ) :
    {d : ℤ × ℤ | Fund d ∧ Nform d = N}.Finite := by
  refine Set.Finite.subset
    ((Finset.Icc (-(4 * N)) (4 * N)).finite_toSet.prod (Finset.Icc (1 : ℤ) N).finite_toSet)
    ?_
  rintro ⟨p, q⟩ ⟨hd, hN⟩
  obtain ⟨hq1, hpq⟩ := hd
  have hq2 : q ^ 2 ≤ N := Fund.q_sq_le ⟨hq1, hpq⟩ hN
  have hfac : 4 * N - p ^ 2 = (p - 2 * q) * (3 * p + 2 * q) := by
    rw [← hN]
    simp only [Nform]
    ring
  have h1 : 0 ≤ p - 2 * q := by omega
  have h2 : 0 ≤ 3 * p + 2 * q := by omega
  have h3 : 0 ≤ (p - 2 * q) * (3 * p + 2 * q) := mul_nonneg h1 h2
  have hp4 : p ^ 2 ≤ 4 * N := by linarith
  have hp2 : 2 ≤ p := by omega
  have hqN : q ≤ N := by nlinarith
  have hpN : p ≤ 4 * N := by nlinarith
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · constructor <;> omega
  · exact ⟨hq1, hqN⟩

/-! ## 5. The weight limit in the paper's own notation -/

/-- **Equation (12.3)** in the paper's notation: `Q_∞ = 2φN/√5`. -/
theorem Qinf_eq_paper (v : ℤ × ℤ) :
    Qinf v = 2 * φ * ((Nform v : ℤ) : ℝ) / Real.sqrt 5 := by
  rw [Qinf_eq, invS5_eq]
  ring

/-- The normalised weight: `Q_∞(d)^{-3} = (2φ/√5)^{-3}·N(d)^{-3}`, the passage from
the chamber sum to the orbit sum in equation (12.5) of the paper. -/
theorem Qinf_cube_eq {v : ℤ × ℤ} (hN : ((Nform v : ℤ) : ℝ) ≠ 0) :
    (Qinf v)⁻¹ ^ 3 = (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (((Nform v : ℤ) : ℝ))⁻¹ ^ 3 := by
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := sqrt5_ne_zero
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  rw [Qinf_eq_paper]
  field_simp

/-! ## 5. The amplitude constant -/

/-- The arithmetic reduction of Theorem 13.1: the paper's constant
`(2φ/√5)^{-3}/(2·(1/2)log φ)·2` is `5√5/(8φ³ log φ)`. -/
theorem amplitude_constant :
    (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (2 / (2 * Real.log φ))
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := by
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := sqrt5_ne_zero
  have hl : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  rw [inv_div]
  field_simp
  nlinarith [sq5]

end GoldenAmplitude

/-! ## 6. Axiom audit -/

/-! ## 7. Step 4 of Theorem 13.1: summation over the orbits

`Φ(T) = Σ_{v ∈ C, η(v) < T} Q(v)^{-3}` is the paper's one-cone chamber sum.  The
reorganisation of the double sum as `Σ_{d ∈ D} Σ_{k : η(M^k d) < T}` is finite at
every `T`, but the paper's error analysis is what controls it.  This file proves the
*assembly*: given (A2) summability of `Σ_d Q_∞(d)^{-3}` and (A3) the per-orbit tail
bound with a summable majorant `C`, the remainder `Φ(T) − (T/Δ)Σ_d Q_∞(d)^{-3}` is
bounded by a constant that does not depend on `T`. -/

namespace GoldenAmplitude

open scoped BigOperators

/-- `Δ = 2 log φ`, the rapidity spacing (12.4). -/
noncomputable def Delta : ℝ := 2 * Real.log φ

theorem Delta_pos : 0 < Delta := by
  have h := Real.log_pos one_lt_phi
  simp only [Delta]; linarith

theorem Delta_ne_zero : Delta ≠ 0 := ne_of_gt Delta_pos

/-- The fundamental domain `D` of the paper, as a subtype: the rays of Step 4. -/
def Ray : Type := {d : ℤ × ℤ // Fund d}

instance : Countable Ray := by unfold Ray; infer_instance

/-- `n_d(T) = #{k ≥ 0 : η(M^k d) < T}`, read off as the first index at which the
rapidity reaches `T`.  For `d ∈ D` this is finite for every `T` and is the paper's
count of (12.4). -/
noncomputable def orbitCount (T : ℝ) (d : ℤ × ℤ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, T ≤ eta (M^[k] d) then Nat.find h else 0

/-- The finite sum along an orbit: `Σ_{k < n_d(T)} Q_k^{-3}`. -/
noncomputable def orbitSum (T : ℝ) (d : ℤ × ℤ) : ℝ :=
  ∑ k ∈ Finset.range (orbitCount T d), (Q (M^[k] d))⁻¹ ^ 3

/-- The summand of the orbit-organised chamber sum. -/
noncomputable def orbitTerm (T : ℝ) (d : Ray) (k : ℕ) : ℝ :=
  if eta (M^[k] d.val) < T then (Q (M^[k] d.val))⁻¹ ^ 3 else 0

/-- The paper's one-cone chamber sum `Φ(T) = Σ_{q ≥ 1} Σ_{p > φq, η(p,q) < T} (p² − φ²q²)^{-3}`. -/
noncomputable def chamberSum (T : ℝ) : ℝ := by
  classical
  exact ∑' (v : ℤ × ℤ), if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0

/-! ### 7.1 The count `n_d(T)`, uniformly in the orbit -/

/-- For a chamber point, `{k : η(M^k d) < T}` is the initial segment `{k < n_d(T)}`,
for every real `T` (both when `T` is above and when it is below `η(d)`). -/
theorem orbitCount_spec {d : ℤ × ℤ} (hd : Chamber d) (T : ℝ) :
    ∀ k : ℕ, eta (M^[k] d) < T ↔ k < orbitCount T d := by
  classical
  have hmono : ∀ j k : ℕ, j ≤ k → eta (M^[j] d) ≤ eta (M^[k] d) :=
    fun j k hjk => (eta_strictMono hd).monotone hjk
  rcases lt_or_ge (eta d) T with hT | hT
  · -- `T` above `η(d)`: use the counting law `count_bounds`
    obtain ⟨n, hn, -, -⟩ := count_bounds hd hT
    have hlt : ¬ (eta (M^[n] d) < T) := by
      rw [hn n]; exact lt_irrefl n
    have hex : ∃ k : ℕ, T ≤ eta (M^[k] d) := ⟨n, not_lt.mp hlt⟩
    have hfind : orbitCount T d = Nat.find hex := by
      simp only [orbitCount, dif_pos hex]
    have hle1 : Nat.find hex ≤ n := Nat.find_min' hex (not_lt.mp hlt)
    have hle2 : n ≤ Nat.find hex := by
      by_contra hcon
      push Not at hcon
      exact (not_lt.mpr (Nat.find_spec hex)) ((hn (Nat.find hex)).mpr hcon)
    have hfn : orbitCount T d = n := by rw [hfind]; omega
    intro k; rw [hfn]; exact hn k
  · -- `T` at or below `η(d)`: nothing is counted
    have h0 : eta (M^[0] d) = eta d := by simp
    have hex : ∃ k : ℕ, T ≤ eta (M^[k] d) := ⟨0, by rw [h0]; exact hT⟩
    have hfind : orbitCount T d = Nat.find hex := by
      simp only [orbitCount, dif_pos hex]
    have hzero : orbitCount T d = 0 := by
      rw [hfind]
      have : Nat.find hex ≤ 0 := Nat.find_min' hex (by rw [h0]; exact hT)
      omega
    intro k
    rw [hzero]
    constructor
    · intro hk
      exact absurd hk (not_lt.mpr (le_trans hT (by rw [← h0]; exact hmono 0 k (Nat.zero_le k))))
    · intro hk
      exact absurd hk (by omega)

/-- The fibre sum over the orbit is the finite `orbitSum`, because the summand
vanishes beyond the cutoff. -/
theorem tsum_orbitTerm (T : ℝ) (d : Ray) :
    ∑' k : ℕ, orbitTerm T d k = orbitSum T d.val := by
  have hzero : ∀ k ∉ Finset.range (orbitCount T d.val), orbitTerm T d k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hnot : ¬ eta (M^[k] d.val) < T := by
      intro h
      exact absurd ((orbitCount_spec d.2.chamber T k).mp h) (by omega)
    simp only [orbitTerm, if_neg hnot]
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_range] at hk
  simp only [orbitTerm, if_pos ((orbitCount_spec d.2.chamber T k).mpr hk)]

/-! ### 7.2 The rapidity is bounded on the fundamental domain -/

/-- **Uniform bound on the rapidities of the fundamental domain**: for `d ∈ D`,
`1 ≤ z ≤ (2+φ)/(2−φ)`, hence `0 ≤ η(d) ≤ ½log((2+φ)/(2−φ))`.  This is the
`O(1)` of (12.4) that is uniform in `d`; it is what makes the count error
`n_d(T) − (T−η_d)/Δ` bounded uniformly (A4's use of A3). -/
theorem eta_fund_bounds {d : ℤ × ℤ} (hd : Fund d) :
    0 ≤ eta d ∧ eta d ≤ Real.log ((2 + φ) / (2 - φ)) / 2 := by
  have hch := hd.chamber
  have hX := X_pos_of_chamber hch
  have hA := A_pos_of_chamber hch
  have hq : (1 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast hd.1
  have hp : 2 * (d.2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast hd.2
  have h2m : (0 : ℝ) < 2 - φ := by linarith [phi_lt_two]
  have h2p : (0 : ℝ) < 2 + φ := by linarith [phi_pos]
  have hkey : X d * (2 + φ) - A d * (2 - φ) = 2 * φ * ((d.1 : ℝ) - 2 * (d.2 : ℝ)) := by
    simp only [X, A]; ring
  have hZpos : 0 < Z d := Z_pos_of_chamber hch
  constructor
  · have h1 : X d ≤ A d := by simp only [X, A]; nlinarith [phi_pos, hq]
    have hZ1 : 1 ≤ Z d := by
      rw [Z, le_div_iff₀ hX]; linarith
    have := Real.log_nonneg hZ1
    simp only [eta]; linarith
  · have hmul : 0 ≤ 2 * φ * ((d.1 : ℝ) - 2 * (d.2 : ℝ)) :=
      mul_nonneg (by linarith [phi_pos]) (by linarith)
    have hle : A d * (2 - φ) ≤ X d * (2 + φ) := by linarith [hkey, hmul]
    have hZle : Z d ≤ (2 + φ) / (2 - φ) := by
      rw [Z, div_le_div_iff₀ hX h2m]
      linarith
    have hl := Real.log_le_log hZpos hZle
    simp only [eta]; linarith

/-- The uniform rapidity bound of the fundamental domain, as a constant. -/
noncomputable def etaBound : ℝ := Real.log ((2 + φ) / (2 - φ)) / 2

theorem eta_fund_abs_le (d : Ray) : |eta d.val| ≤ etaBound := by
  have h := eta_fund_bounds d.2
  have h0 : 0 ≤ etaBound := h.1.trans h.2
  rw [abs_le]
  exact ⟨by linarith [h.1], h.2⟩

theorem phi_pow_four : φ ^ 4 = 3 * φ + 2 := by
  have h2 : φ ^ 2 = φ + 1 := phi_sq'
  have h : φ ^ 4 = (φ ^ 2) ^ 2 := by ring
  rw [h, h2]
  linear_combination h2

theorem phi_pow_eight : φ ^ 8 = 21 * φ + 13 := by
  have h2 : φ ^ 2 = φ + 1 := phi_sq'
  have h : φ ^ 8 = (φ ^ 4) ^ 2 := by ring
  rw [h, phi_pow_four]
  linear_combination 9 * h2

theorem etaBound_lt_two_Delta : etaBound < 2 * Delta := by
  -- `e^{2Δ} = φ⁴`, so it suffices that `(2+φ)/(2−φ) < φ^8`
  have h2m : (0 : ℝ) < 2 - φ := by linarith [phi_lt_two]
  have h2 : φ ^ 2 = φ + 1 := phi_sq'
  have hkey : (21 * φ + 13) * (2 - φ) - (2 + φ) = 7 * φ + 3 := by
    linear_combination (-21) * h2
  have hR : (2 + φ) / (2 - φ) < φ ^ 8 := by
    rw [div_lt_iff₀ h2m, phi_pow_eight]
    nlinarith [hkey, phi_pos]
  have hpos : (0 : ℝ) < (2 + φ) / (2 - φ) :=
    div_pos (by linarith [phi_pos]) h2m
  have hlog : Real.log ((2 + φ) / (2 - φ)) < Real.log (φ ^ 8) :=
    Real.log_lt_log hpos hR
  rw [Real.log_pow] at hlog
  have hl : 0 < Real.log φ := Real.log_pos one_lt_phi
  simp only [etaBound, Delta]
  push_cast at hlog
  linarith

/-- **The count error is bounded uniformly in the orbit**: for every `d ∈ D` and
every `T ≥ 1`, `|n_d(T) − (T − η_d)/Δ| ≤ 2`.  (The paper's (12.4); the case
`η_d ≥ T` — only possible for `T` below the threshold `½log((2+φ)/(2−φ))` — is
handled by the uniform rapidity bound, which is why the statement holds down to
`T = 1` rather than only for `T ≥ 1.1242`.) -/
theorem orbitCount_count_error (d : Ray) {T : ℝ} (hT : 1 ≤ T) :
    |(orbitCount T d.val : ℝ) - (T - eta d.val) / Delta| ≤ 2 := by
  rcases lt_or_ge (eta d.val) T with hlt | hge
  · obtain ⟨n, hn, hlow, hhigh⟩ := count_bounds d.2.chamber hlt
    have hlt' : ¬ (eta (M^[n] d.val) < T) := by rw [hn n]; exact lt_irrefl n
    have hex : ∃ k : ℕ, T ≤ eta (M^[k] d.val) := ⟨n, not_lt.mp hlt'⟩
    have hfind : orbitCount T d.val = Nat.find hex := by simp only [orbitCount, dif_pos hex]
    have hle1 : Nat.find hex ≤ n := Nat.find_min' hex (not_lt.mp hlt')
    have hle2 : n ≤ Nat.find hex := by
      by_contra hcon
      push Not at hcon
      exact (not_lt.mpr (Nat.find_spec hex)) ((hn (Nat.find hex)).mpr hcon)
    have hfn : orbitCount T d.val = n := by rw [hfind]; omega
    rw [hfn, abs_le]
    simp only [Delta]
    constructor <;> linarith
  · -- `η_d ≥ T`: the count is zero and `(T − η_d)/Δ` is small
    have h0 : eta (M^[0] d.val) = eta d.val := by simp
    have hex : ∃ k : ℕ, T ≤ eta (M^[k] d.val) := ⟨0, by rw [h0]; exact hge⟩
    have hzero : orbitCount T d.val = 0 := by
      simp only [orbitCount, dif_pos hex]
      have : Nat.find hex ≤ 0 := Nat.find_min' hex (by rw [h0]; exact hge)
      omega
    rw [hzero, Nat.cast_zero, zero_sub]
    have hnn : (0 : ℝ) ≤ (eta d.val - T) / Delta :=
      div_nonneg (by linarith) (le_of_lt Delta_pos)
    have hsub : -((T - eta d.val) / Delta) = (eta d.val - T) / Delta := by ring
    rw [hsub, abs_of_nonneg hnn, div_le_iff₀ Delta_pos]
    have hB' : eta d.val ≤ etaBound := (abs_le.mp (eta_fund_abs_le d)).2
    have := etaBound_lt_two_Delta
    linarith


/-! ### 7.3 The chamber as `ℕ × D`, via Step 2's normal form -/

/-- The parametrisation `(k, d) ↦ M^k d` of the chamber by `ℕ × D`. -/
def orbitMap (w : ℕ × Ray) : {v : ℤ × ℤ // Chamber v} :=
  ⟨M^[w.1] w.2.val, iter_chamber w.2.2.chamber w.1⟩

theorem orbitMap_injective : Function.Injective orbitMap := by
  rintro ⟨k, d⟩ ⟨k', d'⟩ h
  simp only [orbitMap, Subtype.mk.injEq] at h
  obtain ⟨rfl, hdd⟩ := fund_iter_unique d.2 d'.2 h
  rw [show d = d' from Subtype.ext hdd]

theorem orbitMap_surjective : Function.Surjective orbitMap := by
  rintro ⟨v, hv⟩
  obtain ⟨k, d, hd, hvd⟩ := exists_fund_iter v hv
  refine ⟨(k, ⟨d, hd⟩), ?_⟩
  exact Subtype.ext (by simp only [orbitMap]; exact hvd.symm)

/-- **Step 2's normal form is a bijection** `ℕ × D ≃ C`: this is equation (12.1)
read as a reindexing device. -/
noncomputable def orbitEquiv : ℕ × Ray ≃ {v : ℤ × ℤ // Chamber v} :=
  Equiv.ofBijective orbitMap ⟨orbitMap_injective, orbitMap_surjective⟩

theorem orbitEquiv_apply (w : ℕ × Ray) : (orbitEquiv w).val = M^[w.1] w.2.val := rfl

/-- The chamber sum over `ℤ²` is the sum over the chamber subtype: the terms outside
the chamber are zero. -/
theorem chamberSum_eq_subtype (T : ℝ) :
    chamberSum T = ∑' (v : {v : ℤ × ℤ // Chamber v}),
      (if eta v.val < T then (Q v.val)⁻¹ ^ 3 else 0) := by
  classical
  have hind : (∑' (v : {v : ℤ × ℤ // Chamber v}),
        (if eta v.val < T then (Q v.val)⁻¹ ^ 3 else 0))
      = ∑' (v : ℤ × ℤ),
          {w : ℤ × ℤ | Chamber w}.indicator
            (fun w => if eta w < T then (Q w)⁻¹ ^ 3 else 0) v :=
    tsum_subtype {w : ℤ × ℤ | Chamber w} (fun w => if eta w < T then (Q w)⁻¹ ^ 3 else 0)
  rw [chamberSum, hind]
  refine tsum_congr (fun v => ?_)
  simp only [Set.indicator, Set.mem_setOf_eq]
  by_cases hv : Chamber v <;> simp [hv]

/-- **The chamber sum is the orbit sum**: `Φ(T) = Σ_{d ∈ D} Σ_{k : η(M^k d) < T} Q_k^{-3}`,
the reassociation that Step 4 performs. -/
theorem chamberSum_eq_tsum_orbitMap (T : ℝ) :
    chamberSum T = ∑' (w : ℕ × Ray), orbitTerm T w.2 w.1 := by
  classical
  have key : ∀ w : ℕ × Ray,
      (fun v : {v : ℤ × ℤ // Chamber v} => if eta v.val < T then (Q v.val)⁻¹ ^ 3 else 0)
        (orbitEquiv w) = orbitTerm T w.2 w.1 := by
    intro w
    simp only [orbitEquiv_apply]
    by_cases h : eta (M^[w.1] w.2.val) < T <;> simp [orbitTerm, h]
  calc chamberSum T
      = ∑' (v : {v : ℤ × ℤ // Chamber v}), (if eta v.val < T then (Q v.val)⁻¹ ^ 3 else 0) :=
        chamberSum_eq_subtype T
    _ = ∑' (w : ℕ × Ray),
          (fun v : {v : ℤ × ℤ // Chamber v} => if eta v.val < T then (Q v.val)⁻¹ ^ 3 else 0)
            (orbitEquiv w) :=
        (Equiv.tsum_eq orbitEquiv _).symm
    _ = ∑' (w : ℕ × Ray), orbitTerm T w.2 w.1 := tsum_congr key

/-! ### 7.4 The ray weight `a_d = Q_∞(d)^{-3}`, and the summability of the orbit sums -/

/-- The weight of a ray: `a_d = Q_∞(d)^{-3}`, the limit weight of (12.3). -/
noncomputable def aQ (d : Ray) : ℝ := (Qinf d.val)⁻¹ ^ 3

/-- The weight `Q` is positive on the chamber. -/
theorem Q_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < Q v := by
  rw [Q_eq_A_mul_X]
  exact mul_pos (A_pos_of_chamber h) (X_pos_of_chamber h)

theorem aQ_nonneg (d : Ray) : 0 ≤ aQ d :=
  pow_nonneg (le_of_lt (inv_pos.mpr (Qinf_pos d.2.chamber))) 3

theorem orbitTerm_nonneg (T : ℝ) (d : Ray) (k : ℕ) : 0 ≤ orbitTerm T d k := by
  by_cases h : eta (M^[k] d.val) < T
  · simp only [orbitTerm, if_pos h]
    exact pow_nonneg (le_of_lt (inv_pos.mpr (Q_pos_of_chamber (iter_chamber d.2.chamber k)))) 3
  · simp only [orbitTerm, if_neg h]; exact le_refl 0

/-- The summand of an orbit vanishes past the cutoff `n_d(T)`. -/
theorem orbitTerm_eq_zero {T : ℝ} {d : Ray} {k : ℕ} (hk : orbitCount T d.val ≤ k) :
    orbitTerm T d k = 0 := by
  have hnot : ¬ eta (M^[k] d.val) < T := by
    intro h
    exact absurd ((orbitCount_spec d.2.chamber T k).mp h) (by omega)
  simp only [orbitTerm, if_neg hnot]

theorem summable_orbitTerm_fibre (T : ℝ) (d : Ray) :
    Summable fun k : ℕ => orbitTerm T d k :=
  summable_of_ne_finset_zero (s := Finset.range (orbitCount T d.val))
    (fun k hk => orbitTerm_eq_zero (by simpa using hk))

/-- **The tail bound of A3, absorbed**: `|Q_k^{-3} − Q_∞^{-3}|` summed over the orbit
of `d` is at most `C d`, and the finite `n_d(T)`-fold sum of the limiting weight differs
from the finite orbit sum by at most `C d`.  This is the per-ray input (A3) in the form
the assembly uses.  The `T`-dependent part `n_d(T) Q_∞(d)^{-3}` is handled separately by
`orbitCount_count_error`. -/
theorem abs_orbitSum_sub_le (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d) {T : ℝ} (hT : 1 ≤ T) (d : Ray)
    (hA3d : eta d.val < T → |orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d| ≤ C d) :
    |orbitSum T d.val - T / Delta * aQ d| ≤ C d + (etaBound / Delta + 2) * aQ d := by
  rcases lt_or_ge (eta d.val) T with hlt | hge
  swap
  · -- `η_d ≥ T`: the orbit contributes nothing and `T/Δ ≤ η*/Δ`
    have h0 : eta (M^[0] d.val) = eta d.val := by simp
    have hex : ∃ k : ℕ, T ≤ eta (M^[k] d.val) := ⟨0, by rw [h0]; exact hge⟩
    have hzero : orbitCount T d.val = 0 := by
      simp only [orbitCount, dif_pos hex]
      have : Nat.find hex ≤ 0 := Nat.find_min' hex (by rw [h0]; exact hge)
      omega
    have hsum0 : orbitSum T d.val = 0 := by simp [orbitSum, hzero]
    rw [hsum0, zero_sub]
    have ha := aQ_nonneg d
    have hD : 0 < Delta := Delta_pos
    have hB : eta d.val ≤ etaBound := (abs_le.mp (eta_fund_abs_le d)).2
    have hTle : T ≤ etaBound := le_trans hge hB
    have hdiv : T / Delta ≤ etaBound / Delta := div_le_div_of_nonneg_right hTle hD.le
    have hmul : T / Delta * aQ d ≤ etaBound / Delta * aQ d := mul_le_mul_of_nonneg_right hdiv ha
    have hnon : |-(T / Delta * aQ d)| = T / Delta * aQ d := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) hD.le) ha)]
    rw [hnon]
    have h2 : (0 : ℝ) ≤ 2 * aQ d := mul_nonneg (by norm_num) ha
    linarith [hC0 d, hmul, h2]
  have hcnt := orbitCount_count_error d hT
  have heta := eta_fund_abs_le d
  have hD : 0 < Delta := Delta_pos
  have hne : |(orbitCount T d.val : ℝ) - T / Delta| ≤ 2 + etaBound / Delta := by
    have h1 : (orbitCount T d.val : ℝ) - T / Delta
        = ((orbitCount T d.val : ℝ) - (T - eta d.val) / Delta) - eta d.val / Delta := by
      field_simp
      ring
    rw [h1]
    have h2 : |eta d.val / Delta| ≤ etaBound / Delta := by
      rw [abs_div, abs_of_pos hD]
      exact div_le_div_of_nonneg_right heta (le_of_lt hD)
    calc |((orbitCount T d.val : ℝ) - (T - eta d.val) / Delta) - eta d.val / Delta|
        ≤ |(orbitCount T d.val : ℝ) - (T - eta d.val) / Delta| + |eta d.val / Delta| :=
          abs_sub _ _
      _ ≤ 2 + etaBound / Delta := by linarith
  have hkey : orbitSum T d.val - T / Delta * aQ d
      = (orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d)
        + ((orbitCount T d.val : ℝ) - T / Delta) * aQ d := by ring
  rw [hkey]
  have ha := aQ_nonneg d
  have hB : |((orbitCount T d.val : ℝ) - T / Delta) * aQ d| ≤ (2 + etaBound / Delta) * aQ d := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right hne ha
  linarith [abs_add_le (orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d)
    (((orbitCount T d.val : ℝ) - T / Delta) * aQ d), hA3d hlt, hB]

/-- The orbit sums are summable over the rays: the `T`-dependent majorant
`(T/Δ + η*/Δ + 2)·aQ + C` is summable by (A2) and (A3). -/
theorem summable_orbitSum (hA2 : Summable aQ) (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d)
    (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d| ≤ C d)
    {T : ℝ} (hT : 1 ≤ T) : Summable fun d : Ray => orbitSum T d.val := by
  have hD : 0 < Delta := Delta_pos
  have hmaj : Summable fun d : Ray => C d + (etaBound / Delta + 2) * aQ d :=
    hC.add (hA2.mul_left _)
  have hnonneg : ∀ d : Ray, 0 ≤ |orbitSum T d.val - T / Delta * aQ d| := fun d => abs_nonneg _
  have habs : Summable fun d : Ray => |orbitSum T d.val - T / Delta * aQ d| :=
    Summable.of_nonneg_of_le hnonneg (fun d => abs_orbitSum_sub_le C hC0 hT d (hA3 d T hT)) hmaj
  have h1 : Summable fun d : Ray => orbitSum T d.val - T / Delta * aQ d :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using habs)
  have h2 : Summable fun d : Ray => T / Delta * aQ d := hA2.mul_left _
  exact (h1.add h2).congr (fun d => by ring)

/-- **The reassociation `Φ(T) = Σ_{d ∈ D} Σ_{k < n_d(T)} Q_k^{-3}`** (Step 4's first
move), together with summability over the rays. -/
theorem chamberSum_eq_tsum_orbitSum (hA2 : Summable aQ) (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d)
    (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d| ≤ C d)
    {T : ℝ} (hT : 1 ≤ T) :
    chamberSum T = ∑' d : Ray, orbitSum T d.val := by
  classical
  have hprod : Summable (fun p : Ray × ℕ => orbitTerm T p.1 p.2) := by
    refine (summable_prod_of_nonneg (fun p => orbitTerm_nonneg T p.1 p.2)).mpr ⟨?_, ?_⟩
    · exact fun d => summable_orbitTerm_fibre T d
    · exact (summable_orbitSum hA2 C hC0 hC hA3 hT).congr (fun d => (tsum_orbitTerm T d).symm)
  calc chamberSum T
      = ∑' (w : ℕ × Ray), orbitTerm T w.2 w.1 := chamberSum_eq_tsum_orbitMap T
    _ = ∑' (p : Ray × ℕ), orbitTerm T p.1 p.2 :=
        Equiv.tsum_eq (Equiv.prodComm ℕ Ray) (fun p : Ray × ℕ => orbitTerm T p.1 p.2)
    _ = ∑' (d : Ray) (k : ℕ), orbitTerm T d k := hprod.tsum_prod
    _ = ∑' d : Ray, orbitSum T d.val := tsum_congr (fun d => tsum_orbitTerm T d)

/-! ### 7.5 The assembly of Step 4 -/

theorem summable_abs_orbitSum_sub (hA2 : Summable aQ) (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d)
    (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d| ≤ C d)
    {T : ℝ} (hT : 1 ≤ T) :
    Summable fun d : Ray => |orbitSum T d.val - T / Delta * aQ d| :=
  Summable.of_nonneg_of_le (fun d => abs_nonneg _)
    (fun d => abs_orbitSum_sub_le C hC0 hT d (hA3 d T hT)) (hC.add (hA2.mul_left _))

/-- **The explicit constant of Step 4**: for `T ≥ 1`,
`|Φ(T) − (T/Δ)S| ≤ Σ_d C(d) + (η*/Δ + 2)·S`. -/
theorem step4_assembly_bound
    (hA2 : Summable fun d : Ray => (Qinf d.val)⁻¹ ^ 3)
    (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d) (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * (Qinf d.val)⁻¹ ^ 3| ≤ C d) :
    ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)|
        ≤ (∑' d : Ray, C d) + (etaBound / Delta + 2) * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) := by
  classical
  · intro T hT
    have hsum : Summable fun d : Ray => orbitSum T d.val := summable_orbitSum hA2 C hC0 hC hA3 hT
    have hSsum : Summable fun d : Ray => T / Delta * (Qinf d.val)⁻¹ ^ 3 := hA2.mul_left _
    have habs := summable_abs_orbitSum_sub hA2 C hC0 hC hA3 hT
    have hmaj : Summable fun d : Ray => C d + (etaBound / Delta + 2) * (Qinf d.val)⁻¹ ^ 3 :=
      hC.add (hA2.mul_left _)
    have hdiff : ∑' d : Ray, (orbitSum T d.val - T / Delta * (Qinf d.val)⁻¹ ^ 3)
        = chamberSum T - T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) := by
      rw [(hsum.hasSum.sub hSsum.hasSum).tsum_eq,
        chamberSum_eq_tsum_orbitSum hA2 C hC0 hC hA3 hT, tsum_mul_left]
    calc |chamberSum T - T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)|
        = |∑' d : Ray, (orbitSum T d.val - T / Delta * (Qinf d.val)⁻¹ ^ 3)| := by rw [hdiff]
      _ ≤ ∑' d : Ray, |orbitSum T d.val - T / Delta * (Qinf d.val)⁻¹ ^ 3| := by
          have h1 := norm_tsum_le_tsum_norm (f := fun d : Ray =>
            orbitSum T d.val - T / Delta * (Qinf d.val)⁻¹ ^ 3)
            (by simpa only [Real.norm_eq_abs, aQ] using habs)
          simpa only [Real.norm_eq_abs, aQ] using h1
      _ ≤ ∑' d : Ray, (C d + (etaBound / Delta + 2) * (Qinf d.val)⁻¹ ^ 3) :=
          Summable.tsum_le_tsum (fun d => abs_orbitSum_sub_le C hC0 hT d (hA3 d T hT)) habs hmaj
      _ = (∑' d : Ray, C d) + (etaBound / Delta + 2) * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) := by
          rw [(hC.hasSum.add (hA2.mul_left (etaBound / Delta + 2)).hasSum).tsum_eq, tsum_mul_left]

/-- **Theorem 13.1, Step 4, equation (12.5) — the assembly.**

Let `Φ` be the one-cone chamber sum `Φ(T) = Σ_{v ∈ C, η(v) < T} Q(v)^{-3}`, `Δ = 2 log φ`,
and `S = Σ_{d ∈ D} Q_∞(d)^{-3}`.  Assume

* **(A2)** `S` converges: `Summable (fun d : D ↦ Q_∞(d)^{-3})`, and
* **(A3)** the per-orbit tail bound `|Σ_{k<n_d(T)} Q_k^{-3} − n_d(T)Q_∞(d)^{-3}| ≤ C(d)`
  for `T ≥ 1`, with `C ≥ 0` summable over the rays.

Then `|Φ(T) − (T/Δ)·S|` is bounded by a constant *independent of `T`*, for every `T ≥ 1`:
the remainder is at most `Σ_d C(d) + (η*/Δ + 2)·S`, where `η* = ½log((2+φ)/(2−φ))` is the
uniform rapidity bound on the fundamental domain.  The count error `|n_d(T) − (T−η_d)/Δ| ≤ 2`
of (12.4) is what produces the `2`. -/
theorem step4_assembly
    (hA2 : Summable fun d : Ray => (Qinf d.val)⁻¹ ^ 3)
    (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d) (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * (Qinf d.val)⁻¹ ^ 3| ≤ C d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)| ≤ C₀ := by
  classical
  refine ⟨(∑' d : Ray, C d) + (etaBound / Delta + 2) * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3), ?_,
    step4_assembly_bound hA2 C hC0 hC hA3⟩
  have h1 : 0 ≤ ∑' d : Ray, C d := tsum_nonneg hC0
  have h2 : 0 ≤ ∑' d : Ray, (Qinf d.val)⁻¹ ^ 3 := tsum_nonneg (fun d => aQ_nonneg d)
  have h3 : (0 : ℝ) ≤ etaBound / Delta + 2 := by
    have hD : 0 < Delta := Delta_pos
    have hB : 0 ≤ etaBound := by
      have hmem : Fund (2, 1) := by norm_num [Fund]
      have h1 : |eta (2, 1)| ≤ etaBound := eta_fund_abs_le ⟨(2, 1), hmem⟩
      linarith [abs_nonneg (eta (2, 1))]
    positivity
  nlinarith

/-! ### 7.6 (12.5) in the paper's normalised form, and the amplitude limit -/

/-- The norm form of a ray is positive: `N(d) ≥ q² ≥ 1`. -/
theorem Nform_pos_fund {d : ℤ × ℤ} (hd : Fund d) : 0 < Nform d := by
  have hq : (1 : ℤ) ≤ d.2 := hd.1
  have hsq : d.2 ^ 2 ≤ Nform d := Fund.q_sq_le hd rfl
  nlinarith

/-- **Equation (12.5), the second equality**: the orbit sum `Σ_d Q_∞(d)^{-3}` is
`(2φ/√5)^{-3} Σ_d N(d)^{-3}`, by `Q_∞ = (2φ/√5)N` of (12.3). -/
theorem tsum_Qinf_cube_eq :
    (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)
      = (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * ∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3 := by
  rw [← tsum_mul_left]
  refine tsum_congr (fun d => ?_)
  exact Qinf_cube_eq (hN := ne_of_gt (by exact_mod_cast Nform_pos_fund d.2))

/-- If the ray sum converges in the norm-form (the shape A2 delivers from the fibre
count), it converges in the `Q_∞`-form used by the assembly. -/
theorem summable_aQ_of_summable_Nform
    (h : Summable fun d : Ray => (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3) :
    Summable fun d : Ray => (Qinf d.val)⁻¹ ^ 3 := by
  refine (h.mul_left ((2 * φ / Real.sqrt 5)⁻¹ ^ 3)).congr (fun d => ?_)
  exact (Qinf_cube_eq (hN := ne_of_gt (by exact_mod_cast Nform_pos_fund d.2))).symm

/-- **Theorem 13.1, Step 4, equation (12.5) — the paper's form.**

With the analytic inputs (A2) and (A3) as hypotheses, the one-cone chamber sum satisfies
`Φ(T) = (T/Δ)·(2φ/√5)^{-3}·Σ_{d∈D} N(d)^{-3} + O(1)`, the remainder being bounded by a
constant independent of `T` for all `T ≥ 1`. -/
theorem step4_assembly_Nform
    (hA2 : Summable fun d : Ray => (Qinf d.val)⁻¹ ^ 3)
    (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d) (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * (Qinf d.val)⁻¹ ^ 3| ≤ C d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / Delta * ((2 * φ / Real.sqrt 5)⁻¹ ^ 3
        * ∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3)| ≤ C₀ := by
  obtain ⟨C₀, hC₀, h⟩ := step4_assembly hA2 C hC0 hC hA3
  refine ⟨C₀, hC₀, fun T hT => ?_⟩
  rw [← tsum_Qinf_cube_eq]
  exact h T hT

/-- The paper's form of (12.5) with (A2) supplied in the norm-form `Σ_d N(d)^{-3}`. -/
theorem step4_assembly_Nform_input
    (hA2 : Summable fun d : Ray => (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3)
    (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d) (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * (Qinf d.val)⁻¹ ^ 3| ≤ C d) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / Delta * ((2 * φ / Real.sqrt 5)⁻¹ ^ 3
        * ∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3)| ≤ C₀ :=
  step4_assembly_Nform (summable_aQ_of_summable_Nform hA2) C hC0 hC hA3

/-- **The amplitude limit of Step 4**: `Φ(T)/T → (1/Δ)·Σ_{d∈D} Q_∞(d)^{-3}`, i.e. the
one-cone sum has the limit the theorem claims, with the `O(1)` remainder of the assembly
providing the convergence. -/
theorem chamberSum_div_tendsto
    (hA2 : Summable fun d : Ray => (Qinf d.val)⁻¹ ^ 3)
    (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d) (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * (Qinf d.val)⁻¹ ^ 3| ≤ C d) :
    Tendsto (fun T : ℝ => chamberSum T / T) atTop
      (𝓝 ((∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) / Delta)) := by
  obtain ⟨C₀, -, hbound⟩ := step4_assembly hA2 C hC0 hC hA3
  have hS := tsum_Qinf_cube_eq
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr ?_
  have h1 : Tendsto (fun T : ℝ => C₀ / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have key : ∀ T : ℝ, 1 ≤ T →
      ‖chamberSum T / T - (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) / Delta‖ ≤ C₀ / T := by
    intro T hT
    have hTpos : 0 < T := by linarith
    have hsub : chamberSum T / T - (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) / Delta
        = (chamberSum T - T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)) / T := by
      field_simp
    calc ‖chamberSum T / T - (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) / Delta‖
        = |chamberSum T / T - (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3) / Delta| := Real.norm_eq_abs _
      _ = |chamberSum T - T / Delta * (∑' d : Ray, (Qinf d.val)⁻¹ ^ 3)| / T := by
          rw [hsub, abs_div, abs_of_pos hTpos]
      _ ≤ C₀ / T := div_le_div_of_nonneg_right (hbound T hT) hTpos.le
  refine squeeze_zero_norm' (a := fun T : ℝ => C₀ / T) ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  simpa using key T hT


/-! ### 7.7 Non-vacuity: `Φ(T) > 0` -/

/-- A chamber point of small rapidity: `(5,1) ∈ D` and `z < 7/3`, so `η(5,1) < 1`. -/
theorem eta_five_one_lt_one : eta (5, 1) < 1 := by
  have hch : Chamber (5, 1) := by
    refine ⟨by norm_num, ?_⟩
    have := phi_lt_two
    push_cast
    linarith
  have hX : 0 < X (5, 1) := X_pos_of_chamber hch
  have hA : 0 < A (5, 1) := A_pos_of_chamber hch
  have hz : Z (5, 1) < 4 := by
    rw [Z, div_lt_iff₀ hX]
    simp only [A, X]
    push_cast
    nlinarith [phi_lt_two, phi_pos]
  have hlog : Real.log (Z (5, 1)) < 2 := by
    have h1 : Real.log (Z (5, 1)) < Real.log 4 := Real.log_lt_log (Z_pos_of_chamber hch) hz
    have h2 : Real.log 4 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h : (2:ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hexp : Real.exp 2 = (Real.exp 1)^2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp]
      nlinarith [h, Real.exp_pos 1]
    linarith
  have := hlog
  simp only [eta]
  linarith

/-- The orbit sum of a ray is nonnegative. -/
theorem orbitSum_nonneg (T : ℝ) (d : Ray) : 0 ≤ orbitSum T d.val :=
  Finset.sum_nonneg (fun k _ => pow_nonneg
    (le_of_lt (inv_pos.mpr (Q_pos_of_chamber (iter_chamber d.2.chamber k)))) 3)

/-- The orbit sum of a ray is positive as soon as the cutoff is above its rapidity. -/
theorem orbitSum_pos {d : Ray} {T : ℝ} (h : eta d.val < T) : 0 < orbitSum T d.val := by
  have hmem : 0 < orbitCount T d.val := by
    refine (orbitCount_spec d.2.chamber T 0).mp ?_
    simpa using h
  have h0mem : (0:ℕ) ∈ Finset.range (orbitCount T d.val) := Finset.mem_range.mpr hmem
  have hterm : 0 < (Q (M^[0] d.val))⁻¹ ^ 3 := by
    simpa using pow_pos (inv_pos.mpr (Q_pos_of_chamber (iter_chamber d.2.chamber 0))) 3
  have hle : (Q (M^[0] d.val))⁻¹ ^ 3 ≤ orbitSum T d.val :=
    Finset.single_le_sum (f := fun k => (Q (M^[k] d.val))⁻¹ ^ 3)
      (fun i _ => pow_nonneg (le_of_lt (inv_pos.mpr (Q_pos_of_chamber (iter_chamber d.2.chamber i)))) 3)
      h0mem
  linarith

/-- **`Φ(T)` is a genuine positive number**: the sum over `ℤ²` is not the `0` that
`tsum` returns for a non-summable family, because it equals the (convergent) sum of the
orbit sums and one of those is positive. -/
theorem chamberSum_pos (hA2 : Summable aQ) (C : Ray → ℝ) (hC0 : ∀ d, 0 ≤ C d)
    (hC : Summable C)
    (hA3 : ∀ (d : Ray) (T : ℝ), 1 ≤ T → eta d.val < T →
      |orbitSum T d.val - (orbitCount T d.val : ℝ) * aQ d| ≤ C d)
    {T : ℝ} (hT : 1 ≤ T) : 0 < chamberSum T := by
  rw [chamberSum_eq_tsum_orbitSum hA2 C hC0 hC hA3 hT]
  have hmem : Fund (5, 1) := by norm_num [Fund]
  have hlt : eta (⟨(5, 1), hmem⟩ : Ray).val < T := lt_of_lt_of_le eta_five_one_lt_one hT
  have hpos : 0 < orbitSum T (⟨(5, 1), hmem⟩ : Ray).val := orbitSum_pos hlt
  have hsum := summable_orbitSum hA2 C hC0 hC hA3 hT
  have hle : orbitSum T (⟨(5, 1), hmem⟩ : Ray).val ≤ ∑' d : Ray, orbitSum T d.val :=
    hsum.le_tsum ⟨(5, 1), hmem⟩ (fun j _ => orbitSum_nonneg T j)
  linarith

end GoldenAmplitude

namespace GoldenAmplitude

/-! ## 7. A3: the per-orbit tail, uniformly in the orbit

Step 4 of Theorem 13.1 needs the orbit sum `Σ_{k<n_d} Q_k^{-3}` replaced by
`n_d · Q_∞(d)^{-3}` with an error that is summable over the orbits `d ∈ D`.
This section proves exactly that, with the explicit majorant
`K · Q(d)^{-3}` (`K = 3·(1/√5)·φ⁴/(φ⁴-1) + 2`), and reduces it to `N(d)^{-3}`. -/

/-- `X ≤ A` on the chamber (`p - φq ≤ p + φq`). -/
theorem X_le_A {v : ℤ × ℤ} (hq : 1 ≤ v.2) : X v ≤ A v := by
  have hqR : (0 : ℝ) ≤ (v.2 : ℝ) := by
    have : (0 : ℤ) ≤ v.2 := by omega
    exact_mod_cast this
  simp only [X, A]
  nlinarith [phi_pos]


/-- On the chamber, `X² ≤ Q`.  This is what turns the geometric majorant into a
power of `Q` alone (paper: "`Q_k ≥ Q_d > 0`"). -/
theorem X_sq_le_Q {v : ℤ × ℤ} (h : Chamber v) : X v ^ 2 ≤ Q v := by
  have hX := X_pos_of_chamber h
  have hXA := X_le_A h.1
  have h1 := mul_le_mul_of_nonneg_left hXA (le_of_lt hX)
  rw [Q_eq_A_mul_X]
  nlinarith

/-- `Q` increases along the orbit, so it is bounded below by `Q d > 0`. -/
theorem Q_le_Q_iter {v : ℤ × ℤ} (k : ℕ) : Q v ≤ Q (M^[k] v) :=
  Q_monotone v (Nat.zero_le k)

/-- `Q_k ≤ Q_∞`. -/
theorem Q_iter_le_Qinf (k : ℕ) (v : ℤ × ℤ) : Q (M^[k] v) ≤ Qinf v := by
  have hp : (0 : ℝ) < φ ^ (4 * k) := by positivity
  have h : 0 ≤ X v ^ 2 * invS5 / φ ^ (4 * k) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt invS5_pos)) (le_of_lt hp)
  rw [Q_iter]
  linarith

/-- **The identity behind (12.3)**: `Q - N = q·x`.  Together with `x > 0` on the
chamber this gives `N(d) ≤ Q(d)` for `d` in the fundamental domain. -/
theorem Q_sub_Nform (v : ℤ × ℤ) : Q v - ((Nform v : ℤ) : ℝ) = (v.2 : ℝ) * X v := by
  obtain ⟨p, q⟩ := v
  simp only [Q, Nform, X]
  push_cast
  rw [phi_sq']
  ring

/-- On the fundamental domain the norm form is at least `q² ≥ 1`. -/
theorem Fund.Nform_pos {d : ℤ × ℤ} (hd : Fund d) : 1 ≤ Nform d := by
  obtain ⟨hq, hpq⟩ := hd
  have hfac : Nform d - d.2 ^ 2 = (d.1 - 2 * d.2) * (d.1 + d.2) := by
    simp only [Nform]; ring
  have h1 : 0 ≤ d.1 - 2 * d.2 := by omega
  have h2 : 0 ≤ d.1 + d.2 := by omega
  have h3 : 0 ≤ (d.1 - 2 * d.2) * (d.1 + d.2) := mul_nonneg h1 h2
  have hq2 : (1 : ℤ) ≤ d.2 ^ 2 := by nlinarith
  linarith

/-- On the fundamental domain `N(d) ≤ Q(d)`. -/
theorem Fund.Nform_le_Q {d : ℤ × ℤ} (hd : Fund d) : ((Nform d : ℤ) : ℝ) ≤ Q d := by
  have hch : Chamber d := hd.chamber
  have hX := X_pos_of_chamber hch
  have hq : (0 : ℝ) < (d.2 : ℝ) := by
    have h1 : (0 : ℤ) < d.2 := by have := hd.1; omega
    exact_mod_cast h1
  have h := Q_sub_Nform d
  nlinarith

/-- **The cubic estimate of Step 4**: `|a⁻³ - b⁻³| ≤ 3(b-a)a⁻⁴` for `0 < a ≤ b`.
(The paper writes `3(Q_∞-Q_k)Q_k^{-4}`; the `a ≤ b` form is the one that survives
the passage to `Q_d`.) -/
theorem inv_cube_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |a⁻¹ ^ 3 - b⁻¹ ^ 3| ≤ 3 * (b - a) * a⁻¹ ^ 4 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hb ha).mpr hab
  have hcube : b⁻¹ ^ 3 ≤ a⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) hba 3
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a⁻¹ ^ 3 - b⁻¹ ^ 3)]
  have hden : (0 : ℝ) < a ^ 3 * b ^ 3 := by positivity
  have key : a⁻¹ ^ 3 - b⁻¹ ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3) := by
    field_simp
    ring
  rw [key]
  have hnum : b ^ 2 + a * b + a ^ 2 ≤ 3 * b ^ 2 := by nlinarith
  have hba' : 0 ≤ b - a := by linarith
  have step1 : (b - a) * (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3)
      ≤ (b - a) * (3 * b ^ 2) / (a ^ 3 * b ^ 3) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    exact mul_le_mul_of_nonneg_left hnum hba'
  refine step1.trans ?_
  have step2 : (b - a) * (3 * b ^ 2) / (a ^ 3 * b ^ 3) ≤ 3 * (b - a) * a⁻¹ ^ 4 := by
    rw [div_le_iff₀ hden]
    have hinv : a⁻¹ ^ 4 * (a ^ 3 * b ^ 3) = b ^ 3 / a := by
      field_simp
    rw [show (3 : ℝ) * (b - a) * a⁻¹ ^ 4 * (a ^ 3 * b ^ 3)
          = 3 * (b - a) * (a⁻¹ ^ 4 * (a ^ 3 * b ^ 3)) from by ring, hinv,
      show (3 : ℝ) * (b - a) * (b ^ 3 / a) = (3 * (b - a) * b ^ 3) / a from by ring,
      le_div_iff₀ ha]
    have h0 : 0 ≤ 3 * (b - a) * b ^ 2 := by
      have h2 : (0 : ℝ) ≤ b ^ 2 := sq_nonneg _
      nlinarith
    have hstep := mul_le_mul_of_nonneg_left hab h0
    calc (b - a) * (3 * b ^ 2) * a = (3 * (b - a) * b ^ 2) * a := by ring
      _ ≤ (3 * (b - a) * b ^ 2) * b := hstep
      _ = 3 * (b - a) * b ^ 3 := by ring
  exact step2

/-- `Σ_{k<n} r^k ≤ (1-r)⁻¹` for `0 ≤ r < 1`. -/
theorem geom_sum_le_inv_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq (ne_of_lt h1)]
  have hneg : r - 1 < 0 := by linarith
  rw [div_le_iff_of_neg hneg]
  have h : (1 - r)⁻¹ * (r - 1) = -1 := by
    have hr1 : r ≠ 1 := ne_of_lt h1
    field_simp
    ring
  rw [h]
  have := pow_nonneg h0 n
  linarith

/-- `X²·Q⁻⁴ ≤ Q⁻³` for `X² ≤ Q`, `Q > 0`. -/
theorem sq_mul_inv_pow_four_le_inv_pow_three {a b : ℝ} (hb : 0 < b) (h : a ≤ b) :
    a * b⁻¹ ^ 4 ≤ b⁻¹ ^ 3 := by
  have hb4 : (0 : ℝ) < b⁻¹ ^ 4 := by positivity
  have hbne : b ≠ 0 := ne_of_gt hb
  have key : b⁻¹ ^ 4 * b = b⁻¹ ^ 3 := by
    rw [show b⁻¹ ^ 4 = b⁻¹ ^ 3 * b⁻¹ from by ring, mul_assoc, inv_mul_cancel₀ hbne, mul_one]
  calc a * b⁻¹ ^ 4 = b⁻¹ ^ 4 * a := by ring
    _ ≤ b⁻¹ ^ 4 * b := by exact mul_le_mul_of_nonneg_left h (le_of_lt hb4)
    _ = b⁻¹ ^ 3 := key

/-- **A3, the geometric tail (paper Step 4, first half)**.  Summing
`|Q_k^{-3} - Q_∞^{-3}| ≤ 3(Q_∞ - Q_k)Q_k^{-4}` over an initial segment of the orbit
costs at most `3·(1/√5)·φ⁴/(φ⁴-1)·Q(v)^{-3}`, where `Q_∞ - Q_k = x²φ^{-4k}/√5`
makes the sum geometric and `Q_k ≥ Q(v) > 0` removes the `k`-dependence. -/
theorem sum_abs_cube_sub_le (v : ℤ × ℤ) (h : Chamber v) (n : ℕ) :
    ∑ k ∈ Finset.range n, |(Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3|
      ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 := by
  have hφ4 : (1 : ℝ) < φ ^ 4 := one_lt_pow₀ one_lt_phi (by norm_num)
  have hr0 : 0 ≤ (φ ^ 4)⁻¹ := by positivity
  have hr1 : (φ ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ4
  have hQpos : 0 < Q v := Q_pos_of_chamber h
  have hQ4 : (0 : ℝ) < (Q v)⁻¹ ^ 4 := pow_pos (inv_pos.mpr hQpos) 4
  have hK : (0 : ℝ) ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) := by
    have h1 : (0 : ℝ) < φ ^ 4 / (φ ^ 4 - 1) := by
      apply div_pos (by linarith) (by linarith)
    have h2 : (0 : ℝ) < invS5 := invS5_pos
    nlinarith
  have hterm : ∀ k : ℕ, |(Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3|
      ≤ 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4)⁻¹ ^ k := by
    intro k
    have hch : Chamber (M^[k] v) := iter_chamber h k
    have hQk : 0 < Q (M^[k] v) := Q_pos_of_chamber hch
    have hmono : Q v ≤ Q (M^[k] v) := Q_le_Q_iter k
    have hinv4 : (Q (M^[k] v))⁻¹ ^ 4 ≤ (Q v)⁻¹ ^ 4 :=
      pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hQk hQpos).mpr hmono) 4
    have hdiff : Qinf v - Q (M^[k] v) = X v ^ 2 * invS5 / φ ^ (4 * k) := by
      have := Q_iter k v
      linarith
    have h0 : 0 ≤ 3 * (X v ^ 2 * invS5 / φ ^ (4 * k)) := by
      have hp : (0 : ℝ) < φ ^ (4 * k) := by positivity
      have := div_nonneg (mul_nonneg (sq_nonneg (X v)) (le_of_lt invS5_pos)) (le_of_lt hp)
      linarith
    have hmid : 3 * (Qinf v - Q (M^[k] v)) * (Q (M^[k] v))⁻¹ ^ 4
        ≤ 3 * (X v ^ 2 * invS5 / φ ^ (4 * k)) * (Q v)⁻¹ ^ 4 := by
      have h2 : 3 * (Qinf v - Q (M^[k] v)) = 3 * (X v ^ 2 * invS5 / φ ^ (4 * k)) := by
        rw [hdiff]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hinv4 h0)
      exact le_of_eq (by rw [h2])
    have hfin : 3 * (X v ^ 2 * invS5 / φ ^ (4 * k)) * (Q v)⁻¹ ^ 4
        = 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4)⁻¹ ^ k := by
      have hpow : φ ^ (4 * k) = (φ ^ 4) ^ k := pow_mul φ 4 k
      rw [hpow, inv_pow]
      ring
    calc |(Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3|
        ≤ 3 * (Qinf v - Q (M^[k] v)) * (Q (M^[k] v))⁻¹ ^ 4 :=
          inv_cube_sub_le hQk (Q_iter_le_Qinf k v)
      _ ≤ 3 * (X v ^ 2 * invS5 / φ ^ (4 * k)) * (Q v)⁻¹ ^ 4 := hmid
      _ = 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4)⁻¹ ^ k := hfin
  calc ∑ k ∈ Finset.range n, |(Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3|
      ≤ ∑ k ∈ Finset.range n, 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4)⁻¹ ^ k :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * ∑ k ∈ Finset.range n, (φ ^ 4)⁻¹ ^ k := by
        rw [Finset.mul_sum]
    _ ≤ 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4 / (φ ^ 4 - 1)) := by
        have hg := geom_sum_le_inv_one_sub hr0 hr1 n
        have hc : 0 ≤ 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt invS5_pos))
            (sq_nonneg _)) (le_of_lt hQ4)
        have hinv : (1 - (φ ^ 4)⁻¹)⁻¹ = φ ^ 4 / (φ ^ 4 - 1) := by
          have h1 : φ ^ 4 ≠ 1 := ne_of_gt hφ4
          field_simp
        calc 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * ∑ k ∈ Finset.range n, (φ ^ 4)⁻¹ ^ k
            ≤ 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (1 - (φ ^ 4)⁻¹)⁻¹ :=
              mul_le_mul_of_nonneg_left hg hc
          _ = 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4 / (φ ^ 4 - 1)) := by rw [hinv]
    _ ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 := by
        have hkey : X v ^ 2 * (Q v)⁻¹ ^ 4 ≤ (Q v)⁻¹ ^ 3 :=
          sq_mul_inv_pow_four_le_inv_pow_three hQpos (X_sq_le_Q h)
        calc 3 * invS5 * X v ^ 2 * (Q v)⁻¹ ^ 4 * (φ ^ 4 / (φ ^ 4 - 1))
            = 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (X v ^ 2 * (Q v)⁻¹ ^ 4) := by ring
          _ ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 :=
              mul_le_mul_of_nonneg_left hkey hK

/-- **A3, per-orbit tail (orbit-length form)**: over the initial segment
`{k : η_k < T}` the orbit sum differs from `n·Q_∞^{-3}` by at most the geometric
majorant of `sum_abs_cube_sub_le`. -/
theorem orbit_tail_bound (v : ℤ × ℤ) (h : Chamber v) {T : ℝ} (hT : eta v < T) :
    ∃ n : ℕ, (∀ k : ℕ, eta (M^[k] v) < T ↔ k < n) ∧
      |∑ k ∈ Finset.range n, (Q (M^[k] v))⁻¹ ^ 3 - (n : ℝ) * (Qinf v)⁻¹ ^ 3|
        ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 := by
  obtain ⟨n, hn, -, -⟩ := count_bounds h hT
  refine ⟨n, hn, ?_⟩
  have hsplit : ∑ k ∈ Finset.range n, (Q (M^[k] v))⁻¹ ^ 3 - (n : ℝ) * (Qinf v)⁻¹ ^ 3
      = ∑ k ∈ Finset.range n, ((Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_cube_sub_le v h n)

/-- **A3, the form Step 4 uses**: the per-orbit tail with the counting law's
`(T - η_d)/(2 log φ)` in place of `n`.  The count error `|n - (T-η_d)/(2 log φ)| ≤ 2`
is absorbed at the cost of `2 Q(d)^{-3}`. -/
theorem orbit_tail_bound_T (v : ℤ × ℤ) (h : Chamber v) {T : ℝ} (hT : eta v < T) :
    ∃ n : ℕ, (∀ k : ℕ, eta (M^[k] v) < T ↔ k < n) ∧
      |∑ k ∈ Finset.range n, (Q (M^[k] v))⁻¹ ^ 3
          - ((T - eta v) / (2 * Real.log φ)) * (Qinf v)⁻¹ ^ 3|
        ≤ (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (Q v)⁻¹ ^ 3 := by
  obtain ⟨n, hn, hge, hle⟩ := count_bounds h hT
  refine ⟨n, hn, ?_⟩
  have hΔ : |(n : ℝ) - (T - eta v) / (2 * Real.log φ)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hQpos : 0 < Q v := Q_pos_of_chamber h
  have hQinf : 0 < Qinf v := Qinf_pos h
  have hQle : Q v ≤ Qinf v := Q_iter_le_Qinf 0 v
  have hK : (0 : ℝ) ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) := by
    have h1 : (0 : ℝ) < φ ^ 4 / (φ ^ 4 - 1) := by
      have h2 : (1 : ℝ) < φ ^ 4 := one_lt_pow₀ one_lt_phi (by norm_num)
      exact div_pos (by linarith) (by linarith)
    nlinarith [invS5_pos]
  have hinvle : (Qinf v)⁻¹ ^ 3 ≤ (Q v)⁻¹ ^ 3 :=
    pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hQinf hQpos).mpr hQle) 3
  have hsplit : ∑ k ∈ Finset.range n, (Q (M^[k] v))⁻¹ ^ 3
        - ((T - eta v) / (2 * Real.log φ)) * (Qinf v)⁻¹ ^ 3
      = (∑ k ∈ Finset.range n, ((Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3))
        + ((n : ℝ) - (T - eta v) / (2 * Real.log φ)) * (Qinf v)⁻¹ ^ 3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsplit]
  have h1 : |∑ k ∈ Finset.range n, ((Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3)|
      ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_cube_sub_le v h n)
  have h2 : |((n : ℝ) - (T - eta v) / (2 * Real.log φ)) * (Qinf v)⁻¹ ^ 3|
      ≤ 2 * (Qinf v)⁻¹ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Qinf v)⁻¹ ^ 3)]
    exact mul_le_mul_of_nonneg_right hΔ (by positivity)
  calc |∑ k ∈ Finset.range n, ((Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3)
          + ((n : ℝ) - (T - eta v) / (2 * Real.log φ)) * (Qinf v)⁻¹ ^ 3|
      ≤ |∑ k ∈ Finset.range n, ((Q (M^[k] v))⁻¹ ^ 3 - (Qinf v)⁻¹ ^ 3)|
          + |((n : ℝ) - (T - eta v) / (2 * Real.log φ)) * (Qinf v)⁻¹ ^ 3| := abs_add_le _ _
    _ ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 + 2 * (Qinf v)⁻¹ ^ 3 :=
        add_le_add h1 h2
    _ ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) * (Q v)⁻¹ ^ 3 + 2 * (Q v)⁻¹ ^ 3 := by
        have h2' : 2 * (Qinf v)⁻¹ ^ 3 ≤ 2 * (Q v)⁻¹ ^ 3 := by linarith
        linarith
    _ = (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (Q v)⁻¹ ^ 3 := by ring

/-- **A3 on the fundamental domain**: the tail is bounded by a constant times
`N(d)^{-3}`, the quantity that is summable (A1+A2). -/
theorem orbit_tail_bound_Fund {d : ℤ × ℤ} (hd : Fund d) {T : ℝ} (hT : eta d < T) :
    ∃ n : ℕ, (∀ k : ℕ, eta (M^[k] d) < T ↔ k < n) ∧
      |∑ k ∈ Finset.range n, (Q (M^[k] d))⁻¹ ^ 3
          - ((T - eta d) / (2 * Real.log φ)) * (Qinf d)⁻¹ ^ 3|
        ≤ (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (((Nform d : ℤ) : ℝ))⁻¹ ^ 3 := by
  obtain ⟨n, hn, hb⟩ := orbit_tail_bound_T d hd.chamber hT
  refine ⟨n, hn, hb.trans ?_⟩
  have hK : (0 : ℝ) ≤ 3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2 := by
    have h1 : (0 : ℝ) < φ ^ 4 / (φ ^ 4 - 1) := by
      have h2 : (1 : ℝ) < φ ^ 4 := one_lt_pow₀ one_lt_phi (by norm_num)
      exact div_pos (by linarith) (by linarith)
    have h3 : (0 : ℝ) < invS5 := invS5_pos
    nlinarith
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hN1 : (0 : ℝ) < ((Nform d : ℤ) : ℝ) := by
    have h2 : (1 : ℝ) ≤ ((Nform d : ℤ) : ℝ) := by exact_mod_cast Fund.Nform_pos hd
    linarith
  have hNQ : ((Nform d : ℤ) : ℝ) ≤ Q d := Fund.Nform_le_Q hd
  have hQ : 0 < Q d := Q_pos_of_chamber hd.chamber
  exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hQ hN1).mpr hNQ) 3

/-- `Q(d)^{-3} ≤ N(d)^{-3}` on the fundamental domain. -/
theorem Fund.Q_inv_cube_le {d : ℤ × ℤ} (hd : Fund d) :
    (Q d)⁻¹ ^ 3 ≤ (((Nform d : ℤ) : ℝ))⁻¹ ^ 3 := by
  have hN1 : (0 : ℝ) < ((Nform d : ℤ) : ℝ) := by
    have h2 : (1 : ℝ) ≤ ((Nform d : ℤ) : ℝ) := by exact_mod_cast Fund.Nform_pos hd
    linarith
  have hNQ : ((Nform d : ℤ) : ℝ) ≤ Q d := Fund.Nform_le_Q hd
  have hQ : 0 < Q d := Q_pos_of_chamber hd.chamber
  exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hQ hN1).mpr hNQ) 3

/-- **A3 delivered**: the per-orbit tail majorant is summable over the fundamental
domain as soon as the orbit-weight series `Σ_{d∈D} N(d)^{-3}` is (this is A2's
`Summable`, which A1's fibre bound gives). -/
theorem summable_tail_majorant
    (h : Summable (fun d : {d : ℤ × ℤ // Fund d} => (((Nform d.1 : ℤ) : ℝ))⁻¹ ^ 3)) :
    Summable (fun d : {d : ℤ × ℤ // Fund d} =>
      (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (Q d.1)⁻¹ ^ 3) := by
  have hQ : Summable (fun d : {d : ℤ × ℤ // Fund d} => (Q d.1)⁻¹ ^ 3) := by
    refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => Fund.Q_inv_cube_le d.2) h
    exact pow_nonneg (inv_nonneg.mpr (le_of_lt (Q_pos_of_chamber d.2.chamber))) 3
  exact Summable.mul_left _ hQ

/-- **A3 delivered, for A4's `a_d = Q_∞(d)^{-3}`**: `Σ_{d∈D} Q_∞(d)^{-3}` is
summable as soon as `Σ_{d∈D} N(d)^{-3}` is. -/
theorem summable_Qinf_inv_cube
    (h : Summable (fun d : {d : ℤ × ℤ // Fund d} => (((Nform d.1 : ℤ) : ℝ))⁻¹ ^ 3)) :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => (Qinf d.1)⁻¹ ^ 3) := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) h
  · exact pow_nonneg (inv_nonneg.mpr (le_of_lt (Qinf_pos d.2.chamber))) 3
  · have hN1 : (0 : ℝ) < ((Nform d.1 : ℤ) : ℝ) := by
      have h2 : (1 : ℝ) ≤ ((Nform d.1 : ℤ) : ℝ) := by
        exact_mod_cast Fund.Nform_pos d.2
      linarith
    have hNQ : ((Nform d.1 : ℤ) : ℝ) ≤ Qinf d.1 :=
      (Fund.Nform_le_Q d.2).trans (Q_iter_le_Qinf 0 d.1)
    have hQ : 0 < Qinf d.1 := Qinf_pos d.2.chamber
    exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hQ hN1).mpr hNQ) 3

/-! ### The rapidity is bounded on the fundamental domain -/

/-- On the fundamental domain `z = (p+φq)/(p-φq) ≤ (2+φ)/(2-φ)`; the inequality is
exactly the condition `p ≥ 2q`. -/
theorem Fund.Z_le {d : ℤ × ℤ} (hd : Fund d) : Z d ≤ (2 + φ) / (2 - φ) := by
  have hch : Chamber d := hd.chamber
  have hX := X_pos_of_chamber hch
  have h2φ : (0 : ℝ) < 2 - φ := by linarith [phi_lt_two]
  have hq : (0 : ℝ) < (d.2 : ℝ) := by
    have h1 : (0 : ℤ) < d.2 := by have := hd.1; omega
    exact_mod_cast h1
  have hp : 2 * (d.2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast hd.2
  rw [Z, div_le_iff₀ hX, div_mul_eq_mul_div, le_div_iff₀ h2φ]
  have h2 : 2 * φ * (d.2 : ℝ) ≤ φ * (d.1 : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left hp (le_of_lt phi_pos)
    linarith
  simp only [A, X]
  nlinarith [phi_sq', h2]

/-- On the fundamental domain the rapidity is nonnegative. -/
theorem Fund.eta_nonneg {d : ℤ × ℤ} (hd : Fund d) : 0 ≤ eta d := by
  have hZ : 1 ≤ Z d := one_le_Z hd.chamber
  have h := Real.log_nonneg hZ
  simp only [eta]
  linarith

/-- On the fundamental domain the rapidity is bounded by the fixed constant
`½log((2+φ)/(2-φ))` — the paper's "uniformly in `d`". -/
theorem Fund.eta_le {d : ℤ × ℤ} (hd : Fund d) :
    eta d ≤ Real.log ((2 + φ) / (2 - φ)) / 2 := by
  have hZ : Z d ≤ (2 + φ) / (2 - φ) := Fund.Z_le hd
  have hpos : 0 < Z d := Z_pos_of_chamber hd.chamber
  have hpos2 : (0 : ℝ) < (2 + φ) / (2 - φ) :=
    div_pos (by linarith [phi_pos]) (by linarith [phi_lt_two])
  have h := Real.log_le_log hpos hZ
  simp only [eta]
  linarith

/-- **Uniform boundedness of the rapidity on `D`**, the input that makes the
`η_d`-term of the orbit sum summable. -/
theorem exists_eta_bound : ∃ C : ℝ, ∀ d : ℤ × ℤ, Fund d → 0 ≤ eta d ∧ eta d ≤ C :=
  ⟨Real.log ((2 + φ) / (2 - φ)) / 2,
    fun d hd => ⟨@Fund.eta_nonneg d hd, @Fund.eta_le d hd⟩⟩

/-! ## 8. `Σ_{d∈D} N(d)^{-3} < ∞`, unconditionally

The paper needs the total of the tail majorants to be finite.  Rather than counting
the fibres of `N` (piece A1+A2), one can read the convergence directly off the
geometry: writing `s = p - 2q ≥ 0`, `q ≥ 1` for `d = (p,q) ∈ D`, one has

`N(d) = q² + 3sq + s² = (q+s)² + sq + s² - q + q² ... ≥ (s+1)·q`,

since `N(d) - (s+1)q = (q+s)² - q ≥ q² - q ≥ 0`.  Hence
`N(d)^{-3} ≤ q^{-3}(s+1)^{-3}`, and the right-hand side is a product of the summable
series `Σ q^{-3}` and `Σ (s+1)^{-3}`.  This makes A3's majorant summable with no
hypothesis on A1/A2. -/

/-- `N(d) ≥ (p - 2q + 1)·q` on the fundamental domain. -/
theorem Fund.Nform_ge_mul {d : ℤ × ℤ} (hd : Fund d) :
    (d.1 - 2 * d.2 + 1) * d.2 ≤ Nform d := by
  obtain ⟨hq, hp⟩ := hd
  have hs : 0 ≤ d.1 - 2 * d.2 := by omega
  have key : Nform d - (d.1 - 2 * d.2 + 1) * d.2
      = (d.2 + (d.1 - 2 * d.2)) ^ 2 - d.2 := by
    simp only [Nform]; ring
  nlinarith

/-- The injection `d ↦ (q, p - 2q)` from `D` to `{q ≥ 1} × ℕ`. -/
def fundPair (d : {d : ℤ × ℤ // Fund d}) : {q : ℕ // 1 ≤ q} × ℕ :=
  (⟨d.1.2.toNat, by
      have h1 : (0 : ℤ) ≤ d.1.2 := by have := d.2.1; omega
      have h2 : (d.1.2.toNat : ℤ) = d.1.2 := Int.toNat_of_nonneg h1
      have h3 : (1 : ℤ) ≤ (d.1.2.toNat : ℤ) := by rw [h2]; exact d.2.1
      exact_mod_cast h3⟩,
   (d.1.1 - 2 * d.1.2).toNat)

theorem fundPair_injective : Function.Injective fundPair := by
  intro d d' h
  have h1 : d.1.2.toNat = d'.1.2.toNat := by
    simpa only [fundPair, Prod.mk.injEq] using congrArg (fun x => x.1.1) h
  have h2 : (d.1.1 - 2 * d.1.2).toNat = (d'.1.1 - 2 * d'.1.2).toNat := by
    simpa only [fundPair, Prod.mk.injEq] using congrArg (fun x => x.2) h
  have hq : d.1.2 = d'.1.2 := by
    have e1 : (0 : ℤ) ≤ d.1.2 := by have := d.2.1; omega
    have e2 : (0 : ℤ) ≤ d'.1.2 := by have := d'.2.1; omega
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h1
    rwa [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2] at hc
  have hs : d.1.1 - 2 * d.1.2 = d'.1.1 - 2 * d'.1.2 := by
    have e1 : (0 : ℤ) ≤ d.1.1 - 2 * d.1.2 := by have := d.2.2; omega
    have e2 : (0 : ℤ) ≤ d'.1.1 - 2 * d'.1.2 := by have := d'.2.2; omega
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h2
    rwa [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2] at hc
  refine Subtype.ext (Prod.ext ?_ hq)
  omega

/-- `N(d)^{-3} ≤ q^{-3}(p-2q+1)^{-3}` on the fundamental domain. -/
theorem Fund.Nform_inv_cube_le {d : ℤ × ℤ} (hd : Fund d) :
    (((Nform d : ℤ) : ℝ))⁻¹ ^ 3
      ≤ ((d.2.toNat : ℝ))⁻¹ ^ 3 * (((d.1 - 2 * d.2).toNat : ℝ) + 1)⁻¹ ^ 3 := by
  have hq : (0 : ℤ) < d.2 := by have := hd.1; omega
  have hs : (0 : ℤ) ≤ d.1 - 2 * d.2 := by have := hd.2; omega
  have hqr : (d.2.toNat : ℝ) = (d.2 : ℝ) := by
    have h : ((d.2.toNat : ℕ) : ℤ) = d.2 := Int.toNat_of_nonneg (le_of_lt hq)
    exact_mod_cast h
  have hsr : ((d.1 - 2 * d.2).toNat : ℝ) = ((d.1 - 2 * d.2 : ℤ) : ℝ) := by
    have h : (((d.1 - 2 * d.2).toNat : ℕ) : ℤ) = d.1 - 2 * d.2 := Int.toNat_of_nonneg hs
    exact_mod_cast h
  have hN1 : (1 : ℝ) ≤ ((Nform d : ℤ) : ℝ) := by exact_mod_cast Fund.Nform_pos hd
  have hNpos : (0 : ℝ) < ((Nform d : ℤ) : ℝ) := by linarith
  have hle : ((d.2 : ℝ)) * (((d.1 - 2 * d.2 : ℤ) : ℝ) + 1) ≤ ((Nform d : ℤ) : ℝ) := by
    have h := Fund.Nform_ge_mul hd
    have h' : (((d.1 - 2 * d.2 + 1) * d.2 : ℤ) : ℝ) ≤ ((Nform d : ℤ) : ℝ) := by
      exact_mod_cast h
    have h'' : (((d.1 - 2 * d.2 + 1) * d.2 : ℤ) : ℝ)
        = ((d.2 : ℝ)) * (((d.1 - 2 * d.2 : ℤ) : ℝ) + 1) := by
      push_cast
      ring
    linarith
  have hbase : (0 : ℝ) < (d.2 : ℝ) * (((d.1 - 2 * d.2 : ℤ) : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast hq
    have h2 : (0 : ℝ) < ((d.1 - 2 * d.2 : ℤ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((d.1 - 2 * d.2 : ℤ) : ℝ) := by exact_mod_cast hs
      linarith
    exact mul_pos h1 h2
  have hcube : ((Nform d : ℤ) : ℝ)⁻¹ ^ 3
      ≤ ((d.2 : ℝ) * (((d.1 - 2 * d.2 : ℤ) : ℝ) + 1))⁻¹ ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    exact (inv_le_inv₀ hNpos hbase).mpr hle
  calc (((Nform d : ℤ) : ℝ))⁻¹ ^ 3
      ≤ ((d.2 : ℝ) * (((d.1 - 2 * d.2 : ℤ) : ℝ) + 1))⁻¹ ^ 3 := hcube
    _ = ((d.2 : ℝ))⁻¹ ^ 3 * ((((d.1 - 2 * d.2 : ℤ) : ℝ)) + 1)⁻¹ ^ 3 := by
        rw [mul_inv, mul_pow]
    _ = ((d.2.toNat : ℝ))⁻¹ ^ 3 * (((d.1 - 2 * d.2).toNat : ℝ) + 1)⁻¹ ^ 3 := by
        rw [hqr, hsr]

/-- **The orbit-weight series converges**: `Σ_{d∈D} N(d)^{-3} < ∞`, with no
hypothesis (the paper's Step 4 total, by the geometric bound rather than by
counting the fibres of `N`). -/
theorem summable_Nform_inv_cube :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => (((Nform d.1 : ℤ) : ℝ))⁻¹ ^ 3) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ))⁻¹ ^ 3) := by
    have h0 : Summable (fun n : ℕ => (((n : ℝ) ^ (3 : ℕ))⁻¹)) :=
      (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
    simpa only [inv_pow] using h0
  have hq : Summable (fun q : {q : ℕ // 1 ≤ q} => ((q.1 : ℝ))⁻¹ ^ 3) :=
    hbase.comp_injective Subtype.coe_injective
  have hshift : Summable (fun s : ℕ => (((s : ℝ) + 1))⁻¹ ^ 3) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ))⁻¹ ^ 3) 1).mpr hbase
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hprod : Summable (fun x : {q : ℕ // 1 ≤ q} × ℕ =>
      ((x.1.1 : ℝ))⁻¹ ^ 3 * ((x.2 : ℝ) + 1)⁻¹ ^ 3) :=
    Summable.mul_of_nonneg hq hshift (fun _ => by positivity) (fun _ => by positivity)
  have hcomp := hprod.comp_injective fundPair_injective
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hcomp
  · have h := Fund.Nform_pos d.2
    have h1 : (0 : ℝ) ≤ ((Nform d.1 : ℤ) : ℝ) := by
      have : (1 : ℝ) ≤ ((Nform d.1 : ℤ) : ℝ) := by exact_mod_cast h
      linarith
    exact pow_nonneg (inv_nonneg.mpr h1) 3
  · simpa only [fundPair, Function.comp_apply] using Fund.Nform_inv_cube_le d.2

/-- **A3, closed**: the per-orbit tail majorant is summable over `D`, with no
hypothesis. -/
theorem summable_tail_majorant' :
    Summable (fun d : {d : ℤ × ℤ // Fund d} =>
      (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (Q d.1)⁻¹ ^ 3) :=
  summable_tail_majorant summable_Nform_inv_cube

/-- `Σ_{d∈D} Q_∞(d)^{-3} < ∞` — the `T`-coefficient series of Step 4, with no
hypothesis. -/
theorem summable_Qinf_inv_cube' :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => (Qinf d.1)⁻¹ ^ 3) :=
  summable_Qinf_inv_cube summable_Nform_inv_cube

/-! ## 8b. The `η`-correction is summable, and A3 in one statement -/

/-- **A3 for A4's assembly**: the count `n_d = (T-η_d)/(2 log φ) + O(1)` leaves behind
the correction `-(1/(2 log φ))Σ_d η_d Q_∞(d)^{-3}`; it is absolutely summable because
`η` is bounded on `D` (`exists_eta_bound`) and `Σ_d Q_∞(d)^{-3}` converges. -/
theorem summable_eta_mul_Qinf_inv_cube :
    Summable (fun d : {d : ℤ × ℤ // Fund d} => eta d.1 * (Qinf d.1)⁻¹ ^ 3) := by
  obtain ⟨C, hC⟩ := exists_eta_bound
  have hex : ∃ d : ℤ × ℤ, Fund d := ⟨(2, 1), by constructor <;> norm_num⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨d0, hd0⟩ := hex
    have := (hC d0 hd0).2
    linarith [(hC d0 hd0).1]
  have hg : Summable (fun d : {d : ℤ × ℤ // Fund d} => C * (Qinf d.1)⁻¹ ^ 3) :=
    summable_Qinf_inv_cube'.mul_left C
  refine Summable.of_norm_bounded hg (fun d => ?_)
  have h1 := hC d.1 d.2
  have hqpos : 0 < Qinf d.1 := Qinf_pos d.2.chamber
  have h2 : (0 : ℝ) ≤ (Qinf d.1)⁻¹ ^ 3 :=
    pow_nonneg (inv_nonneg.mpr (le_of_lt hqpos)) 3
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, abs_of_nonneg h1.1]
  exact mul_le_mul_of_nonneg_right h1.2 h2

/-- **A3, as stated in the breakdown**: for every `d ∈ D` and every `T > η_d` there
is `n = #{k : η(M^k d) < T}` with
`|Σ_{k<n} Q_k^{-3} − ((T−η_d)/(2 log φ))·Q_∞(d)^{-3}| ≤ C(d)`,
and `Σ_{d∈D} C(d) < ∞` — with `C(d) = (3·(1/√5)·φ⁴/(φ⁴−1) + 2)·N(d)^{-3}`.
(The same statement with `n` in place of `(T−η_d)/(2 log φ)` is `orbit_tail_bound`.) -/
theorem step4_per_orbit_tail :
    (∀ d : ℤ × ℤ, Fund d → ∀ T : ℝ, eta d < T →
      ∃ n : ℕ, (∀ k : ℕ, eta (M^[k] d) < T ↔ k < n) ∧
        |∑ k ∈ Finset.range n, (Q (M^[k] d))⁻¹ ^ 3
            - ((T - eta d) / (2 * Real.log φ)) * (Qinf d)⁻¹ ^ 3|
          ≤ (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (((Nform d : ℤ) : ℝ))⁻¹ ^ 3) ∧
    Summable (fun d : {d : ℤ × ℤ // Fund d} =>
      (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1)) + 2) * (((Nform d.1 : ℤ) : ℝ))⁻¹ ^ 3) ∧
    Summable (fun d : {d : ℤ × ℤ // Fund d} => (Qinf d.1)⁻¹ ^ 3) ∧
    Summable (fun d : {d : ℤ × ℤ // Fund d} => eta d.1 * (Qinf d.1)⁻¹ ^ 3) :=
  ⟨fun d hd T hT => @orbit_tail_bound_Fund d hd T hT,
   summable_Nform_inv_cube.mul_left _,
   summable_Qinf_inv_cube',
   summable_eta_mul_Qinf_inv_cube⟩

/-! ## 10. Step 4 of Theorem 13.1 as a single theorem -/

theorem chamber_of_fund {d : ℤ × ℤ} (hd : Fund d) : Chamber d := by
  obtain ⟨h1, h2⟩ := hd
  refine ⟨h1, ?_⟩
  have h2' : (2 : ℝ) * (d.2 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast h2
  have hp : φ < 2 := phi_lt_two
  have hq : (1 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast h1
  nlinarith

theorem eq_orbitCount {d : ℤ × ℤ} (hd : Chamber d) {T : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, eta (M^[k] d) < T ↔ k < n) : n = orbitCount T d := by
  have hlt : ∀ k : ℕ, k < n ↔ k < orbitCount T d :=
    fun k => (h k).symm.trans (orbitCount_spec hd T k)
  have h1 : ¬ n < orbitCount T d := fun hc => Nat.lt_irrefl n ((hlt n).mpr hc)
  have h2 : ¬ orbitCount T d < n := fun hc => Nat.lt_irrefl _ ((hlt (orbitCount T d)).mp hc)
  exact le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)

theorem phi4_pos : (0 : ℝ) < φ ^ 4 / (φ ^ 4 - 1) := by
  have h1 : (1 : ℝ) < φ := one_lt_phi
  have h2 : (1 : ℝ) < φ ^ 4 := one_lt_pow₀ h1 (by norm_num)
  apply div_pos
  · positivity
  · linarith

/-- **Step 4 of Theorem 13.1, in one theorem.**  The one-cone chamber sum satisfies
`Φ(T) = (T/Δ)·(2φ/√5)^{-3}·Σ_{d∈D} N(d)^{-3} + O(1)`, the `O(1)` uniform in `T`. -/
theorem step4_one_theorem :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / Delta * ((2 * φ / Real.sqrt 5)⁻¹ ^ 3
        * ∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3)| ≤ C₀ := by
  refine step4_assembly_Nform_input summable_Nform_inv_cube
    (fun d : Ray => (3 * invS5 * (φ ^ 4 / (φ ^ 4 - 1))) * ((Q d.val)⁻¹ ^ 3))
    (fun d => ?_) ?_ (fun d T hT hη => ?_)
  · have hQ : 0 < Q d.val := Q_pos_of_chamber (chamber_of_fund d.property)
    have h3 : 0 ≤ (Q d.val)⁻¹ ^ 3 :=
      pow_nonneg (inv_nonneg.mpr (le_of_lt hQ)) 3
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt invS5_pos))
      (le_of_lt phi4_pos)) h3
  · have h := summable_tail_majorant'
    refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) h
    · have hQ : 0 < Q d.val := Q_pos_of_chamber (chamber_of_fund d.property)
      have h3 : 0 ≤ (Q d.val)⁻¹ ^ 3 :=
        pow_nonneg (inv_nonneg.mpr (le_of_lt hQ)) 3
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt invS5_pos))
        (le_of_lt phi4_pos)) h3
    · have hQ : 0 < Q d.val := Q_pos_of_chamber (chamber_of_fund d.property)
      have h3 : 0 ≤ (Q d.val)⁻¹ ^ 3 :=
        pow_nonneg (inv_nonneg.mpr (le_of_lt hQ)) 3
      nlinarith [h3]
  · obtain ⟨n, hprop, hbound⟩ := orbit_tail_bound d.val (chamber_of_fund d.property) hη
    have hn : n = orbitCount T d.val :=
      eq_orbitCount (chamber_of_fund d.property) hprop
    simpa [orbitSum, inv_pow, hn] using hbound

end GoldenAmplitude



/-! ============================================================================
    Part 2: Step 1 material, copied verbatim from `results/lean/ray_zeta_step1.lean`
    (sections 1-3, ZetaSix, RayDecomposition, InfiniteRayDecomposition, BothSigns).
    Duplicate declarations already present in Part 1 are omitted.
    ============================================================================ -/

namespace GoldenAmplitude

/-- On the chamber the ratio `z` is strictly bigger than `1`, so the rapidity `η` is
strictly positive: the paper's cut-off `0 < η < T` is the same as `η < T` for `T > 0`
on the chamber (the locus `η = 0` is the axis `n₀ = 0`, which is not in the chamber). -/

theorem one_lt_Z_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 1 < Z v := by
  have hX := X_pos_of_chamber h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have h1 := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hAX : X v < A v := by
    simp only [A, X]
    nlinarith [phi_pos, hq]
  rw [Z, one_lt_div hX]
  exact hAX


theorem eta_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < eta v := by
  have hZ := one_lt_Z_of_chamber h
  have hlog := Real.log_pos hZ
  simp only [eta]
  linarith



/-! ## 2. The ray decomposition: every chamber point is a unique multiple of a
primitive pair -/


/-- A pair is primitive when its coordinates are coprime.  We use `Int.gcd = 1`; the
equivalent Bézout form `IsCoprime` is `primitive_iff_isCoprime`. -/

def Primitive (v : ℤ × ℤ) : Prop := Int.gcd v.1 v.2 = 1


theorem primitive_iff_isCoprime {v : ℤ × ℤ} : Primitive v ↔ IsCoprime v.1 v.2 :=
  Int.isCoprime_iff_gcd_eq_one.symm


theorem primitive_one_zero : Primitive (1, 0) := by
  simp [Primitive]


section Rays


theorem ne_zero_of_chamber {v : ℤ × ℤ} (h : Chamber v) : v ≠ 0 := by
  rintro rfl
  have hq : (1 : ℤ) ≤ (0 : ℤ × ℤ).2 := h.1
  exact absurd hq (by norm_num)


/-- **Step 1 of Theorem 13.1, existence of the ray**: every nonzero pair is a positive
integer multiple of a primitive pair. -/

theorem ray_exists (v : ℤ × ℤ) (hv : v ≠ 0) :
    ∃ (m : ℕ) (u : ℤ × ℤ), 1 ≤ m ∧ Primitive u ∧ v = ((m : ℤ) * u.1, (m : ℤ) * u.2) := by
  obtain ⟨v1, v2⟩ := v
  have hv' : ((v1, v2) : ℤ × ℤ) ≠ 0 := hv
  have hgcd : 0 < Int.gcd v1 v2 := by
    rw [Int.gcd_eq_natAbs]
    rcases eq_or_ne v1 0 with h1 | h1
    · rcases eq_or_ne v2 0 with h2 | h2
      · exact absurd (Prod.ext h1 h2) hv'
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h2)
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h1)
  set g : ℕ := Int.gcd v1 v2 with hg
  obtain ⟨p', q', hcop, hv1, hv2⟩ := Int.exists_gcd_one hgcd
  refine ⟨g, (p', q'), hgcd, hcop, ?_⟩
  simp only [Prod.mk.injEq]
  exact ⟨by rw [hv1]; ring, by rw [hv2]; ring⟩


/-- **Step 1 of Theorem 13.1, uniqueness of the ray**: a nonzero pair determines its
primitive direction and its multiplier. -/

theorem ray_unique {m₁ m₂ : ℕ} {u₁ u₂ : ℤ × ℤ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : Primitive u₁) (h₂ : Primitive u₂)
    (h : ((m₁ : ℤ) * u₁.1, (m₁ : ℤ) * u₁.2) = ((m₂ : ℤ) * u₂.1, (m₂ : ℤ) * u₂.2)) :
    m₁ = m₂ ∧ u₁ = u₂ := by
  have hm1z : (m₁ : ℤ) ≠ 0 := by
    have : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁
    omega
  have hx : (m₁ : ℤ) * u₁.1 = (m₂ : ℤ) * u₂.1 := congrArg Prod.fst h
  have hy : (m₁ : ℤ) * u₁.2 = (m₂ : ℤ) * u₂.2 := congrArg Prod.snd h
  have hx' : (m₂ : ℤ) * u₂.1 = (m₁ : ℤ) * u₁.1 := hx.symm
  have hy' : (m₂ : ℤ) * u₂.2 = (m₁ : ℤ) * u₁.2 := hy.symm
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * u₂.1 + b * u₂.2 = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mpr h₂
  obtain ⟨a', b', hab'⟩ : ∃ a' b' : ℤ, a' * u₁.1 + b' * u₁.2 = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mpr h₁
  have hm2 : (m₂ : ℤ) = (m₁ : ℤ) * (a * u₁.1 + b * u₁.2) := by
    calc (m₂ : ℤ) = (m₂ : ℤ) * (a * u₂.1 + b * u₂.2) := by rw [hab, mul_one]
      _ = (m₂ : ℤ) * (a * u₂.1) + (m₂ : ℤ) * (b * u₂.2) := by rw [mul_add]
      _ = a * ((m₂ : ℤ) * u₂.1) + b * ((m₂ : ℤ) * u₂.2) := by ring
      _ = a * ((m₁ : ℤ) * u₁.1) + b * ((m₁ : ℤ) * u₁.2) := by rw [hx', hy']
      _ = (m₁ : ℤ) * (a * u₁.1 + b * u₁.2) := by ring
  have hm1 : (m₁ : ℤ) = (m₂ : ℤ) * (a' * u₂.1 + b' * u₂.2) := by
    calc (m₁ : ℤ) = (m₁ : ℤ) * (a' * u₁.1 + b' * u₁.2) := by rw [hab', mul_one]
      _ = (m₁ : ℤ) * (a' * u₁.1) + (m₁ : ℤ) * (b' * u₁.2) := by rw [mul_add]
      _ = a' * ((m₁ : ℤ) * u₁.1) + b' * ((m₁ : ℤ) * u₁.2) := by ring
      _ = a' * ((m₂ : ℤ) * u₂.1) + b' * ((m₂ : ℤ) * u₂.2) := by rw [← hx', ← hy']
      _ = (m₂ : ℤ) * (a' * u₂.1 + b' * u₂.2) := by ring
  have hd₁ : m₁ ∣ m₂ := Int.ofNat_dvd.mp ⟨_, hm2⟩
  have hd₂ : m₂ ∣ m₁ := Int.ofNat_dvd.mp ⟨_, hm1⟩
  have hm12 : m₁ = m₂ := Nat.dvd_antisymm hd₁ hd₂
  subst hm12
  refine ⟨rfl, ?_⟩
  have hu1 : u₁.1 = u₂.1 := mul_left_cancel₀ hm1z hx
  have hu2 : u₁.2 = u₂.2 := mul_left_cancel₀ hm1z hy
  exact Prod.ext hu1 hu2


/-- **Step 1 of Theorem 13.1**: every point of the chamber is a unique integer multiple
`m·u`, `m ≥ 1`, of a primitive pair `u`. -/

theorem exists_unique_ray {v : ℤ × ℤ} (hv : Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), 1 ≤ w.1 ∧ Primitive w.2 ∧
      v = ((w.1 : ℤ) * w.2.1, (w.1 : ℤ) * w.2.2) := by
  obtain ⟨m, u, hm, hprim, hvu⟩ := ray_exists v (ne_zero_of_chamber hv)
  refine ⟨(m, u), ⟨hm, hprim, hvu⟩, ?_⟩
  rintro ⟨m', u'⟩ ⟨hm', hprim', hvu'⟩
  have hEq : ((m : ℤ) * u.1, (m : ℤ) * u.2) = ((m' : ℤ) * u'.1, (m' : ℤ) * u'.2) := by
    rw [← hvu, hvu']
  obtain ⟨hmm, huu⟩ := ray_unique hm hm' hprim hprim' hEq
  subst hmm
  rw [huu]


/-- **Step 1 of Theorem 13.1**, in the brief's literal form `v = m • u`: every chamber
point is a unique integer multiple `m • u`, `m ≥ 1`, of a primitive pair `u`. -/

theorem exists_unique_ray_smul {v : ℤ × ℤ} (hv : Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), 1 ≤ w.1 ∧ Primitive w.2 ∧ v = (w.1 : ℤ) • w.2 := by
  obtain ⟨⟨m, u⟩, ⟨hm, hprim, hvu⟩, huniq⟩ := exists_unique_ray hv
  refine ⟨(m, u), ⟨hm, hprim, ?_⟩, ?_⟩
  · rw [hvu]; rfl
  · rintro ⟨m', u'⟩ ⟨hm', hprim', hvu'⟩
    refine huniq (m', u') ⟨hm', hprim', ?_⟩
    rw [hvu']; rfl


/-- A positive multiple of a chamber point is again in the chamber. -/

theorem ray_multiple_chamber {u : ℤ × ℤ} (hu : Chamber u) {m : ℕ} (hm : 1 ≤ m) :
    Chamber ((m : ℤ) * u.1, (m : ℤ) * u.2) := by
  obtain ⟨hq, hp⟩ := hu
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · show (1 : ℤ) ≤ (m : ℤ) * u.2
    nlinarith
  · show φ * ((((m : ℤ) * u.2 : ℤ)) : ℝ) < ((((m : ℤ) * u.1 : ℤ)) : ℝ)
    push_cast
    calc φ * ((m : ℝ) * (u.2 : ℝ)) = (m : ℝ) * (φ * (u.2 : ℝ)) := by ring
      _ < (m : ℝ) * (u.1 : ℝ) := mul_lt_mul_of_pos_left hp hmR


/-- Conversely a positive multiple lies in the chamber only if the point does. -/

theorem chamber_of_ray_chamber {u : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (h : Chamber ((m : ℤ) * u.1, (m : ℤ) * u.2)) : Chamber u := by
  obtain ⟨hq, hp⟩ := h
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq' : (1 : ℤ) ≤ u.2 := by
    have h2 : (1 : ℤ) ≤ (m : ℤ) * u.2 := hq
    nlinarith
  refine ⟨hq', ?_⟩
  have hp' : (m : ℝ) * (φ * (u.2 : ℝ)) < (m : ℝ) * (u.1 : ℝ) := by
    have h2 := hp
    push_cast at h2
    calc (m : ℝ) * (φ * (u.2 : ℝ)) = φ * ((m : ℝ) * (u.2 : ℝ)) := by ring
      _ < (m : ℝ) * (u.1 : ℝ) := h2
  exact (mul_lt_mul_iff_right₀ hmR).mp hp'


/-- The ray decomposition with the primitive direction constrained to the chamber: the
form used by the summation over rays. -/

theorem exists_unique_ray_chamber {v : ℤ × ℤ} (hv : Chamber v) :
    ∃! w : ℕ × {u : ℤ × ℤ // Primitive u ∧ Chamber u},
      1 ≤ w.1 ∧ v = ((w.1 : ℤ) * (w.2 : ℤ × ℤ).1, (w.1 : ℤ) * (w.2 : ℤ × ℤ).2) := by
  obtain ⟨⟨m, u⟩, ⟨hm, hprim, hvu⟩, huniq⟩ := exists_unique_ray hv
  have hu : Chamber u := by
    rw [hvu] at hv
    exact chamber_of_ray_chamber hm hv
  refine ⟨(m, ⟨u, hprim, hu⟩), ⟨hm, ?_⟩, ?_⟩
  · exact hvu
  · rintro ⟨m', ⟨u', hprim', hu'⟩⟩ ⟨hm', hvu'⟩
    have hEq : (m', u') = (m, u) := huniq (m', u') ⟨hm', hprim', hvu'⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact Prod.ext rfl (Subtype.ext rfl)


end Rays




section ZetaSix


open scoped Nat


/-- The multiplicity series `Σ m^{-6}` converges (`p`-series test). -/

theorem summable_zeta_six : Summable (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6) := by
  have h : Summable (fun m : ℕ => (((m : ℝ) ^ 6))⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  exact h.congr (fun m => (inv_pow (m : ℝ) 6).symm)


/-- **Step 1 of Theorem 13.1**: the ray multiplicity `Σ_{m≥1} m^{-6} = ζ(6)`, from
Mathlib's `hasSum_zeta_nat` at `k = 3`, with `bernstein`'s number `B₆ = 1/42`. -/

theorem hasSum_zeta_six : HasSum (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6) (π ^ 6 / 945) := by
  have h := hasSum_zeta_nat (k := 3) (by norm_num)
  norm_num at h
  have hb : ((bernoulli 6 : ℚ) : ℝ) = 1 / 42 := by
    have h6 : bernoulli 6 = 1 / 42 := by decide +kernel
    rw [h6]; norm_num
  rw [hb] at h
  have h2 : ((32 : ℝ) * π ^ 6 * (1 / 42) / 720) = π ^ 6 / 945 := by norm_num; ring
  rw [h2] at h
  convert h using 2 with n
  exact inv_pow (n : ℝ) 6


theorem tsum_zeta_six : (∑' m : ℕ, ((m : ℝ))⁻¹ ^ 6) = π ^ 6 / 945 :=
  hasSum_zeta_six.tsum_eq


/-- The same sum over the positive integers `m ≥ 1` (the zero term does not count). -/

theorem tsum_zeta_six_pos :
    (∑' m : {m : ℕ // 1 ≤ m}, ((m : ℝ))⁻¹ ^ 6) = π ^ 6 / 945 := by
  have h := tsum_subtype_eq_of_support_subset (f := fun n : ℕ => ((n : ℝ))⁻¹ ^ 6)
    (s := {m : ℕ | 1 ≤ m}) (by
      intro m hm
      rw [Function.mem_support] at hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact absurd (by rw [h0]; simp) hm
      · exact hpos)
  exact h.trans tsum_zeta_six


theorem hasSum_zeta_six_pos :
    HasSum (fun m : {m : ℕ // 1 ≤ m} => ((m : ℝ))⁻¹ ^ 6) (π ^ 6 / 945) := by
  rw [← tsum_zeta_six_pos]
  exact (summable_zeta_six.subtype ({m : ℕ | 1 ≤ m})).hasSum


end ZetaSix



section RayDecomposition


open scoped Nat


/-- A finite family of summable families is summable, with the sum of the sums: the
`m`-sum of `Σ_{u∈S}`. -/

theorem Finset.hasSum_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun n : ℕ => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have ha' := h a (Finset.mem_insert_self a s)
      have hfun : (fun n : ℕ => ∑ i ∈ insert a s, f i n)
          = (fun n : ℕ => f a n + ∑ i ∈ s, f i n) := by
        funext n
        rw [Finset.sum_insert ha]
      rw [hfun, Finset.sum_insert ha]
      exact ha'.add ih'


/-- **Step 1 of Theorem 13.1, the per-ray sum**: along the ray through `u`, the weight
`Q^{-3}` scales by `m^{-6}` and the rapidity is invariant, so the sum over the dilates
of the weight is `ζ(6)` times the weight of `u` — with the rapidity window `< T`
independent of `m`. -/

theorem hasSum_ray (u : ℤ × ℤ) (T : ℝ) :
    HasSum (fun m : ℕ => if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      (if eta u < T then (π ^ 6 / 945) * (Q u)⁻¹ ^ 3 else 0) := by
  have hterm : ∀ m : ℕ, (if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      = ((m : ℝ))⁻¹ ^ 6 * (if eta u < T then (Q u)⁻¹ ^ 3 else 0) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Int.cast_zero, zero_mul, Q]
      by_cases h : eta (0, 0) < T <;> simp [h]
    · have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hpos
      rw [eta_smul (m : ℤ) hm u, Q_smul_inv_cube (m : ℤ) hm u]
      by_cases h : eta u < T <;> simp [h]
  rw [show (fun m : ℕ => if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      = (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6 * (if eta u < T then (Q u)⁻¹ ^ 3 else 0))
      from funext hterm]
  by_cases h : eta u < T
  · simp only [h, if_true]
    exact hasSum_zeta_six.mul_right ((Q u)⁻¹ ^ 3)
  · simp only [h, if_false, mul_zero]
    exact hasSum_zero


/-- **Step 1 of Theorem 13.1, the ray decomposition** for a finite set of rays: summing
the weight over the dilates `m • u` (`u ∈ S`) of a finite ray set costs the factor
`ζ(6) = Σ_m m^{-6}`.  The rapidity window `< T` is unaffected by the dilation.
(Here `m` runs over `ℕ`; the term `m = 0` is `0`, and
`hasSum_ray_decomposition_pos` below is the form summed over `m ≥ 1` only.) -/

theorem hasSum_ray_decomposition (S : Finset (ℤ × ℤ)) (T : ℝ) :
    HasSum (fun m : ℕ => ∑ u ∈ S, (if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0))
      ((π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0)) := by
  have h := Finset.hasSum_sum S (f := fun u m => if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      (g := fun u => if eta u < T then (π ^ 6 / 945) * (Q u)⁻¹ ^ 3 else 0)
      (fun u _ => hasSum_ray u T)
  have hsum : (∑ u ∈ S, (if eta u < T then (π ^ 6 / 945) * (Q u)⁻¹ ^ 3 else 0))
      = (π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hη : eta u < T <;> simp [hη]
  rwa [hsum] at h


/-- The map from rays and multiplicities to the cone points is injective on primitive
rays: distinct `(u, m)` give distinct points. -/

theorem ray_points_injective {S : Finset (ℤ × ℤ)} (hS : ∀ u ∈ S, Primitive u)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {u₁ u₂ : ℤ × ℤ}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (h : ((m₁ : ℤ) * u₁.1, (m₁ : ℤ) * u₁.2) = ((m₂ : ℤ) * u₂.1, (m₂ : ℤ) * u₂.2)) :
    m₁ = m₂ ∧ u₁ = u₂ :=
  ray_unique hm₁ hm₂ (hS u₁ hu₁) (hS u₂ hu₂) h


/-! ### The axis `n₀ = 0`, which carries `ζ(6)` -/


/-- The weight on the axis: `Q(m,0) = m²`. -/

theorem Q_axis (m : ℤ) : Q (m, 0) = (m : ℝ) ^ 2 := by
  simp [Q]


/-- Hence the axis weight is exactly `m^{-6}`. -/

theorem axis_weight (m : ℤ) : (Q (m, 0))⁻¹ ^ 3 = ((m : ℝ))⁻¹ ^ 6 := by
  rw [Q_axis, inv_pow, inv_pow, ← pow_mul]


/-- The axis carries rapidity `η = 0`. -/

theorem eta_axis {m : ℤ} (hm : m ≠ 0) : eta (m, 0) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hA : A (m, 0) = (m : ℝ) := by simp [A]
  have hX : X (m, 0) = (m : ℝ) := by simp [X]
  have hZ : Z (m, 0) = 1 := by rw [Z, hA, hX, div_self hmR]
  simp [eta, hZ]


/-- **Step 1 of Theorem 13.1, the axis**: the axis `n₀ = 0` contributes
`Σ_{m≥1} m^{-6} = ζ(6)`. -/

theorem hasSum_axis_zeta_six :
    HasSum (fun m : ℕ => (Q (((m : ℤ)), 0))⁻¹ ^ 3) (π ^ 6 / 945) := by
  have hterm : ∀ m : ℕ, (Q (((m : ℤ)), 0))⁻¹ ^ 3 = ((m : ℝ))⁻¹ ^ 6 := fun m => axis_weight _
  rw [show (fun m : ℕ => (Q (((m : ℤ)), 0))⁻¹ ^ 3) = (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6)
    from funext hterm]
  exact hasSum_zeta_six


end RayDecomposition



section RayDecompositionPos


/-- The zero term of the ray sum vanishes, so the same decomposition holds summed over
the positive multiplicities `m ≥ 1` only, as in the paper. -/

theorem hasSum_ray_decomposition_pos (S : Finset (ℤ × ℤ)) (T : ℝ) :
    HasSum (fun m : {m : ℕ // 1 ≤ m} => ∑ u ∈ S, (if eta ((m.1 : ℤ) * u.1, (m.1 : ℤ) * u.2) < T
        then (Q ((m.1 : ℤ) * u.1, (m.1 : ℤ) * u.2))⁻¹ ^ 3 else 0))
      ((π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0)) := by
  set F : ℕ → ℝ := fun m => ∑ u ∈ S, (if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
      then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0) with hF
  have hmain : HasSum F ((π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0)) := by
    rw [hF]
    exact hasSum_ray_decomposition S T
  have hsupp : Function.support F ⊆ {m : ℕ | 1 ≤ m} := by
    intro m hm
    rw [Function.mem_support] at hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exfalso
      apply hm
      rw [h0, hF]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      simp [Q]
    · exact hpos
  exact (hasSum_subtype_iff_of_support_subset (f := F) (s := {m : ℕ | 1 ≤ m}) hsupp).mpr hmain


end RayDecompositionPos


section WeightAndNorm


/-- The norm form factors through `X`: `N(p,q) = (p - φq)(p + q/φ)`, because
`φ - 1/φ = 1` (`φ² = φ + 1`). -/

theorem Nform_eq_X_mul (v : ℤ × ℤ) :
    ((Nform v : ℤ) : ℝ) = X v * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
  obtain ⟨p, q⟩ := v
  have hsq : φ ^ 2 = φ + 1 := phi_sq'
  have hφ : (φ : ℝ) ≠ 0 := phi_ne_zero
  simp only [Nform, X]
  push_cast
  have key : ((p : ℝ) ^ 2 - p * q - q ^ 2) * φ
      = ((p : ℝ) - φ * q) * ((p : ℝ) * φ + q) := by
    linear_combination ((p : ℝ) * q) * hsq
  field_simp at key ⊢
  linarith [key]


/-- On the chamber the second factor of the norm form is positive. -/

theorem Nform_factor_pos {v : ℤ × ℤ} (h : Chamber v) : 0 < (v.1 : ℝ) + (v.2 : ℝ) / φ := by
  have hX := X_pos_of_chamber h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have h1 := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have h2 : 0 < (v.2 : ℝ) / φ := div_pos hq phi_pos
  simp only [X] at hX
  nlinarith [hX, h2, hq, phi_pos]


/-- The norm form is positive on the chamber, as the paper's `N = x(p + q/φ)`. -/

theorem Nform_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < ((Nform v : ℤ) : ℝ) := by
  rw [Nform_eq_X_mul]
  exact mul_pos (X_pos_of_chamber h) (Nform_factor_pos h)


/-- The multiplicative form of `Q/N = A/(p + q/φ)`, without division. -/

theorem Q_mul_factor_eq (v : ℤ × ℤ) :
    Q v * ((v.1 : ℝ) + (v.2 : ℝ) / φ) = A v * ((Nform v : ℤ) : ℝ) := by
  rw [Q_eq_A_mul_X, Nform_eq_X_mul]
  ring


/-- The weight dominates the norm form on the chamber: `N ≤ Q`, because `A ≥ p + q/φ`. -/

theorem Nform_le_Q_of_chamber {v : ℤ × ℤ} (h : Chamber v) : ((Nform v : ℤ) : ℝ) ≤ Q v := by
  have hN := Nform_pos_of_chamber h
  have hB := Nform_factor_pos h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have h1 := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hφ : 1 / φ ≤ φ := by
    rw [div_le_iff₀ phi_pos]
    nlinarith [phi_sq', phi_pos]
  have hAB : (v.1 : ℝ) + (v.2 : ℝ) / φ ≤ A v := by
    have h3 : (v.2 : ℝ) / φ ≤ (v.2 : ℝ) * φ := by
      calc (v.2 : ℝ) / φ = (v.2 : ℝ) * (1 / φ) := by ring
        _ ≤ (v.2 : ℝ) * φ := mul_le_mul_of_nonneg_left hφ (le_of_lt hq)
    simp only [A]
    linarith
  have key : ((Nform v : ℤ) : ℝ) * ((v.1 : ℝ) + (v.2 : ℝ) / φ)
      ≤ Q v * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
    have h5 : ((v.1 : ℝ) + (v.2 : ℝ) / φ) * ((Nform v : ℤ) : ℝ)
        ≤ A v * ((Nform v : ℤ) : ℝ) := mul_le_mul_of_nonneg_right hAB (le_of_lt hN)
    rw [Q_mul_factor_eq]
    calc ((Nform v : ℤ) : ℝ) * ((v.1 : ℝ) + (v.2 : ℝ) / φ)
        = ((v.1 : ℝ) + (v.2 : ℝ) / φ) * ((Nform v : ℤ) : ℝ) := by ring
      _ ≤ A v * ((Nform v : ℤ) : ℝ) := h5
  exact le_of_mul_le_mul_right key hB


/-- The weight is at most twice the norm form on the chamber, `Q ≤ 2N`. -/

theorem Q_le_two_mul_Nform_of_chamber {v : ℤ × ℤ} (h : Chamber v) :
    Q v ≤ 2 * ((Nform v : ℤ) : ℝ) := by
  have hN := Nform_pos_of_chamber h
  have hB := Nform_factor_pos h
  obtain ⟨hq, hp⟩ := h
  have hq0 : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hAB : A v ≤ 2 * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
    have h2 : 0 < (v.2 : ℝ) / φ := div_pos hq0 phi_pos
    simp only [A]
    nlinarith [hp]
  have key : Q v * ((v.1 : ℝ) + (v.2 : ℝ) / φ)
      ≤ (2 * ((Nform v : ℤ) : ℝ)) * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
    rw [Q_mul_factor_eq]
    calc A v * ((Nform v : ℤ) : ℝ)
        ≤ (2 * ((v.1 : ℝ) + (v.2 : ℝ) / φ)) * ((Nform v : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_right hAB (le_of_lt hN)
      _ = (2 * ((Nform v : ℤ) : ℝ)) * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by ring
  exact le_of_mul_le_mul_right key hB


/-- **Summability transfer**: convergence of the rapidity-windowed primitive-ray norm
sum `Σ_{η(u)<T} N(u)^{-3}` is exactly what makes the windowed ray weight sum
`Σ_{η(u)<T} Q(u)^{-3}` of `Phi_eq_zeta_six_mul_raySum` converge, since `N ≤ Q ≤ 2N` on
the chamber. -/

theorem summable_ray_of_norm (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then ((Nform u.1 : ℤ) : ℝ)⁻¹ ^ 3 else 0)) :
    Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0) := by
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) h
  · split_ifs with hη
    · have hN := Nform_pos_of_chamber u.2.2
      have hQ : 0 < Q u.1 := lt_of_lt_of_le hN (Nform_le_Q_of_chamber u.2.2)
      exact pow_nonneg (le_of_lt (inv_pos.mpr hQ)) 3
    · exact le_rfl
  · split_ifs with hη
    · have hN := Nform_pos_of_chamber u.2.2
      have hQ : 0 < Q u.1 := lt_of_lt_of_le hN (Nform_le_Q_of_chamber u.2.2)
      have hNQ : ((Nform u.1 : ℤ) : ℝ) ≤ Q u.1 := Nform_le_Q_of_chamber u.2.2
      have h1 : (Q u.1)⁻¹ ≤ (((Nform u.1 : ℤ) : ℝ))⁻¹ := (inv_le_inv₀ hQ hN).mpr hNQ
      exact pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hQ)) h1 3
    · exact le_rfl


end WeightAndNorm



section InfiniteRayDecomposition


/-- The paper's one-cone chamber sum `Φ(T) = Σ_{v ∈ C, η(v) < T} q(v)^{-3}`: the sum
over the chamber points of weight `q^{-3}`, cut off at rapidity `T`. -/

noncomputable def Phi (T : ℝ) : ℝ :=
  ∑' v : {v : ℤ × ℤ // Chamber v}, (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0)


/-- The primitive-ray version of the same sum. -/

noncomputable def raySum (T : ℝ) : ℝ :=
  ∑' u : {u : ℤ × ℤ // Primitive u ∧ Chamber u},
    (if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)


/-- `(primitive ray, multiplicity) ↦ chamber point`. -/

noncomputable def rayMap (p : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) :
    {v : ℤ × ℤ // Chamber v} :=
  ⟨((p.2.1 : ℤ) * p.1.1.1, (p.2.1 : ℤ) * p.1.1.2), ray_multiple_chamber p.1.2.2 p.2.2⟩


theorem rayMap_injective : Function.Injective rayMap := by
  rintro ⟨⟨u₁, hprim₁, hch₁⟩, ⟨m₁, hm₁⟩⟩ ⟨⟨u₂, hprim₂, hch₂⟩, ⟨m₂, hm₂⟩⟩ h
  simp only [rayMap, Subtype.mk.injEq] at h
  obtain ⟨hm, hu⟩ := ray_unique hm₁ hm₂ hprim₁ hprim₂ h
  subst hm
  subst hu
  simp


theorem rayMap_surjective : Function.Surjective rayMap := by
  rintro ⟨v, hv⟩
  obtain ⟨⟨m, u⟩, ⟨hm, hprim, hvu⟩, -⟩ := exists_unique_ray hv
  have hch : Chamber u := by
    rw [hvu] at hv
    exact chamber_of_ray_chamber hm hv
  refine ⟨(⟨u, hprim, hch⟩, ⟨m, hm⟩), ?_⟩
  simp only [rayMap, Subtype.mk.injEq]
  exact hvu.symm


/-- **Step 1 of Theorem 13.1**: the chamber points are, bijectively, the positive
integer multiples of the primitive chamber points. -/

noncomputable def rayEquiv :
    ({u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) ≃ {v : ℤ × ℤ // Chamber v} :=
  Equiv.ofBijective rayMap ⟨rayMap_injective, rayMap_surjective⟩


@[simp] theorem rayEquiv_fst (p : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) :
    (rayEquiv p).1 = ((p.2.1 : ℤ) * p.1.1.1, (p.2.1 : ℤ) * p.1.1.2) := rfl


theorem summable_ray_indicator (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} => (Q u.1)⁻¹ ^ 3)) :
    Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0) := by
  refine Summable.of_norm_bounded h.norm (fun u => ?_)
  split_ifs with hη
  · exact le_rfl
  · simp


/-- The weight/rapidity bookkeeping along a ray, stated through the ray bijection: the
`(u, m)`-term of the product family is the weight of the dilated point. -/

theorem rayEquiv_weight (T : ℝ)
    (z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) :
    (if eta (rayEquiv z).1 < T then (Q (rayEquiv z).1)⁻¹ ^ 3 else 0)
      = (if eta z.1.1 < T then (Q z.1.1)⁻¹ ^ 3 else 0) * ((z.2.1 : ℝ))⁻¹ ^ 6 := by
  obtain ⟨⟨u, hprim, hch⟩, ⟨m, hm⟩⟩ := z
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  rw [rayEquiv_fst, eta_smul (m : ℤ) hmz u, Q_smul_inv_cube (m : ℤ) hmz u]
  by_cases hη : eta u < T
  · simp only [hη, if_true]
    push_cast
    ring
  · simp only [hη, if_false]
    ring


/-- Non-vacuity of the ray decomposition: if the windowed primitive-ray weight sum
converges, then so does the chamber sum `Φ(T)` — the ray decomposition transports
summability as well as the value. -/

theorem summable_Phi (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)) :
    Summable (fun v : {v : ℤ × ℤ // Chamber v} =>
      (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0)) := by
  have hfnorm : Summable (fun m : {m : ℕ // 1 ≤ m} => ‖((m : ℝ))⁻¹ ^ 6‖) :=
    (summable_zeta_six.subtype ({m : ℕ | 1 ≤ m})).norm
  have hprodsum : Summable (fun z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m} =>
      (if eta z.1.1 < T then (Q z.1.1)⁻¹ ^ 3 else 0) * ((z.2.1 : ℝ))⁻¹ ^ 6) :=
    summable_mul_of_summable_norm h.norm hfnorm
  have hcomp : Summable ((fun v : {v : ℤ × ℤ // Chamber v} =>
      (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0)) ∘ rayEquiv) :=
    hprodsum.congr (fun z => (rayEquiv_weight T z).symm)
  exact (Equiv.summable_iff rayEquiv).mp hcomp


/-- **Step 1 of Theorem 13.1, the ray decomposition of the chamber sum**: cutting the
chamber at rapidity `T` and summing `q^{-3}` costs the ray multiplicity
`ζ(6) = Σ_m m^{-6}`, because the rapidity is unchanged along a ray and the weight scales
by `m^{-6}`.  The hypothesis is the convergence of the primitive-ray sum (the fibre bound
of Step 4), which is what makes the decomposition of the infinite sum legitimate. -/

theorem Phi_eq_zeta_six_mul_raySum (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)) :
    Phi T = (π ^ 6 / 945) * raySum T := by
  have hgnorm : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      ‖if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0‖) := h.norm
  have hfnorm : Summable (fun m : {m : ℕ // 1 ≤ m} => ‖((m : ℝ))⁻¹ ^ 6‖) :=
    (summable_zeta_six.subtype ({m : ℕ | 1 ≤ m})).norm
  have hprod := tsum_mul_tsum_of_summable_norm (f := fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      (if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)) (g := fun m : {m : ℕ // 1 ≤ m} => ((m : ℝ))⁻¹ ^ 6)
      hgnorm hfnorm
  have hstep : (∑' z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m},
      (if eta ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2) < T
        then (Q ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2))⁻¹ ^ 3 else 0)) = Phi T := by
    rw [Phi, ← Equiv.tsum_eq rayEquiv (fun v : {v : ℤ × ℤ // Chamber v} =>
      (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0))]
    refine tsum_congr (fun z => ?_)
    simp only [rayEquiv_fst]
    rfl
  have key : (∑' z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m},
      (if eta ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2) < T
        then (Q ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2))⁻¹ ^ 3 else 0))
      = ∑' z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m},
        (if eta z.1.1 < T then (Q z.1.1)⁻¹ ^ 3 else 0) * ((z.2.1 : ℝ))⁻¹ ^ 6 := by
    refine tsum_congr (fun z => ?_)
    obtain ⟨⟨u, hprim, hch⟩, ⟨m, hm⟩⟩ := z
    have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    rw [eta_smul (m : ℤ) hmz u, Q_smul_inv_cube (m : ℤ) hmz u]
    by_cases hη : eta u < T
    · simp only [hη, if_true]
      push_cast
      ring
    · simp only [hη, if_false]
      ring
  -- the assembly: `Φ = (Σ_rays) · ζ(6)` and `ζ(6)` is the ray multiplicity `π^6/945`
  rw [← hstep, key, ← hprod, tsum_zeta_six_pos, raySum]
  ring



/-- **Step 1 of Theorem 13.1 with the norm-form hypothesis**: the same decomposition
with `Σ_u Q(u)^{-3}` replaced by the primitive-ray norm sum `Σ_u N(u)^{-3}`, which is the
convergence proved by the fibre bound (A1) and the comparison test (A2). -/

theorem Phi_eq_zeta_six_mul_raySum_of_norm (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then ((Nform u.1 : ℤ) : ℝ)⁻¹ ^ 3 else 0)) :
    Phi T = (π ^ 6 / 945) * raySum T :=
  Phi_eq_zeta_six_mul_raySum T (summable_ray_of_norm T h)


end InfiniteRayDecomposition


/-! ## Axiom audit -/


/-! ## Step 1 without a summability hypothesis (added on top of `ray_zeta.lean`) -/


/-! ## Step 1 without a summability hypothesis -/


/-- The cone threshold `κ(T) = φ·(e^{2T}+1)/(e^{2T}-1)`: on the chamber, `η(v) < T` forces
`p > κ(T)·q`, and `T > 0` forces `κ(T) > φ`. -/

noncomputable def kappa (T : ℝ) : ℝ := φ * (Real.exp (2 * T) + 1) / (Real.exp (2 * T) - 1)


theorem phi_lt_kappa {T : ℝ} (hT : 0 < T) : φ < kappa T := by
  have hE : (1 : ℝ) < Real.exp (2 * T) := by
    rw [Real.one_lt_exp_iff]; linarith
  have hpos : (0 : ℝ) < Real.exp (2 * T) - 1 := by linarith
  have hone : (1 : ℝ) < (Real.exp (2 * T) + 1) / (Real.exp (2 * T) - 1) := by
    rw [lt_div_iff₀ hpos]; linarith
  calc φ = φ * 1 := (mul_one φ).symm
    _ < φ * ((Real.exp (2 * T) + 1) / (Real.exp (2 * T) - 1)) :=
        mul_lt_mul_of_pos_left hone phi_pos
    _ = kappa T := by rw [kappa, mul_div_assoc]


/-- The rapidity cutoff implies the cone bound. -/

theorem kappa_mul_lt_of_eta_lt {v : ℤ × ℤ} (hch : Chamber v) {T : ℝ} (hT : 0 < T)
    (hη : eta v < T) : kappa T * (v.2 : ℝ) < (v.1 : ℝ) := by
  have hX : 0 < X v := X_pos_of_chamber hch
  have hZpos : 0 < Z v := lt_trans zero_lt_one (one_lt_Z_of_chamber hch)
  have hlog : Real.log (Z v) < 2 * T := by
    have h := hη; rw [eta] at h; linarith
  have hZlt : Z v < Real.exp (2 * T) := by
    calc Z v = Real.exp (Real.log (Z v)) := (Real.exp_log hZpos).symm
      _ < Real.exp (2 * T) := Real.exp_lt_exp.mpr hlog
  have hAX : A v < Real.exp (2 * T) * X v := by
    have h := hZlt
    rw [Z, div_lt_iff₀ hX] at h
    exact h
  have hEpos : (0 : ℝ) < Real.exp (2 * T) - 1 := by
    have hE : (1 : ℝ) < Real.exp (2 * T) := by rw [Real.one_lt_exp_iff]; linarith
    linarith
  simp only [A, X] at hAX
  rw [kappa, div_mul_eq_mul_div, div_lt_iff₀ hEpos]
  nlinarith


/-- On the cone `p > k·q` with `k > φ`, the weight dominates both coordinates. -/

theorem Q_ge_of_kappa {v : ℤ × ℤ} (hch : Chamber v) {k : ℝ} (hk : φ < k)
    (hp : k * (v.2 : ℝ) < (v.1 : ℝ)) :
    ((k ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2) / k ^ 2 ≤ Q v ∧
      (k ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2 ≤ Q v := by
  have hkpos : 0 < k := lt_trans phi_pos hk
  have hq : 0 < (v.2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hch.1
    linarith
  have hqk : (v.2 : ℝ) * k < (v.1 : ℝ) := by simpa [mul_comm] using hp
  have hsq : (v.2 : ℝ) ^ 2 * k ^ 2 ≤ (v.1 : ℝ) ^ 2 := by
    have h0 : 0 ≤ (v.2 : ℝ) * k := le_of_lt (mul_pos hq hkpos)
    have h1 := pow_lt_pow_left₀ hqk h0 (by norm_num : (2 : ℕ) ≠ 0)
    have h2 : ((v.2 : ℝ) * k) ^ 2 = (v.2 : ℝ) ^ 2 * k ^ 2 := by ring
    linarith
  have hmul : φ ^ 2 * ((v.2 : ℝ) ^ 2 * k ^ 2) ≤ φ ^ 2 * (v.1 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  constructor
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < k ^ 2)]
    simp only [Q]
    nlinarith
  · simp only [Q]
    nlinarith


/-- **The chamber sum converges at every rapidity**, with no hypothesis. -/

theorem summable_chamber_window (T : ℝ) :
    Summable (fun v : {v : ℤ × ℤ // Chamber v} =>
      if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0) := by
  by_cases hT : T ≤ 0
  · have hzero : ∀ v : {v : ℤ × ℤ // Chamber v},
        (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0) = 0 := by
      intro v
      rw [if_neg]
      have h := eta_pos_of_chamber v.2
      linarith
    simp only [hzero]
    exact summable_zero
  · have hTpos : 0 < T := not_le.mp hT
    have hk : φ < kappa T := phi_lt_kappa hTpos
    have hkpos : 0 < kappa T := lt_trans phi_pos hk
    have h1k : 0 < kappa T - φ := by linarith
    have h2k : 0 < kappa T + φ := by linarith [phi_pos]
    have hc' : 0 < (kappa T) ^ 2 - φ ^ 2 := by nlinarith [mul_pos h1k h2k]
    have hbase : Summable (fun n : ℤ => ((n : ℝ) ^ 2)⁻¹) := by
      have h := (Real.summable_one_div_int_add_rpow 0 2).mpr (by norm_num : (1 : ℝ) < 2)
      simpa [one_div, sq_abs] using h
    have hprod : Summable (fun z : ℤ × ℤ => ((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) :=
      Summable.mul_of_nonneg hbase hbase (fun _ => by positivity) (fun _ => by positivity)
    have hmajor : Summable (fun z : ℤ × ℤ =>
        (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹)) :=
      Summable.mul_left _ hprod
    have hmajor' := hmajor.subtype (fun v : ℤ × ℤ => Chamber v)
    have hmajor_nonneg : ∀ z : ℤ × ℤ,
        0 ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) := by
      intro z
      have hK : (0 : ℝ) ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ :=
        le_of_lt (inv_pos.mpr (div_pos (pow_pos hc' 2) (by positivity)))
      have h2 : (0 : ℝ) ≤ ((z.1 : ℝ) ^ 2)⁻¹ := by positivity
      have h3 : (0 : ℝ) ≤ ((z.2 : ℝ) ^ 2)⁻¹ := by positivity
      exact mul_nonneg hK (mul_nonneg h2 h3)
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hmajor'
    · split_ifs with hη
      · have hQpos : 0 < Q v.1 :=
          lt_of_lt_of_le (Nform_pos_of_chamber v.2) (Nform_le_Q_of_chamber v.2)
        positivity
      · exact le_refl (0 : ℝ)
    · split_ifs with hη
      · set c : ℝ := (kappa T) ^ 2 - φ ^ 2 with hcdef
        have hc : 0 < c := hc'
        obtain ⟨hpa, hqa⟩ := Q_ge_of_kappa v.2 hk (kappa_mul_lt_of_eta_lt v.2 hTpos hη)
        have hQpos : 0 < Q v.1 :=
          lt_of_lt_of_le (Nform_pos_of_chamber v.2) (Nform_le_Q_of_chamber v.2)
        have hq0 : 0 < (v.1.2 : ℝ) := by
          have hq1 : (1 : ℝ) ≤ (v.1.2 : ℝ) := by exact_mod_cast v.2.1
          linarith
        have hp0 : 0 < (v.1.1 : ℝ) := by
          have hp := kappa_mul_lt_of_eta_lt v.2 hTpos hη
          nlinarith
        have hN1 : (1 : ℝ) ≤ ((Nform v.1 : ℤ) : ℝ) := by
          have h0 : (0 : ℤ) < Nform v.1 := by exact_mod_cast Nform_pos_of_chamber v.2
          have h1 : (1 : ℤ) ≤ Nform v.1 := by omega
          exact_mod_cast h1
        have hQge1 : (1 : ℝ) ≤ Q v.1 := le_trans hN1 (Nform_le_Q_of_chamber v.2)
        have hAB : (c * (v.1.1 : ℝ) ^ 2 / (kappa T) ^ 2) * (c * (v.1.2 : ℝ) ^ 2) ≤
            (Q v.1) ^ 3 := by
          have h1 : (c * (v.1.1 : ℝ) ^ 2 / (kappa T) ^ 2) * (c * (v.1.2 : ℝ) ^ 2) ≤
              Q v.1 * Q v.1 :=
            mul_le_mul hpa hqa (by positivity) (le_of_lt hQpos)
          nlinarith [h1, hQge1, hQpos]
        have hEq : (c * (v.1.1 : ℝ) ^ 2 / (kappa T) ^ 2) * (c * (v.1.2 : ℝ) ^ 2)
            = (c ^ 2 / (kappa T) ^ 2) * ((v.1.1 : ℝ) ^ 2 * (v.1.2 : ℝ) ^ 2) := by
          field_simp
        have hinv : (Q v.1)⁻¹ ^ 3 ≤
            ((c ^ 2 / (kappa T) ^ 2) * ((v.1.1 : ℝ) ^ 2 * (v.1.2 : ℝ) ^ 2))⁻¹ := by
          rw [inv_pow]
          refine (inv_le_inv₀ (pow_pos hQpos 3) (by positivity)).mpr ?_
          rw [← hEq]
          exact hAB
        have hcomp : ((fun z : ℤ × ℤ => (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
            (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹)) ∘ Subtype.val) v
            = (c ^ 2 / (kappa T) ^ 2)⁻¹ * (((v.1.1 : ℝ) ^ 2)⁻¹ * ((v.1.2 : ℝ) ^ 2)⁻¹) := by
          simp only [Function.comp_apply, hcdef]
        rw [hcomp]
        exact le_trans hinv (le_of_eq (by rw [mul_inv, mul_inv]))
      · simpa only [Function.comp_apply] using hmajor_nonneg v.1


/-- **The primitive-ray window sum converges at every rapidity.** -/

theorem summable_ray_window (T : ℝ) :
    Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0) := by
  have hch := summable_chamber_window T
  have hinj : Function.Injective
      (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
        (⟨u.1, u.2.2⟩ : {v : ℤ × ℤ // Chamber v})) := by
    intro a b h
    have h1 : a.1 = b.1 := congrArg (fun x : {v : ℤ × ℤ // Chamber v} => x.1) h
    exact Subtype.ext h1
  have hcomp := hch.comp_injective hinj
  simpa [Function.comp_def] using hcomp


/-- **Step 1 of Theorem 13.1, unconditional**. -/

theorem Phi_eq_zeta_six_mul_raySum_unconditional (T : ℝ) :
    Phi T = (π ^ 6 / 945) * raySum T :=
  Phi_eq_zeta_six_mul_raySum T (summable_ray_window T)


/-! ## The other half of Step 1: both signs of `n₀` and the mirror factor `2`

`ray_zeta.lean` proves the decomposition for the one-cone sum.  The paper's Step 1 finishes
with `S(k) = ζ(6) + 2Φ(artanh(φ/k))`, the `2` counting the two signs of `n₀` and the `ζ(6)`
the axis `n₀ = 0`.  Below: the mirror `(p,q) ↦ (p,-q)` preserves `Q` and negates `η`, and
`summable_indicator_chamber` sums over the whole lattice, so the both-signs window sum
(axis excluded, where the axis is the already formalised `hasSum_axis_zeta_six`) is exactly
`2Φ(T)`.
-/


section BothSigns


open Classical


/-! ## The mirror of the chamber and the both-signs sum -/


/-- Negating `n₀` (the second coordinate). -/

def mirror (v : ℤ × ℤ) : ℤ × ℤ := (v.1, -v.2)


theorem mirror_mirror (v : ℤ × ℤ) : mirror (mirror v) = v := by
  simp [mirror]


/-- The weight is even in `n₀`. -/

theorem Q_mirror (v : ℤ × ℤ) : Q (mirror v) = Q v := by
  simp only [Q, mirror, Int.cast_neg]
  ring


/-- The rapidity changes sign under the mirror. -/

theorem eta_mirror_of_chamber {v : ℤ × ℤ} (h : Chamber v) : eta (mirror v) = -eta v := by
  have hA' : A (mirror v) = X v := by
    simp only [A, X, mirror, Int.cast_neg]; ring
  have hX' : X (mirror v) = A v := by
    simp only [X, A, mirror, Int.cast_neg]; ring
  have hratio : X v / A v = (A v / X v)⁻¹ := (inv_div (A v) (X v)).symm
  simp only [eta, Z, hA', hX']
  rw [hratio, Real.log_inv]
  ring


/-- The mirror of a chamber point is not a chamber point. -/

theorem not_chamber_mirror {v : ℤ × ℤ} (h : Chamber v) : ¬ Chamber (mirror v) := by
  obtain ⟨hq, -⟩ := h
  simp only [Chamber, mirror]
  rintro ⟨h1, -⟩
  omega


/-! ### The per-point bound used to sum over the whole lattice -/


theorem Q_inv_cube_le_majorant {v : ℤ × ℤ} {T : ℝ} (hT : 0 < T) (hch : Chamber v)
    (hη : eta v < T) :
    (Q v)⁻¹ ^ 3 ≤
      (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
        (((v.1 : ℝ) ^ 2)⁻¹ * ((v.2 : ℝ) ^ 2)⁻¹) := by
  have hk : φ < kappa T := phi_lt_kappa hT
  have hkpos : 0 < kappa T := lt_trans phi_pos hk
  have hc : 0 < (kappa T) ^ 2 - φ ^ 2 := by
    have h1 : 0 < kappa T - φ := by linarith
    have h2 : 0 < kappa T + φ := by linarith [phi_pos]
    nlinarith [mul_pos h1 h2]
  obtain ⟨hpa, hqa⟩ := Q_ge_of_kappa hch hk (kappa_mul_lt_of_eta_lt hch hT hη)
  have hQpos : 0 < Q v := lt_of_lt_of_le (Nform_pos_of_chamber hch) (Nform_le_Q_of_chamber hch)
  have hN1 : (1 : ℝ) ≤ ((Nform v : ℤ) : ℝ) := by
    have h0 : (0 : ℤ) < Nform v := by exact_mod_cast Nform_pos_of_chamber hch
    have h1 : (1 : ℤ) ≤ Nform v := by omega
    exact_mod_cast h1
  have hQge1 : (1 : ℝ) ≤ Q v := le_trans hN1 (Nform_le_Q_of_chamber hch)
  have hq0 : 0 < (v.2 : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hch.1
    linarith
  have hp0 : 0 < (v.1 : ℝ) := by
    have hp := kappa_mul_lt_of_eta_lt hch hT hη
    nlinarith
  have hAB : ((kappa T) ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2 / (kappa T) ^ 2 *
      (((kappa T) ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2) ≤ (Q v) ^ 3 := by
    have h1 : ((kappa T) ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2 / (kappa T) ^ 2 *
        (((kappa T) ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2) ≤ Q v * Q v :=
      mul_le_mul hpa hqa (by positivity) (le_of_lt hQpos)
    nlinarith [h1, hQge1, hQpos]
  have hEq : ((kappa T) ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2 / (kappa T) ^ 2 *
      (((kappa T) ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2)
      = (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2) *
        ((v.1 : ℝ) ^ 2 * (v.2 : ℝ) ^ 2) := by
    field_simp
  have hinv : (Q v)⁻¹ ^ 3 ≤
      ((((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2) *
        ((v.1 : ℝ) ^ 2 * (v.2 : ℝ) ^ 2))⁻¹ := by
    rw [inv_pow]
    refine (inv_le_inv₀ (pow_pos hQpos 3) (by positivity)).mpr ?_
    rw [← hEq]
    exact hAB
  refine le_trans hinv (le_of_eq ?_)
  rw [mul_inv, mul_inv]


/-! ### Summability of the chamber indicator over the whole lattice -/


theorem summable_indicator_chamber (T : ℝ) :
    Summable (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
  by_cases hT : T ≤ 0
  · have hzero : ∀ v : ℤ × ℤ,
        (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) = 0 := by
      intro v
      rw [if_neg]
      rintro ⟨hch, hη⟩
      have := eta_pos_of_chamber hch
      linarith
    simp only [hzero]
    exact summable_zero
  · have hTpos : 0 < T := not_le.mp hT
    have hk : φ < kappa T := phi_lt_kappa hTpos
    have hkpos : 0 < kappa T := lt_trans phi_pos hk
    have hc : 0 < (kappa T) ^ 2 - φ ^ 2 := by
      have h1 : 0 < kappa T - φ := by linarith
      have h2 : 0 < kappa T + φ := by linarith [phi_pos]
      nlinarith [mul_pos h1 h2]
    have hbase : Summable (fun n : ℤ => ((n : ℝ) ^ 2)⁻¹) := by
      have h := (Real.summable_one_div_int_add_rpow 0 2).mpr (by norm_num : (1 : ℝ) < 2)
      simpa [one_div, sq_abs] using h
    have hprod : Summable (fun z : ℤ × ℤ => ((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) :=
      Summable.mul_of_nonneg hbase hbase (fun _ => by positivity) (fun _ => by positivity)
    have hmajor : Summable (fun z : ℤ × ℤ =>
        (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹)) :=
      Summable.mul_left _ hprod
    have hmajor_nonneg : ∀ z : ℤ × ℤ,
        (0 : ℝ) ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) := by
      intro z
      have hK : (0 : ℝ) ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ :=
        le_of_lt (inv_pos.mpr (div_pos (pow_pos hc 2) (pow_pos hkpos 2)))
      have h2 : (0 : ℝ) ≤ ((z.1 : ℝ) ^ 2)⁻¹ := by positivity
      have h3 : (0 : ℝ) ≤ ((z.2 : ℝ) ^ 2)⁻¹ := by positivity
      exact mul_nonneg hK (mul_nonneg h2 h3)
    classical
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hmajor
    · split_ifs with h
      · have hQpos : 0 < Q v :=
          lt_of_lt_of_le (Nform_pos_of_chamber h.1) (Nform_le_Q_of_chamber h.1)
        positivity
      · exact le_refl (0 : ℝ)
    · split_ifs with h
      · exact Q_inv_cube_le_majorant hTpos h.1 h.2
      · exact hmajor_nonneg v


/-! ### The both-signs window sum -/


/-- The chamber with **both signs** of `n₀` (axis excluded), cut at `|η| < T`. -/

noncomputable def PhiTwo (T : ℝ) : ℝ :=
  ∑' v : {v : ℤ × ℤ // φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0},
    if |eta v.1| < T then (Q v.1)⁻¹ ^ 3 else 0


/-- **The factor 2 of Step 1**: the both-signs window sum over the chamber minus its axis is
twice the one-cone sum, because the mirror `(p,q) ↦ (p,-q)` preserves `Q` and negates `η`. -/

theorem PhiTwo_eq_two_mul_Phi (T : ℝ) (hT : 0 < T) : PhiTwo T = 2 * Phi T := by
  classical
  have hGsum : Summable (fun v : ℤ × ℤ =>
      if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := summable_indicator_chamber T
  have hGH : (fun v : ℤ × ℤ => if Chamber (mirror v) ∧ eta (mirror v) < T
      then (Q v)⁻¹ ^ 3 else 0)
      = (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) ∘ mirror := by
    funext v
    simp only [Function.comp, Q_mirror, mirror_mirror]
  have hHsum : Summable (fun v : ℤ × ℤ =>
      if Chamber (mirror v) ∧ eta (mirror v) < T then (Q v)⁻¹ ^ 3 else 0) := by
    rw [hGH]
    exact hGsum.comp_injective (fun a b h => by
      have h1 : mirror (mirror a) = mirror (mirror b) := congrArg mirror h
      rwa [mirror_mirror, mirror_mirror] at h1)
  -- the pointwise identity
  have hFG : ∀ v : ℤ × ℤ,
      (if φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 ∧ |eta v| < T then (Q v)⁻¹ ^ 3 else 0)
        = (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)
          + (if Chamber (mirror v) ∧ eta (mirror v) < T then (Q v)⁻¹ ^ 3 else 0) := by
    intro v
    obtain ⟨p, q⟩ := v
    by_cases hq : 1 ≤ q
    · -- `q ≥ 1`: the point lies in the chamber iff `φq < p`
      have hqpos : (0 : ℤ) < q := by omega
      have hqne : (q : ℤ) ≠ 0 := by omega
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
      have habs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hqR
      have hmir : ¬ Chamber (mirror (p, q)) := by
        simp only [Chamber, mirror]
        rintro ⟨h1, -⟩
        omega
      have hH0 : (if Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < T
          then (Q (p, q))⁻¹ ^ 3 else 0) = 0 := if_neg (fun h => hmir h.1)
      by_cases hpq : φ * (q : ℝ) < (p : ℝ)
      · have hch : Chamber (p, q) := ⟨hq, hpq⟩
        have hpos : 0 < eta (p, q) := eta_pos_of_chamber hch
        have hF : (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T)
            ↔ |eta (p, q)| < T := by
          rw [habs]
          exact ⟨fun h => h.2.2, fun h => ⟨hpq, hqne, h⟩⟩
        have hG : (Chamber (p, q) ∧ eta (p, q) < T) ↔ eta (p, q) < T :=
          ⟨fun h => h.2, fun h => ⟨hch, h⟩⟩
        have hE : |eta (p, q)| < T ↔ eta (p, q) < T := by rw [abs_of_pos hpos]
        by_cases h : |eta (p, q)| < T
        · rw [if_pos ⟨by rw [habs]; exact hpq, hqne, h⟩, if_pos ⟨hch, hE.mp h⟩, hH0]
          ring
        · rw [if_neg (fun hh => h hh.2.2), if_neg (fun hh => h (hE.mpr hh.2)), hH0]
          ring
      · have hF : ¬ (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T) := by
          rintro ⟨h1, -, -⟩
          rw [habs] at h1
          exact hpq h1
        have hG : ¬ (Chamber (p, q) ∧ eta (p, q) < T) := fun h => hpq h.1.2
        rw [if_neg hF, if_neg hG, hH0]
        ring
    · -- `q ≤ 0`
      have hqle : q ≤ 0 := by omega
      have hnotch : ¬ Chamber (p, q) := by
        simp only [Chamber]
        rintro ⟨h1, -⟩
        omega
      have hG0 : (if Chamber (p, q) ∧ eta (p, q) < T then (Q (p, q))⁻¹ ^ 3 else 0) = 0 :=
        if_neg (fun h => hnotch h.1)
      rcases lt_or_eq_of_le hqle with hqneg | hq0
      · -- `q ≤ -1`: the mirror is the chamber point
        have hqneg' : (q : ℝ) < 0 := by exact_mod_cast hqneg
        have habs : |(q : ℝ)| = -(q : ℝ) := abs_of_neg hqneg'
        have hm1 : (1 : ℤ) ≤ -q := by omega
        by_cases hpq : φ * (-(q : ℝ)) < (p : ℝ)
        · have hchm : Chamber (mirror (p, q)) := by
            simp only [Chamber, mirror]
            exact ⟨by simpa using hm1, by simpa using hpq⟩
          have hηe : eta (mirror (p, q)) = -eta (p, q) := by
            have h2 := eta_mirror_of_chamber (v := mirror (p, q)) hchm
            rw [mirror_mirror] at h2
            linarith
          have hneg : eta (p, q) < 0 := by
            have hpos : 0 < eta (mirror (p, q)) := eta_pos_of_chamber hchm
            linarith [hηe]
          have hEta : |eta (p, q)| < T ↔ eta (mirror (p, q)) < T := by
            rw [abs_of_neg hneg, ← hηe]
          by_cases h : eta (mirror (p, q)) < T
          · rw [hG0, if_pos ⟨by rw [habs]; linarith, by omega, hEta.mpr h⟩,
              if_pos ⟨hchm, h⟩]
            ring
          · rw [hG0, if_neg (fun hh => h (hEta.mp hh.2.2)), if_neg (fun hh => h hh.2)]
            ring
        · have hF : ¬ (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T) := by
            rintro ⟨h1, -, -⟩
            rw [habs] at h1
            exact hpq (by linarith)
          have hH : ¬ (Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < T) :=
            fun h => hpq (by simpa [mirror] using h.1.2)
          rw [hG0, if_neg hF, if_neg hH]
          ring
      · -- `q = 0`: the axis, excluded on both sides
        have hq0R : (q : ℝ) = 0 := by exact_mod_cast hq0
        have hmir0 : mirror (p, q) = (p, q) := by simp [mirror, hq0]
        have hF : ¬ (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T) :=
          fun h => h.2.1 hq0
        have hH : ¬ (Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < T) := by
          rw [hmir0]
          exact fun h => hnotch h.1
        rw [hG0, if_neg hF, if_neg hH]
        ring
  -- the indicator form of `Phi`
  have hPhi : Phi T = ∑' v : ℤ × ℤ, (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
    have hind : (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)
        = {v : ℤ × ℤ | Chamber v}.indicator (fun v => if eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
      funext v
      by_cases hc : Chamber v <;> by_cases hη : eta v < T <;>
        simp [Set.indicator_apply, hc, hη]
    rw [hind, ← tsum_subtype]
    rfl
  -- the indicator form of `PhiTwo`
  have hTwo : PhiTwo T = ∑' v : ℤ × ℤ,
      (if φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 ∧ |eta v| < T then (Q v)⁻¹ ^ 3 else 0) := by
    have hind : (fun v : ℤ × ℤ => if φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 ∧ |eta v| < T
        then (Q v)⁻¹ ^ 3 else 0)
        = {v : ℤ × ℤ | φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0}.indicator
            (fun v => if |eta v| < T then (Q v)⁻¹ ^ 3 else 0) := by
      funext v
      by_cases hc : φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 <;>
        by_cases hη : |eta v| < T <;> simp [Set.indicator_apply, hc, hη]
    rw [hind, ← tsum_subtype]
    rfl
  rw [hTwo, hPhi]
  simp only [hFG]
  rw [Summable.tsum_add hGsum hHsum]
  rw [show (∑' v : ℤ × ℤ, if Chamber (mirror v) ∧ eta (mirror v) < T then (Q v)⁻¹ ^ 3 else 0)
      = ∑' v : ℤ × ℤ, (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) from by
    have hbij : Function.Bijective mirror :=
      ⟨fun a b h => by
        have h1 : mirror (mirror a) = mirror (mirror b) := congrArg mirror h
        rwa [mirror_mirror, mirror_mirror] at h1,
      fun b => ⟨mirror b, mirror_mirror b⟩⟩
    rw [hGH]
    exact Equiv.tsum_eq (Equiv.ofBijective mirror hbij)
      (fun v => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)]
  ring


end BothSigns


end GoldenAmplitude


/-! ============================================================================
    Part 3: Step 5, copied verbatim from `results/lean/step5_chi5.lean`
    (in its own namespace `GoldenStep5`).
    ============================================================================ -/

open scoped LSeries.notation
open LSeries

namespace GoldenStep5

/-! ## 1. The quadratic character of conductor 5 -/

/-- The paper's `chi5`: the quadratic character of conductor `5`, read on `Nat`.
`chi5(n) = 1` for `n = +-1 (5)`, `-1` for `n = +-2 (5)`, `0` for `5 | n`. -/
def chi5 (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

/-- `chi5` only depends on `n` mod `5`. -/
theorem chi5_eq_chi5_mod (n : ℕ) : chi5 n = chi5 (n % 5) := by
  unfold chi5
  rw [Nat.mod_mod]

/-- `chi5(n) = 0` exactly for the multiples of `5`. -/
theorem chi5_eq_zero_iff (n : ℕ) : chi5 n = 0 ↔ 5 ∣ n := by
  rw [chi5_eq_chi5_mod, Nat.dvd_iff_mod_eq_zero]
  have h : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 5 <;> simp [chi5]

theorem chi5_one : chi5 1 = 1 := by
  unfold chi5
  norm_num

/-- `chi5` is completely multiplicative: this is what makes `L(3, chi5)` a Dirichlet
`L`-value with an Euler product. -/
theorem chi5_mul (m n : ℕ) : chi5 (m * n) = chi5 m * chi5 n := by
  have ha : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hb : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [chi5_eq_chi5_mod (m * n), chi5_eq_chi5_mod m, chi5_eq_chi5_mod n, Nat.mul_mod,
    ← chi5_eq_chi5_mod]
  interval_cases hm : m % 5 <;> interval_cases hn : n % 5 <;> simp [chi5]

/-- `chi5` takes the values `0, +-1`; in particular it is bounded by `1`. -/
theorem chi5_eq_or (n : ℕ) : chi5 n = 0 ∨ chi5 n = 1 ∨ chi5 n = -1 := by
  have h : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [chi5_eq_chi5_mod]
  interval_cases n % 5 <;> simp [chi5]

theorem abs_chi5_le_one (n : ℕ) : |(chi5 n : ℝ)| ≤ 1 := by
  rcases chi5_eq_or n with h | h | h <;> simp [h]

theorem chi5_sq (n : ℕ) : chi5 n * chi5 n = if 5 ∣ n then 0 else 1 := by
  by_cases h : 5 ∣ n
  · rw [if_pos h, (chi5_eq_zero_iff n).2 h, mul_zero]
  · rw [if_neg h]
    rcases chi5_eq_or n with h0 | h1 | hm1
    · exact absurd ((chi5_eq_zero_iff n).1 h0) h
    · rw [h1, mul_one]
    · rw [hm1]; norm_num

/-- The character is non-principal at `5`: `chi5(5) = 0`. -/
theorem chi5_five : chi5 5 = 0 := (chi5_eq_zero_iff 5).2 dvd_rfl

/-! ## 2. The arithmetic function `N |-> sum_{e | N} chi5(e)` of (12.6)-(12.7) -/

/-- The right side of the paper's (12.6), as a function of the norm `N`. -/
def fibreCount (N : ℕ) : ℤ := ∑ e ∈ N.divisors, chi5 e

/-- The same function, read in `ℝ` (the weight `N^-3` lives there). -/
noncomputable def fibreCountR (N : ℕ) : ℝ := (fibreCount N : ℝ)

theorem fibreCount_one : fibreCount 1 = 1 := by
  simp [fibreCount, chi5]

theorem fibreCountR_eq (N : ℕ) : fibreCountR N = ∑ e ∈ N.divisors, (chi5 e : ℝ) := by
  simp [fibreCountR, fibreCount]

/-! ## 3. The weight `N |-> N^-3` and summability -/

/-- The paper's weight `N^-3`, written as `((N : ℝ)^3)^-1`. -/
noncomputable def w (n : ℕ) : ℝ := ((n : ℝ) ^ 3)⁻¹

/-- The paper's character, as a complex sequence (the input of an `L`-series). -/
def chi5C : ℕ → ℂ := fun n => (chi5 n : ℂ)

theorem norm_chi5C_le_one (n : ℕ) : ‖chi5C n‖ ≤ 1 := by
  have h := abs_chi5_le_one n
  rw [chi5C, Complex.norm_intCast]
  exact h

/-- `sum n^-3` converges (the `p`-series at `p = 3`). -/
theorem summable_w : Summable w :=
  (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)

/-- `sum chi5(n) n^-3` converges, by comparison with `sum n^-3`. -/
theorem summable_chi5_w : Summable (fun n : ℕ => (chi5 n : ℝ) * w n) := by
  refine Summable.of_norm_bounded (g := w) summable_w (fun n => ?_)
  have h1 : (0 : ℝ) ≤ w n := by unfold w; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  calc |(chi5 n : ℝ)| * w n ≤ 1 * w n := mul_le_mul_of_nonneg_right (abs_chi5_le_one n) h1
    _ = w n := one_mul _

/-- The `L`-value `L(3, chi5) = sum chi5(n) n^-3`. -/
noncomputable def Lchi5 : ℝ := ∑' n : ℕ, (chi5 n : ℝ) * w n

/-- `zeta(3) = sum n^-3`. -/
noncomputable def Lzeta3 : ℝ := ∑' n : ℕ, w n

/-- **`L(chi5, 3)` is summable at `s = 3`** in the `LSeries` sense. -/
theorem LSeriesSummable_chi5C : LSeriesSummable chi5C (3 : ℂ) := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := (3 : ℂ)) ?_
  have hbdd : ∃ C, ∀ n ≠ 0, ‖chi5C n‖ ≤ C := ⟨1, fun n _ => norm_chi5C_le_one n⟩
  have hab : LSeries.abscissaOfAbsConv chi5C ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_le_const hbdd
  have h3 : ((3 : ℂ).re : EReal) = ((3 : ℝ) : EReal) := by norm_num
  rw [h3]
  exact lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr (by norm_num))

theorem LSeriesSummable_one : LSeriesSummable (1 : ℕ → ℂ) (3 : ℂ) :=
  LSeriesSummable_one_iff.mpr (by norm_num)

/-! ## 4. Term computations: the `L`-series of `chi5`, of `1`, and of `chi5 * 1` -/

/-- The complex power at the natural number `3` is the natural power (the
`L`-series term is written with a complex exponent). -/
theorem cpow_three (x : ℂ) : x ^ (3 : ℂ) = x ^ 3 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem term_chi5C (n : ℕ) : LSeries.term chi5C (3 : ℂ) n = ((chi5 n : ℝ) * w n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero, w, chi5]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [chi5C, w]
    push_cast
    rw [div_eq_mul_inv, cpow_three]

/-- The single-cast form of `term_chi5C` (the form `Complex.hasSum_ofReal` expects). -/
theorem term_chi5C' (n : ℕ) :
    LSeries.term chi5C (3 : ℂ) n = ((((chi5 n : ℝ) * w n : ℝ)) : ℂ) := by
  rw [term_chi5C, Complex.ofReal_mul]

theorem term_one (n : ℕ) : LSeries.term (1 : ℕ → ℂ) (3 : ℂ) n = ((w n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero, w]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [Pi.one_apply, w]
    push_cast
    rw [div_eq_mul_inv, one_mul, cpow_three]

/-- The Dirichlet convolution `chi5 * 1` evaluated at `N` is the paper's divisor sum. -/
theorem convolution_chi5C_one (N : ℕ) :
    (chi5C ⍟ (1 : ℕ → ℂ)) N = ((fibreCountR N : ℝ) : ℂ) := by
  simp only [LSeries.convolution_def, chi5C, Pi.one_apply, mul_one]
  rw [Nat.sum_divisorsAntidiagonal (f := fun a _ => ((chi5 a : ℤ) : ℂ)), fibreCountR_eq]
  push_cast
  rfl

theorem term_convolution_chi5C_one (N : ℕ) :
    LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ) N
      = ((fibreCountR N : ℝ) * w N : ℂ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [LSeries.term_zero, fibreCount, fibreCountR, w]
  · rw [LSeries.term_of_ne_zero hN, convolution_chi5C_one]
    simp only [w]
    push_cast
    rw [div_eq_mul_inv, cpow_three]

/-- The single-cast form of `term_convolution_chi5C_one`. -/
theorem term_convolution_chi5C_one' (N : ℕ) :
    LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ) N
      = ((((fibreCountR N : ℝ) * w N : ℝ)) : ℂ) := by
  rw [term_convolution_chi5C_one, Complex.ofReal_mul]

/-! ## 5. (12.7): `L(chi5 * 1, 3) = zeta(3) L(chi5, 3)` -/

/-- The complex form of the paper's (12.7): the `L`-series of the divisor sum
`N |-> sum_{e | N} chi5(e)` is the product of `L(chi5, .)` and `zeta`. -/
theorem LSeries_chi5_convolution :
    LSeries (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ) = LSeries chi5C (3 : ℂ) * riemannZeta 3 := by
  rw [LSeries_convolution' LSeriesSummable_chi5C LSeriesSummable_one,
    LSeries_one_eq_riemannZeta (by norm_num)]

/-- The real value `L(chi5,3)` is the complex `L`-series at `s = 3`. -/
theorem LSeries_chi5C_eq : LSeries chi5C (3 : ℂ) = ((Lchi5 : ℝ) : ℂ) := by
  have h : HasSum (LSeries.term chi5C (3 : ℂ)) (LSeries chi5C (3 : ℂ)) :=
    LSeriesSummable_chi5C.LSeriesHasSum
  rw [show LSeries.term chi5C (3 : ℂ)
      = fun n : ℕ => ((((chi5 n : ℝ) * w n : ℝ)) : ℂ) from funext fun n => term_chi5C' n] at h
  have hreal : HasSum (fun n : ℕ => (chi5 n : ℝ) * w n) Lchi5 := summable_chi5_w.hasSum
  exact ((Complex.hasSum_ofReal.mpr hreal).unique h).symm

/-- `L(1, 3) = zeta(3)` on the real side. -/
theorem LSeries_one_eq : LSeries (1 : ℕ → ℂ) (3 : ℂ) = ((Lzeta3 : ℝ) : ℂ) := by
  have h : HasSum (LSeries.term (1 : ℕ → ℂ) (3 : ℂ)) (LSeries (1 : ℕ → ℂ) (3 : ℂ)) :=
    LSeriesSummable_one.LSeriesHasSum
  rw [show LSeries.term (1 : ℕ → ℂ) (3 : ℂ) = fun n : ℕ => (((w n : ℝ)) : ℂ)
      from funext fun n => term_one n] at h
  have hreal : HasSum w Lzeta3 := summable_w.hasSum
  exact ((Complex.hasSum_ofReal.mpr hreal).unique h).symm

theorem riemannZeta_three : riemannZeta (3 : ℂ) = ((Lzeta3 : ℝ) : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta (by norm_num : (1 : ℝ) < (3 : ℂ).re)]
  exact LSeries_one_eq

/-- **Equation (12.7) of the paper, as a real statement**: the divisor sum of `chi5`
weighted by `N^-3` sums to `zeta(3) L(3, chi5)`. -/
theorem hasSum_fibreCount_w :
    HasSum (fun N : ℕ => (fibreCountR N : ℝ) * w N) (Lchi5 * Lzeta3) := by
  have h : HasSum (LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ))
      ((Lchi5 : ℂ) * (Lzeta3 : ℂ)) := by
    have h0 : HasSum (LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ))
        (LSeries (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ)) :=
      (LSeriesSummable_chi5C.convolution LSeriesSummable_one).LSeriesHasSum
    rw [LSeries_chi5_convolution, LSeries_chi5C_eq, riemannZeta_three] at h0
    exact h0
  rw [show LSeries.term (chi5C ⍟ (1 : ℕ → ℂ)) (3 : ℂ)
      = fun N : ℕ => ((((fibreCountR N : ℝ) * w N : ℝ)) : ℂ)
      from funext fun N => term_convolution_chi5C_one' N] at h
  rw [← Complex.ofReal_mul] at h
  exact Complex.hasSum_ofReal.mp h

/-- Equation (12.7) in `tsum` form. -/
theorem tsum_fibreCount_w :
    ∑' N : ℕ, (fibreCountR N : ℝ) * w N = Lchi5 * Lzeta3 :=
  hasSum_fibreCount_w.tsum_eq

/-- Equation (12.7) with the paper's own spelling `sum_{e|N} chi5(e)` and `N^-3`. -/
theorem tsum_divisorSum_inv_cube :
    ∑' N : ℕ, (∑ e ∈ N.divisors, (chi5 e : ℝ)) * w N = Lchi5 * Lzeta3 := by
  rw [← tsum_fibreCount_w]
  exact tsum_congr fun N => by rw [fibreCountR_eq]


/-! ## 6. The fundamental domain `D`, and (12.7) with the sum over `D`

`Fund` and `Nform` are copied verbatim from `results/lean/amplitude_phi.lean`, as
are the two lemmas `Fund.q_sq_le` and `Fund.fibre_finite`.
-/

/-- The fundamental domain `D = {q >= 1, p >= 2q}` of the paper. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ 2 * v.2 ≤ v.1

/-- The norm form `N(p,q) = p^2 - pq - q^2` of `Z[phi]`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

/-- A reduced pair of norm `N` has `q^2 <= N`. -/
theorem Fund.q_sq_le {d : ℤ × ℤ} (hd : Fund d) {N : ℤ} (hN : Nform d = N) : d.2 ^ 2 ≤ N := by
  obtain ⟨hq, hpq⟩ := hd
  have hfac : Nform d - d.2 ^ 2 = (d.1 - 2 * d.2) * (d.1 + d.2) := by
    simp only [Nform]; ring
  rw [hN] at hfac
  have h1 : 0 ≤ d.1 - 2 * d.2 := by omega
  have h2 : 0 ≤ d.1 + d.2 := by omega
  have h3 : 0 ≤ (d.1 - 2 * d.2) * (d.1 + d.2) := mul_nonneg h1 h2
  linarith [hfac, h3]

/-- The fibre of the norm over a value `N` in the fundamental domain is finite. -/
theorem Fund.fibre_finite (N : ℤ) :
    {d : ℤ × ℤ | Fund d ∧ Nform d = N}.Finite := by
  refine Set.Finite.subset
    ((Finset.Icc (-(4 * N)) (4 * N)).finite_toSet.prod (Finset.Icc (1 : ℤ) N).finite_toSet)
    ?_
  rintro ⟨p, q⟩ ⟨hd, hN⟩
  obtain ⟨hq1, hpq⟩ := hd
  have hq2 : q ^ 2 ≤ N := Fund.q_sq_le ⟨hq1, hpq⟩ hN
  have hfac : 4 * N - p ^ 2 = (p - 2 * q) * (3 * p + 2 * q) := by
    rw [← hN]
    simp only [Nform]
    ring
  have h1 : 0 ≤ p - 2 * q := by omega
  have h2 : 0 ≤ 3 * p + 2 * q := by omega
  have h3 : 0 ≤ (p - 2 * q) * (3 * p + 2 * q) := mul_nonneg h1 h2
  have hp4 : p ^ 2 ≤ 4 * N := by linarith
  have hp2 : 2 ≤ p := by omega
  have hqN : q ≤ N := by nlinarith
  have hpN : p ≤ 4 * N := by nlinarith
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · constructor <;> omega
  · exact ⟨hq1, hqN⟩

/-- On the fundamental domain the norm is at least `1`. -/
theorem Fund.one_le_Nform {d : ℤ × ℤ} (hd : Fund d) : 1 ≤ Nform d := by
  have h1 : d.2 ^ 2 ≤ Nform d := Fund.q_sq_le hd rfl
  have h2 : 1 ≤ d.2 := hd.1
  nlinarith

/-- The fibre of the norm over `N`, as a set. -/
def fib (N : ℕ) : Set (ℤ × ℤ) := {d : ℤ × ℤ | Fund d ∧ Nform d = (N : ℤ)}

theorem fib_finite (N : ℕ) : (fib N).Finite := Fund.fibre_finite (N : ℤ)

/-- **The fibre sum**: on the fibre over `N` the weight is the constant `N^-3`. -/
theorem tsum_fib (N : ℕ) :
    ∑' d : {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}, ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹
      = (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) * w N := by
  have hfin : (fib N).Finite := fib_finite N
  haveI hFt : Fintype {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} := hfin.fintype
  rw [tsum_fintype]
  have hconst : ∀ d : {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)},
      ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹ = ((N : ℝ) ^ 3)⁻¹ := by
    intro d
    rw [d.2.2]
    push_cast
    rfl
  trans ∑ _d : {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}, ((N : ℝ) ^ 3)⁻¹
  · exact Finset.sum_congr rfl fun d _ => hconst d
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w, Nat.card_eq_fintype_card]

/-- The map from the disjoint union of the norm fibres to the fundamental domain is
a bijection (Step 5's "`D` is a fundamental domain for the unit group"). -/
noncomputable def fibEquiv :
    (Σ N : ℕ, {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}) ≃ {d : ℤ × ℤ // Fund d} where
  toFun s := ⟨s.2.1, s.2.2.1⟩
  invFun d := ⟨(Nform d.1).toNat, ⟨d, by
    refine ⟨d.2, ?_⟩
    have h1 := Fund.one_le_Nform d.2
    omega⟩⟩
  left_inv := by
    rintro ⟨N, ⟨d, hd, hN⟩⟩
    have hN' : (Nform d).toNat = N := by
      have h1 : Nform d = (N : ℤ) := hN
      have h2 := Fund.one_le_Nform hd
      omega
    subst hN'
    simp
  right_inv := by
    intro d
    rfl

/-- The sum over the fundamental domain, reindexed by the norm fibres. -/
theorem sum_over_D_eq_sum_fib
    (hsumm : Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹)) :
    ∑' d : {d : ℤ × ℤ // Fund d}, ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹
      = ∑' N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) * w N := by
  have hsumm' : Summable (fun p : (Σ N : ℕ, {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)}) =>
      ((Nform (p.2.1 : ℤ × ℤ) : ℝ) ^ 3)⁻¹) :=
    fibEquiv.summable_iff.mpr hsumm
  rw [← fibEquiv.tsum_eq (fun d : {d : ℤ × ℤ // Fund d} => ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹)]
  simp only [fibEquiv, Equiv.coe_fn_mk]
  rw [Summable.tsum_sigma hsumm']
  exact tsum_congr fun N => tsum_fib N

/-- **Equation (12.7) of the paper, with the sum over the fundamental domain `D`**:
given Step 5's geometric input (12.6) `#{d in D : N(d) = N} = sum_{e | N} chi5(e)`
and the convergence of the weighted sum over `D` (Step 4 / A2),
`sum_{d in D} N(d)^-3 = zeta(3) L(3, chi5)`. -/
theorem sum_over_D_inv_cube
    (hcard : ∀ N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) = fibreCountR N)
    (hsumm : Summable (fun d : {d : ℤ × ℤ // Fund d} => ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹)) :
    ∑' d : {d : ℤ × ℤ // Fund d}, ((Nform (d : ℤ × ℤ) : ℝ) ^ 3)⁻¹ = Lchi5 * Lzeta3 := by
  rw [sum_over_D_eq_sum_fib hsumm]
  rw [show (∑' N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ) * w N)
      = ∑' N : ℕ, fibreCountR N * w N from tsum_congr fun N => by rw [hcard N]]
  exact tsum_fibreCount_w


/-! ## 7. The arithmetic constant of Theorem 13.1, with (12.7) substituted -/

section Constant

open scoped goldenRatio

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := by
  rw [sq]; exact Real.mul_self_sqrt (by norm_num)

theorem sqrt5_ne_zero : (Real.sqrt 5 : ℝ) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.2 (by norm_num))

theorem phi_ne_zero : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero

/-- The arithmetic reduction of Theorem 13.1, copied verbatim from
`results/lean/amplitude_phi.lean` (`amplitude_constant`):
`(2φ/√5)^{-3}·(2/(2 log φ)) = 5√5/(8φ³ log φ)`. -/
theorem amplitude_constant :
    (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (2 / (2 * Real.log φ))
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := by
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := sqrt5_ne_zero
  have hl : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos Real.one_lt_goldenRatio)
  rw [inv_div]
  field_simp
  nlinarith [sq5]

/-- **Theorem 13.1's constant with (12.7) substituted**: the coefficient of `T` in
`Φ(T)` is `(2/(2 log φ))·(2φ/√5)^{-3}·ζ(3)L(3,χ₅) = 5√5/(8φ³ log φ)·ζ(3)L(3,χ₅)`,
which is the printed `(5√5/(8φ³ log φ))ζ(3)L(3,χ₅)` of the theorem. -/
theorem amplitude_constant_chi5 :
    (2 / (2 * Real.log φ)) * ((2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (Lchi5 * Lzeta3))
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) * (Lchi5 * Lzeta3) := by
  rw [← mul_assoc, mul_comm (2 / (2 * Real.log φ)), amplitude_constant]

end Constant

end GoldenStep5

#print axioms GoldenStep5.chi5_eq_zero_iff
#print axioms GoldenStep5.chi5_mul
#print axioms GoldenStep5.chi5_sq
#print axioms GoldenStep5.summable_chi5_w
#print axioms GoldenStep5.LSeriesSummable_chi5C
#print axioms GoldenStep5.term_chi5C
#print axioms GoldenStep5.convolution_chi5C_one
#print axioms GoldenStep5.LSeries_chi5_convolution
#print axioms GoldenStep5.LSeries_chi5C_eq
#print axioms GoldenStep5.riemannZeta_three
#print axioms GoldenStep5.hasSum_fibreCount_w
#print axioms GoldenStep5.tsum_divisorSum_inv_cube
#print axioms GoldenStep5.Fund.q_sq_le
#print axioms GoldenStep5.Fund.fibre_finite
#print axioms GoldenStep5.Fund.one_le_Nform
#print axioms GoldenStep5.tsum_fib
#print axioms GoldenStep5.sum_over_D_eq_sum_fib
#print axioms GoldenStep5.sum_over_D_inv_cube
#print axioms GoldenStep5.amplitude_constant
#print axioms GoldenStep5.amplitude_constant_chi5



/-! ============================================================================
    Part 4 (glue): the fibre identity (12.6) implies the closed r = φ amplitude
    theorem.  Written by member m6 of swarm smxuzhrtx.
    ============================================================================ -/

namespace GoldenAmplitude

open Real Filter
open scoped BigOperators goldenRatio Topology

open Classical

/-- **The fibre identity (12.6) of the paper**:
`#{d ∈ D : N(d) = N} = Σ_{e | N} χ₅(e)` for every `N ≥ 1`, where `D = Fund`,
`N(d) = p² − pq − q² = Nform d`, and `Σ_{e|N} χ₅(e) = fibreCountR N`
(from `step5_chi5.lean`).  This is the single geometric/arithmetic input still
needing a proof (the object of the ideal-theory / representation directions). -/
def FibreIdentity : Prop :=
  ∀ N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℝ)
    = GoldenStep5.fibreCountR N

/-! ### 12.1 The orbit sum `Σ_{d ∈ D} N(d)^{-3}` -/

/-- The orbit sum `Σ_{d ∈ D} N(d)^{-3}` over the fundamental domain `D`. -/
noncomputable def orbitZ : ℝ := ∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3

theorem orbitZ_nonneg : 0 ≤ orbitZ := by
  refine tsum_nonneg (fun d => ?_)
  have h1 : (1 : ℝ) ≤ ((Nform d.val : ℤ) : ℝ) := by
    have := Fund.Nform_pos d.2
    exact_mod_cast this
  positivity

/-- **Equation (12.6) ⟹ Result 8**: the geometric input `hcard` identifies the orbit
sum with `ζ(3)L(3, χ₅) = Lzeta3 · Lchi5`. -/
theorem orbitZ_eq_zetaL
    (hcard : FibreIdentity) :
    orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 := by
  have hsumm : Summable (fun d : Ray => (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3) :=
    summable_Nform_inv_cube
  have hsumm' : Summable (fun d : {d : ℤ × ℤ // GoldenStep5.Fund d} =>
      (((GoldenStep5.Nform d.val : ℤ) : ℝ) ^ 3)⁻¹) :=
    hsumm.congr (fun d => by simp only [inv_pow, GoldenAmplitude.Nform, GoldenStep5.Nform])
  have h := GoldenStep5.sum_over_D_inv_cube hcard hsumm'
  calc orbitZ = ∑' d : Ray, (((Nform d.val : ℤ) : ℝ) ^ 3)⁻¹ := by
        refine tsum_congr fun d => ?_
        rw [inv_pow]
    _ = ∑' d : {d : ℤ × ℤ // GoldenStep5.Fund d},
          (((GoldenStep5.Nform d.val : ℤ) : ℝ) ^ 3)⁻¹ := by
        rfl
    _ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 := h

/-! ### 12.2 Step 4 with the arithmetic orbit sum evaluated -/

/-- The algebraic identity `(2φ/√5)^{-3} = 5√5/(8φ³)`. -/
theorem inv_cube_two_phi_div_sqrt5 :
    (2 * φ / Real.sqrt 5)⁻¹ ^ 3 = 5 * Real.sqrt 5 / (8 * φ ^ 3) := by
  have hl : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  have h := amplitude_constant
  calc (2 * φ / Real.sqrt 5)⁻¹ ^ 3
      = (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (2 / (2 * Real.log φ)) * Real.log φ := by
          field_simp
    _ = (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ)) * Real.log φ := by rw [h]
    _ = 5 * Real.sqrt 5 / (8 * φ ^ 3) := by field_simp

/-- **Step 4 of Theorem 13.1, paper form** (`kk-phi-lean.md` §4, line 180;
`kk-rphi-cone-sums.md` (2.6)): with the fibre identity (12.6) as hypothesis,
`Φ(T) = T/(2 log φ) · (5√5/(8φ³)) · ζ(3)L(3,χ₅) + O(1)`, uniformly for `T ≥ 1`. -/
theorem step4_closed_paper
    (hcard : FibreIdentity) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀ := by
  obtain ⟨C₀, hC₀, hC⟩ := step4_one_theorem
  refine ⟨C₀, hC₀, fun T hT => ?_⟩
  have hZ := orbitZ_eq_zetaL hcard
  have hb := hC T hT
  have hsum : (∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3) = orbitZ := rfl
  rw [hsum, hZ, inv_cube_two_phi_div_sqrt5] at hb
  convert hb using 2
  rw [Delta]

/-- The one-sign amplitude limit: `Φ(T)/T → (5√5/(8φ³ log φ)) ζ(3)L(3,χ₅)/2`. -/
theorem chamberSum_div_tendsto_zetaL
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => chamberSum T / T) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2)) := by
  obtain ⟨C₀, hC₀, hC⟩ := step4_closed_paper hcard
  set c : ℝ := 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
    (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2 with hcdef
  have hl : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr ?_
  have h1 : Tendsto (fun T : ℝ => C₀ / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have key : ∀ T : ℝ, 1 ≤ T → ‖chamberSum T / T - c‖ ≤ C₀ / T := by
    intro T hT
    have hTpos : 0 < T := by linarith
    have hsub : chamberSum T / T - c
        = (chamberSum T - T / (2 * Real.log φ) *
            (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))) / T := by
      rw [hcdef]
      field_simp
    calc ‖chamberSum T / T - c‖
        = |chamberSum T / T - c| := Real.norm_eq_abs _
      _ = |chamberSum T - T / (2 * Real.log φ) *
            (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| / T := by
          rw [hsub, abs_div, abs_of_pos hTpos]
      _ ≤ C₀ / T := div_le_div_of_nonneg_right (hC T hT) hTpos.le
  refine squeeze_zero_norm' (a := fun T : ℝ => C₀ / T) ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  simpa using key T hT

/-- **The r = φ amplitude theorem** (`kk-phi-lean.md` §4; `kk-rphi-cone-sums.md`
Theorem 5 (3.5) at `r = φ`, `ε = φ²`):
`a_η(φ) := 2 · lim_{T→∞} Φ(T)/T = 5√5/(8φ³ log φ) · ζ(3) L(3, χ₅)`,
where `ζ(3)L(3,χ₅) = Lzeta3 · Lchi5`, with the fibre identity (12.6) as hypothesis. -/
theorem amplitude_phi_unconditional
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => 2 * (chamberSum T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lzeta3 * GoldenStep5.Lchi5))) := by
  have h := (chamberSum_div_tendsto_zetaL hcard).const_mul 2
  have hc : 2 * (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
      (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2)
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lzeta3 * GoldenStep5.Lchi5) := by ring
  rw [hc] at h
  exact h

/-- `ζ(3)` as the real part of Mathlib's `riemannZeta 3`. -/
theorem re_riemannZeta_three : (riemannZeta (3 : ℂ)).re = GoldenStep5.Lzeta3 := by
  rw [GoldenStep5.riemannZeta_three]
  simp

/-- The amplitude theorem with `ζ(3)L(3, χ₅) = (riemannZeta 3).re · Lchi5`. -/
theorem amplitude_phi_unconditional_re
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => 2 * (chamberSum T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))) := by
  have h := amplitude_phi_unconditional hcard
  have h2 : 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
      ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5)
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lzeta3 * GoldenStep5.Lchi5) := by rw [re_riemannZeta_three]
  rw [h2]
  exact h

/-- The paper's printed form `Φ_φ(T) = (T/(2 log φ))·(5√5/(8φ³))·ζ(3)L(3,χ₅) + O(1)`
as a single `∃ C₀` statement with `ζ(3)L(3,χ₅) = (riemannZeta 3).re · Lchi5`. -/
theorem step4_closed_paper_re
    (hcard : FibreIdentity) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) *
          ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))| ≤ C₀ := by
  obtain ⟨C₀, hC₀, hC⟩ := step4_closed_paper hcard
  refine ⟨C₀, hC₀, fun T hT => ?_⟩
  have h2 : 5 * Real.sqrt 5 / (8 * φ ^ 3) *
      ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5)
      = 5 * Real.sqrt 5 / (8 * φ ^ 3) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) := by
    rw [re_riemannZeta_three]
    ring
  rw [h2]
  exact hC T hT

end GoldenAmplitude


/-! ============================================================================
    Part 5 (glue): the literal cone sum `S(k)`, the `T ↔ k` dictionary,
    the factor 2 and the axis `ζ(6)`.
    Adapted from the earlier partial glue (swarm smxuwhn05, member m3),
    re-based on `GoldenAmplitude.step4_one_theorem` and `orbitZ_eq_zetaL`.
    ============================================================================ -/

namespace GoldenAmplitude

open Real Filter
open scoped BigOperators goldenRatio Topology

open Classical

/-! ### 13.1 The `T ↔ k` dictionary -/

/-- The rapidity cutoff `T(k) = artanh (φ/k)` attached to the cone `n₄ > k|n₀|`. -/
noncomputable def Tcoef (k : ℝ) : ℝ := Real.artanh (φ / k)

theorem Tcoef_eq_log {k : ℝ} (hk : φ < k) :
    Tcoef k = Real.log ((k + φ) / (k - φ)) / 2 := by
  have hkpos : 0 < k := lt_trans phi_pos hk
  have hxmem : φ / k ∈ Set.Icc (-1) 1 := by
    constructor
    · have : 0 ≤ φ / k := div_nonneg (le_of_lt phi_pos) (le_of_lt hkpos)
      linarith
    · rw [div_le_one hkpos]; exact le_of_lt hk
  rw [Tcoef, Real.artanh_eq_half_log hxmem]
  have hratio : (1 + φ / k) / (1 - φ / k) = (k + φ) / (k - φ) := by
    field_simp
  rw [hratio]
  ring

theorem Tcoef_pos {k : ℝ} (hk : φ < k) : 0 < Tcoef k := by
  rw [Tcoef_eq_log hk]
  apply div_pos
  · apply Real.log_pos
    rw [one_lt_div (by linarith [phi_pos])]
    linarith [phi_pos]
  · norm_num

/-- The `T ↔ k` dictionary: on the chamber, `η(p,q) < artanh(φ/k) ↔ p > kq`. -/
theorem eta_lt_Tcoef_iff {v : ℤ × ℤ} (hv : Chamber v) {k : ℝ} (hk : φ < k) :
    eta v < Tcoef k ↔ k * (v.2 : ℝ) < (v.1 : ℝ) := by
  have hX : 0 < X v := X_pos_of_chamber hv
  have hZ : 0 < Z v := Z_pos_of_chamber hv
  have hkm : 0 < k - φ := by linarith
  have hkp : 0 < k + φ := by linarith [phi_pos]
  have hratio : 0 < (k + φ) / (k - φ) := div_pos hkp hkm
  rw [eta, Tcoef_eq_log hk]
  have hlog : Real.log (Z v) < Real.log ((k + φ) / (k - φ)) ↔
      Z v < (k + φ) / (k - φ) := Real.log_lt_log_iff hZ hratio
  have h2 : Real.log (Z v) / 2 < Real.log ((k + φ) / (k - φ)) / 2 ↔
      Real.log (Z v) < Real.log ((k + φ) / (k - φ)) := by
    constructor <;> intro h <;> linarith
  rw [h2, hlog, Z, div_lt_div_iff₀ hX hkm]
  simp only [A, X]
  constructor <;> intro h <;> nlinarith [phi_pos, phi_sq']

/-- The cone condition `1 ≤ q ∧ kq < p` (with `k > φ`) is the chamber cut by `η < T(k)`. -/
theorem cone_iff_chamber_eta {v : ℤ × ℤ} {k : ℝ} (hk : φ < k) :
    (1 ≤ v.2 ∧ k * (v.2 : ℝ) < (v.1 : ℝ)) ↔
      (Chamber v ∧ eta v < Tcoef k) := by
  constructor
  · rintro ⟨hq, hpq⟩
    have hq1 : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hq
    have hpq' : φ * (v.2 : ℝ) < (v.1 : ℝ) := by nlinarith [phi_pos]
    have hch : Chamber v := ⟨hq, hpq'⟩
    exact ⟨hch, (eta_lt_Tcoef_iff hch hk).mpr hpq⟩
  · rintro ⟨hch, hη⟩
    exact ⟨hch.1, (eta_lt_Tcoef_iff hch hk).mp hη⟩

/-- `tanh (T(k)) = φ/k`; equivalently `k = φ coth T` (`k = φ/tanh T`). -/
theorem tanh_Tcoef {k : ℝ} (hk : φ < k) : Real.tanh (Tcoef k) = φ / k := by
  have hkpos : 0 < k := lt_trans phi_pos hk
  have hlt : |φ / k| < 1 := by
    rw [abs_of_nonneg (div_nonneg (le_of_lt phi_pos) (le_of_lt hkpos)), div_lt_one hkpos]
    exact hk
  exact Real.tanh_artanh (abs_lt.mp hlt)

theorem mul_tanh_Tcoef {k : ℝ} (hk : φ < k) : k * Real.tanh (Tcoef k) = φ := by
  rw [tanh_Tcoef hk]
  have hkpos : 0 < k := lt_trans phi_pos hk
  field_simp

/-! ### 13.2 The literal cone sum `S(k)` and the axis `ζ(6)` -/

/-- The literal cone sum `S(k) = Σ_{n₄ > k|n₀|} (n₄² − φ²n₀²)^{-3}` over `ℤ × ℤ`,
with `v = (n₄, n₀)`. -/
noncomputable def Ssum (k : ℝ) : ℝ :=
  ∑' v : ℤ × ℤ,
    if 0 < v.1 ∧ k * |(v.2 : ℝ)| < (v.1 : ℝ) then (Q v)⁻¹ ^ 3 else 0

set_option maxHeartbeats 800000 in
/-- The axis summand `n₀ = 0` is summable. -/
theorem summable_axis_indicator :
    Summable (fun v : ℤ × ℤ => if v.2 = 0 ∧ 0 < v.1 then (Q v)⁻¹ ^ 3 else 0) := by
  let g : ℤ × ℤ → ℝ := fun v => ((v.1 : ℝ) ^ 2)⁻¹ * (if v.2 = 0 then (1 : ℝ) else 0)
  have hbase : Summable (fun n : ℤ => ((n : ℝ) ^ 2)⁻¹) := by
    have h := (Real.summable_one_div_int_add_rpow 0 2).mpr (by norm_num : (1 : ℝ) < 2)
    simpa [one_div, sq_abs] using h
  have hfin : Summable (fun q : ℤ => if q = 0 then (1 : ℝ) else 0) := by
    have hsupp : Function.support (fun q : ℤ => if q = 0 then (1 : ℝ) else 0) ⊆ {0} := by
      intro q hq
      simp only [Function.mem_support, Set.mem_singleton_iff] at hq ⊢
      by_contra h
      exact hq (if_neg h)
    exact summable_of_finite_support (Set.finite_singleton 0 |>.subset hsupp)
  have hg : Summable g :=
    Summable.mul_of_nonneg hbase hfin (fun n => by positivity)
      (fun q => by by_cases h : q = 0 <;> simp [h])
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hg
  · by_cases hv : v.2 = 0 ∧ 0 < v.1
    · simp only [if_pos hv]
      have hQ : Q v = (v.1 : ℝ) ^ 2 := by simp [Q, hv.1]
      rw [hQ]
      positivity
    · simp only [if_neg hv]
      positivity
  · by_cases hv : v.2 = 0 ∧ 0 < v.1
    · rw [if_pos hv]
      simp only [g]
      obtain ⟨hq, hp⟩ := hv
      have hp1 : (1 : ℝ) ≤ (v.1 : ℝ) := by
        have : (1 : ℤ) ≤ v.1 := by omega
        exact_mod_cast this
      have hQ : Q v = (v.1 : ℝ) ^ 2 := by simp [Q, hq]
      rw [hQ, inv_pow, if_pos hq, mul_one]
      have hv1 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hp
      have hpos1 : (0 : ℝ) < (v.1 : ℝ) ^ 2 := pow_pos hv1 2
      have hpos2 : (0 : ℝ) < ((v.1 : ℝ) ^ 2) ^ 3 := pow_pos hpos1 3
      have ha : (1 : ℝ) ≤ (v.1 : ℝ) ^ 2 := by nlinarith
      have hle : (v.1 : ℝ) ^ 2 ≤ ((v.1 : ℝ) ^ 2) ^ 3 := by
        have h1 : 0 ≤ (v.1 : ℝ) ^ 2 * ((v.1 : ℝ) ^ 2 - 1) :=
          mul_nonneg (by positivity) (by linarith)
        have h2 : 0 ≤ ((v.1 : ℝ) ^ 2) ^ 3 - (v.1 : ℝ) ^ 2 := by
          have heq : ((v.1 : ℝ) ^ 2) ^ 3 - (v.1 : ℝ) ^ 2
              = (v.1 : ℝ) ^ 2 * ((v.1 : ℝ) ^ 2 - 1) * ((v.1 : ℝ) ^ 2 + 1) := by ring
          rw [heq]
          exact mul_nonneg h1 (by positivity)
        linarith
      exact (inv_le_inv₀ hpos2 hpos1).mpr hle
    · simp only [if_neg hv, g]
      positivity

/-- The axis `n₀ = 0` contributes exactly `ζ(6) = π⁶/945`. -/
theorem tsum_axis_indicator :
    (∑' v : ℤ × ℤ, if v.2 = 0 ∧ 0 < v.1 then (Q v)⁻¹ ^ 3 else 0) = π ^ 6 / 945 := by
  classical
  let f : ℤ × ℤ → ℝ := fun v => if v.2 = 0 ∧ 0 < v.1 then (Q v)⁻¹ ^ 3 else 0
  let g : ℕ → ℝ := fun m => ((m : ℝ))⁻¹ ^ 6
  let i : ↑(Function.support g) → ℤ × ℤ := fun m => ((m.1 : ℤ), 0)
  have hi : Function.Injective i := by
    intro a b h
    have h1 : (a.1 : ℤ) = (b.1 : ℤ) := by
      have := congrArg Prod.fst h
      simpa [i] using this
    exact Subtype.ext (by exact_mod_cast h1)
  have hsupp : Function.support f ⊆ Set.range i := by
    intro v hv
    simp only [Function.mem_support, f] at hv
    by_cases hcond : v.2 = 0 ∧ 0 < v.1
    · have hpos : 0 < v.1 := hcond.2
      have hm : v.1.toNat ∈ Function.support g := by
        simp only [Function.mem_support, g]
        have hcast : ((v.1.toNat : ℕ) : ℤ) = v.1 := Int.toNat_of_nonneg (le_of_lt hpos)
        have hnat : (v.1.toNat : ℝ) = (v.1 : ℝ) := by exact_mod_cast hcast
        rw [hnat]
        have hposR : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hpos
        positivity
      refine ⟨⟨v.1.toNat, hm⟩, ?_⟩
      simp only [i]
      have hcast : ((v.1.toNat : ℕ) : ℤ) = v.1 := Int.toNat_of_nonneg (le_of_lt hpos)
      rw [hcast, ← hcond.1]
    · simp [f, hcond] at hv
  have hval : ∀ x : ↑(Function.support g), f (i x) = g x := by
    intro x
    have hxne : x.1 ≠ 0 := by
      have := x.2
      simpa [Function.mem_support, g] using this
    have hxpos : (0 : ℤ) < (x.1 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hxne
    have hxposR : (0 : ℝ) < ((x.1 : ℤ) : ℝ) := by exact_mod_cast hxpos
    simp only [f, i]
    have hxpos' : (0 : ℤ) < ((x.1 : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hxne
    simp only [hxpos', and_true, if_true]
    rw [axis_weight]
    simp [g]
  have h := tsum_eq_tsum_of_ne_zero_bij (f := f) (g := g) i hi hsupp hval
  have hgsum : (∑' m : ℕ, g m) = π ^ 6 / 945 := by
    simpa [g, inv_pow] using tsum_zeta_six
  exact h.trans hgsum

/-- The mirror `n₀ ↦ −n₀` as an equivalence of `ℤ × ℤ`. -/
def mirrorEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror

theorem mirror_injective : Function.Injective mirror := fun a b h => by
  have h1 := congrArg mirror h
  simpa [mirror_mirror] using h1

/-- **The factor 2 of Step 1**: `S(k) = ζ(6) + 2 Φ(artanh(φ/k))` for `k > φ`, where
`Φ = chamberSum` is the one-cone chamber sum and `ζ(6) = π⁶/945` is the axis. -/
theorem Ssum_eq_zeta_six_add_two_chamberSum {k : ℝ} (hk : φ < k) :
    Ssum k = π ^ 6 / 945 + 2 * chamberSum (Tcoef k) := by
  classical
  let ax : ℤ × ℤ → ℝ := fun v => if v.2 = 0 ∧ 0 < v.1 then (Q v)⁻¹ ^ 3 else 0
  let cp : ℤ × ℤ → ℝ := fun v =>
    if Chamber v ∧ eta v < Tcoef k then (Q v)⁻¹ ^ 3 else 0
  let cm : ℤ × ℤ → ℝ := fun v =>
    if Chamber (mirror v) ∧ eta (mirror v) < Tcoef k then (Q v)⁻¹ ^ 3 else 0
  have hsum_ax : Summable ax := by simpa [ax] using summable_axis_indicator
  have hsum_cp : Summable cp := by simpa [cp] using summable_indicator_chamber (Tcoef k)
  have hsum_cm : Summable cm := by
    refine (hsum_cp.comp_injective mirror_injective).congr (fun v => ?_)
    simp only [Function.comp_apply, cp, cm, Q_mirror]
  have hdecomp : ∀ v : ℤ × ℤ,
      (if 0 < v.1 ∧ k * |(v.2 : ℝ)| < (v.1 : ℝ) then (Q v)⁻¹ ^ 3 else 0)
        = ax v + cp v + cm v := by
    intro v
    obtain ⟨p, q⟩ := v
    by_cases hq : q = 0
    · subst hq
      have hnot : ¬ Chamber (p, 0) := by simp [Chamber]
      have hA : ¬ (Chamber (p, 0) ∧ eta (p, 0) < Tcoef k) := fun h => hnot h.1
      have hmir : mirror (p, 0) = (p, 0) := by simp [mirror]
      have hCm : ¬ (Chamber (mirror (p, 0)) ∧ eta (mirror (p, 0)) < Tcoef k) := by
        rw [hmir]; exact hA
      have hAx : ax (p, 0) = if (0 : ℤ) < p then (Q (p, 0))⁻¹ ^ 3 else 0 := by
        simp [ax]
      have hCp : cp (p, 0) = 0 := by simp [cp, hA]
      have hCm' : cm (p, 0) = 0 := by simp [cm, hCm]
      rw [hAx, hCp, hCm']
      by_cases hp : (0 : ℤ) < p
      · have hcond : (0 : ℤ) < p ∧ k * |((0 : ℤ) : ℝ)| < (p : ℝ) := by
          refine ⟨hp, ?_⟩
          simp
          exact_mod_cast hp
        rw [if_pos hcond, if_pos hp]
        ring
      · rw [if_neg (fun h => hp h.1), if_neg hp]
        ring
    · rcases lt_or_gt_of_ne hq with hqneg | hqpos
      · -- `q < 0`: the mirror is the chamber point
        have hnot : ¬ Chamber (p, q) := by
          simp only [Chamber]
          rintro ⟨h1, -⟩
          omega
        have hA : ¬ (Chamber (p, q) ∧ eta (p, q) < Tcoef k) := fun h => hnot h.1
        have habs : |(q : ℝ)| = -(q : ℝ) := abs_of_neg (by exact_mod_cast hqneg)
        have hmain := cone_iff_chamber_eta (v := mirror (p, q)) (k := k) hk
        simp only [mirror] at hmain
        have hiff : (0 < p ∧ k * |(q : ℝ)| < (p : ℝ)) ↔
            (Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < Tcoef k) := by
          rw [habs]
          constructor
          · rintro ⟨hp, hpq⟩
            have hq1 : (1 : ℤ) ≤ -q := by omega
            have hpq' : k * ((-q : ℤ) : ℝ) < (p : ℝ) := by simpa using hpq
            exact hmain.mp ⟨hq1, hpq'⟩
          · intro h
            obtain ⟨h1, h2⟩ := hmain.mpr h
            have hq1R : (1 : ℝ) ≤ ((-q : ℤ) : ℝ) := by exact_mod_cast h1
            have hkpos : 0 < k := lt_trans phi_pos hk
            have hpR : (0 : ℝ) < (p : ℝ) := by nlinarith
            have hp : (0 : ℤ) < p := by exact_mod_cast hpR
            exact ⟨hp, by simpa using h2⟩
        have hAx : ax (p, q) = 0 := by simp [ax, hq]
        have hCp : cp (p, q) = 0 := by simp [cp, hA]
        have hCm : cm (p, q) =
            if Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < Tcoef k
              then (Q (p, q))⁻¹ ^ 3 else 0 := rfl
        rw [hAx, hCp, hCm]
        by_cases h : Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < Tcoef k
        · have hg := hiff.mpr h
          rw [if_pos hg, if_pos h]
          ring
        · have hg : ¬ (0 < p ∧ k * |(q : ℝ)| < (p : ℝ)) := fun hh => h (hiff.mp hh)
          rw [if_neg hg, if_neg h]
          ring
      · -- `q > 0`: `v` itself is the chamber point
        have hq1 : (1 : ℤ) ≤ q := by omega
        have hnotmir : ¬ Chamber (mirror (p, q)) := by
          simp only [Chamber, mirror]
          rintro ⟨h1, -⟩
          omega
        have hCm : ¬ (Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < Tcoef k) :=
          fun h => hnotmir h.1
        have habs : |(q : ℝ)| = (q : ℝ) := abs_of_pos (by exact_mod_cast hqpos)
        have hmain := cone_iff_chamber_eta (v := (p, q)) (k := k) hk
        have hiff : (0 < p ∧ k * |(q : ℝ)| < (p : ℝ)) ↔
            (Chamber (p, q) ∧ eta (p, q) < Tcoef k) := by
          rw [habs]
          constructor
          · rintro ⟨hp, hpq⟩
            have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have hkpos : 0 < k := lt_trans phi_pos hk
            have hkq : (0 : ℝ) < k * (q : ℝ) := mul_pos hkpos (by linarith)
            exact hmain.mp ⟨hq1, by linarith⟩
          · intro h
            obtain ⟨h1, h2⟩ := hmain.mpr h
            have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
            have hkpos : 0 < k := lt_trans phi_pos hk
            have hpR : (0 : ℝ) < (p : ℝ) := by nlinarith
            have hp : (0 : ℤ) < p := by exact_mod_cast hpR
            exact ⟨hp, h2⟩
        have hAx : ax (p, q) = 0 := by simp [ax, hq]
        have hCm' : cm (p, q) = 0 := by simp [cm, hCm]
        have hCp : cp (p, q) =
            if Chamber (p, q) ∧ eta (p, q) < Tcoef k then (Q (p, q))⁻¹ ^ 3 else 0 := rfl
        rw [hAx, hCm', hCp]
        by_cases h : Chamber (p, q) ∧ eta (p, q) < Tcoef k
        · have hg := hiff.mpr h
          rw [if_pos hg, if_pos h]
          ring
        · have hg : ¬ (0 < p ∧ k * |(q : ℝ)| < (p : ℝ)) := fun hh => h (hiff.mp hh)
          rw [if_neg hg, if_neg h]
          ring
  have htsum_ax : (∑' v : ℤ × ℤ, ax v) = π ^ 6 / 945 := by
    simpa [ax] using tsum_axis_indicator
  have htsum_cp : (∑' v : ℤ × ℤ, cp v) = chamberSum (Tcoef k) := by
    simp [cp, chamberSum]
  have htsum_cm : (∑' v : ℤ × ℤ, cm v) = chamberSum (Tcoef k) := by
    have h1 : (∑' v : ℤ × ℤ, cm v) = ∑' v : ℤ × ℤ, cp (mirror v) := by
      refine tsum_congr (fun v => ?_)
      simp only [cp, cm, Q_mirror]
    rw [h1]
    have h2 := Equiv.tsum_eq mirrorEquiv cp
    simp only [mirrorEquiv, Equiv.coe_fn_mk] at h2
    rw [h2]
    exact htsum_cp
  calc Ssum k = ∑' v : ℤ × ℤ, (ax v + cp v + cm v) := by
        simp only [Ssum]
        exact tsum_congr (fun v => hdecomp v)
    _ = (∑' v : ℤ × ℤ, ax v) + (∑' v : ℤ × ℤ, cp v) + (∑' v : ℤ × ℤ, cm v) := by
        rw [(hsum_ax.add hsum_cp).tsum_add hsum_cm, hsum_ax.tsum_add hsum_cp]
    _ = π ^ 6 / 945 + chamberSum (Tcoef k) + chamberSum (Tcoef k) := by
        rw [htsum_ax, htsum_cp, htsum_cm]
    _ = π ^ 6 / 945 + 2 * chamberSum (Tcoef k) := by ring

/-- `Φ(T) = chamberSum T`: the ray-decomposition sum and the chamber sum agree. -/
theorem Phi_eq_chamberSum (T : ℝ) : Phi T = chamberSum T := by
  classical
  rw [chamberSum]
  have hind : (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)
      = {v : ℤ × ℤ | Chamber v}.indicator
          (fun v => if eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
    funext v
    by_cases hc : Chamber v <;> by_cases hη : eta v < T <;>
      simp [Set.indicator_apply, hc, hη]
  rw [hind, ← tsum_subtype]
  rfl

/-- The both-signs window sum is `2 Φ(T)` (`ray_zeta_step1.PhiTwo_eq_two_mul_Phi`),
hence `2 · chamberSum T`. -/
theorem PhiTwo_eq_two_mul_chamberSum (T : ℝ) (hT : 0 < T) :
    PhiTwo T = 2 * chamberSum T := by
  rw [PhiTwo_eq_two_mul_Phi T hT, Phi_eq_chamberSum]

/-! ### 13.3 The coefficient `a_η` and the asymptotic of `S(k)` -/

/-- The algebraic prefactor `5√5/(8φ³ log φ) = (2φ/√5)⁻³ / log φ`. -/
noncomputable def aEtaCoeff : ℝ := 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ)

theorem two_A_div_Delta :
    2 * (2 * φ / Real.sqrt 5)⁻¹ ^ 3 / Delta = aEtaCoeff := by
  rw [aEtaCoeff, Delta]
  calc 2 * (2 * φ / Real.sqrt 5)⁻¹ ^ 3 / (2 * Real.log φ)
      = (2 * φ / Real.sqrt 5)⁻¹ ^ 3 * (2 / (2 * Real.log φ)) := by ring
    _ = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := amplitude_constant

theorem chamberSum_nonneg (T : ℝ) : 0 ≤ chamberSum T := by
  classical
  show 0 ≤ ∑' v : ℤ × ℤ,
    if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0
  refine tsum_nonneg (fun v => ?_)
  split_ifs with h
  · have hQ : 0 < Q v := Q_pos_of_chamber h.1
    positivity
  · exact le_rfl

theorem chamberSum_mono {T T' : ℝ} (h : T ≤ T') : chamberSum T ≤ chamberSum T' := by
  classical
  have hs : Summable (fun v : ℤ × ℤ =>
      if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := summable_indicator_chamber T
  have hs' : Summable (fun v : ℤ × ℤ =>
      if Chamber v ∧ eta v < T' then (Q v)⁻¹ ^ 3 else 0) := summable_indicator_chamber T'
  show (∑' v : ℤ × ℤ, if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) ≤
    (∑' v : ℤ × ℤ, if Chamber v ∧ eta v < T' then (Q v)⁻¹ ^ 3 else 0)
  refine Summable.tsum_le_tsum (fun v => ?_) hs hs'
  by_cases hc : Chamber v
  · by_cases hη : eta v < T
    · have hη' : eta v < T' := lt_of_lt_of_le hη h
      have h1 : Chamber v ∧ eta v < T := ⟨hc, hη⟩
      have h2 : Chamber v ∧ eta v < T' := ⟨hc, hη'⟩
      rw [if_pos h1, if_pos h2]
    · by_cases hη' : eta v < T'
      · have hQ : 0 < Q v := Q_pos_of_chamber hc
        have hnn : (0 : ℝ) ≤ (Q v)⁻¹ ^ 3 :=
          pow_nonneg (inv_nonneg.mpr (le_of_lt hQ)) 3
        rw [if_neg (fun hh : Chamber v ∧ eta v < T => hη hh.2), if_pos ⟨hc, hη'⟩]
        exact hnn
      · rw [if_neg (fun hh : Chamber v ∧ eta v < T => hη hh.2),
          if_neg (fun hh : Chamber v ∧ eta v < T' => hη' hh.2)]
  · rw [if_neg (fun hh : Chamber v ∧ eta v < T => hc hh.1),
      if_neg (fun hh : Chamber v ∧ eta v < T' => hc hh.1)]

/-- **Theorem 13.1, the `S(k)` asymptotic** (`kk-phi-lean.md` §4, line 182;
`kk-rphi-cone-sums.md` Result 10): with the fibre identity (12.6) as hypothesis,
uniformly in `k > φ`,
`S(k) = ζ(6) + a_η · artanh(φ/k) + O(1)`
with `ζ(6) = π⁶/945` and `a_η = 5√5/(8φ³ log φ) · ζ(3)L(3,χ₅)`. -/
theorem Ssum_asymptotic_zetaL
    (hcard : FibreIdentity) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |Ssum k - (π ^ 6 / 945 + aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) *
        Tcoef k)| ≤ C := by
  obtain ⟨C₀, hC₀, hC⟩ := step4_one_theorem
  have hZ := orbitZ_eq_zetaL hcard
  set A : ℝ := (2 * φ / Real.sqrt 5)⁻¹ ^ 3
  have hApos : 0 < A := by
    have h : (0 : ℝ) < 2 * φ / Real.sqrt 5 := by positivity
    have h2 := inv_pos.mpr (pow_pos h 3)
    simpa [A, inv_pow] using h2
  have hD : 0 < Delta := Delta_pos
  have hAZ : 0 ≤ A * orbitZ := mul_nonneg (le_of_lt hApos) orbitZ_nonneg
  have hB : 0 ≤ chamberSum 1 + A * orbitZ / Delta := by
    have hcs := chamberSum_nonneg 1
    have h2 : 0 ≤ A * orbitZ / Delta := div_nonneg hAZ (le_of_lt hD)
    linarith
  refine ⟨2 * max C₀ (chamberSum 1 + A * orbitZ / Delta), by positivity, fun k hk => ?_⟩
  have hident := Ssum_eq_zeta_six_add_two_chamberSum hk
  have hcoef : aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) = 2 * A * orbitZ / Delta := by
    rw [← hZ, ← two_A_div_Delta]
    ring
  rw [hident, hcoef]
  have hrew : π ^ 6 / 945 + 2 * chamberSum (Tcoef k)
      - (π ^ 6 / 945 + 2 * A * orbitZ / Delta * Tcoef k)
      = 2 * (chamberSum (Tcoef k) - Tcoef k / Delta * (A * orbitZ)) := by ring
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hTpos : 0 < Tcoef k := Tcoef_pos hk
  have hsum : (∑' d : Ray, (((Nform d.val : ℤ) : ℝ))⁻¹ ^ 3) = orbitZ := rfl
  by_cases hT1 : 1 ≤ Tcoef k
  · have hb := hC (Tcoef k) hT1
    rw [hsum] at hb
    have hb' : |chamberSum (Tcoef k) - Tcoef k / Delta * (A * orbitZ)| ≤ C₀ := by
      simpa [A] using hb
    have hle : C₀ ≤ max C₀ (chamberSum 1 + A * orbitZ / Delta) := le_max_left _ _
    nlinarith [abs_nonneg (chamberSum (Tcoef k) - Tcoef k / Delta * (A * orbitZ))]
  · push Not at hT1
    have hle1 : Tcoef k ≤ 1 := le_of_lt hT1
    have hcs_le : chamberSum (Tcoef k) ≤ chamberSum 1 := chamberSum_mono hle1
    have hcs0 : 0 ≤ chamberSum (Tcoef k) := chamberSum_nonneg _
    have hAZD : 0 ≤ A * orbitZ / Delta := div_nonneg hAZ (le_of_lt hD)
    have hmain0 : 0 ≤ Tcoef k / Delta * (A * orbitZ) := by
      have : 0 ≤ Tcoef k := le_of_lt hTpos
      exact mul_nonneg (div_nonneg this (le_of_lt hD)) hAZ
    have hmain_le : Tcoef k / Delta * (A * orbitZ) ≤ 1 / Delta * (A * orbitZ) := by
      have hmul : Tcoef k * (A * orbitZ / Delta) ≤ 1 * (A * orbitZ / Delta) :=
        mul_le_mul_of_nonneg_right hle1 hAZD
      calc Tcoef k / Delta * (A * orbitZ) = Tcoef k * (A * orbitZ / Delta) := by ring
        _ ≤ 1 * (A * orbitZ / Delta) := hmul
        _ = 1 / Delta * (A * orbitZ) := by ring
    have hdiff : |chamberSum (Tcoef k) - Tcoef k / Delta * (A * orbitZ)|
        ≤ chamberSum 1 + A * orbitZ / Delta := by
      rw [abs_le]
      have h' : 1 / Delta * (A * orbitZ) = A * orbitZ / Delta := by ring
      constructor
      · linarith
      · linarith
    have hleB : chamberSum 1 + A * orbitZ / Delta
        ≤ max C₀ (chamberSum 1 + A * orbitZ / Delta) := le_max_right _ _
    nlinarith [abs_nonneg (chamberSum (Tcoef k) - Tcoef k / Delta * (A * orbitZ))]

/-- `T(k) = artanh(φ/k) → +∞` as `k ↓ φ`. -/
theorem tendsto_Tcoef_atTop : Tendsto Tcoef (𝓝[>] φ) atTop := by
  have hid : Tendsto (fun k : ℝ => k) (𝓝[>] φ) (𝓝 φ) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ => φ) (𝓝[>] φ) (𝓝 φ) := tendsto_const_nhds
  have hsub0 : Tendsto (fun k : ℝ => k - φ) (𝓝[>] φ) (𝓝 0) := by
    have h := hid.sub hconst
    simpa using h
  have hev : ∀ᶠ k in 𝓝[>] φ, k - φ ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact sub_pos.mpr (Set.mem_Ioi.mp hk)
  have hsub : Tendsto (fun k : ℝ => k - φ) (𝓝[>] φ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0 hev
  have hinv : Tendsto (fun k : ℝ => (k - φ)⁻¹) (𝓝[>] φ) atTop :=
    hsub.inv_tendsto_nhdsGT_zero
  have hmul : Tendsto (fun k : ℝ => (2 * φ) * (k - φ)⁻¹) (𝓝[>] φ) atTop :=
    hinv.const_mul_atTop (by positivity)
  have hadd : Tendsto (fun k : ℝ => (2 * φ) * (k - φ)⁻¹ + 1) (𝓝[>] φ) atTop :=
    tendsto_atTop_add_const_right (𝓝[>] φ) 1 hmul
  have hratio : Tendsto (fun k : ℝ => (k + φ) / (k - φ)) (𝓝[>] φ) atTop := by
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hne : k - φ ≠ 0 := ne_of_gt (sub_pos.mpr (Set.mem_Ioi.mp hk))
    have hnum : k + φ = 2 * φ + (k - φ) := by ring
    rw [div_eq_mul_inv, hnum, add_mul, mul_inv_cancel₀ hne]
  have hlog : Tendsto (fun k : ℝ => Real.log ((k + φ) / (k - φ))) (𝓝[>] φ) atTop :=
    Real.tendsto_log_atTop.comp hratio
  have hhalf : Tendsto (fun k : ℝ => (1 / 2 : ℝ) * Real.log ((k + φ) / (k - φ)))
      (𝓝[>] φ) atTop :=
    hlog.const_mul_atTop (by norm_num)
  refine hhalf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [Tcoef_eq_log hk]
  ring

/-- The density-normalised limit of the literal cone sum `S(k)`:
`(S(k) − ζ(6))/artanh(φ/k) → a_η = 5√5/(8φ³ log φ)·ζ(3)L(3,χ₅)` as `k ↓ φ`. -/
theorem Ssum_sub_zeta_div_Tcoef_tendsto_zetaL
    (hcard : FibreIdentity) :
    Tendsto (fun k : ℝ => (Ssum k - π ^ 6 / 945) / Tcoef k) (𝓝[>] φ)
      (𝓝 (aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))) := by
  have hlim : Tendsto (fun T : ℝ => chamberSum T / T) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2)) :=
    chamberSum_div_tendsto_zetaL hcard
  have hcomp : Tendsto (fun k : ℝ => chamberSum (Tcoef k) / Tcoef k) (𝓝[>] φ)
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2)) :=
    hlim.comp tendsto_Tcoef_atTop
  have h2 : Tendsto (fun k : ℝ => 2 * (chamberSum (Tcoef k) / Tcoef k)) (𝓝[>] φ)
      (𝓝 (2 * (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2))) :=
    hcomp.const_mul 2
  have hconst : 2 * (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) / 2)
      = aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) := by
    rw [aEtaCoeff]
    ring
  rw [hconst] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hTne : Tcoef k ≠ 0 := ne_of_gt (Tcoef_pos hk)
  rw [Ssum_eq_zeta_six_add_two_chamberSum hk]
  field_simp
  ring

/-- **The both-signs chamber sum** `Φ^{ch}(T) = ζ(6) + 2Φ(T)` has limit
`a_η(φ) = 5√5/(8φ³ log φ) · ζ(3)L(3,χ₅)` (the factor `2` of Step 1). -/
theorem PhiTwo_div_tendsto_zetaL
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => PhiTwo T / T) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))) := by
  have h := amplitude_phi_unconditional hcard
  have h2 : 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
      (GoldenStep5.Lzeta3 * GoldenStep5.Lchi5)
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) := by ring
  rw [h2] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [PhiTwo_eq_two_mul_chamberSum T hT]
  ring

end GoldenAmplitude


/-! ============================================================================
    Part 6 (glue): headline statements in the paper's own notation.
    ============================================================================ -/

namespace GoldenAmplitude

open Real Filter
open scoped BigOperators goldenRatio Topology

open Classical

/-- The closed amplitude constant `a_η(φ) = (5√5/(8φ³ log φ))·ζ(3)L(3,χ₅)`,
with `ζ(3)L(3,χ₅) = Lzeta3 · Lchi5 = (riemannZeta 3).re · Lchi5`. -/
noncomputable def aEtaPhi : ℝ :=
  5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) * (GoldenStep5.Lzeta3 * GoldenStep5.Lchi5)

theorem aEtaPhi_eq_re : aEtaPhi =
    5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) * ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5) := by
  rw [re_riemannZeta_three]
  unfold aEtaPhi
  ring

/-- The orbit sum in the `(riemannZeta 3).re · Lchi5` form. -/
theorem orbitZ_eq_re (hcard : FibreIdentity) :
    orbitZ = (riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5 := by
  rw [orbitZ_eq_zetaL hcard, re_riemannZeta_three, mul_comm]

/-- **The paper's `a_η(φ)` theorem** (`kk-phi-lean.md` §4, Theorem lines 169–175;
`kk-rphi-cone-sums.md` Theorem 5 (3.5) at `r = φ`), with one-sign chamber sum
`Φ(T) = Σ_{q≥1, p>φq, η(p,q)<T} (p²−φ²q²)^{-3}`.  Conditional on (12.6). -/
theorem amplitude_phi_Phi
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => 2 * (Phi T / T)) atTop (𝓝 aEtaPhi) := by
  have h := amplitude_phi_unconditional hcard
  exact h.congr' (by
    filter_upwards with T
    rw [Phi_eq_chamberSum])

/-- The one-sign limit `lim_{T→∞} Φ(T)/T = a_η(φ)/2`. -/
theorem Phi_div_tendsto_aEtaPhi
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => Phi T / T) atTop (𝓝 (aEtaPhi / 2)) := by
  have h := amplitude_phi_Phi hcard
  have h2 := h.const_mul (1 / 2 : ℝ)
  have hc : (1 / 2 : ℝ) * aEtaPhi = aEtaPhi / 2 := by ring
  rw [hc] at h2
  refine h2.congr' (by
    filter_upwards with T
    ring)

/-- The amplitude theorem with the paper's printed constant
`5√5/(8φ³ log φ) · (riemannZeta 3).re · Lchi5`. -/
theorem amplitude_phi_Phi_re
    (hcard : FibreIdentity) :
    Tendsto (fun T : ℝ => 2 * (Phi T / T)) atTop
      (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        ((riemannZeta (3 : ℂ)).re * GoldenStep5.Lchi5))) := by
  rw [← aEtaPhi_eq_re]
  exact amplitude_phi_Phi hcard

/-- The `k = φ coth T` dictionary: `k = φ cosh T / sinh T` at `T = artanh(φ/k)`. -/
theorem k_eq_phi_coth_Tcoef {k : ℝ} (hk : φ < k) :
    k = φ * Real.cosh (Tcoef k) / Real.sinh (Tcoef k) := by
  have hT : 0 < Tcoef k := Tcoef_pos hk
  have h := mul_tanh_Tcoef hk
  rw [Real.tanh_eq_sinh_div_cosh] at h
  have hcosh : Real.cosh (Tcoef k) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh : Real.sinh (Tcoef k) ≠ 0 := (Real.sinh_pos_iff.mpr hT).ne'
  field_simp at h ⊢
  linarith [h]

/-- The integer-valued form of (12.6) is equivalent to `FibreIdentity`
(the real-valued form used by `step5_chi5.lean`). -/
theorem fibreIdentity_iff_int :
    FibreIdentity ↔
      ∀ N : ℕ, (Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℤ)
        = GoldenStep5.fibreCount N := by
  constructor
  · intro h N
    have hN := h N
    have h2 : ((Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℕ) : ℝ)
        = (GoldenStep5.fibreCount N : ℝ) := by
      simpa [GoldenStep5.fibreCountR] using hN
    exact_mod_cast h2
  · intro h N
    have hN := h N
    have h2 : ((Nat.card {d : ℤ × ℤ // Fund d ∧ Nform d = (N : ℤ)} : ℕ) : ℝ)
        = (GoldenStep5.fibreCount N : ℝ) := by exact_mod_cast hN
    simpa [GoldenStep5.fibreCountR] using h2

/-- `FibreIdentity` is definitionally the `hcard` hypothesis of
`GoldenStep5.sum_over_D_inv_cube` (the `Fund`/`Nform` of the two namespaces are
the same definitions). -/
example : FibreIdentity =
    (∀ N : ℕ, (Nat.card {d : ℤ × ℤ // GoldenStep5.Fund d ∧
      GoldenStep5.Nform d = (N : ℤ)} : ℝ) = GoldenStep5.fibreCountR N) := rfl

/-- **Summary**: the fibre identity (12.6) implies every form of the r = φ
amplitude theorem proved in this file. -/
theorem amplitude_summary (hcard : FibreIdentity) :
    orbitZ = GoldenStep5.Lchi5 * GoldenStep5.Lzeta3 ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ T : ℝ, 1 ≤ T →
      |chamberSum T - T / (2 * Real.log φ) *
        (5 * Real.sqrt 5 / (8 * φ ^ 3) * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3))| ≤ C₀) ∧
    Tendsto (fun T : ℝ => 2 * (Phi T / T)) atTop (𝓝 aEtaPhi) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, φ < k →
      |Ssum k - (π ^ 6 / 945 + aEtaPhi * Tcoef k)| ≤ C) := by
  refine ⟨orbitZ_eq_zetaL hcard, step4_closed_paper hcard, amplitude_phi_Phi hcard, ?_⟩
  obtain ⟨C, hC0, hC⟩ := Ssum_asymptotic_zetaL hcard
  refine ⟨C, hC0, fun k hk => ?_⟩
  have hcoef : aEtaCoeff * (GoldenStep5.Lchi5 * GoldenStep5.Lzeta3) = aEtaPhi := by
    unfold aEtaPhi aEtaCoeff
    ring
  rw [hcoef] at hC
  exact hC k hk

end GoldenAmplitude

/-! ## Axiom audit for the glue -/

#print axioms GoldenAmplitude.FibreIdentity
#print axioms GoldenAmplitude.orbitZ_eq_zetaL
#print axioms GoldenAmplitude.orbitZ_eq_re
#print axioms GoldenAmplitude.inv_cube_two_phi_div_sqrt5
#print axioms GoldenAmplitude.step4_closed_paper
#print axioms GoldenAmplitude.step4_closed_paper_re
#print axioms GoldenAmplitude.chamberSum_div_tendsto_zetaL
#print axioms GoldenAmplitude.amplitude_phi_unconditional
#print axioms GoldenAmplitude.amplitude_phi_unconditional_re
#print axioms GoldenAmplitude.re_riemannZeta_three
#print axioms GoldenAmplitude.amplitude_phi_Phi
#print axioms GoldenAmplitude.amplitude_phi_Phi_re
#print axioms GoldenAmplitude.Phi_div_tendsto_aEtaPhi
#print axioms GoldenAmplitude.Tcoef_eq_log
#print axioms GoldenAmplitude.Tcoef_pos
#print axioms GoldenAmplitude.eta_lt_Tcoef_iff
#print axioms GoldenAmplitude.cone_iff_chamber_eta
#print axioms GoldenAmplitude.tanh_Tcoef
#print axioms GoldenAmplitude.mul_tanh_Tcoef
#print axioms GoldenAmplitude.summable_axis_indicator
#print axioms GoldenAmplitude.tsum_axis_indicator
#print axioms GoldenAmplitude.mirror_injective
#print axioms GoldenAmplitude.Ssum_eq_zeta_six_add_two_chamberSum
#print axioms GoldenAmplitude.Phi_eq_chamberSum
#print axioms GoldenAmplitude.PhiTwo_eq_two_mul_chamberSum
#print axioms GoldenAmplitude.aEtaCoeff
#print axioms GoldenAmplitude.two_A_div_Delta
#print axioms GoldenAmplitude.chamberSum_nonneg
#print axioms GoldenAmplitude.chamberSum_mono
#print axioms GoldenAmplitude.Ssum_asymptotic_zetaL
#print axioms GoldenAmplitude.tendsto_Tcoef_atTop
#print axioms GoldenAmplitude.Ssum_sub_zeta_div_Tcoef_tendsto_zetaL
#print axioms GoldenAmplitude.PhiTwo_div_tendsto_zetaL
#print axioms GoldenAmplitude.aEtaPhi
#print axioms GoldenAmplitude.aEtaPhi_eq_re
#print axioms GoldenAmplitude.k_eq_phi_coth_Tcoef
#print axioms GoldenAmplitude.amplitude_summary
#print axioms GoldenAmplitude.fibreIdentity_iff_int

