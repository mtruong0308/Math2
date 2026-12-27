/-
  Theorem 13.1 of `results/tex/rapidity.tex`, **Step 4 (summation over the orbits)**:
  the per-orbit tail, uniformly in the orbit.

  This is member m3's deliverable (piece A3 of the Step 4 breakdown).  Everything in
  sections 0–6 is copied **verbatim** from `results/lean/amplitude_phi.lean` (the
  definitions `Chamber`, `Fund`, `M`, `X`, `A`, `Z`, `Q`, `Qinf`, `Nform`, `eta`,
  `invS5` and the lemmas `X_iter`, `Q_iter`, `Q_monotone`, `Qinf_pos`,
  `eta_bounds`, `count_bounds`, `Fund.q_sq_le`, ... are unchanged, because
  `results/lean/` cannot be imported); section 7 is new.

  What section 7 proves, with `d ∈ D = Fund`, `Q_k = Q(M^k d)`, `Q_∞ = Qinf d`,
  `N = Nform`:

  * `sum_abs_cube_sub_le` : `Σ_{k<n} |Q_k^{-3} - Q_∞^{-3}| ≤ 3·(1/√5)·φ⁴/(φ⁴-1)·Q(d)^{-3}`
    — the paper's "`|Q_k^{-3}-Q_∞^{-3}| ≤ 3(Q_∞-Q_k)Q_k^{-4}` is summable over `k`",
    with the `k`-dependence eliminated by `Q_k ≥ Q(d) > 0` (`Q_monotone`).
  * `orbit_tail_bound` : the same for `|Σ_{k<n} Q_k^{-3} - n·Q_∞^{-3}|`, `n = #{k : η_k < T}`.
  * `orbit_tail_bound_T` : the form Step 4 uses, `n` replaced by `(T-η_d)/(2 log φ)`;
    the count error `|n - (T-η_d)/(2 log φ)| ≤ 2` of `count_bounds` costs `2 Q(d)^{-3}`.
  * `orbit_tail_bound_Fund` : the same with the majorant written as `N(d)^{-3}`
    (`N(d) ≤ Q(d)` on `D`, from the identity `Q - N = q·x`).
  * `summable_tail_majorant`, `summable_Qinf_inv_cube` : those majorants are summable
    over `d ∈ D` as soon as `Σ_{d∈D} N(d)^{-3}` is (piece A2) — and, in section 8,
    unconditionally.
  * `Fund.eta_nonneg`, `Fund.eta_le`, `exists_eta_bound` : `0 ≤ η(d) ≤ ½log((2+φ)/(2-φ))`
    on `D`, the uniformity that makes the `η_d`-term of the orbit sum summable.

  Section 8 proves `Σ_{d∈D} N(d)^{-3} < ∞` **without** A1/A2, by the geometric lower
  bound `N(d) ≥ (p-2q+1)·q` on `D` (`Fund.Nform_ge_mul`), which gives
  `N(d)^{-3} ≤ q^{-3}(s+1)^{-3}` with `s = p-2q ≥ 0`, `q ≥ 1` — a product of two
  summable `p`-series (`summable_Nform_inv_cube`).  Section 8b adds the summability of
  the `η`-correction (`summable_eta_mul_Qinf_inv_cube`) and the single theorem
  `step4_per_orbit_tail` that states A3 exactly as the breakdown asks: the per-orbit
  bound for every `d ∈ D` and every `T > η_d`, plus `Σ_{d∈D} C(d) < ∞`.

  Every proof is complete (no placeholders); the axiom audit is at the end and
  returns exactly `[propext, Classical.choice, Quot.sound]` for every theorem.
-/
import Mathlib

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

/-- The weight is positive on the chamber: `Q = A·X` with both factors positive. -/
theorem Q_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < Q v := by
  rw [Q_eq_A_mul_X]
  exact mul_pos (A_pos_of_chamber h) (X_pos_of_chamber h)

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
end GoldenAmplitude

/-! ## 9. Axiom audit -/

#print axioms GoldenAmplitude.inv_cube_sub_le
#print axioms GoldenAmplitude.geom_sum_le_inv_one_sub
#print axioms GoldenAmplitude.sq_mul_inv_pow_four_le_inv_pow_three
#print axioms GoldenAmplitude.X_sq_le_Q
#print axioms GoldenAmplitude.Q_pos_of_chamber
#print axioms GoldenAmplitude.Q_iter_le_Qinf
#print axioms GoldenAmplitude.Q_sub_Nform
#print axioms GoldenAmplitude.Fund.Nform_pos
#print axioms GoldenAmplitude.Fund.Nform_le_Q
#print axioms GoldenAmplitude.sum_abs_cube_sub_le
#print axioms GoldenAmplitude.orbit_tail_bound
#print axioms GoldenAmplitude.orbit_tail_bound_T
#print axioms GoldenAmplitude.orbit_tail_bound_Fund
#print axioms GoldenAmplitude.Fund.Q_inv_cube_le
#print axioms GoldenAmplitude.summable_tail_majorant
#print axioms GoldenAmplitude.summable_Qinf_inv_cube
#print axioms GoldenAmplitude.Fund.Z_le
#print axioms GoldenAmplitude.Fund.eta_nonneg
#print axioms GoldenAmplitude.Fund.eta_le
#print axioms GoldenAmplitude.exists_eta_bound
#print axioms GoldenAmplitude.Fund.Nform_ge_mul
#print axioms GoldenAmplitude.fundPair_injective
#print axioms GoldenAmplitude.Fund.Nform_inv_cube_le
#print axioms GoldenAmplitude.summable_Nform_inv_cube
#print axioms GoldenAmplitude.summable_tail_majorant'
#print axioms GoldenAmplitude.summable_Qinf_inv_cube'
#print axioms GoldenAmplitude.summable_eta_mul_Qinf_inv_cube
#print axioms GoldenAmplitude.step4_per_orbit_tail

/-! ### Axiom audit of the copied inputs (verbatim from `amplitude_phi.lean`) -/

#print axioms GoldenAmplitude.chamber_decomposition
#print axioms GoldenAmplitude.X_iter
#print axioms GoldenAmplitude.Q_iter
#print axioms GoldenAmplitude.Q_monotone
#print axioms GoldenAmplitude.Q_tendsto
#print axioms GoldenAmplitude.Qinf_pos
#print axioms GoldenAmplitude.eta_bounds
#print axioms GoldenAmplitude.count_bounds
#print axioms GoldenAmplitude.Qinf_eq_paper
#print axioms GoldenAmplitude.Qinf_cube_eq
#print axioms GoldenAmplitude.Fund.q_sq_le
#print axioms GoldenAmplitude.Fund.p_unique
#print axioms GoldenAmplitude.Fund.fibre_finite
