/-
  Theorem 13.1 of `results/tex/rapidity.tex` (`thm:amplitude`): the amplitude at the
  golden ratio.

  The printed theorem is  `Φ_φ(T) = (T/(2 log φ))·(5√5/(8φ³))·ζ(3)L(3,χ₅) + O(1)`.
  This file formalises, at full strength, **Steps 2 and 3** of its proof (the exact
  chamber renormalisation and the exact orbit laws, equations (12.1)–(12.4)), the
  scaling content of Step 1 (the origin of the factor `ζ(6)`), the algebraic interface
  to Step 5's `ζ(3)L(3,χ₅)` (the normalised weight and the printed constant), and the
  finiteness input of Step 4.  It does **not** prove the `O(1)` statement: Step 4
  (summation over the infinitely many orbits) and Step 5 (the class-number-one count
  `#{d ∈ D : N(d) = N} = Σ_{e|N} χ₅(e)`) are not formalised; `REPORT.md` states
  exactly what is missing, with the greps that establish it.

  Main statements (paper numbering).  `C = {q ≥ 1, p > φq}` is the chamber,
  `D = {q ≥ 1, p ≥ 2q}` the fundamental domain of `M = [[2,1],[1,1]]`,
  `x = p − φq`, `z = (p+φq)/(p−φq)`, `q(p,q) = p² − φ²q²`, `N(p,q) = p² − pq − q²`.

  * `chamber_decomposition` : `C = ⊔_{k ≥ 0} M^k D`, each orbit counted once (Step 2,
    equation (12.1)), with `M_chamber`, `Fund.not_M_chamber`, `chamber_step`,
    `exists_fund_iter`, `fund_iter_unique`.
  * `X_iter`   : `x_k = x/φ^{2k}`                                    (12.2, first)
  * `E_M`, `E_iter`, `Z_iter` : `z_k + 1/√5 = φ^{4k}(z + 1/√5)`      (12.2, second)
  * `Q_iter`, `Qinf_eq`, `Q_monotone`, `Q_tendsto` : `Q_k ↑ Q_∞ = (2φ/√5)·N`,
    with the exact error `Q_∞ − Q_k = x²φ^{-4k}/√5`                   (12.2)–(12.3)
  * `eta_bounds`, `eta_strictMono`, `count_bounds` :
    `η_0 + 2k log φ ≤ η_k ≤ η_0 + 2k log φ + log(1+1/√5)/2` and
    `#{k : η_k < T} = T/(2 log φ) + O(1)` uniformly, error ≤ 2      (12.4)
  * `eta_smul`, `Q_smul`, `Q_smul_inv_cube` : the ray scaling `Q ↦ m²Q`, `η ↦ η`,
    hence the weight `↦ m^{-6}` (Step 1, the factor `ζ(6)`).
  * `Fund.q_sq_le`, `Fund.p_unique`, `Fund.fibre_finite` : the finiteness input of
    Step 4 ("a reduced pair of norm n has q ≤ √n and at most one p per q").
  * `Qinf_cube_eq`, `Qinf_eq_paper`, `amplitude_constant` :
    `Q_∞^{-3} = (2φ/√5)^{-3}N^{-3}` and `(2φ/√5)^{-3}/(2·½log φ) = 5√5/(8φ³ log φ)`.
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


/-! ## Audit addition (member m5): the corrected δ_k formula of Result 9 (4.3)

`kk-rphi-cone-sums.md` Result 9 (4.3) prints
  δ_k(d) = ½ log (1 − x/(√5 (p₀ − ψ q₀)) φ^{-4k}).
The correct coefficient, matching Result 2 (2.5) and the note's own (3.10), is
  β_d = (r+r')/(2r) · x/v₀ = x/(2φ (p₀ − ψ q₀)).
This section proves the corrected identity in Lean. -/

/-- The conjugate factor `V v = p − ψ q` (the conjugate of `X v = p − φ q`). -/
noncomputable def V (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - goldenConj * (v.2 : ℝ)

theorem V_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < V v := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hψ : goldenConj < 0 := goldenConj_neg
  have hp : (0 : ℝ) < (p : ℝ) := by
    have hx' : φ * (q : ℝ) < (p : ℝ) := hx
    nlinarith [hx', phi_pos, hqR]
  simp only [V]
  nlinarith [hp, hqR, hψ]

theorem X_mul_V (v : ℤ × ℤ) : X v * V v = ((Nform v : ℤ) : ℝ) := by
  obtain ⟨p, q⟩ := v
  have hsum := goldenRatio_add_goldenConj
  have hmul := goldenRatio_mul_goldenConj
  simp only [X, V, Nform]
  push_cast
  linear_combination (-(p : ℝ) * (q : ℝ)) * hsum + ((q : ℝ) ^ 2) * hmul

theorem A_add_X_div_sqrt5 (v : ℤ × ℤ) :
    A v + X v / Real.sqrt 5 = (2 * φ / Real.sqrt 5) * V v := by
  have hs := sqrt5_ne_zero
  have h5 := sqrt5_eq
  have hsum := goldenRatio_add_goldenConj
  have hmul := goldenRatio_mul_goldenConj
  simp only [A, X, V]
  rw [h5]
  field_simp
  nlinarith [hsum, hmul]

theorem Z_shift (v : ℤ × ℤ) (hX : X v ≠ 0) :
    Z v + invS5 = (2 * φ / Real.sqrt 5) * V v / X v := by
  have hs := sqrt5_ne_zero
  rw [invS5_eq]
  simp only [Z]
  rw [← A_add_X_div_sqrt5 v]
  field_simp [hX, hs]

/-- **Corrected Result 9 (4.3)**: with `x = X v`, `v₀ = V v = p − ψq`,
`θ_d = ½ log((2φ/√5)(v₀/x))` and `β_d = x/(2φ v₀)`,
`η(M^k d) = 2k log φ + θ_d + ½ log(1 − β_d φ^{-4k})`. -/
theorem eta_iter_corrected (k : ℕ) {v : ℤ × ℤ} (h : Chamber v) :
    eta (M^[k] v) =
      2 * (k : ℝ) * Real.log φ
        + Real.log ((2 * φ / Real.sqrt 5) * (V v / X v)) / 2
        + Real.log (1 - X v / (2 * φ * V v * φ ^ (4 * k))) / 2 := by
  have hX : X v ≠ 0 := ne_of_gt (X_pos_of_chamber h)
  have hV : V v ≠ 0 := ne_of_gt (V_pos_of_chamber h)
  have hφ : 0 < φ := phi_pos
  have hφpow : 0 < φ ^ (4 * k) := by positivity
  have hB : 0 < (2 * φ / Real.sqrt 5) * (V v / X v) := by
    have hXp := X_pos_of_chamber h
    have hVp := V_pos_of_chamber h
    have hs := sqrt5_pos
    positivity
  have hXV : X v < V v := by
    obtain ⟨p, q⟩ := v
    obtain ⟨hq, _⟩ := h
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hdiff : V (p, q) - X (p, q) = (φ - goldenConj) * (q : ℝ) := by
      simp only [V, X]; ring
    have hφψ : 0 < φ - goldenConj := by
      have := goldenRatio_sub_goldenConj
      have := sqrt5_pos
      linarith
    have : 0 < (φ - goldenConj) * (q : ℝ) := mul_pos hφψ (by linarith)
    linarith [hdiff]
  have hfac : 0 < 1 - X v / (2 * φ * V v * φ ^ (4 * k)) := by
    have hden : 0 < 2 * φ * V v * φ ^ (4 * k) := by
      have hVp := V_pos_of_chamber h
      positivity
    rw [sub_pos, div_lt_one hden]
    have h2 : (1 : ℝ) ≤ 2 * φ * φ ^ (4 * k) := by
      have h1 : (1 : ℝ) < 2 * φ := by linarith [one_lt_phi]
      have hp : (1 : ℝ) ≤ φ ^ (4 * k) := one_le_pow₀ (le_of_lt one_lt_phi)
      nlinarith [h1, hp, hφpow, V_pos_of_chamber h]
    have hVp := V_pos_of_chamber h
    nlinarith [hXV, h2, hVp]
  have hZ : Z (M^[k] v) =
      φ ^ (4 * k) * ((2 * φ / Real.sqrt 5) * (V v / X v)) *
        (1 - X v / (2 * φ * V v * φ ^ (4 * k))) := by
    rw [Z_iter_formula k v hX, Z_shift v hX, invS5_eq]
    field_simp [hX, hV, phi_ne_zero, sqrt5_ne_zero, pow_ne_zero (4 * k) phi_ne_zero]
  simp only [eta]
  rw [hZ]
  have hφpow_ne : φ ^ (4 * k) ≠ 0 := ne_of_gt hφpow
  have hBne : (2 * φ / Real.sqrt 5) * (V v / X v) ≠ 0 := ne_of_gt hB
  have hfacne : 1 - X v / (2 * φ * V v * φ ^ (4 * k)) ≠ 0 := ne_of_gt hfac
  rw [mul_assoc, Real.log_mul hφpow_ne (mul_ne_zero hBne hfacne)]
  rw [Real.log_mul hBne hfacne]
  rw [Real.log_pow]
  push_cast
  ring


/-- The coefficient printed in Result 9 (4.3), `1/√5`, is not the coefficient
`1/(2φ)` of Result 2 (2.5) / (3.10); since `√5 = 2φ − 1 ≠ 2φ`. -/
theorem inv_sqrt5_ne_inv_two_phi : (1 : ℝ) / Real.sqrt 5 ≠ 1 / (2 * φ) := by
  intro h
  have hs : Real.sqrt 5 ≠ 0 := sqrt5_ne_zero
  have hp : (2 * φ : ℝ) ≠ 0 := by positivity
  field_simp [hs, hp] at h
  linarith [sqrt5_eq, phi_pos]

#print axioms GoldenAmplitude.inv_sqrt5_ne_inv_two_phi

#print axioms GoldenAmplitude.V_pos_of_chamber
#print axioms GoldenAmplitude.X_mul_V
#print axioms GoldenAmplitude.A_add_X_div_sqrt5
#print axioms GoldenAmplitude.Z_shift
#print axioms GoldenAmplitude.eta_iter_corrected

end GoldenAmplitude

/-! ## 6. Axiom audit -/

#print axioms GoldenAmplitude.sqrt5_eq
#print axioms GoldenAmplitude.invS5_eq
#print axioms GoldenAmplitude.M_bijective
#print axioms GoldenAmplitude.N_M
#print axioms GoldenAmplitude.Fund.chamber
#print axioms GoldenAmplitude.X_M
#print axioms GoldenAmplitude.M_chamber
#print axioms GoldenAmplitude.Fund.not_M_chamber
#print axioms GoldenAmplitude.chamber_step
#print axioms GoldenAmplitude.exists_fund_iter
#print axioms GoldenAmplitude.fund_iter_unique
#print axioms GoldenAmplitude.chamber_decomposition
#print axioms GoldenAmplitude.X_iter
#print axioms GoldenAmplitude.E_M
#print axioms GoldenAmplitude.E_iter
#print axioms GoldenAmplitude.Z_iter
#print axioms GoldenAmplitude.Q_iter
#print axioms GoldenAmplitude.Qinf_eq
#print axioms GoldenAmplitude.Q_monotone
#print axioms GoldenAmplitude.Q_tendsto
#print axioms GoldenAmplitude.eta_bounds
#print axioms GoldenAmplitude.eta_strictMono
#print axioms GoldenAmplitude.count_bounds
#print axioms GoldenAmplitude.eta_smul
#print axioms GoldenAmplitude.Q_smul
#print axioms GoldenAmplitude.Q_smul_inv_cube
#print axioms GoldenAmplitude.Fund.q_sq_le
#print axioms GoldenAmplitude.Fund.p_unique
#print axioms GoldenAmplitude.Fund.fibre_finite
#print axioms GoldenAmplitude.Qinf_eq_paper
#print axioms GoldenAmplitude.Qinf_cube_eq
#print axioms GoldenAmplitude.amplitude_constant
