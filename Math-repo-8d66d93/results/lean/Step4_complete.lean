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

/-! ## 11. Axiom audit for the merged Step 4 -/

#print axioms GoldenAmplitude.chamber_of_fund
#print axioms GoldenAmplitude.eq_orbitCount
#print axioms GoldenAmplitude.phi4_pos
#print axioms GoldenAmplitude.step4_one_theorem
#print axioms GoldenAmplitude.summable_Nform_inv_cube
#print axioms GoldenAmplitude.orbit_tail_bound
#print axioms GoldenAmplitude.summable_tail_majorant'
#print axioms GoldenAmplitude.step4_assembly_Nform_input
