/-
  General real-quadratic cone sums: the orbit renormalisation theorem
  (`kk-rphi-cone-sums.md`, Results 1--3 and Theorem 5).

  A `Setup` bundles a real quadratic irrational `r` with integer trace `T₀ = r + r'`
  and norm `N₀ = r r'`, together with a totally positive unit `ε = d + c r`
  (`c > 0`, `d ≥ 0`, `ε ε' = 1`, `ε ≥ 2`).  The matrix `M` is
  `[[u, -c N₀], [c, d]]` with `u = d + c T₀`.

  Conventions (matching the note):
    * `Q(p,q) = p² - T₀ p q + N₀ q² = (p - r q)(p - r' q)`  (the norm form),
    * `q_mod(p,q) = p² - r² q² = (p - r q)(p + r q)`        (the model weight),
    * chamber `C = {q ≥ 1, p > r q}`, fundamental domain `D = {q ≥ 1, u q ≤ c p}`,
    * rapidity `η(p,q) = ½ log ((p+rq)/(p-rq)) = artanh(rq/p)`.
-/
import Mathlib

open Real Filter
open Classical
open scoped Topology

namespace GeneralCone

/-! ## 0. The data -/

/-- The Galois conjugate `r' = T₀ − r`. -/
noncomputable def rc (T0 : ℤ) (r : ℝ) : ℝ := (T0 : ℝ) - r

/-- The norm form `Q(p,q) = p² − T₀ p q + N₀ q²`. -/
def Qint (T0 N0 : ℤ) (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - T0 * v.1 * v.2 + N0 * v.2 ^ 2

/-- The unit `ε = d + c r`. -/
noncomputable def eps (d c : ℤ) (r : ℝ) : ℝ := (d : ℝ) + (c : ℝ) * r

/-- The conjugate unit `ε' = d + c r' = ε⁻¹`. -/
noncomputable def epsC (T0 d c : ℤ) (r : ℝ) : ℝ := (d : ℝ) + (c : ℝ) * rc T0 r

/-- A real quadratic setup: `r` with integer trace/norm, and a totally positive unit
`ε = d + c r ≥ 2`. -/
structure Setup where
  T0 : ℤ
  N0 : ℤ
  r : ℝ
  d : ℤ
  c : ℤ
  hr1 : 1 < r
  hquad : r ^ 2 = (T0 : ℝ) * r - (N0 : ℝ)
  hconj : rc T0 r < r
  hT0 : 0 ≤ T0
  hc : 0 < c
  hd : 0 ≤ d
  hunit : eps d c r * epsC T0 d c r = 1
  heps1 : 1 < eps d c r
  heps2 : 2 ≤ eps d c r

namespace Setup

variable (S : Setup)

/-! ## 1. Basic definitions -/

/-- `x = p − r q`. -/
noncomputable def X (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - S.r * (v.2 : ℝ)

/-- `y = p − r' q`. -/
noncomputable def Y (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - rc S.T0 S.r * (v.2 : ℝ)

/-- The model weight `q_mod(p,q) = p² − r² q²`. -/
noncomputable def qmod (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 - S.r ^ 2 * (v.2 : ℝ) ^ 2

/-- The chamber `C = {q ≥ 1, p > r q}`. -/
def Chamber (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ S.r * (v.2 : ℝ) < (v.1 : ℝ)

/-- `u = d + c T₀`. -/
def uu : ℤ := S.d + S.c * S.T0

/-- The fundamental domain `D = {q ≥ 1, u q ≤ c p}`. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ S.uu * v.2 ≤ S.c * v.1

/-- The matrix `M = [[u, −cN₀],[c,d]]` acting on pairs. -/
def M (v : ℤ × ℤ) : ℤ × ℤ :=
  (S.uu * v.1 - S.c * S.N0 * v.2, S.c * v.1 + S.d * v.2)

/-- The inverse of `M`. -/
def Mv (v : ℤ × ℤ) : ℤ × ℤ :=
  (S.d * v.1 + S.c * S.N0 * v.2, -S.c * v.1 + S.uu * v.2)

/-- The rapidity `η = ½ log ((p+rq)/(p−rq))`. -/
noncomputable def eta (v : ℤ × ℤ) : ℝ :=
  Real.log (((v.1 : ℝ) + S.r * (v.2 : ℝ)) / ((v.1 : ℝ) - S.r * (v.2 : ℝ))) / 2

/-- `z = (p+rq)/(p−rq)`. -/
noncomputable def Z (v : ℤ × ℤ) : ℝ :=
  ((v.1 : ℝ) + S.r * (v.2 : ℝ)) / ((v.1 : ℝ) - S.r * (v.2 : ℝ))

/-- `ε` in terms of the setup. -/
noncomputable def epsS : ℝ := eps S.d S.c S.r

/-- `ε' = ε⁻¹`. -/
noncomputable def epsC' : ℝ := epsC S.T0 S.d S.c S.r

@[simp] theorem M_fst (p q : ℤ) : (S.M (p, q)).1 = S.uu * p - S.c * S.N0 * q := rfl
@[simp] theorem M_snd (p q : ℤ) : (S.M (p, q)).2 = S.c * p + S.d * q := rfl
@[simp] theorem Mv_fst (p q : ℤ) : (S.Mv (p, q)).1 = S.d * p + S.c * S.N0 * q := rfl
@[simp] theorem Mv_snd (p q : ℤ) : (S.Mv (p, q)).2 = -S.c * p + S.uu * q := rfl

@[simp] theorem epsS_def : S.epsS = eps S.d S.c S.r := rfl
@[simp] theorem epsC'_def : S.epsC' = epsC S.T0 S.d S.c S.r := rfl

/-! ## 2. Trace, norm, and the unit -/

theorem r_add_rc : S.r + rc S.T0 S.r = S.T0 := by
  simp only [rc]; ring

theorem r_mul_rc : S.r * rc S.T0 S.r = S.N0 := by
  have h := S.hquad
  simp only [rc]
  linarith

theorem rc_eq : rc S.T0 S.r = (S.T0 : ℝ) - S.r := rfl

theorem uu_cast : (S.uu : ℝ) = (S.d : ℝ) + (S.c : ℝ) * (S.T0 : ℝ) := by
  simp only [uu]; push_cast; ring

theorem uu_sub_cr : (S.uu : ℝ) - (S.c : ℝ) * S.r = S.epsC' := by
  simp only [epsC', epsC, uu_cast, rc]; ring

theorem uu_sub_rcr : (S.uu : ℝ) - (S.c : ℝ) * rc S.T0 S.r = S.epsS := by
  simp only [epsS, eps, uu_cast, rc]; ring

theorem epsS_pos : 0 < S.epsS := by
  rw [epsS_def]; linarith [S.heps1]

theorem epsC'_eq_inv : S.epsC' = (S.epsS)⁻¹ := by
  have h := S.hunit
  simp only [epsS_def, epsC'_def] at *
  exact eq_inv_of_mul_eq_one_right h

theorem epsC'_pos : 0 < S.epsC' := by
  rw [epsC'_eq_inv]; exact inv_pos.2 S.epsS_pos

theorem epsC'_lt_one : S.epsC' < 1 := by
  rw [epsC'_eq_inv]
  exact inv_lt_one_of_one_lt₀ (by simpa only [epsS_def] using S.heps1)

theorem epsS_mul_epsC' : S.epsS * S.epsC' = 1 := by
  simpa only [epsS_def, epsC'_def] using S.hunit

theorem uu_pos : (0 : ℝ) < (S.uu : ℝ) := by
  have h : (S.uu : ℝ) = S.epsC' + (S.c : ℝ) * S.r := by rw [← uu_sub_cr]; ring
  have hc : (0 : ℝ) < (S.c : ℝ) := by exact_mod_cast S.hc
  have hr : (0 : ℝ) < S.r := by linarith [S.hr1]
  rw [h]
  nlinarith [S.epsC'_pos, mul_pos hc hr]

theorem uu_eq_epsC_add_cr : (S.uu : ℝ) = S.epsC' + (S.c : ℝ) * S.r := by
  rw [← uu_sub_cr]; ring

theorem det : S.uu * S.d + S.c ^ 2 * S.N0 = 1 := by
  apply Int.cast_injective (α := ℝ)
  have h1 : ((S.uu * S.d + S.c ^ 2 * S.N0 : ℤ) : ℝ)
      = (S.uu : ℝ) * (S.d : ℝ) + (S.c : ℝ) ^ 2 * (S.N0 : ℝ) := by push_cast; ring
  rw [h1]
  have h2 : (S.N0 : ℝ) = S.r * rc S.T0 S.r := (r_mul_rc S).symm
  have h3 : (S.T0 : ℝ) = S.r + rc S.T0 S.r := (r_add_rc S).symm
  have h4 := S.hunit
  simp only [eps, epsC] at h4
  rw [h2, uu_cast, h3]
  -- now goal: (d + c*(r + r'))*d + c^2*(r*r') = 1
  linear_combination h4

/-! ## 3. The matrix `M` and its inverse -/

theorem Mv_M (v : ℤ × ℤ) : S.Mv (S.M v) = v := by
  obtain ⟨p, q⟩ := v
  apply Prod.ext
  · show S.d * (S.uu * p - S.c * S.N0 * q) + S.c * S.N0 * (S.c * p + S.d * q) = p
    linear_combination p * S.det
  · show -S.c * (S.uu * p - S.c * S.N0 * q) + S.uu * (S.c * p + S.d * q) = q
    linear_combination q * S.det

theorem M_Mv (v : ℤ × ℤ) : S.M (S.Mv v) = v := by
  obtain ⟨p, q⟩ := v
  apply Prod.ext
  · show S.uu * (S.d * p + S.c * S.N0 * q) - S.c * S.N0 * (-S.c * p + S.uu * q) = p
    linear_combination p * S.det
  · show S.c * (S.d * p + S.c * S.N0 * q) + S.d * (-S.c * p + S.uu * q) = q
    linear_combination q * S.det

theorem M_injective : Function.Injective S.M :=
  Function.LeftInverse.injective S.Mv_M

theorem M_bijective : Function.Bijective S.M :=
  ⟨S.M_injective, Function.RightInverse.surjective S.M_Mv⟩

/-! ## 4. The norm form and the model weight -/

theorem Qint_eq (v : ℤ × ℤ) : (Qint S.T0 S.N0 v : ℝ) = S.X v * S.Y v := by
  obtain ⟨p, q⟩ := v
  have hT : (S.T0 : ℝ) = S.r + rc S.T0 S.r := (r_add_rc S).symm
  have hN : (S.N0 : ℝ) = S.r * rc S.T0 S.r := (r_mul_rc S).symm
  simp only [Qint, X, Y]
  push_cast
  rw [hT, hN]
  ring

theorem qmod_eq (v : ℤ × ℤ) : S.qmod v = S.X v * ((v.1 : ℝ) + S.r * (v.2 : ℝ)) := by
  simp only [qmod, X]; ring

theorem qmod_eq_X_Y_formula (v : ℤ × ℤ) :
    S.qmod v = (2 * S.r / (S.r - rc S.T0 S.r)) * (Qint S.T0 S.N0 v : ℝ)
      - ((S.r + rc S.T0 S.r) / (S.r - rc S.T0 S.r)) * (S.X v) ^ 2 := by
  rw [Qint_eq]
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  simp only [qmod, X, Y]
  field_simp
  ring

/-- Result 1 of `kk-rphi-cone-sums.md`: model form versus norm form. -/
theorem qmod_eq_result1 (v : ℤ × ℤ) :
    S.qmod v = (2 * S.r / (S.r - rc S.T0 S.r)) * (Qint S.T0 S.N0 v : ℝ)
      - ((S.r + rc S.T0 S.r) / (S.r - rc S.T0 S.r)) * (S.X v) ^ 2 :=
  S.qmod_eq_X_Y_formula v

/-! ## 5. Orbit laws (Result 2) -/

theorem X_M (v : ℤ × ℤ) : S.X (S.M v) = S.epsC' * S.X v := by
  obtain ⟨p, q⟩ := v
  simp only [X, epsC', epsC, M_fst, M_snd, rc, uu]
  push_cast
  have hN : (S.N0 : ℝ) = (S.T0 : ℝ) * S.r - S.r ^ 2 := by linarith [S.hquad]
  rw [hN]
  ring

theorem Y_M (v : ℤ × ℤ) : S.Y (S.M v) = S.epsS * S.Y v := by
  obtain ⟨p, q⟩ := v
  simp only [Y, epsS, eps, M_fst, M_snd, rc, uu]
  push_cast
  have hN : (S.N0 : ℝ) = S.r * ((S.T0 : ℝ) - S.r) := by linarith [S.hquad]
  rw [hN]
  ring

theorem X_iter (k : ℕ) (v : ℤ × ℤ) : S.X (S.M^[k] v) = S.epsC' ^ k * S.X v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', S.X_M, ih, pow_succ]
    ring

theorem Y_iter (k : ℕ) (v : ℤ × ℤ) : S.Y (S.M^[k] v) = S.epsS ^ k * S.Y v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', S.Y_M, ih, pow_succ]
    ring

theorem X_iter_eq_inv (k : ℕ) (v : ℤ × ℤ) :
    S.X (S.M^[k] v) = (S.epsS ^ k)⁻¹ * S.X v := by
  rw [S.X_iter, epsC'_eq_inv, inv_pow]

theorem Qint_M (v : ℤ × ℤ) : Qint S.T0 S.N0 (S.M v) = Qint S.T0 S.N0 v := by
  apply Int.cast_injective (α := ℝ)
  rw [S.Qint_eq, S.Qint_eq, S.X_M, S.Y_M]
  have h := S.epsS_mul_epsC'
  calc S.epsC' * S.X v * (S.epsS * S.Y v)
      = (S.epsS * S.epsC') * (S.X v * S.Y v) := by ring
    _ = S.X v * S.Y v := by rw [h]; ring

theorem Qint_iter (k : ℕ) (v : ℤ × ℤ) :
    Qint S.T0 S.N0 (S.M^[k] v) = Qint S.T0 S.N0 v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', S.Qint_M, ih]

/-- `p` in terms of `X` and `Y`: `p = (r y − r' x)/(r − r')`. -/
theorem p_iter_formula (k : ℕ) (v : ℤ × ℤ) :
    (((S.M^[k] v).1 : ℤ) : ℝ)
      = (S.r * S.Y (S.M^[k] v) - rc S.T0 S.r * S.X (S.M^[k] v))
          / (S.r - rc S.T0 S.r) := by
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  simp only [X, Y]
  field_simp
  ring

/-- `q` in terms of `X` and `Y`: `q = (y − x)/(r − r')`. -/
theorem q_iter_formula (k : ℕ) (v : ℤ × ℤ) :
    (((S.M^[k] v).2 : ℤ) : ℝ)
      = (S.Y (S.M^[k] v) - S.X (S.M^[k] v)) / (S.r - rc S.T0 S.r) := by
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  simp only [X, Y]
  field_simp
  ring

/-- `q_mod(M^k d) = (2r/(r−r')) Q(d) − ((r+r')/(r−r')) ε^{-2k} x²`. -/
theorem qmod_iter (k : ℕ) (v : ℤ × ℤ) :
    S.qmod (S.M^[k] v)
      = (2 * S.r / (S.r - rc S.T0 S.r)) * (Qint S.T0 S.N0 v : ℝ)
        - ((S.r + rc S.T0 S.r) / (S.r - rc S.T0 S.r))
            * ((S.epsS ^ k)⁻¹ ^ 2 * (S.X v) ^ 2) := by
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  have hq := S.qmod_eq_X_Y_formula (S.M^[k] v)
  rw [hq, Qint_iter]
  have hx := S.X_iter_eq_inv k v
  rw [hx]
  ring

/-! ## 6. The chamber, the fundamental domain, and `C = ⊔ M^k D` (Result 3) -/

theorem chamber_iff_X (v : ℤ × ℤ) : S.Chamber v ↔ 1 ≤ v.2 ∧ 0 < S.X v := by
  simp only [Chamber, X, sub_pos]

theorem fund_chamber {v : ℤ × ℤ} (h : S.Fund v) : S.Chamber v := by
  obtain ⟨hq, hp⟩ := h
  have hqR : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hq
  have hcR : (0 : ℝ) < (S.c : ℝ) := by exact_mod_cast S.hc
  have hpq : (S.uu : ℝ) * (v.2 : ℝ) ≤ (S.c : ℝ) * (v.1 : ℝ) := by exact_mod_cast hp
  have hr : (1 : ℝ) < S.r := S.hr1
  have hu : (S.uu : ℝ) = S.epsC' + (S.c : ℝ) * S.r := uu_eq_epsC_add_cr S
  have hcr : (S.c : ℝ) * S.r * (v.2 : ℝ) < S.epsC' * (v.2 : ℝ) + (S.c : ℝ) * S.r * (v.2 : ℝ) := by
    have : 0 < S.epsC' * (v.2 : ℝ) := mul_pos S.epsC'_pos (by linarith)
    linarith
  have hlt : S.r * (S.c : ℝ) * (v.2 : ℝ) < (S.uu : ℝ) * (v.2 : ℝ) := by
    rw [hu]; linarith
  have h2 : S.r * (S.c : ℝ) * (v.2 : ℝ) < (S.c : ℝ) * (v.1 : ℝ) := lt_of_lt_of_le hlt hpq
  have h3 : S.r * (v.2 : ℝ) < (v.1 : ℝ) := by
    have h2' : (S.c : ℝ) * (S.r * (v.2 : ℝ)) < (S.c : ℝ) * (v.1 : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left h2' (le_of_lt hcR)
  exact ⟨hq, h3⟩

theorem X_pos_of_chamber {v : ℤ × ℤ} (h : S.Chamber v) : 0 < S.X v :=
  (S.chamber_iff_X v).mp h |>.2

theorem X_M_chamber {v w : ℤ × ℤ} (h : S.M w = v) (hw : S.Chamber w) : 0 < S.X v := by
  rw [← h, S.X_M]
  exact mul_pos S.epsC'_pos (S.X_pos_of_chamber hw)

theorem M_chamber {v : ℤ × ℤ} (h : S.Chamber v) : S.Chamber (S.M v) := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hx' : (0 : ℝ) < (p : ℝ) - S.r * (q : ℝ) := by linarith
  have hcR : (0 : ℝ) < (S.c : ℝ) := by exact_mod_cast S.hc
  have hdR : (0 : ℝ) ≤ (S.d : ℝ) := by exact_mod_cast S.hd
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have hr : (1 : ℝ) < S.r := S.hr1
    nlinarith
  constructor
  · -- 1 ≤ c p + d q
    have hq1 : (1 : ℝ) ≤ ((S.c * p + S.d * q : ℤ) : ℝ) := by
      push_cast
      have hc1 : (1 : ℝ) ≤ (S.c : ℝ) := by exact_mod_cast S.hc
      have hcp : (1 : ℝ) ≤ (S.c : ℝ) * (p : ℝ) := by
        nlinarith [mul_le_mul hc1 hp1 (by norm_num : (0:ℝ) ≤ 1) (by linarith : (0:ℝ) ≤ (S.c : ℝ))]
      nlinarith [mul_nonneg hdR (by linarith : (0:ℝ) ≤ (q:ℝ))]
    exact_mod_cast hq1
  · have hX : (0 : ℝ) < ((S.uu * p - S.c * S.N0 * q : ℤ) : ℝ)
        - S.r * ((S.c * p + S.d * q : ℤ) : ℝ) := by
      have h := S.X_M (p, q)
      simp only [X, M_fst, M_snd] at h
      rw [h]
      exact mul_pos S.epsC'_pos hx'
    have hgoal : S.r * ((S.c * p + S.d * q : ℤ) : ℝ)
        < ((S.uu * p - S.c * S.N0 * q : ℤ) : ℝ) := by linarith
    exact hgoal

/-- A point of the fundamental domain is never `M` of a chamber point. -/
theorem fund_not_M_chamber {v w : ℤ × ℤ} (hf : S.Fund v) (hc : S.Chamber w) : S.M w ≠ v := by
  intro h
  have hvq : 1 ≤ v.2 := hf.1
  have hvu : S.uu * v.2 ≤ S.c * v.1 := hf.2
  have hwq : 1 ≤ w.2 := hc.1
  have h2 : v.2 = S.c * w.1 + S.d * w.2 := by rw [← h]; rfl
  have h1 : v.1 = S.uu * w.1 - S.c * S.N0 * w.2 := by rw [← h]; rfl
  -- substitute
  have hkey : S.uu * (S.c * w.1 + S.d * w.2) ≤ S.c * (S.uu * w.1 - S.c * S.N0 * w.2) := by
    rw [← h2, ← h1]; exact hvu
  have hexp : S.uu * (S.c * w.1 + S.d * w.2)
      - S.c * (S.uu * w.1 - S.c * S.N0 * w.2) = (S.uu * S.d + S.c ^ 2 * S.N0) * w.2 := by ring
  have hle : S.uu * (S.c * w.1 + S.d * w.2)
      - S.c * (S.uu * w.1 - S.c * S.N0 * w.2) ≤ 0 := by linarith
  rw [hexp, S.det] at hle
  omega

/-- The descent step for the fundamental-domain partition. -/
theorem chamber_step {v : ℤ × ℤ} (h : S.Chamber v) :
    S.Fund v ∨ ∃ w : ℤ × ℤ, S.Chamber w ∧ S.M w = v ∧ w.2 < v.2 := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq' : 1 ≤ q := hq
  have hx' : (0 : ℝ) < (p : ℝ) - S.r * (q : ℝ) := by linarith
  by_cases hpq : S.uu * q ≤ S.c * p
  · exact Or.inl ⟨hq', hpq⟩
  · push Not at hpq
    have hcR : (0 : ℝ) < (S.c : ℝ) := by exact_mod_cast S.hc
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'
    have hpR : (0 : ℝ) < (p : ℝ) := by
      have hr : (1 : ℝ) < S.r := S.hr1
      nlinarith
    -- w = M⁻¹ v
    have hwM : S.M (S.Mv (p, q)) = (p, q) := S.M_Mv (p, q)
    have hwChamber : S.Chamber (S.Mv (p, q)) := by
      have hlt : (S.c : ℝ) * (p : ℝ) < (S.uu : ℝ) * (q : ℝ) := by exact_mod_cast hpq
      have hqpos : (0 : ℝ) < ((S.Mv (p, q)).2 : ℝ) := by
        simp only [Mv_snd]
        push_cast
        linarith
      have hqint : (0 : ℤ) < (S.Mv (p, q)).2 := by exact_mod_cast hqpos
      refine ⟨by omega, ?_⟩
      have hXv : 0 < S.X (p, q) := by simpa only [X] using hx'
      have hXw : 0 < S.X (S.Mv (p, q)) := by
        have h := S.X_M (S.Mv (p, q))
        rw [hwM] at h
        have h' := congrArg (fun t => S.epsS * t) h
        rw [← mul_assoc, S.epsS_mul_epsC', one_mul] at h'
        rw [← h']
        exact mul_pos S.epsS_pos hXv
      simpa only [X, sub_pos] using hXw
    refine Or.inr ⟨S.Mv (p, q), hwChamber, hwM, ?_⟩
    -- q' < q
    have hqeq : (S.Mv (p, q)).2 = -S.c * p + S.uu * q := rfl
    have h1 : (S.c : ℝ) * (p : ℝ) < (S.uu : ℝ) * (q : ℝ) := by exact_mod_cast hpq
    have h2 : ((S.Mv (p, q)).2 : ℝ) = (S.uu : ℝ) * (q : ℝ) - (S.c : ℝ) * (p : ℝ) := by
      rw [hqeq]; push_cast; ring
    have hu := uu_sub_cr S
    have hlt : ((S.Mv (p, q)).2 : ℝ) < S.epsC' * (q : ℝ) := by
      rw [h2]
      have : (S.uu : ℝ) * (q : ℝ) - (S.c : ℝ) * (p : ℝ)
          < (S.uu : ℝ) * (q : ℝ) - (S.c : ℝ) * (S.r * (q : ℝ)) := by
        have hxq : S.r * (q : ℝ) < (p : ℝ) := by linarith
        have hcrq : (S.c : ℝ) * (S.r * (q : ℝ)) < (S.c : ℝ) * (p : ℝ) :=
          mul_lt_mul_of_pos_left hxq hcR
        linarith
      have h3 : (S.uu : ℝ) * (q : ℝ) - (S.c : ℝ) * (S.r * (q : ℝ))
          = ((S.uu : ℝ) - (S.c : ℝ) * S.r) * (q : ℝ) := by ring
      rw [h3, hu] at this
      exact this
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    have : ((S.Mv (p, q)).2 : ℝ) < (q : ℝ) := by
      have h1' : S.epsC' * (q : ℝ) ≤ 1 * (q : ℝ) := by
        have := mul_le_mul_of_nonneg_right (le_of_lt S.epsC'_lt_one) (le_of_lt hqpos)
        linarith
      linarith
    exact_mod_cast this


/-! ## 7. Partition of the chamber into `M`-orbits of the fundamental domain -/

theorem exists_fund_iter_aux : ∀ n : ℕ, ∀ v : ℤ × ℤ, S.Chamber v → v.2 ≤ (n : ℤ) →
    ∃ (k : ℕ) (d : ℤ × ℤ), S.Fund d ∧ v = S.M^[k] d := by
  intro n
  induction n with
  | zero =>
    intro v hv hle
    have := hv.1
    omega
  | succ n ih =>
    intro v hv hle
    rcases S.chamber_step hv with hD | ⟨w, hw, hMw, hlt⟩
    · exact ⟨0, v, hD, rfl⟩
    · have hwle : w.2 ≤ (n : ℤ) := by
        have h2 : ((n : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        omega
      obtain ⟨k, d, hd, hwd⟩ := ih w hw hwle
      exact ⟨k + 1, d, hd, by rw [← hMw, hwd, Function.iterate_succ_apply']⟩

/-- Every chamber point is an `M`-iterate of a fundamental-domain point. -/
theorem exists_fund_iter (v : ℤ × ℤ) (h : S.Chamber v) :
    ∃ (k : ℕ) (d : ℤ × ℤ), S.Fund d ∧ v = S.M^[k] d := by
  have hv : (0 : ℤ) ≤ v.2 := by have := h.1; omega
  refine S.exists_fund_iter_aux v.2.toNat v h ?_
  rw [Int.toNat_of_nonneg hv]

theorem iter_chamber {d : ℤ × ℤ} (hd : S.Chamber d) (m : ℕ) : S.Chamber (S.M^[m] d) := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact S.M_chamber ih

private theorem fund_iter_unique_aux {k₁ k₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (h₁ : S.Fund d₁) (h₂ : S.Fund d₂) (hle : k₁ ≤ k₂) (h : S.M^[k₁] d₁ = S.M^[k₂] d₂) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hinj : Function.Injective (S.M^[k₁]) := S.M_injective.iterate k₁
  have hd : d₁ = S.M^[j] d₂ := by
    apply hinj
    rw [← Function.iterate_add_apply]
    exact h
  match j with
  | 0 =>
    refine ⟨rfl, ?_⟩
    simpa using hd
  | m + 1 =>
    exfalso
    have hch : S.Chamber (S.M^[m] d₂) := S.iter_chamber (S.fund_chamber h₂) m
    have hne := S.fund_not_M_chamber h₁ hch
    apply hne
    rw [hd, Function.iterate_succ_apply']

/-- Uniqueness of the orbit normal form. -/
theorem fund_iter_unique {k₁ k₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (h₁ : S.Fund d₁) (h₂ : S.Fund d₂) (h : S.M^[k₁] d₁ = S.M^[k₂] d₂) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · exact S.fund_iter_unique_aux h₁ h₂ hle h
  · obtain ⟨hkk, hdd⟩ := S.fund_iter_unique_aux h₂ h₁ hle h.symm
    exact ⟨hkk.symm, hdd.symm⟩

/-- **Result 3**: `C = ⊔_{k ≥ 0} M^k D`, each orbit counted exactly once. -/
theorem chamber_decomposition {v : ℤ × ℤ} (h : S.Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), S.Fund w.2 ∧ v = S.M^[w.1] w.2 := by
  obtain ⟨k, d, hd, hvd⟩ := S.exists_fund_iter v h
  refine ⟨(k, d), ⟨hd, hvd⟩, ?_⟩
  rintro ⟨k', d'⟩ ⟨hd', hvd'⟩
  have hEq : S.M^[k] d = S.M^[k'] d' := by rw [← hvd, hvd']
  obtain ⟨rfl, rfl⟩ := S.fund_iter_unique hd hd' hEq
  rfl

/-! ## 8. Positivity, the rapidity, and the exact orbit law -/

theorem Y_pos_of_chamber {v : ℤ × ℤ} (h : S.Chamber v) : 0 < S.Y v := by
  have hx' : 0 < (v.1 : ℝ) - S.r * (v.2 : ℝ) := by
    have := h.2; linarith
  have hqpos : (0 : ℝ) < (v.2 : ℝ) := by
    have := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
  simp only [Y, X] at *
  nlinarith [mul_pos hdiff hqpos]

theorem Z_pos_of_chamber {v : ℤ × ℤ} (h : S.Chamber v) : 0 < S.Z v := by
  have hX := S.X_pos_of_chamber h
  have hqpos : (0 : ℝ) < (v.2 : ℝ) := by
    have := h.1; exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hr : 0 < S.r := by linarith [S.hr1]
  have hp : 0 < (v.1 : ℝ) := by
    have := h.2; nlinarith
  simp only [Z]
  apply div_pos _ hX
  nlinarith

theorem one_le_Z {v : ℤ × ℤ} (h : S.Chamber v) : 1 ≤ S.Z v := by
  have hX := S.X_pos_of_chamber h
  have hq : (0 : ℝ) ≤ (v.2 : ℝ) := by
    have := h.1; exact_mod_cast (by omega : (0 : ℤ) ≤ v.2)
  have hr : 0 < S.r := by linarith [S.hr1]
  have hX' : 0 < (v.1 : ℝ) - S.r * (v.2 : ℝ) := by simpa only [X] using hX
  simp only [Z]
  rw [le_div_iff₀ hX']
  nlinarith

/-- The rapidity is `artanh(rq/p)`. -/
theorem eta_eq_artanh {v : ℤ × ℤ} (h : S.Chamber v) :
    S.eta v = Real.artanh (S.r * (v.2 : ℝ) / (v.1 : ℝ)) := by
  have hq : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast h.1
  have hpq : S.r * (v.2 : ℝ) < (v.1 : ℝ) := h.2
  have hp : (0 : ℝ) < (v.1 : ℝ) := by nlinarith [S.hr1]
  have hr : 0 < S.r := by linarith [S.hr1]
  have hq0 : 0 ≤ (v.2 : ℝ) := by linarith
  have hmem : S.r * (v.2 : ℝ) / (v.1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 ≤ S.r * (v.2 : ℝ) / (v.1 : ℝ) :=
        div_nonneg (mul_nonneg (le_of_lt hr) hq0) (le_of_lt hp)
      linarith
    · rw [div_le_one hp]; linarith
  rw [Real.artanh_eq_half_log hmem]
  simp only [eta, Z]
  have h1 : (1 : ℝ) + S.r * (v.2 : ℝ) / (v.1 : ℝ)
      = ((v.1 : ℝ) + S.r * (v.2 : ℝ)) / (v.1 : ℝ) := by field_simp
  have h2 : (1 : ℝ) - S.r * (v.2 : ℝ) / (v.1 : ℝ)
      = ((v.1 : ℝ) - S.r * (v.2 : ℝ)) / (v.1 : ℝ) := by field_simp
  rw [h1, h2]
  have hdiv : (((v.1 : ℝ) + S.r * (v.2 : ℝ)) / (v.1 : ℝ))
      / (((v.1 : ℝ) - S.r * (v.2 : ℝ)) / (v.1 : ℝ))
      = ((v.1 : ℝ) + S.r * (v.2 : ℝ)) / ((v.1 : ℝ) - S.r * (v.2 : ℝ)) := by
    field_simp
  rw [hdiv]
  ring

/-- `p + r q = (2 r y − T₀ x)/(r − r')`. -/
theorem p_add_rq_eq (v : ℤ × ℤ) :
    (v.1 : ℝ) + S.r * (v.2 : ℝ)
      = (2 * S.r * S.Y v - (S.T0 : ℝ) * S.X v) / (S.r - rc S.T0 S.r) := by
  have hT : (S.T0 : ℝ) = S.r + rc S.T0 S.r := (r_add_rc S).symm
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  simp only [X, Y]
  rw [hT]
  field_simp
  ring

/-- `2 r y − T₀ x = (r − r')(p + r q)`. -/
theorem two_r_Y_sub_T0_X (v : ℤ × ℤ) :
    2 * S.r * S.Y v - (S.T0 : ℝ) * S.X v
      = (S.r - rc S.T0 S.r) * ((v.1 : ℝ) + S.r * (v.2 : ℝ)) := by
  have hT : (S.T0 : ℝ) = S.r + rc S.T0 S.r := (r_add_rc S).symm
  simp only [X, Y]
  rw [hT]
  ring

/-- `Q_∞ = (2r/(r−r')) Q(d)`. -/
noncomputable def Qinf (v : ℤ × ℤ) : ℝ :=
  (2 * S.r / (S.r - rc S.T0 S.r)) * (Qint S.T0 S.N0 v : ℝ)

/-- The limiting orbit weight `w_d = ((r−r')/(2r Q(d)))³ = Q_∞⁻³`. -/
noncomputable def w (v : ℤ × ℤ) : ℝ :=
  ((S.r - rc S.T0 S.r) / (2 * S.r * (Qint S.T0 S.N0 v : ℝ))) ^ 3

/-- `ε^{-2k}` written with `inv` and powers. -/
noncomputable def epsInvSq (k : ℕ) : ℝ := ((S.epsS ^ k)⁻¹) ^ 2

theorem epsS_one_le : (1 : ℝ) ≤ S.epsS := by
  have h : (1 : ℝ) < S.epsS := by simpa only [epsS] using S.heps1
  linarith

theorem epsInvSq_pos (k : ℕ) : 0 < S.epsInvSq k := by
  have hk : 0 < S.epsS ^ k := pow_pos S.epsS_pos k
  simp only [epsInvSq]
  positivity

theorem epsInvSq_le_one (k : ℕ) : S.epsInvSq k ≤ 1 := by
  simp only [epsInvSq]
  have hk : (1 : ℝ) ≤ S.epsS ^ k := one_le_pow₀ S.epsS_one_le
  have hinv : (S.epsS ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have hpos : 0 ≤ (S.epsS ^ k)⁻¹ := le_of_lt (inv_pos.mpr (pow_pos S.epsS_pos k))
  nlinarith [mul_le_mul hinv hinv hpos (by norm_num : (0:ℝ) ≤ 1)]

theorem epsInvSq_one : S.epsInvSq 1 = ((S.epsS)⁻¹) ^ 2 := by
  simp [epsInvSq]

theorem epsInvSq_succ_le (k : ℕ) : S.epsInvSq (k + 1) ≤ S.epsInvSq k := by
  simp only [epsInvSq]
  have hk : S.epsS ^ k ≤ S.epsS ^ (k + 1) := by
    rw [pow_succ]
    have hkpos : 0 < S.epsS ^ k := pow_pos S.epsS_pos k
    nlinarith [S.epsS_one_le]
  have hinv : (S.epsS ^ (k + 1))⁻¹ ≤ (S.epsS ^ k)⁻¹ :=
    inv_anti₀ (pow_pos S.epsS_pos k) hk
  have hpos1 : 0 ≤ (S.epsS ^ (k + 1))⁻¹ := le_of_lt (inv_pos.mpr (pow_pos S.epsS_pos (k+1)))
  have hpos2 : 0 ≤ (S.epsS ^ k)⁻¹ := le_of_lt (inv_pos.mpr (pow_pos S.epsS_pos k))
  nlinarith [mul_le_mul hinv hinv hpos1 hpos2]

theorem epsInvSq_one_le : S.epsInvSq 1 ≤ 1 / 4 := by
  rw [S.epsInvSq_one]
  have h2 : (2 : ℝ) ≤ S.epsS := by simpa only [epsS] using S.heps2
  have hinv : (S.epsS)⁻¹ ≤ 1 / 2 := by
    have h2' : (2 : ℝ) ≤ S.epsS := h2
    have h := (inv_le_comm₀ (a := S.epsS) (b := (1/2 : ℝ)) S.epsS_pos (by norm_num)).mpr ?_
    · exact h
    · have : (1/2 : ℝ)⁻¹ = 2 := by norm_num
      rw [this]; exact h2'
  have hpos : 0 ≤ (S.epsS)⁻¹ := le_of_lt (inv_pos.mpr S.epsS_pos)
  have hsq : (S.epsS)⁻¹ * (S.epsS)⁻¹ ≤ (1/2) * (1/2) :=
    mul_le_mul hinv hinv hpos (by norm_num)
  nlinarith [hsq]

theorem epsInvSq_le_one_div_four {k : ℕ} (hk : 1 ≤ k) : S.epsInvSq k ≤ 1 / 4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simpa using S.epsInvSq_one_le
  | succ j ih =>
    have h := S.epsInvSq_succ_le (1 + j)
    have heq : 1 + (j + 1) = (1 + j) + 1 := by omega
    rw [heq]
    exact le_trans h ih

/-- `θ_d = ½ log((2r/(r−r')) (y/x))`. -/
noncomputable def theta (v : ℤ × ℤ) : ℝ :=
  Real.log ((2 * S.r / (S.r - rc S.T0 S.r)) * (S.Y v / S.X v)) / 2

/-- `β_d = (T₀/(2r)) (x/y)`. -/
noncomputable def beta (v : ℤ × ℤ) : ℝ :=
  ((S.T0 : ℝ) / (2 * S.r)) * (S.X v / S.Y v)

/-- `δ_k = ½ log(1 − β_d ε^{-2k})`. -/
noncomputable def delta (v : ℤ × ℤ) (k : ℕ) : ℝ :=
  Real.log (1 - S.beta v * S.epsInvSq k) / 2

theorem beta_nonneg {v : ℤ × ℤ} (h : S.Chamber v) : 0 ≤ S.beta v := by
  have hX := S.X_pos_of_chamber h
  have hY := S.Y_pos_of_chamber h
  have hT : (0 : ℝ) ≤ (S.T0 : ℝ) := by exact_mod_cast S.hT0
  have hr : 0 < S.r := by linarith [S.hr1]
  simp only [beta]
  exact mul_nonneg (div_nonneg hT (by positivity)) (div_nonneg (le_of_lt hX) (le_of_lt hY))

theorem beta_lt_one {v : ℤ × ℤ} (h : S.Chamber v) : S.beta v < 1 := by
  have hX := S.X_pos_of_chamber h
  have hY := S.Y_pos_of_chamber h
  have hr : 0 < S.r := by linarith [S.hr1]
  have hq : (0 : ℝ) ≤ (v.2 : ℝ) := by
    have := h.1; exact_mod_cast (by omega : (0 : ℤ) ≤ v.2)
  have hp_add : 0 < (v.1 : ℝ) + S.r * (v.2 : ℝ) := by
    have := h.2; nlinarith
  have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
  have hkey := S.two_r_Y_sub_T0_X v
  have hpos : 0 < 2 * S.r * S.Y v - (S.T0 : ℝ) * S.X v := by
    rw [hkey]; exact mul_pos hdiff hp_add
  have hden : 0 < 2 * S.r * S.Y v := by positivity
  have hbeta : S.beta v = ((S.T0 : ℝ) * S.X v) / (2 * S.r * S.Y v) := by
    simp only [beta]; field_simp
  rw [hbeta, div_lt_one hden]
  linarith

theorem one_sub_beta_mul_epsInvSq_pos {v : ℤ × ℤ} (h : S.Chamber v) (k : ℕ) :
    0 < 1 - S.beta v * S.epsInvSq k := by
  have hb0 := S.beta_nonneg h
  have hb1 := S.beta_lt_one h
  have hu := S.epsInvSq_le_one k
  have hu0 := S.epsInvSq_pos k
  nlinarith

theorem delta_nonpos {v : ℤ × ℤ} (h : S.Chamber v) (k : ℕ) : S.delta v k ≤ 0 := by
  have hpos := S.one_sub_beta_mul_epsInvSq_pos h k
  have hle : 1 - S.beta v * S.epsInvSq k ≤ 1 := by
    have hb0 := S.beta_nonneg h
    have hu0 := S.epsInvSq_pos k
    nlinarith
  simp only [delta]
  have := Real.log_nonpos (le_of_lt hpos) hle
  linarith

theorem delta_succ_ge {v : ℤ × ℤ} (h : S.Chamber v) (k : ℕ) :
    S.delta v k ≤ S.delta v (k + 1) := by
  have hb0 := S.beta_nonneg h
  have h1 := S.one_sub_beta_mul_epsInvSq_pos h k
  have hle := S.epsInvSq_succ_le k
  have harg : 1 - S.beta v * S.epsInvSq k ≤ 1 - S.beta v * S.epsInvSq (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hle hb0]
  simp only [delta]
  have := Real.log_le_log h1 harg
  linarith

theorem delta_mono {v : ℤ × ℤ} (h : S.Chamber v) {j k : ℕ} (hjk : j ≤ k) :
    S.delta v j ≤ S.delta v k := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (S.delta_succ_ge h _)

theorem abs_delta_one_lt {v : ℤ × ℤ} (h : S.Chamber v) :
    |S.delta v 1| < Real.log S.epsS := by
  have hu0 : 0 < S.epsInvSq 1 := S.epsInvSq_pos 1
  have hu4 : S.epsInvSq 1 ≤ 1 / 4 := S.epsInvSq_one_le
  have hb0 := S.beta_nonneg h
  have hb1 := S.beta_lt_one h
  have hbu : S.beta v * S.epsInvSq 1 < S.epsInvSq 1 := by
    have := mul_lt_mul_of_pos_right hb1 hu0
    nlinarith
  have hbig : S.epsInvSq 1 < 1 - S.beta v * S.epsInvSq 1 := by linarith
  have hloglt := Real.log_lt_log hu0 hbig
  have hlogu : Real.log (S.epsInvSq 1) = -2 * Real.log S.epsS := by
    simp only [epsInvSq, pow_one, inv_pow]
    rw [Real.log_inv, Real.log_pow]
    norm_num
  rw [hlogu] at hloglt
  have hle0 : S.delta v 1 ≤ 0 := S.delta_nonpos h 1
  rw [abs_of_nonpos hle0]
  simp only [delta]
  linarith

/-- **Result 2 / equation (2.5)**: the rapidity along an orbit is affine plus a
summable drift `δ_k`. -/
theorem eta_orbit (k : ℕ) {v : ℤ × ℤ} (hC : S.Chamber v) :
    S.eta (S.M^[k] v) = (k : ℝ) * Real.log S.epsS + S.theta v + S.delta v k := by
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  have hX := S.X_pos_of_chamber hC
  have hY := S.Y_pos_of_chamber hC
  have hXk_pos : 0 < S.X (S.M^[k] v) := by
    rw [S.X_iter]
    exact mul_pos (pow_pos S.epsC'_pos k) hX
  have hXk : S.X (S.M^[k] v) ≠ 0 := ne_of_gt hXk_pos
  -- formula for Z along the orbit
  have hYX : S.Y (S.M^[k] v) / S.X (S.M^[k] v)
      = S.epsS ^ (2 * k) * (S.Y v / S.X v) := by
    rw [S.Y_iter, S.X_iter_eq_inv]
    have hE : S.epsS ≠ 0 := ne_of_gt S.epsS_pos
    have hpow : S.epsS ^ (2 * k) = S.epsS ^ k * S.epsS ^ k := by
      rw [show 2 * k = k + k by ring, pow_add]
    rw [hpow]
    field_simp
  have hZ1 : S.Z (S.M^[k] v)
      = (2 * S.r * (S.Y (S.M^[k] v) / S.X (S.M^[k] v)) - (S.T0 : ℝ))
          / (S.r - rc S.T0 S.r) := by
    have hZden : ((S.M^[k] v).1 : ℝ) - S.r * ((S.M^[k] v).2 : ℝ) = S.X (S.M^[k] v) := rfl
    simp only [Z]
    rw [S.p_add_rq_eq (S.M^[k] v), hZden]
    field_simp
  have hZ : S.Z (S.M^[k] v)
      = ((2 * S.r / (S.r - rc S.T0 S.r)) * (S.Y v / S.X v)) * S.epsS ^ (2 * k)
          * (1 - S.beta v * S.epsInvSq k) := by
    rw [hZ1, hYX]
    simp only [beta, epsInvSq]
    have hE : S.epsS ≠ 0 := ne_of_gt S.epsS_pos
    have hXne : S.X v ≠ 0 := ne_of_gt hX
    have hYne : S.Y v ≠ 0 := ne_of_gt hY
    have hrne : S.r ≠ 0 := by linarith [S.hr1]
    have hpow : S.epsS ^ (2 * k) = S.epsS ^ k * S.epsS ^ k := by
      rw [show 2 * k = k + k by ring, pow_add]
    rw [hpow]
    field_simp [hrne]
  have hApos : 0 < (2 * S.r / (S.r - rc S.T0 S.r)) * (S.Y v / S.X v) := by
    have hr : 0 < S.r := by linarith [S.hr1]
    have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
    positivity
  have hEpos : 0 < S.epsS ^ (2 * k) := pow_pos S.epsS_pos _
  have h1pos := S.one_sub_beta_mul_epsInvSq_pos hC k
  have hlog0 : S.eta (S.M^[k] v) = Real.log (S.Z (S.M^[k] v)) / 2 := rfl
  rw [hlog0, hZ]
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hApos) (ne_of_gt hEpos)) (ne_of_gt h1pos),
      Real.log_mul (ne_of_gt hApos) (ne_of_gt hEpos), Real.log_pow]
  simp only [theta, delta]
  push_cast
  ring

theorem eta_strictMono {v : ℤ × ℤ} (hC : S.Chamber v) :
    StrictMono (fun k : ℕ => S.eta (S.M^[k] v)) := by
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  intro j k hjk
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  have hd : 1 ≤ d := by omega
  show S.eta (S.M^[j] v) < S.eta (S.M^[j + d] v)
  rw [S.eta_orbit j hC, S.eta_orbit (j + d) hC]
  have hmono := S.delta_mono hC (le_add_right le_rfl : j ≤ j + d)
  have hcast : ((j + d : ℕ) : ℝ) = (j : ℝ) + (d : ℝ) := by push_cast; ring
  rw [hcast]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : (0:ℕ) < d)
  nlinarith

/-! ## 9. The counting law (equations (2.4)/(3.1)) -/

/-- Existence of a threshold index: the rapidity tends to `+∞` along an orbit. -/
theorem exists_eta_ge {v : ℤ × ℤ} (hC : S.Chamber v) (T : ℝ) :
    ∃ k : ℕ, T ≤ S.eta (S.M^[k] v) := by
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - S.theta v - S.delta v 1) / Real.log S.epsS)
  refine ⟨n + 1, ?_⟩
  have hk1 : 1 ≤ n + 1 := by omega
  have hgt : (T - S.theta v - S.delta v 1) / Real.log S.epsS < ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hkey : T - S.theta v - S.delta v 1 < ((n + 1 : ℕ) : ℝ) * Real.log S.epsS := by
    rw [div_lt_iff₀ hL] at hgt
    linarith
  have hδ : S.delta v 1 ≤ S.delta v (n + 1) := S.delta_mono hC hk1
  rw [S.eta_orbit (n + 1) hC]
  push_cast at hkey ⊢
  linarith

/-- `N_d(T) = #{k ≥ 0 : η_k < T}`, the number of orbit points below rapidity `T`. -/
noncomputable def countN (v : ℤ × ℤ) (T : ℝ) : ℕ :=
  if h : ∃ k : ℕ, T ≤ S.eta (S.M^[k] v) then Nat.find h else 0

theorem countN_spec {v : ℤ × ℤ} (hC : S.Chamber v) (T : ℝ) :
    T ≤ S.eta (S.M^[S.countN v T] v) := by
  have h := S.exists_eta_ge hC T
  simp only [countN, dif_pos h]
  exact Nat.find_spec h

theorem eta_lt_iff_lt_countN {v : ℤ × ℤ} (hC : S.Chamber v) (T : ℝ) (k : ℕ) :
    S.eta (S.M^[k] v) < T ↔ k < S.countN v T := by
  have h := S.exists_eta_ge hC T
  have hunf : S.countN v T = Nat.find h := by simp only [countN, dif_pos h]
  rw [hunf]
  constructor
  · intro hk
    by_contra hle
    push Not at hle
    have hmono := S.eta_strictMono hC
    have h1 : S.eta (S.M^[Nat.find h] v) ≤ S.eta (S.M^[k] v) := hmono.monotone hle
    have h2 := Nat.find_spec h
    linarith
  · intro hk
    exact not_le.mp (Nat.find_min h hk)

/-- **The counting law**: `N_d(T) − (T−θ_d)/log ε ∈ [0, 1 + |δ_1|/log ε]`. -/
theorem count_bounds {v : ℤ × ℤ} (hC : S.Chamber v) {T : ℝ} (hT : S.theta v ≤ T) :
    0 ≤ (S.countN v T : ℝ) - (T - S.theta v) / Real.log S.epsS ∧
      (S.countN v T : ℝ) - (T - S.theta v) / Real.log S.epsS
        ≤ 1 + |S.delta v 1| / Real.log S.epsS := by
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  have hδabs : |S.delta v 1| < Real.log S.epsS := S.abs_delta_one_lt hC
  set L : ℝ := Real.log S.epsS with hLdef
  set X : ℝ := (T - S.theta v) / L with hXdef
  have hXnonneg : 0 ≤ X := div_nonneg (by linarith) (le_of_lt hL)
  have hXL : X * L = T - S.theta v := by
    simp only [X]; field_simp
  -- floor of X
  have hfloor0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr hXnonneg
  set M : ℕ := ⌊X⌋.toNat with hMdef
  have hMcast : (M : ℝ) = (⌊X⌋ : ℝ) := by
    have hz : ((⌊X⌋.toNat : ℕ) : ℤ) = ⌊X⌋ := Int.toNat_of_nonneg hfloor0
    have := congrArg (fun z : ℤ => (z : ℝ)) hz
    simpa only [Int.cast_natCast] using this
  have hMle : (M : ℝ) ≤ X := by
    rw [hMcast]; exact Int.floor_le X
  have hXlt : X < (M : ℝ) + 1 := by
    rw [hMcast]; exact Int.lt_floor_add_one X
  set N : ℕ := S.countN v T with hNdef
  -- all k < M are counted
  have hbelow : ∀ k : ℕ, k < M → S.eta (S.M^[k] v) < T := by
    intro k hk
    have hkM : ((k : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ M)
    have hkL : ((k : ℕ) : ℝ) * L ≤ ((M : ℝ) - 1) * L := by
      have : (k : ℝ) ≤ (M : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_right this (le_of_lt hL)
    have hδk : S.delta v k ≤ 0 := S.delta_nonpos hC k
    rw [S.eta_orbit k hC]
    nlinarith
  have hMN : M ≤ N := by
    by_contra hcon
    push Not at hcon
    have h1 := hbelow N (by omega)
    have h2 := S.countN_spec hC T
    linarith
  have hgeX : X ≤ (N : ℝ) := by
    by_cases hXM : X ≤ (M : ℝ)
    · have hXeq : X = (M : ℝ) := le_antisymm hXM hMle
      rw [hXeq]; exact_mod_cast hMN
    · push Not at hXM
      have hηM : S.eta (S.M^[M] v) < T := by
        rw [S.eta_orbit M hC]
        have hδM : S.delta v M ≤ 0 := S.delta_nonpos hC M
        have hlt : (M : ℝ) * L < X * L := mul_lt_mul_of_pos_right hXM hL
        nlinarith
      have hMN' : M < N := (S.eta_lt_iff_lt_countN hC T M).mp hηM
      have h1 : ((M : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN'
      have h2 : X < ((M : ℕ) + 1 : ℝ) := by push_cast; linarith
      linarith
  -- upper bound
  have hupper2 : N ≤ M + 2 := by
    by_contra hcon
    push Not at hcon
    have hη : S.eta (S.M^[M + 2] v) < T :=
      (S.eta_lt_iff_lt_countN hC T (M + 2)).mpr (by omega)
    have hspec := S.countN_spec hC T
    have hδ : S.delta v 1 ≤ S.delta v (M + 2) := S.delta_mono hC (by omega)
    have hgt : T < S.eta (S.M^[M + 2] v) := by
      rw [S.eta_orbit (M + 2) hC]
      push_cast
      have hgap : (1 : ℝ) < ((M : ℝ) + 2) - X := by linarith
      have hmul : L < (((M : ℝ) + 2) - X) * L := by nlinarith
      have hδ1 : -|S.delta v 1| ≤ S.delta v 1 := neg_abs_le _
      nlinarith
    linarith
  have hupper : (N : ℝ) - X ≤ 1 + |S.delta v 1| / L := by
    by_cases hN : N ≤ M + 1
    · have h1 : (N : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hN
      have h2 : (N : ℝ) - X ≤ 1 := by linarith
      have h3 : 0 ≤ |S.delta v 1| / L := div_nonneg (abs_nonneg _) (le_of_lt hL)
      linarith
    · push Not at hN
      have hNeq : N = M + 2 := by omega
      have hη : S.eta (S.M^[M + 1] v) < T :=
        (S.eta_lt_iff_lt_countN hC T (M + 1)).mpr (by omega)
      rw [S.eta_orbit (M + 1) hC] at hη
      push_cast at hη
      have hδlt : S.delta v (M + 1) < (X - (M : ℝ) - 1) * L := by
        nlinarith
      have hδmono : S.delta v 1 ≤ S.delta v (M + 1) := S.delta_mono hC (by omega)
      have hδnonpos1 : S.delta v 1 ≤ 0 := S.delta_nonpos hC 1
      have hδnonpos2 : S.delta v (M + 1) ≤ 0 := S.delta_nonpos hC (M + 1)
      have habs : |S.delta v (M + 1)| ≤ |S.delta v 1| := by
        rw [abs_of_nonpos hδnonpos2, abs_of_nonpos hδnonpos1]; linarith
      have hXfrac : X - (M : ℝ) < 1 := by linarith
      have hbig : (1 - (X - (M : ℝ))) * L < |S.delta v 1| := by
        have h1 : (1 - (X - (M : ℝ))) * L < -S.delta v (M + 1) := by
          have : (X - (M : ℝ) - 1) * L = -((1 - (X - (M : ℝ))) * L) := by ring
          linarith
        rw [← abs_of_nonpos hδnonpos2] at h1
        exact lt_of_lt_of_le h1 habs
      have hdiv : 1 - (X - (M : ℝ)) < |S.delta v 1| / L := by
        rw [lt_div_iff₀ hL]; linarith
      have hNX : (N : ℝ) - X = 1 + (1 - (X - (M : ℝ))) := by
        rw [hNeq]; push_cast; ring
      rw [hNX]
      linarith
  exact ⟨by linarith, hupper⟩


/-! ## 10. Summability on the fundamental domain -/

/-- `ρ = u/c` (the slope of the boundary of the fundamental domain). -/
noncomputable def rho : ℝ := (S.uu : ℝ) / (S.c : ℝ)

/-- `c₀ = ρ − r > 0`. -/
noncomputable def c0 : ℝ := S.rho - S.r

/-- `c₂ = 1 − r/ρ > 0`. -/
noncomputable def c2 : ℝ := 1 - S.r / S.rho

theorem rho_gt_r : S.r < S.rho := by
  have hcR : (0 : ℝ) < (S.c : ℝ) := by exact_mod_cast S.hc
  have hu := S.uu_sub_cr
  simp only [rho]
  rw [lt_div_iff₀ hcR]
  have hr : (0 : ℝ) < S.r := by linarith [S.hr1]
  -- u - c r = ε' > 0
  nlinarith [S.epsC'_pos]

theorem rho_pos : 0 < S.rho := by
  have hr : 0 < S.r := by linarith [S.hr1]
  linarith [S.rho_gt_r]

theorem c0_pos : 0 < S.c0 := by
  simp only [c0]; linarith [S.rho_gt_r]

theorem c2_pos : 0 < S.c2 := by
  simp only [c2]
  have hr := S.rho_gt_r
  have hrho := S.rho_pos
  rw [sub_pos, div_lt_one hrho]
  exact hr

theorem fund_q_pos {d : ℤ × ℤ} (hd : S.Fund d) : 0 < (d.2 : ℝ) := by
  have := hd.1
  exact_mod_cast (by omega : (0 : ℤ) < d.2)

theorem fund_p_ge_rho {d : ℤ × ℤ} (hd : S.Fund d) : S.rho * (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hcR : (0 : ℝ) < (S.c : ℝ) := by exact_mod_cast S.hc
  have hpq : (S.uu : ℝ) * (d.2 : ℝ) ≤ (S.c : ℝ) * (d.1 : ℝ) := by exact_mod_cast hd.2
  simp only [rho]
  rw [div_mul_eq_mul_div, div_le_iff₀ hcR]
  linarith [hpq]

theorem fund_p_pos {d : ℤ × ℤ} (hd : S.Fund d) : 0 < (d.1 : ℝ) := by
  have hq := S.fund_q_pos hd
  have h := S.fund_p_ge_rho hd
  have hr := S.rho_pos
  nlinarith

theorem fund_x_ge_c0 {d : ℤ × ℤ} (hd : S.Fund d) : S.c0 * (d.2 : ℝ) ≤ S.X d := by
  have h := S.fund_p_ge_rho hd
  simp only [c0, X]
  nlinarith

theorem fund_x_ge_c2 {d : ℤ × ℤ} (hd : S.Fund d) : S.c2 * (d.1 : ℝ) ≤ S.X d := by
  have hp := S.fund_p_pos hd
  have hq_le : (d.2 : ℝ) ≤ (d.1 : ℝ) / S.rho := by
    rw [le_div_iff₀ S.rho_pos]
    linarith [S.fund_p_ge_rho hd]
  have hr0 : 0 < S.r := by linarith [S.hr1]
  have h1 : S.r * (d.2 : ℝ) ≤ S.r * ((d.1 : ℝ) / S.rho) :=
    mul_le_mul_of_nonneg_left hq_le (le_of_lt hr0)
  have h2 : S.r * ((d.1 : ℝ) / S.rho) = (S.r / S.rho) * (d.1 : ℝ) := by ring
  simp only [c2, X]
  linarith

theorem fund_y_ge_x {d : ℤ × ℤ} (hd : S.Fund d) : S.X d ≤ S.Y d := by
  have hdiff : 0 ≤ S.r - rc S.T0 S.r := by linarith [S.hconj]
  have hq := le_of_lt (S.fund_q_pos hd)
  simp only [X, Y]
  nlinarith [mul_nonneg hdiff hq]

theorem fund_Q_ge_x_sq {d : ℤ × ℤ} (hd : S.Fund d) :
    (S.X d) ^ 2 ≤ (Qint S.T0 S.N0 d : ℝ) := by
  rw [S.Qint_eq]
  have hX : 0 ≤ S.X d := le_of_lt (S.X_pos_of_chamber (S.fund_chamber hd))
  have hYX := S.fund_y_ge_x hd
  nlinarith [mul_le_mul_of_nonneg_left hYX hX]

theorem fund_Q_pos {d : ℤ × ℤ} (hd : S.Fund d) : 0 < (Qint S.T0 S.N0 d : ℝ) := by
  have hX := S.X_pos_of_chamber (S.fund_chamber hd)
  have h := S.fund_Q_ge_x_sq hd
  nlinarith [sq_pos_of_pos hX]

theorem fund_Q_ge_c0c2 {d : ℤ × ℤ} (hd : S.Fund d) :
    S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ) ≤ (Qint S.T0 S.N0 d : ℝ) := by
  have hx1 := S.fund_x_ge_c0 hd
  have hx2 := S.fund_x_ge_c2 hd
  have hp := S.fund_p_pos hd
  have hq := S.fund_q_pos hd
  have hpos : 0 ≤ S.c2 * (d.1 : ℝ) := by
    have := S.c2_pos; positivity
  have hmul : (S.c0 * (d.2 : ℝ)) * (S.c2 * (d.1 : ℝ)) ≤ (S.X d) * (S.X d) :=
    mul_le_mul hx1 hx2 hpos (le_of_lt (S.X_pos_of_chamber (S.fund_chamber hd)))
  have hsq := S.fund_Q_ge_x_sq hd
  nlinarith [hmul, hsq]

/-- The `|n|⁻³` summand, summable over `ℤ`. -/
noncomputable def gp (n : ℤ) : ℝ := |(n : ℝ)|⁻¹ ^ 3

theorem summable_gp : Summable gp := by
  have h1 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have h2 : Summable (fun n : ℤ => |1 / (n : ℝ) ^ 3|) := h1.abs
  refine h2.congr ?_
  intro n
  simp only [gp]
  rw [abs_div, abs_one, abs_pow]
  simp [inv_pow]

theorem gp_nonneg (n : ℤ) : 0 ≤ gp n := by
  simp only [gp]; positivity

theorem summable_gp_mul (C : ℝ) :
    Summable (fun v : ℤ × ℤ => C * gp v.1 * gp v.2) := by
  have h := summable_gp
  have hpos : Summable (fun v : ℤ × ℤ => gp v.1 * gp v.2) := by
    rw [summable_prod_of_nonneg (f := fun v : ℤ × ℤ => gp v.1 * gp v.2)
      (by intro v; exact mul_nonneg (gp_nonneg v.1) (gp_nonneg v.2))]
    constructor
    · intro p
      exact h.mul_left (gp p)
    · have hfun : (fun p : ℤ => ∑' q : ℤ, gp p * gp q)
          = fun p : ℤ => gp p * (∑' q : ℤ, gp q) := by
        funext p
        rw [tsum_mul_left]
      rw [hfun]
      exact h.mul_right _
  have hC : Summable (fun v : ℤ × ℤ => C * (gp v.1 * gp v.2)) := hpos.mul_left C
  exact hC.congr (fun v => by ring)

theorem gp_eq_inv_cube {n : ℤ} (hn : 0 < (n : ℝ)) : gp n = ((n : ℝ)⁻¹) ^ 3 := by
  simp only [gp, abs_of_pos hn]

/-- Constant in the weight majorant. -/
noncomputable def Cw : ℝ :=
  ((S.r - rc S.T0 S.r) / (2 * S.r)) ^ 3 * ((S.c0 * S.c2)⁻¹) ^ 3

/-- Constant in the `x^{-6}` majorant. -/
noncomputable def C6 : ℝ := ((S.c0 * S.c2)⁻¹) ^ 3

theorem Cw_nonneg : 0 ≤ S.Cw := by
  simp only [Cw]
  apply mul_nonneg
  · apply pow_nonneg
    have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
    have hr : 0 < S.r := by linarith [S.hr1]
    positivity
  · exact pow_nonneg (inv_nonneg.mpr (le_of_lt (mul_pos S.c0_pos S.c2_pos))) 3

theorem C6_nonneg : 0 ≤ S.C6 := by
  simp only [C6]
  exact pow_nonneg (inv_nonneg.mpr (le_of_lt (mul_pos S.c0_pos S.c2_pos))) 3

theorem fund_w_le {d : ℤ × ℤ} (hd : S.Fund d) :
    S.w d ≤ S.Cw * gp d.1 * gp d.2 := by
  have hp := S.fund_p_pos hd
  have hq := S.fund_q_pos hd
  have hQ := S.fund_Q_pos hd
  have hQge := S.fund_Q_ge_c0c2 hd
  have hbase : 0 < S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ) := by
    have := S.c0_pos; have := S.c2_pos; positivity
  have hw_eq : S.w d
      = ((S.r - rc S.T0 S.r) / (2 * S.r)) ^ 3 * ((Qint S.T0 S.N0 d : ℝ)⁻¹) ^ 3 := by
    simp only [w]
    rw [div_pow, mul_pow]
    field_simp
  have hinv : (Qint S.T0 S.N0 d : ℝ)⁻¹ ≤ (S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹ :=
    inv_anti₀ hbase hQge
  have hcube : ((Qint S.T0 S.N0 d : ℝ)⁻¹) ^ 3
      ≤ ((S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hQ)) hinv 3
  have hK : 0 ≤ ((S.r - rc S.T0 S.r) / (2 * S.r)) ^ 3 := by
    apply pow_nonneg
    have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
    have hr : 0 < S.r := by linarith [S.hr1]
    positivity
  have h1 : S.w d ≤ ((S.r - rc S.T0 S.r) / (2 * S.r)) ^ 3
      * ((S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹) ^ 3 := by
    rw [hw_eq]; exact mul_le_mul_of_nonneg_left hcube hK
  have h2 : ((S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹) ^ 3
      = ((S.c0 * S.c2)⁻¹) ^ 3 * ((d.1 : ℝ)⁻¹) ^ 3 * ((d.2 : ℝ)⁻¹) ^ 3 := by
    have hc0 := S.c0_pos; have hc2 := S.c2_pos
    field_simp
  rw [h2] at h1
  have hgp1 := gp_eq_inv_cube hp
  have hgp2 := gp_eq_inv_cube hq
  rw [hgp1, hgp2]
  simpa only [Cw, mul_assoc] using h1

theorem fund_x_inv6_le {d : ℤ × ℤ} (hd : S.Fund d) :
    (S.X d)⁻¹ ^ 6 ≤ S.C6 * gp d.1 * gp d.2 := by
  have hp := S.fund_p_pos hd
  have hq := S.fund_q_pos hd
  have hX := S.X_pos_of_chamber (S.fund_chamber hd)
  have hQge := S.fund_Q_ge_c0c2 hd
  have hx1 := S.fund_x_ge_c0 hd
  have hx2 := S.fund_x_ge_c2 hd
  have hbase : 0 < S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ) := by
    have := S.c0_pos; have := S.c2_pos; positivity
  have hXsq : S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ) ≤ (S.X d) ^ 2 := by
    have hpos : 0 ≤ S.c2 * (d.1 : ℝ) := by have := S.c2_pos; positivity
    have hmul : (S.c0 * (d.2 : ℝ)) * (S.c2 * (d.1 : ℝ)) ≤ (S.X d) * (S.X d) :=
      mul_le_mul hx1 hx2 hpos (le_of_lt hX)
    nlinarith [hmul]
  have hbase_le_Xsq : 0 < (S.X d) ^ 2 := sq_pos_of_pos hX
  have hinv : ((S.X d) ^ 2)⁻¹ ≤ (S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹ :=
    inv_anti₀ hbase hXsq
  have hcube : (((S.X d) ^ 2)⁻¹) ^ 3 ≤ ((S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hbase_le_Xsq)) hinv 3
  have hx6 : (S.X d)⁻¹ ^ 6 = (((S.X d) ^ 2)⁻¹) ^ 3 := by
    rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, inv_pow]
  rw [hx6]
  have h2 : ((S.c0 * S.c2 * (d.1 : ℝ) * (d.2 : ℝ))⁻¹) ^ 3
      = ((S.c0 * S.c2)⁻¹) ^ 3 * ((d.1 : ℝ)⁻¹) ^ 3 * ((d.2 : ℝ)⁻¹) ^ 3 := by
    have hc0 := S.c0_pos; have hc2 := S.c2_pos
    field_simp
  rw [h2] at hcube
  have hgp1 := gp_eq_inv_cube hp
  have hgp2 := gp_eq_inv_cube hq
  rw [hgp1, hgp2]
  simpa only [C6, mul_assoc] using hcube

theorem summable_fund_w : Summable (fun d : {d : ℤ × ℤ // S.Fund d} => S.w d.1) := by
  have hmaj := summable_gp_mul S.Cw
  have h1 : Summable (fun v : ℤ × ℤ => if S.Fund v then S.w v else 0) := by
    apply Summable.of_nonneg_of_le
    · intro v
      split_ifs with h
      · -- w ≥ 0
        have hQ := S.fund_Q_pos h
        have hr : 0 < S.r := by linarith [S.hr1]
        have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
        have hw : S.w v = ((S.r - rc S.T0 S.r) / (2 * S.r * (Qint S.T0 S.N0 v : ℝ))) ^ 3 := rfl
        rw [hw]; positivity
      · exact le_rfl
    · intro v
      split_ifs with h
      · exact S.fund_w_le h
      · exact mul_nonneg (mul_nonneg S.Cw_nonneg (gp_nonneg _)) (gp_nonneg _)
    · exact hmaj
  have h2 := h1.subtype (fun d : ℤ × ℤ => S.Fund d)
  refine h2.congr (fun d => ?_)
  simp only [Function.comp_apply, d.2, if_true]

theorem summable_fund_x_inv6 :
    Summable (fun d : {d : ℤ × ℤ // S.Fund d} => (S.X d.1)⁻¹ ^ 6) := by
  have hmaj := summable_gp_mul S.C6
  have h1 : Summable (fun v : ℤ × ℤ => if S.Fund v then (S.X v)⁻¹ ^ 6 else 0) := by
    apply Summable.of_nonneg_of_le
    · intro v
      split_ifs with h
      · have hX := S.X_pos_of_chamber (S.fund_chamber h)
        have : (0:ℝ) < S.X v := hX
        positivity
      · exact le_rfl
    · intro v
      split_ifs with h
      · exact S.fund_x_inv6_le h
      · exact mul_nonneg (mul_nonneg S.C6_nonneg (gp_nonneg _)) (gp_nonneg _)
    · exact hmaj
  have h2 := h1.subtype (fun d : ℤ × ℤ => S.Fund d)
  refine h2.congr (fun d => ?_)
  simp only [Function.comp_apply, d.2, if_true]


/-! ## 11. The drift bound and summability of the drift -/

theorem qmod_pos_of_chamber {v : ℤ × ℤ} (h : S.Chamber v) : 0 < S.qmod v := by
  rw [S.qmod_eq]
  have hX := S.X_pos_of_chamber h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have := h.1; exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hr : 0 < S.r := by linarith [S.hr1]
  have hp : 0 < (v.1 : ℝ) := by have := h.2; nlinarith
  apply mul_pos hX
  nlinarith

theorem eta_pos_of_chamber {v : ℤ × ℤ} (h : S.Chamber v) : 0 < S.eta v := by
  have hZ := S.one_le_Z h
  have hX := S.X_pos_of_chamber h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have := h.1; exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hr : 0 < S.r := by linarith [S.hr1]
  have hZgt : 1 < S.Z v := by
    have hnum : (v.1 : ℝ) + S.r * (v.2 : ℝ) > (v.1 : ℝ) - S.r * (v.2 : ℝ) := by
      nlinarith [mul_pos hr hq]
    have hX' : 0 < (v.1 : ℝ) - S.r * (v.2 : ℝ) := by simpa only [X] using hX
    simp only [Z]
    rw [one_lt_div hX']
    linarith
  simp only [eta]
  exact div_pos (Real.log_pos hZgt) (by norm_num)

theorem qmod_iter_eq (k : ℕ) {d : ℤ × ℤ} (hd : S.Fund d) :
    S.qmod (S.M^[k] d) = S.Qinf d * (1 - S.beta d * S.epsInvSq k) := by
  have hC := S.fund_chamber hd
  have hX := S.X_pos_of_chamber hC
  have hY := S.Y_pos_of_chamber hC
  have hQ := S.fund_Q_pos hd
  have hr : 0 < S.r := by linarith [S.hr1]
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  have hQXY := S.Qint_eq d
  have hT := (S.r_add_rc).symm
  rw [S.qmod_iter]
  simp only [Qinf, beta, epsInvSq, hQXY, hT]
  field_simp [ne_of_gt hX, ne_of_gt hY, ne_of_gt hr, hne]

theorem w_eq_Qinf_inv_cube {d : ℤ × ℤ} (hd : S.Fund d) :
    S.w d = (S.Qinf d)⁻¹ ^ 3 := by
  have hQ := S.fund_Q_pos hd
  have hr : 0 < S.r := by linarith [S.hr1]
  have hne : S.r - rc S.T0 S.r ≠ 0 := by linarith [S.hconj]
  simp only [w, Qinf]
  field_simp [ne_of_gt hQ, ne_of_gt hr, hne]

theorem one_sub_beta_mul_epsInvSq_le_one {d : ℤ × ℤ} (hd : S.Fund d) (k : ℕ) :
    1 - S.beta d * S.epsInvSq k ≤ 1 := by
  have hb0 := S.beta_nonneg (S.fund_chamber hd)
  have hu0 := S.epsInvSq_pos k
  nlinarith

theorem drift_nonneg {d : ℤ × ℤ} (hd : S.Fund d) (k : ℕ) :
    0 ≤ (S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d := by
  have hpos := S.qmod_pos_of_chamber (S.iter_chamber (S.fund_chamber hd) k)
  have hqeq := S.qmod_iter_eq k hd
  have hle1 := S.one_sub_beta_mul_epsInvSq_le_one hd k
  have hQinfpos : 0 < S.Qinf d := by
    have hQ := S.fund_Q_pos hd
    simp only [Qinf]
    have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
    have hr : 0 < S.r := by linarith [S.hr1]
    positivity
  have hle : S.qmod (S.M^[k] d) ≤ S.Qinf d := by
    rw [hqeq]
    nlinarith [mul_le_mul_of_nonneg_left hle1 (le_of_lt hQinfpos)]
  have hinv : (S.Qinf d)⁻¹ ≤ (S.qmod (S.M^[k] d))⁻¹ := inv_anti₀ hpos hle
  have hcube : ((S.Qinf d)⁻¹) ^ 3 ≤ ((S.qmod (S.M^[k] d))⁻¹) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hQinfpos)) hinv 3
  rw [S.w_eq_Qinf_inv_cube hd]
  linarith

/-- Elementary inequality: `(1−t)⁻³ − 1 ≤ 10 t` for `0 ≤ t ≤ 1/4`. -/
theorem one_sub_inv_cube_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    (1 - t)⁻¹ ^ 3 - 1 ≤ 10 * t := by
  have h1t : 0 < 1 - t := by linarith
  have hmul : ((1 - t)⁻¹ ^ 3 - 1) * (1 - t) ^ 3 = 1 - (1 - t) ^ 3 := by
    field_simp
  have hdiff : 10 * t * (1 - t) ^ 3 - (1 - (1 - t) ^ 3)
      = t * (7 - 27 * t + 29 * t ^ 2 - 10 * t ^ 3) := by ring
  have hpoly : 0 ≤ 7 - 27 * t + 29 * t ^ 2 - 10 * t ^ 3 := by
    have h1 : 7 - 27 * t ≥ 1 / 4 := by linarith
    have h2 : 29 - 10 * t ≥ 0 := by linarith
    have h3 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hnonneg : 0 ≤ t * (7 - 27 * t + 29 * t ^ 2 - 10 * t ^ 3) := mul_nonneg ht0 hpoly
  have hle : 1 - (1 - t) ^ 3 ≤ 10 * t * (1 - t) ^ 3 := by linarith
  rw [← hmul] at hle
  exact le_of_mul_le_mul_right hle (pow_pos h1t 3)

/-- The drift constant. -/
noncomputable def Cdr : ℝ := 1 + 10 * ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3

theorem Cdr_ge_one : 1 ≤ S.Cdr := by
  simp only [Cdr]
  have hpos : 0 < 2 * S.r / (S.r - rc S.T0 S.r) := by
    have hr : 0 < S.r := by linarith [S.hr1]
    have hd : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
    positivity
  have : 0 ≤ ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 :=
    pow_nonneg (inv_nonneg.mpr (le_of_lt hpos)) 3
  linarith

theorem Cdr_nonneg : 0 ≤ S.Cdr := le_trans zero_le_one S.Cdr_ge_one

theorem one_le_epsInvSq_zero : S.epsInvSq 0 = 1 := by simp [epsInvSq]

/-- The pointwise drift bound (3.7) of `kk-rphi-cone-sums.md`. -/
theorem drift_bound {d : ℤ × ℤ} (hd : S.Fund d) (k : ℕ) :
    (S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d
      ≤ S.Cdr * S.epsInvSq k * (S.X d)⁻¹ ^ 6 := by
  have hC := S.fund_chamber hd
  have hX := S.X_pos_of_chamber hC
  have hQ := S.fund_Q_pos hd
  have hr : 0 < S.r := by linarith [S.hr1]
  have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
  have hqeq := S.qmod_iter_eq k hd
  have hQinf_eq : S.Qinf d = (2 * S.r / (S.r - rc S.T0 S.r)) * (Qint S.T0 S.N0 d : ℝ) := rfl
  have hApos : 0 < 2 * S.r / (S.r - rc S.T0 S.r) := by positivity
  have hQinf_ge : (2 * S.r / (S.r - rc S.T0 S.r)) * (S.X d) ^ 2 ≤ S.Qinf d := by
    rw [hQinf_eq]
    exact mul_le_mul_of_nonneg_left (S.fund_Q_ge_x_sq hd) (le_of_lt hApos)
  have hQinf_pos : 0 < S.Qinf d := by
    rw [hQinf_eq]
    have hx2 : 0 < (S.X d) ^ 2 := sq_pos_of_pos hX
    nlinarith [mul_pos hApos hx2]
  have hQinf_inv_bound : (S.Qinf d)⁻¹ ^ 3
      ≤ ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 * (S.X d)⁻¹ ^ 6 := by
    have hbase : 0 < (2 * S.r / (S.r - rc S.T0 S.r)) * (S.X d) ^ 2 := by
      have := sq_pos_of_pos hX; positivity
    have hinv := inv_anti₀ hbase hQinf_ge
    have hcube := pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hQinf_pos)) hinv 3
    have h1 : (((2 * S.r / (S.r - rc S.T0 S.r)) * (S.X d) ^ 2)⁻¹) ^ 3
        = ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 * ((S.X d)⁻¹) ^ 6 := by
      rw [mul_inv, mul_pow]
      rw [show ((S.X d) ^ 2)⁻¹ ^ 3 = (S.X d)⁻¹ ^ 6 by
        rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, ← inv_pow]]
    rw [h1] at hcube
    exact hcube
  have hkey : (S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d
      = (S.Qinf d)⁻¹ ^ 3 * ((1 - S.beta d * S.epsInvSq k)⁻¹ ^ 3 - 1) := by
    rw [hqeq, S.w_eq_Qinf_inv_cube hd]
    have h1t : 0 < 1 - S.beta d * S.epsInvSq k := S.one_sub_beta_mul_epsInvSq_pos hC k
    rw [mul_inv]
    field_simp [ne_of_gt hQinf_pos, ne_of_gt h1t]
  by_cases hk : k = 0
  · subst hk
    -- k = 0: `e ≤ q_mod(d)⁻³ ≤ x⁻⁶`
    have hnonneg : 0 ≤ (S.Qinf d)⁻¹ ^ 3 := by positivity
    have hw : S.w d = (S.Qinf d)⁻¹ ^ 3 := S.w_eq_Qinf_inv_cube hd
    have h1 : (S.qmod (S.M^[0] d))⁻¹ ^ 3 - S.w d ≤ (S.qmod d)⁻¹ ^ 3 := by
      simp only [Function.iterate_zero_apply]
      linarith
    have h2 : (S.qmod d)⁻¹ ^ 3 ≤ (S.X d)⁻¹ ^ 6 := by
      have hXle : S.X d ≤ (d.1 : ℝ) + S.r * (d.2 : ℝ) := by
        simp only [X]
        have hq := S.fund_q_pos hd
        nlinarith [mul_pos hr hq]
      have hqmod_ge : (S.X d) ^ 2 ≤ S.qmod d := by
        rw [S.qmod_eq]
        have hmul := mul_le_mul_of_nonneg_left hXle (le_of_lt hX)
        nlinarith [hmul]
      have hbase : 0 < (S.X d) ^ 2 := sq_pos_of_pos hX
      have hinv := inv_anti₀ hbase hqmod_ge
      have hqpos' : 0 < S.qmod d := S.qmod_pos_of_chamber hC
      have hcube := pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hqpos')) hinv 3
      have hx6 : ((S.X d) ^ 2)⁻¹ ^ 3 = (S.X d)⁻¹ ^ 6 := by
        rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, ← inv_pow]
      rw [hx6] at hcube
      exact hcube
    have h3 : (S.X d)⁻¹ ^ 6 ≤ S.Cdr * S.epsInvSq 0 * (S.X d)⁻¹ ^ 6 := by
      have he : S.epsInvSq 0 = 1 := S.one_le_epsInvSq_zero
      rw [he, mul_one]
      have hx6 : 0 ≤ (S.X d)⁻¹ ^ 6 := by positivity
      nlinarith [S.Cdr_ge_one, hx6]
    exact le_trans h1 (le_trans h2 h3)
  · have hk1 : 1 ≤ k := by omega
    rw [hkey]
    have hu4 : S.epsInvSq k ≤ 1 / 4 := S.epsInvSq_le_one_div_four hk1
    have hu0 : 0 < S.epsInvSq k := S.epsInvSq_pos k
    have hβ0 := S.beta_nonneg hC
    have hβ1 := S.beta_lt_one hC
    have ht0 : 0 ≤ S.beta d * S.epsInvSq k := mul_nonneg hβ0 (le_of_lt hu0)
    have ht1 : S.beta d * S.epsInvSq k ≤ 1 / 4 := by
      have : S.beta d * S.epsInvSq k ≤ 1 * S.epsInvSq k := by
        nlinarith
      linarith
    have hbr := one_sub_inv_cube_le (S.beta d * S.epsInvSq k) ht0 ht1
    have hQinv_nonneg : 0 ≤ (S.Qinf d)⁻¹ ^ 3 := by positivity
    have hstep1 : (S.Qinf d)⁻¹ ^ 3 * ((1 - S.beta d * S.epsInvSq k)⁻¹ ^ 3 - 1)
        ≤ (S.Qinf d)⁻¹ ^ 3 * (10 * (S.beta d * S.epsInvSq k)) :=
      mul_le_mul_of_nonneg_left hbr hQinv_nonneg
    have hstep2 : S.beta d * S.epsInvSq k ≤ S.epsInvSq k := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hβ1) (le_of_lt hu0)
      linarith
    have hstep3 : (S.Qinf d)⁻¹ ^ 3 * (10 * (S.beta d * S.epsInvSq k))
        ≤ 10 * S.epsInvSq k * ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 * (S.X d)⁻¹ ^ 6 := by
      have h1 : (S.Qinf d)⁻¹ ^ 3 * (10 * (S.beta d * S.epsInvSq k))
          ≤ (S.Qinf d)⁻¹ ^ 3 * (10 * S.epsInvSq k) := by
        apply mul_le_mul_of_nonneg_left _ hQinv_nonneg
        nlinarith [S.epsInvSq_pos k]
      have h2 : (S.Qinf d)⁻¹ ^ 3 * (10 * S.epsInvSq k)
          ≤ (((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 * (S.X d)⁻¹ ^ 6) * (10 * S.epsInvSq k) :=
        mul_le_mul_of_nonneg_right hQinf_inv_bound (by positivity)
      nlinarith [h1, h2]
    have hCdr_ge : 10 * ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 ≤ S.Cdr := by
      simp only [Cdr]; linarith
    have hfinal : 10 * S.epsInvSq k * ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3 * (S.X d)⁻¹ ^ 6
        ≤ S.Cdr * S.epsInvSq k * (S.X d)⁻¹ ^ 6 := by
      have hx : 0 ≤ (S.X d)⁻¹ ^ 6 := by positivity
      have hu : 0 ≤ S.epsInvSq k := le_of_lt hu0
      have h1 : 10 * S.epsInvSq k * ((2 * S.r / (S.r - rc S.T0 S.r))⁻¹) ^ 3
          ≤ S.Cdr * S.epsInvSq k := by
        have := mul_le_mul_of_nonneg_right hCdr_ge hu
        linarith
      exact mul_le_mul_of_nonneg_right h1 hx
    exact le_trans hstep1 (le_trans hstep3 hfinal)

theorem epsInvSq_eq_pow (k : ℕ) : S.epsInvSq k = ((S.epsS ^ 2)⁻¹) ^ k := by
  simp only [epsInvSq]
  rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  congr 1
  ring

theorem summable_epsInvSq : Summable S.epsInvSq := by
  have h2 : (2 : ℝ) ≤ S.epsS := by simpa only [epsS] using S.heps2
  have hr0 : 0 ≤ (S.epsS ^ 2)⁻¹ := by positivity
  have hr1 : (S.epsS ^ 2)⁻¹ < 1 := by
    have hpos : 0 < S.epsS ^ 2 := by positivity
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  have h := summable_geometric_of_lt_one hr0 hr1
  exact h.congr (fun k => (S.epsInvSq_eq_pow k).symm)

theorem summable_drift_fun :
    Summable (fun p : ℕ × {d : ℤ × ℤ // S.Fund d} =>
      (S.qmod (S.M^[p.1] p.2.1))⁻¹ ^ 3 - S.w p.2.1) := by
  have hu := S.summable_epsInvSq
  have hx6 := S.summable_fund_x_inv6
  have hmaj : Summable (fun p : ℕ × {d : ℤ × ℤ // S.Fund d} =>
      S.Cdr * S.epsInvSq p.1 * (S.X p.2.1)⁻¹ ^ 6) := by
    have h := Summable.mul_of_nonneg hu hx6
      (fun k => le_of_lt (S.epsInvSq_pos k))
      (fun d => by
        have hX := S.X_pos_of_chamber (S.fund_chamber d.2)
        positivity)
    exact (h.mul_left S.Cdr).congr (fun p => by ring)
  apply Summable.of_nonneg_of_le
  · intro p
    exact S.drift_nonneg p.2.2 p.1
  · intro p
    exact S.drift_bound p.2.2 p.1
  · exact hmaj

theorem summable_drift_fixed (d : ℤ × ℤ) (hd : S.Fund d) :
    Summable (fun k : ℕ => (S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d) := by
  have hx : 0 ≤ (S.X d)⁻¹ ^ 6 := by
    have hX := S.X_pos_of_chamber (S.fund_chamber hd)
    positivity
  have hmaj : Summable (fun k : ℕ => S.Cdr * S.epsInvSq k * (S.X d)⁻¹ ^ 6) := by
    have h := S.summable_epsInvSq.mul_left (S.Cdr * (S.X d)⁻¹ ^ 6)
    exact h.congr (fun k => by ring)
  exact Summable.of_nonneg_of_le (f := fun k : ℕ => S.Cdr * S.epsInvSq k * (S.X d)⁻¹ ^ 6)
    (fun k => S.drift_nonneg hd k) (fun k => S.drift_bound hd k) hmaj


/-! ## 12. Boundedness of `θ` and summability over the chamber -/

/-- The maximal initial rapidity `Θ = θ_{(u,v)}`. -/
noncomputable def Theta : ℝ := S.theta (S.uu, S.c)

theorem fund_uv : S.Fund (S.uu, S.c) := by
  constructor
  · have := S.hc; omega
  · simp [mul_comm]

theorem theta_nonneg {d : ℤ × ℤ} (hd : S.Fund d) : 0 ≤ S.theta d := by
  have hC := S.fund_chamber hd
  have hX := S.X_pos_of_chamber hC
  have hYX := S.fund_y_ge_x hd
  have hr : 0 < S.r := by linarith [S.hr1]
  have hdiff : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
  have hA : 1 ≤ 2 * S.r / (S.r - rc S.T0 S.r) := by
    rw [le_div_iff₀ hdiff]
    have hT := S.r_add_rc
    have hT0 : (0 : ℝ) ≤ (S.T0 : ℝ) := by exact_mod_cast S.hT0
    nlinarith
  have hratio : 1 ≤ S.Y d / S.X d := by
    rw [le_div_iff₀ hX]; linarith
  have hB : 1 ≤ (2 * S.r / (S.r - rc S.T0 S.r)) * (S.Y d / S.X d) := by nlinarith
  simp only [theta]
  have hlog : 0 ≤ Real.log ((2 * S.r / (S.r - rc S.T0 S.r)) * (S.Y d / S.X d)) :=
    Real.log_nonneg hB
  linarith

theorem theta_le_Theta {d : ℤ × ℤ} (hd : S.Fund d) : S.theta d ≤ S.Theta := by
  have hC := S.fund_chamber hd
  have hX := S.X_pos_of_chamber hC
  have hY := S.Y_pos_of_chamber hC
  have hd0 : S.Fund (S.uu, S.c) := S.fund_uv
  have hX0 : 0 < S.X (S.uu, S.c) := S.X_pos_of_chamber (S.fund_chamber hd0)
  have hY0 : 0 < S.Y (S.uu, S.c) := S.Y_pos_of_chamber (S.fund_chamber hd0)
  have hrr : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
  have hcast : (S.uu : ℝ) * (d.2 : ℝ) ≤ (S.c : ℝ) * (d.1 : ℝ) := by exact_mod_cast hd.2
  have hexp : S.Y (S.uu, S.c) * S.X d - S.Y d * S.X (S.uu, S.c)
      = (S.r - rc S.T0 S.r) * ((S.c : ℝ) * (d.1 : ℝ) - (S.uu : ℝ) * (d.2 : ℝ)) := by
    simp only [X, Y]; ring
  have hnn : 0 ≤ (S.r - rc S.T0 S.r) * ((S.c : ℝ) * (d.1 : ℝ) - (S.uu : ℝ) * (d.2 : ℝ)) :=
    mul_nonneg (le_of_lt hrr) (by linarith)
  have hkey : S.Y d * S.X (S.uu, S.c) ≤ S.Y (S.uu, S.c) * S.X d := by linarith
  have hratio : S.Y d / S.X d ≤ S.Y (S.uu, S.c) / S.X (S.uu, S.c) := by
    rw [div_le_div_iff₀ hX hX0]
    linarith
  have hA : 0 < 2 * S.r / (S.r - rc S.T0 S.r) := by
    have hr : 0 < S.r := by linarith [S.hr1]
    positivity
  simp only [theta, Theta]
  apply div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.log_le_log (by positivity)
  exact mul_le_mul_of_nonneg_left hratio (le_of_lt hA)

/-! ### 12.1. Majorant for the chamber weight -/

noncomputable def ET (T : ℝ) : ℝ := Real.exp (2 * T)
noncomputable def sigT (T : ℝ) : ℝ := (ET T - 1) / (S.r * (ET T + 1))
noncomputable def c1T (T : ℝ) : ℝ := 1 - (ET T - 1) / (ET T + 1)
noncomputable def c2T (T : ℝ) : ℝ := 1 / S.sigT T - S.r

theorem ET_gt_one {T : ℝ} (hT : 0 < T) : 1 < ET T := by
  simp only [ET]
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

theorem sigT_pos {T : ℝ} (hT : 0 < T) : 0 < S.sigT T := by
  have hE := ET_gt_one hT
  have hr : 0 < S.r := by linarith [S.hr1]
  simp only [sigT]
  apply div_pos (by linarith)
  positivity

theorem c1T_pos {T : ℝ} (hT : 0 < T) : 0 < c1T T := by
  have hE := ET_gt_one hT
  have h : c1T T = 2 / (ET T + 1) := by
    simp only [c1T]
    field_simp
    ring
  rw [h]; positivity

theorem c2T_pos {T : ℝ} (hT : 0 < T) : 0 < S.c2T T := by
  have hE := ET_gt_one hT
  have hr : 0 < S.r := by linarith [S.hr1]
  have h : S.c2T T = 2 * S.r / (ET T - 1) := by
    simp only [c2T, sigT]
    have h1 : 0 < ET T - 1 := by linarith
    field_simp
    ring
  rw [h]; positivity

theorem c1T_eq {T : ℝ} : c1T T = 1 - S.r * S.sigT T := by
  have hr : 0 < S.r := by linarith [S.hr1]
  simp only [c1T, sigT]
  field_simp

/-- The chamber weight majorant, valid for `η(v) < T`, `T > 0`. -/
theorem chamber_weight_bound {v : ℤ × ℤ} (hC : S.Chamber v) {T : ℝ} (hT : 0 < T)
    (hη : S.eta v < T) :
    (S.qmod v)⁻¹ ^ 3 ≤ ((c1T T * S.c2T T)⁻¹) ^ 3 * gp v.1 * gp v.2 := by
  have hX := S.X_pos_of_chamber hC
  have hr : 0 < S.r := by linarith [S.hr1]
  have hq := (hC.1)
  have hqpos : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast (by omega : (0:ℤ) < v.2)
  have hp : 0 < (v.1 : ℝ) := by have := hC.2; nlinarith
  have hE := ET_gt_one hT
  have hsig := S.sigT_pos hT
  have hc1 := c1T_pos hT
  have hc2 := S.c2T_pos hT
  -- `Z < E` from `η < T`
  have hZpos := S.Z_pos_of_chamber hC
  have hη' : Real.log (S.Z v) / 2 < T := by simpa only [eta, Z] using hη
  have hlog : Real.log (S.Z v) < 2 * T := by linarith
  have hZlt : S.Z v < ET T := by
    have := (Real.log_lt_iff_lt_exp hZpos).mp hlog
    simpa only [ET] using this
  have hcross : (v.1 : ℝ) + S.r * (v.2 : ℝ) < ET T * ((v.1 : ℝ) - S.r * (v.2 : ℝ)) := by
    have := (div_lt_iff₀ (by simpa only [X] using hX)).mp hZlt
    simpa only [Z, X] using this
  -- `q < σ p`
  have hq_lt : (v.2 : ℝ) < S.sigT T * (v.1 : ℝ) := by
    have hEpos : 0 < ET T + 1 := by linarith
    have h1 : S.r * (v.2 : ℝ) * (ET T + 1) < (v.1 : ℝ) * (ET T - 1) := by nlinarith
    have h2 : (v.2 : ℝ) < ((v.1 : ℝ) * (ET T - 1)) / (S.r * (ET T + 1)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have h3 : S.sigT T * (v.1 : ℝ) = ((v.1 : ℝ) * (ET T - 1)) / (S.r * (ET T + 1)) := by
      simp only [sigT]; field_simp
    linarith
  -- `x ≥ c1 p` and `x ≥ c2 q`
  have hx1 : c1T T * (v.1 : ℝ) ≤ S.X v := by
    rw [S.c1T_eq]
    have h1 : S.r * (v.2 : ℝ) < S.r * (S.sigT T * (v.1 : ℝ)) :=
      mul_lt_mul_of_pos_left hq_lt hr
    simp only [X]
    nlinarith
  have hx2 : S.c2T T * (v.2 : ℝ) ≤ S.X v := by
    have h1 : (v.2 : ℝ) / S.sigT T < (v.1 : ℝ) := by
      rw [div_lt_iff₀ hsig]
      linarith
    simp only [c2T, X]
    have hsig_lt_one : S.sigT T < 1 := by
      simp only [sigT]
      rw [div_lt_one (by positivity)]
      have hr1 := S.hr1
      have hE1 := ET_gt_one hT
      nlinarith
    have hq_lt_p : (v.2 : ℝ) < (v.1 : ℝ) := by nlinarith
    have h2 : S.r * (v.2 : ℝ) < S.r * (v.1 : ℝ) := mul_lt_mul_of_pos_left hq_lt_p hr
    have h3 : (1 / S.sigT T - S.r) * (v.2 : ℝ)
        = (v.2 : ℝ) / S.sigT T - S.r * (v.2 : ℝ) := by ring
    rw [h3]
    linarith
  -- `qmod ≥ c1 c2 p q`
  have hqmod_ge : c1T T * S.c2T T * (v.1 : ℝ) * (v.2 : ℝ) ≤ S.qmod v := by
    have hqmod_eq : S.qmod v = S.X v * ((v.1 : ℝ) + S.r * (v.2 : ℝ)) := S.qmod_eq v
    have hXle : S.X v ≤ (v.1 : ℝ) + S.r * (v.2 : ℝ) := by
      simp only [X]; nlinarith [mul_pos hr hqpos]
    have hmul : S.X v * S.X v ≤ S.X v * ((v.1 : ℝ) + S.r * (v.2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hXle (le_of_lt hX)
    have hpos : 0 ≤ S.c2T T * (v.1 : ℝ) := by positivity
    have hmul2 : (c1T T * (v.1 : ℝ)) * (S.c2T T * (v.2 : ℝ)) ≤ S.X v * S.X v :=
      mul_le_mul hx1 hx2 (by positivity) (le_of_lt hX)
    rw [hqmod_eq]
    nlinarith
  have hbase : 0 < c1T T * S.c2T T * (v.1 : ℝ) * (v.2 : ℝ) := by
    have := hc1; have := hc2; positivity
  have hinv := inv_anti₀ hbase hqmod_ge
  have hqmod_pos : 0 < S.qmod v := S.qmod_pos_of_chamber hC
  have hcube := pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hqmod_pos)) hinv 3
  have h1 : ((c1T T * S.c2T T * (v.1 : ℝ) * (v.2 : ℝ))⁻¹) ^ 3
      = ((c1T T * S.c2T T)⁻¹) ^ 3 * ((v.1 : ℝ)⁻¹) ^ 3 * ((v.2 : ℝ)⁻¹) ^ 3 := by
    have := hc1; have := hc2
    field_simp
  rw [h1] at hcube
  have hgp1 := gp_eq_inv_cube hp
  have hgp2 := gp_eq_inv_cube hqpos
  rw [hgp1, hgp2]
  simpa only [mul_assoc] using hcube

theorem summable_chamber_ext (T : ℝ) :
    Summable (fun v : ℤ × ℤ =>
      if S.Chamber v ∧ S.eta v < T then (S.qmod v)⁻¹ ^ 3 else 0) := by
  by_cases hT : T ≤ 0
  · have hzero : (fun v : ℤ × ℤ =>
        if S.Chamber v ∧ S.eta v < T then (S.qmod v)⁻¹ ^ 3 else 0) = 0 := by
      funext v
      exact if_neg (fun h => by
        have hpos := S.eta_pos_of_chamber h.1
        linarith [h.2])
    rw [hzero]; exact summable_zero
  · push Not at hT
    have hmaj := summable_gp_mul (((c1T T * S.c2T T)⁻¹) ^ 3)
    apply Summable.of_nonneg_of_le
    · intro v
      split_ifs with h
      · have hq := S.qmod_pos_of_chamber h.1
        have : 0 ≤ ((S.qmod v)⁻¹) := by positivity
        positivity
      · exact le_rfl
    · intro v
      split_ifs with h
      · exact S.chamber_weight_bound h.1 hT h.2
      · have hc1 := c1T_pos hT; have hc2 := S.c2T_pos hT
        have hbase : 0 < c1T T * S.c2T T := mul_pos hc1 hc2
        have h1 : 0 ≤ ((c1T T * S.c2T T)⁻¹) ^ 3 := by positivity
        exact mul_nonneg (mul_nonneg h1 (gp_nonneg v.1)) (gp_nonneg v.2)
    · exact hmaj

theorem summable_chamber_if (T : ℝ) :
    Summable (fun v : {v : ℤ × ℤ // S.Chamber v} =>
      if S.eta v.1 < T then (S.qmod v.1)⁻¹ ^ 3 else 0) := by
  have h1 := (S.summable_chamber_ext T).subtype (fun v : ℤ × ℤ => S.Chamber v)
  refine h1.congr (fun v => ?_)
  simp only [Function.comp_apply]
  by_cases h : S.eta v.1 < T <;> simp [h, v.2]

theorem summable_weight_restricted (T : ℝ) :
    Summable (fun v : {v : {v : ℤ × ℤ // S.Chamber v} // S.eta v.1 < T} =>
      (S.qmod v.1.1)⁻¹ ^ 3) := by
  have h1 := S.summable_chamber_if T
  -- summable over the subtype `{v // η v < T}` of the indicator sum
  have h2 := h1.subtype (fun v : {v : ℤ × ℤ // S.Chamber v} => S.eta v.1 < T)
  refine h2.congr (fun v => ?_)
  simp only [Function.comp_apply]
  simp [v.2]


/-! ## 13. The amplitude theorem (Theorem 5 of `kk-rphi-cone-sums.md`) -/


/-- The map `(k,d) ↦ M^k d` from `ℕ × D` to the chamber. -/
noncomputable def chamberMap (kd : ℕ × {d : ℤ × ℤ // S.Fund d}) :
    {v : ℤ × ℤ // S.Chamber v} :=
  ⟨S.M^[kd.1] kd.2.1, S.iter_chamber (S.fund_chamber kd.2.2) kd.1⟩

theorem chamberMap_bijective : Function.Bijective S.chamberMap := by
  constructor
  · rintro ⟨k₁, d₁, hd₁⟩ ⟨k₂, d₂, hd₂⟩ h
    have hval : S.M^[k₁] d₁ = S.M^[k₂] d₂ := congrArg Subtype.val h
    obtain ⟨rfl, rfl⟩ := S.fund_iter_unique hd₁ hd₂ hval
    rfl
  · rintro ⟨v, hv⟩
    obtain ⟨k, d, hd, hvd⟩ := S.exists_fund_iter v hv
    exact ⟨(k, ⟨d, hd⟩), Subtype.ext hvd.symm⟩

/-- The orbit equivalence `ℕ × D ≃ C`. -/
noncomputable def chamberEquiv : (ℕ × {d : ℤ × ℤ // S.Fund d}) ≃ {v : ℤ × ℤ // S.Chamber v} :=
  Equiv.ofBijective S.chamberMap S.chamberMap_bijective

/-- The one-sign chamber sum `Φ^{one}_r(T) = Σ_{v ∈ C, η(v)<T} q_mod(v)^{-3}`,
written as a sum over `ℤ²` with the characteristic function of the chamber. -/
noncomputable def Phi (T : ℝ) : ℝ :=
  ∑' v : ℤ × ℤ, if S.Chamber v ∧ S.eta v < T then (S.qmod v)⁻¹ ^ 3 else 0

theorem Qinf_pos {d : ℤ × ℤ} (hd : S.Fund d) : 0 < S.Qinf d := by
  have hQ := S.fund_Q_pos hd
  have hr : 0 < S.r := by linarith [S.hr1]
  have hd' : 0 < S.r - rc S.T0 S.r := by linarith [S.hconj]
  simp only [Qinf]
  positivity

theorem w_pos {d : ℤ × ℤ} (hd : S.Fund d) : 0 < S.w d := by
  rw [S.w_eq_Qinf_inv_cube hd]
  have := S.Qinf_pos hd
  positivity

/-- `W = Σ_{d ∈ D} w_d`. -/
noncomputable def W : ℝ := ∑' d : {d : ℤ × ℤ // S.Fund d}, S.w d.1

/-- `c_r = (1/log ε) Σ_{d ∈ D} w_d θ_d`. -/
noncomputable def cr : ℝ := (∑' d : {d : ℤ × ℤ // S.Fund d}, S.w d.1 * S.theta d.1) / Real.log S.epsS

/-- `E_extra = (1/log ε) Σ_d w_d |δ_1(d)|`. -/
noncomputable def Eextra : ℝ :=
  (∑' d : {d : ℤ × ℤ // S.Fund d}, S.w d.1 * |S.delta d.1 1|) / Real.log S.epsS

/-- `E_drift = Σ_d Σ_k (q_mod(M^k d)^{-3} − w_d)`. -/
noncomputable def Edift : ℝ := ∑' d : {d : ℤ × ℤ // S.Fund d},
  ∑' k : ℕ, ((S.qmod (S.M^[k] d.1))⁻¹ ^ 3 - S.w d.1)

/-- `ψ_d(T) = N_d(T) − (T − θ_d)/log ε`. -/
noncomputable def psi (d : ℤ × ℤ) (T : ℝ) : ℝ :=
  (S.countN d T : ℝ) - (T - S.theta d) / Real.log S.epsS

/-- Finite drift sum for fixed `d`. -/
noncomputable def Ed (d : ℤ × ℤ) (T : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (S.countN d T), ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d)

/-- Fluctuation term `F_r(T) = Σ_d w_d ψ_d(T)`. -/
noncomputable def F (T : ℝ) : ℝ := ∑' d : {d : ℤ × ℤ // S.Fund d}, S.w d.1 * S.psi d.1 T

/-- Drift term `D_r(T) = Σ_d E_d(T)`. -/
noncomputable def D (T : ℝ) : ℝ := ∑' d : {d : ℤ × ℤ // S.Fund d}, S.Ed d.1 T

theorem summable_w_theta :
    Summable (fun d : {d : ℤ × ℤ // S.Fund d} => S.w d.1 * S.theta d.1) := by
  have hmaj : Summable (fun d : {d : ℤ × ℤ // S.Fund d} => S.Theta * S.w d.1) :=
    S.summable_fund_w.mul_left S.Theta
  exact Summable.of_nonneg_of_le
    (f := fun d : {d : ℤ × ℤ // S.Fund d} => S.Theta * S.w d.1)
    (fun d => mul_nonneg (le_of_lt (S.w_pos d.2)) (S.theta_nonneg d.2))
    (fun d => by
      have hw := S.w_pos d.2
      have hθ := S.theta_le_Theta d.2
      nlinarith)
    (hmaj.congr (fun d => by ring))

theorem summable_w_delta :
    Summable (fun d : {d : ℤ × ℤ // S.Fund d} => S.w d.1 * |S.delta d.1 1|) := by
  have hmaj : Summable (fun d : {d : ℤ × ℤ // S.Fund d} =>
      S.w d.1 * Real.log S.epsS) := S.summable_fund_w.mul_right _
  exact Summable.of_nonneg_of_le
    (f := fun d : {d : ℤ × ℤ // S.Fund d} => S.w d.1 * Real.log S.epsS)
    (fun d => mul_nonneg (le_of_lt (S.w_pos d.2)) (abs_nonneg _))
    (fun d => mul_le_mul_of_nonneg_left (le_of_lt (S.abs_delta_one_lt (S.fund_chamber d.2)))
      (le_of_lt (S.w_pos d.2)))
    hmaj

theorem psi_bounds {d : ℤ × ℤ} (hd : S.Fund d) {T : ℝ} (hT : S.Theta ≤ T) :
    0 ≤ S.psi d T ∧ S.psi d T ≤ 1 + |S.delta d 1| / Real.log S.epsS := by
  have hθ : S.theta d ≤ T := le_trans (S.theta_le_Theta hd) hT
  have h := S.count_bounds (S.fund_chamber hd) hθ
  simp only [psi]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem summable_w_psi {T : ℝ} (hT : S.Theta ≤ T) :
    Summable (fun d : {d : ℤ × ℤ // S.Fund d} => S.w d.1 * S.psi d.1 T) := by
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  have hmaj : Summable (fun d : {d : ℤ × ℤ // S.Fund d} => 2 * S.w d.1) :=
    S.summable_fund_w.mul_left 2
  exact Summable.of_nonneg_of_le
    (f := fun d : {d : ℤ × ℤ // S.Fund d} => 2 * S.w d.1)
    (fun d => mul_nonneg (le_of_lt (S.w_pos d.2)) (S.psi_bounds d.2 hT).1)
    (fun d => by
      have hw := S.w_pos d.2
      have hp := S.psi_bounds d.2 hT
      have hδ := S.abs_delta_one_lt (S.fund_chamber d.2)
      have hdiv : |S.delta d.1 1| / Real.log S.epsS ≤ 1 := by
        rw [div_le_one hL]; linarith
      nlinarith)
    (hmaj.congr (fun d => by ring))

theorem inner_eq (d : ℤ × ℤ) (hd : S.Fund d) (T : ℝ) :
    (∑' k : ℕ, if S.eta (S.M^[k] d) < T then (S.qmod (S.M^[k] d))⁻¹ ^ 3 else 0)
      = ∑ k ∈ Finset.range (S.countN d T), (S.qmod (S.M^[k] d))⁻¹ ^ 3 := by
  rw [tsum_eq_sum (s := Finset.range (S.countN d T)) ?_]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos]
    exact (S.eta_lt_iff_lt_countN (S.fund_chamber hd) T k).mpr (Finset.mem_range.mp hk)
  · intro k hk
    have hk' : ¬ k < S.countN d T := by simpa using hk
    exact if_neg (fun hη => hk' ((S.eta_lt_iff_lt_countN (S.fund_chamber hd) T k).mp hη))

theorem sum_range_eq (d : ℤ × ℤ) (T : ℝ) :
    ∑ k ∈ Finset.range (S.countN d T), (S.qmod (S.M^[k] d))⁻¹ ^ 3
      = S.w d * (S.countN d T : ℝ)
        + ∑ k ∈ Finset.range (S.countN d T), ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d) := by
  have h : ∀ k : ℕ, (S.qmod (S.M^[k] d))⁻¹ ^ 3
      = S.w d + ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d) := by intro k; ring
  calc ∑ k ∈ Finset.range (S.countN d T), (S.qmod (S.M^[k] d))⁻¹ ^ 3
      = ∑ k ∈ Finset.range (S.countN d T),
          (S.w d + ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d)) :=
        Finset.sum_congr rfl (fun k _ => h k)
    _ = (∑ k ∈ Finset.range (S.countN d T), S.w d)
          + ∑ k ∈ Finset.range (S.countN d T), ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d) :=
        Finset.sum_add_distrib
    _ = S.w d * (S.countN d T : ℝ)
          + ∑ k ∈ Finset.range (S.countN d T), ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem Ed_nonneg {d : ℤ × ℤ} (hd : S.Fund d) (T : ℝ) : 0 ≤ S.Ed d T := by
  apply Finset.sum_nonneg
  intro k hk
  exact S.drift_nonneg hd k

theorem Ed_le_Edrift_d {d : ℤ × ℤ} (hd : S.Fund d) (T : ℝ) :
    S.Ed d T ≤ ∑' k : ℕ, ((S.qmod (S.M^[k] d))⁻¹ ^ 3 - S.w d) := by
  have hsum := S.summable_drift_fixed d hd
  exact Summable.sum_le_tsum (Finset.range (S.countN d T))
    (fun k hk => S.drift_nonneg hd k) hsum

theorem summable_Edrift_d :
    Summable (fun d : {d : ℤ × ℤ // S.Fund d} =>
      ∑' k : ℕ, ((S.qmod (S.M^[k] d.1))⁻¹ ^ 3 - S.w d.1)) := by
  have hf := S.summable_drift_fun
  let f : ℕ × {d : ℤ × ℤ // S.Fund d} → ℝ :=
    fun p => (S.qmod (S.M^[p.1] p.2.1))⁻¹ ^ 3 - S.w p.2.1
  have hf' : Summable f := hf
  have hswap : Summable (fun p : {d : ℤ × ℤ // S.Fund d} × ℕ => f (p.2, p.1)) :=
    (Equiv.summable_iff (e := Equiv.prodComm {d : ℤ × ℤ // S.Fund d} ℕ) (f := f)).mpr hf'
  have hnn : 0 ≤ (fun p : {d : ℤ × ℤ // S.Fund d} × ℕ => f (p.2, p.1)) := by
    intro p
    exact S.drift_nonneg p.1.2 p.2
  rw [summable_prod_of_nonneg hnn] at hswap
  exact hswap.2

theorem summable_Ed {T : ℝ} :
    Summable (fun d : {d : ℤ × ℤ // S.Fund d} => S.Ed d.1 T) := by
  exact Summable.of_nonneg_of_le
    (f := fun d : {d : ℤ × ℤ // S.Fund d} =>
      ∑' k : ℕ, ((S.qmod (S.M^[k] d.1))⁻¹ ^ 3 - S.w d.1))
    (fun d => S.Ed_nonneg d.2 T)
    (fun d => S.Ed_le_Edrift_d d.2 T)
    S.summable_Edrift_d

theorem F_bounds {T : ℝ} (hT : S.Theta ≤ T) :
    0 ≤ S.F T ∧ S.F T ≤ S.W + S.Eextra := by
  simp only [F]
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  have hnn : ∀ d : {d : ℤ × ℤ // S.Fund d}, 0 ≤ S.w d.1 * S.psi d.1 T :=
    fun d => mul_nonneg (le_of_lt (S.w_pos d.2)) (S.psi_bounds d.2 hT).1
  constructor
  · exact tsum_nonneg hnn
  · have hle : ∀ d : {d : ℤ × ℤ // S.Fund d},
        S.w d.1 * S.psi d.1 T ≤ S.w d.1 * (1 + |S.delta d.1 1| / Real.log S.epsS) :=
      fun d => mul_le_mul_of_nonneg_left (S.psi_bounds d.2 hT).2 (le_of_lt (S.w_pos d.2))
    have hsum2 : Summable (fun d : {d : ℤ × ℤ // S.Fund d} =>
        S.w d.1 * (1 + |S.delta d.1 1| / Real.log S.epsS)) := by
      have h2 : Summable (fun d : {d : ℤ × ℤ // S.Fund d} =>
          S.w d.1 * |S.delta d.1 1| * (1 / Real.log S.epsS)) :=
        S.summable_w_delta.mul_right _
      have h := S.summable_fund_w.add h2
      exact h.congr (fun d => by ring)
    have hcmp := Summable.tsum_le_tsum hle (S.summable_w_psi hT) hsum2
    have hcalc : (∑' d : {d : ℤ × ℤ // S.Fund d},
        S.w d.1 * (1 + |S.delta d.1 1| / Real.log S.epsS)) = S.W + S.Eextra := by
      have hrew : (fun d : {d : ℤ × ℤ // S.Fund d} =>
            S.w d.1 * (1 + |S.delta d.1 1| / Real.log S.epsS))
          = fun d : {d : ℤ × ℤ // S.Fund d} =>
              S.w d.1 * |S.delta d.1 1| * (1 / Real.log S.epsS) + S.w d.1 := by
        funext d; ring
      rw [hrew]
      have h2 : Summable (fun d : {d : ℤ × ℤ // S.Fund d} =>
          S.w d.1 * |S.delta d.1 1| * (1 / Real.log S.epsS)) :=
        S.summable_w_delta.mul_right _
      rw [Summable.tsum_add h2 S.summable_fund_w,
        S.summable_w_delta.tsum_mul_right (1 / Real.log S.epsS)]
      simp only [W, Eextra]
      ring
    linarith

theorem D_bounds {T : ℝ} :
    0 ≤ S.D T ∧ S.D T ≤ S.Edift := by
  constructor
  · exact tsum_nonneg (fun d => S.Ed_nonneg d.2 T)
  · exact Summable.tsum_le_tsum (fun d => S.Ed_le_Edrift_d d.2 T) S.summable_Ed S.summable_Edrift_d

theorem Phi_eq_double (T : ℝ) :
    S.Phi T = ∑' kd : ℕ × {d : ℤ × ℤ // S.Fund d},
      if S.eta (S.M^[kd.1] kd.2.1) < T then (S.qmod (S.M^[kd.1] kd.2.1))⁻¹ ^ 3 else 0 := by
  have hPhi : S.Phi T = ∑' v : ℤ × ℤ, {w : ℤ × ℤ | S.Chamber w}.indicator
      (fun w => if S.eta w < T then (S.qmod w)⁻¹ ^ 3 else 0) v := by
    simp only [Phi]
    apply tsum_congr
    intro v
    simp only [Set.indicator, Set.mem_setOf_eq]
    by_cases hv : S.Chamber v <;> simp [hv]
  have hind : (∑' v : {v : ℤ × ℤ // S.Chamber v},
        (if S.eta v.1 < T then (S.qmod v.1)⁻¹ ^ 3 else 0))
      = ∑' v : ℤ × ℤ, {w : ℤ × ℤ | S.Chamber w}.indicator
          (fun w => if S.eta w < T then (S.qmod w)⁻¹ ^ 3 else 0) v :=
    tsum_subtype {w : ℤ × ℤ | S.Chamber w}
      (fun w => if S.eta w < T then (S.qmod w)⁻¹ ^ 3 else 0)
  rw [hPhi, ← hind]
  rw [← Equiv.tsum_eq S.chamberEquiv
    (fun v : {v : ℤ × ℤ // S.Chamber v} =>
      if S.eta v.1 < T then (S.qmod v.1)⁻¹ ^ 3 else 0)]
  apply tsum_congr
  intro kd
  simp only [chamberEquiv, Equiv.ofBijective_apply, chamberMap]

theorem Phi_eq_sum_over_d (T : ℝ) :
    S.Phi T = ∑' d : {d : ℤ × ℤ // S.Fund d}, ∑' k : ℕ,
      (if S.eta (S.M^[k] d.1) < T then (S.qmod (S.M^[k] d.1))⁻¹ ^ 3 else 0) := by
  rw [S.Phi_eq_double T]
  let F2 : ℕ × {d : ℤ × ℤ // S.Fund d} → ℝ := fun kd =>
    if S.eta (S.M^[kd.1] kd.2.1) < T then (S.qmod (S.M^[kd.1] kd.2.1))⁻¹ ^ 3 else 0
  have hsum : Summable F2 := by
    have h1 := S.summable_chamber_if T
    have h2 := (Equiv.summable_iff (e := S.chamberEquiv)
      (f := fun v : {v : ℤ × ℤ // S.Chamber v} =>
        if S.eta v.1 < T then (S.qmod v.1)⁻¹ ^ 3 else 0)).mpr h1
    refine h2.congr (fun kd => ?_)
    simp only [Function.comp_apply, chamberEquiv, Equiv.ofBijective_apply, chamberMap, F2]
  change (∑' kd : ℕ × {d : ℤ × ℤ // S.Fund d}, F2 kd) = _
  rw [Summable.tsum_prod hsum]
  exact (hsum.tsum_comm).symm

theorem Phi_decomp {T : ℝ} (hT : S.Theta ≤ T) :
    S.Phi T = (T / Real.log S.epsS) * S.W - S.cr + S.F T + S.D T := by
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  rw [S.Phi_eq_sum_over_d T]
  have hinner : ∀ d : {d : ℤ × ℤ // S.Fund d},
      (∑' k : ℕ, if S.eta (S.M^[k] d.1) < T then (S.qmod (S.M^[k] d.1))⁻¹ ^ 3 else 0)
        = S.w d.1 * ((T - S.theta d.1) / Real.log S.epsS + S.psi d.1 T) + S.Ed d.1 T := by
    intro d
    rw [S.inner_eq d.1 d.2 T, S.sum_range_eq d.1 T]
    have hN : (S.countN d.1 T : ℝ)
        = (T - S.theta d.1) / Real.log S.epsS + S.psi d.1 T := by
      simp only [psi]; ring
    simp only [Ed]
    rw [hN]
  rw [tsum_congr hinner]
  let A : {d : ℤ × ℤ // S.Fund d} → ℝ := fun d => (T / Real.log S.epsS) * S.w d.1
  let B : {d : ℤ × ℤ // S.Fund d} → ℝ := fun d =>
    (1 / Real.log S.epsS) * (S.w d.1 * S.theta d.1)
  let C : {d : ℤ × ℤ // S.Fund d} → ℝ := fun d => S.w d.1 * S.psi d.1 T
  let E : {d : ℤ × ℤ // S.Fund d} → ℝ := fun d => S.Ed d.1 T
  have hrew : (fun d : {d : ℤ × ℤ // S.Fund d} =>
      S.w d.1 * ((T - S.theta d.1) / Real.log S.epsS + S.psi d.1 T) + S.Ed d.1 T)
      = fun d => A d - B d + C d + E d := by
    funext d
    simp only [A, B, C, E]
    field_simp [ne_of_gt hL]
  rw [hrew]
  have hA : Summable A := S.summable_fund_w.mul_left (T / Real.log S.epsS)
  have hB : Summable B := S.summable_w_theta.mul_left (1 / Real.log S.epsS)
  have hC : Summable C := S.summable_w_psi hT
  have hE : Summable E := S.summable_Ed (T := T)
  have hAB : Summable (fun d => A d - B d) := hA.sub hB
  have hABC : Summable (fun d => A d - B d + C d) := hAB.add hC
  rw [Summable.tsum_add hABC hE, Summable.tsum_add hAB hC, Summable.tsum_sub hA hB]
  have hA' : (∑' d : {d : ℤ × ℤ // S.Fund d}, A d)
      = (T / Real.log S.epsS) * S.W := by
    simp only [A, W]
    exact tsum_mul_left
  have hB' : (∑' d : {d : ℤ × ℤ // S.Fund d}, B d) = S.cr := by
    simp only [B, cr]
    rw [tsum_mul_left]
    ring
  have hC' : (∑' d : {d : ℤ × ℤ // S.Fund d}, C d) = S.F T := rfl
  have hE' : (∑' d : {d : ℤ × ℤ // S.Fund d}, E d) = S.D T := rfl
  rw [hA', hB', hC', hE']

theorem amplitude_bounds {T : ℝ} (hT : S.Theta ≤ T) :
    -S.cr ≤ S.Phi T - (S.W / Real.log S.epsS) * T ∧
      S.Phi T - (S.W / Real.log S.epsS) * T
        ≤ -S.cr + S.W + S.Eextra + S.Edift := by
  have hcomm : (T / Real.log S.epsS) * S.W = (S.W / Real.log S.epsS) * T := by ring
  rw [S.Phi_decomp hT, hcomm]
  have hF := S.F_bounds hT
  have hD := D_bounds (S := S) (T := T)
  constructor <;> linarith

theorem tendsto_Phi_div :
    Tendsto (fun T : ℝ => S.Phi T / T) atTop (𝓝 (S.W / Real.log S.epsS)) := by
  have hL : 0 < Real.log S.epsS := Real.log_pos (by simpa only [epsS] using S.heps1)
  set C : ℝ := S.cr + S.W + S.Eextra + S.Edift with hCdef
  have hcr : 0 ≤ S.cr := by
    simp only [cr]
    apply div_nonneg
    · exact tsum_nonneg (fun d => mul_nonneg (le_of_lt (S.w_pos d.2)) (S.theta_nonneg d.2))
    · exact le_of_lt hL
  have hW0 : 0 ≤ S.W := tsum_nonneg (fun d => le_of_lt (S.w_pos d.2))
  have hEe : 0 ≤ S.Eextra := by
    simp only [Eextra]
    apply div_nonneg
    · exact tsum_nonneg (fun d => mul_nonneg (le_of_lt (S.w_pos d.2)) (abs_nonneg _))
    · exact le_of_lt hL
  have hEd0 : 0 ≤ S.Edift := tsum_nonneg (fun d => tsum_nonneg (fun k => S.drift_nonneg d.2 k))
  have h0 : Tendsto (fun T : ℝ => (S.Phi T - (S.W / Real.log S.epsS) * T) / T) atTop (𝓝 0) := by
    have hCnonneg : 0 ≤ C := by linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun T : ℝ => -C / T) (h := fun T : ℝ => C / T)
    · have := (tendsto_const_nhds (x := -C)).div_atTop (g := fun T : ℝ => T) tendsto_id
      simpa using this
    · have := (tendsto_const_nhds (x := C)).div_atTop (g := fun T : ℝ => T) tendsto_id
      simpa using this
    · filter_upwards [eventually_ge_atTop (max S.Theta 1)] with T hT
      have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
      have hTθ : S.Theta ≤ T := le_trans (le_max_left _ _) hT
      have hTpos : (0 : ℝ) < T := by linarith
      have hb := S.amplitude_bounds hTθ
      have habs : |S.Phi T - (S.W / Real.log S.epsS) * T| ≤ C := by
        rw [abs_le]
        constructor <;> linarith [hb.1, hb.2, hcr, hW0, hEe, hEd0]
      have hlower := (abs_le.mp habs).1
      rw [div_le_div_iff_of_pos_right hTpos]
      linarith
    · filter_upwards [eventually_ge_atTop (max S.Theta 1)] with T hT
      have hT1 : (1 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
      have hTθ : S.Theta ≤ T := le_trans (le_max_left _ _) hT
      have hTpos : (0 : ℝ) < T := by linarith
      have hb := S.amplitude_bounds hTθ
      have habs : |S.Phi T - (S.W / Real.log S.epsS) * T| ≤ C := by
        rw [abs_le]
        constructor <;> linarith [hb.1, hb.2, hcr, hW0, hEe, hEd0]
      have hupper := (abs_le.mp habs).2
      rw [div_le_div_iff_of_pos_right hTpos]
      linarith
  have h1 : Tendsto (fun T : ℝ =>
      (S.Phi T - (S.W / Real.log S.epsS) * T) / T + S.W / Real.log S.epsS)
      atTop (𝓝 (S.W / Real.log S.epsS)) := by
    have := h0.add (tendsto_const_nhds (x := S.W / Real.log S.epsS))
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  field_simp [hT]
  ring


/-- The amplitude `a_η(r) = 2W/log ε` (chamber, both signs of `n₀`). -/
noncomputable def aEta : ℝ := 2 * (S.W / Real.log S.epsS)

/-- **Equation (3.5)**: `2 · lim_T Φ^{one}_r(T)/T = a_η(r) = 2W/log ε`. -/
theorem tendsto_aEta :
    Tendsto (fun T : ℝ => 2 * (S.Phi T / T)) atTop (𝓝 S.aEta) := by
  have h := S.tendsto_Phi_div.const_mul 2
  simpa only [aEta] using h

end Setup

/-! ## 14. Specialisation to `r = φ` -/

open scoped goldenRatio

/-- The golden-ratio setup: `T₀ = 1`, `N₀ = −1`, `d = c = 1`, `ε = 1 + φ = φ²`. -/
noncomputable def phiSetup : Setup where
  T0 := 1
  N0 := -1
  r := φ
  d := 1
  c := 1
  hr1 := one_lt_goldenRatio
  hquad := by
    rw [goldenRatio_sq]
    norm_num
  hconj := by
    simp only [rc]
    have h := one_lt_goldenRatio
    push_cast
    linarith
  hT0 := by norm_num
  hc := by norm_num
  hd := by norm_num
  hunit := by
    simp only [eps, epsC, rc]
    push_cast
    nlinarith [goldenRatio_sq]
  heps1 := by
    simp only [eps]
    push_cast
    linarith [one_lt_goldenRatio]
  heps2 := by
    simp only [eps]
    push_cast
    linarith [one_lt_goldenRatio]

theorem phiSetup_Fund_iff (d : ℤ × ℤ) :
    phiSetup.Fund d ↔ 1 ≤ d.2 ∧ 2 * d.2 ≤ d.1 := by
  simp only [Setup.Fund, Setup.uu, phiSetup]
  norm_num

theorem phiSetup_epsS : phiSetup.epsS = φ ^ 2 := by
  simp only [Setup.epsS_def, eps, phiSetup]
  push_cast
  nlinarith [goldenRatio_sq]

theorem phiSetup_w_eq (d : ℤ × ℤ) :
    phiSetup.w d = ((2 * φ / Real.sqrt 5)⁻¹) ^ 3 * ((Qint 1 (-1) d : ℤ) : ℝ)⁻¹ ^ 3 := by
  have hsqrt : Real.sqrt 5 = 2 * φ - 1 := by
    have h : φ = (1 + Real.sqrt 5) / 2 := rfl
    linarith
  have hφne : φ ≠ 0 := goldenRatio_ne_zero
  have hsqrtne : Real.sqrt 5 ≠ 0 := by positivity
  simp only [Setup.w, rc, phiSetup]
  rw [hsqrt]
  field_simp
  ring

theorem phiSetup_W_eq :
    phiSetup.W = ((2 * φ / Real.sqrt 5)⁻¹) ^ 3 *
      (∑' d : {d : ℤ × ℤ // phiSetup.Fund d}, ((Qint 1 (-1) d.1 : ℤ) : ℝ)⁻¹ ^ 3) := by
  simp only [Setup.W]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  exact phiSetup_w_eq d.1

theorem phiSetup_tendsto :
    Tendsto (fun T : ℝ => phiSetup.Phi T / T) atTop
      (𝓝 (((2 * φ / Real.sqrt 5)⁻¹) ^ 3 *
        (∑' d : {d : ℤ × ℤ // phiSetup.Fund d}, ((Qint 1 (-1) d.1 : ℤ) : ℝ)⁻¹ ^ 3)
        / Real.log (φ ^ 2))) := by
  have h := phiSetup.tendsto_Phi_div
  rw [phiSetup_W_eq] at h
  have he : phiSetup.epsS = φ ^ 2 := phiSetup_epsS
  simpa only [he] using h

/-- The numerical constant: `2·(2φ/√5)⁻³/(2 log φ) = 5√5/(8φ³ log φ)`. -/
theorem phi_amplitude_constant_eq :
    2 * ((2 * φ / Real.sqrt 5)⁻¹) ^ 3 / (2 * Real.log φ)
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := by
  have hp : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt 5 ^ 2 = 5 := by
    rw [sq]; exact Real.mul_self_sqrt (by norm_num)
  have hlog : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos one_lt_goldenRatio)
  rw [inv_div]
  field_simp
  ring_nf
  rw [hsq]
  ring

/-- The amplitude at `r = φ`: the chamber slope `2 lim Φ(T)/T` is
`(2φ/√5)⁻³ / log φ · Σ_{d ∈ D} N(d)⁻³`. -/
theorem phiSetup_amplitude_eq :
    2 * (((2 * φ / Real.sqrt 5)⁻¹) ^ 3 *
        (∑' d : {d : ℤ × ℤ // phiSetup.Fund d}, ((Qint 1 (-1) d.1 : ℤ) : ℝ)⁻¹ ^ 3)
        / Real.log (φ ^ 2))
      = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) *
        (∑' d : {d : ℤ × ℤ // phiSetup.Fund d}, ((Qint 1 (-1) d.1 : ℤ) : ℝ)⁻¹ ^ 3) := by
  have hL : Real.log (φ ^ 2) = 2 * Real.log φ := by
    rw [Real.log_pow]; norm_num
  have hlog : Real.log φ ≠ 0 := ne_of_gt (Real.log_pos one_lt_goldenRatio)
  rw [hL]
  set C : ℝ := ((2 * φ / Real.sqrt 5)⁻¹) ^ 3
  set S : ℝ := ∑' d : {d : ℤ × ℤ // phiSetup.Fund d}, ((Qint 1 (-1) d.1 : ℤ) : ℝ)⁻¹ ^ 3
  have h2 : C / Real.log φ = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := by
    have hc := phi_amplitude_constant_eq
    have hLne : (2 * Real.log φ) ≠ 0 := by
      have := Real.log_pos one_lt_goldenRatio
      linarith
    calc C / Real.log φ = 2 * C / (2 * Real.log φ) := by field_simp
      _ = 5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ) := hc
  calc 2 * (C * S / (2 * Real.log φ))
      = (C / Real.log φ) * S := by
        field_simp
    _ = (5 * Real.sqrt 5 / (8 * φ ^ 3 * Real.log φ)) * S := by rw [h2]

/-! ## 15. Axiom audit -/

#print axioms GeneralCone.Setup.chamber_decomposition
#print axioms GeneralCone.Setup.X_iter
#print axioms GeneralCone.Setup.Y_iter
#print axioms GeneralCone.Setup.qmod_iter
#print axioms GeneralCone.Setup.eta_orbit
#print axioms GeneralCone.Setup.count_bounds
#print axioms GeneralCone.Setup.summable_fund_w
#print axioms GeneralCone.Setup.summable_fund_x_inv6
#print axioms GeneralCone.Setup.drift_bound
#print axioms GeneralCone.Setup.summable_drift_fun
#print axioms GeneralCone.Setup.summable_chamber_ext
#print axioms GeneralCone.Setup.Phi_eq_sum_over_d
#print axioms GeneralCone.Setup.Phi_decomp
#print axioms GeneralCone.Setup.amplitude_bounds
#print axioms GeneralCone.Setup.tendsto_Phi_div
#print axioms GeneralCone.Setup.tendsto_aEta
#print axioms GeneralCone.phiSetup
#print axioms GeneralCone.phiSetup_tendsto
#print axioms GeneralCone.phiSetup_amplitude_eq

end GeneralCone
