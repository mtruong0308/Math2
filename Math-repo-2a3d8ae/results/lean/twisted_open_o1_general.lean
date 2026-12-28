import Mathlib

/-!
# Theorem 8.7 (`thm:o1`) for a general quadratic algebraic integer

This file develops the general quadratic-integer ladder decomposition and the
exact `O(1)` term of `results/tex/twisted-open.tex`, Theorem 8.7.
-/

set_option maxHeartbeats 1600000

open Real Filter Classical MeasureTheory
open scoped BigOperators Topology Matrix

namespace T2G

abbrev Pt := ℤ × ℤ

/-- Primitivity of a lattice vector. -/
def primitive (n : Pt) : Prop := Int.gcd n.1 n.2 = 1

/-- The mirror. -/
def sig (n : Pt) : Pt := (n.1, -n.2)

/-- Integer scaling. -/
def scale (m : ℤ) (n : Pt) : Pt := (m * n.1, m * n.2)

/-- The larger root of `x^2 - tr x + nm = 0`. -/
noncomputable def rRoot (tr nm : ℤ) : ℝ :=
  ((tr : ℝ) + Real.sqrt ((tr : ℝ) ^ 2 - 4 * (nm : ℝ))) / 2

/-- The smaller root. -/
noncomputable def rConj (tr nm : ℤ) : ℝ :=
  ((tr : ℝ) - Real.sqrt ((tr : ℝ) ^ 2 - 4 * (nm : ℝ))) / 2

/-- A quadratic algebraic integer `r > 1` with conjugate `r'`, trace `tr = r+r'`
and norm `nm = r r'`, together with a totally positive unit `eps = d + c r > 1`
of norm `1`. -/
structure QSetup where
  tr : ℤ
  nm : ℤ
  d : ℤ
  c : ℤ
  hD : 0 < tr ^ 2 - 4 * nm
  hc : 0 < c
  hnorm : d ^ 2 + d * c * tr + c ^ 2 * nm = 1
  hr : 1 < ((tr : ℝ) + Real.sqrt ((tr : ℝ) ^ 2 - 4 * (nm : ℝ))) / 2
  heps : 1 < (d : ℝ) + (c : ℝ) * (((tr : ℝ) + Real.sqrt ((tr : ℝ) ^ 2 - 4 * (nm : ℝ))) / 2)

namespace QSetup

variable (S : QSetup)

noncomputable def r : ℝ := rRoot S.tr S.nm
noncomputable def r' : ℝ := rConj S.tr S.nm
noncomputable def eps : ℝ := (S.d : ℝ) + (S.c : ℝ) * S.r
noncomputable def eps' : ℝ := (S.d : ℝ) + (S.c : ℝ) * S.r'
noncomputable def Delta : ℝ := Real.log S.eps
noncomputable def Qr (n : Pt) : ℝ := (n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2
noncomputable def chamber (n : Pt) : Prop := S.r * |(n.2 : ℝ)| < (n.1 : ℝ)
noncomputable def rap (n : Pt) : ℝ := Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ))
noncomputable def u (n : Pt) : ℝ := (n.1 : ℝ) - S.r * (n.2 : ℝ)
noncomputable def v (n : Pt) : ℝ := (n.1 : ℝ) - S.r' * (n.2 : ℝ)

def Mact (n : Pt) : Pt :=
  ((S.d + S.c * S.tr) * n.1 - S.c * S.nm * n.2, S.c * n.1 + S.d * n.2)

def Minv (n : Pt) : Pt :=
  (S.d * n.1 + S.c * S.nm * n.2, -S.c * n.1 + (S.d + S.c * S.tr) * n.2)

def Mpow (S : QSetup) : ℕ → Pt → Pt
  | 0, n => n
  | k + 1, n => S.Mact (S.Mpow k n)

def MinvPow (S : QSetup) : ℕ → Pt → Pt
  | 0, n => n
  | k + 1, n => S.Minv (S.MinvPow k n)

/-! ### Elementary inequalities -/

lemma D_real_pos : 0 < (S.tr : ℝ) ^ 2 - 4 * (S.nm : ℝ) := by
  exact_mod_cast S.hD

lemma D_nonneg : 0 ≤ (S.tr : ℝ) ^ 2 - 4 * (S.nm : ℝ) := S.D_real_pos.le

lemma sqrt_sq_eq : (Real.sqrt ((S.tr : ℝ) ^ 2 - 4 * (S.nm : ℝ))) ^ 2
    = (S.tr : ℝ) ^ 2 - 4 * (S.nm : ℝ) := Real.sq_sqrt S.D_nonneg

lemma r_add_r' : S.r + S.r' = (S.tr : ℝ) := by
  unfold r r' rRoot rConj
  ring

lemma r_mul_r' : S.r * S.r' = (S.nm : ℝ) := by
  unfold r r' rRoot rConj
  have h := S.sqrt_sq_eq
  nlinarith [h]

lemma r_gt_one : 1 < S.r := S.hr

lemma r_pos : 0 < S.r := by linarith [S.r_gt_one]

lemma r_sub_r'_eq : S.r - S.r' = Real.sqrt ((S.tr : ℝ) ^ 2 - 4 * (S.nm : ℝ)) := by
  unfold r r' rRoot rConj; ring

lemma r_sub_r'_pos : 0 < S.r - S.r' := by
  rw [S.r_sub_r'_eq]
  exact Real.sqrt_pos.mpr S.D_real_pos

lemma r'_lt_r : S.r' < S.r := by linarith [S.r_sub_r'_pos]

lemma norm_real : (S.d : ℝ) ^ 2 + (S.d : ℝ) * (S.c : ℝ) * (S.tr : ℝ)
    + (S.c : ℝ) ^ 2 * (S.nm : ℝ) = 1 := by
  exact_mod_cast S.hnorm

lemma eps_mul_eps' : S.eps * S.eps' = 1 := by
  unfold eps eps'
  have h := S.norm_real
  have h1 := S.r_add_r'
  have h2 := S.r_mul_r'
  calc ((S.d : ℝ) + (S.c : ℝ) * S.r) * ((S.d : ℝ) + (S.c : ℝ) * S.r')
      = (S.d : ℝ) ^ 2 + (S.d : ℝ) * (S.c : ℝ) * (S.r + S.r')
          + (S.c : ℝ) ^ 2 * (S.r * S.r') := by ring
    _ = 1 := by rw [h1, h2]; exact h

lemma eps'_eq_inv : S.eps' = S.eps⁻¹ := by
  have h := S.eps_mul_eps'
  exact eq_inv_of_mul_eq_one_right h

lemma eps_gt_one : 1 < S.eps := by
  unfold eps
  exact S.heps

lemma eps_pos : 0 < S.eps := by linarith [S.eps_gt_one]

lemma eps'_pos : 0 < S.eps' := by
  have h := S.eps'_eq_inv
  rw [h]
  exact inv_pos.mpr S.eps_pos

lemma Delta_pos : 0 < S.Delta := Real.log_pos S.eps_gt_one


/-! ### The integer matrices `M` and `M⁻¹` -/

lemma Minv_Mact (n : Pt) : S.Minv (S.Mact n) = n := by
  ext
  · simp only [Minv, Mact]
    calc S.d * ((S.d + S.c * S.tr) * n.1 - S.c * S.nm * n.2)
          + S.c * S.nm * (S.c * n.1 + S.d * n.2)
        = n.1 * (S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm) := by ring
      _ = n.1 := by
          have h : S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm = 1 := by
            rw [← S.hnorm]; ring
          rw [h, mul_one]
  · simp only [Minv, Mact]
    calc -S.c * ((S.d + S.c * S.tr) * n.1 - S.c * S.nm * n.2)
          + (S.d + S.c * S.tr) * (S.c * n.1 + S.d * n.2)
        = n.2 * (S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm) := by ring
      _ = n.2 := by
          have h : S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm = 1 := by
            rw [← S.hnorm]; ring
          rw [h, mul_one]

lemma Mact_Minv (n : Pt) : S.Mact (S.Minv n) = n := by
  ext
  · simp only [Minv, Mact]
    calc (S.d + S.c * S.tr) * (S.d * n.1 + S.c * S.nm * n.2)
          - S.c * S.nm * (-S.c * n.1 + (S.d + S.c * S.tr) * n.2)
        = n.1 * (S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm) := by ring
      _ = n.1 := by
          have h : S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm = 1 := by
            rw [← S.hnorm]; ring
          rw [h, mul_one]
  · simp only [Minv, Mact]
    calc S.c * (S.d * n.1 + S.c * S.nm * n.2)
          + S.d * (-S.c * n.1 + (S.d + S.c * S.tr) * n.2)
        = n.2 * (S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm) := by ring
      _ = n.2 := by
          have h : S.d * (S.d + S.c * S.tr) + S.c ^ 2 * S.nm = 1 := by
            rw [← S.hnorm]; ring
          rw [h, mul_one]

lemma Mpow_zero (n : Pt) : S.Mpow 0 n = n := rfl
lemma MinvPow_zero (n : Pt) : S.MinvPow 0 n = n := rfl
lemma Mpow_succ (k : ℕ) (n : Pt) : S.Mpow (k+1) n = S.Mact (S.Mpow k n) := rfl
lemma MinvPow_succ (k : ℕ) (n : Pt) : S.MinvPow (k+1) n = S.Minv (S.MinvPow k n) := rfl
lemma Mpow_succ' (k : ℕ) (n : Pt) : S.Mpow (k+1) n = S.Mpow k (S.Mact n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Mpow_succ, ih, ← Mpow_succ]
lemma MinvPow_succ' (k : ℕ) (n : Pt) : S.MinvPow (k+1) n = S.MinvPow k (S.Minv n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [MinvPow_succ, ih, ← MinvPow_succ]

lemma Mpow_MinvPow (k : ℕ) (n : Pt) : S.Mpow k (S.MinvPow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow_zero, MinvPow_zero]
  | succ k ih =>
      rw [Mpow_succ, MinvPow_succ']
      rw [ih (S.Minv n), S.Mact_Minv]

lemma MinvPow_Mpow (k : ℕ) (n : Pt) : S.MinvPow k (S.Mpow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow_zero, MinvPow_zero]
  | succ k ih =>
      rw [MinvPow_succ, Mpow_succ']
      rw [ih (S.Mact n), S.Minv_Mact]

/-! ### The quadratic form and the coordinates `u, v` -/

lemma Qr_mul_r_sub_r' (n : Pt) :
    S.Qr n * (S.r - S.r') = 2 * S.r * S.u n * S.v n - (S.tr : ℝ) * (S.u n) ^ 2 := by
  have h1 : S.r' = (S.tr : ℝ) - S.r := by linarith [S.r_add_r']
  have h2 : S.r * S.r' = (S.nm : ℝ) := S.r_mul_r'
  unfold Qr u v
  rw [h1] at h2 ⊢
  nlinarith [h2]

lemma Qr_eq_uv (n : Pt) :
    S.Qr n = (2 * S.r * S.u n * S.v n - (S.tr : ℝ) * (S.u n) ^ 2) / (S.r - S.r') := by
  rw [eq_div_iff (ne_of_gt S.r_sub_r'_pos)]
  exact S.Qr_mul_r_sub_r' n

lemma chamber_n4_pos {n : Pt} (hn : S.chamber n) : 0 < (n.1 : ℝ) := by
  have hr : 0 < S.r := S.r_pos
  have habs : 0 ≤ |(n.2 : ℝ)| := abs_nonneg _
  have := mul_nonneg hr.le habs
  unfold chamber at hn
  linarith

lemma chamber_components_pos {n : Pt} (hn : S.chamber n) :
    0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧ 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := by
  have h1 := S.chamber_n4_pos hn
  have hq1 : -(n.2 : ℝ) ≤ |(n.2 : ℝ)| := neg_le_abs _
  have hq2 : (n.2 : ℝ) ≤ |(n.2 : ℝ)| := le_abs_self _
  have hr := S.r_pos
  unfold chamber at hn
  constructor
  · have := mul_le_mul_of_nonneg_left hq1 hr.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left hq2 hr.le
    nlinarith

lemma u_pos {n : Pt} (hn : S.chamber n) : 0 < S.u n := by
  have hc := S.chamber_components_pos hn
  unfold u
  exact hc.2

lemma v_pos {n : Pt} (hn : S.chamber n) (hn0 : 0 < n.2) : 0 < S.v n := by
  have h0 : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast hn0
  have hu : 0 < S.u n := S.u_pos hn
  unfold v u at *
  nlinarith [hu, h0, S.r_sub_r'_pos]

lemma v_eq_u_add {n : Pt} : S.v n = S.u n + (S.r - S.r') * (n.2 : ℝ) := by
  unfold u v; ring

lemma q_eq_v_sub_u {n : Pt} :
    (n.2 : ℝ) = (S.v n - S.u n) / (S.r - S.r') := by
  have hne : S.r - S.r' ≠ 0 := ne_of_gt S.r_sub_r'_pos
  unfold u v
  field_simp [hne]
  ring

lemma q_pos_iff_v_gt_u {n : Pt} : 0 < (n.2 : ℝ) ↔ S.u n < S.v n := by
  have hne : 0 < S.r - S.r' := S.r_sub_r'_pos
  have hq := S.q_eq_v_sub_u (n := n)
  constructor
  · intro h
    have : 0 < (S.v n - S.u n) / (S.r - S.r') := by rwa [← hq]
    exact sub_pos.mp ((div_pos_iff_of_pos_right hne).mp this)
  · intro h
    have : 0 < (S.v n - S.u n) / (S.r - S.r') := by
      exact div_pos (sub_pos.mpr h) hne
    rwa [← hq] at this


lemma Qr_pos {n : Pt} (hn : S.chamber n) : 0 < S.Qr n := by
  have hc := S.chamber_components_pos hn
  have h1 : 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := hc.2
  have h2 : 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) := hc.1
  unfold Qr
  nlinarith

/-! ### Action of `M` and `M⁻¹` on `u, v` -/

lemma u_Mact (n : Pt) : S.u (S.Mact n) = S.eps' * S.u n := by
  have htr : (S.tr : ℝ) = S.r + S.r' := by linarith [S.r_add_r']
  have hnm : (S.nm : ℝ) = S.r * S.r' := (S.r_mul_r').symm
  unfold u Mact eps'
  push_cast
  rw [htr, hnm]
  ring

lemma v_Mact (n : Pt) : S.v (S.Mact n) = S.eps * S.v n := by
  have htr : (S.tr : ℝ) = S.r + S.r' := by linarith [S.r_add_r']
  have hnm : (S.nm : ℝ) = S.r * S.r' := (S.r_mul_r').symm
  unfold v Mact eps
  push_cast
  rw [htr, hnm]
  ring

lemma u_Minv (n : Pt) : S.u (S.Minv n) = S.eps * S.u n := by
  have htr : (S.tr : ℝ) = S.r + S.r' := by linarith [S.r_add_r']
  have hnm : (S.nm : ℝ) = S.r * S.r' := (S.r_mul_r').symm
  unfold u Minv eps
  push_cast
  rw [htr, hnm]
  ring

lemma v_Minv (n : Pt) : S.v (S.Minv n) = S.eps' * S.v n := by
  have htr : (S.tr : ℝ) = S.r + S.r' := by linarith [S.r_add_r']
  have hnm : (S.nm : ℝ) = S.r * S.r' := (S.r_mul_r').symm
  unfold v Minv eps'
  push_cast
  rw [htr, hnm]
  ring

lemma u_Mpow (k : ℕ) (n : Pt) : S.u (S.Mpow k n) = (S.eps' ^ k) * S.u n := by
  induction k with
  | zero => simp [Mpow_zero]
  | succ k ih =>
      rw [Mpow_succ, S.u_Mact, ih, pow_succ']
      ring

lemma v_Mpow (k : ℕ) (n : Pt) : S.v (S.Mpow k n) = (S.eps ^ k) * S.v n := by
  induction k with
  | zero => simp [Mpow_zero]
  | succ k ih =>
      rw [Mpow_succ, S.v_Mact, ih, pow_succ']
      ring

lemma u_MinvPow (k : ℕ) (n : Pt) : S.u (S.MinvPow k n) = (S.eps ^ k) * S.u n := by
  induction k with
  | zero => simp [MinvPow_zero]
  | succ k ih =>
      rw [MinvPow_succ, S.u_Minv, ih, pow_succ']
      ring

lemma v_MinvPow (k : ℕ) (n : Pt) : S.v (S.MinvPow k n) = (S.eps' ^ k) * S.v n := by
  induction k with
  | zero => simp [MinvPow_zero]
  | succ k ih =>
      rw [MinvPow_succ, S.v_Minv, ih, pow_succ']
      ring

lemma eps'_pow_eq_inv (k : ℕ) : S.eps' ^ k = (S.eps ^ k)⁻¹ := by
  rw [S.eps'_eq_inv, inv_pow]

/-! ### Primitivity under the unit action -/

lemma gcd_Mact (n : Pt) :
    Int.gcd (S.Mact n).1 (S.Mact n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Mact n).1 (S.Mact n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Mact n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Mact n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.d)
        (dvd_mul_of_dvd_right hg2 (S.c * S.nm))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hg1 (-S.c))
        (dvd_mul_of_dvd_right hg2 (S.d + S.c * S.tr))
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Mact n).1 := by
      simp only [Mact]
      exact dvd_sub (dvd_mul_of_dvd_right hh1 (S.d + S.c * S.tr))
        (dvd_mul_of_dvd_right hh2 (S.c * S.nm))
    have hm2 : (h : ℤ) ∣ (S.Mact n).2 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.c)
        (dvd_mul_of_dvd_right hh2 S.d)
    exact Int.dvd_gcd hm1 hm2

lemma gcd_Minv (n : Pt) :
    Int.gcd (S.Minv n).1 (S.Minv n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Minv n).1 (S.Minv n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Minv n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Minv n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 (S.d + S.c * S.tr))
        (by
          have h := dvd_mul_of_dvd_right hg2 (S.c * S.nm)
          have hneg : (g : ℤ) ∣ -(S.c * S.nm * (S.Minv n).2) := dvd_neg.mpr h
          simpa [mul_comm, mul_left_comm, mul_assoc] using hneg)
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.c)
        (dvd_mul_of_dvd_right hg2 S.d)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Minv n).1 := by
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.d)
        (dvd_mul_of_dvd_right hh2 (S.c * S.nm))
    have hm2 : (h : ℤ) ∣ (S.Minv n).2 := by
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hh1 (-S.c))
        (dvd_mul_of_dvd_right hh2 (S.d + S.c * S.tr))
    exact Int.dvd_gcd hm1 hm2

lemma primitive_Mact {n : Pt} (hn : primitive n) : primitive (S.Mact n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Mact]; exact hn

lemma primitive_Minv {n : Pt} (hn : primitive n) : primitive (S.Minv n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Minv]; exact hn

lemma primitive_Mpow (k : ℕ) {n : Pt} (hn : primitive n) :
    primitive (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow_zero] using hn
  | succ k ih => rw [Mpow_succ]; exact S.primitive_Mact ih

lemma primitive_MinvPow (k : ℕ) {n : Pt} (hn : primitive n) :
    primitive (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow_zero] using hn
  | succ k ih => rw [MinvPow_succ]; exact S.primitive_Minv ih

/-! ### The orbit data `m_O, w_O, alpha_O, lambda_O, eta_{O,k}, W_{O,k}` -/

noncomputable def mO (d : Pt) : ℝ := S.u d * S.v d
noncomputable def wO (d : Pt) : ℝ := ((S.r - S.r') / (2 * S.r * S.mO d)) ^ 3
noncomputable def alpha (d : Pt) : ℝ :=
  (1 / 2) * Real.log (2 * S.r * S.v d / ((S.r - S.r') * S.u d))
noncomputable def lam (d : Pt) : ℝ :=
  (S.tr : ℝ) * (S.u d) ^ 2 / (2 * S.r * S.mO d)
noncomputable def epow (k : ℕ) : ℝ := (S.eps ^ (2 * k))⁻¹
noncomputable def eta (d : Pt) (k : ℕ) : ℝ :=
  (k : ℝ) * S.Delta + S.alpha d + (1 / 2) * Real.log (1 - S.lam d * S.epow k)
noncomputable def Wk (d : Pt) (k : ℕ) : ℝ :=
  S.wO d / (1 - S.lam d * S.epow k) ^ 3

/-- Reduced primitive chamber directions with `n_0 > 0` and `M⁻¹ d` not in the positive
half-chamber, i.e. `v/u ≤ eps²`. -/
noncomputable def Reduced (d : Pt) : Prop :=
  primitive d ∧ S.chamber d ∧ 0 < d.2 ∧ S.v d ≤ S.eps ^ 2 * S.u d


lemma reduced_primitive {d : Pt} (hd : S.Reduced d) : primitive d := hd.1
lemma reduced_chamber {d : Pt} (hd : S.Reduced d) : S.chamber d := hd.2.1
lemma reduced_q_pos {d : Pt} (hd : S.Reduced d) : 0 < d.2 := hd.2.2.1
lemma reduced_v_le {d : Pt} (hd : S.Reduced d) : S.v d ≤ S.eps ^ 2 * S.u d := hd.2.2.2

lemma reduced_u_pos {d : Pt} (hd : S.Reduced d) : 0 < S.u d := S.u_pos hd.2.1
lemma reduced_v_pos {d : Pt} (hd : S.Reduced d) : 0 < S.v d := S.v_pos hd.2.1 hd.2.2.1
lemma reduced_u_lt_v {d : Pt} (hd : S.Reduced d) : S.u d < S.v d := by
  have hq : 0 < (d.2 : ℝ) := by exact_mod_cast hd.2.2.1
  exact (S.q_pos_iff_v_gt_u).mp hq
lemma reduced_mO_pos {d : Pt} (hd : S.Reduced d) : 0 < S.mO d :=
  mul_pos (S.reduced_u_pos hd) (S.reduced_v_pos hd)

/-! ### Chamber, positivity and the fundamental domain -/

lemma chamber_Mact_qpos {n : Pt} (hn : S.chamber n) (hq : 0 < n.2) :
    S.chamber (S.Mact n) ∧ 0 < (S.Mact n).2 := by
  have hn0 : 0 < (n.2 : ℝ) := by exact_mod_cast hq
  have hu := S.u_pos hn
  have hv := S.v_pos hn hq
  have huv : S.u n < S.v n := (S.q_pos_iff_v_gt_u).mp hn0
  have heps := S.eps_gt_one
  have heps' : 0 < S.eps' := S.eps'_pos
  have hu' : 0 < S.u (S.Mact n) := by rw [S.u_Mact]; positivity
  have hv' : 0 < S.v (S.Mact n) := by rw [S.v_Mact]; positivity
  have huv' : S.u (S.Mact n) < S.v (S.Mact n) := by
    rw [S.u_Mact, S.v_Mact, S.eps'_eq_inv]
    have h1 : S.eps⁻¹ * S.u n < S.eps * S.v n := by
      have h2 : S.eps⁻¹ < S.eps := by
        have hmul : S.eps⁻¹ * S.eps = 1 := inv_mul_cancel₀ (ne_of_gt S.eps_pos)
        have hlt : S.eps⁻¹ * S.eps < 1 * S.eps := by rw [hmul]; linarith [heps]
        have := (mul_lt_mul_iff_of_pos_right S.eps_pos).mp hlt
        linarith
      nlinarith [hu, hv, huv, h2]
    exact h1
  have hq'R : 0 < ((S.Mact n).2 : ℝ) := (S.q_pos_iff_v_gt_u).mpr huv'
  have hq' : 0 < (S.Mact n).2 := by exact_mod_cast hq'R
  refine ⟨?_, hq'⟩
  -- chamber with q>0 is equivalent to u>0
  have hc := S.chamber_components_pos hn
  unfold chamber
  have hqabs : |((S.Mact n).2 : ℝ)| = ((S.Mact n).2 : ℝ) := abs_of_pos hq'R
  rw [hqabs]
  have : (S.Mact n).1 - S.r * ((S.Mact n).2 : ℝ) = S.u (S.Mact n) := rfl
  linarith

lemma chamber_Mpow_qpos (k : ℕ) {n : Pt} (hn : S.chamber n) (hq : 0 < n.2) :
    S.chamber (S.Mpow k n) ∧ 0 < (S.Mpow k n).2 := by
  induction k with
  | zero => simpa [Mpow_zero] using And.intro hn hq
  | succ k ih =>
      rw [Mpow_succ]
      exact S.chamber_Mact_qpos ih.1 ih.2

lemma u_Mpow_pos (k : ℕ) {n : Pt} (hn : S.chamber n) :
    0 < S.u (S.Mpow k n) := by
  have h := S.u_Mpow k n
  rw [h]
  have heps' : 0 < S.eps' := S.eps'_pos
  exact mul_pos (pow_pos heps' k) (S.u_pos hn)

lemma v_Mpow_pos (k : ℕ) {n : Pt} (hn : S.chamber n) (hq : 0 < n.2) :
    0 < S.v (S.Mpow k n) := by
  have hch := (S.chamber_Mpow_qpos k hn hq).1
  have hqk := (S.chamber_Mpow_qpos k hn hq).2
  exact S.v_pos hch hqk

lemma ne_zero_u {n : Pt} (hn : S.chamber n) : S.u n ≠ 0 := ne_of_gt (S.u_pos hn)

lemma Qr_eq_factor {d : Pt} (hd : S.Reduced d) :
    S.Qr d = (2 * S.r * S.mO d / (S.r - S.r')) * (1 - S.lam d) := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  rw [S.Qr_eq_uv d]
  unfold lam mO
  field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt S.r_pos, ne_of_gt S.r_sub_r'_pos]

lemma lam_lt_one {d : Pt} (hd : S.Reduced d) : S.lam d < 1 := by
  have hQ := S.Qr_pos (S.reduced_chamber hd)
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hfac : 0 < 2 * S.r * S.mO d / (S.r - S.r') := by
    have hr := S.r_pos
    have hdpos := S.r_sub_r'_pos
    unfold mO
    positivity
  rw [S.Qr_eq_factor hd] at hQ
  have hone : 0 < 1 - S.lam d := pos_of_mul_pos_right hQ hfac.le
  linarith

lemma one_sub_lam_pos {d : Pt} (hd : S.Reduced d) : 0 < 1 - S.lam d := by
  linarith [S.lam_lt_one hd]

lemma lam_eq_ratio (d : Pt) (hu : S.u d ≠ 0) (hv : S.v d ≠ 0) :
    S.lam d = (S.tr : ℝ) * S.u d / (2 * S.r * S.v d) := by
  unfold lam mO
  field_simp [hu, hv, ne_of_gt S.r_pos]

lemma lam_neg_of_tr_neg {d : Pt} (hd : S.Reduced d) (hT : (S.tr : ℝ) < 0) : S.lam d < 0 := by
  rw [S.lam_eq_ratio d (ne_of_gt (S.reduced_u_pos hd)) (ne_of_gt (S.reduced_v_pos hd))]
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hr := S.r_pos
  have hnum : (S.tr : ℝ) * S.u d < 0 := mul_neg_of_neg_of_pos hT hu
  have hden : 0 < 2 * S.r * S.v d := by positivity
  exact div_neg_of_neg_of_pos hnum hden

lemma lam_nonneg_of_tr_nonneg (d : Pt) (hT : 0 ≤ (S.tr : ℝ)) (hu : 0 < S.u d) (hv : 0 < S.v d) :
    0 ≤ S.lam d := by
  rw [S.lam_eq_ratio d (ne_of_gt hu) (ne_of_gt hv)]
  have hr := S.r_pos
  positivity

lemma u_Mpow_div (k : ℕ) (d : Pt) :
    S.u (S.Mpow k d) = S.u d / S.eps ^ k := by
  rw [S.u_Mpow, S.eps'_eq_inv, inv_pow]
  field_simp [ne_of_gt (pow_pos S.eps_pos k)]

lemma epow_eq_inv_sq (k : ℕ) : S.epow k = ((S.eps ^ k) ^ 2)⁻¹ := by
  unfold epow
  have h : 2 * k = k * 2 := by ring
  rw [h, pow_mul]

lemma Qr_Mpow_formula {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    S.Qr (S.Mpow k d) =
      (2 * S.r * S.mO d / (S.r - S.r')) * (1 - S.lam d * S.epow k) := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hE : 0 < S.eps ^ k := pow_pos S.eps_pos k
  have hQ := S.Qr_eq_uv (S.Mpow k d)
  rw [hQ, S.u_Mpow_div k d, S.v_Mpow k d, S.epow_eq_inv_sq k]
  unfold lam mO
  rw [show ((S.eps ^ k) ^ 2)⁻¹ = (S.eps ^ k)⁻¹ ^ 2 by rw [inv_pow]]
  field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt hE, ne_of_gt S.r_pos, ne_of_gt S.r_sub_r'_pos]


lemma rap_eq_log {n : Pt} (hn : S.chamber n) :
    S.rap n = (1 / 2) * Real.log (((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ))) := by
  unfold rap
  have hc := S.chamber_components_pos hn
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_le_iff₀ hn4]; linarith [hc.1]
  rw [Real.artanh_eq_half_log hmem]
  congr 2
  field_simp [ne_of_gt hn4]

lemma p_add_rq_eq (n : Pt) :
    (n.1 : ℝ) + S.r * (n.2 : ℝ) =
      (2 * S.r * S.v n - (S.tr : ℝ) * S.u n) / (S.r - S.r') := by
  have htr : (S.tr : ℝ) = S.r + S.r' := (S.r_add_r').symm
  unfold u v
  rw [htr]
  field_simp [ne_of_gt S.r_sub_r'_pos]
  ring

lemma Qr_Mpow_pos {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    0 < S.Qr (S.Mpow k d) := by
  have hch := (S.chamber_Mpow_qpos k hd.2.1 hd.2.2.1).1
  exact S.Qr_pos hch

lemma one_sub_lam_epow_pos {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    0 < 1 - S.lam d * S.epow k := by
  have hQ := S.Qr_Mpow_pos hd k
  have hQf := S.Qr_Mpow_formula hd k
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hfac : 0 < 2 * S.r * S.mO d / (S.r - S.r') := by
    have hr := S.r_pos
    have hdpos := S.r_sub_r'_pos
    unfold mO
    positivity
  rw [hQf] at hQ
  exact pos_of_mul_pos_right hQ hfac.le

lemma wO_pos {d : Pt} (hd : S.Reduced d) : 0 < S.wO d := by
  unfold wO
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hr := S.r_pos
  have hdpos := S.r_sub_r'_pos
  have hm : 0 < S.mO d := mul_pos hu hv
  positivity

lemma Wk_eq_inv_cube {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    S.Wk d k = (S.Qr (S.Mpow k d))⁻¹ ^ 3 := by
  unfold Wk wO
  rw [S.Qr_Mpow_formula hd k]
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hm : 0 < S.mO d := mul_pos hu hv
  have hr := S.r_pos
  have hdpos := S.r_sub_r'_pos
  have hZ := S.one_sub_lam_epow_pos hd k
  have hfac : (0 : ℝ) < 2 * S.r * S.mO d / (S.r - S.r') := by positivity
  have hA : 0 < (S.r - S.r') / (2 * S.r * S.mO d) := by positivity
  have hZne : 1 - S.lam d * S.epow k ≠ 0 := ne_of_gt hZ
  have hfacne : 2 * S.r * S.mO d / (S.r - S.r') ≠ 0 := ne_of_gt hfac
  rw [div_eq_mul_inv]
  rw [inv_pow]
  congr 1
  field_simp [ne_of_gt hm, ne_of_gt hr, ne_of_gt hdpos, hZne, hfacne]

lemma Wk_pos {d : Pt} (hd : S.Reduced d) (k : ℕ) : 0 < S.Wk d k := by
  rw [S.Wk_eq_inv_cube hd k]
  have hQ := S.Qr_Mpow_pos hd k
  positivity

lemma ratio_factor {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    (((S.Mpow k d).1 : ℝ) + S.r * ((S.Mpow k d).2 : ℝ)) /
        (((S.Mpow k d).1 : ℝ) - S.r * ((S.Mpow k d).2 : ℝ))
      = S.eps ^ (2 * k) * (2 * S.r * S.v d / ((S.r - S.r') * S.u d)) *
          (1 - S.lam d * S.epow k) := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hden : (((S.Mpow k d).1 : ℝ) - S.r * ((S.Mpow k d).2 : ℝ)) = S.u (S.Mpow k d) := rfl
  rw [hden]
  rw [S.p_add_rq_eq (S.Mpow k d)]
  rw [S.u_Mpow_div k d]
  -- now rewrite v(Mpow k d)
  rw [S.v_Mpow k d]
  unfold lam epow mO
  have hE : S.eps ^ k ≠ 0 := pow_ne_zero k (ne_of_gt S.eps_pos)
  have hR : S.r - S.r' ≠ 0 := ne_of_gt S.r_sub_r'_pos
  have htr : (S.tr : ℝ) = S.r + S.r' := (S.r_add_r').symm
  have hpow : S.eps ^ (2 * k) = (S.eps ^ k) ^ 2 := by
    rw [show 2 * k = k * 2 by ring, pow_mul]
  rw [htr, hpow]
  field_simp [ne_of_gt hu, ne_of_gt hv, hE, hR, ne_of_gt S.r_pos]

lemma rap_Mpow_eq_eta {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    S.rap (S.Mpow k d) = S.eta d k := by
  have hch := (S.chamber_Mpow_qpos k hd.2.1 hd.2.2.1).1
  rw [S.rap_eq_log hch, S.ratio_factor hd k]
  unfold eta alpha Delta
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hE : 0 < S.eps ^ (2 * k) := pow_pos S.eps_pos (2 * k)
  have hR : 0 < 2 * S.r * S.v d / ((S.r - S.r') * S.u d) := by
    have hr := S.r_pos
    have hdpos := S.r_sub_r'_pos
    positivity
  have hZ := S.one_sub_lam_epow_pos hd k
  rw [Real.log_mul (ne_of_gt (mul_pos hE hR)) (ne_of_gt hZ)]
  rw [Real.log_mul (ne_of_gt hE) (ne_of_gt hR)]
  have hlog : Real.log (S.eps ^ (2 * k)) = (2 * k : ℝ) * Real.log S.eps := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog]
  ring


/-! ### The logarithmic coordinate `alpha` and the fundamental domain -/

noncomputable def alphaMin : ℝ :=
  (1 / 2) * Real.log (2 * S.r / (S.r - S.r'))

lemma ratio_pos_of_chamber_qpos {n : Pt} (hn : S.chamber n) (hq : 0 < n.2) :
    0 < 2 * S.r * S.v n / ((S.r - S.r') * S.u n) := by
  have hu := S.u_pos hn
  have hv := S.v_pos hn hq
  have hr := S.r_pos
  have hd := S.r_sub_r'_pos
  positivity

lemma ratio_base_pos : 0 < 2 * S.r / (S.r - S.r') := by
  have hr := S.r_pos
  have hd := S.r_sub_r'_pos
  positivity

lemma alpha_Mact {n : Pt} (hu : 0 < S.u n) (hv : 0 < S.v n) :
    S.alpha (S.Mact n) = S.alpha n + S.Delta := by
  unfold alpha Delta
  have hratio : 2 * S.r * S.v (S.Mact n) / ((S.r - S.r') * S.u (S.Mact n))
      = S.eps ^ 2 * (2 * S.r * S.v n / ((S.r - S.r') * S.u n)) := by
    rw [S.u_Mact, S.v_Mact, S.eps'_eq_inv]
    have hr := S.r_pos
    have hd := S.r_sub_r'_pos
    have he := S.eps_pos
    field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt hd, ne_of_gt he, ne_of_gt hr]
  rw [hratio]
  have hR : 0 < 2 * S.r * S.v n / ((S.r - S.r') * S.u n) := by
    have hr := S.r_pos; have hd := S.r_sub_r'_pos; positivity
  have he2 : 0 < S.eps ^ 2 := pow_pos S.eps_pos 2
  rw [Real.log_mul (ne_of_gt he2) (ne_of_gt hR), Real.log_pow]
  ring

lemma chamber_iff_u_pos_and_v_gt_u (n : Pt) : S.chamber n ∧ 0 < (n.2 : ℝ) ↔ 0 < S.u n ∧ S.u n < S.v n := by
  constructor
  · intro h
    exact ⟨S.u_pos h.1, (S.q_pos_iff_v_gt_u).mp h.2⟩
  · intro h
    have hqR : 0 < (n.2 : ℝ) := (S.q_pos_iff_v_gt_u).mpr h.2
    refine ⟨?_, hqR⟩
    unfold chamber
    rw [abs_of_pos hqR]
    have : (n.1 : ℝ) - S.r * (n.2 : ℝ) = S.u n := rfl
    linarith

lemma u_Minv_pos {n : Pt} (hu : 0 < S.u n) : 0 < S.u (S.Minv n) := by
  rw [S.u_Minv]
  have he : 0 < S.eps := S.eps_pos
  positivity

lemma v_Minv_pos {n : Pt} (hv : 0 < S.v n) : 0 < S.v (S.Minv n) := by
  rw [S.v_Minv]
  have he : 0 < S.eps' := S.eps'_pos
  positivity

lemma alpha_Minv {n : Pt} (hu : 0 < S.u n) (hv : 0 < S.v n) :
    S.alpha (S.Minv n) = S.alpha n - S.Delta := by
  have hMn : S.Mact (S.Minv n) = n := S.Mact_Minv n
  have hu' := S.u_Minv_pos hu
  have hv' := S.v_Minv_pos hv
  have h := S.alpha_Mact hu' hv'
  rw [hMn] at h
  linarith

lemma u_MinvPow_pos (k : ℕ) {n : Pt} (hu : 0 < S.u n) :
    0 < S.u (S.MinvPow k n) := by
  rw [S.u_MinvPow]
  have he : 0 < S.eps := S.eps_pos
  positivity

lemma v_MinvPow_pos (k : ℕ) {n : Pt} (hv : 0 < S.v n) :
    0 < S.v (S.MinvPow k n) := by
  rw [S.v_MinvPow]
  have he : 0 < S.eps' := S.eps'_pos
  positivity

lemma alpha_MinvPow (k : ℕ) {n : Pt} (hu : 0 < S.u n) (hv : 0 < S.v n) :
    S.alpha (S.MinvPow k n) = S.alpha n - (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [MinvPow_zero]
  | succ k ih =>
      rw [MinvPow_succ]
      have hu' := S.u_MinvPow_pos k hu
      have hv' := S.v_MinvPow_pos k hv
      have hstep := S.alpha_Minv hu' hv'
      rw [hstep, ih]
      push_cast
      ring

lemma alpha_Mpow (k : ℕ) {n : Pt} (hu : 0 < S.u n) (hv : 0 < S.v n) :
    S.alpha (S.Mpow k n) = S.alpha n + (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [Mpow_zero]
  | succ k ih =>
      rw [Mpow_succ]
      -- alpha_Mact needs u,v of Mpow k n
      have hu' : 0 < S.u (S.Mpow k n) := by
        rw [S.u_Mpow]
        have he : 0 < S.eps' := S.eps'_pos
        positivity
      have hv' : 0 < S.v (S.Mpow k n) := by
        rw [S.v_Mpow]
        have he : 0 < S.eps := S.eps_pos
        positivity
      have hstep := S.alpha_Mact hu' hv'
      rw [hstep, ih]
      push_cast
      ring

lemma alpha_gt_alphaMin {n : Pt} (hn : S.chamber n) (hq : 0 < n.2) :
    S.alphaMin < S.alpha n := by
  unfold alphaMin alpha
  have hu := S.u_pos hn
  have hv := S.v_pos hn hq
  have huv : S.u n < S.v n := (S.q_pos_iff_v_gt_u).mp (by exact_mod_cast hq)
  have hR0 := S.ratio_base_pos
  have hR := S.ratio_pos_of_chamber_qpos hn hq
  have hlt : 2 * S.r / (S.r - S.r') < 2 * S.r * S.v n / ((S.r - S.r') * S.u n) := by
    have hvdiv : 1 < S.v n / S.u n := by
      rw [one_lt_div hu]; exact huv
    have hrew : 2 * S.r * S.v n / ((S.r - S.r') * S.u n)
        = (2 * S.r / (S.r - S.r')) * (S.v n / S.u n) := by
      field_simp [ne_of_gt hu, ne_of_gt S.r_sub_r'_pos]
    rw [hrew]
    nlinarith [hR0, hvdiv]
  have hlog := Real.log_lt_log hR0 hlt
  linarith

lemma alpha_le_alphaMin_add_Delta_iff {n : Pt} (hu : 0 < S.u n) (hv : 0 < S.v n) :
    S.alpha n ≤ S.alphaMin + S.Delta ↔ S.v n ≤ S.eps ^ 2 * S.u n := by
  have hR0 := S.ratio_base_pos
  have hR : 0 < 2 * S.r * S.v n / ((S.r - S.r') * S.u n) := by
    have hr := S.r_pos; have hd := S.r_sub_r'_pos; positivity
  have he2 : 0 < S.eps ^ 2 := pow_pos S.eps_pos 2
  have hprod : 0 < (2 * S.r / (S.r - S.r')) * S.eps ^ 2 := mul_pos hR0 he2
  have hlogA : 2 * S.alpha n = Real.log (2 * S.r * S.v n / ((S.r - S.r') * S.u n)) := by
    unfold alpha; ring
  have hlogB : 2 * (S.alphaMin + S.Delta)
      = Real.log ((2 * S.r / (S.r - S.r')) * S.eps ^ 2) := by
    unfold alphaMin Delta
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt he2), Real.log_pow]
    ring
  have hratio : (2 * S.r / (S.r - S.r')) * S.eps ^ 2
      = 2 * S.r * (S.eps ^ 2 * S.u n) / ((S.r - S.r') * S.u n) := by
    field_simp [ne_of_gt hu, ne_of_gt S.r_sub_r'_pos]
  constructor
  · intro hle
    have hle' : 2 * S.alpha n ≤ 2 * (S.alphaMin + S.Delta) := by linarith
    rw [hlogA, hlogB] at hle'
    have hle'' : 2 * S.r * S.v n / ((S.r - S.r') * S.u n)
        ≤ (2 * S.r / (S.r - S.r')) * S.eps ^ 2 :=
      (Real.log_le_log_iff hR hprod).mp hle'
    rw [hratio] at hle''
    have hD : 0 < (S.r - S.r') * S.u n := mul_pos S.r_sub_r'_pos hu
    have h1 : 2 * S.r * S.v n ≤ 2 * S.r * (S.eps ^ 2 * S.u n) :=
      (div_le_div_iff_of_pos_right hD).mp hle''
    nlinarith [h1, S.r_pos]
  · intro hle
    have hle' : 2 * S.r * S.v n / ((S.r - S.r') * S.u n)
        ≤ (2 * S.r / (S.r - S.r')) * S.eps ^ 2 := by
      rw [hratio]
      have hD : 0 < (S.r - S.r') * S.u n := mul_pos S.r_sub_r'_pos hu
      have hnum : 2 * S.r * S.v n ≤ 2 * S.r * (S.eps ^ 2 * S.u n) := by
        nlinarith [hle, S.r_pos]
      exact div_le_div_of_nonneg_right hnum hD.le
    have hle'' : Real.log (2 * S.r * S.v n / ((S.r - S.r') * S.u n))
        ≤ Real.log ((2 * S.r / (S.r - S.r')) * S.eps ^ 2) :=
      Real.log_le_log hR hle'
    rw [← hlogA, ← hlogB] at hle''
    linarith

lemma reduced_iff_alpha {d : Pt} (hd : S.chamber d) (hq : 0 < d.2) :
    S.Reduced d ↔ primitive d ∧ S.alphaMin < S.alpha d ∧ S.alpha d ≤ S.alphaMin + S.Delta := by
  constructor
  · intro hr
    refine ⟨hr.1, S.alpha_gt_alphaMin hd hq, ?_⟩
    exact (S.alpha_le_alphaMin_add_Delta_iff (S.u_pos hd) (S.v_pos hd hq)).mpr hr.2.2.2
  · intro h
    refine ⟨h.1, hd, hq, ?_⟩
    exact (S.alpha_le_alphaMin_add_Delta_iff (S.u_pos hd) (S.v_pos hd hq)).mp h.2.2


lemma alpha_gt_alphaMin_iff {n : Pt} (hu : 0 < S.u n) (hv : 0 < S.v n) :
    S.alphaMin < S.alpha n ↔ S.u n < S.v n := by
  unfold alphaMin alpha
  have hR0 := S.ratio_base_pos
  have hR : 0 < 2 * S.r * S.v n / ((S.r - S.r') * S.u n) := by
    have hr := S.r_pos; have hd := S.r_sub_r'_pos; positivity
  have hlog : (1 / 2) * Real.log (2 * S.r / (S.r - S.r')) <
      (1 / 2) * Real.log (2 * S.r * S.v n / ((S.r - S.r') * S.u n))
      ↔ Real.log (2 * S.r / (S.r - S.r')) <
        Real.log (2 * S.r * S.v n / ((S.r - S.r') * S.u n)) := by
    constructor <;> intro h <;> linarith
  rw [hlog, Real.log_lt_log_iff hR0 hR]
  have hEq : 2 * S.r * S.v n / ((S.r - S.r') * S.u n)
      = (2 * S.r / (S.r - S.r')) * (S.v n / S.u n) := by
    field_simp [ne_of_gt hu, ne_of_gt S.r_sub_r'_pos]
  rw [hEq]
  constructor
  · intro h
    have h' : (2 * S.r / (S.r - S.r')) * 1
        < (2 * S.r / (S.r - S.r')) * (S.v n / S.u n) := by
      simpa using h
    have h2 := (mul_lt_mul_iff_of_pos_left hR0).mp h'
    exact (one_lt_div hu).mp h2
  · intro h
    have h2 : 1 < S.v n / S.u n := (one_lt_div hu).mpr h
    have h' := mul_lt_mul_of_pos_left h2 hR0
    simpa using h'

/-! ### Primitive scaling and the ladder decomposition -/

lemma exists_primitive_scale {n : Pt} (hn1 : n.1 ≠ 0) :
    ∃ (m : ℤ) (d : Pt), 0 < m ∧ primitive d ∧ n = scale m d := by
  let g : ℕ := Int.gcd n.1 n.2
  have hgpos : 0 < g := by
    show 0 < Int.gcd n.1 n.2
    rw [Int.gcd_pos_iff]
    exact Or.inl hn1
  have hg1 : (g : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
  have hmul1 : (g : ℤ) * (n.1 / (g : ℤ)) = n.1 := by
    rw [mul_comm]; exact Int.ediv_mul_cancel hg1
  have hmul2 : (g : ℤ) * (n.2 / (g : ℤ)) = n.2 := by
    rw [mul_comm]; exact Int.ediv_mul_cancel hg2
  refine ⟨(g : ℤ), (n.1 / (g : ℤ), n.2 / (g : ℤ)), ?_, ?_, ?_⟩
  · exact_mod_cast hgpos
  · unfold primitive
    have hg_eq : Int.gcd n.1 n.2 =
        (g : ℤ).natAbs * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) := by
      conv_lhs => rw [← hmul1, ← hmul2]
      exact Int.gcd_mul_left (g : ℤ) _ _
    have hgnat : (g : ℤ).natAbs = g := by simp
    have hnat : g = g * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) := by
      rw [← hgnat] at hg_eq
      exact hg_eq
    have hone : g * Int.gcd (n.1 / (g : ℤ)) (n.2 / (g : ℤ)) = g * 1 := by
      rw [mul_one]; exact hnat.symm
    exact Nat.mul_left_cancel hgpos hone
  · ext
    · simp only [scale]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hg1).symm
    · simp only [scale]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hg2).symm

lemma gcd_scale_primitive {m : ℤ} {x : Pt} (hx : primitive x) :
    Int.gcd (scale m x).1 (scale m x).2 = m.natAbs := by
  unfold scale
  rw [Int.gcd_mul_left]
  unfold primitive at hx
  rw [hx, mul_one]

noncomputable def ladderPoint
    (t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d}) : Pt :=
  scale t.1.1 (S.Mpow t.2.1 t.2.2.1)

lemma exists_ladderRep_pos {n : Pt} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃ t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d},
      S.ladderPoint t = n := by
  have hn1R : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hn1Z : n.1 ≠ 0 := by
    intro h; rw [h] at hn1R; norm_num at hn1R
  obtain ⟨m, d, hm, hprim, hnd⟩ := exists_primitive_scale hn1Z
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn0R : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast hn0
  have hn1R' : (n.1 : ℝ) = (m : ℝ) * (d.1 : ℝ) := by
    have h1 := congrArg Prod.fst hnd
    simp only [scale] at h1
    exact_mod_cast h1
  have hn2R : (n.2 : ℝ) = (m : ℝ) * (d.2 : ℝ) := by
    have h2 := congrArg Prod.snd hnd
    simp only [scale] at h2
    exact_mod_cast h2
  have hd0R : 0 < (d.2 : ℝ) := by
    rw [hn2R] at hn0R
    exact pos_of_mul_pos_right hn0R hmR.le
  have hd0 : 0 < d.2 := by exact_mod_cast hd0R
  have hdch : S.chamber d := by
    unfold chamber at hn ⊢
    rw [hn1R', hn2R, abs_mul, abs_of_pos hmR] at hn
    have hn' : (m : ℝ) * (S.r * |(d.2 : ℝ)|) < (m : ℝ) * (d.1 : ℝ) := by
      nlinarith [hn]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp hn'
  have hdu : 0 < S.u d := S.u_pos hdch
  have hdv : 0 < S.v d := S.v_pos hdch hd0
  have hdalpha_gt : S.alphaMin < S.alpha d :=
    (S.alpha_gt_alphaMin_iff hdu hdv).mpr ((S.q_pos_iff_v_gt_u).mp hd0R)
  -- unique integer shift to the fundamental interval
  obtain ⟨k, hk, huniq⟩ := existsUnique_sub_zsmul_mem_Ioc S.Delta_pos (S.alpha d) S.alphaMin
  have hk' : S.alphaMin < S.alpha d - (k : ℝ) * S.Delta ∧
      S.alpha d - (k : ℝ) * S.Delta ≤ S.alphaMin + S.Delta := by
    simpa [zsmul_eq_mul] using hk
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have hkneg : k < 0 := lt_of_not_ge hneg
    have hk_le : k ≤ -1 := by omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
    nlinarith [hk'.2, hdalpha_gt, S.Delta_pos]
  let K : ℕ := k.toNat
  have hKint : (K : ℤ) = k := Int.toNat_of_nonneg hk0
  have hKreal : (K : ℝ) = (k : ℝ) := by exact_mod_cast hKint
  have hdred : S.Reduced (S.MinvPow K d) := by
    have hu' := S.u_MinvPow_pos K hdu
    have hv' := S.v_MinvPow_pos K hdv
    have hα := S.alpha_MinvPow K hdu hdv
    rw [hKreal] at hα
    have hα' : S.alphaMin < S.alpha (S.MinvPow K d) ∧
        S.alpha (S.MinvPow K d) ≤ S.alphaMin + S.Delta := by
      constructor <;> linarith [hα, hk'.1, hk'.2]
    have huv : S.u (S.MinvPow K d) < S.v (S.MinvPow K d) :=
      (S.alpha_gt_alphaMin_iff hu' hv').mp hα'.1
    have hqR : 0 < ((S.MinvPow K d).2 : ℝ) := (S.q_pos_iff_v_gt_u).mpr huv
    have hq : 0 < (S.MinvPow K d).2 := by exact_mod_cast hqR
    have hch : S.chamber (S.MinvPow K d) :=
      ((S.chamber_iff_u_pos_and_v_gt_u (S.MinvPow K d)).mpr ⟨hu', huv⟩).1
    exact (S.reduced_iff_alpha hch hq).mpr
      ⟨S.primitive_MinvPow K hprim, hα'.1, hα'.2⟩
  refine ⟨(⟨m, hm⟩, K, ⟨S.MinvPow K d, hdred⟩), ?_⟩
  unfold ladderPoint
  rw [S.Mpow_MinvPow K d]
  exact hnd.symm

lemma ladderRep_pos_unique {n : Pt} {t u :
    {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d}}
    (ht : S.ladderPoint t = n) (hu : S.ladderPoint u = n) : t = u := by
  rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
  rcases u with ⟨⟨m', hm'⟩, k', ⟨d', hd'⟩⟩
  simp only [ladderPoint] at ht hu
  have hpt : scale m (S.Mpow k d) = scale m' (S.Mpow k' d') := ht.trans hu.symm
  have hgcd1 : Int.gcd n.1 n.2 = m.natAbs := by
    rw [← ht]
    exact gcd_scale_primitive (S.primitive_Mpow k hd.1)
  have hgcd2 : Int.gcd n.1 n.2 = m'.natAbs := by
    rw [← hu]
    exact gcd_scale_primitive (S.primitive_Mpow k' hd'.1)
  have hm_eq : m = m' := by
    have hnat : m.natAbs = m'.natAbs := hgcd1.symm.trans hgcd2
    have h1 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
    have h2 : (m'.natAbs : ℤ) = m' := Int.natAbs_of_nonneg hm'.le
    rw [← h1, ← h2, hnat]
  subst hm_eq
  have hMpow : S.Mpow k d = S.Mpow k' d' := by
    have hpt' : scale m (S.Mpow k d) = scale m (S.Mpow k' d') := hpt
    simp only [scale] at hpt'
    exact Prod.ext (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.fst hpt'))
      (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.snd hpt'))
  have hα_eq := congrArg S.alpha hMpow
  have hdu := S.reduced_u_pos hd
  have hdv := S.reduced_v_pos hd
  have hdu' := S.reduced_u_pos hd'
  have hdv' := S.reduced_v_pos hd'
  rw [S.alpha_Mpow k hdu hdv, S.alpha_Mpow k' hdu' hdv'] at hα_eq
  have hd_lo : S.alphaMin < S.alpha d := (S.alpha_gt_alphaMin_iff hdu hdv).mpr (S.reduced_u_lt_v hd)
  have hd_hi : S.alpha d ≤ S.alphaMin + S.Delta :=
    (S.alpha_le_alphaMin_add_Delta_iff hdu hdv).mpr (S.reduced_v_le hd)
  have hd'_lo : S.alphaMin < S.alpha d' := (S.alpha_gt_alphaMin_iff hdu' hdv').mpr (S.reduced_u_lt_v hd')
  have hd'_hi : S.alpha d' ≤ S.alphaMin + S.Delta :=
    (S.alpha_le_alphaMin_add_Delta_iff hdu' hdv').mpr (S.reduced_v_le hd')
  have hk_eq : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exfalso
      have hk1 : (k : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hα_eq, hd_lo, hd'_hi, hk1, S.Delta_pos]
    · exact heq
    · exfalso
      have hk1 : (k' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith [hα_eq, hd'_lo, hd_hi, hk1, S.Delta_pos]
  subst hk_eq
  have hd_eq : d = d' := by
    have hpow : S.Mpow k d = S.Mpow k d' := by simpa using hMpow
    calc d = S.MinvPow k (S.Mpow k d) := (S.MinvPow_Mpow k d).symm
      _ = S.MinvPow k (S.Mpow k d') := by rw [hpow]
      _ = d' := S.MinvPow_Mpow k d'
  subst hd_eq
  rfl

theorem ladder_decomp_pos {n : Pt} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d},
      S.ladderPoint t = n := by
  obtain ⟨t, ht⟩ := S.exists_ladderRep_pos hn hn0
  refine ⟨t, ht, ?_⟩
  intro u hu
  exact S.ladderRep_pos_unique hu ht

theorem ladder_decomp_neg {n : Pt} (hn : S.chamber n) (hn0 : n.2 < 0) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d},
      scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1)) = n := by
  have hch : S.chamber (sig n) := by
    unfold chamber at hn ⊢
    simp only [sig]
    push_cast
    simpa using hn
  have hpos : 0 < (sig n).2 := by
    simp only [sig]; push_cast; linarith
  obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hch hpos
  simp only [ladderPoint] at ht
  refine ⟨t, ?_, ?_⟩
  · calc scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1))
        = sig (scale t.1.1 (S.Mpow t.2.1 t.2.2.1)) := by
            ext <;> simp [sig, scale]
      _ = sig (sig n) := by rw [ht]
      _ = n := by simp [sig]
  · intro y hy
    apply huniq
    have hy' : scale y.1.1 (S.Mpow y.2.1 y.2.2.1) = sig n := by
      calc scale y.1.1 (S.Mpow y.2.1 y.2.2.1)
          = sig (scale y.1.1 (sig (S.Mpow y.2.1 y.2.2.1))) := by
              ext <;> simp [sig, scale]
        _ = sig n := by rw [hy]
    simpa [ladderPoint] using hy'


/-! ### Summability of the reduced-direction weights -/

noncomputable def kappa : ℝ :=
  (S.eps ^ 2 * S.r - S.r') / (S.eps ^ 2 - 1)

lemma eps_sq_sub_one_pos : 0 < S.eps ^ 2 - 1 := by
  have he := S.eps_gt_one
  have he2 : 1 < S.eps ^ 2 := by nlinarith [S.eps_pos, he]
  linarith

lemma kappa_gt_r : S.r < S.kappa := by
  unfold kappa
  have hden := S.eps_sq_sub_one_pos
  rw [lt_div_iff₀ hden]
  have hpos : 0 < S.r - S.r' := S.r_sub_r'_pos
  nlinarith [S.eps_sq_sub_one_pos, S.r_sub_r'_pos]

lemma reduced_p_ge_kappa {d : Pt} (hd : S.Reduced d) :
    S.kappa * (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hq : 0 < (d.2 : ℝ) := by exact_mod_cast hd.2.2.1
  have hv := S.v_pos hd.2.1 hd.2.2.1
  have hu := S.u_pos hd.2.1
  have hle : S.v d ≤ S.eps ^ 2 * S.u d := hd.2.2.2
  unfold u v at hle
  have hden := S.eps_sq_sub_one_pos
  have hmain : (S.eps ^ 2 * S.r - S.r') * (d.2 : ℝ) ≤ (S.eps ^ 2 - 1) * (d.1 : ℝ) := by
    nlinarith [hle]
  unfold kappa
  rw [div_mul_eq_mul_div]
  rw [div_le_iff₀ hden]
  nlinarith [hmain]

lemma reduced_p_pos {d : Pt} (hd : S.Reduced d) : 0 < (d.1 : ℝ) :=
  S.chamber_n4_pos hd.2.1

lemma kappa2_pos : 0 < 1 - S.r / S.kappa := by
  have hr := S.r_pos
  have hk := S.kappa_gt_r
  have hkpos : 0 < S.kappa := by linarith
  rw [sub_pos, div_lt_one hkpos]
  exact hk

lemma reduced_u_ge {d : Pt} (hd : S.Reduced d) :
    (1 - S.r / S.kappa) * (d.1 : ℝ) ≤ S.u d := by
  have hp := S.reduced_p_pos hd
  have hq : 0 < (d.2 : ℝ) := by exact_mod_cast hd.2.2.1
  have hpq := S.reduced_p_ge_kappa hd
  have hk := S.kappa_gt_r
  have hr := S.r_pos
  have hkpos : 0 < S.kappa := by linarith
  have hqle : (d.2 : ℝ) ≤ (d.1 : ℝ) / S.kappa := by
    rw [le_div_iff₀ hkpos]
    linarith [hpq]
  unfold u
  have : S.r * (d.2 : ℝ) ≤ S.r / S.kappa * (d.1 : ℝ) := by
    calc S.r * (d.2 : ℝ) ≤ S.r * ((d.1 : ℝ) / S.kappa) :=
          mul_le_mul_of_nonneg_left hqle S.r_pos.le
      _ = S.r / S.kappa * (d.1 : ℝ) := by ring
  nlinarith [this, hp]

lemma reduced_mO_ge {d : Pt} (hd : S.Reduced d) :
    ((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2 ≤ S.mO d := by
  have hu := S.reduced_u_ge hd
  have hv := S.u_pos hd.2.1
  have huv : S.u d < S.v d := S.reduced_u_lt_v hd
  have hc := S.kappa2_pos
  have hppos := S.reduced_p_pos hd
  have h1 : 0 ≤ (1 - S.r / S.kappa) * (d.1 : ℝ) := by positivity
  have h2 : (1 - S.r / S.kappa) * (d.1 : ℝ) ≤ S.v d := le_trans hu huv.le
  have hprod : ((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2 ≤ S.u d * S.v d := by
    calc ((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2
        = ((1 - S.r / S.kappa) * (d.1 : ℝ)) * ((1 - S.r / S.kappa) * (d.1 : ℝ)) := by ring
      _ ≤ S.u d * S.v d := mul_le_mul hu h2 h1 (le_of_lt hv)
  simpa [mO] using hprod

lemma reduced_wO_bound {d : Pt} (hd : S.Reduced d) :
    S.wO d ≤ 64 * (S.r - S.r') ^ 3 / (2 * S.r) ^ 3 *
      ((1 - S.r / S.kappa)⁻¹) ^ 6 *
      ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by
  have hp := S.reduced_p_pos hd
  have hq : 0 < (d.2 : ℝ) := by exact_mod_cast hd.2.2.1
  have hc := S.kappa2_pos
  have hm_ge := S.reduced_mO_ge hd
  have hmpos := S.reduced_mO_pos hd
  have hw : S.wO d = ((S.r - S.r') / (2 * S.r)) ^ 3 * (1 / (S.mO d) ^ 3) := by
    unfold wO
    field_simp [ne_of_gt hmpos]
  have hbase : 0 < ((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2 := by positivity
  have hcube : (((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2) ^ 3 ≤ (S.mO d) ^ 3 :=
    pow_le_pow_left₀ hbase.le hm_ge 3
  have hinv1 : 1 / (S.mO d) ^ 3 ≤ 1 / (((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) hcube
  have hEq : 1 / (((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2) ^ 3
      = ((1 - S.r / S.kappa)⁻¹) ^ 6 * (1 / (d.1 : ℝ) ^ 6) := by
    field_simp [ne_of_gt hp, ne_of_gt hc]
  have hstep : S.wO d ≤ ((S.r - S.r') / (2 * S.r)) ^ 3 *
      (((1 - S.r / S.kappa)⁻¹) ^ 6 * (1 / (d.1 : ℝ) ^ 6)) := by
    rw [hw]
    have hcoef : 0 ≤ ((S.r - S.r') / (2 * S.r)) ^ 3 := by
      have hr := S.r_pos; have hd' := S.r_sub_r'_pos
      positivity
    calc ((S.r - S.r') / (2 * S.r)) ^ 3 * (1 / (S.mO d) ^ 3)
        ≤ ((S.r - S.r') / (2 * S.r)) ^ 3 *
            (1 / (((1 - S.r / S.kappa) * (d.1 : ℝ)) ^ 2) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv1 hcoef
      _ = ((S.r - S.r') / (2 * S.r)) ^ 3 *
            (((1 - S.r / S.kappa)⁻¹) ^ 6 * (1 / (d.1 : ℝ) ^ 6)) := by rw [hEq]
  have hqle : (d.2 : ℝ) ≤ (d.1 : ℝ) := by
    have hqpos : 0 < (d.2 : ℝ) := hq
    have hroom : S.r * (d.2 : ℝ) < (d.1 : ℝ) := by
      have hch := hd.2.1
      unfold chamber at hch
      rw [abs_of_pos hqpos] at hch
      exact hch
    nlinarith [S.r_gt_one, hq, hroom, hp]
  have hp1 : 1 ≤ (d.1 : ℝ) := by
    have hZ : (1 : ℤ) ≤ d.1 := by
      have : (0 : ℤ) < d.1 := by exact_mod_cast hp
      omega
    exact_mod_cast hZ
  have hfun2 : 1 / (1 + (d.1 : ℝ)) ^ 3 ≤ 1 / (1 + |(d.2 : ℝ)|) ^ 3 := by
    rw [abs_of_pos hq]
    have hle : (1 + (d.2 : ℝ)) ^ 3 ≤ (1 + (d.1 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    exact one_div_le_one_div_of_le (pow_pos (by linarith : 0 < 1 + (d.2 : ℝ)) 3) hle
  have hden : (1 + (d.1 : ℝ)) ^ 6 ≤ 64 * (d.1 : ℝ) ^ 6 := by
    have h2 : 1 + (d.1 : ℝ) ≤ 2 * (d.1 : ℝ) := by linarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d.1 : ℝ)) h2 6
    have h' : (2 * (d.1 : ℝ)) ^ 6 = 64 * (d.1 : ℝ) ^ 6 := by ring
    rwa [h'] at h
  have hinv : 1 / (d.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by
    have hd6 : 0 < (d.1 : ℝ) ^ 6 := pow_pos hp 6
    have hq6 : 0 < (1 + (d.1 : ℝ)) ^ 6 := by positivity
    rw [show (64 : ℝ) * (1 / (1 + (d.1 : ℝ)) ^ 6) = 64 / (1 + (d.1 : ℝ)) ^ 6 by ring]
    rw [div_le_div_iff₀ hd6 hq6]
    simpa using hden
  have hprod : (1 / (1 + (d.1 : ℝ)) ^ 3) ^ 2 ≤
      (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := by
    have := mul_le_mul_of_nonneg_left hfun2 (by positivity : (0:ℝ) ≤ 1 / (1 + (d.1 : ℝ)) ^ 3)
    simpa [sq, mul_comm, mul_left_comm, mul_assoc] using this
  have hsquare : (1 / (1 + (d.1 : ℝ)) ^ 3) ^ 2 = 1 / (1 + (d.1 : ℝ)) ^ 6 := by
    rw [div_pow, one_pow, ← pow_mul]
  have hp6 : 1 / (d.1 : ℝ) ^ 6 ≤
      64 * ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by
    rw [abs_of_pos hp]
    calc 1 / (d.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (d.1 : ℝ)) ^ 6) := hinv
      _ = 64 * (1 / (1 + (d.1 : ℝ)) ^ 3) ^ 2 := by rw [hsquare]
      _ ≤ 64 * ((1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by
          have := mul_le_mul_of_nonneg_left hprod (by positivity : (0:ℝ) ≤ 64)
          simpa [sq] using this
  calc S.wO d ≤ ((S.r - S.r') / (2 * S.r)) ^ 3 *
        (((1 - S.r / S.kappa)⁻¹) ^ 6 * (1 / (d.1 : ℝ) ^ 6)) := hstep
    _ ≤ ((S.r - S.r') / (2 * S.r)) ^ 3 *
        (((1 - S.r / S.kappa)⁻¹) ^ 6 *
          (64 * ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)))) := by
        have hcoef : 0 ≤ ((S.r - S.r') / (2 * S.r)) ^ 3 := by
          have hr := S.r_pos; have hd' := S.r_sub_r'_pos; positivity
        apply mul_le_mul_of_nonneg_left _ hcoef
        exact mul_le_mul_of_nonneg_left hp6 (by positivity)
    _ = 64 * (S.r - S.r') ^ 3 / (2 * S.r) ^ 3 *
          ((1 - S.r / S.kappa)⁻¹) ^ 6 *
          ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by ring

lemma hfun_pos (n : ℤ) : 0 < 1 / (1 + |(n : ℝ)|) ^ 3 := by positivity

lemma summable_hfun : Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 3) := by
  have hbaseR : Summable (fun n : ℤ =>
      1 / |(n : ℝ) + (1/2 : ℝ)| ^ (3 : ℝ)) :=
    (Real.summable_one_div_int_add_rpow (1/2) 3).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbaseR
  have hne : ((n : ℝ) + 1/2) ≠ 0 := by
    intro h
    have h' : (2 : ℝ) * (n : ℝ) = -1 := by linarith
    have h2 : (2 : ℤ) * n = -1 := by exact_mod_cast h'
    omega
  have habs_pos : 0 < |(n : ℝ) + 1/2| := abs_pos.mpr hne
  have hle : |(n : ℝ) + 1/2| ≤ 1 + |(n : ℝ)| := by
    calc |(n : ℝ) + 1/2| ≤ |(n : ℝ)| + |(1/2 : ℝ)| := abs_add_le _ _
      _ = |(n : ℝ)| + 1/2 := by norm_num
      _ ≤ |(n : ℝ)| + 1 := by norm_num
      _ = 1 + |(n : ℝ)| := by ring
  have hpow_le : |(n : ℝ) + 1/2| ^ (3 : ℝ) ≤ (1 + |(n : ℝ)|) ^ (3 : ℝ) :=
    Real.rpow_le_rpow habs_pos.le hle (by norm_num)
  have hpos_abs : 0 < |(n : ℝ) + 1/2| ^ (3 : ℝ) := Real.rpow_pos_of_pos habs_pos 3
  have hleft : (1 + |(n : ℝ)|) ^ 3 = (1 + |(n : ℝ)|) ^ (3 : ℝ) :=
    (Real.rpow_natCast (1 + |(n : ℝ)|) 3).symm
  rw [hleft]
  exact one_div_le_one_div_of_le hpos_abs hpow_le

lemma summable_hfun_prod :
    Summable (fun p : Pt => (1 / (1 + |(p.1 : ℝ)|) ^ 3) *
      (1 / (1 + |(p.2 : ℝ)|) ^ 3)) := by
  have hpos : ∀ p : Pt, 0 ≤
      (1 / (1 + |(p.1 : ℝ)|) ^ 3) * (1 / (1 + |(p.2 : ℝ)|) ^ 3) :=
    fun p => mul_nonneg (by positivity) (by positivity)
  rw [summable_prod_of_nonneg hpos]
  constructor
  · intro a
    exact Summable.mul_left (1 / (1 + |(a : ℝ)|) ^ 3) summable_hfun
  · have hcomm : ∀ a : ℤ, (∑' b : ℤ,
        (1 / (1 + |(a : ℝ)|) ^ 3) * (1 / (1 + |(b : ℝ)|) ^ 3)) =
        (1 / (1 + |(a : ℝ)|) ^ 3) * (∑' b : ℤ, 1 / (1 + |(b : ℝ)|) ^ 3) :=
      fun a => tsum_mul_left
    simp_rw [hcomm]
    exact Summable.mul_right (∑' b : ℤ, 1 / (1 + |(b : ℝ)|) ^ 3) summable_hfun

lemma summable_reduced_indicator :
    Summable (fun d : Pt => if S.Reduced d then S.wO d else 0) := by
  classical
  let C : ℝ := 64 * (S.r - S.r') ^ 3 / (2 * S.r) ^ 3 *
    ((1 - S.r / S.kappa)⁻¹) ^ 6
  have hC : 0 ≤ C := by
    have hr := S.r_pos
    have hdr := S.r_sub_r'_pos
    have hc := S.kappa2_pos
    unfold C
    positivity
  have hmaj : Summable (fun p : Pt => C *
      ((1 / (1 + |(p.1 : ℝ)|) ^ 3) * (1 / (1 + |(p.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left C summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hmaj
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]; exact (S.wO_pos hd).le
    · simp [hd]
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hb := S.reduced_wO_bound hd
      unfold C
      calc S.wO d ≤ 64 * (S.r - S.r') ^ 3 / (2 * S.r) ^ 3 *
            ((1 - S.r / S.kappa)⁻¹) ^ 6 *
            ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := hb
        _ = (64 * (S.r - S.r') ^ 3 / (2 * S.r) ^ 3 *
            ((1 - S.r / S.kappa)⁻¹) ^ 6) *
            ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by ring
    · simp only [if_neg hd]
      have := hfun_pos d.1
      have := hfun_pos d.2
      positivity

abbrev RedIdx (S : QSetup) := {d : Pt // S.Reduced d}

noncomputable def W : ℝ := ∑' d : RedIdx S, S.wO d.1

lemma summable_w : Summable (fun d : RedIdx S => S.wO d.1) := by
  have h := (S.summable_reduced_indicator).subtype (fun d => S.Reduced d)
  refine h.congr (fun d => ?_)
  simp [d.2]

lemma wO_nonneg (d : RedIdx S) : 0 ≤ S.wO d.1 := (S.wO_pos d.2).le

lemma alpha_bounds {d : Pt} (hd : S.Reduced d) :
    S.alphaMin < S.alpha d ∧ S.alpha d ≤ S.alphaMin + S.Delta := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  refine ⟨(S.alpha_gt_alphaMin_iff hu hv).mpr (S.reduced_u_lt_v hd), ?_⟩
  exact (S.alpha_le_alphaMin_add_Delta_iff hu hv).mpr (S.reduced_v_le hd)

noncomputable def A1 : ℝ := ∑' d : RedIdx S, S.wO d.1 * S.alpha d.1

lemma summable_w_alpha : Summable (fun d : RedIdx S => S.wO d.1 * S.alpha d.1) := by
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : RedIdx S, |S.alpha d.1| ≤ C := by
    refine ⟨|S.alphaMin| + |S.alphaMin + S.Delta|, by positivity, ?_⟩
    intro d
    have hb := S.alpha_bounds d.2
    have h1 : -(|S.alphaMin| + |S.alphaMin + S.Delta|) ≤ S.alpha d.1 := by
      have h := neg_abs_le S.alphaMin
      have h2 : 0 ≤ |S.alphaMin + S.Delta| := abs_nonneg _
      linarith [hb.1, h, h2]
    have h2 : S.alpha d.1 ≤ |S.alphaMin| + |S.alphaMin + S.Delta| := by
      have h := le_abs_self (S.alphaMin + S.Delta)
      have h2 : 0 ≤ |S.alphaMin| := abs_nonneg _
      linarith [hb.2, h, h2]
    exact abs_le.mpr ⟨h1, h2⟩
  obtain ⟨C, hC, hCd⟩ := hbound
  refine Summable.of_norm_bounded (g := fun d : RedIdx S => C * S.wO d.1) ?_ ?_
  · exact Summable.mul_left C S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.wO_nonneg d)]
    calc S.wO d.1 * |S.alpha d.1| = |S.alpha d.1| * S.wO d.1 := by ring
      _ ≤ C * S.wO d.1 := mul_le_mul_of_nonneg_right (hCd d) (S.wO_nonneg d)

lemma W_pos : 0 < S.W := by
  classical
  let p : ℤ := Int.ceil S.r + 1
  have hpgt : S.r < (p : ℝ) := by
    have hceil := Int.le_ceil S.r
    have : (p : ℝ) = (Int.ceil S.r : ℝ) + 1 := by simp [p]
    linarith
  have hnch : S.chamber (p, 1) := by
    unfold chamber
    simp only [Int.cast_one, abs_one, mul_one]
    exact hpgt
  have hnq : (0 : ℤ) < (1 : ℤ) := by norm_num
  obtain ⟨t, ht⟩ := S.exists_ladderRep_pos hnch (by norm_num)
  have hred : S.Reduced t.2.2.1 := t.2.2.2
  have hpos : 0 < S.wO t.2.2.1 := S.wO_pos hred
  have hsum := S.summable_w
  let d0 : RedIdx S := ⟨t.2.2.1, hred⟩
  have hd0pos : 0 < S.wO d0.1 := hpos
  have := Summable.tsum_pos hsum (fun d => S.wO_nonneg d) d0 hd0pos
  simpa [W] using this


/-! ### Summability of the truncated chamber sum -/

noncomputable def Z6 : ℝ := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))

lemma pow6_term_nonneg (m : ℕ) : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by
  positivity

lemma summable_pow6 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 6)⁻¹) :=
    h.comp_injective Nat.succ_injective
  exact h2.congr (fun m => by simp [zpow_neg])

lemma Z6_pos : 0 < Z6 := by
  have h0 : 0 < (((0 + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) := by norm_num [zpow_neg]
  exact Summable.tsum_pos summable_pow6 (fun m => pow6_term_nonneg m) 0 h0

lemma Qr_zpow_eq_inv_cube (n : Pt) :
    S.Qr n ^ (-3 : ℤ) = 1 / (S.Qr n) ^ 3 := by
  simp [zpow_neg]

lemma tanh_pos_of_pos {T : ℝ} (hT : 0 < T) : 0 < Real.tanh T := by
  have hmem0 : Real.tanh 0 ∈ Set.Ioo (-1) 1 := by
    rw [Real.tanh_zero]; norm_num
  have hmemT : Real.tanh T ∈ Set.Ioo (-1) 1 := by
    have := Real.abs_tanh_lt_one T
    exact abs_lt.mp this
  have hlt : Real.artanh (Real.tanh 0) < Real.artanh (Real.tanh T) := by
    rw [Real.artanh_tanh, Real.artanh_tanh]
    exact hT
  have := (Real.artanh_lt_artanh_iff hmem0 hmemT).mp hlt
  simpa [Real.tanh_zero] using this

lemma abs_rap_lt_tanh {n : Pt} (hn : S.chamber n) {T : ℝ} (h : |S.rap n| < T) :
    |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < Real.tanh T := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hxmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_lt_iff₀ hn4]; linarith [hc.1]
  have htmem : Real.tanh T ∈ Set.Ioo (-1) 1 := abs_lt.mp (Real.abs_tanh_lt_one T)
  have hnegmem : -Real.tanh T ∈ Set.Ioo (-1) 1 := by
    constructor <;> linarith [htmem.1, htmem.2]
  have hup : S.r * (n.2 : ℝ) / (n.1 : ℝ) < Real.tanh T := by
    have h1 : Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) < T := (abs_lt.mp h).2
    have h2 : Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) < Real.artanh (Real.tanh T) := by
      rwa [Real.artanh_tanh]
    exact (Real.artanh_lt_artanh_iff hxmem htmem).mp h2
  have hlow : -Real.tanh T < S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
    have h1 : -T < Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ)) := (abs_lt.mp h).1
    have hneg : Real.artanh (-Real.tanh T) = -T := by
      rw [show -Real.tanh T = Real.tanh (-T) from (Real.tanh_neg T).symm]
      exact Real.artanh_tanh (-T)
    rw [← hneg] at h1
    exact (Real.artanh_lt_artanh_iff hnegmem hxmem).mp h1
  exact abs_lt.mpr ⟨hlow, hup⟩

lemma Qr_lower_of_rap_lt {n : Pt} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    (1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2 ≤ S.Qr n := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hx := S.abs_rap_lt_tanh hn h
  have hxlt : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 :=
    lt_trans hx (abs_lt.mp (Real.abs_tanh_lt_one T)).2
  have hsq' : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| ^ 2 ≤ (Real.tanh T) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hx) 2
  have hsqabs : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| ^ 2 =
      (S.r * (n.2 : ℝ)) ^ 2 / (n.1 : ℝ) ^ 2 := by
    rw [sq_abs, div_pow]
  have hQeq : S.Qr n = (n.1 : ℝ) ^ 2 * (1 - (S.r * (n.2 : ℝ) / (n.1 : ℝ)) ^ 2) := by
    unfold Qr
    field_simp [ne_of_gt hn4]
  rw [hQeq]
  have h1 : (S.r * (n.2 : ℝ) / (n.1 : ℝ)) ^ 2 ≤ (Real.tanh T) ^ 2 := by
    have := hsq'; rw [sq_abs] at this; exact this
  nlinarith [sq_nonneg (n.1 : ℝ), h1]

lemma Qr_inv_cube_bound {n : Pt} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    (S.Qr n)⁻¹ ^ 3 ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
  have hn1 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hx := S.abs_rap_lt_tanh hn h
  have htanh1 : |Real.tanh T| < 1 := Real.abs_tanh_lt_one T
  have hxlt : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 :=
    lt_trans hx (abs_lt.mp htanh1).2
  have habsx : |S.r * (n.2 : ℝ) / (n.1 : ℝ)| =
      S.r * |(n.2 : ℝ)| / (n.1 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos S.r_pos, abs_of_pos hn1]
  rw [habsx] at hxlt
  have hn2_le : |(n.2 : ℝ)| ≤ (n.1 : ℝ) := by
    have hr1 := S.r_gt_one
    have hmul : S.r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
      have := (div_lt_iff₀ hn1).mp hxlt
      linarith
    nlinarith [S.r_pos, abs_nonneg (n.2 : ℝ)]
  have hn1_ge1 : 1 ≤ (n.1 : ℝ) := by
    have hZ : (1 : ℤ) ≤ n.1 := by
      have : (0 : ℤ) < n.1 := by exact_mod_cast hn1
      omega
    exact_mod_cast hZ
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    rw [abs_lt] at htanh1
    nlinarith
  have hQ := S.Qr_lower_of_rap_lt hn hT h
  have hQpos : 0 < S.Qr n := S.Qr_pos hn
  have hQ3 : ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤ (S.Qr n) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hQ 3
  have hbasepos : 0 < ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by positivity
  have hstep1 : (S.Qr n)⁻¹ ^ 3 ≤ 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by
    rw [inv_pow]
    rw [one_div]
    exact inv_anti₀ hbasepos hQ3
  have hstep2 : 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
    have habs1 : |(n.1 : ℝ)| = (n.1 : ℝ) := abs_of_pos hn1
    rw [habs1]
    have hfun2 : 1 / (1 + (n.1 : ℝ)) ^ 3 ≤ 1 / (1 + |(n.2 : ℝ)|) ^ 3 := by
      have hbase2 : 0 < 1 + |(n.2 : ℝ)| := by positivity
      have hle : (1 + |(n.2 : ℝ)|) ^ 3 ≤ (1 + (n.1 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      exact one_div_le_one_div_of_le (pow_pos hbase2 3) hle
    have hprod : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) ≤
        (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3) := by
      exact mul_le_mul_of_nonneg_left hfun2 (by positivity)
    have hden : (1 + (n.1 : ℝ)) ^ 6 ≤ 64 * (n.1 : ℝ) ^ 6 := by
      have h2 : 1 + (n.1 : ℝ) ≤ 2 * (n.1 : ℝ) := by linarith
      have h6 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (n.1 : ℝ)) h2 6
      have h2pow : (2 * (n.1 : ℝ)) ^ 6 = 64 * (n.1 : ℝ) ^ 6 := by ring
      rwa [h2pow] at h6
    have hinv : 1 / (n.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (n.1 : ℝ)) ^ 6) := by
      have hd6 : 0 < (n.1 : ℝ) ^ 6 := pow_pos hn1 6
      have hq6 : 0 < (1 + (n.1 : ℝ)) ^ 6 := by positivity
      rw [show (64 : ℝ) * (1 / (1 + (n.1 : ℝ)) ^ 6) = 64 / (1 + (n.1 : ℝ)) ^ 6 by ring]
      rw [div_le_div_iff₀ hd6 hq6]
      simpa using hden
    have hsq : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) =
        1 / (1 + (n.1 : ℝ)) ^ 6 := by
      field_simp [ne_of_gt (by positivity : (0:ℝ) < 1 + (n.1 : ℝ))]
    calc 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3
        = (1 / (1 - (Real.tanh T) ^ 2) ^ 3) * (1 / (n.1 : ℝ) ^ 6) := by
          field_simp [ne_of_gt hcpos, ne_of_gt hn1]
      _ ≤ (1 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (64 * (1 / (1 + (n.1 : ℝ)) ^ 6)) := by
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (1 / (1 + (n.1 : ℝ)) ^ 6) := by ring
      _ ≤ (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            ((1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← hsq]
          exact hprod
  exact le_trans hstep1 hstep2

lemma summable_phi_base {T : ℝ} (hT : 0 < T) :
    Summable (fun n : Pt =>
      if S.chamber n ∧ |S.rap n| < T then (S.Qr n)⁻¹ ^ 3 else 0) := by
  let C : ℝ := 64 / (1 - (Real.tanh T) ^ 2) ^ 3
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    have := Real.abs_tanh_lt_one T
    rw [abs_lt] at this
    nlinarith
  have hC : 0 ≤ C := by positivity
  have hmaj : Summable (fun n : Pt =>
      C * ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left C summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      have hQpos : 0 < S.Qr n := S.Qr_pos hn.1
      positivity
    · simp [hn]
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      exact S.Qr_inv_cube_bound hn.1 hT hn.2
    · simp only [if_neg hn]
      have h1 := hfun_pos n.1
      have h2 := hfun_pos n.2
      positivity

noncomputable def PhiOne (T : ℝ) : ℝ :=
  ∑' n : Pt, if S.chamber n ∧ |S.rap n| < T then (S.Qr n)⁻¹ ^ 3 else 0


/-! ### Scaling and the mirror -/

lemma chamber_scale {m : ℤ} {n : Pt} (hm : 0 < m) :
    S.chamber (scale m n) ↔ S.chamber n := by
  unfold chamber scale
  push_cast
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos hmR]
  constructor
  · intro h
    have h' : (m : ℝ) * (S.r * |(n.2 : ℝ)|) < (m : ℝ) * (n.1 : ℝ) := by
      nlinarith [h]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp h'
  · intro h
    have h' := mul_lt_mul_of_pos_left h hmR
    nlinarith [h']

lemma Qr_scale (m : ℤ) (n : Pt) :
    S.Qr (scale m n) = (m : ℝ) ^ 2 * S.Qr n := by
  unfold Qr scale
  push_cast
  ring

lemma rap_scale {m : ℤ} (hm : 0 < m) (n : Pt) :
    S.rap (scale m n) = S.rap n := by
  unfold rap scale
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  congr 1
  field_simp [hmR]

lemma chamber_sig_iff (n : Pt) : S.chamber (sig n) ↔ S.chamber n := by
  unfold chamber sig
  push_cast
  simp [abs_neg]

lemma Qr_sig (n : Pt) : S.Qr (sig n) = S.Qr n := by
  unfold Qr sig
  push_cast
  ring

lemma rap_sig {n : Pt} (hn : S.chamber n) : S.rap (sig n) = - S.rap n := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hc := S.chamber_components_pos hn
  let m : ℝ := (n.1 : ℝ) - S.r * (n.2 : ℝ)
  let p : ℝ := (n.1 : ℝ) + S.r * (n.2 : ℝ)
  have hm : 0 < m := hc.2
  have hp : 0 < p := hc.1
  have hsig : S.rap (sig n) = (1 / 2) * Real.log (m / p) := by
    rw [S.rap_eq_log hch]
    congr 2
    dsimp [m, p]
    unfold sig
    push_cast
    ring
  have hn_rap : S.rap n = (1 / 2) * Real.log (p / m) := by
    rw [S.rap_eq_log hn]
  rw [hsig, hn_rap]
  have hratio2 : m / p = (p / m)⁻¹ := by
    field_simp [ne_of_gt hm, ne_of_gt hp]
  rw [hratio2, Real.log_inv]
  ring

lemma primitive_sig (n : Pt) : primitive (sig n) ↔ primitive n := by
  unfold primitive sig
  rw [Int.gcd_neg]

lemma rap_pos_of_chamber_qpos {n : Pt} (hn : S.chamber n) (hq : 0 < n.2) :
    0 < S.rap n := by
  rw [S.rap_eq_log hn]
  have hc := S.chamber_components_pos hn
  have hqR : 0 < (n.2 : ℝ) := by exact_mod_cast hq
  have hgt : (n.1 : ℝ) - S.r * (n.2 : ℝ) < (n.1 : ℝ) + S.r * (n.2 : ℝ) := by
    nlinarith [S.r_pos, hqR]
  have hratio : 1 < ((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := (one_lt_div hc.2).mpr hgt
  exact mul_pos (by norm_num) (Real.log_pos hratio)

/-! ### The ladder equivalence -/

noncomputable def ladderEquiv :
    ({m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d}) ≃
      {n : Pt // S.chamber n ∧ 0 < n.2} := by
  refine Equiv.ofBijective
    (fun t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d} =>
      ⟨S.ladderPoint t, ?_⟩) ⟨?_, ?_⟩
  · rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only [ladderPoint]
    have hchk := S.chamber_Mpow_qpos k (S.reduced_chamber hd) (S.reduced_q_pos hd)
    constructor
    · exact (S.chamber_scale hm).mpr hchk.1
    · unfold scale
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hqk : (0 : ℝ) < ((S.Mpow k d).2 : ℝ) := by exact_mod_cast hchk.2
      have hpos : (0 : ℝ) < (m : ℝ) * ((S.Mpow k d).2 : ℝ) := mul_pos hmR hqk
      exact_mod_cast hpos
  · intro t u h
    exact S.ladderRep_pos_unique (congrArg Subtype.val h) rfl
  · intro n
    obtain ⟨t, ht⟩ := S.exists_ladderRep_pos n.2.1 n.2.2
    exact ⟨t, Subtype.ext ht⟩


lemma Zpos_eq_Z6 :
    (∑' m : {m : ℤ // 0 < m}, (m.1 : ℝ) ^ (-6 : ℤ)) = Z6 := by
  let e : ℕ ≃ {m : ℤ // 0 < m} :=
    { toFun := fun n => ⟨(n : ℤ) + 1, by omega⟩
      invFun := fun m => (m.1 - 1).toNat
      left_inv := by intro n; simp
      right_inv := by
        intro m
        ext
        have h := m.2
        have h1 : ((m.1 - 1).toNat : ℤ) = m.1 - 1 := Int.toNat_of_nonneg (by omega)
        change ((m.1 - 1).toNat : ℤ) + 1 = m.1
        omega }
  rw [← e.tsum_eq (fun m : {m : ℤ // 0 < m} => (m.1 : ℝ) ^ (-6 : ℤ))]
  apply tsum_congr
  intro n
  have hcast : ((e n).1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    simp [e]
  rw [hcast]

lemma PhiOne_scale_term {m : ℤ} (hm : 0 < m) (x : Pt) (T : ℝ) :
    (if S.chamber (scale m x) ∧ |S.rap (scale m x)| < T
        then (S.Qr (scale m x))⁻¹ ^ 3 else 0)
      = ((m : ℝ) ^ (-6 : ℤ)) *
        (if S.chamber x ∧ |S.rap x| < T then (S.Qr x)⁻¹ ^ 3 else 0) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hch := S.chamber_scale (m := m) (n := x) hm
  have hrap := S.rap_scale (m := m) hm x
  by_cases h : S.chamber x ∧ |S.rap x| < T
  · have h' : S.chamber (scale m x) ∧ |S.rap (scale m x)| < T := by
      rw [hch, hrap]; exact h
    simp only [if_pos h', if_pos h]
    rw [S.Qr_scale m x]
    have hpow : (((m : ℝ) ^ 2 * S.Qr x)⁻¹) ^ 3
        = ((m : ℝ) ^ (-6 : ℤ)) * ((S.Qr x)⁻¹) ^ 3 := by
      rw [zpow_neg]
      field_simp [hmR]
    simpa [inv_pow] using hpow
  · have h' : ¬ (S.chamber (scale m x) ∧ |S.rap (scale m x)| < T) := by
      rw [hch, hrap]; exact h
    simp [h', h]


/-! ### Uniform bounds for the orbit coefficients -/

lemma tr_lt_two_r : (S.tr : ℝ) < 2 * S.r := by
  rw [← S.r_add_r']
  linarith [S.r_sub_r'_pos]

noncomputable def cLam : ℝ := min 1 (1 - (S.tr : ℝ) / (2 * S.r))

lemma cLam_pos : 0 < S.cLam := by
  unfold cLam
  have hr := S.r_pos
  have h := S.tr_lt_two_r
  have h1 : 0 < 1 - (S.tr : ℝ) / (2 * S.r) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  exact lt_min zero_lt_one h1

lemma cLam_le_one : S.cLam ≤ 1 := min_le_left _ _

lemma lam_abs_le {d : Pt} (hd : S.Reduced d) :
    |S.lam d| ≤ |(S.tr : ℝ)| / (2 * S.r) := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hr := S.r_pos
  rw [S.lam_eq_ratio d (ne_of_gt hu) (ne_of_gt hv)]
  have huv : S.u d / S.v d ≤ 1 := by
    rw [div_le_one hv]
    exact (S.reduced_u_lt_v hd).le
  have hbase : 0 ≤ |(S.tr : ℝ)| / (2 * S.r) := by positivity
  have hEq : |(S.tr : ℝ) * S.u d / (2 * S.r * S.v d)|
      = (|(S.tr : ℝ)| / (2 * S.r)) * (S.u d / S.v d) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.r),
      abs_of_pos hu, abs_of_pos hv]
    field_simp [ne_of_gt hv, ne_of_gt hr]
  rw [hEq]
  calc (|(S.tr : ℝ)| / (2 * S.r)) * (S.u d / S.v d)
      ≤ (|(S.tr : ℝ)| / (2 * S.r)) * 1 := mul_le_mul_of_nonneg_left huv hbase
    _ = |(S.tr : ℝ)| / (2 * S.r) := by ring

lemma epow_pos (k : ℕ) : 0 < S.epow k := by
  unfold epow
  have he := S.eps_pos
  positivity

lemma epow_le_one (k : ℕ) : S.epow k ≤ 1 := by
  unfold epow
  have h : 1 ≤ S.eps ^ (2 * k) := one_le_pow₀ S.eps_gt_one.le
  exact inv_le_one_of_one_le₀ h

lemma cLam_le_one_sub {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    S.cLam ≤ 1 - S.lam d * S.epow k := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hr := S.r_pos
  have hep := S.epow_pos k
  have hele := S.epow_le_one k
  by_cases htr : 0 ≤ (S.tr : ℝ)
  · have hlam_nonneg : 0 ≤ S.lam d := S.lam_nonneg_of_tr_nonneg d htr hu hv
    have hlam_le : S.lam d ≤ (S.tr : ℝ) / (2 * S.r) := by
      have h := S.lam_abs_le hd
      rw [abs_of_nonneg htr] at h
      have h2 : S.lam d ≤ |S.lam d| := le_abs_self _
      linarith
    have hprod : S.lam d * S.epow k ≤ S.lam d := by
      have := mul_le_mul_of_nonneg_left hele hlam_nonneg
      simpa using this
    have hc : S.cLam ≤ 1 - (S.tr : ℝ) / (2 * S.r) := min_le_right _ _
    linarith
  · have htrneg : (S.tr : ℝ) < 0 := lt_of_not_ge htr
    have hlamneg := S.lam_neg_of_tr_neg hd htrneg
    have hprod_neg : S.lam d * S.epow k < 0 := mul_neg_of_neg_of_pos hlamneg hep
    have hc : S.cLam ≤ 1 := S.cLam_le_one
    linarith

lemma Wk_le_wO {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    S.Wk d k ≤ S.wO d * S.cLam⁻¹ ^ 3 := by
  unfold Wk
  have hZ := S.one_sub_lam_epow_pos hd k
  have hge := S.cLam_le_one_sub hd k
  have hc := S.cLam_pos
  have hcube : S.cLam ^ 3 ≤ (1 - S.lam d * S.epow k) ^ 3 :=
    pow_le_pow_left₀ hc.le hge 3
  have hinv : 1 / (1 - S.lam d * S.epow k) ^ 3 ≤ 1 / S.cLam ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hc 3) hcube
  calc S.wO d / (1 - S.lam d * S.epow k) ^ 3
      = S.wO d * (1 / (1 - S.lam d * S.epow k) ^ 3) := by ring
    _ ≤ S.wO d * (1 / S.cLam ^ 3) :=
        mul_le_mul_of_nonneg_left hinv (S.wO_pos hd).le
    _ = S.wO d * S.cLam⁻¹ ^ 3 := by rw [inv_pow]; ring

noncomputable def Cbeta : ℝ := -(1 / 2) * Real.log S.cLam

lemma Cbeta_nonneg : 0 ≤ S.Cbeta := by
  unfold Cbeta
  have hc := S.cLam_pos
  have hle := S.cLam_le_one
  have hlog : Real.log S.cLam ≤ 0 := Real.log_nonpos hc.le hle
  linarith

lemma eta_ge {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    (k : ℝ) * S.Delta + S.alphaMin - S.Cbeta ≤ S.eta d k := by
  unfold eta Cbeta
  have hlog : Real.log S.cLam ≤ Real.log (1 - S.lam d * S.epow k) :=
    Real.log_le_log S.cLam_pos (S.cLam_le_one_sub hd k)
  have ha := S.alpha_bounds hd
  nlinarith [hlog, ha.1]

noncomputable def Kbound (T : ℝ) : ℕ :=
  (Int.ceil ((T - S.alphaMin + S.Cbeta) / S.Delta)).toNat

lemma k_le_Kbound {d : Pt} (hd : S.Reduced d) (k : ℕ) {T : ℝ}
    (h : S.eta d k < T) : k ≤ S.Kbound T := by
  have hge := S.eta_ge hd k
  have hlt : (k : ℝ) * S.Delta < T - S.alphaMin + S.Cbeta := by linarith
  have hX : (k : ℝ) < (T - S.alphaMin + S.Cbeta) / S.Delta := by
    rw [lt_div_iff₀ S.Delta_pos]
    linarith
  have hkZ : (k : ℤ) < Int.ceil ((T - S.alphaMin + S.Cbeta) / S.Delta) := by
    rw [Int.lt_ceil]
    exact_mod_cast hX
  unfold Kbound
  omega

lemma summable_Wterm {T : ℝ} :
    Summable (fun p : RedIdx S × ℕ =>
      if S.eta p.1.1 p.2 < T then S.Wk p.1.1 p.2 else 0) := by
  classical
  let K := S.Kbound T
  let C : ℝ := S.cLam⁻¹ ^ 3
  have hc := S.cLam_pos
  have hC : 0 ≤ C := by positivity
  let g : RedIdx S × ℕ → ℝ := fun p =>
    C * S.wO p.1.1 * (if p.2 ≤ K then 1 else 0)
  have hg_nonneg : 0 ≤ g := by
    intro p
    unfold g
    have hw := S.wO_nonneg p.1
    split_ifs <;> positivity
  have hg_sum : Summable g := by
    rw [summable_prod_of_nonneg hg_nonneg]
    constructor
    · intro d
      apply summable_of_ne_finset_zero (s := Finset.range (K + 1))
      intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hk' : ¬ k ≤ K := by omega
      simp [g, hk']
    · have hinner : ∀ d : RedIdx S, (∑' k : ℕ, g (d, k)) =
          C * S.wO d.1 * (K + 1 : ℝ) := by
        intro d
        have hsupp : ∀ k ∉ Finset.range (K + 1),
            (fun k : ℕ => g (d, k)) k = 0 := by
          intro k hk
          simp only [Finset.mem_range, not_lt] at hk
          have hk' : ¬ k ≤ K := by omega
          simp [g, hk']
        rw [tsum_eq_sum hsupp]
        have hsum : (∑ k ∈ Finset.range (K + 1), g (d, k))
            = C * S.wO d.1 * ((K + 1 : ℕ) : ℝ) := by
          calc (∑ k ∈ Finset.range (K + 1), g (d, k))
              = ∑ k ∈ Finset.range (K + 1), C * S.wO d.1 * (1 : ℝ) := by
                apply Finset.sum_congr rfl
                intro k hk
                have hkK : k ≤ K := by
                  simp only [Finset.mem_range] at hk; omega
                simp [g, hkK]
            _ = C * S.wO d.1 * ((K + 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, Finset.card_range]
                simp [mul_assoc, mul_left_comm, mul_comm]
        simpa [Nat.cast_add, Nat.cast_one] using hsum
      simp_rw [hinner]
      have hfun : (fun d : RedIdx S => C * S.wO d.1 * (K + 1 : ℝ))
          = fun d => (C * (K + 1 : ℝ)) * S.wO d.1 := by
        funext d; ring
      rw [hfun]
      exact Summable.mul_left (C * (K + 1 : ℝ)) S.summable_w
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hg_sum
  · by_cases hp : S.eta p.1.1 p.2 < T
    · simp only [hp, if_true]; exact (S.Wk_pos p.1.2 p.2).le
    · simp [hp]
  · by_cases hp : S.eta p.1.1 p.2 < T
    · simp only [hp, if_true]
      have hle := S.Wk_le_wO p.1.2 p.2
      have hk := S.k_le_Kbound p.1.2 p.2 hp
      have hw := S.wO_nonneg p.1
      have : (if p.2 ≤ K then (1 : ℝ) else 0) = 1 := by simp [K, hk]
      simp only [g, this, mul_one]
      simpa [C, mul_comm] using hle
    · simp [hp]
      have hw := S.wO_nonneg p.1
      have hK : (0 : ℝ) ≤ (if p.2 ≤ K then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      positivity


noncomputable def PhiTerm (T : ℝ) (n : Pt) : ℝ :=
  if S.chamber n ∧ |S.rap n| < T then (S.Qr n)⁻¹ ^ 3 else 0

lemma PhiOne_eq_tsum (T : ℝ) : S.PhiOne T = ∑' n : Pt, S.PhiTerm T n := rfl

lemma PhiTerm_nonneg (T : ℝ) (n : Pt) : 0 ≤ S.PhiTerm T n := by
  unfold PhiTerm
  split_ifs with h
  · have hQ := S.Qr_pos h.1
    positivity
  · exact le_rfl

lemma PhiTerm_axis {T : ℝ} (hT : 0 < T) (p : ℤ) :
    S.PhiTerm T (p, 0) = if 0 < p then (p : ℝ) ^ (-6 : ℤ) else 0 := by
  unfold PhiTerm
  by_cases hp : 0 < p
  · have hch : S.chamber (p, 0) := by
      unfold chamber
      simpa using (by exact_mod_cast hp : (0 : ℝ) < (p : ℝ))
    have hrap : S.rap (p, 0) = 0 := by
      unfold rap; simp
    have hcond : S.chamber (p, 0) ∧ |S.rap (p, 0)| < T := by
      rw [hrap, abs_zero]; exact ⟨hch, hT⟩
    simp only [if_pos hcond, if_pos hp]
    unfold Qr
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_pow, sub_zero]
    rw [zpow_neg]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hp
    field_simp [hpR]
    ring
  · have hnot : ¬ (S.chamber (p, 0) ∧ |S.rap (p, 0)| < T) := by
      intro h
      unfold chamber at h
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero, mul_zero] at h
      have hpR : (0 : ℝ) < (p : ℝ) := by simpa using h.1
      exact hp (by exact_mod_cast hpR)
    simp [if_neg hnot, if_neg hp]

lemma PhiTerm_sig (T : ℝ) (n : Pt) : S.PhiTerm T (sig n) = S.PhiTerm T n := by
  unfold PhiTerm
  rw [S.chamber_sig_iff, S.Qr_sig]
  by_cases hn : S.chamber n
  · have : |S.rap (sig n)| = |S.rap n| := by rw [S.rap_sig hn, abs_neg]
    rw [this]
  · have : ¬ S.chamber (sig n) := by rwa [S.chamber_sig_iff]
    simp [hn, this]

noncomputable def sigSubtype :
    {n : Pt // S.chamber n ∧ 0 < n.2} ≃ {n : Pt // S.chamber n ∧ n.2 < 0} where
  toFun n := ⟨sig n.1, (S.chamber_sig_iff n.1).mpr n.2.1, by
    simp [sig]; omega⟩
  invFun n := ⟨sig n.1, (S.chamber_sig_iff n.1).mpr n.2.1, by
    simp [sig] at n ⊢; omega⟩
  left_inv n := by ext <;> simp [sig]
  right_inv n := by ext <;> simp [sig]

lemma sum_neg_eq_sum_pos {T : ℝ} :
    (∑' n : {n : Pt // S.chamber n ∧ n.2 < 0}, S.PhiTerm T n.1)
      = ∑' n : {n : Pt // S.chamber n ∧ 0 < n.2}, S.PhiTerm T n.1 := by
  have h := (S.sigSubtype).tsum_eq (fun n : {n : Pt // S.chamber n ∧ n.2 < 0} =>
    S.PhiTerm T n.1)
  rw [← h]
  apply tsum_congr
  intro n
  exact S.PhiTerm_sig T n.1

lemma ladder_term_eq {m : ℤ} (hm : 0 < m) (k : ℕ) {d : Pt} (hd : S.Reduced d) (T : ℝ) :
    S.PhiTerm T (S.ladderPoint (⟨m, hm⟩, k, ⟨d, hd⟩))
      = (m : ℝ) ^ (-6 : ℤ) * (if S.eta d k < T then S.Wk d k else 0) := by
  have hchdq := S.chamber_Mpow_qpos k (S.reduced_chamber hd) (S.reduced_q_pos hd)
  have hscale := S.PhiOne_scale_term (m := m) hm (S.Mpow k d) T
  simp only [ladderPoint]
  unfold PhiTerm
  rw [hscale]
  congr 1
  have hch := hchdq.1
  have hq := hchdq.2
  have hrap := S.rap_Mpow_eq_eta hd k
  have hrappos : 0 < S.rap (S.Mpow k d) := S.rap_pos_of_chamber_qpos hch hq
  have hcond : S.chamber (S.Mpow k d) ∧ |S.rap (S.Mpow k d)| < T
      ↔ S.eta d k < T := by
    rw [abs_of_pos hrappos, hrap]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨hch, h⟩
  by_cases h : S.eta d k < T
  · have h' := hcond.mpr h
    simp only [if_pos h', if_pos h]
    rw [← S.Wk_eq_inv_cube hd k]
  · have h' : ¬ (S.chamber (S.Mpow k d) ∧ |S.rap (S.Mpow k d)| < T) := by
      rwa [hcond]
    simp [h', h]


noncomputable def Wterm (T : ℝ) (d : RedIdx S) (k : ℕ) : ℝ :=
  if S.eta d.1 k < T then S.Wk d.1 k else 0

noncomputable def Ssum (T : ℝ) : ℝ :=
  ∑' d : RedIdx S, ∑' k : ℕ, S.Wterm T d k

lemma summable_Wterm' (T : ℝ) :
    Summable (fun p : RedIdx S × ℕ => S.Wterm T p.1 p.2) := by
  simpa [Wterm] using S.summable_Wterm (T := T)

lemma tsum_Wterm_swap (T : ℝ) :
    (∑' k : ℕ, ∑' d : RedIdx S, S.Wterm T d k) = S.Ssum T := by
  have hW := S.summable_Wterm' T
  have hWcomm : Summable (fun q : ℕ × RedIdx S => S.Wterm T q.2 q.1) := by
    have h := (Equiv.prodComm ℕ (RedIdx S)).summable_iff
      (f := fun p : RedIdx S × ℕ => S.Wterm T p.1 p.2) |>.mpr hW
    exact h.congr (fun q => rfl)
  calc (∑' k : ℕ, ∑' d : RedIdx S, S.Wterm T d k)
      = ∑' q : ℕ × RedIdx S, S.Wterm T q.2 q.1 := by
        rw [Summable.tsum_prod hWcomm]
    _ = ∑' p : RedIdx S × ℕ, S.Wterm T p.1 p.2 := by
        exact (Equiv.prodComm ℕ (RedIdx S)).tsum_eq
          (fun p : RedIdx S × ℕ => S.Wterm T p.1 p.2)
    _ = S.Ssum T := by
        rw [Summable.tsum_prod hW]
        rfl

lemma sum_axis_eq_Z6 {T : ℝ} (hT : 0 < T) :
    (∑' n : {n : Pt // n.2 = 0}, S.PhiTerm T n.1) = Z6 := by
  let e0 : {n : Pt // n.2 = 0} ≃ ℤ :=
    { toFun := fun n => n.1.1
      invFun := fun p => ⟨(p, 0), rfl⟩
      left_inv := by
        intro n
        rcases n with ⟨⟨p, q⟩, hq⟩
        simp only [Subtype.mk.injEq]
        simp at hq
        subst hq
        rfl
      right_inv := by intro p; rfl }
  calc (∑' n : {n : Pt // n.2 = 0}, S.PhiTerm T n.1)
      = ∑' p : ℤ, S.PhiTerm T (p, 0) := by
        rw [← e0.tsum_eq (fun p : ℤ => S.PhiTerm T (p, 0))]
        apply tsum_congr
        intro n
        congr 1
        rcases n with ⟨⟨p, q⟩, hq⟩
        simp at hq
        subst hq
        rfl
    _ = ∑' p : ℤ, (if 0 < p then (p : ℝ) ^ (-6 : ℤ) else 0) := by
        apply tsum_congr
        intro p
        exact S.PhiTerm_axis hT p
    _ = ∑' p : {p : ℤ // 0 < p}, (p.1 : ℝ) ^ (-6 : ℤ) := by
        have hind : (fun p : ℤ => if 0 < p then (p : ℝ) ^ (-6 : ℤ) else 0)
            = {p : ℤ | 0 < p}.indicator (fun p : ℤ => (p : ℝ) ^ (-6 : ℤ)) := by
          funext p
          by_cases hp : 0 < p <;> simp [Set.indicator, hp]
        rw [hind, ← tsum_subtype {p : ℤ | 0 < p}
          (fun p : ℤ => (p : ℝ) ^ (-6 : ℤ))]
        rfl
    _ = Z6 := Zpos_eq_Z6

lemma sum_pos_eq (T : ℝ) (hT : 0 < T) :
    (∑' n : {n : Pt // S.chamber n ∧ 0 < n.2}, S.PhiTerm T n.1)
      = Z6 * S.Ssum T := by
  classical
  have hf_sum : Summable (fun n : Pt => S.PhiTerm T n) := S.summable_phi_base hT
  have hsumSub : Summable (fun n : {n : Pt // S.chamber n ∧ 0 < n.2} =>
      S.PhiTerm T n.1) := by
    have h := hf_sum.subtype (fun n : Pt => S.chamber n ∧ 0 < n.2)
    exact h
  -- pull back along the ladder equivalence
  have hsumComp : Summable (fun t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d} =>
      S.PhiTerm T (S.ladderPoint t)) := by
    have h := (S.ladderEquiv).summable_iff
      (f := fun n : {n : Pt // S.chamber n ∧ 0 < n.2} => S.PhiTerm T n.1) |>.mpr hsumSub
    change Summable (fun t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d} =>
      S.PhiTerm T (S.ladderPoint t))
    exact h
  have hnn : 0 ≤ fun t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d} =>
      S.PhiTerm T (S.ladderPoint t) := fun t => S.PhiTerm_nonneg T _
  have hinnerSummable : ∀ m : {m : ℤ // 0 < m},
      Summable (fun q : ℕ × {d : Pt // S.Reduced d} =>
        S.PhiTerm T (S.ladderPoint (m, q))) := by
    have h := (summable_prod_of_nonneg (f := fun t :
      ({m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d}) =>
      S.PhiTerm T (S.ladderPoint t)) hnn).mp hsumComp
    exact h.1
  have hstep1 : (∑' n : {n : Pt // S.chamber n ∧ 0 < n.2}, S.PhiTerm T n.1)
      = ∑' t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d},
          S.PhiTerm T (S.ladderPoint t) := by
    rw [← (S.ladderEquiv).tsum_eq
      (fun n : {n : Pt // S.chamber n ∧ 0 < n.2} => S.PhiTerm T n.1)]
    apply tsum_congr
    intro t
    rfl
  have hstep2 : (∑' t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d},
          S.PhiTerm T (S.ladderPoint t))
      = ∑' m : {m : ℤ // 0 < m}, ∑' q : ℕ × {d : Pt // S.Reduced d},
          S.PhiTerm T (S.ladderPoint (m, q)) := by
    rw [Summable.tsum_prod hsumComp]
  have hinner : ∀ m : {m : ℤ // 0 < m},
      (∑' q : ℕ × {d : Pt // S.Reduced d}, S.PhiTerm T (S.ladderPoint (m, q)))
        = (m.1 : ℝ) ^ (-6 : ℤ) * S.Ssum T := by
    intro m
    rcases m with ⟨m0, hm0⟩
    rw [Summable.tsum_prod (hinnerSummable ⟨m0, hm0⟩)]
    have hcongr : ∀ k : ℕ,
        (∑' d : {d : Pt // S.Reduced d},
          S.PhiTerm T (S.ladderPoint (⟨m0, hm0⟩, k, d)))
        = (m0 : ℝ) ^ (-6 : ℤ) *
          (∑' d : {d : Pt // S.Reduced d}, S.Wterm T d k) := by
      intro k
      rw [← tsum_mul_left]
      apply tsum_congr
      intro d
      exact S.ladder_term_eq hm0 k d.2 T
    simp_rw [hcongr]
    rw [tsum_mul_left]
    congr 1
    exact S.tsum_Wterm_swap T
  calc (∑' n : {n : Pt // S.chamber n ∧ 0 < n.2}, S.PhiTerm T n.1)
      = ∑' t : {m : ℤ // 0 < m} × ℕ × {d : Pt // S.Reduced d},
          S.PhiTerm T (S.ladderPoint t) := hstep1
    _ = ∑' m : {m : ℤ // 0 < m}, ∑' q : ℕ × {d : Pt // S.Reduced d},
          S.PhiTerm T (S.ladderPoint (m, q)) := hstep2
    _ = ∑' m : {m : ℤ // 0 < m}, (m.1 : ℝ) ^ (-6 : ℤ) * S.Ssum T := by
        apply tsum_congr
        intro m
        exact hinner m
    _ = (∑' m : {m : ℤ // 0 < m}, (m.1 : ℝ) ^ (-6 : ℤ)) * S.Ssum T := by
        rw [tsum_mul_right]
    _ = Z6 * S.Ssum T := by
        exact congrArg (fun x : ℝ => x * S.Ssum T) Zpos_eq_Z6

theorem PhiOne_eq_sum (T : ℝ) (hT : 0 < T) :
    S.PhiOne T = Z6 + 2 * Z6 * S.Ssum T := by
  classical
  let f := S.PhiTerm T
  have hf_sum : Summable f := S.summable_phi_base hT
  let A0 : Set Pt := {n | n.2 = 0}
  let Ap : Set Pt := {n | S.chamber n ∧ 0 < n.2}
  let An : Set Pt := {n | S.chamber n ∧ n.2 < 0}
  have hsum0 : Summable (A0.indicator f) := hf_sum.indicator A0
  have hsumpos : Summable (Ap.indicator f) := hf_sum.indicator Ap
  have hsumneg : Summable (An.indicator f) := hf_sum.indicator An
  have hpoint : f = A0.indicator f + Ap.indicator f + An.indicator f := by
    funext n
    by_cases hch : S.chamber n
    · by_cases h0 : n.2 = 0
      · have hn : ¬ 0 < n.2 := by omega
        have hnn : ¬ n.2 < 0 := by omega
        simp [A0, Ap, An, hch, h0, hn, hnn]
      · by_cases hpos : 0 < n.2
        · have hneg : ¬ n.2 < 0 := by omega
          simp [A0, Ap, An, hch, h0, hpos, hneg]
        · have hneg : n.2 < 0 := by omega
          simp [A0, Ap, An, hch, h0, hpos, hneg]
    · have hf0 : f n = 0 := by
        unfold f PhiTerm
        simp [hch]
      by_cases h0 : n.2 = 0
      · simp [A0, Ap, An, hch, h0, hf0]
      · simp [A0, Ap, An, hch, h0, hf0]
  have haxis := S.sum_axis_eq_Z6 hT
  have hneg := S.sum_neg_eq_sum_pos (T := T)
  have hpos := S.sum_pos_eq T hT
  calc S.PhiOne T = ∑' n : Pt, f n := rfl
    _ = ∑' n : Pt, (A0.indicator f n + Ap.indicator f n + An.indicator f n) := by
        conv_lhs => rw [hpoint]
        simp only [Pi.add_apply]
    _ = (∑' n : Pt, A0.indicator f n) + (∑' n : Pt, Ap.indicator f n)
          + (∑' n : Pt, An.indicator f n) := by
        rw [Summable.tsum_add (hsum0.add hsumpos) hsumneg,
          Summable.tsum_add hsum0 hsumpos]
    _ = (∑' n : ↑A0, f n.1) + (∑' n : ↑Ap, f n.1) + (∑' n : ↑An, f n.1) := by
        rw [← tsum_subtype A0 f, ← tsum_subtype Ap f, ← tsum_subtype An f]
    _ = Z6 + 2 * (Z6 * S.Ssum T) := by
        change (∑' n : {n : Pt // n.2 = 0}, S.PhiTerm T n.1)
          + (∑' n : {n : Pt // S.chamber n ∧ 0 < n.2}, S.PhiTerm T n.1)
          + (∑' n : {n : Pt // S.chamber n ∧ n.2 < 0}, S.PhiTerm T n.1)
          = Z6 + 2 * (Z6 * S.Ssum T)
        rw [haxis, hneg, hpos]
        ring
    _ = Z6 + 2 * Z6 * S.Ssum T := by ring


/-! ### The tail coefficients `E = Σ_O Σ_k (W_{O,k} - w_O)` -/

noncomputable def Lam : ℝ := |(S.tr : ℝ)| / (2 * S.r)

lemma Lam_nonneg : 0 ≤ S.Lam := by
  unfold Lam
  have hr := S.r_pos
  positivity

noncomputable def Cdiff : ℝ := (3 + 3 * S.Lam + S.Lam ^ 2) * S.Lam / S.cLam ^ 3

lemma Cdiff_nonneg : 0 ≤ S.Cdiff := by
  have hc := S.cLam_pos
  have hl := S.Lam_nonneg
  unfold Cdiff
  positivity

lemma epow_eq_geom (k : ℕ) : S.epow k = ((S.eps ^ 2)⁻¹) ^ k := by
  unfold epow
  rw [inv_pow]
  congr 1
  rw [pow_mul]

lemma summable_epow : Summable (fun k : ℕ => S.epow k) := by
  have hq : (S.eps ^ 2)⁻¹ < 1 := by
    have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
    exact inv_lt_one_of_one_lt₀ h2
  have hq0 : 0 < (S.eps ^ 2)⁻¹ := by
    have he := S.eps_pos
    positivity
  have hgeom : Summable (fun k : ℕ => ((S.eps ^ 2)⁻¹) ^ k) :=
    summable_geometric_of_lt_one hq0.le hq
  exact hgeom.congr (fun k => (S.epow_eq_geom k).symm)

lemma summable_mul_prod_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))]
  constructor
  · intro a
    exact Summable.mul_left (f a) hg
  · have hts : ∀ a : α, (∑' b : β, f a * g b) = f a * (∑' b : β, g b) :=
      fun a => tsum_mul_left
    simp_rw [hts]
    exact Summable.mul_right (∑' b : β, g b) hf

lemma Wk_sub_wO_abs_le {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    |S.Wk d k - S.wO d| ≤ S.Cdiff * S.wO d * S.epow k := by
  have hu := S.reduced_u_pos hd
  have hv := S.reduced_v_pos hd
  have hw := S.wO_pos hd
  have hc := S.cLam_pos
  have hLam := S.Lam_nonneg
  let y : ℝ := S.lam d * S.epow k
  have hy_abs : |y| ≤ S.Lam * S.epow k := by
    dsimp [y]
    rw [abs_mul, abs_of_pos (S.epow_pos k)]
    exact mul_le_mul_of_nonneg_right (S.lam_abs_le hd) (S.epow_pos k).le
  have hy_le : |y| ≤ S.Lam := le_trans hy_abs (by
    have h := S.epow_le_one k
    nlinarith [S.Lam_nonneg])
  have hZ : 0 < 1 - y := by
    have h := S.cLam_le_one_sub hd k
    dsimp [y]
    linarith
  have hZlower : S.cLam ≤ 1 - y := by
    have h := S.cLam_le_one_sub hd k
    dsimp [y]
    exact h
  have hZupper : 1 - y ≤ 1 + S.Lam := by
    have h : -S.Lam ≤ y := by
      have := neg_abs_le y
      linarith [hy_le]
    linarith
  -- polynomial bound
  have hpoly : |1 - (1 - y) ^ 3| ≤ (3 + 3 * S.Lam + S.Lam ^ 2) * |y| := by
    have h1 : 0 ≤ |y| := abs_nonneg y
    have h2 : |y| ^ 2 ≤ S.Lam * |y| := by
      have := mul_le_mul_of_nonneg_right hy_le h1
      simpa [sq] using this
    have h3 : |y| ^ 3 ≤ S.Lam ^ 2 * |y| := by
      have h25 := pow_le_pow_left₀ h1 hy_le 2
      have := mul_le_mul_of_nonneg_right h25 h1
      have hEq : S.Lam ^ 2 * |y| = S.Lam ^ 2 * |y| := rfl
      nlinarith [this, h2, hLam, h1]
    have hsplit : 1 - (1 - y) ^ 3 = 3 * y - 3 * y ^ 2 + y ^ 3 := by ring
    rw [hsplit]
    calc |3 * y - 3 * y ^ 2 + y ^ 3|
        ≤ |3 * y - 3 * y ^ 2| + |y ^ 3| := abs_add_le _ _
      _ ≤ |3 * y| + |3 * y ^ 2| + |y ^ 3| := by
          have := abs_sub (3 * y) (3 * y ^ 2)
          linarith [abs_nonneg (y ^ 3)]
      _ = 3 * |y| + 3 * |y| ^ 2 + |y| ^ 3 := by
          have h1' : |3 * y| = 3 * |y| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
          have h2' : |3 * y ^ 2| = 3 * |y| ^ 2 := by
            rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
          have h3' : |y ^ 3| = |y| ^ 3 := by rw [abs_pow]
          rw [h1', h2', h3']
      _ ≤ 3 * |y| + 3 * (S.Lam * |y|) + S.Lam ^ 2 * |y| := by
          nlinarith [h2, h3]
      _ = (3 + 3 * S.Lam + S.Lam ^ 2) * |y| := by ring
  have hdiff : S.Wk d k - S.wO d = S.wO d * ((1 / (1 - y) ^ 3) - 1) := by
    unfold Wk
    dsimp [y]
    field_simp [ne_of_gt hZ, ne_of_gt hw]
  have hstep : |(1 / (1 - y) ^ 3) - 1| ≤
      (3 + 3 * S.Lam + S.Lam ^ 2) * (S.Lam * S.epow k) / S.cLam ^ 3 := by
    have heq : (1 / (1 - y) ^ 3) - 1 = (1 - (1 - y) ^ 3) / (1 - y) ^ 3 := by
      field_simp [ne_of_gt hZ]
    rw [heq, abs_div, abs_of_pos (pow_pos hZ 3)]
    have hnum := hpoly
    have hden : S.cLam ^ 3 ≤ (1 - y) ^ 3 := by
      have := pow_le_pow_left₀ hc.le hZlower 3
      exact this
    have hdenpos : 0 < (1 - y) ^ 3 := pow_pos hZ 3
    have hdiv : |1 - (1 - y) ^ 3| / (1 - y) ^ 3 ≤
        ((3 + 3 * S.Lam + S.Lam ^ 2) * |y|) / S.cLam ^ 3 := by
      apply div_le_div₀ (by positivity) hnum (pow_pos hc 3) hden
    have habs : |y| ≤ S.Lam * S.epow k := hy_abs
    have hstep2 : ((3 + 3 * S.Lam + S.Lam ^ 2) * |y|) / S.cLam ^ 3 ≤
        ((3 + 3 * S.Lam + S.Lam ^ 2) * (S.Lam * S.epow k)) / S.cLam ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left habs (by positivity)
    exact le_trans hdiv hstep2
  rw [hdiff, abs_mul, abs_of_pos hw]
  calc S.wO d * |(1 / (1 - y) ^ 3) - 1|
      ≤ S.wO d * ((3 + 3 * S.Lam + S.Lam ^ 2) * (S.Lam * S.epow k) / S.cLam ^ 3) :=
        mul_le_mul_of_nonneg_left hstep hw.le
    _ = S.Cdiff * S.wO d * S.epow k := by
        unfold Cdiff
        ring

lemma summable_abs_diff :
    Summable (fun p : RedIdx S × ℕ =>
      |S.Wk p.1.1 p.2 - S.wO p.1.1|) := by
  have hmaj : Summable (fun p : RedIdx S × ℕ =>
      (S.Cdiff * S.wO p.1.1) * S.epow p.2) := by
    have hf : Summable (fun d : RedIdx S => S.Cdiff * S.wO d.1) :=
      Summable.mul_left S.Cdiff S.summable_w
    exact summable_mul_prod_nonneg hf S.summable_epow
      (fun d => mul_nonneg S.Cdiff_nonneg (S.wO_nonneg d))
      (fun k => (S.epow_pos k).le)
  refine Summable.of_nonneg_of_le (fun p => abs_nonneg _) (fun p => ?_) hmaj
  have h := S.Wk_sub_wO_abs_le p.1.2 p.2
  calc |S.Wk p.1.1 p.2 - S.wO p.1.1|
      ≤ S.Cdiff * S.wO p.1.1 * S.epow p.2 := h
    _ = (S.Cdiff * S.wO p.1.1) * S.epow p.2 := by ring

lemma summable_diff :
    Summable (fun p : RedIdx S × ℕ => S.Wk p.1.1 p.2 - S.wO p.1.1) := by
  refine S.summable_abs_diff.of_norm_bounded ?_
  intro p
  rw [Real.norm_eq_abs]

lemma summable_diff_slice (d : RedIdx S) :
    Summable (fun k : ℕ => S.Wk d.1 k - S.wO d.1) := by
  have h := (summable_prod_of_nonneg (f := fun p : RedIdx S × ℕ =>
      |S.Wk p.1.1 p.2 - S.wO p.1.1|) (fun p => abs_nonneg _)).mp
    S.summable_abs_diff
  refine (h.1 d).of_norm_bounded ?_
  intro k
  rw [Real.norm_eq_abs]

noncomputable def E : ℝ :=
  ∑' d : RedIdx S, ∑' k : ℕ, (S.Wk d.1 k - S.wO d.1)

lemma E_eq_prod :
    S.E = ∑' p : RedIdx S × ℕ, (S.Wk p.1.1 p.2 - S.wO p.1.1) := by
  rw [Summable.tsum_prod S.summable_diff]
  rfl

lemma summable_E_slices :
    Summable (fun d : RedIdx S => ∑' k : ℕ, (S.Wk d.1 k - S.wO d.1)) := by
  have h := (summable_prod_of_nonneg (f := fun p : RedIdx S × ℕ =>
      |S.Wk p.1.1 p.2 - S.wO p.1.1|) (fun p => abs_nonneg _)).mp
    S.summable_abs_diff
  refine Summable.of_norm_bounded (g := fun d : RedIdx S =>
      ∑' k : ℕ, |S.Wk d.1 k - S.wO d.1|) h.2 ?_
  intro d
  have hslice := h.1 d
  calc ‖∑' k : ℕ, (S.Wk d.1 k - S.wO d.1)‖
      = |∑' k : ℕ, (S.Wk d.1 k - S.wO d.1)| := Real.norm_eq_abs _
    _ ≤ ∑' k : ℕ, |S.Wk d.1 k - S.wO d.1| := by
        have hnorm : Summable (fun k : ℕ => ‖S.Wk d.1 k - S.wO d.1‖) := by
          refine hslice.congr (fun k => ?_)
          rw [Real.norm_eq_abs]
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm


/-! ### The `α_O + k Δ` grid, the boundary set and the floor index -/

noncomputable def grid (d : RedIdx S) (k : ℕ) : ℝ :=
  S.alpha d.1 + (k : ℝ) * S.Delta

noncomputable def mIndex (d : RedIdx S) (T : ℝ) : ℕ :=
  (Int.floor ((T - S.alpha d.1) / S.Delta)).toNat

noncomputable def I (d : RedIdx S) (T : ℝ) : ℝ :=
  if S.eta d.1 (S.mIndex d T) < T then 0 else 1

noncomputable def boundarySet : Set ℝ :=
  {T | ∃ d : RedIdx S, ∃ k : ℕ,
    (S.eta d.1 k ≤ T ∧ T ≤ S.grid d k) ∨ (S.grid d k ≤ T ∧ T ≤ S.eta d.1 k)}

lemma eta_lt_iff_grid_lt_of_not_boundary {T : ℝ} (hbd : T ∉ S.boundarySet)
    (d : RedIdx S) (k : ℕ) :
    S.eta d.1 k < T ↔ S.grid d k < T := by
  constructor
  · intro he
    by_contra hg
    exact hbd ⟨d, k, Or.inl ⟨he.le, le_of_not_gt hg⟩⟩
  · intro hg
    by_contra he
    exact hbd ⟨d, k, Or.inr ⟨hg.le, le_of_not_gt he⟩⟩

lemma grid_eq (d : RedIdx S) (k : ℕ) :
    S.grid d k = S.alpha d.1 + (k : ℝ) * S.Delta := rfl

lemma eta_lt_iff_k_le_mIndex {T : ℝ} (hT : S.alphaMin + S.Delta < T)
    (hbd : T ∉ S.boundarySet) (d : RedIdx S) (k : ℕ) :
    S.eta d.1 k < T ↔ k ≤ S.mIndex d T := by
  rw [S.eta_lt_iff_grid_lt_of_not_boundary hbd d k]
  unfold grid mIndex
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hΔ := S.Delta_pos
  have hαle : S.alpha d.1 ≤ S.alphaMin + S.Delta := (S.alpha_bounds d.2).2
  have hxpos : 0 < x := by
    rw [hxdef]
    apply div_pos _ hΔ
    linarith
  have hxnonint : ¬ ∃ z : ℤ, x = z := by
    rintro ⟨z, hz⟩
    have hz0 : 0 ≤ z := by
      have hzpos : (0:ℝ) < (z:ℝ) := by rw [← hz]; exact hxpos
      exact_mod_cast hzpos.le
    have hTgrid : T = S.grid d z.toNat := by
      have hzcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
      unfold grid
      have : (T - S.alpha d.1) = z * S.Delta := by
        rw [hxdef] at hz
        field_simp [ne_of_gt hΔ] at hz
        linarith
      rw [show T = S.alpha d.1 + (z * S.Delta) by linarith]
      congr 2
      exact_mod_cast hzcast.symm
    apply hbd
    refine ⟨d, z.toNat, ?_⟩
    rw [hTgrid]
    rcases le_total (S.eta d.1 z.toNat) (S.grid d z.toNat) with h | h
    · exact Or.inl ⟨h, le_rfl⟩
    · exact Or.inr ⟨le_rfl, h⟩
  have hfloor_nonneg : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hxpos.le
  have hmcast : ((S.mIndex d T : ℕ) : ℤ) = Int.floor x := by
    unfold mIndex
    rw [hxdef]
    exact Int.toNat_of_nonneg hfloor_nonneg
  have hgrid : S.alpha d.1 + (k : ℝ) * S.Delta < T ↔ (k : ℝ) < x := by
    rw [hxdef, lt_div_iff₀ hΔ]
    constructor <;> intro h <;> linarith
  rw [hgrid]
  constructor
  · intro hk
    have hkZ : (k : ℤ) ≤ Int.floor x := (Int.le_floor).mpr hk.le
    have : (k : ℤ) ≤ (S.mIndex d T : ℤ) := by rwa [hmcast]
    exact_mod_cast this
  · intro hk
    have hkZ : (k : ℤ) ≤ (S.mIndex d T : ℤ) := by exact_mod_cast hk
    have hkZ' : (k : ℤ) ≤ Int.floor x := by rwa [hmcast] at hkZ
    have hkx : (k : ℝ) ≤ x := (Int.le_floor).mp hkZ'
    rcases lt_or_eq_of_le hkx with hlt | heq
    · exact hlt
    · exfalso
      apply hxnonint
      exact ⟨k, heq.symm⟩

lemma eta_gt_T_of_not_counted {T : ℝ} (hT : S.alphaMin + S.Delta < T)
    (hbd : T ∉ S.boundarySet) (d : RedIdx S) {k : ℕ}
    (hk : ¬ k ≤ S.mIndex d T) : T ≤ S.eta d.1 k := by
  exact le_of_not_gt (fun hlt => hk ((S.eta_lt_iff_k_le_mIndex hT hbd d k).mp hlt))


lemma summable_abs_diff_slice (d : RedIdx S) :
    Summable (fun k : ℕ => |S.Wk d.1 k - S.wO d.1|) := by
  have h := (summable_prod_of_nonneg (f := fun p : RedIdx S × ℕ =>
      |S.Wk p.1.1 p.2 - S.wO p.1.1|) (fun p => abs_nonneg _)).mp
    S.summable_abs_diff
  exact h.1 d


lemma mIndex_cast_eq_floor {T : ℝ} (hT : S.alphaMin + S.Delta < T) (d : RedIdx S) :
    ((S.mIndex d T : ℕ) : ℝ) = (Int.floor ((T - S.alpha d.1) / S.Delta) : ℝ) := by
  have hΔ := S.Delta_pos
  have hαle := (S.alpha_bounds d.2).2
  have hxpos : 0 < (T - S.alpha d.1) / S.Delta :=
    div_pos (by linarith) hΔ
  have hfl := Int.floor_nonneg.mpr hxpos.le
  unfold mIndex
  have hZ : ((Int.floor ((T - S.alpha d.1) / S.Delta)).toNat : ℤ) =
      Int.floor ((T - S.alpha d.1) / S.Delta) := Int.toNat_of_nonneg hfl
  exact_mod_cast hZ

lemma sum_range_Wk_eq (d : RedIdx S) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), S.Wk d.1 k)
      = (((m + 1 : ℕ) : ℝ) * S.wO d.1)
        + (∑' k : ℕ, (S.Wk d.1 k - S.wO d.1))
        - (∑' k : ℕ, if k ≤ m then 0 else (S.Wk d.1 k - S.wO d.1)) := by
  classical
  let D : ℕ → ℝ := fun k => S.Wk d.1 k - S.wO d.1
  have hf : Summable D := S.summable_diff_slice d
  let g : ℕ → ℝ := fun k => if k ≤ m then D k else 0
  let h : ℕ → ℝ := fun k => if k ≤ m then 0 else D k
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hk' : ¬ k ≤ m := by omega
    simp [g, hk']
  have hh : Summable h := by
    have h1 : Summable ({k : ℕ | ¬ k ≤ m}.indicator D) := hf.indicator _
    refine h1.congr (fun k => ?_)
    by_cases hk : k ≤ m
    · simp [Set.indicator, h, hk]
    · simp [Set.indicator, h, hk]
  have hdiff : (∑' k : ℕ, D k) = (∑' k : ℕ, g k) + (∑' k : ℕ, h k) := by
    rw [← Summable.tsum_add hg hh]
    apply tsum_congr
    intro k
    by_cases hk : k ≤ m <;> simp [g, h, hk]
  have hg_eq : (∑' k : ℕ, g k) = ∑ k ∈ Finset.range (m + 1), D k := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := by
        simp only [Finset.mem_range] at hk; omega
      simp [g, hk']
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hk' : ¬ k ≤ m := by omega
      simp [g, hk']
  have hW : (∑ k ∈ Finset.range (m + 1), S.Wk d.1 k)
      = (((m + 1 : ℕ) : ℝ) * S.wO d.1)
        + ∑ k ∈ Finset.range (m + 1), D k := by
    have hpt : ∀ k ∈ Finset.range (m + 1), S.Wk d.1 k = S.wO d.1 + D k := by
      intro k hk
      dsimp [D]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range]
    push_cast
    ring
  rw [hW, ← hg_eq, hdiff]
  have htail : (∑' k : ℕ, if k ≤ m then 0 else D k) = ∑' k : ℕ, h k := by
    apply tsum_congr
    intro k
    rfl
  rw [htail]
  ring

lemma series_eq_offBoundary {T : ℝ} (hT : S.alphaMin + S.Delta < T)
    (hbd : T ∉ S.boundarySet) (d : RedIdx S) :
    (∑' k : ℕ, S.Wterm T d k)
      = ((T - S.alpha d.1) / S.Delta) * S.wO d.1
        + S.wO d.1 * (1 - Int.fract ((T - S.alpha d.1) / S.Delta))
        + (∑' k : ℕ, (S.Wk d.1 k - S.wO d.1))
        - (∑' k : ℕ,
            if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)) := by
  classical
  let m := S.mIndex d T
  have hWterm : (∑' k : ℕ, S.Wterm T d k)
      = ∑ k ∈ Finset.range (m + 1), S.Wk d.1 k := by
    unfold Wterm
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := by
        simp only [Finset.mem_range] at hk; omega
      have hlt : S.eta d.1 k < T := (S.eta_lt_iff_k_le_mIndex hT hbd d k).mpr hk'
      simp [hlt]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      have hk' : ¬ k ≤ m := by omega
      have hge : T ≤ S.eta d.1 k := S.eta_gt_T_of_not_counted hT hbd d hk'
      have hnot : ¬ S.eta d.1 k < T := not_lt.mpr hge
      simp [hnot]
  rw [hWterm, S.sum_range_Wk_eq d m]
  -- replace m+1 by x + (1 - fract x)
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hmcast : ((m : ℕ) : ℝ) = (Int.floor x : ℝ) := by
    change ((S.mIndex d T : ℕ) : ℝ) = (Int.floor x : ℝ)
    rw [hxdef]
    exact S.mIndex_cast_eq_floor hT d
  have hx_eq : x = (Int.floor x : ℝ) + Int.fract x := by
    linarith [Int.floor_add_fract x]
  have hmp1 : (((m + 1 : ℕ) : ℝ)) = x + (1 - Int.fract x) := by
    push_cast
    rw [hmcast]
    linarith [Int.floor_add_fract x]
  rw [hmp1]
  ring

lemma tail_abs_bound (d : RedIdx S) (m : ℕ) :
    |(∑' k : ℕ, if k ≤ m then 0 else (S.Wk d.1 k - S.wO d.1))|
      ≤ S.Cdiff * S.wO d.1 * (∑' k : ℕ, if k ≤ m then 0 else S.epow k) := by
  classical
  let D : ℕ → ℝ := fun k => S.Wk d.1 k - S.wO d.1
  let h : ℕ → ℝ := fun k => if k ≤ m then 0 else D k
  let h' : ℕ → ℝ := fun k => if k ≤ m then 0 else |D k|
  have hf : Summable D := S.summable_diff_slice d
  have hh : Summable h := by
    have h1 : Summable ({k : ℕ | ¬ k ≤ m}.indicator D) := hf.indicator _
    refine h1.congr (fun k => ?_)
    by_cases hk : k ≤ m <;> simp [Set.indicator, h, hk]
  have hh' : Summable h' := by
    have h1 : Summable ({k : ℕ | ¬ k ≤ m}.indicator (fun k => |D k|)) :=
      (S.summable_abs_diff_slice d).indicator _
    refine h1.congr (fun k => ?_)
    by_cases hk : k ≤ m <;> simp [Set.indicator, h', hk]
  have habs : |∑' k, h k| ≤ ∑' k, h' k := by
    have hEq : (fun k => ‖h k‖) = h' := by
      funext k
      by_cases hk : k ≤ m <;> simp [h, h', hk, Real.norm_eq_abs]
    have hnorm : Summable (fun k => ‖h k‖) := by rw [hEq]; exact hh'
    have h := norm_tsum_le_tsum_norm hnorm
    rw [hEq] at h
    simpa [Real.norm_eq_abs] using h
  have hbound : ∀ k : ℕ, h' k ≤
      S.Cdiff * S.wO d.1 * (if k ≤ m then 0 else S.epow k) := by
    intro k
    by_cases hk : k ≤ m
    · simp [h', hk]
    · simp only [h', hk, if_false]
      exact S.Wk_sub_wO_abs_le d.2 k
  have hgeom : Summable (fun k : ℕ => if k ≤ m then (0 : ℝ) else S.epow k) := by
    have h1 : Summable ({k : ℕ | ¬ k ≤ m}.indicator (fun k => S.epow k)) :=
      S.summable_epow.indicator _
    refine h1.congr (fun k => ?_)
    by_cases hk : k ≤ m <;> simp [Set.indicator, hk]
  have h2 : Summable (fun k : ℕ => S.Cdiff * S.wO d.1 *
      (if k ≤ m then 0 else S.epow k)) :=
    hgeom.mul_left (S.Cdiff * S.wO d.1)
  have hle : (∑' k, h' k) ≤
      ∑' k, S.Cdiff * S.wO d.1 * (if k ≤ m then 0 else S.epow k) :=
    Summable.tsum_le_tsum hbound hh' h2
  calc |(∑' k : ℕ, if k ≤ m then 0 else (S.Wk d.1 k - S.wO d.1))|
      = |∑' k, h k| := rfl
    _ ≤ ∑' k, h' k := habs
    _ ≤ ∑' k, S.Cdiff * S.wO d.1 * (if k ≤ m then 0 else S.epow k) := hle
    _ = S.Cdiff * S.wO d.1 * (∑' k, if k ≤ m then 0 else S.epow k) := by
        rw [tsum_mul_left]


lemma epow_add (a b : ℕ) : S.epow (a + b) = S.epow a * S.epow b := by
  rw [S.epow_eq_geom, S.epow_eq_geom, S.epow_eq_geom, pow_add]

lemma summable_epow_tail (m : ℕ) :
    Summable (fun k : ℕ => if k ≤ m then (0 : ℝ) else S.epow k) := by
  have h1 : Summable ({k : ℕ | ¬ k ≤ m}.indicator (fun k => S.epow k)) :=
    S.summable_epow.indicator _
  refine h1.congr (fun k => ?_)
  by_cases hk : k ≤ m <;> simp [Set.indicator, hk]

lemma tsum_epow_tail_eq (m : ℕ) :
    (∑' k : ℕ, if k ≤ m then (0 : ℝ) else S.epow k)
      = S.epow (m + 1) / (1 - (S.eps ^ 2)⁻¹) := by
  let q : ℝ := (S.eps ^ 2)⁻¹
  have hqpos : 0 < q := by
    have he := S.eps_pos
    dsimp [q]; positivity
  have hq1 : q < 1 := by
    have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ h2
  have hstep : (∑' k : ℕ, if k ≤ m then (0 : ℝ) else S.epow k)
      = ∑' k : {k : ℕ // m < k}, S.epow k.1 := by
    have hind : (fun k : ℕ => if k ≤ m then (0 : ℝ) else S.epow k)
        = {k : ℕ | m < k}.indicator (fun k => S.epow k) := by
      funext k
      by_cases hk : m < k
      · have hk' : ¬ k ≤ m := by omega
        simp [Set.indicator, hk, hk']
      · have hk' : k ≤ m := by omega
        simp [Set.indicator, hk, hk']
    rw [hind, ← tsum_subtype {k : ℕ | m < k} (fun k => S.epow k)]
    rfl
  let e : ℕ ≃ {k : ℕ // m < k} :=
    { toFun := fun j => ⟨m + 1 + j, by omega⟩
      invFun := fun k => k.1 - (m + 1)
      left_inv := by intro j; simp
      right_inv := by
        intro k
        ext
        dsimp
        have := k.2
        omega }
  rw [hstep, ← e.tsum_eq (fun k : {k : ℕ // m < k} => S.epow k.1)]
  have hterm : ∀ j : ℕ, S.epow (e j).1 = S.epow (m + 1) * q ^ j := by
    intro j
    have hcast : (e j).1 = (m + 1) + j := rfl
    rw [hcast, S.epow_add]
    congr 1
    rw [S.epow_eq_geom]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hqpos.le hq1]
  change S.epow (m + 1) * (1 - q)⁻¹ = S.epow (m + 1) / (1 - q)
  rw [div_eq_mul_inv]

lemma summable_tail (T : ℝ) :
    Summable (fun d : RedIdx S =>
      ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)) := by
  let q : ℝ := (S.eps ^ 2)⁻¹
  have hqpos : 0 < q := by
    have he := S.eps_pos; dsimp [q]; positivity
  have hq1 : q < 1 := by
    have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
    dsimp [q]; exact inv_lt_one_of_one_lt₀ h2
  have hC : 0 ≤ S.Cdiff / (1 - q) := by
    have := S.Cdiff_nonneg
    have : 0 < 1 - q := sub_pos.mpr hq1
    positivity
  refine Summable.of_norm_bounded
    (g := fun d : RedIdx S => (S.Cdiff / (1 - q)) * S.wO d.1) ?_ ?_
  · exact S.summable_w.mul_left _
  · intro d
    rw [Real.norm_eq_abs]
    have h := S.tail_abs_bound d (S.mIndex d T)
    have hle_epow : (∑' k : ℕ, if k ≤ S.mIndex d T then 0 else S.epow k)
        ≤ (1 - q)⁻¹ := by
      rw [S.tsum_epow_tail_eq (S.mIndex d T)]
      have hqeq : q = (S.eps ^ 2)⁻¹ := rfl
      rw [hqeq]
      have hden : 0 < 1 - (S.eps ^ 2)⁻¹ := sub_pos.mpr hq1
      calc S.epow (S.mIndex d T + 1) / (1 - (S.eps ^ 2)⁻¹)
          ≤ 1 / (1 - (S.eps ^ 2)⁻¹) := by
            apply div_le_div_of_nonneg_right (S.epow_le_one _) hden.le
        _ = (1 - (S.eps ^ 2)⁻¹)⁻¹ := by rw [one_div]
    have hW := S.wO_nonneg d
    have h1 : |(∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1))|
        ≤ S.Cdiff * S.wO d.1 * ((1 - q)⁻¹) := by
      refine le_trans h ?_
      apply mul_le_mul_of_nonneg_left hle_epow
      exact mul_nonneg S.Cdiff_nonneg hW
    have h2 : S.Cdiff * S.wO d.1 * (1 - q)⁻¹ = (S.Cdiff / (1 - q)) * S.wO d.1 := by
      field_simp [ne_of_gt (sub_pos.mpr hq1)]
    exact h1.trans_eq h2


lemma epow_eq_exp (k : ℕ) :
    S.epow k = Real.exp (-(2 * (k : ℝ)) * S.Delta) := by
  unfold epow Delta
  rw [← Real.exp_log S.eps_pos]
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  rw [Real.log_exp]
  push_cast
  ring

lemma epow_mIndex_add_one_le {T : ℝ} (hT : S.alphaMin + S.Delta < T) (d : RedIdx S) :
    S.epow (S.mIndex d T + 1)
      ≤ Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)) := by
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hΔ := S.Delta_pos
  have hxpos : 0 < x := by
    rw [hxdef]
    apply div_pos _ hΔ
    have := (S.alpha_bounds d.2).2
    linarith
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor x : ℝ) := by
    rw [show x = (T - S.alpha d.1) / S.Delta from hxdef]
    exact S.mIndex_cast_eq_floor hT d
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfl : (Int.floor x : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]
    field_simp [ne_of_gt hΔ]
  have hexp : -(2 * (((S.mIndex d T + 1 : ℕ) : ℝ))) * S.Delta
      = -2 * T + 2 * S.alpha d.1 - 2 * S.Delta * (1 - Int.fract x) := by
    have hcast : (((S.mIndex d T + 1 : ℕ) : ℝ)) = (Int.floor x : ℝ) + 1 := by
      push_cast; rw [hmcast]
    rw [hcast]
    have : ((Int.floor x : ℝ) + 1) * S.Delta = x * S.Delta + (1 - Int.fract x) * S.Delta := by
      have := hfl
      nlinarith [hfl, hxT]
    calc -(2 * ((Int.floor x : ℝ) + 1)) * S.Delta
        = -2 * (((Int.floor x : ℝ) + 1) * S.Delta) := by ring
      _ = -2 * (x * S.Delta + (1 - Int.fract x) * S.Delta) := by rw [this]
      _ = -2 * T + 2 * S.alpha d.1 - 2 * S.Delta * (1 - Int.fract x) := by
            rw [hxT]; ring
  rw [S.epow_eq_exp (S.mIndex d T + 1), hexp]
  have hmono : -2 * T + 2 * S.alpha d.1 - 2 * S.Delta * (1 - Int.fract x)
      ≤ -2 * T + 2 * S.alpha d.1 := by
    have : 0 ≤ 2 * S.Delta * (1 - Int.fract x) := by
      have : 0 < 1 - Int.fract x := by linarith
      positivity
    linarith
  have hexp2 : Real.exp (-2 * T + 2 * S.alpha d.1)
      ≤ Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hle := (S.alpha_bounds d.2).2
    linarith
  exact le_trans (Real.exp_le_exp.mpr hmono) hexp2

noncomputable def Ctail : ℝ :=
  S.Cdiff * Real.exp (2 * (S.alphaMin + S.Delta)) / (1 - (S.eps ^ 2)⁻¹)

lemma Ctail_nonneg : 0 ≤ S.Ctail := by
  have hq1 : (S.eps ^ 2)⁻¹ < 1 := by
    have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
    exact inv_lt_one_of_one_lt₀ h2
  have hq0 : 0 < (S.eps ^ 2)⁻¹ := by
    have he := S.eps_pos; positivity
  unfold Ctail
  have hc := S.Cdiff_nonneg
  have hexp : 0 < Real.exp (2 * (S.alphaMin + S.Delta)) := Real.exp_pos _
  have hden : 0 < 1 - (S.eps ^ 2)⁻¹ := sub_pos.mpr hq1
  positivity

lemma tail_tsum_abs_bound {T : ℝ} (hT : S.alphaMin + S.Delta < T) :
    |(∑' d : RedIdx S,
        ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1))|
      ≤ S.Ctail * Real.exp (-2 * T) * S.W := by
  classical
  let tail : RedIdx S → ℝ := fun d =>
    ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)
  have hsum : Summable tail := S.summable_tail T
  let q : ℝ := (S.eps ^ 2)⁻¹
  have hqpos : 0 < q := by
    have he := S.eps_pos; dsimp [q]; positivity
  have hq1 : q < 1 := by
    have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
    dsimp [q]; exact inv_lt_one_of_one_lt₀ h2
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hbound_d : ∀ d : RedIdx S, |tail d| ≤
      S.Ctail * Real.exp (-2 * T) * S.wO d.1 := by
    intro d
    have h1 := S.tail_abs_bound d (S.mIndex d T)
    have htail_eq : (∑' k : ℕ, if k ≤ S.mIndex d T then 0 else S.epow k)
        = S.epow (S.mIndex d T + 1) * (1 - q)⁻¹ := by
      rw [S.tsum_epow_tail_eq (S.mIndex d T)]
      have hqeq : q = (S.eps ^ 2)⁻¹ := rfl
      rw [hqeq, div_eq_mul_inv]
    have h2 : S.Cdiff * S.wO d.1 *
        (∑' k : ℕ, if k ≤ S.mIndex d T then 0 else S.epow k)
        ≤ S.Cdiff * S.wO d.1 *
          (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)) * (1 - q)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg S.Cdiff_nonneg (S.wO_nonneg d))
      rw [htail_eq]
      apply mul_le_mul_of_nonneg_right (S.epow_mIndex_add_one_le hT d) (by positivity)
    have h3 : S.Cdiff * S.wO d.1 *
          (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)) * (1 - q)⁻¹)
        = S.Ctail * Real.exp (-2 * T) * S.wO d.1 := by
      unfold Ctail
      have hqeq : q = (S.eps ^ 2)⁻¹ := rfl
      rw [hqeq]
      field_simp [ne_of_gt hden]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have htail_abs_sum : Summable (fun d : RedIdx S => |tail d|) := by
    refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) (fun d => hbound_d d) ?_
    exact S.summable_w.mul_left _
  have htsum_abs := norm_tsum_le_tsum_norm (by
    refine htail_abs_sum.congr (fun d => ?_)
    rw [Real.norm_eq_abs])
  have hnorm : |∑' d : RedIdx S, tail d| ≤ ∑' d : RedIdx S, |tail d| := by
    simpa [Real.norm_eq_abs] using htsum_abs
  have hsum_le : (∑' d : RedIdx S, |tail d|) ≤
      ∑' d : RedIdx S, S.Ctail * Real.exp (-2 * T) * S.wO d.1 :=
    Summable.tsum_le_tsum hbound_d htail_abs_sum (S.summable_w.mul_left _)
  have hfac : (∑' d : RedIdx S, S.Ctail * Real.exp (-2 * T) * S.wO d.1)
      = S.Ctail * Real.exp (-2 * T) * S.W := by
    rw [tsum_mul_left]
    rfl
  exact le_trans hnorm (le_trans hsum_le (le_of_eq hfac))

noncomputable def aEta : ℝ := 2 * Z6 * S.W / S.Delta

noncomputable def Bper (T : ℝ) : ℝ :=
  Z6 + 2 * Z6 * (S.W - S.A1 / S.Delta + S.E
    - (∑' d : RedIdx S, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta)))


lemma summable_xw (T : ℝ) :
    Summable (fun d : RedIdx S => ((T - S.alpha d.1) / S.Delta) * S.wO d.1) := by
  have h1 : Summable (fun d : RedIdx S => (T / S.Delta) * S.wO d.1) :=
    S.summable_w.mul_left (T / S.Delta)
  have h2 : Summable (fun d : RedIdx S => (1 / S.Delta) * (S.wO d.1 * S.alpha d.1)) :=
    S.summable_w_alpha.mul_left (1 / S.Delta)
  refine (h1.sub h2).congr (fun d => ?_)
  ring

lemma summable_w_fract (T : ℝ) :
    Summable (fun d : RedIdx S =>
      S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta)) := by
  refine Summable.of_norm_bounded (g := fun d : RedIdx S => S.wO d.1) S.summable_w ?_
  intro d
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.wO_nonneg d)]
  have h0 := Int.fract_nonneg ((T - S.alpha d.1) / S.Delta)
  have h1 := Int.fract_lt_one ((T - S.alpha d.1) / S.Delta)
  have hf : |Int.fract ((T - S.alpha d.1) / S.Delta)| ≤ 1 := by
    rw [abs_of_nonneg h0]
    linarith
  simpa using mul_le_mul_of_nonneg_left hf (S.wO_nonneg d)

lemma summable_one_sub_fract (T : ℝ) :
    Summable (fun d : RedIdx S =>
      S.wO d.1 * (1 - Int.fract ((T - S.alpha d.1) / S.Delta))) := by
  have h := S.summable_w.sub (S.summable_w_fract T)
  refine h.congr (fun d => ?_)
  ring

lemma I_eq_zero_offBoundary {T : ℝ} (hT : S.alphaMin + S.Delta < T)
    (hbd : T ∉ S.boundarySet) (d : RedIdx S) : S.I d T = 0 := by
  unfold I
  have hlt : S.eta d.1 (S.mIndex d T) < T :=
    (S.eta_lt_iff_k_le_mIndex hT hbd d (S.mIndex d T)).mpr le_rfl
  simp [hlt]

theorem asymptotic_offBoundary :
    ∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 → T ∉ S.boundarySet →
      |S.PhiOne T - (S.aEta * T + S.Bper T)| ≤ C * Real.exp (-2 * T) := by
  classical
  refine ⟨2 * Z6 * S.Ctail * S.W, max 1 (S.alphaMin + S.Delta + 1), ?_, ?_⟩
  · have hZ := Z6_pos
    have hC := S.Ctail_nonneg
    have hW := S.W_pos
    positivity
  intro T hTge hbd
  have hT : S.alphaMin + S.Delta < T := by
    have := le_max_right (1 : ℝ) (S.alphaMin + S.Delta + 1); linarith
  have hTpos : 0 < T := by
    have := le_max_left (1 : ℝ) (S.alphaMin + S.Delta + 1); linarith
  let X : RedIdx S → ℝ := fun d => ((T - S.alpha d.1) / S.Delta) * S.wO d.1
  let F : RedIdx S → ℝ := fun d =>
    S.wO d.1 * (1 - Int.fract ((T - S.alpha d.1) / S.Delta))
  let Ed : RedIdx S → ℝ := fun d => ∑' k : ℕ, (S.Wk d.1 k - S.wO d.1)
  let Tl : RedIdx S → ℝ := fun d =>
    ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)
  have hX : Summable X := S.summable_xw T
  have hF : Summable F := S.summable_one_sub_fract T
  have hE : Summable Ed := S.summable_E_slices
  have hTail : Summable Tl := S.summable_tail T
  have hSsum : S.Ssum T = ∑' d : RedIdx S, (((X d + F d) + Ed d) - Tl d) := by
    unfold Ssum
    apply tsum_congr
    intro d
    exact S.series_eq_offBoundary hT hbd d
  have hsplit : (∑' d : RedIdx S, (((X d + F d) + Ed d) - Tl d))
      = (((∑' d : RedIdx S, X d) + (∑' d : RedIdx S, F d))
          + (∑' d : RedIdx S, Ed d)) - (∑' d : RedIdx S, Tl d) := by
    have h1 : Summable (fun d : RedIdx S => (X d + F d) + Ed d) :=
      (hX.add hF).add hE
    calc (∑' d : RedIdx S, (((X d + F d) + Ed d) - Tl d))
        = (∑' d : RedIdx S, ((X d + F d) + Ed d)) - (∑' d : RedIdx S, Tl d) := by
          rw [Summable.tsum_sub h1 hTail]
      _ = ((∑' d : RedIdx S, (X d + F d)) + (∑' d : RedIdx S, Ed d))
            - (∑' d : RedIdx S, Tl d) := by
          rw [Summable.tsum_add (hX.add hF) hE]
      _ = (((∑' d : RedIdx S, X d) + (∑' d : RedIdx S, F d))
            + (∑' d : RedIdx S, Ed d)) - (∑' d : RedIdx S, Tl d) := by
          rw [Summable.tsum_add hX hF]
  have hXsum : (∑' d : RedIdx S, X d)
      = (T / S.Delta) * S.W - (1 / S.Delta) * S.A1 := by
    have h1 : Summable (fun d : RedIdx S => (T / S.Delta) * S.wO d.1) :=
      S.summable_w.mul_left (T / S.Delta)
    have h2 : Summable (fun d : RedIdx S => (1 / S.Delta) * (S.wO d.1 * S.alpha d.1)) :=
      S.summable_w_alpha.mul_left (1 / S.Delta)
    have hpt : X = fun d : RedIdx S =>
        (T / S.Delta) * S.wO d.1 - (1 / S.Delta) * (S.wO d.1 * S.alpha d.1) := by
      funext d; dsimp [X]; ring
    rw [hpt, Summable.tsum_sub h1 h2, tsum_mul_left, tsum_mul_left]
    rfl
  have hFsum : (∑' d : RedIdx S, F d)
      = S.W - ∑' d : RedIdx S, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta) := by
    have hpt : F = fun d : RedIdx S =>
        S.wO d.1 - S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta) := by
      funext d; dsimp [F]; ring
    rw [hpt, Summable.tsum_sub S.summable_w (S.summable_w_fract T)]
    rfl
  have hEsum : (∑' d : RedIdx S, Ed d) = S.E := rfl
  have hTlsum : (∑' d : RedIdx S, Tl d) = ∑' d : RedIdx S,
      ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1) := rfl
  have hPhi := S.PhiOne_eq_sum T hTpos
  have hdiff : S.PhiOne T - (S.aEta * T + S.Bper T)
      = -(2 * Z6) * (∑' d : RedIdx S,
          ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)) := by
    rw [hPhi]
    unfold aEta Bper
    rw [hSsum, hsplit, hXsum, hFsum, hEsum, hTlsum]
    ring
  rw [hdiff, abs_mul]
  have h2Z : 0 ≤ 2 * Z6 := by
    have := Z6_pos
    positivity
  have habs : |-(2 * Z6)| = 2 * Z6 := by
    rw [abs_neg, abs_of_nonneg h2Z]
  rw [habs]
  have hbound := S.tail_tsum_abs_bound hT
  calc (2 * Z6) * |(∑' d : RedIdx S,
        ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1))|
      ≤ (2 * Z6) * (S.Ctail * Real.exp (-2 * T) * S.W) :=
        mul_le_mul_of_nonneg_left hbound h2Z
    _ = (2 * Z6 * S.Ctail * S.W) * Real.exp (-2 * T) := by ring


/-! ### Periodicity and mean of `Bper` -/

lemma fract_intervalIntegral_zero_one :
    ∫ x in (0:ℝ)..1, Int.fract x = (1 / 2 : ℝ) := by
  have hcongr : ∫ x in (0:ℝ)..1, Int.fract x = ∫ x in (0:ℝ)..1, x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hfl : Int.floor x = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hx.1, hx.2]
    have h := Int.self_sub_floor x
    rw [hfl] at h
    push_cast at h
    linarith
  rw [hcongr]
  simp

lemma periodic_fract : Function.Periodic (fun x : ℝ => Int.fract x) 1 := by
  intro x
  simpa using Int.fract_add_intCast x (1 : ℤ)

lemma integral_fract_shift (a Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ x in (0:ℝ)..Δ, Int.fract ((x - a) / Δ) = Δ / 2 := by
  have hΔne : Δ ≠ 0 := ne_of_gt hΔ
  have hrew : (fun x : ℝ => Int.fract ((x - a) / Δ)) =
      (fun x : ℝ => Int.fract (x / Δ - a / Δ)) := by
    funext x; congr 1; field_simp [hΔne]
  rw [hrew, intervalIntegral.integral_comp_div_sub (f := fun x : ℝ => Int.fract x) hΔne (a / Δ)]
  simp only [zero_div, div_self hΔne, smul_eq_mul]
  have hper := periodic_fract.intervalIntegral_add_eq (t := (0:ℝ) / Δ - a / Δ) (s := 0)
  have hlow : (0:ℝ) / Δ - a / Δ = -(a / Δ) := by ring
  have hlow' : (0:ℝ) - a / Δ = -(a / Δ) := by ring
  have hup : (1:ℝ) - a / Δ = (0:ℝ) / Δ - a / Δ + 1 := by ring
  rw [hlow] at hper
  rw [hlow']
  rw [show (1:ℝ) - a / Δ = -(a / Δ) + 1 by ring]
  rw [hper]
  simp [fract_intervalIntegral_zero_one]
  ring

noncomputable def Ffract (d : RedIdx S) (x : ℝ) : ℝ :=
  S.wO d.1 * Int.fract ((x - S.alpha d.1) / S.Delta)

lemma measurable_fract_shift (a Δ : ℝ) :
    Measurable (fun x : ℝ => Int.fract ((x - a) / Δ)) := by
  apply measurable_fract.comp
  fun_prop

lemma integrable_Ffract (d : RedIdx S) :
    Integrable (Ffract S d) (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := by
  refine Integrable.of_bound ?_ (S.wO d.1) ?_
  · exact (measurable_const.mul
      (measurable_fract_shift (S.alpha d.1) S.Delta)).aestronglyMeasurable
  · filter_upwards with x
    unfold Ffract
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.wO_nonneg d)]
    have hf0 := Int.fract_nonneg ((x - S.alpha d.1) / S.Delta)
    have hf1 := Int.fract_lt_one ((x - S.alpha d.1) / S.Delta)
    rw [abs_of_nonneg hf0]
    nlinarith [S.wO_nonneg d]

lemma integral_Ffract (d : RedIdx S) :
    ∫ x, Ffract S d x ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      = S.wO d.1 * (S.Delta / 2) := by
  unfold Ffract
  rw [MeasureTheory.integral_const_mul]
  rw [← intervalIntegral.integral_of_le S.Delta_pos.le]
  rw [integral_fract_shift (S.alpha d.1) S.Delta S.Delta_pos]

lemma integral_norm_Ffract_le (d : RedIdx S) :
    ∫ x, ‖Ffract S d x‖ ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      ≤ S.wO d.1 * S.Delta := by
  have hInt : Integrable (fun _ : ℝ => S.wO d.1)
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := integrable_const _
  have hle : (fun x => ‖Ffract S d x‖) ≤ᵐ[volume.restrict (Set.Ioc (0:ℝ) S.Delta)]
      fun _ => S.wO d.1 := by
    filter_upwards with x
    unfold Ffract
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.wO_nonneg d)]
    have hf0 := Int.fract_nonneg ((x - S.alpha d.1) / S.Delta)
    have hf1 := Int.fract_lt_one ((x - S.alpha d.1) / S.Delta)
    rw [abs_of_nonneg hf0]
    nlinarith [S.wO_nonneg d]
  calc ∫ x, ‖Ffract S d x‖ ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      ≤ ∫ _x, S.wO d.1 ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta)) :=
        MeasureTheory.integral_mono_ae (integrable_Ffract S d).norm hInt hle
    _ = S.wO d.1 * S.Delta := by
        rw [MeasureTheory.integral_const]
        have hvol : (volume.restrict (Set.Ioc (0:ℝ) S.Delta)).real Set.univ = S.Delta := by
          rw [MeasureTheory.Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
          simp [S.Delta_pos.le]
        rw [hvol]
        simp
        ring

lemma summable_integral_norm_Ffract :
    Summable (fun d : RedIdx S =>
      ∫ x, ‖Ffract S d x‖ ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))) := by
  have hbase : Summable (fun d : RedIdx S => S.wO d.1 * S.Delta) :=
    S.summable_w.mul_right S.Delta
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hbase
  · exact MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
  · exact integral_norm_Ffract_le S d

lemma integral_tsum_fract :
    (∑' d : RedIdx S, S.wO d.1 * (S.Delta / 2)) =
      ∫ x, (∑' d : RedIdx S, Ffract S d x)
        ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := by
  have h := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun d : RedIdx S => Ffract S d)
    (fun d => integrable_Ffract S d) (summable_integral_norm_Ffract S)
  rw [← h]
  apply tsum_congr
  intro d
  exact (integral_Ffract S d).symm

lemma tsum_weight_half :
    (∑' d : RedIdx S, S.wO d.1 * (S.Delta / 2)) = (S.Delta / 2) * S.W := by
  rw [tsum_mul_right]
  rw [show (∑' d : RedIdx S, S.wO d.1) = S.W from rfl]
  ring

lemma integrable_tsum_fract :
    Integrable (fun x : ℝ => ∑' d : RedIdx S, Ffract S d x)
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := by
  refine Integrable.of_bound ?_ S.W ?_
  · apply MeasureTheory.AEStronglyMeasurable.tsum
    intro d
    exact (integrable_Ffract S d).1
  · filter_upwards with x
    have hnorm : ∀ d : RedIdx S, ‖Ffract S d x‖ ≤ S.wO d.1 := by
      intro d
      unfold Ffract
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.wO_nonneg d)]
      have hf0 := Int.fract_nonneg ((x - S.alpha d.1) / S.Delta)
      have hf1 := Int.fract_lt_one ((x - S.alpha d.1) / S.Delta)
      rw [abs_of_nonneg hf0]
      nlinarith [S.wO_nonneg d]
    have hsumm : Summable (fun d : RedIdx S => ‖Ffract S d x‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hnorm S.summable_w
    calc ‖∑' d : RedIdx S, Ffract S d x‖
        ≤ ∑' d : RedIdx S, ‖Ffract S d x‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' d : RedIdx S, S.wO d.1 :=
          Summable.tsum_le_tsum hnorm hsumm S.summable_w
      _ = S.W := rfl

lemma integral_G :
    ∫ x, (∑' d : RedIdx S, Ffract S d x)
        ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta)) = (S.Delta / 2) * S.W := by
  rw [← integral_tsum_fract S, tsum_weight_half S]

lemma Bper_eq_const_sub (x : ℝ) :
    S.Bper x = (Z6 + 2 * Z6 * (S.W - S.A1 / S.Delta + S.E)) -
      (2 * Z6) * (∑' d : RedIdx S, Ffract S d x) := by
  unfold Bper Ffract
  ring

lemma integral_Bper :
    ∫ x, S.Bper x ∂(volume.restrict (Set.Ioc (0:ℝ) S.Delta))
      = (Z6 + 2 * Z6 * (S.W - S.A1 / S.Delta + S.E)) * S.Delta -
        (2 * Z6) * ((S.Delta / 2) * S.W) := by
  have hconst : Integrable (fun _ : ℝ => (Z6 + 2 * Z6 * (S.W - S.A1 / S.Delta + S.E)))
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) := integrable_const _
  have hmul : Integrable (fun x : ℝ => (2 * Z6) * (∑' d : RedIdx S, Ffract S d x))
      (volume.restrict (Set.Ioc (0:ℝ) S.Delta)) :=
    (integrable_tsum_fract S).const_mul (2 * Z6)
  have hcongr : (fun x : ℝ => S.Bper x) = fun x =>
      (Z6 + 2 * Z6 * (S.W - S.A1 / S.Delta + S.E)) -
      (2 * Z6) * (∑' d : RedIdx S, Ffract S d x) := by
    funext x; exact S.Bper_eq_const_sub x
  rw [hcongr]
  rw [MeasureTheory.integral_sub hconst hmul]
  rw [MeasureTheory.integral_const_mul, integral_G S]
  rw [MeasureTheory.integral_const]
  have hvol : (volume.restrict (Set.Ioc (0:ℝ) S.Delta)).real Set.univ = S.Delta := by
    rw [MeasureTheory.Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp [S.Delta_pos.le]
  rw [hvol]
  simp
  ring

theorem Bper_mean :
    (1 / S.Delta) * ∫ x in (0:ℝ)..S.Delta, S.Bper x
      = Z6 + 2 * Z6 * (S.W / 2 - S.A1 / S.Delta + S.E) := by
  rw [intervalIntegral.integral_of_le S.Delta_pos.le]
  rw [S.integral_Bper]
  field_simp [ne_of_gt S.Delta_pos]
  ring

theorem Bper_add_Delta (T : ℝ) : S.Bper (T + S.Delta) = S.Bper T := by
  unfold Bper
  congr 3
  apply tsum_congr
  intro d
  congr 1
  have hΔ : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
  have harg : (T + S.Delta - S.alpha d.1) / S.Delta
      = (T - S.alpha d.1) / S.Delta + 1 := by
    field_simp [hΔ]
    ring
  rw [harg]
  simpa using Int.fract_add_intCast ((T - S.alpha d.1) / S.Delta) 1


theorem aEta_eq_paper :
    S.aEta = 2 * Z6 / S.Delta * S.W ∧
    S.W = ((S.r - S.r') / (2 * S.r)) ^ 3 *
      (∑' d : RedIdx S, ((S.mO d.1)⁻¹) ^ 3) := by
  constructor
  · unfold aEta; ring
  · have hW : S.W = ∑' d : RedIdx S,
        ((S.r - S.r') / (2 * S.r)) ^ 3 * ((S.mO d.1)⁻¹) ^ 3 := by
      apply tsum_congr
      intro d
      unfold wO
      have hm := S.reduced_mO_pos d.2
      field_simp [ne_of_gt hm, ne_of_gt S.r_pos]
    rw [hW, tsum_mul_left]

lemma I_eq_one_imp {T : ℝ} (hT : S.alphaMin + S.Delta < T) (d : RedIdx S)
    (hI : S.I d T = 1) :
    (Int.fract ((T - S.alpha d.1) / S.Delta) ≤
        (S.Lam / (2 * S.Delta)) * S.epow (S.mIndex d T)) ∧
    (0 ≤ S.lam d.1 → T = S.grid d (S.mIndex d T)) := by
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hΔ := S.Delta_pos
  have hxpos : 0 < x := by
    rw [hxdef]
    apply div_pos _ hΔ
    have := (S.alpha_bounds d.2).2
    linarith
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor x : ℝ) := by
    rw [show x = (T - S.alpha d.1) / S.Delta from hxdef]
    exact S.mIndex_cast_eq_floor hT d
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx : x = (Int.floor x : ℝ) + Int.fract x := by
    linarith [Int.floor_add_fract x]
  have hgrid_le_T : S.grid d (S.mIndex d T) ≤ T := by
    unfold grid
    have hfloor_le : (Int.floor x : ℝ) ≤ x := Int.floor_le x
    have hle : ((S.mIndex d T : ℕ) : ℝ) ≤ x := by rw [hmcast]; exact hfloor_le
    have hxT : x * S.Delta = T - S.alpha d.1 := by
      rw [hxdef]; field_simp [ne_of_gt hΔ]
    nlinarith [mul_le_mul_of_nonneg_right hle hΔ.le, hxT]
  have hT_grid_eq : T - S.grid d (S.mIndex d T) = S.Delta * Int.fract x := by
    unfold grid
    have hxT : x * S.Delta = T - S.alpha d.1 := by
      rw [hxdef]; field_simp [ne_of_gt hΔ]
    have hval : ((S.mIndex d T : ℕ) : ℝ) = x - Int.fract x := by
      rw [hmcast]; linarith [Int.floor_add_fract x]
    rw [hval]
    nlinarith [hxT]
  have hIge : T ≤ S.eta d.1 (S.mIndex d T) := by
    unfold I at hI
    by_contra hlt
    push_neg at hlt
    rw [if_pos hlt] at hI
    norm_num at hI
  have hbeta_ge : T - S.grid d (S.mIndex d T) ≤
      (1 / 2) * Real.log (1 - S.lam d.1 * S.epow (S.mIndex d T)) := by
    have heta : S.eta d.1 (S.mIndex d T) = S.grid d (S.mIndex d T) +
        (1 / 2) * Real.log (1 - S.lam d.1 * S.epow (S.mIndex d T)) := by
      unfold eta grid; ring
    linarith
  have hbeta_le : (1 / 2) * Real.log (1 - S.lam d.1 * S.epow (S.mIndex d T))
      ≤ (S.Lam / 2) * S.epow (S.mIndex d T) := by
    by_cases hlam : 0 ≤ S.lam d.1
    · have hlog : Real.log (1 - S.lam d.1 * S.epow (S.mIndex d T)) ≤ 0 := by
        apply Real.log_nonpos
        · have := S.one_sub_lam_epow_pos d.2 (S.mIndex d T)
          linarith
        · have hep := S.epow_pos (S.mIndex d T)
          have := mul_nonneg hlam hep.le
          linarith
      have hep := S.epow_pos (S.mIndex d T)
      have hL := S.Lam_nonneg
      nlinarith
    · push_neg at hlam
      have hep := S.epow_pos (S.mIndex d T)
      have hpos : 0 < 1 - S.lam d.1 * S.epow (S.mIndex d T) :=
          S.one_sub_lam_epow_pos d.2 (S.mIndex d T)
      have hlog_le : Real.log (1 - S.lam d.1 * S.epow (S.mIndex d T))
          ≤ (1 - S.lam d.1 * S.epow (S.mIndex d T)) - 1 := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith
      have hlam_abs := S.lam_abs_le d.2
      have hlam_le : -S.lam d.1 ≤ S.Lam := by
        rw [abs_of_neg hlam] at hlam_abs
        exact hlam_abs
      have hstep : (1 / 2) * (-S.lam d.1 * S.epow (S.mIndex d T))
          ≤ (S.Lam / 2) * S.epow (S.mIndex d T) := by
        have := mul_le_mul_of_nonneg_right hlam_le hep.le
        nlinarith
      nlinarith [hlog_le, hstep]
  have hfrac : S.Delta * Int.fract x
      ≤ S.Delta * ((S.Lam / (2 * S.Delta)) * S.epow (S.mIndex d T)) := by
    have h1 : S.Delta * Int.fract x ≤ (S.Lam / 2) * S.epow (S.mIndex d T) := by
      rw [← hT_grid_eq]; linarith [hbeta_ge, hbeta_le]
    have h2 : S.Delta * ((S.Lam / (2 * S.Delta)) * S.epow (S.mIndex d T))
        = (S.Lam / 2) * S.epow (S.mIndex d T) := by
      field_simp [ne_of_gt hΔ]
    linarith
  have hfrac_le : Int.fract x ≤
      (S.Lam / (2 * S.Delta)) * S.epow (S.mIndex d T) :=
    le_of_mul_le_mul_left hfrac hΔ
  refine ⟨?_, ?_⟩
  · simpa [hxdef] using hfrac_le
  · intro hlam
    have hlog_nonpos : (1 / 2) * Real.log (1 - S.lam d.1 * S.epow (S.mIndex d T)) ≤ 0 := by
      have hpos := S.one_sub_lam_epow_pos d.2 (S.mIndex d T)
      have hep := S.epow_pos (S.mIndex d T)
      have hle1 : 1 - S.lam d.1 * S.epow (S.mIndex d T) ≤ 1 := by
        have := mul_nonneg hlam hep.le
        linarith
      have := Real.log_nonpos hpos.le hle1
      nlinarith
    have hdiff_nonneg : 0 ≤ T - S.grid d (S.mIndex d T) := sub_nonneg.mpr hgrid_le_T
    have hdiff_zero : T - S.grid d (S.mIndex d T) = 0 := by
      linarith [hbeta_ge, hlog_nonpos, hdiff_nonneg]
    exact sub_eq_zero.mp hdiff_zero


noncomputable def beta (d : Pt) (k : ℕ) : ℝ :=
  (1 / 2) * Real.log (1 - S.lam d * S.epow k)

noncomputable def Cbeta2 : ℝ := S.Lam / (2 * S.cLam)

lemma Cbeta2_nonneg : 0 ≤ S.Cbeta2 := by
  have hL := S.Lam_nonneg
  have hc := S.cLam_pos
  unfold Cbeta2
  positivity

lemma abs_beta_le {d : Pt} (hd : S.Reduced d) (k : ℕ) :
    |S.beta d k| ≤ S.Cbeta2 * S.epow k := by
  have hep := S.epow_pos k
  have heple := S.epow_le_one k
  have hc := S.cLam_pos
  have hcle := S.cLam_le_one
  have hlamlt := S.lam_lt_one hd
  have hLam := S.Lam_nonneg
  unfold beta
  by_cases hlam : 0 ≤ S.lam d
  · set x : ℝ := S.lam d * S.epow k with hxdef
    have hx0 : 0 ≤ x := mul_nonneg hlam hep.le
    have hx1 : x < 1 := by
      have : x ≤ S.lam d := by
        rw [hxdef]
        exact mul_le_of_le_one_right hlam heple
      linarith
    have hpos : 0 < 1 - x := by linarith
    have hge : S.cLam ≤ 1 - x := by
      rw [hxdef]
      have := S.cLam_le_one_sub hd k
      exact this
    have hlog_le : Real.log (1 / (1 - x)) ≤ x / (1 - x) := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
      have hEq : (1 / (1 - x)) - 1 = x / (1 - x) := by
        field_simp [ne_of_gt hpos]
        ring
      rwa [hEq] at h
    have hloginv : Real.log (1 / (1 - x)) = -Real.log (1 - x) := by
      rw [Real.log_div one_ne_zero (ne_of_gt hpos), Real.log_one]
      ring
    have hnl : -Real.log (1 - x) ≤ x / S.cLam := by
      rw [← hloginv]
      calc Real.log (1 / (1 - x)) ≤ x / (1 - x) := hlog_le
        _ ≤ x / S.cLam := by
          apply div_le_div_of_nonneg_left hx0 hc hge
    have hlog_nonpos : Real.log (1 - x) ≤ 0 :=
      Real.log_nonpos hpos.le (by linarith)
    rw [abs_of_nonpos (by nlinarith [hlog_nonpos] : (1 / 2) * Real.log (1 - x) ≤ 0)]
    have h1 : -((1 / 2) * Real.log (1 - x)) = (1 / 2) * (-Real.log (1 - x)) := by ring
    rw [h1]
    have hxeq : x = S.lam d * S.epow k := rfl
    have hstep : (1 / 2) * (x / S.cLam) = S.lam d * S.epow k / (2 * S.cLam) := by
      rw [hxeq]; field_simp [ne_of_gt hc]
    have hle1 : (1 / 2) * (-Real.log (1 - x)) ≤ (1 / 2) * (x / S.cLam) := by
      nlinarith
    have hlamle : S.lam d ≤ S.Lam := by
      have := S.lam_abs_le hd
      rw [abs_of_nonneg hlam] at this
      exact this
    have hle2 : S.lam d * S.epow k / (2 * S.cLam) ≤ S.Cbeta2 * S.epow k := by
      unfold Cbeta2
      have hcoef : S.lam d / (2 * S.cLam) ≤ S.Lam / (2 * S.cLam) := by
        apply div_le_div_of_nonneg_right hlamle (by positivity)
      have hstep := mul_le_mul_of_nonneg_right hcoef hep.le
      calc S.lam d * S.epow k / (2 * S.cLam)
          = (S.lam d / (2 * S.cLam)) * S.epow k := by ring
        _ ≤ (S.Lam / (2 * S.cLam)) * S.epow k := hstep
    linarith [hstep, hle1, hle2]
  · push_neg at hlam
    set x : ℝ := -S.lam d * S.epow k with hxdef
    have hx0 : 0 ≤ x := by
      rw [hxdef]
      have : 0 < -S.lam d := by linarith
      positivity
    have hpos : 0 < 1 + x := by linarith
    have hlog_le : Real.log (1 + x) ≤ x := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hnonneg : 0 ≤ (1 / 2) * Real.log (1 - S.lam d * S.epow k) := by
      have : 1 - S.lam d * S.epow k = 1 + x := by rw [hxdef]; ring
      rw [this]
      have := Real.log_nonneg (by linarith : 1 ≤ 1 + x)
      nlinarith
    rw [abs_of_nonneg hnonneg]
    have hrew : 1 - S.lam d * S.epow k = 1 + x := by rw [hxdef]; ring
    rw [hrew]
    have hle1 : (1 / 2) * Real.log (1 + x) ≤ (1 / 2) * x := by linarith
    have hxeq : x = -S.lam d * S.epow k := rfl
    have hlamle : -S.lam d ≤ S.Lam := by
      have := S.lam_abs_le hd
      rw [abs_of_neg hlam] at this
      exact this
    have hle2 : (1 / 2) * x ≤ S.Cbeta2 * S.epow k := by
      rw [hxeq]
      have h1 : (1 / 2) * (-S.lam d * S.epow k) = (-S.lam d) * S.epow k / 2 := by ring
      rw [h1]
      unfold Cbeta2
      have hden : 0 < 2 * S.cLam := by positivity
      have h2 : (-S.lam d) * S.epow k / 2 ≤ S.Lam * S.epow k / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hlamle hep.le
      calc (-S.lam d) * S.epow k / 2 ≤ S.Lam * S.epow k / 2 := h2
        _ ≤ S.Lam / (2 * S.cLam) * S.epow k := by
            have hc1 : (1:ℝ) ≤ 1 / S.cLam := by
              rw [le_div_iff₀ hc]; linarith
            have : S.Lam * S.epow k / 2 = (S.Lam / 2) * S.epow k := by ring
            rw [this]
            have hcoef : S.Lam / 2 ≤ S.Lam / (2 * S.cLam) := by
              have : S.Lam / 2 * 1 ≤ S.Lam / 2 * (1 / S.cLam) :=
                mul_le_mul_of_nonneg_left hc1 (by positivity)
              calc S.Lam / 2 = S.Lam / 2 * 1 := by ring
                _ ≤ S.Lam / 2 * (1 / S.cLam) := this
                _ = S.Lam / (2 * S.cLam) := by field_simp [ne_of_gt hc]
            exact mul_le_mul_of_nonneg_right hcoef hep.le
    linarith [hle1, hle2]

lemma epow_anti {k m : ℕ} (hkm : k ≤ m) : S.epow m ≤ S.epow k := by
  rw [S.epow_eq_geom, S.epow_eq_geom]
  have hq0 : 0 ≤ (S.eps ^ 2)⁻¹ := by positivity
  have hq1 : (S.eps ^ 2)⁻¹ ≤ 1 := by
    have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
    linarith [inv_lt_one_of_one_lt₀ h2]
  exact pow_le_pow_of_le_one hq0 hq1 hkm

noncomputable def Mbeta : ℕ :=
  Classical.choose (exists_pow_lt_of_lt_one
    (x := S.Delta / (S.Cbeta2 + 1))
    (by have hC := S.Cbeta2_nonneg; have hΔ := S.Delta_pos; positivity)
    (by
      have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
      exact inv_lt_one_of_one_lt₀ h2))

lemma Mbeta_spec : S.Cbeta2 * ((S.eps ^ 2)⁻¹) ^ S.Mbeta < S.Delta := by
  have hC := S.Cbeta2_nonneg
  have hΔ := S.Delta_pos
  have hxpos : 0 < S.Delta / (S.Cbeta2 + 1) := by positivity
  have hpow : ((S.eps ^ 2)⁻¹) ^ S.Mbeta < S.Delta / (S.Cbeta2 + 1) :=
    Classical.choose_spec (exists_pow_lt_of_lt_one
      (x := S.Delta / (S.Cbeta2 + 1)) hxpos
      (by
        have h2 : (1 : ℝ) < S.eps ^ 2 := by nlinarith [S.eps_gt_one, S.eps_pos]
        exact inv_lt_one_of_one_lt₀ h2))
  have h1 : S.Cbeta2 * ((S.eps ^ 2)⁻¹) ^ S.Mbeta ≤
      S.Cbeta2 * (S.Delta / (S.Cbeta2 + 1)) :=
    mul_le_mul_of_nonneg_left hpow.le hC
  have h2 : S.Cbeta2 * (S.Delta / (S.Cbeta2 + 1)) < S.Delta := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt h1 h2

noncomputable def Kbeta : ℕ := (Int.ceil (S.Cbeta2 / S.Delta)).toNat + 3

noncomputable def Lbeta : ℕ := S.Mbeta + S.Kbeta

noncomputable def Tlarge : ℝ :=
  S.alphaMin + S.Delta + S.Delta * (S.Lbeta : ℝ)

lemma Lbeta_ge_Mbeta_add_two : S.Mbeta + 2 ≤ S.Lbeta := by
  unfold Lbeta Kbeta
  omega

lemma Cbeta2_lt_Delta_mul_Kbeta : S.Cbeta2 < S.Delta * (S.Kbeta : ℝ) := by
  unfold Kbeta
  have hΔ := S.Delta_pos
  have hC := S.Cbeta2_nonneg
  have hceil : S.Cbeta2 / S.Delta ≤ (Int.ceil (S.Cbeta2 / S.Delta) : ℝ) := Int.le_ceil _
  have hnonneg_ceil : 0 ≤ (Int.ceil (S.Cbeta2 / S.Delta) : ℝ) := by
    have : 0 ≤ S.Cbeta2 / S.Delta := by positivity
    exact le_trans this hceil
  have hcast : (((Int.ceil (S.Cbeta2 / S.Delta)).toNat : ℕ) : ℝ) =
      (Int.ceil (S.Cbeta2 / S.Delta) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hnonneg_ceil)
  have hstep : S.Cbeta2 / S.Delta ≤ ((Int.ceil (S.Cbeta2 / S.Delta)).toNat : ℝ) := by
    rw [hcast]; exact hceil
  have := mul_le_mul_of_nonneg_right hstep hΔ.le
  rw [div_mul_cancel₀ _ (ne_of_gt hΔ)] at this
  push_cast
  nlinarith [S.Delta_pos]


lemma Tlarge_gt_alphaMin : S.alphaMin + S.Delta < S.Tlarge := by
  unfold Tlarge
  have hΔ := S.Delta_pos
  have hLpos : 0 < (S.Lbeta : ℝ) := by
    have : 0 < S.Lbeta := by unfold Lbeta Kbeta; omega
    exact_mod_cast this
  have := mul_pos hΔ hLpos
  linarith

lemma Lbeta_le_mIndex {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S) :
    S.Lbeta ≤ S.mIndex d T := by
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hΔ := S.Delta_pos
  have hα := (S.alpha_bounds d.2).2
  have hx : (S.Lbeta : ℝ) ≤ (T - S.alpha d.1) / S.Delta := by
    rw [le_div_iff₀ hΔ]
    unfold Tlarge at hT
    nlinarith [hT, hα]
  have hfl : (S.Lbeta : ℤ) ≤ Int.floor ((T - S.alpha d.1) / S.Delta) :=
    (Int.le_floor).mpr (by exact_mod_cast hx)
  unfold mIndex
  have hnonneg : 0 ≤ Int.floor ((T - S.alpha d.1) / S.Delta) := by omega
  have hcast : ((Int.floor ((T - S.alpha d.1) / S.Delta)).toNat : ℤ) =
      Int.floor ((T - S.alpha d.1) / S.Delta) := Int.toNat_of_nonneg hnonneg
  omega

lemma Mbeta_add_two_le_mIndex {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S) :
    S.Mbeta + 2 ≤ S.mIndex d T :=
  le_trans S.Lbeta_ge_Mbeta_add_two (S.Lbeta_le_mIndex hT d)

lemma grid_mIndex_le_T {T : ℝ} (hT : S.alphaMin + S.Delta < T) (d : RedIdx S) :
    S.grid d (S.mIndex d T) ≤ T := by
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hΔ := S.Delta_pos
  have hxpos : 0 < x := by
    rw [hxdef]
    apply div_pos _ hΔ
    have := (S.alpha_bounds d.2).2
    linarith
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor x : ℝ) := by
    rw [show x = (T - S.alpha d.1) / S.Delta from hxdef]
    exact S.mIndex_cast_eq_floor hT d
  have hfloor_le : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hle : ((S.mIndex d T : ℕ) : ℝ) ≤ x := by rw [hmcast]; exact hfloor_le
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  unfold grid
  nlinarith [mul_le_mul_of_nonneg_right hle hΔ.le, hxT]

lemma T_sub_grid_mIndex {T : ℝ} (hT : S.alphaMin + S.Delta < T) (d : RedIdx S) :
    T - S.grid d (S.mIndex d T) =
      S.Delta * Int.fract ((T - S.alpha d.1) / S.Delta) := by
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hΔ := S.Delta_pos
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor x : ℝ) := by
    rw [show x = (T - S.alpha d.1) / S.Delta from hxdef]
    exact S.mIndex_cast_eq_floor hT d
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  have hfl : (Int.floor x : ℝ) + Int.fract x = x := Int.floor_add_fract x
  unfold grid
  have hval : ((S.mIndex d T : ℕ) : ℝ) = x - Int.fract x := by
    rw [hmcast]; linarith
  rw [hval]
  nlinarith [hxT]

lemma beta_nonneg_of_lam_nonpos {d : RedIdx S} (hlam : S.lam d.1 ≤ 0) (k : ℕ) :
    0 ≤ S.beta d.1 k := by
  unfold beta
  have hd := d.2
  have hep := S.epow_pos k
  have hpos : 0 < 1 - S.lam d.1 * S.epow k := S.one_sub_lam_epow_pos hd k
  have hge : 1 ≤ 1 - S.lam d.1 * S.epow k := by
    have := mul_nonpos_of_nonpos_of_nonneg hlam hep.le
    linarith
  have := Real.log_nonneg hge
  nlinarith

lemma beta_neg_of_lam_pos {d : RedIdx S} (hlam : 0 < S.lam d.1) (k : ℕ) :
    S.beta d.1 k < 0 := by
  unfold beta
  have hd := d.2
  have hep := S.epow_pos k
  have hlt1 := S.lam_lt_one hd
  have hx0 : 0 < S.lam d.1 * S.epow k := mul_pos hlam hep
  have hx1 : S.lam d.1 * S.epow k < 1 := by
    have := mul_le_of_le_one_right hlam.le (S.epow_le_one k)
    linarith
  have hlog : Real.log (1 - S.lam d.1 * S.epow k) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma eta_lt_of_lam_nonpos_le_pred {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S)
    (hlam : S.lam d.1 ≤ 0) {k : ℕ} (hk : k ≤ S.mIndex d T - 1) : S.eta d.1 k < T := by
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hm := S.Mbeta_add_two_le_mIndex hT d
  have hΔ := S.Delta_pos
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor ((T - S.alpha d.1) / S.Delta) : ℝ) :=
    S.mIndex_cast_eq_floor hbase d
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hxeq : x = (S.mIndex d T : ℝ) + Int.fract x := by
    rw [hmcast]; linarith [Int.floor_add_fract x]
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  have hgrid_le : S.grid d k ≤ T - S.Delta := by
    unfold grid
    have hkR : (k : ℝ) ≤ (S.mIndex d T : ℝ) - 1 := by
      have hkNat : k + 1 ≤ S.mIndex d T := by omega
      have hk' : (k : ℝ) + 1 ≤ (S.mIndex d T : ℝ) := by
        exact_mod_cast hkNat
      linarith
    have hgrid_le' : S.alpha d.1 + (k : ℝ) * S.Delta
        ≤ S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta - S.Delta := by
      nlinarith [mul_le_mul_of_nonneg_right hkR hΔ.le]
    have hgrid_m : S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta
        = T - S.Delta * Int.fract x := by
      nlinarith [hxeq, hxT]
    have hfr : 0 ≤ Int.fract x := Int.fract_nonneg x
    nlinarith [hgrid_le', hgrid_m, hfr]
  have hβ_le : S.beta d.1 k ≤ S.Cbeta2 := by
    have h1 := S.abs_beta_le d.2 k
    have h2 : S.beta d.1 k ≤ |S.beta d.1 k| := le_abs_self _
    have h3 : S.epow k ≤ 1 := S.epow_le_one k
    have h4 : S.Cbeta2 * S.epow k ≤ S.Cbeta2 := by
      simpa using mul_le_mul_of_nonneg_left h3 S.Cbeta2_nonneg
    linarith
  have heta : S.eta d.1 k = S.grid d k + S.beta d.1 k := by
    unfold eta grid beta; ring
  by_cases hkM : k < S.Mbeta
  · -- small k: the grid gap alone beats the uniform β bound
    have hmL := S.Lbeta_le_mIndex hT d
    have hgap : S.Cbeta2 < T - S.grid d k := by
      have hk_le_m : k ≤ S.mIndex d T := by omega
      have hkR : (k : ℝ) ≤ (S.mIndex d T : ℝ) := by exact_mod_cast hk_le_m
      have hgrid_m : S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta
          = T - S.Delta * Int.fract x := by nlinarith [hxeq, hxT]
      have hfr : 0 ≤ Int.fract x := Int.fract_nonneg x
      have hgrid_le2 : S.grid d k ≤ S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta := by
        unfold grid
        nlinarith [mul_le_mul_of_nonneg_right hkR hΔ.le]
      have hmR : (S.Mbeta : ℝ) + 2 ≤ (S.mIndex d T : ℝ) := by
        exact_mod_cast S.Mbeta_add_two_le_mIndex hT d
      have hkRlt : (k : ℝ) ≤ (S.Mbeta : ℝ) - 1 := by
        have : k + 1 ≤ S.Mbeta := by omega
        have := (Nat.cast_le (α:=ℝ)).mpr this
        push_cast at this
        linarith
      have hKb := S.Cbeta2_lt_Delta_mul_Kbeta
      have hKb2 : S.Kbeta ≤ S.mIndex d T := by
        have := S.Lbeta_le_mIndex hT d
        unfold Lbeta at this; omega
      have hKle : (S.Kbeta : ℝ) ≤ (S.mIndex d T : ℝ) := by exact_mod_cast hKb2
      have hMle : (S.Mbeta : ℝ) + 2 ≤ (S.mIndex d T : ℝ) := by exact_mod_cast S.Mbeta_add_two_le_mIndex hT d
      -- use gap >= Delta*(mIndex - (M-1)) >= Delta*(Kbeta+3)? enough
      have hgap_large : S.Delta * (S.Kbeta : ℝ) ≤ T - S.grid d k := by
        have h1 : S.grid d k ≤ S.alpha d.1 + (k : ℝ) * S.Delta := le_rfl
        have h2 : S.grid d k ≤ T - S.Delta * Int.fract x - ((S.mIndex d T : ℝ) - (k : ℝ)) * S.Delta := by
          unfold grid
          have hmul := mul_le_mul_of_nonneg_right hkR hΔ.le
          nlinarith [hgrid_m]
        have h3 : (S.mIndex d T : ℝ) - (k : ℝ) ≥ (S.Kbeta : ℝ) := by
          have : (S.Mbeta : ℝ) + 2 ≤ (S.mIndex d T : ℝ) := by exact_mod_cast S.Mbeta_add_two_le_mIndex hT d
          have : (k : ℝ) ≤ (S.Mbeta : ℝ) - 1 := by
            have hk1 : k + 1 ≤ S.Mbeta := by omega
            have := (Nat.cast_le (α:=ℝ)).mpr hk1
            push_cast at this; linarith
          have hL : (S.Lbeta : ℝ) ≤ (S.mIndex d T : ℝ) := by exact_mod_cast S.Lbeta_le_mIndex hT d
          unfold Lbeta at hL
          push_cast at hL
          linarith
        have hfr : 0 ≤ Int.fract x := Int.fract_nonneg x
        nlinarith [h2, h3, hfr, hΔ, mul_le_mul_of_nonneg_right h3 hΔ.le]
      linarith [hgap_large, hKb]
    linarith [heta, hβ_le, hgap, hgrid_le]
  · -- k ≥ Mbeta: geometric decay
    push_neg at hkM
    have hbeta_le : S.beta d.1 k ≤ S.Cbeta2 * S.epow k := by
      have h1 := S.abs_beta_le d.2 k
      exact le_trans (le_abs_self _) h1
    have hep_le : S.epow k ≤ ((S.eps ^ 2)⁻¹) ^ S.Mbeta := by
      rw [← S.epow_eq_geom]
      apply S.epow_anti
      exact hkM
    have hC : S.Cbeta2 * S.epow k < S.Delta := by
      calc S.Cbeta2 * S.epow k
          ≤ S.Cbeta2 * ((S.eps ^ 2)⁻¹) ^ S.Mbeta :=
            mul_le_mul_of_nonneg_left hep_le S.Cbeta2_nonneg
        _ < S.Delta := S.Mbeta_spec
    linarith [hβ_le, hbeta_le, hC, heta, hgrid_le]

lemma eta_ge_of_lam_nonpos_add_one {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S)
    (hlam : S.lam d.1 ≤ 0) {k : ℕ} (hk : S.mIndex d T + 1 ≤ k) : T ≤ S.eta d.1 k := by
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hΔ := S.Delta_pos
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor ((T - S.alpha d.1) / S.Delta) : ℝ) :=
    S.mIndex_cast_eq_floor hbase d
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hxeq : x = (S.mIndex d T : ℝ) + Int.fract x := by
    rw [hmcast]; linarith [Int.floor_add_fract x]
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  have hkR : (S.mIndex d T : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hgrid_ge : T ≤ S.grid d k := by
    unfold grid
    have hmul := mul_le_mul_of_nonneg_right hkR hΔ.le
    have hgrid_m : S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta
        = T - S.Delta * Int.fract x := by
      nlinarith [hxeq, hxT]
    nlinarith [hmul, hgrid_m, hfr1]
  have hbeta := S.beta_nonneg_of_lam_nonpos hlam k
  have heta : S.eta d.1 k = S.grid d k + S.beta d.1 k := by
    unfold eta grid beta; ring
  linarith

lemma eta_lt_of_lam_pos_le_index {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S)
    (hlam : 0 < S.lam d.1) {k : ℕ} (hk : k ≤ S.mIndex d T) : S.eta d.1 k < T := by
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hΔ := S.Delta_pos
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor ((T - S.alpha d.1) / S.Delta) : ℝ) :=
    S.mIndex_cast_eq_floor hbase d
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hxeq : x = (S.mIndex d T : ℝ) + Int.fract x := by
    rw [hmcast]; linarith [Int.floor_add_fract x]
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hkR : (k : ℝ) ≤ (S.mIndex d T : ℝ) := by exact_mod_cast hk
  have hgrid_le : S.grid d k ≤ T := by
    unfold grid
    have hgrid_m : S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta
        = T - S.Delta * Int.fract x := by
      nlinarith [hxeq, hxT]
    have hmul := mul_le_mul_of_nonneg_right hkR hΔ.le
    nlinarith [hmul, hgrid_m, hfr0]
  have hbeta := S.beta_neg_of_lam_pos hlam k
  have heta : S.eta d.1 k = S.grid d k + S.beta d.1 k := by
    unfold eta grid beta; ring
  linarith

lemma eta_ge_of_lam_pos_add_two {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S)
    (hlam : 0 < S.lam d.1) {k : ℕ} (hk : S.mIndex d T + 2 ≤ k) : T ≤ S.eta d.1 k := by
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hm := S.Mbeta_add_two_le_mIndex hT d
  have hΔ := S.Delta_pos
  have hmcast : ((S.mIndex d T : ℕ) : ℝ) = (Int.floor ((T - S.alpha d.1) / S.Delta) : ℝ) :=
    S.mIndex_cast_eq_floor hbase d
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hxeq : x = (S.mIndex d T : ℝ) + Int.fract x := by
    rw [hmcast]; linarith [Int.floor_add_fract x]
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  have hkR : (S.mIndex d T : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hgrid_ge : T + S.Delta ≤ S.grid d k := by
    unfold grid
    have hgrid_m : S.alpha d.1 + (S.mIndex d T : ℝ) * S.Delta
        = T - S.Delta * Int.fract x := by
      nlinarith [hxeq, hxT]
    have hmul := mul_le_mul_of_nonneg_right hkR hΔ.le
    nlinarith [hmul, hgrid_m, hfr1]
  have hbeta_ge : -(S.Cbeta2 * S.epow k) ≤ S.beta d.1 k := by
    have h1 := S.abs_beta_le d.2 k
    have := neg_abs_le (S.beta d.1 k)
    linarith
  have hep_le : S.epow k ≤ ((S.eps ^ 2)⁻¹) ^ S.Mbeta := by
    rw [← S.epow_eq_geom]
    apply S.epow_anti
    omega
  have hC : S.Cbeta2 * S.epow k < S.Delta := by
    calc S.Cbeta2 * S.epow k
        ≤ S.Cbeta2 * ((S.eps ^ 2)⁻¹) ^ S.Mbeta :=
          mul_le_mul_of_nonneg_left hep_le S.Cbeta2_nonneg
      _ < S.Delta := S.Mbeta_spec
  have heta : S.eta d.1 k = S.grid d k + S.beta d.1 k := by
    unfold eta grid beta; ring
  linarith


noncomputable def Icorr (d : RedIdx S) (T : ℝ) : ℝ :=
  if S.lam d.1 ≤ 0 then
    (if S.eta d.1 (S.mIndex d T) < T then 0 else 1)
  else
    (if S.eta d.1 (S.mIndex d T + 1) < T then -1 else 0)

noncomputable def extraTerm (d : RedIdx S) (T : ℝ) : ℝ :=
  - S.Icorr d T *
    (if S.lam d.1 ≤ 0 then (S.Wk d.1 (S.mIndex d T) - S.wO d.1)
      else (S.Wk d.1 (S.mIndex d T + 1) - S.wO d.1))

lemma series_eq_all {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S) :
    (∑' k : ℕ, S.Wterm T d k)
      = ((T - S.alpha d.1) / S.Delta) * S.wO d.1
        + S.wO d.1 * (1 - Int.fract ((T - S.alpha d.1) / S.Delta))
        + (∑' k : ℕ, (S.Wk d.1 k - S.wO d.1))
        - (∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1))
        - S.wO d.1 * S.Icorr d T + S.extraTerm d T := by
  classical
  set m := S.mIndex d T with hmdef
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hΔ := S.Delta_pos
  have hmcast : ((m : ℕ) : ℝ) = (Int.floor ((T - S.alpha d.1) / S.Delta) : ℝ) :=
    S.mIndex_cast_eq_floor hbase d
  set x : ℝ := (T - S.alpha d.1) / S.Delta with hxdef
  have hxeq : x = (m : ℝ) + Int.fract x := by
    rw [hmcast]; linarith [Int.floor_add_fract x]
  have hxT : x * S.Delta = T - S.alpha d.1 := by
    rw [hxdef]; field_simp [ne_of_gt hΔ]
  have hmp1 : ((m + 1 : ℕ) : ℝ) = x + (1 - Int.fract x) := by
    push_cast; linarith [hxeq]
  -- support of Wterm is contained in range (m+2)
  have hsupp : ∀ k ∉ Finset.range (m + 2),
      S.Wterm T d k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    unfold Wterm
    have hnot : ¬ S.eta d.1 k < T := by
      by_cases hlam : S.lam d.1 ≤ 0
      · exact not_lt.mpr (S.eta_ge_of_lam_nonpos_add_one hT d hlam (by omega))
      · push_neg at hlam
        exact not_lt.mpr (S.eta_ge_of_lam_pos_add_two hT d hlam (by omega))
    simp [hnot]
  have hWterm_fin : (∑' k : ℕ, S.Wterm T d k)
      = ∑ k ∈ Finset.range (m + 2),
          (if S.eta d.1 k < T then S.Wk d.1 k else 0) := by
    rw [tsum_eq_sum hsupp]
    apply Finset.sum_congr rfl
    intro k hk
    rfl
  have hWsum := S.sum_range_Wk_eq d m
  have hbase_expr : (∑ k ∈ Finset.range (m + 1), S.Wk d.1 k)
      = x * S.wO d.1 + S.wO d.1 * (1 - Int.fract x)
        + (∑' k : ℕ, (S.Wk d.1 k - S.wO d.1))
        - (∑' k : ℕ, if k ≤ m then 0 else (S.Wk d.1 k - S.wO d.1)) := by
    rw [hWsum, hmp1]
    ring
  by_cases hlam : S.lam d.1 ≤ 0
  · -- λ ≤ 0: missed index m
    have hrange : (∑ k ∈ Finset.range (m + 2),
          (if S.eta d.1 k < T then S.Wk d.1 k else 0))
        = ∑ k ∈ Finset.range (m + 1),
            (if S.eta d.1 k < T then S.Wk d.1 k else 0) := by
      rw [Finset.sum_range_succ]
      have hzero : ¬ S.eta d.1 (m + 1) < T :=
        not_lt.mpr (S.eta_ge_of_lam_nonpos_add_one hT d hlam (by omega))
      simp [hzero]
    have hsplit : (∑ k ∈ Finset.range (m + 1),
          (if S.eta d.1 k < T then S.Wk d.1 k else 0))
        = (∑ k ∈ Finset.range m, S.Wk d.1 k) +
          (if S.eta d.1 m < T then S.Wk d.1 m else 0) := by
      rw [Finset.sum_range_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m - 1 := by
        simp only [Finset.mem_range] at hk; omega
      have hlt := S.eta_lt_of_lam_nonpos_le_pred hT d hlam hk'
      simp [hlt]
    have hprefix : (∑ k ∈ Finset.range m, S.Wk d.1 k)
        = (∑ k ∈ Finset.range (m + 1), S.Wk d.1 k) - S.Wk d.1 m := by
      rw [Finset.sum_range_succ]; ring
    have hIt : S.Icorr d T = if S.eta d.1 m < T then 0 else 1 := by
      unfold Icorr
      rw [if_pos hlam]
    have hmiss : (if S.eta d.1 m < T then S.Wk d.1 m else 0)
        = S.Wk d.1 m - S.Icorr d T * S.Wk d.1 m := by
      rw [hIt]
      by_cases h : S.eta d.1 m < T <;> simp [h]
    have hextra : S.extraTerm d T = -S.Icorr d T * (S.Wk d.1 m - S.wO d.1) := by
      unfold extraTerm
      rw [if_pos hlam]
    rw [hWterm_fin, hrange, hsplit, hprefix, hmiss, hbase_expr, hextra]
    ring
  · -- λ > 0: extra index m+1
    push_neg at hlam
    have hrange : (∑ k ∈ Finset.range (m + 2),
          (if S.eta d.1 k < T then S.Wk d.1 k else 0))
        = (∑ k ∈ Finset.range (m + 1), S.Wk d.1 k) +
          (if S.eta d.1 (m + 1) < T then S.Wk d.1 (m + 1) else 0) := by
      rw [Finset.sum_range_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := by
        simp only [Finset.mem_range] at hk; omega
      have hlt := S.eta_lt_of_lam_pos_le_index hT d hlam hk'
      simp [hlt]
    have hIt : S.Icorr d T = if S.eta d.1 (m + 1) < T then -1 else 0 := by
      unfold Icorr
      rw [if_neg (not_le.mpr hlam)]
    have hextra_m : (if S.eta d.1 (m + 1) < T then S.Wk d.1 (m + 1) else 0)
        = -S.Icorr d T * S.Wk d.1 (m + 1) := by
      rw [hIt]
      by_cases h : S.eta d.1 (m + 1) < T <;> simp [h]
    have hextra : S.extraTerm d T = -S.Icorr d T * (S.Wk d.1 (m + 1) - S.wO d.1) := by
      unfold extraTerm
      rw [if_neg (not_le.mpr hlam)]
    rw [hWterm_fin, hrange, hbase_expr, hextra_m, hextra]
    ring


lemma Icorr_abs_le_one (d : RedIdx S) (T : ℝ) : |S.Icorr d T| ≤ 1 := by
  unfold Icorr
  split_ifs <;> norm_num

lemma epow_mIndex_le_exp {T : ℝ} (hT : S.alphaMin + S.Delta < T) (d : RedIdx S) :
    S.epow (S.mIndex d T)
      ≤ S.eps ^ 2 * (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta))) := by
  have h := S.epow_mIndex_add_one_le hT d
  have hrel : S.epow (S.mIndex d T) = S.eps ^ 2 * S.epow (S.mIndex d T + 1) := by
    unfold epow
    have he := S.eps_pos
    have hpow : S.eps ^ (2 * (S.mIndex d T + 1)) = S.eps ^ (2 * S.mIndex d T) * S.eps ^ 2 := by
      rw [show 2 * (S.mIndex d T + 1) = 2 * S.mIndex d T + 2 by omega, pow_add]
    rw [hpow]
    field_simp [ne_of_gt he]
  rw [hrel]
  have he := S.eps_pos
  have he2 : 0 < S.eps ^ 2 := by positivity
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h he2.le

noncomputable def Cextra : ℝ :=
  S.Cdiff * S.eps ^ 2 * Real.exp (2 * (S.alphaMin + S.Delta))

lemma Cextra_nonneg : 0 ≤ S.Cextra := by
  have hC := S.Cdiff_nonneg
  have he := S.eps_pos
  have hexp : 0 < Real.exp (2 * (S.alphaMin + S.Delta)) := Real.exp_pos _
  unfold Cextra
  positivity

lemma extraTerm_abs_bound {T : ℝ} (hT : S.Tlarge ≤ T) (d : RedIdx S) :
    |S.extraTerm d T| ≤ S.Cextra * S.wO d.1 * Real.exp (-2 * T) := by
  have hbase : S.alphaMin + S.Delta < T := lt_of_lt_of_le S.Tlarge_gt_alphaMin hT
  have hd := d.2
  have hI := S.Icorr_abs_le_one d T
  have hw := S.wO_nonneg d
  have hrew : S.extraTerm d T = -(S.Icorr d T *
      (if S.lam d.1 ≤ 0 then (S.Wk d.1 (S.mIndex d T) - S.wO d.1)
        else (S.Wk d.1 (S.mIndex d T + 1) - S.wO d.1))) := by
    unfold extraTerm; ring
  rw [hrew, abs_neg, abs_mul]
  have hI' : |S.Icorr d T| ≤ 1 := hI
  let B : ℝ := if S.lam d.1 ≤ 0 then (S.Wk d.1 (S.mIndex d T) - S.wO d.1)
      else (S.Wk d.1 (S.mIndex d T + 1) - S.wO d.1)
  have hB : |B| ≤ S.Cdiff * S.wO d.1 *
      (S.eps ^ 2 * (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)))) := by
    have hnonneg : 0 ≤ S.Cdiff * S.wO d.1 := mul_nonneg S.Cdiff_nonneg hw
    have hep_le_exp : ∀ k : ℕ, k = S.mIndex d T ∨ k = S.mIndex d T + 1 →
        S.epow k ≤ S.eps ^ 2 *
          (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta))) := by
      intro k hk
      rcases hk with rfl | rfl
      · exact S.epow_mIndex_le_exp hbase d
      · have h3 := S.epow_mIndex_add_one_le hbase d
        have he := S.eps_pos
        have hgt := S.eps_gt_one
        have he2 : 1 ≤ S.eps ^ 2 := by nlinarith
        have hE : 0 ≤ Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)) := by positivity
        nlinarith
    by_cases hlam : S.lam d.1 ≤ 0
    · have hk : S.mIndex d T = S.mIndex d T ∨ S.mIndex d T = S.mIndex d T + 1 := Or.inl rfl
      simp only [B, hlam, if_true]
      calc |S.Wk d.1 (S.mIndex d T) - S.wO d.1|
          ≤ S.Cdiff * S.wO d.1 * S.epow (S.mIndex d T) := S.Wk_sub_wO_abs_le hd _
        _ ≤ S.Cdiff * S.wO d.1 *
              (S.eps ^ 2 * (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)))) :=
            mul_le_mul_of_nonneg_left (hep_le_exp (S.mIndex d T) (Or.inl rfl)) hnonneg
    · simp only [B, hlam, if_false]
      calc |S.Wk d.1 (S.mIndex d T + 1) - S.wO d.1|
          ≤ S.Cdiff * S.wO d.1 * S.epow (S.mIndex d T + 1) := S.Wk_sub_wO_abs_le hd _
        _ ≤ S.Cdiff * S.wO d.1 *
              (S.eps ^ 2 * (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)))) :=
            mul_le_mul_of_nonneg_left (hep_le_exp (S.mIndex d T + 1) (Or.inr rfl)) hnonneg
  calc |S.Icorr d T| * |B|
      ≤ 1 * |B| := mul_le_mul_of_nonneg_right hI (abs_nonneg B)
    _ = |B| := one_mul _
    _ ≤ S.Cdiff * S.wO d.1 *
          (S.eps ^ 2 * (Real.exp (-2 * T) * Real.exp (2 * (S.alphaMin + S.Delta)))) := hB
    _ = S.Cextra * S.wO d.1 * Real.exp (-2 * T) := by
        unfold Cextra; ring

lemma summable_extraTerm {T : ℝ} (hT : S.Tlarge ≤ T) :
    Summable (fun d : RedIdx S => S.extraTerm d T) := by
  refine Summable.of_norm_bounded
    (g := fun d : RedIdx S => S.Cextra * Real.exp (-2 * T) * S.wO d.1) ?_ ?_
  · exact S.summable_w.mul_left _
  · intro d
    rw [Real.norm_eq_abs]
    have := S.extraTerm_abs_bound hT d
    calc |S.extraTerm d T| ≤ S.Cextra * S.wO d.1 * Real.exp (-2 * T) := this
      _ = S.Cextra * Real.exp (-2 * T) * S.wO d.1 := by ring

lemma summable_w_Icorr (T : ℝ) :
    Summable (fun d : RedIdx S => S.wO d.1 * S.Icorr d T) := by
  refine Summable.of_norm_bounded (g := fun d : RedIdx S => S.wO d.1) S.summable_w ?_
  intro d
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.wO_nonneg d)]
  have hI := S.Icorr_abs_le_one d T
  have hw := S.wO_nonneg d
  simpa using mul_le_mul_of_nonneg_left hI hw

end QSetup

end T2G

/-! ### The official definitions of `results/lean/twisted_open_defs.lean` (copied) -/

namespace TwistedOpen

open scoped BigOperators Topology

abbrev Pt := ℤ × ℤ

noncomputable def Q (r : ℝ) (n : Pt) : ℝ :=
  (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

def Chamber (r : ℝ) (n : Pt) : Prop :=
  r * |(n.2 : ℝ)| < (n.1 : ℝ)

noncomputable def vartheta (r : ℝ) (n : Pt) : ℝ :=
  Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ))

noncomputable def Phi (r T : ℝ) (ε : Pt → ℝ) : ℝ := by
  classical
  exact ∑' n : Pt,
    if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0

end TwistedOpen

namespace T2G
namespace QSetup

variable (S : QSetup)

theorem PhiOne_eq_official (T : ℝ) :
    S.PhiOne T = TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) := by
  classical
  unfold PhiOne TwistedOpen.Phi
  apply tsum_congr
  intro n
  by_cases h : S.chamber n ∧ |S.rap n| < T
  · have h' : TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T := h
    simp [h, h', QSetup.chamber, QSetup.rap, QSetup.Qr,
      TwistedOpen.Chamber, TwistedOpen.vartheta, TwistedOpen.Q]
  · have h' : ¬ (TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T) := h
    simp [h, h', QSetup.chamber, QSetup.rap, QSetup.Qr,
      TwistedOpen.Chamber, TwistedOpen.vartheta, TwistedOpen.Q]

/-- Theorem 8.7 in the general quadratic-integer case, with the boundary-window
indicator `I_O` displayed.  The error estimate is uniform in `O`. -/
theorem thm_o1_general :
    ∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 → T ∉ S.boundarySet →
      |TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) -
        (S.aEta * T + Z6 + 2 * Z6 *
          (S.W - S.A1 / S.Delta + S.E
            - (∑' d : S.RedIdx, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta))
            - (∑' d : S.RedIdx, S.wO d.1 * S.I d T)))| ≤ C * Real.exp (-2 * T) := by
  obtain ⟨C, T0, hC, h⟩ := S.asymptotic_offBoundary
  refine ⟨C, max T0 (S.alphaMin + S.Delta + 1), hC, ?_⟩
  intro T hTge hbd
  have hT0 : T ≥ T0 := le_trans (le_max_left _ _) hTge
  have hTstrict : S.alphaMin + S.Delta < T := by
    have := le_max_right T0 (S.alphaMin + S.Delta + 1); linarith
  have hI : (∑' d : S.RedIdx, S.wO d.1 * S.I d T) = 0 := by
    have hzero : (fun d : S.RedIdx => S.wO d.1 * S.I d T) = fun _ => 0 := by
      funext d
      rw [S.I_eq_zero_offBoundary hTstrict hbd d]
      ring
    rw [hzero, tsum_zero]
  have hΦ : TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) = S.PhiOne T :=
    (S.PhiOne_eq_official T).symm
  rw [hΦ]
  have hEq : S.PhiOne T -
        (S.aEta * T + Z6 + 2 * Z6 *
          (S.W - S.A1 / S.Delta + S.E
            - (∑' d : S.RedIdx, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta))
            - (∑' d : S.RedIdx, S.wO d.1 * S.I d T)))
      = S.PhiOne T - (S.aEta * T + S.Bper T) := by
    unfold Bper
    rw [hI]
    ring
  rw [hEq]
  exact h T hT0 hbd

theorem thm_o1_periodic (htr : 0 ≤ (S.tr : ℝ)) :
    (∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 → T ∉ S.boundarySet →
      |TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) - (S.aEta * T + S.Bper T)|
        ≤ C * Real.exp (-2 * T)) ∧
    (∀ T : ℝ, S.Bper (T + S.Delta) = S.Bper T) ∧
    ((1 / S.Delta) * ∫ x in (0 : ℝ)..S.Delta, S.Bper x
      = Z6 + 2 * Z6 * (S.W / 2 - S.A1 / S.Delta + S.E)) := by
  refine ⟨?_, S.Bper_add_Delta, S.Bper_mean⟩
  obtain ⟨C, T0, hC, h⟩ := S.asymptotic_offBoundary
  refine ⟨C, max T0 (1 : ℝ), hC, ?_⟩
  intro T hTge hbd
  have hT0 : T ≥ T0 := le_trans (le_max_left _ _) hTge
  have hpos : 0 < T := by
    have := le_max_right T0 (1 : ℝ); linarith
  have hΦ : TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) = S.PhiOne T :=
    (S.PhiOne_eq_official T).symm
  rw [hΦ]
  exact h T hT0 hbd


/-- Theorem 8.7 with all boundary windows absorbed by the signed indicator `Icorr`.
This identity is valid for all sufficiently large real `T`, with no exceptional set. -/
theorem thm_o1_all :
    ∃ C T0 : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≥ T0 →
      |TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) -
        (S.aEta * T + Z6 + 2 * Z6 *
          (S.W - S.A1 / S.Delta + S.E
            - (∑' d : S.RedIdx, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta))
            - (∑' d : S.RedIdx, S.wO d.1 * S.Icorr d T)))| ≤ C * Real.exp (-2 * T) := by
  classical
  refine ⟨2 * Z6 * (S.Ctail + S.Cextra) * S.W, max 1 S.Tlarge, ?_, ?_⟩
  · have hZ := Z6_pos
    have hC1 := S.Ctail_nonneg
    have hC2 := S.Cextra_nonneg
    have hW := S.W_pos
    positivity
  intro T hTge
  have hTlarge : S.Tlarge ≤ T := le_trans (le_max_right _ _) hTge
  have hpos : 0 < T := by
    have := le_max_left (1 : ℝ) S.Tlarge; linarith
  let X : RedIdx S → ℝ := fun d => ((T - S.alpha d.1) / S.Delta) * S.wO d.1
  let F : RedIdx S → ℝ := fun d =>
    S.wO d.1 * (1 - Int.fract ((T - S.alpha d.1) / S.Delta))
  let Ed : RedIdx S → ℝ := fun d => ∑' k : ℕ, (S.Wk d.1 k - S.wO d.1)
  let Tl : RedIdx S → ℝ := fun d =>
    ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)
  let Ex : RedIdx S → ℝ := fun d => S.extraTerm d T
  let Ic : RedIdx S → ℝ := fun d => S.wO d.1 * S.Icorr d T
  have hX : Summable X := S.summable_xw T
  have hF : Summable F := S.summable_one_sub_fract T
  have hE : Summable Ed := S.summable_E_slices
  have hTail : Summable Tl := S.summable_tail T
  have hEx : Summable Ex := S.summable_extraTerm hTlarge
  have hIc : Summable Ic := S.summable_w_Icorr T
  have hSsum : S.Ssum T = ∑' d : RedIdx S,
      (((((X d + F d) + Ed d) - Tl d) - Ic d) + Ex d) := by
    unfold Ssum
    apply tsum_congr
    intro d
    exact S.series_eq_all hTlarge d
  have hsplit : (∑' d : RedIdx S, (((((X d + F d) + Ed d) - Tl d) - Ic d) + Ex d))
      = ((((∑' d : RedIdx S, X d) + (∑' d : RedIdx S, F d))
            + (∑' d : RedIdx S, Ed d)) - (∑' d : RedIdx S, Tl d))
          - (∑' d : RedIdx S, Ic d) + (∑' d : RedIdx S, Ex d) := by
    have h1 : Summable (fun d : RedIdx S => ((X d + F d) + Ed d) - Tl d) :=
      ((hX.add hF).add hE).sub hTail
    calc (∑' d : RedIdx S, (((((X d + F d) + Ed d) - Tl d) - Ic d) + Ex d))
        = (∑' d : RedIdx S, ((((X d + F d) + Ed d) - Tl d) - Ic d))
            + (∑' d : RedIdx S, Ex d) := by
          rw [Summable.tsum_add (h1.sub hIc) hEx]
      _ = ((∑' d : RedIdx S, (((X d + F d) + Ed d) - Tl d))
            - (∑' d : RedIdx S, Ic d)) + (∑' d : RedIdx S, Ex d) := by
          rw [Summable.tsum_sub h1 hIc]
      _ = ((((∑' d : RedIdx S, X d) + (∑' d : RedIdx S, F d))
            + (∑' d : RedIdx S, Ed d)) - (∑' d : RedIdx S, Tl d))
            - (∑' d : RedIdx S, Ic d) + (∑' d : RedIdx S, Ex d) := by
          have h1b : Summable (fun d : RedIdx S => (X d + F d) + Ed d) :=
            (hX.add hF).add hE
          have h2 : (∑' d : RedIdx S, (((X d + F d) + Ed d) - Tl d))
              = (∑' d : RedIdx S, ((X d + F d) + Ed d)) - (∑' d : RedIdx S, Tl d) := by
            rw [Summable.tsum_sub h1b hTail]
          have h3 : (∑' d : RedIdx S, ((X d + F d) + Ed d))
              = ((∑' d : RedIdx S, (X d + F d)) + (∑' d : RedIdx S, Ed d)) := by
            rw [Summable.tsum_add (hX.add hF) hE]
          have h4 : (∑' d : RedIdx S, (X d + F d))
              = (∑' d : RedIdx S, X d) + (∑' d : RedIdx S, F d) := by
            rw [Summable.tsum_add hX hF]
          rw [h2, h3, h4]
  have hXsum : (∑' d : RedIdx S, X d)
      = (T / S.Delta) * S.W - (1 / S.Delta) * S.A1 := by
    have h1 : Summable (fun d : RedIdx S => (T / S.Delta) * S.wO d.1) :=
      S.summable_w.mul_left (T / S.Delta)
    have h2 : Summable (fun d : RedIdx S => (1 / S.Delta) * (S.wO d.1 * S.alpha d.1)) :=
      S.summable_w_alpha.mul_left (1 / S.Delta)
    have hpt : X = fun d : RedIdx S =>
        (T / S.Delta) * S.wO d.1 - (1 / S.Delta) * (S.wO d.1 * S.alpha d.1) := by
      funext d; dsimp [X]; ring
    rw [hpt, Summable.tsum_sub h1 h2, tsum_mul_left, tsum_mul_left]
    rfl
  have hFsum : (∑' d : RedIdx S, F d)
      = S.W - ∑' d : RedIdx S, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta) := by
    have hpt : F = fun d : RedIdx S =>
        S.wO d.1 - S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta) := by
      funext d; dsimp [F]; ring
    rw [hpt, Summable.tsum_sub S.summable_w (S.summable_w_fract T)]
    rfl
  have hEsum : (∑' d : RedIdx S, Ed d) = S.E := rfl
  have hTlsum : (∑' d : RedIdx S, Tl d) = ∑' d : RedIdx S,
      ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1) := rfl
  have hIcsum : (∑' d : RedIdx S, Ic d) =
      ∑' d : RedIdx S, S.wO d.1 * S.Icorr d T := rfl
  have hExsum : (∑' d : RedIdx S, Ex d) =
      ∑' d : RedIdx S, S.extraTerm d T := rfl
  have hPhi := S.PhiOne_eq_sum T hpos
  have hΦeq : TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) = S.PhiOne T :=
    (S.PhiOne_eq_official T).symm
  -- difference bound
  let Tlsum : ℝ := ∑' d : RedIdx S,
      ∑' k : ℕ, if k ≤ S.mIndex d T then 0 else (S.Wk d.1 k - S.wO d.1)
  let Exsum : ℝ := ∑' d : RedIdx S, S.extraTerm d T
  have hTlbound := S.tail_tsum_abs_bound (lt_of_lt_of_le S.Tlarge_gt_alphaMin hTlarge)
  have hExbound : |Exsum| ≤ S.Cextra * Real.exp (-2 * T) * S.W := by
    let G : RedIdx S → ℝ := fun d => S.Cextra * S.wO d.1 * Real.exp (-2 * T)
    have hGsum : Summable G := by
      have h1 : Summable (fun d : RedIdx S => S.Cextra * S.wO d.1) :=
        S.summable_w.mul_left S.Cextra
      exact h1.mul_right (Real.exp (-2 * T))
    have habs_sum : Summable (fun d : RedIdx S => |S.extraTerm d T|) := by
      refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) (fun d => ?_) hGsum
      calc |S.extraTerm d T| ≤ S.Cextra * S.wO d.1 * Real.exp (-2 * T) :=
            S.extraTerm_abs_bound hTlarge d
        _ = G d := rfl
    have hnorm : |Exsum| ≤ ∑' d : RedIdx S, |S.extraTerm d T| := by
      have hs : Summable (fun d : RedIdx S => ‖S.extraTerm d T‖) := by
        refine habs_sum.congr (fun d => ?_)
        rw [Real.norm_eq_abs]
      have := norm_tsum_le_tsum_norm hs
      simpa [Exsum, Real.norm_eq_abs] using this
    have hle : (∑' d : RedIdx S, |S.extraTerm d T|) ≤ ∑' d : RedIdx S, G d := by
      apply Summable.tsum_le_tsum (fun d => S.extraTerm_abs_bound hTlarge d)
      · exact habs_sum
      · exact hGsum
    have hfac : (∑' d : RedIdx S, G d) = S.Cextra * Real.exp (-2 * T) * S.W := by
      calc (∑' d : RedIdx S, G d)
          = ∑' d : RedIdx S, S.Cextra * (S.wO d.1 * Real.exp (-2 * T)) := by
              apply tsum_congr; intro d; dsimp [G]; ring
        _ = S.Cextra * (∑' d : RedIdx S, S.wO d.1 * Real.exp (-2 * T)) := by
              rw [tsum_mul_left]
        _ = S.Cextra * ((∑' d : RedIdx S, S.wO d.1) * Real.exp (-2 * T)) := by
              rw [tsum_mul_right]
        _ = S.Cextra * Real.exp (-2 * T) * S.W := by
              change S.Cextra * (S.W * Real.exp (-2 * T)) = S.Cextra * Real.exp (-2 * T) * S.W
              ring
    exact le_trans hnorm (le_trans hle (le_of_eq hfac))
  have hdiff_eq : TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ)) -
      (S.aEta * T + Z6 + 2 * Z6 *
        (S.W - S.A1 / S.Delta + S.E
          - (∑' d : RedIdx S, S.wO d.1 * Int.fract ((T - S.alpha d.1) / S.Delta))
          - (∑' d : RedIdx S, S.wO d.1 * S.Icorr d T)))
      = 2 * Z6 * (Exsum - Tlsum) := by
    rw [hΦeq, hPhi, hSsum, hsplit, hXsum, hFsum, hEsum, hTlsum, hIcsum, hExsum]
    unfold aEta
    dsimp [Exsum, Tlsum]
    field_simp [ne_of_gt S.Delta_pos]
    ring
  rw [hdiff_eq, abs_mul]
  have h2Z : 0 ≤ 2 * Z6 := by
    have := Z6_pos; positivity
  rw [abs_of_nonneg h2Z]
  have htri : |Exsum - Tlsum| ≤ |Exsum| + |Tlsum| := abs_sub _ _
  calc (2 * Z6) * |Exsum - Tlsum|
      ≤ (2 * Z6) * (|Exsum| + |Tlsum|) := mul_le_mul_of_nonneg_left htri h2Z
    _ ≤ (2 * Z6) * (S.Cextra * Real.exp (-2 * T) * S.W
          + S.Ctail * Real.exp (-2 * T) * S.W) := by
        apply mul_le_mul_of_nonneg_left _ h2Z
        linarith [hExbound, hTlbound]
    _ = (2 * Z6 * (S.Ctail + S.Cextra) * S.W) * Real.exp (-2 * T) := by ring

end QSetup
end T2G
