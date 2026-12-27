import Mathlib

/-
  §3 of `results/tex/twisted-open.tex`: the exact reduction and the extremal defect.

  This file sets up the `√D` ladder environment and proves Lemma 3.1 (`lem:f2`),
  together with the summability of the reduced-direction weights needed later.
-/

set_option maxHeartbeats 800000

open Real Filter Classical
open scoped BigOperators

namespace TwistedOpen3

/-- Primitivity of a lattice vector. -/
def primitive (n : ℤ × ℤ) : Prop := Int.gcd n.1 n.2 = 1

/-- The mirror `σ(n₄,n₀)=(n₄,-n₀)`. -/
def sig (n : ℤ × ℤ) : ℤ × ℤ := (n.1, -n.2)

/-- Integer scaling `n ↦ m n`. -/
def scale (m : ℤ) (n : ℤ × ℤ) : ℤ × ℤ := (m * n.1, m * n.2)

/-- The arithmetic setup of the paper: `D > 1` is a non-square integer and
`u + v√D` is a totally positive unit (`u,v > 0`, `u² - D v² = 1`). -/
structure Setup where
  D : ℤ
  hD : 2 ≤ D
  hnsq : ¬ IsSquare D
  u : ℤ
  v : ℤ
  hu : 0 < u
  hv : 0 < v
  hpell : u ^ 2 - D * v ^ 2 = 1

namespace Setup

variable (S : Setup)

/-! ### Basic real and arithmetic quantities -/

noncomputable def r : ℝ := Real.sqrt (S.D : ℝ)

noncomputable def epsr : ℝ := (S.u : ℝ) + S.r * (S.v : ℝ)

noncomputable def Delta : ℝ := Real.log S.epsr

noncomputable def Qr (n : ℤ × ℤ) : ℝ := (n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2

noncomputable def chamber (n : ℤ × ℤ) : Prop := S.r * |(n.2 : ℝ)| < (n.1 : ℝ)

def Mact (n : ℤ × ℤ) : ℤ × ℤ :=
  (S.u * n.1 + S.D * S.v * n.2, S.v * n.1 + S.u * n.2)

def Minv (n : ℤ × ℤ) : ℤ × ℤ :=
  (S.u * n.1 - S.D * S.v * n.2, -S.v * n.1 + S.u * n.2)

noncomputable def rap (n : ℤ × ℤ) : ℝ :=
  Real.artanh (S.r * (n.2 : ℝ) / (n.1 : ℝ))

noncomputable def Reduced (d : ℤ × ℤ) : Prop :=
  primitive d ∧ S.chamber d ∧ 0 < S.rap d ∧ S.rap d ≤ S.Delta

noncomputable def w (d : ℤ × ℤ) : ℝ := 1 / (S.Qr d) ^ 3

noncomputable def Mpow (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := (S.Mact)^[k] n

noncomputable def MinvPow (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := (S.Minv)^[k] n

/-! ### Elementary inequalities -/

lemma D_pos : 0 < S.D := by linarith [S.hD]

lemma D_nonneg : (0 : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast (S.D_pos).le

lemma r_pos : 0 < S.r := Real.sqrt_pos.mpr (by exact_mod_cast S.D_pos)

lemma r_sq : S.r ^ 2 = (S.D : ℝ) := Real.sq_sqrt S.D_nonneg

lemma one_lt_r : 1 < S.r := by
  unfold r
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num
  exact_mod_cast (show (1 : ℤ) < S.D by linarith [S.hD])

lemma u_pos_real : (0 : ℝ) < (S.u : ℝ) := by exact_mod_cast S.hu
lemma v_pos_real : (0 : ℝ) < (S.v : ℝ) := by exact_mod_cast S.hv

lemma u_sq_sub_real :
    (S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2 = 1 := by
  exact_mod_cast S.hpell

lemma epsr_gt_one : 1 < S.epsr := by
  have hu1 : (1 : ℝ) ≤ (S.u : ℝ) := by exact_mod_cast S.hu
  have hv1 : (1 : ℝ) ≤ (S.v : ℝ) := by exact_mod_cast S.hv
  have hr1 : 1 < S.r := S.one_lt_r
  unfold epsr
  nlinarith [mul_lt_mul_of_pos_right hr1 S.v_pos_real]

lemma epsr_pos : 0 < S.epsr := by linarith [S.epsr_gt_one]

lemma Delta_pos : 0 < S.Delta := Real.log_pos S.epsr_gt_one

lemma r_mul_v_lt_u : S.r * (S.v : ℝ) < (S.u : ℝ) := by
  have hsq : (S.r * (S.v : ℝ)) ^ 2 < (S.u : ℝ) ^ 2 := by
    have h : (S.r * (S.v : ℝ)) ^ 2 = (S.D : ℝ) * (S.v : ℝ) ^ 2 := by
      rw [mul_pow, S.r_sq]
    rw [h]
    linarith [S.u_sq_sub_real]
  have hx : 0 ≤ S.r * (S.v : ℝ) := mul_nonneg S.r_pos.le S.v_pos_real.le
  have hy : 0 ≤ (S.u : ℝ) := S.u_pos_real.le
  nlinarith [sq_nonneg (S.r * (S.v : ℝ) - (S.u : ℝ)),
    sq_nonneg (S.r * (S.v : ℝ) + (S.u : ℝ))]

lemma u_minus_rv_pos : 0 < (S.u : ℝ) - S.r * (S.v : ℝ) := by
  linarith [S.r_mul_v_lt_u]

lemma epsr_mul_conj : S.epsr * ((S.u : ℝ) - S.r * (S.v : ℝ)) = 1 := by
  unfold epsr
  have h := S.u_sq_sub_real
  have h2 : (S.r * (S.v : ℝ)) ^ 2 = (S.D : ℝ) * (S.v : ℝ) ^ 2 := by
    rw [mul_pow, S.r_sq]
  nlinarith [h, h2]

lemma conj_eq_inv : (S.u : ℝ) - S.r * (S.v : ℝ) = S.epsr⁻¹ := by
  have h := S.epsr_mul_conj
  exact eq_inv_of_mul_eq_one_right h

lemma r_mul_v_div_u_lt_one : S.r * (S.v : ℝ) / (S.u : ℝ) < 1 := by
  rw [div_lt_one S.u_pos_real]
  exact S.r_mul_v_lt_u

lemma r_mul_v_div_u_pos : 0 < S.r * (S.v : ℝ) / (S.u : ℝ) :=
  div_pos (mul_pos S.r_pos S.v_pos_real) S.u_pos_real

lemma Delta_eq_artanh :
    S.Delta = Real.artanh (S.r * (S.v : ℝ) / (S.u : ℝ)) := by
  have hx_mem : S.r * (S.v : ℝ) / (S.u : ℝ) ∈ Set.Icc (-1) 1 := by
    constructor
    · have := S.r_mul_v_div_u_pos
      linarith
    · exact S.r_mul_v_div_u_lt_one.le
  rw [Real.artanh_eq_half_log hx_mem]
  unfold Delta epsr
  have hu_ne : (S.u : ℝ) ≠ 0 := ne_of_gt S.u_pos_real
  have hden_ne : 1 - S.r * (S.v : ℝ) / (S.u : ℝ) ≠ 0 := by
    have := S.r_mul_v_div_u_lt_one
    linarith
  have hratio :
      (1 + S.r * (S.v : ℝ) / (S.u : ℝ)) /
        (1 - S.r * (S.v : ℝ) / (S.u : ℝ))
        = ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 := by
    rw [div_eq_iff hden_ne]
    field_simp [hu_ne]
    have hconj : ((S.u : ℝ) + S.r * (S.v : ℝ)) *
        ((S.u : ℝ) - S.r * (S.v : ℝ)) = 1 := S.epsr_mul_conj
    have hcalc : ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 *
          ((S.u : ℝ) - S.r * (S.v : ℝ)) = ((S.u : ℝ) + S.r * (S.v : ℝ)) := by
      calc ((S.u : ℝ) + S.r * (S.v : ℝ)) ^ 2 *
            ((S.u : ℝ) - S.r * (S.v : ℝ))
          = ((S.u : ℝ) + S.r * (S.v : ℝ)) *
            (((S.u : ℝ) + S.r * (S.v : ℝ)) *
              ((S.u : ℝ) - S.r * (S.v : ℝ))) := by ring
        _ = ((S.u : ℝ) + S.r * (S.v : ℝ)) := by rw [hconj, mul_one]
    exact hcalc.symm
  rw [hratio]
  have heps_pos : 0 < (S.u : ℝ) + S.r * (S.v : ℝ) := S.epsr_pos
  rw [Real.log_pow]
  ring

/-! ### Matrix action and quadratic form -/

lemma Mact_Minv (n : ℤ × ℤ) : S.Mact (S.Minv n) = n := by
  ext
  · simp only [Mact, Minv]
    calc S.u * (S.u * n.1 - S.D * S.v * n.2) +
          S.D * S.v * (-S.v * n.1 + S.u * n.2)
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, Minv]
    calc S.v * (S.u * n.1 - S.D * S.v * n.2) +
          S.u * (-S.v * n.1 + S.u * n.2)
        = n.2 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.2 := by rw [S.hpell, mul_one]

lemma Minv_Mact (n : ℤ × ℤ) : S.Minv (S.Mact n) = n := by
  ext
  · simp only [Mact, Minv]
    calc S.u * (S.u * n.1 + S.D * S.v * n.2) -
          S.D * S.v * (S.v * n.1 + S.u * n.2)
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, Minv]
    calc -S.v * (S.u * n.1 + S.D * S.v * n.2) +
          S.u * (S.v * n.1 + S.u * n.2)
        = n.2 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.2 := by rw [S.hpell, mul_one]

lemma Qr_Mact (n : ℤ × ℤ) : S.Qr (S.Mact n) = S.Qr n := by
  unfold Qr Mact
  push_cast
  rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
  calc
    ((S.u : ℝ) * n.1 + (S.D : ℝ) * (S.v : ℝ) * n.2) ^ 2 -
        (S.D : ℝ) * ((S.v : ℝ) * n.1 + (S.u : ℝ) * n.2) ^ 2
      = ((S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2) := by ring
    _ = (n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2 := by
      rw [S.u_sq_sub_real]; ring

lemma Qr_Minv (n : ℤ × ℤ) : S.Qr (S.Minv n) = S.Qr n := by
  unfold Qr Minv
  push_cast
  rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
  calc
    ((S.u : ℝ) * n.1 - (S.D : ℝ) * (S.v : ℝ) * n.2) ^ 2 -
        (S.D : ℝ) * (-(S.v : ℝ) * n.1 + (S.u : ℝ) * n.2) ^ 2
      = ((S.u : ℝ) ^ 2 - (S.D : ℝ) * (S.v : ℝ) ^ 2) *
          ((n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2) := by ring
    _ = (n.1 : ℝ) ^ 2 - (S.D : ℝ) * (n.2 : ℝ) ^ 2 := by
      rw [S.u_sq_sub_real]; ring

lemma Qr_sig (n : ℤ × ℤ) : S.Qr (sig n) = S.Qr n := by
  unfold Qr sig
  push_cast
  ring

lemma Qr_scale (m : ℤ) (n : ℤ × ℤ) :
    S.Qr (scale m n) = (m : ℝ) ^ 2 * S.Qr n := by
  unfold Qr scale
  push_cast
  ring

lemma chamber_sig_iff (n : ℤ × ℤ) : S.chamber (sig n) ↔ S.chamber n := by
  unfold chamber sig
  push_cast
  rw [abs_neg]

/-! ### Chamber and rapidity -/

lemma chamber_iff (n : ℤ × ℤ) :
    S.chamber n ↔ 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧
      0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := by
  unfold chamber
  constructor
  · intro h
    constructor
    · have h1 : -(S.r * (n.2 : ℝ)) ≤ S.r * |(n.2 : ℝ)| := by
        have := neg_abs_le (n.2 : ℝ)
        nlinarith [mul_le_mul_of_nonneg_left this S.r_pos.le]
      linarith
    · have h1 : S.r * (n.2 : ℝ) ≤ S.r * |(n.2 : ℝ)| := by
        apply mul_le_mul_of_nonneg_left _ S.r_pos.le
        exact le_abs_self _
      linarith
  · intro h
    have hpos : 0 < (n.1 : ℝ) := by
      nlinarith [abs_nonneg (n.2 : ℝ), mul_nonneg S.r_pos.le (abs_nonneg (n.2 : ℝ))]
    have hlt : -(n.1 : ℝ) < S.r * (n.2 : ℝ) ∧ S.r * (n.2 : ℝ) < (n.1 : ℝ) := by
      constructor <;> linarith
    have habs : |S.r * (n.2 : ℝ)| < (n.1 : ℝ) := abs_lt.mpr hlt
    rwa [abs_mul, abs_of_pos S.r_pos] at habs

lemma chamber_components_pos {n : ℤ × ℤ} (hn : S.chamber n) :
    0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) ∧ 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) :=
  (S.chamber_iff n).mp hn

lemma chamber_n4_pos {n : ℤ × ℤ} (hn : S.chamber n) : 0 < (n.1 : ℝ) := by
  have h := S.chamber_components_pos hn
  nlinarith [abs_nonneg (n.2 : ℝ), mul_nonneg S.r_pos.le (abs_nonneg (n.2 : ℝ))]

lemma Qr_pos {n : ℤ × ℤ} (hn : S.chamber n) : 0 < S.Qr n := by
  unfold Qr
  have h := S.chamber_components_pos hn
  have hsq : ((n.1 : ℝ) ^ 2 - S.r ^ 2 * (n.2 : ℝ) ^ 2) =
      ((n.1 : ℝ) + S.r * (n.2 : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by ring
  rw [hsq]
  exact mul_pos h.1 h.2

lemma rap_eq_log {n : ℤ × ℤ} (hn : S.chamber n) :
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

lemma chamber_Mact {n : ℤ × ℤ} (hn : S.chamber n) : S.chamber (S.Mact n) := by
  rw [S.chamber_iff] at hn ⊢
  constructor
  · have h : ((S.Mact n).1 : ℝ) + S.r * ((S.Mact n).2 : ℝ) =
        S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
      unfold Mact epsr; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.epsr_pos hn.1
  · have h : ((S.Mact n).1 : ℝ) - S.r * ((S.Mact n).2 : ℝ) =
        ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
      unfold Mact; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.u_minus_rv_pos hn.2

lemma chamber_Minv {n : ℤ × ℤ} (hn : S.chamber n) : S.chamber (S.Minv n) := by
  rw [S.chamber_iff] at hn ⊢
  constructor
  · have h : ((S.Minv n).1 : ℝ) + S.r * ((S.Minv n).2 : ℝ) =
        ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
      unfold Minv; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.u_minus_rv_pos hn.1
  · have h : ((S.Minv n).1 : ℝ) - S.r * ((S.Minv n).2 : ℝ) =
        S.epsr * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
      unfold Minv epsr; push_cast
      rw [← S.r_sq]; ring
    rw [h]; exact mul_pos S.epsr_pos hn.2

lemma rap_Mact {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Mact n) = S.rap n + S.Delta := by
  have hc := S.chamber_components_pos hn
  have hch : S.chamber (S.Mact n) := S.chamber_Mact hn
  rw [S.rap_eq_log hch, S.rap_eq_log hn]
  have h1 : ((S.Mact n).1 : ℝ) + S.r * ((S.Mact n).2 : ℝ) =
      S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ)) := by
    unfold Mact epsr; push_cast
    rw [← S.r_sq]; ring
  have h2 : ((S.Mact n).1 : ℝ) - S.r * ((S.Mact n).2 : ℝ) =
      ((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ)) := by
    unfold Mact; push_cast
    rw [← S.r_sq]; ring
  have hp1 : 0 < (n.1 : ℝ) + S.r * (n.2 : ℝ) := hc.1
  have hp2 : 0 < (n.1 : ℝ) - S.r * (n.2 : ℝ) := hc.2
  have hratio : (S.epsr * ((n.1 : ℝ) + S.r * (n.2 : ℝ))) /
        (((S.u : ℝ) - S.r * (S.v : ℝ)) * ((n.1 : ℝ) - S.r * (n.2 : ℝ))) =
      S.epsr ^ 2 * (((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
        ((n.1 : ℝ) - S.r * (n.2 : ℝ))) := by
    rw [S.conj_eq_inv]
    field_simp [ne_of_gt S.epsr_pos, ne_of_gt hp1, ne_of_gt hp2]
  rw [h1, h2, hratio]
  have heps_ne : S.epsr ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt S.epsr_pos)
  have hrne : ((n.1 : ℝ) + S.r * (n.2 : ℝ)) /
      ((n.1 : ℝ) - S.r * (n.2 : ℝ)) ≠ 0 := by
    apply div_ne_zero <;> linarith
  rw [Real.log_mul heps_ne hrne, Real.log_pow]
  unfold Delta
  ring

lemma rap_Minv {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Minv n) = S.rap n - S.Delta := by
  have hch : S.chamber (S.Minv n) := S.chamber_Minv hn
  have h1 := S.rap_Mact hch
  rw [S.Mact_Minv n] at h1
  linarith

lemma rap_sig {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (sig n) = - S.rap n := by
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

end Setup

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Lemma 3.1 and reduced-direction properties -/

lemma lem_f2 (d : ℤ × ℤ) (_hprim : primitive d) (hd0 : 1 ≤ d.2)
    (hd4 : S.u * d.2 ≤ S.v * d.1) :
    0 < S.rap d ∧ S.rap d ≤ S.Delta := by
  have hd0R : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd4R : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd4
  have hstep : S.r * (S.v : ℝ) * (d.2 : ℝ) < (S.u : ℝ) * (d.2 : ℝ) :=
    mul_lt_mul_of_pos_right S.r_mul_v_lt_u hd0R
  have hch : S.chamber d := by
    unfold chamber
    rw [abs_of_pos hd0R]
    have hv := S.v_pos_real
    nlinarith [hstep, hd4R, hv]
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hx0 : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) :=
    div_pos (mul_pos S.r_pos hd0R) hd1
  have hx1 : S.r * (d.2 : ℝ) / (d.1 : ℝ) < 1 := by
    rw [div_lt_one hd1]
    have hv := S.v_pos_real
    nlinarith [hstep, hd4R, hv]
  constructor
  · unfold rap
    exact Real.artanh_pos ⟨hx0, hx1⟩
  · rw [S.Delta_eq_artanh]
    unfold rap
    have hy0 : 0 < S.r * (S.v : ℝ) / (S.u : ℝ) := S.r_mul_v_div_u_pos
    have hy1 : S.r * (S.v : ℝ) / (S.u : ℝ) < 1 := S.r_mul_v_div_u_lt_one
    rw [Real.artanh_le_artanh_iff ⟨by linarith, hx1⟩ ⟨by linarith, hy1⟩]
    rw [div_le_div_iff₀ hd1 S.u_pos_real]
    nlinarith [hd4R, S.r_pos]

lemma reduced_primitive {d : ℤ × ℤ} (hd : S.Reduced d) : primitive d := hd.1

lemma reduced_chamber {d : ℤ × ℤ} (hd : S.Reduced d) : S.chamber d := hd.2.1

lemma reduced_rap_pos {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < S.rap d := hd.2.2.1

lemma reduced_rap_le {d : ℤ × ℤ} (hd : S.Reduced d) : S.rap d ≤ S.Delta := hd.2.2.2

lemma reduced_n0_pos {d : ℤ × ℤ} (hd : S.Reduced d) : 0 < (d.2 : ℝ) := by
  have hch := S.reduced_chamber hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hc := S.chamber_components_pos hch
  have hmem : S.r * (d.2 : ℝ) / (d.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hd1]; linarith [hc.2]
    · rw [div_le_iff₀ hd1]; linarith [hc.1]
  have hrpos := S.reduced_rap_pos hd
  unfold rap at hrpos
  have : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) := by
    by_contra hle
    push_neg at hle
    exact (not_lt_of_ge (Real.artanh_nonpos hle)) hrpos
  have : 0 < (d.2 : ℝ) := by
    have := div_pos_iff.mp this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith [S.r_pos]
    · nlinarith [S.r_pos]
  exact this

lemma reduced_n0_ge_one {d : ℤ × ℤ} (hd : S.Reduced d) : 1 ≤ d.2 := by
  have h := S.reduced_n0_pos hd
  have hZ : (0 : ℤ) < d.2 := by exact_mod_cast h
  omega

lemma reduced_u_mul_le_v_mul {d : ℤ × ℤ} (hd : S.Reduced d) :
    S.u * d.2 ≤ S.v * d.1 := by
  have hch := S.reduced_chamber hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hch
  have hd2 := S.reduced_n0_pos hd
  have hc := S.chamber_components_pos hch
  have hxmem : S.r * (d.2 : ℝ) / (d.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hd1]; linarith [hc.2]
    · rw [div_lt_iff₀ hd1]; linarith [hc.1]
  have hymem : S.r * (S.v : ℝ) / (S.u : ℝ) ∈ Set.Ioo (-1) 1 :=
    ⟨by linarith [S.r_mul_v_div_u_pos], S.r_mul_v_div_u_lt_one⟩
  have hrap := S.reduced_rap_le hd
  rw [S.Delta_eq_artanh] at hrap
  unfold rap at hrap
  have hle := (Real.artanh_le_artanh_iff hxmem hymem).mp hrap
  rw [div_le_div_iff₀ hd1 S.u_pos_real] at hle
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by nlinarith [hle, S.r_pos, hd1, S.u_pos_real]
  exact_mod_cast hR

lemma reduced_n0_le_n4 {d : ℤ × ℤ} (hd : S.Reduced d) :
    (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hD2 : (2 : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast S.hD
  have hsq : (S.v : ℝ) ^ 2 < (S.u : ℝ) ^ 2 := by
    nlinarith [S.u_sq_sub_real, hD2, S.v_pos_real]
  have hvu : (S.v : ℝ) < (S.u : ℝ) := by
    have := sq_nonneg ((S.v : ℝ) - (S.u : ℝ))
    have := sq_nonneg ((S.v : ℝ) + (S.u : ℝ))
    nlinarith [S.v_pos_real, S.u_pos_real]
  have hle := S.reduced_u_mul_le_v_mul hd
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast hle
  nlinarith [S.v_pos_real, S.u_pos_real, hvu, hR, hd2, hd1]

lemma reduced_Qr_ge {d : ℤ × ℤ} (hd : S.Reduced d) :
    (d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2 ≤ S.Qr d := by
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hle := S.reduced_u_mul_le_v_mul hd
  have hR : (S.u : ℝ) * (d.2 : ℝ) ≤ (S.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast hle
  have hsq : ((S.u : ℝ) * (d.2 : ℝ)) ^ 2 ≤ ((S.v : ℝ) * (d.1 : ℝ)) ^ 2 := by
    exact pow_le_pow_left₀ (mul_nonneg S.u_pos_real.le hd2) hR 2
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos S.u_pos_real 2
  have hsq2 : (S.u : ℝ) ^ 2 * (d.2 : ℝ) ^ 2 ≤ (S.v : ℝ) ^ 2 * (d.1 : ℝ) ^ 2 := by
    simpa [mul_pow] using hsq
  have hDmul : (S.D : ℝ) * ((S.u : ℝ) ^ 2 * (d.2 : ℝ) ^ 2) ≤
      (S.D : ℝ) * ((S.v : ℝ) ^ 2 * (d.1 : ℝ) ^ 2) := by
    exact mul_le_mul_of_nonneg_left hsq2 (by exact_mod_cast (S.D_pos).le)
  have hQ : (d.1 : ℝ) ^ 2 ≤ (S.u : ℝ) ^ 2 * S.Qr d := by
    unfold Qr
    rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
    nlinarith [hDmul, S.u_sq_sub_real]
  rw [div_le_iff₀ hu2]
  linarith

lemma hfun_pos (n : ℤ) : 0 < 1 / (1 + |(n : ℝ)|) ^ 3 := by
  positivity

lemma reduced_w_bound {d : ℤ × ℤ} (hd : S.Reduced d) :
    S.w d ≤ 64 * (S.u : ℝ) ^ 6 *
      (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := by
  have hQ := S.reduced_Qr_ge hd
  have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos (S.reduced_chamber hd)
  have hd2 : 0 ≤ (d.2 : ℝ) := (S.reduced_n0_pos hd).le
  have hd1_ge : 1 ≤ (d.1 : ℝ) := by
    have hd1Z : (1 : ℤ) ≤ d.1 := by
      have hposZ : (0 : ℤ) < d.1 := by exact_mod_cast hd1
      omega
    exact_mod_cast hd1Z
  have hu_pos := S.u_pos_real
  have hu2 : 0 < (S.u : ℝ) ^ 2 := pow_pos hu_pos 2
  have hQ3 : ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 ≤ (S.Qr d) ^ 3 :=
    pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hu2.le) hQ 3
  have hQ3pos : 0 < ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 := by positivity
  have hstep1 : S.w d ≤ (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := by
    have h := one_div_le_one_div_of_le hQ3pos hQ3
    unfold w
    calc 1 / (S.Qr d) ^ 3
        ≤ 1 / ((d.1 : ℝ) ^ 2 / (S.u : ℝ) ^ 2) ^ 3 := h
      _ = (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := by
          field_simp [ne_of_gt hu_pos, ne_of_gt hd1] <;> ring
  have habs1 : |(d.1 : ℝ)| = (d.1 : ℝ) := abs_of_pos hd1
  have habs2 : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_nonneg hd2
  have htarget : 64 * (S.u : ℝ) ^ 6 *
      (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) =
      64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 3) *
        (1 / (1 + (d.2 : ℝ)) ^ 3) := by rw [habs1, habs2]
  rw [htarget]
  have hden_le : (d.2 : ℝ) ≤ (d.1 : ℝ) := S.reduced_n0_le_n4 hd
  have hpos1 : 0 < 1 + (d.1 : ℝ) := by linarith
  have hpos2 : 0 < 1 + (d.2 : ℝ) := by linarith
  have hcmp : (1 / (1 + (d.1 : ℝ)) ^ 6) ≤
      (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3) := by
    have h1 : (1 + (d.2 : ℝ)) ^ 3 ≤ (1 + (d.1 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : 1 / (1 + (d.1 : ℝ)) ^ 3 ≤ 1 / (1 + (d.2 : ℝ)) ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hpos2 3) h1
    have h3 : 0 ≤ 1 / (1 + (d.1 : ℝ)) ^ 3 := by positivity
    calc (1 / (1 + (d.1 : ℝ)) ^ 6)
        = (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.1 : ℝ)) ^ 3) := by
          field_simp [ne_of_gt hpos1] <;> ring
      _ ≤ (1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 h3
  have hden2 : (1 + (d.1 : ℝ)) ^ 6 ≤ 64 * (d.1 : ℝ) ^ 6 := by
    have h2 : 1 + (d.1 : ℝ) ≤ 2 * (d.1 : ℝ) := by linarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d.1 : ℝ)) h2 6
    have h' : (2 * (d.1 : ℝ)) ^ 6 = 64 * (d.1 : ℝ) ^ 6 := by ring
    rwa [h'] at h
  have hInv : 1 / (d.1 : ℝ) ^ 6 ≤ 64 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by
    have hd6 : 0 < (d.1 : ℝ) ^ 6 := pow_pos hd1 6
    have hq6 : 0 < (1 + (d.1 : ℝ)) ^ 6 := pow_pos hpos1 6
    rw [show (64 : ℝ) * (1 / (1 + (d.1 : ℝ)) ^ 6) =
      64 / (1 + (d.1 : ℝ)) ^ 6 by ring]
    rw [div_le_div_iff₀ hd6 hq6]
    simpa using hden2
  calc S.w d ≤ (S.u : ℝ) ^ 6 / (d.1 : ℝ) ^ 6 := hstep1
    _ = (S.u : ℝ) ^ 6 * (1 / (d.1 : ℝ) ^ 6) := by ring
    _ ≤ (S.u : ℝ) ^ 6 * (64 * (1 / (1 + (d.1 : ℝ)) ^ 6)) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = 64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 6) := by ring
    _ ≤ 64 * (S.u : ℝ) ^ 6 *
        ((1 / (1 + (d.1 : ℝ)) ^ 3) * (1 / (1 + (d.2 : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = 64 * (S.u : ℝ) ^ 6 * (1 / (1 + (d.1 : ℝ)) ^ 3) *
        (1 / (1 + (d.2 : ℝ)) ^ 3) := by ring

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
  have hpow_le : |(n : ℝ) + 1/2| ^ (3 : ℝ) ≤
      (1 + |(n : ℝ)|) ^ (3 : ℝ) :=
    Real.rpow_le_rpow habs_pos.le hle (by norm_num)
  have hpos_abs : 0 < |(n : ℝ) + 1/2| ^ (3 : ℝ) :=
    Real.rpow_pos_of_pos habs_pos 3
  have hleft : (1 + |(n : ℝ)|) ^ 3 = (1 + |(n : ℝ)|) ^ (3 : ℝ) :=
    (Real.rpow_natCast (1 + |(n : ℝ)|) 3).symm
  rw [hleft]
  exact one_div_le_one_div_of_le hpos_abs hpow_le

lemma summable_hfun_prod :
    Summable (fun p : ℤ × ℤ => (1 / (1 + |(p.1 : ℝ)|) ^ 3) *
      (1 / (1 + |(p.2 : ℝ)|) ^ 3)) := by
  have hpos : ∀ p : ℤ × ℤ, 0 ≤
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
    Summable (fun d : ℤ × ℤ => if S.Reduced d then S.w d else 0) := by
  classical
  have hmaj : Summable (fun p : ℤ × ℤ => 64 * (S.u : ℝ) ^ 6 *
      ((1 / (1 + |(p.1 : ℝ)|) ^ 3) * (1 / (1 + |(p.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left _ summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hmaj
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hQpos := S.Qr_pos (S.reduced_chamber hd)
      unfold w
      positivity
    · simp [hd]
  · by_cases hd : S.Reduced d
    · simp only [if_pos hd]
      have hb := S.reduced_w_bound hd
      calc S.w d ≤ 64 * (S.u : ℝ) ^ 6 *
            (1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3) := hb
        _ = 64 * (S.u : ℝ) ^ 6 *
            ((1 / (1 + |(d.1 : ℝ)|) ^ 3) * (1 / (1 + |(d.2 : ℝ)|) ^ 3)) := by ring
    · simp only [if_neg hd]
      have := hfun_pos d.1
      have := hfun_pos d.2
      positivity

/-- The total reduced-direction weight `W = ∑_O w_O`. -/
noncomputable def W : ℝ := ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d

lemma summable_w : Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d) := by
  have h := (S.summable_reduced_indicator).subtype (fun d => S.Reduced d)
  refine h.congr (fun d => ?_)
  simp [d.2]

lemma w_nonneg (d : {d : ℤ × ℤ // S.Reduced d}) : 0 ≤ S.w d := by
  have hQpos := S.Qr_pos (S.reduced_chamber d.2)
  unfold w
  positivity

lemma primitive_uv : primitive (S.u, S.v) := by
  have hg1 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.u := Int.gcd_dvd_left _ _
  have hg2 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.v := Int.gcd_dvd_right _ _
  have h1 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.u ^ 2 := dvd_pow hg1 (by norm_num)
  have h2 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ S.D * S.v ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow hg2 (by norm_num)) _
  have h3 : ((Int.gcd S.u S.v : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← S.hpell]
    exact dvd_sub h1 h2
  have h4 : Int.gcd S.u S.v ∣ 1 := Int.ofNat_dvd.mp h3
  exact Nat.dvd_one.mp h4

lemma Reduced_uv : S.Reduced (S.u, S.v) := by
  have hprim := S.primitive_uv
  have hch : S.chamber (S.u, S.v) := by
    unfold chamber
    push_cast
    rw [abs_of_pos S.v_pos_real]
    exact S.r_mul_v_lt_u
  have hrap : S.rap (S.u, S.v) = S.Delta := by
    rw [S.rap_eq_log hch, S.Delta_eq_artanh]
    let x : ℝ := S.r * (S.v : ℝ) / (S.u : ℝ)
    have hxmem : x ∈ Set.Icc (-1) 1 :=
      ⟨by linarith [S.r_mul_v_div_u_pos], S.r_mul_v_div_u_lt_one.le⟩
    rw [Real.artanh_eq_half_log hxmem]
    congr 1
    dsimp [x]
    have hu_ne : (S.u : ℝ) ≠ 0 := ne_of_gt S.u_pos_real
    have hden_ne : 1 - S.r * (S.v : ℝ) / (S.u : ℝ) ≠ 0 := by
      have := S.r_mul_v_div_u_lt_one; linarith
    have hratio : (1 + S.r * (S.v : ℝ) / (S.u : ℝ)) /
        (1 - S.r * (S.v : ℝ) / (S.u : ℝ)) =
        ((S.u : ℝ) + S.r * (S.v : ℝ)) / ((S.u : ℝ) - S.r * (S.v : ℝ)) := by
      field_simp [hu_ne, hden_ne]
    rw [hratio]
  refine ⟨hprim, hch, ?_, ?_⟩
  · rw [hrap]; exact S.Delta_pos
  · rw [hrap]

lemma w_uv : S.w (S.u, S.v) = 1 := by
  have hQ : S.Qr (S.u, S.v) = 1 := by
    unfold Qr
    push_cast
    rw [show S.r ^ 2 = (S.D : ℝ) from S.r_sq]
    exact S.u_sq_sub_real
  unfold w
  rw [hQ]
  norm_num

lemma W_pos : 0 < S.W := by
  classical
  let d0 : {d : ℤ × ℤ // S.Reduced d} := ⟨(S.u, S.v), S.Reduced_uv⟩
  have hle : S.w d0 ≤ S.W := by
    refine S.summable_w.le_tsum d0 ?_
    intro j hj
    exact S.w_nonneg j
  have hw1 : S.w d0 = 1 := S.w_uv
  linarith [hle, hw1]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Iterates of `M` and `M⁻¹` -/

lemma Mpow_zero (n : ℤ × ℤ) : S.Mpow 0 n = n := by simp [Mpow]

lemma MinvPow_zero (n : ℤ × ℤ) : S.MinvPow 0 n = n := by simp [MinvPow]

lemma Mpow_succ (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow (k + 1) n = S.Mact (S.Mpow k n) := by
  simp [Mpow, Function.iterate_succ_apply']

lemma MinvPow_succ (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow (k + 1) n = S.Minv (S.MinvPow k n) := by
  simp [MinvPow, Function.iterate_succ_apply']

lemma chamber_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.chamber (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow] using hn
  | succ k ih => rw [S.Mpow_succ]; exact S.chamber_Mact ih

lemma chamber_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.chamber (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow] using hn
  | succ k ih => rw [S.MinvPow_succ]; exact S.chamber_Minv ih

lemma Qr_Mpow (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.Mpow k n) = S.Qr n := by
  induction k with
  | zero => simp [Mpow]
  | succ k ih => rw [S.Mpow_succ, S.Qr_Mact, ih]

lemma Qr_MinvPow (k : ℕ) (n : ℤ × ℤ) : S.Qr (S.MinvPow k n) = S.Qr n := by
  induction k with
  | zero => simp [MinvPow]
  | succ k ih => rw [S.MinvPow_succ, S.Qr_Minv, ih]

lemma rap_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.Mpow k n) = S.rap n + (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [Mpow]
  | succ k ih =>
      rw [S.Mpow_succ, S.rap_Mact (S.chamber_Mpow k hn), ih]
      push_cast
      ring

lemma rap_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : S.chamber n) :
    S.rap (S.MinvPow k n) = S.rap n - (k : ℝ) * S.Delta := by
  induction k with
  | zero => simp [MinvPow]
  | succ k ih =>
      rw [S.MinvPow_succ, S.rap_Minv (S.chamber_MinvPow k hn), ih]
      push_cast
      ring

lemma Mpow_succ' (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow (k + 1) n = S.Mpow k (S.Mact n) := by
  simp [Mpow, Function.iterate_succ_apply]

lemma MinvPow_succ' (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow (k + 1) n = S.MinvPow k (S.Minv n) := by
  simp [MinvPow, Function.iterate_succ_apply]

lemma Mpow_MinvPow (k : ℕ) (n : ℤ × ℤ) :
    S.Mpow k (S.MinvPow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.Mpow_succ, S.MinvPow_succ']
      rw [ih (S.Minv n), S.Mact_Minv]

lemma MinvPow_Mpow (k : ℕ) (n : ℤ × ℤ) :
    S.MinvPow k (S.Mpow k n) = n := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.MinvPow_succ, S.Mpow_succ']
      rw [ih (S.Mact n), S.Minv_Mact]

lemma gcd_Mact (n : ℤ × ℤ) :
    Int.gcd (S.Mact n).1 (S.Mact n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Mact n).1 (S.Mact n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Mact n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Mact n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_sub (dvd_mul_of_dvd_right hg1 S.u)
        (dvd_mul_of_dvd_right hg2 (S.D * S.v))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Minv_Mact n]
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hg1 (-S.v))
        (dvd_mul_of_dvd_right hg2 S.u)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Mact n).1 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.u)
        (dvd_mul_of_dvd_right hh2 (S.D * S.v))
    have hm2 : (h : ℤ) ∣ (S.Mact n).2 := by
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hh1 S.v)
        (dvd_mul_of_dvd_right hh2 S.u)
    exact Int.dvd_gcd hm1 hm2

lemma gcd_Minv (n : ℤ × ℤ) :
    Int.gcd (S.Minv n).1 (S.Minv n).2 = Int.gcd n.1 n.2 := by
  set g := Int.gcd (S.Minv n).1 (S.Minv n).2
  set h := Int.gcd n.1 n.2
  apply Nat.dvd_antisymm
  · have hg1 : (g : ℤ) ∣ (S.Minv n).1 := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (S.Minv n).2 := Int.gcd_dvd_right _ _
    have hn1 : (g : ℤ) ∣ n.1 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.u)
        (dvd_mul_of_dvd_right hg2 (S.D * S.v))
    have hn2 : (g : ℤ) ∣ n.2 := by
      rw [← S.Mact_Minv n]
      simp only [Mact]
      exact dvd_add (dvd_mul_of_dvd_right hg1 S.v)
        (dvd_mul_of_dvd_right hg2 S.u)
    exact Int.dvd_gcd hn1 hn2
  · have hh1 : (h : ℤ) ∣ n.1 := Int.gcd_dvd_left _ _
    have hh2 : (h : ℤ) ∣ n.2 := Int.gcd_dvd_right _ _
    have hm1 : (h : ℤ) ∣ (S.Minv n).1 := by
      simp only [Minv]
      exact dvd_sub (dvd_mul_of_dvd_right hh1 S.u)
        (dvd_mul_of_dvd_right hh2 (S.D * S.v))
    have hm2 : (h : ℤ) ∣ (S.Minv n).2 := by
      simp only [Minv]
      exact dvd_add (dvd_mul_of_dvd_right hh1 (-S.v))
        (dvd_mul_of_dvd_right hh2 S.u)
    exact Int.dvd_gcd hm1 hm2

lemma primitive_Mact {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Mact n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Mact]
  exact hn

lemma primitive_Minv {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Minv n) := by
  unfold primitive at hn ⊢
  rw [S.gcd_Minv]
  exact hn

lemma primitive_Mpow (k : ℕ) {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.Mpow k n) := by
  induction k with
  | zero => simpa [Mpow] using hn
  | succ k ih => rw [S.Mpow_succ]; exact S.primitive_Mact ih

lemma primitive_MinvPow (k : ℕ) {n : ℤ × ℤ} (hn : primitive n) :
    primitive (S.MinvPow k n) := by
  induction k with
  | zero => simpa [MinvPow] using hn
  | succ k ih => rw [S.MinvPow_succ]; exact S.primitive_Minv ih

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Ladder decomposition -/

noncomputable def ladderPoint (t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d}) : ℤ × ℤ :=
  scale t.1.1 (S.Mpow t.2.1 t.2.2.1)

lemma sig_sig (n : ℤ × ℤ) : sig (sig n) = n := by
  ext <;> simp [sig]

lemma sig_scale (m : ℤ) (n : ℤ × ℤ) : sig (scale m n) = scale m (sig n) := by
  ext <;> simp [sig, scale]

lemma exists_primitive_scale {n : ℤ × ℤ} (hn1 : n.1 ≠ 0) :
    ∃ (m : ℤ) (d : ℤ × ℤ), 0 < m ∧ primitive d ∧ n = scale m d := by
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

lemma gcd_scale_primitive {m : ℤ} {x : ℤ × ℤ} (hx : primitive x) :
    Int.gcd (scale m x).1 (scale m x).2 = m.natAbs := by
  unfold scale
  rw [Int.gcd_mul_left]
  unfold primitive at hx
  rw [hx, mul_one]

lemma exists_ladderRep_pos {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃ t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      S.ladderPoint t = n := by
  have hn1R : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hn1Z : n.1 ≠ 0 := by
    intro h
    rw [h] at hn1R
    norm_num at hn1R
  obtain ⟨m, d, hm, hprim, hnd⟩ := exists_primitive_scale hn1Z
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn0R : (0 : ℝ) < (n.2 : ℝ) := by exact_mod_cast hn0
  have hn2R : (n.2 : ℝ) = (m : ℝ) * (d.2 : ℝ) := by
    have h2 := congrArg Prod.snd hnd
    simp only [scale] at h2
    exact_mod_cast h2
  have hn1R' : (n.1 : ℝ) = (m : ℝ) * (d.1 : ℝ) := by
    have h1 := congrArg Prod.fst hnd
    simp only [scale] at h1
    exact_mod_cast h1
  have hd0R : 0 < (d.2 : ℝ) := by
    rw [hn2R] at hn0R
    exact pos_of_mul_pos_right hn0R hmR.le
  have hdch : S.chamber d := by
    unfold chamber
    have hnch := hn
    unfold chamber at hnch
    rw [hn1R', hn2R, abs_mul, abs_of_pos hmR] at hnch
    have hnch' : (m : ℝ) * (S.r * |(d.2 : ℝ)|) < (m : ℝ) * (d.1 : ℝ) := by
      nlinarith [hnch]
    exact (mul_lt_mul_iff_of_pos_left hmR).mp hnch'
  have hdrap : 0 < S.rap d := by
    unfold rap
    have hd1 : 0 < (d.1 : ℝ) := S.chamber_n4_pos hdch
    have hc := S.chamber_components_pos hdch
    have hx0 : 0 < S.r * (d.2 : ℝ) / (d.1 : ℝ) :=
      div_pos (mul_pos S.r_pos hd0R) hd1
    have hx1 : S.r * (d.2 : ℝ) / (d.1 : ℝ) < 1 := by
      rw [div_lt_one hd1]; linarith [hc.1]
    exact Real.artanh_pos ⟨hx0, hx1⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc S.Delta_pos (S.rap d) 0
  have hk' : 0 < S.rap d - (k : ℝ) * S.Delta ∧
      S.rap d - (k : ℝ) * S.Delta ≤ S.Delta := by
    simpa [zsmul_eq_mul] using hk
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have hkneg : k < 0 := lt_of_not_ge hneg
    have hk_le : k ≤ -1 := by omega
    have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
    nlinarith [hk'.2, hdrap, S.Delta_pos, hkR]
  let K : ℕ := k.toNat
  have hKint : (K : ℤ) = k := Int.toNat_of_nonneg hk0
  have hKreal : (K : ℝ) = (k : ℝ) := by exact_mod_cast hKint
  have hred_d2 : S.Reduced (S.MinvPow K d) := by
    refine ⟨S.primitive_MinvPow K hprim, S.chamber_MinvPow K hdch, ?_, ?_⟩
    · rw [S.rap_MinvPow K hdch, hKreal]; exact hk'.1
    · rw [S.rap_MinvPow K hdch, hKreal]; exact hk'.2
  refine ⟨(⟨m, hm⟩, K, ⟨S.MinvPow K d, hred_d2⟩), ?_⟩
  unfold ladderPoint
  rw [S.Mpow_MinvPow K d]
  exact hnd.symm

lemma ladderRep_pos_unique {n : ℤ × ℤ} {t u :
    {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d}}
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
  have hrap_eq := congrArg S.rap hMpow
  rw [S.rap_Mpow k hd.2.1, S.rap_Mpow k' hd'.2.1] at hrap_eq
  have hk_eq : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · exfalso
      have hk1 : (k : ℝ) + 1 ≤ (k' : ℝ) := by
        have : k + 1 ≤ k' := Nat.succ_le_of_lt hlt
        exact_mod_cast this
      have hmul : (k : ℝ) * S.Delta + S.Delta ≤ (k' : ℝ) * S.Delta := by
        have := mul_le_mul_of_nonneg_right hk1 S.Delta_pos.le
        nlinarith [this]
      have hd1le := hd.2.2.2
      have hd2pos := hd'.2.2.1
      have hkey : S.rap d' + S.Delta ≤ S.rap d := by linarith [hrap_eq, hmul]
      linarith [hkey, hd1le, hd2pos]
    · exact heq
    · exfalso
      have hk1 : (k' : ℝ) + 1 ≤ (k : ℝ) := by
        have : k' + 1 ≤ k := Nat.succ_le_of_lt hgt
        exact_mod_cast this
      have hmul : (k' : ℝ) * S.Delta + S.Delta ≤ (k : ℝ) * S.Delta := by
        have := mul_le_mul_of_nonneg_right hk1 S.Delta_pos.le
        nlinarith [this]
      have hd1pos := hd.2.2.1
      have hd2pos := hd'.2.2.1
      have hd2le := hd'.2.2.2
      have hkey : S.rap d ≤ S.rap d' - S.Delta := by linarith [hrap_eq, hmul]
      linarith [hkey, hd1pos, hd2pos, hd2le]
  subst hk_eq
  have hd_eq : d = d' := by
    have hpow : S.Mpow k d = S.Mpow k d' := by
      simpa using hMpow
    calc d = S.MinvPow k (S.Mpow k d) := (S.MinvPow_Mpow k d).symm
      _ = S.MinvPow k (S.Mpow k d') := by rw [hpow]
      _ = d' := S.MinvPow_Mpow k d'
  subst hd_eq
  rfl

theorem ladder_decomp_pos {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : 0 < n.2) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      S.ladderPoint t = n := by
  obtain ⟨t, ht⟩ := S.exists_ladderRep_pos hn hn0
  refine ⟨t, ht, ?_⟩
  intro u hu
  exact S.ladderRep_pos_unique hu ht

theorem ladder_decomp_neg {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : n.2 < 0) :
    ∃! t : {m : ℤ // 0 < m} × ℕ × {d : ℤ × ℤ // S.Reduced d},
      scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1)) = n := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hpos : 0 < (sig n).2 := by
    simp only [sig]
    push_cast
    linarith
  obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hch hpos
  simp only [ladderPoint] at ht
  refine ⟨t, ?_, ?_⟩
  · calc scale t.1.1 (sig (S.Mpow t.2.1 t.2.2.1))
        = sig (scale t.1.1 (S.Mpow t.2.1 t.2.2.1)) := (sig_scale _ _).symm
      _ = sig (sig n) := by rw [ht]
      _ = n := sig_sig n
  · intro y hy
    apply huniq
    have hy' : scale y.1.1 (S.Mpow y.2.1 y.2.2.1) = sig n := by
      calc scale y.1.1 (S.Mpow y.2.1 y.2.2.1)
          = sig (scale y.1.1 (sig (S.Mpow y.2.1 y.2.2.1))) := by
              rw [sig_scale, sig_sig]
        _ = sig n := by rw [hy]
    simpa [ladderPoint] using hy'

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### Rapidities and signs -/

lemma primitive_sig (n : ℤ × ℤ) : primitive (sig n) ↔ primitive n := by
  unfold primitive sig
  rw [Int.gcd_neg]

lemma chamber_Mpow_iff (k : ℕ) (n : ℤ × ℤ) :
    S.chamber (S.Mpow k n) ↔ S.chamber n := by
  constructor
  · intro h
    have := S.MinvPow_Mpow k n
    have hch := S.chamber_MinvPow k h
    rwa [this] at hch
  · exact S.chamber_Mpow k

lemma rap_pos_iff_n0_pos {n : ℤ × ℤ} (hn : S.chamber n) :
    0 < S.rap n ↔ 0 < (n.2 : ℝ) := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Icc (-1) 1 := by
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_le_iff₀ hn4]; linarith [hc.1]
  constructor
  · intro hr
    have hx : 0 < S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
      by_contra hle
      push_neg at hle
      exact (not_lt_of_ge (Real.artanh_nonpos hle)) hr
    have hd := div_pos_iff.mp hx
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [S.r_pos]
  · intro h2
    unfold rap
    have hx0 : 0 < S.r * (n.2 : ℝ) / (n.1 : ℝ) :=
      div_pos (mul_pos S.r_pos h2) hn4
    have hx1 : S.r * (n.2 : ℝ) / (n.1 : ℝ) < 1 := by
      rw [div_lt_one hn4]; linarith [hc.1]
    exact Real.artanh_pos ⟨hx0, hx1⟩

lemma rap_neg_of_n0_neg {n : ℤ × ℤ} (hn : S.chamber n) (h0 : (n.2 : ℝ) < 0) :
    S.rap n < 0 := by
  have hch : S.chamber (sig n) := (S.chamber_sig_iff n).mpr hn
  have hpos : 0 < ((sig n).2 : ℝ) := by
    simp only [sig]; push_cast; linarith
  have hrap : 0 < S.rap (sig n) := (S.rap_pos_iff_n0_pos hch).mpr hpos
  rw [S.rap_sig hn] at hrap
  linarith

lemma Mpow_second_pos (k : ℕ) {d : ℤ × ℤ} (hd : S.Reduced d) :
    0 < (S.Mpow k d).2 := by
  have hch := S.chamber_Mpow k (S.reduced_chamber hd)
  have hr : 0 < S.rap (S.Mpow k d) := by
    rw [S.rap_Mpow k (S.reduced_chamber hd)]
    have := S.reduced_rap_pos hd
    have := S.Delta_pos
    positivity
  have hR := (S.rap_pos_iff_n0_pos hch).mp hr
  have hZ : (0 : ℤ) < (S.Mpow k d).2 := by exact_mod_cast hR
  omega

lemma chamber_scale {m : ℤ} {n : ℤ × ℤ} (hm : 0 < m) :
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

lemma scale_inj {m : ℤ} (hm : 0 < m) {x y : ℤ × ℤ}
    (h : scale m x = scale m y) : x = y := by
  unfold scale at h
  exact Prod.ext (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.fst h))
    (mul_left_cancel₀ (ne_of_gt hm) (congrArg Prod.snd h))

/-! ### The p-series `ζ(6)` -/

noncomputable def Z6 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)

lemma pow6_term_nonneg (m : ℕ) : 0 ≤ (m : ℝ) ^ (-6 : ℤ) := by
  rw [zpow_neg]
  positivity

lemma summable_pow6 : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  refine h.congr (fun n => ?_)
  simp [zpow_neg]

lemma Z6_pos : 0 < Z6 := by
  have h := summable_pow6.le_tsum 1 (fun j hj => pow6_term_nonneg j)
  norm_num at h
  have h2 : (1 : ℝ) ≤ Z6 := by simpa [Z6] using h
  linarith

lemma Z6_nonneg : 0 ≤ Z6 := Z6_pos.le

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### The shell sets `E_k` and their weights -/

/-- The shell `E_k` of Corollary 3.3. -/
def Ek (k : ℕ) : Set (ℤ × ℤ) :=
  {n | ∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
      n = scale m (S.Mpow k d)} ∪
  {n | ∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
      n = scale m (sig (S.Mpow k d))}

lemma mem_Ek_iff (k : ℕ) (n : ℤ × ℤ) :
    n ∈ S.Ek k ↔
      (∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
        n = scale m (S.Mpow k d)) ∨
      (∃ (m : ℤ) (_hm : 0 < m) (d : ℤ × ℤ), S.Reduced d ∧
        n = scale m (sig (S.Mpow k d))) := Iff.rfl

lemma w_sig (n : ℤ × ℤ) : S.w (sig n) = S.w n := by
  unfold w
  rw [S.Qr_sig]

lemma w_Mpow (k : ℕ) (n : ℤ × ℤ) : S.w (S.Mpow k n) = S.w n := by
  unfold w
  rw [S.Qr_Mpow]

lemma w_scale {m : ℤ} (hm : 0 < m) (x : ℤ × ℤ) (hQ : S.Qr x ≠ 0) :
    S.w (scale m x) = (m : ℝ) ^ (-6 : ℤ) * S.w x := by
  have hmR : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hm)
  unfold w
  rw [S.Qr_scale]
  simp only [zpow_neg, zpow_natCast]
  field_simp [hmR, hQ] <;> ring

/-- Index type for the shell `E_k`: `(m-1, d, sign)` with `m ≥ 1`. -/
abbrev ShellIdx (k : ℕ) := ℕ × ({d : ℤ × ℤ // S.Reduced d} × Bool)

noncomputable def shellMap (k : ℕ) (p : S.ShellIdx k) : ℤ × ℤ :=
  let m : ℤ := (p.1 : ℤ) + 1
  let x : ℤ × ℤ := S.Mpow k p.2.1.1
  if p.2.2 then scale m x else scale m (sig x)

lemma shellMap_mem (k : ℕ) (p : S.ShellIdx k) : S.shellMap k p ∈ S.Ek k := by
  unfold shellMap
  have hm : 0 < ((p.1 : ℤ) + 1) := by omega
  by_cases hb : p.2.2
  · simp only [hb, if_true]
    rw [S.mem_Ek_iff]
    exact Or.inl ⟨(p.1 : ℤ) + 1, hm, p.2.1.1, p.2.1.2, rfl⟩
  · simp only [hb, if_false, Bool.false_eq_true]
    rw [S.mem_Ek_iff]
    exact Or.inr ⟨(p.1 : ℤ) + 1, hm, p.2.1.1, p.2.1.2, rfl⟩

lemma w_shellMap (k : ℕ) (p : S.ShellIdx k) :
    S.w (S.shellMap k p) =
      (((p.1 : ℤ) + 1 : ℤ) : ℝ) ^ (-6 : ℤ) * S.w p.2.1.1 := by
  have hm : 0 < ((p.1 : ℤ) + 1) := by omega
  have hd : S.Reduced p.2.1.1 := p.2.1.2
  have hQ : S.Qr p.2.1.1 ≠ 0 := ne_of_gt (S.Qr_pos (S.reduced_chamber hd))
  unfold shellMap
  by_cases hb : p.2.2
  · simp only [hb, if_true]
    have hQx : S.Qr (S.Mpow k p.2.1.1) ≠ 0 := by
      rw [S.Qr_Mpow]; exact hQ
    rw [S.w_scale hm (S.Mpow k p.2.1.1) hQx, S.w_Mpow]
  · simp only [hb, if_false, Bool.false_eq_true]
    have hQx : S.Qr (sig (S.Mpow k p.2.1.1)) ≠ 0 := by
      rw [S.Qr_sig, S.Qr_Mpow]; exact hQ
    rw [S.w_scale hm (sig (S.Mpow k p.2.1.1)) hQx, S.w_sig, S.w_Mpow]

lemma shellMap_inj (k : ℕ) : Function.Injective (S.shellMap k) := by
  intro p q hpq
  have hm1 : 0 < ((p.1 : ℤ) + 1) := by omega
  have hm2 : 0 < ((q.1 : ℤ) + 1) := by omega
  have hprim1 : primitive (S.Mpow k p.2.1.1) := S.primitive_Mpow k p.2.1.2.1
  have hprim2 : primitive (S.Mpow k q.2.1.1) := S.primitive_Mpow k q.2.1.2.1
  have hg1 : Int.gcd (S.shellMap k p).1 (S.shellMap k p).2 =
      (((p.1 : ℤ) + 1).natAbs) := by
    unfold shellMap
    by_cases hb : p.2.2
    · simp only [hb, if_true]
      exact gcd_scale_primitive hprim1
    · simp only [hb, if_false, Bool.false_eq_true]
      exact gcd_scale_primitive ((primitive_sig _).mpr hprim1)
  have hg2 : Int.gcd (S.shellMap k q).1 (S.shellMap k q).2 =
      (((q.1 : ℤ) + 1).natAbs) := by
    unfold shellMap
    by_cases hb : q.2.2
    · simp only [hb, if_true]
      exact gcd_scale_primitive hprim2
    · simp only [hb, if_false, Bool.false_eq_true]
      exact gcd_scale_primitive ((primitive_sig _).mpr hprim2)
  have hgcd : (((p.1 : ℤ) + 1).natAbs) = (((q.1 : ℤ) + 1).natAbs) := by
    rw [← hg1, hpq, hg2]
  have hm_eq : ((p.1 : ℤ) + 1) = ((q.1 : ℤ) + 1) := by
    have h1 : ((((p.1 : ℤ) + 1).natAbs : ℤ)) = ((p.1 : ℤ) + 1) :=
      Int.natAbs_of_nonneg hm1.le
    have h2 : ((((q.1 : ℤ) + 1).natAbs : ℤ)) = ((q.1 : ℤ) + 1) :=
      Int.natAbs_of_nonneg hm2.le
    rw [← h1, ← h2, hgcd]
  have hn_eq : p.1 = q.1 := by omega
  rcases p with ⟨n, ⟨d, hd⟩, b⟩
  rcases q with ⟨n', ⟨d', hd'⟩, b'⟩
  simp only at hn_eq hpq
  subst hn_eq
  have hmpos : 0 < ((n : ℤ) + 1) := by omega
  simp only [shellMap] at hpq
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, if_true, if_false] at hpq
  all_goals
    first
    | (have hpow : S.Mpow k d = S.Mpow k d' := scale_inj hmpos hpq
       have hdd : d = d' := by
         have := congrArg (S.MinvPow k) hpow
         simpa [S.MinvPow_Mpow] using this
       subst hdd; rfl)
    | (have hpow : sig (S.Mpow k d) = sig (S.Mpow k d') := scale_inj hmpos hpq
       have hpow' : S.Mpow k d = S.Mpow k d' := by
         have := congrArg sig hpow
         simpa [sig_sig] using this
       have hdd : d = d' := by
         have := congrArg (S.MinvPow k) hpow'
         simpa [S.MinvPow_Mpow] using this
       subst hdd; rfl)
    | (exfalso
       have h2 := congrArg Prod.snd (scale_inj hmpos hpq)
       simp only [sig] at h2
       have hpos1 := S.Mpow_second_pos k hd
       have hpos2 := S.Mpow_second_pos k hd'
       omega)

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma chamber_of_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) : S.chamber n := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, rfl⟩ | ⟨m, hm, d, hd, rfl⟩
  · exact (S.chamber_scale hm).mpr (S.chamber_Mpow k (S.reduced_chamber hd))
  · exact (S.chamber_scale hm).mpr
      ((S.chamber_sig_iff _).mpr (S.chamber_Mpow k (S.reduced_chamber hd)))

lemma n0_ne_zero_of_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) : n.2 ≠ 0 := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, rfl⟩ | ⟨m, hm, d, hd, rfl⟩
  · simp only [scale]
    have hpos := S.Mpow_second_pos k hd
    exact ne_of_gt (mul_pos hm hpos)
  · simp only [scale, sig]
    have hpos := S.Mpow_second_pos k hd
    have hneg : -((S.Mpow k d).2) < 0 := by omega
    exact ne_of_lt (mul_neg_of_pos_of_neg hm hneg)

lemma shellMap_surj (k : ℕ) :
    ∀ n : {n : ℤ × ℤ // n ∈ S.Ek k}, ∃ p : S.ShellIdx k, S.shellMap k p = n.1 := by
  intro n
  have hn := n.2
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩
  · have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hpos : 1 ≤ m.toNat := by omega
    have hcast : (((m.toNat - 1 : ℕ) : ℤ) + 1) = m := by
      have hsub : (m.toNat - 1) + 1 = m.toNat := Nat.sub_add_cancel hpos
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      push_cast at this
      rw [this, hm_nat]
    refine ⟨(m.toNat - 1, (⟨d, hd⟩, true)), ?_⟩
    unfold shellMap
    simp only [if_true]
    rw [hcast]
    exact hnd.symm
  · have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
    have hpos : 1 ≤ m.toNat := by omega
    have hcast : (((m.toNat - 1 : ℕ) : ℤ) + 1) = m := by
      have hsub : (m.toNat - 1) + 1 = m.toNat := Nat.sub_add_cancel hpos
      have := congrArg (fun k : ℕ => (k : ℤ)) hsub
      push_cast at this
      rw [this, hm_nat]
    refine ⟨(m.toNat - 1, (⟨d, hd⟩, false)), ?_⟩
    unfold shellMap
    simp only [Bool.false_eq_true, if_false]
    rw [hcast]
    exact hnd.symm

noncomputable def shellEquiv (k : ℕ) :
    S.ShellIdx k ≃ {n : ℤ × ℤ // n ∈ S.Ek k} := by
  refine Equiv.ofBijective
    (fun p : S.ShellIdx k => ⟨S.shellMap k p, S.shellMap_mem k p⟩) ?_
  constructor
  · intro p q hpq
    apply S.shellMap_inj k
    exact congrArg Subtype.val hpq
  · intro n
    obtain ⟨p, hp⟩ := S.shellMap_surj k n
    exact ⟨p, Subtype.ext hp⟩

lemma mem_Ek_iff_exists_shellMap (k : ℕ) (n : ℤ × ℤ) :
    n ∈ S.Ek k ↔ ∃ p : S.ShellIdx k, S.shellMap k p = n := by
  constructor
  · intro hn
    obtain ⟨p, hp⟩ := S.shellMap_surj k ⟨n, hn⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact S.shellMap_mem k p

theorem mem_Ek_unique {n : ℤ × ℤ} (hn : S.chamber n) (hn0 : n.2 ≠ 0) :
    ∃! k : ℕ, n ∈ S.Ek k := by
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · -- n₀ < 0
    obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_neg hn hneg
    rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only at ht huniq
    refine ⟨k, ?_, ?_⟩
    · change n ∈ S.Ek k
      rw [S.mem_Ek_iff]
      exact Or.inr ⟨m, hm, d, hd, ht.symm⟩
    · intro k' hk'
      rw [S.mem_Ek_iff] at hk'
      rcases hk' with ⟨m', hm', d', hd', h'⟩ | ⟨m', hm', d', hd', h'⟩
      · exfalso
        have hpos' := S.Mpow_second_pos k' hd'
        have h2 := congrArg Prod.snd h'
        simp only [scale] at h2
        have : (0 : ℤ) < m' * (S.Mpow k' d').2 := mul_pos hm' hpos'
        rw [← h2] at this
        omega
      · have ht' : scale m' (sig (S.Mpow k' d')) = n := h'.symm
        have heq := huniq (⟨m', hm'⟩, k', ⟨d', hd'⟩) ht'
        simpa using congrArg (fun t => t.2.1) heq
  · -- 0 < n₀
    obtain ⟨t, ht, huniq⟩ := S.ladder_decomp_pos hn hpos
    rcases t with ⟨⟨m, hm⟩, k, ⟨d, hd⟩⟩
    simp only [ladderPoint] at ht huniq
    refine ⟨k, ?_, ?_⟩
    · change n ∈ S.Ek k
      rw [S.mem_Ek_iff]
      exact Or.inl ⟨m, hm, d, hd, ht.symm⟩
    · intro k' hk'
      rw [S.mem_Ek_iff] at hk'
      rcases hk' with ⟨m', hm', d', hd', h'⟩ | ⟨m', hm', d', hd', h'⟩
      · have ht' : S.ladderPoint (⟨m', hm'⟩, k', ⟨d', hd'⟩) = n := by
          unfold ladderPoint
          simpa using h'.symm
        have heq := huniq (⟨m', hm'⟩, k', ⟨d', hd'⟩) ht'
        simpa using congrArg (fun t => t.2.1) heq
      · exfalso
        have hpos' := S.Mpow_second_pos k' hd'
        have h2 := congrArg Prod.snd h'
        simp only [scale, sig] at h2
        have : m' * (-(S.Mpow k' d').2) < 0 :=
          mul_neg_of_pos_of_neg hm' (by omega)
        rw [← h2] at this
        omega

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma summable_mterm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-6 : ℤ)) := by
  have h : Summable ((fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) ∘ (fun n : ℕ => n + 1)) :=
    Summable.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) summable_pow6 (by
      intro a b hab; exact Nat.succ.inj hab)
  refine h.congr (fun n => ?_)
  simp [Function.comp]

lemma tsum_mterm_eq_Z6 : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ)) = Z6 := by
  have h := Summable.tsum_eq_zero_add summable_pow6
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [h0, zero_add] at h
  calc (∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ))
      = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ (-6 : ℤ) := by
        congr 1; funext n; push_cast; ring
    _ = Z6 := h.symm

lemma w_shellMap' (k : ℕ) (p : S.ShellIdx k) :
    S.w (S.shellMap k p) = ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1 := by
  have hcast : (((p.1 : ℤ) + 1 : ℤ) : ℝ) = (p.1 : ℝ) + 1 := by push_cast; ring
  rw [S.w_shellMap k p, hcast]

lemma summable_prod_bool_of_nonneg {α : Type*} {f : α → ℝ}
    (hf : Summable f) (hnn : ∀ a, 0 ≤ f a) :
    Summable (fun p : α × Bool => f p.1) := by
  rw [summable_prod_of_nonneg (fun p => hnn p.1)]
  constructor
  · intro a
    exact Summable.of_finite
  · have h2 : ∀ a : α, (∑' b : Bool, f a) = 2 * f a := by
      intro a
      rw [tsum_bool]
      ring
    simp_rw [h2]
    exact Summable.mul_left 2 hf

lemma summable_shell_weight_index (k : ℕ) :
    Summable (fun p : S.ShellIdx k => S.w (S.shellMap k p)) := by
  have hf : (fun p : S.ShellIdx k => S.w (S.shellMap k p)) =
      (fun p : S.ShellIdx k => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
    funext p
    exact S.w_shellMap' k p
  rw [hf]
  let R := {d : ℤ × ℤ // S.Reduced d}
  let fprod : ℕ × R → ℝ := fun a => ((a.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w a.2.1
  have hnn : ∀ a : ℕ × R, 0 ≤ fprod a := by
    intro a
    apply mul_nonneg
    · rw [zpow_neg]; positivity
    · exact S.w_nonneg a.2
  have hprod : Summable fprod := by
    rw [summable_prod_of_nonneg hnn]
    simp only [fprod]
    constructor
    · intro n
      exact Summable.mul_left (((n : ℝ) + 1) ^ (-6 : ℤ)) S.summable_w
    · have hts : ∀ n : ℕ,
          (∑' d : R, (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.w d.1) =
          (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W := by
        intro n
        rw [tsum_mul_left]
        rfl
      simp_rw [hts]
      exact Summable.mul_right S.W summable_mterm
  have hleft : Summable (fun q : (ℕ × R) × Bool => fprod q.1) :=
    summable_prod_bool_of_nonneg hprod hnn
  let e : S.ShellIdx k ≃ (ℕ × R) × Bool := (Equiv.prodAssoc ℕ R Bool).symm
  have he := (Equiv.summable_iff (f := fun q : (ℕ × R) × Bool => fprod q.1) e).mpr hleft
  refine he.congr (fun p => ?_)
  simp [e, fprod, Equiv.prodAssoc]

lemma summable_shell_w (k : ℕ) :
    Summable (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1) := by
  have h := S.summable_shell_weight_index k
  have h' : Summable (fun p : S.ShellIdx k => S.w ((S.shellEquiv k p).1)) := by
    refine h.congr (fun p => ?_)
    rfl
  exact (Equiv.summable_iff (f := fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1)
    (S.shellEquiv k)).mp h'

/-- The constant shell mass `C_0 = 2 ζ(6) W`. -/
noncomputable def shellMass (k : ℕ) : ℝ :=
  ∑' n : {n : ℤ × ℤ // n ∈ S.Ek k}, S.w n.1

lemma shellMass_eq (k : ℕ) : S.shellMass k = 2 * Z6 * S.W := by
  unfold shellMass
  rw [← (S.shellEquiv k).tsum_eq (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => S.w n.1)]
  have hstep : (fun p : S.ShellIdx k => S.w ((S.shellEquiv k p).1)) =
      (fun p : S.ShellIdx k => S.w (S.shellMap k p)) := by
    funext p; rfl
  rw [hstep]
  simp_rw [S.w_shellMap']
  let R := {d : ℤ × ℤ // S.Reduced d}
  let f : S.ShellIdx k → ℝ := fun p => ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1
  have hsumm : Summable f := by
    refine (S.summable_shell_weight_index k).congr (fun p => ?_)
    exact S.w_shellMap' k p
  change (∑' p : S.ShellIdx k, f p) = 2 * Z6 * S.W
  rw [Summable.tsum_prod hsumm]
  have hinner : ∀ n : ℕ,
      (∑' q : R × Bool, f (n, q)) = 2 * (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W := by
    intro n
    have hq : Summable (fun q : R × Bool => f (n, q)) := hsumm.prod_factor n
    rw [Summable.tsum_prod hq]
    have hb : ∀ d : R, (∑' b : Bool, f (n, (d, b))) =
        2 * ((((n : ℝ) + 1) ^ (-6 : ℤ)) * S.w d.1) := by
      intro d
      rw [tsum_bool]
      simp only [f]
      ring
    simp_rw [hb]
    rw [tsum_mul_left, tsum_mul_left]
    simp only [W]
    ring
  rw [tsum_congr hinner]
  have hconst : (fun n : ℕ => 2 * (((n : ℝ) + 1) ^ (-6 : ℤ)) * S.W) =
      (fun n : ℕ => (2 * S.W) * (((n : ℝ) + 1) ^ (-6 : ℤ))) := by
    funext n; ring
  rw [hconst, tsum_mul_left, tsum_mterm_eq_Z6]
  ring

lemma C0_eq : 2 * Z6 * S.W = 2 * S.W * Z6 := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3

/-- Bounded twists on `ℤ²`. -/
def IsBoundedTwist (ε : ℤ × ℤ → ℝ) : Prop :=
  BddAbove (Set.range fun n => |ε n|)

/-- The sup norm `‖ε‖_∞` of a twist. -/
noncomputable def normInf (ε : ℤ × ℤ → ℝ) : ℝ := sSup (Set.range fun n => |ε n|)

lemma abs_le_normInf {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (n : ℤ × ℤ) :
    |ε n| ≤ normInf ε := le_csSup hε ⟨n, rfl⟩

lemma normInf_nonneg {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) : 0 ≤ normInf ε :=
  le_trans (abs_nonneg (ε 0)) (abs_le_normInf hε 0)

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Qr_zpow_eq_inv_cube (n : ℤ × ℤ) :
    S.Qr n ^ (-3 : ℤ) = 1 / (S.Qr n) ^ 3 := by
  simp [zpow_neg]

lemma tanh_pos_of_pos {T : ℝ} (hT : 0 < T) : 0 < Real.tanh T := by
  have hmem0 : Real.tanh 0 ∈ Set.Ioo (-1) 1 := by
    rw [Real.tanh_zero]
    norm_num
  have hmemT : Real.tanh T ∈ Set.Ioo (-1) 1 := by
    have := Real.abs_tanh_lt_one T
    exact abs_lt.mp this
  have hlt : Real.artanh (Real.tanh 0) < Real.artanh (Real.tanh T) := by
    rw [Real.artanh_tanh, Real.artanh_tanh]
    exact hT
  have := (Real.artanh_lt_artanh_iff hmem0 hmemT).mp hlt
  simpa [Real.tanh_zero] using this

lemma abs_rap_lt_tanh {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (h : |S.rap n| < T) :
    |S.r * (n.2 : ℝ) / (n.1 : ℝ)| < Real.tanh T := by
  have hn4 : 0 < (n.1 : ℝ) := S.chamber_n4_pos hn
  have hc := S.chamber_components_pos hn
  have hxmem : S.r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    constructor
    · rw [lt_div_iff₀ hn4]; linarith [hc.2]
    · rw [div_lt_iff₀ hn4]; linarith [hc.1]
  have htmem : Real.tanh T ∈ Set.Ioo (-1) 1 := abs_lt.mp (Real.abs_tanh_lt_one T)
  have hnegmem : -Real.tanh T ∈ Set.Ioo (-1) 1 := by
    constructor
    · linarith [htmem.2]
    · linarith [htmem.1]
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

lemma Qr_lower_of_rap_lt {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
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

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Qr_inv_cube_bound {n : ℤ × ℤ} (hn : S.chamber n) {T : ℝ}
    (hT : 0 < T) (h : |S.rap n| < T) :
    S.Qr n ^ (-3 : ℤ) ≤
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
    have hr1 := S.one_lt_r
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
  have hstep1 : S.Qr n ^ (-3 : ℤ) ≤
      1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 := by
    rw [S.Qr_zpow_eq_inv_cube]
    exact one_div_le_one_div_of_le hbasepos hQ3
  have hstep2 : 1 / ((1 - (Real.tanh T) ^ 2) * (n.1 : ℝ) ^ 2) ^ 3 ≤
      (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
        ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
    have habs1 : |(n.1 : ℝ)| = (n.1 : ℝ) := abs_of_pos hn1
    rw [habs1]
    have hfun2 : 1 / (1 + (n.1 : ℝ)) ^ 3 ≤ 1 / (1 + |(n.2 : ℝ)|) ^ 3 := by
      have hbase2 : 0 < 1 + |(n.2 : ℝ)| := by positivity
      have hle : (1 + |(n.2 : ℝ)|) ^ 3 ≤ (1 + (n.1 : ℝ)) ^ 3 := by
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
      exact one_div_le_one_div_of_le (pow_pos hbase2 3) hle
    have hprod : (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + (n.1 : ℝ)) ^ 3) ≤
        (1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3) := by
      apply mul_le_mul_of_nonneg_left hfun2
      positivity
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
          apply mul_le_mul_of_nonneg_left hinv
          positivity
      _ = (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            (1 / (1 + (n.1 : ℝ)) ^ 6) := by ring
      _ ≤ (64 / (1 - (Real.tanh T) ^ 2) ^ 3) *
            ((1 / (1 + (n.1 : ℝ)) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← hsq]
          exact hprod
  exact le_trans hstep1 hstep2

lemma summable_phi_base {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then S.Qr n ^ (-3 : ℤ) else 0) := by
  let C : ℝ := 64 / (1 - (Real.tanh T) ^ 2) ^ 3
  have hcpos : 0 < 1 - (Real.tanh T) ^ 2 := by
    have := Real.abs_tanh_lt_one T
    rw [abs_lt] at this
    nlinarith
  have hC : 0 ≤ C := by positivity
  have hmaj : Summable (fun n : ℤ × ℤ =>
      C * ((1 / (1 + |(n.1 : ℝ)|) ^ 3) * (1 / (1 + |(n.2 : ℝ)|) ^ 3))) :=
    Summable.mul_left C summable_hfun_prod
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      have hQpos : 0 < S.Qr n := S.Qr_pos hn.1
      rw [S.Qr_zpow_eq_inv_cube]
      positivity
    · simp [hn]
  · by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      exact S.Qr_inv_cube_bound hn.1 hT hn.2
    · simp only [if_neg hn]
      have h1 := hfun_pos n.1
      have h2 := hfun_pos n.2
      positivity

lemma summable_phi {T : ℝ} (hT : 0 < T) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then ε n * S.Qr n ^ (-3 : ℤ) else 0) := by
  have hbase := S.summable_phi_base hT
  refine Summable.of_norm_bounded (g := fun n : ℤ × ℤ =>
    normInf ε * (if S.chamber n ∧ |S.rap n| < T then S.Qr n ^ (-3 : ℤ) else 0)) ?_ ?_
  · exact Summable.mul_left (normInf ε) hbase
  · intro n
    by_cases hn : S.chamber n ∧ |S.rap n| < T
    · simp only [if_pos hn]
      rw [Real.norm_eq_abs, abs_mul]
      have hQpos := S.Qr_pos hn.1
      have hQp : 0 < S.Qr n ^ (-3 : ℤ) := by
        rw [S.Qr_zpow_eq_inv_cube]; positivity
      have hεle := abs_le_normInf hε n
      rw [abs_of_pos hQp]
      exact mul_le_mul_of_nonneg_right hεle hQp.le
    · simp [hn]

lemma summable_axis {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => normInf ε * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
  · exact Summable.mul_left (normInf ε) summable_pow6
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have hle := abs_le_normInf hε ((m : ℤ), 0)
    calc (m : ℝ) ^ (-6 : ℤ) * |ε ((m : ℤ), 0)|
        ≤ (m : ℝ) ^ (-6 : ℤ) * normInf ε :=
          mul_le_mul_of_nonneg_left hle (pow6_term_nonneg m)
      _ = normInf ε * (m : ℝ) ^ (-6 : ℤ) := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ### The ladder sums `g_O`, `c_O`, `G_ε`, `Σ_ε` and `Φ` -/

noncomputable def aEta : ℝ := 2 * Z6 * S.W / S.Delta

lemma aEta_pos : 0 < S.aEta := by
  unfold aEta
  have hW := S.W_pos
  have hZ := Z6_pos
  have hD := S.Delta_pos
  positivity

noncomputable def g (ε : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
    (ε (scale (m : ℤ) (S.Mpow k d)) +
      ε (scale (m : ℤ) (sig (S.Mpow k d))))

lemma summable_g_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
    (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) ?_ ?_
  · exact Summable.mul_left (2 * normInf ε) summable_pow6
  · intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have h1 := abs_le_normInf hε (scale (m : ℤ) (S.Mpow k d))
    have h2 := abs_le_normInf hε (scale (m : ℤ) (sig (S.Mpow k d)))
    have habs : |ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d)))| ≤ 2 * normInf ε := by
      calc |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ |ε (scale (m : ℤ) (S.Mpow k d))| +
            |ε (scale (m : ℤ) (sig (S.Mpow k d)))| := abs_add_le _ _
        _ ≤ normInf ε + normInf ε := add_le_add h1 h2
        _ = 2 * normInf ε := by ring
    calc (m : ℝ) ^ (-6 : ℤ) *
          |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
        ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
          mul_le_mul_of_nonneg_left habs (pow6_term_nonneg m)
      _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring

lemma g_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    |S.g ε d k| ≤ 2 * Z6 * normInf ε := by
  unfold g
  have hsumm := S.summable_g_term hε d k
  have habs : Summable (fun m : ℕ => |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|) := hsumm.abs
  have hnorm : |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  have hterm : ∀ m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have h1 := abs_le_normInf hε (scale (m : ℤ) (S.Mpow k d))
    have h2 := abs_le_normInf hε (scale (m : ℤ) (sig (S.Mpow k d)))
    have habs2 : |ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d)))| ≤ 2 * normInf ε := by
      calc |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))|
          ≤ |ε (scale (m : ℤ) (S.Mpow k d))| +
            |ε (scale (m : ℤ) (sig (S.Mpow k d)))| := abs_add_le _ _
        _ ≤ normInf ε + normInf ε := add_le_add h1 h2
        _ = 2 * normInf ε := by ring
    calc (m : ℝ) ^ (-6 : ℤ) *
          |ε (scale (m : ℤ) (S.Mpow k d)) +
            ε (scale (m : ℤ) (sig (S.Mpow k d)))| 
        ≤ (m : ℝ) ^ (-6 : ℤ) * (2 * normInf ε) :=
          mul_le_mul_of_nonneg_left habs2 (pow6_term_nonneg m)
      _ = (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hsum_le : (∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
      (ε (scale (m : ℤ) (S.Mpow k d)) +
        ε (scale (m : ℤ) (sig (S.Mpow k d))))|)
      ≤ (∑' m : ℕ, (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) :=
    Summable.tsum_le_tsum hterm habs (Summable.mul_left (2 * normInf ε) summable_pow6)
  have hval : (∑' m : ℕ, (2 * normInf ε) * (m : ℝ) ^ (-6 : ℤ)) =
      (2 * normInf ε) * Z6 := by
    rw [tsum_mul_left]
    rfl
  calc |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
        (ε (scale (m : ℤ) (S.Mpow k d)) +
          ε (scale (m : ℤ) (sig (S.Mpow k d))))|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) *
        (ε (scale (m : ℤ) (S.Mpow k d)) +
          ε (scale (m : ℤ) (sig (S.Mpow k d))))| := hnorm
    _ ≤ (2 * normInf ε) * Z6 := by rw [← hval]; exact hsum_le
    _ = 2 * Z6 * normInf ε := by ring

noncomputable def c (ε : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (K : ℕ) : ℝ :=
  ((K : ℝ)⁻¹) * ∑ k ∈ Finset.range K, S.g ε d k

lemma c_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (K : ℕ) :
    |S.c ε d K| ≤ 2 * Z6 * normInf ε := by
  let B := 2 * Z6 * normInf ε
  have hB_nonneg : 0 ≤ B := by
    have := normInf_nonneg hε
    have hZ := Z6_pos
    positivity
  have hgB : ∀ k : ℕ, |S.g ε d k| ≤ B := fun k => S.g_bound hε d k
  have hsum_abs : |∑ k ∈ Finset.range K, S.g ε d k| ≤ (K : ℝ) * B := by
    calc |∑ k ∈ Finset.range K, S.g ε d k|
        ≤ ∑ k ∈ Finset.range K, |S.g ε d k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, B := Finset.sum_le_sum (fun k _ => hgB k)
      _ = (K : ℝ) * B := by simp
  by_cases hK : K = 0
  · subst hK
    unfold c
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
    exact hB_nonneg
  · have hKpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hK
    unfold c
    rw [abs_mul, abs_inv, abs_of_nonneg hKpos.le]
    calc ((K : ℝ)⁻¹) * |∑ k ∈ Finset.range K, S.g ε d k|
        ≤ ((K : ℝ)⁻¹) * ((K : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = B := by field_simp [ne_of_gt hKpos]

/-- The shell sum `G_ε(k) = Σ_O w_O g_O(k)`. -/
noncomputable def G (ε : ℤ × ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k

lemma summable_G_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * S.g ε d.1 k) := by
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by
    have := normInf_nonneg hε; have := Z6_pos; positivity
  refine Summable.of_norm_bounded (g := fun d : {d : ℤ × ℤ // S.Reduced d} => B * S.w d.1) ?_ ?_
  · exact Summable.mul_left B S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hg := S.g_bound hε d.1 k
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.g ε d.1 k| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hg hw
      _ = B * S.w d.1 := by ring

lemma G_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    |S.G ε k| ≤ S.aEta * S.Delta * normInf ε := by
  unfold G
  have hsumm := S.summable_G_term hε k
  have habs := hsumm.abs
  have hnorm : |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| ≤ B * S.w d.1 := by
    intro d
    rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hg := S.g_bound hε d.1 k
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.g ε d.1 k| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hg hw
      _ = B * S.w d.1 := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left B S.summable_w)
  have hval : (∑' d : {d : ℤ × ℤ // S.Reduced d}, B * S.w d.1) = B * S.W := by
    rw [tsum_mul_left]; rfl
  calc |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.g ε d.1 k|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.g ε d.1 k| := hnorm
    _ ≤ B * S.W := by rw [← hval]; exact hsum_le
    _ = S.aEta * S.Delta * normInf ε := by
        unfold aEta
        unfold B
        field_simp [ne_of_gt S.Delta_pos]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The normalised ladder sum `Σ_ε(K) = Δ⁻¹ Σ_O w_O c_O(K)`. -/
noncomputable def SigmaEps (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  S.Delta⁻¹ * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K

lemma summable_sigma_term {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * S.c ε d.1 K) := by
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  refine Summable.of_norm_bounded (g := fun d : {d : ℤ × ℤ // S.Reduced d} => B * S.w d.1) ?_ ?_
  · exact Summable.mul_left B S.summable_w
  · intro d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hc := S.c_bound hε d.1 K
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.c ε d.1 K| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hc hw
      _ = B * S.w d.1 := by ring

lemma SigmaEps_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (K : ℕ) :
    |S.SigmaEps ε K| ≤ S.aEta * normInf ε := by
  unfold SigmaEps
  have hsumm := S.summable_sigma_term hε K
  have habs := hsumm.abs
  have hnorm : |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K|
      ≤ ∑' d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.c ε d.1 K| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  let B := 2 * Z6 * normInf ε
  have hB : 0 ≤ B := by have := normInf_nonneg hε; have := Z6_pos; positivity
  have hterm : ∀ d : {d : ℤ × ℤ // S.Reduced d}, |S.w d.1 * S.c ε d.1 K| ≤ B * S.w d.1 := by
    intro d
    rw [abs_mul, abs_of_nonneg (S.w_nonneg d)]
    have hc := S.c_bound hε d.1 K
    have hw := S.w_nonneg d
    calc S.w d.1 * |S.c ε d.1 K| ≤ S.w d.1 * B :=
          mul_le_mul_of_nonneg_left hc hw
      _ = B * S.w d.1 := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left B S.summable_w)
  have hval : (∑' d : {d : ℤ × ℤ // S.Reduced d}, B * S.w d.1) = B * S.W := by
    rw [tsum_mul_left]; rfl
  have hDelta_inv : 0 ≤ S.Delta⁻¹ := inv_nonneg.mpr S.Delta_pos.le
  calc |S.Delta⁻¹ * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K|
      = S.Delta⁻¹ * |∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 K| := by
        rw [abs_mul, abs_of_nonneg hDelta_inv]
    _ ≤ S.Delta⁻¹ * (B * S.W) := mul_le_mul_of_nonneg_left
        (le_trans hnorm (by rw [← hval]; exact hsum_le)) hDelta_inv
    _ = S.aEta * normInf ε := by
        unfold aEta B
        field_simp [ne_of_gt S.Delta_pos]

/-- The twisted staircase sum `Φ_C(T;ε)`. -/
noncomputable def Phi (T : ℝ) (ε : ℤ × ℤ → ℝ) : ℝ :=
  ∑' n : ℤ × ℤ,
    if S.chamber n ∧ |S.rap n| < T then ε n * S.Qr n ^ (-3 : ℤ) else 0

/-- The axis contribution `A_ε = Σ_{n₄≥1} ε(n₄,0) n₄⁻⁶`. -/
noncomputable def axis (ε : ℤ × ℤ → ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)

lemma axis_bound {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    |axis ε| ≤ Z6 * normInf ε := by
  unfold axis
  have hsumm := summable_axis hε
  have habs := hsumm.abs
  have hnorm : |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm habs
  have hterm : ∀ m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ normInf ε * (m : ℝ) ^ (-6 : ℤ) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow6_term_nonneg m)]
    have hle := abs_le_normInf hε ((m : ℤ), 0)
    calc (m : ℝ) ^ (-6 : ℤ) * |ε ((m : ℤ), 0)|
        ≤ (m : ℝ) ^ (-6 : ℤ) * normInf ε :=
          mul_le_mul_of_nonneg_left hle (pow6_term_nonneg m)
      _ = normInf ε * (m : ℝ) ^ (-6 : ℤ) := by ring
  have hsum_le := Summable.tsum_le_tsum hterm habs (Summable.mul_left (normInf ε) summable_pow6)
  have hval : (∑' m : ℕ, normInf ε * (m : ℝ) ^ (-6 : ℤ)) = normInf ε * Z6 := by
    rw [tsum_mul_left]; rfl
  calc |∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)|
      ≤ ∑' m : ℕ, |(m : ℝ) ^ (-6 : ℤ) * ε ((m : ℤ), 0)| := hnorm
    _ ≤ normInf ε * Z6 := by rw [← hval]; exact hsum_le
    _ = Z6 * normInf ε := by ring

end Setup
end TwistedOpen3

namespace TwistedOpen3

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

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma g_eq_shift {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    S.g ε d k = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-6 : ℤ) *
      (ε (scale ((n : ℤ) + 1) (S.Mpow k d)) +
        ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d)))) := by
  unfold g
  have h := Summable.tsum_eq_zero_add (S.summable_g_term hε d k)
  have hw0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) = 0 := by norm_num
  rw [hw0, zero_mul, zero_add] at h
  rw [h]
  congr 1
  funext n
  have hcast1 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by omega
  have hcast2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]

lemma shell_sum_eq_G {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    (∑' n : {n : ℤ × ℤ // n ∈ S.Ek k}, ε n.1 * S.w n.1) = S.G ε k := by
  let R := {d : ℤ × ℤ // S.Reduced d}
  let F : S.ShellIdx k → ℝ := fun p =>
    ε (S.shellMap k p) * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)
  have hw : Summable (fun p : S.ShellIdx k =>
      ((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1) := by
    refine (S.summable_shell_weight_index k).congr (fun p => ?_)
    exact S.w_shellMap' k p
  have hF : Summable F := by
    refine Summable.of_norm_bounded (g := fun p : S.ShellIdx k =>
      normInf ε * (((p.1 : ℝ) + 1) ^ (-6 : ℤ) * S.w p.2.1.1)) ?_ ?_
    · exact Summable.mul_left (normInf ε) hw
    · intro p
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_mul]
      have hnonneg : 0 ≤ (((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1.1 := by
        apply mul_nonneg
        · rw [zpow_neg]; positivity
        · exact S.w_nonneg p.2.1
      rw [abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right (abs_le_normInf hε _) hnonneg
  -- rewrite LHS through the shell equivalence
  rw [← (S.shellEquiv k).tsum_eq (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
    ε n.1 * S.w n.1)]
  have hstep : (fun p : S.ShellIdx k =>
      ε ((S.shellEquiv k p).1) * S.w ((S.shellEquiv k p).1)) = F := by
    funext p
    have hval : ((S.shellEquiv k p).1) = S.shellMap k p := rfl
    dsimp [F]
    rw [hval, S.w_shellMap' k p]
  rw [hstep]
  rw [Summable.tsum_prod hF]
  have hinner : ∀ n : ℕ, (∑' q : R × Bool, F (n, q)) =
      ∑' d : R, (((n : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1) *
        (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
          ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1)))) := by
    intro n
    have hq := hF.prod_factor n
    rw [Summable.tsum_prod hq]
    apply tsum_congr
    intro d
    rw [tsum_bool]
    dsimp [F, shellMap]
    push_cast
    ring
  rw [tsum_congr hinner]
  -- define H and prove summability
  let H : ℕ → R → ℝ := fun n d =>
    (((n : ℝ) + 1) ^ (-6 : ℤ) * S.w d.1) *
      (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
        ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1))))
  have hH : Summable (Function.uncurry H) := by
    have hprod : Summable (fun p : ℕ × R =>
        (((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by
      refine summable_mul_prod_nonneg summable_mterm S.summable_w ?_ ?_
      · intro n; rw [zpow_neg]; positivity
      · intro d; exact S.w_nonneg d
    have hnonneg_prod : ∀ p : ℕ × R,
        0 ≤ ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by
      intro p
      apply mul_nonneg
      · rw [zpow_neg]; positivity
      · exact S.w_nonneg p.2
    refine Summable.of_norm_bounded (g := fun p : ℕ × R =>
      (2 * normInf ε) * ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1)) ?_ ?_
    · exact Summable.mul_left (2 * normInf ε) hprod
    · intro p
      rw [Real.norm_eq_abs]
      dsimp [Function.uncurry, H]
      rw [abs_mul, abs_of_nonneg (hnonneg_prod p)]
      have h1 := abs_le_normInf hε (scale (((p.1 : ℤ) + 1)) (S.Mpow k p.2.1))
      have h2 := abs_le_normInf hε (scale (((p.1 : ℤ) + 1)) (sig (S.Mpow k p.2.1)))
      have habs : |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
          ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| ≤ 2 * normInf ε := by
        calc |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
              ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))|
            ≤ |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1))| +
              |ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| := abs_add_le _ _
          _ ≤ normInf ε + normInf ε := add_le_add h1 h2
          _ = 2 * normInf ε := by ring
      calc ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) *
            |ε (scale ((p.1 : ℤ) + 1) (S.Mpow k p.2.1)) +
              ε (scale ((p.1 : ℤ) + 1) (sig (S.Mpow k p.2.1)))| 
          ≤ ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) * (2 * normInf ε) :=
            mul_le_mul_of_nonneg_left habs (hnonneg_prod p)
        _ = (2 * normInf ε) * ((((p.1 : ℝ) + 1) ^ (-6 : ℤ)) * S.w p.2.1) := by ring
  rw [← Summable.tsum_comm hH]
  have hgd : ∀ d : R, (∑' n : ℕ, H n d) = S.w d.1 * S.g ε d.1 k := by
    intro d
    rw [S.g_eq_shift hε d.1 k]
    have hfun : (fun n : ℕ => H n d) = fun n : ℕ =>
        S.w d.1 * (((n : ℝ) + 1) ^ (-6 : ℤ) *
          (ε (scale ((n : ℤ) + 1) (S.Mpow k d.1)) +
            ε (scale ((n : ℤ) + 1) (sig (S.Mpow k d.1))))) := by
      funext n; dsimp [H]; ring
    rw [hfun, tsum_mul_left]
  simp_rw [hgd]
  rfl

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma w_eq_zpow (n : ℤ × ℤ) : S.w n = S.Qr n ^ (-3 : ℤ) := by
  unfold w
  simp [zpow_neg]

lemma w_nonneg_of_chamber {n : ℤ × ℤ} (hn : S.chamber n) : 0 ≤ S.w n := by
  unfold w
  have h := S.Qr_pos hn
  positivity

lemma rap_scale {m : ℤ} (hm : 0 < m) (n : ℤ × ℤ) :
    S.rap (scale m n) = S.rap n := by
  unfold rap scale
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hratio : S.r * ((m : ℝ) * (n.2 : ℝ)) / ((m : ℝ) * (n.1 : ℝ)) =
      S.r * (n.2 : ℝ) / (n.1 : ℝ) := by
    by_cases h1 : (n.1 : ℝ) = 0
    · simp [h1]
    · field_simp [hmR, h1]
  rw [hratio]

lemma abs_rap_Ek {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    ∃ d : ℤ × ℤ, S.Reduced d ∧ |S.rap n| = S.rap d + (k : ℝ) * S.Delta := by
  rw [S.mem_Ek_iff] at hn
  rcases hn with ⟨m, hm, d, hd, hnd⟩ | ⟨m, hm, d, hd, hnd⟩
  · refine ⟨d, hd, ?_⟩
    rw [hnd, S.rap_scale hm (S.Mpow k d), S.rap_Mpow k (S.reduced_chamber hd)]
    have hpos : 0 < S.rap d + (k : ℝ) * S.Delta := by
      have h1 := S.reduced_rap_pos hd
      have h2 := S.Delta_pos
      positivity
    rw [abs_of_pos hpos]
  · refine ⟨d, hd, ?_⟩
    rw [hnd, S.rap_scale hm (sig (S.Mpow k d))]
    have hch := S.chamber_Mpow k (S.reduced_chamber hd)
    rw [S.rap_sig hch, S.rap_Mpow k (S.reduced_chamber hd)]
    have hpos : 0 < S.rap d + (k : ℝ) * S.Delta := by
      have h1 := S.reduced_rap_pos hd
      have h2 := S.Delta_pos
      positivity
    rw [abs_neg, abs_of_pos hpos]

lemma abs_rap_Ek_bounds {k : ℕ} {n : ℤ × ℤ} (hn : n ∈ S.Ek k) :
    (k : ℝ) * S.Delta < |S.rap n| ∧ |S.rap n| ≤ ((k : ℝ) + 1) * S.Delta := by
  obtain ⟨d, hd, heq⟩ := S.abs_rap_Ek hn
  rw [heq]
  have h1 := S.reduced_rap_pos hd
  have h2 := S.reduced_rap_le hd
  have hΔ := S.Delta_pos
  constructor <;> nlinarith

lemma summable_shell_eps_w {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (fun n : {n : ℤ × ℤ // n ∈ S.Ek k} => ε n.1 * S.w n.1) := by
  refine Summable.of_norm_bounded (g := fun n : {n : ℤ × ℤ // n ∈ S.Ek k} =>
    normInf ε * S.w n.1) ?_ ?_
  · exact Summable.mul_left (normInf ε) (S.summable_shell_w k)
  · intro n
    rw [Real.norm_eq_abs, abs_mul]
    have hwn : 0 ≤ S.w n.1 := S.w_nonneg_of_chamber (S.chamber_of_Ek n.2)
    rw [abs_of_nonneg hwn]
    exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n.1) hwn

lemma summable_cut_w {T : ℝ} (hT : 0 < T) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    Summable (fun n : ℤ × ℤ =>
      if S.chamber n ∧ |S.rap n| < T then ε n * S.w n else 0) := by
  have h := S.summable_phi hT hε
  refine h.congr (fun n => ?_)
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
    rw [S.w_eq_zpow]
  · simp [hn]

end Setup
end TwistedOpen3

namespace TwistedOpen3

/-- The equivalence `ℕ ≃ {m : ℕ // 0 < m}`, `n ↦ n+1`. -/
def natSuccEquiv : ℕ ≃ {m : ℕ // 0 < m} where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := m.1 - 1
  left_inv n := by simp
  right_inv m := by
    apply Subtype.ext
    have h1 : 1 ≤ m.1 := m.2
    exact Nat.sub_add_cancel h1

end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The axis contribution written as a sum over `ℤ²`. -/
noncomputable def axisTerm (ε : ℤ × ℤ → ℝ) (n : ℤ × ℤ) : ℝ :=
  if S.chamber n ∧ n.2 = 0 then ε n * S.Qr n ^ (-3 : ℤ) else 0

noncomputable def axisEquiv :
    {m : ℕ // 0 < m} ≃ {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} where
  toFun m := ⟨((m.1 : ℤ), 0), by
    constructor
    · unfold chamber
      simp only [Int.cast_zero, abs_zero, mul_zero]
      exact_mod_cast m.2
    · rfl⟩
  invFun n := ⟨n.1.1.toNat, by
    have hpos : (0 : ℝ) < (n.1.1 : ℝ) := S.chamber_n4_pos n.2.1
    have hZ : (0 : ℤ) < n.1.1 := by exact_mod_cast hpos
    omega⟩
  left_inv m := by
    apply Subtype.ext
    have hm : (0 : ℤ) < (m.1 : ℤ) := by exact_mod_cast m.2
    simp only
    have h := Int.toNat_of_nonneg (a := (m.1 : ℤ)) hm.le
    omega
  right_inv n := by
    apply Subtype.ext
    have hpos : (0 : ℤ) < n.1.1 := by
      have := S.chamber_n4_pos n.2.1
      exact_mod_cast this
    ext
    · simp only
      exact Int.toNat_of_nonneg hpos.le
    · simp only
      exact n.2.2.symm

lemma axisTerm_eq_indicator (ε : ℤ × ℤ → ℝ) :
    S.axisTerm ε = ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0}.indicator
      (fun n => ε n * S.Qr n ^ (-3 : ℤ))) := by
  funext n
  unfold axisTerm
  by_cases hn : S.chamber n ∧ n.2 = 0
  · have hmem : n ∈ ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ)) := hn
    simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
  · have hnot : n ∉ ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ)) := hn
    simp only [Set.indicator_apply, if_neg hn, if_neg hnot]

lemma axisEquiv_term (ε : ℤ × ℤ → ℝ) (m : {m : ℕ // 0 < m}) :
    ε ((S.axisEquiv m).1) * S.Qr ((S.axisEquiv m).1) ^ (-3 : ℤ) =
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0)) := by
  have hval : (S.axisEquiv m).1 = ((m.1 : ℤ), 0) := rfl
  rw [hval]
  have hQ : S.Qr (((m.1 : ℤ)), 0) = (m.1 : ℝ) ^ 2 := by
    unfold Qr
    push_cast
    ring
  have hQz : S.Qr (((m.1 : ℤ)), 0) = (m.1 : ℝ) ^ (2 : ℤ) := by
    rw [hQ]
    exact (zpow_natCast (m.1 : ℝ) 2).symm
  rw [hQz, ← zpow_mul]
  norm_num
  ring

lemma axis_eq_tsum_axisTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    (∑' n : ℤ × ℤ, S.axisTerm ε n) = axis ε := by
  have hind : S.axisTerm ε = ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0}.indicator
      (fun n => ε n * S.Qr n ^ (-3 : ℤ))) := S.axisTerm_eq_indicator ε
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | S.chamber n ∧ n.2 = 0} : Set (ℤ × ℤ))
    (fun n => ε n * S.Qr n ^ (-3 : ℤ))]
  change (∑' x : {x : ℤ × ℤ // S.chamber x ∧ x.2 = 0},
    ε x.1 * S.Qr x.1 ^ (-3 : ℤ)) = axis ε
  rw [← (S.axisEquiv).tsum_eq
    (fun x : {x : ℤ × ℤ // S.chamber x ∧ x.2 = 0} => ε x.1 * S.Qr x.1 ^ (-3 : ℤ))]
  rw [tsum_congr (fun m : {m : ℕ // 0 < m} => S.axisEquiv_term ε m)]
  rw [← (natSuccEquiv).tsum_eq (fun m : {m : ℕ // 0 < m} =>
    (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0)))]
  have h := Summable.tsum_eq_zero_add (summable_axis hε)
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) * ε (((0 : ℕ) : ℤ), 0) = 0 := by
    norm_num
  rw [h0, zero_add] at h
  have hcongr : (fun n : ℕ => (((natSuccEquiv n).1 : ℝ) ^ (-6 : ℤ)) *
      ε (((natSuccEquiv n).1 : ℤ), 0)) =
      fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        ε ((((n + 1 : ℕ)) : ℤ), 0) := by
    funext n; rfl
  rw [hcongr]
  exact h.symm

lemma summable_axisTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Summable (S.axisTerm ε) := by
  have hg := summable_axis hε
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      ε ((((n + 1 : ℕ)) : ℤ), 0)) :=
    Summable.comp_injective (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) * ε (((m : ℤ)), 0))
      hg (by intro a b hab; exact Nat.succ.inj hab)
  have hpos : Summable (fun m : {m : ℕ // 0 < m} =>
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) := by
    have hcomp : Summable ((fun m : {m : ℕ // 0 < m} =>
        (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) ∘ natSuccEquiv) := by
      refine hshift.congr (fun n => ?_)
      simp [Function.comp, natSuccEquiv]
    exact (Equiv.summable_iff (f := fun m : {m : ℕ // 0 < m} =>
      (((m.1 : ℝ) ^ (-6 : ℤ)) * ε (((m.1 : ℤ)), 0))) (natSuccEquiv)).mp hcomp
  have hsub : Summable (fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
      ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) := by
    have hcomp : Summable ((fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
        ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) ∘ S.axisEquiv) := by
      refine hpos.congr (fun m => ?_)
      exact (S.axisEquiv_term ε m).symm
    exact (Equiv.summable_iff (f := fun n : {n : ℤ × ℤ // S.chamber n ∧ n.2 = 0} =>
      ε n.1 * S.Qr n.1 ^ (-3 : ℤ)) (S.axisEquiv)).mp hcomp
  have hind := (summable_subtype_iff_indicator (f := fun n : ℤ × ℤ => ε n * S.Qr n ^ (-3 : ℤ))
    (s := {n : ℤ × ℤ | S.chamber n ∧ n.2 = 0})).mp hsub
  exact hind.congr (fun n => by
    rw [← S.axisTerm_eq_indicator ε])

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

noncomputable def shellTerm (ε : ℤ × ℤ → ℝ) (k : ℕ) (n : ℤ × ℤ) : ℝ :=
  if n ∈ S.Ek k then ε n * S.w n else 0

lemma summable_shellTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    Summable (S.shellTerm ε k) := by
  have hsub := S.summable_shell_eps_w hε k
  have hind := (summable_subtype_iff_indicator
    (f := fun n : ℤ × ℤ => ε n * S.w n) (s := {n : ℤ × ℤ | n ∈ S.Ek k})).mp ?_
  · refine hind.congr (fun n => ?_)
    unfold shellTerm
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  · exact hsub

lemma tsum_shellTerm {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (k : ℕ) :
    (∑' n : ℤ × ℤ, S.shellTerm ε k n) = S.G ε k := by
  have hind : S.shellTerm ε k = ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator
      (fun n => ε n * S.w n)) := by
    funext n
    unfold shellTerm
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ))
    (fun n => ε n * S.w n)]
  exact S.shell_sum_eq_G hε k

/-- `N = ⌊T/Δ⌋` (as a natural number). -/
noncomputable def Nshell (T : ℝ) : ℕ := (Int.floor (T / S.Delta)).toNat

lemma Nshell_spec {T : ℝ} (hT : 0 < T) :
    (S.Nshell T : ℝ) * S.Delta ≤ T ∧
      T < ((S.Nshell T : ℝ) + 1) * S.Delta := by
  let q := T / S.Delta
  have hq : 0 ≤ q := by
    unfold q
    exact div_nonneg hT.le S.Delta_pos.le
  have hfl : 0 ≤ Int.floor q := Int.floor_nonneg.mpr hq
  have hcast : ((S.Nshell T : ℕ) : ℤ) = Int.floor q := by
    unfold Nshell
    exact Int.toNat_of_nonneg hfl
  have hcastR : (S.Nshell T : ℝ) = (Int.floor q : ℝ) := by
    rw [← hcast]
    push_cast
    ring
  have hqmul : q * S.Delta = T := by
    unfold q
    field_simp [ne_of_gt S.Delta_pos]
  constructor
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le q) S.Delta_pos.le
    rw [hqmul, ← hcastR] at h
    exact h
  · have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one q) S.Delta_pos
    rw [hqmul, ← hcastR] at h
    exact h

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

noncomputable def cutTerm (ε : ℤ × ℤ → ℝ) (T : ℝ) (n : ℤ × ℤ) : ℝ :=
  if S.chamber n ∧ |S.rap n| < T then ε n * S.w n else 0

lemma Phi_eq_tsum_cut (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    S.Phi T ε = ∑' n : ℤ × ℤ, S.cutTerm ε T n := by
  unfold Phi cutTerm
  apply tsum_congr
  intro n
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
    rw [S.w_eq_zpow]
  · simp [hn]

lemma summable_shellW (k : ℕ) :
    Summable (fun n : ℤ × ℤ => if n ∈ S.Ek k then S.w n else 0) := by
  have hsub := (summable_subtype_iff_indicator
    (f := fun n : ℤ × ℤ => S.w n) (s := {n : ℤ × ℤ | n ∈ S.Ek k})).mp ?_
  · refine hsub.congr (fun n => ?_)
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  · have h := S.summable_shell_w k
    exact h

lemma tsum_shellW (k : ℕ) :
    (∑' n : ℤ × ℤ, (if n ∈ S.Ek k then S.w n else 0)) = S.shellMass k := by
  have hind : (fun n : ℤ × ℤ => if n ∈ S.Ek k then S.w n else 0) =
      ({n : ℤ × ℤ | n ∈ S.Ek k}.indicator (fun n => S.w n)) := by
    funext n
    by_cases hn : n ∈ S.Ek k
    · have hmem : n ∈ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_pos hn, if_pos hmem]
    · have hnot : n ∉ ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ)) := hn
      simp only [Set.indicator_apply, if_neg hn, if_neg hnot]
  rw [hind, ← tsum_subtype ({n : ℤ × ℤ | n ∈ S.Ek k} : Set (ℤ × ℤ))
    (fun n => S.w n)]
  rfl

lemma shell_diff_pointwise_lt {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    (hT : 0 < T) {N : ℕ} (hlo : (N : ℝ) * S.Delta < T)
    (hhi : T < ((N : ℝ) + 1) * S.Delta) (n : ℤ × ℤ) :
    |S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n|
      ≤ normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
  by_cases hnch : S.chamber n
  · by_cases hn0 : n.2 = 0
    · have hrap0 : S.rap n = 0 := by
        unfold rap
        rw [hn0]
        simp
      have hcut : S.cutTerm ε T n = ε n * S.w n := by
        unfold cutTerm
        rw [if_pos ⟨hnch, by rw [hrap0, abs_zero]; exact hT⟩]
      have haxis : S.axisTerm ε n = ε n * S.w n := by
        unfold axisTerm
        rw [if_pos ⟨hnch, hn0⟩, S.w_eq_zpow]
      have hshell0 : ∀ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
        intro k hk
        unfold shellTerm
        have hnot : n ∉ S.Ek k := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
        rw [if_neg hnot]
      have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
        Finset.sum_eq_zero hshell0
      have hind0 : n ∉ S.Ek N := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
      rw [hcut, haxis, hsum0, if_neg hind0]
      simp
    · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hnch hn0
      have hshellk : ∀ k : ℕ, S.shellTerm ε k n =
          if k = k0 then ε n * S.w n else 0 := by
        intro k
        unfold shellTerm
        by_cases h : k = k0
        · subst h
          rw [if_pos hk0, if_pos rfl]
        · have hnot : n ∉ S.Ek k := fun hmem => h (huniq k hmem)
          rw [if_neg hnot, if_neg h]
      have hsum : ∑ k ∈ Finset.range N, S.shellTerm ε k n =
          if k0 < N then ε n * S.w n else 0 := by
        by_cases hkN : k0 < N
        · rw [if_pos hkN]
          have hmem := Finset.mem_range.mpr hkN
          rw [Finset.sum_eq_single k0]
          · simp [hshellk k0]
          · intro k hk hne
            rw [hshellk k, if_neg hne]
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hkN]
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hkne : k ≠ k0 := by
            intro h; subst h; exact hkN (Finset.mem_range.mp hk)
          rw [hshellk k, if_neg hkne]
      have haxis0 : S.axisTerm ε n = 0 := by
        unfold axisTerm
        rw [if_neg]
        intro h
        exact hn0 h.2
      have hcutdef : S.cutTerm ε T n = if |S.rap n| < T then ε n * S.w n else 0 := by
        unfold cutTerm
        by_cases h : |S.rap n| < T <;> simp [hnch, h]
      by_cases hlt : k0 < N
      · have hcut1 : S.cutTerm ε T n = ε n * S.w n := by
          rw [hcutdef, if_pos]
          have hb := S.abs_rap_Ek_bounds hk0
          have hk1 : (k0 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hΔ := S.Delta_pos
          have hle : |S.rap n| ≤ (N : ℝ) * S.Delta := by
            calc |S.rap n| ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
              _ ≤ (N : ℝ) * S.Delta := mul_le_mul_of_nonneg_right hk1 hΔ.le
          linarith
        have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
          rw [hsum, if_pos hlt]
        rw [hcut1, haxis0, hsum1]
        have hindN : n ∉ S.Ek N := by
          intro hmem
          have := huniq N hmem
          omega
        rw [if_neg hindN]
        ring_nf
        simp
      · by_cases hgt : N < k0
        · have hcut0 : S.cutTerm ε T n = 0 := by
            rw [hcutdef, if_neg]
            have hb := S.abs_rap_Ek_bounds hk0
            have hk1 : (N : ℝ) + 1 ≤ (k0 : ℝ) := by
              have : N + 1 ≤ k0 := Nat.succ_le_of_lt hgt
              exact_mod_cast this
            have hΔ := S.Delta_pos
            have hmul : ((N : ℝ) + 1) * S.Delta ≤ (k0 : ℝ) * S.Delta :=
              mul_le_mul_of_nonneg_right hk1 hΔ.le
            linarith [hb.1, hhi, hmul]
          have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg (by omega)]
          have hindN : n ∉ S.Ek N := by
            intro hmem
            have := huniq N hmem
            omega
          rw [hcut0, haxis0, hsum0, if_neg hindN]
          simp
        · have hk0N : k0 = N := by omega
          rw [hk0N] at hk0 hsum
          have hsumN : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg (lt_irrefl N)]
          rw [if_pos hk0, hsumN, haxis0, hcutdef]
          by_cases hcut : |S.rap n| < T
          · rw [if_pos hcut]
            have hwnn := S.w_nonneg_of_chamber hnch
            simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) hwnn
          · rw [if_neg hcut]
            simp
            exact mul_nonneg (normInf_nonneg hε) (S.w_nonneg_of_chamber hnch)
  · have hcut0 : S.cutTerm ε T n = 0 := by
      unfold cutTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have haxis0 : S.axisTerm ε n = 0 := by
      unfold axisTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have hshell0 : ∀ k, S.shellTerm ε k n = 0 := by
      intro k
      unfold shellTerm
      have hnot : n ∉ S.Ek k := fun hmem => hnch (S.chamber_of_Ek hmem)
      rw [if_neg hnot]
    have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
      Finset.sum_eq_zero (fun k hk => hshell0 k)
    have hind0 : n ∉ S.Ek N := fun hmem => hnch (S.chamber_of_Ek hmem)
    rw [hcut0, haxis0, hsum0, if_neg hind0]
    simp

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma shell_diff_pointwise_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ}
    {N : ℕ} (hNpos : 1 ≤ N) (hT : T = (N : ℝ) * S.Delta) (n : ℤ × ℤ) :
    |S.cutTerm ε T n - S.axisTerm ε n -
        ∑ k ∈ Finset.range N, S.shellTerm ε k n|
      ≤ normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
  by_cases hnch : S.chamber n
  · by_cases hn0 : n.2 = 0
    · have hrap0 : S.rap n = 0 := by
        unfold rap
        rw [hn0]
        simp
      have hTpos : 0 < T := by
        rw [hT]
        have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
        exact mul_pos hN S.Delta_pos
      have hcut : S.cutTerm ε T n = ε n * S.w n := by
        unfold cutTerm
        rw [if_pos ⟨hnch, by rw [hrap0, abs_zero]; exact hTpos⟩]
      have haxis : S.axisTerm ε n = ε n * S.w n := by
        unfold axisTerm
        rw [if_pos ⟨hnch, hn0⟩, S.w_eq_zpow]
      have hshell0 : ∀ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
        intro k hk
        unfold shellTerm
        have hnot : n ∉ S.Ek k := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
        rw [if_neg hnot]
      have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
        Finset.sum_eq_zero hshell0
      have hind0 : n ∉ S.Ek (N - 1) := fun hmem => S.n0_ne_zero_of_Ek hmem hn0
      rw [hcut, haxis, hsum0, if_neg hind0]
      simp
    · obtain ⟨k0, hk0, huniq⟩ := S.mem_Ek_unique hnch hn0
      have hshellk : ∀ k : ℕ, S.shellTerm ε k n =
          if k = k0 then ε n * S.w n else 0 := by
        intro k
        unfold shellTerm
        by_cases h : k = k0
        · subst h
          rw [if_pos hk0, if_pos rfl]
        · have hnot : n ∉ S.Ek k := fun hmem => h (huniq k hmem)
          rw [if_neg hnot, if_neg h]
      have hsum : ∑ k ∈ Finset.range N, S.shellTerm ε k n =
          if k0 < N then ε n * S.w n else 0 := by
        by_cases hkN : k0 < N
        · rw [if_pos hkN]
          have hmem := Finset.mem_range.mpr hkN
          rw [Finset.sum_eq_single k0]
          · simp [hshellk k0]
          · intro k hk hne
            rw [hshellk k, if_neg hne]
          · intro hnot
            exact absurd hmem hnot
        · rw [if_neg hkN]
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hkne : k ≠ k0 := by
            intro h; subst h; exact hkN (Finset.mem_range.mp hk)
          rw [hshellk k, if_neg hkne]
      have haxis0 : S.axisTerm ε n = 0 := by
        unfold axisTerm
        rw [if_neg]
        intro h
        exact hn0 h.2
      have hcutdef : S.cutTerm ε T n = if |S.rap n| < T then ε n * S.w n else 0 := by
        unfold cutTerm
        by_cases h : |S.rap n| < T <;> simp [hnch, h]
      by_cases hlt : k0 < N - 1
      · have hk0N : k0 < N := by omega
        have hcut1 : S.cutTerm ε T n = ε n * S.w n := by
          rw [hcutdef, if_pos]
          have hb := S.abs_rap_Ek_bounds hk0
          have hk1 : (k0 : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
            have : k0 + 1 ≤ N - 1 := Nat.succ_le_of_lt hlt
            exact_mod_cast this
          have hΔ := S.Delta_pos
          have hle : |S.rap n| ≤ ((N - 1 : ℕ) : ℝ) * S.Delta := by
            calc |S.rap n| ≤ ((k0 : ℝ) + 1) * S.Delta := hb.2
              _ ≤ ((N - 1 : ℕ) : ℝ) * S.Delta := mul_le_mul_of_nonneg_right hk1 hΔ.le
          have hltT : ((N - 1 : ℕ) : ℝ) * S.Delta < T := by
            have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              have : (N - 1) + 1 = N := Nat.sub_add_cancel hNpos
              exact_mod_cast this
            rw [hT]
            nlinarith
          linarith
        have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
          rw [hsum, if_pos hk0N]
        have hindN : n ∉ S.Ek (N - 1) := by
          intro hmem
          have := huniq (N - 1) hmem
          omega
        rw [hcut1, haxis0, hsum1, if_neg hindN]
        ring_nf
        simp
      · by_cases heq : k0 = N - 1
        · have hk0N : k0 < N := by omega
          have hsum1 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = ε n * S.w n := by
            rw [hsum, if_pos hk0N]
          have hind : n ∈ S.Ek (N - 1) := by rwa [← heq]
          rw [if_pos hind]
          have hwnn := S.w_nonneg_of_chamber hnch
          rw [hsum1, haxis0]
          by_cases hcut : |S.rap n| < T
          · have hdiff : S.cutTerm ε T n - 0 - ε n * S.w n = 0 := by
              rw [hcutdef, if_pos hcut]; ring
            rw [hdiff, abs_zero]
            exact mul_nonneg (normInf_nonneg hε) hwnn
          · have hdiff : S.cutTerm ε T n - 0 - ε n * S.w n = -(ε n * S.w n) := by
              rw [hcutdef, if_neg hcut]; ring
            rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hwnn]
            exact mul_le_mul_of_nonneg_right (abs_le_normInf hε n) hwnn
        · have hk0N : ¬ k0 < N := by omega
          have hcut0 : S.cutTerm ε T n = 0 := by
            rw [hcutdef, if_neg]
            have hb := S.abs_rap_Ek_bounds hk0
            have hk1 : (N : ℝ) ≤ (k0 : ℝ) := by
              have : N ≤ k0 := by omega
              exact_mod_cast this
            have hΔ := S.Delta_pos
            have hge : T ≤ (k0 : ℝ) * S.Delta := by
              rw [hT]
              exact mul_le_mul_of_nonneg_right hk1 hΔ.le
            linarith [hb.1, hge]
          have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 := by
            rw [hsum, if_neg hk0N]
          have hindN : n ∉ S.Ek (N - 1) := by
            intro hmem
            have := huniq (N - 1) hmem
            omega
          rw [hcut0, haxis0, hsum0, if_neg hindN]
          simp
  · have hcut0 : S.cutTerm ε T n = 0 := by
      unfold cutTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have haxis0 : S.axisTerm ε n = 0 := by
      unfold axisTerm
      rw [if_neg]
      intro h; exact hnch h.1
    have hshell0 : ∀ k, S.shellTerm ε k n = 0 := by
      intro k
      unfold shellTerm
      have hnot : n ∉ S.Ek k := fun hmem => hnch (S.chamber_of_Ek hmem)
      rw [if_neg hnot]
    have hsum0 : ∑ k ∈ Finset.range N, S.shellTerm ε k n = 0 :=
      Finset.sum_eq_zero (fun k hk => hshell0 k)
    have hind0 : n ∉ S.Ek (N - 1) := fun hmem => hnch (S.chamber_of_Ek hmem)
    rw [hcut0, haxis0, hsum0, if_neg hind0]
    simp

end Setup
end TwistedOpen3

/-! ## Profile toolbox (round-1 m2, `TwistedToolbox.lean`) -/

open Filter Topology
open scoped Topology BigOperators

namespace TwistedOpen.Toolbox
/-- The set of subsequential limit points (cluster points) of a real sequence. -/
def SeqCluster (u : ℕ → ℝ) : Set ℝ :=
  {x | MapClusterPt x atTop u}

/-- A point is a cluster point of `u` iff `u` visits every `ε`-neighbourhood of it
arbitrarily late. -/
lemma mem_seqCluster_iff {u : ℕ → ℝ} {x : ℝ} :
    x ∈ SeqCluster u ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |u n - x| < ε := by
  change MapClusterPt x atTop u ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε N
    have hmem : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
    have hfreq := h _ hmem
    rw [frequently_atTop] at hfreq
    obtain ⟨n, hN, hn⟩ := hfreq N
    exact ⟨n, hN, by simpa [Metric.mem_ball, Real.dist_eq] using hn⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hN, hn⟩ := h ε hε N
    refine ⟨n, hN, ?_⟩
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hn)

/-- The cluster set of a sequence is closed. -/
lemma seqCluster_isClosed (u : ℕ → ℝ) : IsClosed (SeqCluster u) := by
  have h : SeqCluster u = ⋂ N : ℕ, closure (u '' Set.Ici N) := by
    ext x
    simpa [SeqCluster] using
      (mapClusterPt_atTop_iff_forall_mem_closure (x := u) (a := x))
  rw [h]
  exact isClosed_iInter fun N => isClosed_closure

/-- A uniformly bounded sequence has its cluster points in the same interval. -/
lemma seqCluster_subset_Icc_of_abs_le {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) : SeqCluster u ⊆ Set.Icc (-C) C := by
  intro x hx
  change MapClusterPt x atTop u at hx
  rw [mapClusterPt_atTop_iff_forall_mem_closure] at hx
  have hset : u '' Set.Ici 0 ⊆ Set.Icc (-C) C := by
    rintro _ ⟨n, _, rfl⟩
    constructor
    · linarith [neg_abs_le (u n), hb n]
    · linarith [le_abs_self (u n), hb n]
  exact isClosed_Icc.closure_subset_iff.mpr hset (hx 0)

/-- Bolzano--Weierstrass: a uniformly bounded sequence has a cluster point. -/
lemma seqCluster_nonempty_of_bounded {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) : (SeqCluster u).Nonempty := by
  have hmem : ∀ n, u n ∈ Set.Icc (-C) C := by
    intro n
    constructor <;> linarith [neg_abs_le (u n), le_abs_self (u n), hb n]
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (s := Set.Icc (-C) C) (Metric.isBounded_Icc (-C) C) hmem
  have ha' : a ∈ Set.Icc (-C) C := by simpa [isClosed_Icc.closure_eq] using ha
  refine ⟨a, ?_⟩
  change MapClusterPt a atTop u
  have hsub : MapClusterPt a atTop (u ∘ φ) := hlim.mapClusterPt
  exact hsub.of_comp hφ.tendsto_atTop

/-- Discrete intermediate crossing: if a sequence starts at or below `z`, ends at or
above `z`, and all its steps on `[p,q]` are at most `ε`, then it comes within `ε`
of `z` somewhere on `[p,q]`. -/
lemma exists_close_crossing {u : ℕ → ℝ} {p q : ℕ} (hpq : p ≤ q)
    {z ε : ℝ} (hε : 0 ≤ ε) (hp : u p ≤ z) (hq : z ≤ u q)
    (hstep : ∀ n, p ≤ n → n < q → |u (n + 1) - u n| ≤ ε) :
    ∃ n, p ≤ n ∧ n ≤ q ∧ |u n - z| ≤ ε := by
  by_cases hzp : z ≤ u p
  · exact ⟨p, le_rfl, hpq, by
      rw [abs_le]
      constructor <;> linarith⟩
  · have hup : u p < z := lt_of_not_ge hzp
    let P : ℕ → Prop := fun d => z ≤ u (p + d)
    have hP : ∃ d, P d := by
      refine ⟨q - p, ?_⟩
      have hpadd : p + (q - p) = q := Nat.add_sub_of_le hpq
      simpa [P, hpadd] using hq
    let d := Nat.find hP
    have hdP : P d := Nat.find_spec hP
    have hdpos : 0 < d := by
      by_contra hnot
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
      have hzp' : z ≤ u p := by simpa [P, hd0] using hdP
      exact hup.not_ge hzp'
    have hdm : d - 1 < d := by omega
    have hprev : ¬ P (d - 1) := Nat.find_min hP hdm
    have hPq : P (q - p) := by
      have hpadd : p + (q - p) = q := Nat.add_sub_of_le hpq
      simpa [P, hpadd] using hq
    have hle : d ≤ q - p := Nat.find_min' hP hPq
    have hltprev : u (p + (d - 1)) < z := lt_of_not_ge hprev
    have hstepd : |u (p + d) - u (p + (d - 1))| ≤ ε := by
      have hadd : p + (d - 1) + 1 = p + d := by omega
      have hbound : p ≤ p + (d - 1) ∧ p + (d - 1) < q := by
        constructor <;> omega
      simpa [hadd] using hstep (p + (d - 1)) hbound.1 hbound.2
    have hdP' : z ≤ u (p + d) := hdP
    have hdiff : u (p + d) - u (p + (d - 1)) ≤ ε := (abs_le.mp hstepd).2
    refine ⟨p + d, by omega, by omega, ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-- If a sequence has vanishing increments, then its cluster set is order-convex. -/
lemma seqCluster_ordConvex {u : ℕ → ℝ}
    (hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) :
    ∀ x ∈ SeqCluster u, ∀ y ∈ SeqCluster u, ∀ z, x ≤ z → z ≤ y → z ∈ SeqCluster u := by
  intro x hx y hy z hxz hzy
  rcases eq_or_lt_of_le hxz with rfl | hxzlt
  · exact hx
  rcases eq_or_lt_of_le hzy with rfl | hzylt
  · exact hy
  rw [mem_seqCluster_iff] at hx hy ⊢
  intro ε hε N
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hstep_abs : Tendsto (fun n => |u (n + 1) - u n|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hstep.norm
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hstep_abs δ hδ
  let ηx : ℝ := min δ ((z - x) / 2)
  let ηy : ℝ := min δ ((y - z) / 2)
  have hηx : 0 < ηx := lt_min hδ (by linarith)
  have hηy : 0 < ηy := lt_min hδ (by linarith)
  obtain ⟨p, hpN, hpx⟩ := hx ηx hηx (max N N1)
  obtain ⟨q, hqN, hqy⟩ := hy ηy hηy (max p N1)
  have hpq' : p ≤ q := by
    have h1 : p ≤ max p N1 := le_max_left p N1
    exact le_trans h1 hqN
  have hpz : u p ≤ z := by
    have hlt : |u p - x| < ηx := hpx
    have hmid : u p < x + ηx := by
      have := (abs_lt.mp hlt).2
      linarith
    have hηle : ηx ≤ (z - x) / 2 := min_le_right _ _
    linarith
  have hqz : z ≤ u q := by
    have hlt : |u q - y| < ηy := hqy
    have hmid : y - ηy < u q := by
      have := (abs_lt.mp hlt).1
      linarith
    have hηle : ηy ≤ (y - z) / 2 := min_le_right _ _
    linarith
  have hstep_le : ∀ n, p ≤ n → n < q → |u (n + 1) - u n| ≤ δ := by
    intro n hpn hnq
    have hpN1 : N1 ≤ p := le_trans (le_max_right N N1) hpN
    have hnN1 : N1 ≤ n := le_trans hpN1 hpn
    have h := hN1 n hnN1
    have hlt : |u (n + 1) - u n| < δ := by
      simpa [Real.dist_eq] using h
    exact le_of_lt hlt
  obtain ⟨n, hpn, hnq, hnz⟩ := exists_close_crossing hpq' (le_of_lt hδ) hpz hqz hstep_le
  refine ⟨n, ?_, ?_⟩
  · exact le_trans (le_max_left N N1) (le_trans hpN hpn)
  · have hnz' : |u n - z| < ε := by
      dsimp [δ] at hnz
      linarith
    exact hnz'

/-- Under vanishing increments and boundedness, the cluster set is the closed interval
between the liminf and the limsup. -/
theorem seqCluster_eq_Icc_liminf_limsup {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C)
    (hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) :
    SeqCluster u = Set.Icc (liminf u atTop) (limsup u atTop) := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (u n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (u n), hb n])
  have hli_cluster : liminf u atTop ∈ SeqCluster u :=
    MapClusterPt.liminf (u := u) (f := atTop) hupp.isCoboundedUnder_ge hlow
  have hls_cluster : limsup u atTop ∈ SeqCluster u :=
    MapClusterPt.limsup (u := u) (f := atTop) hlow.isCoboundedUnder_le hupp
  have hconv := seqCluster_ordConvex hstep
  ext z
  constructor
  · intro hz
    constructor
    · exact MapClusterPt.liminf_le (u := u) (f := atTop) hz hlow
    · exact MapClusterPt.le_limsup (u := u) (f := atTop) hz hupp
  · intro hz
    exact hconv (liminf u atTop) hli_cluster (limsup u atTop) hls_cluster z hz.1 hz.2

/-- If two sequences differ by an infinitesimal, their cluster sets agree. -/
lemma seqCluster_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    SeqCluster f = SeqCluster g := by
  have hmono : ∀ {a b : ℕ → ℝ},
      Tendsto (fun n => a n - b n) atTop (𝓝 0) →
      SeqCluster a ⊆ SeqCluster b := by
    intro a b hab x hx
    rw [mem_seqCluster_iff] at hx ⊢
    intro ε hε N
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hab (ε / 2) (half_pos hε)
    obtain ⟨n, hnN, hnx⟩ := hx (ε / 2) (half_pos hε) (max N N0)
    have hnN0 : N0 ≤ n := le_trans (le_max_right N N0) hnN
    have hdist : |a n - b n| < ε / 2 := by
      have := hN0 n hnN0
      simpa [Real.dist_eq] using this
    refine ⟨n, le_trans (le_max_left N N0) hnN, ?_⟩
    calc
      |b n - x| = |(b n - a n) + (a n - x)| := by ring_nf
      _ ≤ |b n - a n| + |a n - x| := abs_add_le _ _
      _ = |a n - b n| + |a n - x| := by rw [abs_sub_comm]
      _ < ε := by linarith
  apply Set.Subset.antisymm
  · exact hmono hfg
  · have hgf : Tendsto (fun n => g n - f n) atTop (𝓝 0) := by
      simpa [neg_sub] using hfg.neg
    exact hmono hgf

/-- If a sequence differs from a bounded sequence by an infinitesimal, it is bounded. -/
lemma exists_abs_bound_of_tendsto_sub_zero {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    ∃ C' : ℝ, ∀ n, |g n| ≤ C' := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hfg 1 zero_lt_one
  let A : ℝ := ∑ n ∈ Finset.range N0, |g n|
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hf 0)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg fun i hi => abs_nonneg (g i)
  refine ⟨A + C + 2, fun n => ?_⟩
  by_cases hn : n < N0
  · have hleA : |g n| ≤ A := by
      have := Finset.single_le_sum (f := fun i => |g i|)
        (fun i hi => abs_nonneg (g i)) (Finset.mem_range.mpr hn)
      simpa [A] using this
    linarith
  · have hnN0 : N0 ≤ n := le_of_not_gt hn
    have hdist : |f n - g n| < 1 := by
      have := hN0 n hnN0
      simpa [Real.dist_eq] using this
    have hgabs : |g n| ≤ C + 1 := by
      calc
        |g n| = |f n + (-(f n - g n))| := by
          congr 1
          ring
        _ ≤ |f n| + |-(f n - g n)| := abs_add_le _ _
        _ = |f n| + |f n - g n| := by rw [abs_neg]
        _ ≤ C + 1 := by linarith [hf n]
    linarith

/-- A bounded sequence differing infinitesimally from another sequence has the same
liminf and limsup. -/
lemma liminf_limsup_eq_of_tendsto_sub_zero {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    liminf f atTop = liminf g atTop ∧ limsup f atTop = limsup g atTop := by
  have h_cluster := seqCluster_eq_of_tendsto_sub_zero hfg
  rcases exists_abs_bound_of_tendsto_sub_zero hf hfg with ⟨C', hC'⟩
  have hgl : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of_eventually_ge (a := -C')
      (Eventually.of_forall fun n => by linarith [neg_abs_le (g n), hC' n])
  have hgu : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le (a := C')
      (Eventually.of_forall fun n => by linarith [le_abs_self (g n), hC' n])
  have hfl : atTop.IsBoundedUnder (· ≥ ·) f :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (f n), hf n])
  have hfu : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (f n), hf n])
  have hlf : IsLeast (SeqCluster f) (liminf f atTop) :=
    isLeast_mapClusterPt_liminf (u := f) (f := atTop) hfu.isCoboundedUnder_ge hfl
  have hlg : IsLeast (SeqCluster g) (liminf g atTop) :=
    isLeast_mapClusterPt_liminf (u := g) (f := atTop) hgu.isCoboundedUnder_ge hgl
  have hlf' : IsGreatest (SeqCluster f) (limsup f atTop) :=
    isGreatest_mapClusterPt_limsup (u := f) (f := atTop) hfl.isCoboundedUnder_le hfu
  have hlg' : IsGreatest (SeqCluster g) (limsup g atTop) :=
    isGreatest_mapClusterPt_limsup (u := g) (f := atTop) hgl.isCoboundedUnder_le hgu
  have hlgi : IsLeast (SeqCluster f) (liminf g atTop) := by
    simpa [h_cluster] using hlg
  have hlgi' : IsGreatest (SeqCluster f) (limsup g atTop) := by
    simpa [h_cluster] using hlg'
  exact ⟨hlf.unique hlgi, hlf'.unique hlgi'⟩

/-- If a bounded sequence differs infinitesimally from a sequence with vanishing
increments, then its cluster set is the closed interval between its liminf and limsup. -/
theorem seqCluster_eq_Icc_of_close_to_vanishing_increments {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hclose : Tendsto (fun n => f n - g n) atTop (𝓝 0))
    (hstepg : Tendsto (fun n => g (n + 1) - g n) atTop (𝓝 0)) :
    SeqCluster f = Set.Icc (liminf f atTop) (limsup f atTop) := by
  have hfg := seqCluster_eq_of_tendsto_sub_zero hclose
  have ⟨hli, hls⟩ := liminf_limsup_eq_of_tendsto_sub_zero hf hclose
  rcases exists_abs_bound_of_tendsto_sub_zero hf hclose with ⟨C', hC'⟩
  have hgcluster := seqCluster_eq_Icc_liminf_limsup hC' hstepg
  rw [hfg, hli, hls]
  exact hgcluster


/-- Two sequences differing by an infinitesimal converge to the same point, for any
prescribed limit. -/
lemma tendsto_iff_of_tendsto_sub_zero {f g : ℕ → ℝ} {a : ℝ}
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) ↔ Tendsto g atTop (𝓝 a) := by
  constructor
  · intro hf
    have hsub := hf.sub hfg
    have heq : (fun n => f n - (f n - g n)) = g := by
      funext n
      ring
    simpa [heq] using hsub
  · intro hg
    have hadd := hg.add hfg
    have heq : (fun n => g n + (f n - g n)) = f := by
      funext n
      ring
    simpa [heq] using hadd

/-- Existence of a limit is preserved by an infinitesimal perturbation. -/
lemma exists_tendsto_iff_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hfg : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    (∃ a : ℝ, Tendsto f atTop (𝓝 a)) ↔ (∃ a : ℝ, Tendsto g atTop (𝓝 a)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_of_tendsto_sub_zero hfg).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_of_tendsto_sub_zero hfg).mpr ha⟩

/-- A bounded real sequence converges iff its liminf equals its limsup. -/
lemma exists_tendsto_iff_liminf_eq_limsup {u : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, |u n| ≤ C) :
    (∃ a : ℝ, Tendsto u atTop (𝓝 a)) ↔
      liminf u atTop = limsup u atTop := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (u n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (u n), hb n])
  constructor
  · rintro ⟨a, ha⟩
    exact ha.liminf_eq.trans ha.limsup_eq.symm
  · intro hEq
    exact ⟨liminf u atTop, tendsto_of_liminf_eq_limsup rfl hEq.symm hupp hlow⟩

/-- Partial sums of a real sequence. -/
noncomputable def runSum (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range K, a n

/-- The running (Cesàro) mean of a real sequence.  The value at `K = 0` is `0`. -/
noncomputable def runMean (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * runSum a K

lemma runMean_abs_le {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, |a n| ≤ M) (K : ℕ) : |runMean a K| ≤ M := by
  by_cases hK : K = 0
  · subst K
    simpa [runMean, runSum] using hM
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  have hsum : |runSum a K| ≤ M * K := by
    calc
      |runSum a K| ≤ ∑ n ∈ Finset.range K, |a n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range K, M := by
        exact Finset.sum_le_sum fun n _ => ha n
      _ = M * K := by
        simp [mul_comm]
  rw [runMean, abs_mul, abs_inv, abs_of_nonneg (le_of_lt hKpos)]
  calc
    (K : ℝ)⁻¹ * |runSum a K| ≤ (K : ℝ)⁻¹ * (M * K) := by
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hKpos))
    _ = M := by
      field_simp [hKpos.ne']

/-- One-step formula for the running mean. -/
lemma runMean_succ_sub (a : ℕ → ℝ) (K : ℕ) :
    runMean a (K + 1) - runMean a K = (a K - runMean a K) / ((K : ℝ) + 1) := by
  by_cases hK : K = 0
  · subst K
    simp [runMean, runSum]
  · have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
    simp only [runMean, runSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hKne, hK1]
    ring

/-- For any sequence bounded by `1`, the increments of its running mean tend to `0`. -/
theorem runMean_step_tendsto_zero {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) :
    Tendsto (fun K => runMean a (K + 1) - runMean a K) atTop (𝓝 0) := by
  have hmean : ∀ K, |runMean a K| ≤ 1 :=
    runMean_abs_le zero_le_one ha
  have hbound : ∀ K : ℕ, ‖runMean a (K + 1) - runMean a K‖ ≤
      2 * (1 / ((K : ℝ) + 1)) := by
    intro K
    rw [Real.norm_eq_abs]
    rw [runMean_succ_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    have hnum : |a K - runMean a K| ≤ 2 := by
      calc
        |a K - runMean a K| ≤ |a K| + |runMean a K| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (ha K) (hmean K)
        _ = 2 := by norm_num
    calc
      |a K - runMean a K| / ((K : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * (1 / ((K : ℝ) + 1)) := by ring
  have hlim : Tendsto (fun K : ℕ => 2 * (1 / ((K : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact squeeze_zero_norm hbound hlim

/-- Weighted average of the running means of a family of sequences. -/
noncomputable def weightedMean {ι : Type*} (w : ι → ℝ) (g : ι → ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑' i, w i * runMean (g i) K

lemma summable_weighted_runMean {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (K : ℕ) :
    Summable (fun i => w i * runMean (g i) K) := by
  refine Summable.of_norm_bounded (g := fun i => w i * M) (hw.mul_right M) ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
  exact mul_le_mul_of_nonneg_left (runMean_abs_le hM (hg i) K) (hw0 i)

/-- The increment of a weighted average is the weighted average of increments. -/
lemma weightedMean_succ_sub {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (K : ℕ) :
    weightedMean w g (K + 1) - weightedMean w g K =
      ∑' i, w i * (runMean (g i) (K + 1) - runMean (g i) K) := by
  have hA := summable_weighted_runMean hw0 hw hM hg (K + 1)
  have hB := summable_weighted_runMean hw0 hw hM hg K
  rw [weightedMean, weightedMean, ← Summable.tsum_sub hA hB]
  exact tsum_congr fun i => by ring

/-- Explicit bound for one increment of a weighted average. -/
lemma weightedMean_step_bound {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (K : ℕ) :
    |weightedMean w g (K + 1) - weightedMean w g K| ≤
      (2 * M * (∑' i, w i)) / ((K : ℝ) + 1) := by
  let W : ℝ := ∑' i, w i
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  let Δ : ι → ℝ := fun i => runMean (g i) (K + 1) - runMean (g i) K
  have hΔ : ∀ i, |Δ i| ≤ 2 * M / ((K : ℝ) + 1) := by
    intro i
    dsimp [Δ]
    rw [runMean_succ_sub, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    have hmeani : |runMean (g i) K| ≤ M := runMean_abs_le hM (hg i) K
    have hnum : |g i K - runMean (g i) K| ≤ 2 * M := by
      calc
        |g i K - runMean (g i) K| ≤ |g i K| + |runMean (g i) K| := abs_sub _ _
        _ ≤ M + M := add_le_add (hg i K) hmeani
        _ = 2 * M := by ring
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hnorm_summable : Summable (fun i => ‖w i * Δ i‖) := by
    refine Summable.of_norm_bounded (g := fun i => w i * (2 * M / ((K : ℝ) + 1)))
      (hw.mul_right (2 * M / ((K : ℝ) + 1))) ?_
    intro i
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)] using
      mul_le_mul_of_nonneg_left (hΔ i) (hw0 i)
  have hsum_le : ∑' i, ‖w i * Δ i‖ ≤ ∑' i, w i * (2 * M / ((K : ℝ) + 1)) := by
    refine Summable.tsum_le_tsum (fun i => ?_) hnorm_summable
      (hw.mul_right (2 * M / ((K : ℝ) + 1)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
    exact mul_le_mul_of_nonneg_left (hΔ i) (hw0 i)
  have htsum_eq : (∑' i, w i * (2 * M / ((K : ℝ) + 1))) =
      W * (2 * M / ((K : ℝ) + 1)) := by
    dsimp [W]
    rw [tsum_mul_right]
  calc
    |weightedMean w g (K + 1) - weightedMean w g K|
        = ‖∑' i, w i * Δ i‖ := by
          rw [weightedMean_succ_sub hw0 hw hM hg K, Real.norm_eq_abs]
    _ ≤ ∑' i, ‖w i * Δ i‖ := norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ W * (2 * M / ((K : ℝ) + 1)) := by simpa [htsum_eq] using hsum_le
    _ = (2 * M * W) / ((K : ℝ) + 1) := by ring

/-- Increments of a weighted running average of uniformly bounded sequences tend to `0`. -/
theorem weightedMean_step_tendsto_zero {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) :
    Tendsto (fun K => weightedMean w g (K + 1) - weightedMean w g K) atTop (𝓝 0) := by
  have hbound : ∀ K : ℕ, ‖weightedMean w g (K + 1) - weightedMean w g K‖ ≤
      (2 * M * (∑' i, w i)) * (1 / ((K : ℝ) + 1)) := by
    intro K
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using
      (weightedMean_step_bound (w := w) (g := g) (M := M) hw0 hw hM hg K)
  have hlim : Tendsto (fun K : ℕ => (2 * M * (∑' i, w i)) * (1 / ((K : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * M * (∑' i, w i))
  exact squeeze_zero_norm hbound hlim

/-- Abstract form of the reduction in Theorem A: a sequence differing infinitesimally
from a weighted running average has cluster set the closed interval between liminf and limsup. -/
theorem weightedMean_approx_cluster_eq_Icc {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ} {M C : ℝ}
    {f : ℕ → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hM : 0 ≤ M)
    (hg : ∀ i k, |g i k| ≤ M) (hf : ∀ n, |f n| ≤ C)
    (hclose : Tendsto (fun K => f K - weightedMean w g K) atTop (𝓝 0)) :
    SeqCluster f = Set.Icc (liminf f atTop) (limsup f atTop) :=
  seqCluster_eq_Icc_of_close_to_vanishing_increments hf hclose
    (weightedMean_step_tendsto_zero hw0 hw hM hg)

/-- Realisation lemma behind the sharpness assertion of Remark 3.4: with summable
non-negative weights of total mass `W`, every number in `[-M W, M W]` is an absolutely
convergent signed weighted sum with coefficients in `[-M, M]`. -/
theorem weighted_hasSum_range_eq_Icc {ι : Type*} {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) {M : ℝ} (hM : 0 ≤ M) :
    {y : ℝ | ∃ x : ι → ℝ, (∀ i, |x i| ≤ M) ∧ HasSum (fun i => w i * x i) y} =
      Set.Icc (-(M * (∑' i, w i))) (M * (∑' i, w i)) := by
  let W : ℝ := ∑' i, w i
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  let S : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-M) M
  let Φ : (ι → ℝ) → ℝ := fun x => ∑' i, w i * x i
  have hcont : ContinuousOn Φ S := by
    refine continuousOn_tsum (u := fun i => w i * M) ?_ (hw.mul_right M) ?_
    · intro i
      exact (continuous_const.mul (continuous_apply i)).continuousOn
    · intro i x hx
      have hxi : |x i| ≤ M := by
        have := hx i (Set.mem_univ i)
        exact abs_le.mpr (by simpa [S] using this)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left hxi (hw0 i)
  have hSconn : IsPreconnected S := by
    simpa [S] using
      (isPreconnected_univ_pi (s := fun _ : ι => Set.Icc (-M) M)
        (fun _ => isPreconnected_Icc))
  have himg : IsPreconnected (Φ '' S) := hSconn.image Φ hcont
  have hxplus : (fun _ : ι => M) ∈ S := by
    intro i hi
    constructor <;> linarith
  have hxminus : (fun _ : ι => -M) ∈ S := by
    intro i hi
    constructor <;> linarith
  have hΦplus : Φ (fun _ : ι => M) = M * W := by
    dsimp [Φ, W]
    rw [tsum_mul_right]
    ring
  have hΦminus : Φ (fun _ : ι => -M) = -(M * W) := by
    dsimp [Φ, W]
    rw [tsum_mul_right]
    ring
  have hmem_plus : M * W ∈ Φ '' S := ⟨fun _ : ι => M, hxplus, hΦplus⟩
  have hmem_minus : -(M * W) ∈ Φ '' S := ⟨fun _ : ι => -M, hxminus, hΦminus⟩
  have hIcc_subset : Set.Icc (-(M * W)) (M * W) ⊆ Φ '' S :=
    himg.Icc_subset hmem_minus hmem_plus
  ext y
  constructor
  · rintro ⟨x, hxr, hsum⟩
    have hsummable_wx : Summable (fun i => w i * x i) :=
      hsum.summable
    have hnorm_sum : Summable (fun i => ‖w i * x i‖) := by
      simpa [Real.norm_eq_abs] using hsummable_wx.abs
    have hpoint : ∀ i, ‖w i * x i‖ ≤ w i * M := by
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hxr i) (hw0 i)
    have hle : |y| ≤ M * W := by
      rw [← hsum.tsum_eq]
      calc
        |∑' i, w i * x i| = ‖∑' i, w i * x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' i, ‖w i * x i‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' i, w i * M :=
          Summable.tsum_le_tsum hpoint hnorm_sum (hw.mul_right M)
        _ = M * W := by
          rw [tsum_mul_right]
          dsimp [W]
          ring
    rw [Set.mem_Icc]
    have hMW : 0 ≤ M * W := mul_nonneg hM hW0
    constructor <;> linarith [abs_le.mp hle |>.1, abs_le.mp hle |>.2]
  · intro hy
    obtain ⟨x, hxS, hxΦ⟩ := hIcc_subset hy
    have hxr : ∀ i, |x i| ≤ M := by
      intro i
      have := hxS i (Set.mem_univ i)
      exact abs_le.mpr (by simpa [S] using this)
    have hsummable_wx : Summable (fun i => w i * x i) := by
      refine Summable.of_norm_bounded (g := fun i => w i * M) (hw.mul_right M) ?_
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hxr i) (hw0 i)
    refine ⟨x, hxr, ?_⟩
    rw [← hxΦ]
    exact hsummable_wx.hasSum


/-- Weighted-average form of the liminf/limsup clause of Theorem A. -/
theorem weightedMean_approx_liminf_limsup_eq {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ}
    {C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hclose : Tendsto (fun K => f K - weightedMean w g K) atTop (𝓝 0)) :
    liminf f atTop = liminf (weightedMean w g) atTop ∧
      limsup f atTop = limsup (weightedMean w g) atTop :=
  liminf_limsup_eq_of_tendsto_sub_zero hf hclose

/-- Convergence criterion in weighted-average form: `f` converges iff its weighted
running averages converge, with the same limit. -/
theorem weightedMean_approx_exists_tendsto_iff {ι : Type*} {w : ι → ℝ} {g : ι → ℕ → ℝ}
    {f : ℕ → ℝ} (hclose : Tendsto (fun K => f K - weightedMean w g K) atTop (𝓝 0)) :
    (∃ a : ℝ, Tendsto f atTop (𝓝 a)) ↔
      (∃ a : ℝ, Tendsto (weightedMean w g) atTop (𝓝 a)) :=
  exists_tendsto_iff_of_tendsto_sub_zero hclose

/-- The compact box of all real sequences uniformly bounded by `M`. -/
def boundedBox (M : ℝ) : Set (ℕ → ℝ) :=
  Set.univ.pi fun _ : ℕ => Set.Icc (-M) M

lemma isCompact_boundedBox (M : ℝ) : IsCompact (boundedBox M) := by
  simpa [boundedBox] using
    (isCompact_univ_pi (s := fun _ : ℕ => Set.Icc (-M) M)
      (fun _ : ℕ => isCompact_Icc))

/-- Diagonal compactness/Helly selection: a uniformly bounded sequence of functions
`f_i : ℕ → ℝ` has a subsequence converging pointwise at every coordinate. -/
theorem exists_pointwise_convergent_subseq_of_uniform_bound
    {f : ℕ → ℕ → ℝ} {M : ℝ}
    (hf : ∀ i k, |f i k| ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ ∧
      ∀ k : ℕ, Tendsto (fun i => f (φ i) k) atTop (𝓝 (a k)) := by
  have hmem : ∀ i : ℕ, f i ∈ boundedBox M := by
    intro i k _
    constructor <;> linarith [neg_abs_le (f i k), le_abs_self (f i k), hf i k]
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_boundedBox M).tendsto_subseq hmem
  refine ⟨φ, a, hφ, ?_⟩
  intro k
  have hcoord : Tendsto (fun i => (f (φ i)) k) atTop (𝓝 (a k)) :=
    ((continuous_apply k).tendsto a).comp hlim
  simpa [Function.comp_def] using hcoord

/-- Block lengths growing fast enough: `L_{j+1} = (j+3) L_j`, `L_0 = 1`. -/
def blockLen : ℕ → ℕ
  | 0 => 1
  | j + 1 => (j + 3) * blockLen j

/-- Endpoint of the `j`-th block, i.e. the total length of blocks `0,...,j-1`. -/
noncomputable def blockEnd (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, blockLen i

lemma blockLen_pos : ∀ j : ℕ, 0 < blockLen j := by
  intro j
  induction j with
  | zero => simp [blockLen]
  | succ j ih =>
    simp only [blockLen]
    positivity

lemma blockEnd_zero : blockEnd 0 = 0 := by
  simp [blockEnd]

lemma blockEnd_succ (j : ℕ) : blockEnd (j + 1) = blockEnd j + blockLen j := by
  simp [blockEnd, Finset.sum_range_succ]

lemma blockEnd_lt_succ (j : ℕ) : blockEnd j < blockEnd (j + 1) := by
  rw [blockEnd_succ]
  exact Nat.lt_add_of_pos_right (blockLen_pos j)

lemma blockEnd_strictMono : StrictMono blockEnd :=
  strictMono_nat_of_lt_succ blockEnd_lt_succ

lemma blockEnd_monotone : Monotone blockEnd := blockEnd_strictMono.monotone

lemma blockEnd_pos (j : ℕ) (hj : 1 ≤ j) : 0 < blockEnd j := by
  have h0lt : 0 < j := by omega
  simpa [blockEnd_zero] using blockEnd_strictMono h0lt

lemma blockEnd_ge (j : ℕ) : j ≤ blockEnd j := by
  induction j with
  | zero => simp [blockEnd]
  | succ j ih =>
    rw [blockEnd_succ]
    have := blockLen_pos j
    omega

lemma blockEnd_exists_gt (n : ℕ) : ∃ j, n < blockEnd (j + 1) := by
  refine ⟨n, ?_⟩
  have := blockEnd_ge (n + 1)
  omega

/-- The index of the block containing `n`. -/
noncomputable def blockIndex (n : ℕ) : ℕ :=
  Nat.find (blockEnd_exists_gt n)

lemma blockIndex_spec (n : ℕ) : n < blockEnd (blockIndex n + 1) :=
  Nat.find_spec (blockEnd_exists_gt n)

/-- The sign of block `j`: `+1` for even `j`, `-1` for odd `j`. -/
def blockSign (j : ℕ) : ℝ :=
  if j % 2 = 0 then 1 else -1

lemma blockSign_abs (j : ℕ) : |blockSign j| = 1 := by
  unfold blockSign
  split_ifs <;> norm_num

/-- The ±1 block profile. -/
noncomputable def blockProfile (n : ℕ) : ℝ :=
  blockSign (blockIndex n)

lemma blockIndex_eq_of_mem_block {j n : ℕ}
    (hj : blockEnd j ≤ n) (hn : n < blockEnd (j + 1)) : blockIndex n = j := by
  apply le_antisymm
  · exact Nat.find_min' (blockEnd_exists_gt n) hn
  · by_contra hnot
    have hlt : blockIndex n < j := lt_of_not_ge hnot
    have hspec : n < blockEnd (blockIndex n + 1) := blockIndex_spec n
    have hle : blockEnd (blockIndex n + 1) ≤ blockEnd j :=
      blockEnd_monotone (by omega)
    exact not_lt_of_ge (le_trans hle hj) hspec

lemma blockProfile_eq_of_mem_block {j n : ℕ}
    (hj : blockEnd j ≤ n) (hn : n < blockEnd (j + 1)) :
    blockProfile n = blockSign j := by
  simp [blockProfile, blockIndex_eq_of_mem_block hj hn]

lemma blockProfile_abs_le_one (n : ℕ) : |blockProfile n| ≤ 1 := by
  rw [blockProfile, blockSign_abs]

lemma blockEnd_le_two_mul_blockLen (j : ℕ) :
    blockEnd (j + 1) ≤ 2 * blockLen j := by
  induction j with
  | zero => simp [blockEnd, blockLen]
  | succ j ih =>
    rw [blockEnd_succ]
    have h2 : 2 * blockLen j ≤ blockLen (j + 1) := by
      rw [show blockLen (j + 1) = (j + 3) * blockLen j from rfl]
      have hmul := Nat.mul_le_mul_right (blockLen j) (by omega : 2 ≤ j + 3)
      simpa [mul_comm] using hmul
    omega

/-- Sum of `blockProfile` over a complete initial union of blocks. -/
lemma sum_blockProfile_range_blockEnd (j : ℕ) :
    (∑ n ∈ Finset.range (blockEnd j), blockProfile n) =
      ∑ i ∈ Finset.range j, blockSign i * (blockLen i : ℝ) := by
  induction j with
  | zero => simp [blockEnd]
  | succ j ih =>
    rw [blockEnd_succ]
    rw [Finset.sum_range_add]
    rw [ih]
    have htail :
        (∑ x ∈ Finset.range (blockLen j), blockProfile (blockEnd j + x)) =
          blockSign j * (blockLen j : ℝ) := by
      calc
        (∑ x ∈ Finset.range (blockLen j), blockProfile (blockEnd j + x))
            = ∑ _x ∈ Finset.range (blockLen j), blockSign j := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hxlt : x < blockLen j := Finset.mem_range.mp hx
              exact blockProfile_eq_of_mem_block (by omega) (by rw [blockEnd_succ]; omega)
        _ = blockSign j * (blockLen j : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    rw [htail]
    rw [Finset.sum_range_succ]

lemma abs_sum_blockProfile_range_blockEnd_le (j : ℕ) :
    |∑ n ∈ Finset.range (blockEnd j), blockProfile n| ≤ (blockEnd j : ℝ) := by
  calc
    |∑ n ∈ Finset.range (blockEnd j), blockProfile n|
        ≤ ∑ n ∈ Finset.range (blockEnd j), |blockProfile n| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (blockEnd j), (1 : ℝ) := by
          exact Finset.sum_le_sum fun n _ => blockProfile_abs_le_one n
    _ = (blockEnd j : ℝ) := by
          simp

/-- A bound for `blockEnd j / blockEnd (j+1)` showing that the new block dominates
all previous blocks. -/
lemma blockEnd_div_blockEnd_succ_le (j : ℕ) :
    (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) ≤ 2 / ((j : ℝ) + 2) := by
  by_cases hj : j = 0
  · subst j
    simp [blockEnd_zero, blockEnd_succ, blockLen]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hBnat : blockEnd j ≤ 2 * blockLen (j - 1) := by
      have h := blockEnd_le_two_mul_blockLen (j - 1)
      have hsub : j - 1 + 1 = j := by omega
      simpa [hsub] using h
    have hLnat : blockLen j = (j + 2) * blockLen (j - 1) := by
      have hj' : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj']
      rw [show blockLen ((j - 1) + 1) = ((j + 2)) * blockLen (j - 1) by
        dsimp [blockLen]
        congr 1
        omega]
    have hBcast : (blockEnd j : ℝ) ≤ 2 * (blockLen (j - 1) : ℝ) := by
      exact_mod_cast hBnat
    have hLcast : (blockLen j : ℝ) = ((j : ℝ) + 2) * (blockLen (j - 1) : ℝ) := by
      rw [hLnat]
      push_cast
      ring
    have hLprev : (0 : ℝ) < blockLen (j - 1) := by
      exact_mod_cast blockLen_pos (j - 1)
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hsucc : blockEnd (j + 1) = blockEnd j + blockLen j := blockEnd_succ j
    rw [hsucc]
    push_cast
    rw [hLcast]
    rw [div_le_div_iff₀ (by positivity) hj2]
    have hj2' : 0 ≤ (j : ℝ) + 2 := le_of_lt hj2
    nlinarith [hBcast, hLprev, hj2']

lemma boundary_ratio_tendsto_zero :
    Tendsto (fun j : ℕ => 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ))
      atTop (𝓝 0) := by
  have hnonneg : ∀ j : ℕ, 0 ≤ 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := by
    intro j
    positivity
  have hle : ∀ j : ℕ, 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) ≤
      4 / ((j : ℝ) + 2) := by
    intro j
    have h := blockEnd_div_blockEnd_succ_le j
    calc
      2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)
          = 2 * ((blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)) := by ring
      _ ≤ 2 * (2 / ((j : ℝ) + 2)) := by
          exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4 / ((j : ℝ) + 2) := by ring
  have hnat : Tendsto (fun j : ℕ => ((j : ℝ) + 2)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def, Nat.cast_add] using h
  have hinv : Tendsto (fun j : ℕ => (((j : ℝ) + 2)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hlim : Tendsto (fun j : ℕ => 4 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 4
  exact squeeze_zero hnonneg hle hlim

/-- At the end of block `j`, the running mean of the block profile is within
`2 blockEnd j / blockEnd (j+1)` of the block sign. -/
lemma runMean_blockProfile_blockEnd_sub_le (j : ℕ) :
    |runMean blockProfile (blockEnd (j + 1)) - blockSign j| ≤
      2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := by
  let S : ℝ := ∑ n ∈ Finset.range (blockEnd j), blockProfile n
  have hsum_decomp : runSum blockProfile (blockEnd (j + 1)) =
      S + blockSign j * (blockLen j : ℝ) := by
    dsimp [S, runSum]
    rw [blockEnd_succ, Finset.sum_range_add]
    congr 1
    calc
      (∑ x ∈ Finset.range (blockLen j), blockProfile (blockEnd j + x))
          = ∑ _x ∈ Finset.range (blockLen j), blockSign j := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxlt : x < blockLen j := Finset.mem_range.mp hx
            exact blockProfile_eq_of_mem_block (by omega) (by rw [blockEnd_succ]; omega)
      _ = blockSign j * (blockLen j : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hbj : (blockEnd (j + 1) : ℕ) = blockEnd j + blockLen j := blockEnd_succ j
  have hden_nat : 0 < blockEnd (j + 1) := by
    have := blockLen_pos j
    rw [hbj]
    omega
  have hden : (0 : ℝ) < (blockEnd (j + 1) : ℝ) := by exact_mod_cast hden_nat
  have hD : ((blockEnd (j + 1) : ℕ) : ℝ) =
      (blockEnd j : ℝ) + (blockLen j : ℝ) := by
    rw [hbj]; push_cast; ring
  have hLpos : (0 : ℝ) < blockLen j := by exact_mod_cast blockLen_pos j
  have hDne : ((blockEnd j : ℝ) + (blockLen j : ℝ)) ≠ 0 := by positivity
  have hdiff : runMean blockProfile (blockEnd (j + 1)) - blockSign j =
      (S - blockSign j * (blockEnd j : ℝ)) / (blockEnd (j + 1) : ℝ) := by
    rw [runMean, hsum_decomp, hD]
    field_simp [hDne]
    ring
  have hSbound : |S| ≤ (blockEnd j : ℝ) := by
    simpa [S] using abs_sum_blockProfile_range_blockEnd_le j
  have hnum : |S - blockSign j * (blockEnd j : ℝ)| ≤ 2 * (blockEnd j : ℝ) := by
    calc
      |S - blockSign j * (blockEnd j : ℝ)| ≤ |S| + |blockSign j * (blockEnd j : ℝ)| :=
        abs_sub _ _
      _ = |S| + |blockSign j| * |(blockEnd j : ℝ)| := by rw [abs_mul]
      _ = |S| + (blockEnd j : ℝ) := by
        have hBabs : |(blockEnd j : ℝ)| = (blockEnd j : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg (blockEnd j))
        rw [blockSign_abs, one_mul, hBabs]
      _ ≤ (blockEnd j : ℝ) + (blockEnd j : ℝ) := by linarith
      _ = 2 * (blockEnd j : ℝ) := by ring
  rw [hdiff, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hden)

/-- The block profile has `+1` and `-1` as cluster points of its running means. -/
lemma blockProfile_cluster_one : (1 : ℝ) ∈ SeqCluster (runMean blockProfile) := by
  rw [mem_seqCluster_iff]
  intro ε hε N
  have hratio := boundary_ratio_tendsto_zero
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hratio (ε / 2) (half_pos hε)
  -- choose an even block index `j ≥ max J N` and `j ≥ 1`.
  let j : ℕ := 2 * (max (max J N) 1)
  have hj_ge : max (max J N) 1 ≤ j := by
    dsimp [j]; omega
  have hjJ : J ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj_ge)
  have hjN : N ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj_ge)
  have hj_pos : 1 ≤ j := le_trans (le_max_right _ _) hj_ge
  have hj_even : j % 2 = 0 := by
    dsimp [j]; omega
  have hsign : blockSign j = 1 := by
    simp [blockSign, hj_even]
  have hdist : dist (2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)) 0 < ε / 2 := hJ j hjJ
  have hratio_lt : 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) < ε / 2 := by
    simpa [Real.dist_eq] using hdist
  refine ⟨blockEnd (j + 1), ?_, ?_⟩
  · have := blockEnd_ge (j + 1)
    omega
  · have hbound := runMean_blockProfile_blockEnd_sub_le j
    rw [hsign] at hbound
    calc
      |runMean blockProfile (blockEnd (j + 1)) - 1| ≤
          2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := hbound
      _ < ε := by linarith

lemma blockProfile_cluster_neg_one : (-1 : ℝ) ∈ SeqCluster (runMean blockProfile) := by
  rw [mem_seqCluster_iff]
  intro ε hε N
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp boundary_ratio_tendsto_zero (ε / 2) (half_pos hε)
  let j : ℕ := 2 * (max (max J N) 1) + 1
  have hj_ge : max (max J N) 1 ≤ j := by
    dsimp [j]; omega
  have hjJ : J ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj_ge)
  have hsign : blockSign j = -1 := by
    unfold blockSign
    have : j % 2 = 1 := by dsimp [j]; omega
    simp [this]
  have hdist : dist (2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ)) 0 < ε / 2 := hJ j hjJ
  have hratio_lt : 2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) < ε / 2 := by
    simpa [Real.dist_eq] using hdist
  refine ⟨blockEnd (j + 1), ?_, ?_⟩
  · have hjN : N ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj_ge)
    have := blockEnd_ge (j + 1)
    omega
  · have hbound := runMean_blockProfile_blockEnd_sub_le j
    rw [hsign] at hbound
    calc
      |runMean blockProfile (blockEnd (j + 1)) - (-1)| ≤
          2 * (blockEnd j : ℝ) / (blockEnd (j + 1) : ℝ) := hbound
      _ < ε := by linarith

/-- Exact cluster set of the running means of the block profile. -/
theorem blockProfile_runMean_clusterSet :
    SeqCluster (runMean blockProfile) = Set.Icc (-1 : ℝ) 1 := by
  have hb : ∀ n, |runMean blockProfile n| ≤ (1 : ℝ) :=
    fun n => runMean_abs_le zero_le_one blockProfile_abs_le_one n
  have hstep : Tendsto (fun K => runMean blockProfile (K + 1) - runMean blockProfile K)
      atTop (𝓝 0) :=
    runMean_step_tendsto_zero blockProfile_abs_le_one
  have hIcc := seqCluster_eq_Icc_liminf_limsup (u := runMean blockProfile) (C := 1) hb hstep
  have hsub := seqCluster_subset_Icc_of_abs_le (u := runMean blockProfile) (C := 1) hb
  have hpos : (1 : ℝ) ∈ SeqCluster (runMean blockProfile) := blockProfile_cluster_one
  have hneg : (-1 : ℝ) ∈ SeqCluster (runMean blockProfile) := blockProfile_cluster_neg_one
  have hlow : atTop.IsBoundedUnder (· ≥ ·) (runMean blockProfile) :=
    isBoundedUnder_of_eventually_ge (a := -1)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (runMean blockProfile n), hb n])
  have hupp : atTop.IsBoundedUnder (· ≤ ·) (runMean blockProfile) :=
    isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun n => by linarith [le_abs_self (runMean blockProfile n), hb n])
  have hli_cluster : liminf (runMean blockProfile) atTop ∈ SeqCluster (runMean blockProfile) :=
    MapClusterPt.liminf (u := runMean blockProfile) (f := atTop) hupp.isCoboundedUnder_ge hlow
  have hls_cluster : limsup (runMean blockProfile) atTop ∈ SeqCluster (runMean blockProfile) :=
    MapClusterPt.limsup (u := runMean blockProfile) (f := atTop) hlow.isCoboundedUnder_le hupp
  have hli_mem := hsub hli_cluster
  have hls_mem := hsub hls_cluster
  have hli_bounds := Set.mem_Icc.mp hli_mem
  have hls_bounds := Set.mem_Icc.mp hls_mem
  have hnegI : liminf (runMean blockProfile) atTop ≤ -1 :=
    (Set.mem_Icc.mp (hIcc ▸ hneg)).1
  have hposI : (1 : ℝ) ≤ limsup (runMean blockProfile) atTop :=
    (Set.mem_Icc.mp (hIcc ▸ hpos)).2
  have hliminf_eq : liminf (runMean blockProfile) atTop = -1 :=
    le_antisymm hnegI hli_bounds.1
  have hlimsup_eq : limsup (runMean blockProfile) atTop = 1 :=
    le_antisymm hls_bounds.2 hposI
  rw [hIcc, hliminf_eq, hlimsup_eq]

/-- There is a `{±1}`-valued profile whose running means have cluster set `[-1,1]`. -/
theorem exists_pm1_profile_runMean_cluster_Icc_symmetric :
    ∃ p : ℕ → ℝ, (∀ n, p n = 1 ∨ p n = -1) ∧
      SeqCluster (runMean p) = Set.Icc (-1 : ℝ) 1 := by
  refine ⟨blockProfile, ?_, blockProfile_runMean_clusterSet⟩
  intro n
  unfold blockProfile blockSign
  split_ifs <;> simp

/-- Average after appending `r` copies of `+1`. -/
noncomputable def avgPlus (K S : ℝ) (r : ℕ) : ℝ :=
  (S + (r : ℝ)) / (K + (r : ℝ))

/-- Average after appending `r` copies of `-1`. -/
noncomputable def avgMinus (K S : ℝ) (r : ℕ) : ℝ :=
  (S - (r : ℝ)) / (K + (r : ℝ))

lemma avgPlus_zero (K S : ℝ) : avgPlus K S 0 = S / K := by
  simp [avgPlus]

lemma avgMinus_zero (K S : ℝ) : avgMinus K S 0 = S / K := by
  simp [avgMinus]

lemma avgPlus_step (K S : ℝ) (hK : 0 < K) (d : ℕ) :
    avgPlus K S (d + 1) - avgPlus K S d =
      (K - S) / ((K + (d + 1 : ℕ)) * (K + d)) := by
  have h1 : K + (d : ℝ) ≠ 0 := by positivity
  have h2 : K + (d + 1 : ℕ) ≠ 0 := by positivity
  unfold avgPlus
  push_cast
  field_simp [h1, h2]
  ring

lemma avgMinus_step (K S : ℝ) (hK : 0 < K) (d : ℕ) :
    avgMinus K S d - avgMinus K S (d + 1) =
      (K + S) / ((K + (d + 1 : ℕ)) * (K + d)) := by
  have h1 : K + (d : ℝ) ≠ 0 := by positivity
  have h2 : K + (d + 1 : ℕ) ≠ 0 := by positivity
  unfold avgMinus
  push_cast
  field_simp [h1, h2]
  ring

lemma avgPlus_step_nonneg {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) (d : ℕ) :
    0 ≤ avgPlus K S (d + 1) - avgPlus K S d := by
  rw [avgPlus_step K S hK d]
  exact div_nonneg (by linarith) (by positivity)

lemma avgPlus_step_le {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) (hSge : -K ≤ S) (d : ℕ) :
    avgPlus K S (d + 1) - avgPlus K S d ≤ 2 / (K + 1) := by
  rw [avgPlus_step K S hK d]
  have hnum : K - S ≤ 2 * K := by linarith
  have hnum0 : 0 ≤ K - S := by linarith
  have hden_ge : K * (K + 1) ≤ (K + (d + 1 : ℕ)) * (K + d) := by
    have hd1 : K ≤ K + (d : ℝ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hd2 : K + 1 ≤ K + (d + 1 : ℕ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      linarith
    have hmul := mul_le_mul hd1 hd2 (by positivity) (by positivity)
    simpa [mul_comm] using hmul
  have hden_pos : 0 < (K + (d + 1 : ℕ)) * (K + d) := by positivity
  calc
    (K - S) / ((K + (d + 1 : ℕ)) * (K + d))
        ≤ (2 * K) / ((K + (d + 1 : ℕ)) * (K + d)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * K) / (K * (K + 1)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 2 / (K + 1) := by
          field_simp [ne_of_gt hK, ne_of_gt (by positivity : K + 1 > 0)]

lemma avgPlus_monotone {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) :
    Monotone (avgPlus K S) := by
  intro a b hab
  induction b with
  | zero => simp at hab; subst a; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      have h := ih hle
      have hstep := avgPlus_step_nonneg (K := K) (S := S) hK hS b
      linarith
    · exact le_rfl

lemma avgMinus_step_nonpos {K S : ℝ} (hK : 0 < K) (hS : -K ≤ S) (d : ℕ) :
    avgMinus K S (d + 1) - avgMinus K S d ≤ 0 := by
  have hstep := avgMinus_step K S hK d
  have hnum : 0 ≤ K + S := by linarith
  have hdiv : 0 ≤ (K + S) / ((K + (d + 1 : ℕ)) * (K + d)) := by positivity
  linarith

lemma avgMinus_step_abs_le {K S : ℝ} (hK : 0 < K) (hS : S ≤ K) (d : ℕ) :
    avgMinus K S d - avgMinus K S (d + 1) ≤ 2 / (K + 1) := by
  rw [avgMinus_step K S hK d]
  have hnum : K + S ≤ 2 * K := by linarith
  have hden_ge : K * (K + 1) ≤ (K + (d + 1 : ℕ)) * (K + d) := by
    have hd1 : K ≤ K + (d : ℝ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hd2 : K + 1 ≤ K + (d + 1 : ℕ) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast
      linarith
    have hmul := mul_le_mul hd1 hd2 (by positivity) (by positivity)
    simpa [mul_comm] using hmul
  calc
    (K + S) / ((K + (d + 1 : ℕ)) * (K + d))
        ≤ (2 * K) / ((K + (d + 1 : ℕ)) * (K + d)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * K) / (K * (K + 1)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 2 / (K + 1) := by
          field_simp [ne_of_gt hK, ne_of_gt (by positivity : K + 1 > 0)]

lemma avgMinus_antitone {K S : ℝ} (hK : 0 < K) (hS : -K ≤ S) :
    Antitone (avgMinus K S) := by
  intro a b hab
  induction b with
  | zero => simp at hab; subst a; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      have h := ih hle
      have hstep := avgMinus_step_nonpos (K := K) (S := S) hK hS b
      linarith
    · exact le_rfl


lemma one_sub_avgPlus (K S : ℝ) (r : ℕ) (hK : 0 < K) :
    1 - avgPlus K S r = (K - S) / (K + (r : ℝ)) := by
  unfold avgPlus
  have hden : K + (r : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma avgMinus_add_one (K S : ℝ) (r : ℕ) (hK : 0 < K) :
    avgMinus K S r + 1 = (S + K) / (K + (r : ℝ)) := by
  unfold avgMinus
  have hden : K + (r : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

lemma exists_blockLen_endpoint {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 * K / (K + (L : ℝ)) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * K / ε)
  refine ⟨N + 1, by omega, ?_⟩
  have hden : 0 < K + ((N + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  have hN' : 2 * K / ε ≤ (N : ℝ) := hN
  have hmul : 2 * K ≤ (N : ℝ) * ε := by
    have := (div_le_iff₀ hε).mp hN'
    linarith
  have hNL : (N : ℝ) ≤ K + ((N + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ K + 1 := by positivity
    push_cast
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hNL (le_of_lt hε)]

/-- One block extension step: from any average in `[-1,1]`, appending copies of
`+1` or `-1` reaches within `ε` of any target in `[-1,1]`, provided `2/(K+1) ≤ ε`,
and the averaging trajectory stays between the old and new averages. -/
lemma blockStep_exists {K S t ε : ℝ} (hK : 0 < K)
    (hm : |S / K| ≤ 1) (ht : |t| ≤ 1) (hε : 0 < ε)
    (hsmall : 2 / (K + 1) ≤ ε) :
    ∃ L : ℕ, 1 ≤ L ∧
      ((|avgPlus K S L - t| ≤ ε ∧
          ∀ r : ℕ, r ≤ L → S / K ≤ avgPlus K S r ∧
            avgPlus K S r ≤ avgPlus K S L) ∨
       (|avgMinus K S L - t| ≤ ε ∧
          ∀ r : ℕ, r ≤ L → avgMinus K S L ≤ avgMinus K S r ∧
            avgMinus K S r ≤ S / K)) := by
  classical
  have hm_bounds := abs_le.mp hm
  have ht_bounds := abs_le.mp ht
  have hSle : S ≤ K := by
    have := (div_le_iff₀ hK).mp hm_bounds.2
    simpa using this
  have hSge : -K ≤ S := by
    have := (le_div_iff₀ hK).mp hm_bounds.1
    simpa using this
  have hmonoP : Monotone (avgPlus K S) := avgPlus_monotone hK hSle
  have hantiM : Antitone (avgMinus K S) := avgMinus_antitone hK hSge
  by_cases hmt : S / K ≤ t
  · by_cases ht1 : t = 1
    · subst t
      obtain ⟨L, hL1, hLbound⟩ := exists_blockLen_endpoint (K := K) (ε := ε) hK hε
      have hS0 : 0 ≤ K - S := by linarith
      have hbound : 1 - avgPlus K S L ≤ ε := by
        rw [one_sub_avgPlus K S L hK]
        have hnum : K - S ≤ 2 * K := by linarith
        calc
          (K - S) / (K + (L : ℝ)) ≤ (2 * K) / (K + (L : ℝ)) := by
            exact div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ε := hLbound
      have hle_one : avgPlus K S L ≤ 1 := by
        unfold avgPlus
        rw [div_le_iff₀ (by positivity : 0 < K + (L : ℝ))]
        linarith [hSle]
      have habs : |avgPlus K S L - 1| ≤ ε := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      refine ⟨L, hL1, Or.inl ⟨by simpa using habs, ?_⟩⟩
      intro r hr
      constructor
      · have := hmonoP (Nat.zero_le r)
        simpa [avgPlus_zero] using this
      · exact hmonoP hr
    · have ht_lt_one : t < 1 := lt_of_le_of_ne ht_bounds.2 ht1
      have hposcoef : 0 < 1 - t := by linarith
      obtain ⟨N, hN⟩ := exists_nat_ge (max ((t * K - S) / (1 - t)) 1)
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
      have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
      have hNcross : t ≤ avgPlus K S N := by
        unfold avgPlus
        rw [le_div_iff₀ (by positivity : 0 < K + (N : ℝ))]
        have hNge : (t * K - S) / (1 - t) ≤ (N : ℝ) :=
          le_trans (le_max_left _ _) hN
        have hmul := (div_le_iff₀ hposcoef).mp hNge
        nlinarith
      have hex : ∃ r : ℕ, 1 ≤ r ∧ t ≤ avgPlus K S r := ⟨N, hN1, hNcross⟩
      let L := Nat.find hex
      have hLspec : 1 ≤ L ∧ t ≤ avgPlus K S L := Nat.find_spec hex
      have hL1 : 1 ≤ L := hLspec.1
      have hLcross : t ≤ avgPlus K S L := hLspec.2
      let d := L - 1
      have hLd : L = d + 1 := by omega
      have hprev_le_t : avgPlus K S d ≤ t := by
        by_cases hd0 : d = 0
        · rw [hd0]
          simpa [avgPlus_zero] using hmt
        · have hd1 : 1 ≤ d := by omega
          have hnot : ¬ (1 ≤ d ∧ t ≤ avgPlus K S d) :=
            Nat.find_min hex (by omega)
          exact le_of_lt (lt_of_not_ge fun hle => hnot ⟨hd1, hle⟩)
      have hstepd : avgPlus K S (d + 1) - avgPlus K S d ≤ 2 / (K + 1) :=
        avgPlus_step_le hK hSle hSge d
      have hdiff : avgPlus K S L - t ≤ ε := by
        calc
          avgPlus K S L - t
              = (avgPlus K S (d + 1) - avgPlus K S d) + (avgPlus K S d - t) := by
                rw [hLd]; ring
          _ ≤ 2 / (K + 1) + 0 := by linarith
          _ ≤ ε := by linarith
      have habs : |avgPlus K S L - t| ≤ ε := by
        rw [abs_le]
        constructor
        · linarith
        · exact hdiff
      refine ⟨L, hL1, Or.inl ⟨habs, ?_⟩⟩
      intro r hr
      constructor
      · have := hmonoP (Nat.zero_le r)
        simpa [avgPlus_zero] using this
      · exact hmonoP hr
  · have htm : t < S / K := lt_of_not_ge hmt
    by_cases htneg1 : t = -1
    · subst t
      obtain ⟨L, hL1, hLbound⟩ := exists_blockLen_endpoint (K := K) (ε := ε) hK hε
      have hSplus : 0 ≤ S + K := by linarith
      have hbound : avgMinus K S L + 1 ≤ ε := by
        rw [avgMinus_add_one K S L hK]
        have hnum : S + K ≤ 2 * K := by linarith
        calc
          (S + K) / (K + (L : ℝ)) ≤ (2 * K) / (K + (L : ℝ)) := by
            exact div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ε := hLbound
      have hnn : 0 ≤ avgMinus K S L + 1 := by
        rw [avgMinus_add_one K S L hK]
        exact div_nonneg hSplus (by positivity)
      have habs : |avgMinus K S L - (-1)| ≤ ε := by
        rw [show avgMinus K S L - (-1) = avgMinus K S L + 1 by ring]
        rw [abs_of_nonneg hnn]
        exact hbound
      refine ⟨L, hL1, Or.inr ⟨by simpa using habs, ?_⟩⟩
      intro r hr
      constructor
      · exact hantiM hr
      · have := hantiM (Nat.zero_le r)
        simpa [avgMinus_zero] using this
    · have ht_gt_neg1 : -1 < t := lt_of_le_of_ne ht_bounds.1 (Ne.symm htneg1)
      have hposcoef : 0 < 1 + t := by linarith
      obtain ⟨N, hN⟩ := exists_nat_ge (max ((S - t * K) / (1 + t)) 1)
      have hN1_real : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
      have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
      have hNcross : avgMinus K S N ≤ t := by
        unfold avgMinus
        rw [div_le_iff₀ (by positivity : 0 < K + (N : ℝ))]
        have hNge : (S - t * K) / (1 + t) ≤ (N : ℝ) :=
          le_trans (le_max_left _ _) hN
        have hmul := (div_le_iff₀ hposcoef).mp hNge
        nlinarith
      have hex : ∃ r : ℕ, 1 ≤ r ∧ avgMinus K S r ≤ t := ⟨N, hN1, hNcross⟩
      let L := Nat.find hex
      have hLspec : 1 ≤ L ∧ avgMinus K S L ≤ t := Nat.find_spec hex
      have hL1 : 1 ≤ L := hLspec.1
      have hLcross : avgMinus K S L ≤ t := hLspec.2
      let d := L - 1
      have hLd : L = d + 1 := by omega
      have hprev_gt_t : t < avgMinus K S d := by
        by_cases hd0 : d = 0
        · rw [hd0]
          simpa [avgMinus_zero] using htm
        · have hd1 : 1 ≤ d := by omega
          have hnot : ¬ (1 ≤ d ∧ avgMinus K S d ≤ t) :=
            Nat.find_min hex (by omega)
          exact lt_of_not_ge fun hle => hnot ⟨hd1, hle⟩
      have hstepd : avgMinus K S d - avgMinus K S (d + 1) ≤ 2 / (K + 1) :=
        avgMinus_step_abs_le hK hSle d
      have hdiff : t - avgMinus K S L ≤ ε := by
        calc
          t - avgMinus K S L
              ≤ avgMinus K S d - avgMinus K S L := by linarith
          _ = avgMinus K S d - avgMinus K S (d + 1) := by rw [hLd]
          _ ≤ 2 / (K + 1) := hstepd
          _ ≤ ε := hsmall
      have habs : |avgMinus K S L - t| ≤ ε := by
        rw [abs_le]
        constructor
        · linarith
        · linarith
      refine ⟨L, hL1, Or.inr ⟨habs, ?_⟩⟩
      intro r hr
      constructor
      · exact hantiM hr
      · have := hantiM (Nat.zero_le r)
        simpa [avgMinus_zero] using this


/-- The averaging trajectory of a block stays between its initial and final averages. -/
def SegBetween (K S : ℝ) (L : ℕ) (s : ℝ) : Prop :=
  (s = 1 ∧ ∀ r : ℕ, r ≤ L → S / K ≤ avgPlus K S r ∧
      avgPlus K S r ≤ avgPlus K S L) ∨
    (s = -1 ∧ ∀ r : ℕ, r ≤ L → avgMinus K S L ≤ avgMinus K S r ∧
      avgMinus K S r ≤ S / K)

lemma blockStep_exists_with_sign {K S t ε : ℝ} (hK : 0 < K)
    (hm : |S / K| ≤ 1) (ht : |t| ≤ 1) (hε : 0 < ε)
    (hsmall : 2 / (K + 1) ≤ ε) :
    ∃ (L : ℕ) (s : ℝ), 1 ≤ L ∧ (s = 1 ∨ s = -1) ∧
      |(S + s * (L : ℝ)) / (K + (L : ℝ)) - t| ≤ ε ∧
      SegBetween K S L s := by
  rcases blockStep_exists (K := K) (S := S) (t := t) (ε := ε) hK hm ht hε hsmall with
    ⟨L, hL, hp | hm'⟩
  · refine ⟨L, 1, hL, Or.inl rfl, ?_, Or.inl ⟨rfl, hp.2⟩⟩
    simpa [avgPlus] using hp.1
  · refine ⟨L, -1, hL, Or.inr rfl, ?_, Or.inr ⟨rfl, hm'.2⟩⟩
    simpa [avgMinus, sub_eq_add_neg] using hm'.1

/-- State after `j` blocks: total prefix length `K`, signed prefix sum `S`. -/
structure StageState (j : ℕ) where
  K : ℕ
  S : ℝ
  hK : 0 < K
  hlarge : j + 1 ≤ K
  hm : |S / (K : ℝ)| ≤ 1

/-- The choice of the `j`-th block. -/
structure BlockChoice (t : ℕ → ℝ) (j : ℕ) (st : StageState j) where
  L : ℕ
  s : ℝ
  hL : 1 ≤ L
  hs : s = 1 ∨ s = -1
  approx : |(st.S + s * (L : ℝ)) / ((st.K : ℝ) + (L : ℝ)) - t j| ≤
    4 / ((j : ℝ) + 2)
  between : SegBetween (st.K : ℝ) st.S L s

/-- The initial state: prefix of length `1` containing only `+1`. -/
def initialState : StageState 0 where
  K := 1
  S := 1
  hK := by norm_num
  hlarge := by norm_num
  hm := by norm_num

/-- Choose a block from a state using the extension lemma. -/
noncomputable def stepChoice (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ)
    (st : StageState j) : BlockChoice t j st := by
  classical
  have hKreal : (0 : ℝ) < (st.K : ℝ) := by exact_mod_cast st.hK
  have hjge : (j : ℝ) + 2 ≤ (st.K : ℝ) + 1 := by
    have := st.hlarge
    have : (j : ℝ) + 1 ≤ (st.K : ℝ) := by exact_mod_cast this
    linarith
  have hjpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hp1 : (0 : ℝ) < (st.K : ℝ) + 1 := by positivity
  have hinv : 1 / ((st.K : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
    one_div_le_one_div_of_le hjpos hjge
  have hsmall : 2 / ((st.K : ℝ) + 1) ≤ 4 / ((j : ℝ) + 2) := by
    calc
      2 / ((st.K : ℝ) + 1) = 2 * (1 / ((st.K : ℝ) + 1)) := by ring
      _ ≤ 2 * (1 / ((j : ℝ) + 2)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 2 / ((j : ℝ) + 2) := by ring
      _ ≤ 4 / ((j : ℝ) + 2) := by
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hjpos)
  have hε : 0 < 4 / ((j : ℝ) + 2) := by positivity
  have hex :=
    blockStep_exists_with_sign (K := (st.K : ℝ)) (S := st.S) (t := t j)
      (ε := 4 / ((j : ℝ) + 2)) hKreal st.hm (ht j) hε hsmall
  let L := Classical.choose hex
  have hL_ex := Classical.choose_spec hex
  let s := Classical.choose hL_ex
  have hsprop := Classical.choose_spec hL_ex
  exact { L := L, s := s, hL := hsprop.1, hs := hsprop.2.1, approx := hsprop.2.2.1, between := hsprop.2.2.2 }

/-- Advance a state by one chosen block. -/
noncomputable def nextState (t : ℕ → ℝ) {j : ℕ} (st : StageState j)
    (c : BlockChoice t j st) : StageState (j + 1) where
  K := st.K + c.L
  S := st.S + c.s * (c.L : ℝ)
  hK := by
    have := st.hK
    omega
  hlarge := by
    have := st.hlarge
    have := c.hL
    omega
  hm := by
    have hKpos : (0 : ℝ) < (st.K : ℝ) := by exact_mod_cast st.hK
    have hKnew_nat : 0 < st.K + c.L := by
      have := st.hK
      omega
    have hKnew : (0 : ℝ) < ((st.K + c.L : ℕ) : ℝ) := by exact_mod_cast hKnew_nat
    have hSabs : |st.S| ≤ (st.K : ℝ) := by
      have h := abs_le.mp st.hm
      have h1 : -1 ≤ st.S / (st.K : ℝ) := h.1
      have h2 : st.S / (st.K : ℝ) ≤ 1 := h.2
      exact abs_le.mpr ⟨by
        have := (le_div_iff₀ hKpos).mp h1
        simpa using this, by
        have := (div_le_iff₀ hKpos).mp h2
        simpa using this⟩
    have hsabs : |c.s| = 1 := by
      rcases c.hs with h | h <;> simp [h]
    have hSabs' : |st.S + c.s * (c.L : ℝ)| ≤ (st.K : ℝ) + (c.L : ℝ) := by
      calc
        |st.S + c.s * (c.L : ℝ)| ≤ |st.S| + |c.s * (c.L : ℝ)| := abs_add_le _ _
        _ = |st.S| + |c.s| * |(c.L : ℝ)| := by rw [abs_mul]
        _ = |st.S| + (c.L : ℝ) := by
          have hLabs : |(c.L : ℝ)| = (c.L : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg (c.L))
          rw [hsabs, one_mul, hLabs]
        _ ≤ (st.K : ℝ) + (c.L : ℝ) := by linarith
    rw [abs_div, abs_of_pos hKnew]
    have hcast : ((st.K + c.L : ℕ) : ℝ) = (st.K : ℝ) + (c.L : ℝ) := by push_cast; ring
    rw [hcast]
    calc
      |st.S + c.s * (c.L : ℝ)| / ((st.K : ℝ) + (c.L : ℝ))
          ≤ ((st.K : ℝ) + (c.L : ℝ)) / ((st.K : ℝ) + (c.L : ℝ)) := by
            exact div_le_div_of_nonneg_right hSabs' (by positivity)
      _ = 1 := by
        have hden : (st.K : ℝ) + (c.L : ℝ) ≠ 0 := by positivity
        field_simp [hden]

/-- State sequence generated by the greedy block choices. -/
noncomputable def states (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (j : ℕ) → StageState j
  | 0 => initialState
  | j + 1 =>
      let st := states t ht j
      let c := stepChoice t ht j st
      nextState t st c

/-- The block chosen at stage `j`. -/
noncomputable def blockChoiceAt (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    BlockChoice t j (states t ht j) :=
  stepChoice t ht j (states t ht j)

@[simp] lemma states_succ (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    states t ht (j + 1) =
      nextState t (states t ht j) (blockChoiceAt t ht j) := by
  rfl

@[simp] lemma states_succ_K (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (states t ht (j + 1)).K =
      (states t ht j).K + (blockChoiceAt t ht j).L := by
  rw [states_succ]
  rfl

@[simp] lemma states_succ_S (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (states t ht (j + 1)).S =
      (states t ht j).S + (blockChoiceAt t ht j).s * ((blockChoiceAt t ht j).L : ℝ) := by
  rw [states_succ]
  rfl

lemma states_K_lt_succ (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (states t ht j).K < (states t ht (j + 1)).K := by
  rw [states_succ_K]
  have := (blockChoiceAt t ht j).hL
  omega

lemma states_K_strictMono (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    StrictMono (fun j => (states t ht j).K) :=
  strictMono_nat_of_lt_succ (states_K_lt_succ t ht)

lemma states_K_ge (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    j + 1 ≤ (states t ht j).K :=
  (states t ht j).hlarge


/-- Existence of a block boundary beyond any given index. -/
lemma exists_stateK_gt (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (n : ℕ) :
    ∃ j : ℕ, n < (states t ht (j + 1)).K := by
  refine ⟨n, ?_⟩
  have hge := states_K_ge t ht (n + 1)
  omega

/-- The ±1 profile produced by the greedy block construction. -/
noncomputable def intervalProfile (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (n : ℕ) : ℝ :=
  if n < (states t ht 0).K then 1
  else
    let j := Nat.find (exists_stateK_gt t ht n)
    (blockChoiceAt t ht j).s

lemma stateK_zero (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) :
    (states t ht 0).K = 1 := by
  simp [states, initialState]

lemma intervalProfile_eq_block (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) {j n : ℕ}
    (hlo : (states t ht j).K ≤ n)
    (hhi : n < (states t ht (j + 1)).K) :
    intervalProfile t ht n = (blockChoiceAt t ht j).s := by
  have hnlt : ¬ n < (states t ht 0).K := by
    rw [stateK_zero]
    have hle : 1 ≤ (states t ht j).K := by
      have := states_K_ge t ht j
      omega
    omega
  have hfind : Nat.find (exists_stateK_gt t ht n) = j := by
    apply le_antisymm
    · exact Nat.find_min' (exists_stateK_gt t ht n) hhi
    · by_contra hnot
      have hlt : Nat.find (exists_stateK_gt t ht n) < j := lt_of_not_ge hnot
      have hspec := Nat.find_spec (exists_stateK_gt t ht n)
      have hmono : (states t ht (Nat.find (exists_stateK_gt t ht n) + 1)).K ≤
          (states t ht j).K :=
        (states_K_strictMono t ht).monotone (by omega)
      exact not_lt_of_ge (le_trans hmono hlo) hspec
  unfold intervalProfile
  rw [if_neg hnlt]
  change (blockChoiceAt t ht (Nat.find (exists_stateK_gt t ht n))).s =
    (blockChoiceAt t ht j).s
  rw [hfind]

lemma intervalProfile_pm1 (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (n : ℕ) :
    intervalProfile t ht n = 1 ∨ intervalProfile t ht n = -1 := by
  unfold intervalProfile
  by_cases hn : n < (states t ht 0).K
  · simp [hn]
  · simp only [hn, if_false]
    exact (blockChoiceAt t ht (Nat.find (exists_stateK_gt t ht n))).hs

/-- Summing the profile over the first `K_j` terms recovers the state sum `S_j`. -/
lemma sum_intervalProfile_range_stateK (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    (∑ n ∈ Finset.range (states t ht j).K, intervalProfile t ht n) =
      (states t ht j).S := by
  induction j with
  | zero =>
    have hK0 : (states t ht 0).K = 1 := stateK_zero t ht
    rw [hK0]
    simp [states, initialState, intervalProfile]
  | succ j ih =>
    rw [states_succ_K, Finset.sum_range_add, ih]
    let c := blockChoiceAt t ht j
    have htail : (∑ x ∈ Finset.range c.L,
        intervalProfile t ht ((states t ht j).K + x)) = c.s * (c.L : ℝ) := by
      calc
        (∑ x ∈ Finset.range c.L,
            intervalProfile t ht ((states t ht j).K + x))
            = ∑ _x ∈ Finset.range c.L, c.s := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have hxlt : x < c.L := Finset.mem_range.mp hx
              apply intervalProfile_eq_block
              · omega
              · rw [states_succ_K]
                have hxlt' : x < (blockChoiceAt t ht j).L := hxlt
                omega
        _ = c.s * (c.L : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    rw [htail]
    rw [states_succ_S]


/-- Partial sums of the profile between two consecutive block boundaries. -/
lemma sum_intervalProfile_range_of_le_stateSucc (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    {j K : ℕ} (hlo : (states t ht j).K ≤ K)
    (hhi : K ≤ (states t ht (j + 1)).K) :
    (∑ n ∈ Finset.range K, intervalProfile t ht n) =
      (states t ht j).S +
        (blockChoiceAt t ht j).s * ((K - (states t ht j).K : ℕ) : ℝ) := by
  let r := K - (states t ht j).K
  have hK_eq : K = (states t ht j).K + r := by omega
  have hsplit := Finset.sum_range_add (f := intervalProfile t ht)
    (n := (states t ht j).K) (m := r)
  rw [← hK_eq] at hsplit
  rw [hsplit, sum_intervalProfile_range_stateK]
  have htail : (∑ x ∈ Finset.range r,
      intervalProfile t ht ((states t ht j).K + x)) =
      (blockChoiceAt t ht j).s * (r : ℝ) := by
    have hsuccK := states_succ_K t ht j
    have hr_le : r ≤ (blockChoiceAt t ht j).L := by
      dsimp [r]
      omega
    calc
      (∑ x ∈ Finset.range r,
          intervalProfile t ht ((states t ht j).K + x))
          = ∑ _x ∈ Finset.range r, (blockChoiceAt t ht j).s := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxlt : x < r := Finset.mem_range.mp hx
            apply intervalProfile_eq_block
            · omega
            · rw [hsuccK]
              omega
      _ = (blockChoiceAt t ht j).s * (r : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  rw [htail]

/-- The mean `S_j / K_j` at a block boundary. -/
noncomputable def stateMean (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) : ℝ :=
  (states t ht j).S / ((states t ht j).K : ℝ)

lemma stateMean_eq_avgPlus (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (hs : (blockChoiceAt t ht j).s = 1) :
    stateMean t ht (j + 1) =
      avgPlus ((states t ht j).K : ℝ) (states t ht j).S (blockChoiceAt t ht j).L := by
  unfold stateMean avgPlus
  rw [states_succ_S, states_succ_K, hs]
  push_cast
  ring

lemma stateMean_eq_avgMinus (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    (hs : (blockChoiceAt t ht j).s = -1) :
    stateMean t ht (j + 1) =
      avgMinus ((states t ht j).K : ℝ) (states t ht j).S (blockChoiceAt t ht j).L := by
  unfold stateMean avgMinus
  rw [states_succ_S, states_succ_K, hs]
  push_cast
  ring

/-- Between consecutive block boundaries, the running mean stays between the two
boundary means. -/
lemma runMean_intervalProfile_between (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1)
    {j K : ℕ} (hlo : (states t ht j).K ≤ K)
    (hhi : K ≤ (states t ht (j + 1)).K) :
    (stateMean t ht j ≤ runMean (intervalProfile t ht) K ∧
        runMean (intervalProfile t ht) K ≤ stateMean t ht (j + 1)) ∨
      (stateMean t ht (j + 1) ≤ runMean (intervalProfile t ht) K ∧
        runMean (intervalProfile t ht) K ≤ stateMean t ht j) := by
  let r := K - (states t ht j).K
  have hsuccK := states_succ_K t ht j
  have hr_le : r ≤ (blockChoiceAt t ht j).L := by
    dsimp [r]
    omega
  have hsum := sum_intervalProfile_range_of_le_stateSucc t ht hlo hhi
  have hrun_eq : runMean (intervalProfile t ht) K =
      ((states t ht j).S + (blockChoiceAt t ht j).s * (r : ℝ)) /
        (((states t ht j).K : ℝ) + (r : ℝ)) := by
    rw [runMean, runSum, hsum]
    have hKcast : (K : ℝ) = ((states t ht j).K : ℝ) + (r : ℝ) := by
      have hK : K = (states t ht j).K + r := by omega
      rw [hK]
      push_cast
      ring
    rw [hKcast, div_eq_mul_inv, mul_comm]
  rcases (blockChoiceAt t ht j).between with ⟨hs1, hbetween⟩ | ⟨hsm1, hbetween⟩
  · have havg : runMean (intervalProfile t ht) K =
        avgPlus ((states t ht j).K : ℝ) (states t ht j).S r := by
      simpa [avgPlus, hs1] using hrun_eq
    have hbounds := hbetween r hr_le
    have hsucc : avgPlus ((states t ht j).K : ℝ) (states t ht j).S
        (blockChoiceAt t ht j).L = stateMean t ht (j + 1) :=
      (stateMean_eq_avgPlus t ht hs1).symm
    refine Or.inl ⟨?_, ?_⟩
    · rw [havg]
      simpa [stateMean] using hbounds.1
    · rw [havg]
      simpa [hsucc] using hbounds.2
  · have havg : runMean (intervalProfile t ht) K =
        avgMinus ((states t ht j).K : ℝ) (states t ht j).S r := by
      simpa [avgMinus, hsm1, sub_eq_add_neg] using hrun_eq
    have hbounds := hbetween r hr_le
    have hsucc : avgMinus ((states t ht j).K : ℝ) (states t ht j).S
        (blockChoiceAt t ht j).L = stateMean t ht (j + 1) :=
      (stateMean_eq_avgMinus t ht hsm1).symm
    refine Or.inr ⟨?_, ?_⟩
    · rw [havg, ← hsucc]
      exact hbounds.1
    · rw [havg]
      simpa [stateMean] using hbounds.2


lemma stateMean_succ_sub_t_le (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    |stateMean t ht (j + 1) - t j| ≤ 4 / ((j : ℝ) + 2) := by
  have heq : stateMean t ht (j + 1) =
      ((states t ht j).S + (blockChoiceAt t ht j).s * ((blockChoiceAt t ht j).L : ℝ)) /
        (((states t ht j).K : ℝ) + ((blockChoiceAt t ht j).L : ℝ)) := by
    unfold stateMean
    rw [states_succ_S, states_succ_K]
    push_cast
    ring
  rw [heq]
  exact (blockChoiceAt t ht j).approx

lemma runMean_intervalProfile_stateK (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (j : ℕ) :
    runMean (intervalProfile t ht) (states t ht j).K = stateMean t ht j := by
  unfold runMean runSum stateMean
  rw [sum_intervalProfile_range_stateK]
  ring

/-- For `K` in the `j`-th block with `j ≥ 1`, the running mean is within
`4/(j+1)` of the target interval `[α,β]` (assuming all targets lie there). -/
lemma runMean_intervalProfile_mem_expanded {t : ℕ → ℝ} {ht : ∀ j, |t j| ≤ 1}
    {α β : ℝ} (ht_mem : ∀ j, t j ∈ Set.Icc α β) {j K : ℕ} (hj : 1 ≤ j)
    (hlo : (states t ht j).K ≤ K) (hhi : K ≤ (states t ht (j + 1)).K) :
    α - 4 / ((j : ℝ) + 1) ≤ runMean (intervalProfile t ht) K ∧
      runMean (intervalProfile t ht) K ≤ β + 4 / ((j : ℝ) + 1) := by
  have hj_eq : j = (j - 1) + 1 := by omega
  have happrox_j : |stateMean t ht j - t (j - 1)| ≤ 4 / ((j : ℝ) + 1) := by
    have h := stateMean_succ_sub_t_le t ht (j - 1)
    have hjn : j - 1 + 1 = j := by omega
    rw [hjn] at h
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hj_eq
      push_cast at this
      linarith
    have hden : (((j - 1 : ℕ) : ℝ) + 2) = (j : ℝ) + 1 := by linarith
    simpa [hden] using h
  have happrox_succ : |stateMean t ht (j + 1) - t j| ≤ 4 / ((j : ℝ) + 1) := by
    have h := stateMean_succ_sub_t_le t ht j
    have hle : 4 / ((j : ℝ) + 2) ≤ 4 / ((j : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    exact le_trans h hle
  have hm_j_bounds := abs_le.mp happrox_j
  have hm_succ_bounds := abs_le.mp happrox_succ
  have ht_prev := Set.mem_Icc.mp (ht_mem (j - 1))
  have ht_j := Set.mem_Icc.mp (ht_mem j)
  have hm_low : α - 4 / ((j : ℝ) + 1) ≤ stateMean t ht j ∧
      stateMean t ht j ≤ β + 4 / ((j : ℝ) + 1) := by
    constructor <;> linarith [hm_j_bounds.1, hm_j_bounds.2, ht_prev.1, ht_prev.2]
  have hm_succ_low : α - 4 / ((j : ℝ) + 1) ≤ stateMean t ht (j + 1) ∧
      stateMean t ht (j + 1) ≤ β + 4 / ((j : ℝ) + 1) := by
    constructor <;> linarith [hm_succ_bounds.1, hm_succ_bounds.2, ht_j.1, ht_j.2]
  rcases runMean_intervalProfile_between t ht hlo hhi with h | h
  · constructor
    · linarith [h.1, hm_low.1]
    · linarith [h.2, hm_succ_low.2]
  · constructor
    · linarith [h.1, hm_succ_low.1]
    · linarith [h.2, hm_low.2]

lemma exists_four_div_add_one_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 1 ≤ J ∧ 4 / ((J : ℝ) + 1) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have hNJ : (4 / δ) < (max N 1 : ℕ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have hJpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hJpos]
  have hmul : 4 < ((max N 1 : ℕ) : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hNJ
    linarith
  nlinarith


/-- Main theorem: for every closed interval `[α,β] ⊆ [-1,1]` there is a `{±1}`-valued
profile whose running means have exactly `[α,β]` as their cluster set. -/
theorem exists_pm1_profile_runMean_cluster_Icc {α β : ℝ}
    (hα : -1 ≤ α) (hβ : β ≤ 1) (hαβ : α ≤ β) :
    ∃ p : ℕ → ℝ, (∀ n, p n = 1 ∨ p n = -1) ∧
      SeqCluster (runMean p) = Set.Icc α β := by
  classical
  haveI : Nonempty (Set.Icc α β) := ⟨⟨α, le_rfl, hαβ⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Set.Icc α β)
  let t : ℕ → ℝ := fun n => ((u (Nat.unpair n).1 : Set.Icc α β) : ℝ)
  have ht_mem : ∀ n, t n ∈ Set.Icc α β := fun n => (u (Nat.unpair n).1).2
  have ht_abs : ∀ n, |t n| ≤ 1 := by
    intro n
    have hb := Set.mem_Icc.mp (ht_mem n)
    rw [abs_le]
    constructor <;> linarith [hα, hβ, hb.1, hb.2]
  have ht_tail_dense : ∀ (J : ℕ) (y : ℝ), y ∈ Set.Icc α β → ∀ ε > 0,
      ∃ j ≥ J, |t j - y| < ε := by
    intro J y hy ε hε
    let ys : Set.Icc α β := ⟨y, hy⟩
    have hcl : ys ∈ closure (Set.range u) := by
      rw [hu.closure_eq]
      trivial
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨z, hz, hdist⟩ := hcl ε hε
    rcases hz with ⟨k, rfl⟩
    refine ⟨Nat.pair k J, ?_, ?_⟩
    · simpa using Nat.unpair_right_le (Nat.pair k J)
    · have hd : dist y ((u k : Set.Icc α β) : ℝ) < ε := by
        simpa [ys, Subtype.dist_eq] using hdist
      have hd' : |y - ((u k : Set.Icc α β) : ℝ)| < ε := by
        simpa [Real.dist_eq] using hd
      have hd'' : |((u k : Set.Icc α β) : ℝ) - y| < ε := by
        simpa [abs_sub_comm] using hd'
      simpa [t, Nat.unpair_pair] using hd''
  let p : ℕ → ℝ := intervalProfile t ht_abs
  have hpm1 : ∀ n, p n = 1 ∨ p n = -1 := intervalProfile_pm1 t ht_abs
  have hsubset : SeqCluster (runMean p) ⊆ Set.Icc α β := by
    intro x hx
    rw [Set.mem_Icc]
    constructor
    · by_contra hnot
      have hxlt : x < α := lt_of_not_ge hnot
      let δ : ℝ := (α - x) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨J, hJ1, hJsmall⟩ := exists_four_div_add_one_lt hδ
      rw [mem_seqCluster_iff] at hx
      obtain ⟨K, hKge, hKclose⟩ := hx δ hδ (states t ht_abs J).K
      let j := Nat.find (exists_stateK_gt t ht_abs K)
      have hjhi : K < (states t ht_abs (j + 1)).K :=
        Nat.find_spec (exists_stateK_gt t ht_abs K)
      have hKge2 : 2 ≤ K := by
        have hKJ : (states t ht_abs J).K ≤ K := hKge
        have hJle : 1 ≤ J := hJ1
        have h1leJ : (states t ht_abs 1).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hJle
        have h2 : 2 ≤ (states t ht_abs 1).K := states_K_ge t ht_abs 1
        omega
      have hjlo : (states t ht_abs j).K ≤ K := by
        by_contra hle
        have hlt : K < (states t ht_abs j).K := lt_of_not_ge hle
        by_cases hj0 : j = 0
        · have hKj1 : (states t ht_abs j).K = 1 := by
            rw [hj0]
            exact stateK_zero t ht_abs
          rw [hKj1] at hlt
          omega
        · have hjm : j - 1 < j := by omega
          have hpred : j = (j - 1) + 1 := by omega
          have hcontra := Nat.find_min (exists_stateK_gt t ht_abs K) hjm
          apply hcontra
          rw [← hpred]
          exact hlt
      have hJj : J ≤ j := by
        by_contra hltJ
        have hle : j + 1 ≤ J := by omega
        have hmono : (states t ht_abs (j + 1)).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hle
        omega
      have hj1 : 1 ≤ j := le_trans hJ1 hJj
      have hexp := runMean_intervalProfile_mem_expanded ht_mem hj1 hjlo (le_of_lt hjhi)
      have hratio_le : 4 / ((j : ℝ) + 1) ≤ 4 / ((J : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hJj
        linarith
      have hratio_small : 4 / ((j : ℝ) + 1) < δ :=
        lt_of_le_of_lt hratio_le hJsmall
      have hclose_lt : runMean p K < x + δ := by
        have := (abs_lt.mp hKclose).2
        linarith
      have halpha : x + δ = α - δ := by dsimp [δ]; ring
      have hlow := hexp.1
      linarith
    · by_contra hnot
      have hxgt : β < x := lt_of_not_ge hnot
      let δ : ℝ := (x - β) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨J, hJ1, hJsmall⟩ := exists_four_div_add_one_lt hδ
      rw [mem_seqCluster_iff] at hx
      obtain ⟨K, hKge, hKclose⟩ := hx δ hδ (states t ht_abs J).K
      let j := Nat.find (exists_stateK_gt t ht_abs K)
      have hjhi : K < (states t ht_abs (j + 1)).K :=
        Nat.find_spec (exists_stateK_gt t ht_abs K)
      have hKge2 : 2 ≤ K := by
        have hKJ : (states t ht_abs J).K ≤ K := hKge
        have h1leJ : (states t ht_abs 1).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hJ1
        have h2 : 2 ≤ (states t ht_abs 1).K := states_K_ge t ht_abs 1
        omega
      have hjlo : (states t ht_abs j).K ≤ K := by
        by_contra hle
        have hlt : K < (states t ht_abs j).K := lt_of_not_ge hle
        by_cases hj0 : j = 0
        · have hKj1 : (states t ht_abs j).K = 1 := by
            rw [hj0]
            exact stateK_zero t ht_abs
          rw [hKj1] at hlt
          omega
        · have hjm : j - 1 < j := by omega
          have hpred : j = (j - 1) + 1 := by omega
          have hcontra := Nat.find_min (exists_stateK_gt t ht_abs K) hjm
          apply hcontra
          rw [← hpred]
          exact hlt
      have hJj : J ≤ j := by
        by_contra hltJ
        have hle : j + 1 ≤ J := by omega
        have hmono : (states t ht_abs (j + 1)).K ≤ (states t ht_abs J).K :=
          (states_K_strictMono t ht_abs).monotone hle
        omega
      have hj1 : 1 ≤ j := le_trans hJ1 hJj
      have hexp := runMean_intervalProfile_mem_expanded ht_mem hj1 hjlo (le_of_lt hjhi)
      have hratio_le : 4 / ((j : ℝ) + 1) ≤ 4 / ((J : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hJj
        linarith
      have hratio_small : 4 / ((j : ℝ) + 1) < δ :=
        lt_of_le_of_lt hratio_le hJsmall
      have hclose_gt : x - δ < runMean p K := by
        have := (abs_lt.mp hKclose).1
        linarith
      have hbeta : x - δ = β + δ := by dsimp [δ]; ring
      have hhigh := hexp.2
      linarith
  have hsupset : Set.Icc α β ⊆ SeqCluster (runMean p) := by
    intro x hx
    rw [mem_seqCluster_iff]
    intro ε hε N
    obtain ⟨J0, hJ01, hJ0small⟩ := exists_four_div_add_one_lt (by positivity : (0 : ℝ) < ε / 2)
    let J := max J0 N
    have hJ0leJ : J0 ≤ J := le_max_left _ _
    have hNleJ : N ≤ J := le_max_right _ _
    obtain ⟨j, hjJ, htj_close⟩ := ht_tail_dense J x hx (ε / 2) (half_pos hε)
    refine ⟨(states t ht_abs (j + 1)).K, ?_, ?_⟩
    · have hge := states_K_ge t ht_abs (j + 1)
      omega
    · rw [runMean_intervalProfile_stateK]
      have happrox := stateMean_succ_sub_t_le t ht_abs j
      have hratio_le : 4 / ((j : ℝ) + 2) ≤ 4 / ((J0 : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hjJ0 : (J0 : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast (le_trans hJ0leJ hjJ)
        linarith
      have happrox_small : 4 / ((j : ℝ) + 2) < ε / 2 :=
        lt_of_le_of_lt hratio_le hJ0small
      have hclose : |stateMean t ht_abs (j + 1) - x| < ε := by
        calc
          |stateMean t ht_abs (j + 1) - x|
              = |(stateMean t ht_abs (j + 1) - t j) + (t j - x)| := by ring_nf
          _ ≤ |stateMean t ht_abs (j + 1) - t j| + |t j - x| := abs_add_le _ _
          _ < ε / 2 + ε / 2 := by linarith [happrox_small, htj_close]
          _ = ε := by ring
      simpa [Real.dist_eq] using hclose
  have hEq : SeqCluster (runMean p) = Set.Icc α β :=
    Set.Subset.antisymm hsubset hsupset
  exact ⟨p, hpm1, hEq⟩

/-- Real cluster points of a function `g : ℝ → ℝ` along `T → +∞`. -/
def RealCluster (g : ℝ → ℝ) : Set ℝ :=
  {x | MapClusterPt x atTop g}

lemma mem_realCluster_iff {g : ℝ → ℝ} {x : ℝ} :
    x ∈ RealCluster g ↔ ∀ ε > 0, ∀ R : ℝ, ∃ T ≥ R, |g T - x| < ε := by
  change MapClusterPt x atTop g ↔ _
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε R
    have hmem : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
    have hfreq := h _ hmem
    rw [frequently_atTop] at hfreq
    obtain ⟨T, hRT, hT⟩ := hfreq R
    exact ⟨T, hRT, by simpa [Metric.mem_ball, Real.dist_eq] using hT⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro R
    obtain ⟨T, hRT, hT⟩ := h ε hε R
    refine ⟨T, hRT, ?_⟩
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hT)

/-- Transfer along `T ↦ ⌊T/Δ⌋`: a real function infinitesimally close to
`h ⌊T/Δ⌋` has the same cluster points as the sequence `h`. -/
theorem realCluster_eq_seqCluster_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) :
    RealCluster g = SeqCluster h := by
  apply Set.Subset.antisymm
  · -- real cluster point of `g` gives a cluster point of `h`
    intro x hx
    rw [mem_seqCluster_iff]
    intro ε hε N
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    rw [mem_realCluster_iff] at hx
    let R : ℝ := max ((N : ℝ) * Δ) T0
    obtain ⟨T, hTR, hTnear⟩ := hx δ hδ R
    let n : ℕ := Nat.floor (T / Δ)
    have hTN : (N : ℝ) ≤ T / Δ := by
      have h1 : (N : ℝ) * Δ ≤ T := le_trans (le_max_left _ _) hTR
      rw [le_div_iff₀ hΔ]
      linarith
    have hnN : N ≤ n := by
      apply (Nat.le_floor_iff ?_).mpr hTN
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact le_trans this hTN
    have hnT : |g T - h n| < δ := by
      have hT0le : T0 ≤ T := le_trans (le_max_right _ _) hTR
      have := hT0 T hT0le
      simpa [Real.dist_eq, n] using this
    refine ⟨n, hnN, ?_⟩
    calc
      |h n - x| = |(h n - g T) + (g T - x)| := by ring_nf
      _ ≤ |h n - g T| + |g T - x| := abs_add_le _ _
      _ = |g T - h n| + |g T - x| := by rw [abs_sub_comm]
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring
  · -- sequence cluster point of `h` gives a real cluster point of `g`
    intro x hx
    rw [mem_realCluster_iff]
    intro ε hε R
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    let N : ℕ := Nat.ceil (max R T0 / Δ) + 1
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [mem_seqCluster_iff] at hx
    obtain ⟨n, hnN, hnx⟩ := hx δ hδ N
    let T : ℝ := (n : ℝ) * Δ
    have hfloor : Nat.floor (T / Δ) = n := by
      dsimp [T]
      rw [mul_div_cancel_right₀ _ (ne_of_gt hΔ)]
      simp
    have hTn : T ≥ R ∧ T ≥ T0 := by
      have hNle : (N : ℝ) ≤ n := by exact_mod_cast hnN
      have hceil : max R T0 / Δ < (N : ℝ) := by
        dsimp [N]
        have hle : max R T0 / Δ ≤ (Nat.ceil (max R T0 / Δ) : ℝ) := Nat.le_ceil _
        have : (Nat.ceil (max R T0 / Δ) : ℝ) < (Nat.ceil (max R T0 / Δ) + 1 : ℕ) := by
          push_cast
          linarith
        linarith
      have hmaxlt : max R T0 < (N : ℝ) * Δ := by
        have := (div_lt_iff₀ hΔ).mp hceil
        simpa using this
      have hmaxle : max R T0 < (n : ℝ) * Δ :=
        lt_of_lt_of_le hmaxlt (mul_le_mul_of_nonneg_right hNle (le_of_lt hΔ))
      constructor
      · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmaxle)
      · exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmaxle)
    have hcloseT : |g T - h n| < δ := by
      have := hT0 T hTn.2
      simpa [Real.dist_eq, hfloor] using this
    refine ⟨T, hTn.1, ?_⟩
    calc
      |g T - x| = |(g T - h n) + (h n - x)| := by ring_nf
      _ ≤ |g T - h n| + |h n - x| := abs_add_le _ _
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring

/-- Liminf/limsup transfer under an infinitesimal error along `⌊T/Δ⌋`. -/
theorem liminf_limsup_eq_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ} {C : ℝ} (hh : ∀ n, |h n| ≤ C)
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) :
    liminf g atTop = liminf h atTop ∧ limsup g atTop = limsup h atTop := by
  have hclusters := realCluster_eq_seqCluster_floor hΔ hclose
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (h 0)) (hh 0)
  -- eventual bounds for `g`
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose 1 zero_lt_one
  have hg_event_low : ∀ᶠ T : ℝ in atTop, -(C + 1) ≤ g T := by
    filter_upwards [Filter.eventually_ge_atTop T0] with T hT
    have hd : |g T - h (Nat.floor (T / Δ))| < 1 := by
      have := hT0 T hT
      simpa [Real.dist_eq] using this
    have hb := hh (Nat.floor (T / Δ))
    linarith [(abs_le.mp (le_of_lt hd)).1, neg_abs_le (h (Nat.floor (T / Δ))), neg_abs_le (g T)]
  have hg_event_high : ∀ᶠ T : ℝ in atTop, g T ≤ C + 1 := by
    filter_upwards [Filter.eventually_ge_atTop T0] with T hT
    have hd : |g T - h (Nat.floor (T / Δ))| < 1 := by
      have := hT0 T hT
      simpa [Real.dist_eq] using this
    have hb := hh (Nat.floor (T / Δ))
    linarith [(abs_le.mp (le_of_lt hd)).2, le_abs_self (h (Nat.floor (T / Δ))), le_abs_self (g T)]
  have hg_low : atTop.IsBoundedUnder (· ≥ ·) g :=
    isBoundedUnder_of_eventually_ge hg_event_low
  have hg_high : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le hg_event_high
  have hh_low : atTop.IsBoundedUnder (· ≥ ·) h :=
    isBoundedUnder_of_eventually_ge (a := -C)
      (Eventually.of_forall fun n => by linarith [neg_abs_le (h n), hh n])
  have hh_high : atTop.IsBoundedUnder (· ≤ ·) h :=
    isBoundedUnder_of_eventually_le (a := C)
      (Eventually.of_forall fun n => by linarith [le_abs_self (h n), hh n])
  have hlf_real : IsLeast (RealCluster g) (liminf g atTop) :=
    isLeast_mapClusterPt_liminf (u := g) (f := atTop)
      hg_high.isCoboundedUnder_ge hg_low
  have hlf_seq : IsLeast (SeqCluster h) (liminf h atTop) :=
    isLeast_mapClusterPt_liminf (u := h) (f := atTop)
      hh_high.isCoboundedUnder_ge hh_low
  have hlf_seq' : IsLeast (RealCluster g) (liminf h atTop) := by
    simpa [hclusters] using hlf_seq
  have hls_real : IsGreatest (RealCluster g) (limsup g atTop) :=
    isGreatest_mapClusterPt_limsup (u := g) (f := atTop)
      hg_low.isCoboundedUnder_le hg_high
  have hls_seq : IsGreatest (SeqCluster h) (limsup h atTop) :=
    isGreatest_mapClusterPt_limsup (u := h) (f := atTop)
      hh_low.isCoboundedUnder_le hh_high
  have hls_seq' : IsGreatest (RealCluster g) (limsup h atTop) := by
    simpa [hclusters] using hls_seq
  exact ⟨hlf_real.unique hlf_seq', hls_real.unique hls_seq'⟩


/-- Convergence to a prescribed limit transfers under an infinitesimal error along
`⌊T/Δ⌋`. -/
theorem tendsto_iff_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) {a : ℝ} :
    Tendsto g atTop (𝓝 a) ↔ Tendsto h atTop (𝓝 a) := by
  constructor
  · intro hg
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hg δ hδ
    let N : ℕ := Nat.ceil (max T0 R / Δ) + 1
    refine ⟨N, ?_⟩
    intro n hn
    let T : ℝ := (n : ℝ) * Δ
    have hfloor : Nat.floor (T / Δ) = n := by
      dsimp [T]
      rw [mul_div_cancel_right₀ _ (ne_of_gt hΔ)]
      simp
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hceil : max T0 R / Δ < (N : ℝ) := by
      dsimp [N]
      have hle : max T0 R / Δ ≤ (Nat.ceil (max T0 R / Δ) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (max T0 R / Δ) : ℝ) <
          ((Nat.ceil (max T0 R / Δ) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      linarith
    have hmaxlt : max T0 R < (N : ℝ) * Δ := by
      have := (div_lt_iff₀ hΔ).mp hceil
      simpa using this
    have hmaxle : max T0 R < (n : ℝ) * Δ :=
      lt_of_lt_of_le hmaxlt (mul_le_mul_of_nonneg_right hNle (le_of_lt hΔ))
    have hT0le : T0 ≤ T := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmaxle)
    have hRle : R ≤ T := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmaxle)
    have hd1 : |g T - h n| < δ := by
      have := hT0 T hT0le
      simpa [Real.dist_eq, hfloor] using this
    have hd2 : |g T - a| < δ := by
      have := hR T hRle
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq]
    calc
      |h n - a| = |(h n - g T) + (g T - a)| := by ring_nf
      _ ≤ |h n - g T| + |g T - a| := abs_add_le _ _
      _ = |g T - h n| + |g T - a| := by rw [abs_sub_comm]
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring
  · intro hh
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hclose δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh δ hδ
    let R : ℝ := max T0 ((N : ℝ) * Δ)
    refine ⟨R, ?_⟩
    intro T hRT
    have hT0le : T0 ≤ T := le_trans (le_max_left _ _) hRT
    have hTN : (N : ℝ) ≤ T / Δ := by
      have h1 : (N : ℝ) * Δ ≤ T := le_trans (le_max_right _ _) hRT
      rw [le_div_iff₀ hΔ]
      linarith
    have hfloorN : N ≤ Nat.floor (T / Δ) := by
      apply (Nat.le_floor_iff ?_).mpr hTN
      exact le_trans (Nat.cast_nonneg N) hTN
    have hd1 : |g T - h (Nat.floor (T / Δ))| < δ := by
      have := hT0 T hT0le
      simpa [Real.dist_eq] using this
    have hd2 : |h (Nat.floor (T / Δ)) - a| < δ := by
      have := hN _ hfloorN
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq]
    calc
      |g T - a| = |(g T - h (Nat.floor (T / Δ))) +
          (h (Nat.floor (T / Δ)) - a)| := by ring_nf
      _ ≤ |g T - h (Nat.floor (T / Δ))| +
          |h (Nat.floor (T / Δ)) - a| := abs_add_le _ _
      _ < δ + δ := by linarith
      _ = ε := by dsimp [δ]; ring

/-- Existence of a limit transfers under an infinitesimal error along `⌊T/Δ⌋`. -/
theorem exists_tendsto_iff_floor {Δ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hclose : Tendsto (fun T : ℝ => g T - h (Nat.floor (T / Δ))) atTop (𝓝 0)) :
    (∃ a : ℝ, Tendsto g atTop (𝓝 a)) ↔ (∃ a : ℝ, Tendsto h atTop (𝓝 a)) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_floor hΔ hclose).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (tendsto_iff_floor hΔ hclose).mpr ha⟩

end TwistedOpen.Toolbox

/-! ## Glue for Theorem B (`thm:B`) -/

set_option maxHeartbeats 1000000

open Real Filter Classical
open scoped BigOperators Topology

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma nat_floor_eq_int_floor_toNat {q : ℝ} (hq : 0 ≤ q) :
    Nat.floor q = (Int.floor q).toNat := by
  have hm1 : ((Nat.floor q : ℕ) : ℝ) ≤ q := Nat.floor_le hq
  have hm2 : q < ((Nat.floor q : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one q
  have hint : Int.floor q = (Nat.floor q : ℕ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact_mod_cast hm1
    · push_cast; exact hm2
  rw [hint]
  simp

lemma nat_floor_div_eq_Nshell {T : ℝ} (hT : 0 ≤ T) :
    Nat.floor (T / S.Delta) = S.Nshell T := by
  unfold Nshell
  exact nat_floor_eq_int_floor_toNat (div_nonneg hT S.Delta_pos.le)

lemma sum_G_range_eq {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) (N : ℕ) :
    ∑ k ∈ Finset.range N, S.G ε k
      = (N : ℝ) * S.Delta * S.SigmaEps ε N := by
  have hsumm_d : ∀ k : ℕ, Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
      S.w d.1 * S.g ε d.1 k) := fun k => S.summable_G_term hε k
  have h1 : ∑ k ∈ Finset.range N, S.G ε k
      = ∑' d : {d : ℤ × ℤ // S.Reduced d},
          ∑ k ∈ Finset.range N, S.w d.1 * S.g ε d.1 k := by
    unfold G
    rw [Summable.tsum_finsetSum (fun k _ => hsumm_d k)]
  have h2 : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∑ k ∈ Finset.range N, S.w d.1 * S.g ε d.1 k
        = S.w d.1 * ((N : ℝ) * S.c ε d.1 N) := by
    intro d
    rw [← Finset.mul_sum]
    congr 1
    by_cases hN : N = 0
    · subst hN
      simp [c]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      unfold c
      field_simp [ne_of_gt hNpos]
  have h3 : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        ∑ k ∈ Finset.range N, S.w d.1 * S.g ε d.1 k)
      = (N : ℝ) * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 N := by
    rw [tsum_congr h2]
    have hsumm_c := S.summable_sigma_term hε N
    calc (∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * ((N : ℝ) * S.c ε d.1 N))
        = ∑' d : {d : ℤ × ℤ // S.Reduced d}, (N : ℝ) * (S.w d.1 * S.c ε d.1 N) := by
          congr 1; funext d; ring
      _ = (N : ℝ) * ∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * S.c ε d.1 N := by
          rw [tsum_mul_left]
  rw [h1, h3]
  unfold SigmaEps
  field_simp [ne_of_gt S.Delta_pos]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)


lemma abs_Phi_sub_axis_shells_le {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |S.Phi T ε - axis ε - ∑ k ∈ Finset.range (S.Nshell T), S.G ε k|
      ≤ 2 * Z6 * S.W * normInf ε := by
  set N := S.Nshell T
  have hspec := S.Nshell_spec hT
  have hsummShell : ∀ k ∈ Finset.range N, Summable (S.shellTerm ε k) :=
    fun k _ => S.summable_shellTerm hε k
  have hsummFin : Summable (fun n => ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum hsummShell
  have hsummCut : Summable (S.cutTerm ε T) := S.summable_cut_w hT hε
  have hsummAxis : Summable (S.axisTerm ε) := S.summable_axisTerm hε
  let F : ℤ × ℤ → ℝ := fun n => S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsummF : Summable F := by
    have h := hsummCut.sub (hsummAxis.add hsummFin)
    refine h.congr (fun n => ?_)
    simp only [F]
    ring
  have htsum : (∑' n : ℤ × ℤ, F n)
      = S.Phi T ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k := by
    have h2 := Summable.tsum_add hsummAxis hsummFin
    have h3 : (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)
        = ∑ k ∈ Finset.range N, S.G ε k := by
      rw [Summable.tsum_finsetSum hsummShell]
      exact Finset.sum_congr rfl (fun k _ => S.tsum_shellTerm hε k)
    have h4 : S.Phi T ε = ∑' n : ℤ × ℤ, S.cutTerm ε T n := S.Phi_eq_tsum_cut T ε
    calc (∑' n : ℤ × ℤ, F n)
        = ∑' n : ℤ × ℤ, (S.cutTerm ε T n -
            (S.axisTerm ε n + ∑ k ∈ Finset.range N, S.shellTerm ε k n)) := by
            congr 1; funext n; simp only [F]; ring
      _ = (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
            (∑' n : ℤ × ℤ, (S.axisTerm ε n + ∑ k ∈ Finset.range N, S.shellTerm ε k n)) :=
            Summable.tsum_sub hsummCut (hsummAxis.add hsummFin)
      _ = S.Phi T ε - (axis ε + ∑ k ∈ Finset.range N, S.G ε k) := by
            rw [h2, h3, h4, S.axis_eq_tsum_axisTerm hε]
      _ = S.Phi T ε - axis ε - ∑ k ∈ Finset.range N, S.G ε k := by ring
  rw [← htsum]
  have key : ∀ j : ℕ,
      (∀ n : ℤ × ℤ, |F n| ≤ normInf ε * (if n ∈ S.Ek j then S.w n else 0)) →
      |∑' n : ℤ × ℤ, F n| ≤ 2 * Z6 * S.W * normInf ε := by
    intro j hpt
    have hnorm : |∑' n : ℤ × ℤ, F n| ≤ ∑' n : ℤ × ℤ, |F n| := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hsummF.abs
    have hsummRHS : Summable (fun n : ℤ × ℤ =>
        normInf ε * (if n ∈ S.Ek j then S.w n else 0)) :=
      Summable.mul_left _ (S.summable_shellW j)
    have hle : (∑' n : ℤ × ℤ, |F n|) ≤
        ∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek j then S.w n else 0) :=
      Summable.tsum_le_tsum hpt hsummF.abs hsummRHS
    have hval : (∑' n : ℤ × ℤ, normInf ε * (if n ∈ S.Ek j then S.w n else 0))
        = normInf ε * (2 * Z6 * S.W) := by
      rw [tsum_mul_left, S.tsum_shellW j, S.shellMass_eq j]
    calc |∑' n : ℤ × ℤ, F n| ≤ ∑' n : ℤ × ℤ, |F n| := hnorm
      _ ≤ normInf ε * (2 * Z6 * S.W) := by rw [← hval]; exact hle
      _ = 2 * Z6 * S.W * normInf ε := by ring
  rcases lt_or_ge ((N : ℝ) * S.Delta) T with hlt | hge
  · exact key N (fun n => S.shell_diff_pointwise_lt hε hT hlt hspec.2 n)
  · have hTeq : T = (N : ℝ) * S.Delta := (le_antisymm hspec.1 hge).symm
    have hNpos : 1 ≤ N := by
      by_contra hN0
      have hN0' : N = 0 := by omega
      rw [hN0'] at hTeq
      simp at hTeq
      linarith
    exact key (N - 1) (fun n => S.shell_diff_pointwise_eq hε hNpos hTeq n)

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma tendsto_Phi_div_sub_SigmaEps {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Tendsto (fun T : ℝ => S.Phi T ε / T - S.SigmaEps ε (Nat.floor (T / S.Delta)))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun T : ℝ => S.Phi T ε / T - S.SigmaEps ε (S.Nshell T))
      atTop (𝓝 0) := by
    let M := normInf ε
    let B := 2 * Z6 * S.W * M
    let C := B + Z6 * M + S.Delta * (S.aEta * M)
    have hM0 : 0 ≤ M := normInf_nonneg hε
    have hZ6 : 0 ≤ Z6 := Z6_nonneg
    have hW0 : 0 ≤ S.W := S.W_pos.le
    have hΔ0 : 0 ≤ S.Delta := S.Delta_pos.le
    have hB0 : 0 ≤ B := by
      dsimp [B]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ6) hW0) hM0
    have hC0 : 0 ≤ C := by
      dsimp [C]
      exact add_nonneg (add_nonneg hB0 (mul_nonneg hZ6 hM0))
        (mul_nonneg hΔ0 (mul_nonneg S.aEta_pos.le hM0))
    have hbound : ∀ T : ℝ, 0 < T →
        |S.Phi T ε / T - S.SigmaEps ε (S.Nshell T)| ≤ C / T := by
      intro T hT
      have hspec := S.Nshell_spec hT
      have hdecomp : S.Phi T ε / T - S.SigmaEps ε (S.Nshell T)
          = (S.Phi T ε - axis ε - ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T
            + axis ε / T
            + (((S.Nshell T : ℝ) * S.Delta) / T - 1) * S.SigmaEps ε (S.Nshell T) := by
        rw [S.sum_G_range_eq hε (S.Nshell T)]
        field_simp [ne_of_gt hT]
        ring
      rw [hdecomp]
      have h1 : |(S.Phi T ε - axis ε -
            ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T| ≤ B / T := by
        rw [abs_div, abs_of_pos hT]
        exact div_le_div_of_nonneg_right (S.abs_Phi_sub_axis_shells_le hε hT) hT.le
      have h2 : |axis ε / T| ≤ (Z6 * M) / T := by
        rw [abs_div, abs_of_pos hT]
        exact div_le_div_of_nonneg_right (axis_bound hε) hT.le
      have h3 : |(((S.Nshell T : ℝ) * S.Delta) / T - 1) *
            S.SigmaEps ε (S.Nshell T)| ≤ (S.Delta * (S.aEta * M)) / T := by
        rw [abs_mul]
        have hfac : |((S.Nshell T : ℝ) * S.Delta) / T - 1| ≤ S.Delta / T := by
          have hle : ((S.Nshell T : ℝ) * S.Delta) / T ≤ 1 := by
            rw [div_le_one hT]; exact hspec.1
          have hge : 0 ≤ ((S.Nshell T : ℝ) * S.Delta) / T := by
            positivity
          rw [abs_of_nonpos (by linarith : ((S.Nshell T : ℝ) * S.Delta) / T - 1 ≤ 0)]
          have hTle : T < ((S.Nshell T : ℝ) + 1) * S.Delta := hspec.2
          have : 1 - ((S.Nshell T : ℝ) * S.Delta) / T = (T - (S.Nshell T : ℝ) * S.Delta) / T := by
            field_simp [ne_of_gt hT]
          rw [show -(((S.Nshell T : ℝ) * S.Delta) / T - 1) =
              1 - ((S.Nshell T : ℝ) * S.Delta) / T by ring, this]
          exact div_le_div_of_nonneg_right (by linarith) hT.le
        have hsig := S.SigmaEps_bound hε (S.Nshell T)
        calc |((S.Nshell T : ℝ) * S.Delta) / T - 1| * |S.SigmaEps ε (S.Nshell T)|
            ≤ (S.Delta / T) * (S.aEta * M) := by
              exact mul_le_mul hfac hsig (abs_nonneg _) (by positivity)
          _ = (S.Delta * (S.aEta * M)) / T := by ring
      have htri := abs_add_le ((S.Phi T ε - axis ε -
            ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T + axis ε / T)
            ((((S.Nshell T : ℝ) * S.Delta) / T - 1) * S.SigmaEps ε (S.Nshell T))
      have htri2 := abs_add_le ((S.Phi T ε - axis ε -
            ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T) (axis ε / T)
      have hsum : B / T + (Z6 * M) / T + (S.Delta * (S.aEta * M)) / T = C / T := by
        dsimp [C]; ring
      linarith [htri, htri2, h1, h2, h3]
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hCdiv : Tendsto (fun T : ℝ => C / T) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).div_atTop
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCdiv
      (Eventually.of_forall fun T => abs_nonneg _)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact hbound T hT)
  refine hN.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [S.nat_floor_div_eq_Nshell hT]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Phi_realCluster_eq_SigmaEps {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    TwistedOpen.Toolbox.RealCluster (fun T : ℝ => S.Phi T ε / T)
      = TwistedOpen.Toolbox.SeqCluster (fun K : ℕ => S.SigmaEps ε K) :=
  TwistedOpen.Toolbox.realCluster_eq_seqCluster_floor (Δ := S.Delta) S.Delta_pos
    (S.tendsto_Phi_div_sub_SigmaEps hε)

lemma Phi_liminf_limsup_eq_SigmaEps {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    Filter.liminf (fun T : ℝ => S.Phi T ε / T) atTop
        = Filter.liminf (fun K : ℕ => S.SigmaEps ε K) atTop ∧
    Filter.limsup (fun T : ℝ => S.Phi T ε / T) atTop
        = Filter.limsup (fun K : ℕ => S.SigmaEps ε K) atTop :=
  TwistedOpen.Toolbox.liminf_limsup_eq_floor (Δ := S.Delta) S.Delta_pos
    (C := S.aEta * normInf ε) (fun n => S.SigmaEps_bound hε n)
    (S.tendsto_Phi_div_sub_SigmaEps hε)

/-- If the cluster set is the interval `[A,B]`, then `liminf = A` and `limsup = B`. -/
lemma liminf_limsup_eq_of_realCluster_eq_Icc {g : ℝ → ℝ} {A B : ℝ}
    (hbdd : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, |g T| ≤ C)
    (hcl : TwistedOpen.Toolbox.RealCluster g = Set.Icc A B) :
    Filter.liminf g atTop = A ∧ Filter.limsup g atTop = B := by
  obtain ⟨C, hC⟩ := hbdd
  have hevlow : ∀ᶠ T : ℝ in atTop, -C ≤ g T := by
    filter_upwards [hC] with T hT; linarith [neg_abs_le (g T)]
  have hevupp : ∀ᶠ T : ℝ in atTop, g T ≤ C := by
    filter_upwards [hC] with T hT; linarith [le_abs_self (g T)]
  have hlow := isBoundedUnder_of_eventually_ge hevlow
  have hupp := isBoundedUnder_of_eventually_le hevupp
  have hlf : IsLeast (TwistedOpen.Toolbox.RealCluster g) (Filter.liminf g atTop) :=
    isLeast_mapClusterPt_liminf (u := g) (f := atTop) hupp.isCoboundedUnder_ge hlow
  have hls : IsGreatest (TwistedOpen.Toolbox.RealCluster g) (Filter.limsup g atTop) :=
    isGreatest_mapClusterPt_limsup (u := g) (f := atTop) hlow.isCoboundedUnder_le hupp
  rw [hcl] at hlf hls
  constructor
  · apply le_antisymm
    · exact hlf.2 ⟨le_rfl, hlf.1.1.trans hlf.1.2⟩
    · exact hlf.1.1
  · apply le_antisymm
    · exact hls.1.2
    · exact hls.2 ⟨hls.1.1.trans hls.1.2, le_rfl⟩

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-- The ladder-constant twist associated with a profile `p : ℕ → ℝ`. -/
noncomputable def ladderTwist (p : ℕ → ℝ) (n : ℤ × ℤ) : ℝ :=
  if h : ∃ k : ℕ, n ∈ S.Ek k then p (Classical.choose h) else 1

lemma ladderTwist_of_mem {p : ℕ → ℝ} {n : ℤ × ℤ} {k : ℕ} (hn : n ∈ S.Ek k) :
    S.ladderTwist p n = p k := by
  have h : ∃ k', n ∈ S.Ek k' := ⟨k, hn⟩
  unfold ladderTwist
  rw [dif_pos h]
  obtain ⟨k0, hk0, huniq⟩ :=
    S.mem_Ek_unique (S.chamber_of_Ek hn) (S.n0_ne_zero_of_Ek hn)
  have h1 : Classical.choose h = k0 := huniq _ (Classical.choose_spec h)
  have h2 : k = k0 := huniq k hn
  rw [h1, h2]

lemma ladderTwist_pm1 {p : ℕ → ℝ} (hp : ∀ k, p k = 1 ∨ p k = -1) (n : ℤ × ℤ) :
    S.ladderTwist p n = 1 ∨ S.ladderTwist p n = -1 := by
  unfold ladderTwist
  split_ifs with h
  · exact hp _
  · left; rfl

lemma isBoundedTwist_ladderTwist {p : ℕ → ℝ} (hp : ∀ k, p k = 1 ∨ p k = -1) :
    IsBoundedTwist (S.ladderTwist p) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases S.ladderTwist_pm1 hp n with h | h <;> simp [h]

lemma normInf_ladderTwist_le {p : ℕ → ℝ} (hp : ∀ k, p k = 1 ∨ p k = -1) :
    normInf (S.ladderTwist p) ≤ 1 := by
  unfold normInf
  refine csSup_le ⟨|S.ladderTwist p 0|, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨n, rfl⟩
  rcases S.ladderTwist_pm1 hp n with h | h <;> simp [h]

lemma g_ladderTwist {p : ℕ → ℝ} (hp : ∀ k, p k = 1 ∨ p k = -1)
    {d : ℤ × ℤ} (hd : S.Reduced d) (k : ℕ) :
    S.g (S.ladderTwist p) d k = 2 * Z6 * p k := by
  unfold g
  have hε := S.isBoundedTwist_ladderTwist hp
  rw [Summable.tsum_eq_zero_add (S.summable_g_term hε d k)]
  have h0 : ((0 : ℕ) : ℝ) ^ (-6 : ℤ) *
      ((S.ladderTwist p) (scale (0 : ℕ) (S.Mpow k d)) +
       (S.ladderTwist p) (scale (0 : ℕ) (sig (S.Mpow k d)))) = 0 := by
    simp [scale]
  rw [h0, zero_add]
  have hterm : ∀ n : ℕ,
      (((n + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        ((S.ladderTwist p) (scale (((n + 1 : ℕ) : ℤ)) (S.Mpow k d)) +
         (S.ladderTwist p) (scale (((n + 1 : ℕ) : ℤ)) (sig (S.Mpow k d))))
      = (2 * p k) * (((n : ℝ) + 1) ^ (-6 : ℤ)) := by
    intro n
    have hmem1 : scale (((n + 1 : ℕ) : ℤ)) (S.Mpow k d) ∈ S.Ek k := by
      rw [S.mem_Ek_iff]
      refine Or.inl ⟨((n + 1 : ℕ) : ℤ), ?_, d, hd, rfl⟩
      positivity
    have hmem2 : scale (((n + 1 : ℕ) : ℤ)) (sig (S.Mpow k d)) ∈ S.Ek k := by
      rw [S.mem_Ek_iff]
      refine Or.inr ⟨((n + 1 : ℕ) : ℤ), ?_, d, hd, rfl⟩
      positivity
    rw [S.ladderTwist_of_mem hmem1, S.ladderTwist_of_mem hmem2]
    have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    ring
  rw [tsum_congr hterm, tsum_mul_left, tsum_mterm_eq_Z6]
  ring

lemma G_ladderTwist {p : ℕ → ℝ} (hp : ∀ k, p k = 1 ∨ p k = -1) (k : ℕ) :
    S.G (S.ladderTwist p) k = 2 * Z6 * S.W * p k := by
  unfold G
  have h : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      S.w d.1 * S.g (S.ladderTwist p) d.1 k = S.w d.1 * (2 * Z6 * p k) := by
    intro d; rw [S.g_ladderTwist hp d.2 k]
  rw [tsum_congr h, tsum_mul_right]
  have hW : (∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1) = S.W := rfl
  rw [hW]
  ring

lemma SigmaEps_ladderTwist {p : ℕ → ℝ} (hp : ∀ k, p k = 1 ∨ p k = -1) (K : ℕ) :
    S.SigmaEps (S.ladderTwist p) K = S.aEta * TwistedOpen.Toolbox.runMean p K := by
  unfold SigmaEps
  have h : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      S.w d.1 * S.c (S.ladderTwist p) d.1 K
        = S.w d.1 * (2 * Z6 * TwistedOpen.Toolbox.runMean p K) := by
    intro d
    have hc : S.c (S.ladderTwist p) d.1 K =
        2 * Z6 * TwistedOpen.Toolbox.runMean p K := by
      unfold c TwistedOpen.Toolbox.runMean TwistedOpen.Toolbox.runSum
      rw [Finset.sum_congr rfl (fun k _ => S.g_ladderTwist hp d.2 k)]
      rw [← Finset.mul_sum]
      ring
    rw [hc]
  rw [tsum_congr h, tsum_mul_right]
  have hW : (∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1) = S.W := rfl
  rw [hW]
  unfold aEta
  field_simp [ne_of_gt S.Delta_pos]

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma seqCluster_const_mul {a : ℝ} (ha : a ≠ 0) {u : ℕ → ℝ} {x : ℝ} :
    x ∈ TwistedOpen.Toolbox.SeqCluster (fun n => a * u n)
      ↔ x / a ∈ TwistedOpen.Toolbox.SeqCluster u := by
  rw [TwistedOpen.Toolbox.mem_seqCluster_iff, TwistedOpen.Toolbox.mem_seqCluster_iff]
  have hapos : 0 < |a| := abs_pos.mpr ha
  constructor
  · intro h ε hε N
    obtain ⟨n, hN, hn⟩ := h (ε * |a|) (mul_pos hε hapos) N
    refine ⟨n, hN, ?_⟩
    have hfac : a * u n - x = a * (u n - x / a) := by
      field_simp [ha]
    rw [hfac, abs_mul] at hn
    nlinarith [hn, hapos]
  · intro h ε hε N
    obtain ⟨n, hN, hn⟩ := h (ε / |a|) (div_pos hε hapos) N
    refine ⟨n, hN, ?_⟩
    have hfac : a * u n - x = a * (u n - x / a) := by
      field_simp [ha]
    rw [hfac, abs_mul]
    have hmul : |a| * |u n - x / a| < |a| * (ε / |a|) :=
      mul_lt_mul_of_pos_left hn hapos
    rw [mul_div_cancel₀ _ (ne_of_gt hapos)] at hmul
    exact hmul

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Phi_div_eventually_bounded {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, |S.Phi T ε / T| ≤ C := by
  let M := normInf ε
  let B := 2 * Z6 * S.W * M
  let C := B + Z6 * M + S.aEta * M
  refine ⟨C, ?_⟩
  have hM0 : 0 ≤ M := normInf_nonneg hε
  have hZ6 : 0 ≤ Z6 := Z6_nonneg
  have hW0 : 0 ≤ S.W := S.W_pos.le
  have hB0 : 0 ≤ B := by
    dsimp [B]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ6) hW0) hM0
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hN := S.Nshell_spec hT
  have hdecomp : S.Phi T ε / T
      = (S.Phi T ε - axis ε - ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T
        + axis ε / T
        + (((S.Nshell T : ℝ) * S.Delta) / T) * S.SigmaEps ε (S.Nshell T) := by
    rw [S.sum_G_range_eq hε (S.Nshell T)]
    field_simp [ne_of_gt hT]
    ring
  rw [hdecomp]
  have h1 : |(S.Phi T ε - axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T| ≤ B / T := by
    rw [abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right (S.abs_Phi_sub_axis_shells_le hε hT) hT.le
  have h2 : |axis ε / T| ≤ (Z6 * M) / T := by
    rw [abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right (axis_bound hε) hT.le
  have h3 : |(((S.Nshell T : ℝ) * S.Delta) / T) * S.SigmaEps ε (S.Nshell T)|
      ≤ S.aEta * M := by
    have hfac0 : 0 ≤ ((S.Nshell T : ℝ) * S.Delta) / T := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) S.Delta_pos.le) hT.le
    have hfac1 : ((S.Nshell T : ℝ) * S.Delta) / T ≤ 1 := by
      rw [div_le_one hT]; exact hN.1
    have hsig := S.SigmaEps_bound hε (S.Nshell T)
    rw [abs_mul, abs_of_nonneg hfac0]
    calc (((S.Nshell T : ℝ) * S.Delta) / T) * |S.SigmaEps ε (S.Nshell T)|
        ≤ 1 * (S.aEta * M) := mul_le_mul hfac1 hsig (abs_nonneg _) (by norm_num)
      _ = S.aEta * M := by ring
  have htri := abs_add_le ((S.Phi T ε - axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T + axis ε / T)
        ((((S.Nshell T : ℝ) * S.Delta) / T) * S.SigmaEps ε (S.Nshell T))
  have htri2 := abs_add_le ((S.Phi T ε - axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k) / T) (axis ε / T)
  have hdiv1 : B / T ≤ B := by
    have := div_le_div_of_nonneg_left hB0 (by norm_num : (0:ℝ) < 1) hT1
    simpa [div_one] using this
  have hdiv2 : (Z6 * M) / T ≤ Z6 * M := by
    have h0 : 0 ≤ Z6 * M := mul_nonneg hZ6 hM0
    have := div_le_div_of_nonneg_left h0 (by norm_num : (0:ℝ) < 1) hT1
    simpa [div_one] using this
  dsimp [C]
  linarith [htri, htri2, h1, h2, h3, hdiv1, hdiv2]

lemma Phi_tendsto_iff_SigmaEps {ε : ℤ × ℤ → ℝ} (hε : IsBoundedTwist ε) {L : ℝ} :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L)
      ↔ Tendsto (fun K : ℕ => S.SigmaEps ε K) atTop (𝓝 L) :=
  TwistedOpen.Toolbox.tendsto_iff_floor (Δ := S.Delta) S.Delta_pos
    (S.tendsto_Phi_div_sub_SigmaEps hε)

/-- **Theorem 3.5 (`thm:B`)**: every closed `[A,B] ⊆ [-a_η, a_η]` is the limit-point set
of the normalised staircase of a `{±1}`-valued twist. -/
theorem thm_B {A B : ℝ} (hA : -S.aEta ≤ A) (hB : B ≤ S.aEta) (hAB : A ≤ B) :
    ∃ ε : ℤ × ℤ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      TwistedOpen.Toolbox.RealCluster (fun T : ℝ => S.Phi T ε / T) = Set.Icc A B := by
  have ha := S.aEta_pos
  have hane : S.aEta ≠ 0 := ne_of_gt ha
  have hα : -1 ≤ A / S.aEta := by
    have h := div_le_div_of_nonneg_right hA ha.le
    have h' : -S.aEta / S.aEta = -1 := by field_simp [hane]
    rwa [h'] at h
  have hβ : B / S.aEta ≤ 1 := by
    have h := div_le_div_of_nonneg_right hB ha.le
    have h' : S.aEta / S.aEta = 1 := by field_simp [hane]
    rwa [h'] at h
  have hαβ : A / S.aEta ≤ B / S.aEta := div_le_div_of_nonneg_right hAB ha.le
  obtain ⟨p, hp, hpcl⟩ :=
    TwistedOpen.Toolbox.exists_pm1_profile_runMean_cluster_Icc hα hβ hαβ
  refine ⟨S.ladderTwist p, S.ladderTwist_pm1 hp, ?_⟩
  rw [S.Phi_realCluster_eq_SigmaEps (S.isBoundedTwist_ladderTwist hp)]
  have hseq : (fun K : ℕ => S.SigmaEps (S.ladderTwist p) K)
      = fun K : ℕ => S.aEta * TwistedOpen.Toolbox.runMean p K := by
    funext K; exact S.SigmaEps_ladderTwist hp K
  rw [hseq]
  ext x
  rw [seqCluster_const_mul hane, hpcl]
  have hAeq : S.aEta * (A / S.aEta) = A := by field_simp [hane]
  have hBeq : S.aEta * (B / S.aEta) = B := by field_simp [hane]
  rw [Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h := (le_div_iff₀ ha).mp h1
      rwa [mul_comm, hAeq] at h
    · have h := (div_le_iff₀ ha).mp h2
      rwa [mul_comm, hBeq] at h
  · rintro ⟨h1, h2⟩
    constructor
    · apply (le_div_iff₀ ha).mpr
      rwa [mul_comm, hAeq]
    · apply (div_le_iff₀ ha).mpr
      rwa [mul_comm, hBeq]

/-- **Theorem 3.5 (`thm:B`), extremal form**: the oscillation `limsup - liminf` of
`Φ_C(T;ε)/T` over `‖ε‖_∞ ≤ 1` is at most `2 a_η`, and is attained. -/
theorem thm_B_maximal_defect :
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → normInf ε ≤ 1 →
      Filter.limsup (fun T : ℝ => S.Phi T ε / T) atTop
        - Filter.liminf (fun T : ℝ => S.Phi T ε / T) atTop ≤ 2 * S.aEta) ∧
    (∃ ε : ℤ × ℤ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      Filter.limsup (fun T : ℝ => S.Phi T ε / T) atTop
        - Filter.liminf (fun T : ℝ => S.Phi T ε / T) atTop = 2 * S.aEta) := by
  constructor
  · intro ε hε hnorm
    obtain ⟨hli, hls⟩ := S.Phi_liminf_limsup_eq_SigmaEps hε
    rw [hli, hls]
    have hbound : ∀ K : ℕ, |S.SigmaEps ε K| ≤ S.aEta := by
      intro K
      have hsig := S.SigmaEps_bound hε K
      have ha0 : 0 ≤ S.aEta := S.aEta_pos.le
      calc |S.SigmaEps ε K| ≤ S.aEta * normInf ε := hsig
        _ ≤ S.aEta * 1 := mul_le_mul_of_nonneg_left hnorm ha0
        _ = S.aEta := by ring
    have hsup : Filter.limsup (fun K : ℕ => S.SigmaEps ε K) atTop ≤ S.aEta := by
      apply limsup_le_of_le
      · exact isCoboundedUnder_le_of_le atTop (fun K => (abs_le.mp (hbound K)).1)
      · exact Eventually.of_forall fun K => (abs_le.mp (hbound K)).2
    have hinf : -S.aEta ≤ Filter.liminf (fun K : ℕ => S.SigmaEps ε K) atTop := by
      apply le_liminf_of_le
      · exact isCoboundedUnder_ge_of_le atTop (fun K => (abs_le.mp (hbound K)).2)
      · exact Eventually.of_forall fun K => (abs_le.mp (hbound K)).1
    linarith
  · obtain ⟨ε, hpm1, hcl⟩ :=
      S.thm_B (A := -S.aEta) (B := S.aEta) (by linarith [S.aEta_pos]) (by linarith)
        (by linarith [S.aEta_pos])
    refine ⟨ε, hpm1, ?_⟩
    have hbdd : IsBoundedTwist ε := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      rcases hpm1 n with h | h <;> simp [h]
    obtain ⟨hli, hls⟩ :=
      liminf_limsup_eq_of_realCluster_eq_Icc (S.Phi_div_eventually_bounded hbdd) hcl
    rw [hli, hls]
    ring

end Setup
end TwistedOpen3

#print axioms TwistedOpen3.Setup.thm_B
#print axioms TwistedOpen3.Setup.thm_B_maximal_defect
#print axioms TwistedOpen3.Setup.Phi_realCluster_eq_SigmaEps

/-! ## Statement in the shared `TwistedOpen` vocabulary of `twisted_open_defs.lean` -/

namespace TwistedOpen

abbrev Pt := ℤ × ℤ

abbrev Twist := Pt → ℝ

noncomputable def Q (r : ℝ) (n : Pt) : ℝ :=
  (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

def Chamber (r : ℝ) (n : Pt) : Prop :=
  r * |(n.2 : ℝ)| < (n.1 : ℝ)

noncomputable def vartheta (r : ℝ) (n : Pt) : ℝ :=
  Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ))

noncomputable def Phi (r T : ℝ) (ε : Twist) : ℝ := by
  classical
  exact ∑' n : Pt,
    if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0

end TwistedOpen

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

lemma Phi_eq_shared (T : ℝ) (ε : TwistedOpen.Twist) :
    TwistedOpen.Phi S.r T ε = S.Phi T ε := by
  unfold TwistedOpen.Phi Phi
  apply tsum_congr
  intro n
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · have hch : TwistedOpen.Chamber S.r n := hn.1
    have hv : TwistedOpen.vartheta S.r n = S.rap n := rfl
    rw [if_pos ⟨hch, by rw [hv]; exact hn.2⟩, if_pos hn]
    have hQ : TwistedOpen.Q S.r n = S.Qr n := rfl
    rw [hQ]
    congr 1
    have hq : S.Qr n ≠ 0 := ne_of_gt (S.Qr_pos hn.1)
    rw [inv_pow, zpow_neg]
    norm_num
  · have hn' : ¬ (TwistedOpen.Chamber S.r n ∧ |TwistedOpen.vartheta S.r n| < T) := by
      intro h
      exact hn ⟨h.1, h.2⟩
    rw [if_neg hn', if_neg hn]

theorem thm_B_shared {A B : ℝ} (hA : -S.aEta ≤ A) (hB : B ≤ S.aEta) (hAB : A ≤ B) :
    ∃ ε : TwistedOpen.Twist, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      TwistedOpen.Toolbox.RealCluster
        (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) = Set.Icc A B := by
  obtain ⟨ε, hpm, hcl⟩ := S.thm_B hA hB hAB
  refine ⟨ε, hpm, ?_⟩
  have hfun : (fun T : ℝ => TwistedOpen.Phi S.r T ε / T)
      = fun T : ℝ => S.Phi T ε / T := by
    funext T
    rw [S.Phi_eq_shared T ε]
  rwa [hfun]

theorem thm_B_maximal_defect_shared :
    (∀ ε : TwistedOpen.Twist, IsBoundedTwist ε → normInf ε ≤ 1 →
      Filter.limsup (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) atTop
        - Filter.liminf (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) atTop ≤ 2 * S.aEta) ∧
    (∃ ε : TwistedOpen.Twist, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      Filter.limsup (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) atTop
        - Filter.liminf (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) atTop = 2 * S.aEta) := by
  have hfun : ∀ ε : TwistedOpen.Twist,
      (fun T : ℝ => TwistedOpen.Phi S.r T ε / T) = fun T : ℝ => S.Phi T ε / T := by
    intro ε; funext T; rw [S.Phi_eq_shared T ε]
  constructor
  · intro ε hε hnorm
    rw [hfun ε]
    exact S.thm_B_maximal_defect.1 ε hε hnorm
  · obtain ⟨ε, hpm, heq⟩ := S.thm_B_maximal_defect.2
    exact ⟨ε, hpm, by rw [hfun ε]; exact heq⟩

end Setup
end TwistedOpen3

#print axioms TwistedOpen3.Setup.thm_B_shared
#print axioms TwistedOpen3.Setup.thm_B_maximal_defect_shared
