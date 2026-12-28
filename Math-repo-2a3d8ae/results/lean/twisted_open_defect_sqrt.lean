import Mathlib

/-
  Theorem 4.1(iii), concrete sqrt(D) instantiation:
  the symmetry defect D(eps) = rho(eps ∘ M) - rho(eps) vanishes identically at r = sqrt(D),
  for the concrete reduced-direction weights w_O = Q_r(d_O)^{-3} and the concrete ladder-ray
  means mu_O(f) = lim_K K^{-1} sum_{k<K} (1/zeta(6)) sum_{m>=1} m^{-6} f(m M^k d_O).
-/

open Real Filter Classical
open scoped BigOperators Topology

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
  have hr : S.r ^ 2 = (S.D : ℝ) := S.r_sq
  nlinarith [hr, h]

lemma conj_eq_inv : (S.u : ℝ) - S.r * (S.v : ℝ) = S.epsr⁻¹ := by
  have h := S.epsr_mul_conj
  field_simp [ne_of_gt S.epsr_pos]
  linarith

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

end Setup
end TwistedOpen3

namespace TwistedOpen3
namespace Setup

variable (S : Setup)

/-! ## Ray averages and one-sided ladder means at `r = √D` -/

/-- `ζ(6) = ∑_{m ≥ 1} m⁻⁶` on `ℕ` (the `m = 0` term is zero). -/
noncomputable def zeta6 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ)

lemma summable_pow6_inv : Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  exact h.congr (fun m => by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast])

lemma one_le_tsum_pow6_inv : (1 : ℝ) ≤ ∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) := by
  have h := Summable.sum_le_tsum (f := fun m : ℕ => (m : ℝ) ^ (-6 : ℤ)) {1}
    (fun i hi => by positivity) summable_pow6_inv
  simpa using h

lemma zeta6_pos : (0 : ℝ) < zeta6 :=
  lt_of_lt_of_le one_pos one_le_tsum_pow6_inv

lemma zeta6_ne_zero : zeta6 ≠ 0 := ne_of_gt zeta6_pos

/-- The normalized ray average of a twist along the ray through `d`. -/
noncomputable def rayAverage (f : ℤ × ℤ → ℝ) (d : ℤ × ℤ) : ℝ :=
  (∑' m : ℕ, (m : ℝ) ^ (-6 : ℤ) *
      f (((m : ℤ) * d.1), ((m : ℤ) * d.2))) / zeta6

lemma summable_ray_weighted {f : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (d : ℤ × ℤ) :
    Summable (fun m : ℕ => (m : ℝ) ^ (-6 : ℤ) *
      f (((m : ℤ) * d.1), ((m : ℤ) * d.2))) := by
  refine Summable.of_norm_bounded (summable_pow6_inv.mul_left C) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ))]
  calc (m : ℝ) ^ (-6 : ℤ) * |f (((m : ℤ) * d.1), ((m : ℤ) * d.2))|
      ≤ (m : ℝ) ^ (-6 : ℤ) * C :=
        mul_le_mul_of_nonneg_left (hf _) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ))
    _ = C * (m : ℝ) ^ (-6 : ℤ) := by ring

lemma abs_rayAverage_le {f : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (d : ℤ × ℤ) : |rayAverage f d| ≤ C := by
  have hsum := summable_ray_weighted hC hf d
  have hCsum : Summable (fun m : ℕ => C * (m : ℝ) ^ (-6 : ℤ)) :=
    summable_pow6_inv.mul_left C
  let g : ℕ → ℝ := fun m => (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) * d.1), ((m : ℤ) * d.2))
  have hgabs : Summable (fun m : ℕ => |g m|) := hsum.abs
  have h1 : |∑' m : ℕ, g m| ≤ ∑' m : ℕ, |g m| := by
    have hnorm : Summable (fun m : ℕ => ‖g m‖) := by
      simpa only [Real.norm_eq_abs] using hgabs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have h2 : (∑' m : ℕ, |g m|) ≤ ∑' m : ℕ, C * (m : ℝ) ^ (-6 : ℤ) := by
    refine Summable.tsum_le_tsum (fun m => ?_) hgabs hCsum
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ))]
    exact mul_le_mul_of_nonneg_left (hf _) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℤ)) |>.trans_eq (by ring)
  have h3 : (∑' m : ℕ, C * (m : ℝ) ^ (-6 : ℤ)) = C * zeta6 := tsum_mul_left
  change |(∑' m : ℕ, g m) / zeta6| ≤ C
  rw [abs_div, abs_of_pos zeta6_pos, div_le_iff₀ zeta6_pos]
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

lemma rayAverage_comp_sigma (f : ℤ × ℤ → ℝ) (d : ℤ × ℤ) :
    rayAverage (fun n => f (sig n)) d = rayAverage f (sig d) := by
  unfold rayAverage
  congr 1
  refine tsum_congr (fun m => ?_)
  have h : sig (((m : ℤ) * d.1), ((m : ℤ) * d.2)) =
      (((m : ℤ) * (sig d).1), ((m : ℤ) * (sig d).2)) := by
    ext <;> simp [sig] <;> ring
  change (m : ℝ) ^ (-6 : ℤ) * f (sig (((m : ℤ) * d.1), ((m : ℤ) * d.2))) = _
  rw [h]

lemma rayAverage_comp_Mact (f : ℤ × ℤ → ℝ) (d : ℤ × ℤ) :
    rayAverage (fun n => f (S.Mact n)) d = rayAverage f (S.Mact d) := by
  unfold rayAverage
  congr 1
  refine tsum_congr (fun m => ?_)
  have h : S.Mact (((m : ℤ) * d.1), ((m : ℤ) * d.2)) =
      (((m : ℤ) * (S.Mact d).1), ((m : ℤ) * (S.Mact d).2)) := by
    ext <;> simp [Mact] <;> ring
  change (m : ℝ) ^ (-6 : ℤ) * f (S.Mact (((m : ℤ) * d.1), ((m : ℤ) * d.2))) = _
  rw [h]

/-! ## Cesàro limits and one-sided ladder means -/

/-- The running mean `K⁻¹ ∑_{k<K} a_k`. -/
noncomputable def cesaroSeq (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, a k) / (K : ℝ)

lemma sum_range_shift (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a (k + 1) = ∑ k ∈ Finset.range K, a k + a K - a 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

lemma cesaroSeq_shift_eq (a : ℕ → ℝ) (K : ℕ) :
    cesaroSeq (fun k => a (k + 1)) K = cesaroSeq a K + (a K - a 0) / (K : ℝ) := by
  unfold cesaroSeq
  rw [sum_range_shift]
  by_cases hK : K = 0
  · subst hK; simp
  · have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    field_simp
    ring

/-- A bounded sequence whose Cesàro means converge has the same adjusted limit after a one-step
shift. -/
lemma tendsto_cesaroSeq_shift {a : ℕ → ℝ} {C L : ℝ} (hC0 : 0 ≤ C) (hb : ∀ k, |a k| ≤ C)
    (h : Tendsto (cesaroSeq a) atTop (𝓝 L)) :
    Tendsto (fun K => cesaroSeq (fun k => a (k + 1)) K) atTop (𝓝 L) := by
  have hlim : Tendsto (fun K : ℕ => (2 * C) / (K : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * C)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hbound : ∀ᶠ K : ℕ in atTop,
      ‖cesaroSeq (fun k => a (k + 1)) K - cesaroSeq a K‖ ≤ (2 * C) / (K : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKeq := cesaroSeq_shift_eq a K
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hnum : |a K - a 0| ≤ 2 * C := by
      have h1 := hb K
      have h0 := hb 0
      have h2 : |a K - a 0| ≤ |a K| + |a 0| := abs_sub _ _
      linarith
    have hnorm : ‖cesaroSeq (fun k => a (k + 1)) K - cesaroSeq a K‖
        = |a K - a 0| / (K : ℝ) := by
      rw [hKeq, add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hKpos]
    rw [hnorm]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hKpos)
  have hzero : Tendsto (fun K => cesaroSeq (fun k => a (k + 1)) K - cesaroSeq a K) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hlim
  have hsum := hzero.add h
  simpa using hsum

/-- The sequence whose Cesàro means define the ladder mean through `d`: the ray average at
`M^k d`. -/
noncomputable def ladderMeanSeq (f : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, rayAverage f (S.Mpow k d)) / (K : ℝ)

/-- The one-sided ray-ladder mean `μ_d(f)` (canonical `limUnder` value; equal to the limit when
it exists). -/
noncomputable def muSqrt (d : ℤ × ℤ) (f : ℤ × ℤ → ℝ) : ℝ :=
  limUnder atTop (ladderMeanSeq S f d)

lemma ladderMeanSeq_comp_Mact (f : ℤ × ℤ → ℝ) (d : ℤ × ℤ) (K : ℕ) :
    ladderMeanSeq S (fun n => f (S.Mact n)) d K
      = cesaroSeq (fun k : ℕ => rayAverage f (S.Mpow (k + 1) d)) K := by
  unfold ladderMeanSeq cesaroSeq
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [rayAverage_comp_Mact, ← S.Mpow_succ]

lemma abs_ladderMeanSeq_le {f : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (d : ℤ × ℤ) (K : ℕ) :
    |ladderMeanSeq S f d K| ≤ C := by
  unfold ladderMeanSeq
  by_cases hK : K = 0
  · subst K; simp [hC]
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    calc |∑ k ∈ Finset.range K, rayAverage f (S.Mpow k d)|
        ≤ ∑ k ∈ Finset.range K, |rayAverage f (S.Mpow k d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, C := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact abs_rayAverage_le hC hf _
      _ = C * (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- If the ladder mean of a bounded twist exists, `μ_d(f∘M) = μ_d(f)`. -/
lemma muSqrt_comp_Mact_eq_of_tendsto {f : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) {d : ℤ × ℤ}
    (h : ∃ L : ℝ, Tendsto (ladderMeanSeq S f d) atTop (𝓝 L)) :
    muSqrt S d (fun n => f (S.Mact n)) = muSqrt S d f := by
  rcases h with ⟨L, hL⟩
  have hb : ∀ k : ℕ, |rayAverage f (S.Mpow k d)| ≤ C := by
    intro k
    exact abs_rayAverage_le hC hf _
  let a : ℕ → ℝ := fun k => rayAverage f (S.Mpow k d)
  have hL' : Tendsto (cesaroSeq a) atTop (𝓝 L) := hL
  have hshift : Tendsto (fun K => cesaroSeq (fun k : ℕ => a (k + 1)) K) atTop (𝓝 L) :=
    tendsto_cesaroSeq_shift (a := a) (C := C) (L := L) hC hb hL'
  have hshift' : Tendsto (fun K => cesaroSeq
      (fun k : ℕ => rayAverage f (S.Mpow (k + 1) d)) K) atTop (𝓝 L) := by
    simpa [a] using hshift
  have hcomp : Tendsto (ladderMeanSeq S (fun n => f (S.Mact n)) d) atTop (𝓝 L) := by
    refine hshift'.congr' ?_
    filter_upwards with K
    exact (ladderMeanSeq_comp_Mact S f d K).symm
  rw [muSqrt, muSqrt, Filter.Tendsto.limUnder_eq hL, Filter.Tendsto.limUnder_eq hcomp]

/-- If the ladder mean exists, it is bounded by the sup norm bound. -/
lemma abs_muSqrt_le_of_tendsto {f : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) {d : ℤ × ℤ}
    (h : ∃ L : ℝ, Tendsto (ladderMeanSeq S f d) atTop (𝓝 L)) :
    |muSqrt S d f| ≤ C := by
  rcases h with ⟨L, hL⟩
  have hmu : muSqrt S d f = L := Filter.Tendsto.limUnder_eq hL
  rw [hmu]
  have hnorm : Tendsto (fun K : ℕ => |ladderMeanSeq S f d K|) atTop (𝓝 |L|) := by
    have := hL.norm
    simpa [Real.norm_eq_abs] using this
  exact le_of_tendsto hnorm (Eventually.of_forall (fun K => abs_ladderMeanSeq_le S hC hf d K))

/-- Summability of `w_O μ_O(f)` for bounded `f` when the ladder means exist. -/
lemma summable_weight_mu {f : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C)
    (hmean : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S f d.1) atTop (𝓝 L)) :
    Summable (fun d : {d : ℤ × ℤ // S.Reduced d} => S.w d.1 * muSqrt S d.1 f) := by
  refine Summable.of_norm_bounded (S.summable_w.mul_left C) (fun d => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.w_nonneg d)]
  have hb := abs_muSqrt_le_of_tendsto S hC hf (hmean d)
  calc S.w d.1 * |muSqrt S d.1 f| ≤ S.w d.1 * C :=
        mul_le_mul_of_nonneg_left hb (S.w_nonneg d)
    _ = C * S.w d.1 := by ring

/-! ## The square-root conjugation identity and the symmetrised functional `ρ` -/

lemma sig_sig (n : ℤ × ℤ) : sig (sig n) = n := by
  ext <;> simp [sig]

/-- At `r = √D`, `M σ M = σ`; equivalently `P = σ M σ = M⁻¹`. -/
lemma Mact_sig_Mact (n : ℤ × ℤ) : S.Mact (sig (S.Mact n)) = sig n := by
  ext
  · simp only [Mact, sig]
    calc S.u * (S.u * n.1 + S.D * S.v * n.2) +
          S.D * S.v * (-(S.v * n.1 + S.u * n.2))
        = n.1 * (S.u ^ 2 - S.D * S.v ^ 2) := by ring
      _ = n.1 := by rw [S.hpell, mul_one]
  · simp only [Mact, sig]
    calc S.v * (S.u * n.1 + S.D * S.v * n.2) +
          S.u * (-(S.v * n.1 + S.u * n.2))
        = n.2 * (S.D * S.v ^ 2 - S.u ^ 2) := by ring
      _ = -n.2 := by
        have h : S.D * S.v ^ 2 - S.u ^ 2 = -(S.u ^ 2 - S.D * S.v ^ 2) := by ring
        rw [h, S.hpell]; ring

lemma sig_Mact_sig_eq_Minv (n : ℤ × ℤ) : sig (S.Mact (sig n)) = S.Minv n := by
  ext <;> simp [sig, Mact, Minv] <;> ring

lemma Psqrt_comp_Msqrt_id (n : ℤ × ℤ) :
    sig (S.Mact (sig (S.Mact n))) = n := by
  rw [S.Mact_sig_Mact, sig_sig]

/-- The conjugation identity `σ M^k = P^k σ` at `r = √D` with `P = σMσ = M⁻¹`. -/
lemma sig_Mpow_eq_MinvPow_sig (k : ℕ) (n : ℤ × ℤ) :
    sig (S.Mpow k n) = S.MinvPow k (sig n) := by
  induction k generalizing n with
  | zero => simp [Mpow, MinvPow]
  | succ k ih =>
      rw [S.Mpow_succ]
      have hstep : sig (S.Mact (S.Mpow k n)) = S.Minv (sig (S.Mpow k n)) := by
        -- from `sig_Mact_sig_eq_Minv`, since `sig (M (sig x)) = M⁻¹ x`
        have h := S.sig_Mact_sig_eq_Minv (sig (S.Mpow k n))
        rw [sig_sig] at h
        exact h
      rw [hstep, ih n, S.MinvPow_succ]

/-- Weighted identity-type ladder functional at `√D`, with the paper's normalisation by `W`. -/
noncomputable def TIdSqrt (f : ℤ × ℤ → ℝ) : ℝ :=
  (∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * muSqrt S d.1 f) / S.W

/-- Weighted reflected ladder functional at `√D`. -/
noncomputable def TsigmaSqrt (f : ℤ × ℤ → ℝ) : ℝ :=
  TIdSqrt S (fun n => f (sig n))

/-- Symmetrised functional `ρ = ½(T_id + T_σ)` at `√D`. -/
noncomputable def rhoSqrt (f : ℤ × ℤ → ℝ) : ℝ :=
  (TIdSqrt S f + TsigmaSqrt S f) / 2

/-- The symmetry defect `D(f) = ρ(f∘M) − ρ(f)` at `√D`. -/
noncomputable def defectSqrt (f : ℤ × ℤ → ℝ) : ℝ :=
  rhoSqrt S (fun n => f (S.Mact n)) - rhoSqrt S f

/-- At `√D` the one-sided ladder mean of `f∘σ` equals that of `f∘Mσ`. -/
lemma muSqrt_sigma_eq_Msigma_of_tendsto (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) {d : ℤ × ℤ}
    (h : ∃ L : ℝ, Tendsto (ladderMeanSeq S (fun n => f (S.Mact (sig n))) d) atTop (𝓝 L)) :
    muSqrt S d (fun n => f (S.Mact (sig n))) = muSqrt S d (fun n => f (sig n)) := by
  let hfun : ℤ × ℤ → ℝ := fun n => f (S.Mact (sig n))
  have hbound : ∀ n, |hfun n| ≤ C := fun n => hf _
  have hshift := muSqrt_comp_Mact_eq_of_tendsto S (f := hfun) hC hbound h
  have hcomp : (fun n => hfun (S.Mact n)) = fun n => f (sig n) := by
    funext n
    change f (S.Mact (sig (S.Mact n))) = f (sig n)
    rw [S.Mact_sig_Mact]
  rw [← hcomp]
  exact hshift.symm

/-- The domain on which the symmetrised functional and the defect are evaluated: the three
families of one-sided ladder means exist for every reduced direction. -/
def HasSqrtDefectMeans (f : ℤ × ℤ → ℝ) : Prop :=
  (∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S f d.1) atTop (𝓝 L)) ∧
    (∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S (fun n => f (sig n)) d.1) atTop (𝓝 L)) ∧
    (∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S (fun n => f (S.Mact (sig n))) d.1) atTop (𝓝 L))


/-- The ray average of a pointwise difference is the difference of ray averages. -/
lemma rayAverage_sub {f g : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C) (d : ℤ × ℤ) :
    rayAverage (fun n => f n - g n) d = rayAverage f d - rayAverage g d := by
  have hsf := summable_ray_weighted hC hf d
  have hsg := summable_ray_weighted hC hg d
  have hpt : ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * (f (((m : ℤ) * d.1), ((m : ℤ) * d.2)) -
      g (((m : ℤ) * d.1), ((m : ℤ) * d.2))) =
      (m : ℝ) ^ (-6 : ℤ) * f (((m : ℤ) * d.1), ((m : ℤ) * d.2)) -
      (m : ℝ) ^ (-6 : ℤ) * g (((m : ℤ) * d.1), ((m : ℤ) * d.2)) := by
    intro m; ring
  rw [rayAverage, rayAverage, rayAverage]
  simp only [hpt]
  rw [Summable.tsum_sub hsf hsg]
  ring

/-- Linearity of `μ_d` on the domain where both ladder means exist. -/
lemma muSqrt_sub_eq_of_tendsto {f g : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C) {d : ℤ × ℤ}
    (hfmean : ∃ L : ℝ, Tendsto (ladderMeanSeq S f d) atTop (𝓝 L))
    (hgmean : ∃ L : ℝ, Tendsto (ladderMeanSeq S g d) atTop (𝓝 L)) :
    muSqrt S d (fun n => f n - g n) = muSqrt S d f - muSqrt S d g := by
  rcases hfmean with ⟨Lf, hLf⟩
  rcases hgmean with ⟨Lg, hLg⟩
  have hseq : Tendsto (ladderMeanSeq S (fun n => f n - g n) d) atTop (𝓝 (Lf - Lg)) := by
    have hdiff : ladderMeanSeq S (fun n => f n - g n) d =
        fun K => ladderMeanSeq S f d K - ladderMeanSeq S g d K := by
      funext K
      unfold ladderMeanSeq
      have hsum : ∑ k ∈ Finset.range K, rayAverage (fun n => f n - g n) (S.Mpow k d)
          = (∑ k ∈ Finset.range K, rayAverage f (S.Mpow k d))
            - (∑ k ∈ Finset.range K, rayAverage g (S.Mpow k d)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact rayAverage_sub hC hf hg _
      rw [hsum, sub_div]
    rw [hdiff]
    exact hLf.sub hLg
  rw [muSqrt, muSqrt, muSqrt, Filter.Tendsto.limUnder_eq hLf,
    Filter.Tendsto.limUnder_eq hLg, Filter.Tendsto.limUnder_eq hseq]

/-- `T_id` at `√D` is linear on differences when the means exist. -/
lemma TIdSqrt_sub_of_means {f g : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C)
    (hfm : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S f d.1) atTop (𝓝 L))
    (hgm : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S g d.1) atTop (𝓝 L))
    (hsubm : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S (fun n => f n - g n) d.1) atTop (𝓝 L)) :
    TIdSqrt S (fun n => f n - g n) = TIdSqrt S f - TIdSqrt S g := by
  have hsf := summable_weight_mu S hC hf hfm
  have hsg := summable_weight_mu S hC hg hgm
  have h2C : 0 ≤ 2 * C := by positivity
  have hsub_bound : ∀ n, |f n - g n| ≤ 2 * C := by
    intro n
    calc |f n - g n| ≤ |f n| + |g n| := abs_sub _ _
      _ ≤ C + C := add_le_add (hf n) (hg n)
      _ = 2 * C := by ring
  have hsdiff := summable_weight_mu S h2C hsub_bound hsubm
  unfold TIdSqrt
  rw [← sub_div]
  congr 1
  calc (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * muSqrt S d.1 (fun n => f n - g n))
      = ∑' d : {d : ℤ × ℤ // S.Reduced d},
        (S.w d.1 * muSqrt S d.1 f - S.w d.1 * muSqrt S d.1 g) := by
        refine tsum_congr (fun d => ?_)
        rw [muSqrt_sub_eq_of_tendsto S hC hf hg (hfm d) (hgm d)]
        ring
    _ = (∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * muSqrt S d.1 f)
        - (∑' d : {d : ℤ × ℤ // S.Reduced d}, S.w d.1 * muSqrt S d.1 g) :=
        Summable.tsum_sub hsf hsg

lemma exists_tendsto_ladder_sub {f g : ℤ × ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C) {d : ℤ × ℤ}
    (hfmean : ∃ L : ℝ, Tendsto (ladderMeanSeq S f d) atTop (𝓝 L))
    (hgmean : ∃ L : ℝ, Tendsto (ladderMeanSeq S g d) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto (ladderMeanSeq S (fun n => f n - g n) d) atTop (𝓝 L) := by
  rcases hfmean with ⟨Lf, hLf⟩
  rcases hgmean with ⟨Lg, hLg⟩
  refine ⟨Lf - Lg, ?_⟩
  have hdiff : ladderMeanSeq S (fun n => f n - g n) d =
      fun K => ladderMeanSeq S f d K - ladderMeanSeq S g d K := by
    funext K
    unfold ladderMeanSeq
    have hsum : ∑ k ∈ Finset.range K, rayAverage (fun n => f n - g n) (S.Mpow k d)
        = (∑ k ∈ Finset.range K, rayAverage f (S.Mpow k d))
          - (∑ k ∈ Finset.range K, rayAverage g (S.Mpow k d)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact rayAverage_sub hC hf hg _
    rw [hsum, sub_div]
  rw [hdiff]
  exact hLf.sub hLg

/-- **Vanishing of the concrete defect at `r = √D`.** For every bounded twist whose three
families of reduced-direction ladder means exist, the weighted symmetrised defect
`D(ε) = ρ(ε∘M) − ρ(ε)` vanishes. -/
theorem defectSqrt_zero (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C)
    (hm : S.HasSqrtDefectMeans f) : S.defectSqrt f = 0 := by
  rcases hm with ⟨hfm, _hfs, hfms⟩
  have hM : TIdSqrt S (fun n => f (S.Mact n)) = TIdSqrt S f := by
    unfold TIdSqrt
    congr 1
    refine tsum_congr (fun d => ?_)
    rw [muSqrt_comp_Mact_eq_of_tendsto S (f := f) hC hf (hfm d)]
  have hConj : TIdSqrt S (fun n => f (S.Mact (sig n))) = TIdSqrt S (fun n => f (sig n)) := by
    unfold TIdSqrt
    congr 1
    refine tsum_congr (fun d => ?_)
    rw [muSqrt_sigma_eq_Msigma_of_tendsto S f hC hf (hfms d)]
  unfold defectSqrt rhoSqrt TsigmaSqrt
  rw [hM, hConj]
  ring

/-- **Theorem 4.1(iii), √D clause, concrete form.** At `r = √D` (`u² − Dv² = 1`, `u,v > 0`),
`P = σMσ = M⁻¹` and the symmetrised reduced-direction defect of every bounded twist in its
domain vanishes. -/
theorem thm_defect_iii_zero_sqrt_concrete (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : S.HasSqrtDefectMeans f) :
    (∀ n : ℤ × ℤ, sig (S.Mact (sig n)) = S.Minv n) ∧ S.defectSqrt f = 0 :=
  ⟨S.sig_Mact_sig_eq_Minv, S.defectSqrt_zero f hC hf hm⟩

/-- The concrete defect is explicitly one half of the weighted `T_id` of the twist
`f_ε = ε∘Mσ − ε∘σ` (Theorem 4.1(i) at `√D`), in its bounded form.  We record the vanishing
consequence in the form needed above. -/
theorem defectSqrt_eq_zero_of_means (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : S.HasSqrtDefectMeans f) : S.defectSqrt f = 0 :=
  S.defectSqrt_zero f hC hf hm


/-- **Theorem 4.1(i), concrete `√D` form.** On the domain where the ladder means exist, the
defect is one half of the weighted identity-type ladder functional applied to
`f_ε = ε∘Mσ − ε∘σ`. -/
theorem defectSqrt_eq_half_twist (f : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C) (hm : S.HasSqrtDefectMeans f) :
    S.defectSqrt f = (1 / 2 : ℝ) *
      TIdSqrt S (fun n => f (S.Mact (sig n)) - f (sig n)) := by
  rcases hm with ⟨hfm, hfs, hfms⟩
  let Mf : ℤ × ℤ → ℝ := fun n => f (S.Mact n)
  let Sf : ℤ × ℤ → ℝ := fun n => f (sig n)
  let MSf : ℤ × ℤ → ℝ := fun n => f (S.Mact (sig n))
  let F : ℤ × ℤ → ℝ := fun n => MSf n - Sf n
  have hMb : ∀ n, |Mf n| ≤ C := fun n => hf _
  have hSb : ∀ n, |Sf n| ≤ C := fun n => hf _
  have hMSb : ∀ n, |MSf n| ≤ C := fun n => hf _
  have hM : TIdSqrt S Mf = TIdSqrt S f := by
    unfold TIdSqrt
    congr 1
    refine tsum_congr (fun d => ?_)
    rw [muSqrt_comp_Mact_eq_of_tendsto S (f := f) hC hf (hfm d)]
  have hFmeans : ∀ d : {d : ℤ × ℤ // S.Reduced d},
      ∃ L : ℝ, Tendsto (ladderMeanSeq S F d.1) atTop (𝓝 L) := by
    intro d
    exact exists_tendsto_ladder_sub S hC hMSb hSb (hfms d) (hfs d)
  have hF : TIdSqrt S F = TIdSqrt S MSf - TIdSqrt S Sf :=
    TIdSqrt_sub_of_means S hC hMSb hSb hfms hfs hFmeans
  have hMSb' : (fun n => f (S.Mact (sig n)) - f (sig n)) = F := rfl
  rw [hMSb']
  unfold defectSqrt rhoSqrt TsigmaSqrt
  change ((TIdSqrt S Mf + TIdSqrt S MSf) / 2 - (TIdSqrt S f + TIdSqrt S Sf) / 2) = _
  rw [hM, hF]
  ring


end Setup
end TwistedOpen3

#print axioms TwistedOpen3.Setup.defectSqrt_zero
#print axioms TwistedOpen3.Setup.thm_defect_iii_zero_sqrt_concrete
#print axioms TwistedOpen3.Setup.defectSqrt_eq_half_twist
