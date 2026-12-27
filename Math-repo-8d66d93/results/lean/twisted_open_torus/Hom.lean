import Erg2

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

noncomputable section

local instance : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle

namespace T7
open TwistedTorus TwistedOpen3

/-- The real point `(x,y) ↦ (x mod 1, y mod 1)` in `𝕋²`. -/
def ptR (w : ℝ × ℝ) : Torus := ((w.1 : AddT), (w.2 : AddT))

lemma continuous_ptR : Continuous ptR := by
  unfold ptR
  fun_prop

lemma ptR_add (w u : ℝ × ℝ) : ptR (w + u) = ptR w + ptR u := by
  ext <;> simp [ptR, AddCircle.coe_add]

lemma ptR_zero : ptR (0, 0) = 0 := by
  ext <;> simp [ptR]

lemma ptR_one_zero : ptR (1, 0) = 0 := by
  ext
  · simp [ptR, AddCircle.coe_eq_zero_iff]
  · simp [ptR]

def Ureal (P : PellData) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((P.u : ℝ) * w.1 + (P.v : ℝ) * w.2,
    ((P.D : ℝ) * (P.v : ℝ)) * w.1 + (P.u : ℝ) * w.2)

lemma addT_zsmul_coe (n : ℤ) (x : ℝ) :
    n • (x : AddT) = (((n : ℝ) * x) : AddT) := by
  rw [← AddCircle.coe_zsmul (p := (1 : ℝ)) (n := n) (x := x)]
  congr 1
  simp

lemma ptR_U (P : PellData) (w : ℝ × ℝ) :
    ptR (Ureal P w) = U P (ptR w) := by
  ext
  · change ((((P.u : ℝ) * w.1 + (P.v : ℝ) * w.2 : ℝ)) : AddT) =
      P.u • (w.1 : AddT) + P.v • (w.2 : AddT)
    rw [AddCircle.coe_add, addT_zsmul_coe, addT_zsmul_coe]
  · change (((((P.D : ℝ) * (P.v : ℝ)) * w.1 + (P.u : ℝ) * w.2 : ℝ)) : AddT) =
      ((P.D : ℤ) * P.v) • (w.1 : AddT) + P.u • (w.2 : AddT)
    rw [AddCircle.coe_add, addT_zsmul_coe, addT_zsmul_coe]
    congr 1
    push_cast
    ring

lemma ptR_U_iter (P : PellData) (k : ℕ) (w : ℝ × ℝ) :
    ptR ((Ureal P)^[k] w) = (U P)^[k] (ptR w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ptR_U, ih]

lemma Ureal_smul (P : PellData) (c : ℝ) (w : ℝ × ℝ) :
    Ureal P (c • w) = c • Ureal P w := by
  ext <;> simp [Ureal] <;> ring

lemma Ureal_iter_smul (P : PellData) (k : ℕ) (c : ℝ) (w : ℝ × ℝ) :
    (Ureal P)^[k] (c • w) = c • (Ureal P)^[k] w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Ureal_smul]

lemma sigT_ptR (w : ℝ × ℝ) : sigT (ptR w) = ptR (w.1, -w.2) := by
  ext <;> simp [sigT, ptR]

def vs (P : PellData) : ℝ × ℝ := (1, -P.r)

def lamInv (P : PellData) : ℝ := (P.u : ℝ) - (P.v : ℝ) * P.r

lemma lamInv_mul_lam (P : PellData) :
    lamInv P * ((P.u : ℝ) + (P.v : ℝ) * P.r) = 1 := by
  unfold lamInv
  have h := P.norm_real
  have hr := P.r_sq
  nlinarith [hr]

lemma lam_pos (P : PellData) : 0 < (P.u : ℝ) + (P.v : ℝ) * P.r := by
  have hu : (1 : ℝ) < (P.u : ℝ) := by exact_mod_cast PellData_u_gt_one P
  have hv : 0 < (P.v : ℝ) := by exact_mod_cast P.v_pos
  have hr : 0 < P.r := P.r_pos
  nlinarith [mul_pos hv hr]

lemma lam_gt_one (P : PellData) : 1 < (P.u : ℝ) + (P.v : ℝ) * P.r := by
  have hu : (1 : ℝ) < (P.u : ℝ) := by exact_mod_cast PellData_u_gt_one P
  have hv : 0 < (P.v : ℝ) := by exact_mod_cast P.v_pos
  have hr : 0 < P.r := P.r_pos
  nlinarith [mul_pos hv hr]

lemma lamInv_eq_inv (P : PellData) :
    lamInv P = ((P.u : ℝ) + (P.v : ℝ) * P.r)⁻¹ := by
  have h := lamInv_mul_lam P
  have hpos := lam_pos P
  field_simp [ne_of_gt hpos]
  linarith

lemma lamInv_pos (P : PellData) : 0 < lamInv P := by
  rw [lamInv_eq_inv]
  exact inv_pos.mpr (lam_pos P)

lemma lamInv_lt_one (P : PellData) : lamInv P < 1 := by
  rw [lamInv_eq_inv]
  have hgt := lam_gt_one P
  have hpos := lam_pos P
  rw [inv_lt_one₀ hpos]
  exact hgt

lemma Ureal_vs (P : PellData) : Ureal P (vs P) = lamInv P • vs P := by
  ext
  · simp [Ureal, vs, lamInv]
    ring
  · change ((P.D : ℝ) * (P.v : ℝ) * 1 + (P.u : ℝ) * (-P.r)) =
      ((P.u : ℝ) - (P.v : ℝ) * P.r) * (-P.r)
    have hr : P.r ^ 2 = (P.D : ℝ) := P.r_sq
    rw [← hr]
    ring

lemma Ureal_iter_vs (P : PellData) (k : ℕ) :
    (Ureal P)^[k] (vs P) = (lamInv P)^k • vs P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Ureal_smul, Ureal_vs]
      simp [smul_smul, pow_succ, mul_comm, mul_left_comm, mul_assoc]

def thetaStar (P : PellData) : Torus := ptR (1 / 2, P.r / 2)

lemma thetaStar_eq_neg_half (P : PellData) :
    thetaStar P = ptR ((-1 / 2 : ℝ) • vs P) := by
  have hvec : ((-1 / 2 : ℝ) • vs P) + (1, 0) = (1 / 2, P.r / 2) := by
    ext <;> simp [vs] <;> ring
  unfold thetaStar
  rw [← hvec, ptR_add, ptR_one_zero, add_zero]

lemma sigT_thetaStar_eq_half (P : PellData) :
    sigT (thetaStar P) = ptR ((1 / 2 : ℝ) • vs P) := by
  unfold thetaStar
  rw [sigT_ptR]
  congr 1
  ext <;> simp [vs] <;> ring

lemma lamInv_pow_tendsto_zero (P : PellData) :
    Tendsto (fun k : ℕ => (lamInv P)^k) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_of_pos (lamInv_pos P)]
  exact lamInv_lt_one P

lemma U_iter_thetaStar_tendsto_zero (P : PellData) :
    Tendsto (fun k : ℕ => (U P)^[k] (thetaStar P)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ => (Ureal P)^[k] ((-1 / 2 : ℝ) • vs P))
      atTop (𝓝 (0, 0)) := by
    have hcoord : ∀ k : ℕ, (Ureal P)^[k] ((-1 / 2 : ℝ) • vs P) =
        (((-1 / 2 : ℝ) * (lamInv P)^k), ((-1 / 2 : ℝ) * (lamInv P)^k * (-P.r))) := by
      intro k
      rw [Ureal_iter_smul, Ureal_iter_vs]
      ext <;> simp [vs] <;> ring
    have h1 : Tendsto (fun k : ℕ => (-(2 : ℝ)⁻¹) * (lamInv P)^k) atTop (𝓝 0) := by
      simpa using (lamInv_pow_tendsto_zero P).const_mul (-(2 : ℝ)⁻¹)
    have h2 : Tendsto (fun k : ℕ => ((-(2 : ℝ)⁻¹) * (lamInv P)^k) * (-P.r)) atTop (𝓝 0) := by
      simpa using h1.mul_const (-P.r)
    have hpair : Tendsto (fun k : ℕ =>
        (((-(2 : ℝ)⁻¹) * (lamInv P)^k), ((-(2 : ℝ)⁻¹) * (lamInv P)^k) * (-P.r)))
        atTop (𝓝 (0, 0)) := by
      exact h1.prodMk_nhds h2
    refine hpair.congr (fun k => ?_)
    rw [hcoord k]
    ext <;> ring
  have hcomp := continuous_ptR.tendsto (0, 0) |>.comp hreal
  have hzero : ptR (0, 0) = 0 := ptR_zero
  rw [hzero] at hcomp
  refine hcomp.congr (fun k => ?_)
  rw [thetaStar_eq_neg_half, ← ptR_U_iter]
  rfl

lemma U_iter_sigT_thetaStar_tendsto_zero (P : PellData) :
    Tendsto (fun k : ℕ => (U P)^[k] (sigT (thetaStar P))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ => (Ureal P)^[k] ((1 / 2 : ℝ) • vs P))
      atTop (𝓝 (0, 0)) := by
    have hcoord : ∀ k : ℕ, (Ureal P)^[k] ((1 / 2 : ℝ) • vs P) =
        (((1 / 2 : ℝ) * (lamInv P)^k), (((1 / 2 : ℝ) * (lamInv P)^k) * (-P.r))) := by
      intro k
      rw [Ureal_iter_smul, Ureal_iter_vs]
      ext <;> simp [vs] <;> ring
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ * (lamInv P)^k) atTop (𝓝 0) := by
      simpa using (lamInv_pow_tendsto_zero P).const_mul (2 : ℝ)⁻¹
    have h2 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹ * (lamInv P)^k) * (-P.r)) atTop (𝓝 0) := by
      simpa using h1.mul_const (-P.r)
    have hpair : Tendsto (fun k : ℕ =>
        (((2 : ℝ)⁻¹ * (lamInv P)^k), ((2 : ℝ)⁻¹ * (lamInv P)^k) * (-P.r)))
        atTop (𝓝 (0, 0)) := by
      exact h1.prodMk_nhds h2
    refine hpair.congr (fun k => ?_)
    rw [hcoord k]
    ext <;> ring
  have hcomp := continuous_ptR.tendsto (0, 0) |>.comp hreal
  have hzero : ptR (0, 0) = 0 := ptR_zero
  rw [hzero] at hcomp
  refine hcomp.congr (fun k => ?_)
  rw [sigT_thetaStar_eq_half, ← ptR_U_iter]
  rfl

lemma tendsto_B_thetaStar (P : PellData) :
    Tendsto (fun K : ℕ => B P K (thetaStar P)) atTop
      (𝓝 (2 * (TwistedOpen3.Setup.Z6 * P.W))) := by
  have h1 := (continuous_H P).tendsto 0 |>.comp (U_iter_thetaStar_tendsto_zero P)
  have h2 := (continuous_H P).tendsto 0 |>.comp (U_iter_sigT_thetaStar_tendsto_zero P)
  have hsum := h1.add h2
  have hre : Tendsto (fun k : ℕ =>
      (H P ((U P)^[k] (thetaStar P)) +
        H P ((U P)^[k] (sigT (thetaStar P)))).re) atTop
      (𝓝 ((H P 0 + H P 0).re)) :=
    Complex.continuous_re.tendsto _ |>.comp hsum
  have hlim : (H P 0 + H P 0).re = 2 * (TwistedOpen3.Setup.Z6 * P.W) := by
    have hz : zeta6 = TwistedOpen3.Setup.Z6 := rfl
    rw [H_zero, hz]
    simp [Complex.add_re]
    ring
  rw [hlim] at hre
  have hces := hre.cesaro
  refine hces.congr (fun K => ?_)
  rfl

end T7

end
