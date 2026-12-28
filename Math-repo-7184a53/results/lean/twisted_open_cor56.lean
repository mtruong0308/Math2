import Mathlib

/- ===== from TorusCore.lean ===== -/

/-!
# Additive characters and the dual torus: core definitions and summability

This file starts the formalisation of §5 of `results/tex/twisted-open.tex`
(Theorem `thm:torus` and its supporting Lemmas `lem:dual`, `lem:H`,
Corollaries `cor:dual`, `cor:AP`).

The arithmetic setup is a non-square `D > 1` with a positive Pell solution
`u² - D v² = 1` (`u,v > 0`), which covers the paper's fundamental totally
positive unit `ε_r = u + v√D`.  Reduced directions are the primitive pairs
`(a,b) ∈ ℕ²`, `b ≥ 1`, `v a ≥ u b`.
-/

set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Filter Finset MeasureTheory

noncomputable section

namespace TwistedTorus

/-- The arithmetic data of §5: `D>1` non-square and a positive solution
`u² - D v² = 1` (a totally positive unit `ε_r = u + v√D > 1`). -/
structure PellData where
  D : ℕ
  D_gt_one : 1 < D
  D_nonsquare : ¬ IsSquare D
  u : ℤ
  v : ℤ
  u_pos : 0 < u
  v_pos : 0 < v
  norm : u ^ 2 - (D : ℤ) * v ^ 2 = 1

/-- The `p = 3` series `∑_{n : ℕ} n^{-3}` (with the `n = 0` term `0`). -/
lemma summable_inv_cube_nat : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 3) := by
  have h : Summable (fun n : ℕ => (((n : ℝ) ^ 3)⁻¹)) :=
    (Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num)
  refine h.congr (fun n => ?_)
  rw [inv_pow]

namespace PellData

variable (P : PellData)

/-! ### Real numbers attached to the unit -/

/-- `r = √D`. -/
def r : ℝ := Real.sqrt (P.D : ℝ)

/-- `c = u/v > r`. -/
def c : ℝ := (P.u : ℝ) / (P.v : ℝ)

/-- `Δ = log(u+v√D)`. -/
def Delta : ℝ := Real.log ((P.u : ℝ) + (P.v : ℝ) * P.r)

lemma D_pos : (0 : ℝ) < (P.D : ℝ) := by exact_mod_cast (lt_trans zero_lt_one P.D_gt_one)

lemma r_pos : 0 < P.r := Real.sqrt_pos.2 P.D_pos

lemma one_lt_r : 1 < P.r := by
  unfold PellData.r
  rw [Real.lt_sqrt (by norm_num)]
  exact_mod_cast P.D_gt_one

lemma r_sq : P.r ^ 2 = (P.D : ℝ) := by
  unfold PellData.r
  rw [sq, Real.mul_self_sqrt P.D_pos.le]

lemma u_real_pos : (0 : ℝ) < (P.u : ℝ) := by exact_mod_cast P.u_pos
lemma v_real_pos : (0 : ℝ) < (P.v : ℝ) := by exact_mod_cast P.v_pos

lemma norm_real : (P.u : ℝ) ^ 2 - (P.D : ℝ) * (P.v : ℝ) ^ 2 = 1 := by
  exact_mod_cast P.norm

lemma c_pos : 0 < P.c := div_pos P.u_real_pos P.v_real_pos

lemma c_sq_sub_D : P.c ^ 2 - (P.D : ℝ) = ((P.v : ℝ) ^ 2)⁻¹ := by
  have hv : (P.v : ℝ) ≠ 0 := ne_of_gt P.v_real_pos
  unfold PellData.c
  rw [div_pow]
  field_simp [hv]
  simpa [mul_comm] using P.norm_real

lemma D_lt_c_sq : (P.D : ℝ) < P.c ^ 2 := by
  have h : 0 < ((P.v : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos P.v_real_pos 2)
  linarith [P.c_sq_sub_D]

/-- The key inequality `r < u/v`. -/
lemma r_lt_c : P.r < P.c := by
  have hc0 : 0 ≤ P.c := le_of_lt P.c_pos
  unfold PellData.r
  rw [← Real.sqrt_sq hc0]
  exact Real.sqrt_lt_sqrt P.D_pos.le P.D_lt_c_sq

lemma c_sub_r_pos : 0 < P.c - P.r := sub_pos.mpr P.r_lt_c

/-! ### Reduced directions and their weights -/

/-- Reduced direction: primitive `(a,b) ∈ ℕ²`, `b ≥ 1`, `v a ≥ u b`.
(Since `u,v > 0`, this forces `a > 0` automatically.) -/
def Reduced (d : ℕ × ℕ) : Prop :=
  Nat.gcd d.1 d.2 = 1 ∧ 1 ≤ d.2 ∧ P.u * (d.2 : ℤ) ≤ P.v * (d.1 : ℤ)

instance instDecidableReduced (d : ℕ × ℕ) : Decidable (P.Reduced d) := by
  unfold PellData.Reduced
  infer_instance

/-- `Q_r(d) = a² - D b²` for `d = (a,b)`. -/
def Q (d : ℕ × ℕ) : ℝ :=
  (d.1 : ℝ) ^ 2 - (P.D : ℝ) * (d.2 : ℝ) ^ 2

/-- `w_d = Q_r(d)^{-3}`. -/
def w (d : ℕ × ℕ) : ℝ := (P.Q d)⁻¹ ^ 3

/-- The restricted weight, zero off reduced directions. -/
def rwTerm (d : ℕ × ℕ) : ℝ := by
  classical
  exact if P.Reduced d then P.w d else 0

lemma reduced_b_pos {d : ℕ × ℕ} (hd : P.Reduced d) : 0 < (d.2 : ℝ) := by
  have : 0 < d.2 := lt_of_lt_of_le Nat.zero_lt_one hd.2.1
  exact_mod_cast this

lemma reduced_a_pos {d : ℕ × ℕ} (hd : P.Reduced d) : 0 < (d.1 : ℝ) := by
  have hb : 0 < (d.2 : ℝ) := P.reduced_b_pos hd
  have hineq : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd.2.2
  have hu := P.u_real_pos
  have hv := P.v_real_pos
  have hpos : 0 < (P.v : ℝ) * (d.1 : ℝ) := by
    have : 0 < (P.u : ℝ) * (d.2 : ℝ) := mul_pos hu hb
    linarith
  exact pos_of_mul_pos_right hpos (le_of_lt hv)

lemma reduced_ratio_le {d : ℕ × ℕ} (hd : P.Reduced d) :
    P.c * (d.2 : ℝ) ≤ (d.1 : ℝ) := by
  have hineq : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by
    exact_mod_cast hd.2.2
  unfold PellData.c
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' P.v_real_pos).mpr (by linarith [hineq])

/-- `Q_r(d) = (a-rb)(a+rb)`. -/
lemma Q_eq_factor (d : ℕ × ℕ) :
    P.Q d = ((d.1 : ℝ) - P.r * (d.2 : ℝ)) * ((d.1 : ℝ) + P.r * (d.2 : ℝ)) := by
  unfold PellData.Q
  rw [← P.r_sq]
  ring

/-- On reduced directions, `Q_r(d)` is positive. -/
lemma Q_pos_of_reduced {d : ℕ × ℕ} (hd : P.Reduced d) : 0 < P.Q d := by
  have hb := P.reduced_b_pos hd
  have ha := P.reduced_a_pos hd
  have hc := P.reduced_ratio_le hd
  have h1 : 0 < ((d.1 : ℝ) - P.r * (d.2 : ℝ)) := by
    have : (P.c - P.r) * (d.2 : ℝ) ≤ (d.1 : ℝ) - P.r * (d.2 : ℝ) := by
      nlinarith
    have hpos : 0 < (P.c - P.r) * (d.2 : ℝ) := mul_pos P.c_sub_r_pos hb
    linarith
  have h2 : 0 < ((d.1 : ℝ) + P.r * (d.2 : ℝ)) := by
    have : 0 < P.r * (d.2 : ℝ) := mul_pos P.r_pos hb
    linarith
  rw [P.Q_eq_factor]
  exact mul_pos h1 h2

/-- The paper's product lower bound `Q_r(d) ≥ (u/v - √D) a b` on reduced
directions. -/
lemma Q_ge_prod {d : ℕ × ℕ} (hd : P.Reduced d) :
    (P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)) ≤ P.Q d := by
  have hb := P.reduced_b_pos hd
  have ha := P.reduced_a_pos hd
  have hc := P.reduced_ratio_le hd
  have h1 : (P.c - P.r) * (d.2 : ℝ) ≤ (d.1 : ℝ) - P.r * (d.2 : ℝ) := by
    nlinarith
  have h2 : (d.1 : ℝ) ≤ (d.1 : ℝ) + P.r * (d.2 : ℝ) := by
    have : 0 ≤ P.r * (d.2 : ℝ) := mul_nonneg P.r_pos.le hb.le
    linarith
  have h1nonneg : 0 ≤ (d.1 : ℝ) - P.r * (d.2 : ℝ) := by
    have hpos : 0 < (P.c - P.r) * (d.2 : ℝ) := mul_pos P.c_sub_r_pos hb
    linarith
  rw [P.Q_eq_factor]
  calc
    (P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ))
        = ((P.c - P.r) * (d.2 : ℝ)) * (d.1 : ℝ) := by ring
    _ ≤ ((d.1 : ℝ) - P.r * (d.2 : ℝ)) * (d.1 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 ha.le
    _ ≤ ((d.1 : ℝ) - P.r * (d.2 : ℝ)) * ((d.1 : ℝ) + P.r * (d.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 h1nonneg

/-- Pointwise majorant `(c-r)^{-3} a^{-3} b^{-3}` for reduced weights. -/
lemma w_le_major {d : ℕ × ℕ} (hd : P.Reduced d) :
    P.w d ≤ ((P.c - P.r)⁻¹ ^ 3) * (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3)) := by
  have hQpos := P.Q_pos_of_reduced hd
  have hLpos : 0 < (P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)) :=
    mul_pos P.c_sub_r_pos (mul_pos (P.reduced_a_pos hd) (P.reduced_b_pos hd))
  have hLle := P.Q_ge_prod hd
  have hinv : (P.Q d)⁻¹ ≤ (((P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)))⁻¹) :=
    inv_anti₀ hLpos hLle
  have hpow : ((P.Q d)⁻¹) ^ 3 ≤ ((((P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)))⁻¹) ^ 3) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hQpos.le) hinv 3
  have ha_ne : (d.1 : ℝ) ≠ 0 := ne_of_gt (P.reduced_a_pos hd)
  have hb_ne : (d.2 : ℝ) ≠ 0 := ne_of_gt (P.reduced_b_pos hd)
  have hcr : P.c - P.r ≠ 0 := ne_of_gt P.c_sub_r_pos
  have heq : ((((P.c - P.r) * ((d.1 : ℝ) * (d.2 : ℝ)))⁻¹) ^ 3)
      = ((P.c - P.r)⁻¹ ^ 3) * (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3)) := by
    rw [mul_inv_rev, mul_pow, mul_inv_rev, mul_pow, inv_pow, inv_pow, inv_pow]
    ring
  unfold PellData.w
  rw [← heq]
  exact hpow

/-! ### Absolute convergence of the ladder weight sum -/

/-- The majorant series is summable. -/
lemma summable_major :
    Summable (fun d : ℕ × ℕ =>
      ((P.c - P.r)⁻¹ ^ 3) * (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3))) := by
  have h1 := summable_inv_cube_nat
  have hprod : Summable (fun d : ℕ × ℕ =>
      (((d.1 : ℝ)⁻¹ ^ 3)) * (((d.2 : ℝ)⁻¹ ^ 3))) := by
    refine Summable.mul_of_nonneg h1 h1 (fun _ => ?_) (fun _ => ?_)
    · positivity
    · positivity
  simpa only [mul_assoc] using Summable.mul_left ((P.c - P.r)⁻¹ ^ 3) hprod

/-- Summability of `∑_d w_d` over reduced directions. -/
theorem summable_reduced : Summable P.rwTerm := by
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) P.summable_major
  · unfold PellData.rwTerm
    split_ifs with h
    · exact pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced h).le) 3
    · exact le_rfl
  · unfold PellData.rwTerm
    split_ifs with h
    · exact P.w_le_major h
    · have hcri : 0 ≤ (P.c - P.r)⁻¹ := inv_nonneg.mpr P.c_sub_r_pos.le
      positivity

/-- `W = ∑_O w_O`, the total ladder weight. -/
def W : ℝ := ∑' d : ℕ × ℕ, P.rwTerm d

lemma W_nonneg : 0 ≤ P.W := by
  refine tsum_nonneg (fun d => ?_)
  unfold PellData.rwTerm
  split_ifs with h
  · exact pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced h).le) 3
  · exact le_rfl

/-- The unit direction `d = (u,v)` (embedded in `ℕ²`) is reduced. -/
def unitDir : ℕ × ℕ := (P.u.toNat, P.v.toNat)

lemma unitDir_u_cast : ((P.unitDir.1 : ℕ) : ℤ) = P.u := by
  unfold PellData.unitDir
  exact Int.toNat_of_nonneg P.u_pos.le

lemma unitDir_v_cast : ((P.unitDir.2 : ℕ) : ℤ) = P.v := by
  unfold PellData.unitDir
  exact Int.toNat_of_nonneg P.v_pos.le

lemma unitDir_reduced : P.Reduced P.unitDir := by
  refine ⟨?_, ?_, ?_⟩
  · -- `gcd(u,v)=1` from `u² - D v² = 1`.
    unfold PellData.unitDir
    set a := P.u.toNat
    set b := P.v.toNat
    have ha : (a : ℤ) = P.u := P.unitDir_u_cast
    have hb : (b : ℤ) = P.v := P.unitDir_v_cast
    have hg_dvd_u : (Nat.gcd a b : ℤ) ∣ P.u := by
      rw [← ha]
      exact_mod_cast Nat.gcd_dvd_left a b
    have hg_dvd_v : (Nat.gcd a b : ℤ) ∣ P.v := by
      rw [← hb]
      exact_mod_cast Nat.gcd_dvd_right a b
    have hg_dvd_u2 : (Nat.gcd a b : ℤ) ∣ P.u ^ 2 :=
      dvd_pow hg_dvd_u (by norm_num)
    have hg_dvd_v2 : (Nat.gcd a b : ℤ) ∣ P.v ^ 2 :=
      dvd_pow hg_dvd_v (by norm_num)
    have hg_dvd_Dv2 : (Nat.gcd a b : ℤ) ∣ (P.D : ℤ) * P.v ^ 2 :=
      dvd_mul_of_dvd_right hg_dvd_v2 _
    have hg_dvd_one : (Nat.gcd a b : ℤ) ∣ (1 : ℤ) := by
      have hdiff : (Nat.gcd a b : ℤ) ∣ (P.u ^ 2 - (P.D : ℤ) * P.v ^ 2) :=
        dvd_sub hg_dvd_u2 hg_dvd_Dv2
      rwa [P.norm] at hdiff
    have hg_nat : Nat.gcd a b ∣ 1 := by exact_mod_cast hg_dvd_one
    exact Nat.dvd_one.mp hg_nat
  · -- `1 ≤ v`.
    unfold PellData.unitDir
    have hcast : (P.v.toNat : ℤ) = P.v := Int.toNat_of_nonneg P.v_pos.le
    have hcast1 : (1 : ℤ) ≤ (P.v.toNat : ℤ) := by
      rw [hcast]
      exact P.v_pos
    exact_mod_cast hcast1
  · -- `u * v ≤ v * u`.
    rw [P.unitDir_u_cast, P.unitDir_v_cast]
    exact le_of_eq (mul_comm _ _)

lemma Q_unitDir : P.Q P.unitDir = 1 := by
  unfold PellData.Q PellData.unitDir
  have hu : ((P.u.toNat : ℕ) : ℝ) = (P.u : ℝ) := by exact_mod_cast P.unitDir_u_cast
  have hv : ((P.v.toNat : ℕ) : ℝ) = (P.v : ℝ) := by exact_mod_cast P.unitDir_v_cast
  rw [hu, hv, P.norm_real]

lemma rwTerm_unitDir : P.rwTerm P.unitDir = 1 := by
  unfold PellData.rwTerm PellData.w
  rw [if_pos P.unitDir_reduced, P.Q_unitDir]
  norm_num

lemma one_le_W : 1 ≤ P.W := by
  unfold PellData.W
  have hnonneg : ∀ d ∉ ({P.unitDir} : Finset (ℕ × ℕ)), 0 ≤ P.rwTerm d := by
    intro d _
    unfold PellData.rwTerm
    split_ifs with h
    · exact pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced h).le) 3
    · exact le_rfl
  have h := P.summable_reduced.sum_le_tsum {P.unitDir} hnonneg
  simpa [P.rwTerm_unitDir] using h

lemma W_pos : 0 < P.W := lt_of_lt_of_le zero_lt_one P.one_le_W

end PellData

/-! ## The dual torus, characters and the function `F` -/

/-- The compact additive circle `ℝ / ℤ`. -/
abbrev AddT : Type := AddCircle (1 : ℝ)

/-- The dual torus `𝕋² = (ℝ/ℤ)²`. -/
abbrev Torus : Type := AddT × AddT

/-- The additive pairing `⟨θ,n⟩ = θ₄ n₄ + θ₀ n₀` into `ℝ/ℤ`. -/
def pair (x : Torus) (n : ℤ × ℤ) : AddT := n.1 • x.1 + n.2 • x.2

/-- The additive character `χ_θ(n) = e^{2π i ⟨θ,n⟩}`, as a complex number. -/
def torusChar (x : Torus) (n : ℤ × ℤ) : ℂ :=
  (AddCircle.toCircle (pair x n) : ℂ)

lemma pair_add (x : Torus) (m n : ℤ × ℤ) :
    pair x (m + n) = pair x m + pair x n := by
  simp only [pair, Prod.fst_add, Prod.snd_add, add_smul]
  abel

/-- `χ_θ` is a multiplicative character in `n`. -/
lemma torusChar_add (x : Torus) (m n : ℤ × ℤ) :
    torusChar x (m + n) = torusChar x m * torusChar x n := by
  simp only [torusChar, pair_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Scalar multiplication of an integer vector by `m : ℕ`. -/
def smulInt (m : ℕ) (n : ℤ × ℤ) : ℤ × ℤ := ((m : ℤ) * n.1, (m : ℤ) * n.2)

lemma pair_smulInt (x : Torus) (m : ℕ) (n : ℤ × ℤ) :
    pair x (smulInt m n) = (m : ℤ) • pair x n := by
  simp only [pair, smulInt, smul_add, add_smul, mul_smul]

/-- `torusChar θ (m n) = fourier m (⟨θ,n⟩)`. -/
lemma torusChar_smulInt (x : Torus) (m : ℕ) (n : ℤ × ℤ) :
    torusChar x (smulInt m n) = (fourier (T := 1) (m : ℤ) (pair x n) : ℂ) := by
  rw [torusChar, fourier_apply, pair_smulInt]

/-- The character as a product of the two one-dimensional Fourier characters. -/
lemma torusChar_eq_fourier (x : Torus) (n : ℤ × ℤ) :
    torusChar x n =
      (fourier (T := 1) n.1 x.1 : ℂ) *
        (fourier (T := 1) n.2 x.2 : ℂ) := by
  simp only [torusChar, pair, fourier_apply, AddCircle.toCircle_add, Circle.coe_mul]

/-- The matrix `M = [[u, Dv],[v,u]]` acting on lattice vectors `(n₄,n₀)`. -/
def Mmul (P : PellData) (n : ℤ × ℤ) : ℤ × ℤ :=
  (P.u * n.1 + ((P.D : ℤ) * P.v) * n.2, P.v * n.1 + P.u * n.2)

/-- The reflection `σ(n₄,n₀) = (n₄,-n₀)`. -/
def sigInt (n : ℤ × ℤ) : ℤ × ℤ := (n.1, -n.2)

/-- The transpose action `U = Mᵀ` on the torus. -/
def U (P : PellData) (x : Torus) : Torus :=
  (P.u • x.1 + P.v • x.2, ((P.D : ℤ) * P.v) • x.1 + P.u • x.2)

/-- The reflection `σ` on the torus. -/
def sigT (x : Torus) : Torus := (x.1, -x.2)

/-- The dual pairing identity `⟨Uθ,n⟩ = ⟨θ,Mn⟩`. -/
lemma pair_U (P : PellData) (x : Torus) (n : ℤ × ℤ) :
    pair (U P x) n = pair x (Mmul P n) := by
  simp only [pair, U, Mmul, smul_add, add_smul]
  module

/-- The reflection pairing identity `⟨σθ,n⟩ = ⟨θ,σn⟩`. -/
lemma pair_sigT (x : Torus) (n : ℤ × ℤ) :
    pair (sigT x) n = pair x (sigInt n) := by
  simp only [pair, sigT, sigInt, smul_neg, neg_smul]

lemma pair_U_iter (P : PellData) (k : ℕ) (x : Torus) (n : ℤ × ℤ) :
    pair ((U P)^[k] x) n = pair x ((Mmul P)^[k] n) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih =>
      calc
        pair ((U P)^[k.succ] x) n = pair ((U P)^[k] (U P x)) n := by
          rw [Function.iterate_succ_apply]
        _ = pair (U P x) ((Mmul P)^[k] n) := ih (U P x) n
        _ = pair x (Mmul P ((Mmul P)^[k] n)) := pair_U P x _
        _ = pair x ((Mmul P)^[k.succ] n) := by
          rw [Function.iterate_succ_apply']

lemma pair_U_iter_sigT (P : PellData) (k : ℕ) (x : Torus) (n : ℤ × ℤ) :
    pair ((U P)^[k] (sigT x)) n = pair x (sigInt ((Mmul P)^[k] n)) := by
  rw [pair_U_iter P, pair_sigT]

/-- The Fourier coefficients `m^{-6}` (`m = 0` term zero). -/
def fcoef (m : ℕ) : ℝ := (m : ℝ) ^ (-6 : ℤ)

/-- `ζ(6) = ∑_{m ≥ 1} m^{-6}` as a real `tsum` (with zero `m=0` term). -/
def zeta6 : ℝ := ∑' m : ℕ, fcoef m

lemma fcoef_nonneg (m : ℕ) : 0 ≤ fcoef m := by
  unfold fcoef
  positivity

lemma summable_fcoef : Summable fcoef := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  refine h.congr (fun m => ?_)
  unfold fcoef
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]

lemma one_le_tsum_fcoef : 1 ≤ zeta6 := by
  unfold zeta6
  have h := summable_fcoef.sum_le_tsum ({1} : Finset ℕ) (fun m _ => fcoef_nonneg m)
  simpa [fcoef] using h

lemma zeta6_pos : 0 < zeta6 := lt_of_lt_of_le zero_lt_one one_le_tsum_fcoef

/-- `F(t) = ∑_{m ≥ 1} m^{-6} e(mt)`, on `𝕋`. -/
def F (t : AddT) : ℂ :=
  ∑' m : ℕ, (fcoef m : ℂ) * (fourier (T := 1) (m : ℤ) t : ℂ)

/-- Each summand of `F`. -/
def Fterm (m : ℕ) (t : AddT) : ℂ :=
  (fcoef m : ℂ) * (fourier (T := 1) (m : ℤ) t : ℂ)

lemma continuous_Fterm (m : ℕ) : Continuous (Fterm m) := by
  unfold Fterm
  exact continuous_const.mul (fourier (T := 1) (m : ℤ)).continuous

lemma norm_Fterm_le (m : ℕ) (t : AddT) : ‖Fterm m t‖ ≤ fcoef m := by
  unfold Fterm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fcoef_nonneg m)]
  have hnorm : ‖(fourier (T := 1) (m : ℤ) t : ℂ)‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  rw [hnorm, mul_one]

lemma continuous_F : Continuous F := by
  refine continuous_tsum (u := fcoef) (fun m => continuous_Fterm m) summable_fcoef
    (fun m t => norm_Fterm_le m t)

lemma norm_F_le (t : AddT) : ‖F t‖ ≤ zeta6 := by
  unfold F zeta6
  have hsum_norm : Summable (fun m : ℕ => ‖Fterm m t‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => norm_Fterm_le m t) summable_fcoef
  have hFsum : Summable (fun m : ℕ => Fterm m t) := by
    refine Summable.of_norm hsum_norm
  calc
    ‖∑' m : ℕ, Fterm m t‖ ≤ ∑' m : ℕ, ‖Fterm m t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, fcoef m := hsum_norm.tsum_le_tsum (fun m => norm_Fterm_le m t) summable_fcoef

lemma F_zero : F 0 = (zeta6 : ℂ) := by
  unfold F zeta6
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun m => ?_)
  simp [fourier_apply]

/-- `F(⟨x,d⟩)` expression in terms of the character of `m d`. -/
lemma F_pair_eq (x : Torus) (n : ℤ × ℤ) :
    F (pair x n) = ∑' m : ℕ, (fcoef m : ℂ) * torusChar x (smulInt m n) := by
  unfold F
  refine tsum_congr (fun m => ?_)
  rw [torusChar_smulInt]



/-! ## The continuous function `H` on the dual torus (Lemma `lem:H`) -/

/-- Embed a pair of naturals as an integer lattice vector. -/
def natToInt (d : ℕ × ℕ) : ℤ × ℤ := ((d.1 : ℤ), (d.2 : ℤ))

/-- The `d`-th summand of `H`. -/
def Hterm (P : PellData) (d : ℕ × ℕ) (x : Torus) : ℂ := by
  classical
  exact if P.Reduced d then (P.w d : ℂ) * F (pair x (natToInt d)) else 0

/-- `H(x) = ∑_O w_O F(⟨x,d_O⟩)`. -/
def H (P : PellData) (x : Torus) : ℂ := ∑' d : ℕ × ℕ, Hterm P d x

lemma w_nonneg_of_reduced {P : PellData} {d : ℕ × ℕ} (hd : P.Reduced d) : 0 ≤ P.w d :=
  pow_nonneg (inv_nonneg.mpr (P.Q_pos_of_reduced hd).le) 3

lemma continuous_pair_right (n : ℤ × ℤ) : Continuous (fun x : Torus => pair x n) := by
  unfold pair
  fun_prop

lemma continuous_Hterm (P : PellData) (d : ℕ × ℕ) : Continuous (Hterm P d) := by
  unfold Hterm
  split_ifs with h
  · exact continuous_const.mul (continuous_F.comp (continuous_pair_right (natToInt d)))
  · exact continuous_const

lemma norm_Hterm_le (P : PellData) (d : ℕ × ℕ) (x : Torus) :
    ‖Hterm P d x‖ ≤ zeta6 * P.rwTerm d := by
  unfold Hterm
  classical
  split_ifs with h
  · have hw : 0 ≤ P.w d := w_nonneg_of_reduced h
    have hrw : P.rwTerm d = P.w d := by
      unfold PellData.rwTerm
      classical
      rw [if_pos h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, hrw, mul_comm]
    have hF := norm_F_le (pair x (natToInt d))
    exact mul_le_mul_of_nonneg_right hF hw
  · have hz : P.rwTerm d = 0 := by
      unfold PellData.rwTerm
      classical
      rw [if_neg h]
    simp [hz]

lemma summable_Hmajor (P : PellData) :
    Summable (fun d : ℕ × ℕ => zeta6 * P.rwTerm d) :=
  Summable.mul_left zeta6 P.summable_reduced

/-- **Lemma `lem:H`, continuity**: `H` is continuous on `𝕋²`. -/
theorem continuous_H (P : PellData) : Continuous (H P) := by
  refine continuous_tsum (u := fun d => zeta6 * P.rwTerm d)
    (fun d => continuous_Hterm P d) (summable_Hmajor P) (fun d x => norm_Hterm_le P d x)

/-- **Lemma `lem:H`, sup bound**: `|H(x)| ≤ ζ(6) W`. -/
theorem norm_H_le (P : PellData) (x : Torus) : ‖H P x‖ ≤ zeta6 * P.W := by
  unfold H
  have hsum_norm : Summable (fun d : ℕ × ℕ => ‖Hterm P d x‖) := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _)
      (fun d => norm_Hterm_le P d x) (summable_Hmajor P)
  calc
    ‖∑' d : ℕ × ℕ, Hterm P d x‖ ≤ ∑' d : ℕ × ℕ, ‖Hterm P d x‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' d : ℕ × ℕ, zeta6 * P.rwTerm d :=
      hsum_norm.tsum_le_tsum (fun d => norm_Hterm_le P d x) (summable_Hmajor P)
    _ = zeta6 * P.W := by
      unfold PellData.W
      rw [tsum_mul_left]

/-- **Lemma `lem:H`, value at zero**: `H(0) = ζ(6) W`. -/
theorem H_zero (P : PellData) : H P 0 = (zeta6 * P.W : ℂ) := by
  unfold H PellData.W
  have hterm : ∀ d : ℕ × ℕ, Hterm P d 0 = ((zeta6 * P.rwTerm d : ℝ) : ℂ) := by
    intro d
    unfold Hterm
    classical
    split_ifs with h
    · have hw : P.rwTerm d = P.w d := by
        unfold PellData.rwTerm
        classical
        rw [if_pos h]
      rw [hw, show pair (0 : Torus) (natToInt d) = 0 by simp [pair], F_zero]
      push_cast
      ring
    · have hz : P.rwTerm d = 0 := by
        unfold PellData.rwTerm
        classical
        rw [if_neg h]
      simp [hz]
  rw [tsum_congr hterm]
  rw [Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul]
  rw [tsum_mul_left]



/-! ## Haar measure on the dual torus and the integral of `H` -/

/-- Normalised Haar measure on `𝕋 = ℝ/ℤ`. -/
def μT : Measure AddT := AddCircle.haarAddCircle

/-- Product Haar measure on `𝕋² = (ℝ/ℤ)²`. -/
def μT2 : Measure Torus := μT.prod μT

instance : IsProbabilityMeasure μT := by unfold μT; infer_instance
instance : IsProbabilityMeasure μT2 := by unfold μT2; infer_instance

lemma integral_const_prob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : ∫ _x : Torus, c ∂μT2 = c := by
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

lemma integral_const_prob_real (c : ℝ) : ∫ _x : Torus, c ∂μT2 = c := by
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

/-- The integral of a one-dimensional character over the circle. -/
lemma integral_fourier_addT (n : ℤ) :
    ∫ t : AddT, (fourier (T := 1) n t : ℂ) ∂μT = if n = 0 then 1 else 0 := by
  have h := congr_fun (fourierCoeff_fourier (T := 1) (n := n)) 0
  unfold fourierCoeff at h
  have h' : ∫ t : AddT, (fourier (T := 1) n t : ℂ) ∂μT =
      (Pi.single n (1 : ℂ) : ℤ → ℂ) 0 := by
    simpa [μT] using h
  rw [h']
  by_cases hn : n = 0
  · subst n
    simp [Pi.single_apply]
  · have h0 : (0 : ℤ) ≠ n := fun h => hn h.symm
    simp [Pi.single_apply, hn, h0]

lemma norm_torusChar (x : Torus) (n : ℤ × ℤ) : ‖torusChar x n‖ = 1 := by
  unfold torusChar
  exact Circle.norm_coe _

/-- Every nontrivial character has zero integral over `𝕋²`. -/
lemma integral_torusChar_of_ne_zero (n : ℤ × ℤ) (hn : n ≠ 0) :
    ∫ x : Torus, torusChar x n ∂μT2 = 0 := by
  have hfun : (fun x : Torus => torusChar x n) =
      fun x : Torus => (fourier (T := 1) n.1 x.1 : ℂ) *
        (fourier (T := 1) n.2 x.2 : ℂ) := by
    funext x
    exact torusChar_eq_fourier x n
  rw [hfun, μT2, MeasureTheory.integral_prod_mul]
  rw [integral_fourier_addT n.1, integral_fourier_addT n.2]
  rcases n with ⟨n1, n2⟩
  by_cases h1 : n1 = 0
  · have h2 : n2 ≠ 0 := by
      intro h2
      exact hn (Prod.ext h1 h2)
    simp [h1, h2]
  · simp [h1]

lemma continuous_torusChar_right (n : ℤ × ℤ) :
    Continuous (fun x : Torus => torusChar x n) := by
  have hfun : (fun x : Torus => torusChar x n) =
      fun x : Torus => (fourier (T := 1) n.1 x.1 : ℂ) *
        (fourier (T := 1) n.2 x.2 : ℂ) := by
    funext x
    exact torusChar_eq_fourier x n
  rw [hfun]
  fun_prop

/-- The `m`-th summand of `F(⟨x,n⟩)`. -/
def FpairTerm (n : ℤ × ℤ) (m : ℕ) (x : Torus) : ℂ :=
  (fcoef m : ℂ) * torusChar x (smulInt m n)

lemma continuous_FpairTerm (n : ℤ × ℤ) (m : ℕ) : Continuous (FpairTerm n m) := by
  unfold FpairTerm
  exact continuous_const.mul (continuous_torusChar_right (smulInt m n))

lemma norm_FpairTerm (n : ℤ × ℤ) (m : ℕ) (x : Torus) :
    ‖FpairTerm n m x‖ = fcoef m := by
  unfold FpairTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fcoef_nonneg m),
    norm_torusChar, mul_one]

lemma integrable_FpairTerm (n : ℤ × ℤ) (m : ℕ) : Integrable (FpairTerm n m) μT2 := by
  refine Integrable.of_bound (continuous_FpairTerm n m).aestronglyMeasurable (fcoef m) ?_
  exact Filter.Eventually.of_forall (fun x => by rw [norm_FpairTerm])

lemma integral_norm_FpairTerm (n : ℤ × ℤ) (m : ℕ) :
    ∫ x : Torus, ‖FpairTerm n m x‖ ∂μT2 = fcoef m := by
  have hEq : ∀ᵐ x ∂μT2, ‖FpairTerm n m x‖ = fcoef m :=
    Filter.Eventually.of_forall (fun x => norm_FpairTerm n m x)
  rw [MeasureTheory.integral_congr_ae hEq]
  exact integral_const_prob_real (fcoef m)

lemma smulInt_ne_zero {m : ℕ} {n : ℤ × ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smulInt m n ≠ 0 := by
  intro h
  rw [Prod.mk.injEq] at h
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have h1 : n.1 = 0 := by
    have := h.1
    exact (mul_eq_zero.mp this).resolve_left hmz
  have h2 : n.2 = 0 := by
    have := h.2
    exact (mul_eq_zero.mp this).resolve_left hmz
  apply hn
  exact Prod.ext h1 h2

lemma integral_FpairTerm_zero (n : ℤ × ℤ) (hn : n ≠ 0) (m : ℕ) :
    ∫ x : Torus, FpairTerm n m x ∂μT2 = 0 := by
  by_cases hm : m = 0
  · subst m
    have hzero : FpairTerm n 0 = fun _ : Torus => 0 := by
      funext x
      unfold FpairTerm
      simp [fcoef]
    rw [hzero, MeasureTheory.integral_zero]
  · unfold FpairTerm
    rw [MeasureTheory.integral_const_mul,
      integral_torusChar_of_ne_zero (smulInt m n) (smulInt_ne_zero hm hn), mul_zero]

/-- The integral of `F(⟨·,n⟩)` is zero for `n ≠ 0`. -/
lemma integral_F_pair_zero (n : ℤ × ℤ) (hn : n ≠ 0) :
    ∫ x : Torus, F (pair x n) ∂μT2 = 0 := by
  have hfun : (fun x : Torus => F (pair x n)) =
      fun x : Torus => ∑' m : ℕ, FpairTerm n m x := by
    funext x
    exact F_pair_eq x n
  have hint : ∀ m : ℕ, Integrable (FpairTerm n m) μT2 :=
    fun m => integrable_FpairTerm n m
  have hsum_intnorm : Summable (fun m : ℕ => ∫ x : Torus, ‖FpairTerm n m x‖ ∂μT2) := by
    simpa [integral_norm_FpairTerm n] using summable_fcoef
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun m x => FpairTerm n m x) hint hsum_intnorm
  have hleft : (∑' m : ℕ, ∫ x : Torus, FpairTerm n m x ∂μT2) = 0 := by
    simp [integral_FpairTerm_zero n hn]
  rw [hfun]
  have := htsum
  rw [hleft] at this
  exact this.symm

lemma natToInt_ne_zero_of_reduced {P : PellData} {d : ℕ × ℕ} (hd : P.Reduced d) :
    natToInt d ≠ 0 := by
  intro h
  have h2 : d.2 = 0 := by
    have := congrArg Prod.snd h
    simpa [natToInt] using this
  have hpos : 0 < d.2 := lt_of_lt_of_le Nat.zero_lt_one hd.2.1
  omega

/-- The integral of each summand of `H` is zero. -/
lemma integral_Hterm_zero (P : PellData) (d : ℕ × ℕ) :
    ∫ x : Torus, Hterm P d x ∂μT2 = 0 := by
  classical
  unfold Hterm
  split_ifs with hd
  · rw [MeasureTheory.integral_const_mul,
      integral_F_pair_zero (natToInt d) (natToInt_ne_zero_of_reduced hd), mul_zero]
  · rw [MeasureTheory.integral_zero]

lemma integral_norm_Hterm_le (P : PellData) (d : ℕ × ℕ) :
    ∫ x : Torus, ‖Hterm P d x‖ ∂μT2 ≤ zeta6 * P.rwTerm d := by
  have hint_fun : Integrable (Hterm P d) μT2 := by
    refine Integrable.of_bound (continuous_Hterm P d).aestronglyMeasurable
      (zeta6 * P.rwTerm d) ?_
    exact Filter.Eventually.of_forall (fun x => norm_Hterm_le P d x)
  have hint_norm : Integrable (fun x : Torus => ‖Hterm P d x‖) μT2 := hint_fun.norm
  have hint_const : Integrable (fun _ : Torus => zeta6 * P.rwTerm d) μT2 :=
    integrable_const _
  have hmono := MeasureTheory.integral_mono hint_norm hint_const
    (fun x => norm_Hterm_le P d x)
  simpa [integral_const_prob_real] using hmono

/-- **Lemma `lem:H`, zero mean**: `∫_{𝕋²} H = 0`. -/
theorem integral_H_zero (P : PellData) :
    ∫ x : Torus, H P x ∂μT2 = 0 := by
  have hint : ∀ d : ℕ × ℕ, Integrable (Hterm P d) μT2 := by
    intro d
    refine Integrable.of_bound (continuous_Hterm P d).aestronglyMeasurable
      (zeta6 * P.rwTerm d) ?_
    exact Filter.Eventually.of_forall (fun x => norm_Hterm_le P d x)
  have hsum_intnorm : Summable
      (fun d : ℕ × ℕ => ∫ x : Torus, ‖Hterm P d x‖ ∂μT2) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg (fun x => norm_nonneg _))
      (fun d => integral_norm_Hterm_le P d) (summable_Hmajor P)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun d x => Hterm P d x) hint hsum_intnorm
  have hleft : (∑' d : ℕ × ℕ, ∫ x : Torus, Hterm P d x ∂μT2) = 0 := by
    simp [integral_Hterm_zero P]
  have := htsum
  rw [hleft] at this
  exact this.symm


/-! ## Ladder sums with a character; Lemma `lem:dual` -/

/-- `g_O^χ(k) = ∑_{m≥1} m^{-6} [χ(mM^k d_O) + χ(mσM^k d_O)]`. -/
def gChi (P : PellData) (χ : ℤ × ℤ → ℂ) (d : ℕ × ℕ) (k : ℕ) : ℂ :=
  ∑' m : ℕ, (fcoef m : ℂ) *
    (χ (smulInt m ((Mmul P)^[k] (natToInt d))) +
      χ (smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))))

lemma summable_FpairTerm (n : ℤ × ℤ) (x : Torus) :
    Summable (fun m : ℕ => FpairTerm n m x) := by
  have hnorm : Summable (fun m : ℕ => ‖FpairTerm n m x‖) := by
    have hEq : (fun m : ℕ => ‖FpairTerm n m x‖) = fcoef := by
      funext m
      exact norm_FpairTerm n m x
    rw [hEq]
    exact summable_fcoef
  exact Summable.of_norm hnorm

/-- For the character `χ_θ`, `g_O^{χ_θ}(k)` is the sum of the two `F` values
at `U^k θ` and `U^k σθ`. -/
lemma gChi_torusChar_eq (P : PellData) (θ : Torus) (d : ℕ × ℕ) (k : ℕ) :
    gChi P (torusChar θ) d k =
      F (pair ((U P)^[k] θ) (natToInt d)) +
        F (pair ((U P)^[k] (sigT θ)) (natToInt d)) := by
  set v : ℤ × ℤ := (Mmul P)^[k] (natToInt d)
  set w : ℤ × ℤ := sigInt v
  have h1 : Summable (fun m : ℕ => FpairTerm v m θ) := summable_FpairTerm v θ
  have h2 : Summable (fun m : ℕ => FpairTerm w m θ) := summable_FpairTerm w θ
  have hsplit : gChi P (torusChar θ) d k =
      ∑' m : ℕ, (FpairTerm v m θ + FpairTerm w m θ) := by
    unfold gChi FpairTerm
    refine tsum_congr (fun m => ?_)
    ring
  rw [hsplit, Summable.tsum_add h1 h2]
  have hv : (∑' m : ℕ, FpairTerm v m θ) = F (pair θ v) :=
    (F_pair_eq θ v).symm
  have hw : (∑' m : ℕ, FpairTerm w m θ) = F (pair θ w) :=
    (F_pair_eq θ w).symm
  rw [hv, hw]
  have hpair1 : pair θ ((Mmul P)^[k] (natToInt d)) =
      pair ((U P)^[k] θ) (natToInt d) := (pair_U_iter P k θ (natToInt d)).symm
  have hpair2 : pair θ (sigInt ((Mmul P)^[k] (natToInt d))) =
      pair ((U P)^[k] (sigT θ)) (natToInt d) :=
    (pair_U_iter_sigT P k θ (natToInt d)).symm
  rw [hpair1, hpair2]

lemma summable_Hterm_fixed (P : PellData) (x : Torus) :
    Summable (fun d : ℕ × ℕ => Hterm P d x) := by
  have hnorm : Summable (fun d : ℕ × ℕ => ‖Hterm P d x‖) := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _)
      (fun d => norm_Hterm_le P d x) (summable_Hmajor P)
  exact Summable.of_norm hnorm

/-- The weighted orbit sum on the left of Lemma `lem:dual`. -/
def dualLHS (P : PellData) (θ : Torus) (k : ℕ) : ℂ :=
  ∑' d : ℕ × ℕ,
    if P.Reduced d then (P.w d : ℂ) * gChi P (torusChar θ) d k else 0

lemma dualLHS_summand_eq (P : PellData) (θ : Torus) (d : ℕ × ℕ) (k : ℕ) :
    (if P.Reduced d then (P.w d : ℂ) * gChi P (torusChar θ) d k else 0) =
      Hterm P d ((U P)^[k] θ) + Hterm P d ((U P)^[k] (sigT θ)) := by
  classical
  by_cases hd : P.Reduced d
  · rw [if_pos hd]
    unfold Hterm
    rw [if_pos hd, if_pos hd, ← mul_add]
    congr 1
    rw [gChi_torusChar_eq P θ d k]
  · rw [if_neg hd]
    unfold Hterm
    rw [if_neg hd, if_neg hd]
    simp

/-- **Lemma `lem:dual`** (dual-torus identity): for every `θ ∈ 𝕋²` and
`k ≥ 0`, `∑_O w_O g_O^{χ_θ}(k) = H(U^k θ) + H(U^k σθ)`. -/
theorem dual_identity (P : PellData) (θ : Torus) (k : ℕ) :
    dualLHS P θ k = H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ)) := by
  unfold dualLHS H
  rw [tsum_congr (fun d => dualLHS_summand_eq P θ d k)]
  exact Summable.tsum_add (summable_Hterm_fixed P _) (summable_Hterm_fixed P _)

/-! ## Real twists, the reduction `Σ_ε`, and Corollary `cor:dual` -/

/-- The rapidity scale `Δ = log ε_r` is positive. -/
lemma Delta_pos (P : PellData) : 0 < P.Delta := by
  unfold PellData.Delta
  apply Real.log_pos
  have hu1 : (1 : ℝ) ≤ (P.u : ℝ) := by exact_mod_cast P.u_pos
  have hv1 : (1 : ℝ) ≤ (P.v : ℝ) := by exact_mod_cast P.v_pos
  have hr1 : 1 < P.r := P.one_lt_r
  nlinarith [mul_pos (P.v_real_pos) (P.r_pos)]

/-- The `m`-th summand of `g_O^ε(k)`. -/
def gTerm (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k m : ℕ) : ℝ :=
  fcoef m *
    (ε (smulInt m ((Mmul P)^[k] (natToInt d))) +
      ε (smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))))

/-- Real `g_O^ε(k)` for a real twist `ε`. -/
def gReal (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, gTerm P ε d k m

/-- Running mean `c_O(K) = K^{-1} ∑_{k<K} g_O^ε(k)`. -/
def cReal (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, gReal P ε d k

/-- The reduction `Σ_ε(K) = Δ^{-1} ∑_O w_O c_O(K)`. -/
def Sigma (P : PellData) (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  (P.Delta)⁻¹ * ∑' d : ℕ × ℕ,
    if P.Reduced d then P.w d * cReal P ε d K else 0

/-- The real additive character twist `ε_θ = Re χ_θ`. -/
def varepsilonTorus (θ : Torus) : ℤ × ℤ → ℝ :=
  fun n => (torusChar θ n).re

/-- The Birkhoff average `B_K(θ)` of Corollary `cor:dual`. -/
def B (P : PellData) (K : ℕ) (θ : Torus) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    (H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))).re

lemma gReal_torusChar_eq_re (P : PellData) (θ : Torus) (d : ℕ × ℕ) (k : ℕ) :
    gReal P (varepsilonTorus θ) d k = (gChi P (torusChar θ) d k).re := by
  unfold gReal gChi gTerm varepsilonTorus
  have hsum : Summable (fun m : ℕ => FpairTerm
      ((Mmul P)^[k] (natToInt d)) m θ) :=
    summable_FpairTerm _ θ
  have hsum2 : Summable (fun m : ℕ => FpairTerm
      (sigInt ((Mmul P)^[k] (natToInt d))) m θ) :=
    summable_FpairTerm _ θ
  have hcsum : Summable (fun m : ℕ =>
      (fcoef m : ℂ) *
        (torusChar θ (smulInt m ((Mmul P)^[k] (natToInt d))) +
         torusChar θ (smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))))) := by
    have h := hsum.add hsum2
    convert h using 1
    funext m
    unfold FpairTerm
    ring
  rw [Complex.re_tsum hcsum]
  refine tsum_congr (fun m => ?_)
  simp [Complex.mul_re, Complex.add_re]

lemma summable_gReal (P : PellData) {ε : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hε : ∀ n, |ε n| ≤ M) (d : ℕ × ℕ) (k : ℕ) :
    Summable (gTerm P ε d k) := by
  have hbound : Summable (fun m : ℕ => 2 * M * fcoef m) :=
    Summable.mul_left (2 * M) summable_fcoef
  refine Summable.of_norm_bounded hbound (fun m => ?_)
  unfold gTerm
  set A : ℤ × ℤ := smulInt m ((Mmul P)^[k] (natToInt d))
  set B : ℤ × ℤ := smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))
  have hA : |ε A| ≤ M := hε A
  have hB : |ε B| ≤ M := hε B
  have hf : 0 ≤ fcoef m := fcoef_nonneg m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  have hA0 : 0 ≤ M := le_trans (abs_nonneg (ε A)) hA
  have habs : |ε A + ε B| ≤ 2 * M := by
    calc |ε A + ε B| ≤ |ε A| + |ε B| := abs_add_le _ _
      _ ≤ M + M := add_le_add hA hB
      _ = 2 * M := by ring
  calc
    fcoef m * |ε A + ε B| ≤ fcoef m * (2 * M) :=
      mul_le_mul_of_nonneg_left habs hf
    _ = 2 * M * fcoef m := by ring

lemma abs_gReal_le (P : PellData) {ε : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hε : ∀ n, |ε n| ≤ M) (d : ℕ × ℕ) (k : ℕ) :
    |gReal P ε d k| ≤ 2 * zeta6 * M := by
  unfold gReal
  have hsum := summable_gReal P hM hε d k
  have hterm_abs : ∀ m : ℕ, ‖gTerm P ε d k m‖ ≤ 2 * M * fcoef m := by
    intro m
    unfold gTerm
    set A : ℤ × ℤ := smulInt m ((Mmul P)^[k] (natToInt d))
    set B : ℤ × ℤ := smulInt m (sigInt ((Mmul P)^[k] (natToInt d)))
    have h1 : |ε A| ≤ M := hε A
    have h2 : |ε B| ≤ M := hε B
    have hf : 0 ≤ fcoef m := fcoef_nonneg m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
    have hA0 : 0 ≤ M := le_trans (abs_nonneg (ε A)) h1
    have habs : |ε A + ε B| ≤ 2 * M := by
      calc |ε A + ε B| ≤ |ε A| + |ε B| := abs_add_le _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    calc
      fcoef m * |ε A + ε B| ≤ fcoef m * (2 * M) :=
        mul_le_mul_of_nonneg_left habs hf
      _ = 2 * M * fcoef m := by ring
  have hsum_norm : Summable (fun m : ℕ => ‖gTerm P ε d k m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_abs
      (Summable.mul_left (2 * M) summable_fcoef)
  have hnorm := norm_tsum_le_tsum_norm hsum_norm
  have hreal : ‖∑' m : ℕ, gTerm P ε d k m‖ = |gReal P ε d k| := by
    unfold gReal
    rw [Real.norm_eq_abs]
  rw [hreal] at hnorm
  calc
    |gReal P ε d k| ≤ ∑' m : ℕ, ‖gTerm P ε d k m‖ := hnorm
    _ ≤ ∑' m : ℕ, 2 * M * fcoef m :=
      hsum_norm.tsum_le_tsum hterm_abs (Summable.mul_left (2 * M) summable_fcoef)
    _ = 2 * zeta6 * M := by
      rw [tsum_mul_left]
      unfold zeta6
      ring

lemma abs_cReal_le (P : PellData) {ε : ℤ × ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hε : ∀ n, |ε n| ≤ M) (d : ℕ × ℕ) (K : ℕ) :
    |cReal P ε d K| ≤ 2 * zeta6 * M := by
  unfold cReal
  by_cases hK : K = 0
  · subst K
    simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) zeta6_pos.le) hM
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    rw [abs_mul, abs_inv, abs_of_pos hKpos]
    have hsum_abs : |∑ k ∈ Finset.range K, gReal P ε d k| ≤ (K : ℝ) * (2 * zeta6 * M) := by
      calc |∑ k ∈ Finset.range K, gReal P ε d k|
          ≤ ∑ k ∈ Finset.range K, |gReal P ε d k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range K, (2 * zeta6 * M) :=
            Finset.sum_le_sum (fun k _ => abs_gReal_le P hM hε d k)
        _ = (K : ℝ) * (2 * zeta6 * M) := by simp
    have hnonneg : 0 ≤ 2 * zeta6 * M := mul_nonneg (mul_nonneg (by norm_num) zeta6_pos.le) hM
    calc (K : ℝ)⁻¹ * |∑ k ∈ Finset.range K, gReal P ε d k|
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * zeta6 * M)) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hKpos.le)
      _ = 2 * zeta6 * M := by field_simp [hKpos.ne']


/-! ### Applying Lemma `lem:dual` to obtain Corollary `cor:dual` -/

lemma abs_varepsilonTorus_le_one (θ : Torus) (n : ℤ × ℤ) :
    |varepsilonTorus θ n| ≤ 1 := by
  unfold varepsilonTorus
  have h := Complex.abs_re_le_norm (torusChar θ n)
  simpa [norm_torusChar] using h

lemma summable_dualLHS_summand (P : PellData) (θ : Torus) (k : ℕ) :
    Summable (fun d : ℕ × ℕ =>
      if P.Reduced d then (P.w d : ℂ) * gChi P (torusChar θ) d k else 0) := by
  have hbound : Summable (fun d : ℕ × ℕ => 2 * zeta6 * P.rwTerm d) :=
    Summable.mul_left (2 * zeta6) P.summable_reduced
  refine Summable.of_norm_bounded hbound (fun d => ?_)
  split_ifs with hd
  · have hw : 0 ≤ P.w d := w_nonneg_of_reduced hd
    have hrw : P.rwTerm d = P.w d := by
      unfold PellData.rwTerm
      rw [if_pos hd]
    have hg : ‖gChi P (torusChar θ) d k‖ ≤ 2 * zeta6 := by
      rw [gChi_torusChar_eq P θ d k]
      have h1 := norm_F_le (pair ((U P)^[k] θ) (natToInt d))
      have h2 := norm_F_le (pair ((U P)^[k] (sigT θ)) (natToInt d))
      calc
        ‖F (pair ((U P)^[k] θ) (natToInt d)) +
            F (pair ((U P)^[k] (sigT θ)) (natToInt d))‖
            ≤ ‖F (pair ((U P)^[k] θ) (natToInt d))‖ +
              ‖F (pair ((U P)^[k] (sigT θ)) (natToInt d))‖ := norm_add_le _ _
        _ ≤ zeta6 + zeta6 := add_le_add h1 h2
        _ = 2 * zeta6 := by ring
    rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    calc
      P.w d * ‖gChi P (torusChar θ) d k‖ ≤ P.w d * (2 * zeta6) :=
        mul_le_mul_of_nonneg_left hg hw
      _ = 2 * zeta6 * P.w d := by ring
  · unfold PellData.rwTerm
    rw [if_neg hd]
    simp

lemma summable_reduced_mul_gReal_torus (P : PellData) (θ : Torus) (k : ℕ) :
    Summable (fun d : ℕ × ℕ =>
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) := by
  have hbound : Summable (fun d : ℕ × ℕ => 2 * zeta6 * P.rwTerm d) :=
    Summable.mul_left (2 * zeta6) P.summable_reduced
  refine Summable.of_norm_bounded hbound (fun d => ?_)
  split_ifs with hd
  · have hw : 0 ≤ P.w d := w_nonneg_of_reduced hd
    have hrw : P.rwTerm d = P.w d := by
      unfold PellData.rwTerm
      rw [if_pos hd]
    have hg : |gReal P (varepsilonTorus θ) d k| ≤ 2 * zeta6 := by
      have h := abs_gReal_le P (ε := varepsilonTorus θ) (M := 1) (by norm_num)
        (abs_varepsilonTorus_le_one θ) d k
      simpa using h
    rw [hrw, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      P.w d * |gReal P (varepsilonTorus θ) d k| ≤ P.w d * (2 * zeta6) :=
        mul_le_mul_of_nonneg_left hg hw
      _ = 2 * zeta6 * P.w d := by ring
  · unfold PellData.rwTerm
    rw [if_neg hd]
    simp

lemma tsum_reduced_gReal_eq_re_dualLHS (P : PellData) (θ : Torus) (k : ℕ) :
    (∑' d : ℕ × ℕ,
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) =
      (dualLHS P θ k).re := by
  have hsumc := summable_dualLHS_summand P θ k
  unfold dualLHS
  rw [Complex.re_tsum hsumc]
  refine tsum_congr (fun d => ?_)
  split_ifs with hd
  · rw [gReal_torusChar_eq_re P θ d k, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · simp

/-- The weighted character sum at level `k` is the real part of the dual identity. -/
lemma weighted_gReal_torus_eq (P : PellData) (θ : Torus) (k : ℕ) :
    (∑' d : ℕ × ℕ,
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) =
      (H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))).re := by
  rw [tsum_reduced_gReal_eq_re_dualLHS, dual_identity]

/-- **Corollary `cor:dual`, displayed identity**: for every `K` and `θ`,
`Σ_{ε_θ}(K) = Δ^{-1} B_K(θ)`. -/
theorem Sigma_varepsilonTorus_eq (P : PellData) (θ : Torus) (K : ℕ) :
    Sigma P (varepsilonTorus θ) K = (P.Delta)⁻¹ * B P K θ := by
  unfold Sigma B
  congr 1
  -- Rewrite `c_O(K)` and pull the finite `k`-sum out of the orbit sum.
  have hterm : ∀ d : ℕ × ℕ,
      (if P.Reduced d then P.w d * cReal P (varepsilonTorus θ) d K else 0) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) := by
    intro d
    split_ifs with hd
    · unfold cReal
      rw [← mul_assoc, mul_comm (P.w d) ((K : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    · simp
  rw [tsum_congr hterm]
  rw [tsum_mul_left]
  have hsumm : ∀ k ∈ Finset.range K, Summable (fun d : ℕ × ℕ =>
      if P.Reduced d then P.w d * gReal P (varepsilonTorus θ) d k else 0) :=
    fun k _ => summable_reduced_mul_gReal_torus P θ k
  rw [Summable.tsum_finsetSum hsumm]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact weighted_gReal_torus_eq P θ k


/-! ## The inverse of `U` and periodicity at rational points -/

/-- The inverse matrix action `U^{-1} = [[u,-v],[-Dv,u]]` on `𝕋²`. -/
def Uinv (P : PellData) (x : Torus) : Torus :=
  (P.u • x.1 + (-P.v) • x.2, (-((P.D : ℤ) * P.v)) • x.1 + P.u • x.2)

lemma U_Uinv (P : PellData) (x : Torus) : U P (Uinv P x) = x := by
  apply Prod.ext
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (P.u * P.u) • x.1 + (P.u * -P.v) • x.2 +
          ((P.v * -(↑P.D * P.v)) • x.1 + (P.v * P.u) • x.2)
          = ((P.u * P.u) • x.1 + (P.v * -(↑P.D * P.v)) • x.1) +
              ((P.u * -P.v) • x.2 + (P.v * P.u) • x.2) := by abel
      _ = ((P.u * P.u + P.v * -(↑P.D * P.v)) • x.1) +
              ((P.u * -P.v + P.v * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.1 := by
        have h1 : P.u * P.u + P.v * -(↑P.D * P.v) = 1 := by nlinarith [P.norm]
        have h2 : P.u * -P.v + P.v * P.u = 0 := by ring
        rw [h1, h2]
        simp
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (↑P.D * P.v * P.u) • x.1 + (↑P.D * P.v * -P.v) • x.2 +
          ((P.u * -(↑P.D * P.v)) • x.1 + (P.u * P.u) • x.2)
          = ((↑P.D * P.v * P.u) • x.1 + (P.u * -(↑P.D * P.v)) • x.1) +
              ((↑P.D * P.v * -P.v) • x.2 + (P.u * P.u) • x.2) := by abel
      _ = ((↑P.D * P.v * P.u + P.u * -(↑P.D * P.v)) • x.1) +
              ((↑P.D * P.v * -P.v + P.u * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.2 := by
        have h1 : ↑P.D * P.v * P.u + P.u * -(↑P.D * P.v) = 0 := by ring
        have h2 : ↑P.D * P.v * -P.v + P.u * P.u = 1 := by nlinarith [P.norm]
        rw [h1, h2]
        simp

lemma Uinv_U (P : PellData) (x : Torus) : Uinv P (U P x) = x := by
  apply Prod.ext
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (P.u * P.u) • x.1 + (P.u * P.v) • x.2 +
          ((-P.v * (↑P.D * P.v)) • x.1 + ((-P.v) * P.u) • x.2)
          = ((P.u * P.u) • x.1 + ((-P.v) * (↑P.D * P.v)) • x.1) +
              ((P.u * P.v) • x.2 + ((-P.v) * P.u) • x.2) := by abel
      _ = ((P.u * P.u + (-P.v) * (↑P.D * P.v)) • x.1) +
              ((P.u * P.v + (-P.v) * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.1 := by
        have h1 : P.u * P.u + (-P.v) * (↑P.D * P.v) = 1 := by nlinarith [P.norm]
        have h2 : P.u * P.v + (-P.v) * P.u = 0 := by ring
        rw [h1, h2]
        simp
  · simp only [U, Uinv, smul_add, ← mul_smul]
    calc
      (-(↑P.D * P.v) * P.u) • x.1 + (-(↑P.D * P.v) * P.v) • x.2 +
          ((P.u * (↑P.D * P.v)) • x.1 + (P.u * P.u) • x.2)
          = ((-(↑P.D * P.v) * P.u) • x.1 + (P.u * (↑P.D * P.v)) • x.1) +
              ((-(↑P.D * P.v) * P.v) • x.2 + (P.u * P.u) • x.2) := by abel
      _ = ((-(↑P.D * P.v) * P.u + P.u * (↑P.D * P.v)) • x.1) +
              ((-(↑P.D * P.v) * P.v + P.u * P.u) • x.2) := by rw [← add_smul, ← add_smul]
      _ = x.2 := by
        have h1 : -(↑P.D * P.v) * P.u + P.u * (↑P.D * P.v) = 0 := by ring
        have h2 : -(↑P.D * P.v) * P.v + P.u * P.u = 1 := by nlinarith [P.norm]
        rw [h1, h2]
        simp

lemma U_injective (P : PellData) : Function.Injective (U P) := by
  intro x y hxy
  calc
    x = Uinv P (U P x) := (Uinv_U P x).symm
    _ = Uinv P (U P y) := by rw [hxy]
    _ = y := Uinv_U P y

lemma Uinv_iter_U_iter (P : PellData) (k : ℕ) (x : Torus) :
    (Uinv P)^[k] ((U P)^[k] x) = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      calc
        (Uinv P)^[k.succ] ((U P)^[k.succ] x)
            = (Uinv P)^[k] (Uinv P (U P ((U P)^[k] x))) := by
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
        _ = (Uinv P)^[k] ((U P)^[k] x) := by
              rw [Uinv_U]
        _ = x := ih x

lemma U_iter_injective (P : PellData) (k : ℕ) : Function.Injective ((U P)^[k]) := by
  intro x y hxy
  calc
    x = (Uinv P)^[k] ((U P)^[k] x) := (Uinv_iter_U_iter P k x).symm
    _ = (Uinv P)^[k] ((U P)^[k] y) := by rw [hxy]
    _ = y := Uinv_iter_U_iter P k y


/-! ### Torsion-preservation and periodicity of rational points under `U` -/

/-- The two-dimensional torsion set `{x ∈ 𝕋² : q x = 0}`. -/
def torsionTorus (q : ℕ) : Set Torus :=
  {x | q • x.1 = 0 ∧ q • x.2 = 0}

lemma finite_torsionTorus {q : ℕ} (hq : 0 < q) : (torsionTorus q).Finite := by
  have h1 : {u : AddT | q • u = 0}.Finite :=
    AddCircle.finite_torsion (p := (1 : ℝ)) hq
  have hprod : ({u : AddT | q • u = 0} ×ˢ {u : AddT | q • u = 0}).Finite :=
    h1.prod h1
  have hEq : torsionTorus q = {u : AddT | q • u = 0} ×ˢ {u : AddT | q • u = 0} := by
    ext x
    simp [torsionTorus, Set.mem_prod]
  rwa [hEq]

lemma U_torsion_coords (P : PellData) {q : ℕ} {x : Torus}
    (h1 : q • x.1 = 0) (h2 : q • x.2 = 0) :
    q • (U P x).1 = 0 ∧ q • (U P x).2 = 0 := by
  have h1z : (q : ℤ) • x.1 = 0 := by rwa [natCast_zsmul]
  have h2z : (q : ℤ) • x.2 = 0 := by rwa [natCast_zsmul]
  constructor
  · rw [← natCast_zsmul]
    unfold U
    calc
      (q : ℤ) • (P.u • x.1 + P.v • x.2)
          = P.u • ((q : ℤ) • x.1) + P.v • ((q : ℤ) • x.2) := by
            rw [smul_add]
            congr 1
            · rw [← mul_smul, mul_comm (q : ℤ) P.u, mul_smul]
            · rw [← mul_smul, mul_comm (q : ℤ) P.v, mul_smul]
      _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]
  · rw [← natCast_zsmul]
    unfold U
    calc
      (q : ℤ) • (((P.D : ℤ) * P.v) • x.1 + P.u • x.2)
          = ((P.D : ℤ) * P.v) • ((q : ℤ) • x.1) + P.u • ((q : ℤ) • x.2) := by
            rw [smul_add]
            congr 1
            · rw [← mul_smul, mul_comm (q : ℤ) (((P.D : ℤ) * P.v)), mul_smul]
            · rw [← mul_smul, mul_comm (q : ℤ) P.u, mul_smul]
      _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]

lemma U_iter_torsion_coords (P : PellData) (k : ℕ) {q : ℕ} {x : Torus}
    (h1 : q • x.1 = 0) (h2 : q • x.2 = 0) :
    q • ((U P)^[k] x).1 = 0 ∧ q • ((U P)^[k] x).2 = 0 := by
  induction k with
  | zero => simpa using And.intro h1 h2
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact U_torsion_coords P ih.1 ih.2

lemma iterate_fixed_mul {α : Type*} {f : α → α} {x : α} {m n : ℕ}
    (h : f^[m] x = x) : f^[m * n] x = x := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed h n

/-- A torsion point of `𝕋²` is periodic under `U` with a positive period. -/
lemma period_of_torsion (P : PellData) {x : Torus} {q : ℕ} (hq : 0 < q)
    (h1 : q • x.1 = 0) (h2 : q • x.2 = 0) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] x = x := by
  classical
  let seq : ℕ → {y : Torus // y ∈ torsionTorus q} :=
    fun k => ⟨(U P)^[k] x, U_iter_torsion_coords P k h1 h2⟩
  haveI : Finite {y : Torus // y ∈ torsionTorus q} :=
    (finite_torsionTorus hq).to_subtype
  obtain ⟨i, j, hij, hseq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have heq : (U P)^[i] x = (U P)^[j] x := congrArg Subtype.val hseq
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · let d := j - i
    have hdpos : 1 ≤ d := by omega
    have hj_eq : j = i + d := by omega
    have hfix : (U P)^[d] x = x := by
      apply U_iter_injective P i
      calc
        (U P)^[i] ((U P)^[d] x) = (U P)^[i + d] x :=
          (Function.iterate_add_apply (U P) i d x).symm
        _ = (U P)^[j] x := by rw [← hj_eq]
        _ = (U P)^[i] x := heq.symm
    exact ⟨d, hdpos, hfix⟩
  · let d := i - j
    have hdpos : 1 ≤ d := by omega
    have hi_eq : i = j + d := by omega
    have hfix : (U P)^[d] x = x := by
      apply U_iter_injective P j
      calc
        (U P)^[j] ((U P)^[d] x) = (U P)^[j + d] x :=
          (Function.iterate_add_apply (U P) j d x).symm
        _ = (U P)^[i] x := by rw [← hi_eq]
        _ = (U P)^[j] x := heq
    exact ⟨d, hdpos, hfix⟩

/-- Rational points of `𝕋² = (ℝ/ℤ)²`: both coordinates have finite additive order. -/
def IsRationalTorus (x : Torus) : Prop :=
  IsOfFinAddOrder x.1 ∧ IsOfFinAddOrder x.2

lemma IsRationalTorus.neg_second {x : Torus} (hx : IsRationalTorus x) :
    IsOfFinAddOrder (-x.2) := by
  exact IsOfFinAddOrder.neg hx.2

lemma exists_period_of_rational (P : PellData) {x : Torus}
    (hx : IsRationalTorus x) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] x = x := by
  let q1 := addOrderOf x.1
  let q2 := addOrderOf x.2
  have hq1pos : 0 < q1 := hx.1.addOrderOf_pos
  have hq2pos : 0 < q2 := hx.2.addOrderOf_pos
  let q := q1 * q2
  have hqpos : 0 < q := Nat.mul_pos hq1pos hq2pos
  have hq1zero : q • x.1 = 0 := by
    dsimp [q]
    rw [mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hq2zero : q • x.2 = 0 := by
    dsimp [q]
    rw [mul_comm q1 q2, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  exact period_of_torsion P hqpos hq1zero hq2zero

/-- Rational points have a common positive period for `θ` and `σθ`. -/
lemma exists_common_period_of_rational (P : PellData) {θ : Torus}
    (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ := by
  obtain ⟨h1, hh1, hper1⟩ := exists_period_of_rational P hθ
  have hσθ : IsRationalTorus (sigT θ) := by
    refine ⟨hθ.1, ?_⟩
    simpa [sigT] using hθ.2.neg
  obtain ⟨h2, hh2, hper2⟩ := exists_period_of_rational P hσθ
  refine ⟨h1 * h2, Nat.mul_pos hh1 hh2, ?_, ?_⟩
  · exact iterate_fixed_mul (m := h1) (n := h2) hper1
  · rw [Nat.mul_comm h1 h2]
    exact iterate_fixed_mul (m := h2) (n := h1) hper2


/-! ## Cesàro averages of periodic real sequences -/

lemma periodic_shift_mul {f : ℕ → ℝ} {h : ℕ} (hper : ∀ k, f (k + h) = f k) :
    ∀ q k : ℕ, f (k + h * q) = f k := by
  intro q
  induction q with
  | zero => intro k; simp
  | succ q ih =>
      intro k
      have hstep : k + h * (q + 1) = (k + h * q) + h := by ring
      rw [hstep, hper, ih]

lemma sum_range_periodic_mul {f : ℕ → ℝ} {h : ℕ}
    (hper : ∀ k, f (k + h) = f k) (q : ℕ) :
    (∑ k ∈ Finset.range (h * q), f k) = (q : ℝ) * ∑ j ∈ Finset.range h, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hq : h * (q + 1) = h * q + h := by ring
      rw [hq, Finset.sum_range_add, ih]
      have hshift : (∑ x ∈ Finset.range h, f (h * q + x)) =
          ∑ j ∈ Finset.range h, f j := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Nat.add_comm (h * q) x]
        exact periodic_shift_mul hper q x
      rw [hshift, Nat.cast_add, Nat.cast_one]
      ring

/-- The Cesàro average of an `h`-periodic sequence converges to its period mean. -/
lemma tendsto_periodic_average {f : ℕ → ℝ} {h : ℕ} (hh : 0 < h)
    (hper : ∀ k, f (k + h) = f k) :
    Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k) atTop
      (𝓝 ((h : ℝ)⁻¹ * ∑ j ∈ Finset.range h, f j)) := by
  classical
  set S : ℝ := ∑ j ∈ Finset.range h, f j
  set A : ℝ := ∑ j ∈ Finset.range h, |f j|
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hKpos_event : ∀ᶠ K : ℕ in atTop, (0 : ℕ) < K :=
    Filter.eventually_gt_atTop 0
  -- The eventual formula `(K/h)/K = h⁻¹ (1 - (K%h)/K)`.
  have hq_eq : ∀ᶠ K : ℕ in atTop,
      (((K / h : ℕ) : ℝ) / (K : ℝ)) =
        (h : ℝ)⁻¹ * (1 - (((K % h : ℕ) : ℝ) / (K : ℝ))) := by
    filter_upwards [hKpos_event] with K hK
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hK)
    have hhne : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hh)
    have hmod := Nat.div_add_mod K h
    have hcast : (h : ℝ) * (((K / h : ℕ) : ℝ)) + (((K % h : ℕ) : ℝ)) = (K : ℝ) := by
      exact_mod_cast hmod
    field_simp [hKne, hhne]
    linarith [hcast]
  -- `(K % h)/K → 0`.
  have hmod_le : ∀ K : ℕ, (((K % h : ℕ) : ℝ)) ≤ (h : ℝ) := by
    intro K
    exact_mod_cast (le_of_lt (Nat.mod_lt K hh))
  have hbound_ratio : Tendsto (fun K : ℕ => (h : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (h : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h
  have hratio_zero : Tendsto (fun K : ℕ => (((K % h : ℕ) : ℝ) / (K : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ))
      (h := fun K : ℕ => (h : ℝ) / (K : ℝ)) tendsto_const_nhds hbound_ratio ?_ ?_
    · exact Filter.Eventually.of_forall (fun K => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · filter_upwards [hKpos_event] with K hK
      exact div_le_div_of_nonneg_right (hmod_le K) (Nat.cast_nonneg K)
  -- Hence `(K/h)/K → 1/h`.
  have hqlim : Tendsto (fun K : ℕ => (((K / h : ℕ) : ℝ) / (K : ℝ))) atTop
      (𝓝 ((h : ℝ)⁻¹)) := by
    have hlim : Tendsto (fun K : ℕ =>
        (h : ℝ)⁻¹ * (1 - (((K % h : ℕ) : ℝ) / (K : ℝ)))) atTop
        (𝓝 ((h : ℝ)⁻¹ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hratio_zero)
    have hlim' : Tendsto (fun K : ℕ =>
        (h : ℝ)⁻¹ * (1 - (((K % h : ℕ) : ℝ) / (K : ℝ)))) atTop (𝓝 ((h : ℝ)⁻¹)) := by
      simpa using hlim
    have hqeq_symm : (fun K : ℕ => (h : ℝ)⁻¹ *
        (1 - (((K % h : ℕ) : ℝ) / (K : ℝ)))) =ᶠ[atTop]
        (fun K : ℕ => (((K / h : ℕ) : ℝ) / (K : ℝ))) := by
      filter_upwards [hq_eq] with K hK
      exact hK.symm
    exact Filter.Tendsto.congr' hqeq_symm hlim'
  -- The boundary remainder is bounded and divided by `K`.
  let part : ℕ → ℝ := fun K =>
    ∑ t ∈ Finset.range (K % h), f (h * (K / h) + t)
  have hpart_eq : ∀ K, part K = ∑ t ∈ Finset.range (K % h), f t := by
    intro K
    dsimp [part]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Nat.add_comm (h * (K / h)) t]
    exact periodic_shift_mul hper (K / h) t
  have hpart_bound : ∀ K : ℕ, |part K| ≤ A := by
    intro K
    rw [hpart_eq K]
    calc
      |∑ t ∈ Finset.range (K % h), f t|
          ≤ ∑ t ∈ Finset.range (K % h), |f t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (le_of_lt (Nat.mod_lt K hh))
        · intro t _ _
          exact abs_nonneg _
  have hpart_zero : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * part K) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hboundK : Tendsto (fun K : ℕ => A / (K : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := A)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ))
      (h := fun K : ℕ => A / (K : ℝ)) tendsto_const_nhds hboundK ?_ ?_
    · exact Filter.Eventually.of_forall (fun K => abs_nonneg _)
    · filter_upwards [hKpos_event] with K hK
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      change |(K : ℝ)⁻¹ * part K| ≤ A / (K : ℝ)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hKposR.le)]
      calc
        (K : ℝ)⁻¹ * |part K| ≤ (K : ℝ)⁻¹ * A :=
          mul_le_mul_of_nonneg_left (hpart_bound K) (inv_nonneg.mpr hKposR.le)
        _ = A / (K : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  -- Pointwise decomposition of the Cesàro average.
  have hdecomp : ∀ K : ℕ, (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k =
      (((K / h : ℕ) : ℝ) / (K : ℝ)) * S + (K : ℝ)⁻¹ * part K := by
    intro K
    have hnat := Nat.div_add_mod K h
    have hsum : (∑ k ∈ Finset.range K, f k) =
        ((K / h : ℕ) : ℝ) * S + part K := by
      dsimp [part, S]
      conv_lhs => rw [← hnat]
      rw [Finset.sum_range_add, sum_range_periodic_mul hper (K / h)]
    rw [hsum, mul_add, div_eq_mul_inv]
    congr 1
    ring
  have hlimcombo : Tendsto (fun K : ℕ =>
      (((K / h : ℕ) : ℝ) / (K : ℝ)) * S + (K : ℝ)⁻¹ * part K) atTop
      (𝓝 ((h : ℝ)⁻¹ * S + 0)) :=
    (hqlim.mul_const S).add hpart_zero
  have heq : (fun K : ℕ => (((K / h : ℕ) : ℝ) / (K : ℝ)) * S + (K : ℝ)⁻¹ * part K)
      =ᶠ[atTop] (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k) :=
    Filter.Eventually.of_forall (fun K => (hdecomp K).symm)
  have hgoal : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k) atTop
      (𝓝 ((h : ℝ)⁻¹ * S + 0)) := Filter.Tendsto.congr' heq hlimcombo
  simpa using hgoal


/-! ## Theorem `thm:torus` (i): rational characters -/

def Bsummand (P : PellData) (θ : Torus) (k : ℕ) : ℝ :=
  (H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))).re

lemma B_eq_sum (P : PellData) (θ : Torus) (K : ℕ) :
    B P K θ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, Bsummand P θ k := rfl

lemma rational_B_limit (P : PellData) {θ : Torus} (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ ∧
      Tendsto (fun K : ℕ => B P K θ) atTop
        (𝓝 ((h : ℝ)⁻¹ * ∑ j ∈ Finset.range h, Bsummand P θ j)) := by
  obtain ⟨h, hh, hper1, hper2⟩ := exists_common_period_of_rational P hθ
  refine ⟨h, hh, hper1, hper2, ?_⟩
  have hper : ∀ k : ℕ, Bsummand P θ (k + h) = Bsummand P θ k := by
    intro k
    unfold Bsummand
    have h1 : (U P)^[k + h] θ = (U P)^[k] θ := by
      rw [Function.iterate_add_apply, hper1]
    have h2 : (U P)^[k + h] (sigT θ) = (U P)^[k] (sigT θ) := by
      rw [Function.iterate_add_apply, hper2]
    rw [h1, h2]
  have hlim := tendsto_periodic_average hh hper
  simpa [B_eq_sum] using hlim

/-- **Theorem `thm:torus` (i), reduction form**: rational characters converge, with
the displayed finite average over their period. -/
theorem rational_torus_convergence (P : PellData) {θ : Torus} (hθ : IsRationalTorus θ) :
    ∃ h : ℕ, 1 ≤ h ∧ (U P)^[h] θ = θ ∧ (U P)^[h] (sigT θ) = sigT θ ∧
      Tendsto (fun K : ℕ => Sigma P (varepsilonTorus θ) K) atTop
        (𝓝 ((P.Delta)⁻¹ * ((h : ℝ)⁻¹ *
          ∑ j ∈ Finset.range h, Bsummand P θ j))) := by
  obtain ⟨h, hh, hper1, hper2, hlim⟩ := rational_B_limit P hθ
  refine ⟨h, hh, hper1, hper2, ?_⟩
  have hlimSigma : Tendsto (fun K : ℕ => (P.Delta)⁻¹ * B P K θ) atTop
      (𝓝 ((P.Delta)⁻¹ * ((h : ℝ)⁻¹ * ∑ j ∈ Finset.range h, Bsummand P θ j))) :=
    hlim.const_mul _
  refine Filter.Tendsto.congr' ?_ hlimSigma
  exact Filter.Eventually.of_forall (fun K => (Sigma_varepsilonTorus_eq P θ K).symm)

/-! ## Continuity of `B_K` in the torus variable -/

lemma continuous_U (P : PellData) : Continuous (U P) := by
  unfold U
  fun_prop

lemma continuous_sigT : Continuous (sigT : Torus → Torus) := by
  unfold sigT
  fun_prop

lemma continuous_U_iter (P : PellData) (k : ℕ) : Continuous ((U P)^[k]) := by
  induction k with
  | zero => simpa using continuous_id
  | succ k ih =>
      have h : (U P)^[k.succ] = (U P) ∘ (U P)^[k] := by
        funext x
        exact Function.iterate_succ_apply' (U P) k x
      rw [h]
      exact (continuous_U P).comp ih

lemma continuous_B (P : PellData) (K : ℕ) : Continuous (fun θ : Torus => B P K θ) := by
  unfold B
  refine continuous_const.mul ?_
  refine continuous_finset_sum _ (fun k _ => ?_)
  have hterm : Continuous (fun θ : Torus =>
      H P ((U P)^[k] θ) + H P ((U P)^[k] (sigT θ))) := by
    refine ((continuous_H P).comp (continuous_U_iter P k)).add ?_
    exact (continuous_H P).comp ((continuous_U_iter P k).comp continuous_sigT)
  exact Complex.continuous_re.comp hterm

end TwistedTorus

/- ===== from TW3.lean ===== -/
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

/- ===== from TwistedDefs.lean ===== -/

/-!
# Shared definitions for `results/tex/twisted-open.tex`

This file is the common base for the Lean formalisation of the note
*The twisted amplitude of the cone-restricted indefinite sum: the four open problems*
(`results/tex/twisted-open.tex`).  It contains definitions only (no theorem is claimed
here), so that the analytic theorems of the note can be stated against one fixed set of
symbols.

Conventions.  A lattice point is a pair `n : ℤ × ℤ`; `n.1 = n₄` and `n.2 = n₀` as in the
note, so the chamber is `n₄ > r |n₀|` and `Q_r(n) = n₄² − r² n₀²`.

Sections:

1. `TwistedOpen.Basic` — `Q`, `Chamber`, `vartheta`, `Phi`, `HasAmplitude`, `S`.
2. `TwistedOpen.Ladder` — the unit matrix `M`, its action, the mirror `σ`, the reduced
   directions, the ray sums `g_O`, the averages `c_O`, the weighted sum `Σ_ε` and `W`.
3. `TwistedOpen.DualTorus` — `χ_θ`, `F`, `H`, `U = Mᵀ`, `B_K`.
4. `TwistedOpen.PhiCase` — the norm form `N_R` at `φ`, its chamber and rapidity, the
   reduced directions, the norm-form staircase `Φ` and the character `χ₅`.
-/

open scoped BigOperators Topology goldenRatio Matrix
open Filter

namespace TwistedOpen

/-- A lattice point `n = (n₄, n₀)`. -/
abbrev Pt := ℤ × ℤ

/-- A real twist `ε : ℤ² → ℝ`. -/
abbrev Twist := Pt → ℝ

/-! ## 1. The form, the chamber, the rapidity and the staircase -/

/-- `Q_r(n) = n₄² − r² n₀²`. -/
noncomputable def Q (r : ℝ) (n : Pt) : ℝ :=
  (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

/-- The chamber `C = {n : n₄ > r |n₀|}`. -/
def Chamber (r : ℝ) (n : Pt) : Prop :=
  r * |(n.2 : ℝ)| < (n.1 : ℝ)

/-- The rapidity `ϑ(n) = artanh(r n₀ / n₄)` (meaningful on the chamber, where
`|r n₀ / n₄| < 1`). -/
noncomputable def vartheta (r : ℝ) (n : Pt) : ℝ :=
  Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ))

/-- Indicator form of the twisted chamber sum
`Φ_C(T; ε) = Σ_{n ∈ C, |ϑ(n)| < T} ε(n) Q_r(n)⁻³`. -/
noncomputable def Phi (r T : ℝ) (ε : Twist) : ℝ := by
  classical
  exact ∑' n : Pt,
    if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0

/-- Subtype form of the same sum over the truncated chamber. -/
noncomputable def PhiSub (r T : ℝ) (ε : Twist) : ℝ :=
  ∑' p : {n : Pt // Chamber r n ∧ |vartheta r n| < T}, ε p.1 * (Q r p.1)⁻¹ ^ 3

/-- `a_η(ε) = L`: the limit `Φ_C(T; ε)/T → L`. -/
noncomputable def HasAmplitude (r : ℝ) (ε : Twist) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => Phi r T ε / T) atTop (𝓝 L)

/-- The convergence class `S = {ε ∈ ℓ^∞(ℤ²) : a_η(ε) exists}`.  Boundedness is not built
into the type of `ε` here; `BoundedTwist` records it separately. -/
def S (r : ℝ) : Set Twist :=
  {ε | ∃ L : ℝ, HasAmplitude r ε L}

/-- A bounded twist: `|ε(n)| ≤ C` for all `n`. -/
def BoundedTwist (ε : Twist) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Pt, |ε n| ≤ C

/-- The normalised staircase `Φ_C(T; ε)/T`. -/
noncomputable def normStair (r T : ℝ) (ε : Twist) : ℝ :=
  Phi r T ε / T

/-- The `limsup` of the normalised staircase `Φ_C(T; ε)/T` as `T → ∞`. -/
noncomputable def limsupStair (r : ℝ) (ε : Twist) : ℝ :=
  Filter.limsup (fun T : ℝ => normStair r T ε) atTop

/-- The `liminf` of the normalised staircase `Φ_C(T; ε)/T` as `T → ∞`. -/
noncomputable def liminfStair (r : ℝ) (ε : Twist) : ℝ :=
  Filter.liminf (fun T : ℝ => normStair r T ε) atTop

/-- A twist bounded by `C`. -/
def BoundedBy (C : ℝ) (ε : Twist) : Prop :=
  ∀ n : Pt, |ε n| ≤ C

/-! ## 2. The unit action, the ladders and the reduction -/

/-- The matrix `M = [[u, Dv], [v, u]]` of multiplication by `u + v√D` on `(n₄, n₀)`.
In the paper `D = r²`, `u + v√D` is the fundamental totally positive unit `ε_r`. -/
def unitMat (D u v : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![u, D * v; v, u]

/-- The action of `M` on `(n₄, n₀)`: `(n₄, n₀) ↦ (u n₄ + Dv n₀, v n₄ + u n₀)`. -/
def Mact (D u v : ℤ) (n : Pt) : Pt :=
  (u * n.1 + D * v * n.2, v * n.1 + u * n.2)

/-- The mirror `σ(n₄, n₀) = (n₄, −n₀)` of the `r = √D` case. -/
def sigma (n : Pt) : Pt :=
  (n.1, -n.2)

/-- Primitivity: `gcd(n₄, n₀) = 1`. -/
def Primitive (n : Pt) : Prop :=
  Nat.Coprime n.1.natAbs n.2.natAbs

/-- A primitive reduced direction at `r`, with unit step `Δ`:
`d₀ ≥ 1`, `n₄ > r n₀`, `gcd(d₄, d₀) = 1` and `0 < ϑ(d) ≤ Δ`. -/
def IsReduced (r Δ : ℝ) (d : Pt) : Prop :=
  1 ≤ d.2 ∧ r * (d.2 : ℝ) < (d.1 : ℝ) ∧ Primitive d ∧
    0 < vartheta r d ∧ vartheta r d ≤ Δ

/-- The reduced condition in the form of the note's Lemma 3.1 (`lem:f2`):
`gcd(d₄, d₀) = 1`, `d₀ ≥ 1`, `d₄ ≥ (u/v) d₀`. -/
def IsReducedUV (u v : ℤ) (d : Pt) : Prop :=
  1 ≤ d.2 ∧ (u : ℝ) * (d.2 : ℝ) ≤ (v : ℝ) * (d.1 : ℝ) ∧ Primitive d

/-- The diagonal `m`-ray of a direction `d`: `m d`, `m ≥ 1`. -/
def rayPoint (m : ℕ) (d : Pt) : Pt :=
  ((m : ℤ) * d.1, (m : ℤ) * d.2)

/-- The ray sum on the ladder through `d`:
`g_O(k) = Σ_{m ≥ 1} m⁻⁶ [ε(m M^k d_O) + ε(m σ M^k d_O)]`. -/
noncomputable def gO (M σ : Pt → Pt) (ε : Twist) (d : Pt) (k : ℕ) : ℝ :=
  ∑' m : ℕ,
    (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
      (ε (rayPoint (m + 1) ((M^[k]) d)) +
        ε (rayPoint (m + 1) (σ ((M^[k]) d))))

/-- The Cesàro average `c_O(K) = K⁻¹ Σ_{k < K} g_O(k)`. -/
noncomputable def cO (M σ : Pt → Pt) (ε : Twist) (d : Pt) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, gO M σ ε d k

/-- The ladder weight `w_O = Q_r(d_O)⁻³`. -/
noncomputable def wO (r : ℝ) (d : Pt) : ℝ :=
  (Q r d)⁻¹ ^ 3

/-- The weighted ladder sum `Σ_ε(K) = Δ⁻¹ Σ_{O ∈ P} w_O c_O(K)` over a finite family `P`
of reduced directions (for the infinite family take the limit over finite subfamilies). -/
noncomputable def Sigma (r Δ : ℝ) (M σ : Pt → Pt) (P : Finset Pt) (ε : Twist) (K : ℕ) : ℝ :=
  Δ⁻¹ * ∑ d ∈ P, wO r d * cO M σ ε d K

/-- `W = Σ_{O ∈ P} w_O` for a finite family `P` of reduced directions. -/
noncomputable def Wsum (r : ℝ) (P : Finset Pt) : ℝ :=
  ∑ d ∈ P, wO r d

/-- The shell position `E_k`: the chamber points whose rapidity lies in
`(k Δ, (k+1) Δ]`-type shells (paper: `E_k = {m M^k d_O, m σ M^k d_O}`). -/
def shell (M σ : Pt → Pt) (P : Finset Pt) (k : ℕ) : Set Pt :=
  {n | ∃ d ∈ P, ∃ m : ℕ, 1 ≤ m ∧
    n = rayPoint m ((M^[k]) d) ∨ n = rayPoint m (σ ((M^[k]) d))}

/-- The shell sum `G_ε(k) = Σ_{n ∈ E_k} ε(n) Q_r(n)⁻³`. -/
noncomputable def Gshell (r : ℝ) (M σ : Pt → Pt) (P : Finset Pt) (ε : Twist) (k : ℕ) : ℝ :=
  ∑ d ∈ P, wO r d * gO M σ ε d k

/-! ## 3. The dual torus -/

/-- The complex character `χ_θ(n) = e(⟨θ, n⟩) = exp(2πi (θ₄ n₄ + θ₀ n₀))`, with
`θ ∈ ℝ²/ℤ²` represented by `(θ₄, θ₀) ∈ ℝ²`. -/
noncomputable def chi (θ : ℝ × ℝ) (n : Pt) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((θ.1 : ℂ) * (n.1 : ℂ) + (θ.2 : ℂ) * (n.2 : ℂ)))

/-- The real additive character `ε_θ = Re χ_θ`. -/
noncomputable def epsTheta (θ : ℝ × ℝ) (n : Pt) : ℝ :=
  (chi θ n).re

/-- The series `F(t) = Σ_{m ≥ 1} m⁻⁶ e(mt)`. -/
noncomputable def F (t : ℝ) : ℂ :=
  ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) * t))

/-- The function `H(x) = Σ_{O ∈ P} w_O F(⟨x, d_O⟩)` on the dual torus, for a finite
family `P` of directions. -/
noncomputable def H (r : ℝ) (P : Finset Pt) (x : ℝ × ℝ) : ℂ :=
  ∑ d ∈ P, (((wO r d : ℝ) : ℂ)) *
    F ((x.1 : ℝ) * (d.1 : ℝ) + (x.2 : ℝ) * (d.2 : ℝ))

/-- `U = Mᵀ = [[u, v], [Dv, u]]`. -/
def Umat (D u v : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (unitMat D u v)ᵀ

/-- The action of `U = Mᵀ` on `θ = (θ₄, θ₀)`: `U θ = (u θ₄ + v θ₀, Dv θ₄ + u θ₀)`. -/
def Uact (D u v : ℤ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  (u * θ.1 + v * θ.2, D * v * θ.1 + u * θ.2)

/-- The mirror on the dual torus: `σ(θ₄, θ₀) = (θ₄, −θ₀)`. -/
def sigmaDual (θ : ℝ × ℝ) : ℝ × ℝ :=
  (θ.1, -θ.2)

/-- The Birkhoff sum `B_K(θ) = K⁻¹ Σ_{k < K} Re(H(U^k θ) + H(U^k σ θ))`. -/
noncomputable def BK (r : ℝ) (P : Finset Pt) (D u v : ℤ) (θ : ℝ × ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    ((H r P ((Uact D u v)^[k] θ)).re +
      (H r P (sigmaDual ((Uact D u v)^[k] θ))).re)

/-- A set of admissible exponents, such as the divergence set `D` of Theorem 5.7(iv):
`limsup B_K ≥ H(0)` and `liminf B_K ≤ 0`.  Stated as a predicate on `θ` and `B`. -/
def IsDivergentPoint (H0 : ℝ) (B : ℕ → ℝ) : Prop :=
  H0 ≤ Filter.limsup B Filter.atTop ∧ Filter.liminf B Filter.atTop ≤ 0

/-! ## 4. The norm form at `φ` -/

/-- The norm form of the maximal order `ℤ[φ]`:
`N_R(n) = N(n₄ + φ n₀) = n₄² + n₄ n₀ − n₀²`. -/
def NR (n : Pt) : ℤ :=
  n.1 ^ 2 + n.1 * n.2 - n.2 ^ 2

/-- The multiplication-by-`φ²` map `M = [[1,1],[1,2]]` on `(n₄, n₀)` (so that
`N_R(M n) = N_R(n)`). -/
def Mphi (n : Pt) : Pt :=
  (n.1 + n.2, n.1 + 2 * n.2)

/-- The conjugate `φ' = (1 − √5)/2 = 1 − φ`. -/
noncomputable def phiConj : ℝ :=
  1 - φ

/-- The rapidity at `φ`: `ϑ(n) = ½ log((n₄ + φ n₀)/(n₄ + φ' n₀))`. -/
noncomputable def phiRap (n : Pt) : ℝ :=
  Real.log (((n.1 : ℝ) + φ * (n.2 : ℝ)) /
    ((n.1 : ℝ) + phiConj * (n.2 : ℝ))) / 2

/-- The chamber at `φ`: `N_R > 0` and `ϑ > 0`. -/
def PhiChamber (n : Pt) : Prop :=
  0 < NR n ∧ 0 < phiRap n

/-- A primitive reduced direction at `φ` in the sense of Theorem 7.1 (`thm:phi1`):
`N_R > 0`, `0 < d₀ ≤ d₄`, and `d` primitive. -/
def IsReducedPhi (d : Pt) : Prop :=
  0 < NR d ∧ 0 < d.2 ∧ d.2 ≤ d.1 ∧ Primitive d

/-- The mirror at `φ`: `n ↦ −n`. -/
def negPt (n : Pt) : Pt :=
  (-n.1, -n.2)

/-- The norm-form chamber sum at `φ`:
`Φ(T; ε) = Σ_{n : N_R(n) > 0, |ϑ(n)| < T} ε(n) N_R(n)⁻³` (with `N_R > 0` and `ϑ > 0` on
one half, the mirror giving the other half). -/
noncomputable def PhiNorm (T : ℝ) (ε : Pt → ℝ) : ℝ := by
  classical
  exact ∑' n : Pt,
    if 0 < NR n ∧ |phiRap n| < T then ε n * ((NR n : ℝ)⁻¹) ^ 3 else 0

/-- The quadratic character `χ₅` of conductor `5` on `ℕ`. -/
def chi5 (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1
  else if n % 5 = 2 ∨ n % 5 = 3 then -1
  else 0

/-- The untwisted amplitude at `φ` as the constant of Theorem 7.2 (`thm:phi2`), kept as a
named real number: `ζ(3) L(3, χ₅) / log φ`.  The `L`-value is the `LSeries` of `χ₅`. -/
noncomputable def aEtaPhi : ℝ :=
  (riemannZeta 3).re * (LSeries (fun n : ℕ => (chi5 n : ℂ)) 3).re / Real.log φ

end TwistedOpen

/- ===== from Base.lean ===== -/

set_option maxHeartbeats 3000000

open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

/-- A `PellData` (the `ℕ`-indexed setup of `TorusCore`) viewed as a `TwistedOpen3.Setup`. -/
def setupOfPell (P : PellData) : TwistedOpen3.Setup where
  D := (P.D : ℤ)
  hD := by exact_mod_cast P.D_gt_one
  hnsq := by
    intro h
    rcases h with ⟨z, hz⟩
    apply P.D_nonsquare
    refine ⟨z.natAbs, ?_⟩
    have h' := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using h'
  u := P.u
  v := P.v
  hu := P.u_pos
  hv := P.v_pos
  hpell := P.norm

lemma setup_r (P : PellData) : (setupOfPell P).r = P.r := by
  simp [setupOfPell, TwistedOpen3.Setup.r, PellData.r]

lemma setup_Delta (P : PellData) : (setupOfPell P).Delta = P.Delta := by
  have hr : (setupOfPell P).r = P.r := setup_r P
  simp only [TwistedOpen3.Setup.Delta, TwistedOpen3.Setup.epsr, PellData.Delta]
  change Real.log ((P.u : ℝ) + (setupOfPell P).r * (P.v : ℝ)) =
    Real.log ((P.u : ℝ) + (P.v : ℝ) * P.r)
  rw [hr]
  ring_nf

lemma setup_Qr (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).Qr n = (n.1 : ℝ) ^ 2 - (P.D : ℝ) * (n.2 : ℝ) ^ 2 := by
  simp [TwistedOpen3.Setup.Qr, setup_r, P.r_sq]

lemma setup_chamber (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).chamber n ↔ P.r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
  simp [TwistedOpen3.Setup.chamber, setup_r]

lemma setup_rap (P : PellData) (n : ℤ × ℤ) :
    (setupOfPell P).rap n = Real.artanh (P.r * (n.2 : ℝ) / (n.1 : ℝ)) := by
  simp [TwistedOpen3.Setup.rap, setup_r]

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma int_gcd_nat_eq (a b : ℕ) : Int.gcd (a : ℤ) (b : ℤ) = Nat.gcd a b := by
  rw [Int.gcd_eq_natAbs]
  simp

lemma setup_chamber_of_uv (P : PellData) {d : ℤ × ℤ}
    (hb : 1 ≤ d.2) (huv : P.u * d.2 ≤ P.v * d.1) :
    (setupOfPell P).chamber d := by
  have hbR : (0 : ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have huvR : (P.u : ℝ) * (d.2 : ℝ) ≤ (P.v : ℝ) * (d.1 : ℝ) := by exact_mod_cast huv
  have hrv : P.r * (P.v : ℝ) < (P.u : ℝ) := by
    have h := P.r_lt_c
    rw [PellData.c, lt_div_iff₀ P.v_real_pos] at h
    exact h
  have hv := P.v_real_pos
  have hu := P.u_real_pos
  have hstep : P.r * (P.v : ℝ) * (d.2 : ℝ) < (P.v : ℝ) * (d.1 : ℝ) := by
    calc P.r * (P.v : ℝ) * (d.2 : ℝ) < (P.u : ℝ) * (d.2 : ℝ) := by
          exact mul_lt_mul_of_pos_right hrv hbR
      _ ≤ (P.v : ℝ) * (d.1 : ℝ) := huvR
  have hd1 : 0 < (d.1 : ℝ) := by nlinarith
  have hlt : P.r * (d.2 : ℝ) < (d.1 : ℝ) := by nlinarith
  rw [setup_chamber]
  rw [abs_of_pos hbR]
  exact hlt

lemma setup_Reduced_natToInt_iff (P : PellData) (d : ℕ × ℕ) :
    (setupOfPell P).Reduced (natToInt d) ↔ P.Reduced d := by
  constructor
  · intro h
    have hp := h.1
    unfold primitive at hp
    have hg := int_gcd_nat_eq d.1 d.2
    simp only [natToInt] at hp
    rw [hg] at hp
    have hb_int : (1 : ℤ) ≤ (d.2 : ℤ) := (setupOfPell P).reduced_n0_ge_one h
    have hb : 1 ≤ d.2 := by exact_mod_cast hb_int
    have huv := (setupOfPell P).reduced_u_mul_le_v_mul h
    simp only [setupOfPell, natToInt] at huv
    exact ⟨hp, hb, huv⟩
  · intro h
    have hprim : primitive (natToInt d) := by
      unfold primitive
      simp only [natToInt]
      rw [int_gcd_nat_eq]
      exact h.1
    have hb : 1 ≤ (natToInt d).2 := by
      simp only [natToInt]
      exact_mod_cast h.2.1
    have huv : (setupOfPell P).u * (natToInt d).2 ≤ (setupOfPell P).v * (natToInt d).1 := by
      simp only [setupOfPell, natToInt]
      exact h.2.2
    have hrap := (setupOfPell P).lem_f2 (natToInt d) hprim hb huv
    refine ⟨hprim, ?_, hrap⟩
    exact setup_chamber_of_uv P hb huv

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma setup_w_eq (P : PellData) (d : ℕ × ℕ) :
    P.w d = (setupOfPell P).w (natToInt d) := by
  have hQ : P.Q d = (setupOfPell P).Qr (natToInt d) := by
    simp [PellData.Q, TwistedOpen3.Setup.Qr, natToInt, setup_r, P.r_sq]
  unfold PellData.w TwistedOpen3.Setup.w
  rw [hQ]
  simp [inv_pow]

lemma mmul_eq_Mact (P : PellData) (n : ℤ × ℤ) :
    Mmul P n = (setupOfPell P).Mact n := by
  simp only [TwistedTorus.Mmul, TwistedOpen3.Setup.Mact, setupOfPell]

lemma mmul_iter_eq (P : PellData) (k : ℕ) (n : ℤ × ℤ) :
    (Mmul P)^[k] n = (setupOfPell P).Mpow k n := by
  have hfun : Mmul P = (setupOfPell P).Mact := funext (mmul_eq_Mact P)
  unfold TwistedOpen3.Setup.Mpow
  rw [hfun]

lemma gReal_eq (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (k : ℕ) :
    gReal P ε d k = (setupOfPell P).g ε (natToInt d) k := by
  unfold TwistedTorus.gReal TwistedTorus.gTerm TwistedOpen3.Setup.g
  refine tsum_congr (fun m => ?_)
  simp only [TwistedTorus.fcoef, smulInt, scale, sigInt, sig,
    mmul_iter_eq P k (natToInt d)]

lemma cReal_eq (P : PellData) (ε : ℤ × ℤ → ℝ) (d : ℕ × ℕ) (K : ℕ) :
    cReal P ε d K = (setupOfPell P).c ε (natToInt d) K := by
  unfold TwistedTorus.cReal TwistedOpen3.Setup.c
  congr 1

lemma natToInt_toNat {d : ℤ × ℤ} (h1 : 0 < d.1) (h2 : 0 < d.2) :
    natToInt (d.1.toNat, d.2.toNat) = d := by
  ext <;> simp [natToInt, Int.toNat_of_nonneg (le_of_lt h1), Int.toNat_of_nonneg (le_of_lt h2)]

def redEquiv (P : PellData) :
    {d : ℕ × ℕ // P.Reduced d} ≃ {d : ℤ × ℤ // (setupOfPell P).Reduced d} where
  toFun d := ⟨natToInt d.1, (setup_Reduced_natToInt_iff P d.1).mpr d.2⟩
  invFun d := by
    have h := d.2
    have h1 : 0 < d.1.1 := by
      have := (setupOfPell P).chamber_n4_pos ((setupOfPell P).reduced_chamber h)
      exact_mod_cast this
    have h2 : 0 < d.1.2 := by
      have := (setupOfPell P).reduced_n0_pos h
      exact_mod_cast this
    have heq : natToInt (d.1.1.toNat, d.1.2.toNat) = d.1 := natToInt_toNat h1 h2
    have hS : (setupOfPell P).Reduced (natToInt (d.1.1.toNat, d.1.2.toNat)) := by
      rw [heq]; exact h
    exact ⟨(d.1.1.toNat, d.1.2.toNat), (setup_Reduced_natToInt_iff P _).mp hS⟩
  left_inv d := by
    apply Subtype.ext
    ext <;> simp [natToInt]
  right_inv d := by
    apply Subtype.ext
    have h := d.2
    have h1 : 0 < d.1.1 := by
      have := (setupOfPell P).chamber_n4_pos ((setupOfPell P).reduced_chamber h)
      exact_mod_cast this
    have h2 : 0 < d.1.2 := by
      have := (setupOfPell P).reduced_n0_pos h
      exact_mod_cast this
    exact natToInt_toNat h1 h2

lemma Sigma_eq_SigmaEps (P : PellData) (ε : ℤ × ℤ → ℝ) (K : ℕ) :
    Sigma P ε K = (setupOfPell P).SigmaEps ε K := by
  unfold TwistedTorus.Sigma TwistedOpen3.Setup.SigmaEps
  rw [setup_Delta]
  congr 1
  have hL : (∑' d : ℕ × ℕ, if P.Reduced d then P.w d * cReal P ε d K else 0)
      = ∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 * cReal P ε d.1 K := by
    have hsub : (∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 * cReal P ε d.1 K)
        = ∑' d : ({d : ℕ × ℕ | P.Reduced d} : Set (ℕ × ℕ)),
            P.w d.1 * cReal P ε d.1 K := rfl
    rw [hsub, tsum_subtype {d : ℕ × ℕ | P.Reduced d}
      (fun d => P.w d * cReal P ε d K)]
    congr 1
    funext d
    by_cases hd : P.Reduced d <;> simp [Set.indicator, hd]
  rw [hL]
  rw [← Equiv.tsum_eq (redEquiv P)
    (fun d : {d : ℤ × ℤ // (setupOfPell P).Reduced d} =>
      (setupOfPell P).w d.1 * (setupOfPell P).c ε d.1 K)]
  refine tsum_congr (fun d => ?_)
  simp only [redEquiv, Equiv.coe_fn_mk]
  rw [setup_w_eq P, cReal_eq P]

end T7

namespace T7
open TwistedTorus TwistedOpen3


end T7

/- ===== from Shell.lean ===== -/

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma shell_cut_summable (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) := by
  have h := S.summable_cut_w hT hε
  refine h.congr (fun n => ?_)
  unfold TwistedOpen3.Setup.cutTerm
  by_cases hn : S.chamber n ∧ |S.rap n| < T
  · simp only [if_pos hn]
  · simp [hn]

lemma shell_tsum_eq (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k
      = ∑' n : ℤ × ℤ, (S.cutTerm ε T n - S.axisTerm ε n -
          ∑ k ∈ Finset.range (S.Nshell T), S.shellTerm ε k n) := by
  let N := S.Nshell T
  let diff : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsumShell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum (fun k _ => S.summable_shellTerm hε k)
  have hcut_sum : Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) :=
    shell_cut_summable S hε hT
  have hax_sum : Summable (fun n : ℤ × ℤ => S.axisTerm ε n) :=
    S.summable_axisTerm hε
  have hG : (∑ k ∈ Finset.range N, S.G ε k)
      = ∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n := by
    rw [Summable.tsum_finsetSum (fun k _ => S.summable_shellTerm hε k)]
    exact Finset.sum_congr rfl (fun k _ => (S.tsum_shellTerm hε k).symm)
  rw [S.Phi_eq_tsum_cut T ε, ← S.axis_eq_tsum_axisTerm hε, hG]
  have h1 : (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
        (∑' n : ℤ × ℤ, S.axisTerm ε n) -
        (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)
      = (∑' n : ℤ × ℤ, S.cutTerm ε T n) -
        ((∑' n : ℤ × ℤ, S.axisTerm ε n) +
         (∑' n : ℤ × ℤ, ∑ k ∈ Finset.range N, S.shellTerm ε k n)) := by ring
  rw [h1]
  rw [← Summable.tsum_add hax_sum hsumShell]
  rw [← Summable.tsum_sub hcut_sum (hax_sum.add hsumShell)]
  refine tsum_congr (fun n => ?_)
  dsimp only [diff, N]
  ring

end T7

namespace T7
open TwistedTorus TwistedOpen3

lemma shell_bound (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {T : ℝ} (hT : 0 < T) :
    |S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range (S.Nshell T), S.G ε k|
      ≤ normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
  classical
  let N := S.Nshell T
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  let F : ℤ × ℤ → ℝ := fun n =>
    S.cutTerm ε T n - S.axisTerm ε n -
      ∑ k ∈ Finset.range N, S.shellTerm ε k n
  have hsumShell : Summable (fun n : ℤ × ℤ =>
      ∑ k ∈ Finset.range N, S.shellTerm ε k n) :=
    summable_sum (fun k _ => S.summable_shellTerm hε k)
  have hcut_sum : Summable (fun n : ℤ × ℤ => S.cutTerm ε T n) :=
    shell_cut_summable S hε hT
  have hax_sum : Summable (fun n : ℤ × ℤ => S.axisTerm ε n) :=
    S.summable_axisTerm hε
  have hF_sum : Summable F := by
    have h := (hcut_sum.sub hax_sum).sub hsumShell
    exact h.congr (fun n => by simp only [F])
  have hEq : S.Phi T ε - TwistedOpen3.Setup.axis ε -
        ∑ k ∈ Finset.range N, S.G ε k = ∑' n : ℤ × ℤ, F n := by
    have h := shell_tsum_eq S hε hT
    dsimp only [N]
    exact h
  rw [hEq]
  have hnorm : |∑' n : ℤ × ℤ, F n| ≤ ∑' n : ℤ × ℤ, |F n| := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm (f := F) (by simpa only [Real.norm_eq_abs] using hF_sum.abs)
  have hmain : (∑' n : ℤ × ℤ, |F n|) ≤ normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
    by_cases hTeq : T = (N : ℝ) * S.Delta
    · have hNpos : 1 ≤ N := by
        by_contra h
        have hN0 : N = 0 := by omega
        rw [hN0] at hTeq
        simp at hTeq
        linarith
      have hpoint : ∀ n : ℤ × ℤ, |F n| ≤
          normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) := by
        intro n
        have hb := S.shell_diff_pointwise_eq hε hNpos hTeq n
        simpa only [F] using hb
      have hbound_sum : Summable (fun n : ℤ × ℤ =>
          normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0)) :=
        (S.summable_shellW (N - 1)).mul_left (normInf ε)
      calc (∑' n, |F n|)
          ≤ ∑' n, normInf ε * (if n ∈ S.Ek (N - 1) then S.w n else 0) :=
            Summable.tsum_le_tsum hpoint hF_sum.abs hbound_sum
        _ = normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
            rw [tsum_mul_left, S.tsum_shellW, S.shellMass_eq]
    · have hlt : (N : ℝ) * S.Delta < T := lt_of_le_of_ne hlo (Ne.symm hTeq)
      have hpoint : ∀ n : ℤ × ℤ, |F n| ≤
          normInf ε * (if n ∈ S.Ek N then S.w n else 0) := by
        intro n
        have hb := S.shell_diff_pointwise_lt hε hT hlt hhi n
        simpa only [F] using hb
      have hbound_sum : Summable (fun n : ℤ × ℤ =>
          normInf ε * (if n ∈ S.Ek N then S.w n else 0)) :=
        (S.summable_shellW N).mul_left (normInf ε)
      calc (∑' n, |F n|)
          ≤ ∑' n, normInf ε * (if n ∈ S.Ek N then S.w n else 0) :=
            Summable.tsum_le_tsum hpoint hF_sum.abs hbound_sum
        _ = normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W) := by
            rw [tsum_mul_left, S.tsum_shellW, S.shellMass_eq]
  exact le_trans hnorm hmain

end T7

/- ===== from Next.lean ===== -/

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

noncomputable def CesaroG (S : TwistedOpen3.Setup) (ε : ℤ × ℤ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.G ε k

lemma SigmaEps_eq_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (K : ℕ) :
    S.SigmaEps ε K = S.Delta⁻¹ * CesaroG S ε K := by
  have hsumG : ∀ k ∈ Finset.range K, Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
      S.w d.1 * S.g ε d.1 k) := fun k _ => S.summable_G_term hε k
  have hmid : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k))
      = (K : ℝ)⁻¹ * (∑' d : {d : ℤ × ℤ // S.Reduced d},
          ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) := by
    have hsum : Summable (fun d : {d : ℤ × ℤ // S.Reduced d} =>
        ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) :=
      summable_sum hsumG
    have h1 : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        S.w d.1 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, S.g ε d.1 k))
        = ∑' d : {d : ℤ × ℤ // S.Reduced d},
          (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k) := by
      refine tsum_congr (fun d => ?_)
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [h1]
    exact Summable.tsum_mul_left (a := (K : ℝ)⁻¹) hsum
  have hexch : (∑' d : {d : ℤ × ℤ // S.Reduced d},
        ∑ k ∈ Finset.range K, S.w d.1 * S.g ε d.1 k)
      = ∑ k ∈ Finset.range K, S.G ε k := by
    rw [Summable.tsum_finsetSum hsumG]
    rfl
  unfold TwistedOpen3.Setup.SigmaEps CesaroG TwistedOpen3.Setup.c
  rw [hmid, hexch]

lemma bounded_of_torus (θ : Torus) : IsBoundedTwist (varepsilonTorus θ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact abs_varepsilonTorus_le_one θ n

lemma B_eq_CesaroG (P : PellData) (θ : Torus) (K : ℕ) :
    B P K θ = CesaroG (setupOfPell P) (varepsilonTorus θ) K := by
  let S := setupOfPell P
  have hε := bounded_of_torus θ
  have h1 : Sigma P (varepsilonTorus θ) K = S.SigmaEps (varepsilonTorus θ) K :=
    Sigma_eq_SigmaEps P (varepsilonTorus θ) K
  have h2 : S.SigmaEps (varepsilonTorus θ) K = S.Delta⁻¹ * CesaroG S (varepsilonTorus θ) K :=
    SigmaEps_eq_CesaroG S hε K
  have h3 : Sigma P (varepsilonTorus θ) K = (P.Delta)⁻¹ * B P K θ :=
    Sigma_varepsilonTorus_eq P θ K
  rw [setup_Delta] at h2
  have hΔ : (P.Delta)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Delta_pos P))
  -- h1 : Sigma = S.SigmaEps, h2, h3
  have : (P.Delta)⁻¹ * B P K θ = (P.Delta)⁻¹ * CesaroG S (varepsilonTorus θ) K := by
    rw [← h3, h1, h2]
  exact mul_left_cancel₀ hΔ this

end T7

/- ===== from Amp.lean ===== -/

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma Nshell_mul_Delta (S : TwistedOpen3.Setup) {K : ℕ} (hK : 1 ≤ K) :
    S.Nshell ((K : ℝ) * S.Delta) = K := by
  have hT : 0 < (K : ℝ) * S.Delta := by
    have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact mul_pos hK0 S.Delta_pos
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
  have h1 : ((S.Nshell ((K : ℝ) * S.Delta) : ℕ) : ℝ) ≤ (K : ℝ) := by
    have h := mul_le_mul_iff_of_pos_right S.Delta_pos |>.mp hlo
    exact h
  have h2 : (K : ℝ) ≤ ((S.Nshell ((K : ℝ) * S.Delta) : ℕ) : ℝ) := by
    have h := mul_lt_mul_iff_of_pos_right S.Delta_pos |>.mp hhi
    have h2n : K < S.Nshell ((K : ℝ) * S.Delta) + 1 := by exact_mod_cast h
    have : K ≤ S.Nshell ((K : ℝ) * S.Delta) := by omega
    exact_mod_cast this
  exact_mod_cast le_antisymm h1 h2

lemma tendsto_mul_Delta_atTop (S : TwistedOpen3.Setup) :
    Tendsto (fun K : ℕ => (K : ℝ) * S.Delta) atTop atTop :=
  Filter.Tendsto.atTop_mul_const S.Delta_pos
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma tendsto_CesaroG_of_amplitude (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {L : ℝ}
    (h : Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L)) :
    Tendsto (CesaroG S ε) atTop (𝓝 (L * S.Delta)) := by
  have hphiK : Tendsto (fun K : ℕ => S.Phi ((K : ℝ) * S.Delta) ε / (K : ℝ))
      atTop (𝓝 (L * S.Delta)) := by
    have hm := (h.comp (tendsto_mul_Delta_atTop S)).mul_const S.Delta
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    simp only [Function.comp_apply]
    field_simp [hK0, S.Delta_pos.ne']
  let err : ℕ → ℝ := fun K =>
    S.Phi ((K : ℝ) * S.Delta) ε - TwistedOpen3.Setup.axis ε -
      ∑ k ∈ Finset.range K, S.G ε k
  let C : ℝ := normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W)
  have hC : 0 ≤ C := by
    apply mul_nonneg (normInf_nonneg hε)
    have hZ : (0:ℝ) < TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos
    have hW := S.W_pos
    positivity
  have herr : Tendsto (fun K : ℕ => err K / (K : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun K : ℕ => C / (K : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hT : 0 < (K : ℝ) * S.Delta := mul_pos hKposR S.Delta_pos
    have hb := shell_bound S hε hT
    rw [Nshell_mul_Delta S hK] at hb
    have hb' : |err K| ≤ C := by simpa only [err, C] using hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hKposR]
    exact div_le_div_of_nonneg_right hb' hKposR.le
  have haxis : Tendsto (fun K : ℕ => TwistedOpen3.Setup.axis ε / (K : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hcomb : Tendsto (fun K : ℕ =>
      S.Phi ((K : ℝ) * S.Delta) ε / (K : ℝ) -
        TwistedOpen3.Setup.axis ε / (K : ℝ) - err K / (K : ℝ))
      atTop (𝓝 (L * S.Delta)) := by
    have := (hphiK.sub haxis).sub herr
    simpa using this
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold CesaroG
  simp only [err]
  field_simp [hK0]
  ring

end T7

/- ===== from Amp2.lean ===== -/

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma tendsto_const_div_atTop_real (c : ℝ) :
    Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

lemma Nshell_tendsto_atTop (S : TwistedOpen3.Setup) :
    Tendsto (fun T : ℝ => S.Nshell T) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [Filter.eventually_ge_atTop (max (M : ℝ) 0 * S.Delta + 1)] with T hT
  have hTpos : 0 < T := by
    have hM0 : (0 : ℝ) ≤ (max (M : ℝ) 0) := le_max_right _ _
    have := mul_nonneg hM0 S.Delta_pos.le
    linarith
  obtain ⟨hlo, hhi⟩ := S.Nshell_spec hTpos
  have hMle : (M : ℝ) * S.Delta < T := by
    have h1 : (M : ℝ) ≤ max (M : ℝ) 0 := le_max_left _ _
    have h2 : 0 < S.Delta := S.Delta_pos
    nlinarith
  have hlt : (M : ℝ) < ((S.Nshell T : ℕ) : ℝ) + 1 := by
    have := mul_lt_mul_iff_of_pos_right S.Delta_pos |>.mp (lt_trans hMle hhi)
    exact this
  have hMn : M < S.Nshell T + 1 := by exact_mod_cast hlt
  omega

lemma Nshell_div_tendsto (S : TwistedOpen3.Setup) :
    Tendsto (fun T : ℝ => (S.Nshell T : ℝ) / T) atTop (𝓝 S.Delta⁻¹) := by
  have hlow : Tendsto (fun T : ℝ => S.Delta⁻¹ - 1 / T) atTop (𝓝 S.Delta⁻¹) := by
    have := (tendsto_const_nhds (x := S.Delta⁻¹)).sub (tendsto_const_div_atTop_real 1)
    simpa using this
  have hup : Tendsto (fun T : ℝ => S.Delta⁻¹) atTop (𝓝 S.Delta⁻¹) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hlt1 : T / S.Delta - 1 < (S.Nshell T : ℝ) := by
      have h := (div_lt_iff₀ S.Delta_pos).mpr hhi
      linarith
    have hdiv := div_lt_div_of_pos_right hlt1 hT
    have hleft : (T / S.Delta - 1) / T = S.Delta⁻¹ - 1 / T := by
      field_simp [hT.ne', S.Delta_pos.ne']
    rw [hleft] at hdiv
    exact hdiv.le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    obtain ⟨hlo, hhi⟩ := S.Nshell_spec hT
    have hN : (S.Nshell T : ℝ) ≤ T / S.Delta := (le_div_iff₀ S.Delta_pos).mpr hlo
    calc (S.Nshell T : ℝ) / T ≤ (T / S.Delta) / T :=
          div_le_div_of_nonneg_right hN hT.le
      _ = S.Delta⁻¹ := by
          field_simp [hT.ne', S.Delta_pos.ne']

lemma tendsto_amplitude_of_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) {C : ℝ}
    (h : Tendsto (CesaroG S ε) atTop (𝓝 C)) :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 (C / S.Delta)) := by
  have hNtop := Nshell_tendsto_atTop S
  have hNT := Nshell_div_tendsto S
  have hCG_N : Tendsto (fun T : ℝ => CesaroG S ε (S.Nshell T)) atTop (𝓝 C) :=
    h.comp hNtop
  have hprod : Tendsto (fun T : ℝ =>
      ((S.Nshell T : ℝ) / T) * CesaroG S ε (S.Nshell T))
      atTop (𝓝 (C / S.Delta)) := by
    have hp := hNT.mul hCG_N
    have heq : S.Delta⁻¹ * C = C / S.Delta := by
      rw [div_eq_mul_inv, mul_comm]
    rwa [heq] at hp
  have haxis : Tendsto (fun T : ℝ => TwistedOpen3.Setup.axis ε / T)
      atTop (𝓝 0) := tendsto_const_div_atTop_real _
  let Cerr : ℝ := normInf ε * (2 * TwistedOpen3.Setup.Z6 * S.W)
  have hCerr : 0 ≤ Cerr := by
    apply mul_nonneg (normInf_nonneg hε)
    have hZ : (0:ℝ) < TwistedOpen3.Setup.Z6 := TwistedOpen3.Setup.Z6_pos
    have hW := S.W_pos
    positivity
  let err : ℝ → ℝ := fun T =>
    S.Phi T ε - TwistedOpen3.Setup.axis ε -
      ∑ k ∈ Finset.range (S.Nshell T), S.G ε k
  have herr : Tendsto (fun T : ℝ => err T / T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => Cerr / T) ?_
      (tendsto_const_div_atTop_real Cerr)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := shell_bound S hε hT
    have hb' : |err T| ≤ Cerr := by simpa only [err, Cerr] using hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hb' hT.le
  have hcomb : Tendsto (fun T : ℝ =>
      TwistedOpen3.Setup.axis ε / T +
        ((S.Nshell T : ℝ) / T) * CesaroG S ε (S.Nshell T) + err T / T)
      atTop (𝓝 (C / S.Delta)) := by
    have := (haxis.add hprod).add herr
    simpa using this
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  have hsum_eq : (∑ k ∈ Finset.range (S.Nshell T), S.G ε k)
      = (S.Nshell T : ℝ) * CesaroG S ε (S.Nshell T) := by
    by_cases hN0 : S.Nshell T = 0
    · rw [hN0]
      simp [CesaroG]
    · have hNr : ((S.Nshell T : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast hN0
      unfold CesaroG
      field_simp [hNr]
  simp only [err]
  rw [hsum_eq]
  field_simp [hT.ne']
  ring

end T7

/- ===== from Link.lean ===== -/

set_option maxHeartbeats 800000
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace T7
open TwistedTorus TwistedOpen3

lemma setup_Phi_eq (P : PellData) (T : ℝ) (ε : ℤ × ℤ → ℝ) :
    (setupOfPell P).Phi T ε = TwistedOpen.Phi P.r T ε := by
  unfold TwistedOpen3.Setup.Phi TwistedOpen.Phi
  refine tsum_congr (fun n => ?_)
  have hch : (setupOfPell P).chamber n ↔ TwistedOpen.Chamber P.r n := by
    rw [setup_chamber]; rfl
  have hrap : (setupOfPell P).rap n = TwistedOpen.vartheta P.r n := by
    rw [setup_rap]; rfl
  have hQ : (setupOfPell P).Qr n = TwistedOpen.Q P.r n := by
    rw [setup_Qr]; unfold TwistedOpen.Q; rw [P.r_sq]
  by_cases hn : (setupOfPell P).chamber n ∧ |(setupOfPell P).rap n| < T
  · have hn' : TwistedOpen.Chamber P.r n ∧ |TwistedOpen.vartheta P.r n| < T := by
      exact ⟨hch.mp hn.1, by rw [← hrap]; exact hn.2⟩
    rw [if_pos hn, if_pos hn', hQ]
    have hz : (TwistedOpen.Q P.r n) ^ (-3 : ℤ) =
        (TwistedOpen.Q P.r n)⁻¹ ^ 3 := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
  · have hn' : ¬(TwistedOpen.Chamber P.r n ∧ |TwistedOpen.vartheta P.r n| < T) := by
      intro h
      exact hn ⟨hch.mpr h.1, by rw [hrap]; exact h.2⟩
    rw [if_neg hn, if_neg hn']

lemma amplitude_iff_CesaroG (S : TwistedOpen3.Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) (L : ℝ) :
    Tendsto (fun T : ℝ => S.Phi T ε / T) atTop (𝓝 L) ↔
      Tendsto (CesaroG S ε) atTop (𝓝 (L * S.Delta)) := by
  constructor
  · exact tendsto_CesaroG_of_amplitude S hε
  · intro hC
    have h := tendsto_amplitude_of_CesaroG S hε hC
    have hΔ : S.Delta ≠ 0 := ne_of_gt S.Delta_pos
    have : L * S.Delta / S.Delta = L := by field_simp
    simpa [this] using h

lemma TwistedOpen_S_iff (P : PellData) (ε : ℤ × ℤ → ℝ) :
    ε ∈ TwistedOpen.S P.r ↔
      ∃ L : ℝ, Tendsto (fun T : ℝ => (setupOfPell P).Phi T ε / T) atTop (𝓝 L) := by
  have hEq : (fun T : ℝ => (setupOfPell P).Phi T ε / T) =
      (fun T : ℝ => TwistedOpen.Phi P.r T ε / T) := by
    funext T; rw [setup_Phi_eq]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [hEq]
    simpa only [TwistedOpen.HasAmplitude, TwistedOpen.normStair, TwistedOpen.Phi] using hL
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [hEq] at hL
    simpa only [TwistedOpen.HasAmplitude, TwistedOpen.normStair, TwistedOpen.Phi] using hL

end T7

/- ===== from twisted_open_lem_H.lean (lemmas only) ===== -/
open MeasureTheory
namespace TwistedOpen

noncomputable def Fterm (m : ℕ) (t : ℝ) : ℂ :=
  ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) * t))

lemma F_eq_tsum (t : ℝ) : F t = ∑' m : ℕ, Fterm m t := rfl

lemma Fterm_norm (m : ℕ) (t : ℝ) : ‖Fterm m t‖ = 1 / (((m+1:ℕ):ℝ)^6) := by
  unfold Fterm
  rw [norm_mul]
  have ha : ‖((((m+1:ℕ):ℝ)^(-6:ℤ):ℝ):ℂ)‖ = 1 / (((m+1:ℕ):ℝ)^6) := by
    have h' : (((m+1:ℕ):ℝ)^(-6:ℤ)) = 1 / (((m+1:ℕ):ℝ)^6) := by
      rw [zpow_neg]; simp [one_div]
    rw [h', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [ha]
  have hb : ‖Complex.exp (2 * Real.pi * Complex.I * (((m+1:ℕ):ℝ) * t))‖ = 1 := by
    have : (2 * (Real.pi : ℂ) * Complex.I * (((m+1:ℕ):ℝ) * t)) =
        ((2 * Real.pi * (((m+1:ℕ):ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hb, mul_one]

lemma summable_inv_pow_nat : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (6:ℕ)) := by
  simpa [Complex.cpow_natCast] using (Complex.summable_one_div_nat_cpow (p := (6:ℂ))).mpr (by norm_num)

lemma summable_inv_pow_add_one : Summable (fun m : ℕ => 1 / (((m+1:ℕ):ℂ)^6)) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ)^6) 1).mpr summable_inv_pow_nat

lemma summable_real_inv_pow_add_one : Summable (fun m : ℕ => (1 / (((m+1:ℕ):ℝ)^6))) := by
  rw [← Complex.summable_ofReal]
  convert summable_inv_pow_add_one using 2 with m
  push_cast; simp

lemma summable_norm_Fterm (t : ℝ) : Summable (fun m : ℕ => ‖Fterm m t‖) := by
  convert summable_real_inv_pow_add_one using 2 with m
  rw [Fterm_norm]

lemma ofReal_inv_pow (m : ℕ) :
    (((1 / (((m+1:ℕ):ℝ)^6)) : ℝ) : ℂ) = 1 / (((m+1:ℕ):ℂ)^6) := by
  push_cast; simp

lemma inv_pow_complex_re (m : ℕ) :
    (1 / (((m+1:ℕ):ℂ)^6)).re = 1 / (((m+1:ℕ):ℝ)^6) := by
  rw [← ofReal_inv_pow m, Complex.ofReal_re]

lemma tsum_real_inv_pow_add_one_complex :
    (∑' m : ℕ, (1 / (((m+1:ℕ):ℝ)^6) : ℝ)) = (riemannZeta (6:ℂ)).re := by
  have hzeta : riemannZeta (6:ℂ) = ∑' n : ℕ, 1 / (n : ℂ)^6 := zeta_nat_eq_tsum_of_gt_one (by norm_num)
  rw [hzeta]
  have hsplit : (∑' n : ℕ, 1 / (n : ℂ)^6) = ∑' m : ℕ, 1 / (((m+1:ℕ):ℂ)^6) := by
    rw [Summable.tsum_eq_zero_add summable_inv_pow_nat]
    simp
  rw [hsplit, Complex.re_tsum summable_inv_pow_add_one]
  apply tsum_congr
  intro m
  exact (inv_pow_complex_re m).symm

lemma zeta6_im : (riemannZeta (6:ℂ)).im = 0 := by
  simpa using riemannZeta_im_eq_zero_of_one_lt (x := (6:ℝ)) (by norm_num)

lemma zeta6_re_pos : 0 < (riemannZeta (6:ℂ)).re := by
  simpa using riemannZeta_re_pos_of_one_lt (x := (6:ℝ)) (by norm_num)

lemma zeta6_eq_ofReal_re : riemannZeta (6:ℂ) = (((riemannZeta (6:ℂ)).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [zeta6_im, Complex.ofReal_re]

lemma F_zero : F 0 = riemannZeta (6:ℂ) := by
  rw [F_eq_tsum]
  have hzeta : riemannZeta (6:ℂ) = ∑' n : ℕ, 1 / (n : ℂ)^6 := zeta_nat_eq_tsum_of_gt_one (by norm_num)
  have hsplit : (∑' n : ℕ, 1 / (n : ℂ)^6) = ∑' m : ℕ, 1 / (((m+1:ℕ):ℂ)^6) := by
    rw [Summable.tsum_eq_zero_add summable_inv_pow_nat]
    simp
  rw [hzeta, hsplit]
  apply tsum_congr
  intro m
  unfold Fterm
  have h' : (((m+1:ℕ):ℝ)^(-6:ℤ)) = 1 / (((m+1:ℕ):ℝ)^6) := by
    rw [zpow_neg]; simp [one_div]
  rw [h', ← ofReal_inv_pow m]
  -- need exp(2πi*(m+1)*0)=1
  have h0 : (2 * (Real.pi : ℂ) * Complex.I * (((m+1:ℕ):ℝ) * (0:ℝ))) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, mul_one]

lemma F_continuous : Continuous F := by
  rw [show F = fun t => ∑' m : ℕ, Fterm m t from funext F_eq_tsum]
  apply continuous_tsum (u := fun m : ℕ => 1 / (((m+1:ℕ):ℝ)^6))
  · intro m
    unfold Fterm
    fun_prop
  · exact summable_real_inv_pow_add_one
  · intro m t
    rw [Fterm_norm]

lemma zeta6_norm_eq_re : ‖riemannZeta (6:ℂ)‖ = (riemannZeta (6:ℂ)).re := by
  have h : ‖riemannZeta (6:ℂ)‖ = ‖(((riemannZeta (6:ℂ)).re : ℝ) : ℂ)‖ := by
    simpa using congrArg (fun z : ℂ => ‖z‖) zeta6_eq_ofReal_re
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg zeta6_re_pos.le]

lemma F_norm_le (t : ℝ) : ‖F t‖ ≤ ‖riemannZeta (6:ℂ)‖ := by
  rw [F_eq_tsum]
  calc ‖∑' m : ℕ, Fterm m t‖ ≤ ∑' m : ℕ, ‖Fterm m t‖ := norm_tsum_le_tsum_norm (summable_norm_Fterm t)
    _ = ∑' m : ℕ, (1 / (((m+1:ℕ):ℝ)^6)) := by
        apply tsum_congr; intro m; rw [Fterm_norm]
    _ = (riemannZeta (6:ℂ)).re := tsum_real_inv_pow_add_one_complex
    _ = ‖riemannZeta (6:ℂ)‖ := zeta6_norm_eq_re.symm

end TwistedOpen

namespace TwistedOpen

lemma H_continuous (r : ℝ) (P : Finset Pt) : Continuous (H r P) := by
  unfold H
  apply continuous_finsetSum
  intro d hd
  apply Continuous.mul continuous_const
  exact F_continuous.comp (by fun_prop)

lemma H_zero (r : ℝ) (P : Finset Pt) :
    H r P (0, 0) = riemannZeta (6:ℂ) * (Wsum r P : ℂ) := by
  unfold H Wsum
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp [F_zero]
  ring

lemma H_norm_le (r : ℝ) (P : Finset Pt) (hpos : ∀ d ∈ P, 0 ≤ wO r d) (x : ℝ × ℝ) :
    ‖H r P x‖ ≤ ‖riemannZeta (6:ℂ)‖ * Wsum r P := by
  unfold H Wsum
  calc ‖∑ d ∈ P, ((wO r d : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1 : ℝ) + (x.2 : ℝ) * (d.2 : ℝ))‖
      ≤ ∑ d ∈ P, ‖((wO r d : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1 : ℝ) + (x.2 : ℝ) * (d.2 : ℝ))‖ :=
        norm_sum_le P _
    _ ≤ ∑ d ∈ P, wO r d * ‖riemannZeta (6:ℂ)‖ := by
        apply Finset.sum_le_sum
        intro d hd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos d hd)]
        exact mul_le_mul_of_nonneg_left (F_norm_le _) (hpos d hd)
    _ = (∑ d ∈ P, wO r d) * ‖riemannZeta (6:ℂ)‖ := by rw [Finset.sum_mul]
    _ = ‖riemannZeta (6:ℂ)‖ * ∑ d ∈ P, wO r d := by ring

end TwistedOpen

namespace TwistedOpen

lemma integral_exp_int_mul (n : ℤ) (hn : n ≠ 0) :
    (∫ x in Set.Ioc (0:ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) = 0 := by
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hn]
  have hcongr : (∫ x in (0:ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)))
      = ∫ x in (0:ℝ)..1, Complex.exp (c * (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x _
    rw [hcdef]
  rw [hcongr, integral_exp_mul_complex hc]
  have hexp : Complex.exp (c * (1:ℝ)) = 1 := by
    rw [hcdef]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((1:ℝ) : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hexp0 : Complex.exp (c * (0:ℝ)) = 1 := by simp
  rw [hexp, hexp0]
  simp

lemma char_term_integral_zero (m : ℕ) (d : Pt) (hd : d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * ((m+1:ℕ):ℂ) *
        (((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) : ℂ))) = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  set n1 : ℤ := ((m+1:ℕ) : ℤ) * d.1 with hn1
  set n2 : ℤ := ((m+1:ℕ) : ℤ) * d.2 with hn2
  let f : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (n1 : ℂ) * (x : ℂ))
  let g : ℝ → ℂ := fun y => Complex.exp (2 * Real.pi * Complex.I * (n2 : ℂ) * (y : ℂ))
  have hfg : (fun z : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * ((m+1:ℕ):ℂ) *
        (((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) : ℂ))) = fun z => f z.1 * g z.2 := by
    ext z
    simp only [f, g, hn1, hn2]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfg, setIntegral_prod_mul f g (Set.Ioc (0:ℝ) 1) (Set.Ioc (0:ℝ) 1)]
  by_cases h1 : n1 = 0
  · have hm : (((m+1:ℕ):ℤ) ≠ 0) := by omega
    have hd1 : d.1 = 0 := by
      rw [hn1] at h1
      exact (mul_eq_zero.mp h1).resolve_left hm
    have hd2 : d.2 ≠ 0 := by
      intro hd2
      apply hd
      ext
      · exact hd1
      · exact hd2
    have h2 : n2 ≠ 0 := by rw [hn2]; exact mul_ne_zero hm hd2
    have hg : (∫ x in Set.Ioc (0:ℝ) 1, g x) = 0 := integral_exp_int_mul n2 h2
    rw [hg, mul_zero]
  · have hf : (∫ x in Set.Ioc (0:ℝ) 1, f x) = 0 := integral_exp_int_mul n1 h1
    rw [hf, zero_mul]

lemma Fterm_lin_integral_zero (m : ℕ) (d : Pt) (hd : d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1,
      Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) = 0 := by
  have hpt : ∀ z : ℝ × ℝ, Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) =
      (((1 / (((m+1:ℕ):ℝ)^6)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m+1:ℕ):ℂ) *
          (((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) : ℂ)) := by
    intro z
    unfold Fterm
    have h' : (((m+1:ℕ):ℝ)^(-6:ℤ)) = 1 / (((m+1:ℕ):ℝ)^6) := by
      rw [zpow_neg]; simp [one_div]
    rw [h']
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, char_term_integral_zero m d hd, mul_zero]

end TwistedOpen

namespace TwistedOpen

lemma F_lin_integral_zero (d : Pt) (hd : d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1,
      F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) = 0 := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
  have hvolS : volume S = 1 := by
    simp [S, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc]
  change ∫ z, F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) ∂(volume.restrict S) = 0
  have hfun : (fun z : ℝ × ℝ => F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) =
      fun z : ℝ × ℝ => ∑' m : ℕ, Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)) := by
    funext z; exact F_eq_tsum _
  rw [hfun]
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable
      (fun z : ℝ × ℝ => Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
      (volume.restrict S) := by
    intro m
    apply Continuous.aestronglyMeasurable
    unfold Fterm
    fun_prop
  have hlint : ∀ m : ℕ, ∫⁻ z, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ
      ∂(volume.restrict S) = ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) := by
    intro m
    have hconst : ∀ z : ℝ × ℝ, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ =
        ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) := by
      intro z
      rw [← ofReal_norm, Fterm_norm]
    calc ∫⁻ z, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ ∂(volume.restrict S)
        = ∫⁻ z, ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) ∂(volume.restrict S) := by simp_rw [hconst]
      _ = ENNReal.ofReal (1 / (((m+1:ℕ):ℝ)^6)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hvolS, mul_one]
  have hne : (∑' m : ℕ, ∫⁻ z, ‖Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))‖ₑ
      ∂(volume.restrict S)) ≠ ⊤ := by
    rw [tsum_congr hlint, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_real_inv_pow_add_one]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (f := fun (m : ℕ) (z : ℝ × ℝ) => Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
      (μ := volume.restrict S) hmeas hne]
  have hzero : ∀ m : ℕ, (∫ z : ℝ × ℝ in S, Fterm m ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) = 0 := by
    intro m
    exact Fterm_lin_integral_zero m d hd
  simp [hzero]

end TwistedOpen

namespace TwistedOpen

lemma H_integral_zero (r : ℝ) (P : Finset Pt) (hne : ∀ d ∈ P, d ≠ 0) :
    (∫ z in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, H r P z) = 0 := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
  change ∫ z, H r P z ∂(volume.restrict S) = 0
  unfold H
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro d hd
    have hcont : Continuous (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) := by
      apply Continuous.mul continuous_const
      exact F_continuous.comp (by fun_prop)
    have hcomp : IntegrableOn (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hcont.continuousOn
    have hsub : S ⊆ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
    have hint : Integrable (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) (volume.restrict S) :=
      hcomp.mono_set hsub
    rw [integral_const_mul, F_lin_integral_zero d (hne d hd), mul_zero]
  · intro d hd
    have hcont : Continuous (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ))) := by
      apply Continuous.mul continuous_const
      exact F_continuous.comp (by fun_prop)
    have hcomp : IntegrableOn (fun z : ℝ × ℝ => ((wO r d : ℝ) : ℂ) *
        F ((z.1 : ℝ) * (d.1 : ℝ) + (z.2 : ℝ) * (d.2 : ℝ)))
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) volume :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hcont.continuousOn
    have hsub : S ⊆ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
    exact hcomp.mono_set hsub

end TwistedOpen

namespace TwistedOpen

lemma F_add_int (t : ℝ) (n : ℤ) : F (t + (n : ℝ)) = F t := by
  rw [F_eq_tsum, F_eq_tsum]
  apply tsum_congr
  intro m
  unfold Fterm
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((((m+1:ℕ):ℝ) : ℂ) * ((t + (n : ℝ)) : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((m+1:ℕ):ℝ) : ℂ) * (t : ℂ))) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(((m+1:ℕ) : ℤ) * n), ?_⟩
    push_cast
    ring
  rw [Complex.ofReal_add, hexp]

lemma H_add_int (r : ℝ) (P : Finset Pt) (x : ℝ × ℝ) (n : Pt) :
    H r P (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = H r P x := by
  unfold H
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  have hlin : ((x.1 + (n.1 : ℝ)) * (d.1 : ℝ) + (x.2 + (n.2 : ℝ)) * (d.2 : ℝ)) =
      (x.1 * (d.1 : ℝ) + x.2 * (d.2 : ℝ)) + ((n.1 * d.1 + n.2 * d.2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hlin, F_add_int]

end TwistedOpen

namespace TwistedOpen

lemma isReduced_ne_zero {r Δ : ℝ} {d : Pt} (hd : IsReduced r Δ d) : d ≠ 0 := by
  unfold IsReduced at hd
  have h1 : 1 ≤ d.2 := hd.1
  intro h
  have : d.2 = 0 := by rw [h]; rfl
  omega

lemma isReduced_wO_nonneg {r Δ : ℝ} (hr : 0 < r) {d : Pt} (hd : IsReduced r Δ d) :
    0 ≤ wO r d := by
  unfold IsReduced at hd
  obtain ⟨hd0, hch, hprim, hth, hthle⟩ := hd
  have hd0r : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : r * (d.2 : ℝ) < (d.1 : ℝ) := hch
    nlinarith [mul_pos hr hd0r]
  have hQ : 0 < Q r d := by
    unfold Q
    have h1 : 0 < (d.1 : ℝ) - r * (d.2 : ℝ) := by linarith
    have h2 : 0 < (d.1 : ℝ) + r * (d.2 : ℝ) := by nlinarith [mul_pos hr hd0r]
    have hq : ((d.1 : ℝ))^2 - r^2 * ((d.2 : ℝ))^2 =
        ((d.1:ℝ) - r * (d.2:ℝ)) * ((d.1:ℝ) + r * (d.2:ℝ)) := by ring
    rw [hq]
    positivity
  unfold wO
  positivity

/-- Finite-family version of the kernel lemma (supplementary; the paper's `lem:H` sums over
all reduced directions and is proved below as `lem_H` for `Hinf`). -/
theorem lem_H_finite (r Δ : ℝ) (hr : 0 < r) (P : Finset Pt)
    (hP : ∀ d ∈ P, IsReduced r Δ d) :
    Continuous (H r P) ∧
    (∀ (x : ℝ × ℝ) (n : Pt), H r P (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = H r P x) ∧
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, H r P x) = 0 ∧
    H r P (0, 0) = riemannZeta (6:ℂ) * (Wsum r P : ℂ) ∧
    (∀ x : ℝ × ℝ, ‖H r P x‖ ≤ (riemannZeta (6:ℂ)).re * Wsum r P) := by
  have hne : ∀ d ∈ P, d ≠ 0 := fun d hd => isReduced_ne_zero (hP d hd)
  have hpos : ∀ d ∈ P, 0 ≤ wO r d := fun d hd => isReduced_wO_nonneg hr (hP d hd)
  refine ⟨H_continuous r P, H_add_int r P, H_integral_zero r P hne, H_zero r P, ?_⟩
  intro x
  have h := H_norm_le r P hpos x
  rwa [zeta6_norm_eq_re] at h

end TwistedOpen

open MeasureTheory Filter Topology
namespace TwistedOpen

lemma isReduced_impossible_of_nonpos {r Δ : ℝ} (hΔ : Δ ≤ 0) (d : Pt)
    (hd : IsReduced r Δ d) : False := by
  unfold IsReduced at hd
  have h1 : 0 < vartheta r d := hd.2.2.2.1
  have h2 : vartheta r d ≤ Δ := hd.2.2.2.2
  linarith

lemma tanh_sq_complement (Δ : ℝ) :
    1 - (Real.tanh Δ) ^ 2 = 1 / (Real.cosh Δ) ^ 2 := by
  have hc : 0 < Real.cosh Δ := Real.cosh_pos Δ
  have hcne : (Real.cosh Δ) ^ 2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp [hcne]
  have h := Real.cosh_sq_sub_sinh_sq Δ
  nlinarith

lemma reduced_Q_ge {r Δ : ℝ} (hr : 0 < r) (_hΔ : 0 < Δ) {d : Pt} (hd : IsReduced r Δ d) :
    Q r d ≥ ((d.1 : ℝ) ^ 2) / (Real.cosh Δ) ^ 2 := by
  unfold IsReduced at hd
  obtain ⟨hd0, hch, hprim, hrap0, hraple⟩ := hd
  have hd2 : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : r * (d.2 : ℝ) < (d.1 : ℝ) := hch
    nlinarith [mul_pos hr hd2]
  set x : ℝ := r * (d.2 : ℝ) / (d.1 : ℝ) with hxdef
  have hx0 : 0 < x := div_pos (mul_pos hr hd2) hd1
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one hd1]
    exact hch
  have hxI : x ∈ Set.Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hthI : Real.tanh Δ ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh Δ, Real.tanh_lt_one Δ⟩
  have hrap_eq : Real.artanh x = vartheta r d := rfl
  have hle_art : Real.artanh x ≤ Real.artanh (Real.tanh Δ) := by
    rw [Real.artanh_tanh Δ]
    rw [hrap_eq]
    exact hraple
  have hxle : x ≤ Real.tanh Δ := (Real.artanh_le_artanh_iff hxI hthI).mp hle_art
  have hxle_sq : x ^ 2 ≤ (Real.tanh Δ) ^ 2 := pow_le_pow_left₀ hx0.le hxle 2
  have hcomp := tanh_sq_complement Δ
  have hcosh_pos : 0 < Real.cosh Δ := Real.cosh_pos Δ
  have hQeq : Q r d = (d.1 : ℝ)^2 * (1 - x^2) := by
    unfold Q
    rw [hxdef]
    field_simp [ne_of_gt hd1]
  have hx2lt : x ^ 2 < 1 := by nlinarith
  have h1x : 1 - x ^ 2 ≥ 1 - (Real.tanh Δ)^2 := by linarith
  have h1xpos : 0 < 1 - x ^ 2 := by nlinarith
  have h1x' : 1 - x ^ 2 ≥ 1 / (Real.cosh Δ)^2 := by
    rw [← hcomp]; exact h1x
  rw [hQeq]
  calc (d.1 : ℝ)^2 * (1 - x ^ 2) ≥ (d.1 : ℝ)^2 * (1 / (Real.cosh Δ)^2) :=
        mul_le_mul_of_nonneg_left h1x' (sq_nonneg _)
    _ = (d.1 : ℝ)^2 / (Real.cosh Δ)^2 := by ring

end TwistedOpen

namespace TwistedOpen

lemma reduced_w_bound {r Δ : ℝ} (hr : 0 < r) (hΔ : 0 < Δ) {d : Pt} (hd : IsReduced r Δ d) :
    wO r d ≤ (64 * (Real.cosh Δ)^6 / (min r 1)^3) *
      ((1 / (1 + |(d.1 : ℝ)|)^3) * (1 / (1 + |(d.2 : ℝ)|)^3)) := by
  have hd' := hd
  unfold IsReduced at hd
  obtain ⟨hd0, hch, hprim, hrap0, hraple⟩ := hd
  have hd2 : (0:ℝ) < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
  have hd1 : (0:ℝ) < (d.1 : ℝ) := by
    have : r * (d.2 : ℝ) < (d.1 : ℝ) := hch
    nlinarith [mul_pos hr hd2]
  have hd1ge1 : (1:ℝ) ≤ (d.1 : ℝ) := by
    have : (1:ℤ) ≤ d.1 := by
      have hposZ : (0:ℤ) < d.1 := by exact_mod_cast hd1
      omega
    exact_mod_cast this
  have hQ := reduced_Q_ge hr hΔ hd'
  have hcosh_pos : 0 < Real.cosh Δ := Real.cosh_pos Δ
  have hbase_pos : 0 < (d.1 : ℝ)^2 / (Real.cosh Δ)^2 := by positivity
  have hQpos : 0 < Q r d := lt_of_lt_of_le hbase_pos hQ
  have hQ3le : (Q r d)^3 ≥ (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 :=
    pow_le_pow_left₀ hbase_pos.le hQ 3
  have hQ3pos : 0 < (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 := by positivity
  have hstep1 : wO r d ≤ 1 / (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 := by
    unfold wO
    have hinv : (Q r d)⁻¹ ^ 3 = 1 / (Q r d)^3 := by
      rw [inv_pow]; ring
    rw [hinv]
    exact one_div_le_one_div_of_le hQ3pos hQ3le
  have hstep2 : 1 / (((d.1 : ℝ)^2 / (Real.cosh Δ)^2))^3 =
      (Real.cosh Δ)^6 / (d.1 : ℝ)^6 := by
    field_simp [ne_of_gt hd1, ne_of_gt hcosh_pos]
  rw [hstep2] at hstep1
  have hden : (1 + (d.1 : ℝ))^6 ≤ 64 * (d.1 : ℝ)^6 := by
    have h2 : 1 + (d.1 : ℝ) ≤ 2 * (d.1 : ℝ) := by linarith
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + (d.1 : ℝ)) h2 6
    have h' : (2 * (d.1 : ℝ))^6 = 64 * (d.1 : ℝ)^6 := by ring
    rwa [h'] at h
  have hd6pos : 0 < (d.1 : ℝ)^6 := pow_pos hd1 6
  have hdenpos : 0 < (1 + (d.1 : ℝ))^6 := pow_pos (by linarith) 6
  have hstep3 : (Real.cosh Δ)^6 / (d.1 : ℝ)^6 ≤
      64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 := by
    rw [div_le_div_iff₀ hd6pos hdenpos]
    have hc6 : 0 ≤ (Real.cosh Δ)^6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden hc6]
  have hstep4 : wO r d ≤ 64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 :=
    le_trans hstep1 hstep3
  -- compare with product
  set m : ℝ := min r 1 with hmdef
  have hmpos : 0 < m := lt_min hr zero_lt_one
  have hmler : m ≤ r := min_le_left _ _
  have hmle1 : m ≤ 1 := min_le_right _ _
  have hmd2 : m * (d.2 : ℝ) < (d.1 : ℝ) := by
    have : m * (d.2 : ℝ) ≤ r * (d.2 : ℝ) := mul_le_mul_of_nonneg_right hmler hd2.le
    linarith
  have hcompd : m * (1 + (d.2 : ℝ)) ≤ 1 + (d.1 : ℝ) := by nlinarith
  have hratio : m / (1 + (d.1 : ℝ)) ≤ 1 / (1 + (d.2 : ℝ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have habs1 : |(d.1 : ℝ)| = (d.1 : ℝ) := abs_of_pos hd1
  have habs2 : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_pos hd2
  have hprod : (1 / (1 + |(d.1 : ℝ)|)^3) * (1 / (1 + |(d.2 : ℝ)|)^3) =
      (1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3) := by rw [habs1, habs2]
  have hm3pos : 0 < m^3 := pow_pos hmpos 3
  have hcomp_prod : m^3 / (1 + (d.1 : ℝ))^6 ≤
      (1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3) := by
    have hsq : (m / (1 + (d.1 : ℝ)))^3 ≤ (1 / (1 + (d.2 : ℝ)))^3 :=
      pow_le_pow_left₀ (div_nonneg hmpos.le (by linarith)) hratio 3
    have hleft : (m / (1 + (d.1 : ℝ)))^3 = m^3 / (1 + (d.1 : ℝ))^3 := by field_simp
    have hright : (1 / (1 + (d.2 : ℝ)))^3 = 1 / (1 + (d.2 : ℝ))^3 := by field_simp
    rw [hleft, hright] at hsq
    calc m^3 / (1 + (d.1 : ℝ))^6
        = (1 / (1 + (d.1 : ℝ))^3) * (m^3 / (1 + (d.1 : ℝ))^3) := by
            field_simp
      _ ≤ (1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  have h1d1_pos : 0 < 1 + (d.1 : ℝ) := by linarith
  have hstep5 : 64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 ≤
      (64 * (Real.cosh Δ)^6 / m^3) * (m^3 / (1 + (d.1 : ℝ))^6) := by
    have hm3ne : m^3 ≠ 0 := ne_of_gt hm3pos
    have hdenne : (1 + (d.1 : ℝ))^6 ≠ 0 := ne_of_gt hdenpos
    have heq : (64 * (Real.cosh Δ)^6 / m^3) * (m^3 / (1 + (d.1 : ℝ))^6) =
        64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 := by
      field_simp [hm3ne, hdenne]
    exact le_of_eq heq.symm
  calc wO r d ≤ 64 * (Real.cosh Δ)^6 / (1 + (d.1 : ℝ))^6 := hstep4
    _ ≤ (64 * (Real.cosh Δ)^6 / m^3) * (m^3 / (1 + (d.1 : ℝ))^6) := hstep5
    _ ≤ (64 * (Real.cosh Δ)^6 / m^3) *
        ((1 / (1 + (d.1 : ℝ))^3) * (1 / (1 + (d.2 : ℝ))^3)) := by
          apply mul_le_mul_of_nonneg_left hcomp_prod (by positivity)
    _ = (64 * (Real.cosh Δ)^6 / (min r 1)^3) *
        ((1 / (1 + |(d.1 : ℝ)|)^3) * (1 / (1 + |(d.2 : ℝ)|)^3)) := by
          rw [hprod]

end TwistedOpen

namespace TwistedOpen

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

lemma summable_wO_reduced (r Δ : ℝ) (hr : 0 < r) :
    Summable (fun d : {d : Pt // IsReduced r Δ d} => wO r d.1) := by
  classical
  by_cases hΔ : 0 < Δ
  · have hmaj : Summable (fun p : Pt => (64 * (Real.cosh Δ)^6 / (min r 1)^3) *
        ((1 / (1 + |(p.1 : ℝ)|)^3) * (1 / (1 + |(p.2 : ℝ)|)^3))) :=
      summable_hfun_prod.mul_left _
    have hind : Summable (fun p : Pt => if IsReduced r Δ p then wO r p else 0) := by
      refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hmaj
      · by_cases hp : IsReduced r Δ p
        · simp only [if_pos hp]
          exact isReduced_wO_nonneg hr hp
        · simp [hp]
      · by_cases hp : IsReduced r Δ p
        · simp only [if_pos hp]
          exact reduced_w_bound hr hΔ hp
        · simp only [if_neg hp]
          positivity
    have h := hind.subtype (fun p : Pt => IsReduced r Δ p)
    refine h.congr (fun d => ?_)
    simp [d.2]
  · have hle : Δ ≤ 0 := le_of_not_gt hΔ
    have : IsEmpty {d : Pt // IsReduced r Δ d} :=
      ⟨fun d => isReduced_impossible_of_nonpos hle d.1 d.2⟩
    exact Summable.of_finite

end TwistedOpen

namespace TwistedOpen

/-- The dual-torus kernel summed over the full infinite family of reduced directions. -/
noncomputable def Hinf (r Δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  ∑' d : {d : Pt // IsReduced r Δ d},
    (((wO r d.1 : ℝ) : ℂ)) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))

/-- The total reduced-direction weight `W = Σ_O w_O` over the infinite family. -/
noncomputable def Winf (r Δ : ℝ) : ℝ :=
  ∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1

lemma wO_reduced_nonneg {r Δ : ℝ} (hr : 0 < r) (d : {d : Pt // IsReduced r Δ d}) :
    0 ≤ wO r d.1 := isReduced_wO_nonneg hr d.2

lemma Hinf_term_continuous (r Δ : ℝ) (d : {d : Pt // IsReduced r Δ d}) :
    Continuous (fun x : ℝ × ℝ => ((wO r d.1 : ℝ) : ℂ) *
      F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))) := by
  apply Continuous.mul continuous_const
  exact F_continuous.comp (by fun_prop)

lemma Hinf_term_norm_le (r Δ : ℝ) (hr : 0 < r) (d : {d : Pt // IsReduced r Δ d})
    (x : ℝ × ℝ) :
    ‖((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖ ≤
      ‖riemannZeta (6:ℂ)‖ * wO r d.1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wO_reduced_nonneg hr d)]
  calc wO r d.1 * ‖F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖
      ≤ wO r d.1 * ‖riemannZeta (6:ℂ)‖ :=
        mul_le_mul_of_nonneg_left (F_norm_le _) (wO_reduced_nonneg hr d)
    _ = ‖riemannZeta (6:ℂ)‖ * wO r d.1 := by ring

lemma Hinf_continuous (r Δ : ℝ) (hr : 0 < r) : Continuous (Hinf r Δ) := by
  unfold Hinf
  apply continuous_tsum
    (u := fun d : {d : Pt // IsReduced r Δ d} => ‖riemannZeta (6:ℂ)‖ * wO r d.1)
  · intro d
    exact Hinf_term_continuous r Δ d
  · exact (summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖
  · intro d x
    exact Hinf_term_norm_le r Δ hr d x

lemma Hinf_norm_le (r Δ : ℝ) (hr : 0 < r) (x : ℝ × ℝ) :
    ‖Hinf r Δ x‖ ≤ ‖riemannZeta (6:ℂ)‖ * Winf r Δ := by
  have hnorm_summ : Summable (fun d : {d : Pt // IsReduced r Δ d} =>
      ‖((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖) := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_)
      ((summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖)
    exact Hinf_term_norm_le r Δ hr d x
  unfold Hinf Winf
  calc ‖∑' d : {d : Pt // IsReduced r Δ d},
        ((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖
      ≤ ∑' d : {d : Pt // IsReduced r Δ d},
          ‖((wO r d.1 : ℝ) : ℂ) * F ((x.1 : ℝ) * (d.1.1 : ℝ) + (x.2 : ℝ) * (d.1.2 : ℝ))‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' d : {d : Pt // IsReduced r Δ d}, ‖riemannZeta (6:ℂ)‖ * wO r d.1 := by
        apply Summable.tsum_le_tsum (fun d => Hinf_term_norm_le r Δ hr d x) hnorm_summ
        exact (summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖
    _ = ‖riemannZeta (6:ℂ)‖ * ∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1 := by
        rw [tsum_mul_left]

lemma Hinf_zero (r Δ : ℝ) :
    Hinf r Δ (0, 0) = riemannZeta (6:ℂ) * (Winf r Δ : ℂ) := by
  unfold Hinf Winf
  have hterm : ∀ d : {d : Pt // IsReduced r Δ d},
      (((wO r d.1 : ℝ) : ℂ)) * F (((0:ℝ) * (d.1.1 : ℝ) + (0:ℝ) * (d.1.2 : ℝ))) =
        (((wO r d.1 : ℝ) : ℂ)) * riemannZeta (6:ℂ) := by
    intro d
    simp [F_zero]
  simp_rw [hterm]
  rw [tsum_mul_right]
  have hsum : (∑' d : {d : Pt // IsReduced r Δ d}, (((wO r d.1 : ℝ) : ℂ))) =
      ((∑' d : {d : Pt // IsReduced r Δ d}, wO r d.1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
  rw [hsum]
  ring

lemma Hinf_add_int (r Δ : ℝ) (x : ℝ × ℝ) (n : Pt) :
    Hinf r Δ (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = Hinf r Δ x := by
  unfold Hinf
  apply tsum_congr
  intro d
  congr 1
  have hlin : ((x.1 + (n.1 : ℝ)) * (d.1.1 : ℝ) + (x.2 + (n.2 : ℝ)) * (d.1.2 : ℝ)) =
      (x.1 * (d.1.1 : ℝ) + x.2 * (d.1.2 : ℝ)) +
        ((n.1 * d.1.1 + n.2 * d.1.2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hlin, F_add_int]

lemma Hinf_integral_zero (r Δ : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, Hinf r Δ x) = 0 := by
  classical
  let S : Set (ℝ × ℝ) := Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1
  have hvolS : volume S = 1 := by
    simp [S, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc]
  let T : {d : Pt // IsReduced r Δ d} → ℝ × ℝ → ℂ :=
    fun d z => ((wO r d.1 : ℝ) : ℂ) *
      F ((z.1 : ℝ) * (d.1.1 : ℝ) + (z.2 : ℝ) * (d.1.2 : ℝ))
  have hT_eq : Hinf r Δ = fun z => ∑' d : {d : Pt // IsReduced r Δ d}, T d z := rfl
  change ∫ z, Hinf r Δ z ∂(volume.restrict S) = 0
  rw [hT_eq]
  have hmeas : ∀ d : {d : Pt // IsReduced r Δ d}, AEStronglyMeasurable (T d) (volume.restrict S) := by
    intro d
    apply Continuous.aestronglyMeasurable
    exact Hinf_term_continuous r Δ d
  have hlint_le : ∀ d : {d : Pt // IsReduced r Δ d},
      ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S) ≤ ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) := by
    intro d
    calc ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S)
        ≤ ∫⁻ z, ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) ∂(volume.restrict S) := by
          apply lintegral_mono
          intro z
          change ‖T d z‖ₑ ≤ ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (Hinf_term_norm_le r Δ hr d z)
      _ = ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hvolS, mul_one]
  have hsum_le : (∑' d : {d : Pt // IsReduced r Δ d},
      ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S)) ≤
      ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * Winf r Δ) := by
    calc (∑' d : {d : Pt // IsReduced r Δ d},
          ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S))
        ≤ ∑' d : {d : Pt // IsReduced r Δ d},
            ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * wO r d.1) := ENNReal.tsum_le_tsum hlint_le
      _ = ENNReal.ofReal (∑' d : {d : Pt // IsReduced r Δ d},
            ‖riemannZeta (6:ℂ)‖ * wO r d.1) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun d => mul_nonneg (norm_nonneg _) (wO_reduced_nonneg hr d))
            ((summable_wO_reduced r Δ hr).mul_left ‖riemannZeta (6:ℂ)‖)]
      _ = ENNReal.ofReal (‖riemannZeta (6:ℂ)‖ * Winf r Δ) := by
          unfold Winf
          rw [tsum_mul_left]
  have hne : (∑' d : {d : Pt // IsReduced r Δ d},
      ∫⁻ z, ‖T d z‖ₑ ∂(volume.restrict S)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  rw [integral_tsum (f := T) hmeas hne]
  have hzero : ∀ d : {d : Pt // IsReduced r Δ d},
      (∫ z in S, T d z) = 0 := by
    intro d
    have hdne : d.1 ≠ 0 := isReduced_ne_zero d.2
    dsimp [T]
    rw [integral_const_mul, F_lin_integral_zero d.1 hdne, mul_zero]
  simp [hzero]

end TwistedOpen

namespace TwistedOpen

/-- Lemma `lem:H` of `twisted-open.tex` for the full infinite family of reduced directions. -/
theorem lem_H (r Δ : ℝ) (hr : 0 < r) :
    Continuous (Hinf r Δ) ∧
    (∀ (x : ℝ × ℝ) (n : Pt), Hinf r Δ (x.1 + (n.1 : ℝ), x.2 + (n.2 : ℝ)) = Hinf r Δ x) ∧
    (∫ x in Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1, Hinf r Δ x) = 0 ∧
    Hinf r Δ (0, 0) = riemannZeta (6:ℂ) * (Winf r Δ : ℂ) ∧
    (∀ x : ℝ × ℝ, ‖Hinf r Δ x‖ ≤ (riemannZeta (6:ℂ)).re * Winf r Δ) := by
  refine ⟨Hinf_continuous r Δ hr, Hinf_add_int r Δ, Hinf_integral_zero r Δ hr, Hinf_zero r Δ, ?_⟩
  intro x
  have h := Hinf_norm_le r Δ hr x
  rwa [zeta6_norm_eq_re] at h

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

/-- `ζ(6) = ∑_{m ≥ 1} m⁻⁶` in the indexing of `F`. -/
noncomputable def zeta6 : ℝ :=
  ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))

lemma summable_zeta6_term : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) 1).mpr h
  refine h2.congr (fun m => ?_)
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]

lemma zeta6_eq_torus : TwistedOpen.zeta6 = TwistedTorus.zeta6 := by
  unfold TwistedOpen.zeta6 TwistedTorus.zeta6
  rw [(TwistedTorus.summable_fcoef).tsum_eq_zero_add]
  simp [TwistedTorus.fcoef]

lemma F_zero_zeta6 : TwistedOpen.F 0 = (TwistedOpen.zeta6 : ℂ) := by
  unfold TwistedOpen.F TwistedOpen.zeta6
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun m => ?_)
  simp

lemma fourier_coe_one (m : ℤ) (t : ℝ) :
    (fourier (T := 1) m (t : TwistedTorus.AddT) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring_nf

lemma F_eq_torus (t : ℝ) : TwistedOpen.F t = TwistedTorus.F (t : TwistedTorus.AddT) := by
  let g : ℕ → ℂ := fun m =>
    (TwistedTorus.fcoef m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))
  have hg : Summable g := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => TwistedTorus.fcoef m)
      TwistedTorus.summable_fcoef (fun m => ?_)
    have hgm : g m = (TwistedTorus.fcoef m : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      simp only [g]
      congr 1
      push_cast
      ring_nf
    rw [hgm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (TwistedTorus.fcoef_nonneg m), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hR : TwistedTorus.F (t : TwistedTorus.AddT) = ∑' m : ℕ, g m := by
    unfold TwistedTorus.F
    refine tsum_congr (fun m => ?_)
    rw [fourier_coe_one]
    simp only [g]
    congr 1
    push_cast
    ring_nf
  rw [hR, hg.tsum_eq_zero_add]
  have hg0 : g 0 = 0 := by simp [g, TwistedTorus.fcoef]
  rw [hg0, zero_add]
  unfold TwistedOpen.F
  refine tsum_congr (fun m => ?_)
  simp only [g, TwistedTorus.fcoef]
  congr 1
  push_cast
  ring_nf

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

/-! ## Bridge between the real torus `ℝ²/ℤ²` and the `AddCircle` model -/

/-- The real point `(x,y) ↦ (x mod 1, y mod 1)` in `𝕋²`. -/
def ptR (w : ℝ × ℝ) : TwistedTorus.Torus :=
  ((w.1 : TwistedTorus.AddT), (w.2 : TwistedTorus.AddT))

lemma ptR_zero : ptR (0, 0) = 0 := by
  ext <;> simp [ptR]

lemma addT_zsmul_coe (n : ℤ) (x : ℝ) :
    n • (x : TwistedTorus.AddT) = (((n : ℝ) * x) : TwistedTorus.AddT) := by
  rw [← AddCircle.coe_zsmul (p := (1 : ℝ)) (n := n) (x := x)]
  congr 1
  simp

/-- The additive pairing `⟨θ, n⟩ = θ₄ n₄ + θ₀ n₀`. -/
def dotPt (θ : ℝ × ℝ) (n : ℤ × ℤ) : ℝ := θ.1 * (n.1 : ℝ) + θ.2 * (n.2 : ℝ)

lemma pair_ptR (x : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedTorus.pair (ptR x) n = ((dotPt x n : ℝ) : TwistedTorus.AddT) := by
  unfold TwistedTorus.pair ptR dotPt
  rw [addT_zsmul_coe, addT_zsmul_coe, ← AddCircle.coe_add]
  congr 1
  ring

lemma torusChar_ptR_eq_exp (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedTorus.torusChar (ptR θ) n =
      Complex.exp (2 * Real.pi * Complex.I * ((dotPt θ n : ℝ) : ℂ)) := by
  rw [TwistedTorus.torusChar_eq_fourier]
  have h1 : (fourier (T := 1) n.1 (ptR θ).1 : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * ((θ.1 : ℝ) : ℂ))) := by
    change (fourier (T := 1) n.1 (θ.1 : TwistedTorus.AddT) : ℂ) = _
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring_nf
  have h2 : (fourier (T := 1) n.2 (ptR θ).2 : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((n.2 : ℂ) * ((θ.2 : ℝ) : ℂ))) := by
    change (fourier (T := 1) n.2 (θ.2 : TwistedTorus.AddT) : ℂ) = _
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring_nf
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  unfold dotPt
  push_cast
  ring_nf

lemma chi_eq_torusChar (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedOpen.chi θ n = TwistedTorus.torusChar (ptR θ) n := by
  rw [torusChar_ptR_eq_exp]
  unfold TwistedOpen.chi dotPt
  congr 1
  push_cast
  ring_nf

lemma epsTheta_eq_varepsilonTorus (θ : ℝ × ℝ) :
    TwistedOpen.epsTheta θ = TwistedTorus.varepsilonTorus (ptR θ) := by
  funext n
  unfold TwistedOpen.epsTheta TwistedTorus.varepsilonTorus
  rw [chi_eq_torusChar]

lemma epsTheta_re_eq (θ : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedOpen.epsTheta θ n = Real.cos (2 * Real.pi * dotPt θ n) := by
  unfold TwistedOpen.epsTheta
  rw [chi_eq_torusChar, torusChar_ptR_eq_exp]
  have h : (2 * Real.pi * Complex.I * ((dotPt θ n : ℝ) : ℂ)) =
      ((2 * Real.pi * dotPt θ n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf
  rw [h, Complex.exp_ofReal_mul_I_re]

/-! ## The duality `⟨U^k θ, d⟩ = ⟨θ, M^k d⟩` and the mirror -/

lemma dotPt_Mact (D u v : ℤ) (θ : ℝ × ℝ) (d : ℤ × ℤ) :
    dotPt θ (Mact D u v d) = dotPt (Uact D u v θ) d := by
  unfold dotPt Mact Uact
  push_cast
  ring_nf

lemma dotPt_Uact_iter (D u v : ℤ) (k : ℕ) (θ : ℝ × ℝ) (d : ℤ × ℤ) :
    dotPt θ ((Mact D u v)^[k] d) = dotPt ((Uact D u v)^[k] θ) d := by
  induction k generalizing θ d with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', dotPt_Mact]
      rw [show (Uact D u v)^[k + 1] θ = (Uact D u v)^[k] (Uact D u v θ) by
        rw [Function.iterate_succ_apply]]
      exact ih (Uact D u v θ) d

lemma dotPt_sigmaDual (θ : ℝ × ℝ) (d : ℤ × ℤ) :
    dotPt (sigmaDual θ) d = dotPt θ (sigma d) := by
  unfold dotPt sigmaDual sigma
  push_cast
  ring_nf

lemma dotPt_sigmaDual_Uact_iter (D u v : ℤ) (k : ℕ) (θ : ℝ × ℝ) (d : ℤ × ℤ) :
    dotPt ((Uact D u v)^[k] (sigmaDual θ)) d = dotPt θ (sigma ((Mact D u v)^[k] d)) := by
  rw [← dotPt_Uact_iter D u v k (sigmaDual θ) d, dotPt_sigmaDual]

/-! ## The character `ε_θ` on the ladder and the `F` series -/

lemma epsTheta_rayPoint (θ : ℝ × ℝ) (m : ℕ) (x : ℤ × ℤ) :
    TwistedOpen.epsTheta θ (rayPoint (m + 1) x) =
      Real.cos (2 * Real.pi * (((m + 1 : ℕ) : ℝ) * dotPt θ x)) := by
  rw [epsTheta_re_eq]
  congr 1
  unfold rayPoint dotPt
  push_cast
  ring_nf

/-- The summand of `F`, indexed by `m ≥ 0` with frequency `m+1`. -/
def Fsum (A : ℝ) : ℕ → ℂ := fun m =>
  (((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ) : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((((m + 1 : ℕ) : ℝ) * A : ℝ) : ℂ))

lemma summable_Fsum (A : ℝ) : Summable (Fsum A) := by
  refine Summable.of_norm_bounded
    (g := fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ))) summable_zeta6_term (fun m => ?_)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((((m + 1 : ℕ) : ℝ) * A : ℝ) : ℂ)) =
      Complex.exp (((2 * Real.pi * (((m + 1 : ℕ) : ℝ) * A) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring_nf
  rw [Fsum, hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]

lemma F_eq_tsum_Fsum (A : ℝ) : TwistedOpen.F A = ∑' m : ℕ, Fsum A m := by
  unfold TwistedOpen.F
  refine tsum_congr (fun m => ?_)
  unfold Fsum
  congr 1
  push_cast
  ring_nf

lemma gO_epsTheta_eq (D u v : ℤ) (θ : ℝ × ℝ) (d : ℤ × ℤ) (k : ℕ) :
    TwistedOpen.gO (Mact D u v) sigma (epsTheta θ) d k =
      (TwistedOpen.F (dotPt ((Uact D u v)^[k] θ) d)).re +
        (TwistedOpen.F (dotPt ((Uact D u v)^[k] (sigmaDual θ)) d)).re := by
  unfold TwistedOpen.gO
  set A : ℝ := dotPt ((Uact D u v)^[k] θ) d
  set B : ℝ := dotPt ((Uact D u v)^[k] (sigmaDual θ)) d
  have hreF : ∀ (m : ℕ) (X : ℝ), (Fsum X m).re =
      ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        Real.cos (2 * Real.pi * (((m + 1 : ℕ) : ℝ) * X))) := by
    intro m X
    simp only [Fsum]
    rw [Complex.re_ofReal_mul]
    congr 1
    have h : (2 * Real.pi * Complex.I * ((((m + 1 : ℕ) : ℝ) * X : ℝ) : ℂ)) =
        ((2 * Real.pi * (((m + 1 : ℕ) : ℝ) * X) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring_nf
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hterm : ∀ m : ℕ,
      ((((m + 1 : ℕ) : ℝ) ^ (-6 : ℤ)) *
        (epsTheta θ (rayPoint (m + 1) ((Mact D u v)^[k] d)) +
          epsTheta θ (rayPoint (m + 1) (sigma ((Mact D u v)^[k] d)))))
        = (Fsum A m).re + (Fsum B m).re := by
    intro m
    rw [epsTheta_rayPoint, epsTheta_rayPoint]
    rw [show dotPt θ ((Mact D u v)^[k] d) = A from dotPt_Uact_iter D u v k θ d]
    rw [show dotPt θ (sigma ((Mact D u v)^[k] d)) = B from (dotPt_sigmaDual_Uact_iter D u v k θ d).symm]
    rw [hreF m A, hreF m B]
    ring_nf
  rw [tsum_congr hterm]
  have hAre : Summable (fun m => (Fsum A m).re) := by
    refine Summable.of_norm_bounded (g := fun m => ‖Fsum A m‖) (summable_Fsum A).norm (fun m => ?_)
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hBre : Summable (fun m => (Fsum B m).re) := by
    refine Summable.of_norm_bounded (g := fun m => ‖Fsum B m‖) (summable_Fsum B).norm (fun m => ?_)
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  rw [Summable.tsum_add hAre hBre]
  rw [F_eq_tsum_Fsum A, F_eq_tsum_Fsum B,
    Complex.re_tsum (summable_Fsum A), Complex.re_tsum (summable_Fsum B)]

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

/-! ## Comparison of `IsReduced` with the `TwistedTorus.PellData` reduced directions -/

lemma isReduced_iff_setupReduced (P : TwistedTorus.PellData) (d : ℤ × ℤ) :
    IsReduced P.r P.Delta d ↔ (T7.setupOfPell P).Reduced d := by
  have hr : 0 < P.r := P.r_pos
  have hΔ : P.Delta = (T7.setupOfPell P).Delta := (T7.setup_Delta P).symm
  have hch : (P.r * |(d.2 : ℝ)| < (d.1 : ℝ)) ↔ (T7.setupOfPell P).chamber d := by
    rw [T7.setup_chamber P d]
  have hrap : Real.artanh (P.r * (d.2 : ℝ) / (d.1 : ℝ)) = (T7.setupOfPell P).rap d := by
    rw [T7.setup_rap P d]
  -- the arithmetic/positivity core
  have hcore : (1 ≤ d.2 ∧ P.r * (d.2 : ℝ) < (d.1 : ℝ) ∧
      0 < Real.artanh (P.r * (d.2 : ℝ) / (d.1 : ℝ))) ↔
      (P.r * |(d.2 : ℝ)| < (d.1 : ℝ) ∧
        0 < Real.artanh (P.r * (d.2 : ℝ) / (d.1 : ℝ))) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hd2pos : 0 < (d.2 : ℝ) := by exact_mod_cast (by omega : 0 < d.2)
      have habs : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_pos hd2pos
      rw [habs]
      exact ⟨h2, h3⟩
    · rintro ⟨hch, hpos⟩
      set x : ℝ := P.r * (d.2 : ℝ) / (d.1 : ℝ) with hxdef
      have hd1 : 0 < (d.1 : ℝ) := by
        have h0 : 0 ≤ P.r * |(d.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
        linarith
      have hx1 : x < 1 := by
        rw [hxdef, div_lt_one hd1]
        calc P.r * (d.2 : ℝ) ≤ P.r * |(d.2 : ℝ)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hr.le
          _ < (d.1 : ℝ) := hch
      have hx0 : -1 < x := by
        rw [hxdef]
        have hge : -(P.r * |(d.2 : ℝ)|) ≤ P.r * (d.2 : ℝ) := by
          have := neg_abs_le (d.2 : ℝ)
          nlinarith [hr]
        have : -(P.r * |(d.2 : ℝ)|) / (d.1 : ℝ) ≤ P.r * (d.2 : ℝ) / (d.1 : ℝ) :=
          div_le_div_of_nonneg_right hge hd1.le
        have hneg : -(P.r * |(d.2 : ℝ)|) / (d.1 : ℝ) = -((P.r * |(d.2 : ℝ)|) / (d.1 : ℝ)) := by ring
        rw [hneg] at this
        have hlt : (P.r * |(d.2 : ℝ)|) / (d.1 : ℝ) < 1 := by
          rw [div_lt_one hd1]; exact hch
        linarith
      have hxmem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx0, hx1⟩
      have hxpos : 0 < x := by
        have h := (Real.artanh_lt_artanh_iff (x := (0:ℝ)) (y := x) (by grind) hxmem)
        rw [Real.artanh_zero] at h
        exact h.mp hpos
      have hd2pos : 0 < (d.2 : ℝ) := by
        rw [hxdef] at hxpos
        have : 0 < P.r * (d.2 : ℝ) := (div_pos_iff_of_pos_right hd1).mp hxpos
        nlinarith [hr]
      have hd2posZ : 0 < d.2 := by exact_mod_cast hd2pos
      have hd2ge : 1 ≤ d.2 := by omega
      have habs : |(d.2 : ℝ)| = (d.2 : ℝ) := abs_of_pos hd2pos
      rw [habs] at hch
      exact ⟨hd2ge, hch, hpos⟩
  unfold IsReduced TwistedOpen.vartheta TwistedOpen3.Setup.Reduced Primitive TwistedOpen3.primitive
  have hprim : Nat.Coprime d.1.natAbs d.2.natAbs ↔ Int.gcd d.1 d.2 = 1 := by
    rw [Int.gcd_eq_natAbs, Nat.coprime_iff_gcd_eq_one]
  rw [hrap, hΔ, ← hch, ← hprim]
  constructor
  · rintro ⟨h1, h2, hp, h3, h4⟩
    exact ⟨hp, (hcore.mp ⟨h1, h2, h3⟩).1, h3, h4⟩
  · rintro ⟨hp, hch', h3, h4⟩
    obtain ⟨h1, h2, _⟩ := hcore.mpr ⟨hch', h3⟩
    exact ⟨h1, h2, hp, h3, h4⟩


/-! ## `W`, `H` and the weights in the two models -/

lemma tsum_subtype_set {β α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (p : β → Prop) (f : β → α) :
    (∑' x : {x // p x}, f x.1) = ∑' x : ({x | p x} : Set β), f x.1 := by
  let e : {x // p x} ≃ {x // x ∈ {x | p x}} :=
    Equiv.subtypeEquivRight (fun x : β => Iff.rfl)
  have h := Equiv.tsum_eq e (fun b : ↑{x : β | p x} => f b.1)
  simpa only [e, Equiv.subtypeEquivRight_apply_coe, Equiv.coe_fn_mk] using h

lemma tsum_ite_eq_subtype {β α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {p : β → Prop} [DecidablePred p] (f : β → α) :
    (∑' x : β, if p x then f x else 0) = ∑' x : {x // p x}, f x.1 := by
  rw [tsum_subtype_set p f]
  have h := (tsum_subtype {x : β | p x} f).symm
  convert h using 2
  ext x
  by_cases hp : p x <;> simp [Set.indicator, hp]


lemma wO_natToInt_eq (P : TwistedTorus.PellData) (d : ℕ × ℕ) :
    wO P.r (TwistedTorus.natToInt d) = P.w d := by
  have hQ : TwistedOpen.Q P.r (TwistedTorus.natToInt d) = TwistedTorus.PellData.Q P d := by
    simp [TwistedOpen.Q, TwistedTorus.PellData.Q, TwistedTorus.natToInt, P.r_sq]
  unfold TwistedOpen.wO TwistedTorus.PellData.w
  rw [hQ]

lemma wO_eq_setup_w (P : TwistedTorus.PellData) (d : ℤ × ℤ) :
    wO P.r d = (T7.setupOfPell P).w d := by
  have hQ : TwistedOpen.Q P.r d = (T7.setupOfPell P).Qr d := by
    simp [TwistedOpen.Q, TwistedOpen3.Setup.Qr, T7.setup_r, P.r_sq]
  unfold TwistedOpen.wO TwistedOpen3.Setup.w
  rw [hQ]
  simp [inv_pow]

lemma Winf_eq_W (P : TwistedTorus.PellData) :
    Winf P.r P.Delta = P.W := by
  unfold Winf TwistedTorus.PellData.W
  have hL : (∑' d : ℕ × ℕ, P.rwTerm d) =
      ∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1 := by
    have hsub : (∑' d : {d : ℕ × ℕ // P.Reduced d}, P.w d.1) =
        ∑' d : ({d : ℕ × ℕ | P.Reduced d} : Set (ℕ × ℕ)), P.w d.1 := rfl
    rw [hsub, tsum_subtype {d : ℕ × ℕ | P.Reduced d} (fun d => P.w d)]
    refine tsum_congr (fun d => ?_)
    by_cases hd : P.Reduced d <;> simp [TwistedTorus.PellData.rwTerm, Set.indicator, hd]
  rw [hL]
  let e : {d : ℕ × ℕ // P.Reduced d} ≃ {d : ℤ × ℤ // IsReduced P.r P.Delta d} :=
    (T7.redEquiv P).trans
      (Equiv.subtypeEquivRight (fun d => (isReduced_iff_setupReduced P d).symm))
  rw [← Equiv.tsum_eq e (fun d : {d : ℤ × ℤ // IsReduced P.r P.Delta d} => wO P.r d.1)]
  refine tsum_congr (fun d => ?_)
  simp only [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, Equiv.coe_fn_mk,
    T7.redEquiv]
  exact wO_natToInt_eq P d.1

lemma F_pair_ptR (x : ℝ × ℝ) (n : ℤ × ℤ) :
    TwistedTorus.F (TwistedTorus.pair (ptR x) n) = TwistedOpen.F (dotPt x n) := by
  rw [pair_ptR, ← F_eq_torus]

lemma Hinf_eq_H (P : TwistedTorus.PellData) (x : ℝ × ℝ) :
    Hinf P.r P.Delta x = TwistedTorus.H P (ptR x) := by
  have hH : TwistedTorus.H P (ptR x) =
      ∑' d : {d : ℕ × ℕ // P.Reduced d},
        (P.w d.1 : ℂ) *
          TwistedTorus.F (TwistedTorus.pair (ptR x) (TwistedTorus.natToInt d.1)) := by
    unfold TwistedTorus.H
    have hstep : (∑' d : ℕ × ℕ, TwistedTorus.Hterm P d (ptR x)) =
        ∑' d : ℕ × ℕ, if P.Reduced d then
          (P.w d : ℂ) * TwistedTorus.F (TwistedTorus.pair (ptR x) (TwistedTorus.natToInt d)) else 0 := by
      refine tsum_congr (fun d => ?_)
      by_cases hd : P.Reduced d <;> simp [TwistedTorus.Hterm, hd]
    rw [hstep, ← tsum_ite_eq_subtype (p := fun d : ℕ × ℕ => P.Reduced d)
      (fun d => (P.w d : ℂ) * TwistedTorus.F (TwistedTorus.pair (ptR x) (TwistedTorus.natToInt d)))]
  have hHi : Hinf P.r P.Delta x =
      ∑' d : {d : ℕ × ℕ // P.Reduced d},
        ((P.w d.1 : ℝ) : ℂ) *
          TwistedOpen.F (dotPt x (TwistedTorus.natToInt d.1)) := by
    unfold Hinf
    change (∑' d : {d : ℤ × ℤ // IsReduced P.r P.Delta d},
      ((wO P.r d.1 : ℝ) : ℂ) * TwistedOpen.F (dotPt x d.1)) = _
    let e : {d : ℕ × ℕ // P.Reduced d} ≃ {d : ℤ × ℤ // IsReduced P.r P.Delta d} :=
      (T7.redEquiv P).trans
        (Equiv.subtypeEquivRight (fun d => (isReduced_iff_setupReduced P d).symm))
    rw [← Equiv.tsum_eq e
      (fun d : {d : ℤ × ℤ // IsReduced P.r P.Delta d} =>
        ((wO P.r d.1 : ℝ) : ℂ) * TwistedOpen.F (dotPt x d.1))]
    refine tsum_congr (fun d => ?_)
    simp only [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, Equiv.coe_fn_mk,
      T7.redEquiv]
    rw [wO_natToInt_eq P d.1]
  rw [hHi, hH]
  refine tsum_congr (fun d => ?_)
  rw [F_pair_ptR]


/-! ## The full Birkhoff average `B_K(θ)` in the `TwistedOpen` vocabulary -/

/-- The full Birkhoff average
`B_K(θ) = K⁻¹ ∑_{k<K} Re(H(U^k θ) + H(U^k σθ))` over the infinite reduced family. -/
noncomputable def BKinf (r Δ : ℝ) (D u v : ℤ) (θ : ℝ × ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    ((Hinf r Δ ((Uact D u v)^[k] θ)).re +
      (Hinf r Δ ((Uact D u v)^[k] (sigmaDual θ))).re)

/-- The same finite-family Birkhoff average with the paper's order of `σ` and `U^k`. -/
noncomputable def BKpaper (r : ℝ) (P : Finset Pt) (D u v : ℤ) (θ : ℝ × ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    ((H r P ((Uact D u v)^[k] θ)).re +
      (H r P ((Uact D u v)^[k] (sigmaDual θ))).re)

lemma ptR_Uact (P : TwistedTorus.PellData) (w : ℝ × ℝ) :
    ptR (Uact (P.D : ℤ) P.u P.v w) = TwistedTorus.U P (ptR w) := by
  ext
  · change ((((P.u : ℝ) * w.1 + (P.v : ℝ) * w.2 : ℝ)) : TwistedTorus.AddT) =
      P.u • (w.1 : TwistedTorus.AddT) + P.v • (w.2 : TwistedTorus.AddT)
    rw [AddCircle.coe_add, addT_zsmul_coe, addT_zsmul_coe]
  · change (((((P.D : ℝ) * (P.v : ℝ)) * w.1 + (P.u : ℝ) * w.2 : ℝ)) : TwistedTorus.AddT) =
      ((P.D : ℤ) * P.v) • (w.1 : TwistedTorus.AddT) + P.u • (w.2 : TwistedTorus.AddT)
    rw [AddCircle.coe_add, addT_zsmul_coe, addT_zsmul_coe]
    congr 1
    push_cast
    ring

lemma ptR_Uact_iter (P : TwistedTorus.PellData) (k : ℕ) (θ : ℝ × ℝ) :
    ptR ((Uact (P.D : ℤ) P.u P.v)^[k] θ) = (TwistedTorus.U P)^[k] (ptR θ) := by
  induction k generalizing θ with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ptR_Uact, ih]

lemma ptR_sigmaDual (θ : ℝ × ℝ) :
    ptR (sigmaDual θ) = TwistedTorus.sigT (ptR θ) := by
  ext <;> simp [ptR, sigmaDual, TwistedTorus.sigT]

lemma BKinf_eq_B (P : TwistedTorus.PellData) (θ : ℝ × ℝ) (K : ℕ) :
    BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K = TwistedTorus.B P K (ptR θ) := by
  unfold BKinf TwistedTorus.B
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Hinf_eq_H, Hinf_eq_H, ← Complex.add_re]
  rw [ptR_Uact_iter P k θ, ptR_Uact_iter P k (sigmaDual θ), ptR_sigmaDual]

/-! ## The finite-family identity and the full ladder mean -/

lemma H_re_eq (r : ℝ) (P : Finset Pt) (x : ℝ × ℝ) :
    (H r P x).re = ∑ d ∈ P, wO r d * (F (dotPt x d)).re := by
  unfold H
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Complex.re_ofReal_mul]
  rfl

theorem Sigma_finset_eq (r Δ : ℝ) (D u v : ℤ) (θ : ℝ × ℝ) (P : Finset Pt) (K : ℕ) :
    Sigma r Δ (Mact D u v) sigma P (epsTheta θ) K
      = Δ⁻¹ * BKpaper r P D u v θ K := by
  unfold Sigma BKpaper cO
  have hmain : ∑ d ∈ P, wO r d * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        gO (Mact D u v) sigma (epsTheta θ) d k)
      = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ((H r P ((Uact D u v)^[k] θ)).re +
          (H r P ((Uact D u v)^[k] (sigmaDual θ))).re) := by
    calc ∑ d ∈ P, wO r d * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          gO (Mact D u v) sigma (epsTheta θ) d k)
        = ∑ d ∈ P, (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
            wO r d * gO (Mact D u v) sigma (epsTheta θ) d k := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          have hd : (∑ k ∈ Finset.range K, wO r d * gO (Mact D u v) sigma (epsTheta θ) d k)
              = wO r d * ∑ k ∈ Finset.range K, gO (Mact D u v) sigma (epsTheta θ) d k := by
            rw [Finset.mul_sum]
          rw [hd]
          ring
      _ = (K : ℝ)⁻¹ * ∑ d ∈ P, ∑ k ∈ Finset.range K,
            wO r d * gO (Mact D u v) sigma (epsTheta θ) d k := by
          rw [Finset.mul_sum]
      _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∑ d ∈ P,
            wO r d * gO (Mact D u v) sigma (epsTheta θ) d k := by
          rw [Finset.sum_comm]
      _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
            ((H r P ((Uact D u v)^[k] θ)).re +
              (H r P ((Uact D u v)^[k] (sigmaDual θ))).re) := by
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [H_re_eq, H_re_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [gO_epsTheta_eq]
          ring
  rw [hmain]

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

/-! ## The ladder mean in the two models -/

lemma setup_Mact_eq (P : TwistedTorus.PellData) (n : ℤ × ℤ) :
    (T7.setupOfPell P).Mact n = Mact (P.D : ℤ) P.u P.v n := by
  simp [T7.setupOfPell, TwistedOpen3.Setup.Mact, TwistedOpen.Mact]

lemma setup_Mpow_eq (P : TwistedTorus.PellData) (k : ℕ) (n : ℤ × ℤ) :
    (T7.setupOfPell P).Mpow k n = (Mact (P.D : ℤ) P.u P.v)^[k] n := by
  unfold TwistedOpen3.Setup.Mpow
  have h : (T7.setupOfPell P).Mact = Mact (P.D : ℤ) P.u P.v := funext (setup_Mact_eq P)
  rw [h]

lemma gO_eq_setup_g (P : TwistedTorus.PellData) {ε : Twist}
    (hε : TwistedOpen3.IsBoundedTwist ε) (d : ℤ × ℤ) (k : ℕ) :
    gO (Mact (P.D : ℤ) P.u P.v) sigma ε d k = (T7.setupOfPell P).g ε d k := by
  have hsum : Summable (fun m : ℕ =>
      ((m : ℝ) ^ (-6 : ℤ)) *
        (ε (TwistedOpen3.scale (m : ℤ) ((T7.setupOfPell P).Mpow k d)) +
         ε (TwistedOpen3.scale (m : ℤ) (TwistedOpen3.sig ((T7.setupOfPell P).Mpow k d))))) :=
    (T7.setupOfPell P).summable_g_term hε d k
  have hS : (T7.setupOfPell P).g ε d k = ∑' m : ℕ,
      ((m : ℝ) ^ (-6 : ℤ)) *
        (ε (TwistedOpen3.scale (m : ℤ) ((T7.setupOfPell P).Mpow k d)) +
         ε (TwistedOpen3.scale (m : ℤ) (TwistedOpen3.sig ((T7.setupOfPell P).Mpow k d)))) := rfl
  rw [hS, hsum.tsum_eq_zero_add]
  have h0 : (((0 : ℕ) : ℝ) ^ (-6 : ℤ)) = 0 := by simp
  simp only [h0, zero_mul, zero_add]
  unfold TwistedOpen.gO
  refine tsum_congr (fun m => ?_)
  rw [setup_Mpow_eq P k d]
  simp only [TwistedOpen3.scale, TwistedOpen3.sig, TwistedOpen.rayPoint, TwistedOpen.sigma]

lemma cO_eq_setup_c (P : TwistedTorus.PellData) {ε : Twist}
    (hε : TwistedOpen3.IsBoundedTwist ε) (d : ℤ × ℤ) (K : ℕ) :
    cO (Mact (P.D : ℤ) P.u P.v) sigma ε d K = (T7.setupOfPell P).c ε d K := by
  unfold TwistedOpen.cO TwistedOpen3.Setup.c
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact gO_eq_setup_g P hε d k

/-- The full ladder mean `Σ_ε(K) = Δ⁻¹ ∑_O w_O c_O(K)` over the infinite reduced family. -/
noncomputable def Sigmainf (r Δ : ℝ) (D u v : ℤ) (ε : Twist) (K : ℕ) : ℝ :=
  Δ⁻¹ * ∑' d : {d : Pt // IsReduced r Δ d},
    wO r d.1 * cO (Mact D u v) sigma ε d.1 K

lemma Sigmainf_eq_Sigma (P : TwistedTorus.PellData) {ε : Twist}
    (hε : TwistedOpen3.IsBoundedTwist ε) (K : ℕ) :
    Sigmainf P.r P.Delta (P.D : ℤ) P.u P.v ε K = TwistedTorus.Sigma P ε K := by
  rw [T7.Sigma_eq_SigmaEps P ε K]
  unfold Sigmainf TwistedOpen3.Setup.SigmaEps
  rw [T7.setup_Delta P]
  congr 1
  let e : {d : ℤ × ℤ // IsReduced P.r P.Delta d} ≃
      {d : ℤ × ℤ // (T7.setupOfPell P).Reduced d} :=
    Equiv.subtypeEquivRight (fun d => isReduced_iff_setupReduced P d)
  rw [← Equiv.tsum_eq e (fun d : {d : ℤ × ℤ // (T7.setupOfPell P).Reduced d} =>
      (T7.setupOfPell P).w d.1 * (T7.setupOfPell P).c ε d.1 K)]
  refine tsum_congr (fun d => ?_)
  simp only [e, Equiv.subtypeEquivRight_apply_coe]
  rw [wO_eq_setup_w, cO_eq_setup_c P hε]

lemma isBoundedTwist_of_BoundedTwist {ε : Twist} (h : BoundedTwist ε) :
    TwistedOpen3.IsBoundedTwist ε := by
  obtain ⟨C, -, hC⟩ := h
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hC n

lemma epsTheta_bounded (θ : ℝ × ℝ) : BoundedTwist (epsTheta θ) := by
  refine ⟨1, by norm_num, fun n => ?_⟩
  rw [epsTheta_re_eq]
  exact Real.abs_cos_le_one _

/-- **Corollary `cor:dual`, displayed identity** for the full reduced family:
`Σ_{ε_θ}(K) = Δ⁻¹ B_K(θ)`. -/
theorem SigmaInf_eq (P : TwistedTorus.PellData) (θ : ℝ × ℝ) (K : ℕ) :
    Sigmainf P.r P.Delta (P.D : ℤ) P.u P.v (epsTheta θ) K
      = P.Delta⁻¹ * BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K := by
  rw [Sigmainf_eq_Sigma P (isBoundedTwist_of_BoundedTwist (epsTheta_bounded θ)) K,
    BKinf_eq_B, epsTheta_eq_varepsilonTorus]
  exact TwistedTorus.Sigma_varepsilonTorus_eq P (ptR θ) K

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

lemma zeta6_eq_Z6 : zeta6 = TwistedOpen3.Setup.Z6 := by
  rw [zeta6_eq_torus]
  rfl

lemma riemannZeta_six_eq : riemannZeta (6 : ℂ) = (zeta6 : ℂ) := by
  change riemannZeta ((6 : ℕ) : ℂ) = (zeta6 : ℂ)
  rw [zeta_nat_eq_tsum_of_gt_one (k := 6) (by norm_num)]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ 6) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) ^ 6)⁻¹) h (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
      simp [one_div]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add]
  rw [zeta6, Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  push_cast
  rw [one_div]

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

/-! ## `H(0) = ζ(6) W` and `a_η(1) = 2 ζ(6) W / Δ` -/

/-- `H(0) = ζ(6) W` in the `TwistedOpen` vocabulary. -/
noncomputable def H0 (r Δ : ℝ) : ℝ := zeta6 * Winf r Δ

/-- The untwisted amplitude `a_η(1) = 2 ζ(6) W / Δ`. -/
noncomputable def aEta1 (r Δ : ℝ) : ℝ := 2 * H0 r Δ / Δ

/-- The normalised amplitude `ρ(ε) = a_η(ε)/a_η(1)`, when the amplitude exists. -/
noncomputable def rhoVal (r Δ : ℝ) (ε : Twist) : ℝ := by
  classical
  exact if h : ∃ L, HasAmplitude r ε L then Classical.choose h / aEta1 r Δ else 0

lemma Winf_eq_setupW (P : TwistedTorus.PellData) :
    Winf P.r P.Delta = (T7.setupOfPell P).W := by
  unfold Winf TwistedOpen3.Setup.W
  let e : {d : ℤ × ℤ // IsReduced P.r P.Delta d} ≃
      {d : ℤ × ℤ // (T7.setupOfPell P).Reduced d} :=
    Equiv.subtypeEquivRight (fun d => isReduced_iff_setupReduced P d)
  rw [← Equiv.tsum_eq e (fun d : {d : ℤ × ℤ // (T7.setupOfPell P).Reduced d} =>
      (T7.setupOfPell P).w d.1)]
  refine tsum_congr (fun d => ?_)
  simp only [e, Equiv.subtypeEquivRight_apply_coe]
  exact wO_eq_setup_w P d.1

lemma W_eq_setupW (P : TwistedTorus.PellData) :
    P.W = (T7.setupOfPell P).W := by
  rw [← Winf_eq_W P, Winf_eq_setupW P]

lemma H0_eq (P : TwistedTorus.PellData) :
    H0 P.r P.Delta = zeta6 * P.W := by
  unfold H0
  rw [Winf_eq_W]

lemma Hinf_zero_eq (P : TwistedTorus.PellData) :
    Hinf P.r P.Delta 0 = (H0 P.r P.Delta : ℂ) := by
  change Hinf P.r P.Delta (0, 0) = (H0 P.r P.Delta : ℂ)
  have h := Hinf_zero P.r P.Delta
  rw [h, H0, riemannZeta_six_eq]
  push_cast
  ring

lemma aEta1_eq (P : TwistedTorus.PellData) :
    aEta1 P.r P.Delta = 2 * H0 P.r P.Delta / P.Delta := rfl

lemma aEta1_eq_zeta6W (P : TwistedTorus.PellData) :
    aEta1 P.r P.Delta = 2 * zeta6 * P.W / P.Delta := by
  unfold aEta1 H0
  rw [Winf_eq_W, mul_assoc]

lemma aEta1_pos (P : TwistedTorus.PellData) : 0 < aEta1 P.r P.Delta := by
  unfold aEta1 H0
  have hz : 0 < zeta6 := by
    rw [zeta6_eq_torus]
    exact TwistedTorus.zeta6_pos
  have hW : 0 < Winf P.r P.Delta := by
    rw [Winf_eq_W]
    exact P.W_pos
  have hΔ := TwistedTorus.Delta_pos P
  positivity

/-! ## The constant twist `1` -/

lemma setup_g_one (S : TwistedOpen3.Setup) (d : ℤ × ℤ) (k : ℕ) :
    S.g (fun _ : ℤ × ℤ => (1 : ℝ)) d k = 2 * TwistedOpen3.Setup.Z6 := by
  unfold TwistedOpen3.Setup.g TwistedOpen3.Setup.Z6
  simp_rw [show ∀ m : ℕ, (m : ℝ) ^ (-6 : ℤ) * ((1 : ℝ) + 1) =
      (2 : ℝ) * ((m : ℝ) ^ (-6 : ℤ)) by intro m; ring]
  rw [tsum_mul_left]

lemma setup_G_one (S : TwistedOpen3.Setup) (k : ℕ) :
    S.G (fun _ : ℤ × ℤ => (1 : ℝ)) k = 2 * TwistedOpen3.Setup.Z6 * S.W := by
  unfold TwistedOpen3.Setup.G TwistedOpen3.Setup.W
  rw [← tsum_mul_left]
  refine tsum_congr (fun d => ?_)
  rw [setup_g_one S d.1 k]
  ring

lemma setup_CesaroG_one (S : TwistedOpen3.Setup) {K : ℕ} (hK : 1 ≤ K) :
    T7.CesaroG S (fun _ : ℤ × ℤ => (1 : ℝ)) K = 2 * TwistedOpen3.Setup.Z6 * S.W := by
  unfold T7.CesaroG
  simp_rw [setup_G_one S]
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hK0]

lemma tendsto_CesaroG_one (S : TwistedOpen3.Setup) :
    Tendsto (T7.CesaroG S (fun _ : ℤ × ℤ => (1 : ℝ))) atTop
      (𝓝 (2 * TwistedOpen3.Setup.Z6 * S.W)) := by
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := 2 * TwistedOpen3.Setup.Z6 * S.W))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with K hK
  exact (setup_CesaroG_one S hK).symm

/-- The untwisted amplitude `a_η(1) = 2ζ(6)W/Δ`. -/
theorem hasAmplitude_one (P : TwistedTorus.PellData) :
    HasAmplitude P.r (fun _ : ℤ × ℤ => (1 : ℝ)) (aEta1 P.r P.Delta) := by
  have hε : TwistedOpen3.IsBoundedTwist (fun _ : ℤ × ℤ => (1 : ℝ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp
  have h := (T7.amplitude_iff_CesaroG (T7.setupOfPell P) hε (aEta1 P.r P.Delta)).mpr ?_
  · unfold HasAmplitude
    simpa only [T7.setup_Phi_eq] using h
  have ha : aEta1 P.r P.Delta * (T7.setupOfPell P).Delta =
      2 * TwistedOpen3.Setup.Z6 * (T7.setupOfPell P).W := by
    unfold aEta1 H0
    rw [T7.setup_Delta, Winf_eq_setupW, zeta6_eq_Z6]
    have hΔ : P.Delta ≠ 0 := ne_of_gt (TwistedTorus.Delta_pos P)
    field_simp [hΔ]
  rw [ha]
  exact tendsto_CesaroG_one (T7.setupOfPell P)

end TwistedOpen


noncomputable section
open Filter Topology MeasureTheory
open scoped BigOperators Topology

namespace TwistedOpen

/-! ## Corollary `cor:dual`: equivalence and limit formulas -/

lemma hasAmplitude_iff_BKinf_tendsto (P : TwistedTorus.PellData) (θ : ℝ × ℝ) (L : ℝ) :
    HasAmplitude P.r (epsTheta θ) L ↔
      Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 (L * P.Delta)) := by
  have hε : TwistedOpen3.IsBoundedTwist (epsTheta θ) :=
    isBoundedTwist_of_BoundedTwist (epsTheta_bounded θ)
  have hPhi : (fun T : ℝ => (T7.setupOfPell P).Phi T (epsTheta θ) / T) =
      (fun T : ℝ => TwistedOpen.Phi P.r T (epsTheta θ) / T) := by
    funext T
    rw [T7.setup_Phi_eq]
  have h1 : HasAmplitude P.r (epsTheta θ) L ↔
      Tendsto (fun T : ℝ => (T7.setupOfPell P).Phi T (epsTheta θ) / T) atTop (𝓝 L) := by
    unfold HasAmplitude
    rw [← hPhi]
  rw [h1, T7.amplitude_iff_CesaroG (T7.setupOfPell P) hε L]
  have hC : (fun K : ℕ => T7.CesaroG (T7.setupOfPell P) (epsTheta θ) K) =
      (fun K : ℕ => BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K) := by
    funext K
    rw [epsTheta_eq_varepsilonTorus θ, ← T7.B_eq_CesaroG P (ptR θ) K, ← BKinf_eq_B P θ K]
  change Tendsto (fun K : ℕ => T7.CesaroG (T7.setupOfPell P) (epsTheta θ) K) atTop
      (𝓝 (L * (T7.setupOfPell P).Delta)) ↔
    Tendsto (fun K : ℕ => BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K) atTop
      (𝓝 (L * P.Delta))
  rw [hC, T7.setup_Delta P]

/-- The equivalence `a_η(ε_θ)` exists iff `B_K(θ)` converges. -/
theorem exists_hasAmplitude_iff_BKinf (P : TwistedTorus.PellData) (θ : ℝ × ℝ) :
    (∃ L : ℝ, HasAmplitude P.r (epsTheta θ) L) ↔
      ∃ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L * P.Delta, (hasAmplitude_iff_BKinf_tendsto P θ L).mp hL⟩
  · rintro ⟨c, hc⟩
    have hΔ : P.Delta ≠ 0 := ne_of_gt (TwistedTorus.Delta_pos P)
    refine ⟨c / P.Delta, ?_⟩
    apply (hasAmplitude_iff_BKinf_tendsto P θ (c / P.Delta)).mpr
    have : c / P.Delta * P.Delta = c := div_mul_cancel₀ c hΔ
    rwa [this]

/-- `a_η(ε_θ) = Δ⁻¹ lim_K B_K(θ)`. -/
theorem hasAmplitude_of_tendsto_BKinf (P : TwistedTorus.PellData) (θ : ℝ × ℝ) {c : ℝ}
    (h : Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)) :
    HasAmplitude P.r (epsTheta θ) (P.Delta⁻¹ * c) := by
  have hΔ : P.Delta ≠ 0 := ne_of_gt (TwistedTorus.Delta_pos P)
  apply (hasAmplitude_iff_BKinf_tendsto P θ (P.Delta⁻¹ * c)).mpr
  have : P.Delta⁻¹ * c * P.Delta = c := by field_simp
  rwa [this]

/-- Conversely, if `a_η(ε_θ) = L` then `B_K(θ) → L Δ`. -/
theorem tendsto_BKinf_of_hasAmplitude (P : TwistedTorus.PellData) (θ : ℝ × ℝ) {L : ℝ}
    (h : HasAmplitude P.r (epsTheta θ) L) :
    Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 (L * P.Delta)) :=
  (hasAmplitude_iff_BKinf_tendsto P θ L).mp h

/-- `ρ(ε_θ) = (2H(0))⁻¹ lim_K B_K(θ)`. -/
theorem rhoVal_epsTheta (P : TwistedTorus.PellData) (θ : ℝ × ℝ) {c : ℝ}
    (h : Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)) :
    rhoVal P.r P.Delta (epsTheta θ) = (2 * H0 P.r P.Delta)⁻¹ * c := by
  have hex : ∃ L : ℝ, HasAmplitude P.r (epsTheta θ) L :=
    (exists_hasAmplitude_iff_BKinf P θ).mpr ⟨c, h⟩
  have hL : HasAmplitude P.r (epsTheta θ) (P.Delta⁻¹ * c) :=
    hasAmplitude_of_tendsto_BKinf P θ h
  have hchoose : HasAmplitude P.r (epsTheta θ) (Classical.choose hex) :=
    Classical.choose_spec hex
  have huniq : Classical.choose hex = P.Delta⁻¹ * c := by
    exact tendsto_nhds_unique hchoose hL
  unfold rhoVal
  rw [dif_pos hex, huniq]
  unfold aEta1 H0
  have hΔ : P.Delta ≠ 0 := ne_of_gt (TwistedTorus.Delta_pos P)
  have hW : Winf P.r P.Delta ≠ 0 := by
    rw [Winf_eq_W]
    exact ne_of_gt P.W_pos
  have hZ : zeta6 ≠ 0 := by
    rw [zeta6_eq_torus]
    exact ne_of_gt TwistedTorus.zeta6_pos
  field_simp

/-- **Corollary `cor:dual`** bundled: the identity, the equivalence, the two limit
formulas, `H(0) = ζ(6) W`, and `a_η(1) = 2 ζ(6) W / Δ`. -/
theorem cor_dual (P : TwistedTorus.PellData) (θ : ℝ × ℝ) :
    (∀ K : ℕ, Sigmainf P.r P.Delta (P.D : ℤ) P.u P.v (epsTheta θ) K
        = P.Delta⁻¹ * BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K) ∧
    ((∃ L : ℝ, HasAmplitude P.r (epsTheta θ) L) ↔
        ∃ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)) ∧
    (∀ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c) →
        HasAmplitude P.r (epsTheta θ) (P.Delta⁻¹ * c)) ∧
    (∀ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c) →
        rhoVal P.r P.Delta (epsTheta θ) = (2 * H0 P.r P.Delta)⁻¹ * c) ∧
    Hinf P.r P.Delta 0 = (H0 P.r P.Delta : ℂ) ∧
    H0 P.r P.Delta = zeta6 * P.W ∧
    HasAmplitude P.r (fun _ : ℤ × ℤ => (1 : ℝ)) (2 * zeta6 * P.W / P.Delta) := by
  refine ⟨SigmaInf_eq P θ, exists_hasAmplitude_iff_BKinf P θ,
    fun c hc => hasAmplitude_of_tendsto_BKinf P θ hc,
    fun c hc => rhoVal_epsTheta P θ hc, Hinf_zero_eq P, H0_eq P, ?_⟩
  rw [← aEta1_eq_zeta6W P]
  exact hasAmplitude_one P


/-! ## The finite-family value `H(0) = ζ(6) W` -/

lemma H_zero_finite (r : ℝ) (P : Finset Pt) :
    H r P 0 = ((zeta6 * Wsum r P : ℝ) : ℂ) := by
  unfold H Wsum
  have h0 : ∀ d : Pt, (0 : ℝ × ℝ).1 * (d.1 : ℝ) + (0 : ℝ × ℝ).2 * (d.2 : ℝ) = 0 := by
    intro d; simp
  simp only [h0]
  rw [F_zero_zeta6, ← Finset.sum_mul, ← Complex.ofReal_sum]
  push_cast
  ring


/-- `ε_θ ∈ S` iff `B_K(θ)` converges. -/
theorem epsTheta_mem_S_iff (P : TwistedTorus.PellData) (θ : ℝ × ℝ) :
    epsTheta θ ∈ S P.r ↔
      ∃ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c) :=
  exists_hasAmplitude_iff_BKinf P θ

end TwistedOpen

/-! ## Axiom audit -/

#print axioms TwistedOpen.cor_dual
#print axioms TwistedOpen.SigmaInf_eq
#print axioms TwistedOpen.Sigma_finset_eq
#print axioms TwistedOpen.epsTheta_mem_S_iff
#print axioms TwistedOpen.exists_hasAmplitude_iff_BKinf
#print axioms TwistedOpen.hasAmplitude_of_tendsto_BKinf
#print axioms TwistedOpen.tendsto_BKinf_of_hasAmplitude
#print axioms TwistedOpen.rhoVal_epsTheta
#print axioms TwistedOpen.Hinf_zero_eq
#print axioms TwistedOpen.hasAmplitude_one
#print axioms TwistedOpen.H_zero_finite
#print axioms TwistedTorus.Sigma_varepsilonTorus_eq
#print axioms T7.amplitude_iff_CesaroG
#print axioms T7.B_eq_CesaroG
