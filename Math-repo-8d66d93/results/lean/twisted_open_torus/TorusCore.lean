import Mathlib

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
