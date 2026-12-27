import Mathlib

set_option maxHeartbeats 800000

/-!
# Rung reduction at an irrational ratio (Theorem 8.1 / `thm:rung` + `cor:rungS`)

Self-contained formalisation of the rung reduction in
`results/tex/twisted-open.tex` §8, for bounded twists `ε : ℤ² → ℝ`.
We copy the definitions of `Q`, `Chamber`, `vartheta`, `Phi`, `HasAmplitude`, `S`,
`BoundedTwist` from `results/lean/twisted_open_defs.lean` (local imports are not
available to `lean`).
-/

open scoped BigOperators Topology
open Filter

namespace TwistedOpen

/-! ## Shared definitions copied from `twisted_open_defs.lean` -/

abbrev Pt := ℤ × ℤ

abbrev Twist := Pt → ℝ

/-- `Q_r(n) = n₄² − r² n₀²`. -/
noncomputable def Q (r : ℝ) (n : Pt) : ℝ :=
  (n.1 : ℝ) ^ 2 - r ^ 2 * (n.2 : ℝ) ^ 2

/-- The chamber `C = {n : n₄ > r |n₀|}`. -/
def Chamber (r : ℝ) (n : Pt) : Prop :=
  r * |(n.2 : ℝ)| < (n.1 : ℝ)

/-- The rapidity `ϑ(n) = artanh(r n₀ / n₄)`. -/
noncomputable def vartheta (r : ℝ) (n : Pt) : ℝ :=
  Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ))

/-- Indicator form of the twisted chamber sum. -/
noncomputable def Phi (r T : ℝ) (ε : Twist) : ℝ := by
  classical
  exact ∑' n : Pt,
    if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0

/-- `a_η(ε) = L`: the limit `Φ_C(T; ε)/T → L`. -/
noncomputable def HasAmplitude (r : ℝ) (ε : Twist) (L : ℝ) : Prop :=
  Tendsto (fun T : ℝ => Phi r T ε / T) atTop (𝓝 L)

/-- The convergence class `S`. -/
def S (r : ℝ) : Set Twist :=
  {ε | ∃ L : ℝ, HasAmplitude r ε L}

/-- A bounded twist: `|ε(n)| ≤ C` for all `n`. -/
def BoundedTwist (ε : Twist) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Pt, |ε n| ≤ C

/-- The sup norm of a twist, used in the paper's bound. -/
noncomputable def supNorm (ε : Twist) : ℝ :=
  sSup (Set.range fun n : Pt => |ε n|)

lemma norm_nonneg_of_bounded {ε : Twist} (hε : BoundedTwist ε) : 0 ≤ supNorm ε := by
  obtain ⟨C, hC0, hC⟩ := hε
  exact le_csSup ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩ ⟨(0, 0), rfl⟩ |> le_trans (abs_nonneg _)

lemma abs_le_supNorm {ε : Twist} (hε : BoundedTwist ε) (n : Pt) : |ε n| ≤ supNorm ε := by
  obtain ⟨C, hC0, hC⟩ := hε
  exact le_csSup ⟨C, by rintro _ ⟨m, rfl⟩; exact hC m⟩ ⟨n, rfl⟩

lemma supNorm_le_of_bound {ε : Twist} {C : ℝ} (hC : ∀ n : Pt, |ε n| ≤ C) :
    supNorm ε ≤ C := by
  exact csSup_le ⟨|ε (0, 0)|, ⟨(0, 0), rfl⟩⟩ (by rintro _ ⟨n, rfl⟩; exact hC n)

/-! ## The rung data -/

/-- `Q_r(p,q)` with natural-number coordinates. -/
def Qnat (r : ℝ) (p q : ℕ) : ℝ := (p : ℝ) ^ 2 - r ^ 2 * (q : ℝ) ^ 2

lemma Qnat_eq_Q (r : ℝ) (p q : ℕ) :
    Q r ((p : ℤ), (q : ℤ)) = Qnat r p q := by
  simp [Q, Qnat]

/-- `⌈q r⌉` as a natural number. -/
noncomputable def pCeil (r : ℝ) (q : ℕ) : ℕ := ⌈r * (q : ℝ)⌉₊

/-- `⌊q r⌋ + 1` as a natural number. -/
noncomputable def pFloorSucc (r : ℝ) (q : ℕ) : ℕ := ⌊r * (q : ℝ)⌋₊ + 1

/-- The distance `δ_q = p_q − q r`. -/
def delta (r : ℝ) (pfun : ℕ → ℕ) (q : ℕ) : ℝ :=
  (pfun q : ℝ) - r * (q : ℝ)

/-- The rung weight `W_q = (δ_q (2 r q + δ_q))^{-3}`. -/
noncomputable def rungW (r : ℝ) (pfun : ℕ → ℕ) (q : ℕ) : ℝ :=
  (delta r pfun q * (2 * r * (q : ℝ) + delta r pfun q))⁻¹ ^ 3

/-- The rung rapidity `T_q = artanh(r q / p_q)`. -/
noncomputable def rungT (r : ℝ) (pfun : ℕ → ℕ) (q : ℕ) : ℝ :=
  Real.artanh (r * (q : ℝ) / (pfun q : ℝ))

/-- The axis term `A_ε = ∑_{n₄ ≥ 1} ε(n₄,0) n₄^{-6}`. -/
noncomputable def axisSum (ε : Twist) : ℝ :=
  ∑' m : ℕ, ε (((m + 1 : ℕ) : ℤ), 0) * (((m + 1 : ℕ) : ℝ)⁻¹) ^ 6

/-- The rung contribution `L_ε(T) = ∑_{q ≥ 1} [ε(p_q,q)+ε(p_q,−q)] W_q 1{T_q < T}`. -/
noncomputable def Lfun (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ) : ℝ :=
  ∑' q : ℕ,
    if rungT r pfun (q + 1) < T then
      (ε (((pfun (q + 1) : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)) +
        ε (((pfun (q + 1) : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) *
        rungW r pfun (q + 1)
    else 0

/-- The index `p_q + j` for `q ≥ 1` (indexed by `q : ℕ` meaning `q+1`) and `j ≥ 1`
(indexed by `j : ℕ` meaning `j+1`). -/
def rungP (pfun : ℕ → ℕ) (q j : ℕ) : ℕ := pfun (q + 1) + (j + 1)

/-- The rapidity condition for the `j`-th point above the `q`-th rung. -/
noncomputable def remCond (r : ℝ) (pfun : ℕ → ℕ) (T : ℝ) (q j : ℕ) : Prop :=
  Real.artanh (r * ((q + 1 : ℕ) : ℝ) / (rungP pfun q j : ℝ)) < T

/-- The weight `Q_r(p_q+j,q)^{-3}` of a remainder point. -/
noncomputable def remW (r : ℝ) (pfun : ℕ → ℕ) (q j : ℕ) : ℝ :=
  (Qnat r (rungP pfun q j) (q + 1))⁻¹ ^ 3

/-- The remainder term `R(T; ε)`. -/
noncomputable def Rfun (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ) : ℝ := by
  classical
  exact ∑' q : ℕ, ∑' j : ℕ,
    if remCond r pfun T q j then
      (ε (((rungP pfun q j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)) +
        ε (((rungP pfun q j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) *
        remW r pfun q j
    else 0

/-- The full remainder sum `R_∞(ε)`. -/
noncomputable def Rinf (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) : ℝ :=
  ∑' q : ℕ, ∑' j : ℕ,
    (ε (((rungP pfun q j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)) +
      ε (((rungP pfun q j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) *
      remW r pfun q j

/-- `B(T;r) = 2 ∑_{q,j≥1, artanh(rq/(p_q+j)) < T} Q_r(p_q+j,q)^{-3}`. -/
noncomputable def BT (r : ℝ) (pfun : ℕ → ℕ) (T : ℝ) : ℝ := by
  classical
  exact 2 * ∑' q : ℕ, ∑' j : ℕ,
    if remCond r pfun T q j then remW r pfun q j else 0

/-- `B(r) = 2 ∑_{q,j≥1} Q_r(p_q+j,q)^{-3}`. -/
noncomputable def Binf (r : ℝ) (pfun : ℕ → ℕ) : ℝ :=
  2 * ∑' q : ℕ, ∑' j : ℕ, remW r pfun q j

/-- `ζ(3)` as the `p`-series `∑_{n≥1} n^{-3}`. -/
noncomputable def zeta3 : ℝ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ 3

/-- The hypothesis on `p_q`: `r q < p_q ≤ r q + 1` for every `q ≥ 1`. -/
def RungHyp (r : ℝ) (pfun : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → r * (q : ℝ) < (pfun q : ℝ) ∧ (pfun q : ℝ) ≤ r * (q : ℝ) + 1

end TwistedOpen

namespace TwistedOpen

/-! ## Elementary properties of `pCeil`, `pFloorSucc` and `delta` -/

lemma lt_pCeil {r : ℝ} (hirr : Irrational r) {q : ℕ} (hq : 0 < q) :
    r * (q : ℝ) < (pCeil r q : ℝ) := by
  unfold pCeil
  rcases lt_or_eq_of_le (Nat.le_ceil (r * (q : ℝ))) with h | h
  · exact h
  · exfalso
    have hq0 : ((q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have heq : r = ((⌈r * (q : ℝ)⌉₊ : ℚ) : ℝ) / ((q : ℚ) : ℝ) := by
      rw [eq_div_iff hq0]
      push_cast
      linarith [h]
    exact hirr.ne_rat ((⌈r * (q : ℝ)⌉₊ : ℚ) / (q : ℚ)) (by push_cast; exact heq)

lemma pCeil_le_add_one {r : ℝ} (hr : 0 < r) (q : ℕ) :
    (pCeil r q : ℝ) ≤ r * (q : ℝ) + 1 := by
  unfold pCeil
  have h := Nat.ceil_lt_add_one (a := r * (q : ℝ)) (by positivity)
  linarith

lemma pFloorSucc_gt (r : ℝ) (q : ℕ) :
    r * (q : ℝ) < (pFloorSucc r q : ℝ) := by
  unfold pFloorSucc
  have h := Nat.lt_floor_add_one (r * (q : ℝ))
  push_cast
  linarith

lemma pFloorSucc_le {r : ℝ} (hr : 0 < r) (q : ℕ) :
    (pFloorSucc r q : ℝ) ≤ r * (q : ℝ) + 1 := by
  unfold pFloorSucc
  have h := Nat.floor_le (a := r * (q : ℝ)) (by positivity)
  push_cast
  linarith

lemma rungHyp_pCeil {r : ℝ} (hr : 0 < r) (hirr : Irrational r) :
    RungHyp r (pCeil r) := by
  intro q hq
  exact ⟨lt_pCeil hirr hq, pCeil_le_add_one hr q⟩

lemma rungHyp_pFloorSucc {r : ℝ} (hr : 0 < r) : RungHyp r (pFloorSucc r) := by
  intro q _
  exact ⟨pFloorSucc_gt r q, pFloorSucc_le hr q⟩

lemma delta_pos {r : ℝ} {pfun : ℕ → ℕ} (hp : RungHyp r pfun) {q : ℕ} (hq : 0 < q) :
    0 < delta r pfun q := by
  have := (hp q hq).1
  simp only [delta]
  linarith

lemma delta_le_one {r : ℝ} {pfun : ℕ → ℕ} (hp : RungHyp r pfun) {q : ℕ} (hq : 0 < q) :
    delta r pfun q ≤ 1 := by
  have := (hp q hq).2
  simp only [delta]
  linarith

lemma delta_add (r : ℝ) (pfun : ℕ → ℕ) (q : ℕ) :
    r * (q : ℝ) + delta r pfun q = (pfun q : ℝ) := by
  simp only [delta]; ring

lemma Qnat_factor (r : ℝ) (pfun : ℕ → ℕ) (q j : ℕ) :
    Qnat r (pfun q + j) q =
      (delta r pfun q + (j : ℝ)) * (2 * r * (q : ℝ) + delta r pfun q + (j : ℝ)) := by
  simp only [Qnat, delta]
  push_cast
  ring

lemma Qnat_rung (r : ℝ) (pfun : ℕ → ℕ) (q : ℕ) :
    Qnat r (pfun q) q =
      delta r pfun q * (2 * r * (q : ℝ) + delta r pfun q) := by
  have h := Qnat_factor r pfun q 0
  simpa using h

lemma rungP_eq (pfun : ℕ → ℕ) (q j : ℕ) :
    rungP pfun q j = pfun (q + 1) + (j + 1) := rfl

lemma Qnat_rungP_factor (r : ℝ) (pfun : ℕ → ℕ) (q j : ℕ) :
    Qnat r (rungP pfun q j) (q + 1) =
      (delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ)) *
        (2 * r * ((q + 1 : ℕ) : ℝ) + delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ)) := by
  rw [rungP_eq]
  exact Qnat_factor r pfun (q + 1) (j + 1)

end TwistedOpen

namespace TwistedOpen

/-! ## Summability of the chamber series -/

lemma summable_inv_one_add_sq_nat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  rw [← summable_nat_add_iff 1]
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simpa using (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num : 1 < 2)
  have htail : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)).mpr hbase
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) htail
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
  exact inv_anti₀ hpos hle

lemma summable_inv_one_add_sq_int :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_inv_one_add_sq_nat
  · refine (summable_inv_one_add_sq_nat).congr (fun n => ?_)
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq]

lemma summable_majorant_Pt :
    Summable (fun n : ℤ × ℤ =>
      (1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := by
  rw [summable_prod_of_nonneg (f := fun n : ℤ × ℤ =>
    (1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹)]
  · constructor
    · intro p
      have := (summable_inv_one_add_sq_int).mul_left ((1 + (p : ℝ) ^ 2)⁻¹)
      simpa [mul_comm] using this
    · have hinner : (fun x : ℤ => ∑' y : ℤ,
          (1 + (x : ℝ) ^ 2)⁻¹ * (1 + (y : ℝ) ^ 2)⁻¹) =
          fun x : ℤ => (1 + (x : ℝ) ^ 2)⁻¹ * (∑' y : ℤ, (1 + (y : ℝ) ^ 2)⁻¹) := by
        funext x
        rw [tsum_mul_left]
      rw [hinner]
      exact summable_inv_one_add_sq_int.mul_right _
  · intro x
    positivity

/-- Oddness of `artanh` on `(-1,1)`. -/
lemma artanh_neg_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Real.artanh (-x) = - Real.artanh x := by
  have h1 : (-x) ∈ Set.Icc (-1) 1 := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have h2 : x ∈ Set.Icc (-1) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  rw [Real.artanh_eq_half_log h1, Real.artanh_eq_half_log h2]
  have h3 : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div]
    ring_nf
  rw [h3, Real.log_inv]
  ring

lemma abs_vartheta_eq {r : ℝ} (hr : 0 < r) {n : Pt} (hch : Chamber r n) :
    |vartheta r n| = Real.artanh (r * |(n.2 : ℝ)| / (n.1 : ℝ)) := by
  unfold vartheta
  have hp : 0 < (n.1 : ℝ) := by
    have hq : 0 ≤ r * |(n.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
    have := hch
    unfold Chamber at this
    linarith
  have hlt : r * |(n.2 : ℝ)| < (n.1 : ℝ) := by
    simpa [Chamber] using hch
  have hxlt : |r * (n.2 : ℝ) / (n.1 : ℝ)| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hp, div_lt_one hp]
    exact hlt
  have hxmem : r * (n.2 : ℝ) / (n.1 : ℝ) ∈ Set.Ioo (-1) 1 := by
    rw [Set.mem_Ioo]
    exact abs_lt.mp hxlt
  by_cases hq : 0 ≤ (n.2 : ℝ)
  · have hx0 : 0 ≤ r * (n.2 : ℝ) / (n.1 : ℝ) := by positivity
    rw [abs_of_nonneg (Real.artanh_nonneg hx0)]
    have hqabs : |(n.2 : ℝ)| = (n.2 : ℝ) := abs_of_nonneg hq
    rw [hqabs]
  · have hqneg : (n.2 : ℝ) < 0 := lt_of_not_ge hq
    have hnegx_mem : -(r * (n.2 : ℝ) / (n.1 : ℝ)) ∈ Set.Ioo (-1) 1 := by
      have heq : -(r * (n.2 : ℝ) / (n.1 : ℝ)) = r * (-(n.2 : ℝ)) / (n.1 : ℝ) := by ring
      rw [heq, Set.mem_Ioo]
      constructor
      · have hpos : 0 < r * (-(n.2 : ℝ)) / (n.1 : ℝ) := by
          have : 0 < -(n.2 : ℝ) := by linarith
          positivity
        linarith
      · rw [div_lt_one hp]
        have := hlt
        rwa [abs_of_neg hqneg] at this
    have hodd : Real.artanh (r * (n.2 : ℝ) / (n.1 : ℝ)) =
        - Real.artanh (-(r * (n.2 : ℝ) / (n.1 : ℝ))) := by
      simpa using artanh_neg_of_mem hnegx_mem
    have hnonneg : 0 ≤ Real.artanh (-(r * (n.2 : ℝ) / (n.1 : ℝ))) := by
      apply Real.artanh_nonneg
      have hpos : 0 < -(r * (n.2 : ℝ) / (n.1 : ℝ)) := by
        have : 0 < -(n.2 : ℝ) := by linarith
        have : r * (-(n.2 : ℝ)) / (n.1 : ℝ) > 0 := by positivity
        have heq : -(r * (n.2 : ℝ) / (n.1 : ℝ)) = r * (-(n.2 : ℝ)) / (n.1 : ℝ) := by ring
        rw [heq]; exact this
      linarith
    rw [hodd, abs_neg, abs_of_nonneg hnonneg]
    have hqabs : |(n.2 : ℝ)| = -(n.2 : ℝ) := abs_of_neg hqneg
    rw [hqabs]
    congr 1
    ring

end TwistedOpen

namespace TwistedOpen

lemma artanh_lt_imp_ratio_bound {x T : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h : Real.artanh x < T) :
    x < (Real.exp (2 * T) - 1) / (Real.exp (2 * T) + 1) := by
  have hxmem : x ∈ Set.Icc (-1) 1 := ⟨by linarith, le_of_lt hx1⟩
  rw [Real.artanh_eq_half_log hxmem] at h
  have hlog : Real.log ((1 + x) / (1 - x)) < 2 * T := by linarith
  have hypos : 0 < (1 + x) / (1 - x) := by
    apply div_pos
    · linarith
    · linarith
  have hratio : (1 + x) / (1 - x) < Real.exp (2 * T) :=
    (Real.log_lt_iff_lt_exp hypos).mp hlog
  have hden : 0 < 1 - x := by linarith
  have hmul : 1 + x < Real.exp (2 * T) * (1 - x) := by
    have := (div_lt_iff₀ hden).mp hratio
    simpa [mul_comm] using this
  have hden2 : 0 < Real.exp (2 * T) + 1 := by positivity
  rw [lt_div_iff₀ hden2]
  nlinarith [hmul]

/-- Key geometric bound on the chamber: on the rapidity window `|ϑ| < T`,
`Q_r(n) ≥ c_T n₄²` with `c_T = 2/(e^{2T}+1)`. -/
lemma Q_ge_chamber {r T : ℝ} (hr : 0 < r) {n : Pt}
    (hch : Chamber r n) (hrap : |vartheta r n| < T) :
    (2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2 ≤ Q r n := by
  have hp : 0 < (n.1 : ℝ) := by
    have hq : 0 ≤ r * |(n.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
    have := hch
    unfold Chamber at this
    linarith
  have hR : r * |(n.2 : ℝ)| < (n.1 : ℝ) := by simpa [Chamber] using hch
  have hratio0 : 0 ≤ r * |(n.2 : ℝ)| / (n.1 : ℝ) := by positivity
  have hratio1 : r * |(n.2 : ℝ)| / (n.1 : ℝ) < 1 := by
    rw [div_lt_one hp]; exact hR
  have hrap' : Real.artanh (r * |(n.2 : ℝ)| / (n.1 : ℝ)) < T := by
    rwa [← abs_vartheta_eq hr hch]
  have hlt := artanh_lt_imp_ratio_bound hratio0 hratio1 hrap'
  have hE : (0 : ℝ) < Real.exp (2 * T) + 1 := by positivity
  have hcpos : 0 < 2 / (Real.exp (2 * T) + 1) := by positivity
  have hsub : (1 - r * |(n.2 : ℝ)| / (n.1 : ℝ)) * (n.1 : ℝ) =
      (n.1 : ℝ) - r * |(n.2 : ℝ)| := by
    field_simp [hp.ne']
  have h1 : 2 / (Real.exp (2 * T) + 1) ≤ 1 - r * |(n.2 : ℝ)| / (n.1 : ℝ) := by
    have hident : (Real.exp (2 * T) - 1) / (Real.exp (2 * T) + 1) =
        1 - 2 / (Real.exp (2 * T) + 1) := by
      field_simp [hE.ne']
      ring
    rw [hident] at hlt
    linarith
  have hge : (2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ≤
      (n.1 : ℝ) - r * |(n.2 : ℝ)| := by
    calc (2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ)
        ≤ (1 - r * |(n.2 : ℝ)| / (n.1 : ℝ)) * (n.1 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hp.le
      _ = (n.1 : ℝ) - r * |(n.2 : ℝ)| := hsub
  have hfac : Q r n = ((n.1 : ℝ) - r * |(n.2 : ℝ)|) *
      ((n.1 : ℝ) + r * |(n.2 : ℝ)|) := by
    unfold Q
    have hsq : r ^ 2 * (n.2 : ℝ) ^ 2 = (r * |(n.2 : ℝ)|) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hsq]
    ring
  have hsum : (n.1 : ℝ) ≤ (n.1 : ℝ) + r * |(n.2 : ℝ)| := by
    have : 0 ≤ r * |(n.2 : ℝ)| := by positivity
    linarith
  have hnonneg1 : 0 ≤ (n.1 : ℝ) - r * |(n.2 : ℝ)| := by linarith
  calc (2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2
      = ((2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ)) * (n.1 : ℝ) := by ring
    _ ≤ ((n.1 : ℝ) - r * |(n.2 : ℝ)|) * (n.1 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hge hp.le
    _ ≤ ((n.1 : ℝ) - r * |(n.2 : ℝ)|) *
          ((n.1 : ℝ) + r * |(n.2 : ℝ)|) := by
        exact mul_le_mul_of_nonneg_left hsum hnonneg1
    _ = Q r n := hfac.symm


/-- A pointwise majorant for `Q_r(n)^{-3}` on the truncated chamber, summable over
`ℤ²`. -/
lemma Q_inv_cube_le_majorant {r T : ℝ} (hr : 0 < r) {n : Pt}
    (hch : Chamber r n) (hrap : |vartheta r n| < T) :
    (Q r n)⁻¹ ^ 3 ≤
      ((2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3) * (2 * (1 + (r⁻¹) ^ 2)) *
        ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := by
  have hp : 0 < (n.1 : ℝ) := by
    have hq : 0 ≤ r * |(n.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
    have := hch
    unfold Chamber at this
    linarith
  have hp1 : (1 : ℝ) ≤ (n.1 : ℝ) := by
    have hpz : (0 : ℤ) < n.1 := by exact_mod_cast hp
    have hpz1 : (1 : ℤ) ≤ n.1 := by omega
    exact_mod_cast hpz1
  have hp2 : (1 : ℝ) ≤ (n.1 : ℝ) ^ 2 := by nlinarith [hp1]
  have hR : r * |(n.2 : ℝ)| < (n.1 : ℝ) := by simpa [Chamber] using hch
  have hRnonneg : 0 ≤ |(n.2 : ℝ)| := abs_nonneg _
  have hcpos : 0 < 2 / (Real.exp (2 * T) + 1) := by positivity
  have hQge := Q_ge_chamber hr (T := T) hch hrap
  have hcp : 0 < (2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2 := by positivity
  have hQpos : 0 < Q r n := lt_of_lt_of_le hcp hQge
  have hinv : (Q r n)⁻¹ ≤ ((2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ hcp hQge
  have hpow : (Q r n)⁻¹ ^ 3 ≤
      ((2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2)⁻¹ ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hQpos.le) hinv 3
  -- rewrite the right side as `c^{-3} * (n₄^2)^{-3}`
  have halg : ((2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2)⁻¹ ^ 3 =
      (2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3 * (((n.1 : ℝ) ^ 2)⁻¹) ^ 3 := by
    rw [mul_inv]
    ring
  -- bound `|n₀|^2` from the chamber
  have hsq1 : (r * |(n.2 : ℝ)|) ^ 2 < (n.1 : ℝ) ^ 2 := by
    exact pow_lt_pow_left₀ hR (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
  have hsq2 : r ^ 2 * |(n.2 : ℝ)| ^ 2 < (n.1 : ℝ) ^ 2 := by
    simpa [mul_pow] using hsq1
  have hR2 : |(n.2 : ℝ)| ^ 2 < (n.1 : ℝ) ^ 2 / r ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < r ^ 2)]
    linarith
  have hprod : (1 + ((n.1 : ℝ) ^ 2)) * (1 + ((n.2 : ℝ) ^ 2)) ≤
      2 * (1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 4 := by
    have hqsq : (n.2 : ℝ) ^ 2 = |(n.2 : ℝ)| ^ 2 := by rw [sq_abs]
    have hC : 1 + |(n.2 : ℝ)| ^ 2 ≤ (1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 2 := by
      have ha : (1 : ℝ) ≤ (n.1 : ℝ) ^ 2 := hp2
      have hb : |(n.2 : ℝ)| ^ 2 ≤ (n.1 : ℝ) ^ 2 / r ^ 2 := le_of_lt hR2
      have hc : (r⁻¹) ^ 2 * (n.1 : ℝ) ^ 2 = (n.1 : ℝ) ^ 2 / r ^ 2 := by
        field_simp [hr.ne']
      nlinarith [ha, hb, hc]
    have h1 : 1 + (n.1 : ℝ) ^ 2 ≤ 2 * (n.1 : ℝ) ^ 2 := by linarith
    have h2 : 1 + (n.2 : ℝ) ^ 2 = 1 + |(n.2 : ℝ)| ^ 2 := by rw [hqsq]
    rw [h2]
    calc (1 + (n.1 : ℝ) ^ 2) * (1 + |(n.2 : ℝ)| ^ 2)
        ≤ (2 * (n.1 : ℝ) ^ 2) * ((1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 2) := by
          exact mul_le_mul h1 hC (by positivity) (by positivity)
      _ = 2 * (1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 4 := by ring
  have hp4le : (n.1 : ℝ) ^ 4 ≤ (n.1 : ℝ) ^ 6 := by
    have := pow_le_pow_right₀ hp1 (by norm_num : 4 ≤ 6) (a := (n.1 : ℝ))
    exact this
  have hprod2 : (1 + ((n.1 : ℝ) ^ 2)) * (1 + ((n.2 : ℝ) ^ 2)) ≤
      2 * (1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 6 := by
    calc (1 + ((n.1 : ℝ) ^ 2)) * (1 + ((n.2 : ℝ) ^ 2))
        ≤ 2 * (1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 4 := hprod
      _ ≤ 2 * (1 + (r⁻¹) ^ 2) * (n.1 : ℝ) ^ 6 := by
          have hcoef : 0 ≤ 2 * (1 + (r⁻¹) ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_left hp4le hcoef
  have hmaj : (((n.1 : ℝ) ^ 2)⁻¹) ^ 3 ≤
      2 * (1 + (r⁻¹) ^ 2) *
        ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := by
    have hposden : 0 < (1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2) := by positivity
    have hposp : 0 < (n.1 : ℝ) ^ 6 := by positivity
    have hrecip : ((n.1 : ℝ) ^ 6)⁻¹ ≤
        (2 * (1 + (r⁻¹) ^ 2)) * ((1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2))⁻¹ := by
      -- from product ≤ C * p^6 and both positive
      have hCpos : 0 < 2 * (1 + (r⁻¹) ^ 2) := by positivity
      have hle : (1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2) ≤
          (2 * (1 + (r⁻¹) ^ 2)) * (n.1 : ℝ) ^ 6 := hprod2
      have h1 : ((2 * (1 + (r⁻¹) ^ 2)) * (n.1 : ℝ) ^ 6)⁻¹ ≤
          ((1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2))⁻¹ :=
        inv_anti₀ hposden hle
      have h2 : ((2 * (1 + (r⁻¹) ^ 2)) * (n.1 : ℝ) ^ 6)⁻¹ =
          (2 * (1 + (r⁻¹) ^ 2))⁻¹ * ((n.1 : ℝ) ^ 6)⁻¹ := by rw [mul_inv]
      rw [h2] at h1
      have heqC : (2 * (1 + (r⁻¹) ^ 2)) *
          ((2 * (1 + (r⁻¹) ^ 2))⁻¹ * ((n.1 : ℝ) ^ 6)⁻¹) = ((n.1 : ℝ) ^ 6)⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
      calc ((n.1 : ℝ) ^ 6)⁻¹
          = (2 * (1 + (r⁻¹) ^ 2)) * ((2 * (1 + (r⁻¹) ^ 2))⁻¹ * ((n.1 : ℝ) ^ 6)⁻¹) :=
            heqC.symm
        _ ≤ (2 * (1 + (r⁻¹) ^ 2)) *
              ((1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2))⁻¹ := by
            exact mul_le_mul_of_nonneg_left h1 hCpos.le
    have hrewrite : (((n.1 : ℝ) ^ 2)⁻¹) ^ 3 = ((n.1 : ℝ) ^ 6)⁻¹ := by
      rw [inv_pow]
      ring
    rw [hrewrite]
    have hrhs : (1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹ =
        ((1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2))⁻¹ := (mul_inv _ _).symm
    rw [hrhs]
    exact hrecip
  calc (Q r n)⁻¹ ^ 3
      ≤ ((2 / (Real.exp (2 * T) + 1)) * (n.1 : ℝ) ^ 2)⁻¹ ^ 3 := hpow
    _ = (2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3 * (((n.1 : ℝ) ^ 2)⁻¹) ^ 3 := halg
    _ ≤ (2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3 *
          (2 * (1 + (r⁻¹) ^ 2) *
            ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹)) := by
        have hcoef : 0 ≤ (2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left hmaj hcoef
    _ = ((2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3) * (2 * (1 + (r⁻¹) ^ 2)) *
          ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := by ring


/-- The summand of `Phi`, as a function (with a classical decidable instance). -/
noncomputable def PhiTerm (r T : ℝ) (ε : Twist) (n : Pt) : ℝ := by
  classical
  exact if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0

/-- The untwisted chamber weight. -/
noncomputable def chamberWeight (r T : ℝ) (n : Pt) : ℝ := by
  classical
  exact if Chamber r n ∧ |vartheta r n| < T then (Q r n)⁻¹ ^ 3 else 0

lemma Phi_eq_tsum_PhiTerm (r T : ℝ) (ε : Twist) :
    Phi r T ε = ∑' n : Pt, PhiTerm r T ε n := by
  classical
  rfl

/-- The (untwisted) chamber weight is summable on `ℤ²` for every `T` and `r > 0`. -/
lemma summable_chamberWeight {r T : ℝ} (hr : 0 < r) :
    Summable (fun n : Pt => chamberWeight r T n) := by
  classical
  let K : ℝ := (2 / (Real.exp (2 * T) + 1))⁻¹ ^ 3 * (2 * (1 + (r⁻¹) ^ 2))
  have hK : 0 ≤ K := by
    dsimp [K]; positivity
  have hmaj : Summable (fun n : Pt =>
      K * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹)) :=
    summable_majorant_Pt.mul_left K
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · unfold chamberWeight
    by_cases h : Chamber r n ∧ |vartheta r n| < T
    · rw [if_pos h]
      have hq := Q_ge_chamber hr h.1 h.2
      have hp : 0 < (n.1 : ℝ) := by
        have hq0 : 0 ≤ r * |(n.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
        have := h.1; unfold Chamber at this; linarith
      have hQpos : 0 < Q r n := lt_of_lt_of_le (by positivity) hq
      positivity
    · rw [if_neg h]
  · unfold chamberWeight
    by_cases h : Chamber r n ∧ |vartheta r n| < T
    · rw [if_pos h]
      exact Q_inv_cube_le_majorant hr h.1 h.2
    · rw [if_neg h]
      have hprod : 0 ≤ (1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹ := by positivity
      have := mul_nonneg hK hprod
      simpa using this

/-- The twisted summand of `Phi` is absolutely summable for every bounded twist. -/
lemma summable_phi_term {r T : ℝ} (hr : 0 < r) {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun n : Pt => |PhiTerm r T ε n|) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hε
  have hw := summable_chamberWeight (r := r) (T := T) hr
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) (hw.mul_left C)
  unfold PhiTerm chamberWeight
  by_cases h : Chamber r n ∧ |vartheta r n| < T
  · rw [if_pos h, if_pos h, abs_mul]
    have hQpos : 0 < Q r n := by
      have hq := Q_ge_chamber hr h.1 h.2
      have hp : 0 < (n.1 : ℝ) := by
        have hq0 : 0 ≤ r * |(n.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
        have := h.1; unfold Chamber at this; linarith
      exact lt_of_lt_of_le (by positivity) hq
    have hinv : 0 ≤ (Q r n)⁻¹ ^ 3 := by positivity
    calc |ε n| * |(Q r n)⁻¹ ^ 3| = |ε n| * (Q r n)⁻¹ ^ 3 := by rw [abs_of_nonneg hinv]
      _ ≤ C * (Q r n)⁻¹ ^ 3 := by
          exact mul_le_mul_of_nonneg_right (hC n) hinv
  · rw [if_neg h, if_neg h, abs_zero, mul_zero]

lemma summable_phi {r T : ℝ} (hr : 0 < r) {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun n : Pt => PhiTerm r T ε n) :=
  Summable.of_abs (summable_phi_term hr hε)


/-! ## Splitting a summable series over `ℤ²` into axis, positive and negative halves -/

abbrev PtPos := {n : Pt // 0 < n.1}
abbrev SPos := {x : PtPos // 0 < x.1.2}
abbrev SAxis := {x : PtPos // x.1.2 = 0}
abbrev SNeg := {x : PtPos // x.1.2 < 0}

noncomputable def axisEquiv : ℕ ≃ SAxis where
  toFun m := ⟨⟨(((m + 1 : ℕ) : ℤ), 0), by simp⟩, by simp⟩
  invFun x := x.1.1.1.toNat - 1
  left_inv m := by simp
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have hx : 0 < x.1.1.1 := x.1.2
      simp only
      omega
    · have h0 : x.1.1.2 = 0 := x.2
      simp [h0]

/-- The positive quadrant, indexed by `(q, p)` (denominator first, as in the paper). -/
noncomputable def posEquiv : ℕ × ℕ ≃ SPos where
  toFun qp := ⟨⟨(((qp.2 + 1 : ℕ) : ℤ), ((qp.1 + 1 : ℕ) : ℤ)), by simp⟩, by simp⟩
  invFun x := (x.1.1.2.toNat - 1, x.1.1.1.toNat - 1)
  left_inv qp := by
    apply Prod.ext <;> simp
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have hx : 0 < x.1.1.1 := x.1.2
      simp only
      omega
    · have hx : 0 < x.1.1.2 := x.2
      simp only
      omega

/-- The negative quadrant, indexed by `(q, p)`. -/
noncomputable def negEquiv : ℕ × ℕ ≃ SNeg where
  toFun qp := ⟨⟨(((qp.2 + 1 : ℕ) : ℤ), -((qp.1 + 1 : ℕ) : ℤ)), by simp⟩, by
      simp only
      omega⟩
  invFun x := ((-x.1.1.2).toNat - 1, x.1.1.1.toNat - 1)
  left_inv qp := by
    apply Prod.ext <;> simp
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have hx : 0 < x.1.1.1 := x.1.2
      simp only
      omega
    · have hx : x.1.1.2 < 0 := x.2
      simp only
      omega

noncomputable def sumToPtPos : ((SPos ⊕ SAxis) ⊕ SNeg) → PtPos
  | Sum.inl (Sum.inl x) => x
  | Sum.inl (Sum.inr x) => x
  | Sum.inr x => x

noncomputable def ptPosToSum (x : PtPos) : (SPos ⊕ SAxis) ⊕ SNeg := by
  by_cases h0 : x.1.2 = 0
  · exact Sum.inl (Sum.inr ⟨x, h0⟩)
  · by_cases hp : 0 < x.1.2
    · exact Sum.inl (Sum.inl ⟨x, hp⟩)
    · exact Sum.inr ⟨x, by omega⟩

noncomputable def sumEquivPtPos : ((SPos ⊕ SAxis) ⊕ SNeg) ≃ PtPos where
  toFun := sumToPtPos
  invFun := ptPosToSum
  left_inv := by
    intro y
    rcases y with (y | y) | y
    · rcases y with ⟨x, hx⟩
      simp only [sumToPtPos, ptPosToSum]
      by_cases h0 : x.1.2 = 0
      · omega
      · by_cases hp : 0 < x.1.2
        · simp [h0, hp]
        · omega
    · rcases y with ⟨x, hx⟩
      simp only [sumToPtPos, ptPosToSum]
      have : x.1.2 = 0 := hx
      simp [this]
    · rcases y with ⟨x, hx⟩
      simp only [sumToPtPos, ptPosToSum]
      have hn : ¬ 0 < x.1.2 := by omega
      have h0 : ¬ x.1.2 = 0 := by omega
      simp [h0, hn]
  right_inv := by
    intro x
    simp only [sumToPtPos, ptPosToSum]
    by_cases h0 : x.1.2 = 0
    · simp [h0]
    · by_cases hp : 0 < x.1.2
      · simp [h0, hp]
      · simp [h0, hp]

lemma tsum_axis_eq {f : Pt → ℝ} (hf : Summable (fun x : SAxis => f x.1.1)) :
    (∑' x : SAxis, f x.1.1) =
      ∑' m : ℕ, f (((m + 1 : ℕ) : ℤ), 0) := by
  rw [← Equiv.tsum_eq axisEquiv (fun x : SAxis => f x.1.1)]
  rfl

lemma tsum_pos_eq {f : Pt → ℝ} (hf : Summable (fun x : SPos => f x.1.1)) :
    (∑' x : SPos, f x.1.1) =
      ∑' q : ℕ, ∑' p : ℕ, f (((p + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)) := by
  rw [← Equiv.tsum_eq posEquiv (fun x : SPos => f x.1.1)]
  have hpq : Summable (fun pq : ℕ × ℕ => f ((posEquiv pq).1.1)) :=
    (Equiv.summable_iff posEquiv).mpr hf
  rw [Summable.tsum_prod hpq]
  rfl

lemma tsum_neg_eq {f : Pt → ℝ} (hf : Summable (fun x : SNeg => f x.1.1)) :
    (∑' x : SNeg, f x.1.1) =
      ∑' q : ℕ, ∑' p : ℕ, f (((p + 1 : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)) := by
  rw [← Equiv.tsum_eq negEquiv (fun x : SNeg => f x.1.1)]
  have hpq : Summable (fun pq : ℕ × ℕ => f ((negEquiv pq).1.1)) :=
    (Equiv.summable_iff negEquiv).mpr hf
  rw [Summable.tsum_prod hpq]
  rfl

/-- Split a summable series over `ℤ²` whose support lies in `{n₄ > 0}` into its
axis (`n₀ = 0`), positive (`n₀ > 0`) and negative (`n₀ < 0`) parts. -/
lemma tsum_pt_split {f : Pt → ℝ} (hf : Summable (fun n : Pt => |f n|))
    (hpos : ∀ n : Pt, f n ≠ 0 → 0 < n.1) :
    (∑' n : Pt, f n) =
      (∑' m : ℕ, f (((m + 1 : ℕ) : ℤ), 0)) +
      (∑' q : ℕ, ∑' p : ℕ, f (((p + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) +
      (∑' q : ℕ, ∑' p : ℕ, f (((p + 1 : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) := by
  classical
  let g : PtPos → ℝ := fun x => f x.1
  have hsupp : Function.support f ⊆ {n : Pt | 0 < n.1} := by
    intro n hn
    exact hpos n (by simpa [Function.mem_support] using hn)
  have hg : Summable g := Summable.of_abs (hf.comp_injective Subtype.val_injective)
  have hsum1 : (∑' n : Pt, f n) = ∑' x : PtPos, g x :=
    (tsum_subtype_eq_of_support_subset hsupp).symm
  have hgsum : Summable (fun y : ((SPos ⊕ SAxis) ⊕ SNeg) => g (sumEquivPtPos y)) :=
    (Equiv.summable_iff sumEquivPtPos).mpr hg
  have hsum2 : (∑' x : PtPos, g x) =
      ∑' y : ((SPos ⊕ SAxis) ⊕ SNeg), g (sumEquivPtPos y) :=
    (Equiv.tsum_eq sumEquivPtPos g).symm
  have hleft : Summable (fun y : SPos ⊕ SAxis => g (sumEquivPtPos (Sum.inl y))) :=
    hgsum.comp_injective Sum.inl_injective
  have hright : Summable (fun y : SNeg => g (sumEquivPtPos (Sum.inr y))) :=
    hgsum.comp_injective Sum.inr_injective
  have hsplit1 : (∑' y : ((SPos ⊕ SAxis) ⊕ SNeg), g (sumEquivPtPos y)) =
      (∑' y : SPos ⊕ SAxis, g (sumEquivPtPos (Sum.inl y))) +
      (∑' y : SNeg, g (sumEquivPtPos (Sum.inr y))) :=
    Summable.tsum_sum hleft hright
  have hleftS : Summable (fun y : SPos => g (sumEquivPtPos (Sum.inl (Sum.inl y)))) :=
    hleft.comp_injective Sum.inl_injective
  have hleftA : Summable (fun y : SAxis => g (sumEquivPtPos (Sum.inl (Sum.inr y)))) :=
    hleft.comp_injective Sum.inr_injective
  have hsplit2 : (∑' y : SPos ⊕ SAxis, g (sumEquivPtPos (Sum.inl y))) =
      (∑' y : SPos, g (sumEquivPtPos (Sum.inl (Sum.inl y)))) +
      (∑' y : SAxis, g (sumEquivPtPos (Sum.inl (Sum.inr y)))) :=
    Summable.tsum_sum hleftS hleftA
  have hSpos_sum : Summable (fun x : SPos => f x.1.1) := by
    refine hleftS.congr (fun y => ?_)
    simp [sumEquivPtPos, sumToPtPos, g]
  have hSaxis_sum : Summable (fun x : SAxis => f x.1.1) := by
    have h := hg.subtype (fun x : PtPos => x.1.2 = 0)
    refine h.congr (fun y => ?_)
    rfl
  have hSneg_sum : Summable (fun x : SNeg => f x.1.1) := by
    refine hright.congr (fun y => ?_)
    simp [sumEquivPtPos, sumToPtPos, g]
  have hpos_eq : (∑' y : SPos, g (sumEquivPtPos (Sum.inl (Sum.inl y)))) =
      ∑' y : SPos, f y.1.1 := by
    apply tsum_congr; intro y; rfl
  have haxis_eq : (∑' y : SAxis, g (sumEquivPtPos (Sum.inl (Sum.inr y)))) =
      ∑' y : SAxis, f y.1.1 := by
    apply tsum_congr; intro y; rfl
  have hneg_eq : (∑' y : SNeg, g (sumEquivPtPos (Sum.inr y))) =
      ∑' y : SNeg, f y.1.1 := by
    apply tsum_congr; intro y; rfl
  rw [hsum1, hsum2, hsplit1, hsplit2, hpos_eq, haxis_eq, hneg_eq]
  rw [tsum_axis_eq hSaxis_sum, tsum_pos_eq hSpos_sum, tsum_neg_eq hSneg_sum]
  ring


/-! ## Reindexing the inner sums and evaluating the three pieces -/

lemma tsum_nat_eq_shift_of_zero_lt {g : ℕ → ℝ} {k : ℕ}
    (hg : Summable g) (hz : ∀ p, p < k → g p = 0) :
    (∑' p : ℕ, g p) = ∑' j : ℕ, g (j + k) := by
  have h := hg.sum_add_tsum_nat_add k
  have hpref : (∑ i ∈ Finset.range k, g i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact hz i (Finset.mem_range.mp hi)
  rw [hpref, zero_add] at h
  exact h.symm

lemma inv_sq_cube_eq (x : ℝ) : ((x ^ 2)⁻¹) ^ 3 = (x⁻¹) ^ 6 := by
  rw [inv_pow, inv_pow]
  ring_nf

lemma phiTerm_axis_eq {r T : ℝ} (hr : 0 < r) (hT : 0 < T) (ε : Twist) (m : ℕ) :
    PhiTerm r T ε ((((m + 1 : ℕ) : ℤ), 0)) =
      ε ((((m + 1 : ℕ) : ℤ), 0)) * ((((m + 1 : ℕ) : ℝ))⁻¹) ^ 6 := by
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  unfold PhiTerm
  have hch : Chamber r ((((m + 1 : ℕ) : ℤ), 0)) := by
    unfold Chamber
    simp
    linarith
  have hrap : |vartheta r ((((m + 1 : ℕ) : ℤ), 0))| < T := by
    unfold vartheta
    simp [Real.artanh_zero, hT]
  rw [if_pos ⟨hch, hrap⟩]
  congr 1
  unfold Q
  push_cast
  simp
  ring


lemma phiTerm_pos_eq {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    (ε : Twist) (q j : ℕ) :
    PhiTerm r T ε ((((pfun (q + 1) + j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) =
      if Real.artanh (r * ((q + 1 : ℕ) : ℝ) /
          ((pfun (q + 1) + j : ℕ) : ℝ)) < T then
        ε ((((pfun (q + 1) + j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) *
          (Qnat r (pfun (q + 1) + j) (q + 1))⁻¹ ^ 3
      else 0 := by
  let P : ℕ := pfun (q + 1) + j
  let n : Pt := ((P : ℤ), ((q + 1 : ℕ) : ℤ))
  have hPpos : 0 < (P : ℝ) := by
    have h1 := (hp (q + 1) (Nat.succ_pos q)).1
    have hle : (pfun (q + 1) : ℝ) ≤ (P : ℝ) := by
      dsimp [P]
      exact_mod_cast Nat.le_add_right (pfun (q + 1)) j
    have hq0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have : 0 ≤ r * ((q + 1 : ℕ) : ℝ) := mul_nonneg hr.le hq0.le
    linarith
  have hgt : r * ((q + 1 : ℕ) : ℝ) < (P : ℝ) := by
    have h1 := (hp (q + 1) (Nat.succ_pos q)).1
    have hle : (pfun (q + 1) : ℝ) ≤ (P : ℝ) := by
      dsimp [P]
      exact_mod_cast Nat.le_add_right (pfun (q + 1)) j
    linarith
  have hch : Chamber r n := by
    unfold Chamber
    dsimp [n]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
    simpa [Nat.cast_add, Nat.cast_one] using hgt
  have hrap_eq : |vartheta r n| = Real.artanh (r * ((q + 1 : ℕ) : ℝ) / (P : ℝ)) := by
    rw [abs_vartheta_eq hr hch]
    dsimp [n]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
  have hx0 : 0 ≤ r * ((q + 1 : ℕ) : ℝ) / (P : ℝ) := by positivity
  have hx1 : r * ((q + 1 : ℕ) : ℝ) / (P : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (P : ℝ))]
    exact hgt
  -- the condition `|ϑ| < T` is exactly `artanh(...) < T`
  unfold PhiTerm
  by_cases hT : Real.artanh (r * ((q + 1 : ℕ) : ℝ) / (P : ℝ)) < T
  · have hcond : Chamber r n ∧ |vartheta r n| < T := by
      refine ⟨hch, ?_⟩
      rw [hrap_eq]; exact hT
    rw [if_pos hcond, if_pos (by simpa [P] using hT)]
    have hQ : Q r n = Qnat r P (q + 1) := by
      dsimp [n, P, Q, Qnat]
      push_cast
      ring
    rw [hQ]
  · have hcond : ¬ (Chamber r n ∧ |vartheta r n| < T) := by
      rintro ⟨-, h⟩
      rw [hrap_eq] at h
      exact hT h
    rw [if_neg hcond, if_neg (by simpa [P] using hT)]

lemma phiTerm_neg_eq {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    (ε : Twist) (q j : ℕ) :
    PhiTerm r T ε ((((pfun (q + 1) + j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) =
      if Real.artanh (r * ((q + 1 : ℕ) : ℝ) /
          ((pfun (q + 1) + j : ℕ) : ℝ)) < T then
        ε ((((pfun (q + 1) + j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) *
          (Qnat r (pfun (q + 1) + j) (q + 1))⁻¹ ^ 3
      else 0 := by
  let P : ℕ := pfun (q + 1) + j
  let n : Pt := ((P : ℤ), -((q + 1 : ℕ) : ℤ))
  have hPpos : 0 < (P : ℝ) := by
    have h1 := (hp (q + 1) (Nat.succ_pos q)).1
    have hle : (pfun (q + 1) : ℝ) ≤ (P : ℝ) := by
      dsimp [P]
      exact_mod_cast Nat.le_add_right (pfun (q + 1)) j
    have hq0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have : 0 ≤ r * ((q + 1 : ℕ) : ℝ) := mul_nonneg hr.le hq0.le
    linarith
  have hgt : r * ((q + 1 : ℕ) : ℝ) < (P : ℝ) := by
    have h1 := (hp (q + 1) (Nat.succ_pos q)).1
    have hle : (pfun (q + 1) : ℝ) ≤ (P : ℝ) := by
      dsimp [P]
      exact_mod_cast Nat.le_add_right (pfun (q + 1)) j
    linarith
  have hch : Chamber r n := by
    unfold Chamber
    dsimp [n]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
    simpa [Nat.cast_add, Nat.cast_one] using hgt
  have hrap_eq : |vartheta r n| = Real.artanh (r * ((q + 1 : ℕ) : ℝ) / (P : ℝ)) := by
    rw [abs_vartheta_eq hr hch]
    dsimp [n]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
  unfold PhiTerm
  by_cases hT : Real.artanh (r * ((q + 1 : ℕ) : ℝ) / (P : ℝ)) < T
  · have hcond : Chamber r n ∧ |vartheta r n| < T := by
      refine ⟨hch, ?_⟩
      rw [hrap_eq]; exact hT
    rw [if_pos hcond, if_pos (by simpa [P] using hT)]
    have hQ : Q r n = Qnat r P (q + 1) := by
      dsimp [n, P, Q, Qnat]
      push_cast
      ring
    rw [hQ]
  · have hcond : ¬ (Chamber r n ∧ |vartheta r n| < T) := by
      rintro ⟨-, h⟩
      rw [hrap_eq] at h
      exact hT h
    rw [if_neg hcond, if_neg (by simpa [P] using hT)]


lemma PhiTerm_eq_zero_of_not_chamber {r T : ℝ} (ε : Twist) {n : Pt}
    (h : ¬ Chamber r n) : PhiTerm r T ε n = 0 := by
  unfold PhiTerm
  rw [if_neg]
  rintro ⟨hc, -⟩
  exact h hc

lemma phiTerm_pos_zero_of_lt {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (q p : ℕ)
    (hlt : p + 1 < pfun (q + 1)) :
    PhiTerm r T ε ((((p + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) = 0 := by
  apply PhiTerm_eq_zero_of_not_chamber
  intro hch
  unfold Chamber at hch
  have hch' : r * ((q + 1 : ℕ) : ℝ) < ((p + 1 : ℕ) : ℝ) := by
    have h1 : r * |((q + 1 : ℕ) : ℝ)| < ((p + 1 : ℕ) : ℝ) := by simpa using hch
    rwa [abs_of_nonneg (by positivity)] at h1
  have hP := (hp (q + 1) (Nat.succ_pos q)).2
  have hnat : p + 2 ≤ pfun (q + 1) := by omega
  have hle : ((p + 1 : ℕ) : ℝ) ≤ (pfun (q + 1) : ℝ) - 1 := by
    have hcast : ((p + 2 : ℕ) : ℝ) ≤ (pfun (q + 1) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  linarith

lemma phiTerm_neg_zero_of_lt {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (q p : ℕ)
    (hlt : p + 1 < pfun (q + 1)) :
    PhiTerm r T ε ((((p + 1 : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) = 0 := by
  apply PhiTerm_eq_zero_of_not_chamber
  intro hch
  unfold Chamber at hch
  have hch' : r * ((q + 1 : ℕ) : ℝ) < ((p + 1 : ℕ) : ℝ) := by
    have h2 := hch
    unfold Chamber at h2
    push_cast at h2
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)] at h2
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hP := (hp (q + 1) (Nat.succ_pos q)).2
  have hnat : p + 2 ≤ pfun (q + 1) := by omega
  have hle : ((p + 1 : ℕ) : ℝ) ≤ (pfun (q + 1) : ℝ) - 1 := by
    have hcast : ((p + 2 : ℕ) : ℝ) ≤ (pfun (q + 1) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  linarith

lemma injective_pos_index (pfun : ℕ → ℕ) :
    Function.Injective (fun qp : ℕ × ℕ =>
      ((((qp.2 + 1 : ℕ) : ℤ), ((qp.1 + 1 : ℕ) : ℤ)))) := by
  intro a b h
  apply Prod.ext
  · have h1 := congrArg Prod.snd h
    simp only at h1
    omega
  · have h1 := congrArg Prod.fst h
    simp only at h1
    omega

lemma injective_neg_index (pfun : ℕ → ℕ) :
    Function.Injective (fun qp : ℕ × ℕ =>
      ((((qp.2 + 1 : ℕ) : ℤ), -((qp.1 + 1 : ℕ) : ℤ)))) := by
  intro a b h
  apply Prod.ext
  · have h1 := congrArg Prod.snd h
    simp only at h1
    omega
  · have h1 := congrArg Prod.fst h
    simp only at h1
    omega

lemma injective_rung_pos (pfun : ℕ → ℕ) :
    Function.Injective (fun q : ℕ =>
      ((((pfun (q + 1) : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)))) := by
  intro a b h
  have h1 := congrArg Prod.snd h
  simp only at h1
  omega

lemma injective_rung_neg (pfun : ℕ → ℕ) :
    Function.Injective (fun q : ℕ =>
      ((((pfun (q + 1) : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) := by
  intro a b h
  have h1 := congrArg Prod.snd h
  simp only at h1
  omega

lemma injective_rem_pos (pfun : ℕ → ℕ) :
    Function.Injective (fun qj : ℕ × ℕ =>
      ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))) := by
  rintro ⟨q1, j1⟩ ⟨q2, j2⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hf, hs⟩ := h
  simp only [rungP] at hf
  have hq : q1 = q2 := by
    have hs' : ((q1 + 1 : ℕ) : ℤ) = ((q2 + 1 : ℕ) : ℤ) := hs
    omega
  subst q2
  have hnat : pfun (q1 + 1) + (j1 + 1) = pfun (q1 + 1) + (j2 + 1) := by
    exact_mod_cast hf
  have hj : j1 = j2 := by omega
  subst hj
  rfl

lemma injective_rem_neg (pfun : ℕ → ℕ) :
    Function.Injective (fun qj : ℕ × ℕ =>
      ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))) := by
  rintro ⟨q1, j1⟩ ⟨q2, j2⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hf, hs⟩ := h
  simp only [rungP] at hf
  have hq : q1 = q2 := by
    have hs' : -((q1 + 1 : ℕ) : ℤ) = -((q2 + 1 : ℕ) : ℤ) := hs
    omega
  subst q2
  have hnat : pfun (q1 + 1) + (j1 + 1) = pfun (q1 + 1) + (j2 + 1) := by
    exact_mod_cast hf
  have hj : j1 = j2 := by omega
  subst hj
  rfl

noncomputable def rungTermPos (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ) (q : ℕ) : ℝ := by
  classical
  exact if rungT r pfun (q + 1) < T then
    ε ((((pfun (q + 1) : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) * rungW r pfun (q + 1) else 0

noncomputable def rungTermNeg (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ) (q : ℕ) : ℝ := by
  classical
  exact if rungT r pfun (q + 1) < T then
    ε ((((pfun (q + 1) : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) * rungW r pfun (q + 1) else 0

noncomputable def remTermPos (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ) (q j : ℕ) : ℝ := by
  classical
  exact if remCond r pfun T q j then
    ε ((((rungP pfun q j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) * remW r pfun q j else 0

noncomputable def remTermNeg (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ) (q j : ℕ) : ℝ := by
  classical
  exact if remCond r pfun T q j then
    ε ((((rungP pfun q j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))) * remW r pfun q j else 0

lemma posSum_eq_rung_add_R {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (hε : BoundedTwist ε) :
    (∑' q : ℕ, ∑' p : ℕ,
        PhiTerm r T ε ((((p + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)))) =
      (∑' q : ℕ, rungTermPos r pfun ε T q) +
      (∑' q : ℕ, ∑' j : ℕ, remTermPos r pfun ε T q j) := by
  classical
  let F : ℕ × ℕ → ℝ := fun qp =>
    PhiTerm r T ε ((((qp.2 + 1 : ℕ) : ℤ), ((qp.1 + 1 : ℕ) : ℤ)))
  have hF_abs : Summable (fun qp : ℕ × ℕ => |F qp|) :=
    (summable_phi_term (r := r) (T := T) hr hε).comp_injective (injective_pos_index pfun)
  have hF : Summable F := Summable.of_abs hF_abs
  have hinner : ∀ q : ℕ,
      (∑' p : ℕ, F (q, p)) =
        rungTermPos r pfun ε T q + ∑' j : ℕ, remTermPos r pfun ε T q j := by
    intro q
    let P := pfun (q + 1)
    have hPpos : 0 < P := by
      have h1 := (hp (q + 1) (Nat.succ_pos q)).1
      have hq0 : (0 : ℝ) ≤ r * ((q + 1 : ℕ) : ℝ) := by positivity
      by_contra hP0
      have hPz : P = 0 := Nat.eq_zero_of_not_pos hP0
      have : (P : ℝ) = 0 := by simp [hPz]
      linarith
    have hgq : Summable (fun p : ℕ => F (q, p)) := hF.prod_factor q
    have hz : ∀ p : ℕ, p < P - 1 → F (q, p) = 0 := by
      intro p hp_lt
      exact phiTerm_pos_zero_of_lt hr hp ε q p (by omega)
    have hshift := tsum_nat_eq_shift_of_zero_lt (g := fun p => F (q, p)) hgq hz
    rw [hshift]
    have hGsum : Summable (fun j : ℕ => F (q, j + (P - 1))) := by
      refine hgq.comp_injective ?_
      intro a b h
      dsimp at h
      omega
    rw [Summable.tsum_eq_zero_add hGsum]
    have h0 : F (q, 0 + (P - 1)) = rungTermPos r pfun ε T q := by
      have h := phiTerm_pos_eq (T := T) hr hp ε q 0
      simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at h
      dsimp [F, rungTermPos]
      have hPnat : 0 < pfun (q + 1) := by simpa [P] using hPpos
      have hpt0 : (0 : ℤ) + ((P - 1 : ℕ) : ℤ) + 1 = ((pfun (q + 1) : ℕ) : ℤ) := by
        dsimp [P]
        omega
      rw [hpt0]
      simp only [rungT, Nat.cast_add, Nat.cast_one]
      rw [h]
      split_ifs with hc
      · congr 1
        unfold rungW
        rw [Qnat_rung]
      · rfl
    have htail : ∀ j : ℕ, F (q, (j + 1) + (P - 1)) = remTermPos r pfun ε T q j := by
      intro j
      have h := phiTerm_pos_eq (T := T) hr hp ε q (j + 1)
      simp only [Nat.cast_add, Nat.cast_one] at h
      dsimp [F, remTermPos]
      have hPnat : 0 < pfun (q + 1) := by simpa [P] using hPpos
      have hpt : (j : ℤ) + 1 + ((P - 1 : ℕ) : ℤ) + 1 =
          ((rungP pfun q j : ℕ) : ℤ) := by
        dsimp [rungP]
        dsimp [P]
        omega
      rw [hpt]
      simp only [remCond, rungP, Nat.cast_add, Nat.cast_one]
      rw [h]
      split_ifs with hc
      · congr 1
      · rfl
    rw [h0]
    congr 1
    apply tsum_congr
    intro j
    exact htail j
  calc (∑' q : ℕ, ∑' p : ℕ,
        PhiTerm r T ε ((((p + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))))
      = ∑' q : ℕ, ∑' p : ℕ, F (q, p) := rfl
    _ = ∑' q : ℕ, (rungTermPos r pfun ε T q +
          ∑' j : ℕ, remTermPos r pfun ε T q j) := by
        apply tsum_congr; intro q; exact hinner q
    _ = _ := by
        have hL : Summable (fun q : ℕ => rungTermPos r pfun ε T q) := by
          have hcomp : Summable (fun q : ℕ => PhiTerm r T ε
              ((((pfun (q + 1) : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)))) :=
            (summable_phi (r := r) (T := T) hr hε).comp_injective
              (injective_rung_pos pfun)
          refine hcomp.congr (fun q => ?_)
          have h := phiTerm_pos_eq (T := T) hr hp ε q 0
          simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at h
          dsimp [rungTermPos]
          simp only [rungT, Nat.cast_add, Nat.cast_one]
          rw [h]
          split_ifs with hc
          · congr 1
            unfold rungW
            rw [Qnat_rung]
          · rfl
        have hH : Summable (fun qj : ℕ × ℕ => remTermPos r pfun ε T qj.1 qj.2) := by
          have hcomp : Summable (fun qj : ℕ × ℕ => PhiTerm r T ε
              ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))) :=
            (summable_phi (r := r) (T := T) hr hε).comp_injective
              (injective_rem_pos pfun)
          refine hcomp.congr (fun qj => ?_)
          have h := phiTerm_pos_eq (T := T) hr hp ε qj.1 (qj.2 + 1)
          simp only [Nat.cast_add, Nat.cast_one] at h
          dsimp [remTermPos, rungP]
          simp only [remCond, rungP, Nat.cast_add, Nat.cast_one]
          rw [h]
          split_ifs with hc
          · rfl
          · rfl
        have hR : Summable (fun q : ℕ => ∑' j : ℕ, remTermPos r pfun ε T q j) :=
          hH.prod
        exact Summable.tsum_add hL hR


lemma negSum_eq_rung_add_R {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (hε : BoundedTwist ε) :
    (∑' q : ℕ, ∑' p : ℕ,
        PhiTerm r T ε ((((p + 1 : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) =
      (∑' q : ℕ, rungTermNeg r pfun ε T q) +
      (∑' q : ℕ, ∑' j : ℕ, remTermNeg r pfun ε T q j) := by
  classical
  let F : ℕ × ℕ → ℝ := fun qp =>
    PhiTerm r T ε ((((qp.2 + 1 : ℕ) : ℤ), -((qp.1 + 1 : ℕ) : ℤ)))
  have hF_abs : Summable (fun qp : ℕ × ℕ => |F qp|) :=
    (summable_phi_term (r := r) (T := T) hr hε).comp_injective (injective_neg_index pfun)
  have hF : Summable F := Summable.of_abs hF_abs
  have hinner : ∀ q : ℕ,
      (∑' p : ℕ, F (q, p)) =
        rungTermNeg r pfun ε T q + ∑' j : ℕ, remTermNeg r pfun ε T q j := by
    intro q
    let P := pfun (q + 1)
    have hPpos : 0 < P := by
      have h1 := (hp (q + 1) (Nat.succ_pos q)).1
      have hq0 : (0 : ℝ) ≤ r * ((q + 1 : ℕ) : ℝ) := by positivity
      by_contra hP0
      have hPz : P = 0 := Nat.eq_zero_of_not_pos hP0
      have : (P : ℝ) = 0 := by simp [hPz]
      linarith
    have hgq : Summable (fun p : ℕ => F (q, p)) := hF.prod_factor q
    have hz : ∀ p : ℕ, p < P - 1 → F (q, p) = 0 := by
      intro p hp_lt
      exact phiTerm_neg_zero_of_lt hr hp ε q p (by omega)
    have hshift := tsum_nat_eq_shift_of_zero_lt (g := fun p => F (q, p)) hgq hz
    rw [hshift]
    have hGsum : Summable (fun j : ℕ => F (q, j + (P - 1))) := by
      refine hgq.comp_injective ?_
      intro a b h
      dsimp at h
      omega
    rw [Summable.tsum_eq_zero_add hGsum]
    have h0 : F (q, 0 + (P - 1)) = rungTermNeg r pfun ε T q := by
      have h := phiTerm_neg_eq (T := T) hr hp ε q 0
      simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at h
      dsimp [F, rungTermNeg]
      have hPnat : 0 < pfun (q + 1) := by simpa [P] using hPpos
      have hpt0 : (0 : ℤ) + ((P - 1 : ℕ) : ℤ) + 1 = ((pfun (q + 1) : ℕ) : ℤ) := by
        dsimp [P]
        omega
      rw [hpt0]
      simp only [rungT, Nat.cast_add, Nat.cast_one]
      rw [h]
      split_ifs with hc
      · congr 1
        unfold rungW
        rw [Qnat_rung]
      · rfl
    have htail : ∀ j : ℕ, F (q, (j + 1) + (P - 1)) = remTermNeg r pfun ε T q j := by
      intro j
      have h := phiTerm_neg_eq (T := T) hr hp ε q (j + 1)
      simp only [Nat.cast_add, Nat.cast_one] at h
      dsimp [F, remTermNeg]
      have hPnat : 0 < pfun (q + 1) := by simpa [P] using hPpos
      have hpt : (j : ℤ) + 1 + ((P - 1 : ℕ) : ℤ) + 1 =
          ((rungP pfun q j : ℕ) : ℤ) := by
        dsimp [rungP]
        dsimp [P]
        omega
      rw [hpt]
      simp only [remCond, rungP, Nat.cast_add, Nat.cast_one]
      rw [h]
      split_ifs with hc
      · congr 1
      · rfl
    rw [h0]
    congr 1
    apply tsum_congr
    intro j
    exact htail j
  calc (∑' q : ℕ, ∑' p : ℕ,
        PhiTerm r T ε ((((p + 1 : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ))))
      = ∑' q : ℕ, ∑' p : ℕ, F (q, p) := rfl
    _ = ∑' q : ℕ, (rungTermNeg r pfun ε T q +
          ∑' j : ℕ, remTermNeg r pfun ε T q j) := by
        apply tsum_congr; intro q; exact hinner q
    _ = _ := by
        have hL : Summable (fun q : ℕ => rungTermNeg r pfun ε T q) := by
          have hcomp : Summable (fun q : ℕ => PhiTerm r T ε
              ((((pfun (q + 1) : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) :=
            (summable_phi (r := r) (T := T) hr hε).comp_injective
              (injective_rung_neg pfun)
          refine hcomp.congr (fun q => ?_)
          have h := phiTerm_neg_eq (T := T) hr hp ε q 0
          simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at h
          dsimp [rungTermNeg]
          simp only [rungT, Nat.cast_add, Nat.cast_one]
          rw [h]
          split_ifs with hc
          · congr 1
            unfold rungW
            rw [Qnat_rung]
          · rfl
        have hH : Summable (fun qj : ℕ × ℕ => remTermNeg r pfun ε T qj.1 qj.2) := by
          have hcomp : Summable (fun qj : ℕ × ℕ => PhiTerm r T ε
              ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))) :=
            (summable_phi (r := r) (T := T) hr hε).comp_injective
              (injective_rem_neg pfun)
          refine hcomp.congr (fun qj => ?_)
          have h := phiTerm_neg_eq (T := T) hr hp ε qj.1 (qj.2 + 1)
          simp only [Nat.cast_add, Nat.cast_one] at h
          dsimp [remTermNeg, rungP]
          simp only [remCond, rungP, Nat.cast_add, Nat.cast_one]
          rw [h]
          split_ifs with hc
          · rfl
          · rfl
        have hR : Summable (fun q : ℕ => ∑' j : ℕ, remTermNeg r pfun ε T q j) :=
          hH.prod
        exact Summable.tsum_add hL hR


lemma summable_rungTermPos {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (hε : BoundedTwist ε) :
    Summable (fun q : ℕ => rungTermPos r pfun ε T q) := by
  have hcomp : Summable (fun q : ℕ => PhiTerm r T ε
      ((((pfun (q + 1) : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ)))) :=
    (summable_phi (r := r) (T := T) hr hε).comp_injective (injective_rung_pos pfun)
  refine hcomp.congr (fun q => ?_)
  have h := phiTerm_pos_eq (T := T) hr hp ε q 0
  simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at h
  dsimp [rungTermPos]
  simp only [rungT, Nat.cast_add, Nat.cast_one]
  rw [h]
  split_ifs with hc
  · congr 1
    unfold rungW
    rw [Qnat_rung]
  · rfl

lemma summable_rungTermNeg {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (hε : BoundedTwist ε) :
    Summable (fun q : ℕ => rungTermNeg r pfun ε T q) := by
  have hcomp : Summable (fun q : ℕ => PhiTerm r T ε
      ((((pfun (q + 1) : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) :=
    (summable_phi (r := r) (T := T) hr hε).comp_injective (injective_rung_neg pfun)
  refine hcomp.congr (fun q => ?_)
  have h := phiTerm_neg_eq (T := T) hr hp ε q 0
  simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one] at h
  dsimp [rungTermNeg]
  simp only [rungT, Nat.cast_add, Nat.cast_one]
  rw [h]
  split_ifs with hc
  · congr 1
    unfold rungW
    rw [Qnat_rung]
  · rfl

lemma summable_remPairPos {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => remTermPos r pfun ε T qj.1 qj.2) := by
  have hcomp : Summable (fun qj : ℕ × ℕ => PhiTerm r T ε
      ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))) :=
    (summable_phi (r := r) (T := T) hr hε).comp_injective (injective_rem_pos pfun)
  refine hcomp.congr (fun qj => ?_)
  have h := phiTerm_pos_eq (T := T) hr hp ε qj.1 (qj.2 + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h
  dsimp [remTermPos, rungP]
  simp only [remCond, rungP, Nat.cast_add, Nat.cast_one]
  rw [h]
  split_ifs with hc
  · rfl
  · rfl

lemma summable_remPairNeg {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (ε : Twist) (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => remTermNeg r pfun ε T qj.1 qj.2) := by
  have hcomp : Summable (fun qj : ℕ × ℕ => PhiTerm r T ε
      ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))) :=
    (summable_phi (r := r) (T := T) hr hε).comp_injective (injective_rem_neg pfun)
  refine hcomp.congr (fun qj => ?_)
  have h := phiTerm_neg_eq (T := T) hr hp ε qj.1 (qj.2 + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h
  dsimp [remTermNeg, rungP]
  simp only [remCond, rungP, Nat.cast_add, Nat.cast_one]
  rw [h]
  split_ifs with hc
  · rfl
  · rfl

lemma Lfun_eq_terms (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ)
    (hLp : Summable (fun q : ℕ => rungTermPos r pfun ε T q))
    (hLn : Summable (fun q : ℕ => rungTermNeg r pfun ε T q)) :
    Lfun r pfun ε T =
      (∑' q : ℕ, rungTermPos r pfun ε T q) +
      (∑' q : ℕ, rungTermNeg r pfun ε T q) := by
  classical
  have hpt : ∀ q : ℕ, rungTermPos r pfun ε T q + rungTermNeg r pfun ε T q =
      (if rungT r pfun (q + 1) < T then
        (ε ((((pfun (q + 1) : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) +
          ε ((((pfun (q + 1) : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) *
          rungW r pfun (q + 1)
      else 0) := by
    intro q
    dsimp [rungTermPos, rungTermNeg]
    split_ifs with hc <;> ring
  calc Lfun r pfun ε T
      = ∑' q : ℕ, (rungTermPos r pfun ε T q + rungTermNeg r pfun ε T q) := by
        unfold Lfun
        apply tsum_congr
        intro q
        rw [hpt q]
    _ = (∑' q : ℕ, rungTermPos r pfun ε T q) +
        (∑' q : ℕ, rungTermNeg r pfun ε T q) := Summable.tsum_add hLp hLn

lemma Rfun_eq_terms (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ)
    (hHp : Summable (fun qj : ℕ × ℕ => remTermPos r pfun ε T qj.1 qj.2))
    (hHn : Summable (fun qj : ℕ × ℕ => remTermNeg r pfun ε T qj.1 qj.2)) :
    Rfun r pfun ε T =
      (∑' q : ℕ, ∑' j : ℕ, remTermPos r pfun ε T q j) +
      (∑' q : ℕ, ∑' j : ℕ, remTermNeg r pfun ε T q j) := by
  classical
  have hinner : ∀ q : ℕ,
      (∑' j : ℕ,
        (if remCond r pfun T q j then
          (ε ((((rungP pfun q j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) +
            ε ((((rungP pfun q j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) *
            remW r pfun q j else 0)) =
      (∑' j : ℕ, remTermPos r pfun ε T q j) +
      (∑' j : ℕ, remTermNeg r pfun ε T q j) := by
    intro q
    have hjp : Summable (fun j : ℕ => remTermPos r pfun ε T q j) := hHp.prod_factor q
    have hjn : Summable (fun j : ℕ => remTermNeg r pfun ε T q j) := hHn.prod_factor q
    have hpt : ∀ j : ℕ, remTermPos r pfun ε T q j + remTermNeg r pfun ε T q j =
        (if remCond r pfun T q j then
          (ε ((((rungP pfun q j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) +
            ε ((((rungP pfun q j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) *
            remW r pfun q j else 0) := by
      intro j
      dsimp [remTermPos, remTermNeg]
      split_ifs with hc <;> ring
    rw [← Summable.tsum_add hjp hjn]
    apply tsum_congr
    intro j
    rw [hpt j]
  calc Rfun r pfun ε T
      = ∑' q : ℕ, ∑' j : ℕ,
          (if remCond r pfun T q j then
            (ε ((((rungP pfun q j : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) +
              ε ((((rungP pfun q j : ℕ) : ℤ), -((q + 1 : ℕ) : ℤ)))) *
              remW r pfun q j else 0) := rfl
    _ = ∑' q : ℕ, ((∑' j : ℕ, remTermPos r pfun ε T q j) +
          (∑' j : ℕ, remTermNeg r pfun ε T q j)) := by
        apply tsum_congr; intro q; exact hinner q
    _ = _ := by
        have hRp : Summable (fun q : ℕ => ∑' j : ℕ, remTermPos r pfun ε T q j) := hHp.prod
        have hRn : Summable (fun q : ℕ => ∑' j : ℕ, remTermNeg r pfun ε T q j) := hHn.prod
        exact Summable.tsum_add hRp hRn


/-- **Rung decomposition** (`thm:rung`): for every `r > 0`, every `p_q` with
`r q < p_q ≤ r q + 1`, every bounded twist `ε` and every `T > 0`,
`Φ_C(T; ε) = A_ε + L_ε(T) + R(T; ε)`. -/
theorem thm_rung_general {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) {ε : Twist} (hε : BoundedTwist ε) (hT : 0 < T) :
    Phi r T ε = axisSum ε + Lfun r pfun ε T + Rfun r pfun ε T := by
  classical
  let f : Pt → ℝ := fun n => PhiTerm r T ε n
  have hf_abs : Summable (fun n : Pt => |f n|) := by
    simpa [f] using summable_phi_term (r := r) (T := T) hr hε
  have hsupp : ∀ n : Pt, f n ≠ 0 → 0 < n.1 := by
    intro n hn
    have hc : Chamber r n := by
      by_contra hnch
      exact hn (PhiTerm_eq_zero_of_not_chamber ε hnch)
    unfold Chamber at hc
    have hq : 0 ≤ r * |(n.2 : ℝ)| := mul_nonneg hr.le (abs_nonneg _)
    have hreal : 0 < (n.1 : ℝ) := lt_of_le_of_lt hq hc
    exact_mod_cast hreal
  have hsplit := tsum_pt_split hf_abs hsupp
  have hPhi : Phi r T ε = ∑' n : Pt, f n := Phi_eq_tsum_PhiTerm r T ε
  rw [hPhi, hsplit]
  dsimp only [f]
  have haxis : (∑' m : ℕ, PhiTerm r T ε ((((m + 1 : ℕ) : ℤ), 0))) = axisSum ε := by
    unfold axisSum
    apply tsum_congr
    intro m
    exact phiTerm_axis_eq hr hT ε m
  have hpos := posSum_eq_rung_add_R (r := r) (T := T) hr hp ε hε
  have hneg := negSum_eq_rung_add_R (r := r) (T := T) hr hp ε hε
  have hL := Lfun_eq_terms (r := r) (pfun := pfun) (ε := ε) (T := T)
    (summable_rungTermPos (T := T) hr hp ε hε)
    (summable_rungTermNeg (T := T) hr hp ε hε)
  have hR := Rfun_eq_terms (r := r) (pfun := pfun) (ε := ε) (T := T)
    (summable_remPairPos (T := T) hr hp ε hε)
    (summable_remPairNeg (T := T) hr hp ε hε)
  rw [haxis, hpos, hneg, hL, hR]
  ring


/-! ## Bounds on the remainder -/

lemma Qnat_pos_of_pos {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {q j : ℕ} (hq : 0 < q) :
    0 < Qnat r (pfun q + j) q := by
  rw [Qnat_factor]
  have hd := delta_pos hp hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have h1 : 0 < delta r pfun q + (j : ℝ) := by linarith
  have h2 : 0 < 2 * r * (q : ℝ) + delta r pfun q + (j : ℝ) := by
    have : 0 < 2 * r * (q : ℝ) := by positivity
    linarith
  exact mul_pos h1 h2

lemma remW_nonneg {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    (q j : ℕ) : 0 ≤ remW r pfun q j := by
  unfold remW
  have h := Qnat_pos_of_pos hr hp (q := q + 1) (j := j + 1) (Nat.succ_pos q)
  positivity

lemma Qnat_rungP_ge {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    (q j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (2 * r * ((q + 1 : ℕ) : ℝ)) ≤
      Qnat r (rungP pfun q j) (q + 1) := by
  rw [Qnat_rungP_factor]
  have hd := delta_pos hp (Nat.succ_pos q)
  have hq0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hj : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ) := by
    linarith
  have h2 : 2 * r * ((q + 1 : ℕ) : ℝ) ≤
      2 * r * ((q + 1 : ℕ) : ℝ) + delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ) := by
    linarith
  have hprod : ((j + 1 : ℕ) : ℝ) * (2 * r * ((q + 1 : ℕ) : ℝ)) ≤
      (delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ)) *
        (2 * r * ((q + 1 : ℕ) : ℝ) + delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ)) := by
    exact mul_le_mul h1 h2 (by positivity) (by
      have : 0 ≤ delta r pfun (q + 1) + ((j + 1 : ℕ) : ℝ) := by linarith
      positivity)
  exact hprod

lemma remW_le_env {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    (q j : ℕ) :
    remW r pfun q j ≤
      ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 3) * (((2 * r * ((q + 1 : ℕ) : ℝ))⁻¹) ^ 3) := by
  unfold remW
  have hQpos := Qnat_pos_of_pos hr hp (q := q + 1) (j := j + 1) (Nat.succ_pos q)
  have hge := Qnat_rungP_ge hr hp q j
  have hbasepos : 0 < ((j + 1 : ℕ) : ℝ) * (2 * r * ((q + 1 : ℕ) : ℝ)) := by
    have hj0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hq0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    positivity
  have hinv : (Qnat r (rungP pfun q j) (q + 1))⁻¹ ≤
      (((j + 1 : ℕ) : ℝ) * (2 * r * ((q + 1 : ℕ) : ℝ)))⁻¹ :=
    inv_anti₀ hbasepos hge
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hQpos.le) hinv 3
  calc (Qnat r (rungP pfun q j) (q + 1))⁻¹ ^ 3
      ≤ ((((j + 1 : ℕ) : ℝ) * (2 * r * ((q + 1 : ℕ) : ℝ)))⁻¹) ^ 3 := hpow
    _ = ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 3) * (((2 * r * ((q + 1 : ℕ) : ℝ))⁻¹) ^ 3) := by
        rw [mul_inv]
        ring

lemma remW_strict_lt_env {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    remW r pfun 0 0 <
      ((((0 + 1 : ℕ) : ℝ)⁻¹) ^ 3) * (((2 * r * ((0 + 1 : ℕ) : ℝ))⁻¹) ^ 3) := by
  unfold remW
  have hQpos := Qnat_pos_of_pos hr hp (q := 1) (j := 1) (by norm_num)
  have hd := delta_pos hp (q := 1) (by norm_num)
  have hQfact : Qnat r (rungP pfun 0 0) 1 =
      (delta r pfun 1 + 1) * (2 * r * 1 + delta r pfun 1 + 1) := by
    have h := Qnat_rungP_factor r pfun 0 0
    simpa using h
  have hgt : (1 : ℝ) * (2 * r * 1) < Qnat r (rungP pfun 0 0) 1 := by
    rw [hQfact]
    have h1 : (1 : ℝ) < delta r pfun 1 + 1 := by linarith
    have h2 : 2 * r * 1 < 2 * r * 1 + delta r pfun 1 + 1 := by linarith
    nlinarith [h1, h2, hd, hr]
  have hbasepos : 0 < (1 : ℝ) * (2 * r * 1) := by positivity
  have hinv : (Qnat r (rungP pfun 0 0) 1)⁻¹ < ((1 : ℝ) * (2 * r * 1))⁻¹ :=
    (inv_lt_inv₀ hQpos hbasepos).mpr hgt
  have hpow := pow_lt_pow_left₀ hinv (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  calc (Qnat r (rungP pfun 0 0) 1)⁻¹ ^ 3
      < (((1 : ℝ) * (2 * r * 1))⁻¹) ^ 3 := hpow
    _ = ((((0 + 1 : ℕ) : ℝ)⁻¹) ^ 3) * (((2 * r * ((0 + 1 : ℕ) : ℝ))⁻¹) ^ 3) := by
        norm_num

lemma summable_zeta3_shift : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 3)) := by
  have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ 3)⁻¹)) :=
    (Real.summable_nat_pow_inv (p := 3)).2 (by norm_num : 1 < 3)
  have hbase' : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 3) := by
    simpa [inv_pow] using hbase
  have hshift := (summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ)⁻¹) ^ 3)).mpr hbase'
  simpa [Nat.cast_add, Nat.cast_one] using hshift

lemma summable_envPair (r : ℝ) :
    Summable (fun qj : ℕ × ℕ =>
      ((((qj.1 + 1 : ℕ) : ℝ)⁻¹) ^ 3) * ((((qj.2 + 1 : ℕ) : ℝ)⁻¹) ^ 3)) := by
  have hf := summable_zeta3_shift
  rw [summable_prod_of_nonneg (f := fun qj : ℕ × ℕ =>
    ((((qj.1 + 1 : ℕ) : ℝ)⁻¹) ^ 3) * ((((qj.2 + 1 : ℕ) : ℝ)⁻¹) ^ 3))]
  · constructor
    · intro q
      have := hf.mul_left ((((q + 1 : ℕ) : ℝ)⁻¹) ^ 3)
      simpa [mul_comm] using this
    · have hinner : (fun q : ℕ => ∑' j : ℕ,
          ((((q + 1 : ℕ) : ℝ)⁻¹) ^ 3) * ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 3)) =
          fun q : ℕ => ((((q + 1 : ℕ) : ℝ)⁻¹) ^ 3) * (∑' j : ℕ, ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 3)) := by
        funext q
        rw [tsum_mul_left]
      rw [hinner]
      exact hf.mul_right _
  · intro x
    positivity

lemma tsum_envPair (r : ℝ) :
    (∑' qj : ℕ × ℕ,
      ((((qj.1 + 1 : ℕ) : ℝ)⁻¹) ^ 3) * ((((qj.2 + 1 : ℕ) : ℝ)⁻¹) ^ 3)) = zeta3 ^ 2 := by
  have hsum := summable_envPair r
  rw [Summable.tsum_prod hsum]
  have hinner : ∀ q : ℕ, (∑' j : ℕ,
      ((((q + 1 : ℕ) : ℝ)⁻¹) ^ 3) * ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 3)) =
      ((((q + 1 : ℕ) : ℝ)⁻¹) ^ 3) * zeta3 := by
    intro q
    rw [tsum_mul_left]
    rfl
  simp_rw [hinner]
  rw [tsum_mul_right]
  rw [show (∑' x : ℕ, ((((x + 1 : ℕ) : ℝ)⁻¹) ^ 3)) = zeta3 from rfl]
  ring


/-- The separable envelope `f(q) f(j)` with `f(n) = (n+1)^{-3}`. -/
noncomputable def envPair (r : ℝ) (qj : ℕ × ℕ) : ℝ :=
  ((((qj.1 + 1 : ℕ) : ℝ)⁻¹) ^ 3) * ((((qj.2 + 1 : ℕ) : ℝ)⁻¹) ^ 3)

lemma summable_envPair_short (r : ℝ) : Summable (envPair r) := by
  unfold envPair
  exact summable_envPair r

lemma tsum_envPair_short (r : ℝ) : (∑' qj : ℕ × ℕ, envPair r qj) = zeta3 ^ 2 := by
  unfold envPair
  exact tsum_envPair r

/-! ## Products and bounds for the remainder series -/

/-- The full remainder summand at `(q,j)` (both signs). -/
noncomputable def fullTerm (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist)
    (qj : ℕ × ℕ) : ℝ :=
  (ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
    ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))) *
    remW r pfun qj.1 qj.2

/-- The truncated remainder summand at `(q,j)`. -/
noncomputable def remTermT (r : ℝ) (pfun : ℕ → ℕ) (ε : Twist) (T : ℝ)
    (qj : ℕ × ℕ) : ℝ := by
  classical
  exact if remCond r pfun T qj.1 qj.2 then fullTerm r pfun ε qj else 0

/-- The truncated weight `1{remCond} Q^{-3}`. -/
noncomputable def remWeightT (r : ℝ) (pfun : ℕ → ℕ) (T : ℝ)
    (qj : ℕ × ℕ) : ℝ := by
  classical
  exact if remCond r pfun T qj.1 qj.2 then remW r pfun qj.1 qj.2 else 0

lemma remW_le_envPair {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    (q j : ℕ) :
    remW r pfun q j ≤ (2 * r)⁻¹ ^ 3 * envPair r (q, j) := by
  have h := remW_le_env hr hp q j
  have heq : ((((j + 1 : ℕ) : ℝ)⁻¹) ^ 3) *
      (((2 * r * ((q + 1 : ℕ) : ℝ))⁻¹) ^ 3) =
      (2 * r)⁻¹ ^ 3 * envPair r (q, j) := by
    unfold envPair
    rw [show (2 * r * ((q + 1 : ℕ) : ℝ)) = (2 * r) * ((q + 1 : ℕ) : ℝ) by ring]
    rw [mul_inv]
    ring
  rwa [heq] at h

lemma summable_remWPair {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) :
    Summable (fun qj : ℕ × ℕ => remW r pfun qj.1 qj.2) := by
  have hEnv : Summable (fun qj : ℕ × ℕ => (2 * r)⁻¹ ^ 3 * envPair r qj) :=
    (summable_envPair_short r).mul_left ((2 * r)⁻¹ ^ 3)
  refine Summable.of_nonneg_of_le (fun qj => remW_nonneg hr hp qj.1 qj.2)
    (fun qj => ?_) hEnv
  exact remW_le_envPair hr hp qj.1 qj.2

lemma summable_remWeightT {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) (T : ℝ) :
    Summable (fun qj : ℕ × ℕ => remWeightT r pfun T qj) := by
  classical
  have hW := summable_remWPair hr hp
  refine Summable.of_nonneg_of_le (fun qj => ?_) (fun qj => ?_) hW
  · unfold remWeightT
    split_ifs <;> simp [remW_nonneg hr hp]
  · unfold remWeightT
    split_ifs
    · exact le_rfl
    · exact remW_nonneg hr hp _ _

lemma Binf_eq_tsum (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    Binf r pfun = 2 * (∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2) := by
  unfold Binf
  rw [Summable.tsum_prod (summable_remWPair hr hp)]

lemma BT_eq_tsum (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) (T : ℝ) :
    BT r pfun T = 2 * (∑' qj : ℕ × ℕ, remWeightT r pfun T qj) := by
  classical
  unfold BT
  congr 1
  rw [Summable.tsum_prod (summable_remWeightT hr hp T)]
  apply tsum_congr
  intro q
  apply tsum_congr
  intro j
  unfold remWeightT
  rfl

lemma Binf_le_env (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    Binf r pfun ≤ 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by
  have hW := summable_remWPair hr hp
  have hEnv : Summable (fun qj : ℕ × ℕ => (2 * r)⁻¹ ^ 3 * envPair r qj) :=
    (summable_envPair_short r).mul_left ((2 * r)⁻¹ ^ 3)
  have hle : (∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2) ≤
      ∑' qj : ℕ × ℕ, (2 * r)⁻¹ ^ 3 * envPair r qj :=
    Summable.tsum_le_tsum (fun qj => remW_le_envPair hr hp qj.1 qj.2) hW hEnv
  have htsumEnv : (∑' qj : ℕ × ℕ, (2 * r)⁻¹ ^ 3 * envPair r qj) =
      (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by
    rw [tsum_mul_left, tsum_envPair_short r]
  rw [Binf_eq_tsum hr hp]
  calc 2 * (∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2)
      ≤ 2 * ((2 * r)⁻¹ ^ 3 * zeta3 ^ 2) := by linarith
    _ = 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by ring

lemma remW_lt_envPair_zero {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    remW r pfun 0 0 < (2 * r)⁻¹ ^ 3 * envPair r (0, 0) := by
  have h := remW_strict_lt_env (pfun := pfun) hr hp
  have h1 : ((((0 + 1 : ℕ) : ℝ)⁻¹) ^ 3) = 1 := by norm_num
  have h2 : (((2 * r * ((0 + 1 : ℕ) : ℝ))⁻¹) ^ 3) = (2 * r)⁻¹ ^ 3 := by norm_num
  rw [h1, h2, one_mul] at h
  have henv : envPair r (0, 0) = 1 := by unfold envPair; norm_num
  rw [henv, mul_one]
  exact h

lemma Binf_lt_env (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    Binf r pfun < 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by
  have hW := summable_remWPair hr hp
  have hEnv : Summable (fun qj : ℕ × ℕ => (2 * r)⁻¹ ^ 3 * envPair r qj) :=
    (summable_envPair_short r).mul_left ((2 * r)⁻¹ ^ 3)
  have hle : ∀ qj : ℕ × ℕ, remW r pfun qj.1 qj.2 ≤ (2 * r)⁻¹ ^ 3 * envPair r qj :=
    fun qj => remW_le_envPair hr hp qj.1 qj.2
  have hstrict := remW_lt_envPair_zero (pfun := pfun) hr hp
  let d : ℕ × ℕ → ℝ := fun qj => (2 * r)⁻¹ ^ 3 * envPair r qj - remW r pfun qj.1 qj.2
  have hd_nonneg : ∀ qj, 0 ≤ d qj := by
    intro qj
    dsimp [d]
    linarith [hle qj]
  have hd_sum : Summable d := hEnv.sub hW
  have hd_pos : 0 < ∑' qj : ℕ × ℕ, d qj := by
    apply Summable.tsum_pos hd_sum hd_nonneg (0, 0)
    dsimp [d]
    simpa using sub_pos.mpr hstrict
  have hsub := Summable.tsum_sub hEnv hW
  have htsumEnv : (∑' qj : ℕ × ℕ, (2 * r)⁻¹ ^ 3 * envPair r qj) =
      (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by
    rw [tsum_mul_left, tsum_envPair_short r]
  rw [htsumEnv] at hsub
  have hlt : (∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2) <
      (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by
    rw [← sub_pos, ← hsub]
    exact hd_pos
  calc Binf r pfun
      = 2 * (∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2) := Binf_eq_tsum hr hp
    _ < 2 * ((2 * r)⁻¹ ^ 3 * zeta3 ^ 2) := by linarith
    _ = 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by ring

lemma BT_le_Binf (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) (T : ℝ) :
    BT r pfun T ≤ Binf r pfun := by
  classical
  have hW := summable_remWPair hr hp
  have hTsum := summable_remWeightT hr hp T
  have hle : (∑' qj : ℕ × ℕ, remWeightT r pfun T qj) ≤
      ∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2 := by
    refine Summable.tsum_le_tsum (fun qj => ?_) hTsum hW
    unfold remWeightT
    split_ifs
    · exact le_rfl
    · exact remW_nonneg hr hp _ _
  rw [BT_eq_tsum hr hp T, Binf_eq_tsum hr hp]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

lemma Rfun_eq_tsum (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) (T : ℝ) :
    Rfun r pfun ε T = ∑' qj : ℕ × ℕ, remTermT r pfun ε T qj := by
  classical
  unfold Rfun
  have hsum : Summable (fun qj : ℕ × ℕ => remTermT r pfun ε T qj) := by
    obtain ⟨C, hC0, hC⟩ := hε
    have hW := summable_remWPair hr hp
    have hAbs : Summable (fun qj : ℕ × ℕ => |remTermT r pfun ε T qj|) := by
      refine Summable.of_nonneg_of_le (fun qj => abs_nonneg _) (fun qj => ?_) (hW.mul_left (2 * C))
      unfold remTermT
      by_cases hc : remCond r pfun T qj.1 qj.2
      · rw [if_pos hc]
        unfold fullTerm
        rw [abs_mul]
        have hw := remW_nonneg hr hp qj.1 qj.2
        have h1 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
        have h2 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
        have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
            ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * C := by
          calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
            _ ≤ C + C := add_le_add h1 h2
            _ = 2 * C := by ring
        rw [abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right hεsum hw
      · rw [if_neg hc, abs_zero]
        exact mul_nonneg (by positivity) (remW_nonneg hr hp qj.1 qj.2)
    exact Summable.of_abs hAbs
  rw [Summable.tsum_prod hsum]
  apply tsum_congr
  intro q
  apply tsum_congr
  intro j
  unfold remTermT fullTerm
  rfl

lemma Rinf_eq_tsum (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    Rinf r pfun ε = ∑' qj : ℕ × ℕ, fullTerm r pfun ε qj := by
  unfold Rinf
  have hsum : Summable (fun qj : ℕ × ℕ => fullTerm r pfun ε qj) := by
    obtain ⟨C, hC0, hC⟩ := hε
    have hW := summable_remWPair hr hp
    have hAbs : Summable (fun qj : ℕ × ℕ => |fullTerm r pfun ε qj|) := by
      refine Summable.of_nonneg_of_le (fun qj => abs_nonneg _) (fun qj => ?_) (hW.mul_left (2 * C))
      unfold fullTerm
      rw [abs_mul]
      have hw := remW_nonneg hr hp qj.1 qj.2
      have h1 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
      have h2 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
      have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
          ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * C := by
        calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
          _ ≤ C + C := add_le_add h1 h2
          _ = 2 * C := by ring
      rw [abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right hεsum hw
    exact Summable.of_abs hAbs
  rw [Summable.tsum_prod hsum]
  apply tsum_congr
  intro q
  apply tsum_congr
  intro j
  rfl

lemma abs_Rfun_le {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    |Rfun r pfun ε T| ≤ supNorm ε * BT r pfun T := by
  classical
  have hTsum := summable_remWeightT hr hp T
  have hs : 0 ≤ supNorm ε := norm_nonneg_of_bounded hε
  have hRT_abs : Summable (fun qj : ℕ × ℕ => |remTermT r pfun ε T qj|) := by
    have hW := summable_remWPair hr hp
    refine Summable.of_nonneg_of_le (fun qj => abs_nonneg _) (fun qj => ?_) (hW.mul_left (2 * supNorm ε))
    unfold remTermT
    by_cases hc : remCond r pfun T qj.1 qj.2
    · rw [if_pos hc]
      unfold fullTerm
      rw [abs_mul]
      have hw := remW_nonneg hr hp qj.1 qj.2
      have h1 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))
      have h2 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))
      have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
          ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * supNorm ε := by
        calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
          _ ≤ supNorm ε + supNorm ε := add_le_add h1 h2
          _ = 2 * supNorm ε := by ring
      rw [abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right hεsum hw
    · rw [if_neg hc, abs_zero]
      exact mul_nonneg (by positivity) (remW_nonneg hr hp qj.1 qj.2)
  calc |Rfun r pfun ε T|
      = ‖Rfun r pfun ε T‖ := (Real.norm_eq_abs _).symm
    _ = ‖∑' qj : ℕ × ℕ, remTermT r pfun ε T qj‖ := by rw [Rfun_eq_tsum hr hp hε T]
    _ ≤ ∑' qj : ℕ × ℕ, ‖remTermT r pfun ε T qj‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hRT_abs)
    _ = ∑' qj : ℕ × ℕ, |remTermT r pfun ε T qj| := by
        simp [Real.norm_eq_abs]
    _ ≤ ∑' qj : ℕ × ℕ, (2 * supNorm ε) * remWeightT r pfun T qj := by
        apply Summable.tsum_le_tsum (fun qj => ?_) hRT_abs (hTsum.mul_left _)
        unfold remTermT remWeightT
        by_cases hc : remCond r pfun T qj.1 qj.2
        · rw [if_pos hc, if_pos hc]
          unfold fullTerm
          rw [abs_mul]
          have hw := remW_nonneg hr hp qj.1 qj.2
          have h1 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))
          have h2 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))
          have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
              ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * supNorm ε := by
            calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
              _ ≤ supNorm ε + supNorm ε := add_le_add h1 h2
              _ = 2 * supNorm ε := by ring
          rw [abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_right hεsum hw
        · rw [if_neg hc, if_neg hc]
          simp
    _ = (2 * supNorm ε) * (∑' qj : ℕ × ℕ, remWeightT r pfun T qj) := by
        rw [tsum_mul_left]
    _ = supNorm ε * BT r pfun T := by
        rw [BT_eq_tsum hr hp T]
        ring


lemma summable_fullTerm {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => fullTerm r pfun ε qj) := by
  obtain ⟨C, hC0, hC⟩ := hε
  have hW := summable_remWPair hr hp
  have hAbs : Summable (fun qj : ℕ × ℕ => |fullTerm r pfun ε qj|) := by
    refine Summable.of_nonneg_of_le (fun qj => abs_nonneg _) (fun qj => ?_) (hW.mul_left (2 * C))
    unfold fullTerm
    rw [abs_mul]
    have hw := remW_nonneg hr hp qj.1 qj.2
    have h1 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
    have h2 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
    have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
        ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * C := by
      calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
        _ ≤ C + C := add_le_add h1 h2
        _ = 2 * C := by ring
    rw [abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right hεsum hw
  exact Summable.of_abs hAbs

lemma summable_remTermT {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => remTermT r pfun ε T qj) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hε
  have hW := summable_remWPair hr hp
  have hAbs : Summable (fun qj : ℕ × ℕ => |remTermT r pfun ε T qj|) := by
    refine Summable.of_nonneg_of_le (fun qj => abs_nonneg _) (fun qj => ?_) (hW.mul_left (2 * C))
    unfold remTermT
    by_cases hc : remCond r pfun T qj.1 qj.2
    · rw [if_pos hc]
      unfold fullTerm
      rw [abs_mul]
      have hw := remW_nonneg hr hp qj.1 qj.2
      have h1 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
      have h2 : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ C := hC _
      have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
          ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * C := by
        calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
          _ ≤ C + C := add_le_add h1 h2
          _ = 2 * C := by ring
      rw [abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right hεsum hw
    · rw [if_neg hc, abs_zero]
      exact mul_nonneg (by positivity) (remW_nonneg hr hp qj.1 qj.2)
  exact Summable.of_abs hAbs

lemma abs_fullTerm_le_remW {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) (qj : ℕ × ℕ) :
    |fullTerm r pfun ε qj| ≤ (2 * supNorm ε) * remW r pfun qj.1 qj.2 := by
  have hs : 0 ≤ supNorm ε := norm_nonneg_of_bounded hε
  unfold fullTerm
  rw [abs_mul]
  have hw := remW_nonneg hr hp qj.1 qj.2
  have h1 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))
  have h2 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))
  have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
      ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * supNorm ε := by
    calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
      _ ≤ supNorm ε + supNorm ε := add_le_add h1 h2
      _ = 2 * supNorm ε := by ring
  rw [abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right hεsum hw

lemma abs_remTermT_le_remW {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) (qj : ℕ × ℕ) :
    |remTermT r pfun ε T qj| ≤ (2 * supNorm ε) * remW r pfun qj.1 qj.2 := by
  classical
  have hs : 0 ≤ supNorm ε := norm_nonneg_of_bounded hε
  unfold remTermT
  by_cases hc : remCond r pfun T qj.1 qj.2
  · rw [if_pos hc]
    unfold fullTerm
    rw [abs_mul]
    have hw := remW_nonneg hr hp qj.1 qj.2
    have h1 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ)))
    have h2 := abs_le_supNorm hε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))
    have hεsum : |ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), ((qj.1 + 1 : ℕ) : ℤ))) +
        ε ((((rungP pfun qj.1 qj.2 : ℕ) : ℤ), -((qj.1 + 1 : ℕ) : ℤ)))| ≤ 2 * supNorm ε := by
      calc |ε _ + ε _| ≤ |ε _| + |ε _| := abs_add_le _ _
        _ ≤ supNorm ε + supNorm ε := add_le_add h1 h2
        _ = 2 * supNorm ε := by ring
    rw [abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right hεsum hw
  · rw [if_neg hc, abs_zero]
    exact mul_nonneg (by positivity) (remW_nonneg hr hp qj.1 qj.2)

lemma tendsto_remTermT {r : ℝ} {pfun : ℕ → ℕ} {ε : Twist} (qj : ℕ × ℕ) :
    Tendsto (fun T : ℝ => remTermT r pfun ε T qj) atTop (𝓝 (fullTerm r pfun ε qj)) := by
  classical
  have hev : ∀ᶠ T : ℝ in atTop, remCond r pfun T qj.1 qj.2 := by
    filter_upwards [Filter.eventually_gt_atTop
      (Real.artanh (r * ((qj.1 + 1 : ℕ) : ℝ) / (rungP pfun qj.1 qj.2 : ℝ)))] with T hT
    exact hT
  have hEq : (fun _ : ℝ => fullTerm r pfun ε qj) =ᶠ[atTop]
      (fun T : ℝ => remTermT r pfun ε T qj) := by
    filter_upwards [hev] with T hT
    unfold remTermT
    rw [if_pos hT]
  exact Filter.Tendsto.congr' hEq tendsto_const_nhds

lemma Rfun_tendsto_Rinf {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    Tendsto (fun T : ℝ => Rfun r pfun ε T) atTop (𝓝 (Rinf r pfun ε)) := by
  have hsum_bound : Summable (fun qj : ℕ × ℕ => (2 * supNorm ε) * remW r pfun qj.1 qj.2) :=
    (summable_remWPair hr hp).mul_left (2 * supNorm ε)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun T qj => remTermT r pfun ε T qj)
    (g := fun qj => fullTerm r pfun ε qj)
    (bound := fun qj : ℕ × ℕ => (2 * supNorm ε) * remW r pfun qj.1 qj.2)
    hsum_bound
    (fun qj => tendsto_remTermT qj)
    (by filter_upwards with T qj
        simpa [Real.norm_eq_abs] using abs_remTermT_le_remW hr hp hε qj)
  have hEqT : (fun T : ℝ => Rfun r pfun ε T) =
      fun T : ℝ => ∑' qj : ℕ × ℕ, remTermT r pfun ε T qj := by
    funext T
    exact Rfun_eq_tsum hr hp hε T
  have hEqInf : Rinf r pfun ε = ∑' qj : ℕ × ℕ, fullTerm r pfun ε qj :=
    Rinf_eq_tsum hr hp hε
  rwa [hEqT, hEqInf]

lemma abs_Rinf_sub_Rfun_le {r T : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    |Rinf r pfun ε - Rfun r pfun ε T| ≤ supNorm ε * (Binf r pfun - BT r pfun T) := by
  classical
  have hs : 0 ≤ supNorm ε := norm_nonneg_of_bounded hε
  have hfull := summable_fullTerm hr hp hε
  have hrem := summable_remTermT (T := T) hr hp hε
  have hdiff_sum : Summable (fun qj : ℕ × ℕ =>
      fullTerm r pfun ε qj - remTermT r pfun ε T qj) := hfull.sub hrem
  have hdiff_abs : Summable (fun qj : ℕ × ℕ =>
      |fullTerm r pfun ε qj - remTermT r pfun ε T qj|) := by
    refine Summable.of_nonneg_of_le (fun qj => abs_nonneg _) (fun qj => ?_)
      ((summable_remWPair hr hp).mul_left (2 * supNorm ε))
    unfold remTermT
    by_cases hc : remCond r pfun T qj.1 qj.2
    · rw [if_pos hc, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (remW_nonneg hr hp qj.1 qj.2)
    · rw [if_neg hc, sub_zero]
      exact abs_fullTerm_le_remW hr hp hε qj
  have hEqDiff : Rinf r pfun ε - Rfun r pfun ε T =
      ∑' qj : ℕ × ℕ, (fullTerm r pfun ε qj - remTermT r pfun ε T qj) := by
    rw [Rinf_eq_tsum hr hp hε, Rfun_eq_tsum hr hp hε T, ← Summable.tsum_sub hfull hrem]
  have hW := summable_remWPair hr hp
  have hTsum := summable_remWeightT hr hp T
  have hBdiff : Binf r pfun - BT r pfun T =
      2 * (∑' qj : ℕ × ℕ, (remW r pfun qj.1 qj.2 - remWeightT r pfun T qj)) := by
    have hsub := Summable.tsum_sub hW hTsum
    rw [Binf_eq_tsum hr hp, BT_eq_tsum hr hp T, hsub]
    ring
  calc |Rinf r pfun ε - Rfun r pfun ε T|
      = ‖∑' qj : ℕ × ℕ, (fullTerm r pfun ε qj - remTermT r pfun ε T qj)‖ := by
        rw [hEqDiff, Real.norm_eq_abs]
    _ ≤ ∑' qj : ℕ × ℕ, ‖fullTerm r pfun ε qj - remTermT r pfun ε T qj‖ :=
        norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hdiff_abs)
    _ = ∑' qj : ℕ × ℕ, |fullTerm r pfun ε qj - remTermT r pfun ε T qj| := by
        simp [Real.norm_eq_abs]
    _ ≤ ∑' qj : ℕ × ℕ, (2 * supNorm ε) *
          (if remCond r pfun T qj.1 qj.2 then 0 else remW r pfun qj.1 qj.2) := by
        apply Summable.tsum_le_tsum (fun qj => ?_) hdiff_abs
        · have hdom : Summable (fun qj : ℕ × ℕ => (2 * supNorm ε) *
              (if remCond r pfun T qj.1 qj.2 then 0 else remW r pfun qj.1 qj.2)) := by
            have hle : ∀ qj : ℕ × ℕ,
                (if remCond r pfun T qj.1 qj.2 then 0 else remW r pfun qj.1 qj.2) ≤
                remW r pfun qj.1 qj.2 := by
              intro qj; split_ifs
              · exact remW_nonneg hr hp _ _
              · exact le_rfl
            have hsumm : Summable (fun qj : ℕ × ℕ =>
                if remCond r pfun T qj.1 qj.2 then 0 else remW r pfun qj.1 qj.2) :=
              Summable.of_nonneg_of_le (fun qj => by split_ifs <;> simp [remW_nonneg hr hp])
                hle hW
            exact hsumm.mul_left (2 * supNorm ε)
          exact hdom
        · unfold remTermT
          by_cases hc : remCond r pfun T qj.1 qj.2
          · rw [if_pos hc, if_pos hc, sub_self, abs_zero]; simp
          · rw [if_neg hc, if_neg hc, sub_zero]
            exact abs_fullTerm_le_remW hr hp hε qj
    _ = (2 * supNorm ε) * (∑' qj : ℕ × ℕ,
          (if remCond r pfun T qj.1 qj.2 then 0 else remW r pfun qj.1 qj.2)) := by
        rw [tsum_mul_left]
    _ = supNorm ε * (Binf r pfun - BT r pfun T) := by
        rw [hBdiff]
        have hh : (∑' qj : ℕ × ℕ,
            (if remCond r pfun T qj.1 qj.2 then 0 else remW r pfun qj.1 qj.2)) =
            (∑' qj : ℕ × ℕ, (remW r pfun qj.1 qj.2 - remWeightT r pfun T qj)) := by
          apply tsum_congr
          intro qj
          unfold remWeightT
          split_ifs <;> ring
        rw [hh]
        ring

lemma BT_tendsto_Binf {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    Tendsto (fun T : ℝ => BT r pfun T) atTop (𝓝 (Binf r pfun)) := by
  classical
  have hW := summable_remWPair hr hp
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun T qj => remWeightT r pfun T qj)
    (g := fun qj : ℕ × ℕ => remW r pfun qj.1 qj.2)
    (bound := fun qj : ℕ × ℕ => remW r pfun qj.1 qj.2) hW
    (fun qj => by
      have hev : ∀ᶠ T : ℝ in atTop, remCond r pfun T qj.1 qj.2 := by
        filter_upwards [Filter.eventually_gt_atTop
          (Real.artanh (r * ((qj.1 + 1 : ℕ) : ℝ) / (rungP pfun qj.1 qj.2 : ℝ)))] with T hT
        exact hT
      have hEq : (fun _ : ℝ => remW r pfun qj.1 qj.2) =ᶠ[atTop]
          (fun T : ℝ => remWeightT r pfun T qj) := by
        filter_upwards [hev] with T hT
        unfold remWeightT
        rw [if_pos hT]
      exact Filter.Tendsto.congr' hEq tendsto_const_nhds)
    (by filter_upwards with T qj
        unfold remWeightT
        by_cases hc : remCond r pfun T qj.1 qj.2
        · rw [if_pos hc, Real.norm_eq_abs, abs_of_nonneg (remW_nonneg hr hp _ _)]
        · rw [if_neg hc, norm_zero]
          exact remW_nonneg hr hp _ _)
  have hEqT : (fun T : ℝ => BT r pfun T) = fun T : ℝ => 2 * ∑' qj : ℕ × ℕ,
      remWeightT r pfun T qj := by
    funext T
    exact BT_eq_tsum hr hp T
  have hEqInf : Binf r pfun = 2 * ∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2 :=
    Binf_eq_tsum hr hp
  rw [hEqT, hEqInf]
  exact h.const_mul 2


/-! ## The convergence class corollary and the main theorem statements -/

lemma Binf_nonneg {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    0 ≤ Binf r pfun := by
  rw [Binf_eq_tsum hr hp]
  have hW := summable_remWPair hr hp
  have h0 : 0 ≤ ∑' qj : ℕ × ℕ, remW r pfun qj.1 qj.2 :=
    tsum_nonneg (fun qj => remW_nonneg hr hp qj.1 qj.2)
  linarith

lemma BT_nonneg {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) (T : ℝ) :
    0 ≤ BT r pfun T := by
  rw [BT_eq_tsum hr hp T]
  have hT := summable_remWeightT hr hp T
  have h0 : 0 ≤ ∑' qj : ℕ × ℕ, remWeightT r pfun T qj := by
    apply tsum_nonneg
    intro qj
    unfold remWeightT
    split_ifs
    · exact remW_nonneg hr hp _ _
    · exact le_rfl
  linarith

lemma tendsto_Phi_sub_Lfun_div {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) {ε : Twist} (hε : BoundedTwist ε) :
    Tendsto (fun T : ℝ => Phi r T ε / T - Lfun r pfun ε T / T) atTop (𝓝 0) := by
  have hR := Rfun_tendsto_Rinf (r := r) (pfun := pfun) hr hp hε
  have hG : Tendsto (fun T : ℝ =>
      axisSum ε + Rinf r pfun ε + (Rfun r pfun ε T - Rinf r pfun ε))
      atTop (𝓝 (axisSum ε + Rinf r pfun ε)) := by
    have h1 : Tendsto (fun T : ℝ =>
        axisSum ε + Rinf r pfun ε + (Rfun r pfun ε T - Rinf r pfun ε))
        atTop (𝓝 (axisSum ε + Rinf r pfun ε + (Rinf r pfun ε - Rinf r pfun ε))) :=
      tendsto_const_nhds.add (hR.sub tendsto_const_nhds)
    simpa using h1
  have hF : Tendsto (fun T : ℝ => Phi r T ε - Lfun r pfun ε T)
      atTop (𝓝 (axisSum ε + Rinf r pfun ε)) := by
    refine Filter.Tendsto.congr' ?_ hG
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have h := thm_rung_general (T := T) hr hp hε hT
    linarith
  have hdiv : Tendsto (fun T : ℝ => (Phi r T ε - Lfun r pfun ε T) / T)
      atTop (𝓝 0) := hF.div_atTop Filter.tendsto_id
  have heq : (fun T : ℝ => Phi r T ε / T - Lfun r pfun ε T / T) =
      fun T : ℝ => (Phi r T ε - Lfun r pfun ε T) / T := by
    funext T
    ring
  rwa [heq]

/-- **Corollary `cor:rungS`** (convergence form): for bounded `ε`, `ε ∈ S` iff the
rung series divided by `T` converges, and the limit is the amplitude. -/
theorem cor_rungS_iff {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) (L : ℝ) :
    HasAmplitude r ε L ↔
      Tendsto (fun T : ℝ => Lfun r pfun ε T / T) atTop (𝓝 L) := by
  have hD := tendsto_Phi_sub_Lfun_div (r := r) (pfun := pfun) hr hp hε
  constructor
  · intro hL
    have h := hL.sub hD
    simpa [HasAmplitude] using h
  · intro hL
    have h := hL.add hD
    simpa [HasAmplitude] using h

theorem cor_rungS_mem {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    ε ∈ S r ↔ ∃ L : ℝ,
      Tendsto (fun T : ℝ => Lfun r pfun ε T / T) atTop (𝓝 L) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, (cor_rungS_iff hr hp hε L).mp hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, (cor_rungS_iff hr hp hε L).mpr hL⟩

/-- **Theorem `thm:rung`** (decomposition) for `p_q = ⌈q r⌉` at irrational `r > 0`. -/
theorem thm_rung_ceil {r T : ℝ} (hr : 0 < r) (hirr : Irrational r)
    {ε : Twist} (hε : BoundedTwist ε) (hT : 0 < T) :
    Phi r T ε = axisSum ε + Lfun r (pCeil r) ε T + Rfun r (pCeil r) ε T :=
  thm_rung_general (r := r) (T := T) hr (rungHyp_pCeil hr hirr) hε hT

/-- The bound of **Theorem `thm:rung`** for `p_q = ⌈q r⌉`. -/
theorem thm_rung_ceil_bound {r T : ℝ} (hr : 0 < r) (hirr : Irrational r)
    {ε : Twist} (hε : BoundedTwist ε) (hT : 0 < T) :
    |Rfun r (pCeil r) ε T| ≤ supNorm ε * BT r (pCeil r) T ∧
    BT r (pCeil r) T ≤ Binf r (pCeil r) ∧
    Binf r (pCeil r) < 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by
  have hp := rungHyp_pCeil hr hirr
  exact ⟨abs_Rfun_le hr hp hε, BT_le_Binf hr hp T, Binf_lt_env hr hp⟩

/-- **Theorem `thm:rung`** with `p_q = ⌊q r⌋ + 1`, valid for every `r > 0`. -/
theorem thm_rung_floorSucc {r T : ℝ} (hr : 0 < r)
    {ε : Twist} (hε : BoundedTwist ε) (hT : 0 < T) :
    Phi r T ε = axisSum ε + Lfun r (pFloorSucc r) ε T + Rfun r (pFloorSucc r) ε T :=
  thm_rung_general (r := r) (T := T) hr (rungHyp_pFloorSucc hr) hε hT

theorem thm_rung_floorSucc_bound {r T : ℝ} (hr : 0 < r)
    {ε : Twist} (hε : BoundedTwist ε) (hT : 0 < T) :
    |Rfun r (pFloorSucc r) ε T| ≤ supNorm ε * BT r (pFloorSucc r) T ∧
    BT r (pFloorSucc r) T ≤ Binf r (pFloorSucc r) ∧
    Binf r (pFloorSucc r) < 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by
  have hp := rungHyp_pFloorSucc hr
  exact ⟨abs_Rfun_le hr hp hε, BT_le_Binf hr hp T, Binf_lt_env hr hp⟩

theorem cor_rungS_ceil_mem {r : ℝ} (hr : 0 < r) (hirr : Irrational r)
    {ε : Twist} (hε : BoundedTwist ε) :
    ε ∈ S r ↔ ∃ L : ℝ,
      Tendsto (fun T : ℝ => Lfun r (pCeil r) ε T / T) atTop (𝓝 L) :=
  cor_rungS_mem hr (rungHyp_pCeil hr hirr) hε

theorem cor_rungS_floorSucc_mem {r : ℝ} (hr : 0 < r)
    {ε : Twist} (hε : BoundedTwist ε) :
    ε ∈ S r ↔ ∃ L : ℝ,
      Tendsto (fun T : ℝ => Lfun r (pFloorSucc r) ε T / T) atTop (𝓝 L) :=
  cor_rungS_mem hr (rungHyp_pFloorSucc hr) hε


/-! ## Optimality of `B(r)` at fixed `r`, and packaged corollary -/

lemma Rfun_const_one (r : ℝ) (pfun : ℕ → ℕ) (T : ℝ) :
    Rfun r pfun (fun _ : Pt => (1 : ℝ)) T = BT r pfun T := by
  classical
  unfold Rfun BT
  have hinner : ∀ q : ℕ,
      (∑' j : ℕ, if remCond r pfun T q j then
          ((1 : ℝ) + 1) * remW r pfun q j else 0) =
      2 * (∑' j : ℕ, if remCond r pfun T q j then remW r pfun q j else 0) := by
    intro q
    rw [← tsum_mul_left]
    congr 1
    funext j
    split_ifs <;> norm_num
  simp_rw [hinner]
  rw [tsum_mul_left]

/-- The constant `B(r)` is attained by the constant twist `ε ≡ 1` as `T → ∞`. -/
theorem Binf_attained_const_one {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun) :
    Tendsto (fun T : ℝ => |Rfun r pfun (fun _ : Pt => (1 : ℝ)) T|)
      atTop (𝓝 (Binf r pfun)) := by
  have hBT := BT_tendsto_Binf (r := r) (pfun := pfun) hr hp
  have h := hBT.abs
  have hB := Binf_nonneg hr hp
  rw [abs_of_nonneg hB] at h
  refine Filter.Tendsto.congr' ?_ h
  filter_upwards with T
  rw [Rfun_const_one]

/-- Packaged form of Corollary `cor:rungS`. -/
theorem cor_rungS {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => fullTerm r pfun ε qj) ∧
    Tendsto (fun T : ℝ => Rfun r pfun ε T) atTop (𝓝 (Rinf r pfun ε)) ∧
    (∀ T : ℝ, |Rinf r pfun ε - Rfun r pfun ε T| ≤
        supNorm ε * (Binf r pfun - BT r pfun T)) ∧
    (ε ∈ S r ↔ ∃ L : ℝ,
        Tendsto (fun T : ℝ => Lfun r pfun ε T / T) atTop (𝓝 L)) ∧
    (∀ L : ℝ, HasAmplitude r ε L ↔
        Tendsto (fun T : ℝ => Lfun r pfun ε T / T) atTop (𝓝 L)) :=
  ⟨summable_fullTerm hr hp hε,
   Rfun_tendsto_Rinf hr hp hε,
   fun T => abs_Rinf_sub_Rfun_le hr hp hε,
   cor_rungS_mem hr hp hε,
   fun L => cor_rungS_iff hr hp hε L⟩


/-! ## Sharpness of the closed constant over `r` -/

lemma delta_pFloorSucc_eq {N : ℕ} {η : ℝ} (hN : 1 ≤ N) (q : ℕ) (hq : 0 < q)
    (hη0 : 0 < η) (hη1 : η < 1) (hηq : (q : ℝ) * η ≤ 1) :
    delta ((N : ℝ) - η) (pFloorSucc ((N : ℝ) - η)) q = (q : ℝ) * η := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNqpos : 0 < N * q := Nat.mul_pos (by omega) hq
  have hNq1 : 1 ≤ N * q := by omega
  have hηqpos : 0 < (q : ℝ) * η := mul_pos hqpos hη0
  have hx_nonneg : 0 ≤ ((N : ℝ) - η) * (q : ℝ) := by
    have hNr : 0 < (N : ℝ) - η := by linarith
    positivity
  have hfloor : ⌊((N : ℝ) - η) * (q : ℝ)⌋₊ = N * q - 1 := by
    rw [Nat.floor_eq_iff hx_nonneg]
    constructor
    · have hcast : ((N * q - 1 : ℕ) : ℝ) = (N : ℝ) * (q : ℝ) - 1 := by
        rw [Nat.cast_sub hNq1]
        push_cast
        ring
      rw [hcast]
      nlinarith
    · have hcast : ((N * q - 1 : ℕ) : ℝ) + 1 = (N : ℝ) * (q : ℝ) := by
        rw [Nat.cast_sub hNq1]
        push_cast
        ring
      rw [hcast]
      nlinarith
  have hp : pFloorSucc ((N : ℝ) - η) q = N * q := by
    unfold pFloorSucc
    rw [hfloor]
    exact Nat.sub_add_cancel hNq1
  unfold delta
  rw [hp]
  push_cast
  ring

lemma exists_partial_zeta3_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, (1 - δ) * zeta3 ≤
      ∑ i ∈ Finset.range Q, ((((i + 1 : ℕ) : ℝ)⁻¹) ^ 3) := by
  let f : ℕ → ℝ := fun i => ((((i + 1 : ℕ) : ℝ)⁻¹) ^ 3)
  have hf : Summable f := summable_zeta3_shift
  have hlim : Tendsto (fun Q : ℕ => ∑ i ∈ Finset.range Q, f i) atTop (𝓝 zeta3) := by
    have h := hf.hasSum.tendsto_sum_nat
    simpa [f, zeta3] using h
  have hzeta_pos : 0 < zeta3 := by
    have h1 : (1 : ℝ) ≤ zeta3 := by
      unfold zeta3
      have hle := (summable_zeta3_shift.sum_le_tsum (Finset.range 1)
        (fun i hi => by positivity))
      simpa using hle
    linarith
  have hev : ∀ᶠ Q : ℕ in atTop, (1 - δ) * zeta3 ≤ ∑ i ∈ Finset.range Q, f i := by
    have hball : ∀ᶠ Q : ℕ in atTop, dist (∑ i ∈ Finset.range Q, f i) zeta3 < δ * zeta3 :=
      Metric.tendsto_nhds.mp hlim (δ * zeta3) (mul_pos hδ hzeta_pos)
    filter_upwards [hball] with Q hQ
    rw [Real.dist_eq] at hQ
    have hgt := (abs_lt.mp hQ).1
    nlinarith
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp hev
  exact ⟨Q, hQ Q le_rfl⟩


lemma inv_cube_mul3 (a b c : ℝ) :
    a⁻¹ ^ 3 * (b⁻¹ ^ 3 * c⁻¹ ^ 3) = (a * b * c)⁻¹ ^ 3 := by
  rw [← mul_pow, ← mul_pow]
  congr 1
  rw [mul_inv, mul_inv]
  ring

/-- Lower bound for each box term `remW` at `r = N − η` and `p_q = ⌊q r⌋ + 1`. -/
lemma remW_lower_box {N Q0 J0 : ℕ} {η γ : ℝ}
    (hN1 : 1 ≤ N) (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hQη : (Q0 : ℝ) * η ≤ γ / 2)
    (hNbig : ((J0 + 1 : ℕ) : ℝ) + γ / 2 ≤ γ * (N : ℝ))
    {q j : ℕ} (hq : q + 1 ≤ Q0) (hj : j + 1 ≤ J0) :
    ((1 + γ) ^ 2)⁻¹ ^ 3 *
        ((2 * ((N : ℝ) - η))⁻¹ ^ 3 * envPair ((N : ℝ) - η) (q, j)) ≤
      remW ((N : ℝ) - η) (pFloorSucc ((N : ℝ) - η)) q j := by
  let r : ℝ := (N : ℝ) - η
  let q1 : ℕ := q + 1
  let j1 : ℕ := j + 1
  have hN1c : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hrpos : 0 < r := by
    dsimp [r]
    linarith
  have hr_ge : (N : ℝ) / 2 ≤ r := by
    dsimp [r]
    linarith
  have hq1pos : (0 : ℝ) < (q1 : ℝ) := by dsimp [q1]; positivity
  have hj1pos : (0 : ℝ) < (j1 : ℝ) := by dsimp [j1]; positivity
  have hq1ge : (1 : ℝ) ≤ (q1 : ℝ) := by dsimp [q1]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
  have hj1ge : (1 : ℝ) ≤ (j1 : ℝ) := by dsimp [j1]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  -- `δ_{q+1} = (q+1) η`
  have hqQ : (q1 : ℝ) ≤ (Q0 : ℝ) := by
    dsimp [q1]
    exact_mod_cast hq
  have hδle : (q1 : ℝ) * η ≤ γ / 2 := by
    nlinarith [hQη, hqQ, hη0]
  have hδeq : delta r (pFloorSucc r) (q + 1) = (q1 : ℝ) * η := by
    dsimp [r, q1]
    apply delta_pFloorSucc_eq hN1 (q + 1) (Nat.succ_pos q) hη0 (by linarith)
    have : ((q + 1 : ℕ) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hq
    nlinarith [hQη, this, hη0, hγ1]
  have hδ0 : 0 ≤ delta r (pFloorSucc r) (q + 1) := by
    rw [hδeq]
    positivity
  -- the two factors of `Q`
  have hfac1 : delta r (pFloorSucc r) (q + 1) + (j1 : ℝ) ≤ (1 + γ) * (j1 : ℝ) := by
    rw [hδeq]
    have : (q1 : ℝ) * η ≤ γ * (j1 : ℝ) := by
      calc (q1 : ℝ) * η ≤ γ / 2 := hδle
        _ ≤ γ * (j1 : ℝ) := by nlinarith [hγ0, hj1ge]
    linarith
  have h2rq_ge_N : (N : ℝ) ≤ 2 * r * (q1 : ℝ) := by
    have h2r : (N : ℝ) ≤ 2 * r := by linarith
    nlinarith [h2r, hq1ge, hrpos]
  have hfac2 : 2 * r * (q1 : ℝ) + delta r (pFloorSucc r) (q + 1) + (j1 : ℝ) ≤
      (1 + γ) * (2 * r * (q1 : ℝ)) := by
    have hjle : (j1 : ℝ) ≤ (J0 : ℝ) := by
      dsimp [j1]
      exact_mod_cast hj
    have hj1le : (j1 : ℝ) ≤ ((J0 + 1 : ℕ) : ℝ) := by
      dsimp [j1]
      exact_mod_cast Nat.le_succ_of_le hj
    have hδj : (q1 : ℝ) * η + (j1 : ℝ) ≤ γ * (2 * r * (q1 : ℝ)) := by
      have hb : (q1 : ℝ) * η + (j1 : ℝ) ≤ γ * (N : ℝ) := by
        have : (q1 : ℝ) * η ≤ γ / 2 := hδle
        nlinarith [this, hj1le, hNbig]
      nlinarith [hb, h2rq_ge_N, hγ0]
    rw [hδeq]
    nlinarith [hδj, hγ0]
  have hQle : Qnat r (rungP (pFloorSucc r) q j) (q + 1) ≤
      (1 + γ) ^ 2 * (2 * r * (q1 : ℝ) * (j1 : ℝ)) := by
    rw [Qnat_rungP_factor]
    have hprod := mul_le_mul hfac1 hfac2
      (by positivity : 0 ≤ 2 * r * (q1 : ℝ) + delta r (pFloorSucc r) (q + 1) + (j1 : ℝ))
      (by positivity : 0 ≤ (1 + γ) * (j1 : ℝ))
    calc (delta r (pFloorSucc r) (q + 1) + (j1 : ℝ)) *
          (2 * r * ((q + 1 : ℕ) : ℝ) + delta r (pFloorSucc r) (q + 1) + (j1 : ℝ))
        ≤ ((1 + γ) * (j1 : ℝ)) * ((1 + γ) * (2 * r * (q1 : ℝ))) := hprod
      _ = (1 + γ) ^ 2 * (2 * r * (q1 : ℝ) * (j1 : ℝ)) := by ring
  have hQpos : 0 < Qnat r (rungP (pFloorSucc r) q j) (q + 1) := by
    have hp := rungHyp_pFloorSucc hrpos
    exact Qnat_pos_of_pos hrpos hp (q := q + 1) (j := j + 1) (Nat.succ_pos q)
  let D : ℝ := 2 * r * (q1 : ℝ) * (j1 : ℝ)
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hCpos : 0 < (1 + γ) ^ 2 * D := by positivity
  have hQleD : Qnat r (rungP (pFloorSucc r) q j) (q + 1) ≤ (1 + γ) ^ 2 * D := by
    simpa [D] using hQle
  have hinv : ((1 + γ) ^ 2 * D)⁻¹ ≤ (Qnat r (rungP (pFloorSucc r) q j) (q + 1))⁻¹ :=
    inv_anti₀ hQpos hQleD
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hCpos.le) hinv 3
  -- identify `D⁻¹ ^ 3` with `(2r)^{-3} envPair`
  have hDenv : (2 * r)⁻¹ ^ 3 * envPair r (q, j) = D⁻¹ ^ 3 := by
    dsimp [D, q1, j1, envPair]
    rw [inv_cube_mul3 (2 * r) ((q + 1 : ℕ) : ℝ) ((j + 1 : ℕ) : ℝ)]
  have hfactor : (((1 + γ) ^ 2 * D)⁻¹) ^ 3 =
      ((1 + γ) ^ 2)⁻¹ ^ 3 * D⁻¹ ^ 3 := by
    rw [show ((1 + γ) ^ 2 * D) = ((1 + γ) ^ 2) * D by rfl]
    rw [mul_inv]
    ring
  calc ((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 * envPair r (q, j))
      = ((1 + γ) ^ 2)⁻¹ ^ 3 * D⁻¹ ^ 3 := by rw [hDenv]
    _ = (((1 + γ) ^ 2 * D)⁻¹) ^ 3 := hfactor.symm
    _ ≤ (Qnat r (rungP (pFloorSucc r) q j) (q + 1))⁻¹ ^ 3 := hpow
    _ = remW r (pFloorSucc r) q j := rfl


lemma zeta3_pos : 0 < zeta3 := by
  have h1 : (1 : ℝ) ≤ zeta3 := by
    unfold zeta3
    have hle := (summable_zeta3_shift.sum_le_tsum (Finset.range 1)
      (fun i hi => by positivity))
    simpa using hle
  linarith

lemma ratio_ge_one_sub_of_box {N Q0 : ℕ} {η γ δ1 ε : ℝ}
    (hN1 : 1 ≤ N) (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hQη : (Q0 : ℝ) * η ≤ γ / 2)
    (hNbig : ((Q0 + 1 : ℕ) : ℝ) + γ / 2 ≤ γ * (N : ℝ))
    (hQpos : 1 ≤ Q0)
    (hpartial : (1 - δ1) * zeta3 ≤
      ∑ i ∈ Finset.range Q0, ((((i + 1 : ℕ) : ℝ)⁻¹) ^ 3))
    (hδ1 : 0 ≤ δ1) (hδ1le : δ1 ≤ 1)
    (hprod : 1 - ε ≤ ((1 + γ) ^ 2)⁻¹ ^ 3 * (1 - δ1) ^ 2) :
    (1 - ε) * (2 * zeta3 ^ 2 * (2 * ((N : ℝ) - η))⁻¹ ^ 3) ≤
      Binf ((N : ℝ) - η) (pFloorSucc ((N : ℝ) - η)) := by
  let r : ℝ := (N : ℝ) - η
  have hN1c : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hp := rungHyp_pFloorSucc hrpos
  have hW := summable_remWPair hrpos hp
  let f : ℕ → ℝ := fun i => ((((i + 1 : ℕ) : ℝ)⁻¹) ^ 3)
  let S : Finset (ℕ × ℕ) := Finset.range Q0 ×ˢ Finset.range Q0
  have hbox_le : (∑ x ∈ S, remW r (pFloorSucc r) x.1 x.2) ≤
      ∑' x : ℕ × ℕ, remW r (pFloorSucc r) x.1 x.2 :=
    hW.sum_le_tsum S (fun x hx => remW_nonneg hrpos hp x.1 x.2)
  have hbox : ((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 *
        (∑ x ∈ S, envPair r x)) ≤
      ∑ x ∈ S, remW r (pFloorSucc r) x.1 x.2 := by
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_le_sum
    rintro ⟨q, j⟩ hx
    rw [Finset.mem_product] at hx
    have hxq : q < Q0 := Finset.mem_range.mp hx.1
    have hxj : j < Q0 := Finset.mem_range.mp hx.2
    have hq : q + 1 ≤ Q0 := by omega
    have hj : j + 1 ≤ Q0 := by omega
    have h := remW_lower_box (N := N) (Q0 := Q0) (J0 := Q0) (η := η) (γ := γ)
      hN1 hη0 hη_half hγ0 hγ1 hQη hNbig hq hj
    calc (((1 + γ) ^ 2)⁻¹ ^ 3 * (2 * r)⁻¹ ^ 3) * envPair r (q, j)
        = ((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 * envPair r (q, j)) := by ring
      _ ≤ remW r (pFloorSucc r) q j := by simpa [r] using h
  have hboxEnv : (∑ x ∈ S, envPair r x) =
      (∑ i ∈ Finset.range Q0, f i) * (∑ j ∈ Finset.range Q0, f j) := by
    rw [Finset.sum_product]
    have hinner : ∀ q ∈ Finset.range Q0,
        (∑ j ∈ Finset.range Q0, envPair r (q, j)) =
        f q * (∑ j ∈ Finset.range Q0, f j) := by
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold envPair f
      ring
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_mul]
  have hpartial_nonneg : 0 ≤ (1 - δ1) * zeta3 := by
    have hz := zeta3_pos
    nlinarith
  have hpartial_sq : ((1 - δ1) * zeta3) ^ 2 ≤
      (∑ i ∈ Finset.range Q0, f i) * (∑ i ∈ Finset.range Q0, f i) := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range Q0, f i := by
      apply Finset.sum_nonneg
      intro i hi
      dsimp [f]
      positivity
    have h := mul_self_le_mul_self hpartial_nonneg hpartial
    simpa [f, sq] using h
  have hboxEnv_ge : (1 - δ1) ^ 2 * zeta3 ^ 2 ≤ ∑ x ∈ S, envPair r x := by
    rw [hboxEnv]
    have h := hpartial_sq
    nlinarith
  have hBinf_eq : Binf r (pFloorSucc r) =
      2 * (∑' x : ℕ × ℕ, remW r (pFloorSucc r) x.1 x.2) :=
    Binf_eq_tsum hrpos hp
  have hmain : Binf r (pFloorSucc r) ≥
      2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 *
        ((1 - δ1) ^ 2 * zeta3 ^ 2))) := by
    rw [hBinf_eq]
    have h1 : 2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 *
          (∑ x ∈ S, envPair r x))) ≤
        2 * (∑ x ∈ S, remW r (pFloorSucc r) x.1 x.2) := by
      have hbox' := hbox
      have := mul_le_mul_of_nonneg_left hbox' (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [this]
    have h2 : 2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 *
          ((1 - δ1) ^ 2 * zeta3 ^ 2))) ≤
        2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 * (∑ x ∈ S, envPair r x))) := by
      have hcoef : 0 ≤ ((1 + γ) ^ 2)⁻¹ ^ 3 * (2 * r)⁻¹ ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hboxEnv_ge (by positivity : 0 ≤ 2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * (2 * r)⁻¹ ^ 3))
      nlinarith [this]
    have h3 : 2 * (∑ x ∈ S, remW r (pFloorSucc r) x.1 x.2) ≤
        2 * (∑' x : ℕ × ℕ, remW r (pFloorSucc r) x.1 x.2) := by
      linarith [mul_le_mul_of_nonneg_left hbox_le (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hgoal : (1 - ε) * (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) ≤
      2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 * ((1 - δ1) ^ 2 * zeta3 ^ 2))) := by
    have hpos : 0 ≤ (2 * r)⁻¹ ^ 3 * zeta3 ^ 2 := by positivity
    nlinarith [hprod, hpos, mul_le_mul_of_nonneg_right hprod hpos]
  calc (1 - ε) * (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3)
      ≤ 2 * (((1 + γ) ^ 2)⁻¹ ^ 3 * ((2 * r)⁻¹ ^ 3 * ((1 - δ1) ^ 2 * zeta3 ^ 2))) := hgoal
    _ ≤ Binf r (pFloorSucc r) := hmain


/-- Sharpness of the closed constant over `r`: `B(r)/(2 ζ(3)² (2r)^{-3}) → 1`
as `r → N⁻`, `N → ∞`. -/
theorem Binf_sharp_over_r :
    ∀ ε > 0, ∃ N0 : ℕ, ∃ δ > 0, ∀ N : ℕ, N ≥ N0 → ∀ η : ℝ,
      0 < η → η < δ →
        |Binf ((N : ℝ) - η) (pFloorSucc ((N : ℝ) - η)) /
          (2 * zeta3 ^ 2 * (2 * ((N : ℝ) - η))⁻¹ ^ 3) - 1| < ε := by
  intro ε hε
  let e : ℝ := min ε (1 / 2)
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he_le_eps : e ≤ ε := min_le_left _ _
  have he_le_half : e ≤ 1 / 2 := min_le_right _ _
  let γ : ℝ := e / 1000
  let δ1 : ℝ := e / 1000
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
  have hδ1pos : 0 < δ1 := by dsimp [δ1]; positivity
  have hδ1nonneg : 0 ≤ δ1 := le_of_lt hδ1pos
  have hδ1le : δ1 ≤ 1 := by dsimp [δ1]; linarith
  have hδ1lt1 : δ1 < 1 := by dsimp [δ1]; linarith
  obtain ⟨Q0, hQ0⟩ := exists_partial_zeta3_ge hδ1pos
  have hQ0pos : 1 ≤ Q0 := by
    by_contra h
    have hzero : Q0 = 0 := by omega
    subst hzero
    simp at hQ0
    have hpos : 0 < (1 - δ1) * zeta3 := mul_pos (by linarith) zeta3_pos
    linarith
  have hprod : 1 - e / 2 ≤ ((1 + γ) ^ 2)⁻¹ ^ 3 * (1 - δ1) ^ 2 := by
    have h2 : γ ^ 2 ≤ γ := by
      simpa using pow_le_pow_of_le_one hγ0.le hγ1 (show 1 ≤ 2 by norm_num) (a := γ)
    have h3 : γ ^ 3 ≤ γ := by
      simpa using pow_le_pow_of_le_one hγ0.le hγ1 (show 1 ≤ 3 by norm_num) (a := γ)
    have h4 : γ ^ 4 ≤ γ := by
      simpa using pow_le_pow_of_le_one hγ0.le hγ1 (show 1 ≤ 4 by norm_num) (a := γ)
    have h5 : γ ^ 5 ≤ γ := by
      simpa using pow_le_pow_of_le_one hγ0.le hγ1 (show 1 ≤ 5 by norm_num) (a := γ)
    have h6 : γ ^ 6 ≤ γ := by
      simpa using pow_le_pow_of_le_one hγ0.le hγ1 (show 1 ≤ 6 by norm_num) (a := γ)
    have hpow_le : (1 + γ) ^ 6 ≤ 1 + 63 * γ := by
      have hexp : (1 + γ) ^ 6 = 1 + 6 * γ + 15 * γ ^ 2 + 20 * γ ^ 3 +
          15 * γ ^ 4 + 6 * γ ^ 5 + γ ^ 6 := by ring
      rw [hexp]
      nlinarith [h2, h3, h4, h5, h6, hγ0]
    have h_inv : 1 - 63 * γ ≤ ((1 + γ) ^ 6)⁻¹ := by
      have hpos6 : 0 < (1 + γ) ^ 6 := by positivity
      have hmul0 : (1 - 63 * γ) * (1 + γ) ^ 6 ≤ 1 := by
        have hnonneg : 0 ≤ 1 - 63 * γ := by dsimp [γ]; linarith [he_le_half]
        calc (1 - 63 * γ) * (1 + γ) ^ 6 ≤ (1 - 63 * γ) * (1 + 63 * γ) := by
              exact mul_le_mul_of_nonneg_left hpow_le hnonneg
          _ ≤ 1 := by nlinarith [sq_nonneg γ]
      have := mul_le_mul_of_nonneg_right hmul0 (inv_nonneg.mpr hpos6.le)
      have heq : (1 - 63 * γ) * (1 + γ) ^ 6 * ((1 + γ) ^ 6)⁻¹ = 1 - 63 * γ := by
        rw [mul_assoc, mul_inv_cancel₀ hpos6.ne', mul_one]
      calc 1 - 63 * γ = (1 - 63 * γ) * (1 + γ) ^ 6 * ((1 + γ) ^ 6)⁻¹ := heq.symm
        _ ≤ 1 * ((1 + γ) ^ 6)⁻¹ := this
        _ = ((1 + γ) ^ 6)⁻¹ := one_mul _
    have hsquare : (1 - δ1) ^ 2 ≥ 1 - 2 * δ1 := by nlinarith [sq_nonneg δ1]
    have hrewrite : ((1 + γ) ^ 2)⁻¹ ^ 3 = ((1 + γ) ^ 6)⁻¹ := by
      rw [inv_pow]
      congr 1
      ring
    rw [hrewrite]
    have hsq_nonneg : 0 ≤ 1 - 2 * δ1 := by dsimp [δ1]; linarith [he_le_half]
    have hmul := mul_le_mul h_inv hsquare hsq_nonneg (by positivity : 0 ≤ ((1 + γ) ^ 6)⁻¹)
    have htarget : 1 - e / 2 ≤ (1 - 63 * γ) * (1 - 2 * δ1) := by
      dsimp [γ, δ1]; nlinarith [he0]
    linarith
  let η0 : ℝ := min (1 / 4) (γ / (2 * (Q0 : ℝ)))
  have hη0pos : 0 < η0 := by
    apply lt_min
    · norm_num
    · apply div_pos hγ0
      have : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0pos
      positivity
  obtain ⟨Nbig, hNbig⟩ := exists_nat_ge ((((Q0 + 1 : ℕ) : ℝ) + γ / 2) / γ)
  refine ⟨max Nbig 1, η0, hη0pos, ?_⟩
  intro N hN η hηpos hηlt
  have hNge : Nbig ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hη_quarter : η ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hηlt (min_le_left _ _))
  have hη_half : η < 1 / 2 := by linarith
  have hη_gamma : η < γ / (2 * (Q0 : ℝ)) := lt_of_lt_of_le hηlt (min_le_right _ _)
  have hQ0real : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0pos
  have hQη : (Q0 : ℝ) * η ≤ γ / 2 := by
    have := mul_lt_mul_of_pos_left hη_gamma hQ0real
    have hcalc : (Q0 : ℝ) * (γ / (2 * (Q0 : ℝ))) = γ / 2 := by
      field_simp [hQ0real.ne']
    linarith
  have hNbig' : ((Q0 + 1 : ℕ) : ℝ) + γ / 2 ≤ γ * (N : ℝ) := by
    have hNbig_ge : (((Q0 + 1 : ℕ) : ℝ) + γ / 2) / γ ≤ (Nbig : ℝ) := hNbig
    have hNgeR : (Nbig : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
    have h1 : (((Q0 + 1 : ℕ) : ℝ) + γ / 2) / γ ≤ (N : ℝ) := le_trans hNbig_ge hNgeR
    have := mul_le_mul_of_nonneg_left h1 hγ0.le
    field_simp [hγ0.ne'] at this
    linarith
  have hlower := ratio_ge_one_sub_of_box (N := N) (Q0 := Q0) (η := η)
    (γ := γ) (δ1 := δ1) (ε := e / 2)
    hN1 hηpos hη_half hγ0 hγ1 hQη hNbig' hQ0pos hQ0 hδ1nonneg hδ1le hprod
  let r : ℝ := (N : ℝ) - η
  have hN1c : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hrpos : 0 < r := by dsimp [r]; linarith
  have hupper : Binf r (pFloorSucc r) ≤ 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by
    have := Binf_le_env (pfun := pFloorSucc r) hrpos (rungHyp_pFloorSucc hrpos)
    simpa using this
  have henvpos : 0 < 2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3 := by
    have hz := zeta3_pos
    positivity
  have hlow' : (1 - e / 2) * (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) ≤ Binf r (pFloorSucc r) := by
    simpa [r] using hlower
  have himpl : 1 - e / 2 ≤ Binf r (pFloorSucc r) / (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) := by
    rw [le_div_iff₀ henvpos]
    linarith
  have hratio_le : Binf r (pFloorSucc r) / (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) ≤ 1 := by
    rw [div_le_iff₀ henvpos]
    linarith
  have hupper_lt : Binf r (pFloorSucc r) / (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) < 1 + ε := by
    linarith
  have hlower_gt : 1 - ε < Binf r (pFloorSucc r) / (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) := by
    have : 1 - ε < 1 - e / 2 := by linarith
    linarith
  change |Binf r (pFloorSucc r) / (2 * zeta3 ^ 2 * (2 * r)⁻¹ ^ 3) - 1| < ε
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩


lemma zeta3_eq_riemannZeta : zeta3 = (riemannZeta (3 : ℂ)).re := by
  have h1 : riemannZeta (3 : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ 3 := by
    have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
    simpa using h
  have h2 : ((zeta3 : ℝ) : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ 3 := by
    rw [zeta3, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    push_cast
    rw [one_div, inv_pow]
  have h3 : ((zeta3 : ℝ) : ℂ) = riemannZeta (3 : ℂ) := by
    rw [h2, ← h1]
  rw [← h3, Complex.ofReal_re]

/-- The closed constant with Mathlib's `ζ(3) = (riemannZeta 3).re`. -/
theorem thm_rung_ceil_bound_riemannZeta {r T : ℝ} (hr : 0 < r) (hirr : Irrational r)
    {ε : Twist} (hε : BoundedTwist ε) (hT : 0 < T) :
    |Rfun r (pCeil r) ε T| ≤ supNorm ε * BT r (pCeil r) T ∧
    BT r (pCeil r) T ≤ Binf r (pCeil r) ∧
    Binf r (pCeil r) <
      2 * (riemannZeta (3 : ℂ)).re ^ 2 * (2 * r)⁻¹ ^ 3 := by
  have h := thm_rung_ceil_bound (r := r) (T := T) hr hirr hε hT
  simpa [zeta3_eq_riemannZeta] using h

/-- Packaged form of Corollary `cor:rungS` for `p_q = ⌈q r⌉`. -/
theorem cor_rungS_ceil {r : ℝ} (hr : 0 < r) (hirr : Irrational r)
    {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => fullTerm r (pCeil r) ε qj) ∧
    Tendsto (fun T : ℝ => Rfun r (pCeil r) ε T) atTop (𝓝 (Rinf r (pCeil r) ε)) ∧
    (∀ T : ℝ, |Rinf r (pCeil r) ε - Rfun r (pCeil r) ε T| ≤
        supNorm ε * (Binf r (pCeil r) - BT r (pCeil r) T)) ∧
    (ε ∈ S r ↔ ∃ L : ℝ,
        Tendsto (fun T : ℝ => Lfun r (pCeil r) ε T / T) atTop (𝓝 L)) := by
  have hp := rungHyp_pCeil hr hirr
  exact ⟨summable_fullTerm hr hp hε, Rfun_tendsto_Rinf hr hp hε,
    fun T => abs_Rinf_sub_Rfun_le hr hp hε, cor_rungS_mem hr hp hε⟩

/-- Packaged form of Corollary `cor:rungS` for `p_q = ⌊q r⌋ + 1`. -/
theorem cor_rungS_floorSucc {r : ℝ} (hr : 0 < r)
    {ε : Twist} (hε : BoundedTwist ε) :
    Summable (fun qj : ℕ × ℕ => fullTerm r (pFloorSucc r) ε qj) ∧
    Tendsto (fun T : ℝ => Rfun r (pFloorSucc r) ε T) atTop
      (𝓝 (Rinf r (pFloorSucc r) ε)) ∧
    (∀ T : ℝ, |Rinf r (pFloorSucc r) ε - Rfun r (pFloorSucc r) ε T| ≤
        supNorm ε * (Binf r (pFloorSucc r) - BT r (pFloorSucc r) T)) ∧
    (ε ∈ S r ↔ ∃ L : ℝ,
        Tendsto (fun T : ℝ => Lfun r (pFloorSucc r) ε T / T) atTop (𝓝 L)) := by
  have hp := rungHyp_pFloorSucc hr
  exact ⟨summable_fullTerm hr hp hε, Rfun_tendsto_Rinf hr hp hε,
    fun T => abs_Rinf_sub_Rfun_le hr hp hε, cor_rungS_mem hr hp hε⟩


/-- The two forms of the rung rapidity agree:
`T_q = artanh(r q / p_q) = ½ log(1 + 2 r q / δ_q)`. -/
lemma rungT_eq_half_log {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ} (hp : RungHyp r pfun)
    {q : ℕ} (hq : 0 < q) :
    rungT r pfun q = (1 / 2) * Real.log (1 + 2 * r * (q : ℝ) / delta r pfun q) := by
  unfold rungT
  have hδpos := delta_pos hp hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpq_pos : 0 < (pfun q : ℝ) := by
    have h1 := (hp q hq).1
    have : 0 < r * (q : ℝ) := mul_pos hr hqpos
    linarith
  have hx0 : 0 ≤ r * (q : ℝ) / (pfun q : ℝ) := by positivity
  have hx1 : r * (q : ℝ) / (pfun q : ℝ) < 1 := by
    rw [div_lt_one hpq_pos]
    exact (hp q hq).1
  have hxmem : r * (q : ℝ) / (pfun q : ℝ) ∈ Set.Icc (-1) 1 :=
    ⟨by linarith, le_of_lt hx1⟩
  rw [Real.artanh_eq_half_log hxmem]
  congr 1
  have heq : (1 + r * (q : ℝ) / (pfun q : ℝ)) / (1 - r * (q : ℝ) / (pfun q : ℝ)) =
      1 + 2 * r * (q : ℝ) / delta r pfun q := by
    have hden : (pfun q : ℝ) - r * (q : ℝ) ≠ 0 := by
      have := hδpos
      unfold delta at this
      linarith
    unfold delta
    field_simp [hpq_pos.ne', hden]
    ring
  rw [heq]

/-- If the unnormalised rung series converges then the twist has amplitude `0`. -/
lemma hasAmplitude_zero_of_Lfun_tendsto {r : ℝ} (hr : 0 < r) {pfun : ℕ → ℕ}
    (hp : RungHyp r pfun) {ε : Twist} (hε : BoundedTwist ε) {L : ℝ}
    (h : Tendsto (fun T : ℝ => Lfun r pfun ε T) atTop (𝓝 L)) :
    HasAmplitude r ε 0 := by
  have hdiv : Tendsto (fun T : ℝ => Lfun r pfun ε T / T) atTop (𝓝 0) :=
    h.div_atTop Filter.tendsto_id
  exact (cor_rungS_iff hr hp hε 0).mpr hdiv

end TwistedOpen
