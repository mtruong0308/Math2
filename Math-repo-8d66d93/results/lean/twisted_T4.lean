/-
# T4 of `results/tex/twisted.tex`: the `√2` arithmetic

This file formalises the exact arithmetic content of the twisted-amplitude note at
`r = √2`, i.e. of Theorem `thm:false` and its proof, together with the two
"equal weight" reduced directions used earlier in the note.

Paper notation (see `results/tex/twisted.tex`, Theorem `thm:false` and the paragraph
preceding it):

* `n_k = (P_k, Q_k)` is defined by `P_k + Q_k √2 = (3 + 2√2)^{k+1}`, `k ≥ 0`;
* `N_2(x,y) = x² − 2y²` is the norm form of `ℚ(√2)`; the two reduced directions
  `(3,1)` and `(5,3)` both have `N_2 = 7` and hence the same weight, which is what
  makes the converse of the ladder-mean theorem fail;
* the twist of Theorem `thm:false` is `ε(n) = b_k` on `n = (±P_k, ±Q_k)` with
  `b_k = (−1)^{⌊log₂(k+1)⌋}`, and `ε(n) = 1` otherwise. The proof uses the fact
  that "the block means of `b` have `liminf −1/3` and `limsup +1/3`".

What is proved here, all of it in Lean 4 + Mathlib without `sorry`:

1. `P k ^ 2 - 2 * Q k ^ 2 = 1` for every `k : ℕ` (`pell`), obtained from the
   multiplicativity of `Zsqrtd.norm` on `ℤ[√2]` rather than from an induction on the
   recursion — `norm (3 + 2√2) = 1`;
2. the defining real identity `(P k : ℝ) + (Q k : ℝ) * √2 = (3 + 2√2)^{k+1}`
   (`real_form`), from the ring homomorphism `ℤ[√2] → ℝ`, `a + b√2 ↦ a + b√2`, and
   the companion recursion `P_{k+1} = 3P_k + 4Q_k`, `Q_{k+1} = 2P_k + 3Q_k`
   (`P_succ`, `Q_succ`);
3. `N_2(3,1) = N_2(5,3) = 7` (`N2_three_one`, `N2_five_three`) together with
   `N_2(P_k,Q_k) = 1` and the resulting equality of the two weights
   (`weight_three_one_eq_weight_five_three`);
4. the block law for `b_k = (−1)^{⌊log₂(k+1)⌋}`: the exact block decomposition, the
   closed form `∑_{k<K} b_k` on the block boundaries `K = 2^J − 1`
   (`sum_range_pow_two_sub_one`), the running means of `b` have `liminf = −1/3` and
   `limsup = +1/3` (`running_mean_liminf`, `running_mean_limsup`), which is exactly
   the input the proof of Theorem `thm:false` uses.
-/
import Mathlib

noncomputable section

namespace TwistedSqrt2

/-! ## 1. The Pell points `n_k = (P_k, Q_k)` -/

/-- `3 + 2√2` as an element of `ℤ[√2]`. -/
def u : ℤ√(2) := ⟨3, 2⟩

@[simp] theorem re_u : u.re = 3 := rfl

@[simp] theorem im_u : u.im = 2 := rfl

/-- `N(3 + 2√2) = 9 − 2·4 = 1`: the fundamental unit of conductor one, positive norm. -/
theorem norm_u : Zsqrtd.norm u = 1 := by
  rw [Zsqrtd.norm_def]
  norm_num [u]

/-- Multiplicativity of the norm, in power form. -/
theorem norm_pow (z : ℤ√(2)) (n : ℕ) : Zsqrtd.norm (z ^ n) = Zsqrtd.norm z ^ n :=
  map_pow Zsqrtd.normMonoidHom z n

theorem norm_u_pow (k : ℕ) : Zsqrtd.norm (u ^ (k + 1)) = 1 := by
  rw [norm_pow, norm_u, one_pow]

/-- `P_k`, the rational part of `(3 + 2√2)^{k+1}`; `n_k = (P_k, Q_k)`. -/
def P (k : ℕ) : ℤ := (u ^ (k + 1)).re

/-- `Q_k`, the `√2`-coefficient of `(3 + 2√2)^{k+1}`; `n_k = (P_k, Q_k)`. -/
def Q (k : ℕ) : ℤ := (u ^ (k + 1)).im

@[simp] theorem P_zero : P 0 = 3 := rfl

@[simp] theorem Q_zero : Q 0 = 2 := rfl

theorem P_one : P 1 = 17 := by decide

theorem Q_one : Q 1 = 12 := by decide

/-- Multiplication by `3 + 2√2` on `ℤ[√2]`: `(a + b√2)(3 + 2√2) = (3a + 4b) + (2a + 3b)√2`. -/
theorem u_mul (a b : ℤ) : u * ⟨a, b⟩ = ⟨3 * a + 4 * b, 2 * a + 3 * b⟩ := by
  ext
  · simp [u, Zsqrtd.re_mul]
  · simp [u, Zsqrtd.im_mul]
    ring

/-- The recursion `P_{k+1} = 3P_k + 4Q_k` of the note's `n_k = (P_k, Q_k)`. -/
theorem P_succ (k : ℕ) : P (k + 1) = 3 * P k + 4 * Q k := by
  have h : u ^ (k + 1 + 1) = u * u ^ (k + 1) := by rw [pow_succ']
  simp only [P, Q, h, Zsqrtd.re_mul, re_u, im_u]
  ring

/-- The recursion `Q_{k+1} = 2P_k + 3Q_k` of the note's `n_k = (P_k, Q_k)`. -/
theorem Q_succ (k : ℕ) : Q (k + 1) = 2 * P k + 3 * Q k := by
  have h : u ^ (k + 1 + 1) = u * u ^ (k + 1) := by rw [pow_succ']
  simp only [P, Q, h, Zsqrtd.im_mul, re_u, im_u]
  ring

/-- The Pell points are positive: `P_k > 0` and `Q_k > 0` for every `k ≥ 0`. -/
theorem P_pos_and_Q_pos (k : ℕ) : 0 < P k ∧ 0 < Q k := by
  induction k with
  | zero => simp
  | succ k ih => rw [P_succ, Q_succ]; constructor <;> omega

/-- **The Pell equation**: `P_k² − 2Q_k² = 1` for every `k ≥ 0`. -/
theorem pell (k : ℕ) : P k ^ 2 - 2 * Q k ^ 2 = 1 := by
  have h : (u ^ (k + 1)).re * (u ^ (k + 1)).re - 2 * (u ^ (k + 1)).im * (u ^ (k + 1)).im
      = 1 := by
    rw [← Zsqrtd.norm_def]
    exact norm_u_pow k
  show (u ^ (k + 1)).re ^ 2 - 2 * (u ^ (k + 1)).im ^ 2 = 1
  rw [sq, sq]
  linarith [h]

/-! ## 2. `P_k + Q_k √2 = (3 + 2√2)^{k+1}` over `ℝ` -/

/-- The ring homomorphism `ℤ[√2] → ℝ`, `a + b√2 ↦ a + b√2`. -/
def toReal (z : ℤ√(2)) : ℝ := (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2

theorem sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
  rw [← sq, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

@[simp] theorem toReal_zero : toReal 0 = 0 := by simp [toReal]

@[simp] theorem toReal_one : toReal 1 = 1 := by simp [toReal]

theorem toReal_add (x y : ℤ√(2)) : toReal (x + y) = toReal x + toReal y := by
  simp only [toReal, Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
  ring

theorem toReal_mul (x y : ℤ√(2)) : toReal (x * y) = toReal x * toReal y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := by rw [sq, sqrt2_sq]
  simp only [toReal, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul]
  push_cast
  ring_nf
  rw [h2]

def toRealHom : ℤ√(2) →+* ℝ where
  toFun := toReal
  map_one' := toReal_one
  map_mul' := toReal_mul
  map_zero' := toReal_zero
  map_add' := toReal_add

theorem toReal_pow (k : ℕ) : toReal (u ^ (k + 1)) = toReal u ^ (k + 1) :=
  toRealHom.map_pow u (k + 1)

theorem toReal_u : toReal u = 3 + 2 * Real.sqrt 2 := by
  norm_num [toReal, u]

/-- **The defining real identity of the Pell points**:
`P_k + Q_k √2 = (3 + 2√2)^{k+1}` for every `k ≥ 0`. -/
theorem real_form (k : ℕ) :
    (P k : ℝ) + (Q k : ℝ) * Real.sqrt 2 = (3 + 2 * Real.sqrt 2) ^ (k + 1) := by
  have h : toReal (u ^ (k + 1)) = (3 + 2 * Real.sqrt 2) ^ (k + 1) := by
    rw [toReal_pow, toReal_u]
  simpa only [toReal, P, Q, Int.cast_add, Int.cast_mul] using h

/-- The recursion at the level of the real identity, as the note writes it:
`(P_{k+1} + Q_{k+1}√2) = (P_k + Q_k√2)(3 + 2√2)`. -/
theorem real_rec (k : ℕ) :
    (P (k + 1) : ℝ) + (Q (k + 1) : ℝ) * Real.sqrt 2
      = ((P k : ℝ) + (Q k : ℝ) * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) := by
  rw [real_form, real_form, pow_succ']
  ring

/-! ## 3. `N_2(3,1) = N_2(5,3) = 7` -/

/-- The norm form `N_2(x,y) = x² − 2y²` of `ℚ(√2)`. -/
def N2 (x y : ℤ) : ℤ := x ^ 2 - 2 * y ^ 2

theorem N2_three_one : N2 3 1 = 7 := by norm_num [N2]

theorem N2_five_three : N2 5 3 = 7 := by norm_num [N2]

/-- The two reduced directions `(3,1)` and `(5,3)` have the same invariant, hence the
same weight `N^{-3}` in the jump formula `J_O = 2ζ(6)N_O^{-3}`. -/
theorem weight_three_one_eq_weight_five_three :
    ((N2 3 1 : ℤ) : ℝ) ^ (-3 : ℤ) = ((N2 5 3 : ℤ) : ℝ) ^ (-3 : ℤ) := by
  rw [N2_three_one, N2_five_three]

/-- Every Pell point `n_k = (P_k, Q_k)` has invariant `1`, as required by
`N_k = 1` in the note's `Q_r(n_k) = 1`. -/
theorem N2_pell (k : ℕ) : N2 (P k) (Q k) = 1 := pell k


/-! ## 4. The block law for `b_k = (-1)^{⌊log₂(k+1)⌋}`

Theorem `thm:false` twists by `b_k = (-1)^{⌊log₂(k+1)⌋}` on the Pell ladder and its proof
uses that "the block means of `b` have `liminf −1/3` and `limsup +1/3`". Here `⌊log₂ n⌋`
is `Nat.log2 n` (`nat_log2_eq_floor_logb` below identifies it with the floor of the real
base-2 logarithm), so `b k = (-1) ^ (Nat.log2 (k+1))`.

The doubling blocks are `{k : 2^j ≤ k+1 < 2^{j+1}}`, of length `2^j`, and `b` is constant
on them (`b_block`, `sum_block`). Summing the blocks gives the exact closed form
`3 * ∑_{k < 2^J - 1} b k = 1 - (-2)^J` (`sum_range_block`, `sum_geom_block`), which is the
note's `(1 - (-2)^J)/3`, and for every `K ≥ 1` the partial sum `∑_{k<K} b k` has the exact
block form `three_mul_sum_range`. The running means `mean K = (1/K) ∑_{k<K} b k` therefore
satisfy `-1/3 ≤ mean K ≤ 1/3 + 2/(3·(2^{⌊log₂(K+1)⌋} − 1))` (`mean_bound`), and the block
boundaries `K = 2^J − 1` realise `-1/3` for even `J` and `1/3 + 2/(3(2^J−1))` for odd `J`
(`mean_pow_two_sub_one_even`, `mean_pow_two_sub_one_odd`). Hence
`liminf mean = -1/3` and `limsup mean = +1/3` (`running_mean_liminf`, `running_mean_limsup`).
-/

open Filter

/-- `Nat.log2 n` is the floor of the real base-2 logarithm: the paper's `⌊log₂ n⌋`. -/
theorem nat_log2_eq_floor_logb (n : ℕ) :
    (Nat.log2 n : ℝ) = ⌊Real.logb 2 (n : ℝ)⌋ := by
  have h : ⌊Real.logb 2 (n : ℝ)⌋ = (Nat.log2 n : ℤ) := by
    rw [show Real.logb 2 (n : ℝ) = Real.logb ((2 : ℕ) : ℝ) (n : ℝ) by norm_num]
    rw [Real.floor_logb_natCast (Nat.cast_nonneg n), Int.log_natCast, Nat.log2_eq_log_two]
  rw [h]
  push_cast
  ring

/-- The twist profile `b_k = (-1)^{⌊log₂(k+1)⌋}` of Theorem `thm:false`. -/
def b (k : ℕ) : ℤ := (-1 : ℤ) ^ (Nat.log2 (k + 1))

theorem b_block {j k : ℕ} (h1 : 2 ^ j ≤ k + 1) (h2 : k + 1 < 2 ^ (j + 1)) :
    b k = (-1 : ℤ) ^ j := by
  have h : Nat.log2 (k + 1) = j := (Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩
  simp [b, h]

theorem sum_block (j : ℕ) :
    ∑ t ∈ Finset.range (2 ^ j), b (2 ^ j - 1 + t) = (-1 : ℤ) ^ j * 2 ^ j := by
  have hpt : ∀ t ∈ Finset.range (2 ^ j), b (2 ^ j - 1 + t) = (-1 : ℤ) ^ j := by
    intro t ht
    rw [Finset.mem_range] at ht
    apply b_block
    · have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    · have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ']; ring
      omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_geom_block (J : ℕ) :
    3 * ∑ j ∈ Finset.range J, (-1 : ℤ) ^ j * 2 ^ j = 1 - (-2 : ℤ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h : (-1 : ℤ) ^ J * 2 ^ J = (-2 : ℤ) ^ J := by rw [← mul_pow]; norm_num
    rw [h]
    ring

theorem sum_range_block (J : ℕ) :
    ∑ k ∈ Finset.range (2 ^ J - 1), b k = ∑ j ∈ Finset.range J, (-1 : ℤ) ^ j * 2 ^ j := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : 2 ^ (J + 1) - 1 = (2 ^ J - 1) + 2 ^ J := by
      have h : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ']; ring
      have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    rw [hsplit, Finset.sum_range_add, ih, Finset.sum_range_succ, sum_block]

theorem sum_range_add_block (J t : ℕ) (ht : t ≤ 2 ^ J) :
    ∑ k ∈ Finset.range (2 ^ J - 1 + t), b k
      = (∑ k ∈ Finset.range (2 ^ J - 1), b k) + (-1 : ℤ) ^ J * t := by
  rw [Finset.sum_range_add]
  congr 1
  have hpt : ∀ s ∈ Finset.range t, b (2 ^ J - 1 + s) = (-1 : ℤ) ^ J := by
    intro s hs
    rw [Finset.mem_range] at hs
    apply b_block
    · have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      omega
    · have h2 : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ']; ring
      omega
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

def Jof (K : ℕ) : ℕ := Nat.log2 (K + 1)
def tof (K : ℕ) : ℕ := K - (2 ^ Jof K - 1)

theorem tof_spec (K : ℕ) (hK : 1 ≤ K) :
    K = 2 ^ Jof K - 1 + tof K ∧ tof K ≤ 2 ^ Jof K - 1 := by
  have hK0 : K + 1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff hK0).1 (rfl : Jof K = Nat.log2 (K + 1))
  have h2' : 2 ^ (Jof K + 1) = 2 ^ Jof K + 2 ^ Jof K := by rw [pow_succ']; ring
  have h1' : 1 ≤ 2 ^ Jof K := Nat.one_le_two_pow
  simp only [tof, Jof] at h1 h2 h2' ⊢
  refine ⟨?_, ?_⟩ <;> omega

theorem three_mul_sum_range (K : ℕ) (hK : 1 ≤ K) :
    3 * ∑ k ∈ Finset.range K, b k
      = 1 - (-2 : ℤ) ^ (Jof K) + 3 * (-1 : ℤ) ^ (Jof K) * (tof K : ℤ) := by
  obtain ⟨hKeq, htle⟩ := tof_spec K hK
  have h := sum_range_add_block (Jof K) (tof K) (by omega)
  rw [← hKeq] at h
  rw [h, mul_add, sum_range_block, sum_geom_block]
  ring

/-- `b` is `±1`-valued, so the twist `ε` of Theorem `thm:false` is bounded. -/
theorem b_eq_pm_one (k : ℕ) : b k = 1 ∨ b k = -1 := by
  rw [b]
  exact neg_one_pow_eq_or ℤ (Nat.log2 (k + 1))

/-- The note's closed form on the block boundaries: `∑_{k < 2^J − 1} b_k = (1 − (−2)^J)/3`. -/
theorem sum_range_pow_two_sub_one (J : ℕ) :
    3 * (∑ k ∈ Finset.range (2 ^ J - 1), b k) = 1 - (-2 : ℤ) ^ J := by
  rw [sum_range_block, sum_geom_block]

/-- The deviation `∑_{k<K} (b_k − 1)` on the block boundary `K = 2^J − 1`. -/
theorem sum_sub_one_pow_two_sub_one (J : ℕ) :
    3 * (∑ k ∈ Finset.range (2 ^ J - 1), (b k - 1))
      = 1 - (-2 : ℤ) ^ J - 3 * ((2 ^ J - 1 : ℕ) : ℤ) := by
  have h : (∑ k ∈ Finset.range (2 ^ J - 1), (b k - 1))
      = (∑ k ∈ Finset.range (2 ^ J - 1), b k) - (2 ^ J - 1 : ℕ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp
  rw [h, mul_sub, sum_range_pow_two_sub_one]

/-- At the first crossed block boundary `K = 3`, `∑_{k<3} (b_k − 1) = −4` and
`2 ∑_{k<3} (b_k − 1) = −8`: the two numbers the note reports. -/
theorem sum_sub_one_three : (∑ k ∈ Finset.range 3, (b k - 1)) = -4 := by decide

theorem two_mul_sum_sub_one_three : 2 * (∑ k ∈ Finset.range 3, (b k - 1)) = -8 := by decide

/-- The running mean of the twist profile `b`. -/
def mean (K : ℕ) : ℝ := ((∑ k ∈ Finset.range K, b k : ℤ) : ℝ) / K

theorem rat_even {U T : ℝ} (hU : 1 ≤ U) (hT0 : 0 ≤ T) (hTU : T ≤ U) :
    (-1/3 : ℝ) ≤ (3*T - U)/(3*(U+T)) ∧ (3*T - U)/(3*(U+T)) ≤ 1/3 + 2/(3*U) := by
  have hU0 : 0 < U := by linarith
  have hpos : 0 < 3*(U+T) := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    have h : (1/3 + 2/(3*U)) * (3*(U+T)) = (U + T) + 2*(U+T)/U := by
      field_simp
    rw [h]
    have : 0 ≤ 2*(U+T)/U := by positivity
    linarith

theorem rat_odd {U T : ℝ} (hU : 1 ≤ U) (hT0 : 0 ≤ T) (hTU : T ≤ U) :
    (-1/3 : ℝ) ≤ (U + 2 - 3*T)/(3*(U+T)) ∧ (U + 2 - 3*T)/(3*(U+T)) ≤ 1/3 + 2/(3*U) := by
  have hU0 : 0 < U := by linarith
  have hpos : 0 < 3*(U+T) := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    have h : (1/3 + 2/(3*U)) * (3*(U+T)) = (U + T + 2) + 2*T/U := by
      field_simp
      ring
    rw [h]
    have : 0 ≤ 2*T/U := by positivity
    linarith

theorem mean_bound (K : ℕ) (hK : 1 ≤ K) :
    (-1/3 : ℝ) ≤ mean K ∧ mean K ≤ 1/3 + 2 / (3 * ((2 ^ Jof K - 1 : ℕ) : ℝ)) := by
  obtain ⟨hKeq, htle⟩ := tof_spec K hK
  have h3S := three_mul_sum_range K hK
  set u : ℕ := 2 ^ Jof K - 1 with hu_def
  set t : ℕ := tof K with ht_def
  have hu1 : 1 ≤ u := by
    have h : 1 ≤ 2 ^ Jof K := Nat.one_le_two_pow
    omega
  have hKut : K = u + t := hKeq
  have htu : t ≤ u := htle
  have hmean : mean K = ((3 * (∑ k ∈ Finset.range K, b k) : ℤ) : ℝ) / (3 * (K : ℝ)) := by
    simp only [mean]
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]
  have hU : (1:ℝ) ≤ (u:ℝ) := by exact_mod_cast hu1
  have hT0 : (0:ℝ) ≤ (t:ℝ) := by positivity
  have hTU : (t:ℝ) ≤ (u:ℝ) := by exact_mod_cast htu
  have hden : (K:ℝ) = (u:ℝ) + (t:ℝ) := by rw [hKut]; push_cast; ring
  rw [hmean, h3S, hden]
  push_cast
  rcases Nat.even_or_odd (Jof K) with hJ | hJ
  · have h1 : (-1 : ℝ) ^ Jof K = 1 := hJ.neg_one_pow
    have h2 : (-2 : ℝ) ^ Jof K = 2 ^ Jof K := hJ.neg_pow 2
    have hpow : ((2 : ℝ) ^ Jof K) = (u : ℝ) + 1 := by
      have hnat : 2 ^ Jof K = u + 1 := by omega
      calc ((2 : ℝ) ^ Jof K) = ((2 ^ Jof K : ℕ) : ℝ) := by push_cast; norm_num
        _ = (u : ℝ) + 1 := by rw [hnat]; push_cast; norm_num
    rw [h1, h2, hpow]
    have hgoal : (1 - ((u:ℝ) + 1) + 3 * 1 * (t:ℝ)) / (3 * ((u:ℝ) + (t:ℝ)))
        = (3*(t:ℝ) - (u:ℝ))/(3*((u:ℝ)+(t:ℝ))) := by ring
    rw [hgoal]
    exact rat_even hU hT0 hTU
  · have h1 : (-1 : ℝ) ^ Jof K = -1 := hJ.neg_one_pow
    have h2 : (-2 : ℝ) ^ Jof K = -(2 ^ Jof K) := by
      have h := hJ.neg_pow (2:ℝ)
      rwa [show (-2 : ℝ) = -((2:ℝ)) by norm_num] at h
    have hpow : ((2 : ℝ) ^ Jof K) = (u : ℝ) + 1 := by
      have hnat : 2 ^ Jof K = u + 1 := by omega
      calc ((2 : ℝ) ^ Jof K) = ((2 ^ Jof K : ℕ) : ℝ) := by push_cast; norm_num
        _ = (u : ℝ) + 1 := by rw [hnat]; push_cast; norm_num
    rw [h1, h2, hpow]
    have hgoal : (1 - -((u:ℝ) + 1) + 3 * (-1) * (t:ℝ)) / (3 * ((u:ℝ) + (t:ℝ)))
        = ((u:ℝ) + 2 - 3*(t:ℝ))/(3*((u:ℝ)+(t:ℝ))) := by ring
    rw [hgoal]
    exact rat_odd hU hT0 hTU

/-! ### exact values at the block boundaries -/

theorem Jof_pow_two_sub_one (J : ℕ) : Jof (2 ^ J - 1) = J := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have h : 2 ^ J - 1 + 1 = 2 ^ J := Nat.sub_add_cancel h1
  simp only [Jof, h, Nat.log2_two_pow]

theorem tof_pow_two_sub_one (J : ℕ) : tof (2 ^ J - 1) = 0 := by
  rw [tof, Jof_pow_two_sub_one]
  simp

theorem mean_pow_two_sub_one (J : ℕ) (hJ : 1 ≤ J) :
    mean (2 ^ J - 1) = (1 - (-2 : ℝ) ^ J) / (3 * ((2 ^ J - 1 : ℕ) : ℝ)) := by
  have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ J := by
    have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hJ
    simp only [pow_one] at h3
    exact h3
  have hK : 1 ≤ 2 ^ J - 1 := by omega
  have h3S := three_mul_sum_range (2 ^ J - 1) hK
  rw [Jof_pow_two_sub_one, tof_pow_two_sub_one] at h3S
  have hS : (∑ k ∈ Finset.range (2 ^ J - 1), (b k : ℝ)) = (1 - (-2 : ℝ) ^ J) / 3 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) h3S
    push_cast at h
    linarith
  simp only [mean]
  push_cast
  rw [hS]
  field_simp

theorem mean_pow_two_sub_one_even (m : ℕ) (hm : 1 ≤ m) : mean (2 ^ (2 * m) - 1) = -1/3 := by
  have hJ : 1 ≤ 2 * m := by omega
  rw [mean_pow_two_sub_one (2 * m) hJ]
  have h1 : (-2 : ℝ) ^ (2 * m) = 2 ^ (2 * m) := by
    exact Even.neg_pow (show Even (2 * m) from ⟨m, by ring⟩) (2 : ℝ)
  rw [h1]
  have hcast : (2 : ℝ) ^ (2 * m) = ((2 ^ (2 * m) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  have hle : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have hsub : ((2 ^ (2 * m) - 1 : ℕ) : ℝ) = ((2 ^ (2 * m) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hle]; norm_num
  have hpos : (0:ℝ) < ((2 ^ (2 * m) - 1 : ℕ) : ℝ) := by
    have h2 : 2 ≤ 2 ^ (2 * m) := by
      have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hJ
      simpa using h3
    have h4 : 0 < 2 ^ (2 * m) - 1 := by omega
    exact_mod_cast h4
  rw [hsub] at hpos ⊢
  field_simp
  ring

theorem mean_pow_two_sub_one_odd (m : ℕ) :
    mean (2 ^ (2 * m + 1) - 1) = 1/3 + 2 / (3 * ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ)) := by
  have hJ : 1 ≤ 2 * m + 1 := by omega
  rw [mean_pow_two_sub_one (2 * m + 1) hJ]
  have h1 : (-2 : ℝ) ^ (2 * m + 1) = -(2 ^ (2 * m + 1)) := by
    have h := Odd.neg_pow (show Odd (2 * m + 1) from ⟨m, by ring⟩) (2 : ℝ)
    simpa using h
  rw [h1]
  have hcast : (2 : ℝ) ^ (2 * m + 1) = ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  set u : ℕ := 2 ^ (2 * m + 1) - 1 with hu
  have hu1 : 1 ≤ u := by
    have h2 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    omega
  have hx : ((2 ^ (2 * m + 1) : ℕ) : ℝ) = (u : ℝ) + 1 := by
    have : 2 ^ (2 * m + 1) = u + 1 := by omega
    rw [this]; push_cast; ring
  rw [hx]
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
  field_simp
  ring

/-! ### bounds at infinity -/

theorem one_le_pow_Jof_sub_one (K : ℕ) (hK : 1 ≤ K) : 1 ≤ 2 ^ Jof K - 1 := by
  have hK0 : K + 1 ≠ 0 := by omega
  have h1 : 1 ≤ Jof K := by
    rw [show Jof K = Nat.log2 (K + 1) from rfl]
    exact (Nat.le_log2 hK0).2 (by omega)
  have h2 : 2 ≤ 2 ^ Jof K := by
    have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1
    simpa using h3
  omega

theorem le_two_mul_pow_Jof_sub_one (K : ℕ) (hK : 1 ≤ K) : K ≤ 2 * (2 ^ Jof K - 1) := by
  have hK0 : K + 1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := (Nat.log2_eq_iff hK0).1 (rfl : Jof K = Nat.log2 (K + 1))
  have h2' : 2 ^ (Jof K + 1) = 2 * 2 ^ Jof K := pow_succ' 2 (Jof K)
  have hu1 : 1 ≤ 2 ^ Jof K := Nat.one_le_two_pow
  simp only [Jof] at h2 h2' ⊢
  omega

theorem mean_upper_eventually {y : ℝ} (hy : 1/3 < y) : ∀ᶠ K in atTop, mean K < y := by
  have hδ : 0 < y - 1/3 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (3 * (y - 1/3)))
  rw [Filter.eventually_atTop]
  refine ⟨max n 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hKn : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hb := (mean_bound K hK1).2
  have hu1 : 1 ≤ 2 ^ Jof K - 1 := one_le_pow_Jof_sub_one K hK1
  have hu_pos : (0 : ℝ) < ((2 ^ Jof K - 1 : ℕ) : ℝ) := by exact_mod_cast hu1
  have hKle : (K : ℝ) ≤ 2 * ((2 ^ Jof K - 1 : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_pow_Jof_sub_one K hK1
  have hstep : 2 / (3 * ((2 ^ Jof K - 1 : ℕ) : ℝ)) ≤ 4 / (3 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlast : 4 / (3 * (K : ℝ)) < y - 1/3 := by
    have h2 : 4 / (3 * (y - 1/3)) < (K : ℝ) := lt_of_lt_of_le hn hKn
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3 * (y - 1/3))] at h2
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3 * (K : ℝ))]
    nlinarith
  linarith

theorem mean_lower_eventually {y : ℝ} (hy : y < -1/3) : ∀ᶠ K in atTop, y < mean K :=
  Filter.eventually_atTop.2 ⟨1, fun K hK => lt_of_lt_of_le hy (mean_bound K hK).1⟩

theorem frequently_gt_mean {y : ℝ} (hy : y < 1/3) : ∃ᶠ K in atTop, y < mean K := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨2 ^ (2 * N + 1) - 1, ?_, ?_⟩
  · have h := Nat.lt_two_pow_self (n := 2 * N + 1)
    omega
  · rw [mean_pow_two_sub_one_odd N]
    have hu1 : 1 ≤ 2 ^ (2 * N + 1) - 1 := by
      have h := Nat.lt_two_pow_self (n := 2 * N + 1)
      have h1 : 1 ≤ 2 ^ (2 * N + 1) := Nat.one_le_two_pow
      omega
    have hupos : (0 : ℝ) < ((2 ^ (2 * N + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hu1
    have : 0 < 2 / (3 * ((2 ^ (2 * N + 1) - 1 : ℕ) : ℝ)) := by positivity
    linarith

theorem frequently_lt_mean {y : ℝ} (hy : -1/3 < y) : ∃ᶠ K in atTop, mean K < y := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨2 ^ (2 * (N + 1)) - 1, ?_, ?_⟩
  · have h := Nat.lt_two_pow_self (n := 2 * (N + 1))
    omega
  · rw [mean_pow_two_sub_one_even (N + 1) (by omega)]
    linarith

/-! ### the block law: `liminf = -1/3`, `limsup = +1/3` -/

theorem running_mean_limsup : limsup mean atTop = 1/3 := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop mean :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.eventually_atTop.2 ⟨1, fun K hK => (mean_bound K hK).1⟩)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop mean :=
    isBoundedUnder_of_eventually_le
      ((mean_upper_eventually (by norm_num : (1/3 : ℝ) < 1)).mono fun K h => le_of_lt h)
  refine le_antisymm ?_ ?_
  · rw [Filter.limsup_le_iff hcob hbdd]
    exact fun y hy => mean_upper_eventually hy
  · rw [Filter.le_limsup_iff hcob hbdd]
    exact fun y hy => frequently_gt_mean hy

theorem running_mean_liminf : liminf mean atTop = -1/3 := by
  have hev := (mean_upper_eventually (by norm_num : (1/3 : ℝ) < 1)).mono fun K h => le_of_lt h
  have hcob : IsCoboundedUnder (· ≥ ·) atTop mean :=
    isCoboundedUnder_ge_of_eventually_le Filter.atTop hev
  have hbdd : IsBoundedUnder (· ≥ ·) atTop mean :=
    isBoundedUnder_of_eventually_ge
      (Filter.eventually_atTop.2 ⟨1, fun K hK => (mean_bound K hK).1⟩)
  refine le_antisymm ?_ ?_
  · rw [Filter.liminf_le_iff hcob hbdd]
    exact fun y hy => frequently_lt_mean hy
  · rw [Filter.le_liminf_iff hcob hbdd]
    exact fun y hy => mean_lower_eventually hy


/-! ## Axiom audit -/

#print axioms pell
#print axioms real_form
#print axioms N2_three_one
#print axioms N2_five_three
#print axioms weight_three_one_eq_weight_five_three
#print axioms N2_pell
#print axioms three_mul_sum_range
#print axioms sum_range_block
#print axioms mean_bound
#print axioms mean_pow_two_sub_one_even
#print axioms mean_pow_two_sub_one_odd
#print axioms running_mean_liminf
#print axioms running_mean_limsup
#print axioms b_eq_pm_one
#print axioms b_block
#print axioms sum_range_pow_two_sub_one
#print axioms sum_sub_one_pow_two_sub_one
#print axioms sum_sub_one_three
#print axioms two_mul_sum_sub_one_three
#print axioms nat_log2_eq_floor_logb
#print axioms frequently_gt_mean
#print axioms frequently_lt_mean
#print axioms mean_upper_eventually
#print axioms mean_lower_eventually
#print axioms P_pos_and_Q_pos
#print axioms real_rec

end TwistedSqrt2
