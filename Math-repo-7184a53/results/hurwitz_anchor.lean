/-
# Machine-checked exact anchor of the Hurwitz-zeta a-flow at a = 1/2

No `sorry` anywhere in this file. `#print axioms` on the main theorem gives
[propext, Classical.choice, Quot.sound].

Main results:
* `hurwitzZeta_half` : `1 < re s` -> `zeta(s,1/2) = (2^s - 1) zeta(s)`
* `term_half_F`, `term_even_F` : the termwise cpow rewrites `(n+1/2)^{-s} = 2^s (2n+1)^{-s}`
  and `(2k+2)^{-s} = 2^{-s}(k+1)^{-s}`, with all branch bookkeeping discharged.
* `tsum_even` : the even-index (odd denominator) subseries sums to `(1 - 2^{-s}) zeta(s)`.

Route d8 of swarm smxggfi6k, member m2.  Reproduce: `lean HurwitzAnchor.lean`.

Contributed by member m2 of swarm smxggfi6k (direction d8) and independently
re-checked when accepting it: `lean hurwitz_anchor.lean` compiles in ~26 s with no
`sorry`, and `#print axioms HurwitzAnchor.hurwitzZeta_half` gives
[propext, Classical.choice, Quot.sound].  Dropped (NOT proved here): the companion
identities zeta(0,a) = 1/2 - a and d/da zeta(s,a) = -s zeta(s+1,a).
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
open Complex
namespace HurwitzAnchor

lemma two_cpow_ne_zero (s : ℂ) : (2 : ℂ) ^ s ≠ 0 := by
  have h : (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 := by norm_num
  rw [h]; exact Complex.natCast_add_one_cpow_ne_zero 1 s

/-- `(n+1/2)^{-s} = 2^s (2n+1)^{-s}` in the `F`-form `(m+1)^{-s}`. -/
lemma term_half_F (n : ℕ) (s : ℂ) :
    1 / ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s
      = (2 : ℂ) ^ s * (1 / (((2 * n : ℕ) : ℂ) + 1) ^ s) := by
  have hbase : (n : ℂ) + ((1 / 2 : ℝ) : ℂ) = (((2 * n + 1 : ℕ) : ℝ) : ℂ) / ((2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hbase,
    Complex.div_cpow_ofReal_nonneg (a := ((2 * n + 1 : ℕ) : ℝ)) (b := 2) (by positivity) (by norm_num)]
  have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hcc : ((((2 * n + 1 : ℕ) : ℝ) : ℂ)) = (((2 * n : ℕ) : ℂ) + 1) := by push_cast; ring
  rw [h2c, hcc]
  have hx0 : ((((2 * n : ℕ) : ℂ)) + 1) ^ s ≠ 0 := Complex.natCast_add_one_cpow_ne_zero (2 * n) s
  have h20 : (2 : ℂ) ^ s ≠ 0 := two_cpow_ne_zero s
  field_simp

/-- `(2k+2)^{-s} = 2^{-s} (k+1)^{-s}`. -/
lemma term_even_F (k : ℕ) (s : ℂ) :
    1 / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s
      = (2 : ℂ) ^ (-s) * (1 / (((k : ℕ) : ℂ) + 1) ^ s) := by
  have hbase : (((2 * k + 1 : ℕ) : ℂ) + 1) = (((2 * (k + 1) : ℕ)) : ℂ) := by push_cast; ring
  have hmul : (((2 * (k + 1) : ℕ)) : ℂ) = ((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
  have hmulc : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have hcc : ((((k + 1 : ℕ) : ℝ) : ℂ)) = ((k : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hbase, hmul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity) s, hmulc, hcc,
    Complex.cpow_neg]
  have hk0 : (((k : ℕ) : ℂ) + 1) ^ s ≠ 0 := Complex.natCast_add_one_cpow_ne_zero k s
  have h20 : (2 : ℂ) ^ s ≠ 0 := two_cpow_ne_zero s
  field_simp

lemma summable_F {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ => 1 / ((m : ℂ) + 1) ^ s) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  have h1 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℂ) ^ s) :=
    (summable_nat_add_iff (G := ℂ) 1).mpr h0
  simpa [Nat.cast_add, Nat.cast_one] using h1

lemma hasSum_zeta_F {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ => 1 / ((m : ℂ) + 1) ^ s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact (summable_F hs).hasSum

set_option maxHeartbeats 1500000 in
lemma tsum_odd {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, 1 / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s)
      = (2 : ℂ) ^ (-s) * (∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ s) := by
  rw [← tsum_mul_left]
  exact tsum_congr (fun k => term_even_F k s)

set_option maxHeartbeats 2500000 in
lemma tsum_even {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, 1 / (((2 * k : ℕ) : ℂ) + 1) ^ s)
      = (1 - (2 : ℂ) ^ (-s)) * (∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ s) := by
  have hsumF := summable_F hs
  have hsumE : Summable (fun k : ℕ => 1 / (((2 * k : ℕ) : ℂ) + 1) ^ s) :=
    hsumF.comp_injective (i := fun k : ℕ => 2 * k) (by
      intro a b hab
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) hab)
  have hsumO : Summable (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s) :=
    hsumF.comp_injective (i := fun k : ℕ => 2 * k + 1) (by
      intro a b hab
      simp only [Nat.add_one] at hab
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.succ_injective hab))
  have hdecomp : (∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ s)
      = (∑' k : ℕ, 1 / (((2 * k : ℕ) : ℂ) + 1) ^ s)
        + (∑' k : ℕ, 1 / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ s) :=
    (HasSum.even_add_odd hsumE.hasSum hsumO.hasSum).tsum_eq
  rw [tsum_odd hs] at hdecomp
  rw [sub_mul, one_mul, eq_sub_iff_add_eq]
  exact hdecomp.symm

set_option maxHeartbeats 2500000 in
theorem hurwitzZeta_half {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ)) s = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hZH : (∑' n : ℕ, 1 / ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s) = HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ)) s :=
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (1 / 2 : ℝ))
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩) hs).tsum_eq
  have hzeta : riemannZeta s = ∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ s :=
    (hasSum_zeta_F hs).tsum_eq.symm
  have h2 : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), add_neg_cancel, Complex.cpow_zero]
  have hexp : (2 : ℂ) ^ s * (1 - (2 : ℂ) ^ (-s)) = (2 : ℂ) ^ s - 1 := by
    rw [mul_sub, mul_one, h2]
  rw [← hZH, tsum_congr (fun n => term_half_F n s), tsum_mul_left, tsum_even hs, ← mul_assoc,
    hexp, ← hzeta]

end HurwitzAnchor
