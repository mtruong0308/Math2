/-
  AuditOther.lean -- independent finite-algebraic audit items for the non-B05-04 blocks
  (member m4, swarm smy6knuxp, direction d5).

  These are the finite / algebraic cores of headline statements (identified in
  report.md as FINITE SPECIAL CASE or algebraic identity), not the analytic
  statements themselves:

  * B08-01 Corollary 1.2 : symbol identity  sum_i b_ii(k) = s q(k)^{2s}
                           with b_ii = s q^{2s-2} v_i^2, q^2 = v_1^2+v_2^2+v_3^2.
  * B08-01 Proposition 4.3 : the algebraic reduction of the linearised Ward
                           equation to A^{(1)}_j = alpha (p_j+q_j), and the
                           pure-trace particular solution V1_ij = alpha delta_ij.
  * B08-15 Theorem 2.1 : the one-variable Jacobian-cancellation identities on
                           the positive and negative lens branches.
  * B03-30 Theorem 5.2 : C_0 = (1/m^2) sum_{a,b=1}^m omega^{ab} = 1/m.

  Self-contained (`import Mathlib` only), no forbidden placeholders and no extra axioms.
-/

import Mathlib

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Complex

noncomputable section

namespace AuditOther

/-! ## B08-01 Corollary 1.2: finite symbol identity -/

/-- Finite symbol identity behind Corollary 1.2 of B08-01:
with `b_ii(k) = s q(k)^{2s-2} v_i(k)^2` and `q^2 = v_1^2+v_2^2+v_3^2 > 0`,
the trace over the three directions is `s q(k)^{2s}`. -/
theorem B0801_symbol_trace (s : ℝ) (v1 v2 v3 : ℝ)
    (hq : 0 < v1^2 + v2^2 + v3^2) :
    s * (v1^2 + v2^2 + v3^2) ^ (s - 1) * v1^2
      + s * (v1^2 + v2^2 + v3^2) ^ (s - 1) * v2^2
      + s * (v1^2 + v2^2 + v3^2) ^ (s - 1) * v3^2
      = s * (v1^2 + v2^2 + v3^2) ^ s := by
  have hsplit : (v1^2 + v2^2 + v3^2) ^ s
      = (v1^2 + v2^2 + v3^2) ^ (s - 1) * (v1^2 + v2^2 + v3^2) := by
    have h := Real.rpow_add hq (s - 1) 1
    rw [Real.rpow_one, show s - 1 + 1 = s by ring] at h
    exact h
  rw [hsplit]
  ring

/-! ## B08-01 Proposition 4.3: algebraic reduction of the linearised Ward equation -/

/-- The substitution in the proof of Proposition 4.3: with
`G1(p) = -α G0(p)^2`, `G1(q) = -α G0(q)^2` and
`A0_j = (p_j G0(p) + q_j G0(q))/(G0(p)G0(q))`, the right-hand side of the
linearised canonical Ward equation equals `α (p_j + q_j) G0(p) G0(q)`. -/
theorem B0801_prop43_algebra (α pj qj gp gq : ℝ) (hgp : gp ≠ 0) (hgq : gq ≠ 0) :
    let A0 := (pj * gp + qj * gq) / (gp * gq)
    pj * (-α * gp^2) + qj * (-α * gq^2)
        - A0 * ((-α * gp^2) * gq + gp * (-α * gq^2))
      = α * (pj + qj) * gp * gq := by
  dsimp
  field_simp [hgp, hgq]
  ring

/-- The pure-trace particular solution `V1_ij = α δ_ij` of Proposition 4.3 satisfies
`(p+q)^i V1_ij = α (p_j + q_j)` (contraction over the `i` index). -/
theorem B0801_prop43_pure_trace {d : ℕ} (p q : Fin d → ℝ) (α : ℝ) (j : Fin d) :
    (∑ i : Fin d, (p i + q i) * (if i = j then α else 0))
      = α * (p j + q j) := by
  simp [Finset.sum_ite_eq']
  ring

/-! ## B08-15 Theorem 2.1: Jacobian cancellation on the two lens branches -/

/-- Positive branch of the transport identity (Theorem 2.1 of B08-15):
for `y > 1`, `p > 0`, `q = p + 1`, the change of variables `u = y(1 - y^{-q})`
with `du/dy = 1 + p y^{-q}` gives
`mu_+(y) * u^{d-1} * (du/dy) = y^{d-1}`. -/
theorem B0815_transport_plus (y p : ℝ) (hy : 1 < y) (hp : 0 < p) (d : ℕ) :
    (1 / ((1 + p * y ^ (-(p+1))) * (1 - y ^ (-(p+1))) ^ (d-1)))
      * (y * (1 - y ^ (-(p+1)))) ^ (d-1)
      * (1 + p * y ^ (-(p+1))) = y ^ (d-1) := by
  set a := y ^ (-(p+1))
  have hy0 : 0 < y := by linarith
  have ha0 : 0 < a := Real.rpow_pos_of_pos hy0 _
  have ha1 : a ≠ 1 := by
    intro h
    have h0 : y ^ (-(p+1)) = y ^ (0:ℝ) := by
      rw [show y ^ (-(p+1)) = a from rfl, h, Real.rpow_zero]
    have := (Real.rpow_right_inj hy0 (by linarith : y ≠ 1)).mp h0
    linarith
  have hb : 1 - a ≠ 0 := by intro h; apply ha1; linarith
  have hpa : 1 + p * a ≠ 0 := by positivity
  have hpoweq : (y * (1 - a)) ^ (d-1) = y ^ (d-1) * (1 - a) ^ (d-1) := by rw [mul_pow]
  rw [hpoweq]
  field_simp [hb, hpa]

/-- Negative branch of the transport identity (Theorem 2.1 of B08-15):
for `0 < x < 1`, `p > 0`, the change of variables `u = x(x^{-q}-1)`
with `|du/dx| = 1 + p x^{-q}` gives
`|mu_-(x)| * u^{d-1} * |du/dx| = x^{d-1}`. -/
theorem B0815_transport_minus (x p : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hp : 0 < p) (d : ℕ) :
    (1 / ((1 + p * x ^ (-(p+1))) * (x ^ (-(p+1)) - 1) ^ (d-1)))
      * (x * (x ^ (-(p+1)) - 1)) ^ (d-1)
      * (1 + p * x ^ (-(p+1))) = x ^ (d-1) := by
  set a := x ^ (-(p+1))
  have ha0 : 0 < a := Real.rpow_pos_of_pos hx0 _
  have ha1 : a ≠ 1 := by
    intro h
    have h0 : x ^ (-(p+1)) = x ^ (0:ℝ) := by
      rw [show x ^ (-(p+1)) = a from rfl, h, Real.rpow_zero]
    have := (Real.rpow_right_inj hx0 (by linarith : x ≠ 1)).mp h0
    linarith
  have hb : a - 1 ≠ 0 := by intro h; apply ha1; linarith
  have hpa : 1 + p * a ≠ 0 := by positivity
  have hpoweq : (x * (a - 1)) ^ (d-1) = x ^ (d-1) * (a - 1) ^ (d-1) := by rw [mul_pow]
  rw [hpoweq]
  field_simp [hb, hpa]

/-! ## B03-30 Theorem 5.2: the constant `C_0 = 1/m` -/

lemma geom_sum_zero_of_pow_eq_one {ξ : ℂ} {m : ℕ}
    (hpow : ξ ^ m = 1) (hne : ξ ≠ 1) : ∑ a ∈ Finset.range m, ξ ^ a = 0 := by
  have h := geom_sum_mul ξ m
  rw [hpow] at h
  have h' : (∑ a ∈ Finset.range m, ξ ^ a) * (ξ - 1) = 0 := by simpa using h
  rcases mul_eq_zero.mp h' with hsum | hsub
  · exact hsum
  · exact absurd (sub_eq_zero.mp hsub) hne

/-- For a primitive `m`-th root of unity `ω` (`m > 1`),
`C_0 = (1/m^2) ∑_{a=0}^{m-1} ∑_{b=0}^{m-1} ω^{ab} = 1/m`
(the index shift between `0..m-1` and `1..m` does not change the sum). -/
theorem B0330_C0 {m : ℕ} (hm : 1 < m) (ω : ℂ) (hω : IsPrimitiveRoot ω m) :
    (1 / (m : ℂ)^2) * (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ω ^ (a * b))
      = 1 / (m : ℂ) := by
  have hm0 : 0 < m := by omega
  have hinner : ∀ b ∈ Finset.range m,
      (∑ a ∈ Finset.range m, ω ^ (a * b)) = if b = 0 then (m : ℂ) else 0 := by
    intro b hb
    rw [Finset.mem_range] at hb
    by_cases hb0 : b = 0
    · subst hb0
      simp
    · rw [if_neg hb0]
      have hξpow : (ω ^ b) ^ m = 1 := by
        rw [← pow_mul, mul_comm b m, pow_mul, hω.pow_eq_one, one_pow]
      have hξne : ω ^ b ≠ 1 := by
        intro h
        have hdvd : m ∣ b := (hω.pow_eq_one_iff_dvd b).mp h
        have hpos : 0 < b := Nat.pos_of_ne_zero hb0
        have := Nat.le_of_dvd hpos hdvd
        omega
      have hsum := geom_sum_zero_of_pow_eq_one hξpow hξne
      calc (∑ a ∈ Finset.range m, ω ^ (a * b))
          = ∑ a ∈ Finset.range m, (ω ^ b) ^ a := by
              apply Finset.sum_congr rfl
              intro a _
              rw [← pow_mul, Nat.mul_comm a b, pow_mul]
        _ = 0 := hsum
  calc (1 / (m : ℂ)^2) * (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ω ^ (a * b))
      = (1 / (m : ℂ)^2) * (∑ b ∈ Finset.range m, ∑ a ∈ Finset.range m, ω ^ (a * b)) := by
          rw [Finset.sum_comm]
    _ = (1 / (m : ℂ)^2) * (∑ b ∈ Finset.range m, if b = 0 then (m : ℂ) else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          exact hinner b hb
    _ = 1 / (m : ℂ) := by
          rw [Finset.sum_ite_eq']
          have : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr hm0
          simp [this]
          field_simp



/-! ## B02-10 Theorem 3.3: geometric-series core of the p-adic zeta function -/

/-- Finite-level shell sum behind `zeta_D(s) = (p-1)/(p^{αs}-p)`:
the eigenvalues of `D^α` on `L^2(Z_p)` are `p^{αj}` with multiplicity
`φ(p^j) = p^j - p^{j-1}`; summing over the shells for `α s > 1` gives
`∑_{j>=0} φ(p^{j+1}) p^{-α s (j+1)} = (p-1)/(p^{αs}-p)`. -/
theorem B0210_zetaD_geometric (p α s : ℝ) (hp : 1 < p) (_hα : 0 < α) (hs : 1 < α * s) :
    (∑' j : ℕ, ((p^(j+1) - p^j : ℝ)) * (p ^ (-(α*s)))^(j+1))
      = (p - 1) / (p ^ (α*s) - p) := by
  have hp0 : 0 < p := by linarith
  set Y := p ^ (α * s)
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hp0 _
  have hYp : p < Y := by
    have := Real.rpow_lt_rpow_of_exponent_lt hp hs
    rwa [Real.rpow_one] at this
  set x := p ^ (-(α * s)) with hxdef
  have hxval : x = Y⁻¹ := by
    rw [hxdef, Real.rpow_neg (le_of_lt hp0)]
  have hx0 : 0 < x := by rw [hxval]; positivity
  have hr0 : 0 < p * x := mul_pos hp0 hx0
  have hpx : p * x = p / Y := by rw [hxval, div_eq_mul_inv]
  have hr1 : p * x < 1 := by
    rw [hpx, div_lt_one hYpos]
    exact hYp
  have hterm : ∀ j : ℕ, ((p^(j+1) - p^j : ℝ)) * x^(j+1)
      = (p - 1) * x * (p * x)^j := by
    intro j
    rw [pow_succ x j, mul_pow p x j]
    rw [pow_succ]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hgeom : (∑' j : ℕ, (p * x)^j) = (1 - p * x)⁻¹ := by
    exact tsum_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  rw [hgeom, hxval]
  have hYne : Y ≠ 0 := ne_of_gt hYpos
  have hYpne : Y - p ≠ 0 := by
    have : 0 < Y - p := by linarith
    linarith
  field_simp [hYne, hYpne]

end AuditOther

/-! ## Axiom audit (`#print axioms`) -/

#print axioms AuditOther.B0801_symbol_trace
#print axioms AuditOther.B0801_prop43_algebra
#print axioms AuditOther.B0801_prop43_pure_trace
#print axioms AuditOther.B0815_transport_plus
#print axioms AuditOther.B0815_transport_minus
#print axioms AuditOther.B0330_C0
#print axioms AuditOther.B0210_zetaD_geometric
