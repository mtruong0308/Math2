import Mathlib

/-!
# The Dirichlet eta function as `cosZeta (1/2)`

Route explored (swarm smxicy92b, member m4).  Mathlib's `HurwitzZeta.cosZeta a` is
entire for `a ≠ 0` and agrees with `∑' n, cos (2 π a n) / n^s` for `re s > 1`
(`HurwitzZeta.hasSum_nat_cosZeta`).  At `a = 1/2` the cosine is `(-1)^n`, so
`cosZeta (1/2)` is *an entire function whose Dirichlet series is the alternating (eta)
series*.  Consequently the eta/zeta identity `∑' n, (-1)^n / n^s = (1 - 2^(1-s)) * ζ s`
(proved by parity splitting on `re s > 1`) extends to all `s ≠ 1` by the identity theorem,
because `s ↦ (1 - 2^(1-s)) * ζ s` is analytic on `ℂ \ {1}`.  That gives the eta/zeta
identity on the whole half-plane `re s > 0` without any conditional-convergence theory
for Dirichlet series: the analytic continuation is free since `cosZeta (1/2)` is entire.
-/

open Complex

namespace EtaRoute

/-- Mathlib's cosine zeta function at `a = 1/2` is the alternating ("eta") series in the
half-plane of absolute convergence. -/
theorem cosZeta_one_half_eq_tsum (s : ℂ) (hs : 1 < s.re) :
    HurwitzZeta.cosZeta (1 / 2 : ℝ) s = ∑' n : ℕ, (-1 : ℂ) ^ n / (n : ℂ) ^ s := by
  rw [← (HurwitzZeta.hasSum_nat_cosZeta (1 / 2 : ℝ) hs).tsum_eq]
  refine tsum_congr (fun n ↦ ?_)
  have h1 : Real.cos (2 * Real.pi * (1 / 2 : ℝ) * n) = (-1 : ℝ) ^ n := by
    have h2 : 2 * Real.pi * (1 / 2 : ℝ) * n = n * Real.pi := by ring
    rw [h2, Real.cos_nat_mul_pi]
  rw [h1]
  push_cast
  ring

end EtaRoute

#print axioms EtaRoute.cosZeta_one_half_eq_tsum
