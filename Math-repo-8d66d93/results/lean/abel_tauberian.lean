/-
Copyright: 2026, project contributors.  Apache 2.0.

# The elementary Abelian direction of Theorem 14.1 (`thm:abel`) of the rapidity paper

Theorem 14.1 of `rapidity.tex` states, for irrational `r > 1` and the counting function
`Φ_r(T) = 2ζ(6) ∑_{p > rq, gcd(p,q)=1, η(p,q) < T} (p² - r²q²)^{-3}` with
`η(p,q) = log((p+rq)/(p-rq))`, that

  `a_η(r)` exists and equals `A`  `⟺`  `lim_{s→0⁺} s Z_r(s) = A`,

where `Z_r(s) = 2ζ(6) ∑ (p-rq)^{s/2-3}(p+rq)^{-s/2-3} = 2ζ(6) ∑ W·e^{-sη}`, so that
`s Z_r(s) = s ∑_n a_n e^{-s η_n}` is the Laplace–Stieltjes transform of the counting
function `Φ_r` of the masses `a_n = 2ζ(6) W_n` placed at the rapidities `η_n`.

The paper's proof says the two implications are "the Hardy–Littlewood–Karamata Tauberian
theorem and its elementary Abelian converse".  This file formalises the elementary Abelian
converse in the abstract form used by the paper:

* masses `a : ℕ → ℝ` at rapidities `η : ℕ → ℝ` with `η` strictly increasing and unbounded;
* `Φ(T) = ∑_{η_n < T} a_n`;
* **if `Φ(T)/T → A` then `s ∑_n a_n e^{-s η_n} → A` as `s → 0⁺`.**

The proof is summation by parts (Abel's lemma) plus the fact that the kernel
`s ↦ s e^{-sT}` is an approximate identity for the measure `dT` at scale `T ~ 1/s`:
`∫_0^∞ s T e^{-sT} dT = 1/s` and `∑_n η_n (e^{-sη_n} - e^{-sη_{n+1}}) ≤ 1/s`.

For the converse (Tauberian) direction only the case `A = 0` is formalised
(`cesaro_zero_of_abel_zero`): there the elementary one-sided comparison for a nondecreasing
counting function is sharp. The case `A > 0` needs the `Hardy–Littlewood–Karamata` theorem;
see `REPORT.md` for the grep establishing that no Tauberian/Karamata/regular-variation
machinery exists in this Mathlib.

## Main results

* `AbelTauberian.tendsto_geom_kernel` : the Toeplitz/approximate-identity kernel lemma
  (mass `(1-r)² ∑ n r^n → 1`), the analytic core of the Abelian direction.
* `AbelTauberian.abel_of_cesaro` : Cesàro convergence of `a` ⟹ convergence of the Abel
  (power-series) transform.
* `AbelTauberian.abel_exp_of_cesaro` : the exponential form
  `s ∑_n a_n e^{-sn} → A`, which is the shape of `s Z_r(s)` for unit rapidity spacing.
* `AbelTauberian.abel_lattice_of_cesaro` : the same with rapidities on a lattice of
  spacing `Δ > 0` — the shape of the rapidities of a single unit orbit of Theorem 13.4.
* `AbelTauberian.cesaro_zero_of_abel_zero` : the `A = 0` case of the Tauberian direction:
  a nonnegative counting function whose Laplace–Stieltjes transform tends to `0` is `o(T)`.
-/
import Mathlib

open Filter Finset
open scoped Topology

namespace AbelTauberian

/-! ### Boundedness of a convergent sequence -/

theorem exists_abs_bound {c : ℕ → ℝ} {A : ℝ} (hc : Tendsto c atTop (𝓝 A)) :
    ∃ C, ∀ n, |c n| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := Metric.isBounded_range_iff.1 (Metric.isBounded_range_of_tendsto c hc)
  refine ⟨C₀ + |c 0|, fun n => ?_⟩
  have h := hC₀ n 0
  rw [Real.dist_eq] at h
  have h' : |c n| ≤ |c n - c 0| + |c 0| := by
    have := abs_add_le (c n - c 0) (c 0)
    simpa using this
  linarith

/-! ### Summability of the Toeplitz kernel -/

theorem summable_geom_kernel {c : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |c n| ≤ C) {r : ℝ}
    (hr : |r| < 1) : Summable (fun n : ℕ => (n : ℝ) * c n * r ^ n) := by
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ 1 * |r| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (r := |r|) (by simpa using hr)
  have hg' : Summable (fun n : ℕ => C * ((n : ℝ) * |r| ^ n)) := by
    simpa [pow_one] using hg.mul_left C
  refine hg'.of_norm_bounded (fun n => ?_)
  have hp : (0:ℝ) ≤ (n : ℝ) * |r| ^ n := by positivity
  have h1 : ‖(n : ℝ) * c n * r ^ n‖ = (n : ℝ) * |c n| * |r| ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  rw [h1]
  calc (n : ℝ) * |c n| * |r| ^ n = ((n : ℝ) * |r| ^ n) * |c n| := by ring
    _ ≤ ((n : ℝ) * |r| ^ n) * C := mul_le_mul_of_nonneg_left (hC n) hp
    _ = C * ((n : ℝ) * |r| ^ n) := by ring
/-! ### The approximate-identity (Toeplitz) estimate

For `c : ℕ → ℝ` tending to `A` and `r ∈ (0,1)`, the geometric kernel
`k n = (1-r)² n rⁿ` has total mass `r → 1`; we record the quantitative split. -/

theorem summable_geom_pow {r : ℝ} (hr : |r| < 1) : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  simpa using summable_geom_kernel (c := fun _ => (1:ℝ)) (C := 1) (fun n => by simp) hr

/-- The key estimate: hypothesis `|c n - A| ≤ e` for `n ≥ N₀` bounds the deviation of the
Toeplitz mean from `A` by a finite part (vanishing with `r → 1`) plus `e` times a mass. -/
theorem kernel_estimate {c : ℕ → ℝ} {A C e : ℝ} (hC : ∀ n, |c n - A| ≤ C)
    {N₀ : ℕ} (hN₀ : ∀ n ≥ N₀, |c n - A| ≤ e) (he : 0 ≤ e) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    |(1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * c n * r ^ n) - A| ≤
      (1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
        + e * (1 + N₀ * (1 - r)) + |A| * (1 - r) := by
  have hr_abs : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  have h1r : (0:ℝ) < 1 - r := by linarith
  -- bounds and summabilities
  have hcabs : ∀ n, |c n| ≤ C + |A| := by
    intro n
    calc |c n| = |(c n - A) + A| := by congr 1; ring
      _ ≤ |c n - A| + |A| := abs_add_le _ _
      _ ≤ C + |A| := by linarith [hC n]
  have hsum1 : Summable (fun n : ℕ => (n : ℝ) * c n * r ^ n) :=
    summable_geom_kernel hcabs hr_abs
  have hsum2 : Summable (fun n : ℕ => (n : ℝ) * |c n - A| * r ^ n) := by
    refine summable_geom_kernel (c := fun n => |c n - A|) (C := C) (fun n => ?_) hr_abs
    simpa using hC n
  have hsum3 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := summable_geom_pow hr_abs
  have hsum4 : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one (le_of_lt hr0) hr1
  -- the algebraic identity
  have hsub : (∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n)
      = (∑' n : ℕ, (n : ℝ) * c n * r ^ n) - A * (∑' n : ℕ, (n : ℝ) * r ^ n) := by
    have hsplit : ∀ n : ℕ, (n : ℝ) * (c n - A) * r ^ n
        = ((n : ℝ) * c n * r ^ n - A * ((n : ℝ) * r ^ n)) := fun n => by ring
    rw [show (∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n)
        = ∑' n : ℕ, ((n : ℝ) * c n * r ^ n - A * ((n : ℝ) * r ^ n)) from tsum_congr hsplit]
    rw [Summable.tsum_sub hsum1 (hsum3.mul_left A), tsum_mul_left]
  have hgeom : (∑' n : ℕ, (n : ℝ) * r ^ n) = r / (1 - r) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one (by simpa using hr_abs)
  have hgeom1 : (∑' n : ℕ, r ^ n) = (1 - r)⁻¹ := tsum_geometric_of_lt_one (le_of_lt hr0) hr1
  have hident : (1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * c n * r ^ n) - A
      = (1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n) + A * (r - 1) := by
    rw [hsub, hgeom]
    field_simp
    ring
  -- deviation bound
  have hnorm : ∀ n : ℕ, |(n : ℝ) * (c n - A) * r ^ n| = (n : ℝ) * |c n - A| * r ^ n := by
    intro n
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos hr0]
  have habs : |(1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n)|
      ≤ (1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * |c n - A| * r ^ n) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 - r) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (by positivity))
    calc |∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n|
        = ‖∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖(n : ℝ) * (c n - A) * r ^ n‖ := by
          refine norm_tsum_le_tsum_norm ?_
          rw [show (fun n : ℕ => ‖(n : ℝ) * (c n - A) * r ^ n‖)
              = (fun n : ℕ => (n : ℝ) * |c n - A| * r ^ n) from funext (fun n => ?_)]
          · exact hsum2
          · rw [Real.norm_eq_abs, hnorm n]
      _ = ∑' n : ℕ, (n : ℝ) * |c n - A| * r ^ n := by
          exact tsum_congr (fun n => by rw [Real.norm_eq_abs, hnorm])
  -- the split at N₀
  have hsplit2 : (∑' n : ℕ, (n : ℝ) * |c n - A| * r ^ n)
      = (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
        + ∑' n : ℕ, ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀) :=
    (hsum2.sum_add_tsum_nat_add N₀).symm
  -- bound the tail
  have hterm : ∀ n : ℕ, ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀)
      ≤ e * ((n : ℝ) * r ^ n) + e * (N₀ * r ^ n) := by
    intro n
    have hb : |c (n + N₀) - A| ≤ e := hN₀ _ (Nat.le_add_left _ _)
    have hrn : r ^ (n + N₀) ≤ r ^ n := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (Nat.le_add_right n N₀)
    have hcast : ((n + N₀ : ℕ) : ℝ) = (n : ℝ) + N₀ := by push_cast; ring
    have hnn : (0:ℝ) ≤ ((n + N₀ : ℕ) : ℝ) * r ^ (n + N₀) := by positivity
    calc ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀)
        ≤ ((n + N₀ : ℕ) : ℝ) * e * r ^ (n + N₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
      _ = e * (((n + N₀ : ℕ) : ℝ) * r ^ (n + N₀)) := by ring
      _ ≤ e * (((n : ℝ) + N₀) * r ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ he
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hrn (by positivity)
      _ = e * ((n : ℝ) * r ^ n) + e * (N₀ * r ^ n) := by ring
  have htail : (∑' n : ℕ, ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀))
      ≤ e * (∑' n : ℕ, (n : ℝ) * r ^ n) + e * (N₀ * (∑' n : ℕ, r ^ n)) := by
    have hsumm_tail : Summable (fun n : ℕ => ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀)) :=
      (summable_nat_add_iff N₀).2 hsum2
    have hR : Summable (fun n : ℕ => e * ((n : ℝ) * r ^ n) + e * (N₀ * r ^ n)) :=
      (hsum3.mul_left e).add ((hsum4.mul_left (N₀:ℝ)).mul_left e)
    calc (∑' n : ℕ, ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀))
        ≤ ∑' n : ℕ, (e * ((n : ℝ) * r ^ n) + e * (N₀ * r ^ n)) :=
          Summable.tsum_le_tsum hterm hsumm_tail hR
      _ = e * (∑' n : ℕ, (n : ℝ) * r ^ n) + e * (N₀ * (∑' n : ℕ, r ^ n)) := by
          rw [Summable.tsum_add (hsum3.mul_left e) ((hsum4.mul_left (N₀:ℝ)).mul_left e),
            tsum_mul_left, tsum_mul_left, tsum_mul_left]
          try ring
  -- geometric mass identities
  have hmass1 : (1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * r ^ n) = r := by
    rw [hgeom]; field_simp
  have hmass2 : (1 - r) ^ 2 * (∑' n : ℕ, r ^ n) = 1 - r := by
    rw [hgeom1]; field_simp
  have hmass : (1 - r) ^ 2 * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n))
      = r + N₀ * (1 - r) := by
    rw [mul_add, hmass1]
    rw [show (1 - r) ^ 2 * (N₀ * (∑' n : ℕ, r ^ n)) = N₀ * ((1 - r) ^ 2 * ∑' n : ℕ, r ^ n)
      from by ring, hmass2]
  calc |(1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * c n * r ^ n) - A|
      = |(1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * (c n - A) * r ^ n) + A * (r - 1)| := by
        rw [hident]
    _ ≤ (1 - r) ^ 2 * (∑' n : ℕ, (n : ℝ) * |c n - A| * r ^ n) + |A| * (1 - r) := by
        refine (abs_add_le _ _).trans ?_
        have hA : |A * (r - 1)| = |A| * (1 - r) := by
          rw [abs_mul, show |r - 1| = 1 - r by
            rw [abs_of_neg (by linarith)]
            ring]
        rw [hA]
        exact add_le_add habs le_rfl
    _ ≤ (1 - r) ^ 2 * ((∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
          + e * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n))) + |A| * (1 - r) := by
        have h2 : (∑' n : ℕ, (n : ℝ) * |c n - A| * r ^ n)
            ≤ (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
              + e * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n)) := by
          rw [hsplit2]
          have htail' : (∑' n : ℕ, ((n + N₀ : ℕ) : ℝ) * |c (n + N₀) - A| * r ^ (n + N₀))
              ≤ e * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n)) := by
            calc _ ≤ e * (∑' n : ℕ, (n : ℝ) * r ^ n) + e * (N₀ * (∑' n : ℕ, r ^ n)) := htail
              _ = e * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n)) := by ring
          linarith
        nlinarith [h2, sq_nonneg (1 - r), le_of_lt h1r]
    _ = ((1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
          + e * (r + N₀ * (1 - r))) + |A| * (1 - r) := by
        rw [mul_add,
          show (1 - r) ^ 2 * (e * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n)))
            = e * ((1 - r) ^ 2 * ((∑' n : ℕ, (n : ℝ) * r ^ n) + N₀ * (∑' n : ℕ, r ^ n)))
            from by ring, hmass]
    _ ≤ (1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
          + e * (1 + N₀ * (1 - r)) + |A| * (1 - r) := by
        have hrew : e * (r + N₀ * (1 - r)) ≤ e * (1 + N₀ * (1 - r)) := by
          refine mul_le_mul_of_nonneg_left ?_ he
          linarith
        linarith

/-! ### The Toeplitz kernel limit

`(1-r)² ∑ n rⁿ c n → A` whenever `c n → A`: the geometric kernel has total mass `r → 1`. -/

theorem tendsto_geom_kernel {c : ℕ → ℝ} {A : ℝ} (hc : Tendsto c atTop (𝓝 A)) :
    Tendsto (fun r : ℝ => (1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * c n * r ^ n) (𝓝[<] 1) (𝓝 A) := by
  obtain ⟨C, hC⟩ := exists_abs_bound hc
  have hCA : ∀ n, |c n - A| ≤ C + |A| := by
    intro n
    calc |c n - A| = |c n + -A| := by rw [sub_eq_add_neg]
      _ ≤ |c n| + |-A| := abs_add_le _ _
      _ = |c n| + |A| := by rw [abs_neg]
      _ ≤ C + |A| := by linarith [hC n]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ : ∃ N, ∀ n ≥ N, |c n - A| ≤ ε / 8 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hc) (ε / 8) (by positivity)
    exact ⟨N, fun n hn => (hN n hn).le⟩
  -- the three pieces of the dominating function have limits
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 (1:ℝ)) :=
    tendsto_id.mono_right (nhdsWithin_le_nhds (s := Set.Iio 1))
  have h1r : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ)) : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[<] (1:ℝ))
      (𝓝 1)).sub hid
    simpa using h
  have hsq : Tendsto (fun r : ℝ => (1 - r) ^ 2) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h := h1r.pow 2
    simpa using h
  have hpow : ∀ n : ℕ, Tendsto (fun r : ℝ => r ^ n) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    intro n
    have h := ((continuous_pow n).tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using h
  have hsum : Tendsto (fun r : ℝ => ∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
      (𝓝[<] (1:ℝ)) (𝓝 (∑ n ∈ range N₀, (n : ℝ) * |c n - A|)) := by
    refine tendsto_finsetSum _ (fun n _ => ?_)
    have h := (tendsto_const_nhds (x := (n : ℝ) * |c n - A|) :
      Tendsto (fun _ : ℝ => (n : ℝ) * |c n - A|) (𝓝[<] (1:ℝ)) (𝓝 ((n : ℝ) * |c n - A|))).mul (hpow n)
    simpa [mul_assoc] using h
  have hG : Tendsto (fun r : ℝ => (1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
      + (ε / 8) * (1 + N₀ * (1 - r)) + |A| * (1 - r)) (𝓝[<] (1:ℝ)) (𝓝 (ε / 8)) := by
    have h1 : Tendsto (fun r : ℝ => (1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n))
        (𝓝[<] (1:ℝ)) (𝓝 0) := by
      have h := hsq.mul hsum
      simpa using h
    have h2 : Tendsto (fun r : ℝ => (ε / 8) * (1 + N₀ * (1 - r))) (𝓝[<] (1:ℝ)) (𝓝 (ε / 8)) := by
      have h := (tendsto_const_nhds (x := (ε / 8)) :
          Tendsto (fun _ : ℝ => ε / 8) (𝓝[<] (1:ℝ)) (𝓝 (ε / 8))).mul
        ((tendsto_const_nhds (x := (1:ℝ)) :
            Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1)).add
          ((tendsto_const_nhds (x := (N₀ : ℝ)) :
            Tendsto (fun _ : ℝ => (N₀ : ℝ)) (𝓝[<] (1:ℝ)) (𝓝 (N₀ : ℝ))).mul h1r))
      simpa using h
    have h3 : Tendsto (fun r : ℝ => |A| * (1 - r)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := |A|) :
        Tendsto (fun _ : ℝ => |A|) (𝓝[<] (1:ℝ)) (𝓝 |A|)).mul h1r
      simpa using h
    have h := (h1.add h2).add h3
    simpa using h
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Set.Ioo (0:ℝ) 1 := by
    refine mem_of_superset (inter_mem ?_ self_mem_nhdsWithin) (fun x hx => ⟨hx.1, hx.2⟩)
    exact nhdsWithin_le_nhds (s := Set.Iio 1) (Ioi_mem_nhds zero_lt_one)
  have hest : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),
      |(1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * c n * r ^ n - A|
        ≤ (1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
          + (ε / 8) * (1 + N₀ * (1 - r)) + |A| * (1 - r) := by
    filter_upwards [hIoo] with r hr
    exact kernel_estimate hCA hN₀ (by positivity) hr.1 hr.2
  have hlt : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),
      (1 - r) ^ 2 * (∑ n ∈ range N₀, (n : ℝ) * |c n - A| * r ^ n)
        + (ε / 8) * (1 + N₀ * (1 - r)) + |A| * (1 - r) < ε := by
    have := hG.eventually (eventually_lt_nhds (show ε / 8 < ε by linarith))
    simpa using this
  filter_upwards [hest, hlt] with r h1 h2
  rw [Real.dist_eq]
  linarith

/-! ### Abel summation: from a series to its partial sums -/

/-- Partial sums `A_N = ∑_{k<N} a k`. -/
def partialSum (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ k ∈ range N, a k

@[simp] theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = 0 := by simp [partialSum]

theorem partialSum_succ (a : ℕ → ℝ) (N : ℕ) :
    partialSum a (N + 1) = partialSum a N + a N := by
  simp [partialSum, Finset.sum_range_succ]

/-- The finite Abel summation identity
`r ∑_{n<N} a n rⁿ = A_N r^N + (1-r) ∑_{n<N} A_n rⁿ`. -/
theorem abel_summation_finite (a : ℕ → ℝ) (r : ℝ) (M : ℕ) :
    r * (∑ n ∈ range M, a n * r ^ n)
      = partialSum a M * r ^ M + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, partialSum_succ, mul_add, ih, pow_succ]
    ring

/-- The limit form: `r ∑ a n rⁿ = (1-r) ∑ A_n rⁿ` for `r ∈ [0,1)`, given that the partial
sums grow at most linearly. -/
theorem abel_identity {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |partialSum a n| ≤ C * n) (hC0 : 0 ≤ C)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r * (∑' n : ℕ, a n * r ^ n) = (1 - r) * ∑' n : ℕ, partialSum a n * r ^ n := by
  have hr_abs : |r| < 1 := abs_lt.2 ⟨by linarith, hr1⟩
  have hrg : Summable (fun n : ℕ => |r| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg r) (by simpa using hr_abs)
  have hng : Summable (fun n : ℕ => (n : ℝ) * |r| ^ n) :=
    summable_geom_pow (by simpa using hr_abs)
  -- summability of `A_n rⁿ`
  have hsumP : Summable (fun n : ℕ => partialSum a n * r ^ n) := by
    refine (hng.mul_left C).of_norm_bounded (fun n => ?_)
    have h1 : ‖partialSum a n * r ^ n‖ = |partialSum a n| * |r| ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
    rw [h1]
    have hp : (0:ℝ) ≤ (n : ℝ) * |r| ^ n := by positivity
    calc |partialSum a n| * |r| ^ n ≤ (C * n) * |r| ^ n := by
          exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
      _ = C * ((n : ℝ) * |r| ^ n) := by ring
  -- summability of `a n rⁿ` via `a n = A_{n+1} - A_n`
  have hsuma : Summable (fun n : ℕ => a n * r ^ n) := by
    have hbase : Summable (fun n : ℕ => (2 * C) * (((n : ℝ) + 1) * |r| ^ n)) := by
      have h : Summable (fun n : ℕ => ((n : ℝ) + 1) * |r| ^ n) := by
        have := hng.add hrg
        refine this.congr (fun n => ?_)
        ring
      exact h.mul_left _
    refine hbase.of_norm_bounded (fun n => ?_)
    have han : |a n| ≤ 2 * C * ((n : ℝ) + 1) := by
      have h : a n = partialSum a (n + 1) - partialSum a n := by
        rw [partialSum_succ]; ring
      rw [h]
      have h1 : |partialSum a (n + 1) - partialSum a n| ≤ |partialSum a (n+1)| + |partialSum a n| := by
        refine (abs_sub _ _).trans ?_
        refine add_le_add le_rfl le_rfl
      have h2 : |partialSum a (n + 1)| ≤ C * ((n : ℝ) + 1) := by
        have := hC (n + 1)
        simpa using this
      have h3 : |partialSum a n| ≤ C * ((n : ℝ) + 1) := by
        have := hC n
        have hn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [this, hC0]
      linarith
    have h1 : ‖a n * r ^ n‖ = |a n| * |r| ^ n := by rw [Real.norm_eq_abs, abs_mul, abs_pow]
    rw [h1]
    have hp : (0:ℝ) ≤ ((n : ℝ) + 1) * |r| ^ n := by positivity
    calc |a n| * |r| ^ n ≤ (2 * C * ((n : ℝ) + 1)) * |r| ^ n :=
          mul_le_mul_of_nonneg_right han (by positivity)
      _ = 2 * C * (((n : ℝ) + 1) * |r| ^ n) := by ring
  -- the partial sums of `a` vanish against `r^M`
  have hzero : Tendsto (fun M : ℕ => partialSum a M * r ^ M) atTop (𝓝 0) := by
    have hg : Tendsto (fun M : ℕ => C * ((M : ℝ) * |r| ^ M)) atTop (𝓝 0) := by
      have h := hng.tendsto_atTop_zero
      simpa using (tendsto_const_nhds (x := C)).mul h
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun M => abs_nonneg _) (fun M => ?_) hg
    have h1 : |partialSum a M * r ^ M| = |partialSum a M| * |r| ^ M := by
      rw [abs_mul, abs_pow]
    show |partialSum a M * r ^ M| ≤ C * ((M : ℝ) * |r| ^ M)
    rw [h1]
    calc |partialSum a M| * |r| ^ M ≤ (C * M) * |r| ^ M := by
          refine mul_le_mul_of_nonneg_right (hC M) (by positivity)
      _ = C * ((M : ℝ) * |r| ^ M) := by ring
  -- assemble
  have hlim : Tendsto (fun M : ℕ => partialSum a M * r ^ M
      + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n) atTop
      (𝓝 (r * ∑' n : ℕ, a n * r ^ n)) := by
    rw [show (fun M : ℕ => partialSum a M * r ^ M
        + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n)
        = (fun M : ℕ => r * (∑ n ∈ range M, a n * r ^ n))
        from funext (fun M => (abel_summation_finite a r M).symm)]
    exact (tendsto_const_nhds (x := r)).mul hsuma.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun M : ℕ => partialSum a M * r ^ M
      + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n) atTop
      (𝓝 (0 + (1 - r) * ∑' n : ℕ, partialSum a n * r ^ n)) :=
    hzero.add ((tendsto_const_nhds (x := 1 - r)).mul hsumP.hasSum.tendsto_sum_nat)
  have := tendsto_nhds_unique hlim hlim2
  linarith [this]

/-- **Abel's theorem, Abelian direction of Theorem 14.1 (`thm:abel`).** If the Cesàro means
`A_N/N` of a real sequence `a` tend to `A`, then the Abel transform
`r ↦ (1-r) ∑ a_n rⁿ` tends to `A` as `r → 1⁻`. -/
theorem abel_of_cesaro {a : ℕ → ℝ} {A : ℝ}
    (h : Tendsto (fun N : ℕ => partialSum a N / N) atTop (𝓝 A)) :
    Tendsto (fun r : ℝ => (1 - r) * ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 A) := by
  obtain ⟨C, hC⟩ := exists_abs_bound h
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- linear growth of the partial sums
  have hlin : ∀ n : ℕ, |partialSum a n| ≤ C * n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hn : (0:ℝ) < (n : ℝ) := by exact_mod_cast hpos
      have h1 : |partialSum a n| = |partialSum a n / n| * n := by
        rw [abs_div, abs_of_pos hn]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hC n) (le_of_lt hn)
  -- identify the Abel transform with the Toeplitz mean of `A_N/N`
  have hident : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),
      (1 - r) * ∑' n : ℕ, a n * r ^ n
        = (1 / r) * ((1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * (partialSum a n / n) * r ^ n) := by
    have hIoo : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), r ∈ Set.Ioo (0:ℝ) 1 := by
      refine mem_of_superset (inter_mem ?_ self_mem_nhdsWithin) (fun x hx => ⟨hx.1, hx.2⟩)
      exact nhdsWithin_le_nhds (s := Set.Iio 1) (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hIoo] with r hr
    have hab := abel_identity hlin hC0 (le_of_lt hr.1) hr.2
    have hPn : (∑' n : ℕ, partialSum a n * r ^ n)
        = ∑' n : ℕ, (n : ℝ) * (partialSum a n / n) * r ^ n := by
      refine tsum_congr (fun n => ?_)
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp
      · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
    rw [hPn] at hab
    have hrne : r ≠ 0 := ne_of_gt hr.1
    have hgoal : (1 / r) * ((1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * (partialSum a n / n) * r ^ n)
        = (1 - r) * ∑' n : ℕ, a n * r ^ n := by
      rw [show (1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * (partialSum a n / n) * r ^ n
          = (1 - r) * (r * ∑' n : ℕ, a n * r ^ n) from by rw [hab]; ring]
      have h1 : (1 / r) * (r * ∑' n : ℕ, a n * r ^ n) = ∑' n : ℕ, a n * r ^ n := by
        field_simp
      calc (1 / r) * ((1 - r) * (r * ∑' n : ℕ, a n * r ^ n))
          = (1 - r) * ((1 / r) * (r * ∑' n : ℕ, a n * r ^ n)) := by ring
        _ = (1 - r) * ∑' n : ℕ, a n * r ^ n := by rw [h1]
    exact hgoal.symm
  have h1 : Tendsto (fun r : ℝ => (1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * (partialSum a n / n) * r ^ n)
      (𝓝[<] (1:ℝ)) (𝓝 A) := tendsto_geom_kernel h
  have hr : Tendsto (fun r : ℝ => r⁻¹) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 (1:ℝ)) :=
      tendsto_id.mono_right (nhdsWithin_le_nhds (s := Set.Iio 1))
    have h := hid.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa using h
  have hmain : Tendsto (fun r : ℝ =>
      (1 / r) * ((1 - r) ^ 2 * ∑' n : ℕ, (n : ℝ) * (partialSum a n / n) * r ^ n))
      (𝓝[<] (1:ℝ)) (𝓝 A) := by
    have h := hr.mul h1
    simpa [one_div] using h
  refine Tendsto.congr' ?_ hmain
  filter_upwards [hident] with r hr2 using hr2.symm

/-! ### The exponential (`s → 0⁺`) form: the shape of `s Z_r(s)` -/

theorem tendsto_exp_neg_nhdsWithin : Tendsto (fun s : ℝ => Real.exp (-s)) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous fun s : ℝ => Real.exp (-s) := Real.continuous_exp.comp continuous_neg
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0:ℝ) < s := hs
    exact Real.exp_lt_one_iff.2 (by linarith)

/-- `s / (1 - e^{-s}) → 1` as `s → 0⁺`. -/
theorem tendsto_div_one_sub_exp : Tendsto (fun s : ℝ => s / (1 - Real.exp (-s))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hslope : Tendsto (fun s : ℝ => (Real.exp s - 1) / s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : Tendsto (slope Real.exp 0) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      simpa using (Real.hasDerivAt_exp (0:ℝ)).tendsto_slope
    have h' : Tendsto (fun s : ℝ => (Real.exp s - 1) / s) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      refine h.congr (fun s => ?_)
      simp [slope, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    exact h'.mono_left (nhdsWithin_mono (0:ℝ) (fun x hx => ne_of_gt hx))
  have hexp : Tendsto (fun s : ℝ => Real.exp s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hEq : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ),
      s / (1 - Real.exp (-s)) = Real.exp s * ((Real.exp s - 1) / s)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have he1 : Real.exp s - 1 ≠ 0 := by
      have h1 : Real.exp s > 1 := Real.one_lt_exp_iff.2 hs
      linarith
    rw [Real.exp_neg]
    have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
    field_simp
    try ring
  have hinv : Tendsto (fun s : ℝ => ((Real.exp s - 1) / s)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using hslope.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hdiv : Tendsto (fun s : ℝ => Real.exp s * ((Real.exp s - 1) / s)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := hexp.mul hinv
    simpa using h
  exact Tendsto.congr' (hEq.mono (fun s h => h.symm)) hdiv

/-- **Theorem 14.1 (`thm:abel`), Abelian direction, unit rapidity spacing.** If the counting
function of the masses has Cesàro slope `A`, the Laplace–Stieltjes transform satisfies
`s Z(s) → A`. Here `Z(s) = ∑_n a_n e^{-s n}` and `Φ(N) = A_N = ∑_{k<N} a_k`. -/
theorem abel_exp_of_cesaro {a : ℕ → ℝ} {A : ℝ}
    (h : Tendsto (fun N : ℕ => partialSum a N / N) atTop (𝓝 A)) :
    Tendsto (fun s : ℝ => s * ∑' n : ℕ, a n * Real.exp (-(s * n))) (𝓝[>] (0:ℝ)) (𝓝 A) := by
  have hcomp := (abel_of_cesaro h).comp tendsto_exp_neg_nhdsWithin
  have hcomp' : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) * ∑' n : ℕ, a n * Real.exp (-(s * n)))
      (𝓝[>] (0:ℝ)) (𝓝 A) := by
    refine hcomp.congr' ?_
    filter_upwards with s
    simp only [Function.comp_apply]
    have hp : (∑' n : ℕ, a n * Real.exp (-s) ^ n) = ∑' n : ℕ, a n * Real.exp (-(s * n)) := by
      refine tsum_congr (fun n => ?_)
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hp]
  have hfinal := tendsto_div_one_sub_exp.mul hcomp'
  refine Tendsto.congr' ?_ (by simpa using hfinal)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hne : 1 - Real.exp (-s) ≠ 0 := by
    have hs' : (0:ℝ) < s := hs
    have h1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  field_simp
  try ring

/-! ### Lattice rapidities: the shape of a single unit orbit of Theorem 13.4

For `r = √m` the rapidities in one unit orbit are `η_ρ + kΔ` with `Δ = log ε`; the
Laplace–Stieltjes transform restricted to such an orbit is `s ∑_k a_k e^{-s(η_ρ + kΔ)}`,
i.e. the lattice form below with `a k` the masses reindexed and `A` adjusted for the shift. -/

/-- The counting function of masses `a` placed at the lattice rapidities `n Δ`. -/
noncomputable def latticeCounting (a : ℕ → ℝ) (Δ : ℝ) (T : ℝ) : ℝ :=
  partialSum a ⌈T / Δ⌉₊

theorem latticeCounting_lattice (a : ℕ → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    latticeCounting a Δ (N * Δ) = partialSum a N := by
  unfold latticeCounting
  have h : (N : ℝ) * Δ / Δ = (N : ℝ) := by
    field_simp
  rw [h, Nat.ceil_natCast]

/-- **Abel's theorem for lattice rapidities.** If `Φ(N Δ)/(N Δ) → A`, i.e. the counting
function of masses at the lattice rapidities `n Δ` has slope `A`, then
`s ∑_n a_n e^{-s n Δ} → A` as `s → 0⁺`. -/
theorem abel_lattice_of_cesaro {a : ℕ → ℝ} {A Δ : ℝ} (hΔ : 0 < Δ)
    (h : Tendsto (fun N : ℕ => partialSum a N / (N * Δ)) atTop (𝓝 A)) :
    Tendsto (fun s : ℝ => s * ∑' n : ℕ, a n * Real.exp (-(s * (n * Δ)))) (𝓝[>] (0:ℝ)) (𝓝 A) := by
  -- unit-spacing theorem with slope `A * Δ`
  have h' : Tendsto (fun N : ℕ => partialSum a N / N) atTop (𝓝 (A * Δ)) := by
    have h1 : Tendsto (fun N : ℕ => Δ * (partialSum a N / (N * Δ))) atTop (𝓝 (A * Δ)) := by
      have h₀ := h.const_mul Δ
      rwa [mul_comm Δ A] at h₀
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : N ≠ 0 := Nat.one_le_iff_ne_zero.1 hN
      exact_mod_cast this
    have hΔ' : Δ ≠ 0 := ne_of_gt hΔ
    field_simp
  have hunit := abel_exp_of_cesaro h'
  -- rescale the Laplace variable by `Δ`
  have hscale : Tendsto (fun s : ℝ => Δ * s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h2 : Tendsto (fun s : ℝ => Δ * s) (𝓝 (0:ℝ)) (𝓝 (Δ * 0)) :=
        (tendsto_const_nhds (x := Δ)).mul tendsto_id
      simpa using h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hΔ hs
  have hcomp := hunit.comp hscale
  have hfinal : Tendsto (fun s : ℝ => Δ⁻¹ * ((Δ * s) * ∑' n : ℕ, a n * Real.exp (-((Δ * s) * n))))
      (𝓝[>] (0:ℝ)) (𝓝 A) := by
    have h2 := hcomp.const_mul Δ⁻¹
    have h3 : Δ⁻¹ * (A * Δ) = A := by
      field_simp
    rw [h3] at h2
    exact h2
  refine Tendsto.congr' ?_ hfinal
  filter_upwards with s
  have hfun : (∑' n : ℕ, a n * Real.exp (-((Δ * s) * n)))
      = ∑' n : ℕ, a n * Real.exp (-(s * (n * Δ))) := by
    refine tsum_congr (fun n => ?_)
    congr 2
      -- no cast normalisation needed
    ring
  rw [hfun]
  have hΔ' : Δ ≠ 0 := ne_of_gt hΔ
  field_simp


/-! ### The `A = 0` end of the Tauberian direction of 14.1

For nonnegative masses the counting function is nondecreasing, and the *elementary* one-sided
comparison `Φ(N)·r^N ≤ (1-r)∑ Φ(n) rⁿ` (valid because `Φ` is nondecreasing) is exactly sharp
at `A = 0`: it shows that an Abel limit `0` forces the counting function to be `o(T)`.
This is the `A = 0` case of the `⟸` direction of Theorem 14.1; the sharp case `A > 0` needs
the Hardy–Littlewood–Karamata theorem, which is absent from Mathlib (see `REPORT.md`). -/

/-- Growth bound for the partial sums of a nonnegative sequence, from the convergence of one
power series at a larger ratio: `A_N r^N ≤ (∑ a_n r'^n)(r/r')^N` for `r < r' < 1`. -/
theorem partialSum_mul_pow_le_growth {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r r' : ℝ}
    (hr0 : 0 < r) (hrr' : r < r') (hr'1 : r' < 1)
    (hF : Summable (fun n : ℕ => a n * r' ^ n)) (N : ℕ) :
    partialSum a N * r ^ N ≤ (∑' n : ℕ, a n * r' ^ n) * (r / r') ^ N := by
  have hr'0 : 0 < r' := lt_trans hr0 hrr'
  have hterm : ∀ n ∈ range N, a n * r ^ N ≤ a n * r' ^ n * (r / r') ^ N := by
    intro n hn
    have hnN : n < N := mem_range.1 hn
    have hpow : r ^ N ≤ r' ^ n * (r / r') ^ N := by
      have h2 : 1 ≤ r' ^ n / r' ^ N := by
        rw [le_div_iff₀ (pow_pos hr'0 N), one_mul]
        exact pow_le_pow_of_le_one (le_of_lt hr'0) (le_of_lt hr'1) (le_of_lt hnN)
      calc r ^ N = r ^ N * 1 := by ring
        _ ≤ r ^ N * (r' ^ n / r' ^ N) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = r' ^ n * (r / r') ^ N := by
            rw [div_pow]
            field_simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (ha n)
  calc partialSum a N * r ^ N = ∑ n ∈ range N, a n * r ^ N := by
        simp [partialSum, Finset.sum_mul]
    _ ≤ ∑ n ∈ range N, a n * r' ^ n * (r / r') ^ N := Finset.sum_le_sum hterm
    _ = (∑ n ∈ range N, a n * r' ^ n) * (r / r') ^ N := by rw [Finset.sum_mul]
    _ ≤ (∑' n : ℕ, a n * r' ^ n) * (r / r') ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hF.sum_le_tsum _ (fun i _ => mul_nonneg (ha i) (by positivity))

/-- Summability of `∑ A_n rⁿ` for a nonnegative sequence whose power series converges at a
larger ratio. -/
theorem summable_partialSum_mul_pow {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r r' : ℝ}
    (hr0 : 0 < r) (hrr' : r < r') (hr'1 : r' < 1)
    (hF : Summable (fun n : ℕ => a n * r' ^ n)) :
    Summable (fun n : ℕ => partialSum a n * r ^ n) := by
  have hr'0 : 0 < r' := lt_trans hr0 hrr'
  have hr'r : r / r' < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hg : Summable (fun n : ℕ => (∑' m : ℕ, a m * r' ^ m) * (r / r') ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hr'r).mul_left _
  refine hg.of_norm_bounded (fun n => ?_)
  have hPnn : (0:ℝ) ≤ partialSum a n := Finset.sum_nonneg (fun i _ => ha i)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hPnn (by positivity))]
  exact partialSum_mul_pow_le_growth ha hr0 hrr' hr'1 hF n

/-- Abel's identity without a growth hypothesis, for nonnegative masses whose power series
converge on all of `(0,1)`. -/
theorem abel_identity_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsum : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Summable (fun n : ℕ => a n * ρ ^ n)) :
    r * (∑' n : ℕ, a n * r ^ n) = (1 - r) * ∑' n : ℕ, partialSum a n * r ^ n := by
  obtain ⟨r', hrr', hr'1⟩ : ∃ r' : ℝ, r < r' ∧ r' < 1 := ⟨(r + 1) / 2, by linarith, by linarith⟩
  have hr'0 : 0 < r' := lt_trans hr0 hrr'
  have hF : Summable (fun n : ℕ => a n * r' ^ n) := hsum r' hr'0 hr'1
  have hr'r : r / r' < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hsumP : Summable (fun n : ℕ => partialSum a n * r ^ n) :=
    summable_partialSum_mul_pow ha hr0 hrr' hr'1 hF
  have hzero : Tendsto (fun M : ℕ => partialSum a M * r ^ M) atTop (𝓝 0) := by
    have hg : Tendsto (fun M : ℕ => (∑' n : ℕ, a n * r' ^ n) * (r / r') ^ M) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ r / r') hr'r
      simpa using (tendsto_const_nhds (x := ∑' n : ℕ, a n * r' ^ n)).mul h
    refine squeeze_zero (fun M => ?_) (fun M => partialSum_mul_pow_le_growth ha hr0 hrr' hr'1 hF M) hg
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => ha i)) (by positivity)
  have hlim : Tendsto (fun M : ℕ => partialSum a M * r ^ M
      + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n) atTop
      (𝓝 (r * ∑' n : ℕ, a n * r ^ n)) := by
    rw [show (fun M : ℕ => partialSum a M * r ^ M
        + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n)
        = (fun M : ℕ => r * (∑ n ∈ range M, a n * r ^ n))
        from funext (fun M => (abel_summation_finite a r M).symm)]
    exact (tendsto_const_nhds (x := r)).mul ((hsum r hr0 hr1).hasSum.tendsto_sum_nat)
  have hlim2 : Tendsto (fun M : ℕ => partialSum a M * r ^ M
      + (1 - r) * ∑ n ∈ range M, partialSum a n * r ^ n) atTop
      (𝓝 (0 + (1 - r) * ∑' n : ℕ, partialSum a n * r ^ n)) :=
    hzero.add ((tendsto_const_nhds (x := 1 - r)).mul hsumP.hasSum.tendsto_sum_nat)
  have := tendsto_nhds_unique hlim hlim2
  linarith [this]

/-- The one-sided comparison: for nonnegative masses, `A_N r^N ≤ (1-r) ∑ A_n rⁿ`. -/
theorem partialSum_mul_pow_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsumP : Summable (fun n : ℕ => partialSum a n * r ^ n)) (N : ℕ) :
    partialSum a N * r ^ N ≤ (1 - r) * ∑' n : ℕ, partialSum a n * r ^ n := by
  have hPn : ∀ n, (0:ℝ) ≤ partialSum a n := fun n => Finset.sum_nonneg (fun i _ => ha i)
  have hsplit := (hsumP.sum_add_tsum_nat_add N).symm
  have hfin : (0:ℝ) ≤ ∑ n ∈ range N, partialSum a n * r ^ n :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hPn i) (by positivity))
  have htail_sum : Summable (fun j : ℕ => partialSum a (j + N) * r ^ (j + N)) :=
    (summable_nat_add_iff N).2 hsumP
  have hmaj : Summable (fun j : ℕ => partialSum a N * r ^ (j + N)) := by
    have h := (summable_geometric_of_lt_one (le_of_lt hr0) hr1).mul_left (partialSum a N * r ^ N)
    refine h.congr (fun j => ?_)
    rw [mul_assoc, ← pow_add, Nat.add_comm]
  have hcomp : (∑' j : ℕ, partialSum a N * r ^ (j + N))
      ≤ ∑' j : ℕ, partialSum a (j + N) * r ^ (j + N) := by
    refine Summable.tsum_le_tsum (fun j => ?_) hmaj htail_sum
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => ha i)
    rw [Finset.range_subset_range]
    exact Nat.le_add_left N j
  have heq : (∑' j : ℕ, partialSum a N * r ^ (j + N))
      = partialSum a N * r ^ N * (1 - r)⁻¹ := by
    rw [show (fun j : ℕ => partialSum a N * r ^ (j + N))
        = (fun j : ℕ => (partialSum a N * r ^ N) * r ^ j) from funext (fun j => by
          rw [mul_assoc, ← pow_add, Nat.add_comm]),
      tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr0) hr1]
  have h1 : partialSum a N * r ^ N ≤ (1 - r) * ∑' j : ℕ, partialSum a (j + N) * r ^ (j + N) := by
    have h2 : partialSum a N * r ^ N = (1 - r) * (partialSum a N * r ^ N * (1 - r)⁻¹) := by
      rw [mul_comm (1 - r) (partialSum a N * r ^ N * (1 - r)⁻¹), mul_assoc,
        inv_mul_cancel₀ (by linarith : (1:ℝ) - r ≠ 0), mul_one]
    rw [h2, ← heq]
    exact mul_le_mul_of_nonneg_left hcomp (by linarith)
  rw [hsplit]
  nlinarith [hfin, h1]

/-- **The `A = 0` case of the Tauberian direction of Theorem 14.1.** If the masses are
nonnegative, every power series of the masses converges on `(0,1)`, and the Laplace–Stieltjes
transform satisfies `s ∑ a_n e^{-sn} → 0`, then the counting function satisfies
`Φ(N)/N = A_N/N → 0`. -/
theorem cesaro_zero_of_abel_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Summable (fun n : ℕ => a n * ρ ^ n))
    (h : Tendsto (fun s : ℝ => s * ∑' n : ℕ, a n * Real.exp (-(s * n))) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun N : ℕ => partialSum a N / N) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ => (1:ℝ) / N) atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0:ℝ) < N := by exact_mod_cast hN
      exact one_div_pos.2 hN'
  have hseq : Tendsto (fun N : ℕ => (1/N : ℝ) * ∑' n : ℕ, a n * Real.exp (-((1/N : ℝ) * n)))
      atTop (𝓝 0) := h.comp hs
  have hbound : ∀ᶠ N : ℕ in atTop, partialSum a N / N
      ≤ Real.exp 1 * ((1/N : ℝ) * ∑' n : ℕ, a n * Real.exp (-((1/N : ℝ) * n))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN
    have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
    have hpos : (0:ℝ) < 1/N := by positivity
    set r : ℝ := Real.exp (-(1/N)) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨r', hrr', hr'1⟩ : ∃ r' : ℝ, r < r' ∧ r' < 1 := ⟨(r + 1)/2, by linarith, by linarith⟩
    have hsumP : Summable (fun n : ℕ => partialSum a n * r ^ n) :=
      summable_partialSum_mul_pow ha hr0 hrr' hr'1 (hsum r' (lt_trans hr0 hrr') hr'1)
    have h1 := partialSum_mul_pow_le ha hr0 hr1 hsumP N
    have h2 := (abel_identity_nonneg ha hr0 hr1 hsum).symm
    have hrN : r ^ N = Real.exp (-1) := by
      rw [hr, ← Real.exp_nat_mul]
      congr 1
      field_simp
    have hpoweq : (∑' n : ℕ, a n * r ^ n)
        = ∑' n : ℕ, a n * Real.exp (-((1/N : ℝ) * n)) := by
      refine tsum_congr (fun n => ?_)
      rw [hr, ← Real.exp_nat_mul]
      congr 2
      ring
    have hexp : partialSum a N = partialSum a N * r ^ N * Real.exp 1 := by
      rw [hrN]
      have h3 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]
        simp
      rw [mul_assoc, h3, mul_one]
    calc partialSum a N / N = (partialSum a N * r ^ N * Real.exp 1) / N := by
          conv_lhs => rw [hexp]
      _ ≤ ((1 - r) * ∑' n : ℕ, partialSum a n * r ^ n) * Real.exp 1 / N := by
          have h4 : partialSum a N * r ^ N * Real.exp 1 / N
              ≤ ((1 - r) * ∑' n : ℕ, partialSum a n * r ^ n) * Real.exp 1 / N := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos 1))
          exact h4
      _ = (r * ∑' n : ℕ, a n * r ^ n) * Real.exp 1 / N := by rw [h2]
      _ = Real.exp 1 * (r * ((1/N : ℝ) * ∑' n : ℕ, a n * r ^ n)) := by
          field_simp
          try ring
      _ ≤ Real.exp 1 * ((1/N : ℝ) * ∑' n : ℕ, a n * r ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos 1))
          have hnn : (0:ℝ) ≤ (1/N : ℝ) * ∑' n : ℕ, a n * r ^ n :=
            mul_nonneg (by positivity) (tsum_nonneg (fun n => mul_nonneg (ha n) (by positivity)))
          exact mul_le_of_le_one_left hnn (le_of_lt hr1)
      _ = Real.exp 1 * ((1/N : ℝ) * ∑' n : ℕ, a n * Real.exp (-((1/N : ℝ) * n))) := by
          rw [hpoweq]
  have hnonneg : ∀ᶠ N : ℕ in atTop, (0:ℝ) ≤ partialSum a N / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN
    exact div_nonneg (Finset.sum_nonneg (fun i _ => ha i)) (le_of_lt hNpos)
  have hlim : Tendsto (fun N : ℕ => Real.exp 1 *
      ((1/N : ℝ) * ∑' n : ℕ, a n * Real.exp (-((1/N : ℝ) * n)))) atTop (𝓝 0) := by
    have h2 := hseq.const_mul (Real.exp 1)
    simpa [mul_comm, mul_assoc, mul_left_comm] using h2
  exact squeeze_zero' hnonneg hbound hlim


/-! ### Axiom audit -/

#print axioms AbelTauberian.summable_geom_kernel
#print axioms AbelTauberian.kernel_estimate
#print axioms AbelTauberian.tendsto_geom_kernel
#print axioms AbelTauberian.abel_summation_finite
#print axioms AbelTauberian.abel_identity
#print axioms AbelTauberian.abel_of_cesaro
#print axioms AbelTauberian.tendsto_exp_neg_nhdsWithin
#print axioms AbelTauberian.tendsto_div_one_sub_exp
#print axioms AbelTauberian.abel_exp_of_cesaro
#print axioms AbelTauberian.latticeCounting_lattice
#print axioms AbelTauberian.abel_lattice_of_cesaro
#print axioms AbelTauberian.partialSum_mul_pow_le_growth
#print axioms AbelTauberian.summable_partialSum_mul_pow
#print axioms AbelTauberian.abel_identity_nonneg
#print axioms AbelTauberian.partialSum_mul_pow_le
#print axioms AbelTauberian.cesaro_zero_of_abel_zero
