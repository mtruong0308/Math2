import Mathlib

/-!
# Paper R (rapidity): the `κ` invariant and the sector bookkeeping

The rapidity paper (R) defines the amplitude `a_η` as a Cesàro limit of a weighted lattice
sum, and then observes (Proposition 14.5 and Corollary 14.7) that the combination
`κ r = r ^ 3 * a_η r` is invariant under integer shifts of `r`.  Neither the definition of
`a_η` nor its evaluation is formalised here; what *is* formalised is the purely algebraic
content of Corollary 14.7, which needs no analysis at all:

* `shiftLaw_iff` : the paper's divided shift law `a (r+k) = (r/(r+k))^3 a r` and the
  multiplied form `(r+k)^3 a (r+k) = r^3 a r` carry the same information (for `r, r+k ≠ 0`);
* `kappa_shift`, `kappa_periodic`, `kappa_nat_shift`, `kappa_eq_of_sub_int` : hence `κ` is
  invariant under every integer shift, is `1`-periodic on the positive axis, and depends on
  `r` only through `r mod 1`;
* `periodic_kappa_of_mul_shift` : the same conclusion stated as `Function.Periodic`.

The rest of the file formalises the other purely arithmetic statements of paper R:

* §2 the sector bookkeeping: `Q r n₀ n₄ = n₄^2 - r^2 n₀^2` has the sign of the chamber,
  the wedge or the null set according to `r|n₀|` against `|n₄|` (`Q_pos_iff`,
  `Q_pos_iff_chamber`, `Q_neg_iff`, `Q_eq_zero_iff`), the lattice is symmetric in
  `n₀ ↦ -n₀` (the factor `2` of Theorem 13.1), and the swap `(n₀,n₄) ↦ (n₄,n₀)` carries
  `Q_s` to `-s^2 Q_{1/s}` with the weight relation of Proposition 14.5(ii) (`Q_swap`,
  `weight_swap`, `chamber_swap_iff`);
* §3 the Fibonacci chamber arithmetic: the sign of the gap identity (Corollary 8.2),
  `F_k ≥ k-1`, `F_k → ∞`, the even ratio limit (Corollary 9.4), the recursion of `G`
  (Lemma 10.1), the value `L = 1/√5` (Lemma 10.4) and the bound of Corollary 10.3, the
  Fibonacci-free form of `E` at general `k` (Theorem 12.1), the `G`-form of the mass shell
  `q_{2m}` (Lemma 11.1) and the limiting weight of Corollary 11.4.

Everything is over `ℝ`; no `sorry`, no `native_decide`, only `import Mathlib`.
-/

namespace RapidityKappa

open Filter Real
open scoped goldenRatio Topology

/-! ## 1. The invariant `κ` -/

/-- `κ r = r ^ 3 * a r`: the quantity of paper R, Corollary 14.7. -/
def kappa (a : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 3 * a r

/-- The shift law of paper R, Proposition 14.5(i), on the whole positive axis. -/
def ShiftLaw (a : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ k : ℤ, 0 < r + k → a (r + k) = (r / (r + k)) ^ 3 * a r

/-- The divided and the multiplied forms of the shift law carry the same information. -/
theorem shiftLaw_iff (a : ℝ → ℝ) :
    ShiftLaw a ↔
      ∀ r : ℝ, 0 < r → ∀ k : ℤ, 0 < r + k → (r + k) ^ 3 * a (r + k) = r ^ 3 * a r := by
  constructor
  · intro h r hr k hk
    rw [h r hr k hk]
    have h1 : (r + k) * (r / (r + k)) = r := by
      field_simp
    calc (r + k) ^ 3 * ((r / (r + k)) ^ 3 * a r)
        = ((r + k) * (r / (r + k))) ^ 3 * a r := by ring
      _ = r ^ 3 * a r := by rw [h1]
  · intro h r hr k hk
    have h3 : (r + k) ^ 3 ≠ 0 := by
      have hpos : (0 : ℝ) < r + k := hk
      positivity
    have key := h r hr k hk
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff h3, mul_comm]
    exact key

/-- **Corollary 14.7** (the algebraic content): `κ r = r ^ 3 a r` is invariant under every
integer shift of `r` for which both arguments are positive. -/
theorem kappa_shift (a : ℝ → ℝ) (h : ShiftLaw a) {r : ℝ} (hr : 0 < r) (k : ℤ)
    (hk : 0 < r + k) : kappa a (r + k) = kappa a r := by
  unfold kappa
  exact (shiftLaw_iff a).1 h r hr k hk

/-- Corollary 14.7, unit shift: `κ (r + 1) = κ r` on the positive axis. -/
theorem kappa_periodic (a : ℝ → ℝ) (h : ShiftLaw a) {r : ℝ} (hr : 0 < r) :
    kappa a (r + 1) = kappa a r := by
  have hk : (0 : ℝ) < r + ((1 : ℤ) : ℝ) := by push_cast; linarith
  simpa using kappa_shift a h hr 1 hk

/-- Corollary 14.7, iterated: `κ (r + n) = κ r` for every `n : ℕ`. -/
theorem kappa_nat_shift (a : ℝ → ℝ) (h : ShiftLaw a) {r : ℝ} (hr : 0 < r) :
    ∀ n : ℕ, kappa a ((r : ℝ) + n) = kappa a r
  | 0 => by simp
  | n + 1 => by
    have hrn : (0 : ℝ) < r + n := by positivity
    have hstep : kappa a (((r : ℝ) + n) + 1) = kappa a ((r : ℝ) + n) :=
      kappa_periodic a h (r := (r : ℝ) + n) hrn
    have heq : ((r : ℝ) + ((n + 1 : ℕ) : ℝ)) = ((r : ℝ) + n) + 1 := by
      push_cast; ring
    rw [heq, hstep, kappa_nat_shift a h hr n]

/-- `κ` depends on `r` only through `r mod 1`: two positive arguments differing by an
integer have the same `κ`. -/
theorem kappa_eq_of_sub_int (a : ℝ → ℝ) (h : ShiftLaw a) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hd : ∃ k : ℤ, r' = r + k) : kappa a r' = kappa a r := by
  obtain ⟨k, rfl⟩ := hd
  exact kappa_shift a h hr k hr'

/-- The same conclusion in the shape of `Function.Periodic`: a function satisfying the
multiplied shift law has `1`-periodic `κ`. -/
theorem periodic_kappa_of_mul_shift (a : ℝ → ℝ)
    (h : ∀ r : ℝ, ∀ k : ℤ, (r + k) ^ 3 * a (r + k) = r ^ 3 * a r) :
    Function.Periodic (kappa a) 1 := by
  intro r
  simpa [kappa] using h r 1

/-! ## 2. The sector bookkeeping

Paper R splits the lattice into the two chambers `q > 0`, the two halves of the wedge
`q < 0` and the null set `q = 0`, where `q(n₀,n₄) = n₄^2 - r^2 n₀^2`.  The identification of
these sectors, the symmetry in `n₀ ↦ -n₀` (which is the factor `2` of Theorem 13.1) and the
reciprocity algebra of Proposition 14.5(ii) are all exact. -/

/-- The indefinite form `Q r n₀ n₄ = n₄ ^ 2 - r ^ 2 * n₀ ^ 2`. -/
def Q (r n₀ n₄ : ℝ) : ℝ := n₄ ^ 2 - r ^ 2 * n₀ ^ 2

/-- `Q > 0` is the chamber condition `r |n₀| < |n₄|`. -/
theorem Q_pos_iff {r : ℝ} (hr : 0 < r) (n₀ n₄ : ℝ) :
    0 < Q r n₀ n₄ ↔ r * |n₀| < |n₄| := by
  unfold Q
  rw [sub_pos, show r ^ 2 * n₀ ^ 2 = (r * n₀) ^ 2 by ring, sq_lt_sq, abs_mul,
    abs_of_pos hr]

/-- `Q < 0` is the wedge condition `|n₄| < r |n₀|`. -/
theorem Q_neg_iff {r : ℝ} (hr : 0 < r) (n₀ n₄ : ℝ) :
    Q r n₀ n₄ < 0 ↔ |n₄| < r * |n₀| := by
  unfold Q
  rw [sub_neg, show r ^ 2 * n₀ ^ 2 = (r * n₀) ^ 2 by ring, sq_lt_sq, abs_mul,
    abs_of_pos hr]

/-- `Q = 0` is the null set `|n₄| = r |n₀|`. -/
theorem Q_eq_zero_iff {r : ℝ} (hr : 0 < r) (n₀ n₄ : ℝ) :
    Q r n₀ n₄ = 0 ↔ |n₄| = r * |n₀| := by
  unfold Q
  rw [sub_eq_zero, show r ^ 2 * n₀ ^ 2 = (r * n₀) ^ 2 by ring, sq_eq_sq_iff_abs_eq_abs,
    abs_mul, abs_of_pos hr]

/-- The two chambers are the two signs of `n₄`: this is the `q > 0` half of the four-sector
split. -/
theorem Q_pos_iff_chamber {r : ℝ} (hr : 0 < r) (n₀ n₄ : ℝ) :
    0 < Q r n₀ n₄ ↔ r * |n₀| < n₄ ∨ n₄ < -(r * |n₀|) := by
  rw [Q_pos_iff hr, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- The sign trichotomy in the paper's shape: a nonzero lattice point lies in a chamber, in
the wedge, or on the null set. -/
theorem sector_trichotomy (r n₀ n₄ : ℝ) :
    0 < Q r n₀ n₄ ∨ Q r n₀ n₄ < 0 ∨ Q r n₀ n₄ = 0 := by
  rcases lt_trichotomy (Q r n₀ n₄) 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- `Q` is even in `n₀`: the two signs of `n₀` carry the same sector, which is the factor
`2` in the display of Theorem 13.1 and in `eq:sectors`. -/
theorem Q_neg_n0 (r n₀ n₄ : ℝ) : Q r (-n₀) n₄ = Q r n₀ n₄ := by
  unfold Q; ring

/-- `Q` is even in `n₄`, so the two chambers are mirror images. -/
theorem Q_neg_n4 (r n₀ n₄ : ℝ) : Q r n₀ (-n₄) = Q r n₀ n₄ := by
  unfold Q; ring

/-- **The reciprocity algebra of Proposition 14.5(ii)**: under the swap `(n₀,n₄) ↦ (n₄,n₀)`
the form `Q_s` becomes `-s^2 Q_{1/s}`. -/
theorem Q_swap {s : ℝ} (hs : 0 < s) (n₀ n₄ : ℝ) :
    Q s n₄ n₀ = -(s ^ 2) * Q s⁻¹ n₀ n₄ := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  unfold Q
  field_simp
  ring

/-- Hence the swap multiplies the weight `|Q|^{-3}` by exactly `s^{-6}`, which is the
weight identity inside `a_η(1/s) = s^6 a_η^-(s)`. -/
theorem weight_swap {s : ℝ} (hs : 0 < s) (n₀ n₄ : ℝ) :
    (1 / |Q s n₄ n₀|) ^ 3 = (1 / s) ^ 6 * (1 / |Q s⁻¹ n₀ n₄|) ^ 3 := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have h1 : |Q s n₄ n₀| = s ^ 2 * |Q s⁻¹ n₀ n₄| := by
    rw [Q_swap hs, abs_mul, abs_neg, abs_of_pos hs2]
  rw [h1, show (1 / (s ^ 2 * |Q s⁻¹ n₀ n₄|)) = (1 / s ^ 2) * (1 / |Q s⁻¹ n₀ n₄|) by
    field_simp]
  rw [mul_pow]
  congr 1
  field_simp

/-- The swap also identifies the *sectors*: the chamber of `Q_{1/s}` in the swapped
coordinates is one half of the wedge of `Q_s`, which is why `a_η(1/s)` and `a_η^-(s)` (not
`a_η(s)`) are the quantities that agree up to `s^6`. -/
theorem chamber_swap_iff {s : ℝ} (hs : 0 < s) (n₀ n₄ : ℝ) :
    (1 / s) * |n₄| < n₀ ↔ |n₄| < s * n₀ := by
  have hdiv : (1 / s) * |n₄| = |n₄| / s := by ring
  rw [hdiv, div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

/-! ## 3. The Fibonacci chamber arithmetic -/

/-- `G k = F k / φ ^ k`. -/
noncomputable def G (k : ℕ) : ℝ := (Nat.fib k : ℝ) / φ ^ k

/-- `ψ ^ k` has the sign `(-1) ^ k`. -/
theorem goldenConj_pow_pos_iff (k : ℕ) : 0 < ψ ^ k ↔ Even k := by
  have hψ : ψ = -φ⁻¹ := by
    have := inv_goldenRatio
    linarith
  have hφ : (0 : ℝ) < φ := goldenRatio_pos
  rw [hψ, neg_pow]
  have hpow : (0 : ℝ) < (φ⁻¹) ^ k := by positivity
  constructor
  · intro h
    by_contra hk
    rw [Nat.not_even_iff_odd] at hk
    rw [hk.neg_one_pow] at h
    linarith
  · intro hk
    rw [hk.neg_one_pow]
    positivity

/-- **Corollary 8.2** (chamber membership): `F_{k+1} > φ F_k` exactly at even `k`. -/
theorem fib_chamber_iff (k : ℕ) : φ * (Nat.fib k : ℝ) < (Nat.fib (k + 1) : ℝ) ↔ Even k := by
  have hgap := fib_succ_sub_goldenRatio_mul_fib k
  have hiff : φ * (Nat.fib k : ℝ) < (Nat.fib (k + 1) : ℝ) ↔ 0 < ψ ^ k := by
    rw [← sub_pos, hgap]
  rw [hiff, goldenConj_pow_pos_iff]

/-- **Lemma 9.1**: `F k ≥ k - 1`. -/
theorem fib_ge (k : ℕ) : k - 1 ≤ Nat.fib k := by
  rw [Nat.sub_le_iff_le_add]
  exact Nat.le_fib_add_one k

/-- **Corollary 9.2**: `F k → ∞`. -/
theorem fib_tendsto_atTop : Tendsto Nat.fib atTop atTop := by
  have hsub : Tendsto (fun k : ℕ => k - 1) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b + 1)] with a ha
    omega
  exact tendsto_atTop_mono (fun k => fib_ge k) hsub

/-- **Proposition 9.3** (quoted from Mathlib): `F_{k+1}/F_k → φ`. -/
theorem fib_ratio_tendsto :
    Tendsto (fun k : ℕ => (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)) atTop (𝓝 φ) :=
  tendsto_fib_succ_div_fib_atTop

/-- **Corollary 9.4** (even ratio): `F_{2m+2}/F_{2m} → φ ^ 2`. -/
theorem fib_even_ratio_tendsto :
    Tendsto (fun m : ℕ => (Nat.fib (2 * m + 2) : ℝ) / (Nat.fib (2 * m) : ℝ)) atTop
      (𝓝 (φ ^ 2)) := by
  have hmono : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hmono2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have h1 : Tendsto (fun m : ℕ => (Nat.fib (2 * m + 2) : ℝ) / (Nat.fib (2 * m + 1) : ℝ))
      atTop (𝓝 φ) := by
    have := tendsto_fib_succ_div_fib_atTop.comp hmono
    simpa [Function.comp_def, show ∀ m : ℕ, 2 * m + 1 + 1 = 2 * m + 2 from fun m => by ring]
      using this
  have h2 : Tendsto (fun m : ℕ => (Nat.fib (2 * m + 1) : ℝ) / (Nat.fib (2 * m) : ℝ))
      atTop (𝓝 φ) := tendsto_fib_succ_div_fib_atTop.comp hmono2
  have hmul := h1.mul h2
  have hval : φ * φ = φ ^ 2 := by ring
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards with m
  have hpos : (0 : ℝ) < (Nat.fib (2 * m + 1) : ℝ) := by
    have : 0 < 2 * m + 1 := by omega
    exact_mod_cast Nat.fib_pos.2 this
  field_simp

/-- **Lemma 10.1** (recursion of `G`): `G (k+1) = G k + (-1)^k / φ^(2k+1)`. -/
theorem G_step (k : ℕ) : G (k + 1) = G k + (-1 : ℝ) ^ k / φ ^ (2 * k + 1) := by
  have hφ : (0 : ℝ) < φ := goldenRatio_pos
  have hgap := fib_succ_sub_goldenRatio_mul_fib k
  have hψ : ψ = -φ⁻¹ := by
    have := inv_goldenRatio
    linarith
  have hψk : ψ ^ k = (-1 : ℝ) ^ k / φ ^ k := by
    rw [hψ, neg_pow, inv_pow]
    ring
  unfold G
  have hp : (φ : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hp2 : (φ : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  rw [show (Nat.fib (k + 1) : ℝ) = φ * (Nat.fib k : ℝ) + ψ ^ k by linarith, hψk]
  rw [pow_succ]
  field_simp
  ring

/-- **Lemma 10.2** (exact error, `sub_G` of `results/lean/phi_rapidity.lean`): the error
about `L = 1/√5` is exactly `(-1)^k/(φ^{2k} √5)`. -/
theorem sub_G (k : ℕ) :
    1 / Real.sqrt 5 - G k = (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5) := by
  have hφ : (0 : ℝ) < φ := goldenRatio_pos
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hψ : ψ = -φ⁻¹ := by
    have := inv_goldenRatio
    linarith
  have h1 : 1 / Real.sqrt 5 - G k = ψ ^ k / (φ ^ k * Real.sqrt 5) := by
    unfold G
    rw [coe_fib_eq]
    field_simp
    ring
  have h2 : ψ ^ k / (φ ^ k * Real.sqrt 5) = (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5) := by
    rw [hψ, neg_pow, inv_pow]
    have h2k : (2 : ℕ) * k = k + k := by ring
    rw [h2k, pow_add]
    field_simp
  rw [h1, h2]

/-- **Lemma 10.4**: `G k → 1/√5`. -/
theorem G_tendsto : Tendsto G atTop (𝓝 (1 / Real.sqrt 5)) := by
  have hφ : (1 : ℝ) < φ := one_lt_goldenRatio
  have hmul : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hφT : Tendsto (fun k : ℕ => φ ^ (2 * k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hφ).comp hmul
  have hu : Tendsto (fun k : ℕ => (φ ^ (2 * k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hφT
  have habs : ∀ k : ℕ, |(-1 : ℝ) ^ k / φ ^ (2 * k)| = (φ ^ (2 * k))⁻¹ := by
    intro k
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (pow_pos goldenRatio_pos _), one_div]
  have h0 : Tendsto (fun k : ℕ => (-1 : ℝ) ^ k / φ ^ (2 * k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simp only [Function.comp_def]
    have hfun : (fun k : ℕ => |(-1 : ℝ) ^ k / φ ^ (2 * k)|) = fun k => (φ ^ (2 * k))⁻¹ :=
      funext habs
    rw [hfun]
    exact hu
  have heq : ∀ k : ℕ, (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5)
      = (-1 : ℝ) ^ k / φ ^ (2 * k) * (1 / Real.sqrt 5) := by
    intro k
    have hp : (0 : ℝ) < φ ^ (2 * k) := pow_pos goldenRatio_pos _
    have hsq : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    field_simp
  have hb : Tendsto (fun k : ℕ => (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5)) atTop (𝓝 0) := by
    have h := h0.mul_const (1 / Real.sqrt 5)
    simp only [zero_mul] at h
    exact Tendsto.congr (fun k => (heq k).symm) h
  have hlim : Tendsto (fun k : ℕ => 1 / Real.sqrt 5 - (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5))
      atTop (𝓝 (1 / Real.sqrt 5)) := by
    have h := (tendsto_const_nhds (x := (1 / Real.sqrt 5))).sub hb
    simpa using h
  have hpt : ∀ k : ℕ,
      1 / Real.sqrt 5 - (-1 : ℝ) ^ k / (φ ^ (2 * k) * Real.sqrt 5) = G k := by
    intro k
    have := sub_G k
    linarith
  exact Tendsto.congr hpt hlim

/-- **Corollary 10.3**: `|L - G k| ≤ φ^{-(2k+1)}`. -/
theorem G_bound (k : ℕ) : |1 / Real.sqrt 5 - G k| ≤ 1 / φ ^ (2 * k + 1) := by
  have hφ : (0 : ℝ) < φ := goldenRatio_pos
  have hsqrt : φ ≤ Real.sqrt 5 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h2φ : 2 * φ = 1 + Real.sqrt 5 := by simp only [Real.goldenRatio]; ring
    nlinarith
  have hval : |1 / Real.sqrt 5 - G k| = 1 / (φ ^ (2 * k) * Real.sqrt 5) := by
    rw [sub_G k, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < φ ^ (2 * k) * Real.sqrt 5)]
  rw [hval]
  have ha : (0 : ℝ) < φ ^ (2 * k + 1) := by positivity
  have hle : φ ^ (2 * k + 1) ≤ φ ^ (2 * k) * Real.sqrt 5 := by
    rw [pow_succ]
    nlinarith [pow_pos hφ (2 * k)]
  exact one_div_le_one_div_of_le ha hle

/-- `q_{2m} = F_{2m+1}^2 - φ^2 F_{2m}^2`, the mass shell of the `2m`-th Fibonacci point. -/
noncomputable def qFib (m : ℕ) : ℝ :=
  (Nat.fib (2 * m + 1) : ℝ) ^ 2 - φ ^ 2 * (Nat.fib (2 * m) : ℝ) ^ 2

/-- **Lemma 11.1**: `q_{2m} = 2φ G_{2m} + φ^{-4m}`. -/
theorem qFib_formula (m : ℕ) : qFib m = 2 * φ * G (2 * m) + 1 / φ ^ (4 * m) := by
  have hφ : (0 : ℝ) < φ := goldenRatio_pos
  have hψ : ψ = -φ⁻¹ := by
    have := inv_goldenRatio
    linarith
  have hgap := fib_succ_sub_goldenRatio_mul_fib (2 * m)
  have hψ2m : ψ ^ (2 * m) = 1 / φ ^ (2 * m) := by
    rw [hψ, neg_pow, inv_pow]
    have : Even (2 * m) := ⟨m, by ring⟩
    rw [this.neg_one_pow]
    ring
  have hF : (Nat.fib (2 * m + 1) : ℝ) = φ * (Nat.fib (2 * m) : ℝ) + 1 / φ ^ (2 * m) := by
    rw [← hψ2m]; linarith
  unfold qFib
  rw [hF]
  have hp : (φ : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hp4 : (φ : ℝ) ^ (4 * m) ≠ 0 := by positivity
  have hG : G (2 * m) = (Nat.fib (2 * m) : ℝ) / φ ^ (2 * m) := rfl
  rw [hG]
  field_simp
  ring

/-- The limiting weight of **Corollary 11.4** as printed: `(2φ/√5)^{-3} = 5√5/(8φ^3)`. -/
theorem weight_constant : ((2 * φ / Real.sqrt 5)⁻¹) ^ 3 = 5 * Real.sqrt 5 / (8 * φ ^ 3) := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have key : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [h5]
  have h1 : (2 * φ / Real.sqrt 5)⁻¹ = Real.sqrt 5 / (2 * φ) := inv_div _ _
  rw [h1, div_pow, key]
  have h2 : (2 * φ) ^ 3 = 8 * φ ^ 3 := by ring
  rw [h2]

/-- **Corollary 11.4** (first half): `q_{2m} → 2φ/√5`. -/
theorem qFib_tendsto : Tendsto qFib atTop (𝓝 (2 * φ / Real.sqrt 5)) := by
  have hmul2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hmul4 : Tendsto (fun m : ℕ => 4 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have hG : Tendsto (fun m : ℕ => G (2 * m)) atTop (𝓝 (1 / Real.sqrt 5)) :=
    G_tendsto.comp hmul2
  have hbase : Tendsto (fun m : ℕ => φ ^ (4 * m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio).comp hmul4
  have h4 : Tendsto (fun m : ℕ => 1 / φ ^ (4 * m)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hbase
    simpa [one_div, Function.comp_def] using h
  have hsum : Tendsto (fun m : ℕ => 2 * φ * G (2 * m) + 1 / φ ^ (4 * m)) atTop
      (𝓝 (2 * φ * (1 / Real.sqrt 5) + 0)) :=
    (tendsto_const_nhds.mul hG).add h4
  rw [add_zero] at hsum
  have hval : 2 * φ * (1 / Real.sqrt 5) = 2 * φ / Real.sqrt 5 := by ring
  rw [hval] at hsum
  exact Tendsto.congr (fun m => (qFib_formula m).symm) hsum

/-- **Corollary 11.4** (second half): the weight `q_{2m}^{-3}` tends to `5√5/(8φ^3)`. -/
theorem weight_tendsto :
    Tendsto (fun m : ℕ => (qFib m)⁻¹ ^ 3) atTop (𝓝 (5 * Real.sqrt 5 / (8 * φ ^ 3))) := by
  have h0 : (2 * φ / Real.sqrt 5) ≠ 0 := by positivity
  have hlim := (qFib_tendsto.inv₀ h0).pow 3
  rw [weight_constant] at hlim
  exact hlim

/-- **Theorem 12.1** in the paper's general-`k` form (the file `phi_rapidity.lean` proves
the even case only). -/
theorem Efib (k : ℕ) :
    ((Nat.fib (k + 1) : ℝ) + φ * (Nat.fib k : ℝ)) * ((-1 : ℝ) ^ k * φ ^ k)
      = (-1 : ℝ) ^ k * (2 * φ ^ (k + 1) * (Nat.fib k : ℝ)) + 1 := by
  have hφ : (0 : ℝ) < φ := goldenRatio_pos
  have hgap := fib_succ_sub_goldenRatio_mul_fib k
  have hψ : ψ = -φ⁻¹ := by
    have := inv_goldenRatio
    linarith
  have hψk : ψ ^ k = (-1 : ℝ) ^ k / φ ^ k := by
    rw [hψ, neg_pow, inv_pow]
    ring
  have hF : (Nat.fib (k + 1) : ℝ) = φ * (Nat.fib k : ℝ) + ψ ^ k := by linarith
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hone : ψ ^ k * ((-1 : ℝ) ^ k * φ ^ k) = 1 := by
    rw [hψk]
    have hp : (φ : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hφ k)
    have h1 : (-1 : ℝ) ^ k / φ ^ k * ((-1 : ℝ) ^ k * φ ^ k)
        = (-1 : ℝ) ^ k * (-1 : ℝ) ^ k := by
      field_simp
    rw [h1, hsq]
  have hmain : (φ * (Nat.fib k : ℝ) + ψ ^ k + φ * (Nat.fib k : ℝ)) * ((-1 : ℝ) ^ k * φ ^ k)
      = 2 * φ * (Nat.fib k : ℝ) * ((-1 : ℝ) ^ k * φ ^ k) + 1 := by
    rw [show φ * (Nat.fib k : ℝ) + ψ ^ k + φ * (Nat.fib k : ℝ)
        = 2 * (φ * (Nat.fib k : ℝ)) + ψ ^ k by ring]
    rw [add_mul, hone]
    ring
  rw [hF, hmain, pow_succ]
  ring

end RapidityKappa

#print axioms RapidityKappa.shiftLaw_iff
#print axioms RapidityKappa.kappa_shift
#print axioms RapidityKappa.kappa_periodic
#print axioms RapidityKappa.kappa_nat_shift
#print axioms RapidityKappa.kappa_eq_of_sub_int
#print axioms RapidityKappa.periodic_kappa_of_mul_shift
#print axioms RapidityKappa.Q_pos_iff
#print axioms RapidityKappa.Q_neg_iff
#print axioms RapidityKappa.Q_eq_zero_iff
#print axioms RapidityKappa.Q_pos_iff_chamber
#print axioms RapidityKappa.sector_trichotomy
#print axioms RapidityKappa.Q_neg_n0
#print axioms RapidityKappa.Q_neg_n4
#print axioms RapidityKappa.Q_swap
#print axioms RapidityKappa.weight_swap
#print axioms RapidityKappa.chamber_swap_iff
#print axioms RapidityKappa.goldenConj_pow_pos_iff
#print axioms RapidityKappa.fib_chamber_iff
#print axioms RapidityKappa.fib_ge
#print axioms RapidityKappa.fib_tendsto_atTop
#print axioms RapidityKappa.fib_ratio_tendsto
#print axioms RapidityKappa.fib_even_ratio_tendsto
#print axioms RapidityKappa.G_step
#print axioms RapidityKappa.sub_G
#print axioms RapidityKappa.G_tendsto
#print axioms RapidityKappa.G_bound
#print axioms RapidityKappa.qFib_formula
#print axioms RapidityKappa.weight_constant
#print axioms RapidityKappa.qFib_tendsto
#print axioms RapidityKappa.weight_tendsto
#print axioms RapidityKappa.Efib
