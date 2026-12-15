import Mathlib

/-!
  ## Theorem 13.1, Step 1, in one file

  This is the unsubmitted `ray_zeta.lean` of the earlier run (the ray decomposition, the
  `ζ(6)` multiplicity sum and the axis, verbatim) with two sections appended:

  * `Phi_eq_zeta_six_mul_raySum_unconditional` — the summability hypothesis of the ray
    decomposition is discharged, so `Φ(T) = ζ(6)·(primitive-ray sum)` holds with no
    hypothesis (`kappa` … `summable_ray_window`);
  * `PhiTwo_eq_two_mul_Phi` — the mirror `(p,q) ↦ (p,-q)` preserves the weight `Q` and
    negates the rapidity, so the both-signs window sum is `2Φ(T)`; with the axis term
    (`hasSum_axis_zeta_six`, `= ζ(6)`) this is the paper's `S(k) = ζ(6) + 2Φ(artanh(φ/k))`.

  All declarations are checked to depend only on `[propext, Classical.choice, Quot.sound]`.
-/

open Real Filter
open scoped goldenRatio Topology

set_option maxHeartbeats 400000


namespace GoldenAmplitude

/-! ## 0. `φ`, `√5` and the division-free form of `1/√5` -/
-- (verbatim from `amplitude_phi.lean`)

theorem sq5 : Real.sqrt 5 ^ 2 = 5 := by
  rw [sq]; exact Real.mul_self_sqrt (by norm_num)

theorem sqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt5_eq : Real.sqrt 5 = 2 * φ - 1 := by
  have h : φ = (1 + Real.sqrt 5) / 2 := rfl
  linarith

theorem sqrt5_ne_zero : (Real.sqrt 5 : ℝ) ≠ 0 := ne_of_gt sqrt5_pos

theorem phi_pos : (0 : ℝ) < φ := goldenRatio_pos

theorem phi_lt_two : φ < 2 := goldenRatio_lt_two

theorem one_lt_phi : (1 : ℝ) < φ := one_lt_goldenRatio

theorem phi_ne_zero : (φ : ℝ) ≠ 0 := goldenRatio_ne_zero

theorem phi_sq' : φ ^ 2 = φ + 1 := goldenRatio_sq

/-- `1/√5` in the form `(2φ-1)/5`, which keeps every identity below division-free. -/
noncomputable def invS5 : ℝ := (2 * φ - 1) / 5

theorem invS5_eq : invS5 = 1 / Real.sqrt 5 := by
  rw [invS5, ← sqrt5_eq]
  field_simp
  exact sq5

theorem invS5_pos : 0 < invS5 := by
  rw [invS5_eq]; positivity

/-! ## 1. The definitions of `amplitude_phi.lean` needed here (verbatim) -/

/-- The chamber `C = {q ≥ 1, p > φq}`. -/
def Chamber (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ φ * (v.2 : ℝ) < (v.1 : ℝ)

/-- The paper's `x = p - φq`. -/
noncomputable def X (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - φ * (v.2 : ℝ)

/-- `p + φq`, the paper's numerator in `z = (p+φq)/(p-φq)`. -/
noncomputable def A (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) + φ * (v.2 : ℝ)

/-- The paper's `z = (p+φq)/(p-φq)`. -/
noncomputable def Z (v : ℤ × ℤ) : ℝ := A v / X v

/-- The paper's weight `q(p,q) = p² - φ²q²`, which is `A v * X v`. -/
noncomputable def Q (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 - φ ^ 2 * (v.2 : ℝ) ^ 2

/-- The paper's `Q_∞ = Q + x²/√5`, the limit of the weight along the orbit. -/
noncomputable def Qinf (v : ℤ × ℤ) : ℝ := Q v + X v ^ 2 * invS5

/-- The norm form `N(p,q) = p² - pq - q²` of `Z[φ]`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

/-- The rapidity `η(p,q) = artanh(φq/p) = ½ log z` of a chamber point. -/
noncomputable def eta (v : ℤ × ℤ) : ℝ := Real.log (Z v) / 2

theorem X_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < X v := by
  obtain ⟨-, hx⟩ := h
  simp only [X]; linarith

theorem A_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < A v := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < φ * (q : ℝ) := by nlinarith [phi_pos, hq1]
  simp only [A]
  linarith

/-- On the chamber the ratio `z` is strictly bigger than `1`, so the rapidity `η` is
strictly positive: the paper's cut-off `0 < η < T` is the same as `η < T` for `T > 0`
on the chamber (the locus `η = 0` is the axis `n₀ = 0`, which is not in the chamber). -/
theorem one_lt_Z_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 1 < Z v := by
  have hX := X_pos_of_chamber h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have h1 := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hAX : X v < A v := by
    simp only [A, X]
    nlinarith [phi_pos, hq]
  rw [Z, one_lt_div hX]
  exact hAX

theorem eta_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < eta v := by
  have hZ := one_lt_Z_of_chamber h
  have hlog := Real.log_pos hZ
  simp only [eta]
  linarith


/-! ## 2. The ray decomposition: every chamber point is a unique multiple of a
primitive pair -/

/-- A pair is primitive when its coordinates are coprime.  We use `Int.gcd = 1`; the
equivalent Bézout form `IsCoprime` is `primitive_iff_isCoprime`. -/
def Primitive (v : ℤ × ℤ) : Prop := Int.gcd v.1 v.2 = 1

theorem primitive_iff_isCoprime {v : ℤ × ℤ} : Primitive v ↔ IsCoprime v.1 v.2 :=
  Int.isCoprime_iff_gcd_eq_one.symm

theorem primitive_one_zero : Primitive (1, 0) := by
  simp [Primitive]

/-! ## 3. The weight and the rapidity along a ray (copied from `amplitude_phi.lean`) -/

/-- **Step 1 of Theorem 13.1**: the rapidity is unchanged under scaling a pair by a
positive integer, `η(mp,mq) = η(p,q)`. -/
theorem eta_smul (m : ℤ) (hm : 0 < m) (v : ℤ × ℤ) :
    eta (m * v.1, m * v.2) = eta v := by
  have hm' : ((m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  simp only [eta, Z, A, X]
  have h1 : ((m * v.1 : ℤ) : ℝ) + φ * ((m * v.2 : ℤ) : ℝ)
      = (m : ℝ) * ((v.1 : ℝ) + φ * (v.2 : ℝ)) := by push_cast; ring
  have h2 : ((m * v.1 : ℤ) : ℝ) - φ * ((m * v.2 : ℤ) : ℝ)
      = (m : ℝ) * ((v.1 : ℝ) - φ * (v.2 : ℝ)) := by push_cast; ring
  rw [h1, h2, mul_div_mul_left _ _ hm']

/-- **Step 1 of Theorem 13.1**: the weight scales by `m²`, `q(mp,mq) = m²q(p,q)`. -/
theorem Q_smul (m : ℤ) (v : ℤ × ℤ) :
    Q (m * v.1, m * v.2) = (m : ℝ) ^ 2 * Q v := by
  simp only [Q]
  push_cast
  ring

/-- Hence the weight to the power `-3` scales by `m^{-6}`, the `ζ(6)` of Step 1. -/
theorem Q_smul_inv_cube (m : ℤ) (hm : 0 < m) (v : ℤ × ℤ) :
    (Q (m * v.1, m * v.2))⁻¹ ^ 3 = ((m : ℝ)⁻¹) ^ 6 * (Q v)⁻¹ ^ 3 := by
  have hm' : ((m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  rw [Q_smul]
  have key : (((m : ℝ) ^ 2 * Q v))⁻¹ = (Q v)⁻¹ * (((m : ℝ) ^ 2)⁻¹) := mul_inv_rev _ _
  rw [key, mul_pow]
  have h2 : ((((m : ℝ) ^ 2)⁻¹)) ^ 3 = ((m : ℝ)⁻¹) ^ 6 := by
    rw [inv_pow, ← pow_mul]
    norm_num
  rw [h2]
  ring

section Rays

theorem ne_zero_of_chamber {v : ℤ × ℤ} (h : Chamber v) : v ≠ 0 := by
  rintro rfl
  have hq : (1 : ℤ) ≤ (0 : ℤ × ℤ).2 := h.1
  exact absurd hq (by norm_num)

/-- **Step 1 of Theorem 13.1, existence of the ray**: every nonzero pair is a positive
integer multiple of a primitive pair. -/
theorem ray_exists (v : ℤ × ℤ) (hv : v ≠ 0) :
    ∃ (m : ℕ) (u : ℤ × ℤ), 1 ≤ m ∧ Primitive u ∧ v = ((m : ℤ) * u.1, (m : ℤ) * u.2) := by
  obtain ⟨v1, v2⟩ := v
  have hv' : ((v1, v2) : ℤ × ℤ) ≠ 0 := hv
  have hgcd : 0 < Int.gcd v1 v2 := by
    rw [Int.gcd_eq_natAbs]
    rcases eq_or_ne v1 0 with h1 | h1
    · rcases eq_or_ne v2 0 with h2 | h2
      · exact absurd (Prod.ext h1 h2) hv'
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h2)
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h1)
  set g : ℕ := Int.gcd v1 v2 with hg
  obtain ⟨p', q', hcop, hv1, hv2⟩ := Int.exists_gcd_one hgcd
  refine ⟨g, (p', q'), hgcd, hcop, ?_⟩
  simp only [Prod.mk.injEq]
  exact ⟨by rw [hv1]; ring, by rw [hv2]; ring⟩

/-- **Step 1 of Theorem 13.1, uniqueness of the ray**: a nonzero pair determines its
primitive direction and its multiplier. -/
theorem ray_unique {m₁ m₂ : ℕ} {u₁ u₂ : ℤ × ℤ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : Primitive u₁) (h₂ : Primitive u₂)
    (h : ((m₁ : ℤ) * u₁.1, (m₁ : ℤ) * u₁.2) = ((m₂ : ℤ) * u₂.1, (m₂ : ℤ) * u₂.2)) :
    m₁ = m₂ ∧ u₁ = u₂ := by
  have hm1z : (m₁ : ℤ) ≠ 0 := by
    have : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁
    omega
  have hx : (m₁ : ℤ) * u₁.1 = (m₂ : ℤ) * u₂.1 := congrArg Prod.fst h
  have hy : (m₁ : ℤ) * u₁.2 = (m₂ : ℤ) * u₂.2 := congrArg Prod.snd h
  have hx' : (m₂ : ℤ) * u₂.1 = (m₁ : ℤ) * u₁.1 := hx.symm
  have hy' : (m₂ : ℤ) * u₂.2 = (m₁ : ℤ) * u₁.2 := hy.symm
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * u₂.1 + b * u₂.2 = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mpr h₂
  obtain ⟨a', b', hab'⟩ : ∃ a' b' : ℤ, a' * u₁.1 + b' * u₁.2 = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mpr h₁
  have hm2 : (m₂ : ℤ) = (m₁ : ℤ) * (a * u₁.1 + b * u₁.2) := by
    calc (m₂ : ℤ) = (m₂ : ℤ) * (a * u₂.1 + b * u₂.2) := by rw [hab, mul_one]
      _ = (m₂ : ℤ) * (a * u₂.1) + (m₂ : ℤ) * (b * u₂.2) := by rw [mul_add]
      _ = a * ((m₂ : ℤ) * u₂.1) + b * ((m₂ : ℤ) * u₂.2) := by ring
      _ = a * ((m₁ : ℤ) * u₁.1) + b * ((m₁ : ℤ) * u₁.2) := by rw [hx', hy']
      _ = (m₁ : ℤ) * (a * u₁.1 + b * u₁.2) := by ring
  have hm1 : (m₁ : ℤ) = (m₂ : ℤ) * (a' * u₂.1 + b' * u₂.2) := by
    calc (m₁ : ℤ) = (m₁ : ℤ) * (a' * u₁.1 + b' * u₁.2) := by rw [hab', mul_one]
      _ = (m₁ : ℤ) * (a' * u₁.1) + (m₁ : ℤ) * (b' * u₁.2) := by rw [mul_add]
      _ = a' * ((m₁ : ℤ) * u₁.1) + b' * ((m₁ : ℤ) * u₁.2) := by ring
      _ = a' * ((m₂ : ℤ) * u₂.1) + b' * ((m₂ : ℤ) * u₂.2) := by rw [← hx', ← hy']
      _ = (m₂ : ℤ) * (a' * u₂.1 + b' * u₂.2) := by ring
  have hd₁ : m₁ ∣ m₂ := Int.ofNat_dvd.mp ⟨_, hm2⟩
  have hd₂ : m₂ ∣ m₁ := Int.ofNat_dvd.mp ⟨_, hm1⟩
  have hm12 : m₁ = m₂ := Nat.dvd_antisymm hd₁ hd₂
  subst hm12
  refine ⟨rfl, ?_⟩
  have hu1 : u₁.1 = u₂.1 := mul_left_cancel₀ hm1z hx
  have hu2 : u₁.2 = u₂.2 := mul_left_cancel₀ hm1z hy
  exact Prod.ext hu1 hu2

/-- **Step 1 of Theorem 13.1**: every point of the chamber is a unique integer multiple
`m·u`, `m ≥ 1`, of a primitive pair `u`. -/
theorem exists_unique_ray {v : ℤ × ℤ} (hv : Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), 1 ≤ w.1 ∧ Primitive w.2 ∧
      v = ((w.1 : ℤ) * w.2.1, (w.1 : ℤ) * w.2.2) := by
  obtain ⟨m, u, hm, hprim, hvu⟩ := ray_exists v (ne_zero_of_chamber hv)
  refine ⟨(m, u), ⟨hm, hprim, hvu⟩, ?_⟩
  rintro ⟨m', u'⟩ ⟨hm', hprim', hvu'⟩
  have hEq : ((m : ℤ) * u.1, (m : ℤ) * u.2) = ((m' : ℤ) * u'.1, (m' : ℤ) * u'.2) := by
    rw [← hvu, hvu']
  obtain ⟨hmm, huu⟩ := ray_unique hm hm' hprim hprim' hEq
  subst hmm
  rw [huu]

/-- **Step 1 of Theorem 13.1**, in the brief's literal form `v = m • u`: every chamber
point is a unique integer multiple `m • u`, `m ≥ 1`, of a primitive pair `u`. -/
theorem exists_unique_ray_smul {v : ℤ × ℤ} (hv : Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), 1 ≤ w.1 ∧ Primitive w.2 ∧ v = (w.1 : ℤ) • w.2 := by
  obtain ⟨⟨m, u⟩, ⟨hm, hprim, hvu⟩, huniq⟩ := exists_unique_ray hv
  refine ⟨(m, u), ⟨hm, hprim, ?_⟩, ?_⟩
  · rw [hvu]; rfl
  · rintro ⟨m', u'⟩ ⟨hm', hprim', hvu'⟩
    refine huniq (m', u') ⟨hm', hprim', ?_⟩
    rw [hvu']; rfl

/-- A positive multiple of a chamber point is again in the chamber. -/
theorem ray_multiple_chamber {u : ℤ × ℤ} (hu : Chamber u) {m : ℕ} (hm : 1 ≤ m) :
    Chamber ((m : ℤ) * u.1, (m : ℤ) * u.2) := by
  obtain ⟨hq, hp⟩ := hu
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · show (1 : ℤ) ≤ (m : ℤ) * u.2
    nlinarith
  · show φ * ((((m : ℤ) * u.2 : ℤ)) : ℝ) < ((((m : ℤ) * u.1 : ℤ)) : ℝ)
    push_cast
    calc φ * ((m : ℝ) * (u.2 : ℝ)) = (m : ℝ) * (φ * (u.2 : ℝ)) := by ring
      _ < (m : ℝ) * (u.1 : ℝ) := mul_lt_mul_of_pos_left hp hmR

/-- Conversely a positive multiple lies in the chamber only if the point does. -/
theorem chamber_of_ray_chamber {u : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (h : Chamber ((m : ℤ) * u.1, (m : ℤ) * u.2)) : Chamber u := by
  obtain ⟨hq, hp⟩ := h
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq' : (1 : ℤ) ≤ u.2 := by
    have h2 : (1 : ℤ) ≤ (m : ℤ) * u.2 := hq
    nlinarith
  refine ⟨hq', ?_⟩
  have hp' : (m : ℝ) * (φ * (u.2 : ℝ)) < (m : ℝ) * (u.1 : ℝ) := by
    have h2 := hp
    push_cast at h2
    calc (m : ℝ) * (φ * (u.2 : ℝ)) = φ * ((m : ℝ) * (u.2 : ℝ)) := by ring
      _ < (m : ℝ) * (u.1 : ℝ) := h2
  exact (mul_lt_mul_iff_right₀ hmR).mp hp'

/-- The ray decomposition with the primitive direction constrained to the chamber: the
form used by the summation over rays. -/
theorem exists_unique_ray_chamber {v : ℤ × ℤ} (hv : Chamber v) :
    ∃! w : ℕ × {u : ℤ × ℤ // Primitive u ∧ Chamber u},
      1 ≤ w.1 ∧ v = ((w.1 : ℤ) * (w.2 : ℤ × ℤ).1, (w.1 : ℤ) * (w.2 : ℤ × ℤ).2) := by
  obtain ⟨⟨m, u⟩, ⟨hm, hprim, hvu⟩, huniq⟩ := exists_unique_ray hv
  have hu : Chamber u := by
    rw [hvu] at hv
    exact chamber_of_ray_chamber hm hv
  refine ⟨(m, ⟨u, hprim, hu⟩), ⟨hm, ?_⟩, ?_⟩
  · exact hvu
  · rintro ⟨m', ⟨u', hprim', hu'⟩⟩ ⟨hm', hvu'⟩
    have hEq : (m', u') = (m, u) := huniq (m', u') ⟨hm', hprim', hvu'⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact Prod.ext rfl (Subtype.ext rfl)

end Rays



section ZetaSix

open scoped Nat

/-- The multiplicity series `Σ m^{-6}` converges (`p`-series test). -/
theorem summable_zeta_six : Summable (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6) := by
  have h : Summable (fun m : ℕ => (((m : ℝ) ^ 6))⁻¹) :=
    (Real.summable_nat_pow_inv (p := 6)).mpr (by norm_num)
  exact h.congr (fun m => (inv_pow (m : ℝ) 6).symm)

/-- **Step 1 of Theorem 13.1**: the ray multiplicity `Σ_{m≥1} m^{-6} = ζ(6)`, from
Mathlib's `hasSum_zeta_nat` at `k = 3`, with `bernstein`'s number `B₆ = 1/42`. -/
theorem hasSum_zeta_six : HasSum (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6) (π ^ 6 / 945) := by
  have h := hasSum_zeta_nat (k := 3) (by norm_num)
  norm_num at h
  have hb : ((bernoulli 6 : ℚ) : ℝ) = 1 / 42 := by
    have h6 : bernoulli 6 = 1 / 42 := by decide +kernel
    rw [h6]; norm_num
  rw [hb] at h
  have h2 : ((32 : ℝ) * π ^ 6 * (1 / 42) / 720) = π ^ 6 / 945 := by norm_num; ring
  rw [h2] at h
  convert h using 2 with n
  exact inv_pow (n : ℝ) 6

theorem tsum_zeta_six : (∑' m : ℕ, ((m : ℝ))⁻¹ ^ 6) = π ^ 6 / 945 :=
  hasSum_zeta_six.tsum_eq

/-- The same sum over the positive integers `m ≥ 1` (the zero term does not count). -/
theorem tsum_zeta_six_pos :
    (∑' m : {m : ℕ // 1 ≤ m}, ((m : ℝ))⁻¹ ^ 6) = π ^ 6 / 945 := by
  have h := tsum_subtype_eq_of_support_subset (f := fun n : ℕ => ((n : ℝ))⁻¹ ^ 6)
    (s := {m : ℕ | 1 ≤ m}) (by
      intro m hm
      rw [Function.mem_support] at hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact absurd (by rw [h0]; simp) hm
      · exact hpos)
  exact h.trans tsum_zeta_six

theorem hasSum_zeta_six_pos :
    HasSum (fun m : {m : ℕ // 1 ≤ m} => ((m : ℝ))⁻¹ ^ 6) (π ^ 6 / 945) := by
  rw [← tsum_zeta_six_pos]
  exact (summable_zeta_six.subtype ({m : ℕ | 1 ≤ m})).hasSum

end ZetaSix


section RayDecomposition

open scoped Nat

/-- A finite family of summable families is summable, with the sum of the sums: the
`m`-sum of `Σ_{u∈S}`. -/
theorem Finset.hasSum_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun n : ℕ => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have ha' := h a (Finset.mem_insert_self a s)
      have hfun : (fun n : ℕ => ∑ i ∈ insert a s, f i n)
          = (fun n : ℕ => f a n + ∑ i ∈ s, f i n) := by
        funext n
        rw [Finset.sum_insert ha]
      rw [hfun, Finset.sum_insert ha]
      exact ha'.add ih'

/-- **Step 1 of Theorem 13.1, the per-ray sum**: along the ray through `u`, the weight
`Q^{-3}` scales by `m^{-6}` and the rapidity is invariant, so the sum over the dilates
of the weight is `ζ(6)` times the weight of `u` — with the rapidity window `< T`
independent of `m`. -/
theorem hasSum_ray (u : ℤ × ℤ) (T : ℝ) :
    HasSum (fun m : ℕ => if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      (if eta u < T then (π ^ 6 / 945) * (Q u)⁻¹ ^ 3 else 0) := by
  have hterm : ∀ m : ℕ, (if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      = ((m : ℝ))⁻¹ ^ 6 * (if eta u < T then (Q u)⁻¹ ^ 3 else 0) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Int.cast_zero, zero_mul, Q]
      by_cases h : eta (0, 0) < T <;> simp [h]
    · have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hpos
      rw [eta_smul (m : ℤ) hm u, Q_smul_inv_cube (m : ℤ) hm u]
      by_cases h : eta u < T <;> simp [h]
  rw [show (fun m : ℕ => if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      = (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6 * (if eta u < T then (Q u)⁻¹ ^ 3 else 0))
      from funext hterm]
  by_cases h : eta u < T
  · simp only [h, if_true]
    exact hasSum_zeta_six.mul_right ((Q u)⁻¹ ^ 3)
  · simp only [h, if_false, mul_zero]
    exact hasSum_zero

/-- **Step 1 of Theorem 13.1, the ray decomposition** for a finite set of rays: summing
the weight over the dilates `m • u` (`u ∈ S`) of a finite ray set costs the factor
`ζ(6) = Σ_m m^{-6}`.  The rapidity window `< T` is unaffected by the dilation.
(Here `m` runs over `ℕ`; the term `m = 0` is `0`, and
`hasSum_ray_decomposition_pos` below is the form summed over `m ≥ 1` only.) -/
theorem hasSum_ray_decomposition (S : Finset (ℤ × ℤ)) (T : ℝ) :
    HasSum (fun m : ℕ => ∑ u ∈ S, (if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0))
      ((π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0)) := by
  have h := Finset.hasSum_sum S (f := fun u m => if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
        then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0)
      (g := fun u => if eta u < T then (π ^ 6 / 945) * (Q u)⁻¹ ^ 3 else 0)
      (fun u _ => hasSum_ray u T)
  have hsum : (∑ u ∈ S, (if eta u < T then (π ^ 6 / 945) * (Q u)⁻¹ ^ 3 else 0))
      = (π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hη : eta u < T <;> simp [hη]
  rwa [hsum] at h

/-- The map from rays and multiplicities to the cone points is injective on primitive
rays: distinct `(u, m)` give distinct points. -/
theorem ray_points_injective {S : Finset (ℤ × ℤ)} (hS : ∀ u ∈ S, Primitive u)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {u₁ u₂ : ℤ × ℤ}
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (h : ((m₁ : ℤ) * u₁.1, (m₁ : ℤ) * u₁.2) = ((m₂ : ℤ) * u₂.1, (m₂ : ℤ) * u₂.2)) :
    m₁ = m₂ ∧ u₁ = u₂ :=
  ray_unique hm₁ hm₂ (hS u₁ hu₁) (hS u₂ hu₂) h

/-! ### The axis `n₀ = 0`, which carries `ζ(6)` -/

/-- The weight on the axis: `Q(m,0) = m²`. -/
theorem Q_axis (m : ℤ) : Q (m, 0) = (m : ℝ) ^ 2 := by
  simp [Q]

/-- Hence the axis weight is exactly `m^{-6}`. -/
theorem axis_weight (m : ℤ) : (Q (m, 0))⁻¹ ^ 3 = ((m : ℝ))⁻¹ ^ 6 := by
  rw [Q_axis, inv_pow, inv_pow, ← pow_mul]

/-- The axis carries rapidity `η = 0`. -/
theorem eta_axis {m : ℤ} (hm : m ≠ 0) : eta (m, 0) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hA : A (m, 0) = (m : ℝ) := by simp [A]
  have hX : X (m, 0) = (m : ℝ) := by simp [X]
  have hZ : Z (m, 0) = 1 := by rw [Z, hA, hX, div_self hmR]
  simp [eta, hZ]

/-- **Step 1 of Theorem 13.1, the axis**: the axis `n₀ = 0` contributes
`Σ_{m≥1} m^{-6} = ζ(6)`. -/
theorem hasSum_axis_zeta_six :
    HasSum (fun m : ℕ => (Q (((m : ℤ)), 0))⁻¹ ^ 3) (π ^ 6 / 945) := by
  have hterm : ∀ m : ℕ, (Q (((m : ℤ)), 0))⁻¹ ^ 3 = ((m : ℝ))⁻¹ ^ 6 := fun m => axis_weight _
  rw [show (fun m : ℕ => (Q (((m : ℤ)), 0))⁻¹ ^ 3) = (fun m : ℕ => ((m : ℝ))⁻¹ ^ 6)
    from funext hterm]
  exact hasSum_zeta_six

end RayDecomposition


section RayDecompositionPos

/-- The zero term of the ray sum vanishes, so the same decomposition holds summed over
the positive multiplicities `m ≥ 1` only, as in the paper. -/
theorem hasSum_ray_decomposition_pos (S : Finset (ℤ × ℤ)) (T : ℝ) :
    HasSum (fun m : {m : ℕ // 1 ≤ m} => ∑ u ∈ S, (if eta ((m.1 : ℤ) * u.1, (m.1 : ℤ) * u.2) < T
        then (Q ((m.1 : ℤ) * u.1, (m.1 : ℤ) * u.2))⁻¹ ^ 3 else 0))
      ((π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0)) := by
  set F : ℕ → ℝ := fun m => ∑ u ∈ S, (if eta ((m : ℤ) * u.1, (m : ℤ) * u.2) < T
      then (Q ((m : ℤ) * u.1, (m : ℤ) * u.2))⁻¹ ^ 3 else 0) with hF
  have hmain : HasSum F ((π ^ 6 / 945) * ∑ u ∈ S, (if eta u < T then (Q u)⁻¹ ^ 3 else 0)) := by
    rw [hF]
    exact hasSum_ray_decomposition S T
  have hsupp : Function.support F ⊆ {m : ℕ | 1 ≤ m} := by
    intro m hm
    rw [Function.mem_support] at hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exfalso
      apply hm
      rw [h0, hF]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      simp [Q]
    · exact hpos
  exact (hasSum_subtype_iff_of_support_subset (f := F) (s := {m : ℕ | 1 ≤ m}) hsupp).mpr hmain

end RayDecompositionPos

section WeightAndNorm

/-- The weight is the product of the two conjugates, `q(v) = A v * X v`. -/
theorem Q_eq_A_mul_X (v : ℤ × ℤ) : Q v = A v * X v := by
  simp only [Q, A, X]; ring

/-- The norm form factors through `X`: `N(p,q) = (p - φq)(p + q/φ)`, because
`φ - 1/φ = 1` (`φ² = φ + 1`). -/
theorem Nform_eq_X_mul (v : ℤ × ℤ) :
    ((Nform v : ℤ) : ℝ) = X v * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
  obtain ⟨p, q⟩ := v
  have hsq : φ ^ 2 = φ + 1 := phi_sq'
  have hφ : (φ : ℝ) ≠ 0 := phi_ne_zero
  simp only [Nform, X]
  push_cast
  have key : ((p : ℝ) ^ 2 - p * q - q ^ 2) * φ
      = ((p : ℝ) - φ * q) * ((p : ℝ) * φ + q) := by
    linear_combination ((p : ℝ) * q) * hsq
  field_simp at key ⊢
  linarith [key]

/-- On the chamber the second factor of the norm form is positive. -/
theorem Nform_factor_pos {v : ℤ × ℤ} (h : Chamber v) : 0 < (v.1 : ℝ) + (v.2 : ℝ) / φ := by
  have hX := X_pos_of_chamber h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have h1 := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have h2 : 0 < (v.2 : ℝ) / φ := div_pos hq phi_pos
  simp only [X] at hX
  nlinarith [hX, h2, hq, phi_pos]

/-- The norm form is positive on the chamber, as the paper's `N = x(p + q/φ)`. -/
theorem Nform_pos_of_chamber {v : ℤ × ℤ} (h : Chamber v) : 0 < ((Nform v : ℤ) : ℝ) := by
  rw [Nform_eq_X_mul]
  exact mul_pos (X_pos_of_chamber h) (Nform_factor_pos h)

/-- The multiplicative form of `Q/N = A/(p + q/φ)`, without division. -/
theorem Q_mul_factor_eq (v : ℤ × ℤ) :
    Q v * ((v.1 : ℝ) + (v.2 : ℝ) / φ) = A v * ((Nform v : ℤ) : ℝ) := by
  rw [Q_eq_A_mul_X, Nform_eq_X_mul]
  ring

/-- The weight dominates the norm form on the chamber: `N ≤ Q`, because `A ≥ p + q/φ`. -/
theorem Nform_le_Q_of_chamber {v : ℤ × ℤ} (h : Chamber v) : ((Nform v : ℤ) : ℝ) ≤ Q v := by
  have hN := Nform_pos_of_chamber h
  have hB := Nform_factor_pos h
  have hq : (0 : ℝ) < (v.2 : ℝ) := by
    have h1 := h.1
    exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hφ : 1 / φ ≤ φ := by
    rw [div_le_iff₀ phi_pos]
    nlinarith [phi_sq', phi_pos]
  have hAB : (v.1 : ℝ) + (v.2 : ℝ) / φ ≤ A v := by
    have h3 : (v.2 : ℝ) / φ ≤ (v.2 : ℝ) * φ := by
      calc (v.2 : ℝ) / φ = (v.2 : ℝ) * (1 / φ) := by ring
        _ ≤ (v.2 : ℝ) * φ := mul_le_mul_of_nonneg_left hφ (le_of_lt hq)
    simp only [A]
    linarith
  have key : ((Nform v : ℤ) : ℝ) * ((v.1 : ℝ) + (v.2 : ℝ) / φ)
      ≤ Q v * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
    have h5 : ((v.1 : ℝ) + (v.2 : ℝ) / φ) * ((Nform v : ℤ) : ℝ)
        ≤ A v * ((Nform v : ℤ) : ℝ) := mul_le_mul_of_nonneg_right hAB (le_of_lt hN)
    rw [Q_mul_factor_eq]
    calc ((Nform v : ℤ) : ℝ) * ((v.1 : ℝ) + (v.2 : ℝ) / φ)
        = ((v.1 : ℝ) + (v.2 : ℝ) / φ) * ((Nform v : ℤ) : ℝ) := by ring
      _ ≤ A v * ((Nform v : ℤ) : ℝ) := h5
  exact le_of_mul_le_mul_right key hB

/-- The weight is at most twice the norm form on the chamber, `Q ≤ 2N`. -/
theorem Q_le_two_mul_Nform_of_chamber {v : ℤ × ℤ} (h : Chamber v) :
    Q v ≤ 2 * ((Nform v : ℤ) : ℝ) := by
  have hN := Nform_pos_of_chamber h
  have hB := Nform_factor_pos h
  obtain ⟨hq, hp⟩ := h
  have hq0 : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < v.2)
  have hAB : A v ≤ 2 * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
    have h2 : 0 < (v.2 : ℝ) / φ := div_pos hq0 phi_pos
    simp only [A]
    nlinarith [hp]
  have key : Q v * ((v.1 : ℝ) + (v.2 : ℝ) / φ)
      ≤ (2 * ((Nform v : ℤ) : ℝ)) * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by
    rw [Q_mul_factor_eq]
    calc A v * ((Nform v : ℤ) : ℝ)
        ≤ (2 * ((v.1 : ℝ) + (v.2 : ℝ) / φ)) * ((Nform v : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_right hAB (le_of_lt hN)
      _ = (2 * ((Nform v : ℤ) : ℝ)) * ((v.1 : ℝ) + (v.2 : ℝ) / φ) := by ring
  exact le_of_mul_le_mul_right key hB

/-- **Summability transfer**: convergence of the rapidity-windowed primitive-ray norm
sum `Σ_{η(u)<T} N(u)^{-3}` is exactly what makes the windowed ray weight sum
`Σ_{η(u)<T} Q(u)^{-3}` of `Phi_eq_zeta_six_mul_raySum` converge, since `N ≤ Q ≤ 2N` on
the chamber. -/
theorem summable_ray_of_norm (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then ((Nform u.1 : ℤ) : ℝ)⁻¹ ^ 3 else 0)) :
    Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0) := by
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) h
  · split_ifs with hη
    · have hN := Nform_pos_of_chamber u.2.2
      have hQ : 0 < Q u.1 := lt_of_lt_of_le hN (Nform_le_Q_of_chamber u.2.2)
      exact pow_nonneg (le_of_lt (inv_pos.mpr hQ)) 3
    · exact le_rfl
  · split_ifs with hη
    · have hN := Nform_pos_of_chamber u.2.2
      have hQ : 0 < Q u.1 := lt_of_lt_of_le hN (Nform_le_Q_of_chamber u.2.2)
      have hNQ : ((Nform u.1 : ℤ) : ℝ) ≤ Q u.1 := Nform_le_Q_of_chamber u.2.2
      have h1 : (Q u.1)⁻¹ ≤ (((Nform u.1 : ℤ) : ℝ))⁻¹ := (inv_le_inv₀ hQ hN).mpr hNQ
      exact pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hQ)) h1 3
    · exact le_rfl

end WeightAndNorm


section InfiniteRayDecomposition

/-- The paper's one-cone chamber sum `Φ(T) = Σ_{v ∈ C, η(v) < T} q(v)^{-3}`: the sum
over the chamber points of weight `q^{-3}`, cut off at rapidity `T`. -/
noncomputable def Phi (T : ℝ) : ℝ :=
  ∑' v : {v : ℤ × ℤ // Chamber v}, (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0)

/-- The primitive-ray version of the same sum. -/
noncomputable def raySum (T : ℝ) : ℝ :=
  ∑' u : {u : ℤ × ℤ // Primitive u ∧ Chamber u},
    (if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)

/-- `(primitive ray, multiplicity) ↦ chamber point`. -/
noncomputable def rayMap (p : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) :
    {v : ℤ × ℤ // Chamber v} :=
  ⟨((p.2.1 : ℤ) * p.1.1.1, (p.2.1 : ℤ) * p.1.1.2), ray_multiple_chamber p.1.2.2 p.2.2⟩

theorem rayMap_injective : Function.Injective rayMap := by
  rintro ⟨⟨u₁, hprim₁, hch₁⟩, ⟨m₁, hm₁⟩⟩ ⟨⟨u₂, hprim₂, hch₂⟩, ⟨m₂, hm₂⟩⟩ h
  simp only [rayMap, Subtype.mk.injEq] at h
  obtain ⟨hm, hu⟩ := ray_unique hm₁ hm₂ hprim₁ hprim₂ h
  subst hm
  subst hu
  simp

theorem rayMap_surjective : Function.Surjective rayMap := by
  rintro ⟨v, hv⟩
  obtain ⟨⟨m, u⟩, ⟨hm, hprim, hvu⟩, -⟩ := exists_unique_ray hv
  have hch : Chamber u := by
    rw [hvu] at hv
    exact chamber_of_ray_chamber hm hv
  refine ⟨(⟨u, hprim, hch⟩, ⟨m, hm⟩), ?_⟩
  simp only [rayMap, Subtype.mk.injEq]
  exact hvu.symm

/-- **Step 1 of Theorem 13.1**: the chamber points are, bijectively, the positive
integer multiples of the primitive chamber points. -/
noncomputable def rayEquiv :
    ({u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) ≃ {v : ℤ × ℤ // Chamber v} :=
  Equiv.ofBijective rayMap ⟨rayMap_injective, rayMap_surjective⟩

@[simp] theorem rayEquiv_fst (p : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) :
    (rayEquiv p).1 = ((p.2.1 : ℤ) * p.1.1.1, (p.2.1 : ℤ) * p.1.1.2) := rfl

theorem summable_ray_indicator (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} => (Q u.1)⁻¹ ^ 3)) :
    Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0) := by
  refine Summable.of_norm_bounded h.norm (fun u => ?_)
  split_ifs with hη
  · exact le_rfl
  · simp

/-- The weight/rapidity bookkeeping along a ray, stated through the ray bijection: the
`(u, m)`-term of the product family is the weight of the dilated point. -/
theorem rayEquiv_weight (T : ℝ)
    (z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m}) :
    (if eta (rayEquiv z).1 < T then (Q (rayEquiv z).1)⁻¹ ^ 3 else 0)
      = (if eta z.1.1 < T then (Q z.1.1)⁻¹ ^ 3 else 0) * ((z.2.1 : ℝ))⁻¹ ^ 6 := by
  obtain ⟨⟨u, hprim, hch⟩, ⟨m, hm⟩⟩ := z
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  rw [rayEquiv_fst, eta_smul (m : ℤ) hmz u, Q_smul_inv_cube (m : ℤ) hmz u]
  by_cases hη : eta u < T
  · simp only [hη, if_true]
    push_cast
    ring
  · simp only [hη, if_false]
    ring

/-- Non-vacuity of the ray decomposition: if the windowed primitive-ray weight sum
converges, then so does the chamber sum `Φ(T)` — the ray decomposition transports
summability as well as the value. -/
theorem summable_Phi (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)) :
    Summable (fun v : {v : ℤ × ℤ // Chamber v} =>
      (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0)) := by
  have hfnorm : Summable (fun m : {m : ℕ // 1 ≤ m} => ‖((m : ℝ))⁻¹ ^ 6‖) :=
    (summable_zeta_six.subtype ({m : ℕ | 1 ≤ m})).norm
  have hprodsum : Summable (fun z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m} =>
      (if eta z.1.1 < T then (Q z.1.1)⁻¹ ^ 3 else 0) * ((z.2.1 : ℝ))⁻¹ ^ 6) :=
    summable_mul_of_summable_norm h.norm hfnorm
  have hcomp : Summable ((fun v : {v : ℤ × ℤ // Chamber v} =>
      (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0)) ∘ rayEquiv) :=
    hprodsum.congr (fun z => (rayEquiv_weight T z).symm)
  exact (Equiv.summable_iff rayEquiv).mp hcomp

/-- **Step 1 of Theorem 13.1, the ray decomposition of the chamber sum**: cutting the
chamber at rapidity `T` and summing `q^{-3}` costs the ray multiplicity
`ζ(6) = Σ_m m^{-6}`, because the rapidity is unchanged along a ray and the weight scales
by `m^{-6}`.  The hypothesis is the convergence of the primitive-ray sum (the fibre bound
of Step 4), which is what makes the decomposition of the infinite sum legitimate. -/
theorem Phi_eq_zeta_six_mul_raySum (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)) :
    Phi T = (π ^ 6 / 945) * raySum T := by
  have hgnorm : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      ‖if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0‖) := h.norm
  have hfnorm : Summable (fun m : {m : ℕ // 1 ≤ m} => ‖((m : ℝ))⁻¹ ^ 6‖) :=
    (summable_zeta_six.subtype ({m : ℕ | 1 ≤ m})).norm
  have hprod := tsum_mul_tsum_of_summable_norm (f := fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      (if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0)) (g := fun m : {m : ℕ // 1 ≤ m} => ((m : ℝ))⁻¹ ^ 6)
      hgnorm hfnorm
  have hstep : (∑' z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m},
      (if eta ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2) < T
        then (Q ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2))⁻¹ ^ 3 else 0)) = Phi T := by
    rw [Phi, ← Equiv.tsum_eq rayEquiv (fun v : {v : ℤ × ℤ // Chamber v} =>
      (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0))]
    refine tsum_congr (fun z => ?_)
    simp only [rayEquiv_fst]
    rfl
  have key : (∑' z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m},
      (if eta ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2) < T
        then (Q ((z.2.1 : ℤ) * z.1.1.1, (z.2.1 : ℤ) * z.1.1.2))⁻¹ ^ 3 else 0))
      = ∑' z : {u : ℤ × ℤ // Primitive u ∧ Chamber u} × {m : ℕ // 1 ≤ m},
        (if eta z.1.1 < T then (Q z.1.1)⁻¹ ^ 3 else 0) * ((z.2.1 : ℝ))⁻¹ ^ 6 := by
    refine tsum_congr (fun z => ?_)
    obtain ⟨⟨u, hprim, hch⟩, ⟨m, hm⟩⟩ := z
    have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    rw [eta_smul (m : ℤ) hmz u, Q_smul_inv_cube (m : ℤ) hmz u]
    by_cases hη : eta u < T
    · simp only [hη, if_true]
      push_cast
      ring
    · simp only [hη, if_false]
      ring
  -- the assembly: `Φ = (Σ_rays) · ζ(6)` and `ζ(6)` is the ray multiplicity `π^6/945`
  rw [← hstep, key, ← hprod, tsum_zeta_six_pos, raySum]
  ring


/-- **Step 1 of Theorem 13.1 with the norm-form hypothesis**: the same decomposition
with `Σ_u Q(u)^{-3}` replaced by the primitive-ray norm sum `Σ_u N(u)^{-3}`, which is the
convergence proved by the fibre bound (A1) and the comparison test (A2). -/
theorem Phi_eq_zeta_six_mul_raySum_of_norm (T : ℝ)
    (h : Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then ((Nform u.1 : ℤ) : ℝ)⁻¹ ^ 3 else 0)) :
    Phi T = (π ^ 6 / 945) * raySum T :=
  Phi_eq_zeta_six_mul_raySum T (summable_ray_of_norm T h)

end InfiniteRayDecomposition

end GoldenAmplitude

/-! ## Axiom audit -/

#print axioms GoldenAmplitude.exists_unique_ray_smul

#print axioms GoldenAmplitude.sq5
#print axioms GoldenAmplitude.sqrt5_pos
#print axioms GoldenAmplitude.sqrt5_eq
#print axioms GoldenAmplitude.sqrt5_ne_zero
#print axioms GoldenAmplitude.phi_pos
#print axioms GoldenAmplitude.phi_lt_two
#print axioms GoldenAmplitude.one_lt_phi
#print axioms GoldenAmplitude.phi_ne_zero
#print axioms GoldenAmplitude.phi_sq'
#print axioms GoldenAmplitude.invS5_eq
#print axioms GoldenAmplitude.invS5_pos
#print axioms GoldenAmplitude.X_pos_of_chamber
#print axioms GoldenAmplitude.A_pos_of_chamber
#print axioms GoldenAmplitude.one_lt_Z_of_chamber
#print axioms GoldenAmplitude.eta_pos_of_chamber
#print axioms GoldenAmplitude.primitive_iff_isCoprime
#print axioms GoldenAmplitude.primitive_one_zero
#print axioms GoldenAmplitude.eta_smul
#print axioms GoldenAmplitude.Q_smul
#print axioms GoldenAmplitude.Q_smul_inv_cube
#print axioms GoldenAmplitude.ne_zero_of_chamber
#print axioms GoldenAmplitude.ray_exists
#print axioms GoldenAmplitude.ray_unique
#print axioms GoldenAmplitude.exists_unique_ray
#print axioms GoldenAmplitude.ray_multiple_chamber
#print axioms GoldenAmplitude.chamber_of_ray_chamber
#print axioms GoldenAmplitude.exists_unique_ray_chamber
#print axioms GoldenAmplitude.summable_zeta_six
#print axioms GoldenAmplitude.hasSum_zeta_six
#print axioms GoldenAmplitude.tsum_zeta_six
#print axioms GoldenAmplitude.tsum_zeta_six_pos
#print axioms GoldenAmplitude.hasSum_zeta_six_pos
#print axioms GoldenAmplitude.Finset.hasSum_sum
#print axioms GoldenAmplitude.hasSum_ray
#print axioms GoldenAmplitude.hasSum_ray_decomposition
#print axioms GoldenAmplitude.ray_points_injective
#print axioms GoldenAmplitude.Q_axis
#print axioms GoldenAmplitude.axis_weight
#print axioms GoldenAmplitude.eta_axis
#print axioms GoldenAmplitude.hasSum_axis_zeta_six
#print axioms GoldenAmplitude.hasSum_ray_decomposition_pos
#print axioms GoldenAmplitude.Q_eq_A_mul_X
#print axioms GoldenAmplitude.Nform_eq_X_mul
#print axioms GoldenAmplitude.Nform_factor_pos
#print axioms GoldenAmplitude.Nform_pos_of_chamber
#print axioms GoldenAmplitude.Q_mul_factor_eq
#print axioms GoldenAmplitude.Nform_le_Q_of_chamber
#print axioms GoldenAmplitude.Q_le_two_mul_Nform_of_chamber
#print axioms GoldenAmplitude.summable_ray_of_norm
#print axioms GoldenAmplitude.rayMap_injective
#print axioms GoldenAmplitude.rayMap_surjective
#print axioms GoldenAmplitude.rayEquiv_fst
#print axioms GoldenAmplitude.rayEquiv_weight
#print axioms GoldenAmplitude.summable_Phi
#print axioms GoldenAmplitude.Phi_eq_zeta_six_mul_raySum
#print axioms GoldenAmplitude.Phi_eq_zeta_six_mul_raySum_of_norm

/-! ## Step 1 without a summability hypothesis (added on top of `ray_zeta.lean`) -/

namespace GoldenAmplitude

/-! ## Step 1 without a summability hypothesis -/

/-- The cone threshold `κ(T) = φ·(e^{2T}+1)/(e^{2T}-1)`: on the chamber, `η(v) < T` forces
`p > κ(T)·q`, and `T > 0` forces `κ(T) > φ`. -/
noncomputable def kappa (T : ℝ) : ℝ := φ * (Real.exp (2 * T) + 1) / (Real.exp (2 * T) - 1)

theorem phi_lt_kappa {T : ℝ} (hT : 0 < T) : φ < kappa T := by
  have hE : (1 : ℝ) < Real.exp (2 * T) := by
    rw [Real.one_lt_exp_iff]; linarith
  have hpos : (0 : ℝ) < Real.exp (2 * T) - 1 := by linarith
  have hone : (1 : ℝ) < (Real.exp (2 * T) + 1) / (Real.exp (2 * T) - 1) := by
    rw [lt_div_iff₀ hpos]; linarith
  calc φ = φ * 1 := (mul_one φ).symm
    _ < φ * ((Real.exp (2 * T) + 1) / (Real.exp (2 * T) - 1)) :=
        mul_lt_mul_of_pos_left hone phi_pos
    _ = kappa T := by rw [kappa, mul_div_assoc]

/-- The rapidity cutoff implies the cone bound. -/
theorem kappa_mul_lt_of_eta_lt {v : ℤ × ℤ} (hch : Chamber v) {T : ℝ} (hT : 0 < T)
    (hη : eta v < T) : kappa T * (v.2 : ℝ) < (v.1 : ℝ) := by
  have hX : 0 < X v := X_pos_of_chamber hch
  have hZpos : 0 < Z v := lt_trans zero_lt_one (one_lt_Z_of_chamber hch)
  have hlog : Real.log (Z v) < 2 * T := by
    have h := hη; rw [eta] at h; linarith
  have hZlt : Z v < Real.exp (2 * T) := by
    calc Z v = Real.exp (Real.log (Z v)) := (Real.exp_log hZpos).symm
      _ < Real.exp (2 * T) := Real.exp_lt_exp.mpr hlog
  have hAX : A v < Real.exp (2 * T) * X v := by
    have h := hZlt
    rw [Z, div_lt_iff₀ hX] at h
    exact h
  have hEpos : (0 : ℝ) < Real.exp (2 * T) - 1 := by
    have hE : (1 : ℝ) < Real.exp (2 * T) := by rw [Real.one_lt_exp_iff]; linarith
    linarith
  simp only [A, X] at hAX
  rw [kappa, div_mul_eq_mul_div, div_lt_iff₀ hEpos]
  nlinarith

/-- On the cone `p > k·q` with `k > φ`, the weight dominates both coordinates. -/
theorem Q_ge_of_kappa {v : ℤ × ℤ} (hch : Chamber v) {k : ℝ} (hk : φ < k)
    (hp : k * (v.2 : ℝ) < (v.1 : ℝ)) :
    ((k ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2) / k ^ 2 ≤ Q v ∧
      (k ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2 ≤ Q v := by
  have hkpos : 0 < k := lt_trans phi_pos hk
  have hq : 0 < (v.2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hch.1
    linarith
  have hqk : (v.2 : ℝ) * k < (v.1 : ℝ) := by simpa [mul_comm] using hp
  have hsq : (v.2 : ℝ) ^ 2 * k ^ 2 ≤ (v.1 : ℝ) ^ 2 := by
    have h0 : 0 ≤ (v.2 : ℝ) * k := le_of_lt (mul_pos hq hkpos)
    have h1 := pow_lt_pow_left₀ hqk h0 (by norm_num : (2 : ℕ) ≠ 0)
    have h2 : ((v.2 : ℝ) * k) ^ 2 = (v.2 : ℝ) ^ 2 * k ^ 2 := by ring
    linarith
  have hmul : φ ^ 2 * ((v.2 : ℝ) ^ 2 * k ^ 2) ≤ φ ^ 2 * (v.1 : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  constructor
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < k ^ 2)]
    simp only [Q]
    nlinarith
  · simp only [Q]
    nlinarith

/-- **The chamber sum converges at every rapidity**, with no hypothesis. -/
theorem summable_chamber_window (T : ℝ) :
    Summable (fun v : {v : ℤ × ℤ // Chamber v} =>
      if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0) := by
  by_cases hT : T ≤ 0
  · have hzero : ∀ v : {v : ℤ × ℤ // Chamber v},
        (if eta v.1 < T then (Q v.1)⁻¹ ^ 3 else 0) = 0 := by
      intro v
      rw [if_neg]
      have h := eta_pos_of_chamber v.2
      linarith
    simp only [hzero]
    exact summable_zero
  · have hTpos : 0 < T := not_le.mp hT
    have hk : φ < kappa T := phi_lt_kappa hTpos
    have hkpos : 0 < kappa T := lt_trans phi_pos hk
    have h1k : 0 < kappa T - φ := by linarith
    have h2k : 0 < kappa T + φ := by linarith [phi_pos]
    have hc' : 0 < (kappa T) ^ 2 - φ ^ 2 := by nlinarith [mul_pos h1k h2k]
    have hbase : Summable (fun n : ℤ => ((n : ℝ) ^ 2)⁻¹) := by
      have h := (Real.summable_one_div_int_add_rpow 0 2).mpr (by norm_num : (1 : ℝ) < 2)
      simpa [one_div, sq_abs] using h
    have hprod : Summable (fun z : ℤ × ℤ => ((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) :=
      Summable.mul_of_nonneg hbase hbase (fun _ => by positivity) (fun _ => by positivity)
    have hmajor : Summable (fun z : ℤ × ℤ =>
        (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹)) :=
      Summable.mul_left _ hprod
    have hmajor' := hmajor.subtype (fun v : ℤ × ℤ => Chamber v)
    have hmajor_nonneg : ∀ z : ℤ × ℤ,
        0 ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) := by
      intro z
      have hK : (0 : ℝ) ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ :=
        le_of_lt (inv_pos.mpr (div_pos (pow_pos hc' 2) (by positivity)))
      have h2 : (0 : ℝ) ≤ ((z.1 : ℝ) ^ 2)⁻¹ := by positivity
      have h3 : (0 : ℝ) ≤ ((z.2 : ℝ) ^ 2)⁻¹ := by positivity
      exact mul_nonneg hK (mul_nonneg h2 h3)
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hmajor'
    · split_ifs with hη
      · have hQpos : 0 < Q v.1 :=
          lt_of_lt_of_le (Nform_pos_of_chamber v.2) (Nform_le_Q_of_chamber v.2)
        positivity
      · exact le_refl (0 : ℝ)
    · split_ifs with hη
      · set c : ℝ := (kappa T) ^ 2 - φ ^ 2 with hcdef
        have hc : 0 < c := hc'
        obtain ⟨hpa, hqa⟩ := Q_ge_of_kappa v.2 hk (kappa_mul_lt_of_eta_lt v.2 hTpos hη)
        have hQpos : 0 < Q v.1 :=
          lt_of_lt_of_le (Nform_pos_of_chamber v.2) (Nform_le_Q_of_chamber v.2)
        have hq0 : 0 < (v.1.2 : ℝ) := by
          have hq1 : (1 : ℝ) ≤ (v.1.2 : ℝ) := by exact_mod_cast v.2.1
          linarith
        have hp0 : 0 < (v.1.1 : ℝ) := by
          have hp := kappa_mul_lt_of_eta_lt v.2 hTpos hη
          nlinarith
        have hN1 : (1 : ℝ) ≤ ((Nform v.1 : ℤ) : ℝ) := by
          have h0 : (0 : ℤ) < Nform v.1 := by exact_mod_cast Nform_pos_of_chamber v.2
          have h1 : (1 : ℤ) ≤ Nform v.1 := by omega
          exact_mod_cast h1
        have hQge1 : (1 : ℝ) ≤ Q v.1 := le_trans hN1 (Nform_le_Q_of_chamber v.2)
        have hAB : (c * (v.1.1 : ℝ) ^ 2 / (kappa T) ^ 2) * (c * (v.1.2 : ℝ) ^ 2) ≤
            (Q v.1) ^ 3 := by
          have h1 : (c * (v.1.1 : ℝ) ^ 2 / (kappa T) ^ 2) * (c * (v.1.2 : ℝ) ^ 2) ≤
              Q v.1 * Q v.1 :=
            mul_le_mul hpa hqa (by positivity) (le_of_lt hQpos)
          nlinarith [h1, hQge1, hQpos]
        have hEq : (c * (v.1.1 : ℝ) ^ 2 / (kappa T) ^ 2) * (c * (v.1.2 : ℝ) ^ 2)
            = (c ^ 2 / (kappa T) ^ 2) * ((v.1.1 : ℝ) ^ 2 * (v.1.2 : ℝ) ^ 2) := by
          field_simp
        have hinv : (Q v.1)⁻¹ ^ 3 ≤
            ((c ^ 2 / (kappa T) ^ 2) * ((v.1.1 : ℝ) ^ 2 * (v.1.2 : ℝ) ^ 2))⁻¹ := by
          rw [inv_pow]
          refine (inv_le_inv₀ (pow_pos hQpos 3) (by positivity)).mpr ?_
          rw [← hEq]
          exact hAB
        have hcomp : ((fun z : ℤ × ℤ => (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
            (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹)) ∘ Subtype.val) v
            = (c ^ 2 / (kappa T) ^ 2)⁻¹ * (((v.1.1 : ℝ) ^ 2)⁻¹ * ((v.1.2 : ℝ) ^ 2)⁻¹) := by
          simp only [Function.comp_apply, hcdef]
        rw [hcomp]
        exact le_trans hinv (le_of_eq (by rw [mul_inv, mul_inv]))
      · simpa only [Function.comp_apply] using hmajor_nonneg v.1

/-- **The primitive-ray window sum converges at every rapidity.** -/
theorem summable_ray_window (T : ℝ) :
    Summable (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
      if eta u.1 < T then (Q u.1)⁻¹ ^ 3 else 0) := by
  have hch := summable_chamber_window T
  have hinj : Function.Injective
      (fun u : {u : ℤ × ℤ // Primitive u ∧ Chamber u} =>
        (⟨u.1, u.2.2⟩ : {v : ℤ × ℤ // Chamber v})) := by
    intro a b h
    have h1 : a.1 = b.1 := congrArg (fun x : {v : ℤ × ℤ // Chamber v} => x.1) h
    exact Subtype.ext h1
  have hcomp := hch.comp_injective hinj
  simpa [Function.comp_def] using hcomp

/-- **Step 1 of Theorem 13.1, unconditional**. -/
theorem Phi_eq_zeta_six_mul_raySum_unconditional (T : ℝ) :
    Phi T = (π ^ 6 / 945) * raySum T :=
  Phi_eq_zeta_six_mul_raySum T (summable_ray_window T)

#print axioms GoldenAmplitude.phi_lt_kappa
#print axioms GoldenAmplitude.kappa_mul_lt_of_eta_lt
#print axioms GoldenAmplitude.Q_ge_of_kappa
#print axioms GoldenAmplitude.summable_chamber_window
#print axioms GoldenAmplitude.summable_ray_window
#print axioms GoldenAmplitude.Phi_eq_zeta_six_mul_raySum_unconditional

end GoldenAmplitude


/-! ## The other half of Step 1: both signs of `n₀` and the mirror factor `2`

`ray_zeta.lean` proves the decomposition for the one-cone sum.  The paper's Step 1 finishes
with `S(k) = ζ(6) + 2Φ(artanh(φ/k))`, the `2` counting the two signs of `n₀` and the `ζ(6)`
the axis `n₀ = 0`.  Below: the mirror `(p,q) ↦ (p,-q)` preserves `Q` and negates `η`, and
`summable_indicator_chamber` sums over the whole lattice, so the both-signs window sum
(axis excluded, where the axis is the already formalised `hasSum_axis_zeta_six`) is exactly
`2Φ(T)`.
-/

namespace GoldenAmplitude

section BothSigns

open Classical

/-! ## The mirror of the chamber and the both-signs sum -/

/-- Negating `n₀` (the second coordinate). -/
def mirror (v : ℤ × ℤ) : ℤ × ℤ := (v.1, -v.2)

theorem mirror_mirror (v : ℤ × ℤ) : mirror (mirror v) = v := by
  simp [mirror]

/-- The weight is even in `n₀`. -/
theorem Q_mirror (v : ℤ × ℤ) : Q (mirror v) = Q v := by
  simp only [Q, mirror, Int.cast_neg]
  ring

/-- The rapidity changes sign under the mirror. -/
theorem eta_mirror_of_chamber {v : ℤ × ℤ} (h : Chamber v) : eta (mirror v) = -eta v := by
  have hA' : A (mirror v) = X v := by
    simp only [A, X, mirror, Int.cast_neg]; ring
  have hX' : X (mirror v) = A v := by
    simp only [X, A, mirror, Int.cast_neg]; ring
  have hratio : X v / A v = (A v / X v)⁻¹ := (inv_div (A v) (X v)).symm
  simp only [eta, Z, hA', hX']
  rw [hratio, Real.log_inv]
  ring

/-- The mirror of a chamber point is not a chamber point. -/
theorem not_chamber_mirror {v : ℤ × ℤ} (h : Chamber v) : ¬ Chamber (mirror v) := by
  obtain ⟨hq, -⟩ := h
  simp only [Chamber, mirror]
  rintro ⟨h1, -⟩
  omega

/-! ### The per-point bound used to sum over the whole lattice -/

theorem Q_inv_cube_le_majorant {v : ℤ × ℤ} {T : ℝ} (hT : 0 < T) (hch : Chamber v)
    (hη : eta v < T) :
    (Q v)⁻¹ ^ 3 ≤
      (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
        (((v.1 : ℝ) ^ 2)⁻¹ * ((v.2 : ℝ) ^ 2)⁻¹) := by
  have hk : φ < kappa T := phi_lt_kappa hT
  have hkpos : 0 < kappa T := lt_trans phi_pos hk
  have hc : 0 < (kappa T) ^ 2 - φ ^ 2 := by
    have h1 : 0 < kappa T - φ := by linarith
    have h2 : 0 < kappa T + φ := by linarith [phi_pos]
    nlinarith [mul_pos h1 h2]
  obtain ⟨hpa, hqa⟩ := Q_ge_of_kappa hch hk (kappa_mul_lt_of_eta_lt hch hT hη)
  have hQpos : 0 < Q v := lt_of_lt_of_le (Nform_pos_of_chamber hch) (Nform_le_Q_of_chamber hch)
  have hN1 : (1 : ℝ) ≤ ((Nform v : ℤ) : ℝ) := by
    have h0 : (0 : ℤ) < Nform v := by exact_mod_cast Nform_pos_of_chamber hch
    have h1 : (1 : ℤ) ≤ Nform v := by omega
    exact_mod_cast h1
  have hQge1 : (1 : ℝ) ≤ Q v := le_trans hN1 (Nform_le_Q_of_chamber hch)
  have hq0 : 0 < (v.2 : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hch.1
    linarith
  have hp0 : 0 < (v.1 : ℝ) := by
    have hp := kappa_mul_lt_of_eta_lt hch hT hη
    nlinarith
  have hAB : ((kappa T) ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2 / (kappa T) ^ 2 *
      (((kappa T) ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2) ≤ (Q v) ^ 3 := by
    have h1 : ((kappa T) ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2 / (kappa T) ^ 2 *
        (((kappa T) ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2) ≤ Q v * Q v :=
      mul_le_mul hpa hqa (by positivity) (le_of_lt hQpos)
    nlinarith [h1, hQge1, hQpos]
  have hEq : ((kappa T) ^ 2 - φ ^ 2) * (v.1 : ℝ) ^ 2 / (kappa T) ^ 2 *
      (((kappa T) ^ 2 - φ ^ 2) * (v.2 : ℝ) ^ 2)
      = (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2) *
        ((v.1 : ℝ) ^ 2 * (v.2 : ℝ) ^ 2) := by
    field_simp
  have hinv : (Q v)⁻¹ ^ 3 ≤
      ((((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2) *
        ((v.1 : ℝ) ^ 2 * (v.2 : ℝ) ^ 2))⁻¹ := by
    rw [inv_pow]
    refine (inv_le_inv₀ (pow_pos hQpos 3) (by positivity)).mpr ?_
    rw [← hEq]
    exact hAB
  refine le_trans hinv (le_of_eq ?_)
  rw [mul_inv, mul_inv]

/-! ### Summability of the chamber indicator over the whole lattice -/

theorem summable_indicator_chamber (T : ℝ) :
    Summable (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
  by_cases hT : T ≤ 0
  · have hzero : ∀ v : ℤ × ℤ,
        (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) = 0 := by
      intro v
      rw [if_neg]
      rintro ⟨hch, hη⟩
      have := eta_pos_of_chamber hch
      linarith
    simp only [hzero]
    exact summable_zero
  · have hTpos : 0 < T := not_le.mp hT
    have hk : φ < kappa T := phi_lt_kappa hTpos
    have hkpos : 0 < kappa T := lt_trans phi_pos hk
    have hc : 0 < (kappa T) ^ 2 - φ ^ 2 := by
      have h1 : 0 < kappa T - φ := by linarith
      have h2 : 0 < kappa T + φ := by linarith [phi_pos]
      nlinarith [mul_pos h1 h2]
    have hbase : Summable (fun n : ℤ => ((n : ℝ) ^ 2)⁻¹) := by
      have h := (Real.summable_one_div_int_add_rpow 0 2).mpr (by norm_num : (1 : ℝ) < 2)
      simpa [one_div, sq_abs] using h
    have hprod : Summable (fun z : ℤ × ℤ => ((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) :=
      Summable.mul_of_nonneg hbase hbase (fun _ => by positivity) (fun _ => by positivity)
    have hmajor : Summable (fun z : ℤ × ℤ =>
        (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹)) :=
      Summable.mul_left _ hprod
    have hmajor_nonneg : ∀ z : ℤ × ℤ,
        (0 : ℝ) ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ *
          (((z.1 : ℝ) ^ 2)⁻¹ * ((z.2 : ℝ) ^ 2)⁻¹) := by
      intro z
      have hK : (0 : ℝ) ≤ (((kappa T) ^ 2 - φ ^ 2) ^ 2 / (kappa T) ^ 2)⁻¹ :=
        le_of_lt (inv_pos.mpr (div_pos (pow_pos hc 2) (pow_pos hkpos 2)))
      have h2 : (0 : ℝ) ≤ ((z.1 : ℝ) ^ 2)⁻¹ := by positivity
      have h3 : (0 : ℝ) ≤ ((z.2 : ℝ) ^ 2)⁻¹ := by positivity
      exact mul_nonneg hK (mul_nonneg h2 h3)
    classical
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hmajor
    · split_ifs with h
      · have hQpos : 0 < Q v :=
          lt_of_lt_of_le (Nform_pos_of_chamber h.1) (Nform_le_Q_of_chamber h.1)
        positivity
      · exact le_refl (0 : ℝ)
    · split_ifs with h
      · exact Q_inv_cube_le_majorant hTpos h.1 h.2
      · exact hmajor_nonneg v

/-! ### The both-signs window sum -/

/-- The chamber with **both signs** of `n₀` (axis excluded), cut at `|η| < T`. -/
noncomputable def PhiTwo (T : ℝ) : ℝ :=
  ∑' v : {v : ℤ × ℤ // φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0},
    if |eta v.1| < T then (Q v.1)⁻¹ ^ 3 else 0

/-- **The factor 2 of Step 1**: the both-signs window sum over the chamber minus its axis is
twice the one-cone sum, because the mirror `(p,q) ↦ (p,-q)` preserves `Q` and negates `η`. -/
theorem PhiTwo_eq_two_mul_Phi (T : ℝ) (hT : 0 < T) : PhiTwo T = 2 * Phi T := by
  classical
  have hGsum : Summable (fun v : ℤ × ℤ =>
      if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := summable_indicator_chamber T
  have hGH : (fun v : ℤ × ℤ => if Chamber (mirror v) ∧ eta (mirror v) < T
      then (Q v)⁻¹ ^ 3 else 0)
      = (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) ∘ mirror := by
    funext v
    simp only [Function.comp, Q_mirror, mirror_mirror]
  have hHsum : Summable (fun v : ℤ × ℤ =>
      if Chamber (mirror v) ∧ eta (mirror v) < T then (Q v)⁻¹ ^ 3 else 0) := by
    rw [hGH]
    exact hGsum.comp_injective (fun a b h => by
      have h1 : mirror (mirror a) = mirror (mirror b) := congrArg mirror h
      rwa [mirror_mirror, mirror_mirror] at h1)
  -- the pointwise identity
  have hFG : ∀ v : ℤ × ℤ,
      (if φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 ∧ |eta v| < T then (Q v)⁻¹ ^ 3 else 0)
        = (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)
          + (if Chamber (mirror v) ∧ eta (mirror v) < T then (Q v)⁻¹ ^ 3 else 0) := by
    intro v
    obtain ⟨p, q⟩ := v
    by_cases hq : 1 ≤ q
    · -- `q ≥ 1`: the point lies in the chamber iff `φq < p`
      have hqpos : (0 : ℤ) < q := by omega
      have hqne : (q : ℤ) ≠ 0 := by omega
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
      have habs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hqR
      have hmir : ¬ Chamber (mirror (p, q)) := by
        simp only [Chamber, mirror]
        rintro ⟨h1, -⟩
        omega
      have hH0 : (if Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < T
          then (Q (p, q))⁻¹ ^ 3 else 0) = 0 := if_neg (fun h => hmir h.1)
      by_cases hpq : φ * (q : ℝ) < (p : ℝ)
      · have hch : Chamber (p, q) := ⟨hq, hpq⟩
        have hpos : 0 < eta (p, q) := eta_pos_of_chamber hch
        have hF : (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T)
            ↔ |eta (p, q)| < T := by
          rw [habs]
          exact ⟨fun h => h.2.2, fun h => ⟨hpq, hqne, h⟩⟩
        have hG : (Chamber (p, q) ∧ eta (p, q) < T) ↔ eta (p, q) < T :=
          ⟨fun h => h.2, fun h => ⟨hch, h⟩⟩
        have hE : |eta (p, q)| < T ↔ eta (p, q) < T := by rw [abs_of_pos hpos]
        by_cases h : |eta (p, q)| < T
        · rw [if_pos ⟨by rw [habs]; exact hpq, hqne, h⟩, if_pos ⟨hch, hE.mp h⟩, hH0]
          ring
        · rw [if_neg (fun hh => h hh.2.2), if_neg (fun hh => h (hE.mpr hh.2)), hH0]
          ring
      · have hF : ¬ (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T) := by
          rintro ⟨h1, -, -⟩
          rw [habs] at h1
          exact hpq h1
        have hG : ¬ (Chamber (p, q) ∧ eta (p, q) < T) := fun h => hpq h.1.2
        rw [if_neg hF, if_neg hG, hH0]
        ring
    · -- `q ≤ 0`
      have hqle : q ≤ 0 := by omega
      have hnotch : ¬ Chamber (p, q) := by
        simp only [Chamber]
        rintro ⟨h1, -⟩
        omega
      have hG0 : (if Chamber (p, q) ∧ eta (p, q) < T then (Q (p, q))⁻¹ ^ 3 else 0) = 0 :=
        if_neg (fun h => hnotch h.1)
      rcases lt_or_eq_of_le hqle with hqneg | hq0
      · -- `q ≤ -1`: the mirror is the chamber point
        have hqneg' : (q : ℝ) < 0 := by exact_mod_cast hqneg
        have habs : |(q : ℝ)| = -(q : ℝ) := abs_of_neg hqneg'
        have hm1 : (1 : ℤ) ≤ -q := by omega
        by_cases hpq : φ * (-(q : ℝ)) < (p : ℝ)
        · have hchm : Chamber (mirror (p, q)) := by
            simp only [Chamber, mirror]
            exact ⟨by simpa using hm1, by simpa using hpq⟩
          have hηe : eta (mirror (p, q)) = -eta (p, q) := by
            have h2 := eta_mirror_of_chamber (v := mirror (p, q)) hchm
            rw [mirror_mirror] at h2
            linarith
          have hneg : eta (p, q) < 0 := by
            have hpos : 0 < eta (mirror (p, q)) := eta_pos_of_chamber hchm
            linarith [hηe]
          have hEta : |eta (p, q)| < T ↔ eta (mirror (p, q)) < T := by
            rw [abs_of_neg hneg, ← hηe]
          by_cases h : eta (mirror (p, q)) < T
          · rw [hG0, if_pos ⟨by rw [habs]; linarith, by omega, hEta.mpr h⟩,
              if_pos ⟨hchm, h⟩]
            ring
          · rw [hG0, if_neg (fun hh => h (hEta.mp hh.2.2)), if_neg (fun hh => h hh.2)]
            ring
        · have hF : ¬ (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T) := by
            rintro ⟨h1, -, -⟩
            rw [habs] at h1
            exact hpq (by linarith)
          have hH : ¬ (Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < T) :=
            fun h => hpq (by simpa [mirror] using h.1.2)
          rw [hG0, if_neg hF, if_neg hH]
          ring
      · -- `q = 0`: the axis, excluded on both sides
        have hq0R : (q : ℝ) = 0 := by exact_mod_cast hq0
        have hmir0 : mirror (p, q) = (p, q) := by simp [mirror, hq0]
        have hF : ¬ (φ * |(q : ℝ)| < (p : ℝ) ∧ (q : ℤ) ≠ 0 ∧ |eta (p, q)| < T) :=
          fun h => h.2.1 hq0
        have hH : ¬ (Chamber (mirror (p, q)) ∧ eta (mirror (p, q)) < T) := by
          rw [hmir0]
          exact fun h => hnotch h.1
        rw [hG0, if_neg hF, if_neg hH]
        ring
  -- the indicator form of `Phi`
  have hPhi : Phi T = ∑' v : ℤ × ℤ, (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
    have hind : (fun v : ℤ × ℤ => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)
        = {v : ℤ × ℤ | Chamber v}.indicator (fun v => if eta v < T then (Q v)⁻¹ ^ 3 else 0) := by
      funext v
      by_cases hc : Chamber v <;> by_cases hη : eta v < T <;>
        simp [Set.indicator_apply, hc, hη]
    rw [hind, ← tsum_subtype]
    rfl
  -- the indicator form of `PhiTwo`
  have hTwo : PhiTwo T = ∑' v : ℤ × ℤ,
      (if φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 ∧ |eta v| < T then (Q v)⁻¹ ^ 3 else 0) := by
    have hind : (fun v : ℤ × ℤ => if φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 ∧ |eta v| < T
        then (Q v)⁻¹ ^ 3 else 0)
        = {v : ℤ × ℤ | φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0}.indicator
            (fun v => if |eta v| < T then (Q v)⁻¹ ^ 3 else 0) := by
      funext v
      by_cases hc : φ * |(v.2 : ℝ)| < (v.1 : ℝ) ∧ v.2 ≠ 0 <;>
        by_cases hη : |eta v| < T <;> simp [Set.indicator_apply, hc, hη]
    rw [hind, ← tsum_subtype]
    rfl
  rw [hTwo, hPhi]
  simp only [hFG]
  rw [Summable.tsum_add hGsum hHsum]
  rw [show (∑' v : ℤ × ℤ, if Chamber (mirror v) ∧ eta (mirror v) < T then (Q v)⁻¹ ^ 3 else 0)
      = ∑' v : ℤ × ℤ, (if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0) from by
    have hbij : Function.Bijective mirror :=
      ⟨fun a b h => by
        have h1 : mirror (mirror a) = mirror (mirror b) := congrArg mirror h
        rwa [mirror_mirror, mirror_mirror] at h1,
      fun b => ⟨mirror b, mirror_mirror b⟩⟩
    rw [hGH]
    exact Equiv.tsum_eq (Equiv.ofBijective mirror hbij)
      (fun v => if Chamber v ∧ eta v < T then (Q v)⁻¹ ^ 3 else 0)]
  ring

end BothSigns


/-! ## Statement audit -/

section Audit

open GoldenAmplitude

#check @GoldenAmplitude.Phi_eq_zeta_six_mul_raySum_unconditional
#check @GoldenAmplitude.summable_chamber_window
#check @GoldenAmplitude.summable_ray_window
#check @GoldenAmplitude.PhiTwo_eq_two_mul_Phi
#check @GoldenAmplitude.PhiTwo

#print axioms GoldenAmplitude.Phi_eq_zeta_six_mul_raySum_unconditional
#print axioms GoldenAmplitude.summable_chamber_window
#print axioms GoldenAmplitude.summable_ray_window
#print axioms GoldenAmplitude.Q_inv_cube_le_majorant
#print axioms GoldenAmplitude.summable_indicator_chamber
#print axioms GoldenAmplitude.mirror
#print axioms GoldenAmplitude.Q_mirror
#print axioms GoldenAmplitude.eta_mirror_of_chamber
#print axioms GoldenAmplitude.PhiTwo_eq_two_mul_Phi

end Audit
