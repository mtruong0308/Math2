import Mathlib

open QuadraticAlgebra Real
open scoped goldenRatio Topology

namespace PhiOrbit

abbrev R := QuadraticAlgebra ℤ 1 1
abbrev K := QuadraticAlgebra ℚ 1 1

instance factK : Fact (∀ r : ℚ, r ^ 2 ≠ (1 : ℚ) + 1 * r) := by
  refine ⟨fun r hr => ?_⟩
  have h5 : IsSquare (5 : ℚ) := ⟨2*r - 1, by nlinarith [hr]⟩
  norm_num at h5

/-- Embedding of `ℤ[φ]` into `ℚ(φ)`. -/
def toK : R →+* K where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

@[simp] theorem toK_re (z : R) : (toK z).re = (z.re : ℚ) := rfl
@[simp] theorem toK_im (z : R) : (toK z).im = (z.im : ℚ) := rfl

theorem toK_injective : Function.Injective toK := by
  intro z w h
  have hre : (z.re : ℚ) = (w.re : ℚ) := congr_arg QuadraticAlgebra.re h
  have him : (z.im : ℚ) = (w.im : ℚ) := congr_arg QuadraticAlgebra.im h
  ext
  · exact Int.cast_injective hre
  · exact Int.cast_injective him

theorem toK_norm (z : R) : (toK z).norm = (z.norm : ℚ) := by
  simp [QuadraticAlgebra.norm_def]

/-- The Euclidean quotient for `ℤ[φ]`. -/
noncomputable def ediv (a b : R) : R :=
  if hb : b = 0 then 0 else
    let z : K := toK a * (toK b)⁻¹
    let n : ℤ := round z.im
    let v : ℚ := z.im - (n : ℚ)
    let m : ℤ := round (z.re + v / 2)
    ⟨m, n⟩

/-- The Euclidean remainder for `ℤ[φ]`. -/
noncomputable def emod (a b : R) : R := a - b * ediv a b

theorem ediv_zero (a : R) : ediv a 0 = 0 := by simp [ediv]

theorem ediv_mul_add_emod (a b : R) : b * ediv a b + emod a b = a := by
  simp [emod]

private lemma norm_sub_ediv_lt (a : R) {b : R} (hb : b ≠ 0) :
    ((emod a b).norm).natAbs < (b.norm).natAbs := by
  set z : K := toK a * (toK b)⁻¹ with hz
  have hbK : toK b ≠ 0 := by
    intro h
    exact hb (toK_injective (by simpa using h))
  have hzb : toK b * z = toK a := by
    rw [hz, mul_comm (toK a) ((toK b)⁻¹), ← mul_assoc, mul_inv_cancel₀ hbK, one_mul]
  set n : ℤ := round z.im
  set v : ℚ := z.im - (n : ℚ) with hv
  have hvabs : |v| ≤ 1 / 2 := by
    simpa [v, abs_sub_comm] using abs_sub_round z.im
  set m : ℤ := round (z.re + v / 2)
  set u : ℚ := z.re - (m : ℚ) with hu
  have hum : |u + v / 2| ≤ 1 / 2 := by
    have := abs_sub_round (z.re + v / 2)
    have heq : u + v / 2 = (z.re + v / 2) - ((m : ℚ)) := by simp [u]; ring
    rw [heq]
    simpa [m] using this
  set q : R := ⟨m, n⟩
  -- remainder equals b * (z - q)
  have hedge : ediv a b = q := by
    simp only [ediv, hb, dite_false, q, z, n, v, m]
  have hrem : toK (emod a b) = toK b * (z - toK q) := by
    rw [emod, hedge]
    simp only [map_sub, map_mul]
    calc toK a - toK b * toK q = toK b * z - toK b * toK q := by rw [hzb]
      _ = toK b * (z - toK q) := by ring
  -- norm of z - q in K is u^2 + u*v - v^2
  have hdiff_re : (z - toK q).re = u := by simp [u, q]
  have hdiff_im : (z - toK q).im = v := by simp [v, q]
  have hnormdiff : (z - toK q).norm = u ^ 2 + u * v - v ^ 2 := by
    rw [QuadraticAlgebra.norm_def, hdiff_re, hdiff_im]; ring
  have hbound : |u ^ 2 + u * v - v ^ 2| ≤ 5 / 16 := by
    have h1 : |u + v / 2| ≤ 1 / 2 := hum
    have h2 : |v| ≤ 1 / 2 := hvabs
    have h3 : (u + v / 2) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg (u + v / 2)) h1 2
      rw [sq_abs] at this
      norm_num at this ⊢
      exact this
    have h4 : v ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg v) h2 2
      rw [sq_abs] at this
      norm_num at this ⊢
      exact this
    have h5 : 0 ≤ (u + v / 2) ^ 2 := sq_nonneg _
    have h6 : 0 ≤ v ^ 2 := sq_nonneg _
    have key : u ^ 2 + u * v - v ^ 2 = (u + v / 2) ^ 2 - (5 / 4) * v ^ 2 := by ring
    rw [key]
    rw [abs_le]
    constructor <;> nlinarith
  -- compare norms
  have hnormeq : (toK (emod a b)).norm = (toK b).norm * (z - toK q).norm := by
    rw [hrem, map_mul]
  have hbpos : 0 < |((toK b).norm : ℚ)| := by
    have : (toK b).norm ≠ 0 := by
      intro h0
      exact hbK ((QuadraticAlgebra.norm_eq_zero_iff_eq_zero (z := toK b)).mp h0)
    exact abs_pos.mpr this
  have hlt : |(toK (emod a b)).norm| < |(toK b).norm| := by
    rw [hnormeq, abs_mul]
    calc |(toK b).norm| * |(z - toK q).norm|
        = |(toK b).norm| * |u ^ 2 + u * v - v ^ 2| := by rw [hnormdiff]
      _ ≤ |(toK b).norm| * (5 / 16) := by
          exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ < |(toK b).norm| * 1 := by
          exact mul_lt_mul_of_pos_left (by norm_num) hbpos
      _ = |(toK b).norm| := by ring
  -- convert to natAbs of integer norms
  have hcast : |(toK (emod a b)).norm| = |((emod a b).norm : ℚ)| := by
    rw [toK_norm]
  have hcastb : |(toK b).norm| = |(b.norm : ℚ)| := by
    rw [toK_norm]
  rw [hcast, hcastb] at hlt
  have hlt' : |(emod a b).norm| < |b.norm| := by
    exact_mod_cast hlt
  rw [Int.natAbs_lt_iff_sq_lt]
  nlinarith [sq_abs (emod a b).norm, sq_abs b.norm, abs_nonneg (emod a b).norm,
    abs_nonneg b.norm, hlt']

private lemma mul_left_norm_ge (a : R) {b : R} (hb : b ≠ 0) :
    (a.norm).natAbs ≤ (a * b).norm.natAbs := by
  rw [map_mul, Int.natAbs_mul]
  have hb1 : 1 ≤ (b.norm).natAbs := by
    have hbK : toK b ≠ 0 := by
      intro h
      exact hb (toK_injective (by simpa using h))
    have hb0q : ((b.norm : ℚ)) ≠ 0 := by
      rw [← toK_norm b]
      intro h0
      exact hbK ((QuadraticAlgebra.norm_eq_zero_iff_eq_zero (z := toK b)).mp h0)
    have hb0 : b.norm ≠ 0 := by exact_mod_cast hb0q
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; exact hb0 (Int.natAbs_eq_zero.mp h)))
  calc (a.norm).natAbs = (a.norm).natAbs * 1 := by ring
    _ ≤ (a.norm).natAbs * (b.norm).natAbs := Nat.mul_le_mul_left _ hb1

noncomputable instance instEuclideanDomain : EuclideanDomain R :=
  { quotient := ediv
    quotient_zero := ediv_zero
    remainder := emod
    quotient_mul_add_remainder_eq := fun a b => ediv_mul_add_emod a b
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (fun z : R => z.norm.natAbs)).wf
    remainder_lt := fun a {b} hb => norm_sub_ediv_lt a hb
    mul_left_not_lt := fun a {b} hb => not_lt_of_ge (mul_left_norm_ge a hb) }

example : IsPrincipalIdealRing R := inferInstance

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

/-! ## 1. The renormalisation `M(p,q) = (2p+q, p+q)` and its inverse -/

/-- The matrix `M = [[2,1],[1,1]]` of the paper (Step 2 of the proof of Theorem 13.1). -/
def M (v : ℤ × ℤ) : ℤ × ℤ := (2 * v.1 + v.2, v.1 + v.2)

/-- The inverse of `M`: `M⁻¹(P,R) = (P-R, 2R-P)`. -/
def Mv (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - v.2, 2 * v.2 - v.1)

@[simp] theorem M_fst (p q : ℤ) : (M (p, q)).1 = 2 * p + q := rfl
@[simp] theorem M_snd (p q : ℤ) : (M (p, q)).2 = p + q := rfl
@[simp] theorem Mv_fst (p q : ℤ) : (Mv (p, q)).1 = p - q := rfl
@[simp] theorem Mv_snd (p q : ℤ) : (Mv (p, q)).2 = 2 * q - p := rfl

theorem Mv_M (v : ℤ × ℤ) : Mv (M v) = v := by
  obtain ⟨p, q⟩ := v
  simp only [Mv, M, Prod.mk.injEq]
  constructor <;> omega

theorem M_Mv (v : ℤ × ℤ) : M (Mv v) = v := by
  obtain ⟨p, q⟩ := v
  simp only [M, Mv, Prod.mk.injEq]
  constructor <;> omega

theorem M_injective : Function.Injective M := Function.LeftInverse.injective Mv_M

theorem M_surjective : Function.Surjective M := Function.RightInverse.surjective M_Mv

theorem M_bijective : Function.Bijective M := ⟨M_injective, M_surjective⟩

open Function in
theorem M_iter_succ' (k : ℕ) (v : ℤ × ℤ) : M^[k + 1] v = M (M^[k] v) :=
  Function.iterate_succ_apply' M k v

/-- `M` preserves the norm form `N(p,q) = p² - pq - q²` of the paper. -/
theorem N_M (p q : ℤ) :
    (2 * p + q) ^ 2 - (2 * p + q) * (p + q) - (p + q) ^ 2 = p ^ 2 - p * q - q ^ 2 := by
  ring

/-! ## 2. The chamber, the fundamental domain, and `C = ⊔_{k} M^k D` -/

/-- The chamber `C = {q ≥ 1, p > φq}`; the paper's cone `n₄ > φ|n₀|` in the
coordinates `(p,q) = (n₄,n₀)` with `n₀ > 0`. -/
def Chamber (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ φ * (v.2 : ℝ) < (v.1 : ℝ)

/-- The fundamental domain `D = {q ≥ 1, p ≥ 2q}` of the paper. -/
def Fund (v : ℤ × ℤ) : Prop := 1 ≤ v.2 ∧ 2 * v.2 ≤ v.1

/-- The paper's `x = p - φq`. -/
noncomputable def X (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - φ * (v.2 : ℝ)

theorem chamber_iff_X {v : ℤ × ℤ} : Chamber v ↔ 1 ≤ v.2 ∧ 0 < X v := by
  unfold Chamber X
  rw [sub_pos]

theorem Fund.chamber {v : ℤ × ℤ} (h : Fund v) : Chamber v := by
  obtain ⟨hq, hp⟩ := h
  have hqR : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast hq
  have hpR : 2 * (v.2 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hp
  refine ⟨hq, ?_⟩
  have h2 : φ * (v.2 : ℝ) < 2 * (v.2 : ℝ) := mul_lt_mul_of_pos_right phi_lt_two hqR
  linarith

/-- `M` multiplies the paper's `x = p - φq` by `φ⁻²`. -/
theorem X_M (v : ℤ × ℤ) : X (M v) = X v / φ ^ 2 := by
  obtain ⟨p, q⟩ := v
  have hp : (φ : ℝ) ≠ 0 := phi_ne_zero
  rw [eq_div_iff (pow_ne_zero 2 hp)]
  simp only [X, M_fst, M_snd]
  push_cast
  linear_combination (((p : ℝ) - (q : ℝ) - Real.sqrt 5 * ((p : ℝ) + (q : ℝ))) / 8) * sq5

/-- `M` maps the chamber into itself. -/
theorem M_chamber {v : ℤ × ℤ} (h : Chamber v) : Chamber (M v) := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq' : (1 : ℤ) ≤ q := hq
  have hx' : (0 : ℝ) < (p : ℝ) - φ * (q : ℝ) := by linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'
  constructor
  · have hp1 : (1 : ℝ) < (p : ℝ) + (q : ℝ) := by nlinarith [one_lt_phi, hqR]
    have h2 : (1 : ℝ) ≤ ((p + q : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · have hX : (0 : ℝ) < ((2 * p + q : ℤ) : ℝ) - φ * ((p + q : ℤ) : ℝ) := by
      have h := X_M (p, q)
      simp only [X, M_fst, M_snd] at h
      rw [h]
      exact div_pos hx' (by positivity)
    have hgoal : φ * ((p + q : ℤ) : ℝ) < ((2 * p + q : ℤ) : ℝ) := by linarith
    exact hgoal

/-- A point of the fundamental domain is never `M` of a chamber point:
`D ∩ M(C) = ∅`. -/
theorem Fund.not_M_chamber {v w : ℤ × ℤ} (hf : Fund v) (hc : Chamber w) : M w ≠ v := by
  intro h
  have hvq : 1 ≤ v.2 := hf.1
  have hv : 2 * v.2 ≤ v.1 := hf.2
  have hwq : 1 ≤ w.2 := hc.1
  have h2 : v.2 = w.1 + w.2 := by rw [← h]; rfl
  have h1 : v.1 = 2 * w.1 + w.2 := by rw [← h]; rfl
  omega

/-- The descent step: every chamber point either lies in `D` or is `M` of a
chamber point with strictly smaller second coordinate. -/
theorem chamber_step {v : ℤ × ℤ} (h : Chamber v) :
    Fund v ∨ ∃ w : ℤ × ℤ, Chamber w ∧ M w = v ∧ w.2 < v.2 := by
  obtain ⟨p, q⟩ := v
  obtain ⟨hq, hx⟩ := h
  have hq' : (1 : ℤ) ≤ q := hq
  have hx' : (0 : ℝ) < (p : ℝ) - φ * (q : ℝ) := by linarith
  by_cases hpq : 2 * q ≤ p
  · exact Or.inl ⟨hq', hpq⟩
  · push Not at hpq
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'
    have hp1 : (1 : ℝ) < (p : ℝ) := by nlinarith [one_lt_phi, hqR]
    have hpq' : (q : ℤ) < p := by
      have h1 : (q : ℝ) < φ * (q : ℝ) := by nlinarith [one_lt_phi, hqR]
      have h2 : (q : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast h2
    have hwM : M (p - q, 2 * q - p) = (p, q) := by
      apply Prod.ext
      · show 2 * (p - q) + (2 * q - p) = p
        ring
      · show (p - q) + (2 * q - p) = q
        ring
    have hwChamber : Chamber (p - q, 2 * q - p) := by
      have hpos : (0 : ℝ) < ((p - q : ℤ) : ℝ) - φ * ((2 * q - p : ℤ) : ℝ) := by
        have h := X_M (p - q, 2 * q - p)
        rw [hwM] at h
        simp only [X] at h
        rw [eq_div_iff (pow_ne_zero 2 phi_ne_zero)] at h
        rw [← h]
        exact mul_pos hx' (by positivity)
      refine ⟨by omega, ?_⟩
      linarith
    exact Or.inr ⟨(p - q, 2 * q - p), hwChamber, hwM, by omega⟩

theorem exists_fund_iter_aux : ∀ n : ℕ, ∀ v : ℤ × ℤ, Chamber v → v.2 ≤ (n : ℤ) →
    ∃ (k : ℕ) (d : ℤ × ℤ), Fund d ∧ v = M^[k] d := by
  intro n
  induction n with
  | zero =>
    intro v hv hle
    obtain ⟨hq, -⟩ := hv
    omega
  | succ n ih =>
    intro v hv hle
    rcases chamber_step hv with hD | ⟨w, hw, hMw, hlt⟩
    · exact ⟨0, v, hD, rfl⟩
    · have hwle : w.2 ≤ (n : ℤ) := by
        have h2 : ((n : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        omega
      obtain ⟨k, d, hd, hwd⟩ := ih w hw hwle
      exact ⟨k + 1, d, hd, by rw [← hMw, hwd, Function.iterate_succ_apply']⟩

/-- **Step 2 of Theorem 13.1**: every chamber point is `M^k` of a point of the
fundamental domain. -/
theorem exists_fund_iter (v : ℤ × ℤ) (h : Chamber v) :
    ∃ (k : ℕ) (d : ℤ × ℤ), Fund d ∧ v = M^[k] d := by
  have hv : (0 : ℤ) ≤ v.2 := by have := h.1; omega
  refine exists_fund_iter_aux v.2.toNat v h ?_
  rw [Int.toNat_of_nonneg hv]

/-- The `M`-orbit of a chamber point stays in the chamber. -/
theorem iter_chamber {d : ℤ × ℤ} (hd : Chamber d) (m : ℕ) : Chamber (M^[m] d) := by
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact M_chamber ih

private theorem fund_iter_unique_aux {k₁ k₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (h₁ : Fund d₁) (h₂ : Fund d₂) (hle : k₁ ≤ k₂) (h : M^[k₁] d₁ = M^[k₂] d₂) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hinj : Function.Injective (M^[k₁]) := M_injective.iterate k₁
  have hd : d₁ = M^[j] d₂ := by
    apply hinj
    rw [← Function.iterate_add_apply]
    exact h
  match j with
  | 0 =>
    refine ⟨rfl, ?_⟩
    simpa using hd
  | m + 1 =>
    exfalso
    have hch : Chamber (M^[m] d₂) := iter_chamber h₂.chamber m
    have hne := Fund.not_M_chamber h₁ hch
    apply hne
    rw [hd, Function.iterate_succ_apply']

/-- **Uniqueness of the orbit normal form** (Step 2 of Theorem 13.1). -/
theorem fund_iter_unique {k₁ k₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (h₁ : Fund d₁) (h₂ : Fund d₂) (h : M^[k₁] d₁ = M^[k₂] d₂) :
    k₁ = k₂ ∧ d₁ = d₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · exact fund_iter_unique_aux h₁ h₂ hle h
  · obtain ⟨hkk, hdd⟩ := fund_iter_unique_aux h₂ h₁ hle h.symm
    exact ⟨hkk.symm, hdd.symm⟩

/-- **Theorem 13.1, Step 2, equation (12.1)**: the chamber is the disjoint union
`C = ⊔_{k ≥ 0} M^k(D)` of the `M`-orbits of the fundamental domain, each counted
exactly once. -/
theorem chamber_decomposition {v : ℤ × ℤ} (h : Chamber v) :
    ∃! w : ℕ × (ℤ × ℤ), Fund w.2 ∧ v = M^[w.1] w.2 := by
  obtain ⟨k, d, hd, hvd⟩ := exists_fund_iter v h
  refine ⟨(k, d), ⟨hd, hvd⟩, ?_⟩
  rintro ⟨k', d'⟩ ⟨hd', hvd'⟩
  have hEq : M^[k] d = M^[k'] d' := by rw [← hvd, hvd']
  obtain ⟨rfl, rfl⟩ := fund_iter_unique hd hd' hEq
  rfl




/-! ## 8. Coordinates, the algebraic integer `alpha(p,q) = p - q ω`, embeddings and units -/

/-- The norm form `N(p,q) = p² - pq - q²`. -/
def Nform (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 - v.2 ^ 2

/-- The element `p - q φ` of `ℤ[φ]`. -/
def alpha : ℤ × ℤ → R := fun v => ⟨v.1, -v.2⟩

@[simp] theorem alpha_re (p q : ℤ) : (alpha (p, q)).re = p := rfl
@[simp] theorem alpha_im (p q : ℤ) : (alpha (p, q)).im = -q := rfl

theorem alpha_injective : Function.Injective alpha := by
  intro v w h
  have hre : v.1 = w.1 := by simpa [alpha] using congr_arg QuadraticAlgebra.re h
  have him : -v.2 = -w.2 := by simpa [alpha] using congr_arg QuadraticAlgebra.im h
  ext
  · exact hre
  · omega

theorem alpha_surj (z : R) : alpha (z.re, -z.im) = z := by
  ext <;> simp [alpha]

theorem alpha_add (v w : ℤ × ℤ) : alpha (v + w) = alpha v + alpha w := by
  obtain ⟨p,q⟩ := v; obtain ⟨r,s⟩ := w
  ext <;> simp [alpha] <;> ring

theorem alpha_neg (v : ℤ × ℤ) : alpha (-v) = -alpha v := by
  obtain ⟨p,q⟩ := v; ext <;> simp [alpha]

theorem alpha_sub (v w : ℤ × ℤ) : alpha (v - w) = alpha v - alpha w := by
  obtain ⟨p,q⟩ := v; obtain ⟨r,s⟩ := w
  ext <;> simp [alpha] <;> ring

theorem alpha_mul (p q r s : ℤ) :
    alpha (p, q) * alpha (r, s) = alpha (p * r + q * s, p * s + q * r - q * s) := by
  ext
  · simp [alpha]
  · simp [alpha]; ring

theorem norm_alpha (p q : ℤ) : (alpha (p, q)).norm = p ^ 2 - p * q - q ^ 2 := by
  simp [QuadraticAlgebra.norm_def, alpha]
  ring

@[simp] theorem norm_alpha' (d : ℤ × ℤ) : (alpha d).norm = Nform d := by
  obtain ⟨p,q⟩ := d; exact norm_alpha p q

theorem alpha_mul_omega (p q : ℤ) :
    QuadraticAlgebra.omega * alpha (p, q) = alpha (-q, q - p) := by
  ext <;> simp [alpha] <;> ring

theorem alpha_M (v : ℤ × ℤ) :
    alpha (M v) = (2 - QuadraticAlgebra.omega) * alpha v := by
  obtain ⟨p,q⟩ := v
  ext <;> simp [alpha, M] <;> ring

theorem omega_mul_omega : (QuadraticAlgebra.omega : R) * QuadraticAlgebra.omega = 1 + QuadraticAlgebra.omega := by
  simpa using (QuadraticAlgebra.omega_mul_omega_eq_add (R := ℤ) (a := 1) (b := 1))

theorem omega_mul_sub_one : (QuadraticAlgebra.omega : R) * (QuadraticAlgebra.omega - 1) = 1 := by
  rw [mul_sub, omega_mul_omega]; ring

theorem sub_one_mul_omega : ((QuadraticAlgebra.omega : R) - 1) * QuadraticAlgebra.omega = 1 := by
  rw [sub_mul, mul_comm, omega_mul_omega]; ring

/-- The unit `ω = φ` of `ℤ[φ]`. -/
noncomputable def omegaUnit : Rˣ where
  val := QuadraticAlgebra.omega
  inv := QuadraticAlgebra.omega - 1
  val_inv := omega_mul_sub_one
  inv_val := sub_one_mul_omega

@[simp] theorem omegaUnit_val : (omegaUnit : R) = QuadraticAlgebra.omega := rfl
@[simp] theorem omegaUnit_inv_val : ((omegaUnit⁻¹ : Rˣ) : R) = QuadraticAlgebra.omega - 1 := rfl

theorem alpha_M_iter (k : ℕ) (v : ℤ × ℤ) :
    alpha (M^[k] v) = ((omegaUnit⁻¹ ^ (2 * k) : Rˣ) : R) * alpha v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', alpha_M, ih]
    set u : Rˣ := omegaUnit⁻¹
    have h2 : ((u ^ 2 : Rˣ) : R) = 2 - QuadraticAlgebra.omega := by
      rw [pow_two, Units.val_mul]
      ext <;> simp [u, omegaUnit]
    rw [← h2]
    have hpow : (u ^ 2 : Rˣ) * u ^ (2 * k) = u ^ (2 * (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    calc ((u ^ 2 : Rˣ) : R) * (((u ^ (2 * k) : Rˣ) : R) * alpha v)
        = (((u ^ 2 : Rˣ) : R) * ((u ^ (2 * k) : Rˣ) : R)) * alpha v := by ring
      _ = ((u ^ (2 * (k + 1)) : Rˣ) : R) * alpha v := by
          rw [← Units.val_mul, hpow]

/-- The second real embedding `ψ = 1 - φ`. -/
noncomputable def psi : ℝ := 1 - φ

theorem psi_sq : psi ^ 2 = psi + 1 := by
  rw [psi]; nlinarith [phi_sq']

theorem phi_add_psi : φ + psi = 1 := by rw [psi]; ring

theorem phi_mul_psi : φ * psi = -1 := by
  rw [psi]; nlinarith [phi_sq']

theorem psi_neg : psi < 0 := by
  rw [psi]; linarith [one_lt_phi]

theorem phi_sub_psi : φ - psi = Real.sqrt 5 := by
  rw [psi, sqrt5_eq]; ring

theorem phi_sub_psi_pos : 0 < φ - psi := by
  rw [phi_sub_psi]; exact sqrt5_pos

/-- First real embedding `a + b φ ↦ a + b φ`. -/
noncomputable def emb1 : R →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 1) (A := ℝ)
    ⟨φ, by rw [show (1:ℤ) • (1:ℝ) = 1 by norm_num, show (1:ℤ) • φ = φ by norm_num, ← sq, phi_sq']; ring⟩).toRingHom

/-- Second real embedding `a + b φ ↦ a + b ψ`, `ψ = 1 - φ`. -/
noncomputable def emb2 : R →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 1) (A := ℝ)
    ⟨psi, by rw [show (1:ℤ) • (1:ℝ) = 1 by norm_num, show (1:ℤ) • psi = psi by norm_num, ← sq, psi_sq]; ring⟩).toRingHom

@[simp] theorem emb1_alpha (p q : ℤ) : emb1 (alpha (p, q)) = (p : ℝ) - q * φ := by
  simp [emb1, alpha]; ring

@[simp] theorem emb2_alpha (p q : ℤ) : emb2 (alpha (p, q)) = (p : ℝ) - q * psi := by
  simp [emb2, alpha]; ring

theorem emb1_mul_emb2 (z : R) : emb1 z * emb2 z = (z.norm : ℝ) := by
  rw [QuadraticAlgebra.norm_def]
  simp [emb1, emb2]
  push_cast
  linear_combination ((z.re : ℝ) * (z.im : ℝ)) * phi_add_psi
    + ((z.im : ℝ) ^ 2) * phi_mul_psi

theorem norm_eq_zero_iff' (z : R) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hK : (toK z).norm = 0 := by rw [toK_norm, h]; simp
    have hz : toK z = 0 := (QuadraticAlgebra.norm_eq_zero_iff_eq_zero (z := toK z)).mp hK
    exact toK_injective (by simpa using hz)
  · intro h; simp [h]

theorem norm_ne_zero_of_ne_zero {z : R} (hz : z ≠ 0) : z.norm ≠ 0 :=
  fun h => hz ((norm_eq_zero_iff' z).mp h)


/-! ## 9. Every nonzero element of `ℤ[φ]` has a unit multiple in `D` -/

/-- The second embedding in coordinates: `Y(p,q) = p - ψ q`. -/
noncomputable def Y (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) - (v.2 : ℝ) * psi

theorem Y_alpha (v : ℤ × ℤ) : emb2 (alpha v) = Y v := by
  obtain ⟨p,q⟩ := v; simp [Y, emb2_alpha]

theorem X_alpha (v : ℤ × ℤ) : emb1 (alpha v) = X v := by
  obtain ⟨p,q⟩ := v; simp [X, emb1_alpha]; ring

theorem X_neg (v : ℤ × ℤ) : X (-v) = -X v := by
  obtain ⟨p,q⟩ := v; simp [X]; ring

theorem Y_neg (v : ℤ × ℤ) : Y (-v) = -Y v := by
  obtain ⟨p,q⟩ := v; simp [Y]; ring

theorem Y_M (v : ℤ × ℤ) : Y (M v) = φ ^ 2 * Y v := by
  obtain ⟨p,q⟩ := v
  simp only [Y, M_fst, M_snd]
  have hpsi : psi = 1 - φ := rfl
  rw [hpsi]
  push_cast
  linear_combination ((p : ℝ) - q + q * φ) * phi_sq'
    - (((p : ℝ) / 2 + (q : ℝ) * Real.sqrt 5 / 4)) * sq5

theorem X_iter' (k : ℕ) (v : ℤ × ℤ) : X (M^[k] v) = X v / φ ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', X_M, ih]
    have hpow : φ ^ (2 * (k + 1)) = φ ^ 2 * φ ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
    rw [hpow]
    field_simp [phi_ne_zero]

theorem Y_iter (k : ℕ) (v : ℤ × ℤ) : Y (M^[k] v) = φ ^ (2 * k) * Y v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Y_M, ih]
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
    ring

theorem coord_eq (v : ℤ × ℤ) : (v.2 : ℝ) = (Y v - X v) / (φ - psi) := by
  have h : Y v - X v = (φ - psi) * (v.2 : ℝ) := by
    simp [X, Y]; ring
  rw [h, mul_div_cancel_left₀ _ (ne_of_gt phi_sub_psi_pos)]

theorem one_add_mul_le_phi_pow (k : ℕ) : 1 + (k : ℝ) * (φ ^ 2 - 1) ≤ φ ^ (2 * k) := by
  have h := one_add_mul_le_pow (a := φ ^ 2 - 1) (by nlinarith [sq_nonneg φ, phi_sq']) k
  have hbase : (1 : ℝ) + (φ ^ 2 - 1) = φ ^ 2 := by ring
  rw [hbase, ← pow_mul] at h
  simpa [mul_comm] using h

/-- A vector whose two embeddings are positive can be moved by `M^k` into the chamber. -/
theorem exists_iter_chamber_of_pos (v : ℤ × ℤ) (hX : 0 < X v) (hY : 0 < Y v) :
    ∃ k : ℕ, Chamber (M^[k] v) := by
  have hpos : 0 < φ - psi := phi_sub_psi_pos
  have hφ2 : 0 < φ ^ 2 - 1 := by nlinarith [one_lt_phi, phi_sq']
  have hc : 0 < (φ ^ 2 - 1) * Y v := mul_pos hφ2 hY
  obtain ⟨k, hk⟩ := exists_nat_gt ((X v + (φ - psi)) / ((φ ^ 2 - 1) * Y v))
  have hk' : X v + (φ - psi) < (k : ℝ) * ((φ ^ 2 - 1) * Y v) := by
    rw [div_lt_iff₀ hc] at hk
    linarith
  have hXk_pos : 0 < X (M^[k] v) := by
    rw [X_iter']; positivity
  have hq : (1 : ℝ) ≤ ((M^[k] v).2 : ℝ) := by
    rw [coord_eq, le_div_iff₀ hpos]
    have hYk : Y (M^[k] v) = φ ^ (2 * k) * Y v := Y_iter k v
    have hXk : X (M^[k] v) = X v / φ ^ (2 * k) := X_iter' k v
    rw [hYk, hXk]
    have hpow1 : 1 ≤ φ ^ (2 * k) := by
      have := one_add_mul_le_phi_pow k
      have : 0 ≤ (k : ℝ) * (φ ^ 2 - 1) := by positivity
      linarith
    have hdiv_le : X v / φ ^ (2 * k) ≤ X v := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [phi_pos, hpow1, hX]
    have hbig := one_add_mul_le_phi_pow k
    have hbig2 : (1 + (k : ℝ) * (φ ^ 2 - 1)) * Y v ≤ φ ^ (2 * k) * Y v :=
      mul_le_mul_of_nonneg_right hbig hY.le
    have hmul : (k : ℝ) * ((φ ^ 2 - 1) * Y v) = (k : ℝ) * (φ ^ 2 - 1) * Y v := by ring
    linarith
  have hq' : (1 : ℤ) ≤ (M^[k] v).2 := by exact_mod_cast hq
  exact ⟨k, (chamber_iff_X (v := M^[k] v)).mpr ⟨hq', hXk_pos⟩⟩

/-- If `z = alpha v` has both embeddings positive, then `α v = ω^{2k} α(M^k v)` with
`M^k v` in the chamber. -/
theorem exists_chamber_of_pos_vec (v : ℤ × ℤ) (hX : 0 < X v) (hY : 0 < Y v) :
    ∃ k : ℕ, Chamber (M^[k] v) ∧
      alpha v = ((omegaUnit ^ (2 * k) : Rˣ) : R) * alpha (M^[k] v) := by
  obtain ⟨k, hk⟩ := exists_iter_chamber_of_pos v hX hY
  refine ⟨k, hk, ?_⟩
  rw [alpha_M_iter]
  have hpow : ((omegaUnit ^ (2 * k) : Rˣ) : R) * ((omegaUnit⁻¹ ^ (2 * k) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← mul_pow]
    simp
  rw [← mul_assoc, hpow, one_mul]

theorem X_omegaVec (v : ℤ × ℤ) : X (-v.2, v.2 - v.1) = φ * X v := by
  obtain ⟨p,q⟩ := v
  simp only [X]
  push_cast
  linear_combination (-(q : ℝ)) * phi_sq' + ((q : ℝ) / 2) * sq5

theorem Y_omegaVec (v : ℤ × ℤ) : Y (-v.2, v.2 - v.1) = psi * Y v := by
  obtain ⟨p,q⟩ := v
  simp only [Y]
  push_cast
  linear_combination ((q : ℝ)) * psi_sq

/-- Elements of the form `± ω^n`, `n ∈ ℤ`. -/
def SignedOmega (x : R) : Prop :=
  ∃ n : ℤ, x = ((omegaUnit ^ n : Rˣ) : R) ∨ x = -((omegaUnit ^ n : Rˣ) : R)

theorem signedOmega_one : SignedOmega 1 := by
  refine ⟨0, Or.inl ?_⟩; simp

theorem signedOmega_neg_one : SignedOmega (-1) := by
  refine ⟨0, Or.inr ?_⟩; simp

theorem signedOmega_zpow (n : ℤ) : SignedOmega ((omegaUnit ^ n : Rˣ) : R) :=
  ⟨n, Or.inl rfl⟩

theorem signedOmega_inv_zpow (n : ℕ) : SignedOmega ((omegaUnit⁻¹ ^ n : Rˣ) : R) := by
  have h : (omegaUnit⁻¹ ^ n : Rˣ) = omegaUnit ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [h]
  exact signedOmega_zpow _

theorem signedOmega_omega_inv : SignedOmega ((omegaUnit⁻¹ : Rˣ) : R) := by
  simpa using signedOmega_zpow (-1)

theorem signedOmega_neg {x : R} (hx : SignedOmega x) : SignedOmega (-x) := by
  rcases hx with ⟨n, h | h⟩
  · exact ⟨n, Or.inr (by rw [h])⟩
  · exact ⟨n, Or.inl (by rw [h, neg_neg])⟩

theorem signedOmega_mul {x y : R} (hx : SignedOmega x) (hy : SignedOmega y) :
    SignedOmega (x * y) := by
  rcases hx with ⟨m, hm | hm⟩ <;> rcases hy with ⟨n, hn | hn⟩
  · refine ⟨m + n, Or.inl ?_⟩
    rw [hm, hn, ← Units.val_mul, ← zpow_add]
  · refine ⟨m + n, Or.inr ?_⟩
    rw [hm, hn, mul_neg, ← Units.val_mul, ← zpow_add]
  · refine ⟨m + n, Or.inr ?_⟩
    rw [hm, hn, neg_mul, ← Units.val_mul, ← zpow_add]
  · refine ⟨m + n, Or.inl ?_⟩
    rw [hm, hn, neg_mul_neg, ← Units.val_mul, ← zpow_add]

/-- Every nonzero element of `ℤ[φ]` has a unit multiple in the chamber. -/
theorem exists_unit_mul_chamber (z : R) (hz : z ≠ 0) :
    ∃ (u : Rˣ) (v : ℤ × ℤ), Chamber v ∧ z = (u : R) * alpha v ∧ SignedOmega (u : R) := by
  let v0 : ℤ × ℤ := (z.re, -z.im)
  have hzv0 : alpha v0 = z := alpha_surj z
  have hX0 : X v0 = emb1 z := by rw [← hzv0, X_alpha]
  have hY0 : Y v0 = emb2 z := by rw [← hzv0, Y_alpha]
  have hnorm : emb1 z * emb2 z ≠ 0 := by
    rw [emb1_mul_emb2]
    exact_mod_cast norm_ne_zero_of_ne_zero hz
  have hXne : X v0 ≠ 0 := by rw [hX0]; intro h; apply hnorm; rw [h, zero_mul]
  have hYne : Y v0 ≠ 0 := by rw [hY0]; intro h; apply hnorm; rw [h, mul_zero]
  -- first make X positive
  let v1 : ℤ × ℤ := if 0 < X v0 then v0 else -v0
  let u1 : Rˣ := if 0 < X v0 then 1 else -1
  have hu1sq : ((u1 : R) * (u1 : R)) = 1 := by
    by_cases h : 0 < X v0 <;> simp [u1, h]
  have hX1 : 0 < X v1 := by
    by_cases h : 0 < X v0
    · simp [v1, h]
    · have hlt : X v0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hXne
      simp [v1, h, X_neg]; linarith
  have hz1 : z = (u1 : R) * alpha v1 := by
    by_cases h : 0 < X v0
    · simp [v1, u1, h, hzv0]
    · -- alpha v1 = -z and u1 = -1
      have hα : alpha v1 = -z := by simp [v1, h, alpha_neg, hzv0]
      rw [hα]; simp [u1, h]
  by_cases hY1 : 0 < Y v1
  · obtain ⟨k, hk, hrel⟩ := exists_chamber_of_pos_vec v1 hX1 hY1
    refine ⟨u1 * omegaUnit ^ (2 * k), M^[k] v1, hk, ?_, ?_⟩
    · rw [Units.val_mul]
      calc z = (u1 : R) * alpha v1 := hz1
        _ = (u1 : R) * (((omegaUnit ^ (2 * k) : Rˣ) : R) * alpha (M^[k] v1)) := by rw [hrel]
        _ = ((u1 : R) * ((omegaUnit ^ (2 * k) : Rˣ) : R)) * alpha (M^[k] v1) := by ring
    · have hu1 : SignedOmega (u1 : R) := by
        by_cases h : 0 < X v0
        · simp [u1, h]; exact signedOmega_one
        · simp [u1, h]; exact signedOmega_neg_one
      rw [Units.val_mul]
      exact signedOmega_mul hu1 (signedOmega_zpow ((2 * k : ℕ) : ℤ))
  · have hY1ne : Y v1 ≠ 0 := by
      by_cases hx : 0 < X v0
      · simpa [v1, hx] using hYne
      · have hneg : v1 = -v0 := by simp [v1, hx]
        simpa [hneg, Y_neg] using hYne
    have hY1neg : Y v1 < 0 := lt_of_le_of_ne (le_of_not_gt hY1) hY1ne
    let v2 : ℤ × ℤ := (-v1.2, v1.2 - v1.1)
    have hαv2 : alpha v2 = QuadraticAlgebra.omega * alpha v1 := by
      rw [alpha_mul_omega]
    have hX2 : 0 < X v2 := by
      rw [X_omegaVec]; exact mul_pos phi_pos hX1
    have hY2 : 0 < Y v2 := by
      rw [Y_omegaVec]; exact mul_pos_of_neg_of_neg psi_neg hY1neg
    obtain ⟨k, hk, hrel⟩ := exists_chamber_of_pos_vec v2 hX2 hY2
    -- z = u1 * ω⁻¹ * alpha v2
    have hz2 : z = ((u1 : R) * ((omegaUnit⁻¹ : Rˣ) : R)) * alpha v2 := by
      rw [hαv2]
      -- alpha v2 = ω * alpha v1, and alpha v1 = u1 * z
      have hαv1 : alpha v1 = (u1 : R) * z := by
        calc alpha v1 = (u1 : R) * ((u1 : R) * alpha v1) := by rw [← mul_assoc, hu1sq, one_mul]
          _ = (u1 : R) * z := by rw [hz1]
      rw [hαv1]
      -- need (u1 * ω⁻¹) * (ω * (u1 * z)) = z
      have hω : ((omegaUnit⁻¹ : Rˣ) : R) * (QuadraticAlgebra.omega : R) = 1 := by
        rw [omegaUnit_inv_val]
        exact sub_one_mul_omega
      rw [show ((u1 : R) * ((omegaUnit⁻¹ : Rˣ) : R)) * (QuadraticAlgebra.omega * ((u1 : R) * z))
          = ((u1 : R) * (u1 : R)) * ((((omegaUnit⁻¹ : Rˣ) : R)) * (QuadraticAlgebra.omega : R)) * z by ring]
      rw [hu1sq, hω]; ring
    refine ⟨(u1 * omegaUnit⁻¹ * omegaUnit ^ (2 * k)), M^[k] v2, hk, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul]
      calc z = ((u1 : R) * ((omegaUnit⁻¹ : Rˣ) : R)) * alpha v2 := hz2
        _ = ((u1 : R) * ((omegaUnit⁻¹ : Rˣ) : R)) *
              (((omegaUnit ^ (2 * k) : Rˣ) : R) * alpha (M^[k] v2)) := by rw [hrel]
        _ = ((u1 : R) * ((omegaUnit⁻¹ : Rˣ) : R) * ((omegaUnit ^ (2 * k) : Rˣ) : R)) *
              alpha (M^[k] v2) := by ring
    · have hu1 : SignedOmega (u1 : R) := by
        by_cases h : 0 < X v0
        · simp [u1, h]; exact signedOmega_one
        · simp [u1, h]; exact signedOmega_neg_one
      rw [Units.val_mul, Units.val_mul]
      exact signedOmega_mul (signedOmega_mul hu1 signedOmega_omega_inv) (signedOmega_zpow ((2 * k : ℕ) : ℤ))

/-- Every nonzero element of `ℤ[φ]` has a unit multiple in the fundamental domain `D`. -/
theorem exists_unit_mul_Fund (z : R) (hz : z ≠ 0) :
    ∃ (u : Rˣ) (d : ℤ × ℤ), Fund d ∧ z = (u : R) * alpha d ∧ SignedOmega (u : R) := by
  obtain ⟨u, v, hv, hzv, hu⟩ := exists_unit_mul_chamber z hz
  obtain ⟨k, d, hd, rfl⟩ := exists_fund_iter v hv
  refine ⟨u * (omegaUnit⁻¹ ^ (2 * k)), d, hd, ?_, ?_⟩
  · rw [hzv, alpha_M_iter]
    simp only [Units.val_mul]
    ring
  · rw [Units.val_mul]
    exact signedOmega_mul hu (signedOmega_inv_zpow _)


/-! ## 10. Units of `ℤ[φ]` and uniqueness of the fundamental domain representative -/

theorem Fund.Nform_pos {d : ℤ × ℤ} (hd : Fund d) : 0 < Nform d := by
  obtain ⟨p,q⟩ := d
  obtain ⟨hq, hp⟩ := hd
  have hr : 0 ≤ p - 2 * q := by omega
  have heq : Nform (p,q) = q ^ 2 + 3 * q * (p - 2*q) + (p - 2*q) ^ 2 := by
    simp [Nform]; ring
  rw [heq]
  have hqpos : 0 < q := by omega
  nlinarith [sq_nonneg q, mul_nonneg (by nlinarith : (0:ℤ) ≤ 3 * q) hr, sq_nonneg (p - 2*q)]

theorem Fund.norm_one_eq (hd : Fund d) (hN : Nform d = 1) : d = (2, 1) := by
  obtain ⟨p,q⟩ := d
  obtain ⟨hq, hp⟩ := hd
  have hq1 : q = 1 := by
    rcases lt_or_eq_of_le (show 1 ≤ q by exact hq) with h | h
    · exfalso
      have hq2 : 2 ≤ q := by omega
      have hr : 0 ≤ p - 2*q := by omega
      have heq : Nform (p,q) = q ^ 2 + 3 * q * (p - 2*q) + (p - 2*q) ^ 2 := by
        simp [Nform]; ring
      rw [heq] at hN
      nlinarith [sq_nonneg (p - 2*q), mul_nonneg (by nlinarith : (0:ℤ) ≤ 3 * q) hr]
    · exact h.symm
  subst hq1
  have hp2 : 2 ≤ p := by omega
  have hp_eq : p = 2 := by
    have hN' : p ^ 2 - p - 1 = 1 := by simpa [Nform] using hN
    nlinarith
  rw [hp_eq]

theorem unit_abs_norm (u : Rˣ) : |(u : R).norm| = 1 := by
  have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
  have hn := congr_arg QuadraticAlgebra.norm hmul
  rw [map_mul, map_one] at hn
  have h1 : ((u : R).norm) * (((u⁻¹ : Rˣ) : R).norm) = 1 := hn
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> norm_num

theorem alpha_two_one : alpha (2, 1) = ((omegaUnit⁻¹ ^ 2 : Rˣ) : R) := by
  rw [pow_two, Units.val_mul]
  ext
  · simp [alpha, omegaUnit]
  · simp [alpha, omegaUnit]

/-- Every unit of `ℤ[φ]` is `± φ^n`. -/
theorem unit_eq_signed_zpow (u : Rˣ) : SignedOmega (u : R) := by
  have hu_ne : (u : R) ≠ 0 := by
    intro h
    have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by simp
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  obtain ⟨v, d, hd, hrel, hv⟩ := exists_unit_mul_Fund (u : R) hu_ne
  -- alpha d is a unit, so its norm has absolute value 1
  have hnorm_alpha : |(alpha d).norm| = 1 := by
    have hu_abs : |(u : R).norm| = 1 := unit_abs_norm u
    have hv_abs : |(v : R).norm| = 1 := unit_abs_norm v
    have h : (u : R).norm = (v : R).norm * (alpha d).norm := by
      rw [hrel, map_mul]
    rw [h, abs_mul, hv_abs, one_mul] at hu_abs
    exact hu_abs
  have hN : Nform d = 1 := by
    have hpos := Fund.Nform_pos hd
    have habs : |Nform d| = 1 := by simpa using hnorm_alpha
    rw [abs_of_nonneg (le_of_lt hpos)] at habs
    exact habs
  have hd21 : d = (2, 1) := Fund.norm_one_eq hd hN
  subst hd21
  rw [alpha_two_one] at hrel
  have hv_inv : SignedOmega ((omegaUnit⁻¹ ^ 2 : Rˣ) : R) := by
    simpa using signedOmega_inv_zpow 2
  rw [hrel]
  exact signedOmega_mul hv hv_inv

theorem exists_signed_zpow_of_unit (u : Rˣ) :
    ∃ n : ℤ, (u : R) = ((omegaUnit ^ n : Rˣ) : R) ∨
      (u : R) = -((omegaUnit ^ n : Rˣ) : R) := unit_eq_signed_zpow u

/-- Total positivity of `alpha d` for `d ∈ D`. -/
theorem Fund.emb1_pos {d : ℤ × ℤ} (hd : Fund d) : 0 < emb1 (alpha d) := by
  obtain ⟨p,q⟩ := d
  rw [emb1_alpha]
  obtain ⟨hq, hp⟩ := hd
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpR : 2 * (q:ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [one_lt_phi, phi_lt_two, hqR]

theorem Fund.emb2_pos {d : ℤ × ℤ} (hd : Fund d) : 0 < emb2 (alpha d) := by
  obtain ⟨p,q⟩ := d
  rw [emb2_alpha]
  obtain ⟨hq, hp⟩ := hd
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpR : 2 * (q:ℝ) ≤ p := by exact_mod_cast hp
  have hpsi : psi < 0 := psi_neg
  have hq0 : (0:ℝ) ≤ q := by linarith
  nlinarith


/-- The unit `φ` of `ℝ`. -/
noncomputable def phiUnit : ℝˣ where
  val := φ
  inv := φ - 1
  val_inv := by nlinarith [phi_sq']
  inv_val := by nlinarith [phi_sq']

/-- The unit `ψ` of `ℝ`. -/
noncomputable def psiUnit : ℝˣ where
  val := psi
  inv := -φ
  val_inv := by rw [mul_neg, mul_comm psi φ, phi_mul_psi]; norm_num
  inv_val := by rw [neg_mul, phi_mul_psi]; norm_num

theorem emb1_omega : emb1 (QuadraticAlgebra.omega : R) = φ := by
  change (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 1) (A := ℝ)
    ⟨φ, by rw [show (1:ℤ) • (1:ℝ) = 1 by norm_num, show (1:ℤ) • φ = φ by norm_num, ← sq, phi_sq']; ring⟩).toRingHom
    QuadraticAlgebra.omega = φ
  simp [QuadraticAlgebra.lift, QuadraticAlgebra.omega]

theorem emb2_omega : emb2 (QuadraticAlgebra.omega : R) = psi := by
  change (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 1) (A := ℝ)
    ⟨psi, by rw [show (1:ℤ) • (1:ℝ) = 1 by norm_num, show (1:ℤ) • psi = psi by norm_num, ← sq, psi_sq]; ring⟩).toRingHom
    QuadraticAlgebra.omega = psi
  simp [QuadraticAlgebra.lift, QuadraticAlgebra.omega]

theorem emb1_omegaUnit : emb1 (omegaUnit : R) = (phiUnit : ℝ) := by
  rw [omegaUnit_val, emb1_omega]; simp [phiUnit]

theorem emb2_omegaUnit : emb2 (omegaUnit : R) = (psiUnit : ℝ) := by
  rw [omegaUnit_val, emb2_omega]; simp [psiUnit]

theorem omegaUnit_inv_pow_mul (n : ℕ) :
    (((omegaUnit⁻¹ ^ n : Rˣ) : R)) * ((omegaUnit ^ (n : ℤ) : Rˣ) : R) = 1 := by
  have h : (omegaUnit⁻¹ ^ n : Rˣ) = omegaUnit ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [h, ← Units.val_mul, ← zpow_add]
  have hn : -(n : ℤ) + n = 0 := by ring
  rw [hn]; simp

theorem emb1_omegaUnit_zpow (n : ℤ) :
    emb1 ((omegaUnit ^ n : Rˣ) : R) = ((phiUnit ^ n : ℝˣ) : ℝ) := by
  have hmap : Units.map emb1.toMonoidHom omegaUnit = phiUnit := by
    ext
    simpa using emb1_omegaUnit
  calc emb1 ((omegaUnit ^ n : Rˣ) : R)
      = ((Units.map emb1.toMonoidHom (omegaUnit ^ n)) : ℝ) := rfl
    _ = ((Units.map emb1.toMonoidHom omegaUnit ^ n : ℝˣ) : ℝ) := by rw [map_zpow]
    _ = ((phiUnit ^ n : ℝˣ) : ℝ) := by rw [hmap]

theorem emb2_omegaUnit_zpow (n : ℤ) :
    emb2 ((omegaUnit ^ n : Rˣ) : R) = ((psiUnit ^ n : ℝˣ) : ℝ) := by
  have hmap : Units.map emb2.toMonoidHom omegaUnit = psiUnit := by
    ext
    simpa using emb2_omegaUnit
  calc emb2 ((omegaUnit ^ n : Rˣ) : R)
      = ((Units.map emb2.toMonoidHom (omegaUnit ^ n)) : ℝ) := rfl
    _ = ((Units.map emb2.toMonoidHom omegaUnit ^ n : ℝˣ) : ℝ) := by rw [map_zpow]
    _ = ((psiUnit ^ n : ℝˣ) : ℝ) := by rw [hmap]

theorem emb1_omegaUnit_zpow_pos (n : ℤ) : 0 < emb1 ((omegaUnit ^ n : Rˣ) : R) := by
  rw [emb1_omegaUnit_zpow]
  simp only [phiUnit, Units.val_zpow_eq_zpow_val]
  exact zpow_pos phi_pos n

/-- If `α d = u α e` with `d, e ∈ D` and `u` a unit, then `d = e`. -/
theorem Fund.eq_of_unit_mul {d e : ℤ × ℤ} (hd : Fund d) (he : Fund e) (u : Rˣ)
    (h : alpha d = (u : R) * alpha e) : d = e := by
  obtain ⟨n, hn | hn⟩ := unit_eq_signed_zpow u
  · -- u = ω^n
    have hpos1 : 0 < emb1 (u : R) := by
      have he1 : emb1 (alpha d) = emb1 (u : R) * emb1 (alpha e) := by rw [h, map_mul]
      have hd1 := Fund.emb1_pos hd
      have he1e := Fund.emb1_pos he
      nlinarith
    have hpos2 : 0 < emb2 (u : R) := by
      have he2 : emb2 (alpha d) = emb2 (u : R) * emb2 (alpha e) := by rw [h, map_mul]
      have hd2 := Fund.emb2_pos hd
      have he2e := Fund.emb2_pos he
      nlinarith
    have heven : Even n := by
      by_contra hodd
      have ho : Odd n := Int.not_even_iff_odd.mp hodd
      have hneg : emb2 ((omegaUnit ^ n : Rˣ) : R) < 0 := by
        rw [emb2_omegaUnit_zpow]
        simp only [psiUnit, Units.val_zpow_eq_zpow_val]
        exact ho.zpow_neg psi_neg
      rw [← hn] at hneg
      linarith
    obtain ⟨m, hm⟩ := heven
    have hrel : alpha d = ((omegaUnit ^ (m + m) : Rˣ) : R) * alpha e := by
      rw [hn] at h
      simpa [hm] using h
    rcases le_or_gt 0 m with hm0 | hmneg
    · -- m ≥ 0
      let k : ℕ := m.toNat
      have hk : (k : ℤ) = m := Int.toNat_of_nonneg hm0
      have hmk : m = (k : ℤ) := hk.symm
      have hExp : ((2 * k : ℕ) : ℤ) = m + m := by rw [hmk]; push_cast; ring
      have hrelZ : alpha d = ((omegaUnit ^ (((2 * k : ℕ) : ℤ)) : Rˣ) : R) * alpha e := by
        rw [hExp]; exact hrel
      have hM : alpha (M^[k] d) = alpha e := by
        rw [alpha_M_iter, hrelZ, ← mul_assoc, omegaUnit_inv_pow_mul (2 * k), one_mul]
      have heq : e = M^[k] d := (alpha_injective hM).symm
      have hnorm : M^[0] e = M^[k] d := by simpa using heq
      obtain ⟨-, hed⟩ := fund_iter_unique he hd hnorm
      exact hed.symm
    · -- m < 0
      let k : ℕ := (-m).toNat
      have hk : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hmk : m = -(k : ℤ) := by omega
      have hExp : (-(2 * k : ℕ) : ℤ) = m + m := by rw [hmk]; push_cast; ring
      have hrelZ : alpha d = ((omegaUnit ^ (-(2 * k : ℕ) : ℤ) : Rˣ) : R) * alpha e := by
        rw [← hExp] at hrel
        exact hrel
      have hnegUnit : ((omegaUnit⁻¹ ^ (2 * k : ℕ) : Rˣ) : R) =
          ((omegaUnit ^ (-(2 * k : ℕ) : ℤ) : Rˣ) : R) := by
        congr 1
        rw [zpow_neg, zpow_natCast, inv_pow]
      have hM : alpha (M^[k] e) = alpha d := by
        rw [alpha_M_iter, hnegUnit, hrelZ]
      have hEq : d = M^[k] e := (alpha_injective hM).symm
      have hnorm : M^[0] d = M^[k] e := by simpa using hEq
      obtain ⟨-, hed⟩ := fund_iter_unique hd he hnorm
      exact hed
  · -- u = -ω^n impossible
    exfalso
    have hpos1 : 0 < emb1 (u : R) := by
      have he1 : emb1 (alpha d) = emb1 (u : R) * emb1 (alpha e) := by rw [h, map_mul]
      have hd1 := Fund.emb1_pos hd
      have he1e := Fund.emb1_pos he
      nlinarith
    have hneg : emb1 (u : R) < 0 := by
      rw [hn, map_neg]
      have := emb1_omegaUnit_zpow_pos n
      linarith
    linarith

/-! ## 11. The Hermite-normal-form lattice `J(d,u,v)` and its ideal property -/

/-- The ℤ-lattice in `R = ℤ[φ]` with basis `α(du,0), α(dv,d)`. -/
def inJ (d u v : ℤ) (z : R) : Prop :=
  ∃ X Y : ℤ, z = alpha (d * u * X + d * v * Y, d * Y)

theorem inJ_zero (d u v : ℤ) : inJ d u v 0 := by
  refine ⟨0, 0, ?_⟩
  ext <;> simp [alpha]

theorem inJ_add {d u v : ℤ} {z w : R} (hz : inJ d u v z) (hw : inJ d u v w) :
    inJ d u v (z + w) := by
  rcases hz with ⟨X,Y,hXY⟩
  rcases hw with ⟨X',Y',hXY'⟩
  refine ⟨X+X', Y+Y', ?_⟩
  rw [hXY, hXY']
  ext <;> simp [alpha] <;> ring

theorem inJ_neg {d u v : ℤ} {z : R} (hz : inJ d u v z) : inJ d u v (-z) := by
  rcases hz with ⟨X,Y,hXY⟩
  refine ⟨-X, -Y, ?_⟩
  rw [hXY]
  ext <;> simp [alpha] <;> ring

theorem inJ_smul_int {d u v : ℤ} {z : R} (k : ℤ) (hz : inJ d u v z) :
    inJ d u v ((k : R) * z) := by
  rcases hz with ⟨X,Y,hXY⟩
  refine ⟨k*X, k*Y, ?_⟩
  rw [hXY]
  ext <;> simp [alpha] <;> ring

theorem inJ_mul_omega {d u v K : ℤ} (hK : v ^ 2 - v - 1 = u * K)
    {z : R} (hz : inJ d u v z) : inJ d u v (QuadraticAlgebra.omega * z) := by
  rcases hz with ⟨X,Y,hXY⟩
  refine ⟨v*X + K*Y, -u*X + (1-v)*Y, ?_⟩
  rw [hXY, alpha_mul_omega]
  congr 1
  have hK' : u * K + v - v ^ 2 = -1 := by linarith
  ext
  · simp
    have hcalc : d * u * (v * X + K * Y) + d * v * (-(u * X) + (1 - v) * Y)
        = -(d * Y) := by
      calc d * u * (v * X + K * Y) + d * v * (-(u * X) + (1 - v) * Y)
          = d * Y * (u * K + v - v ^ 2) := by ring
        _ = -(d * Y) := by rw [hK']; ring
    exact hcalc.symm
  · simp; ring

theorem inJ_mul {d u v K : ℤ} (hK : v ^ 2 - v - 1 = u * K)
    {z : R} (c : R) (hz : inJ d u v z) : inJ d u v (c * z) := by
  have hc : c = (c.re : R) + (c.im : R) * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [hc, add_mul, mul_assoc]
  exact inJ_add (inJ_smul_int _ hz) (inJ_smul_int _ (inJ_mul_omega hK hz))

theorem mem_ideal_span_iff_inJ {d u v K : ℤ} (hK : v ^ 2 - v - 1 = u * K)
    (z : R) :
    z ∈ Ideal.span ({alpha (d*u, 0), alpha (d*v, d)} : Set R) ↔ inJ d u v z := by
  constructor
  · intro hz
    -- the set of inJ elements is an ideal containing the generators
    let L : Ideal R :=
      { carrier := {z | inJ d u v z}
        zero_mem' := inJ_zero d u v
        add_mem' := fun ha hb => inJ_add ha hb
        smul_mem' := fun c _ ha => by
          -- multiplication by c
          simpa using inJ_mul hK c ha }
    have hx : alpha (d*u, 0) ∈ L := by
      refine ⟨1, 0, ?_⟩
      simp [alpha]
    have hy : alpha (d*v, d) ∈ L := by
      refine ⟨0, 1, ?_⟩
      simp [alpha]
    have hsub : Ideal.span ({alpha (d*u, 0), alpha (d*v, d)} : Set R) ≤ L := by
      rw [Ideal.span_le]
      intro x hx'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact hx
      · exact hy
    exact hsub hz
  · rintro ⟨X, Y, rfl⟩
    rw [Ideal.mem_span_pair]
    refine ⟨(X : R), (Y : R), ?_⟩
    ext <;> simp [alpha] <;> ring

end PhiOrbit
