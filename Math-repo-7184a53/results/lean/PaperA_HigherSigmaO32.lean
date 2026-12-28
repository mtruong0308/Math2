import Mathlib

set_option linter.unusedSectionVars false

namespace PaperA

abbrev QZ := AddCircle (1 : ℝ)

noncomputable def cexp (x : QZ) : ℂ := (AddCircle.toCircle x : ℂ)

noncomputable def tau2pow {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ) : ℂ :=
  ∑ a : A, cexp ((2 ^ k : ℕ) • q a)

noncomputable def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

def HasSigma {A : Type*} [AddCommGroup A] [Fintype A] (k : ℕ) (q : A → QZ) (c : ZMod 8) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ tau2pow k q = (ρ : ℂ) * zeta8 ^ c.val

noncomputable def cyclicForm (p k : ℕ) (u : ℤ) (x : ZMod (p ^ k)) : QZ :=
  (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ)

lemma QZ.nsmul_coe_div (n : ℕ) (u : ℤ) (p K : ℕ) :
    n • ((((u : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
      (((((u * (n : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) := by
  rw [← AddCircle.coe_nsmul (1 : ℝ)]
  congr 1
  push_cast
  ring

lemma cexp_div_eq_stdAddChar {N : ℕ} [NeZero N] (a : ℤ) :
    cexp (((a : ℝ) / (N : ℝ) : ℝ) : QZ) = ZMod.stdAddChar (a : ZMod N) := by
  rw [ZMod.stdAddChar_coe, cexp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  field_simp

lemma cexp_cyclicForm (p k : ℕ) [NeZero (p ^ k)] (u : ℤ) (x : ZMod (p ^ k)) :
    cexp (cyclicForm p k u x) = ZMod.stdAddChar ((u : ZMod (p ^ k)) * x ^ 2) := by
  rw [cyclicForm]
  simp only [← Nat.cast_pow]
  rw [cexp_div_eq_stdAddChar]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]

noncomputable def zeta9 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)

lemma zeta9_pow_nine : zeta9 ^ 9 = 1 := by
  rw [zeta9, ← Complex.exp_nat_mul]
  have h : ((9 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 9) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma zeta9_pow_eq_one_iff (m : ℕ) : zeta9 ^ m = 1 ↔ 9 ∣ m := by
  constructor
  · intro h
    rw [zeta9, ← Complex.exp_nat_mul] at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hn' : ((m : ℂ) / 9) = (n : ℂ) := by
      have hmul : ((m : ℂ) * (2 * Real.pi * Complex.I / 9))
          = ((m : ℂ) / 9) * (2 * Real.pi * Complex.I) := by ring
      rw [hmul] at hn
      exact mul_right_cancel₀ hpi hn
    have hm : ((m : ℤ) : ℂ) = ((9 * n : ℤ) : ℂ) := by
      push_cast
      linear_combination 9 * hn'
    have hm' : (m : ℤ) = 9 * n := by exact_mod_cast hm
    have hn0 : 0 ≤ n := by omega
    exact ⟨n.toNat, by omega⟩
  · rintro ⟨k, rfl⟩
    rw [pow_mul, zeta9_pow_nine, one_pow]

lemma zeta9_pow_mul_nine (k : ℕ) : zeta9 ^ (9 * k) = 1 :=
  (zeta9_pow_eq_one_iff (9 * k)).mpr ⟨k, rfl⟩

lemma zeta9_pow_mul_9 (a : ℕ) : zeta9 ^ (a * 9) = 1 := by
  rw [show a * 9 = 9 * a by ring, zeta9_pow_mul_nine]

lemma zeta9_pow_mul_16 (a : ℕ) : zeta9 ^ (a * 16) = zeta9 ^ (a * 7) := by
  have h : a * 16 = 9 * a + a * 7 := by ring
  rw [h, pow_add, zeta9_pow_mul_nine, one_mul]

lemma zeta9_pow_mul_25 (a : ℕ) : zeta9 ^ (a * 25) = zeta9 ^ (a * 7) := by
  have h : a * 25 = 9 * (2 * a) + a * 7 := by ring
  rw [h, pow_add, zeta9_pow_mul_nine, one_mul]

lemma zeta9_pow_mul_36 (a : ℕ) : zeta9 ^ (a * 36) = 1 := by
  have h : a * 36 = 9 * (4 * a) := by ring
  rw [h, zeta9_pow_mul_nine]

lemma zeta9_pow_mul_49 (a : ℕ) : zeta9 ^ (a * 49) = zeta9 ^ (a * 4) := by
  have h : a * 49 = 9 * (5 * a) + a * 4 := by ring
  rw [h, pow_add, zeta9_pow_mul_nine, one_mul]

lemma zeta9_pow_mul_64 (a : ℕ) : zeta9 ^ (a * 64) = zeta9 ^ (a * 1) := by
  have h : a * 64 = 9 * (7 * a) + a * 1 := by ring
  rw [h, pow_add, zeta9_pow_mul_nine, one_mul]

lemma sum_sq_zeta9_eq (a : ℕ) :
    ∑ x : ZMod 9, zeta9 ^ (a * x.val ^ 2)
      = 3 + 2 * (zeta9 ^ a + zeta9 ^ (a * 4) + zeta9 ^ (a * 7)) := by
  change ∑ i : Fin 9, zeta9 ^ (a * (i : ℕ) ^ 2) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => zeta9 ^ (a * i ^ 2)) 9]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [zeta9_pow_mul_9 a, zeta9_pow_mul_16 a, zeta9_pow_mul_25 a,
    zeta9_pow_mul_36 a, zeta9_pow_mul_49 a, zeta9_pow_mul_64 a]
  ring

lemma one_add_zeta9_pow_three_mul (a : ℕ) (ha : ¬ 3 ∣ a) :
    1 + zeta9 ^ (3 * a) + zeta9 ^ (6 * a) = 0 := by
  set w := zeta9 ^ (3 * a)
  have hw3 : w ^ 3 = 1 := by
    show (zeta9 ^ (3 * a)) ^ 3 = 1
    have h : (3 * a) * 3 = 9 * a := by ring
    rw [← pow_mul, h, zeta9_pow_mul_nine]
  have hw : w ≠ 1 := by
    intro h
    have h9 : 9 ∣ 3 * a := (zeta9_pow_eq_one_iff (3 * a)).mp h
    obtain ⟨k, hk⟩ := h9
    exact ha ⟨k, by omega⟩
  have hfac : (w - 1) * (1 + w + w ^ 2) = 0 := by
    have e : (w - 1) * (1 + w + w ^ 2) = w ^ 3 - 1 := by ring
    rw [e, hw3]; ring
  have hzero : 1 + w + w ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw)
  have hw2 : w ^ 2 = zeta9 ^ (6 * a) := by
    show (zeta9 ^ (3 * a)) ^ 2 = zeta9 ^ (6 * a)
    rw [← pow_mul]; congr 1; ring
  simpa [w, hw2] using hzero

lemma sum_sq_zeta9_eq_three (a : ℕ) (ha : ¬ 3 ∣ a) :
    ∑ x : ZMod 9, zeta9 ^ (a * x.val ^ 2) = 3 := by
  rw [sum_sq_zeta9_eq]
  have h := one_add_zeta9_pow_three_mul a ha
  have h4 : zeta9 ^ (a * 4) = zeta9 ^ a * zeta9 ^ (3 * a) := by
    rw [← pow_add]; congr 1; ring
  have h7 : zeta9 ^ (a * 7) = zeta9 ^ a * zeta9 ^ (6 * a) := by
    rw [← pow_add]; congr 1; ring
  rw [h4, h7]
  linear_combination (2 * zeta9 ^ a) * h

lemma nsmul_cyclicForm (n : ℕ) (u : ℤ) (x : ZMod 9) :
    n • cyclicForm 3 2 u x = cyclicForm 3 2 ((n : ℤ) * u) x := by
  unfold cyclicForm
  rw [QZ.nsmul_coe_div]
  congr 1
  push_cast
  ring

lemma stdAddChar_mul_sq_eq (a x : ZMod 9) :
    ZMod.stdAddChar (a * x ^ 2) = zeta9 ^ (a.val * x.val ^ 2) := by
  have ha : a = (a.val : ZMod 9) := (ZMod.natCast_zmod_val a).symm
  have hx : x = (x.val : ZMod 9) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [ha, hx]
  have hcast : (((a.val * x.val ^ 2 : ℕ) : ℤ) : ZMod 9)
      = ((a.val : ZMod 9) * (x.val : ZMod 9) ^ 2) := by
    push_cast
    ring
  rw [← hcast, ZMod.stdAddChar_coe]
  rw [zeta9, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sum_stdAddChar_mul_sq_three (a : ZMod 9) (ha : ¬ 3 ∣ a.val) :
    ∑ x : ZMod 9, ZMod.stdAddChar (a * x ^ 2) = 3 := by
  have h : ∀ x : ZMod 9, ZMod.stdAddChar (a * x ^ 2) = zeta9 ^ (a.val * x.val ^ 2) :=
    fun x => stdAddChar_mul_sq_eq a x
  simp only [h]
  exact sum_sq_zeta9_eq_three a.val ha

lemma tau2pow_cyclicForm_three_two (j : ℕ) (u : ℤ) :
    tau2pow j (cyclicForm 3 2 u) =
      ∑ x : ZMod 9, ZMod.stdAddChar ((((2 : ℤ) ^ j * u : ℤ) : ZMod 9) * x ^ 2) := by
  unfold tau2pow
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [nsmul_cyclicForm]
  rw [cexp_cyclicForm]
  congr 1

theorem hasSigma_Oform_three_two (u : ℤ) (hu : ¬ (3 : ℤ) ∣ u) (j : ℕ) :
    HasSigma j (cyclicForm 3 2 u) 0 := by
  refine ⟨3, by norm_num, ?_⟩
  rw [tau2pow_cyclicForm_three_two]
  rw [ZMod.val_zero, pow_zero, mul_one]
  set a : ZMod 9 := (((2 : ℤ) ^ j * u : ℤ) : ZMod 9)
  have hval : ¬ 3 ∣ a.val := by
    intro h3
    have h3z : (3 : ℤ) ∣ (a.val : ℤ) := by exact_mod_cast h3
    have hmod : (a.val : ℤ) = ((2 : ℤ) ^ j * u) % 9 := by
      simpa [a] using ZMod.val_intCast ((2 : ℤ) ^ j * u) (n := 9)
    rw [hmod] at h3z
    have hprod : (3 : ℤ) ∣ (2 : ℤ) ^ j * u := by
      have h1 : (3 : ℤ) ∣ 9 * (((2 : ℤ) ^ j * u) / 9) :=
        dvd_mul_of_dvd_left (by norm_num) _
      have h2 : (3 : ℤ) ∣ 9 * (((2 : ℤ) ^ j * u) / 9) + ((2 : ℤ) ^ j * u) % 9 :=
        dvd_add h1 h3z
      rwa [Int.mul_ediv_add_emod] at h2
    rcases Int.Prime.dvd_mul' Nat.prime_three hprod with h32 | hu'
    · have := Int.Prime.dvd_pow' Nat.prime_three h32
      norm_num at this
    · exact hu hu'
  exact sum_stdAddChar_mul_sq_three a hval

theorem hasSigma_O321 (j : ℕ) : HasSigma j (cyclicForm 3 2 1) 0 :=
  hasSigma_Oform_three_two 1 (by norm_num) j

theorem hasSigma_O322 (j : ℕ) : HasSigma j (cyclicForm 3 2 2) 0 :=
  hasSigma_Oform_three_two 2 (by norm_num) j

theorem sigma_zero_O321_O322 :
    (∀ j : ℕ, HasSigma j (cyclicForm 3 2 1) 0) ∧
      (∀ j : ℕ, HasSigma j (cyclicForm 3 2 2) 0) :=
  ⟨hasSigma_O321, hasSigma_O322⟩


/-! ## Paper A §7 completeness, remaining clauses: metabolic and non-isometric -/

def polar {A : Type*} [AddCommGroup A] (q : A → QZ) (x y : A) : QZ := q (x + y) - q x - q y

def Isometric {A B : Type*} [AddCommGroup A] [AddCommGroup B] (q : A → QZ) (q' : B → QZ) : Prop :=
  ∃ e : A ≃+ B, ∀ x, q' (e x) = q x

def IsLagrangian {A : Type*} [AddCommGroup A] (q : A → QZ) (L : AddSubgroup A) : Prop :=
  (∀ x ∈ L, q x = 0) ∧ (∀ x ∈ L, ∀ y ∈ L, polar q x y = 0) ∧
    (∀ x : A, (∀ y ∈ L, polar q x y = 0) → x ∈ L)

def IsMetabolic {A : Type*} [AddCommGroup A] (q : A → QZ) : Prop :=
  ∃ L : AddSubgroup A, IsLagrangian q L

lemma int_cast_QZ_eq_zero' (k : ℤ) : ((k : ℝ) : QZ) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

lemma QZ.coe_eq_iff (a b : ℝ) : ((a : QZ) = (b : QZ)) ↔ ∃ m : ℤ, (m : ℝ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

/-- Equality in `QZ` of rationals with common denominator `n ≠ 0` is congruence mod `n`. -/
lemma QZ.coe_div_eq_iff {a b : ℤ} {n : ℕ} (hn : n ≠ 0) :
    (((a : ℝ) / n : ℝ) : QZ) = (((b : ℝ) / n : ℝ) : QZ) ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [QZ.coe_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hR : (a : ℝ) - (b : ℝ) = (m : ℝ) * (n : ℝ) := by
      field_simp [hnR] at hm
      linarith
    have hZ : a - b = m * (n : ℤ) := by exact_mod_cast hR
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨-m, by linarith⟩
  · intro h
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨-t, ?_⟩
    have hZ : a - b = (-t) * (n : ℤ) := by
      have : (b : ℤ) - a = (n : ℤ) * t := ht
      linarith
    have hR : (a : ℝ) - (b : ℝ) = ((-t : ℤ) : ℝ) * (n : ℝ) := by exact_mod_cast hZ
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnR]
    linarith

/-- The pol` of `cyclicForm p k u` is `2 u x y / p^k`. -/
lemma polar_cyclicForm (p k : ℕ) (hp : p.Prime) (u : ℤ) (x y : ZMod (p ^ k)) :
    polar (cyclicForm p k u) x y =
      (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ k) : QZ) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hn : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hnR : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  -- representative bookkeeping
  have hS0 : (x + y).val = (x.val + y.val) % (p ^ k) := ZMod.val_add x y
  have hdm : (p ^ k) * ((x.val + y.val) / (p ^ k)) + (x.val + y.val) % (p ^ k) = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) (p ^ k)
  have hS : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ)
      - ((x.val + y.val) / (p ^ k) : ℕ) * (p ^ k : ℤ) := by
    have hval : (x + y).val + (p ^ k) * ((x.val + y.val) / (p ^ k)) = x.val + y.val := by
      rw [hS0, add_comm]; exact hdm
    have hvalZ : ((x + y).val : ℤ) + (p ^ k : ℤ) * (((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
        = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast hval
    linarith
  -- reduce to the integer identity
  have h1 : polar (cyclicForm p k u) x y =
      (((((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))
        - (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))
        - (((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ) / ((p : ℝ) ^ k))) : QZ) := by
    simp only [polar, cyclicForm]
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub]
  rw [h1, QZ.coe_eq_iff]
  refine ⟨u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ) * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)), ?_⟩
  have hX : ((x.val : ℤ) : ℝ) = (x.val : ℝ) := by push_cast; rfl
  have key : (u : ℤ) * ((x + y).val : ℤ) ^ 2 - u * (x.val : ℤ) ^ 2 - u * (y.val : ℤ) ^ 2
      = 2 * u * (x.val : ℤ) * (y.val : ℤ)
        + (p ^ k : ℤ) * (u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ))) := by
    rw [hS]; ring
  have keyR : (u : ℝ) * (((x + y).val : ℤ) : ℝ) ^ 2 - u * ((x.val : ℤ) : ℝ) ^ 2
      - u * ((y.val : ℤ) : ℝ) ^ 2
      = 2 * u * ((x.val : ℤ) : ℝ) * ((y.val : ℤ) : ℝ)
        + ((p : ℝ) ^ k) * ((u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast key
  have e1 : (((u * ((x + y).val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * (((x + y).val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e2 : (((u * (x.val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * ((x.val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e3 : (((u * (y.val : ℤ) ^ 2 : ℤ) : ℝ)) = (u : ℝ) * ((y.val : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  have e4 : (((2 * u * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℝ))
      = 2 * (u : ℝ) * ((x.val : ℕ) : ℝ) * ((y.val : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1, e2, e3, e4]
  have keyR' : (u : ℝ) * (((x + y).val : ℕ) : ℝ) ^ 2 - (u : ℝ) * ((x.val : ℕ) : ℝ) ^ 2
      - (u : ℝ) * ((y.val : ℕ) : ℝ) ^ 2
      = 2 * (u : ℝ) * ((x.val : ℕ) : ℝ) * ((y.val : ℕ) : ℝ)
        + ((p : ℝ) ^ k) * (u * (-((x.val + y.val) / (p ^ k) : ℕ) : ℤ)
            * (((x + y).val : ℤ) + (x.val : ℤ) + (y.val : ℤ)) : ℝ) := by
    exact_mod_cast key
  field_simp
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] at keyR' ⊢
  linarith [keyR']




lemma QZ.coe_div_pow_eq_iff {p K : ℕ} (hp : p.Prime) {a b : ℤ} :
    ((((a : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) =
        ((((b : ℝ) / ((p : ℝ) ^ K)) : ℝ) : QZ) ↔
      (a : ZMod (p ^ K)) = (b : ZMod (p ^ K)) := by
  have hn : p ^ K ≠ 0 := pow_ne_zero K hp.ne_zero
  have hcast : ((p : ℝ) ^ K) = ((p ^ K : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  exact QZ.coe_div_eq_iff hn

def L9 : AddSubgroup (ZMod 9) where
  carrier := {x | 3 ∣ x.val}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [ZMod.val_add]
    have h : (x.val + y.val) % 9 % 3 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), Nat.add_mod,
        Nat.dvd_iff_mod_eq_zero.mp hx, Nat.dvd_iff_mod_eq_zero.mp hy]
    exact Nat.dvd_of_mod_eq_zero h
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have hneg : -x = (8 : ZMod 9) * x := by
      have h8 : (8 : ZMod 9) = -1 := by decide
      rw [h8]; ring
    rw [hneg, ZMod.val_mul]
    have h : 8 * x.val % 9 % 3 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), Nat.mul_mod,
        Nat.dvd_iff_mod_eq_zero.mp hx]
    exact Nat.dvd_of_mod_eq_zero h

@[simp] lemma mem_L9_iff (x : ZMod 9) : x ∈ L9 ↔ 3 ∣ x.val := Iff.rfl

lemma cyclicForm_three_two_eq_zero_of_mem_L9 (u : ℤ) {x : ZMod 9} (hx : x ∈ L9) :
    cyclicForm 3 2 u x = 0 := by
  have h3 : 3 ∣ x.val := hx
  obtain ⟨m, hm⟩ := h3
  unfold cyclicForm
  have hnum : (u * (x.val : ℤ) ^ 2 : ℤ) = (u * (m : ℤ) ^ 2) * 9 := by
    rw [hm]; push_cast; ring
  rw [hnum]
  rw [AddCircle.coe_eq_zero_iff (p := (1 : ℝ))]
  refine ⟨u * (m : ℤ) ^ 2, ?_⟩
  push_cast
  norm_num

lemma mem_L9_of_forall_polar (u : ℤ) (hu : ¬ (3 : ℤ) ∣ u) {x : ZMod 9}
    (h : ∀ y ∈ L9, polar (cyclicForm 3 2 u) x y = 0) : x ∈ L9 := by
  have h3mem : (3 : ZMod 9) ∈ L9 := by
    change 3 ∣ (ZMod.val 3)
    decide
  have h0 := h 3 h3mem
  rw [polar_cyclicForm 3 2 (by decide : Nat.Prime 3) u x 3] at h0
  have hval3 : (3 : ZMod 9).val = 3 := by decide
  rw [hval3] at h0
  have hz : ((2 * u * (x.val : ℤ) * 3 : ℤ) : ZMod 9) = 0 := by
    have h0' := (QZ.coe_div_pow_eq_iff (p := 3) (K := 2) (by decide : Nat.Prime 3)
      (a := 2 * u * (x.val : ℤ) * 3) (b := 0)).mp (by simpa using h0)
    simpa using h0'
  have hdvd : (9 : ℤ) ∣ 2 * u * (x.val : ℤ) * 3 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hz
  have hdvd6 : (9 : ℤ) ∣ 6 * (u * (x.val : ℤ)) := by
    have : (2 * u * (x.val : ℤ) * 3 : ℤ) = 6 * (u * (x.val : ℤ)) := by ring
    rwa [this] at hdvd
  have hdvd3 : (3 : ℤ) ∣ 2 * u * (x.val : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd6
    exact ⟨k, by linarith⟩
  have hdvd3' : (3 : ℤ) ∣ (2 * u) * (x.val : ℤ) := by
    simpa [mul_assoc] using hdvd3
  rcases Int.Prime.dvd_mul' Nat.prime_three hdvd3' with h2u | hx
  · rcases Int.Prime.dvd_mul' Nat.prime_three (by simpa using h2u : (3 : ℤ) ∣ 2 * u) with h2 | hu3
    · norm_num at h2
    · exact absurd hu3 hu
  · exact_mod_cast hx

theorem isLagrangian_L9 (u : ℤ) (hu : ¬ (3 : ℤ) ∣ u) :
    IsLagrangian (cyclicForm 3 2 u) L9 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact cyclicForm_three_two_eq_zero_of_mem_L9 u hx
  · intro x hx y hy
    unfold polar
    rw [cyclicForm_three_two_eq_zero_of_mem_L9 u (L9.add_mem hx hy),
      cyclicForm_three_two_eq_zero_of_mem_L9 u hx,
      cyclicForm_three_two_eq_zero_of_mem_L9 u hy]
    simp
  · intro x hx
    exact mem_L9_of_forall_polar u hu hx

theorem isMetabolic_O321 : IsMetabolic (cyclicForm 3 2 1) :=
  ⟨L9, isLagrangian_L9 1 (by norm_num)⟩

theorem isMetabolic_O322 : IsMetabolic (cyclicForm 3 2 2) :=
  ⟨L9, isLagrangian_L9 2 (by norm_num)⟩

theorem not_isometric_O321_O322 :
    ¬ Isometric (cyclicForm 3 2 1) (cyclicForm 3 2 2) := by
  rintro ⟨e, he⟩
  set c : ZMod 9 := e 1 with hc
  have he_apply : ∀ x : ZMod 9, e x = x * c := by
    intro x
    have hx : x = (x.val : ℕ) • (1 : ZMod 9) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx]
    rw [map_nsmul, hc]
    simp only [nsmul_eq_mul]
    rw [ZMod.natCast_zmod_val]
  have hc_unit : ¬ 3 ∣ c.val := by
    intro h3
    obtain ⟨k, hk⟩ := h3
    have hc0 : (3 : ZMod 9) * c = 0 := by
      have hc' : c = (k : ZMod 9) * 3 := by
        rw [← ZMod.natCast_zmod_val c, hk]
        push_cast; ring
      rw [hc']
      have h33 : (3 : ZMod 9) * 3 = 0 := by decide
      calc (3 : ZMod 9) * ((k : ZMod 9) * 3) = (k : ZMod 9) * ((3 : ZMod 9) * 3) := by ring
        _ = 0 := by rw [h33, mul_zero]
    have h30 : e 3 = e 0 := by
      rw [he_apply 3, he_apply 0, zero_mul]
      exact hc0
    have h3zero : (3 : ZMod 9) = 0 := e.injective h30
    exact absurd h3zero (by decide)
  have h1 := he 1
  rw [he_apply 1, one_mul] at h1
  have hq : ((2 * (c.val : ℤ) ^ 2 : ℤ) : ZMod 9)
      = ((1 * ((1 : ZMod 9).val : ℤ) ^ 2 : ℤ) : ZMod 9) := by
    unfold cyclicForm at h1
    have h1' : ((((2 * (c.val : ℤ) ^ 2 : ℤ) : ℝ) / ((3 : ℝ) ^ 2)) : QZ)
        = ((((1 * ((1 : ZMod 9).val : ℤ) ^ 2 : ℤ) : ℝ) / ((3 : ℝ) ^ 2)) : QZ) := by
      simpa using h1
    have := (QZ.coe_div_pow_eq_iff (p := 3) (K := 2) (by decide : Nat.Prime 3)
      (a := 2 * (c.val : ℤ) ^ 2) (b := 1 * ((1 : ZMod 9).val : ℤ) ^ 2)).mp h1'
    simpa using this
  have hq' : ((2 * (c.val : ℤ) ^ 2 : ℤ) : ZMod 9) = 1 := by
    simpa using hq
  have hmod : (2 * (c.val : ℤ) ^ 2) % 9 = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff' (2 * (c.val : ℤ) ^ 2) 1 9).mp hq'
    simpa using h
  have hlt : c.val < 9 := ZMod.val_lt c
  interval_cases c.val <;> norm_num at hmod

/-- **Paper A §7 completeness clause** (self-contained): `O(3,2,1)` and `O(3,2,2)`
on `ℤ/9` are non-isometric metabolic forms with `σ_k = 0` for all `k ≥ 0`. -/
theorem audit_O321_O322_completeness :
    ¬ Isometric (cyclicForm 3 2 1) (cyclicForm 3 2 2) ∧
      IsMetabolic (cyclicForm 3 2 1) ∧ IsMetabolic (cyclicForm 3 2 2) ∧
      (∀ k : ℕ, HasSigma k (cyclicForm 3 2 1) 0) ∧
      (∀ k : ℕ, HasSigma k (cyclicForm 3 2 2) 0) :=
  ⟨not_isometric_O321_O322, isMetabolic_O321, isMetabolic_O322,
    hasSigma_O321, hasSigma_O322⟩

#print axioms PaperA.hasSigma_Oform_three_two
#print axioms PaperA.hasSigma_O321
#print axioms PaperA.hasSigma_O322
#print axioms PaperA.sigma_zero_O321_O322
#print axioms PaperA.isLagrangian_L9
#print axioms PaperA.isMetabolic_O321
#print axioms PaperA.isMetabolic_O322
#print axioms PaperA.not_isometric_O321_O322
#print axioms PaperA.audit_O321_O322_completeness

end PaperA
