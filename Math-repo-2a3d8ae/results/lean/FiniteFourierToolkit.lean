import Mathlib

/-!
# Finite Fourier analysis toolkit

Self-contained development of Fourier analysis on `ZMod N` (and finite abelian groups)
over `ℂ`: orthogonality of characters, Fourier inversion, Parseval/Plancherel,
convolution theorem, finite Poisson summation, and the circulant-operator eigenvector
theorem with the cyclic Laplacian eigenvalue formula.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset

namespace FourierToolkit

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## Characters of `ZMod N` -/

lemma star_stdAddChar (x : ZMod N) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change star ((ZMod.toCircle x : Circle) : ℂ) = ((ZMod.toCircle (-x) : Circle) : ℂ)
  rw [show ZMod.toCircle (-x) = (ZMod.toCircle x)⁻¹ from AddChar.map_neg_eq_inv _ x]
  rw [Complex.star_def, Circle.coe_inv_eq_conj]

lemma mulShift_stdAddChar_eq_zero_iff (t : ZMod N) :
    (ZMod.stdAddChar.mulShift t = 0) ↔ t = 0 := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (1 : ZMod N)
    simp only [AddChar.mulShift_apply, mul_one, AddChar.zero_apply] at h1
    exact ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
  · intro ht
    ext j
    simp [ht]

lemma sum_stdAddChar_mul (t : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (j * t) =
      if t = 0 then (Fintype.card (ZMod N) : ℂ) else 0 := by
  classical
  have h := AddChar.sum_eq_ite (ZMod.stdAddChar.mulShift t)
  have h0 : (ZMod.stdAddChar.mulShift t = 0) ↔ t = 0 := mulShift_stdAddChar_eq_zero_iff t
  have hcard : Fintype.card (ZMod N) = N := ZMod.card N
  rw [hcard]
  -- rewrite summand and condition
  simpa [AddChar.mulShift_apply, mul_comm, h0] using h

lemma sum_stdAddChar_mul_left (j : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (j * k) =
      if j = 0 then (N : ℂ) else 0 := by
  simpa [mul_comm] using (sum_stdAddChar_mul (N := N) j)

/-- Orthogonality of characters of `ZMod N`. -/
lemma char_orthogonal (k l : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (j * k) * star (ZMod.stdAddChar (j * l)) =
      if k = l then (N : ℂ) else 0 := by
  have h : ∀ j : ZMod N,
      ZMod.stdAddChar (j * k) * star (ZMod.stdAddChar (j * l)) =
        ZMod.stdAddChar (j * (k - l)) := by
    intro j
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h, sum_stdAddChar_mul]
  simp [sub_eq_zero]

lemma sum_stdAddChar_neg_mul (t : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (-(j * t)) =
      if t = 0 then (N : ℂ) else 0 := by
  have h : ∀ j : ZMod N, ZMod.stdAddChar (-(j * t)) =
      star (ZMod.stdAddChar (j * t)) := by
    intro j
    rw [star_stdAddChar]
  simp_rw [h, ← star_sum, sum_stdAddChar_mul]
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht]

/-! ## Basic DFT identities for `ZMod N` -/

lemma dft_apply_stdAddChar (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft f k = ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * f j := by
  rw [ZMod.dft_apply]
  simp [smul_eq_mul]

lemma dft_neg_apply (f : ZMod N → ℂ) (j : ZMod N) :
    ZMod.dft (ZMod.dft f) j = (N : ℂ) * f (-j) := by
  have h := congr_fun (ZMod.dft_dft f) j
  simpa [nsmul_eq_mul] using h

lemma dft_dft_neg (f : ZMod N → ℂ) (j : ZMod N) :
    ZMod.dft (ZMod.dft f) (-j) = (N : ℂ) * f j := by
  rw [dft_neg_apply, neg_neg]

lemma dft_inversion (f : ZMod N → ℂ) (j : ZMod N) :
    f j = (N : ℂ)⁻¹ * ZMod.dft (ZMod.dft f) (-j) := by
  rw [dft_dft_neg]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

lemma dft_inversion' (f : ZMod N → ℂ) (j : ZMod N) :
    f j = (N : ℂ)⁻¹ * ∑ k : ZMod N,
      ZMod.stdAddChar (j * k) * ZMod.dft f k := by
  rw [dft_inversion f j, dft_apply_stdAddChar]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  congr 1
  ring_nf

lemma sum_dft_eq (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ZMod.dft f k = (N : ℂ) * f 0 := by
  simp_rw [dft_apply_stdAddChar]
  rw [Finset.sum_comm]
  have h : ∀ j : ZMod N,
      ∑ k : ZMod N, ZMod.stdAddChar (-(j * k)) * f j =
        f j * (∑ k : ZMod N, ZMod.stdAddChar (-(j * k))) := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    ring
  simp_rw [h]
  have hinner : ∀ j : ZMod N,
      (∑ k : ZMod N, ZMod.stdAddChar (-(j * k))) =
        if j = 0 then (N : ℂ) else 0 := by
    intro j
    have := sum_stdAddChar_neg_mul (N := N) j
    -- note -(j*k) = j*(-k)
    simpa [mul_comm, mul_neg] using this
  simp_rw [hinner]
  simp [mul_comm]

/-! ## Parseval / Plancherel -/

lemma dft_parseval (f g : ZMod N → ℂ) :
    ∑ k : ZMod N, ZMod.dft f k * star (ZMod.dft g k) =
      (N : ℂ) * ∑ j : ZMod N, f j * star (g j) := by
  have hstar : ∀ k : ZMod N, star (ZMod.dft g k) =
      ∑ j : ZMod N, ZMod.stdAddChar (j * k) * star (g j) := by
    intro k
    rw [dft_apply_stdAddChar, star_sum]
    refine Finset.sum_congr rfl ?_
    intro j hk
    rw [star_mul, star_stdAddChar, neg_neg]
    ring
  simp_rw [hstar, dft_apply_stdAddChar]
  -- expand product of sums
  have hexpand : ∀ k : ZMod N,
      (∑ i : ZMod N, ZMod.stdAddChar (-(i * k)) * f i) *
        (∑ j : ZMod N, ZMod.stdAddChar (j * k) * star (g j)) =
      ∑ i : ZMod N, ∑ j : ZMod N,
        ZMod.stdAddChar (-(i * k)) * f i *
          (ZMod.stdAddChar (j * k) * star (g j)) := by
    intro k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  -- move sums: now ∑ i, ∑ k, ∑ j
  have hswap : ∀ i : ZMod N,
      ∑ k : ZMod N, ∑ j : ZMod N,
        ZMod.stdAddChar (-(i * k)) * f i *
          (ZMod.stdAddChar (j * k) * star (g j)) =
      ∑ j : ZMod N, ∑ k : ZMod N,
        ZMod.stdAddChar (-(i * k)) * f i *
          (ZMod.stdAddChar (j * k) * star (g j)) := by
    intro i
    rw [Finset.sum_comm]
  simp_rw [hswap]
  -- now for each i,j, inner sum over k gives N if i=j else 0
  have hinner : ∀ i j : ZMod N,
      (∑ k : ZMod N, ZMod.stdAddChar (-(i * k)) * f i *
          (ZMod.stdAddChar (j * k) * star (g j))) =
        f i * star (g j) *
          (∑ k : ZMod N, ZMod.stdAddChar ((j - i) * k)) := by
    intro i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hchar : ZMod.stdAddChar (-(i * k)) * ZMod.stdAddChar (j * k) =
        ZMod.stdAddChar ((j - i) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      ZMod.stdAddChar (-(i * k)) * f i * (ZMod.stdAddChar (j * k) * star (g j))
          = (ZMod.stdAddChar (-(i * k)) * ZMod.stdAddChar (j * k)) * (f i * star (g j)) := by ring
      _ = ZMod.stdAddChar ((j - i) * k) * (f i * star (g j)) := by rw [hchar]
      _ = f i * star (g j) * ZMod.stdAddChar ((j - i) * k) := by ring
  simp_rw [hinner]
  have hsumij : ∀ i j : ZMod N,
      (∑ k : ZMod N, ZMod.stdAddChar ((j - i) * k)) =
        if j - i = 0 then (N : ℂ) else 0 := by
    intro i j
    exact sum_stdAddChar_mul_left (N := N) (j - i)
  simp_rw [hsumij]
  have hinner2 : ∀ i : ZMod N,
      (∑ j : ZMod N, f i * star (g j) * (if j - i = 0 then (N : ℂ) else 0)) =
        (N : ℂ) * (f i * star (g i)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j hj hji
      have hne : j - i ≠ 0 := sub_ne_zero.mpr hji
      simp [hne]
    · intro hi
      simp at hi
  simp_rw [hinner2]
  rw [← Finset.mul_sum]


lemma dft_parseval_normSq (f : ZMod N → ℂ) :
    ∑ k : ZMod N, Complex.normSq (ZMod.dft f k) =
      (N : ℝ) * ∑ j : ZMod N, Complex.normSq (f j) := by
  have h := dft_parseval f f
  have hstar : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj]
  have h1 : ((∑ k : ZMod N, Complex.normSq (ZMod.dft f k) : ℝ) : ℂ) =
      (((N : ℝ) * ∑ j : ZMod N, Complex.normSq (f j) : ℝ) : ℂ) := by
    push_cast
    simp_rw [← hstar]
    exact h
  exact_mod_cast h1

/-! ## Convolution and diagonalisation of circulant operators -/

/-- Cyclic convolution on `ZMod N`. -/
noncomputable def conv (f g : ZMod N → ℂ) : ZMod N → ℂ :=
  fun j => ∑ x : ZMod N, f x * g (j - x)

lemma dft_conv (f g : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (conv f g) k = ZMod.dft f k * ZMod.dft g k := by
  rw [dft_apply_stdAddChar]
  simp_rw [conv]
  rw [dft_apply_stdAddChar, dft_apply_stdAddChar]
  calc
    (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * ∑ x : ZMod N, f x * g (j - x))
        = ∑ j : ZMod N, ∑ x : ZMod N,
            ZMod.stdAddChar (-(j * k)) * (f x * g (j - x)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [Finset.mul_sum]
    _ = ∑ x : ZMod N, ∑ j : ZMod N,
            ZMod.stdAddChar (-(j * k)) * (f x * g (j - x)) := Finset.sum_comm
    _ = ∑ x : ZMod N, ∑ y : ZMod N,
            ZMod.stdAddChar (-((y + x) * k)) * (f x * g y) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          refine (Fintype.sum_equiv (Equiv.addRight x)
            (fun y : ZMod N => ZMod.stdAddChar (-((y + x) * k)) * (f x * g y))
            (fun j : ZMod N => ZMod.stdAddChar (-(j * k)) * (f x * g (j - x))) ?_).symm
          intro y
          simp [Equiv.addRight]
    _ = ∑ x : ZMod N, ∑ y : ZMod N,
            ZMod.stdAddChar (-(x * k)) * f x * (ZMod.stdAddChar (-(y * k)) * g y) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          refine Finset.sum_congr rfl ?_
          intro y hy
          have hchar : ZMod.stdAddChar (-((y + x) * k)) =
              ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (-(y * k)) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            ring
          rw [hchar]
          ring
    _ = (∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * f x) *
          (∑ y : ZMod N, ZMod.stdAddChar (-(y * k)) * g y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.mul_sum]

/-- The `k`-th character of `ZMod N` as a function. -/
noncomputable def charFun (k : ZMod N) : ZMod N → ℂ :=
  fun j => ZMod.stdAddChar (j * k)

lemma dft_shift (f : ZMod N → ℂ) (a k : ZMod N) :
    ZMod.dft (fun j => f (j - a)) k =
      ZMod.stdAddChar (-(a * k)) * ZMod.dft f k := by
  rw [dft_apply_stdAddChar, dft_apply_stdAddChar]
  have hsum : ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * f (j - a) =
      ∑ y : ZMod N, ZMod.stdAddChar (-((y + a) * k)) * f y := by
    refine (Fintype.sum_equiv (Equiv.addRight a)
      (fun y : ZMod N => ZMod.stdAddChar (-((y + a) * k)) * f y)
      (fun j : ZMod N => ZMod.stdAddChar (-(j * k)) * f (j - a)) ?_).symm
    intro y
    simp [Equiv.addRight]
  rw [hsum]
  have hchar : ∀ y : ZMod N, ZMod.stdAddChar (-((y + a) * k)) =
      ZMod.stdAddChar (-(a * k)) * ZMod.stdAddChar (-(y * k)) := by
    intro y
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hchar]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y hy
  ring

lemma dft_modulate (f : ZMod N → ℂ) (a k : ZMod N) :
    ZMod.dft (fun j => ZMod.stdAddChar (j * a) * f j) k =
      ZMod.dft f (k - a) := by
  rw [dft_apply_stdAddChar, dft_apply_stdAddChar]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hchar : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * a) =
      ZMod.stdAddChar (-(j * (k - a))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    ZMod.stdAddChar (-(j * k)) * (ZMod.stdAddChar (j * a) * f j)
        = (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * a)) * f j := by ring
    _ = ZMod.stdAddChar (-(j * (k - a))) * f j := by rw [hchar]

lemma dft_star (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j => star (f j)) k = star (ZMod.dft f (-k)) := by
  rw [dft_apply_stdAddChar, dft_apply_stdAddChar, star_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [star_mul, star_stdAddChar]
  have harg : - -(j * -k) = -(j * k) := by ring
  rw [harg]
  ring

lemma dft_real_star (f : ZMod N → ℂ) (hf : ∀ j, star (f j) = f j) (k : ZMod N) :
    star (ZMod.dft f k) = ZMod.dft f (-k) := by
  have h := dft_star f k
  have hfun : (fun j : ZMod N => star (f j)) = f := by
    funext j; exact hf j
  rw [hfun] at h
  simpa using congrArg star h

/-- Characters are joint eigenvectors of all convolution (circulant) operators. -/
lemma conv_charFun (a : ZMod N → ℂ) (k j : ZMod N) :
    conv a (charFun k) j = ZMod.dft a k * charFun k j := by
  simp only [conv, charFun]
  have hterm : ∀ x : ZMod N,
      a x * ZMod.stdAddChar ((j - x) * k) =
        (ZMod.stdAddChar (-(x * k)) * a x) * ZMod.stdAddChar (j * k) := by
    intro x
    have hchar : ZMod.stdAddChar ((j - x) * k) =
        ZMod.stdAddChar (-(x * k)) * ZMod.stdAddChar (j * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hchar]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  congr 1

/-- The convolution operator as a complex-linear endomorphism of `ZMod N → ℂ`. -/
noncomputable def convLin (a : ZMod N → ℂ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun := conv a
  map_add' f g := by
    funext j
    simp only [conv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext j
    simp only [conv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    ring

lemma convLin_charFun (a : ZMod N → ℂ) (k : ZMod N) :
    convLin a (charFun k) = ZMod.dft a k • charFun k := by
  funext j
  simp [convLin, conv_charFun]

/-! ## General finite abelian groups -/

section FiniteAbelian

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma star_addChar (ψ : AddChar G ℂ) (x : G) : star (ψ x) = ψ (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.star_def]
  exact (Complex.inv_eq_conj (AddChar.norm_apply ψ x)).symm

/-- The (unnormalised) Fourier coefficient of `f` at a character `ψ`. -/
noncomputable def fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * ψ (-x)

/-- The inverse Fourier synthesis. -/
noncomputable def fourierSynthesis (F : AddChar G ℂ → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, F ψ * ψ x

lemma fourierCoeff_add (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (f + g) ψ = fourierCoeff f ψ + fourierCoeff g ψ := by
  simp [fourierCoeff, add_mul, Finset.sum_add_distrib]

lemma fourierCoeff_smul (c : ℂ) (f : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (c • f) ψ = c * fourierCoeff f ψ := by
  simp only [fourierCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  ring

/-- Fourier inversion on a finite abelian group. -/
lemma fourier_inversion (f : G → ℂ) (x : G) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x = f x := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x =
      (Fintype.card G : ℂ) * f x := by
    simp only [fourierCoeff]
    calc
      (∑ ψ : AddChar G ℂ, (∑ y : G, f y * ψ (-y)) * ψ x)
          = ∑ ψ : AddChar G ℂ, ∑ y : G, f y * ψ (-y) * ψ x := by
            refine Finset.sum_congr rfl ?_
            intro ψ hψ
            rw [Finset.sum_mul]
      _ = ∑ y : G, ∑ ψ : AddChar G ℂ, f y * ψ (-y) * ψ x := Finset.sum_comm
      _ = ∑ y : G, f y * ∑ ψ : AddChar G ℂ, ψ (x - y) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro ψ hψ
            have hchar : ψ (-y) * ψ x = ψ (x - y) := by
              rw [← AddChar.map_add_eq_mul]
              congr 1
              abel
            calc
              f y * ψ (-y) * ψ x = f y * (ψ (-y) * ψ x) := by ring
              _ = f y * ψ (x - y) := by rw [hchar]
      _ = ∑ y : G, f y * (if x - y = 0 then (Fintype.card G : ℂ) else 0) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            rw [AddChar.sum_apply_eq_ite (x - y)]
      _ = (Fintype.card G : ℂ) * f x := by
            rw [Finset.sum_eq_single x]
            · simp
              ring
            · intro y hy hxy
              have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
              simp [hne]
            · intro hx
              simp at hx
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Orthogonality of additive characters of a finite abelian group. -/
lemma addChar_orthogonal (ψ χ : AddChar G ℂ) :
    ∑ x : G, ψ x * star (χ x) =
      if ψ = χ then (Fintype.card G : ℂ) else 0 := by
  classical
  have hterm : ∀ x : G, ψ x * star (χ x) = (ψ - χ) x := by
    intro x
    rw [star_addChar]
    rfl
  simp_rw [hterm]
  have hsub : (ψ - χ = 0) ↔ ψ = χ := sub_eq_zero
  rw [AddChar.sum_eq_ite (ψ - χ)]
  simp [hsub]

/-- Parseval / Plancherel identity on a finite abelian group. -/
lemma fourierCoeff_parseval (f g : G → ℂ) :
    ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * star (fourierCoeff g ψ) =
      (Fintype.card G : ℂ) * ∑ x : G, f x * star (g x) := by
  classical
  have hstar : ∀ ψ : AddChar G ℂ, star (fourierCoeff g ψ) =
      ∑ y : G, star (g y) * ψ y := by
    intro ψ
    rw [fourierCoeff, star_sum]
    refine Finset.sum_congr rfl ?_
    intro y hy
    rw [star_mul, star_addChar, neg_neg]
    ring
  simp_rw [hstar, fourierCoeff]
  calc
    (∑ ψ : AddChar G ℂ, (∑ x : G, f x * ψ (-x)) * ∑ y : G, star (g y) * ψ y)
        = ∑ ψ : AddChar G ℂ, ∑ x : G, ∑ y : G,
            f x * star (g y) * (ψ (-x) * ψ y) := by
          refine Finset.sum_congr rfl ?_
          intro ψ hψ
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro y hy
          ring
    _ = ∑ x : G, ∑ y : G, ∑ ψ : AddChar G ℂ,
            f x * star (g y) * (ψ (-x) * ψ y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_comm]
    _ = ∑ x : G, ∑ y : G,
            f x * star (g y) * (if y - x = 0 then (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          refine Finset.sum_congr rfl ?_
          intro y hy
          have hchar : ∀ ψ : AddChar G ℂ, ψ (-x) * ψ y = ψ (y - x) := by
            intro ψ
            rw [← AddChar.map_add_eq_mul]
            congr 1
            abel
          simp_rw [hchar]
          rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite (y - x)]
    _ = (Fintype.card G : ℂ) * ∑ x : G, f x * star (g x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_eq_single x]
          · simp
            ring
          · intro y hy hxy
            have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
            simp [hne]
          · intro hx
            simp at hx

/-- Group convolution on a finite abelian group. -/
noncomputable def gconv (f g : G → ℂ) : G → ℂ :=
  fun x => ∑ y : G, f y * g (x - y)

lemma fourierCoeff_gconv (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (gconv f g) ψ = fourierCoeff f ψ * fourierCoeff g ψ := by
  simp only [fourierCoeff, gconv]
  calc
    (∑ x : G, (∑ y : G, f y * g (x - y)) * ψ (-x))
        = ∑ x : G, ∑ y : G, f y * g (x - y) * ψ (-x) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_mul]
    _ = ∑ y : G, ∑ x : G, f y * g (x - y) * ψ (-x) := Finset.sum_comm
    _ = ∑ y : G, ∑ z : G, f y * g z * ψ (-(z + y)) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          refine (Fintype.sum_equiv (Equiv.addRight y)
            (fun z : G => f y * g z * ψ (-(z + y)))
            (fun x : G => f y * g (x - y) * ψ (-x)) ?_).symm
          intro z
          simp [Equiv.addRight]
    _ = ∑ y : G, ∑ z : G, (f y * ψ (-y)) * (g z * ψ (-z)) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          refine Finset.sum_congr rfl ?_
          intro z hz
          have hchar : ψ (-(z + y)) = ψ (-y) * ψ (-z) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            abel
          rw [hchar]
          ring
    _ = (∑ y : G, f y * ψ (-y)) * (∑ z : G, g z * ψ (-z)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [Finset.mul_sum]

/-- Characters are eigenvectors of convolution operators on any finite abelian group. -/
lemma gconv_addChar (a : G → ℂ) (ψ : AddChar G ℂ) (x : G) :
    gconv a (fun y => ψ y) x = fourierCoeff a ψ * ψ x := by
  simp only [gconv, fourierCoeff]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hchar : ψ (x - y) = ψ (-y) * ψ x := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  rw [hchar]
  ring

/-! ## Finite Poisson summation for subgroups -/

/-- Indicator function of an additive subgroup, as a `ℂ`-valued function. -/
noncomputable def indicatorSubgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)] : G → ℂ :=
  fun x => if x ∈ H then 1 else 0

/-- The annihilator `H^⊥` of a subgroup `H`, as a finset of characters of `G`. -/
noncomputable def subgroupAnnihilator (H : AddSubgroup G) : Finset (AddChar G ℂ) := by
  classical
  exact Finset.univ.filter (fun ψ => ∀ h : H, ψ (h : G) = 1)


lemma sum_subgroup_eq_sum_ite (H : AddSubgroup G) [DecidablePred (· ∈ H)] (f : G → ℂ) :
    ∑ x : G, (if x ∈ H then f x else 0) = ∑ h : H, f (h : G) := by
  classical
  let s : Finset G := (H : Set G).toFinset
  have hmem : ∀ x : G, x ∈ s ↔ x ∈ H := by intro x; simp [s]
  have h1 : ∑ x : G, (if x ∈ H then f x else 0) = ∑ x ∈ s, f x := by
    rw [show (∑ x : G, if x ∈ H then f x else 0)
        = ∑ x ∈ (Finset.univ : Finset G), (if x ∈ H then f x else 0) by simp]
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp [hmem]
  rw [h1, ← Finset.sum_coe_sort s f]
  let e : ↥s ≃ H := Equiv.subtypeEquivRight hmem
  exact Fintype.sum_equiv e (fun i : ↥s => f ↑i) (fun h : H => f ↑h) (fun i => rfl)

lemma fourierCoeff_indicatorSubgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (ψ : AddChar G ℂ) :
    fourierCoeff (indicatorSubgroup H) ψ =
      if (∀ h : H, ψ (h : G) = 1) then (Nat.card H : ℂ) else 0 := by
  classical
  rw [fourierCoeff]
  have hsum : ∑ x : G, indicatorSubgroup H x * ψ (-x) =
      ∑ h : H, ψ (-(h : G)) := by
    have h := sum_subgroup_eq_sum_ite (G := G) H (fun x : G => ψ (-x))
    simpa [indicatorSubgroup] using h
  rw [hsum]
  let χ : AddChar H ℂ := ψ.compAddMonoidHom H.subtype
  have hχ : ∑ h : H, ψ (-(h : G)) = ∑ h : H, χ (-h) := by
    refine Finset.sum_congr rfl ?_
    intro h hh
    rfl
  have hneg : ∑ h : H, χ (-h) = ∑ h : H, χ h := by
    refine Fintype.sum_equiv (Equiv.neg H)
      (fun h : H => χ (-h)) (fun h : H => χ h) ?_
    intro h
    rfl
  rw [hχ, hneg, AddChar.sum_eq_ite χ]
  have hcard : (Nat.card H : ℂ) = (Fintype.card H : ℂ) := by
    rw [Nat.card_eq_fintype_card]
  rw [hcard]
  have hcond : (χ = 0) ↔ (∀ h : H, ψ (h : G) = 1) := by
    constructor
    · intro hzero h
      have := DFunLike.congr_fun hzero h
      simpa [χ] using this
    · intro htriv
      ext h
      simpa [χ] using htriv h
  by_cases htriv : ∀ h : H, ψ (h : G) = 1
  · have hzero : χ = 0 := hcond.mpr htriv
    rw [if_pos hzero, if_pos htriv]
  · have hzero : χ ≠ 0 := fun hz => htriv (hcond.mp hz)
    rw [if_neg hzero, if_neg htriv]

lemma gconv_indicatorSubgroup_zero (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (f : G → ℂ) :
    gconv f (indicatorSubgroup H) 0 = ∑ h : H, f (h : G) := by
  classical
  simp only [gconv, indicatorSubgroup, zero_sub]
  have hmem : ∀ y : G, (-y ∈ H) ↔ (y ∈ H) := by
    intro y
    exact neg_mem_iff
  have hterm : ∀ y : G, f y * (if -y ∈ H then (1 : ℂ) else 0) =
      if y ∈ H then f y else 0 := by
    intro y
    by_cases hy : y ∈ H
    · have hny : -y ∈ H := (hmem y).mpr hy
      simp [hy, hny]
    · have hny : -y ∉ H := mt (hmem y).mp hy
      simp [hy, hny]
  simp_rw [hterm]
  exact sum_subgroup_eq_sum_ite (G := G) H f

/-- Finite Poisson summation for a subgroup of a finite abelian group. -/
lemma poisson_summation_subgroup (H : AddSubgroup G) [DecidablePred (· ∈ H)]
    (f : G → ℂ) :
    ∑ h : H, f (h : G) =
      (Nat.card H : ℂ) / (Nat.card G : ℂ) *
        ∑ ψ ∈ subgroupAnnihilator H, fourierCoeff f ψ := by
  classical
  have hcardH : (Nat.card H : ℂ) = (Fintype.card H : ℂ) := by rw [Nat.card_eq_fintype_card]
  have hcardG' : (Nat.card G : ℂ) = (Fintype.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
  rw [hcardH, hcardG']
  have hcardG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinv := fourier_inversion (gconv f (indicatorSubgroup H)) 0
  have h0 : gconv f (indicatorSubgroup H) 0 = ∑ h : H, f (h : G) :=
    gconv_indicatorSubgroup_zero H f
  have hcalc : ∑ h : H, f (h : G) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * fourierCoeff (indicatorSubgroup H) ψ := by
    rw [← h0, ← hinv]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro ψ hψ
    rw [fourierCoeff_gconv]
    simp
  rw [hcalc]
  simp_rw [fourierCoeff_indicatorSubgroup (G := G) H]
  rw [← hcardH]
  have hfilter : ∑ ψ : AddChar G ℂ,
        fourierCoeff f ψ *
          (if (∀ h : H, ψ (h : G) = 1) then (Nat.card H : ℂ) else 0) =
      (Nat.card H : ℂ) *
        ∑ ψ ∈ subgroupAnnihilator H, fourierCoeff f ψ := by
    have h1 : ∀ ψ : AddChar G ℂ,
        fourierCoeff f ψ *
          (if (∀ h : H, ψ (h : G) = 1) then (Nat.card H : ℂ) else 0) =
        if (∀ h : H, ψ (h : G) = 1) then
          (Nat.card H : ℂ) * fourierCoeff f ψ else 0 := by
      intro ψ
      by_cases hp : ∀ h : H, ψ (h : G) = 1 <;> simp [hp, mul_comm]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    rw [Finset.mul_sum]
    simp [subgroupAnnihilator]
  rw [hfilter, ← mul_assoc, div_eq_mul_inv]
  ring

end FiniteAbelian


/-! ## Circulant diagonalisation expansion and the cycle Laplacian -/

/-- Pointwise Fourier synthesis for a convolution (circulant) operator. -/
lemma conv_expansion (a f : ZMod N → ℂ) (j : ZMod N) :
    conv a f j = (N : ℂ)⁻¹ * ∑ k : ZMod N,
      ZMod.dft a k * ZMod.dft f k * ZMod.stdAddChar (j * k) := by
  have h := dft_inversion' (conv a f) j
  rw [h]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [dft_conv]
  ring

/-- Kronecker delta on `ZMod N`. -/
noncomputable def delta (a : ZMod N) : ZMod N → ℂ :=
  fun x => if x = a then 1 else 0

lemma dft_delta (a k : ZMod N) :
    ZMod.dft (delta a) k = ZMod.stdAddChar (-(a * k)) := by
  rw [dft_apply_stdAddChar]
  simp [delta]

/-- Kernel of the nearest-neighbour cycle Laplacian: `2 δ_0 - δ_1 - δ_{-1}`. -/
noncomputable def lapKernel (N : ℕ) [NeZero N] : ZMod N → ℂ :=
  fun x => (2 : ℂ) * (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) -
    (if x = -1 then 1 else 0)

lemma dft_lapKernel (k : ZMod N) :
    ZMod.dft (lapKernel N) k =
      (2 : ℂ) - ZMod.stdAddChar (-k) - ZMod.stdAddChar k := by
  rw [dft_apply_stdAddChar]
  have hterm : ∀ x : ZMod N,
      ZMod.stdAddChar (-(x * k)) * lapKernel N x =
      (2 : ℂ) * ((if x = 0 then (1 : ℂ) else 0) * ZMod.stdAddChar (-(x * k)))
        - ((if x = 1 then (1 : ℂ) else 0) * ZMod.stdAddChar (-(x * k)))
        - ((if x = -1 then (1 : ℂ) else 0) * ZMod.stdAddChar (-(x * k))) := by
    intro x
    simp only [lapKernel]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma stdAddChar_val (k : ZMod N) :
    ZMod.stdAddChar k =
      Complex.exp (((2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

lemma dft_lapKernel_sin (k : ZMod N) :
    ZMod.dft (lapKernel N) k =
      ((4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [dft_lapKernel]
  have htheta : ZMod.stdAddChar k =
      Complex.exp (((2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℝ) * Complex.I) :=
    stdAddChar_val k
  have hstar : ZMod.stdAddChar (-k) = star (ZMod.stdAddChar k) :=
    (star_stdAddChar k).symm
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (N : ℝ)
  have hstar_exp : star (Complex.exp ((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.star_def, ← Complex.exp_conj ((θ : ℂ) * Complex.I)]
    have hz : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hz, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  calc
    (2 : ℂ) - ZMod.stdAddChar (-k) - ZMod.stdAddChar k
        = (2 : ℂ) - star (Complex.exp ((θ : ℂ) * Complex.I)) -
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [hstar, htheta]
    _ = (2 : ℂ) - ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) -
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
          rw [hstar_exp, Complex.exp_ofReal_mul_I]
    _ = ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
          push_cast
          ring
    _ = ((4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) := by
          congr 1
          have hcos : Real.cos θ =
              Real.cos (2 * (Real.pi * (k.val : ℝ) / (N : ℝ))) := by
            congr 1
            simp [θ]
            ring
          rw [hcos, Real.sin_sq_eq_half_sub]
          ring

/-- The nearest-neighbour cycle graph Laplacian on `ZMod N`. -/
noncomputable def cycleLaplacian (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun j => 2 * f j - f (j + 1) - f (j - 1)

lemma cycleLaplacian_eq_conv (f : ZMod N → ℂ) :
    cycleLaplacian N f = conv (lapKernel N) f := by
  funext j
  simp only [cycleLaplacian, conv, lapKernel]
  have hterm : ∀ x : ZMod N,
      ((2 : ℂ) * (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) -
          (if x = -1 then 1 else 0)) * f (j - x) =
      (2 : ℂ) * ((if x = 0 then (1 : ℂ) else 0) * f (j - x)) -
        ((if x = 1 then (1 : ℂ) else 0) * f (j - x)) -
        ((if x = -1 then (1 : ℂ) else 0) * f (j - x)) := by
    intro x
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
  ring

lemma cycleLaplacian_charFun (k j : ZMod N) :
    cycleLaplacian N (charFun k) j =
      ZMod.dft (lapKernel N) k * charFun k j := by
  rw [cycleLaplacian_eq_conv, conv_charFun]

lemma cycleLaplacian_charFun_sin (k j : ZMod N) :
    cycleLaplacian N (charFun k) j =
      ((4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) * charFun k j := by
  rw [cycleLaplacian_charFun, dft_lapKernel_sin]


lemma dft_cycleLaplacian (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (cycleLaplacian N f) k =
      ((4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        ZMod.dft f k := by
  rw [cycleLaplacian_eq_conv, dft_conv, dft_lapKernel_sin]

lemma cycleLaplacian_expansion (f : ZMod N → ℂ) (j : ZMod N) :
    cycleLaplacian N f j = (N : ℂ)⁻¹ * ∑ k : ZMod N,
      ((4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        ZMod.dft f k * ZMod.stdAddChar (j * k) := by
  rw [cycleLaplacian_eq_conv, conv_expansion]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [dft_lapKernel_sin]

lemma sum_dft_lapKernel (hN : 2 ≤ N) :
    ∑ k : ZMod N, ZMod.dft (lapKernel N) k = (2 * N : ℂ) := by
  rw [sum_dft_eq]
  have h0 : (0 : ZMod N) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod N) = 0 := h.symm
    rw [ZMod.one_eq_zero_iff] at h10
    omega
  have h0neg : (0 : ZMod N) ≠ -1 := by
    intro h
    have hneg : (-1 : ZMod N) = 0 := h.symm
    rw [neg_eq_zero, ZMod.one_eq_zero_iff] at hneg
    omega
  have hk0 : lapKernel N 0 = 2 := by
    simp [lapKernel, h0, h0neg]
  rw [hk0]
  ring

lemma sum_cycle_eigenvalues (hN : 2 ≤ N) :
    ∑ k : ZMod N,
      ((4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) =
        (2 * N : ℂ) := by
  have h := sum_dft_lapKernel (N := N) hN
  simpa [dft_lapKernel_sin] using h

/-- Bridge: the Mathlib DFT on `ZMod N` is the general finite-group Fourier coefficient. -/
lemma dft_eq_fourierCoeff (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft f k = fourierCoeff f (ZMod.stdAddChar.mulShift k) := by
  rw [dft_apply_stdAddChar, fourierCoeff]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [AddChar.mulShift_apply]
  have harg : -(j * k) = k * -j := by ring
  rw [harg]
  ring

/-- Finite Poisson summation, specialised to a subgroup of the cyclic group `ZMod N`. -/
lemma poisson_summation_zmod (H : AddSubgroup (ZMod N)) [DecidablePred (· ∈ H)]
    (f : ZMod N → ℂ) :
    ∑ h : H, f (h : ZMod N) =
      (Nat.card H : ℂ) / (Nat.card (ZMod N) : ℂ) *
        ∑ ψ ∈ subgroupAnnihilator H, fourierCoeff f ψ :=
  poisson_summation_subgroup H f


end

end FourierToolkit

/-! ## Axiom audit -/

#print axioms FourierToolkit.char_orthogonal
#print axioms FourierToolkit.dft_inversion
#print axioms FourierToolkit.dft_inversion'
#print axioms FourierToolkit.sum_dft_eq
#print axioms FourierToolkit.dft_parseval
#print axioms FourierToolkit.dft_parseval_normSq
#print axioms FourierToolkit.dft_conv
#print axioms FourierToolkit.convLin_charFun
#print axioms FourierToolkit.conv_expansion
#print axioms FourierToolkit.dft_cycleLaplacian
#print axioms FourierToolkit.cycleLaplacian_charFun_sin
#print axioms FourierToolkit.cycleLaplacian_expansion
#print axioms FourierToolkit.sum_dft_lapKernel
#print axioms FourierToolkit.sum_cycle_eigenvalues
#print axioms FourierToolkit.fourier_inversion
#print axioms FourierToolkit.addChar_orthogonal
#print axioms FourierToolkit.fourierCoeff_parseval
#print axioms FourierToolkit.fourierCoeff_gconv
#print axioms FourierToolkit.gconv_addChar
#print axioms FourierToolkit.poisson_summation_subgroup
#print axioms FourierToolkit.dft_delta
#print axioms FourierToolkit.dft_lapKernel_sin
#print axioms FourierToolkit.dft_shift
#print axioms FourierToolkit.dft_modulate
#print axioms FourierToolkit.dft_real_star
#print axioms FourierToolkit.dft_eq_fourierCoeff
#print axioms FourierToolkit.poisson_summation_zmod
