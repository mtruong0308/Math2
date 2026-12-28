/-
  Paper A, §6: the carry cocycle and the defect τ — algebraic core.

  This file is self-contained (imports Mathlib only).  It formalises the
  algebraic statements of Paper A §6 (`signature-mod8.tex`, Theorem 6.1
  "Carry" and the algebraic part of Theorem 6.2 "Closed formula and
  locality") for an arbitrary additive commutative monoid `M` equipped with
  an additive map `c : M →+ ZMod 8`.

  In the paper `M` is the isometry monoid of finite metric groups under
  orthogonal sum, and `c` is the Gauss-sum phase `(A,q) ↦ c(A,q) ∈ Z/8`.
  The only property of `M` and `c` used by the carry theorem is that `M`
  is a commutative monoid and `c` is additive (together, for the order-8
  and O1 statements, with surjectivity of `c` and the absence of an
  additive integer lift of `c`, respectively).

  Formalised here:
  * Theorem 6.1(1): for every `s : M → ℤ` with `s ≡ c (mod 8)`, the
    defect `d_s(A,B) = (s(A+B) - s(A) - s(B))/8` is integral, symmetric,
    normalised (when `s 0 = 0`) and satisfies the 2-cocycle identity
    `d_s(A,B) + d_s(A+B,C) = d_s(B,C) + d_s(A,B+C)
      = (s(A+B+C) - s(A) - s(B) - s(C))/8`.
  * Theorem 6.1(3): with `c̄(A) ∈ {0,…,7}` the representative of `c(A)`,
    `q_s(A) = (s(A) - c̄(A))/8` and `ε(a,b) = ⌊(a+b)/8⌋`,
    `d_s(A,B) = δ_{-q_s}(A,B) - c^*ε(A,B)`, `δf(A,B) = f(A)+f(B)-f(A+B)`.
    Consequently the class of `d_s` modulo coboundaries is independent of
    `s` and equals `-[c^*ε]`.
  * The carry class on `Z/8`: `ε` generates `H²(Z/8,Z) ≅ Z/8`; precisely,
    every normalised 2-cocycle on `Z/8` is cohomologous to `k·ε` for some
    `k : ℤ`, and `k·ε` is a coboundary iff `8 ∣ k`.
  * Theorem 6.1(4): `d_s` is a coboundary iff `c` admits an additive integer
    lift `h : M →+ ℤ` with `h ≡ c (mod 8)`; hence O1 ("no additive integer
    lift") gives `[d_s] ≠ 0`.  More generally, `k·d_s` is a coboundary iff
    `k·c` admits an additive integer lift, so O1 rules out `k·d_s` being a
    coboundary for every odd `k`.  The exact-order-8 statement is proved for
    the standard carry class on `Z/8`; the paper's parenthetical derivation
    of the order of `[d_s]` from surjectivity of `c : W_pt → Z/8` alone is
    not a valid general cohomological argument, and the file includes the
    explicit counterexample `M = ℕ`, `c n = n mod 8` where `c` is onto but
    `c^*ε` is a coboundary (`nat_surjective_carry_pullback_coboundary`).
  * Theorem 6.1(2) (conditional form): if `s = s_min` satisfies the two
    bounds `ℓ(A) ≤ s(A) ≤ ℓ(A)+8`, subadditivity `s(A+B) ≤ s(A)+s(B)`,
    then `d_s ≤ 0` and `8 d_s(A,B) ≥ ℓ(A+B) - ℓ(A) - ℓ(B) - 16`
    (`defect_bounds_of_smin_bounds`); if moreover `ℓ(A)+ℓ(B) ≤ ℓ(A+B)`
    then `d_s(A,B) ∈ {-2,-1,0}` (`defect_mem_of_smin_bounds_of_additive_length`).
  * Theorem 6.2 (algebraic part, conditional on the `s_min` case formula of
    Theorem 4.3): for the function `sminFormula(ℓ,c,ε)` determined by
    `(ℓ,c,ε)`, the closed formula for the defect `τ(A)` in terms of
    `(ℓ(A), c(A), ε^+_{ℓ(A)}(A))` (`tauFormula_floor`, `tauFormula_ceil`),
    the `ℓ = 8q+a` residue form (`tauFormula_residue`), its `c = 0` branch
    (`tauFormula_residue_c0`, `tauFormula_residue_c0'`), the relation
    `s_min = ĉ(c) + 8τ` (`sminFormula_eq_cHat_add_eight_tau`) and clause
    (iii) (`deltaFormula_eq`).

  Not formalised (reported as gaps): the existence and concrete values of
  `s_min` (Theorem 4.3 and Nikulin's theorem), the examples showing all
  three values of `d` occur, the `s_min`-specific evaluations of Theorem
  6.1(5), the exact order of `[d_s]` on the actual isometry monoid, and the
  locality/unboundedness/family clauses (i), (ii), (iv), (v) of Theorem 6.2.
-/
import Mathlib

set_option linter.unusedSectionVars false

namespace PaperA

/-! ## §6.1 The defect and Theorem 6.1(1) -/

section Defect

variable {M : Type*} [AddCommMonoid M]

/-- The defect `d_s(A,B) = (s(A+B) - s(A) - s(B)) / 8` of Paper A §6. -/
def defect (s : M → ℤ) (A B : M) : ℤ :=
  (s (A + B) - s A - s B) / 8

/-- The triple defect `(s(A+B+C) - s(A) - s(B) - s(C)) / 8`. -/
def defect3 (s : M → ℤ) (A B C : M) : ℤ :=
  (s (A + B + C) - s A - s B - s C) / 8

lemma eight_dvd_defect_numerator {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A B : M) :
    (8 : ℤ) ∣ s (A + B) - s A - s B := by
  have h : (((s (A + B) - s A - s B : ℤ)) : ZMod 8) = 0 := by
    push_cast
    rw [hs (A + B), hs A, hs B, map_add]
    ring
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h

lemma eight_dvd_defect3_numerator {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A B C : M) :
    (8 : ℤ) ∣ s (A + B + C) - s A - s B - s C := by
  have h : (((s (A + B + C) - s A - s B - s C : ℤ)) : ZMod 8) = 0 := by
    push_cast
    rw [hs (A + B + C), hs A, hs B, hs C, map_add, map_add]
    ring
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h

/-- The defining identity `8 · d_s(A,B) = s(A+B) - s(A) - s(B)`. -/
lemma defect_spec {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A B : M) :
    8 * defect s A B = s (A + B) - s A - s B := by
  unfold defect
  exact Int.mul_ediv_cancel' (eight_dvd_defect_numerator hs A B)

/-- The defining identity `8 · d_3 = s(A+B+C) - s(A) - s(B) - s(C)`. -/
lemma defect3_spec {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A B C : M) :
    8 * defect3 s A B C = s (A + B + C) - s A - s B - s C := by
  unfold defect3
  exact Int.mul_ediv_cancel' (eight_dvd_defect3_numerator hs A B C)

lemma defect_symm (s : M → ℤ) (A B : M) : defect s A B = defect s B A := by
  unfold defect
  rw [add_comm A B]
  ring_nf

/-- Normalisation: `d_s(0,B) = -(s 0)/8`; in particular `d_s(0,B) = 0` when
`s 0 = 0` (as for `s_min` and signature functions). -/
lemma defect_zero_left (s : M → ℤ) (B : M) : defect s 0 B = -(s 0) / 8 := by
  unfold defect
  simp [add_comm]

lemma defect_zero_right (s : M → ℤ) (A : M) : defect s A 0 = -(s 0) / 8 := by
  rw [defect_symm, defect_zero_left]

lemma defect_zero_left_eq_zero {s : M → ℤ} (hs0 : s 0 = 0) (B : M) :
    defect s 0 B = 0 := by
  rw [defect_zero_left, hs0]
  simp

lemma defect_zero_right_eq_zero {s : M → ℤ} (hs0 : s 0 = 0) (A : M) :
    defect s A 0 = 0 := by
  rw [defect_zero_right, hs0]
  simp

/-- **Theorem 6.1(1)** (Paper A §6): the defect of any `s ≡ c (mod 8)` is a
symmetric 2-cocycle: both sides of the cocycle identity equal the triple
defect `(s(A+B+C) - s(A) - s(B) - s(C))/8`. -/
theorem carry_cocycle {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A B C : M) :
    defect s A B + defect s (A + B) C = defect3 s A B C ∧
    defect s B C + defect s A (B + C) = defect3 s A B C := by
  constructor
  · apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
    rw [mul_add, defect_spec hs, defect_spec hs, defect3_spec hs]
    ring
  · apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
    rw [mul_add, defect_spec hs, defect_spec hs, defect3_spec hs, add_assoc]
    ring

end Defect

/-! ## §6.2 The representative `c̄`, `q_s`, `ε`, and Theorem 6.1(3) -/

section Representative

variable {M : Type*} [AddCommMonoid M]

/-- The representative `c̄(A) ∈ {0,…,7}` of `c(A) ∈ Z/8`. -/
def cbar (c : M →+ ZMod 8) (A : M) : ℕ := (c A).val

lemma cbar_lt (c : M →+ ZMod 8) (A : M) : cbar c A < 8 := ZMod.val_lt (c A)

lemma cbar_cast (c : M →+ ZMod 8) (A : M) : (cbar c A : ZMod 8) = c A :=
  ZMod.natCast_zmod_val (c A)

/-- The carry `ε(a,b) = ⌊(a+b)/8⌋` for representatives `a,b ∈ {0,…,7}`. -/
def carryEps (a b : ℕ) : ℤ := ((a + b) / 8 : ℕ)

/-- The standard carry cocycle `ε` on `Z/8`. -/
def carryClass (u v : ZMod 8) : ℤ := carryEps u.val v.val

/-- The relation `c̄(A) + c̄(B) = c̄(A+B) + 8·ε(c̄(A),c̄(B))`. -/
lemma cbar_add_relation (c : M →+ ZMod 8) (A B : M) :
    (cbar c A : ℤ) + cbar c B = cbar c (A + B) + 8 * carryEps (cbar c A) (cbar c B) := by
  have hval : cbar c (A + B) = (cbar c A + cbar c B) % 8 := by
    unfold cbar
    rw [map_add, ZMod.val_add]
  have hdiv : cbar c A + cbar c B = 8 * ((cbar c A + cbar c B) / 8)
      + (cbar c A + cbar c B) % 8 := by
    have h := Nat.div_add_mod (cbar c A + cbar c B) 8
    omega
  have hsum : ((cbar c A : ℤ) + cbar c B) =
      ((cbar c A + cbar c B : ℕ) : ℤ) := by push_cast; ring
  have hdivZ : ((cbar c A + cbar c B : ℕ) : ℤ) =
      8 * (((cbar c A + cbar c B) / 8 : ℕ) : ℤ)
        + (((cbar c A + cbar c B) % 8 : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  have hvalZ : (cbar c (A + B) : ℤ) = (((cbar c A + cbar c B) % 8 : ℕ) : ℤ) := by
    rw [hval]
  unfold carryEps
  rw [hsum, hdivZ, ← hvalZ]
  ring

/-- `q_s(A) = (s(A) - c̄(A))/8`. -/
def qphase (s : M → ℤ) (c : M →+ ZMod 8) (A : M) : ℤ :=
  (s A - (cbar c A : ℤ)) / 8

lemma qphase_spec {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A : M) :
    8 * qphase s c A = s A - (cbar c A : ℤ) := by
  unfold qphase
  apply Int.mul_ediv_cancel'
  have h : (((s A - (cbar c A : ℤ) : ℤ)) : ZMod 8) = 0 := by
    push_cast
    rw [hs A, cbar_cast]
    ring
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h

/-- The coboundary operator `δf(A,B) = f(A) + f(B) - f(A+B)`. -/
def delta (f : M → ℤ) (A B : M) : ℤ := f A + f B - f (A + B)

/-- The pullback `c^*ε` of the standard carry class to `M`. -/
def pullbackEps (c : M →+ ZMod 8) (A B : M) : ℤ := carryClass (c A) (c B)

/-- **Theorem 6.1(3)** (Paper A §6): with `q_s(A) = (s(A) - c̄(A))/8` and
`ε(a,b) = ⌊(a+b)/8⌋`, `d_s = δ_{-q_s} - c^*ε`. -/
theorem defect_eq_delta_neg_qphase_sub_pullback {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (A B : M) :
    defect s A B = delta (fun X => - qphase s c X) A B - pullbackEps c A B := by
  apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
  have hdelta : 8 * delta (fun X => - qphase s c X) A B =
      (s (A + B) - s A - s B)
        + ((cbar c A : ℤ) + cbar c B - cbar c (A + B)) := by
    unfold delta
    have hA := qphase_spec hs A
    have hB := qphase_spec hs B
    have hAB := qphase_spec hs (A + B)
    linarith [hA, hB, hAB] -- maybe ring_nf works
  have hrel : (cbar c A : ℤ) + cbar c B - cbar c (A + B)
      = 8 * carryEps (cbar c A) (cbar c B) := by
    linarith [cbar_add_relation c A B]
  rw [mul_sub, hdelta, defect_spec hs]
  have hrel' : ((c A).val : ℤ) + (c B).val - (c (A + B)).val
      = 8 * carryEps (c A).val (c B).val := hrel
  simp only [pullbackEps, carryClass, cbar]
  rw [hrel']
  ring

/-- The class of `d_s` is independent of the representative `s ≡ c (mod 8)`:
the difference of two defects is the coboundary of `(t - s)/8`. -/
theorem defect_sub_defect_eq_delta {c : M →+ ZMod 8} {s t : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (ht : ∀ A, (t A : ZMod 8) = c A) (A B : M) :
    defect s A B - defect t A B = delta (fun X => (t X - s X) / 8) A B := by
  have hdiv : ∀ X : M, (8 : ℤ) ∣ t X - s X := by
    intro X
    have h : (((t X - s X : ℤ)) : ZMod 8) = 0 := by
      push_cast
      rw [ht X, hs X]
      ring
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h
  apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
  rw [mul_sub, defect_spec hs, defect_spec ht]
  unfold delta
  have hA : 8 * ((t A - s A) / 8) = t A - s A := Int.mul_ediv_cancel' (hdiv A)
  have hB : 8 * ((t B - s B) / 8) = t B - s B := Int.mul_ediv_cancel' (hdiv B)
  have hAB : 8 * ((t (A + B) - s (A + B)) / 8) = t (A + B) - s (A + B) :=
    Int.mul_ediv_cancel' (hdiv (A + B))
  linear_combination -hA - hB + hAB

end Representative

/-! ## §6.3 Cohomology of `Z/8`: the standard carry class generates `H²(Z/8,ℤ) ≅ Z/8` -/

section Cohomology

variable {M : Type*} [AddCommMonoid M]

/-- A normalised 2-cocycle on a commutative monoid with values in `ℤ`. -/
def IsNormalisedCocycle (f : M → M → ℤ) : Prop :=
  (∀ A, f 0 A = 0) ∧ (∀ A, f A 0 = 0) ∧
    (∀ A B C, f A B + f (A + B) C = f B C + f A (B + C))

/-- A 2-coboundary `δg(A,B) = g(A) + g(B) - g(A+B)`. -/
def IsCoboundary (f : M → M → ℤ) : Prop :=
  ∃ g : M → ℤ, ∀ A B, f A B = delta g A B

lemma delta_sub (g h : M → ℤ) (A B : M) :
    delta g A B - delta h A B = delta (fun A => g A - h A) A B := by
  unfold delta
  ring

lemma isCoboundary_sub_delta_iff (g : M → ℤ) (f : M → M → ℤ) :
    IsCoboundary (fun A B => delta g A B - f A B) ↔ IsCoboundary f := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun A => g A - h A, fun A B => ?_⟩
    have h1 := hh A B
    have h2 : f A B = delta g A B - delta h A B := by linarith
    rw [h2, delta_sub]
  · rintro ⟨h, hh⟩
    refine ⟨fun A => g A - h A, fun A B => ?_⟩
    dsimp only
    rw [hh A B, delta_sub]

lemma IsNormalisedCocycle.sub {f g : M → M → ℤ}
    (hf : IsNormalisedCocycle f) (hg : IsNormalisedCocycle g) :
    IsNormalisedCocycle (fun A B => f A B - g A B) := by
  obtain ⟨hf0, hf1, hfc⟩ := hf
  obtain ⟨hg0, hg1, hgc⟩ := hg
  refine ⟨fun A => by simp only [hf0 A, hg0 A, sub_self],
    fun A => by simp only [hf1 A, hg1 A, sub_self], fun A B C => ?_⟩
  have h1 := hfc A B C
  have h2 := hgc A B C
  linarith

lemma IsNormalisedCocycle.const_mul {f : M → M → ℤ} (k : ℤ)
    (hf : IsNormalisedCocycle f) :
    IsNormalisedCocycle (fun A B => k * f A B) := by
  obtain ⟨hf0, hf1, hfc⟩ := hf
  refine ⟨fun A => by simp only [hf0 A, mul_zero],
    fun A => by simp only [hf1 A, mul_zero], fun A B C => ?_⟩
  have h1 := hfc A B C
  linear_combination k * h1

lemma isNormalisedCocycle_delta {g : M → ℤ} (hg0 : g 0 = 0) :
    IsNormalisedCocycle (delta g) := by
  refine ⟨fun A => by simp [delta, hg0], fun A => by simp [delta, hg0], fun A B C => ?_⟩
  unfold delta
  rw [add_assoc]
  abel

end Cohomology

/-! ### The carry cocycle on `Z/8` -/

section CarryZMod8

lemma carryClass_zero_left (v : ZMod 8) : carryClass 0 v = 0 := by
  unfold carryClass carryEps
  have hv := ZMod.val_lt v
  simp only [ZMod.val_zero]
  omega

lemma carryClass_zero_right (u : ZMod 8) : carryClass u 0 = 0 := by
  unfold carryClass carryEps
  have hu := ZMod.val_lt u
  simp only [ZMod.val_zero]
  omega

lemma carryClass_symm (u v : ZMod 8) : carryClass u v = carryClass v u := by
  unfold carryClass carryEps
  rw [add_comm]

lemma carryClass_cocycle (u v w : ZMod 8) :
    carryClass u v + carryClass (u + v) w = carryClass v w + carryClass u (v + w) := by
  unfold carryClass carryEps
  rw [ZMod.val_add u v, ZMod.val_add v w]
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  have hw := ZMod.val_lt w
  omega

lemma carryClass_isNormalisedCocycle :
    IsNormalisedCocycle (fun u v : ZMod 8 => carryClass u v) :=
  ⟨carryClass_zero_left, carryClass_zero_right, carryClass_cocycle⟩

lemma carryClass_natCast (a b : ℕ) (ha : a < 8) (hb : b < 8) :
    carryClass (a : ZMod 8) (b : ZMod 8) = (((a + b) / 8 : ℕ) : ℤ) := by
  unfold carryClass carryEps
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]

/-- The exact relation between the value of `u + v` and its representative. -/
lemma zmod8_val_add_relation (u v : ZMod 8) :
    ((u + v).val : ℤ) = (u.val : ℤ) + v.val - 8 * carryClass u v := by
  unfold carryClass carryEps
  rw [ZMod.val_add]
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  omega

/-- `k·ε` is a coboundary on `Z/8` iff `8 ∣ k`. -/
theorem carryClass_coboundary_iff (k : ℤ) :
    IsCoboundary (fun u v : ZMod 8 => k * carryClass u v) ↔ (8 : ℤ) ∣ k := by
  constructor
  · rintro ⟨g, hg⟩
    have hg0 : g 0 = 0 := by
      have h := (hg 0 1).symm
      simp only [delta, zero_add, carryClass_zero_left, mul_zero] at h
      linarith
    have h2 : g 2 = 2 * g 1 := by
      have h := hg 1 1
      have hs : (1 : ZMod 8) + 1 = 2 := by decide
      have hc : carryClass (1 : ZMod 8) 1 = 0 := by decide
      simp only [delta, hs, hc, mul_zero] at h
      linarith
    have h3 : g 3 = 3 * g 1 := by
      have h := hg 2 1
      have hs : (2 : ZMod 8) + 1 = 3 := by decide
      have hc : carryClass (2 : ZMod 8) 1 = 0 := by decide
      simp only [delta, hs, hc, mul_zero] at h
      linarith
    have h4 : g 4 = 4 * g 1 := by
      have h := hg 3 1
      have hs : (3 : ZMod 8) + 1 = 4 := by decide
      have hc : carryClass (3 : ZMod 8) 1 = 0 := by decide
      simp only [delta, hs, hc, mul_zero] at h
      linarith
    have h5 : g 5 = 5 * g 1 := by
      have h := hg 4 1
      have hs : (4 : ZMod 8) + 1 = 5 := by decide
      have hc : carryClass (4 : ZMod 8) 1 = 0 := by decide
      simp only [delta, hs, hc, mul_zero] at h
      linarith
    have h6 : g 6 = 6 * g 1 := by
      have h := hg 5 1
      have hs : (5 : ZMod 8) + 1 = 6 := by decide
      have hc : carryClass (5 : ZMod 8) 1 = 0 := by decide
      simp only [delta, hs, hc, mul_zero] at h
      linarith
    have h7 : g 7 = 7 * g 1 := by
      have h := hg 6 1
      have hs : (6 : ZMod 8) + 1 = 7 := by decide
      have hc : carryClass (6 : ZMod 8) 1 = 0 := by decide
      simp only [delta, hs, hc, mul_zero] at h
      linarith
    have h8 : k = 8 * g 1 := by
      have h := hg 7 1
      have hs : (7 : ZMod 8) + 1 = 0 := by decide
      have hc : carryClass (7 : ZMod 8) 1 = 1 := by decide
      simp only [delta, hs, hc, mul_one] at h
      rw [hg0] at h
      linarith
    exact ⟨g 1, by linarith⟩
  · rintro ⟨m, rfl⟩
    refine ⟨fun u => m * (u.val : ℤ), fun u v => ?_⟩
    change 8 * m * carryClass u v = m * (u.val : ℤ) + m * (v.val : ℤ)
      - m * ((u + v).val : ℤ)
    have hrel := zmod8_val_add_relation u v
    rw [hrel]
    ring

/-- A normalised 2-cocycle on `Z/8` vanishing on `(u,1)` is identically zero. -/
lemma eq_zero_of_cocycle_one {f : ZMod 8 → ZMod 8 → ℤ}
    (hf : IsNormalisedCocycle f) (h1 : ∀ u, f u 1 = 0) :
    ∀ u v, f u v = 0 := by
  obtain ⟨hf0l, hf0r, hcoc⟩ := hf
  have key : ∀ n : ℕ, n < 8 → ∀ u : ZMod 8, f u (n : ZMod 8) = 0 := by
    intro n
    induction n with
    | zero =>
        intro _ u
        simpa using hf0r u
    | succ n ih =>
        intro hn u
        have hcast : ((n + 1 : ℕ) : ZMod 8) = (n : ZMod 8) + 1 := by push_cast; ring
        have hc := hcoc u 1 (n : ZMod 8)
        rw [h1 u, zero_add] at hc
        have hstep : f (u + 1) (n : ZMod 8) = 0 := ih (by omega) (u + 1)
        have hone : f 1 (n : ZMod 8) = 0 := ih (by omega) 1
        rw [hcast, add_comm (n : ZMod 8) 1]
        linarith [hc, hstep, hone]
  intro u v
  have hv : v = (v.val : ZMod 8) := (ZMod.natCast_zmod_val v).symm
  rw [hv]
  exact key v.val (ZMod.val_lt v) u

/-- The 1-cochain `u ↦ -∑_{i<u} f(i,1)` trivialising a normalised cocycle
after subtracting a multiple of the carry class. -/
def carryLift (f : ZMod 8 → ZMod 8 → ℤ) (u : ZMod 8) : ℤ :=
  - ∑ i ∈ Finset.range u.val, f (i : ZMod 8) 1

lemma carryLift_zero (f : ZMod 8 → ZMod 8 → ℤ) : carryLift f 0 = 0 := by
  simp [carryLift]

lemma carryLift_natCast (f : ZMod 8 → ZMod 8 → ℤ) (n : ℕ) (hn : n < 8) :
    carryLift f (n : ZMod 8) = - ∑ i ∈ Finset.range n, f (i : ZMod 8) 1 := by
  unfold carryLift
  rw [ZMod.val_natCast_of_lt hn]

lemma carryLift_add_one (f : ZMod 8 → ZMod 8 → ℤ) (n : ℕ) (hn : n + 1 < 8) :
    carryLift f ((n : ZMod 8) + 1) = carryLift f (n : ZMod 8) - f (n : ZMod 8) 1 := by
  have hcast : ((n + 1 : ℕ) : ZMod 8) = (n : ZMod 8) + 1 := by push_cast; ring
  rw [← hcast, carryLift_natCast f (n + 1) hn, carryLift_natCast f n (by omega),
    Finset.sum_range_succ]
  ring

/-- Every normalised 2-cocycle on `Z/8` is cohomologous to a multiple of the
standard carry cocycle `ε`. -/
theorem carryClass_generates (f : ZMod 8 → ZMod 8 → ℤ)
    (hf : IsNormalisedCocycle f) :
    ∃ k : ℤ, IsCoboundary (fun u v => f u v - k * carryClass u v) := by
  obtain ⟨hf0l, hf0r, hcoc⟩ := hf
  have hfcoc : IsNormalisedCocycle f := ⟨hf0l, hf0r, hcoc⟩
  let k : ℤ := ∑ i ∈ Finset.range 8, f (i : ZMod 8) 1
  have hf'coc : IsNormalisedCocycle (fun u v => f u v - k * carryClass u v) :=
    hfcoc.sub (carryClass_isNormalisedCocycle.const_mul k)
  have hδcoc : IsNormalisedCocycle (delta (carryLift f)) :=
    isNormalisedCocycle_delta (carryLift_zero f)
  have hnullcoc : IsNormalisedCocycle
      (fun u v => (f u v - k * carryClass u v) - delta (carryLift f) u v) :=
    hf'coc.sub hδcoc
  have h1 : ∀ u : ZMod 8, f u 1 - k * carryClass u 1 = delta (carryLift f) u 1 := by
    intro u
    let n := u.val
    have hn : n < 8 := ZMod.val_lt u
    have hu : u = (n : ZMod 8) := by simp [n]
    rw [hu]
    have hg1 : carryLift f 1 = 0 := by
      rw [show (1 : ZMod 8) = ((1 : ℕ) : ZMod 8) from rfl,
        carryLift_natCast f 1 (by norm_num)]
      simp [hf0l]
    by_cases hn7 : n = 7
    · rw [hn7]
      have hsum : ((7 : ℕ) : ZMod 8) + 1 = 0 := by decide
      have hc : carryClass ((7 : ℕ) : ZMod 8) 1 = 1 := by decide
      have hk : k = (∑ i ∈ Finset.range 7, f (i : ZMod 8) 1)
          + f ((7 : ℕ) : ZMod 8) 1 := by
        simp [k, Finset.sum_range_succ]
      have hg7 : carryLift f ((7 : ℕ) : ZMod 8) =
          - ∑ i ∈ Finset.range 7, f (i : ZMod 8) 1 :=
        carryLift_natCast f 7 (by norm_num)
      unfold delta
      rw [hsum, hc, mul_one, hg7, hg1, carryLift_zero]
      linarith
    · have hn7' : n < 7 := by omega
      have hc : carryClass (n : ZMod 8) 1 = 0 := by
        rw [show (1 : ZMod 8) = ((1 : ℕ) : ZMod 8) from rfl,
          carryClass_natCast n 1 (by omega) (by norm_num)]
        have hlt : n + 1 < 8 := by omega
        rw [Nat.div_eq_of_lt hlt]
        simp
      unfold delta
      rw [hc, mul_zero, sub_zero, carryLift_add_one f n (by omega), hg1]
      ring
  have hnull1 : ∀ u, f u 1 - k * carryClass u 1 - delta (carryLift f) u 1 = 0 := by
    intro u
    rw [h1 u]
    ring
  have hzero := eq_zero_of_cocycle_one hnullcoc (fun u => by simpa using hnull1 u)
  refine ⟨k, carryLift f, fun u v => ?_⟩
  have h := hzero u v
  linarith

end CarryZMod8

/-! ## §6.4 Theorem 6.1(4)–(5): coboundaries and additive lifts -/

section AdditiveLift

variable {M : Type*} [AddCommMonoid M]

/-- `d_s` is a coboundary iff `c` admits an additive integer lift
`h : M →+ ℤ` with `h ≡ c (mod 8)`.  This is the cohomological content of
Theorem 6.1(4): by O1 (`¬ ∃ h`) the class `[d_s]` is nonzero. -/
theorem defect_coboundary_iff_additive_lift {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) :
    IsCoboundary (defect s) ↔
      ∃ h : M →+ ℤ, ∀ A, (h A : ZMod 8) = c A := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨AddMonoidHom.mk' (fun A => s A + 8 * g A) ?_, fun A => ?_⟩
    · intro A B
      have hd := hg A B
      have h8 := defect_spec hs A B
      rw [hd] at h8
      unfold delta at h8
      linarith
    · change (((s A + 8 * g A : ℤ)) : ZMod 8) = c A
      push_cast
      rw [hs A]
      have h8 : (8 : ZMod 8) = 0 := by decide
      rw [h8, zero_mul, add_zero]
  · rintro ⟨h, hh⟩
    have hdiv : ∀ A, (8 : ℤ) ∣ s A - h A := by
      intro A
      have hz : (((s A - h A : ℤ)) : ZMod 8) = 0 := by
        push_cast
        rw [hs A, hh A]
        ring
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hz
    refine ⟨fun A => -((s A - h A) / 8), fun A B => ?_⟩
    apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
    rw [defect_spec hs]
    unfold delta
    have hA := Int.mul_ediv_cancel' (hdiv A)
    have hB := Int.mul_ediv_cancel' (hdiv B)
    have hAB := Int.mul_ediv_cancel' (hdiv (A + B))
    have hadd := h.map_add A B
    linarith

theorem defect_not_coboundary_of_no_additive_lift {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A)
    (hno : ¬ ∃ h : M →+ ℤ, ∀ A, (h A : ZMod 8) = c A) :
    ¬ IsCoboundary (defect s) :=
  fun hc => hno ((defect_coboundary_iff_additive_lift hs).mp hc)

/-- The same criterion for a multiple `k · d_s`: it is a coboundary iff `k·c`
admits an additive integer lift. -/
theorem defect_k_coboundary_iff_additive_lift {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A) (k : ℤ) :
    IsCoboundary (fun A B => k * defect s A B) ↔
      ∃ h : M →+ ℤ, ∀ A, (h A : ZMod 8) = (k : ZMod 8) * c A := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨AddMonoidHom.mk' (fun A => k * s A + 8 * g A) ?_, fun A => ?_⟩
    · intro A B
      have hd := hg A B
      change k * defect s A B = delta g A B at hd
      have h8 := defect_spec hs A B
      have h8' : 8 * (k * defect s A B) =
          k * (s (A + B) - s A - s B) := by
        rw [show 8 * (k * defect s A B) = k * (8 * defect s A B) by ring, h8]
      rw [hd] at h8'
      unfold delta at h8'
      linarith
    · change (((k * s A + 8 * g A : ℤ)) : ZMod 8) = (k : ZMod 8) * c A
      push_cast
      rw [hs A]
      have h8 : (8 : ZMod 8) = 0 := by decide
      rw [h8, zero_mul, add_zero]
  · rintro ⟨h, hh⟩
    have hdiv : ∀ A, (8 : ℤ) ∣ k * s A - h A := by
      intro A
      have hz : (((k * s A - h A : ℤ)) : ZMod 8) = 0 := by
        push_cast
        rw [hh A, hs A]
        ring
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hz
    refine ⟨fun A => -((k * s A - h A) / 8), fun A B => ?_⟩
    change k * defect s A B = delta (fun A => -((k * s A - h A) / 8)) A B
    apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
    unfold delta
    have hA := Int.mul_ediv_cancel' (hdiv A)
    have hB := Int.mul_ediv_cancel' (hdiv B)
    have hAB := Int.mul_ediv_cancel' (hdiv (A + B))
    have hadd := h.map_add A B
    have h8 := defect_spec hs A B
    linear_combination k * h8 + hA + hB - hAB + hadd

/-- For odd `k`, an additive lift of `k·c` would give one of `c` (multiply by
the inverse of `k` modulo 8).  Hence O1 rules out `k·d_s` being a coboundary
for every odd `k`. -/
theorem defect_k_not_coboundary_of_odd {c : M →+ ZMod 8} {s : M → ℤ}
    (hs : ∀ A, (s A : ZMod 8) = c A)
    (hno : ¬ ∃ h : M →+ ℤ, ∀ A, (h A : ZMod 8) = c A)
    {k : ℤ} (hk : k % 2 = 1) :
    ¬ IsCoboundary (fun A B => k * defect s A B) := by
  rw [defect_k_coboundary_iff_additive_lift hs k]
  rintro ⟨h, hh⟩
  apply hno
  have hcases : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
  have hex : ∃ m : ℤ, (m * k) % 8 = 1 := by
    rcases hcases with hk8 | hk8 | hk8 | hk8
    · exact ⟨1, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨5, by omega⟩
    · exact ⟨7, by omega⟩
  obtain ⟨m, hm⟩ := hex
  refine ⟨AddMonoidHom.mk' (fun A => m * h A) ?_, fun A => ?_⟩
  · intro A B
    rw [h.map_add]
    ring
  · change (((m * h A : ℤ)) : ZMod 8) = c A
    push_cast
    rw [hh A]
    have hmk : ((m * k : ℤ) : ZMod 8) = 1 := by
      rw [show (1 : ZMod 8) = ((1 : ℤ) : ZMod 8) from by norm_num]
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr
      refine ⟨-(m * k / 8), ?_⟩
      have h := Int.emod_add_mul_ediv (m * k) 8
      omega
    rw [← mul_assoc, ← Int.cast_mul, hmk, one_mul]

/-- **Theorem 6.1(2)** (Paper A §6): the two inequalities behind the claim
`d_s(A,B) ∈ {-2,-1,0}` for `s = s_min`.  For any `s ≡ c (mod 8)` that is
subadditive and satisfies `ℓ(A) ≤ s(A) ≤ ℓ(A)+8`, one has `d_s(A,B) ≤ 0`
and `8·d_s(A,B) ≥ ℓ(A+B) - ℓ(A) - ℓ(B) - 16`. -/
theorem defect_bounds_of_smin_bounds {c : M →+ ZMod 8} {s : M → ℤ} {ℓ : M → ℕ}
    (hs : ∀ A, (s A : ZMod 8) = c A)
    (hsub : ∀ A B, s (A + B) ≤ s A + s B)
    (hlow : ∀ A, (ℓ A : ℤ) ≤ s A)
    (hup : ∀ A, s A ≤ (ℓ A : ℤ) + 8) :
    (∀ A B, defect s A B ≤ 0) ∧
    (∀ A B, (ℓ (A + B) : ℤ) - (ℓ A : ℤ) - (ℓ B : ℤ) - 16 ≤ 8 * defect s A B) := by
  constructor
  · intro A B
    have hd := defect_spec hs A B
    have h := hsub A B
    have : 8 * defect s A B ≤ 0 := by linarith
    omega
  · intro A B
    have hd := defect_spec hs A B
    have h1 := hlow (A + B)
    have h2 := hup A
    have h3 := hup B
    linarith

/-- The bound `d_s ∈ {-2,-1,0}` when `s ≡ c (mod 8)` satisfies subadditivity,
the bounds `ℓ ≤ s ≤ ℓ+8`, and the length is superadditive on the pair. -/
theorem defect_mem_of_smin_bounds_of_additive_length
    {c : M →+ ZMod 8} {s : M → ℤ} {ℓ : M → ℕ}
    (hs : ∀ A, (s A : ZMod 8) = c A)
    (hsub : ∀ A B, s (A + B) ≤ s A + s B)
    (hlow : ∀ A, (ℓ A : ℤ) ≤ s A)
    (hup : ∀ A, s A ≤ (ℓ A : ℤ) + 8)
    (hadd : ∀ A B, (ℓ A : ℤ) + (ℓ B : ℤ) ≤ ℓ (A + B)) :
    ∀ A B, defect s A B = -2 ∨ defect s A B = -1 ∨ defect s A B = 0 := by
  intro A B
  obtain ⟨h1, h2⟩ := defect_bounds_of_smin_bounds hs hsub hlow hup
  have hle := h1 A B
  have hge := h2 A B
  have := hadd A B
  omega

end AdditiveLift

/-! ## §6.5 Theorem 6.2: the closed formula for the defect `τ` -/

section TauAlgebra

/-- `ĉ(c) ∈ {1,…,8}`: `ĉ(0)=8`, `ĉ(c)=c` for `1 ≤ c ≤ 7`. -/
def cHat (c : ZMod 8) : ℤ := if c = 0 then 8 else (c.val : ℤ)

/-- `r_0(ℓ,c) = min {r ≥ ℓ : r ≡ c (mod 8)}`. -/
def rZero (l : ℕ) (c : ZMod 8) : ℕ := l + ((c.val + 8 - l % 8) % 8)

/-- The `s_min` case formula of Theorem 4.3 in terms of `(ℓ,c,ε)`. -/
def sminFormula (l : ℕ) (c : ZMod 8) (eps : Bool) : ℕ :=
  if rZero l c = l ∧ eps = false then rZero l c + 8 else rZero l c

/-- The defect `τ = (s_min - ĉ(c))/8`. -/
def tauFormula (l : ℕ) (c : ZMod 8) (eps : Bool) : ℤ :=
  ((sminFormula l c eps : ℤ) - cHat c) / 8

/-- The reduced defect `δ = s_min - ℓ`. -/
def deltaFormula (l : ℕ) (c : ZMod 8) (eps : Bool) : ℤ :=
  (sminFormula l c eps : ℤ) - (l : ℤ)

lemma nat_arith_b (a cv : ℕ) (ha : a < 8) (hcv : cv < 8) :
    a + ((cv + 8 - a) % 8) = cv + 8 * (if a > cv then 1 else 0) := by
  by_cases h : a > cv
  · have h1 : cv + 8 - a < 8 := by omega
    rw [if_pos h, Nat.mod_eq_of_lt h1]
    omega
  · have h1 : cv + 8 - a = 8 + (cv - a) := by omega
    have h2 : cv - a < 8 := by omega
    rw [if_neg h, h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    omega

lemma nat_arith_b0 (a cv : ℕ) (ha : a < 8) (hcv : cv < 8) :
    ((cv + 8 - a) % 8 = 0) ↔ (a = cv) := by
  omega

lemma cHat_eq (c : ZMod 8) :
    cHat c = (c.val : ℤ) + 8 * (if c = 0 then (1 : ℤ) else 0) := by
  unfold cHat
  by_cases h : c = 0
  · have hv : c.val = 0 := (ZMod.val_eq_zero c).mpr h
    simp [h, hv]
  · simp [h]

lemma sminFormula_nat (l : ℕ) (c : ZMod 8) (eps : Bool) :
    sminFormula l c eps =
      8 * (l / 8) + c.val
        + 8 * (if l % 8 > c.val then 1 else 0)
        + 8 * (if l % 8 = c.val ∧ eps = false then 1 else 0) := by
  have ha : l % 8 < 8 := Nat.mod_lt l (by norm_num)
  have hcv : c.val < 8 := ZMod.val_lt c
  have hlq : l = 8 * (l / 8) + l % 8 := by
    have := Nat.div_add_mod l 8
    omega
  unfold sminFormula rZero
  set b := (c.val + 8 - l % 8) % 8 with hbdef
  have hb : l % 8 + b = c.val + 8 * (if l % 8 > c.val then 1 else 0) := by
    rw [hbdef]; exact nat_arith_b (l % 8) c.val ha hcv
  have hb0 : (b = 0) ↔ (l % 8 = c.val) := by
    rw [hbdef]; exact nat_arith_b0 (l % 8) c.val ha hcv
  have hcond : ((l + b = l) ∧ eps = false) ↔ (l % 8 = c.val ∧ eps = false) := by
    have h1 : (l + b = l) ↔ (b = 0) := by omega
    rw [h1, hb0]
  by_cases h : l % 8 = c.val ∧ eps = false
  · rw [if_pos (hcond.mpr h), if_pos h]
    have hle : ¬ (l % 8 > c.val) := by omega
    rw [if_neg hle]
    omega
  · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h]
    by_cases hgt : l % 8 > c.val
    · rw [if_pos hgt]
      omega
    · rw [if_neg hgt]
      omega

lemma sminFormula_eq (l : ℕ) (c : ZMod 8) (eps : Bool) :
    (sminFormula l c eps : ℤ) =
      8 * ((l / 8 : ℕ) : ℤ) + (c.val : ℤ)
        + 8 * (if l % 8 > c.val then (1 : ℤ) else 0)
        + 8 * (if l % 8 = c.val ∧ eps = false then (1 : ℤ) else 0) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (sminFormula_nat l c eps)
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ite] using h

/-- `s_min ≡ c (mod 8)`. -/
lemma natCast_eq_of_mod (a : ℕ) (c : ZMod 8) (h : a % 8 = c.val) :
    (a : ZMod 8) = c := by
  rw [← ZMod.natCast_zmod_val c]
  exact (ZMod.natCast_eq_natCast_iff' a c.val 8).mpr
    (by rw [h, Nat.mod_eq_of_lt (ZMod.val_lt c)])

lemma rZero_mod (l : ℕ) (c : ZMod 8) : rZero l c % 8 = c.val := by
  unfold rZero
  have h := ZMod.val_lt c
  omega

lemma sminFormula_mod (l : ℕ) (c : ZMod 8) (eps : Bool) :
    (sminFormula l c eps : ZMod 8) = c := by
  unfold sminFormula
  split_ifs with h
  · show ((rZero l c + 8 : ℕ) : ZMod 8) = c
    have h8 : ((8 : ℕ) : ZMod 8) = 0 := by decide
    rw [Nat.cast_add, h8, add_zero]
    exact natCast_eq_of_mod _ c (rZero_mod l c)
  · exact natCast_eq_of_mod _ c (rZero_mod l c)

lemma cHat_mod (c : ZMod 8) : (cHat c : ZMod 8) = c := by
  unfold cHat
  split_ifs with h
  · rw [h]
    decide
  · exact ZMod.natCast_zmod_val c

/-- The defining identity `8 · τ = s_min - ĉ(c)`. -/
theorem tauFormula_spec (l : ℕ) (c : ZMod 8) (eps : Bool) :
    8 * tauFormula l c eps = (sminFormula l c eps : ℤ) - cHat c := by
  unfold tauFormula
  apply Int.mul_ediv_cancel'
  have h : (((sminFormula l c eps : ℤ) - cHat c : ℤ) : ZMod 8) = 0 := by
    push_cast
    rw [sminFormula_mod, cHat_mod]
    ring
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h
lemma int_div_floor_aux (q : ℤ) (a cv : ℕ) (ha : a < 8) (hcv : cv < 8) :
    ((8 * q + (a : ℤ) - (cv : ℤ)) / 8) =
      q + (if a < cv then (-1 : ℤ) else 0) := by
  split_ifs with h <;> omega

lemma int_div_ceil_aux (q : ℤ) (a cv : ℕ) (ha : a < 8) (hcv : cv < 8) :
    - ((-(8 * q + (a : ℤ) - (cv : ℤ))) / 8) =
      q + (if a > cv then (1 : ℤ) else 0) := by
  split_ifs with h <;> omega

lemma int_div_floor_c0_aux (q : ℤ) (a : ℕ) (ha : a < 8) :
    ((8 * q + (a : ℤ) - 8) / 8) = q - 1 := by omega

lemma int_div_ceil_c0_aux (q : ℤ) (a : ℕ) (ha : a < 8) :
    - ((-(8 * q + (a : ℤ) - 8)) / 8) = q - (if a = 0 then (1 : ℤ) else 0) := by
  split_ifs with h <;> omega

/-- **Theorem 6.2** (Paper A §6), residue form: writing `ℓ = 8q + a`
(`a ∈ {0,…,7}`) and `c = c(A,q)`,
`τ(A) = q + 1_{a>c̄} - 1_{c=0} + 1_{a=c̄, ε^+_ℓ=0}`. -/
theorem tauFormula_residue (l : ℕ) (c : ZMod 8) (eps : Bool) :
    tauFormula l c eps =
      ((l / 8 : ℕ) : ℤ)
        + (if l % 8 > c.val then (1 : ℤ) else 0)
        - (if c = 0 then (1 : ℤ) else 0)
        + (if l % 8 = c.val ∧ eps = false then (1 : ℤ) else 0) := by
  unfold tauFormula
  have hS := sminFormula_eq l c eps
  have hC := cHat_eq c
  have hX : (sminFormula l c eps : ℤ) - cHat c =
      8 * (((l / 8 : ℕ) : ℤ)
        + (if l % 8 > c.val then (1 : ℤ) else 0)
        - (if c = 0 then (1 : ℤ) else 0)
        + (if l % 8 = c.val ∧ eps = false then (1 : ℤ) else 0)) := by
    rw [hS, hC]; ring
  rw [hX, Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]

/-- **Theorem 6.2**, first floor form. -/
theorem tauFormula_floor (l : ℕ) (c : ZMod 8) (eps : Bool) :
    tauFormula l c eps = ((l : ℤ) - cHat c) / 8 + 1
      - (if l % 8 = c.val then (if eps then (1 : ℤ) else 0) else 0) := by
  rw [tauFormula_residue]
  generalize hq : ((l / 8 : ℕ) : ℤ) = q
  generalize ha_def : l % 8 = a
  have ha : a < 8 := by
    have := Nat.mod_lt l (by norm_num : 0 < 8)
    omega
  have hcv : c.val < 8 := ZMod.val_lt c
  have hl : (l : ℤ) = 8 * q + (a : ℤ) := by
    have h := Nat.div_add_mod l 8
    have hl' : l = 8 * (l / 8) + l % 8 := by omega
    have hcast : (l : ℤ) = 8 * ((l / 8 : ℕ) : ℤ) + ((l % 8 : ℕ) : ℤ) := by
      exact_mod_cast hl'
    rw [hcast, hq, ha_def]
  unfold cHat
  rw [hl]
  by_cases hc0 : c = 0
  · subst c
    simp only [ZMod.val_zero, if_true]
    rw [int_div_floor_c0_aux q a ha]
    by_cases ha0 : a = 0 <;> cases eps <;> simp [ha0] <;> omega
  · simp only [if_neg hc0]
    rw [int_div_floor_aux q a c.val ha hcv]
    by_cases hlt : a < c.val
    · have hgt : ¬ (a > c.val) := by omega
      have hne : a ≠ c.val := by omega
      simp [hlt, hgt, hne]
    · by_cases heq : a = c.val
      · have hgt : ¬ (a > c.val) := by omega
        cases eps <;> simp [hlt, hgt, heq]
      · have hgt : a > c.val := by omega
        simp [hlt, hgt, heq]

/-- **Theorem 6.2**, second (ceiling) form. -/
theorem tauFormula_ceil (l : ℕ) (c : ZMod 8) (eps : Bool) :
    tauFormula l c eps = - ((-((l : ℤ) - cHat c)) / 8)
      + (if l % 8 = c.val ∧ eps = false then (1 : ℤ) else 0) := by
  rw [tauFormula_residue]
  generalize hq : ((l / 8 : ℕ) : ℤ) = q
  generalize ha_def : l % 8 = a
  have ha : a < 8 := by
    have := Nat.mod_lt l (by norm_num : 0 < 8)
    omega
  have hcv : c.val < 8 := ZMod.val_lt c
  have hl : (l : ℤ) = 8 * q + (a : ℤ) := by
    have h := Nat.div_add_mod l 8
    have hl' : l = 8 * (l / 8) + l % 8 := by omega
    have hcast : (l : ℤ) = 8 * ((l / 8 : ℕ) : ℤ) + ((l % 8 : ℕ) : ℤ) := by
      exact_mod_cast hl'
    rw [hcast, hq, ha_def]
  unfold cHat
  rw [hl]
  by_cases hc0 : c = 0
  · subst c
    simp only [ZMod.val_zero, if_true]
    rw [int_div_ceil_c0_aux q a ha]
    by_cases ha0 : a = 0 <;> cases eps <;> simp [ha0] <;> omega
  · simp only [if_neg hc0]
    rw [int_div_ceil_aux q a c.val ha hcv]
    by_cases hlt : a < c.val
    · have hgt : ¬ (a > c.val) := by omega
      have hne : a ≠ c.val := by omega
      simp [hlt, hgt, hne]
    · by_cases heq : a = c.val
      · have hgt : ¬ (a > c.val) := by omega
        cases eps <;> simp [hlt, hgt, heq]
      · have hgt : a > c.val := by omega
        simp [hlt, hgt, heq]

/-- **Theorem 6.2**, the `c = 0` branch: `τ = q - 1_{a=0} + 1_{a=0, ε=0}
= q - 1_{a=0, ε=1}`. -/
theorem tauFormula_residue_c0 (l : ℕ) (eps : Bool) :
    tauFormula l 0 eps =
      ((l / 8 : ℕ) : ℤ) - (if l % 8 = 0 then (1 : ℤ) else 0)
        + (if l % 8 = 0 ∧ eps = false then (1 : ℤ) else 0) := by
  rw [tauFormula_residue]
  have ha : l % 8 < 8 := Nat.mod_lt l (by norm_num)
  simp only [ZMod.val_zero]
  split_ifs <;> omega

theorem tauFormula_residue_c0' (l : ℕ) (eps : Bool) :
    tauFormula l 0 eps =
      ((l / 8 : ℕ) : ℤ) - (if l % 8 = 0 ∧ eps = true then (1 : ℤ) else 0) := by
  rw [tauFormula_residue_c0]
  by_cases h0 : l % 8 = 0 <;> cases eps <;> simp [h0]

/-- **Theorem 6.2(iii)**: the reduced defect `δ(A) = s_min(A) - ℓ(A)` is
`δ_0 + 8·1_{δ_0=0, ε^+_ℓ=0}` with `δ_0 = (c - ℓ) mod 8 ∈ {0,…,7}`. -/
theorem deltaFormula_eq (l : ℕ) (c : ZMod 8) (eps : Bool) :
    deltaFormula l c eps =
      (((c.val + 8 - l % 8) % 8 : ℕ) : ℤ)
        + 8 * (if ((c.val + 8 - l % 8) % 8 = 0) ∧ eps = false
            then (1 : ℤ) else 0) := by
  unfold deltaFormula
  have hS := sminFormula_eq l c eps
  have ha : l % 8 < 8 := Nat.mod_lt l (by norm_num)
  have hcv : c.val < 8 := ZMod.val_lt c
  have hlq : l = 8 * (l / 8) + l % 8 := by
    have := Nat.div_add_mod l 8
    omega
  have hb := nat_arith_b (l % 8) c.val ha hcv
  have hb0 := nat_arith_b0 (l % 8) c.val ha hcv
  have hcastl : (l : ℤ) = 8 * ((l / 8 : ℕ) : ℤ) + ((l % 8 : ℕ) : ℤ) := by
    exact_mod_cast hlq
  have hbZ : (((c.val + 8 - l % 8) % 8 : ℕ) : ℤ) =
      (c.val : ℤ) - ((l % 8 : ℕ) : ℤ)
        + 8 * (if l % 8 > c.val then (1 : ℤ) else 0) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hb
    have hcast : ((l % 8 : ℕ) : ℤ) + (((c.val + 8 - l % 8) % 8 : ℕ) : ℤ)
        = (c.val : ℤ) + 8 * (if l % 8 > c.val then (1 : ℤ) else 0) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ite] using h
    linarith
  have hD : (if l % 8 = c.val ∧ eps = false then (1 : ℤ) else 0) =
      (if ((c.val + 8 - l % 8) % 8 = 0) ∧ eps = false then (1 : ℤ) else 0) := by
    by_cases h : ((c.val + 8 - l % 8) % 8 = 0) ∧ eps = false
    · have h' : l % 8 = c.val ∧ eps = false := ⟨hb0.mp h.1, h.2⟩
      rw [if_pos h, if_pos h']
    · have h' : ¬ (l % 8 = c.val ∧ eps = false) := by
        intro hh; exact h ⟨hb0.mpr hh.1, hh.2⟩
      rw [if_neg h, if_neg h']
  rw [hS, hbZ, hD, hcastl]
  ring

/-- The normalisation relation `s_min = ĉ(c) + 8τ`. -/
theorem sminFormula_eq_cHat_add_eight_tau (l : ℕ) (c : ZMod 8) (eps : Bool) :
    (sminFormula l c eps : ℤ) = cHat c + 8 * tauFormula l c eps := by
  have h := tauFormula_spec l c eps
  linarith

/-- `q_{s_min}(A) = τ(A) + 1_{c(A)=0}`. -/
theorem qphase_sminFormula (l : ℕ) (c : ZMod 8) (eps : Bool) :
    ((sminFormula l c eps : ℤ) - (c.val : ℤ)) / 8 =
      tauFormula l c eps + (if c = 0 then (1 : ℤ) else 0) := by
  have h := sminFormula_eq_cHat_add_eight_tau l c eps
  have hC := cHat_eq c
  have hX : (sminFormula l c eps : ℤ) - (c.val : ℤ) =
      8 * (tauFormula l c eps + (if c = 0 then (1 : ℤ) else 0)) := by
    rw [h, hC]; ring
  rw [hX, Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]

end TauAlgebra

/-! ## §6.6 A note on Theorem 6.1(4): surjectivity of `c` is not enough -/

section SurjectivityCounterexample

/-- On the additive monoid `ℕ` with `c n = n mod 8`, the pullback of the
standard carry class is a coboundary, namely `δ(-⌊n/8⌋)`. -/
theorem carryClass_pullback_nat_coboundary :
    IsCoboundary (fun n m : ℕ => carryClass ((n : ZMod 8)) ((m : ZMod 8))) := by
  refine ⟨fun n => - ((n / 8 : ℕ) : ℤ), fun n m => ?_⟩
  unfold carryClass carryEps delta
  dsimp only
  rw [ZMod.val_natCast, ZMod.val_natCast]
  omega

/-- Surjectivity of `c : M →+ Z/8` alone does not force the pullback of the
carry class to be a non-coboundary: `M = ℕ`, `c n = n mod 8` is a
counterexample.  Thus the parenthetical justification in Theorem 6.1(4)
("since `c : W_pt → Z/8` is onto") is not a general cohomological fact; for
the actual isometry monoid the nonvanishing is supplied by O1 via
`defect_coboundary_iff_additive_lift`. -/
theorem nat_surjective_carry_pullback_coboundary :
    ∃ c : ℕ →+ ZMod 8, Function.Surjective c ∧
      IsCoboundary (fun n m : ℕ => carryClass (c n) (c m)) := by
  refine ⟨{ toFun := fun n => (n : ZMod 8)
            map_add' := by intro a b; push_cast; ring
            map_zero' := by simp }, ?_, ?_⟩
  · intro u
    exact ⟨u.val, ZMod.natCast_zmod_val u⟩
  · change IsCoboundary (fun n m : ℕ => carryClass ((n : ZMod 8)) ((m : ZMod 8)))
    exact carryClass_pullback_nat_coboundary

end SurjectivityCounterexample

end PaperA

#print axioms PaperA.defect_spec
#print axioms PaperA.defect_symm
#print axioms PaperA.defect_zero_left_eq_zero
#print axioms PaperA.carry_cocycle
#print axioms PaperA.cbar_add_relation
#print axioms PaperA.qphase_spec
#print axioms PaperA.defect_eq_delta_neg_qphase_sub_pullback
#print axioms PaperA.defect_sub_defect_eq_delta
#print axioms PaperA.carryClass_coboundary_iff
#print axioms PaperA.carryClass_generates
#print axioms PaperA.defect_coboundary_iff_additive_lift
#print axioms PaperA.defect_not_coboundary_of_no_additive_lift
#print axioms PaperA.defect_k_coboundary_iff_additive_lift
#print axioms PaperA.defect_k_not_coboundary_of_odd
#print axioms PaperA.defect_bounds_of_smin_bounds
#print axioms PaperA.defect_mem_of_smin_bounds_of_additive_length
#print axioms PaperA.sminFormula_mod
#print axioms PaperA.tauFormula_spec
#print axioms PaperA.tauFormula_residue
#print axioms PaperA.tauFormula_floor
#print axioms PaperA.tauFormula_ceil
#print axioms PaperA.tauFormula_residue_c0
#print axioms PaperA.tauFormula_residue_c0'
#print axioms PaperA.deltaFormula_eq
#print axioms PaperA.sminFormula_eq_cHat_add_eight_tau
#print axioms PaperA.qphase_sminFormula
#print axioms PaperA.carryClass_pullback_nat_coboundary
#print axioms PaperA.nat_surjective_carry_pullback_coboundary
