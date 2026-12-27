/-
  m5 / d6 — the concrete zero count: why `∑ᶠ z, (divisor f W z).toNat` and not `divSum`.

  The project counts zeros with multiplicity by

      Z a = ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat .

  `s = 1` lies in the window `W` and is a pole of `hurwitzZeta a`, so the *divisor sum*
  `divSum = ∑ᶠ z, divisor f W z` is `Z a - 1`, not `Z a`.  This file isolates the arithmetic
  mechanism, in full generality for a divisor `d : ℂ → ℤ` of finite support:

  * `zeroCount d = ∑ᶠ z, (d z).toNat`  — zeros with multiplicity (`Int.toNat` of a negative
    integer is `0`, so a pole contributes nothing);
  * `divSum d = ∑ᶠ z, d z`             — zeros minus poles;
  * `poleMult d = ∑ᶠ z, (-(d z)).toNat` — poles with multiplicity;

  and proves `zeroCount d = divSum d + poleMult d`.  The gap is therefore exactly the total pole
  multiplicity, a quantity that depends on the pole structure of `f`, not a constant.  The last
  section exhibits two divisors with the *same* `divSum` and different `zeroCount`, which is the
  precise sense in which "`Z = divSum + 1`" is not a definition: it would be a theorem about a
  particular `f` whose only pole in `W` is the simple one at `s = 1`, never a definition.

  Compiled by `lean hurwitz_zeros_concrete_count.lean`.  No `sorry`, no `admit`, no `axiom`.
-/
import Mathlib

open Set

namespace HurwitzConcreteCount

/-! ## 1. The window of the project, copied verbatim from `results/hurwitz_zeros_stability.lean`
    (namespace `HurwitzZerosAudit`, line 1342 of the 1743-line file):

      def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}
-/

/-- The window `W` of the certificate, verbatim from the project file. -/
def W : Set ℂ :=
  {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

/-- **The trap, located**: the pole `s = 1` of `hurwitzZeta a` is *inside* the window. -/
theorem one_mem_W : (1 : ℂ) ∈ W := by
  simp only [W, Set.mem_ofPred_eq, mem_Icc, Complex.one_re, Complex.one_im]
  norm_num

theorem isClosed_W : IsClosed W :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

/-! ## 2. The two candidate counting functions, and the mechanism

Everything here is arithmetic on integers; no meromorphic input is needed, which is the point:
the trap is a fact about `Int.toNat`, not about the Hurwitz zeta function.
-/

/-- Zeros with multiplicity: a positive order `n` contributes `n`, a pole (negative order)
contributes `0`, because `Int.toNat` of a negative integer is `0`. -/
noncomputable def zeroCount (d : ℂ → ℤ) : ℕ := ∑ᶠ z, (d z).toNat

/-- The divisor sum `zeros - poles`, i.e. `∑ᶠ z, d z`. -/
noncomputable def divSum (d : ℂ → ℤ) : ℤ := ∑ᶠ z, d z

/-- Poles with multiplicity: the number that `zeroCount` omits relative to `divSum`. -/
noncomputable def poleMult (d : ℂ → ℤ) : ℕ := ∑ᶠ z, (-(d z)).toNat

/-- The key arithmetic identity: `n.toNat` is `n` plus the multiplicity of `-n` as a pole. -/
theorem Int.toNat_eq_self_add_toNat_neg (n : ℤ) : (n.toNat : ℤ) = n + (-n).toNat := by
  by_cases h : 0 ≤ n
  · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (show -n ≤ 0 by omega)]
    ring
  · rw [Int.toNat_of_nonpos (show n ≤ 0 by omega),
      Int.toNat_of_nonneg (show 0 ≤ -n by omega)]
    ring

/-- A negative order contributes nothing: the statement that a pole is not a zero. -/
theorem toNat_eq_zero_of_nonpos {n : ℤ} (h : n ≤ 0) : n.toNat = 0 :=
  Int.toNat_of_nonpos h

/-! ## 3. The bridge, for a divisor of finite support

The support hypothesis is what the compactness of `W` supplies for `divisor (ZetaA a) W`
(cf. `MeromorphicOn.divisor_support_finite_of_subset`); it is kept explicit so that this file
does not depend on any analysis of `hurwitzZeta`.
-/

variable {d e : ℂ → ℤ} {s : Finset ℂ}

theorem zeroCount_eq_finset_sum (hsub : ∀ z, z ∉ s → d z = 0) :
    zeroCount d = ∑ z ∈ s, (d z).toNat := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  by_contra h
  exact hz (by simp [hsub z h])

theorem divSum_eq_finset_sum (hsub : ∀ z, z ∉ s → d z = 0) :
    divSum d = ∑ z ∈ s, d z := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  by_contra h
  exact hz (by simp [hsub z h])

theorem poleMult_eq_finset_sum (hsub : ∀ z, z ∉ s → d z = 0) :
    poleMult d = ∑ z ∈ s, (-(d z)).toNat := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  by_contra h
  exact hz (by simp [hsub z h])

/-- **The bridge.** For a divisor of finite support,

    `zeros with multiplicity = (zeros - poles) + (poles with multiplicity)`.

So `divSum` is off by exactly the total pole multiplicity — for the Hurwitz zeta function on
`W` that is `1`, the simple pole at `s = 1`, but the formula shows the correction is not a
constant: it is whatever the pole structure says. -/
theorem zeroCount_eq_divSum_add_poleMult (hsub : ∀ z, z ∉ s → d z = 0) :
    (zeroCount d : ℤ) = divSum d + (poleMult d : ℤ) := by
  rw [zeroCount_eq_finset_sum hsub, divSum_eq_finset_sum hsub, poleMult_eq_finset_sum hsub]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => Int.toNat_eq_self_add_toNat_neg (d z)

/-- With no poles in the window the two agree: `divSum` is a valid count iff `f` is zero-free-pole,
i.e. analytic. -/
theorem zeroCount_eq_divSum_of_nonneg (hsub : ∀ z, z ∉ s → d z = 0) (h : ∀ z, 0 ≤ d z) :
    (zeroCount d : ℤ) = divSum d := by
  have hzero : poleMult d = 0 := by
    rw [poleMult_eq_finset_sum hsub]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Int.toNat_of_nonpos (show -(d z) ≤ 0 by have := h z; omega)]
  rw [zeroCount_eq_divSum_add_poleMult hsub, hzero]
  simp

/-! ## 4. The refutation: `zeroCount` is not a function of `divSum` alone

Two divisors on the same finite set, with equal divisor sums and different zero counts.
Carried out on the window's own points `1, 2, 3` (rational reals embedded in `ℂ`).
-/

/-- The reference finite set: three points of the window, including the pole `s = 1`. -/
noncomputable def testSet : Finset ℂ := {(1 : ℂ), 2, 3}

theorem mem_testSet_iff {z : ℂ} : z ∈ testSet ↔ z = 1 ∨ z = 2 ∨ z = 3 := by
  simp [testSet]

/-- One simple pole at `1` and one simple zero at `3`: `divSum = -1 + 1 = 0`. -/
noncomputable def dA : ℂ → ℤ := fun z => if z = 1 then -1 else if z = 3 then 1 else 0

/-- A double pole at `1` and simple zeros at `2` and `3`: `divSum = -2 + 1 + 1 = 0` as well. -/
noncomputable def dB : ℂ → ℤ := fun z => if z = 1 then -2 else if z = 2 then 1 else if z = 3 then 1 else 0

theorem dA_sub (z : ℂ) (hz : z ∉ testSet) : dA z = 0 := by
  have h1 : z ≠ 1 := fun h => hz (by rw [h]; simp [testSet])
  have h3 : z ≠ 3 := fun h => hz (by rw [h]; simp [testSet])
  rw [dA, if_neg h1, if_neg h3]

theorem dB_sub (z : ℂ) (hz : z ∉ testSet) : dB z = 0 := by
  have h1 : z ≠ 1 := fun h => hz (by rw [h]; simp [testSet])
  have h2 : z ≠ 2 := fun h => hz (by rw [h]; simp [testSet])
  have h3 : z ≠ 3 := fun h => hz (by rw [h]; simp [testSet])
  rw [dB, if_neg h1, if_neg h2, if_neg h3]

theorem dA_finset : (∑ z ∈ testSet, dA z) = 0 := by
  simp [testSet, dA]

theorem dB_finset : (∑ z ∈ testSet, dB z) = 0 := by
  simp [testSet, dB]

theorem dA_toNat : (∑ z ∈ testSet, (dA z).toNat) = 1 := by
  simp [testSet, dA]

theorem dB_toNat : (∑ z ∈ testSet, (dB z).toNat) = 2 := by
  simp [testSet, dB]

/-- **No constant offset repairs `divSum`.** The two divisors have the same divisor sum `0`, but
`zeroCount dA = 1` and `zeroCount dB = 2`. So the zeros-with-multiplicity count is not determined
by `∑ᶠ z, d z`: there is no function of `divSum` that computes it, and in particular no constant
`c` with `zeroCount = divSum + c`. -/
theorem zeroCount_not_determined_by_divSum :
    divSum dA = divSum dB ∧ zeroCount dA = 1 ∧ zeroCount dB = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [divSum_eq_finset_sum dA_sub, divSum_eq_finset_sum dB_sub, dA_finset, dB_finset]
  · rw [zeroCount_eq_finset_sum dA_sub, dA_toNat]
  · rw [zeroCount_eq_finset_sum dB_sub, dB_toNat]

/-- The same pair, read through the bridge: the omitted amount is the total pole multiplicity,
`1` against `2`, and it is the whole of the discrepancy. -/
theorem poleMult_is_the_discrepancy :
    poleMult dA = 1 ∧ poleMult dB = 2 := by
  refine ⟨?_, ?_⟩
  · rw [poleMult_eq_finset_sum dA_sub]
    simp [testSet, dA]
  · rw [poleMult_eq_finset_sum dB_sub]
    simp [testSet, dB]

/-- The single-pole case: with one simple pole and no other pole, the offset really is `1`. This is
the shape of the statement one *may* prove about `hurwitzZeta a` on `W` (whose only pole there is
the simple one at `s = 1`), and it is a theorem about that function, not a definition. -/
theorem zeroCount_eq_divSum_add_one_of_single_simple_pole (hsub : ∀ z, z ∉ s → d z = 0)
    (h1 : d 1 = -1) (h : ∀ z, z ≠ 1 → 0 ≤ d z) : (zeroCount d : ℤ) = divSum d + 1 := by
  have hp : poleMult d = 1 := by
    rw [poleMult_eq_finset_sum hsub]
    have : ∀ z, (-(d z)).toNat = if z = 1 then 1 else 0 := by
      intro z
      by_cases hz : z = 1
      · subst hz; rw [h1]; norm_num
      · rw [Int.toNat_of_nonpos (by have := h z hz; omega), if_neg hz]
    have hmem : (1 : ℂ) ∈ s := by
      by_contra hc
      have hz := hsub 1 hc
      rw [h1] at hz
      exact absurd hz (by norm_num)
    rw [Finset.sum_congr rfl fun z _ => this z]
    simp [hmem]
  rw [zeroCount_eq_divSum_add_poleMult hsub, hp]
  norm_num

/-! ## 5. The concrete definitions of the target, and the bridge for them

`ZetaA` and `Z` below are verbatim the target definitions of the task.  Section 3 then says,
for the concrete `Z`, exactly what the task requires be stated: the pole at `s = 1` contributes
`0` to `Z`, and the divisor sum differs from `Z` by the total pole multiplicity. -/

/-- `ζ(s,a)` as a function of `s`, at parameter `a`.  Verbatim from the target. -/
noncomputable def ZetaA (a : ℝ) : ℂ → ℂ := fun s => HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s

/-- **The concrete zero count**: the zeros of `ζ(s,a)` in the window `W`, with multiplicity.
`Int.toNat` of a negative integer is `0`, so the simple pole at `s = 1` — which lies in `W`, see
`one_mem_W` — contributes nothing.  Verbatim from the target. -/
noncomputable def Z (a : ℝ) : ℕ := ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat

/-- The divisor sum `zeros - poles` of `ζ(s,a)` on `W`. -/
noncomputable def divSumZeta (a : ℝ) : ℤ := ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z)

/-- The poles of `ζ(s,a)` in `W`, with multiplicity. -/
noncomputable def poleMultZeta (a : ℝ) : ℕ :=
  ∑ᶠ z, (-(MeromorphicOn.divisor (ZetaA a) W z)).toNat

theorem Z_eq_zeroCount (a : ℝ) :
    Z a = zeroCount (fun z => MeromorphicOn.divisor (ZetaA a) W z) := rfl

/-- The pole contributes nothing: at a point of negative order the summand of `Z` is `0`. -/
theorem Z_pole_contributes_zero (a : ℝ) {z : ℂ}
    (hz : MeromorphicOn.divisor (ZetaA a) W z < 0) :
    (MeromorphicOn.divisor (ZetaA a) W z).toNat = 0 :=
  toNat_eq_zero_of_nonpos hz.le

/-- **`Z` versus the divisor sum, for the concrete `Z`.**  The two differ by exactly the poles of
`ζ(s,a)` in `W`, counted with multiplicity.  The hypothesis is that the divisor has finite support;
on the compact window `W` this is `MeromorphicOn.divisor_support_finite_of_subset` once `ζ(·,a)` is
known meromorphic there, which is where this file stops and piece A takes over. -/
theorem Z_eq_divSumZeta_add_poleMult (a : ℝ) {s : Finset ℂ}
    (hsub : ∀ z, z ∉ s → MeromorphicOn.divisor (ZetaA a) W z = 0) :
    (Z a : ℤ) = divSumZeta a + (poleMultZeta a : ℤ) :=
  zeroCount_eq_divSum_add_poleMult hsub

/-- When the only pole of `ζ(s,a)` in `W` is the simple one at `s = 1` — which is a statement about
the Hurwitz zeta function that still has to be proved, not a definition — the offset is `1`. -/
theorem Z_eq_divSumZeta_add_one (a : ℝ) {s : Finset ℂ}
    (hsub : ∀ z, z ∉ s → MeromorphicOn.divisor (ZetaA a) W z = 0)
    (h1 : MeromorphicOn.divisor (ZetaA a) W 1 = -1)
    (h : ∀ z, z ≠ 1 → 0 ≤ MeromorphicOn.divisor (ZetaA a) W z) :
    (Z a : ℤ) = divSumZeta a + 1 :=
  zeroCount_eq_divSum_add_one_of_single_simple_pole hsub h1 h

end HurwitzConcreteCount

#print axioms HurwitzConcreteCount.one_mem_W
#print axioms HurwitzConcreteCount.toNat_eq_zero_of_nonpos
#print axioms HurwitzConcreteCount.zeroCount_eq_divSum_add_poleMult
#print axioms HurwitzConcreteCount.zeroCount_eq_divSum_of_nonneg
#print axioms HurwitzConcreteCount.zeroCount_not_determined_by_divSum
#print axioms HurwitzConcreteCount.poleMult_is_the_discrepancy
#print axioms HurwitzConcreteCount.zeroCount_eq_divSum_add_one_of_single_simple_pole
#print axioms HurwitzConcreteCount.Z_pole_contributes_zero
#print axioms HurwitzConcreteCount.Z_eq_divSumZeta_add_poleMult
#print axioms HurwitzConcreteCount.Z_eq_divSumZeta_add_one
