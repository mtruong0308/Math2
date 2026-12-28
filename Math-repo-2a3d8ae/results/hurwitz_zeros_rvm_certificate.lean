/-
  Piece D of swarm `smxih6wry`: the numerical certificate **and its Lean shadow**.

  Member m2, direction d5.  The certificate itself is `certificate.py` (mpmath, 60 digits),
  whose output `certificate.txt` is reproduced in `report.md`.  This file machine checks the
  three parts of that certificate that are pure rational arithmetic, and it records the one
  statement-level conclusion the certificate forces about the *branch* of `theta`.

  Provenance of the copied code (Lean cannot import from an arbitrary path, so `N` and its
  window `W` are copied verbatim, as the project's own files do):

  * `W`   — copied verbatim from `results/hurwitz_zeros_zeta18.lean`, line 82
            (namespace `HurwitzZerosAudit`), the window `[-25/2, 5/2] × [-79/2, 79/2]`.
  * `N`   — copied verbatim from `results/hurwitz_zeros_zeta18.lean`, lines 446–451
            (`noncomputable def N (T : ℝ) : ℕ`), the Riemann–von Mangoldt multiplicity count.

  Nothing else is imported from the project; `riemannZeta` and `MeromorphicOn.divisor` are
  Mathlib's.  Everything here is `import Mathlib` only.

  Compile: `lean Certificate.lean`   (exit 0; `#print axioms` at the bottom)

  The three machine-checked contents:

  1. `ordinate_intervals_ordered` — the six ordinates of the first six zeros, given as
     rational intervals of width `1e-10`, are ordered, disjoint and all lie below `39.5`;
     the seventh (`40.918…`) lies above.  This is the exact rational input piece E needs;
     what a formal proof of `6 ≤ N 39.5` must still add is the zero-existence in each disc
     (see `report.md` for the clearance `min |ζ|` on each disc boundary).
  2. `cancellation` — the certificate's two boxes for `theta(39.5)/π` and
     `arg ζ(1/2+39.5i)/π` (width `1e-12` each) give `5.999999999999 < a + b + 1 < 6.000000000001`.
     The two terms cancel to twelve digits; this is the numerical content of
     `theta/π + arg ζ/π = 5`.
  3. `raw_branch_refutes_rvm` — **the branch of `theta` is not a convention.**
     The certificate shows `im log Γ(1/4 + 39.5i/2)` with the *principal* logarithm is
     `theta(39.5) - 12π`, so then `theta_raw(39.5)/π = -6.8539…`, and the right hand side of
     Riemann–von Mangoldt becomes `-6`, contradicting `0 ≤ N 39.5`.  So `RvM` stated with the
     raw branch of `Complex.log` is *refutable*, hence false: any formalisation must define
     `theta` by the continuous branch (`theta 0 = 0`), as direction d2 does.
-/
import Mathlib

open Complex

namespace ZetaCertificateD

/-! ## The project's definitions, copied verbatim -/

/-- Copied verbatim from `results/hurwitz_zeros_zeta18.lean` line 82 (namespace
`HurwitzZerosAudit`, which `HurwitzConcrete` opens). -/
def W : Set ℂ := {s | s.re ∈ Set.Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Set.Icc (-79 / 2 : ℝ) (79 / 2)}

/-- Copied verbatim from `results/hurwitz_zeros_zeta18.lean` lines 446–451.

`N T` is the number of zeros of `ζ` with `0 < im ≤ T`, counted with multiplicity — the
Riemann–von Mangoldt count.  `Int.toNat` makes this a count of zeros and not of zeros minus
poles, so the pole at `s = 1` contributes `(-1).toNat = 0`. -/
noncomputable def N (T : ℝ) : ℕ :=
  ∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)

/-- The point at which the certificate is evaluated. -/
def T₀ : ℝ := 39.5

theorem T₀_eq : T₀ = 79 / 2 := by norm_num [T₀]

/-! ## 1.  The six ordinates: rational boxes, ordered, below `39.5`

The certificate computes (`mp.zetazero`, 60 digits)

    14.134725141734693790…, 21.022039638771554992…, 25.010857580145688763…,
    30.424876125859513210…, 32.935061587739189690…, 37.586178158825671257…

and the seventh ordinate `40.918719012147495187…`.  Each interval below has width `1e-10` and
contains exactly one of them; the last inequality separates `γ₆` from `T₀ = 39.5`, and the
final line separates `γ₇` from `39.5`, which is what turns "six ordinates below `39.5`" into
"the seventh is not".  All of it is rational arithmetic. -/

theorem ordinate_intervals_ordered :
    (0 : ℝ) < 14.1347251417
    ∧ 14.1347251418 < 21.0220396387
    ∧ 21.0220396388 < 25.0108575801
    ∧ 25.0108575802 < 30.4248761258
    ∧ 30.4248761259 < 32.9350615877
    ∧ 32.9350615878 < 37.5861781588
    ∧ 37.5861781589 < T₀
    ∧ T₀ < 40.9187190121 := by
  repeat' constructor <;> norm_num [T₀]

/-- The same data in the form a counting argument consumes: six pairwise disjoint open
intervals `I k`, each of which a zero of `ζ` is asserted to inhabit, all inside `(0, 39.5)`.
Composing this with an existence statement for each `I k` (and with the injectivity of the
divisor at each of those points) gives `6 ≤ N 39.5`; the existence statements are exactly what
piece E must still supply, and `report.md` lists the bound each disc needs. -/
theorem six_disjoint_intervals_below_T₀ :
    ∃ lo hi : Fin 6 → ℝ,
      (∀ k, lo k < hi k)
      ∧ (∀ k, 0 < lo k ∧ hi k < T₀)
      ∧ (∀ k j, k < j → hi k < lo j) := by
  refine ⟨![14.1347251417, 21.0220396387, 25.0108575801, 30.4248761258,
           32.9350615877, 37.5861781587],
          ![14.1347251418, 21.0220396388, 25.0108575802, 30.4248761259,
           32.9350615878, 37.5861781588], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k
    fin_cases k <;> norm_num [T₀]
  · intro k j hkj
    fin_cases k <;> fin_cases j <;> simp_all <;> norm_num

/-! ## 2.  The cancellation of the two boxes

The certificate gives, to twelve digits,

    theta(39.5)/pi           = 5.146018709424859191516642214258…
    arg zeta(1/2+39.5i)/pi   = −0.146018709424859191516642214258…

i.e. the two numbers agree digit for digit after the point and cancel.  Boxes of width `1e-12`
already give `|a + b − 5| < 1e-12`.  This is a statement about *reals*: it is what a future
formalisation of the two enclosures has to deliver, and it shows how little accuracy the
argument needs. -/

theorem cancellation (a b : ℝ)
    (ha₁ : 5.146018709424 < a) (ha₂ : a < 5.146018709425)
    (hb₁ : -0.146018709425 < b) (hb₂ : b < -0.146018709424) :
    (5.999999999999 : ℝ) < a + b + 1 ∧ a + b + 1 < 6.000000000001 := by
  constructor <;> linarith

/-- The 1-percent-wide boxes of the brief give the same conclusion with a large margin. -/
theorem cancellation_one_percent (a b : ℝ)
    (ha₁ : 5.1 < a) (ha₂ : a < 5.2) (hb₁ : -0.2 < b) (hb₂ : b < -0.1) :
    (5.9 : ℝ) < a + b + 1 ∧ a + b + 1 < 6.1 := by
  constructor <;> linarith

/-! ## 3.  The branch of `theta` is not a convention: the raw branch refutes `RvM`

`theta` with the *principal* logarithm,
`thetaRaw T = (Complex.log (Complex.Gamma (1/4 + T/2 * I))).im - T/2 * log π`, differs from the
continuous-branch `theta` by `-12 π` at `T = 39.5` (certificate, section 1).  Concretely the
certificate establishes the two numbers used below:

    thetaRaw(39.5)/π          = -6.8539812905751408084833… < -6.85
    arg ζ(1/2+39.5i)/π        = -0.1460187094248591915166… < -0.14

Their sum plus one is `-6.0000…`, which no natural number equals.  Hence: -/

/-- `theta` as the brief writes it, with the principal branch of `Complex.log`. -/
noncomputable def thetaRaw (T : ℝ) : ℝ :=
  (Complex.log (Complex.Gamma (1 / 4 + T / 2 * Complex.I))).im - T / 2 * Real.log Real.pi

/-- **`RvM` with the raw branch is false.**  If Riemann–von Mangoldt were stated with
`thetaRaw`, its right hand side at `T = 39.5` would be `-6`, contradicting `0 ≤ N 39.5`.

The two numerical premises are the certificate's; they cannot be discharged inside Lean without
the enclosures, and that is the point of the section: they are what distinguishes a true
statement (`theta` continuous, `theta 0 = 0`) from a false one.  Note also that the branch
defect is `-12π = 2π·(-6)`, an *even* multiple, so no choice of branch makes the right hand side
equal to `6` other than the continuous one: the alternatives are `6 - 2k` for `k : ℤ`. -/
theorem raw_branch_refutes_rvm
    (hRvM : (N T₀ : ℝ) = thetaRaw T₀ / Real.pi + 1
      + Complex.arg (riemannZeta (1 / 2 + T₀ * Complex.I)) / Real.pi)
    (hraw : thetaRaw T₀ / Real.pi < -6.85)
    (harg : Complex.arg (riemannZeta (1 / 2 + T₀ * Complex.I)) / Real.pi < -0.14) :
    False := by
  have h0 : (0 : ℝ) ≤ (N T₀ : ℝ) := Nat.cast_nonneg _
  linarith

/-- The arithmetic behind the last sentence: a `2π k` branch defect moves `theta/π` by the even
integer `2k`, so `RvM`'s right hand side by `2k` and `N` by `2k`.  With `k = -6` (the defect
`-12π` measured by the certificate) the value `6` becomes `-6`. -/
theorem branch_shift (θ : ℝ) (k : ℤ) :
    (θ + 2 * Real.pi * k) / Real.pi = θ / Real.pi + 2 * k := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **The endgame, instantiated at the certificate's numbers.**  For *any* function `θ`, if
Riemann–von Mangoldt holds at `T₀ = 39.5` with `θ` and the principal argument of `ζ`, and the two
quantities lie in the certificate's width-`1e-12` boxes (section 2, where they do), then
`N 39.5 = 6`.

The general reduction from the brief's 1 %-wide boxes is direction d1's; this is the same proof at
the certificate's precision, and it is here so that the file ends on a statement about the
project's own `N`: the certificate's boxes are what `hθ`/`ha` below are *true* at. -/
theorem N_eq_six_of_certificate_boxes (θ : ℝ → ℝ)
    (hRvM : (N T₀ : ℝ) = θ T₀ / Real.pi + 1
      + Complex.arg (riemannZeta (1 / 2 + T₀ * Complex.I)) / Real.pi)
    (hθ : θ T₀ / Real.pi ∈ Set.Ioo 5.146018709424 5.146018709425)
    (ha : Complex.arg (riemannZeta (1 / 2 + T₀ * Complex.I)) / Real.pi ∈
      Set.Ioo (-0.146018709425) (-0.146018709424)) :
    N T₀ = 6 := by
  obtain ⟨hθ₁, hθ₂⟩ := hθ
  obtain ⟨ha₁, ha₂⟩ := ha
  have hN : ∀ n : ℕ, (5.999999999999 : ℝ) < (n : ℝ) → (n : ℝ) < 6.000000000001 → n = 6 := by
    intro n h₁ h₂
    have h5 : 5 < n := by exact_mod_cast (show (5 : ℝ) < (n : ℝ) by linarith)
    have h7 : n < 7 := by exact_mod_cast (show (n : ℝ) < 7 by linarith)
    omega
  refine hN (N T₀) ?_ ?_ <;> rw [hRvM] <;> linarith

#print axioms ordinate_intervals_ordered
#print axioms six_disjoint_intervals_below_T₀
#print axioms cancellation
#print axioms cancellation_one_percent
#print axioms raw_branch_refutes_rvm
#print axioms branch_shift
#print axioms N_eq_six_of_certificate_boxes

end ZetaCertificateD
