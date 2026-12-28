/-
  # Piece B + C: Riemann–von Mangoldt as a statement, and the arithmetic that pins `N 39.5`.

  Swarm `smxih6wry`, member m3, direction d1.

  ## What this file is

  The project's zero-count theorem (`results/hurwitz_zeros_zeta18.lean`) reads

      theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18

  where `N T` is the multiplicity count of zeros of `ζ` with `0 < im ≤ T`.  The single numerical
  hypothesis left in the whole development is `hRvM`.  This file replaces it by its *content*:

  * `theta T k`   — the Riemann–Siegel theta value, with the branch recorded as explicit **data**
    (an integer `k`, in units of `2π`), because `Im log Γ(1/4 + iT/2)` is only defined modulo `2π`
    and Mathlib's `Complex.log` is the principal branch;
  * `RvM k T`     — **Riemann–von Mangoldt**, exact form: `N T = θ(T)/π + 1 + arg ζ(1/2+iT)/π`.
    This is *the* statement here; nothing in this file proves it, and nothing can without Backlund;
  * `N_eq_six_of_interval` / `N_thirtynine_five` — **the arithmetic**: `RvM 6 39.5` plus the two
    1 %-accuracy enclosures `θ(39.5)/π ∈ (5.1, 5.2)` and `arg ζ(1/2+39.5i)/π ∈ (-0.2, -0.1)`
    give `N 39.5 = 6`.

  So the last hypothesis of the development becomes `RvM 6 39.5` together with two *explicit real
  intervals* — and the reduction between them is proved here.

  ## The branch, and why `k` is a parameter

  `θ(T) = Im log Γ(1/4+iT/2) − (T/2) log π`.  The classical function is the continuous lift normalised
  by `θ(0) = 0`; `θ(T)/π` already exceeds `1` near `T ≈ 4` and grows like `(T/2π) log(T/2πe)`, so *no*
  formula built from a principal-branch complex logarithm can produce it — the two differ by
  `2π k(T)` with `k(T) ∈ ℤ` an honest winding number of `Γ(1/4+iT/2)` about `0`.  We therefore expose
  `k` in the definition, which makes every statement below unambiguous, and record the one value used:

      k = 6 at T = 39.5,   i.e.  Im log Γ(1/4 + 19.75 i) − (principal value) = 37.699... = 12 π.

  (`certify.py` in this directory checks that at 50 digits, and checks `θ(0) = 0`: `Γ(1/4) > 0` real.)
  That `k = 6` is a piece-A obligation (a winding-number computation for `Γ` on `[0, 39.5]`); nothing
  here assumes it, because it is only ever *hypothesised*, through `hθ`.

  `lean rvm_reduction.lean` — exit 0, no `sorry`, no `admit`, no `axiom`.
-/
import Mathlib

open Complex

namespace HurwitzRvM

/-! ## 1. The zero count `N` (copied verbatim from `results/hurwitz_zeros_zeta18.lean`) -/

/-- The window `W = [-25/2, 5/2] × [-79/2, 79/2]`.  **Copied verbatim** from
`results/hurwitz_zeros_zeta18.lean`, line 82, where it is `HurwitzZerosAudit.W`. -/
def W : Set ℂ := {s | s.re ∈ Set.Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Set.Icc (-79 / 2 : ℝ) (79 / 2)}

/-- **The Riemann–von Mangoldt count at height `T`**: the number of zeros of `ζ` with
`0 < im ≤ T`, counted with multiplicity.  **Copied verbatim** from
`results/hurwitz_zeros_zeta18.lean`, lines 449–451, where it is `HurwitzConcrete.N`; there `W` is
`HurwitzZerosAudit.W`, which is the `W` above by construction. -/
noncomputable def N (T : ℝ) : ℕ :=
  ∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)

/-- `ζ` on the critical line. -/
noncomputable def zetaCritical (T : ℝ) : ℂ := riemannZeta ((1 / 2 : ℂ) + (T : ℂ) * Complex.I)

/-! ## 2. The theta function, with the branch exposed -/

/-- `Im log Γ(1/4 + iT/2) − (T/2) log π` with `Complex.log` the **principal** branch: the literal
formula of the problem statement.  It agrees with the classical Riemann–Siegel `θ` only up to a
multiple of `2π`; see `theta`. -/
noncomputable def thetaPrincipal (T : ℝ) : ℝ :=
  (Complex.log (Complex.Gamma ((1 / 4 : ℝ) + T / 2 * Complex.I))).im - T / 2 * Real.log Real.pi

/-- **The Riemann–Siegel theta value** `θ(T)`, with the branch recorded: `k : ℤ` is the winding
integer, so that `theta T k = thetaPrincipal T + 2π k`.  The classical `θ` is `theta T k` for the
`k` that makes `T ↦ θ(T)` continuous with `θ(0) = 0`, namely `k = 0` at `T = 0` (where `Γ(1/4) > 0`
is real, so the principal branch already agrees) and `k = 6` at `T = 39.5`. -/
noncomputable def theta (T : ℝ) (k : ℤ) : ℝ :=
  thetaPrincipal T + 2 * Real.pi * (k : ℝ)

theorem theta_def (T : ℝ) (k : ℤ) :
    theta T k = (Complex.log (Complex.Gamma ((1 / 4 : ℝ) + T / 2 * Complex.I))).im
      - T / 2 * Real.log Real.pi + 2 * Real.pi * (k : ℝ) := rfl

/-- The branch is exactly a `2π` period: shifting `k` shifts `theta` by `2π m`. -/
theorem theta_add (T : ℝ) (k m : ℤ) :
    theta T (k + m) = theta T k + 2 * Real.pi * (m : ℝ) := by
  simp only [theta, thetaPrincipal]
  push_cast
  ring

/-- **`θ(0) = 0` with the right branch**: `k = 0`.  `Γ(1/4)` is a positive real, so the principal
value of `log Γ(1/4)` is already real and the classical normalisation is the principal one. -/
theorem theta_zero : theta 0 0 = 0 := by
  have harg : ((1 / 4 : ℝ) + (0 : ℝ) / 2 * Complex.I) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  have hG : Complex.Gamma ((1 / 4 : ℝ) : ℂ) = ((Real.Gamma (1 / 4) : ℝ) : ℂ) :=
    Complex.Gamma_ofReal (1 / 4)
  have hpos : (0 : ℝ) < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  simp only [theta, thetaPrincipal, harg, hG]
  rw [← Complex.ofReal_log hpos.le]
  simp

/-! ## 3. Riemann–von Mangoldt, as a statement -/

/-- **Riemann–von Mangoldt at height `T`, exact form** (Riemann 1859, von Mangoldt 1895; the exact
version is Backlund's):

    `N(T) = θ(T)/π + 1 + (1/π) arg ζ(1/2 + iT)`,

where `N(T)` is the multiplicity count of zeros with `0 < im ≤ T` (the `N` of
`results/hurwitz_zeros_zeta18.lean`), `θ(T)` is the Riemann–Siegel theta value with branch `k`,
and `arg` is the principal argument `Complex.arg`.

Notes on the statement, so that it is exactly what it claims to be:

* It is **an equation about zeros** — the left side is a multiplicity count — and analytic data,
  `θ(T)` and `arg ζ(1/2+iT)`; it contains no error term, no `O(·)`, no unproved auxiliary function.
* `arg ζ(1/2+iT)` (principal) is the continuous-variation argument of `ζ` along `2 → 2+iT → 1/2+iT`
  reduced modulo `2π`; the two agree at heights `T` that are *not* ordinates of a zero of `ζ`, which
  is the only case in which the classical formula is asserted.  At `T = 39.5` there is no zero
  (ζ(1/2+39.5i) ≈ 1.7309, `certify.py`), and the branch `k = 6` is the classical one, so
  `RvM 6 39.5` *is* the classical Riemann–von Mangoldt formula at `T = 39.5`.
* Nothing here assumes it: `RvM` is a `Prop`, and the theorems below take it as a hypothesis.

Proving it means Backlund's theorem — the argument principle on the critical strip, Stirling's
formula and the functional equation — and is out of scope for this run; stating it exactly is the
point of this definition. -/
def RvM (k : ℤ) (T : ℝ) : Prop :=
  ((N T : ℕ) : ℝ) = theta T k / Real.pi + 1 + Complex.arg (zetaCritical T) / Real.pi

/-- `RvM` is stated with `N` and nothing else on the left: it determines the zero count. -/
theorem RvM_N_eq {k : ℤ} {T : ℝ} (h : RvM k T) :
    ((N T : ℕ) : ℝ) = theta T k / Real.pi + 1 + Complex.arg (zetaCritical T) / Real.pi := h

/-- **The branch is pinned by `RvM`.**  Two branches satisfying Riemann–von Mangoldt at the same
height are equal: the count and `arg ζ(1/2+iT)` are branch-free, so `2π k = 2π k'`.  (This is why
`k` may be regarded as determined, not chosen.) -/
theorem RvM_branch_unique {k k' : ℤ} {T : ℝ} (h : RvM k T) (h' : RvM k' T) : k = k' := by
  rw [RvM] at h h'
  have hAB : theta T k / Real.pi + 1 + Complex.arg (zetaCritical T) / Real.pi
      = theta T k' / Real.pi + 1 + Complex.arg (zetaCritical T) / Real.pi := h.symm.trans h'
  have hA : theta T k / Real.pi = theta T k' / Real.pi :=
    add_right_cancel (add_right_cancel hAB)
  have he : theta T k = theta T k' := by
    have h := congrArg (fun x : ℝ => x * Real.pi) hA
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero, div_mul_cancel₀ _ Real.pi_ne_zero] at h
  simp only [theta, thetaPrincipal] at he
  have h2 : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * (k' : ℝ) := by linarith
  have h3 : (k : ℝ) = (k' : ℝ) := by
    rcases mul_eq_mul_left_iff.mp h2 with h4 | h4
    · exact h4
    · exact absurd h4 (by positivity)
  exact_mod_cast h3

/-! ## 4. Piece C: the arithmetic -/

/-- **A natural number strictly between `5.9` and `6.1` is `6`.**  This is the one piece of
`Nat`-arithmetic the reduction needs, isolated so that it can be reused for any height at which the
two enclosures pin the count. -/
theorem nat_eq_six_of_mem_Ioo {n : ℕ} (h : (n : ℝ) ∈ Set.Ioo (5.9 : ℝ) 6.1) : n = 6 := by
  obtain ⟨h1, h2⟩ := h
  have hle : n ≤ 6 := by
    by_contra hc
    have h7 : (7 : ℕ) ≤ n := by omega
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
    linarith
  have hge : 6 ≤ n := by
    by_contra hc
    have h5 : n ≤ 5 := by omega
    have : (n : ℝ) ≤ 5 := by exact_mod_cast h5
    linarith
  omega

/-- **The reduction, for any branch.**  From

* `hθ : θ(39.5)/π ∈ (5.1, 5.2)`,
* `ha : arg ζ(1/2+39.5i)/π ∈ (-0.2, -0.1)`,
* `hrvm : RvM k 39.5`,

the count is `6`: the two intervals cancel, so the right side of Riemann–von Mangoldt lies strictly
between `5.9` and `6.1`, and the left side is a natural number. -/
theorem N_eq_six_of_interval (k : ℤ)
    (hθ : theta 39.5 k / Real.pi ∈ Set.Ioo (5.1 : ℝ) 5.2)
    (ha : Complex.arg (zetaCritical 39.5) / Real.pi ∈ Set.Ioo (-0.2 : ℝ) (-0.1))
    (hrvm : RvM k 39.5) : N 39.5 = 6 := by
  obtain ⟨h1, h2⟩ := hθ
  obtain ⟨h3, h4⟩ := ha
  rw [RvM] at hrvm
  refine nat_eq_six_of_mem_Ioo ?_
  rw [hrvm]
  constructor <;> linarith

/-- **The hypothesis, pinned down.**  Riemann–von Mangoldt at `T = 39.5` in the classical branch
`k = 6` (the branch of the classical `θ`, i.e. `Im log Γ(1/4 + 19.75 i)` lifted continuously from
`T = 0`), together with the two 1 %-accuracy enclosures, gives `N 39.5 = 6`.

This is the statement that replaces `hRvM : N 39.5 = 6` in
`HurwitzConcrete.Z_one_eq_18_of_rvm`. -/
theorem N_thirtynine_five
    (hθ : theta 39.5 6 / Real.pi ∈ Set.Ioo (5.1 : ℝ) 5.2)
    (ha : Complex.arg (zetaCritical 39.5) / Real.pi ∈ Set.Ioo (-0.2 : ℝ) (-0.1))
    (hrvm : RvM 6 39.5) : N 39.5 = 6 :=
  N_eq_six_of_interval 6 hθ ha hrvm

/-- The same theorem with `θ(39.5)/π` and `arg/π` folded into a single enclosure of the *right side*
of Riemann–von Mangoldt: `5.9 < rhs < 6.1`.  Some downstream users may prefer this form. -/
theorem N_thirtynine_five_of_rhs
    (h : theta 39.5 6 / Real.pi + 1 + Complex.arg (zetaCritical 39.5) / Real.pi ∈ Set.Ioo (5.9 : ℝ) 6.1)
    (hrvm : RvM 6 39.5) : N 39.5 = 6 := by
  rw [RvM] at hrvm
  refine nat_eq_six_of_mem_Ioo ?_
  rw [hrvm]
  exact h


/-- **`RvM` in the `log ζ` form**, the shape that the argument principle on `ξ` produces:
`N(T) = θ(T)/π + 1 + Im log ζ(1/2+iT)/π`.  Equivalent, since `Complex.log_im : (log z).im = arg z`. -/
theorem RvM_iff_log (k : ℤ) (T : ℝ) :
    RvM k T ↔ ((N T : ℕ) : ℝ) =
      theta T k / Real.pi + 1 + (Complex.log (zetaCritical T)).im / Real.pi := by
  rw [RvM, Complex.log_im]

/-! ## 5. The three open obligations, packaged -/

/-- **Obligation 1** (piece A: an enclosure for `Γ(1/4 + 19.75 i)`): `θ(39.5)/π ∈ (5.1, 5.2)`.
True value `5.146018709424859…`; 1 % accuracy suffices. -/
def ThetaBound : Prop := theta 39.5 6 / Real.pi ∈ Set.Ioo (5.1 : ℝ) 5.2

/-- **Obligation 2** (an enclosure for `ζ(1/2 + 39.5 i)`): `arg ζ(1/2+39.5i)/π ∈ (-0.2, -0.1)`.
True value `-0.146018709424859…`. -/
def ArgBound : Prop := Complex.arg (zetaCritical 39.5) / Real.pi ∈ Set.Ioo (-0.2 : ℝ) (-0.1)

/-- **Obligation 3**: Riemann–von Mangoldt at `T = 39.5`, in the classical branch `k = 6`. -/
def RvmThirtyNine : Prop := RvM 6 39.5

/-- **The reduction, packaged.**  The three obligations imply `N 39.5 = 6`. -/
theorem N_thirtynine_five_of_obligations (h1 : ThetaBound) (h2 : ArgBound) (h3 : RvmThirtyNine) :
    N 39.5 = 6 :=
  N_thirtynine_five h1 h2 h3

end HurwitzRvM

/-! ## Axiom audit -/

#print axioms HurwitzRvM.theta_zero
#print axioms HurwitzRvM.RvM_branch_unique
#print axioms HurwitzRvM.N_thirtynine_five
#print axioms HurwitzRvM.RvM_iff_log
#print axioms HurwitzRvM.N_thirtynine_five_of_obligations
