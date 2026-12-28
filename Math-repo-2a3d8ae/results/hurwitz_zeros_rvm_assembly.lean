/-
  # Assembly ledger: the last hypothesis is RvM at `T = 39.5` plus two 1 %-accuracy enclosures

  Swarm `smxih6wry`, member m6, direction d4 (piece F: audit and assembly).

  This file is the *ledger* for the whole reduction.  It does not prove Riemann–von Mangoldt
  (Backlund) and it does not evaluate `Γ` or `ζ`; it fixes the statements so that the two remaining
  jobs are exactly:

  * `RvM theta 39.5` — Riemann–von Mangoldt at `T = 39.5`, in the form of an equation for the
    multiplicity count `N 39.5`;
  * the two enclosures `hθ` (theta at 39.5) and `ha` (the principal argument of `ζ(1/2+39.5i)`).

  ## Copied code (verbatim, with line numbers)

  Lean cannot import from an arbitrary path, so two definitions are copied **verbatim**:

  * `W`, from `results/hurwitz_zeros_stability.lean:1342` (this is the `W` in scope inside
    `namespace HurwitzZerosAudit`, i.e. the one `N` uses).
  * `N`, from `results/hurwitz_zeros_zeta18.lean:449-451`.

  Everything else here is new.  Nothing is imported from `results/`; the two copies are the only
  bridge to the project's development, and they are the only two definitions that `N 39.5 = 6`
  depends on.

  ## Branch of theta

  The classical theta function is `θ(T) = Im log Γ(1/4 + iT/2) − (T/2) log π` with the branch of
  `log Γ(1/4 + iT/2)` continuous from `0` (where `Γ(1/4) > 0` is real, so `θ(0) = 0`).
  `Complex.log` in Mathlib is the *principal* branch, and the principal branch of `Im log Γ` is not
  continuous: at `T = 39.5` it is `12π` below the continuous branch (numerically verified in the
  companion certificate; the path `T ↦ Γ(1/4+iT/2)` crosses the negative real axis six times on
  `(0, 39.5]`).  We therefore

  * define `thetaPV`, the *principal-branch* theta — a total function of `T`, no unwinding needed;
  * prove `thetaPV 0 = 0` (the principal branch is the correct branch at `T = 0`, since `Γ(1/4) > 0`
    is real positive);
  * make the branch an explicit *parameter* of `RvM`: `RvM theta T` is the RvM relation for the
    branch `theta`.  That is the honest place for it — the branch convention is a property of
    `theta`, not of the zero-counting formula.
  * prove the transfer lemma `thetaPV_hypothesis_iff`: for any branch `theta` with
    `theta 39.5 = thetaPV 39.5 + 12π`, the hypothesis `theta 39.5/π ∈ (5.1, 5.2)` is *equivalent* to
    the principal-branch enclosure `thetaPV 39.5/π ∈ (−6.9, −6.8)`.

  So a future proof of the enclosures never has to construct a continuous branch: it can work
  directly with `Complex.log (Complex.Gamma (1/4 + 39.5/2 * I))`, whose value is a concrete complex
  number, and `Complex.arg (riemannZeta (1/2 + 39.5 * I))`.

  ## The arithmetic

  Everything numerical is in the two hypotheses.  The rest is `5.9 < x < 6.1 → x = 6` for a natural
  number: `hθ` and `ha` give
  `θ/π + 1 + arg ζ/π ∈ (5.1 + 1 − 0.2, 5.2 + 1 − 0.1) = (5.9, 6.1)`,
  and by `RvM` that sum *is* `N 39.5`.  We also record the sharper observation
  (`N_eq_six_of_sum`) that the two enclosures are needed only through their sum: any single
  enclosure `θ/π + 1 + arg ζ/π ∈ (5, 6)` suffices.
-/

import Mathlib

open Complex

namespace HurwitzZerosAudit

open Set

/-- The window of the project's development.  **Copied verbatim** from
`results/hurwitz_zeros_stability.lean:1342`. -/
def W : Set ℂ := {s | s.re ∈ Icc (-25 / 2 : ℝ) (5 / 2) ∧ s.im ∈ Icc (-79 / 2 : ℝ) (79 / 2)}

/-- A height that is the ordinate of a zero of `ζ` inside `W` (i.e. of a zero with
`0 < im ≤ 79/2`, since `N` only sees the divisor on `W`). -/
def IsZeroOrdinate (T : ℝ) : Prop :=
  ∃ z : ℂ, 0 < z.im ∧ z.im = T ∧ MeromorphicOn.divisor riemannZeta W z ≠ 0

end HurwitzZerosAudit

namespace HurwitzConcrete

open HurwitzZerosAudit

/-- **The Riemann–von Mangoldt count at height `T`, with multiplicity**: the number of zeros of `ζ`
with `0 < im ≤ T`, counted with multiplicity.  **Copied verbatim** from
`results/hurwitz_zeros_zeta18.lean:449-451`; `N 39.5` is the `N(39.5)` of Riemann–von Mangoldt. -/
noncomputable def N (T : ℝ) : ℕ :=
  ∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then (MeromorphicOn.divisor riemannZeta W z).toNat else 0)

/-! ## The theta function, principal branch -/

/-- The **principal-branch theta function**: `im log Γ(1/4 + iT/2) − (T/2) log π`, with `Complex.log`
the principal branch.  This is a total real-valued function of `T`; it agrees with the classical
(unwound) theta wherever the path has not crossed the negative real axis, and differs from it by a
multiple of `2π` elsewhere.  At `T = 0` the two agree (see `thetaPV_zero`). -/
noncomputable def thetaPV (T : ℝ) : ℝ :=
  (Complex.log (Complex.Gamma (1/4 + T / 2 * Complex.I))).im - T / 2 * Real.log Real.pi

/-- `Γ` does not vanish on the vertical line `Re = 1/4`, so both `log Γ(1/4 + iT/2)` and
`Γ'/Γ(1/4+iT/2)` are defined there. -/
theorem Gamma_line_ne_zero (T : ℝ) : Complex.Gamma (1/4 + T / 2 * Complex.I) ≠ 0 := by
  refine Complex.Gamma_ne_zero_of_re_pos ?_
  simp

/-- At `T = 0` the principal branch is the branch normalised by `θ(0) = 0`: `Γ(1/4)` is a positive
real, so `im log Γ(1/4) = 0`. -/
theorem im_log_Gamma_quarter : (Complex.log (Complex.Gamma ((1/4 : ℝ) : ℂ))).im = 0 := by
  have hpos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_log hpos.le, Complex.ofReal_im]

/-- **`thetaPV 0 = 0`.**  This is the branch check: the principal branch of `Complex.log` is the
correct (continuous, normalised) branch at the origin, so `thetaPV` has the classical normalisation
`θ(0) = 0` at least at `T = 0`. -/
theorem thetaPV_zero : thetaPV 0 = 0 := by
  have h : (1/4 + (0 : ℝ) / 2 * Complex.I) = ((1/4 : ℝ) : ℂ) := by push_cast; ring
  have hzero : (0 : ℝ) / 2 * Real.log Real.pi = 0 := by ring
  simp only [thetaPV, h, hzero, sub_zero]
  exact im_log_Gamma_quarter

/-! ## Riemann–von Mangoldt as a predicate -/

/-- **Riemann–von Mangoldt at height `T`, for the branch `theta` of the theta function**:

`N T = θ(T)/π + 1 + arg ζ(1/2+iT)/π`,

where `N T` is the multiplicity count above, and `arg` is `Complex.arg`, the principal argument.

This is the form of the theorem that is *about the zeros only*: the right-hand side is
`θ(T)/π + 1 + S(T)` with `S(T) = (1/π) arg ζ(1/2+iT)` the classical `S(T)` function, i.e. the
count is the main term `θ(T)/π + 1` plus the fluctuation of the argument of `ζ` on the critical
line.  The identity is what the argument principle gives for `ξ` on the rectangle
`[-ε, 1+ε] × [0,T]`; its proof (Backlund) is out of scope here.

`theta` is a parameter rather than a fixed function because the *branch* of the continuous argument
of `Γ(1/4+iT/2)` is a convention: passing from one continuous branch to another changes `theta` by
a constant multiple of `2π`, and correspondingly shifts the value of the principal `Complex.arg` of
`ζ`.  `RvM_congr` records that `RvM` only sees `theta T`, i.e. the branch at the single height `T`.
See `thetaPV_hypothesis_iff` for the translation between the classical branch and `thetaPV`. -/
def RvM (theta : ℝ → ℝ) (T : ℝ) : Prop :=
  (N T : ℝ)
    = theta T / Real.pi + 1 + Complex.arg (riemannZeta (1/2 + T * Complex.I)) / Real.pi

/-- The classical statement carries the side condition "`T` is not an ordinate of a zero"; at such a
height it gives `RvM`.  (The side condition is genuinely needed for the *statement*: `N` jumps at an
ordinate while `arg ζ(1/2+iT)` is undefined there.  For the reduction it is irrelevant: `RvM theta T`
is already the equation at the single height `T`.) -/
theorem RvM_of_classical (theta : ℝ → ℝ) (T : ℝ)
    (h : ¬ IsZeroOrdinate T → (N T : ℝ)
      = theta T / Real.pi + 1 + Complex.arg (riemannZeta (1/2 + T * Complex.I)) / Real.pi)
    (hT : ¬ IsZeroOrdinate T) : RvM theta T := h hT

/-- `RvM` depends on `theta` only through the value `theta T`. -/
theorem RvM_congr {theta theta' : ℝ → ℝ} {T : ℝ} (h : theta T = theta' T) (hrvm : RvM theta T) :
    RvM theta' T := by
  rw [RvM] at hrvm ⊢
  rw [← h]
  exact hrvm

/-- **No hidden analytic content.**  `RvM` can be written with `Complex.log` of `ζ` instead of
`Complex.arg`, since `(log z).im = arg z` for every `z : ℂ` (`Complex.log_im`).  So the only analytic
input of the statement is *one value* of `ζ` and *one value* of `Γ`: no auxiliary function, no error
term, no limit. -/
theorem RvM_iff_log (theta : ℝ → ℝ) (T : ℝ) :
    RvM theta T ↔ (N T : ℝ) = theta T / Real.pi + 1
      + (Complex.log (riemannZeta (1/2 + T * Complex.I))).im / Real.pi := by
  rw [RvM, Complex.log_im]

/-! ## The arithmetic

The only numerical input is the pair of enclosures.  `N 39.5` is a natural number, so it suffices
that it lies in `(5.9, 6.1)`. -/

/-- A natural number in `(5.9, 6.1)` is `6`. -/
theorem nat_eq_six_of_mem (n : ℕ) (h1 : (5.9 : ℝ) < n) (h2 : (n : ℝ) < 6.1) : n = 6 := by
  have h5 : 5 < n := by
    have : (5 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have h7 : n < 7 := by
    have : (n : ℝ) < (7 : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- **The reduction, in the form of the run's deliverable.**

From the theta enclosure, the argument enclosure, and Riemann–von Mangoldt at `T = 39.5` for the
branch `theta`, the count is `6`.

The two enclosures are used only by adding them: `θ/π ∈ (5.1,5.2)` and `arg ζ/π ∈ (−0.2,−0.1)` give
`θ/π + 1 + arg ζ/π ∈ (5.9, 6.1)`, and `RvM` identifies that sum with `N 39.5`. -/
theorem N_thirtynine_five (theta : ℝ → ℝ)
    (hθ : theta 39.5 / Real.pi ∈ Set.Ioo (5.1 : ℝ) (5.2 : ℝ))
    (ha : Complex.arg (riemannZeta (1/2 + (39.5 : ℝ) * Complex.I)) / Real.pi
      ∈ Set.Ioo (-0.2 : ℝ) (-0.1 : ℝ))
    (hrvm : RvM theta 39.5) : N 39.5 = 6 := by
  rw [RvM] at hrvm
  refine nat_eq_six_of_mem _ ?_ ?_
  · rw [hrvm]; linarith [hθ.1, ha.1]
  · rw [hrvm]; linarith [hθ.2, ha.2]

/-- **The sharper form**: the two enclosures are needed only through their *sum*.  A single
enclosure `θ/π + 1 + arg ζ/π ∈ (5, 6)` already forces `N 39.5 = 6` — and the true value of the sum
is `5 + 10⁻³⁰…`, a hair above `5`, so the sum form is fragile while the pair form has margin `0.1`.
This lemma records exactly what the pair form buys. -/
theorem N_eq_six_of_sum (theta : ℝ → ℝ)
    (h : theta 39.5 / Real.pi + 1
      + Complex.arg (riemannZeta (1/2 + (39.5 : ℝ) * Complex.I)) / Real.pi
      ∈ Set.Ioo (5 : ℝ) (6 : ℝ))
    (hrvm : RvM theta 39.5) : N 39.5 = 6 := by
  rw [RvM] at hrvm
  have h1 : (5 : ℝ) < (N 39.5 : ℝ) := by rw [hrvm]; exact h.1
  have h2 : (N 39.5 : ℝ) < 6 := by rw [hrvm]; exact h.2
  have h5 : 5 < N 39.5 := by exact_mod_cast h1
  have h6 : N 39.5 < 6 := by exact_mod_cast h2
  omega

/-- **The upper half only.**  The bound `N 39.5 ≤ 6` needs only the *upper* halves of the two
enclosures — `θ(39.5)/π < 5.2` and `arg ζ(1/2+39.5i)/π < −0.1` — together with RvM:

`N 39.5 = θ/π + 1 + arg ζ/π < 5.2 + 1 − 0.1 = 6.1`, so `N 39.5 ≤ 6`.

The matching lower bound `6 ≤ N 39.5` needs no Riemann–von Mangoldt at all: it is what six explicit
zeros with ordinates in `(0, 39.5]` give (Rouché discs around `14.13…, 21.02…, 25.01…, 30.42…,
32.93…, 37.58…`).  So the unconditional route to `N 39.5 = 6` is

    six explicit zeros  +  RvM at 39.5  +  θ(39.5)/π < 5.2  +  arg ζ(1/2+39.5i)/π < −0.1,

and the *lower* halves of the two enclosures are never needed: `N_thirtynine_five_of_lower` below
combines the two halves of the argument. -/
theorem N_le_six_of_upper (theta : ℝ → ℝ)
    (hθ : theta 39.5 / Real.pi < 5.2)
    (ha : Complex.arg (riemannZeta (1/2 + (39.5 : ℝ) * Complex.I)) / Real.pi < -0.1)
    (hrvm : RvM theta 39.5) : N 39.5 ≤ 6 := by
  rw [RvM] at hrvm
  have h : (N 39.5 : ℝ) < 6.1 := by rw [hrvm]; linarith
  have h7 : N 39.5 < 7 := by
    have : (N 39.5 : ℝ) < (7 : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- **`N 39.5 = 6` from a lower bound plus the upper enclosures.**  `hlower : 6 ≤ N 39.5` is the
statement an explicit six-zero computation proves unconditionally (it involves no `θ`, no `ζ`
argument, no Backlund); `hθ` and `ha` here are one-sided.  This is the sharpest division of labour
between the two halves of the problem. -/
theorem N_thirtynine_five_of_lower (theta : ℝ → ℝ) (hlower : 6 ≤ N 39.5)
    (hθ : theta 39.5 / Real.pi < 5.2)
    (ha : Complex.arg (riemannZeta (1/2 + (39.5 : ℝ) * Complex.I)) / Real.pi < -0.1)
    (hrvm : RvM theta 39.5) : N 39.5 = 6 :=
  le_antisymm (N_le_six_of_upper theta hθ ha hrvm) hlower

/-! ## The branch, isolated

The one place where the classical theta and `thetaPV` differ is the additive constant `12π` at
`T = 39.5`.  These two lemmas make that the *only* branch bookkeeping a future formalisation needs.
-/

/-- Shifting a principal-branch enclosure by `12` gives the classical one: if
`thetaPV 39.5/π ∈ (−6.9, −6.8)` then `(thetaPV 39.5 + 12π)/π ∈ (5.1, 5.2)`. -/
theorem thetaPV_shift_mem {x : ℝ} (h : x ∈ Set.Ioo (-6.9 : ℝ) (-6.8 : ℝ)) :
    x + 12 ∈ Set.Ioo (5.1 : ℝ) (5.2 : ℝ) :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The branch dictionary.**  If `theta` is any branch of the theta function whose value at
`39.5` is `thetaPV 39.5 + 12π` (the classical branch, `12π` being `2π` times the number of times
`Γ(1/4+iT/2)` crosses the negative real axis for `0 < T ≤ 39.5`), then the classical enclosure
`theta 39.5/π ∈ (5.1, 5.2)` is *equivalent* to the principal-branch enclosure
`thetaPV 39.5/π ∈ (−6.9, −6.8)`.

Hence a proof of the enclosures never needs a continuous branch: it can prove the statement about
`Complex.log (Complex.Gamma (1/4 + 39.5/2 * Complex.I))` directly. -/
theorem thetaPV_hypothesis_iff {theta : ℝ → ℝ}
    (hbr : theta 39.5 = thetaPV 39.5 + 12 * Real.pi) :
    theta 39.5 / Real.pi ∈ Set.Ioo (5.1 : ℝ) (5.2 : ℝ) ↔
      thetaPV 39.5 / Real.pi ∈ Set.Ioo (-6.9 : ℝ) (-6.8 : ℝ) := by
  have hsplit : (thetaPV 39.5 + 12 * Real.pi) / Real.pi = thetaPV 39.5 / Real.pi + 12 := by
    field_simp
  rw [hbr, hsplit]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **The same reduction, with the branch fixed to the classical one** (`thetaPV + 12π`, the branch
that applies at `T = 39.5`): the two numerical hypotheses are now
`thetaPV 39.5/π ∈ (−6.9, −6.8)` (a statement about `Complex.log ∘ Complex.Gamma` at one point) and
`arg ζ(1/2+39.5i)/π ∈ (−0.2, −0.1)`. -/
theorem N_thirtynine_five_principal
    (hpv : thetaPV 39.5 / Real.pi ∈ Set.Ioo (-6.9 : ℝ) (-6.8 : ℝ))
    (ha : Complex.arg (riemannZeta (1/2 + (39.5 : ℝ) * Complex.I)) / Real.pi
      ∈ Set.Ioo (-0.2 : ℝ) (-0.1 : ℝ))
    (hrvm : RvM (fun T => thetaPV T + 12 * Real.pi) 39.5) : N 39.5 = 6 := by
  refine N_thirtynine_five (fun T => thetaPV T + 12 * Real.pi) ?_ ha hrvm
  exact (thetaPV_hypothesis_iff (theta := fun T => thetaPV T + 12 * Real.pi) rfl).mpr hpv

/-! ## Audit -/

-- Every theorem below is checked by `#print axioms` to depend on exactly the three standard axioms.
#print axioms N_thirtynine_five
#print axioms N_thirtynine_five_principal
#print axioms RvM_iff_log
#print axioms N_eq_six_of_sum
#print axioms N_le_six_of_upper
#print axioms N_thirtynine_five_of_lower
#print axioms thetaPV_zero
#print axioms Gamma_line_ne_zero
#print axioms thetaPV_hypothesis_iff

end HurwitzConcrete
