# Weil explicit formula — archimedean identity (4.3): report (smxv585ng / m3 / d1)

## Outcome

The x-space archimedean identity **(4.3)** is proved **conditionally on the real-part
Gauss–digamma representation (4.5)**.  The exact Lean theorem is

```lean
theorem WeilArch.archimedeanIdentity_from_gauss (hG : WeilArch.GaussDigamma) :
    WeilEF.ArchimedeanIdentity
```

and in general form for every even real `C^∞` test function supported in `[-2L,2L]`:

```lean
theorem WeilArch.archimedeanIdentity_general (hG : GaussDigamma)
    {g : ℝ → ℝ} (hg : EvenRealTest g) {L : ℝ} (0 < L)
    (∀ u : ℝ, 2 * L < |u| → g u = 0) :
    archIntegral g = archX g L
```

(The theorem for `g = f * f` with `supp f ⊆ [-L,L]` is obtained by applying this to
`convSelf f` and using the support estimate `convSelf_support`.)

The only unproved hypothesis is `WeilArch.GaussDigamma` (the real-part form (4.5)):

```lean
def GaussDigamma : Prop :=
  ∀ t : ℝ,
    (Complex.digamma (1 / 4 + (t / 2 : ℂ) * Complex.I)).re =
      -Real.eulerMascheroniConstant +
        ∫ x : ℝ in Set.Ioi (0 : ℝ),
          2 * (Real.exp (-2 * x) - Real.exp (-x / 2) * Real.cos (t * x)) /
            (1 - Real.exp (-2 * x))
```

This is the real part of Gauss's representation (4.4) after the substitution
`s = exp (-2x)`.  `gaussDigamma_iff_arch` proves that this is equivalent to the
leftover `Arch.GaussDigammaIntegral`, because integrability of the `x`-kernel is proved
unconditionally here (`integrable_archK`).  **Neither (4.4) nor (4.5) itself is proved in
this file.**  The explicit formula (3.1)/(3.2) is not touched.

## What is proved

All identities below are in `ArchimedeanIdentity.lean`; the single-file version
`WeilArchimedeanIdentity.lean` contains verbatim copies of the base
`WeilExplicitFormula.lean`, the repaired leftover `Archimedean.lean`, and this proof.

### Main reductions

| Lean declaration | Role / note equation |
|---|---|
| `WeilArch.GaussDigamma` | (4.5), real-part Gauss digamma representation: the single hypothesis |
| `WeilArch.gaussDigamma_iff_arch` | `GaussDigamma ↔ Arch.GaussDigammaIntegral` (integrability of `archK` proved unconditionally) |
| `WeilArch.archIntegral_eq_gauss_eval` | Under (4.5): `archIntegral g = (-log π - γ) g(0) + ∫_{(0,∞)} archXKernel g x`; this is the constant term plus Fourier/Fubini evaluation |
| `WeilArch.archimedeanIdentity_general` | General (4.3) for `g` even `C_c^∞`, `supp g ⊆ [-2L,2L]`, conditional on (4.5) |
| `WeilArch.archimedeanIdentity_from_gauss` | `(4.5) → WeilEF.ArchimedeanIdentity` (the base file's exact target) |
| `WeilArch.archimedeanIdentity_general_arch` / `archimedeanIdentity_from_arch_gauss` | Versions taking the leftover `Arch.GaussDigammaIntegral` directly |
| `WeilArch.weilQ_eq_geometric_of_gauss` | Downstream (4.7): `weilQ_eq_geometric` with (4.3) discharged by `archimedeanIdentity_from_arch_gauss` |
| `WeilArch.weil_criterion_geometric_of_gauss` | Downstream Weil criterion: `RH ↔ GeometricPositivity` from `ExplicitFormula`, `WeilConvergence`, `Arch.GaussDigammaIntegral`, `WeilConverse` |

### Fourier inversion, Fubini and kernel estimates

| Lean declaration | Role / note equation |
|---|---|
| `WeilArch.convSelf_support` | `supp f ⊆ [-L,L] ⇒ supp (f*f) ⊆ [-2L,2L]` |
| `WeilArch.cosine_transform_eq_re_fhat` | `∫ g(u) cos(tu) du = Re (fhat g t)` |
| `WeilArch.integrable_cosine_transform` | integrability of the cosine transform of `g ∈ C_c^∞` |
| `WeilArch.den_pos` | `x > 0 ⇒ 0 < 1 - exp(-2x)` |
| `WeilArch.archK_eq_sub` | splits the kernel `archK t x` into a constant in `t` minus `cos(tx)` term |
| `WeilArch.continuous_fhat_real`, `continuous_phi` | measurability/continuity of `t ↦ fhat g t` and its real part |
| `WeilArch.continuousOn_archK` | joint continuity of `(t,x) ↦ archK t x` on `x > 0` |
| `WeilArch.integrable_archK` | `archK t` is integrable on `(0,∞)` (unconditional, using `Arch.archK_abs_le`) |
| `WeilArch.integrable_archK_mul_phi` | joint integrability needed for Fubini: bound `|archK t x| ≤ 100(1+t²)e^{-x/2}` and `L¹` of `(1+t²)‖fhat g t‖` |
| `WeilArch.integral_cosine_mul_archK` | inner `t`-integral evaluated by Fourier inversion: equals `2π` times the `x`-kernel |
| `WeilArch.integral_archK_swap` | (4.6): Fubini + Fourier inversion gives `2π ∫_{(0,∞)} archXKernel g x` |
| `WeilArch.integrable_phi`, `integral_phi_eq_two_pi_g0`, `integrable_phi_mul_archK_inner` | integrability/linearity pieces used in `archIntegral_eq_gauss_eval` |

### `x`-space kernel, split and tail

| Lean declaration | Role / note equation |
|---|---|
| `WeilArch.archXKernel` | the `x`-space integrand `2(e^{-2x}g(0)-e^{-x/2}g(x))/(1-e^{-2x})` in (4.3) |
| `WeilArch.integrable_exp_neg_half` | `e^{-x/2} ∈ L¹(0,∞)` |
| `WeilArch.continuousOn_archXKernel` | continuity of the `x`-kernel on `x > 0` |
| `WeilArch.archXKernel_near_zero_bound` | boundedness near `0` using differentiability of `g` (MVT for `g` and `exp`) |
| `WeilArch.archXKernel_tail_bound` | decay `|archXKernel g x| ≤ C e^{-x/2}` for `x ≥ 1` |
| `WeilArch.integrable_archXKernel` | global `L¹` integrability of the `x`-kernel on `(0,∞)` |
| `WeilArch.integral_tail_kernel` | `∫_a^∞ 2e^{-2x}/(1-e^{-2x}) dx = -log(1-e^{-2a})` (FTC on `(a,∞)`) |
| `WeilArch.integral_archXKernel_tail` | if `supp g ⊆ [-2L,2L]`, tail equals `-log(1-e^{-4L}) g(0)` |
| `WeilArch.integral_archXKernel_split` | `∫_{(0,∞)} = ∫_{[0,2L]} + ∫_{(2L,∞)}` |

Together these give

```
archIntegral g
  = (-log π - γ) g(0) + ∫_{(0,∞)} archXKernel g x
  = (-log π - γ) g(0) + ∫_{[0,2L]} archXKernel g x
      - log(1 - e^{-4L}) g(0)
  = -(γ + log π + log(1 - e^{-4L})) g(0)
      + ∫_0^{2L} 2(e^{-2x}g(0)-e^{-x/2}g(x))/(1-e^{-2x}) dx
  = archX g L,
```

which is exactly (4.3).

## Leftover repair

`.ultramath/smxv44sf4/m2/Archimedean.lean` was copied to `Archimedean.lean` and its two
end-of-file compile errors were fixed (`integrable_pow_mul` bound mismatch and an
unnecessary `ring` after an already-closed goal).  The copy compiles cleanly with
`lean Archimedean.lean` (exit 0).

## Axioms / no forbidden tactics

No `sorry`, `admit`, `native_decide`, or new `axiom` is used in
`ArchimedeanIdentity.lean`, `Archimedean.lean`, or `WeilArchimedeanIdentity.lean`.

Audit (`Audit.lean`, run after compiling `ArchimedeanIdentity.lean`):

```
'WeilArch.archimedeanIdentity_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.archimedeanIdentity_from_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.archimedeanIdentity_general_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.archimedeanIdentity_from_arch_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.gaussDigamma_iff_arch' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.archIntegral_eq_gauss_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.integral_archK_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.integral_archXKernel_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.weilQ_eq_geometric_of_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeilArch.weil_criterion_geometric_of_gauss' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every `#print axioms` line in the standalone file (including the copied base file) is
`[propext, choice, Quot.sound]` (the same axiom set under the two printing spellings).

## Rebuild commands

The standalone file needs no local `.olean`s (only prebuilt Mathlib):

```bash
cd /workspace/nucleus/work/projects/p-c6a1dcc3e5bb4da2af0a733bdeb9dfe5/repo/.ultramath/smxv585ng/m3
LEAN_PATH="$PWD:$LEAN_PATH" lean WeilArchimedeanIdentity.lean
# exits 0
```

The modular chain is rebuilt by:

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean -o WeilExplicitFormula.olean WeilExplicitFormula.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o Archimedean.olean Archimedean.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ArchimedeanIdentity.olean ArchimedeanIdentity.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean
```

`build.log` records the standalone build (exit 0; only linter warnings inherited from the
base/leftover files); `audit.log` records the axiom output above.

## Files

* `WeilArchimedeanIdentity.lean` — standalone single-file source (base + repaired Arch +
  archimedean proof), 2500+ lines, compiles with `lean`.
* `ArchimedeanIdentity.lean` — main proof module (namespace `WeilArch`).
* `Archimedean.lean` — repaired copy of the previous swarm's leftover.
* `WeilExplicitFormula.lean` — copy of `results/lean/weil_positivity/weil_explicit_formula.lean`.
* `Audit.lean`, `audit.log`, `build.log`.
