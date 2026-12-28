# Gaussian special case of the archimedean identity (4.3)/(4.6) and of Weil's explicit formula

Member `m6`, swarm `smxv585ng`, direction `d6`.

Files (in this directory):
- `GaussianWeil.lean` (self-contained, imports `Mathlib` and the base file `weil_explicit_formula.lean` copied from `results/lean/weil_positivity/`).
- `weil_explicit_formula.lean` / `weil_explicit_formula.olean` — untouched copy of the accepted base file (namespace `WeilEF`).
- `REPORT.md` — this report.

Rebuild command (from this directory):

```
LEAN_PATH="$PWD:$LEAN_PATH" lean GaussianWeil.lean
```

Exit code 0. Axiom audit (last lines of `GaussianWeil.lean`, see `audit.log`): every `#print axioms` line is
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide` or `axiom`.

## What is proved

All theorem names below are in namespace `GaussianWeil`. `gauss a u = exp(-a u²)`.

### Gaussian transforms (unconditional)

| theorem | statement | note equation |
|---|---|---|
| `fhat_gauss` | `fhat (gauss a) z = √(π/a) exp(-z²/(4a))` for `a>0`, in `WeilEF.fhat` convention `∫ g(u)e^{izu}du` | §1 Fourier convention, (4.9) first formula |
| `integral_gauss_cos` | `∫ u, gauss a u * cos(t u) = √(π/a) exp(-t²/(4a))` | real form of the above |
| `Phi_gauss` | `Phi (gauss a) s = √(π/a) exp((s-1/2)²/(4a))` | §1, (4.9) |
| `convSelf_gauss` | `convSelf (gauss a) u = √(π/(2a)) exp(-a u²/2)` | (4.9) second formula |
| `Phi_convSelf_gauss` | `Phi (convSelf (gauss a)) s = (Phi (gauss a) s)²` | (4.1)/(4.9) Fourier-side product |

### Archimedean kernel and the Gaussian archimedean identity

The kernel `archK t x = 2(e^{-2x} - e^{-x/2} cos(tx))/(1 - e^{-2x})` of (4.5) is defined in
`GaussianWeil.archK` (same formula as the leftover `Arch.archK`).

- `archK_abs_le` (unconditional): for `x>0`, `|archK t x| ≤ 3(4+t²)e^{-x/2}`.
- `integrable_archK` (unconditional): `archK t · ∈ L¹(0,∞)`.
- `GaussDigammaCosine` (hypothesis, exactly (4.5)):
  `∀ t, Re ψ(1/4 + it/2) = -γ + ∫_0^∞ archK t x dx`.
- `phi a t = ∫ u, gauss a u * cos(t u) = √(π/a) e^{-t²/(4a)}` (`phi_eq_exp`).
- `integral_phi_eq`, `integral_phi_cos`, `integral_archK_phi`: the three evaluations
  `∫ φ_a = 2π`, `∫ φ_a(t)cos(tx) = 2π g_a(x)`,
  `∫ φ_a(t) archK(t,x) dt = 2π · 2(e^{-2x} - e^{-x/2}g_a(x))/(1-e^{-2x})`.
- `integrable_phi_archK`: joint integrability needed for Fubini.
- **`archIntegral_gauss`** (main conditional theorem):
  for `a>0`, assuming `GaussDigammaCosine`,
  `archIntegral (gauss a) = archXFull (gauss a)`
  where `archXFull g = -(γ+logπ)g(0) + ∫_0^∞ 2(e^{-2x}g(0) - e^{-x/2}g(x))/(1-e^{-2x}) dx`
  is the full-line form (4.6) of the note. This is exactly the Gaussian instance of (4.6);
  equivalently the `L → ∞` form of (4.3).

Proof: substitute (4.5) into `archIntegral`, split off `-(γ+logπ)∫φ_a = -2π(γ+logπ)`,
interchange the `t`- and `x`-integrals by Fubini using `archK_abs_le`, evaluate the inner
`t`-integral by `integral_archK_phi`, and divide by `2π`.

### Arithmetic side and the Gaussian explicit formula

- `summable_vonMangoldt_gauss` (unconditional): `n ↦ Λ(n)/√n · gauss a (log n)` is summable for `a>0`.
- `gaussianGeometricSide` and **`gaussianGeometricSide_eq`** (unconditional): the explicit
  geometric side (4.11) of the note for `f_a(x)=e^{-a x²}`, namely
  `2(π/a)e^{1/(8a)} - (γ+logπ)√(π/(2a)) + ∫_0^∞ 2[e^{-2x}√(π/(2a)) - e^{-x/2}√(π/(2a))e^{-a x²/2}]/(1-e^{-2x}) dx
   - 2 Σ_n Λ(n)/√n · √(π/(2a)) e^{-a(log n)²/2}`.
- `GaussianExplicitFormula a` and `GaussianExplicitFormula31 a`: the statements (3.2) and
  (3.1) restricted to the Gaussian `gauss a` (they are the specialisations of the base
  `WeilEF.ExplicitFormula` / `ExplicitFormula31` to `gauss a`).
- `gaussianExplicitFormula31_iff` (unconditional): `(3.1) ↔ (3.2)` for Gaussians.
- `gaussianExplicitFormula_iff_archXFull` (assuming `GaussDigammaCosine`): the Gaussian
  explicit formula is equivalent to its version with `archXFull` in place of `archIntegral`.
- **`tendsto_Qtrunc_gauss`**: assuming `GaussDigammaCosine` and `GaussianExplicitFormula a`,
  `Qtrunc (gauss (2a)) T → gaussianGeometricSide (2a)` as `T → ∞`.
  This is the conditional form of (4.10)–(4.11): the zero side `Q(f_a)` equals the
  prime-only geometric side.

## What is hypothesised vs proved

- Proved unconditionally: all Gaussian Fourier/Mellin/convolution identities, all kernel
  estimates and integrals, the explicit geometric side (4.11), summability of the Gaussian
  prime sum, and the equivalence (3.1)↔(3.2) for Gaussians.
- Proved conditionally on the single hypothesis `GaussDigammaCosine` (= note (4.5)):
  `archIntegral_gauss` (Gaussian (4.6)), `gaussianExplicitFormula_iff_archXFull`, and
  (together with `GaussianExplicitFormula a`) `tendsto_Qtrunc_gauss` ((4.10)–(4.11)).
- Not proved here: (4.5) itself (Gauss's digamma representation; Mathlib TODO) and the
  Gaussian explicit formula (3.2) itself (the zero-sum/contour step). No axiom or `sorry`
  is used; these remain named hypotheses.

## Axiom output

`lean GaussianWeil.lean` exit 0; all audited theorems print
`[propext, Classical.choice, Quot.sound]` (see `audit.log`).
