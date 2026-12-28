# T3 — Corollary 5.8 (`cor:AP`): the almost-periodic clause

**Deliverable.** `.ultramath/smxp9dhba/m1/CorAP.lean` (self-contained, starts with
`import Mathlib`, 10 135 lines) and this report.

**Status: complete.** The full statement of Corollary 5.8 is formalised, with no
`sorry`, `admit`, `native_decide` or new `axiom`.  `#print axioms` on the headline
theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

## Verification

Run from `.ultramath/smxp9dhba/m1/`:

```text
$ time lean CorAP.lean
real 0m42s
exit 0
$ #print axioms output (tail of the build):
'TwistedOpenAP.cor_AP' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpenAP.SAP_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpenAP.SAP_isNowhereDense' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpenAP.SAP_isMeagre' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpenAP.SAP_compl_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpenAP.exists_realAnalytic_twist_not_mem_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpenAP.isTrigSum_iff_mem_TrigPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(The build log contains only Mathlib deprecation/linter warnings, no errors; a grep for
`sorry`, `admit`, `native_decide`, `^axiom` returns nothing.)

## Formalised statement

The arithmetic setup is `P : TwistedTorus.PellData` (a non-square `D > 1` and `u,v > 0`
with `u² − D v² = 1`, `r = P.r = √D`), exactly the ℤ[√D] setup used in §5 of the paper.

```lean
namespace TwistedOpenAP

abbrev BCF := BoundedContinuousFunction (ℤ × ℤ) ℝ

noncomputable def trigCos (θ : ℝ × ℝ) : BCF :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ × ℤ => Real.cos (2 * Real.pi * (θ.1 * (n.1 : ℝ) + θ.2 * (n.2 : ℝ))))
    1 (fun n => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

noncomputable def trigSin (θ : ℝ × ℝ) : BCF :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ × ℤ => Real.sin (2 * Real.pi * (θ.1 * (n.1 : ℝ) + θ.2 * (n.2 : ℝ))))
    1 (fun n => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

def IsTrigSum (f : BCF) : Prop :=
  ∃ (s : Finset (ℝ × ℝ)) (a b : ℝ × ℝ → ℝ),
    f = ∑ θ ∈ s, (a θ • trigCos θ + b θ • trigSin θ)

noncomputable def TrigPoly : Submodule ℝ BCF :=
  Submodule.span ℝ (Set.range trigCos ∪ Set.range trigSin)

noncomputable def TrigPolyAlgebra : Subalgebra ℝ BCF :=
  { carrier := TrigPoly, ... }

noncomputable def AP : Subalgebra ℝ BCF := TrigPolyAlgebra.topologicalClosure

noncomputable def SAP (P : PellData) : Submodule ℝ AP :=
  (bddSSubmodule (setupOfPell P)).comap (AP.val : AP →ₐ[ℝ] BCF).toLinearMap

theorem cor_AP (P : PellData) :
    -- (a) a real-analytic twist not in `S`
    (∃ ε : Twist, (∃ F : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ F Set.univ ∧
        ∀ n : Pt, ε n = F (n.1, n.2)) ∧ ε ∉ TwistedOpen.S P.r) ∧
    -- (b) `AP` is a closed subalgebra of `ℓ^∞`, the uniform closure of the
    --     real trigonometric polynomials, and a Banach space
    IsClosed (AP : Set BCF) ∧
    (AP : Set BCF) = closure (TrigPoly : Set BCF) ∧
    (∀ f : BCF, f ∈ TrigPoly ↔ IsTrigSum f) ∧
    (∀ x ∈ (AP : Set BCF), ∀ y ∈ (AP : Set BCF), x * y ∈ (AP : Set BCF)) ∧
    CompleteSpace AP ∧
    -- (c) `S ∩ AP` is a proper closed subspace of `AP`
    IsClosed (SAP P : Set AP) ∧
    (SAP P ≠ ⊤) ∧
    Subtype.val '' (SAP P : Set AP) =
      (AP : Set BCF) ∩ {f : BCF | (⇑f : ℤ × ℤ → ℝ) ∈ TwistedOpen.S P.r} ∧
    -- (d) nowhere dense, meagre, and dense complement
    IsNowhereDense (SAP P : Set AP) ∧
    IsMeagre (SAP P : Set AP) ∧
    Dense ((SAP P : Set AP)ᶜ)
```

Supporting declarations (all in `TwistedOpenAP` in `CorAP.lean`):
`AP_isClosed : IsClosed (AP : Set BCF)`, `AP_coe_eq_closure`,
`AP_mul_mem`, `AP_one_mem`, `isTrigSum_iff_mem_TrigPoly`,
`SAP_image_eq_S`, `mem_bddS_iff`, `SAP_isClosed`, `SAP_ne_top`,
`SAP_interior_eq_empty`, `SAP_isNowhereDense`, `SAP_isMeagre`,
`SAP_compl_dense`, `exists_realAnalytic_twist_not_mem_S`.

## Line-by-line comparison with `results/tex/twisted-open.tex`

Paper statement (`cor:AP`, lines 559–567):

> There is a real-analytic twist $\varepsilon:\Z^2\to\R$ with
> $\varepsilon\notin\mathcal S$. Let $AP\subset\ell^\infty(\Z^2)$ be the real Bohr
> almost periodic algebra, the uniform closure of the real trigonometric polynomials,
> the finite sums
> $n\mapsto\sum_j\bigl(a_j\cos(2\pi\langle\theta_j,n\rangle)+b_j\sin(2\pi\langle\theta_j,n\rangle)\bigr)$.
> Then $\mathcal S\cap AP$ is a proper closed subspace of the Banach space $AP$, hence
> nowhere dense and meager in $AP$, and its complement is dense in $AP$.

| Paper clause | Lean term in `CorAP.lean` | Match |
|---|---|---|
| “There is a real-analytic twist $\varepsilon:\Z^2\to\R$ with $\varepsilon\notin\mathcal S$.” | first conjunct of `cor_AP`, proved by `exists_realAnalytic_twist_not_mem_S P`: `∃ ε : Twist, (∃ F : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ F Set.univ ∧ ∀ n : Pt, ε n = F (n.1, n.2)) ∧ ε ∉ TwistedOpen.S P.r`. | Exact. `Twist = Pt → ℝ`, `Pt = ℤ × ℤ`; `AnalyticOnNhd ℝ F Set.univ` is real analyticity on all of `ℝ²`; `S = TwistedOpen.S P.r` is `HasAmplitude` existence. |
| “$AP\subset\ell^\infty(\Z^2)$ … the uniform closure of the real trigonometric polynomials” | `AP := TrigPolyAlgebra.topologicalClosure : Subalgebra ℝ BCF`; `AP_coe_eq_closure : (AP : Set BCF) = closure (TrigPoly : Set BCF)`. `BCF := BoundedContinuousFunction (ℤ × ℤ) ℝ` is the concrete model of $\ell^\infty(\Z^2)$ used in committed Theorem 5.1. | Exact; uniform closure in the sup norm. |
| “the finite sums $n\mapsto\sum_j(a_j\cos(2π⟨θ_j,n⟩)+b_j\sin(2π⟨θ_j,n⟩))$” | `trigCos θ n = cos(2π(θ.1 n.1 + θ.2 n.2))`, `trigSin θ n = sin(...)`, `IsTrigSum f := ∃ s a b, f = ∑ θ ∈ s, (a θ • trigCos θ + b θ • trigSin θ)`, and `isTrigSum_iff_mem_TrigPoly : IsTrigSum f ↔ f ∈ TrigPoly` (appears in `cor_AP` with either orientation). `TrigPoly = Submodule.span ℝ (range trigCos ∪ range trigSin)` is the same finite-sum set. | Exact; `θ : ℝ × ℝ` ranges over representatives of $\mathbb T^2$, and coefficients are real. |
| “real Bohr almost periodic **algebra**” | `AP : Subalgebra ℝ BCF`; `AP_mul_mem` and `AP_one_mem`; `cor_AP` includes `∀ x ∈ AP, ∀ y ∈ AP, x * y ∈ AP`. | Exact. `TrigPoly` is closed under multiplication via product-to-sum identities (`trigCos_mul_trigCos`, etc.), so its closure is a subalgebra. |
| “the Banach space $AP$” | `AP_completeSpace : CompleteSpace AP`, `AP_normedSpace : NormedSpace ℝ AP`, `AP_isClosed : IsClosed (AP : Set BCF)`. | Exact: closed subspace of the complete sup-norm space `BCF`. |
| “$\mathcal S\cap AP$ is a proper closed subspace” | `SAP P : Submodule ℝ AP := (bddSSubmodule (setupOfPell P)).comap AP.val.toLinearMap`; `SAP_image_eq_S P : Subtype.val '' (SAP P : Set AP) = (AP : Set BCF) ∩ {f : BCF | (⇑f : ℤ × ℤ → ℝ) ∈ TwistedOpen.S P.r}`; `SAP_isClosed P`; `SAP_ne_top P`. | Exact. `bddS` is the committed model of `S ∩ ℓ^∞`; `SAP` is its preimage in `AP`. Properness is witnessed by `trigCos w` from `T7.exists_analytic_twist_not_mem_S P`. |
| “hence nowhere dense and meager in $AP$, and its complement is dense in $AP$” | `SAP_isNowhereDense P`, `SAP_isMeagre P`, `SAP_compl_dense P`; all included in `cor_AP`. Proof: a proper submodule of a real normed space has empty interior (`Submodule.interior_eq_empty_of_ne_top`), then `IsClosed.isNowhereDense_iff`, `IsNowhereDense.isMeagre`, `interior_eq_empty_iff_dense_compl`. | Exact. |

**Shortfall.** None. Every clause of Corollary 5.8 is proved for every `P : PellData`;
no extra hypothesis, no weakened conclusion, and no missing ingredient. The paper's
proof uses the witness from the dense $G_\delta$ set $\mathcal D$ of Theorem 5.7(iv)
(`θ ∈ D ⇒ ε_θ ∉ S`); that witness and its proof are already in the committed torus
development, and are reused unchanged.

## Reuse and new content

`CorAP.lean` is self-contained (`import Mathlib` only).  Its first 9 696 lines are a
mechanical copy of the following committed files (with local `import`s and
`#print axioms` stripped and the three unclosed sections/namespaces closed):

* `results/lean/twisted_open_thm_S.lean` — the `TwistedOpen` definitions, the
  `TwistedOpen3` development, `TwistedSqrt2`, and Theorem 5.1 (`thm_S`), in particular
  the model `bddS : Set BCF` and `bddS_isClosed`, `bddSSubmodule`, `bddS_isMeagre`.
* `results/lean/twisted_open_torus/TorusCore.lean` and
  `.../Base.lean, Shell.lean, Next.lean, Amp.lean, Amp2.lean, Link.lean, Erg.lean,
  Orbit.lean, Erg2.lean, Hom.lean, Dense.lean, Dense2.lean, Dense3.lean, IntB.lean,
  Leta.lean, Final.lean` — the audited 19-file torus chain minus its duplicate copies of
  `TwistedOpen` (`TwistedDefs.lean`) and `TwistedOpen3` (`TW3.lean`) already present in
  `twisted_open_thm_S.lean`.  This supplies `PellData`, `setupOfPell`, `setup_r`,
  `DivSet_dense`, `not_mem_S_of_divSet`, `exists_analytic_twist_not_mem_S`, etc.

New content (lines 9 697–10 135, namespace `TwistedOpenAP`):

* definitions `trigCos`, `trigSin`, `IsTrigSum`, `TrigPoly`, `TrigPolyAlgebra`, `AP`;
* the finite-sum identification `isTrigSum_iff_mem_TrigPoly`;
* closure under multiplication (`trigCos_mul_trigCos`, `trigSin_mul_trigSin`,
  `trigCos_mul_trigSin`, `trigSin_mul_trigCos`, `mul_mem_TrigPoly`,
  `TrigPolyAlgebra`);
* `AP` closedness/closure equality/completeness and algebra lemmas;
* `SAP` as a submodule of `AP`, its identification with `S ∩ AP`
  (`SAP_image_eq_S`), closedness, properness, nowhere density, meagreness and dense
  complement;
* the bundled headline theorem `cor_AP` and its real-analytic witness
  `exists_realAnalytic_twist_not_mem_S`.
