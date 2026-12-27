# T4 report — Theorem 5.3 (`thm:extension`, extension of `ρ`)

**Deliverable** `.ultramath/smxp9dhba/m4/Theorem53.lean` (6296 lines, starts with
`import Mathlib`).
**Target** T4, Theorem 5.3 (`thm:extension`, §5 of `results/tex/twisted-open.tex`).
**Status** complete in the arithmetic `Setup` used by committed Theorem 5.1
(`r = √D`, `D > 1` nonsquare, totally positive fundamental unit `u + v√D`), with the
scope qualifications listed at the end. No `sorry`, `admit`, `native_decide` or new
`axiom`.

## Statement quoted verbatim from the paper

`results/tex/twisted-open.tex`, lines 419–425:

```tex
\begin{theorem}[the extension]\label{thm:extension}
Assume $a_\eta>0$ exists. For $\Theta_\varepsilon(T)=\Phi_{\CC}(T;\varepsilon)/\Phi_{\CC}(T;1)$, every
generalised limit $\lim_\omega\Theta_\varepsilon(T_n)$ is a positive norm-one functional on
$\ell^\infty$ extending $\rho$; the extensions are not unique; and at a fixed $\varepsilon$ their
admissible values fill $[\liminf\Theta_\varepsilon,\limsup\Theta_\varepsilon]$, with the extension
unique at $\varepsilon$ exactly when $\varepsilon\in\mathcal S$.
\end{theorem}
```

## Lean statements of the formalised theorem and its components

All definitions below are in namespace `TwistedOpen53`; `Setup`, `TwistedOpen.Phi`,
`TwistedOpen.HasAmplitude`, `TwistedOpen.S`, `IsBoundedTwist`, `normInf` are the
committed definitions copied from `twisted_open_thm_S.lean` / `twisted_open_defs.lean`.

```lean
noncomputable def Theta (S : Setup) (ε : ℤ × ℤ → ℝ) (T : ℝ) : ℝ :=
  S.Phi T ε / S.Phi T (fun _ : ℤ × ℤ => (1 : ℝ))

lemma Theta_eq_official (S : Setup) (ε : ℤ × ℤ → ℝ) (T : ℝ) :
    Theta S ε T =
      TwistedOpen.Phi S.r T ε / TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ))
```

`IsGenLim ω` is the definition of a generalised limit on bounded sequences: `ω` is
additive and real-homogeneous on bounded sequences, nonnegative on nonnegative bounded
sequences, sends constants to themselves, and extends the ordinary limit of every
convergent sequence.  `genLimFun` applies it to `n ↦ Θ_ε(T_n)`:

```lean
def IsGenLim (ω : (ℕ → ℝ) → ℝ) : Prop :=
  (∀ x y : ℕ → ℝ, IsBoundedSeq x → IsBoundedSeq y →
    ω (fun n => x n + y n) = ω x + ω y) ∧
  (∀ (c : ℝ) (x : ℕ → ℝ), IsBoundedSeq x →
    ω (fun n => c * x n) = c * ω x) ∧
  (∀ x : ℕ → ℝ, IsBoundedSeq x → (∀ n, 0 ≤ x n) → 0 ≤ ω x) ∧
  (∀ c : ℝ, ω (fun _ : ℕ => c) = c) ∧
  (∀ x : ℕ → ℝ, IsBoundedSeq x → ∀ L : ℝ,
    Tendsto x atTop (𝓝 L) → ω x = L)

noncomputable def genLimFun (S : Setup) (ω : (ℕ → ℝ) → ℝ) (T : ℕ → ℝ) :
    (ℤ × ℤ → ℝ) → ℝ :=
  fun ε => ω (fun n => Theta S ε (T n))

def IsPosNormOneExtension (S : Setup) (L : (ℤ × ℤ → ℝ) → ℝ) : Prop :=
  (∀ ε η : ℤ × ℤ → ℝ, IsBoundedTwist ε → IsBoundedTwist η →
    L (fun n => ε n + η n) = L ε + L η) ∧
  (∀ (c : ℝ) (ε : ℤ × ℤ → ℝ), IsBoundedTwist ε →
    L (fun n => c * ε n) = c * L ε) ∧
  (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → (∀ n, 0 ≤ ε n) → 0 ≤ L ε) ∧
  L (fun _ : ℤ × ℤ => (1 : ℝ)) = 1 ∧
  (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε → |L ε| ≤ normInf ε) ∧
  (∀ ε : ℤ × ℤ → ℝ, ∀ Lval : ℝ, IsBoundedTwist ε →
    TwistedOpen.HasAmplitude S.r ε Lval → L ε = Lval / S.aEta)

noncomputable def rho (S : Setup) (L : ℝ) : ℝ := L / S.aEta

def AdmissibleValues (S : Setup) (ε : ℤ × ℤ → ℝ) : Set ℝ :=
  {v | ∃ (ω : (ℕ → ℝ) → ℝ), IsGenLim ω ∧ ∃ T : ℕ → ℝ,
    Tendsto T atTop atTop ∧ genLimFun S ω T ε = v}
```

Headline theorem:

```lean
theorem thm_extension (S : Setup) :
    0 < S.aEta ∧
    TwistedOpen.HasAmplitude S.r (fun _ : ℤ × ℤ => (1 : ℝ)) S.aEta ∧
    (∀ (ω : (ℕ → ℝ) → ℝ), IsGenLim ω → ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      IsPosNormOneExtension S (genLimFun S ω T)) ∧
    (∃ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ ∧ IsPosNormOneExtension S L₂ ∧ L₁ ≠ L₂) ∧
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε →
      AdmissibleValues S ε =
        Set.Icc (liminf (Theta S ε) atTop) (limsup (Theta S ε) atTop)) ∧
    (∀ ε : ℤ × ℤ → ℝ, IsBoundedTwist ε →
      ((∀ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
          IsPosNormOneExtension S L₁ → IsPosNormOneExtension S L₂ → L₁ ε = L₂ ε) ↔
        ε ∈ TwistedOpen.S S.r))
```

The principal component lemmas are:

```lean
theorem TwistedOpen53.genLimFun_isExtension (S : Setup) (ω : (ℕ → ℝ) → ℝ)
    (hω : IsGenLim ω) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    IsPosNormOneExtension S (genLimFun S ω T)

theorem TwistedOpen53.extensions_not_unique (S : Setup) :
    ∃ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ ∧ IsPosNormOneExtension S L₂ ∧ L₁ ≠ L₂

theorem TwistedOpen53.admissible_eq_Icc (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    AdmissibleValues S ε =
      Set.Icc (liminf (Theta S ε) atTop) (limsup (Theta S ε) atTop)

theorem TwistedOpen53.admissible_eq_Icc_official (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    AdmissibleValues S ε =
      Set.Icc
        (liminf (fun T : ℝ => TwistedOpen.Phi S.r T ε /
          TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ))) atTop)
        (limsup (fun T : ℝ => TwistedOpen.Phi S.r T ε /
          TwistedOpen.Phi S.r T (fun _ : ℤ × ℤ => (1 : ℝ))) atTop)

theorem TwistedOpen53.extension_unique_at_iff_mem_S (S : Setup) {ε : ℤ × ℤ → ℝ}
    (hε : IsBoundedTwist ε) :
    (∀ L₁ L₂ : (ℤ × ℤ → ℝ) → ℝ,
      IsPosNormOneExtension S L₁ → IsPosNormOneExtension S L₂ → L₁ ε = L₂ ε) ↔
      ε ∈ TwistedOpen.S S.r
```

## Line-by-line comparison with the paper

| Paper clause | Lean formalisation | Where |
|---|---|---|
| `a_η > 0` exists | `0 < S.aEta ∧ TwistedOpen.HasAmplitude S.r (fun _ => 1) S.aEta`; in `Setup`, `S.aEta = 2 ζ(6) W / Δ` and both conjuncts are proved | `thm_extension`, from `S.aEta_pos` and `S.phi_one_tendsto` |
| `Θ_ε(T) = Φ_C(T;ε)/Φ_C(T;1)` | `Theta S ε T = S.Phi T ε / S.Phi T 1`, identified with `TwistedOpen.Phi` by `Theta_eq_official` | `Theta`, `Theta_eq_official` |
| every generalised limit `lim_ω Θ_ε(T_n)` | `genLimFun S ω T ε = ω (fun n => Theta S ε (T n))`, where `ω : IsGenLim` and `T n → ∞` | `IsGenLim`, `genLimFun` |
| is a positive norm-one functional on `ℓ^∞` extending `ρ` | `IsPosNormOneExtension S L`: linear on bounded twists, positive, `L 1 = 1`, `|L ε| ≤ ‖ε‖∞`, and `L ε = Lval / S.aEta = rho S Lval` whenever `HasAmplitude S.r ε Lval` | `genLimFun_isExtension` |
| the extensions are not unique | `∃ L₁ L₂, IsPosNormOneExtension S L₁ ∧ ... ∧ L₁ ≠ L₂` | `extensions_not_unique` |
| at fixed `ε`, admissible values fill `[liminf Θ_ε, limsup Θ_ε]` | `AdmissibleValues S ε = Set.Icc (liminf (Theta S ε) atTop) (limsup (Theta S ε) atTop)` | `admissible_eq_Icc`, `admissible_eq_Icc_official` |
| extension unique at `ε` iff `ε ∈ S` | all positive norm-one extensions of `ρ` agree at `ε` iff `ε ∈ TwistedOpen.S S.r` | `extension_unique_at_iff_mem_S` |

No clause is weakened inside the `Setup` scope.  In particular `admissible_eq_Icc`
proves both inclusions: every generalised-limit value lies between `liminf` and `limsup`,
and every real number in the interval is realised by an interleaving + convex-combination
construction of generalised limits (using the ultrafilter limit `ultraGenLim (hyperfilter ℕ)`).

## What is reused from committed files

`Theorem53.lean` begins with a verbatim copy of the committed file
`results/lean/twisted_open_thm_S.lean` (lines 1–5415; namespace `TwistedOpen`,
`TwistedOpen3`, `TwistedOpen3.Setup`).  That copy contains the shared definitions of
`twisted_open_defs.lean`, the definition of `Setup`, `S.Phi`, `S.aEta`, and the proofs of
Theorem 5.1 used here: in particular `S.Phi_add`, `S.Phi_smul`, `S.phi_one_tendsto`,
`S.aEta_pos`, `S.hasAmplitude_iff`, `S.abs_Phi_le_mul_Phi_one`, `S.Phi_eq`,
`S.Phi_eq_tsum_cut`, `S.cutTerm`, `S.w_nonneg_of_chamber`,
`S.exists_bounded_not_mem_S`, and the bounded-twist lemmas.  The new development starts
at line 5417 in namespace `TwistedOpen53`; it adds the generalised-limit machinery
(`seqNormInf`, `IsBoundedSeq`, `ultraLim`, `ultraGenLim`, `IsGenLim`, `genLimFun`), the
`Theta` function, the extension predicate and all proofs of Theorem 5.3.  No committed
file was modified.

## Verification

Run from the project root (or from this directory):

```text
$ lean Theorem53.lean
exit 0, ≈ 42 s (warm Mathlib)
```

`#print axioms` on the headline theorems (tail of the compile output):

```text
'TwistedOpen53.thm_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen53.admissible_eq_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen53.admissible_eq_Icc_official' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen53.extensions_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen53.extension_unique_at_iff_mem_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwistedOpen53.genLimFun_isExtension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -n "sorry\|admit\|native_decide\|^axiom\|axiom " Theorem53.lean` has 0 hits.

## Scope and shortfalls (stated explicitly)

1. **Arithmetic setup.** The theorem is proved for `S : TwistedOpen3.Setup`, i.e. the same
   arithmetic setup (`r = √D`, `D > 1` nonsquare, fundamental totally positive unit
   `u + v√D`) as the committed Theorem 5.1 in `twisted_open_thm_S.lean`.  The paper states
   the convergence-class results for general `r > 0`; a general-`r` formalisation of
   `Phi` summability/linearity does not exist in the committed files and is not reproduced
   here.  This is the only restriction on the statement apart from the `ℓ^∞` restriction
   (which is in the paper).
2. **Generalised limit.** The paper's `lim_ω` is modelled by `IsGenLim ω`: a positive
   linear norm-one extension of the limit functional on bounded sequences.  We prove every
   such generalised limit applied to `Θ_ε(T_n)` is a positive norm-one extension of `ρ`,
   and the admissible values over all such `(ω, T_n)` fill the interval.  We do **not**
   prove the converse assertion from the paper's introduction that *every* positive
   norm-one extension of `ρ` is itself of the form `lim_ω Θ_ε(T_n)`; the four clauses of
   Theorem 5.3 are proved for generalised limits and, for uniqueness, for all positive
   norm-one extensions of `ρ`.
3. **Admissible values.** `AdmissibleValues S ε` is defined as the set of values of
   generalised limits `ω (fun n => Θ_ε(T_n))` with `T_n → ∞`.  `admissible_eq_Icc` proves
   this set is exactly `[liminf_T Θ_ε(T), limsup_T Θ_ε(T)]`.  Every such value is a value
   of a positive norm-one extension of `ρ` by `genLimFun_isExtension`.
