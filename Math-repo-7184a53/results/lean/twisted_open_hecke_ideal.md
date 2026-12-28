# T6 — The ideal-theoretic Hecke L-function dictionary for Theorem 7.5 (`thm:phi4`)

Member `m1`, swarm `smxpbet2h`. Direction `d7`.

## Deliverable

* `HeckeIdeal.lean` — self-contained Lean 4 / Mathlib file (6497 lines):
  * lines 1–5244 are a verbatim copy of the committed
    `results/lean/twisted_open_phi3_phi4.lean` (all its definitions and theorems are reused);
  * lines 5246–6477 are the new ideal-theoretic dictionary development
    (namespace `PhiAtPhi.IdealDict`);
  * lines 6479–6497 are `#print axioms` audits.
* Command: `lean HeckeIdeal.lean` — **exit 0** (about 50 s; only linter warnings).
* No `sorry`, `admit`, `native_decide` or new `axiom`.
  Every `#print axioms` command in the audit (51 commands: 34 from the committed file and 17 new)
  prints exactly `[propext, Classical.choice, Quot.sound]`; transcript in `final.out`.

## Paper statement and Lean statement, line by line

The paper statement is `results/tex/twisted-open.tex`, Theorem 7.5 (`thm:phi4`):

```tex
\begin{theorem}\label{thm:phi4}
For a Dirichlet character $\psi$, the twist $\psi\circ N_R$ has
$a_\eta(\psi\circ N_R)=2L_{\Z[\varphi]}(3;\psi\circ N)/\Delta_\varphi$ and
$\rho(\psi\circ N_R)=L_{\Z[\varphi]}(3;\psi\circ N)/\zeta_{\Z[\varphi]}(3)$. In particular
\[
  \rho(\chi_5\circ N_R)=1-5^{-3}=\frac{124}{125}=0.992 .
\]
\end{theorem}
```

### 1. The ring `ℤ[φ]` and its ideals

`Zphi` is the ring of pairs `(re, im)` representing `re + im·φ` with `φ² = φ + 1`
(multiplication `(a + bφ)(c + dφ) = (ac + bd) + (ad + bc + bd)φ`).  The file proves it is a
commutative ring and an integral domain, defines the norm
`normZ x = x.re^2 + x.re*x.im − x.im^2`, conjugation, the two real embeddings `emb x = re + imφ`,
`embc x = re + imφ'`, a ring homomorphism `toReal : Zphi →+* ℝ` sending `re + imφ` to
`re + imφ` (`toReal` is injective: `emb_injective`), and proves `normZ x = 0 ↔ x = 0` and
`normZ (x*y) = normZ x * normZ y`.

### 2. Class number one and Euclidean division

```lean
theorem euclidean_div (α β : Zphi) (hα : α ≠ 0) :
    ∃ q r : Zphi, β = q * α + r ∧ |Zphi.normZ r| < |Zphi.normZ α|

theorem ideal_eq_span_of_ne_bot (I : Ideal Zphi) (hI : I ≠ ⊥) :
    ∃ α : Zphi, α ≠ 0 ∧ I = Ideal.span {α}
```

`euclidean_div` rounds the rational coordinates of `β/α` in the basis `{1, φ}` and uses the
elementary bound `|A² + AB − B²| ≤ 3/4 < 1` for `|A|,|B| ≤ 1/2`.  Minimal-norm generators then
give `ideal_eq_span_of_ne_bot`: **every nonzero ideal of `ℤ[φ]` is principal** (class number one).

### 3. The ideal-theoretic Hecke L-series

```lean
noncomputable def idealNorm (I : {I : Ideal Zphi // I ≠ ⊥}) : ℕ :=
  (Nf (redGen I)).natAbs

noncomputable def idealLSeries (ψ : DirichletChar) (s : ℝ) : ℝ :=
  ∑' I : {I : Ideal Zphi // I ≠ ⊥},
    ψ.toFun (idealNorm I) * ((idealNorm I : ℝ) ^ (-s))

noncomputable def idealZeta (s : ℝ) : ℝ :=
  ∑' I : {I : Ideal Zphi // I ≠ ⊥}, ((idealNorm I : ℝ) ^ (-s))

theorem idealLSeries_eq_heckeL (ψ : DirichletChar) :
    idealLSeries ψ 3 = heckeL ψ

theorem idealZeta_eq_zetaOrder3 : idealZeta 3 = zetaOrder3
```

Here `idealLSeries ψ 3` is exactly
`L_{ℤ[φ]}(3; ψ∘N) = Σ_{I≠0} ψ(N I) N(I)^{-3}` over the nonzero ideals of `ℤ[φ]`, and
`idealZeta 3 = Σ_{I≠0} N(I)^{-3} = ζ_{ℤ[φ]}(3)` (`zetaOrder3 = ζ(6)·W` in the committed
notation).  The equality with the committed class-number-one series `heckeL ψ = heckeA ψ ·
heckeB ψ` is obtained from the explicit bijection
`idealEquiv : (ℕ × D) ≃ {I : Ideal Zphi // I ≠ ⊥}` (`I = (m·d)` with `m ≥ 1` and `d` primitive
reduced, `idealNorm (idealEquiv (n,d)) = (n+1)² · N_R(d)`), the factorization
`ψ((n+1)² N_R d) = ψ((n+1)²) ψ(N_R d)`, absolute summability from `summable_pow6` and
`W_summable`, and `tsum_mul_tsum_of_summable_norm`.

### 4. Theorem 7.5 with the ideal-theoretic values

```lean
theorem thm_phi4_amplitude_ideal (ψ : DirichletChar) :
    aEtaPhiValue (epsDir ψ) = 2 * idealLSeries ψ 3 / Delta

theorem thm_phi4_rho_ideal (ψ : DirichletChar) :
    rhoPhi (epsDir ψ) = idealLSeries ψ 3 / idealZeta 3

theorem thm_phi4_chi5_ideal :
    idealLSeries chi5Char 3 / idealZeta 3 = 124 / 125

theorem thm_phi4_rho_chi5_ideal :
    rhoPhi (epsDir chi5Char) = idealLSeries chi5Char 3 / idealZeta 3
```

Line-by-line comparison with the paper:

| Paper clause | Lean theorem | Status |
|---|---|---|
| `ψ` a Dirichlet character | `DirichletChar` (real) and `DirichletCharC` (complex) | both covered |
| twist `ψ∘N_R` | `epsDir ψ` / `epsDirC ψ` | committed definitions |
| `a_η(ψ∘N_R) = 2 L_{ℤ[φ]}(3;ψ∘N)/Δ_φ` | `thm_phi4_amplitude_ideal` | proved |
| `ρ(ψ∘N_R) = L_{ℤ[φ]}(3;ψ∘N)/ζ_{ℤ[φ]}(3)` | `thm_phi4_rho_ideal` | proved |
| `ρ(χ_5∘N_R) = 1−5^{-3} = 124/125` | `thm_phi4_chi5_ideal`, `thm_phi4_rho_chi5_ideal` | proved |

The complex-character analogues are also proved:

```lean
noncomputable def idealLSeriesC (ψ : DirichletCharC) (s : ℝ) : ℂ :=
  ∑' I : {I : Ideal Zphi // I ≠ ⊥},
    ψ.toFun (idealNorm I) * ((((idealNorm I : ℝ) ^ (-s)) : ℝ) : ℂ)

theorem idealLSeriesC_eq_heckeL_C (ψ : DirichletCharC) :
    idealLSeriesC ψ 3 = heckeL_C ψ

theorem thm_phi4_amplitude_complex_ideal (ψ : DirichletCharC) :
    aEtaPhiValueC (epsDirC ψ) = 2 * idealLSeriesC ψ 3 / (Delta : ℂ)

theorem thm_phi4_rho_complex_ideal (ψ : DirichletCharC) :
    rhoPhiC (epsDirC ψ) = idealLSeriesC ψ 3 / zetaOrder3C

theorem thm_phi4_chi5_complex_ideal :
    idealLSeriesC chi5CharC 3 / zetaOrder3C = 124 / 125
```

## Reuse and remaining gaps

**Reused.** The whole committed `results/lean/twisted_open_phi3_phi4.lean` is copied verbatim as
the first 5244 lines of `HeckeIdeal.lean`: `V = ℤ × ℤ`, `Nf`, `Mact`, `Minv`, `smulZ`, `Cplus`,
`Reduced`, `Primitive`, `D`, `rap`, `Delta`, `phi1` (ladder decomposition), `wt`, `W`,
`W_summable`, `zeta6`, `summable_pow6`, `PhiAtPhi`'s `DirichletChar`, `DirichletCharC`,
`epsDir`, `epsDirC`, `heckeA`, `heckeB`, `heckeL`, `heckeA_C`, `heckeB_C`, `heckeL_C`,
`zetaOrder3`, `zetaOrder3C`, `aEtaPhiValue`, `rhoPhi`, `aEtaPhiValueC`, `rhoPhiC`,
`thm_phi4_amplitude`, `thm_phi4_rho`, `thm_phi4_chi5`, and the complex versions.
`HeckeIdeal.lean` also re-proves, in the new code, the structural facts needed to pass between
`Zphi` and `V`: Euclidean division, principal ideals, reduced generators, uniqueness of reduced
generators, and the bijection `idealEquiv`.

**What remains unformalised / shortfalls (explicit).**

1. The dictionary is proved **at `s = 3` only**; the general-`s` ideal series equality is not
   stated (the task permits the `s = 3` case).
2. The L-series is defined as the **sum over nonzero ideals**, not as an Euler product over prime
   ideals; prime-ideal factorization and the split/inert/ramified Euler-factor computation are
   not formalised (the task explicitly permits either definition).
3. The ring `ℤ[φ]` is the concrete pair model `Zphi` of `re + im φ` embedded in `ℝ`; it is not
   Mathlib's `NumberField.ringOfIntegers` for a constructed number field `ℚ(√5)`.  Class number
   one is proved directly by `euclidean_div` + minimal norm (`ideal_eq_span_of_ne_bot`), not
   through Mathlib's `NumberField.classNumber` (Mathlib has no built-in instance for `ℚ(√5)`).
4. No other gap in Theorem 7.5 remains once the ideal definition of `L_{ℤ[φ]}` is accepted:
   the amplitude and normalised formulas are the committed `thm_phi4_amplitude`/`thm_phi4_rho`
   composed with `idealLSeries_eq_heckeL` and `idealZeta_eq_zetaOrder3`.

## Verification transcript (headline audit lines)

From `final.out` (all 51 `#print axioms` lines are exactly the same three axioms):

```
'PhiAtPhi.IdealDict.idealLSeries_eq_heckeL' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.idealZeta_eq_zetaOrder3' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.thm_phi4_amplitude_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.thm_phi4_rho_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.thm_phi4_chi5_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.idealLSeriesC_eq_heckeL_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.thm_phi4_amplitude_complex_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.thm_phi4_rho_complex_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhiAtPhi.IdealDict.thm_phi4_chi5_complex_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
```
