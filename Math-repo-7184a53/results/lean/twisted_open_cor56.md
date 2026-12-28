# T1 report — Corollary 5.6 (`cor:dual`), the dual-torus identity for additive characters

**Deliverable** `TwistedOpenCor56.lean` (7,056 lines; starts with `import Mathlib`).
**Target** T1: Corollary 5.6 of `results/tex/twisted-open.tex` (§5).
**Status: complete** — the displayed identity, the equivalence “`a_η(ε_θ)` exists iff `B_K(θ)` converges”, both limit formulas (`a_η(ε_θ)` and `ρ(ε_θ)`), `H(0)=ζ(6)W`, and `a_η(1)=2ζ(6)W/Δ` are all proved unconditionally in Lean, with no `sorry`, `admit`, `native_decide` or new `axiom`.

## Verification

Run from the project root (or from this directory):

```
$ lean .ultramath/smxp9dhba/m8/TwistedOpenCor56.lean    # exit 0, ~36–49 s warm
```

`#print axioms` on every headline theorem (audit block at the end of the file) prints exactly
`[propext, choice, Quot.sound]`, where `choice` is the pretty-printer name of
`Classical.choice`:

```
'TwistedOpen.cor_dual' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.SigmaInf_eq' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.Sigma_finset_eq' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.epsTheta_mem_S_iff' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.exists_hasAmplitude_iff_BKinf' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.hasAmplitude_of_tendsto_BKinf' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.tendsto_BKinf_of_hasAmplitude' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.rhoVal_epsTheta' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.Hinf_zero_eq' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.hasAmplitude_one' depends on axioms: [propext, choice, Quot.sound]
'TwistedOpen.H_zero_finite' depends on axioms: [propext, choice, Quot.sound]
'TwistedTorus.Sigma_varepsilonTorus_eq' depends on axioms: [propext, choice, Quot.sound]
'T7.amplitude_iff_CesaroG' depends on axioms: [propext, choice, Quot.sound]
'T7.B_eq_CesaroG' depends on axioms: [propext, choice, Quot.sound]
```

The file contains no `sorry`, `admit`, `native_decide`, or `axiom` declaration
(`grep -n 'sorry\|admit\|native_decide\|^ *axiom' TwistedOpenCor56.lean` is empty).

## Paper statement (verbatim, `results/tex/twisted-open.tex` lines 471–487)

```tex
\begin{corollary}\label{cor:dual}
For $\theta\in\mathbb T^2$ put
$B_K(\theta)=\frac1K\sum_{k<K}\Re\bigl(H(U^k\theta)+H(U^k\sigma\theta)\bigr)$. Then
$\Sigma_{\varepsilon_\theta}(K)=\Delta^{-1}B_K(\theta)$; hence $a_\eta(\varepsilon_\theta)$ exists
if and only if $B_K(\theta)$ converges, and then
\[
  a_\eta(\varepsilon_\theta)=\frac1\Delta\lim_{K\to\infty}B_K(\theta),
  \qquad
  \rho(\varepsilon_\theta)=\frac{1}{2H(0)}\lim_{K\to\infty}B_K(\theta).
\]
\end{corollary}
\begin{proof}
$\Sigma_\varepsilon$ is linear in $\varepsilon$ (the defining sums converge absolutely for bounded
twists) and $\varepsilon_\theta=\Re\chi_\theta$; take real parts in Lemma~\ref{lem:dual} and use
Theorem~\ref{thm:A}. For the last identity use $a_\eta(1)=2\zeta(6)W/\Delta=2H(0)/\Delta$ and
$H(0)=\zeta(6)W$.
\end{proof}
```

Supporting notation in the paper (§5): `χ_θ(n)=e(⟨θ,n⟩)`, `ε_θ=Re χ_θ`,
`F(t)=Σ_{m≥1} m⁻⁶ e(mt)`, `H(x)=Σ_O w_O F(⟨x,d_O⟩)`, `U=Mᵀ=[[u,v],[Dv,u]]`,
`σ(n₄,n₀)=(n₄,−n₀)`, `Δ=log ε_r`.

## Formalised statement (verbatim from `TwistedOpenCor56.lean`)

The main bundled theorem, in `namespace TwistedOpen`:

```lean
/-- **Corollary `cor:dual`** bundled: the identity, the equivalence, the two limit
formulas, `H(0) = ζ(6) W`, and `a_η(1) = 2 ζ(6) W / Δ`. -/
theorem cor_dual (P : TwistedTorus.PellData) (θ : ℝ × ℝ) :
    (∀ K : ℕ, Sigmainf P.r P.Delta (P.D : ℤ) P.u P.v (epsTheta θ) K
        = P.Delta⁻¹ * BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K) ∧
    ((∃ L : ℝ, HasAmplitude P.r (epsTheta θ) L) ↔
        ∃ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)) ∧
    (∀ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c) →
        HasAmplitude P.r (epsTheta θ) (P.Delta⁻¹ * c)) ∧
    (∀ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c) →
        rhoVal P.r P.Delta (epsTheta θ) = (2 * H0 P.r P.Delta)⁻¹ * c) ∧
    Hinf P.r P.Delta 0 = (H0 P.r P.Delta : ℂ) ∧
    H0 P.r P.Delta = zeta6 * P.W ∧
    HasAmplitude P.r (fun _ : ℤ × ℤ => (1 : ℝ)) (2 * zeta6 * P.W / P.Delta)
```

The individual statements are:

```lean
/-- The full Birkhoff average
`B_K(θ) = K⁻¹ ∑_{k<K} Re(H(U^k θ) + H(U^k σθ))` over the infinite reduced family. -/
noncomputable def BKinf (r Δ : ℝ) (D u v : ℤ) (θ : ℝ × ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    ((Hinf r Δ ((Uact D u v)^[k] θ)).re +
      (Hinf r Δ ((Uact D u v)^[k] (sigmaDual θ))).re)

/-- The full ladder mean `Σ_ε(K) = Δ⁻¹ ∑_O w_O c_O(K)` over the infinite reduced family. -/
noncomputable def Sigmainf (r Δ : ℝ) (D u v : ℤ) (ε : Twist) (K : ℕ) : ℝ :=
  Δ⁻¹ * ∑' d : {d : Pt // IsReduced r Δ d},
    wO r d.1 * cO (Mact D u v) sigma ε d.1 K

/-- `H(0) = ζ(6) W` in the `TwistedOpen` vocabulary. -/
noncomputable def H0 (r Δ : ℝ) : ℝ := zeta6 * Winf r Δ

/-- The untwisted amplitude `a_η(1) = 2 ζ(6) W / Δ`. -/
noncomputable def aEta1 (r Δ : ℝ) : ℝ := 2 * H0 r Δ / Δ

/-- The normalised amplitude `ρ(ε) = a_η(ε)/a_η(1)`, when the amplitude exists. -/
noncomputable def rhoVal (r Δ : ℝ) (ε : Twist) : ℝ := by
  classical
  exact if h : ∃ L, HasAmplitude r ε L then Classical.choose h / aEta1 r Δ else 0

/-- **Corollary `cor:dual`, displayed identity** for the full reduced family:
`Σ_{ε_θ}(K) = Δ⁻¹ B_K(θ)`. -/
theorem SigmaInf_eq (P : TwistedTorus.PellData) (θ : ℝ × ℝ) (K : ℕ) :
    Sigmainf P.r P.Delta (P.D : ℤ) P.u P.v (epsTheta θ) K
      = P.Delta⁻¹ * BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ K

/-- The equivalence `a_η(ε_θ)` exists iff `B_K(θ)` converges. -/
theorem exists_hasAmplitude_iff_BKinf (P : TwistedTorus.PellData) (θ : ℝ × ℝ) :
    (∃ L : ℝ, HasAmplitude P.r (epsTheta θ) L) ↔
      ∃ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)

/-- `a_η(ε_θ) = Δ⁻¹ lim_K B_K(θ)`. -/
theorem hasAmplitude_of_tendsto_BKinf (P : TwistedTorus.PellData) (θ : ℝ × ℝ) {c : ℝ}
    (h : Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)) :
    HasAmplitude P.r (epsTheta θ) (P.Delta⁻¹ * c)

/-- `ρ(ε_θ) = (2H(0))⁻¹ lim_K B_K(θ)`. -/
theorem rhoVal_epsTheta (P : TwistedTorus.PellData) (θ : ℝ × ℝ) {c : ℝ}
    (h : Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)) :
    rhoVal P.r P.Delta (epsTheta θ) = (2 * H0 P.r P.Delta)⁻¹ * c

lemma Hinf_zero_eq (P : TwistedTorus.PellData) :
    Hinf P.r P.Delta 0 = (H0 P.r P.Delta : ℂ)

/-- The untwisted amplitude `a_η(1) = 2ζ(6)W/Δ`. -/
theorem hasAmplitude_one (P : TwistedTorus.PellData) :
    HasAmplitude P.r (fun _ : ℤ × ℤ => (1 : ℝ)) (aEta1 P.r P.Delta)

lemma aEta1_eq_zeta6W (P : TwistedTorus.PellData) :
    aEta1 P.r P.Delta = 2 * zeta6 * P.W / P.Delta

/-- `ε_θ ∈ S` iff `B_K(θ)` converges. -/
theorem epsTheta_mem_S_iff (P : TwistedTorus.PellData) (θ : ℝ × ℝ) :
    epsTheta θ ∈ S P.r ↔
      ∃ c : ℝ, Tendsto (BKinf P.r P.Delta (P.D : ℤ) P.u P.v θ) atTop (𝓝 c)
```

Plus the finite-family counterpart of the displayed identity, in the finite `Finset` vocabulary
of `twisted_open_defs.lean`:

```lean
theorem Sigma_finset_eq (r Δ : ℝ) (D u v : ℤ) (θ : ℝ × ℝ) (P : Finset Pt) (K : ℕ) :
    Sigma r Δ (Mact D u v) sigma P (epsTheta θ) K
      = Δ⁻¹ * BKpaper r P D u v θ K

lemma H_zero_finite (r : ℝ) (P : Finset Pt) :
    H r P 0 = ((zeta6 * Wsum r P : ℝ) : ℂ)
```

Here `P : TwistedTorus.PellData` bundles `D > 1` non-square, `u,v > 0`, `u² − Dv² = 1`;
`P.r = √D`, `P.Delta = log(u + v√D)`, and `TwistedOpen` uses `(P.D : ℤ)`, `P.u`, `P.v`
for `D,u,v`.  Instantiating `P` with the fundamental totally positive unit `ε_r = u+v√D` of the
paper gives exactly the paper's setting.

## Line-by-line comparison with the TeX statement

| TeX (`cor:dual` and §5 notation) | Lean formalisation | status |
|---|---|---|
| `θ ∈ 𝕋²` | `θ : ℝ × ℝ` (the torus `(ℝ/ℤ)²` represented by a real pair; all functions are invariant under `ℤ²` shifts) | matches |
| `B_K(θ) = K⁻¹ Σ_{k<K} Re(H(U^k θ) + H(U^k σθ))` | `BKinf r Δ D u v θ K = (K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((Hinf r Δ ((Uact D u v)^[k] θ)).re + (Hinf r Δ ((Uact D u v)^[k] (sigmaDual θ))).re)` | matches: `(Uact)^[k] (sigmaDual θ)` is `U^k(σθ)` |
| `H(x) = Σ_O w_O F(⟨x,d_O⟩)` | `Hinf r Δ x = ∑' d : {d : Pt // IsReduced r Δ d}, ((wO r d.1 : ℝ) : ℂ) * F (x.1*d.1.1 + x.2*d.1.2)` | matches (infinite reduced family) |
| `F(t) = Σ_{m≥1} m⁻⁶ e(mt)` | `TwistedOpen.F t = ∑' m : ℕ, (((m+1:ℕ):ℝ)^(-6:ℤ) : ℂ) * exp(2πi ((m+1:ℕ):ℝ) t)` | matches (index `m ↦ m+1`) |
| `U = Mᵀ`, `M = [[u,Dv],[v,u]]` | `Uact D u v θ = (u θ₁ + v θ₂, D v θ₁ + u θ₂)` (defs file); `Mact D u v n = (u n₁ + Dv n₂, v n₁ + u n₂)` | matches |
| `σ(n₄,n₀) = (n₄,−n₀)` | `sigma n = (n.1, -n.2)` and `sigmaDual θ = (θ.1, -θ.2)` | matches |
| `ε_θ = Re χ_θ`, `χ_θ(n) = e(⟨θ,n⟩)` | `epsTheta θ n = (chi θ n).re`, `chi θ n = exp(2πi (θ₁ n₁ + θ₂ n₂))` | matches (`chi_eq_torusChar`, `epsTheta_re_eq`) |
| `Δ = log ε_r`, `ε_r = u+v√D` | `P.Delta = Real.log (P.u + P.v * P.r)` with `P.r = Real.sqrt P.D` | matches |
| `Σ_{ε_θ}(K) = Δ⁻¹ B_K(θ)` | `SigmaInf_eq P θ K` (infinite family); `Sigma_finset_eq` (finite `P : Finset Pt`) | proved |
| “`a_η(ε_θ)` exists iff `B_K(θ)` converges” | `exists_hasAmplitude_iff_BKinf P θ`, `epsTheta_mem_S_iff P θ` | proved |
| `a_η(ε_θ) = Δ⁻¹ lim_K B_K(θ)` | `hasAmplitude_of_tendsto_BKinf P θ h` (and converse `tendsto_BKinf_of_hasAmplitude`) | proved |
| `ρ(ε_θ) = (2H(0))⁻¹ lim_K B_K(θ)` | `rhoVal_epsTheta P θ h` | proved |
| `H(0) = ζ(6)W` | `Hinf_zero_eq P` (`Hinf P.r P.Delta 0 = (H0 P.r P.Delta : ℂ)` with `H0 = zeta6 * Winf`), `H0_eq P` (`= zeta6 * P.W`), `H_zero_finite` for the finite `H`/`Wsum` | proved |
| `a_η(1) = 2ζ(6)W/Δ = 2H(0)/Δ` | `hasAmplitude_one P` and `aEta1_eq_zeta6W P` (`aEta1 = 2 * zeta6 * P.W / P.Delta`) | proved |

No shortfall remains for T1: every clause of Corollary 5.6 (and the two identities used in its
proof) is proved.  Two definitional points are worth recording explicitly:

1. **`ρ` is not a definition in `twisted_open_defs.lean`.**  The paper defines
   `ρ(ε) = a_η(ε)/a_η(1)`.  We introduce
   `rhoVal r Δ ε = if h : ∃ L, HasAmplitude r ε L then Classical.choose h / aEta1 r Δ else 0`
   with `aEta1 r Δ = 2 H0 r Δ / Δ = 2 ζ(6) W / Δ`, and prove
   `rhoVal P.r P.Delta (epsTheta θ) = (2 * H0 P.r P.Delta)⁻¹ * c` whenever `BKinf → c`.

2. **A typo in `twisted_open_defs.lean`'s `BK`.**  The base file defines
   ```lean
   noncomputable def BK (r : ℝ) (P : Finset Pt) (D u v : ℤ) (θ : ℝ × ℝ) (K : ℕ) : ℝ :=
     (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
       ((H r P ((Uact D u v)^[k] θ)).re +
         (H r P (sigmaDual ((Uact D u v)^[k] θ))).re)
   ```
   i.e. it applies `sigmaDual` *after* `Uact^[k]`, whereas the paper's `U^k σθ` is
   `(Uact D u v)^[k] (sigmaDual θ)`.  These are different because `σ U σ = U^{-1}` and `σ`
   does not commute with `U` (`U σ = [[u,−v],[Dv,−u]] ≠ [[u,v],[−Dv,−u]] = σ U`).  We
   therefore keep the base file untouched and define `BKpaper`/`BKinf` with the paper's order;
   the finite-family identity is proved for `BKpaper` (`Sigma_finset_eq`), and the infinite-family
   identity, equivalence and limit formulas for `BKinf`.  The unmodified `TwistedOpen.BK` is
   not used anywhere in this development.

## What is reused from the committed files, and what is new

**Reused unchanged (copied into the self-contained file).**  The file starts from
`import Mathlib` and contains a copy of the 9-file chain of
`results/lean/twisted_open_torus/` needed for §5:
`TorusCore, TW3, TwistedDefs, Base, Shell, Next, Amp, Amp2, Link`, together with the
lemma part (from line 261) of the committed `results/lean/twisted_open_lem_H.lean`.
In particular:

* `TwistedTorus.dual_identity` (Lemma 5.4), `TwistedTorus.Sigma_varepsilonTorus_eq`
  (the displayed identity `Σ_{ε_θ}(K) = Δ⁻¹ B_K(θ)`), `TwistedTorus.H_zero`, `TwistedTorus.Delta_pos`;
* `T7.setup_phi_eq`, `T7.amplitude_iff_CesaroG` (`tendsto_CesaroG_of_amplitude`,
  `tendsto_amplitude_of_CesaroG`), `T7.B_eq_CesaroG`, `T7.Sigma_eq_SigmaEps`;
* `TwistedOpen.Hinf`, `TwistedOpen.Winf`, `Hinf_zero`, `Hinf_continuous`, `Hinf_norm_le`,
  `Hinf_integral_zero`, `lem_H` from `twisted_open_lem_H.lean`.

**New in this file (T1).**  All bridges between the `TwistedOpen` vocabulary of
`twisted_open_defs.lean` and the `TwistedTorus`/`T7` chain, and the bundles:

* `zeta6`, `F_eq_torus`, `pair_ptR`, `torusChar_ptR_eq_exp`, `chi_eq_torusChar`,
  `epsTheta_eq_varepsilonTorus`, `epsTheta_re_eq`, `dotPt_*` (duality `⟨U^kθ,d⟩ = ⟨θ,M^k d⟩`),
  `gO_epsTheta_eq`;
* `isReduced_iff_setupReduced`, `wO_natToInt_eq`, `wO_eq_setup_w`, `Winf_eq_W`,
  `Winf_eq_setupW`, `W_eq_setupW`, `F_pair_ptR`, `Hinf_eq_H`, `BKinf_eq_B`,
  `gO_eq_setup_g`, `cO_eq_setup_c`, `Sigmainf_eq_Sigma`, `H_re_eq`;
* `BKinf`, `BKpaper`, `Sigmainf`, `H0`, `aEta1`, `rhoVal`;
* `Sigma_finset_eq`, `SigmaInf_eq`, `Hinf_zero_eq`, `H_zero_finite`, `H0_eq`,
  `aEta1_eq_zeta6W`, `hasAmplitude_one`, `hasAmplitude_iff_BKinf_tendsto`,
  `exists_hasAmplitude_iff_BKinf`, `hasAmplitude_of_tendsto_BKinf`,
  `tendsto_BKinf_of_hasAmplitude`, `rhoVal_epsTheta`, `epsTheta_mem_S_iff`, `cor_dual`.

## Shortfalls / remarks

* **No mathematical shortfall** for T1: the full statement of Corollary 5.6 is proved, with the
  two normalisations `H(0) = ζ(6)W` and `a_η(1) = 2ζ(6)W/Δ`.
* **Presentation choices** (not gaps): the theorem is parametric over a `PellData`
  `(D,u,v)` (any positive Pell solution); the paper's fundamental unit is one instance.
  The infinite sums over reduced directions `O` are `Hinf`, `BKinf`, `Sigmainf` (subtype
  `tsum`s), and `Sigma_finset_eq` records the finite-family identity in the exact symbols of
  `twisted_open_defs.lean`.  The `sigmaDual (U^k θ)` vs `U^k (sigmaDual θ)` discrepancy in
  the base file's `BK` is documented above.
