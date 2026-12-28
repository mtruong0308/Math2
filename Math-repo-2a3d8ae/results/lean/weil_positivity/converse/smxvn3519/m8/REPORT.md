# m8 / direction d2 — Formal audit, zero-sum representation, and reduction of Weil's converse to two explicit analytic inputs

All files in this directory compile with Lean 4.33.1 (`lean File.lean`, exit 0),
contain no `sorry`/`admit`/`native_decide`/`axiom`, and every `#print axioms`
line in `Axioms.lean` is exactly `[propext, Classical.choice, Quot.sound]`.

The target `WeilEF.WeilConverse : WeilPositivity → RiemannHypothesis` is **not**
proved unconditionally here.  What is proved is:

1. an unconditional, absolute-summability representation of the truncated zero sum
   `Q_T(f)` as the tail of an absolutely convergent series over all nontrivial zeros
   (`Qfull`), including `WeilConvergence` and the equivalence of `WeilPositivity` with
   `∀ f, 0 ≤ (Qfull f).re`;
2. the exact finite-orbit algebra for an off-critical-line zero (the four-point orbit
   contributes `-4` when `Φ_f(ρ) = I`);
3. a **fully formal proof of finite even-real interpolation**: for every finite
   `{1-z, conj z}`-symmetric set `E` of nontrivial zeros disjoint from the orbit of an
   off-line non-real zero `ρ₀`, there is an even real `C^∞` compactly supported `f`
   with `Φ_f(ρ₀)=I` and `Φ_f|_E = 0`;
4. the Gaussian Mellin/Laplace transform identity and pointwise convergence of its
   compactly supported smooth cutoffs;
5. the reduction
   `WeilConverseInputs → WeilEF.WeilConverse`,
   where `WeilConverseInputs = EvenIsolationTail ∧ NoRealNontrivialZero`; and
6. a complete mathematical proof (below) that both components of `WeilConverseInputs`
   are true classically, together with the sharpness observation that
   `NoRealNontrivialZero` is genuinely needed for the even-real formulation of
   positivity.

## Files and main declarations

* `WeilAudit.lean` (namespace `WeilEF`)
  * `Qfull (f) : ℂ := ∑' ρ : ℂ, if NontrivialZero ρ then (Phi f ρ)^2 else 0`.
  * `summable_Qfull` : absolute summability of the `Qfull` summand for `EvenRealTest f`.
  * `tendsto_Qtrunc_Qfull` : `Qtrunc f T → Qfull f` as `T → ∞`.
  * `isWeilLimit_Qfull` : `IsWeilLimit f (Qfull f).re`.
  * `weilConvergence_unconditional : WeilConvergence`.
  * `WeilQ_eq_Qfull_re` : `WeilQ f = (Qfull f).re`.
  * `weilPositivity_iff_forall_Qfull` :
    `WeilPositivity ↔ ∀ f, EvenRealTest f → 0 ≤ (Qfull f).re`.
  * `weilPositivityQ_iff_weilPositivity'` and `weilPositivityQ_iff_forall_Qfull`
    (convergence hypothesis discharged).
  * `Qfull_conj`, `Qfull_eq_re` : `Qfull f` is real for even real `f`.
  * `zeroOrbit ρ := {ρ, conj ρ, 1-ρ, 1-conj ρ}`; `zeroOrbit_card_four`;
    `Phi_on_zeroOrbit`; `sum_orbit_sq` : if `EvenRealTest f` and `Phi f ρ = I`,
    with `ρ.re ≠ 1/2`, `ρ.im ≠ 0`, then
    `∑ z ∈ zeroOrbit ρ, (Phi f z)^2 = -4`.
  * `Qtail f ρ` (sum over the complement of the orbit) and
    `Qfull_eq_orbit_add_Qtail`.
  * `Qfull_re_neg_of_orbit_Itail` : `Phi f ρ = I` and `(Qtail f ρ).re < 3`
    imply `(Qfull f).re < 0`.
  * `EvenIsolationTail`, `WeilNegTest`, `NoRealNontrivialZero`,
    `WeilConverseInputs := EvenIsolationTail ∧ NoRealNontrivialZero`.
  * `weilNegTest_of_isolationTail`, `weilConverse_of_weilNegTest`,
    `weilConverse_of_isolationTail`,
    `weilConverse_of_analyticInputs`, `weilConverse_of_inputs`.

* `Isolation.lean` (namespace `WeilIsolation`)
  * `Psi g w = ∫ u, g u * exp (w*u)` with `Phi_eq_Psi_real`.
  * `psi_deriv_ibp`, `psi_iteratedDeriv`: iterated integration by parts.
  * `polyD P g := ∑_{k≤deg P} P.coeff k * (-1)^k * g^{(k)}` and
    `psi_polyD : Psi (polyD P g) w = P.eval w * Psi g w`.
  * `realSymm g u := 2 * (g u + g (-u)).re`, an even real function; `Phi_realSymm`:
    `Phi (realSymm g) s = Psi g w + Psi g (-w) + conj (Psi g (conj w)) +
    conj (Psi g (-(conj w)))`, where `w = s - 1/2`.
  * **`exists_evenRealTest_interp_finite`** (finite even-real interpolation):
    for `ρ₀` with `NontrivialZero ρ₀`, `ρ₀.re ≠ 1/2`, `ρ₀.im ≠ 0`, and a finite
    set `E` of nontrivial zeros satisfying
    `z ∈ E → conj z ∈ E`, `z ∈ E → 1-z ∈ E`, and
    `z ∈ E → z ∉ {ρ₀, conj ρ₀, 1-ρ₀, 1-conj ρ₀}`, there exists `f` with
    `EvenRealTest f`, `Phi f ρ₀ = I`, and `∀ z ∈ E, Phi f z = 0`.

* `Gaussian.lean` (namespace `WeilIsolation`)
  * `gaussC ε w₀ u = ((π / (ε²/4))^(1/2))⁻¹ * exp (-(ε²/4) u² - w₀ u)`.
  * `psi_gaussC` : `Psi (gaussC ε w₀) w = exp ((w - w₀)² / ε²)` for `ε > 0`.
  * `gaussCut ε w₀ L u = bump (u/L) * gaussC ε w₀ u`.
  * `gaussCut_contDiff`, `gaussCut_hasCompactSupport`,
    `tendsto_psi_gaussCut` (pointwise `L → ∞` convergence of the cut-off transforms).

* `Axioms.lean` — `#print axioms` transcript for all theorems above.

## The reduction `WeilConverseInputs → WeilEF.WeilConverse`

```lean
def EvenIsolationTail : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 → ∀ η : ℝ, 0 < η →
    ∃ f : ℝ → ℝ, EvenRealTest f ∧ Phi f ρ = Complex.I ∧ (Qtail f ρ).re < η

def NoRealNontrivialZero : Prop :=
  ∀ ρ : ℂ, NontrivialZero ρ → ρ.im ≠ 0

def WeilConverseInputs : Prop := EvenIsolationTail ∧ NoRealNontrivialZero

theorem weilConverse_of_inputs (H : WeilConverseInputs) : WeilEF.WeilConverse
```

Proof (formalized in `WeilAudit.lean`): assume `WeilPositivity` and suppose
`¬ RiemannHypothesis`. Unpacking Mathlib's `RiemannHypothesis` gives a nontrivial zero
`ρ` with `ρ.re ≠ 1/2`.  By `NoRealNontrivialZero`, `ρ.im ≠ 0`.  By
`EvenIsolationTail` (with `η = 3`) there is `f` with `EvenRealTest f`,
`Phi f ρ = I` and `(Qtail f ρ).re < 3`.  `Qfull_re_neg_of_orbit_Itail` and
`sum_orbit_sq` give `(Qfull f).re < 0`, while `isWeilLimit_Qfull` says
`IsWeilLimit f (Qfull f).re`, contradicting `WeilPositivity`. ∎

## Mathematical proof of the two inputs

### 1. `NoRealNontrivialZero`

A real nontrivial zero has `0 < Re s < 1` (`ZetaZeroStructure.zeta_eq_zero_imp_trivial_or_strip`).
For real `0 < s < 1`, `ζ(s) < 0`.  Indeed, the alternating Dirichlet series
`η(s) = ∑_{n≥1} (-1)^{n-1} n^{-s}` converges for `Re s > 0` (alternating series with
decreasing terms on the real axis; uniformly on compact sets in `Re s > 0` by Abel
summation), and for `Re s > 1` absolute convergence gives
`η(s) = ∑ n^{-s} - 2∑ (2n)^{-s} = (1 - 2^{1-s}) ζ(s)`.
Both sides are holomorphic in `Re s > 0`, so the identity extends to `Re s > 0`.
For real `0 < s < 1`, `η(s) > 0` (alternating series starting with a positive term,
alternating estimate), while `1 - 2^{1-s} < 0`; hence `ζ(s) = η(s)/(1-2^{1-s}) < 0`,
so `ζ(s) ≠ 0`.  (Equivalently this is the classical non-vanishing of `ζ` on `(0,1)`.)
Thus every real zero of `ζ` is either trivial or `s = 1`; a nontrivial real zero is
impossible.

**Sharpness (why this input cannot be omitted from the even-real criterion).**
If there were a real zero `β ∈ (0,1)`, `β ≠ 1/2`, then for every even real `f` one has
`Φ_f(β) ∈ ℝ` (the integrand `f(u)e^{(β-1/2)u}` is real) and `Φ_f(1-β)=Φ_f(β)`.
The orbit `{β, 1-β}` would contribute `2 Φ_f(β)^2 ≥ 0` to `Q(f)`; the even-real
positivity statement alone cannot detect such a zero.  So the classical input
"no real zeros in `(0,1)`" is genuinely part of Weil's criterion in this formulation
(the complex-valued formulation on `ℝ_+^×` detects real zeros by using both
`Φ(β)` and `Φ(1-β)` independently).

### 2. `EvenIsolationTail` — the compactly supported interpolation/Gaussian-tail lemma

We give the complete classical proof for the exact normalisation of the formal
statement.  Write `ρ₀ = β + iγ` with `β ≠ 1/2`, `γ ≠ 0`, and put `w = s - 1/2`,
`w₀ = ρ₀ - 1/2 = (β-1/2) + iγ`.  The orbit in the `w`-plane is
`O_w = {w₀, -w₀, \bar w₀, -\bar w₀}`; the four points are distinct because
`β ≠ 1/2` and `γ ≠ 0`.  Fix `η > 0`.

**Step 1 (finite band).** Choose `R > max(|γ|+1, 1)`.  Let
`E_s = {z ∈ zerosInStrip R : z ∉ O_s}`, where
`O_s = {ρ₀, \barρ₀, 1-ρ₀, 1-\barρ₀}`.  This is finite
(`ZetaZeroStructure.finite_nontrivialZeros_im_le`) and invariant under `z ↦ 1-z`
and `z ↦ \bar z` (both preserve `|Im z|`).  Let `E_w = {z - 1/2 : z ∈ E_s}`; it is
finite, invariant under `w ↦ -w` and `w ↦ \bar w`, and disjoint from `O_w`.

**Step 2 (polynomial and Gaussian).** Put
`Q(w) = ∏_{r ∈ E_w ∪ {-w₀, \bar w₀, -\bar w₀}} (w - r)`.
Then `deg Q = d < ∞`, `Q(w₀) ≠ 0`, and `Q(r)=0` at every point of `E_w` and at
`-w₀, \bar w₀, -\bar w₀`.
Fix `ε > 0` (e.g. `ε = 1`) and set
`b_ε(u) = (π/(ε²/4))^{-1/2} exp (-(ε²/4) u² - w₀ u)`.
By the complex Gaussian integral
`∫_ℝ exp(-a u² + c u) du = (π/a)^{1/2} exp(c²/(4a))` (`Re a > 0`), one has
`Ψ_{b_ε}(w) = ∫ b_ε(u) e^{wu} du = exp((w-w₀)²/ε²)`
(the formal identity `psi_gaussC`).

**Step 3 (compact cutoff and uniform weighted approximation).** Let
`χ ∈ C_c^∞(ℝ)` satisfy `0 ≤ χ ≤ 1`, `χ = 1` on `[-1,1]`, and
`supp χ ⊂ [-2,2]` (e.g. `ContDiffBump`).  Set
`B_L(w) = ∫ χ(u/L) b_ε(u) e^{wu} du`, `G(w) = exp((w-w₀)²/ε²)`.
Claim: for every `N ≥ 0`,
```
sup_{|Re w| ≤ 1/2, |Im w| ≥ 1} (1+|Im w|)^N |B_L(w) - G(w)| → 0   (L → ∞).
```
Indeed `B_L(w)-G(w) = ∫ h_L(u)e^{wu}du` with `h_L(u) = (χ(u/L)-1)b_ε(u)`.
Since `χ=1` on `[-1,1]`, `h_L` vanishes for `|u| ≤ L`.  Integrating by parts `N`
times (all boundary terms vanish because `h_L^{(j)}` is a Gaussian-polynomial,
decaying faster than any power) gives
`|B_L(w)-G(w)| ≤ |w|^{-N} ∫ |h_L^{(N)}(u)| e^{(Re w)u} du`.
The derivatives `h_L^{(N)}` are supported in `|u| ≥ L`, are sums of terms
`χ^{(j)}(u/L) L^{-j} b_ε^{(N-j)}(u)` and the Gaussian tail, and
`b_ε^{(m)}(u)` is a polynomial in `u` of degree `≤ m` times `b_ε(u)`.
On `|Re w| ≤ 1/2` one has
`|b_ε(u)e^{wu}| ≤ C exp(-ε²u²/4 + C_1 |u|)`,
so the integral is `≤ C_N' e^{-c L²}` for large `L`.  Hence for `|Im w| ≥ 1`
the weighted bound is `≤ C_N'' e^{-cL²}`, uniformly in the strip; for
`|Im w| ≤ 1` it follows from dominated convergence.  This proves the claim.

**Step 4 (the complex test function and its symmetrisation).**  Choose `L` so large
that `B_L(w₀)` is within `1/2` of `G(w₀)=1` (in particular `B_L(w₀) > 0` and
nonzero).  Define
`g(u) = c · (polyD Q (χ(·/L) b_ε))(u)`,
where `polyD Q h = ∑_{k≤d} Q_k (-1)^k h^{(k)}` and
`c = i / (Q(w₀) B_L(w₀))`.
Integration by parts gives
`Ψ_g(w) = c Q(w) B_L(w)`.
Finally set `f(u) = 2 Re(g(u)+g(-u)) = realSymm g`.  Then `f` is real, even,
`C^∞`, compactly supported, and
```
Φ_f(s) = Ψ_g(w) + Ψ_g(-w) + conj(Ψ_g(\bar w)) + conj(Ψ_g(-\bar w)),
   w = s - 1/2.
```
At `s = ρ₀` (`w = w₀`): the three roots `-w₀, \bar w₀, -\bar w₀` of `Q` kill the
last three terms, and `Ψ_g(w₀) = c Q(w₀) B_L(w₀) = i`.  Thus `Φ_f(ρ₀) = i`.
For `z ∈ E_s` (`w = z-1/2 ∈ E_w`), the four points `±w, ±\bar w` all lie in `E_w`
(by symmetry of `E_w`), hence are roots of `Q`; all four terms vanish and
`Φ_f(z)=0`.

**Step 5 (tail estimate).**  It remains to show that `(Qtail f ρ₀).re < η`; it is
enough to prove `∑_{ρ ∉ O_s, NontrivialZero ρ} |Φ_f(ρ)|² < η` (the `Qtail` sum is
this sum restricted to the complement of `O_s`).  There are two parts.

*Finite part.*  For `ρ ∈ E_s`, `Φ_f(ρ)=0` exactly.

*Tail.*  For a zero `ρ` with `|Im ρ| > R`, write `w_ρ = ρ - 1/2`; all four
arguments `±w_ρ, ±\bar w_ρ` have real part in `[-1/2,1/2]` and imaginary part
`±Im ρ`, so `|Im(arg) - γ| ≥ R - |γ| ≥ 1`.  The polynomial bound
`|Q(w)| ≤ C_R (1+|w|)^{d}` on `|Re w|≤1/2` (with `C_R` depending only on `R`,
since `w₀` and the roots are fixed once `R` is fixed) gives, using Step 3 with
`N = d + 2`,
`|Ψ_g(arg)| ≤ C_{R} (1+|Im ρ|)^d ( |G(arg)| + δ_L (1+|Im ρ|)^{-N} )`,
where `δ_L → 0` as `L → ∞` (and `g`/`c` fixed once `R,ε,L` are fixed).  The Gaussian
term satisfies
`|G(w_ρ)| = exp((Re(w_ρ-w₀))²/ε² - (Im(w_ρ-w₀))²/ε²)`
`≤ C_ε exp(-(Im ρ - γ)²/ε²)`.
Using `(Im ρ - γ)² ≥ R_1² := (R-|γ|)²` for `|Im ρ| > R` and the zero-counting
bound `# zeroSet T ≤ C_0 T log T` (which gives
`∑_{ρ} (1+|Im ρ|)^{-2} < ∞`), one obtains
```
∑_{|Im ρ|>R} |Φ_f(ρ)|²
  ≤ C'_R [ e^{-2 R_1²/ε²} + δ_L² ] Σ_ρ (1+|Im ρ|)^{-2}.
```
The constant `C'_R` depends on `R` (through `d = d_R`, `Q(w₀)`, `C_R`) but is finite
for each fixed `R`.  Since `d_R = O(R log R)`, the exponential factor
`e^{-2R_1²/ε²}` dominates any power of `R`.  Hence choose `R` first so large that
the Gaussian tail sum is `< η/4`; then choose `L` so large that `B_L(w₀) ∈ (1/2,3/2)`
and the error term `C'_R δ_L² Σ_ρ (1+|Im ρ|)^{-2} < η/4`.  This gives
`∑_{ρ ∉ O_s} |Φ_f(ρ)|² < η`, hence `(Qtail f ρ₀).re < η` (and in fact its modulus
is `< η`).  Taking `η = 3` gives the statement of `EvenIsolationTail`. ∎

Notes: the proof uses only the zero-side sum and the zero count; no multiplicity
assumption and no explicit formula are needed.  The Gaussian tail is what makes the
construction uniform over the infinitely many zeros; the polynomial `Q` supplies exact
finite vanishing.  The formal `Isolation.lean` proves Steps 1–4 in the finite
interpolation form (`exists_evenRealTest_interp_finite`) and `Gaussian.lean` proves
the Gaussian transform identities; Step 3's uniform estimate and Step 5's summation
are the content of the hypothesis `EvenIsolationTail`.

## Audit results

1. **No inconsistent or degenerate definition.**  `EvenRealTest` contains nonzero
   functions (`bump`), `zeroSet T` is a Finset, `Qtrunc` is well-defined, and
   `WeilPositivity` is consistent: `weilPositivity_of_RH` proves it from RH.
   There is no definitional shortcut to `WeilConverse` (a proof would give RH; and RH
   alone already implies `WeilPositivity` even with multiple zeros).
2. **The zero sum is absolutely convergent unconditionally.**  `summable_Qfull`
   and `tendsto_Qtrunc_Qfull` (using `WeilHadamard.summable_zero_Phi`,
   `TargetA.zeroCountingBound`, `Phi_convSelf`) identify `WeilQ f` with
   `(∑'_ρ (Φ_f ρ)^2).re`; no `SimpleNontrivialZeros` or distinct-zero explicit formula
   is required for the converse route.
3. **Multiplicity caveat.**  The distinct-zero explicit formula `WeilEF.ExplicitFormula`
   is equivalent to the multiplicity formula only under `SimpleNontrivialZeros`, which
   is open even under RH.  The zero-side interpolation route used here avoids this
   completely: it uses the distinct-zero sum `Qfull` directly.
4. **Real-zero caveat.**  `WeilPositivity` is *not* by itself strong enough to force
   `ρ.re = 1/2` for a hypothetical real zero in `(0,1)` under the even-real test class
   (`Φ_f(β)^2 ≥ 0`); the classical input `NoRealNontrivialZero` is separated explicitly
   in `WeilConverseInputs`, and proved classically above.
5. **Orbit formula.**  For an off-line non-real zero, the Klein-four orbit
   `{ρ, \barρ, 1-ρ, 1-\barρ}` contributes `4 Re(w²)` with `w = Φ_f(ρ)`; the choice
   `w = i` (which is precisely what the interpolation lemma produces) gives `-4`.

## Axiom transcript

`Axioms.lean` prints all lines of the form
`'WeilEF.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`
(the full list is in the file above; all 29 lines are exactly the three standard
axioms).  No `sorry`, `admit`, `native_decide`, or new `axiom` occurs in any file in
this directory.

## Rebuild command

From this directory (after copying the 14 canonical dependency files listed below and
the three files `WeilAudit.lean`, `Isolation.lean`, `Gaussian.lean`, `Axioms.lean`):

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in WeilEFBase WeilZeroConv ZeroCounting ZeroStructure XiBasic GrowthTest TopInt \
         LambdaBound XiGrowth TargetA TargetAMultiplicity Xi Summability FourierDecay; do
  lean -o "$f.olean" "$f.lean"
done
lean -o WeilAudit.olean WeilAudit.lean
lean -o Isolation.olean Isolation.lean
lean -o Gaussian.olean Gaussian.lean
lean Axioms.lean
```

The canonical dependency files are copies from
`results/lean/weil_positivity/contour/smxvckdmw/m8/` (all byte-identical to the
canonical development; only local `.olean`s are produced in this directory).
