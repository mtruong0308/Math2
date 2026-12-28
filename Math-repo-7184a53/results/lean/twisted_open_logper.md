# Report — T9: `thm:logper` (the log-periodic law, §6.3)

## Deliverable

* File: `LogPer.lean` (self-contained, starts with `import Mathlib`; namespace `LogPer`).
* Compilation: `lean LogPer.lean` — exit status **0**, no `sorry`, `admit` or new `axiom`.
* Axiom audit (`#print axioms` on all headline declarations):
  every audited theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## Main definitions

* `G h L = ∫ w in Set.Iic 0, h (L + w) * Real.exp w` — the limit profile
  `G(L)=∫_{-∞}^0 h(L+w)e^w dw`.
* `runMean h K = (K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, h (Real.log (((k+1:ℕ):ℝ)))` —
  the running means of `b_k = h(log(k+1))`.
* `ODE_solution` — elementary one-dimensional ODE lemma: if `f' = λ(s-f)` on `(a,b)`
  and `f` is continuous on `[a,b]`, then
  `f b = s + (f a - s) exp(-λ(b-a))`.
* `alt L = (-1)^{⌊L⌋}` (2-periodic), `altConst = (e-1)/(e+1)`,
  `alt2 u = alt (u/log 2)` and `Gbase2 L = G alt2 (L log 2)` (also proved equal to the
  base-2 weighted integral `∫_{w≤0} alt(L+w) 2^w log 2 dw`, `Gbase2_eq_integral`).

## Formalised statements (all proved, no hypotheses beyond the paper's)

Let `h : ℝ → ℝ`, `p > 0`, `h` `p`-periodic, bounded by `M`, and of bounded variation
on one period (`BoundedVariationOn h (Set.Icc 0 p)`).

* `runMean_asymptotic` / `runMean_isBigO`:
  `∃ C ≥ 0, ∀ K ≥ 2,
   |runMean h K - G h (log K)| ≤ C * (log K / K)`,
  i.e. `(1/K)Σ_{k<K} b_k = G(log K) + O(log K/K)`.
* `G_continuous_of_periodic_bv`: `Continuous (G h)`.
* `G_periodic`: `Function.Periodic (G h) p`.
* `G_hasDerivAt_of_periodic_bv`: at every `x` with `ContinuousAt h x`,
  `HasDerivAt (G h) (h x - G h x) x` (so `G' = h − G` there).
* `G_hasDerivAt_ae`: `∀ᵐ x, HasDerivAt (G h) (h x - G h x) x` (a.e. version, using the
  a.e. continuity of periodic BV functions).
* `runMean_tendsto_iff`: the running means converge iff `h` is equal a.e. to a constant
  (`∃ c, h =ᵐ[volume] fun _ => c`).
* `runMean_tendsto_iff_of_continuous`: if moreover `h` is continuous, convergence of the
  running means is equivalent to `h` being pointwise constant.
* `thm_logper`: bundled statement of all the above clauses.
* Companion examples (`companion_examples`):
  * `G_alt_range`: `Set.range (G alt) = Set.Icc (-altConst) altConst`,
    `altConst = (e-1)/(e+1)` (natural log, `±0.462117…`).
  * `Gbase2_range`: `Set.range Gbase2 = Set.Icc (-(1/3)) (1/3)` (base 2).

## Proof outline

1. `F h L = ∫_{u≤L} h u e^u du`; translation invariance of Lebesgue measure gives
   `G h L = e^{-L} F h L`. Boundedness gives integrability and `|G h L| ≤ M`.
2. Continuity of `F` follows from `|F L - F L0| ≤ M |e^L - e^{L0}|`; continuity and
   `p`-periodicity of `G` follow.
3. For bounded measurable `h`, `F` has derivative `h(x)e^x` at every continuity point of
   `h` (FTC), hence `G' = h − G` there.
4. A `p`-periodic BV function is locally BV; translating the period shows variation over
   `[-Np,Np]` equals `2N` times the variation over one period, hence variation over
   `[0,t]` is `O(t)`.
5. Comparing `Σ_{k<K} h(log(k+1))` with `∫_0^K h(log x) dx` by the substitution `x=e^u`
   and bounding each unit interval difference by the variation of `h` over
   `[log k, log(k+1)]` telescopes to `2M + O(log K)`, giving `O(log K/K)` after division
   by `K`.
6. Convergence criterion: `G(log K)` has a limit iff `G` is constant (using continuity of
   `G`, its `p`-periodicity and density of `{log K mod p : K∈ℕ}` — proved explicitly in
   `G_eq_const_of_log_nat_tendsto` by choosing `K_n = Nat.ceil (exp(x+n p))`).
   `G` constant forces `h = G` a.e. by the a.e. derivative formula; conversely
   `h =ᵐ c` gives `G ≡ c` by translation invariance of the integral.
7. Companion examples: solve the ODE `G' = h − G` on each unit interval for
   `h = (-1)^{⌊L⌋}` (and its base-2 rescaling), use antiperiodicity `G(L+1) = -G(L)` and
   period `2` to determine the two boundary values `G(0)`, `G(1)`; the explicit formulas
   are monotone between them, and IVT gives the exact ranges.

## Note on “running means converge iff `h` is constant”

For a general bounded periodic BV function the literal pointwise statement is false: for
example `h = 1_ℤ` (1-periodic, bounded, BV) has `b_0 = h(log 1) = 1` and `b_k = 0` for
`k ≥ 1`, so the running means converge to `0` although `h` is not pointwise constant.
The correct statement for BV functions (which are defined only up to null sets in this
context) is the a.e.-constant version, proved as `runMean_tendsto_iff`.  Under the
additional hypothesis that `h` is continuous, the pointwise version is proved as
`runMean_tendsto_iff_of_continuous`.

## What remains unproved

Nothing in the target T9 statement is left unproved in `LogPer.lean`:
asymptotic, continuity, periodicity, derivative identity, the convergence criterion and
both companion range computations are complete and axiom-clean.  The only item not
separately formalised is the numerical decimal expansion `0.462117…` (the exact closed
form `(e−1)/(e+1)` is proved) and an explicit BV proof for the concrete step function
`alt` (its range and ODE properties are proved; its boundedness/measurability/periodicity
are proved as well).  The concise final `lean LogPer.lean` run exited 0.

## Main exported declarations

`G`, `runMean`, `G_continuous_of_periodic_bv`, `G_periodic`,
`G_hasDerivAt_of_periodic_bv`, `G_hasDerivAt_ae`, `runMean_asymptotic`,
`runMean_isBigO`, `runMean_tendsto_iff`, `runMean_tendsto_iff_of_continuous`,
`thm_logper`, `alt`, `altConst`, `G_alt_range`, `Gbase2`, `Gbase2_eq_integral`,
`Gbase2_range`, `companion_examples`.
