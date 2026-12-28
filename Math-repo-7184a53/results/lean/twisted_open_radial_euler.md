# T4 report: Theorem 5.2 at $D=2$ — multiplicativity and the Euler product

Deliverable: [T4EulerProduct.lean](T4EulerProduct.lean) (self-contained, starts with
`import Mathlib`, 6475 lines).  It was checked with

```bash
lean T4EulerProduct.lean
```

which exits 0.  There is no `sorry`, `admit`, `native_decide`, or new `axiom`.
`#print axioms` on all headline theorems prints exactly
`[propext, choice, Quot.sound]`; the seven audited declarations are

```
TwistedOpen.radialCount_two_mul_of_coprime
TwistedOpen.radialKernel_two_mul_of_coprime
TwistedOpen.eulerProduct_radialKernel_two_hasProd
TwistedOpen.eulerProduct_radialKernel_two
TwistedOpen.eulerProduct_radialKernel_two_explicit
TwistedOpen.eulerProduct_radialKernel_two_of_bounded
TwistedOpen.radial_amplitude_eulerProduct_D2
```

## Formalised statements (verbatim)

```lean
theorem radialCount_two_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    radialCount 2 3 2 (m * n) = radialCount 2 3 2 m * radialCount 2 3 2 n
```

```lean
theorem radialKernel_two_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) :
    radialKernel 2 3 2 (m * n) =
      radialKernel 2 3 2 m * radialKernel 2 3 2 n
```

```lean
theorem eulerProduct_radialKernel_two_explicit {f : ℝ → ℝ}
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ))
    (hsum : Summable (fun k : ℕ =>
      |(radialKernel 2 3 2 k : ℝ) * ((k : ℝ) ^ (-3 : ℤ) * f (k : ℝ))|)) :
    (∏' p : Nat.Primes, ∑' e : ℕ,
        (radialKernel 2 3 2 (p ^ e) : ℝ) *
          ((((p ^ e : ℕ) : ℝ) ^ (-3 : ℤ)) * f (((p ^ e : ℕ) : ℝ)))) =
      ∑' k : ℕ, (radialKernel 2 3 2 k : ℝ) *
        (((k : ℝ) ^ (-3 : ℤ)) * f (k : ℝ))
```

```lean
theorem radial_amplitude_eulerProduct_D2
    {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ t : ℝ, |f t| ≤ M)
    (hf_one : f 1 = 1)
    (hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f ((m * n : ℕ) : ℝ) = f (m : ℝ) * f (n : ℝ)) :
    HasAmplitude (Real.sqrt (2 : ℝ))
        (fun n => f (Q (Real.sqrt (2 : ℝ)) n))
        ((2 / Real.log ((3 : ℝ) + (2 : ℝ) * Real.sqrt (2 : ℝ))) *
          ∏' p : Nat.Primes, ∑' e : ℕ,
            (radialKernel 2 3 2 (p ^ e) : ℝ) *
              ((((p ^ e : ℕ) : ℝ) ^ (-3 : ℤ)) * f (((p ^ e : ℕ) : ℝ)))) ∧
      Summable (fun k : ℕ =>
        |(radialKernel 2 3 2 k : ℝ) *
          (((k : ℝ) ^ (-3 : ℤ)) * f (k : ℝ))|)
```

Here `radialKernel 2 3 2 k` is the committed definition
`∑_{m² | k} radialCount 2 3 2 (k/m²)`, and `radialCount 2 3 2 N` is the committed
counting function `#{O : m_O = N}` at the fundamental totally positive unit
`ε_2 = 3 + 2√2`, so `Δ = log(3 + 2√2)`.

## Comparison with `results/tex/twisted-open.tex`

Theorem 5.2 (`thm:radial`, lines 398–409 of `twisted-open.tex`) reads:

> Every twist of the form `ε=f∘Q_r` is constant on ladders; hence all its ladder means
> exist and
> \[
>   a_\eta(f\circ Q_r)=\frac2\Delta\sum_{k\ge1}\frac{A(k)}{k^3}f(k),
>   \qquad A(k)=\sum_{m^2\mid k}a(k/m^2),\quad a(N)=\#\{\mathcal O:m_{\mathcal O}=N\},
> \]
> the sum converging absolutely for bounded `f`. At `D=2` the counting function `a` is
> multiplicative, so for multiplicative `f` the amplitude is an Euler product.

Line by line:

* *Radial amplitude formula and ladder constancy / absolute convergence for bounded `f`*:
  these are already proved in the committed `results/lean/twisted_open_radial.lean`
  (`thm_radial_official`).  They are copied verbatim into the present self-contained file,
  and `radial_amplitude_eulerProduct_D2` invokes `thm_radial_official` for `D=2, u=3, v=2`.
  Nothing here is assumed as an axiom.
* *`A(k)=∑_{m²|k}a(k/m²)` and `a(N)=#{O:m_O=N}`*: these are the committed definitions
  `TwistedOpen.radialKernel` and `TwistedOpen.radialCount` (copied in the file).
* *`a` is multiplicative at `D=2`*: proved as
  `radialCount_two_mul_of_coprime` (and, for the kernel, `radialKernel_two_mul_of_coprime`).
  The proof identifies `radialCount 2 3 2 N` with the prior `RadialArith.S2.a N`
  (`S2_a_eq_radialCount`), where `a(N)` is the number of square roots of `2 mod N`
  (`a_eq_root_count`), and then uses the Chinese remainder theorem
  (`root_count_mul`, `a_mul_of_coprime`).
* *Multiplicative `f` gives an Euler product*: proved in the general absolutely convergent form
  `eulerProduct_radialKernel_two` / `eulerProduct_radialKernel_two_explicit` and in convergent
  product form `eulerProduct_radialKernel_two_hasProd`:
  \[
    \prod_p{}'\sum_{e\ge0} A(p^e)(p^e)^{-3}f(p^e)
      = \sum_{k\ge1}A(k)k^{-3}f(k).
  \]
  The proof uses Mathlib's Euler product theorem
  `ArithmeticFunction.IsMultiplicative.eulerProduct_hasProd`
  (`Mathlib/NumberTheory/EulerProduct/Basic.lean`), applied to the multiplicative
  arithmetic function `k ↦ A(k) k^{-3} f(k)`.
* *Bounded multiplicative `f`*: `eulerProduct_radialKernel_two_of_bounded` derives the
  absolute-convergence hypothesis from boundedness, and `radial_amplitude_eulerProduct_D2`
  combines it with the committed amplitude formula to give the amplitude as the Euler product.

## Reuse and remaining shortfall

Reused from committed/prior files (copied into the self-contained Lean file, not imported
locally): the whole of `results/lean/twisted_open_radial.lean` (definitions, radial setup,
`thm_radial_official`), plus the prior `D=2` arithmetic development
`.ultramath/smxp5ywq2/m5/Sqrt2.lean` and `Arith.lean` … `Arith7.lean` (root-count
bijection and multiplicativity of `a` and `A`).  Two small local repairs were needed in the
copied prior chain: a `φ` notation collision with the opened `goldenRatio` scope was renamed
to `phiMap`, and the `omega` step in `AAF_eq_A` was replaced by an explicit inequality
proof.  All new declarations are in the final section `T4: multiplicativity at D=2 and the
Euler product`.

Shortfall / convention: the paper does not specify the domain or regularity of a
“multiplicative `f`”.  We formalise the standard interpretation used by the amplitude
formula: `f : ℝ → ℝ` is bounded and satisfies `f 1 = 1` and
`f ((m*n : ℕ) : ℝ) = f m * f n` whenever `m, n : ℕ` are coprime.  (The series identity
`eulerProduct_radialKernel_two_explicit` is proved under absolute convergence alone,
without boundedness.)  No other statement of Theorem 5.2 is missing.
