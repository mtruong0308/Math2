# `twisted_open_defs.lean` — shared definitions for `results/tex/twisted-open.tex`

Compiles with `lean results/lean/twisted_open_defs.lean` (exit 0, ~3 s warm; no `sorry`,
no axioms — it is definitions only).  Everything is in `namespace TwistedOpen`.

Conventions: `Pt = ℤ × ℤ`, a point is `n = (n₄, n₀)` (`n.1 = n₄`, `n.2 = n₀`);
`Twist = Pt → ℝ`.  `φ` is `Real.goldenRatio` (notation from `open scoped goldenRatio`).

## What is defined

### 1. The form, the chamber, the rapidity and the staircase
| name | statement |
|---|---|
| `Q r n` | `n₄² − r² n₀²` |
| `Chamber r n` | `r * |n₀| < n₄` |
| `vartheta r n` | `Real.artanh (r n₀ / n₄)` |
| `Phi r T ε` | `∑' n, if Chamber r n ∧ |vartheta r n| < T then ε n * (Q r n)⁻¹ ^ 3 else 0` (indicator form of `Φ_C(T; ε)`) |
| `PhiSub r T ε` | the same sum over the subtype `{n // Chamber r n ∧ |ϑ| < T}` |
| `HasAmplitude r ε L` | `Tendsto (fun T => Phi r T ε / T) atTop (𝓝 L)` |
| `S r` | `{ε | ∃ L, HasAmplitude r ε L}` |
| `BoundedTwist ε`, `BoundedBy C ε` | `∃ C ≥ 0, ∀ n, |ε n| ≤ C`, resp. `∀ n, |ε n| ≤ C` |
| `normStair r T ε`, `limsupStair r ε`, `liminfStair r ε` | `Φ_C(T; ε)/T` and its `Filter.limsup`/`liminf` at `atTop` |

### 2. Unit action, ladders and the reduction
| name | statement |
|---|---|
| `unitMat D u v` | `!![u, D*v; v, u]`, the matrix of multiplication by `u + v√D` on `(n₄, n₀)` |
| `Mact D u v n` | `(u n₄ + Dv n₀, v n₄ + u n₀)` |
| `sigma n` | `(n₄, −n₀)` (the mirror of the `r = √D` case) |
| `Primitive n` | `Nat.Coprime n₄.natAbs n₀.natAbs` |
| `IsReduced r Δ d` | `1 ≤ d₀ ∧ r d₀ < d₄ ∧ Primitive d ∧ 0 < ϑ(d) ≤ Δ` |
| `IsReducedUV u v d` | `1 ≤ d₀ ∧ u d₀ ≤ v d₄ ∧ Primitive d` (the reduced condition of Lemma 3.1) |
| `rayPoint m d` | `(m d₄, m d₀)` |
| `gO M σ ε d k` | `∑' m, ((m+1)^(-6)) * (ε((m+1) • M^[k] d) + ε((m+1) • σ(M^[k] d)))`, i.e. `g_O(k)` |
| `cO M σ ε d K` | `K⁻¹ ∑_{k<K} g_O(k)` |
| `wO r d` | `(Q r d)⁻¹ ^ 3 = Q_r(d)⁻³` |
| `Sigma r Δ M σ P ε K` | `Δ⁻¹ ∑_{d ∈ P} w_O c_O(K)` for a finite family `P` of directions |
| `Wsum r P` | `∑_{d ∈ P} w_O` |
| `shell M σ P k`, `Gshell r M σ P ε k` | the shell `E_k = {m M^k d, m σ M^k d}` and `G_ε(k) = ∑_O w_O g_O(k)` |

### 3. The dual torus
| name | statement |
|---|---|
| `chi θ n` | `exp(2πi (θ₄ n₄ + θ₀ n₀))` (`χ_θ`, complex character) |
| `epsTheta θ n` | `Re χ_θ(n)` (the real additive character `ε_θ`) |
| `F t` | `∑' m, ((m+1)⁻⁶ : ℝ) • exp(2πi (m+1) t)` (`F(t) = Σ_{m≥1} m⁻⁶ e(mt)`) |
| `H r P x` | `∑_{d ∈ P} w_O F(⟨x, d⟩)` for a finite family `P` |
| `Umat D u v` | `(unitMat D u v)ᵀ` |
| `Uact D u v θ` | `(u θ₄ + v θ₀, Dv θ₄ + u θ₀)` (the action of `U = Mᵀ`) |
| `sigmaDual θ` | `(θ₄, −θ₀)` |
| `BK r P D u v θ K` | `K⁻¹ ∑_{k<K} Re(H(U^k θ) + H(U^k σ θ))` |
| `IsDivergentPoint H0 B` | `H0 ≤ limsup B ∧ liminf B ≤ 0` |

### 4. The norm form at `φ`
| name | statement |
|---|---|
| `NR n` | `n₄² + n₄ n₀ − n₀²` (`N_R(n₄ + φ n₀)`) |
| `Mphi n` | `(n₄ + n₀, n₄ + 2 n₀)` (multiplication by `φ² = 1 + φ`; equals `[[2,1],[1,1]]` on `(n₀, n₄)`) |
| `phiConj` | `1 − φ = (1 − √5)/2` |
| `phiRap n` | `½ log((n₄ + φ n₀)/(n₄ + φ' n₀))` |
| `PhiChamber n` | `0 < N_R n ∧ 0 < phiRap n` |
| `IsReducedPhi d` | `0 < N_R d ∧ 0 < d₀ ≤ d₄ ∧ Primitive d` |
| `negPt n` | `(−n₄, −n₀)` (the mirror at `φ`) |
| `PhiNorm T ε` | `∑' n, if 0 < N_R n ∧ |phiRap n| < T then ε n * (N_R n)⁻³ else 0` |
| `chi5 n` | the quadratic character of conductor 5 (`±1`, `0` on `5 ∣ n`) |
| `aEtaPhi` | `ζ(3) L(3, χ₅) / log φ` (as a real number, using `riemannZeta` and `LSeries`) |

## How to use

Members can copy the definitions they need from `results/lean/twisted_open_defs.lean` into
their own file (the file is self-contained: `import Mathlib` plus the definitions), or place
a copy next to their file and `import` it with `LEAN_PATH` including that directory.  The
file contains no lemmas; it fixes the symbols so that statements of the paper can be
compared verbatim.
