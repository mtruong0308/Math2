# The rapidity-envelope coefficient at the golden ratio: a machine-checked derivation on Mathlib

The cone-restricted lattice sum has an envelope linear in the rapidity
([kk-simul.md](kk-simul.md)):

$$S(k)=a_\eta\,\eta_{\max}+O(1),\qquad
\eta_{\max}=\operatorname{artanh}\tfrac{r}{k},\qquad r=L_4/L_0 .$$

At $r=\sqrt2$ the coefficient is exactly computable,
$a_\eta=A/\log(1+\sqrt2)$ with $A=\sum_{\text{orbits}}q^{-3}=1.15202784$, because
$q=n_4^2-2n_0^2$ is an *integer* and the units $3+2\sqrt2$ act on the lattice.
This note does the same for $r=\varphi$: the density is machine-checked in Lean,
and the amplitude, which an earlier draft could only bound below, turns out to
have an exact value (Section 4).

Files: [lean/phi_rapidity.lean](lean/phi_rapidity.lean) (Lean 4, Mathlib),
[phi_rapidity_check.py](phi_rapidity_check.py) (numerics),
[tex/phi_rapidity.pdf](tex/phi_rapidity.pdf) (the full paper proof).

## 1. What Lean proves, and what is Mathlib's

The Lean file is deliberately thin. Everything about $\varphi$ and the Fibonacci
numbers that Mathlib already has is **quoted, not reproved**:

| statement | where it lives |
|---|---|
| $\varphi^2=\varphi+1$, $\varphi^{-1}=\varphi-1$ | Mathlib, `goldenRatio_sq`, `inv_goldenRatio` |
| $\varphi\psi=-1$, $\varphi+\psi=1$, $\varphi-\psi=\sqrt5$ | Mathlib, `goldenRatio_mul_goldenConj`, `goldenRatio_add_goldenConj`, `goldenRatio_sub_goldenConj` |
| Binet: $F_k=(\varphi^k-\psi^k)/\sqrt5$ | Mathlib, `coe_fib_eq` |
| gap identity: $F_{k+1}-\varphi F_k=\psi^k$ | Mathlib, `fib_succ_sub_goldenRatio_mul_fib` |
| ratio limit: $F_{k+1}/F_k\to\varphi$ | Mathlib, `tendsto_fib_succ_div_fib_atTop` (S. Broshi, 2025) |

The ratio limit is the newest of these: it is in
`Mathlib/Analysis/SpecificLimits/Fibonacci.lean`, whose module docstring reads
"We prove that the ratio of consecutive Fibonacci numbers tends to the golden
ratio." Nothing in the present file duplicates it.

What the file **adds** is eleven theorems about the indefinite form (the table lists ten; `qFib_exact` is the eleventh)
$q(n_0,n_4)=n_4^2-\varphi^2n_0^2$ and its near-null Fibonacci points
$(n_0,n_4)=(F_{2m},F_{2m+1})$, none of which is in Mathlib:

| Lean name | statement |
|---|---|
| `sub_G` | $\dfrac1{\sqrt5}-\dfrac{F_k}{\varphi^k}=\dfrac{(-1)^k}{\varphi^{2k}\sqrt5}$ |
| `abs_sub_G` | $\Bigl\lvert\dfrac1{\sqrt5}-\dfrac{F_k}{\varphi^k}\Bigr\rvert=\dfrac1{\varphi^{2k}\sqrt5}$ |
| `qFib_closed` | $q_{2m}=\dfrac{2\varphi}{\sqrt5}-\dfrac{\psi^{4m}}{\sqrt5}$ |
| `qFib_bound` | $\Bigl\lvert q_{2m}-\dfrac{2\varphi}{\sqrt5}\Bigr\rvert\le\dfrac1{\varphi^{4m}}$ |
| `E_eq` | $\mathrm{e}^{2\eta_m}=(F_{2m+1}+\varphi F_{2m})\varphi^{2m}=2\varphi^{2m+1}F_{2m}+1$ |
| `E_closed` | $\mathrm{e}^{2\eta_m}=\dfrac{2\varphi^{4m+1}-1}{\sqrt5}$ |
| `E_pos` | $\mathrm{e}^{2\eta_m}>0$ |
| `Etwo_ratio` | $\dfrac{E_{m+1}}{E_m}\longrightarrow\varphi^4$ |
| `rapidity_spacing` | $2(\eta_{m+1}-\eta_m)\longrightarrow4\log\varphi$ |
| `eta_spacing` | $\eta_{m+1}-\eta_m\longrightarrow2\log\varphi$ |

The file compiles with `lean phi_rapidity.lean` (exit 0), contains no `sorry`,
and every theorem above depends only on `[propext, Classical.choice,
Quot.sound]` (checked with `#print axioms`).

## 2. The exact error, the closed form, and the bound

Binet's formula fixes the error of $F_k/\varphi^k$ about $1/\sqrt5$ exactly, not
just asymptotically: from $F_k=(\varphi^k-\psi^k)/\sqrt5$ and $\psi=-\varphi^{-1}$,

$$\frac1{\sqrt5}-\frac{F_k}{\varphi^k}=\frac{\psi^k}{\sqrt5\varphi^k}
=\frac{(-1)^k}{\sqrt5\,\varphi^{2k}} ,$$

which is `sub_G`; `abs_sub_G` is the same with $|(-1)^k|=1$.

The mass squared of the $2m$-th point then has a closed form. Write the gap
identity at $2m$ as $F_{2m+1}=\varphi F_{2m}+\psi^{2m}$ and factor:

$$q_{2m}=(F_{2m+1}-\varphi F_{2m})(F_{2m+1}+\varphi F_{2m})
=\psi^{2m}\bigl(2\varphi F_{2m}+\psi^{2m}\bigr).$$

Since $2m$ is even, $\psi^{2m}=\varphi^{-2m}$, and $F_{2m}=\varphi^{2m}G_{2m}$;
the two terms are therefore $2\varphi G_{2m}$ and $\varphi^{-4m}$:

$$q_{2m}=2\varphi\,G_{2m}+\varphi^{-4m}.$$

Substituting $G_{2m}=1/\sqrt5-\varphi^{-4m}/\sqrt5$ from `sub_G`, and using
$1-2\varphi/\sqrt5=-1/\sqrt5$ (which is $2\varphi=1+\sqrt5$),

$$q_{2m}=\frac{2\varphi}{\sqrt5}+\varphi^{-4m}\Bigl(1-\frac{2\varphi}{\sqrt5}\Bigr)
=\frac{2\varphi}{\sqrt5}-\frac{\varphi^{-4m}}{\sqrt5}
=\frac{2\varphi}{\sqrt5}-\frac{\psi^{4m}}{\sqrt5},$$

which is `qFib_closed`. Since $4m$ is even, $\psi^{4m}=\varphi^{-4m}$, so the error
is *exactly*

$$q_{2m}-\frac{2\varphi}{\sqrt5}=-\frac{1}{\sqrt5\,\varphi^{4m}},
\qquad\text{hence}\qquad
\Bigl\lvert q_{2m}-\frac{2\varphi}{\sqrt5}\Bigr\rvert
=\frac{1}{\sqrt5\,\varphi^{4m}}\le\frac{1}{\varphi^{4m}} ,$$

which is `qFib_bound`. The rate is sharp and the constant is off by exactly
$\sqrt5$. An earlier routing through the triangle inequality gave the weaker
$3\varphi^{-4m}$; the closed form gives $\varphi^{-4m}$.

Numerically (script section 4):

| $m$ | $q_{2m}$ | $\lvert q_{2m}-2\varphi/\sqrt5\rvert$ | $\varphi^{-4m}/\sqrt5$ | bound $\varphi^{-4m}$ |
|---|---|---|---|---|
| 1 | $1.381966011250105$ | $6.5248\times10^{-2}$ | $6.5248\times10^{-2}$ | $1.4590\times10^{-1}$ |
| 4 | $1.447010961296372$ | $2.0263\times10^{-4}$ | $2.0263\times10^{-4}$ | $4.5310\times10^{-4}$ |
| 6 | $1.447209282180428$ | $4.3133\times10^{-6}$ | $4.3133\times10^{-6}$ | $9.6449\times10^{-6}$ |
| 8 | $1.447213503685619$ | $9.1814\times10^{-8}$ | $9.1814\times10^{-8}$ | $2.0530\times10^{-7}$ |
| 10 | $1.447213593545576$ | $1.9544\times10^{-9}$ | $1.9544\times10^{-9}$ | $4.3701\times10^{-9}$ |
| 12 | $1.447213595458357$ | $4.1601\times10^{-11}$ | $4.1601\times10^{-11}$ | $9.3024\times10^{-11}$ |

The error column and the exact-formula column agree to all printed digits, as
they must: the identity is proved, not fitted.

## 3. The rapidity spacing

The rapidity of the $2m$-th point is defined by
$\mathrm{e}^{2\eta_m}=(F_{2m+1}+\varphi F_{2m})/(F_{2m+1}-\varphi F_{2m})$. The
denominator is $\psi^{2m}=\varphi^{-2m}$ by the gap identity, so

$$E_m:=\mathrm{e}^{2\eta_m}=(F_{2m+1}+\varphi F_{2m})\varphi^{2m}
=2\varphi^{2m+1}F_{2m}+1 ,$$

which is `E_eq`; and substituting $G_{2m}$ from `sub_G` gives the
Fibonacci-free form

$$E_m=\frac{2\varphi^{4m+1}-1}{\sqrt5}$$

(`E_closed`). Multiplying numerator and denominator by $\varphi^{-4m}$,

$$\frac{E_{m+1}}{E_m}
=\frac{2\varphi^5-\varphi^{-4m}}{2\varphi-\varphi^{-4m}}
\longrightarrow\frac{2\varphi^5}{2\varphi}=\varphi^4 ,$$

which is `Etwo_ratio`; since $\log$ is continuous and $E_m>0$,

$$2(\eta_{m+1}-\eta_m)=\log\frac{E_{m+1}}{E_m}\longrightarrow\log\varphi^4
=4\log\varphi ,$$

i.e. $\eta_{m+1}-\eta_m\to2\log\varphi$: consecutive chamber points are
$2\log\varphi$ apart in rapidity (`rapidity_spacing`, `eta_spacing`).

Only even $k$ lie in the chamber: the gap identity reads
$F_{k+1}-\varphi F_k=(-1)^k\varphi^{-k}$, positive exactly for even $k$. So the
chamber points are $k=2m$ and the spacing above is the spacing between
consecutive chamber points.

Numerically, $\eta_{k+2}-\eta_k$ against $2\log\varphi=0.962423650119206895$:

| $k$ | $\eta_{k+2}-\eta_k$ | error | ratio |
|---|---|---|---|
| 6 | $0.96283371190176792915$ | $4.1\times10^{-4}$ | --- |
| 10 | $0.9624323740933206229$ | $8.7\times10^{-6}$ | $0.02127$ |
| 14 | $0.96242383581765370257$ | $1.9\times10^{-7}$ | $0.02129$ |
| 18 | $0.96242365407202694156$ | $4.0\times10^{-9}$ | $0.02129$ |
| 22 | $0.96242365020334755593$ | $8.4\times10^{-11}$ | $0.02129$ |
| 26 | $0.96242365012099793298$ | $1.8\times10^{-12}$ | $0.02129$ |

The error falls by $\varphi^{-8}$ per four steps, i.e. as $\varphi^{-2k}$, which
is what the exact formula predicts. The density of chamber points per unit
rapidity is therefore $1/(2\log\varphi)$.

## 4. The amplitude: an exact value, not an upper bound

The coefficient is $a_\eta(\varphi)=\lim_T T^{-1}\sum_{0<\eta<T}q^{-3}$ over the
chamber. The earlier version of this note claimed the upper bound needed the
equidistribution of $\{n\varphi\}$ (Weyl) and gave only the one-sided
$a_\eta\ge5\sqrt5/(8\varphi^3\log\varphi)=0.6855921$. **That is superseded.** The
amplitude has an exact value.

**Theorem.** *With $\varphi=(1+\sqrt5)/2$, $q=n_4^2-\varphi^2n_0^2$ and
$\eta=\operatorname{artanh}(\varphi|n_0|/n_4)$ over the chamber $n_4>\varphi|n_0|$,*

$$a_\eta=\lim_{T\to\infty}\frac1T\sum_{0<\eta<T}\frac1{q^3}
=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)
=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta_{\mathbb Q(\sqrt5)}(3)
=0.7044788044263496475\ldots$$

*with $\chi_5$ the character of conductor $5$; more precisely, for the one-cone sum
$\Phi(T)$ and $T=\operatorname{artanh}(\varphi/k)$,*

$$\Phi(T)=\frac{T}{2\log\varphi}\Sigma_*+O(1),\quad
\Sigma_*=\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)=0.3390035311938\ldots,\quad
S(k)=\zeta(6)+a_\eta T+O(1),$$

*the $O(1)$ being bounded by $0.404104$ for all $T\ge0$ in $\Phi$, and by $0.808209$ for $S(k)$ ($k>\varphi$); the earlier constants $0.42$ and $1.6$ are superseded (see `kk-rphi-cone-sums.md` Result 7).*

The mechanism is not equidistribution but an **exact renormalisation**, and it is
available because $\varphi$ is quadratic. Let $M=A^2=\begin{pmatrix}2&1\\1&1\end{pmatrix}$
be the square of the continued-fraction shift, acting by $M(p,q)=(2p+q,p+q)$, and
let $\mathcal D=\{p\ge2q\}$. Then:

1. *Partition.* Every lattice point of the cone $\{q\ge1,\ p>\varphi q\}$ is a
   unique $M^k d$ with $k\ge0$, $d\in\mathcal D$.
2. *Orbit law.* With $x=p-\varphi q$, $z=(p+\varphi q)/(p-\varphi q)$ and
   $N=p^2-pq-q^2$, the point $M^k d$ has
   $x_k=x\varphi^{-2k}$, $z_k+\tfrac1{\sqrt5}=\varphi^{4k}\bigl(z+\tfrac1{\sqrt5}\bigr)$,
   so its weight converges along the orbit:
   $$Q_k=x^2\Bigl(z+\tfrac1{\sqrt5}\bigl(1-\varphi^{-4k}\bigr)\Bigr)\;\longrightarrow\;
   Q_\infty=x^2\bigl(z+\tfrac1{\sqrt5}\bigr)=\frac{2\varphi}{\sqrt5}\,N .$$
3. *Counting.* The orbit meets $\{\eta<T\}$ in $T/(2\log\varphi)+O(1)$ points,
   uniformly in $d$.
4. *Arithmetic.* $\#\{d\in\mathcal D:N(d)=N\}=\sum_{e\mid N}\chi_5(e)$, the count of
   ideals of norm $N$ in $\mathbb Q(\sqrt5)$ (class number $1$), whence
   $$\sum_{d\in\mathcal D}\frac1{N(d)^3}=\sum_{N\ge1}\frac{1}{N^3}\sum_{e\mid N}\chi_5(e)
   =\zeta(3)L(3,\chi_5).$$

Combining, $a_\eta=\bigl(\tfrac{2\varphi}{\sqrt5}\bigr)^{-3}\zeta(3)L(3,\chi_5)/\log\varphi$.

Three things are worth noting. First, the weight $q$ is *not* preserved by $M$ —
this is the point that defeated the "exact orbit" idea — but it converges
geometrically to $\tfrac{2\varphi}{\sqrt5}N$, and the drift is summable, so it
affects only the $O(1)$ term. Second, the Fibonacci stratum $p=2q$ of
$\mathcal D$ contributes exactly $\zeta(6)(2\varphi/\sqrt5)^{-3}/\log\varphi=0.6974824$,
which is the rigorous lower bound this note previously quoted as optimal; the
remaining $1.0\%$ is the rest of the fundamental domain. Third, the value is
$0.38\sigma$ from the non-rigorous staircase fit $0.70194\pm0.00673$ of
[kk-simul.md](kk-simul.md), and reproduces the $\sqrt2$ analogue
$A/\log(1+\sqrt2)=1.307082$ exactly by the same argument with units in place of
the contracting renormalisation.

**What remains open.** The argument uses that $\varphi$ is quadratic, i.e. that an
integral substitution fixing the ray exists. For a general badly approximable
$r$ there is no such substitution, and the existence of the limit is not settled.
The no-exact-orbit statement of the earlier draft is still true — the integer
automorphs of $x^2-\varphi^2y^2$ are only the four trivial ones, and $T(n_0,n_4)=(n_4+n_0,n_0)$
does not scale $q$ — but it is no longer an obstruction: the renormalisation acts
on the lattice points, not on the values of $q$.

## 5. Honest accounting

| statement | status |
|---|---|
| $\varphi^2=\varphi+1$, $\varphi^{-1}=\varphi-1$, $\varphi\psi=-1$ | Mathlib |
| Binet, $F_{k+1}-\varphi F_k=\psi^k$ | Mathlib (`coe_fib_eq`, `fib_succ_sub_goldenRatio_mul_fib`) |
| $F_{k+1}/F_k\to\varphi$ | Mathlib (`tendsto_fib_succ_div_fib_atTop`) |
| only even $k$ are in the chamber | corollary of Mathlib's gap identity |
| $(1/\sqrt5-F_k/\varphi^k)$ exact | **proved in Lean** (`sub_G`, `abs_sub_G`) |
| $q_{2m}=2\varphi/\sqrt5-\psi^{4m}/\sqrt5$ | **proved in Lean** (`qFib_closed`) |
| $\lvert q_{2m}-2\varphi/\sqrt5\rvert\le\varphi^{-4m}$ | **proved in Lean** (`qFib_bound`) |
| $\mathrm{e}^{2\eta_m}=2\varphi^{2m+1}F_{2m}+1$, $= (2\varphi^{4m+1}-1)/\sqrt5$ | **proved in Lean** (`E_eq`, `E_closed`) |
| $E_{m+1}/E_m\to\varphi^4$ | **proved in Lean** (`Etwo_ratio`) |
| $\eta_{m+1}-\eta_m\to2\log\varphi$ | **proved in Lean** (`eta_spacing`) |
| no non-trivial integer automorphs of $x^2-\varphi^2y^2$ | by hand; checked by brute force |
| renormalisation partition $\mathcal C=\bigsqcup_k M^k(\mathcal D)$ | proved (and checked numerically, depth $\le6$) |
| $Q_k\to(2\varphi/\sqrt5)N$ along $M$-orbits | proved |
| $\#\{\mathcal D\text{-points of norm }N\}=\sum_{e\mid N}\chi_5(e)$ | proved; checked for $N\le40000$ |
| $a_\eta=\frac{5\sqrt5}{8\varphi^3\log\varphi}\zeta(3)L(3,\chi_5)$ | **proved** (this section) and **formalised in Lean unconditionally** in `results/lean/kk_fibre_complete/` (`Completion.lean`: `FibreGlue.fibreIdentity_final`, `FibreGlue.amplitude_phi_Phi_final`, `FibreGlue.amplitude_summary_final`; clean build `bash build.sh`; axioms clean). The Lean development proves Steps 1–5 via the $\mathbb Z/5$ root-count route (`rho` values + multiplicativity, no ideal theory); the numerical constants $0.404104$/$0.808209$ remain existential `C₀`/`C` |
| $a_\eta=0.7044788044263496$ | proved to $10^{-20}$ (series and closed form agree) |

**Revision.** An earlier draft of `phi_rapidity.lean` reproved Binet's formula,
$\varphi^2=\varphi+1$ and the gap identity from scratch --- all of which Mathlib
has --- and the accompanying note described it as a "first formalisation". That
description is withdrawn: this file is a machine-checked derivation *on top of*
Mathlib's Fibonacci library, and its content is the ten statements listed in
Section 1, not the arithmetic of $\varphi$.

## 6. Bottom line

Both halves of the golden-ratio envelope are now exact. The **density** is
$1/(2\log\varphi)$ per sign of $n_0$, with the spacing $\eta_{m+1}-\eta_m\to2\log\varphi$
machine-checked in Lean (`eta_spacing`), together with the sharp bound
$\lvert q_{2m}-2\varphi/\sqrt5\rvert\le\varphi^{-4m}$ (`qFib_bound`). The
**amplitude** is

$$a_\eta(\varphi)=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)
=0.7044788044263496475\ldots,$$

proved by an exact renormalisation along the orbits of $M=A^2$ and the class
number of $\mathbb Q(\sqrt5)$ — no equidistribution input, no unproved hypothesis.
The earlier claim that the upper bound required Weyl's theorem was wrong; the
quadratic irrationality of $\varphi$ is what makes the amplitude computable, and
for a general badly approximable $r$ the corresponding limit is still open.


## 7. Lean status (19 December 2026)

The amplitude theorem of §4 is now proved **unconditionally** in Lean 4, in
`results/lean/kk_fibre_complete/` (`Completion.lean`, clean build
`bash build.sh`, axioms `[propext, choice, Quot.sound]`):

* the fibre identity (12.6), $\#\{d\in\mathcal D: N(d)=N\}=\sum_{e\mid N}\chi_5(e)$,
  is `FibreGlue.fibreIdentity_final` (integer form `fibreIdentity_int_final`),
  proved via $\rho(u)=\#\{v\bmod u: v^2-v-1=0\}$, the prime values
  $\rho(p)=1+\chi_5(p)$ ($p\ne2,5$), Hensel stability $\rho(p^a)=\rho(p)$
  ($p\ne5$), $\rho(2^a)=0$, $\rho(5)=1$, $\rho(5^a)=0$ ($a\ge2$), and
  multiplicativity (`squareDivSum_eq_fibreCount_final`);
* combining (12.6) with Step 1 (ray $\zeta$), Step 4 (`Step4_closed`:
  $|\Phi(T)-\frac{T}{2\log\varphi}\Sigma_*|\le C_0$) and Step 5 gives
  `FibreGlue.amplitude_phi_Phi_final : Tendsto (fun T => 2 * (Phi T / T)) atTop (𝓝 aEtaPhi)`
  with `aEtaPhi` $=\frac{5\sqrt5}{8\varphi^3\log\varphi}\zeta(3)L(3,\chi_5)$,
  and `FibreGlue.amplitude_summary_final` (orbit sum, Step-4 bound, limit,
  and $S(k)=\zeta(6)+a_\eta\operatorname{artanh}(\varphi/k)+O(1)$).

The general real-quadratic Theorem 5 ($a_\eta(r)=2W_r/\log\varepsilon$) is in
`results/lean/GeneralConeSum.lean`.
