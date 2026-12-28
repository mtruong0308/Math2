# Getting modularity back after summing over primes

The prime tower has no Poisson step, so no winding sum and no
$\Gamma(\beta,L)=\Gamma(L,\beta)$ (see [kk-primes.md](kk-primes.md)). This note
collects the ways to recover a modular-type property, what each restores, and
what each costs. Numbers from `kk_modular.py`.

**The key reframing.** Modularity of a theta series is not a property of the
mode set; by Mellin/Hecke it is *equivalent* to a functional equation of the
Dirichlet series. The full tower has both an Euler product and a functional
equation ($\zeta$). The prime tower, $\sum_p p^{-s}=P(s)$, has no Euler product
($\prod_p(1+p^{-s})=\zeta(s)/\zeta(2s)$ sums over squarefree integers, not over
primes) and no functional equation; what it has is the log-$\zeta$ representation
$\log\zeta(s)=\sum_{k\ge1}P(ks)/k$. So the question is always: which weight puts the
series back into the Selberg class, and what does that do to the tower?

## 1. Periodic masks: exact modularity at every finite sieve stage

The set of $n$ coprime to a primorial $P=\prod_{p\le y}p$ is a union of residue
classes, i.e. a finite union of shifted lattices, so Poisson applies exactly.
With $c_m(P)=\sum_{(r,P)=1}e^{2\pi imr/P}$ the Ramanujan sum,

$$\sum_{\substack{n\in\mathbb{Z}\\(n,P)=1}}f(n)=\frac{1}{P}\sum_{m\in\mathbb{Z}}
\hat f\!\left(\frac{m}{P}\right)c_m(P),\qquad
\sum_{\substack{n\ge1\\(n,P)=1}}f(n)=\frac{1}{2P}\sum_{m\in\mathbb{Z}}
\hat f\!\left(\frac{m}{P}\right)c_m(P)\quad(P>1,\ f\ \text{even}). \tag{1}$$

(The earlier printing had $1/(2P)$ against the full $\mathbb{Z}$-sum, which is off by 2: for $P>1$ the $1/(2P)$ form is the positive half-sum because $0$ is not a unit; for $P=1$ one needs $\frac12(\sum_m\hat f(m)-f(0))$.) Verified for $P=30,210$ and several $t$ with $f=e^{-tn^2}$ to relative
$2\times10^{-30}$ (direct sum over $n$ vs the dual). Two properties:

* the primes are *exactly* the units mod $P$ for $n<y^2$, so the tower is

  $$\sum_{p}f(p)=\sum_{\substack{n\ge1\\(n,P)=1}}f(n)-f(1)+\sum_{p\le y}f(p)-\sum_{\substack{n\ge y^2,\ n\ \text{composite}\\(n,P)=1}}f(n),$$

  an exact modular tower minus a correction whose support starts at $y^2$.
  Every finite sieve stage is therefore a modular tower.
* the price is visible in (1): for $f=e^{-tn^2}$ an absolute error $\varepsilon$
  needs $|m|\lesssim P\sqrt{t\log(1/\varepsilon)}/\pi$, so the effective width
  grows *linearly* in $P$ up to a $\sqrt{\log\varphi(P)}$ correction (at $t=3$,
  $\varepsilon=10^{-25}$: $M\approx126$ at $P=30$ and $878$ at $P=210$; the
  earlier figures $200$ and $2600$ were the script's input cutoffs). Modularity survives each
  stage but the modular transform becomes less and less local, and in the limit
  $P\to\infty$ the dual is no longer a lattice sum at all. That is a precise
  statement of what "the prime tower loses modularity" means: not that the
  identity fails at any stage, but that the dual needs unboundedly many modes.

## 2. Multiplicative weights: exact modularity, but for a different tower

Since $\sum_p f(p)=\sum_n \frac{\Lambda(n)}{\log n}f(n)$ and $1/\log$ is the one
non-multiplicative factor, the natural repairs are weights whose series do obey
a functional equation:

| weight | Dirichlet series | modular/functional equation |
|---|---|---|
| $\Lambda(n)$ | $-\zeta'/\zeta$ | inherited from $\zeta$ |
| $\chi(n)$, $\chi$ primitive mod $q$ | $L(s,\chi)$ | $\Lambda(s,\chi)=\frac{G(\chi)}{i^a\sqrt q}\Lambda(1-s,\bar\chi)$ |
| Hecke eigenvalues $a_n$ | $L(s,f)$ | $\Lambda(s,f)=\pm\Lambda(k-s,f)$ |

Checked for $\chi$ the quadratic character mod 5 (even, $a=0$):
$\Lambda(s,\chi)=(q/\pi)^{s/2}\Gamma(s/2)L(s,\chi)$ satisfies
$\Lambda(s,\chi)=\frac{G}{\sqrt q}\Lambda(1-s,\chi)$ with $G=\sqrt5$, i.e. with
no extra factor, to relative $10^{-31}$ at $s=0.3,\,1.4,\,2.7$.

**No-go.** A *completely* multiplicative weight with $a_p=1$ for every prime is
determined by its values on primes, hence $a_n=1$ for all $n$: the full lattice.
So "exactly modular" and "exactly the primes" are incompatible; every exactly
modular tower in this family is a genuinely different tower (a $\Lambda$-tower, a
character-twisted tower, a modular-form tower).

**The no-go read forwards: second quantisation.** Allowing products of primons —
a Fock space whose labels are multisets of primes, i.e. by unique factorisation
exactly the positive integers — gives

$$Z(b)=\prod_p\big(1-p^{-b}\big)^{-1}=\zeta(b),$$

so the multiparticle completion of the prime tower *is* the full lattice, and its
modularity is exact: $\xi(b)=\tfrac12b(b-1)\pi^{-b/2}\Gamma(b/2)\zeta(b)$ is
entire with $\xi(b)=\xi(1-b)$ (checked to zero relative difference at
$b=0.3,\,1.7$). The prime tower is the one-primon sector of that theory; the
Witt relation $\log\zeta(b)=\sum_k P(kb)/k$ is the statement that the
single-particle sector generates the whole gas. What this restores is a symmetry
in the temperature variable, $b\leftrightarrow1-b$, at a fixed radius — not
$\Gamma(\beta,L)=\Gamma(L,\beta)$, since there is no winding sum to reflect. The
price is a nonlinear (multiplicative) completion: no completion that stays in the
one-particle sector exists, by the no-go above.

## 3. The explicit formula: a dual that is not a lattice

Poisson pairs momentum $k\in\mathbb{Z}$ with winding $w\in\mathbb{Z}$. The
substitute pairing is **primes $\leftrightarrow$ zeros of $\zeta$**: the
Riemann–Weil explicit formula expresses $\sum_n\Lambda(n)g(\log n)$ through
$\sum_\rho\hat g(\rho)$ plus explicit archimedean and pole terms. Read as a
duality statement: the prime tower *does* have a dual description, but its dual
set is the zero set $\{\rho\}$ — not a lattice, with no radius, no winding
number, and no covolume.

What this restores: an exact spectral representation of any prime-restricted sum,
and hence an explanation of the $L$-dependence as an oscillation driven by the
zeros. What it cannot restore: T-duality $\Gamma(\beta,L)=\Gamma(L,\beta)$,
because that needs the two circles to enter through a common geometric lattice,
and the zeros carry no $L$.

Cost: truncation floors (the dual sum over $\rho$ is absolutely convergent for
$C_c^\infty$ or Schwartz test functions — see `kk-weil-explicit-formula.md` —
but the tail is not uniform: the truncation error is set by the first omitted
zeros; conditional convergence occurs only for sharp-cutoff test functions).

## 4. Restore it in the average

Each individual prime tower fails, but averages over a family of twists can be
modular, because the average reproduces a Petersson/Kuznetsov-type formula rather
than a functional equation of one series. This is the standard device in analytic
number theory: a property that fails pointwise may hold for the second moment.
What it restores: modularity of the averaged vacuum energy (e.g. averaged over
Dirichlet characters mod $q$). What it does not: modularity for any single tower,
so no single $L$-dependent answer.

## 5. What is impossible (worth stating so nobody chases it)

* **No radius restores T-duality.** T-duality needs the mode set invariant under
  $n\mapsto \lambda n$ for some $\lambda$ (or a map of lattices); the prime set is
  invariant under no scaling but $\lambda=1$. So no choice of $L'$ makes the
  prime tower at $L'$ equal the prime tower at $L$ — unlike the full tower, where
  $L'=4\pi^2/L$ does exactly that.
* **No exactly modular tower is the prime tower** (§2, complete multiplicativity).
* **No local counterterm is modular.** The divergence
  $\varepsilon^{-(1+p)}/\log(1/\varepsilon)$ is not a power of $\varepsilon$,
  whereas every local (hence modular-compatible) subtraction is a polynomial in
  $1/\varepsilon$ with $L$-polynomial coefficients. So one cannot buy modularity
  by a subtraction convention.

## 6. Summary

Every mechanism below is stated in the same normalisation, so it is worth fixing
once. Over the full lattice the tower sum is

$$\sum_{n\in\mathbb{Z}}\log\Big(A+\big(\tfrac{2\pi n}{L}\big)^2\Big)
=2\log\Big[2\sinh\tfrac{L\sqrt A}{2}\Big]+C,\qquad
\sum_{n\in\mathbb{Z}}\log\Big(A-\big(\tfrac{2\pi n}{L_0}\big)^2\Big)
=2\log\Big[2\sin\tfrac{L_0\sqrt A}{2}\Big]+C,$$

the factor $2$ being the $\pm n$ doubling; the $\tfrac12\sum_n\log$ combination —
what the one-loop effective action actually uses — carries no factor. An earlier
draft of the companion note [kk-lorentz.md](kk-lorentz.md) displayed the
undoubled form and was wrong; the correction was caught in an independent
derivation, and the doubled form is what the $\coth/\cot$ derivative identities
give:

$$\sum_{n\in\mathbb{Z}}\frac{1}{A+\big(\tfrac{2\pi n}{L}\big)^2}
=\frac{L}{2\sqrt A}\coth\frac{L\sqrt A}{2},\qquad
\sum_{n\in\mathbb{Z}}\frac{1}{A-\big(\tfrac{2\pi n}{L_0}\big)^2}
=\frac{L_0}{2\sqrt A}\cot\frac{L_0\sqrt A}{2}.$$

| mechanism | exact? | what is restored | cost |
|---|---|---|---|
| sieve masks $\bmod P$ | exact at each $P$ | Poisson duality, explicit Ramanujan dual (1) | dual width grows $\propto P$; no uniform limit |
| multiplicative weights ($\Lambda,\chi$, Hecke) | exact | functional equation, hence theta modularity | it is a different tower; complete multiplicativity forces the full lattice |
| second quantisation (Fock/Euler product) | exact | $\xi(b)=\xi(1-b)$ for the completed gas | the tower *is* the full lattice; symmetry acts on $b$, not on $L$ |
| explicit formula | exact but conditional | spectral dual: primes $\leftrightarrow$ zeros | no geometry, no T-duality, truncation floor |
| averaging over twists | for the average only | modularity of the mean | no statement about a single tower |
| changing $L$ | impossible | - | prime set not scale-invariant |
| tower-sum normalisation (used by all rows) | identity, for every $A>0$ | $2\log[2\sinh\frac{L\sqrt A}{2}]$ spatially, $2\log[2\sin\frac{L_0\sqrt A}{2}]$ in time | factor $2$ is the $\pm n$ doubling; an earlier draft dropped it |
