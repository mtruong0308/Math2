# The prime tower and the classical Riemann hypothesis

Summing the KK tower over primes ([kk-primes.md](kk-primes.md)) produced one
arithmetic object, the prime zeta function

$$P(s)=\sum_p p^{-s},$$

and the question of whether the tower has a value is the question of where $P$
can be continued. That places the problem right next to the Riemann hypothesis,
and this note says exactly where — including where the two part company.

Numbers: [kk_rh.py](kk_rh.py); `python3 results/kk_rh.py`.

## 1. The analytic structure of $P$ is $\zeta$'s, rescaled

Two exact representations, both valid for $\Re s>1$:

$$P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks),
\qquad
\log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k}. \tag{1}$$

The first is Möbius inversion, the second is the Witt/primon identity (the
one-particle sector generating the gas). Expanding the first gives the singular
set of $P$:

$$s=\frac1k\ \ (\text{pole of }\zeta(ks)),\qquad
s=\frac{\rho}{k}\ \ (\text{zero }\rho\text{ of }\zeta). \tag{2}$$

Their real parts: $1,1/2,1/3,\dots$ and $\Re\rho/k$. Two consequences matter.

**(i) Above the strip, $P$ is $\log\zeta$ plus something analytic.** For $k\ge2$
and $\Re s>1/2$ we have $\Re(ks)>1$, so $\zeta(ks)$ is analytic and *zero-free*.
Hence on $\{1/2<\Re s<1\}$,

$$P(s)=\log\zeta(s)+\big(\text{analytic}\big). \tag{3}$$

**(ii) Therefore RH is the statement that $P$ lives on that strip.**

> **Proposition.** The following are equivalent:
> (a) the Riemann hypothesis;
> (b) $P$ extends analytically to $\{1/2<\Re s<1\}$;
> (c) $P$ has no singularity with real part in $(1/2,1)$.

*Proof.* By (3), any singularity of $P$ in the strip is a singularity of
$\log\zeta(s)$ there, i.e. a zero $\rho$ with $\Re\rho>1/2$. If RH holds there is
none, giving (a)$\Rightarrow$(b); if RH fails, that zero $\rho$ is a genuine log
singularity of $P$ by (2) with $k=1$, giving (b)$\Rightarrow$(a). $\square$

(The equivalence is folklore; the two-line proof is given rather than cited.)

The same argument at the edge of the strip gives the classical hierarchy:

| statement | equivalent statement about $P$ |
|---|---|
| prime number theorem | $P$ analytic on the line $\Re s=1$, apart from $s=1$ |
| **Riemann hypothesis** | $P$ analytic on the whole strip $1/2<\Re s<1$ |
| (unconditional) | $P$ has a natural boundary at $\Re s=0$ |

## 2. The numbers

**Two routes agree above the strip.** $P(s)$ from (1) versus the direct prime sum
(with the exact density tail $\int_N^\infty x^{-s}dx/\log x=E_1((s-1)\log N)$ over
the $3.0\times10^{6}$ primes below $5\times10^{7}$):

| $s$ | $P(s)$, Möbius | $P(s)$, primes | rel. diff |
|---|---|---|---|
| 2 | $0.452247420041065499$ | $0.45224742004114582$ | $8.0\times10^{-14}$ |
| 1.5 | $0.849562683621566446$ | $0.849562684365527893$ | $7.4\times10^{-10}$ |
| 1.2 | $1.51976831281827465$ | $1.5197685092879289$ | $1.3\times10^{-7}$ |

(the residual is the PNT error in the tail, growing as $s\downarrow1$.)

**In the strip the Möbius series converges geometrically** — terms decay like
$2^{-k\Re s}$ — and the values on the real axis are $\operatorname{Re}P(s)$: the analytic
continuation of $P$ itself is *not* real on $(1/2,1)$, since $\zeta(s)<0$ there and
the continued $\log\zeta(s)$ has imaginary part $\mp\pi$; the tables below list
$\operatorname{Re}P(s)$:

| $s$ | $P(s)$ | $\lvert$K=50 $-$ K=400$\rvert$ |
|---|---|---|
| 0.9 | $1.83883161544468797$ | $2.5\times10^{-16}$ |
| 0.75 | $0.614970529250015694$ | $4.9\times10^{-14}$ |
| 0.6 | $-0.429764214994195726$ | $1.0\times10^{-11}$ |
| $0.65+12i$ | $0.18716928825346846-0.505658688872553528i$ | — |

*Trap, recorded because it fired:* using the principal branch of $\log$ instead of
the continuous one adds a spurious $+i\pi$ to every real-$s$ value in the strip,
because $\zeta(s)<0$ for $0<s<1$. Three of the five tables in the first draft of
this script carried that $\pi$ before it was caught.

**The edges, checked.**

* As $s\to1^{+}$, $P(s)+\log(s-1)\to c$ with $c=-0.31571845\ldots$: measured
  $-0.314387$ at $s-1=10^{-3}$, $-0.315705$ at $10^{-5}$, $-0.3157183$ at $10^{-7}$.
* As $s\to1/2^{+}$ there is a **pole from $\zeta(2s)$**, coefficient $+\tfrac12$:
  $P(s)-\tfrac12\log(s-\tfrac12)\to0.3612637113513\ldots$ (measured $0.39916$, $0.361647$,
  $0.3612675$ at $s-\tfrac12=10^{-2},10^{-4},10^{-6}$; the limit is $c_{1/2}=0.36126371135133\ldots$, the $10^{-6}$ value samples the linear correction $D_{1/2}(s-\tfrac12)$ with $D_{1/2}=3.8303458\ldots$). The edge of the strip is
  itself singular.
* At the first zero $\rho_1=\tfrac12+14.134725141735i$, subtract the log
  singularity and it converges:
  $P(s)-\log(s-\rho_1)\to-0.5214343723596+0.2411959164256i$ (the value $-0.521414+0.241172i$ is the $\delta=10^{-4}$ evaluation), with $\Re P\to-\infty$ and slope
  exactly $1$ in $\log(\sigma-\tfrac12)$ ($-2.81,-5.12,-7.43,-9.73$ as
  $\sigma-\tfrac12=10^{-1},\dots,10^{-4}$).

## 3. The point: RH is on the *other* side of the wall

The physics needs $P$ at $s=-D/2$, i.e. $s=-3$ for six dimensions. That is
**below** the natural boundary at $\Re s=0$, and it is there that (1) fails
completely:

| $k$ | $\zeta(-3k)$ | term $\mu(k)/k\log\zeta(-3k)$ |
|---|---|---|
| 1 | $0.0083333333$ | $4.79$ |
| 2 | $\mathbf{0}$ | $\log 0=-\infty$ |
| 3 | $-0.0075757576$ | $1.63$ |
| 4, 6 | $\mathbf{0}$ | $-\infty$ |

Every even $k$ contributes $-\infty$ because $\zeta(-2n)=0$ identically; the odd
terms grow like $2(2\pi)^{-x}\Gamma(x)$. So there is nothing to continue.

**RH is about $\Re s>1/2$; the tower needs $\Re s<0$.** The two regions are
separated by the natural boundary, and the boundary is a theorem independent of
RH. So:

* RH does not make the prime KK tower finite — true or false, the tower has no
  value;
* the prime tower gives no handle on RH — the obstruction the physics meets
  (Pell-type near-nulls, the $1/\log$ divergence, the boundary at $\Re s=0$) is
  independent of the zero distribution.

The two walls are different walls, and it is worth naming them separately:
$\Re s=1/2$ is RH's wall, and nothing in the KK problem reaches it; $\Re s=0$ is
the tower's wall, and RH says nothing about it.

## 4. What RH *does* control, physically

Three places where it enters, none of them rescuing the tower.

**(a) The dimension of the dual.** The explicit formula pairs primes with zeros
([kk-modular.md](kk-modular.md)). Under RH the dual set is a *line* — one real
parameter, measure zero, the thinnest a dual description can be. Without RH it
would occupy a two-dimensional strip. In KK language: RH is exactly the statement
that the prime tower's dual is as lattice-like as a set of that size can be.

**(b) Positivity of the dual pairing.** Weil's criterion: RH is equivalent to the
inequality $W(f\star\tilde f)\ge0$ (with $\tilde f(x)=\overline{f(-x)}$; for even real $f$ this is $W(f*f)\ge0$) for every test function, where $W$ is the
explicit-formula functional. That is a statement that $W$ is a *positive
semidefinite inner product* — i.e. that the dual description is a genuine
spectrum. Physically: the primes $\leftrightarrow$ zeros pairing is a Hilbert
space with a Hamiltonian iff RH.

**(c) Error terms.** The truncation floor of the dual is set by the zero density
by Riemann–von Mangoldt; RH gives the optimal $O(x^{1/2+\varepsilon})$ remainder
in the prime counting, hence the best-case floor for the dual description of any
prime-restricted quantity.

## 5. The one honest link

The only *exact* repair of the prime tower found in this whole investigation was
second quantisation: allowing multiparticle states turns the prime set into the
full lattice, and the tower becomes $\zeta(s)$ itself
([kk-modular.md](kk-modular.md), §2). In that object, $\zeta(s)\ne0$ for
$\Re s>1$ **because of the Euler product** — because Boltzmann weights are
positive. RH is the assertion that this positivity extends as far towards the
critical line as the functional equation permits.

So the honest link is a reading, not a derivation: *in the only sector where the
prime restriction can be repaired, RH measures how far the repair's positivity
reaches.* No physics here implies RH, and nothing here would be evidence for it.

## 6. Verdict

| claim | status |
|---|---|
| RH $\Leftrightarrow$ $P$ analytic on $1/2<\Re s<1$ | proved here (§1), exact |
| PNT $\Leftrightarrow$ $P$ analytic on $\Re s=1$ apart from $s=1$ | classical, same argument |
| $P$ has a natural boundary at $\Re s=0$ | theorem, independent of RH |
| the prime KK tower needs $\Re s<0$ | from $s=-D/2$, $D\ge2$ |
| **RH makes the prime tower finite** | **false** — the obstruction is below the boundary |
| the prime tower could test RH | **false** — it never reaches the strip |
| RH $=$ the dual is a one-parameter set | restatement of RH (via the explicit formula) |
| Weil positivity $=$ the dual is a genuine spectrum | restatement of RH (Weil's criterion) |
