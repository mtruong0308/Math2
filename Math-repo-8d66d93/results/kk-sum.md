# Summing the extra compactified directions

Kaluza–Klein momenta on the compact spatial circles and the Matsubara tower on
the Euclidean time circle are **the same sum**. Summed exactly, they collapse
into a single sum over the *winding* lattice (the T-dual form), and that sum has
a closed form in Bessel functions. This note derives it, evaluates the cases
that matter, and states exactly which step is an identity and which is a
limit.

The accompanying script [`verify_kk_sum.py`](verify_kk_sum.py) checks every
displayed number. Running

    python3 results/verify_kk_sum.py

prints the checks.

---

## 1. The sum being performed

Euclidean space $M = \mathbb{R}^p \times T^n$, where $T^n = \mathbb{R}^n/\Lambda$
is a product of $n$ circles of circumferences $L_1,\dots,L_n$, so that
$\Lambda = \bigoplus_a L_a\mathbb{Z}\,e_a$ and $V_n = \prod_a L_a$.
One of the circles may be Euclidean time, $L_0 = \beta = 1/T$; the others are
compact spatial directions. $D = p+n$.

A free real scalar of mass $m$ has on-shell frequencies

$$\omega_k(k_\parallel)^2 \;=\; k_\parallel^2 + \sum_{a=1}^{n}\Big(\frac{2\pi k_a}{L_a}\Big)^2 + m^2,
\qquad k_\parallel \in \mathbb{R}^p,\; k \in \mathbb{Z}^n .$$

The one-loop effective action (the vacuum energy, or the free energy times
$\beta$) is

$$\Gamma \;=\; \tfrac12 \operatorname{Tr}\log\big(-\Delta + m^2\big)
\;=\; -\frac12\int_0^\infty \frac{ds}{s}\;
\operatorname{Tr} e^{-s(-\Delta+m^2)} ,$$

and the sum over the compact directions is exactly the trace over $T^n$:

$$\Gamma = -\frac12 \int_0^\infty \frac{ds}{s}\, V_p (4\pi s)^{-p/2} e^{-m^2 s}
\underbrace{\sum_{k\in\mathbb{Z}^n} e^{-s\sum_a (2\pi k_a/L_a)^2}}_{\Theta_{T^n}(s)} . \tag{1}$$

**That trace is the whole of "the sum over the extra compactified dimensions".**
For $n=1$ with $L_0=\beta$ it is the Matsubara sum $\sum_{\ell\in\mathbb{Z}}
e^{-s(2\pi\ell/\beta)^2}$; for a spatial circle it is the KK tower. Nothing in
what follows distinguishes them.

## 2. Step one: Poisson summation on the torus (an identity)

**Claim.** For every $s>0$,

$$\boxed{\;\sum_{k\in\mathbb{Z}^n} e^{-s\sum_a (2\pi k_a/L_a)^2}
\;=\; \frac{V_n}{(4\pi s)^{n/2}} \sum_{w\in\mathbb{Z}^n}
e^{-\sum_a w_a^2 L_a^2/(4s)}\;} \tag{2}$$

**Proof.** Apply Poisson summation to the Schwartz function
$g(x) = e^{-s\sum_a(2\pi x_a/L_a)^2}$:

$$\sum_{k\in\mathbb{Z}^n} g(k) = \sum_{w\in\mathbb{Z}^n}\hat g(w),
\qquad \hat g(w) = \int_{\mathbb{R}^n} g(x) e^{-2\pi i\,w\cdot x}\,d^n x .$$

The integral factorises, and with $\int_{\mathbb{R}} e^{-ax^2-2\pi i y x}dx =
\sqrt{\pi/a}\; e^{-\pi^2 y^2/a}$ and $a = 4\pi^2 s/L_a^2$,

$$\hat g(w) = \prod_a \frac{L_a}{2\sqrt{\pi s}}\,
e^{-w_a^2 L_a^2/(4s)} .$$

Multiplying out gives (2). $\square$

Hypotheses actually used: $g$ is a Gaussian, hence Schwartz, so the Poisson
formula holds by the usual absolute-convergence argument (both $g$ and $\hat g$
are integrable and decaying). Equivalently and geometrically, (2) is the
statement $K_{T^n}(x,x;s) = \sum_{\lambda\in\Lambda} K_{\mathbb{R}^n}(x+\lambda,x;s)$
for the heat kernel, evaluated at coincident points and Fourier transformed —
this is Kneser's form of the same identity. No analytic continuation, no
regularisation and no zeta function appears in (2): it is an identity between
two convergent sums for each $s>0$, and the two sides swap usefulness at
$s \sim |L|^2/4$ (the first converges for small $s$, the second for large).

## 3. Step two: the proper-time integral (also an identity, per winding)

Insert (2) into (1). The $w=0$ term is the *non-compact* vacuum energy of the
same $D$-volume:

$$\Gamma_{w=0} = -\frac12 V_p V_n \int_0^\infty\frac{ds}{s}(4\pi s)^{-D/2}e^{-m^2s},
\qquad V_p V_n = \text{volume of } \mathbb{R}^p\times T^n .$$

The remaining terms are absolutely convergent at $s\to\infty$ (exponential) and
at $s\to 0$ (also exponential, $\sim e^{-|w\cdot L|^2/4s}$), so they may be
integrated one at a time. With $c = |w\cdot L|^2 = \sum_a w_a^2L_a^2$ and

$$\int_0^\infty s^{-1-D/2} e^{-m^2s - c/(4s)}\,ds
= 2\Big(\frac{2m}{\sqrt c}\Big)^{D/2} K_{D/2}\big(m\sqrt c\big), \tag{3}$$

one gets the **master formula**

$$\boxed{\;\Gamma \;=\; -\,V_p V_n\, \pi^{-D/2}
\sum_{w\in\mathbb{Z}^n\setminus\{0\}}
\Big(\frac{m}{2|w\cdot L|}\Big)^{D/2} K_{D/2}\big(m|w\cdot L|\big)\;} \tag{4}$$

and, using $K_\nu(z) \to 2^{\nu-1}\Gamma(\nu)z^{-\nu}$ as $z\to 0$, the
**massless** form

$$\boxed{\;\Gamma \;=\; -\,\tfrac12 V_p V_n\, \pi^{-D/2}\,
\Gamma\!\Big(\frac{D}{2}\Big)\sum_{w\neq 0}\frac{1}{|w\cdot L|^{D}}\;} \tag{5}$$

The sum in (5) is an Epstein zeta function of the compactification lattice
evaluated at $s = D$; for $n=1$ it is $\sum_{w\neq0}|wL|^{-D} = 2\zeta(D)L^{-D}$.

(3) is the identity
$2(m/\sqrt c)^{\nu}K_\nu(m\sqrt c) = \int_0^\infty t^{\nu-1}\exp(-m^2t/2 - c/2t)\,dt$
with $t = 2s$, $\nu=D/2$; it is an identity for $m>0$, $c>0$, and the script
checks it against direct numerical quadrature at four $(D,m,c)$.

**A check that (4) → (5) is right:** substituting $\nu=D/2$ in the small-$z$
limit gives

$$(m/2c)^{D/2}\,2^{D/2-1}\Gamma(D/2)(mc)^{-D/2} = \tfrac12\Gamma(D/2)c^{-D},$$

i.e. exactly (5). The script verifies both (3) and this limit numerically.

## 4. What is being summed, and what is subtracted

Only the $w=0$ term of (2) — the bulk — is UV divergent. Splitting
$\Gamma = \Gamma_{w=0} + \Gamma_{w\neq0}$:

* $\Gamma_{w=0}$ does not depend on any $L_a$ up to the overall volume; it is
  the vacuum energy of empty $\mathbb{R}^D$ and is removed by local
  counterterms (cosmological constant, and the $m^2$ counterterm).
* For $D$ odd the $w=0$ integral has only power divergences,
  $1/\varepsilon^{D/2},1/\varepsilon^{(D-2)/2},\dots$ and no logarithm, so with
  $m$ the renormalised mass the finite remainder is a polynomial in $m^2$ fixed
  by the counterterm choice — which is precisely what the $\sigma$-quadrature
  of section 7 computes. That is why the massive $D=3$ test there is
  unambiguous, with no free parameter.
* For $D$ even, $\Gamma_{w=0}$ contains $m^D\log(m^2\varepsilon)$, hence
  $m^D\log(m^2/\mu^2)$ after renormalisation: the coefficient of the log is
  universal, the scale $\mu$ under it is not. For $m=0$ that ambiguity vanishes,
  which is why massless Casimir energies and the Stefan–Boltzmann law are
  unambiguous. For $m\neq0$ and $D$ even, "$E_{\text{Casimir}}$" is
  convention-dependent, and (4) should be read as the finite, $L_a$-dependent
  piece after a stated subtraction.
* The permissible finite counterterm is a constant energy *density*,
  $\delta\Gamma = c\,m^D V_D = c\,m^D V_d\prod_a L_a$, and the product of radii
  makes it $L$-dependent: for one circle the energy shifts by $bL$, $b = c\,m^D
  V_d$. So $E(L)$ is determined only up to $bL$ — the classical $a+bL$ freedom,
  except that no $a$-term is available at all on a flat torus, since even the
  $m$-independent cosmological term is $\propto V_D$ and hence linear in $L$ once
  divided by the time extent. The force $-\partial E/\partial L$ is then ambiguous
  *by the constant $b$*, while $\partial_L^2E$ and the shape of $E(L)-bL$ are
  sharp. At $m=0$ the counterterm vanishes identically and nothing is lost.
  "The Casimir energy" is therefore a *convention* — set $c=0$, i.e. keep the
  $w\neq0$ term — not a consequence of locality.

The lattice sums in (4)/(5) converge absolutely for $p>0$ (i.e. $D>n$), so no
regularisation is needed in them at all; when $p=0$ the sum over $w$ diverges
and is the zeta-regularised mode sum in disguise.

## 5. The cases

### (i) One compact spatial circle, $D=2$: the compact boson

$(p,n)=(1,1)$, $m=0$, $L_1 = L$, time infinite. By (5) with
$\sum_{w\neq0}|wL|^{-2} = 2\zeta(2)/L^2$ and $\Gamma(1)=1$:

$$\Gamma = -\tfrac12\,T\,L\,\pi^{-1}\cdot\frac{2\zeta(2)}{L^2}
= -\frac{T\,\zeta(2)}{\pi L} ,\qquad
E = \frac{\Gamma}{T} = -\frac{\zeta(2)}{\pi L} = -\frac{\pi}{6L}. \tag{6}$$

This is $E = -\pi c/(6L)$ with $c=1$: the Casimir energy of one periodic
compact boson, the $c=1$ CFT result. Independently: the zero-point sum is
$E = \sum_{k\neq0}\tfrac12|2\pi k|/L = (2\pi/L)\sum_{k\ge1}k =
(2\pi/L)\zeta(-1) = -\pi/(6L)$, using $\zeta(-1)=-1/12$; the script reproduces
$\zeta(-1)$ and $\zeta(-3)$ from an exponential regulator
$\sum_n n^ke^{-\varepsilon n} = k!/\varepsilon^{k+1}+\zeta(-k)+O(\varepsilon^2)$
rather than from a zeta library, and separately by integrating the mode sum
with a hard cutoff and subtracting the pole $L/(2\pi\delta^2)$.

### (ii) One compact spatial circle, $D=4$

$(p,n)=(3,1)$, $m=0$, $\sum_{w\neq0}|wL|^{-4} = 2\zeta(4)/L^4$, $\Gamma(2)=1$:

$$\Gamma = -\tfrac12 V_3 L\,\pi^{-2}\,\frac{2\zeta(4)}{L^4}
= -V_3\,\frac{\pi^2}{90L^3}
\quad\Longrightarrow\quad
\frac{E}{A} = -\frac{\pi^2}{90L^3}. \tag{7}$$

Equivalently by dimensional regularisation of the two transverse momenta and
$\zeta(-3)=1/120$ in the KK tower — a different regulator, same answer
(checked to $10^{-22}$).

### (iii) One compact spatial circle *and* finite temperature, $D=4$

$(p,n)=(2,2)$: transverse $\mathbb{R}^2$, one spatial circle $L$, Euclidean
time $\beta$. Then $F = \Gamma/\beta$ and, with (5) and
$|w\cdot L|^2 = w_0^2\beta^2 + w_1^2L^2$,

$$\frac{F}{A} = -\frac{L}{2\pi^2}\sum_{(k_0,k_1)\neq(0,0)}
\frac{1}{\big(k_0^2\beta^2 + k_1^2L^2\big)^2} , \tag{8}$$

a two-dimensional lattice sum whose one index is the Matsubara tower and whose
other index is the KK tower. The script evaluates it two ways — a theta-function
(Ewald) split, and summing the Matsubara index first with the exact
Mittag-Leffler sum $\sum_{\ell}((\ell\beta)^2+M^2)^{-2}$ plus an exact tail —
and both agree with a third, completely independent route, the
$\sigma$-integral (1) done numerically, and with
"Casimir energy + Bose gas" at one parameter point.

Its limits:

* $\beta\to\infty$: only $k_0=0$ survives and (8) reduces to (7),
  $-{\pi^2}/(90L^3)$.
* $\beta\gg L$: the theory is effectively 2+1 dimensional,
  $$\frac{F}{A} \simeq -\frac{\pi^2}{90L^3} - \frac{\zeta(3)}{2\pi}\,T^3 ,$$
  the 3d free-boson free energy $\zeta(3)T^3/(2\pi)$ per unit area. (Obtained by
  replacing the dense $k_1$ sum by an integral: $\sum_{k_1}(k_0^2\beta^2+k_1^2L^2)^{-2}
  \simeq \pi/(2L|k_0\beta|^3)$.) The first correction beyond it is exponentially
  small; numerically it is
  $-\mathrm{e}^{-2\pi\beta/L}\big(\tfrac{1}{\pi\beta^3}+\tfrac{2}{\beta^2L}\big)$,
  which the script reproduces against (8) to better than $10^{-8}$ relative at
  three parameter points.
* $L\to\infty$ at fixed $T$: the KK sum becomes an integral and (8) becomes the
  4d Stefan–Boltzmann law $\frac{F}{A L} = -\frac{\pi^2}{90}T^4$, with the
  leading finite-size correction $-\zeta(3)T/(2\pi L^3)$ (from $F/A=-\pi^2T^4L/90-\zeta(3)T/(2\pi L^2)+\cdots$).
* At $L=\beta$ (i.e. $T = 1/L$) the two circles are interchangeable, and
  (8) gives the pure Epstein value
  $\frac{F}{A} = -\frac{2\zeta(2)\beta(2)}{\pi^2 L^3} = -\frac{\beta(2)}{3L^3}
  = -\frac{0.30532186472573967\ldots}{L^3}$
  ($\beta(2)$ Catalan; the simplification uses $\zeta(2)=\pi^2/6$) — *not*
  $-\pi^2/(90L^3)$: at $T=1/L$ the thermal population of the heavy KK modes is
  not negligible, so this is not the $T\to0$ answer.

**The thermal/spatial symmetry, precisely.** $\Gamma$ in (4)/(5) is a function
of the multiset $\{L_a\}$ only, so
$\Gamma(\beta,L) = \Gamma(L,\beta)$ **exactly**, for every $m$ — a single
Euclidean circle is a single Euclidean circle whether we call it space or
(inverse) temperature. Consequently

$$\beta\,F(\beta,L) \;=\; L\,F(L,\beta),$$

i.e. the *action* is symmetric, the *free energy* is not: what is symmetric is
$F$ times its own time extent. This is not T-duality ($L\to 1/L$), and it does
not survive interactions: it is a statement about the free one-loop determinant
on $T^2$ (and it fails for fermions, whose spatial and thermal circles carry
different periodicity).

## 6. The result in one line

Summing the extra compactified spatial and temporal dimensions means
evaluating $\Theta_{T^n}(s)$ in (1). By Poisson summation the KK/Matsubara sum
over momenta $2\pi k_a/L_a$ equals a winding sum over $w\in\mathbb{Z}^n$, and
the proper-time integral then gives (4)/(5): a single Epstein-type lattice sum
over the winding lattice, with $D$-dependent Bessel functions for $m\neq0$.
The mode-content of the extra dimensions appears nowhere except in
$|w\cdot L|^2 = \sum_a w_a^2L_a^2$ and the prefactor $V_n$.

Quick reference ($m=0$):

| $(p,n)$ | $D$ | $\Gamma$ | energy |
|:--------|:--|:--------------------|:---------------------|
| $(1,1)$ | 2 | $-T\pi/(6L)$ | $E = -\pi/(6L)$ |
| $(3,1)$ | 4 | $-V_3\pi^2/(90L^3)$ | $E/A = -\pi^2/(90L^3)$ |
| $(2,2)$ | 4 | $-(L/2\pi^2)\sum'(k_0^2\beta^2+k_1^2L^2)^{-2}$ | see (8) |
| $(2,2)$, equal circles $L$ | 4 | $-0.30532\ldots\,V_4/L^4$ | — |
| $(4,2)$, equal circles $L$ | 6 | $-\zeta(3)V_4/(8L^4)$ | — |

Numbers: $\zeta(3)/(8) = 0.150257\ldots$ and
$2\zeta(2)\beta(2)/\pi^2 = 0.30532\ldots$ with $\beta(2)$ Catalan.

---

## 7. What the script actually verifies

`python3 results/verify_kk_sum.py` runs at 30 significant digits (mpmath) and
takes about seven minutes. `FAILURES: none`, exit 0. Every line below is a
number that came out of that run.

| check | agreement |
|---|---|
| identity (2), 15 combinations of $n\le3$, $s\in\{0.05,0.6,3.7\}$, $L_a$ spanning $0.31$–$4.7$ | $\le 1.1\times10^{-28}$ |
| $\zeta(-1)=-\tfrac1{12}$, $\zeta(-3)=\tfrac1{120}$ from $\sum n^ke^{-\varepsilon n}-k!/\varepsilon^{k+1}$ (no zeta library) | $4\times10^{-10}$, $2\times10^{-10}$ |
| (3) at four $(D,m,|w\cdot L|)$; its $m\to0$ limit $2^D\Gamma(D/2)|w\cdot L|^{-D}$ | $3\times10^{-27}$; $1\times10^{-17}$ |
| (i) $E=-\pi/(6L)$ by (5), by the $\sigma$-quadrature, and by a cutoff mode sum with the pole removed | $2\times10^{-18}$; $3\times10^{-8}$ |
| (i) massive $(p,n)=(2,1)$ at $m=0.25,1,2.5,6$: Bessel lattice vs $\sigma$-quadrature | $<2\times10^{-30}$ |
| (ii) $E/A=-\pi^2/(90L^3)$ by (5), by $\sigma$-quadrature, by dim-reg $+\zeta(-3)$ | $2\times10^{-16}$; $1\times10^{-22}$ |
| the two-circle lattice sum: $\beta=L=1$ vs $4\zeta(2)\beta(2)$; theta-split vs Matsubara-first sum at three $(\beta,L)$ | $1.6\times10^{-30}$; $1\times10^{-24}$ |
| (iii) $F/A$ by (8), by $\sigma$-quadrature, and by $E_{\text{cas}}$ + Bose gas, at three $(\beta,L)$ | $\le 1\times10^{-30}$; $7\times10^{-30}$ |
| limits: $\beta\to\infty$ vs Casimir $+\zeta(3)T^3/2\pi$ ($\beta=8,50$); $\beta\gg L$ two-term ($\beta=25$); $L\gg\beta$ Sb $+$ winding correction ($L=16,32$) | $\le 5\times10^{-29}$; $5\times10^{-29}$; $\le 10^{-30}$ |
| $L\to\infty$ at $T=1$: $F/(AL)\to-\pi^2/90$ (rel. dev. $1.7\times10^{-3},2.2\times10^{-4},2.7\times10^{-5}$ at $L=10,20,40$ — falling like $L^{-3}$) | — |
| symmetry $\beta F(\beta,L)=LF(L,\beta)$ at two points | $1.9\times10^{-29}$ |
| $G_3(1,1)=4\zeta(3)\beta(3)=\pi^3\zeta(3)/8=4.65891361560384344016112$ | $7.9\times10^{-31}$ |
| (iv) $\Gamma/V_4=-\zeta(3)/(8L^4)$ by the master formula and by $\sigma$-quadrature | $2.5\times10^{-32}$ |

The $\sigma$-quadrature and the Bose-gas mode sum are shared by no code with
each other or with the lattice formulas: they are the independent legs. The
Bose-gas route also shows the physics split explicitly — $F/A =
E_{\text{Casimir}} + T\sum_n\int d^2k/(2\pi)^2\log(1-e^{-\beta\omega})$ — while
(8) gives the same number as a single exact lattice sum.

---

## 8. Independent confirmation

The numbers above were re-derived from three further, mutually disjoint
machineries in a parallel check: (i) the Matsubara sum over the time circle done
first in closed form, then an Ewald/Epstein split of the spatial tower;
(ii) a contour method — $\pi\cot\pi z$ kernels, the argument principle on the
circle spectrum, Euler–Maclaurin with explicit remainder bounds, no heat kernel
and no Poisson summation; (iii) a regularisation audit built on the image
propagator rather than on the proper-time integral. Agreement with the figures
in this note:

* the identity (2), for $n\le3$ and several $s$: $10^{-32}$ to $10^{-46}$;
* $F/A$ from (8) at $(\beta,L)=(1,1),(1.7,1),(3,1),(3,0.7),(10,1),(0.7,1)$:
  between $10^{-24}$ and $10^{-28}$, e.g. $-0.3053218647257396716848678385$ at
  $(1,1)$;
* $E=-\pi/(6L)$ and $E/A=-\pi^2/(90L^3)$, each by two further routes;
* both coefficients $-\pi^2/90$ and $-\zeta(3)/(2\pi)$, the Stefan–Boltzmann
  limit, and $\Gamma(\beta,L)=\Gamma(L,\beta)$ for $m\neq0$.

Two refinements from that check are incorporated above: the closed form
$F/A=-\beta(2)/(3L^3)$ at $\beta=L$ (§5(iii)), and the first exponentially small
correction in the $\beta\gg L$ regime (§5(iii)). One point was corrected in both
directions: the finite local counterterm is $\propto\prod_aL_a$, so the massive
Casimir energy on one circle is fixed only up to $bL$ and the force only up to a
constant — §4 now says so explicitly.
