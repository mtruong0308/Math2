# Zeros of the Hurwitz zeta function: background, theorem, certificate

This note collects, in one place, the background needed to read the theorem, the theorem itself,
and the machine-checked certificate behind it. The theorem is a statement about how many zeros
$\zeta(s,a)$ has in a fixed window as $a$ runs from $\tfrac12$ to $1$; it is proved by a chain of
Rouché steps in ball arithmetic. Sections 1 and 2 are background (the function, its zeros, and the
test-function spaces that make the count interesting); sections 3 to 5 are the proposition and its
proof. The numerical exploration that came before the proof is in section 6.

## 1. The Hurwitz zeta function

### 1.1 Definition and continuation

For $0<a\le1$ and $\mathrm{Re}\,s>1$,

$$\zeta(s,a)=\sum_{n\ge0}\frac1{(n+a)^s},$$

and $\zeta(s,a)$ continues meromorphically to $\mathbb C$ with a single simple pole, at $s=1$,
residue $1$. The continuation is Hurwitz's formula: for $0<a\le1$ and $\mathrm{Re}\,w>1$,

$$\zeta(1-w,a)=\frac{\Gamma(w)}{(2\pi)^w}\Big[e^{-\pi iw/2}\,\mathrm{Li}_w(e^{2\pi ia})+e^{\pi iw/2}\,\mathrm{Li}_w(e^{-2\pi ia})\Big],
\qquad \mathrm{Li}_w(z)=\sum_{n\ge1}\frac{z^n}{n^w}.$$

Two identities are used throughout. Differentiating in $a$,

$$\frac{\partial}{\partial a}\zeta(s,a)=-s\,\zeta(s+1,a),\qquad\text{hence}\qquad
\zeta(s,a)-\zeta(s,a_0)=-s\int_{a_0}^{a}\zeta(s+1,x)\,dx,$$

an exact identity, not an approximation: it is what makes the perturbation of $\zeta(\cdot,a)$
$O(|a-a_0|)$ with the constant $|s|\sup_x|\zeta(s+1,x)|$.

### 1.2 The two anchors, and what lies between them

At the two ends of the motion:

$$\zeta(s,1)=\zeta(s),\qquad \zeta(s,\tfrac12)=(2^s-1)\,\zeta(s),$$

the second because $\zeta(s,\tfrac12)=2^s\sum_{n\ \mathrm{odd}}n^{-s}=2^s(1-2^{-s})\zeta(s)$. At
$a=\tfrac12$ the zero set is therefore the union of three explicit sets and one point:

$$\{\rho:\zeta(\rho)=0\}\ \cup\ \{-2,-4,-6,\dots\}\ \cup\ \Big\{\frac{2\pi ik}{\log2}:k\in\mathbb Z\setminus\{0\}\Big\}\ \cup\ \{0\},$$

while at $a=1$ it is the zero set of $\zeta$ alone. The middle set — the "ladder" — is peculiar to
$a=\tfrac12$: those zeros sit on the imaginary axis, equally spaced, and they have no counterpart
at $a=1$. Between the two ends they move, collide with nothing in the window we study, and leave
it; that is the content of the theorem below.

Other values used: $\zeta(0,a)=\tfrac12-a$, and more generally
$\zeta(-n,a)=-B_{n+1}(a)/(n+1)$, so $\zeta(-2n,a)=-B_{2n+1}(a)/(2n+1)$ — the "trivial" zeros sit
near $-2n$, at the roots of the Bernoulli polynomial, and for $a=\tfrac12$ exactly at $-2n$
because $B_{2n+1}(\tfrac12)=0$.

### 1.3 How the zeros move, numerically

The motion was mapped in `hurwitz_zeros.md` (the animation and its data). The facts that matter
here, all numerical:

* the nontrivial zeros leave the critical line immediately: at $a=\tfrac12$ their velocities
  $\mathrm ds/\mathrm da$ have $\mathrm{Re}\ne0$, four of the six (in the upper half plane) to the
  right and two to the left, with $|\mathrm ds/\mathrm da|$ between $15.4$ and $36.2$;
* the trivial-zero branches move left at both ends ($\mathrm ds/\mathrm da\approx-5.47$ at $-2$ for
  $a=1$, $-3.65$ for $a=\tfrac12$, tending to $-4$ as $n\to\infty$), so each turns around and
  returns: they stay real and never reach $\mathrm{Re}\,s=1$;
* the ladder zeros move fast ($|\mathrm ds/\mathrm da|$ from $10.9$ to $21.8$), and $s=0$ moves
  with the exact velocity $-2/\log2$;
* zeros pass close to each other (minimum separation $0.1644$ at $a=0.5687$ in the strip we animate;
  $0.1006$ at $\mathrm{Im}\,s\approx194$ in the taller view), but none collides.

So the picture is: at $a=\tfrac12$ the window holds 27 zeros; at $a=1$ it holds 18; the nine extra
ones are the ladder zeros and $s=0$, and they must leave at some parameter values. The theorem
locates those values to intervals.

### 1.4 The window

$$W'=[-\tfrac{25}{2},\tfrac52]\times[-\tfrac{79}{2},\tfrac{79}{2}]=[-12.5,2.5]\times[-39.5,39.5].$$

It is the working window $[-12,3]\times[-40,40]$ shrunk by $\tfrac12$ on every side, and the
shrinking is not cosmetic: $\zeta(-12)=0$ lies exactly on $\mathrm{Re}\,s=-12$, so no zero count is
possible on a contour through that line. $W'$ contains, at $a=1$, the six conjugate pairs of
nontrivial zeros with $|\mathrm{Im}\,s|\le39.5$ and the six trivial zeros $-2,\dots,-12$; at
$a=\tfrac12$ it contains in addition the eight ladder zeros $|2\pi ik/\log2|\le36.26$ and $s=0$.

## 2. Test functions: why such a count is wanted

### 2.1 The explicit formula

For $h$ even and entire with $h(r)=\int\hat h(t)e^{irt}\,dt$ and $\hat h$ compactly supported,

$$\begin{aligned}
(\mathrm{STAR})\qquad \sum_\rho h(\gamma_\rho)={}&\frac1{2\pi}\int_{\mathbb R}h(r)\Big[\mathrm{Re}\,\psi\big(\tfrac14+\tfrac{ir}2\big)-\log\pi\Big]dr\\
&+h(\tfrac i2)+h(-\tfrac i2)-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\big[\hat h(\log n)+\hat h(-\log n)\big],
\end{aligned}$$

where $\gamma_\rho=(\rho-\tfrac12)/i$ runs over the nontrivial zeros. The only hypothesis used is
that $|h(x+iy)|\to0$ as $|x|\to\infty$ uniformly for $|y|\le\tfrac32$: exponential growth
$e^{2|\mathrm{Im}\,r|}$ in the strip — i.e. compactly supported $\hat h$ — is harmless, because the
contour argument is a symmetric rectangle, not a closing to the left. Equivalently, in the
completed variable, $\sum_\rho H(\rho)=\frac1{\pi i}\int_{(2)}\frac{\xi'}{\xi}(s)H(s)\,ds$ with
$H(s)=h\big((s-\tfrac12)/i\big)$.

### 2.2 The truncated Weil matrix

Bombieri's variational form of Weil's criterion: for an orthonormal family
$\{\varphi_k\}\subset L^2([-1,1])$ put $\hat g_k(s)=\int_{-1}^1\varphi_k(u)e^{su}du$ and

$$M_{kl}=\sum_\rho\hat g_k(\rho)\,\overline{\hat g_l(\rho)} .$$

If all zeros lie on the critical line each term is a rank-one positive matrix and $M\ge0$; each
conjugate pair of zeros off the line contributes a negative direction. The theorem of Bombieri's
form is that $k$ pairs moved off the line produce $2k$ negative eigenvalues once the truncation is
large enough — so the *number of zeros the window sees* is the quantity that has to be controlled.
Our count theorem is a statement of exactly that kind: it fixes how many zeros contribute to $M$
for $a$ in two intervals.

Writing $M$ from the right-hand side of $(\mathrm{STAR})$ instead of from the zeros is the
"arithmetic side"; with the entries below it agrees with the zero side to $1.5\times10^{-15}$
(see `hurwitz_zeros_weilmatrix.md`).

### 2.3 The basis, and the entries as entire functions

Take the sine basis on $[-1,1]$,

$$\varphi_k(u)=\sin\frac{k\pi(u+1)}2,\qquad \int_{-1}^1\varphi_k\varphi_l\,du=\delta_{kl},\qquad
\hat g_k(s)=\frac{2e^{-s}k\pi\big(1-(-1)^ke^{2s}\big)}{4s^2+k^2\pi^2}.$$

With $F_k=\varphi_ke^{u/2}$ the corresponding transforms are $\hat h_{kl}(t)=\int F_k(v+t)F_l(v)\,dv$,
supported in $[-2,2]$, so that only the primes $n\le e^2$ enter the prime sum. The entry

$$h_{kl}(r)=\hat g_k(\tfrac12+ir)\,\overline{\hat g_l(\tfrac12+ir)}$$

is, on the real axis, the boundary value of the **entire** function
$h_{kl}(z)=\hat g_k(\tfrac12+iz)\,\hat g_l(\tfrac12-iz)$. At the pole arguments the factors do not
recombine into moduli:

$$h_{kl}(\tfrac i2)=\hat g_k(0)\hat g_l(1),\qquad h_{kl}(-\tfrac i2)=\hat g_k(1)\hat g_l(0).$$

Reading $h$ off the real axis as a modulus squared is a documented trap of this computation: it
shifts each diagonal entry by exactly $(\hat g_k(0)-\hat g_k(1))^2$, which for the family
$\varphi=(1-u^2)^6$ is $5.3223\times10^{-4}$ — the discrepancy that once looked like a failure of
$(\mathrm{STAR})$ and is not one.

## 3. The proposition

Let $W'$ be the window of §1.4 and $Z(a)$ the number of zeros of $\zeta(s,a)$ in $W'$, counted with
multiplicity. Then

$$Z(a)=27\quad\text{for }\tfrac12\le a\le0.55503479,\qquad Z(a)=18\quad\text{for }0.9290625\le a\le1 .$$

Consequently $Z$ drops by $9$ somewhere in $0.55503479<a<0.9290625$: nine zeros, counted with
multiplicity, leave $W'$ as $a$ crosses that interval. (Which nine, and how, is not proved here;
the numerical evidence is in §6.)

## 4. The certificate

### 4.1 Base counts: $Z(1)=18$ and $Z(\tfrac12)=27$

By the Euler product $\zeta$ has no zeros in $\mathrm{Re}\,s>1$, and by the theorem of Hadamard and
de la Vallée Poussin none on $\mathrm{Re}\,s=1$. The functional equation
$\zeta(s)=2^s\pi^{s-1}\sin(\pi s/2)\Gamma(1-s)\zeta(1-s)$ then shows that the zeros with
$\mathrm{Re}\,s<0$ are exactly $-2,-4,\dots$. So the zeros in $W'$ are the six trivial ones
$-2,\dots,-12$ plus the nontrivial ones with $|\mathrm{Im}\,s|\le39.5$.

Their number is the Riemann–von Mangoldt formula: for $T$ not an ordinate,

$$N(T)=1+\frac{\theta(T)}{\pi}+S(T),\qquad \theta(T)=\mathrm{Im}\log\Gamma(\tfrac14+\tfrac{Ti}2)-\frac T2\log\pi,\qquad S(T)=\frac1\pi\arg\zeta(\tfrac12+iT).$$

At $T=39.5$, in ball arithmetic, with $\zeta(\tfrac12+39.5i)$ enclosed in a ball away from $0$:

$$\frac{\theta(39.5)}{\pi}=5.1460187094248591915166422142585818272332098428\ldots,$$

$$\arg\zeta\big(\tfrac12+39.5i\big)=-0.4587313048158003391360265175534985441631269065\ldots,$$

hence $S(39.5)=-0.1460187094248591915166422142585818272332098428\ldots$ and

$$N(39.5)=6.0000000000000000000000000000000000000000000000\pm5\times10^{-47}.$$

$N$ is an integer, so $N(39.5)=6$: twelve nontrivial zeros in the window, all with $0<\mathrm{Re}\,s<1$.
Thus $Z(1)=12+6=18$.

At $a=\tfrac12$ the exact factorization $\zeta(s,\tfrac12)=(2^s-1)\zeta(s)$ adds the zeros of
$2^s-1$, i.e. $s=2\pi ik/\log2$ ($k\ne0$) and $s=0$: eight with $|s|\le36.26$ plus $s=0$. That the
two zero sets are disjoint is checked rather than assumed — at those nine points

$$|\zeta(\pm2\pi i/\log2)|=1.6228\ldots,\qquad|\zeta(\pm4\pi i/\log2)|=3.1212\ldots,$$

$$|\zeta(\pm6\pi i/\log2)|=4.0817\ldots,\qquad|\zeta(\pm8\pi i/\log2)|=4.0553\ldots,\qquad|\zeta(0)|=\tfrac12,$$

each certified by a ball enclosure not containing $0$. Hence $Z(\tfrac12)=18+9=27$.

### 4.2 The Rouché ladder

For each step $a_0\to a_1$ of the two ladders

$$a_0=\tfrac12:\quad0.5\to0.51\to0.5175\to0.52875\to0.5371875$$
$$\qquad\qquad\to0.54984375\to0.554589844\to0.55503479,$$
$$a_0=1:\quad1.0\to0.98\to0.96\to0.94\to0.93\to0.9290625,$$

$\zeta(\cdot,a)$ and $\zeta(\cdot,a_0)$ are meromorphic in $W'$ with the single simple pole $s=1$
and no other. Rouché in meromorphic form, applied to the whole *cell* $\partial W'\times[a_0,a_1]$:
if

$$(\mathrm R)\qquad|\zeta(s,a)-\zeta(s,a_0)|<|\zeta(s,a_0)|\qquad\text{for every }s\in\partial W'\
\text{ and every }a\in[a_0,a_1],$$

then $Z(a)=Z(a_0)$ for every $a$ in that interval. (A certification at the ladder points alone would
give $Z$ only at those twelve values; it is the cell form that makes the conclusion a statement
about intervals.)

To certify $(\mathrm R)$ the boundary is covered by closed discs and the $a$-interval by
subintervals; on each cell $D\times[\alpha,\beta]$ the ball enclosure of $\zeta$ over the cell gives

$$\sup_{D\times[\alpha,\beta]}\frac{|\zeta(s,a)-\zeta(s,a_0)|}{|\zeta(s,a_0)|}\le
\frac{\max|\zeta(\cdot,a)-\zeta(\cdot,a_0)|}{\min|\zeta(\cdot,a_0)|},$$

and the cells are refined adaptively — first along the boundary, then in $a$ — until the bound is
$<0.95$ on every cell. The result:

| step | rigorous sup bound | cells | $\min_{\partial W'}|\zeta(\cdot,a_0)|$ |
|---|---|---|---|
| $0.5\to0.51$ | $<0.94998$ | 65040 | $\ge1.10\times10^{-2}$ |
| $0.51\to0.5175$ | $<0.94998$ | 55156 | $\ge4.00\times10^{-3}$ |
| $0.5175\to0.5288$ | $<0.94995$ | 77092 | $\ge1.31\times10^{-3}$ |
| $0.5288\to0.5372$ | $<0.94986$ | 62448 | $\ge3.68\times10^{-3}$ |
| $0.5372\to0.5498$ | $<0.94999$ | 140212 | $\ge5.53\times10^{-3}$ |
| $0.5498\to0.5546$ | $<0.94993$ | 45056 | $\ge2.22\times10^{-3}$ |
| $0.5546\to0.5550$ | $<0.94941$ | 20948 | $\ge3.38\times10^{-3}$ |
| $1.0\to0.98$ | $<0.94989$ | 20648 | $\ge1.10\times10^{-2}$ |
| $0.98\to0.96$ | $<0.94998$ | 20844 | $\ge1.51\times10^{-2}$ |
| $0.96\to0.94$ | $<0.94882$ | 21084 | $\ge1.92\times10^{-2}$ |
| $0.94\to0.93$ | $<0.94912$ | 21700 | $\ge2.10\times10^{-2}$ |
| $0.93\to0.9291$ | $<0.94921$ | 22572 | $\ge6.66\times10^{-3}$ |

The last column also shows that $\zeta(\cdot,a_0)$ has no zeros on $\partial W'$, as Rouché
requires; and if $(\mathrm R)$ holds, $\zeta(\cdot,a)$ cannot vanish there either, since that would
make the left side equal to $|\zeta(s,a_0)|$.

**The ladder has been certified twice.** The table above is one covering (discs on the boundary,
subintervals in $a$, refined in both). A second, independent one — contributed by member m2 of the
Ultramath run `smxi4ldt9` — carries $a$ as a real ball over the closed interval $[a_j,a_{j+1}]$ and
covers the boundary with its own disc scheme, and it certifies the same twelve product-set
inequalities with bounds $0.948945\ldots0.949999$, all $<0.95$, on $15\,730$–$26\,094$ cells per
step (script `.ultramath/smxi4ldt9/m2/rouche2.py`, 37 s). The two agree on every interval; the
second is the more economical covering, the first the more conservative.

Two practical points about the covering. Discs must be sized by $m(a_0)/|\zeta'(\cdot,a_0)|$ where
$m=\min_{\partial W'}|\zeta|$ is attained, not by $m$ alone: $|\zeta'|$ varies by a factor $60$ along
the contour, and at $a_0=0.93$ the boundary passes within $0.023$ of a zero of $\zeta(\cdot,0.93)$,
at $(0.5843,\pm39.52)$ — just outside the window — so $|\zeta|$ dips to $0.036$ there and the
covering has to be fine precisely in that corner. And the $a$-interval needs its own refinement:
with a half-width of $0.005$ the cell bound fails near $\mathrm{Re}\,s=-1.5$, where
$|\partial_a\zeta|=|s||\zeta(s+1,\cdot)|$ is comparable to $|\zeta|$ itself; refining in $a$ until
the bound passes is what makes the cell version work.

The enclosures themselves: for $\mathrm{Re}\,s\ge-1.5$ by Euler–Maclaurin with the explicit remainder

$$|R_K|\le\frac{2\zeta(2K+1)}{(2\pi)^{2K+1}}\,|(s)_{2K+1}|\,\frac{(N+a)^{-\sigma-2K-1}}{\sigma+2K+1},
\qquad N=40,\quad K=30,\quad\sigma=\min_D\mathrm{Re}\,s,$$

and for $\mathrm{Re}\,s<-1.5$ by Hurwitz's formula of §1.1, whose polylogarithms are summed with the
tail bound $N^{1-\mathrm{Re}\,w}/(\mathrm{Re}\,w-1)$. The second regime is not optional: on the left
edge of $W'$ the Euler–Maclaurin terms are $\sim10^{20}$ while $\zeta\sim10^{10}$, and no disc of
usable radius survives that cancellation.

### 4.3 Chaining

Each step gives $Z(a)=Z(a_0)$ for every $a\in[a_0,a_1]$; composing along the two ladders and using
the base counts of §4.1 gives $Z(a)=27$ on the whole interval $[\tfrac12,0.55503479]$ and
$Z(a)=18$ on $[0.9290625,1]$. $\square$

## 5. What is assumed

1. Meromorphic Rouché.
2. $\zeta$ has no zeros in $\mathrm{Re}\,s\ge1$ (Euler product for $>1$, Hadamard–de la Vallée
   Poussin on the line).
3. The functional equation of $\zeta$ and Euler's formula $\zeta(-2n)=0$.
4. The Riemann–von Mangoldt formula for $N(T)$.
5. That Arb's ball arithmetic is correct (Johansson's library; used, not verified, here).

Nothing else: no sampling without control, no unproved zero count, no hypothesis about RH. Item 2 is
used only to exclude zeros on $\mathrm{Re}\,s=0,1$ and to identify the negative zeros; it is not
proved here.

## 6. Remark: the numerical version, and what it added

The certificate was first computed on a grid of $\partial W'$ (spacing 0.05, 3761 points, local
search, 30-digit floats) — that is the gap this note closes. It did establish two things worth
keeping, which the rigorous version does not reproduce (it needs only the two end intervals):

* the argument-principle counts $Z=27,27,25,24,22,22,20,20,20,18,18$ at $a=0.50,0.55,\dots,1.00$
  (winding number $+1$; largest phase step $0.50$ rad; $\min_{\partial W'}|\zeta|$ between $0.009$
  and $0.057$), which place the change $27\to25$ in $(0.55503479,0.55625]$ and $20\to18$ in
  $(0.925,0.9290625]$ — the count is not monotone: it drops by $2,1,2,2,2$;
* per-zero enclosures at $a=0.99$ and $a=0.51$: $r_{\rm cert}$ from $0.0400$ to $0.2218$ at $a=0.99$
  (all 18 zeros) and from $0.0290$ to $0.4844$ at $a=0.51$ (25 of the 27 — for
  $\rho=\tfrac12+37.5862i$ the Rouché test fails on every circle up to the cap, sup $\approx1.04$,
  so it is not enclosed; the value $0.7091751$ once tabulated there is the cap, not a passing
  radius).

Those remain numerical statements; only the proposition of §3 is proved.

## 7. Conclusion

The theorem of §3 is proved: with $W'$ as above and $Z(a)$ the number of zeros of $\zeta(s,a)$ in
it, counted with multiplicity,

$$Z(a)=27\ \text{ for }\ \tfrac12\le a\le0.55503479,\qquad Z(a)=18\ \text{ for }\ 0.9290625\le a\le1 .$$

The certificate behind it is small enough to audit. The base counts come from one rigorous
evaluation of the Riemann–von Mangoldt formula at $T=39.5$ ($N=6$, the interval having width
$5\times10^{-47}$) together with the exact factorization at $a=\tfrac12$ and the nine certified
non-vanishing values; the interval statements come from twelve Rouché steps, each certified on the
product set $\partial W'\times[a_j,a_{j+1}]$ — 20 948 to 140 212 cells per step, a rigorous ratio
bound below $0.94999$ on every cell, and $\min_{\partial W'}|\zeta(\cdot,a_0)|\ge1.31\times10^{-3}$
on the base side. The inputs are the five classical items of §5; nothing else is assumed, and no
sampling without control enters anywhere.

The interval statement has been certified twice, by independent implementations with different
coverings: the ladder tabulated in §4.2 ($20\,948$ to $140\,212$ cells per step, bound
$\le0.94999$) and a second one, contributed by member m2 of the Ultramath run `smxi4ldt9`
($15\,730$ to $26\,094$ cells per step, bounds $0.948945\ldots0.949999$). The two agree on every
interval, and each is reproducible from its own script; the second is the more economical
covering, the first the more conservative.

What the theorem does not say. It does not locate the individual changes of $Z$. The numerical part
(§6) brackets the first change in $(0.55503479,0.55625]$ and the last in $(0.925,0.9290625]$, and
shows that the count is not monotone — it drops $27\to25\to24\to22\to20\to18$, by $2,1,2,2,2$ — but
those brackets are numerical, and the three middle changes are known only to a grid interval of
$0.05$. Nor does it say where the nine zeros go once they have left, or how they leave. And it says
nothing about the Riemann hypothesis: it is a statement about a finite window. The only tie to the
arithmetic side of the project is that this count is how many zeros the truncated Weil matrix of
§2.2 sees while $a$ remains in the two intervals — which is why the count had to be settled before
the matrix could be used as a test.

## 8. Formalisation in Lean

`hurwitz_zeros_stability.lean` is a Lean 4 + Mathlib file, 1743 lines, one file, that compiles with
`lean results/hurwitz_zeros_stability.lean` in about 25 s. It contains no `sorry`, no `admit` and no
`axiom`; `#print axioms` on all 29 main theorems gives exactly `[propext, Classical.choice,
Quot.sound]`.

*What is machine-checked.* (i) The reflection identity `ζ(s,1/2) = (2^s − 1)ζ(s)` for **all**
`s ≠ 1`, by the identity theorem on `ℂ \ {1}` from the residue-one anchor on `re s > 1`, plus the
statement at the pole: both sides have residue `1`, and `(s−1)ζ(s,1/2) = (s−1)(2^s−1)ζ(s)` holds for
every `s` including `s = 1`. (ii) The zero set at `a = 1/2`:
`ζ(s,1/2) = 0 ↔ ζ(s) = 0 ∨ 2^s = 1`, and the ladder `2^s = 1 ↔ ∃ k : ℤ, s = 2πik/log 2`,
unconditionally; in the window this gives `(ζ(s,1/2)=0 ∧ s ∈ W') ↔ (ζ(s)=0 ∧ s ∈ W') ∨ (∃ k,
|k| ≤ 4, s = 2πik/log 2)`, and the nine points are placed and counted. (iii) The trivial zeros:
`ζ(−2n) = 0` for `n ≥ 1`, `ζ(0) = −1/2`, and the six points `−2,…,−12` in the window. (iv) The
reduction: with `RouchePreserves Z u v := ∀ x ∈ Icc u v, Z x = Z u` and the two ladders as exact
rationals (`up = 1/2, 51/100, 207/400, 423/800, 8595/16000, 54984375/10^8, 554589844/10^9,
55503479/10^8`, `down = 1, 98/100, 96/100, 94/100, 93/100, 2973/3200`), the theorem

```lean
theorem hurwitzZeta_zero_count (Z : ℝ → ℕ)
    (hcellUp : ∀ j : Fin 7, RouchePreserves Z (up j) (up (j + 1)))
    (hbaseHalf : Z (1 / 2) = 27)
    (hcellDown : ∀ j : Fin 5, RouchePreserves Z (down (j + 1)) (down j))
    (hbaseOne : Z 1 = 18) :
    (∀ x ∈ Icc (1 / 2) (55503479 / 10 ^ 8), Z x = 27) ∧
      (∀ x ∈ Icc (2973 / 3200) 1, Z x = 18)
```

is proved, i.e. seven ascending cells plus five descending cells plus the two base counts give both
interval statements. (v) An audit: the hypotheses are consistent (the model `Z` that is 27 then 18
satisfies them, so the theorem is not vacuous), none is redundant (`Z ≡ 0` satisfies every cell and
fails the conclusion; the indicator of `{1/2}` scaled by 27 satisfies the base count and fails a
cell), the two intervals are disjoint, and the three independently written windows, the two
ladders, and the two conventions for a descending cell are proved to agree.

*What `Z` is, now.* Since the first draft, `Z` is no longer an abstract parameter. The file defines

```lean
noncomputable def ZetaA (a : ℝ) : ℂ → ℂ := fun s => hurwitzZeta (a : UnitAddCircle) s
noncomputable def Z (a : ℝ) : ℕ := ∑ᶠ z, (MeromorphicOn.divisor (ZetaA a) W z).toNat
```

and proves `Z` counts the zeros of $\zeta(\cdot,a)$ in $W$ with multiplicity (`Z_eq_sum_toNat`,
`Z_eq_sum_pos`), with `hurwitzZeta_zero_count_concrete` the theorem above specialised to it. Two
things had to be got right, and a naive definition fails both. First, `s = 1` lies in $W$ and
$\zeta(\cdot,a)$ has a simple pole there, so the plain divisor sum is *zeros minus poles* and equals
$Z(a)-1$; `Int.toNat` is what removes the pole, since a negative order contributes `0`. The order at the pole is not
merely negative but exactly `-1`: the local normal form is
$\zeta(s,a)=_{\text{a.e.}} (s-1)^{-1}G(s)$ with $G(1)=1$, the residue
(`meromorphicOrderAt_zetaA_one`), whence `divisor … 1 = -1` (`divisor_zetaA_one`) and its `toNat` is
`0` (`toNat_divisor_zetaA_one`). That choice of definition is not a convention, either: `results/hurwitz_zeros_concrete_count.lean` proves
`(zeroCount d : ℤ) = divSum d + poleMult d` for every finitely supported divisor `d` — the two differ
by the multiplicity of the poles and by nothing else — and exhibits two divisors with *equal* divisor
sums and different zero counts, so no constant offset can repair a definition built on `divSum`.
Instantiating the general identity at `ζ(·,a)` on `W` gives `(Z a : ℤ) = divSum (ζ(·,a)) W + 1`,
the `+1` being the simple pole at `s = 1`. Second,
Mathlib gives differentiability of `hurwitzZeta a` only off $s=1$
(`differentiableAt_hurwitzZeta`), and meromorphy *at* `1` has to be assembled from
`differentiableAt_hurwitzZeta_sub_one_div` — the pole there is $1/((s-1)\Gamma_{\mathbb R}(s))$ up to
an analytic function, and $1/\Gamma_{\mathbb R}$ is entire. That is `meromorphicAt_zetaA_one`, and it
is the step that makes the divisor exist at all.

*The cells are no longer assumed either.* The awkward thing about the twelve cells as originally
stated is that they assume the conclusion, "the count is constant here", when what the certificate of
§4 actually computes is an inequality on the contour. `results/hurwitz_zeros_rouche_bridge.lean`
closes that: `zetaA_rouchePreserves` derives `RouchePreserves Z u v` *for the concrete `Z`* from the
boundary inequality

$$\|\zeta(s,a)-\zeta(s,u)\|<\|\zeta(s,u)\|\qquad (a\in[u,v],\ s\in\partial W'),$$

together with continuity of $\oint_{\partial W'}\zeta'/\zeta$ in $a$ and the value relation
$(Z a:\mathbb Z)=\mathrm{divSum}\,\zeta(\cdot,a)\,(W')+c$, which is where the pole correction of the
previous paragraph enters. So the chain now runs

$$\text{contour inequality (numerics)}\;\Longrightarrow\;\text{Rouché}\;\Longrightarrow\;
\text{count constant}\;\Longrightarrow\;\text{the claimed values},$$

and the cells are consequences of a computable inequality rather than hypotheses of the form "the
count is constant". The one piece of glue in that chain, relating the count on the open rectangle to
the count on $W$, is `.ultramath/smxib9ou8/m1/PoleBridge.lean`.

*One numerical hypothesis, not two.* The two base counts are not independent:
`results/hurwitz_zeros_concrete_basecounts.lean` proves

$$Z(\tfrac12)=Z(1)+9,\qquad\text{hence}\qquad Z(\tfrac12)=27\iff Z(1)=18,$$

using $\zeta(s,\tfrac12)=(2^s-1)\zeta(s)$. The identity has to hold with multiplicities, and that is
the substance: $2^s-1$ has exactly the nine simple zeros $2\pi ik/\log 2$, $|k|\le4$, in $W$, and at
those points $\zeta$ has nonnegative order — it is analytic there, its only pole being $s=1$, which is
not a ladder point — so `Int.toNat` splits across the product. Note that this does *not* need the two
zero sets to be disjoint: they may meet, and the multiplicities still add.

So a complete formal proof now needs one numerical fact, the count of Riemann-zeta zeros in $W$,
rather than two.

*That fact, decomposed.* Two files in `results/` — `hurwitz_zeros_rvm_reduction.lean` and
`hurwitz_zeros_lower_bound.lean` — split it into separately attackable pieces with the arithmetic
between them proved. The cleanest route uses two halves of different strength:

$$\underbrace{6\ \text{explicit ordinate windows, a zero in each}}_{\text{Rouché discs}}\;+\;
\underbrace{N(39.5)\le 6}_{\text{a sharp upper bound}}\;\Longrightarrow\;N(39.5)=6 .$$

The exact Riemann–von Mangoldt identity is *not* needed for the upper bound — only an inequality — and
the lower bound is six explicit windows. Where the exact formula is used, the branch of $\log\Gamma$
has to be pinned, and that is not a formality: the certificate file in `results/` proves
`raw_branch_refutes_rvm`, that the principal branch makes the formula **false** at $T=39.5$
(the defect is $-12\pi$, so the right-hand side would be negative while $N\ge0$). Two
branch-free repairs are in `results/`: `hurwitz_zeros_theta.lean` defines $\theta$ by the integral
$\int_0^T(\operatorname{Im}((\Gamma'/\Gamma)(\tfrac14+\tfrac{it}{2})\tfrac i2)-\tfrac12\log\pi)\,dt$,
canonical because $\theta(0)=0$; `hurwitz_zeros_xi.lean` goes further and builds Riemann's $\xi$, real
on the critical line, so the count becomes a count of zeros of a real function of one real variable
with no $\log\Gamma$ and no argument at all.

The numerical inputs are true, verified to 60 digits by the certificate script in `results/`:
$$\theta(39.5)/\pi=5.146018709424859\ldots,\qquad
\arg\zeta(\tfrac12+39.5i)/\pi=-0.146018709424859\ldots,$$
whose sum is $5$ to 60 digits.
What is missing is proving those enclosures inside Lean, which needs rigorous evaluation of $\Gamma$ and
$\zeta$ — and, for the upper bound $N(39.5)\le6$, a sharp zero-counting estimate. That is where the
project stops.

*And that fact has a shape.* `results/hurwitz_zeros_zeta_one.lean` proves `Z 1` is the multiplicity
sum over the zero set: with `ord z = (meromorphicOrderAt ζ z).untop₀.toNat` and
`S = W ∩ {ζ = 0}`,

```lean
theorem Z_one_eq_sum_ord' : Z 1 = ∑ z ∈ finite_S.toFinset, ord z
```

which uses `IsCompact.inter_riemannZetaZeros_finite` for finiteness and checks separately that the
pole at `s = 1` contributes nothing. `Z 1 = 18` is therefore exactly the statement that the
multiplicities over `S` sum to 18, and the classical proof of that is

$$\underbrace{6}_{-2,\dots,-12}+\underbrace{2\cdot N(39.5)}_{\text{conjugate pairs}},\qquad N(39.5)=6,$$

where $N(T)$ counts the zeros with $0<\mathrm{Im}\le T$. Two of the three inputs are routine
formalisation (the six trivial zeros are simple; $\zeta$ is conjugation-equivariant, so nontrivial
zeros in $W$ pair up) and one is not: $N(39.5)=6$ is Riemann–von Mangoldt at the top of the window,
which needs Backlund's theorem and rigorous enclosures of $\zeta$ inside the proof assistant. That is
the single remaining gap, and it is a formalisation project rather than a lemma.

*`Z 1 = 18` now follows from Riemann–von Mangoldt alone.* `results/hurwitz_zeros_zeta18.lean`
(1862 lines, `lean` exit 0, no `sorry`, axiom-clean) is the assembly: it concatenates the four
verified developments and adds the transport between them, and ends with

```lean
theorem Zreal_eq_six : Zreal = 6
theorem Z_one_eq_18_of_rvm (hRvM : N 39.5 = 6) : Z 1 = 18
```

$N(39.5)=6$ — the number of zeros of $\zeta$ with $0<\mathrm{Im}\le39.5$, counted with
multiplicity — is the only numerical hypothesis left in the entire development. Everything else is
proved: the conjugation pairing, the six trivial zeros and their simplicity, the absence of other
real zeros, the emptiness of $\mathrm{Re}\ge1$, and the zero-free imaginary axis.

The assembly's difficulty was not mathematics but naming, and it is worth recording because it cost
real time: `HurwitzConcrete` has no `W` of its own — it opens `HurwitzZerosAudit` — and there are two
`meromorphicOn_riemannZeta_W` lemmas, one per window. Both windows are `rfl`-equal, which is worse
than being different: the mismatch typechecks in one place and fails in another depending on whether
the elaborator normalises. `results/hurwitz_zeros_namespace_map.md` records where every `W`,
`divisor` and `Z` lives, and the glue writes `HurwitzZerosAudit.W` explicitly rather than relying on
`open`.

*Earlier state of the reduction.* `results/hurwitz_zeros_conj_pairing.lean` assembles

```lean
theorem Z_one_eq_18_of_trivial
    (hsupp : ∀ z, z.im = 0 → (divisor riemannZeta W z).toNat ≠ 0 → z ∈ trivialZeros)
    (hone  : ∀ z ∈ trivialZeros, divisor riemannZeta W z = 1)
    (hRvM : N 39.5 = 6) : Z 1 = 18
```

with `trivialZeros = {-2,-4,-6,-8,-10,-12}`. Of its three hypotheses, `hRvM` is the numerical one
and the other two are now essentially available: `results/hurwitz_zeros_trivial_zeros.lean` proves
`riemannZeta_eq_zero_iff_of_re_nonpos` — every zero of ζ with `Re ≤ 0` is `-2k` for some `k ≥ 1` —
together with the simplicity of each `-2(k+1)` and `sum_toNat_divisor_trivialZeros_eq_six`, which is
`hone`; and the non-existence of zeros with `Re ≥ 1` (§8.1) covers the other end. The one remaining
gap inside `hsupp` is the interval `0 < z < 1` on the real axis, where `ζ(s) < 0`; that is a
self-contained classical computation and the last piece of the real-axis classification.

The boundary line `Re = 0` is covered too, and it is worth naming because it falls between the two
halves of the split: `results/hurwitz_zeros_imaginary_axis.lean` proves
`riemannZeta_ne_zero_of_re_eq_zero`, that `ζ` has no zeros on the imaginary axis except the origin
(where `ζ(0) = -1/2`), by the same functional-equation sign argument with `y = 1 - s` of real part 1.
The same file gives `riemannZeta_ladderPoint_ne_zero`, the ladder `2πik/log 2` being disjoint from
the zeros of ζ — which the base-count identity `Z(1/2) = Z 1 + 9` needs, since it adds multiplicities
across a product and would be wrong if the two zero sets met.

`results/hurwitz_zeros_trivial_mult.lean` reduces the real-axis classification to exactly one
hypothesis: `riemannZeta_ofReal_eq_zero_and_mem_window_iff_of_hyp`
`(h01 : ∀ t, 0 < t → t < 1 → ζ(t) ≠ 0) : (ζ(x) = 0 ∧ x ∈ W) ↔ x ∈ {-2,…,-12}`, with the `x ≤ 0` and
`x ≥ 1` cases proved outright. It also gives `trivialZeros_sum_toNat`, the six trivial zeros
contributing six.

**`h01` is now proved.** `results/hurwitz_zeros_real_sign.lean` (Riemann's theta/Mellin route)
establishes `riemannZeta_ofReal_ne_zero {t} (h0 : 0 < t) (h1 : t < 1) : ζ(t) ≠ 0` via the bound
$\|\Lambda_0(t)\|\le 8/\pi^2$ on the interval, where $\Lambda_0=\Lambda+1/s+1/(1-s)$ is Mathlib's
`completedRiemannZeta₀`. The argument is Riemann's: $\zeta(t)=0$ would force
$\Lambda_0(t)=1/(t(1-t))\ge 4$, while the theta-kernel estimate gives $0.81$ — the true supremum is
about $0.023$, so the proof carries a margin of $35$ over what it needs. `results/hurwitz_zeros_real_axis.lean`
then discharges the condition in the previous paragraph and states the real-axis classification
unconditionally: **every real zero of $\zeta$ in $W$ is one of $-2,-4,\dots,-12$**.

So the distance from a complete formal proof is now: one conjugation-pairing bookkeeping lemma and
Riemann–von Mangoldt.

The `h01` route is worth recording because the obvious one fails: Mathlib defines `riemannZeta`
through a Jacobi theta kernel, so there is no positive Dirichlet series anywhere near $(0,1)$ and the
alternating-series sign is unavailable. Two routes did work in outline — a paired eta series
$\sum_k[(2k+1)^{-s}-(2k+2)^{-s}]$, absolutely convergent on $\mathrm{Re}\,s>0$, and the theta/Mellin
estimate above, which is the one that landed.

The missing pieces are:

1. the **argument principle**. Mathlib has no `windingNumber`, no residue theorem, and no statement
   of the argument principle in `Analysis/Meromorphic/` or `Analysis/Complex/`; Jensen's formula
   `MeromorphicOn.circleAverage_log_norm` is a weighted average of the divisor, not a count. For the
   **circle** this is no longer a gap. `results/hurwitz_zeros_argp.lean` proves

   $$\oint_{\partial D(c,R)}\log\mathrm{Deriv}\,f=2\pi i\,\mathrm{divSum}\,f\,(D(c,R))$$

   for $f$ meromorphic on a neighbourhood of the closed disc and with $\mathrm{ord}=0$ on
   $\partial D(c,R)$ — which is exactly the hypothesis that the Rouché reduction below consumes. It
   is proved twice, independently, by different routes: once on an open ball with the finiteness of
   the orders as an explicit hypothesis (`results/hurwitz_zeros_argp.lean`), and once on the closed
   ball, where that finiteness and the degenerate case $f\equiv0$ are derived inside
   (`.ultramath/smxi873ch/m1/ArgumentPrinciple.lean`), the latter being the sharper statement. The
   proof is assemblage rather than new analysis: `MeromorphicOn.extract_zeros_poles` supplies the
   factorisation $f=_{\text{codisc}}\big(\prod^{\text{fin}}_u(\cdot-u)^{d(u)}\big)\cdot g$ with $g$
   analytic and nowhere zero, and the rest is the residue evaluation $\oint(\cdot-u)^{-m}=2\pi im$
   (the Cauchy formula), the vanishing of $\oint g'/g$ (Cauchy applied to the analytic $g'/g$ — no
   holomorphic logarithm is needed), and the conversion of the finprod into a Finset sum over the
   divisor support, identified with `divSum`. What is *not* proved is the same statement with a
   **rectangle** in place of the circle: that is item 2;
2. a **rectangle contour**. Our window is not a disc, so (1) is not the statement the certificate
   uses: the count needs $\oint_{\partial R}\log\mathrm{Deriv}\,f=2\pi i\,\mathrm{divSum}\,f$
   on a rectangle, in a two-parameter form (in $s$ and in $a$). Of its ingredients, the elementary
   one — the winding number $\oint_{\partial R}dw/(w-z)=2\pi i$ for $z$ strictly inside — is now
   machine-checked (`RectWinding.bdry_sub_inv_eq_two_pi_I`, §8.1), as is the unit half
   $\oint_{\partial R}u'/u=0$ for analytic zero-free $u$ and Cauchy–Goursat in the rectangle
   normal form, and the general rectangle argument principle itself is proved — see §8.1;
3. the **Riemann–von Mangoldt formula** for the base counts, and a rigorous enclosure of ζ in Lean
   (the Arb certificate of §4 lives outside Lean);
4. the **definition** of `Z a` — done, in the section above: `Z` is the `Int.toNat` sum of
   `MeromorphicOn.divisor (ζ(·,a)) W` over `W`, which counts zeros with multiplicity and lets the
   pole at `s = 1` contribute nothing. What is *not* done is identifying the twelve cells and the two
   base counts as statements about that divisor and proving them.

With (4) done, the distance between the formalised statement and a formal proof of the theorem is
the twelve cells and the two base counts — numerical statements about the zeros of $\zeta(\cdot,a)$
that no amount of Lean will supply without the Arb certificate of §4 inside the proof assistant.

### 8.1 What the Lean side of this run added

The formalisation of §8 is unchanged: `Z` is still abstract and the twelve cells and two base counts
are still hypotheses, so nothing here makes the theorem of §3 machine-checked. What changed is the
size of items 1 and 2 of the list above, and since the earlier draft leaned hard on "Mathlib has no
argument principle", it is worth recording exactly.

*The circle is closed.* `results/hurwitz_zeros_argp.lean` (541 lines, 2.5 s, no `sorry`, no `axiom`,
`#print axioms` = `[propext, Classical.choice, Quot.sound]` on all fourteen audited theorems) proves

```lean
theorem circleArgumentPrinciple (f : ℂ → ℂ) {c : ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hU : MeromorphicOn f (ball c (R + ε)))
    (hfin : ∀ u : ball c (R + ε), meromorphicOrderAt f u ≠ ⊤)
    (hDfin : (MeromorphicOn.divisor f (ball c (R + ε))).support.Finite)
    (hsphere : ∀ z ∈ sphere c R, meromorphicOrderAt f z = 0) :
    circleIntegral (logDeriv f) c R
      = 2 * (Real.pi : ℂ) * I * (divSum f (ball c R) : ℂ)
```

which is verbatim the `CircleArgumentPrinciple` of m5's reduction — the hypothesis that its
`divSum_eq_of_circleArgumentPrinciple` consumes. The layers below it are, in order: `logDeriv_sub_zpow` ($m/(z-w)$), its finite-product form
`logDeriv_prod_sub_zpow`, the residue evaluation `circleIntegral_logDeriv_sub_zpow`
($\oint(\cdot-w)^{-m}=2\pi im$ from Cauchy), `circleIntegral_finset_sum_div` and
`circleIntegral_logDeriv_prod_zpow_mul` (finite sums, and the product-times-unit form that
`extract_zeros_poles` delivers), the zero-free case `circleIntegral_logDeriv_eq_zero`, the outside
case `circleIntegral_div_sub_of_notMem_closedBall`, the finset assembly
`circleIntegral_logDeriv_eq_sum_divisor`, and the reconciliation
`divSum_ball_eq_sum_divisor`. The provenance is mixed and the file says so: the finset assembly and
the inside/outside split are member m6's (`.ultramath/smxi873ch/m6/ArgPrinciple2.lean`, which built on
the scaffold now in `results/`), the `divSum` reconciliation and the final composition were added
here. The zero-free case was proved twice independently, by different routes — m1 applied Cauchy
directly to $u'/u$, m2 built the holomorphic logarithm from a primitive of $f'/f$
(`.ultramath/smxi873ch/m2/LogLayer.lean`, which also gives $\oint_{\partial R}u'/u=0$ on a
rectangle) — and they agree.

*The same theorem, a second time.* `.ultramath/smxi873ch/m1/ArgumentPrinciple.lean` proves the
circle argument principle with strictly weaker hypotheses — `MeromorphicOn f (closedBall c (R+ε))`
and `meromorphicOrderAt f z = 0` on the sphere, with no order-finiteness and no support-finiteness
assumed. It works with `U = closedBall c R` (which is `Preperfect`, so
`extract_zeros_poles` applies to it directly and the open-set transfer disappears), it derives
finiteness of the orders in the non-degenerate branch from
`meromorphicOrderAt_ne_top_of_isPreconnected` on `convex_closedBall`, and it handles the degenerate
branch $f\equiv0$ explicitly: there `logDeriv f =ᶠ 0` on the sphere so the integral vanishes, and
every divisor on the ball vanishes so `divSum = 0`. Its `Bridge.lean` restates m5's `divSum` and
`CircleArgumentPrinciple` verbatim and derives `CircleArgumentPrinciple f c R`, so m5's
`divSum_eq_of_circleArgumentPrinciple` is no longer conditional. The two proofs agree, which is the
only reason to trust a formalisation this fresh.

*The rectangle is closed.* `results/hurwitz_zeros_rectap.lean` (1191 lines, 5 s, axiom-clean) proves
the argument principle on a rectangle for a general meromorphic function:

```lean
theorem rectArgumentPrinciple {f : ℂ → ℂ} (hzx : z₁.re < z₂.re) (hzy : z₁.im < z₂.im)
    (hf : MeromorphicOn f (closedRect z₁ z₂))
    (hb : ∀ p ∈ rectBoundary z₁ z₂, meromorphicOrderAt f p = 0) :
    bdry (logDeriv f) z₁ z₂ = 2 * (Real.pi : ℂ) * I * (divSum f (openRect z₁ z₂) : ℂ)
```

which is the contour the certificate actually uses. One point of its proof is worth recording because
it is where the plausible argument fails. The factorisation `f =ᶠ[codiscreteWithin U] P • g` does
**not** imply `f p = P p · g p` at a boundary point: `MeromorphicAt` does not constrain the value at
the point, so `logDeriv f p = deriv f p / f p` can differ from `logDeriv (P·g) p` there. They differ
on a set discrete within the compact closed rectangle, hence finite, hence null on each side, and the
transfer is `bdry f₁ = bdry f₂` from a codiscrete equality (`bdry_congr_of_codiscreteWithin`, via
`IsCompact.finite_sdiff_of_mem_codiscreteWithin`). The rest is assembly along the lines of the circle
proof, with `closedRect` as the `Preperfect` set.

The reason the transfer is needed is worth stating as a fact, because it is
unintuitive and it is what defeated the first two attempts at this theorem:
`meromorphicOrderAt f p = 0` does **not** imply `AnalyticAt ℂ f p`. The function that is `1`
everywhere except `5` at the origin has order `0` at `0` and is not continuous there
(`order_zero_not_analyticAt`, `.ultramath/smxiat6in/m6/m6_statement_shape.lean`), because
`MeromorphicAt` constrains only the punctured germ. So the hypotheses of the theorem give nothing
pointwise on the boundary, and a congruence of the two logarithmic derivatives there is unavailable in
principle, not merely hard.

It is proved **four times, independently**, and the four differ exactly in the transfer step: from
`codiscreteWithin (closedRect)` with the exceptional set shown finite; from
`codiscreteWithin (rectBoundary)` by pulling the finite set back through each side's parametrisation;
through a finite-exception lemma stated directly on the two functions; and by Riemann's removable
singularity — extending across the finitely many interior punctures where the difference stays
bounded, then Goursat. `.ultramath/smxiat6in/m5/RectArgPrinciple.lean` (1226 lines,
5 s, axiom-clean) reaches the same statement by transferring from `codiscreteWithin (rectBoundary)`
rather than from the closed rectangle, pulling the finite exceptional set back through each side's
parametrisation; it also packages the result as m4's predicate `RectAP f z w`, so the Rouché layer
applies with no glue. The two proofs agree. The *normalisation* — the orientation of `bdry`, the
factor $2\pi i$, and `divSum` counting zeros minus poles — was checked numerically rather than
assumed: `results/hurwitz_zeros_rectap_check.py` compares $\oint_{\partial R}f'/f$ computed by
quadrature with $2\pi i(\#\text{zeros}-\#\text{poles})$ for five functions, one of them
transcendental, and agrees to $9\times10^{-11}$.

The ingredients live in `.ultramath/smxi873ch/m4/RectWinding.lean` (832 lines, 3.4 s, axiom-clean),
which proves `bdry_sub_inv_eq_two_pi_I`: for $z$ strictly inside the rectangle,
$\oint_{\partial R}dw/(w-z)=2\pi i$. The method is worth recording because it is not the obvious
one: the real primitives $W=\tfrac12\log(a^2+b^2)-i\arctan(a/b)$ and $U=\arctan(b/a)-\tfrac12 i\log(a^2+b^2)$
are used side by side, so that $W-iU$ cancels the logarithms identically and only
$\arctan(a/b)+\arctan(b/a)=\pm\pi/2$ survives; the four corners contribute with signs
$+,-,+,-$, totalling $2\pi i$. Integrating $\log(w-z)$ along each side instead does not work: the
side whose line meets the branch cut gives logs that do not telescope. The same file proves the unit
half `bdry_logDeriv_eq_zero_of_analyticOn_ne_zero` and Cauchy–Goursat in the `bdry` normal form, and
in a second pass the per-factor evaluations of the rectangle argument principle:
`bdry_logDeriv_sub_zpow_of_mem` ($n\cdot2\pi i$ for $w$ strictly inside), `bdry_logDeriv_sub_zpow_of_notMem`
($0$ for $w$ outside the closed rectangle), `bdry_finset_sum_div`, and the linearity of `bdry` on the
four sides. Those are the per-term computations, and the assembly of the paragraph above consumes
them unchanged.

*The Rouché side is closed for both contours.* `.ultramath/smxi873ch/m5/RectRouche.lean` (625 lines,
axiom-clean) proves Rouché on a rectangle and on a disc from the argument principle as a hypothesis,
with the joint continuity of $\log\mathrm{Deriv}$ along the homotopy $g+t(f-g)$ derived from
analyticity and $\|f-g\|<\|g\|$ on the boundary; `eq_of_continuousOn_intValued` is the IVT
argument that a continuous integer-valued function on $[0,1]$ is constant; and
`rouchePreserves_of_rouche_rect` states the conclusion in the form the project's Lean file already
consumes, `RouchePreserves Z u v := ∀ x ∈ Icc u v, Z x = Z u`. So for the circle the chain

$$\text{argument principle}\;\Longrightarrow\;\text{Rouché}\;\Longrightarrow\;
\texttt{RouchePreserves}$$

is machine-checked end to end, and for the rectangle everything except the leftmost arrow is. A
fourth member proved Hurwitz's theorem (`.ultramath/smxi873ch/m3/Hurwitz.lean`): a locally uniform
limit of zero-free analytic functions is zero-free or identically zero, which is the zero-stability
statement of the same chapter.

*What is still missing, precisely.* (i) Riemann–von Mangoldt for the two base counts, and
a rigorous enclosure of $\zeta$ inside Lean: the Arb certificate of §4 lives outside Lean. (ii) The
definition of $Z$ as the divisor sum of $\zeta(\cdot,a)$ on $W'$. None of this is imported into
`hurwitz_zeros_stability.lean`; the Lean files are independent of it, and the note's theorem still
rests on the hypotheses of §5.

### 8.2 What is ours, and what is Mathlib's

The phrase "machine-checked" hides whose work each piece is, so here is the inventory split.

**Proved here.**

* **Argument principle on a circle**,
  $\oint_{\partial D(c,R)}\log\mathrm{Deriv}\,f=2\pi i\,\mathrm{divSum}\,f\,(D(c,R))$. Proved
  twice, independently, with different hypothesis sets: `results/hurwitz_zeros_argp.lean` and
  `.ultramath/smxi873ch/m1/ArgumentPrinciple.lean`.
* **Its components**: the residue evaluations $\oint(\cdot-w)^{-m}=2\pi im$ and $=0$ outside the
  closed disc, the zero-free case $\oint g'/g=0$ (Cauchy applied to the analytic $g'/g$, no
  logarithm needed), the inside–outside split, and the finprod-to-`Finset` conversion —
  `results/hurwitz_zeros_argp.lean`, `.ultramath/smxi873ch/m2/LogLayer.lean`,
  `.ultramath/smxi873ch/m6/ArgPrinciple2.lean`.
* **The argument principle on a rectangle** for general meromorphic $f$ —
  `results/hurwitz_zeros_rectap.lean` — together with its transfer lemma from a codiscrete equality
  to the boundary integral. This is the contour the certificate uses.
* **Rouché on a disc and on a rectangle** from the argument principle, with the joint continuity of
  $\log\mathrm{Deriv}$ along the homotopy discharged and the conclusion in the shape
  `RouchePreserves` — `.ultramath/smxi873ch/m5/RectRouche.lean`,
  `.ultramath/smxi873ch/m4/RectWinding.lean`.
* **Hurwitz's theorem**: a locally uniform limit of zero-free analytic functions is zero-free or
  identically zero — `.ultramath/smxi873ch/m3/Hurwitz.lean`.
* **Winding number of a rectangle**, $\oint_{\partial R}dw/(w-z)=2\pi i$ for $z$ strictly inside,
  by real $\arctan$ primitives with the logarithms cancelling identically —
  `.ultramath/smxi873ch/m4/RectWinding.lean`.
* **Holomorphic logarithm and $n$-th roots** on a disc, from a primitive of $f'/f$ —
  `.ultramath/smxi873ch/m2/LogLayer.lean`.
* **Residues on a circle** — `.ultramath/smxi873ch/m4/ResidueCircle.lean` — the identity
  $\oint p/q=2\pi i\sum_{b}p(b)/q'(b)$ taken over the roots of a squarefree $q$ inside the circle,
  for $p,q\in\mathbb{C}[X]$; its own note is `results/residue_circle.pdf`. A side result of the
  same run, not used by the certificate.
* **The count** $Z(a)=27$ on $[1/2,0.55503479]$ and $Z(a)=18$ on $[0.9290625,1]$, and its Lean
  reduction — `results/hurwitz_zeros_stability.py`, `_rigorous.py`, `hurwitz_zeros_stability.lean`.
  Proved at the level of the reduction; the twelve cells are the Arb certificate.

**Not proved here.** The two remaining items of §8's list: the Riemann–von Mangoldt formula for the
base counts, and the definition of $Z$ as a divisor sum of $\zeta(\cdot,a)$ — item (iii) below. The
rectangle argument principle used to be on this list and no longer is: see §8.1.

**Mathlib's**, used rather than reproved: the factorisation
$f=_{\text{codisc}}\big(\prod^{\text{fin}}_u(\cdot-u)^{d(u)}\big)\cdot g$ with $g$ analytic and
nowhere zero (`MeromorphicOn.extract_zeros_poles`); the circle and rectangle Cauchy formulas; the
divisor API (`divisor_apply`, `divisor_prod`, `divisor_zpow`, `divisor_restrict`); the
log-derivative product and power rules; `circleIntegral` itself. The factorisation is in
`Analysis/Meromorphic/FactorizedRational.lean`. Mathlib has no argument principle, no Rouché theorem, no Hurwitz theorem, no rectangle winding
number and no residue theorem — that list is the part of the inventory above that is ours, as far as a
name-and-location search establishes.

**What is new.** Every item in the first list is a classical theorem; none is new mathematics. What
is new is that these statements are machine-checked here, and, separately, that the twelve-cell
certificate of §4 is a computation nobody had carried out. The zero count, not the Lean, is the part
of this note a number theorist would care about.

## 9. Reproduction

```
python3 results/hurwitz_zeros_stability_rigorous.py       # ~4 min, needs SageMath
python3 results/hurwitz_zeros_stability_rigorous.py --quick
python3 results/hurwitz_zeros_stability.py                # numerical version
python3 results/hurwitz_zeros_weilformula_check.py        # (STAR), ~45 s
cd .ultramath/smxi4ldt9/m2 && sage rouche2.py         # m2 independent cert, ~40 s
lean results/hurwitz_zeros_stability.lean             # the Lean file, ~25 s
lean results/hurwitz_zeros_argp.lean                  # circle argument principle, ~3 s
lean results/hurwitz_zeros_rectap.lean                # rectangle argument principle, ~5 s
python3 results/hurwitz_zeros_rectap_check.py         # normalisation check, ~1 s
lean results/hurwitz_zeros_concrete_count.lean         # why the toNat sum, ~2 s
lean results/hurwitz_zeros_rouche_bridge.lean         # cells from an inequality, ~6 s
lean results/hurwitz_zeros_concrete_basecounts.lean    # one base count, not two, ~27 s
lean results/hurwitz_zeros_zeta_one.lean              # Z 1 as a multiplicity sum, ~3 s
lean results/hurwitz_zeros_zeta_decomposition.lean    # Z 1 = Re<0 + critical strip, ~3 s
lean results/hurwitz_zeros_trivial_zeros.lean         # every zero with Re ≤ 0 is -2k, ~3 s
lean results/hurwitz_zeros_conj_pairing.lean          # Z 1 = 18 from N(39.5) = 6, ~3 s
lean results/hurwitz_zeros_imaginary_axis.lean        # no zeros on Re = 0, ~3 s
lean results/hurwitz_zeros_trivial_mult.lean          # six trivial zeros, ~3 s
lean results/hurwitz_zeros_real_sign.lean             # h01: ζ ≠ 0 on (0,1), ~3 s
lean results/hurwitz_zeros_real_axis.lean             # the real axis, unconditional, ~7 s
lean results/hurwitz_zeros_zeta18.lean                # Z 1 = 18 from N(39.5) = 6, ~5 s
lean results/hurwitz_zeros_rvm_reduction.lean         # last hypothesis, split, ~3 s
lean results/hurwitz_zeros_lower_bound.lean           # six windows imply 6 <= N 39.5, ~3 s
lean results/hurwitz_zeros_theta.lean                 # theta, canonical, ~3 s
lean results/hurwitz_zeros_xi.lean                    # Riemann's xi, branch-free, ~3 s
lean results/hurwitz_zeros_rvm_certificate.lean       # the branch refutation, ~3 s
python3 results/hurwitz_zeros_rvm_certificate.py      # 60-digit numerical certificate
```

The first script is the one that proves the proposition; it imports SageMath for Arb balls
(`from sage.all import ComplexBallField`) and needs no Sage session.
