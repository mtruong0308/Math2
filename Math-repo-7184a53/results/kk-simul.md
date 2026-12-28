# Doing both sums at once, and what it costs

The simultaneous lattice sum is

$$S=\sum_{(n_0,n_4)\ne0}Q(n_0,n_4)^{-s},\qquad
Q=\Big(\frac{2\pi n_4}{L_4}\Big)^2-\Big(\frac{2\pi n_0}{L_0}\Big)^2,
\quad s=\tfrac{D}{2}=3,$$

an indefinite form of signature $(1,1)$. It diverges, and no *summation order*
fixes it: the problem is not the ordering but that the terms do not decay
([kk-6d-2time.md](kk-6d-2time.md), §3). So "both sums at once" has to mean an
object that is absolutely convergent in two dimensions — one sum, not two.

There is such an object. It is the **strict subcone** — but not for the reason one
might expect: the error-function device that makes *indefinite theta functions*
convergent is **not** a regulator here. Numbers: [kk_simul.py](kk_simul.py).

## 0. Why the Zwegers/mock-theta completion does not help

Indefinite theta series converge because of a **cancellation between two
chambers**. In null coordinates $u=an_4-bn_0$, $v=an_4+bn_0$, $Q=uv$, the
classical device is a linear combination of $1,\ \operatorname{sgn}u,\operatorname{sgn}v,\ \operatorname{sgn}Q$ — and all four are *locally constant
off the null rays*, so on any one chamber each is a constant. A chamber sum
therefore diverges (by Prop. 1 below) unless that constant is $0$, and if it
vanishes on all four chambers the sum is $0$ for every datum: the device kills the
sum instead of evaluating it.

What actually regulates is a **support condition**: the weight must vanish in a
neighbourhood of *both* null rays. Smoothing the edge of the cone is then
irrelevant — the defect is bounded by $c_k^{-3}\sum_{	ext{strip}}|n|^{-6}	o0$ —
so no profile (error function included) matters; only where the support is.

And the half-space $\{n_4>kn_0\}$ is *not* enough: for $n_0<0$ it contains the
other null ray, and box sums of $|Q|^{-3}$ over it grow ($0.00174,0.00213,0.00234,
0.00273,0.00293$ for $N=50\dots800$). The regulator must be a **wedge**, i.e. a
choice of the spacelike axis together with a maximal rapidity $|n_0/n_4|<1/k$.

## 1. The mechanism: a strict subcone

Restrict to $n_4>k\,|n_0|$ with $k>r=L_4/L_0$. Because $k$ is *strictly* larger
than the light-cone slope, the restriction forces $Q\ge c\,|n|^2$ for some
$c>0$ — the lattice is kept away from the null cone by a fixed angle — and the
sum converges, for **every** ratio including irrational ones:

| $k$ | $N=200$ | $N=400$ | $N=800$ | drift |
|---|---|---|---|---|
| $\sqrt2$ (full chamber) | $7.9255$ | $8.1859$ | $10.1970$ | $2.0\times10^{0}$ |
| 1.5 | $1.2867126198$ | $1.2867126205$ | $1.2867126205$ | $4.6\times10^{-11}$ |
| 1.6 | $1.2857050687$ | $1.2857050688$ | $1.2857050688$ | $8.4\times10^{-12}$ |
| 2.0 | $1.0248599585$ | $1.0248599585$ | $1.0248599585$ | $4.9\times10^{-13}$ |
| 3.0 | $1.0183876301$ | $1.0183876301$ | $1.0183876301$ | $1.7\times10^{-14}$ |

($r=\sqrt2$, $s=3$.) The full light-cone chamber $k=r$ does not converge; the
strict subcone does, and the drift shrinks as $k$ grows.

**And it is genuinely simultaneous.** Summing over $n_0$ first and over $n_4$
first give the same value, because the object is absolutely convergent:

| $k$ | $N$ | $n_0$ first | $n_4$ first | diff |
|---|---|---|---|---|
| 2.0 | 100 | $1.024859958382$ | $1.024859958382$ | $1.8\times10^{-14}$ |
| 2.0 | 200 | $1.024859958504$ | $1.024859958504$ | $2.2\times10^{-14}$ |
| 3.0 | 200 | $1.018387630107$ | $1.018387630107$ | $2.1\times10^{-14}$ |

That is the precise sense in which both sums can be done at once: an absolutely
convergent two-dimensional sum, not an iterated pair of conditionally convergent
ones.

## 2. What a strict subcone means — and why it is a causal choice

$$n_4>k\,|n_0|,\ k>r\quad\Longleftrightarrow\quad
\frac{|v_4|}{|v_0|}<\frac{L_4}{k\,L_0}<\frac{L_4}{L_0}.$$

A subcone is therefore **(i) a choice of time orientation** (which sign of $n_0$
is future) **and (ii) a maximum admissible velocity** along the compact space,
strictly below the speed of light on the torus. It is not a technical device laid
over the geometry: it *is* the causal structure of the Lorentzian torus, used as
a regulator.

So the mechanism does not preserve the causal structure — it **consumes** it. The
regulator and the physics are the same object, which is exactly why there is no
canonical answer.

## 3. The value depends on the wedge, and the dependence is a staircase

$S(k)$ is not a smooth function of $k$: lowering $k$ past a rational $n_4/n_0$
admits a whole family of lattice points at once. For $n_4/n_0=p/q$ the family is
$(n_0,n_4)=(\pm qm,pm)$, contributing
$Q=m^2(p^2-r^2q^2)$, so the jump is

$$\Delta S=\frac{2\,\zeta(2s)}{\big(p^2-r^2q^2\big)^{s}}
\qquad(\text{both signs of }n_0).$$

Verified exactly, at $r=\sqrt2$, $s=3$:

| crossing | measured jump | $2\zeta(6)/(p^2-2q^2)^3$ | ratio |
|---|---|---|---|
| $3/2$ | $2.0346861240$ | $2.0346861240$ | $1.0000000000$ |
| $10/7$ | $0.2543357655$ | $0.2543357655$ | $0.9999999999$ |
| $13/9$ | $0.0059320295$ | $0.0059320295$ | $0.9999999996$ |

The rationals are dense, so $S(k)$ is a monotone staircase with jumps on a dense
set. It diverges as $k\downarrow r$ (monotone convergence, since the chamber sum
diverges) — and the staircase has a **linear envelope in the rapidity**, which is
the correct law.

Write the cone in momentum rapidity, $\eta=\operatorname{artanh}(r\,n_0/n_4)$, so
that the cone $n_4>k|n_0|$ is $|\eta|<\eta_{\max}$ with

$$\eta_{\max}(k)=\operatorname{artanh}\frac{r}{k}
=\frac12\log\frac{k+r}{k-r},\qquad
\log\frac{1}{k-r}=2\eta_{\max}-\log(2r)+O(k-r).$$

Then

$$S(k)=a_\eta\,\eta_{\max}+O(1),$$

i.e. **logarithmic in $1/(k-r)$**, with a coefficient that is arithmetic. For
$r^2=2$ the points of a fixed value of $q=n_4^2-2n_0^2$ form units of
$\mathbb{Z}[\sqrt2]$, and the fundamental unit $\varepsilon^2=3+2\sqrt2$ spaces
them by $2\log\varepsilon$ in rapidity; hence

$$a_\eta=\frac{A}{\log(1+\sqrt2)},\qquad
A=\sum_{\text{orbits}}q^{-3}=1.15202784\ \Longrightarrow\ a_\eta=1.307082.$$

Verified: the orbit representatives $1\le n_4+n_0\sqrt2<\varepsilon^2$ give
$A=1.152027840$ and $a_\eta=1.307082328$; the jumps sit at the Pell rapidities
$2m\log(1+\sqrt2)=1.7628,\ 3.5255,\ 5.2882,\ 7.0510$.

The law is **not universal in $r$**. For badly approximable $r$ it is exactly this
log; for well-approximable $r$ single jumps can be unbounded (at $r=\pi/3$ a jump
of $2\times10^{5}$, from a pair with $q=0.0214$); and for rational $r$ there is no
divergence at all — $S$ saturates ($r=3/2$: $S\to1.4340326$). So the growth is
governed by the Diophantine type of $r$, not by $k-r$ alone, and the frame
placement costs only $O(1)$ while the opening costs $a_\eta\eta_{\max}$.

There is therefore no limit procedure that singles out a value — but there is a
law, and it is the rapidity range.

## 4. At rational ratios the wedge can be opened fully

For $L_4/L_0=3/2$ the near-nulls sit only at $Q=0$ (the exact null vectors),
which any cone removes, so even the full chamber $k=r$ converges:

| $k$ | $N=150$ | $N=400$ | drift |
|---|---|---|---|
| 1.5 (full chamber) | $1.4340247663$ | $1.4340315328$ | $6.8\times10^{-6}$ |
| 1.6 | $1.4256914051$ | $1.4256914065$ | $1.5\times10^{-9}$ |
| 2.0 | $1.0257089744$ | $1.0257089744$ | $3.4\times10^{-11}$ |

So the trade is exact:

| ratio | can the wedge be opened to the light cone? | what regulates |
|---|---|---|
| rational | yes | the cone alone (null vectors removed) |
| irrational | no | the cone plus a strict speed limit |

## 4b. Three exact constants, and the log at the light cone

The subcone family has two exact ends:

* $k\to\infty$ deletes the whole timelike tower, leaving only $n_0=0$:
  $$S(\infty)=\frac{\zeta(6)}{a^6}=\frac{L_4^6}{60480}
  =1.322751322751323\times10^{-4}\quad(L_4=\sqrt2),$$
  matching a direct sum at $k=400$ to $3\times10^{-14}$.
* at the light cone the divergence is a genuine logarithm whose slope per
  $\ln N$ is **independent of the smoothing width** to 2% (measured
  $1.457\times10^{-4},1.425\times10^{-4},1.417\times10^{-4}$ for widths
  $0.05,0.2,1.0$), alternating with the Fibonacci parity about the mean
  $1/(2\ln\varphi)=1.03904346\ldots$ per $\ln N$ (the unweighted density of
  chamber points per unit rapidity; the weighted slope of $q^{-3}$ is
  $a_\eta(\varphi)=0.7044788\ldots$, see [kk-phi-lean.md](kk-phi-lean.md); the
  absolute slopes $1.457\times10^{-4},\ldots$ are not reproduced in this normalisation).

For irrational $r$ the near-nulls are exactly located: Dirichlet gives
$|Q|\le2ab+o(1)$ along the convergents, and at $r=\varphi$ the Fibonacci pairs
give the exact limit
$$Q_k\to\frac{8\pi^2}{\varphi\sqrt5}=\frac{4\pi^2}{5}(5-\sqrt5)
=21.8231325228639102\ldots$$
so those points sit at *fixed* $Q$ and angular offset $|n|^{-2}$ from the null ray
— indistinguishable from the light cone at any finite resolution.

## 5. What cannot be had

**No identification of the two-time torus preserves causality.** The $t_0$ circle
is a closed timelike curve through every point ([kk-ctc.md](kk-ctc.md)), for every
$L_0>0$, and this is independent of any regulator. The three cases, sharply:

* the **no-go**: a full-rank lattice in $\mathbb{R}^{1,1}$ spans the space, and an
  indefinite form of signature $(1,1)$ is negative on some direction, so the
  lattice contains a timelike vector and every quotient has a CTC through every
  point;
* a **Scherk–Schwarz twist** $(t_0,x_4)\sim(t_0+L_0,\,x_4+\delta)$ is a shear of
  the momentum lattice: $p_0=\frac{2\pi}{L_0}(n_0-n_4\delta/L_4)$ and
  $Q_\delta=a^2n_4^2-b^2p_0^2$ has discriminant $4a^2b^2(1+\delta^2/L_4^2)>0$ for
  **every** $\delta$. The signature stays $(1,1)$: no twist makes $Q$ positive
  definite, so no twist repairs the causal structure. ($\delta$ is a modulus on
  $\mathbb{R}/L_4\mathbb{Z}$, and at $\delta=L_0$ the lattice acquires a null
  vector — the twist does not soften the problem, it moves it.)
* a **boost identification** (Misner) does give a chronology horizon, but a boost
  together with a nonzero translation generates a *dense* subgroup of
  $\mathbb{R}^{1,1}$: the quotient is not a lattice quotient, there is no discrete
  mode set, and $Q$ is no longer the quadratic form of a lattice. Flatness and
  geodesic completeness go too. It is a different problem;
* compactifying a *spacelike* direction instead removes the whole difficulty —
  and the tower, and the question.

## 5b. And the $i\varepsilon$ prescription does not help either

The natural operator-level hope is that the $+i\varepsilon$ boundary value defines
the sum and makes it order-independent. It does not, for a structural reason: **on
a lattice $Q$ has a positive minimum**, $\min|Q|=2\pi^2=19.739$ at $L_4/L_0=\sqrt2$
(the Pell points), so for every $\varepsilon$ below that minimum

$$|Q+i\varepsilon|=\sqrt{Q^2+\varepsilon^2}\approx|Q|,$$

and the regulator never touches the degeneracy causing the failure. Measured: with
$(Q+i\varepsilon)^{-3}$, $\operatorname{Im}$ scales *exactly linearly* in
$\varepsilon$ ($-5.485\times10^{-5},-5.485\times10^{-7},-5.485\times10^{-10}$ for
$\varepsilon=10^{-1},10^{-3},10^{-6}$) while $\operatorname{Re}$ is unchanged to all
printed digits, and the order-$A$/order-$B$ splitting stays at $6.6\times10^{-6}$
independent of $\varepsilon$.

At **rational** ratio the partial sums converge (all ratios being equivalent there),
e.g. $L_4/L_0=2$ gives $0.001953125000=2^{-9}$ to twelve digits — but the naive
$i\varepsilon$ still fails: $\operatorname{Im}S=\#\{Q=0\}/\varepsilon^{3}$ exactly
($10^{9},10^{12},10^{15}$ for $\varepsilon=10^{-2},10^{-3},10^{-4}$ with $10^{3}$
nulls), so it is not the distributional
$\operatorname{PV}Q^{-3}+i\frac{\pi}{2}\delta''(Q)$ and the "pair-production rate"
read off from $\operatorname{Im}$ is infinite.

At **irrational** ratio the partial sums do not converge in any order and fail
Cauchy:

$$+0.0002884,\ +0.0002317,\ -0.0002250,\ +0.0002887,\ -0.0002883,\ -0.0002316$$

for $N=100\dots3200$, oscillating in an envelope because successive shells land on
alternating sides of the null cone.

## 6. Answer

**Yes, with a precise cost.** The strict subcone does both sums simultaneously: one absolutely convergent
two-dimensional sum, order-independent to $2\times10^{-14}$, convergent for every
radius ratio, whereas neither the unregulated sum nor the full light-cone chamber
converges at irrational ratio.

The cost is that the regulator *is* the causal structure: a choice of time
orientation and of a maximum velocity strictly below $c$. The result is a family
$S(k)$ indexed by that wedge, a staircase with exactly computable jumps
$2\zeta(2s)/(p^2-r^2q^2)^s$ at each rational, diverging as the wedge opens to the
light cone, with no canonical member. So the mechanism uses the causal structure
rather than preserving it — and at the level of the background, no identification
can preserve it at all, because the closed timelike curve is a property of the
quotient, not of the sum.
