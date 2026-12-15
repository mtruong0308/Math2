# Zeros of the Hurwitz zeta function as *a* runs from 1/2 to 1

**Files** (all in `results/`)

| file | what it is |
|---|---|
| `hurwitz_zeros.mp4` · `.gif` | the strip animation, $\lvert\mathrm{Im}\,s\rvert\le30$, 81 frames |
| `hurwitz_zeros_tower.mp4` · `.gif` | the tower to $\mathrm{Im}\,s=200$, coloured by height |
| `hurwitz_zeros_speed.mp4` · `.gif` | the same tower, coloured by instantaneous speed |
| `hurwitz_zeros_encounter.mp4` · `.gif` | one close encounter, zoomed, with $d(a)$ |
| `hurwitz_zeros_encounters.mp4` · `.gif` | all seven close encounters side by side |
| `hurwitz_zeros_encounter3d.mp4` · `.gif` | the encounter in three dimensions |
| `*_still.png`, `*_preview.jpg`, `hurwitz_zeros_velocity.png`, `hurwitz_zeros_acceleration.png` | still figures |
| `hurwitz_zeros_tracks.csv`, `hurwitz_zeros_tower.csv`, `hurwitz_zeros_velocity.csv`, `hurwitz_zeros_acceleration.csv`, `hurwitz_zeros_encounter*.csv` | the underlying numbers |
| `hurwitz_zeros.pdf` | this note, 16 pages, background material and every figure |
| `hurwitz_zeros_plates.pdf` | the eight plates alone, one per page at full size, 9 pages |
| `hurwitz_zeros_plates.tex` | LaTeX source of the plates document |
| `hurwitz_anchor.lean` | Lean 4 proof of $\zeta(s,\tfrac12)=(2^s-1)\zeta(s)$, no `sorry` |
| the `*.py` scripts | each regenerates its own artefact |

![zeros of zeta(s,a) at a = 0.50, 0.67, 0.83, 1.00](hurwitz_zeros_preview.jpg)

## What is on the screen

Eighty-one values of $a$ from $1/2$ to $1$. For each, the zeros of $s\mapsto\zeta(s,a)$ in
$-4.6\le\mathrm{Re}\,s\le 1.6$, $|\mathrm{Im}\,s|\le 30$: white discs, each with a trail of its last
24 frames. The background is the phase portrait of $\zeta(s,a)$ (hue $=\arg\zeta$, lightness $\sim|\zeta|$),
the dashed line is $\mathrm{Re}\,s=1/2$, the dotted line $\mathrm{Re}\,s=1$. Each branch has its own colour,
taken from its height at $a=1/2$, and its trail carries the same colour.

The $\mathrm{Im}$ axis is compressed about $4\times$ so that the strip fits the frame; the $\sigma$ motion
is therefore exaggerated by that factor relative to the $t$ motion. Nothing else is distorted.

## Background

### The function

For $\mathrm{Re}\,s>1$ and $\mathrm{Re}\,a>0$ the Hurwitz zeta function is

$$\zeta(s,a)=\sum_{n=0}^{\infty}(n+a)^{-s}.$$

It continues meromorphically to the whole $s$-plane with a single simple pole, at $s=1$, residue $1$, and no
other singularity; $a\mapsto\zeta(s,a)$ is entire for each $s\ne1$. Three special cases matter here:

* $a=1$: $\zeta(s,1)=\zeta(s)$, the Riemann zeta function;
* $a=1/2$: $\zeta(s,\tfrac12)=(2^{s}-1)\zeta(s)$, which is the identity the whole note is anchored on (proved
  in Lean 4 in `hurwitz_anchor.lean`, see below);
* $a=p/q$ rational: $\zeta(s,p/q)=q^{s}\varphi(q)^{-1}\sum_{\chi\bmod q}\overline{\chi(p)}\,L(s,\chi)$, a finite
  sum of Dirichlet $L$-functions. Hence $\zeta(s,a)$ has **no Euler product** for $0<a<1$, which is why its
  zeros are not expected to obey anything like the Riemann hypothesis.

The zeros are the subject. Two exact statements fix the endpoints of the animation:

$$\text{zeros of }\zeta(\cdot,\tfrac12)=\{\rho:\zeta(\rho)=0\}\cup\{-2,-4,-6,\dots\}$$
$$\qquad\qquad\cup\;\{0\}\cup\{2\pi i k/\log 2:\ k\in\mathbb{Z}\setminus\{0\}\}.$$

$$\text{zeros of }\zeta(\cdot,1)=\{\rho:\zeta(\rho)=0\}.$$

Every zero of $\zeta$ that has been computed lies on the critical line $\mathrm{Re}\,s=1/2$ (the Riemann
hypothesis, verified for the first $10^{13}$ zeros); the "trivial" zeros are the negative even integers; the
points $2\pi ik/\log2$ are the zeros of the factor $2^{s}-1$.

### What was known about the motion

Zeros of $\zeta(\cdot,a)$ move as $a$ varies, and the motion is governed by

$$\frac{\mathrm{d}s}{\mathrm{d}a}=-\frac{\partial_a\zeta(s,a)}{\partial_s\zeta(s,a)}=\frac{s\,\zeta(s+1,a)}{\zeta'(s,a)},$$

obtained by differentiating $\zeta(s,a)=0$. This equation of motion, the observation that zeros can only meet
by becoming double zeros, and the $2$-unit shift of the trivial zeros between $a=1/2$ and $a=1$ are in
**Frisk & de Gosson, "On the motion of zeros of zeta functions", arXiv:math-ph/0102007 (2001), §2** — the one
prior work that studies exactly this picture numerically.

Two further facts from the literature are used:

* **Davenport & Heilbronn, J. London Math. Soc. 11 (1936) 181–185**: for $0<a<1$, $a\ne1/2$, rational or
  transcendental irrational, $\zeta(s,a)$ has infinitely many zeros in every strip $1<\mathrm{Re}\,s<1+\varepsilon$.
  Cassels (1961) extended this to algebraic irrational $a$. So zeros to the right of the critical strip exist —
  the animation's window is simply too low to contain them.
* **Spira, Math. Comp. 30 (1976) 863–866**: $\zeta(s,a)$ has no zeros for $\mathrm{Re}\,s\ge1+a$ (elementary:
  $a^{-\sigma}$ dominates the rest of the series), and it locates the real zeros near $-2n$. The elementary
  bound is reproved and sharpened in the "zeros outside the strip" section above.

Everything else in this note — the per-branch trajectories, the velocities and accelerations at every frame,
the crossings of the window boundary, the seven close encounters and their separations — is computed here; it
is not in those papers.

### How the numbers were produced

* **$\zeta(s,a)$ itself** by Euler–Maclaurin summation in $s$, valid for complex $s$ and $a$ with principal
  branches, together with the analytic $s$-derivative. Checked against `mpmath.zeta(s,a)` to
  $7.7\times10^{-27}$ at generic points and against the Hurwitz functional equation (an independent route via
  polylogarithms) to $2\times10^{-16}$ for $\mathrm{Re}\,s<0$.
* **Zeros** by Newton from a seed grid plus a sign scan of the real axis, each root polished at 30 digits, then
  *counted independently* by the argument principle on a box: the number of zeros found equals the winding
  number of $\zeta(\cdot,a)$ on the boundary. This check is what makes "no zero is missing" a measurement
  rather than a hope.
* **Continuation in $a$** by Newton with sub-stepping (eight steps per frame), keeping every branch identity
  fixed. Linear extrapolation fails at height 200 — the paths curve too fast — and fixed-seed refinement fails
  near a close encounter, where two Newton basins merge and invent a collision. Both failure modes were hit
  and fixed here, which is why the scripts are written the way they are.
* **Speeds and accelerations** from the closed forms above, with every value checked against finite
  differences: $|\dot s|$ against symmetric differences at $h=10^{-6}$ (worst relative error
  $4\times10^{-8}$), $|\ddot s|$ against second differences at $h=10^{-4}$ (median $3.6\times10^{-6}$).
* **The anchor identity** $\zeta(s,\tfrac12)=(2^{s}-1)\zeta(s)$ in Lean 4 with Mathlib, no `sorry`, axioms
  `[propext, Classical.choice, Quot.sound]`; the two companion identities ($\zeta(0,a)=\tfrac12-a$ and
  $\partial_a\zeta=-s\zeta(s+1,a)$) are used numerically only, not proved there.

An independent verification of the whole picture was run as a swarm of eight agents on separate routes
(velocities at $a=1/2$; rational $a$ through Dirichlet characters; the fate of the $2\pi ik/\log2$ zeros;
Rouché counts at both ends; off-strip zeros; trivial-zero algebra; a Lean formalization; the literature).
All eight were checked against the numbers above and accepted after three of them were sent back with specific
errors — a `sorry` still in a Lean file, a miscounted lane in a summary sentence, and a table pasted from an
earlier run. Their numbers agree with the ones in this note; where they disagreed, the discrepancy is named
in the text.

### Caveats

* **Accuracy with height.** At $\mathrm{Im}\,s\approx200$ the residual test of the root finder is relative to
  the size of the Euler–Maclaurin terms, so roots there are good to about $10^{-6}$ in position rather than
  $10^{-13}$. That is five orders of magnitude below the separations discussed, but it is why the closest
  encounter is quoted as $0.1006$ and not with more digits.
* **`mpmath.zeta`'s Riemann path** (the $a=1$ code path) returns wrong values at isolated inputs, differently
  at each working precision — at $s=1+2\pi i/\log2$ it gives $1.3465801\ldots$ at 40 digits and
  $1.3465838\ldots$ at 45, against a true value of $1.3465795428\ldots$. The Hurwitz path ($a\ne1$) is sound.
  Nothing here relies on the Riemann path.
* **Window.** Everything is inside $-1.2\le\mathrm{Re}\,s\le1.3$ (or the wider boxes stated) and
  $\mathrm{Im}\,s\le200$. Zeros with larger $\mathrm{Re}\,s$ exist — Davenport–Heilbronn — but above height
  $44$ at the $a$ where they first appear.
* **Vertical compression.** The tower compresses $\mathrm{Im}\,s$ about $28\times$; the 3D box is not
  isotropic. The aspect ratios are drawn as stated, and each figure's caption says so.

## Why the two endpoints look the way they do

$$\zeta(s,\tfrac12)=(2^s-1)\zeta(s),\qquad \zeta(s,1)=\zeta(s).$$

At $a=1/2$ the zeros are therefore the nontrivial zeros of $\zeta$ (on $\mathrm{Re}\,s=1/2$), the trivial
zeros $-2,-4,-6,\dots$, the points $2\pi ik/\log 2$, and $s=0$; at $a=1$ they are exactly the zeros of
$\zeta$. Both identities were checked numerically here to $10^{-30}$.

## What happens in between

**1. Every zero leaves the critical line immediately.** Since $\partial_a\zeta(s,a)=-s\,\zeta(s+1,a)$, a
simple zero moves with $\dot s=\mathrm{d}s/\mathrm{d}a=s\,\zeta(s+1,a)/\zeta'(s,a)$, and at $a=1/2$,
where $\zeta'(\rho,\tfrac12)=(2^\rho-1)\zeta'(\rho)$,

| zero | $\dot s=\mathrm{d}s/\mathrm{d}a$ |
|---|---|
| $\rho_1$ (14.1347) | $0.6800344717+15.4336524545i$ |
| $\rho_2$ (21.0220) | $3.0433659343+20.0128587365i$ |
| $9.0647i$ | $0.9888886028+10.8428377311i$ |
| $18.1294i$ | $-0.8606250173+15.3736588372i$ |
| $27.1942i$ | $3.9165955217+18.4470965660i$ |
| $36.2589i$ | $-10.5075965153+19.0727695524i$ |

The remaining four nontrivial zeros move with $-3.57313+23.47059i$, $-1.44646+25.54916i$, $+3.34903+26.54930i$,
$+12.29691+33.98590i$ (heights $25.01,30.42,32.94,37.59$): so of the twelve, four leave the line to the right
and two to the left (with their conjugates). Every one of these has $\mathrm{Re}\,\dot s\ne0$, so no zero stays
on $\mathrm{Re}\,s=1/2$ for $a\ne\tfrac12$: a functional equation exists only at $a=\tfrac12$ and $a=1$, and in
between the zeros wander off the line and back.

Two degenerate cases are worth flagging, because the formula above is a $0/0$ or a $0\cdot\infty$ there and a
careless evaluation gives $0$: at $s_k=2\pi ik/\log2$ one has $2^{s_k}=1$, so $\zeta'(s_k,\tfrac12)=\log2\cdot2^{s_k}\zeta(s_k)$
is the derivative to use, not $(2^s-1)\zeta'(s)$; and at $s=0$ the quantity $-s\,\zeta(s+1,a)$ is $0\cdot\infty$
with limit $-1$ (equivalently $\zeta(0,a)=\tfrac12-a$ exactly), so $\dot s(0)=-2/\log2=-2.8853900818$, not $0$.
Each velocity was cross-checked against a Newton-tracked step to $a=\tfrac12\pm10^{-4}$ (Richardson-extrapolated;
agreement $10^{-22}$), and each of the twenty zeros was confirmed simple by a winding-number integral.

The linear law is only local: the quadratic terms are large ($|c_2|$ up to $188$), so $\mathrm{Re}\,
s=\tfrac12+(a-\tfrac12)\mathrm{Re}\,\dot s$ is good to $1\%$ only for $|a-\tfrac12|\lesssim0.03$–$0.23$
depending on the zero (smallest for the top one, $t=37.59$).

**2. The zero set fans out across the strip and closes up again.** Over $|\mathrm{Im}\,s|<40$ the largest
real part grows from $1/2$ at $a=1/2$ to

$$\max \mathrm{Re}\,s = 0.9068029\ \ \text{at } a=0.7625,\ \ s=0.9068029+26.1985i,$$

and returns to $1/2$ at $a=1$.

**3. There are zeros to the right of $\mathrm{Re}\,s=1$.** At $a=0.85=17/20$ a zero sits at

$$s=1.160286688508092\pm44.139335352739682\,i,$$

found by Newton from a seed grid and polished to residual $2\times10^{-30}$ with our Euler–Maclaurin engine, and
independently confirmed by mpmath's own Hurwitz zeta ($|\zeta(s,0.85)|=8\times10^{-15}$ there, $0.015$ at a shift
of $0.01$); $\zeta$ itself is $1.23$ at that point, not $0$.

This is not an accident of one value of $a$. For rational $a=p/q$ the Hurwitz zeta is a finite combination of
Dirichlet $L$-functions, $\zeta(s,p/q)=q^s\varphi(q)^{-1}\sum_\chi\bar\chi(p)L(s,\chi)$, so it has no Euler
product, and Davenport and Heilbronn proved in 1936 that for every $0<a<1$, $a\ne\tfrac12$, the function
$\zeta(s,a)$ has infinitely many zeros in each strip $1<\mathrm{Re}\,s<1+\varepsilon$ (J. London Math. Soc.
**11** (1936) 181–185; Cassels 1961 extended it to algebraic irrational $a$).

There is a matching *rigorous* ceiling: for $\sigma=\mathrm{Re}\,s>1$,
$|\zeta(s,a)|\ge a^{-\sigma}-\sum_{n\ge1}(n+a)^{-\sigma}\ge a^{-\sigma}-a^{1-\sigma}/(\sigma-1)>0$
whenever $\sigma>1+a$ (split off $n=1$ and use the integral test and you get $\sigma_0(a)=1.4461,\,1.5253,\,1.6046,\,1.6840,\,1.7634$
for $a=0.55,\dots,0.95$). So these zeros must live in the thin strip $1<\mathrm{Re}\,s<1+a$, and in practice they
live high up: at $a=0.85$ there are three with $0<\mathrm{Im}\,s\le200$, the first at height $44.14$; at $a=0.9$
eight, at $a=0.95$ nine, and none below height $200$ for $a=\tfrac13,\tfrac23,0.55$ — which is why the animation,
cut at $|\mathrm{Im}\,s|\le30$, never shows one.

The first of them is manufactured by the ladder, not by a $\zeta$ zero drifting right: the zero at
$1.1603+44.1393i$ at $a=0.85$ lies on the branch born at $36.2589i$ on the imaginary axis, which climbs,
crosses $\mathrm{Re}\,s=1$ at $a=0.7632$, peaks at $\mathrm{Re}\,s=1.1608$ ($a=0.8451$), leaves at $a=0.9260$
and lands on the ninth zero of $\zeta$ at $48.0052i$.

**4. The tower climbs by one slot, and its top leaves the window.** Every zero in the strip moves upward
(at frame resolution; instantaneously a zero can dip at a close encounter — see the velocity section).
Tracking the identities through the whole path (column `track` of the csv) shows that each zero finishes at
the height of a *different* zero of $\zeta$ — the next one in the ordered list:

| height at $a=1/2$ | height of the branch it becomes at $a=1$ |
|---|---|
| $9.06i$ | $14.13i$ |
| $14.13i$ | $21.02i$ |
| $18.13i$ | $25.01i$ |
| $21.02i$ | $30.42i$ |
| $25.01i$ | $32.94i$ |
| $27.19i$ | $37.59i$ |
| $30.42i$ | $40.92i$ |
| $32.94i$ | $43.33i$ |
| $36.26i$ | $48.01i$ |
| $37.59i$ | $49.77i$ |

(and the conjugates). So the surplus is not destroyed: the whole tower shifts up by one position in the
height ordering, and the four top pairs simply leave the window — at $a\approx0.95,0.80,0.70,0.57$ — and carry
on to the 7th, 8th, 10th and 9th zeros of $\zeta$ above it (continued past the window, they arrive at
$40.9187i$, $43.3271i$, $49.7738i$, $48.0052i$). The same happens on the real axis (item 5): the extra zero at
$0$ is absorbed by the shift $-2n\to-2(n+1)$. The count in the box falls accordingly:

| $a$ | 0.50 | 0.5625 | 0.65 | 0.75 | 0.8375 | 0.90 | 1.00 |
|---|---|---|---|---|---|---|---|
| zeros | 21 | 19 | 17 | 15 | 15 | 13 | 12 |

counted in $-1.6<\mathrm{Re}\,s<3.2$, $\lvert\mathrm{Im}\,s\rvert<38$, twice: Newton from a seed grid, and independently
by the argument principle on the box boundary
(they agree at every value tested, see below). In the larger box $-12.5\le\mathrm{Re}\,s\le3.5$, $|\mathrm{Im}\,s|\le40.5$
— which also contains the six trivial zeros $-2,\dots,-12$ — the same count, computed independently at
rational $a$ from the Dirichlet-character reduction, runs $27\,(a=\tfrac12)\to24\,(\tfrac35,\tfrac23)\to22\,(\tfrac34,\tfrac45)\to20\,(\tfrac56)\to18\,(a=1)$,
i.e. the same loss of nine zeros.

**5. The trivial zeros slide left by exactly one gap.** On the real axis the zeros move monotonically left
and each finishes on the *next* trivial zero:

| $a$ | 0.50 | 0.60 | 0.70 | 0.80 | 0.90 | 1.00 |
|---|---|---|---|---|---|---|
| from $0$ | $0$ | $-0.3074$ | $-0.6547$ | $-1.0469$ | $-1.4912$ | $-2$ |
| from $-2$ | $-2$ | $-2.3727$ | $-2.7610$ | $-3.1644$ | $-3.5799$ | $-4$ |
| from $-4$ | $-4$ | $-4.3923$ | $-4.7897$ | $-5.1914$ | $-5.5957$ | $-6$ |

so the family $0\to-2$, $-2\to-4$, $-4\to-6$, … traverses one spacing of $2$ over the whole path; this is
where the extra zero at $s=0$ is absorbed. It is the part of the motion that is easiest to miss: it happens
on the real axis, away from the strip.

The first-order displacement is exact. For the branch at $-2n$,

$$v_n=\frac{\mathrm{d}s}{\mathrm{d}a}\Big|_{a=1/2}=\frac{B_{2n}(1/2)}{\zeta'(-2n,\tfrac12)}
=-\frac{4\,(2^{2n}-2)\,\zeta(2n)}{(2^{2n}-1)\,\zeta(2n+1)}\;\longrightarrow\;-4 ,$$

so $v_1=-3.6491540737$, $v_2=-3.8967742794$, $v_3=-3.9716188899$, $v_4=-3.9925406019$,
$v_5=-3.9980885334$ (three independent derivations agree to 43+ digits, and were reproduced independently here). At the other end
the same branches are still moving left with $s'(1)=-4\zeta(2n)/\zeta(2n+1)=-5.4737,\,-4.1751,\,-4.0357,\dots$
— they arrive at their endpoints at full speed, the total displacement being exactly $2$. (Checked here by
finite difference: at $a=1-10^{-5}$ the zero near $-2$ is $-1.9999452631\ldots$, which is the $a=1$ value
plus $5.473731\times10^{-5}$ to $4\times10^{-10}$.)

**6. At $a=1$ everything is back on the line.** The strip zeros coincide with the zeros of $\zeta$:
$\max_n|s_n-\texttt{zetazero}(n)|=3.4\times10^{-15}$ for $n=1,\dots,6$.

## Method and checks

* $\zeta(s,a)$ is computed by Euler–Maclaurin (complex $s$ and $a$, principal branches) with the analytic
  $s$-derivative. Checks printed by the script: max relative deviation from `mpmath.zeta` at generic points
  $7.7\times10^{-27}$, and from the Hurwitz functional equation (independent route, $\mathrm{Re}\,s<0$)
  $2.0\times10^{-16}$.
* Zeros: Newton from a $40\times180$ grid of seeds in the strip, a sign scan of the real axis for the real
  zeros, then every root polished in mpmath at 30 digits (residual $\le10^{-16}$ of the sum of $|$terms$|$).
* Completeness is checked by the argument principle: the number of zeros found equals the winding number of
  $\zeta(s,a)$ on the boundary of the box, at $a=0.5625,0.65,0.73125,0.75,0.8375,1.0$ (19, 17, 15, 15, 15, 12),
  and at $a=0.5$ (21). The script prints this comparison every run.
* Every quoted zero is also a zero of mpmath's *own* Hurwitz zeta implementation: 45 zeros sampled across the
  frames give $|\zeta(s,a)|\le10^{-14}$.
* The anchor identity $\zeta(s,\tfrac12)=(2^s-1)\zeta(s)$ itself is machine-checked in Lean 4 + Mathlib
  (`hurwitz_anchor.lean`, no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`, `lean` takes ~30 s):
  the even/odd splitting of the Dirichlet series is carried out formally, branch bookkeeping included. Its two
  companions, $\zeta(0,a)=\tfrac12-a$ and $\partial_a\zeta(s,a)=-s\,\zeta(s+1,a)$, are *not* proved there —
  they are used numerically only.
* Tracks are nearest-neighbour continuations between consecutive frames (threshold 0.3); a zero that leaves
  the detection window ends its track.

## Caveats

* Zeros outside $|\mathrm{Im}\,s|\le30$ are not drawn, and a zero that leaves the detection window
  ($|\mathrm{Im}\,s|\le40$, $-2\le\mathrm{Re}\,s\le3.6$) is no longer followed.
* The vertical compression of the axes noted above.
* `mpmath.zeta(s)` — the Riemann zeta path, $a=1$ — is wrong at isolated points, and *differently* at
  different working precisions: at $s=1+2\pi i/\log2$ it returns $1.346580129\ldots$ at 40 digits,
  $1.346583776\ldots$ at 45, and $1.346574920\ldots$ in a third run, while the true value (Euler–Maclaurin at
  five different truncations, and the identity $\zeta(s,\tfrac12)=(2^s-1)\zeta(s)$ at $2^s=2$) is
  $1.346579542836\ldots$. That instability is the signature of a tie inside the Riemann–Siegel sum, not a
  precision limit. Nothing in this note uses that path; it is mentioned because it is a trap when
  cross-checking.

## The taller view: `hurwitz_zeros_tower.*`

The strip animation is cut at $|\mathrm{Im}\,s|=30$, which shows only six $\zeta$ zeros and four ladder zeros
per half plane. `hurwitz_zeros_tower.mp4` is the same sweep with the window
$-1.2\le\mathrm{Re}\,s\le1.3$, $0\le\mathrm{Im}\,s\le200$ (upper half plane; the lower one is the complex
conjugate), and the classical strip $0\le\mathrm{Re}\,s\le1$ shaded.

At $a=1/2$ there are **101 zeros in view** — the 79 zeros of $\zeta$ with $\gamma\le200$ and the 22 ladder
points $2\pi ik/\log2$, $k=1,\dots,22$ — and the count falls as they climb out: $101$ at $a=1/2$, $92$ at
$0.67$, $85$ at $0.84$, $79$ at $a=1$. The number of zeros in $0.2<\mathrm{Im}\,s<200$ was checked by the
argument principle at those four values and agrees exactly with the tracked zeros (101, 92, 85, 79).

Zeros are coloured by their height at $a=1/2$ (blue low, red high, through `turbo`), and each trail carries
the colour of its branch, so identity is visible at a glance: the blue zero that starts at $9.06i$ finishes at
$14.13i$, one slot above where it began, and the red ones at the top are the first to leave the frame.

No zero is created or destroyed inside the window, so this script does no searching at all: it starts from
the exact set at $a=1/2$ (the $\zeta$ zeros from the known ordinates, the ladder points in closed form) and
follows each branch by Newton continuation, keeping every identity fixed — a zero that leaves is dropped,
never reassigned to another branch. The story is the same as in the strip view, one storey higher: every zero
rises several units of height per $0.1$ of $a$, the tower shifts up by one position in the height ordering,
and the surplus walks out through the top of the frame.

The vertical scale is compressed about $28\times$ (one unit of $\sigma$ is drawn 28 times longer than one
unit of $t$), so the trajectories look far flatter than they are: in the true geometry a zero rises roughly
ten units for every one it moves sideways (more near the top, where the ladder spacing is $2\pi/\log(t/2\pi)$).

## Velocity profiles

Each branch has a well-defined velocity, from $\zeta(s(a),a)=0$:

$$\frac{\mathrm{d}s}{\mathrm{d}a}=-\frac{\partial_a\zeta}{\partial_s\zeta}=\frac{s\,\zeta(s+1,a)}{\zeta'(s,a)} .$$

`hurwitz_zeros_velocity.py` evaluates it at all 7285 (branch, frame) points of the tower and checks it
against symmetric differences at $h=10^{-6}$ (Newton re-polished): worst relative error $4\times10^{-8}$ over
120 sampled zeros. `hurwitz_zeros_velocity.csv` carries $\mathrm{Re}\,v$, $\mathrm{Im}\,v$ and $|v|$ for every
point; `hurwitz_zeros_velocity.png` shows the profiles.

What the profiles say:

* **Speed grows with height, and falls with $a$.** For the six lowest $\zeta$ zeros, $|v|$ at $a=1/2$ is
  $15.45, 20.24, 23.74, 25.59, 26.76, 36.14$ and at $a=1$ it is $9.71, 12.28, 13.58, 15.78, 16.55, 17.37$ —
  every branch slows down as the tower relaxes back onto the line. Across the whole tower at $a=1$,
  $|v|\approx1.22\,(\mathrm{Im}\,s)^{0.74}$ over $15<\mathrm{Im}\,s<200$. Median $|v|$ over the sweep is
  $36$ (for $|v|<60$); median at $a=1/2$ is $63$, at $a=0.85$ it is $41$.
* **Vertical motion dominates**: $\mathrm{d}\,\mathrm{Im}\,s/\mathrm{d}a$ is typically $20$–$60$, and
  $\mathrm{d}\,\mathrm{Re}\,s/\mathrm{d}a$ is an order of magnitude smaller for the low zeros — which is why
  the tower looks like a column being pushed upward.
* **The sideways drift changes sign along a branch.** The zero born at $37.59i$, for instance, starts with
  $\mathrm{d}\,\mathrm{Re}\,s/\mathrm{d}a=+12.3$, turns negative near $a=0.65$, and comes back positive: it
  swings right, then left, then right again inside the strip.
* **Close encounters spike the speed.** The smallest separation anywhere in the window is $0.101$, reached at
  $a=0.762213$ by two zeros at $\mathrm{Im}\,s\approx193.8$; the pair at $\mathrm{Im}\,s\approx152$ comes
  second at $0.164$, and there are five more below $0.35$ (table in the last section); there the speeds are $|v|=293$ and $447$, with
  the pairs passing each other almost vertically. That is also the only place where the *instantaneous*
  $\mathrm{d}\,\mathrm{Im}\,s/\mathrm{d}a$ is negative (41 of 7285 points, all inside close encounters). At frame
  resolution the dip survives only weakly: $\mathrm{Im}\,s$ decreases between consecutive frames in 34 of 7182
  transitions ($0.5\%$), by at most $0.16$, and only where a pair swaps identities inside the frame.
  Zeros with $|\mathrm{Im}\,s|\le40$ never come closer than $1.4$, which is why the strip animation shows no
  such event.

### The close encounter at $\mathrm{Im}\,s\approx152$

`hurwitz_zeros_encounter.py` zooms on the closest pair in the whole tower: 162 frames over
$a\in[0.5600,0.5775]$, window $-0.02\le\mathrm{Re}\,s\le1.05$, $150.70\le\mathrm{Im}\,s\le153.55$, with a live
separation curve and a locator map. `hurwitz_zeros_encounter.csv` has both trajectories and $d(a)$.

The minimum was refined by golden-section (45 iterations) rather than read off the frame grid:

$$d_{\min}=0.164394\quad\text{at }a=0.5687542,\qquad s=0.52793+152.09145\,i,$$

where the speeds are $|\dot s|=293.2$ and $447.1$ (the two are not symmetric: one climbs three times faster
than the other moves). **They do not collide.** At the midpoint between them $|\zeta|=0.0251$ and
$|\zeta'|=0.0304$ — both bounded away from $0$, whereas a double zero would force both to vanish. What the
zoom shows instead is a repulsion: the left-hand zero swings right and back ($\mathrm{Re}\,s$:
$0.079\to0.446\to0.092$), the right-hand one swings left and back ($0.908\to0.610\to0.971$), and the pair
separates again symmetrically, $d$ rising to $1.49$ by $a=0.5775$.

This is the generic behaviour of zeros of an analytic function: they can only meet by becoming a double zero,
and $\zeta(s,a)$ has none here, so the trajectories bounce off each other with $|\dot s|$ blowing up at the
approach — the acceleration at the minimum is $|\ddot s|\approx1.6\times10^6$, three orders above the typical
$656$.

### All seven close encounters

`hurwitz_zeros_encounters.py` finds every pair that comes closer than $0.45$, refines its minimum by
golden-section **with continuation** (a fixed-seed refinement merges Newton basins near a fast pair and
reports a fake $d=0$ — that artefact cost one draft), and animates the seven results side by side on
normalized time, each in its own zoom.

| $\mathrm{Im}\,s$ | $a$ | $d_{\min}$ | $|\dot s|$ of the two | half-range of $a$ |
|---|---|---|---|---|
| 193.8 | 0.762213 | **0.1006** | 481, 371 | 0.006 |
| 146.7 | 0.617740 | 0.1311 | 436, 308 | 0.012 |
| 57.4 | 0.786855 | 0.1469 | 165, 167 | 0.012 |
| 152.1 | 0.568754 | 0.1644 | 447, 293 | 0.002 |
| 118.8 | 0.657100 | 0.2358 | 191, 196 | 0.010 |
| 84.4 | 0.748888 | 0.2411 | 136, 135 | 0.012 |
| 148.2 | 0.767931 | 0.3468 | 122, 127 | 0.014 |

So the tower's marked pair at $\mathrm{Im}\,s\approx152$ is the fourth closest, not the first: the frame grid
($\Delta a=0.00625$) cannot resolve these dips, and the earlier claim that $0.164$ was the minimum came from
that grid. The tower now marks both — "closest pair $d=0.101$" and "pair near $\mathrm{Im}\,s=152$, $d=0.164$".

In every case the pair separates again to $d\approx1.0$–$1.5$ within $|\Delta a|\le0.014$, so all seven are
local encounters, not collisions: at each minimum the two zeros are distinct roots with $|\zeta'|$ of order
$0.1$–$3$, and the midpoint has $|\zeta|=O(0.1)$, where a double zero would force both to vanish.

### The tower coloured by speed

`hurwitz_zeros_speed.py` redraws the tower with each zero coloured by $|\mathrm{d}s/\mathrm{d}a|$ at that frame
(log scale, $5$–$500$), and each trail segment coloured by the speed it is travelling at, so acceleration along
a path is visible rather than inferred.

Two things are obvious in it, and neither needs a number to read:

* **A vertical gradient, always.** The bottom of the tower is drawn blue ($|\dot s|\approx9$–20 at $a=1$), the
  top orange-red ($\approx60$–80), matching $|\dot s|\approx1.22\,(\mathrm{Im}\,s)^{0.74}$.
* **Everything cools down as $a$ grows.** The median speed falls $63\to51\to39\to43$ at
  $a=0.50,0.67,0.84,1.00$, and the frame maximum falls $198\to156\to107\to82$: the whole tower decelerates as
  it relaxes back onto the line. Individual zeros are exceptions — a zero entering a close encounter flares to
  400–480 for one or two frames and then drops back, which is what the isolated dark red dots inside otherwise
  green neighbourhoods are.

### The encounter in three dimensions

`hurwitz_zeros_encounter3d.py` puts the parameter on an axis: vertical is $a$, the two horizontal axes are
$\mathrm{Re}\,s$ and $\mathrm{Im}\,s$, and each zero is a curve rising through that box. The pair is blue and
red; every other zero in the slab $149<\mathrm{Im}\,s<155.5$ is drawn in grey, and their traces on the floor
($a=a_{\min}$) show where they sit in the plane.

What the third dimension adds:

* **The pair does not cross in $\mathrm{Re}\,s$ — the curves only appear to.** The left-hand branch stays left
  ($\mathrm{Re}\,s$ moves $0.08\to0.45\to0.09$) and the right-hand one stays right ($0.91\to0.61\to0.97$); in a
  projection down the $\mathrm{Im}\,s$ axis they look like an X, but in the box they are two separate strands
  that pinch together and open again. The dashed circle sits at the pinch, $d=0.1644$, and the dashed rectangle
  is the slice at the current $a$, so the reading of "how far apart are they *now*" is never ambiguous.
* **The neighbourhood is crowded and moving too.** The grey strands are zeros at $\mathrm{Im}\,s\approx149.5$
  and $154.8$, passing within a few tenths of the pair; the whole slab is drifting upward, so the encounter is
  not an isolated event in a static picture but two strands among many, all climbing at $|\dot s|$ of order
  $10^2$.
* The camera rotates through $96^\circ$ during the animation, which is what makes the depth readable: at the
  start the two strands overlap in projection, at the end the box is seen nearly face-on.

## Plates

Every figure in this note, with the file that regenerates it.

![The strip view: zeros of $\zeta(s,a)$ for $|\mathrm{Im}\,s|\le30$, coloured by their height at $a=1/2$, over the phase portrait of $\zeta$. Frames at $a=0.50,0.67,0.83,1.00$. Plate: `hurwitz_zeros_preview.jpg`; script `hurwitz_zeros.py`.](hurwitz_zeros_preview.jpg){width=100%}

![The tower to $\mathrm{Im}\,s=200$ at the same four values of $a$, with both marked encounters: the closest pair anywhere ($d=0.101$ at $\mathrm{Im}\,s\approx194$) and the pair near $\mathrm{Im}\,s=152$ ($d=0.164$). Plate: `hurwitz_zeros_tower_preview.jpg`; script `hurwitz_zeros_tower.py`.](hurwitz_zeros_tower_preview.jpg){width=100%}

![The same tower coloured by instantaneous speed $|\mathrm{d}s/\mathrm{d}a|$ on a log scale. Plate: `hurwitz_zeros_speed_preview.jpg`; script `hurwitz_zeros_speed.py`.](hurwitz_zeros_speed_preview.jpg){width=100%}

![Velocity profiles: speed against height at five values of $a$ (top left), per-branch speeds and sideways drift for the six lowest zeros (top right, bottom left), and every zero at every $a$ coloured by speed. Plate: `hurwitz_zeros_velocity.png`; script `hurwitz_zeros_velocity.py`.](hurwitz_zeros_velocity.png){width=100%}

![Acceleration profiles: $|\ddot s|$ against height on a log scale, per-branch curves, vertical acceleration, and the map of $|\ddot s|$ over the strip. The spikes are the close encounters. Plate: `hurwitz_zeros_acceleration.png`; script `hurwitz_zeros_acceleration.py`.](hurwitz_zeros_acceleration.png){width=100%}

![The encounter at $\mathrm{Im}\,s\approx152$: four frames around the minimum $d=0.1644$, with the separation curve $d(a)$ and a locator map. Plate: `hurwitz_zeros_encounter.png`; script `hurwitz_zeros_encounter.py`.](hurwitz_zeros_encounter.png){width=100%}

![All seven close encounters, each in its own zoom, at the frame of its minimum. Plate: `hurwitz_zeros_encounters.png`; script `hurwitz_zeros_encounters.py`.](hurwitz_zeros_encounters.png){width=100%}

![The encounter in three dimensions: $\mathrm{Im}\,s$ vertical, the parameter $a$ horizontal, $\mathrm{Re}\,s$ in depth. The pair is blue and red; the grey strands are the neighbouring zeros in the same slab. Plate: `hurwitz_zeros_encounter3d.png`; script `hurwitz_zeros_encounter3d.py`.](hurwitz_zeros_encounter3d.png){width=100%}
