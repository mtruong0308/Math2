# Six dimensions, signature $(-,-,+,+,+,+)$: summing one compact time and one compact space

Six dimensions with **two times** and four spaces. Compactify one time
$t_0\sim t_0+L_0$ and one space $x_4\sim x_4+L_4$. What remains non-compact is
4D of signature $(-,+,+,+)$, carrying a tower of scalars indexed by the two KK
integers. Numbers: [kk_6d_2time.py](kk_6d_2time.py).

## 1. The tower is a Lorentzian (indefinite) mass lattice

On a mode $e^{-i\omega_0t_0-i\omega_1t_1+i\vec k\cdot\vec x+ip_4x_4}$ the
eigenvalue of $-\Box+m^2$ is $-\omega_0^2-\omega_1^2+\vec k^2+p_4^2+m^2$, so with
$\omega_0=2\pi n_0/L_0$ and $p_4=2\pi n_4/L_4$ the 4D effective mass squared is

$$\boxed{\;M^2(n_0,n_4)=m^2+\Big(\frac{2\pi n_4}{L_4}\Big)^2
-\Big(\frac{2\pi n_0}{L_0}\Big)^2\;}$$

a quadratic form of **signature $(1,1)$** in the two KK integers — indefinite,
not positive. That single minus sign is the whole difference from the Euclidean
problem, and it is what a smaller note on the one-time case
([kk-lorentz.md](kk-lorentz.md)) found at the level of the tower sums: at fixed
$A$,

$$\sum_{n\in\mathbb{Z}}\log\Big(A+\big(\tfrac{2\pi n}{L_4}\big)^2\Big)=2\log 2\sinh\frac{L_4\sqrt A}{2}+C,
\qquad
\sum_{n\in\mathbb{Z}}\log\Big(A-\big(\tfrac{2\pi n}{L_0}\big)^2\Big)=2\log 2\sin\frac{L_0\sqrt A}{2}+C,$$

(the factor $2$ is the $\pm n$ doubling),

verified in the differentiated ($\coth$ vs $\cot$) form to $10^{-12}$.

## 2. The object being summed

The one-loop effective action per unit 4-volume is the tower sum of the 4D
one-loop effective potential of a scalar of mass $M^2$:

$$\frac{\Gamma}{V_4}=-\frac{1}{64\pi^2}\sum_{n_0,n_4\in\mathbb{Z}}
M^4\Big[\log\frac{M^2}{\mu^2}-\frac32\Big]. \tag{1}$$

The $M^4\log M^2$ structure is checked directly from the proper-time integral
$-\frac{1}{64\pi^2}\int_\epsilon^\infty \frac{ds}{s^3}e^{-sM^2}$, whose
asymptotic series is $\frac{1}{2\epsilon^2}-\frac{M^2}{\epsilon}
-\frac{M^4}{2}\big(\log(M^2\epsilon)+\gamma-\frac32\big)+\dots$: agreement to
$10^{-13}$ at $M^2=0.7$ and $10^{-11}$ at $M^2=3$.

Note the dimension: with **two** times the transverse space is 4D, so each level
enters quartically. (With one time it entered logarithmically, which is why the
one-time case summed to $\log\sinh$ rather than to a sum of quartics.)

## 3. Why the sum has no value: the terms never decay

The decisive failure is not a UV divergence — it is that the summand does not tend
to zero. With $Q(n_0,n_4)=(2\pi n_4/L_4)^2-(2\pi n_0/L_0)^2$ and (say) $L_4=1$, $L_0=1/\sqrt2$ (so that $L_4/L_0=\sqrt2$),
the level sets of $Q$ are **hyperbolas**, which are non-compact, so the lattice
meets every neighbourhood of the null cone infinitely often. The Pell pairs $(n_0,n_4)=(1,1),(2,3),(5,7),(12,17),(29,41),
(70,99),(408,577),\dots$ satisfy $n_4^2-2n_0^2=\pm1$ for ever, so

$$|Q|=4\pi^2\ \text{exactly along that infinite subsequence},\qquad
|Q|^{-3}=1.6252523\times10^{-5}\ \text{infinitely often}.$$

The terms of $\sum'|Q|^{-D/2}$ are *constant* along a sequence going to infinity,
for every $D$; the series diverges in the strongest sense. This is the structural
difference from the Euclidean case, where the level sets are ellipses (compact),
the count inside $|Q|\le t$ grows like $t^{n/2}$, and the sum converges iff
$D>n$ — a criterion about dimension that simply does not apply here. For $\pi$ the
continued-fraction convergents do the same at $\approx0.021$; the number of
points with $|\cdot|\le1$ grows with the box for every irrational ratio
($5\to8$ from $N=50$ to $500$ at $\sqrt2$, $2\to6$ at $\pi$), and at a rational
ratio there are exact zeros instead.

So no ratio gives convergence: rational ratios have $Q=0$ on a sublattice,
irrational ones have infinitely many near-nulls.

**The cone restriction cures only the rational case.** Restricting the sum to a
cone on which $Q$ has a fixed sign is the standard repair, and
[kk_cone.py](kk_cone.py) computes it. For $L_2/L_0=3/2$ every cone gives a
genuine number (drift $<2\times10^{-10}$ between boxes of 400 and 800), and
different cones give different numbers:

| cone | $\sum_{C}(2\pi)^{-6}Q^{-3}$ | converged? |
|---|---|---|
| $A$: $n_2>\tfrac32\lvert n_0\rvert$ (chamber) | $0.0002654772$ | yes |
| $A_2$: $n_2>3\lvert n_0\rvert$ (sub-cone) | $0.0001885400$ | yes |
| $A_3$: $n_2>\tfrac92\lvert n_0\rvert$ | $0.0001883865$ | yes |
| $B$: $n_2<-\tfrac32\lvert n_0\rvert$ | $0.0002654772$ | yes, $=A$ by symmetry |
| $C$: $\lvert n_2\rvert<\tfrac32\lvert n_0\rvert$ (timelike) | $0.0004348806$ | yes |

The differences are the shells between the cones ($A-A_2=7.69\times10^{-5}$,
$A_2-A_3=1.53\times10^{-7}$) — finite, computable, and *not* determined by the
mode sum. That is the scheme dependence in its purest form.

For $L_2/L_0=\sqrt2$ it fails: cone $A$ does not converge,
$0.001063\to0.001325\to0.001330\to0.001364\to0.001625$ for boxes of
$250,500,1000,2000,4000$, with increments that do not decay (a power tail would
fall by $2^4=16$ per doubling).

The reason is arithmetic, not geometric. Writing $Q\propto n_2^2-r^2n_0^2$
($r=L_2/L_0$), the number of lattice points with $|Q|\le1$ grows like $N$ for
rational $r$ — but they all sit at $Q=0$, the null vectors, which any cone
removes. For irrational $r$ the count grows only like $\log N$, at $Q\ne0$:
$n_2^2-2n_0^2=1$ is Pell, with infinitely many solutions
$(2,3),(12,17),(70,99),(408,577),\dots$, every one inside the chamber and every
one contributing the same amount. No cone removes them. So for irrational radii
nothing converges — not the mode sum, not the zeta continuation, not the cone
restriction.

## 4. Four things that go wrong, in order of severity

* **Infinitely many tachyons.** $M^2<0$ for every $|n_0|>L_0\sqrt{m^2+(2\pi
  n_4/L_4)^2}/2\pi$. At $m=0$, $L_0=L_4=1$ this is every $n_0\ne0$; at
  $m=1,\,L_0=2,\,L_4=0.5$ it begins at $|n_0|>0.318$. The 4D tower has no stable
  vacuum, and the potential is complex: each level with $M^2<0$ contributes
  $\operatorname{Im}\Gamma/V_4=\pm\pi M^4/64\pi^2$.
* **Quartic divergence.** $M^4\log M^2\sim n_0^4\log n_0$, so
  $\sum_{|n_0|\le N}$ grows like $N^5$: measured $7.9\times10^{7}$, $2.25\times
  10^{9}$, $6.79\times10^{10}$ at $N=10,20,40$, with the ratio to $N^5$ falling
  through $789.7,\,703.9,\,663.0$ toward $2(2\pi)^4/5=623.4$. No local
  counterterm can cancel this: the divergent piece is a sum over KK levels, not
  a polynomial in the external data.
* **Exact massless levels (light cone).** $M^2=0$ is solved by integer pairs
  whenever $L_0/L_4$ is rational: $n_4L_0=n_0L_4$. Confirmed exactly for
  $L_0/L_4=1$ ($n_0=n_4=1$), $3/8$ ($3,8$) and $2/5$ ($2,5$), where the
  massless level makes $\log(M^2/\mu^2)$ diverge. Geometrically this is a closed
  **null** curve wrapping both extra dimensions — the light cone intersecting
  itself, possible only because the compact time makes the extra torus
  Lorentzian.
* **The sum is over an indefinite quadratic form.** There is no zeta
  regularisation: the analytic continuation that makes $\sum_{w\ne0}|w\cdot
  L|^{-D}$ finite in the Euclidean problem needs a positive-definite form, and an
  indefinite form's theta series is not a decaying function of proper time. The
  appropriate object is an *indefinite* theta series with a cone (directional)
  regulator, not a zeta function.

## 5. The finite numbers are the Euclidean ones

Wick-rotating **both** circles turns the signature into $(+,+,+,+,+,+)$ and the
indefinite lattice into a Euclidean one, where everything in
[kk-sum.md](kk-sum.md) applies with $p=4$, $n=2$, $D=6$:

$$\frac{\Gamma}{V_4}=-\tfrac12\,\pi^{-3}\,\Gamma(3)
\sum_{w\in\mathbb{Z}^2\setminus\{0\}}\frac{1}{|w\cdot L|^{6}}
\;\xrightarrow{L_0=L_4=L}\;
-\frac{\zeta(3)}{8L^4}=-0.1502571128949\ldots\frac{1}{L^4},$$

using $\sum'_{\mathbb{Z}^2}|w|^{-6}=4\zeta(3)\beta(3)=\pi^3\zeta(3)/8
=4.6589136156$ (verified in [verify_kk_sum.py](verify_kk_sum.py), §9). For
$m>0$ the Bessel form $-V_4\pi^{-3}\sum_{w\ne0}(m/2|w\!\cdot\!L|)^{3}
K_3(m|w\!\cdot\!L|)$ replaces it.

## 6. What the answer is

With signature $(-,-,+,+,+,+)$ and one compact time plus one compact space, the
sum over the two extra dimensions **does not define a number**. What it defines
is an indefinite mass lattice (1): a tower of 4D scalars whose mass squared runs
through both signs, with infinitely many tachyons, exactly massless levels
whenever $L_0/L_4$ is rational, a quartically divergent and complex effective
potential, and no zeta-regularised value because the quadratic form is
indefinite.

The finite answers exist only after Wick-rotating both compact circles — which
changes the signature to $(+,+,+,+,+,+)$ and is no longer the theory you asked
about. In that Euclidean theory the answer is exactly $-\zeta(3)/(8L^4)$ for
equal circles, or the Bessel/Epstein sum for general $L_0,L_4$.
