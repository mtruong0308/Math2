# Summing the KK tower over the primes

**Correction.** An earlier version of this note claimed that restricting the
tower to prime momenta multiplies every massless result by $P(D)/\zeta(D)$,
$P$ the prime zeta. That is wrong: it is the answer for restricting the *dual
winding* sum, which is a different ensemble. Poisson duality is exactly what the
restriction destroys, so the two are unrelated. The KK tower itself has no
finite value at all; that is §2 below, and §3 records the winding sum for
contrast.

Setup as in [kk-sum.md](kk-sum.md): $D=p+n$, one compact circle of
circumference $L$, modes $2\pi k/L$. "Sum over the primes" is taken as
$|k|$ prime, which keeps the $k\to-k$ symmetry (primes only would halve every
number).

## 1. The lattice step is gone

The full tower is solvable because $\mathbb{Z}$ is a lattice: Poisson summation
maps the momentum sum to a winding sum, and the winding sum carries the physics.
Primes are not a subgroup -- no additivity, no dual group, no covolume -- so
there is no Poisson step, no dual "prime winding lattice", and no Bessel closed
form. Everything has to be done with the momentum sum itself, and that is where
it fails.

## 2. The prime momentum tower has no finite value

For one circle and $p$ transverse dimensions the mode sum with an exponential
regulator diverges as

$$\frac{2\pi}{L}\sum_{p} p\,e^{-\varepsilon p}\sim\frac{2\pi}{L}\,
\frac{1}{\varepsilon^{2}\log(1/\varepsilon)}\quad(D=2),
\qquad\text{and with }p\text{ transverse dimensions (same exponential regulator)}\quad \varepsilon^{-(2+p)}/\log\tfrac1\varepsilon ,$$

against $\frac{2\pi}{L}\sum_k k\,e^{-\varepsilon k}
= \frac{L}{2\pi\varepsilon^{2}}-\frac{\pi}{6L}+\cdots$ for the full tower.
Verified: $\big(\frac{2\pi}{L}\sum_p p e^{-\varepsilon p}\big)\varepsilon^{2}
\log\frac1\varepsilon = 6.021,\,6.057,\,6.080$ at
$\varepsilon=10^{-4},3\cdot10^{-5},10^{-5}$, tending to $2\pi$; at $L=1$ and
$\varepsilon=10^{-5}$ the prime sum is $5.28\times10^{9}$.

Three consequences, each fatal in a different way:

* **No local counterterm.** The divergence is $\propto 1/L$; every local
  counterterm is a polynomial in $L$ times a power of $1/\varepsilon$ (for
  $D=2$, $cL/\varepsilon^2$). At $\varepsilon=10^{-5}$ the local term is
  $1.59\times10^{9}$ at $L=1$ and $3.18\times10^{9}$ at $L=2$, while the prime
  sum is $5.28\times10^{9}$ and $2.64\times10^{9}$ — one grows with $L$, the
  other falls. No linear combination cancels either. $1/\log$ beats every power,
  so subtracting any $\sum_m c_m\varepsilon^{-m}$ leaves a divergence:
  the remainder is $+4.9\times10^{7}$, $+4.7\times10^{8}$, $+3.7\times10^{9}$ at
  $\varepsilon=10^{-4},3\cdot10^{-5},10^{-5}$.
* **No $\zeta$-regularisation.** The continuation needed is of
  $P(s)=\sum_p p^{-s}$ to $s=-D/2<0$. Writing
  $P(s)=\sum_k\mu(k)\log\zeta(ks)/k$ on $\Re s>1$ exhibits singularities at
  $s=1/k$ and at $s=\rho/k$ for every zero $\rho$ of $\zeta$; the zeros crowd
  every point of the imaginary axis (Riemann–von Mangoldt), so $\Re s=0$ is a
  natural boundary and $P(-D/2)$ does not exist.
* **No mass cutoff either.** For $m>0$ the mode sum still diverges like the
  cutoff squared times a prime density, so a mass regulation does not help.

The one genuinely finite object is the fluctuation left after removing the
smooth part of the prime sum, $\sum_p p^j e^{-\varepsilon p}
-\int_2^\infty y^je^{-\varepsilon y}\,dy/\log y
= O(\varepsilon^{-(j+1/2)})$; that is the explicit-formula content, i.e. the
zeros of $\zeta$, and it is not an effective action.

## 3. For contrast: restricting the *winding* sum does give a clean number

If instead one keeps only prime winding numbers in the image sum -- a different
ensemble, not the KK tower -- then for one circle
$\sum_{w\neq0,|w|\text{ prime}}|wL|^{-D}=2P(D)/L^{D}$, so every massless result
is multiplied by $P(D)/\zeta(D)$:

| $D$ | $P(D)$ | $P(D)/\zeta(D)$ |
|---|---|---|
| 2 | $0.4522474200410654985$ | $0.2749334633865256$ |
| 4 | $0.0769931397642468449$ | $0.0711369185896970$ |
| 6 | $0.0170700868506365130$ | $0.0167790861200147$ |

e.g. the prime-winding energy for $D=2$ is $-P(2)/(\pi L)$, which the massive
image sum $-\frac{m}{\pi}\sum_{p}K_1(mLp)/p$ tends to as $m\to0$
($-0.0846793$ at $L=1.7$, against the full $-\pi/(6L)=-0.3079993$ there). The
point of the contrast is the size of the discrepancy: the winding restriction
gives $27\%$ of the full value, the momentum restriction gives nothing at all.

With two circles nothing multiplicative survives either way: restricting the
pair sum to primes gives
$\sum_{(k_0,k_1)\ \text{both prime}}(k_0^2+k_1^2)^{-2}=0.1512642857192965$
at $\beta=L=1$, against the full $6.0268120396919401$ — no Euler product,
because the two indices are independent primes.

## 4. What is exact

* the divergence law $\varepsilon^{-(2+p)}/\log(1/\varepsilon)$ ($p$ transverse dimensions): asymptotic,
  verified numerically at several $\varepsilon$ and $p$;
* the natural boundary $\Re s=0$ of $P$: exact, from the Möbius/log-$\zeta$
  representation plus Riemann–von Mangoldt;
* $\sum_{|w|\text{ prime}}|wL|^{-D}=2P(D)/L^{D}$ and the $P(D)/\zeta(D)$ table:
  exact, but for the winding ensemble, not the momentum tower;
* the heat trace $\Theta_P(t)=2\sum_p e^{-tp^2}\sim2\sqrt{\pi/t}/\log(1/t)$
  (so $\Theta_P/\Theta\to2/\log(1/t)$): asymptotic, PNT;
  numerically $\Theta_P\log(1/t)/\sqrt{\pi/t}=2.303,\,2.376,\,2.362$ at
  $t=10^{-3},10^{-4},10^{-5}$.

**Bottom line.** "Sum the KK tower over the primes" does not define a Casimir
energy: the prime density $1/\log$ makes the divergence non-local, so there is
no counterterm, no continuation, and no finite part.
