# Summing compactified spatial *and* temporal directions, in Lorentzian signature

The earlier note [kk-sum.md](kk-sum.md) computed the tower sum on a Euclidean
torus. With signature $(-,+,\dots,+)$ that is not the same calculation: a
compactified **timelike** circle enters the mode spectrum with the opposite
sign from a spacelike one, and the tower sum becomes a different function.

Numbers: [kk_lorentz.py](kk_lorentz.py); `python3 results/kk_lorentz.py`.

## 1. The sign is the whole story

On $e^{-i\omega t+ikx}$ the eigenvalue of $-\Box+m^2$ is
$k^2+m^2-\omega^2$, so with $p$ non-compact spatial directions, $n_s$ spacelike
circles and $n_t$ timelike ones,

$$\lambda(n,k)=k^2+m^2+\sum_{a\ \text{spacelike}}\Big(\frac{2\pi n_a}{L_a}\Big)^2
-\sum_{i\ \text{timelike}}\Big(\frac{2\pi n_{0i}}{L_{0i}}\Big)^2 ,\qquad
\Gamma=\frac{i}{2}\sum_{n}\int\frac{d^pk}{(2\pi)^p}\log\big(\lambda+i\varepsilon\big).$$

The two sums are **different functions**, not one function with a sign:

$$\sum_{n\in\mathbb{Z}}\log\Big(A+\Big(\frac{2\pi n}{L}\Big)^2\Big)
=2\log\Big[2\sinh\frac{L\sqrt A}{2}\Big]+C,
\qquad
\sum_{n\in\mathbb{Z}}\log\Big(A-\Big(\frac{2\pi n}{L_0}\Big)^2\Big)
=2\log\Big[2\sin\frac{L_0\sqrt A}{2}\Big]+C,$$

the factor $2$ being the $\pm n$ doubling: each pair contributes twice the single
$n\ge1$ log, and it is exactly what the derivative forms below reproduce.

from $\prod_{n\ge1}(1+z^2/n^2)=\sinh(\pi z)/(\pi z)$ and
$\prod_{n\ge1}(1-z^2/n^2)=\sin(\pi z)/(\pi z)$. Hyperbolic and positive versus
trigonometric and oscillatory. Verified in differentiated form, which converges
like $1/n^2$ and isolates the $\coth/\cot$ distinction:

$$\sum_{n\in\mathbb{Z}}\frac{1}{A+(2\pi n/L)^2}=\frac{L}{2\sqrt A}\coth\frac{L\sqrt A}{2},
\qquad
\sum_{n\in\mathbb{Z}}\frac{1}{A-(2\pi n/L_0)^2}=\frac{L_0}{2\sqrt A}\cot\frac{L_0\sqrt A}{2},$$

to $3\times10^{-20}$ and $1\times10^{-19}$ at several $(L,A)$ and $(L_0,A)$; the
integrated forms agree to $10^{-15}$.

**Why.** The spacelike sum is $\operatorname{Tr}e^{-\beta H}$ with $\beta=L$ —
a Boltzmann sum, every term positive. The timelike sum is
$\operatorname{Tr}e^{iL_0H}$ — a *real-time* trace, whose terms oscillate. That
is the whole difference, and it is why the trigonometric function appears.

## 2. What the trigonometric sum does to the answer

* **Poles.** $\sin$ vanishes at $L_0\sqrt A/2=\pi k$, i.e. exactly where a mode
  sits on the light cone: $\lambda=0$. The effective action is singular there,
  for $k=1,2,3,\dots$: $A_{\rm pole}=(2\pi k/L_0)^2$.
* **Tachyons.** $\lambda<0$ whenever $(2\pi n_0/L_0)^2>k^2+m^2+(\text{spatial
  KK})^2$, so every level above the threshold $|n_0|>mL_0/2\pi$ is unstable, and
  there are **infinitely many**. A compact timelike circle does not just shift
  the spectrum — it makes it unbounded below.
* **Complex action.** With $\lambda+i\varepsilon$, each unstable mode contributes
  $+i\pi$ to $\log\lambda$, so $\operatorname{Im}$ of the sum is $\pi$ times the
  number of negative modes. That count grows linearly with the cutoff (measured:
  96, 396, 372 for growing windows), so the imaginary part is not a finite
  quantity but diverges with the number of retained levels. It is a rate per
  mode, not a total rate.
* **No heat kernel.** $\operatorname{Tr}e^{-s(-\Box+m^2)}$ contains
  $e^{+s(2\pi n_0/L_0)^2}$, which diverges for every $s>0$: the proper-time
  method, and with it Poisson summation and the whole Euclidean chain, is simply
  unavailable. Nothing here is a positivity failure that a regulator repairs;
  the operator is hyperbolic, not elliptic.
* **Closed null curves.** With one timelike and one spacelike circle the form
  $Q(n_0,n_1)=(2\pi n_1/L)^2-(2\pi n_0/L_0)^2$ has non-zero integer zeros as soon
  as $L_0/L$ is rational: $n_1L_0=n_0L$. Confirmed for $L_0/L=1,\,3/8,\,2/5$
  ($Q=0$ to $10^{-28}$). At such a point $\log Q$ diverges — a closed null curve
  wrapping the torus, i.e. the light cone intersecting itself.
* **The transverse integral does not converge.** $\int^{K}dk\,\log|2\sin(L_0\omega/2)|$
  with $\omega=\sqrt{k^2+m^2}$ oscillates without limit (mean of
  $\log|2\sin(x/2)|$ over a period is zero to $10^{-15}$, so there is no linear
  drift, only non-decaying oscillation). Any value assigned to it is a summation
  prescription.

## 3. The Wick rotation, and what "respecting the signature" forces

$\sin z=\sinh(iz)/i$, so the timelike tower is *exactly* the spacelike tower
continued to imaginary circumference. Verified numerically to zero relative
difference at three points:

$$\sum_n\log\Big(A-\Big(\frac{2\pi n}{L_0}\Big)^2\Big)
=\Big[\sum_n\log\Big(A+\Big(\frac{2\pi n}{L}\Big)^2\Big)\Big]_{L\,=\,iL_0}.$$

So the finite-temperature result of [kk-sum.md](kk-sum.md) is the Euclidean
statement at $\beta=iL_0$. It does **not** respect the Lorentzian signature: it
is obtained by continuing the timelike circle to imaginary length, which is
precisely a change of signature. Continuining back, the Lorentzian object is
complex, has poles, and is not a vacuum energy.

The mixed case (both kinds of circle) inherits both behaviours: summing the
spacelike towers of $\log[2\sin(L_0\omega/2)]$ leaves an integrand whose terms do
not decay as $n_0\to\infty$ ($\sin$ oscillates between $-1$ and $1$), so the
temporal sum over the result diverges; and the other order of summation is the
$L\to iL_0$ continuation of the Euclidean double sum, which is where any value
must come from.

## 4. What the answer is

| compact directions | object | status |
|---|---|---|
| spacelike only | $-\frac12V_D\pi^{-D/2}\Gamma(D/2)\sum'|w\!\cdot\!L|^{-D}$, Bessel form for $m>0$ | exact, real, positive; signature irrelevant — a spacelike circle enters $\lambda$ quadratically with $+$, so [kk-sum.md](kk-sum.md) stands unchanged |
| one timelike, no others | $\frac{i}{2}\int\!\frac{d^pk}{(2\pi)^p}\log[2\sin\frac{L_0\sqrt{k^2+m^2}}{2}]$ | complex; poles at $L_0\sqrt A=2\pi k$; oscillatory integral |
| timelike + spacelike | either order above | divergent as a Lorentzian sum; equals the Euclidean double sum continued to $\beta=iL_0$ |

**Bottom line.** Respecting the signature means the two kinds of circle cannot be
treated alike. For spacelike circles the earlier results are unchanged and
correct — the signature is irrelevant there, because the circle enters the
eigenvalue with $+$. For a timelike circle there is no real vacuum energy to
compute: the tower gives a trigonometric (real-time) sum with light-cone poles,
infinitely many tachyons, and a complex effective action whose imaginary part
counts unstable modes; the finite-temperature formula is its Wick rotation and is
a Euclidean statement, not a Lorentzian one.
