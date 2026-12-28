# Fractional heat flows, the completed xi-function, and obstructions to real-zero preservation

## Abstract

We study fractional-calculus extensions of the de Bruijn--Newman heat flow for the completed Riemann xi-function.  The report proves exact Fourier and Mittag--Leffler representations of fractional flows, an orientation obstruction for fractional powers of the de Bruijn generator, and sharp counterexamples showing that fractional diffusion/convection semigroups do not preserve the Laguerre--Pólya (real-zero) class.  The main conclusions are:

1. The completed xi-function is represented exactly as a Fourier cosine integral `H_0(z)=ξ(1/2+iz/2)/8`; the classical de Bruijn flow `H_t=e^{tA}H_0` satisfies `∂_t H_t=A H_t`, `A=-∂_z²`.  Riemann's hypothesis is exactly the assertion that all zeros of `H_0` are real.
2. The fractional powers `A^s` admit the exact Balakrishnan representation of `A^s H_0` from the **forward** smoothing flow `H_{-t}`, whereas replacing `H_{-t}` by the positive de Bruijn flow `H_t` makes the fractional integral diverge at `z=0` for every positive order.
3. The forward stable semigroup `e^{-tA^s}` (`0<s<1`) maps the zero-free Laguerre--Pólya function `e^{-a z²}` to an entire function of order at most `2` with a positive power-law tail on the real axis; consequently it must have non-real zeros.  The endpoint `s=1` is different for this Gaussian test (it remains a zero-free Gaussian), but even the Gaussian semigroup does not preserve all real-rooted polynomials.  Among all forward fractional heat kernels, `s=1` is the unique `PF_\infty` kernel.
4. For the time-fractional Caputo de Bruijn flow `{}^C D_t^β H=A H`, the complex symbol is `φ_β(z)=E_β(-t^β z²)`.  For every `0<β<1` this entire function has order `2/β>2`, hence is not in the Laguerre--Pólya class; by the Pólya--Schur theorem it sends some real-rooted polynomial to a polynomial with non-real zeros.  At `β=1`, `φ_1(z)=e^{-tz²}` is in the Laguerre--Pólya class.  This is a sharp threshold in the Caputo order.
5. Hurwitz's theorem gives one-way exact necessary criteria for RH from any of these flows; the converse is proved only at the classical order (`β=1` or `s=1` where applicable).  Finite Taylor jets at one point are shown not to determine whether an even real entire function of order at most one has only real zeros.

No proof of RH is claimed; RH is used only as an explicit hypothesis where indicated.

---

## 1. Conventions and classical setup

### 1.1 Fourier convention and function spaces

For a suitable function `f` on `ℝ`, set

\[
\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-ix\xi}\,dx,\qquad
f(x)=\frac1{2\pi}\int_{\mathbb R}\widehat f(\xi)e^{ix\xi}\,d\xi .
\]

Thus `∂_x` corresponds to multiplication by `iξ`, `∂_x²` to `-ξ²`, and the positive operator

\[
A=-\partial_x^2
\]

has Fourier symbol `ξ²`.  For `s>0`, `A^s` denotes the Fourier multiplier `|ξ|^{2s}` on its natural entire or Sobolev domain.  Put

\[
S_s(t)=e^{-tA^s}\quad(t\ge 0),\qquad \mathcal H_s(t)=e^{tA^s}\quad(t\in\mathbb R)
\]

whenever the corresponding multiplier integrals converge.  For `s=1`, `S_1(t)` is the ordinary Gaussian (forward) heat semigroup and `\mathcal H_1(t)=H_t` is the backward heat/de Bruijn flow below.  We use the fractional Laplacian normalization

\[
\widehat{A^s f}(\xi)=|\xi|^{2s}\widehat f(\xi).
\tag{1.1}
\]

The Mittag--Leffler function is

\[
E_\alpha(w)=\sum_{n=0}^\infty\frac{w^n}{\Gamma(1+\alpha n)},\qquad
E_1(w)=e^w .
\tag{1.2}
\]

For `0<β<1`, the Caputo derivative on `[0,\infty)` is

\[
{}^C D_{0+}^\beta f(t)=\frac1{\Gamma(1-\beta)}
 \int_0^t (t-\tau)^{-\beta}f'(\tau)\,d\tau,
\tag{1.3}
\]

and the Riemann--Liouville derivative `D_{\mathrm{RL},0+}^\beta` obeys
`D_{\mathrm{RL},0+}^\beta f={}^C D_{0+}^\beta f+f(0)t^{-\beta}/\Gamma(1-\beta)`.

All complex powers use the principal branch unless a real even power `|\xi|^{2s}` is explicitly written.  All variables `z,u,t` are treated as dimensionless; no physical scaling or dimensional identification is used in this report.

### 1.2 The completed xi-function and the classical de Bruijn flow

Define the completed zeta function

\[
\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\tag{1.4}
\]

It is entire and satisfies `ξ(s)=ξ(1-s)`.  Put, for `u≥0`,

\[
\Phi(u)=\sum_{n=1}^{\infty}
 \bigl(2\pi^2 n^4e^{9u}-3\pi n^2e^{5u}\bigr)
 \exp\!\bigl(-\pi n^2e^{4u}\bigr),
\tag{1.5}
\]

and define, for `t∈ℝ` and `z∈ℂ`,

\[
H_t(z)=\int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du,\qquad H_0(z)=H_t(z)\big|_{t=0}.
\tag{1.6}
\]

The integral converges absolutely and locally uniformly in `(t,z)`: for `u≥0`, the exponential
`\exp(-\pi n^2e^{4u})` dominates every `e^{tu^2}` and every `e^{|\operatorname{Im}z|u}`.

**Proposition 1.1 (classical theta--Fourier representation).**
For every `z∈ℂ`,

\[
H_0(z)=\frac18\,\xi\!\left(\frac12+\frac{iz}{2}\right).
\tag{1.7}
\]

Moreover:

(i) `Φ(u)>0` for every `u≥0`, and `H_0` is even, real on the real axis, and entire of order at most `1`.

(ii) `H_t` is entire in `z` for every real `t`, and

\[
\partial_tH_t(z)=-\partial_z^2H_t(z)=A H_t(z),\qquad
H_t=e^{tA}H_0=e^{2tA}H_{-t}.
\tag{1.8}
\]

(iii) The Riemann hypothesis is equivalent to the assertion that every zero of `H_0` is real.

*Proof.*  The representation (1.7) is the classical theta--Mellin formula of Riemann and de Bruijn (a convenient normalization is de Bruijn's); it follows by inserting the theta identity
`\sum_{n\in\mathbb Z}e^{-\pi n^2/x}=\sqrt{x}\sum_{n\in\mathbb Z}e^{-\pi n^2x}`
into Riemann's integral
\[
\xi(s)=\frac12+\frac12s(s-1)\int_1^\infty
\psi(x)\bigl(x^{s/2-1}+x^{(1-s)/2-1}\bigr)\,dx,\qquad
\psi(x)=\sum_{n\ge1}e^{-\pi n^2x},
\]
setting `s=1/2+iz/2`, `x=e^{4u}`, and integrating by parts twice.  The numerical values at `z=0,1,2,4` are checked in `verify_output.txt`.

For `u≥0` and `n≥1`,
\[
2\pi^2n^4e^{9u}-3\pi n^2e^{5u}
 =\pi n^2e^{5u}\bigl(2\pi n^2e^{4u}-3\bigr)>0
\]
because `2\pi n^2e^{4u}\ge2\pi>3`.  This proves (i) for positivity; evenness and reality are immediate from (1.7) or from the cosine integral.  Growth of order at most `1`: maximizing `ru-\pi e^{4u}` gives `u≈(1/4)\log r` and `\log M_{H_0}(r)=O(r\log r)`.

Since differentiating (1.6) in `t` multiplies the integrand by `u²`, while
`-\partial_z²\cos(zu)=u²\cos(zu)`, we obtain (1.8).  Finally, (1.7) gives
`H_0(z)=0` iff `ξ(1/2+iz/2)=0`.  A zero `ρ` of `ξ` written as `ρ=1/2+iz/2` has `z∈ℝ` iff `Re ρ=1/2`.  This proves (iii).  ∎

**Proposition 1.2 (classical real-zero equivalence for the de Bruijn flow).**
The following are equivalent:

(a) RH holds;
(b) `H_t` has only real zeros for every `t>0`;
(c) there exists a sequence `t_n\downarrow0` such that `H_{t_n}` has only real zeros.

*Proof.*  `(a)⇒(b)` is de Bruijn's monotonicity theorem (equivalently, the Laguerre--Pólya class is preserved by the backward Gaussian operator `e^{-tD²}` with symbol `e^{-tz²}`).  `(b)⇒(c)` is immediate.  For `(c)⇒(a)`, note that `H_{t_n}\to H_0` locally uniformly on `ℂ` as `t_n\downarrow0` (dominated convergence applied to (1.6)).  If `H_0` had a non-real zero `ζ`, choose a disc `D` around `ζ` whose closure is disjoint from `ℝ` and contains no zeros of `H_0` on its boundary.  By Rouché's theorem, for large `n` the function `H_{t_n}` has at least one zero in `D`.  That zero would be non-real, contradicting (c).  ∎

---

## 2. Fractional flows and exact representations

### 2.1 Fractional powers and fractional de Bruijn-type flows

For `s>0` and `t∈ℝ`, the series (1.6) permits replacing `e^{tu²}` by any entire function of `u²` of at most polynomial-in-`u` exponential growth, because `Φ` decays double-exponentially.  In particular define

\[
\mathcal H_s(t,z)=\int_0^\infty e^{t u^{2s}}\Phi(u)\cos(zu)\,du,
\tag{2.1}
\]

and, for `0<β≤1`,

\[
C_\beta(t,z)=\int_0^\infty E_\beta(t^\beta u^2)\Phi(u)\cos(zu)\,du,
\qquad t\ge0,\ z\in\mathbb C.
\tag{2.2}
\]

Both integrals converge absolutely and locally uniformly in `(t,z)`: for `E_\beta(w)` with `w≥0`, the standard estimate `E_\beta(w)\asymp e^{w^{1/\beta}}` is dominated by `e^{-\pi e^{4u}}` for fixed `t`; for `0<β≤1` and `w≥0`, `E_\beta(w)` is positive and increasing.

**Theorem 2.1 (exact fractional representations).**

(i) For every `s>0`, `\mathcal H_s(t,\cdot)=\mathcal H_s(t)` solves

\[
\partial_t\mathcal H_s(t,z)=A^s\mathcal H_s(t,z),\qquad
\mathcal H_s(0,z)=H_0(z),
\tag{2.3}
\]

in the entire-function sense, with `\mathcal H_1(t)=H_t`.

(ii) For every `0<β≤1`, `C_\beta(t,\cdot)` solves the time-fractional Caputo de Bruijn equation

\[
{}^C D_{0+,t}^{\beta} C_\beta(t,z)=A C_\beta(t,z)
 =-\partial_z^2 C_\beta(t,z),\qquad C_\beta(0,z)=H_0(z).
\tag{2.4}
\]

At `β=1`, `E_1(w)=e^w` and `C_1(t,z)=H_t(z)`.

(iii) For `0<β<1`, the Riemann--Liouville version carries the exact initial term

\[
D_{\mathrm{RL},0+,t}^{\beta} C_\beta(t,z)
 =A C_\beta(t,z)+\frac{H_0(z)}{\Gamma(1-\beta)}t^{-\beta}.
\tag{2.5}
\]

*Proof.*  (i) Differentiating under the integral in (2.1) gives
`\partial_t\mathcal H_s=\int u^{2s}e^{tu^{2s}}\Phi(u)\cos(zu)du`, while by (1.1) multiplication of the Fourier transform by `|u|^{2s}` is `A^s`.  The absolute convergence justifies differentiation.

(ii) For fixed `u`, the classical Mittag--Leffler identity
`{}^C D_{0+,t}^{\beta}E_\beta(\lambda t^\beta)=\lambda E_\beta(\lambda t^\beta)`
with `λ=u²` holds for `0<β≤1`.  Integrating against `Φ(u)\cos(zu)` and differentiating under the integral gives (2.4).  The case `β=1` is immediate from `E_1(w)=e^w`.

(iii) This is the standard relation between Riemann--Liouville and Caputo derivatives (see the survey), applied for each fixed `z`; `C_\beta(0,z)=H_0(z)`.  ∎

### 2.2 Fractional powers of `A` on `H_0`: Balakrishnan representation and orientation obstruction

For `0<s<1` and `t≥0`, the heat semigroup `S_s(t)=e^{-tA^s}` acting on `H_0` is

\[
S_s(t)H_0(z)=\int_0^\infty e^{-t u^{2s}}\Phi(u)\cos(zu)\,du.
\tag{2.6}
\]

At `s=1`, `S_1(t)H_0=H_{-t}`.  We use the Balakrishnan formula
\[
A^s f=\frac{1}{\Gamma(-s)}\int_0^\infty \bigl(e^{-tA}f-f\bigr)t^{-1-s}\,dt,
\qquad 0<s<1,
\tag{2.7}
\]
valid on the spectral side for every eigenvalue `λ≥0`, since
\[
\frac1{\Gamma(-s)}\int_0^\infty(e^{-t\lambda}-1)t^{-1-s}\,dt=\lambda^s.
\tag{2.8}
\]

**Theorem 2.2 (exact Balakrishnan representation and divergence in the de Bruijn direction).**

(i) For every `0<s<1` and every `z∈ℂ`,

\[
A^sH_0(z)=\frac{1}{\Gamma(-s)}\int_0^\infty
   \bigl(H_{-t}(z)-H_0(z)\bigr)t^{-1-s}\,dt,
\tag{2.9}
\]

where the integral converges absolutely.  Equivalently,
\[
A^sH_0(z)=\int_0^\infty u^{2s}\Phi(u)\cos(zu)\,du.
\tag{2.10}
\]

(ii) For every `s>0`, the analogous integral with the positive de Bruijn flow `H_t` diverges at `z=0`:
\[
\int_0^\infty\bigl(H_t(0)-H_0(0)\bigr)t^{-1-s}\,dt=+\infty.
\tag{2.11}
\]

*Proof.*  From (1.6),
\[
H_{-t}(z)-H_0(z)=\int_0^\infty\bigl(e^{-tu^2}-1\bigr)\Phi(u)\cos(zu)\,du.
\]
For fixed `z=x+iy`, use `|\cos(zu)|\le\cosh(yu)`.  On `0<t<1`, `|e^{-tu²}-1|\le tu²`; on `t\ge1`, `|e^{-tu²}-1|\le1`.  Hence Fubini is justified:
\[
\int_0^\infty |H_{-t}(z)-H_0(z)|t^{-1-s}\,dt
 \le \int_0^\infty |\Phi(u)\cosh(yu)|\Bigl(u^2\int_0^1 t^{-s}dt
 +\int_1^\infty t^{-1-s}dt\Bigr)\,du<\infty.
\]
Using (2.8) with `λ=u²` gives (2.9), and (2.10) follows by direct evaluation of the spectral integral.

For (ii), note that `Φ(u)>0` for `u≥0`, so `H_t(0)-H_0(0)>0` for `t>0`, and for `t` large,
\[
H_t(0)-H_0(0)\ge \int_{1/2}^{1}(e^{tu^2}-1)\Phi(u)\,du
 \ge e^{t/4}\int_{1/2}^{1}\Phi(u)\,du-\int_0^\infty\Phi(u)\,du.
\]
Thus the integrand in (2.11) is at least `c\,e^{t/4}t^{-1-s}` for large `t` (with `c>0`), whose integral diverges.  ∎

**Remark 2.3 (what fails and what survives).**  Formula (2.9) shows that fractional powers of `A` acting on the actual xi-function are represented by the **forward heat flow** `H_{-t}=S_1(t)H_0`, not by the positive de Bruijn flow `H_t`.  The positive de Bruijn direction is anti-diffusive: its `t`-growth makes the Balakrishnan integral diverge.  This is a precise orientation obstruction, not a normalization artifact: `H_t` is the flow relevant to the de Bruijn--Newman real-zero theorem, while `A^sH_0` is tied to `H_{-t}`.

**Proposition 2.4 (complete monotonicity of the forward boundary values).**  Set
\[
h(t)=H_{-t}(0)=\int_0^\infty e^{-tu^2}\Phi(u)\,du,\qquad t>0.
\tag{2.12}
\]
Then `h` is completely monotone on `(0,\infty)`, with the Bernstein representation
\[
h(t)=\int_0^\infty e^{-t\lambda}w(\lambda)\,d\lambda,\qquad
 w(\lambda)=\frac{\Phi(\sqrt{\lambda})}{2\sqrt{\lambda}}\ge0
\quad(\lambda>0).
\tag{2.13}
\]
Indeed, changing variables `λ=u²` in (2.12) gives (2.13), and differentiation under the integral gives `(-1)^n h^{(n)}(t)=\int_0^\infty \lambda^n e^{-t\lambda}w(\lambda)d\lambda\ge0`.  This complete-monotonicity fact holds for every nonnegative `Φ`; it contains no information about the location of zeros of `H_0`, and therefore cannot by itself imply or refute RH.  In contrast, the positive de Bruijn boundary function `H_t(0)` is absolutely monotone on `t\ge0` (all derivatives are positive integrals) and is unbounded in the direction used in (2.11).

---

## 3. Forward fractional heat semigroups and the zero-free Gaussian test

For `0<s<1`, `S_s(t)=e^{-tA^s}` has the positive symmetric `2s`-stable density `k_{t,s}`:

\[
k_{t,s}(x)=\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}e^{-t|\xi|^{2s}}\,d\xi,
\qquad
S_s(t)f=k_{t,s}*f .
\tag{3.1}
\]
Equivalently, by Bochner subordination, if `\mu_{t,s}` is the `s`-stable subordinator with
`\int_0^\infty e^{-\lambda r}\,\mu_{t,s}(dr)=e^{-t\lambda^s}`, then
\[
e^{-t|\xi|^{2s}}=\int_0^\infty e^{-r\xi^2}\,\mu_{t,s}(dr),\qquad
k_{t,s}(x)=\int_0^\infty (4\pi r)^{-1/2}e^{-x^2/(4r)}\,\mu_{t,s}(dr),
\tag{3.1b}
\]
so the fractional heat kernel is an exact mixture of centered Gaussian kernels.  For `0<s<1`, `\mu_{t,s}` is a probability law supported on `(0,\infty)`, so the mixture is again a probability density.

We record the standard facts.

**Lemma 3.1 (stable kernel).**  Let `0<s<1`, `t>0`.  Then:

(i) `k_{t,s}>0`, `k_{t,s}` is even, `\int_{\mathbb R}k_{t,s}=1`, and `k_{t,s}` is `C^\infty`.

(ii) There is `C=C(s,t)>0` such that
\[
k_{t,s}(x)\le C(1+|x|)^{-1-2s}\qquad(x\in\mathbb R).
\tag{3.2}
\]

(iii) As `|x|\to\infty`,
\[
k_{t,s}(x)\sim \frac{t\,\Gamma(1+2s)\sin(\pi s)}{\pi}\,|x|^{-1-2s}.
\tag{3.3}
\]

*Proof sketch.*  Positivity/normalization are the spectral representation of the symmetric `2s`-stable Lévy law (`0<2s<2`).  Smoothness follows from `e^{-t|\xi|^{2s}}\in L^1(\mathbb R)`, and (3.2) from (3.3) and continuity on compact sets.  For (3.3), write
\[
k_{t,s}(x)=\frac1\pi\int_0^\infty e^{-t\xi^{2s}}\cos(x\xi)\,d\xi
 =\frac1{\pi x}\int_0^\infty e^{-t(\eta/x)^{2s}}\cos\eta\,d\eta .
\]
Subtracting the distributionally zero integral `\int_0^\infty\cos\eta\,d\eta` and using the analytic continuation
`\int_0^\infty \eta^{2s}\cos\eta\,d\eta
 =\Gamma(1+2s)\cos(\pi(1+2s)/2)
 =-\Gamma(1+2s)\sin(\pi s)`
gives, by the standard Fourier Tauberian/Watson lemma,
\[
k_{t,s}(x)\sim
 -\frac{t x^{-2s}}{\pi x}\Gamma(1+2s)\cos\!\left(\frac{\pi(1+2s)}2\right)
 =\frac{t\Gamma(1+2s)\sin(\pi s)}{\pi x^{1+2s}},
\]
which is (3.3).  ∎

We now test `S_s(t)` on the simplest zero-free Laguerre--Pólya function `f_a(z)=e^{-az²}`, `a>0`.  Recall that the Laguerre--Pólya class `\mathcal{LP}` consists of entire functions that are uniform limits on compact subsets of `\mathbb C` of real-rooted polynomials (times real constants); zero-free Gaussians `e^{-az²}` belong to `\mathcal{LP}` (limit of `(1-az²/n)^n`).

**Theorem 3.2 (non-real zeros for `0<s<1`).**  Let `0<s<1`, `t>0`, `a>0`.  Define
\[
g(z)=\bigl(S_s(t)e^{-a(\cdot)^2}\bigr)(z)
 =\int_{\mathbb R}k_{t,s}(y)e^{-a(z-y)^2}\,dy,\qquad z\in\mathbb C.
\tag{3.4}
\]
Then `g` is entire, has order at most `2`, is strictly positive on `ℝ`, satisfies
\[
g(x)\sim \frac{t\,\Gamma(1+2s)\sin(\pi s)}{\sqrt{\pi a}}\,
 |x|^{-1-2s}
\qquad(|x|\to\infty),
\tag{3.5}
\]
and therefore has at least one zero.  Every zero is non-real.  In particular,
`S_s(t)` does not map `\mathcal{LP}` into `\mathcal{LP}` for any `0<s<1`.

*Proof.*  Since `|e^{-a(z-y)^2}|=e^{-a((\operatorname{Re}z-y)^2-(\operatorname{Im}z)^2)}
 =e^{a(\operatorname{Im}z)^2}e^{-a(\operatorname{Re}z-y)^2}` and by (3.2), dominated convergence gives analyticity of `g` and the bound
`M_g(r)\le C e^{a r²}`, hence order at most `2`.

For `x∈ℝ`, the integrand is positive, so `g(x)>0`.  To prove (3.5), assume `x>0` first and write, with `u=x-y`:
\[
g(x)=\int_{\mathbb R}k_{t,s}(x-u)e^{-a u²}\,du.
\]
On `|u|\le x/2`, `(x-u)^{-1-2s}/x^{-1-2s}=(1-u/x)^{-1-2s}` is bounded and tends to `1`, so
\[
x^{1+2s}\int_{|u|\le x/2}k_{t,s}(x-u)e^{-au²}\,du
 \longrightarrow C_{s,t}\int_{\mathbb R}e^{-au²}\,du
\]
by (3.3) and dominated convergence.  On `|u|>x/2`, split at `u=3x/2`.  For `x/2<u<3x/2`, the Gaussian is at most `e^{-ax²/4}` while `k_{t,s}` is bounded, so the contribution is `O(xe^{-ax²/4})`.  For `u>3x/2`, `k_{t,s}(x-u)\le C(1+|x-u|)^{-1-2s}` and the Gaussian is integrable with exponential decay; the same estimate holds for `u<-x/2`.  Thus
\[
g(x)\sim C_{s,t}x^{-1-2s}\int_{\mathbb R}e^{-au²}\,du
=C_{s,t}\sqrt{\frac{\pi}{a}}\,x^{-1-2s},
\qquad C_{s,t}=\frac{t\Gamma(1+2s)\sin(\pi s)}{\pi},
\]
which is (3.5).  The case `x<0` is symmetric.

Suppose now that `g` has no zero.  Since `g` is entire of finite order at most `2` and zero-free, Hadamard's factorization theorem gives `g(z)=e^{P(z)}` with `P` a polynomial of degree at most `2`.  Then for real `x`,
\[
\operatorname{Re}P(x)=\log g(x)\sim -(1+2s)\log|x|+\text{const},
\]
which is impossible for a polynomial of degree `0,1`, or `2`.  Hence `g` has a zero; since `g(x)>0` on `ℝ`, every zero is non-real.  ∎

**Remark 3.3 (the endpoint `s=1` and polynomial failure).**  At `s=1`, `S_1(t)=e^{t\partial_z²}` and
\[
S_1(t)e^{-az²}=\frac{1}{\sqrt{1+4at}}\,
 e^{-az²/(1+4at)},
\tag{3.6}
\]
which is again a zero-free Gaussian, so the Gaussian test no longer produces a non-real zero.  However `S_1(t)` does not preserve all of `\mathcal{LP}`: for `t>0`,
\[
S_1(t)(z²)=z²+2t,
\tag{3.7}
\]
whose zeros `±i\sqrt{2t}` are non-real.  Thus no forward Gaussian semigroup preserves the full Laguerre--Pólya class.

**Proposition 3.4 (integer orders `s=m≥2`).**  For every integer `m≥2` and `t>0`, `S_m(t)=e^{-t(-\partial_z²)^m}` fails to preserve real-rootedness of polynomials.  Explicitly, for `m=2` and
`P(z)=z^4-5z²+4=(z²-1)(z²-4)`,
\[
S_2(1/4)P(z)=P(z)-\frac14P^{(4)}(z)=z^4-5z²-2,
\tag{3.8}
\]
which has only two real zeros and two purely imaginary zeros.

*Proof.*  `A=-∂²`, so `A^m=(-1)^m∂^{2m}`.  On a polynomial of degree `2m`, `e^{-tA^m}P=P-tA^mP` because `(A^m)^2P=0`.  For `m=2`, `P^{(4)}=24`, giving (3.8).  For general `m`, choose a monic polynomial `P_m` of degree `2m` with `2m` simple real zeros.  Then
`S_m(t)P_m=P_m-t(-1)^m(2m)!`.  For large `t`, when `m` is odd this is a monic positive polynomial on `ℝ` shifted up above all its critical values, hence has no real zeros; when `m` is even, it is shifted below all its positive local maxima, so cannot have `2m` real zeros.  ∎

The cases `s>1` non-integer are not needed for the main threshold `s=1`; the stable-kernel argument above covers all `0<s<1`.

**Proposition 3.5 (sharp Pólya-frequency threshold among fractional heat kernels).**  For `s>0`, `t>0`, let `K_{t,s}` denote the convolution kernel of `S_s(t)` whenever it is a nonnegative measure.

(i) For `0<s<1`, `K_{t,s}=k_{t,s}` is not `PF_2`, hence not `PF_\infty`.

(ii) For `s>1`, `K_{t,s}` is not nonnegative (so it is not even `PF_1`).

(iii) For `s=1`, `K_{t,1}` is the Gaussian kernel and is `PF_\infty`.

Consequently `s=1` is the unique positive order for which the forward fractional heat semigroup has a `PF_\infty` kernel.

*Proof.*  A positive `C^2` translation kernel `K(x-y)` is `PF_2` only if `\log K` is concave.  Indeed, in the `2\times2` minor inequality, take `x_1=t-\varepsilon`, `x_2=t+\varepsilon`, `y_1=-\varepsilon`, `y_2=\varepsilon` (or equivalently `u=v=\varepsilon` in
`\det(K(x_i-y_j))\ge0`); this gives
\[
K(t)^2\ge K(t-\varepsilon)K(t+\varepsilon),
\]
which is midpoint log-concavity.

Now let `0<s<1` and put `g(x)=\log k_{t,s}(x)` for `x>0`.  By (3.3),
`g(x)=-(1+2s)\log x+O(1)\to-\infty` and `g(x+1)-g(x)\to0`.  If `g` were concave, `g'` would be nonincreasing.  By the mean value theorem there are `\xi_n\to\infty` with `g'(\xi_n)=g(n+1)-g(n)\to0`; monotonicity would force `g'(x)\ge0` for every fixed `x`, contradicting `g(x)\to-\infty`.  Hence `k_{t,s}` is not `PF_2`.

For `s>1`, Schoenberg's characterization of positive-definite powers says that `e^{-t|\xi|^{2s}}` is a characteristic function of a nonnegative measure for all `t>0` only when `2s\le2`; for `2s>2` it is not positive definite, so its inverse Fourier transform is not a nonnegative measure.  At `s=1`, `K_{t,1}(x)=(4\pi t)^{-1/2}e^{-x^2/(4t)}` is a Gaussian; the bilateral Laplace transform `e^{t s^2}` is of the Schoenberg/Laguerre--Pólya form, so the Gaussian kernel is `PF_\infty`.  ∎

---

## 4. Fractional Caputo flows and the Pólya--Schur obstruction

Let `0<β≤1`, `t>0`, and put

\[
\varphi_\beta(z)=E_\beta(-t^\beta z²),\qquad z\in\mathbb C.
\tag{4.1}
\]

This is the differential symbol of the Caputo de Bruijn operator at fixed `t`: indeed
\[
\varphi_\beta(D)=\sum_{n=0}^{\infty}\frac{(-t^\beta)^n}{\Gamma(1+\beta n)}D^{2n},
\tag{4.2}
\]
and on a Fourier mode `e^{i\xi z}`,
\[
\varphi_\beta(D)e^{i\xi z}
 =\sum_{n=0}^{\infty}\frac{(-t^\beta)^n}{\Gamma(1+\beta n)}(i\xi)^{2n}e^{i\xi z}
 =E_\beta(t^\beta\xi²)e^{i\xi z}.
\tag{4.3}
\]
Thus `C_\beta(t,z)` is the natural Caputo action, and on polynomials (4.2) is a finite sum.

Recall that a real polynomial is *hyperbolic* if all its zeros are real, and `\mathcal{HP}` denotes the set of real hyperbolic polynomials.

**Theorem 4.1 (sharp Caputo order threshold for universal hyperbolicity preservation).**

(i) For every `0<β<1`, the entire function `φ_\beta` has order `2/β>2`.  Consequently `φ_\beta\notin\mathcal{LP}`.  By the Pólya--Schur theorem, there exists a real hyperbolic polynomial `P` such that `φ_\beta(D)P` is not hyperbolic.  Hence the Caputo de Bruijn flow of order `β` cannot preserve real-rootedness universally on polynomials.

(ii) At `β=1`, `φ_1(z)=e^{-tz²}\in\mathcal{LP}`, and `φ_1(D)=e^{-tD²}` preserves `\mathcal{HP}` by Hermite--Poulain.  The value `β=1` is therefore the sharp endpoint.

*Proof.*  (i) For `r>0`,
\[
\varphi_\beta(ir)=E_\beta(t^\beta r²).
\]
Set `X=t^\beta r²`.  Since all Taylor coefficients of `E_\beta` are positive, choose `n=\lfloor X^{1/\beta}\rfloor` and use Stirling's formula:
\[
\log E_\beta(X)\ge n\log X-\log\Gamma(1+\beta n)
 \ge c\,X^{1/\beta}\qquad(X\ge X_0)
\]
for some `c>0`.  Hence `\log M_{\varphi_\beta}(r)\ge c\,t\,r^{2/\beta}` for large `r`, so the entire order of `φ_\beta` is at least `2/β>2`.  (It is at most `2/β` from the standard growth estimate `M_{E_\beta}(R)\le C_\varepsilon e^{R^{1/\beta+\varepsilon}}`.)  Every entire function in `\mathcal{LP}` has order at most `2` (Hadamard factorization), so `φ_\beta\notin\mathcal{LP}`.

The Pólya--Schur theorem states that a real entire function `φ` belongs to `\mathcal{LP}` if and only if the differential operator `φ(D)` maps every real hyperbolic polynomial to a real hyperbolic polynomial.  Since `φ_\beta\notin\mathcal{LP}`, there is a `P\in\mathcal{HP}` with `φ_\beta(D)P\notin\mathcal{HP}`.

(ii) At `β=1`, `φ_1(z)=E_1(-tz²)=e^{-tz²}`, a Gaussian.  It is a limit on compacts of `(1-tz²/n)^n`, which have real zeros, so `φ_1\in\mathcal{LP}`.  Hermite--Poulain (the easy direction of Pólya--Schur) then gives preservation of `\mathcal{HP}`.  ∎

**Example 4.2 (explicit degree-8 Caputo counterexample at `β=1/2`, `t=1`).**
Let
\[
P_8(z)=\prod_{k=1}^{4}(z²-k²)=z^8-30z^6+273z^4-820z²+576.
\tag{4.4}
\]
All eight zeros are real.  Since
\[
\frac{(-1)^n}{\Gamma(1+n/2)}\quad(n=0,1,2,3,4)
 =1,\ -\frac2{\sqrt\pi},\ 1,\ -\frac4{3\sqrt\pi},\ \frac12,
\]
the finite Caputo operator gives
\[
\begin{aligned}
Q(z)&=\varphi_{1/2}(D)P_8(z)\\
 &=P_8(z)-\frac2{\sqrt\pi}P_8''(z)+P_8^{(4)}(z)
 -\frac4{3\sqrt\pi}P_8^{(6)}(z)+\frac12P_8^{(8)}(z).
\end{aligned}
\tag{4.5}
\]
A direct computation (checked in `verify.py`) yields the roots
\[
\pm1.33451392865\ldots,\qquad \pm3.98044004175\ldots,\qquad
\pm6.24053255332\ldots\pm1.07798193225\ldots i,
\]
so `Q` has four non-real zeros.  This is an explicit numerical instance of Theorem 4.1; the theorem itself proves existence for every `0<β<1` without relying on this numerical example.

**Remark 4.3 (why Caputo, not forward heat, is the right comparison).**  The classical de Bruijn flow is `e^{tA}=e^{-tD²}`, whose symbol `e^{-tz²}` is a Gaussian in `\mathcal{LP}`; this is exactly the case `β=1` of `φ_\beta`.  For `0<β<1`, the Mittag--Leffler symbol has order `2/β>2` and leaves `\mathcal{LP}` behind.  This is a concrete analytic reason why fractionalizing the *time* derivative of the de Bruijn equation destroys the universal real-zero-preservation mechanism.

---

## 5. Exact RH criteria and finite-data obstructions

### 5.1 Hurwitz criteria from fractional flows

**Corollary 5.1 (one-way exact criteria).**  Let `β∈(0,1]` and `s>0`.  For `t≥0` set
`C_\beta(t,z)=C_\beta(t,z)`, `\mathcal H_s(t,z)` as in (2.1), and `S_s(t)H_0` as in (2.6).

(a) If there exists a sequence `t_n\downarrow0` such that any one of the families
`C_\beta(t_n,\cdot)`, `\mathcal H_s(t_n,\cdot)`, or `S_s(t_n)H_0` has only real zeros, then RH holds.

(b) For `β=1`, `C_1(t,\cdot)=H_t`, and the converse holds:
RH is equivalent to `H_t` having only real zeros for every `t>0` (or for some sequence `t_n\downarrow0`).

(c) For `0<β<1`, the converse cannot be asserted from universal entire-function theory: Theorem 4.1 gives hyperbolic polynomials for which the Caputo operator loses real-rootedness.  Whether the specific function `H_0` under `C_\beta(t)` has only real zeros for small `t>0` (assuming RH) is left open below.

*Proof.*  Each family converges to `H_0` locally uniformly on `ℂ` as `t\downarrow0`: for `C_\beta`, `E_\beta(t^\beta u²)\to1` and is dominated by `E_\beta(u²)` for `0≤t≤1`; for `\mathcal H_s`, `e^{t u^{2s}}\to1` and is dominated by `e^{u^{2s}}`; for `S_s`, `e^{-t u^{2s}}\to1` and is bounded by `1`.  Apply Rouché as in Proposition 1.2.  Part (b) is Proposition 1.2.  ∎

### 5.2 Finite local Taylor data cannot certify real-zeroedness

**Proposition 5.2.**  Fix `N≥1`.  There exists an even real entire function `F` of order at most `1` such that

\[
F^{(k)}(0)=H_0^{(k)}(0)\qquad(0\le k\le N),
\tag{5.1}
\]

but `F` has a non-real zero.  Thus no finite jet of `H_0` at the origin determines whether an even order-`≤1` entire function in the same symmetry class has only real zeros.  This is a no-go statement about finite local data, not a statement that `F` is a zeta function.

*Proof.*  Choose `ζ=a+ib` with `a b\ne0` and `H_0(ζ)\ne0` (possible because zeros of nonconstant entire `H_0` are discrete and the complementary set is dense).  Let `M` be an integer with `2M>N`.  The two complex numbers `ζ^{2M}` and `ζ^{2M+2}=ζ^{2M}ζ²` are linearly independent over `ℝ`, because
\[
\operatorname{Im}\bigl(\overline{ζ^{2M}}ζ^{2M+2}\bigr)
 =|ζ|^{4M}\operatorname{Im}(ζ²)
 =|ζ|^{4M}\cdot2ab\ne0.
\]
Hence there exist real `c,d` such that
\[
c\,ζ^{2M}+d\,ζ^{2M+2}=-H_0(ζ).
\]
Define
\[
F(z)=H_0(z)+c\,z^{2M}+d\,z^{2M+2}.
\]
Then `F` is even and real on `ℝ`, entire of order at most `1`, and `F(ζ)=0` with `ζ\notin\mathbb R`.  Since `2M>N`, all derivatives of `F-H_0` through order `N` vanish at `0`, proving (5.1).  ∎

---

## 6. What fractional calculus contributes, and what it does not

The exact content established above can be summarized as follows.

- **Exact representations.**  The completed xi-function has the exact Fourier representation (1.7); fractional powers of `A=-∂²` on it are represented by the convergent Balakrishnan integral (2.9), and the Caputo de Bruijn flow has the exact Mittag--Leffler representation (2.2) and equation (2.4) with its Riemann--Liouville initial term (2.5).
- **Sharp obstructions.**  The positive de Bruijn direction cannot be used in the Balakrishnan integral because of (2.11).  Forward fractional heat semigroups with `0<s<1` map the zero-free Gaussian out of `\mathcal{LP}` and necessarily create non-real zeros (Theorem 3.2); at `s=1` the Gaussian test survives but polynomial hyperbolicity already fails (Remark 3.3).  For Caputo orders `0<β<1`, the complex symbol has order `2/β>2` and necessarily fails on some hyperbolic polynomial by Pólya--Schur (Theorem 4.1), with `β=1` the sharp endpoint.
- **Exact equivalences.**  RH is equivalent to real-zeroedness of the classical de Bruijn flow `H_t` for all `t>0` or for a sequence `t_n\downarrow0` (Proposition 1.2).  For fractional flows, Hurwitz's theorem gives only the one-way implication: real-zeroedness along `t_n\downarrow0` implies RH (Corollary 5.1).  The reverse direction is not furnished by the fractional operator and is in fact false on the universal class of hyperbolic polynomials for `0<β<1` (Theorem 4.1).
- **Finite data.**  Even matching finitely many Taylor derivatives at a point cannot force real-zeroedness in the even order-`≤1` entire class (Proposition 5.2).

Accordingly, fractional calculus contributes exact flow representations and genuine obstruction theorems, not a proof of RH.  Heuristic statements such as “fractional smoothing makes all xi zeros real” or “a fractional positivity condition is equivalent to RH without extra hypotheses” are contradicted by Theorems 3.2, 4.1, and Proposition 5.2 in the universal model classes.

---

## 7. Open points

1. For the actual `H_0` (not arbitrary hyperbolic polynomials), does RH imply that every Caputo flow `C_\beta(t,\cdot)` (`0<β<1`) has only real zeros for sufficiently small `t>0`?  Theorem 4.1 only shows failure on some hyperbolic polynomials; it does not identify the specific xi-function.
2. For non-integer `s>1`, the forward kernel `k_{t,s}` is not a positive density; a direct real-zero counterexample from the Gaussian test is not covered by Theorem 3.2, and the exact threshold for the full `\mathcal{LP}` class in this range remains to be pinned down.
3. The Balakrishnan representation (2.9) realizes `A^sH_0` through `H_{-t}`; whether its zero distribution carries arithmetic information about the zeros of `H_0` beyond the exact identity is unresolved.
4. The exact growth/oscillation of zeros of `H_t` for negative `t` is governed by the de Bruijn--Newman constant, a deep problem independent of the fractional obstructions here; no claim about it is made.

---

## Appendix: numerical verification

The script `verify.py` and its saved output `verify_output.txt` check:

1. the identity `H_0(z)=ξ(1/2+iz/2)/8` at several real `z` (errors below `10^{-50}` in 50-digit arithmetic);
2. the scalar Balakrishnan identity `\int_0^\infty(e^{-y}-1)y^{-1-s}dy=\Gamma(-s)` and rapid growth of `H_t(0)` in the positive direction;
3. for `s=1/2,t=a=1`, a non-real zero
   `z=2.04192432630\ldots+2.18501929049\ldots i`
   of the forward stable-semigroup image of `e^{-z²}`;
4. the explicit Caputo degree-8 polynomial (4.5), whose roots include four non-real zeros;
5. the Mittag--Leffler identity used in (2.4).

These computations corroborate the proofs; they are not used as substitutes for any theorem.
