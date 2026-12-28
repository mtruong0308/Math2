# Fractional Kaluza–Klein thermal cosmology: exact high-temperature equation of state, two-sided bounds, and a sharp acceleration threshold

**Member:** `m1`  
**Swarm:** `smy59k4c7`  
**Direction:** `d6` (fractional KK cosmology)  
**Status:** one narrow, self-contained theorem package with full proofs, explicit constants, and deterministic symbolic/numerical verification (`verify.py`, saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result in one paragraph

Consider a four-dimensional spatially flat FLRW universe filled by a thermalized tower of real bosonic Kaluza–Klein (KK) modes whose fractional internal operator gives the mass spectrum
\[
m_n^2=\Lambda^2|n|^{2s},\qquad n\in\mathbb Z,\qquad \Lambda>0,\qquad s>0,
\]
with $m_0=0$ and one real bosonic degree of freedom per mode. We prove:

1. **Exact all-temperature bounds.** With the exact single-mode Bose–Einstein energy density and pressure, and with the explicit constants
   \[
   I_s:=\frac{\Gamma\!\left(\frac1{2s}\right)\Gamma\!\left(4+\frac1s\right)\zeta\!\left(4+\frac1s\right)}
   {8\pi^{3/2}s\,\Gamma\!\left(\frac32+\frac1{2s}\right)}>0,
   \qquad
   J_s:=\frac{s}{3s+1}I_s,
   \]
   the exact tower sums $\rho_s(T),P_s(T)$ obey, for every $T>0$,
   \[
   \left|\rho_s(T)-2I_s\Lambda^{-1/s}T^{4+1/s}\right|\le \frac{\pi^2}{30}T^4,
   \]
   \[
   \left|P_s(T)-2J_s\Lambda^{-1/s}T^{4+1/s}\right|\le \frac{\pi^2}{90}T^4.
   \]
   Both bounds are proved with a monotone Riemann-sum lemma; the constants are lowered to one-dimensional beta/gamma/zeta integrals.
2. **Exact fractional KK equation of state in the high-temperature scaling limit** $T/\Lambda\to\infty$:
   \[
   w_s:=\lim_{T/\Lambda\to\infty}\frac{P_s(T)}{\rho_s(T)}
   =\frac{J_s}{I_s}=\frac{s}{3s+1}\in\left(0,\frac13\right),
   \]
   strictly increasing from $0$ (dust-like as $s\to0^+$) to $1/3$ (four-dimensional radiation as $s\to\infty$), with $w_1=1/4$, the standard five-dimensional KK-gas value $p=\rho/4$. Explicit $O(N^{-1})$ error bounds hold with $N=(T/\Lambda)^{1/s}$.
3. **Cosmological scaling and no-go.** In standard flat FLRW cosmology, if the KK gas dominates and is adiabatic in the high-temperature regime, then
   \[
   s_s(T)=( \rho_s+P_s)/T\sim 2(I_s+J_s)\Lambda^{-1/s}T^{3+1/s},
   \]
   \[
   T(a)\sim T_0\left(\frac{a_0}{a}\right)^{\frac{3s}{3s+1}},
   \qquad
   a(t)\sim C\,t^{p_s},
   \qquad
   p_s=\frac{2(3s+1)}{3(4s+1)}.
   \]
   The limiting deceleration parameter is
   \[
   q_s:=-\frac{a\ddot a}{\dot a^2}\Big|_{\rm lim}
   =\frac{1+3w_s}{2}=\frac{6s+1}{2(3s+1)}\in\left(\frac12,1\right),
   \]
   strictly increasing in $s$. Hence the fractional KK gas alone **never accelerates** for any $s>0$. Adding a cosmological constant of energy density $\rho_{\rm cc}$ produces acceleration iff
   \[
   \frac{\rho_{\rm cc}}{\rho_s(T)}>\frac{6s+1}{2(3s+1)}=q_s,
   \]
   a sharp threshold increasing from $1/2$ to $1$.
4. **Sharp threshold in a power-law fractional Friedmann model.** If standard gravity is replaced, as a controlled phenomenological deformation, by
   \[
   H^{2\alpha}=\mu^{2\alpha-2}\frac{\rho}{3M_P^2},\qquad \alpha>0,
   \]
   with a fixed scale $\mu$ (recovering standard Friedmann at $\alpha=1$), then in the same scaling regime
   \[
   a(t)\sim C_\alpha t^{p_{s,\alpha}},\qquad
   p_{s,\alpha}=\frac{2\alpha(3s+1)}{3(4s+1)}.
   \]
   Acceleration occurs iff
   \[
   \alpha>\alpha_c(s):=\frac{3(4s+1)}{2(3s+1)},
   \]
   where $\alpha_c$ is strictly increasing with limits $3/2$ at $s\to0^+$ and $2$ at $s\to\infty$. Equivalently, for finite $s>0$:
   - $0<\alpha\le 3/2$: no acceleration for any $s>0$;
   - $3/2<\alpha<2$: acceleration iff $0<s<s_c(\alpha):=\dfrac{2\alpha-3}{12-6\alpha}$;
   - $\alpha\ge2$: acceleration for every finite $s>0$.

All constants are explicit; no numerical fit, no conjectural input, and no literature-priority claim are used.

---

## 1. Model, conventions, and scope

We work in natural units $\hbar=c=k_B=1$, with metric signature $(-,+,+,+)$ and a spatially flat FLRW line element
\[
ds^2=-dt^2+a(t)^2d\mathbf x^2.
\]

### 1.1 Fractional spectral KK tower

On the circle $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, the spectral fractional Laplacian $A_{2s}=|D|^{2s}$ has eigenvalues $|n|^{2s}$ on $e_n(\theta)=e^{in\theta}$ (the archived spectral-theory volume uses the same definition with general order $\alpha$; here $\alpha=2s$). Promoting the internal eigenvalue to a four-dimensional mass term with a dimensionful scale absorbed into $\Lambda>0$ gives the tower
\[
m_n=\Lambda |n|^s,\qquad n\in\mathbb Z,
\tag{1.1}
\]
so $m_{-n}=m_n$, $m_n^2=\Lambda^2|n|^{2s}$, and the zero mode $n=0$ is massless. We take one real bosonic degree of freedom for each $n$. For $s=1$ this is the ordinary circle KK tower with spacing $\Lambda$; for general $s$ it is the fractional spectral tower.

The model studied below is a fixed-radius KK compactification with a stabilized internal radius (so $\Lambda$ is constant). We do not include the radion, the massive graviton tower, interactions, or a backreaction of the tower on the internal geometry.

### 1.2 Single-mode thermodynamics

For a real bosonic mode of mass $m\ge0$ in four-dimensional Minkowski space at temperature $T>0$,
\[
\rho_m(T)=\frac{1}{2\pi^2}\int_0^\infty
\frac{k^2\sqrt{k^2+m^2}}{e^{\sqrt{k^2+m^2}/T}-1}\,dk,
\tag{1.2}
\]
\[
P_m(T)=\frac{1}{6\pi^2}\int_0^\infty
\frac{k^4}{\sqrt{k^2+m^2}}\,
\frac{dk}{e^{\sqrt{k^2+m^2}/T}-1}.
\tag{1.3}
\]
These are the standard Bose–Einstein energy density and pressure; (1.3) follows by integrating the standard pressure integral $-\frac{T}{2\pi^2}\int k^2\log(1-e^{-E/T})dk$ by parts. Introduce the dimensionless functions
\[
g_E(y):=\frac{1}{2\pi^2}\int_0^\infty
\frac{x^2\sqrt{x^2+y^2}}{e^{\sqrt{x^2+y^2}}-1}\,dx,
\qquad
g_P(y):=\frac{1}{6\pi^2}\int_0^\infty
\frac{x^4}{\sqrt{x^2+y^2}}\,
\frac{dx}{e^{\sqrt{x^2+y^2}}-1},
\tag{1.4}
\]
so that
\[
\rho_m(T)=T^4 g_E(m/T),\qquad P_m(T)=T^4 g_P(m/T).
\tag{1.5}
\]
The exact thermodynamic identity
\[
\rho_m(T)=T\frac{\partial P_m}{\partial T}-P_m
\tag{1.6}
\]
holds mode by mode (it is the standard relation $\rho=T\partial_T P-P$ for a gas at zero chemical potential).

The full tower sums are
\[
\rho_s(T):=\sum_{n\in\mathbb Z}\rho_{m_n}(T),\qquad
P_s(T):=\sum_{n\in\mathbb Z}P_{m_n}(T).
\tag{1.7}
\]
Absolute convergence is proved below (the summands decay exponentially in $|n|^s$).

### 1.3 Definitions of entropy and adiabaticity

We define the entropy density of the tower by
\[
s_s(T):=\frac{\rho_s(T)+P_s(T)}{T}.
\tag{1.8}
\]
In the cosmological part, local thermal equilibrium and absence of entropy transfer are expressed by
\[
\frac{d}{dt}\bigl(s_s(T(t))\,a(t)^3\bigr)=0.
\tag{1.9}
\]
This is the standard adiabaticity condition; it is part of the model assumptions in Section 4.

---

## 2. Single-mode integrals and their exact evaluation

### Lemma 2.1 (positivity, monotonicity, values at zero)

The functions $g_E,g_P$ of (1.4) are positive, strictly decreasing on $[0,\infty)$, and satisfy
\[
g_E(0)=\frac{\pi^2}{30},\qquad g_P(0)=\frac{\pi^2}{90}.
\tag{2.1}
\]
Moreover both decay exponentially: there is a constant $C>0$ such that
\[
0<g_E(y),g_P(y)\le C(1+y^3)e^{-y/\sqrt2}\qquad(y\ge1).
\tag{2.2}
\]

**Proof.**

*Energy density.* Put $E=\sqrt{x^2+y^2}$ and
$h(E):=E/(e^E-1)$. For $E>0$,
\[
h'(E)=\frac{e^E(1-E)-1}{(e^E-1)^2}<0.
\]
Indeed, for $0<E\le1$, $\varphi(E):=(1-E)e^E$ satisfies $\varphi(0)=1$ and $\varphi'(E)=-Ee^E<0$, so $(1-E)e^E<1$; for $E>1$ the numerator is negative. Hence $h$ is strictly decreasing. Since $E=\sqrt{x^2+y^2}$ increases with $y$ at fixed $x$, the integrand in $g_E(y)$ decreases strictly pointwise, and (with positive measure) $g_E$ is strictly decreasing.

*Pressure.* Use the geometric series $1/(e^E-1)=\sum_{j=1}^\infty e^{-jE}$ for $E>0$:
\[
g_P(y)=\frac{1}{6\pi^2}\sum_{j=1}^\infty
\int_0^\infty \frac{x^4}{E}\,e^{-jE}\,dx.
\]
For each fixed $x>0$ and $j\ge1$, the function $E\mapsto E^{-1}e^{-jE}$ is strictly decreasing on $(0,\infty)$, and $E$ increases with $y$, so every term decreases strictly with $y$. The series is absolutely convergent and positive, so monotone convergence gives strict decrease of $g_P$.

*Values at zero.* At $y=0$, with $E=x$,
\[
g_E(0)=\frac{1}{2\pi^2}\int_0^\infty\frac{x^3}{e^x-1}\,dx
=\frac{\Gamma(4)\zeta(4)}{2\pi^2}
=\frac{6\cdot(\pi^4/90)}{2\pi^2}=\frac{\pi^2}{30},
\]
\[
g_P(0)=\frac{1}{6\pi^2}\int_0^\infty\frac{x^3}{e^x-1}\,dx
=\frac{\Gamma(4)\zeta(4)}{6\pi^2}
=\frac{\pi^2}{90}.
\]

*Exponential decay.* For $y\ge1$, $E\ge\max(x,y)\ge1$ and
$1/(e^E-1)\le 2e^{-E}$ (since $1-e^{-E}\ge1/2$ for $E\ge1$). Using $\sqrt{x^2+y^2}\ge(x+y)/\sqrt2$,
\[
g_E(y)\le \frac{1}{\pi^2}\int_0^\infty x^2(x+y)e^{-x/\sqrt2}e^{-y/\sqrt2}\,dx
=O\bigl((1+y^3)e^{-y/\sqrt2}\bigr),
\]
and the same estimate with $x^4/E\le x^4/y$ gives the bound for $g_P$. $\square$

### Lemma 2.2 (the exact integrals $I_s$ and $J_s$)

For every $s>0$, the functions $y\mapsto g_E(y^s)$ and $y\mapsto g_P(y^s)$ are integrable on $[0,\infty)$, and
\[
I_s:=\int_0^\infty g_E(y^s)\,dy
=\frac{\Gamma\!\left(\frac1{2s}\right)\Gamma\!\left(4+\frac1s\right)\zeta\!\left(4+\frac1s\right)}
{8\pi^{3/2}s\,\Gamma\!\left(\frac32+\frac1{2s}\right)}>0,
\tag{2.3}
\]
\[
J_s:=\int_0^\infty g_P(y^s)\,dy
=\frac{s}{3s+1}\,I_s.
\tag{2.4}
\]

**Proof.** Integrability follows from Lemma 2.1: near $0$ the integrands are continuous (bounded by $g(0)$), and at infinity $g(y^s)$ decays exponentially in $y^s$, hence faster than any power.

For $I_s$, substitute $u=y^s$:
\[
y=u^{1/s},\qquad dy=\frac1s u^{1/s-1}du.
\]
Then, using (1.4) and Tonelli's theorem (the integrand is positive),
\[
I_s=\frac{1}{2\pi^2 s}\int_0^\infty du\,u^{1/s-1}
\int_0^\infty dx\,\frac{x^2\sqrt{x^2+u^2}}{e^{\sqrt{x^2+u^2}}-1}.
\]
Use polar coordinates $x=E\cos\theta$, $u=E\sin\theta$, with $E\ge0$ and $\theta\in[0,\pi/2]$; then $dx\,du=E\,dE\,d\theta$ and $\sqrt{x^2+u^2}=E$. The integrand becomes
\[
(E\sin\theta)^{1/s-1}(E\cos\theta)^2 E \cdot E
=E^{1/s+3}\sin^{1/s-1}\theta\,\cos^2\theta .
\]
Therefore
\[
I_s=\frac{1}{2\pi^2 s}
\left(\int_0^\infty\frac{E^{1/s+3}}{e^E-1}\,dE\right)
\left(\int_0^{\pi/2}\sin^{1/s-1}\theta\,\cos^2\theta\,d\theta\right).
\]
The radial integral is $\Gamma(4+1/s)\zeta(4+1/s)$. The angular integral is
\[
\frac12 B\!\left(\frac1{2s},\frac32\right)
=\frac{\sqrt\pi}{4}\frac{\Gamma\!\left(\frac1{2s}\right)}
{\Gamma\!\left(\frac32+\frac1{2s}\right)}.
\]
Multiplying gives (2.3).

For $J_s$, the same substitution and polar coordinates give
\[
J_s=\frac{1}{6\pi^2 s}
\left(\int_0^\infty\frac{E^{1/s+3}}{e^E-1}\,dE\right)
\left(\int_0^{\pi/2}\sin^{1/s-1}\theta\,\cos^4\theta\,d\theta\right),
\]
where the angular integral is
\[
\frac12 B\!\left(\frac1{2s},\frac52\right)
=\frac{3\sqrt\pi}{8}\frac{\Gamma\!\left(\frac1{2s}\right)}
{\Gamma\!\left(\frac52+\frac1{2s}\right)}.
\]
Dividing by (2.3) yields
\[
\frac{J_s}{I_s}
=\frac{1/6}{1/2}\cdot\frac{3}{2}\cdot
\frac{\Gamma\!\left(\frac32+\frac1{2s}\right)}
{\Gamma\!\left(\frac52+\frac1{2s}\right)}
=\frac{1}{2}\cdot\frac{1}{\frac1{2s}+\frac32}
=\frac{s}{3s+1}.
\]
This proves (2.4). $\square$

**Remark 2.3 (classical checks).** At $s=1$,
\[
I_1=\frac{\Gamma(1/2)\Gamma(5)\zeta(5)}{8\pi^{3/2}\Gamma(2)}
=\frac{\sqrt\pi\cdot24\zeta(5)}{8\pi^{3/2}}
=\frac{3\zeta(5)}{\pi},
\qquad
J_1=\frac{1}{4}I_1=\frac{3\zeta(5)}{4\pi}.
\tag{2.5}
\]
For $\Lambda=1/R$, the leading energy density is
$2I_1\Lambda^{-1}T^5=6\zeta(5)RT^5/\pi$.
The five-dimensional blackbody energy density of one real bosonic degree of freedom is
\[
\rho_5(T)=\frac{1}{(2\pi)^4}\int_{\mathbb R^4}\frac{k}{e^{k/T}-1}\,d^4k
=\frac{3\zeta(5)}{\pi^2}T^5,
\]
and multiplication by the internal circumference $2\pi R$ gives exactly
$2\pi R\,\rho_5(T)=6\zeta(5)RT^5/\pi$. The pressure at $s=1$ satisfies $J_1/I_1=1/4$, matching $p_5=\rho_5/4$, the equation of state used in the archived five-dimensional KK-gas discussion. Thus the $s=1$ case reproduces the standard KK gas, while (2.3)–(2.4) give the fractional generalization.

---

## 3. Exact tower thermodynamics and two-sided bounds

### 3.1 Exact sum representation

Set
\[
N:=N_s(T):=\left(\frac{T}{\Lambda}\right)^{1/s}.
\tag{3.1}
\]
Since $m_n/T=\Lambda|n|^s/T=(|n|/N)^s$, equations (1.5) and (1.7) give
\[
\rho_s(T)=T^4\left[
g_E(0)+2\sum_{n=1}^\infty g_E\!\left((n/N)^s\right)\right],
\tag{3.2}
\]
\[
P_s(T)=T^4\left[
g_P(0)+2\sum_{n=1}^\infty g_P\!\left((n/N)^s\right)\right].
\tag{3.3}
\]
The series converge absolutely by Lemma 2.1. Define
\[
F_{E,s}(y):=g_E(y^s),\qquad F_{P,s}(y):=g_P(y^s),\qquad y\ge0.
\tag{3.4}
\]
Both are positive, strictly decreasing and integrable on $[0,\infty)$, with
\[
\int_0^\infty F_{E,s}(y)\,dy=I_s,\qquad
\int_0^\infty F_{P,s}(y)\,dy=J_s,
\]
by Lemma 2.2.

### Lemma 3.1 (monotone Riemann-sum bound)

Let $F:[0,\infty)\to[0,\infty)$ be decreasing and integrable on $[0,\infty)$. Then for every $N>0$,
\[
N\int_0^\infty F(y)\,dy-F(0)
\le \sum_{n=1}^\infty F\!\left(\frac nN\right)
\le N\int_0^\infty F(y)\,dy.
\tag{3.5}
\]

**Proof.** For each $n\ge1$ and $y\in[(n-1)/N,n/N]$ one has $y\le n/N$, hence $F(y)\ge F(n/N)$ and
\[
\frac1N F\!\left(\frac nN\right)\le \int_{(n-1)/N}^{n/N}F(y)\,dy.
\]
Summing over $n\ge1$ gives the upper bound in (3.5). Similarly, for $y\in[n/N,(n+1)/N]$ one has $y\ge n/N$, hence $F(y)\le F(n/N)$ and
\[
\frac1N F\!\left(\frac nN\right)\ge \int_{n/N}^{(n+1)/N}F(y)\,dy.
\]
Summing over $n\ge1$ gives
\[
\frac1N\sum_{n=1}^\infty F\!\left(\frac nN\right)
\ge \int_{1/N}^\infty F(y)\,dy
\ge \int_0^\infty F(y)\,dy-\frac{F(0)}{N},
\]
because $0\le F(y)\le F(0)$ on $[0,1/N]$. Multiplying by $N$ gives the lower bound. $\square$

### Theorem 3.2 (exact all-temperature two-sided bounds)

For every $s>0$, $\Lambda>0$, and $T>0$, with $I_s,J_s$ from (2.3)–(2.4),
\[
\boxed{\;
2I_s\Lambda^{-1/s}T^{4+1/s}-\frac{\pi^2}{30}T^4
\le \rho_s(T)\le
2I_s\Lambda^{-1/s}T^{4+1/s}+\frac{\pi^2}{30}T^4
\;}
\tag{3.6}
\]
and
\[
\boxed{\;
2J_s\Lambda^{-1/s}T^{4+1/s}-\frac{\pi^2}{90}T^4
\le P_s(T)\le
2J_s\Lambda^{-1/s}T^{4+1/s}+\frac{\pi^2}{90}T^4.
\;}
\tag{3.7}
\]
Equivalently,
\[
\left|\rho_s(T)-2I_s\Lambda^{-1/s}T^{4+1/s}\right|\le \frac{\pi^2}{30}T^4,
\quad
\left|P_s(T)-2J_s\Lambda^{-1/s}T^{4+1/s}\right|\le \frac{\pi^2}{90}T^4.
\tag{3.8}
\]

**Proof.** Apply Lemma 3.1 to $F=F_{E,s}$ and $F=F_{P,s}$ with the same $N=(T/\Lambda)^{1/s}$. Since $F_{E,s}(0)=g_E(0)=\pi^2/30$ and $F_{P,s}(0)=g_P(0)=\pi^2/90$, we obtain
\[
NI_s-\frac{\pi^2}{30}\le \sum_{n=1}^\infty g_E\!\left((n/N)^s\right)\le NI_s,
\]
\[
NJ_s-\frac{\pi^2}{90}\le \sum_{n=1}^\infty g_P\!\left((n/N)^s\right)\le NJ_s.
\]
Insert these into (3.2)–(3.3). Using $N=(T/\Lambda)^{1/s}$ and $N T^4=\Lambda^{-1/s}T^{4+1/s}$ gives (3.6)–(3.7). $\square$

### Corollary 3.3 (high-temperature scaling, exact fractional equation of state, explicit errors)

Let $N=(T/\Lambda)^{1/s}\to\infty$. Then
\[
\rho_s(T)=2I_s\Lambda^{-1/s}T^{4+1/s}\left[1+O(N^{-1})\right],
\tag{3.9}
\]
\[
P_s(T)=2J_s\Lambda^{-1/s}T^{4+1/s}\left[1+O(N^{-1})\right].
\tag{3.10}
\]
More explicitly,
\[
\left|\frac{\rho_s(T)}{2I_s\Lambda^{-1/s}T^{4+1/s}}-1\right|
\le \frac{\pi^2}{60 I_s N},
\tag{3.11}
\]
\[
\left|\frac{P_s(T)}{2J_s\Lambda^{-1/s}T^{4+1/s}}-1\right|
\le \frac{\pi^2}{180 J_s N}.
\tag{3.12}
\]
Consequently,
\[
w_s:=\lim_{T/\Lambda\to\infty}\frac{P_s(T)}{\rho_s(T)}
=\frac{J_s}{I_s}=\frac{s}{3s+1}.
\tag{3.13}
\]
At finite $T$, whenever $2I_sN>\pi^2/30$,
\[
\left|\frac{P_s(T)}{\rho_s(T)}-w_s\right|
\le
\frac{\frac{\pi^2}{90}+w_s\frac{\pi^2}{30}}
{2I_sN-\frac{\pi^2}{30}}
=
\frac{\pi^2 q_s}{45\left(2I_sN-\frac{\pi^2}{30}\right)},
\tag{3.14}
\]
where $q_s=(1+3w_s)/2$.

The function $w_s=s/(3s+1)$ is strictly increasing on $(0,\infty)$, with
\[
\lim_{s\to0^+}w_s=0,\qquad
w_1=\frac14,\qquad
\lim_{s\to\infty}w_s=\frac13.
\tag{3.15}
\]

**Proof.** Equations (3.9)–(3.12) follow immediately from (3.8), since
$N T^4=\Lambda^{-1/s}T^{4+1/s}$ and $J_s=w_sI_s$. For (3.14), use
\[
P_s(T)-w_s\rho_s(T)
=\bigl(P_s-2J_sNT^4\bigr)-w_s\bigl(\rho_s-2I_sNT^4\bigr),
\]
because $2J_sN=w_s\,2I_sN$. By (3.8),
\[
|P_s-w_s\rho_s|
\le \frac{\pi^2}{90}T^4+w_s\frac{\pi^2}{30}T^4,
\]
while $\rho_s\ge(2I_sN-\pi^2/30)T^4$. Dividing gives (3.14). Finally, $w_s'=1/(3s+1)^2>0$, and the three limits are immediate. $\square$

---

## 4. Cosmological scaling and acceleration thresholds

### Theorem 4.1 (adiabatic FLRW scaling of a KK-dominated fractional tower)

Assume a spatially flat FLRW universe governed by the standard four-dimensional Einstein equations
\[
H^2=\frac{\rho}{3M_P^2},\qquad H=\frac{\dot a}{a},
\tag{4.1}
\]
is dominated in the high-temperature regime by the thermalized fractional KK gas of Section 1, with energy density $\rho_s(T)$ and pressure $P_s(T)$ from Theorem 3.2. Assume local equilibrium and adiabaticity (1.9). Then, as $T/\Lambda\to\infty$ (equivalently, in the early-time limit $a\to0$ under the stated domination hypothesis):

1. The entropy density obeys
   \[
   s_s(T)=2(I_s+J_s)\Lambda^{-1/s}T^{3+1/s}\left[1+O(N^{-1})\right].
   \tag{4.2}
   \]
   Explicitly,
   \[
   \left|s_s(T)-2(I_s+J_s)\Lambda^{-1/s}T^{3+1/s}\right|
   \le \frac{2\pi^2}{45}T^3.
   \tag{4.3}
   \]
2. The temperature–redshift relation obeys
   \[
   \frac{T(a)}{T_0}
   =\left(\frac{a_0}{a}\right)^{\frac{3s}{3s+1}}
   \left[1+O(N^{-1})+O(N_0^{-1})\right],
   \qquad N=(T/\Lambda)^{1/s},\quad N_0=(T_0/\Lambda)^{1/s}.
   \tag{4.4}
   \]
3. The scale factor obeys
   \[
   a(t)\sim C\,t^{p_s},\qquad
   p_s=\frac{2}{3(1+w_s)}=\frac{2(3s+1)}{3(4s+1)},
   \tag{4.5}
   \]
   and $H(t)\sim p_s/t$ as $t\to0^+$.
4. The limiting deceleration parameter is
   \[
   q_s:=-\frac{a\ddot a}{\dot a^2}\Big|_{\rm lim}
   =\frac{1-p_s}{p_s}
   =\frac{1+3w_s}{2}
   =\frac{6s+1}{2(3s+1)}.
   \tag{4.6}
   \]
   It is strictly increasing in $s$, with
   \[
   \lim_{s\to0^+}q_s=\frac12,\qquad
   q_1=\frac78,\qquad
   \lim_{s\to\infty}q_s=1.
   \tag{4.7}
   \]
   In particular, for every $s>0$, $q_s>0$: the KK gas alone has no accelerated expansion.

**Proof.** By (1.8) and (3.8),
\[
s_s(T)=\frac{\rho_s+P_s}{T}
=2(I_s+J_s)\Lambda^{-1/s}T^{3+1/s}+O(T^3),
\]
with the explicit error bound (4.3). For every mode, $\rho_m(T)=T^4g_E(m/T)$ is strictly increasing in $T$ because $g_E$ is strictly decreasing in its argument; hence $T\mapsto s_s(T)$ is strictly increasing and (1.9) determines $T(a)$ uniquely. Let $q:=4+1/s$; then $q-1=3+1/s$, and
\[
\frac{3}{q-1}=\frac{3}{3+1/s}=\frac{3s}{3s+1}.
\]
Writing (4.2) as $s_s(T)=C_s\Lambda^{-1/s}T^{q-1}(1+O(N^{-1}))$ and using (1.9) between $a$ and $a_0$ gives
\[
(a/a_0)^{-3}
=\frac{s_s(T)}{s_s(T_0)}
=\left(\frac{T}{T_0}\right)^{q-1}\bigl(1+O(N^{-1})+O(N_0^{-1})\bigr),
\]
which yields (4.4). Then
\[
\rho_s(T)
=2I_s\Lambda^{-1/s}T^q\bigl(1+O(N^{-1})\bigr)
\propto a^{-\frac{3q}{q-1}}\bigl(1+O(a^{3/(3s+1)})\bigr),
\]
where we used $N^{-1}=(\Lambda/T)^{1/s}=O(a^{3/(s(q-1))})=O(a^{3/(3s+1)})$. Since
$\frac{3q}{q-1}=3(1+w_s)$, the Friedmann equation (4.1) gives
\[
H=\frac{\dot a}{a}
=K\,a^{-\frac{3(1+w_s)}{2}}\bigl(1+O(a^{3/(3s+1)})\bigr),
\qquad K>0.
\]
Put $p_s:=2/[3(1+w_s)]$. Then $\dot a=K a^{1-1/p_s}(1+O(a^{3/(3s+1)}))$; setting $y:=a^{1/p_s}$ yields
\[
\dot y=\frac1{p_s}a^{1/p_s-1}\dot a
=\frac{K}{p_s}\bigl(1+O(a^{3/(3s+1)})\bigr)
=\frac{K}{p_s}\bigl(1+O(t^{4/[3(4s+1)]})\bigr),
\]
so $y=(K/p_s)t(1+o(1))$ and hence $a(t)\sim (K/p_s)^{p_s}t^{p_s}$. Finally, for a power law $a\propto t^{p_s}$,
\[
-\frac{a\ddot a}{\dot a^2}=\frac{1-p_s}{p_s}=q_s,
\]
and substituting $p_s=2/[3(1+w_s)]$ gives (4.6). The limits and strict monotonicity follow from $w_s'=1/(3s+1)^2>0$ and direct substitution. $\square$

### Corollary 4.2 (sharp cosmological-constant threshold)

In the setting of Theorem 4.1, add a cosmological constant with energy density
\[
\rho_{\rm cc}:=\frac{\Lambda_{\rm cc}}{8\pi G}>0.
\tag{4.8}
\]
In the high-temperature scaling regime, the acceleration condition is
\[
\frac{\ddot a}{a}>0
\quad\Longleftrightarrow\quad
\rho_{\rm cc}>\frac{\rho_s(T)+3P_s(T)}{2}
\quad\Longleftrightarrow\quad
\boxed{\;\frac{\rho_{\rm cc}}{\rho_s(T)}>
\frac{1+3w_s}{2}=\frac{6s+1}{2(3s+1)}=q_s.\;}
\tag{4.9}
\]
The threshold $q_s$ is strictly increasing in $s$ from $1/2$ ($s\to0^+$) to $1$ ($s\to\infty$), with $q_1=7/8$. At finite $T$ the right-hand side holds with $P_s/\rho_s$ in place of $w_s$, so (3.14) gives the explicit finite-temperature error. In particular, a positive cosmological constant is necessary for acceleration; the pure fractional KK gas cannot accelerate for any $s>0$.

**Proof.** The Einstein equation in flat FLRW gives
\[
\frac{\ddot a}{a}=-\frac{4\pi G}{3}\bigl(\rho_s+3P_s\bigr)+\frac{\Lambda_{\rm cc}}{3}.
\]
Using $\rho_{\rm cc}=\Lambda_{\rm cc}/(8\pi G)$ and dividing by $2$, acceleration is equivalent to $2\rho_{\rm cc}>\rho_s+3P_s$. Inserting $P_s/\rho_s\to w_s$ gives (4.9). Monotonicity and limits are those of $q_s$ in (4.6)–(4.7), with the finite-$T$ error controlled by (3.14). $\square$

### Corollary 4.3 (sharp threshold in the power-law fractional Friedmann deformation)

Consider, as a controlled phenomenological deformation of (4.1), the power-law fractional Friedmann law
\[
H^{2\alpha}
=\mu^{2\alpha-2}\frac{\rho}{3M_P^2},
\qquad \alpha>0,\qquad \mu>0\ \text{fixed},
\tag{4.10}
\]
which reduces to (4.1) at $\alpha=1$. Under the same KK domination and adiabaticity assumptions as in Theorem 4.1, in the high-temperature scaling regime,
\[
a(t)\sim C_\alpha\,t^{p_{s,\alpha}},\qquad
p_{s,\alpha}:=\frac{2\alpha}{3(1+w_s)}
=\frac{2\alpha(3s+1)}{3(4s+1)}.
\tag{4.11}
\]
Acceleration occurs iff
\[
p_{s,\alpha}>1
\quad\Longleftrightarrow\quad
\alpha>\alpha_c(s)
:=\frac{3(1+w_s)}{2}
=\frac{3(4s+1)}{2(3s+1)}.
\tag{4.12}
\]
The critical exponent $\alpha_c$ is strictly increasing on $(0,\infty)$, with
\[
\lim_{s\to0^+}\alpha_c(s)=\frac32,\qquad
\lim_{s\to\infty}\alpha_c(s)=2.
\tag{4.13}
\]
Equivalently, for finite $s>0$:
\[
\begin{cases}
0<\alpha\le \dfrac32: & \text{no acceleration for any }s>0,\\[1ex]
\dfrac32<\alpha<2: & \text{acceleration iff }0<s<s_c(\alpha)
:=\dfrac{2\alpha-3}{12-6\alpha},\\[1.5ex]
\alpha\ge2: & \text{acceleration for every }s>0.
\end{cases}
\tag{4.14}
\]
At $\alpha=1$ this reproduces the no-acceleration conclusion of Theorem 4.1; the threshold is never crossed by any $\alpha\le3/2$.

**Proof.** From (4.10) and $\rho>0$, $H\propto \rho^{1/(2\alpha)}$. In the scaling regime $\rho\propto a^{-3(1+w_s)}$ by Theorem 4.1, so $H\propto a^{-3(1+w_s)/(2\alpha)}$; solving $\dot a=Ha$ gives (4.11). The condition $p_{s,\alpha}>1$ is equivalent to $2\alpha(3s+1)>3(4s+1)$, i.e. (4.12). Differentiating
$\alpha_c(s)=\frac{3(4s+1)}{2(3s+1)}$ gives
\[
\alpha_c'(s)=\frac{3}{2}\,
\frac{4(3s+1)-3(4s+1)}{(3s+1)^2}
=\frac{3}{2(3s+1)^2}>0,
\]
proving strict monotonicity; the limits are immediate. For the middle case, solving $\alpha>\alpha_c(s)$ gives $2\alpha(3s+1)>3(4s+1)$, hence
\[
(12-6\alpha)s<2\alpha-3.
\]
When $3/2<\alpha<2$, the coefficient $12-6\alpha$ is positive, so this is $s<(2\alpha-3)/(12-6\alpha)$. When $\alpha\ge2$, the left coefficient is $\le0$ and the inequality holds for all finite $s>0$; when $\alpha\le3/2$, the right side is $\le0$ and it fails for all $s>0$. $\square$

**Remark 4.4 (interpretation and scope).** The fractional Friedmann law (4.10) is an explicitly declared deformation with its own scale $\mu$; it is not derived here from a covariant action, from the archived Caputo–Raychaudhuri model, or from a microscopic theory. The scale $\mu$ cancels from the exponents (4.11)–(4.12). The main theorem (Theorem 3.2, Corollary 3.3 and Theorem 4.1) is independent of (4.10) and uses only standard four-dimensional Einstein gravity.

---

## 5. Deterministic verification

The script `verify.py` in this directory runs symbolic and numerical checks. It verifies:

1. **Symbolic identities.** The expression for $I_s$, the relation $J_s=sI_s/(3s+1)$, the $s=1$ value $I_1=3\zeta(5)/\pi$, $J_1=I_1/4$, and the equivalence of the $s=1$ leading coefficient with the five-dimensional blackbody density times $2\pi R$.
2. **Limits and monotonicity.** $w_s\to0,1/3$, $w_s'>0$; $q_s\to1/2,1$, $q_s'>0$; $\alpha_c\to3/2,2$, $\alpha_c'>0$; the acceleration equivalence (4.12) and the trichotomy (4.14) on sample values.
3. **Numerical quadrature.** An independent Gauss–Legendre quadrature of $g_E,g_P$ matches the values $g_E(0)=\pi^2/30$, $g_P(0)=\pi^2/90$ and the closed formulas (2.3)–(2.4) for several $s$; monotonicity is checked.
4. **Exact tower sums.** For several $(s,T,\Lambda)$ the numerical sums (3.2)–(3.3) satisfy the exact analytic bounds (3.6)–(3.7), and the effective ratio $P_s/\rho_s$ approaches $w_s$ with the predicted error.
5. **Cosmological exponents.** For sample $s$, the values $p_s,q_s,\alpha_c(s)$ satisfy the stated ranges and identities; sample $\alpha$'s reproduce the trichotomy (4.14).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and what is not claimed

- The result is a free-gas thermodynamic and homogeneous-cosmology theorem. It assumes a fixed internal scale $\Lambda$ (stabilized radius), local thermal equilibrium at a common four-dimensional temperature $T$, and one real bosonic degree of freedom per KK mode. It does not include interactions, decays, chemical potentials, fermionic statistics, graviton helicities, or KK graviton towers; bosonic degrees simply multiply the energy and pressure by the number of species.
- The main cosmological theorem (Theorem 4.1) uses standard four-dimensional Einstein gravity and assumes that the fractional KK gas dominates in the early-time/high-temperature regime. If other components dominate, the standard multi-fluid generalization applies; the pure-KK power law (4.5) is not claimed to hold outside the domination regime.
- The high-temperature statements require $N=(T/\Lambda)^{1/s}\to\infty$. In particular, taking $s\to\infty$ at fixed $T/\Lambda$ is not the same as the scaling limit; the limits $w_s\to1/3$ etc. are limits of the scaling-law coefficient, not uniform finite-$T$ statements.
- The fractional Friedmann law (4.10) is a phenomenological deformation with a fixed scale $\mu$; no derivation from a covariant fractional action, from fractional Raychaudhuri dynamics, or from a UV completion is claimed. The theorem in (4.14) is conditional on (4.10).
- No claim is made about the actual early Universe, $N_{\rm eff}$, BBN, CMB, or any observational fit; no literature-priority claim is made. The exact Euler–Maclaurin/Riemann-sum bounds (3.5)–(3.7) are rigorous for the defined free-gas model; the cosmological power laws follow from the standard Friedmann equations under the stated domination and adiabaticity hypotheses.

---

## 7. Relation to archived work and separation of sources

- The spectral fractional operator on the circle with eigenvalues $|n|^{2s}$ is the archived definition in `results/fractional_operator_spectral_theory_findings.tex` (Part VIII, $A_\alpha=|D|^\alpha$; here $\alpha=2s$). We do not re-prove its spectral theorem; we promote its eigenvalues to a four-dimensional KK mass tower with scale $\Lambda$ and study the new thermal/cosmological problem.
- The archived KK report `results/kk_findings/d5_kk_species_scale/report.md` and `results/kk_roadmap.md` item D3 record the ordinary KK tower $m_n=|n|/R$ and the standard five-dimensional KK gas equation of state $p=\rho/4$ (used, for example, in the archived audit of 2609.00119). Our $s=1$ limit recovers $p=\rho/4$, the exact 5D blackbody constant, and $w_1=1/4$; the new content is the fractional tower $m_n=\Lambda|n|^s$, the exact all-$T$ bounds, the exact constants $I_s,J_s$, the general $w_s=s/(3s+1)$ law, and the cosmological/fractional-Friedmann thresholds.
- The archived fractional cosmology reports (for example `results/fractional_cosmology_findings/swarm_smy57uud3_m3/report.md` on fractional Jeans modes, `.../m4/report.md` on fractional slow roll, `.../m7/report.md` on Caputo Raychaudhuri rigidity, and `results/fractional_cosmology_findings_ii/...` on PBH evaporation) treat Caputo time-fractional FLRW or lensing/Jeans models. They do not define a fractional internal KK tower, its finite-temperature thermodynamics, or the acceleration threshold proved here; no theorem from them is re-proved or used as a black box.
- Classical inputs used: the standard Bose–Einstein energy/pressure integrals (1.2)–(1.3), the standard thermodynamic identity (1.6), and the standard flat-FLRW Friedmann/Raychaudhuri equations. All new statements are proved in this report and checked in `verify.py`.

See `sources.md` for the explicit list of archived inputs versus new material.
