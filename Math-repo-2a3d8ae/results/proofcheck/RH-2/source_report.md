# Fractional Riemann–Liouville calculus of theta kernels, exact Mellin representations of zeta, and sharp zero-location obstructions

**Member:** `m4` — swarm `smy3fiw8o`  
**Core direction:** fractional calculus in the Laplace/Mellin time variable of the theta kernels.

## 0. Scope and summary

This report studies fractional operators on the half-line $t\in(0,\infty)$ acting on the two theta kernels
\[
\psi(t)=\sum_{n=1}^{\infty}e^{-\pi n^2t},\qquad
\varphi(t)=\sum_{n=1}^{\infty}(-1)^{n-1}e^{-\pi n^2t}.
\]
The second, alternating kernel turns out to be the correct one for reaching the critical strip, because its ordinary Mellin transform converges already for $\Re s>0$, whereas the non-alternating kernel only converges for $\Re s>1/2$.

The main exact results are:

1. For every $\alpha>0$ and $0<\Re s<2$,
   \[
   \int_0^\infty t^{s/2-\alpha-1}\bigl(I_{0+}^{\alpha}\varphi\bigr)(t)\,dt
   =\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}\,\pi^{-s/2}\Gamma(s/2)\,\eta(s),
   \tag{0.1}
   \]
   with the strip maximal and the integral diverging on both boundary lines.
   Its zeros in $0<\Re s<1$ are exactly the nontrivial zeros of $\zeta$.
   Equivalently, after completing with $s(s-1)/2$ and dividing by $1-2^{1-s}$,
   the Mellin transform is the classical completed entire function $\xi$ multiplied by the explicit, nonvanishing gamma ratio $\Gamma(1-s/2)/\Gamma(1+\alpha-s/2)$.
   Thus fractional integration only twists the gamma factor and never moves a zeta zero.

2. For every noninteger $\alpha>0$, the Riemann–Liouville derivative $D_{0+}^{\alpha}\varphi$ has the exact Mellin identity
   \[
   \int_0^\infty t^{s/2+\alpha-1}\bigl(D_{0+}^{\alpha}\varphi\bigr)(t)\,dt
   =\frac{\Gamma(1-s/2)}{\Gamma(1-\alpha-s/2)}\,\pi^{-s/2}\Gamma(s/2)\,\eta(s),
   \qquad 0<\Re s<2.
   \tag{0.2}
   \]
   Unlike the integral case, this symbol has a **forced zero**. If
   $\alpha=m+\theta$ with $m\in\mathbb Z_{\ge0}$ and $0<\theta<1$, then
   $1/\Gamma(1-\alpha-s/2)$ vanishes at
   \[
   s_0=2(1-\theta)\in(0,2).
   \]
   It lies in the critical strip $0<\Re s<1$ precisely when $\theta>1/2$, and is off the critical line unless $\theta=3/4$.
   Hence the naive claim “all zeros in $0<\Re s<1$ of every fractional derivative Mellin transform lie on $\Re s=1/2$” is **unconditionally false**, even if RH is true: for $\alpha=2/3$ there is a forced real zero at $s=2/3$.

3. The Caputo derivative behaves differently: for $0<\alpha<1$, its ordinary Mellin integral converges only in $\Re s<0$, while the Riemann–Liouville derivative converges in $0<\Re s<2$; they are separated by the boundary distribution
   \[
   D_{0+}^{\alpha}\varphi={}^{C}D_{0+}^{\alpha}\varphi
   +\frac{t^{-\alpha}}{2\Gamma(1-\alpha)}.
   \]
   Their meromorphic continuations to $\eta(s)$ coincide; their convergent integral strips do not.

4. For the non-alternating kernel $\psi$, fractional Mellin identities reach only $1<\Re s<2$, a zero-free region of $\zeta$; the ordinary Caputo derivative does not exist at any $0<\alpha<1$, and the local-$L^1$ threshold for the Riemann–Liouville derivative is exactly $\alpha=1/2$. The global Hadamard integral from $0$ diverges for every $\alpha>0$ because $\varphi(0+)=\frac12\neq0$ and $\psi$ is even more singular at $0$.

5. Positivity of the time-domain fractional kernel is automatic and carries no zero-location information: $\varphi>0$ and $I_{0+}^{\alpha}\varphi>0$ for every $\alpha>0$, independently of RH. More generally, an explicit strictly positive kernel $h_A(t)=e^{-t}+Ae^{-2t}$ has Mellin zeros off $\Re s=1/2$.

No proof of RH is claimed or implied. What is proved is an exact analytic calculus: the fractional operators yield explicit gamma-factor twists of $\xi$, sharp forced-zero counterexamples, and precise convergence and boundary-term obstructions.

---

## 1. Conventions, definitions, and standard notation

### 1.1 Mellin transform and strips

For a measurable function $f$ on $(0,\infty)$, write
\[
\mathcal M f(s)=\int_0^\infty t^{s-1}f(t)\,dt
\tag{1.1}
\]
whenever the integral converges. Absolute convergence in a vertical strip is understood with $|t^{s-1}|=t^{\Re s-1}$. The principal branch $\log t\in\mathbb R$ is used for $t>0$, so $t^s=e^{s\log t}$ has no branch ambiguity.

All variables $t$, $s$, and the fractional orders $\alpha$ are dimensionless. If one rescales $t\mapsto\lambda t$, every power $t^{s-1}$ shifts by a factor $\lambda^{-s}$, and every strip in $s$ below is unchanged; only prefactors change. No physical dimension is assigned to $\alpha$.

### 1.2 Fractional operators on the half-line

For $\alpha>0$ and $f$ locally integrable near $0$ in the relevant sense, the left-sided Riemann–Liouville fractional integral is
\[
(I_{0+}^{\alpha}f)(t)=\frac1{\Gamma(\alpha)}
\int_0^t(t-u)^{\alpha-1}f(u)\,du,\qquad t>0.
\tag{1.2}
\]
For $\alpha\notin\mathbb N$, let $n=\lceil\alpha\rceil$ and define the Riemann–Liouville derivative
\[
(D_{0+}^{\alpha}f)(t)=\frac{d^n}{dt^n}\bigl(I_{0+}^{n-\alpha}f\bigr)(t),
\qquad t>0,
\tag{1.3}
\]
whenever the right side exists pointwise. For $0<\alpha<1$, the Caputo derivative is
\[
({}^{C}D_{0+}^{\alpha}f)(t)
=\bigl(I_{0+}^{1-\alpha}f'\bigr)(t)
=\frac1{\Gamma(1-\alpha)}\int_0^t(t-u)^{-\alpha}f'(u)\,du
\tag{1.4}
\]
whenever $f'$ is sufficiently integrable. The classical boundary-term identity is
\[
D_{0+}^{\alpha}f(t)
={}^{C}D_{0+}^{\alpha}f(t)
+\frac{f(0+)}{\Gamma(1-\alpha)}t^{-\alpha},
\qquad 0<\alpha<1.
\tag{1.5}
\]
The global Hadamard integral from $0$ is
\[
(I_{0+}^{\alpha;H}f)(t)=\frac1{\Gamma(\alpha)}
\int_0^t\left(\log\frac tu\right)^{\alpha-1}f(u)\,\frac{du}{u}.
\tag{1.6}
\]
The notation $1/\Gamma$ always means the reciprocal entire function, with $1/\Gamma(0)=0$, $1/\Gamma(-k)=0$ for $k=0,1,2,\ldots$.

### 1.3 Theta, eta, zeta, xi

Let
\[
\theta_3(t)=\sum_{n\in\mathbb Z}e^{-\pi n^2t}=1+2\psi(t),\qquad
\theta_4(t)=\sum_{n\in\mathbb Z}(-1)^n e^{-\pi n^2t}=1-2\varphi(t).
\]
Define the Dirichlet eta function
\[
\eta(s)=(1-2^{1-s})\zeta(s),
\tag{1.7}
\]
which is entire because the simple pole of $\zeta$ at $s=1$ is cancelled by $1-2^{1-1}=0$. Here $\zeta$ is the analytic continuation of $\sum n^{-s}$ initially for $\Re s>1$. The completed entire function is the standard
\[
\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
\tag{1.8}
\]
We use only the classical facts: $\xi$ is entire and satisfies $\xi(s)=\xi(1-s)$; $\zeta$ has no zeros with $\Re s\ge1$; $\eta(s)>0$ for real $s>0$. These are classical zeta-function background, not results of fractional calculus.

---

## 2. Theta kernels: modular behavior and Mellin transforms

### Lemma 2.1 (modular formulas and positivity)

For all $t>0$:
\[
\psi(t)=t^{-1/2}\psi(1/t)+\frac12\bigl(t^{-1/2}-1\bigr),
\tag{2.1}
\]
and
\[
\varphi(t)=\frac12-t^{-1/2}\sum_{m=0}^{\infty}e^{-\pi(m+\frac12)^2/t}.
\tag{2.2}
\]
Consequently, as $t\downarrow0$,
\[
\psi(t)=\frac1{2\sqrt t}-\frac12+O(t^{-1/2}e^{-\pi/t}),
\tag{2.3}
\]
while $\varphi$ is flat at $0$:
\[
\varphi(t)=\frac12+O_{\text{all }N}(t^N)\qquad\text{for every }N>0,
\tag{2.4}
\]
and $\varphi(0+)=\frac12$, $\varphi^{(k)}(0+)=0$ for all $k\ge1$. As $t\to\infty$,
\[
\psi(t)=e^{-\pi t}+O(e^{-4\pi t}),\qquad
\varphi(t)=e^{-\pi t}+O(e^{-4\pi t}).
\tag{2.5}
\]
Moreover,
\[
0<\varphi(t)\le e^{-\pi t},\qquad \psi(t)>0
\quad(t>0),
\tag{2.6}
\]
and
\[
\int_0^\infty\varphi(t)\,dt=\frac{\pi}{12},\qquad
\int_0^\infty\psi(t)\,dt=\frac{\pi}{6}.
\tag{2.7}
\]

**Proof.** The modular identities for $\theta_3$ and $\theta_4$ under $it\mapsto i/t$ (Poisson summation) give
\[
\theta_3(t)=t^{-1/2}\theta_3(1/t).
\]
Since $\theta_3=1+2\psi$, this is (2.1). Similarly, Jacobi's identity under the same substitution gives
\[
\theta_4(t)=t^{-1/2}\theta_2(1/t),\qquad
\theta_2(u)=2\sum_{m=0}^{\infty}e^{-\pi(m+\frac12)^2u},
\]
which is (2.2) because $\theta_4=1-2\varphi$. Formula (2.3) follows from $\psi(1/t)=\sum_{n\ge1}e^{-\pi n^2/t}=O(e^{-\pi/t})$, and (2.4) from the exponential smallness of $\sum_{m\ge0}e^{-\pi(m+1/2)^2/t}$.

For fixed $t>0$, the numbers $e^{-\pi n^2t}$ strictly decrease to $0$, so the alternating series defining $\varphi(t)$ is positive and bounded by its first term $e^{-\pi t}$, proving (2.6). The first integral in (2.7), $\int_0^\infty\varphi=\pi/12$, is obtained rigorously from the Mellin value (2.9) at $z=1$; the second, $\int_0^\infty\psi=\pi/6$, from (2.8) at $z=1$. $\square$

### Lemma 2.2 (ordinary Mellin transforms)

\[
\mathcal M\psi(z)=\pi^{-z}\Gamma(z)\zeta(2z),\qquad \Re z>\frac12,
\tag{2.8}
\]
and
\[
\mathcal M\varphi(z)=\pi^{-z}\Gamma(z)\eta(2z),\qquad \Re z>0.
\tag{2.9}
\]
In terms of $s=2z$,
\[
\mathcal M\psi(s/2)=\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad \Re s>1,
\tag{2.10}
\]
\[
\mathcal M\varphi(s/2)=\pi^{-s/2}\Gamma(s/2)\eta(s),\qquad \Re s>0.
\tag{2.11}
\]
Finally, the derivative $\varphi'$ has the entire Mellin transform
\[
\mathcal M(\varphi')(z)
=-\pi^{1-z}\Gamma(z)\eta(2z-2),\qquad z\in\mathbb C,
\tag{2.12}
\]
where the right side is entire because the poles of $\Gamma(z)$ at $z=0,-1,-2,\ldots$ are cancelled by the trivial zeros of $\eta(2z-2)$.

**Proof.** For (2.8), Tonelli's theorem is applicable for $\Re z>1/2$ because $\psi(t)\ge0$. Termwise integration gives
\[
\int_0^\infty t^{z-1}\sum_{n=1}^\infty e^{-\pi n^2t}\,dt
=\Gamma(z)\pi^{-z}\sum_{n=1}^\infty n^{-2z}
=\Gamma(z)\pi^{-z}\zeta(2z).
\]
For (2.9), group consecutive alternating terms:
\[
\varphi(t)=\sum_{m=1}^{\infty}\bigl(e^{-\pi(2m-1)^2t}-e^{-\pi(2m)^2t}\bigr)\ge0.
\]
For $\Re z>0$, Tonelli's theorem applies to the grouped positive pairs and gives
\[
\mathcal M\varphi(z)=\Gamma(z)\pi^{-z}\sum_{n=1}^{\infty}(-1)^{n-1}n^{-2z}
=\Gamma(z)\pi^{-z}\eta(2z).
\]
The alternating Dirichlet series converges for $\Re z>0$ (and its sum is $\eta(2z)$ by Abel's theorem / analytic continuation).

For (2.12), differentiate the alternating series: for $\Re z>3/2$,
\[
\varphi'(t)=-\pi\sum_{n=1}^{\infty}(-1)^{n-1}n^2e^{-\pi n^2t},
\]
so absolute convergence gives
\[
\mathcal M(\varphi')(z)
=-\pi\Gamma(z)\pi^{-z}\sum_{n=1}^{\infty}(-1)^{n-1}n^{2-2z}
=-\pi^{1-z}\Gamma(z)\eta(2z-2).
\]
Now $\varphi'$ is flat at $0$ and exponentially decaying at $\infty$, hence its Mellin integral converges absolutely for every $z\in\mathbb C$ and defines an entire function. The right side is also entire: at $z=-k$ ($k\ge0$), the factor $\eta(-2k-2)$ has a simple zero while $\Gamma$ has a simple pole. Hence equality extends from $\Re z>3/2$ to all $z$. $\square$

---

## 3. Fractional integration of the alternating theta kernel

### Lemma 3.1 (Mellin action of a Riemann–Liouville integral)

Let $\alpha>0$ and let $f$ be measurable on $(0,\infty)$. Suppose
\[
-\alpha<\Re z<1-\alpha
\tag{3.1}
\]
and the integrals below converge absolutely. Then
\[
\mathcal M\!\left(I_{0+}^{\alpha}f\right)(z)
=\frac{\Gamma(1-\alpha-z)}{\Gamma(1-z)}\,\mathcal M f(z+\alpha).
\tag{3.2}
\]
In particular, if $g(t)=I_{0+}^{\alpha}f(t)$ has the endpoint asymptotics
$g(t)\sim c_0t^{\alpha}$ as $t\downarrow0$ and
$g(t)\sim c_\infty t^{\alpha-1}$ as $t\to\infty$ with $c_0\ne0$ and $c_\infty\ne0$, then the absolute convergence strip of $\mathcal M g(z)$ is exactly $-\alpha<\Re z<1-\alpha$.

**Proof.** Insert (1.2) into (1.1) and apply Fubini's theorem, justified by absolute convergence in the strip (3.1):
\[
\begin{aligned}
\mathcal M(I_{0+}^{\alpha}f)(z)
&=\frac1{\Gamma(\alpha)}
\int_0^\infty f(u)\left(\int_{t=u}^{\infty}t^{z-1}(t-u)^{\alpha-1}\,dt\right)du.
\end{aligned}
\]
Put $t=u(1+v)$, $v\ge0$. The inner integral is
\[
u^{z+\alpha-1}\int_0^\infty v^{\alpha-1}(1+v)^{z-1}\,dv
=u^{z+\alpha-1}B(\alpha,1-\alpha-z)
=u^{z+\alpha-1}\frac{\Gamma(\alpha)\Gamma(1-\alpha-z)}{\Gamma(1-z)},
\]
valid precisely for $\Re(1-\alpha-z)>0$. Dividing by $\Gamma(\alpha)$ gives (3.2). The endpoint claims follow by direct power counting. $\square$

### Theorem 3.2 (exact fractional-integral representation of $\eta$ and $\zeta$)

For every $\alpha>0$ and every $s\in\mathbb C$ with $0<\Re s<2$,
\[
\boxed{\ 
\int_0^\infty t^{s/2-\alpha-1}\bigl(I_{0+}^{\alpha}\varphi\bigr)(t)\,dt
=\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}\,
\pi^{-s/2}\Gamma(s/2)\,\eta(s).
\ }
\tag{3.3}
\]
The integral converges absolutely exactly in $0<\Re s<2$ and diverges at both boundary lines (in the sense that the improper integrals have no finite limit, even with the oscillation $t^{i\Im s/2}$).

**Proof.** Apply Lemma 3.1 with $f=\varphi$ and $z=s/2-\alpha$. The strip
\[
-\alpha<\Re z<1-\alpha
\]
becomes $0<\Re s<2$. Lemma 2.2 gives
$\mathcal M\varphi(s/2)=\pi^{-s/2}\Gamma(s/2)\eta(s)$. Substituting into (3.2),
\[
\mathcal M(I_{0+}^{\alpha}\varphi)\!\left(\frac s2-\alpha\right)
=\frac{\Gamma(1-\alpha-(s/2-\alpha))}{\Gamma(1-(s/2-\alpha))}
\,\mathcal M\varphi(s/2)
=\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}
\,\pi^{-s/2}\Gamma(s/2)\eta(s),
\]
which is (3.3).

For sharpness, use $\varphi(0+)=\frac12$: near $0$,
\[
(I_{0+}^{\alpha}\varphi)(t)
=\frac{t^\alpha}{2\Gamma(\alpha+1)}+o(t^\alpha).
\tag{3.4}
\]
Near $\infty$, since $\int_0^\infty\varphi=\pi/12$,
\[
(I_{0+}^{\alpha}\varphi)(t)
\sim \frac{1}{\Gamma(\alpha)}\,t^{\alpha-1}\int_0^\infty\varphi(u)\,du
=\frac{\pi}{12\Gamma(\alpha)}\,t^{\alpha-1}.
\tag{3.5}
\]
Thus the integrand in (3.3) behaves like $t^{\Re s/2-1}$ near $0$ and like
$t^{\Re s/2-2}$ near $\infty$, proving absolute convergence for
$0<\Re s<2$. On $\Re s=0$, the integral near $0$ has the form
$\int_0^\varepsilon t^{-1+i\tau}dt$ (with $\tau=\Im s/2$), which has no limit as $\varepsilon\downarrow0$; on $\Re s=2$, the tail is
$\int_R^\infty t^{-1+i\tau}dt$, which likewise has no limit as $R\to\infty$. $\square$

### Corollary 3.3 (zero-location invariance under fractional integration)

Let
\[
A_\alpha(s):=\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}\,\pi^{-s/2}\Gamma(s/2),
\qquad G_\alpha(s):=\mathcal M(I_{0+}^{\alpha}\varphi)\!\left(\frac s2-\alpha\right).
\tag{3.6}
\]
Then $G_\alpha(s)=A_\alpha(s)\eta(s)$ in $0<\Re s<2$. Moreover:

1. $A_\alpha$ is holomorphic and has **no zeros and no poles** in the open strip $0<\Re s<2$.
2. In $0<\Re s<1$, the zeros of $G_\alpha$, counted with multiplicity, are exactly the nontrivial zeros of $\zeta$, for every $\alpha>0$.
3. Consequently, for every fixed $\alpha>0$,
   \[
   \mathrm{RH}\quad\Longleftrightarrow\quad
   \{s:\ 0<\Re s<1,\ G_\alpha(s)=0\}\subseteq\{s:\Re s=1/2\},
   \tag{3.7}
   \]
   where RH on the left is the usual open Riemann hypothesis. This is an exact equivalence of zero sets, not a proof of either side.

**Proof.** Holomorphy in the strip is immediate from $0<\Re(1\pm s/2)<1$ and from the fact that $1/\Gamma$ is entire. The factors $\Gamma(s/2)$ and $\Gamma(1-s/2)$ never vanish. The reciprocal gamma factor vanishes only when
\[
1+\alpha-\frac s2=-k,\qquad k=0,1,2,\ldots,
\]
i.e. $s=2(1+\alpha+k)$ with real part at least $2+2\alpha>2$, outside the strip. Hence $A_\alpha$ is nonvanishing.

In $0<\Re s<1$, the factor $1-2^{1-s}$ in $\eta$ is nonzero: if $2^{1-s}=1$, then $\Re(1-s)=0$, i.e. $\Re s=1$. Thus zeros of $\eta$ in the critical strip are exactly zeros of $\zeta$ there, with the same multiplicity. This proves (2) and (3). $\square$

### Corollary 3.4 (exact gamma-ratio twist of the completed $\xi$-function and broken modular symmetry)

Define, in $0<\Re s<2$,
\[
\Xi_\alpha(s):=\frac12 s(s-1)\,\frac{G_\alpha(s)}{1-2^{1-s}}
=\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}\,\xi(s).
\tag{3.8}
\]
The quotient removes the eta factor and the completed expression is meromorphic in the whole plane. Since $\xi(1-s)=\xi(s)$,
\[
\Xi_\alpha(1-s)
=\frac{\Gamma(\frac{1+s}{2})}{\Gamma(\alpha+\frac{1+s}{2})}\,\xi(s),
\qquad
\frac{\Xi_\alpha(1-s)}{\Xi_\alpha(s)}
=\frac{\Gamma(\frac{1+s}{2})\Gamma(1+\alpha-\frac s2)}
{\Gamma(\alpha+\frac{1+s}{2})\Gamma(1-\frac s2)}.
\tag{3.9}
\]
This ratio is not constant for any $\alpha>0$. Indeed, at $s=2$ the factor
$\Gamma(1-s/2)$ has a pole in $\Xi_\alpha(s)$ while
$\Xi_\alpha(1-s)$ is analytic and nonzero there. Only $\alpha=0$ restores exact functional symmetry. Thus left-sided fractional integration from $0$ breaks the modular $t\leftrightarrow1/t$ symmetry, and the asymmetry is completely explicit.

### Corollary 3.5 (residues and boundary limits)

The two logarithmic divergences in Theorem 3.2 have exact coefficients:
\[
G_\alpha(s)=\frac{1}{\Gamma(1+\alpha)}\frac{1}{s}+O(1)
\quad(s\to0),
\tag{3.10}
\]
and
\[
G_\alpha(s)=-\frac{\pi}{6\Gamma(\alpha)}\frac{1}{s-2}+O(1)
\quad(s\to2).
\tag{3.11}
\]
These match respectively (3.4) and (3.5).

**Proof.** Use $\Gamma(s/2)\sim2/s$ at $s=0$, $\eta(0)=1/2$, and $\Gamma(1-s/2)\sim-2/(s-2)$ at $s=2$, $\eta(2)=(1/2)\zeta(2)=\pi^2/12$. $\square$

### 3.6 The non-alternating kernel

For completeness, applying Lemma 3.1 to $\psi$ gives, for every $\alpha>0$,
\[
\int_0^\infty t^{s/2-\alpha-1}\bigl(I_{0+}^{\alpha}\psi\bigr)(t)\,dt
=\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}
\,\pi^{-s/2}\Gamma(s/2)\,\zeta(s),
\qquad 1<\Re s<2.
\tag{3.12}
\]
The strip is maximal. Near $0$,
\[
I_{0+}^{\alpha}\psi(t)
\sim \frac{\Gamma(1/2)}{2\Gamma(\alpha+1/2)}\,t^{\alpha-1/2},
\tag{3.13}
\]
so the lower integrand behaves like $t^{\Re s/2-3/2}$ and convergence requires
$\Re s>1$; near $\infty$ the same $t^{\Re s/2-2}$ tail requires $\Re s<2$. Because $\zeta(s)\neq0$ for $\Re s\ge1$, this integral representation by itself lives entirely in a zero-free region and cannot directly detect nontrivial zeros. Analytic continuation past $\Re s=1$ would reproduce $\zeta(s)$ times the same nonzero gamma factor, but then the integral no longer converges.

---

## 4. Fractional derivatives of the alternating theta kernel

### 4.1 The Riemann–Liouville derivative: exact identity and forced zeros

### Theorem 4.1 (Mellin transform of $D_{0+}^{\alpha}\varphi$)

Let $\alpha>0$ be noninteger, write $n=\lceil\alpha\rceil$, and let
$D_{0+}^{\alpha}$ be the Riemann–Liouville derivative (1.3). Then
\[
\mathcal M\!\left(D_{0+}^{\alpha}\varphi\right)(z)
=
\frac{\Gamma(1+\alpha-z)}{\Gamma(1-z)}\,
\pi^{-(z-\alpha)}\Gamma(z-\alpha)\,\eta\bigl(2(z-\alpha)\bigr),
\qquad \alpha<\Re z<\alpha+1.
\tag{4.1}
\]
Setting $z=s/2+\alpha$, this becomes, for $0<\Re s<2$,
\[
\boxed{\ 
\int_0^\infty t^{s/2+\alpha-1}\bigl(D_{0+}^{\alpha}\varphi\bigr)(t)\,dt
=
\frac{\Gamma(1-s/2)}{\Gamma(1-\alpha-s/2)}\,
\pi^{-s/2}\Gamma(s/2)\,\eta(s).
\ }
\tag{4.2}
\]
The integral converges absolutely exactly in $0<\Re s<2$. On the two boundary lines the absolute integrals diverge logarithmically; the ordinary improper integrals have no finite limit (logarithmic at $s=0,2$ and oscillatory when $\operatorname{Im}s\ne0$), as in Theorem 3.2.

**Proof.** Put $\beta=n-\alpha\in(0,1)$ and $g=I_{0+}^{\beta}\varphi$. Then
$D_{0+}^{\alpha}\varphi=g^{(n)}$. Near $0$, using (3.4) with $\alpha$ replaced by $\beta$,
\[
g(t)=\frac{t^{\beta}}{2\Gamma(\beta+1)}+o(t^\beta).
\tag{4.3}
\]
Near $\infty$, by (3.5) with $\beta$ in place of $\alpha$,
\[
g(t)\sim\frac{\pi}{12\Gamma(\beta)}\,t^{\beta-1}.
\tag{4.4}
\]
Thus $g^{(n)}$ behaves like a nonzero multiple of $t^{\beta-n}=t^{-\alpha}$ near $0$ and like a multiple of $t^{\beta-1-n}=t^{-\alpha-1}$ near $\infty$. Therefore its Mellin integral converges absolutely exactly for
$\alpha<\Re z<\alpha+1$.

In this strip all boundary terms in repeated integration by parts vanish. After $n$ integrations,
\[
\mathcal M(g^{(n)})(z)
=(-1)^n\frac{\Gamma(z)}{\Gamma(z-n)}\,\mathcal M g(z-n).
\tag{4.5}
\]
Now apply Lemma 3.1 to $g=I_{0+}^{\beta}\varphi$ at the argument $z-n$:
\[
\mathcal M g(z-n)
=
\frac{\Gamma(1-\beta-(z-n))}{\Gamma(1-(z-n))}\,
\mathcal M\varphi(z-n+\beta).
\]
Since $\beta=n-\alpha$,
\[
1-\beta-z+n=1+\alpha-z,\qquad
z-n+\beta=z-\alpha.
\]
Hence
\[
\mathcal M(g^{(n)})(z)
=(-1)^n\frac{\Gamma(z)}{\Gamma(z-n)}
\frac{\Gamma(1+\alpha-z)}{\Gamma(1+n-z)}
\pi^{-(z-\alpha)}\Gamma(z-\alpha)\eta\bigl(2(z-\alpha)\bigr).
\]
Finally,
\[
\Gamma(n+1-z)=\prod_{j=1}^{n}(j-z)\,\Gamma(1-z)
=(-1)^n\prod_{j=1}^{n}(z-j)\Gamma(1-z),
\]
and
$\Gamma(z)/\Gamma(z-n)=\prod_{j=1}^{n}(z-j)$. These products cancel, leaving (4.1). The substitution $z=s/2+\alpha$ gives (4.2). Sharpness follows from the endpoint powers $t^{-\alpha}$ and $t^{-\alpha-1}$ computed above. $\square$

**Integer-order remark.** For $\alpha=n\in\mathbb N$, $D_{0+}^n\varphi=\varphi^{(n)}$ is flat at $0$ and exponentially decaying at $\infty$, so its Mellin transform is entire. Formula (4.2) extends by continuity as an entire identity, but the sharp strip statement $0<\Re s<2$ is specific to noninteger $\alpha$.

### Corollary 4.2 (zeros and the forced-zero threshold)

Let $\alpha=m+\theta$ with $m\in\mathbb Z_{\ge0}$ and $0<\theta<1$, and define
\[
B_\alpha(s):=\frac{\Gamma(1-s/2)}{\Gamma(1-\alpha-s/2)}\,\pi^{-s/2}\Gamma(s/2),
\qquad
H_\alpha(s):=\mathcal M(D_{0+}^{\alpha}\varphi)\!\left(\frac s2+\alpha\right).
\tag{4.6}
\]
Then $H_\alpha(s)=B_\alpha(s)\eta(s)$ in $0<\Re s<2$, and:

1. $B_\alpha$ is holomorphic in $0<\Re s<2$ and has exactly one zero there, namely
   \[
   s_0=2(1-\theta)\in(0,2).
   \tag{4.7}
   \]
   This zero is simple.
2. $s_0\in(0,1)$ (i.e. it lies in the critical strip) precisely when $\theta>1/2$. If $0<\theta\le1/2$, it lies on or to the right of $\Re s=1$.
3. The zero $s_0$ is real; since $\eta(s)>0$ for real $s>0$, it is a genuine simple zero of $H_\alpha$, independent of the zeta zeros.
4. The remaining zeros of $H_\alpha$ in $0<\Re s<1$ are exactly the nontrivial zeros of $\zeta$.
5. If $\theta\in(1/2,1)$ and $\theta\neq3/4$, then $H_\alpha$ has an off-critical-line real zero at $s_0=2(1-\theta)$, **whether or not RH holds**. At $\theta=3/4$, the forced zero is at $s_0=1/2$ on the critical line. For $\alpha\in\mathbb N$ no forced zero occurs in $0<\Re s<2$.

**Proof.** In $0<\Re s<2$ put $v=\Re(s/2)\in(0,1)$ up to imaginary part: the zeros/poles of the gamma quotient occur where the argument
$1-\alpha-s/2$ equals a nonpositive integer $-k$ ($k\ge0$). Writing $s=2v+2iy$ with $0<v<1$, this would force $y=0$ and
$v=1-\alpha+k=1-m-\theta+k$. The unique integer $k$ giving $0<v<1$ is $k=m$, yielding $v=1-\theta$ and $s_0=2(1-\theta)$. The reciprocal gamma has a simple zero there; the numerator factors are finite and nonzero because $0<s_0<2$. All other gamma factors are finite and nonzero in the strip. This proves (1) and (2).

For real $s_0\in(0,2)$, $\eta(s_0)>0$: for $0<s_0\le1$ this is the alternating series $\eta(s_0)=\sum(-1)^{n-1}n^{-s_0}>0$; for $1<s_0<2$ it follows from $(1-2^{1-s_0})>0$ and $\zeta(s_0)>0$. Thus $s_0$ is indeed a zero of $H_\alpha$. The rest is immediate from the eta/zeta relation in $0<\Re s<1$. The integer case follows by continuity or direct differentiation. $\square$

### Counterexample 4.3 (failure of a naive “all fractional derivative zeros on the critical line” criterion)

Take $\alpha=\frac23$ ($\theta=\frac23>\frac12$). Then Theorem 4.1 reads, in $0<\Re s<2$,
\[
H_{2/3}(s)=B_{2/3}(s)\eta(s),
\qquad
B_{2/3}(s)=\frac{\Gamma(1-s/2)}{\Gamma(1/3-s/2)}\,\pi^{-s/2}\Gamma(s/2).
\]
Since $1/\Gamma(1/3-(2/3)/2)=1/\Gamma(0)=0$, one has
\[
H_{2/3}(2/3)=0,
\]
and this zero is simple and lies on the real axis with $\Re s=2/3\neq1/2$. Therefore the assertion
\[
\text{“RH holds if and only if every zero of }H_\alpha\text{ in }0<\Re s<1\text{ lies on }\Re s=1/2\text{ for every }\alpha>0\text{”}
\]
cannot hold: its right-hand side is unconditionally false (witness $\alpha=2/3$, $s_0=2/3$), so the displayed biconditional is equivalent to $\neg\mathrm{RH}$. The correct statement must remove or explicitly account for the forced zero $s_0=2(1-\{\alpha\})$. The integral case $G_\alpha$ has no such defect, because its denominator is $\Gamma(1+\alpha-s/2)$ whose reciprocal zeros lie at real part $>2$.

### 4.2 Caputo derivative versus Riemann–Liouville derivative: disjoint Mellin strips

### Proposition 4.4 (Caputo Mellin identity)

Let $0<\alpha<1$. Since $\varphi$ is smooth on $(0,\infty)$,
$\varphi'$ is flat at $0$ and exponentially decaying at $\infty$, so
$\mathcal M(\varphi')$ is entire and the Caputo derivative
${}^{C}D_{0+}^{\alpha}\varphi$ exists for every $t>0$. Its Mellin integral converges absolutely in the half-plane $\Re z<\alpha$; it diverges at $\infty$ for $\Re z\ge\alpha$ because
\[
{}^{C}D_{0+}^{\alpha}\varphi(t)
\sim-\frac{1}{2\Gamma(1-\alpha)}\,t^{-\alpha}
\qquad(t\to\infty).
\tag{4.8}
\]
For $\Re z<\alpha$,
\[
\mathcal M\!\left({}^{C}D_{0+}^{\alpha}\varphi\right)(z)
=\frac{\Gamma(\alpha-z)}{\Gamma(1-z)}\,
\mathcal M(\varphi')(z+1-\alpha).
\tag{4.9}
\]
Using (2.12) and setting $s=2(z-\alpha)$ (so $\Re s<0$), this becomes
\[
\int_0^\infty t^{s/2+\alpha-1}
\bigl({}^{C}D_{0+}^{\alpha}\varphi\bigr)(t)\,dt
=
\frac{\Gamma(1-s/2)}{\Gamma(1-\alpha-s/2)}
\,\pi^{-s/2}\Gamma(s/2)\,\eta(s),
\qquad \Re s<0.
\tag{4.10}
\]
The right side is the same meromorphic function as in (4.2), but its convergent integral representation here holds only for $\Re s<0$, whereas (4.2) holds for $0<\Re s<2$.

**Proof.** Formula (4.9) is the special case of Lemma 3.1 with $I_{0+}^{1-\alpha}$ acting on $\varphi'$, but note that $\varphi'$ is flat at $0$, so only the upper condition $\Re z<\alpha$ is needed. Substituting (2.12) at $z+1-\alpha$ gives
\[
\begin{aligned}
\mathcal M({}^{C}D_{0+}^{\alpha}\varphi)(z)
&=-\frac{\Gamma(\alpha-z)}{\Gamma(1-z)}
\pi^{\alpha-z}\Gamma(z+1-\alpha)\eta(2z-2\alpha).
\end{aligned}
\]
Set $s=2z-2\alpha$, so $z=s/2+\alpha$, $\alpha-z=-s/2$, and $z+1-\alpha=1+s/2$. Then
\[
\mathcal M({}^{C}D_{0+}^{\alpha}\varphi)\!\left(\frac s2+\alpha\right)
=-\frac{\Gamma(-s/2)}{\Gamma(1-\alpha-s/2)}
\pi^{-s/2}\Gamma(1+s/2)\eta(s).
\]
Using $\Gamma(-s/2)\Gamma(1+s/2)=-\pi/\sin(\pi s/2)$ gives (4.10). The asymptotic (4.8) follows from $\int_0^\infty\varphi'(u)\,du=-\frac12$ and the slow tail of the Caputo power kernel. $\square$

### Remark 4.5 (why the strips cannot be identified)

The Riemann–Liouville/Caputo identity (1.5) is
\[
D_{0+}^{\alpha}\varphi
={}^{C}D_{0+}^{\alpha}\varphi
+\frac{t^{-\alpha}}{2\Gamma(1-\alpha)}.
\]
The pure power $t^{-\alpha}$ is not Mellin-integrable at either $0$ or $\infty$ in the ordinary sense. Its presence changes the boundary asymptotics: $D_{0+}^{\alpha}\varphi$ has a $t^{-\alpha}$ singular term at $0$ and a $t^{-\alpha-1}$ tail at $\infty$, giving the strip $0<\Re s<2$ after the shift; the Caputo derivative is flat at $0$ and decays like $t^{-\alpha}$ at $\infty$, giving only $\Re s<0$ in the original $s=2z-2\alpha$ variable. Analytic continuation makes the two meromorphic expressions equal, but there is no vertical strip in which both ordinary Mellin integrals converge.

### 4.3 Marchaud representation

For $0<\alpha<1$ and a function $f$ extended by $0$ to $t\le0$, the one-sided Marchaud derivative is
\[
(\mathfrak D_{+}^{\alpha}f)(t)
=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty\frac{f(t)-f(t-u)}{u^{1+\alpha}}\,du.
\tag{4.11}
\]
Splitting the integral at $u=t$ gives the half-line form
\[
(\mathfrak D_{+}^{\alpha}f)(t)
=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^t\frac{f(t)-f(w)}{(t-w)^{1+\alpha}}\,dw
+\frac{f(t)\,t^{-\alpha}}{\Gamma(1-\alpha)},
\tag{4.12}
\]
which is another expression for the Riemann–Liouville derivative $D_{0+}^{\alpha}f(t)$ whenever the integrals converge. Formula (4.12) is useful here because it does not require a derivative $f'$ at $0$.

For $f=\varphi$, the difference quotient is bounded near $w=t$ since $\varphi$ is smooth on $(0,\infty)$; near $w=0$, $\varphi(w)$ is bounded. Hence (4.12) exists for every $t>0$ and yields the same $D_{0+}^{\alpha}\varphi$ whose Mellin transform is (4.2). For $f=\psi$, near $w=0$ one has $\psi(w)\sim\frac12 w^{-1/2}$, which is integrable against $(t-w)^{-1-\alpha}$ for fixed $t>0$; thus the Marchaud integral also exists pointwise for every $t>0$. Its behavior as $t\downarrow0$ is controlled by the asymptotics in §5 below.

### 4.4 Finite linear combinations cannot filter an $\eta$-zero

Let $\alpha_1,\ldots,\alpha_N>0$ and $c_1,\ldots,c_N\in\mathbb C$, and form
\[
\mathcal G(s)=\sum_{j=1}^{N}c_j
\int_0^\infty t^{s/2-\alpha_j-1}
\bigl(I_{0+}^{\alpha_j}\varphi\bigr)(t)\,dt.
\tag{4.13}
\]
By Theorem 3.2, for $0<\Re s<2$,
\[
\mathcal G(s)=A_c(s)\eta(s),
\qquad
A_c(s)=\sum_{j=1}^{N}c_jA_{\alpha_j}(s).
\tag{4.14}
\]
Each $A_{\alpha_j}$ is holomorphic and nonvanishing in $0<\Re s<2$, and the finite sum $A_c$ is holomorphic there. Therefore every nontrivial zero $\rho$ of $\zeta$ forces $\mathcal G(\rho)=0$ (with at least the same multiplicity); it can never be “removed” by cancellation of a pole. A finite linear combination with $A_c\not\equiv0$ can only **add** spurious zeros, at zeros of $A_c$ (if $A_c\equiv0$ then $\mathcal G\equiv0$ identically). The same argument applies to finite linear combinations of $H_{\alpha_j}$: every combination carries the factor $\eta(s)$ and can only add zeros from the combined reciprocal-gamma sum.

Thus no finite linear combination of these fractional integrals or derivatives can replace analysis of $\eta$ by a different zero factor; the fractional order changes the prefactor, not the zeros.

---

## 5. The non-alternating kernel, sharp $\alpha=\frac12$ threshold, and Hadamard divergence

### 5.1 Riemann–Liouville derivative of $\psi$ near $0$

For $0<\alpha<1$, set $\beta=1-\alpha$ and
$g_\alpha(t)=I_{0+}^{\beta}\psi(t)$. Using (2.3) and the power formula
\[
I_{0+}^{\beta}(t^{-\frac12})(t)
=\frac{\Gamma(\frac12)}{\Gamma(\beta+\frac12)}\,t^{\beta-\frac12},
\qquad
I_{0+}^{\beta}(1)(t)=\frac{t^\beta}{\Gamma(\beta+1)},
\]
we obtain, as $t\downarrow0$,
\[
g_\alpha(t)=
\frac{\sqrt{\pi}}{2\Gamma(\frac32-\alpha)}\,t^{\frac12-\alpha}
-\frac{1}{2\Gamma(2-\alpha)}\,t^{1-\alpha}
+O(t^N)
\quad\text{for every }N>0.
\tag{5.1}
\]
Here the error is flat because the remainder
$t^{-1/2}\psi(1/t)$ in (2.1) is exponentially small as $t\downarrow0$. Therefore
\[
(D_{0+}^{\alpha}\psi)(t)=g_\alpha'(t)
=
\frac{\sqrt{\pi}(\frac12-\alpha)}
     {2\Gamma(\frac32-\alpha)}\,t^{-\alpha-\frac12}
-\frac{1}{2\Gamma(1-\alpha)}\,t^{-\alpha}
+O(t^N).
\tag{5.2}
\]
This yields the sharp local integrability threshold:
- If $0<\alpha<\frac12$, the leading term is $t^{-\alpha-1/2}$ with exponent $>-1$; hence $D_{0+}^{\alpha}\psi\in L^1(0,\varepsilon)$.
- If $\alpha=\frac12$, the coefficient $\frac12-\alpha=0$ vanishes; the leading remaining term is
  \[
  D_{0+}^{1/2}\psi(t)
  =-\frac{1}{2\Gamma(\frac12)}\,t^{-\frac12}+O(t^N),
  \tag{5.3}
  \]
  which is still in $L^1(0,\varepsilon)$. For $\alpha=\frac12$,
  \[
  g_{1/2}(0+)=\frac{\sqrt{\pi}}{2\Gamma(1)}=\frac{\sqrt{\pi}}2.
  \tag{5.4}
  \]
- If $\frac12<\alpha<1$, the coefficient of $t^{-\alpha-1/2}$ is nonzero and the exponent is $<-1$; hence $D_{0+}^{\alpha}\psi\notin L^1(0,\varepsilon)$.

Thus $D_{0+}^{\alpha}\psi$ is locally integrable near $0$ exactly for $0<\alpha\le\frac12$. The Laplace-transform formula
\[
\mathcal L\{D_{0+}^{\alpha}\psi\}(p)=p^\alpha\mathcal L\{\psi\}(p)
-(I_{0+}^{1-\alpha}\psi)(0+)
\tag{5.5}
\]
has boundary term equal to $0$ for $\alpha<\frac12$, equal to $\sqrt\pi/2$ at $\alpha=\frac12$, and does not apply in the same form for $\alpha>\frac12$ because the boundary value diverges as $t^{1/2-\alpha}$.

### 5.2 Complete failure of the Caputo derivative of $\psi$

For $0<\alpha<1$,
\[
\psi'(t)=-\frac14t^{-3/2}+O(t^{N})\ \text{for every }N>0,\qquad t\downarrow0,
\]
so $\psi'\notin L^1(0,\varepsilon)$. For every fixed $t>0$,
\[
({}^{C}D_{0+}^{\alpha}\psi)(t)
=\frac1{\Gamma(1-\alpha)}
\int_0^t(t-u)^{-\alpha}\psi'(u)\,du
\tag{5.6}
\]
diverges at $u=0$, since $(t-u)^{-\alpha}$ is continuous and positive near $0$ while $-\psi'(u)\sim\frac14u^{-3/2}$ has nonintegrable singularity. Hence the Caputo derivative of $\psi$ does not exist as a Lebesgue integral for any $0<\alpha<1$.

### 5.3 Global Hadamard integration fails for both theta kernels

For $f=\varphi$ or $f=\psi$, substitute $w=\log(t/u)$ in (1.6):
\[
(I_{0+}^{\alpha;H}f)(t)
=\frac1{\Gamma(\alpha)}
\int_0^\infty w^{\alpha-1}f(te^{-w})\,dw.
\tag{5.7}
\]
As $w\to\infty$, $te^{-w}\downarrow0$, so:
- for $f=\varphi$, $f(te^{-w})\to\frac12$ and the integrand is asymptotic to $\frac12w^{\alpha-1}$, whose integral diverges at $\infty$;
- for $f=\psi$, $f(te^{-w})\sim\frac12t^{-1/2}e^{w/2}$, so the divergence is even more severe.

Therefore the unregularized global Hadamard integral from $0$ does not exist for any $\alpha>0$ and any $t>0$. Subtracting the nonzero limit at $0$ would make the integral converge, but for $\varphi-\frac12$ the ordinary Mellin transform at the needed variable would converge only in $\Re z<0$ (because $\varphi-\frac12\to-\frac12$ at $\infty$), disjoint from the critical-strip variable $\Re z>0$. Thus the formal Hadamard Mellin multiplier $z^{-\alpha}$ cannot be applied globally to $\varphi$ without an additional cutoff or boundary correction. This is a direct obstruction to treating the Hadamard calculus as a global diagonalization on the theta kernel.

---

## 6. Positivity and local finite-data obstructions

### 6.1 Positivity of the kernel is automatic and cannot characterize RH

Because $\varphi(u)>0$ for every $u>0$ by (2.6), the kernel in (1.2) gives
\[
\bigl(I_{0+}^{\alpha}\varphi\bigr)(t)
=\frac1{\Gamma(\alpha)}\int_0^t(t-u)^{\alpha-1}\varphi(u)\,du>0
\qquad(t>0,\ \alpha>0).
\tag{6.1}
\]
Consequently, for every real $s\in(0,2)$,
\[
G_\alpha(s)=\int_0^\infty t^{s/2-\alpha-1}
\bigl(I_{0+}^{\alpha}\varphi\bigr)(t)\,dt>0.
\tag{6.2}
\]
This positivity is valid regardless of whether RH is true. Therefore the conditions
\[
\text{“}I_{0+}^{\alpha}\varphi(t)>0\text{ for all }t>0\text{”}
\quad\text{or}\quad
\text{“}G_\alpha(s)>0\text{ for all real }s\in(0,2)\text{”}
\]
are automatically true and cannot be equivalent to RH. Within the strip $0<\Re s<2$ (in particular in the critical strip) the zeros of $G_\alpha$ have nonzero imaginary part (real zeros exist only at $s=2(1+\alpha+k)>2$ for noninteger $\alpha>0$); their real parts are not controlled by the sign of the time-domain kernel.

### Counterexample 6.1 (a strictly positive kernel with off-critical Mellin zeros)

The phenomenon is not special to theta functions. Let $A>0$ and
\[
h_A(t)=e^{-t}+Ae^{-2t}>0\qquad(t>0).
\tag{6.3}
\]
Its Mellin transform converges for $\Re s>0$ and equals
\[
\mathcal M h_A(s)=\Gamma(s)\bigl(1+A\,2^{-s}\bigr).
\tag{6.4}
\]
Every zero of $1+A2^{-s}$ solves
\[
2^{-s}=-\frac1A.
\]
Writing $s=\sigma+i\tau$, this gives
\[
e^{-\sigma\log2}=\frac1A
\quad\Longrightarrow\quad
\sigma=\log_2 A,
\]
and
\[
e^{-i\tau\log2}=-1
\quad\Longrightarrow\quad
\tau=\frac{(2k+1)\pi}{\log2},\qquad k\in\mathbb Z.
\tag{6.5}
\]
For every $A\in(1,2)$, these zeros satisfy $0<\Re s=\log_2A<1$; they lie off $\Re s=\frac12$ unless $A=\sqrt2$. For instance, then $A=\frac32$ gives a strictly positive smooth kernel whose Mellin transform has zeros at
\[
s_k=\log_2\frac32+\frac{(2k+1)\pi i}{\log2},
\qquad \Re s_k=\log_2\frac32\approx0.58496\neq\frac12.
\tag{6.6}
\]
Thus positivity of a time-domain kernel plus a gamma prefactor does not force its Mellin zeros onto the critical line. Any proposed positivity criterion needs an additional arithmetic structure that this counterexample lacks; mere positivity cannot suffice.

### 6.2 Local jets at $0$ carry no zero information

By (2.4), all right derivatives of $\varphi$ at $0$ beyond the constant value vanish:
\[
\varphi(0+)=\frac12,\qquad
\varphi^{(k)}(0+)=0\quad(k\ge1).
\tag{6.7}
\]
Therefore:

- the Caputo initial data are the ordinary right derivatives $\varphi(0+)=\frac12$ and $\varphi^{(k)}(0+)=0$ for $k\ge1$; moreover the Caputo derivative itself is flat at $0$ and vanishes as $t\downarrow0$. Thus these local data are universal constants independent of zeta zeros;
- for every $\beta>0$, $I_{0+}^{\beta}\varphi(t)\sim t^\beta/(2\Gamma(\beta+1))\to0$ as $t\downarrow0$, so all Riemann–Liouville fractional initial values at $0$ vanish;
- the finitely many Taylor coefficients at $t=\infty$ obtained from $e^{-\pi n^2t}$ only determine finitely many of the Dirichlet coefficients $1; -1; 1; -1;\ldots$, not the location of infinitely many zeros.

The zeta zeros are encoded only in the global Mellin integral over all $t\in(0,\infty)$, not in any finite jet at $0$ or finite asymptotic data at $\infty$. This is a precise obstruction to “local/finite-data” fractional representations of individual zeros: any scheme that uses only finitely many ordinary or fractional derivatives at a point, or finitely many terms of the theta expansion, replaces the global function by a finite jet/truncation with no mechanism forcing the infinite zero set.

### 6.3 Finite point evaluations

Similarly, finitely many point evaluations $G_\alpha(s_1),\ldots,G_\alpha(s_N)$ determine only the finite products $A_\alpha(s_j)\eta(s_j)$. By the identity theorem for analytic functions, a finite set of point values and derivatives does not determine the zero set of a meromorphic function. The exact identities above therefore reduce any such finite data to finitely many values of $\eta$; they do not turn them into a finite certificate for RH. Certifying RH requires global control of $\eta$ or $\xi$, not finitely many fractional observations.

---

## 7. Numerical corroboration

The companion script `source_verify.py` checks, to approximately $3.6\times10^{-7}$ or better where quadrature is involved, the following:

1. the modular theta formulas (2.1)–(2.2) and the moments (2.7);
2. the fractional-integral identity (3.3) for several $\alpha>0$ and several real and complex $s$ in $0<\Re s<2$;
3. the non-alternating identity (3.12) for several $\alpha$ and $1<\Re s<2$;
4. the derivative identity (4.2), via the integration-by-parts reduction (4.5) and numerical evaluation of the fractional integral of order $n-\alpha$;
5. the forced zero $H_{2/3}(2/3)=0$ of Counterexample 4.3 and the off-critical zero (6.5) of $h_{3/2}$.

The saved output is in `source_verification_output.txt`. These computations corroborate the formulas symbolically/algebraically proved above; they are not part of the proofs.

---

## 8. What remains open and limitations

1. **RH itself remains open.** None of the identities above proves RH. The equivalence (3.7) is a zero-set reformulation: because $A_\alpha(s)$ is explicitly holomorphic and nonvanishing in the critical strip, knowing that $G_\alpha$ has its zeros on $\Re s=\frac12$ is logically the same problem as knowing it for $\zeta$, merely repackaged as a Mellin integral. No sign or positivity information emerges.

2. **No use for zero-free regions beyond the classical ones.** The fractional integral representation (3.3) has an absolutely convergent integral in the full critical strip, but it is a complex-valued Mellin integral. Positivity holds only on the real $s$-interval $(0,2)$, where $\eta(s)>0$ independently of RH. Establishing nonvanishing for complex $s$ requires estimates on the oscillatory integral, not a sign test.

3. **Finite combinations and finite truncations.** We proved that finite linear combinations of the same-target fractional observables still carry the factor $\eta(s)$ and can only add zeros. We did not attempt a classification of arbitrary nonlinear combinations or variable-order operators. Such operators would leave the linear Mellin-symbol class analyzed here and could produce different zero sets; nothing in this report rules out a useful non-linear construction, but neither does it provide one.

4. **Caputo and Hadamard domains.** The Caputo Mellin formula (4.10) converges only for $\Re s<0$; analytically continuing it to the critical strip necessarily introduces the boundary contribution that converts it into the Riemann–Liouville formula (4.2). Global Hadamard integration fails outright because $\varphi(0+)\neq0$. A cutoff-dependent or renormalized Hadamard calculus could be developed, but its boundary terms would be extra data not present in the usual zeta Mellin representation.

5. **Functional symmetry is broken.** The fractional transforms multiply $\xi(s)$ by a nonconstant gamma ratio (Corollary 3.4), so the resulting object does not satisfy the clean functional equation $\Xi(s)=\Xi(1-s)$ unless one divides the ratio out again. This is a structural reason why fractional-in-$t$ operations do not naturally produce a symmetric RH criterion.

6. **Numerical verification is finite.** The script verifies finite samples and error residuals; it cannot and does not certify any infinite zero statement.

---

## 9. Bottom line

Fractional Riemann–Liouville calculus of the alternating theta kernel contributes exact, sharp, and checkable integral identities:

- it produces an explicit Mellin representation of $\eta(s)$ (and hence $\zeta$ in the critical strip) valid in the maximal strip $0<\Re s<2$, with exact gamma-factor twist $\Gamma(1-s/2)/\Gamma(1+\alpha-s/2)$;
- fractional differentiation produces a second explicit twist, but also a forced real zero whose threshold is exactly the fractional part condition $\{\alpha\}>1/2$; this yields an unconditional counterexample to an overstrong zero-location claim;
- the non-alternating theta kernel and the Caputo/Hadamard choices have sharp convergence and boundary obstructions ($\Re s>1$, $\alpha=1/2$, local integrability failure, global Hadamard divergence);
- positivity of the fractional kernel is automatic and does not constrain zeta zeros.

Thus fractional calculus supplies clean exact representations and useful no-go/counterexample results, but the results here give no path to proving RH.

---

## References and prior inputs

See `references_source.md` for the classification into classical external tools, prior accepted project inputs consulted, and results proved independently in this report.
