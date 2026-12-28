# Necessary work passivity and the sharp active band of the fractional Maxwell kernel in linearised relativistic shear hydrodynamics

**Member m2, swarm smy5akore, direction d2.**

**Follow-up to Part VII of `results/relativistic_mechanics_findings.tex` (swarm `smy3daw2a`, member m1), Open Problem 4, and to the definition of a free-energy/dissipation pair in `results/friction_findings.tex`, equation (4.1).**

## Result in one paragraph

Let $1<\alpha<2$, $\eta>0$, $\tau>0$, and let
$$
\widehat G_\alpha(s)=\frac{\eta}{1+\tau^\alpha s^\alpha},
\qquad \operatorname{Re}s>0,
$$
be the fractional Maxwell relaxation kernel of Part VII of the volume (principal branch), with shear stress $\pi^{xy}=-G_\alpha*\theta$ for a shear rate $\theta(t)=\operatorname{Re}(\theta_0 e^{-i\omega t})$. Put
$$
\beta:=\frac{\pi(\alpha-1)}{2}\in\left(0,\frac{\pi}{2}\right),\qquad
a:=\sin\beta=-\cos\frac{\pi\alpha}{2}>0,\qquad
s_0:=\cos\beta=\sin\frac{\pi\alpha}{2}>0,
$$
and define
$$
\omega_c:=\tau^{-1}(\csc\beta)^{1/\alpha},\qquad
\omega_*:=\tau^{-1}\bigl(\cot(\beta/2)\bigr)^{1/\alpha}.
$$
Then:

1. **(Sharp active band.)** $\operatorname{Re}\widehat G_\alpha(i\omega)<0$ exactly for $\omega>\omega_c$, vanishes at $\omega=\omega_c$, and is positive for $0<\omega<\omega_c$. Moreover
   $$
   \operatorname{Re}\widehat G_\alpha(i\omega)\ge
   -\frac{\eta}{2}\bigl(\sec\beta-1\bigr)
   \qquad(\omega>0),
   $$
   with equality at the unique frequency $\omega=\omega_*$. Equivalently, the cycle work per unit volume of a harmonic shear rate is
   $$
   W(\omega):=-\int_0^{2\pi/\omega}\pi^{xy}(t)\theta(t)\,dt
   =\frac{\pi}{\omega}\,|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega),
   $$
   and is strictly negative exactly when $\omega>\omega_c$, attaining its unique minimum at $\omega=\omega_*$.
2. **(Necessary work passivity.)** Any scalar hereditary constitutive channel that admits a finite nonnegative stored energy $\Psi(t)\ge0$ and a nonnegative dissipation density $D(t)\ge0$ satisfying the isothermal Clausius--Duhem balance
   $$
   \dot\Psi(t)=-\pi^{xy}(t)\theta(t)-D(t)
   $$
   along every periodic steady-state history must satisfy $\operatorname{Re}\widehat G(i\omega)\ge0$ for all $\omega>0$.
3. **(No free-energy/storage rescue.)** Consequently, for every $1<\alpha<2$ the fractional Maxwell kernel admits no such free-energy/dissipation pair on any frequency $\omega>\omega_c$. Adding a free energy or storage functional cannot reinterpret the active kernel: repeated harmonic cycles at $\omega>\omega_c$ would decrease any finite nonnegative $\Psi$ by at least the positive amount $|W(\omega)|$ per cycle. In particular, no additive decomposition into a work-passive dissipative part and a conservative storage part with zero cycle work can reproduce $\widehat G_\alpha$.

This settles Open Problem 4 of Part VII of `results/relativistic_mechanics_findings.tex` in the negative for the linearised shear sector, with explicit sharp constants and endpoint limits. The proof is analytic (Sections 2--4); `verify.py` supplies deterministic symbolic and $60$-digit corroboration.

---

## 1. Setting and archived inputs

We work at linear order around a homogeneous equilibrium at rest in $3+1$-dimensional special relativity with $c=1$ and signature $(-+++)$, exactly as in Part VII of `results/relativistic_mechanics_findings.tex`. The following objects are quoted verbatim from that archive and are **not** re-proved here.

### 1.1 Shear sector and fractional Maxwell kernel

The transverse shear sector has linearised momentum equation (Part VII, (1.3)--(1.4))
$$
w\,\partial_t v_y+\partial_x\pi^{xy}=0,
\qquad
\pi^{xy}(t,x)=-\int_0^t G_T(t-s)\,\partial_x v_y(s,x)\,ds .
\tag{1.1}
$$
For a homogeneous shear rate $\theta:=\partial_x v_y$ (the scalar constitutive input; equivalently, each spatial Fourier mode of the archived linear system decouples through the same scalar relation between $\partial_x v_y$ and $\pi^{xy}$), the stress is $\pi=-G_T*\theta$. For the fractional Maxwell kernel (Part VII, Definition 1.1, equation (1.6)),
$$
\widehat G_\alpha(s)=\frac{\eta}{1+\tau^\alpha s^\alpha},
\qquad \eta>0,\quad \tau>0,\quad 0<\alpha<2,
\tag{1.2}
$$
with principal branch $s^\alpha=|s|^\alpha e^{i\alpha\arg s}$, $-\pi<\arg s<\pi$. The causal convolution is the primary definition; no initial-data convention enters the steady periodic calculation.

The archived Proposition 2.2 gives, for $\omega>0$,
$$
\operatorname{Re}\widehat G_\alpha(i\omega)
=\frac{\eta\bigl(1+\tau^\alpha\omega^\alpha\cos(\pi\alpha/2)\bigr)}
{\left|1+\tau^\alpha\omega^\alpha e^{i\pi\alpha/2}\right|^2},
\tag{1.3}
$$
and for $1<\alpha<2$ it gives $\operatorname{Re}\widehat G_\alpha(i\omega)<0$ when
$$
\omega>\omega_c^{\rm arch}:=\left(\frac{-1}{\tau^\alpha\cos(\pi\alpha/2)}\right)^{1/\alpha}.
\tag{1.4}
$$
The archived Corollary 2.3 (work passivity) states that for a sinusoidal shear rate $\theta(t)=\operatorname{Re}(\theta_0e^{-i\omega t})$ applied in steady state, with stress $\pi=-\widehat G_\alpha(-i\omega)\theta$ (conjugate of $\widehat G_\alpha(i\omega)$, since the kernel is real), the cycle-averaged power delivered by the stress is
$$
\mathcal P(\omega):=\lim_{T\to\infty}\frac1T\int_0^T(-\pi(t)\theta(t))\,dt
=\frac12|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega).
\tag{1.5}
$$
Thus $\mathcal P(\omega)<0$ for $\omega>\omega_c^{\rm arch}$ when $1<\alpha<2$.

### 1.2 Free-energy/dissipation pairs and the open problem

The definition of a free-energy/dissipation pair used below is the one in `results/friction_findings.tex`, Section 4.1, equation (4.1). In the scalar shear notation of (1.1), an isothermal Clausius--Duhem realization consists of a finite, locally absolutely continuous state functional $\Psi(t)\ge0$ (the stored free energy) and a dissipation density $D(t)\ge0$ such that, along every admissible smooth input history,
$$
\dot\Psi(t)=-\pi^{xy}(t)\theta(t)-D(t),
\tag{1.6}
$$
i.e. the mechanical input power $-\pi^{xy}\theta$ splits into stored-energy rate $\dot\Psi$ and nonnegative dissipation. No linearity, locality, quadratic form, or finite-dimensionality of $\Psi$ is assumed in the new theorem; $\Psi$ may depend on an arbitrary internal state/history. In the local rest frame at temperature $T>0$, equation (1.6) is the linearised isothermal form of the second law, with entropy production density $D/T\ge0$; we comment on the relativistic interpretation in Section 6.

Part VII, "What remains open", item 4 asks:

> **Open problem 4.** Whether the active kernel for $1<\alpha<2$ can be reinterpreted by adding a free energy/storage term (as in the prior work on non-CM passive kernels) or necessarily violates the second law in a relativistic setting is not decided here; the average-work criterion (2.5) is only one of the admissible passivity tests.

The theorem proved below shows that the cycle-work criterion is in fact a **necessary condition** for every Clausius--Duhem realization with finite nonnegative stored energy. Since the active kernel violates it on the explicit band $\omega>\omega_c$, no storage reinterpretation exists.

### 1.3 Notation and admissibility

For simplicity we write $T=2\pi/\omega$ for the period and identify the molecular stress sign with the archived convention: the mechanical power delivered to the medium is $-\pi^{xy}\theta$ as in (1.5)--(1.6). All functions are assumed locally integrable in time so that the balances hold a.e.; for smooth harmonic inputs no regularity issue arises. The stress in the periodic steady state is the periodic solution of the causal convolution with the periodic input extended to $-\infty$; for $1<\alpha<2$ this steady response is well defined because the singularities of $\widehat G_\alpha$ in the cut plane are the two simple poles
$$
s_\pm=\tau^{-1}e^{\pm i\pi/\alpha},
\qquad \operatorname{Re}s_\pm<0
\quad\left(\frac{\pi}{2}<\frac{\pi}{\alpha}<\pi\right),
\tag{1.7}
$$
and the remaining cut contribution is integrable (see also Section 3.4 below). This is consistent with the archived use of the steady state in (1.5). The full fluid dispersion relation, which has unstable roots at high wavenumber for $1<\alpha<2$ (Part VII, Theorem 3.2 and Theorem 4.2), is not needed for the constitutive thermodynamic test below.

---

## 2. Work passivity is necessary for every Clausius--Duhem realization

We first isolate the general energy-balance fact. It is independent of the particular fractional kernel.

### Lemma 2.1 (Cycle-work necessity)

Let $G$ be a real causal relaxation kernel and let $\widehat G(i\omega)$ denote its boundary value on the imaginary axis (in the sense of the steady periodic response). Fix $\omega>0$, $\theta_0\in\mathbb C\setminus\{0\}$, and let
$$
\theta(t)=\operatorname{Re}\bigl(\theta_0 e^{-i\omega t}\bigr),\qquad
\pi(t)=-\operatorname{Re}\bigl(\widehat G(-i\omega)\theta_0 e^{-i\omega t}\bigr)
\tag{2.1}
$$
be the periodic shear rate and stress in the steady state, with period $T=2\pi/\omega$.

1. Suppose there exist a finite, locally absolutely continuous functional $\Psi(t)\ge0$ and a density $D(t)\ge0$ satisfying (1.6) along this history for all $t$ (or a.e.). Then necessarily
   $$
   \operatorname{Re}\widehat G(i\omega)\ge0.
   \tag{2.2}
   $$
2. More generally, if $\Psi$ is only bounded below, $\inf_t\Psi(t)>-\infty$, the same conclusion holds.
3. If the particular solution in (2.1) has a $T$-periodic memory state, so that $\Psi(t+T)=\Psi(t)$, then
   $$
   \int_t^{t+T}D(s)\,ds
   =-\int_t^{t+T}\pi(s)\theta(s)\,ds
   =T\,\mathcal P(\omega)\ge0.
   \tag{2.3}
   $$

**Proof.** By (1.5) (which is a direct average of the real parts of (2.1); equivalently a direct integration),
$$
\int_0^T\bigl(-\pi(t)\theta(t)\bigr)\,dt
=T\mathcal P(\omega)
=\frac{\pi}{\omega}|\theta_0|^2\operatorname{Re}\widehat G(i\omega)=:W(\omega).
\tag{2.4}
$$
Integrate (1.6) from $t$ to $t+NT$ for an integer $N\ge1$. Because $\pi$ and $\theta$ are $T$-periodic,
$$
\Psi(t+NT)-\Psi(t)
=N W(\omega)-\int_t^{t+NT}D(s)\,ds
\le N W(\omega),
\tag{2.5}
$$
where the inequality uses $D\ge0$. If $W(\omega)<0$, then the right-hand side tends to $-\infty$ as $N\to\infty$. On the other hand, $\Psi(t+NT)\ge0$ and $\Psi(t)<\infty$ give
$$
\Psi(t+NT)-\Psi(t)\ge-\Psi(t),
\tag{2.6}
$$
a contradiction for large $N$. Hence $W(\omega)\ge0$, which is (2.2) because $|\theta_0|^2>0$ and $\pi/\omega>0$. If $\Psi$ is only bounded below, replace $-\Psi(t)$ in (2.6) by $\Psi(t)-\inf\Psi<\infty$; the same contradiction follows. Taking $N=1$ when the state repeats yields (2.3). $\square$

The lemma requires no constitutive model beyond the input-output map (2.1), no positivity of $\Psi$ beyond finiteness and a lower bound, and no structural assumption on the dissipative mechanism. It says that **work passivity on harmonic cycles is a necessary condition for any isothermal Clausius--Duhem realization**. The archive's phrase that (2.5) is "only one of the admissible passivity tests" is therefore sharpened: every free-energy/dissipation realization must pass this test.

### Remark 2.2 (Pointwise entropy production)

If one is given any $T$-periodic candidate state functional $\Psi(t)$ along the periodic response (not necessarily nonnegative) and *defines* $D_\Psi:=-\pi\theta-\dot\Psi$, then integrating over one period gives
$$
\frac1T\int_0^T D_\Psi(t)\,dt
=\frac1T W(\omega)
=\frac12|\theta_0|^2\operatorname{Re}\widehat G(i\omega).
\tag{2.7}
$$
When the right-hand side is negative, $D_\Psi<0$ on a set of positive measure in every period. Thus no choice of periodic storage term makes the entropy production nonnegative on average.

---

## 3. Sharp active band and exact minimum for the fractional Maxwell kernel

In this section we prove the exact constants announced in the result paragraph. All statements concern the archived formula (1.3); the new content is the exact threshold/minimum/monotonicity computation and its consequences.

### Theorem 3.1 (Sharp active band and minimum of $\operatorname{Re}\widehat G_\alpha$)

Let $\eta>0$, $\tau>0$ and $1<\alpha<2$. Put
$$
\beta:=\frac{\pi(\alpha-1)}{2}\in\left(0,\frac{\pi}{2}\right),\qquad
a:=\sin\beta=-\cos\frac{\pi\alpha}{2}\in(0,1),\qquad
s_0:=\cos\beta=\sin\frac{\pi\alpha}{2}=\sqrt{1-a^2}.
\tag{3.1}
$$
For $\omega>0$ set $x:=(\omega\tau)^\alpha>0$. Then:

1. **(Normal form.)**
   $$
   \operatorname{Re}\widehat G_\alpha(i\omega)
   =\eta\,f(x),\qquad
   f(x):=\frac{1-a x}{1-2a x+x^2}
   =\frac{1-a x}{(1-a x)^2+s_0^2 x^2}.
   \tag{3.2}
   $$
   In particular the denominator is strictly positive and
   $$
   \operatorname{Re}\widehat G_\alpha(i\omega)<0
   \iff 1-a x<0
   \iff \omega>\omega_c:=\tau^{-1}a^{-1/\alpha}
   =\tau^{-1}(\csc\beta)^{1/\alpha}.
   \tag{3.3}
   $$
   At $\omega=\omega_c$ one has $\operatorname{Re}\widehat G_\alpha(i\omega_c)=0$, and $\operatorname{Re}\widehat G_\alpha(i\omega)>0$ for $0<\omega<\omega_c$.
2. **(Monotonicity and exact minimum.)** The derivative is
   $$
   f'(x)=\frac{a x^2-2x+a}{(1-2a x+x^2)^2}
   =\frac{a\,(x-\tan(\beta/2))\,(x-\cot(\beta/2))}
   {(1-2a x+x^2)^2},
   \tag{3.4}
   $$
   and
   $$
   \tan\frac{\beta}{2}<\csc\beta<\cot\frac{\beta}{2}.
   \tag{3.5}
   $$
   Hence $f$ is strictly decreasing on $(x_c,\cot(\beta/2))$ and strictly increasing on $(\cot(\beta/2),\infty)$, where $x_c:=\csc\beta$, and
   $$
   \min_{\omega>0}\operatorname{Re}\widehat G_\alpha(i\omega)
   =-\frac{\eta}{2}\bigl(\sec\beta-1\bigr)
   \quad\text{at the unique frequency}\quad
   \omega_*=\tau^{-1}\bigl(\cot(\beta/2)\bigr)^{1/\alpha}.
   \tag{3.6}
   $$
   Moreover $\operatorname{Re}\widehat G_\alpha(i\omega)\to0^-$ as $\omega\to\infty$ and $\operatorname{Re}\widehat G_\alpha(0^+)=\eta$; thus (3.6) is a global minimum over $\omega>0$.
3. **(Boundary values and limits.)**
   $$
   f(\csc\beta)=0,\qquad
   f(\cot(\beta/2))=-\frac{\sec\beta-1}{2},\qquad
   f(\tan(\beta/2))=\frac{\sec\beta+1}{2},
   \tag{3.7}
   $$
   and the sharp constants satisfy
   $$
   \begin{aligned}
   &\alpha\downarrow1\ (\beta\downarrow0):
   &&\omega_c\to\infty,\quad \omega_*\to\infty,\quad
   -\frac{\eta}{2}(\sec\beta-1)\to0^-;\\
   &\alpha\uparrow2\ (\beta\uparrow\pi/2):
   &&\omega_c\to\tau^{-1},\quad \omega_*\to\tau^{-1},\quad
   -\frac{\eta}{2}(\sec\beta-1)\to-\infty.
   \end{aligned}
   \tag{3.8}
   $$

**Proof.** From $\pi\alpha/2=\pi/2+\beta$ we have $\cos(\pi\alpha/2)=-\sin\beta=-a$ and $\sin(\pi\alpha/2)=\cos\beta=s_0$. Inserting into (1.3) with $x=(\omega\tau)^\alpha$ gives the numerator $\eta(1-ax)$ and denominator
$$
\left|1+x e^{i\pi\alpha/2}\right|^2
=1+2x\cos(\pi\alpha/2)+x^2
=1-2ax+x^2
=(1-ax)^2+s_0^2x^2,
\tag{3.9}
$$
because $a^2+s_0^2=1$. This proves (3.2). The denominator is a sum of squares and cannot vanish: $1-ax=0$ forces $s_0x=0$, impossible since $s_0>0$ and then $x=0$ would contradict $1=0$. Hence the sign is the sign of $1-ax$, proving (3.3) because $x=(\omega\tau)^\alpha$ is strictly increasing in $\omega$. At $x_c=1/a$ we have $f(x_c)=0$.

Differentiating $f$ gives
$$
f'(x)=\frac{-a(1-2ax+x^2)-(1-ax)(-2a+2x)}
{(1-2ax+x^2)^2}
=\frac{ax^2-2x+a}{(1-2ax+x^2)^2}.
$$
The numerator factors as $a(x-x_-)(x-x_+)$, where
$$
x_\pm=\frac{1\pm\sqrt{1-a^2}}{a}
=\frac{1\pm s_0}{a}.
\tag{3.10}
$$
Using $a=\sin\beta$, $s_0=\cos\beta$ and half-angle identities,
$$
x_-=\frac{1-\cos\beta}{\sin\beta}=\tan\frac{\beta}{2},\qquad
x_+=\frac{1+\cos\beta}{\sin\beta}=\cot\frac{\beta}{2}.
\tag{3.11}
$$
Furthermore
$$
x_c-x_-=\csc\beta-\tan\frac{\beta}{2}
=\frac{1-(1-\cos\beta)}{\sin\beta}
=\frac{\cos\beta}{\sin\beta}=\cot\beta>0,
$$
and similarly $x_+-x_c=\cot\beta>0$ since $(1+\cos\beta)-1=\cos\beta>0$. This proves (3.5). Since $a>0$, $f'(x)<0$ for $x\in(x_c,x_+)$ and $f'(x)>0$ for $x>x_+$. Therefore $f$ decreases from $f(x_c)=0$ to its unique minimum at $x_+$ on the active band, then increases toward $\lim_{x\to\infty}f(x)=0^-$. Evaluating at $x_+$:
$$
f(x_+)=\frac{1-\sin\beta\,\cot(\beta/2)}
{1-2\sin\beta\,\cot(\beta/2)+\cot^2(\beta/2)}.
$$
Using $\cot(\beta/2)=(1+\cos\beta)/\sin\beta$, the numerator equals $-\cos\beta=-\!s_0$, while direct half-angle simplification gives
$$
f\!\left(\cot\frac{\beta}{2}\right)
=-\frac{1-\cos\beta}{2\cos\beta}
=-\frac{\sec\beta-1}{2},
$$
which also proves (3.6) (see `verify.py`, symbolic checks). The value at $x_-$ is obtained identically: $f(\tan(\beta/2))=(\sec\beta+1)/2$. Since $x=\cot(\beta/2)$ corresponds uniquely to $\omega_*$, (3.6) follows. The limits (3.8) are immediate from $\cos\beta\to1$, $\cos\beta\to0^+$, $\sin\beta\to0^+$, $\sin\beta\to1$ in (3.3) and (3.6). $\square$

### Corollary 3.2 (Extremal cycle work)

For a harmonic shear rate $\theta(t)=\operatorname{Re}(\theta_0 e^{-i\omega t})$, (2.4) and Theorem 3.1 give
$$
W(\omega)=\frac{\pi}{\omega}|\theta_0|^2\operatorname{Re}\widehat G_\alpha(i\omega)
=\frac{\pi\eta}{\omega}|\theta_0|^2 f\bigl((\omega\tau)^\alpha\bigr).
\tag{3.12}
$$
Thus $W(\omega)<0$ exactly for $\omega>\omega_c$, and the unique most negative cycle work occurs at $\omega=\omega_*$:
$$
W_*(\theta_0):=W(\omega_*)
=-\frac{\pi\eta}{\omega_*}|\theta_0|^2\frac{\sec\beta-1}{2}<0.
\tag{3.13}
$$
For every $\omega>0$, the following sharp uniform bound holds:
$$
W(\omega)\ge-\frac{\pi\eta}{\omega_*}|\theta_0|^2\frac{\sec\beta-1}{2},
\tag{3.14}
$$
with equality only at $\omega=\omega_*$. At $\omega=\omega_c$, $W=0$; for $0<\omega<\omega_c$, $W>0$.

### Remark 3.3 (Endpoint orders)

At $\alpha=1$ the kernel is $G_1(t)=(\eta/\tau)e^{-t/\tau}$ and
$\operatorname{Re}\widehat G_1(i\omega)=\eta/(1+\omega^2\tau^2)>0$ for all $\omega$, consistently with $\beta=0$ and $\omega_c=\infty$. At $\alpha=2$ (outside the open range but included in Part VII, Proposition 2.2(iii)) one has formally $\operatorname{Re}\widehat G_2(i\omega)=\eta/(1-\tau^2\omega^2)<0$ for $\omega>1/\tau$, with a pole at $\omega=1/\tau$; formula (3.8) reflects the blow-up of the minimum as $\alpha\uparrow2$. For $0<\alpha<1$ Part VII Proposition 2.1--2.2 gives complete monotonicity and $\operatorname{Re}\widehat G_\alpha(i\omega)>0$ for all $\omega>0$.

### Remark 3.4 (Steady-state well-definedness for $1<\alpha<2$)

The singularities of $\widehat G_\alpha(s)=\eta/(1+\tau^\alpha s^\alpha)$ in the cut plane are the two simple zeros of $1+\tau^\alpha s^\alpha$,
$s_\pm=\tau^{-1}e^{\pm i\pi/\alpha}$. Since $1<\alpha<2$, $\pi/2<\pi/\alpha<\pi$, so $\operatorname{Re}s_\pm<0$. The boundary value $\widehat G_\alpha(i\omega)$ used in (1.5) is the limit from $\operatorname{Re}s>0$ and is finite for every $\omega>0$: the denominator $1+\tau^\alpha(i\omega)^\alpha=1+x e^{i\pi\alpha/2}$ has modulus squared $(1-ax)^2+s_0^2x^2>0$ as shown in (3.9).

For completeness, the causal relaxation modulus itself may be represented by deforming the Bromwich contour to the cut $(-\infty,0]$ and picking up the two simple poles:
$$
G_\alpha(t)
=-\frac{\eta}{\alpha}\sum_{\sigma=s_+,s_-}\sigma e^{\sigma t}
-\frac1\pi\int_0^\infty e^{-rt}
\operatorname{Im}\widehat G_\alpha(-r+i0)\,dr
\qquad(t>0),
\tag{3.15}
$$
where
$$
-\operatorname{Im}\widehat G_\alpha(-r+i0)
=\frac{\eta\,\tau^\alpha r^\alpha\sin(\pi\alpha)}
{|1+\tau^\alpha r^\alpha e^{i\pi\alpha}|^2}.
\tag{3.16}
$$
Here $\operatorname{Re}\sigma=\tau^{-1}\cos(\pi/\alpha)<0$, so the first sum is exponentially decaying. In the cut integral the denominator is bounded below by a positive constant for $r$ near $0$, while as $r\to\infty$ the integrand is $O(r^{-\alpha})$; since $\alpha>1$, the cut contribution is integrable in $r$ and bounded by an $L^1$ function of $r$ independent of $t$ (indeed $e^{-rt}\le1$). Hence $G_\alpha\in L^1(0,\infty)$ for $1<\alpha<2$. Consequently the causal convolution $\int_0^\infty G_\alpha(r)\theta(t-r)\,dr$ with a bounded periodic $\theta$ converges absolutely and defines the unique bounded periodic steady stress; its Laplace--Fourier boundary value is $\widehat G_\alpha(i\omega)$, giving (2.1) and (1.5). In particular no resonance occurs for $1<\alpha<2$. At $\alpha=2$ the poles reach the imaginary axis, which is why the endpoint $\alpha=2$ is treated only as a formal limit here.

---

## 4. Main no-go theorem: no free-energy/storage reinterpretation

### Theorem 4.1 (Second-law obstruction for the active fractional Maxwell kernel)

Let $1<\alpha<2$, $\eta>0$, $\tau>0$. Let $\omega>\omega_c$ and let
$\theta(t)=\operatorname{Re}(\theta_0e^{-i\omega t})$ with $\theta_0\ne0$, with the associated steady-state shear stress $\pi^{xy}(t)$ from (1.2) and (2.1). Then there do **not** exist a finite nonnegative state functional $\Psi(t)\ge0$ and a dissipation density $D(t)\ge0$ satisfying the Clausius--Duhem balance
$$
\dot\Psi(t)=-\pi^{xy}(t)\theta(t)-D(t)
\tag{4.1}
$$
along this periodic history. The same conclusion holds if $\Psi$ is only bounded below, and it holds for every single frequency $\omega>\omega_c$ separately.

**Proof.** Suppose such $\Psi,D$ exist. Lemma 2.1 applied to (2.1) gives $\operatorname{Re}\widehat G_\alpha(i\omega)\ge0$. But Theorem 3.1(1) gives $\operatorname{Re}\widehat G_\alpha(i\omega)<0$ for $\omega>\omega_c$. Contradiction. $\square$

### Corollary 4.2 (Quantitative depletion and entropy-production sign)

In the setting of Theorem 4.1, let $T=2\pi/\omega$, $P(\omega)=\mathcal P(\omega)<0$ and $W(\omega)=T P(\omega)<0$.

1. If $\Psi(t)\ge0$ is finite, then no trajectory of the balance (4.1) with $D\ge0$ can exist for more than
   $$
   N_{\max}:= \left\lfloor\frac{\Psi(t)}{T\,|P(\omega)|}\right\rfloor
   =\left\lfloor\frac{\Psi(t)}{|W(\omega)|}\right\rfloor
   \tag{4.2}
   $$
   complete periods: (2.5) gives
   $$
   0\le\Psi(t+NT)\le\Psi(t)+N W(\omega),
   \qquad\text{so}\qquad
   N\le\frac{\Psi(t)}{|W(\omega)|}.
   \tag{4.3}
   $$
   In particular, an indefinite sinusoidal operation at any active frequency is impossible with finite stored energy and nonnegative dissipation. The largest |W| is at $\omega=\omega_*$ by Corollary 3.2.
2. If one proposes any $T$-periodic state functional $\Psi$ (not necessarily nonnegative) and sets $D:=-\pi^{xy}\theta-\dot\Psi$, then
   $$
   \frac1T\int_0^T D(t)\,dt=P(\omega)<0,
   \tag{4.4}
   $$
   so $D<0$ on a set of positive measure in every period. Thus no periodic storage term can make the entropy production nonnegative on average.

### Corollary 4.3 (No additive storage + dissipative decomposition)

There is no decomposition of the boundary transfer function on the imaginary axis,
$$
\widehat G_\alpha(i\omega)=\widehat G_d(i\omega)+\widehat G_s(i\omega)
\qquad(\omega>0),
\tag{4.5}
$$
where $\widehat G_d$ is work-passive, $\operatorname{Re}\widehat G_d(i\omega)\ge0$ for all $\omega>0$, and $\widehat G_s$ is a conservative linear storage contribution with zero cycle work at every frequency, $\operatorname{Re}\widehat G_s(i\omega)=0$ for all $\omega>0$ (in particular a purely elastic response). Indeed, summing real parts would give
$\operatorname{Re}\widehat G_\alpha(i\omega)=\operatorname{Re}\widehat G_d(i\omega)\ge0$ for all $\omega>0$, contradicting Theorem 3.1(1) on $(\omega_c,\infty)$.

**Interpretation.** Part VII's open question asked whether a free-energy/storage term could reinterpret the active kernel, as happens in certain *passive* non-completely-monotone kernels of the friction findings where work passivity remains true while an apparent storage modulus may be negative (`results/friction_findings.tex`, Corollary 3.5 and Remark 3.6). The present result shows that the fractional Maxwell kernel with $1<\alpha<2$ is in a strictly worse class: its cycle work itself is negative at explicit frequencies, and Lemma 2.1 shows that no choice of free-energy functional can repair a negative cycle work. The archived average-work test is not merely one test among several; it is necessary for any Clausius--Duhem realization. The positivity of the kernel and of the free-energy pair for $0<\alpha\le1$ (where $G_\alpha$ is completely monotone and admits the positive Maxwell--Wiechert realization of `results/friction_findings.tex`, Theorem 4.1) shows that this obstruction is genuinely tied to the active range $1<\alpha<2$.

---

## 5. Sharpness and endpoint discussion

1. **Sharpness of the frequency threshold.** Theorem 3.1 gives an exact threshold: for $0<\omega<\omega_c$ the cycle work is strictly positive and Lemma 2.1 imposes no obstruction; at $\omega=\omega_c$ the work vanishes. Thus the no-go band $(\omega_c,\infty)$ is optimal for the fractional Maxwell family, and the constant $\omega_c$ cannot be replaced by a larger one. The most negative work occurs at the explicit frequency $\omega_*$ and the sharp uniform lower bound (3.14) holds with equality exactly there.
2. **Sharpness across the order.** For $0<\alpha\le1$, $G_\alpha$ is completely monotone (Part VII Proposition 2.1 for $0<\alpha<1$ and the exponential for $\alpha=1$), and `results/friction_findings.tex` Theorem 4.1 constructs a positive free-energy/dissipation pair with $\Psi\ge0$, $D\ge0$. Hence the conclusion of Theorem 4.1 cannot be extended to $0<\alpha\le1$. As $\alpha\downarrow1$, the active band recedes to $\omega_c\to\infty$ and the minimum violation tends to $0^-$; as $\alpha\uparrow2$, the band reaches $(1/\tau,\infty)$ and the violation is unbounded below, matching the formal $\alpha=2$ formula.
3. **Non-CM passive kernels versus active kernels.** The non-completely-monotone examples of `results/friction_findings.tex` (e.g. the damped oscillator $\widehat G(p)=p/(p^2+p+1)$ of Proposition 4.4, or the compactly supported kernel $G_*$) are *work-passive*: $\operatorname{Re}\widehat G(i\omega)\ge0$ for all $\omega$, even though $G$ is not completely monotone and an apparent frequency-wise storage modulus can be negative. Lemma 2.1 is consistent with those examples; our no-go applies only to the stronger failure $\operatorname{Re}\widehat G(i\omega)<0$ on the active band. This answers the precise contrast behind Open Problem 4.
4. **Relativistic interpretation.** The balance (4.1) is written in the local rest frame at linear order around a homogeneous equilibrium, exactly the setting of Part VII's shear sector. In that frame the local entropy production density is $(-\pi^{xy}\theta)/T$ (with $T>0$ the equilibrium temperature), so a negative cycle integral means negative entropy production averaged over the cycle. Since the perturbation is evaluated at linear order in the rest frame, the conclusion is a statement about the linearised special-relativistic viscous fluid; no nonlinear or curved-spacetime extension is asserted.

---

## 6. Scope, limitations, and what is not claimed

* **What is proved.** For $1<\alpha<2$: the exact active frequency band $\omega>\omega_c$, the exact minimum of $\operatorname{Re}\widehat G_\alpha(i\omega)$ with unique attainer $\omega_*$, the exact extremal cycle work, the necessity of work passivity for any finite nonnegative Clausius--Duhem pair along periodic harmonic histories, and the consequent non-existence of a free-energy/dissipation or additive storage+dissipative reinterpretation of the fractional Maxwell kernel on $\omega>\omega_c$. This answers Open Problem 4 of Part VII of `results/relativistic_mechanics_findings.tex` in the negative for the linearised shear sector.
* **What is not claimed.** We do not claim that every work-passive kernel admits a positive free-energy realization; only necessity is proved, while existence for completely monotone kernels is quoted from the friction findings. We do not treat nonlinear constitutive laws, finite amplitude, rotating or anisotropic backgrounds, magnetic fields, bulk/shear coupling beyond the scalar channel, or nonlinear shock/global well-posedness. We do not prove or disprove any statement about the full unstable-mode evolution of the coupled fluid; the thermodynamic test uses an externally imposed periodic shear rate exactly as in the archived work-passivity criterion. The balance (1.6) is for the autonomous constitutive channel with no energy source other than the mechanical input $-\pi^{xy}\theta$; external reservoirs or additional source terms would modify it and are not covered. We do not analyse non-isothermal heat conduction, temperature gradients, or the full covariant Israel--Stewart entropy current. For $\alpha=2$ the kernel has poles on the imaginary axis and is excluded from the theorem, although the formal limit is recorded. No literature-priority claim is made; no open conjecture is proved or disproved. Numerical checks in `verify.py` are corroborative, not substitutes for the analytic proof.

---

## 7. Deterministic verification

`verify.py` (run from this directory, saved output in `verify_output.txt`) performs deterministic symbolic and high-precision checks:

1. **SymPy identities:** the rationalized form of $\operatorname{Re}[1/(1+A(c+is))]$, the denominator identity $(1-ax)^2+s_0^2x^2$, the derivative formula (3.4), the factorization and half-angle identities (3.5), the values (3.7), and the endpoint limits (3.8).
2. **mpmath (60 decimal digits):** for $\alpha\in\{1.05,1.15,\ldots,1.95\}$ with $\eta=1.3$, $\tau=0.8$, checks the exact complex-power formula against (3.2), the threshold identities $|\operatorname{Re}\widehat G_\alpha(i\omega_c)|<10^{-48}$, positivity below $\omega_c$ and negativity above, the exact minimum $-\eta(\sec\beta-1)/2$ at $\omega_*$ to $10^{-48}$, and a sampled lower bound over an extended frequency grid.
3. **Explicit $\alpha=3/2$ sample with $\eta=\tau=1$:** $\omega_c=2^{1/3}$, $\omega_*=(1+\sqrt2)^{2/3}$, $\min\operatorname{Re}\widehat G_\alpha=-(\sqrt2-1)/2$; the residue-cut formula (3.15)--(3.16) is also checked against numerical inverse Laplace transform to better than $10^{-35}$.
4. **Sign-convention check:** exact integration for the $\alpha=1$ exponential kernel $G_1(t)=e^{-t/\tau}$ verifies that $\mathcal P=\frac12|\theta_0|^2\operatorname{Re}\widehat G(i\omega)$ and $W=\frac{\pi}{\omega}|\theta_0|^2\operatorname{Re}\widehat G>0$.
5. **Depletion arithmetic:** for $\alpha=3/2$, $\omega=2>\omega_c$, prints $P<0$, $W<0$, and verifies (4.3).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED` and reproduces by running `python3 verify.py`.
