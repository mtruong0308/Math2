# Fractional Klein–Gordon wave operators: unitary energy-space evolution, failure of finite propagation, and sharp superluminal dispersion thresholds

**Member:** m4, swarm `smy3ieoz7`.  
**Status:** self-contained exact results for the free fractional Klein–Gordon (KG) equation on $\mathbb R^d$ and on the torus, with complete proofs and numerical checks in `verify.py` / `verification_output.txt`. No interacting theory, nonlinearity, or quantization is treated. I make no claim of physical replacement for standard quantum field theory and no claim of priority in the literature; see `references.md`.

## 0. Scope

The standard Klein–Gordon equation
\[
c^{-2}\partial_t^2\psi-\Delta\psi+\mu^2\psi=0,\qquad \mu=\frac{mc}{\hbar},
\]
has three properties that are usually conflated: (i) it is a well-posed unitary evolution in a positive energy norm; (ii) it has finite propagation speed $c$; (iii) its dispersion $\omega=c\sqrt{|p|^2+\mu^2}$ is Lorentz invariant.  Replacing $-\Delta$ by the fractional Riesz operator $(-\Delta)^{\alpha/2}$ separates these properties.  We prove:

- fractional **space** order $\alpha\in(0,2]$ preserves (i): there is a positive conserved energy and a unitary flow in the natural energy space, with exact Fourier and torus propagators;
- it destroys (ii) for **every** $0<\alpha<2$: the cosine propagator kernel is never compactly supported (Paley–Wiener argument), while $\alpha=2$ is the unique order with finite propagation;
- it destroys (iii) and gives sharp group-velocity criteria: superluminal group velocities occur for all mass parameters when $\alpha<1$, iff $\eta<\frac12$ when $\alpha=1$, and iff $\eta<\eta_c(\alpha)$ for $1<\alpha<2$, with an exact formula for $\eta_c$; $\alpha=2$ is uniformly subluminal;
- in superluminal regimes stationary phase gives explicit algebraic oscillatory tails outside the light cone.

The fractional equation also requires an explicit length/momentum scale $\kappa_*$ for dimensional consistency when $\alpha\ne2$.

---

## 1. Definitions, conventions, and dimensional analysis

### 1.1 Fourier convention and fractional Laplacian

For $f\in\mathcal S(\mathbb R^d)$ set
\[
\hat f(p)=\int_{\mathbb R^d} e^{-ip\cdot x}f(x)\,dx,\qquad
f(x)=\int_{\mathbb R^d} e^{ip\cdot x}\hat f(p)\,\frac{dp}{(2\pi)^d}.
\]
Then Plancherel's identity is $\|f\|_2^2=\int|\hat f(p)|^2\,dp/(2\pi)^d$. For $0<\alpha\le2$ define the fractional Laplacian by
\[
\widehat{(-\Delta)^{\alpha/2}f}(p)=|p|^{\alpha}\hat f(p),\qquad
D\bigl((-\Delta)^{\alpha/2}\bigr)=H^{\alpha}(\mathbb R^d)
=\Bigl\{f\in L^2(\mathbb R^d):\int |p|^{2\alpha}|\hat f(p)|^2\frac{dp}{(2\pi)^d}<\infty\Bigr\}.
\]
For $\alpha=2$ this is $-\Delta$; for $0<\alpha<2$ the operator is nonlocal. This is the standard Riesz fractional Laplacian. No integral representation is needed below.

### 1.2 The dimensionally consistent fractional Klein–Gordon equation

Let $c>0$ be a speed, $\kappa_*>0$ a wavenumber scale (dimension $L^{-1}$), and $\mu=mc/\hbar\ge0$ (dimension $L^{-1}$). The equation studied here is
\[
\boxed{\;c^{-2}\partial_t^2\psi+\kappa_*^{\,2-\alpha}(-\Delta)^{\alpha/2}\psi+\mu^2\psi=0,\qquad 0<\alpha\le2.\;}\tag{KG$_\alpha$}
\]

**Dimensional lemma 1.1.** In units of length $L$ and time $T$: $[\kappa_*]=L^{-1}$, $[(-\Delta)^{\alpha/2}]=L^{-\alpha}$, $[c]=LT^{-1}$, $[\mu]=L^{-1}$. Hence each of
\[
c^{-2}\partial_t^2,\qquad \kappa_*^{2-\alpha}(-\Delta)^{\alpha/2},\qquad \mu^2
\]
has dimension $L^{-2}$.

Moreover, the naive dimensionless-scale-free replacement $c^{-2}\partial_t^2+(-\Delta)^{\alpha/2}+\mu^2$ is dimensionally inconsistent for $\alpha\ne2$: $c^2(-\Delta)^{\alpha/2}$ has dimension $L^{2-\alpha}T^{-2}$, which equals $T^{-2}$ only for $\alpha=2$. Thus for $\alpha\ne2$ a scale $\kappa_*$ is unavoidable. At $\alpha=2$ the coefficient $\kappa_*^0=1$ disappears and (KG$_2$) is the standard KG equation.

*Proof.* Immediate from the exponents: $c^{-2}\partial_t^2$ gives $L^{-2}T^2\cdot T^{-2}=L^{-2}$; $\kappa_*^{2-\alpha}(-\Delta)^{\alpha/2}$ gives $L^{\alpha-2}L^{-\alpha}=L^{-2}$; $\mu^2$ gives $L^{-2}$. The remaining assertion follows since $c^2(-\Delta)^{\alpha/2}$ has exponent $L^{2-\alpha}T^{-2}$. $\square$

Put
\[
A_\alpha:=\kappa_*^{2-\alpha}(-\Delta)^{\alpha/2}+\mu^2,\qquad
\omega_\alpha(p):=c\sqrt{\kappa_*^{2-\alpha}|p|^\alpha+\mu^2}.
\tag{1.1}
\]
With the dimensionless variables
\[
q=\frac{|p|}{\kappa_*},\qquad \eta=\frac{\mu}{\kappa_*}>0,
\tag{1.2}
\]
one has
\[
\omega_\alpha(p)=c\kappa_*\sqrt{q^\alpha+\eta^2}.
\tag{1.3}
\]
Changing $\kappa_*$ is not a symmetry of (KG$_\alpha$) for $\alpha\ne2$: it changes the ratio between the fractional kinetic term and the mass term, measured by $\eta$.

---

## 2. Energy-space evolution: what fractional space order preserves

### Theorem 2.1 (well-posed unitary evolution and positive energy)

Let $0<\alpha\le2$, $c>0$, $\kappa_*>0$, $\mu\ge0$. Then:

1. $A_\alpha$ is a positive self-adjoint operator on $L^2(\mathbb R^d)$ with domain $H^\alpha(\mathbb R^d)$ and form domain $H^{\alpha/2}(\mathbb R^d)$.
2. For every $(f,g)\in H^{\alpha/2}(\mathbb R^d)\times L^2(\mathbb R^d)$ there is a unique solution $\psi\in C(\mathbb R;H^{\alpha/2})\cap C^1(\mathbb R;L^2)\cap C^2(\mathbb R;H^{-\alpha/2})$ of (KG$_\alpha$) with $\psi(0)=f$, $\partial_t\psi(0)=g$. In Fourier space it is
\[
\hat\psi(t,p)=\cos\!\bigl(\omega_\alpha(p)t\bigr)\hat f(p)
+\frac{\sin\!\bigl(\omega_\alpha(p)t\bigr)}{\omega_\alpha(p)}\,\hat g(p),
\tag{2.1}
\]
with $\sin(\omega t)/\omega$ interpreted as $t$ when $\omega=0$.
3. The positive energy
\[
\mathcal E_\alpha[\psi](t)
=\int_{\mathbb R^d}\left[\bigl(\kappa_*^{2-\alpha}|p|^\alpha+\mu^2\bigr)|\hat\psi(t,p)|^2
+\frac1{c^2}|\partial_t\hat\psi(t,p)|^2\right]\frac{dp}{(2\pi)^d}
\tag{2.2}
\]
is finite and independent of $t$.
4. The flow $(f,g)\mapsto(\psi(t),\partial_t\psi(t))$ is a strongly continuous unitary one-parameter group on the energy space
\[
\mathcal H_\alpha:=H^{\alpha/2}(\mathbb R^d)\times L^2(\mathbb R^d),
\qquad
\|(f,g)\|_{\mathcal H_\alpha}^2:=\|A_\alpha^{1/2}f\|_2^2+c^{-2}\|g\|_2^2 .
\tag{2.3}
\]
Its generator is the skew-adjoint block operator
\[
\mathcal L_\alpha=\begin{pmatrix}0&1\\-c^2A_\alpha&0\end{pmatrix}.
\tag{2.4}
\]
5. For complex solutions the charge
\[
Q(t):=\operatorname{Im}\int_{\mathbb R^d}\overline{\psi(t,x)}\,\partial_t\psi(t,x)\,dx
\tag{2.5}
\]
is independent of $t$. It is indefinite in sign and is not a probability.

*Proof.* (1) By the Fourier multiplier theorem for multiplication operators, $A_\alpha$ corresponds to multiplication by $\kappa_*^{2-\alpha}|p|^\alpha+\mu^2\ge0$; this is self-adjoint on its maximal domain, and the quadratic form is $q_\alpha(f)=\int(\kappa_*^{2-\alpha}|p|^\alpha+\mu^2)|\hat f|^2\,dp/(2\pi)^d$ with form domain $H^{\alpha/2}$.

(2) For each $p$, the Fourier transform of (KG$_\alpha$) is the harmonic oscillator equation
\[
\partial_t^2\hat\psi(t,p)+c^2\bigl(\kappa_*^{2-\alpha}|p|^\alpha+\mu^2\bigr)\hat\psi(t,p)=0,
\]
whose solution with data $(\hat f,\hat g)$ is (2.1). Because $(\kappa_*^{2-\alpha}|p|^\alpha+\mu^2)^{1/2}\hat f\in L^2$ and $\hat g\in L^2$, dominated convergence gives $\psi(t)\in H^{\alpha/2}$, $\partial_t\psi(t)\in L^2$; differentiating twice in $H^{-\alpha/2}$ gives the equation. More precisely, $\partial_t\hat\psi=-\omega_\alpha\sin(\omega_\alpha t)\hat f+\cos(\omega_\alpha t)\hat g$, and $\omega_\alpha\hat f\in L^2$ since $f\in H^{\alpha/2}$; also $\hat\psi$ is a combination of $L^2$-functions with multipliers bounded by $1$ (respectively $1/c$), so $\psi(t)\in H^{\alpha/2}$. For uniqueness, if two solutions with the stated regularity have zero initial data, their Fourier transforms satisfy an ordinary differential equation in $t$ with zero initial data for almost every $p$, hence vanish. This also gives the continuity statements.

(3) On each Fourier fiber, multiply $\partial_t^2\hat\psi=-\omega_\alpha^2\hat\psi$ by $\overline{\partial_t\hat\psi}$ and take the real part:
\[
\frac{d}{dt}\left(\omega_\alpha^2|\hat\psi|^2+|\partial_t\hat\psi|^2\right)=0.
\]
Since $\omega_\alpha^2=c^2(\kappa_*^{2-\alpha}|p|^\alpha+\mu^2)$, divide by $c^2$ and integrate in $p$; (2.2) is constant.

(4) Formula (2.1) shows that the map $(f,g)\mapsto(\psi(t),\partial_t\psi(t))$ is linear and bijective with inverse obtained by replacing $t$ by $-t$; by (3) it preserves the norm (2.3). Strong continuity follows by dominated convergence in Fourier space (or from the explicit spectral decomposition). The block operator (2.4) is skew-symmetric with respect to the inner product of $\mathcal H_\alpha$: with $A=A_\alpha$,
\[
\bigl\langle \mathcal L_\alpha(f,g),(f',g')\bigr\rangle_{\mathcal H_\alpha}
=\langle g,Af'\rangle-\langle Af,g'\rangle
=-\bigl\langle (f,g),\mathcal L_\alpha(f',g')\bigr\rangle_{\mathcal H_\alpha},
\]
on the natural dense domain; its skew-adjointness follows by Fourier diagonalization (each fiber gives a $2\times2$ rotation after the energy rescaling). Stone's theorem gives the unitary group, matching (2.1).

(5) Differentiate (2.5):
\[
\dot Q=\operatorname{Im}\int\left(|\psi_t|^2+\overline{\psi}\,\psi_{tt}-|\psi_t|^2-\psi\,\overline{\psi_{tt}}\right)dx.
\]
Using $\psi_{tt}=-c^2A_\alpha\psi$ and self-adjointness of $A_\alpha$,
\[
\dot Q=-c^2\operatorname{Im}\int\left(\overline{\psi}A_\alpha\psi-\psi A_\alpha\overline{\psi}\right)dx=0,
\]
because $\int\overline{\psi}A_\alpha\psi\,dx$ is real. For general energy-space data this computation is justified by approximating $(f,g)$ by $C_c^\infty$ data (for which $\psi(t)\in D(A_\alpha)$) and using that $Q$ is continuous in the energy norm. Indefiniteness follows from plane waves: $\psi=e^{i(p\cdot x\mp\omega_\alpha(p)t)}$ gives $Q=\mp\omega_\alpha(p)\int|\psi|^2$ (up to the chosen normalization). $\square$

### Proposition 2.2 (exact solvable torus model)

Let $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ and $e_n(x)=(2\pi)^{-d/2}e^{in\cdot x}$, $n\in\mathbb Z^d$. Then $(-\Delta)^{\alpha/2}e_n=|n|^\alpha e_n$. Writing $\psi(t,x)=\sum_{n\in\mathbb Z^d}\psi_n(t)e_n(x)$, equation (KG$_\alpha$) is equivalent to the family of oscillator equations
\[
\psi_n''(t)+c^2\bigl(\kappa_*^{\,2-\alpha}|n|^\alpha+\mu^2\bigr)\psi_n(t)=0,
\tag{2.6}
\]
with exact solution
\[
\psi_n(t)=\psi_n(0)\cos(\omega_n t)+\frac{\psi_n'(0)}{\omega_n}\sin(\omega_n t),
\qquad
\omega_n=c\sqrt{\kappa_*^{\,2-\alpha}|n|^\alpha+\mu^2},
\tag{2.7}
\]
and conserved energy
\[
E(t)=\sum_{n\in\mathbb Z^d}\left[
\bigl(\kappa_*^{\,2-\alpha}|n|^\alpha+\mu^2\bigr)|\psi_n(t)|^2
+\frac1{c^2}|\psi_n'(t)|^2\right].
\tag{2.8}
\]
This gives an explicit, non-perturbative solvable fractional KG model. At $\alpha=2$ the frequencies reduce to $c\sqrt{|n|^2+\mu^2}$, independent of $\kappa_*$.

*Proof.* Orthonormality of $e_n$ and the Fourier multiplier definition of $(-\Delta)^{\alpha/2}$ reduce the equation to (2.6); (2.7)–(2.8) follow by elementary differentiation. $\square$

---

## 3. Exact dispersion and sharp group-velocity thresholds

### Theorem 3.1 (dispersion and group velocity)

For a plane wave $\psi(t,x)=e^{i(p\cdot x-\omega t)}$ solving (KG$_\alpha$),
\[
\omega=\omega_\alpha(p)=c\sqrt{\kappa_*^{2-\alpha}|p|^\alpha+\mu^2}.
\tag{3.1}
\]
With $q=|p|/\kappa_*>0$ and $\eta=\mu/\kappa_*$, the group velocity is
\[
v_{g,\alpha}(p)=\nabla_p\omega_\alpha(p)
=c\,\beta_\alpha(q)\,\frac{p}{|p|},
\qquad
\beta_\alpha(q)=\frac{\alpha}{2}\frac{q^{\alpha-1}}{\sqrt{q^\alpha+\eta^2}},
\tag{3.2}
\]
so $|v_{g,\alpha}|=c\,\beta_\alpha(q)$.

*Proof.* Differentiate (3.1):
\[
\nabla_p\omega_\alpha(p)
=\frac{c}{2\sqrt{\kappa_*^{2-\alpha}|p|^\alpha+\mu^2}}\,
\kappa_*^{2-\alpha}\alpha |p|^{\alpha-1}\frac{p}{|p|}.
\]
Substituting $|p|=\kappa_*q$ gives (3.2). $\square$

### Theorem 3.2 (sharp thresholds for superluminal group velocity)

Assume $\eta=\mu/\kappa_*>0$ unless stated otherwise. Let $\beta_\alpha$ be as in (3.2).

1. **$0<\alpha<1$.** $\beta_\alpha$ is strictly decreasing on $(0,\infty)$ and
\[
\lim_{q\downarrow0}\beta_\alpha(q)=+\infty,\qquad \lim_{q\to\infty}\beta_\alpha(q)=0.
\]
Hence $\sup_{p}|v_{g,\alpha}(p)|=\infty$ for every $\eta>0$.

2. **$\alpha=1$.** $\beta_1(q)=\dfrac{1}{2\sqrt{q+\eta^2}}$ is strictly decreasing, so
\[
\sup_{p}|v_{g,1}(p)|=\lim_{q\downarrow0}c\beta_1(q)=\frac{c}{2\eta}.
\]
Thus a superluminal group velocity exists iff $\eta<\frac12$; at $\eta=\frac12$ the supremum equals $c$ and is not attained at a finite momentum; for $\eta>\frac12$ all group velocities are strictly below $c$. For $\eta=0$, $\beta_1(q)=(2\sqrt q)^{-1}\to\infty$ as $q\downarrow0$.

3. **$1<\alpha<2$.** $\beta_\alpha(0+)=\beta_\alpha(\infty)=0$, and $\beta_\alpha$ has a unique critical point on $(0,\infty)$:
\[
q_*(\alpha,\eta)=\left(\frac{2(\alpha-1)}{2-\alpha}\,\eta^2\right)^{1/\alpha}.
\tag{3.3}
\]
At this point
\[
\max_{q>0}\beta_\alpha(q)
=C(\alpha)\,\eta^{-(2-\alpha)/\alpha},
\qquad
C(\alpha):=\frac{\sqrt{\alpha(2-\alpha)}}{2}
\left(\frac{2(\alpha-1)}{2-\alpha}\right)^{(\alpha-1)/\alpha}.
\tag{3.4}
\]
Consequently
\[
\sup_{p}|v_{g,\alpha}(p)|>c
\iff \eta<\eta_c(\alpha):=C(\alpha)^{\alpha/(2-\alpha)}.
\tag{3.5}
\]
If $\eta=0$, then $\beta_\alpha(q)=\frac{\alpha}{2}q^{\alpha/2-1}\to\infty$ as $q\downarrow0$, so all massless fractional orders $0<\alpha<2$ have unbounded group velocity.

4. **$\alpha=2$.** $\beta_2(q)=q/\sqrt{q^2+\eta^2}<1$ for every finite $q$ when $\eta>0$, and $\lim_{q\to\infty}\beta_2(q)=1$. For $\eta=0$, $\beta_2(q)\equiv1$. Thus all finite-momentum group velocities are strictly subluminal.

In all cases $0<\alpha<2$,
\[
\beta_\alpha(q)\sim \frac{\alpha}{2}\,q^{\alpha/2-1}\longrightarrow0
\qquad(q\to\infty),
\tag{3.6}
\]
so the group velocity vanishes at arbitrarily high momentum, in contrast with the relativistic limit $\beta_2(q)\to1$.

*Proof.* Differentiate $\beta_\alpha$:
\[
\beta_\alpha'(q)=\frac{\alpha}{2}\,q^{\alpha-2}(q^\alpha+\eta^2)^{-3/2}
\left[\left(\frac{\alpha}{2}-1\right)q^\alpha+(\alpha-1)\eta^2\right].
\tag{3.7}
\]
For $0<\alpha<1$, both terms in brackets are negative, so $\beta_\alpha'<0$; the limits are immediate. For $\alpha=1$, (3.2) gives $\beta_1(q)=\frac12(q+\eta^2)^{-1/2}$. For $1<\alpha<2$, the bracket vanishes exactly when
\[
\left(\frac{2-\alpha}{2}\right)q^\alpha=(\alpha-1)\eta^2,
\]
which gives (3.3); the sign changes from positive to negative there, so it is the unique global maximum. Substituting $q_*^\alpha=\frac{2(\alpha-1)}{2-\alpha}\eta^2$ into (3.2) gives
\[
q_*^\alpha+\eta^2=\frac{\alpha}{2-\alpha}\eta^2,
\]
and hence (3.4). Equation (3.5) is the inequality $C(\alpha)\eta^{-(2-\alpha)/\alpha}>1$. For $\alpha=2$, (3.2) is $q/\sqrt{q^2+\eta^2}$. Formula (3.6) follows from $\beta_\alpha(q)\sim\frac\alpha2 q^{\alpha-1}/q^{\alpha/2}$. $\square$

**Remark 3.3 (numerical values).** For $1<\alpha<2$, $C(\alpha)<1$ in the tested range (see `verification_output.txt`), e.g.
\[
\eta_c(1.5)=0.1623797632\ldots,\quad
\eta_c(1.8)=0.0806215680\ldots,\quad
\eta_c(1.95)=0.0364173643\ldots .
\]
Thus for $1<\alpha<2$ superluminal group velocities occur precisely when the mass scale is small compared with the fractional momentum scale, $\mu/\kappa_*<\eta_c(\alpha)$. As $\alpha\uparrow2$, $\eta_c(\alpha)\downarrow0$, consistently with uniform subluminality at $\alpha=2$.

### Corollary 3.4 (only $\alpha=2$ is Lorentz-analytic at low momentum)

Let $\mu>0$. As $p\to0$,
\[
\omega_\alpha(p)
=c\mu+\frac{c\kappa_*^{2-\alpha}}{2\mu}|p|^\alpha+O(|p|^{2\alpha}).
\tag{3.8}
\]
For $0<\alpha<2$ the leading nonconstant term is the non-analytic function $|p|^\alpha$, whereas the Lorentz-invariant massive dispersion is $c\sqrt{|p|^2+\mu^2}=c\mu+\frac{c}{2\mu}|p|^2+O(|p|^4)$. If $\mu=0$,
\[
\omega_\alpha(p)=c\kappa_*^{(2-\alpha)/2}|p|^{\alpha/2},
\tag{3.9}
\]
which is linear in $|p|$ only for $\alpha=2$. Hence among orders $0<\alpha\le2$, only $\alpha=2$ can reproduce the Lorentz-invariant KG dispersion; no change of the scale $\kappa_*$ repairs this.

*Proof.* Expand $\sqrt{\mu^2+\kappa_*^{2-\alpha}|p|^\alpha}$ in powers of $|p|^\alpha/\mu^2$; (3.8) follows. Since $0<\alpha<2$, $|p|^\alpha$ is not $C^\infty$ at $p=0$ (and not even $C^1$ for $\alpha\le1$), so it cannot equal the analytic quadratic correction of the relativistic dispersion. Equation (3.9) is immediate. $\square$

---

## 4. Failure of finite propagation at every fractional order

### Theorem 4.1 (Paley–Wiener no-go)

Let $0<\alpha<2$, $\kappa_*>0$, $c>0$, $\mu\ge0$, and $t\ne0$. Let $K_{\alpha,t}$ be the distributional kernel of the cosine propagator
\[
\cos\!\left(tc\sqrt{A_\alpha}\right),
\]
i.e. the inverse Fourier transform of
\[
m_{\alpha,t}(p)=\cos\!\left(tc\sqrt{\kappa_*^{2-\alpha}|p|^\alpha+\mu^2}\right).
\tag{4.1}
\]
Then $K_{\alpha,t}$ is **not** compactly supported in $\mathbb R^d$. Consequently the propagator of (KG$_\alpha$) does not have finite propagation speed for any $0<\alpha<2$: finite propagation with a fixed speed would force the kernel of the cosine propagator (obtained as the limit of compactly supported smooth initial data converging to $\delta_0$) to be supported in a fixed ball.

*Proof.* By the Paley–Wiener–Schwartz theorem (see `references.md`), the Fourier transform of a compactly supported distribution extends to an entire function on $\mathbb C^d$. Thus it suffices to prove that $m_{\alpha,t}$ is not the restriction of an entire function. Restricting to a complex line if necessary, it suffices to treat $d=1$.

Let $F_0(w):=\cos\!\bigl(tc\sqrt{\mu^2+\kappa_*^{2-\alpha}w}\bigr)$, which is an entire function of $w$ because $\cos\sqrt{z}$ is entire in $z$. On the real line,
\[
m_{\alpha,t}(s)=F_0(|s|^\alpha),\qquad s\in\mathbb R.
\tag{4.2}
\]
Suppose $m_{\alpha,t}$ extended to an entire function $M$ on $\mathbb C$. Since $m_{\alpha,t}$ is even, the identity theorem gives $M(-s)=M(s)$, so $M(s)=H(s^2)$ for an entire function $H$ (an even entire function has only even Taylor powers). Put $\beta=\alpha/2\in(0,1)$ and $z=s^2>0$. Then
\[
H(z)=F_0(z^\beta),\qquad z>0.
\tag{4.3}
\]
We show (4.3) is impossible.

Write the Taylor expansion at $0$: $F_0(w)=F_0(0)+\sum_{k\ge1}c_kw^k$.

- If $\beta$ is irrational, (4.3) would give a Taylor expansion containing a nonzero fractional power $z^{k\beta}$ with $k\ge1$, impossible for the analytic function $H$.
- If $\beta=p/q$ in lowest terms with $q\ge2$, analyticity of $H$ at $0$ forces $c_k=0$ whenever $q\nmid k$; equivalently $F_0(w)$ would have to be an entire function of $w^q$.

We verify this never happens:

* If $\mu=0$, then $F_0(w)=\cos(tc\kappa_*^{(2-\alpha)/2}\sqrt w)=\sum_{n\ge0}(-1)^n a^{2n}w^n/(2n)!$ with $a=tc\kappa_*^{(2-\alpha)/2}\ne0$; hence $c_1=-a^2/2\ne0$ and $c_2=a^4/24\ne0$.
* If $\mu>0$ and $\sin(tc\mu)\ne0$, then
\[
c_1=F_0'(0)=-\frac{tc\kappa_*^{2-\alpha}}{2\mu}\sin(tc\mu)\ne0.
\]
* If $\mu>0$ and $\sin(tc\mu)=0$, let $\varepsilon=\cos(tc\mu)=\pm1$ and
\[
\delta(w)=tc\left(\sqrt{\mu^2+\kappa_*^{2-\alpha}w}-\mu\right)
=a_1w+a_2w^2+O(w^3),
\]
with $a_1=tc\kappa_*^{2-\alpha}/(2\mu)\ne0$ and $a_2=-tc\kappa_*^{2(2-\alpha)}/(8\mu^3)\ne0$. Then $F_0(w)=\varepsilon\cos\delta(w)$, so
\[
c_2=-\frac{\varepsilon a_1^2}{2}\ne0,\qquad c_3=-\varepsilon a_1a_2\ne0.
\]
In every case $F_0$ has nonzero Taylor coefficients at two consecutive integers (either $1$, or $2$ and $3$). No integer $q\ge2$ divides both, so $F_0$ is not a function of $w^q$. This contradiction proves that $m_{\alpha,t}$ is not entire, and hence $K_{\alpha,t}$ is not compactly supported. $\square$

### Corollary 4.2 (sharpness at $\alpha=2$)

For $\alpha=2$ and every $t\ne0$, the multipliers
\[
m^{(2)}_{\cos}(p)=\cos\!\left(tc\sqrt{|p|^2+\mu^2}\right),\qquad
m^{(2)}_{\sin}(p)=\frac{\sin\!\left(tc\sqrt{|p|^2+\mu^2}\right)}{c\sqrt{|p|^2+\mu^2}}
\]
are entire functions of $p\in\mathbb C^d$ of exponential type $ct$; explicitly
\[
\left|m^{(2)}_{\cos}(p)\right|,\ \left|m^{(2)}_{\sin}(p)\right|
\le C_{t,\mu}\exp(tc\,|\operatorname{Im}p|).
\]
By the converse Paley–Wiener–Schwartz theorem, their inverse Fourier transforms are supported in the closed ball $\{|x|\le ct\}$. Thus $\alpha=2$ is the unique order in $(0,2]$ with finite propagation speed $c$; for every $0<\alpha<2$ finite propagation fails.

*Proof.* The function $z\mapsto\cos(tc\sqrt{z})$ and $z\mapsto\sin(tc\sqrt{z})/\sqrt{z}$ are entire in $z=|p|^2+\mu^2$, hence entire in $p$; the growth estimate follows from $|\sqrt z|\le\sqrt{|z|}\le |p|+\mu$ and $|\cos z|,|\sin z|\le e^{|\operatorname{Im}z|}$, using $|\operatorname{Im}\sqrt z|\le|\sqrt z|\le|p|+\mu$. The support radius is the exponential type, here $ct$. $\square$

### Proposition 4.3 (stationary-phase tails outside the light cone)

Assume the parameters are in a superluminal regime of Theorem 3.2: either $0<\alpha\le1$ with $\eta<\frac12$ when $\alpha=1$ (any $\eta>0$ if $\alpha<1$), or $1<\alpha<2$ with $\eta<\eta_c(\alpha)$. Let $v_{\max}=\sup|v_{g,\alpha}|>c$ and choose a speed $v$ with $c<v<v_{\max}$ (for $\alpha<1$, any $v>c$). In $d=1$, let $p_1<\dots<p_m$ be the positive solutions of $\omega_\alpha'(p)=v$; here $m=1$ for $0<\alpha\le1$ and $m=2$ for $1<\alpha<2$. Then, as $t\to+\infty$,
\[
K_{\alpha,t}(tv)
\sim \frac{1}{\sqrt{2\pi t}}\sum_{j=1}^m
\frac{\cos\!\left(t\Phi_j+\frac{\pi}{4}\operatorname{sgn}\!\bigl(-\omega_\alpha''(p_j)\bigr)\right)}
{\sqrt{\bigl|\omega_\alpha''(p_j)\bigr|}},
\qquad
\Phi_j=v p_j-\omega_\alpha(p_j),
\tag{4.4}
\]
where all \(\omega_\alpha''(p_j)\ne0\). The right side is a nonzero trigonometric sum with distinct frequencies; in particular $K_{\alpha,t}(tv)\ne0$ along a sequence $t_n\to\infty$. Thus superluminal group velocities produce explicit algebraic oscillatory tails outside the light cone.

*Proof.* Write
\[
K_{\alpha,t}(x)=\frac{1}{2\pi}\int_{\mathbb R}e^{ipx}\cos(t\omega_\alpha(p))\,dp
=\frac{1}{4\pi}\int_{\mathbb R}\bigl(e^{i(px+t\omega_\alpha(p))}+e^{i(px-t\omega_\alpha(p))}\bigr)\,dp.
\]
For $x=tv$ the two phases are $t(\pm\omega_\alpha(p)+vp)$; their stationary points are $\pm p_j$ with $\omega_\alpha'(\pm p_j)=\pm v$ (since $\omega_\alpha$ is even). The second derivatives are $\mp\omega_\alpha''(p_j)\ne0$; nondegeneracy follows because $\omega_\alpha''(p)=c\kappa_*^{-1}\beta_\alpha'(q)$ with $\beta_\alpha'(q)\ne0$ away from the unique maximum $q_*$ of $\beta_\alpha$ (for $1<\alpha<2$ choose $v$ strictly below $v_{\max}$; for $\alpha\le1$, $\beta_\alpha'<0$ on $(0,\infty)$). Standard stationary phase (see `references.md`) gives
\[
\frac1{4\pi}\int e^{it(vp-\omega_\alpha(p))}\,dp
\sim \frac1{4\pi}\sqrt{\frac{2\pi}{t|\omega_\alpha''(p_j)|}}\,
e^{it\Phi_j+i\frac\pi4\operatorname{sgn}(-\omega_\alpha''(p_j))}
\]
for each positive root, while the term with $+ \omega_\alpha$ gives the complex conjugate. Adding gives (4.4). Endpoint contributions at $p=0$ are $O(t^{-1})$ (or smaller) and do not affect the $t^{-1/2}$ leading term. The frequencies $\Phi_j$ are distinct: for $1<\alpha<2$ the two roots lie on opposite sides of the maximum $q_*$ and $\Phi'(p)=v-\omega_\alpha'(p)$ has opposite signs, so $\Phi_1\ne\Phi_2$; for the single-root cases there is one phase. Hence the leading trigonometric sum is not identically zero. $\square$

**Remark 4.4.** A group velocity exceeding $c$ is a property of the dispersion relation, not by itself a signal-velocity theorem; the exact causality obstruction is the noncompact support proved in Theorem 4.1. In superluminal regimes the two statements combine: stationary phase gives an explicit nonzero tail along rays $|x|=vt$ with $c<v<v_{\max}$. At $\alpha=2$ the stationary points of $vp-\omega_2(p)$ exist only for $v<c$; for $v>c$ there are none and the kernel vanishes outside the light cone by Corollary 4.2. For $0<\alpha<2$, even in subluminal regimes where $v_{\max}\le c$ and real stationary points outside the cone are absent, Theorem 4.1 still proves that the kernel is not compactly supported; the tail in that case is not captured by real stationary phase.

---

## 5. What fractional calculus can and cannot contribute here

**Can (exact positive results).** A fractional **spatial** derivative of Riesz type in a second-order relativistic wave equation is compatible with:

- a self-adjoint positive spatial operator $A_\alpha$ and a well-posed unitary evolution in the positive energy space (Theorem 2.1);
- exact Fourier and torus mode solutions (Proposition 2.2), with positive conserved energy;
- explicit dispersion and group-velocity formulas (Theorems 3.1–3.2).

**Cannot (exact obstructions).**

- It cannot preserve finite propagation speed: for every $0<\alpha<2$ the cosine propagator kernel is not compactly supported (Theorem 4.1), while $\alpha=2$ is the unique finite-speed order (Corollary 4.2).
- It cannot preserve the Lorentz-invariant massive dispersion or its analytic quadratic low-momentum behavior unless $\alpha=2$ (Corollary 3.4).
- It is not uniformly subluminal: superluminal group velocities can always be produced by choosing the dimensionless mass $\eta$ small enough (Theorem 3.2); for $\alpha<1$ they are unavoidable at low momentum. In superluminal regimes the departure from causality is visible directly as algebraic stationary-phase tails (Proposition 4.3).
- It is not dimensionally consistent without a new scale $\kappa_*$ (Lemma 1.1).

These statements concern the free linear equation. They do not assert that fractional operators cannot model effective nonlocal or open systems; they isolate what fails if one insists on a relativistic, finite-speed, Lorentz-invariant single-particle wave equation with a positive conserved energy.

---

## 6. Open points

1. **Subluminal fractional tails.** For $0<\alpha<2$ with $v_{\max}\le c$ (e.g. $\alpha=1$, $\eta>\frac12$; or $1<\alpha<2$, $\eta>\eta_c$), Theorem 4.1 proves absence of compact support, but a sharp asymptotic decay rate outside the light cone is not obtained here. Complex stationary points of $v p-\omega_\alpha(p)$ should govern those tails.
2. **Interacting fractional KG.** Adding a potential $V$ or a nonlinearity raises local well-posedness, energy estimates and renormalization; finite propagation already fails for the free part.
3. **Fractional Dirac and Maxwell systems.** Fractional powers of first-order Dirac operators and nonlocal gauge theories require separate tensor/spinor constructions and constraint analysis; they are not covered by the scalar results here.
4. **Quantization and positive-energy Hilbert space.** The free classical energy is positive, but a second-quantized theory with fractional dispersion is not Lorentz invariant (Corollary 3.4); its vacuum and positivity properties are open.
5. **Literature priority.** Literature search was unavailable in this environment; no novelty of the individual identities beyond their self-contained derivation is claimed.

---

## 7. Numerical verification

The script `verify.py` uses only `numpy`, `scipy`, `mpmath`, and `sympy`; deterministic output is saved in `verification_output.txt`. It checks:

1. the dimensional exponent identities of Lemma 1.1;
2. the group-velocity formula (3.2), the interior maximum (3.3)–(3.4), the threshold (3.5), the $\alpha=1$ threshold, the $\alpha<1$ divergence, and the $\alpha=2$ subluminal limit;
3. the exact torus propagator (2.7) and energy conservation (2.8) to machine precision;
4. the nonvanishing Taylor coefficients and monodromy used in the Paley–Wiener lemma (at $\alpha=0.5,1,1.5$);
5. the stationary points and nonzero curvatures entering (4.4);
6. a direct FFT evaluation of the wave packet with Gaussian momentum profile at $\alpha=1.5$, $\eta=0.1$, $v/c=1.1$: at $t=3200$ ($x=1.1\,ct$) the direct value is $4.3302\times10^{-3}$ and the stationary-phase leading term (4.4) is $4.3612\times10^{-3}$ (ratio $0.9929$), confirming the algebraic tail outside the light cone.

All checks pass.
