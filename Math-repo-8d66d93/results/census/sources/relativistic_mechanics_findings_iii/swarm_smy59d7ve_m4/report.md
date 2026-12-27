# Compatibility obstruction and linearised tail for the Riemann–Liouville relativistic oscillator of order $1<\alpha<2$

**Member:** m4, swarm `smy59d7ve`  
**Direction:** d1 — nonlinear long-time dynamics / order range $1<\alpha<2$ of the Riemann–Liouville relativistic oscillator.

## 0. Summary

This report settles one narrow compatibility and long-time point left open in Part V of the archived volume and in the archived follow-up report `smy587bzq/m1`: the Riemann–Liouville (RL) relativistic oscillator in the range $1<\alpha<2$.

The results are:

1. **Theorem 1 (sharp Cauchy-data obstruction, nonlinear equation).**
   Let $1<\alpha<2$, $m,c,\omega,\lambda>0$, $x_0\in\mathbb R$, $|v_0|<c$. In the natural classical class
   $$
   x\in C^1[0,T],\qquad v=\dot x,\qquad |v|<c,\qquad
   p=\frac{mv}{\sqrt{1-v^2/c^2}}\in AC_{\rm loc}(0,T],
   $$
   with the RL derivative ${}^{RL}D_{0+}^{\alpha}x$ defined as the local derivative of $D_{0+}^{\alpha-1}x$ and the equation
   $$
   p'(t)+m\omega^2x(t)+\lambda\,{}^{RL}D_{0+}^{\alpha}x(t)=0
   \tag{0.1}
   $$
   holding a.e. on $(0,T]$, **no solution exists when $x_0\ne0$**. The obstruction is explicit:
   $$
   D_{0+}^{\alpha-1}x(t)
   =\frac{x_0}{\Gamma(2-\alpha)}\,t^{1-\alpha}
     +I_{0+}^{2-\alpha}v(t)
   =\frac{x_0}{\Gamma(2-\alpha)}\,t^{1-\alpha}\bigl(1+o(1)\bigr)
   \qquad(t\downarrow0),
   \tag{0.2}
   $$
   which diverges because $1-\alpha<0$, so its local derivative cannot be balanced in a finite-momentum solution. Thus finite Cauchy data $x(0)=x_0$, $\dot x(0)=v_0$ force the compatibility condition
   $$
   x_0=0.
   \tag{0.3}
   $$

2. **Theorem 2 (sharpness and exact linear tail when $x_0=0$).**
   For the linearised RL oscillator
   $$
   \ddot x+a\,{}^{RL}D_{0+}^{\alpha}x+\omega^2x=0,
   \qquad a=\frac{\lambda}{m}>0,\quad 1<\alpha<2,
   \tag{0.4}
   $$
   with $x(0)=0$, $\dot x(0)=v_0$, there is a unique global solution of the natural integrated equation, with continuous velocity and at most exponential growth as $t\to\infty$. Its Laplace transform is
   $$
   X(s)=\frac{v_0}{s^{2}+a s^{\alpha}+\omega^{2}},
   \qquad \Re s>0,
   \tag{0.5}
   $$
   the denominator has no zero in $\Re s\ge0$, and as $t\to\infty$
   $$
   \boxed{\;
   x(t)=-\frac{a\,v_0}{\omega^{4}\Gamma(-\alpha)}\,t^{-\alpha-1}
        +O\!\left(t^{-2\alpha-1}\right),
   \qquad v_0\ne0 .
   \;}
   \tag{0.6}
   $$
   Here $\Gamma(-\alpha)>0$ for $1<\alpha<2$, so the leading algebraic tail has the sign opposite to $v_0$. When $v_0=0$, the solution is identically zero. Hence the condition $x_0=0$ is not only necessary for finite classical Cauchy data but already sufficient for the linearised problem, where nonzero initial velocity is allowed and produces the explicit negative tail (0.6).

All symbolic and numerical checks are in `verify.py`; the saved output in `verify_output.txt` ends in `ALL CHECKS PASSED`. No numerical experiment is used as a substitute for a proof, and no literature-priority claim is made.

---

## 1. Definitions and archived inputs

Let $0<\beta<1$ be the fractional integral order, with the left Riemann–Liouville integral
$$
I_{0+}^{\beta}f(t)=\frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds
\qquad(t>0).
\tag{1.1}
$$
For $1<\alpha<2$ we use the standard RL derivative of order $n=2$:
$$
{}^{RL}D_{0+}^{\alpha}x(t)
 =\frac{d^{2}}{dt^{2}}\,I_{0+}^{2-\alpha}x(t)
 =\frac{d}{dt}\Big(D_{0+}^{\alpha-1}x(t)\Big),
\qquad
D_{0+}^{\alpha-1}x(t):=\frac{d}{dt}I_{0+}^{2-\alpha}x(t).
\tag{1.2}
$$
This is the direct $1<\alpha<2$ extension of the definition used in Part V of the archived volume. For $0<\alpha<1$ the volume and `smy587bzq/m1` established local/global RL theory, the singular RL–Caputo decomposition, and linearised tails. Those results are **not** re-proved here.

The following archived tools and statements are used:

- **(A1) RL/Caputo and integral semantics.** For $f\in AC_{\rm loc}$ and any admissible order, the RL derivative is the local derivative of the corresponding fractional integral; weak solutions are naturally posed by integrating once (Part V, Section 1.1; `smy587bzq/m1`, (A1)).
- **(A2) Laplace asymptotic lemma.** `smy587bzq/m1`, Lemma B.1: if $F$ is analytic off $(-\infty,0]$, has no singularities in $\Re s\ge0$ except the branch point at $0$, satisfies $F(s)=O(|s|^{-1})$ at infinity in $\Re s\le0$, has finitely many poles in $\Re s<0$, and has a finite expansion in powers of $s$ near $0$, then its inverse Laplace transform has the termwise large-$t$ expansion obtained from
  $$
  \mathcal L^{-1}\{s^{\beta}\}(t)=\frac{t^{-\beta-1}}{\Gamma(-\beta)}
  \qquad(\beta\notin\mathbb Z_{\ge0}),
  \tag{1.3}
  $$
  while nonnegative integer powers contribute no algebraic tail.
- **(A3) Scope of the open problem.** Part V, Open Problem 3 of `results/relativistic_mechanics_findings.tex` asks for the classification of orders $1<\alpha<2$ and compatibility conditions; `smy587bzq/m1`, Section 4 explicitly leaves the order range $1<\alpha<2$ untreated. Part III, Proposition 5.1 of the archived volume concerns instead the integrability of the RL quadratic action for $0<\alpha<1$ and is logically distinct from the dynamical Cauchy-data obstruction proved below.

All statements in Theorems 1–2 and their proofs are new relative to these archived inputs.

---

## 2. Theorem 1: the compatibility obstruction for $x_0\ne0$

**Theorem 1.** Let $1<\alpha<2$, $m,c,\omega,\lambda>0$, $T>0$, $x_0\in\mathbb R$ with $x_0\ne0$, and $|v_0|<c$. Suppose
$$
x\in C^1[0,T],\qquad v=\dot x,\qquad x(0)=x_0,\quad v(0)=v_0,\quad |v(t)|<c,
$$
and
$$
p(t):=\frac{m\,v(t)}{\sqrt{1-v(t)^2/c^2}}\in AC_{\rm loc}(0,T].
$$
Suppose the RL derivative (1.2) exists a.e. on $(0,T]$, is locally integrable, and (0.1) holds a.e. on $(0,T]$. Then no such solution exists when $x_0\ne0$.

### Proof

Set
$$
g(t):=D_{0+}^{\alpha-1}x(t)=\frac{d}{dt}I_{0+}^{2-\alpha}x(t)
\qquad(t>0),
\tag{2.1}
$$
so that ${}^{RL}D_{0+}^{\alpha}x=g'$ in the pointwise-a.e. sense wherever it exists.

Because $x\in C^1[0,T]$ and $x(s)=x_0+\int_0^s v(r)\,dr$, the semigroup identity $I_{0+}^{2-\alpha}I_{0+}^{1}=I_{0+}^{3-\alpha}$ gives
$$
I_{0+}^{2-\alpha}x(t)
 =\frac{x_0\,t^{2-\alpha}}{\Gamma(3-\alpha)}
   +I_{0+}^{3-\alpha}v(t).
\tag{2.2}
$$
Both terms on the right are differentiable for $t>0$: the first directly, and for the second the kernel exponent $2-\alpha>0$ makes the boundary term at $s=t$ vanish. Differentiating (2.2) yields
$$
g(t)=\frac{x_0\,t^{1-\alpha}}{\Gamma(2-\alpha)}+I_{0+}^{2-\alpha}v(t),
\qquad t>0.
\tag{2.3}
$$
Since $|v|\le c$, we have
$$
\left|I_{0+}^{2-\alpha}v(t)\right|
 \le \frac{c}{\Gamma(2-\alpha)}\int_0^t (t-s)^{1-\alpha}\,ds
 =\frac{c\,t^{2-\alpha}}{\Gamma(3-\alpha)}
 \longrightarrow 0
 \qquad(t\downarrow0),
\tag{2.4}
$$
because $2-\alpha>0$. Since $1-\alpha<0$ and $\Gamma(2-\alpha)>0$, formula (2.3) implies
$$
g(t)=\frac{x_0}{\Gamma(2-\alpha)}\,t^{-(\alpha-1)}+o(1),
\qquad |g(t)|\longrightarrow\infty
\quad(t\downarrow0).
\tag{2.5}
$$

Now fix any $t_0\in(0,T]$. By (0.1), on $(\varepsilon,t_0]$,
$$
g'(t)=-\frac{1}{\lambda}\bigl(p'(t)+m\omega^2x(t)\bigr)
\quad\text{a.e.}
$$
Because $p\in AC_{\rm loc}(0,T]$, $p'\in L^1_{\rm loc}(0,T]$, and $x\in C[0,T]$, we have $g'\in L^1[\varepsilon,t_0]$ for every $0<\varepsilon<t_0$. Together with the continuity of $g$ on $(0,T]$, this implies $g\in AC[\varepsilon,t_0]$. Integrating (0.1) over $[\varepsilon,t_0]$ gives, for every $0<\varepsilon<t_0$,
$$
p(t_0)-p(\varepsilon)
 +m\omega^2\int_{\varepsilon}^{t_0}x(t)\,dt
 +\lambda\bigl(g(t_0)-g(\varepsilon)\bigr)=0.
\tag{2.6}
$$
Let $\varepsilon\downarrow0$. Since $v$ is continuous at $0$ and $|v_0|<c$, the momentum $p(\varepsilon)\to p_0:=p(0)$ remains finite; also $\int_\varepsilon^{t_0}x(t)\,dt$ converges to a finite integral. The value $g(t_0)$ is fixed and finite, whereas (2.5) gives $|g(\varepsilon)|\to\infty$. Thus the left-hand side of (2.6) cannot remain equal to $0$. Contradiction. Therefore $x_0=0$ is necessary. $\square$

**Remark 1.1 (why this is a dynamical compatibility condition).**
For $1<\alpha<2$, the order $\alpha-1\in(0,1)$ RL derivative of a nonzero constant initial displacement behaves as $x_0t^{1-\alpha}/\Gamma(2-\alpha)$, which is integrable but unbounded at $0$. Its derivative is the RL force in (0.1); integrating the equation exposes the divergent boundary term $g(\varepsilon)$ in (2.6). This is not the same phenomenon as Part III, Proposition 5.1 of the archived volume (a square-integrability obstruction for the action at $0<\alpha<1$). It is the precise sense in which finite Cauchy data $x(0)=x_0$, $\dot x(0)=v_0$ require $x_0=0$ for $1<\alpha<2$. If one admits distributional impulses at the initial time or uses the two natural fractional initial data instead of finite $x_0,v_0$, the equation must be reinterpreted; that is outside this theorem.

---

## 3. Theorem 2: sharpness and exact linearised tail for $x_0=0$

Let $1<\alpha<2$ and $\beta:=2-\alpha\in(0,1)$. Consider the linearised equation
$$
\ddot x+a\,{}^{RL}D_{0+}^{\alpha}x+\omega^2x=0,
\qquad a=\frac{\lambda}{m}>0,\quad \omega>0,
\tag{3.1}
$$
with $x(0)=0$, $\dot x(0)=v_0$.

### 3.1 Global mild solution and its Laplace transform

Integrating (3.1) once and using $x(0)=0$ gives the natural Volterra formulation. Indeed, with $v=\dot x$, $x(t)=\int_0^t v(s)\,ds$, and the calculation (2.3) with $x_0=0$,
$$
D_{0+}^{\alpha-1}x(t)=I_{0+}^{2-\alpha}v(t)=I_{0+}^{\beta}v(t).
$$
Therefore (3.1) on $(0,\infty)$ is equivalent to
$$
v(t)+a\,I_{0+}^{\beta}v(t)
    +\omega^2\int_0^t (t-s)v(s)\,ds
 =v_0,\qquad t\ge0.
\tag{3.2}
$$
Write the kernel as
$$
k(u):=\frac{a\,u^{\beta-1}}{\Gamma(\beta)}+\omega^2u\in L^1_{\rm loc}[0,\infty),
\tag{3.3}
$$
so (3.2) is $v+k*v=v_0$ (constant function $v_0$).

**Existence and uniqueness.** For $\lambda_0>0$ define the weighted supremum norm
$$
\|v\|_{\lambda_0}=\sup_{t\ge0}e^{-\lambda_0 t}|v(t)|.
$$
Let $C_{\lambda_0}$ be the space of continuous $v$ with finite norm. The convolution term maps $C_{\lambda_0}$ into itself, and
$$
\left\|k*v\right\|_{\lambda_0}
 \le \left(\int_0^\infty e^{-\lambda_0 u}|k(u)|\,du\right)\|v\|_{\lambda_0}
 =\left(a\,\lambda_0^{-\beta}+\omega^2\lambda_0^{-2}\right)\|v\|_{\lambda_0}.
\tag{3.4}
$$
Since $\beta>0$, the coefficient $a\lambda_0^{-\beta}+\omega^2\lambda_0^{-2}\to0$ as $\lambda_0\to\infty$. Choose $\lambda_0$ so that
$$
a\,\lambda_0^{-\beta}+\omega^2\lambda_0^{-2}<1.
\tag{3.5}
$$
Then the affine map $v\mapsto v_0-k*v$ is a strict contraction on the Banach space $C_{\lambda_0}$; hence (3.2) has a unique solution $v\in C_{\lambda_0}$. In particular $v$ is continuous on $[0,\infty)$, grows at most like $e^{\lambda_0 t}$, and has $v(0)=v_0$ since $k*v$ vanishes at $t=0$. Uniqueness among all continuous solutions on any finite interval follows from the same weighted estimate restricted to that interval. Standard bootstrapping of (3.2) gives $v\in C^1(0,\infty)$; thus $x(t)=\int_0^t v(s)\,ds\in C^1[0,\infty)$ satisfies (3.1) a.e. on $t>0$, with $x(0)=0$ and $\dot x(0)=v_0$.

**Laplace transform.** For $\Re s>\lambda_0$, the Laplace transform $V(s)$ converges absolutely and (3.2) gives
$$
V(s)+a\,s^{-\beta}V(s)+\omega^2s^{-2}V(s)=\frac{v_0}{s}.
$$
Since $\beta=2-\alpha$, multiplying by $s^2$ yields
$$
V(s)\bigl(s^2+a s^{\alpha}+\omega^2\bigr)=v_0\,s.
\tag{3.6}
$$
Because $x(t)=\int_0^t v(s)\,ds$ and $x(0)=0$, its Laplace transform is $X(s)=V(s)/s$; hence
$$
X(s)=\frac{v_0}{s^2+a s^{\alpha}+\omega^2}.
\tag{3.7}
$$
This proves (0.5).

### 3.2 No zeros in the closed right half-plane

Let
$$
D(s):=s^{2}+a s^{\alpha}+\omega^{2},\qquad
s=re^{i\theta},\quad |\theta|\le\frac{\pi}{2},
\tag{3.8}
$$
with the principal branch of $s^{\alpha}$. For $0<\theta\le\pi/2$,
$$
\Im(s^{2})=r^{2}\sin(2\theta)\ge0,\qquad
\Im(a s^{\alpha})=a r^{\alpha}\sin(\alpha\theta)>0,
\tag{3.9}
$$
because $0<\alpha\theta\le\alpha\pi/2<\pi$. Hence $\Im D(s)>0$ in the open first quadrant and on the positive imaginary axis. For $-\pi/2\le\theta<0$ both imaginary parts are negative, so $\Im D(s)<0$. On the nonnegative real axis,
$$
D(r)=r^{2}+a r^{\alpha}+\omega^{2}>0\qquad(r\ge0).
$$
Consequently
$$
D(s)\ne0\qquad\text{for all }\Re s\ge0.
\tag{3.10}
$$

Moreover, as $|s|\to\infty$ in $\mathbb C\setminus(-\infty,0]$,
$$
|s^{2}+a s^{\alpha}+\omega^{2}| \ge |s|^{2}-a|s|^{\alpha}-\omega^{2}
 \sim |s|^{2},
\tag{3.11}
$$
because $\alpha<2$. Thus the zeros of $D$ in $\Re s<0$ are confined to a bounded set. They cannot accumulate at $0$ since $D(0)=\omega^2\ne0$, nor approach the cut $(-\infty,0)$ because on its two sides
$$
D_{\pm}(-r)=r^{2}+a r^{\alpha}e^{\pm i\pi\alpha}+\omega^{2},
\qquad \Im D_{\pm}(-r)=\pm a r^{\alpha}\sin(\pi\alpha)\ne0
\quad(r>0)
\tag{3.12}
$$
(note $\sin(\pi\alpha)\ne0$ for $1<\alpha<2$). Hence $D$ has only finitely many zeros in the cut plane $\Re s<0$.

### 3.3 Large-time asymptotics

Near $s=0$ in the cut disk $|\arg s|<\pi$: since $\alpha<2$, one has $r^{2}=o(r^{\alpha})$ as $r\downarrow0$. Thus, with $|s|=r\to0$,
$$
a s^{\alpha}+s^{2}=a s^{\alpha}\bigl(1+o(1)\bigr)=O(r^{\alpha}).
$$
Using the geometric expansion $(1+z)^{-1}=1-z+O(z^{2})$ in (3.7), we obtain
$$
\begin{aligned}
X(s)
 &=\frac{v_0}{\omega^{2}}
   \left[1-\frac{a s^{\alpha}+s^{2}}{\omega^{2}}
             +O\!\left(\frac{|a s^{\alpha}+s^{2}|^{2}}{\omega^{4}}\right)\right]  \\
 &=\frac{v_0}{\omega^{2}}
   -\frac{a v_0}{\omega^{4}}\,s^{\alpha}
   -\frac{v_0}{\omega^{4}}\,s^{2}
   +O\!\left(|s|^{2\alpha}\right),
 \qquad s\to0,\ |\arg s|<\pi .
\end{aligned}
\tag{3.13}
$$
The function $F(s)=X(s)$ is analytic in the cut plane, continuous on the closed right half-plane off $0$, satisfies $F(s)=O(|s|^{-2})$ at infinity in the left half-plane, and has only finitely many poles in $\Re s<0$ by Section 3.2. Expansion (3.13) satisfies all hypotheses of the archived Laplace asymptotic lemma (A2), with $\gamma=2\alpha$ in the remainder.

In (3.13), the powers $0$ and $2$ are nonnegative integers and contribute no algebraic tail. The only noninteger power is $s^{\alpha}$ with $1<\alpha<2$. Applying (A2)/(1.3) termwise, using
$$
\mathcal L^{-1}\{s^{\alpha}\}(t)
 =\frac{t^{-\alpha-1}}{\Gamma(-\alpha)},
$$
we conclude that as $t\to\infty$,
$$
x(t)
 =-\frac{a v_0}{\omega^{4}\Gamma(-\alpha)}\,t^{-\alpha-1}
  +O\!\left(t^{-2\alpha-1}\right),
\tag{3.14}
$$
which is (0.6). (Every pole in $\Re s<0$ contributes only an exponentially decaying term and is absorbed in the algebraic remainder.)

Finally, for $1<\alpha<2$ the Gamma factor is positive:
$$
\Gamma(-\alpha)
 =\frac{\Gamma(2-\alpha)}{(-\alpha)(1-\alpha)}
 >0,
\tag{3.15}
$$
since $\Gamma(2-\alpha)>0$ and $(-\alpha)(1-\alpha)=\alpha(\alpha-1)>0$. Thus the coefficient in (3.14) has sign $-v_0$. If $v_0=0$, then (3.2) has the unique solution $v\equiv0$, hence $x\equiv0$. This proves Theorem 2. $\square$

**Remark 3.1 (comparison with the order $0<\alpha<1$ tail).**
In `smy587bzq/m1`, Theorem 2, the velocity-driven tail for $0<\alpha<1$ has the same functional form
$$
-\frac{a v_0}{\omega^4\Gamma(-\alpha)}\,t^{-\alpha-1}+O(t^{-2\alpha-1}),
$$
but there $\Gamma(-\alpha)<0$. Across the threshold $\alpha=1$ the denominator Gamma changes sign, so the leading tail changes sign and has exponent $\alpha+1\in(2,3)$. This is the linearised long-time signature of the new order range; the nonlinear obstruction in Theorem 1 is independent of this linear calculation.

---

## 4. Scope, limitations, and relation to archived work

### Proved here

- For the nonlinear relativistic RL oscillator of order $1<\alpha<2$, **no classical solution with finite Cauchy data** $x(0)=x_0$, $\dot x(0)=v_0$ exists when $x_0\ne0$; the compatibility condition is exactly $x_0=0$ (Theorem 1).
- For the linearised RL equation with the compatible data $x(0)=0$, $\dot x(0)=v_0$, there is a unique global integrated/continuous-velocity solution, no right-half-plane characteristic roots, and the exact leading large-time tail (0.6) with sign and error order (Theorem 2).

### Not claimed

- We do **not** prove global existence, decay, or any energy bound for the **nonlinear** relativistic RL equation in the range $1<\alpha<2$ even when $x_0=0$. Theorem 1 only removes the incompatible initial-displacement sector; Theorem 2 treats the linearised equation.
- We do **not** analyse distributional initial impulses, Hadamard finite-part regularization, or the alternative fractional initial data $[I_{0+}^{2-\alpha}x](0+)$, $[I_{0+}^{2-\alpha}x]'(0+)$; under such reinterpretations the equation is a different Cauchy problem.
- We do **not** claim sharpness of any energy bound, passivity, or a nonlinear tail in $1<\alpha<2$.
- We do **not** treat $\alpha=1$, $\alpha=2$, order $0<\alpha<1$ (already archived in `smy587bzq/m1`), memory kernels other than the RL power kernel, or external/driven potentials.
- No literature-priority claim is made.

### Relation to archived work

- Part V of `results/relativistic_mechanics_findings.tex` treated $0<\alpha<1$ and listed orders $1<\alpha<2$ with compatibility conditions as Open Problem 3, and global RL dynamics as Open Problem 2.
- `smy587bzq/m1` proved global existence and explicit bounds for the nonlinear RL oscillator for **$0<\alpha<1$**, proved its linearised RL tails, and explicitly left the order range $1<\alpha<2$ outside its scope (Section 4, “What is not claimed”).
- The present report settles the finite-Cauchy-data part of that open range for $\alpha\in(1,2)$: the nonlinear equation has no solution if $x_0\ne0$, and the linearised equation with $x_0=0$ is globally solvable in the integrated sense with the explicit tail (0.6).
- Part III, Proposition 5.1 of the archived volume is a different statement (integrability of the RL action for $0<\alpha<1$ with $x(a)\ne0$); it is not used as a premise.

---

## 5. Verification

`verify.py` performs deterministic symbolic and high-precision numerical checks. It checks:

1. **Algebra and Gamma signs.** Symbolic expansion of $(s^{2}+a s^{\alpha}+\omega^{2})^{-1}$ at $s=0$ for rational $\alpha\in\{6/5,3/2,17/10\}$ gives coefficient $-a/\omega^{4}$ for $s^{\alpha}$; high-precision evaluation verifies $\Gamma(-\alpha)>0$ and the identity in (3.15).
2. **Obstruction asymptotics.** For explicit $C^1$ test data $x(t)=x_0+v_0t$ with $x_0\ne0$, the exact expression $g(t)=x_0t^{1-\alpha}/\Gamma(2-\alpha)+v_0t^{2-\alpha}/\Gamma(3-\alpha)$ is evaluated at shrinking $t$; its scaled ratio tends to $1$ and $|g(t)|\to\infty$, confirming (2.3)–(2.5). The integral identity (2.6) with a sample finite $t_0$ is also checked for increasing divergence as $t\downarrow0$.
3. **No right-half-plane roots.** The argument principle on a right semicircle is evaluated for several $\alpha\in(1,2)$, giving zero zeros; independently, the sign of $\Im D(i\tau)$ is checked.
4. **Volterra mild solution and Laplace tail.** A deterministic product-integration solver for (3.2) is compared against high-precision inverse Laplace values of (3.6); and high-precision inverse Laplace values of (3.7) at large $t$ are compared with the predicted leading term (3.14) for several $\alpha$ and parameter choices. The contraction condition (3.5) is verified explicitly for selected $\lambda_0$.

No numerical check is used as a proof; the proofs are in Sections 2–3.
