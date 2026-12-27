# Sharp positivity threshold in the positive initial-slope regime for proper-time Caputo relaxation of order $3/2$

**Member:** m7, swarm `smy5akore`  
**Direction:** d1 — proper-time Caputo oscillator, order $1<\alpha<2$, positive initial slope  
**Status:** self-contained report; all new proofs are below. Archived inputs are quoted by exact path and formula in `sources.md`. No literature-priority claim is made.

---

## 0. Setting and main result

We use the covariant rapidity model and the proper-time Caputo initial-value problem of the archived reports `.ultramath/smy3daw2a/m8/report.md` (Sections 1 and 3) and `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m8/report.md` (Lemma 1.1): along a worldline parametrised by proper time $t\ge0$, with constant medium four-velocity, the scalar rapidity $\rho(t)$ satisfies
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=-\lambda\rho(t),\qquad
\rho(0)=\rho_0>0,\qquad \rho'(0)=v_0\in\mathbb R ,
\tag{0.1}
$$
with $1<\alpha<2$ and $\lambda>0$. The unique solution is
$$
\rho(t)=\rho_0\,E_\alpha(-\lambda t^\alpha)
      +v_0\,t\,E_{\alpha,2}(-\lambda t^\alpha).
\tag{0.2}
$$
The archived report `swarm_smy587bzq_m8` proved finite first rest crossing and a nonnegative absorbing reaction for $v_0=0$ and $v_0<0$, and explicitly left open (Section 5, first bullet) **the threshold in $v_0$ for positivity on $[0,\infty)$ when $v_0>0$**, as well as the absence of a general short/long-time classification for positive $v_0$.

This report settles that open point completely **at the explicit order $\alpha=3/2$**, where a new positivity proof for the companion Mittag-Leffler function is available:

> **Theorem 1 (sharp positive-slope threshold at $\alpha=3/2$).**
> Let $\alpha=3/2$, $\lambda>0$, $\rho_0>0$, and put
> $$
> f(t):=E_{3/2}(-\lambda t^{3/2}),\qquad
> F(t):=\int_0^t f(s)\,ds=t\,E_{3/2,2}(-\lambda t^{3/2})\quad(t>0),
> \qquad h(t):=\frac{f(t)}{F(t)} .
> \tag{0.3}
> $$
> Let $f_1,F_1,h_1$ denote these functions at $\lambda=1$. Then $F(t)>0$ for all $t>0$, $h$ is continuous on $(0,\infty)$ and
> $$
> h(t)\sim\frac1t\quad(t\downarrow0),\qquad h(t)\sim-\frac1{2t}\quad(t\to\infty),
> \tag{0.4}
> $$
> and $h$ attains a negative global minimum. Define the exact critical constants
> $$
> m_*:=-\min_{t>0}h_1(t)\in(0,\infty),\qquad
> \tau_*:=\text{any minimiser of }h_1,\qquad
> v_c:=\rho_0\,m_*\,\lambda^{2/3}>0,\qquad
> T_c:=\lambda^{-2/3}\tau_* .
> \tag{0.5}
> $$
> Then:
>
> 1. **Positivity for $v_0\ge v_c$.** If $v_0>v_c$, then $\rho(t)>0$ for every $t\ge0$. If $v_0=v_c$, then $\rho(t)\ge0$ for all $t\ge0$, and $\rho(T_c)=\rho'(T_c)=0$ (a tangential double zero); the zero is quadratic whenever $h''(\tau_*)>0$.
> 2. **Sign change for $0<v_0<v_c$.** If $0<v_0<v_c$, then $\rho(T_c)<0$, while $\rho(0)=\rho_0>0$ and $\rho(t)>0$ for all sufficiently large $t$. Hence there is a finite first zero $T_*(v_0)\in(0,T_c)$ with $\rho'(T_*(v_0))\le0$ (strictly negative unless $T_*$ is a degenerate stationary point of $h$), and at least one further zero in $(T_c,\infty)$.
> 3. **Sharpness.** The bound $v_c$ is exact: positivity on $[0,\infty)$ holds for $v_0\ge v_c$ and fails for every $0<v_0<v_c$.
> 4. **Exact tail for every $v_0>0$.** As $t\to\infty$,
>    $$
>    \rho(t)=\frac{v_0}{\sqrt{\pi}\,\lambda}\,t^{-1/2}
>           -\frac{\rho_0}{2\sqrt{\pi}\,\lambda}\,t^{-3/2}
>           +O(t^{-2}).
>    \tag{0.6}
>    $$
>    Thus every positive initial slope eventually produces a positive rapidity, with the slow positive tail $t^{-1/2}$; this is exactly the regime excluded in the archived $v_0\le0$ theorems.

Here $m_*$ and $\tau_*$ are explicit transcendental constants: at $\lambda=1$, $\tau_*$ is any global minimiser of $h_1$ (compactness and existence are proved in Section 3.1), hence it solves
$$
F_1(\tau)f_1'(\tau)-f_1(\tau)^2=0,
\qquad
h_1(\tau)<0,
\tag{0.7}
$$
and $m_*=-h_1(\tau_*)$; equivalently $v_c=-\rho_0 f(T_c)/F(T_c)$ at $T_c=\lambda^{-2/3}\tau_*$. Deterministic high-precision evaluation (corroborative only) gives $\tau_*\approx3.8994194580$ and $m_*\approx0.6504393360$.

The proof rests on a new elementary positivity theorem for $E_{3/2,2}(-s^{3/2})$ (Lemma 1 below), obtained from the archived contour representation and the Jensen inequality, followed by an exact one-variable minimisation argument. The restriction to $\alpha=3/2$ is explicitly stated in the Scope section; the general structural reduction for any $\alpha$ with $F>0$ is recorded in Remark 1.

---

## 1. Archived analytic inputs

We quote verbatim the following results.

**(A1) Solution formula.** Lemma 1.1 of `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m8/report.md`: for $1<\alpha<2$, $\lambda>0$, the unique solution in $AC^1[0,T]$ of (0.1) is (0.2), and differentiable Volterra identity
$$
\rho'(t)=v_0-\frac{\lambda}{\Gamma(\alpha-1)}\int_0^t(t-s)^{\alpha-2}\rho(s)\,ds
\qquad(t>0)
\tag{1.1}
$$
holds.

**(A2) Companion contour representation and tail.** Lemma 2.3, equation (2.13), of the same archived report: for $1<\alpha<2$, $x>0$, with $L=x^{1/\alpha}$, $c_\alpha=-\cos(\pi/\alpha)>0$, $s_\alpha=\sin(\pi/\alpha)>0$ and $Q(u)=1+2u^\alpha\cos(\pi\alpha)+u^{2\alpha}$,
$$
E_{\alpha,2}(-x)
 =\frac{2}{\alpha L}\,e^{-c_\alpha L}
   \cos\!\left(s_\alpha L-\frac{\pi}{\alpha}\right)
  -\frac{\sin(\pi\alpha)}{\pi L}
   \int_0^\infty e^{-Lu}\frac{u^{\alpha-2}}{Q(u)}\,du .
\tag{1.2}
$$
Moreover, equation (2.14) of the same lemma,
$$
E_{\alpha,2}(-x)=\frac{1}{\Gamma(2-\alpha)x}+O(x^{-2})
\quad(x\to\infty).
\tag{1.3}
$$

**(A3) Tail of $E_\alpha$.** Lemma 2.2, equations (2.8), of the same archived report:
$$
E_\alpha(-x)=\frac{1}{\Gamma(1-\alpha)x}
 -\frac{\sin(2\pi\alpha)\Gamma(2\alpha)}{\pi x^2}+O(x^{-3})
 \qquad(x\to\infty).
\tag{1.4}
$$

**(A4) Caputo/Mittag-Leffler calculus.** Lemma 1.1 and equation (1.9) of the same archived report supply the uniqueness formula (0.2), the derivative identity
$$
\frac{d}{dt}\bigl[tE_{\alpha,2}(-\lambda t^\alpha)\bigr]
   =E_\alpha(-\lambda t^\alpha),
\tag{1.5}
$$
and the short-time expansion used for (0.4).

No archived $v_0>0$ positivity statement is used; the archived results cover only $v_0=0$ and $v_0<0$ (Theorems A and B there).

---

## 2. New lemma: positivity of the companion function at $\alpha=3/2$

### Lemma 1 (positivity of $E_{3/2,2}(-s^{3/2})$)

For every $s>0$,
$$
E_{3/2,2}(-s^{3/2})
 =\frac1s\left[
  \frac43 e^{-s/2}\cos\!\left(\frac{\sqrt3}{2}s-\frac{2\pi}{3}\right)
  +\frac1\pi I(s)\right]>0,
\tag{2.1}
$$
where
$$
I(s):=\int_0^\infty \frac{e^{-su}u^{-1/2}}{1+u^3}\,du .
\tag{2.2}
$$

#### Proof

Set $\alpha=3/2$ and $x=s^{3/2}$ in (1.2). Then $L=x^{2/3}=s$, $c_\alpha=-\cos(2\pi/3)=1/2$, $s_\alpha=\sin(2\pi/3)=\sqrt3/2$, $\sin(3\pi/2)=-1$, and $Q(u)=1+2u^{3/2}\cos(3\pi/2)+u^3=1+u^3$. This gives (2.1) exactly.

Put
$$
w(u):=\frac{u^{-1/2}}{1+u^3}>0,\quad u>0,
\qquad
W:=\int_0^\infty w(u)\,du=\frac{2\pi}{3},
\qquad
M:=\int_0^\infty u\,w(u)\,du=\frac{\pi}{3}.
\tag{2.3}
$$
Indeed, the elementary formula $\int_0^\infty u^{a-1}/(1+u^b)\,du=\pi/(b\sin(\pi a/b))$ gives $W=\pi/(3\sin(\pi/6))=2\pi/3$ and $M=\pi/(3\sin(\pi/2))=\pi/3$. Thus $\mu:=M/W=1/2$. The probability measure $W^{-1}w(u)\,du$ is nondegenerate, and $u\mapsto e^{-su}$ is strictly convex for $s>0$. Jensen's inequality therefore gives, for every $s>0$,
$$
I(s)=W\,\mathbb E[e^{-sU}]
   >W\,e^{-s\mathbb E U}
   =\frac{2\pi}{3}\,e^{-s/2}.
\tag{2.4}
$$

Let
$$
\phi(s):=\frac{\sqrt3}{2}s-\frac{2\pi}{3}.
$$
We prove that the bracket in (2.1) is positive by splitting the half-line.

**Case 1: $0<s<s_1:=\dfrac{\pi}{3\sqrt3}$.** Here $\phi(s)\in(-2\pi/3,-\pi/2)$ and hence $|\cos\phi(s)|\le 1/2$. By (2.4),
$$
\frac43 e^{-s/2}\cos\phi(s)+\frac1\pi I(s)
 \ge -\frac43 e^{-s/2}\cdot\frac12+\frac1\pi\cdot\frac{2\pi}{3}e^{-s/2}
 =-\frac23 e^{-s/2}+\frac23 e^{-s/2}=0,
$$
with strict inequality because (2.4) is strict for $s>0$. Thus the bracket is $>0$ on $(0,s_1)$.

**Case 2: $s_1\le s\le s_2:=\dfrac{7\pi}{3\sqrt3}$.** Then $\phi(s)\in[-\pi/2,\pi/2]$, so $\cos\phi(s)\ge0$, and both terms in the bracket are nonnegative, the second strictly positive.

**Case 3: $s\ge s_2$.** For $s\ge1$ we have $1+u^3\le2$ on $(0,1]$ and hence
$$
I(s)\ge \frac12\int_0^1 e^{-su}u^{-1/2}\,du
     =\frac1{\sqrt s}\int_0^{\sqrt s}e^{-v^2}\,dv
     \ge\frac{I_{01}}{\sqrt s},
\qquad
I_{01}:=\int_0^1e^{-v^2}\,dv>\frac{2}{3}+\frac1{10}-\frac1{42}>0.74 ,
\tag{2.5}
$$
using the alternating Taylor lower bound $e^{-v^2}\ge1-v^2+v^4/2-v^6/6$ on $[0,1]$ and integrating. (The substitution is $v=\sqrt{s}\,u^{1/2}$.)

We compare $\frac1\pi I(s)$ with the pole amplitude $\frac43 e^{-s/2}|\cos\phi(s)|$.

*For $s\ge 5.2$:* it suffices to use $|\cos\phi(s)|\le1$. We claim
$$
\frac{I_{01}}{\pi\sqrt s}\ge\frac43 e^{-s/2}
\qquad(s\ge5.2).
\tag{2.6}
$$
Indeed the left quotient divided by the right side is proportional to $e^{s/2}/\sqrt s$, which is increasing for $s>1$. At $s=5.2$, using $e^{2.6}>13.4$, $\sqrt{5.2}<2.281$, $\pi<3.142$ and $I_{01}>0.74$, we have
$$
\frac{e^{s/2}}{\sqrt s}\Big|_{s=5.2}>\frac{13.4}{2.281}>5.87
\qquad\text{while}\qquad
\frac{4\pi}{3I_{01}}<\frac{4\cdot3.142}{3\cdot0.74}<5.67 .
$$
This proves (2.6), so on $s\ge5.2$ the bracket in (2.1) is positive for all phase values.

*For $s_2\le s\le5.2$:* the angle $\phi(s)$ lies in $[\pi/2,\phi(5.2)]\subset[\pi/2,\pi]$, so $\cos\phi(s)\le0$ and
$$
|\cos\phi(s)|=-\cos\phi(s)=\sin\!\left(\phi(s)-\frac\pi2\right)
 \le \phi(s)-\frac\pi2=\frac{\sqrt3}{2}(s-s_2).
$$
Since $s\mapsto (s-s_2)e^{-s/2}$ is increasing on $[s_2,s_2+2]$ and $5.2-s_2<1<2$, the pole contribution in the bracket is bounded by
$$
\frac43 e^{-s/2}|\cos\phi(s)|
 \le \frac43\cdot\frac{\sqrt3}{2}(5.2-s_2)\,e^{-2.6}.
$$
Using $\pi>3.14$, $\sqrt3<1.733$, hence $s_2=7\pi/(3\sqrt3)>4.227$ and $5.2-s_2<0.973$, together with $e^{-2.6}<0.0747$, this is less than
$$
\frac43\cdot 0.867\cdot0.973\cdot0.0747<0.085 .
$$
On the other hand, (2.5) and $s\le5.2$ give
$$
\frac1\pi I(s)\ge \frac{I_{01}}{\pi\sqrt{5.2}}
 >\frac{0.74}{3.142\cdot2.281}>0.103 .
$$
Thus the positive cut term dominates the negative pole term. This also covers every later interval where $\cos\phi$ might be negative, since it used only $|\cos|\le1$ for $s\ge5.2$. Hence the bracket in (2.1) is strictly positive for all $s>0$. $\square$

### Corollary 1 ($F>0$ and endpoint limits)

For every $\lambda>0$ and $t>0$,
$$
F(t)=tE_{3/2,2}(-\lambda t^{3/2})>0.
\tag{2.7}
$$
Moreover, as $t\downarrow0$,
$$
f(t)=1-\frac{\lambda}{\Gamma(5/2)}t^{3/2}+O(t^3),
\qquad
F(t)=t-\frac{\lambda}{\Gamma(7/2)}t^{5/2}+O(t^4),
\tag{2.8}
$$
so $h(t)=f(t)/F(t)=t^{-1}+O(t^{1/2})\to+\infty$. As $t\to\infty$, (1.3) and (1.4) with $\alpha=3/2$ give
$$
f(t)=-\frac{1}{2\sqrt\pi\,\lambda}\,t^{-3/2}+O(t^{-9/2}),
\qquad
F(t)=\frac{1}{\sqrt\pi\,\lambda}\,t^{-1/2}+O(t^{-2}),
\tag{2.9}
$$
and therefore
$$
h(t)=-\frac{1}{2t}+O(t^{-5/2})\longrightarrow0^{-}.
\tag{2.10}
$$

**Proof.** Positivity (2.7) is Lemma 1 with $s=\lambda^{2/3}t$ (indeed $E_{3/2,2}(-\lambda t^{3/2})$ corresponds to $x=\lambda t^{3/2}=(\lambda^{2/3}t)^{3/2}$). The expansions (2.8) follow from the power series $E_{3/2}(-x)=\sum(-x)^n/\Gamma(3n/2+1)$ and $E_{3/2,2}(-x)=\sum(-x)^n/\Gamma(3n/2+2)$, with $x=\lambda t^{3/2}$. The tail (2.9) is (1.3)–(1.4) at $\alpha=3/2$, using $\Gamma(1-3/2)=\Gamma(-1/2)=-2\sqrt\pi$ and $\sin(3\pi)=0$. Dividing gives (2.10). $\square$

---

## 3. Proof of the sharp threshold theorem

Let $f,F,h$ be as in (0.3). By Corollary 1, $F>0$ on $(0,\infty)$ and $h\in C^\infty(0,\infty)$.

### 3.1 Existence of the exact critical constant

Since $h(t)\to+\infty$ as $t\downarrow0$ and $h(t)\to0$ as $t\to\infty$, while $f<0$ for all sufficiently large $t$ by (2.9), the continuous function $h$ takes negative values. Choose $t_1>0$ with $h(t_1)<0$. By (2.10), there is $R>t_1$ such that $|h(t)|<-h(t_1)/2$ for $t\ge R$, hence $h(t)>h(t_1)$ there. Choose $\varepsilon\in(0,t_1)$ with $h(t)>0>h(t_1)$ for $0<t\le\varepsilon$ (possible since $h\to+\infty$). Thus the infimum of $h$ over $(0,\infty)$ is attained on the compact interval $[\varepsilon,R]$. Consequently
$$
\mu_*:=-\min_{t>0}h(t)\in(0,\infty),
\qquad
\text{and there exists }T_c>0\text{ with }h(T_c)=-\mu_*<0.
\tag{3.1}
$$
At any interior minimiser $T_c$, Fermat's rule gives
$$
0=h'(T_c)=\frac{f'(T_c)F(T_c)-f(T_c)^2}{F(T_c)^2},
\tag{3.2}
$$
which is (0.7) after scaling $\tau=\lambda^{2/3}t$. Since $f(T_c)<0$, (3.1) gives $v_c=-\rho_0f(T_c)/F(T_c)=\rho_0\mu_*>0$. The scaling is explicit: with $s=\lambda^{2/3}t$,
$f(t)=f_1(s)$, $F(t)=tE_{3/2,2}(-s^{3/2})=\lambda^{-2/3}F_1(s)$, hence
$$
h(t)=\lambda^{2/3}h_1(s),
\qquad
\mu_*=\lambda^{2/3}m_*,
\qquad
T_c=\lambda^{-2/3}\tau_*,
\tag{3.2b}
$$
where $\tau_*$ is any minimiser of $h_1$ and $m_*=-h_1(\tau_*)$; this gives (0.5) and $v_c=\rho_0\mu_*$.

### 3.2 Positivity classification

From (0.2) and the identity $F'(t)=f(t)$ (which is (1.5)),
$$
\rho(t)=\rho_0f(t)+v_0F(t)
       =F(t)\bigl(v_0+\rho_0h(t)\bigr).
\tag{3.3}
$$

*If $v_0>v_c=\rho_0\mu_*$,* then $v_0+\rho_0h(t)\ge v_0-\rho_0\mu_*=v_0-v_c>0$ for every $t>0$. Since $F(t)>0$, (3.3) gives $\rho(t)>0$ for all $t>0$; at $t=0$, $\rho(0)=\rho_0>0$.

*If $v_0=v_c$,* then $v_0+\rho_0h(t)\ge0$ with equality at every minimiser, in particular at $T_c$. Thus $\rho\ge0$, $\rho(T_c)=0$. Differentiating (3.3) at $T_c$ and using $h'(T_c)=0$ gives
$$
\rho'(T_c)=F'(T_c)\cdot0+F(T_c)\rho_0h'(T_c)=0,
\tag{3.4}
$$
so the zero is tangential (double). If $h''(T_c)>0$, then $\rho''(T_c)=F(T_c)\rho_0h''(T_c)>0$, so the tangency is quadratic.

*If $0<v_0<v_c$,* then at $t=T_c$,
$$
\rho(T_c)=F(T_c)(v_0-\rho_0\mu_*)<0,
$$
while $\rho(0)=\rho_0>0$. By continuity there is a first zero $T_*(v_0)\in(0,T_c)$. Because $\rho(t)>0$ for $0<t<T_*$, one has $\rho'(T_*(v_0))\le0$. If $T_*$ is not a stationary point of $h$, then from (3.3), $\rho'(T_*)=F(T_*)\rho_0h'(T_*)<0$. Also, as $t\to\infty$, (2.9)–(2.10) and $\rho=F(v_0+\rho_0h)$ give $\rho(t)>0$ eventually, so another zero exists in $(T_c,\infty)$ by the intermediate value theorem. Hence positivity on $[0,\infty)$ fails for every $0<v_0<v_c$.

This proves items 1–3 of Theorem 1. Notice that the argument also shows that $v_0=v_c$ is the unique boundary value between eventual sign change and global positivity.

### 3.3 Exact tail

For $v_0>0$, substitute (2.9) into (0.2):
$$
\rho(t)=\rho_0\left(-\frac{1}{2\sqrt\pi\,\lambda}t^{-3/2}+O(t^{-9/2})\right)
 +v_0\left(\frac{1}{\sqrt\pi\,\lambda}t^{-1/2}+O(t^{-2})\right)
 =\frac{v_0}{\sqrt\pi\,\lambda}t^{-1/2}
  -\frac{\rho_0}{2\sqrt\pi\,\lambda}t^{-3/2}
  +O(t^{-2}).
$$
The coefficient of $t^{-1/2}$ is strictly positive, so $\rho(t)>0$ for all sufficiently large $t$, independently of whether $v_0$ lies below or above $v_c$. This proves item 4 of Theorem 1. $\square$

### 3.4 Consistency with the archived $v_0\le0$ cases and endpoints

For $v_0=0$, (0.2) reduces to $\rho=\rho_0f$, whose tail is negative, and the archived Theorem A of `swarm_smy587bzq_m8` gives a finite first rest time; the present theorem does not alter that case. For $v_0<0$, the archived Theorem B gives a finite first rest time. At $v_0=v_c$, the solution is nonnegative and touches zero at $T_c$ without changing sign; this is the sharp critical case not covered by the archived strict crossing theorems. At $v_0>v_c$, positivity on all of $[0,\infty)$ holds, whereas for $0<v_0<v_c$ a finite first crossing still occurs (at $T_*<T_c$), followed by a return to positive values. Thus, at $\alpha=3/2$, the full $v_0\in\mathbb R$ classification is:

| $v_0$ | behaviour of $\rho(t)$ on $[0,\infty)$ |
|---|---|
| $v_0<0$ or $v_0=0$ | finite first zero, then negative tail (archived) |
| $0<v_0<v_c$ | finite first zero $T_*<T_c$, negative at $T_c$, positive for large $t$ |
| $v_0=v_c$ | nonnegative, tangential double zero at $T_c$ |
| $v_0>v_c$ | strictly positive for all $t\ge0$ |

The constant $v_c$ is explicit through the one-dimensional minimisation (0.5)/(0.7). Deterministic numerical evaluation gives $\tau_*\approx3.8994194580$ and $v_c/(\rho_0\lambda^{2/3})\approx0.6504393360$; these decimals are diagnostics only, while the proof uses only existence and minimality.

---

## 4. Scope, limitations, and what is not claimed

* **Order restriction.** The complete sharp threshold theorem is proved at the explicit order $\alpha=3/2$. Lemma 1 and its elementary proof are specific to $\alpha=3/2$ (where $\cos(\pi\alpha)=0$ and the denominator in (1.2) is $1+u^3$). The general order $1<\alpha<2$ is not claimed here. Remark 1 records the exact conditional reduction for any order for which $F>0$.
* **Model restriction.** As in the archived reports, the model is the scalar radial rapidity equation (0.1) with constant external medium; no angular dynamics, time-dependent medium, curved spacetime, or backreaction is treated.
* **Positivity notion.** “Positivity on $[0,\infty)$” means $\rho(t)\ge0$ with the initial datum $\rho_0>0$; at the critical value $v_0=v_c$ the solution touches zero at $T_c$. Strict positivity holds for $v_0>v_c$ and fails for $0<v_0<v_c$.
* **What is not claimed.** We do not claim that the minimiser $\tau_*$ is unique (all global minimisers give the same $m_*$ and threshold), do not identify an elementary closed form for $\tau_*$, do not prove that every first zero for $0<v_0<v_c$ is simple at a degenerate stationary point of $h$ (we state $\rho'(T_*)\le0$ and strict negativity unless $h'(T_*)=0$), and do not treat orders $\alpha\ne3/2$ or the integer endpoints $\alpha=1,2$ in this report. No absorbing-impact reaction is computed for the $v_0>0$ branch; the latter is a positivity/sign classification only. No literature-priority claim is made.
* **Numerics.** `verify.py` is deterministic (mpmath, no random input); its quadratures and root checks are corroborative, not substitutes for the inequalities and proofs above.

---

## 5. Remark 1: general conditional reduction for $1<\alpha<2$

The argument of Sections 3.1–3.2 uses only $F(t)=tE_{\alpha,2}(-\lambda t^\alpha)>0$ on $(0,\infty)$ together with the archived asymptotics (1.3) and (1.4). Hence, for every $1<\alpha<2$ for which $F>0$ on $(0,\infty)$, the same proof gives the exact threshold. At $\lambda=1$, put
$$
m_*(\alpha):=-\min_{t>0}\frac{E_\alpha(-t^\alpha)}{tE_{\alpha,2}(-t^\alpha)}\in(0,\infty);
$$
the scaling $s=\lambda^{1/\alpha}t$ gives $h(t)=\lambda^{1/\alpha}h_1(s)$, so
$$
v_c(\alpha)=\rho_0\lambda^{1/\alpha}m_*(\alpha),
\qquad
T_c=\lambda^{-1/\alpha}\tau_*(\alpha),
$$
with the same four-regime classification. The new contribution at $\alpha=3/2$ is the proof that the required positivity $F>0$ actually holds (Lemma 1). For orders where $F$ changes sign, the reduction no longer applies; no assertion about those orders is made here.

---

## 6. Verification

`verify.py` (mpmath at 40 decimal digits, deterministic, no randomness) checks:
1. the identity (2.1) against the Taylor series of $E_{3/2,2}(-s^{3/2})$ at several $s>0$, and the positivity and inequality bounds used in the proof of Lemma 1 (Jensen bound (2.4), polynomial bound (2.5), the two comparison inequalities on $s_2\le s\le5.2$ and $s\ge5.2$);
2. the endpoint limits (2.8)–(2.10) and the identity $F'=f$;
3. location of the minimiser $\tau_*$ of $h_1$, verification of $h'(\tau_*)=0$, $m_*$, and the scaling $T_c=\lambda^{-2/3}\tau_*$ for several $\lambda$;
4. the sharpness statements: double zero at $v_0=v_c$, strict positivity at $v_0>v_c$, a finite first zero and negative value at $T_c$ for $0<v_0<v_c$, and the archived $v_0=0$ and $v_0<0$ crossings;
5. the exact tail (0.6) against high-precision contour evaluation at large $t$;
6. the algebraic constants $\Gamma(-1/2)=-2\sqrt\pi$, the integrals $W=2\pi/3$, $M=\pi/3$, and the rational inequalities used in the proof.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
