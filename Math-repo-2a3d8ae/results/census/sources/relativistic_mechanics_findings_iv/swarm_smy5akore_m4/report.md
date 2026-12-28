# No finite stopping and exact algebraic tails for continuous vanishing proper-time Caputo restoring laws

**Member:** m4, swarm `smy5akore`  
**Direction:** d3 — nonlinear/finite-amplitude side of relativistic fractional mechanics (nonlinear proper-time memory)  
**Status:** complete proof, deterministic verification in `verify.py`, saved output in `verify_output.txt` ending in `ALL CHECKS PASSED`.

---

## 0. Setting and summary of results

We work in the covariant proper-time rapidity model of the archived relativistic-mechanics project. Fix a future unit timelike four-velocity $U^\mu$ and a spacelike unit direction $N^\mu$ with $U\cdot N=0$, $N^2=-1$, and parametrise the future unit four-velocity by a scalar rapidity $\rho$:
$$
u^\mu(\tau)=\cosh\rho(\tau)\,U^\mu+\sinh\rho(\tau)\,N^\mu ,
\qquad u^2=1,\qquad u^2\text{ in signature }(+---).
\tag{0.1}
$$
Then the speed relative to the medium is $v=\tanh\rho\in(-1,1)$, the medium-frame energy is $E=m\cosh\rho$, and $\tau$ is proper time. We study the scalar proper-time Caputo relaxation equation
$$
{}^{C}D_{0+}^{\alpha}\rho=-F(\rho),\qquad \rho(0)=\rho_0>0,\qquad 0<\alpha<1,
\tag{0.2}
$$
where $F:[0,\infty)\to[0,\infty)$ is continuous, nondecreasing, $F(0)=0$, and $F(\rho)>0$ for $\rho>0$.

The archived report `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m8/report.md` settled the threshold (Coulomb) force case and, in its Scope item 6, explicitly left open the vanishing-at-zero forces such as $F(\rho)=\lambda\rho^p$, $p>0$. The present report settles that remaining case.

### Main results

**Theorem A (no finite stopping for continuous vanishing forces).** Let $0<\alpha<1$, $\rho_0>0$, and let $F:[0,\infty)\to[0,\infty)$ be continuous, nondecreasing, $F(0)=0$, $F(\rho)>0$ for $\rho>0$, and locally Lipschitz on $(0,\infty)$. Then the initial-value problem (0.2) has a unique global solution $\rho\in C([0,\infty))\cap C^1((0,\infty))$. It satisfies
$$
0<\rho(t)\le \rho_0\quad(t\ge0),\qquad \rho'(t)<0\quad(t>0),\qquad \rho(t)>0\ \text{for every finite }t\ge0.
\tag{0.3}
$$
In particular, there is no finite stopping time: if
$T_*:=\inf\{t>0:\rho(t)=0\}$, then $T_*=+\infty$. Moreover $\rho(t)\to0$ as $t\to\infty$.

**Theorem B (transfer relation and exact power-law tail).** Under the hypotheses of Theorem A, with $\rho$ the global solution of (0.2),
$$
F(\rho(t))=\frac{\rho_0}{\Gamma(1-\alpha)}\,t^{-\alpha}\bigl(1+o(1)\bigr)\qquad(t\to\infty).
\tag{0.4}
$$
If in addition
$$
F(r)=\lambda r^p\bigl(1+o(1)\bigr)\qquad(r\downarrow0)
\tag{0.5}
$$
for some $\lambda>0$ and $p>0$, then
$$
\boxed{\ \rho(t)=\left(\frac{\rho_0}{\lambda\,\Gamma(1-\alpha)}\right)^{1/p}
t^{-\alpha/p}\bigl(1+o(1)\bigr)\qquad(t\to\infty).\ }
\tag{0.6}
$$
The case $p=1$ reproduces the archived linear tail coefficient from Part II; the new content is the complete range $p>0$, including $0<p<1$ and $p>1$, and the absence of finite stopping for every such force.

**Corollary C (sharp finite-stopping dichotomy at zero).** Let $F:(0,\infty)\to(0,\infty)$ be continuous and nondecreasing, and set
$c:=\lim_{r\downarrow0}F(r)\in[0,\infty]$.
* If $0<c<\infty$, then $F(r)\ge c$ for all $r>0$, and the archived threshold theorem (Theorem 4.1 of `smy59d7ve/m8`) gives a finite stopping time with the explicit bound
  $$
  T_*\le \left(\frac{\rho_0\Gamma(1+\alpha)}{c}\right)^{1/\alpha}.
  \tag{0.7}
  $$
* If $c=0$ and $F$ is locally Lipschitz on $(0,\infty)$, extend $F$ by $F(0)=0$. Then $F$ is continuous on $[0,\infty)$, and Theorem A gives $T_*=+\infty$.

Thus, within this monotone class, the exact criterion for finite stopping is
$$
T_*<+\infty\quad\Longleftrightarrow\quad \lim_{r\downarrow0}F(r)>0,
\tag{0.8}
$$
and the threshold-force example of `smy59d7ve/m8`, which is discontinuous at $0$ with $F_c(0)=0$ but $F_c(0+)=c>0$, is precisely the sharp boundary case. The value $c=+\infty$ is not covered.

---

## 1. Archived inputs quoted

All archived statements below are used as inputs and are not re-proved here.

* **Covariant rapidity model.** `.ultramath/smy3daw2a/m8/report.md`, Sections 1 and 3, and `results/relativistic_mechanics_findings.tex`, Part II, equations (3.1)–(3.5): the parametrisation $u^\mu=\cosh\rho\,U^\mu+\sinh\rho\,N^\mu$, $u^2=1$, $v=\tanh\rho$, $E=m\cosh\rho$, proper time $\tau$, and the scalar proper-time Caputo equation ${}^{C}D_{0+}^{\alpha}\rho=-F(\rho)$.
* **Definitions and Laplace formula.** `results/relativistic_mechanics_findings.tex`, Part V, equations (1.1)–(1.2): for $0<\alpha<1$ and $f\in AC[0,T]$,
  $$
  {}^{C}D_{0+}^{\alpha}f(t)=I_{0+}^{1-\alpha}f'(t),\qquad
  I_{0+}^{\beta}f(t)=\frac1{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}f(s)\,ds ,
  $$
  and ${}^{C}D_{0+}^{\alpha}$ in the Caputo sense used throughout the archive.
* **Linear $0<\alpha<1$ proper-time law.** `.ultramath/smy3daw2a/m8/report.md` and `results/relativistic_mechanics_findings.tex`, Part II, Theorem 3.1: for $F(\rho)=\lambda\rho$ and $0<\alpha<1$,
  $$
  \rho(\tau)=\rho_0E_\alpha(-\lambda\tau^\alpha)>0,\qquad
  \rho(\tau)=\frac{\rho_0}{\lambda\Gamma(1-\alpha)}\,\tau^{-\alpha}\bigl(1+O(\tau^{-\alpha})\bigr)\quad(\tau\to\infty).
  \tag{1.1}
  $$
  This is the special case $p=1$ of (0.6); we quote it only as a consistency check.
* **Volume I open question.** `results/relativistic_mechanics_findings.tex`, Part II, “What remains open”, item 2: classification of positive solutions, finite stopping times and energy asymptotics for ${}^{C}D_{0+}^{\alpha}\rho=-F(\rho)$ with monotone $F$.
* **Threshold-force results and remaining gap.** `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m8/report.md`: definition (0.2) of $F_c$, Theorem 4.1 with the bound (0.7), and Scope item 6:
  > “it does not cover forces vanishing at $0$ such as $F(\rho)=\lambda\rho$ or $F(\rho)=\lambda\rho^p$ with $p>0$, which require a separate analysis.”

---

## 2. New fractional-calculus lemmas

Throughout this section $0<\alpha<1$.

### Lemma 2.1 (Volterra form, local positivity and interior regularity)

Let $F:[0,\infty)\to[0,\infty)$ be continuous and locally Lipschitz on $(0,\infty)$, and let $\rho_0>0$. Then there exists $T_1>0$ and a unique continuous $\rho:[0,T_1]\to(0,\infty)$ satisfying
$$
\rho(t)=\rho_0-\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}F(\rho(s))\,ds ,
\qquad 0\le t\le T_1.
\tag{2.1}
$$
On $(0,T_1)$ the function $\rho$ is continuously differentiable and
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=-F(\rho(t)),\qquad 0<t<T_1,
\tag{2.2}
$$
in the Caputo sense ${}^{C}D_{0+}^{\alpha}\rho=I_{0+}^{1-\alpha}\rho'$. Moreover
$$
\rho(t)<\rho_0\qquad(0<t\le T_1).
\tag{2.3}
$$

**Proof.** Choose $T_1$ small and a closed interval $K\subset(0,\infty)$ containing $[\rho_0/2,3\rho_0/2]$. Let $L$ be a Lipschitz constant of $F$ on $K$ and $M=\max_K F$. On the ball $\{\rho:\|\rho-\rho_0\|_\infty\le\rho_0/2\}\subset C[0,T_1]$, the map
$\Phi(\rho)(t)=\rho_0-I_{0+}^{\alpha}(F(\rho))(t)$ maps the ball into itself when $T_1^\alpha M/\Gamma(\alpha+1)\le\rho_0/2$, and is a contraction when $T_1^\alpha L/\Gamma(\alpha+1)<1$. Banach’s theorem gives a unique fixed point; positivity follows from $\rho(t)\ge\rho_0-T_1^\alpha M/\Gamma(\alpha+1)>0$.

For regularity, since $F(\rho)$ is bounded, the standard fractional-integral estimate
$$
\left|I_{0+}^{\alpha}g(t)-I_{0+}^{\alpha}g(s)\right|
\le \frac{2\|g\|_\infty}{\Gamma(\alpha+1)}|t-s|^\alpha
\tag{2.4}
$$
shows that $\rho-\rho_0=-I_{0+}^{\alpha}F(\rho)$ is Hölder $\alpha$ on $[0,T_1]$. Because $F$ is Lipschitz on the range of $\rho$, $F\circ\rho$ is also Hölder $\alpha$. We use the elementary regularity fact: if $\varphi\in C^\beta[0,T]$ with $0<\beta\le1$, then $I_{0+}^{\alpha}\varphi$ belongs to $C^{\alpha+\beta}[0,T]$ when $\alpha+\beta<1$, and is $C^1$ on $(0,T]$ when $\alpha+\beta>1$ (with derivative Hölder $\alpha+\beta-1$ away from $0$). This follows by writing
$$
(I_{0+}^{\alpha}\varphi)(t+h)-(I_{0+}^{\alpha}\varphi)(t)
=\frac1{\Gamma(\alpha)}
\left[\int_0^t\bigl((t+h-s)^{\alpha-1}-(t-s)^{\alpha-1}\bigr)\varphi(s)\,ds
+\int_t^{t+h}(t+h-s)^{\alpha-1}\varphi(s)\,ds\right]
$$
and estimating the first integral with the mean-value bound on the kernel and the Hölder continuity of $\varphi$, splitting at $t$. Iterating the implication
$$
\rho\in C^\beta\ \Longrightarrow\ F\circ\rho\in C^\beta,\qquad
F\circ\rho\in C^\beta\ \Longrightarrow\ \rho\in C^{\min(\alpha+\beta,1)}
$$
(finitely many times, since $\alpha>0$) yields $\rho\in C^1((0,T_1))$. Finally, for $\rho=I_{0+}^{\alpha}g+\rho_0$ with $g$ continuous, the fractional fundamental theorem gives ${}^{C}D_{0+}^{\alpha}\rho=g$ whenever $\rho$ is locally absolutely continuous; the $C^1$ regularity just proved provides this. Since $F(\rho)>0$ on $(0,T_1)$, the integral in (2.1) is strictly positive for $t>0$, proving (2.3). $\square$

### Lemma 2.2 (integration-by-parts representation of the Caputo derivative)

Let $\rho\in AC[0,t]$ be continuously differentiable on $(0,t]$, with $\rho'\in L^1(0,t)$. Then for every $t>0$,
$$
{}^{C}D_{0+}^{\alpha}\rho(t)
=\frac1{\Gamma(1-\alpha)}
\left[
t^{-\alpha}\bigl(\rho(t)-\rho(0)\bigr)
-\alpha\int_0^t(t-s)^{-\alpha-1}\bigl(\rho(s)-\rho(t)\bigr)\,ds
\right].
\tag{2.5}
$$
The integral is absolutely convergent because $\rho(s)-\rho(t)=\rho'(t)(s-t)+o(|s-t|)$ as $s\uparrow t$ and $(t-s)^{-\alpha}$ is integrable.

**Proof.** Put $u(s)=\rho(s)-\rho(t)$. Since $u(t)=0$, integration by parts on $[0,t-\varepsilon]$ and $\varepsilon\downarrow0$ gives
$$
\int_0^t(t-s)^{-\alpha}\rho'(s)\,ds
=\Big[(t-s)^{-\alpha}u(s)\Big]_0^{t}
-\alpha\int_0^t(t-s)^{-\alpha-1}u(s)\,ds
=t^{-\alpha}\bigl(\rho(t)-\rho(0)\bigr)
-\alpha\int_0^t(t-s)^{-\alpha-1}\bigl(\rho(s)-\rho(t)\bigr)\,ds.
$$
The boundary term at $s=t$ vanishes because $u(s)=O(t-s)$, hence $(t-s)^{-\alpha}u(s)=O((t-s)^{1-\alpha})\to0$. Divide by $\Gamma(1-\alpha)$. $\square$

### Lemma 2.3 (strict decrease)

Let $\rho$ be a positive solution of (2.1) on $[0,T)$ with $F$ continuous, nondecreasing, $F(\rho)>0$ on the range, and $F\circ\rho$ locally Lipschitz on $(0,T)$. Then $\rho$ is strictly decreasing on $[0,T)$:
$$
\rho'(t)<0,\qquad 0<t<T.
\tag{2.6}
$$

**Proof.** By Lemma 2.1, $\rho\in C^1((0,T))$ and
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=-F(\rho(t))<0,\qquad 0<t<T.
\tag{2.7}
$$
Also, from (2.1) and $F(\rho(s))>0$, we have $\rho(t)<\rho_0$ for every $t\in(0,T)$.

Suppose first that the open set $\{t\in(0,T):\rho'(t)>0\}$ is nonempty. Let $(t_2,t_3)$ be its leftmost connected component; the infimum $t_2$ cannot be $0$, because then $\rho'>0$ on some interval $(0,\delta)$, giving $\rho(\delta)>\rho(0)=\rho_0$, contradicting $\rho(\delta)<\rho_0$. Thus $0<t_2<t_3\le T$. On $(0,t_2]$ we have $\rho'\le0$, and on $(t_2,t_3)$ we have $\rho'>0$. Fix any $\tau\in(t_2,t_3)$; replacing $t_3$ by $\tau$ in the following argument makes all integrals lie in $[0,\tau]$.

Using ${}^{C}D_{0+}^{\alpha}\rho=I_{0+}^{1-\alpha}\rho'$ and subtracting the definitions at $t_3$ and $t_2$ (with $t_3=\tau$ if the component extends to $T$),
$$
\begin{aligned}
{}^{C}D_{0+}^{\alpha}\rho(t_3)-{}^{C}D_{0+}^{\alpha}\rho(t_2)
=\frac1{\Gamma(1-\alpha)}\Bigg[
&\int_0^{t_2}\bigl((t_3-s)^{-\alpha}-(t_2-s)^{-\alpha}\bigr)\rho'(s)\,ds \\
&+\int_{t_2}^{t_3}(t_3-s)^{-\alpha}\rho'(s)\,ds\Bigg].
\end{aligned}
\tag{2.8}
$$
For $0<s<t_2<t_3$ we have $t_3-s>t_2-s$ and $-\alpha<0$, hence
$(t_3-s)^{-\alpha}-(t_2-s)^{-\alpha}<0$; since $\rho'(s)\le0$, the first integral is nonnegative. It is in fact strictly positive: $\rho(t_2)<\rho_0$ implies $\rho'$ is not identically zero on $(0,t_2)$, and the kernel difference is strictly negative everywhere on $(0,t_2)$. The second integral is strictly positive because $\rho'>0$ on $(t_2,t_3)$. Hence
$$
{}^{C}D_{0+}^{\alpha}\rho(t_3)>{}^{C}D_{0+}^{\alpha}\rho(t_2).
\tag{2.9}
$$
On the other hand $\rho(t_3)>\rho(t_2)$ (because $\rho'>0$ on $(t_2,t_3)$), and $F$ is nondecreasing, so
$$
{}^{C}D_{0+}^{\alpha}\rho(t_3)=-F(\rho(t_3))\le-F(\rho(t_2))={}^{C}D_{0+}^{\alpha}\rho(t_2),
\tag{2.10}
$$
contradicting (2.9). Therefore $\rho'\le0$ on $(0,T)$.

It remains to exclude a plateau. If $\rho'=0$ on a nonempty interval $(a,b)\subset(0,T)$, then for $t\in(a,b)$,
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=\frac1{\Gamma(1-\alpha)}\int_0^a(t-s)^{-\alpha}\rho'(s)\,ds,
\tag{2.11}
$$
because $\rho'=0$ on $(a,t)$. Since $\rho'\le0$ on $(0,a)$, $\rho'$ is negative on a set of positive measure (as $\rho(a)<\rho_0$), and for each $s\in(0,a)$ the kernel $(t-s)^{-\alpha}$ is strictly decreasing in $t$, the right-hand side of (2.11) is strictly increasing in $t\in(a,b)$. But $\rho(t)$ is constant on $(a,b)$, so the right-hand side of (2.7) is the constant $-F(\rho(a))$, a contradiction. Thus $\rho'<0$ on $(0,T)$. $\square$

### Lemma 2.4 (monotone Tauberian lemma)

Let $0<\beta<1$, let $w:[0,\infty)\to[0,\infty)$ be nonincreasing, and suppose
$$
\int_0^T w(t)\,dt=C\,T^\beta\bigl(1+o(1)\bigr)\qquad(T\to\infty)
\tag{2.12}
$$
for some $C>0$. Then
$$
w(T)=C\beta\,T^{\beta-1}\bigl(1+o(1)\bigr)\qquad(T\to\infty).
\tag{2.13}
$$

**Proof.** Fix $0<\lambda<1$. Monotonicity gives
$$
(1-\lambda)T\,w(T)\le\int_{\lambda T}^{T}w(t)\,dt\le(1-\lambda)T\,w(\lambda T).
\tag{2.14}
$$
Since $\int_{\lambda T}^{T}w=\int_0^{T}w-\int_0^{\lambda T}w$, (2.12) yields
$$
\int_{\lambda T}^{T}w(t)\,dt=C T^\beta(1-\lambda^\beta)(1+o(1)).
\tag{2.15}
$$
The left inequality in (2.14) and (2.15) give
$\limsup_{T\to\infty}T^{1-\beta}w(T)\le C(1-\lambda^\beta)/(1-\lambda)$. Letting $\lambda\uparrow1$ gives $\limsup T^{1-\beta}w(T)\le C\beta$. The right inequality in (2.14) and (2.15), applied with $T$ replaced by $T/\lambda$ (or reading $w(\lambda T)$ with $\lambda T$ as the large variable), give
$\liminf_{T\to\infty}T^{1-\beta}w(T)\ge C\beta$. Hence (2.13). $\square$

---

## 3. Proof of Theorem A

Let $T_*$ be the maximal time such that the solution of (2.1) exists on $[0,T_*)$ and is strictly positive there. By Lemma 2.1, $T_*>0$, $\rho\in C^1((0,T_*))$, and (2.2) holds. By Lemma 2.3, $\rho$ is strictly decreasing on $[0,T_*)$. Therefore the limit
$$
L:=\lim_{t\uparrow T_*}\rho(t)\in[0,\rho_0]
\tag{3.1}
$$
exists (and if $T_*=+\infty$ this is the limit as $t\to\infty$).

We show that $T_*=+\infty$ and $L=0$.

**Step 1: $T_*$ cannot be finite with $L=0$.** Suppose $T_*<+\infty$ and $L=0$. Fix $t\in(0,T_*)$. Since $\rho$ is strictly decreasing and $\rho(T_*^-)=0$, we have $\rho(s)>\rho(t)$ for every $0\le s<t$. Lemma 2.2 gives
$$
{}^{C}D_{0+}^{\alpha}\rho(t)
=\frac1{\Gamma(1-\alpha)}
\left[
t^{-\alpha}\bigl(\rho(t)-\rho_0\bigr)
-\alpha\int_0^t(t-s)^{-\alpha-1}\bigl(\rho(s)-\rho(t)\bigr)\,ds
\right].
\tag{3.2}
$$
The integral is nonnegative because $\rho(s)-\rho(t)>0$ on $(0,t)$, and $\rho(t)-\rho_0<0$. Hence
$$
{}^{C}D_{0+}^{\alpha}\rho(t)
\le -\frac{\rho_0-\rho(t)}{\Gamma(1-\alpha)\,t^\alpha}.
\tag{3.3}
$$
For $t$ sufficiently close to $T_*<+\infty$, we have $t\le2T_*$ and $\rho_0-\rho(t)\ge\rho_0/2$, so
$$
{}^{C}D_{0+}^{\alpha}\rho(t)\le -\frac{\rho_0}{2\,\Gamma(1-\alpha)\,(2T_*)^\alpha}<0.
\tag{3.4}
$$
But the equation and the continuity of $F$ at $0$ give
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=-F(\rho(t))\longrightarrow -F(0)=0
\qquad(t\uparrow T_*),
\tag{3.5}
$$
contradicting (3.4). Thus this case is impossible.

**Step 2: $T_*$ cannot be finite with $L>0$.** If $T_*<+\infty$ and $L>0$, then $\rho(t)$ stays in a compact subinterval of $(0,\infty)$ near $T_*$. Since $F$ is locally Lipschitz there and continuous, the Volterra equation (2.1) can be continued beyond $T_*$ by the standard contraction step on $[T_*-\delta,T_*+\delta]$ with the already known history on $[0,T_*-\delta]$; the solution remains positive by continuity. This contradicts the maximality of $T_*$.

Consequently $T_*=+\infty$ and $\rho(t)>0$ for all finite $t$, and $\rho$ is global and strictly decreasing. This proves all assertions of Theorem A except $\rho(t)\to0$.

**Step 3: the limit at infinity is $0$.** Now $T_*=+\infty$. Let $L=\lim_{t\to\infty}\rho(t)\in[0,\rho_0]$ and $v(t):=-\rho'(t)\ge0$. Because $\rho$ is strictly decreasing and continuous at $0$,
$$
\int_0^T v(s)\,ds=\rho_0-\rho(T)\le\rho_0,\qquad 0<T<\infty,
\tag{3.6}
$$
so $v\in L^1(0,\infty)$ with $\int_0^\infty v=\rho_0-L$. From (2.2), $F(\rho(t))=-{}^{C}D_{0+}^{\alpha}\rho(t)=I_{0+}^{1-\alpha}v(t)$. Set
$$
w(t):=F(\rho(t))=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}v(s)\,ds,\qquad t>0.
\tag{3.7}
$$
Since $\rho$ is decreasing and $F$ is nondecreasing, $w$ is nonnegative and nonincreasing. Fubini’s theorem gives for every $T>0$
$$
\begin{aligned}
\int_0^T w(t)\,dt
&=\frac1{\Gamma(1-\alpha)}\int_0^T\!\!\!\int_0^t(t-s)^{-\alpha}v(s)\,ds\,dt \\
&=\frac1{\Gamma(2-\alpha)}\int_0^T(T-s)^{1-\alpha}v(s)\,ds \\
&\le \frac{T^{1-\alpha}}{\Gamma(2-\alpha)}\int_0^T v(s)\,ds
\le \frac{\rho_0\,T^{1-\alpha}}{\Gamma(2-\alpha)}.
\end{aligned}
\tag{3.8}
$$
If $L>0$, then $w(t)\to F(L)>0$ as $t\to\infty$ by continuity of $F$ at $L$. Since $w$ is nonincreasing, $w(t)\ge c:=F(L)>0$ for all $t\ge0$, so $\int_0^T w\ge cT$. For large $T$ this contradicts $cT\le \rho_0 T^{1-\alpha}/\Gamma(2-\alpha)$ because $1-\alpha<1$. Hence $L=0$, i.e. $\rho(t)\to0$. This completes the proof of Theorem A. $\square$

---

## 4. Proof of Theorem B

We continue under the hypotheses of Theorem A and use the notation of Step 3 above. We have $\int_0^\infty v=\rho_0$ and $w(t)\to0$.

### 4.1 Sharper integrated asymptotic

From (3.8), write
$$
\int_0^T w(t)\,dt
=\frac1{\Gamma(2-\alpha)}\left[T^{1-\alpha}\int_0^T v(s)\,ds-E_T\right],
\tag{4.1}
$$
where
$$
E_T:=\int_0^T\left(T^{1-\alpha}-(T-s)^{1-\alpha}\right)v(s)\,ds\ge0.
\tag{4.2}
$$
We claim $E_T=o(T^{1-\alpha})$. For $0\le s\le T/2$, by the mean-value theorem,
$$
0\le T^{1-\alpha}-(T-s)^{1-\alpha}
\le (1-\alpha)(T/2)^{-\alpha}s=:C_\alpha\,s\,T^{-\alpha},
\tag{4.3}
$$
so the contribution $E_T^{(1)}$ of $[0,T/2]$ satisfies
$$
E_T^{(1)}\le C_\alpha T^{-\alpha}\int_0^{T/2}s\,v(s)\,ds.
\tag{4.4}
$$
Since $v\in L^1$, one has $\int_0^{T/2}s\,v(s)\,ds=o(T)$: indeed, for any $M>0$,
$$
\int_0^{T/2}s\,v(s)\,ds\le M\int_0^Mv(s)\,ds+\frac T2\int_M^\infty v(s)\,ds
\le M\rho_0+\frac T2\int_M^\infty v,
\tag{4.5}
$$
divide by $T$ and let $T\to\infty$, then $M\to\infty$. Therefore $E_T^{(1)}=o(T^{1-\alpha})$. The contribution of $[T/2,T]$ satisfies
$$
E_T^{(2)}\le T^{1-\alpha}\int_{T/2}^T v(s)\,ds=o(T^{1-\alpha})
\tag{4.6}
$$
because $v\in L^1$. Thus $E_T=o(T^{1-\alpha})$.

Since $\int_0^T v(s)\,ds=\rho_0-\rho(T)\to\rho_0$, (4.1) gives
$$
\int_0^T w(t)\,dt
=\frac{\rho_0}{\Gamma(2-\alpha)}T^{1-\alpha}\bigl(1+o(1)\bigr)
\qquad(T\to\infty).
\tag{4.7}
$$
We now apply Lemma 2.4 with $\beta=1-\alpha\in(0,1)$ and $C=\rho_0/\Gamma(2-\alpha)$:
$$
w(T)=\frac{\rho_0(1-\alpha)}{\Gamma(2-\alpha)}\,T^{-\alpha}\bigl(1+o(1)\bigr)
=\frac{\rho_0}{\Gamma(1-\alpha)}\,T^{-\alpha}\bigl(1+o(1)\bigr),
\tag{4.8}
$$
using $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$. Since $w(T)=F(\rho(T))$, this proves (0.4).

### 4.2 Inversion for power-law forces

Assume (0.5): $F(r)=\lambda r^p(1+o(1))$ as $r\downarrow0$, with $\lambda>0$, $p>0$. Since $\rho(t)\downarrow0$, we have $F(\rho(t))=\lambda\rho(t)^p(1+o(1))$. Combining with (4.8),
$$
\lambda\,\rho(t)^p(1+o(1))
=\frac{\rho_0}{\Gamma(1-\alpha)}\,t^{-\alpha}(1+o(1)).
\tag{4.9}
$$
Taking $p$-th roots (both sides are eventually positive) yields (0.6):
$$
\rho(t)=\left(\frac{\rho_0}{\lambda\Gamma(1-\alpha)}\right)^{1/p}
t^{-\alpha/p}(1+o(1)).
$$
This proves Theorem B. $\square$

---

## 5. Covariant energy, speed and displacement asymptotics

In the model (0.1), the medium-frame energy is $E(\tau)=m\cosh\rho(\tau)$ and the speed is $v(\tau)=\tanh\rho(\tau)$. For the solution of Theorem A we have $\rho\downarrow0$ and, for a power law (0.5) with constant
$$
C_\rho:=\left(\frac{\rho_0}{\lambda\Gamma(1-\alpha)}\right)^{1/p},
\tag{5.1}
$$
the following asymptotics as $\tau\to\infty$:
$$
E(\tau)-m=\frac m2\rho(\tau)^2+O(\rho^4)
=\frac m2 C_\rho^2\,\tau^{-2\alpha/p}\bigl(1+o(1)\bigr),
\tag{5.2}
$$
$$
v(\tau)=\tanh\rho(\tau)=C_\rho\,\tau^{-\alpha/p}\bigl(1+o(1)\bigr).
\tag{5.3}
$$
In particular the energy decreases strictly to the rest energy $m$ for every finite initial rapidity, and the total released energy is $m(\cosh\rho_0-1)$ as in the archived threshold analysis. The proper-time spatial displacement along the fixed direction $N$, $s(\tau)=\int_0^\tau\sinh\rho(u)\,du$, has a sharp trichotomy at $p=\alpha$:
$$
s(\tau)=\begin{cases}
\dfrac{C_\rho}{1-\alpha/p}\,\tau^{1-\alpha/p}\bigl(1+o(1)\bigr), & 0<\alpha/p<1\ \ (p>\alpha),\\[2mm]
C_\rho\log\tau\bigl(1+o(1)\bigr), & p=\alpha,\\[2mm]
s_\infty-\dfrac{C_\rho}{\alpha/p-1}\,\tau^{1-\alpha/p}\bigl(1+o(1)\bigr), & \alpha/p>1\ \ (0<p<\alpha),
\end{cases}
\tag{5.4}
$$
where in the last case $s_\infty:=\int_0^\infty\sinh\rho(u)\,du<\infty$. Thus for continuous vanishing forces the particle never stops at a finite time, but its total displacement can nevertheless be finite when $0<p<\alpha$. The medium coordinate time satisfies $t_U(\tau)=\int_0^\tau\cosh\rho(u)\,du=\tau+o(\tau)$ (by Cesàro averaging, since $\cosh\rho-1\to0$), so the same powers hold in $t_U$.

---

## 6. Sharpness, endpoints, and comparison with archived results

1. **Continuity at zero is the exact dividing line.** By Corollary C, for nondecreasing forces with a finite positive right limit $c=F(0+)>0$, finite stopping holds with the explicit bound (0.7) of `smy59d7ve/m8`; for continuous vanishing forces $F(0)=F(0+)=0$, Theorem A forbids finite stopping. The Coulomb threshold force $F_c$ of `smy59d7ve/m8` is discontinuous at $0$ ($F_c(0)=0$, $F_c(\rho)=c$ for $\rho>0$), which is exactly why its solution reaches zero in finite time. The endpoint $c=+\infty$ (a force blowing up as $\rho\downarrow0$) is outside the theorem.
2. **Order endpoint $\alpha=1$.** For the ordinary ODE $\rho'=-F(\rho)$ with $F(\rho)=\lambda\rho^p$ and $0<p<1$, the solution reaches zero at the finite time
   $$
   T_{\mathrm{ODE}}=\frac{\rho_0^{\,1-p}}{\lambda(1-p)}.
   \tag{6.1}
   $$
   Theorem A shows that for every $0<\alpha<1$ and every $p>0$ this finite extinction disappears: $T_*=+\infty$. Thus $\alpha=1$ is a genuine threshold for finite stopping when $0<p<1$. For $p\ge1$ the ODE itself has no finite zero, so there is no discontinuity in the qualitative stopping property at $\alpha=1$ in that range; the decay law changes from exponential/power to the fractional power (0.6).
3. **The case $p=1$.** Formula (0.6) gives
   $\rho(\tau)\sim \rho_0/(\lambda\Gamma(1-\alpha))\,\tau^{-\alpha}$, exactly the archived linear tail (1.1). This is a consistency check, not a new claim.
4. **The range $p>1$.** Formula (0.6) gives a slower algebraic decay $\tau^{-\alpha/p}$ than the linear law because $F(r)\ll r$ near $0$. No finite stopping occurs.
5. **The range $0<p<1$.** Although the force dominates the linear force near zero, its fractional solution still does not hit zero in finite time; the decay is faster, $\tau^{-\alpha/p}$ with $\alpha/p>\alpha$, and the displacement becomes finite when $p<\alpha$. This is the precise fractional-memory obstruction left open in `smy59d7ve/m8`.
6. **No claim about non-monotone forces.** The monotonicity of $F$ is used twice: in the comparison contradiction of Lemma 2.3 and to make $w=F\circ\rho$ nonincreasing in the Tauberian argument. Non-monotone continuous forces vanishing at $0$ are not covered.
7. **No claim about non-Lipschitz continuous forces.** The local Lipschitz hypothesis on $(0,\infty)$ is used only to obtain $C^1$ interior regularity. All power laws $\lambda r^p$ with $p>0$ satisfy it; general continuous nondecreasing forces with $F(0)=0$ that are not locally Lipschitz are left outside this report.

---

## 7. Scope, limitations, and what is not claimed

* **Model scope.** The result concerns the scalar radial rapidity equation (0.2) of the archived proper-time model with fixed medium four-velocity $U^\mu$ and fixed spatial direction $N^\mu$. It does not treat angular dynamics on the mass hyperboloid, time-dependent/non-inertial media, curved spacetime, or a recoiling reservoir; those remain outside the archived model as stated in `.ultramath/smy3daw2a/m8/report.md`.
* **Order scope.** Only $0<\alpha<1$ is treated. The range $1<\alpha<2$, where an initial derivative is required and sign changes can occur, is not covered by this report and belongs to separate archived work (`smy59d7ve/m4`) and other directions.
* **Force scope.** Continuous, nondecreasing forces with $F(0)=0$, positive on $(0,\infty)$, and locally Lipschitz on $(0,\infty)$. Discontinuous threshold forces were already settled by `smy59d7ve/m8`; forces blowing up at zero, non-monotone forces, and forces not locally Lipschitz on $(0,\infty)$ are not claimed.
* **What is proved.** Local/global well-posedness of (0.2) in the stated class, strict positivity with no finite zero, strict decrease, convergence to zero, the transfer asymptotic (0.4), the exact power-law tail (0.6), and the covariant energy/speed/displacement asymptotics (5.2)–(5.4).
* **What is not claimed.** No claim is made about a complementarity/impact law after absorption (there is no absorption at finite time under the hypotheses), about non-radial motion, about stability of equilibria in higher-dimensional systems, or about a nonlinear fractional H-theorem. No literature-priority claim is made; the proofs use only the fractional calculus identities quoted in Section 1, the elementary lemmas of Section 2, and standard real analysis.

---

## 8. Relation to archived work and verification

The new statements are Theorems A and B, Corollary C, and formulas (5.1)–(5.4). The archived linear case (1.1) is quoted for consistency; the threshold-force formulas (0.7) are quoted from `smy59d7ve/m8` to establish the dichotomy (0.8).

`verify.py` runs deterministic checks with mpmath (45 decimal digits), numpy, and sympy; it writes `verify_output.txt`, which ends in `ALL CHECKS PASSED`. It checks:
1. the gamma identity and the integration-by-parts formula (2.5) on smooth test functions by high-precision quadrature;
2. the kernel difference sign used in (2.8)–(2.9);
3. finite-difference (L1) solves of (0.2) for five parameter sets covering $0<p<1$, $p=1$, and $p>1$: strict positivity on the grid, strict decrease, the tail ratio against (0.6), the transfer ratio against (0.4), and the endpoint inequality (3.3);
4. the threshold stopping time (0.7) quoted from `smy59d7ve/m8`;
5. the $p=1$ linear tail consistency with (1.1).

Numerical checks are corroborative only; they do not replace the proofs of Sections 2–4.
