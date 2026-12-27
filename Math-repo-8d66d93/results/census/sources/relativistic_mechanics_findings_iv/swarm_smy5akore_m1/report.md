# Constraint propagation for proper-time Caputo dissipation on the mass hyperboloid: an ambient obstruction and a global velocity-ball vector law

**Member:** m1, swarm `smy5akore`  
**Direction:** d8 (relativistic constraints and compatibility of initial data in proper-time fractional Hamiltonian mechanics)  
**Status:** complete report with full proofs and deterministic verification in `verify.py` / `verify_output.txt`.

---

## 0. The open point, conventions, and summary of results

We work in Minkowski space $\mathbb M^{1+3}$ with $c=1$ and metric
$$
\eta=\operatorname{diag}(1,-1,-1,-1),\qquad x\cdot y=\eta_{\mu\nu}x^\mu y^\nu .
$$
Let
$$
H^3_+=\{u\in\mathbb R^{1,3}:u\cdot u=1,\ u^0>0\}
$$
be the future unit mass hyperboloid (the mass-shell/Hamiltonian constraint $u^2=1$, equivalently $p^2=m^2$ for $p=mu$), and let $U$ be a fixed future unit timelike vector ($U^2=1$), representing an inertial medium four-velocity. The archived volume lists as an explicit open point:

> **Open point (volume I, Part II, “What remains open”, item 5; `.ultramath/smy3daw2a/m8/report.md`, §7 item 5).** “The radial ansatz fixes the spatial direction in the medium frame. A full vector law on the unit mass hyperboloid $H^3$ that damps both rapidity and angular deviations, preserves $u^2=1$, and admits a Lyapunov/passivity proof is open in this report.”

The same archived report notes in Remark 3.4 that its radial construction keeps the spatial direction $N$ fixed in the medium rest space (no deflection), and the accepted follow-up `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m8/report.md` (§5) repeats that angular dynamics on the mass hyperboloid is not treated. We settle the existence question for this open point in a precise, self-contained sense and identify a sharp obstruction for the most direct ambient formulation.

**New results of this report.**

1. **Ambient tangent Caputo obstruction (Theorem 2.3).** Let $0<\alpha<1$ and let $F\in C^1(\Omega,\mathbb R^{1,3})$ be defined on an open neighbourhood $\Omega$ of $H^3_+$ and tangent to the mass hyperboloid: $u\cdot F(u)=0$ for all $u\in H^3_+$. Consider the autonomous proper-time Caputo equation
   $$
   {}^{C}D_{0+}^{\alpha}u=F(u),\qquad u(0)=u_0\in H^3_+,
   \tag{0.1}
   $$
   in its standard continuous (mild/Volterra) formulation. If $F(u_0)\neq0$, no such solution exists; if $F(u_0)=0$, the unique solution is the constant $u\equiv u_0$. The formal short-time expansion would force
   $$
   u(t)\cdot u(t)=1+\bigl(R(\alpha)-1\bigr)\frac{|F(u_0)|_U^2}{\Gamma(1+\alpha)^2}\,t^{2\alpha}+o(t^{2\alpha}),
   \qquad
   R(\alpha):=\frac{2\Gamma(1+\alpha)^2}{\Gamma(1+2\alpha)},
   \tag{0.2}
   $$
   and $R(\alpha)>1$ for every $0<\alpha<1$. Thus no nonconstant autonomous componentwise ambient Caputo vector law with a smooth tangent field on $H^3_+$ can propagate the mass-shell constraint. The obstruction is sharp at $\alpha=1$, where $R(1)=1$ and the ordinary tangent ODE preserves $u^2=1$.

2. **A global full vector law on $H^3_+$ in the velocity-ball chart (Theorem 3.2).** Define the global chart of $H^3_+$ by
   $$
   w=\Psi_U(u):=\frac{u}{u\cdot U}-U\in U^\perp \quad (w\cdot U=0,\ |w|_U<1),
   \qquad
   u=\Phi_U(w):=\frac{U+w}{\sqrt{1-|w|_U^2}},
   \tag{0.3}
   $$
   where $|w|_U:=\sqrt{-w\cdot w}$ is the Euclidean norm on the spacelike hyperplane $U^\perp$. Let $A:U^\perp\to U^\perp$ be symmetric and positive definite with respect to the Euclidean inner product on $U^\perp$, with eigenvalues $0<a_{\min}\le\dots\le a_{\max}$ (for instance the isotropic choice $A=\lambda I$, $\lambda>0$, or the anisotropic axis choice $A=\lambda_\parallel P_\parallel+\lambda_\perp P_\perp$ below). Then the intrinsic vector equation on $H^3_+$
   $$
   {}^{C}D_{0+}^{\alpha}\!\left(\frac{u}{u\cdot U}\right)
   =-A\left(\frac{u}{u\cdot U}-U\right),
   \qquad u(0)=u_0\in H^3_+,
   \tag{0.4}
   $$
   equivalently ${}^{C}D_{0+}^{\alpha}w=-Aw$ with $w(0)=w_0=\Psi_U(u_0)$, has a unique global solution for every $u_0\in H^3_+$. Writing $w_0=\sum_j w_{0j}e_j$ in an orthonormal eigenbasis $\{e_j\}$ of $A$ with $Ae_j=a_j e_j$, it is
   $$
   w(\tau)=\sum_{j=1}^3 w_{0j}\,E_\alpha(-a_j\tau^\alpha)\,e_j,
   \qquad
   u(\tau)=\Phi_U(w(\tau)).
   \tag{0.5}
   $$
   For every $\tau\ge0$,
   $$
   u(\tau)^2=1,\qquad u^0(\tau)>0,\qquad u(\tau)\cdot U=\frac{1}{\sqrt{1-|w(\tau)|_U^2}}\ge1,
   \tag{0.6}
   $$
   and $x(\tau)=x_0+\int_0^\tau u(s)\,ds$ has $\tau$ as its proper time. For $p=mu$ and $f=dp/d\tau$:
   $$
   p^2=m^2,\qquad f\cdot u=0,\qquad
   \frac{dE}{d\tau}=f\cdot U\le0,\qquad E(\tau):=p\cdot U=\frac{m}{\sqrt{1-|w(\tau)|_U^2}},
   \tag{0.7}
   $$
   with strict inequality for all $\tau>0$ whenever $u_0\ne U$. For $w_0\neq0$, both $L_1(\tau):=|w(\tau)|_U^2$ and $L_2(\tau):=E(\tau)-m$ are strictly decreasing Lyapunov functions, with $L_1(0)<1$, $L_1(\infty)=0$, $L_2(\infty)=0$. Thus (0.4) is a full vector law on $H^3_+$ preserving the mass shell exactly, with a complete Lyapunov/passivity proof. For the anisotropic axis choice, transverse angular components decay to zero and the acute angle to the chosen medium axis has the exact asymptotic reduction factor $\lambda_\parallel/\lambda_\perp$ (Theorem 3.2(v)); for the isotropic choice all three velocity components decay with the same Mittag–Leffler factor and the law is covariant under the full stabilizer of $U$.

All statements are proved below. The only archive result used as an input is the scalar Mittag–Leffler lemma quoted in Section 1; exact archive paths and formulas, separated from the new material, are listed in `sources.md`. Deterministic symbolic/numerical checks are in `verify.py` and `verify_output.txt`.

---

## 1. Preliminaries and the quoted scalar Mittag–Leffler lemma

Fix $0<\alpha<1$ and $T>0$. For $f\in L^1(0,T)$ define
$$
I_{0+}^{\alpha}f(t)=\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}f(s)\,ds,
\qquad
{}^{C}D_{0+}^{\alpha}f(t)=I_{0+}^{1-\alpha}f'(t)
$$
whenever $f'\in L^1_{\mathrm{loc}}$; for continuous solutions of Caputo equations we use the standard equivalent mild (Volterra) formulation
$$
u(t)=u_0+\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}F(u(s))\,ds,
\qquad 0\le t\le T.
\tag{1.1}
$$
For $u\in AC_{\mathrm{loc}}$ this is equivalent to ${}^{C}D_{0+}^{\alpha}u=F(u)$.

We use the following archived scalar result, quoted from `.ultramath/smy3daw2a/m8/report.md`, Lemma 2.1, equations (2.1)–(2.6), and Lemma 2.2, equations (2.9)–(2.11) (also recorded in `sources.md`).

**Lemma 1.1 (archived scalar Mittag–Leffler lemma; quoted, not re-proved here).** Let $0<\alpha<1$ and $a>0$, and set
$$
y_a(t):=E_\alpha(-a t^\alpha),\qquad t\ge0,
$$
where $E_\alpha(z)=\sum_{n=0}^{\infty}z^n/\Gamma(\alpha n+1)$. Then:
1. $y_a\in C([0,\infty))\cap AC_{\mathrm{loc}}[0,\infty)$, $y_a(0)=1$, and $0<y_a(t)<1$ for every $t>0$;
2. $y_a'(t)<0$ for every $t>0$, and
   $$
   y_a(t)=1-\frac{a}{\Gamma(1+\alpha)}t^\alpha+O(t^{2\alpha})\quad(t\downarrow0),
   \qquad
   y_a'(t)=-\frac{a}{\Gamma(\alpha)}t^{\alpha-1}+O(t^{2\alpha-1})\quad(t\downarrow0);
   $$
3. as $t\to\infty$,
   $$
   y_a(t)=\frac{t^{-\alpha}}{a\,\Gamma(1-\alpha)}+O(t^{-2\alpha});
   $$
4. $y_a$ is the unique solution in $C([0,\infty))\cap AC_{\mathrm{loc}}$ of ${}^{C}D_{0+}^{\alpha}y=-a y$, $y(0)=1$.

The archive proof uses the positive Stieltjes density
$$
p_{\alpha,a}(r)=\frac{a\sin(\pi\alpha)}{\pi}\,
\frac{r^{\alpha-1}}{r^{2\alpha}+2ar^\alpha\cos(\pi\alpha)+a^2},\quad r>0,
$$
with $E_\alpha(-a t^\alpha)=\int_0^\infty e^{-rt}p_{\alpha,a}(r)\,dr$; see the quoted equations in `sources.md`. We do not re-prove Lemma 1.1.

We also recall the elementary reverse Cauchy fact: for future unit timelike $U,u$, $u\cdot U\ge1$ with equality iff $u=U$. Consequently the hyperplane $U^\perp$ is spacelike and the quadratic form $w\mapsto -w^2$ is a Euclidean norm on it; we write $|w|_U=\sqrt{-w^2}$.

---

## 2. The ambient tangent Caputo obstruction

The purpose of this section is to isolate precisely why the most direct formulation—an autonomous componentwise Caputo equation for the four-velocity with a tangent vector field on $H^3_+$—cannot propagate the mass-shell constraint for $0<\alpha<1$. This is an obstruction, not a claim against intrinsic-coordinate or reconstructed laws such as (0.4).

### 2.1 A second-order expansion lemma

**Lemma 2.1 (second-order short-time expansion).** Let $0<\alpha<1$, let $u_0\in\mathbb R^{1,3}$, let $F\in C^1$ in a neighbourhood of $u_0$, and let $u\in C([0,T],\mathbb R^{1,3})$ satisfy
$$
u(t)=u_0+\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}F(u(s))\,ds,
\qquad 0\le t\le T.
\tag{2.1}
$$
Put $F_0=F(u_0)$ and $DF_0=DF(u_0)$. Then, as $t\downarrow0$,
$$
u(t)=u_0+a\,t^\alpha+b\,t^{2\alpha}+o(t^{2\alpha}),
\tag{2.2}
$$
where
$$
a=\frac{F_0}{\Gamma(1+\alpha)},
\qquad
b=\frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}\,DF_0[a].
\tag{2.3}
$$

**Proof.** Since $u$ is continuous and $F$ is continuous near $u_0$, $F(u(s))$ is bounded on a small interval, so (2.1) gives $u(t)-u_0=O(t^\alpha)$. Hence
$$
F(u(s))=F_0+o(1)\qquad(s\downarrow0).
$$
Write $F(u(s))-F_0=\varepsilon(s)$ with $\varepsilon(s)\to0$. Substituting $s=tr$ in $I_{0+}^{\alpha}\varepsilon$ gives
$$
I_{0+}^{\alpha}\varepsilon(t)
=\frac{t^\alpha}{\Gamma(\alpha)}\int_0^1(1-r)^{\alpha-1}\varepsilon(tr)\,dr
=o(t^\alpha)
$$
by dominated convergence, since $|\varepsilon(tr)|\le \sup|\varepsilon|$ and $(1-r)^{\alpha-1}\in L^1(0,1)$. Therefore
$$
u(t)=u_0+\frac{F_0}{\Gamma(1+\alpha)}t^\alpha+o(t^\alpha)
=u_0+a\,t^\alpha+o(t^\alpha).
\tag{2.4}
$$
Now $F\in C^1$ near $u_0$, so
$$
F(u(s))=F_0+DF_0\bigl(u(s)-u_0\bigr)+O\bigl(|u(s)-u_0|^2\bigr)
=F_0+DF_0[a]\,s^\alpha+o(s^\alpha),
$$
because $u(s)-u_0=a s^\alpha+o(s^\alpha)$ and $s^{2\alpha}=o(s^\alpha)$. Applying $I_{0+}^{\alpha}$ to the three terms gives
$$
I_{0+}^{\alpha}F_0=\frac{F_0}{\Gamma(1+\alpha)}t^\alpha,
\qquad
I_{0+}^{\alpha}\bigl(s^\alpha\bigr)=\frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}t^{2\alpha},
$$
and $I_{0+}^{\alpha}[o(s^\alpha)]=o(t^{2\alpha})$. The last estimate follows by writing $s^\alpha\eta(s)$ with $\eta(s)\to0$ and performing the same scaling $s=tr$: the factor $(1-r)^{\alpha-1}r^\alpha$ is integrable on $(0,1)$ and dominated convergence applies. Combining terms gives (2.2)–(2.3). $\square$

### 2.2 The coefficient inequality

**Lemma 2.2.** Define
$$
R(\alpha):=\frac{2\Gamma(1+\alpha)^2}{\Gamma(1+2\alpha)},\qquad 0\le\alpha\le1.
$$
Then $R(0^+)=2$, $R(1)=1$, $R'(1)=-1$, and
$$
R(\alpha)>1\qquad\text{for every }0<\alpha<1.
\tag{2.5}
$$

**Proof.** Put $\varphi(\alpha)=\log R(\alpha)=\log2+2\log\Gamma(1+\alpha)-\log\Gamma(1+2\alpha)$. Since the digamma function $\psi=(\log\Gamma)'$ is strictly increasing on $(0,\infty)$ (indeed $\psi'(x)=\sum_{n=0}^{\infty}(n+x)^{-2}>0$), for $\alpha>0$,
$$
\varphi'(\alpha)=2\psi(1+\alpha)-2\psi(1+2\alpha)<0.
$$
Thus $\varphi$ is strictly decreasing on $[0,1]$. Since
$$
R(1)=\frac{2\Gamma(2)^2}{\Gamma(3)}=\frac{2\cdot1^2}{2}=1,
\qquad \varphi(1)=\log R(1)=0,
$$
it follows that $\varphi(\alpha)>0$, i.e. $R(\alpha)>1$, for every $0<\alpha<1$. Also $\varphi'(1)=2\psi(2)-2\psi(3)=2(1-\gamma)-2(3/2-\gamma)=-1$, hence $R'(1)=-1$. Finally $R(0^+)=2\Gamma(1)^2/\Gamma(1)=2$. $\square$

### 2.3 The obstruction theorem

**Theorem 2.3 (no nonconstant ambient tangent Caputo law).** Let $0<\alpha<1$, let $\Omega$ be an open neighbourhood of $H^3_+$ in $\mathbb R^{1,3}$, and let $F\in C^1(\Omega,\mathbb R^{1,3})$ satisfy the tangency condition
$$
u\cdot F(u)=0\qquad\text{for all }u\in H^3_+.
\tag{2.6}
$$
Let $u_0\in H^3_+$ and let $u\in C([0,T],H^3_+)$ be a continuous mild solution of (2.1) with $F_0=F(u_0)$. Then $F_0=0$, and the unique such solution is the constant $u(t)\equiv u_0$. In particular:
- if $F(u_0)\neq0$, there is no continuous solution of ${}^{C}D_{0+}^{\alpha}u=F(u)$ with $u(0)=u_0$ and values in $H^3_+$ on any interval $[0,T]$;
- if $F$ admits a solution from every initial $u_0\in H^3_+$, then $F\equiv0$ on $H^3_+$ and every solution is constant.

**Proof.** Suppose first that (2.1) holds. By Lemma 2.1,
$$
u(t)=u_0+a\,t^\alpha+b\,t^{2\alpha}+o(t^{2\alpha}),
\qquad
a=\frac{F_0}{\Gamma(1+\alpha)},\quad
b=\frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}DF_0[a].
\tag{2.7}
$$
Because $u(t)\in H^3_+$ for all $t$, we have $u(t)\cdot u(t)=1$. Expanding the norm using (2.7) gives
$$
0=u(t)\cdot u(t)-1
=2(u_0\cdot a)t^\alpha+\bigl(a\cdot a+2u_0\cdot b\bigr)t^{2\alpha}+o(t^{2\alpha}).
\tag{2.8}
$$
The term $t^\alpha$ yields $u_0\cdot a=0$, hence $u_0\cdot F_0=0$ (which also follows directly from (2.6)). Because $F$ is tangent on $H^3_+$, the vector $a$ is tangent to $H^3_+$ at $u_0$. Choose a smooth curve $\gamma(s)$ in $H^3_+$ with $\gamma(0)=u_0$ and $\gamma'(0)=a$ (for example, if $|a|_U>0$, $\gamma(s)=\cosh(|a|_Us)\,u_0+\sinh(|a|_Us)\,\frac{a}{|a|_U}$). Differentiating the identity $\gamma(s)\cdot F(\gamma(s))=0$ at $s=0$ gives
$$
a\cdot F_0+u_0\cdot DF_0[a]=0.
\tag{2.9}
$$
Since $F_0=\Gamma(1+\alpha)a$ and $a\cdot a=-|a|_U^2\le0$, equation (2.9) yields
$$
u_0\cdot DF_0[a]=-a\cdot F_0=-\Gamma(1+\alpha)\,a\cdot a
=\Gamma(1+\alpha)\,|a|_U^2.
\tag{2.10}
$$
Consequently
$$
u_0\cdot b
=\frac{\Gamma(1+\alpha)}{\Gamma(1+2\alpha)}\,u_0\cdot DF_0[a]
=\frac{\Gamma(1+\alpha)^2}{\Gamma(1+2\alpha)}\,|a|_U^2.
\tag{2.11}
$$
The coefficient of $t^{2\alpha}$ in (2.8) is therefore
$$
a\cdot a+2u_0\cdot b
=-|a|_U^2+2\frac{\Gamma(1+\alpha)^2}{\Gamma(1+2\alpha)}\,|a|_U^2
=\bigl(R(\alpha)-1\bigr)|a|_U^2.
\tag{2.12}
$$
By Lemma 2.2, $R(\alpha)-1>0$ for $0<\alpha<1$. If $F_0\neq0$, then $a=F_0/\Gamma(1+\alpha)\neq0$, so $|a|_U>0$ (tangent vectors to $H^3_+$ are spacelike in the Lorentzian metric). Then (2.12) is strictly positive, contradicting (2.8), which requires the coefficient to vanish. Hence $F_0=0$.

It remains to check that when $F_0=0$ the only solution is constant. The constant $u(t)\equiv u_0$ is a solution because $F(u_0)=0$. If $u$ is any solution, let $w=u-u_0$. On a small interval the range of $u$ lies in a compact subset of $\Omega$ on which $F$ is Lipschitz with constant $L$. Since $F(u_0)=0$,
$$
|w(t)|\le L I_{0+}^{\alpha}|w|(t).
$$
Iterating this inequality gives
$$
|w(t)|\le \frac{L^n t^{n\alpha}}{\Gamma(n\alpha+1)}\,\|w\|_\infty
\qquad(n\ge1),
\tag{2.13}
$$
and the right-hand side tends to $0$ as $n\to\infty$ for every fixed $t$. Hence $w=0$, proving uniqueness and the theorem. $\square$

**Remark 2.4 (meaning and sharpness).**
1. The theorem is an obstruction only for an *ambient autonomous componentwise* Caputo equation on $u$ with a smooth tangent force field. It does not forbid the archived scalar rapidity law (which evolves a scalar coordinate and reconstructs $u$) or the intrinsic velocity-ball law of Section 3 (which evolves the nonlinear chart coordinate $w=\Psi_U(u)$). Indeed, for those laws the vector ${}^{C}D_{0+}^{\alpha}u$ is not a function of $u$ alone; the Caputo memory and the reconstruction enter nonlinearly.
2. At $\alpha=1$, $R(1)=1$, the coefficient obstruction disappears, and a classical tangent ODE ${}^{C}D_{0+}^{1}u=u'=F(u)$ preserves the mass shell because
   $$
   \frac{d}{d\tau}(u^2)=2u\cdot F(u)=0.
   $$
   The law (0.4) at $\alpha=1$ also preserves the mass shell, with $w(\tau)=e^{-A\tau}w_0$. Thus $\alpha=1$ is the sharp endpoint of the obstruction within $0<\alpha\le1$.
3. As $\alpha\downarrow0$, $R(\alpha)\to2$, so the positive coefficient in (2.12) tends to $|a|_U^2$; no claim is made about a fractional model at $\alpha=0$, where the standard Caputo normalization changes.
4. For $1<\alpha<2$ a second initial jet is required and the scalar kernel is no longer positive; the expansion argument above is specific to $0<\alpha<1$ and is not asserted for $1<\alpha<2$.

---

## 3. A global full vector law on $H^3_+$ in the velocity-ball chart

Part II of the archived volume treats the radial model with a fixed spatial direction $N$. The open point asks for a full vector law on $H^3$ that damps rapidity and angular deviations, preserves $u^2=1$, and admits a Lyapunov/passivity proof. Here we construct one global family of such laws. The construction uses the global velocity-ball chart of $H^3_+$ associated with the medium four-velocity $U$ (the Poincaré ball model of hyperbolic space).

### 3.1 The velocity-ball chart

Let $U$ be a fixed future unit timelike vector. Define
$$
B_U:=\{w\in U^\perp:\ |w|_U<1\},
\qquad U^\perp=\{w:w\cdot U=0\},\quad |w|_U:=\sqrt{-w^2}.
\tag{3.1}
$$
For $w\in B_U$ put
$$
\Phi_U(w):=\frac{U+w}{\sqrt{1-|w|_U^2}},
\tag{3.2}
$$
and for $u\in H^3_+$ put
$$
\Psi_U(u):=\frac{u}{u\cdot U}-U.
\tag{3.3}
$$

**Lemma 3.1 (global chart).** $\Psi_U:H^3_+\to B_U$ and $\Phi_U:B_U\to H^3_+$ are mutually inverse bijections. Moreover, for every $w\in B_U$ and $u=\Phi_U(w)$:
$$
u^2=1,\qquad u^0>0,\qquad u\cdot U=\frac{1}{\sqrt{1-|w|_U^2}},\qquad
w=\frac{u}{u\cdot U}-U.
\tag{3.4}
$$

**Proof.** First let $w\in B_U$. Since $w\cdot U=0$ and $w^2=-|w|_U^2$,
$$
(U+w)\cdot(U+w)=1-|w|_U^2>0,
\qquad
(U+w)\cdot U=1>0.
$$
Thus $U+w$ is future timelike, and division by the positive scalar $\sqrt{1-|w|_U^2}$ gives $u^2=1$, $u^0>0$, i.e. $u\in H^3_+$. Also
$$
u\cdot U=\frac{(U+w)\cdot U}{\sqrt{1-|w|_U^2}}
=\frac{1}{\sqrt{1-|w|_U^2}}.
$$
Furthermore
$$
\Psi_U(u)=\frac{u}{u\cdot U}-U
=\frac{U+w}{\sqrt{1-|w|_U^2}}\sqrt{1-|w|_U^2}-U=w.
$$
Conversely, let $u\in H^3_+$ and set $w=\Psi_U(u)=u/(u\cdot U)-U$. Then
$$
w\cdot U=\frac{u\cdot U}{u\cdot U}-U\cdot U=1-1=0,
$$
so $w\in U^\perp$, and
$$
w^2=\frac{u^2}{(u\cdot U)^2}-2\frac{u\cdot U}{u\cdot U}+U^2
=\frac{1}{(u\cdot U)^2}-1.
\tag{3.5}
$$
Hence $|w|_U^2=1-1/(u\cdot U)^2$. Since $u,U$ are future unit timelike, $u\cdot U\ge1$, so $0\le |w|_U<1$ (strict because $u\cdot U<\infty$; if $u=U$, $w=0$). Thus $w\in B_U$. Also $1-|w|_U^2=1/(u\cdot U)^2$ and $\sqrt{1-|w|_U^2}=1/(u\cdot U)$, so
$$
\Phi_U(w)=\frac{U+\frac{u}{u\cdot U}-U}{1/(u\cdot U)}=u.
$$
This proves the lemma. $\square$

### 3.2 The vector law

Let $A:U^\perp\to U^\perp$ be symmetric with respect to the Euclidean inner product $\langle v,w\rangle_U:=-v\cdot w$ and positive definite, i.e.
$$
\langle Av,w\rangle_U=\langle v,Aw\rangle_U,\qquad \langle Av,v\rangle_U>0\quad(v\neq0).
\tag{3.6}
$$
Choose an orthonormal basis $e_1,e_2,e_3$ of $U^\perp$ ($e_i\cdot e_j=-\delta_{ij}$) with $Ae_j=a_j e_j$, $0<a_j\le a_{\max}<\infty$. (In $d$ spatial dimensions the same formulas hold with $j=1,\dots,d$; we write $d=3$.) Define the vector equation in the chart $w$ and its intrinsic form in $u$:
$$
{}^{C}D_{0+}^{\alpha}w=-Aw,
\qquad w(0)=w_0\in B_U,
\tag{3.7}
$$
or equivalently, since ${}^{C}D_{0+}^{\alpha}U=0$,
$$
{}^{C}D_{0+}^{\alpha}\!\left(\frac{u}{u\cdot U}\right)
=-A\left(\frac{u}{u\cdot U}-U\right),
\qquad u(0)=u_0=\Phi_U(w_0)\in H^3_+.
\tag{3.8}
$$
Equation (3.8) is a closed vector equation on $H^3_+$: it uses only $u$, $U$, and the tensor $A$ on $U^\perp$. It is Poincaré covariant in the following precise sense: under a proper Poincaré transformation $x'^\mu=\Lambda^\mu{}_\nu x^\nu+a^\mu$ with $U'=\Lambda U$, $N'_\star=\Lambda N_\star$ (when an axis $N_\star$ is present), and $A'=\Lambda A\Lambda^{-1}$, proper time is invariant, $u'=\Lambda u$, $w'=\Lambda w$, and (3.7)–(3.8) retain the same form.

**Theorem 3.2 (global full vector law on $H^3_+$).** Let $0<\alpha<1$, let $U$ be a fixed future unit timelike vector, let $A$ be symmetric positive definite on $U^\perp$ with eigenvalues $a_j>0$, and let $u_0\in H^3_+$ with $w_0=\Psi_U(u_0)\in B_U$ and coordinates $w_0=\sum_j w_{0j}e_j$ in an orthonormal eigenbasis of $A$. Then:

**(i) Existence, uniqueness, and constraint preservation.** The system (3.7) has the unique continuous solution
$$
w(\tau)=\sum_{j=1}^3 w_{0j}\,E_\alpha(-a_j\tau^\alpha)\,e_j,
\qquad \tau\ge0,
\tag{3.9}
$$
and for every $\tau\ge0$,
$$
|w(\tau)|_U^2=\sum_{j=1}^3 w_{0j}^2\,E_\alpha(-a_j\tau^\alpha)^2
\le |w_0|_U^2<1.
\tag{3.10}
$$
If $w_0\neq0$, the inequality is strict for every $\tau>0$ and $w(\tau)\ne0$ for every finite $\tau$. Define
$$
u(\tau):=\Phi_U(w(\tau))=\frac{U+w(\tau)}{\sqrt{1-|w(\tau)|_U^2}},
\qquad
x(\tau):=x_0+\int_0^\tau u(s)\,ds .
\tag{3.11}
$$
Then $u(\tau)\in H^3_+$ and $u(\tau)^2=1$ for all $\tau\ge0$, $u(\tau)\cdot U\ge1$, and the parameter $\tau$ is exactly the proper time of the worldline $x$.

**(ii) Mass shell and four-force.** With $p(\tau):=m u(\tau)$ ($m>0$ constant),
$$
p(\tau)^2=m^2,\qquad
f(\tau):=\frac{dp}{d\tau}(\tau)=m u'(\tau)\in L^1_{\mathrm{loc}}([0,\infty),\mathbb R^{1,3}),
\qquad
f(\tau)\cdot u(\tau)=0\quad\text{a.e.}
\tag{3.12}
$$
Near $\tau=0$,
$$
w'(\tau)=-\frac{Aw_0}{\Gamma(\alpha)}\tau^{\alpha-1}+O(\tau^{2\alpha-1}),
\qquad
u'(\tau)=-\frac{D\Phi_U(w_0)[Aw_0]}{\Gamma(\alpha)}\tau^{\alpha-1}+O(\tau^{2\alpha-1}),
\tag{3.13}
$$
so acceleration is singular at the initial time whenever $Aw_0\ne0$, but $f\in L^1_{\mathrm{loc}}$ and the total impulse is finite: $\int_0^\infty |w'|_U\,d\tau\le\sum_j|w_{0j}|$, and hence $\int_0^\infty |f|\,d\tau<\infty$.

**(iii) Energy passivity and Lyapunov functions.** The medium-frame energy is
$$
E(\tau):=p(\tau)\cdot U=m u(\tau)\cdot U
=\frac{m}{\sqrt{1-|w(\tau)|_U^2}}.
\tag{3.14}
$$
For $w_0\neq0$, both
$$
L_1(\tau):=|w(\tau)|_U^2,
\qquad
L_2(\tau):=E(\tau)-m
\tag{3.15}
$$
are strictly decreasing on $[0,\infty)$, with $L_1(\infty)=L_2(\infty)=0$, and
$$
\frac{dE}{d\tau}=f(\tau)\cdot U
=\frac{m}{2}\bigl(1-|w|_U^2\bigr)^{-3/2}
\frac{d}{d\tau}|w|_U^2\le0
\tag{3.16}
$$
(strictly negative for $\tau>0$ when $w_0\neq0$). Thus $f\cdot U\le0$: the law is strictly passive relative to the medium. If $w_0=0$, then $w\equiv0$, $u\equiv U$, $E\equiv m$, and $f\equiv0$.

**(iv) Exact large-time asymptotics.** Suppose $w_0\neq0$ and put
$$
C_A:=\sum_{j=1}^3\frac{w_{0j}^2}{a_j^2}>0.
\tag{3.17}
$$
Then, as $\tau\to\infty$,
$$
|w(\tau)|_U=\frac{\sqrt{C_A}}{\Gamma(1-\alpha)}\,\tau^{-\alpha}+O(\tau^{-2\alpha}),
\tag{3.18}
$$
the speed relative to the medium and the rapidity $\rho=\operatorname{arcosh}(u\cdot U)$ satisfy
$$
|v(\tau)|=\tanh\rho(\tau)
=\frac{\sqrt{C_A}}{\Gamma(1-\alpha)}\,\tau^{-\alpha}+O(\tau^{-2\alpha}),
\qquad
\rho(\tau)=\frac{\sqrt{C_A}}{\Gamma(1-\alpha)}\,\tau^{-\alpha}+O(\tau^{-2\alpha}),
\tag{3.19}
$$
and the energy and spatial momentum obey
$$
E(\tau)-m=\frac{m C_A}{2\Gamma(1-\alpha)^2}\,\tau^{-2\alpha}
+O(\tau^{-3\alpha}),
\qquad
|\mathbf p(\tau)|=\frac{m\sqrt{C_A}}{\Gamma(1-\alpha)}\,\tau^{-\alpha}
+O(\tau^{-2\alpha}).
\tag{3.20}
$$
In particular, if $w_0\neq0$ the particle never reaches $U$ at finite proper time, and the total medium-frame energy released is
$$
E(0)-m=m\left(\frac{1}{\sqrt{1-|w_0|_U^2}}-1\right)
=m(u_0\cdot U-1)>0.
\tag{3.21}
$$
The final four-momentum is $mU$, and the net medium four-momentum transfer is $p(0)-mU=m(u_0-U)$.

**(v) Angular and vector damping.** In the medium rest frame $U=(1,\mathbf 0)$, $w=(0,\mathbf v)$ and (3.2) gives $u=\gamma(1,\mathbf v)$ with $\gamma=(1-|\mathbf v|^2)^{-1/2}$; the vector law is the componentwise Caputo system
$$
{}^{C}D_{0+}^{\alpha}\mathbf v=-A\mathbf v,
\qquad
\mathbf v(\tau)=\sum_{j=1}^3 w_{0j}E_\alpha(-a_j\tau^\alpha)e_j .
\tag{3.22}
$$
Thus every Cartesian component of the relative velocity decays to zero. If the medium has a distinguished axis $N_\star\in U^\perp$ with $N_\star^2=-1$ and one takes the axisymmetric choice
$$
A=\lambda_\parallel P_\parallel+\lambda_\perp P_\perp,
\qquad \lambda_\parallel,\lambda_\perp>0,
\tag{3.23}
$$
where $P_\parallel$ projects onto $\operatorname{span}(N_\star)$ and $P_\perp$ onto $U^\perp\cap N_\star^\perp$, then writing $\mathbf v=v_\parallel N_\star+\mathbf v_\perp$,
$$
v_\parallel(\tau)=E_\alpha(-\lambda_\parallel\tau^\alpha)v_\parallel(0),
\qquad
\mathbf v_\perp(\tau)=E_\alpha(-\lambda_\perp\tau^\alpha)\mathbf v_\perp(0).
\tag{3.24}
$$
Hence $|\mathbf v_\perp(\tau)|$ decreases strictly to $0$ for every initial datum. If $v_\parallel(0)\neq0$, the acute angle $\theta(\tau)$ between $\mathbf v(\tau)$ and the axis $N_\star$ satisfies
$$
\tan\theta(\tau)=\frac{|\mathbf v_\perp(\tau)|}{|v_\parallel(\tau)|}
=\frac{|\mathbf v_\perp(0)|}{|v_\parallel(0)|}\,
\frac{E_\alpha(-\lambda_\perp\tau^\alpha)}
     {E_\alpha(-\lambda_\parallel\tau^\alpha)} .
\tag{3.25}
$$
In particular, by (3.18),
$$
\lim_{\tau\to\infty}\tan\theta(\tau)
=\frac{\lambda_\parallel}{\lambda_\perp}\tan\theta(0)<\tan\theta(0)
\quad\text{if }\lambda_\perp>\lambda_\parallel,\ 0<\theta(0)<\frac{\pi}{2}.
\tag{3.26}
$$
Moreover, near $\tau=0$ the ratio is $1-(\lambda_\perp-\lambda_\parallel)\tau^\alpha/\Gamma(1+\alpha)+o(\tau^\alpha)$, so the angle initially decreases when $\lambda_\perp>\lambda_\parallel$; it need not be monotone at intermediate times because $E_\alpha(-x)$ has a non-monotone ratio for some $\alpha$, and no monotonicity is claimed. By taking $\lambda_\parallel/\lambda_\perp$ arbitrarily small while keeping both positive, the asymptotic angular ratio $\tan\theta(\infty)/\tan\theta(0)$ can be made arbitrarily small, although for every fixed positive $\lambda_\parallel$ it remains nonzero for generic initial data. For the isotropic choice $\lambda_\parallel=\lambda_\perp=\lambda$, $\mathbf v(\tau)=E_\alpha(-\lambda\tau^\alpha)\mathbf v(0)$ (direction fixed in the medium frame) and the law is covariant under all spatial rotations fixing $U$. For the anisotropic choice it is covariant under rotations around the axis $N_\star$.

**Proof.**

*(i)* Each component $w_j(\tau):=w_{0j}E_\alpha(-a_j\tau^\alpha)$ is, by the quoted scalar Lemma 1.1, in $C([0,\infty))\cap AC_{\mathrm{loc}}$ and solves
$$
{}^{C}D_{0+}^{\alpha}w_j=-a_jw_j,\qquad w_j(0)=w_{0j}.
$$
By linearity and uniqueness of the scalar Volterra equation, (3.9) is the unique continuous solution of (3.7) within $U^\perp$. Formula (3.10) follows from Lemma 1.1(1): $0<E_\alpha(-a_j\tau^\alpha)\le1$, and each factor is strictly less than $1$ for $\tau>0$, so if at least one $w_{0j}\neq0$ the sum is strictly smaller than $\sum_jw_{0j}^2=|w_0|_U^2<1$, and remains strictly positive for finite $\tau$ because each factor is strictly positive. Hence $w(\tau)\in B_U$ for all $\tau$, and Lemma 3.1 gives $u(\tau)=\Phi_U(w(\tau))\in H^3_+$ with $u^2=1$ and $u\cdot U\ge1$. Differentiating $x'(\tau)=u(\tau)$ and using $u^2=1$, the proper time along $x$ is $\int_0^\tau\sqrt{u(s)^2}\,ds=\tau$.

*(ii)* Constant rest mass $m$ gives $p^2=m^2u^2=m^2$. The quoted Lemma 1.1(2) gives $y_j'(\tau)=-a_j\tau^{\alpha-1}/\Gamma(\alpha)+O(\tau^{2\alpha-1})$ and $y_j'\in L^1(0,T)$; therefore $w'\in L^1_{\mathrm{loc}}$ and (3.13) follows by the chain rule on the smooth map $\Phi_U$ over the compact ball $|w|\le|w_0|<1$. Since $u\in AC_{\mathrm{loc}}$ and $u^2=1$, differentiating gives $2u\cdot u'=0$ a.e., hence $f\cdot u=0$ a.e. The impulse bound follows from
$$
\int_0^T|w'|_U\,d\tau\le\sum_j|w_{0j}|\int_0^T|y_j'|\,d\tau
=\sum_j|w_{0j}|\bigl(1-y_j(T)\bigr)\le\sum_j|w_{0j}|,
$$
where $y_j$ is decreasing from $1$ to $0$, and from the boundedness of $D\Phi_U$ on the closed ball $\{|w|_U\le|w_0|_U\}$.

*(iii)* Formula (3.14) is Lemma 3.1. Put $R(\tau):=|w(\tau)|_U^2=\sum_jw_{0j}^2y_j(\tau)^2$. By Lemma 1.1, for $w_0\neq0$ we have $y_j>0$ and $y_j'<0$, so
$$
R'(\tau)=2\sum_j w_{0j}^2y_j(\tau)y_j'(\tau)<0\qquad(\tau>0),
\qquad R(0)=|w_0|_U^2<1,\quad R(\infty)=0.
$$
Thus $L_1=R$ is strictly decreasing to $0$. Since $E=m(1-R)^{-1/2}$ and $R\mapsto(1-R)^{-1/2}$ is strictly increasing on $[0,1)$, $L_2=E-m$ is also strictly decreasing to $0$. Differentiating,
$$
E'(\tau)=\frac{m}{2}(1-R(\tau))^{-3/2}R'(\tau)\le0,
$$
which is (3.16) and equals $d(p\cdot U)/d\tau=f\cdot U$ because $U$ is constant. Strictness for $\tau>0$ follows from $R'<0$.

*(iv)* Lemma 1.1(3) gives $y_j(\tau)=\tau^{-\alpha}/(a_j\Gamma(1-\alpha))+O(\tau^{-2\alpha})$. Expanding the square and summing gives
$$
R(\tau)=\frac{\tau^{-2\alpha}}{\Gamma(1-\alpha)^2}
\sum_j\frac{w_{0j}^2}{a_j^2}+O(\tau^{-3\alpha})
=\frac{C_A}{\Gamma(1-\alpha)^2}\tau^{-2\alpha}+O(\tau^{-3\alpha}),
$$
hence $|w|_U=\sqrt{C_A}\Gamma(1-\alpha)^{-1}\tau^{-\alpha}+O(\tau^{-2\alpha})$. In the medium rest frame $\mathbf v$ is the Euclidean velocity vector and $|\mathbf v|=|w|_U$; the rapidity satisfies $\tanh\rho=|\mathbf v|$ and $\rho=\operatorname{artanh}|\mathbf v|=|\mathbf v|+O(|\mathbf v|^3)$, giving (3.19). For the energy,
$$
(1-R)^{-1/2}=1+\frac12R+O(R^2)\qquad(R\downarrow0),
$$
which gives the first formula in (3.20); $\sinh\rho=|\mathbf v|/\sqrt{1-|\mathbf v|^2}$ gives the second. Since $y_j(\tau)>0$ for every finite $\tau$, $R(\tau)>0$ and $u(\tau)\ne U$ at finite $\tau$ when $w_0\neq0$, so there is no finite stopping time. Formula (3.21) is $E(0)=m/\sqrt{1-R(0)}=m u_0\cdot U$ and $E(\infty)=m$; the final four-momentum is $p(\infty)=mU$ because $w(\tau)\to0$ and $\Phi_U(0)=U$.

*(v)* In the rest frame $U=(1,\mathbf 0)$, any $w\in U^\perp$ has the form $w=(0,\mathbf v)$ with $\mathbf v\in\mathbb R^3$, $|\mathbf v|=|w|_U<1$. Then $\Phi_U(w)=(1,\mathbf v)/\sqrt{1-|\mathbf v|^2}=\gamma(1,\mathbf v)$, so $\mathbf v$ is the velocity relative to the medium. Equation (3.22) is just (3.7) in this basis. Since $0<E_\alpha(-a_j\tau^\alpha)<1$ for $\tau>0$, every component $\mathbf v_j$ decays to $0$. For (3.23), $N_\star$ is an eigenvector of $A$ with eigenvalue $\lambda_\parallel$ and the orthogonal plane is the eigenspace with eigenvalue $\lambda_\perp$ (dimension $2$). Hence (3.24) follows from (3.9). Then (3.25) is immediate from the definitions of the angle; (3.26) follows from Lemma 1.1(3):
$$
\frac{E_\alpha(-\lambda_\perp\tau^\alpha)}{E_\alpha(-\lambda_\parallel\tau^\alpha)}
\longrightarrow\frac{\lambda_\parallel}{\lambda_\perp}\qquad(\tau\to\infty).
$$
The initial expansion follows from Lemma 1.1(2). The covariance statements follow from the tensor definitions and the scalar nature of proper time and the Caputo derivative along $\tau$. $\square$

**Corollary 3.3 (isotropic law).** Taking $A=\lambda I$ on $U^\perp$ ($\lambda>0$) gives in the medium rest frame the especially simple law
$$
{}^{C}D_{0+}^{\alpha}\mathbf v=-\lambda\mathbf v,
\qquad
\mathbf v(\tau)=E_\alpha(-\lambda\tau^\alpha)\mathbf v(0),
\tag{3.27}
$$
with
$$
E(\tau)=\frac{m}{\sqrt{1-|\mathbf v_0|^2E_\alpha(-\lambda\tau^\alpha)^2}},
\qquad
E(\tau)-m=\frac{m|\mathbf v_0|^2}{2\lambda^2\Gamma(1-\alpha)^2}
\tau^{-2\alpha}+O(\tau^{-3\alpha}),
\tag{3.28}
$$
and total release $m(\gamma_0-1)$ where $\gamma_0=(1-|\mathbf v_0|^2)^{-1/2}$. This already gives a full vector law on $H^3_+$ with exact mass-shell preservation, strict energy passivity, and Lyapunov functions $|\mathbf v|^2$ and $E-m$.

**Remark 3.4 (initial-data compatibility).** By Lemma 3.1, admissible initial data for (3.7)–(3.8) are exactly the points $u_0\in H^3_+$; equivalently $w_0\in B_U$, i.e. $|w_0|_U<1$. No additional constraint on $w_0$ is needed. For $0<\alpha<1$, only one initial vector $w_0$ is required. If $w_0\neq0$, the acceleration diverges as $\tau^{\alpha-1}$ at the initial time as in the archived radial model, but $u$ is continuous, $u^2=1$ for all $\tau$, and $f\in L^1_{\mathrm{loc}}$ with finite total impulse. If finite initial acceleration is demanded, then (3.13) forces $Aw_0=0$, hence $w_0=0$ and the solution is the equilibrium $u\equiv U$. This is the exact compatibility statement for the present law.

**Remark 3.5 (relation to the archived radial law).** The archived radial model (`.ultramath/smy3daw2a/m8/report.md` eqs. (3.1)–(3.4)) differentiates the scalar rapidity $\rho$ and fixes a spatial direction $N$. It is not re-proved or modified here. The present law instead differentiates the three-vector relative velocity in the global velocity-ball chart; it covers all directions and allows anisotropic damping of transverse components. For axisymmetric $A$ and initial data on the axis ($\mathbf v_\perp(0)=0$), our law is a different nonlinear scalar law in rapidity, not the archived linear rapidity equation; both preserve $u^2=1$ and have the same energy release $m(\cosh\rho_0-1)$ and algebraic tails, but their short-time and angular behavior differ.

---

## 4. Sharpness, endpoints, and relation to the open point

1. **What is settled.** The open point asks for a full vector law on the unit mass hyperboloid $H^3$ that damps rapidity and angular deviations, preserves $u^2=1$, and admits a Lyapunov/passivity proof. Theorem 3.2 provides such a law explicitly in (3.8) (equivalently (3.7)) for every $0<\alpha<1$, with exact global existence, mass-shell preservation, strict passivity, Lyapunov functions, explicit asymptotic constants, and angular damping in the anisotropic case. The isotropic corollary (3.27) is the simplest member. Theorem 2.3 shows that if one insists on an autonomous *ambient* componentwise Caputo vector field on $H^3_+$ with a smooth tangent force, no nonconstant law exists for $0<\alpha<1$; hence the nonlinear chart/constrained formulation is not an artefact but necessary for that class.

2. **Order endpoints.** At $\alpha=1$, the obstruction constant $R(1)-1=0$; the limit $R'(1)=-1$ shows $R(\alpha)-1=1-\alpha+O((1-\alpha)^2)$ as $\alpha\uparrow1$, so the obstruction vanishes linearly at the classical endpoint. The constructed law (3.8) remains valid at $\alpha=1$ with $E_1(-a\tau)=e^{-a\tau}$: $w(\tau)=e^{-A\tau}w_0$, $u(\tau)^2=1$, $E$ strictly decreasing, $f\cdot U\le0$. Thus $\alpha=1$ lies on the classical side of the obstruction and the construction is continuous up to it. As $\alpha\downarrow0$, $R(\alpha)\to2$; no claim is made for $\alpha=0$. Orders $1<\alpha<2$ are outside the present theorem: the scalar kernel changes sign, the condition $0<E_\alpha(-a\tau^\alpha)$ can fail, and the ball invariance argument (3.10) does not hold.

3. **Angular behavior: what is and is not claimed.** For the anisotropic law (3.23), every transverse component $\mathbf v_\perp$ decays to $0$ for every initial datum, and when $v_\parallel(0)\neq0$ the acute angle to the medium axis has the exact large-time reduction factor $\lambda_\parallel/\lambda_\perp<1$ if $\lambda_\perp>\lambda_\parallel$. If the initial velocity is exactly perpendicular to the axis ($v_\parallel(0)=0$), the diagonal anisotropic law leaves $v_\parallel\equiv0$; the speed still decays to zero but the direction does not turn toward the axis. No claim is made that a prescribed axis is reached exactly, nor that the angle is monotone for all intermediate times. For the isotropic law, all three velocity components decay with the same factor; rotational symmetry forces the direction in the medium frame to be constant in this diagonal construction.

4. **Relation to archived works.** The archived Part II radial law, its \(0<\alpha<1\) proof, and its \(1<\alpha<2\) follow-ups are used only as context and for the quoted scalar Mittag–Leffler lemma. The archived `smy587bzq/m8` report explicitly states that angular dynamics on the mass hyperboloid is not treated; the open point is quoted in `sources.md` together with the exact archive paths. No literature-priority claim is made.

---

## 5. Deterministic verification

The file `verify.py` (Python 3 with `sympy` and `mpmath`, no randomness) verifies, at high precision and deterministically:

- the algebraic identities for the velocity-ball map $\Phi_U,\Psi_U$, including $u^2=1$, $u\cdot U=(1-|w|_U^2)^{-1/2}$ and $\Psi_U(\Phi_U(w))=w$;
- the second-order coefficient identity (2.12), symbolically and numerically for an explicit smooth tangent field $F(u)=U-(u\cdot U)u$ on $H^3_+$;
- the inequality $R(\alpha)>1$ on a grid in $(0,1)$, the endpoint values $R(0^+)=2$, $R(1)=1$, and the sign of $(\log R)'$;
- the quoted scalar Mittag–Leffler positivity/monotonicity and asymptotic identities on a deterministic grid, using the positive Stieltjes integral representation and cross-checking with the power series where the series is well-conditioned;
- for the constructed anisotropic law: $|w(\tau)|_U<1$, $u^2=1$, $E$ strictly decreasing and $E>1$ (the sign of (3.16)), the scalar large-time component asymptotics underlying (3.17)–(3.20), and the angular ratio formula (3.25)–(3.26).

Running `python3 verify.py > verify_output.txt` reproduces the saved output; the file ends with the line `ALL CHECKS PASSED`. The numerical checks are corroborative; the proofs in Sections 2–3 are analytic and do not depend on them.

---

## 6. Scope, limitations, and what is not claimed

- We prove a sharp obstruction for *autonomous ambient componentwise* Caputo equations on $H^3_+$ with smooth tangent fields (Theorem 2.3), and we construct a global vector law in the velocity-ball chart (Theorem 3.2). We do not classify all possible constrained fractional laws, nor claim uniqueness of the construction or of the chart.
- The law (3.7)–(3.8) assumes a fixed inertial medium four-velocity $U$; in the anisotropic case it assumes a fixed medium axis $N_\star$. We do not treat a time-dependent or accelerating medium $U(\tau)$, Fermi–Walker transport, curved spacetime, recoiling/closed reservoirs, radiation reaction, or a microscopic kinetic/thermodynamic derivation. The passivity statement is the energy inequality $f\cdot U\le0$ relative to fixed $U$; no entropy production theorem or closed-system second law is claimed.
- The angular statement is limited: transverse components decay to zero and the acute angle to $N_\star$ has the stated asymptotic factor when $v_\parallel(0)\neq0$; exact alignment to a prescribed ray from all initial data, monotonicity of the angle, and turning from the exactly perpendicular initial direction are not claimed.
- We do not treat orders $1<\alpha<2$, $\alpha\ge2$, the Riemann–Liouville derivative, fractional initial jets, impact laws or rest-crossing on $H^3_+$, or higher-dimensional massive wave/Klein–Gordon operators. The theorem is stated for $d=3$ spatial dimensions; the same algebra works in any $d\ge1$ with $H^d_+$, but no separate $d$-dimensional optimization is claimed.
- The initial acceleration of the constructed law is singular when $w_0\ne0$ (though $f\in L^1_{\mathrm{loc}}$ and the impulse is finite); if finite initial acceleration is required, only the equilibrium remains. No claim of finite initial acceleration is made.
- No literature-priority claim is made; the classical ingredients (Caputo calculus, Mittag–Leffler functions, Volterra uniqueness, digamma monotonicity, symmetric diagonalization) are tools, not new results. No open conjecture is proved or disproved.
- The numerical verification is corroborative only; all assertions rely on the analytic proofs.

---

## 7. Files

- `report.md` (this file): complete statement and proofs.
- `sources.md`: exact archive paths/formulas quoted, separated from new material.
- `verify.py`: deterministic verification script.
- `verify_output.txt`: saved deterministic output, ending with `ALL CHECKS PASSED`.
