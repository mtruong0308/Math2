# A Fujita-type blow-up threshold for the causal time-fractional semilinear wave equation of order $1<\gamma<2$

**Member:** m6, swarm `smy5akore`  
**Direction:** d7 — existence/nonexistence and blow-up for time-fractional semilinear relativistic wave equations (Part VIII open point 4).

## 0. Summary

The archived volume left open the nonlinear theory of time-fractional wave equations: Part VIII, section "What remains open", item 4 asks about "nonlinear time-fractional wave equations (semilinear, blow-up, shocks)". The archived follow-up `smy587bzq/m4` settled the principal-symbol Lorentz-invariance no-go for semilinear first-order nonlinearities (Theorem 2.1 there) and explicitly stated that it did **not** treat "existence, blow-up, shocks, global regularity, or initial-value well-posedness", so that "the open problem's semilinear blow-up and shock questions remain separate" (`results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m4/report.md`, §4.2). The present report settles the blow-up question in the causal Caputo setting for the wave range $1<\gamma<2$ by an exact test-function/Pohozaev identity with explicit constants.

**Theorem 1 (blow-up threshold).** Let $d\ge 1$, $1<\gamma<2$, $c>0$, $p>1$, and set
$$
p_*(\gamma,d):=\frac{\gamma d+2}{\gamma d+2-2\gamma}
=1+\frac{2\gamma}{\gamma d+2-2\gamma}>1
\tag{0.1}
$$
(the denominator is strictly positive for $1<\gamma<2$, $d\ge1$). Suppose $u:[0,\infty)\times\mathbb R^d\to\mathbb R$ is a classical nonnegative solution of the Caputo initial-value problem
$$
{}^C D_{0+}^{\gamma}u(t,x)-c^2\Delta u(t,x)=u(t,x)^p,\qquad t>0,\ x\in\mathbb R^d,
\tag{0.2}
$$
in the class described in (H1)–(H4) of §1 below, with initial data
$u_0:=u(0,\cdot)\in C_b(\mathbb R^d)$, $u_1:=\partial_tu(0,\cdot)\in C_b(\mathbb R^d)$, $u_0\ge0$, $u_1\ge0$, $(u_0,u_1)\not\equiv(0,0)$. If
$$
1<p<p_*(\gamma,d),
\tag{0.3}
$$
then such a global solution does not exist. Equivalently, every solution of (0.2) in this class with nonzero nonnegative data has a finite maximal existence time: it cannot be continued as a classical nonnegative solution for all $t\ge0$. (No claim is made about the size or rate of the solution as the maximal time is approached; see §7.)

The proof gives the quantitative a priori bound
$$
\int_0^T\!\!\int_{\mathbb R^d} u(t,x)^p\,\varphi_{T,R}(t,x)\,dx\,dt
\ \le\ \mathcal C_*\,T^{\,1+\frac{\gamma d}{2}-\gamma p'},\qquad
R=c\,T^{\gamma/2},\quad p'=\frac{p}{p-1},
\tag{0.4}
$$
with the explicit test function $\varphi_{T,R}$ of (3.2) and the explicit constant $\mathcal C_*$ of (4.4), for every $T>0$. For $1<p<p_*$ the exponent $1+\gamma d/2-\gamma p'$ is negative, and letting $T\to\infty$ in (0.4) contradicts the strict positivity of $\int_0^\infty\!\!\int u^p$ for any nontrivial nonnegative solution.

**Scope of the claim.** Theorem 1 concerns nonnegative classical solutions of the pure power equation (0.2) on flat $\mathbb R^d$, with nonnegative initial data, in the fractional wave range $1<\gamma<2$. It gives blow-up for $p<p_*(\gamma,d)$ and says nothing for $p\ge p_*(\gamma,d)$; the endpoint $p=p_*(\gamma,d)$ is not decided. No optimality of $p_*$, no sharpness among all blow-up mechanisms, no existence result, and no literature-priority claim is made. Details are in §§6–7.

---

## 1. Setting, definitions and hypotheses

### 1.1 Fractional integrals and the Caputo derivative of order $1<\gamma<2$

For $\beta>0$ and an interval with endpoint $0$ or $T$, define the left and right Riemann–Liouville integrals
$$
I_{0+}^{\beta}f(t)=\frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds,
\qquad
I_{T-}^{\beta}f(t)=\frac{1}{\Gamma(\beta)}\int_t^T (s-t)^{\beta-1}f(s)\,ds.
\tag{1.1}
$$
For $1<\gamma<2$ and $f$ twice differentiable in $t$ with the relevant integrals absolutely convergent, the left Caputo derivative is
$$
{}^C D_{0+}^{\gamma}f(t):=I_{0+}^{2-\gamma}\,\partial_t^2 f(t)
=\frac{1}{\Gamma(2-\gamma)}\int_0^t (t-s)^{1-\gamma}\,\partial_s^2 f(s)\,ds,
\qquad 1<\gamma<2.
\tag{1.2}
$$
This is the standard $1<\gamma<2$ Caputo branch recorded in the archived volume (Part III, eq. (0.2), `results/relativistic_mechanics_findings.tex`); the same formula is used for each fixed $x$ in (0.2). For a test function $\varphi$ on $[0,T]$ we write the associated right-sided operator
$$
D_{T-}^{\gamma}\varphi(t):=\frac{\partial^2}{\partial t^2}\,I_{T-}^{2-\gamma}\varphi(t)
\qquad\text{(right Riemann–Liouville derivative, archived Part III eq. (0.4)).}
\tag{1.3}
$$
When $\varphi(T,\cdot)=\partial_t\varphi(T,\cdot)=0$ and $\varphi$ is $C^2$ in $t$, differentiation under the integral gives the equivalent representation used below,
$$
D_{T-}^{\gamma}\varphi(t)=I_{T-}^{2-\gamma}\partial_t^2\varphi(t)
=\frac{1}{\Gamma(2-\gamma)}\int_t^T (s-t)^{1-\gamma}\,\partial_s^2\varphi(s)\,ds ,
\tag{1.4}
$$
which is the right-sided Caputo derivative; see Lemma 2.1 and its proof.

### 1.2 Function class

Throughout, a **classical nonnegative solution on $[0,\infty)$** of (0.2) means a function $u:[0,\infty)\times\mathbb R^d\to\mathbb R$ satisfying:

- **(H1)** $u\ge 0$ on $[0,\infty)\times\mathbb R^d$, and
  $u\in C([0,\infty)\times\mathbb R^d)\cap C^1([0,\infty)\times\mathbb R^d)\cap C^2((0,\infty)\times\mathbb R^d)$;
  moreover, for every $T>0$ and $R>0$, $\partial_t^2u\in L^1((0,T)\times B_R)$ and $\partial_t^2u$ is locally integrable with the weight $(t-s)^{1-\gamma}$ in (1.2), so that the integral in (1.2) is absolutely convergent for $t>0$ and defines a continuous function of $t>0$.
- **(H2)** $u_0:=u(0,\cdot)\in C_b(\mathbb R^d)$ and $u_1:=\partial_tu(0,\cdot)\in C_b(\mathbb R^d)$, with $u_0\ge0$, $u_1\ge0$ and $(u_0,u_1)\not\equiv(0,0)$.
- **(H3)** For every $t>0$ and $x\in\mathbb R^d$,
  $$
  {}^C D_{0+}^{\gamma}u(t,x)-c^2\Delta u(t,x)=u(t,x)^p .
  $$
- **(H4)** $p>1$, $c>0$, $d\ge1$, $1<\gamma<2$; here $u(t,x)^p$ denotes the real $p$-th power of the nonnegative value $u(t,x)$.

Only $u$ restricted to $[0,\infty)\times\mathbb R^d$ is used; $(u_0,u_1)\not\equiv(0,0)$ is the standing non-triviality assumption. Since $u\ge0$ and continuous, (H2) implies $u\not\equiv0$ on $(0,\infty)\times\mathbb R^d$.

### 1.3 Relation to the archived formulations

The archived linear theory (Part VIII, Theorems 4.1, 4.3) uses the translation-invariant Fourier multiplier $D_t^\gamma$ on $\mathbb R^{1,d}$ with symbol $(-ik_0)^\gamma$ and proves, in particular, the exact space–time similarity $u_\lambda(t,x)=u(\lambda^2t,\lambda^\gamma x)$ of Theorem 4.3. The causal initial-value problem $(0<\gamma<1)$ was treated in Part VIII, Theorem 4.4, via the Caputo derivative ${}^C D_{0+}^\gamma u=c^2\Delta u$ with $u(0,\cdot)=u_0$. The survey (`results/fractional_calculus_survey.tex`, §"Fractional partial differential equations and Sobolev regularity") states that for $1<\alpha<2$ the equation "is a diffusion-wave equation and requires both $u(0)$ and $u'(0)$" and that "global existence and blow-up require problem-specific estimates". Equation (0.2) is the natural nonlinear $1<\gamma<2$ Caputo initial-value problem of that setting. The choice of scaling $R=cT^{\gamma/2}$ in (0.4) is the archived similarity scaling $|x|\sim t^{\gamma/2}$ of Part VIII, Theorem 4.3.

---

## 2. The Caputo/right-Riemann–Liouville pairing identity

**Lemma 2.1 (pairing identity with boundary terms).** Let $1<\gamma<2$, $T>0$, and let $\varphi\in C^2([0,T]\times\mathbb R^d)$ satisfy: $\varphi(t,\cdot)$ has compact support in $x$ for each $t$; $\varphi(T,x)=\partial_t\varphi(T,x)=0$ for all $x$; and $\varphi$ is bounded together with its first and second derivatives on $[0,T]\times\mathbb R^d$. Let $u$ satisfy (H1) and assume (1.2) is absolutely convergent. Then for every $x$, with integration over $t\in[0,T]$,
$$
\int_0^T {}^C D_{0+}^{\gamma}u(t,x)\,\varphi(t,x)\,dt
=
\int_0^T u(t,x)\,D_{T-}^{\gamma}\varphi(t,x)\,dt
+u(0,x)\,g_t'(0,x)-u_1(0,x)\,g_t(0,x),
\tag{2.1}
$$
where $g(t,x):=I_{T-}^{2-\gamma}\varphi(\cdot,x)(t)$ and $g_t:=\partial_t g$. Equivalently, in terms of the spatial coefficient,
$$
g(0,x)=\frac{T^{2-\gamma}}{\Gamma(2-\gamma)}\int_0^1 r^{1-\gamma}\varphi(Tr,x)\,dr,
\qquad
g_t(0,x)=\frac{T^{2-\gamma}}{\Gamma(2-\gamma)}\int_0^1 r^{1-\gamma}\partial_t\varphi(Tr,x)\,dr .
\tag{2.2}
$$

*Proof.* Fix $x$ and write $f(s):=u(s,x)$, $\varphi(s):=\varphi(s,x)$, $g(s):=g(s,x)$.
By definition (1.2) and the assumed absolute integrability,
$$
\int_0^T {}^CD_{0+}^\gamma f(t)\,\varphi(t)\,dt
=\frac{1}{\Gamma(2-\gamma)}\int_0^T\!\!\int_0^t (t-s)^{1-\gamma} f''(s)\,\varphi(t)\,ds\,dt .
$$
Fubini's theorem (all integrands are in $L^1$ on the compact triangle by (H1) and the boundedness of $\varphi$) gives
$$
\int_0^T {}^CD_{0+}^\gamma f(t)\,\varphi(t)\,dt
=\int_0^T f''(s)\,g(s)\,ds,
\qquad
g(s)=\frac{1}{\Gamma(2-\gamma)}\int_s^T (t-s)^{1-\gamma}\varphi(t)\,dt .
\tag{2.3}
$$
We claim $g\in C^2([0,T])$ with $g(T)=g'(T)=0$ and $g''(s)=I_{T-}^{2-\gamma}\varphi''(s)$. Indeed, substituting $t=s+r$,
$$
g(s)=\frac{1}{\Gamma(2-\gamma)}\int_0^{T-s} r^{1-\gamma}\varphi(s+r)\,dr .
$$
Since $1-\gamma\in(-1,0)$, the integral converges. Differentiating with respect to $s$ and using the boundary term at $r=T-s$ (which vanishes because $\varphi(T)=0$; the term is proportional to $(T-s)^{1-\gamma}\varphi(T)=0$),
$$
g'(s)=\frac{1}{\Gamma(2-\gamma)}\int_0^{T-s} r^{1-\gamma}\varphi'(s+r)\,dr .
\tag{2.4}
$$
Differentiating once more, the boundary term now contains $\varphi'(T)=0$, hence
$$
g''(s)=\frac{1}{\Gamma(2-\gamma)}\int_0^{T-s} r^{1-\gamma}\varphi''(s+r)\,dr
=I_{T-}^{2-\gamma}\varphi''(s)=D_{T-}^{\gamma}\varphi(s),
\tag{2.5}
$$
which proves (1.4). The formulas at $s=T$ give $g(T)=g'(T)=0$. Now integrate (2.3) by parts twice on $[0,T]$. The first integration gives
$$
\int_0^T f''g\,ds=[f'g]_0^T-\int_0^T f'g'\,ds=-f'(0)g(0)-\int_0^T f'g'\,ds,
$$
since $g(T)=0$. The second gives
$$
-\int_0^T f'g'\,ds=-[fg']_0^T+\int_0^T fg''\,ds
=-f(T)g'(T)+f(0)g'(0)+\int_0^T f g''\,ds .
$$
Using $g'(T)=0$, $f(0)=u(0,x)$ and $f'(0)=u_1(0,x)$ gives (2.1). Formula (2.2) follows from (2.4) at $s=0$ with the substitution $r=Tu$ (and $t=T$ at $s=0$). $\square$

**Remark 2.1 (sign of the boundary terms).** If $u(0,\cdot)\ge0$ and $u_1\ge0$ and if $\varphi(Tr,x)\ge0$ and $\partial_t\varphi(Tr,x)\le0$ for all $r\in(0,1)$ and all $x$, then (2.2) gives $g(0,x)\ge0$ and $g_t(0,x)\le0$, hence
$$
\int_{\mathbb R^d}u(0,x)\,g_t'(0,x)\,dx-\int_{\mathbb R^d}u_1(x)\,g(0,x)\,dx\ \le\ 0 .
\tag{2.6}
$$
This sign is the reason for choosing a decreasing time profile in §3.

---

## 3. Explicit test functions and exact adjoint constants

For an integer $m\ge3$ define scalar profiles
$$
\psi_m(s):=(1-s)^m\mathbf 1_{[0,1]}(s),
\qquad
\xi_m(y):=(1-|y|^2)^m\mathbf 1_{\{|y|\le1\}}(y),
\tag{3.1}
$$
and, for $T>0$, $R>0$,
$$
\varphi_{T,R}(t,x):=\psi_m(t/T)\,\xi_m(x/R),\qquad 0\le t\le T,\ x\in\mathbb R^d .
\tag{3.2}
$$
Then $0\le\varphi_{T,R}\le1$, $\varphi_{T,R}(t,\cdot)$ is smooth and compactly supported in $\{|x|\le R\}$, $\varphi_{T,R}\in C^2([0,T]\times\mathbb R^d)$, $\varphi_{T,R}(T,x)=\partial_t\varphi_{T,R}(T,x)=0$, and $\varphi_{T,R}(t,x)>0$ for $0\le t<T$, $|x|<R$. Let $\omega_{d-1}=2\pi^{d/2}/\Gamma(d/2)$ denote the area of the unit sphere $\mathbb S^{d-1}\subset\mathbb R^d$.

**Lemma 3.1 (adjoint derivative and boundary data).** Let $1<\gamma<2$ and $m\ge3$ integer. Then:
1. For $0\le t<T$ and $|x|<R$,
   $$
   D_{T-}^{\gamma}\varphi_{T,R}(t,x)
   =T^{-\gamma}\,C_m(\gamma)\,\Bigl(1-\frac tT\Bigr)^{m-\gamma}\,\xi_m(x/R),
   \qquad
   C_m(\gamma)=\frac{m(m-1)B(2-\gamma,m-1)}{\Gamma(2-\gamma)}>0 .
   \tag{3.3}
   $$
2. With $g(t,x)=I_{T-}^{2-\gamma}\varphi_{T,R}(\cdot,x)(t)$,
   $$
   g(0,x)=T^{2-\gamma}\frac{B(2-\gamma,m+1)}{\Gamma(2-\gamma)}\,\xi_m(x/R)\ >0,
   \tag{3.4}
   $$
   $$
   g_t(0,x)=-m\,T^{1-\gamma}\frac{B(2-\gamma,m)}{\Gamma(2-\gamma)}\,\xi_m(x/R)\ <0,
   \tag{3.5}
   $$
   where $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$ is the Beta function.

*Proof.* For (3.3), by (2.5) and the product structure,
$\partial_t^2\varphi_{T,R}(s,x)=T^{-2}\psi_m''(s/T)\xi_m(x/R)$ with $\psi_m''(r)=m(m-1)(1-r)^{m-2}$. Hence, using (1.4) and the substitution $r'=s/T$,
$$
D_{T-}^{\gamma}\varphi_{T,R}(t,x)
=\frac{T^{-2}}{\Gamma(2-\gamma)}\int_t^T (s-t)^{1-\gamma}\psi_m''(s/T)\,ds\ \xi_m(x/R).
$$
Write $s=t+(T-t)u$. Then $s-t=(T-t)u$ and $1-s/T=(1-t/T)(1-u)$ (since $s=t+(T-t)u$; check: $1-(t+(T-t)u)/T=(T-t)(1-u)/T=(1-t/T)(1-u)$). Therefore
$$
\int_t^T (s-t)^{1-\gamma}\psi_m''(s/T)\,ds
=m(m-1)\int_t^T (s-t)^{1-\gamma}(1-s/T)^{m-2}\,ds
$$
$$
=m(m-1)(T-t)^{1-\gamma}(1-t/T)^{m-2}\cdot (T-t)\int_0^1 u^{1-\gamma}(1-u)^{m-2}\,du
$$
$$
=m(m-1)\,T\,(1-t/T)^{1-\gamma+(m-2)+1}B(2-\gamma,m-1)
=m(m-1)\,T\,(1-t/T)^{m-\gamma}B(2-\gamma,m-1).
$$
Multiplying by $T^{-2}/\Gamma(2-\gamma)$ gives (3.3).

For (3.4), by (2.4) at $t=0$ with $\varphi_{T,R}(s,x)=\psi_m(s/T)\xi_m(x/R)$,
$$
g_t(0,x)=\frac{1}{\Gamma(2-\gamma)}\int_0^T s^{1-\gamma}\frac{1}{T}\psi_m'(s/T)\,ds\,\xi_m(x/R)
=\frac{T^{1-\gamma}}{\Gamma(2-\gamma)}\int_0^1 r^{1-\gamma}\psi_m'(r)\,dr\,\xi_m(x/R).
$$
Here $\psi_m'(r)=-m(1-r)^{m-1}$, so $\int_0^1r^{1-\gamma}\psi_m'(r)\,dr=-m B(2-\gamma,m)$. This yields (3.5). For $g(0,x)$, $g(0,x)=I_{T-}^{2-\gamma}\varphi_{T,R}(\cdot,x)(0)=T^{2-\gamma}\Gamma(2-\gamma)^{-1}\int_0^1r^{1-\gamma}\psi_m(r)\,dr\,\xi_m(x/R)$, and $\int_0^1r^{1-\gamma}(1-r)^m\,dr=B(2-\gamma,m+1)$. All Beta integrals converge because $2-\gamma>0$ and $m-1,m>0$. $\square$

---

## 4. The weighted test-function bound

Recall $p'=p/(p-1)$ and define
$$
K(T,R):=\int_0^T\!\!\int_{\mathbb R^d}
\bigl(|D_{T-}^{\gamma}\varphi_{T,R}|+c^2|\Delta\varphi_{T,R}|\bigr)^{p'}
\,\varphi_{T,R}^{-1/(p-1)}\,dx\,dt .
\tag{4.1}
$$
This quantity is finite for integer $m>2p'-1$ and $1<\gamma<2$ (see below), and all powers of $\varphi_{T,R}$ are understood on its support $\{0\le t<T,\ |x|<R\}$.

**Lemma 4.1 (explicit weighted bound).** Let $1<\gamma<2$, $d\ge1$, $p>1$, $c>0$, and let $m\ge3$ be an integer with
$$
m>2p'-1 .
\tag{4.2}
$$
Then $K(T,R)<\infty$ for every $T,R>0$, it is independent of $T,R$ up to the stated factors, and with $R=cT^{\gamma/2}$ one has
$$
K\bigl(T,cT^{\gamma/2}\bigr)\ \le\ \mathcal C_*(\gamma,d,p,c,m)\;
T^{\,1+\frac{\gamma d}{2}-\gamma p'},
\tag{4.3}
$$
where
$$
\mathcal C_* :=2^{p'-1}c^d\frac{\omega_{d-1}}{2}
\left[
\frac{C_m(\gamma)^{p'}}{m-\gamma p'+1}\,B\!\Big(\frac d2,m+1\Big)
+\frac{\bigl(4m(d+m-1)\bigr)^{p'}}{m+1}\,
B\!\Big(\frac d2,m-2p'+1\Big)
\right]>0,
\tag{4.4}
$$
with $C_m(\gamma)$ from (3.3). Every Beta function in (4.4) has positive arguments by (4.2) and $m\ge3$; in particular $m-2p'+1>0$.

*Proof.* Write $D:=D_{T-}^{\gamma}\varphi_{T,R}$, so by (3.3)
$$
|D|=T^{-\gamma}C_m(\gamma)\Bigl(1-\frac tT\Bigr)^{m-\gamma}\xi_m(x/R),
\tag{4.5}
$$
and $\Delta\varphi_{T,R}(t,x)=R^{-2}\psi_m(t/T)(\Delta\xi_m)(x/R)$. Use $(a+b)^{p'}\le 2^{p'-1}(a^{p'}+b^{p'})$:
$$
K(T,R)\le 2^{p'-1}\bigl(K_1(T,R)+c^{2p'}K_2(T,R)\bigr),
\tag{4.6}
$$
where
$$
K_1:=\int_0^T\!\!\int_{\mathbb R^d}|D|^{p'}\varphi_{T,R}^{-1/(p-1)}\,dx\,dt,
\qquad
K_2:=\int_0^T\!\!\int_{\mathbb R^d}|\Delta\varphi_{T,R}|^{p'}\varphi_{T,R}^{-1/(p-1)}\,dx\,dt.
$$
Both integrals separate in $t$ and $x$. For $K_1$, using (4.5), the change of variables $t=Ts$, $x=Ry$, and
$$
(m-\gamma)p'-\frac{m}{p-1}=m\Big(p'-\frac{1}{p-1}\Big)-\gamma p'=m-\gamma p'
\quad\Bigl(\text{since }p'-\frac1{p-1}=1\Bigr),
\tag{4.7}
$$
we obtain
$$
K_1
=T^{-\gamma p'}R^d C_m(\gamma)^{p'}
\left(\int_0^1(1-s)^{m-\gamma p'}\,ds\right)
\left(\int_{\mathbb R^d}\xi_m(y)^{p'}\xi_m(y)^{-1/(p-1)}\,dy\right).
$$
The first integral equals $1/(m-\gamma p'+1)$ (finite since $m>2p'-1>\gamma p'-1$ because $\gamma<2$). Since $p'-1/(p-1)=1$, $\xi_m^{p'-1/(p-1)}=\xi_m$, and using polar coordinates,
$$
\int_{\mathbb R^d}\xi_m(y)\,dy
=\omega_{d-1}\int_0^1(1-r^2)^m\,r^{d-1}\,dr
=\frac{\omega_{d-1}}{2}\,B\!\Big(\frac d2,m+1\Big).
\tag{4.8}
$$
This gives the first term of (4.4).

For $K_2$, write $\Delta\varphi_{T,R}=R^{-2}\psi_m(t/T)(\Delta\xi_m)(x/R)$. Then
$$
K_2=R^{-2p'}T\,R^d
\left(\int_0^1\psi_m(s)^{p'}\psi_m(s)^{-1/(p-1)}\,ds\right)
\left(\int_{\mathbb R^d}|\Delta\xi_m(y)|^{p'}\xi_m(y)^{-1/(p-1)}\,dy\right).
$$
Again $p'-1/(p-1)=1$ and
$\int_0^1\psi_m(s)\,ds=1/(m+1)$. For the spatial factor, with $r=|y|$,
$$
(\Delta\xi_m)(y)=\xi_m''(r)+\frac{d-1}{r}\xi_m'(r)
=(1-r^2)^{m-2}\bigl[-2md+2m(d+2m-2)r^2\bigr],
\tag{4.9}
$$
so for $0\le r\le1$,
$$
|\Delta\xi_m(y)|\le 4m(d+m-1)\,(1-r^2)^{m-2}.
\tag{4.10}
$$
Since $\xi_m(y)^{-1/(p-1)}=(1-r^2)^{-m/(p-1)}$, the spatial integral is at most
$$
\bigl[4m(d+m-1)\bigr]^{p'}\,\omega_{d-1}\int_0^1(1-r^2)^{(m-2)p'-\frac{m}{p-1}}r^{d-1}\,dr
=\bigl[4m(d+m-1)\bigr]^{p'}\frac{\omega_{d-1}}{2}B\!\Big(\frac d2,m-2p'+1\Big),
\tag{4.11}
$$
where we used $(m-2)p'-m/(p-1)=m-2p'$ and the substitution $u=r^2$. The Beta function is finite exactly when $m-2p'+1>0$, i.e. (4.2). Thus $K_2$ is finite and is bounded by the second term of (4.4) times $R^{-2p'}TR^d$. Finally, with $R=cT^{\gamma/2}$,
$$
T^{-\gamma p'}R^d=T^{\gamma d/2-\gamma p'}c^d,
\qquad
R^{-2p'}TR^d=c^{d-2p'}T^{1+\gamma d/2-\gamma p'}.
$$
Combining with the factor $c^{2p'}$ in (4.6) gives $c^{d}$ in both terms and (4.3)–(4.4). $\square$

**Remark 4.1 (why the exponent is exact for the method).** The two terms in (4.4) balance precisely because $R=cT^{\gamma/2}$ makes the time-derivative and the spatial-derivative contributions have the same $T$-power $T^{1+\gamma d/2-\gamma p'}$. This is the same similarity scaling as archived Theorem 4.3. The exponent vanishes exactly when
$$
1+\frac{\gamma d}{2}-\gamma p'=0
\iff p'=\frac1\gamma+\frac d2
\iff p=\frac{\frac1\gamma+\frac d2}{\frac1\gamma+\frac d2-1}
=\frac{\gamma d+2}{\gamma d+2-2\gamma}=p_*(\gamma,d).
\tag{4.12}
$$
Since $p\mapsto p'$ is strictly decreasing on $(1,\infty)$ and $p'(\infty)=1<\frac1\gamma+\frac d2$, the inequality $1+\gamma d/2-\gamma p'<0$ is equivalent to $1<p<p_*(\gamma,d)$.

---

## 5. Proof of Theorem 1

Assume (H1)–(H4) and that $u$ is a global classical nonnegative solution on $[0,\infty)\times\mathbb R^d$. Fix $T>0$, $R>0$, and let $\varphi=\varphi_{T,R}$ be the test function (3.2) with $m\ge3$ an integer satisfying $m>2p'-1$; such $m$ exists since $p'>1$. Multiply (0.2) by $\varphi$ and integrate over $(0,T)\times\mathbb R^d$:
$$
\int_0^T\!\!\int_{\mathbb R^d}u^p\varphi\,dx\,dt
=\int_0^T\!\!\int_{\mathbb R^d}{}^C D_{0+}^\gamma u\,\varphi\,dx\,dt
-c^2\int_0^T\!\!\int_{\mathbb R^d}\Delta u\,\varphi\,dx\,dt .
\tag{5.1}
$$
Both terms are finite: the first is $\int\!\!\int u_{tt}g$ by Lemma 2.1 (finite by (H1) and boundedness of $g$), and the second is finite by the $x$-integration by parts below. Apply Lemma 2.1 for each $x$ and integrate in $x$. For the spatial term, integrate by parts in $x$ on a ball containing the support of $\varphi(t,\cdot)$; since $\varphi$ and $\nabla_x\varphi$ vanish near the boundary of that ball, no spatial boundary term appears, and
$$
-c^2\int_0^T\!\!\int_{\mathbb R^d}\Delta u\,\varphi\,dx\,dt
=-c^2\int_0^T\!\!\int_{\mathbb R^d}u\,\Delta\varphi\,dx\,dt .
\tag{5.2}
$$
Combining (2.1), (3.3) and (5.2),
$$
\int_0^T\!\!\int_{\mathbb R^d}u^p\varphi\,dx\,dt
=\int_0^T\!\!\int_{\mathbb R^d}u\,\bigl(D_{T-}^{\gamma}\varphi-c^2\Delta\varphi\bigr)\,dx\,dt
+B(T,R),
\tag{5.3}
$$
where
$$
B(T,R):=\int_{\mathbb R^d}u_0(x)\,g_t(0,x)\,dx-\int_{\mathbb R^d}u_1(x)\,g(0,x)\,dx .
$$
By Lemma 3.1 and $u_0,u_1\ge0$, $g_t(0,\cdot)\le0$ and $g(0,\cdot)\ge0$, so
$$
B(T,R)\le0 .
\tag{5.4}
$$
Also, by (H1), $\varphi$ is bounded with compact support in $x$, $u$ is continuous on $[0,T]\times\mathbb R^d$ hence bounded on $[0,T]\times\operatorname{supp}_x\varphi$, and $D_{T-}^\gamma\varphi$, $\Delta\varphi$ are bounded; therefore the right side of (5.3) is finite, so
$$
\int_0^T\!\!\int u^p\varphi<\infty .
$$
Dropping the nonpositive term (5.4) and applying the triangle inequality in (5.3),
$$
\int_0^T\!\!\int u^p\varphi
\ \le\ \int_0^T\!\!\int u\,\bigl|D_{T-}^{\gamma}\varphi-c^2\Delta\varphi\bigr|
\ \le\ \int_0^T\!\!\int u\,\bigl(|D_{T-}^{\gamma}\varphi|+c^2|\Delta\varphi|\bigr).
\tag{5.5}
$$
Let $X:=\bigl(\int_0^T\!\!\int u^p\varphi\bigr)^{1/p}\in[0,\infty)$. By Hölder's inequality with exponents $p$ and $p'$,
$$
\int_0^T\!\!\int u\,\bigl(|D_{T-}^{\gamma}\varphi|+c^2|\Delta\varphi|\bigr)
=\int_0^T\!\!\int \bigl(u\,\varphi^{1/p}\bigr)\Bigl[\bigl(|D_{T-}^{\gamma}\varphi|+c^2|\Delta\varphi|\bigr)\varphi^{-1/p}\Bigr]
$$
$$
\le\ X\,\left(\int_0^T\!\!\int\bigl(|D_{T-}^{\gamma}\varphi|+c^2|\Delta\varphi|\bigr)^{p'}\varphi^{-p'/p}\right)^{1/p'}
=X\,K(T,R)^{1/p'},
\tag{5.6}
$$
since $p'/p=1/(p-1)$. From (5.5)–(5.6), $X^p\le X\,K^{1/p'}$. If $X=0$ then $\int u^p\varphi=0$; otherwise $X^{p-1}\le K^{1/p'}$, hence
$$
X^p\le \bigl(K^{1/p'}\bigr)^{\frac{p}{p-1}}=K^{\frac{p}{p'(p-1)}}=K,
\tag{5.7}
$$
because $p'(p-1)=p$. Thus in all cases
$$
\int_0^T\!\!\int_{\mathbb R^d}u^p\varphi_{T,R}\,dx\,dt\ \le\ K(T,R).
\tag{5.8}
$$
Now choose $R=R(T):=cT^{\gamma/2}$ and use Lemma 4.1:
$$
\int_0^T\!\!\int_{\mathbb R^d}u^p\,\varphi_{T,cT^{\gamma/2}}\,dx\,dt
\ \le\ \mathcal C_*\,T^{\,1+\frac{\gamma d}{2}-\gamma p'},\qquad \forall\,T>0 .
\tag{5.9}
$$
Assume $1<p<p_*(\gamma,d)$. By (4.12), the exponent $\theta:=\gamma p'-1-\gamma d/2$ is strictly positive, so the right side of (5.9) tends to $0$ as $T\to\infty$.

On the other hand, for fixed $(t,x)\in[0,\infty)\times\mathbb R^d$, as $T\to\infty$,
$$
\varphi_{T,cT^{\gamma/2}}(t,x)=\psi_m\!\Big(\frac tT\Big)\,
\xi_m\!\Big(\frac{x}{cT^{\gamma/2}}\Big)\longrightarrow \psi_m(0)\xi_m(0)=1 .
\tag{5.10}
$$
Moreover $\psi_m$ is nonincreasing on $[0,1]$ and $\xi_m$ is nondecreasing in $T$ for fixed $x$ (since $\xi_m$ is radially nonincreasing and $|x|/(cT^{\gamma/2})\downarrow0$), so $\varphi_{T,cT^{\gamma/2}}(t,x)$ increases monotonically to $1$ as $T\to\infty$. Since $u^p\ge0$ is measurable, the monotone convergence theorem gives
$$
\int_0^\infty\!\!\int_{\mathbb R^d}u^p\,dx\,dt
=\lim_{T\to\infty}\int_0^T\!\!\int_{\mathbb R^d}u^p\,\varphi_{T,cT^{\gamma/2}}\,dx\,dt
\le \lim_{T\to\infty}\mathcal C_*\,T^{-\theta}=0 .
\tag{5.11}
$$
Hence $\int_0^\infty\!\!\int u^p=0$, so $u(t,x)=0$ for a.e. $(t,x)$; since $u\ge0$ is continuous on $[0,\infty)\times\mathbb R^d$, $u\equiv0$. By continuity up to $t=0$ this forces $u_0=u(0,\cdot)\equiv0$; by $C^1$ regularity up to $t=0$ it forces $u_1=\partial_tu(0,\cdot)\equiv0$, contradicting $(u_0,u_1)\not\equiv(0,0)$. Therefore no global classical nonnegative solution exists. $\square$

**Corollary 5.1 (finite-time breakdown / no global continuation).** Under the hypotheses of Theorem 1 with $1<p<p_*(\gamma,d)$, any classical nonnegative solution with nonzero nonnegative data has a finite maximal existence time $T_{\max}<\infty$; that is, it cannot be continued as a classical nonnegative solution for all $t\ge0$. No assertion about an $L^\infty$ blow-up rate as $t\uparrow T_{\max}$ is made.

*Proof.* If it could be continued for all $t\ge0$, it would be a global solution, contradicting Theorem 1. $\square$

---

## 6. The threshold, endpoints, and limiting checks

### 6.1 The exponent

The threshold is
$$
p_*(\gamma,d)=\frac{\gamma d+2}{\gamma d+2-2\gamma}
=1+\frac{2\gamma}{\gamma d+2-2\gamma},\qquad 1<\gamma<2,\ d\ge1.
\tag{6.1}
$$
Its denominator equals $\gamma(d-2)+2$, which is $>0$ for $\gamma\in(1,2)$ and $d\ge1$ (for $d=1$ it is $2-\gamma>0$; for $d\ge2$ it is $\ge2$), so $p_*>1$. Its monotonicity is immediate: $\partial_\gamma p_*>0$ and $\partial_d p_*<0$; the threshold grows with the fractional order and decreases with the space dimension. Some exact values are
$$
p_*(3/2,1)=7,\quad p_*(3/2,2)=\frac52,\quad p_*(3/2,3)=\frac{13}{7},\quad
p_*(3/2,4)=\frac85,\quad p_*(6/5,2)=\frac{11}{5},\quad p_*(9/5,3)=\frac{37}{19}.
\tag{6.2}
$$
In the limit $\gamma\downarrow1$,
$$
p_*(1,d)=\frac{d+2}{d}=1+\frac2d ,
\tag{6.3}
$$
and as $\gamma\uparrow2$,
$$
p_*(\gamma,d)\longrightarrow \frac{d+1}{d-1}=1+\frac2{d-1}\quad(d\ge2),
\qquad
p_*(\gamma,1)=\frac{\gamma+2}{2-\gamma}\longrightarrow+\infty\quad(d=1).
\tag{6.4}
$$
We record (6.3)–(6.4) purely as algebraic consistency checks of formula (6.1) (and as the formal endpoints of the $(\gamma,d)$-formula); no statement about any integer-order or literature model is claimed from them.

### 6.2 Why $p=p_*$ and $p>p_*$ are not decided here

At $p=p_*$, the exponent $1+\gamma d/2-\gamma p'$ is exactly $0$, so (5.9) only yields the uniform bound $\int u^p\varphi_{T,cT^{\gamma/2}}\le \mathcal C_*$, and no contradiction follows. For $p>p_*$ the bound grows like a positive power of $T$ and is again inconclusive. Thus:

- Theorem 1 gives nonexistence for $1<p<p_*(\gamma,d)$ and nothing for $p\ge p_*(\gamma,d)$.
- We do not claim that $p_*(\gamma,d)$ is the optimal (critical) exponent, nor that global solutions exist for $p\ge p_*(\gamma,d)$. The exponent is sharp only in the limited sense that $\theta=0$ exactly at $p=p_*$ for this scaling ansatz; see Remark 4.1.

### 6.3 Consistency of the scaling

The scaling $R=cT^{\gamma/2}$ used in (5.9) is the exact space–time similarity of the linear multiplier equation in archived Part VIII, Theorem 4.3: $u_\lambda(t,x)=u(\lambda^2t,\lambda^\gamma x)$ with $|x|\sim t^{\gamma/2}$. The two terms of $K$ (time adjoint and Laplacian) scale with the same power $T^{1+\gamma d/2-\gamma p'}$ precisely because this similarity scaling is used. No additional tuning of $R$ versus $T$ is possible inside this test-function family: the method's exponent condition is a single equation for $p'$, whose unique solution is $1/\gamma+d/2$, i.e. $p=p_*(\gamma,d)$.

---

## 7. Scope, limitations, and what is not claimed

**Proved here.**
- Lemma 2.1: the exact pairing identity (2.1) for the $1<\gamma<2$ Caputo derivative with the right Riemann–Liouville adjoint and explicit boundary terms.
- Lemma 3.1: exact adjoint formula and boundary data for the polynomial test functions $\varphi_{T,R}$.
- Lemma 4.1: the explicit weighted bound (4.3)–(4.4).
- Theorem 1: nonexistence of global classical nonnegative solutions of (0.2) for $1<p<p_*(\gamma,d)$ with nonzero nonnegative data.
- Corollary 5.1: finite-time blow-up in the same class.

**Not claimed / limitations.**
- No existence, local well-posedness, uniqueness, regularity, or continuation theory is proved. In particular, we do not prove that global solutions exist for $p\ge p_*(\gamma,d)$, or that any solution exists at all for a given data set.
- No statement at the endpoint $p=p_*(\gamma,d)$, and no optimality/sharpness of the exponent among all possible methods or nonlinearities. The exponent is only the exact root of the scaling condition of this test-function method.
- Only nonnegative solutions and nonnegative initial data of the pure power equation (0.2) on flat $\mathbb R^d$ without boundaries, damping, forcing, masses, gradients or nonlocal spatial operators.
- No sign-changing solutions, no weak/distributional solutions below the classical regularity (H1)–(H2), no shocks, no compactly supported or finite-propagation questions.
- No operator-level or Lorentz-covariance statement is made. The nonlinear principal-symbol no-go is archived material (`smy587bzq/m4`); the present report does not re-prove it.
- No claim about the fractional range $0<\gamma\le1$ or $\gamma>2$; no claim about the translation-invariant Weyl–Marchaud multiplier equation $D_t^\gamma u=c^2\Delta u+N(u)$ of Part VIII on $\mathbb R^{1,d}$ without an initial-value formulation.
- No literature-priority claim; no proof or disproof of any open conjecture is claimed. The archived open item is a broad research direction, and this report settles one explicit, narrowly stated blow-up statement inside it.

---

## 8. Verification

The deterministic script `verify.py` (Python, `sympy`, `mpmath`; no randomness) checks the algebra, the constants, and the key analytic identity; its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. Numerical checks are corroborative only; every inequality used in the proof is proved in §§2–5. Specifically, the script verifies:

1. The symbolic solution of $1+\gamma d/2-\gamma p'=0$ giving $p_*(\gamma,d)$, its simplification, positivity, monotonicity, and the limits (6.3)–(6.4).
2. Beta-integral identities and the exact formulas (3.3)–(3.5) against high-precision quadrature for several $(\gamma,m)$.
3. The pairing identity (2.1) on the explicit polynomial solution $u(t,x)=(1+t)^2$ (for which ${}^C D_{0+}^{\gamma}u=2t^{2-\gamma}/\Gamma(3-\gamma)$), to high precision, with the exact boundary values (3.4)–(3.5).
4. The explicit constant $\mathcal C_*$ in (4.4), positivity and finiteness of all Beta factors, and the exact scaling law $K(T,cT^{\gamma/2})/\mathcal C_*=T^{1+\gamma d/2-\gamma p'}$ for several $T$, $\gamma$, $d$, $p$.
5. The sign conditions of Lemma 3.1 and the Hölder step (5.6)–(5.8) on explicit test functions for several parameter choices.

---

*End of report.*
