# m7 report: Dry Coulomb friction in Caputo/Sonine fractional inclusions — finite-time arrest and a sharp Sonine-kernel obstruction

**Swarm:** `smy3a7b4s` (direction `d1`).  
**Scope.** Scalar fractional differential inclusions with set-valued dry Coulomb friction, in the Caputo and general first-order Sonine formulations. We prove exact finite-time stopping results, establish an order gap, and construct an explicit Sonine-kernel counterexample. The report builds on, and does not reprove, the project's accepted Sonine fundamental theorems and kernel-family results.

---

## 0. Main results

Let
\[
\operatorname{Sgn}(x)=
\begin{cases}
\{1\},&x>0,\\
\{-1\},&x<0,\\
[-1,1],&x=0,
\end{cases}
\]
and consider a unit mass with velocity \(v\) under dry friction of magnitude \(\mu>0\), with no restoring or viscous force:
\[
{}^C D^\alpha v(t)+\mu\,\xi(t)=0,\qquad
\xi(t)\in\operatorname{Sgn}(v(t)),\qquad v(0)=v_0>0. \tag{1}
\]
Here \({}^C D^\alpha\) is the Caputo derivative of order \(\alpha\in(0,1]\), and in the Sonine generalization it is replaced by \({}^CD_k\) for a first-order Sonine pair \((\kappa,k)\).

The results proved below are:

1. **Nonnegative Sonine kernels (Theorem 2.1).** If \(\kappa,k\ge0\) and \((\kappa*k)(t)=1\), then the trajectory and its first-zero time \(T\) are unique up to the first zero (uniqueness of continuations after arrest is not asserted). The first zero occurs in finite time exactly when either \(\int_0^\infty\kappa=\infty\), or \(\int_0^\infty\kappa<\infty\) and \(v_0/\mu<\int_0^\infty\kappa\). If \(v_0/\mu\ge\int_0^\infty\kappa\), no finite first zero occurs (for equality \(v(t)\downarrow0\) only asymptotically). A permanent-rest continuation exists in the finite-arrest case, with the static-friction selection
   \[
   \xi_*(t)=\bigl(k*(\kappa\,\mathbf 1_{(0,T)})\bigr)(t)\in[0,1],\qquad t>T.
   \]
2. **Exact power kernel (Corollary 2.2).** For \(\alpha\in(0,1)\), \(\kappa=h_\alpha\), \(k=h_{1-\alpha}\),
   \[
   v(t)=
   \begin{cases}
   v_0-\mu\,\dfrac{t^\alpha}{\Gamma(\alpha+1)},&0\le t\le T,\\[1ex]
   0,&t\ge T,
   \end{cases}
   \qquad
   T=\left(\frac{v_0\Gamma(\alpha+1)}{\mu}\right)^{1/\alpha}, \tag{2}
   \]
   and the required post-arrest static friction is
   \[
   \xi(t)=I_{T/t}(\alpha,1-\alpha)\in(0,1),\qquad t>T, \tag{3}
   \]
   where \(I_x(a,b)\) is the regularized incomplete beta function. In particular, \({}^C D^\alpha v(t)=-\mu\,\xi(t)\ne0\) after arrest despite \(v\equiv0\) on \((T,\infty)\).
3. **Sharp order gap (Theorem 3.1).** For Caputo order \(\alpha\in(1,2]\), with \(v(0)=v_0>0\), \(v'(0)=0\), the solution cannot become permanently zero at its first zero: any bounded forcing belongs to \(C^1\) through the first zero while its left derivative there is strictly negative. At \(\alpha=1\), by contrast, the classical solution is \(v(t)=\max(v_0-\mu t,0)\).
4. **Counterexample to kernel positivity alone (Theorem 4.1).** There is a Sonine pair with \(\kappa\ge0\) but signed \(k\) for which permanent arrest fails. Explicitly, with
   \[
   \kappa_b(t)=h_{1/2}(t)+b\,h_{3/2}(t),\qquad
   k_b(t)=t^{-1/2}E_{1,1/2}(-bt),\qquad b=100,
   \]
   and \(v_0=K_b(1)\), \(\mu=1\), \(T=1\), the formal post-arrest static-friction value satisfies
   \[
   \theta_1(1.001)=-2.788\ldots<-1,
   \]
   rigorously verified by the analytic bound \(\theta_1(1.001)\le 1-28\sqrt{10}/(9\pi)<-1\). Hence no solution can remain at rest from \(T=1\) through \(t=1.001\).

All proofs are complete below. Items that remain open are listed in §6.

---

## 1. Definitions, integral formulation, and two lemmas

Write
\[
h_\alpha(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)}\quad(t>0,\ \alpha>0),
\qquad I^\alpha f:=h_\alpha*f,
\]
where \((f*g)(t)=\int_0^t f(t-s)g(s)\,ds\). For \(0<\alpha<1\) and \(v\in AC_{\rm loc}[0,\infty)\),
\[
{}^CD_{0+}^\alpha v(t)=I^{1-\alpha}v'(t)
=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}v'(s)\,ds .
\]
For \(\alpha\in(1,2]\), \({}^CD_{0+}^\alpha v=I^{2-\alpha}v''\) when \(v'\) is absolutely continuous, and in integral formulations with bounded right-hand sides one uses \(v=v(0)+v'(0)t+I^\alpha g\).

A **first-order Sonine pair** is a pair \(\kappa,k\in C_{-1,0}(0,\infty)\) such that
\[
(\kappa*k)(t)=1\qquad(t>0). \tag{4}
\]
We use the accepted project conventions
\[
I_\kappa f=\kappa*f,\qquad D_k f=(k*f)',\qquad
{}^CD_k f=D_k(f-f(0)).
\]
For \(v\in AC_{\rm loc}\) with \(v(0)=v_0\), since \(v-v_0\) vanishes at \(0\),
\[
{}^CD_kv=(k*(v-v_0))'=k*v' \tag{5}
\]
as distributions, hence as locally integrable functions when the convolution is one. When \(\kappa=k\) are the power pair we write \({}^CD_k={}^CD^\alpha\).

### 1.1 Integral formulation

**Lemma 1.1 (Caputo inclusion to Volterra inclusion).**  
Let \(0<\alpha<1\), \(v_0\in\mathbb R\), \(\mu>0\), and let \(v\in AC_{\rm loc}[0,\infty)\) satisfy
\[
{}^CD_{0+}^\alpha v(t)+\mu\xi(t)=0\quad\text{a.e.},\qquad
\xi(t)\in\operatorname{Sgn}(v(t))\quad\text{a.e.},\qquad v(0)=v_0, \tag{6}
\]
where \(\xi\) is measurable and \(|\xi|\le1\). Then
\[
v(t)=v_0-\mu\,(I^\alpha\xi)(t)\qquad(t\ge0). \tag{7}
\]
Conversely, let \(\xi\in L^\infty_{\rm loc}[0,\infty)\), define
\[
u(t):=v_0-\mu\,(I^\alpha\xi)(t),
\]
and **assume** that \(u\in AC_{\rm loc}[0,\infty)\) and that \(\xi\in\operatorname{Sgn}(u)\) a.e. Then \(u\) satisfies (6) a.e. (Absolute continuity is an explicit hypothesis here, not a consequence of boundedness of \(\xi\): for \(0<\alpha<1\) the operator \(I^\alpha\) maps \(L^\infty\) into Hölder functions but need not map all of \(L^\infty\) into \(AC_{\rm loc}\).)

**Proof.** Apply \(I^\alpha\) to (6). Since \(h_\alpha*h_{1-\alpha}=h_1\) and \(v\in AC\),
\[
I^\alpha{}^CD^\alpha v=h_\alpha*h_{1-\alpha}*v'=h_1*v'=v-v(0)=v-v_0.
\]
Thus \(v-v_0=-\mu I^\alpha\xi\), proving (7). Conversely, let \(u(t)=v_0-\mu(I^\alpha\xi)(t)\) be as in the converse statement. Distributionally,
\[
u'=D(h_\alpha*(-\mu\xi))=h_{\alpha-1}*(-\mu\xi),
\]
where \(h_{\alpha-1}\) is the distributional derivative of \(h_\alpha\). Because \(u\in AC_{\rm loc}\), this distributional derivative is its a.e. classical derivative, and
\[
{}^CD^\alpha u=h_{1-\alpha}*u' =-\mu\,h_{1-\alpha}*h_{\alpha-1}*\xi=-\mu\xi,
\]
using \(h_{1-\alpha}*h_{\alpha-1}=h_0=\delta_0\). Together with \(\xi\in\operatorname{Sgn}(u)\) a.e., this is (6). \(\square\)

The analogous Sonine statement is the following.

**Lemma 1.2 (Sonine integral solutions).**  
Let \((\kappa,k)\) satisfy (4), let \(\xi\in L^\infty_{\rm loc}\), and set
\[
v(t)=v_0-\mu\,(\kappa*\xi)(t). \tag{8}
\]
Then, in distributions,
\[
{}^CD_k v=-\mu\,\xi. \tag{9}
\]
Consequently, if \(\kappa,k\ge0\) or otherwise the convolution is continuous, then (8) solves the Sonine differential inclusion whenever \(\xi(t)\in\operatorname{Sgn}(v(t))\) a.e.

**Proof.** By definition and associativity,
\[
{}^CD_k v=(k*(v-v_0))'
=-\mu\,(k*\kappa*\xi)'
=-\mu\,(1*\xi)'=-\mu\,\xi,
\]
because \((k*\kappa)(t)=1\) for \(t>0\) and \(t\mapsto\int_0^t\xi(s)\,ds\) has derivative \(\xi\) a.e. \(\square\)

We call a pair \((v,\xi)\) satisfying (8) and \(\xi\in\operatorname{Sgn}(v)\) an **integral solution**. Lemma 1.1 shows that every classical AC Caputo solution is an integral solution.

### 1.2 A Volterra uniqueness tool

**Lemma 1.3 (local convolution uniqueness).**  
Let \(\kappa\in L^1_{\rm loc}[0,\infty)\) with \(\inf\operatorname{supp}\kappa=0\). Suppose \(L>0\) and \(h\in L^1(0,L)\), extended by zero outside \((0,L)\). If
\[
(\kappa*h)(t)=0\quad\text{for a.e. }t\in(0,L), \tag{10}
\]
then \(h=0\) a.e. on \((0,L)\).

**Proof.** Let \(\kappa_L=\kappa\mathbf 1_{(0,L)}\), \(h_L=h\mathbf 1_{(0,L)}\). Both are \(L^1(\mathbb R)\) functions with support in \([0,L]\), and \(\kappa_L*h_L\) vanishes a.e. on \((0,L)\) by (10). If \(h_L\ne0\), the support theorem of Titchmarsh for \(L^1(\mathbb R)\) gives
\[
\inf\operatorname{supp}(\kappa_L*h_L)
=\inf\operatorname{supp}\kappa_L+\inf\operatorname{supp}h_L.
\]
Here \(\inf\operatorname{supp}\kappa_L=0\), while \(\inf\operatorname{supp}h_L=:a\in[0,L)\). Therefore the left side equals \(a<L\), contradicting the vanishing of \(\kappa_L*h_L\) on \((0,L)\), which forces its support to lie in \([L,2L]\). Hence \(h_L=0\). \(\square\)

---

## 2. Nonnegative Sonine kernels: exact finite-time arrest

For \(t>0\), put
\[
K(t):=\int_0^t\kappa(s)\,ds .
\]
If \(\kappa\ge0\), \(K\) is continuous and nondecreasing.

### Theorem 2.1 (Finite-time arrest for nonnegative Sonine pairs)

Let \((\kappa,k)\) be a first-order Sonine pair with
\[
\kappa(t)\ge0,\qquad k(t)\ge0\qquad\text{a.e. on }(0,\infty),
\]
continuous on \((0,\infty)\). Fix \(\mu>0\), \(v_0>0\), and \(A=v_0/\mu\). Consider integral solutions of
\[
v=v_0-\mu\,\kappa*\xi,\qquad \xi\in\operatorname{Sgn}(v). \tag{11}
\]
Then:

- **(a) No finite arrest if \(K(t)<A\) for every finite \(t\).**  
  The pair
  \[
  \xi\equiv1,\qquad v(t)=v_0-\mu K(t)>0
  \]
  is an integral solution, and every integral solution coincides with it on \([0,\infty)\). If \(K(\infty)=A\), then \(v(t)\downarrow0\) as \(t\to\infty\) but \(v(t)>0\) for every finite \(t\).

- **(b) Finite arrest if \(K(T)=A\) for some finite \(T\).**  
  Let \(T_*\) be the smallest such \(T\). Set
  \[
  \theta_T(t):=\bigl(k*(\kappa\,\mathbf 1_{(0,T)})\bigr)(t)
  =\int_0^{\min(t,T)}k(t-s)\kappa(s)\,ds \tag{12}
  \]
  and
  \[
  v_*(t)=
  \begin{cases}
  \mu\bigl(K(T)-K(t)\bigr),&0\le t<T,\\
  0,&t\ge T,
  \end{cases}
  \qquad
  \xi_*(t)=\theta_T(t). \tag{13}
  \]
  Then \((v_*,\xi_*)\) is an integral solution, with \(v_*(t)>0\) for \(0\le t<T\) (at least wherever \(\kappa>0\) on \((t,T)\)) and \(v_*(t)=0\) for \(t\ge T\). Every integral solution agrees with \(v_*\) on \([0,T]\) and has \(\xi=1\) a.e. on \((0,T)\).

**Proof.** For (12), Tonelli's theorem gives \(0\le\theta_T(t)\le(k*\kappa)(t)=1\). If \(t<T\), the truncated integral is the full convolution, so \(\theta_T(t)=1\). Also,
\[
\kappa*\theta_T=\kappa*k*(\kappa\,\mathbf 1_{(0,T)})
=1*(\kappa\,\mathbf 1_{(0,T)})(t)
=\int_0^{\min(t,T)}\kappa(s)\,ds=K(\min(t,T)). \tag{14}
\]
Therefore
\[
v_0-\mu\,\kappa*\theta_T(t)
=v_0-\mu K(T)\quad(t=T,\ t\ge T),
\]
and \(v_0-\mu K(t)\) for \(t<T\); this is exactly \(v_*\). Since \(\xi_*(t)=\theta_T(t)\ge0\) and \(\le1\), we have \(\xi_*\in[-1,1]=\operatorname{Sgn}(0)\) when \(v_*=0\), while \(\xi_*=1\in\operatorname{Sgn}(v_*>0)\) before \(T\). By Lemma 1.2, \((v_*,\xi_*)\) is an integral solution.

Now let \((v,\xi)\) be any integral solution. Since \(\kappa\in L^1_{\rm loc}\) and \(|\xi|\le1\), \(v=\kappa*\xi+v_0\) is continuous on \([0,\infty)\), with \(v(0)=v_0>0\). Define
\[
\tau:=\inf\{t>0:v(t)\le0\}.
\]
On \((0,\tau)\), \(v(t)>0\), hence \(\xi=1\) a.e. there, and (11) gives
\[
v(t)=v_0-\mu K(t),\qquad 0<t<\tau. \tag{15}
\]
By continuity, (15) extends to \(t=\tau\).

In case (a), \(v_0-\mu K(\tau)>0\) for every finite \(\tau\), contradicting \(v(\tau)\le0\). Hence \(\tau=\infty\), and \(v=v_0-\mu K\) everywhere.

In case (b), if \(\tau<T\), then \(v_0-\mu K(\tau)>0\) because \(T\) is the first time \(K=A\), contradiction. If \(\tau>T\), then at \(t=T<\tau\) equation (15) gives \(v(T)=v_0-\mu K(T)=0\), contradicting \(v>0\) on \((0,\tau)\). Hence \(\tau=T\), and \(v=v_*\) on \([0,T]\). \(\square\)

**Remark 2.1 (the static friction after arrest is not zero).**  
Unlike the integer-order case, \(\theta_T(t)\) need not vanish for \(t>T\). Formula (12) is exactly the friction required by the nonlocal Caputo memory to keep \(v=0\). For nonnegative pairs it automatically lies in \([0,1]\), hence is admissible.

### Corollary 2.2 (Power kernel: explicit arrest and incomplete beta profile)

Take \(0<\alpha<1\), \(\kappa=h_\alpha\), \(k=h_{1-\alpha}\). Both are nonnegative and \(\kappa*k=1\). Then
\[
K(t)=\frac{t^\alpha}{\Gamma(\alpha+1)}\longrightarrow\infty,
\]
so finite arrest occurs for every \(v_0>0\) and \(\mu>0\), at
\[
T=\left(\frac{v_0\Gamma(\alpha+1)}{\mu}\right)^{1/\alpha}. \tag{16}
\]
The solution (2) follows from Theorem 2.1. It belongs to \(AC_{\rm loc}[0,\infty)\), with
\[
v_*'(t)=
\begin{cases}
-\mu\,\dfrac{t^{\alpha-1}}{\Gamma(\alpha)},&0<t<T,\\[1ex]
0,&t>T,
\end{cases}
\]
and the classical Caputo derivative satisfies
\[
{}^CD^\alpha v_*(t)=
\begin{cases}
-\mu,&0<t<T,\\
-\mu\,\theta_T(t),&t>T.
\end{cases} \tag{17}
\]
For \(t>T\), substituting \(u=s/t\) in (12) gives
\[
\theta_T(t)
=\frac{1}{\Gamma(\alpha)\Gamma(1-\alpha)}
\int_0^{T/t}u^{\alpha-1}(1-u)^{-\alpha}\,du
=I_{T/t}(\alpha,1-\alpha), \tag{18}
\]
so \(0<\theta_T(t)<1\). As \(t\to\infty\),
\[
\theta_T(t)\sim
\frac{T^\alpha}{\Gamma(\alpha+1)\Gamma(1-\alpha)}\,\frac1{t^\alpha},
\qquad
{}^CD^\alpha v_*(t)\sim
-\frac{\mu T^\alpha}{\Gamma(\alpha+1)\Gamma(1-\alpha)}\,t^{-\alpha}. \tag{19}
\]

**Proof.** Equation (18) is the regularized incomplete beta integral because \(B(\alpha,1-\alpha)=\Gamma(\alpha)\Gamma(1-\alpha)\). The asymptotics follow from \(I_r(\alpha,1-\alpha)\sim r^\alpha/[\alpha B(\alpha,1-\alpha)]\) as \(r\downarrow0\). For (17), use (5): \({}^CD^\alpha v_*=h_{1-\alpha}*v_*'=-\mu\,(h_{1-\alpha}*(h_\alpha\mathbf1_{(0,T)}))=-\mu\theta_T\). \(\square\)

**Corollary 2.3 (Limit \(\alpha=1\)).**  
For \(\alpha=1\), the classical Coulomb solution is
\[
v(t)=\max\{v_0-\mu t,0\},\qquad T=v_0/\mu,
\]
with \(\xi(t)=1\) on \((0,T)\) and \(\xi(t)=0\) for \(t>T\). This agrees with the pointwise limit \(\theta_T(t)\to0\) as \(\alpha\uparrow1\) for fixed \(0<T/t<1\) (indeed \(I_r(\alpha,1-\alpha)\to0\) as \(\alpha\uparrow1\)).

---

## 3. Order gap: permanent arrest fails for \(1<\alpha\le2\)

For integer order \(\alpha=1\), the velocity solution only needs to be continuous; its derivative jumps from \(-\mu\) to \(0\) at the stopping time. For \(\alpha>1\), bounded right-hand sides force \(C^1\) regularity, and this jump is impossible.

### Theorem 3.1 (No arrest at the first zero for Caputo order \(1<\alpha\le2\))

Let \(1<\alpha\le2\), \(\mu>0\), \(v_0>0\), and consider the Caputo inclusion
\[
{}^CD_{0+}^\alpha v(t)\in-\mu\operatorname{Sgn}(v(t)),\qquad
v(0)=v_0,\qquad v'(0)=0. \tag{20}
\]
At the level of integral solutions,
\[
v(t)=v_0-\mu\,(h_\alpha*\xi)(t),\qquad
\xi\in L^\infty,\quad \xi(t)\in\operatorname{Sgn}(v(t))\ \text{a.e.}, \tag{21}
\]
every solution is automatically \(C^1[0,\infty)\), its first zero is
\[
T_0=\left(\frac{v_0\Gamma(\alpha+1)}{\mu}\right)^{1/\alpha}>0,
\]
\(v>0\) on \((0,T_0)\), and
\[
v'(T_0)=-\frac{\mu\,T_0^{\alpha-1}}{\Gamma(\alpha)}<0. \tag{22}
\]
Consequently, no integral solution can satisfy \(v(t)=0\) for all \(t\ge T_0\), or even on an interval \([T_0,T_0+\varepsilon)\).

**Proof.** Since \(\alpha>1\), \(h_{\alpha-1}\in L^1_{\rm loc}\), and
\[
\frac{d}{dt}I^\alpha\xi=h_{\alpha-1}*\xi
\]
is continuous. Hence every solution of (21) is \(C^1\), with
\[
v'(t)=-\mu(h_{\alpha-1}*\xi)(t). \tag{23}
\]
Let \(\tau=\inf\{t>0:v(t)\le0\}\). On \((0,\tau)\), \(v>0\), so \(\xi=1\) a.e. and
\[
v(t)=v_0-\frac{\mu\,t^\alpha}{\Gamma(\alpha+1)}.
\]
Continuity at \(\tau\) forces \(\tau=T_0\), the unique positive root of the right-hand side. Then (23) and \(\xi=1\) a.e. on \((0,T_0)\) give
\[
v'(T_0)=-\mu\int_0^{T_0}\frac{(T_0-s)^{\alpha-2}}{\Gamma(\alpha-1)}\,ds
=-\frac{\mu\,T_0^{\alpha-1}}{\Gamma(\alpha)}<0.
\]
If \(v\equiv0\) on \([T_0,T_0+\varepsilon]\), then its right derivative at \(T_0\) is \(0\), contradicting continuity of \(v'\) and \(v'(T_0)<0\). \(\square\)

**Remark 3.1 (why a corner is allowed for \(\alpha<1\) but not for \(\alpha>1\)).**  
For \(\alpha<1\), the solution is only Hölder at the origin and the Caputo derivative is defined through \(v'\in L^1\), not requiring continuity of \(v'\). Thus the corner at \(T\) in (2) is admissible. For \(\alpha>1\), the integral operator \(h_\alpha*\) maps \(L^\infty\) into \(C^1\), so corners are forbidden. For \(\alpha\in(1,2)\), the formal truncated function \(v_*(t)=v_0-\mu t^\alpha/\Gamma(\alpha+1)\) on \(t\le T_0\), \(v_*=0\) after \(T_0\), would have a jump in \(v'\) and hence a delta contribution in \(v''\), producing an unbounded required friction \({}^CD^\alpha v\) as \(t\downarrow T_0\).

### 3.2 Contrast with fractional viscous damping

The free Caputo relaxation equation
\[
{}^CD_{0+}^\alpha v+\lambda v=0,\qquad v(0)=v_0>0,\quad 0<\alpha<1,\quad \lambda>0,
\]
has the solution \(v(t)=v_0E_\alpha(-\lambda t^\alpha)\). It is positive for every finite \(t>0\), completely monotone, and satisfies
\[
v(t)\sim \frac{v_0}{\lambda\Gamma(1-\alpha)}\,t^{-\alpha}\qquad(t\to\infty).
\]
Thus smooth fractional viscous damping produces an algebraic tail and never reaches zero in finite time, while dry set-valued Coulomb damping produces the exact finite-time arrest (2). This is a qualitative separation between viscous and dry friction that is not removed by fractional order.

---

## 4. Counterexample: nonnegative Sonine kernel but signed partner

Theorem 2.1 used two positivity assumptions, \(\kappa\ge0\) and \(k\ge0\). We now show that positivity of \(\kappa\) and the Sonine identity alone do not suffice.

### 4.1 The Sonine family

For \(b>0\), define
\[
\kappa_b(t)=h_{1/2}(t)+b\,h_{3/2}(t)
=\frac{1}{\sqrt{\pi t}}+\frac{2b\sqrt t}{\sqrt\pi}, \tag{24}
\]
\[
k_b(t)=t^{-1/2}E_{1,1/2}(-bt), \tag{25}
\]
where \(E_{1,\beta}(z)=\sum_{n=0}^\infty z^n/\Gamma(n+\beta)\) is the two-parameter Mittag-Leffler function. This is the \(n=1,\alpha=1/2\) member of the accepted family in `.ultramath/smy2y9i43/m1/report.md`, Proposition 4.1; we record the short verification.

Both functions are continuous on \((0,\infty)\) and locally integrable near \(0\). For \(\Re p>0\), the Laplace transform of \(\kappa_b\) is
\[
\widehat{\kappa_b}(p)=p^{-1/2}+b\,p^{-3/2}=p^{-3/2}(p+b).
\]
For \(\Re p>b\), termwise integration of the entire series for \(E_{1,1/2}\) gives
\[
\widehat{k_b}(p)
=\sum_{n=0}^\infty \frac{(-b)^n}{\Gamma(n+1/2)}
\int_0^\infty e^{-pt}t^{n-1/2}\,dt
=\sum_{n=0}^\infty \frac{(-b)^n}{p^{n+1/2}}
=\frac{p^{1/2}}{p+b}. \tag{26}
\]
Hence
\[
\widehat{\kappa_b}(p)\widehat{k_b}(p)=\frac1p,
\]
so by Laplace uniqueness for locally integrable exponential-order functions,
\[
(\kappa_b*k_b)(t)=1,\qquad t>0. \tag{27}
\]
Thus \((\kappa_b,k_b)\) is a Sonine pair. Notice that \(\kappa_b(t)>0\) for every \(t>0\). The partner \(k_b\) is not nonnegative: it is positive near \(0\), but \(E_{1,1/2}(-bt)\sim1/[bt\,\Gamma(-1/2)]<0\) as \(t\to\infty\); this sign change is also recorded in the accepted prior report.

### 4.2 Permanent arrest fails for explicit parameters

Let
\[
b=100,\qquad \mu=1,\qquad v_0:=K_b(1)=\int_0^1\kappa_b(s)\,ds,
\]
so that the unique first zero under \(\xi=1\) is \(T=1\). Put
\[
\theta_1(t)=\bigl(k_b*(\kappa_b\mathbf 1_{(0,1)})\bigr)(t)
=\int_0^1 k_b(t-s)\kappa_b(s)\,ds .
\]

### Theorem 4.1 (Failure of permanent arrest)

For the above Sonine pair and data, the formal static-friction profile satisfies
\[
\theta_1(1.001)\le 1-\frac{28\sqrt{10}}{9\pi}<-1. \tag{28}
\]
Consequently, no integral solution of
\[
v=v_0-\kappa_b*\xi,\qquad \xi\in\operatorname{Sgn}(v),\qquad v_0=K_b(1),
\]
can satisfy \(v(t)=0\) for all \(t\in[1,1.001]\); in particular, the solution cannot remain permanently arrested from its first zero \(T=1\).

**Proof.** By the Sonine identity (27), for any \(t>0\),
\[
1=\int_0^t k_b(t-s)\kappa_b(s)\,ds
=\theta_1(t)+J(t),
\]
where
\[
J(t):=\int_1^t k_b(t-s)\kappa_b(s)\,ds \qquad(t>1). \tag{29}
\]
Set \(t_0=1.001\), \(\delta=0.1\). Then \(t_0-1=\delta/b\), and for \(s\in[1,t_0]\),
\[
\kappa_b(s)=\frac1{\sqrt{\pi s}}+\frac{2b\sqrt s}{\sqrt\pi}
\ge \frac{2b}{\sqrt\pi}. \tag{30}
\]
For \(0\le r\le\delta/b=0.001\), we have \(0\le u:=br\le\delta=0.1\). For \(n\ge1\), \(n+\frac12\ge\frac32\), and \(\Gamma(x)\ge\Gamma(3/2)=\sqrt\pi/2\) on \([\frac32,\infty)\) (since \(\Gamma\) is increasing there). Therefore
\[
\begin{aligned}
\left|E_{1,1/2}(-u)-\frac1{\sqrt\pi}\right|
&\le \sum_{n=1}^\infty \frac{u^n}{\Gamma(n+1/2)}
\le \frac{2}{\sqrt\pi}\sum_{n=1}^\infty u^n\\
&=\frac{2}{\sqrt\pi}\frac{u}{1-u}
\le \frac{2}{9\sqrt\pi},
\end{aligned}
\]
because \(u\le0.1\). Hence
\[
E_{1,1/2}(-u)\ge \frac1{\sqrt\pi}-\frac{2}{9\sqrt\pi}
=\frac{7}{9\sqrt\pi}>0. \tag{31}
\]
Using (30) and (31),
\[
\begin{aligned}
J(t_0)
&=\int_0^{t_0-1} k_b(r)\kappa_b(t_0-r)\,dr\\
&\ge \frac{2b}{\sqrt\pi}\int_0^{\delta/b} r^{-1/2}E_{1,1/2}(-br)\,dr\\
&\ge \frac{2b}{\sqrt\pi}\cdot\frac{7}{9\sqrt\pi}
\int_0^{\delta/b}r^{-1/2}\,dr\\
&=\frac{2b}{\sqrt\pi}\cdot\frac{7}{9\sqrt\pi}\cdot 2\sqrt{\frac{\delta}{b}}
=\frac{28}{9\pi}\sqrt{b\delta}.
\end{aligned}
\]
With \(b=100\), \(\delta=0.1\),
\[
J(t_0)\ge\frac{28\sqrt{10}}{9\pi}
=3.131595\ldots>2.
\]
Therefore
\[
\theta_1(t_0)=1-J(t_0)\le 1-\frac{28\sqrt{10}}{9\pi}\approx-2.1316<-1. \tag{32}
\]

Now suppose an integral solution has \(v(t)=0\) for \(t\in[1,t_0]\). On \((0,1)\), \(v>0\), so \(\xi=1\) a.e.; thus \(\xi(t)=\theta_1(t)\) for \(t\in(0,1)\). On \([1,t_0]\), the equation \(v=K_b(1)-\kappa_b*\xi\) gives
\[
(\kappa_b*\xi)(t)=K_b(1)=(\kappa_b*\theta_1)(t),\qquad t\in[1,t_0],
\]
where the second equality follows from (14) with \(T=1\). Hence, with \(h:=\xi-\theta_1\) supported in \([1,t_0]\),
\[
(\kappa_b*h)(t)=0,\qquad t\in[1,t_0].
\]
After translating by \(1\) and applying Lemma 1.3, \(h=0\) a.e. on \((1,t_0)\), so \(\xi=\theta_1\) a.e. there. But \(\theta_1\) is continuous on \((1,\infty)\) and satisfies \(\theta_1(t_0)<-1\) by (32), hence \(\theta_1<-1\) on a neighbourhood of \(t_0\) of positive measure. This contradicts \(\xi\in[-1,1]\) a.e. \(\square\)

**Numerical check.** Direct high-precision quadrature gives
\[
\theta_1(1.001)=-2.78847630717\ldots,
\]
and \((\kappa_b*k_b)(t)=1\) to better than \(10^{-20}\) at the test points used; see `verify_fractional_coulomb.py` and `verify_output.txt`.

### 4.3 Interpretation

For \((\kappa_b,k_b)\), \(\kappa_b>0\) and the Sonine identity holds, but \(k_b\) changes sign. The static friction required to maintain rest after the first zero is
\[
\xi_*(t)=\theta_1(t).
\]
It starts at \(\theta_1(1)=1\) and initially decreases; the weighted memory of the positive pre-hit velocity can push \(\theta_1\) below \(-1\). Once \(\xi_*<-1\), the static cone \([-1,1]\) cannot supply the required value, so permanent arrest is impossible. Thus the sign condition \(k\ge0\) in Theorem 2.1 is not a technical artefact: it is exactly what guarantees \(0\le\theta_T\le1\).

This counterexample also separates two properties that are sometimes conflated: positivity of the integral kernel \(\kappa_b\), and positivity of the Sonine partner/impulse kernel \(k_b\). The accepted project results already show that \(\kappa_b\) with \(b>0\) yields sign-changing relaxation and fails complete monotonicity of the response; the present calculation shows that the same sign loss destroys permanent Coulomb sticking.

---

## 5. Further consequences and structural remarks

### 5.1 Static friction at rest is memory-dependent

For the power kernel and \(t>T\), (18) gives
\[
\xi_*(t)=I_{T/t}(\alpha,1-\alpha)>0,\qquad
{}^CD^\alpha v_*(t)=-\mu\,\xi_*(t)\ne0.
\]
Thus a function that is identically zero on \((T,\infty)\) need not have Caputo derivative zero there: the derivative still sees the history on \((0,T)\). The set-valued law \(\operatorname{Sgn}(0)=[-1,1]\) is essential. If one instead imposed the single-valued convention \(\operatorname{Sgn}(0)=\{0\}\), the arrested solution would fail immediately after \(T\). If one imposed \(\operatorname{Sgn}(0)=\{1\}\) for positive approach, it would still fail because \(\theta_T(t)<1\) for every \(t>T\).

### 5.2 Dependence on the function-space/solution concept

- For \(0<\alpha<1\), the solution of (2) is in \(AC\), not \(C^1\), at the stopping time. It is a legitimate classical Caputo solution a.e.
- For \(1<\alpha\le2\), bounded forcing implies \(C^1\); permanent arrest at the first zero cannot happen (Theorem 3.1).
- In the general Sonine theory, Lemma 1.2 gives a distribution/fundamental-theorem solution. Our constructed solutions have \(\xi\in L^\infty\), so \(I_\kappa\xi\) is continuous on \((0,\infty)\); for the power pair they are AC and hence classical a.e. For general kernels, whether the constructed solution is in a stronger Sobolev space depends on the kernel and is left to the accepted \(L^p\) theory.

### 5.3 Selection from the inclusion

The inclusion allows arbitrary measurable selections \(\xi\in[-1,1]\) at points where \(v=0\). Our results do **not** assert uniqueness of all possible continuations after the first zero. What Theorem 2.1 asserts is:

- uniqueness of the trajectory up to the first zero;
- existence of a permanent-rest continuation when \(\kappa,k\ge0\);
- impossibility of any permanent-rest continuation for the explicit signed pair of Theorem 4.1.

Whether chattering (Zeno) selections can produce nonunique continuations after a zero when \(\kappa,k\ge0\), or whether the permanent-rest continuation is unique among integral solutions in the power case, is not settled here.

### 5.4 External forcing and static threshold

If a constant force \(F\) is present,
\[
{}^CD_kv=F-\mu\,\xi,\qquad \xi\in\operatorname{Sgn}(v),
\]
the equilibrium rest pair \(v\equiv0\), \(\xi\equiv F/\mu\) exists whenever \(|F|\le\mu\). This follows directly from Lemma 1.2. Uniqueness of this rest solution among integral solutions, and the full stick-slip response when a time-dependent force crosses the threshold, are not proved here.

---

## 6. What remains open

1. **Uniqueness after first arrest.** For \(\kappa,k\ge0\), is the permanent-rest continuation of Theorem 2.1 the only integral solution after \(T\)? This is related to possible fractional Zeno/chattering selections around \(v=0\).
2. **Sharp kernel conditions for permanent arrest.** Is \(k\ge0\) (or \(\theta_T\ge-1\), i.e. \(J(t)\le2\) for all \(t>T\)) also necessary in any useful generality? For a given pair, permanent arrest is possible iff
   \[
   -1\le\theta_T(t)\le1\quad\text{for all }t>T,
   \]
   since Lemma 1.3 forces \(\xi=\theta_T\) along any rest interval. A full kernel classification of this criterion is open.
3. **General signed pairs and failure threshold.** For \(\kappa_b\) we showed failure for \(b=100,T=1\). What is the exact parameter threshold in \((b,T)\) at which \(\min_{t>T}\theta_T(t)=-1\)? More generally, for which Sonine pairs does first arrest fail immediately versus after a positive delay?
4. **Restoring and inertial forces.** The scalar free-particle equation was chosen to isolate dry friction and memory. Coupling Coulomb friction to a linear restoring force, a fractional Kelvin–Voigt element, or an inertial term \(x''\) leads to fractional differential inclusions where existence/uniqueness, continuation past failure of sticking, and energy decay are largely open in the Sonine-kernel setting.
5. **For \(1<\alpha<2\), global solution structure.** Theorem 3.1 only excludes sticking at the first zero. Existence and uniqueness of a global sign-changing trajectory through the zero, possible finite accumulations of zeros, and the large-time behavior remain open.
6. **Higher-dimensional Coulomb friction.** Replacing \(\mathbb R\) by \(\mathbb R^d\) and \(\{-\mu\,\operatorname{Sgn}(v)\}\) by \(-\mu\,\partial\|\cdot\|\) (isotropic dry friction) raises vector-valued Sonine inclusions with maximal-monotone subdifferentials. Whether the nonnegative-pair stopping theorem survives dimension \(d\ge2\) is open.

---

## 7. Verification files

- `verify_fractional_coulomb.py`: high-precision checks of the Sonine convolution for \((\kappa_b,k_b)\), the incomplete-beta identity (18), the signed-pair bound \(\theta_1(1.001)<-1\), and the analytic constant \(28\sqrt{10}/(9\pi)>2\).
- `verify_output.txt`: saved output of the script.
- `references.md`: separation of classical tools, accepted prior inputs, and results proved here.
