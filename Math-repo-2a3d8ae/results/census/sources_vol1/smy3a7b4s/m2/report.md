# Fractional convex-friction inclusions: integral positivity, well-posedness, exact extinction, and singular order limits

Member `m2` of swarm `smy3a7b4s` (direction `d7`).

## 0. Scope, model class, and solution concept

Let \(H=\mathbb R^d\) with the Euclidean inner product and norm, let \(T>0\), and let \(0<\alpha<1\). We study the fractional differential inclusion

\[
{}^C D_{0+}^{\alpha}u(t)+\partial\varphi(u(t))\ni f(t),\qquad 0<t\le T,\qquad u(0)=u_0,
\tag{0.1}
\]

where \(\varphi:H\to\mathbb R\) is a convex superpotential/dissipation function, \(\partial\varphi\) is its convex subdifferential, and \(f\) is a forcing. The principal example is isotropic dry Coulomb friction

\[
\varphi(u)=\mu\|u\|_2,\qquad \mu>0,
\tag{0.2}
\]

for which \(\partial\varphi(0)=\{ \xi:\|\xi\|_2\le\mu\}\) and \(\partial\varphi(u)=\mu u/\|u\|_2\) for \(u\ne0\) (the scalar Sign graph in dimension one). Thus (0.1) is a fractional variational inequality with a set-valued Coulomb graph. In the rate reading, \(u\) is a slip-rate vector, \(\xi\in\partial\varphi(u)=\mu\,\mathrm{Sign}(u)\) is dry Coulomb friction opposing the rate, and \({}^C D_{0+}^{\alpha}u\) is the parallel fractional (hereditary) stress; in the blocked-coordinate reading, \(u\) is a displacement constrained by a convex stop/sweeping potential. Both readings lead to the same variational inclusion (0.1). This is the operator/variational axis. The scalar Sonine-kernel selection/first-arrest classification is a separate direction; the present contribution is the vector/operator-level positive-definite integral framework, its well-posedness and order limits, with the power-kernel Coulomb profile used as a benchmark.

We use the natural (mild/Volterra) notion of solution. This agrees with the standard reduction of Caputo initial-value problems to Volterra integral equations recalled in the project survey and in the accepted Open Problem 7.2 analysis (see `results/fractional_calculus_survey.tex`, and `results/open_problem_7_2_findings.md`, §7, where the Caputo derivative with a Sonine kernel is equivalent to its integral equation on vanishing jets). Here the power kernel is the special Sonine kernel \(\kappa(t)=t^{\alpha-1}/\Gamma(\alpha)\).

### Definition 0.1 (mild solution)

For \(\alpha\in(0,1)\), define the Riemann--Liouville fractional integral
\[
(I_0^\alpha g)(t):=\frac1{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}g(s)\,ds ,
\qquad t\in[0,T],
\]
for \(g\in L^1(0,T;H)\). A function \(u\in C([0,T];H)\) is a **mild solution** of (0.1) if there is a measurable \(\xi:(0,T)\to H\) such that
\[
\xi(t)\in\partial\varphi(u(t))\quad\text{a.e.},\qquad
u(t)=u_0+(I_0^\alpha(f-\xi))(t),\quad 0\le t\le T.
\tag{0.3}
\]
If \(u\in AC([0,T];H)\) and (0.1) holds a.e. with the classical Caputo derivative
\[
{}^C D_{0+}^{\alpha}u(t)=\frac1{\Gamma(1-\alpha)}
 \int_0^t(t-s)^{-\alpha}u'(s)\,ds,
\tag{0.4}
\]
then applying \(I_0^\alpha\) and the fractional semigroup law gives (0.3) with \(\xi=f-{}^C D_{0+}^\alpha u\). Conversely, if (0.3) holds and \(f-\xi\in C^1([0,T];H)\), then \(u\in AC\) and (0.1) holds a.e. (differentiate the integral using one integration by parts); for all examples below the equation is checked directly in the classical sense.

Define the class
\[
\mathcal P_L:=\{\varphi:\mathbb R^d\to\mathbb R:\ \varphi\ \text{convex and }L\text{-Lipschitz}\}.
\tag{0.5}
\]
For \(\varphi\in\mathcal P_L\), every \(\xi\in\partial\varphi(u)\) satisfies \(\|\xi\|_2\le L\); the subdifferential is nonempty, compact and convex at every \(u\).

---

## 1. A strict positivity lemma for the fractional integral

The standard fractional chain rule fails (we give an exact counterexample in §8). The following integrated identity replaces it. It is the main structural tool of the report.

### Lemma 1.1 (positive-definite quadratic form of \(I_0^\alpha\))

Let \(0<\alpha<1\), \(T>0\), and \(z\in L^2(0,T;\mathbb R^d)\). Extend \(z\) by zero to a function \(\widetilde z\in L^2(\mathbb R;\mathbb R^d)\), and let
\[
\widehat{\widetilde z}(\tau)=\int_{\mathbb R}e^{-i\tau t}\widetilde z(t)\,dt .
\]
Then
\[
\int_0^T\langle z(t),(I_0^\alpha z)(t)\rangle\,dt
 =\frac{\cos(\pi\alpha/2)}{2\pi}
   \int_{\mathbb R}|\tau|^{-\alpha}|\widehat{\widetilde z}(\tau)|^2\,d\tau
 \;\ge\;0,
\tag{1.1}
\]
and equality holds if and only if \(z=0\) a.e. on \((0,T)\).

#### Proof

Write \(k_\alpha(r)=r_+^{\alpha-1}/\Gamma(\alpha)\). By definition,
\[
Q:=\int_0^T\langle z(t),(I_0^\alpha z)(t)\rangle\,dt
 =\int_{0<s<t<T}\frac{(t-s)^{\alpha-1}}{\Gamma(\alpha)}
   \langle z(t),z(s)\rangle\,ds\,dt .
\]
The kernel is symmetric in absolute value, so by swapping \(s,t\) in the complementary triangle,
\[
Q=\frac12\int_{\mathbb R}\int_{\mathbb R}
  \frac{|t-s|^{\alpha-1}}{\Gamma(\alpha)}
  \langle z(s),z(t)\rangle\,ds\,dt,
\tag{1.2}
\]
where \(\widetilde z\) is used in both variables (and the diagonal has measure zero). This double integral is finite: indeed the convolution kernel \(r_+^{\alpha-1}/\Gamma(\alpha)\) is in \(L^1(0,T)\) with integral \(T^\alpha/\Gamma(\alpha+1)\), so Young's inequality gives \(\|I_0^\alpha z\|_{L^2}\le T^\alpha\|z\|_{L^2}/\Gamma(\alpha+1)\), and hence \(|Q|\le\|z\|_{L^2}\|I_0^\alpha z\|_{L^2}<\infty\).

Now the distributional Fourier transform of \(|r|^{\alpha-1}\) is
\[
\int_{\mathbb R}|r|^{\alpha-1}e^{-i\tau r}\,dr
  =2\Gamma(\alpha)\cos(\pi\alpha/2)\,|\tau|^{-\alpha},
\tag{1.3}
\]
which follows from the classical formula
\(\int_0^\infty r^{\alpha-1}\cos(\tau r)\,dr
 =\Gamma(\alpha)\cos(\pi\alpha/2)|\tau|^{-\alpha}\)
for \(0<\alpha<1\), and symmetry. Since \(0<\alpha<1\), the weight
\(|\tau|^{-\alpha}\) is locally integrable at \(0\) and bounded near infinity
for \(|\tau|\ge1\); and \(\widehat{\widetilde z}\) is bounded and in \(L^2\), so the right side of (1.1) is finite. Applying Parseval's identity to (1.2), componentwise, gives (1.1). The coefficient is strictly positive because \(\cos(\pi\alpha/2)>0\) for \(0<\alpha<1\). If the integral on the right vanishes, then
\(\widehat{\widetilde z}=0\) a.e. on \(\mathbb R\), hence \(\widetilde z=0\) a.e. and \(z=0\). \(\square\)

### Remark 1.2 (pointwise sign is false; integration is essential)

The conclusion of Lemma 1.1 is integral, not pointwise. For instance, take \(z(t)=1\) on \([0,a]\) and \(z(t)=-1\) on \((a,a+\delta]\) with \(a>0\) and \(\delta>0\) small. Then \(I_0^\alpha z\) is continuous and positive at \(t=a\), \(I_0^\alpha z(a)=a^\alpha/\Gamma(\alpha+1)>0\). Hence for sufficiently small \(\delta>0\), at \(t=a+\delta\) one has \(z(t)=-1\) and \(I_0^\alpha z(t)>0\), so
\(\langle z(t),I_0^\alpha z(t)\rangle<0\). Thus a pointwise monotonicity argument for \(I_0^\alpha\) would be false; the integrated positivity (1.1) is the correct statement.

---

## 2. Well-posedness for bounded convex friction potentials

Let \(\varphi\in\mathcal P_L\), \(f\in L^\infty(0,T;\mathbb R^d)\), and \(u_0\in\mathbb R^d\).

### Theorem 2.1 (existence)

For every \(0<\alpha<1\) there exists at least one mild solution of (0.1) in the sense of Definition 0.1. It satisfies
\[
|u(t)-u_0|\le \frac{(M_0+L)T^\alpha}{\Gamma(\alpha+1)},
\qquad
|u(t)-u(s)|\le \frac{2(M_0+L)}{\Gamma(\alpha+1)}|t-s|^\alpha ,
\tag{2.1}
\]
where \(M_0=\|f\|_{L^\infty(0,T)}\). Thus \(u\in C^{0,\alpha}([0,T];\mathbb R^d)\).

#### Proof

Set \(M:=M_0+L\). For \(v\in C([0,T];\mathbb R^d)\), the multifunction \(t\mapsto\partial\varphi(v(t))\) has nonempty compact convex values and a Borel graph (because \(\partial\varphi\) has closed graph and \(v\) is continuous). By the Castaing measurable selection theorem there exists a measurable selection
\(\xi_v:(0,T)\to\mathbb R^d\) with \(\xi_v(t)\in\partial\varphi(v(t))\) and \(|\xi_v(t)|\le L\) a.e. Define the set-valued map
\[
\mathcal T(v):=\left\{u\in C([0,T];\mathbb R^d):
\begin{array}{l}
u(t)=u_0+\dfrac1{\Gamma(\alpha)}\displaystyle\int_0^t(t-s)^{\alpha-1}
       \bigl(f(s)-\xi(s)\bigr)\,ds,\quad 0\le t\le T,\\[1ex]
\xi\ \text{measurable},\ \xi(t)\in\partial\varphi(v(t))\ \text{a.e.}
\end{array}
\right\}.
\tag{2.2}
\]
Every \(\xi\) used in (2.2) is bounded by \(L\), so \(|f(s)-\xi(s)|\le M\). The elementary kernel estimate gives, for \(0\le s<t\le T\),
\[
\left|(I_0^\alpha g)(t)-(I_0^\alpha g)(s)\right|
 \le \frac{2M}{\Gamma(\alpha+1)}(t-s)^\alpha ,
\qquad |g|\le M,
\tag{2.3}
\]
and also \(|(I_0^\alpha g)(t)|\le M t^\alpha/\Gamma(\alpha+1)\). Therefore all elements of \(\mathcal T(v)\) lie in the set
\[
K:=\left\{u\in C([0,T];\mathbb R^d):
\begin{array}{l}
u(0)=u_0,\quad |u(t)-u(s)|\le \dfrac{2M}{\Gamma(\alpha+1)}|t-s|^\alpha,\\[1ex]
|u(t)-u_0|\le \dfrac{MT^\alpha}{\Gamma(\alpha+1)}.
\end{array}\right\}.
\tag{2.4}
\]
By Arzelà--Ascoli, \(K\) is compact and convex in \(C([0,T];\mathbb R^d)\).

For fixed \(v\), \(\mathcal T(v)\) is nonempty by measurable selection. It is convex because \(\partial\varphi(v(t))\) is convex, and it is closed in \(C([0,T];\mathbb R^d)\) by the argument below (with \(v_n=v\)); being a closed subset of the compact set \(K\), it is compact.

We next prove that the graph of \(\mathcal T\) is closed. Suppose \(v_n\to v\) uniformly, \(u_n\in\mathcal T(v_n)\), \(u_n\to u\) uniformly, with selections \(\xi_n\in\partial\varphi(v_n(\cdot))\). Since \(|\xi_n|\le L\), after passing to a subsequence \(\xi_n\stackrel{*}{\rightharpoonup}\xi\) in \(L^\infty(0,T;\mathbb R^d)\) with \(|\xi|\le L\). For every \(t\),
\[
u(t)=u_0+\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}(f(s)-\xi(s))\,ds
\tag{2.5}
\]
by weak-* convergence tested against the \(L^1\) kernel \(s\mapsto(t-s)^{\alpha-1}\mathbf 1_{(0,t)}(s)\).

We claim \(\xi(t)\in\partial\varphi(v(t))\) a.e. For any \(y\in\mathbb R^d\) and \(\zeta\in\partial\varphi(y)\), monotonicity of the subdifferential gives
\[
\langle \xi_n(t)-\zeta,\ v_n(t)-y\rangle\ge0\quad\text{a.e. }t.
\]
Integrating over any measurable \(E\subset(0,T)\), using that \(v_n-y\to v-y\) strongly in \(L^2\) and \(\xi_n\stackrel{*}{\rightharpoonup}\xi\), yields
\[
\int_E\langle \xi(t)-\zeta,\ v(t)-y\rangle\,dt\ge0.
\tag{2.6}
\]
Since \(E\) is arbitrary, for each fixed \((y,\zeta)\) one has \(\langle \xi(t)-\zeta,v(t)-y\rangle\ge0\) a.e.; taking a countable dense subset of the separable graph of \(\partial\varphi\), the inequality holds simultaneously a.e. for all \((y,\zeta)\in\mathrm{graph}(\partial\varphi)\). The subdifferential of a continuous convex function on \(\mathbb R^d\) is maximal monotone, so (2.6) implies \(\xi(t)\in\partial\varphi(v(t))\) a.e. Consequently \(u\in\mathcal T(v)\), and the graph is closed.

The compact convex set \(K\) is invariant: \(\mathcal T(v)\subset K\) for all \(v\). The Kakutani--Glicksberg fixed point theorem (applied in the locally convex space \(C([0,T];\mathbb R^d)\) on the compact convex set \(K\)) gives \(u\in\mathcal T(u)\). Then there is a selection \(\xi\in\partial\varphi(u)\) with (0.3), so \(u\) is a mild solution; (2.1) is exactly the estimate defining \(K\). \(\square\)

### Theorem 2.2 (uniqueness)

Under the assumptions of Theorem 2.1 the mild solution of (0.1) is unique.

#### Proof

Let \(u,v\) be two mild solutions with selections \(\xi,\eta\). Put
\[
w:=u-v,\qquad z:=\xi-\eta\in L^\infty(0,T;\mathbb R^d)\subset L^2(0,T;\mathbb R^d).
\]
Subtracting (0.3),
\[
w=-I_0^\alpha z .
\tag{2.7}
\]
Since \(\partial\varphi\) is monotone and \(\xi(t)\in\partial\varphi(u(t))\), \(\eta(t)\in\partial\varphi(v(t))\) a.e.,
\[
\langle z(t),w(t)\rangle\ge0\quad\text{a.e. }t.
\tag{2.8}
\]
Integrating (2.8) and using (2.7),
\[
0\le \int_0^T\langle z(t),w(t)\rangle\,dt
   =-\int_0^T\langle z(t),(I_0^\alpha z)(t)\rangle\,dt
   \le 0
\tag{2.9}
\]
by Lemma 1.1. Hence equality holds in Lemma 1.1, so \(z=0\) a.e. Then \(w=-I_0^\alpha z=0\), i.e. \(u=v\). \(\square\)

### Theorem 2.3 (continuous dependence)

Let \(0<\alpha<1\). If \(u_{0,n}\to u_0\) in \(\mathbb R^d\) and \(f_n\to f\) in \(L^\infty(0,T;\mathbb R^d)\), then the mild solutions \(u_n,u\) of (0.1) satisfy \(u_n\to u\) in \(C([0,T];\mathbb R^d)\).

#### Proof

The selections are uniformly bounded by \(L\); \(f_n\) is bounded and \(u_{0,n}\) is bounded, so the functions \(u_n\) satisfy the uniform bound and the uniform Hölder estimate (2.3) with \(\alpha\) fixed. By Arzelà--Ascoli, after a subsequence \(u_n\to u\) uniformly. Extracting \(\xi_n\stackrel{*}{\rightharpoonup}\xi\), we have \(\xi_n\in\partial\varphi(u_n)\) and
\[
u_n(t)=u_{0,n}+\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}(f_n(s)-\xi_n(s))\,ds.
\]
Passing to the limit as in the proof of Theorem 2.1 gives \(u=u_0+I_0^\alpha(f-\xi)\) and \(\xi(t)\in\partial\varphi(u(t))\) a.e. By uniqueness, the limit is independent of the subsequence; hence the whole sequence converges uniformly. \(\square\)

### Proposition 2.4 (classical Caputo solutions)

If \(u\) is a mild solution with \(f-\xi=g\in C^1([0,T];\mathbb R^d)\), then \(u\in AC([0,T];\mathbb R^d)\), \(u(0)=u_0\), and
\({}^C D_{0+}^\alpha u(t)=g(t)\) for a.e. \(t\), hence (0.1) holds a.e. in the classical Caputo sense.

#### Proof

For \(u-u_0=I_0^\alpha g\), integration by parts / differentiation under the integral (using \(g\in C^1\)) gives
\[
(u-u_0)'(t)=\frac{g(0)}{\Gamma(\alpha)}t^{\alpha-1}
 +\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}g'(s)\,ds\in L^1(0,T),
\tag{2.10}
\]
so \(u\in AC\). By the semigroup law, \(I_0^{1-\alpha}(u-u_0)=I_0^{1-\alpha}I_0^\alpha g=I_0^1g\); differentiating gives \(D\,I_0^{1-\alpha}(u-u_0)=g\). Since \((u-u_0)(0)=0\), the Riemann--Liouville and Caputo derivatives of \(u-u_0\) agree, so
\({}^C D_{0+}^\alpha u={}^C D_{0+}^\alpha(u-u_0)
 =D I_0^{1-\alpha}(u-u_0)=g\). \(\square\)

---

## 3. Variational-inequality and sweeping interpretation

Suppose first that \(u\) is smooth and \(D_C^\alpha u\) is defined pointwise. The inclusion
\({}^C D^\alpha u(t)+\partial\varphi(u(t))\ni f(t)\) is equivalent to
\[
\varphi(v)\ge \varphi(u(t))
 +\big\langle f(t)-{}^C D_{0+}^\alpha u(t),\,v-u(t)\big\rangle
 \qquad\text{for every }v\in\mathbb R^d ,
\tag{3.1}
\]
i.e.
\[
\big\langle {}^C D_{0+}^\alpha u(t)-f(t),\,v-u(t)\big\rangle
 +\varphi(v)-\varphi(u(t))\ge0\qquad\forall v.
\tag{3.2}
\]
Thus (0.1) is a **fractional variational inequality with a convex friction potential**. In integrated (mild) form it is the Volterra inequality
\[
u=u_0+I_0^\alpha(f-\xi),\qquad
\langle \xi(t),v-u(t)\rangle\le \varphi(v)-\varphi(u(t))\quad\forall v,
\tag{3.3}
\]
which is the fractional analogue of a sweeping/stop balance.

When \(\varphi(u)=\mu\|u\|_2\), (3.2) is the isotropic Coulomb graph. In one dimension it reduces to
\[
{}^C D_{0+}^\alpha u(t)+\mu\,\mathrm{Sign}(u(t))\ni f(t),
\qquad
\mathrm{Sign}(s)=
\begin{cases}
1,&s>0,\\
[-1,1],&s=0,\\
-1,&s<0.
\end{cases}
\tag{3.4}
\]
Notice that the set-valuedness is in the **state/blocked coordinate** \(u\), unlike the velocity Coulomb inclusion in direction \(d1\). The bounded-subgradient hypothesis excludes the indicator \(\varphi=I_K\) (normal cone \(N_K=\partial I_K\)), whose subdifferential is unbounded; the full moving-convex-set fractional sweeping problem is therefore left open in §10. The present results cover all globally Lipschitz convex friction potentials, in particular Coulomb thresholds and bounded regularizations of Stribeck/static laws in the blocked state.

---

## 4. Exact Coulomb extinction in finite time

Now specialize to \(\varphi(u)=\mu\|u\|_2\) with \(\mu>0\) and zero forcing \(f=0\):
\[
{}^C D_{0+}^\alpha u(t)+\mu\,\partial\|u(t)\|_2\ni0,\qquad
u(0)=u_0,\quad 0<\alpha<1.
\tag{4.1}
\]

### Theorem 4.1 (exact finite-time sticking)

Let \(u_0\ne0\), write \(\rho:=\|u_0\|_2\), \(e:=u_0/\rho\), and define
\[
\tau_\alpha:=\left(\frac{\Gamma(\alpha+1)\rho}{\mu}\right)^{1/\alpha}.
\tag{4.2}
\]
Then the unique mild solution of (4.1) is
\[
u_\alpha(t)=
\begin{cases}
\displaystyle \mu\,\frac{\tau_\alpha^\alpha-t^\alpha}{\Gamma(\alpha+1)}\,e
 =\left(\rho-\dfrac{\mu t^\alpha}{\Gamma(\alpha+1)}\right)e,
   &0\le t\le\tau_\alpha,\\[2ex]
0,&t\ge\tau_\alpha .
\end{cases}
\tag{4.3}
\]
It is in fact a classical \(AC\) solution of the Caputo inclusion. It reaches zero exactly at the finite time \(\tau_\alpha\) and stays identically zero thereafter. If \(u_0=0\), the unique solution is \(u\equiv0\).

#### Proof

Uniqueness is Theorem 2.2, so it suffices to verify (4.3). Put \(u(t)=u_0-\mu t^\alpha e/\Gamma(\alpha+1)\) for \(0<t<\tau_\alpha\). By the standard power formula
\[
{}^C D_{0+}^\alpha\!\left(\frac{t^\alpha}{\Gamma(\alpha+1)}\right)=1
\quad(0<t\le \tau_\alpha)
\tag{4.4}
\]
(and \({}^C D^\alpha\) of a constant is \(0\)), we get
\({}^C D_{0+}^\alpha u(t)=-\mu e\). Since \(u(t)\) has norm
\(\rho-\mu t^\alpha/\Gamma(\alpha+1)>0\) on \(0<t<\tau_\alpha\),
\[
\partial\varphi(u(t))=\{\mu e\},\qquad
{}^C D^\alpha u(t)+\mu e=0.
\tag{4.5}
\]
At \(t=\tau_\alpha\), \(u(\tau_\alpha)=0\). For \(t>\tau_\alpha\), the extension is constant, so its derivative is \(u'(s)=-\mu s^{\alpha-1}e/\Gamma(\alpha)\) on \((0,\tau_\alpha)\) and \(0\) afterwards. Hence
\[
{}^C D_{0+}^\alpha u(t)
 =-\frac{\mu e}{\Gamma(1-\alpha)\Gamma(\alpha)}
   \int_0^{\tau_\alpha}(t-s)^{-\alpha}s^{\alpha-1}\,ds ,
\qquad t>\tau_\alpha .
\tag{4.6}
\]
At \(t=\tau_\alpha\), the Beta integral equals
\[
\int_0^{\tau_\alpha}(\tau_\alpha-s)^{-\alpha}s^{\alpha-1}\,ds
 =\Gamma(1-\alpha)\Gamma(\alpha),
\tag{4.7}
\]
so the right-hand side of (4.6) has limit \(-\mu e\). For \(t>\tau_\alpha\), the kernel satisfies
\((t-s)^{-\alpha}<(\tau_\alpha-s)^{-\alpha}\) for \(s\in(0,\tau_\alpha)\), so
\[
0<\frac1{\Gamma(1-\alpha)\Gamma(\alpha)}
 \int_0^{\tau_\alpha}(t-s)^{-\alpha}s^{\alpha-1}\,ds<1.
\tag{4.8}
\]
Thus at every \(t>\tau_\alpha\),
\[
{}^C D_{0+}^\alpha u(t)=-\lambda(t)e,\qquad 0<\lambda(t)<\mu.
\tag{4.9}
\]
The set \(\partial\varphi(0)=\mu\overline B(0,1)\) therefore contains
\(\xi(t):=-{}^C D_{0+}^\alpha u(t)=\lambda(t)e\), and
\({}^C D^\alpha u(t)+\xi(t)=0\). At \(t=\tau_\alpha\), use
\(\xi(\tau_\alpha)=\mu e\in\partial\varphi(0)\). This proves the inclusion for all \(t\in(0,T]\) (except the harmless endpoint \(t=0\)).

Finally, (4.3) is AC and \({}^C D^\alpha u=-\xi\) with \(\xi\in L^\infty\); applying \(I_0^\alpha\) (semigroup \(I_0^\alpha {}^C D_{0+}^\alpha(u-u_0)=u-u_0\)) gives the mild identity. Hence it is the unique mild solution. \(\square\)

### Corollary 4.2 (tail of the friction force after arrest)

In the stuck phase \(t>\tau_\alpha\),
\[
\lambda(t)\downarrow0\quad\text{as }t\to\infty ,
\tag{4.10}
\]
so the static friction force selected at \(u=0\) decreases strictly from the threshold \(\mu\) to \(0\). Indeed, the integral in (4.6) is positive and decreases to zero by dominated convergence as \(t\to\infty\). In particular the inclusion does not require a nonzero static friction force forever: the memory of the pre-arrest derivative decays inside the Coulomb ball.

### Remark 4.3 (order dependence of the arrest time)

For \(\alpha=1\), (4.2) gives \(\tau_1=\rho/\mu\), the usual dry-friction stopping time with linear displacement. For \(0<\alpha<1\), \(\tau_\alpha\sim(\Gamma(\alpha+1)\rho/\mu)^{1/\alpha}\); in particular, as \(\alpha\downarrow0\) it has the sharp threshold described in §7.2. The exact saturation \({}^C D^\alpha u(\tau_\alpha+)=-\mu e\) and the strict inequality (4.8) after \(\tau_\alpha\) are the nonlocal counterpart of the usual static-friction inequality.

---

## 5. Nonextinction for a quadratic convex potential

The finite-time arrest in Theorem 4.1 is not shared by all convex potentials. The next exact solution shows that a quadratic potential produces a strictly positive algebraic tail.

### Proposition 5.1 (Mittag--Leffler tail)

Let \(\varphi(u)=\frac{k}{2}\|u\|_2^2\) with \(k>0\) (so \(\partial\varphi(u)=ku\)), and consider
\[
{}^C D_{0+}^\alpha u(t)+k\,u(t)=0,\qquad u(0)=u_0\ne0 .
\tag{5.1}
\]
The unique solution is
\[
u(t)=E_\alpha(-kt^\alpha)\,u_0,
\qquad
E_\alpha(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+1)} .
\tag{5.2}
\]
This function is strictly positive for every \(0\le t<\infty\), never vanishes in finite time, and satisfies
\[
\|u(t)\|_2\sim \frac{\|u_0\|_2}{k\,\Gamma(1-\alpha)}\,t^{-\alpha}
\qquad (t\to\infty).
\tag{5.3}
\]

#### Proof

The power series has infinite radius of convergence in \(z\); termwise application of the power formula
\({}^C D^\alpha t^{\alpha n}
 =\Gamma(\alpha n+1)t^{\alpha(n-1)}/\Gamma(\alpha(n-1)+1)\)
for \(n\ge1\) gives
\[
{}^C D_{0+}^\alpha\!\left(E_\alpha(-kt^\alpha)u_0\right)
 =\sum_{n=1}^{\infty}\frac{(-k)^n t^{\alpha(n-1)}}{\Gamma(\alpha(n-1)+1)}u_0
 =-kE_\alpha(-kt^\alpha)u_0.
\]
The termwise differentiation is justified by uniform convergence on \([0,T]\) of the series and its termwise derivative/Caputo integral (the \(n=1\) term behaves as \(t^{\alpha-1}\), which is integrable near \(0\)); hence (5.2) is an AC solution.

For the sign and tail, use the classical representation for \(0<\alpha<1\) and \(s\ge0\):
\[
E_\alpha(-s^\alpha)=\int_0^\infty e^{-sr}K_\alpha(r)\,dr,
\qquad
K_\alpha(r)=\frac{1}{\pi}
 \frac{r^{\alpha-1}\sin(\pi\alpha)}
 {r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1}.
\tag{5.4}
\]
The denominator equals \((r^\alpha+\cos(\pi\alpha))^2+\sin^2(\pi\alpha)>0\), while \(\sin(\pi\alpha)>0\) and \(r^{\alpha-1}>0\), so \(K_\alpha(r)>0\). Hence \(E_\alpha(-s^\alpha)>0\) for every finite \(s\ge0\), and putting \(s=k^{1/\alpha}t\) gives \(E_\alpha(-kt^\alpha)>0\) for every finite \(t\ge0\). As \(s\to\infty\), the small-\(r\) behavior
\(K_\alpha(r)\sim(\sin\pi\alpha/\pi)r^{\alpha-1}\) and the Gamma identity give
\[
E_\alpha(-s^\alpha)\sim \frac{\sin(\pi\alpha)}{\pi}\Gamma(\alpha)s^{-\alpha}
 =\frac{s^{-\alpha}}{\Gamma(1-\alpha)}.
\tag{5.5}
\]
With \(s=k^{1/\alpha}t\), this yields \(E_\alpha(-kt^\alpha)\sim k^{-1}t^{-\alpha}/\Gamma(1-\alpha)\), which is (5.3). Since the solution is strictly positive at every finite \(t\), it never reaches zero in finite time. Uniqueness follows from the linear Volterra equation \(w=I_0^\alpha(-kw)\): Picard iteration (or the fractional Grönwall inequality) gives \(w=0\) on a short interval, and the argument extends to \([0,T]\). \(\square\)

Thus the 1-homogeneous Coulomb potential has exact finite-time extinction, while the quadratic potential has only the algebraic tail \(t^{-\alpha}\).

---

## 6. Uniqueness fails without monotonicity: a delayed-start counterexample

The convexity/monotonicity assumption in Theorem 2.2 is essential, not an artifact of the proof.

### Proposition 6.1 (infinitely many solutions from the same initial datum)

Let \(d=1\), \(0<\alpha<1\), \(c>0\), and define the single-valued discontinuous friction law
\[
F(0)=0,\qquad F(x)=-c\quad(x>0),\qquad F(x)=c\quad(x<0).
\tag{6.1}
\]
Consider the Caputo equation
\[
{}^C D_{0+}^\alpha u(t)+F(u(t))=0,\qquad u(0)=0 .
\tag{6.2}
\]
Then for every \(\tau\in[0,\infty)\) the function
\[
u_\tau(t)=
\begin{cases}
0,&0\le t\le\tau,\\[1ex]
\dfrac{c}{\Gamma(\alpha+1)}(t-\tau)^\alpha,&t>\tau
\end{cases}
\tag{6.3}
\]
is a solution, and the zero function \(u\equiv0\) is also a solution. In particular (6.2) has infinitely many distinct solutions with the same initial datum.

#### Proof

For \(0<t<\tau\), \(u_\tau=0\) and \({}^C D^\alpha u_\tau=0=F(0)\). For \(t>\tau\),
\[
{}^C D_{0+}^\alpha u_\tau(t)
 =\frac{c}{\Gamma(\alpha+1)}\,{}^C D_{0+}^\alpha (t-\tau)^\alpha
 =c,
\tag{6.4}
\]
because the derivative vanishes on \((0,\tau)\) and the same absolutely continuous computation as in (4.4), shifted by \(\tau\), applies. Since \(u_\tau(t)>0\) on \(t>\tau\), \(F(u_\tau(t))=-c\), and (6.2) holds. The zero function is immediate. \(\square\)

The graph of \(F\) is not monotone: for \(0<x\), \(F(0)=0>-c=F(x)\), violating \(F(0)\le F(x)\). It also lacks upper semicontinuity at \(0\). Thus maximal monotonicity is a sharp sufficient condition in this class.

---

## 7. Singular order limits

### 7.1. The limit \(\alpha\uparrow1\): convergence to the integer-order variational inclusion

### Theorem 7.1 (continuous order limit to \(\alpha=1\))

Assume \(\varphi\in\mathcal P_L\), \(u_{0,n}\to u_0\), \(f_n\to f\) uniformly on \([0,T]\), and \(\alpha_n\to1\) with \(0<\alpha_n<1\). Let \(u_n\) be the mild solutions of
\[
{}^C D_{0+}^{\alpha_n}u_n+\partial\varphi(u_n)\ni f_n,\qquad u_n(0)=u_{0,n}.
\]
Then \(u_n\to u\) uniformly on \([0,T]\), where \(u\in AC([0,T];\mathbb R^d)\) is the unique solution of
\[
u'(t)+\partial\varphi(u(t))\ni f(t)\quad\text{a.e. }t\in(0,T),
\qquad u(0)=u_0.
\tag{7.1}
\]

#### Proof

Choose \(\alpha_0>0\) with \(\alpha_n\ge\alpha_0\). The selections \(\xi_n\) are bounded by \(L\), and \(f_n\) are uniformly bounded; the estimate (2.3) with exponent \(\alpha_n\ge\alpha_0\) gives uniform boundedness and equicontinuity of \(u_n\) (for \(|t-s|\le1\), \(|t-s|^{\alpha_n}\le|t-s|^{\alpha_0}\), and the complement is bounded). Extracting a subsequence, \(u_n\to u\) uniformly, and \(\xi_n\stackrel{*}{\rightharpoonup}\xi\) in \(L^\infty\). We have
\[
u_n(t)=u_{0,n}+\int_0^t K_{\alpha_n}(t-s)\bigl(f_n(s)-\xi_n(s)\bigr)\,ds,
\qquad
K_{\alpha_n}(r)=\frac{r^{\alpha_n-1}}{\Gamma(\alpha_n)} .
\tag{7.2}
\]
For fixed \(t\in(0,T]\), put \(r=t-s\). Since \(\alpha_n\to1\), \(K_{\alpha_n}(r)\to1\) for every \(r>0\), and
\[
\int_0^t |K_{\alpha_n}(r)-1|\,dr\longrightarrow0
\tag{7.3}
\]
by dominated convergence: for \(n\) large, \(\alpha_n\ge\alpha_0\), \(r^{\alpha_n-1}\le r^{\alpha_0-1}\) on \((0,1]\), and on \([1,t]\) it is bounded; \(r^{\alpha_0-1}\) is integrable near \(0\). For the \(\xi_n\)-term, write
\[
\int_0^t K_{\alpha_n}(t-s)\xi_n(s)\,ds
 =\int_0^t [K_{\alpha_n}(t-s)-1]\xi_n(s)\,ds
  +\int_0^t\xi_n(s)\,ds .
\]
The first term tends to \(0\) by (7.3) and \(|\xi_n|\le L\); the second tends to \(\int_0^t\xi(s)\,ds\) by weak-* convergence. The \(f_n\) term converges to \(\int_0^t f(s)\,ds\) because \(f_n\to f\) uniformly and the kernel converges in \(L^1(0,t)\). Hence
\[
u(t)=u_0+\int_0^t\bigl(f(s)-\xi(s)\bigr)\,ds,
\tag{7.4}
\]
so \(u\in AC\) and \(u'=f-\xi\) a.e. Passing the monotonicity inequality exactly as in the proof of Theorem 2.1 gives \(\xi(t)\in\partial\varphi(u(t))\) a.e.; hence (7.1) holds.

Uniqueness of (7.1): if \(u,v\) solve with selections \(\xi,\eta\), then \(w:=u-v\) satisfies \(w(0)=0\) and \(w'=-(\xi-\eta)\). Multiplying by \(w\) and integrating over \([0,t]\),
\[
\frac12\|w(t)\|^2+\int_0^t\langle\xi-\eta,u-v\rangle\,ds=0.
\]
Both terms are nonnegative, so \(w(t)=0\) for every \(t\), hence \(u=v\). Thus every subsequential limit is the same; the whole sequence converges uniformly. \(\square\)

### 7.2. The limit \(\alpha\downarrow0\): a sharp boundary layer in the Coulomb case

For \(\alpha\to0\), there is no analogous continuous initial-value limit at \(t=0\); the Coulomb solution gives an explicit boundary layer.

### Proposition 7.2 (singular \(\alpha\downarrow0\) profile)

For \(\varphi(u)=\mu\|u\|_2\), \(f=0\), \(u_0=\rho e\), \(\rho>0\), let \(u_\alpha\) be the exact solution (4.3) and \(\tau_\alpha\) its extinction time (4.2). For every fixed \(t>0\):
\[
\lim_{\alpha\downarrow0}u_\alpha(t)=
\begin{cases}
(\rho-\mu)e,&\rho>\mu,\\[1ex]
0,&0<\rho\le\mu.
\end{cases}
\tag{7.5}
\]
At \(t=0\), however, \(u_\alpha(0)=\rho e\) for every \(\alpha>0\). Hence the convergence is not uniform on \([0,T]\); the limiting profile has a jump at \(t=0\). The value \(v:=\lim_{\alpha\downarrow0}u_\alpha(t)\) (\(t>0\) fixed) is independent of \(t\) and solves the algebraic inclusion
\[
v+\mu\,\partial\|v\|_2\ni u_0,
\tag{7.6}
\]
i.e. \(v\) is the resolvent \((I+\mu\partial\|\cdot\|_2)^{-1}u_0\).

#### Proof

We use \(\Gamma(1+\alpha)\to1\) and \(t^\alpha\to1\) as \(\alpha\downarrow0\) for fixed \(t>0\). Recall
\[
\tau_\alpha=\left(\frac{\Gamma(\alpha+1)\rho}{\mu}\right)^{1/\alpha}
 =\exp\left\{\frac1\alpha\left(\log\frac{\rho}{\mu}+\log\Gamma(1+\alpha)\right)\right\}.
\tag{7.7}
\]
Recall from \(\Gamma(1)=1\) and the digamma value at \(1\) that
\[
\log\Gamma(1+\alpha)=-\gamma\alpha+O(\alpha^2)\qquad(\alpha\downarrow0),
\tag{7.8}
\]
where \(\gamma\) is Euler's constant.

If \(\rho>\mu\), then \(\log(\rho/\mu)>0\) dominates \(-\gamma\alpha\), so \(\tau_\alpha\to\infty\). Hence for sufficiently small \(\alpha\), \(t<\tau_\alpha\), and
\[
u_\alpha(t)=\left(\rho-\frac{\mu t^\alpha}{\Gamma(1+\alpha)}\right)e
 \longrightarrow (\rho-\mu)e.
\]
If \(0<\rho<\mu\), then \(\log(\rho/\mu)<0\), so \(\tau_\alpha\to0\); for small \(\alpha\), \(t>\tau_\alpha\) and \(u_\alpha(t)=0\).

The critical case \(\rho=\mu\) is different: (7.8) gives
\[
\tau_\alpha=\exp\left(\frac{\log\Gamma(1+\alpha)}{\alpha}\right)
 \longrightarrow e^{-\gamma}\in(0,\infty),
\tag{7.9}
\]
not \(0\). Fix \(t>0\). If for a sequence \(\alpha_k\downarrow0\) one has \(t<\tau_{\alpha_k}\), then (4.3) gives
\[
u_{\alpha_k}(t)
 =\mu\left(1-\frac{t^{\alpha_k}}{\Gamma(1+\alpha_k)}\right)e
 \longrightarrow \mu(1-1)e=0.
\]
Otherwise \(t\ge\tau_{\alpha_k}\) for all sufficiently small \(\alpha_k\), and (4.3) gives \(u_{\alpha_k}(t)=0\) exactly. Hence in both alternatives
\(\lim_{\alpha\downarrow0}u_\alpha(t)=0\) when \(\rho=\mu\). (There is no loss at the limiting value \(t=e^{-\gamma}\): on whichever side \(t\) lies relative to \(\tau_\alpha\), the same two alternatives apply.)

Finally, \((\rho-\mu)_+e\) satisfies (7.6): if \(\rho>\mu\), its norm is \(\rho-\mu>0\) and \(v+\mu v/\|v\|=(\rho-\mu)e+\mu e=\rho e=u_0\); if \(\rho\le\mu\), \(v=0\) and \(u_0=\rho e\in \mu\overline B(0,1)=\mu\partial\|\cdot\|_2(0)\). \(\square\)

This singular limit explains why one cannot simply insert \(\alpha=0\) into the Caputo operator and retain the initial condition continuously: the \(\alpha=0\) algebraic equation applies at positive times and allows an instantaneous jump from \(u_0\).

---

## 8. Further exact failure of naive fractional calculus identities

### Proposition 8.1 (failure of the fractional chain rule)

Let \(0<\alpha<1\), \(u(t)=t^\alpha/\Gamma(\alpha+1)\). Then \(u(0)=0\),
\({}^C D_{0+}^\alpha u(t)=1\), and
\[
u(t)\,{}^C D_{0+}^\alpha u(t)=\frac{t^\alpha}{\Gamma(\alpha+1)},
\tag{8.1}
\]
whereas
\[
\frac12\,{}^C D_{0+}^\alpha\bigl(u^2\bigr)(t)
 =\frac{\Gamma(2\alpha+1)}{2\Gamma(\alpha+1)^3}\,t^\alpha .
\tag{8.2}
\]
These are not equal for \(0<\alpha<1\). In particular, for \(\alpha=\tfrac12\),
\[
u(t)\,{}^C D_{0+}^{1/2}u(t)=\frac{2\sqrt t}{\sqrt\pi},
\qquad
\frac12\,{}^C D_{0+}^{1/2}\bigl(u^2\bigr)(t)
 =\frac{4\sqrt t}{\pi^{3/2}},
\tag{8.3}
\]
whose difference is \(\dfrac{2(\pi-2)\sqrt t}{\pi^{3/2}}\ne0\). Consequently, a “pointwise stored-energy derivative”
\(\frac12\,{}^C D_{0+}^\alpha\|u(t)\|^2\) cannot replace the integrated positivity identity of Lemma 1.1 in energy arguments.

### Proposition 8.2 (the pointwise fractional inner product is not a nonnegative energy density)

For the Coulomb solution (4.3) on \(0<t<\tau_\alpha\), \(u_\alpha(t)\ne0\) and
\[
\langle {}^C D_{0+}^\alpha u_\alpha(t),u_\alpha(t)\rangle
 =-\mu\|u_\alpha(t)\|_2<0.
\tag{8.4}
\]
Thus the positivity in Lemma 1.1 is strictly an integrated quadratic-form statement for the integral operator; it cannot be replaced by a pointwise inequality
\(\langle {}^C D_{0+}^\alpha u(t),u(t)\rangle\ge0\), nor by a local identity
\(\langle {}^C D_{0+}^\alpha u,u\rangle=\frac12 D_t(\text{stored energy})\). This is consistent with the survey's warning that finite Leibniz/chain rules fail for Caputo derivatives.

---

## 9. Summary of the proved results

1. **Integral positivity.** For every \(0<\alpha<1\) and \(z\in L^2(0,T;\mathbb R^d)\),
\[
\int_0^T\langle z,I_0^\alpha z\rangle\,dt
=\frac{\cos(\pi\alpha/2)}{2\pi}
\int_{\mathbb R}|\tau|^{-\alpha}|\hat z(\tau)|^2\,d\tau\ge0,
\]
with equality iff \(z=0\) (Lemma 1.1). This is the substitute for a fractional chain rule.
2. **Well-posedness.** For every \(L\)-Lipschitz convex potential \(\varphi\) and bounded measurable forcing \(f\), the fractional variational inclusion (0.1) has a unique mild solution \(u\in C^{0,\alpha}([0,T])\), and the solution depends continuously on \((u_0,f)\) (Theorems 2.1--2.3).
3. **Exact Coulomb extinction.** For \(\varphi(u)=\mu\|u\|\) and \(f=0\), the solution is explicit:
\[
u(t)=\left(\|u_0\|-\frac{\mu t^\alpha}{\Gamma(\alpha+1)}\right)_+e,
\qquad
\tau_\alpha=\left(\frac{\Gamma(\alpha+1)\|u_0\|}{\mu}\right)^{1/\alpha},
\]
and after \(\tau_\alpha\) the Caputo derivative stays strictly inside the Coulomb ball (Theorem 4.1, Corollary 4.2).
4. **Nonextinction separation.** For the quadratic potential, the solution is the positive Mittag--Leffler function with algebraic tail \(t^{-\alpha}\) and no finite zero (Proposition 5.1).
5. **Sharpness of monotonicity.** A single-valued discontinuous nonmonotone law gives infinitely many delayed-start solutions from \(u(0)=0\) (Proposition 6.1).
6. **Order limits.** As \(\alpha\uparrow1\), mild solutions converge uniformly to the classical maximal-monotone differential inclusion \(u'+\partial\varphi(u)\ni f\) (Theorem 7.1). As \(\alpha\downarrow0\), the Coulomb exact solution has a sharp threshold at \(\|u_0\|=\mu\) and converges pointwise at \(t>0\) to the resolvent solution of \(v+\mu\,\partial\|v\|\ni u_0\), with a jump at \(t=0\) (Proposition 7.2).
7. **Fractional identities.** The naive chain rule and local stored-energy identities fail with explicit power-profile counterexamples (Propositions 8.1--8.2).

Verification script: `verify_fractional_convex.py`, with saved console output `verification_output.txt`. It checks the symbolic power formulas, the numerical equality in (1.1) for \(\alpha=1/2\), the Beta identity (4.7) and monotone stuck-phase inequality (4.8), the positivity and asymptotic tail (5.4)--(5.5), and the singular threshold equations (7.7), the critical limit (7.9) \(\tau_\alpha\to e^{-\gamma}\), and the chain-rule identity (8.3).

---

## 10. What remains open

1. **Unbounded subdifferentials and genuine sweeping.** The proof of Theorem 2.1 uses a uniform bound \(|\xi|\le L\) on \(\partial\varphi\). The case \(\varphi=I_K\), \(N_K(u(t))\), i.e.
\[
{}^C D_{0+}^\alpha u(t)+N_{K(t)}(u(t))\ni f(t)
\]
with moving closed convex sets \(K(t)\), requires a priori fractional regularity estimates and is not covered here. In particular, the fractional Moreau sweeping process for general \(K(t)\) remains open in this report, although the scalar normal-cone case is a limit of bounded potentials.
2. **Regularity of selections.** For merely bounded measurable forcing \(f\), the mild solution need not visibly be \(AC\); a natural question is whether maximal monotonicity forces enough regularity for a classical Caputo derivative a.e. under \(f\in L^\infty\) or \(f\in BV\), and whether a continuous selection of \(\partial\varphi(u(\cdot))\) exists for convex \(\varphi\) (it fails at kinks such as \(|u|\)).
3. **Unbounded convex potentials.** Extend the existence/uniqueness theory from \(\mathcal P_L\) to general proper lower-semicontinuous convex potentials with polynomial growth (e.g. \(\partial\varphi(u)=k u\)), and classify which homogeneous potentials yield finite-time extinction versus algebraic tails.
4. **Nonautonomous and moving constraints.** Allow \(\varphi=\varphi(t,u)\) or a moving convex obstacle \(K(t)\); the measurable selection and compactness argument should extend in part, but the moving-normal cone case remains open.
5. **Orders \(\alpha\in[1,2]\), general Sonine kernels, and distributed order.** The positivity lemma is specific to \(0<\alpha<1\) and the Riemann--Liouville integral of power type. For Caputo orders \(>1\), or for general Sonine kernels replacing \(I_0^\alpha\) by a general \(I_\kappa\), positivity of the quadratic form is not automatic and links directly to the project's passivity/complete-monotonicity results. Classify kernels \(\kappa\) for which the analogue of Lemma 1.1 holds.
6. **Time asymptotics for general potentials and forcing.** For \(\varphi(u)=\mu\|u\|_2\) and \(f(t)\to0\), does every solution arrest in finite time? For \(f\not\equiv0\), what are the sharp boundedness and decay criteria? The scalar exact formulas suggest a nonlocal differential inequality but a complete answer is open here.
7. **Numerical analogues.** The integral positivity lemma suggests an energy-stable discretization if the fractional integral \(I_0^\alpha\) is replaced by a positive convolution quadrature; deriving sharp discrete analogues and comparing with direction \(d5\)'s convolution-quadrature schemes is left open.

---

## 11. Relation to the prior accepted results

This investigation uses only standard classical tools (fractional power formula, Beta integral, Fourier transform of \(|t|^{\alpha-1}\), Mittag--Leffler integral representation, maximal monotonicity of convex subdifferentials, Castaing selection and Kakutani fixed point theorem) and the prior accepted project facts:

- Survey `results/fractional_calculus_survey.tex`: definitions of Caputo/RL fractional derivatives, warning that finite Leibniz/chain rules fail, and the Volterra integral formulation of Caputo problems.
- `results/open_problem_7_2_findings.md`, §7 (accepted natural-solution analysis): natural Caputo solutions are equivalent to Volterra integral equations when the forcing is continuous/adequate; the present power kernel \(\kappa(t)=t^{\alpha-1}/\Gamma(\alpha)\) is the prototype of a Sonine kernel.
- No result from the other members' current investigations is assumed; the bounded-subgradient fractional inclusion, its integrated positivity (Lemma 1.1), the Coulomb exact extinction with post-arrest ballistic decay, the quadratic tail, the order limits, and the nonmonotone delayed-start counterexample are proved here from scratch. Literature priority is not claimed.
