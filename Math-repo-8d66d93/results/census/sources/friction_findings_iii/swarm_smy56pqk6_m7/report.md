# Vector-valued finite-time arrest for nonnegative Sonine pairs

**Member:** m7 (swarm `smy56pqk6`), direction `d9`.
**Target:** Part III, open point 6 of the friction findings volume: whether the nonnegative-Sonine-pair stopping theorem survives dimension \(d\ge 2\) for isotropic dry friction \(-\mu\,\partial\|\cdot\|\). The answer proved below is **yes**: in every finite dimension \(d\ge1\), every integral solution stays on the line spanned by its initial velocity until the first zero, reaches zero at the scalar first-arrest time, and admits the permanent-rest continuation with radial static friction.

**Scope.** This is one self-contained theorem about the free-particle Sonine inclusion with isotropic Euclidean dry friction. The scalar \(d=1\) theorem is an accepted archived result and is quoted only for comparison; the new content is the vector-valued \(d\ge2\) reduction, uniqueness up to first arrest, and the explicit radial continuation. No literature-priority claim is made.

---

## 0. Main result

Let \(d\ge1\) and let \(|\cdot|\) denote the Euclidean norm on \(\mathbb R^d\). For the norm \(\|\cdot\|\), the convex subdifferential is
\[
\partial\|\cdot\|(x)=
\begin{cases}
\{x/|x|\},&x\ne0,\\[1mm]
\{w\in\mathbb R^d:\ |w|\le1\},&x=0.
\end{cases}
\tag{0.1}
\]

A **first-order nonnegative Sonine pair** is a pair of functions \(\kappa,k:(0,\infty)\to[0,\infty)\) which are continuous on \((0,\infty)\), locally integrable near \(0\) (i.e. on \((0,L)\) for every \(L>0\)), and satisfy
\[
(\kappa*k)(t)=\int_0^t\kappa(t-s)k(s)\,ds=1\qquad(t>0).
\tag{0.2}
\]
Put
\[
K(t):=\int_0^t\kappa(s)\,ds\qquad(t\ge0).
\tag{0.3}
\]
Then \(K\) is continuous and nondecreasing, with \(K(0)=0\).

Fix \(\mu>0\) and \(v_0\in\mathbb R^d\setminus\{0\}\), and write
\[
e:=\frac{v_0}{|v_0|},\qquad A:=\frac{|v_0|}{\mu}.
\tag{0.4}
\]
An **integral solution** of the vector-valued Sonine inclusion with isotropic dry friction is a pair \((v,\xi)\), with
\[
v\in C([0,\infty);\mathbb R^d),\qquad \xi\in L^\infty_{\rm loc}([0,\infty);\mathbb R^d),
\]
such that
\[
v(t)=v_0-\mu\int_0^t\kappa(t-s)\xi(s)\,ds\qquad(t\ge0),
\tag{0.5}
\]
and
\[
\xi(t)\in\partial\|\cdot\|(v(t))\qquad\text{for a.e. }t>0.
\tag{0.6}
\]
(Thus \(|\xi(t)|\le1\) a.e., with equality whenever \(v(t)\ne0\).)

### Theorem 0.1 (finite-time arrest in every dimension)

Let \(d\ge1\), let \((\kappa,k)\) satisfy the hypotheses above, and let \(\mu>0\), \(v_0\ne0\). Put \(K,A,e\) as in (0.3)–(0.4).

**(a) No finite arrest.** If \(K(t)<A\) for every finite \(t>0\), then the unique integral solution is
\[
\xi(t)=e,\qquad v(t)=\bigl(|v_0|-\mu K(t)\bigr)e\qquad(t\ge0).
\tag{0.7}
\]
It satisfies \(v(t)\ne0\) for every finite \(t\). If moreover \(K(t)\to A\) as \(t\to\infty\), then \(v(t)\to0\) as \(t\to\infty\) without ever vanishing at finite time.

**(b) Finite arrest and permanent rest.** If \(\{t>0:K(t)=A\}\ne\varnothing\), let
\[
T:=\min\{t>0:K(t)=A\}\in(0,\infty),
\tag{0.8}
\]
and define
\[
\theta_T(t):=\int_0^{\min(t,T)}k(t-s)\kappa(s)\,ds\qquad(t>0),
\tag{0.9}
\]
\[
\xi_*(t):=\theta_T(t)\,e,\qquad
v_*(t):=
\begin{cases}
\mu\bigl(K(T)-K(t)\bigr)e,&0\le t\le T,\\[1mm]
0,&t\ge T.
\end{cases}
\tag{0.10}
\]
Then:
1. \(0\le\theta_T(t)\le1\) for all \(t>0\), and \(\theta_T(t)=1\) for \(0<t\le T\). Hence the static friction \(\xi_*(t)=\theta_T(t)e\) lies in \(\partial\|\cdot\|(0)\) for \(t\ge T\).
2. \((v_*,\xi_*)\) is an integral solution on \([0,\infty)\).
3. Every integral solution \((v,\xi)\) coincides with \((v_*,\xi_*)\) on \([0,T]\) (in the sense \(v=v_*\) on \([0,T]\) and \(\xi=e=\xi_*\) a.e. on \((0,T)\)). In particular,
   \[
   v(t)=\mu\bigl(A-K(t)\bigr)e\ne0\quad(0\le t<T),\qquad v(T)=0,
   \tag{0.11}
   \]
   and the first zero is exactly \(T\); there is no rotation of the direction before arrest and no solution can vanish earlier or arrive at the origin with a different direction.

The proof is in §§2–3. The construction (0.10) is the vector analogue of the archived scalar formula, with \(\theta_T e\) serving as the memory-induced static friction after arrest.

### Corollary 0.2 (power kernels)

Let \(0<\alpha<1\), \(\kappa=h_\alpha:=t^{\alpha-1}/\Gamma(\alpha)\) and \(k=h_{1-\alpha}\). Then \(\kappa,k\) satisfy the hypotheses, \(K(t)=t^\alpha/\Gamma(\alpha+1)\to\infty\), and
\[
T=\left(\frac{|v_0|\Gamma(\alpha+1)}{\mu}\right)^{1/\alpha}.
\tag{0.12}
\]
For every \(d\ge1\),
\[
v_*(t)=
\begin{cases}
\left(|v_0|-\dfrac{\mu t^\alpha}{\Gamma(\alpha+1)}\right)e,&0\le t\le T,\\[2mm]
0,&t\ge T,
\end{cases}
\tag{0.13}
\]
and
\[
\xi_*(t)=
\begin{cases}
e,&0<t\le T,\\
I_{T/t}(\alpha,1-\alpha)\,e,&t>T,
\end{cases}
\tag{0.14}
\]
where \(I_x(a,b)\) is the regularized incomplete beta function. In particular \(0<\theta_T(t)<1\) for every \(t>T\) and the post-arrest friction is purely radial with magnitude \(<1\).

---

## 1. What is quoted and what is new

The scalar case \(d=1\) of Theorem 0.1 is the accepted archived Theorem 2.1 of `.ultramath/smy3a7b4s/m7/report.md` (reproduced as Part III of `results/friction_findings.tex`); its Corollary 2.2 gives (0.12)–(0.14) for \(d=1\). That report explicitly left open in §6 item 6 whether the nonnegative-pair stopping theorem survives dimension \(d\ge2\) for isotropic friction \(-\mu\partial\|\cdot\|\).

The new material here is the vector-valued proof. It rests on two elementary facts proved below: a triangle-inequality barrier that prevents any solution from reaching \(0\) before the scalar time \(T\), and a Lipschitz Volterra uniqueness argument combined with reflection symmetry about the line \(\mathbb R e\) to force the solution to remain radial. No result about signed Sonine partners, orders \(\alpha\ge1\), or uniqueness after first arrest is used or claimed.

---

## 2. Three lemmas

### Lemma 2.1 (convolution identity for the truncated static profile)

Let \((\kappa,k)\) be a first-order nonnegative Sonine pair and let \(T>0\). Define \(\theta_T\) by (0.9). Then, for every \(t>0\),
\[
0\le\theta_T(t)\le1,\qquad \theta_T(t)=1\ \text{ for }0<t\le T,
\tag{2.1}
\]
and
\[
(\kappa*\theta_T)(t)=\int_0^t\kappa(t-s)\theta_T(s)\,ds=K\bigl(\min(t,T)\bigr).
\tag{2.2}
\]

**Proof.** The function \(\theta_T\) is measurable (as a nonnegative integral depending measurably on the parameter \(t\)). Since \(k,\kappa\ge0\), Tonelli's theorem gives
\[
0\le\theta_T(t)\le\int_0^t k(t-s)\kappa(s)\,ds=(\kappa*k)(t)=1.
\]
If \(0<t\le T\), then \(\min(t,T)=t\) and the truncated integral is the full convolution, so \(\theta_T(t)=1\). For (2.2), write
\[
(\kappa*\theta_T)(t)
=\int_0^t\kappa(t-s)\int_0^{\min(s,T)}k(s-r)\kappa(r)\,dr\,ds.
\]
The integrand is nonnegative and measurable on the simplex \(0\le r\le s\le t\), \(r\le T\). By Tonelli's theorem and the substitutions \(u=t-s\), \(v=s-r\), the right-hand side equals
\[
\int_0^{\min(t,T)}\left(\int_0^{t-r}\kappa(u)k(t-r-u)\,du\right)\kappa(r)\,dr
=\int_0^{\min(t,T)}1\cdot\kappa(r)\,dr
=K\bigl(\min(t,T)\bigr).
\]
(The inner integral is \((\kappa*k)(t-r)=1\) for \(r<t\); the endpoint \(r=t\) has measure zero.) \(\square\)

### Lemma 2.2 (barrier estimate)

Every integral solution \((v,\xi)\) of (0.5)–(0.6) is continuous on \([0,\infty)\) and satisfies, for every \(t\ge0\),
\[
\bigl||v_0|-\mu K(t)\bigr|\ \le\ |v(t)|\ \le\ |v_0|+\mu K(t).
\tag{2.3}
\]
In particular, if \(|v_0|-\mu K(t)>0\), then \(v(t)\ne0\) and \(\xi(t)=v(t)/|v(t)|\) a.e.

**Proof.** The right-hand side of (0.5) is continuous: \(\xi\in L^\infty_{\rm loc}\) and \(\kappa\in L^1_{\rm loc}\), and convolution of an \(L^1_{\rm loc}\) kernel with a locally bounded function is continuous (approximate the kernel on compacts by continuous compactly supported functions in \(L^1\)). The triangle inequality and \(|\xi(s)|\le1\) a.e. give
\[
|v(t)|\ge |v_0|-\mu\int_0^t\kappa(t-s)|\xi(s)|\,ds
\ge |v_0|-\mu\int_0^t\kappa(t-s)\,ds
=|v_0|-\mu K(t),
\]
and \(|v(t)|\le |v_0|+\mu K(t)\). If \(|v_0|-\mu K(t)>0\), then \(v(t)\ne0\); by (0.1) the subdifferential is the singleton \(\{v(t)/|v(t)|\}\), so (0.6) forces \(\xi(t)=v(t)/|v(t)|\). \(\square\)

### Lemma 2.3 (Lipschitz Volterra uniqueness)

Let \(S>0\), \(r>0\), let \(f:\mathbb R^d\to\mathbb R^d\) be Lipschitz on the exterior set \(\{x\in\mathbb R^d:|x|\ge r\}\) with constant \(L<\infty\), and let \(\kappa\in L^1_{\rm loc}[0,\infty)\) be nonnegative. If \(u,w\in C([0,S];\mathbb R^d)\) satisfy \(|u(t)|,|w(t)|\ge r\) and
\[
u(t)=u_0-\mu\int_0^t\kappa(t-s)f(u(s))\,ds,\qquad
w(t)=u_0-\mu\int_0^t\kappa(t-s)f(w(s))\,ds
\]
for all \(t\in[0,S]\), then \(u\equiv w\) on \([0,S]\).

**Proof.** Put \(z(t):=|u(t)-w(t)|\). Then
\[
z(t)\le C\int_0^t\kappa(t-s)z(s)\,ds,\qquad t\in[0,S],
\tag{2.4}
\]
where \(C:=\mu L\) (we use \(\kappa\ge0\); for signed \(\kappa\) the same proof uses \(|\kappa|\)). Choose \(\delta\in(0,S]\) so small that
\[
C\int_0^\delta \kappa(s)\,ds\le\frac12,
\tag{2.5}
\]
which is possible because \(\kappa\in L^1(0,S)\). Let \(M_0:=\max_{0\le t\le\delta}z(t)\). By (2.4),
\[
z(t)\le C M_0\int_0^t\kappa(r)\,dr\le \frac12 M_0\qquad(0\le t\le\delta),
\]
so \(M_0\le \frac12M_0\), hence \(M_0=0\). Thus \(z\equiv0\) on \([0,\delta]\). Suppose \(z\equiv0\) on \([0,m\delta]\). For \(t\in[m\delta,\min((m+1)\delta,S)]\), the part of the convolution over \([0,m\delta]\) vanishes, and (2.4) gives
\[
z(t)\le C M_m\int_{m\delta}^t\kappa(t-s)\,ds
\le C M_m\int_0^\delta\kappa(r)\,dr\le\frac12M_m,
\]
where \(M_m:=\max_{m\delta\le t\le\min((m+1)\delta,S)}z(t)\). Hence \(M_m=0\). After finitely many steps, \(z\equiv0\) on \([0,S]\). \(\square\)

Remark: the proof only uses the variation-of-constants bound (2.4), so the constant \(C\) may be replaced by any finite Lipschitz bound for \(f\) on the relevant annulus.

### Lemma 2.4 (radial reduction)

Let \((v,\xi)\) be an integral solution of (0.5)–(0.6) and let \(S>0\). Suppose
\[
\inf_{0\le t\le S}|v(t)|=:r>0 .
\tag{2.6}
\]
Then, with \(e=v_0/|v_0|\),
\[
v(t)=\bigl(|v_0|-\mu K(t)\bigr)e\qquad(0\le t\le S).
\tag{2.7}
\]

**Proof.** On \([0,S]\) we have \(v(t)\ne0\), so (0.6) and (0.1) give \(\xi(t)=v(t)/|v(t)|\) a.e. Thus \(v\) solves the closed equation with
\[
f(x):=\frac{x}{|x|}\quad(x\ne0).
\]
For \(|x|,|y|\ge r\),
\[
\left|\frac{x}{|x|}-\frac{y}{|y|}\right|
\le\frac{|x-y|}{|x|}+\left|y\left(\frac1{|x|}-\frac1{|y|}\right)\right|
\le\frac{|x-y|}{|x|}+\frac{\big||y|-|x|\big|}{|x|}
\le\frac{2}{r}|x-y| .
\tag{2.8}
\]
Hence \(f\) is Lipschitz on \(\{|x|\ge r\}\) with constant \(2/r\).

Let \(R:\mathbb R^d\to\mathbb R^d\) be any orthogonal transformation with \(Re=e\) (for \(d=1\) take \(R=\mathrm{Id}\); for \(d\ge2\) one may take the identities or the reflections in the hyperplanes orthogonal to the vectors of an orthonormal basis of \(e^\perp\)). Then \(Rv_0=v_0\) and, since \(R\) is orthogonal,
\[
|Rv|=|v|,\qquad f(Rx)=\frac{Rx}{|Rx|}=R\frac{x}{|x|}=Rf(x)\qquad(x\ne0).
\]
Convolving componentwise, the function \(t\mapsto Rv(t)\) also satisfies the same closed integral equation with initial value \(Rv_0=v_0\), and \(|Rv(t)|=|v(t)|\ge r\). By Lemma 2.3 with \(L=2/r\), we get \(Rv(t)=v(t)\) on \([0,S]\) for every such \(R\).

Consequently \(v(t)\) is fixed by every orthogonal transformation fixing \(e\). For any \(w\in e^\perp\), the reflection in the hyperplane \(w^\perp\) is such a transformation and sends \(w\) to \(-w\), so \(w\cdot v(t)=0\). Since \(w\in e^\perp\) is arbitrary, \(v(t)\) is orthogonal to \(e^\perp\), hence
\[
v(t)=\phi(t)e
\]
for a continuous scalar function \(\phi\). Since \(|\phi(t)|\ge r>0\) and \(\phi(0)=|v_0|>0\), continuity gives \(\phi(t)>0\) on \([0,S]\). Thus \(f(v(t))=e\) and the integral equation (0.5) yields
\[
\phi(t)e=v(t)=v_0-\mu\int_0^t\kappa(t-s)e\,ds
=\bigl(|v_0|-\mu K(t)\bigr)e .
\]
This is (2.7). \(\square\)

---

## 3. Proof of Theorem 0.1

### Case (a): \(K(t)<A\) for all finite \(t\)

Define \(v(t):=(|v_0|-\mu K(t))e\) and \(\xi(t):=e\). Since \(v(t)\ne0\) and \(v(t)/|v(t)|=e\) for every finite \(t\), we have \(\xi(t)\in\partial\|\cdot\|(v(t))\) and
\[
v_0-\mu\int_0^t\kappa(t-s)\xi(s)\,ds
=v_0-\mu K(t)e=v(t).
\]
Thus \((v,\xi)\) is an integral solution.

Conversely, let \((v,\xi)\) be any integral solution and fix arbitrary \(S>0\). By Lemma 2.2,
\[
|v(t)|\ge|v_0|-\mu K(t)\ge|v_0|-\mu K(S)=:r_S>0
\qquad(0\le t\le S),
\]
because \(K\) is nondecreasing. Lemma 2.4 gives \(v(t)=(|v_0|-\mu K(t))e\) on \([0,S]\), and then \(\xi(t)=e\) a.e. Since \(S\) is arbitrary, (0.7) is the unique integral solution on \([0,\infty)\). If \(K(t)\to A=|v_0|/\mu\), then \(v(t)\to0\) as \(t\to\infty\), while \(v(t)\ne0\) for each finite \(t\). This proves (a).

### Case (b): \(T=\min\{t>0:K(t)=A\}\) is finite

Because \(K\) is continuous, \(K(T)=A\), and \(K(t)<A\) for \(0\le t<T\). In particular \(T>0\).

**Existence.** Let \(\theta_T\) and \(\xi_*=\theta_T e\), \(v_*\) be defined by (0.9)–(0.10). By Lemma 2.1, \(0\le\theta_T\le1\) and \(\theta_T(t)=1\) for \(0<t\le T\). If \(0<t<T\), then \(K(T)-K(t)>0\), so \(v_*(t)\) is a positive multiple of \(e\) and \(\xi_*(t)=e=v_*(t)/|v_*(t)|\in\partial\|\cdot\|(v_*(t))\). If \(t\ge T\), then \(v_*(t)=0\) and \(|\xi_*(t)|=\theta_T(t)\le1\), so \(\xi_*(t)\in\partial\|\cdot\|(0)\). At \(t=0\), \(v_*(0)=v_0\).

By (0.2) and Lemma 2.1,
\[
\int_0^t\kappa(t-s)\xi_*(s)\,ds
=e\,(\kappa*\theta_T)(t)
=K\bigl(\min(t,T)\bigr)e .
\]
For \(0\le t\le T\), this equals \(K(t)e\) and hence
\[
v_0-\mu K(t)e=\bigl(|v_0|-\mu K(t)\bigr)e
=\mu\bigl(K(T)-K(t)\bigr)e=v_*(t).
\]
For \(t\ge T\), it equals \(K(T)e=Ae=v_0/\mu\), so
\[
v_0-\mu K(T)e=0=v_*(t).
\]
Continuity of \(v_*\) is clear from the formula (0.10) and continuity of \(K\). Thus \((v_*,\xi_*)\) is an integral solution on \([0,\infty)\), with \(v_*(t)=0\) for all \(t\ge T\).

**Uniqueness on \([0,T]\).** Let \((v,\xi)\) be any integral solution. Fix \(S\in(0,T)\). Since \(K(S)<A\), Lemma 2.2 gives
\[
|v(t)|\ge|v_0|-\mu K(t)\ge |v_0|-\mu K(S)
=\mu\bigl(A-K(S)\bigr)=:r_S>0\qquad(0\le t\le S).
\]
Lemma 2.4 then yields
\[
v(t)=\bigl(|v_0|-\mu K(t)\bigr)e=v_*(t)\qquad(0\le t\le S),
\]
and \(\xi(t)=e=\xi_*(t)\) a.e. on \((0,S)\). Since \(S<T\) is arbitrary, \(v=v_*\) and \(\xi=e\) a.e. on \((0,T)\). By continuity at \(t=T\),
\[
v(T)=\lim_{t\uparrow T}\mu\bigl(A-K(t)\bigr)e=0=v_*(T).
\]
Therefore every integral solution agrees with \(v_*\) on \([0,T]\). This proves Theorem 0.1. \(\square\)

### Proof of Corollary 0.2

For \(\kappa=h_\alpha\) and \(k=h_{1-\alpha}\), both are nonnegative and continuous on \((0,\infty)\), and
\[
(\kappa*k)(t)=\frac{t^{\alpha+(1-\alpha)-1}}{\Gamma(\alpha)\Gamma(1-\alpha)}
\int_0^1(1-u)^{\alpha-1}u^{-\alpha}\,du
=\frac{t^0}{\Gamma(\alpha)\Gamma(1-\alpha)}B(1-\alpha,\alpha)=1
\]
for \(t>0\). Also \(K(t)=\int_0^t s^{\alpha-1}/\Gamma(\alpha)\,ds=t^\alpha/\Gamma(\alpha+1)\to\infty\), so \(T\) is finite and given by (0.12). Formula (0.13) is (0.10) with \(K(t)=t^\alpha/\Gamma(\alpha+1)\). For \(t>T\), the substitution \(u=s/t\) in (0.9) gives
\[
\theta_T(t)=\frac{1}{\Gamma(\alpha)\Gamma(1-\alpha)}
\int_0^{T/t}u^{\alpha-1}(1-u)^{-\alpha}\,du
=I_{T/t}(\alpha,1-\alpha)\in(0,1).
\]
For \(0<t\le T\), \(\theta_T(t)=1\), giving (0.14). \(\square\)

---

## 4. Relation to the archived scalar theorem and limitations

**Classical tools.** Definition (0.1) of the subdifferential of the Euclidean norm; Tonelli's theorem; elementary continuity of convolution of an \(L^1_{\rm loc}\) kernel with a locally bounded function; the elementary Lipschitz Volterra uniqueness lemma proved as Lemma 2.3.

**Accepted archived material.** The scalar (\(d=1\)) stopping theorem, the fluctuation identity \(\kappa*\theta_T=K(\min(t,T))\) in scalar notation, and the power-kernel formula (0.12)–(0.14) for \(d=1\) are from `.ultramath/smy3a7b4s/m7/report.md` (Part III of `results/friction_findings.tex`). The follow-up report `results/friction_findings_ii/swarm_smy54hzfw_m4/report.md` sharpened the signed-pair threshold and left the present higher-dimensional question untouched.

**New here.** Lemmas 2.1–2.4 in vector form (in particular the barrier estimate, the Lipschitz Volterra uniqueness proof, and the reflection/radial-reduction argument) and Theorem 0.1 for all \(d\ge1\), which answers Part III open point 6 affirmatively. For \(d=1\) it recovers the archived conclusion.

**Not claimed here.**
- Uniqueness of continuations after the first arrest time \(T\); only the existence of the permanent-rest continuation and uniqueness on \([0,T]\) are proved.
- Any result for signed Sonine pairs (the failure mechanism of Part III and the sharp threshold of the follow-up m4 report) in dimension \(d\ge2\).
- Orders \(\alpha\ge1\), forcing, restoring or inertial terms, or moving sets.
- Any literature-priority claim. No web search was used for this narrowly self-contained theorem.

---

## 5. Verification script

`verify.py` (deterministic; mpmath at 50 decimal digits) checks:

1. the power-kernel Sonine identity \(\kappa*k=1\) at several times and the exact Gamma normalization;
2. the truncated profile identity (2.2), the bounds \(0\le\theta_T\le1\), and the incomplete-beta formula (0.14) at several \(t<T\) and \(t>T\);
3. the vector construction (0.10) in \(d=2\) and \(d=3\): the convolution \(\kappa*\xi_*\) matches \(K(\min(t,T))e\), \(v_*=v_0-\mu\kappa*\xi_*\), and \(|\xi_*|\le1\) for \(t\ge T\);
4. the barrier (2.3), the Lipschitz estimate (2.8) on several deterministic pairs, and the reflection-group equivariance \(f(Rx)=Rf(x)\) in \(d=2,3\);
5. the first-arrest time \(T\), the strict positivity before \(T\), and the unit-ball membership at and after \(T\), plus a direct quadrature check of the scalar \(d=1\) archived formula in a rotated direction in \(d=2\) (showing no dependence on an axis choice).

The script prints `ALL CHECKS PASSED` as its final line.
