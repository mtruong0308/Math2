# Power potentials in the fractional convex inclusion: no finite-time extinction and exact algebraic tails

Member `m3` of swarm `smy54hzfw` (direction `d6`).

## 0. Scope, model, and summary of results

Let \(0<\alpha<1\). For \(p>1\) put \(\varphi_p(u)=|u|^p/p\) on \(\mathbb R\) (in §7 also on \(\mathbb R^d\), \(|\cdot|=|\cdot|_2\)). Then
\(\partial\varphi_p(u)=\{|u|^{p-2}u\}\) is single-valued, continuous and **unbounded** at infinity. We study the fractional convex inclusion of the friction volume (Part IV, (0.1))
\[
{}^C D_{0+}^{\alpha}u(t)+\partial\varphi_p(u(t))\ni 0,\qquad 0<t\le T,\qquad u(0)=u_0>0,
\tag{0.1}
\]
in the *mild* (Volterra) sense of the archived Definition 0.1 of member `m2` of swarm `smy3a7b4s`:
\(u\in C([0,T])\) solves (0.1) iff
\[
u(t)=u_0-I_0^\alpha g(t),\qquad g:=|u|^{p-2}u,\qquad
(I_0^\alpha g)(t):=\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}g(s)\,ds .
\tag{0.2}
\]

This report answers the *homogeneous-potential* part of Part IV, Open Problem 3 ("extend the existence/uniqueness theory from \(\mathcal P_L\) to general convex potentials with polynomial growth, and classify which homogeneous potentials yield finite-time extinction versus algebraic tails"). The classification is complete inside the homogeneous convex family on \(\mathbb R\):

* degree \(1\) (dry Coulomb, \(\varphi(u)=\mu|u|\)): **exact finite-time extinction** (archived Theorem 4.1 of `m2`);
* degree \(p>1\) (\(\varphi(u)=|u|^p/p\)): **no extinction at any finite time**, and the solution has the **exact algebraic order** \(t^{-\alpha/(p-1)}\), with explicit two-sided constants and the exact prefactor forced from below (Theorem A (iv),(vi) and Corollary C).

Throughout, \(\Gamma\) is Euler's gamma function and
\[
\gamma:=\frac{\alpha}{p-1},\qquad
C_*:=\bigl(u_0\Gamma(1+\alpha)\bigr)^{\frac1{p-1}},\qquad
c_*:=\min\Bigl(\frac{u_0}{2},\ \Bigl(\frac{u_0}{2\Gamma(1-\alpha)}\Bigr)^{\frac1{p-1}}\Bigr).
\tag{0.3}
\]

### Theorem A (main theorem)

Let \(0<\alpha<1\), \(p>1\), \(u_0>0\). Then:

1. **(Existence and uniqueness.)** For every \(T>0\) the inclusion (0.1) has exactly one mild solution \(u\in C([0,T])\). Hence there is a unique global solution \(u\in C([0,\infty))\).
2. **(Structure; no extinction.)** \(0<u(t)\le u_0\) for all \(t\ge0\), \(u\) is nonincreasing, and \(u(t)\to0\) as \(t\to\infty\). Moreover \(u(t)>0\) for every \(t\ge0\): there is **no finite-time extinction**, in contrast with the degree-1 Coulomb potential.
3. **(Regularity; classical Caputo solution.)** For every \(T>0\), \(u\in AC([0,T])\). There is \(\rho\in L^1(0,\infty)\), \(\rho\ge0\), with
   \[
   u(t)=u_0-\int_0^t\rho(s)\,ds,\qquad \int_0^\infty\rho=u_0,\qquad -u'(t)=\rho(t)\ \text{a.e.},
   \tag{0.4}
   \]
   and \({}^C D_{0+}^{\alpha}u(t)=-u(t)^{p-1}\) for almost every \(t>0\).
4. **(Exact algebraic order, explicit constants.)** With \(\gamma,c_*,C_*\) as in (0.3),
   \[
   c_*\,(1+t)^{-\gamma}\ \le\ u(t)\ \le\ \min\{u_0,\ C_*\,t^{-\gamma}\}\qquad\text{for all }t>0.
   \tag{0.5}
   \]
5. **(Exact identity.)** For almost every \(t>0\),
   \[
   \Gamma(1-\alpha)\,t^{\alpha}\,u(t)^{p-1}
   \;=\;\int_0^t\Bigl(1-\frac{s}{t}\Bigr)^{-\alpha}\rho(s)\,ds
   \;\ge\;u_0-u(t/2).
   \tag{0.6}
   \]
6. **(Sharp lower tail constant.)** With \(C:=\bigl(u_0/\Gamma(1-\alpha)\bigr)^{1/(p-1)}\),
   \[
   \liminf_{t\to\infty}\ t^{\gamma}u(t)\ \ge\ C .
   \tag{0.7}
   \]

All items (1)–(6) of Theorem A are proved completely below (self-contained apart from the archived Definition 0.1). The statement \(\lim_{t\to\infty}t^\gamma u(t)=C\) is **not** claimed as a theorem for general \(p>1\); it is proved for \(p=2\) by the archived Mittag–Leffler result (Proposition 5.1 of `m2`) and is confirmed numerically to high accuracy for a grid of \((\alpha,p)\) (§9, check C5).

### Theorem B (\(\mathbb R^d\), \(d\ge1\))

Let \(d\ge1\), \(p>1\), \(\varphi(u)=|u|_2^p/p\) on \(\mathbb R^d\) and \(u_0\in\mathbb R^d\setminus\{0\}\). Then (0.1) with \(\partial\varphi\) interpreted as the convex subdifferential in \(\mathbb R^d\) has exactly one mild solution, and it is radial:
\[
u(t)=v(t)\,\frac{u_0}{|u_0|},\qquad v \text{ solves the scalar problem with } v(0)=|u_0|.
\]
Consequently \(|u(t)|=v(t)\) obeys (0.5), (0.6), (0.7) with \(u_0\) replaced by \(|u_0|\).

### Corollary C (classification of homogeneous convex potentials on \(\mathbb R\))

Let \(\varphi:\mathbb R\to\mathbb R\) be convex, \(\varphi\not\equiv0\), and homogeneous of degree \(p\ge1\), i.e. \(\varphi(\lambda u)=\lambda^p\varphi(u)\) for \(\lambda\ge0\). Then \(\varphi(u)=c|u|^p/p\) with \(c>0\) (symmetric case) and:

* \(p=1\) (dry Coulomb, \(c=\mu\)): the unique mild solution of (0.1) reaches \(0\) at the finite time \(\tau_\alpha=(\Gamma(1+\alpha)u_0/\mu)^{1/\alpha}\) and is identically \(0\) afterwards (archived Theorem 4.1);
* \(p>1\): Theorem A applies (with \(u^{p-1}\) replaced by \(c\,u^{p-1}\) in (0.2), i.e. \(t^{\gamma}u(t)\) bounded above and below by positive constants and \(C=(u_0/(c\Gamma(1-\alpha)))^{1/(p-1)}\)).

Hence, inside the homogeneous convex family on \(\mathbb R\), finite-time extinction occurs **exactly** in degree \(1\).

---

## 1. Preliminaries and notation

For \(g\in L^1(0,T)\) and \(\beta>0\) we write \((I_0^\beta g)(t)=\Gamma(\beta)^{-1}\int_0^t(t-s)^{\beta-1}g(s)ds\) and we drop the subscript \(0+\). We use throughout the classical facts:

* (semigroup) \(I^\beta I^\gamma g=I^{\beta+\gamma}g\) for \(\beta,\gamma>0\), \(g\in L^1(0,T)\);
* (differentiation) if \(w\in AC([0,T])\) then \((I^{\beta}w)'(t)=I^{\beta}w'(t)\) for a.e. \(t\in(0,T)\) when \(0<\beta<1\) and \(w(0)=0\); more precisely \(I^\beta w=I^{\beta+1}w'\) whenever \(w\in AC\), \(w(0)=0\);
* (Caputo derivative) for \(u\in AC([0,T])\) we write \({}^C D_{0+}^{\alpha}u:=I^{1-\alpha}u'\), i.e. \({}^C D_{0+}^{\alpha}u(t)=\Gamma(1-\alpha)^{-1}\int_0^t(t-s)^{-\alpha}u'(s)\,ds\).

We shall use two elementary estimates for \(g\in L^\infty(0,T)\):
\[
|(I^\alpha g)(t)|\le \|g\|_\infty\,\frac{t^\alpha}{\Gamma(1+\alpha)},\qquad
|(I^\alpha g)(t)-(I^\alpha g)(s)|\le \frac{2\|g\|_\infty}{\Gamma(1+\alpha)}|t-s|^{\alpha}.
\tag{1.1}
\]
The second inequality follows from
\(|(I^\alpha g)(t)-(I^\alpha g)(s)|\le \|g\|_\infty\bigl[\int_s^t(t-r)^{\alpha-1}dr+\int_0^s((s-r)^{\alpha-1}-(t-r)^{\alpha-1})dr\bigr]/\Gamma(\alpha)\) together with \(\int_s^t(t-r)^{\alpha-1}dr=(t-s)^\alpha/\alpha\) and \(\int_0^s[(s-r)^{\alpha-1}-(t-r)^{\alpha-1}]dr=(s^\alpha-t^\alpha+(t-s)^\alpha)/\alpha\le(t-s)^\alpha/\alpha\).

We also record the classical Beta identity: for \(0<\alpha<1\) and \(t>0\),
\[
(I^\alpha(1+\cdot)^{-\alpha})(t)=\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}(1+s)^{-\alpha}\,ds
=\frac1{\Gamma(\alpha)}\int_0^{t/(1+t)}y^{\alpha-1}(1-y)^{-\alpha}dy\ \le\ \Gamma(1-\alpha).
\tag{1.2}
\]
Indeed, with \(u=t-s\) and \(u=(1+t)y\) one has \((1+s)=1+t-u=(1+t)(1-y)\), hence
\((1+s)^{-\alpha}ds=(1+t)^{1-\alpha}(1-y)^{-\alpha}dy\) and \(u^{\alpha-1}du=(1+t)^{\alpha}y^{\alpha-1}dy\); the last integral equals \(B(\alpha,1-\alpha)=\Gamma(\alpha)\Gamma(1-\alpha)\) at \(y=1\).

---

## 2. A kernel-monotone comparison principle

**Lemma 1 (comparison).** Let \(0<\alpha<1\), \(T>0\) and let \(f:\mathbb R\to\mathbb R\) be continuous and nondecreasing.

(a) If \(u,v\in C([0,T])\) satisfy \(u(t)=u(0)-I^\alpha(f\circ u)(t)\) and \(v(t)=v(0)-I^\alpha(f\circ v)(t)\) on \([0,T]\) and \(u(0)\ge v(0)\), then \(u\ge v\) on \([0,T]\).

(b) If \(c\in\mathbb R\), \(w\in C([0,T])\) satisfies \(w(t)=c-I^\alpha(f\circ w)(t)\) and \(\psi\in C([0,T])\) satisfies \(\psi(t)\le c-I^\alpha(f\circ\psi)(t)\) for all \(t\in[0,T]\), then \(\psi\le w\) on \([0,T]\).

*Proof.* (a) follows from (b): take \(c:=u(0)\), \(w:=u\) and \(\psi:=v\), then \(v(t)=v(0)-I^\alpha(f\circ v)(t)\le u(0)-I^\alpha(f\circ v)(t)\).

We prove (b). Assume for contradiction that \(D:=\{t\in[0,T]:\psi(t)>w(t)\}\ne\emptyset\) and let \(t_0:=\inf D\). Since \(\psi(0)\le c=w(0)\) and \(\psi,w\) are continuous, \(t_0>0\), \(\psi(t_0)=w(t_0)\), and \(\psi\le w\) on \([0,t_0]\). Hence \(f(\psi)\le f(w)\) on \([0,t_0]\). Now
\[
w(t_0)=c-I^\alpha(f\circ w)(t_0),\qquad \psi(t_0)\le c-I^\alpha(f\circ\psi)(t_0),
\]
and \(\psi(t_0)=w(t_0)\) together with \(I^\alpha(f\circ\psi)(t_0)\le I^\alpha(f\circ w)(t_0)\) forces
\[
I^\alpha(f\circ\psi)(t_0)=I^\alpha(f\circ w)(t_0).
\tag{2.1}
\]
Let \(t\in D\) be chosen in the first component of \(D\), so \(\psi>w\) on \((t_0,t]\). Then
\[
\psi(t)-w(t)\le -\bigl(I^\alpha(f\circ\psi)(t)-I^\alpha(f\circ w)(t)\bigr)=:-\Delta(t),
\]
so it suffices to show \(\Delta(t)\ge0\). Using (2.1),
\[
\Gamma(\alpha)\,\Delta(t)
=\int_0^{t_0}\!\bigl[(t-s)^{\alpha-1}-(t_0-s)^{\alpha-1}\bigr]\,\bigl(f(\psi)-f(w)\bigr)(s)\,ds
+\int_{t_0}^{t}(t-s)^{\alpha-1}\bigl(f(\psi)-f(w)\bigr)(s)\,ds .
\]
On \([0,t_0]\) we have \(f(\psi)-f(w)\le0\) and \((t-s)^{\alpha-1}-(t_0-s)^{\alpha-1}\le0\) (since \(t-s>t_0-s\) and \(\alpha-1<0\)), so the first integrand is \(\ge0\). On \([t_0,t]\) we have \(\psi\ge w\) and hence \(f(\psi)-f(w)\ge0\). Thus \(\Delta(t)\ge0\), i.e. \(\psi(t)\le w(t)\), contradicting \(t\in D\). \(\square\)

---

## 3. Local existence (Schauder)

**Lemma 2 (local existence).** Let \(0<\alpha<1\), \(p>1\), \(v_0>0\) and \(f(u)=|u|^{p-2}u\). Put \(M:=(2v_0)^{p-1}\) and \(T_0:=(v_0\Gamma(1+\alpha)/M)^{1/\alpha}\). Then there is \(w\in C([0,T_0])\) with \(w(t)=v_0-I^\alpha(f\circ w)(t)\) on \([0,T_0]\).

*Proof.* Let \(L:=2M/\Gamma(1+\alpha)\) and
\[
K:=\bigl\{w\in C([0,T_0]):\ w(0)=v_0,\ \|w\|_\infty\le2v_0,\ |w(t)-w(s)|\le L|t-s|^\alpha\ \forall s,t\bigr\}.
\]
\(K\) is nonempty (the constant function \(v_0\) lies in \(K\)), closed, convex, bounded and — by Arzelà–Ascoli — compact in \(C([0,T_0])\). Define \((Tw)(t):=v_0-I^\alpha(f\circ w)(t)\). For \(w\in K\) we have \(|w|\le2v_0\), hence \(|f\circ w|\le M\), so by (1.1)
\[
|(Tw)(t)-v_0|\le \frac{M\,T_0^\alpha}{\Gamma(1+\alpha)}=v_0,\qquad
|(Tw)(t)-(Tw)(s)|\le L|t-s|^\alpha,
\]
i.e. \(T(K)\subset K\). If \(w_n\to w\) uniformly on \(K\), then \(f\circ w_n\to f\circ w\) uniformly (uniform continuity of \(f\) on \([-2v_0,2v_0]\)), so \(\|Tw_n-Tw\|_\infty\le T_0^\alpha\|f\circ w_n-f\circ w\|_\infty/\Gamma(1+\alpha)\to0\): \(T\) is continuous. Schauder's fixed-point theorem yields \(w=Tw\). \(\square\)

**Lemma 3 (local existence after a given time, inhomogeneous).** Let \(T_1\ge0\), \(G\in C([T_1,T_1+1])\), \(G(T_1)=v\in(0,u_0]\), and \(|G(t)-G(s)|\le L_G|t-s|\). Then there exists \(\tau\in(0,1]\) such that the equation
\[
w(t)=G(t)-\frac1{\Gamma(\alpha)}\int_{T_1}^{t}(t-s)^{\alpha-1}f(w(s))\,ds,\qquad t\in[T_1,T_1+\tau],
\tag{3.1}
\]
has a solution \(w\in C([T_1,T_1+\tau])\).

*Proof.* Choose \(\tau\in(0,1]\) so small that \(L_G\tau+M\tau^\alpha/\Gamma(1+\alpha)\le u_0/2\), where \(M:=(2u_0)^{p-1}\), and set \(\rho:=M\tau^\alpha/\Gamma(1+\alpha)\), \(L:=2M/\Gamma(1+\alpha)\),
\[
K':=\bigl\{w\in C([T_1,T_1+\tau]): |w(t)-G(t)|\le\rho,\ |(w-G)(t)-(w-G)(s)|\le L|t-s|^\alpha\bigr\}.
\]
For \(w\in K'\) and \(t\in[T_1,T_1+\tau]\) we have \(|w(t)|\le|G(T_1)|+L_G\tau+\rho\le u_0+u_0/2\le2u_0\), so \(|f\circ w|\le M\). The map \((Tw)(t):=G(t)-\Gamma(\alpha)^{-1}\int_{T_1}^t(t-s)^{\alpha-1}f(w(s))ds\) therefore maps \(K'\) into \(K'\) (the Hölder estimate is (1.1) centred at \(T_1\)), is continuous in the sup norm, and \(K'\) is compact and convex; Schauder's theorem gives \(w=Tw\). \(\square\)

---

## 4. The explicit positive subsolution

**Lemma 4.** With \(\gamma=\alpha/(p-1)\) and \(c_*\) as in (0.3), the function \(\psi(t):=c_*(1+t)^{-\gamma}\) satisfies
\[
\psi(t)\ \le\ u_0-I^\alpha(\psi^{p-1})(t)\qquad\text{for all }t\ge0.
\tag{4.1}
\]

*Proof.* We have \(\psi^{p-1}=c_*^{p-1}(1+\cdot)^{-\gamma(p-1)}=c_*^{p-1}(1+\cdot)^{-\alpha}\) and \(\psi(t)\le c_*\). By (1.2),
\[
I^\alpha(\psi^{p-1})(t)=c_*^{p-1}\bigl(I^\alpha(1+\cdot)^{-\alpha}\bigr)(t)\le c_*^{p-1}\Gamma(1-\alpha).
\]
Hence \(\psi(t)+I^\alpha(\psi^{p-1})(t)\le c_*+c_*^{p-1}\Gamma(1-\alpha)\le\frac{u_0}{2}+\frac{u_0}{2}=u_0\), because \(c_*\le u_0/2\) and \(c_*\le\bigl(u_0/(2\Gamma(1-\alpha))\bigr)^{1/(p-1)}\). \(\square\)

---

## 5. Well-posedness for the power potential: proof of Theorem A (1)–(3)

Throughout this section \(f(u)=|u|^{p-2}u\), \(p>1\), \(u_0>0\).

### 5.1 Global existence

By Lemma 2 a solution exists on some interval \([0,T_0]\). Let \(T^\ast:=\sup\{T>0: \text{a solution exists on }[0,T]\}\in(0,\infty]\).

On any interval \([0,T]\), \(T<T^\ast\), on which a solution \(u\) exists:

* \(u\ge0\): the function \(v\equiv0\) is a solution (as \(f(0)=0\)) with \(v(0)=0\le u_0=u(0)\); Lemma 1(a) gives \(u\ge v=0\).
* \(u\le u_0\): since \(f(u)\ge0\) we get \(u=u_0-I^\alpha(f\circ u)\le u_0\).
* \(u(t)>0\) for all \(t\in[0,T]\): \(u\ge\psi>0\) by (4.1) and Lemma 1(b) (with \(c=u_0\)).
* (1.1) with \(g=f\circ u\), \(\|g\|_\infty\le u_0^{p-1}\) gives \(|u(t)-u(s)|\le 2u_0^{p-1}|t-s|^\alpha/\Gamma(1+\alpha)\).

Suppose \(T^\ast<\infty\). Then \(u\) has a limit \(u(T^\ast)=\lim_{t\uparrow T^\ast}u(t)\in[\psi(T^\ast),u_0]\), so \(u(T^\ast)=:v\in(0,u_0]\). Moreover, for \(t\ge T^\ast\) the Volterra identity (0.2) reads
\[
u(t)=G(t)-\frac1{\Gamma(\alpha)}\int_{T^\ast}^{t}(t-s)^{\alpha-1}f(u(s))\,ds,
\qquad G(t):=u_0-\frac1{\Gamma(\alpha)}\int_0^{T^\ast}(t-s)^{\alpha-1}f(u(s))\,ds .
\]
\(G\) is \(C^1\) on \([T^\ast,T^\ast+1]\) with \(G(T^\ast)=u(T^\ast)=v\), and for \(t\ge T^\ast\)
\[
G'(t)=\frac{1-\alpha}{\Gamma(\alpha)}\int_0^{T^\ast}(t-s)^{\alpha-2}f(u(s))\,ds,\qquad
|G'(t)|\le\frac{u_0^{p-1}}{\Gamma(\alpha)}\int_0^{T^\ast}(t-s)^{\alpha-2}ds\le\frac{u_0^{p-1}(T^\ast)^{\alpha-1}}{\Gamma(\alpha)}=:L_G,
\]
so \(|G(t)-G(s)|\le L_G|t-s|\) for \(s,t\in[T^\ast,T^\ast+1]\). By Lemma 3 there is \(\tau>0\) and \(w\in C([T^\ast,T^\ast+\tau])\) solving (3.1); concatenating \(u\) and \(w\) (i.e. defining \(\tilde u=u\) on \([0,T^\ast]\) and \(\tilde u=w\) on \([T^\ast,T^\ast+\tau]\)) gives, for \(t\in[T^\ast,T^\ast+\tau]\),
\[
u_0-I^\alpha(f\circ\tilde u)(t)=G(t)-\frac1{\Gamma(\alpha)}\int_{T^\ast}^{t}(t-s)^{\alpha-1}f(w(s))\,ds=w(t)=\tilde u(t),
\]
so \(\tilde u\) is a mild solution on \([0,T^\ast+\tau]\), contradicting the definition of \(T^\ast\). Hence \(T^\ast=\infty\).

### 5.2 Uniqueness

If \(u,v\in C([0,T])\) are two mild solutions with \(u(0)=v(0)=u_0\), Lemma 1(a) applied twice gives \(u\ge v\) and \(v\ge u\).

### 5.3 Monotonicity

We claim \(u(t+h)\le u(t)\) for all \(t\ge0\), \(h>0\).

First note that the global-existence argument above (Lemma 2, the comparison Lemma 1(a) with \(0\), and the subsolution \(\psi\)) applies verbatim to **any** initial value \(v_0\in(0,u_0]\): the solution \(w\) of \(w(t)=v_0-I^\alpha(f\circ w)(t)\) is global, with \(\psi_{v_0}\le w\le v_0\), where \(\psi_{v_0}\) is Lemma 4 with \(u_0\) replaced by \(v_0\). In particular, for \(h>0\) there is a global solution \(w_h\) with \(w_h(0)=u(h)\).

Fix \(h>0\) and \(t\ge0\). Put \(v(t):=u(t+h)\). Then
\[
u(t+h)=u_0-\frac1{\Gamma(\alpha)}\Bigl[\int_h^{t+h}(t+h-s)^{\alpha-1}f(u(s))\,ds+\int_0^{h}(t+h-s)^{\alpha-1}f(u(s))\,ds\Bigr];
\]
substituting \(s=\sigma+h\) in the first integral yields \(u(t+h)=u_0-I^\alpha(f\circ v)(t)-\frac1{\Gamma(\alpha)}\int_0^h(t+h-s)^{\alpha-1}f(u(s))\,ds\). Since \(f\circ u\ge0\) and \((t+h-s)^{\alpha-1}\le(h-s)^{\alpha-1}\) on \((0,h)\),
\[
\frac1{\Gamma(\alpha)}\int_0^{h}(t+h-s)^{\alpha-1}f(u(s))\,ds\ \ge\ \frac1{\Gamma(\alpha)}\int_0^{h}(h-s)^{\alpha-1}f(u(s))\,ds=u_0-u(h).
\]
Therefore
\[
v(t)=u(t+h)\ \le\ u(h)-I^\alpha(f\circ v)(t)\qquad\text{for all }t\ge0.
\tag{5.1}
\]
By Lemma 1(b) with \(\psi=v\), \(c=u(h)\) and \(w=w_h\) (compare (5.1) with \(w_h(t)=u(h)-I^\alpha(f\circ w_h)(t)\)) we get \(v\le w_h\), i.e. \(u(t+h)\le w_h(t)\). On the other hand \(w_h\) and \(u\) are both mild solutions and \(w_h(0)=u(h)\le u_0=u(0)\), so Lemma 1(a) gives \(w_h\le u\). Hence \(u(t+h)\le u(t)\). \(\square\)

### 5.4 Limit at infinity

By monotonicity and \(u\ge0\), \(L:=\lim_{t\to\infty}u(t)\ge0\) exists. If \(L>0\), then \(f(u(t))\ge(L/2)^{p-1}\) for \(t\ge t_1\), so for \(t>t_1+1\)
\[
u_0-u(t)=I^\alpha(f\circ u)(t)\ \ge\ \frac{(L/2)^{p-1}}{\Gamma(\alpha)}\int_{t_1}^{t}(t-s)^{\alpha-1}ds=\frac{(L/2)^{p-1}(t-t_1)^\alpha}{\Gamma(1+\alpha)}\longrightarrow\infty,
\]
contradicting \(u_0-u(t)\le u_0\). Hence \(L=0\). This proves Theorem A (1),(2).

---

## 6. Absolute continuity, the measure identity and the exact order

**Lemma 5 (layer cake; \(I^\alpha\) of a decreasing function is absolutely continuous).** Let \(g\in C([0,\infty))\) be nonincreasing and nonnegative with \(g(t)\to0\). Let \(\mu:=-dg\) be the Stieltjes measure of \(g\) on \((0,\infty)\); it is finite and nonatomic and satisfies \(\mu((s,\infty))=g(s)\) and \(\mu((0,\infty))=g(0)\). Then for every \(T>0\) the function \(F:=I^\alpha g\) satisfies \(F(0)=0\), \(F\in AC([0,T])\), and
\[
F(t)=\frac1{\Gamma(1+\alpha)}\int_{(0,\infty)}h_\tau(t)\,\mu(d\tau),\qquad
h_\tau(t):=t^\alpha-(t-\tau)_+^\alpha,\qquad (t-\tau)_+:=\max\{t-\tau,0\},
\tag{5.1}
\]
and for all \(0\le a<b\)
\[
F(b)-F(a)=\int_a^bH(t)\,dt,\qquad
H(t):=\frac1{\Gamma(1+\alpha)}\int_{(0,\infty)}h_\tau'(t)\,\mu(d\tau)\in L^1(0,T),
\tag{5.2}
\]
where
\[
h_\tau'(t)=\alpha\bigl[t^{\alpha-1}-(t-\tau)_+^{\alpha-1}\bigr]\qquad\bigl((0)_+^{\alpha-1}:=0\bigr).
\]
No sign is claimed for \(H\), and none holds in general: for \(t<\tau\) one has \(h_\tau'(t)=\alpha t^{\alpha-1}>0\), whereas for \(t>\tau\)
\[
h_\tau'(t)=\alpha\bigl[t^{\alpha-1}-(t-\tau)^{\alpha-1}\bigr]<0
\]
because \(r\mapsto r^{\alpha-1}\) is **decreasing** on \((0,\infty)\) (as \(\alpha-1<0\)). Accordingly \(I^\alpha g\) need not be nondecreasing (Remark 5.1).

*Proof.* (i) *Representation (5.1).* Since \(g(s)=\mu((s,\infty))\) and the integrand is nonnegative, Tonelli's theorem gives
\[
F(t)=\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}\mu((s,\infty))\,ds
=\frac1{\Gamma(\alpha)}\int_{(0,\infty)}\!\int_0^{\min(t,\tau)}(t-s)^{\alpha-1}ds\,\mu(d\tau)
=\frac1{\Gamma(1+\alpha)}\int_{(0,\infty)}h_\tau(t)\,\mu(d\tau)
\]
(the value is finite because \(\int_0^t(t-s)^{\alpha-1}g(s)ds\le g(0)t^\alpha/\alpha\)).

(ii) *Bounds for \(h_\tau\) and \(h_\tau'\).* Fix \(0<\tau<\infty\). Then \(h_\tau\in AC_{\rm loc}[0,\infty)\), \(h_\tau(0)=0\), \(h_\tau(\tau)=\tau^\alpha\), \(h_\tau(\infty)=0\), and \(h_\tau\) is increasing on \((0,\tau)\) and decreasing on \((\tau,\infty)\); hence \(0\le h_\tau\le\tau^\alpha\) and, for every \(T>0\),
\[
\int_0^T|h_\tau'(t)|\,dt\le2\tau^\alpha .
\tag{5.3}
\]
Indeed, if \(T\le\tau\) the left side equals \(h_\tau(T)\le\tau^\alpha\), while if \(T>\tau\) it equals \(\bigl(h_\tau(\tau)-h_\tau(0)\bigr)+\bigl(h_\tau(\tau)-h_\tau(T)\bigr)\le2\tau^\alpha\).
If moreover \(\tau>2T\) and \(0\le t\le T\), then \((t-\tau)_+=0\) and \(0\le(\tau-t)^{\alpha-1}\le(\tau/2)^{\alpha-1}=2^{1-\alpha}\tau^{\alpha-1}\), so
\[
|h_\tau'(t)|\le\alpha t^{\alpha-1}+\alpha2^{1-\alpha}\tau^{\alpha-1},
\qquad
\int_0^T|h_\tau'(t)|\,dt\le T^\alpha+\alpha2^{1-\alpha}T\,\tau^{\alpha-1}.
\tag{5.4}
\]

(iii) *Local integrability of the majorant.* Let \(0<a<b=:T\). By (5.3), (5.4) and Tonelli (all integrands are nonnegative),
\[
\int_a^b\!\!\int_{(0,\infty)}|h_\tau'(t)|\,\mu(d\tau)\,dt
\le 2(2T)^\alpha\mu((0,2T])+T^\alpha\mu((2T,\infty))
+\alpha2^{1-\alpha}T\int_{(2T,\infty)}\tau^{\alpha-1}\,\mu(d\tau).
\]
The first two terms are finite because \(\mu\) is finite. For the last one, integration by parts for the nonincreasing \(g\) with \(g(\infty)=0\) gives, for \(R>2T\),
\[
\int_{(2T,R]}\tau^{\alpha-1}\mu(d\tau)=-\int_{(2T,R]}\tau^{\alpha-1}\,dg(\tau)
=(2T)^{\alpha-1}g(2T)-R^{\alpha-1}g(R)-(1-\alpha)\int_{2T}^R\tau^{\alpha-2}g(\tau)\,d\tau
\le (2T)^{\alpha-1}g(0),
\]
so \(\int_{(2T,\infty)}\tau^{\alpha-1}\mu(d\tau)<\infty\). Hence the double integral is finite.

(iv) *Conclusion.* The same bound with \(a=0\) shows \(\int_0^b\int_{(0,\infty)}|h_\tau'(t)|\mu(d\tau)dt<\infty\). Therefore Fubini's theorem applies to \(h_\tau(b)-h_\tau(a)=\int_a^b h_\tau'(t)dt\) and yields, for \(0\le a<b\),
\[
F(b)-F(a)=\frac1{\Gamma(1+\alpha)}\int_{(0,\infty)}\int_a^b h_\tau'(t)\,dt\,\mu(d\tau)=\int_a^bH(t)\,dt,
\]
with \(H\in L^1(0,b)\). Hence \(F\in AC([0,T])\) and \(F'=H\) a.e. \(\square\)

**Remark 5.1 (\(I^\alpha g\) is not nondecreasing in general).** Lemma 5 asserts absolute continuity only, and this is sharp: for \(g(t)=e^{-t}\),
\[
(I^\alpha g)(t)=\frac{e^{-t}}{\Gamma(\alpha)}\int_0^t w^{\alpha-1}e^{w}\,dw=O(t^{\alpha-1})\to0\qquad(t\to\infty),
\]
while \((I^\alpha g)(0)=0\) and \(I^\alpha g>0\); so \(I^\alpha g\) first increases and then decreases. For \(\alpha=1/2\) its values at \(t=0.1,\,0.5,\,1,\,2,\,5\) are \(0.333961,\,0.578290,\,0.607158,\,0.510637,\,0.291939\). Likewise, if \(g\ge0\) is continuous and nonincreasing with \(g(s)=0\) for \(s\ge1\) and \(g\not\equiv0\), then (5.2) gives \(F'(t)=\frac{\alpha-1}{\Gamma(\alpha)}\int_0^1(t-s)^{\alpha-2}g(s)\,ds<0\) for every \(t>1\), so \(I^\alpha g\) is strictly decreasing on \((1,\infty)\). This is why the positivity of \(\rho\) in §6.1 is deduced from the monotonicity of \(u\) proved independently in §5.3, and not from Lemma 5. \(\square\)

**Lemma 6.** In the situation of Lemma 5 we have, for almost every \(t>0\),
\[
g(t)=\bigl(I^{1-\alpha}F'\bigr)(t)=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}F'(s)\,ds .
\tag{6.1}
\]

*Proof.* By Lemma 5, \(F(s)=\int_0^sF'(r)dr\) with \(F'\in L^1(0,T)\); by Tonelli (the integrand is absolutely integrable),
\[
(I^{1-\alpha}F)(t)=\frac1{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}\!\!\int_0^sF'(r)\,dr\,ds
=\frac1{\Gamma(1-\alpha)}\int_0^tF'(r)\frac{(t-r)^{1-\alpha}}{1-\alpha}\,dr=(I^{2-\alpha}F')(t).
\]
Since \(I^{2-\alpha}F'=I^1(I^{1-\alpha}F')\) and \(I^{1-\alpha}F'\in L^1(0,T)\) (as \(\int_0^t(t-s)^{-\alpha}|F'(s)|ds\le t^{1-\alpha}\|F'\|_1/(1-\alpha)\)), the derivative of \(I^{1-\alpha}F\) equals \(I^{1-\alpha}F'\) a.e. On the other hand, by the semigroup law and \(F=I^\alpha g\),
\[
I^{1-\alpha}F=I^{1-\alpha}I^\alpha g=I^1g=\int_0^t g(s)\,ds,
\]
whose derivative is the continuous function \(g\). Hence \(I^{1-\alpha}F'=g\) a.e. \(\square\)

### 6.1 Proof of Theorem A (3), (5)

Let \(u\) be the solution of Theorem A (1),(2). Then \(g:=u^{p-1}\) is continuous, nonincreasing and nonnegative, and \(u_0-u=I^\alpha g\). Lemma 5 gives \(F:=u_0-u\in AC([0,T])\) with \(F(0)=0\). By the monotonicity of \(u\) established independently in §5.3, \(F=u_0-u\) is nondecreasing; hence its a.e.-derivative \(\rho:=F'\) satisfies \(\rho\ge0\) a.e. (an absolutely continuous nondecreasing function has a nonnegative derivative a.e.). Then \(\rho\in L^1(0,\infty)\), \(\int_0^t\rho=u_0-u(t)\) and \(\int_0^\infty\rho=u_0\). Since \(u=u_0-\int_0^t\rho\), \(u\in AC([0,T])\) and \(u'=-\rho\) a.e. Moreover, by Lemma 6, \(g(t)=I^{1-\alpha}\rho(t)\) a.e., i.e. \({}^C D_{0+}^{\alpha}u(t)=I^{1-\alpha}u'(t)=-g(t)=-u(t)^{p-1}\) a.e. This proves (3). Multiplying (6.1) by \(t^\alpha\) and using \(t^\alpha(t-s)^{-\alpha}=(1-s/t)^{-\alpha}\) gives (0.6); the inequality in (0.6) follows from \((1-s/t)^{-\alpha}\ge1\) on \(0<s<t/2\) and \(\int_0^{t/2}\rho=u_0-u(t/2)\ge0\). \(\square\)

### 6.2 Proof of Theorem A (4), (6)

*(a) Upper bound.* Since \(g=u^{p-1}\) is nonincreasing, \(g(s)\ge g(t)\) on \(0<s<t\), hence
\[
u_0-u(t)=I^\alpha g(t)\ge g(t)\frac{t^\alpha}{\Gamma(1+\alpha)}=u(t)^{p-1}\frac{t^\alpha}{\Gamma(1+\alpha)} .
\]
As \(u_0-u(t)\le u_0\), this gives \(u(t)^{p-1}\le u_0\Gamma(1+\alpha)t^{-\alpha}\), i.e. \(u(t)\le C_*t^{-\gamma}\) with \(C_*=(u_0\Gamma(1+\alpha))^{1/(p-1)}\). Together with \(u(t)\le u_0\) this is the upper bound in (0.5).

*(b) Lower bound.* Combining (0.6) with the upper bound at time \(t/2\) gives \(u_0-u(t/2)\to u_0\), so for large \(t\) the right side of (0.6) tends to \(u_0\). Precisely, for all \(t>0\)
\[
u(t)^{p-1}\ \ge\ \frac{u_0-u(t/2)}{\Gamma(1-\alpha)\,t^\alpha},
\tag{6.2}
\]
and \(u(t/2)\le C_*(t/2)^{-\gamma}\to0\). Globally, the subsolution estimate \(u\ge\psi=c_*(1+t)^{-\gamma}\) from Lemma 4 and Lemma 1(b) gives the lower bound in (0.5).

*(c) Sharp lower tail constant.* Taking the \(\frac1{p-1}\)-th power in (6.2) and multiplying by \(t^\gamma\),
\[
t^\gamma u(t)\ \ge\ \Bigl(\frac{u_0-u(t/2)}{\Gamma(1-\alpha)}\Bigr)^{\frac1{p-1}}\ \xrightarrow[t\to\infty]{}\ \Bigl(\frac{u_0}{\Gamma(1-\alpha)}\Bigr)^{\frac1{p-1}}=C,
\]
using \(u(t/2)\to0\). This is (0.7). \(\square\)

**Remark 6.1 (the exact prefactor).** The archived Proposition 5.1 (\(p=2\)) gives \(u(t)=u_0E_\alpha(-t^\alpha)\sim \frac{u_0}{\Gamma(1-\alpha)}t^{-\alpha}\), which is exactly (0.7) for \(p=2\) with equality in the limit. The numerical checks (§9) show that in fact \(t^{\gamma}u(t)\to C\) for all tested \((\alpha,p)\), i.e. the lower bound (0.7) is expected to be sharp; no proof of the matching upper limsup is claimed here.

**Remark 6.2 (why the naive "history term" computation is not enough).** From (6.1), \(\Gamma(1-\alpha)t^\alpha g(t)=\int_0^t(1-s/t)^{-\alpha}\rho(s)ds\). Since \((1-s/t)^{-\alpha}\ge1\) the contribution of \([0,t/2]\) is at least \(u_0-u(t/2)\to u_0\), which yields (0.7). An upper bound with the same constant would require controlling the *recent-past* contribution \(\int_{t/2}^t(1-s/t)^{-\alpha}\rho(s)ds\), which the available a priori bounds (monotonicity, \(\rho\in L^1\), \(u\asymp t^{-\gamma}\)) do not control. This is the precise point where the present proof stops.

---

## 7. The \(\mathbb R^d\) statement: proof of Theorem B

Let \(d\ge1\), \(\varphi(u)=|u|_2^p/p\), so \(\partial\varphi(u)=\{|u|^{p-2}u\}\) (the gradient of a convex \(C^1\) function). Let \(u_0\in\mathbb R^d\setminus\{0\}\), \(v_0:=|u_0|\), \(e:=u_0/v_0\), and let \(v\) be the scalar solution of Theorem A with initial value \(v_0\). Define \(u(t):=v(t)e\). Since \(|u(t)|=v(t)\) and \(|u|^{p-2}u=v^{p-1}e\), the scalar identity \(v=v_0-I^\alpha(v^{p-1})\) gives \(u=u_0-I^\alpha(|u|^{p-2}u)\): \(u\) is a mild solution.

For uniqueness, let \(u_1,u_2\in C([0,T];\mathbb R^d)\) be two mild solutions and \(z:=|u_1|^{p-2}u_1-|u_2|^{p-2}u_2\). Both \(u_i\) are continuous, hence bounded on \([0,T]\), so \(z\in L^\infty(0,T;\mathbb R^d)\subset L^2(0,T;\mathbb R^d)\). We have \(u_1-u_2=-I^\alpha z\). Now
\[
0\ \le\ \int_0^T\langle z,u_1-u_2\rangle\,dt
=-\int_0^T\langle z,I^\alpha z\rangle\,dt\ \le\ 0 .
\tag{7.1}
\]
The first inequality is the monotonicity of \(\partial\varphi=\nabla\varphi\) for the convex \(C^1\) function \(\varphi\): \(\langle|a|^{p-2}a-|b|^{p-2}b,a-b\rangle\ge0\). The second is the archived strict positivity lemma (Lemma 1.1 of `m2` of swarm `smy3a7b4s`): for \(z\in L^2(0,T;\mathbb R^d)\) extended by \(0\),
\[
\int_0^T\langle z,I^\alpha z\rangle\,dt=\frac{\cos(\pi\alpha/2)}{2\pi}\int_{\mathbb R}|\tau|^{-\alpha}|\widehat z(\tau)|^2\,d\tau\ \ge0,
\]
with equality iff \(z=0\). Hence both inequalities in (7.1) are equalities, \(z=0\) a.e., and \(u_1-u_2=-I^\alpha0=0\). This proves Theorem B. \(\square\)

---

## 8. Classification: proof of Corollary C and remarks

Let \(\varphi:\mathbb R\to\mathbb R\) be convex, \(\varphi\not\equiv0\), homogeneous of degree \(p\ge1\) (\(\varphi(\lambda u)=\lambda^p\varphi(u)\), \(\lambda\ge0\)). For \(u>0\), \(\varphi(u)=\varphi(1)u^p=:cu^p\) and for \(u<0\), \(\varphi(u)=c_-|u|^p\). Convexity and homogeneity force \(p\ge1\) (for \(0<p<1\), \(u\mapsto|u|^p\) is concave), \(c>0\), and in the symmetric case \(c_-=c\).

* If \(p=1\): \(\varphi(u)=\mu|u|\) with \(\mu=c>0\). Then \(\partial\varphi=\mu\,\mathrm{Sign}\) is the dry Coulomb graph and the archived Theorem 4.1 gives the unique mild solution
  \(u(t)=(u_0-\mu t^\alpha/\Gamma(1+\alpha))_+\), which vanishes for all \(t\ge\tau_\alpha=(\Gamma(1+\alpha)u_0/\mu)^{1/\alpha}\): **finite-time extinction**.
* If \(p>1\): \(\varphi(u)=c|u|^p/p\) (symmetric case), \(\partial\varphi(u)=c|u|^{p-2}u\). For \(u_0>0\) the solution stays positive (Theorem A (2)), so the equation is \({}^C D_{0+}^{\alpha}u+c\,u^{p-1}=0\). Rescaling \(\tilde u(t):=c^{-1/(p-2)}u(t)\) for \(p\ne2\) (and \(\tilde u=u\) for \(p=2\)) reduces to the case of Theorem A (for \(p=2\) directly). Equivalently, the proofs of §§5–6 go through with \(f(u)=c|u|^{p-2}u\): the constants become \(c_*=\min\{u_0/2,(u_0/(2c\Gamma(1-\alpha)))^{1/(p-1)}\}\), \(C_*=(u_0\Gamma(1+\alpha)/c)^{1/(p-1)}\), and (0.7) becomes \(\liminf t^\gamma u(t)\ge\bigl(u_0/(c\Gamma(1-\alpha))\bigr)^{1/(p-1)}\).

This proves Corollary C. \(\square\)

**Remark 8.1 (asymmetric homogeneous potentials).** If \(\varphi(u)=c_+|u|^p/p\) for \(u\ge0\) and \(c_-|u|^p/p\) for \(u<0\) with \(c_\pm>0\) and \(p>1\), then for \(u_0>0\) the solution of (0.1) remains positive and solves \({}^C D^\alpha u+c_+u^{p-1}=0\); the previous paragraph applies with \(c=c_+\). For \(p=1\) and \(u_0>0\) one verifies directly that \(u(t)=(u_0-c_+t^\alpha/\Gamma(1+\alpha))_+\) solves the inclusion: before the zero the subdifferential is the singleton \(\{c_+\}\), and after it \({}^C D^\alpha u=-c_+\theta(t)\) with \(\theta(t)\in(0,1)\) (the archived incomplete-beta profile), which belongs to \(\partial\varphi(0)=[-c_-,c_+]\). So the dichotomy (extinction iff degree \(1\)) persists.

**Remark 8.2 (consistency checks).**
(i) \(p=2\): Theorem A (4) gives \(c_*(1+t)^{-\alpha}\le u\le\min\{u_0,C_*t^{-\alpha}\}\) with \(C_*=(u_0\Gamma(1+\alpha))^{1/(p-1)}=\Gamma(1+\alpha)u_0\); the exact solution \(u_0E_\alpha(-t^\alpha)\) has \(t^\alpha u\to u_0/\Gamma(1-\alpha)\) (archived Proposition 5.1), which lies in the same window because \(\Gamma(1+\alpha)\Gamma(1-\alpha)=\pi\alpha/\sin(\pi\alpha)>1\). (ii) The exponent \(\gamma(p)=\alpha/(p-1)\) is strictly decreasing in \(p\), \(\gamma(2)=\alpha\), and \(\gamma(p)\to\infty\) as \(p\downarrow1\): the algebraic tail becomes "infinitely steep" at the Coulomb degree \(1\), consistently with finite-time extinction. (iii) The convergence is not uniform in \(\alpha\uparrow1\): the archived order-limit Theorem 7.1 gives uniform convergence on compact time intervals to the integer-order inclusion, where the tail is \(u\sim((p-2)c\,t)^{-1/(p-2)}\) (with exponential decay for \(p=2\)), whereas at \(\alpha=1\) the constant \(C=(u_0/\Gamma(1-\alpha))^{1/(p-1)}\) degenerates to \(0\) because \(\Gamma(1-\alpha)\to\infty\). So the asymptotic regime \(t\to\infty\) and the limit \(\alpha\uparrow1\) do not commute.

---

## 9. What is new, what is archived, and verification

**Archived inputs (not reproved here; swarm `smy3a7b4s`, member `m2`).** Definition 0.1 (mild solution); Lemma 1.1 (strict positivity of \(\int\langle z,I^\alpha z\rangle\)); Theorem 2.1/2.2/2.3 (well-posedness for bounded convex potentials); Theorem 4.1 (exact Coulomb extinction and the incomplete-beta static friction profile); Proposition 5.1 (Mittag–Leffler tail for the quadratic potential); Theorem 7.1 (order limit \(\alpha\uparrow1\)).

**Proved here.** Lemmas 1–6, Theorem A (1)–(6), Theorem B, Corollary C, Remarks 6.1, 6.2, 8.1, 8.2. In particular: global existence, positivity, monotonicity and the absence of finite-time extinction for the *unbounded* subdifferential \(\partial\varphi_p\), \(p>1\); \(AC\)-regularity and validity of the classical Caputo equation; the exact identity (0.6); the explicit two-sided order bounds (0.5) with constants (0.3); the sharp lower tail constant (0.7); the radial reduction and uniqueness in \(\mathbb R^d\) for unbounded \(\partial\varphi_p\); the classification of homogeneous convex potentials.

**Not established here (explicitly left open).** (i) The matching upper half of (0.7), i.e. \(\limsup t^\gamma u(t)\le C\) for \(p\ne2\) (numerically true, see below). (ii) Existence for general lower-semicontinuous convex potentials with polynomial growth other than the homogeneous power \(\varphi_p\) (uniqueness in \(\mathbb R^d\) holds for any continuous monotone polynomial-growth nonlinearity by the argument of §7, since solutions are automatically bounded). (iii) Forcing \(f\not\equiv0\), and the moving-set sweeping problem.

**Verification script** `verify.py` (deterministic; output saved in `verify_output.txt`, ending with `ALL CHECKS PASSED`). It checks:

* **C1** the Beta bound (1.2) used in Lemma 4, on a grid of \(\alpha,t\);
* **C2** the L1 scheme used for all numerical statements against the exact solutions \(E_{1/2}(-t^{1/2})=e^t\mathrm{erfc}(\sqrt t)\) and \(E_{0.7}(-t^{0.7})\) (relative errors \(9.3\cdot10^{-5}\), \(9.9\cdot10^{-5}\)), plus mesh refinement;
* **C3** the identity (6.1) to 30 digits on the exact Mittag–Leffler solution (\(\alpha=1/2,p=2\)): relative residual \(2.5\cdot10^{-29}\);
* **C4** on 10 pairs \((\alpha,p)\) (\(\alpha\in\{0.3,0.5,0.6,0.8\}\), \(p\in\{1.2,1.5,2,3,4\}\)): positivity, monotonicity, \(u\le u_0\); the explicit subsolution bound and the two-sided order bounds (0.5); the semigroup identity \(I^{1-\alpha}(u_0-u)=I^1(u^{p-1})\); and the sharp lower bound in (0.6), i.e. \(\Gamma(1-\alpha)t^\alpha u^{p-1}\ge u_0-u(t/2)\);
* **C5–C7** (numerical observation, not a theorem): \(t^\gamma u(t)\to(u_0/\Gamma(1-\alpha))^{1/(p-1)}\), the log-log slope of \(u\) agreeing with \(-\gamma\), and the relative-error decay \(\asymp t^{-\delta}\), \(\delta=\min\{\gamma,1\}\);
* **C8** the \(\mathbb R^d\) facts used in Theorem B (monotonicity of \(a\mapsto|a|^{p-2}a\), radial identity);
* **C9** the exponent facts of Remark 8.2;
* **C10** the corrected Lemma 5: on \(g=e^{-t}\) and \(g=(1+t)^{-0.3}\) (\(\alpha=1/2\)) it checks (i) that \(I^\alpha g\) is **not** monotone in general and (ii) that the layer-cake derivative formula (5.2) reproduces \(F=I^\alpha g\): \(|F'(1)-H(1)|=7\cdot10^{-14}\) and \(\bigl|\int_a^bH-\bigl(F(b)-F(a)\bigr)\bigr|\le3.5\cdot10^{-15}\) (thus confirming that the proof of Lemma 5 no longer uses any sign of \(H\)).

All checks are deterministic and use fixed grids only.
