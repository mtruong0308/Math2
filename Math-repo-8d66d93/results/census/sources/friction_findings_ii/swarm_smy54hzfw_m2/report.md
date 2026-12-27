# Nonlinear compositions and bidegree restoration for fractional kernels

**Member:** m2 (swarm `smy54hzfw`), direction d9 (FR3).
**Scope.** This report settles the open question of Part I of the friction findings volume on nonlinear compositions of rate-independent hysteresis or pointwise homogeneous laws with fractional hereditary kernels, and in particular whether a nonlinear composition can restore bidegree \((0,0)\). All numbered statements are proved here from the definitions in §1, except where an accepted result of the prior friction volume is explicitly quoted. No literature-priority claim is made.

## 0. Main results

Let \(h_\gamma(t)=t^{\gamma-1}/\Gamma(\gamma)\) for \(\gamma>0\) and let \(K_\gamma(v)=\kappa(h_\gamma*v)\) be the fractional hereditary power kernel, \(\kappa\ne0\). Let \(N_p(s)=\operatorname{sgn}(s)|s|^p\) for \(p>0\) and let \(N_0=\operatorname{Sign}\) (single-valued sign away from \(0\), or the maximal-monotone interval \([-1,1]\) at \(0\)).

1. **Exact composition law (Lemma 1.1).** If \(F\) has bidegree \((m_1,d_1)\) and \(G\) has bidegree \((m_2,d_2)\), then \(G\circ F\) has bidegree
   \[
   (m_1m_2,\; d_1m_2+d_2).
   \]
2. **Pointwise compositions (Theorem 2.1).** For every \(\gamma>0\) and \(p\ge0\),
   \[
   N_p\circ K_\gamma \ \text{has bidegree}\ (p,p\gamma),
   \qquad
   K_\gamma\circ N_p \ \text{has bidegree}\ (p,\gamma).
   \]
   In particular, the answer to the algebraic restoration question is **yes**:
   \[
   \operatorname{Sign}\circ K_\gamma \quad\text{has bidegree }(0,0),
   \qquad\text{whereas}\qquad
   K_\gamma\circ\operatorname{Sign}\ \text{has }(0,\gamma).
   \]
   The second identity recovers the prior fractional-filtering example Proposition 7.1 of the friction volume. More generally, for any nonzero linear convolution kernel with a time-scale degree \(d\), the corresponding bidegrees are \((p,pd)\) and \((p,d)\); a non-power kernel has no time degree, and for \(p>0\) neither composition has one (Lemma 1.4, Corollary 2.5).
3. **Finite-word classification (Theorem 2.3).** In any finite composition of nonzero power kernels and positively homogeneous pointwise maps, bidegree \((0,0)\) occurs if and only if either there is no kernel and some pointwise factor has degree \(0\), or there is a kernel and at least one degree-\(0\) pointwise factor occurs *outside* the outermost kernel. A continuous single-valued normalized readout \(N(0)=0\) can never do this unless \(N\equiv0\) (Theorem 2.4).
4. **Play/stop obstruction (Theorem 3.2).** Let \(P_r\) be the scalar play operator and \(S_r\) the stop operator with threshold \(r>0\). Both are time-scale homogeneous of degree \(0\) (rate-independent) but are not amplitude homogeneous of any degree. For every \(\gamma>0\),
   * \(K_\gamma\circ P_r\) and \(K_\gamma\circ S_r\) have time degree \(\gamma\) and no amplitude degree;
   * \(P_r\circ K_\gamma\) and \(S_r\circ K_\gamma\) have neither a time degree nor an amplitude degree.

   Consequently no composition of a nontrivial play or stop operator with a power kernel, in either order, has bidegree \((0,0)\). The degenerate threshold \(r=0\) gives the identity and bidegree \((1,\gamma)\), still not \((0,0)\).
5. **Dissipativity obstruction (Theorem 4.1, Proposition 4.3).** For \(\gamma>0\), the only single-valued pointwise readout \(N:\mathbb R\to\mathbb R\) such that
   \[
   v(t)\,N\bigl((K_\gamma v)(t)\bigr)\ge0
   \quad\text{for every history }v\text{ and every }t>0
   \]
   is \(N\equiv0\). Hence the \((0,0)\)-restoring map \(\operatorname{Sign}\circ K_\gamma\) is not pointwise dissipative (an explicit reversed history is given). Conversely, if \(N\) is pointwise dissipative and not identically zero on \(\mathbb R\setminus\{0\}\), then \(K_\gamma\circ N\) is not pointwise dissipative either. Thus, although bidegree \((0,0)\) can be restored algebraically, it cannot be restored inside the pointwise dissipative friction class by a pointwise readout composed with a power kernel in either order.

The proofs are elementary and self-contained. Section 5 states the exact relation to the prior volume; Section 6 describes the deterministic verification script `verify.py`.

---

## 1. Bidegree calculus

### 1.1 Histories and rescalings

Let \(\mathcal H\) be the real vector space of functions \(v:(0,\infty)\to\mathbb R\) that are locally integrable and extended by \(0\) for \(t\le0\). For \(a>0\) and \(\tau>0\) put
\[
(A_a v)(t):=a\,v(t),\qquad (T_\tau v)(t):=v(t/\tau).
\]
All convolution operators below are causal:
\[
(f*v)(t)=\int_0^t f(t-s)v(s)\,ds .
\]
A causal map \(\mathcal F\) has **amplitude degree** \(m\in\mathbb R\) if \(\mathcal F(A_a v)=a^m\mathcal F(v)\) for all \(a>0\), and **time-scale degree** \(d\in\mathbb R\) if
\[
\mathcal F(T_\tau v)(t)=\tau^d\,\mathcal F(v)(t/\tau)
\quad\text{for all }\tau>0,\ t>0,\ v\in\mathcal H.
\]
It has **bidegree** \((m,d)\) if both hold. As in the prior volume, the zero map is excluded from degree statements (it formally satisfies every degree); a nonzero constant map has bidegree \((0,0)\) only when it is viewed as amplitude degree \(0\).

### Lemma 1.1 (composition law of bidegrees)

Let \(F\) have bidegree \((m_1,d_1)\) and \(G\) have bidegree \((m_2,d_2)\). Then \(G\circ F\) has bidegree
\[
(m_1m_2,\; d_1m_2+d_2).
\]

**Proof.** For \(a>0\),
\[
(G\circ F)(A_a v)=G\bigl(F(a v)\bigr)=G\bigl(a^{m_1}F(v)\bigr)
=a^{m_1m_2}G(F(v)).
\]
For \(\tau>0\), using \(F(T_\tau v)=\tau^{d_1}T_\tau F(v)\) and \(G(T_\tau w)=\tau^{d_2}T_\tau G(w)\),
\[
(G\circ F)(T_\tau v)
=G\bigl(\tau^{d_1}T_\tau F(v)\bigr)
=\tau^{d_1m_2}G(T_\tau F(v))
=\tau^{d_1m_2+d_2}T_\tau\bigl(G(F(v))\bigr).
\]
Here amplitude degree \(m_2\) is applied to the positive scalar \(\tau^{d_1}\). \(\square\)

### Lemma 1.2 (power kernel)

Let \(\gamma>0\), \(\kappa\ne0\), and
\[
h_\gamma(t)=\frac{t^{\gamma-1}}{\Gamma(\gamma)},\qquad
K_\gamma(v):=\kappa\,(h_\gamma*v) .
\]
Then \(K_\gamma\) has bidegree \((1,\gamma)\). Moreover, for every integer \(n\ge0\),
\[
(h_\gamma*t^n)(t)=\frac{\Gamma(n+1)}{\Gamma(\gamma+n+1)}\,t^{\gamma+n},
\qquad
(h_\gamma*\mathbf1)(t)=\frac{t^\gamma}{\Gamma(\gamma+1)}.
\tag{1.1}
\]

**Proof.** Amplitude homogeneity of degree \(1\) is linearity. For the time rescaling, substitute \(s=\tau r\):
\[
\begin{aligned}
K_\gamma(T_\tau v)(t)
&=\frac{\kappa}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1}v(s/\tau)\,ds\\
&=\frac{\kappa}{\Gamma(\gamma)}\int_0^{t/\tau}
   \bigl(\tau(t/\tau-r)\bigr)^{\gamma-1}v(r)\,\tau\,dr\\
&=\tau^\gamma\,\frac{\kappa}{\Gamma(\gamma)}
   \int_0^{t/\tau}(t/\tau-r)^{\gamma-1}v(r)\,dr
=\tau^\gamma K_\gamma(v)(t/\tau).
\end{aligned}
\]
This is (3.1) of the prior volume. Formula (1.1) is \(\int_0^1(1-u)^{\gamma-1}u^n\,du=B(n+1,\gamma)=\Gamma(n+1)\Gamma(\gamma)/\Gamma(n+1+\gamma)\). \(\square\)

### Lemma 1.3 (pointwise homogeneous maps)

For \(p>0\) define \(N_p(s):=\operatorname{sgn}(s)|s|^p\) (\(N_p(0)=0\)), and for \(p=0\) let \(N_0\) be the sign function (single-valued with \(N_0(0)=0\)) or the set-valued \(\operatorname{Sign}\) graph with \(\operatorname{Sign}(0)=[-1,1]\). Then \(N_p\) has bidegree \((p,0)\) for every \(p\ge0\).

Conversely, every pointwise map \(N\) satisfying \(N(a s)=a^pN(s)\) for all \(a>0\) is of the form
\[
N(s)=c_+s^p\ (s>0),\qquad N(s)=c_-|s|^p\ (s<0)
\]
(with \(c_\pm\) constants; for \(p=0\) the map is constant on each half-line).

**Proof.** \(N_p(a s)=a^pN_p(s)\) for \(a>0\), including \(p=0\) and the graph at \(0\) (the interval scales by \(a^0=1\)). Time scaling acts pointwise:
\[
(N_p\circ T_\tau v)(t)
=N_p\bigl(v(t/\tau)\bigr)=(T_\tau(N_p\circ v))(t),
\]
so \(d=0\). The converse follows by taking \(a=s\) for \(s>0\) and \(a=|s|\) for \(s<0\). \(\square\)


### Lemma 1.4 (which convolution kernels have a time degree)

Let \(\kappa\in L^1_{\mathrm{loc}}(0,\infty)\), \(\kappa\not\equiv0\), and let \(K(v)=\kappa*v\). Then \(K\) has a time-scale degree \(d\in\mathbb R\) if and only if \(d>0\) and
\[
\kappa(t)=C\,t^{d-1}\quad\text{a.e.},\qquad C\ne0 .
\]
In that case \(K\) has bidegree \((1,d)\) (up to the constant \(C\)).

**Proof.** If \(\kappa=C t^{d-1}\) with \(d>0\) then \(K=C\Gamma(d)h_d*\) and Lemma 1.2 gives \((1,d)\). Conversely, suppose \(K(T_\tau v)=\tau^dT_\tau K(v)\) for all \(v\in\mathcal H\). For \(t>0\) and continuous compactly supported \(v\),
\[
\int_0^{t/\tau}\tau\,\kappa(t-\tau r)v(r)\,dr
=K(T_\tau v)(t)
=\tau^d\int_0^{t/\tau}\kappa(t/\tau-r)v(r)\,dr .
\]
Hence \(\tau\kappa(t-\tau r)=\tau^d\kappa(t/\tau-r)\) for a.e. \(r\in(0,t/\tau)\). Given any \(u>0\) and any \(\tau>0\), choose \(t=\tau a+u\) and \(r=a>0\); then \(t-\tau r=u\) and \(t/\tau-r=u/\tau\), so
\[
\tau\kappa(u)=\tau^d\kappa(u/\tau)
\quad\Longrightarrow\quad
\kappa(u/\tau)=\tau^{1-d}\kappa(u).
\]
Putting \(u=1\) and \(s=1/\tau\) gives \(\kappa(s)=s^{d-1}\kappa(1)\) a.e. Local integrability at \(0\) of a nonzero power forces \(d>0\). \(\square\)

---

## 2. Compositions with power kernels

### Theorem 2.1 (pointwise-power compositions)

Let \(\gamma>0\), \(\kappa\ne0\). For every \(p\ge0\),
\[
\boxed{\;N_p\circ K_\gamma\ \text{has bidegree }(p,p\gamma),
\qquad
K_\gamma\circ N_p\ \text{has bidegree }(p,\gamma).\;}
\tag{2.1}
\]

**Proof.** Apply Lemma 1.1. For \(N_p\circ K_\gamma\), the inner map is \(K_\gamma\) with \((m_1,d_1)=(1,\gamma)\) and the outer map is \(N_p\) with \((m_2,d_2)=(p,0)\); hence \((1\cdot p,\ \gamma p+0)=(p,p\gamma)\). For \(K_\gamma\circ N_p\), the inner pair is \((p,0)\) and the outer pair is \((1,\gamma)\); hence \((p,\ \gamma)\). \(\square\)

**Corollary 2.2 (restoration example and prior filtering).**
For every \(\gamma>0\) and \(\mu\ne0\):
\[
\mu\operatorname{Sign}\circ K_\gamma\ \text{has bidegree }(0,0),
\qquad
K_\gamma\circ(\mu\operatorname{Sign})\ \text{has bidegree }(0,\gamma).
\tag{2.2}
\]
The second identity is precisely the time degree \(\gamma\) of the prior Proposition 7.1 (there \(\gamma=\alpha\), \(\kappa=\mu\)). The first identity shows that a nonlinear composition *can* restore bidegree \((0,0)\): the output nonlinearity must erase both the amplitude and the time factor \(\tau^\gamma\), which a degree-\(0\) graph does.

The example is genuinely nonlinear (a sign graph). It is not continuous as a single-valued map at \(0\), and it is not pointwise dissipative; see §4. The next theorem classifies all finite words.

### Theorem 2.3 (finite-word criterion)

Consider a finite composition
\[
W=G_r\circ G_{r-1}\circ\cdots\circ G_1,
\]
where each factor \(G_i\) is either a power kernel \(K_{\gamma_i}\) with \(\gamma_i>0\) (so \((m_i,d_i)=(1,\gamma_i)\)) or a positively homogeneous pointwise map \(N_{p_i}\) with \(p_i\ge0\) (so \((m_i,d_i)=(p_i,0)\)). Then:

1. If there is no kernel factor, \(W\) has bidegree \((\prod_{i=1}^r p_i,0)\); it is \((0,0)\) iff some \(p_i=0\).
2. If there is at least one kernel factor, let \(k:=\max\{i:G_i\text{ is a kernel}\}\) be the outermost kernel. Then
   \[
   W\ \text{has bidegree }(0,0)
   \quad\Longleftrightarrow\quad
   \text{there is some }j>k\text{ with }p_j=0.
   \tag{2.3}
   \]
   Equivalently: bidegree \((0,0)\) occurs exactly when the output is post-composed, after the last fractional kernel, with at least one zero-degree pointwise factor. If no such factor occurs, both degrees are nonzero.

**Proof.** Apply Lemma 1.1 recursively. For a word containing kernels, let \(W_k=G_k\circ\cdots\circ G_1\). At the step where the outermost kernel \(G_k=K_{\gamma_k}\) is applied, the time degree becomes
\[
d_k=d_{k-1}\cdot1+\gamma_k>0
\]
regardless of the previous factors, and \(m_k\ge0\). Now apply the outer pointwise factors \(G_{k+1},\dots,G_r\) one by one. A factor of degree \(p>0\) multiplies both degrees by \(p\), so \(d\) stays strictly positive. A factor of degree \(0\) sends
\[
(m,d)\longmapsto (m\cdot0,\ d\cdot0+0)=(0,0),
\]
and every further pointwise factor leaves \((0,0)\) unchanged. If there is no kernel, each pointwise factor contributes time degree \(0\), and a product of amplitude degrees is zero iff one factor has degree \(0\). \(\square\)

**Table of examples.**
\[
\begin{array}{c|c}
W & \text{bidegree}\\ \hline
K_{\gamma_2}\circ K_{\gamma_1} & (1,\gamma_1+\gamma_2)\\
N_p\circ K_\gamma & (p,p\gamma)\\
K_\gamma\circ N_p & (p,\gamma)\\
N_p\circ K_\gamma\circ N_q & (pq,p\gamma)\\
K_{\gamma_2}\circ N_0\circ K_{\gamma_1} & (0,\gamma_2)\\
N_0\circ K_{\gamma_2}\circ N_0\circ K_{\gamma_1} & (0,0)
\end{array}
\]
In the fifth line the zero-degree factor lies *inside* an outer kernel, so the outer kernel reintroduces time degree \(\gamma_2\); in the sixth line the outermost factor is zero-degree, so the output is \((0,0)\).

### Theorem 2.4 (continuous single-valued readouts)

Let \(N:\mathbb R\to\mathbb R\) be continuous with \(N(0)=0\). If \(N\circ K_\gamma\) has bidegree \((0,0)\) for some \(\gamma>0\), then \(N\equiv0\). More generally, if \(N\circ K_\gamma\) has time degree \(0\), then \(N\) is constant on each half-line; if \(N(0)\) is unrestricted and \(N\) is continuous, it is a constant.

**Proof.** Suppose \(N\circ K_\gamma\) has time degree \(0\). Then for all \(\tau>0\), \(t>0\), \(v\in\mathcal H\),
\[
N\bigl(\tau^\gamma (K_\gamma v)(t/\tau)\bigr)=N\bigl((K_\gamma v)(t/\tau)\bigr).
\]
Fix \(s>0\) and \(w\in\mathbb R\). Since \(K_\gamma\mathbf1(s)=s^\gamma/\Gamma(\gamma+1)>0\), choosing the constant history \(v\equiv c\) with \(c=w\Gamma(\gamma+1)/s^\gamma\) gives \((K_\gamma v)(s)=w\). Hence \(N(\tau^\gamma w)=N(w)\) for all \(\tau>0\) and all \(w\in\mathbb R\). For \(w\ne0\), the set \(\{\tau^\gamma w:\tau>0\}\) is the open half-line containing \(w\), so \(N\) is constant on \((0,\infty)\) and on \((-\infty,0)\). If \(N(0)=0\) and \(N\) is continuous, both constants vanish. \(\square\)

Thus the algebraic restoration of \((0,0)\) by a single-valued readout necessarily uses a discontinuity at \(0\) (the sign function), or a set-valued maximal-monotone graph \(\operatorname{Sign}\).


### Corollary 2.5 (general linear convolution kernels)

Let \(K(v)=\kappa*v\) be a nonzero causal convolution operator with locally integrable kernel \(\kappa\). For every \(p>0\), the following hold.

1. If \(K\) has a time degree \(d\), then \(N_p\circ K\) has bidegree \((p,pd)\) and \(K\circ N_p\) has bidegree \((p,d)\).
2. If \(\kappa\) is not proportional to any power \(t^{d-1}\), then neither \(N_p\circ K\) nor \(K\circ N_p\) has a time degree; both have amplitude degree \(p\). In particular neither has bidegree \((0,0)\).

**Proof.** Part 1 is Lemma 1.1 applied to \(K\) (amplitude degree \(1\), time degree \(d\)) and \(N_p\) (amplitude degree \(p\), time degree \(0\)); Lemma 1.4 identifies the kernels having a time degree. For part 2, suppose \(N_p\circ K\) had time degree \(d\). Since \(p>0\), the map \(N_p:\mathbb R\to\mathbb R\) is a strictly increasing bijection and \(N_p(\tau^{d/p}w)=\tau^d N_p(w)\) for every \(w\in\mathbb R\). Thus
\[
N_p\bigl(K(T_\tau v)(t)\bigr)=\tau^d N_p\bigl(K(v)(t/\tau)\bigr)
=N_p\bigl(\tau^{d/p}K(v)(t/\tau)\bigr),
\]
and injectivity of \(N_p\) gives \(K(T_\tau v)=\tau^{d/p}T_\tau K(v)\), contradicting the absence of a time degree for \(K\). Similarly, if \(K\circ N_p\) had time degree \(d\), then for every continuous compactly supported \(w\), writing \(v=N_p^{-1}(w)=\operatorname{sgn}(w)|w|^{1/p}\) pointwise (continuous and compactly supported),
\[
K\bigl(T_\tau N_p(v)\bigr)=(K\circ N_p)(T_\tau v)
=\tau^dT_\tau(K\circ N_p)(v)=\tau^dT_\tau K(w),
\]
so \(K\) would have time degree \(d\), again a contradiction. The amplitude degree of \(N_p\circ K\) and \(K\circ N_p\) is \(p\) because \(K\) is linear and \(N_p\) is positively homogeneous of degree \(p\). \(\square\)

---

## 3. Play and stop hysteresis operators

### 3.1 Definition and basic properties

Let \(r>0\). For a locally Lipschitz input \(v\) with \(v(0)=0\), let \(z\) be the unique absolutely continuous solution of the scalar sweeping inclusion
\[
\dot z(t)+N_{[-r,r]}\bigl(z(t)\bigr)\ni\dot v(t),
\qquad z(0)=0,
\tag{3.1}
\]
where \(N_{[-r,r]}\) is the normal cone of the interval: \(N_{[-r,r]}(z)=\{0\}\) for \(|z|<r\), \(N_{[-r,r]}(r)=[0,\infty)\), \(N_{[-r,r]}(-r)=(-\infty,0]\). Define the **play operator** and **stop operator**
\[
P_r[v]:=v-z,\qquad S_r[v]:=z .
\tag{3.2}
\]
For Lipschitz \(v\) existence and uniqueness are classical (scalar Moreau sweeping); uniqueness is immediate from monotonicity: if \(z_1,z_2\) solve, then
\[
\frac12\frac{d}{dt}|z_1-z_2|^2
=\langle \dot z_1-\dot z_2,z_1-z_2\rangle
=-\langle \xi_1-\xi_2,z_1-z_2\rangle\le0
\]
with \(\xi_i\in N_{[-r,r]}(z_i)\), so \(z_1(0)=z_2(0)\) implies \(z_1=z_2\). The definition extends to continuous inputs by approximation or directly by the scalar Skorokhod map. For the increasing ramp \(v(t)=t\),
\[
z(t)=\min(t,r),\qquad
P_r[v](t)=(t-r)_+ ,\qquad
S_r[v](t)=\min(t,r).
\tag{3.3}
\]

### Lemma 3.1 (rate independence, absence of amplitude degree)

For every \(r>0\):
1. \(P_r\) and \(S_r\) are time-scale homogeneous of degree \(0\):
   \[
   P_r(T_\tau v)=T_\tau P_r[v],\qquad S_r(T_\tau v)=T_\tau S_r[v].
   \]
2. Neither \(P_r\) nor \(S_r\) is amplitude homogeneous of any degree \(m\in\mathbb R\).

**Proof.** (1) If \(z\) solves (3.1), put \(z_\tau(t):=z(t/\tau)\). Then \(\dot z_\tau+\tau^{-1}N_{[-r,r]}(z_\tau)\ni \tau^{-1}\dot v(t/\tau)\); multiplying by \(\tau>0\) and using that cones are invariant under positive scaling gives \(\dot z_\tau+N_{[-r,r]}(z_\tau)\ni \dot v_\tau\), with \(v_\tau=T_\tau v\). By uniqueness \(z_\tau=z\), hence \(P_r(T_\tau v)=T_\tau P_r(v)\) and \(S_r(T_\tau v)=T_\tau S_r(v)\).

(2) For \(v(t)=t\), (3.3) gives \(P_r[v](t)=(t-r)_+\). If \(P_r(A_c v)=c^mP_r[v]\) for \(c>0\), then for all \(t>\max(r,r/c)\)
\[
(ct-r)_+=c^m(t-r)_+ .
\]
Letting \(t\to\infty\) gives \(c=c^m\), hence \(m=1\); comparing the constant terms then gives \(r=cr\), contradiction for \(c\ne1\). For \(S_r\): \(S_r[A_c v](t)=\min(ct,r)\), \(S_r[v](t)=\min(t,r)\). Letting \(t\to\infty\) in \(\min(ct,r)=c^m\min(t,r)\) gives \(r=c^mr\), so \(c^m=1\) for every \(c>0\), hence \(m=0\) (taking \(c\ne1\)); but for \(t<\min(r,r/c)\) the identity becomes \(ct=t\), contradiction. \(\square\)

### Theorem 3.2 (play/stop compositions never restore \((0,0)\))

Let \(\gamma>0\), \(r>0\), \(\kappa\ne0\). Then:

1. \(K_\gamma\circ P_r\) and \(K_\gamma\circ S_r\) have time degree \(\gamma\) and are not amplitude homogeneous of any degree.
2. \(P_r\circ K_\gamma\) and \(S_r\circ K_\gamma\) have no time-scale degree \(d\in\mathbb R\) and are not amplitude homogeneous of any degree.
3. Consequently none of \(K_\gamma\circ P_r\), \(P_r\circ K_\gamma\), \(K_\gamma\circ S_r\), \(S_r\circ K_\gamma\) has bidegree \((0,0)\).

**Proof.**

**(1) Time degree \(\gamma\).** By Lemma 3.1, \(P_r(T_\tau v)=T_\tau P_r(v)\) and \(S_r(T_\tau v)=T_\tau S_r(v)\), while Lemma 1.2 gives \(K_\gamma(T_\tau w)=\tau^\gamma T_\tau K_\gamma(w)\). Hence
\[
(K_\gamma\circ P_r)(T_\tau v)=\tau^\gamma T_\tau(K_\gamma\circ P_r)(v),
\]
and the same for \(S_r\). Time degree is \(\gamma\).

**Amplitude non-homogeneity of \(K_\gamma\circ P_r\).** Take \(v(t)=t\). Then \(P_r[v](s)=(s-r)_+\), and the Beta integral gives
\[
K_\gamma\circ P_r[v](t)
=\kappa\,\frac{(t-r)_+^{\gamma+1}}{\Gamma(\gamma+2)}.
\tag{3.4}
\]
For \(A_c v\) this becomes \(\kappa(ct-r)_+^{\gamma+1}/\Gamma(\gamma+2)\). If it equalled \(c^m\kappa(t-r)_+^{\gamma+1}/\Gamma(\gamma+2)\), then for large \(t\) comparing the coefficients of \(t^{\gamma+1}\) and \(t^\gamma\) in the expansion
\((ct-r)^{\gamma+1}=c^{\gamma+1}t^{\gamma+1}-(\gamma+1)c^\gamma r\,t^\gamma+O(t^{\gamma-1})\)
would give \(c^{\gamma+1}=c^m\) and \(c^\gamma=c^m\), hence \(c=1\), impossible.

**Amplitude non-homogeneity of \(K_\gamma\circ S_r\).** For \(v(t)=t\), \(S_r[v](s)=\min(s,r)\). From
\[
\begin{aligned}
I^\gamma[\min(\cdot,r)](t)
&=\frac{1}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1}\min(s,r)\,ds\\
&=\frac{1}{\Gamma(\gamma)}
\left[\frac{t\bigl(t^\gamma-(t-r)^\gamma\bigr)}{\gamma}
-\frac{t^{\gamma+1}-(t-r)^{\gamma+1}}{\gamma+1}
+\frac{r(t-r)^\gamma}{\gamma}\right]\qquad(t>r),
\end{aligned}
\]
Taylor expanding \((t-r)^\gamma=t^\gamma-\gamma rt^{\gamma-1}+O(t^{\gamma-2})\) yields
\[
I^\gamma[\min(\cdot,r)](t)
=\frac{r\,t^\gamma}{\Gamma(\gamma+1)}
-\frac{r^2\,t^{\gamma-1}}{2\Gamma(\gamma)}
+O(t^{\gamma-2}).
\tag{3.5}
\]
Also \(S_r[A_c v](s)=\min(cs,r)=c\min(s,r/c)\), so by linearity \(K_\gamma\circ S_r[A_c v]=c\,K_\gamma\circ S_r^{(r/c)}[v]\), where the superscript denotes the threshold. If amplitude degree \(m\) held, then using (3.5) with \(t\to\infty\),
\[
c\,\frac{(r/c)t^\gamma}{\Gamma(\gamma+1)}
=c^m\,\frac{rt^\gamma}{\Gamma(\gamma+1)}
\]
would give \(c^m=1\) for every \(c>0\), hence \(m=0\); then the \(t^{\gamma-1}\) coefficient in (3.5) would require \(1/c=1\), contradiction.

**(2) No time degree for \(P_r\circ K_\gamma\).** Take \(v(t)=t\). Then
\[
K_\gamma(v)(t)=\kappa\frac{t^{\gamma+1}}{\Gamma(\gamma+2)}=:a\,t^{\gamma+1},
\qquad
K_\gamma(T_\tau v)(t)=\frac{a\,t^{\gamma+1}}{\tau}.
\]
Since these inputs are increasing from \(0\),
\[
(P_r\circ K_\gamma)(v)(t)=(a t^{\gamma+1}-r)_+,
\qquad
(P_r\circ K_\gamma)(T_\tau v)(t)=\left(\frac{a t^{\gamma+1}}{\tau}-r\right)_+ .
\]
If time degree \(d\) held, then for all sufficiently large \(t\)
\[
\frac{a t^{\gamma+1}}{\tau}-r
=\tau^d\left(a\Bigl(\frac{t}{\tau}\Bigr)^{\gamma+1}-r\right).
\]
Comparing the coefficients of \(t^{\gamma+1}\) gives \(1/\tau=\tau^{d-\gamma-1}\), i.e. \(d=\gamma\); comparing constants gives \(-r=-\tau^dr\), i.e. \(\tau^\gamma=1\) for all \(\tau>0\), impossible.

**No time degree for \(S_r\circ K_\gamma\).** With the same \(v(t)=t\),
\[
(S_r\circ K_\gamma)(v)(t)=\min(a t^{\gamma+1},r),
\qquad
(S_r\circ K_\gamma)(T_\tau v)(t)=\min\Bigl(\frac{a t^{\gamma+1}}{\tau},r\Bigr).
\]
If time degree \(d\) held, then
\[
\min\Bigl(\frac{a t^{\gamma+1}}{\tau},r\Bigr)
=\tau^d\min\Bigl(\frac{a t^{\gamma+1}}{\tau^{\gamma+1}},r\Bigr).
\]
Letting \(t\to\infty\) gives \(r=\tau^dr\) for all \(\tau>0\), so \(d=0\); then for \(t\) small enough that both minima are not saturated,
\[
\frac{a t^{\gamma+1}}{\tau}=\frac{a t^{\gamma+1}}{\tau^{\gamma+1}},
\]
which forces \(\tau^\gamma=1\) for all \(\tau>0\), a contradiction.

**No amplitude degree for \(P_r\circ K_\gamma\).** Again with \(v(t)=t\),
\[
(P_r\circ K_\gamma)(A_c v)(t)=(c a t^{\gamma+1}-r)_+.
\]
If it equalled \(c^m(a t^{\gamma+1}-r)_+\), comparing \(t^{\gamma+1}\) coefficients at large \(t\) gives \(c=c^m\), hence \(m=1\); comparing constants gives \(r=cr\), contradiction.

**No amplitude degree for \(S_r\circ K_\gamma\).** Here \((S_r\circ K_\gamma)(A_c v)(t)=\min(ca t^{\gamma+1},r)\). Equality with \(c^m\min(at^{\gamma+1},r)\) for large \(t\) gives \(r=c^mr\), hence \(c^m=1\) for all \(c>0\) and \(m=0\); then for small \(t\) it gives \(ca t^{\gamma+1}=a t^{\gamma+1}\), contradiction.

Part (3) follows from (1)–(2). \(\square\)

**Remark 3.3 (degenerate threshold).** For \(r=0\), \(N_{[-0,0]}=\{0\}\), so \(z\equiv0\) and \(P_0[v]=v\), \(S_0[v]=0\). Then \(P_0=\mathrm{Id}\) has bidegree \((1,0)\) and \(K_\gamma\circ P_0=P_0\circ K_\gamma=K_\gamma\) has bidegree \((1,\gamma)\), not \((0,0)\). Thus no choice of threshold restores \((0,0)\).

---

## 4. Pointwise dissipativity obstruction

The algebraic restoration \(\operatorname{Sign}\circ K_\gamma\) of bidegree \((0,0)\) is not compatible with instantaneous (pointwise) dissipation. The following exact construction makes this quantitative.

### Theorem 4.1 (no post-kernel dissipative static readout)

Let \(\gamma>0\) and \(\kappa>0\) (the sign of \(\kappa\) is immaterial: replace \(N(\cdot)\) by \(N(\kappa\,\cdot)\)). Suppose \(N:\mathbb R\to\mathbb R\) is a single-valued function such that for every \(v\in\mathcal H\) and every \(t>0\),
\[
v(t)\,N\bigl((K_\gamma v)(t)\bigr)\ge0 .
\tag{4.1}
\]
Then \(N\equiv0\).

**Proof.** Fix \(t=1\). Write
\[
h_\gamma(r)=\frac{r^{\gamma-1}}{\Gamma(\gamma)},\qquad
A:=\int_0^\varepsilon h_\gamma(r)\,dr=\frac{\varepsilon^\gamma}{\Gamma(\gamma+1)},\qquad
B:=\int_\varepsilon^1 h_\gamma(r)\,dr=\frac{1-\varepsilon^\gamma}{\Gamma(\gamma+1)}>0,
\]
where \(\varepsilon\in(0,1)\) is arbitrary. For a history that equals \(M\) on \((0,1-\varepsilon)\) and \(m\) on \((1-\varepsilon,1)\),
\[
(K_\gamma v)(1)=\kappa\bigl(MB+mA\bigr).
\tag{4.2}
\]
This follows from \(s=1-r\) and the two intervals \(r\in(\varepsilon,1)\) and \(r\in(0,\varepsilon)\).

*Fix \(w_0>0\).*  
(i) The constant history \(v_A(s)\equiv c:=w_0/(\kappa\Gamma(\gamma+1))\) has \(v_A(1)=c>0\) and, since \(\int_0^1 h_\gamma=1/\Gamma(\gamma+1)\),
\[
(K_\gamma v_A)(1)=\kappa c/\Gamma(\gamma+1)=w_0.
\]
By (4.1), \(c\,N(w_0)\ge0\), so \(N(w_0)\ge0\).

(ii) Let \(M:=(w_0/\kappa+A)/B>0\), and let \(v_B(s)=M\) for \(s\in(0,1-\varepsilon)\), \(v_B(s)=-1\) for \(s\in(1-\varepsilon,1)\). By (4.2),
\[
(K_\gamma v_B)(1)=\kappa\left(MB-A\right)=w_0,
\qquad v_B(1)=-1.
\]
By (4.1), \((-1)N(w_0)\ge0\), so \(N(w_0)\le0\). Hence \(N(w_0)=0\).

*For \(w_0<0\):* the constant history \(v_C\equiv w_0/(\kappa\Gamma(\gamma+1))<0\) gives \(v_C(1)<0\), \((K_\gamma v_C)(1)=w_0\), hence \(N(w_0)\le0\). The two-piece history with past value \(-M\) and recent value \(+1\), where \(M:=(A-w_0/\kappa)/B>0\), gives \((K_\gamma v)(1)=\kappa(-MB+A)=w_0\) and \(v(1)=+1\), hence \(N(w_0)\ge0\). Thus \(N(w_0)=0\).

*For \(w_0=0\):* take the history with past value \(A/B>0\) and recent value \(-1\); then \((K_\gamma v)(1)=\kappa((A/B)B-A)=0\) and \(v(1)=-1\), so (4.1) gives \(N(0)\le0\). Taking past value \(-A/B<0\) and recent value \(+1\) gives \((K_\gamma v)(1)=0\), \(v(1)=+1\), so \(N(0)\ge0\). Hence \(N(0)=0\). Therefore \(N\equiv0\). \(\square\)

**Corollary 4.2 (the \((0,0)\)-restoring sign readout is not dissipative).**
For \(w_0=1\), the history \(v_B\) of the proof gives \(v_B(1)=-1\) while \((K_\gamma v_B)(1)=1>0\). Thus
\[
(\operatorname{Sign}\circ K_\gamma)(v_B)(1)=+1,
\qquad v_B(1)\cdot(+1)=-1<0.
\]
So \(\operatorname{Sign}\circ K_\gamma\), although of bidegree \((0,0)\), violates pointwise dissipativity already at \(t=1\). More generally no nonzero static readout after a power kernel is pointwise dissipative.

For completeness, the same obstruction holds in the opposite order.

### Proposition 4.3 (fractional filtering destroys pointwise dissipativity before the kernel)

Let \(N:\mathbb R\to\mathbb R\) satisfy \(sN(s)\ge0\) for all \(s\in\mathbb R\), and suppose \(N\) is not identically zero on \(\mathbb R\setminus\{0\}\). Then \(K_\gamma\circ N\) is not pointwise dissipative: there exist \(v\in\mathcal H\) and \(t>0\) with
\[
v(t)\,(K_\gamma\circ N)(v)(t)<0 .
\]

**Proof.** If \(N(s_0)\ne0\) for some \(s_0>0\), then \(N(s_0)>0\). Choose \(s_1<0\); then \(N(s_1)\le0\). Take \(\varepsilon>0\) so small that
\[
B\,N(s_0)+A\,N(s_1)>0,
\]
where \(A,B\) are as above: as \(\varepsilon\downarrow0\), \(A\to0\) and \(B\to1/\Gamma(\gamma+1)>0\), so this is possible. With the two-piece history \(v(s)=s_0\) on \((0,1-\varepsilon)\) and \(v(s)=s_1\) on \((1-\varepsilon,1)\), formula (4.2) gives \((K_\gamma\circ N)(v)(1)=\kappa(BN(s_0)+AN(s_1))>0\), while \(v(1)=s_1<0\). Hence the product is negative. If \(N\) vanishes on \((0,\infty)\) but is nonzero at some \(s_1<0\), interchange the roles of the two pieces (or use \(s_0>0\) with \(N(s_0)=0\) as the recent value), with the same conclusion. \(\square\)

**Physical reading.** The prior friction volume used "pointwise dissipative" for a static friction law \(g(v)\) with \(v g(v)\ge0\). Theorem 4.1 and Proposition 4.3 say that composing such a law with a causal fractional averaging kernel in either order destroys instantaneous pointwise dissipation on suitable sign-reversing histories. This is a separate issue from cycle-work passivity, which integrates over a period and can still hold; the constant-readout obstruction above is an exact local statement.

---

## 5. Relation to the prior volume and conclusions

The prior friction volume (Part I, Theorem 3.3 and Proposition 7.1) established:
* the bidegree table \(K_\gamma\mapsto(1,\gamma)\);
* the fractional filtering example \(\mathcal G_\alpha(v)=h_\alpha*(\mu\operatorname{sign}v)\), which has amplitude degree \(0\) and time degree \(\alpha\).

In the notation of the present report, \(\mathcal G_\alpha=K_\alpha\circ(\mu\operatorname{Sign})\) and Theorem 2.1 with \(p=0\) gives bidegree \((0,\alpha)\), reproducing Proposition 7.1. The open question asked (i) whether *any* nonlinear composition can restore \((0,0)\), and (ii) what happens for nonlinear play/stop hysteresis composed with fractional kernels.

The answers proved here are:

* **Yes for an algebraic composition**, but only by a zero-amplitude-degree output map: \(\operatorname{Sign}\circ K_\gamma\) has bidegree \((0,0)\), and in a finite word with at least one power kernel this is the only way (Theorem 2.3). With a continuous single-valued normalized readout, the only possibility is zero (Theorem 2.4). The sign map is discontinuous at \(0\) as a single-valued map; the maximal-monotone graph \(\operatorname{Sign}(0)=[-1,1]\) is the natural set-valued realization.
* **No for play and stop operators**: for every threshold \(r>0\) and every order \(\gamma>0\), neither \(K_\gamma\circ P_r\), \(P_r\circ K_\gamma\), \(K_\gamma\circ S_r\), nor \(S_r\circ K_\gamma\) has both degrees (Theorem 3.2). The obstruction is the fixed threshold \(r\), which is a second amplitude scale; it destroys positive homogeneity and, in the composition \(P_r\circ K_\gamma\), the constant \(r\) shifts the zero crossing by an amount that cannot be absorbed by any power of \(\tau\).
* **No inside the pointwise dissipative class**: any static readout after a power kernel that satisfies \(v(t)N((K_\gamma v)(t))\ge0\) for all histories must vanish (Theorem 4.1), and any nonzero pointwise dissipative readout before the kernel also fails (Proposition 4.3). Thus the \((0,0)\)-restoring sign composition is necessarily outside the instantaneous dissipative subclass; and if one insists on pointwise dissipation, bidegree \((0,0)\) is not restored by these pointwise/kernel compositions.

No claim of literature priority is made; the classical ingredients are only scalar conservation-law/sweeping definitions, Gamma/Beta integrals, and elementary real-variable arguments. All proofs are self-contained.

---

## 6. Verification script

`verify.py` is deterministic and uses mpmath at 35 digits plus sympy. Its saved output is `verify_output.txt`. It checks:

1. **Symbolic composition law:** associativity of \((m_1,d_1)\circ(m_2,d_2)=(m_1m_2,d_1m_2+d_2)\), the values \((p,p\gamma)\), \((p,\gamma)\), \((0,\gamma)\), the Beta/convolution identities for \(h_\gamma*t^n\), \(n=1,2,3\), and that the concrete non-power Sonine kernel \(e^{-t}/\sqrt{\pi t}\) has no single power-law time degree.
2. **Power kernel quadrature:** the smooth change of variables \(s=t(1-w^{1/\gamma})\) used to evaluate \(K_\gamma\) against the exact polynomial formula (1.1); amplitude linearity and the exact time-scaling identity for \(\gamma=0.7,\kappa=1.3\).
3. **Pointwise compositions:** the bidegree identities (2.1) for \(p=1.5\), \(\gamma=0.7\), including \(N_p\circ K_\gamma\), \(K_\gamma\circ N_p\), the sign-changing test of \(K_\gamma\circ\operatorname{Sign}\), and amplitude/time invariance checks for \(\operatorname{Sign}\circ K_\gamma\).
4. **Dissipativity obstruction:** exact normalization of \(h_\gamma\) on \([0,1]\), the constant and two-piece histories producing the same positive filtered value \(w_0=1\) with opposite signs of \(v(1)\), the split quadrature check, the negative-value symmetric construction, and the explicit negative work rate of \(\operatorname{Sign}\circ K_\gamma\).
5. **Play/stop:** rate independence on the ramp, non-homogeneity of \(P_r\) and \(S_r\), formulas (3.4)–(3.5), the failure of the only candidate time degree for \(P_r\circ K_\gamma\), the failure of the time degree forced by saturation for \(S_r\circ K_\gamma\), the absence of amplitude homogeneity, the closed-form stop convolution matched against split quadrature, and the degenerate \(r=0\) case.

The script prints `ALL CHECKS PASSED` as its last line.
