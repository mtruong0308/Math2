# Sharp two-sided fractional heat-kernel bounds in snowflake variables on closed Riemannian manifolds

**Member:** `m2` (swarm `smy55f1fh`, direction `d9`, Part VIII open point 2)  
**Status:** complete, self-contained theorem with proof, explicit constants and deterministic numerical corroboration (`verify.py`, output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. Classical, archived and new inputs are separated in `sources.md`.

---

## 0. Result in one paragraph

Let $(M,g)$ be a closed connected smooth Riemannian manifold of dimension $n\ge 1$, let $\Delta_g\ge 0$ be the nonnegative Laplace--Beltrami operator, let $0<s<1$, and let $\Delta_g^s$ be the spectral fractional power with heat kernel $p_t^{(s)}(x,y)$. Put
$$
Q:=\frac ns,\qquad d_s(x,y):=d_g(x,y)^s .
$$
Then the spectral fractional heat kernel on the snowflake $(M,d_s)$ satisfies the sharp two-sided bound
$$
c\,t^{-Q/2}\left(1+\frac{d_s(x,y)}{\sqrt t}\right)^{-(Q+2)}
\;\le\; p_t^{(s)}(x,y)\;\le\;
C\,t^{-Q/2}\left(1+\frac{d_s(x,y)}{\sqrt t}\right)^{-(Q+2)}
\tag{0.1}
$$
for all $x,y\in M$ and $0<t\le1$, with explicit positive constants $c,C$ depending only on $n,s$ and the standard heat-kernel/stable-subordinator constants (and hence, if desired, only on $n,s$ and geometric bounds on curvature, injectivity radius, diameter and volume; see Corollary 6.1). More precisely one may replace the right-hand profile by the sharper equivalent profile
$$
\Phi_{n,s}(t,d_s):=
t^{-n/(2s)}
\left(1+\left(\frac{d_s}{\sqrt t}\right)^{1/s}\right)^{-(n+2s)} .
\tag{0.2}
$$
The two profiles are comparable with explicit universal factor:
$$
(1+r)^{-(Q+2)}
\le \left(1+r^{1/s}\right)^{-s(Q+2)}
\le 2^{Q+2}(1+r)^{-(Q+2)},\qquad r\ge0.
\tag{0.3}
$$
The diagonal coefficient is exact and geometry-independent:
$$
p_t^{(s)}(x,x)\sim
A_{n,s}\,t^{-Q/2},\qquad
A_{n,s}=\frac{\pi^{n/2}\Gamma\!\left(\frac{n}{2s}\right)}
{s(2\pi)^n\Gamma\!\left(\frac n2\right)}
=\frac{\Gamma\!\left(\frac{n}{2s}\right)}
{s(4\pi)^{n/2}\Gamma\!\left(\frac n2\right)} .
\tag{0.4}
$$
For fixed $x\ne y$, (0.1) gives the sharp off-diagonal scaling
$p_t^{(s)}(x,y)\asymp t\,d_g(x,y)^{-n-2s}$ as $t\downarrow0$.
Finally, the polynomial profile (0.2) is genuinely non-Gaussian: for every $c>0$ there is **no** constant $C_c<\infty$ such that
$p_t^{(s)}(x,y)\le C_c t^{-Q/2}\exp(-c\,d_s(x,y)^2/t)$ for all $x,y$ and small $t$ (Corollary 5.2). Thus the equality of spectral dimension $Q$ with the Hausdorff dimension of the snowflake does not make the fractional heat kernel a Gaussian second-order heat kernel in the snowflake distance.

---

## 1. Setting, conventions, and archived input

Let $(M,g)$ be a closed (compact, without boundary) connected smooth Riemannian manifold, $n=\dim M\ge1$, $V=\operatorname{Vol}_g(M)$. Let
$$
0=\mu_0<\mu_1\le\mu_2\le\cdots\to\infty
$$
be the spectrum of $\Delta_g=-\operatorname{div}_g\nabla_g\ge0$, with real orthonormal eigenfunctions $\varphi_j$; $\varphi_0\equiv V^{-1/2}$. For $0<s<1$ the spectral fractional operator $\Delta_g^s$ has eigenvalues $\mu_j^s$ ($\mu_0^s:=0$) and heat kernel
$$
p_t^{(s)}(x,y):=\sum_{j=0}^{\infty}e^{-t\mu_j^s}\varphi_j(x)\varphi_j(y),\qquad t>0.
\tag{1.1}
$$
We use the geodesic distance $d_g$ and put $d_s:=d_g^s$, $Q:=n/s$. This is exactly the setting of archived Part VIII, where in particular the metric identity $d_s=d_g^s$ for $0<s\le1$, the Hausdorff dimension $Q$, the Weyl law, the global fractional heat-trace leading term, and strict positivity/positivity of $e^{-t\Delta_g^s}$ were proved. The present report addresses archived Part VIII, open point 2: the sharp two-sided heat-kernel estimates in the snowflake distance and their curvature dependence. We do not recompute the archived invariants; we use them only as background.

---

## 2. Two classical inputs

We isolate the two standard facts on which the proof rests.

### 2.1 Classical heat-kernel bounds on a closed manifold

There exist constants $u_0\in(0,1]$ and
$$
0<c_H\le C_H<\infty,\qquad 0<c_L\le C_L<\infty,\qquad 0<\gamma_-\le\gamma_+<\infty
\tag{2.1}
$$
such that for all $x,y\in M$,
$$
c_H\,u^{-n/2}\exp\!\left(-\frac{d_g(x,y)^2}{\gamma_-u}\right)
\le p_u(x,y)
\le C_H\,u^{-n/2}\exp\!\left(-\frac{d_g(x,y)^2}{\gamma_+u}\right),
\qquad 0<u\le u_0,
\tag{2.2}
$$
where $p_u$ is the classical heat kernel of $e^{-u\Delta_g}$, and
$$
c_L\le p_u(x,y)\le C_L,\qquad u\ge u_0.
\tag{2.3}
$$
Moreover
$$
p_u(x,x)=\frac{1}{(4\pi u)^{n/2}}\bigl(1+o(1)\bigr),\qquad u\downarrow0,
\tag{2.4}
$$
uniformly in $x\in M$. These are the standard Minakshisundaram--Pleijel/Varadhan/heat-kernel bounds on a closed manifold; the constants may be chosen depending only on $n$ and on geometric bounds (see Section 6). They are the same classical heat-kernel input as `(HK1)`--`(HK3)` of archived Part VII.

### 2.2 The $s$-stable subordinator

Let $0<s<1$ and let $S>0$ be the $s$-stable subordinator with Laplace transform
$$
\mathbb E[e^{-\lambda S}]=e^{-\lambda^s}\qquad(\lambda\ge0),
\tag{2.5}
$$
and smooth density $f_s$ on $(0,\infty)$. Its scaling law is: $S_t\stackrel{d}{=}t^{1/s}S$, with Laplace transform $e^{-t\lambda^s}$; hence the subordination measure $\nu_{s,t}$ in
$$
p_t^{(s)}(x,y)=\int_0^\infty p_u(x,y)\,\nu_{s,t}(du)
\tag{2.6}
$$
is the law of $t^{1/s}S$. We use the classical two-sided density bounds: there exist constants $0<a_s\le A_s<\infty$, depending only on $s$, such that
$$
f_s(u)\le A_s\,u^{-1-s}\quad(u>0),\qquad
f_s(u)\ge a_s\,u^{-1-s}\quad(u\ge1).
\tag{2.7}
$$
In particular, for every $V>0$,
$$
\mathbb P(S>V)\le \frac{A_s}{s}V^{-s},\qquad
\mathbb P(S>V)\ge \frac{a_s}{s}(1-2^{-s})V^{-s}\quad(V\ge1).
\tag{2.8}
$$
The upper bound in (2.7) is a global form of the standard tail estimate $f_s(u)\sim \frac{s}{\Gamma(1-s)}u^{-1-s}$ as $u\to\infty$ together with the super-polynomial decay of $f_s$ as $u\downarrow0$; the lower bound for $u\ge1$ follows from the same tail asymptotic and continuity/positivity on compact subsets of $(0,\infty)$, after increasing $a_s$ if necessary. We also use the exact negative moment identity: for every $\alpha>0$,
$$
\mathbb E[S^{-\alpha}]
=\frac{1}{\Gamma(\alpha)}\int_0^\infty \lambda^{\alpha-1}e^{-\lambda^s}\,d\lambda
=\frac{\Gamma(\alpha/s)}{s\,\Gamma(\alpha)}<\infty.
\tag{2.9}
$$
Identity (2.9) follows from $x^{-\alpha}=\Gamma(\alpha)^{-1}\int_0^\infty\lambda^{\alpha-1}e^{-\lambda x}d\lambda$, Tonelli's theorem and the substitution $w=\lambda^s$.

---

## 3. The main theorem

**Theorem 3.1 (sharp snowflake heat-kernel bounds).** Let $(M,g)$ be a closed connected Riemannian manifold of dimension $n\ge1$ and let $0<s<1$. Put $Q=n/s$ and $d_s=d_g^s$. Then there exist constants $0<c\le C<\infty$, depending only on $n,s$ and the constants in (2.1) and (2.7), such that for all $x,y\in M$ and all $0<t\le1$,
$$
c\,t^{-Q/2}\left(1+\frac{d_s(x,y)}{\sqrt t}\right)^{-(Q+2)}
\le p_t^{(s)}(x,y)
\le C\,t^{-Q/2}\left(1+\frac{d_s(x,y)}{\sqrt t}\right)^{-(Q+2)} .
\tag{3.1}
$$
Equivalently, with constants $0<c'\le C'<\infty$ depending on the same data,
$$
c'\,t^{-n/(2s)}
\left(1+\left(\frac{d_s(x,y)}{\sqrt t}\right)^{1/s}\right)^{-(n+2s)}
\le p_t^{(s)}(x,y)
\le C'\,t^{-n/(2s)}
\left(1+\left(\frac{d_s(x,y)}{\sqrt t}\right)^{1/s}\right)^{-(n+2s)} .
\tag{3.2}
$$
Explicit formulas for the constants in (3.1)--(3.2) in terms of the inputs (2.1)--(2.7) are given in Section 4.4.

The proof occupies Section 4. Section 5 records the sharpness statements.

---

## 4. Proof of Theorem 3.1

Throughout the proof write
$$
\alpha:=\frac n2,\qquad p:=\alpha+s=\frac n2+s=\frac{s(Q+2)}{2},
\qquad \frac{\alpha}{s}=\frac Q2,\qquad \frac{p}{s}=\frac Q2+1.
\tag{4.1}
$$
By (2.6) and the scaling $S_t\stackrel d=t^{1/s}S$,
$$
p_t^{(s)}(x,y)=\mathbb E\!\left[p_{t^{1/s}S}(x,y)\right].
\tag{4.2}
$$

### 4.1 A stable-subordinator integral lemma

For $A\ge0$ define
$$
F(A):=\mathbb E\!\left[S^{-\alpha}e^{-A/S}\right].
\tag{4.3}
$$

**Lemma 4.1.** There exist constants $0<c_F\le C_F<\infty$, depending only on $n,s$ and $A_s,a_s$ from (2.7), such that for every $A\ge0$,
$$
c_F\,(1+\sqrt A)^{-2p}\ \le\ F(A)\ \le\ C_F\,(1+\sqrt A)^{-2p}.
\tag{4.4}
$$

**Proof.** *Upper bound.* If $0\le A\le1$, then $F(A)\le\mathbb E[S^{-\alpha}]=\Gamma(\alpha/s)/(s\Gamma(\alpha))=:M_\alpha$ by (2.9). Since $0\le A\le1$ gives $1+\sqrt A\le2$, we have
$M_\alpha\le 2^{2p}M_\alpha(1+\sqrt A)^{-2p}$.
If $A\ge1$, using the global upper bound $f_s(u)\le A_s u^{-1-s}$ from (2.7) and the substitution $v=A/u$,
$$
\begin{aligned}
F(A)
&\le A_s\int_0^\infty u^{-\alpha-1-s}e^{-A/u}\,du \\
&=A_s\,A^{-\alpha-s}\int_0^\infty v^{\alpha+s-1}e^{-v}\,dv
=A_s\Gamma(p)\,A^{-p}.
\end{aligned}
\tag{4.5}
$$
For $A\ge1$, $1+\sqrt A\le2\sqrt A$, hence $(1+\sqrt A)^{-2p}\ge 2^{-2p}A^{-p}$; therefore
$A_s\Gamma(p)A^{-p}\le 2^{2p}A_s\Gamma(p)(1+\sqrt A)^{-2p}$.
Thus (4.4) holds with
$C_F:=2^{2p}\max\{M_\alpha,A_s\Gamma(p)\}$.

*Lower bound.* If $0\le A\le1$, choose the region $S\in[1,2]$. By (2.7), $f_s(u)\ge a_s u^{-1-s}$ there, and $e^{-A/u}\ge e^{-1}$. Hence
$$
F(A)\ge \int_1^2 u^{-\alpha}e^{-A/u}f_s(u)\,du
\ge a_s e^{-1}2^{-1-s-\alpha}
=:c_{F,0}>0.
\tag{4.6}
$$
Since $A\le1$ gives $(1+\sqrt A)^{-2p}\le1$, (4.4) follows in this regime with $c_{F,0}$.
If $A\ge1$, integrate over $S\in[A,2A]$. There $e^{-A/S}\ge e^{-1}$ and $f_s(S)\ge a_s S^{-1-s}$, so
$$
\begin{aligned}
F(A)
&\ge \int_A^{2A} S^{-\alpha}e^{-A/S}f_s(S)\,dS \\
&\ge a_s e^{-1}\int_A^{2A}S^{-\alpha-1-s}\,dS
=a_s e^{-1}A^{-p}\int_1^2 w^{-p-1}\,dw \\
&=a_s e^{-1}\,\frac{1-2^{-p}}{p}\,A^{-p}.
\end{aligned}
\tag{4.7}
$$
For $A\ge1$, $(1+\sqrt A)^{-2p}\le A^{-p}$; hence (4.7) gives the lower bound in (4.4) with
$c_{F,\infty}:=a_s e^{-1}(1-2^{-p})/p$ (and $c_F:=\min\{c_{F,0},c_{F,\infty}\}$). $\square$

### 4.2 Upper bound in Theorem 3.1

Choose $t_0\in(0,1]$ small enough that
$$
t_0^{1/s}\le \frac{u_0}{2},\qquad
t_0\le \min\{u_0^s,(D)^{2s}\},\qquad D:=\operatorname{diam}_g(M)>0;
\tag{4.8}
$$
we first prove (3.2) for $0<t\le t_0$. Splitting the expectation (4.2) according to $t^{1/s}S\le u_0$, and using (2.2)--(2.3), gives
$$
\begin{aligned}
p_t^{(s)}(x,y)
&\le C_H\,\mathbb E\!\left[(t^{1/s}S)^{-\alpha}
 e^{-d_g(x,y)^2/(\gamma_+\,t^{1/s}S)}
 \mathbf 1_{\{t^{1/s}S\le u_0\}}\right]
 +C_L\,\mathbb P\!\left(S>\frac{u_0}{t^{1/s}}\right) \\
&\le C_H\,t^{-Q/2}F\!\left(\frac{d_g(x,y)^2}{\gamma_+\,t^{1/s}}\right)
 +C_L\,\mathbb P\!\left(S>\frac{u_0}{t^{1/s}}\right),
\end{aligned}
\tag{4.9}
$$
where we extended the first expectation to all $S>0$. Put
$$
A_+:=\frac{d_g(x,y)^2}{\gamma_+\,t^{1/s}}
=\frac{1}{\gamma_+}\left(\frac{d_s(x,y)}{\sqrt t}\right)^{2/s}.
\tag{4.10}
$$
By Lemma 4.1 and the bound $t^{1/s}\le u_0/2$,
$$
F(A_+)\le C_F(1+\sqrt{A_+})^{-2p}.
\tag{4.11}
$$
Now $\sqrt{A_+}=\gamma_+^{-1/2}(d_s/\sqrt t)^{1/s}$. Since
$r:=d_s/\sqrt t\ge0$ and $x\mapsto (1+x)^{-2p}$ is decreasing,
$$
(1+\gamma_+^{-1/2}r^{1/s})^{-2p}
\le \max\{1,\gamma_+^{p}\}\,(1+r^{1/s})^{-2p};
\tag{4.12}
$$
indeed, if $0<\gamma_+^{-1/2}\le1$ the ratio is bounded by
$\gamma_+^p$, and if $\gamma_+^{-1/2}>1$ the ratio is at most $1$.
For the tail term, (2.8) and $u_0/t^{1/s}\ge1$ give
$$
\mathbb P\!\left(S>\frac{u_0}{t^{1/s}}\right)
\le \frac{A_s}{s}\left(\frac{u_0}{t^{1/s}}\right)^{-s}
=\frac{A_s}{s}u_0^{-s}\,t.
\tag{4.13}
$$
Moreover, because $d_g(x,y)\le D$ and $t\le t_0\le D^{2s}$, we have
$D/t^{1/(2s)}\ge1$ and hence
$$
(1+r^{1/s})^{-2p}
\ge \left(1+\frac{D}{t^{1/(2s)}}\right)^{-2p}
\ge \left(2\frac{D}{t^{1/(2s)}}\right)^{-2p}
=2^{-2p}D^{-2p}\,t^{p/s}.
\tag{4.14}
$$
Multiplying by $t^{-Q/2}$ and using $p/s-Q/2=1$ yields
$$
t^{-Q/2}(1+r^{1/s})^{-2p}\ge 2^{-2p}D^{-2p}\,t.
\tag{4.15}
$$
Combining (4.9), (4.11), (4.12), (4.13) and (4.15) proves (3.2) for $0<t\le t_0$ with
$$
C'_0:=
C_H\,C_F\,\max\{1,\gamma_+^p\}
+C_L\,\frac{A_s}{s}u_0^{-s}\,2^{2p}D^{2p}.
\tag{4.16}
$$

### 4.3 Lower bound in Theorem 3.1

Again let $0<t\le t_0$ and set
$$
\delta:=\sqrt{\eta\,\gamma_-u_0},\qquad \eta:=\frac12,
\qquad A_-:=\frac{d_g(x,y)^2}{\gamma_-\,t^{1/s}}.
\tag{4.17}
$$
**Case 1: $d_g(x,y)\le\delta$.**

*Subcase 1a: $0\le A_-\le1$.* Restrict (4.2) to $S\in[1,2]$. Then
$t^{1/s}S\le2t^{1/s}\le u_0$ by (4.8), and
$e^{-A_-/S}\ge e^{-1}$. Hence by (2.2) and (2.7),
$$
\begin{aligned}
p_t^{(s)}(x,y)
&\ge c_H\,\mathbb E\!\left[(t^{1/s}S)^{-\alpha}
 e^{-A_-/S}\mathbf 1_{\{1\le S\le2\}}\right] \\
&\ge c_H\,t^{-Q/2}e^{-1}a_s\int_1^2 S^{-\alpha-1-s}\,dS
=c_H\,a_s\,e^{-1}\frac{1-2^{-p}}{p}\,t^{-Q/2}.
\end{aligned}
\tag{4.18}
$$
Since $(1+\sqrt{A_-})^{-2p}\le1$, this is (3.2) with the positive constant
$c_{L,0}:=c_H a_s e^{-1}(1-2^{-p})/p$ (after comparing with the $r$-profile as in (4.12)--(4.19) below).

*Subcase 1b: $A_->1$.* Since $d_g\le\delta$ and $\delta^2=\eta\gamma_-u_0$,
we have $t^{1/s}A_-=d_g^2/\gamma_-\le\eta u_0=u_0/2$. Restrict to
$S\in[A_-, \frac32 A_-]$. Then
$u=t^{1/s}S\le \frac32\eta u_0=\frac34u_0\le u_0$,
$S\ge1$, $e^{-A_-/S}\ge e^{-1}$, and (2.2), (2.7) yield
$$
\begin{aligned}
p_t^{(s)}(x,y)
&\ge c_H\,t^{-Q/2}\int_{A_-}^{3A_-/2}
 S^{-\alpha}e^{-A_-/S}f_s(S)\,dS \\
&\ge c_H\,a_s e^{-1}t^{-Q/2}
 \int_{A_-}^{3A_-/2}S^{-\alpha-1-s}\,dS \\
&=c_H\,a_s\,e^{-1}\frac{1-(3/2)^{-p}}{p}\,
 t^{-Q/2}A_-^{-p}.
\end{aligned}
\tag{4.19}
$$
Since $A_-\ge1$, $(1+\sqrt{A_-})^{-2p}\le A_-^{-p}$, so (4.19) gives the desired lower bound with
$c_{L,1}:=c_H a_s e^{-1}(1-(3/2)^{-p})/p$.

**Case 2: $d_g(x,y)>\delta$.** Put $V:=u_0/(2t^{1/s})\ge1$ (by (4.8)). Restrict (4.2) to $S\in[V,2V]$. Then $S\ge1$ and $u=t^{1/s}S\in[u_0/2,u_0]\subset(0,u_0]$. On this interval, by (2.2),
$$
p_u(x,y)\ge c_H\,u^{-\alpha}
 \exp\!\left(-\frac{d_g(x,y)^2}{\gamma_-u}\right)
\ge c_H\,u_0^{-\alpha}
 \exp\!\left(-\frac{2D^2}{\gamma_-u_0}\right)=:c_p>0.
\tag{4.20}
$$
Using the lower stable bound (2.7) for $S\ge1$,
$$
\mathbb P\!\left(V\le S\le 2V\right)
\ge \int_{V}^{2V} a_s S^{-1-s}\,dS
=\frac{a_s}{s}\left(1-2^{-s}\right)V^{-s}
=\frac{a_s}{s}2^s u_0^{-s}\left(1-2^{-s}\right)t .
\tag{4.21}
$$
Thus
$$
p_t^{(s)}(x,y)\ge c_p\,\frac{a_s}{s}2^s u_0^{-s}\left(1-2^{-s}\right)t=:c_{L,2,0}\,t.
\tag{4.22}
$$
On the other hand, because $d_g>\delta$ and $t\le t_0\le(\eta u_0)^s$, we have $\sqrt{A_-}=d_g/(\gamma_-^{1/2}t^{1/(2s)})\ge \sqrt{\eta u_0}\,t^{-1/(2s)}\ge1$, and therefore
$$
\begin{aligned}
t^{-Q/2}(1+\sqrt{A_-})^{-2p}
&\le t^{-Q/2}A_-^{-p}
=t^{-Q/2}\left(\frac{d_g^2}{\gamma_-t^{1/s}}\right)^{-p} \\
&=\gamma_-^p\,t\,d_g^{-2p}
\le \gamma_-^p\,\delta^{-2p}\,t.
\end{aligned}
\tag{4.23}
$$
Combining (4.22)--(4.23) gives the lower bound with
$c_{L,2}:=\gamma_-^{-p}\delta^{2p}c_{L,2,0}>0$.

Finally, to compare $(1+\sqrt{A_-})^{-2p}$ with the $r$-profile
$(1+r^{1/s})^{-2p}$, $r=d_s/\sqrt t$, note that
$\sqrt{A_-}=\gamma_-^{-1/2}r^{1/s}$; exactly as in (4.12),
$$
(1+\gamma_-^{-1/2}r^{1/s})^{-2p}
\ge \min\{1,\gamma_-^p\}\,(1+r^{1/s})^{-2p}.
\tag{4.24}
$$
Consequently, for $0<t\le t_0$,
$$
p_t^{(s)}(x,y)\ge c'_0\,
t^{-n/(2s)}\left(1+\left(\frac{d_s}{\sqrt t}\right)^{1/s}\right)^{-(n+2s)},
\qquad
c'_0:=\min\{c_{L,0},c_{L,1},c_{L,2}\}\min\{1,\gamma_-^p\}.
\tag{4.25}
$$

### 4.4 Extension to all $0<t\le1$ and explicit constants

For $t\in[t_0,1]$, the function
$$
H(x,y,t):=\frac{p_t^{(s)}(x,y)}
{t^{-Q/2}\left(1+d_s(x,y)/\sqrt t\right)^{-(Q+2)}}
\tag{4.26}
$$
is continuous and strictly positive on the compact set $M\times M\times[t_0,1]$: strict positivity of $p_t^{(s)}$ is archived Part VIII, Proposition 4.4 (or follows from (2.6) and strict positivity of the classical heat kernel), and the denominator is continuous and positive. Hence
$$
m_0:=\min_{M\times M\times[t_0,1]}H>0,\qquad
M_0:=\max_{M\times M\times[t_0,1]}H<\infty.
\tag{4.27}
$$
Using the comparison (0.3) between the two profiles in (3.1) and (3.2), we obtain (3.1) for all $0<t\le1$ with
$$
c:=\min\{m_0,\,c'_0\},\qquad
C:=\max\{M_0,\,2^{Q+2}C'_0\},
\tag{4.28}
$$
where $c'_0$ and $C'_0$ are given explicitly by (4.25) and (4.16), and $c_{L,j}$ by (4.18), (4.19), (4.23). This proves Theorem 3.1 with explicit constants in terms of $n,s,u_0,\gamma_\pm,c_H,C_H,c_L,C_L,c_L,A_s,a_s,D$. $\square$

---

## 5. Sharpness and the failure of Gaussian upper bounds

### 5.1 Exact diagonal asymptotics

**Proposition 5.1.** For every $0<s<1$,
$$
\lim_{t\downarrow0}\sup_{x\in M}\left|
\frac{p_t^{(s)}(x,x)}{t^{-n/(2s)}}-A_{n,s}
\right|=0,
\tag{5.1}
$$
with $A_{n,s}$ as in (0.4). In particular the diagonal exponent $t^{-Q/2}$ in (3.1) is sharp and its coefficient is independent of the geometry.

**Proof.** Write $\alpha=n/2$. By (4.2) and the change of variable $v=t^{1/s}u$,
$$
\frac{p_t^{(s)}(x,x)}{t^{-Q/2}}
=\int_0^\infty
\left[(t^{1/s}u)^{\alpha}p_{t^{1/s}u}(x,x)\right]
u^{-\alpha}f_s(u)\,du .
\tag{5.2}
$$
As $t\downarrow0$, the bracket tends to $(4\pi)^{-\alpha}$ for every fixed $u>0$ by (2.4), uniformly in $x$. By (2.2)--(2.3), for $0<t^{1/s}u\le u_0$ it is bounded by $C_H$; for $t^{1/s}u\ge u_0$ it is bounded by $C_L(t^{1/s}u)^\alpha$, hence uniformly by $C_L(1+t^{\alpha/s}u^\alpha)\le C'(1+u^\alpha)$ for $t\le1$. Since $u^{-\alpha}f_s(u)$ is integrable at $0$ (by the super-polynomial decay of $f_s$ at $0$) and at $\infty$ (since $f_s(u)\le A_s u^{-1-s}$ and $\alpha>0$), dominated convergence gives
$$
\frac{p_t^{(s)}(x,x)}{t^{-Q/2}}
\longrightarrow (4\pi)^{-\alpha}\int_0^\infty u^{-\alpha}f_s(u)\,du
=(4\pi)^{-\alpha}\mathbb E[S^{-\alpha}].
\tag{5.3}
$$
By (2.9), $\mathbb E[S^{-\alpha}]=\Gamma(\alpha/s)/(s\Gamma(\alpha))$. Substituting $\alpha=n/2$ gives precisely (0.4). $\square$

### 5.2 Off-diagonal scaling

From (3.1), for any fixed distinct $x,y\in M$, as $t\downarrow0$ we have
$d_s/\sqrt t\to\infty$, hence
$$
p_t^{(s)}(x,y)\asymp t^{-Q/2}\left(\frac{d_s}{\sqrt t}\right)^{-(Q+2)}
=t\,d_s^{-(Q+2)}=t\,d_g^{-(n+2s)}.
\tag{5.4}
$$
Thus the off-diagonal polynomial tail exponent $Q+2$ in the snowflake variable is also sharp.

### 5.3 No Gaussian upper bound in the snowflake distance

**Corollary 5.2.** Let $(M,g)$ be as above and fix distinct $x,y\in M$. For every constant $c>0$,
$$
\lim_{t\downarrow0}
\frac{p_t^{(s)}(x,y)}
{t^{-Q/2}\exp\!\left(-c\,d_s(x,y)^2/t\right)}
=+\infty .
\tag{5.5}
$$
Consequently, no estimate of the form
$p_t^{(s)}(x,y)\le C_c\,t^{-Q/2}\exp(-c\,d_s(x,y)^2/t)$
with $c>0$ and $C_c<\infty$ can hold for all $x,y$ and small $t$.

**Proof.** By (5.4), the numerator is $\asymp t\,d_s^{-(Q+2)}$ while the denominator is $t^{-Q/2}e^{-c d_s^2/t}$; their ratio is
$\asymp t^{Q/2+1}d_s^{-(Q+2)}e^{c d_s^2/t}\to+\infty$. $\square$

A Gaussian **lower** bound with positive constant $c$ is weaker than the polynomial lower bound in (3.1) and is not the distinguishing feature; the obstruction is that the snowflake heat kernel has polynomial (not Gaussian) tails in $d_s$, even though $t^{-Q/2}$ has the diagonal scaling of a second-order operator in dimension $Q$.

---

## 6. Dependence on curvature and geometry

**Corollary 6.1 (geometric parameter dependence).** Suppose in addition that for some $K\ge0$, $i_0>0$, $D_0>0$ and $v_0>0$,
$$
\operatorname{Ric}_g\ge-(n-1)K,\qquad
\operatorname{inj}_g(M)\ge i_0,\qquad
\operatorname{diam}_g(M)\le D_0,\qquad
\operatorname{Vol}_g(M)\ge v_0 .
\tag{6.1}
$$
Then the constants $c,C$ in Theorem 3.1 may be chosen to depend only on
$n,s,K,i_0,D_0,v_0$ (and not otherwise on $M,g$); in particular the constants are uniform over every class of closed $n$-manifolds satisfying (6.1).

**Proof.** Standard Li--Yau/Grigor'yan heat-kernel bounds and the Minakshisundaram--Pleijel parametrix give (2.2)--(2.4) with $u_0,c_H,C_H,c_L,C_L,\gamma_\pm$ depending only on $n,K,i_0,D_0,v_0$ (the lower bound near the diagonal uses the injectivity radius, the global upper/lower bounds use volume doubling and a lower volume bound). Inserting these constants into the proof of Theorem 3.1 yields the claim. $\square$

The theorem itself does not require curvature bounds; they are only a convenient geometric way to make the dependence of the constants explicit.

---

## 7. Flat torus specialization

On the flat torus $\mathbb T^n=\mathbb R^n/(2\pi\mathbb Z)^n$ with $\Delta_g=-\sum_i\partial_i^2$, the fractional heat kernel is the lattice periodization
$$
p_t^{(s)}(x,y)
=\frac{1}{(2\pi)^n}\sum_{k\in\mathbb Z^n}e^{-t|k|^{2s}}e^{ik\cdot(x-y)}
=\sum_{\ell\in\mathbb Z^n}G_{2s,t}(x-y+2\pi\ell),
\tag{7.1}
$$
where $G_{2s,t}$ is the Euclidean $2s$-stable heat kernel,
$G_{2s,t}(z)=t^{-n/(2s)}G_{2s,1}(z/t^{1/(2s)})$. The classical sharp bounds
$G_{2s,1}(z)\asymp (1+|z|)^{-n-2s}$ (with constants depending only on $n,s$) recover (3.2) with constants independent of the torus; this gives a concrete check of the uniformity in Corollary 6.1. The numerical script verifies the bounds and the exact diagonal coefficient on the circle $\mathbb S^1$ (the $n=1$ flat torus of circumference $2\pi$), where the Fourier series is evaluated deterministically.

---

## 8. Computational verification

The file `verify.py` performs deterministic mpmath/numpy checks and writes `verify_output.txt` ending in `ALL CHECKS PASSED`. The checks are corroborative, not substitutes for the proof:

1. The exact profile-comparison inequality (0.3) is checked numerically for several $s\in(0,1)$, $n\in\{1,2,3\}$ and a logarithmic grid of $r$; the analytic bounds $1\le \Phi_{n,s}/(1+r)^{-(Q+2)}\le2^{Q+2}$ hold.
2. The exact diagonal constant identity
   $A_{n,s}=(4\pi)^{-n/2}\Gamma(n/(2s))/(s\Gamma(n/2))$ is checked against the direct integral $\Gamma(\alpha/s)/(s\Gamma(\alpha))$ from (2.9) for several $n,s$.
3. On $\mathbb S^1$, the exact spectral sum
   $p_t^{(s)}(\theta)=\frac1{2\pi}\sum_{k\in\mathbb Z}e^{-t|k|^{2s}}e^{ik\theta}$
   is summed for several $s,t,\theta$; the ratio to the right side of (3.1) is finite and positive, and on the diagonal it converges to $A_{1,s}$ as $t\downarrow0$ (Proposition 5.1).
4. The off-diagonal scaling ratio $p_t^{(s)}(\theta)/(t\,d_g(\theta)^{-1-2s})$ is positive and stable for fixed $\theta\ne0$ as $t\downarrow0$.
5. The failure of the Gaussian upper bound (Corollary 5.2) is checked by following the ratio
   $\Phi_{n,s}(t,r)/e^{-c r^2}$ as $r\to\infty$ for $c>0$; it diverges as predicted.
6. The stable density bounds (2.7) are checked in the exactly solvable case $s=\frac12$, where $f_{1/2}(u)=\frac{1}{2\sqrt\pi}u^{-3/2}e^{-1/(4u)}$, and the negative-moment identity (2.9) is checked by quadrature for several $s$.

---

## 9. Scope and limitations

This report proves only the heat-kernel bounds (3.1)--(3.2) and their immediate sharpness consequences. It does **not**:

- compute the lower-order pseudodifferential symbol of the normalized Slobodeckij operator or its difference from $\Delta_g^s$ (archived Part VIII, open point 1);
- treat noncompact manifolds, manifolds with boundary, or $s\ge1$; the compactness assumption is essential for the lower bound for $u\ge u_0$ and for extending $t$ from $(0,t_0]$ to $(0,1]$;
- address the Heisenberg-group spectral fractional sub-Laplacian versus the Carnot--Carathéodory snowflake Slobodeckij form (archived Part VIII, open point 4);
- construct a curvature tensor or connection on the snowflake metric space (archived Part VIII, open point 3);
- claim optimal numerical values of the constants in (3.1); the constants are explicit in terms of the standard Harnack/Varadhan/stable-density inputs and of the compact-set extremum (4.27), but are not sharp numerical constants for a particular manifold. The exact diagonal coefficient (0.4) and the exponents $Q/2,Q+2$ are sharp.
- make any literature-priority claim.

---

## Appendix: summary of constants

Let $M_\alpha=\Gamma(\alpha/s)/(s\Gamma(\alpha))$, $\alpha=n/2$, $p=\alpha+s=s(Q+2)/2$. Define
$$
C_F=2^{2p}\max\{M_\alpha,A_s\Gamma(p)\},\qquad
c_F=\min\left\{a_s e^{-1}2^{-1-s-\alpha},\,
a_s e^{-1}\frac{1-2^{-p}}{p}\right\}.
$$
Let $t_0\le\min\{1,(u_0/2)^s,u_0^s,(\eta\gamma_-u_0)^s,D^{2s}\}$ with $\eta=\frac12$, $\delta^2=\eta\gamma_-u_0$, and set
$$
C'_0=C_H C_F\max\{1,\gamma_+^p\}
+C_L\frac{A_s}{s}u_0^{-s}2^{2p}D^{2p},
$$
$$
c'_0=\min\{c_{L,0},c_{L,1},c_{L,2}\}\min\{1,\gamma_-^p\},
$$
where
$$
c_{L,0}=c_H a_s e^{-1}\frac{1-2^{-p}}{p},\qquad
c_{L,1}=c_H a_s e^{-1}\frac{1-(3/2)^{-p}}{p},
$$
$$
c_{L,2}=\gamma_-^{-p}\delta^{2p}\,
 c_H\,u_0^{-\alpha}
 e^{-2D^2/(\gamma_-u_0)}\,
 \frac{a_s}{s}2^s u_0^{-s}(1-2^{-s}).
$$
Finally let $m_0,M_0$ be the compact-set extrema in (4.27); then (3.1) holds with $c=\min\{m_0,c'_0\}$ and $C=\max\{M_0,2^{Q+2}C'_0\}$.
