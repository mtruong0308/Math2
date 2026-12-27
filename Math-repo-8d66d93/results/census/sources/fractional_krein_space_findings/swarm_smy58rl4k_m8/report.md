# Pontryagin index one of the Caputo work form: the boundary ghost of the fractional oscillator of order $1<\alpha<2$

**Member:** `m8`, swarm `smy58rl4k`, direction `d5` (fractional Ostrogradsky ghosts).

**Status.** This report proves a complete, self-contained theorem on the exact negative index
(Pontryagin index) of the symmetrized Caputo-derivative work form on $H^1(0,T)$, and applies it
to the Caputo fractional oscillator of order $1<\alpha<2$. All statements below are proved here;
imported classical and archived facts are separated in §6 and in `sources.md`.
A deterministic verification script `verify.py` was run; its saved output `verify_output.txt`
ends in `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 0. Summary of results

Let $T>0$, $\beta\in(0,1)$, and let $H^1(0,T)$ be the real Sobolev space. For $v\in H^1(0,T)$
write the Caputo derivative of order $\beta$ as

$$
{}^C D_{0+}^{\beta}v(t)=\frac{1}{\Gamma(1-\beta)}\int_0^t (t-s)^{-\beta}v'(s)\,ds,
\qquad t\in(0,T),
\tag{0.1}
$$

and define the **Caputo work form**

$$
q_\beta(v):=\int_0^T v(t)\,{}^C D_{0+}^{\beta}v(t)\,dt
=\frac{1}{\Gamma(1-\beta)}\int_0^T v(t)\int_0^t (t-s)^{-\beta}v'(s)\,ds\,dt .
\tag{0.2}
$$

Let $b_\beta$ be its symmetric polarization,
$b_\beta(v,w)=\tfrac12\big(q_\beta(v+w)-q_\beta(v)-q_\beta(w)\big)$.
Let $\tilde v$ be the extension of $v$ by zero to $\mathbb R$, with Fourier transform
$\widehat{\tilde v}(\xi)=\int_{\mathbb R}e^{-i\xi t}\tilde v(t)\,dt$, and put

$$
P_\beta(v,w):=\frac{\cos(\pi\beta/2)}{2\pi}\int_{\mathbb R}|\xi|^{\beta}\,
   \widehat{\tilde v}(\xi)\,\overline{\widehat{\tilde w}(\xi)}\,d\xi,
\qquad
L_\beta(v):=\int_0^T v(t)\,t^{-\beta}\,dt .
\tag{0.3}
$$

**Theorem A (boundary-defect identity).** For all $v,w\in H^1(0,T)$,

$$
\boxed{\;
b_\beta(v,w)=P_\beta(v,w)-\frac{1}{2\Gamma(1-\beta)}
   \bigl(v(0)\,L_\beta(w)+w(0)\,L_\beta(v)\bigr).
\;}
\tag{0.4}
$$

In particular, for $v=w$,

$$
q_\beta(v)=P_\beta(v)-\frac{v(0)}{\Gamma(1-\beta)}\,L_\beta(v),
\qquad P_\beta(v):=P_\beta(v,v).
\tag{0.5}
$$

**Theorem B (exact Pontryagin index).** Fix $T>0$ and $\beta\in(0,1)$. Then:

1. $P_\beta$ is a positive-definite symmetric bilinear form on $H^1(0,T)$.
2. For every $v\in H^1(0,T)$ with $v(0)=0$,
   $q_\beta(v)=P_\beta(v)\ge 0$, with equality if and only if $v\equiv0$.
3. The vector $v_*(t):=1-t/T$ satisfies
   $$
   q_\beta(v_*)=-\frac{T^{1-\beta}}{\Gamma(4-\beta)}<0 .
   \tag{0.6}
   $$
4. Consequently the symmetric form $b_\beta$ on $H^1(0,T)$ has negative index exactly $1$,
   positive index infinite, and empty radical. More precisely, there is a $b_\beta$-orthogonal
   decomposition
   $$
   H^1(0,T)=H_0\oplus\mathbb R u_-,\qquad
   H_0=\{v\in H^1(0,T):v(0)=0\},\quad
   q_\beta|_{H_0}>0,\quad q_\beta(u_-)<0 .
   \tag{0.7}
   $$
   Thus $b_\beta$ is a Pontryagin form of index $1$; the hyperplane $H_0$ is a maximal
   nonnegative subspace. After completion in the norm induced by (0.7), $(H^1(0,T),b_\beta)$
   yields a Pontryagin space $\Pi_\beta$ of index $1$.
5. On the two-dimensional space of affine functions $v(t)=a+bt$,
   $$
   q_\beta(a+bt)=\frac{b}{\Gamma(2-\beta)}
   \left(\frac{aT^{2-\beta}}{2-\beta}+\frac{bT^{3-\beta}}{3-\beta}\right),
   \tag{0.8}
   $$
   with symmetric matrix determinant
   $-\dfrac{T^{4-2\beta}}{4\Gamma(3-\beta)^2}<0$; its signature is $(1,1)$.
6. For the Riemann--Liouville derivative
   ${}^{RL}D_{0+}^{\beta}v:=\dfrac{d}{dt}I_{0+}^{1-\beta}v$ one has, for every $v\in H^1(0,T)$,
   $$
   \int_0^T v(t)\,{}^{RL}D_{0+}^{\beta}v(t)\,dt=P_\beta(v)\ge0,
   \tag{0.9}
   $$
   with equality iff $v\equiv0$.

**Theorem C (Caputo oscillator of order $1<\alpha<2$: boundary ghost and energy increase).**
Let $\beta\in(0,1)$, $\alpha=1+\beta\in(1,2)$, $\omega>0$, $a>0$. Let
$x\in C^2([0,T])$ solve the Caputo fractional oscillator equation

$$
\ddot x(t)+\omega^2 x(t)+a\,{}^C D_{0+}^{\alpha}x(t)=0,
\qquad t\in(0,T),
\tag{0.10}
$$

and let $H(t):=\frac12\bigl(\dot x(t)^2+\omega^2x(t)^2\bigr)$.
Then, for every $T$ in the existence interval,

$$
\boxed{\;
H(T)-H(0)=-a\,q_\beta(\dot x)
=-a\,P_\beta(\dot x)+\frac{a\,\dot x(0)}{\Gamma(1-\beta)}
  \int_0^T\dot x(t)\,t^{-\beta}\,dt ,
\;}
\tag{0.11}
$$

where $q_\beta$ and $P_\beta$ act on the interval $[0,T]$. Consequences:

1. If $\dot x(0)=0$, then $H(T)\le H(0)$ for all $T$, with equality if and only if $x\equiv0$.
2. If $x(0)\dot x(0)>0$, then, as $T\downarrow0$,
   $$
   H(T)-H(0)=\frac{a\,\omega^2 x(0)\dot x(0)}{\Gamma(3-\beta)}\,
      T^{2-\beta}+o(T^{2-\beta})>0 .
   \tag{0.12}
   $$
   In particular the fractional order range $1<\alpha<2$ is **not** passively dissipative:
   solutions with outward initial velocity gain energy at small times.

**Proposition D (comparison with the Pais--Uhlenbeck ghost).** Let $\omega_1,\omega_2>0$ and
consider the fourth-order Pais--Uhlenbeck Lagrangian

$$
L_{\rm PU}=\frac12\ddot q^2-\frac{\omega_1^2+\omega_2^2}{2}\dot q^2
           +\frac{\omega_1^2\omega_2^2}{2}q^2 .
\tag{0.13}
$$

On its four-dimensional Ostrogradsky phase space with coordinates
$Q_1=q$, $Q_2=\dot q$, $P_1=-(\omega_1^2+\omega_2^2)\dot q-\dddot q$, $P_2=\ddot q$,
the canonical Ostrogradsky Hamiltonian is

$$
H_{\rm PU}=P_1Q_2+\frac12P_2^2+\frac{\omega_1^2+\omega_2^2}{2}Q_2^2
           -\frac{\omega_1^2\omega_2^2}{2}Q_1^2 .
\tag{0.14}
$$

Its symmetric matrix has determinant $\omega_1^2\omega_2^2>0$ and signature $(2,2)$
(negative index $2$) for all $\omega_1,\omega_2>0$.

Thus the local fourth-order Ostrogradsky/Pais--Uhlenbeck ghost carries two negative squares
(one negative-energy canonical oscillator), while the fractional Caputo work form of every
order $1<\alpha<2$ carries exactly one negative square, localized on the single boundary
direction detected by $v(0)L_\beta(v)$. The fractional ghost is therefore a rank-one
**boundary ghost**, not a canonical Ostrogradsky pair.

---

## 1. Definitions and elementary boundedness

Throughout, $H^1(0,T)$ is the real Sobolev space with the standard norm
$\|v\|_{H^1}^2=\|v\|_{L^2}^2+\|v'\|_{L^2}^2$, and $H_0^1(0,T)$ is the closure of
$C_c^\infty(0,T)$ in $H^1(0,T)$. Every $v\in H^1(0,T)$ has a continuous representative, so
$v(0)$ and $v(T)$ are well defined, and $v$ is bounded.

For $\beta\in(0,1)$, define the kernel
$$
k_\beta(t):=\frac{t_+^{-\beta}}{\Gamma(1-\beta)}
=\begin{cases}t^{-\beta}/\Gamma(1-\beta),&t>0,\\ 0,&t\le0.\end{cases}
\tag{1.1}
$$
Then $k_\beta\in L^1(0,T)$ and $(k_\beta*_{\mathbb R}(v'\mathbf 1_{(0,T)}))(t)
=I_{0+}^{1-\beta}v'(t)$ on $(0,T)$. In particular the Caputo derivative (0.1) is defined
a.e. and satisfies $${}^C D_{0+}^{\beta}v\in L^2(0,T)$. Indeed, by Young's inequality on
$(0,T)$,
$$
\|{}^C D_{0+}^{\beta}v\|_{L^2(0,T)}
\le \|k_\beta\|_{L^1(0,T)}\,\|v'\|_{L^2(0,T)}
=\frac{T^{1-\beta}}{(1-\beta)\Gamma(1-\beta)}\,\|v'\|_{L^2(0,T)} .
\tag{1.2}
$$
Consequently
$$
|q_\beta(v)|\le \|v\|_{L^2}\|{}^C D_{0+}^{\beta}v\|_{L^2}
\le C_T\,\|v\|_{H^1}^2,
\qquad
C_T:=\frac{T^{1-\beta}}{(1-\beta)\Gamma(1-\beta)},
\tag{1.3}
$$
so $q_\beta$ is a bounded quadratic form on $H^1(0,T)$; by polarization $b_\beta$ is a bounded
symmetric bilinear form. Moreover $L_\beta(v)=\int_0^T v(t)t^{-\beta}dt$ is well defined and
bounded on $H^1(0,T)$ because $v\in C([0,T])$ and $t^{-\beta}\in L^1(0,T)$:
$$
|L_\beta(v)|\le \|v\|_{C([0,T])}\,\frac{T^{1-\beta}}{1-\beta}
\le C_T'\,\|v\|_{H^1}.
\tag{1.4}
$$
Finally, for $v,w\in C^1([0,T])$,
$$
b_\beta(v,w)=\frac12\int_0^T\bigl(v\,{}^C D_{0+}^{\beta}w
+w\,{}^C D_{0+}^{\beta}v\bigr)\,dt .
\tag{1.5}
$$

## 2. Proof of Theorem A

We first prove (0.4) for $v,w\in C^1([0,T])$ and then extend by density.

**Step 1: distributional identity.** Extend $v$ by zero to $\tilde v\in L^\infty(\mathbb R)$.
Its distributional derivative is
$$
\tilde v'=v'\,\mathbf 1_{(0,T)}+v(0)\,\delta_0-v(T)\,\delta_T .
\tag{2.1}
$$
For $t\in(0,T)$ we have $(k_\beta*\delta_T)(t)=0$, hence
$$
(k_\beta*\tilde v')(t)=
\frac{1}{\Gamma(1-\beta)}\int_0^t(t-s)^{-\beta}v'(s)\,ds
+\frac{v(0)}{\Gamma(1-\beta)}t^{-\beta}
={}^C D_{0+}^{\beta}v(t)+v(0)\,k_\beta(t).
\tag{2.2}
$$
Therefore, integrating over $(0,T)$ and using that $\tilde v$ is supported in $[0,T]$,
$$
q_\beta(v)
=\int_{\mathbb R}\tilde v(t)\,(k_\beta*\tilde v')(t)\,dt
-\frac{v(0)}{\Gamma(1-\beta)}L_\beta(v).
\tag{2.3}
$$

**Step 2: Plancherel evaluation of the first term.** With the Fourier convention
$\widehat f(\xi)=\int_{\mathbb R}e^{-i\xi t}f(t)dt$, the tempered distribution $k_\beta$
has Fourier transform
$$
\widehat{k_\beta}(\xi)=(i\xi)^{\beta-1}
=|\xi|^{\beta-1}e^{i(\beta-1)\frac{\pi}{2}\operatorname{sgn}\xi},
\qquad \xi\ne0,
\tag{2.4}
$$
the boundary value from the lower half-plane (equivalently
$\int_0^\infty t^{-\beta}e^{-i\xi t}dt
=\Gamma(1-\beta)(i\xi)^{\beta-1}$ for $\operatorname{Im}\xi<0$). Formula (2.4) is also
checked symbolically in `verify.py`. Since $\widehat{\tilde v'}(\xi)=i\xi\,\widehat{\tilde v}(\xi)$
distributionally,
$$
\widehat{k_\beta}(\xi)\,\widehat{\tilde v'}(\xi)
=(i\xi)^\beta\,\widehat{\tilde v}(\xi),
\qquad
(i\xi)^\beta=|\xi|^\beta e^{i\frac{\pi\beta}{2}\operatorname{sgn}\xi}.
\tag{2.5}
$$
For $v\in C^1([0,T])$ one has $|\widehat{\tilde v}(\xi)|\le C(1+|\xi|)^{-1}$, so
$|\xi|^\beta|\widehat{\tilde v}(\xi)|^2\le C'|\xi|^{\beta-2}$ is integrable at infinity
because $\beta<1$, and integrable at zero because $\beta>-1$. Plancherel gives
$$
\int_{\mathbb R}\tilde v\,(k_\beta*\tilde v')
=\frac{1}{2\pi}\int_{\mathbb R}\overline{\widehat{\tilde v}(\xi)}\,(i\xi)^\beta
   \widehat{\tilde v}(\xi)\,d\xi .
\tag{2.6}
$$
Since $v$ is real, $\widehat{\tilde v}(-\xi)=\overline{\widehat{\tilde v}(\xi)}$; the odd
imaginary part of $(i\xi)^\beta$ cancels in the symmetric integral, leaving
$$
\int_{\mathbb R}\tilde v\,(k_\beta*\tilde v')
=\frac{\cos(\pi\beta/2)}{2\pi}\int_{\mathbb R}|\xi|^\beta
  |\widehat{\tilde v}(\xi)|^2\,d\xi
=P_\beta(v).
\tag{2.7}
$$
Inserting (2.7) into (2.3) gives (0.5) for $C^1$ functions. Polarization gives
$$
b_\beta(v,w)=P_\beta(v,w)-\frac{1}{2\Gamma(1-\beta)}
  \bigl(v(0)L_\beta(w)+w(0)L_\beta(v)\bigr)
\tag{2.8}
$$
on $C^1\times C^1$.

**Step 3: density.** Both sides of (2.8) extend continuously to $H^1(0,T)\times H^1(0,T)$:
$b_\beta$ by (1.3)–(1.4), the boundary term by (1.4) and the trace bound
$|v(0)|\le C\|v\|_{H^1}$, and $P_\beta$ because on $C^1$ it equals the bounded expression
$b_\beta+$ (boundary term). Since $C^1([0,T])$ is dense in $H^1(0,T)$, (2.8) holds on all of
$H^1(0,T)$. This proves Theorem A. $\square$

## 3. Proof of Theorem B

**Part 1.** From (0.3), $P_\beta(v)=\frac{\cos(\pi\beta/2)}{2\pi}
\int_{\mathbb R}|\xi|^\beta|\widehat{\tilde v}(\xi)|^2d\xi$ with
$\cos(\pi\beta/2)>0$ for $\beta\in(0,1)$. It is finite by Theorem A and the boundedness of
$b_\beta$ and the boundary term. If $P_\beta(v)=0$, then $\widehat{\tilde v}(\xi)=0$ for
a.e. $\xi\ne0$, hence $\tilde v=0$ a.e., hence $v=0$ in $H^1(0,T)$. Thus $P_\beta$ is positive
definite.

**Part 2.** If $v(0)=0$, formula (0.5) gives $q_\beta(v)=P_\beta(v)\ge0$; equality iff $v=0$.

**Part 3.** For $v_*(t)=1-t/T$ one has $v_*'(t)=-1/T$ and
$$
{}^C D_{0+}^{\beta}v_*(t)
=-\frac{t^{1-\beta}}{T\,\Gamma(2-\beta)} .
\tag{3.1}
$$
Therefore
$$
\begin{aligned}
q_\beta(v_*)
&=-\frac{1}{T\,\Gamma(2-\beta)}
   \int_0^T\left(1-\frac tT\right)t^{1-\beta}\,dt \\
&=-\frac{T^{1-\beta}}{\Gamma(2-\beta)}
   \left(\frac{1}{2-\beta}-\frac{1}{3-\beta}\right)
=-\frac{T^{1-\beta}}{(2-\beta)(3-\beta)\Gamma(2-\beta)}
=-\frac{T^{1-\beta}}{\Gamma(4-\beta)}<0,
\end{aligned}
\tag{3.2}
$$
using $(2-\beta)\Gamma(2-\beta)=\Gamma(3-\beta)$ and
$(3-\beta)\Gamma(3-\beta)=\Gamma(4-\beta)$. This proves (0.6).

**Part 4.** Let $\kappa_-$ denote the negative index of $b_\beta$ (maximal dimension of a
subspace on which $q_\beta<0$). Since $H_0=\{v(0)=0\}$ has codimension $1$ and
$q_\beta|_{H_0}$ is positive definite by Part 2, every two-dimensional subspace of
$H^1(0,T)$ meets $H_0$ nontrivially; hence no two-dimensional subspace is $q_\beta$-negative
definite, so $\kappa_-\le1$. Since $q_\beta(v_*)<0$, $\kappa_-=1$. The positive index is
infinite because $H_0$ is infinite-dimensional and $q_\beta|_{H_0}>0$.

**Nondegeneracy and decomposition.** Let $b_0:=b_\beta|_{H_0}$. It is a positive-definite
symmetric bilinear form on the Hilbert space $H_0$ (closed in $H^1$ since evaluation at $0$
is continuous). By the Riesz representation theorem there is $h_0\in H_0$ such that
$b_0(h_0,h)=b_\beta(v_*,h)$ for every $h\in H_0$. Put $u_-:=v_*-h_0$. Then
$b_\beta(u_-,h)=0$ for all $h\in H_0$, and, writing $q_\beta(v_*)=q_\beta(u_-+h_0)
=q_\beta(u_-)+q_\beta(h_0)$ (the cross term vanishes), we obtain
$$
q_\beta(u_-)=q_\beta(v_*)-q_\beta(h_0)<0,
\tag{3.3}
$$
since $q_\beta(h_0)\ge0$ and $q_\beta(v_*)<0$. Thus
$H^1(0,T)=H_0\oplus\mathbb R u_-$ with both summands $b_\beta$-orthogonal and
$q_\beta|_{H_0}>0$, $q_\beta(u_-)<0$.

If $u\in H^1(0,T)$ belongs to the radical of $b_\beta$, write $u=h+t v_*$ with $h\in H_0$,
$t\in\mathbb R$. Testing against all $w\in H_0$ gives
$0=b_\beta(h,w)+t\,b_\beta(v_*,w)=b_\beta(h+t h_0,w)$, hence $h=-t h_0$ by definiteness of
$b_0$, i.e. $u=t(v_*-h_0)=t u_-$. Then $0=b_\beta(u,u)=t^2q_\beta(u_-)$ forces $t=0$, so
$u=0$. Thus $b_\beta$ is nondegenerate. Completing with respect to the norm defined by the
orthogonal decomposition (0.7),
$$
\|h+t u_-\|^2:=q_\beta(h)+|t|^2\,|q_\beta(u_-)|,
\qquad h\in H_0,\ t\in\mathbb R,
$$
produces a Pontryagin space $\Pi_\beta$ of index $1$ whose indefinite inner product extends
$b_\beta$. This proves (0.7) and Part 4.

**Part 5.** For $v(t)=a+bt$, $v'(t)=b$ and
${}^C D_{0+}^{\beta}(a+bt)=b\,t^{1-\beta}/\Gamma(2-\beta)$ (the Caputo derivative of a
constant vanishes). Integrating,
$$
q_\beta(a+bt)=\frac{b}{\Gamma(2-\beta)}
\left(\frac{aT^{2-\beta}}{2-\beta}+\frac{bT^{3-\beta}}{3-\beta}\right).
\tag{3.4}
$$
As a quadratic form in $(a,b)$ its symmetric matrix is
$$
M=
\begin{pmatrix}
0&\dfrac{T^{2-\beta}}{2(2-\beta)\Gamma(2-\beta)}\\[2mm]
\dfrac{T^{2-\beta}}{2(2-\beta)\Gamma(2-\beta)}&
\dfrac{T^{3-\beta}}{(3-\beta)\Gamma(2-\beta)}
\end{pmatrix}
=
\begin{pmatrix}
0&\dfrac{T^{2-\beta}}{2\Gamma(3-\beta)}\\[2mm]
\dfrac{T^{2-\beta}}{2\Gamma(3-\beta)}&
\dfrac{T^{3-\beta}}{(3-\beta)\Gamma(2-\beta)}
\end{pmatrix},
\tag{3.5}
$$
whose determinant is
$$
\det M=-\frac{T^{4-2\beta}}{4\Gamma(3-\beta)^2}<0.
\tag{3.6}
$$
A real symmetric $2\times2$ matrix with negative determinant has signature $(1,1)$.

**Part 6.** For $v\in C^1([0,T])$, the Riemann--Liouville derivative is
$$
{}^{RL}D_{0+}^{\beta}v(t)=\frac{d}{dt}I_{0+}^{1-\beta}v(t)
=I_{0+}^{1-\beta}v'(t)+\frac{v(0)}{\Gamma(1-\beta)}t^{-\beta}
={}^C D_{0+}^{\beta}v(t)+v(0)k_\beta(t).
\tag{3.7}
$$
Integrating against $v$ and using (0.5) yields
$\int_0^T v\,{}^{RL}D_{0+}^{\beta}v\,dt=q_\beta(v)+\frac{v(0)}{\Gamma(1-\beta)}L_\beta(v)
=P_\beta(v)\ge0$, with equality iff $v=0$ by Part 1. Density extends the identity to
$H^1(0,T)$. This proves Theorem B. $\square$

**Remark 3.1 (sharp transition at the integer order $\alpha=1$).**
For the oscillator of order $\alpha$ the work form of the Caputo term is
$q_\beta(\dot x)$ with $\beta=\alpha-1$ when $1<\alpha<2$, but it is
$\int_0^T v(t)\,I_{0+}^{1-\alpha}v(t)\,dt$ when $0<\alpha<1$. In the latter range the
archived positive-work-form theorem (Volume I, Part V, Theorem 3.2) makes it positive
definite on velocity space. At $\alpha=1$ the work form is $\int_0^T v^2\,dt>0$. Thus
$$
\begin{array}{c|c|c}
\text{order }\alpha & \text{work form in }v=\dot x & \text{negative index}\\ \hline
0<\alpha<1 & \int_0^T v\,I_{0+}^{1-\alpha}v\,dt & 0\ (\text{positive definite})\\
\alpha=1 & \int_0^T v^2\,dt & 0\\
1<\alpha<2 & \int_0^T v\,{}^C D_{0+}^{\alpha-1}v\,dt & 1\ (\text{Theorem B})
\end{array}
\tag{3.8}
$$
The transition occurs exactly at $\alpha=1$; for every order just above $1$ the form is
indefinite, and its negative part has rank one in the sense of index $1$.

## 4. Proof of Theorem C

Let $x\in C^2([0,T])$ solve (0.10), and put $v=\dot x\in C^1([0,T])$. Multiplying (0.10)
by $\dot x$ and integrating over $[0,T]$ gives
$$
\int_0^T\dot x\,\ddot x\,dt=\frac12\bigl(\dot x(T)^2-\dot x(0)^2\bigr),
\qquad
\int_0^T\omega^2x\dot x\,dt=\frac{\omega^2}{2}\bigl(x(T)^2-x(0)^2\bigr),
$$
hence
$$
H(T)-H(0)+a\int_0^T v(t)\,{}^C D_{0+}^{\alpha}x(t)\,dt=0.
\tag{4.1}
$$
For $\alpha=1+\beta\in(1,2)$, the Caputo derivative is
$$
{}^C D_{0+}^{1+\beta}x(t)=I_{0+}^{2-(1+\beta)}x''(t)
=I_{0+}^{1-\beta}v'(t)={}^C D_{0+}^{\beta}v(t).
\tag{4.2}
$$
Inserting (4.2) into (4.1) yields (0.11). The representation
$-aP_\beta(v)+a\,\frac{v(0)}{\Gamma(1-\beta)}L_\beta(v)$ is Theorem A.

**Part 1.** If $\dot x(0)=v(0)=0$, then by Theorem B(2)
$q_\beta(v)=P_\beta(v)\ge0$, with equality iff $v\equiv0$. Then $x$ is constant, and (0.10)
gives $\omega^2x=0$, so $x\equiv0$. Thus $H(T)-H(0)=-a\,q_\beta(v)\le0$.

**Part 2.** Assume $x_0:=x(0)$ and $v_0:=\dot x(0)$ satisfy $x_0v_0>0$. Since $x\in C^2$,
$|x''|\le M$ on $[0,T]$, so
$$
\bigl|{}^C D_{0+}^{1+\beta}x(t)\bigr|
=\left|\frac{1}{\Gamma(1-\beta)}\int_0^t(t-s)^{-\beta}x''(s)\,ds\right|
\le \frac{M\,t^{1-\beta}}{\Gamma(2-\beta)}\longrightarrow0
\quad(t\downarrow0).
\tag{4.3}
$$
Evaluating (0.10) at $t=0$ therefore gives $x''(0)=-\omega^2x_0$. Taylor's theorem gives
$v(t)=\dot x(t)=v_0-\omega^2x_0\,t+r(t)$ with $r(t)=o(t)$ and $r'(t)=o(1)$ as $t\downarrow0$.
For the affine function $\ell(t):=v_0-\omega^2x_0t$, formula (0.8) gives
$$
q_\beta(\ell)
=-\frac{\omega^2x_0v_0}{\Gamma(3-\beta)}\,T^{2-\beta}
+O(T^{3-\beta}).
\tag{4.4}
$$
We claim $q_\beta(v)-q_\beta(\ell)=o(T^{2-\beta})$. To see this, write $v=\ell+r$ with
$r(0)=0$. By (0.4) and $r(0)=0$,
$$
q_\beta(v)-q_\beta(\ell)
=2P_\beta(r,\ell)+P_\beta(r)-\frac{\ell(0)}{\Gamma(1-\beta)}L_\beta(r).
\tag{4.5}
$$
Because $r(t)=o(t)$ and $r'(t)=o(1)$ uniformly on $[0,T]$ as $T\downarrow0$, for every
$\varepsilon>0$ and all sufficiently small $T$ we have $|r(t)|\le\varepsilon t\le\varepsilon T$
and $|r'(t)|\le\varepsilon$ on $[0,T]$. Hence $\|r\|_{L^2}\le\varepsilon T^{3/2}$,
$\|r'\|_{L^2}\le\varepsilon T^{1/2}$, and by (1.2)
$\|{}^C D_{0+}^{\beta}r\|_{L^2}\le C\varepsilon T^{3/2-\beta}$. Since $r(0)=0$, Theorem B(2)
gives $P_\beta(r)=q_\beta(r)$, and (1.3) yields
$$
P_\beta(r)\le \|r\|_{L^2}\|{}^C D_{0+}^{\beta}r\|_{L^2}
\le C'\varepsilon^2 T^{3-\beta}=o(T^{2-\beta}),
\qquad
|L_\beta(r)|\le\varepsilon\int_0^T t^{1-\beta}dt
=\frac{\varepsilon T^{2-\beta}}{2-\beta}=o(T^{2-\beta}).
\tag{4.5a}
$$
Moreover $P_\beta(\ell)=q_\beta(\ell)+\frac{\ell(0)}{\Gamma(1-\beta)}L_\beta(\ell)=O(T^{1-\beta})$
by (4.4), so Cauchy--Schwarz for the positive form $P_\beta$ gives
$|P_\beta(r,\ell)|\le P_\beta(r)^{1/2}P_\beta(\ell)^{1/2}=o(T^{2-\beta})$.
Thus the right-hand side of (4.5) is $o(T^{2-\beta})$, i.e.
$q_\beta(v)=q_\beta(\ell)+o(T^{2-\beta})$. Combining with (0.11) and (4.4),
$$
H(T)-H(0)
=\frac{a\,\omega^2x_0v_0}{\Gamma(3-\beta)}T^{2-\beta}+o(T^{2-\beta})>0
\quad(T\ll1),
\tag{4.6}
$$
because $2-\beta\in(1,2)$ and $a\omega^2x_0v_0>0$. This proves (0.12) and Theorem C.
(Standard local $C^2$ existence for the linear Caputo problem (0.10) is classical; see
`sources.md`.) $\square$

**Remark 4.1 (explicit counterexample to passivity for $1<\alpha<2$).**
Take $x(0)=v_0=1$ (both positive). By (0.12),
$$
H(T)-H(0)=\frac{a\omega^2}{\Gamma(3-\beta)}\,T^{2-\beta}+o(T^{2-\beta})>0
\quad\text{for all sufficiently small }T>0.
$$
Thus the naive extrapolation of the $0<\alpha<1$ passivity theorem to $1<\alpha<2$ is false;
the exact obstruction is the rank-one boundary term in (0.4). At the level of quadratic forms,
$v_*(t)=1-t/T$ gives $q_\beta(v_*)=-T^{1-\beta}/\Gamma(4-\beta)<0$.

## 5. Proof of Proposition D

For $L=L_{\rm PU}$ the Ostrogradsky momenta are
$$
P_2=\frac{\partial L}{\partial\ddot q}=\ddot q,\qquad
P_1=\frac{\partial L}{\partial\dot q}-\frac{d}{dt}\frac{\partial L}{\partial\ddot q}
=-(\omega_1^2+\omega_2^2)\dot q-\dddot q .
\tag{5.1}
$$
With $Q_1=q$, $Q_2=\dot q$,
$$
H_{\rm PU}=P_1Q_2+P_2^2-L
=P_1Q_2+\frac12P_2^2+\frac{\omega_1^2+\omega_2^2}{2}Q_2^2
-\frac{\omega_1^2\omega_2^2}{2}Q_1^2 .
\tag{5.2}
$$
In the ordered coordinates $(Q_1,Q_2,P_1,P_2)$, $H_{\rm PU}=\frac12 x^{T}Gx$ with
$$
G=\begin{pmatrix}
-\omega_1^2\omega_2^2&0&0&0\\
0&\omega_1^2+\omega_2^2&1&0\\
0&1&0&0\\
0&0&0&1
\end{pmatrix}.
\tag{5.3}
$$
The block decomposition
$\{Q_1\}\oplus\{Q_2,P_1\}\oplus\{P_2\}$ gives:
the $1\times1$ block $-\omega_1^2\omega_2^2<0$ (one negative square);
the $2\times2$ block $\begin{pmatrix}\omega_1^2+\omega_2^2&1\\1&0\end{pmatrix}$ has
determinant $-1<0$, hence signature $(1,1)$; the $1\times1$ block $1>0$. Therefore
$\operatorname{sig}G=(2,2)$ and $\det G=\omega_1^2\omega_2^2>0$. The Hamilton equations
reproduce the Pais--Uhlenbeck equation
$\ddddot q+(\omega_1^2+\omega_2^2)\ddot q+\omega_1^2\omega_2^2q=0$; hence $\operatorname{ind}_-G=2$.
This proves Proposition D. $\square$

**Remark 5.1 (sharp contrast).** The comparison is between exact negative-index counts of
the respective quadratic forms, not a claim of a canonical transformation between them:

| object | underlying space | negative index |
|---|---|---|
| local Pais--Uhlenbeck canonical energy $H_{\rm PU}$ | $\mathbb R^4$ | $2$ |
| Caputo work form $q_\beta$, $1<\alpha<2$ | $\int_0^T v\,{}^C D^\beta v$ on $H^1(0,T)$, $\beta=\alpha-1$ | $1$ |

The fractional form is infinite-dimensional yet has finite index $1$, independent of
$\beta\in(0,1)$ and $T>0$; its negative part is a single boundary square. The local
fourth-order Ostrogradsky ghost has two negative squares (one negative-energy oscillator
canonical pair). Thus the two inertia counts are different: the negative part is a
two-dimensional canonical-energy negative space locally, and the single boundary square
(0.4) in the fractional case.

## 6. Relation to archived work, scope, limitations, and what is not claimed

**Archived inputs (not re-proved here).**
- Volume I (`results/relativistic_mechanics_findings.tex`), Part V, Theorem 3.2 and Corollary 3.3:
  for $0<\alpha<1$ the Caputo work form
  $\mathcal W_T[v]=\int_0^T v\,{}^CD_{0+}^\alpha x\,dt$ is positive semidefinite with the
  kernel representation $\frac{1}{2\Gamma(1-\alpha)}\iint
  \tilde v(s)\tilde v(t)|s-t|^{-\alpha}ds\,dt\ge0$. This is the $0<\alpha<1$ entry of
  table (3.8); it is imported, not reproved.
- Volume I, Part V, Open problems item 3: "Orders $\alpha\in(1,2)$ ... may produce inertial/ghost
  modes, and change the number of turning points and the sign of the instantaneous power.
  A complete classification for $0<\alpha<2$ is open." Theorem C and table (3.8) settle
  the exact quadratic-form sign and the negative-index count for the linear fractional
  oscillator work form in this open range.
- Volume I, Part V, Proposition 3.1 and Theorem 2.5: local $\alpha=2$ Ostrogradsky ghost and the
  $1<\alpha<2$ Caputo quadratic-action Euler--Lagrange degeneracy. They are not reproved;
  Proposition D quantifies the Pais--Uhlenbeck canonical-energy index that underlies the
  local fourth-order ghost.
- `results/fractional_qft_string_findings.tex`: exact Källén--Lehmann weight
  $\rho_\alpha(m^2)=\frac{\sin(\pi\alpha)}{\pi}(m^2)^{-\alpha}$ (positive for $0<\alpha<1$,
  negative for $1<\alpha<2$), the Euclidean reflection-positivity threshold $0<s\le1$, and
  Open problem 8 (boundary between positive-metric and Krein-space models). These concern
  a different object (the Lorentz-covariant propagator spectral density, not the Caputo
  work form on a finite interval); they are used only as context and are not reproved or
  extended here.
- `results/fractional_operator_spectral_theory_findings.tex` and the other archived
  fractional volumes: Caputo/Riemann--Liouville conventions, Mittag--Leffler background,
  and definitions; no theorem from them is used as a premise except the explicitly cited
  Volume I, Part V, Theorem 3.2.
- Accepted archive directories `results/fractional_qft_string_findings_iv`, `_v`, `_vi`,
  `_vii`, `results/fractional_quantum_mechanics_findings_iii`, `_iv`, `_v`,
  `results/fractional_general_relativity_findings_iii`, `_iv`,
  `results/fractional_pde_findings_iii`--`_vi`: checked for overlap; none contains the
  Pontryagin index of the Caputo work form or the boundary-defect identity (0.4).

**New material.** Theorems A, B, C and Proposition D, including the boundary-defect
identity (0.4), the exact index count, the explicit negative vector (0.6), the affine
signature computation (0.8), the energy-increase asymptotic (0.12), and the
Pais--Uhlenbeck signature count (2,2), are proved here.

**Scope and limitations.**
1. The result is a quadratic-form/inertia theorem on a finite interval $[0,T]$ for the
   linear Caputo derivative of order $\beta\in(0,1)$ (and its application to the linear
   fractional oscillator of order $\alpha=1+\beta\in(1,2)$). It is not a theorem about
   interacting fractional QFT, reflection positivity, or Lorentz-covariant fractional
   fields; those are archived topics with different objects.
2. The statement that $(H^1(0,T),b_\beta)$ yields a Pontryagin space $\Pi_\beta$ of index
   $1$ refers to the symmetric form $b_\beta$, not to the non-symmetric Caputo operator
   ${}^C D_{0+}^\beta$ itself as a self-adjoint operator in a Krein space. The completion
   is taken in the norm induced by the orthogonal decomposition (0.7).
3. Local $C^2$ existence of solutions of the linear Caputo equation (0.10) is classical
   (Volterra integral equation; see `sources.md`) and is only used to make the statement
   "solutions with outward initial velocity gain energy" non-vacuous. The energy identity
   (0.11) holds for every $C^2$ solution on any interval on which it exists.
4. Higher orders $\alpha>2$, multi-dimensional or nonlinear fractional oscillators, and
   global large-time behavior of (0.10) are outside the scope; no claim is made about them.
5. The finite-element and finite-dimensional computations in `verify.py` corroborate the
   analytic proof; they are not used as proofs. No literature-priority claim is made.
6. The direction `d5` plan mentioned a Caputo oscillator of order $2\alpha$; the sharp
   exact result obtained here concerns the standard Caputo fractional oscillator (0.10)
   of order $\alpha\in(1,2)$, whose work form has the exact finite index proved in
   Theorem B. The order-$2\alpha$ action is not treated.

## 7. Verification summary

`verify.py` performs the following deterministic checks, all of which pass:

1. symbolic verification of (0.8), its $2\times2$ matrix determinant (3.6), and the
   small-$T$ limit (4.4);
2. symbolic verification of the negative vector value (0.6);
3. symbolic check of the one-sided power Fourier transform (2.4) and of the constant test
   $v\equiv1$, $P_\beta(1)=T^{1-\beta}/\Gamma(2-\beta)$ (which is exactly (0.5) since $q_\beta(1)=0$);
4. high-precision numerical check of the boundary-defect identity (0.5) for the smooth test
   function $v(t)=e^{-t}$ on $[0,5]$ at $\beta=0.2,0.5,0.8$ (agreement to better than
   $10^{-3}$; the residual is quadrature error);
5. exact symbolic finite-element matrix at $\beta=1/2$, $N=2$ (entries in $\mathbb Q(\sqrt2,\pi^{-1/2})$),
   a $3\times3$ symmetric matrix with exactly one negative eigenvalue (signature $(2,1)$);
6. numerical finite-element inertia on $N=4,8,16$ nodes for $\beta=0.2,0.5,0.8$: the full
   matrix has exactly one negative eigenvalue, the hyperplane block $v(0)=0$ is positive
   definite, and the boundary Schur complement has signature $(1,1)$;
7. symbolic identity ${}^C D_{0+}^{1+\beta}x={}^C D_{0+}^\beta\dot x$ and the
   Riemann--Liouville identity (3.7);
8. symbolic Ostrogradsky Hamiltonian (0.14), determinant $\omega_1^2\omega_2^2$ and
   signature $(2,2)$ for the Pais--Uhlenbeck oscillator.

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.
