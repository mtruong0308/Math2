# Order barrier for higher-order Caputo work forms and exact Ostrogradsky inertia of all-order Pais–Uhlenbeck models

**Member:** `m7`, swarm `smy5apaiy`, direction `d6` (Ostrogradsky/Pais–Uhlenbeck ghosts and higher-order fractional work forms).

**Status.** This report proves two linked, self-contained results: Theorem 1 (the exact Fourier sign law and the order barrier at $\beta=1$ for the higher-order Caputo work form) and Theorem 2 with Corollary 3 (the exact Ostrogradsky inertia of every quadratic higher-derivative Lagrangian and of the all-order Pais–Uhlenbeck model). All proofs are given below; classical and archived inputs are separated in §4 and in `sources.md`. Deterministic verification is in `verify.py`, whose saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 1. Setting and statement of results

### 1.1 Higher-order Caputo work form

Let $T>0$ and $\beta>0$. Put
$$
n:=\lceil\beta\rceil\in\mathbb N,
\qquad\text{so}\quad n-1<\beta\le n,
$$
with $n=\beta$ when $\beta\in\mathbb N$. For $v\in H^n(0,T)$ define the Caputo derivative of order $\beta$ by
$$
{}^C D_{0+}^{\beta}v(t):=
\frac{1}{\Gamma(n-\beta)}\int_0^t (t-s)^{n-\beta-1}v^{(n)}(s)\,ds
\quad(\beta\notin\mathbb N),
\qquad
{}^C D_{0+}^{n}v:=v^{(n)} .
\tag{1.1}
$$
The integral converges absolutely for a.e. $t\in(0,T)$, and the Caputo derivative is bounded $H^n(0,T)\to L^2(0,T)$. Define the **Caputo work form**
$$
q_\beta(v):=\int_0^T v(t)\,{}^C D_{0+}^{\beta}v(t)\,dt,
\qquad v\in H^n(0,T),
\tag{1.2}
$$
and its symmetric polarization
$$
b_\beta(v,w):=\tfrac12\bigl(q_\beta(v+w)-q_\beta(v)-q_\beta(w)\bigr),
\qquad v,w\in H^n(0,T).
\tag{1.3}
$$
Then $b_\beta$ is a bounded symmetric bilinear form on the real Hilbert space $H^n(0,T)$. Let
$$
\kappa_-(b_\beta):=\sup\bigl\{\dim V:\ V\subset H^n(0,T),\ q_\beta|_{V\setminus\{0\}}<0\bigr\},
\quad
\kappa_+(b_\beta):=\sup\bigl\{\dim V:\ V\subset H^n(0,T),\ q_\beta|_{V\setminus\{0\}}>0\bigr\}
$$
be its negative and positive indices, and let $\operatorname{rad}(b_\beta)$ be its radical. The number $\kappa_-$ is the Pontryagin index (number of negative squares) when the form is a Pontryagin form of finite index.

**Theorem 1 (Caputo work-form sign law and order barrier at $\beta=1$).**
Fix $T>0$ and $\beta>0$, and let $n=\lceil\beta\rceil$ and $b_\beta$ be as above.

1. For every real $v\in C_c^\infty(0,T)$, with $\tilde v$ its zero extension to $\mathbb R$ and $\widehat{\tilde v}(\xi)=\int_{\mathbb R}e^{-i\xi t}\tilde v(t)\,dt$,
   $$
   \boxed{\;
   q_\beta(v)=\frac{\cos(\pi\beta/2)}{2\pi}
     \int_{\mathbb R}|\xi|^{\beta}\,|\widehat{\tilde v}(\xi)|^2\,d\xi .
   \;}
   \tag{1.4}
   $$
   In particular, if $\beta$ is an odd positive integer, then $q_\beta(v)=0$ for all $v\in C_c^\infty(0,T)$.

2. If $\cos(\pi\beta/2)<0$, equivalently $\beta\in(4k+1,4k+3)$ for some integer $k\ge0$, then
   $$
   \kappa_-(b_\beta)=\infty .
   \tag{1.5}
   $$
   In particular, for every $1<\beta<3$,
   $\kappa_-(b_\beta)=\infty$.

3. If $\cos(\pi\beta/2)>0$, equivalently
   $\beta\in(4k+3,4k+5)$ for some integer $k\ge-1$, then
   $$
   \kappa_+(b_\beta)=\infty .
   \tag{1.6}
   $$
   (For $\beta\in(3,5)$ this does not determine $\kappa_-$; see §4.)

4. If $\beta=2k+1$ is a positive odd integer, then
   $$
   C_c^\infty(0,T)\subset\operatorname{rad}(b_\beta),
   \tag{1.7}
   $$
   so the radical of $b_\beta$ is infinite-dimensional and $b_\beta$ is degenerate.

5. For $\beta=1$, $b_1$ is explicitly the boundary form
   $$
   b_1(v,w)=\frac12\bigl(v(T)w(T)-v(0)w(0)\bigr),
   \qquad v,w\in H^1(0,T),
   \tag{1.8}
   $$
   with $\kappa_+(b_1)=\kappa_-(b_1)=1$ and
   $\operatorname{rad}(b_1)=H_0^1(0,T)$, which is infinite-dimensional.

The following consequence sharpens the order threshold. For an oscillator of order $\alpha>1$, call
$$
q_{\alpha-1}\quad\text{on }H^{\lceil\alpha-1\rceil}(0,T)
\tag{1.9}
$$
its **Caputo velocity work form**. (This is exactly the form $q_\beta$ with $\beta=\alpha-1$.)

**Corollary 1.1 (exact extension of the archived order table and the barrier at $\alpha=2$).**
Let $q_{\alpha-1}$ be as in (1.9). Then:

| oscillator order $\alpha$ | $\beta=\alpha-1$ | Caputo velocity work form | result |
|---|---|---|---|
| $0<\alpha<1$ | — | $\int_0^T v\,I_{0+}^{1-\alpha}v\,dt$ | positive definite (archived, quoted in §4) |
| $\alpha=1$ | — | $\int_0^T v^2\,dt$ | positive definite (trivial) |
| $1<\alpha<2$ | $\beta\in(0,1)$ | $q_\beta$ | Pontryagin index $1$ (archived, quoted in §4) |
| $\alpha=2$ | $\beta=1$ | $\tfrac12(v(T)^2-v(0)^2)$ | $\kappa_+=\kappa_-=1$, $\dim\operatorname{rad}=\infty$ |
| $2<\alpha<4$ | $\beta\in(1,3)$ | $q_\beta$ | $\kappa_-=\infty$ |
| $\alpha=4$ | $\beta=3$ | $q_3$ | $C_c^\infty(0,T)\subset\operatorname{rad}$, $\dim\operatorname{rad}=\infty$ |

Thus the finite Pontryagin index $1$ of the Caputo work form holds for every $0<\beta<1$, fails at $\beta=1$ because the radical becomes infinite-dimensional, fails for every $1<\beta<3$ because the negative index becomes infinite, and fails again at $\beta=3$ because the radical is infinite-dimensional. The barrier at $\alpha=2$ is exact.

### 1.2 Quadratic higher-derivative Lagrangians and all-order Pais–Uhlenbeck models

Let $N\ge1$ and $c_0,\dots,c_N\in\mathbb R$ with $c_N\ne0$. For a real $C^{2N}$ curve $q(t)$ write $q_j:=q^{(j)}(t)$ and define the quadratic higher-derivative Lagrangian
$$
L(q_0,\dots,q_N)
=\frac12\sum_{j=0}^{N} c_j\,q_j^2 .
\tag{1.10}
$$
Its Euler–Lagrange equation is
$$
\sum_{j=0}^{N}(-1)^j c_j\,q^{(2j)}=0 .
\tag{1.11}
$$
Since $\partial^2L/\partial q_N^2=c_N\ne0$, the Ostrogradsky construction applies. Define the Ostrogradsky coordinates
$$
Q_j:=q^{(j)}\quad(j=0,\dots,N-1),\qquad
P_k:=\sum_{j=k+1}^{N}(-D)^{j-k-1}\bigl(c_jQ_j\bigr)
\quad(k=0,\dots,N-1),
\tag{1.12}
$$
where $D=d/dt$ along the curve. Explicitly,
$P_k=\sum_{j=k+1}^{N}(-1)^{j-k-1}c_j\,q^{(2j-k-1)}$.

**Theorem 2 (exact Ostrogradsky inertia of every quadratic higher-derivative Lagrangian).**
Let $N\ge1$ and $c_0,\dots,c_N\in\mathbb R$ with $c_N\ne0$. On the $2N$-dimensional Ostrogradsky phase space with coordinates $(Q_0,\dots,Q_{N-1},P_0,\dots,P_{N-1})$, the Ostrogradsky Hamiltonian is the quadratic form
$$
H_N
=\sum_{k=0}^{N-2}P_kQ_{k+1}
+\frac{P_{N-1}^2}{2c_N}
-\frac12\sum_{j=0}^{N-1}c_jQ_j^2 .
\tag{1.13}
$$
Its inertia (number of positive, negative and zero eigenvalues of its symmetric matrix) is
$$
\boxed{
\begin{aligned}
\kappa_+(H_N)&=(N-1)+\mathbf 1_{\{c_0<0\}}+\mathbf 1_{\{c_N>0\}},\\
\kappa_-(H_N)&=(N-1)+\mathbf 1_{\{c_0>0\}}+\mathbf 1_{\{c_N<0\}},\\
\kappa_0(H_N)&=\mathbf 1_{\{c_0=0\}} .
\end{aligned}}
\tag{1.14}
$$
In particular, if $c_0c_N\ne0$ then $H_N$ is nondegenerate and
$\kappa_++\kappa_-=2N$. The determinant of the symmetric matrix of $2H_N$ is
$$
\det(2H_N)=(-1)^N\,\frac{c_0}{c_N}.
\tag{1.15}
$$
Thus, for $N\ge2$, every nondegenerate quadratic Lagrangian of the form (1.10) (highest derivative $q^{(N)}$, hence Euler–Lagrange order $2N$) has at least $N-1$ negative squares, independently of the intermediate coefficients
$c_1,\dots,c_{N-1}$; equality $\kappa_-(H_N)=N-1$ holds precisely when $c_0<0$ and $c_N>0$.

**Corollary 3 (all-order Pais–Uhlenbeck ghost count).**
For $N\ge1$ let $\omega_1,\dots,\omega_N>0$ and let $e_r=e_r(\omega_1^2,\dots,\omega_N^2)$ be the elementary symmetric polynomials in $\omega_1^2,\dots,\omega_N^2$ (so $e_0=1$, $e_N=\prod_{m=1}^N\omega_m^2$). Define
$$
c_j:=(-1)^{N-j}e_{N-j}(\omega_1^2,\dots,\omega_N^2),
\qquad j=0,\dots,N .
\tag{1.16}
$$
Then the Euler–Lagrange operator (1.11) is
$$
\sum_{j=0}^{N}(-1)^j c_jD^{2j}
=(-1)^N\prod_{m=1}^{N}\bigl(D^2+\omega_m^2\bigr),
\tag{1.17}
$$
so the equation of motion is $\prod_{m=1}^N(D^2+\omega_m^2)q=0$. For the corresponding Ostrogradsky Hamiltonian $H_N$,
$$
\boxed{\;
\bigl(\kappa_+(H_N),\kappa_-(H_N),\kappa_0(H_N)\bigr)
=\bigl(2\lceil N/2\rceil,\;2\lfloor N/2\rfloor,\;0\bigr).
\;}
\tag{1.18}
$$
Hence the negative index (the number of negative squares, i.e. twice the number of negative-energy canonical oscillator pairs) is
$$
\kappa_-(H_N)=2\lfloor N/2\rfloor
=0,2,2,4,4,6,6,\dots\qquad(N=1,2,3,4,5,6,7,\dots),
\tag{1.19}
$$
and $\det(2H_N)=\prod_{m=1}^N\omega_m^2>0$. In particular:

- $N=1$ is the ordinary harmonic oscillator with $H_1=P_0^2/(2c_1)-c_0Q_0^2/2$ and inertia $(2,0,0)$;
- $N=2$ gives $c_0=\omega_1^2\omega_2^2$, $c_1=-(\omega_1^2+\omega_2^2)$, $c_2=1$, and recovers the fourth-order Pais–Uhlenbeck Hamiltonian of the archived report with inertia $(2,2,0)$;
- $N=3,4,5$ give $(4,2,0)$, $(4,4,0)$, $(6,4,0)$, respectively.

Moreover, increasing $N$ by $2$ (adding two derivative orders to the highest derivative) adds exactly $2$ negative squares, while increasing $N$ by $1$ from an even $N$ to odd $N+1$ leaves $\kappa_-$ unchanged. Among all nondegenerate quadratic Lagrangians (1.10) with highest derivative $q^{(N)}$ ($N\ge2$), the minimum possible negative index is $N-1$, attained exactly when $c_0<0$ and $c_N>0$.

---

## 2. Proof of Theorem 1

### 2.1 The Fourier symbol of the fractional kernel

For $\gamma\in(0,1)$ put
$$
k_\gamma(t):=\frac{t_+^{\gamma-1}}{\Gamma(\gamma)}
=\begin{cases}t^{\gamma-1}/\Gamma(\gamma),&t>0,\\0,&t\le0,\end{cases}
\qquad
t_+^{0}:=\delta_0\quad(\gamma=0).
\tag{2.1}
$$
(For $\gamma=0$ we set $k_0:=\delta_0$.)

**Lemma 2.1.** For $\gamma\in(0,1)$ and $\xi\ne0$ the function $k_\gamma$ has the tempered-distribution Fourier transform
$$
\widehat{k_\gamma}(\xi)
=\int_{\mathbb R}e^{-i\xi t}k_\gamma(t)\,dt
=(i\xi)^{-\gamma}
=|\xi|^{-\gamma}e^{-\frac{i\pi\gamma}{2}\operatorname{sgn}\xi},
\tag{2.2}
$$
where the branch is $\log(i\xi)=\log|\xi|+i\frac{\pi}{2}\operatorname{sgn}\xi$. For $\gamma=0$ this reads $\widehat{k_0}(\xi)=1$.

**Proof.** For $\xi>0$ rotate the contour $t=e^{-i\pi/2}s=-is$, $s\in(0,\infty)$: since $e^{-i\xi(-is)}=e^{-\xi s}$ and $t^{\gamma-1}dt=e^{-i\pi\gamma/2}s^{\gamma-1}ds$, one gets
$$
\int_0^\infty t^{\gamma-1}e^{-i\xi t}\,dt
=e^{-i\pi\gamma/2}\int_0^\infty s^{\gamma-1}e^{-\xi s}\,ds
=e^{-i\pi\gamma/2}\Gamma(\gamma)\xi^{-\gamma}
=\Gamma(\gamma)(i\xi)^{-\gamma}.
$$
For $\xi<0$ rotate $t=e^{i\pi/2}s=is$, $e^{-i\xi(is)}=e^{\xi s}=e^{-|\xi|s}$, which gives $\Gamma(\gamma)|\xi|^{-\gamma}e^{i\pi\gamma/2}=\Gamma(\gamma)(i\xi)^{-\gamma}$. Division by $\Gamma(\gamma)$ yields (2.2). The case $\gamma=0$ is the Fourier transform of $\delta_0$. $\square$

### 2.2 Proof of (1.4)

Let $v\in C_c^\infty(0,T)$ and let $\tilde v$ be its extension by zero; then $\tilde v\in C_c^\infty(\mathbb R)$ and $\tilde v^{(n)}=(v^{(n)})^{\sim}$. Put $\gamma:=n-\beta\in[0,1)$ (with $\gamma=0$ if $\beta=n$ is an integer). For $t\in(0,T)$, formula (1.1) gives
$$
\bigl(k_\gamma*\tilde v^{(n)}\bigr)(t)
=\frac{1}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1}v^{(n)}(s)\,ds
={}^C D_{0+}^{\beta}v(t)\qquad(\gamma\in(0,1)),
$$
and for $\gamma=0$, $k_0*\tilde v^{(n)}=\tilde v^{(n)}=v^{(n)}(t)$ on $(0,T)$. Since $\operatorname{supp}\tilde v\subset(0,T)$, we have
$$
q_\beta(v)
=\int_{\mathbb R}\overline{\tilde v(t)}\,\bigl(k_\gamma*\tilde v^{(n)}\bigr)(t)\,dt .
\tag{2.3}
$$
Both factors are in $L^2(\mathbb R)$: $\tilde v$ is smooth and compactly supported; $\tilde v^{(n)}$ is supported in a compact subinterval of $(0,T)$, so $k_\gamma*\tilde v^{(n)}$ vanishes for $t\le0$, and at $t\to+\infty$ the expansion $(t-s)^{\gamma-1}=t^{\gamma-1}(1+O(1/t))$ together with $\int_{\mathbb R}\tilde v^{(n)}=0$ gives $k_\gamma*\tilde v^{(n)}(t)=O(t^{\gamma-2})$, which is square-integrable at infinity. By Plancherel and Lemma 2.1,
$$
\widehat{k_\gamma*\tilde v^{(n)}}(\xi)
=(i\xi)^{-\gamma}\,(i\xi)^n\,\widehat{\tilde v}(\xi)
=(i\xi)^{\beta}\,\widehat{\tilde v}(\xi)
\qquad(\xi\ne0),
\tag{2.4}
$$
because $\gamma=n-\beta$. Therefore
$$
q_\beta(v)
=\frac{1}{2\pi}\int_{\mathbb R}\overline{\widehat{\tilde v}(\xi)}\,(i\xi)^\beta\,
  \widehat{\tilde v}(\xi)\,d\xi
=\frac{1}{2\pi}\int_{\mathbb R}(i\xi)^\beta\,|\widehat{\tilde v}(\xi)|^2\,d\xi .
\tag{2.5}
$$
The integral is absolutely convergent: since $\tilde v\in C_c^\infty(\mathbb R)$, for every $M>0$ there is $C_M<\infty$ with $|\widehat{\tilde v}(\xi)|\le C_M(1+|\xi|)^{-M}$; choosing $2M>\beta+1$ gives $|\xi|^\beta|\widehat{\tilde v}(\xi)|^2\in L^1(\mathbb R)$.

For real $v$ we have $\widehat{\tilde v}(-\xi)=\overline{\widehat{\tilde v}(\xi)}$, hence $|\widehat{\tilde v}|^2$ is even. Writing
$(i\xi)^\beta=|\xi|^\beta\bigl(\cos\frac{\pi\beta}{2}+i\operatorname{sgn}(\xi)\sin\frac{\pi\beta}{2}\bigr)$,
the imaginary part is odd and integrates to $0$, leaving
$$
q_\beta(v)
=\frac{\cos(\pi\beta/2)}{2\pi}\int_{\mathbb R}|\xi|^\beta|\widehat{\tilde v}(\xi)|^2\,d\xi .
$$
This is (1.4). If $\beta=2k+1$ is odd, then $\cos(\pi\beta/2)=0$, so $q_\beta(v)=0$ for all real $v\in C_c^\infty(0,T)$. By the polarization identity it follows that $b_\beta(v,w)=0$ for all real $v,w\in C_c^\infty(0,T)$.

### 2.3 Boundedness and completion of the proof of Theorem 1

For $\beta\notin\mathbb N$ with $n=\lceil\beta\rceil$, $\gamma=n-\beta\in(0,1)$, Young's inequality gives
$$
\|{}^C D_{0+}^\beta v\|_{L^2(0,T)}
=\|I_{0+}^{\gamma}v^{(n)}\|_{L^2(0,T)}
\le \frac{T^{\gamma}}{\gamma\,\Gamma(\gamma)}\|v^{(n)}\|_{L^2(0,T)} ,
\tag{2.6}
$$
because $k_\gamma$ restricted to $(0,T)$ lies in $L^1(0,T)$ with norm $T^\gamma/(\gamma\Gamma(\gamma))$. For $\beta=n\in\mathbb N$, $\|{}^C D^n v\|_{L^2}=\|v^{(n)}\|_{L^2}$. In both cases
$$
|q_\beta(v)|\le \|v\|_{L^2(0,T)}\|{}^C D_{0+}^\beta v\|_{L^2(0,T)}
\le C_{n,T}\,\|v\|_{H^n(0,T)}^2,
\tag{2.7}
$$
so $q_\beta$ and $b_\beta$ are bounded on $H^n(0,T)$. (The identities in Theorem 1 are proved on the subspace $C_c^\infty(0,T)\subset H^n(0,T)$; no density of $C_c^\infty(0,T)$ in $H^n(0,T)$ is needed or used.)

- If $\cos(\pi\beta/2)<0$, then for every nonzero $v\in C_c^\infty(0,T)$, $\widehat{\tilde v}$ is not identically zero (the Fourier transform is injective), so the right-hand side of (1.4) is strictly negative. Thus $q_\beta<0$ on the infinite-dimensional space $C_c^\infty(0,T)\setminus\{0\}$, and every finite-dimensional subspace of $C_c^\infty(0,T)$ is negative definite. Hence $\kappa_-(b_\beta)=\infty$, proving (1.5). The ranges $\cos(\pi\beta/2)<0$ are precisely $\pi\beta/2\in(\pi/2+2\pi k,3\pi/2+2\pi k)$, i.e. $\beta\in(4k+1,4k+3)$; for $k=0$ this is $(1,3)$.

- If $\cos(\pi\beta/2)>0$, the same argument gives $q_\beta(v)>0$ for every nonzero $v\in C_c^\infty(0,T)$, so $\kappa_+(b_\beta)=\infty$, proving (1.6). The ranges are $\beta\in(4k+3,4k+5)$.

- If $\beta$ is a positive odd integer, (1.4) gives $q_\beta(v)=0$ for all $v\in C_c^\infty(0,T)$. Polarization gives $b_\beta(v,w)=0$ for all $v,w\in C_c^\infty(0,T)$; hence $C_c^\infty(0,T)\subset\operatorname{rad}(b_\beta)$, which is infinite-dimensional. This proves (1.7).

- For $\beta=1$, integration by parts for $v,w\in C^1([0,T])$ gives
  $$b_1(v,w)=\frac12\int_0^T(vw'+wv')\,dt=\frac12\bigl(v(T)w(T)-v(0)w(0)\bigr),$$
  and both sides extend continuously to $H^1(0,T)$ because the endpoint traces are bounded on $H^1(0,T)$ (or directly: absolutely continuous functions). The quadratic form $q_1(v)=\tfrac12(v(T)^2-v(0)^2)$ depends only on the pair of traces $(v(0),v(T))$, and the map $v\mapsto(v(0),v(T))$ is surjective onto $\mathbb R^2$. On the coordinate pair $(v(0),v(T))$ the form has matrix $\tfrac12\operatorname{diag}(-1,1)$, so $\kappa_+=\kappa_-=1$. Its radical is $\{v\in H^1(0,T):v(0)=v(T)=0\}=H_0^1(0,T)$, which is infinite-dimensional. This proves (1.8) and completes Theorem 1. $\square$

### 2.4 Proof of Corollary 1.1

The rows $0<\alpha<1$ and $1<\alpha<2$ are the archived results quoted in §4. The row $\alpha=2$ is Theorem 1(5). For $2<\alpha<4$ we have $\beta=\alpha-1\in(1,3)$, and Theorem 1(2) gives $\kappa_-=\infty$. For $\alpha=4$ we have $\beta=3$, and Theorem 1(4) gives $C_c^\infty(0,T)\subset\operatorname{rad}(b_3)$ (or directly (1.4) with $\cos(3\pi/2)=0$). All entries are exact. $\square$

---

## 3. Proof of Theorem 2 and Corollary 3

### 3.1 Canonical coordinates and the Ostrogradsky Hamiltonian

Let $L$ be as in (1.10) and $c_N\ne0$. Define $Q_j$ and $P_k$ by (1.12).

**Lemma 3.1.** The map
$$
\bigl(q^{(0)},q^{(1)},\dots,q^{(2N-1)}\bigr)
\longmapsto
(Q_0,\dots,Q_{N-1},P_0,\dots,P_{N-1})
$$
is a linear isomorphism of $\mathbb R^{2N}$. Its Jacobian determinant is $\pm c_N^N\ne0$.

**Proof.** Put $r:=N-1-k$, so $k=N-1-r$ with $r=0,\dots,N-1$. The definition (1.12) gives
$$
P_{N-1-r}
=\sum_{j=N-r}^{N}(-1)^{j-k-1}\,c_j\,q^{(2j-k-1)}
=\sum_{j=N-r}^{N}(-1)^{j-N+r}\,c_j\,q^{(2j-N+r)} .
$$
The term $j=N$ is
$$
(-1)^{N-N+r}c_N q^{(2N-N+r)}=(-1)^r c_N q^{(N+r)},
$$
which has derivative order $N+r$ and coefficient $(-1)^rc_N\ne0$. Every other term has $j\le N-1$, hence derivative order
$$
2j-N+r\le 2(N-1)-N+r=N+r-2<N+r.
$$
Therefore, for $r=0$, $P_{N-1}=c_Nq^{(N)}$ determines $q^{(N)}$ from $Q_0,\dots,Q_{N-1}$ (which already contain $q^{(0)},\dots,q^{(N-1)}$). Inductively, for $r=1,\dots,N-1$, $P_{N-1-r}$ determines $q^{(N+r)}$ from $Q_0,\dots,Q_{N-1}$ and the already determined $q^{(N)},\dots,q^{(N+r-1)}$. The change of variables is triangular with diagonal entries $\pm c_N$, so it is an isomorphism. $\square$

The Ostrogradsky Hamiltonian is, by definition,
$$
H=\sum_{k=0}^{N-1}P_kQ_{k+1}-L
\quad\text{with }Q_N:=q^{(N)}=\frac{P_{N-1}}{c_N},
\tag{3.1}
$$
where $L=\frac12\sum_{j=0}^{N-1}c_jQ_j^2+\frac12c_NQ_N^2$. Substituting $Q_N=P_{N-1}/c_N$:
$$
\begin{aligned}
H
&=\sum_{k=0}^{N-2}P_kQ_{k+1}+P_{N-1}Q_N
  -\frac12\sum_{j=0}^{N-1}c_jQ_j^2-\frac12c_NQ_N^2\\
&=\sum_{k=0}^{N-2}P_kQ_{k+1}+\frac{P_{N-1}^2}{2c_N}
  -\frac12\sum_{j=0}^{N-1}c_jQ_j^2 .
\end{aligned}
$$
This proves (1.13).

### 3.2 Block congruence and the inertia formula

Multiply by $2$:
$$
2H=-c_0Q_0^2
+\sum_{k=0}^{N-2}\bigl(2P_kQ_{k+1}-c_{k+1}Q_{k+1}^2\bigr)
+\frac{P_{N-1}^2}{c_N}.
\tag{3.2}
$$
In the variable order
$$
\bigl(Q_0;\ Q_1,P_0;\ Q_2,P_1;\ \dots;\ Q_{N-1},P_{N-2};\ P_{N-1}\bigr),
\tag{3.3}
$$
the symmetric matrix of $2H$ is block diagonal:
$$
M_{2H}
=
[-c_0]\ \oplus\ \bigoplus_{k=0}^{N-2}
\begin{pmatrix}-c_{k+1}&1\\[1mm]1&0\end{pmatrix}
\ \oplus\ \left[\frac{1}{c_N}\right].
\tag{3.4}
$$
The $k$-th $2\times2$ block has determinant $-1$, so its signature is $(1,1)$ for every value of $c_{k+1}$. The two scalar blocks contribute signs
$$
\operatorname{sgn}(-c_0),\qquad \operatorname{sgn}(1/c_N)=\operatorname{sgn}(c_N).
$$
Adding the $N-1$ signatures $(1,1)$ gives
$$
\kappa_+(2H)=(N-1)+\mathbf 1_{\{-c_0>0\}}+\mathbf 1_{\{1/c_N>0\}},
\quad
\kappa_-(2H)=(N-1)+\mathbf 1_{\{-c_0<0\}}+\mathbf 1_{\{1/c_N<0\}},
$$
and $\kappa_0(2H)=\mathbf 1_{\{c_0=0\}}$. Since multiplying a quadratic form by $2>0$ does not change inertia and a block-permutation is an invertible change of variables, this proves (1.14). The determinant is
$$
\det M_{2H}=(-c_0)\cdot\frac{1}{c_N}\cdot(-1)^{N-1}
=(-1)^N\frac{c_0}{c_N},
$$
proving (1.15). If $c_0c_N\ne0$, all diagonal blocks are nonsingular, so $\kappa_++\kappa_-=2N$ and $\kappa_0=0$.

For $N\ge2$, formula (1.14) gives $\kappa_-\ge N-1$ in all nondegenerate cases; equality requires $\mathbf 1_{\{c_0>0\}}=\mathbf 1_{\{c_N<0\}}=0$, i.e. $c_0<0$ and $c_N>0$. This proves the sharp lower bound in Theorem 2. $\square$

### 3.3 Proof of Corollary 3

Let $e_r$ be the elementary symmetric polynomials in $\omega_1^2,\dots,\omega_N^2$. The identity
$$
\prod_{m=1}^{N}(X+\omega_m^2)=\sum_{j=0}^{N}e_{N-j}(\omega_1^2,\dots,\omega_N^2)\,X^j
\tag{3.5}
$$
is the elementary symmetric-polynomial expansion of the polynomial with roots $-\omega_m^2$ (it follows by induction on $N$, or by choosing $j$ of the $N$ factors to contribute $X$). Putting $X=D^2$ and using $c_j=(-1)^{N-j}e_{N-j}$ gives
$$
\sum_{j=0}^{N}(-1)^jc_jD^{2j}
=\sum_{j=0}^{N}(-1)^j(-1)^{N-j}e_{N-j}D^{2j}
=(-1)^N\sum_{j=0}^{N}e_{N-j}D^{2j}
=(-1)^N\prod_{m=1}^{N}(D^2+\omega_m^2),
$$
which is (1.17).

Here $c_N=e_0=1$ and $c_0=(-1)^Ne_N=(-1)^N\prod_{m=1}^N\omega_m^2$. Applying (1.14) with $c_N=1$:

- If $N$ is even, then $c_0>0$, so
  $\kappa_-=(N-1)+1+0=N$ and $\kappa_+=(N-1)+0+1=N$.
- If $N$ is odd, then $c_0<0$, so
  $\kappa_-=(N-1)+0+0=N-1$ and $\kappa_+=(N-1)+1+1=N+1$.

In both cases
$(\kappa_+,\kappa_-)=(2\lceil N/2\rceil,2\lfloor N/2\rfloor)$.
The determinant is, by (1.15),
$$
\det(2H_N)=(-1)^N\frac{c_0}{c_N}=(-1)^N(-1)^N e_N
=\prod_{m=1}^{N}\omega_m^2>0 .
$$
The $N=1,2,3,4,5$ entries follow by substitution; for $N=2$,
$c_0=\omega_1^2\omega_2^2$, $c_1=-(\omega_1^2+\omega_2^2)$, $c_2=1$, and (1.13) reproduces the archived fourth-order Pais–Uhlenbeck Hamiltonian with signature $(2,2)$. Finally, let $N\mapsto N+2$: $2\lfloor(N+2)/2\rfloor=2\lfloor N/2\rfloor+2$, so $\kappa_-$ increases by $2$; while $N=2m\mapsto2m+1$ gives $2\lfloor(2m+1)/2\rfloor=2m=2\lfloor2m/2\rfloor$, so $\kappa_-$ is unchanged. This proves Corollary 3 and all sharpness statements. $\square$

---

## 4. Sharpness, comparison with archived results, scope and limitations

### 4.1 Archived inputs used (quoted, not re-proved)

1. **Caputo work form for $0<\beta<1$.** `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`, Theorem A (boundary-defect identity (0.4)), Theorem B (Parts 1–5, equations (0.6)–(0.8)) and table (3.8): for every $\beta\in(0,1)$ and $T>0$, the symmetric Caputo work form $b_\beta$ on $H^1(0,T)$ is a Pontryagin form of index $1$; its negative index is $1$, its positive index is infinite, its radical is $\{0\}$, and the explicit negative test vector is $v_*(t)=1-t/T$ with $q_\beta(v_*)=-T^{1-\beta}/\Gamma(4-\beta)<0$. This is the $0<\beta<1$ row quoted in Corollary 1.1 and the sharp contrast to Theorem 1(5) at $\beta=1$.
2. **Positive work form for $0<\alpha<1$.** `results/relativistic_mechanics_findings.tex`, Part V, Theorem 3.2 and Corollary 3.3 (quoted in `smy58rl4k_m8`, table (3.8)): for $0<\alpha<1$ the Caputo work form $\mathcal W_T[v]=\int_0^Tv\,{}^C D_{0+}^\alpha x\,dt$ with $x'=v$ is positive definite and equals $\frac{1}{2\Gamma(1-\alpha)}\iint \tilde v(s)\tilde v(t)|s-t|^{-\alpha}ds\,dt\ge0$, with equality iff $v=0$ a.e. This is the $0<\alpha<1$ row of Corollary 1.1; it is not reproved here.
3. **Fourth-order Pais–Uhlenbeck model.** `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`, Proposition D, equations (0.13)–(0.14): for $N=2$ the Ostrogradsky Hamiltonian $H_{\rm PU}$ has determinant $\omega_1^2\omega_2^2>0$ and signature $(2,2)$. This is the $N=2$ special case of Corollary 3; it is recovered, not claimed as new.
4. **Open order question.** `results/fractional_general_relativity_findings_iii/swarm_smy55p1ko_m3/report.md`, Open point 5: "Orders $\alpha>2$ introduce extra initial data and possible Ostrogradsky/nonlocal instabilities; they are not classified here"; and §5: "We do not assert that the extra jet necessarily corresponds to a negative-energy Ostrogradsky pair; that Hamiltonian question is outside the controlled equation-level analysis here." Also `results/relativistic_mechanics_findings.tex`, Part III, Open problems item 4 ("Nonlocal Ostrogradsky theorem. The local $\alpha=2$ ghost is proved here. For genuine nonlocal $1<\alpha<2$ actions, identify the continuous spectrum of memory modes and a sharp energy criterion"), and Part V, Open problems item 3 (orders $1<\alpha<2$ and fractional inertia). Theorem 1 settles the finite-negative-index question for the Caputo velocity work form in the range $1\le\beta<3$ (oscillator orders $2\le\alpha<4$), and Theorem 2/Corollary 3 settle the exact phase-space ghost count for all local quadratic higher-derivative (Pais–Uhlenbeck) models, which are the finite-order/integer-order benchmarks for the $\alpha>2$ range. No claim is made to settle the full nonlocal Hamiltonian problem for fractional equations of order $\alpha>2$.
5. **The archived higher-order limitation.** `results/fractional_krein_space_findings/swarm_smy58rl4k_m8/report.md`, §6 “Scope and limitations”, items 4 and 6: “Higher orders $\alpha>2$, multi-dimensional or nonlinear fractional oscillators, and global large-time behavior of (0.10) are outside the scope; no claim is made about them”; “The direction $d5$ plan mentioned a Caputo oscillator of order $2\alpha$; the sharp exact result obtained here concerns the standard Caputo fractional oscillator (0.10) of order $\alpha\in(1,2)$ … The order-$2\alpha$ action is not treated.” Theorem 1 and Corollary 1.1 extend the Caputo work-form analysis to all orders $1\le\beta<3$ (oscillator orders $2\le\alpha<4$) and Theorem 2/Corollary 3 give the exact finite-order Pais–Uhlenbeck ghost counts at every order; the full nonlocal order-$2\alpha$ action is still not treated here.

### 4.2 What is new here

- The general Fourier sign law (1.4) for the higher-order Caputo work form $q_\beta$ on $C_c^\infty(0,T)$ for all $\beta>0$, and its consequences (1.5)–(1.7):
  * $\kappa_-(b_\beta)=\infty$ for all $\beta\in(4k+1,4k+3)$, in particular for all $1<\beta<3$;
  * $\kappa_+(b_\beta)=\infty$ for all $\beta\in(4k+3,4k+5)$;
  * infinite-dimensional radical at every odd integer $\beta$, in particular at $\beta=1$ and $\beta=3$;
  * the explicit boundary form (1.8) at $\beta=1$ with $\kappa_+=\kappa_-=1$ and infinite-dimensional radical.
- The exact all-order Ostrogradsky inertia formula (1.14) for arbitrary quadratic higher-derivative Lagrangians, its determinant (1.15), and the sharp lower bound $\kappa_-\ge N-1$ for order $2N$ ($N\ge2$).
- The all-order Pais–Uhlenbeck inertia formula (1.18)–(1.19), $\kappa_-=2\lfloor N/2\rfloor$, and the parity/order stepping statement.

### 4.3 Scope, limitations and what is not claimed

1. **Nonlocal fractional dynamics is not given a Hamiltonian here.** Theorem 1 concerns the Caputo work form $q_\beta$ on $H^n(0,T)$ (a bounded symmetric quadratic form). It does not construct a Hamiltonian, symplectic form, or energy functional for a nonlocal fractional differential equation of order $\alpha>2$, nor does it produce a negative-norm state for the extra jet of the fractional Caputo Jacobi equation. It proves that the natural velocity-space Caputo work form has no finite Pontryagin index in the stated ranges.
2. **The range $\beta\in(3,5)$ is only partly decided.** For $\beta\in(3,5)$ (i.e. oscillator orders $\alpha\in(4,6)$), Theorem 1(3) proves $\kappa_+(b_\beta)=\infty$, which is compatible with a Pontryagin space of finite negative index. The value of $\kappa_-(b_\beta)$ in this range is not determined here; finite polynomial truncations in `verify.py` are consistent with a finite index (e.g. $4$ at $\beta=3.5$, $5$ at $\beta=4.5$ for sufficiently large degree), but no proof of that is claimed. The same caution applies to all intervals $(4k+3,4k+5)$.
3. **Only quadratic Lagrangians (free models).** Theorem 2 treats $L=\frac12\sum c_j(q^{(j)})^2$ with constant coefficients. Nonlinear higher-derivative Lagrangians, constraints/degenerate Hessians ($c_N=0$), time-dependent coefficients, field-theoretic (infinitely many degrees of freedom) models, and gauge systems are outside the scope.
4. **Classical finite-dimensional inertia, no quantum claim.** The numbers $\kappa_\pm$ are inertia indices of a real symmetric quadratic form on a finite-dimensional phase space. No claim is made about quantization, unitarity, reflection positivity, or the physical interpretation of the negative directions; in particular no claim is made about interacting fractional QFT.
5. **No literature-priority claim.** All statements are proved from the elementary Fourier and linear-algebra arguments above. The fourth-order Pais–Uhlenbeck signature $(2,2)$ is archived in `smy58rl4k_m8`; its all-order generalization and the fractional obstruction are the new content of this report.

---

## 5. Verification summary

`verify.py` is deterministic (SymPy exact algebra, mpmath fixed precision, NumPy for corroborative eigenvalues; no randomness, no network). It performs:

1. **Caputo calculus identities.** Exact SymPy checks of ${}^C D_{0+}^{\beta}t^m=\Gamma(m+1)/\Gamma(m+1-\beta)\,t^{m-\beta}$ for $m\ge n$ and $0$ for $m<n$, for rational $\beta$ and monomials $m\le6$; exact checks of the monomial Gram entries $\int_0^T t^m\,{}^C D^\beta t^k\,dt$.
2. **Fourier kernel and test-function identity.** Numerical checks of $\widehat{k_\gamma}(\xi)=(i\xi)^{-\gamma}$ for several $\gamma,\xi$; exact formula for the Fourier transform of the symmetric compactly supported test function $v(t)=t^3(1-t)^3$ on $[0,1]$; comparison of the direct Caputo integral $q_\beta(v)$ with the Fourier expression (1.4) for $\beta=0.5,1.5,2.5,3.0$ (agreement to better than $10^{-12}$, and $q_3(v)=0$ to $10^{-50}$). The signs are $+,-,-,0$ as predicted by $\cos(\pi\beta/2)$.
3. **Polynomial Gram matrices.** High-precision inertias of the Gram matrices $(q_\beta(t^m,t^k))_{0\le m,k\le M}$ for $\beta=0.5,1.5,2.5,3.5$ and $M=8,12$, and for $\beta=4.5$ and $M=12$: negative counts grow without bound for $\beta=1.5,2.5$ while the positive count stays at $n=2,3$; for $\beta=0.5$ negative count is $1$; for $\beta=3.5$ and $4.5$ negative count stabilizes at $4$ and $5$ respectively while positive count grows (corroborating the open status of $\beta\in(3,5)$). Exact SymPy ranks/inertias for $\beta=1$ (rank $2$, kernel dimension $M-1$) and $\beta=3$ (rank $6$ on $P_8$, infinite radical on polynomials) corroborate Theorem 1(4),(5).
4. **Ostrogradsky block decomposition.** Exact symbolic verification that the symmetric matrix of $2H$ in the original canonical variable order is permutation-congruent to the block diagonal form (3.4), for $N=1,\dots,6$ and for rational/generic coefficient vectors, and exact verification of the inertia formula (1.14) and determinant (1.15).
5. **All-order Pais–Uhlenbeck checks.** For $N=1,\dots,6$ with $\omega_m^2=1,4,9,16,25,36$, exact verification of the coefficient identity (1.17), of the inertia $(2\lceil N/2\rceil,2\lfloor N/2\rfloor)$, of $\det(2H_N)=\prod\omega_m^2>0$, and explicit comparison with the archived $N=2$ fourth-order Pais–Uhlenbeck matrix; corroborative numerical eigenvalues of the $2N\times2N$ matrices confirm the counts.

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.
