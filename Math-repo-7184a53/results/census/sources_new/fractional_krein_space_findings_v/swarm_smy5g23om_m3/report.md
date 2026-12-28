# Sharp reflection-positivity threshold for spectral fractional powers on metric star graphs

**Swarm:** `smy5g23om` (Krein spaces via fractional calculus, open questions follow-up V) — **member:** `m3` — **direction:** `d3`.

**Status.** Complete, self-contained proof of Theorem 1 and Proposition 1 below. The deterministic verification script `verify.py` (saved output in `verify_output.txt`) checks the symbolic identities, exact rational values, and high-precision inequalities; its output ends with `ALL CHECKS PASSED`. Archived/classical facts are separated from the new material in `sources.md`. No literature-priority claim is made.

---

## 1. Setting, reflection form, and statement

Let $N\ge 2$ and let $\Gamma_N$ be the metric star with $N$ edges of unit length meeting at one central vertex $v$. Parametrize every edge $e_j$ ($j=1,\dots,N$) by $x\in[0,1]$, where $x=0$ is the central vertex $v$ and $x=1$ is the leaf $\ell_j$. Let $A_N$ be the Laplacian on $\Gamma_N$ with Dirichlet conditions at the leaves and Kirchhoff conditions at the central vertex:
$$
\begin{aligned}
(A_N u)_j(x)&=-u_j''(x),\\
D(A_N)&=\Bigl\{u\in\bigoplus_{j=1}^{N}H^2(0,1):\ u_j(1)=0,\
u_1(0)=\cdots=u_N(0),\\
&\hspace{42mm}\sum_{j=1}^{N}u_j'(0)=0\Bigr\}.
\end{aligned}
\tag{1.1}
$$
$A_N$ is nonnegative, self-adjoint and has compact resolvent; its spectrum is described in Lemma 2.1 below and, in particular, $0\notin\sigma(A_N)$. For $p>0$ put
$$
C_p:=A_N^{-p},
\tag{1.2}
$$
with integral kernel $C_p^{(j,k)}(x,y)$ from edge $e_j$ to edge $e_k$.

Let $\theta=\theta_N$ be the involutive graph automorphism that exchanges the edges $e_1$ and $e_2$ at equal distance from $v$ and fixes every edge $e_j$, $j\ge3$, pointwise. Thus $\theta$ commutes with $A_N$ and with every spectral function of $A_N$. The reflection form on functions supported on the edge $e_1$ is
$$
Q_p^{N}(f):=\int_0^1\int_0^1 f(x)f(y)\,C_p^{(1,2)}(x,y)\,dx\,dy ,
\tag{1.3}
$$
for real $f$ in the natural domain of the form. Since $\theta$ maps $e_1$ to $e_2$, (1.3) is
$\langle f,C_p\,\theta f\rangle$ with $f$ extended by zero to the other edges. We say that $C_p$ is **reflection positive with respect to $\theta$** if $Q_p^{N}(f)\ge0$ for every such $f$.

### Theorem 1 (sharp threshold on metric stars)

Let $N\ge2$ and let $A_N$, $C_p$ and $Q_p^N$ be as above.

1. **Positivity for $0<p<1$.** For every $0<p<1$ and every real $f$ for which the form is defined,
   $$
   Q_p^N(f)
   =\frac{4\sin(\pi p)}{N\pi}\int_0^\infty
     k^{-2p}\,\frac{\displaystyle\left(\int_0^1 f(x)\sinh(k(1-x))\,dx\right)^2}
          {\sinh(2k)}\,dk\ \ge0.
   \tag{1.4}
   $$
   For $0<p<1$ the form is strictly positive on $C_c^\infty(0,1)$: $Q_p^N(f)=0$ with $f\in C_c^\infty(0,1)$ implies $f=0$. Here and below the same formula holds for $0<p<1$ and $N=2$; in that case the formula is equivalent, after a rescaling of the interval, to the known midpoint interval identity, and is used only as a consistency check.

2. **Endpoint $p=1$.** The cross-kernel is the positive rank-one kernel
   $$
   C_1^{(1,2)}(x,y)=\frac{(1-x)(1-y)}{N},
   \qquad
   Q_1^N(f)=\frac1N\left(\int_0^1(1-x)f(x)\,dx\right)^2\ge0,
   \tag{1.5}
   $$
   whose kernel consists of the functions satisfying $\int_0^1(1-x)f(x)\,dx=0$.

3. **Failure for every $p>1$.** For every $p>1$ there is a real bounded function supported on $e_1$ with $Q_p^N(f)<0$:
   * for $1<p<2$ one may take
     $$
     f_0(x)=\frac13-x,
     \qquad
     Q_p^N(f_0)<0;
     \tag{1.6}
     $$
   * for $p\ge2$ one may take
     $$
     g(x)=\sin\!\left(\frac{3\pi}{2}(1-x)\right),
     \qquad
     Q_p^N(g)<0.
     \tag{1.7}
     $$
   Since for $p>1/2$ the reflected kernel is continuous on $\overline{[0,1]^2}$, $Q_p^N$ is continuous on $L^2(0,1)$; multiplying these witnesses by smooth cutoffs supported in $(0,1)$ and letting the cutoffs converge in $L^2$ gives $C_c^\infty(0,1)$ witnesses with negative value as well.

Consequently, for every $N\ge2$,
$$
\boxed{\ C_p \text{ is reflection positive with respect to } \theta
\quad\Longleftrightarrow\quad 0<p\le1.\ }
\tag{1.8}
$$
At $p=0$ the reflected form is identically zero on test functions supported in the open edge $e_1$ (since $C_0$ is the identity distribution and $e_1\cap e_2$ has measure zero), so including $p=0$ only gives a degenerate nonnegative form.

The theorem is new for every $N\ge3$ (metric star graphs, not intervals); the $N=2$ case is the midpoint reflection on a twice-unit interval and is stated only for uniformity. See Section 5 for the precise separation from the archive.

### Proposition 1 (explicit endpoint $p=2$ kernel and rational witness)

For every $N\ge2$,
$$
C_2^{(1,2)}(x,y)=\frac{(1-x)(1-y)}{6N}
  \bigl[\,2+2(x+y)-x^2-y^2\,\bigr].
\tag{1.9}
$$
Moreover, with $m_j:=\int_0^1 x^j(1-x)f(x)\,dx$,
$$
Q_2^N(f)=\frac{1}{3N}\,m_0\bigl(m_0+2m_1-m_2\bigr).
\tag{1.10}
$$
In particular, for the rational polynomial $f_2(x)=x-\frac{7}{20}$ one has
$m_0=-\frac{1}{120}$, $m_0+2m_1-m_2=\frac{1}{48}$, and hence
$$
Q_2^N(f_2)=-\frac{1}{17280\,N}<0.
\tag{1.11}
$$

---

## 2. Spectrum and the resolvent cross-kernel

### Lemma 2.1 (spectrum and eigenfunctions)

The spectrum of $A_N$ is
$$
\sigma(A_N)
 =\left\{\left((m+\tfrac12)\pi\right)^2:\ m\ge0\right\}
  \ \cup\
  \left\{(n\pi)^2:\ n\ge1\right\},
\tag{2.1}
$$
where the first family is simple and the second has multiplicity $N-1$. An orthonormal basis of eigenfunctions is:

* for $m\ge0$, $k_m=(m+\frac12)\pi$,
  $$
  \phi_m^{(s)}(x_1,\dots,x_N)
   =\sqrt{\frac2N}\,\sin\!\bigl(k_m(1-x_j)\bigr)
   \quad\text{on edge }e_j,
  \tag{2.2}
  $$
  with eigenvalue $k_m^2$;
* for $n\ge1$ and any vector $a=(a_1,\dots,a_N)\in\mathbb R^N$ with
  $\sum_{j=1}^N a_j=0$ and $\sum_{j=1}^N a_j^2=1$,
  $$
  \phi_{n,a}^{(a)}(x_1,\dots,x_N)
   =\sqrt2\,a_j\,\sin\!\bigl(n\pi(1-x_j)\bigr)
   \quad\text{on edge }e_j,
  \tag{2.3}
  $$
  with eigenvalue $(n\pi)^2$.

**Proof.** Let $u\neq0$ satisfy $-u_j''=\lambda u_j$ on each edge with $u_j(1)=0$. Put $\lambda=k^2$ with $k>0$ (the case $k=0$ gives only the zero function because $u_j$ is affine and vanishes at $x=1$). Then
$u_j(x)=A_j\sin(k(1-x))$ for real constants $A_j$. Continuity at the vertex gives
$A_1\sin k=\cdots=A_N\sin k$.

If $\sin k\neq0$, then all $A_j$ are equal, say $A_j=A$. The Kirchhoff condition is
$$
\sum_{j=1}^N u_j'(0)
 =\sum_{j=1}^N(-A k\cos k)
 =-N A k\cos k=0,
$$
hence $\cos k=0$ and $k=(m+\frac12)\pi$. Normalizing gives (2.2).

If $\sin k=0$, then $k=n\pi$ and the continuity condition imposes no restriction on the $A_j$; the Kirchhoff condition is
$$
0=\sum_{j=1}^N(-A_j n\pi\cos n\pi)
 =-n\pi(-1)^n\sum_{j=1}^N A_j,
$$
hence $\sum_j A_j=0$. Normalizing gives (2.3). Completeness follows from the standard spectral theorem for the self-adjoint operator (1.1), or by the standard Sturm–Liouville expansion on each edge. $\square$

### Lemma 2.2 (resolvent cross-kernel)

For $k>0$, the kernel of $(A_N+k^2)^{-1}$ between the edges $e_1$ and $e_2$ is
$$
G_k^{(1,2)}(x,y)
 =\frac{2\,\sinh(k(1-x))\,\sinh(k(1-y))}
        {N\,k\,\sinh(2k)} ,
\qquad x,y\in[0,1].
\tag{2.4}
$$

**Proof.** Let $h_k(x):=\sinh(k(1-x))/\sinh k$, so that $h_k(0)=1$, $h_k(1)=0$ and $-h_k''+k^2h_k=0$. Let
$$
G_{\mathrm{single}}(x,y):=
 \frac{\sinh(k\min(x,y))\,\sinh(k(1-\max(x,y)))}{k\sinh k}
\tag{2.5}
$$
be the Dirichlet Green function of $-\partial_x^2+k^2$ on the single interval $(0,1)$. Fix $y$ on $e_2$ and look for a solution of $(A_N+k^2)u=\delta_y$ with $u=0$ at all leaves. By symmetry, set
$$
u_1(x)=U h_k(x),\qquad
u_j(x)=U h_k(x)\quad(j\ge3),
\qquad
u_2(x)=G_{\mathrm{single}}(x,y)+U h_k(x).
$$
Then $u_j(0)=U$ for all $j$, $u_j(1)=0$, and $u_2$ has the required derivative jump $-1$ at $x=y$ (because $G_{\mathrm{single}}$ does and $U h_k$ is smooth). Moreover,
$\partial_x G_{\mathrm{single}}(0+,y)=\sinh(k(1-y))/\sinh k=h_k(y)$ and $h_k'(0)=-k\coth k$, so the Kirchhoff condition at the vertex reads
$$
\bigl(h_k(y)-Uk\coth k\bigr)+(N-1)\bigl(-Uk\coth k\bigr)=0,
$$
hence $U=h_k(y)/(N k\coth k)$. Therefore
$$
G_k^{(1,2)}(x,y)
 =u_1(x)\big|_{u_1(0)=U}
 =h_k(x)h_k(y)/(N k\coth k)
 =\frac{\sinh(k(1-x))\sinh(k(1-y))}{N k\sinh k\cosh k}
 =\frac{2\sinh(k(1-x))\sinh(k(1-y))}{N k\sinh(2k)},
$$
which is (2.4). $\square$

### Corollary 2.3 (endpoint $p=1$ kernel)

Taking $k\downarrow0$ in (2.4) gives
$$
G_0^{(1,2)}(x,y)=\frac{(1-x)(1-y)}{N}.
\tag{2.6}
$$
Indeed the numerator behaves like $2k^2(1-x)(1-y)$ while the denominator behaves like $N k\cdot 2k=2Nk^2$. Since $A_N^{-2}(A_N)=A_N^{-1}$, the Green function of $A_N$ is $G_0$, so $C_1^{(1,2)}=G_0$. This proves (1.5).

---

## 3. Positivity for $0<p\le1$

### 3.1 The range $0<p<1$

For $0<p<1$ and $\lambda>0$, the Beta integral gives
$$
\int_0^\infty\frac{t^{-p}}{\lambda+t}\,dt
 =\lambda^{-p}\frac{\pi}{\sin(\pi p)}.
\tag{3.1}
$$
Hence, in the functional calculus of the nonnegative self-adjoint operator $A_N$,
$$
A_N^{-p}=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}(A_N+t)^{-1}\,dt.
\tag{3.2}
$$
The integral converges in operator norm (near $t=0$, $\|(A_N+t)^{-1}\|\le\|A_N^{-1}\|$ and $\int_0^1t^{-p}dt<\infty$; near $t=\infty$, $\|(A_N+t)^{-1}\|\le t^{-1}$ and $\int_1^\infty t^{-p-1}dt<\infty$). Passing to the $(1,2)$ cross-kernel using (2.4) with $k=\sqrt t$ and $dt=2k\,dk$ gives
$$
\begin{aligned}
C_p^{(1,2)}(x,y)
 &=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}G_{\sqrt t}^{(1,2)}(x,y)\,dt\\
 &=\frac{\sin(\pi p)}{\pi}\int_0^\infty k^{-2p}
   \frac{2\sinh(k(1-x))\sinh(k(1-y))}{N k\sinh(2k)}\,2k\,dk\\
 &=\frac{4\sin(\pi p)}{N\pi}\int_0^\infty
   k^{-2p}\frac{\sinh(k(1-x))\sinh(k(1-y))}{\sinh(2k)}\,dk .
\end{aligned}
\tag{3.3}
$$
Multiplying by $f(x)f(y)$ and integrating over $[0,1]^2$ yields (1.4). The integrand in (1.4) is nonnegative because $\sin(\pi p)>0$ on $(0,1)$ and $\sinh(2k)>0$ for $k>0$. For $f\in C_c^\infty(0,1)$, the integrals converge: at $k\to\infty$ one has $\int f\sinh(k(1-x))\,dx=O(e^k)$, so the integrand is $O(k^{-2p}e^{-k})$; at $k\to0$ one has $\int f\sinh(k(1-x))\,dx=k\int(1-x)f(x)\,dx+O(k^3)$, so the integrand is $O(k^{1-2p})$, which is integrable for $p<1$.

If $Q_p^N(f)=0$ with $f\in C_c^\infty(0,1)$, then
$A_k(f):=\int_0^1f(x)\sinh(k(1-x))\,dx=0$ for all $k>0$. Expanding $\sinh(k(1-x))$ in a power series and using analyticity in $k$, all odd moments vanish:
$$
\int_0^1 f(x)(1-x)^{2m+1}\,dx=0\qquad(m=0,1,2,\dots).
\tag{3.4}
$$
Let $f$ be supported in $[a,b]\subset(0,1)$ and put $u=1-x$, $g(u)=u\,f(1-u)$, supported in $[1-b,1-a]\subset(0,1)$. Then (3.4) says
$\int g(u)(u^2)^m\,du=0$ for all $m\ge0$. Since the polynomials in $u^2$ are dense in $C[1-b,1-a]$ (the map $u\mapsto u^2$ is a homeomorphism of this interval), $g=0$ and hence $f=0$. This proves strict positivity on $C_c^\infty(0,1)$.

### 3.2 Endpoint $p=1$

By Corollary 2.3, $C_1^{(1,2)}(x,y)=(1-x)(1-y)/N$. Therefore
$$
Q_1^N(f)=\frac1N\int_0^1\!\!\int_0^1 f(x)f(y)(1-x)(1-y)\,dx\,dy
 =\frac1N\left(\int_0^1(1-x)f(x)\,dx\right)^2\ge0,
$$
which is (1.5). The form is rank one, so its kernel is exactly the hyperplane $\int(1-x)f=0$. This proves parts 1 and 2 of Theorem 1.

---

## 4. Failure for every $p>1$

### 4.1 The range $1<p<2$

For $1<p<2$ and $\lambda>0$, put $t=\lambda s$ in the Beta integral:
$$
\begin{aligned}
\int_0^\infty t^{-p}\left(\frac{1}{\lambda+t}-\frac1\lambda\right)dt
 &=-\frac1\lambda\int_0^\infty\frac{t^{1-p}}{\lambda+t}\,dt\\
 &=-\lambda^{-p}\int_0^\infty\frac{s^{1-p}}{1+s}\,ds
 =-\lambda^{-p}\frac{\pi}{\sin(\pi(2-p))}
 =\lambda^{-p}\frac{\pi}{\sin(\pi p)}.
\end{aligned}
$$
Hence
$$
\lambda^{-p}
 =\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
   \left(\frac{1}{\lambda+t}-\frac1\lambda\right)dt,
\qquad 1<p<2.
\tag{4.1}
$$
For a bounded self-adjoint operator with spectrum in $[\lambda_1,\infty)$ (here $\lambda_1=\pi^2/4>0$), the operator version converges in norm because
$(A_N+t)^{-1}-A_N^{-1}=-tA_N^{-1}(A_N+t)^{-1}=O(t)$ as $t\to0$ and is bounded by $2\|A_N^{-1}\|$ as $t\to\infty$. Thus
$$
A_N^{-p}=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
  \bigl((A_N+t)^{-1}-A_N^{-1}\bigr)\,dt,
\qquad 1<p<2.
\tag{4.2}
$$
Taking the $(1,2)$ cross-kernel, using Lemma 2.2 and Corollary 2.3, gives for every bounded real $f$ supported on $e_1$
$$
Q_p^N(f)=\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}
\left[
 \frac{2}{N\sqrt t\,\sinh(2\sqrt t)}
 \left(\int_0^1f(x)\sinh(\sqrt t(1-x))\,dx\right)^2
 -\frac1N\left(\int_0^1(1-x)f(x)\,dx\right)^2
\right]dt.
\tag{4.3}
$$
Choose $f_0(x)=\frac13-x$. Substituting $u=1-x$ gives
$$
\int_0^1(1-x)f_0(x)\,dx
 =\int_0^1 u\left(u-\frac23\right)du
 =\frac13-\frac13=0.
\tag{4.4}
$$
Let $A_k(f_0)=\int_0^1(u-\frac23)\sinh(ku)\,du$. Termwise expansion of $\sinh(ku)$ gives
$$
A_k(f_0)
 =\sum_{m=0}^\infty\frac{k^{2m+1}}{(2m+1)!}
   \left(\frac{1}{2m+3}-\frac{2}{3(2m+2)}\right).
\tag{4.5}
$$
For $m=0$ the coefficient is $\frac13-\frac13=0$; for $m\ge1$ it equals
$$
\frac{1}{2m+3}-\frac{1}{3(m+1)}
 =\frac{3(m+1)-(2m+3)}{3(2m+3)(m+1)}
 =\frac{m}{3(2m+3)(m+1)}>0.
\tag{4.6}
$$
Therefore $A_k(f_0)>0$ for every $k>0$. In particular, for every $t>0$ the bracket in (4.3) is
$$
\frac{2}{N\sqrt t\,\sinh(2\sqrt t)}\,A_{\sqrt t}(f_0)^2>0,
$$
and the weight $t^{-p}$ is positive and integrable as in Section 3.1. Since $\sin(\pi p)<0$ for $1<p<2$, it follows that
$$
Q_p^N(f_0)<0,\qquad 1<p<2.
\tag{4.7}
$$
This proves (1.6). For $p>1/2$ the kernel $C_p^{(1,2)}$ is continuous on $[0,1]^2$, so $Q_p^N$ is continuous in $L^2(0,1)$; multiplying $f_0$ by smooth cutoffs supported in $(0,1)$ and converging to $f_0$ in $L^2$ yields a $C_c^\infty(0,1)$ witness with negative value.

### 4.2 The range $p\ge2$

The spectral expansion of $C_p^{(1,2)}$ for $p\ge2$ converges normally on $[0,1]^2$. From Lemma 2.1:
* the simple symmetric modes (2.2) contribute
  $\frac2N\sum_{m\ge0}\bigl(((m+\frac12)\pi)^2\bigr)^{-p}
   \sin(k_m(1-x))\sin(k_m(1-y))$;
* the antisymmetric modes (2.3) span the $(N-1)$-dimensional space $\sum a_j=0$. In an orthonormal basis of that space one has $\sum_\alpha a_1^{(\alpha)}a_2^{(\alpha)}=-\frac1N$ (the diagonal of the orthogonal projection onto $\{a:\sum a_j=0\}$ is $1-\frac1N$, while the off-diagonal entry is $-\frac1N$). Since the eigenfunction $\phi_{n,a}^{(a)}$ carries the factor $\sqrt2 a_j$, the cross contribution is
  $2(-\frac1N)\sum_{n\ge1}((n\pi)^2)^{-p}\sin(n\pi(1-x))\sin(n\pi(1-y))$.

Therefore, for $p\ge2$,
$$
\begin{aligned}
C_p^{(1,2)}(x,y)
 &=\frac2N\sum_{m=0}^{\infty}\left((m+\tfrac12)\pi\right)^{-2p}
    \sin\!\bigl((m+\tfrac12)\pi(1-x)\bigr)
    \sin\!\bigl((m+\tfrac12)\pi(1-y)\bigr)\\
 &\quad-\frac2N\sum_{n=1}^{\infty}(n\pi)^{-2p}
    \sin\!\bigl(n\pi(1-x)\bigr)\sin\!\bigl(n\pi(1-y)\bigr).
\end{aligned}
\tag{4.8}
$$
Indeed for $p\ge2$ both series converge absolutely and uniformly.

Now let
$$
g(x)=\sin\!\left(\frac{3\pi}{2}(1-x)\right)
 =\sin\!\left(\frac{3\pi}{2}u\right),\qquad u=1-x\in[0,1].
\tag{4.9}
$$
Put
$a_m:=\int_0^1\sin(\frac{3\pi}{2}u)\sin((m+\frac12)\pi u)\,du$
and
$b_n:=\int_0^1\sin(\frac{3\pi}{2}u)\sin(n\pi u)\,du$.
The half-integer sines $\sin((m+\frac12)\pi u)$ are orthogonal on $(0,1)$ with squared norm $1/2$, and $\sin(\frac{3\pi}{2}u)$ is the member $m=1$ of this family. Hence
$$
a_1=\frac12,\qquad a_m=0\quad(m\ne1).
\tag{4.10}
$$
For the integer-sine coefficients, product-to-sum gives for every $n\ge1$
$$
\begin{aligned}
b_n
 &=\frac12\int_0^1\left[\cos\!\left(\left(n-\frac32\right)\pi u\right)
                    -\cos\!\left(\left(n+\frac32\right)\pi u\right)\right]du\\
 &=\frac12\left[
   \frac{\sin((n-\frac32)\pi)}{(n-\frac32)\pi}
  -\frac{\sin((n+\frac32)\pi)}{(n+\frac32)\pi}\right]
 =\frac{(-1)^n\,n}{\pi(n^2-\frac94)}.
\end{aligned}
\tag{4.11}
$$
In particular $b_1=\frac{4}{5\pi}$. Substituting (4.8)–(4.11) into (1.3),
$$
Q_p^N(g)
 =\frac2N\left[
   \frac14\left(\left(\frac{3\pi}{2}\right)^2\right)^{-p}
   -\sum_{n=1}^{\infty}(n\pi)^{-2p}\,\frac{n^2}{\pi^2(n^2-\frac94)^2}
  \right].
\tag{4.12}
$$
All terms in the sum are nonnegative, so, keeping only $n=1$,
$$
Q_p^N(g)
 \le \frac2N\left[
 \frac14\left(\frac{2}{3\pi}\right)^{2p}
 -\frac{16}{25\pi^{2p+2}}\right].
\tag{4.13}
$$
The bracket is strictly negative if and only if
$$
\frac{16}{25\pi^{2p+2}}
 >\frac14\left(\frac{2}{3\pi}\right)^{2p}
 \iff
 \frac{64}{25\pi^2}\left(\frac32\right)^{2p}>1.
\tag{4.14}
$$
For $p\ge2$,
$$
\frac{64}{25\pi^2}\left(\frac32\right)^{2p}
 \ge \frac{64}{25\pi^2}\cdot\frac{81}{16}
 =\frac{324}{25\pi^2}
 >\frac{324}{250}
 =\frac{162}{125}>1,
\tag{4.15}
$$
where we used the classical bound $\pi^2<10$. Hence
$$
Q_p^N(g)<0\qquad\text{for every }p\ge2.
\tag{4.16}
$$
This proves (1.7). Since $p\ge2>1/2$ the kernel is continuous and the same cutoff approximation gives compactly supported smooth witnesses.

### 4.3 The endpoint $p=2$: explicit kernel and rational witness

Here we verify Proposition 1. By the resolvent identity, $C_2=C_1\circ C_1$. We need the same-edge kernel of $C_1=A_N^{-1}$. Solving $-u''=\delta_y$ on the graph with Dirichlet leaves and Kirchhoff at $v$ gives, for $x,y$ on the same edge,
$$
C_1^{\mathrm{same}}(x,y)
 =\min(x,y)\bigl(1-\max(x,y)\bigr)+\frac{(1-x)(1-y)}{N}.
\tag{4.17}
$$
Indeed, on a single Dirichlet edge the Green function of $-d^2/dx^2$ is
$\min(x,y)(1-\max(x,y))$; adding $U(1-x)$ with $U=(1-y)/N$ enforces the Kirchhoff condition (the derivative at $0$ is $1-y-U$, and the remaining $N-1$ edges contribute $-(N-1)U$, whose sum vanishes).

For $x$ on $e_1$, $y$ on $e_2$, splitting the convolution over the edges gives
$$
\begin{aligned}
C_2^{(1,2)}(x,y)
 &=\frac{1-y}{N}\int_0^1 C_1^{\mathrm{same}}(x,t)(1-t)\,dt\\
 &\quad+\frac{1-x}{N}\int_0^1 C_1^{\mathrm{same}}(y,t)(1-t)\,dt
   +\frac{N-2}{N^2}(1-x)(1-y)\int_0^1(1-t)^2\,dt .
\end{aligned}
\tag{4.18}
$$
An elementary integral gives, for $x\in[0,1]$,
$$
\int_0^1 C_1^{\mathrm{same}}(x,t)(1-t)\,dt
 =\frac{x(1-x)(2-x)}6+\frac{1-x}{3N}.
\tag{4.19}
$$
Substituting (4.19) into (4.18) yields
$$
\begin{aligned}
C_2^{(1,2)}(x,y)
 &=\frac{(1-x)(1-y)}{N}
   \left[\frac{x(2-x)}6+\frac{y(2-y)}6\right]
   +\frac{(1-x)(1-y)}{3N}\\
 &=\frac{(1-x)(1-y)}{6N}
   \bigl[2(x+y)-x^2-y^2+2\bigr],
\end{aligned}
$$
which is (1.9). Multiplying by $f(x)f(y)$ and writing
$g(x)=(1-x)f(x)$ and $m_j=\int_0^1x^jg(x)\,dx$ gives
$$
\begin{aligned}
Q_2^N(f)
 &=\frac1{6N}\left(2m_0^2+4m_0m_1-2m_0m_2\right)\\
 &=\frac1{3N}m_0\left(m_0+2m_1-m_2\right),
\end{aligned}
$$
which is (1.10). For $f_2(x)=x-\frac7{20}$ one computes
$m_0=-\frac1{120}$ and
$m_0+2m_1-m_2=\frac1{48}$, hence
$$
Q_2^N(f_2)=\frac1{3N}\cdot\left(-\frac1{120}\right)\cdot\frac1{48}
 =-\frac{1}{17280\,N}<0.
$$
This proves Proposition 1 and gives a second, exact rational witness at $p=2$.

---

## 5. Sharpness, scope, limitations, relation to archived work

1. **Sharpness and endpoints.** The threshold is exact: reflection positivity holds for $0<p\le1$ and fails for every $p>1$. At $p=1$ the reflected covariance is the positive rank-one kernel $(1-x)(1-y)/N$; its kernel is the hyperplane $\{\int(1-x)f=0\}$. For $0<p<1$ the form is strictly positive on $C_c^\infty(0,1)$. For every $p>1$ there are explicit witnesses: $f_0=1/3-x$ for $1<p<2$, $g=\sin(\frac{3\pi}{2}(1-x))$ for $p\ge2$, and the rational polynomial $f_2=x-7/20$ at $p=2$. The bound (4.15) uses only the elementary inequality $\pi^2<10$.

2. **New content.** The model is a metric star graph $\Gamma_N$ with $N\ge3$ edges and the reflection that exchanges two edges while fixing the remaining $N-2$ edges; the operator is the spectral fractional power $A_N^{-p}$ of the Kirchhoff–Dirichlet quantum-graph Laplacian. The new material consists of: (i) the spectral cross-kernel expansion (4.8) and the resolvent cross-kernel (2.4); (ii) the exact reflection form (1.4) on the graph and its strict positivity/strictness proof; (iii) the endpoint rank-one formula (1.5) with the graph-dependent constant $1/N$; (iv) the failure proofs and explicit witnesses (1.6)–(1.7) for all $p>1$; (v) the explicit $p=2$ kernel and rational witness (1.9)–(1.11). No archived theorem is used as a black box: the proof rests on the standard spectral theorem for $A_N$, the explicit ODE Green function, and the Beta integral.

3. **Relation to archived and concurrent work.** The archived interval report `results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m3/report.md` treats the spectral Dirichlet Laplacian on the single interval $(0,1)$ with midpoint reflection and obtains threshold $0<p\le1$. The present graph problem is different: the domain has a branching vertex, the reflection swaps two distinct edges and fixes the remaining edges, the eigenfunctions and cross-kernel are those of the Kirchhoff–Dirichlet star (Lemma 2.1, Lemma 2.2), and the explicit formulas (2.4), (3.3), (4.8), (1.5), (1.9) are graph-specific. The $N=2$ specialization of the formulas is, after rescaling, the known midpoint interval model; it is included only as a consistency check and is not claimed as new. The archived boundary-triple report `results/fractional_krein_space_findings/swarm_smy58rl4k_m2/report.md` treats a single point interaction for the spectral fractional Dirichlet Laplacian on $(0,1)$ and has no reflection positivity statement. The archived finite-cycle covariance report `.../swarm_smy58rl4k_m1/report.md` concerns a finite discrete cycle with a rational symbol, not a metric star graph. No result from the concurrent Krein IV directions is used; in particular the present theorem is not a negative-index-finiteness statement for the interval reflection kernel and does not concern boundary triples, matrix Pick kernels, restricted fractional Laplacians, or Weyl laws.

4. **Scope and what is not claimed.** The theorem is for unit-length edges, Dirichlet at all leaves, Kirchhoff at the unique central vertex, and the reflection that swaps two edges and fixes all others. It does not treat: unequal edge lengths or general compact metric graphs/trees; cycles or nontrivial topology; Neumann, $\delta$, $\delta'$ or magnetic vertex conditions; restricted (integral) fractional Laplacians; other reflections; higher-dimensional analogues; or non-Gaussian/interacting fields. We do not determine the number of negative squares of the reflected form for $p>1$ (we prove only existence of at least one negative direction), nor do we construct a Krein/Pontryagin operator realization or claim any physics interpretation. The endpoint $p=0$ is degenerate and is mentioned only as a limit. No claim is made for $p<0$. All numerical/symbolic computations in `verify.py` are corroborative; the proofs above are analytic.

---

## 6. Deterministic verification summary

`verify.py` (Python; SymPy exact rational/symbolic arithmetic, mpmath at 40 digits, no randomness) checks:

1. the spectrum and eigenfunctions (2.2)–(2.3): Dirichlet and Kirchhoff conditions and orthogonality for $N=2,3,4$; the secular equation;
2. the resolvent cross-kernel (2.4): boundary values, derivative jump $-1$, Kirchhoff condition, the limit $k\to0$ giving (2.6), and agreement with the truncated spectral expansion of $(A_N+k^2)^{-1}$;
3. the Beta integral and the positivity identity (3.3)/(1.4) for sample $p,N$; the moment expansion of $A_k(f)$ and the strictness argument;
4. the endpoint rank-one form (1.5) and the moment identity for $f_0=1/3-x$;
5. the exact series coefficients (4.5)–(4.6) and $A_k(f_0)>0$ for sample $k$;
6. the integer-sine coefficients (4.11) by exact SymPy integration for $n=1,\dots,6$; the exact bound (4.14)–(4.15) using rational arithmetic and $\pi^2<10$; high-precision negativity of $Q_p^N(g)$ for $p=2,\frac52,3,4$ and $N=2,3,4,5$;
7. the explicit $p=2$ kernel (1.9), its convolution identity (4.18)–(4.19), the rank-two form (1.10), and the exact negative value (1.11) at $f_2=x-7/20$ for $N=2,3,4,5$;
8. consistency checks: $Q_p^N(f)>0$ for sample positive test functions in the range $0<p<1$ and negative values for the witnesses above.

The last line of `verify_output.txt` is `ALL CHECKS PASSED`.
