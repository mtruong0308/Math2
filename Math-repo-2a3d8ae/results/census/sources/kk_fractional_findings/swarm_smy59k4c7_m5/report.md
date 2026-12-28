# Fractional Goldberger–Wise radion stabilization: sharp trace threshold at $s=\tfrac12$, exact effective potential, and a certified stabilized minimum

**Author:** member m5 (swarm `smy59k4c7`), direction d5.

## 0. Statement in one paragraph

On a flat internal interval $(0,L)$ (the orbifold $S^1/\mathbb Z_2$ extra dimension), replace the bulk scalar kinetic operator $-\partial_x^2$ by its spectral fractional power $A_L^s$, $0<s\le 1$, and add the standard quadratic Goldberger–Wise boundary potentials. We prove a sharp threshold at $s=\tfrac12$:

* for $s>\tfrac12$, endpoint evaluation is continuous in the fractional energy norm, the effective radion potential $E_s(L)$ is well defined and has the exact closed form
  $$E_s(L)=\frac12\,v^{\mathsf T}\bigl(K^{-1}+G_s(L)\bigr)^{-1}v,$$
  where $K=\operatorname{diag}(\kappa_0,\kappa_L)$ and $G_s(L)$ is an explicit $2\times2$ Green matrix of convergent series; its small-$L$ and large-$L$ limits are explicit;
* for $0<s\le\tfrac12$, endpoint evaluation is unbounded in the fractional energy norm and, for every fixed $L>0$, the infimum of the Goldberger–Wise energy over smooth fields is $0$ and is not attained; thus the relaxed effective potential is identically zero and $L$-independent, so this fractional Goldberger–Wise mechanism cannot stabilize the radion;
* for $s=\tfrac34,\ \mu=1,\ \kappa_0=\kappa_L=1,\ v_0=1,\ v_L=0$ we certify with directed-rounding interval arithmetic that
  $$0.18210\le E_{3/4}\!\left(\tfrac25\right)\le 0.18268
  \quad<\quad
  \lim_{L\to\infty}E_{3/4}(L)=\frac{3\sqrt3}{2(8+3\sqrt3)}\approx0.196881
  \quad<\quad
  \lim_{L\to0^+}E_{3/4}(L)=\frac14 .$$
  Hence $E_{3/4}$ attains a global minimum at a finite interior length $L_*\approx0.373$, i.e. the radion is stabilized. At $s=1$ the same couplings give the exact constant $E_1(L)\equiv\tfrac14$; the dip is a genuinely fractional effect at this parameter point.

All constants, proofs and deterministic checks are below; the script `verify.py` ends with `ALL CHECKS PASSED` (saved in `verify_output.txt`).

---

## 1. Setup and definitions

Let $L>0$, $I_L=(0,L)$ and let $A_L$ be the Neumann Laplacian on $L^2(0,L)$:
$$A_L=-\frac{d^2}{dx^2},\qquad
D(A_L)=\{u\in H^2(0,L):u'(0)=u'(L)=0\}.$$
Its orthonormal eigenbasis is
$$\varphi_0(x)=\frac{1}{\sqrt L},\qquad \lambda_0=0,$$
$$\varphi_n(x)=\sqrt{\frac2L}\cos\!\left(\frac{n\pi x}{L}\right),\qquad
\lambda_n=\left(\frac{n\pi}{L}\right)^2,\quad n\ge1.$$

For $0<s\le1$, the **spectral fractional Neumann Laplacian** is defined by functional calculus,
$$A_L^s\varphi_0=0,\qquad A_L^s\varphi_n=\lambda_n^s\varphi_n=\left(\frac{n\pi}{L}\right)^{2s}\varphi_n\quad(n\ge1).$$
Fix a bulk mass parameter $\mu>0$ and set
$$B_{s,L}=A_L^s+\mu,\qquad
\mu_0=\mu,\qquad \mu_n=\mu+\left(\frac{n\pi}{L}\right)^{2s}\quad(n\ge1).$$
The energy (form) space is
$$\mathcal H_{s,L}:=D(B_{s,L}^{1/2})
 =\left\{u=\sum_{n\ge0}c_n\varphi_n:\ \|u\|_{B}^2:=\sum_{n\ge0}\mu_n|c_n|^2<\infty\right\},
$$
with inner product $\langle u,v\rangle_B=\sum_{n\ge0}\mu_n c_n\overline{d_n}$ for $u=\sum c_n\varphi_n$, $v=\sum d_n\varphi_n$. Smooth cosine polynomials are dense in $\mathcal H_{s,L}$.

Fix boundary couplings $\kappa_0,\kappa_L>0$ and boundary values $v_0,v_L\in\mathbb R$. For a smooth field $u$ define the quadratic Goldberger–Wise energy
$$E_{s,L}[u]
=\frac12\langle u,B_{s,L}u\rangle_{L^2}
+\frac{\kappa_0}{2}\bigl(u(0)-v_0\bigr)^2
+\frac{\kappa_L}{2}\bigl(u(L)-v_L\bigr)^2 .
\tag{1.1}$$
The $L$-dependent **effective radion potential** is $E_s(L):=\inf E_{s,L}[u]$ over smooth fields, whenever the infimum is well posed. The interval length $L$ is the radion/modulus of the internal interval.

> **Remark on the operator.** $A_L^s$ is the spectral fractional Laplacian (functional calculus of the Neumann Laplacian), not the integral/restricted fractional Laplacian on an interval. This is the same spectral convention used in the archived fractional-calculus volumes; see §7.

---

## 2. Sharp endpoint-trace threshold

For $u=\sum_{n\ge0}c_n\varphi_n$ define the two boundary series
$$G_0(L):=\sum_{n\ge0}\frac{\varphi_n(0)^2}{\mu_n}
 =\frac{1}{L\mu}+\frac{2}{L}\sum_{n=1}^{\infty}
 \frac{1}{\mu+(n\pi/L)^{2s}},
\tag{2.1}$$
$$G_1(L):=\sum_{n\ge0}\frac{\varphi_n(0)\varphi_n(L)}{\mu_n}
 =\frac{1}{L\mu}+\frac{2}{L}\sum_{n=1}^{\infty}
 \frac{(-1)^n}{\mu+(n\pi/L)^{2s}}.
\tag{2.2}$$
The sums are taken over $n\ge1$; the $n=0$ term is $\frac1L\cdot\frac1\mu$ in both.

### Lemma 1 (sharp trace threshold at $s=\tfrac12$)

**(a)** For $s>\tfrac12$, both series (2.1)–(2.2) converge absolutely and, for every $u\in\mathcal H_{s,L}$,
$$|u(0)|\le \sqrt{G_0(L)}\,\|u\|_B,\qquad |u(L)|\le \sqrt{G_0(L)}\,\|u\|_B,
\tag{2.3}$$
$$|u(0)-u(L)|\le \sqrt{2\bigl(G_0(L)-G_1(L)\bigr)}\,\|u\|_B,\qquad
|u(0)+u(L)|\le \sqrt{2\bigl(G_0(L)+G_1(L)\bigr)}\,\|u\|_B.
\tag{2.4}$$
In particular the cosine expansion of $u$ converges absolutely and uniformly, so endpoint values are unambiguous.

**(b)** For $0<s\le\tfrac12$ and every $L,\mu>0$, $G_0(L)=\infty$. More precisely, for $N\to\infty$,
$$\frac{2}{L}\sum_{n=1}^{N}\frac{1}{\mu+(n\pi/L)^{2s}}
 =\frac{2L^{2s-1}}{\pi^{2s}(1-2s)}\,N^{1-2s}+o\!\left(N^{1-2s}\right)\quad(0<s<\tfrac12),
\tag{2.5}$$
$$\frac{2}{L}\sum_{n=1}^{N}\frac{1}{\mu+(n\pi/L)^{2s}}
 =\frac{2}{\pi}\log N+O(1)\quad(s=\tfrac12).
\tag{2.6}$$
Endpoint evaluation is unbounded in the $\mathcal H_{s,L}$-norm on smooth fields: there exist cosine polynomials $W_N$ with $W_N(0)\to1$, $W_N(L)\to0$ and $\|W_N\|_B\to0$; hence there is no continuous trace map at $s\le\tfrac12$.

### Proof of Lemma 1

**(a)** Since $\mu_n=\mu+(n\pi/L)^{2s}$ and $\varphi_n(0)=\sqrt{2/L}$ for $n\ge1$, the series $G_0$ is comparable to $\sum n^{-2s}$, hence converges iff $2s>1$. The series $G_1$ is also absolutely convergent for $s>\tfrac12$, since its terms are bounded by $1/\mu_n\sim(L/(n\pi))^{2s}$. For a finite cosine polynomial $u$,
$$u(0)=\sum_{n\ge0}c_n\varphi_n(0).$$
Cauchy–Schwarz gives
$$|u(0)|^2
 =\left|\sum_{n\ge0}\frac{\varphi_n(0)}{\sqrt{\mu_n}}\,\sqrt{\mu_n}\,c_n\right|^2
 \le \left(\sum_{n\ge0}\frac{\varphi_n(0)^2}{\mu_n}\right)
 \left(\sum_{n\ge0}\mu_n|c_n|^2\right)
 =G_0(L)\|u\|_B^2.$$
The same argument applies at $x=L$. For the sums and differences use the coefficient vectors $\varphi_n(0)\pm\varphi_n(L)$, whose squared weighted sums are $2(G_0\pm G_1)$. Since cosine polynomials are dense in $\mathcal H_{s,L}$, these inequalities extend to all $u\in\mathcal H_{s,L}$; moreover $\sum_n|c_n|\le(\sum\mu_n|c_n|^2)^{1/2}(\sum\mu_n^{-1})^{1/2}<\infty$, so the boundary series converge absolutely and uniformly.

**(b)** For $s<\tfrac12$, $s=\tfrac12$, the divergence (2.5)–(2.6) follows by integral comparison for the decreasing function $f(x)=1/(\mu+(\pi x/L)^{2s})$:
$$\int_1^{N+1}f(x)\,dx\le \sum_{n=1}^N f(n)\le f(1)+\int_1^N f(x)\,dx,$$
with $\int_1^N x^{-2s}\,dx\sim N^{1-2s}/(1-2s)$ and $\int_1^N x^{-1}\,dx=\log N$.

For the explicit unbounded-trace sequence, fix $L$ and take $v_0=1,v_L=0$ first.
* If $0<s<\tfrac12$, let $c_n=n^{-1/2}$ for $n\ge2$ and
  $$U_N(x)=\sum_{n=2}^N c_n\cos\!\left(\frac{n\pi x}{L}\right),\qquad
  S_N=U_N(0)=\sum_{n=2}^N n^{-1/2}.$$
  Then $S_N\ge\int_2^{N+1}x^{-1/2}\,dx=2(\sqrt{N+1}-\sqrt2)\to\infty$,
  $$\|U_N\|_B^2\le \mu\sum_{n=2}^N\frac1n+\left(\frac{\pi}{L}\right)^{2s}\sum_{n=2}^N n^{2s-1}
  \le C_1 N^{2s},$$
  so $\|U_N\|_B/S_N\le C_2 N^{s-\frac12}\to0$. By the alternating-series test, $A_N:=U_N(L)=\sum_{n=2}^N(-1)^n n^{-1/2}$ is bounded.
* If $s=\tfrac12$, let $c_n=1/(n\log n)$ for $n\ge3$. Then
  $S_N=\sum_{n=3}^N\frac{1}{n\log n}\ge \log\log N-\log\log3\to\infty$, while
  $$\|U_N\|_B^2\le \sum_{n=3}^N \frac{\mu+\pi n/L}{n^2\log^2 n}\le C_3\sum_{n=3}^N\frac1{n\log^2 n}<\infty,$$
  so $\|U_N\|_B$ is bounded and $\|U_N\|_B/S_N\to0$; again $A_N=U_N(L)$ is bounded.

Define
$$W_N(x):=\frac{U_N(x)}{S_N}+\frac{U_N(L-x)}{S_N}.$$
Then $W_N$ is a cosine polynomial (since $\cos(n\pi(L-x)/L)=(-1)^n\cos(n\pi x/L)$), $W_N(0)=1+A_N/S_N\to1$, $W_N(L)=A_N/S_N+1\to1$. More generally, for arbitrary $v_0,v_L$ use
$$W_N(x):=v_0\,\frac{U_N(x)}{S_N}+v_L\,\frac{U_N(L-x)}{S_N};$$
then $W_N(0)\to v_0$, $W_N(L)\to v_L$. Because $x\mapsto L-x$ is an isometry of the Neumann cosine basis, $\|U_N(L-\cdot)\|_B=\|U_N\|_B$, hence
$$\|W_N\|_B\le (|v_0|+|v_L|)\frac{\|U_N\|_B}{S_N}\longrightarrow0.$$
Thus endpoint evaluation is unbounded, and in fact the boundary data can be matched with arbitrarily small energy norm. This proves (b). $\square$

---

## 3. The Green matrix and its asymptotic limits

For $s>\tfrac12$ define
$$G_s(L):=\begin{pmatrix}G_0(L)&G_1(L)\\ G_1(L)&G_0(L)\end{pmatrix},
\qquad K:=\begin{pmatrix}\kappa_0&0\\0&\kappa_L\end{pmatrix}.
\tag{3.1}$$

### Lemma 2 (positivity and limits)

Let $s>\tfrac12$. Then:

(i) $G_s(L)$ is positive definite for every $L>0$, because
$$G_0\pm G_1=\sum_{n\ge0}\frac{\bigl(\varphi_n(0)\pm\varphi_n(L)\bigr)^2}{\mu_n}>0.$$

(ii) As $L\downarrow0$,
$$\lim_{L\to0^+}G_0(L)+G_1(L)=+\infty,\qquad
\lim_{L\to0^+}G_0(L)-G_1(L)=0,
\tag{3.2}$$
and for every $\kappa_0,\kappa_L>0$,
$$\lim_{L\to0^+}E_s(L)
 =\frac{\kappa_0\kappa_L(v_0-v_L)^2}{2(\kappa_0+\kappa_L)}.
\tag{3.3}$$
For $\kappa_0=\kappa_L=\kappa$ this is $\kappa(v_0-v_L)^2/4$.

(iii) As $L\to\infty$,
$$\lim_{L\to\infty}G_1(L)=0,\qquad
\lim_{L\to\infty}G_0(L)=\mathfrak g_s(\mu)
 :=\frac{2}{\pi}\int_0^\infty\frac{dt}{\mu+t^{2s}}
 =\frac{\mu^{\frac1{2s}-1}}{s\,\sin\!\bigl(\frac{\pi}{2s}\bigr)} ,
\tag{3.4}$$
and
$$\lim_{L\to\infty}E_s(L)
 =\frac12\left[
 \frac{\kappa_0v_0^2}{1+\kappa_0\mathfrak g_s(\mu)}
 +\frac{\kappa_Lv_L^2}{1+\kappa_L\mathfrak g_s(\mu)}
 \right].
\tag{3.5}$$

### Proof of Lemma 2

**(i)** Both $G_0+G_1$ and $G_0-G_1$ are explicitly convergent sums of non-negative terms; they are strictly positive because the boundary functionals $u\mapsto u(0)\pm u(L)$ are nonzero.

**(ii)** Splitting the alternating signs,
$$G_0+G_1=\frac{2}{L\mu}+\frac{4}{L}\sum_{k=1}^\infty
 \frac{1}{\mu+\bigl(\frac{2k\pi}{L}\bigr)^{2s}}
 \ge \frac{2}{L\mu}\longrightarrow+\infty,$$
while
$$G_0-G_1=\frac{4}{L}\sum_{k=0}^\infty
 \frac{1}{\mu+\bigl(\frac{(2k+1)\pi}{L}\bigr)^{2s}}
 \le \frac{4}{L}\sum_{k=0}^\infty
 \left(\frac{L}{(2k+1)\pi}\right)^{2s}
 =\frac{4}{\pi^{2s}}\left(1-2^{-2s}\right)\zeta(2s)\;L^{2s-1}
 \longrightarrow0,$$
for $2s>1$. Set $g_\pm:=(G_0\pm G_1)$ and write $G_s=g_+P_++g_-P_-$, where
$P_\pm=\frac12\begin{pmatrix}1&\pm1\\ \pm1&1\end{pmatrix}$, so $P_+=\frac12 ww^{\mathsf T}$ with $w=(1,1)^{\mathsf T}$.
Let $A_L:=K^{-1}+g_-P_-$ and $M_L:=K^{-1}+G_s=A_L+\frac{g_+}{2}ww^{\mathsf T}$. By the Sherman–Morrison formula,
$$M_L^{-1}=A_L^{-1}
 -\frac{\frac{g_+}{2}\,A_L^{-1}w\,w^{\mathsf T}A_L^{-1}}
 {1+\frac{g_+}{2}\,w^{\mathsf T}A_L^{-1}w}.$$
As $L\downarrow0$, $g_-\to0$ and $g_+\to\infty$, so $A_L^{-1}\to K$ and the second term tends to
$\dfrac{K w w^{\mathsf T}K}{w^{\mathsf T}Kw}$. Hence
$$\lim_{L\to0^+}M_L^{-1}
 =K-\frac{Kww^{\mathsf T}K}{w^{\mathsf T}Kw}.$$
For any $v=(v_0,v_L)^{\mathsf T}$,
$$v^{\mathsf T}\!\left(K-\frac{Kww^{\mathsf T}K}{w^{\mathsf T}Kw}\right)v
 =v^{\mathsf T}Kv-\frac{(v^{\mathsf T}Kw)^2}{w^{\mathsf T}Kw}
 =\frac{\kappa_0\kappa_L}{\kappa_0+\kappa_L}(v_0-v_L)^2,$$
which gives (3.3) after multiplication by $\frac12$.

**(iii)** Let $f_L(n)=1/(\mu+(n\pi/L)^{2s})$, positive and decreasing in $n$. The alternating-series bound gives
$|\sum_{n\ge1}(-1)^nf_L(n)|\le f_L(1)\le 1/\mu$, hence
$|G_1(L)|\le \frac{1}{L\mu}+\frac{2}{L\mu}=\frac{3}{L\mu}\to0$.
For $G_0$, put $h=\pi/L$ and $f(x)=1/(\mu+x^{2s})$. Then
$$\frac{2}{L}\sum_{n=1}^\infty f_L(n)
 =\frac{2}{\pi}\,h\sum_{n=1}^\infty f(nh)
 \longrightarrow\frac{2}{\pi}\int_0^\infty f(x)\,dx,$$
because $f$ is continuous, positive and integrable for $2s>1$ (monotone Riemann-sum convergence). The $1/(L\mu)$ term tends to $0$. The integral evaluates by $t=\mu^{1/(2s)}u$:
$$\int_0^\infty\frac{dx}{\mu+x^{2s}}
 =\mu^{\frac1{2s}-1}\int_0^\infty\frac{du}{1+u^{2s}}
 =\mu^{\frac1{2s}-1}\,\frac{\pi}{2s\sin\!\bigl(\frac{\pi}{2s}\bigr)},$$
using $\int_0^\infty u^{a-1}/(1+u^b)\,du=\frac{\pi}{b\sin(\pi a/b)}$ with $a=1,b=2s$ (valid for $0<1<2s$). Multiplying by $2/\pi$ gives (3.4). Finally $G_s(L)\to\operatorname{diag}(\mathfrak g_s,\mathfrak g_s)$, so
$M_L^{-1}\to\operatorname{diag}\bigl(\kappa_0/(1+\kappa_0\mathfrak g_s),\kappa_L/(1+\kappa_L\mathfrak g_s)\bigr)$, which yields (3.5). $\square$

---

## 4. The exact effective potential for $s>\tfrac12$

### Theorem 1 (well-posedness and closed form)

Let $s>\tfrac12$, $\mu>0$, $\kappa_0,\kappa_L>0$, $v_0,v_L\in\mathbb R$. Then for every $L>0$:

(a) $E_{s,L}$ is continuous, strictly convex and coercive on $\mathcal H_{s,L}$; it has a unique minimizer $u_*\in\mathcal H_{s,L}$.

(b) The effective potential is
$$E_s(L)=\frac12\,v^{\mathsf T}\bigl(K^{-1}+G_s(L)\bigr)^{-1}v,
\qquad v=\begin{pmatrix}v_0\\ v_L\end{pmatrix},
\tag{4.1}$$
equivalently
$$E_s(L)=\frac{1}{2\Delta}
 \left[
 \left(\frac1{\kappa_L}+G_0\right)v_0^2
 -2G_1v_0v_L
 +\left(\frac1{\kappa_0}+G_0\right)v_L^2
 \right],
\tag{4.2}$$
with
$$\Delta=\left(\frac1{\kappa_0}+G_0\right)
 \left(\frac1{\kappa_L}+G_0\right)-G_1^2>0.$$
For $\kappa_0=\kappa_L=\kappa$, with $v_\pm=(v_0\pm v_L)/\sqrt2$,
$$E_s(L)=\frac12\left[
 \frac{v_+^2}{\kappa^{-1}+G_0+G_1}
 +\frac{v_-^2}{\kappa^{-1}+G_0-G_1}
 \right].
\tag{4.3}$$
(c) $L\mapsto E_s(L)$ is continuous on $(0,\infty)$, with the limits (3.3) and (3.5).

### Proof

By Lemma 1(a), for $u\in\mathcal H_{s,L}$ the endpoint values are bounded:
$|u(0)|\le\sqrt{G_0}\|u\|_B$, $|u(L)|\le\sqrt{G_0}\|u\|_B$. Hence
$$E_{s,L}[u]\ge \frac12\|u\|_B^2-\kappa_0|v_0|\sqrt{G_0}\|u\|_B
 -\kappa_L|v_L|\sqrt{G_0}\|u\|_B-\frac{\kappa_0v_0^2+\kappa_Lv_L^2}{2},$$
so $E_{s,L}$ is coercive. It is a continuous quadratic form with positive definite Hessian: the bulk term has Hessian $B_{s,L}\ge\mu>0$ and the boundary terms are squares of bounded linear functionals with positive coefficients. Strict convexity gives a unique minimizer.

To compute its value, let $\ell_0(u)=u(0)$ and $\ell_L(u)=u(L)$. By Riesz representation there are $w_0,w_L\in\mathcal H_{s,L}$ with $\langle w_i,u\rangle_B=\ell_i(u)$. Expanding $w_i=\sum_n w_{i,n}\varphi_n$ gives $w_{i,n}=\varphi_n(x_i)/\mu_n$, hence
$$\langle w_i,w_j\rangle_B
 =\sum_{n\ge0}\frac{\varphi_n(x_i)\varphi_n(x_j)}{\mu_n}
 =G_{ij},\qquad G=\begin{pmatrix}G_0&G_1\\G_1&G_0\end{pmatrix}.$$
For prescribed boundary data $u_b=(u(0),u(L))^{\mathsf T}$, the minimum of $\frac12\|u\|_B^2=\frac12\langle u,B_{s,L}u\rangle$ is attained at $u_{\min}=(G^{-1}u_b)_0w_0+(G^{-1}u_b)_1w_L$ and equals $\frac12u_b^{\mathsf T}G^{-1}u_b$: indeed every field with boundary data $u_b$ differs from $u_{\min}$ by an element of $\ker\ell_0\cap\ker\ell_L$, which is $B$-orthogonal to the Riesz representers $w_0,w_L$. Adding the boundary penalties, it remains to minimize over $u_b\in\mathbb R^2$:
$$E_s(L)=\min_{u_b\in\mathbb R^2}
 \left\{\frac12u_b^{\mathsf T}G^{-1}u_b
 +\frac12(u_b-v)^{\mathsf T}K(u_b-v)\right\}.$$
The minimizer satisfies $(G^{-1}+K)u_b=Kv$, and
$$E_s(L)=\frac12v^{\mathsf T}\Bigl[K-K(G^{-1}+K)^{-1}K\Bigr]v
 =\frac12v^{\mathsf T}(K^{-1}+G)^{-1}v,$$
where the last identity is the Woodbury identity $K-K(G^{-1}+K)^{-1}K=(K^{-1}+G)^{-1}$. Because $G$ is positive definite, $K^{-1}+G$ is positive definite and $\Delta=\det(K^{-1}+G)>0$; inverting the explicit $2\times2$ matrix gives (4.2). When $\kappa_0=\kappa_L=\kappa$, the eigenvectors of $G$ are $(1,\pm1)/\sqrt2$, giving (4.3).

Finally, $G_0(L)$ and $G_1(L)$ are continuous functions of $L>0$: on a compact interval $L\in[L_1,L_2]\subset(0,\infty)$, the terms are dominated by $C n^{-2s}$ for $n$ large and each term is continuous. Hence $E_s(L)$ is continuous; the limits are Lemma 2. $\square$

---

## 5. Sharp no-go for $0<s\le\tfrac12$

### Theorem 2 (collapse of the effective potential)

Let $0<s\le\tfrac12$, $\mu>0$, $\kappa_0,\kappa_L>0$, $v_0,v_L\in\mathbb R$. For every $L>0$,
$$\inf_{u\ \text{smooth}} E_{s,L}[u]=0.
\tag{5.1}$$
If $(v_0,v_L)\ne(0,0)$, the infimum is not attained by any nonzero smooth field (indeed not by any $u\in\mathcal H_{s,L}$ with the boundary trace interpretation). Consequently the relaxed effective potential is $E_s(L)\equiv0$ for all $L$: no $L$-dependence and no radion stabilization arise from this fractional Goldberger–Wise functional.

### Proof

For smooth fields, $E_{s,L}[u]\ge0$. By Lemma 1(b), for the cosine polynomials $W_N$ there,
$W_N(0)\to v_0$, $W_N(L)\to v_L$ and $\|W_N\|_B\to0$. Hence
$$E_{s,L}[W_N]
 =\frac12\|W_N\|_B^2
 +\frac{\kappa_0}{2}(W_N(0)-v_0)^2
 +\frac{\kappa_L}{2}(W_N(L)-v_L)^2\longrightarrow0.$$
Thus the infimum is $0$.

If a field $u$ attained $E_{s,L}[u]=0$, then every non-negative term vanishes, in particular
$\langle u,B_{s,L}u\rangle=0$. Since $B_{s,L}\ge\mu>0$, this forces $u=0$ in $L^2$. But then $u(0)=u(L)=0$ (for a smooth representative), so the boundary terms equal $\frac{\kappa_0}{2}v_0^2+\frac{\kappa_L}{2}v_L^2$, which vanishes only if $v_0=v_L=0$. Therefore for $(v_0,v_L)\ne(0,0)$ the infimum is not attained; for $v_0=v_L=0$ the zero field is the minimizer, still giving the $L$-independent value $0$. $\square$

> **Interpretation.** For $s\le\tfrac12$, point evaluation is not continuous in the fractional energy norm; boundary potentials cannot pin boundary data in the variational problem, and smooth fields can satisfy the boundary data at arbitrarily small bulk cost. The formal effective potential collapses. This is the fractional Goldberger–Wise no-go.

---

## 6. Certified stabilization for $s=\tfrac34$

### Theorem 3 (explicit stabilized radion)

Take $s=\tfrac34$, $\mu=1$, $\kappa_0=\kappa_L=1$, $v_0=1$, $v_L=0$. Then
$$\lim_{L\to0^+}E_{3/4}(L)=\frac14,\qquad
\lim_{L\to\infty}E_{3/4}(L)
 =\frac{3\sqrt3}{2(8+3\sqrt3)}\approx0.196881343,
\tag{6.1}$$
and, with directed-rounding interval arithmetic,
$$0.18210\le E_{3/4}\!\left(\frac25\right)\le0.18268.
\tag{6.2}$$
Hence $E_{3/4}$ attains its global minimum on $(0,\infty)$ at a finite interior length $L_*\in(0,\infty)$; numerically $L_*\approx0.3729$ and $E_{\min}\approx0.18216$. In particular this fractional Goldberger–Wise model stabilizes the radion.

### Proof

The limits follow from Lemma 2:
$E_0=\kappa_0\kappa_L(v_0-v_L)^2/[2(\kappa_0+\kappa_L)]=1/4$;
for $s=\tfrac34,\mu=1$,
$$\mathfrak g_{3/4}(1)
 =\frac{1}{\frac34\sin(2\pi/3)}
 =\frac{8}{3\sqrt3},$$
so
$E_\infty=\frac12\frac{1}{1+\mathfrak g_{3/4}(1)}
 =\frac{3\sqrt3}{2(8+3\sqrt3)}$.

For the certified bound, put $L=\tfrac25$, $s=\tfrac34$, $\mu=1$ and truncate the series at $N=5000$. For $n>N$,
$$0\le G_0(L)-G_0^{(N)}(L)
 =\frac2L\sum_{n>N}\frac{1}{1+(n\pi/L)^{3/2}}
 \le \frac2L\sum_{n>N}\left(\frac{L}{n\pi}\right)^{3/2}
 \le \frac2L\left(\frac{L}{\pi}\right)^{3/2}
 \int_N^\infty x^{-3/2}\,dx
 =\frac{4\sqrt L}{\pi^{3/2}\sqrt N}
 =:T_0.$$
With $L=2/5,N=5000$, $T_0=0.0064251\ldots$. For the alternating series,
$$\left|G_1(L)-G_1^{(N)}(L)\right|
 \le \frac2L\,\frac{1}{1+\bigl((N+1)\pi/L\bigr)^{3/2}}
 =:T_1=6.4232\times10^{-7}\ldots .$$
Summing the finite series with 60-digit decimal arithmetic under directed rounding (`ROUND_FLOOR`/`ROUND_CEILING` in `verify.py`) gives
$$G_0\in[3.0750749,\,3.0815001],\qquad
G_1\in[2.3350618,\,2.3350625].$$
A conservative outward-rounded box is
$$G_0\in[3.07507,3.08151],\qquad G_1\in[2.33506,2.33507].$$
(With the unrounded endpoints, evaluating the monotone expression below gives $0.1821101\ldots\le E\le0.1826778\ldots$.)

For $\kappa_0=\kappa_L=1$ and $v_0=1,v_L=0$, formula (4.2) simplifies to
$$E_{3/4}(L)=\frac12\,\frac{a}{a^2-c^2},\qquad a=1+G_0(L),\quad c=G_1(L).$$
On $a>|c|>0$,
$$\frac{\partial E}{\partial a}
 =-\frac12\frac{a^2+c^2}{(a^2-c^2)^2}<0,\qquad
\frac{\partial E}{\partial c}
 =\frac{ac}{(a^2-c^2)^2}>0.$$
Therefore on the box above the maximum occurs at $a_{\min}=1+3.07507$ and $c_{\max}=2.33507$, giving
$E_{3/4}(2/5)\le0.182679<0.18268$; the minimum occurs at $a_{\max}=1+3.08151$ and $c_{\min}=2.33506$, giving
$E_{3/4}(2/5)\ge0.182109>0.18210$. This proves (6.2).

Now $E_{3/4}$ is continuous on $(0,\infty)$ (Theorem 1) and has the finite limits (6.1). Choose $R>0$ such that $E_{3/4}(L)>0.19$ for $L>R$ (possible because $\lim_{L\to\infty}E_{3/4}(L)\approx0.196881>0.19$), and choose $\varepsilon>0$ such that $E_{3/4}(L)>0.24$ for $L<\varepsilon$ (possible because $\lim_{L\to0^+}E_{3/4}(L)=0.25>0.24$). Since $E_{3/4}(2/5)\le0.18268<0.19$, the global minimum of $E_{3/4}$ on $(0,\infty)$ is attained in the compact interval $[\varepsilon,R]$, hence at an interior point $L_*\in(\varepsilon,R)$. This proves existence of a finite-$L$ stable radion. $\square$

### Exact check at $s=1$ (contrast)

At $s=1$, $A_L^1=-\partial_x^2$ and the sums (2.1)–(2.2) have the closed forms (using standard partial-fraction identities)
$$G_0(L)=\frac{1}{m}\coth(mL),\qquad
G_1(L)=\frac{1}{m\sinh(mL)},\qquad m=\sqrt\mu .
\tag{6.3}$$
For the critical coupling $\kappa_0=\kappa_L=1/m$ and $v_L=0$,
$$a=\frac1\kappa+G_0=m(1+\coth(mL)),\qquad
c=G_1=m\,\frac{1}{\sinh(mL)},$$
and using $\coth^2-1=\operatorname{csch}^2$,
$$a^2-c^2=m^2\bigl[(1+\coth)^2-\operatorname{csch}^2\bigr]
 =2m^2(1+\coth)=2ma.$$
Hence
$$E_1(L)=\frac12\,\frac{a\,v_0^2}{a^2-c^2}
 =\frac{v_0^2}{4m}=\frac{v_0^2}{4\sqrt\mu},
$$
independent of $L$. For $\mu=1,v_0=1$ this is $E_1(L)\equiv1/4$. Thus the dip in Theorem 3 is genuinely due to the fractional exponent $s=\tfrac34$; at $s=1$ the same parameter point is exactly flat. This is a cross-check against the archived integer-order case, not a claim that integer-order quadratic Goldberger–Wise potentials can never stabilize for other data.

---

## 7. Scope, limitations, and relation to archived work

### Scope and limitations

* **Operator choice.** $A_L^s$ is the spectral fractional Neumann Laplacian on the flat interval $(0,L)$. The integral/restricted fractional Laplacian on an interval, the Caputo spatial derivative, and fractional operators on $S^1$ or higher-dimensional internal spaces are different models and are not covered.
* **Physical model.** The analysis is a controlled flat-space Goldberger–Wise module: a bulk scalar with fractional kinetic operator $A_L^s+\mu$ and quadratic boundary potentials. Gravity backreaction, warping (Randall–Sundrum), quartic Goldberger–Wise potentials, gauge fields, and quantum loops are not included. The modulus $L$ is an external parameter.
* **No-go scope.** Theorem 2 shows that the *ground-state (infimum) effective potential* of this particular quadratic functional is identically zero for $0<s\le\tfrac12$; it does not rule out other fractional stabilization mechanisms or metastable non-ground states.
* **Stabilization statement.** Theorem 3 proves existence of an interior global minimizer for one explicit parameter set. It does not prove uniqueness of the minimizer or compute the radion mass $m_{\rm radion}^2\propto E''(L_*)$ rigorously; the numerical location $L_*\approx0.3729$ is reported as verification only.
* **Numerics.** The interval bound (6.2) uses deterministic directed-rounding decimal summation for the finite series at $N=5000$ together with the analytic tail bounds; all numerical checks are in `verify.py`. No literature-priority claim is made.

### Relation to archived work

* The archived KK programme (`results/kk_roadmap.md`, item **C3**; `results/kk_findings/d4_witten_bubble/report.md`, Q3/D3) establishes that for the ordinary KK spectrum the Casimir energy of a spectator field gives $V(R)\propto c/R^4$ with no finite-$R$ minimum, and lists radion stabilization as open in general. That is a **different** modulus potential (quantum Casimir energy on a circle). The present report does not re-prove those Casimir results; it studies a fractional Goldberger–Wise scalar functional on an interval and proves a new sharp trace-threshold theorem and a certified minimum.
* The archived fractional-calculus volumes (`results/fractional_calculus_verified_theorems.tex`, Part VIII, and `results/fractional_operator_spectral_theory_findings.tex`) define the spectral fractional Laplacian on an interval by functional calculus and distinguish it from the integral fractional Laplacian; they also analyze Caputo boundary layers, Dirichlet spectral problems and trace thresholds for Caputo Sturm–Liouville problems. We use only the standard spectral-operator convention and standard Hilbert-space tools; the Neumann endpoint-trace threshold at $s=\tfrac12$, the Green matrix (2.1)–(2.2), the effective potential (4.1)–(4.3), the no-go theorem and the certified minimum are new in this report.
* No result of the p-adic/adelic KK archive, the circle KK-tower directions, the monopole/black-string/cosmology directions, or the other swarm members is used.

---

## 8. Verification summary

Running `python3 verify.py` (saved output `verify_output.txt`) performs deterministic checks:

1. $s=1$ reduction of $G_0,G_1$ to $\coth/\sinh$ and exact flatness $E_1(L)\equiv1/4$ for $\kappa=1/\sqrt\mu$;
2. partial-sum divergence rates $(2.5)$–$(2.6)$ for $s=\tfrac14,\tfrac12$ and convergence for $s=\tfrac34$;
3. explicit unbounded-trace sequences for $s=\tfrac14,\tfrac12$: normalized endpoint value $1$ with $\|U_N\|_B/S_N\to0$;
4. closed $2\times2$ formula versus direct finite-dimensional quadratic minimisation (three unrelated parameter sets, agreement to $10^{-8}$);
5. small-$L$ and large-$L$ limits $(3.3)$, $(3.5)$ including unequal couplings (with an exact tail-integral acceleration for the numerical large-$L$ check);
6. directed-rounding interval certificate (6.2), the comparison with $E_\infty\approx0.196881$ and $E_0=1/4$, and deterministic golden-section location $L_*\approx0.372856$, $E_{\min}\approx0.182164$;
7. collapse of the truncated effective potential toward $0$ for $s=0.4,0.5$ versus persistent $L$-dependence for $s=0.75$.

Final line: `ALL CHECKS PASSED`.
