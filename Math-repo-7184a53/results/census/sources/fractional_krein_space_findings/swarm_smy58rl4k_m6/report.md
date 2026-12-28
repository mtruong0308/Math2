# Fractional finite differences in Krein space: exact Pontryagin index on the cycle and asymptotic index on the path

Member `m6` of swarm `smy58rl4k`. No literature-priority claim is made.

## 1. Setting and summary

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with normalized measure $d\theta/(2\pi)$, and for $\alpha>0$ let
$$
w_k^{(\alpha)}:=(-1)^k\binom{\alpha}{k}\quad(k\ge 0),
\qquad
w_0=1,\qquad w_k^{(\alpha)}=\frac{k-1-\alpha}{k}\,w_{k-1}^{(\alpha)}\quad(k\ge1).
$$
Then $\sum_{k\ge0}w_k^{(\alpha)}z^k=(1-z)^\alpha$ for $|z|<1$, the series converges absolutely at every $z\in\mathbb T\setminus\{1\}$, and $\sum_{k\ge0}|w_k^{(\alpha)}|<\infty$ for every $\alpha>0$; at $z=1$ the sum is $0$ for $\alpha>0$. These coefficients define the periodic one-sided Grünwald--Letnikov difference $A_{N,\alpha}$ on $\mathbb C^N$ (the finite cycle) and the zero-extension finite-path difference $T_{N,\alpha}$ on $\mathbb C^N$ by
$$
A_{N,\alpha}:=\sum_{k=0}^{\infty}w_k^{(\alpha)}S_N^k,
\qquad
(T_{N,\alpha})_{jk}:=
\begin{cases}
w_{j-k}^{(\alpha)},&j\ge k,\\
0,&j<k,
\end{cases}
\qquad 0\le j,k\le N-1,
$$
where $S_N$ is the unitary cyclic shift $(S_Nu)_j=u_{j+1}$ (indices mod $N$). These two matrices and the Fourier symbol of $A_{N,\alpha}$ are archived background (Section 6). Here we study their **Hermitian parts**
$$
H_{N,\alpha}^{\mathrm{cyc}}:=\frac{A_{N,\alpha}+A_{N,\alpha}^*}{2},
\qquad
H_{N,\alpha}:=\frac{T_{N,\alpha}+T_{N,\alpha}^*}{2},
$$
that is, the Hermitian sesquilinear forms $h^{\mathrm{cyc}}_{N,\alpha}(u,v)=\langle u,H^{\mathrm{cyc}}_{N,\alpha}v\rangle$ and $h_{N,\alpha}(u,v)=\langle u,H_{N,\alpha}v\rangle$, whose diagonal quadratic forms are $\operatorname{Re}\langle u,A_{N,\alpha}u\rangle$ and $\operatorname{Re}\langle u,T_{N,\alpha}u\rangle$. For a Hermitian form $h$ on $\mathbb C^N$, the number of negative squares (its Pontryagin index) is
$$
\kappa(h):=\max\{\dim V:\ V\subset\mathbb C^N,\ h|_{V\times V}\text{ is negative definite}\}.
$$
For a Hermitian matrix this is its number of negative eigenvalues counted with multiplicity. This is the finite-dimensional Krein-space invariant of the fractional difference.

The paper proves one sharp finite-cycle theorem (Theorem A) and one zero-extension theorem (Theorem B), together with an explicit example showing that the two finite-dimensional models have genuinely different inertia.

---

## 2. Main theorems

Put
$$
F_\alpha(z):=(1-z)^\alpha,\qquad
g_\alpha(\theta):=\operatorname{Re}F_\alpha(e^{i\theta})
=\bigl(2\sin(\theta/2)\bigr)^\alpha
\cos\!\Bigl(\alpha\Bigl(\frac{\theta}{2}-\frac{\pi}{2}\Bigr)\Bigr),
\quad 0\le\theta\le2\pi,
$$
with $g_\alpha(0)=0$; thus $g_\alpha\in C(\mathbb T)$ and $|g_\alpha|\le2^\alpha$.

### Theorem A (exact periodic Pontryagin index)

Let $N\ge2$ and $0<\alpha\le2$. In the Fourier basis of $S_N$, the eigenvalues of $A_{N,\alpha}$ are
$$
\lambda_k=a_\alpha(\theta_k):=(1-e^{i\theta_k})^\alpha
=\bigl(2\sin(\pi k/N)\bigr)^\alpha e^{\,i\alpha(\pi k/N-\pi/2)},
\qquad \theta_k=\frac{2\pi k}{N},\quad k=0,\dots,N-1,
$$
with $\lambda_0=0$. Consequently the eigenvalues of $H_{N,\alpha}^{\mathrm{cyc}}$ are the real numbers
$$
g_k:=g_\alpha(\theta_k)=\operatorname{Re}\lambda_k
=\bigl(2\sin(\pi k/N)\bigr)^\alpha\cos\!\bigl(\alpha(\pi k/N-\pi/2)\bigr),
\qquad k=0,\dots,N-1.
\tag{A.1}
$$
For $1\le k\le N-1$ the amplitude is strictly positive, so the sign of $g_k$ is the sign of $\cos(\alpha(\pi k/N-\pi/2))$. Define
$$
c_{N,\alpha}:=\frac N2\Bigl(1-\frac1\alpha\Bigr)>0
\qquad(1<\alpha\le2).
$$
Then:

1. **Hilbert/positive-semidefinite range $0<\alpha\le1$.** $g_0=0$ and $g_k>0$ for $1\le k\le N-1$. Hence
   $$
   \kappa\bigl(h^{\mathrm{cyc}}_{N,\alpha}\bigr)=0,\qquad
   \dim\ker H_{N,\alpha}^{\mathrm{cyc}}=1,\qquad
   \text{positive index}=N-1.
   $$

2. **Indefinite range $1<\alpha\le2$.** The negative eigenvalues of $H_{N,\alpha}^{\mathrm{cyc}}$ are exactly those $k\in\{1,\dots,N-1\}$ for which
   $$
   \left|\frac{k}{N}-\frac12\right|>\frac{1}{2\alpha},
   \qquad\text{equivalently}\qquad k<c_{N,\alpha}\ \text{ or }\ k>N-c_{N,\alpha}.
   $$
   Therefore the exact Pontryagin index is
   $$
   \boxed{\ \kappa\bigl(h^{\mathrm{cyc}}_{N,\alpha}\bigr)
   =2\bigl\lceil c_{N,\alpha}\bigr\rceil-2
   =2\left\lceil\frac N2\Bigl(1-\frac1\alpha\Bigr)\right\rceil-2\ }.
   \tag{A.2}
   $$
   The nullity and positive index are
   $$
   \dim\ker H_{N,\alpha}^{\mathrm{cyc}}
   =1+2\,\mathbf 1_{\{c_{N,\alpha}\in\mathbb N\}},
   \qquad
   n_+(H_{N,\alpha}^{\mathrm{cyc}})
   =N-\kappa\bigl(h^{\mathrm{cyc}}_{N,\alpha}\bigr)-1-2\,\mathbf 1_{\{c_{N,\alpha}\in\mathbb N\}}.
   $$
   In particular the finite-size negative-index threshold is sharp:
   $$
   \kappa\bigl(h^{\mathrm{cyc}}_{N,\alpha}\bigr)>0
   \iff c_{N,\alpha}>1
   \iff N>\frac{2\alpha}{\alpha-1}.
   \tag{A.3}
   $$
   At equality $N=2\alpha/(\alpha-1)$ (when it is an integer) one has $c=1$, hence $\kappa=0$, with two additional zero modes at $k=1$ and $k=N-1$. In particular, at $\alpha=2$ (the local second difference) one has $c_{N,2}=N/4$ and
   $$
   \kappa\bigl(h^{\mathrm{cyc}}_{N,2}\bigr)=2\Bigl\lceil\frac N4\Bigr\rceil-2,\qquad
   \dim\ker H_{N,2}^{\mathrm{cyc}}=1+2\,\mathbf 1_{\{4\mid N\}},
   $$
   while for $\alpha=3/2$ the corresponding threshold is $N\ge7$ ($c_{N,3/2}=N/6$).

3. **Krein-space interpretation.** For every $N,\alpha$ the quotient of $\mathbb C^N$ by $\ker H_{N,\alpha}^{\mathrm{cyc}}$, equipped with $h^{\mathrm{cyc}}_{N,\alpha}$, is a Pontryagin space $\Pi_{\kappa}$ with $\kappa=\kappa(h^{\mathrm{cyc}}_{N,\alpha})$ given by (A.2); a fundamental symmetry of the quotient is $J=\operatorname{sign}(H_{N,\alpha}^{\mathrm{cyc}})$ (extended by $0$ on the radical). The exact negative index grows asymptotically like $N(1-1/\alpha)$.

### Theorem B (zero-extension path: sharp positivity and asymptotic Pontryagin index)

Let $N\ge1$ and $0<\alpha\le2$, and let $H_{N,\alpha}=\tfrac12(T_{N,\alpha}+T_{N,\alpha}^*)$.

1. **Sharp positivity threshold.** If $0<\alpha\le1$, then $H_{N,\alpha}$ is positive definite for every $N\ge1$:
   $$
   \langle u,H_{N,\alpha}u\rangle
   =\frac1{2\pi}\int_0^{2\pi}g_\alpha(\theta)\,
      \Bigl|\sum_{j=0}^{N-1}u_j e^{ij\theta}\Bigr|^2d\theta>0
   \qquad(u\ne0).
   \tag{B.1}
   $$
   In particular $\kappa(h_{N,\alpha})=0$ for all $N$. For $\alpha=1$ the exact eigenvalues are
   $$
   \operatorname{spec}(H_{N,1})
   =\left\{1-\cos\frac{\pi j}{N+1}:j=1,\dots,N\right\}.
   \tag{B.2}
   $$

2. **Asymptotic eigenvalue distribution.** If $1<\alpha\le2$, then for every continuous function $F$ on $[-2^\alpha,2^\alpha]$,
   $$
   \lim_{N\to\infty}\frac1N\sum_{j=1}^N F\bigl(\lambda_j(H_{N,\alpha})\bigr)
   =\frac1{2\pi}\int_0^{2\pi}F\bigl(g_\alpha(\theta)\bigr)\,d\theta.
   \tag{B.3}
   $$
   In particular, writing $n_\pm(H_{N,\alpha})$ for the number of positive/negative eigenvalues and $n_0$ for the nullity,
   $$
   \boxed{\
   \lim_{N\to\infty}\frac{n_-(H_{N,\alpha})}{N}
   =1-\frac1\alpha,\qquad
   \lim_{N\to\infty}\frac{n_+(H_{N,\alpha})}{N}
   =\frac1\alpha,\qquad
   n_0(H_{N,\alpha})=o(N).\ }
   \tag{B.4}
   $$
   Thus the zero-extension fractional difference is also a Pontryagin form for $1<\alpha\le2$, with Pontryagin index asymptotic to $N(1-1/\alpha)$.

### Explicit contrast (cycle versus path)

At $N=4$, $\alpha=2$:
- The periodic matrix $A_{4,2}=(I-S_4)^2$ has eigenvalues $0,-2i,4,2i$; hence $H_{4,2}^{\mathrm{cyc}}$ has inertia $(\pi,\nu,\kappa)=(1,3,0)$.
- The path matrix $H_{4,2}$ has characteristic polynomial
  $$
  \det(\lambda I-H_{4,2})
  =\frac{(4\lambda^2-12\lambda-1)(4\lambda^2-4\lambda-1)}{16},
  $$
  so its eigenvalues are
  $$
  \frac{3+\sqrt{10}}2,\quad \frac{1+\sqrt2}{2},\quad
  \frac{1-\sqrt2}{2},\quad \frac{3-\sqrt{10}}2,
  $$
  and its inertia is $(2,0,2)$.

Hence the periodic and zero-extension fractional differences have different inertia already at $N=4$ and different finite-size thresholds; only their large-$N$ negative densities agree.

---

## 3. Proofs

### Lemma 1 (Toeplitz identity for the path)

For every $0<\alpha\le2$ the matrix $H_{N,\alpha}$ is the $N\times N$ Hermitian Toeplitz matrix of $g_\alpha$:
$$
(H_{N,\alpha})_{jk}=\widehat g_\alpha(j-k),\qquad 0\le j,k\le N-1,
\tag{3.1}
$$
where $\widehat f(m)=\frac1{2\pi}\int_0^{2\pi}f(\theta)e^{-im\theta}d\theta$. Equivalently, (B.1) holds for every $u\in\mathbb C^N$.

**Proof.** Since $F_\alpha(e^{i\theta})=\sum_{k\ge0}w_k^{(\alpha)}e^{ik\theta}$ and $\overline{F_\alpha(e^{i\theta})}=\sum_{k\ge0}w_k^{(\alpha)}e^{-ik\theta}$ by absolute convergence,
$$
g_\alpha(\theta)=\operatorname{Re}F_\alpha(e^{i\theta})
=w_0^{(\alpha)}+\frac12\sum_{k\ge1}w_k^{(\alpha)}(e^{ik\theta}+e^{-ik\theta}).
$$
Thus $\widehat g_\alpha(0)=w_0^{(\alpha)}=1$ and $\widehat g_\alpha(m)=\tfrac12 w_{|m|}^{(\alpha)}$ for $m\ne0$. Since $(H_{N,\alpha})_{jj}=w_0^{(\alpha)}=1$ and $(H_{N,\alpha})_{jk}=\tfrac12w_{|j-k|}^{(\alpha)}$ for $j\ne k$, this is (3.1). The identity (B.1) is the standard matrix coefficient formula
$\langle u,T_N(g)u\rangle=\frac1{2\pi}\int g(\theta)|\sum_j u_je^{ij\theta}|^2d\theta$. $\square$

### Lemma 2 (sign of the symbol)

Let $1<\alpha\le2$ and $\theta\in(0,2\pi)$. Then
$$
g_\alpha(\theta)<0
\iff \theta\in(0,\theta_c)\cup(2\pi-\theta_c,2\pi),
\qquad \theta_c:=\pi-\frac{\pi}{\alpha}=\pi\Bigl(1-\frac1\alpha\Bigr).
\tag{3.2}
$$
The zeros of $g_\alpha$ on $(0,2\pi)$ are exactly $\theta_c$ and $2\pi-\theta_c$, both simple. Moreover
$$
\frac1{2\pi}\operatorname{meas}\{\theta:g_\alpha(\theta)<0\}
=\frac{\theta_c}{\pi}=1-\frac1\alpha,
\qquad
\frac1{2\pi}\operatorname{meas}\{\theta:g_\alpha(\theta)>0\}
=\frac1\alpha.
\tag{3.3}
$$
For $0<\alpha\le1$ one has $g_\alpha(\theta)>0$ for every $\theta\in(0,2\pi)$.

**Proof.** Put $\psi=\theta/2-\pi/2\in(-\pi/2,\pi/2)$. For $1<\alpha\le2$ we have $\alpha\psi\in(-\alpha\pi/2,\alpha\pi/2)\subset[-\pi,\pi]$, and the amplitude $(2\sin(\theta/2))^\alpha$ is positive on $(0,2\pi)$. Hence $g_\alpha(\theta)<0$ iff $\cos(\alpha\psi)<0$ iff $|\alpha\psi|>\pi/2$ (within the stated interval), i.e. iff $|\theta-\pi|>\pi/\alpha$, which is (3.2); equality gives simple zeros. The measures are $2\theta_c$ and $2\pi-2\theta_c$. For $0<\alpha\le1$, $|\alpha\psi|\le\alpha\pi/2\le\pi/2$ and strict inequality on $(0,2\pi)$, so $\cos(\alpha\psi)>0$. $\square$

### Proof of Theorem A

The Fourier diagonalization of $A_{N,\alpha}$ and the formula $a_\alpha(\theta_k)$ are the archived Fourier-symbol theorem; they follow from $A_{N,\alpha}=\sum_k w_k^{(\alpha)}S_N^k$, $(S_Nu)\widehat{\ }_k=e^{i\theta_k}\widehat u_k$ (with our convention) and the generating identity. Since $S_N$ is unitary and the matrix is circulant, $A_{N,\alpha}^*$ has eigenvalues $\overline{\lambda_k}$, so the eigenvalues of $H_{N,\alpha}^{\mathrm{cyc}}$ are $\operatorname{Re}\lambda_k=g_k$ in (A.1).

For $1\le k\le N-1$ write $x_k=\pi k/N-\pi/2\in(-\pi/2,\pi/2)$. Then the sign of $g_k$ is the sign of $\cos(\alpha x_k)$.

If $0<\alpha\le1$, then $|\alpha x_k|<\alpha\pi/2\le\pi/2$, so $\cos(\alpha x_k)>0$; $g_0=0$, proving part 1.

Now $1<\alpha\le2$. Then $\cos(\alpha x_k)<0$ iff $|\alpha x_k|>\pi/2$ iff $|x_k|>\pi/(2\alpha)$ iff
$|k/N-1/2|>1/(2\alpha)$, i.e. $k<c_{N,\alpha}$ or $k>N-c_{N,\alpha}$. Since $0<c_{N,\alpha}\le N/4$, the two intervals are disjoint and symmetric under $k\mapsto N-k$. The number of integers $k$ with $1\le k<c_{N,\alpha}$ equals $\max(0,\lceil c_{N,\alpha}\rceil-1)=\lceil c_{N,\alpha}\rceil-1$ (because $c_{N,\alpha}>0$). Doubling gives (A.2). The only zeros $g_k=0$ with $1\le k\le N-1$ occur when $\cos(\alpha x_k)=0$, i.e. $|x_k|=\pi/(2\alpha)$, i.e. $k=c_{N,\alpha}$ or $k=N-c_{N,\alpha}$; these are integers exactly when $c_{N,\alpha}\in\mathbb N$, and then they are two distinct modes. Together with $k=0$ this gives the stated nullity and positive index. The threshold (A.3) is immediate from (A.2) and $c>0$: $\lceil c\rceil-1>0$ iff $c>1$. The Krein-space statement follows from Sylvester's law of inertia applied to the Hermitian matrix $H_{N,\alpha}^{\mathrm{cyc}}$. $\square$

### Lemma 3 (Toeplitz eigenvalue distribution)

Let $g\in C(\mathbb T)$ be real with Fourier coefficients $a_m=\widehat g(m)$ satisfying $\sum_{m\in\mathbb Z}|a_m|<\infty$, and let $T_N(g)_{jk}=a_{j-k}$, $0\le j,k\le N-1$. Then for every continuous $F$ on $[-\|g\|_\infty,\|g\|_\infty]$,
$$
\lim_{N\to\infty}\frac1N\sum_{j=1}^N F\bigl(\lambda_j(T_N(g))\bigr)
=\frac1{2\pi}\int_0^{2\pi}F(g(\theta))\,d\theta.
\tag{3.4}
$$

**Proof.** First let $Q(t)=t^m$, $m\ge1$. Expanding the trace,
$$
\frac1N\operatorname{Tr}\bigl(T_N(g)^m\bigr)
=\frac1N\sum_{j=0}^{N-1}\sum_{k_1,\dots,k_{m-1}=0}^{N-1}
a_{j-k_1}a_{k_1-k_2}\cdots a_{k_{m-1}-j}.
$$
Put $d_1=j-k_1,\dots,d_m=k_{m-1}-j$, so $\sum_{r=1}^m d_r=0$. For each fixed tuple $(d_1,\dots,d_m)$ with sum zero, the number of $(j,k_1,\dots,k_{m-1})\in\{0,\dots,N-1\}^m$ giving these differences is at most $N$ and equals $N(1+o(1))$ as $N\to\infty$ (the admissible $j$'s form an intersection of $m$ integer intervals of length $N$, whose length differs from $N$ by at most $\sum_{r=1}^m|d_r|$). Since $\sum_{m\in\mathbb Z}|a_m|<\infty$, the summands are dominated by an absolutely summable function of $(d_1,\dots,d_m)$; dominated convergence gives
$$
\lim_{N\to\infty}\frac1N\operatorname{Tr}\bigl(T_N(g)^m\bigr)
=\sum_{d_1+\cdots+d_m=0}\prod_{r=1}^m a_{d_r}
=\frac1{2\pi}\int_0^{2\pi}g(\theta)^m\,d\theta,
$$
the last equality being the zero Fourier coefficient of $g^m$. By linearity the same holds for every polynomial $Q$. The eigenvalues of $T_N(g)$ lie in $[-\|g\|_\infty,\|g\|_\infty]$ because
$\langle u,T_N(g)u\rangle=\frac1{2\pi}\int g|\sum_ju_je^{ij\theta}|^2d\theta$. Approximating a continuous $F$ uniformly on this interval by a polynomial (Weierstrass) yields (3.4). $\square$

### Proof of Theorem B

By Lemma 1, $H_{N,\alpha}=T_N(g_\alpha)$.

**(1)** Let $0<\alpha\le1$. By Lemma 2, $g_\alpha>0$ on $(0,2\pi)$ and $g_\alpha(0)=0$. For $u\ne0$ the polynomial $p_u(z)=\sum_{j=0}^{N-1}u_jz^j$ is not identically zero on $\mathbb T$, so $|p_u|^2>0$ on a set of positive measure. Hence the integral in (B.1) is strictly positive; $H_{N,\alpha}$ is positive definite. At $\alpha=1$, $w_0=1,w_1=-1,w_k=0$ for $k\ge2$, so $H_{N,1}$ is the tridiagonal Toeplitz matrix with diagonal $1$ and off-diagonals $-1/2$; its eigenvalues are $1+2(-1/2)\cos(\pi j/(N+1))=1-\cos(\pi j/(N+1))$, $j=1,\dots,N$, which proves (B.2).

**(2)** Let $1<\alpha\le2$. The Fourier coefficients of $g_\alpha$ are $a_0=1$, $a_m=\frac12w_{|m|}^{(\alpha)}$ for $m\ne0$. Since $\sum_{k\ge0}|w_k^{(\alpha)}|<\infty$ (archived summability), Lemma 3 applies and gives (B.3).

To extract the negative and positive counts from (B.3), fix $\delta>0$ and choose continuous functions $\psi_\delta,\chi_\delta,\varphi_\delta$ on $\mathbb R$ with values in $[0,1]$ such that
- $\psi_\delta=1$ on $(-\infty,-2\delta]$, $\psi_\delta=0$ on $[-\delta,\infty)$;
- $\chi_\delta=1$ on $(-\infty,-2\delta]$, $\chi_\delta=0$ on $[-\delta,\infty)$;
- $\varphi_\delta=1$ on $[-2\delta,0]$, $\varphi_\delta=0$ outside $(-3\delta,\delta)$.

Then for every $N$,
$$
\sum_j\chi_\delta(\lambda_j)\le n_-(H_{N,\alpha})\le
\sum_j\psi_\delta(\lambda_j)+\sum_j\varphi_\delta(\lambda_j),
$$
because on every negative eigenvalue either $\psi_\delta$ or $\varphi_\delta$ equals $1$, and $n_0(H_{N,\alpha})\le\sum_j\varphi_\delta(\lambda_j)$ because $\varphi_\delta(0)=1$. Applying (B.3) to $\psi_\delta,\chi_\delta,\varphi_\delta$ and then letting $\delta\downarrow0$ (using that the zero set $\{g_\alpha=0\}$ has Lebesgue measure zero by Lemma 2) gives (B.4). More explicitly, $\frac1{2\pi}\int\psi_\delta(g_\alpha)\to\frac1{2\pi}\operatorname{meas}\{g_\alpha<0\}=1-\frac1\alpha$, $\frac1{2\pi}\int\chi_\delta(g_\alpha)\to1-\frac1\alpha$, and $\frac1{2\pi}\int\varphi_\delta(g_\alpha)\to0$; together with $n_+=N-n_--n_0$ this yields both limits. $\square$

### Proof of the explicit contrast

At $N=4,\alpha=2$, $g_2(\theta)=1-2\cos\theta+\cos2\theta$, and $(I-S_4)^2$ has eigenvalues $(1-i)^2=-2i$, $(1-(-1))^2=4$, $(1+i)^2=2i$ and $0$, so the real parts are $0,0,4,0$. For the path, $w_0=1,w_1=-2,w_2=1,w_3=0$, so
$$
H_{4,2}=
\begin{pmatrix}
1&-1&\tfrac12&0\\
-1&1&-1&\tfrac12\\
\tfrac12&-1&1&-1\\
0&\tfrac12&-1&1
\end{pmatrix},
$$
whose characteristic polynomial factors as displayed; its four roots are the numbers given, two positive and two negative. $\square$

---

## 4. Remarks, scope and limitations

1. **What is new.** The archived finite-cycle papers compute the complex Fourier symbol $a_\alpha(\theta_k)$ and the spectrum of $A_{N,\alpha}$, and the spectrum/Jordan structure of the nonnormal path matrix $T_{N,\alpha}$. The present report studies the *Hermitian forms* $h^{\mathrm{cyc}}_{N,\alpha}(u,v)=\langle u,H^{\mathrm{cyc}}_{N,\alpha}v\rangle$ and $h_{N,\alpha}(u,v)=\langle u,H_{N,\alpha}v\rangle$ (whose diagonal quadratic forms are $\operatorname{Re}\langle u,A_{N,\alpha}u\rangle$ and $\operatorname{Re}\langle u,T_{N,\alpha}u\rangle$): Theorems A and B give the exact periodic Pontryagin index, the exact finite-size threshold and nullity, the sharp $0<\alpha\le1$ positivity range for the path, the asymptotic eigenvalue distribution and Pontryagin index for the path, and the explicit cycle-versus-path counterexample at $N=4,\alpha=2$. The proof of Theorem B is self-contained via Lemma 3.

2. **Scope.** Only finite-dimensional periodic and zero-extension matrices are treated. The parameter range is $0<\alpha\le2$; for $\alpha>2$ the periodic count can still be read from the general sign rule $\cos(\alpha(\pi k/N-\pi/2))<0$, but the closed formula (A.2) is specific to $1<\alpha\le2$ (where $\cos$ changes sign exactly twice on the circle). The path is not claimed to have a closed finite-$N$ inertia formula; its exact nullity can be nonzero at isolated parameter values and its negative index is only determined asymptotically in (B.4). No continuum limit, no physical ghost interpretation, and no literature-priority claim are made.

3. **Verification.** `verify.py` checks the exact rational coefficient recurrence, the periodic inertia formulas by exact rational sign comparisons for many rational $\alpha$ and $N\le200$, exact rational symmetric-matrix inertia of small path matrices, the explicit $N=4,\alpha=2$ characteristic polynomial, the trace-moment identity of Lemma 3, the positivity identity (B.1), and the convergence in (B.4) numerically. Output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 5. Relation to archived work

The definitions of $w_k^{(\alpha)}$, $A_{N,\alpha}$, $T_{N,\alpha}$ and the Fourier symbol of $A_{N,\alpha}$ are archived in `results/fractional_quantum_mechanics_findings.tex` (swarm `smy530777`, report m1: Section on the periodic one-sided Grünwald--Letnikov difference, Theorem 3.1, and Section on the finite-path zero-extension GL operator, Theorem 4.1). The Toeplitz/finite-section framework and the general Toeplitz spectral background are in `results/fractional_operator_spectral_theory_findings.tex` (Part V, finite Toeplitz sections). The archived reports do not compute the Hermitian-part inertia, the Pontryagin index formulas (A.2), the positivity theorem (B.1), or the distribution limit (B.4); those are the subject of this report. The classical tools used (binomial/Gamma asymptotics, Weierstrass approximation, Sylvester inertia, Toeplitz matrices) are standard and are listed in `sources.md`.
