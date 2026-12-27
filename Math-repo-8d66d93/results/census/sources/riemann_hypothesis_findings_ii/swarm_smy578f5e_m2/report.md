# Fractional generator powers of the completed xi-function: sharp real-zero preservation and endpoint asymptotics

## Abstract

Let $A=-\partial_z^2$ and let $H_0(z)=\frac18\xi(\frac12+\frac{iz}{2})=\int_0^\infty\Phi(u)\cos(zu)\,du$ be the completed xi-function in the theta--Fourier normalization of Part VII of the project's Riemann-hypothesis volume. For every real $s>0$ we consider the fractional generator power
$$A^sH_0(z)=\int_0^\infty u^{2s}\Phi(u)\cos(zu)\,du .$$
This report settles the real-zero preservation question for these fractional powers, which is the sharp structural part of Open Point 3 of archived Part VII.

The main new results are:

1. **Generalized Balakrishnan representation.** For every non-integer $s>0$, with $N=\lfloor s\rfloor$,
   $$A^sH_0(z)=\frac{1}{\Gamma(-s)}\int_0^\infty\left(H_{-t}(z)-\sum_{k=0}^{N}\frac{(-t)^k}{k!}A^kH_0(z)\right)t^{-1-s}\,dt,$$
   absolutely and locally uniformly in $z\in\mathbb C$. For $N=0$ this is the archived formula for $0<s<1$; for $s\ge1$ the unsubtracted archived integral diverges at $z=0$.
2. **Exact real-axis endpoint asymptotic.** For every non-integer $s>0$,
   $$A^sH_0(x)=-\Phi(0)\,\Gamma(2s+1)\,\sin(\pi s)\,|x|^{-(2s+1)}+O_s\!\left(|x|^{-(2s+2)}\right),\qquad |x|\to\infty .$$
   Here $\Phi(0)=\sum_{n\ge1}(2\pi^2n^4-3\pi n^2)e^{-\pi n^2}>0$, so the leading coefficient is non-zero exactly when $s\notin\mathbb Z$.
3. **Sharp zero dichotomy.** For every non-integer $s>0$, the function $A^sH_0$ has only finitely many real zeros and **infinitely many non-real zeros**; hence $A^sH_0\notin\mathcal{LP}$. This is unconditional (no RH is used or needed). Under RH, for every integer $m\ge0$, $A^mH_0=(-1)^mH_0^{(2m)}$ has only real zeros (classical Laguerre derivative theorem). Consequently, unconditionally the set of orders $s>0$ for which $A^sH_0$ has only real zeros is contained in $\mathbb N$, and under RH it equals $\mathbb N$ (or $\mathbb N_0$ if $s=0$ is included).

No proof of RH is claimed. RH appears only as an explicitly labelled hypothesis in the integer-order statement and as the zero-set equivalence "all zeros of $H_0$ are real". The report also records the classical, archived and new ingredients separately and states what is not claimed.

---

## 1. Setting, archived input, and the question addressed

### 1.1 Classical and archived facts used

The following facts are classical or were proved in archived Part VII of `results/riemann_hypothesis_findings.tex` (member `m5` of swarm `smy3fiw8o`); they are not re-proved here except for short clarifications.

Define
$$\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),$$
and, for $u\ge0$,
$$\Phi(u)=\sum_{n=1}^{\infty}\bigl(2\pi^2n^4e^{9u}-3\pi n^2e^{5u}\bigr)\exp\!\bigl(-\pi n^2e^{4u}\bigr). \tag{1.1}$$
Let
$$H_0(z)=\int_0^\infty\Phi(u)\cos(zu)\,du,\qquad
H_t(z)=\int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du\quad(t\in\mathbb R). \tag{1.2}$$
Archived Part VII, Proposition 1.1, establishes:

- $H_0(z)=\frac18\xi\!\left(\frac12+\frac{iz}{2}\right)$ for all $z\in\mathbb C$;
- $\Phi(u)>0$ for every $u\ge0$; in particular $\Phi$ is real and smooth on $[0,\infty)$ (its series is analytic in a right half-strip; see Lemma 3.1 below);
- $H_0$ is even, real on the real axis, and entire of order at most $1$;
- $H_t=e^{tA}H_0$ with $A=-\partial_z^2$, $\partial_tH_t=AH_t$, and $\partial_tH_t=-H_t''$;
- the Riemann hypothesis is equivalent to the assertion that every zero of $H_0$ is real.

Archived Part VII, Theorem 2.2, gives for $0<s<1$ and every $z\in\mathbb C$
$$H_{-t}=S_1(t)H_0=e^{-tA}H_0,\qquad
A^sH_0(z)=\frac{1}{\Gamma(-s)}\int_0^\infty\bigl(H_{-t}(z)-H_0(z)\bigr)t^{-1-s}\,dt
=\int_0^\infty u^{2s}\Phi(u)\cos(zu)\,du. \tag{1.3}$$
It also proves that replacing $H_{-t}$ by the positive de Bruijn flow $H_t$ makes the integral diverge at $z=0$ for every $s>0$. Because $\Phi$ decays double-exponentially, the right-hand integral in (1.3) converges absolutely and locally uniformly in $z$ for **every** $s>0$; this is the definition of $A^sH_0$ used below.

We also use only standard classical results: the Hadamard factorization theorem for entire functions of finite order, the Laguerre--Pólya class description of real entire functions with only real zeros, Laguerre's derivative theorem, and the elementary Laplace/Watson asymptotic lemma proved in Section 3.

### 1.2 The question

Open Point 3 of archived Part VII asks, in part, about the zero distribution of $A^sH_0$: the Balakrishnan representation realizes $A^sH_0$ through the forward smoothing flow $H_{-t}$, and it was left unresolved what its zero set looks like beyond the exact identity. A natural sharp question is:

> For which real orders $s>0$ does the fractional generator power $A^s$, acting on the actual completed xi-function $H_0$, preserve real-zeroedness (equivalently, map $H_0$ into the Laguerre--Pólya class)?

The theorem below gives a complete answer: non-integer orders never preserve real-zeroedness (unconditionally), while under RH all integer orders do.

---

## 2. Main statements

### 2.1 Generalized Balakrishnan representation

**Theorem 2.1 (generalized Balakrishnan representation and exact $N=0$ domain).**
Let $s>0$ be non-integer and put $N=\lfloor s\rfloor$, so that $N<s<N+1$. For every $z\in\mathbb C$,
$$A^sH_0(z)=\frac{1}{\Gamma(-s)}\int_0^\infty\left(H_{-t}(z)-\sum_{k=0}^{N}\frac{(-t)^k}{k!}\,A^kH_0(z)\right)t^{-1-s}\,dt. \tag{2.1}$$
The integral converges absolutely for each $z$ and uniformly on compact subsets of $\mathbb C$. For $N=0$ (i.e. $0<s<1$) it is exactly (1.3). Moreover, for every $s\ge1$ the unsubtracted integral
$$\int_0^\infty\bigl(H_{-t}(0)-H_0(0)\bigr)t^{-1-s}\,dt$$
diverges to $-\infty$.

Here $A^kH_0(z)=(-1)^kH_0^{(2k)}(z)=\int_0^\infty u^{2k}\Phi(u)\cos(zu)\,du$ for integers $k\ge0$.

### 2.2 Endpoint asymptotic and zero dichotomy

**Theorem 2.2 (endpoint asymptotic and infinitely many non-real zeros).**
Let $s>0$ be real.

(a) If $s\notin\mathbb Z$, then uniformly for $|x|\to\infty$ along the real axis,
$$A^sH_0(x)=-\Phi(0)\,\Gamma(2s+1)\,\sin(\pi s)\,|x|^{-(2s+1)}+O_s\!\left(|x|^{-(2s+2)}\right), \tag{2.2}$$
where
$$\Phi(0)=\sum_{n=1}^{\infty}\bigl(2\pi^2n^4-3\pi n^2\bigr)e^{-\pi n^2}>0. \tag{2.3}$$
In particular the leading coefficient $C_s:=-\Phi(0)\Gamma(2s+1)\sin(\pi s)$ is non-zero.

(b) If $s\notin\mathbb Z$, then $A^sH_0$ has only finitely many real zeros and infinitely many non-real zeros. In particular $A^sH_0$ does not belong to the Laguerre--Pólya class $\mathcal{LP}$, and this conclusion is unconditional: it does not assume RH.

(c) Assume RH. Then for every integer $m\ge0$, the function $A^mH_0=(-1)^mH_0^{(2m)}$ has only real zeros and belongs to $\mathcal{LP}$. (For $m=0$, this is the RH zero-set reformulation itself.)

**Corollary 2.3 (sharp real-zero preservation set).**
Unconditionally, the set
$$\mathcal S:=\{s>0:\ A^sH_0\ \text{has only real zeros}\}$$
is contained in the positive integers $\mathbb N=\{1,2,\dots\}$. Under the explicit hypothesis RH, $\mathcal S=\mathbb N$. If the order $s=0$ is adjoined, $\mathcal S_0:=\{s\ge0:\ A^sH_0\text{ has only real zeros}\}$ satisfies $\mathcal S_0\subseteq\mathbb N_0$ unconditionally and $\mathcal S_0=\mathbb N_0$ under RH.

The integral defining $A^sH_0$ is absolutely convergent for every $s>0$; for negative $x$, use the evenness $A^sH_0(-z)=A^sH_0(z)$.

---

## 3. Proofs

### 3.1 Elementary properties of $\Phi$ and $A^sH_0$

We record three facts about $\Phi$ used below.

**(i) Analyticity in a right half-strip.** Write $u=x+iy$. Then
$$\operatorname{Re}(e^{4u})=e^{4x}\cos(4y).$$
For $|y|\le v_0<\pi/8$ one has $\cos(4y)\ge\cos(4v_0)>0$. Hence for $x\ge0$,
$$\bigl|e^{-\pi n^2e^{4u}}\bigr|\le e^{-\pi n^2e^{4x}\cos(4v_0)}.$$
The series (1.1), together with all its termwise derivatives, converges uniformly on every compact subset of the half-strip
$$S_{v_0}:=\{u:\operatorname{Re}u\ge0,\ |\operatorname{Im}u|\le v_0\}. \tag{3.1}$$
Thus $\Phi$ is holomorphic on $S_{v_0}$, and $\Phi(0)>0$ because every term of (2.3) is positive: $2\pi^2n^4-3\pi n^2=\pi n^2(2\pi n^2-3)>0$.

**(ii) Super-exponential decay in the right direction.** From the positivity of the summands for real $u\ge0$,
$$0<\Phi(u)\le C_0e^{9u}e^{-\pi e^{4u}}\qquad(u\ge0), \tag{3.2}$$
for an explicit constant $C_0$ (one may take $C_0=2\pi^2\sum_{n\ge1}n^4e^{-\pi n^2}$). More generally, on $S_{v_0}$,
$$|\Phi(u)|\le C_{v_0}e^{9\operatorname{Re}u}\exp\!\bigl(-\pi\cos(4v_0)e^{4\operatorname{Re}u}\bigr). \tag{3.2'}$$
**(iii) Entireness and order.** Define, for $s>0$ and $z\in\mathbb C$,
$$g_s(z):=A^sH_0(z)=\int_0^\infty u^{2s}\Phi(u)\cos(zu)\,du. \tag{3.3}$$
Since $|\cos(zu)|\le e^{|{\rm Im}\,z|u}$ and $\Phi$ decays by (3.2), the integral converges absolutely and uniformly on compact $z$-sets, so $g_s$ is entire. It is even and real on the real axis, and $g_s(0)=\int_0^\infty u^{2s}\Phi(u)\,du>0$.

We also need the growth bound $\log M_{g_s}(R)=O_s(R\log(2+R))$. Indeed, writing $y=|{\rm Im}\,z|$,
$$|g_s(z)|\le \int_0^\infty u^{2s}e^{yu}\Phi(u)\,du
\le C_0\int_0^\infty u^{2s}\exp\bigl((y+9)u-\pi e^{4u}\bigr)\,du. \tag{3.4}$$
For $u\in[0,1]$, the integrand is at most $e^{y+9}$ (the factor $u^{2s}$ is integrable). For $u\ge1$, use $\log u\le u$ and put $A=y+9+2s$. Then
$$(y+9)u+2s\log u-\pi e^{4u}\le Au-\pi e^{4u}\le \max_{u\ge0}\bigl(Au-\pi e^{4u}\bigr)
=\begin{cases}0,&A\le4\pi,\\[1mm] \frac{A}{4}\log\frac{A}{4\pi}-\frac{A}{4},&A>4\pi.\end{cases}$$
Splitting the $u$-integral into a unit interval around the maximum and the tail where the derivative is bounded away from $0$ gives
$$\int_0^\infty e^{(y+9)u+2s\log u-\pi e^{4u}}\,du\le C_s\exp\bigl(C_s'(1+y)\log(2+y)\bigr)\cdot (1+y)^{2s+1}, \tag{3.5}$$
hence $\log M_{g_s}(R)\le C_s''(1+R)\log(2+R)$ for all $R\ge1$. Thus $g_s$ has entire order at most $1$.

### 3.2 Proof of Theorem 2.1 (generalized Balakrishnan representation)

We use the scalar identity, valid for $\lambda\ge0$, $N\in\mathbb N_0$ and $N<s<N+1$:
$$\int_0^\infty\left(e^{-t\lambda}-\sum_{k=0}^{N}\frac{(-t\lambda)^k}{k!}\right)t^{-1-s}\,dt=\Gamma(-s)\lambda^s. \tag{3.6}$$
This is the standard analytic continuation of the Gamma integral: for $\operatorname{Re}z>0$, $\int_0^\infty e^{-t\lambda}t^{z-1}dt=\Gamma(z)\lambda^{-z}$; subtracting the Taylor polynomial up to order $N$ performs analytic continuation to $-N-1<\operatorname{Re}z< -N$ with $z=-s$, since the remainder at $t\to0$ is $O((t\lambda)^{N+1})$ and is integrable against $t^{-1-s}$ precisely when $s<N+1$. (The case $N=0$ is the archived scalar identity.)

Apply (3.6) with $\lambda=u^2$ inside the Fourier representation. For $t>0$,
$$H_{-t}(z)=\int_0^\infty e^{-tu^2}\Phi(u)\cos(zu)\,du,\qquad
\sum_{k=0}^{N}\frac{(-t)^k}{k!}A^kH_0(z)
=\int_0^\infty\left(\sum_{k=0}^{N}\frac{(-tu^2)^k}{k!}\right)\Phi(u)\cos(zu)\,du.$$
We justify Fubini. Fix $z=x+iy$ and write $r_N(w)=e^{-w}-\sum_{k=0}^{N}(-w)^k/k!$ for $w\ge0$. One has the elementary bounds
$$|r_N(w)|\le C_N\begin{cases}w^{N+1},&0\le w\le1,\\1+w^N,&w\ge1.\end{cases} \tag{3.7}$$
We must check that
$$\int_0^\infty\!\!\int_0^\infty |r_N(tu^2)|\,\Phi(u)\,|\cos(zu)|\,t^{-1-s}\,du\,dt<\infty.$$
Because $\Phi$ is positive and decays faster than any exponential (by (3.2)) and $|\cos(zu)|\le e^{|y|u}$, all moments $\int_0^\infty u^m\Phi(u)e^{|y|u}du$ are finite. Split according to $tu^2\le1$ and $tu^2\ge1$ and $t\le1$ or $t\ge1$. On $tu^2\le1$, (3.7) gives $t^{N+1}u^{2N+2}$; integrating in $t$ up to $\min(1,u^{-2})$ produces a power $u^\alpha$ (more precisely $u^{2N+2}$ if $u\le1$ and $u^{2s}$ if $u\ge1$) which is integrable against $\Phi e^{|y|u}$. On $tu^2\ge1$ with $t\le1$ one has $u\ge1$; substituting $w=tu^2$ and integrating in $t$ from $1/u^2$ to $1$ yields at worst $u^{2N}\cdot(1+u^{2(s-N)})$, again integrable after multiplication by $\Phi e^{|y|u}$. For $t\ge1$ the bound $(3.7)$ and $s>N$ make the $t$-integral convergent at infinity. Hence Fubini is valid, and
$$\int_0^\infty\bigl(H_{-t}(z)-\!\sum_{k=0}^{N}\frac{(-t)^k}{k!}A^kH_0(z)\bigr)t^{-1-s}dt
=\int_0^\infty\Phi(u)\cos(zu)\Bigl[\int_0^\infty r_N(tu^2)t^{-1-s}dt\Bigr]du.$$
By (3.6) the inner bracket equals $\Gamma(-s)u^{2s}$. Since $s\notin\mathbb Z$, $\Gamma(-s)\ne0$ (it has poles only at non-positive integers), and (2.1) follows after dividing by $\Gamma(-s)$. Absolute convergence proves local uniform convergence by dominated convergence.

For the divergence claim: at $z=0$,
$$H_{-t}(0)-H_0(0)=\int_0^\infty\bigl(e^{-tu^2}-1\bigr)\Phi(u)\,du=-t\int_0^\infty u^2\Phi(u)\,du+O(t^2),$$
where the coefficient $\int_0^\infty u^2\Phi(u)\,du>0$ is finite by (3.2). Thus the integrand behaves as $-c\,t^{-s}$ with $c>0$ as $t\downarrow0$, whose integral over $(0,1)$ diverges to $-\infty$ for every $s\ge1$. This proves Theorem 2.1.

### 3.3 A complex-ray Watson lemma

The following elementary lemma makes the real-axis asymptotic rigorous; it uses only contour deformation in a half-strip and the Laplace method, and is proved here to keep the report self-contained.

**Lemma 3.1 (complex-ray Watson lemma).** Let $\alpha>0$ and $0<v_0<\pi/8$. Suppose $F$ is holomorphic in the half-strip $S_{v_0}$ of (3.1), continuous and bounded on its boundary near $0$, with $F(0)=c$, and satisfies
$$|F(u)|\le C\exp\bigl(9\operatorname{Re}u-\pi c_0 e^{4\operatorname{Re}u}\bigr),\qquad u\in S_{v_0},\ c_0>0,$$
and $F(u)=c+O(u)$ as $u\to0$ in $S_{v_0}$. Then, for real $x\to+\infty$,
$$\int_0^\infty u^\alpha F(u)e^{ixu}\,du
=e^{i(\alpha+1)\pi/2}\,c\,\Gamma(\alpha+1)\,x^{-(\alpha+1)}+O\!\left(x^{-(\alpha+2)}\right). \tag{3.8}$$

*Proof.* Fix $\theta\in(0,\pi/2)$ and put $R_0=v_0/\sin\theta$. Consider the contour obtained from the positive real axis by deforming the segment $[0,\infty)$ to the path going from $0$ to $u_0=R_0e^{i\theta}$ along the ray $\arg u=\theta$, and then horizontally from $u_0$ to $+\infty+iv_0$. Because $u^\alpha$ is holomorphic in the sector $0<\arg u<\pi$ with the principal branch and $F e^{ixu}$ is holomorphic in $S_{v_0}$, Cauchy's theorem applies to the region bounded by the real segment, the ray, the horizontal segment, and a vertical closing segment at real part $R\to\infty$. The small arc around the branch point $0$ contributes $O(\varepsilon^{\alpha+1})\to0$ since $F$ is bounded near $0$; the vertical segment contributes $O(e^{-c'R^2})$ because $F$ decays super-exponentially in $\operatorname{Re}u$ while $|e^{ixu}|\le1$ for $\operatorname{Im}u\ge0$. Therefore
$$\int_0^\infty u^\alpha F(u)e^{ixu}\,du=J_{\rm ray}(x)+J_{\rm hor}(x),$$
where
$$J_{\rm hor}(x)=\int_{R_0e^{i\theta}}^{+\infty+iv_0}u^\alpha F(u)e^{ixu}\,du
=O\!\left(e^{-xv_0}\right), \tag{3.9}$$
since $|e^{ix(\sigma+iv_0)}|=e^{-xv_0}$ and the remaining factor is integrable in $\sigma=\operatorname{Re}u$.

For the ray,
$$J_{\rm ray}(x)=\int_0^{R_0}u^\alpha F(u)e^{ixu}\,du
=e^{i(\alpha+1)\theta}\int_0^{R_0}r^\alpha F(re^{i\theta})e^{-\lambda r}\,dr, \tag{3.10}$$
with
$$\lambda:=-ixe^{i\theta}=xe^{i(\theta-\pi/2)},\qquad \operatorname{Re}\lambda=x\sin\theta>0,\quad |\lambda|=x.$$
Write $F(re^{i\theta})=c+O(r)$ uniformly for $0\le r\le R_0$. Then
$$\int_0^{R_0}r^\alpha F(re^{i\theta})e^{-\lambda r}\,dr
=c\int_0^{R_0}r^\alpha e^{-\lambda r}\,dr
+O\!\left(\int_0^{R_0}r^{\alpha+1}e^{-x\sin\theta\,r}\,dr\right).$$
The error is $O(x^{-(\alpha+2)})$. Extending the main integral to $+\infty$ introduces an exponentially small error, and for $\operatorname{Re}\lambda>0$ the standard Gamma integral gives
$$\int_0^\infty r^\alpha e^{-\lambda r}\,dr=\Gamma(\alpha+1)\lambda^{-(\alpha+1)}
=\Gamma(\alpha+1)x^{-(\alpha+1)}e^{-i(\alpha+1)(\theta-\pi/2)}.$$
Combining this with the factor $e^{i(\alpha+1)\theta}$ in (3.10) yields
$$J_{\rm ray}(x)=c\,\Gamma(\alpha+1)\,e^{i(\alpha+1)\pi/2}x^{-(\alpha+1)}+O\!\left(x^{-(\alpha+2)}\right). \tag{3.11}$$
The horizontal term (3.9) is smaller than any power of $x$ and may be absorbed into the error. This proves (3.8). $\square$

### 3.4 Proof of Theorem 2.2(a): exact endpoint asymptotic

Apply Lemma 3.1 with $\alpha=2s$ and $F=\Phi$, using facts (i)--(ii) of Section 3.1 (choose, for instance, $v_0=\pi/16$). Because the integrand is real for real $u$ and $\Phi$ is real on $[0,\infty)$,
$$A^sH_0(x)=\operatorname{Re}\int_0^\infty u^{2s}\Phi(u)e^{ixu}\,du.$$
Lemma 3.1 gives
$$\int_0^\infty u^{2s}\Phi(u)e^{ixu}\,du
=\Phi(0)\Gamma(2s+1)e^{i(2s+1)\pi/2}x^{-(2s+1)}+O\!\left(x^{-(2s+2)}\right).$$
Since
$$\operatorname{Re}\bigl(e^{i(2s+1)\pi/2}\bigr)=\cos\!\left(\pi s+\frac{\pi}{2}\right)=-\sin(\pi s),$$
we obtain
$$A^sH_0(x)=-\Phi(0)\Gamma(2s+1)\sin(\pi s)\,x^{-(2s+1)}+O\!\left(x^{-(2s+2)}\right).$$
As $A^sH_0$ is even, the same formula holds with $x$ replaced by $|x|$, giving (2.2). If $s\notin\mathbb Z$, then $\sin(\pi s)\ne0$ and $\Phi(0)>0$, $\Gamma(2s+1)>0$, so $C_s\ne0$. This proves (a).

*Explicit error control.* The proof of Lemma 3.1 makes the implied constant explicit. Fix $v_0\in(0,\pi/8)$ and $\theta\in(0,\pi/2)$, put $R_0=v_0/\sin\theta$, and set
$$M_1:=\sup_{0<r\le R_0}\frac{|\Phi(re^{i\theta})-\Phi(0)|}{r}<\infty,\qquad
M_2:=\int_{R_0\cos\theta}^{\infty}|(\sigma+iv_0)^{2s}\Phi(\sigma+iv_0)|\,d\sigma<\infty .$$
Then the contour proof gives, for $x\ge1$,
$$\left|A^sH_0(x)-C_s|x|^{-(2s+1)}\right|\le \Bigl(M_1\Gamma(2s+2)(\sin\theta)^{-(2s+2)}+M_2+C_s'\Bigr)x^{-(2s+2)},$$
where $C_s'$ bounds the exponentially small tail of the Gamma integral (for instance $C_s'=M_3\max(1,R_0^{2s})$, with $M_3$ depending only on the decay of $\Phi$). Thus all constants in (2.2) are explicit functions of $s$ and of $\Phi$ on the half-strip $S_{v_0}$.

### 3.5 Proof of Theorem 2.2(b): finitely many real zeros and infinitely many non-real zeros

Let $s\notin\mathbb Z$ and write $g=A^sH_0$. It is even real entire of order at most $1$ (Section 3.1).

First, (2.2) with $C_s\ne0$ implies that for some $R>0$,
$$\bigl|g(x)\bigr|\ge\frac{|C_s|}{2}|x|^{-(2s+1)}>0,\qquad |x|\ge R. \tag{3.12}$$
Hence every real zero of $g$ lies in $(-R,R)$. Since $g$ is real analytic on $\mathbb R$ and not identically zero (indeed $g(0)>0$), it cannot have infinitely many zeros in a bounded interval. Therefore $g$ has only finitely many real zeros.

Next, we show that $g$ cannot have finitely many zeros in all of $\mathbb C$. Suppose to the contrary that $g$ has only finitely many zeros. Since $g$ is entire of order at most $1$ and has finitely many zeros, the Hadamard factorization theorem yields
$$g(z)=e^{az+b}P(z), \tag{3.13}$$
where $a,b\in\mathbb C$ and $P$ is a non-zero polynomial (of degree equal to the number of zeros counted with multiplicity). Consequently, for $y\in\mathbb R$,
$$\bigl|g(iy)\bigr|\le C' e^{K|y|}(1+|y|)^m \tag{3.14}$$
for some finite constants $C',K,m>0$ (take $K=|\operatorname{Im}a|$, $m=\deg P$).

On the other hand, because $g(iy)=\int_0^\infty u^{2s}\Phi(u)\cosh(yu)\,du$ and $\Phi>0$ on $[0,\infty)$, for every fixed $M>0$ we have, for $y>0$,
$$g(iy)\ge\int_M^{M+1}u^{2s}\Phi(u)\cosh(yu)\,du
\ge\frac12 e^{My}\int_M^{M+1}u^{2s}\Phi(u)\,du=:c_M e^{My}, \tag{3.15}$$
with $c_M>0$. Choosing $M>K$ contradicts (3.14). Hence $g$ has infinitely many zeros in $\mathbb C$. Since it has only finitely many real zeros, infinitely many of its zeros are non-real. In particular $g\notin\mathcal{LP}$ (every function in the Laguerre--Pólya class has only real zeros). This proves (b).

### 3.6 Proof of Theorem 2.2(c): integer orders under RH

Assume RH. By archived Proposition 1.1(iii), all zeros of $H_0$ are real. Since $H_0$ is an even entire function of order at most $1$, Hadamard factorization gives
$$H_0(z)=H_0(0)\prod_{n\ge1}\left(1-\frac{z^2}{t_n^2}\right) \tag{3.16}$$
with $0<t_1\le t_2\le\dots$ real (the product over the paired zeros $\pm t_n$; evenness eliminates the exponential linear factor). Each partial product is a real-rooted polynomial, so $H_0\in\mathcal{LP}$. By the classical Laguerre derivative theorem (equivalently the Hermite--Poulain theorem with the polynomial symbol $z^{2m}\in\mathcal{LP}$), every derivative $H_0^{(2m)}$ has only real zeros. Since
$$A^mH_0=(-\partial_z^2)^mH_0=(-1)^mH_0^{(2m)},$$
the same holds for $A^mH_0$ for every integer $m\ge0$. For $m=0$ this is simply the RH zero-set statement for $H_0$ itself. This proves (c).

Corollary 2.3 follows immediately from (b) and (c): non-integer $s>0$ never lie in $\mathcal S$ unconditionally, while under RH every positive integer does.

---

## 4. Relation to archived and accepted material; what is new

**Classical tools.** The theta--Fourier representation of $\xi$; the Laguerre--Pólya class and Laguerre's derivative theorem; Hadamard's factorization theorem of finite order; the Gamma analytic continuation identity (3.6); the elementary Laplace/Watson lemma of Section 3.3.

**Archived input (not re-proved).** Part VII of `results/riemann_hypothesis_findings.tex` / `.ultramath/smy3fiw8o/m5/report.md`: Proposition 1.1 (representation of $H_0$, positivity of $\Phi$, order at most $1$, RH equivalence), Theorem 2.2 (Balakrishnan formula for $0<s<1$ and divergence of the positive de Bruijn direction). The accepted follow-up `smy55x32g/m3` treats fractional **heat** semigroups $S_s(t)=e^{-tA^s}$ acting on the Gaussian model $e^{-az^2}$; it does not treat $A^sH_0$ or the xi-function zeros and is not duplicated here.

**New content of this report.**
1. The generalized Balakrishnan representation (2.1) for all non-integer $s>0$ with the exact number $N=\lfloor s\rfloor$ of Taylor subtractions, together with the proof that the unsubtracted integral diverges at $z=0$ for every $s\ge1$ (Theorem 2.1).
2. The exact endpoint asymptotic (2.2) of $A^sH_0$ along the real axis, with explicit constant $-\Phi(0)\Gamma(2s+1)\sin(\pi s)$ and explicit error order (Theorem 2.2(a)).
3. The unconditional theorem that $A^sH_0$ has finitely many real zeros and infinitely many non-real zeros for every non-integer $s>0$ (Theorem 2.2(b)).
4. The sharp real-zero preservation classification: under RH the valid orders are exactly the integers $m\ge0$; unconditionally they are contained in the positive integers (Theorem 2.2(c), Corollary 2.3).
5. Deterministic numerical corroboration of the asymptotic constant, the generalized Balakrishnan identity, and an explicit non-real zero of $A^{1/2}H_0$.

**What is not claimed.**
- This report does **not** prove RH, and it makes no assertion about the truth of RH. RH is used only as an explicitly labelled hypothesis in Theorem 2.2(c) and as the classical zero-set equivalence for $H_0$.
- It does **not** settle Open Point 1 of archived Part VII (whether, under RH, the Caputo flows $C_\beta(t,\cdot)$ of the actual $H_0$ have only real zeros for small $t>0$).
- It does **not** settle Open Point 4 (negative-time de Bruijn flow and the de Bruijn--Newman constant).
- It does **not** give a complete arithmetic interpretation of the zero set of $A^sH_0$ beyond the structural theorem above; in particular it does not claim that the zero set of $A^sH_0$ determines the zero set of $H_0$ by any simple operation, nor the converse.
- It makes no claim for negative or inverse orders $s<0$, and no literature-priority claim beyond the sources explicitly cited in `sources.md`.
- The numerical computations in `verify.py` corroborate the exact constants and identities; they are not substituted for any analytic proof.

---

## 5. Deterministic numerical verification

The script `verify.py` (output saved in `verify_output.txt`) uses `mpmath` at 45--50 decimal digits and checks, deterministically:

1. the theta--Fourier normalization $H_0(0)=\xi(1/2)/8=\int_0^\infty\Phi(u)\,du$ and positivity of $\Phi(0)$;
2. the scalar Gamma identity (3.6) for $N=0,1,2$ including stable series evaluation of the Taylor remainder;
3. the divergence coefficient $\int_0^\infty u^2\Phi(u)\,du=-\partial_tH_{-t}(0)|_{t=0}>0$;
4. the asymptotic formula (2.2) for $s=\frac14,\frac12,\frac34,\frac54,\frac32,\frac73$ at two real arguments, including the sign of the coefficient and the decrease of the relative error;
5. the non-real zero $z_{1/2}\approx 33.6090949668+12.8437240243\,i$ of $A^{1/2}H_0$, with evenness and reality symmetry; the real sign change near $x\approx12.1132$ for $s=\frac12$;
6. the integer identity $A H_0=-H_0''$ at a complex point using the independent zeta representation of $H_0$;
7. positivity and monotone growth of $\log A^sH_0(iy)/y$ along the imaginary axis over the tested range, consistent with the lower bound (3.15).

The script ends with the line `ALL CHECKS PASSED`.
