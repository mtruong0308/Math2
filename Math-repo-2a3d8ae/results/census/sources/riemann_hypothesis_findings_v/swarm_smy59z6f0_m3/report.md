# Fractional derivatives of $\zeta(s)$ with respect to $s$: exact Weyl–Marchaud representation, maximal analytic continuation, and integer-order rigidity

**Member:** `m3`, swarm `smy59z6f0`  
**Direction:** `d8` — fractional derivatives/integrals of the Riemann zeta function with respect to the complex variable $s$.

**Status.** Self-contained, unconditional theorem package. The Riemann Hypothesis is neither assumed nor proved anywhere below. No statement is made about the zeros of $\zeta$, off or on the critical line. All results are about the function $F_\alpha(s)=\sum_{n=2}^\infty(\log n)^\alpha n^{-s}$ (the Weyl–Marchaud fractional derivative of $\zeta$ in the $s$-variable) and its analytic continuation.

**Archived edge settled.** Part III of the project volume (`results/riemann_hypothesis_findings.tex`, originally `.ultramath/smy3fiw8o/m2/report.md`) defines
$$
V_\beta(\sigma):=\sum_{n=2}^{\infty}(\log n)^\beta n^{-2\sigma},
$$
proves its finiteness for every fixed $\beta\ge0$ exactly on $\sigma>\frac12$ (Theorem 3.2 and Corollary 3.3), and gives the exact Marchaud identity (3.8). It explicitly records in **Remark 3.6** that this identity *“holds only in the half-plane $2\sigma>1$ because the Dirichlet series for $\zeta-1$ converges there”*, and its **Open Point 4** stresses that every Marchaud operator must be supplied with its stated domain. The behaviour at $\sigma=\frac12$ and the analytic continuation beyond $2\sigma>1$ were left unanalysed. This report settles that explicitly recorded domain/continuation edge (and no other archived open point is claimed): it identifies the maximal analytic continuation of $F_\alpha(s)=V_\alpha(s/2)$, the exact branch point at $s=1$ (equivalently $\sigma=\frac12$), the exact jump and monodromy, and the exact integer-order threshold at which the continuation becomes single-valued and meromorphic.

---

## 1. Definitions and main theorem

Let $\zeta$ be the Riemann zeta function (meromorphic on $\mathbb C$ with its unique simple pole at $s=1$, residue $1$). For real $\alpha\ge0$ and $\Re s>1$ put
$$
F_\alpha(s):=\sum_{n=2}^{\infty}(\log n)^\alpha\,n^{-s},
\qquad (\log n)^0:=1\ \text{for the term }n\ge2 .
\tag{1.1}
$$
For $\alpha=0$ this is $F_0(s)=\zeta(s)-1$. Put
$$
h(s):=\zeta(s)-\frac{1}{s-1},
\tag{1.2}
$$
which is entire.

For real $\alpha>0$ noninteger, with $m:=\lfloor\alpha\rfloor$, define the **Weyl–Marchaud fractional derivative from $+\infty$ along the positive real direction** by
$$
(D_{s,+}^{\alpha}\zeta)(s)
 :=\frac{1}{\Gamma(-\alpha)}
   \int_0^\infty
   \left[\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}\,u^k\right]
   u^{-1-\alpha}\,du ,
\tag{1.3}
$$
whenever the integral converges. For an integer $m\ge1$ set
$$
D_{s,+}^{m}\zeta(s):=(-1)^m\zeta^{(m)}(s),
\tag{1.4}
$$
so that in all cases the symbol on $e^{-\lambda s}=n^{-s}$ ($\lambda=\log n>0$) is $\lambda^\alpha$. This is the same normalization as archived Part III, Lemma 3.4 and Theorem 3.5.

### Theorem 1 (fractional derivative of $\zeta$ in the $s$-variable)

Let $\alpha\ge0$ be real. For $\alpha>0$ noninteger let $m=\lfloor\alpha\rfloor$.

1. **(Exact Dirichlet series.)** For every $\alpha\ge0$, the series (1.1) converges absolutely for $\Re s>1$; for real $s\le1$ it diverges (all terms are positive). For $\alpha>0$ and $\Re s>1$,
   $$
   F_\alpha(s)=(D_{s,+}^{\alpha}\zeta)(s).
   \tag{1.5}
   $$

2. **(Exact continuation on the slit plane.)** For noninteger $\alpha>0$, the integral (1.3) converges absolutely and defines a holomorphic function of $s$ on the slit plane
   $$
   \Omega:=\mathbb C\setminus(-\infty,1],
   $$
   and it equals $F_\alpha(s)$ there. For every integer $m\ge1$, $F_m(s)=(-1)^m\zeta^{(m)}(s)$ is meromorphic on $\mathbb C$ with a single pole at $s=1$ of order $m+1$; $F_0(s)=\zeta(s)-1$ has a simple pole at $s=1$. In particular $F_\alpha$ has no finite singularity other than $s=1$ (on the universal cover of $\mathbb C\setminus\{1\}$ when $\alpha\notin\mathbb Z_{\ge0}$).

3. **(Entire remainder and exact singular part.)** For every real $\alpha\ge0$ there is an entire function $E_\alpha$ such that on the principal branch ($s\in\Omega$)
   $$
   F_\alpha(s)=\Gamma(\alpha+1)\,(s-1)^{-\alpha-1}+E_\alpha(s).
   \tag{1.6}
   $$
   For noninteger $\alpha>0$ with $m=\lfloor\alpha\rfloor$,
   $$
   E_\alpha(s)=\frac{1}{\Gamma(-\alpha)}
   \int_0^\infty
   \left[h(s+u)-\sum_{k=0}^{m}\frac{h^{(k)}(s)}{k!}u^k\right]u^{-1-\alpha}\,du
   \qquad(s\in\mathbb C),
   \tag{1.7}
   $$
   the integral converging locally uniformly on $\mathbb C$. For an integer $m\ge1$ one may take $E_m(s)=(-1)^m h^{(m)}(s)$; for $m=0$, (1.6) holds with $E_0=h-1$ and $\Gamma(1)(s-1)^{-1}=(s-1)^{-1}$. For integer $m\ge1$, (1.6) is the principal-part decomposition
   $$
   (-1)^m\zeta^{(m)}(s)=\frac{m!}{(s-1)^{m+1}}+(-1)^m h^{(m)}(s).
   \tag{1.8}
   $$

4. **(Monodromy and integer-order rigidity.)** If $\alpha>0$ is noninteger, $F_\alpha$ is a multivalued analytic function on $\mathbb C\setminus\{1\}$: analytic continuation once counterclockwise around $s=1$ changes the branch by
   $$
   F_\alpha(s)\longmapsto
   F_\alpha(s)+\bigl(e^{-2\pi i\alpha}-1\bigr)\Gamma(\alpha+1)(s-1)^{-\alpha-1}.
   \tag{1.9}
   $$
   Hence $F_\alpha$ is single-valued on $\mathbb C$ if and only if $\alpha\in\mathbb Z_{\ge0}$; in that case $F_m=(-1)^m\zeta^{(m)}$ (or $F_0=\zeta-1$) is meromorphic on $\mathbb C$. Thus **integer order is the exact rigidity threshold**.

5. **(Exact jump across the cut.)** For real noninteger $\alpha>0$ and real $s<1$,
   $$
   F_\alpha(s+i0)-F_\alpha(s-i0)
   =2i\,\Gamma(\alpha+1)\sin(\pi\alpha)\,(1-s)^{-\alpha-1}.
   \tag{1.10}
   $$
   The jump vanishes if and only if $\alpha\in\mathbb Z$. For real $\alpha>0$, the boundary values also satisfy
   $$
   F_\alpha(s\pm i0)
   =E_\alpha(s)+\Gamma(\alpha+1)(1-s)^{-\alpha-1}e^{\mp i\pi(\alpha+1)}
   \qquad(s<1).
   \tag{1.11}
   $$

6. **(Zero statements for $F_\alpha$.)** For every real $\alpha>0$, $F_\alpha(s)>0$ for $s>1$, and $F_\alpha$ is completely monotone there:
   $$
   (-1)^j F_\alpha^{(j)}(s)
   =\sum_{n=2}^{\infty}(\log n)^{\alpha+j}n^{-s}>0
   \qquad(s>1,\ j=0,1,2,\ldots).
   \tag{1.12}
   $$
   If $\alpha>0$ is noninteger, then for every real $s<1$ the imaginary part of either boundary value (1.11) is
   $$
   \pm\Gamma(\alpha+1)\sin(\pi\alpha)(1-s)^{-\alpha-1}\neq0,
   $$
   so $F_\alpha$ has no zeros on the two edges of the cut $(-\infty,1)$. Moreover, for every real $\alpha\ge0$ there is $\rho=\rho(\alpha)>0$ such that $F_\alpha$ has no zeros on any branch in $0<|s-1|<\rho$.

7. **(Sharpness of the Taylor subtraction.)** Fix $s>1$, $m\ge0$, and real $\alpha>0$. The Taylor-subtracted integral
   $$
   \int_0^\infty\left[\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u^k\right]u^{-1-\alpha}\,du
   $$
   converges if and only if $m<\alpha<m+1$. At $\alpha=m+1$ it diverges logarithmically at $u=0$, and at $\alpha=m$ ($m\ge1$) it diverges logarithmically at $u=\infty$.

### Corollary 2 (the archived function $V_\alpha$)

Let $\alpha\ge0$ and let $V_\alpha(\sigma)=\sum_{n=2}^\infty(\log n)^\alpha n^{-2\sigma}$ for $\Re\sigma>\frac12$. Then $V_\alpha(\sigma)=F_\alpha(2\sigma)$ and:

- $V_\alpha$ extends holomorphically to $\mathbb C\setminus(-\infty,\frac12]$ with
  $$
  V_\alpha(\sigma)
  =\Gamma(\alpha+1)\,2^{-\alpha-1}\left(\sigma-\tfrac12\right)^{-\alpha-1}
   +E_\alpha(2\sigma)
  \qquad(\sigma\in\mathbb C\setminus(-\infty,\tfrac12]),
  \tag{1.13}
  $$
  where $E_\alpha$ is entire.
- If $\alpha\notin\mathbb Z_{\ge0}$ then $\sigma=\frac12$ is a branch point with nontrivial monodromy $e^{-2\pi i\alpha}$; across the cut,
  $$
  V_\alpha(\tau+i0)-V_\alpha(\tau-i0)
  =2i\,\Gamma(\alpha+1)\sin(\pi\alpha)\,2^{-\alpha-1}
    \left(\tfrac12-\tau\right)^{-\alpha-1}
  \qquad(\tau<\tfrac12).
  \tag{1.14}
  $$
- If $m\ge1$ is an integer, $V_m(\sigma)=(-1)^m\zeta^{(m)}(2\sigma)$ is meromorphic with a pole of order $m+1$ at $\sigma=\frac12$ and principal part $m!\,2^{-m-1}(\sigma-\frac12)^{-m-1}$; $V_0(\sigma)=\zeta(2\sigma)-1$ has residue $\frac12$ at $\sigma=\frac12$.

In particular, the archived abscissa $\sigma=\frac12$ (Corollary 3.3 of Part III) is sharp for the convergence of the defining series, but it is **not** a natural boundary: on the Riemann surface the only finite singularity of $V_\alpha$ is the single point $\sigma=\frac12$.

---

## 2. Proofs

### Lemma 2.1 (the Marchaud kernel identity)

Let $\alpha>0$ be noninteger, $m=\lfloor\alpha\rfloor$, and $\lambda>0$. Then
$$
\int_0^\infty
\left[e^{-\lambda u}-\sum_{k=0}^{m}\frac{(-\lambda u)^k}{k!}\right]
u^{-1-\alpha}\,du
=\Gamma(-\alpha)\,\lambda^\alpha ,
\tag{2.1}
$$
with the principal positive value $\lambda^\alpha$.

**Proof.** First let $0<\alpha<1$ (so $m=0$). Put $f_0(u)=e^{-\lambda u}-1$. Since $u^{-1-\alpha}\,du=-\frac1\alpha\,d(u^{-\alpha})$ and
$$
\lim_{u\to0^+}f_0(u)u^{-\alpha}=0\quad(\alpha<1),
\qquad
\lim_{u\to\infty}f_0(u)u^{-\alpha}=0\quad(\alpha>0),
$$
integration by parts gives
$$
\int_0^\infty f_0(u)u^{-1-\alpha}\,du
=\frac1\alpha\int_0^\infty u^{-\alpha}f_0'(u)\,du
=-\frac{\lambda}{\alpha}\int_0^\infty u^{-\alpha}e^{-\lambda u}\,du
=-\frac{\lambda}{\alpha}\lambda^{\alpha-1}\Gamma(1-\alpha)
=\Gamma(-\alpha)\lambda^\alpha .
$$
For $m\ge1$, set $f_m(u)=e^{-\lambda u}-\sum_{k=0}^{m}(-\lambda u)^k/k!$. Then $f_m'=-\lambda f_{m-1}$ and, because $\alpha\in(m,m+1)$,
$$
\lim_{u\to0^+}f_m(u)u^{-\alpha}=0,\qquad
\lim_{u\to\infty}f_m(u)u^{-\alpha}=0 .
$$
Another integration by parts yields
$$
I_m(\alpha):=\int_0^\infty f_m(u)u^{-1-\alpha}\,du
=-\frac{\lambda}{\alpha}\int_0^\infty f_{m-1}(u)u^{-\alpha}\,du
=-\frac{\lambda}{\alpha}I_{m-1}(\alpha-1).
$$
Induction from the case $m=0$ gives
$$
I_m(\alpha)=\Gamma(-\alpha)\lambda^\alpha ,
$$
because $\Gamma(1-\alpha)=-\alpha\Gamma(-\alpha)$. $\square$

### Lemma 2.2 (Dirichlet series and termwise fractional differentiation)

Fix $\alpha>0$.

1. The series $F_\alpha(s)=\sum_{n=2}^\infty(\log n)^\alpha n^{-s}$ converges absolutely for $\Re s>1$; the abscissa of absolute convergence is $1$.
2. For $\Re s>1$,
   $$
   \zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u^k
   =\sum_{n=2}^{\infty}n^{-s}
     \left[e^{-u\log n}-\sum_{k=0}^{m}\frac{(-u\log n)^k}{k!}\right]
   \qquad(u\ge0),
   \tag{2.2}
   $$
   the series converging absolutely and locally uniformly for $u\ge0$, and termwise integration gives
   $$
   \frac{1}{\Gamma(-\alpha)}
   \int_0^\infty
   \left[\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u^k\right]u^{-1-\alpha}\,du
   =F_\alpha(s).
   \tag{2.3}
   $$

**Proof.** (1) For $\sigma=\Re s>1$, $\sum_{n=2}^\infty(\log n)^\alpha n^{-\sigma}<\infty$ by comparison with $\int_2^\infty(\log x)^\alpha x^{-\sigma}\,dx$. For $0<\sigma\le1$, the integral test gives divergence (at $\sigma=1$, $\int (\log x)^\alpha x^{-1}dx=\infty$; for $0<\sigma<1$, $\int x^{-\sigma}(\log x)^\alpha dx=\infty$); for $\sigma\le0$ the terms do not tend to zero. This proves the first assertion.

(2) For $\Re s>1$ the Dirichlet series for $\zeta$ and all its derivatives converge absolutely and locally uniformly on $\Re s\ge2$, and the $n=1$ term in the bracket vanishes for every $u\ge0$ (since $e^0-1=0$). Hence (2.2) is just termwise differentiation of the absolutely convergent series. For termwise integration, put $\lambda_n=\log n$ and note that by the substitution $v=\lambda_n u$,
$$
\int_0^\infty \left|e^{-\lambda_nu}-\sum_{k=0}^{m}\frac{(-\lambda_nu)^k}{k!}\right|
u^{-1-\alpha}\,du
=C_{m,\alpha}\,\lambda_n^\alpha ,
$$
where $C_{m,\alpha}:=\int_0^\infty |e^{-v}-\sum_{k=0}^m(-v)^k/k!|v^{-1-\alpha}\,dv<\infty$ (near $0$ the integrand is $O(v^{m-\alpha})$, integrable since $\alpha<m+1$; at $\infty$ it is $O(v^{m-1-\alpha})$, integrable since $\alpha>m$). Therefore
$$
\sum_{n=2}^\infty n^{-\sigma}\int_0^\infty\left|e^{-\lambda_nu}-\sum_{k=0}^{m}\frac{(-\lambda_nu)^k}{k!}\right|
u^{-1-\alpha}\,du
=C_{m,\alpha}\sum_{n=2}^\infty(\log n)^\alpha n^{-\sigma}<\infty .
$$
Fubini's theorem is applicable. Using Lemma 2.1 with $\lambda=\lambda_n$ in the inner integral gives (2.3) (note that $F_\alpha$ has the same value if $\zeta$ or $\zeta-1$ is used, since the $n=1$ term cancels for $\alpha>0$). $\square$

### Lemma 2.3 (holomorphic continuation to the slit plane)

Let $\alpha>0$ be noninteger, $m=\lfloor\alpha\rfloor$, and let $\Omega=\mathbb C\setminus(-\infty,1]$. The integral
$$
I_\alpha(s):=\frac{1}{\Gamma(-\alpha)}
\int_0^\infty
\left[\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}\,u^k\right]
u^{-1-\alpha}\,du
\tag{2.4}
$$
converges absolutely and locally uniformly on $\Omega$ and defines a holomorphic function there; it coincides with $F_\alpha$ on $\Omega$.

**Proof.** Let $K\subset\Omega$ be compact. Since $K$ is disjoint from the closed ray $(-\infty,1]$, the set $K+[0,1]$ is a compact subset of $\mathbb C\setminus\{1\}$; hence there is $C_K<\infty$ bounding $|\zeta^{(j)}(s+u)|$ for $s\in K$, $u\in[0,1]$, $0\le j\le m+1$. Taylor's formula with integral remainder at $u=0$ gives, for $0\le u\le1$,
$$
\left|\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u^k\right|
\le C_K u^{m+1}.
$$
Hence the integrand is $O(u^{m-\alpha})$ near $u=0$, which is integrable because $\alpha<m+1$. For $u\ge1$, write $z=s+u$; as $u\to\infty$, $\Re z\to+\infty$ uniformly for $s\in K$, so $\zeta(z)\to1$ and $\zeta^{(j)}(z)\to0$ for $j\ge1$ (from the Dirichlet series for $\Re z>1$). The subtracted Taylor polynomial has degree $m$ in $u$ with fixed coefficients $\zeta^{(k)}(s)$, so the bracket is $O_K(1+u^m)$; hence the integrand is $O_K(u^{m-1-\alpha})$, integrable at $\infty$ because $\alpha>m$.

The same estimates, applied to the derivative in $s$,
$$
\partial_s\left[\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u^k\right]
=\zeta'(s+u)-\sum_{j=0}^{m}\frac{\zeta^{(j+1)}(s)}{j!}u^j,
$$
which is the Taylor remainder of order $m$ of $\zeta'$, hence $O_K(u^{m+1})$ near $0$ and $O_K(u^m)$ at $\infty$, show that the integrand is continuous in $s$ and locally uniformly dominated; Morera's theorem (or differentiation under the integral sign) gives holomorphy on $\Omega$. For $s\in\Omega$ with $\Re s>1$, Lemma 2.2 gives $I_\alpha(s)=F_\alpha(s)$. Since $\Omega$ is connected and the set $\{\Re s>1\}\cap\Omega$ is nonempty and open, the identity theorem yields $I_\alpha=F_\alpha$ on all of $\Omega$. $\square$

### Lemma 2.4 (the entire remainder)

Let $\alpha>0$ be noninteger, $m=\lfloor\alpha\rfloor$, and $h(s)=\zeta(s)-\frac1{s-1}$.

1. $h$ is entire.
2. The function
   $$
   E_\alpha(s):=\frac{1}{\Gamma(-\alpha)}
   \int_0^\infty
   \left[h(s+u)-\sum_{k=0}^{m}\frac{h^{(k)}(s)}{k!}u^k\right]u^{-1-\alpha}\,du
   \tag{2.5}
   $$
   is entire on $\mathbb C$.
3. On $\Omega$,
   $$
   F_\alpha(s)=\Gamma(\alpha+1)(s-1)^{-\alpha-1}+E_\alpha(s).
   \tag{2.6}
   $$
4. If $m\ge1$ is an integer, then $F_m(s)=(-1)^m\zeta^{(m)}(s)$ and (1.8) holds with the entire function $(-1)^m h^{(m)}$.

**Proof.** (1) $\zeta$ has only a simple pole at $s=1$ with residue $1$, so subtracting the principal part $1/(s-1)$ leaves an entire function.

(2) Let $K\subset\mathbb C$ be compact. Since $h$ is entire, $h^{(j)}$ is bounded on a compact neighbourhood of $K$ for $0\le j\le m+1$. Taylor's formula gives, for $0\le u\le1$,
$$
\left|h(s+u)-\sum_{k=0}^{m}\frac{h^{(k)}(s)}{k!}u^k\right|\le C_K u^{m+1},
$$
so the integrand is $O(u^{m-\alpha})$ near $0$, integrable since $\alpha<m+1$. As $u\to\infty$, $\Re(s+u)\to+\infty$ uniformly for $s\in K$; from the Dirichlet series, $\zeta(s+u)\to1$ and $\zeta^{(j)}(s+u)\to0$ for $j\ge1$, while the rational term satisfies $\frac1{s+u-1}=O(u^{-1})$ and its derivatives are $O(u^{-1-j})$. Hence $h(s+u)\to1$ and $h^{(k)}(s+u)\to0$ ($k\ge1$) uniformly for $s\in K$. Consequently the bracket is $O_K(1+u^m)$, and the integrand is $O_K(u^{m-1-\alpha})$, integrable at $\infty$ since $\alpha>m$. The same estimates for $\partial_s$ of the bracket give local uniform domination of the derivative, so $E_\alpha$ is holomorphic on $\mathbb C$.

(3) Work first on $\Re s>1$. For fixed $u>0$, apply Lemma 2.1 to the function $s\mapsto e^{-u(s-1)}$: its $k$-th $s$-derivative is $(-u)^k e^{-u(s-1)}$, so the Taylor-subtracted Marchaud integral with respect to $s$ gives
$$
\frac{1}{\Gamma(-\alpha)}\int_0^\infty
\left[e^{-u(s+u'-1)}-\sum_{k=0}^{m}\frac{(-u)^k e^{-u(s-1)}}{k!}u'^k\right]
u'^{-1-\alpha}\,du'
=u^\alpha e^{-u(s-1)}.
$$
Since $\frac{1}{s-1}=\int_0^\infty e^{-u(s-1)}\,du$ for $\Re s>1$, and the double integral is absolutely convergent for $\Re s>1$ (the absolute value of the inner integral is bounded by $|\Gamma(-\alpha)|u^\alpha e^{-u(\Re s-1)}$, whose integral in $u$ is finite), Fubini gives
$$
\frac{1}{\Gamma(-\alpha)}
\int_0^\infty\left[
\frac{1}{s+u'-1}-\sum_{k=0}^{m}\frac{(-1)^k}{(s-1)^{k+1}}u'^k
\right]u'^{-1-\alpha}\,du'
=\int_0^\infty u^\alpha e^{-u(s-1)}\,du
=\Gamma(\alpha+1)(s-1)^{-\alpha-1}.
\tag{2.7}
$$
(Indeed the $k$-th derivative of $1/(s-1)$ is $(-1)^k k!/(s-1)^{k+1}$, so the coefficient is $(-1)^k/(s-1)^{k+1}$.) Next, by Lemma 2.2 and Lemma 2.3 on $\Re s>1$,
$$
\frac{1}{\Gamma(-\alpha)}
\int_0^\infty\left[
\zeta(s+u')-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u'^k
\right]u'^{-1-\alpha}\,du'=F_\alpha(s).
$$
Subtracting the identity (2.7) from this identity, and using $h=\zeta-\frac1{s-1}$, gives $F_\alpha(s)=\Gamma(\alpha+1)(s-1)^{-\alpha-1}+E_\alpha(s)$ for $\Re s>1$. Both sides are holomorphic on the connected slit plane $\Omega$ (the principal power $(s-1)^{-\alpha-1}$ is holomorphic on $\Omega$, and $E_\alpha$ is entire), so the identity extends to all of $\Omega$ by the identity theorem.

(4) For integer $m\ge1$, (1.4) and termwise differentiation of the Dirichlet series give $F_m(s)=(-1)^m\zeta^{(m)}(s)$. Since $\frac{d^m}{ds^m}\frac1{s-1}=(-1)^m m!(s-1)^{-m-1}$ and $h=\zeta-\frac1{s-1}$,
$$
(-1)^m\zeta^{(m)}(s)
=(-1)^m\left(\frac{d^m}{ds^m}\frac1{s-1}+h^{(m)}(s)\right)
=\frac{m!}{(s-1)^{m+1}}+(-1)^m h^{(m)}(s),
$$
which is (1.8) with the entire function $E_m:=(-1)^m h^{(m)}$. For $m=0$, $F_0=\zeta-1=\frac1{s-1}+(h-1)$, which is (1.6) with $E_0=h-1$. $\square$

### Proof of Theorem 1

Part 1 is Lemma 2.2(1) and (2.3) (for integer orders, $F_m=(-1)^m\zeta^{(m)}$ is (1.4) and follows by termwise differentiation). Part 2 is Lemma 2.3 for noninteger $\alpha$; for integers it is immediate from the single pole of $\zeta^{(m)}$ at $1$. Part 3 is Lemma 2.4.

For part 4, (1.6) writes $F_\alpha=E_\alpha+\Gamma(\alpha+1)(s-1)^{-\alpha-1}$ on $\Omega$, with $E_\alpha$ entire. On the universal cover of $\mathbb C\setminus\{1\}$, the only multivalued factor is $(s-1)^{-\alpha-1}$; after one counterclockwise loop around $1$, $\log(s-1)$ increases by $2\pi i$, so $(s-1)^{-\alpha-1}$ is multiplied by $e^{-2\pi i(\alpha+1)}=e^{-2\pi i\alpha}$. Since $E_\alpha$ is single-valued, continuation of the branch gives
$$
F_\alpha\longmapsto E_\alpha+e^{-2\pi i\alpha}\Gamma(\alpha+1)(s-1)^{-\alpha-1}
=F_\alpha+\bigl(e^{-2\pi i\alpha}-1\bigr)\Gamma(\alpha+1)(s-1)^{-\alpha-1},
$$
which is (1.9). If $\alpha\in\mathbb Z_{\ge0}$, the multiplier is $1$ and $F_\alpha$ is single-valued (indeed meromorphic by part 2). If $\alpha\notin\mathbb Z$, the multiplier is different from $1$ and the increment is nonzero at every $s\neq1$ (since $\Gamma(\alpha+1)\neq0$ and $(s-1)^{-\alpha-1}\neq0$), so $F_\alpha$ is not single-valued on any punctured neighbourhood of $1$. This proves the rigidity threshold.

For part 5, the principal branch on $\Omega$ assigns to $s<1$ the arguments $\arg(s-1)=\pm\pi$ from above/below. Thus
$$
(s-1)^{-\alpha-1}\Big|_{s\pm i0}
=(1-s)^{-\alpha-1}e^{\mp i\pi(\alpha+1)}.
$$
Since $E_\alpha$ is entire, it takes the same value at $s$ from both sides, and subtracting the two boundary values of (1.6) gives (1.11) and
$$
F_\alpha(s+i0)-F_\alpha(s-i0)
=\Gamma(\alpha+1)(1-s)^{-\alpha-1}
\left(e^{-i\pi(\alpha+1)}-e^{i\pi(\alpha+1)}\right)
=2i\,\Gamma(\alpha+1)\sin(\pi\alpha)(1-s)^{-\alpha-1},
$$
using $e^{-i\pi(\alpha+1)}-e^{i\pi(\alpha+1)}=-2i\sin(\pi(\alpha+1))=2i\sin(\pi\alpha)$. This is (1.10), and it vanishes precisely when $\sin(\pi\alpha)=0$, i.e. $\alpha\in\mathbb Z$.

For part 6, termwise differentiation of the absolutely convergent series (1.1) for $s>1$ gives (1.12); all terms are positive because $\log n>0$. If $\alpha>0$ is noninteger, (1.11) has imaginary part
$$
-\Gamma(\alpha+1)(1-s)^{-\alpha-1}\sin(\pi(\alpha+1))
=\Gamma(\alpha+1)(1-s)^{-\alpha-1}\sin(\pi\alpha)
$$
on the upper edge, and the opposite on the lower edge; it is nonzero. Hence neither boundary value vanishes. Finally, for any real $\alpha\ge0$, (1.6) (and its integer/zero analogues) shows $|F_\alpha(s)|\to\infty$ as $s\to1$ on every branch, while $E_\alpha$ is bounded on a compact neighbourhood of $1$; therefore $F_\alpha$ has no zeros in some deleted neighbourhood $0<|s-1|<\rho$.

For part 7, fix $s>1$ and $m\ge0$. For real $s>1$ all derivatives $\zeta^{(k)}(s)$ are real and nonzero (for $k\ge1$ they are $(-1)^k\sum_{n\ge2}(\log n)^k n^{-s}$, a nonzero real number; $\zeta(s)>0$). If $\alpha\in(m,m+1)$ the proof of Lemma 2.2(2) shows convergence. If $\alpha=m+1$, Taylor's formula gives
$$
\zeta(s+u)-\sum_{k=0}^{m}\frac{\zeta^{(k)}(s)}{k!}u^k
=\frac{\zeta^{(m+1)}(s)}{(m+1)!}u^{m+1}+O(u^{m+2})
\qquad(u\to0^+),
$$
so the integrand is asymptotic to $\frac{\zeta^{(m+1)}(s)}{(m+1)!}u^{-1}$ and the integral diverges logarithmically at $0$. If $\alpha=m\ge1$, as $u\to\infty$ we have $\zeta(s+u)\to1$ while the subtracted polynomial has leading term $\zeta^{(m)}(s)u^m/m!$; thus the bracket is asymptotic to $-\zeta^{(m)}(s)u^m/m!$ and the integrand is asymptotic to $-\frac{\zeta^{(m)}(s)}{m!}u^{-1}$, giving logarithmic divergence at $\infty$. (For $m=0$ and $\alpha=0$ the same argument with the constant term gives divergence at $\infty$.) This proves sharpness. $\square$

### Proof of Corollary 2

The identity $V_\alpha(\sigma)=F_\alpha(2\sigma)$ is immediate from (1.1) with $s=2\sigma$ (and from archived (3.4)). Substituting $s=2\sigma$ in (1.6) yields (1.13), since $(2\sigma-1)^{-\alpha-1}=2^{-\alpha-1}(\sigma-\frac12)^{-\alpha-1}$. The statements about monodromy, the jump, and integer orders follow by the same substitution from Theorem 1(4)–(5). For the branch cut: if $\tau<\frac12$ is real, then $s=2\tau<1$ is real, and the jump of $F_\alpha$ at $s=2\tau$ is $2i\Gamma(\alpha+1)\sin(\pi\alpha)(1-2\tau)^{-\alpha-1}$. Since $1-2\tau=2(\frac12-\tau)$, we have $(1-2\tau)^{-\alpha-1}=2^{-\alpha-1}(\frac12-\tau)^{-\alpha-1}$, which gives (1.14). The principal parts at $\sigma=\frac12$ come from (1.13) and $\Gamma(m+1)=m!$; for $m=0$, $\Gamma(1)2^{-1}(\sigma-\frac12)^{-1}=\frac12(\sigma-\frac12)^{-1}$. The assertion about the archived abscissa follows from archived Corollary 3.3 and the fact that the right-hand side of (1.13) is holomorphic on $\mathbb C\setminus(-\infty,\frac12]$ except at the single branch point $\frac12$. $\square$

### Remark 2.5 (functional symmetry obstruction)

For noninteger $\alpha>0$, no single-valued meromorphic function $G$ on a punctured neighbourhood of $s=1$ can satisfy
$$
F_\alpha(s)=G(s)F_\alpha(1-s)
\tag{2.8}
$$
on a domain whose analytic continuation contains a loop around $s=1$ (here $F_\alpha(1-s)$ is not identically zero, since $F_\alpha(s)>0$ for $s>1$). Indeed, near $s=1$ the argument $1-s$ stays near $0$; since the only finite branch point of $F_\alpha$ is $s=1$, a loop around $s=1$ maps to a loop in $\mathbb C\setminus\{1\}$ around $0$, which is contractible in $\mathbb C\setminus\{1\}$, so $F_\alpha(1-s)$ returns to itself. A single-valued meromorphic $G$ also returns to itself, whereas $F_\alpha(s)$ acquires the nonzero branch increment (1.9). This is a structural obstruction, not a statement about the classical functional equation of $\zeta$ or about RH. $\square$

---

## 3. Sharpness, endpoints, and relation to the archive

1. **Endpoint at $\sigma=\frac12$.** Archived Part III (Theorem 3.2(3), Corollary 3.3) proved that the positive series $V_\alpha(\sigma)$ diverges at $\sigma=\frac12$ for every $\alpha\ge0$, and that the abscissa of finiteness is $\frac12$ independently of $\alpha$. Corollary 2 adds the exact behaviour at that endpoint: $V_\alpha$ has a single branch point at $\sigma=\frac12$ with exact singular term $\Gamma(\alpha+1)2^{-\alpha-1}(\sigma-\frac12)^{-\alpha-1}$, exact jump (1.14), and an entire remainder $E_\alpha(2\sigma)$; for integer $\alpha$ it is meromorphic there. Thus the archived half-plane restriction in Remark 3.6 is sharp for the integral/series representation but is not a natural boundary for the analytic function.

2. **Order endpoint.** The nonlocal representation (1.3) with $m$ Taylor subtractions is valid exactly for $m<\alpha<m+1$; at the endpoints $\alpha=m$ and $\alpha=m+1$ it diverges logarithmically (part 7 of Theorem 1). At integer $\alpha=m\ge1$ one must use the local derivative $(-1)^m\zeta^{(m)}$, which is single-valued and meromorphic; at noninteger $\alpha$ the function is genuinely multivalued with monodromy $e^{-2\pi i\alpha}$. Thus the integer orders are exactly the rigidity threshold.

3. **Relation to the archived function.** The function $V_\alpha$ of Part III is $V_\alpha(\sigma)=F_\alpha(2\sigma)$; hence the results above are a direct continuation of archived Theorem 3.5 and Corollary 3.3, not a re-proof. Theorem 3.5's identity is recovered on $\Re\sigma>\frac12$; the new content is its maximal continuation, the exact branch point, jump, monodromy, entire remainder, zero statements on the positive real axis/cut edges, and the sharp subtraction endpoints.

4. **What this does not say.** Nothing here proves or disproves RH, locates a zero of $\zeta$, or produces a zero-free region for $\zeta$. The zero statements below are only about the fractional derivative $F_\alpha$, not about $\zeta$. Under RH, no zero of $\zeta$ is used or claimed; without RH, the same unconditional results hold.

---

## 4. What is proved about zeros, and what is not claimed

**Proved (unconditional):**
- $F_\alpha(s)>0$ and is completely monotone on $(1,\infty)$ for every real $\alpha>0$.
- For every noninteger real $\alpha>0$, $F_\alpha$ has no zeros on the two boundary edges of the cut $(-\infty,1)$; equivalently $V_\alpha$ has no zeros on the boundary edges of $(-\infty,\frac12)$.
- For every real $\alpha\ge0$, $F_\alpha$ has a zero-free deleted neighbourhood of its only finite singularity $s=1$.
- For integer $m\ge1$, $F_m=(-1)^m\zeta^{(m)}$ is meromorphic with a pole of order $m+1$ at $s=1$; $F_0=\zeta-1$ has a simple pole.

**Not claimed:**
- No statement about any other zeros of $F_\alpha$ in $\mathbb C$, and no statement about zeros of $\zeta$ or $\zeta^{(m)}$.
- No Riemann Hypothesis implication, equivalence, or zero-free region.
- No claim for other definitions of “fractional derivative with respect to $s$” (e.g. a Riemann–Liouville derivative based at a finite point, a Caputo derivative, or a two-dimensional operator in the $s$-plane). Those are different operators; the present result concerns the translation-invariant Weyl–Marchaud derivative along the positive real direction, which is the operator whose symbol on $n^{-s}$ is $(\log n)^\alpha$.
- For complex order $\alpha$ with $\Re\alpha>0$ and $\Re\alpha\notin\mathbb Z$, the same proof applies with the principal power $(\log n)^\alpha$; when $\Re\alpha\in\mathbb Z_{>0}$ but $\alpha\notin\mathbb Z$, the naive Taylor-subtracted integral diverges logarithmically at $u=\infty$ and one must define it by analytic continuation in $\alpha$. This boundary case is not needed here and is not claimed in integral form.
- No literature-priority claim is made.

---

## 5. Deterministic verification

The file `verify.py` performs deterministic, high-precision (`mpmath`) checks of the identities and formulas above. Numerical evaluations are corroborative only; they are not used as hypotheses in any proof. The script checks:

1. the kernel identity (2.1) at $\alpha=0.37$ ($m=0$) and $\alpha=1.37$ ($m=1$), using an analytic Taylor piece near $u=0$ and quadrature on a compact interval plus a tail;
2. the Marchaud integral (1.3) against the Dirichlet series (1.1) for $\alpha=0.37,1.37,2.6$ and complex $s$ with $\Re s>1$;
3. the integer-order identities $F_m=(-1)^m\zeta^{(m)}$ for $m=1,2,3$, the decomposition (1.8), and the trivial monodromy factor;
4. the entire-remainder decomposition (1.6) at noninteger $\alpha$ and complex $s$;
5. the jump formula (1.10) and the boundary values (1.11) at two points of the cut, reality of $E_\alpha$ on the real axis, and nonzero imaginary parts of the boundary values;
6. the monodromy multiplier $e^{-2\pi i\alpha}$ and its nontriviality;
7. positivity and complete monotonicity (1.12);
8. agreement of the integral representation and decomposition for $\Re s<1$ (continuation across $\Re s=1$ off the cut);
9. the archived relation $V_\alpha(\sigma)=F_\alpha(2\sigma)$.

The saved output `verify_output.txt` ends with the line `ALL CHECKS PASSED`.
