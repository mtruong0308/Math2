# Fractional Green-kernel resistance metrics on closed Riemannian manifolds: sharp thresholds, solvable geometries, and failures of metric/geodesic structure

**Member:** m3 (swarm smy3n6sgg)  
**Status:** self-contained working report; all numbered results below are proved, and the numerical checks in `source_verification.py` / `source_verification_output.txt` corroborate the exact formulas and thresholds. No literature priority is claimed.

---

## 0. Scope, conventions, and function spaces

Let $(M,g)$ be a closed (compact, without boundary) connected smooth Riemannian manifold of dimension $n=\dim M\ge 1$. All metrics are Riemannian (positive definite); no Lorentzian signature is used. We use scalar functions only (no bundles or forms). There are no boundary conditions because $\partial M=\varnothing$.

Let $d\operatorname{vol}_g$ be the Riemannian volume measure, $V=\operatorname{vol}_g(M)>0$, and let
$$L:=-\Delta_g=-\frac{1}{\sqrt g}\partial_i\!\left(\sqrt g\,g^{ij}\partial_j\right)\ge 0$$
be the Laplace--Beltrami operator with nonnegative sign. Its spectrum is discrete,
$$0=\lambda_0<\lambda_1\le\lambda_2\le\cdots,\qquad \lambda_j\to\infty,$$
with real orthonormal eigenfunctions $\{\varphi_j\}_{j\ge0}$ in $L^2(M,d\operatorname{vol}_g)$:
$$L\varphi_j=\lambda_j\varphi_j,\qquad \int_M\varphi_j\varphi_k\,d\operatorname{vol}_g=\delta_{jk}.$$
Thus $\varphi_0\equiv V^{-1/2}$. We write $p_t(x,y)$ ($t>0$) for the heat kernel of $e^{-tL}$, so
$$p_t(x,y)=\sum_{j=0}^{\infty}e^{-t\lambda_j}\varphi_j(x)\varphi_j(y).$$

For $s>0$ the **spectral fractional Green kernel** (on functions of mean zero) is
$$G_s(x,y):=\sum_{j=1}^{\infty}\lambda_j^{-s}\varphi_j(x)\varphi_j(y). \tag{0.1}$$
The series is initially understood distributionally; for $s>n/2$ it converges pointwise and defines a continuous kernel (see Theorem 1). The **fractional resistance** is
$$R_s(x,y):=\sum_{j=1}^{\infty}\lambda_j^{-s}\bigl(\varphi_j(x)-\varphi_j(y)\bigr)^2
   =G_s(x,x)+G_s(y,y)-2G_s(x,y), \tag{0.2}$$
with values in $[0,\infty]$. For $s>n/2$ the series is absolutely convergent; for $s\le n/2$ the diagonal terms $G_s(x,x)$ are infinite and the identity in (0.2) is not read term by term at $x=y$, where the series gives $R_s(x,x)=0$. We also set
$$\rho_s(x,y):=R_s(x,y)^{1/2}. \tag{0.3}$$
All sums over $j$ are independent of the choice of orthonormal eigenbasis because they are traces of functions of $L$.

We use the following standard heat-kernel facts for the closed manifold $(M,g)$ (see, e.g., Gilkey or Chavel in `references.md`):

- **(HK1)** $p_t(x,y)=p_t(y,x)>0$ is smooth, and
  $$p_t(x,x)=(4\pi t)^{-n/2}\bigl(1+O(t)\bigr),\qquad t\downarrow0,$$
  uniformly in $x$.
- **(HK2)** For $0<t\le1$ there are $C,c>0$ such that
  $$p_t(x,y)\le C t^{-n/2}\exp\!\left(-\frac{c\,d_g(x,y)^2}{t}\right).$$
- **(HK3)** For $t\ge1$, $p_t(x,y)-V^{-1}$ and its derivatives decay exponentially in $t$ because $\lambda_1>0$.
- **(HK4)** The spectral fractional power $L^s$ is a classical elliptic pseudodifferential operator of order $2s$ with principal symbol $|\xi|^{2s}$ in local coordinates; away from the diagonal its Green kernel equals a local Riesz-type parametrix plus a smooth remainder.
- **(HK5)** For $s>n/2+1$, the heat-kernel derivative estimate
  $$\sum_{j\ge1}e^{-t\lambda_j}\,|d\varphi_j(x)|_g^2\le C\,t^{-n/2-1}\qquad(0<t\le1)$$
  holds uniformly in $x$; it follows by differentiating the heat kernel parametrix.

The parameter $s>0$ is dimensionless in the convention $L=-\Delta_g$; no scale parameter is inserted. Changing the normalization of the metric rescales distances by a constant, and rescales $R_s$ by a constant power, leaving all order thresholds unchanged.

---

## 1. A variational (energy) characterization

**Proposition 1 (capacity formula).** For $s>n/2$ and $x\ne y$,
$$R_s(x,y)=\sup_{\substack{u\in C^\infty(M)\\ u\not\equiv \mathrm{const}}}
\frac{|u(x)-u(y)|^2}{\langle u-\bar u,L^s(u-\bar u)\rangle_{L^2}},
\qquad \bar u:=\frac1V\int_M u\,d\operatorname{vol}_g, \tag{1.1}$$
where the denominator is positive for nonconstant $u$.

*Proof.* For $s>n/2$, point evaluations are bounded on the homogeneous Sobolev space $\dot H^s(M)$ whose squared norm is $\langle v,L^s v\rangle_{L^2}$ for $\bar v=0$. Put $v=u-\bar u$. The distribution $\delta_x-\delta_y$ annihilates constants, and
$$v(x)-v(y)=\langle \delta_x-\delta_y,v\rangle
=\langle L^{-s}(\delta_x-\delta_y),L^s v\rangle_{L^2}.$$
Cauchy--Schwarz gives
$$|u(x)-u(y)|^2\le
\langle \delta_x-\delta_y,L^{-s}(\delta_x-\delta_y)\rangle\,
\langle v,L^s v\rangle_{L^2},$$
and the first factor equals $G_s(x,x)+G_s(y,y)-2G_s(x,y)=R_s(x,y)$. Equality is attained by $v=L^{-s}(\delta_x-\delta_y)$ (smooth enough for the supremum; approximating by smooth functions gives the same supremum). $\square$

---

## 2. Finiteness threshold and the Hilbert metric

**Theorem 1 (Finiteness threshold and the metric $\rho_s$).** Let $(M,g)$ be closed of dimension $n$.

1. For every $s>0$ one has $R_s(x,x)=0$, and the following dichotomy holds for $x\ne y$:
   $$R_s(x,y)<\infty \iff s>\frac n2;\qquad
   R_s(x,y)=+\infty \iff 0<s\le \frac n2. \tag{2.1}$$
   In particular, if $s\le n/2$, the extended distance is infinite between every two distinct points and gives no metric topology.

2. For $s>n/2$, $R_s$ is symmetric, nonnegative, finite, and $R_s(x,y)=0$ iff $x=y$. Moreover $\rho_s=R_s^{1/2}$ is a genuine metric on $M$.

3. For $s>n/2$ there is a map $x\mapsto u_x\in L^2(M)$,
   $$u_x:=\sum_{j=1}^{\infty}\lambda_j^{-s/2}\varphi_j(x)\,\varphi_j, \tag{2.2}$$
   with
   $$\langle u_x,u_y\rangle_{L^2}=G_s(x,y),\qquad
   \|u_x-u_y\|_{L^2}^2=R_s(x,y). \tag{2.3}$$
   Thus $\rho_s$ is the restriction of the Hilbert-space distance to the set $\{u_x:x\in M\}$.

*Proof.* Heat-kernel subordination gives, for every $s>0$ and $x,y\in M$,
$$R_s(x,y)=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}
\Bigl[p_t(x,x)+p_t(y,y)-2p_t(x,y)\Bigr]\,dt. \tag{2.4}$$
Indeed, the bracket is nonnegative: it equals
$$\|p_{t/2}(x,\cdot)-p_{t/2}(y,\cdot)\|_{L^2(M)}^2
=\sum_{j\ge1}e^{-t\lambda_j}\bigl(\varphi_j(x)-\varphi_j(y)\bigr)^2,$$
because the $j=0$ term cancels. Tonelli's theorem and
$\int_0^\infty t^{s-1}e^{-t\lambda}\,dt=\Gamma(s)\lambda^{-s}$ then give (2.4) with values in $[0,\infty]$.

For $x\ne y$, (HK2)--(HK3) yield, as $t\downarrow0$,
$$p_t(x,x)+p_t(y,y)-2p_t(x,y)
=(4\pi t)^{-n/2}\bigl(2+o(1)\bigr), \tag{2.5}$$
since $p_t(x,y)=O(e^{-c/t})$. The integral in (2.4) therefore converges at $t=0$ iff $s-1-n/2>-1$, i.e. iff $s>n/2$. At $t=\infty$ it converges for every $s>0$ by (HK3). This proves (2.1) for $x\ne y$, and $R_s(x,x)=0$ is immediate from (0.2).

If $s>n/2$, the diagonal series for $G_s(x,x)$ converges: indeed
$G_s(x,x)=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}\bigl(p_t(x,x)-V^{-1}\bigr)\,dt$ converges at $t=0$ iff $s-1-n/2>-1$, i.e. $s>n/2$, by (HK1), and converges at $t=\infty$ by (HK3); it is uniformly bounded in $x$. Hence $u_x$ in (2.2) converges in $L^2(M)$ with
$\|u_x\|^2=\sum_{j\ge1}\lambda_j^{-s}\varphi_j(x)^2=G_s(x,x)$, and (2.3) follows by Parseval. In particular $R_s(x,y)=\|u_x-u_y\|^2\ge0$ and symmetry are clear. If $R_s(x,y)=0$, then $\varphi_j(x)=\varphi_j(y)$ for every $j\ge1$; the zero mode is constant, so all eigenfunctions agree at $x$ and $y$, hence the distributions $\delta_x$ and $\delta_y$ agree and $x=y$. Finally, the Hilbert norm gives the triangle inequality for $\rho_s=\sqrt{R_s}$ by the usual Cauchy--Schwarz argument. $\square$

**Remark 1 (Square root is essential).** The Hilbert identity makes $\rho_s=R_s^{1/2}$ a metric. It does **not** imply that $R_s$ itself satisfies the triangle inequality; indeed Theorem 3 below proves that $R_s$ fails the triangle inequality for all $s>(n+1)/2$ on every closed manifold.

---

## 3. Local asymptotics and three regimes

**Theorem 2 (Local asymptotics of the fractional resistance).** Fix $s>n/2$ and $x\in M$. Write $v\in T_xM$, $y=\exp_x(v)$, and $d=|v|_g=d_g(x,y)$.

1. **(Snowflake regime)** If $\frac n2<s<\frac n2+1$, set $\beta=s-\frac n2\in(0,1)$. Then, as $v\to0$,
   $$R_s(x,\exp_x v)=\kappa_{n,s}\,d^{\,2s-n}\bigl(1+o(1)\bigr),
   \qquad
   \kappa_{n,s}:=\frac{2\,\Gamma(1-\beta)}
   {\beta\,4^{\,n/2+\beta}\pi^{n/2}\,\Gamma(n/2+\beta)}>0. \tag{3.1}$$
   Equivalently $\kappa_{n,s}=-2\Gamma(n/2-s)/(4^s\pi^{n/2}\Gamma(s))$.

2. **(Critical logarithmic regime)** If $s=\frac n2+1$, then, with
   $$C_n:=\frac{1}{4^{n/2}\pi^{n/2}\Gamma(n/2+1)}, \tag{3.2a}$$
   one has
   $$R_s(x,\exp_x v)=C_n\,d^{2}\log\frac1d\,\bigl(1+o(1)\bigr). \tag{3.2}$$

3. **(Quadratic regime)** If $s>\frac n2+1$, there is a smooth positive definite symmetric $2$-tensor field $Q_s$ on $M$ such that, as $v\to0$,
   $$R_s(x,\exp_x v)=Q_s(x)(v,v)+o(|v|_g^2). \tag{3.3}$$
   In local coordinates,
   $$Q_s(x)(v,v)=\sum_{j=1}^{\infty}\lambda_j^{-s}\bigl(d\varphi_j(x)(v)\bigr)^2, \tag{3.4}$$
   the series converging absolutely and uniformly for $s>\frac n2+1$. In particular, locally
   $$c\,|v|_g^2\le R_s(x,\exp_x v)\le C\,|v|_g^2,\qquad 0<c\le C<\infty, \tag{3.5}$$
   so $\rho_s=R_s^{1/2}$ is locally bi-Lipschitz equivalent to $d_g$.

*Proof.* By (HK4), in a small geodesic normal coordinate neighbourhood of $x$ the kernel $G_s$ has the form
$$G_s(x,y)=E_s(x,y)+H_s(x,y), \tag{3.6}$$
where $H_s$ is symmetric and at least $C^2$ (the local heat-parametrix expansion has terms $|z|^{2s-n+2j}$; after subtracting the leading singular term, $H_s$ is generically $C^2$, not $C^\infty$, which is all the theorem needs), and $E_s$ is the Euclidean Riesz kernel
$$E_s(z)=c_{n,s}|z|^{2s-n},\qquad
c_{n,s}=\frac{\Gamma(n/2-s)}{4^s\pi^{n/2}\Gamma(s)}, \tag{3.7}$$
interpreted by analytic continuation; at $s=n/2+1$ it has a logarithmic limit (computed below). Since $R_s$ is invariant under adding constants to $G_s$, the choice of the mean-zero Green kernel is immaterial.

For $\frac n2<s<\frac n2+1$, the exponent $2s-n=2\beta\in(0,2)$. The smooth part satisfies
$H_s(x,x)+H_s(y,y)-2H_s(x,y)=O(d^2)=o(d^{2\beta})$, while the singular part gives
$$R_s(x,y)=-2c_{n,s}d^{2\beta}+o(d^{2\beta}).$$
Since $c_{n,s}<0$ for $\beta\in(0,1)$, this is (3.1) with $\kappa_{n,s}=-2c_{n,s}>0$.

At $s=n/2+1$, put $\beta=s-n/2=1-\varepsilon$ with $\varepsilon\downarrow0$. We have
$\Gamma(-1+\varepsilon)=-\varepsilon^{-1}+O(1)$ and hence
$$c_{n,s}d^{2\beta}
=-\frac{d^2}{D_{n}}\left(\frac1{\varepsilon}-2\log d+O(1)\right),
\qquad D_n:=4^{n/2+1}\pi^{n/2}\Gamma(n/2+1)=\frac{4}{C_n}.$$
The divergent $\varepsilon^{-1}$ and the $O(1)$ terms are absorbed into the smooth diagonal part; the finite logarithmic term of $G_s(x,y)$ is $-(2/D_n)d^2\log(1/d)=-(C_n/2)d^2\log(1/d)$. Multiplying by $-2$ in $R_s=G_s(x,x)+G_s(y,y)-2G_s(x,y)$ gives (3.2). Equivalently, the heat-kernel representation gives the same constant directly: at $s=n/2+1$ the bracket is $p_t(x,x)+p_t(y,y)-2p_t(x,y)=2(4\pi t)^{-n/2}(1-e^{-d^2/4t})+O(t^{-n/2+1})$, and $\int_0^1(1-e^{-a/t})\,dt=a\log(1/a)+O(a)$ with $a=d^2/4$, giving $C_nd^2\log(1/d)+O(d^2)$.

For $s>n/2+1$, the singular term is $O(d^{2s-n})=o(d^2)$ (or smoother), so the quadratic term comes from the remainder. To identify it invariantly, define $u_x$ by (2.2). By (HK5), for any $v\in T_xM$,
$$\|d u_x(v)\|_{L^2}^2
=\sum_{j=1}^{\infty}\lambda_j^{-s}\bigl(d\varphi_j(x)(v)\bigr)^2<\infty, \tag{3.8}$$
because $\lambda_j^{-s}$ against the heat-kernel estimate integrates over $s>n/2+1$. Thus $x\mapsto u_x$ is $C^1$ as an $L^2$-valued map. Taylor's formula in the Hilbert space gives
$u_{\exp_x v}=u_x+d u_x(v)+o(|v|)$ and therefore
$$\|u_{\exp_x v}-u_x\|^2=\|d u_x(v)\|^2+o(|v|^2),$$
which is exactly (3.3)--(3.4). Positivity of $Q_s$ follows because $d u_x(v)\neq0$ for $v\neq0$: if it vanished, then $d\varphi_j(x)(v)=0$ for every $j\ge1$; but the heat-kernel derivative asymptotic
$\sum_{j\ge1}e^{-t\lambda_j}(d\varphi_j(x)(v))^2=(4\pi t)^{-n/2}(2t)^{-1}|v|^2(1+O(t))$ as $t\downarrow0$ is strictly positive, a contradiction. Finally (3.5) follows from smoothness and positive definiteness of $Q_s$. Smoothness of $Q_s$ in $x$ is not obtained from the Taylor formula above; it follows from the local heat-kernel parametrix: the differentiated kernel $D_t(x)(v,w)=\partial_{x_a}\partial_{y_b}p_t(x,y)|_{y=x}v^aw^b\sim\sum_{m\ge0}a_m(x;v,w)t^{-n/2-1+m}$ has smooth coefficients $a_m$, and subtracting finitely many singular terms with a cutoff, integrating the remainder against $t^{s-1}$ (differentiating in $x$ after subtracting enough terms, possible since $s>n/2+1$), and adding back the subtracted terms with denominators $s-n/2-1+m>0$, gives a $C^\infty$ tensor. $\square$

---

## 4. Sharp metric and rectifiability thresholds

Let
$$s_c(n):=\frac{n+1}{2},\qquad s_{\mathrm{rect}}(n):=\frac n2+1.$$

**Theorem 3 (Sharp thresholds).** Let $(M,g)$ be closed of dimension $n$, and let $s>n/2$.

1. **(Failure of the triangle inequality for $R_s$.)** If
   $$s>\frac{n+1}{2}, \tag{4.1}$$
   then $R_s$ does **not** satisfy the triangle inequality: for every $x\in M$ and every unit $v\in T_xM$, the three points
   $$x,\qquad y=\exp_x(\varepsilon v),\qquad z=\exp_x(2\varepsilon v)$$
   satisfy, for all sufficiently small $\varepsilon>0$,
   $$R_s(x,z)>R_s(x,y)+R_s(y,z). \tag{4.2}$$
   Thus $R_s$ is not a metric for any $s>(n+1)/2$. For $n=1$ this gives the sharp threshold $s>1$ (Theorem 4 below).

2. **(Rectifiable curves and the length threshold for $\rho_s$.)**
   - If $\frac n2<s<\frac n2+1$, then $\rho_s$ is locally of snowflake type:
     $$\rho_s(x,\exp_x v)\sim \sqrt{\kappa_{n,s}}\;d^{\,s-n/2}, \qquad s-\frac n2\in(0,1). \tag{4.3}$$
     Every nonconstant $C^1$ curve has infinite $\rho_s$-length.
   - If $s=\frac n2+1$, then
     $$\rho_s(x,\exp_x v)\sim \sqrt{C_n}\,d\sqrt{\log(1/d)}; \tag{4.4}$$
     again every nonconstant $C^1$ curve has infinite $\rho_s$-length.
   - If $s>\frac n2+1$, then $\rho_s$ is locally bi-Lipschitz to $d_g$ by (3.5); every $C^1$ curve has finite $\rho_s$-length.

   Consequently the boundary threshold is $s=\frac n2+1$: finite-length smooth curves exist exactly for
   $$s>\frac n2+1, \tag{4.5}$$
   and none exist for $\frac n2<s\le\frac n2+1$. Thus for $\frac n2<s\le\frac n2+1$ the intrinsic metric induced by $\rho_s$ is identically $+\infty$ between distinct points, and there are no geodesics.

3. **(Length versus metric in the quadratic regime.)** For $s>\frac n2+1$, the intrinsic metric associated with $\rho_s$ is finite, but $\rho_s$ need not be a length metric. On the circle with $s=2$, $\rho_2$ is an explicit counterexample (Theorem 4(4)).

*Proof.* (1) Use the geodesic points above, so $d(x,y)=d(y,z)=\varepsilon$, $d(x,z)=2\varepsilon$ for small $\varepsilon$.

- If $\frac{n+1}{2}<s<\frac n2+1$, then $\alpha:=2s-n\in(1,2)$. By (3.1),
  $$R_s(x,z)\sim\kappa_{n,s}(2\varepsilon)^\alpha=2^\alpha\kappa_{n,s}\varepsilon^\alpha
  >2\kappa_{n,s}\varepsilon^\alpha\sim R_s(x,y)+R_s(y,z),$$
  since $2^\alpha>2$.
- If $s=\frac n2+1$, by (3.2),
  $$R_s(x,z)\sim C_n\,4\varepsilon^2\log\frac1{2\varepsilon},\qquad
  R_s(x,y)+R_s(y,z)\sim 2C_n\,\varepsilon^2\log\frac1\varepsilon,$$
  and the difference is $C_n\varepsilon^2(2\log(1/\varepsilon)-4\log2)>0$ for small $\varepsilon$.
- If $s>\frac n2+1$, by (3.3),
  $$R_s(x,z)\sim Q_s(x)(2\varepsilon v,2\varepsilon v)=4\varepsilon^2Q_s(x)(v,v)
  >2\varepsilon^2Q_s(x)(v,v)\sim R_s(x,y)+R_s(y,z).$$

This proves (4.2).

(2) For a $C^1$ curve $\gamma:[a,b]\to M$ with $\gamma'(t_0)\ne0$, choose a small subinterval and partition it into $N$ equal parameter pieces. In the regime $\frac n2<s<\frac n2+1$, each increment satisfies
$\rho_s(\gamma(t_i),\gamma(t_{i+1}))\asymp N^{-(s-n/2)}$ with $s-n/2<1$, so the $N$-th partition sum grows like $N^{1-(s-n/2)}\to\infty$. At $s=\frac n2+1$, each increment is $\asymp N^{-1}\sqrt{\log N}$, so the partition sum grows like $\sqrt{\log N}\to\infty$. Hence the length is infinite. For $s>\frac n2+1$, (3.5) gives a finite length bounded by a constant times the Riemannian length. The last assertion about the intrinsic metric follows because the length of every nonconstant smooth curve is infinite. The same partition argument combined with the local lower bounds shows that every rectifiable curve (not necessarily $C^1$) is constant: in the snowflake regime a segment of $\rho_s$-length $L/N$ has Riemannian diameter at most $C(L/N)^{1/(s-n/2)}$, and summing over $N$ segments gives total Riemannian variation $O(N^{1-1/(s-n/2)})\to0$; the critical case is analogous with the $d\sqrt{\log(1/d)}$ profile: at $s=\frac n2+1$, writing $D_N=\max_i d_i$ for a partition into pieces of $\rho_s$-length $\ell_i=L/N$ and large $N$, the local asymptotic gives $d_i\le C\ell_i/\sqrt{\log(1/D_N)}$; summing and using $D_N\le\sum_i d_i$ yields $D_N\to0$ and total Riemannian variation $\le CL/\sqrt{\log(1/D_N)}\to0$, so the curve is constant. $\square$

**Corollary 1 (Dimension--order compatibility for Markov resistance metrics).** In the classical subordination range $0<s\le1$, $L^s$ is the generator of the symmetric subordinate Brownian motion and its Green operator yields a Dirichlet-form resistance metric. For $s>1$ the spectral power is not a Dirichlet-form operator: complete monotonicity of $\lambda\mapsto e^{-t\lambda^s}$ fails (indeed near $\lambda=0$ its second derivative is negative for $s>1$), so by the Bernstein/Markov functional-calculus characterization $e^{-tL^s}$ is not a subordinate Markov semigroup; on $S^1$ this is also visible from the negative values of its Fourier kernel $K_{t,s}(\theta)=\frac1{2\pi}[1+2\sum_{k\ge1}e^{-tk^{2s}}\cos(k\theta)]$. Combining the range $0<s\le1$ with the pointwise finiteness condition $s>n/2$ gives a nonempty simultaneous range
$$\frac n2<s\le1 \iff n=1.$$
For $n\ge2$ the finite fractional Green resistance is always of order $s>1$ and therefore not a classical Dirichlet-form resistance metric. On $S^1$ the interval $1/2<s\le1$ is nonempty, and $R_s$ is indeed a metric there (proved directly in Theorem 4).

---

## 5. Exact solvable model: the circle

Let $S^1=\mathbb R/2\pi\mathbb Z$ with the standard metric $d\theta^2$. Then $L=-d^2/d\theta^2$, the eigenvalues are $k^2$ ($k\in\mathbb Z$), and the orthonormal eigenfunctions are $(2\pi)^{-1/2}e^{ik\theta}$.

**Theorem 4 (Exact circle resistance).** For $s>1/2$ and $\theta\in(0,2\pi]$ set
$$R_s(\theta):=\frac{2}{\pi}\sum_{k=1}^{\infty}\frac{1-\cos(k\theta)}{k^{2s}}. \tag{5.1}$$
Then:

1. **(Exact polylogarithm and closed forms.)**
   $$R_s(\theta)=\frac{2}{\pi}\Bigl[\zeta(2s)-\operatorname{Re}\operatorname{Li}_{2s}(e^{i\theta})\Bigr], \qquad 0<\theta\le2\pi, \tag{5.2}$$
   extended by $R_s(2\pi-\theta)=R_s(\theta)$. In particular,
   $$R_1(\theta)=\theta-\frac{\theta^2}{2\pi},\qquad
   R_2(\theta)=\frac{\theta^2(2\pi-\theta)^2}{24\pi},\qquad 0\le\theta\le2\pi. \tag{5.3}$$

2. **(Sharp metric threshold on the circle.)** $R_s$ is a metric on $S^1$ if and only if
   $$\frac12<s\le1. \tag{5.4}$$
   For every $s>1$, there is a triple of points (explicitly $0,\varepsilon,2\varepsilon$ with $\varepsilon>0$ small) violating the triangle inequality:
   $$R_s(2\varepsilon)>2R_s(\varepsilon). \tag{5.5}$$
   For $s=2$, the explicit triple $0,\pi/4,\pi/2$ gives
   $$R_2(\pi/2)-2R_2(\pi/4)=\frac{23\pi^3}{3072}>0. \tag{5.6}$$

3. **(Small-$\theta$ asymptotics.)** As $\theta\downarrow0$,
   $$\begin{aligned}
   R_s(\theta)&=\frac{\theta^{2s-1}}{-\Gamma(2s)\cos(\pi s)}\bigl(1+o(1)\bigr),
   && \frac12<s<\frac32,\ s\ne 1,\\[2mm]
   R_{3/2}(\theta)&=\frac{\theta^2}{\pi}\log\frac1\theta+O(\theta^2),
   && s=\frac32,\\[2mm]
   R_s(\theta)&=\frac{\zeta(2s-2)}{\pi}\theta^2+o(\theta^2),
   && s>\frac32.
   \end{aligned} \tag{5.7}$$
   These formulas imply the failure (5.5) for all $s>1$: in the first range $2s-1>1$ so $2^{2s-1}>2$; in the critical case the difference is
   $\frac{\theta^2}{\pi}\bigl(2\log(1/\theta)-4\log2\bigr)+O(\theta^2)>0$ for small $\theta$; in the third range the quadratic coefficient is positive and $4-2>0$.

4. **(Non-length and failure of geodesics.)**
   $R_1$ is a metric but not a length metric: for $0<\theta\le\pi$,
   $$R_1(\theta)=\theta-\frac{\theta^2}{2\pi}<\theta, \tag{5.8}$$
   while the intrinsic length of the short arc from $0$ to $\theta$ in the metric $R_1$ is $\theta$. (For general $0<\theta<2\pi$, use $d_{S^1}(0,\theta)=\min\{\theta,2\pi-\theta\}$ in place of $\theta$.) Hence no minimizing geodesic joins distinct points.
   Likewise $\rho_2=\sqrt{R_2}$ is a metric which is locally bi-Lipschitz to the circle metric (by (3.5)), but is not a length metric. Explicitly, for $0\le\theta\le\pi$,
   $$\rho_2(\theta)=\frac{\theta(2\pi-\theta)}{\sqrt{24\pi}}, \tag{5.9}$$
   while its intrinsic distance between $0$ and $\theta$ is $\sqrt{\pi/6}\,\theta$; in particular between antipodal points the intrinsic distance is twice $\rho_2$, and no minimizing geodesic exists between any two distinct points.

*Proof.*

**(1)** Formula (5.1) follows from (0.2) and the complex Fourier basis: for $k\ne0$, $|e^{ik\theta}-1|^2=2(1-\cos k\theta)$, and $R=2(G(0)-G(\theta))$. The polylogarithm identity is the definition of $\operatorname{Li}_{2s}$. The closed forms follow from the standard Fourier series
$$\sum_{k=1}^{\infty}\frac{\cos(k\theta)}{k^2}=\frac{\pi^2}{6}-\frac{\pi\theta}{2}+\frac{\theta^2}{4}, \qquad
\sum_{k=1}^{\infty}\frac{\cos(k\theta)}{k^4}=\frac{\pi^4}{90}-\frac{\pi^2\theta^2}{12}+\frac{\pi\theta^3}{12}-\frac{\theta^4}{48},$$
for $0\le\theta\le2\pi$.

**(2) Necessity of $s>1/2$** was proved in Theorem 1. **Sufficiency for $1/2<s\le1$:** put $f_s(\theta)=R_s(\theta)$. For $s=1$, $f_1$ is concave on $[0,2\pi]$ by (5.3). Let $\frac12<s<1$ and set $a=2-2s\in(0,1)$. Differentiating the Fourier series in the Abel sense (justified by the integral representation below) gives
$$f_s''(\theta)=\frac{2}{\pi}\sum_{k=1}^{\infty}k^{2-2s}\cos(k\theta)
=\frac{2}{\pi}\sum_{k=1}^{\infty}k^a\cos(k\theta).$$
Using the integral representation
$$k^a=\frac{1}{\Gamma(-a)}\int_0^\infty t^{-a-1}(e^{-kt}-1)\,dt \qquad (0<a<1,\ \Gamma(-a)<0)$$
and summing the geometric series, for $0<\theta<2\pi$ and $r=e^{-t}$,
$$\sum_{k=1}^{\infty}e^{-kt}\cos(k\theta)=\frac{r\cos\theta-r^2}{1-2r\cos\theta+r^2},\qquad
\sum_{k=1}^{\infty}\cos(k\theta)=-\frac12.$$
Hence
$$\sum_{k=1}^{\infty}k^a\cos(k\theta)
=\frac{1}{\Gamma(-a)}\int_0^\infty t^{-a-1}
\frac{1-r^2}{2(1-2r\cos\theta+r^2)}\,dt<0.$$
Thus $f_s''<0$ on $(0,\pi)$; by symmetry $f_s(2\pi-\theta)=f_s(\theta)$ it is also negative on $(\pi,2\pi)$, and $f_s$ is increasing on $[0,\pi]$ (its derivative is positive up to $\pi$, where it vanishes). Therefore $f_s$ restricted to $[0,\pi]$ is increasing and concave with $f_s(0)=0$. Extending it constantly from $\pi$ to $+\infty$ preserves concavity, so it is subadditive on $[0,\infty)$. The circle geodesic distance $d_{S^1}$ takes values in $[0,\pi]$ and is a metric; hence
$$f_s(d_{S^1}(x,z))\le f_s\bigl(d_{S^1}(x,y)+d_{S^1}(y,z)\bigr)
\le f_s(d_{S^1}(x,y))+f_s(d_{S^1}(y,z)).$$
Thus $R_s$ is a metric.

**Failure for $s>1$** follows from the small-$\theta$ asymptotics (5.7) proved below. The explicit value at $s=2$ follows from (5.3) at $\theta=\pi/4$ and $\theta=\pi/2$.

**(3)** The third line follows by dominated convergence: for $s>3/2$,
$$\frac{R_s(\theta)}{\theta^2}=\frac{2}{\pi}\sum_{k=1}^{\infty}\frac{1-\cos(k\theta)}{k^{2s}\theta^2}
\longrightarrow \frac{2}{\pi}\sum_{k=1}^{\infty}\frac1{2k^{2s-2}}
=\frac{\zeta(2s-2)}{\pi},$$
with domination by $\sum k^{-(2s-2)}$ because $1-\cos u\le u^2/2$. For the first and second lines use the standard polylogarithm expansion, valid for $\nu=2s\notin\mathbb Z$ and $|\theta|<2\pi$,
$$\operatorname{Li}_{\nu}(e^{i\theta})
=\Gamma(1-\nu)(-i\theta)^{\nu-1}+\sum_{k=0}^{\infty}\zeta(\nu-k)\frac{(i\theta)^k}{k!}.$$
For $\frac12<s<\frac32$ we take $\nu=2s$, insert $-i\theta=\theta e^{-i\pi/2}$, and take real parts. The $k=0$ term is $\zeta(2s)$ and the $k=1$ term is purely imaginary; the singular real term is
$$\Gamma(1-2s)\theta^{2s-1}\sin(\pi s),$$
and the remaining terms are $O(\theta^2)$ (or higher). Using the reflection formula
$\Gamma(2s)\Gamma(1-2s)=\pi/\sin(2\pi s)$ gives
$$-\frac{2}{\pi}\Gamma(1-2s)\sin(\pi s)
=-\frac{1}{\Gamma(2s)\cos(\pi s)}.$$
This gives the first line for $s\ne1$; at $s=1$ it follows by continuity and agrees with the closed form (5.3). At $s=3/2$, the $k=2$ term of the expansion contains the pole $\zeta(2s-2)=\zeta(1)$. Equivalently, since
$\frac{d}{d\theta}\operatorname{Li}_3(e^{i\theta})=i\operatorname{Li}_2(e^{i\theta})$ and
$$\operatorname{Li}_2(e^{i\theta})
=\zeta(2)-\frac{\pi\theta}{2}+\frac{\theta^2}{4}
+i\theta(1-\log\theta)+O(\theta^3),$$
one has
$$\frac{d}{d\theta}\operatorname{Re}\operatorname{Li}_3(e^{i\theta})
=-\operatorname{Im}\operatorname{Li}_2(e^{i\theta})
=-\theta(1-\log\theta)+O(\theta^3).$$
Integrating from $\theta=0$ gives
$$\operatorname{Re}\operatorname{Li}_3(e^{i\theta})
=\zeta(3)+\frac{\theta^2}{2}\log\theta-\frac{3\theta^2}{4}+O(\theta^4),$$
and hence
$$R_{3/2}(\theta)=\frac{\theta^2}{\pi}\log\frac1\theta+\frac{3\theta^2}{2\pi}+O(\theta^4),$$
which in particular yields $R_{3/2}(\theta)=\frac{\theta^2}{\pi}\log(1/\theta)+O(\theta^2)$.

---

## 6. Exact torus and sphere models

**Proposition 5 (Explicit spectral formulas).**

1. **Flat torus.** Let $T^n=\mathbb R^n/(2\pi\mathbb Z)^n$ with the flat metric. Then $L=-\Delta$, the eigenfunctions are $(2\pi)^{-n/2}e^{i\ell\cdot x}$ ($\ell\in\mathbb Z^n$), and for $s>n/2$
   $$R_s^{T^n}(x,y)=\frac{2}{(2\pi)^n}\sum_{\ell\in\mathbb Z^n\setminus\{0\}}
   |\ell|^{-2s}\bigl(1-\cos(\ell\cdot(x-y))\bigr). \tag{6.1}$$
   Moreover, for $s>\frac n2+1$,
   $$Q_s(x)(v,v)=\frac{1}{(2\pi)^n}\sum_{\ell\ne0}|\ell|^{-2s}(\ell\cdot v)^2
   =\frac{|v|^2}{n(2\pi)^n}\sum_{\ell\ne0}|\ell|^{2-2s}. \tag{6.2}$$
   For $n=1$ this is (5.1); at $s=2$ it gives the local quadratic coefficient $Q_2=\pi/6$ contained in (5.3), not the full closed form (5.3) (which includes higher powers of $\theta$).

2. **Round sphere.** Let $S^n$ be the unit sphere, $\omega_n=2\pi^{(n+1)/2}/\Gamma((n+1)/2)$ its volume, $N_l=\binom{n+l}{n}-\binom{n+l-2}{n}$ the dimension of spherical harmonics of degree $l$, and $P_l^{(n)}$ the Gegenbauer polynomial normalized by $P_l^{(n)}(1)=1$ (for $n=1$, $P_l^{(1)}(\cos\gamma)=\cos(l\gamma)$; for $n=2$, $P_l^{(2)}=P_l$ is the Legendre polynomial). For $s>n/2$ and $\gamma\in[0,\pi]$,
   $$R_s^{S^n}(\gamma)=\frac{2}{\omega_n}\sum_{l=1}^{\infty}
   \frac{N_l}{\bigl[l(l+n-1)\bigr]^s}\Bigl(1-P_l^{(n)}(\cos\gamma)\Bigr). \tag{6.3}$$
   In particular on $S^2$,
   $$R_s^{S^2}(\gamma)=\frac{1}{2\pi}\sum_{l=1}^{\infty}
   \frac{2l+1}{\bigl[l(l+1)\bigr]^s}\bigl(1-P_l(\cos\gamma)\bigr),\qquad s>1. \tag{6.4}$$

*Proof.* (6.1) is immediate from the Fourier basis. For (6.2) ($s>\frac n2+1$), split the sum at $|\ell|\le|v|^{-1}$: for $|\ell|\le|v|^{-1}$ use $\left|1-\cos x-\frac{x^2}{2}\right|\le Cx^2\min(1,x^2)$ to get a remainder sum $O(|v|^4\cdot|v|^{-(n+4-2s)})=O(|v|^{2s-n})=o(|v|^2)$ since $2s-n>2$, while for $|\ell|>|v|^{-1}$ one has $0\le1-\cos\le2$ and $\sum_{|\ell|>|v|^{-1}}|\ell|^{-2s}=o(|v|^2)$; the leading term gives $\frac12\sum|\ell|^{-2s}(\ell\cdot v)^2$, and $\mathbb Z^n$ lattice symmetry gives $\sum|\ell|^{-2s}\ell_a\ell_b=\frac1n\delta_{ab}\sum|\ell|^{2-2s}$.

For (6.3), use the addition theorem for spherical harmonics:
$$\sum_{m=1}^{N_l}Y_{lm}(x)Y_{lm}(y)=\frac{N_l}{\omega_n}P_l^{(n)}(\cos\gamma),$$
and sum $2\lambda_l^{-s}N_l/\omega_n[1-P_l^{(n)}(\cos\gamma)]$ as in the circle case; the factor $2$ comes from $G(x,x)+G(y,y)-2G(x,y)$. On $S^2$, $N_l=2l+1$, $\omega_2=4\pi$, and $\lambda_l=l(l+1)$, giving (6.4). $\square$

**Numerical checks** (see `source_verification.py` and `source_verification_output.txt`): on $S^1$, the polylogarithm formula agrees with the closed forms to $10^{-51}$, the triangle inequality holds on a grid for $s=0.6,0.8,1.0$ and fails for $s=1.1,1.4,1.5,2.0$; the small-$\theta$ ratios converge to the predicted constants in (5.7). On $S^2$, the truncated series (6.4) shows the local transition at $s=3/2$: $R_s(2\gamma)/R_s(\gamma)$ is below $2$ for $s=1.2,1.4$, approaches $2$ at $s=1.5$, and exceeds $2$ for $s=1.6,2.0$. On $T^2$, partial sums of $G_s(0)$ at radius $R=10,20,40,80$ grow for $s=1.0$ (logarithmically) and $s=0.8$, while they stabilize for $s=1.2$; and for $s=3.5$ the ratio $R_s(\varepsilon e_1)/\varepsilon^2$ agrees with the exact $Q_s$ coefficient (6.2) to five digits.

---

## 7. Explicit counterexamples and obstructions (summary)

1. **Infinite-distance collapse below the finiteness threshold.** On any closed $n$-manifold and any $0<s\le n/2$, $R_s(x,y)=+\infty$ for all $x\ne y$ (Theorem 1). On $T^2$ this is visible in the divergence of $\sum_{\ell\ne0}|\ell|^{-2s}$ for $s\le1$.

2. **Failure of the triangle inequality for $R_s$.** On every closed $n$-manifold and every $s>(n+1)/2$, the points $x,\exp_x(\varepsilon v),\exp_x(2\varepsilon v)$ violate (4.2). On $S^1$ the exact threshold is $s>1$; at $s=2$ the explicit triple $0,\pi/4,\pi/2$ gives the exact excess $23\pi^3/3072>0$.

3. **Snowflake/geodesic obstruction.** For $n/2<s\le n/2+1$, the metric $\rho_s=R_s^{1/2}$ has no finite-length nonconstant smooth curves; its intrinsic metric is identically $+\infty$. At $s=n/2+1$ the critical profile is $d\sqrt{\log(1/d)}$, still non-rectifiable.

4. **Local bi-Lipschitz does not imply length metric.** For $s>n/2+1$, $\rho_s$ is locally bi-Lipschitz to $d_g$, yet on $S^1$ at $s=2$ the exact formula (5.9) shows that the intrinsic metric is the standard circle of circumference $2\pi\sqrt{\pi/6}$, strictly larger than $\rho_2$; no minimizing geodesics exist.

5. **Non-geodesic classical resistance metric.** Even in the Markov range $n=1$, $1/2<s\le1$, $R_1(\theta)=\theta-\theta^2/(2\pi)$ is not a length metric and has no geodesics between distinct points, showing that the classical effective-resistance metric is not a path metric.

---

## 8. Open points

1. **Global metricity range of $R_s$ in dimensions $n\ge2$.** We proved that $R_s$ is a metric on $S^1$ exactly for $1/2<s\le1$, that it always fails for $s>(n+1)/2$, and that the local triangle inequality holds for $s<(n+1)/2$ (the boundary case $s=(n+1)/2$ is not analysed here). The exact global threshold on general closed manifolds for $n\ge2$—in particular at the boundary $s=(n+1)/2$ and in the intermediate interval $(n+1)/2\ge s>n/2$—is not settled here. On $S^2$ and $T^2$ numerical tests at $s=1.4$ and $s=1.5$ are consistent with metricity up to $s=1.5$.

2. **Geometric meaning of $Q_s$.** The tensor $Q_s$ in (3.4) is positive definite and smooth for $s>n/2+1$, but its decomposition into $g$ and curvature tensors (e.g. a possible traceless part proportional to the Ricci tensor) is not computed here. On homogeneous spaces it is proportional to $g$ by symmetry.

3. **Sharp higher-order expansions at integer exponents.** At $s=n/2+1$ we computed the leading $d^2\log(1/d)$ term; the next order $d^2$ constant, and analogous polyhomogeneous expansions when $2s-n$ is an integer $>2$, remain to be written out.

4. **Non-spectral fractional Laplacians.** All results use the spectral functional calculus of $-\Delta_g$ on a closed manifold. The restricted fractional Laplacian (integral definition with a kernel) or a fractional operator with boundary conditions on compact manifolds with boundary has different small-time heat asymptotics and is not covered; the finiteness and local thresholds may change with the choice of boundary conditions.

5. **Relation to discrete resistance metrics.** The finite-graph fractional resistance metric is studied separately in the project; here the new points are the continuum manifold scaling exponents, the critical logarithm, and the failure of the square-root/Hilbert metric to be geodesic.

---

## 9. References to classical background

See `references.md`. The derived theorems above are self-contained; the cited sources supply only standard heat-kernel asymptotics, spectral theory of the Laplace--Beltrami operator, fractional Sobolev/pseudodifferential background, and the classical resistance-metric/Dirichlet-form framework.
