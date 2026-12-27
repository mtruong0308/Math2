# Exact fractional obstacle solution and a sharp critical-order no-go theorem in one dimension

## Scope and status

We study the one-dimensional restricted (integral) fractional Laplacian on $\mathbb R$ and the obstacle problem with the compactly supported quadratic obstacle
$$
\varphi_{A,R}(x)=A(R^2-x^2)_+,\qquad A>0,\ R>0.
$$
The boundary condition at infinity is decay: $u(x)\to0$ as $|x|\to\infty$.

For every $0<s<1/2$ we construct an explicit solution of the complementarity system
$$
u\ge \varphi_{A,R},\qquad \mu:=(-\Delta)^s u\ge0,\qquad
\operatorname{supp}\mu\subset\{u=\varphi_{A,R}\},
$$
with exact contact interval
$$
[-a_s,a_s],\qquad a_s=R\sqrt{1-2s},
$$
exact contact measure, exact exterior behavior, and decay at infinity. For every $1/2\le s<1$ we prove that no such decaying solution with a finite nonnegative Radon measure of compact support exists. Thus $s=1/2$ is a sharp threshold in one dimension, corresponding to the critical transient/recurrent exponent $2s=1$. All statements are mathematical; no physical replacement or literature-priority claim is made.

The symbolic and high-precision numerical checks are in `verify_obstacle.py`, with saved output in `verification_output.txt`.

---

## 1. Definitions, normalization, and function spaces

Let $0<s<1$. With Fourier transform $\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$, the fractional Laplacian $(-\Delta)^s$ is the Fourier multiplier $|\xi|^{2s}$. Whenever the principal-value integral converges, it coincides with
$$
(-\Delta)^s u(x)
 =C_{1,s}\,\operatorname{p.v.}\!\int_{\mathbb R}
 \frac{u(x)-u(y)}{|x-y|^{1+2s}}\,dy,
\qquad
C_{1,s}=\frac{2^{2s}s\,\Gamma(s+\frac12)}
 {\sqrt{\pi}\,\Gamma(1-s)}.
\tag{1.1}
$$
We use the same symbol distributionally on tempered distributions. A function solving the obstacle problem below will be locally $C^1$ away from the obstacle corners and will have at most power growth, so the Fourier and integral definitions agree on its domain.

The inverse Riesz kernel in one dimension is
$$
G_s(x)=c_s|x|^{2s-1},\qquad s\ne\tfrac12,
\qquad
c_s=\frac{\Gamma(\frac{1-2s}{2})}
 {2^{2s}\sqrt{\pi}\,\Gamma(s)}.
\tag{1.2}
$$
At the critical order $s=1/2$ the kernel is logarithmic:
$$
G_{1/2}(x)=-\frac1\pi\log|x|.
\tag{1.3}
$$
The additive constant in (1.3) is irrelevant for $(-\Delta)^{1/2}G_{1/2}=\delta_0$.

A **decaying complementarity solution** for the obstacle $\varphi_{A,R}$ means a continuous $u:\mathbb R\to\mathbb R$ such that
$$
\begin{cases}
u(x)\ge \varphi_{A,R}(x) & (x\in\mathbb R),\\[1mm]
\mu:=(-\Delta)^s u \text{ is a nonnegative finite Radon measure with compact support},\\[1mm]
\operatorname{supp}\mu\subset\{x\in\mathbb R:u(x)=\varphi_{A,R}(x)\},\\[1mm]
u(x)\longrightarrow0 & (|x|\to\infty).
\end{cases}
\tag{1.4}
$$
This is the standard fractional obstacle complementarity formulation, with the source measure required to be compactly supported. We do not impose compact support on $u$; decay is its replacement.

---

## 2. Classical kernel facts used below

### Lemma 2.1 (Riesz kernel normalization and sign)

Let $0<s<1$, $s\ne1/2$.

1. $(-\Delta)^s G_s=\delta_0$ in $\mathcal S'(\mathbb R)$.
2. $c_s>0$ for $0<s<1/2$, and $c_s<0$ for $1/2<s<1$.
3. If $\mu$ is a finite compactly supported Radon measure and
   $$
   U_\mu(x):=\int_{\mathbb R}G_s(x-y)\,d\mu(y),
   $$
   then
   $$
   U_\mu(x)\sim c_s\,\mu(\mathbb R)\,|x|^{2s-1}
   \qquad (|x|\to\infty,\ s\ne\tfrac12).
   \tag{2.1}
   $$
   At $s=1/2$,
   $$
   U_\mu(x)=-\frac{\mu(\mathbb R)}{\pi}\log|x|+o(1)
   \qquad (|x|\to\infty).
   \tag{2.2}
   $$

#### Proof

For $0<|\beta|<1$ (or in the open strips $\beta\in(-1,1)$, $\beta\ne0$) one has, by analytic continuation of the cosine integral,
$$
\int_{\mathbb R}e^{-ix\xi}|x|^\beta\,dx
 =2\Gamma(1+\beta)\cos\!\left(\frac{\pi(1+\beta)}2\right)|\xi|^{-1-\beta}.
\tag{2.3}
$$
Put $\beta=2s-1$. Then
$$
\widehat{G_s}(\xi)
 =c_s\,2\Gamma(2s)\cos(\pi s)\,|\xi|^{-2s}.
$$
The Legendre duplication formula and Euler's reflection formula give
$$
c_s\,2\Gamma(2s)\cos(\pi s)=1,
$$
so $|\xi|^{2s}\widehat{G_s}(\xi)=1$, proving (1). Indeed,
$\Gamma(2s)=2^{2s-1}\pi^{-1/2}\Gamma(s)\Gamma(s+\frac12)$ and
$\Gamma(\frac12-s)\Gamma(\frac12+s)=\pi/\cos(\pi s)$.

The sign assertions follow from the displayed formula for $c_s$: the denominator is positive for $0<s<1$, while $\Gamma(\frac{1-2s}{2})$ is positive for $s<1/2$ and negative for $1/2<s<1$. Formula (2.1) follows by dominated convergence after writing
$$
|x-y|^{2s-1}=|x|^{2s-1}\left(1-\frac yx\right)^{2s-1}
 =|x|^{2s-1}(1+o(1)).
$$
At $s=1/2$, the limit of $c_s|x|^{2s-1}$ after removing its pole is $-\frac1\pi\log|x|$; then
$\log|x-y|=\log|x|+O(|x|^{-1})$ gives (2.2). $\square$

### Lemma 2.2 (representation at infinity / Liouville reduction)

Let $\mu$ be a finite compactly supported Radon measure and let $u$ be a continuous solution of
$(-\Delta)^s u=\mu$ on $\mathbb R$ with
$$
|u(x)|=O\!\left((1+|x|)^\gamma\right),\qquad \gamma<1\quad(|x|\to\infty).
\tag{2.4}
$$
Then, for $s\ne1/2$,
$$
u(x)=C+\int_{\mathbb R}G_s(x-y)\,d\mu(y),
\tag{2.5}
$$
and at $s=1/2$,
$$
u(x)=C-\frac1\pi\int_{\mathbb R}\log|x-y|\,d\mu(y),
\tag{2.6}
$$
for a constant $C\in\mathbb R$.

#### Proof

Set $w=u-G_s*\mu$ (with $G_{1/2}$ used at $s=1/2$). Then $(- \Delta)^s w=0$ in $\mathcal S'(\mathbb R)$, so $|\xi|^{2s}\widehat w=0$. Thus $\widehat w$ is supported at $\{0\}$. Growth strictly below linear excludes derivatives of the Dirac mass beyond order $0$, so $\widehat w$ is a multiple of $\delta_0$ and $w$ is constant. $\square$

---

## 3. The one-dimensional Sonine moment identities

### Lemma 3.1 (Sonine moments)

Let $0<s<1$, set
$$
I_0:=\frac{\pi}{\sin(\pi s)}=\Gamma(s)\Gamma(1-s)>0,
\qquad D_s:=(1-s)(1-2s).
\tag{3.1}
$$
Then for every $a>0$ and every $x$ with $|x|<a$,
$$
\int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{-s}\,dy=I_0,
\tag{3.2}
$$
and
$$
\int_{-a}^{a}y^2|x-y|^{2s-1}(a^2-y^2)^{-s}\,dy
 =I_0\left(sa^2+D_s x^2\right).
\tag{3.3}
$$

#### Proof

Both integrals scale to $a=1$: in the first, the exponent of $a$ is
$(2s-1)-2s+1=0$; in the second an extra factor $a^2$ remains. So take $a=1$.

For $|x|<1$ use the Möbius substitution
$$
y=\frac{x+t}{1+xt},\qquad t\in(-1,1).
$$
It maps $(-1,1)$ onto itself and
$$
1-y^2=\frac{(1-x^2)(1-t^2)}{(1+xt)^2},\qquad
|x-y|=\frac{(1-x^2)|t|}{1+xt},\qquad
dy=\frac{1-x^2}{(1+xt)^2}\,dt.
$$
Consequently, for any measurable function $P$,
$$
\int_{-1}^{1}P(y)|x-y|^{2s-1}(1-y^2)^{-s}\,dy
=(1-x^2)^s\int_{-1}^{1}
P\!\left(\frac{x+t}{1+xt}\right)
|t|^{2s-1}(1-t^2)^{-s}(1+xt)^{-1}\,dt.
\tag{3.4}
$$

**First moment.** With $P\equiv1$, pair $t$ and $-t$ and put $u=t^2$:
$$
\begin{aligned}
\int_{-1}^{1}|x-y|^{2s-1}(1-y^2)^{-s}\,dy
 &=(1-x^2)^s\int_{0}^{1}u^{s-1}(1-u)^{-s}\frac{du}{1-x^2u}\\
 &=(1-x^2)^s B(s,1-s)\,
   {}_2F_1(1,s;1;x^2).
\end{aligned}
$$
Since ${}_2F_1(1,s;1;z)=(1-z)^{-s}$, this equals
$B(s,1-s)=\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)=I_0$,
which proves (3.2).

**Second moment.** In (3.4) take $P(y)=y^2$, pair $t$ and $-t$, and put $u=t^2$. One obtains
$$
\int_{-1}^{1}y^2|x-y|^{2s-1}(1-y^2)^{-s}\,dy
 =\frac{(1-z)^s}{2}\int_0^1u^{s-1}(1-u)^{-s}
 \frac{N(z,u)}{(1-zu)^3}\,du,
\tag{3.5}
$$
where $z=x^2$ and
$$
N(z,u)=2(z+u)+6(z+u)zu-12zu-4z^2u^2.
$$
Decompose
$$
N(z,u)=A(z)(1-zu)^2+B(z)(1-zu)+C(z)
$$
with
$$
A=\frac{6-4z}{z},\qquad
B=-\frac{2(z-1)(3z-7)}{z},\qquad
C=\frac{8(z-1)^2}{z}.
$$
Euler's hypergeometric formula gives
$$
\int_0^1u^{s-1}(1-u)^{-s}(1-zu)^{-m}\,du
 =B(s,1-s)\,{}_2F_1(m,s;1;z).
$$
For $m=1,2,3$ the Euler transformation
${}_2F_1(m,s;1;z)=(1-z)^{1-m-s}{}_2F_1(1-m,1-s;1;z)$
and the fact that $1-m$ is a nonpositive integer yield
$$
\begin{aligned}
{}_2F_1(1,s;1;z)&=(1-z)^{-s},\\
{}_2F_1(2,s;1;z)&=(1-z)^{-1-s}\,[1-(1-s)z],\\
{}_2F_1(3,s;1;z)&=(1-z)^{-2-s}
 \left[1-2(1-s)z+\frac{(1-s)(2-s)}2z^2\right].
\end{aligned}
$$
Substitution into (3.5) gives, after simplification,
$$
\frac{1}{B(s,1-s)}
 \int_{-1}^{1}y^2|x-y|^{2s-1}(1-y^2)^{-s}\,dy
 =s+(1-s)(1-2s)x^2.
$$
Restoring the factor $a^2$ and using $B(s,1-s)=I_0$ proves (3.3). $\square$

---

## 4. Explicit solution for $0<s<1/2$

### Theorem 4.1 (exact free-boundary solution)

Assume $0<s<1/2$, and let $A,R>0$. Define
$$
a:=R\sqrt{1-2s},\qquad D_s=(1-s)(1-2s)>0,\qquad
I_0=\frac{\pi}{\sin(\pi s)}.
\tag{4.1}
$$
Define, for $x\in\mathbb R$,
$$
u(x):=\frac{A}{I_0D_s}
 \int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{1-s}\,dy,
\tag{4.2}
$$
and define the measure $\mu$ by its density
$$
\rho(y):=\frac{A}{c_sI_0D_s}(a^2-y^2)^{1-s}\mathbf 1_{[-a,a]}(y),
\tag{4.3}
$$
where $c_s>0$ is given by (1.2). Then:

1. $u\in C(\mathbb R)\cap C^1(\mathbb R)$, $u$ is even and positive on $\mathbb R$.
2. $u(x)=A(R^2-x^2)=\varphi_{A,R}(x)$ for $|x|\le a$.
3. $u(x)>\varphi_{A,R}(x)$ for every $|x|>a$.
4. $(-\Delta)^s u=\rho\,dy$ in $\mathcal S'(\mathbb R)$ and pointwise away from $\{\pm a\}$; in particular $\mu\ge0$, $\operatorname{supp}\mu=[-a,a]$, and $\mu$ vanishes continuously at $y=\pm a$.
5. The exact contact set is
   $$
   \{x\in\mathbb R:u(x)=\varphi_{A,R}(x)\}=[-a,a],
   \tag{4.4}
   $$
   with free boundary $\{-a,a\}$ and Lebesgue measure $2a=2R\sqrt{1-2s}$.
6. $u$ is strictly decreasing and strictly convex on $(a,\infty)$, and
   $$
   u(x)\sim c_s\mu(\mathbb R)\,|x|^{2s-1}\longrightarrow0
   \qquad(|x|\to\infty).
   \tag{4.5}
   $$
   Thus $u$ is a decaying complementarity solution in the sense of (1.4).

#### Proof

Because $u=c_s^{-1}$ times $G_s*\rho$, item 4 follows from Lemma 2.1. Since $(a^2-y^2)^{1-s}\ge0$, $\rho\ge0$, $\rho>0$ on $(-a,a)$, and $\rho(\pm a)=0$ with exponent $1-s>0$. In particular $\operatorname{supp}\mu=[-a,a]$.

**Interior equality.** For $|x|\le a$, use $(a^2-y^2)^{1-s}=(a^2-y^2)(a^2-y^2)^{-s}$ and Lemma 3.1:
$$
\begin{aligned}
\int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{1-s}\,dy
 &=a^2\!\int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{-s}\,dy\\
 &\quad-\int_{-a}^{a}y^2|x-y|^{2s-1}(a^2-y^2)^{-s}\,dy\\
 &=I_0\bigl[a^2-(sa^2+D_s x^2)\bigr]\\
 &=I_0\bigl[(1-s)a^2-D_sx^2\bigr].
\end{aligned}
$$
Since $a^2=(1-2s)R^2$,
$$
(1-s)a^2-D_sx^2
=(1-s)(1-2s)R^2-(1-s)(1-2s)x^2
=D_s(R^2-x^2).
$$
Inserting this into (4.2) gives $u(x)=A(R^2-x^2)$ for $|x|\le a$.

**Exterior comparison.** By symmetry it is enough to take $x>a$. The integrand of (4.2) is smooth in $x$ there, so differentiation under the integral is legitimate:
$$
u'(x)=\frac{A(2s-1)}{I_0D_s}
 \int_{-a}^{a}(x-y)^{2s-2}(a^2-y^2)^{1-s}\,dy<0,
\tag{4.6}
$$
because $2s-1<0$. At $x=a+$, the integral in (4.6) is finite; indeed, after inserting $a^2-y^2=(a-y)(a+y)$ and $y=au$,
$$
\int_{-a}^{a}(a-y)^{2s-2}(a^2-y^2)^{1-s}\,dy
 =a\int_{-1}^{1}(1-u)^{s-1}(1+u)^{1-s}\,du
 =2a\,B(s,2-s)
 =2a(1-s)I_0.
$$
Therefore
$$
u'(a+)=\frac{A(2s-1)}{I_0D_s}\,2a(1-s)I_0
 =\frac{2Aa(2s-1)}{1-2s}=-2Aa.
$$
Since the interior formula gives $u'(a-)=-2Aa$, the derivative is continuous at $a$; hence
$$
u(a)=A(R^2-a^2),\qquad
u'(a+)=u'(a-)=-2Aa.
\tag{4.7}
$$
At every finite $x>a$, differentiation under the integral in (4.6) is legitimate, giving the strictly positive second derivative below.
For $x>a$,
$$
u''(x)=\frac{A(2s-1)(2s-2)}{I_0D_s}
 \int_{-a}^{a}(x-y)^{2s-3}(a^2-y^2)^{1-s}\,dy>0,
\tag{4.8}
$$
since both factors $2s-1$ and $2s-2$ are negative. Thus $u$ is strictly convex on $(a,\infty)$.

On $(a,R)$ define $w(x):=u(x)-A(R^2-x^2)$. Then
$w(a)=w'(a)=0$ and
$$
w''(x)=u''(x)+2A>0.
$$
Hence $w'(x)>0$ and $w(x)>0$ for $x\in(a,R)$. For $x\ge R$, $u$ is still decreasing and tends to $0$ by Lemma 2.1, so $u(x)>0=\varphi_{A,R}(x)$. This proves item 3. Together with the interior equality and evenness, item 5 follows. Item 6 follows from (4.6), (4.8), and (2.1). $\square$

### Corollary 4.2 (scaling and quantitative boundary data)

Let $s\in(0,1/2)$ and $A,R>0$. For the solution of Theorem 4.1:

1. The free-boundary radius is independent of the obstacle amplitude $A$:
   $$
   a=R\sqrt{1-2s}.
   $$
2. As $s\downarrow0$, $a/R\uparrow1$; as $s\uparrow1/2$, $a/R\downarrow0$.
3. The common value of solution and obstacle at the free boundary is
   $$
   u(\pm a)=\varphi_{A,R}(\pm a)=2sAR^2.
   \tag{4.9}
   $$
4. Near the free boundary, the contact density has the exact vanishing behavior
   $$
   \rho(y)\sim \frac{A}{(1-s)(1-2s)c_sI_0}\bigl(2a(a-|y|)\bigr)^{1-s}
   \qquad(|y|\uparrow a).
   \tag{4.10}
   $$
5. The total contact mass is explicit:
   $$
   \mu(\mathbb R)
   =\frac{A}{c_sI_0D_s}\int_{-a}^{a}(a^2-y^2)^{1-s}\,dy
   =\frac{A\,a^{3-2s}}{c_sI_0D_s}
     B\!\left(\frac12,2-s\right).
   \tag{4.11}
   $$

### Proposition 4.3 (rigidity within the quadratic Sonine family)

Fix $0<s<1/2$, $A,R>0$, and $b>0$. Among densities of the form
$$
\rho_b(y)=(C_0+C_1y^2)(b^2-y^2)^{-s}\mathbf 1_{[-b,b]}(y)
$$
whose potential $u=G_s*\rho_b$ satisfies $u(x)=A(R^2-x^2)$ on $[-b,b]$,
only $b=R\sqrt{1-2s}$ can satisfy $u\ge\varphi_{A,R}$ and $\rho_b\ge0$ on $\mathbb R$.

#### Proof

By Lemma 3.1, matching $A(R^2-x^2)$ on $[-b,b]$ uniquely forces
$$
\rho_b(y)=\frac{A}{c_sI_0}
 \left[R^2+\frac{sb^2-y^2}{D_s}\right](b^2-y^2)^{-s},
 \qquad |y|<b.
\tag{4.12}
$$
The bracket is decreasing in $y^2$. At $y=b$ it equals
$$
R^2+\frac{sb^2-b^2}{D_s}
=R^2-\frac{b^2}{1-2s}.
\tag{4.13}
$$
If $b>R\sqrt{1-2s}$, this is negative, so $\rho_b<0$ near $y=b$.
If $b<R\sqrt{1-2s}$, then (4.13) is positive and $\rho_b>0$ near $y=b$.
For $x=b+\varepsilon$, differentiating the potential shows that the leading
singularity of $\rho_b$ near $y=b$ gives
$$
u'(b+\varepsilon)\sim -C\varepsilon^{s-1}\longrightarrow-\infty
\qquad(\varepsilon\downarrow0)
$$
with $C>0$, whereas the derivative of the obstacle is finite. Hence
$u(x)-\varphi_{A,R}(x)<0$ immediately to the right of $b$, violating $u\ge\varphi_{A,R}$.
Thus $b=R\sqrt{1-2s}$. $\square$

---

## 5. Sharp critical-order no-go theorem

### Theorem 5.1 (no decaying solution at or above $s=1/2$)

Let $1/2\le s<1$, and let $A,R>0$. There is no continuous function $u:\mathbb R\to\mathbb R$ satisfying (1.4):
$$
u\ge\varphi_{A,R},\qquad
\mu:=(-\Delta)^s u\ \text{is a nonnegative finite Radon measure with compact support},
$$
and $u(x)\to0$ as $|x|\to\infty$.

#### Proof

We treat $s>1/2$ and $s=1/2$ separately.

**Case $1/2<s<1$.** Let $M:=\mu(\mathbb R)\ge0$. Since $\mu$ has compact support and $u\to0$, Lemma 2.2 yields
$$
u(x)=C+c_s\int_{\mathbb R}|x-y|^{2s-1}\,d\mu(y).
\tag{5.1}
$$
If $M>0$, Lemma 2.1 gives
$$
u(x)=C+c_sM|x|^{2s-1}+o(|x|^{2s-1}).
$$
Because $c_s<0$ and $2s-1>0$, this tends to $-\infty$ as $|x|\to\infty$, contradicting $u(x)\to0$ (and also contradicting $u\ge0$ outside $[-R,R]$). If $M=0$, nonnegativity of $\mu$ implies $\mu=0$. Then $u\equiv C$; decay forces $C=0$, contradicting $u(0)\ge\varphi_{A,R}(0)=AR^2>0$.

**Case $s=1/2$.** Lemma 2.2 gives
$$
u(x)=C-\frac{M}{\pi}\log|x|+o(1)
\qquad(|x|\to\infty).
\tag{5.2}
$$
If $M>0$, $u(x)\to-\infty$, contradicting $u\to0$ and $u\ge0$. If $M=0$, then $\mu=0$ and $u\equiv C$; decay again forces $u\equiv0$, impossible at $x=0$. $\square$

### Corollary 5.2 (sharp existence threshold)

For the compactly supported obstacle $\varphi_{A,R}=A(R^2-x^2)_+$ on $\mathbb R$:

- for every $0<s<1/2$, an explicit decaying complementarity solution exists, with contact radius $R\sqrt{1-2s}$ (Theorem 4.1);
- for every $1/2\le s<1$, no decaying complementarity solution with finite nonnegative compactly supported source exists (Theorem 5.1).

Thus $s=1/2$ is sharp. In potential-theoretic terms this is the one-dimensional critical exponent at which the symmetric $2s$-stable kernel changes from decaying ($2s-1<0$) to growing ($2s-1>0$), with the logarithmic resonance at $2s=1$.

### Remark 5.3 (role of the decay condition)

The decay condition in (1.4) is essential. On the whole line, without a condition at infinity, the constant function $u\equiv AR^2$ satisfies $u\ge\varphi_{A,R}$ and $(-\Delta)^s u=0$; the measure $\mu=0$ is supported vacuously in $\{u=\varphi_{A,R}\}=\{0\}$. Thus decay selects the nontrivial potential-theoretic solution and excludes constant supersolutions.

---

## 6. Computational verification

The script `verify_obstacle.py` performs:

1. high-precision sign checks for $c_s$ and of the critical logarithmic limit;
2. a SymPy derivation of the second Sonine moment (3.3);
3. 45-digit numerical quadrature of (4.2) for $s=0.20,0.35,0.45$ and for the rescaled case $(s,R,A)=(0.30,2,1.7)$, checking interior equality and strict exterior positivity;
4. positivity and endpoint vanishing of $\rho$;
5. tail asymptotics against $c_s\mu(\mathbb R)|x|^{2s-1}$.

Representative output (see `verification_output.txt` for the full log):

- symbolic difference in (3.3): $0$;
- for $(s,R,A)=(0.20,1,1)$, $a=0.774596669241$, maximum interior error $1.97\times10^{-20}$, minimum exterior gap on sampled points $0.05447344894$;
- for $(s,R,A)=(0.45,1,1)$, $a=0.316227766017$, maximum interior error $<10^{-44}$, minimum exterior gap $0.08653844991$;
- at $s=0.3$, $x=100$, $u(x)/(c_s\mu(\mathbb R)x^{2s-1})=1.00000254549$;
- at $s=0.5$, $G_s(2)-G_s(3)\to-\frac1\pi\log(2/3)$ as $s\uparrow1/2$.

---

## 7. Open points

1. **Global uniqueness for $0<s<1/2$.** Theorem 4.1 gives an explicit decaying solution. We did not prove that it is the unique decaying complementarity solution among arbitrary, possibly non-single-interval contact sets; Proposition 4.3 proves rigidity only within the quadratic Sonine density family.
2. **Higher-order power obstacles.** For $\varphi=A(R^2-x^2)_+^p$, $p>0$, $p\ne1$, the free-boundary radius and source density will involve higher hypergeometric moments; it is open here whether a similarly elementary formula and sharp $s$-threshold exist.
3. **Higher dimensions.** In $\mathbb R^n$, the decaying Riesz kernel $|x|^{2s-n}$ is positive only for $0<s<n/2$. The analogue of Theorems 4.1 and 5.1 for balls, with exact contact radius for a quadratic obstacle and sharp threshold at $s=n/2$, would require the ball Sonine/Boggio identities and is not established here.
4. **Non-decaying solutions at $s\ge1/2$.** With prescribed subquadratic or quadratic growth at infinity, the inverse kernel sign can be compensated by homogeneous terms; a complete classification of contact topologies and free-boundary thresholds in those growth classes remains open.
5. **Critical $s=1/2$ with noncompact source.** Theorem 5.1 assumes a finite compactly supported source. Solutions with unbounded contact sets or infinite contact measures are outside its scope.
