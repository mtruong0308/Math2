# Fractional Calculus and Li-type Criteria for the Riemann \(\xi\)-Function: Exact Identities, Sharp Order Obstructions, and Finite-Data No-Go Theorems

**Scope and status.** This report studies what fractional-order operations do, and do not do, in connection with Li coefficients and Jensen/Laguerre–Pólya criteria for the Riemann \(\xi\)-function. The Riemann Hypothesis (RH) is an open hypothesis throughout. No proof of RH is claimed. Some theorems are equivalences with explicit, currently unverified, sufficient conditions; others are no-go results showing that natural fractional reformulations or finite positivity tests cannot suffice.

All variables below are dimensionless; no physical units enter. Fractional operators act on one-variable real functions of a dimensionless positive argument. Complex powers use the principal branch
\[
z^\alpha=\exp(\alpha\Log z),\qquad -\pi<\arg z<\pi,
\]
except where an integer power is explicitly used. Function spaces are stated locally: Taylor expansions are inside the disk of convergence; fractional derivatives are taken on \((0,\infty)\) for functions analytic at \(0\), or on \((0,1)\) after continuation. No \(L^p\) extension is asserted.

---

## 1. Definitions and basic conventions

Let
\[
\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s).
\]
Then \(\xi\) is entire of order one, \(\xi(1-s)=\xi(s)\), \(\xi(0)=\xi(1)=\frac12\), and all zeros of \(\xi\) are nontrivial zeta zeros \(\rho=\beta+i\gamma\), \(0<\beta<1\). Hadamard's product, in symmetric ordering, is
\[
\xi(s)=\xi(0)\prod_\rho\left(1-\frac{s}{\rho}\right).
\tag{1.1}
\]
The zero set is invariant under \(\rho\mapsto\bar\rho\) and under \(\rho\mapsto1-\rho\).

Put
\[
x_\rho:=1-\frac1\rho=\frac{\rho-1}{\rho}.
\tag{1.2}
\]
Then \(|x_\rho|<1\) if and only if \(\beta>\frac12\), \(|x_\rho|=1\) if \(\beta=\frac12\), and \(|x_\rho|>1\) if \(\beta<\frac12\). Also
\[
x_{1-\rho}=\frac1{x_\rho}.
\tag{1.3}
\]
Because \(\xi\) has no real zeros in \((0,1]\), no \(x_\rho\) lies on \((-\infty,0]\); hence the principal power \(x_\rho^\alpha\) is well defined for every real \(\alpha>0\).

For a function analytic near \(0\), the left-sided Riemann–Liouville (RL) integral and derivative of order \(\alpha>0\) are
\[
I_{0+}^{\alpha}f(x)=\frac1{\Gamma(\alpha)}\int_0^x (x-t)^{\alpha-1}f(t)\,dt,
\tag{1.4}
\]
\[
D_{0+}^{\alpha}f(x)=\frac{d^m}{dx^m}I_{0+}^{m-\alpha}f(x),
\qquad m=\lceil\alpha\rceil,
\tag{1.5}
\]
with ordinary derivatives when \(\alpha\in\mathbb N\). The Caputo derivative is
\[
{}^{C}D_{0+}^{\alpha}f(x)=I_{0+}^{m-\alpha}f^{(m)}(x).
\tag{1.6}
\]
For \(0<\alpha<1\) and \(f(0)=0\), the two derivatives coincide. Standard monomial formulas, valid for \(x>0\) and away from integer degeneracies, are
\[
D_{0+}^{\alpha}x^n
=\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},
\qquad {}^{C}D_{0+}^{\alpha}x^n
=\begin{cases}
0,&n<m,\\[2mm]
\displaystyle \frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},&n\ge m.
\end{cases}
\tag{1.7}
\]
They follow directly from (1.4)–(1.6); the first formula extends to integer \(\alpha\) by taking limits (with a zero coefficient when a Gamma denominator has a pole).

---

## 2. The Li generating function and a self-contained Keiper–Li proof

### Definition 2.1 (Li generator and Li coefficients)
For \(z\) near \(0\), define
\[
\Lambda(z):=\log\!\left(\frac{\xi\!\left(\frac1{1-z}\right)}{\xi(1)}\right),
\tag{2.1}
\]
where the logarithm is the branch vanishing at \(z=0\) (indeed \(\xi(1)=\xi(0)\)). Define real numbers \(\lambda_n\) by
\[
\Lambda(z)=\sum_{n=1}^{\infty}\frac{\lambda_n}{n}z^n
\tag{2.2}
\]
in a neighbourhood of \(0\).

### Proposition 2.2 (Exact generating identity and zero-sum formula)
In symmetric zero ordering,
\[
\Lambda(z)=\sum_\rho\left[\log(1-x_\rho z)-\log(1-z)\right],
\tag{2.3}
\]
and consequently
\[
\lambda_n=\sum_\rho(1-x_\rho^n),\qquad n\ge1,
\tag{2.4}
\]
with convergence understood by grouping conjugate and functional-equation pairs. In particular all \(\lambda_n\) are real.

**Proof.** Set \(s=1/(1-z)\). Then \(z/(1-z)=s-1\), and
\[
1-x_\rho z=1-z+\frac z\rho=(1-z)\left(1+\frac{z}{\rho(1-z)}\right)
=(1-z)\left(1-\frac{1-s}{\rho}\right).
\]
Multiplying in symmetric ordering and using (1.1) gives
\[
\prod_\rho\frac{1-x_\rho z}{1-z}
=\frac{\xi(1-s)}{\xi(0)}=\frac{\xi(s)}{\xi(0)},
\]
because \(\xi(1-s)=\xi(s)\). Taking the logarithm at \(z=0\) proves (2.3). Expanding for \(|z|\) sufficiently small,
\[
\log(1-x_\rho z)-\log(1-z)
=\sum_{n\ge1}\frac{1-x_\rho^n}{n}z^n,
\]
so (2.4) follows by comparison with (2.2). Conjugate pairs give real coefficients. \(\square\)

### Proposition 2.3 (Radius and critical line)
Let \(R\) be the radius of convergence of the series (2.2). Then
\[
R=\min\left(1,\ \inf_{\Re\rho>1/2}|x_\rho|\right).
\tag{2.5}
\]
In particular,
\[
R=1\quad\Longleftrightarrow\quad\text{there is no zero with }\Re\rho>\frac12.
\tag{2.6}
\]

**Proof.** The singularities of \(\Lambda\) in \(|z|\le1\) can occur only where \(1/(1-z)=\rho\), that is \(z=x_\rho\), or at the boundary point \(z=1\). By (1.3), the set \(\{x_\rho\}\) is invariant under reciprocal, so zeros with \(\beta<1/2\) map to points of modulus \(>1\) and their reciprocal partners with \(\beta>1/2\) map to points of modulus \(<1\). At \(z=1\), \(s=1/(1-z)\to\infty\) and \(|\log\xi(s)|\) is unbounded; hence \(z=1\) is a singularity. Thus the nearest singularities give (2.5). If a zero with \(\beta>1/2\) exists, its partner \(1-\rho\) has real part \(<1/2\), so absence of \(\beta>1/2\) forces \(\beta=1/2\) for all zeros. \(\square\)

### Theorem 2.4 (Keiper–Li criterion)
For all \(n\ge1\), \(\lambda_n\in\mathbb R\), and
\[
\boxed{\ \text{RH}\quad\Longleftrightarrow\quad \lambda_n\ge0\ \text{for every }n\ge1.\ }
\tag{2.7}
\]

**Proof.**
\((\Rightarrow)\) Assume RH. Then \(\rho=\frac12+i\gamma\) and \(|x_\rho|=1\), so \(x_{\bar\rho}=\bar x_\rho\) and \(x_\rho\) has modulus one. Pairing conjugate zeros gives
\[
(1-x_\rho^n)+(1-\bar{x}_\rho^n)=2-2\Re(x_\rho^n)\ge0.
\]
The symmetric sum equals \(\lambda_n\) by Proposition 2.2, so \(\lambda_n\ge0\).

\((\Leftarrow)\) Assume \(\lambda_n\ge0\) for all \(n\ge1\). Let \(c_n:=\lambda_n/n\ge0\). By Pringsheim's theorem for power series with nonnegative coefficients, if the radius \(R\) in (2.2) is finite then \(z=R\) is a singular point of \(\Lambda\). Suppose \(R<1\). Then \(s_R:=1/(1-R)>1\) is real. For \(s>1\), every factor in
\[
\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)
\]
is positive and finite; hence \(\Lambda(z)=\log[\xi(1/(1-z))/\xi(0)]\) is analytic at \(z=R\in(0,1)\), a contradiction. Thus \(R\ge1\). If some zero had \(\Re\rho>\frac12\), then \(|x_\rho|<1\) and \(z=x_\rho\) would be a singularity of \(\Lambda\) with modulus \(<1\), again contradicting \(R\ge1\). By functional symmetry there is also no zero with \(\Re\rho<\frac12\). Hence all zeros lie on \(\Re s=\frac12\), which is RH. \(\square\)

### Proposition 2.5 (First Li coefficient)
Unconditionally,
\[
\lambda_1=\frac{\xi'(1)}{\xi(1)}
=1+\frac{\gamma}{2}-\frac12\log(4\pi).
\tag{2.8}
\]
Numerically \(\lambda_1=0.0230957089661\ldots>0\).

**Proof.** From (1.1), \(\xi'/\xi(1)=\sum_\rho(1-\rho)^{-1}\). Since the zero set is invariant under \(\rho\mapsto1-\rho\), this equals \(\sum_\rho\rho^{-1}=\lambda_1\). On the other hand, logarithmic differentiation of the defining product formula for \(\xi\) gives
\[
\frac{\xi'}{\xi}(s)=\frac1s+\frac1{s-1}-\frac12\log\pi
+\frac12\psi\!\left(\frac s2\right)+\frac{\zeta'(s)}{\zeta(s)}.
\]
Using \(\zeta(s)=(s-1)^{-1}+\gamma+O(s-1)\), one has \(\zeta'/\zeta(s)=-(s-1)^{-1}+\gamma+O(s-1)\). Letting \(s\to1\) and using \(\psi(1/2)=-\gamma-2\log2\) gives (2.8). Positivity follows from the displayed numerical value (equivalently from standard certified bounds \(0.5772<\gamma<0.5773\) and \(2.531<\log(4\pi)<2.532\)). \(\square\)

---

## 3. Fractional-order Li coefficients and an exact fractional integral identity

### Definition 3.1 (Real-order Li function)
For fixed real \(\alpha>0\), define
\[
\lambda(\alpha):=\sum_\rho\left(1-x_\rho^\alpha\right),
\tag{3.1}
\]
grouped into quartets \(\{\rho,\bar\rho,1-\rho,1-\bar\rho\}\) off the critical line, or conjugate pairs on it, and using principal powers. Then \(\lambda(n)=\lambda_n\) for every integer \(n\ge1\).

The grouping is needed only to make the convergence transparent. Indeed, writing \(x_\rho=r_\rho e^{i\theta_\rho}=e^{-a_\rho}e^{i\theta_\rho}\) for a pair \(x_\rho,\bar x_\rho,x_\rho^{-1},\bar x_\rho^{-1}\), the quartet contribution is
\[
4\left[1-\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)\right],
\tag{3.2}
\]
while under RH (\(a_\rho=0\)) a conjugate pair contributes
\[
2\left[1-\cos(\alpha\theta_\rho)\right]\ge0.
\tag{3.3}
\]
For large \(|\gamma|\), the elementary expansion
\[
x_\rho=1-\frac1\rho
=1-\frac{\beta}{\beta^2+\gamma^2}+i\frac{\gamma}{\beta^2+\gamma^2}
=1+O(|\gamma|^{-1})
\tag{3.1a}
\]
and
\[
|x_\rho|^2=\frac{(\beta-1)^2+\gamma^2}{\beta^2+\gamma^2}
=1+\frac{1-2\beta}{\beta^2+\gamma^2}=1+O(\gamma^{-2})
\tag{3.1b}
\]
give
\[
a_\rho=-\log|x_\rho|=O(\gamma^{-2}),\qquad
\theta_\rho=\arg x_\rho=\Im\log x_\rho=O(|\gamma|^{-1}).
\tag{3.1c}
\]
Since \(N(T)=O(T\log T)\), the grouped series converges absolutely for fixed \(\alpha>0\):
\[
\sum_{|\gamma|\le T}\text{(paired contributions)}
\quad\text{converges by}\quad \int^\infty\frac{\log T}{T^2}\,dT<\infty.
\tag{3.4}
\]

### Theorem 3.2 (Fractional resolvent representation, \(0<\alpha<1\))
For every \(0<\alpha<1\),
\[
\boxed{\
\lambda(\alpha)=
-\frac{\sin(\pi\alpha)}{\pi}
\int_0^1 (1-u)^{\alpha}u^{-\alpha}\frac{\xi'(u)}{\xi(u)}\,du.
\ }
\tag{3.5}
\]
The integral converges absolutely at both endpoints.

**Proof.** For \(z\notin(-\infty,0]\) and \(0<\alpha<1\), the Stieltjes representation
\[
z^\alpha=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty\frac{z}{z+t}\,t^{\alpha-1}\,dt
\tag{3.6}
\]
holds with the principal branch. Applying it to \(z\) and to \(1\) and subtracting gives
\[
1-z^\alpha=\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty\frac{t(1-z)}{(1+t)(t+z)}\,t^{\alpha-1}\,dt.
\tag{3.7}
\]
Put \(z=x_\rho=1-1/\rho\). Then \(1-z=1/\rho\) and \(t+z=((1+t)\rho-1)/\rho\), so
\[
(1-x_\rho^\alpha)=\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty \frac{t^\alpha}{1+t}\frac{dt}{(1+t)\rho-1}.
\tag{3.8}
\]
Sum over a symmetric finite set of zeros and let the cutoff tend to infinity. Since
\[
\sum_\rho\frac1{(1+t)\rho-1}
=\frac1{1+t}\sum_\rho\frac1{\rho-w(t)},\qquad w(t):=\frac1{1+t},
\]
and since Hadamard's partial fractions give \(\sum_\rho(\rho-w)^{-1}=-\xi'(w)/\xi(w)\) away from the zeros, one obtains
\[
\lambda(\alpha)
=-\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty\frac{t^\alpha}{(1+t)^2}
\frac{\xi'}{\xi}\!\left(\frac1{1+t}\right)\,dt.
\tag{3.9}
\]
The change of variables \(u=1/(1+t)\) transforms (3.9) into (3.5): indeed \(t=(1-u)/u\), \(dt=-du/u^2\), and
\[
\frac{t^\alpha}{(1+t)^2}\,dt
=-(1-u)^\alpha u^{-\alpha}\,du.
\]
The endpoint \(u=0\) is protected by \(u^{-\alpha}\) (integrable because \(\alpha<1\)) and the boundedness of \(\xi'/\xi\) near \(0\); at \(u=1\), \((1-u)^\alpha\) kills the integrand and \(\xi'/ \xi(1)=\lambda_1\) is finite. Interchanging the zero sum and the integral is justified by applying (3.8) to the finite symmetric partial products \(\prod_{|\Im\rho|\le T}(1-s/\rho)\), using normal convergence of logarithmic derivatives on compact subsets of \((0,1)\), and then dominated convergence with the above endpoint integrability. \(\square\)

### Corollary 3.3 (RH and positive real orders)
If RH holds, then \(\lambda(\alpha)\in\mathbb R\) and
\[
\lambda(\alpha)=\sum_{\text{conjugate pairs}}2\left[1-\cos(\alpha\theta_\rho)\right]\ge0
\qquad\text{for every }\alpha>0.
\tag{3.10}
\]
Conversely, if \(\lambda(\alpha)\ge0\) for every real \(\alpha>0\), then taking \(\alpha=n\in\mathbb N\) gives \(\lambda_n\ge0\) for all \(n\), hence RH by Theorem 2.4. Thus
\[
\boxed{\ \text{RH}\iff \lambda(\alpha)\ge0\ \text{for all real }\alpha>0.\ }
\tag{3.11}
\]
However, the continuum of fractional orders in (3.11) contributes no logical strengthening over the integer subset: (3.11) follows from the Keiper–Li theorem because it contains all integers. Section 4 shows that restricting \(\alpha\) to any bounded range changes this completely.

---

## 4. Sharp order obstruction: bounded fractional orders and finite Li data cannot certify RH

The next construction is a finite symmetric zero model. Let \(\mathcal Z\) be a finite set of complex numbers invariant under conjugation and \(\rho\mapsto1-\rho\), with \(0\notin\mathcal Z\), and define
\[
P_{\mathcal Z}(s)=\prod_{\rho\in\mathcal Z}\left(1-\frac{s}{\rho}\right).
\tag{4.1}
\]
For our quartets, \(\prod_{\rho\in\mathcal Z}x_\rho=1\), so \(P_{\mathcal Z}(0)=P_{\mathcal Z}(1)\) and \(P_{\mathcal Z}(1-s)=P_{\mathcal Z}(s)\). Thus \(P_{\mathcal Z}\) is an admissible finite analogue of \(\xi\): real coefficients, entire, symmetric under \(s\mapsto1-s\), with the prescribed zeros. Its generalized Li values are, by definition of the finite zero sum,
\[
\lambda_{\mathcal Z}(\alpha)=\sum_{\rho\in\mathcal Z}(1-x_\rho^\alpha).
\tag{4.2}
\]
For integers this agrees with the Taylor coefficients of \(\log[P_{\mathcal Z}(1/(1-z))/P_{\mathcal Z}(0)]\).

### Theorem 4.1 (A quartet invisible to every order in a bounded range)
Fix any integer \(N\ge64\), and put
\[
\theta=\frac{2\pi}{N},\qquad a=\theta^4,\qquad r=e^{-a},
\qquad x=r e^{i\theta},
\qquad \rho=\frac1{1-x}.
\tag{4.3}
\]
Let \(\mathcal Z_N=\{\rho,\bar\rho,1-\rho,1-\bar\rho\}\). Then:

1. \(\frac12<\Re\rho<1\) and \(\Im\rho>0\); in particular \(\mathcal Z_N\) is off the critical line.
2. For every real \(\alpha\) with \(0<\alpha\le N-1\),
   \[
   \lambda_{\mathcal Z_N}(\alpha)
   =4\left[1-\cosh(\alpha a)\cos(\alpha\theta)\right]>0.
   \tag{4.4}
   \]
3. At \(\alpha=N\),
   \[
   \lambda_{\mathcal Z_N}(N)
   =4\left[1-\cosh(Na)\right]<0.
   \tag{4.5}
   \]
   Consequently \(\lambda_{\mathcal Z_N}(n)>0\) for \(n=1,\dots,N-1\) and \(\lambda_{\mathcal Z_N}(N)<0\).

**Proof.**
(1) Write \(r=e^{-a}\). Since
\[
\Re\frac1{1-x}=\frac{1-r\cos\theta}{|1-x|^2},
\]
the inequality \(\Re\rho>\frac12\) is equivalent to
\[
2(1-r\cos\theta)>1-2r\cos\theta+r^2\iff 1>r^2,
\]
which holds. The inequality \(\Re\rho<1\) is equivalent to
\[
1-r\cos\theta<1-2r\cos\theta+r^2\iff r>\cos\theta.
\]
For \(\theta<0.1\), \(1-\cos\theta>0.49\,\theta^2\), while \(a=\theta^4<\theta^2/4\); hence \(r=e^{-a}>1-a>\cos\theta\). Finally, \(\Im\rho=r\sin\theta/|1-x|^2>0\).

(2) By (1.3), the four values \(x_\sigma\) for \(\sigma\in\mathcal Z_N\) are
\[
r e^{i\theta},\quad r e^{-i\theta},\quad r^{-1}e^{-i\theta},\quad r^{-1}e^{i\theta}.
\]
Therefore, for every real \(\alpha\),
\[
\sum_{\sigma\in\mathcal Z_N}x_\sigma^\alpha
=(r^\alpha+r^{-\alpha})\,2\cos(\alpha\theta)
=2\cosh(\alpha a)\cdot2\cos(\alpha\theta),
\]
and (3.2) follows.

It remains to prove \(\cosh(\alpha a)\cos(\alpha\theta)<1\) for \(0<\alpha\le N-1\). Set \(x_0=\alpha\theta\) and \(y=\alpha a\). Since \(a=\theta^4\),
\[
y=\frac{x_0}{\theta}\theta^4=x_0\theta^3,\qquad 0<x_0\le (N-1)\theta=2\pi-\theta.
\]
Because \(\theta=2\pi/N\le\pi/32<0.1\), we have \(0<y<2\pi\theta^3<1\), and hence
\[
\cosh y-1\le y^2.
\tag{4.6}
\]
If \(\cos x_0\le0\), then \(\cosh y\cos x_0\le0<1\). Suppose \(\cos x_0>0\). It is enough to prove \(\cosh y-1<1-\cos x_0\).

If \(0<x_0\le\pi\), then \(1-\cos x_0=2\sin^2(x_0/2)\ge 2x_0^2/\pi^2\), while
\[
y^2=x_0^2\theta^6\le \frac{2}{\pi^2}x_0^2
\]
because \(\theta^6<10^{-6}<2/\pi^2\).

If \(\pi<x_0\le 2\pi-\theta\), put \(d=2\pi-x_0\ge\theta\) and \(d\le\pi\). Then
\[
1-\cos x_0=1-\cos d\ge\frac{2d^2}{\pi^2}\ge\frac{2\theta^2}{\pi^2},
\]
whereas
\[
y^2\le(2\pi\theta^3)^2=4\pi^2\theta^6.
\]
The inequality \(4\pi^2\theta^6<2\theta^2/\pi^2\) is equivalent to \(2\pi^4\theta^4<1\), which holds with \(\theta<0.1\) (indeed \(2\pi^4 10^{-4}<0.02\)). Thus in all cases \(\cosh y-1<1-\cos x_0\), and (4.4) holds.

(3) At \(\alpha=N\), \(N\theta=2\pi\) and \(Na=N\theta^4=2\pi\theta^3>0\). Hence \(\cos(N\theta)=1\) and \(\cosh(Na)>1\), giving (4.5). \(\square\)

### Corollary 4.2 (Finite fractional-order tests cannot imply RH)
For any finite set \(\{\alpha_1,\dots,\alpha_M\}\subset(0,\infty)\), choose \(N\ge64\) with \(N-1>\max_j\alpha_j\). Then the symmetric off-critical finite model \(\mathcal Z_N\) satisfies
\[
\lambda_{\mathcal Z_N}(\alpha_j)>0\quad(j=1,\dots,M),
\qquad\text{but}\qquad
\lambda_{\mathcal Z_N}(N)<0.
\tag{4.7}
\]
The same holds if positivity is required for all \(\alpha\) in any bounded interval \((0,A]\): choose \(N>A+1\). In particular, positivity of \(\lambda(\alpha)\) for all \(0<\alpha\le1\), or for any bounded range of real orders, is strictly weaker than RH.

### Corollary 4.3 (No finite initial Li test)
For every integer \(N\ge64\) there is a symmetric entire polynomial model with off-critical zeros such that
\[
\lambda_1>0,\dots,\lambda_{N-1}>0,\qquad \lambda_N<0.
\tag{4.8}
\]
Thus no finite number of initial inequalities \(\lambda_1\ge0,\dots,\lambda_{J}\ge0\) is equivalent to RH in the class of symmetric entire functions of the same Li type.

**Remark 4.4.** These are no-go results for criteria, not counterexamples to RH for the actual \(\xi\)-function. Theorem 4.1 shows why any proof must exploit infinitely many orders or additional arithmetic structure of \(\xi\) beyond the finite Li product. It does not show that the actual \(\xi\)-function violates any \(\lambda_n\ge0\).

---

## 5. Fractional derivatives of \(\Lambda\): sign preservation and sharp failures

Because \(\Lambda(z)=\sum_{n\ge1}(\lambda_n/n)z^n\), termwise fractional differentiation near \(0\) is legitimate inside the disk of convergence. For \(\alpha>0\) noninteger and \(x>0\) sufficiently small,
\[
D_{0+}^{\alpha}\Lambda(x)
=\sum_{n=1}^{\infty}\frac{\lambda_n}{n}
\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha},
\tag{5.1}
\]
and, with \(m=\lceil\alpha\rceil\),
\[
{}^{C}D_{0+}^{\alpha}\Lambda(x)
=\sum_{n=m}^{\infty}\frac{\lambda_n}{n}
\frac{\Gamma(n+1)}{\Gamma(n+1-\alpha)}x^{n-\alpha}.
\tag{5.2}
\]
The multipliers grow only polynomially in \(n\), so convergence at fixed \(x\) below the radius is preserved.

### Theorem 5.1 (One-sided sign preservation under RH and its RL threshold)
Assume RH. Then:

1. For **every** \(\alpha>0\), the Caputo derivative satisfies
   \[
   {}^{C}D_{0+}^{\alpha}\Lambda(x)\ge0
   \qquad (0<x<1).
   \tag{5.3}
   \]
2. The Riemann–Liouville derivative satisfies
   \[
   D_{0+}^{\alpha}\Lambda(x)\ge0\qquad(0<x<1)
   \quad\text{for }0<\alpha\le2.
   \tag{5.4}
   \]
3. For \(2<\alpha<3\), the Riemann–Liouville derivative has the opposite sign near the origin:
   \[
   D_{0+}^{\alpha}\Lambda(x)\longrightarrow-\infty
   \qquad(x\downarrow0).
   \tag{5.5}
   \]
   Hence positivity of the RL derivative fails under RH throughout this interval.

**Proof.** Under RH, \(\lambda_n\ge0\) by Theorem 2.4 and the radius is \(1\) by Proposition 2.3. At \(0<x<1\), all series converge absolutely even after multiplication by any polynomial in \(n\).

For the Caputo formula (5.2), the index satisfies \(n\ge m=\lceil\alpha\rceil\), so
\[
n+1-\alpha\ge m+1-\alpha>1>0.
\]
Thus every Gamma denominator is positive, every coefficient is nonnegative, and (5.3) follows.

For the RL formula (5.1), if \(0<\alpha<2\), then \(n+1-\alpha\ge2-\alpha>0\) for all \(n\ge1\), so every multiplier is positive and (5.4) holds. At \(\alpha=2\), the \(n=1\) multiplier vanishes and all remaining multipliers are positive.

If \(2<\alpha<3\), then \(2-\alpha\in(-1,0)\), so \(\Gamma(2-\alpha)<0\). The \(n=1\) term in (5.1) is
\[
\lambda_1\,\Gamma(2)/\Gamma(2-\alpha)\,x^{1-\alpha}
=\frac{\lambda_1}{\Gamma(2-\alpha)}x^{1-\alpha}.
\]
Because \(1-\alpha<0\) and \(\lambda_1>0\) (Proposition 2.5), this term tends to \(-\infty\). The remaining terms are bounded by a constant times \(x^{2-\alpha}=o(x^{1-\alpha})\) as \(x\downarrow0\), so (5.5) follows. \(\square\)

### Counterexample 5.2 (Local fractional positivity does not recover coefficient signs)
The converse of (5.3) or (5.4) is false. Fix \(0<\alpha<1\) and \(\varepsilon>0\), and set
\[
f_\varepsilon(x)=x-\varepsilon x^2.
\]
Then
\[
{}^{C}D_{0+}^{\alpha}f_\varepsilon(x)
=D_{0+}^{\alpha}f_\varepsilon(x)
=\frac{x^{1-\alpha}}{\Gamma(2-\alpha)}
-\frac{2\varepsilon\,x^{2-\alpha}}{\Gamma(3-\alpha)}.
\tag{5.6}
\]
Choosing \(0<\varepsilon<(2-\alpha)/2\) makes (5.6) nonnegative on all of \((0,1)\), while the coefficient of \(x^2\) is \(-\varepsilon<0\). Thus nonnegativity of a fractional derivative on a finite interval does not force all Taylor coefficients to be nonnegative. In particular it cannot by itself replace the infinite Keiper–Li condition. The finite off-critical quartet of Theorem 4.1 gives the same obstruction within the symmetric zero class.

---

## 6. Complete monotonicity of the Li generator: an exact Laplace–Stieltjes criterion

Put
\[
g(t):=\Lambda(e^{-t}),\qquad t>0.
\tag{6.1}
\]
Since \(\Lambda(z)=\sum_{n\ge1}(\lambda_n/n)z^n\),
\[
g(t)=\sum_{n=1}^{\infty}\frac{\lambda_n}{n}e^{-nt}
\tag{6.2}
\]
whenever \(e^{-t}\) lies in the disk of convergence. Recall that \(g\) is **completely monotone** on an interval \(J\subset(0,\infty)\) if \(g\in C^\infty(J)\) and
\[
(-1)^k g^{(k)}(t)\ge0\qquad(t\in J,\ k=0,1,2,\dots).
\tag{6.3}
\]

### Lemma 6.1 (Discrete spectrum rigidity of completely monotone Dirichlet series)
Suppose
\[
h(y)=\sum_{n=1}^{\infty}a_n e^{-ny}
\]
converges absolutely at \(y=0\) (so \(\sum_{n\ge1}|a_n|<\infty\)), where \(a_n\in\mathbb R\). If \(h\) is completely monotone on \((0,\infty)\), then \(a_n\ge0\) for every \(n\ge1\).

**Proof.** By Bernstein's theorem, there is a unique positive Borel measure \(\mu\) on \([0,\infty)\) such that
\[
h(y)=\int_{[0,\infty)}e^{-yx}\,d\mu(x)\qquad(y>0).
\tag{6.4}
\]
Because \(h(y)\to\sum a_n\in\mathbb R\) as \(y\downarrow0\), monotone convergence shows that \(\mu([0,\infty))<\infty\). Let
\[
G(z)=\sum_{n=1}^{\infty}a_n e^{-nz},\qquad
F(z)=\int_{[0,\infty)}e^{-zx}\,d\mu(x)
\quad(\Re z>0).
\tag{6.5}
\]
The series for \(G\) converges uniformly for \(\Re z\ge0\), and \(F\) is continuous on \(\Re z\ge0\) by dominated convergence. The two functions agree for real \(z>0\) by (6.4), hence by analytic continuation they agree for \(\Re z>0\), and by boundary continuity for all \(z=i\tau\), \(\tau\in\mathbb R\):
\[
\int_{[0,\infty)}e^{-i\tau x}\,d\mu(x)
=G(i\tau)=\sum_{n=1}^{\infty}a_n e^{-in\tau}.
\tag{6.6}
\]
The right side is \(2\pi\)-periodic in \(\tau\). Therefore the Fourier transform of the finite measure
\[
\eta:=(e^{-2\pi i x}-1)\mu
\]
vanishes identically, because
\[
\widehat{\eta}(\tau)=\widehat{\mu}(\tau+2\pi)-\widehat{\mu}(\tau)=0.
\]
By injectivity of the Fourier transform of finite measures, \(\eta=0\), so \(\mu\) is supported on the set where \(e^{-2\pi ix}=1\), namely on \(\mathbb Z_{\ge0}\). Write \(\mu=\sum_{m=0}^{\infty}p_m\delta_m\), \(p_m\ge0\). Comparing Fourier coefficients in
\[
\sum_{m=0}^{\infty}p_m e^{-im\tau}
=\sum_{n=1}^{\infty}a_n e^{-in\tau}
\]
gives \(p_n=a_n\) for \(n\ge1\) and \(p_0=0\). Hence \(a_n\ge0\). \(\square\)

### Theorem 6.2 (Complete monotonicity criterion for RH)
Let \(g(t)=\Lambda(e^{-t})\). Then the following are equivalent:

1. RH holds.
2. \(g\) is completely monotone on \((0,\infty)\).
3. \(g\) is completely monotone on some tail \((T,\infty)\), \(T>0\).

**Proof.**
\((1)\Rightarrow(2)\). Assume RH. By Theorem 2.4, \(\lambda_n\ge0\); by Proposition 2.3 the radius is \(1\), so for every fixed \(t>0\), \(e^{-t}<1\) and the series (6.2) together with all its termwise derivatives converges absolutely (use \(\limsup |\lambda_n|^{1/n}\le1\) and choose \(\rho\) with \(e^{-t}<\rho<1\)). For \(k\ge1\),
\[
(-1)^k g^{(k)}(t)
=\sum_{n=1}^{\infty}\lambda_n n^{k-1}e^{-nt}\ge0,
\tag{6.7}
\]
and \(g(t)\ge0\) for \(k=0\). Thus \(g\) is completely monotone on all of \((0,\infty)\).

\((2)\Rightarrow(3)\) is immediate.

\((3)\Rightarrow(1)\). Assume \(g\) is completely monotone on \((T,\infty)\). Let \(R>0\) be the radius of \(\Lambda\). Choose \(T_1>\max(T,-\log R)\). Then the series (6.2) converges absolutely at \(t=T_1\). Set
\[
a_n:=\frac{\lambda_n}{n}e^{-nT_1},\qquad h(y):=g(T_1+y).
\]
Then \(h(y)=\sum_{n\ge1}a_n e^{-ny}\) for \(y\ge0\) and \(h\) is completely monotone on \((0,\infty)\). Lemma 6.1 yields \(a_n\ge0\), hence \(\lambda_n\ge0\) for all \(n\). Theorem 2.4 now gives RH. \(\square\)

### Remark 6.3 (What this criterion does and does not add)
Theorem 6.2 is an exact Laplace–Stieltjes reformulation. It does not make RH easier: verifying complete monotonicity requires infinitely many derivative inequalities (or positivity of a representing measure whose support is then forced to be integral). In particular, checking finitely many derivatives at finitely many points cannot establish condition (3). The off-critical quartet of Theorem 4.1 has signed \(\lambda_n\) and therefore its \(g\) cannot be completely monotone on any tail, by the lemma; yet any fixed finite collection of its derivative signs at sufficiently large \(t\) is dominated by its positive low-order terms and cannot detect the negative high-order coefficient.

---

## 7. Reciprocal moments of zeros and finite-moment obstructions

Define the symmetric reciprocal zero-power sums
\[
m_k:=\sum_\rho \rho^{-k},\qquad k\ge1,
\tag{7.1}
\]
with \(m_1\) taken in symmetric ordering (so \(m_1=\lambda_1\)). For \(k\ge2\) the sum converges absolutely.

### Proposition 7.1 (Binomial moment identities)
For every \(n\ge1\),
\[
\lambda_n=\sum_{k=1}^{n}(-1)^{k+1}\binom{n}{k}m_k,
\tag{7.2}
\]
and conversely
\[
m_n=(-1)^{n+1}\sum_{k=1}^{n}(-1)^{n-k}\binom{n}{k}\lambda_k.
\tag{7.3}
\]
Thus \(\lambda_1,\dots,\lambda_N\) and \(m_1,\dots,m_N\) carry exactly the same information.

**Proof.** Since \(x_\rho=1-\rho^{-1}\), the finite binomial expansion
\[
1-(1-\rho^{-1})^n
=\sum_{k=1}^{n}(-1)^{k+1}\binom{n}{k}\rho^{-k}
\]
gives (7.2) after symmetric summation. The transformation is the invertible binomial transform: putting \(b_k=(-1)^{k+1}m_k\), (7.2) reads \(\lambda_n=\sum_{k\le n}\binom{n}{k}b_k\), whose inverse is \(b_n=\sum_{k\le n}(-1)^{n-k}\binom{n}{k}\lambda_k\), which is (7.3). \(\square\)

### Corollary 7.2 (Finite reciprocal moments can be changed arbitrarily little by an off-critical quartet)
Fix \(J\ge1\). For the quartet \(\mathcal Z_N\) of Theorem 4.1, as \(N\to\infty\),
\[
\max_{1\le j\le J}\lambda_{\mathcal Z_N}(j)=O(J^2N^{-2})\longrightarrow0,
\tag{7.4}
\]
and therefore, by (7.3), for each fixed \(k\le J\),
\[
|m_k(\mathcal Z_N)|=O_{k}(N^{-2})\longrightarrow0.
\tag{7.5}
\]
Thus adding an off-critical quartet sufficiently far out (large \(N\)) changes any finite collection of reciprocal moments by arbitrarily small amounts. Finite reciprocal-moment data with any nonzero tolerance cannot exclude off-critical zeros. Exact all-order moment information is needed for an equivalence such as Keiper–Li.

**Proof.** For fixed \(j\), Theorem 4.1 gives
\[
\lambda_{\mathcal Z_N}(j)
=4\left[1-\cosh(ja)\cos(j\theta)\right]
=2j^2\theta^2+O(j^2a^2+j^4\theta^4)
\]
as \(N\to\infty\), where \(\theta=2\pi/N\) and \(a=\theta^4\); hence (7.4). Formula (7.3) then gives (7.5). \(\square\)

---

## 8. Fractional differentiation does not preserve real-rootedness: a Jensen/Laguerre–Pólya obstruction

Classical Pólya–Jensen theory reduces RH to hyperbolicity (real-rootedness) of all Jensen polynomials associated with \(\Xi(t)=\xi(\frac12+it)\). A natural hope is that fractional differentiation could propagate or test hyperbolicity. It cannot do so naively, because fractional differentiation of order \(\alpha\notin\mathbb N\) does not preserve real-rootedness, even for a polynomial with positive real roots.

### Counterexample 8.1 (RL half-derivative of a real-rooted cubic acquires nonreal zeros)
Let
\[
p(x)=(x-2)(x-3)(x-4)=x^3-9x^2+26x-24.
\tag{8.1}
\]
It has the three positive real roots \(2,3,4\). By (1.7) for \(\alpha=\frac12\),
\[
D_{0+}^{1/2}p(x)
=\sum_{k=0}^{3}a_k\frac{\Gamma(k+1)}{\Gamma(k+\frac12)}x^{k-1/2}
=x^{-1/2}Q(x),
\tag{8.2}
\]
where
\[
Q(x)=\frac{4}{5\sqrt{\pi}}\left(4x^3-30x^2+65x-30\right).
\tag{8.3}
\]
The discriminant of the cubic \(q(x)=4x^3-30x^2+65x-30\) is
\[
\operatorname{disc}(q)=-8300<0.
\tag{8.4}
\]
Hence \(q\), and therefore \(D_{0+}^{1/2}p\), has one real zero and two nonreal conjugate zeros (numerically \(3.43567\pm0.35562\,i\) and \(0.62865\)). These nonreal zeros lie in the right half-plane, away from the branch cut \((-\infty,0]\), so they are genuine zeros on the principal branch.

Therefore:
- integer differentiation preserves real-rootedness of polynomials (Rolle/Gauss–Lucas), but integer integration need not, even for a suitably chosen integration constant;
- fractional differentiation need not.

Consequently, one cannot infer hyperbolicity of fractional derivatives or fractional Jensen-type sequences from hyperbolicity of the original polynomial without a separate theorem. Counterexample 8.1 is a precise obstruction to overstrong Laguerre–Pólya closure claims under fractional operators.

---

## 9. Numerical verification

The accompanying script `verify_li_fractional.py` and saved output `verify_output.txt` corroborate the identities and counterexamples numerically; they are not used as proofs. The script checks:

1. \(\lambda_1=1+\gamma/2-\frac12\log(4\pi)\approx0.0230957089661\).
2. Formula (3.5) for \(\alpha=0.25,0.5,0.75\), compared with symmetric partial sums over the first 80 conjugate pairs of zeros. The integral values are respectively
   \[
   0.001443663058,\quad 0.005774507220,\quad 0.012992097482,
   \]
   and exceed the corresponding partial zero sums by positive tails of size
   \[
   0.000220594,\quad 0.000882376,\quad 0.001985345,
   \]
   consistent with convergence under RH.
3. The quartet of Theorem 4.1 at \(N=64\): \(\Re\rho=0.5096460\ldots\), all its integer Li values \(\lambda_n\), \(1\le n\le63\), are positive (minimum \(0.01919292\) at \(n=63\)), while \(\lambda_{64}=-7.0695\times10^{-5}<0\). Sample real orders \(\alpha=0.1,0.5,1,10,31.5,63\) are all positive.
4. Counterexample 8.1: symbolic computation gives the cubic \(q\) and discriminant \(-8300\), and numerical roots \(0.62865\) and \(3.43567\pm0.35562 i\).

All numerical evaluations use `mpmath` at 35 decimal digits and `sympy` for exact symbolic algebra. The truth of the general statements rests on the proofs in Sections 2–8.

---

## 10. Open points and honest assessment

1. **RH remains open.** The equivalence criterion \(\lambda_n\ge0\) for all \(n\) (or \(\lambda(\alpha)\ge0\) for all real \(\alpha>0\), or complete monotonicity of \(g\)) has not been verified. Nothing here supplies a proof of RH.

2. **Order sets and sufficiency.** Theorem 4.1 shows that *bounded* sets or intervals of fractional orders cannot replace all integers. It leaves open the finer question of which unbounded sparse sequences \(\{\alpha_j\}\) have the property that positivity of all \(\lambda(\alpha_j)\) forces RH. Any such set must avoid the quartet's negative resonance by being unbounded, but unboundedness alone has not been classified here.

3. **Fractional Jensen/Laguerre–Pólya criteria.** The counterexample in Section 8 refutes unconditional closure of real-rootedness under one RL fractional derivative. Whether some restricted class of positive Jensen polynomials (for example, degree \(\le2\) or functions with specific sign patterns) is preserved under chosen fractional operators is a separate problem not resolved here.

4. **Actual finite data.** The no-go theorems are statements in the class of symmetric zero models. They show that finite Li/fractional positivity data cannot act as an autonomous certificate. Whether one can combine finitely many numerical \(\lambda_n\)'s with rigorous zero-free-region estimates or arithmetic Euler-product bounds to exclude all off-line zeros is a different and very hard question; nothing in the present report claims an effective bound of that sort.

5. **Arithmetic structure.** The product formula and functional equation alone determine the function class in which the obstructions live. The Euler product was used only to assert positivity of \(\xi(s)\) for real \(s>1\) in the Pringsheim argument. A stronger criterion exploiting primes, as opposed to generic symmetric entire products, remains outside this fractional-order framework.

In short, fractional calculus yields exact real-order Li functions and exact fractional integral/complete-monotonicity reformulations, but it does not evade the infinite order structure of the Li criterion; it also has sharp sign failures (RL derivatives above order \(2\)) and finite-data/no-real-root closure obstructions that rule out several tempting shortcuts.

---

## Appendix A. Notation summary

- \(x_\rho=1-1/\rho\), \(\rho\) a nontrivial zeta zero.
- \(\Lambda(z)=\log[\xi(1/(1-z))/\xi(0)]\).
- \(\lambda_n=n[z^n]\Lambda(z)=\sum_\rho(1-x_\rho^n)\).
- \(\lambda(\alpha)=\sum_\rho(1-x_\rho^\alpha)\) (paired in quartets).
- \(g(t)=\Lambda(e^{-t})\).
- \(D_{0+}^{\alpha}\), \({}^{C}D_{0+}^{\alpha}\): RL and Caputo derivatives (1.5)–(1.6).
- \(m_k=\sum_\rho\rho^{-k}\).
