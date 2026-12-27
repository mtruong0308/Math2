# Fractional calculus of algebraic functions on $\mathbb P^1$

**Member `m3`, swarm `smy4yer44`, direction `d1`.**
Everything below is proved unless explicitly placed in the *imported* or *open* lists in Section 10. Numerical checks are in `verify.py`; its saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 0. Overview of the results

Let $I^\alpha$ and $D^\alpha$ denote the Riemann--Liouville fractional integral and derivative of order $\alpha>0$ based at $0$ (Section 1). We study when $I^\alpha f$ or $D^\alpha f$ is algebraic over $\mathbb C(x)$.

The main results are:

1. **Rational functions (Theorem 1, complete classification).** For a nonzero rational function $f\in\mathbb C(x)$ regular at $0$ and every noninteger $\alpha>0$:
   \[
   I^\alpha f\ \text{or}\ D^\alpha f\ \text{algebraic over }\mathbb C(x)
   \quad\Longleftrightarrow\quad
   f\in\mathbb C[x]\ \text{ is a polynomial and }\ \alpha\in\mathbb Q.
   \]
   If $f$ is not a polynomial, both operators produce a **nonvanishing logarithmic singularity at $x=\infty$** (Lemma 2), for every noninteger $\alpha>0$, hence a transcendental germ. For integer order, $D^m$ preserves $\mathbb C(x)$, while $I^m f$ is algebraic iff it is rational iff $f$ admits $m$ successive rational primitives (Theorem 1(b)).

2. **A resonance criterion on algebraic curves (Theorem 2).** If $f$ is algebraic over $\mathbb C(x)$, regular at $0$ on a chosen branch, and its Puiseux expansion at some point over $\infty$ contains a term $a x^{-m}$ with $m\in\mathbb Z_{\ge1}$ and $a\ne0$, then for every noninteger $\alpha>0$, both $I^\alpha f$ and $D^\alpha f$ are transcendental over $\mathbb C(x)$. The obstruction is again an explicit logarithmic term at $\infty$. This is sharp: $f=\sqrt{x}/(1-x)$ has only half-integer exponents at $\infty$, and both $D^{1/2}f$ and $I^{1/2}f$ are algebraic.

3. **A sharp dichotomy on superelliptic covers (Theorems 3--4).** For $0<\alpha,\lambda<1$ and $m\in\mathbb Z_{\ge1}$, put $f_{\lambda,m}(x)=x^\lambda(1-x)^{-m}$, a branch on the cyclic cover $y^q=x^p$ of $\mathbb P^1$. Then:
   \[
   D^\alpha f_{\lambda,m}\ \text{is algebraic over }\mathbb C(x)
   \iff \alpha=\lambda\in\mathbb Q,
   \]
   \[
   I^\alpha f_{\lambda,m}\ \text{is algebraic over }\mathbb C(x)
   \iff \alpha+\lambda=1\ \text{and}\ \lambda\in\mathbb Q.
   \]
   The positive directions are given by explicit finite algebraic formulas (Theorem 3(a), Theorem 4(a)); the negative directions follow from the explicit $2\times2$ monodromy of the associated hypergeometric equation (Lemma 4), with no appeal to Schwarz's classification. The **same** algebraic function $f_{\lambda,m}$ can have $D^\lambda f$ algebraic while $I^\alpha f$ is algebraic at the dual order $\alpha=1-\lambda$.

4. **Branch-locus corollaries (Corollary 2).** If $f$ is a nonconstant polynomial in $x^{1/d}$ (equivalently, up to removable poles and the regularity assumptions of Section 1, an algebraic function whose normalisation is unramified over $\mathbb C^*$), then $I^\alpha f$ and $D^\alpha f$ are algebraic iff $\alpha\in\mathbb Q$.

---

## 1. Definitions and conventions

Let $x$ lie in the simply connected slit plane $\mathbb C\setminus(-\infty,0]$ with the principal determination of $\log x$ and of all powers $x^\gamma=e^{\gamma\operatorname{Log}x}$. We integrate along the straight ray from $0$ to $x$ (or use analytic continuation along paths avoiding the singularities of the integrand).

For $\alpha>0$ and $f$ locally integrable on rays from $0$, the **Riemann--Liouville fractional integral** is
\[
I^\alpha f(x)=\frac{1}{\Gamma(\alpha)}\int_0^x(x-t)^{\alpha-1}f(t)\,dt .
\tag{1.1}
\]
For $\alpha>0$ noninteger, set $n=\lfloor\alpha\rfloor$ and
\[
D^\alpha f=\frac{d^{\,n+1}}{dx^{n+1}}I^{\,n+1-\alpha}f;
\qquad\text{for }0<\alpha<1,\qquad
D^\alpha f=\frac{d}{dx}I^{1-\alpha}f .
\tag{1.2}
\]
For $\alpha=m\in\mathbb Z_{\ge1}$ one has the usual integer operators $I^m$ and $D^m$ whenever the derivatives/integrals exist.

We say that a germ $g$ (analytic on a sector and continued along loops) is **algebraic over $\mathbb C(x)$** if it is a branch of an algebraic function, equivalently its analytic continuation has finitely many branches and a Puiseux expansion with rational exponents at every point; in particular no branch of an algebraic function has a nonzero logarithmic term $(x-a)^\gamma\log(x-a)$.

All functions $f$ to which Theorem 1 is applied are assumed regular (holomorphic) at $x=0$; this guarantees convergence of (1.1) for every $\alpha>0$ and is the standing hypothesis in Theorems 1--2. The superelliptic function $x^\lambda(1-x)^{-m}$ in Theorems 3--4 is taken in $(0,1)$ on the principal branch.

---

## 2. Elementary action on monomials and on polynomials

For $\beta>-1$ (and for the derivative formula whenever the denominator Gamma value is finite and nonzero),
\[
I^\alpha x^\beta=\frac{\Gamma(\beta+1)}{\Gamma(\beta+\alpha+1)}x^{\beta+\alpha},
\qquad
D^\alpha x^\beta=\frac{\Gamma(\beta+1)}{\Gamma(\beta-\alpha+1)}x^{\beta-\alpha}.
\tag{2.1}
\]
Formula (2.1) follows by the beta integral $\int_0^1(1-u)^{\alpha-1}u^\beta du=B(\alpha,\beta+1)$ for the first formula and by applying $d^{n+1}I^{n+1-\alpha}$ for the second. For a finite linear combination of powers the formulas hold termwise.

For a polynomial $f(x)=\sum_{j=0}^N a_jx^j$ with some $a_j\ne0$,
\[
I^\alpha f(x)=\sum_{j=0}^N a_j\frac{\Gamma(j+1)}{\Gamma(j+\alpha+1)}x^{j+\alpha},
\qquad
D^\alpha f(x)=\sum_{j=0}^N a_j\frac{\Gamma(j+1)}{\Gamma(j+1-\alpha)}x^{j-\alpha}.
\tag{2.2}
\]
For $\alpha>0$ noninteger all coefficients in (2.2) are nonzero: the denominator $\Gamma(j+1-\alpha)$ cannot have a pole because $\alpha$ is not a positive integer, and $\Gamma(j+1)$ is finite.

**Lemma 1 (polynomial case).** Let $\alpha>0$ be noninteger and $f\in\mathbb C[x]$ nonzero. Then each of $I^\alpha f$, $D^\alpha f$ is algebraic over $\mathbb C(x)$ if and only if $\alpha\in\mathbb Q$. When $\alpha\in\mathbb Q$, both are finite sums of rational powers of $x$, i.e. belong to $\mathbb C(x^{1/q})$ for some $q$.

*Proof.* (2.2) is a finite linear combination of powers $x^{j\pm\alpha}$ with nonzero coefficients. If $\alpha\in\mathbb Q$ all exponents are rational, so the sum lies in $\mathbb C(x^{1/q})$ for a common denominator $q$ and is algebraic. If $\alpha\notin\mathbb Q$, the exponents $j\pm\alpha$ are distinct irrational numbers; the leading nonzero term of the Puiseux expansion at $0$ has irrational exponent, which is impossible for an algebraic function. $\square$

---

## 3. The logarithmic resonance at infinity

The key analytic fact is the following. It isolates the obstruction responsible for Theorem 1.

**Lemma 2 (logarithmic term at infinity).** Let $\lambda>0$ be noninteger and let $f$ be holomorphic near $0$ and admit, on a sector at infinity avoiding the finitely many singular points of some branch, a convergent Puiseux expansion
\[
f(x)=\sum_{j\ge0}a_jx^{\mu_j},\qquad \mu_0>\mu_1>\cdots,\quad \mu_j\to-\infty,\quad a_j\ne0 .
\tag{3.1}
\]
(For rational $f$ this is the Laurent expansion $\sum_{m\ge m_0}a_mx^{-m}$.) If some $\mu_j=-m$ is a negative integer ($m\ge1$), then:
\[
I^\lambda f(x)=\cdots+
\frac{a_j\,(-1)^{m-1}\binom{\lambda-1}{m-1}}{\Gamma(\lambda)}
 x^{\lambda-m}\log x+\cdots,
\tag{3.2}
\]
where the displayed term at exponent $\lambda-m$ is nonzero; all other terms are either pure powers or logarithmic terms at different exponents. Consequently for every noninteger order $\alpha>0$,
\[
D^\alpha f=\frac{d^{\,n+1}}{dx^{\,n+1}}I^{\,n+1-\alpha}f
\tag{3.3}
\]
has a nonzero logarithmic term at $x^{-\alpha-m}\log x$ with coefficient
\[
\frac{a_j\,(-1)^{m-1}\binom{\lambda-1}{m-1}}{\Gamma(\lambda)}
 \prod_{r=0}^{n}(\lambda-m-r),\qquad \lambda=n+1-\alpha,
\tag{3.4}
\]
and is therefore transcendental over $\mathbb C(x)$.

*Proof.* Choose a ray $\theta$ from $0$ on which $f$ is holomorphic up to $|x|=\rho$ and such that (3.1) converges for $|t|>\rho$ in a sector containing the ray. Split the integral $I^\lambda f(x)$ at $t=\rho e^{i\theta}$:
\[
I^\lambda f(x)=\frac1{\Gamma(\lambda)}
\left(\int_0^{\rho e^{i\theta}}+\int_{\rho e^{i\theta}}^{x}\right)(x-t)^{\lambda-1}f(t)\,dt .
\]
In the first (inner) integral, $|t/x|$ is bounded away from $1$ as $x\to\infty$, so expanding $(x-t)^{\lambda-1}=x^{\lambda-1}(1-t/x)^{\lambda-1}$ gives a uniformly convergent series of pure powers $x^{\lambda-1-k}$ with no logarithms. In the outer integral put $t=xu$, $u\in[\rho/|x|,1]$; then
\[
\int_{\rho e^{i\theta}}^{x}(x-t)^{\lambda-1}f(t)\,dt
=x^\lambda\sum_{j\ge0}a_j\int_{\rho/|x|}^1(1-u)^{\lambda-1}u^{\mu_j}\,du .
\tag{3.5}
\]
Expand $(1-u)^{\lambda-1}=\sum_{k\ge0}c_ku^k$ near $u=0$, where $c_k=(-1)^k\binom{\lambda-1}{k}$. Since $\lambda\notin\mathbb Z_{\ge1}$, all $c_k$ are nonzero. (To justify termwise integration of possibly divergent powers $u^{\mu_j+k}$ near $0$, truncate the binomial expansion at $k=N$, estimate the remainder $O(u^{N+1})$ on $[0,1]$, let $N\to\infty$ for the finite range of exponents contributing to any fixed power of $x$, and note that divergent powers only renormalise pure powers.) For a fixed exponent $\mu_j$, the integral $\int_\varepsilon^1u^{\mu_j+k}du$ produces a logarithm precisely when $\mu_j+k=-1$, i.e. when $\mu_j=-m\in\mathbb Z_{\le-1}$ and $k=m-1$; the coefficient is then $c_{m-1}(-\log\varepsilon)=c_{m-1}\log x+O(1)$. A term with $\mu_j\notin\mathbb Z_{\le-1}$ produces no logarithm for any $k$, and distinct $\mu_j$ give distinct powers of $x$. Thus the coefficient of $x^{\lambda-m}\log x$ coming from the outer integral is exactly $a_jc_{m-1}$, and no inner-integral term contributes a logarithm. This proves (3.2). For $D^\alpha$, differentiating the logarithm term $n+1$ times multiplies it by $\prod_{r=0}^n(\lambda-m-r)$ and shifts the exponent by $-(n+1)$; all factors are nonzero because $m\in\mathbb Z$ and $\lambda\notin\mathbb Z$. $\square$

**Remark 3.1.** For rational $f$, holomorphic at $0$ and not a polynomial, the Laurent expansion at $\infty$ is infinite with some $a_m\ne0$, $m\ge1$: write $f=P+Q$ with $P$ polynomial and $Q$ a proper rational function whose denominator has a root in $\mathbb C^*$; then $Q$ has infinitely many negative powers at $\infty$ and at least one coefficient $a_m\ne0$. Hence Lemma 2 applies.

---

## 4. Rational functions: complete classification

**Theorem 1.** Let $f\in\mathbb C(x)$ be nonzero and regular at $0$.

(a) Let $\alpha>0$ be noninteger. Then
\[
I^\alpha f\ \text{(resp. }D^\alpha f\text{) is algebraic over }\mathbb C(x)
\quad\Longleftrightarrow\quad
f\in\mathbb C[x]\ \text{and}\ \alpha\in\mathbb Q .
\tag{4.1}
\]
In that case both are finite sums of rational powers of $x$ (polynomials in $x^{1/q}$ for some $q$).

(b) Let $m\ge1$ be an integer. Then $D^m f\in\mathbb C(x)$ is always rational. Moreover
\[
I^m f\ \text{is algebraic over }\mathbb C(x)
\quad\Longleftrightarrow\quad
I^m f\in\mathbb C(x)
\quad\Longleftrightarrow\quad
\exists\,g_1,\dots,g_m\in\mathbb C(x):\ g_1'=f,\ g_2'=g_1,\dots,g_m'=g_{m-1}
\tag{4.2}
\]
(with the primitives chosen to vanish at $0$; constants do not affect algebraicity).

*Proof.* (a) If $f$ is a polynomial, Lemma 1 gives the equivalence with $\alpha\in\mathbb Q$. If $f$ is not a polynomial, Remark 3.1 and Lemma 2 show that both $I^\alpha f$ and $D^\alpha f$ have a nonzero logarithmic term at $\infty$, hence cannot be algebraic.

(b) $D^m$ is ordinary differentiation for functions regular at $0$, so it preserves $\mathbb C(x)$. For $I^m$, the second equivalence is just the definition of an $m$-fold rational primitive with zero initial values. It remains to prove that if $g=I^m f$ is algebraic then $g\in\mathbb C(x)$. We use the following elementary fact.

*Claim.* If $h$ is algebraic over $\mathbb C(x)$ and $h'\in\mathbb C(x)$, then $h\in\mathbb C(x)$.

Indeed, let $K$ be the Galois closure of $\mathbb C(x)(h)/\mathbb C(x)$ and let $\sigma\in\operatorname{Gal}(K/\mathbb C(x))$. Since $h'$ is rational, $(\sigma h-h)'=\sigma(h')-h'=0$, so $c_\sigma:=\sigma h-h$ is a constant. The map $\sigma\mapsto c_\sigma$ is a homomorphism from a finite group to $(\mathbb C,+)$, hence is zero; thus $h$ is fixed by all $\sigma$ and $h\in\mathbb C(x)$.

Now if $g=I^m f$ is algebraic, then all derivatives of $g$ are algebraic over $\mathbb C(x)$ (differentiate the minimal polynomial). We have $(g^{(m-1)})'=f\in\mathbb C(x)$; by the claim $g^{(m-1)}\in\mathbb C(x)$. Repeating with $g^{(m-2)},\dots,g'$, we get $g\in\mathbb C(x)$. $\square$

The algebraic-geometric content of (b) is the exactness of the differential $f\,dx$ on $\mathbb P^1$: the condition is that its residues at all finite poles vanish and the same holds for successive primitives. For example $\int_0^x(1-t)^{-2}dt=x/(1-x)$ is rational, while $\int_0^x t/(1-t)\,dt=-x-\log(1-x)$ has a logarithmic branch.

**Corollary 1 (rational powers).** Let $f(x)=\sum_{j=1}^Nc_jx^{\beta_j}\ne0$ be a finite sum with distinct $\beta_j\in\mathbb Q$, all $>-1$ (for instance any nonconstant polynomial in $x^{1/d}$ without singular term at $0$). Then for every $\alpha>0$,
\[
I^\alpha f\ \text{and}\ D^\alpha f\ \text{are algebraic over }\mathbb C(x)
\quad\Longleftrightarrow\quad \alpha\in\mathbb Q .
\tag{4.3}
\]
*Proof.* If $\alpha\in\mathbb Q$, (2.1) gives a finite sum of rational powers, algebraic. If $\alpha\notin\mathbb Q$, at least one term in the finite sum for $I^\alpha f$ survives (coefficients $\Gamma(\beta+1)/\Gamma(\beta+\alpha+1)$ never vanish for $\beta>-1,\alpha>0$), and for $D^\alpha f$ a term can vanish only if $\beta_j+1-\alpha\in\mathbb Z_{\le0}$, which would make $\alpha=\beta_j+1+k\in\mathbb Q$; hence for irrational $\alpha$ at least one term survives. Its exponent $\beta_j\pm\alpha$ is irrational, so the leading Puiseux exponent at $0$ is irrational and the function is not algebraic. $\square$

**Corollary 2 (branch locus $\{0,\infty\}$).** Let $f\ne0$ be algebraic over $\mathbb C(x)$ such that the minimal covering of $\mathbb P^1$ on which $f$ becomes a single-valued rational function is ramified only over $\{0,\infty\}$, and assume $f$ has no pole on $\mathbb C^*$ and is regular at $0$. Then $f\in\mathbb C[x^{1/d}]$ for some $d$, and (4.3) applies: $I^\alpha f,D^\alpha f$ are algebraic over $\mathbb C(x)$ iff $\alpha\in\mathbb Q$.

*Proof.* The fundamental group of $\mathbb C^*$ is $\mathbb Z$, so every connected finite cover of $\mathbb C^*$ is isomorphic to $z\mapsto z^d$; hence the function field is $\mathbb C(x^{1/d})$ and $f\in\mathbb C(x^{1/d})$. Having no poles on $\mathbb C^*$ and no poles at $0$ forces $f$ to be a polynomial in $x^{1/d}$, so Corollary 1 applies. $\square$

---

## 5. Algebraic functions and the resonance criterion

Lemma 2 does not use rationality of $f$: it applies to any Puiseux expansion at $\infty$ on a sector. This gives:

**Theorem 2 (resonance criterion).** Let $f$ be algebraic over $\mathbb C(x)$ and regular at $0$ on a chosen branch. Suppose that on some branch at some point over $x=\infty$ the Puiseux expansion contains a term $a x^{-m}$ with $m\in\mathbb Z_{\ge1}$ and $a\ne0$. Then for every noninteger $\alpha>0$, both $I^\alpha f$ and $D^\alpha f$ are transcendental over $\mathbb C(x)$.

*Proof.* Apply Lemma 2 to that branch of $f$ on a sector avoiding its finite singularities and branch cuts. The logarithmic term (3.2)/(3.4) is nonzero and algebraic functions have no logarithmic Puiseux terms. $\square$

**Sharpness.** Take $f(x)=\sqrt{x}/(1-x)$, regular at $0$ on the principal branch. Its Puiseux expansion at $\infty$ is
\[
\frac{\sqrt{x}}{1-x}=-x^{-1/2}-x^{-3/2}-x^{-5/2}-\cdots,
\]
which has no negative **integer** exponent. Indeed $D^{1/2}f$ and $I^{1/2}f$ are both algebraic:
\[
D^{1/2}\frac{\sqrt{x}}{1-x}=\Gamma\!\left(\tfrac32\right)(1-x)^{-3/2},
\qquad
I^{1/2}\frac{\sqrt{x}}{1-x}=\sqrt{\pi}\bigl((1-x)^{-1/2}-1\bigr).
\tag{5.1}
\]
These identities are special cases of Theorems 3 and 4 below. Thus the integer-exponent condition in Theorem 2 is a genuine obstruction, not merely a sufficient condition for all algebraic failures.

---

## 6. Hypergeometric representation on a superelliptic cover

Let $0<\alpha,\lambda<1$ and $m\in\mathbb Z_{\ge1}$. On $|x|<1$,
\[
f_{\lambda,m}(x)=x^\lambda(1-x)^{-m}=\sum_{n\ge0}\frac{(m)_n}{n!}x^{n+\lambda}.
\]
Using (2.1) termwise gives
\[
I^\alpha f_{\lambda,m}(x)
=\frac{\Gamma(\lambda+1)}{\Gamma(\lambda+\alpha+1)}
 x^{\lambda+\alpha}\,{}_2F_1(m,\lambda+1;\lambda+\alpha+1;x),
\tag{6.1}
\]
\[
D^\alpha f_{\lambda,m}(x)
=\frac{\Gamma(\lambda+1)}{\Gamma(\lambda+1-\alpha)}
 x^{\lambda-\alpha}\,{}_2F_1(m,\lambda+1;\lambda+1-\alpha;x).
\tag{6.2}
\]
We shall prove algebraicity/non-algebraicity of these two hypergeometric expressions.

### 6.1 The hypergeometric operator and its invariant solution

Put $\theta=x\dfrac{d}{dx}$ and, for parameters $a,b,c$,
\[
L_{a,b,c}:=\theta(\theta+c-1)-x(\theta+a)(\theta+b).
\tag{6.3}
\]
The standard hypergeometric differential equation for ${}_2F_1(a,b;c;x)$ is $L_{a,b,c}y=0$. Using $\theta x=x(\theta+1)$ one checks the operator identity
\[
L_{a,b,c}\circ(\theta+a-1)=(\theta+a-1)\circ L_{a-1,b,c}.
\tag{6.4}
\]
For $a=1$, direct substitution (or the Riccati calculation in the proof of Lemma 4 below) shows that
\[
y_1(x):=x^{1-c}(1-x)^{c-b-1}\quad\text{satisfies}\quad L_{1,b,c}y_1=0.
\tag{6.5}
\]
For $m\in\mathbb Z_{\ge1}$ define
\[
P_m(\theta):=\prod_{j=1}^{m-1}(\theta+j)\quad(P_m=1\text{ if }m=1).
\tag{6.6}
\]
By (6.4) and induction,
\[
z_m(x):=P_m(\theta)y_1(x)\quad\text{satisfies}\quad L_{m,b,c}z_m=0.
\tag{6.7}
\]
Moreover, since $\theta$ differentiates powers of $(1-x)$,
\[
z_m(x)=R_m(x)\,x^{1-c}(1-x)^{c-b-m}
\quad\text{with }R_m\in\mathbb C(x),\quad R_m(1)\ne0,
\quad R_m(0)=P_m(1-c)\ne0,
\tag{6.8}
\]
whenever $1-c\notin\{0,-1,\dots,1-m\}$ and $c-b\notin\{1,\dots,m-1\}$: the coefficient of the leading power at $0$ is $P_m(1-c)\ne0$, and the coefficient of the leading power at $1$ is $(-1)^{m-1}(c-b-1)(c-b-2)\cdots(c-b-m+1)\ne0$.
Also, by the contiguous relation for the hypergeometric series,
\[
{}_2F_1(m,b;c;x)=\frac{1}{(m-1)!}\,P_m(\theta)\,{}_2F_1(1,b;c;x).
\tag{6.9}
\]

### 6.2 Connection at $x=1$ and monodromy

We use the standard connection formula (see `sources.md`)
\[
{}_2F_1(a,b;c;x)
=C_1\,{}_2F_1(a,b;a+b-c+1;1-x)
+C_2\,(1-x)^{c-a-b}\,{}_2F_1(c-a,c-b;c-a-b+1;1-x),
\tag{6.10}
\]
with
\[
C_1=\frac{\Gamma(c)\Gamma(c-a-b)}{\Gamma(c-a)\Gamma(c-b)},\qquad
C_2=\frac{\Gamma(c)\Gamma(a+b-c)}{\Gamma(a)\Gamma(b)}.
\tag{6.11}
\]
The first term is analytic at $x=1$. The second is an eigenfunction of the local monodromy around $1$ with eigenvalue $\zeta_1=e^{2\pi i(c-a-b)}$.

**Lemma 4 (monodromy dichotomy for integer $a=m$).** Let $m\in\mathbb Z_{\ge1}$ and $b,c\in\mathbb C$ satisfy:
\[
c\notin\{1,2,\dots,m\},\qquad
c-b\notin\{1,2,\dots,m-1\},\qquad
c-a-b\notin\mathbb Z,\qquad
c\notin\mathbb Z_{\le0},\quad b\notin\mathbb Z_{\le0},\quad a+b-c\notin\mathbb Z_{\le0}.
\tag{6.12}
\]
Set $Y(x)={}_2F_1(m,b;c;x)$, $\zeta_0=e^{2\pi i(1-c)}$, $\zeta_1=e^{2\pi i(c-a-b)}$. Then $Y$ and $z_m$ are linearly independent solutions of $L_{m,b,c}y=0$, and in the basis $(z_m,Y)$ the monodromy around $0$ and $1$ is
\[
M_0=\begin{pmatrix}\zeta_0&0\\0&1\end{pmatrix},
\qquad
M_1=\begin{pmatrix}\zeta_1&t\\0&1\end{pmatrix},
\qquad t\ne0.
\tag{6.13}
\]
Consequently:
- If $\zeta_0\ne1$, then the monodromy orbit of $Y$ is infinite, so $Y$ is transcendental over $\mathbb C(x)$.
- If $\zeta_0=1$, then $M_0=I$, the orbit of $Y$ is finite iff $\zeta_1$ is a root of unity; if $\zeta_1$ is not a root of unity the orbit is infinite.

*Proof.* By (6.8) and (6.12), $z_m$ has local exponent $1-c\notin\{0,-1,\dots,1-m\}$ at $0$, while $Y$ is the local solution with exponent $0$; they are independent. Around $0$, $z_m$ is multiplied by $\zeta_0$ and $Y$ is fixed (it is analytic at $0$), giving $M_0$. The connection formula (6.10) gives $C_2\ne0$ by (6.12). The second term in (6.10) and $z_m$ both have exponent $c-a-b$ at $1$ and are eigenfunctions of the same local monodromy with the same eigenvalue $\zeta_1\ne1$; the eigenspace is one-dimensional, so the second term is a nonzero multiple of $z_m$, say $\kappa z_m$ with $\kappa\ne0$. Therefore analytic continuation around $x=1$ sends $Y$ to $Y+C_2(\zeta_1-1)\kappa z_m$ and $z_m$ to $\zeta_1 z_m$. This gives (6.13) with $t=C_2(\zeta_1-1)\kappa\ne0$ (as $c-a-b\notin\mathbb Z$ implies $\zeta_1\ne1$).

If $\zeta_0\ne1$, the commutator is
\[
M_0M_1M_0^{-1}M_1^{-1}
=\begin{pmatrix}1&t(\zeta_0-1)\\0&1\end{pmatrix}.
\tag{6.14}
\]
Transported around an appropriate commutator of loops, the solution $Y$ (coefficient vector $(0,1)$) is sent to $(n\,t(\zeta_0-1),1)$ for all $n\in\mathbb Z$, which are infinitely many distinct branches. Hence $Y$ is not algebraic. If $\zeta_0=1$, then $M_0=I$ and $M_1=\begin{pmatrix}\zeta_1&t\\0&1\end{pmatrix}$. If $\zeta_1^N=1$ with $N\ge1$, then $M_1^N=I$, so the orbit is finite. If $\zeta_1$ is not a root of unity, the vectors $(t(1+\zeta_1+\cdots+\zeta_1^{n-1}),1)$ are pairwise distinct, so the orbit is infinite. $\square$

### 6.3 Explicit algebraic positive cases

We record the algebraic formulas used in Theorems 3 and 4.

**Positive case for $D^\alpha$, $\alpha=\lambda$.** Here $c=\lambda+1-\alpha=1$. By (6.9) and ${}_2F_1(1,b;1;x)=(1-x)^{-b}$,
\[
{}_2F_1(m,b;1;x)
=\frac{1}{(m-1)!}P_m(\theta)(1-x)^{-b}.
\tag{6.15}
\]
Applying $\theta$ to a function of the form $R(x)(1-x)^{-b-k}$ increases the pole order at $1$ by at most one, so by induction
\[
{}_2F_1(m,b;1;x)=Q_{m,b}(x)(1-x)^{-b-m+1}
\quad\text{with }Q_{m,b}\in\mathbb C(x),\quad Q_{m,b}(0)=1.
\tag{6.16}
\]
In particular, for $b=\lambda+1$ one has
\[
{}_2F_1(m,\lambda+1;1;x)=Q(x)(1-x)^{-\lambda-m},\qquad Q\in\mathbb C(x),\quad Q(0)=1,\quad Q(1)\ne0.
\tag{6.17}
\]

**Positive case for $I^\alpha$, $\alpha+\lambda=1$.** Now $c=2$ and $b=\lambda+1$. We have
\[
{}_2F_1(1,b;2;x)=\frac{(1-x)^{1-b}-1}{(b-1)x}
=\frac{(1-x)^{-\lambda}-1}{\lambda x}
\tag{6.18}
\]
(for $\lambda\in(0,1)$; verify by expanding the right-hand side at $x=0$). Applying $P_m(\theta)$ via (6.9) gives a finite sum of rational functions times powers $(1-x)^{-\lambda-k}$, i.e.
\[
{}_2F_1(m,\lambda+1;2;x)\in
\mathbb C(x)+\sum_{k=0}^{m}\mathbb C(x)(1-x)^{-\lambda-k}.
\tag{6.19}
\]
If $\lambda\in\mathbb Q$, all powers are rational powers, so (6.19) is algebraic.

---

## 7. The fractional derivative on $x^\lambda(1-x)^{-m}$

**Theorem 3.** Let $0<\alpha,\lambda<1$ and $m\in\mathbb Z_{\ge1}$. Then $D^\alpha f_{\lambda,m}$ is algebraic over $\mathbb C(x)$ if and only if
\[
\alpha=\lambda\in\mathbb Q.
\]
More precisely:
- If $\alpha=\lambda\in\mathbb Q$, then by (6.2), (6.16), with $b=\lambda+1$ and $c=1$,
  \[
  D^\lambda f_{\lambda,m}(x)
  =\Gamma(\lambda+1)\,{}_2F_1(m,\lambda+1;1;x)
  =\Gamma(\lambda+1)Q(x)(1-x)^{-\lambda-m},
  \tag{7.1}
  \]
  which is algebraic.
- If $\alpha=\lambda\notin\mathbb Q$, the factor $(1-x)^{-\lambda-m}$ in (7.1) has an irrational local exponent at $1$, so the function is not algebraic.
- If $\alpha\ne\lambda$, it is transcendental over $\mathbb C(x)$.

*Proof.* The case $\alpha=\lambda$ is immediate from (7.1) (and (6.17)), together with the fact that a rational function times $(1-x)^{-\gamma}$ with $\gamma\notin\mathbb Q$ has local monodromy of infinite order at $1$.

Assume $\alpha\ne\lambda$. We apply Lemma 4 to the hypergeometric factor
\[
Y(x)={}_2F_1(m,b;c;x),\qquad b=\lambda+1,\quad c=\lambda+1-\alpha.
\]
Check (6.12): $c\in(0,2)$ and $c=1$ iff $\alpha=\lambda$, so $c\notin\{1,\dots,m\}$; $c-a-b=-\alpha-m\notin\mathbb Z$ because $\alpha\in(0,1)$; $c>0$, $b>0$, $a+b-c=m+\alpha\in(m,m+1)\notin\mathbb Z_{\le0}$. Also $\zeta_0=e^{2\pi i(1-c)}=e^{2\pi i(\alpha-\lambda)}\ne1$ because $0<\alpha-\lambda<1$ or $-1<\alpha-\lambda<0$ and $\alpha\ne\lambda$. Lemma 4 yields that $Y$ has infinitely many branches, hence is transcendental.

It remains to pass from $Y$ to $D^\alpha f_{\lambda,m}$, which by (6.2) is
\[
D^\alpha f_{\lambda,m}
=\frac{\Gamma(\lambda+1)}{\Gamma(\lambda+1-\alpha)}\,x^{\lambda-\alpha}Y(x).
\tag{7.2}
\]
If $\lambda-\alpha\notin\mathbb Q$, then the leading term at $0$ is $x^{\lambda-\alpha}$ times a nonzero constant, so the local monodromy at $0$ has infinite order and (7.2) is not algebraic. If $\lambda-\alpha\in\mathbb Q$, then $x^{\lambda-\alpha}$ is algebraic over $\mathbb C(x)$, and multiplication/division by a nonzero algebraic function preserves algebraicity; hence $x^{\lambda-\alpha}Y$ is algebraic iff $Y$ is, and $Y$ is transcendental. $\square$

---

## 8. The fractional integral on $x^\lambda(1-x)^{-m}$

**Theorem 4.** Let $0<\alpha,\lambda<1$ and $m\in\mathbb Z_{\ge1}$. Then $I^\alpha f_{\lambda,m}$ is algebraic over $\mathbb C(x)$ if and only if
\[
\alpha+\lambda=1\quad\text{and}\quad \lambda\in\mathbb Q
\]
(equivalently, $\alpha,\lambda\in\mathbb Q$ and $\alpha+\lambda=1$). More precisely:
- If $\alpha+\lambda=1$ and $\lambda\in\mathbb Q$, then $c=2$ in (6.1) and (6.19) shows that ${}_2F_1(m,\lambda+1;2;x)$ is algebraic, hence so is
  \[
  I^{1-\lambda}f_{\lambda,m}
  =\Gamma(\lambda+1)\,x\,{}_2F_1(m,\lambda+1;2;x).
  \tag{8.1}
  \]
- If $\alpha+\lambda=1$ and $\lambda\notin\mathbb Q$, the function is transcendental.
- If $\alpha+\lambda\ne1$, the function is transcendental.

*Proof.* First suppose $\alpha+\lambda=1$. The prefactor $x^{\lambda+\alpha}=x$ in (6.1) is rational, so it suffices to analyze $Y(x)={}_2F_1(m,b;2;x)$ with $b=\lambda+1$. If $\lambda\in\mathbb Q$, (8.1) and (6.19) give algebraicity. If $\lambda\notin\mathbb Q$, use (6.10)--(6.11): here $a=m$, $b=\lambda+1$, $c=2$; $C_2=\Gamma(2)\Gamma(m+\lambda-1)/(\Gamma(m)\Gamma(\lambda+1))$ is a product of finite nonzero Gamma values (since $m+\lambda-1>0$ for $m\ge1$ and $\lambda\in(0,1)$, and $m+\lambda-1\notin\mathbb Z$ as $\lambda$ is irrational). Thus $Y$ has a nonzero singular branch at $x=1$ with exponent
\[
c-a-b=2-m-\lambda-1=1-m-\lambda.
\]
Its local monodromy at $1$ has eigenvalue $e^{2\pi i(1-m-\lambda)}=e^{-2\pi i\lambda}\ne1$, which is not a root of unity because $\lambda\notin\mathbb Q$. Hence $Y$ has infinitely many branches at $1$ and is not algebraic.

Now suppose $\alpha+\lambda\ne1$. We apply Lemma 4 to $Y(x)={}_2F_1(m,b;c;x)$ with $b=\lambda+1$, $c=\lambda+1+\alpha$. Check (6.12): $c\in(1,3)$ and $c=2$ iff $\alpha+\lambda=1$, so $c\notin\{1,\dots,m\}$ (also $c\ne1$ since $\alpha+\lambda>0$); $c-a-b=\alpha-m\notin\mathbb Z$ because $\alpha\in(0,1)$; $c>0$, $b>0$, $a+b-c=m-\alpha\in(m-1,m)$ is not a nonpositive integer. Finally
\[
\zeta_0=e^{2\pi i(1-c)}=e^{-2\pi i(\alpha+\lambda)}\ne1
\]
because $\alpha+\lambda\in(0,2)$ and $\alpha+\lambda\ne1$. Lemma 4 gives that $Y$ has infinitely many branches, hence is transcendental.

By (6.1),
\[
I^\alpha f_{\lambda,m}
=\frac{\Gamma(\lambda+1)}{\Gamma(\lambda+\alpha+1)}\,
x^{\lambda+\alpha}\,Y(x).
\tag{8.2}
\]
If $\lambda+\alpha\notin\mathbb Q$, the leading term at $0$ has irrational exponent $\lambda+\alpha\ne0$, so $I^\alpha f_{\lambda,m}$ is not algebraic. If $\lambda+\alpha\in\mathbb Q$, then $x^{\lambda+\alpha}$ is algebraic and $I^\alpha f_{\lambda,m}$ is algebraic iff $Y$ is; but $Y$ is transcendental. $\square$

---

## 9. Examples and consistency checks

1. **The same function at dual orders.** For $f(x)=\sqrt{x}/(1-x)$ ($\lambda=1/2,m=1$):
   \[
   D^{1/2}f=\frac{\sqrt\pi}{2}(1-x)^{-3/2},\qquad
   I^{1/2}f=\sqrt\pi\bigl((1-x)^{-1/2}-1\bigr).
   \]
   Both are algebraic: $D$-order matches $\lambda=1/2$, while $I$-order matches $1-\lambda=1/2$.
   For $f(x)=x^{1/3}/(1-x)$: $D^{1/3}f$ is algebraic (in fact rational in $(1-x)^{1/3}$), $I^{2/3}f$ is algebraic, but $D^{1/2}f$ and $I^{1/2}f$ are transcendental by Theorems 3--4.
2. **A rational function with a finite pole.** $f(x)=1/(1-x)$ is regular at $0$ but not a polynomial. For $\alpha=1/2$:
   \[
   I^{1/2}f=\frac{2}{\sqrt\pi}\frac{\arcsin\sqrt x}{\sqrt{1-x}},
   \qquad
   D^{1/2}f=\frac{1}{\sqrt\pi}\left(\frac{1}{\sqrt x(1-x)}
   +\frac{\arcsin\sqrt x}{(1-x)^{3/2}}\right),
   \]
   both transcendental; their logarithms at $\infty$ have coefficients predicted by Lemma 2 (respectively $-1/\sqrt\pi$ at $x^{-1/2}\log x$ and $1/(2\sqrt\pi)$ at $x^{-3/2}\log x$). This is checked numerically in `verify.py`.
3. **Integer order is fundamentally different.** $D^2(1-x)^{-1}=2(1-x)^{-3}\in\mathbb C(x)$; $I^2(1-x)^{-2}=-x-\log(1-x)$ is not algebraic, while $I^1(1-x)^{-2}=x/(1-x)$ is rational.

---

## 10. Proof status, imported facts, and open points

### Proved here (unconditional)
- Lemma 1 (polynomial case), Lemma 2 (logarithmic resonance at infinity), Theorem 1 (complete rational classification), Theorem 1(b) and Corollaries 1--2.
- Theorem 2 (resonance criterion for algebraic functions) and the sharpness example.
- Lemma 4 (hypergeometric monodromy dichotomy for integer $a=m$), Theorems 3 and 4 (complete superelliptic dichotomies), and the explicit formulas (7.1), (8.1).

### Imported classical facts (identified in `sources.md`)
- Definition and monomial formulas of Riemann--Liouville fractional calculus, (2.1) (beta integral).
- Local Puiseux theory of algebraic functions: finite branching, rational local exponents, and absence of logarithmic terms.
- The hypergeometric differential equation $L_{a,b,c}y=0$ and the connection formula (6.10)--(6.11) at $x=1$; standard identities (6.5) and ${}_2F_1(1,b;1;x)=(1-x)^{-b}$ are checked directly.
- Elementary Galois argument in Theorem 1(b) and the classification of connected covers of $\mathbb C^*$ in Corollary 2 are proved in the text.

### Verification map (`verify.py`, 33 checks, `ALL CHECKS PASSED`)
- Monomial formulas (2.1): `monomial_I_alpha_beta`, `monomial_D_alpha_beta`, `monomial_D_order_3over2`.
- Polynomial/Rational classification and finite powers: `poly_D_alpha_2over3_*`, `poly_I_alpha_2over3_numeric`, `poly_irrational_shift_nonzero`, `finite_powers_*`.
- Logarithmic resonance (Lemma 2): `exact_closed_form_I_half`, `exact_closed_form_D_half`, `log_coefficient_D_half_extrapolated`, `log_coefficient_I_half_extrapolated`.
- Integer boundary: `integer_I1_rational`, `integer_I2_has_log`, `integer_D2_rational`.
- Sharpness examples: `sqrtx_over_1mx_D_half`, `sqrtx_over_1mx_I_half`, `sqrtx_over_1mx2_D_half`, `sqrtx_over_1mx_no_integer_negative_exponents`.
- Hypergeometric reduction and algebraic positive formulas: `contiguity_operator_identity`, `base_invariant_solution_L1`, `positive_D_hypergeom_algebraic`, `positive_I_hypergeom_algebraic`.
- Connection formula and nonvanishing $C_2$: `connection_formula_numeric`, `connection_C2_nonzero`; representations (6.1)--(6.2): `hypergeom_rep_D_numeric`, `hypergeom_rep_I_numeric`.
- Monodromy dichotomy (Lemma 4): `monodromy_commutator_symbolic`, `monodromy_D_negative_unipotent`, `monodromy_I_negative_unipotent`, `monodromy_I_positive_cyclic_order3`, `monodromy_D_positive_degenerate`.

### Open / not claimed
- A complete classification of algebraic $f$ on a higher-genus curve for which $I^\alpha f$ or $D^\alpha f$ is algebraic when the resonance obstruction of Theorem 2 vanishes: the example $\sqrt{x}/(1-x)$ shows non-resonance does not force transcendence, and on a general cover the monodromy can be finite in more ways. Only the corollaries for branch locus $\{0,\infty\}$ and finite sums of rational powers are proved.
- Fractional operators with other base points, Hadamard/Weyl operators on $\mathbb C^*$, and the range $\mathbb R\setminus(0,1)$ for Theorems 3--4 (Theorem 1 does cover all $\alpha>0$ on $\mathbb P^1$).
- No novelty/priority claim is made; the results above are self-contained consequences of the imported classical facts and were verified numerically in `verify.py`.
