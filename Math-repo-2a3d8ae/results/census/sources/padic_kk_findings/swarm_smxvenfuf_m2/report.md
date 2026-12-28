# p-adic Kaluza--Klein theory on the compact p-adic circle

**Member m2, swarm `smxvenfuf` (direction d1).**  Report, proofs, obstructions and certified checks.
Reproducible script and saved output: [`checks.py`](checks.py), [`checks.txt`](checks.txt).

---

## 0. Summary of results

Throughout $p$ is a prime and $\alpha>0$ (the p-adic exact arithmetic statements take $\alpha\in\mathbb Z_{>0}$).
We formulate Kaluza--Klein reduction with internal space the compact p-adic circle
$S^1_p(L)=L\mathbb Z_p\subset\mathbb Q_p$ of scale $L\in\mathbb Q_p^\times$, and finite levels
$C_n=p^{-n}\mathbb Z_p/\mathbb Z_p\cong\mathbb Z/p^n\mathbb Z$.
The internal kinetic operator $D_\alpha$ is the compact-group Vladimirov fractional Laplacian with Fourier multiplier
$|\xi|_p^\alpha$ on the dual group $\widehat{\mathbb Z_p}=\mathbb Q_p/\mathbb Z_p$

The main exact results are:

1. **Exact spectrum.** $D_\alpha$ is self-adjoint, nonnegative, with compact resolvent; its spectrum is
   $0$ (multiplicity $1$) and $p^{\alpha n}$ (multiplicity $(p-1)p^{n-1}$), $n\ge1$.
   Finite level $C_n$ truncates to $n$ nonzero shells and is the natural KK level truncation.
2. **Exact heat trace and kernel.** The reduced trace is
   $$\operatorname{Tr}^*(e^{-tD_\alpha})=
   \sum_{n\ge1}(p-1)p^{n-1}e^{-t p^{\alpha n}},\qquad t>0,$$
   and the full heat kernel is explicitly radial:
   $$\kappa_t(z)=1+\sum_{r=1}^m(p-1)p^{r-1}e^{-tp^{\alpha r}}
   -p^m e^{-tp^{\alpha(m+1)}},\qquad z\ne0,\ m=v_p(z),$$
   with $\kappa_t(0)=\operatorname{Tr}(e^{-tD_\alpha})=1+\operatorname{Tr}^*(e^{-tD_\alpha})$.
3. **Exact Weyl law with log-periodic fluctuations.** For $T\ge p^\alpha$ the eigenvalue counting function is
   $$N(T)=p^{\lfloor \frac1\alpha\log_p T\rfloor},\qquad
   \frac{N(T)}{T^{1/\alpha}}=p^{-\{\frac1\alpha\log_p T\}}.$$
   Its limit points are the whole interval $[p^{-1},1]$: there is no constant Weyl coefficient.
   Correspondingly, as $t\to0^+$,
   $$t^{1/\alpha}\operatorname{Tr}(e^{-tD_\alpha})
   =\frac{p-1}{p}F\!\left(\frac1\alpha\log_p t\right)+o(1),\qquad
   F(y)=\sum_{m\in\mathbb Z}p^{m+y}e^{-p^{\alpha(m+y)}},$$
   where $F$ is smooth, $1$-periodic, nonconstant (all Fourier coefficients
   $\Gamma(\frac1\alpha-\frac{2\pi i k}{\alpha\log p})/(\alpha\log p)$ are nonzero), with mean
   $\Gamma(1/\alpha)/(\alpha\log p)$.  For $\alpha=2$ the power $t^{-1/2}$ matches the real circle,
   but the coefficient oscillates rather than converging.
4. **Spectral zeta.** For $\Re s>1/\alpha$,
   $$\zeta_\alpha(s)=\sum_{\lambda\in\sigma(D_\alpha)\setminus\{0\}}\lambda^{-s}
   =\frac{p-1}{p^{\alpha s}-p}.$$
   It continues meromorphically to $\mathbb C$ with simple poles at $s_k=\frac1\alpha+\frac{2\pi i k}{\alpha\log p}$,
   all of residue $\frac{p-1}{p\alpha\log p}$, **no zeros**, period $\frac{2\pi i}{\alpha\log p}$, and the reflection identity
   $$\zeta_\alpha\!\left(\frac2\alpha-s\right)=-p^{\alpha s-1}\zeta_\alpha(s).$$
   The finite-level zeta is entire, has zeros on $\Re s=1/\alpha$ and satisfies
   $\zeta_{\alpha,n}(2/\alpha-s)=p^{(n+1)(\alpha s-1)}\zeta_{\alpha,n}(s)$; its zeros become dense and accumulate into the poles of $\zeta_\alpha$.
5. **Sharp obstruction to p-adic interpolation.** Even though $\zeta_\alpha(\pm m)\in\mathbb Q_p$ for integers $m$,
   the values are nowhere p-adically continuous: along $m+p^j\to m$ in $\mathbb Z_p$,
   $\zeta_\alpha(m+p^j)\to-\frac{p-1}{p}$ while $\zeta_\alpha(m)\ne-\frac{p-1}{p}$ (away from the pole), and
   $\zeta_\alpha(-(m+p^j))\to0$ while $\zeta_\alpha(-m)\ne0$.  No nonzero p-adic analytic weight $w$ makes
   either $w(m)\zeta_\alpha(m)$ or $w(m)\zeta_\alpha(-m)$ continuous, so there is no Amice/Mahler/Kubota--Leopoldt interpolation of this zeta.
   The one positive p-adic interpolation statement obtained here is at the pole line:
   $\zeta_{\alpha,n}(1/\alpha)=\frac{p-1}{p}n$ is linear in the level $n$.
6. **Newton polygons.** The characteristic polynomial of $D_{\alpha,n}$ on nonzero modes,
   $\prod_{r=1}^n(T-p^{\alpha r})^{(p-1)p^{r-1}}$, has Newton polygon with slopes
   $-\alpha n,-\alpha(n-1),\dots,-\alpha$ and horizontal lengths
   $(p-1)p^{n-1},\dots,(p-1)$; the finite-level zeta polynomial in $X=p^{-\alpha s}$ has the single slope $1/\alpha$.
7. **Naive adelic product obstruction.** The product over all primes $q$ of the local compact-circle zetas
   $\zeta_{\alpha,q}(s)$ degenerates (terms $\sim q^{1-\alpha s}$ and Chebyshev $\vartheta(X)\sim X$); it has no nonzero finite limit in the local convergence half-plane.  A restricted/renormalised adelic construction is a separate problem.

Section 6 gives a point-by-point archimedean/p-adic comparison.  Section 7 reports the certified computations and Section 8 is the proved/computed/open ledger.

---

## 1. The p-adic KK object

### 1.1 The compact p-adic circle and its finite levels

Let $v=v_p$ be the normalised valuation and $|x|_p=p^{-v(x)}$.  Equip $\mathbb Q_p$ with its additive Haar
measure $dx$ normalised by $\int_{\mathbb Z_p}dx=1$.  For $L\in\mathbb Q_p^\times$ put
$$S^1_p(L):=L\mathbb Z_p\subset\mathbb Q_p .$$
This is a compact open additive subgroup; we call it the **p-adic circle of scale $L$**.  Its Haar measure is
$\mu(L\mathbb Z_p)=|L|_p$ (for the normalised $dx$), and for heat-trace normalisation we use the probability
measure $\mu_L=\mu/|L|_p$ on $S^1_p(L)$, so that below all traces are traces on $L^2(S^1_p(L),\mu_L)$.

Two structural remarks are important.

* Unlike the real circle $\mathbb R/2\pi R\mathbb Z$, the quotient $\mathbb Q_p/L\mathbb Z_p$ is **discrete and infinite**, not compact:
  $L\mathbb Z_p$ is open, not cocompact.  Thus the compact p-adic circle is the subgroup $L\mathbb Z_p$ itself, not a quotient by a lattice.
* The scale $L$ enters only through $|L|_p=p^{-m}$, $m=v_p(L)\in\mathbb Z$.  There is no continuous radius parameter in $\mathbb Q_p$.
* The discrete Prüfer group $\mathbb Q_p/\mathbb Z_p$ is not compact; its dual is $\mathbb Z_p$, so using it as
  momentum space gives a continuous p-adic momentum spectrum (local-zeta integrals such as Proposition 8), not a
  discrete KK tower.  The compact internal spaces are $L\mathbb Z_p$ and their finite quotients $C_n$.

The finite levels are the finite additive groups
$$C_n:=p^{-n}\mathbb Z_p/\mathbb Z_p\cong \mathbb Z_p/p^n\mathbb Z_p\cong \mathbb Z/p^n\mathbb Z,\qquad |C_n|=p^n,\qquad n\ge1 .$$
They are the duals of the shells $p^{-n}\mathbb Z_p/\mathbb Z_p$; equivalently, the characters of $\mathbb Z_p/p^n\mathbb Z_p$ are indexed by $p^{-n}\mathbb Z_p/\mathbb Z_p$.
The infinite compact circle is $\mathbb Z_p$ (scale $L=1$).

Fix the additive character $\psi:\mathbb Q_p\to\mathbb C^\times$,
$$\psi(x)=e^{2\pi i\{x\}_p},$$
where $\{x\}_p\in\mathbb Z[1/p]/\mathbb Z\subset\mathbb Q/\mathbb Z$ is the p-adic fractional part
(if $x=\sum_{j=-N}^\infty a_jp^j$ with $a_j\in\{0,\dots,p-1\}$, then $\{x\}_p=\sum_{j=-N}^{-1}a_jp^j+\mathbb Z$).
Then $\psi$ is trivial on $\mathbb Z_p$.  For $\xi\in\mathbb Q_p$ define the character of $\mathbb Z_p$
$$\chi_\xi(x):=\psi(\xi x),\qquad x\in\mathbb Z_p .$$
Since $\chi_\xi=\chi_{\xi'}$ iff $\xi-\xi'\in\mathbb Z_p$, the dual group is
$$\widehat{\mathbb Z_p}=\mathbb Q_p/\mathbb Z_p,$$
the discrete Prüfer $p$-group.  On $\mathbb Q_p/\mathbb Z_p$ the norm
$$|\xi|_p:=\begin{cases}0,&\xi=0,\\ p^n,& v_p(\xi)=-n<0,\end{cases}$$
is well-defined because adding an element of $\mathbb Z_p$ does not change the absolute value of an element with $|\xi|_p>1$.
For each $n\ge1$ there are
$$|\{\xi\in\mathbb Q_p/\mathbb Z_p:|\xi|_p=p^n\}|
=|p^{-n}\mathbb Z_p/\mathbb Z_p|-|p^{-(n-1)}\mathbb Z_p/\mathbb Z_p|
=p^n-p^{n-1}=(p-1)p^{n-1}$$
such characters; the class $0$ has $|\xi|_p=0$.

### 1.2 The compact Vladimirov fractional Laplacian

For $\alpha>0$ define the operator $D_\alpha$ on $L^2(\mathbb Z_p)$ by the Fourier multiplier
$$\widehat{D_\alpha f}(\xi)=|\xi|_p^\alpha\,\widehat f(\xi),
\qquad \widehat f(\xi)=\int_{\mathbb Z_p}f(x)\overline{\chi_\xi(x)}\,dx .$$
This is the compact-group version of the Vladimirov fractional Laplacian of order $\alpha$ (the symbol on the full
self-dual group $\mathbb Q_p$ is also $|\xi|_p^\alpha$).  On a finite level $C_n$ one defines $D_{\alpha,n}$
analogously with the finite character basis of $C_n$.

**Kaluza--Klein reduction.**  Let the external space be $\mathbb Q_p^d$ with a self-adjoint Fourier-multiplier
operator $L_{\mathrm{ext}}$ of symbol $|\tau|_p^\gamma$ ($\gamma>0$; for the p-adic Laplacian take $\gamma=2$).
For a scalar field $\Phi\in L^2(\mathbb Q_p^d\times S^1_p(L),\mu_L)$, Plancherel on the external factor and the
character expansion on the internal factor give the exact unitary decomposition
$$L^2(\mathbb Q_p^d\times L\mathbb Z_p)
\cong\int_{\mathbb Q_p^d}^{\oplus}\bigoplus_{\eta\in\mathbb Q_p/\mathbb Z_p}\mathbb C\,d\tau .$$
The internal operator $D_{\alpha,L}$ is unitarily equivalent to $|L|_p^{-\alpha}D_{\alpha,1}$ (see Proposition 7), and
$L_{\mathrm{ext}}\otimes1+1\otimes D_{\alpha,L}$ becomes multiplication by
$$|\tau|_p^\gamma+|L|_p^{-\alpha}|\eta|_p^\alpha .$$
The **KK tower** is therefore the discrete family of masses squared
$$m_\eta^2=|L|_p^{-\alpha}|\eta|_p^\alpha,\qquad \eta\in\mathbb Q_p/\mathbb Z_p,$$
with $|\eta|_p=p^n$ having multiplicity $(p-1)p^{n-1}$; the zero mode has $m_0=0$.
The finite-level KK reduction replaces $\mathbb Z_p$ by $C_n$ and truncates to $|\eta|_p\le p^n$.
This is an exact quadratic-form identity:
$$\frac12\int_{\mathbb Q_p^d\times L\mathbb Z_p}\overline{\Phi}(L_{\mathrm{ext}}+D_{\alpha,L})\Phi\,d\tau\,d\mu_L
=\frac12\sum_{\eta\in\mathbb Q_p/\mathbb Z_p}\int_{\mathbb Q_p^d}\overline{\phi_\eta}(L_{\mathrm{ext}}+m_\eta^2)\phi_\eta\,d\tau .$$

No p-adic positivity of a metric is used or claimed: the external and internal operators are defined by their
nonnegative Fourier symbols, and the above quadratic form is positive by construction.  This is the precise sense
in which a p-adic KK reduction exists; it is an $L^2$/spectral statement, not a Riemannian-geometric one.

### 1.3 Fourier--Plancherel on $\mathbb Z_p$

**Theorem 1 (character basis and spectrum).**
*(i)* The characters $\{\chi_\xi:\xi\in\mathbb Q_p/\mathbb Z_p\}$ form an orthonormal basis of $L^2(\mathbb Z_p,dx)$:
$$\langle\chi_\xi,\chi_\eta\rangle=\int_{\mathbb Z_p}\chi_\xi(x)\overline{\chi_\eta(x)}\,dx=\delta_{\xi\eta},$$
and for every $f\in L^2(\mathbb Z_p)$,
$$\|f\|_2^2=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}|\widehat f(\xi)|^2,\qquad
f=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}\widehat f(\xi)\chi_\xi\quad\text{in }L^2 .$$
*(ii)* For every $\alpha>0$, $D_\alpha=\sum_\xi|\xi|_p^\alpha\langle\cdot,\chi_\xi\rangle\chi_\xi$ is self-adjoint and nonnegative on the domain
$\mathcal D(D_\alpha)=\{f\in L^2:\sum_\xi|\xi|_p^{2\alpha}|\widehat f(\xi)|^2<\infty\}$, and has compact resolvent.
Its spectrum is
$$\sigma(D_\alpha)=\{0\}\cup\{p^{\alpha n}:n\ge1\},\qquad
\dim\ker(D_\alpha-p^{\alpha n}\mathbf 1)=(p-1)p^{n-1}.$$
*(iii)* At finite level $C_n\cong\mathbb Z/p^n\mathbb Z$, the operator $D_{\alpha,n}$ has spectrum
$\{0\}\cup\{p^{\alpha r}:1\le r\le n\}$ with the same multiplicities $(p-1)p^{r-1}$;
it is the compression of $D_\alpha$ to the characters with $|\xi|_p\le p^n$.

**Proof.**  *Characters.*  Continuity of $\chi_\xi$ and the duality $\widehat{\mathbb Z_p}=\mathbb Q_p/\mathbb Z_p$ follow
from the standard p-adic character theory; we only need the explicit quotient argument.  For a fixed $\xi$,
$\chi_\xi$ is trivial on $p^n\mathbb Z_p$ for $n$ large, so it factors through $C_n$.  On the finite abelian group
$C_n=\mathbb Z/p^n\mathbb Z$, the functions $x\mapsto e^{2\pi i a x/p^n}$, $a\in\mathbb Z/p^n\mathbb Z$, are the complete
orthonormal basis of the finite Fourier transform:
$$\frac1{p^n}\sum_{x\bmod p^n}e^{2\pi i(a-b)x/p^n}=\delta_{ab}.$$
In our parametrisation $\xi=a/p^n$ with $a\bmod p^n$, and $\chi_\xi(x)=e^{2\pi i a x/p^n}$; hence the characters with
$|\xi|_p\le p^n$ are exactly an orthonormal basis of $L^2(C_n)$ for the normalised counting measure, which pulls back
to the integral over $\mathbb Z_p$ on functions factoring through $C_n$.  Locally constant functions are dense in
$C(\mathbb Z_p)$ by compactness and uniform continuity, hence in $L^2(\mathbb Z_p)$; extending the finite-level
Parseval identity by isometry gives (i).

*Spectrum.*  In the orthonormal basis, $D_\alpha$ is multiplication by the diagonal sequence
$|\xi|_p^\alpha$ on $\ell^2(\mathbb Q_p/\mathbb Z_p)$; realness and nonnegativity of the sequence imply self-adjointness
and nonnegativity, and the stated domain is the diagonal domain.  Since $|\xi|_p^\alpha\to\infty$ and every eigenvalue
has finite multiplicity, the resolvent is a norm limit of finite-rank operators after ordering the shells, hence compact.
The multiplicity count was done in \S 1.1.  The finite-level statement is identical using the finite character basis
and the shells $r=1,\dots,n$.  $\square$

---

## 2. Heat kernel and trace

For $t>0$ let $e^{-tD_\alpha}$ be the heat semigroup.  Since the eigenvalues grow geometrically, it is trace class
for every $t>0$.

**Theorem 2 (heat kernel and trace).**
*(a)* The series
$$K_t(x,y):=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}e^{-t|\xi|_p^\alpha}\chi_\xi(x)\overline{\chi_\xi(y)}$$
converges absolutely and uniformly on $\mathbb Z_p\times\mathbb Z_p$.  It is the integral kernel of $e^{-tD_\alpha}$,
and $K_t(x,y)=\kappa_t(x-y)$ with
$$\kappa_t(z)=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}e^{-t|\xi|_p^\alpha}\chi_\xi(z).$$
*(b)* The operator $e^{-tD_\alpha}$ is trace class and
$$\operatorname{Tr}(e^{-tD_\alpha})=\kappa_t(0)
=1+\sum_{n\ge1}(p-1)p^{n-1}e^{-t p^{\alpha n}}=:1+\operatorname{Tr}^*(e^{-tD_\alpha})<\infty .$$
*(c)* At finite level $n$,
$$\operatorname{Tr}_n(t)=1+\sum_{r=1}^n(p-1)p^{r-1}e^{-t p^{\alpha r}}\uparrow \operatorname{Tr}(e^{-tD_\alpha})\quad(n\to\infty)$$
for every fixed $t>0$.  The reduced traces converge as $n\to\infty$, and for $\Re s>1/\alpha$,
$$\zeta_{\alpha,n}(s):=\sum_{r=1}^n(p-1)p^{r-1}p^{-\alpha rs}
\longrightarrow \zeta_\alpha(s):=\sum_{r=1}^\infty(p-1)p^{r-1}p^{-\alpha rs}
=\frac{p-1}{p^{\alpha s}-p}.$$

**Proof.**  For $t>0$ and $N\ge1$, the tail of the series is bounded by
$$\sum_{n>N}(p-1)p^{n-1}e^{-t p^{\alpha n}}\le
\sum_{n>N}(p-1)p^{n-1}e^{-t p^{\alpha(N+1)}}e^{-(p^{\alpha(n-N-1)}-1)t p^{\alpha(N+1)}}$$
and the logarithms of the summands satisfy $\log p^{n-1}-t p^{\alpha n}\to-\infty$; hence convergence.
Since $|\chi_\xi|=1$, absolute convergence gives uniform convergence and continuity.  Applying $e^{-tD_\alpha}$ to a
locally constant $f$ (finite sum in $\xi$) and integrating against the kernel gives the identity
$$(e^{-tD_\alpha}f)(x)=\int_{\mathbb Z_p}K_t(x,y)f(y)\,dy,$$
and both sides extend to all $L^2$ by boundedness and density.  Trace class follows from
$\sum_\xi e^{-t|\xi|_p^\alpha}<\infty$, and the trace of an integral operator with continuous kernel is
$\int_{\mathbb Z_p}K_t(x,x)dx=\kappa_t(0)$ because $dx$ is a probability measure and $K_t(x,x)=\kappa_t(0)$.
The finite-level statements are immediate from the eigenvalue list; monotone convergence gives the limits.  $\square$

The next identity is a useful exact p-adic theta-function formula.

**Theorem 3 (off-diagonal heat kernel).**  For $z\in\mathbb Z_p\setminus\{0\}$ with $m=v_p(z)\ge0$,
$$\boxed{\ \kappa_t(z)=1+\sum_{r=1}^m(p-1)p^{r-1}e^{-tp^{\alpha r}}
-p^m e^{-tp^{\alpha(m+1)}}\ }$$
and $\kappa_t(0)=1+\sum_{r\ge1}(p-1)p^{r-1}e^{-tp^{\alpha r}}$.
In particular $\kappa_t$ depends only on $v_p(z)$ on $\mathbb Z_p\setminus\{0\}$,
$\kappa_t(z)=1-e^{-tp^\alpha}$ for $v_p(z)=0$ (units), and $\kappa_t$ is continuous at $0$.
At finite level $n$, with $v_p(0):=\infty$, the kernel is
$$K_{t,n}(z)=1+\sum_{r=1}^{\min(v_p(z),n)}(p-1)p^{r-1}e^{-tp^{\alpha r}}
-\mathbf 1_{v_p(z)<n}\,p^{v_p(z)}e^{-tp^{\alpha(v_p(z)+1)}},
$$
with $K_{t,n}(0)=\operatorname{Tr}_n(t)$ (where $z\equiv0\pmod{p^n}$).

**Proof.**  For $r\ge0$ put
$$S_r(z):=\sum_{\xi\in p^{-r}\mathbb Z_p/\mathbb Z_p}\chi_\xi(z).$$
Writing $\xi=a/p^r$ ($a\bmod p^r$) and noting that $\chi_\xi(z)=e^{2\pi i a z/p^r}$ is well-defined for $z\in\mathbb Z_p$
(and depends on $z\bmod p^r$), the finite geometric sum gives
$$S_r(z)=\begin{cases}p^r,&z\in p^r\mathbb Z_p,\\0,&z\notin p^r\mathbb Z_p.\end{cases}$$
The shell $\{|\xi|_p=p^r\}$ is the difference of the balls $p^{-r}\mathbb Z_p/\mathbb Z_p$ and
$p^{-(r-1)}\mathbb Z_p/\mathbb Z_p$, so its character sum is $S_r(z)-S_{r-1}(z)$.  If $z\ne0$ and
$m=v_p(z)<\infty$, then $S_r(z)=p^r$ for $r\le m$ and $S_r(z)=0$ for $r>m$.  Hence
$S_r-S_{r-1}=(p-1)p^{r-1}$ for $1\le r\le m$, $S_{m+1}-S_m=-p^m$, and $S_r-S_{r-1}=0$ for $r\ge m+2$.
Inserting these shell sums into the uniformly convergent series for $\kappa_t(z)$ gives the boxed formula.
For $z=0$ one has $S_r(0)=p^r$ for all $r$, so every shell sum is $(p-1)p^{r-1}$.  The finite-level formula is the
same computation with the sum truncated at $r=n$.  Continuity at $0$ follows from
$$\kappa_t(0)-\kappa_t(z)=\sum_{r\ge m+1}(p-1)p^{r-1}e^{-tp^{\alpha r}}
+p^m e^{-tp^{\alpha(m+1)}}\longrightarrow0\qquad(m=v_p(z)\to\infty). \qquad\square$$

Two checks from the formula: averaging $\kappa_t$ over $\mathbb Z_p$ extracts the trivial character,
$\int_{\mathbb Z_p}\kappa_t(z)\,dz=1$; and for fixed $z\ne0$, $\kappa_t(z)\to0$ as $t\to0^+$, while
$\kappa_t(0)\to\infty$ like a log-periodically modulated $t^{-1/\alpha}$ (Theorem 4 below).

---

## 3. Weyl law with log-periodic fluctuations

The standard archimedean Weyl law has a constant leading coefficient.  Here the geometric eigenvalue growth
$p^{\alpha n}$ together with multiplicative multiplicities $(p-1)p^{n-1}$ produces an exact periodic oscillation
in the logarithm of the energy.

**Theorem 4 (Weyl law and log-periodic asymptotic).**  Let
$N(T):=\operatorname{Tr}\mathbf 1_{[0,T]}(D_\alpha)$ be the counting function with multiplicity.
*(i)* For $0\le T<p^\alpha$, $N(T)=1$.  For $T\ge p^\alpha$,
$$N(T)=p^{\lfloor \frac1\alpha\log_p T\rfloor},\qquad
\frac{N(T)}{T^{1/\alpha}}=p^{-\{\frac1\alpha\log_p T\}},$$
where $\{x\}=x-\lfloor x\rfloor$.  Equivalently $N(p^\alpha T)=pN(T)$ for $T\ge p^\alpha$.
The set of limit points of $N(T)/T^{1/\alpha}$ as $T\to\infty$ is the interval $[p^{-1},1]$; in particular the ratio does not converge.

*(ii)* Put $f(u):=p^u e^{-p^{\alpha u}}$ and
$$F(y):=\sum_{m\in\mathbb Z}f(m+y),\qquad y\in\mathbb R .$$
Then $F$ is smooth, $1$-periodic, positive, and
$$t^{1/\alpha}\operatorname{Tr}(e^{-tD_\alpha})
=\frac{p-1}{p}F\!\left(\frac1\alpha\log_p t\right)+o(1)\qquad(t\to0^+) .$$
More precisely, the error is $O(t^{1/\alpha})$ plus the tail of $F$ over $m\le0$; hence
$$t^{1/\alpha}\operatorname{Tr}(e^{-tD_\alpha})-\frac{p-1}{p}F\!\left(\frac1\alpha\log_p t\right)\longrightarrow0 .$$
The limit points as $t\to0^+$ form the closed interval
$\frac{p-1}{p}[\min F,\max F]$ with $\min F<\max F$.

*(iii)* The Fourier coefficients of $F$ are
$$\widehat F(k)=\int_0^1F(y)e^{-2\pi i k y}\,dy
=\frac{1}{\alpha\log p}\,
\Gamma\!\left(\frac1\alpha-\frac{2\pi i k}{\alpha\log p}\right),\qquad k\in\mathbb Z .$$
All are nonzero, so $F$ is nonconstant; its mean is
$$\widehat F(0)=\frac{\Gamma(1/\alpha)}{\alpha\log p}>0,$$
and the logarithmic mean of the Weyl coefficient is
$$\frac{p-1}{p}\frac{\Gamma(1/\alpha)}{\alpha\log p}.$$

**Proof.**  *(i)* The nonzero eigenvalues are $p^{\alpha r}$ with multiplicity $(p-1)p^{r-1}$, so for $T\ge p^\alpha$,
$N(T)=1+\sum_{r=1}^{M}(p-1)p^{r-1}=1+(p^M-1)=p^M$, where $M=\lfloor \frac1\alpha\log_p T\rfloor$.
Then $T^{1/\alpha}=p^{M+\{ \frac1\alpha\log_p T\}}$, proving the ratio formula and the limit-point set
$[p^{-1},1]$ (as the fractional part takes values dense in $[0,1]$).

*(ii)* With $y=\frac1\alpha\log_p t$ we have $t=p^{\alpha y}$ and
$$t^{1/\alpha}\operatorname{Tr}(e^{-tD_\alpha})
=p^y\left(1+\sum_{n\ge1}(p-1)p^{n-1}e^{-p^{\alpha(n+y)}}\right)
=p^y+\frac{p-1}{p}\sum_{n\ge1}p^{n+y}e^{-p^{\alpha(n+y)}} .$$
The first term $p^y\to0$ as $y\to-\infty$ ($t\to0$).  Set $f(u)=p^u e^{-p^{\alpha u}}$.  Since
$f\in\mathcal S(\mathbb R)$ (as $u\to-\infty$ it is $O(p^u)$, and as $u\to+\infty$ it decays faster than any
exponential), the two-sided sum $F(y)=\sum_{m\in\mathbb Z}f(m+y)$ converges absolutely and uniformly with all
derivatives.  For $y\le-1$,
$$\sum_{m\le0}f(m+y)\le\sum_{k\ge0}p^{y-k}=\frac{p^y}{1-p^{-1}}\to0\qquad(y\to-\infty),$$
so $\sum_{n\ge1}f(n+y)=F(y)+o(1)$ as $y\to-\infty$.  This proves the asymptotic and the claimed error form.
The positivity and periodicity are immediate.  The limit points follow from periodicity of $F$ and the fact that
$\frac1\alpha\log_p t$ runs through all residue classes mod $1$ as $t\to0^+$, subdividing any sequence into subsequences.

*(iii)* By Poisson summation for the Schwartz function $f$,
$$F(y)=\sum_{k\in\mathbb Z}\widehat f(k)e^{2\pi i k y},\qquad
\widehat f(k)=\int_{\mathbb R}p^u e^{-p^{\alpha u}}e^{-2\pi i k u}\,du .$$
Substitute $v=p^{\alpha u}=e^{\alpha\log p\,u}$.  Then $u=\frac{\log v}{\alpha\log p}$, $du=\frac{dv}{\alpha\log p\,v}$,
and $p^u=v^{1/\alpha}$, so
$$\widehat f(k)=\frac{1}{\alpha\log p}\int_0^\infty
v^{\frac1\alpha-1-\frac{2\pi i k}{\alpha\log p}}e^{-v}\,dv
=\frac{1}{\alpha\log p}\Gamma\!\left(\frac1\alpha-\frac{2\pi i k}{\alpha\log p}\right).$$
The Gamma function has no zeros, so $\widehat F(k)\neq0$ for every $k$; in particular $F$ is not constant.
The mean is the $k=0$ coefficient.  $\square$

**Remark (comparison with the real circle).**  For the real circle of radius $R$ (modes $k/R$, Laplacian
eigenvalues $k^2/R^2$), the theta modular transformation gives
$$\sum_{k\in\mathbb Z}e^{-t k^2/R^2}
=R\sqrt{\frac{\pi}{t}}\sum_{n\in\mathbb Z}e^{-\pi^2R^2n^2/t},$$
hence $\sqrt t\,\operatorname{Tr}_{\mathbb R}(t)\to R\sqrt\pi$ monotonically as $t\to0^+$: the Weyl coefficient
is a constant.  For the p-adic circle with $\alpha=2$ the exponent $t^{-1/2}$ is the same (spectral dimension
$2/\alpha=1$ in both cases), but the coefficient is the nonconstant periodic function
$\frac{p-1}{p}F(\frac12\log_p t)$ of Theorem 4.  Its mean is
$\frac{p-1}{p}\frac{\sqrt\pi}{2\log p}$, and its oscillation amplitude grows with $p$ (Table 1).

**Table 1 (certified numerics from `checks.py`).**  The periodic coefficient
$G(y):=\frac{p-1}{p}F(y)$ sampled on $64$ equispaced points $y\in[0,1)$; the mean is the exact formula
$\frac{p-1}{p}\frac{\Gamma(1/\alpha)}{\alpha\log p}$.  The script also verifies the Fourier expansion against
the direct two-sided sum to better than $10^{-35}$ (all entries had error $\lesssim10^{-41}$).

| $p$ | $\alpha$ | mean formula | sampled min | sampled max | max/min |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 0.721347520444 | 0.721340390753 | 0.721354650146 | 1.0000198 |
| 2 | 2 | 0.639277595226 | 0.637816200159 | 0.640741352105 | 1.0045862 |
| 3 | 1 | 0.606826151085 | 0.605913798139 | 0.607738700746 | 1.0030118 |
| 3 | 2 | 0.537785674160 | 0.520620686253 | 0.554672360145 | 1.0654059 |
| 5 | 1 | 0.497067947648 | 0.486377089004 | 0.507757564846 | 1.0439586 |
| 5 | 2 | 0.440514998985 | 0.379898474982 | 0.496341627546 | 1.3065112 |

For $p=2,\alpha=1$ the oscillation is tiny (the first Fourier coefficient is exponentially small for small $p$ and
large $\alpha$), while for $p=5,\alpha=2$ it is about $30\%$ peak-to-peak relative to the minimum.  The sampled
extrema are numerical values on a grid; the analytic nonconstancy is proved in Theorem 4(iii).

**Certified tail bound used in `checks.py`.**  For $t>0$, $N\ge1$ and $c=t p^{\alpha(N+1)}$ with $c\alpha>1$,
$$0\le \operatorname{Tr}^*(e^{-tD_\alpha})-\sum_{n=1}^N(p-1)p^{n-1}e^{-tp^{\alpha n}}
\le \frac{(p-1)p^N e^{-c}}{1-p^{1-c\alpha}}.$$
Indeed, for $n=N+1+k$ one has $p^{\alpha n}=p^{\alpha(N+1)}p^{\alpha k}$ and
$p^{\alpha k}=e^{\alpha k\log p}\ge1+\alpha k\log p$, so the tail is bounded by the geometric series
$\sum_{k\ge0}(p-1)p^{N+k}e^{-c}p^{-c\alpha k}$.  This is the rigorous enclosure used for all heat-trace values.

---

## 4. Spectral zeta function

### 4.1 The infinite-level zeta

**Theorem 5 (spectral zeta).**  Define, for $\Re s>1/\alpha$,
$$\zeta_\alpha(s):=\sum_{\lambda\in\sigma(D_\alpha)\setminus\{0\}}\lambda^{-s}
=\sum_{n\ge1}(p-1)p^{n-1}p^{-\alpha ns}.$$
Then:

*(i)* $\displaystyle \zeta_\alpha(s)=\frac{p-1}{p^{\alpha s}-p}$.

*(ii)* $\zeta_\alpha$ extends meromorphically to $\mathbb C$ with simple poles at
$$s_k=\frac1\alpha+\frac{2\pi i k}{\alpha\log p},\qquad k\in\mathbb Z,$$
all with residue
$$\operatorname*{Res}_{s=s_k}\zeta_\alpha(s)=\frac{p-1}{p\alpha\log p}>0 .$$
There are no zeros: $\zeta_\alpha(s)\ne0$ for all $s$ in its domain of meromorphy.

*(iii)* $\zeta_\alpha$ is periodic, $\zeta_\alpha(s+\frac{2\pi i}{\alpha\log p})=\zeta_\alpha(s)$, and
$$\lim_{\Re s\to+\infty}\zeta_\alpha(s)=0,\qquad
\lim_{\Re s\to-\infty}\zeta_\alpha(s)=-\frac{p-1}{p}.$$

*(iv)* The reflection identity
$$\boxed{\ \zeta_\alpha\!\left(\frac2\alpha-s\right)=-p^{\alpha s-1}\zeta_\alpha(s)\ }$$
holds wherever both sides are defined.

*(v)* For $\Re s>1/\alpha$, the Mellin transform of the reduced trace is
$$\int_0^\infty t^{s-1}\operatorname{Tr}^*(e^{-tD_\alpha})\,dt
=\Gamma(s)\zeta_\alpha(s)=\Gamma(s)\frac{p-1}{p^{\alpha s}-p}.$$

**Proof.**  Since $p^{\alpha s}=e^{\alpha s\log p}$ is entire and never zero,
$$\sum_{n\ge1}(p-1)p^{n-1}p^{-\alpha ns}
=\frac{p-1}{p}\sum_{n\ge1}\bigl(p^{1-\alpha s}\bigr)^n
=\frac{p-1}{p}\frac{p^{1-\alpha s}}{1-p^{1-\alpha s}}
=\frac{p-1}{p^{\alpha s}-p},$$
absolutely for $\Re(\alpha s-1)>0$, i.e. $\Re s>1/\alpha$.  The right-hand side is a quotient of entire
functions; its only possible singularities are the zeros of $p^{\alpha s}-p$, namely
$\alpha s\log p=\log p+2\pi i k$, $s=s_k$, where the numerator $p-1$ is nonzero.  The derivative of the
denominator is $\alpha\log p\,p^{\alpha s}$, which at $s_k$ equals $\alpha\log p\cdot p$; hence the residue is
$(p-1)/(p\alpha\log p)$.  The numerator never vanishes, so there are no zeros.  Periodicity and limits are immediate
from $p^{\alpha(s+T)}=p^{\alpha s}$ and from $p^{\alpha s}\to\infty$ or $0$ as $\Re s\to\pm\infty$.
For (iv), put $u=p^{\alpha s}$.  Then
$$\zeta_\alpha\!\left(\frac2\alpha-s\right)
=\frac{p-1}{p^{2-\alpha s}-p}
=\frac{p-1}{p^2/u-p}
=\frac{(p-1)u}{p(p-u)}
=-\frac{u}{p}\frac{p-1}{u-p}
=-p^{\alpha s-1}\zeta_\alpha(s).$$
Finally, for (v), absolute convergence for $\Re s>1/\alpha$ permits termwise Mellin integration:
$$\int_0^\infty t^{s-1}\sum_{n\ge1}(p-1)p^{n-1}e^{-tp^{\alpha n}}\,dt
=\Gamma(s)\sum_{n\ge1}(p-1)p^{n-1}p^{-\alpha ns}
=\Gamma(s)\zeta_\alpha(s),$$
because $\int_0^\infty t^{s-1}e^{-t\lambda}dt=\Gamma(s)\lambda^{-s}$ for $\Re s>0$ and the sum converges for
$\Re s>1/\alpha$ (Tonelli/Fubini).  The zero mode must be removed: the full trace has the constant zero-mode
contribution $1$, whose Mellin integral diverges at $t=\infty$.  $\square$

**Remarks.**

* A single Euler factor.  Up to an elementary factor,
  $$\zeta_\alpha(s)=\frac{p-1}{p^{\alpha s}}\cdot\frac1{1-p^{1-\alpha s}}$$
  is precisely the local Euler factor at $p$ in the variable $\alpha s-1$ (with the prefactor $(p-1)$).  It is not a product over external primes, in contrast with $2R^{2s}\zeta_{\mathbb R}(2s)$ (see \S 6).
* The reflection center of (iv) is the fixed point $s=1/\alpha$ of $s\mapsto 2/\alpha-s$, which is also the real pole line.  The archimedean completed spectral zeta $\xi(2s)$ is instead symmetric under $s\mapsto 1/2-s$ (center $1/4$); there is no Gamma factor in (iv).

### 4.2 Finite-level zeta: entire continuation, zeros and functional equation

**Theorem 6 (finite level).**  For $n\ge1$ define
$$\zeta_{\alpha,n}(s):=\sum_{r=1}^n(p-1)p^{r-1}p^{-\alpha rs}.$$
*(i)* The sum is entire and, with $z:=p^{1-\alpha s}$ and $C:=(p-1)/p$,
$$\zeta_{\alpha,n}(s)
=C\sum_{r=1}^n z^r
=C\frac{z(1-z^n)}{1-z}
=\frac{p-1}{p^{\alpha s}-p}\bigl(1-p^{n(1-\alpha s)}\bigr).$$
The apparent singularities at $z=1$ (i.e. $p^{1-\alpha s}=1$) are removable, with value
$$\zeta_{\alpha,n}\!\left(\frac1\alpha\right)=\frac{p-1}{p}\,n .$$
*(ii)* The zeros of $\zeta_{\alpha,n}$ are exactly
$$s=\frac1\alpha\left(1-\frac{2\pi i m}{n\log p}\right),\qquad
m\in\mathbb Z,\quad n\nmid m .$$
They all lie on the vertical line $\Re s=1/\alpha$.

*(iii)* The functional equation
$$\zeta_{\alpha,n}\!\left(\frac2\alpha-s\right)=p^{(n+1)(\alpha s-1)}\zeta_{\alpha,n}(s)$$
holds identically; equivalently
$$\widetilde\zeta_{\alpha,n}(s):=p^{\frac{n+1}{2}(\alpha s-1)}\zeta_{\alpha,n}(s)$$
satisfies $\widetilde\zeta_{\alpha,n}(2/\alpha-s)=\widetilde\zeta_{\alpha,n}(s)$.

*(iv)* For fixed $s$ with $\Re s>1/\alpha$, $\zeta_{\alpha,n}(s)\to\zeta_\alpha(s)$ as $n\to\infty$.
The zeros of $\zeta_{\alpha,n}$ on $\Re s=1/\alpha$ become dense in that line as $n\to\infty$, and for each fixed
$k\in\mathbb Z$ the zeros with $m=nk+1$ converge to the pole
$s_k=\frac1\alpha+\frac{2\pi i k}{\alpha\log p}$ of $\zeta_\alpha$.  Thus the infinite-level zeta has no zeros:
its zeros have migrated into the pole line.

**Proof.**  (i) is the finite geometric sum
$\sum_{r=1}^n z^r=z(1-z^n)/(1-z)$; at $z=1$ its value is $n$, and $C n=(p-1)n/p$.
(ii) $Cz\ne0$ for every finite $s$, and $1-z=0$ is removable; the remaining zeros are $z^n=1$, $z\ne1$, which
translates to $1-\alpha s=\frac{2\pi i m}{n\log p}$, $m\in\mathbb Z$, $m/n\notin\mathbb Z$, i.e. $n\nmid m$.
(iii) Under $s\mapsto 2/\alpha-s$, $z=p^{1-\alpha s}$ goes to
$p^{1-2+\alpha s}=p^{\alpha s-1}=1/z$.  With $C=(p-1)/p$,
$$\zeta_{\alpha,n}\!\left(\frac2\alpha-s\right)
=C\sum_{r=1}^n z^{-r}
=C z^{-n}\sum_{j=0}^{n-1}z^j
=Cz^{-n}\frac{1-z^n}{1-z}
=z^{-n-1}\zeta_{\alpha,n}(s).$$
Since $z^{-n-1}=p^{(n+1)(\alpha s-1)}$, this is (iii).  (iv) For $\Re s>1/\alpha$, $|p^{1-\alpha s}|<1$, so
$\zeta_{\alpha,n}(s)=C\sum_{r=1}^n z^r\to C z/(1-z)=\zeta_\alpha(s)$ geometrically.  The zero formula is (ii);
taking $m_n=nk+1$ (which is not divisible by $n$) gives
$$s=\frac1\alpha\left(1-\frac{2\pi i(nk+1)}{n\log p}\right)
=\frac1\alpha+\frac{2\pi i k}{\alpha\log p}-\frac{2\pi i}{\alpha n\log p}\longrightarrow s_k .$$
No zeros of $\zeta_\alpha$ exist by Theorem 5, so the limiting zeros must tend to the poles (or to infinity); the
explicit sequence shows they accumulate at every pole.  $\square$

### 4.3 Scale law and local p-adic Mellin integral

**Proposition 7 (scale law).**  Let $L\in\mathbb Q_p^\times$ and $S^1_p(L)=L\mathbb Z_p$ with probability Haar
measure.  Under the isomorphism $L\mathbb Z_p\cong\mathbb Z_p$, $x=Ly$, the operator $D_{\alpha,L}$ is unitarily
equivalent to $|L|_p^{-\alpha}D_{\alpha,1}$.  Consequently
$$\sigma(D_{\alpha,L})=\{0\}\cup\{|L|_p^{-\alpha}p^{\alpha n}:n\ge1\},\qquad
\operatorname{Tr}_{L}(e^{-tD_{\alpha,L}})=\operatorname{Tr}_{1}(e^{-t|L|_p^{-\alpha}D_{\alpha,1}}),$$
$$\zeta_{\alpha,L}(s)=|L|_p^{\alpha s}\zeta_\alpha(s).$$
If $L=p^m$, this is the shift $p^{\alpha(n+m)}$ of the tower; only $m=v_p(L)$ matters.

**Proof.**  If $x=Ly$, characters of $L\mathbb Z_p$ are $\chi_\xi(Ly)=\psi(\xi Ly)=\chi_{\xi L}(y)$ with
$\xi L\in\mathbb Q_p/\mathbb Z_p$, and $|\xi|_p=|L|_p^{-1}|\xi L|_p$.  Thus the eigenvalue of $D_{\alpha,L}$ is
$|L|_p^{-\alpha}|\xi L|_p^\alpha$, and summing over $\xi L$ gives the scaling formulas.  $\square$

Compare the real circle: $S^1(R)$ of radius $R$ (modes $k/R$) has
$\operatorname{Tr}_R(t)=\operatorname{Tr}_1(t/R^2)$ and $\zeta_R(s)=R^{2s}\zeta_1(s)$.  The p-adic formula
replaces the continuous $R^2$ by the discrete $|L|_p^{-\alpha}=p^{m\alpha}$.

**Proposition 8 (p-adic Mellin integral over $\mathbb Z_p$).**  For $\Re s>-1$,
$$\int_{\mathbb Z_p}|x|_p^s\,dx=\frac{1-p^{-1}}{1-p^{-1-s}}.$$
For $\Re s<-1$ the same computation over $\mathbb Q_p\setminus\mathbb Z_p$ gives
$$\int_{\mathbb Q_p\setminus\mathbb Z_p}|x|_p^s\,dx=\frac{(1-p^{-1})p^{s+1}}{1-p^{s+1}},$$
convergent only for $\Re s<-1$; in particular there is no nonempty vertical strip in which the integral over all of
$\mathbb Q_p$ converges.  The integral over $\mathbb Q_p$ must be split or cut off.

**Proof.**  Partition by annuli $v_p(x)=k$.  The measure of $\{x:v_p(x)=k\}$ is $(1-p^{-1})p^{-k}$ and
$|x|_p^s=p^{-ks}$.  Over $k\ge0$ this sums to
$$(1-p^{-1})\sum_{k\ge0}p^{-k(s+1)}=\frac{1-p^{-1}}{1-p^{-1-s}},\qquad \Re s>-1 .$$
Over $k\le-1$ the sum is $(1-p^{-1})\sum_{j\ge1}p^{j(s+1)}$, which converges only for $\Re s<-1$.  There is no overlap
of the two half-planes.  $\square$

Thus the p-adic local zeta $\int_{\mathbb Z_p}|x|_p^s dx$ (poles at $s=-1+2\pi i k/\log p$) is a different
object from the spectral zeta $\zeta_\alpha(s)$ (poles at $s=1/\alpha+2\pi i k/(\alpha\log p)$); the spectral zeta
converges because the dual group is discrete with exponentially growing multiplicities, not because of decay of
$|x|_p^s$ at infinity.

---

## 5. p-adic interpolation, Mahler expansion and Newton polygons

### 5.1 Sharp obstruction to p-adic interpolation

For $\alpha\in\mathbb Z_{>0}$ the values of $\zeta_\alpha$ at integers are rational numbers and may be viewed in
$\mathbb Q_p$.

**Theorem 9 (no p-adic interpolation).**  Let $\alpha\in\mathbb Z_{>0}$ and $p$ prime.
*(a) Positive integers.*  For every integer $m\ge0$ with (if $\alpha=1$) $m\ne1$ (the pole), and every sequence
$m_j=m+p^j$ ($j\to\infty$),
$$m_j\longrightarrow m\quad\text{in }\mathbb Z_p,\qquad
\zeta_\alpha(m_j)\longrightarrow-\frac{p-1}{p}\quad\text{in }\mathbb Q_p,$$
whereas
$$\zeta_\alpha(m)\ne-\frac{p-1}{p}\qquad\text{for every finite }m\text{ with }\alpha m>1 .$$
More quantitatively, for $s\ge1$ with $\alpha s>1$,
$$v_p\!\left(\zeta_\alpha(s)+\frac{p-1}{p}\right)=\alpha s-2 .$$

*(b) Negative integers.*  For every $m\ge0$,
$$\zeta_\alpha(-m)=\frac{(p-1)p^{\alpha m}}{1-p^{\alpha m+1}},\qquad
v_p\bigl(\zeta_\alpha(-m)\bigr)=\alpha m,$$
and along $m_j=m+p^j$,
$$v_p\bigl(\zeta_\alpha(-m_j)\bigr)=\alpha m_j\longrightarrow\infty,\qquad
\zeta_\alpha(-m_j)\longrightarrow0\quad\text{in }\mathbb Q_p,$$
whereas $\zeta_\alpha(-m)\ne0$.

*(c) No continuous or analytic interpolation.*  Let $U\subset\mathbb Z_p$ be any nonempty open set.
There is no continuous function $F:U\to\mathbb Q_p$ such that $F(m)=\zeta_\alpha(m)$ for all integers
$m\in U\cap\mathbb Z_{\ge0}$ (away from the pole), and there is no continuous $F:U\to\mathbb Q_p$ such that
$F(m)=\zeta_\alpha(-m)$ for all $m\in U\cap\mathbb Z_{\ge0}$.
More strongly, if $w:U\to\mathbb Q_p$ is continuous and not identically zero, then neither
$m\mapsto w(m)\zeta_\alpha(m)$ nor $m\mapsto w(m)\zeta_\alpha(-m)$ can be continuous on $U\cap\mathbb Z_{\ge0}$
with the p-adic topology.

**Proof.**  For (a), write
$$\zeta_\alpha(s)=\frac{p-1}{p^{\alpha s}-p}
=\frac{p-1}{p}\cdot\frac{1}{p^{\alpha s-1}-1}\qquad(\alpha s>1).$$
If $s=m+p^j$ is a large positive integer, then $p^{\alpha s-1}=p^{\alpha(m+p^j)-1}\to0$ in $\mathbb Q_p$, so
$\zeta_\alpha(s)\to\frac{p-1}{p}\cdot\frac1{-1}=-\frac{p-1}{p}$.  At a finite $m\ge1$,
$\zeta_\alpha(m)=-\frac{p-1}{p}$ would imply $p^{\alpha m-1}-1=-1$, i.e. $p^{\alpha m-1}=0$, impossible; for
$m=0$, $\zeta_\alpha(0)=\frac{p-1}{1-p}=-1\ne-\frac{p-1}{p}$.  The valuation formula follows from
$$\zeta_\alpha(s)+\frac{p-1}{p}
=\frac{(p-1)p^{\alpha s-1}}{p(p^{\alpha s-1}-1)},$$
whose denominator is a unit times $p$ for $\alpha s>1$, while $v_p(p^{\alpha s-1})=\alpha s-1$; hence
$v_p=\alpha s-1-1=\alpha s-2$.

For (b), from $\zeta_\alpha(s)=\frac{p-1}{p}(p^{\alpha s-1}-1)^{-1}$ at $s=-m$ one gets
$p^{\alpha(-m)-1}$ and the algebra gives
$\zeta_\alpha(-m)=\frac{(p-1)p^{\alpha m}}{1-p^{\alpha m+1}}$ (equivalently multiply numerator and denominator of
$\frac{p-1}{p^{-\alpha m}-p}$ by $p^{\alpha m}$).  The denominator $1-p^{\alpha m+1}$ is a $p$-adic unit and the
numerator has valuation $\alpha m$, giving the valuation formula and the limit $0$ along $m_j\to\infty$ (in the
ordinary sense $m_j\to\infty$, hence $p^{\alpha m_j}\to0$ p-adically, while $m_j\to m$ in $\mathbb Z_p$).
Finally, for (c), every nonempty open $U\subset\mathbb Z_p$ contains infinitely many nonnegative integers.
Take $m\in U\cap\mathbb Z_{\ge0}$ avoiding the possible pole.  Since $m+p^j\to m$ in $\mathbb Z_p$ and
$m+p^j\in U$ for large $j$, continuity would force the value at $m$ to equal the limit along $m+p^j$; the two
values are different by (a) and (b).  For a weight $w$, continuity gives
$w(m+p^j)\zeta_\alpha(m+p^j)\to w(m)\left(-\frac{p-1}{p}\right)$ in case (a), which would have to equal
$w(m)\zeta_\alpha(m)$; since $\zeta_\alpha(m)\ne-\frac{p-1}{p}$, this forces $w(m)=0$ for every sufficiently
large $m$, and density of the integers in $U$ forces $w\equiv0$ on $U$.  The negative case is identical with limit
$0$ and $\zeta_\alpha(-m)\ne0$.  $\square$

**Corollary 10 (no Amice/Mahler/Kubota--Leopoldt analogue).**  There is no locally analytic (Amice) function
on any residue class of $\mathbb Z_p$ interpolating the integer values $\zeta_\alpha(\pm m)$; a fortiori there
is no Kubota--Leopoldt-type p-adic L-function for this spectral zeta.  This is a genuine obstruction, not a
normalisation artifact: any continuous weight on an open set is either zero or destroys continuity.

The mechanism is the p-adic discontinuity of $s\mapsto p^{\alpha s}$: although $m+p^j\to m$ p-adically, the
archimedean exponential $p^{\alpha(m+p^j)}$ does not tend to $p^{\alpha m}$ p-adically but to $0$ (since
$p^{j}\to0$ p-adically makes the exponent large in the ordinary sense).  The archimedean zeta
$\zeta_{\mathbb R}(1-n)$ avoids this because its interpolation variable is $n$ in a polynomial/character
$n\mapsto n^{-s}$ with $n$ a p-adic unit; here the base $p$ itself is the uniformiser.

### 5.2 The one positive p-adic statement: the pole line in the level

Although the spectral zeta cannot be interpolated in $s$, the finite-level zeta at the reflection center has a
linear dependence on the level $n$.

**Proposition 11 (Mahler expansion at $s=1/\alpha$).**  For every $n\ge1$,
$$\zeta_{\alpha,n}\!\left(\frac1\alpha\right)=\frac{p-1}{p}\,n .$$
Consequently, as a function of the level $n\in\mathbb Z_{\ge0}$, it extends continuously (indeed analytically) to
$n\in\mathbb Z_p$ by $f(n)=\frac{p-1}{p}n$, with Mahler expansion
$$f(n)=\frac{p-1}{p}\binom{n}{1},\qquad a_0=0,\quad a_1=\frac{p-1}{p},\quad a_k=0\ (k\ge2).$$

**Proof.**  At $s=1/\alpha$, $p^{-\alpha rs}=p^{-r}$, so
$\sum_{r=1}^n(p-1)p^{r-1}p^{-r}=\frac{p-1}{p}\sum_{r=1}^n1=\frac{p-1}{p}n$.  The Mahler expansion of the
identity function on $\mathbb Z_p$ is $\binom{n}{1}=n$.  $\square$

The residue of $\zeta_\alpha$ at $s=1/\alpha$ is $\frac{p-1}{p\alpha\log p}$, involving the archimedean
$\log p$ and not a p-adic rational; thus the limit $n\to\infty$ of the finite-level values at the center does not
produce a p-adic residue.  This is the precise sense in which only the finite-level linear observable interpolates.

### 5.3 Newton polygons of the KK tower

**Proposition 12 (Newton polygon of the characteristic polynomial).**  Let $\alpha\in\mathbb Z_{>0}$ and let
$$\chi_n(T):=\prod_{r=1}^n(T-p^{\alpha r})^{(p-1)p^{r-1}}\in\mathbb Z_p[T]$$
be the characteristic polynomial of $D_{\alpha,n}$ on its nonzero modes (the zero mode contributes a factor $T$).
Its Newton polygon (lower convex hull of $(j,v_p(a_j))$ for $\chi_n(T)=\sum_j a_jT^j$) has consecutive segments
with slopes
$$-\alpha n,\,-\alpha(n-1),\,\dots,\,-\alpha$$
and horizontal lengths
$$(p-1)p^{n-1},\,(p-1)p^{n-2},\,\dots,\,p-1 .$$
Its leftmost vertex is $(0,V_0)$ with
$$V_0=\alpha\sum_{r=1}^n r(p-1)p^{r-1}
=\alpha\,\frac{1-(n+1)p^n+n p^{n+1}}{p-1}.$$
In particular all slopes are negative integers multiple of $\alpha$; the roots are the eigenvalues
$p^{\alpha r}$ with $v_p(p^{\alpha r})=\alpha r$ and multiplicities $(p-1)p^{r-1}$.

**Proof.**  For a monic polynomial $P(T)=\prod_i(T-\lambda_i)$ over $\mathbb Q_p$ with $\lambda_i\ne0$, the
standard Newton-polygon theorem says that the slopes of the lower convex hull of the coefficient valuations are
the numbers $-v_p(\lambda_i)$, counted with multiplicity, in increasing order.  Here the roots are
$\lambda_r=p^{\alpha r}$ with valuation $\alpha r$ and multiplicity $m_r=(p-1)p^{r-1}$; increasing slope
$-v_p(\lambda_r)$ means writing $r=n,n-1,\dots,1$ (since $-\alpha n<-\alpha(n-1)<\dots<-\alpha$),
with lengths $m_r$.  The leftmost vertex is the constant-term valuation
$\sum_i v_p(\lambda_i)=\sum_{r=1}^n m_r\alpha r$, which evaluates to the displayed formula using
$\sum_{r=1}^n r(p-1)p^{r-1}=(1-(n+1)p^n+np^{n+1})/(p-1)$.  $\square$

**Proposition 13 (Newton polygon of the zeta polynomial).**  Let $\alpha\in\mathbb Z_{>0}$ and define
$$P_n(X):=\sum_{r=1}^n(p-1)p^{r-1}X^{\alpha r}
=(p-1)X^\alpha\,\frac{1-(pX^\alpha)^n}{1-pX^\alpha}\in\mathbb Z_p[X].$$
Its Newton polygon has the single slope $1/\alpha$: the nonzero coefficient points
$(\alpha r,v_p((p-1)p^{r-1}))=(\alpha r,r-1)$ all lie on the line $v=x/\alpha-1$.  There is a root
$X=0$ of multiplicity $\alpha$, and the remaining $\alpha(n-1)$ roots satisfy
$X^\alpha=\omega/p$ with $\omega^n=1$, $\omega\ne1$, hence
$$v_p(X)=-\frac1\alpha,\qquad |X|_p=p^{1/\alpha}.$$
For $\alpha=1$ this says all nonzero roots have $|X|_p=p$ and are $X=\omega/p$, $\omega^n=1$, $\omega\ne1$.

**Proof.**  The factorization is the finite geometric sum.  The roots of
$\sum_{r=1}^n(p-1)p^{r-1}X^{\alpha r}=(p-1)X^\alpha\sum_{j=0}^{n-1}(pX^\alpha)^j$ are
$X=0$ and $(pX^\alpha)^n=1$, $pX^\alpha\ne1$, i.e. $X^\alpha=\omega/p$ with $\omega^n=1$, $\omega\ne1$.
Taking p-adic valuations gives $v_p(X)=-1/\alpha$.  The coefficient points lie on the line
$v_p((p-1)p^{r-1})=r-1=\alpha r/\alpha-1$, so the lower convex hull is the segment of slope $1/\alpha$.  $\square$

Note that Propositions 12 and 13 concern two different p-adic polynomials: the characteristic polynomial in the
eigenvalue variable $T$ has slopes $-\alpha r$ with lengths $m_r$ (the KK tower itself), while the zeta polynomial
in $X=p^{-\alpha s}$ has the single slope $1/\alpha$ (the finite-level spectral zeta).  In the complex $s$-plane
the zeros of $\zeta_{\alpha,n}$ lie on the vertical line $\Re s=1/\alpha$ (Theorem 6(ii)), which is the same
number $1/\alpha$ appearing as the slope of Proposition 13.

### 5.4 Naive adelic product

For the product over primes to make sense one must let the internal prime vary; write $q$ for a prime and put
$\zeta_{\alpha,q}(s)=\frac{q-1}{q^{\alpha s}-q}$.

**Proposition 14 (the naive product degenerates).**  Fix $\alpha>0$ and $s$ with $\Re s>1/\alpha$ (the common
half-plane where each local series $\sum_{n\ge1}(q-1)q^{n-1}q^{-\alpha ns}$ converges).  Then the partial products
over primes
$$\Pi(X;s):=\prod_{q\le X}\zeta_{\alpha,q}(s)$$
satisfy
$$\log|\Pi(X;s)|=(1-\alpha\Re s)\,\vartheta(X)+o(X),$$
where $\vartheta(X)=\sum_{q\le X}\log q$.  Since $\vartheta(X)\sim X$ (PNT/Chebyshev) and $1-\alpha\Re s<0$,
$\log|\Pi(X;s)|\to-\infty$ linearly in $X$; in particular $\Pi(X;s)\to0$ exponentially in $X$ for every
$\Re s>1/\alpha$.  Thus the product converges to the degenerate value $0$, not to a nonzero meromorphic function;
for $\Re s<1/\alpha$ the local series themselves diverge.

**Proof.**  For $q\to\infty$,
$$\zeta_{\alpha,q}(s)=\frac{q-1}{q^{\alpha s}-q}
=q^{1-\alpha s}\frac{1-1/q}{1-q^{1-\alpha s}}
=q^{1-\alpha s}\bigl(1+O(1/q)+O(|q^{1-\alpha s}|)\bigr).$$
Taking logarithms,
$$\log\zeta_{\alpha,q}(s)=(1-\alpha s)\log q+\log(1-1/q)-\log(1-q^{1-\alpha s}).$$
The sum of $\log(1-1/q)$ over $q\le X$ is $O(\log\log X)$ (by $\sum_{q\le X}1/q=O(\log\log X)$).
For the last term, if $\Re(\alpha s-1)>1$ the series over primes converges absolutely; in the strip
$1/\alpha<\Re s\le2/\alpha$ partial summation with the prime number theorem gives
$$\sum_{q\le X}|q^{1-\alpha s}|=\sum_{q\le X}q^{1-\alpha\Re s}
=\begin{cases}O\!\left(X^{2-\alpha\Re s}\right),&\Re s<2/\alpha,\\
O(\log\log X),&\Re s=2/\alpha,\end{cases}
=o(X),$$
because $2-\alpha\Re s<1$.  Hence
$$\log|\Pi(X;s)|=(1-\alpha\Re s)\vartheta(X)+o(X).$$
Since $1-\alpha\Re s<0$ and $\vartheta(X)\sim X$, the logarithm tends to $-\infty$ linearly in $X$, so
$|\Pi(X;s)|\to0$.  $\square$

This is a sharp obstruction to manufacturing an adelic KK partition function by simply multiplying the local
compact-circle zetas: the local factors grow like $q^{1-\alpha s}$, whose logarithm is not summable over primes.
A restricted product/renormalisation (analogous to the restriction in the definition of adeles, or zeta-regularised
products involving $\zeta_{\mathbb Q}$) would be required; this report does not attempt that separate adelic
construction.

---

## 6. Archimedean/p-adic comparison

The real circle is taken with radius $R$ and modes $k/R$ ($k\in\mathbb Z$), so the kinetic eigenvalues are
$k^2/R^2$ and the spectral zeta is $2R^{2s}\zeta_{\mathbb R}(2s)$, as in the KK dossier.  The p-adic circle is
$S^1_p(L)=L\mathbb Z_p$ with operator $D_\alpha$ (symbol $|\xi|_p^\alpha$); for $\alpha=2$ the heat-trace power
$t^{-1/2}$ matches the real circle.

| Property | Real circle $S^1(R)$ | Compact p-adic circle $S^1_p(L)$ |
|---|---|---|
| Internal space | $\mathbb R/2\pi R\mathbb Z$, connected | $L\mathbb Z_p$, totally disconnected compact open |
| Dual momentum group | $\mathbb Z$, discrete | $\mathbb Q_p/\mathbb Z_p$ (Prüfer), discrete |
| Characters | $e^{ikx/R}$, torsion-free winding | $\chi_\xi(x)=e^{2\pi i\{\xi x\}_p}$, torsion roots of unity |
| Scale/radius | $R\in\mathbb R_{>0}$ continuous | only $|L|_p=p^{-m}\in p^{\mathbb Z}$ |
| Mass squared tower | $k^2/R^2$, mult. $1$ ($k=0$), $2$ ($k\ne0$) | $|L|_p^{-\alpha}p^{\alpha n}$, mult. $1$ ($n=0$), $(p-1)p^{n-1}$ ($n\ge1$) |
| Counting $N(T)$ | $\sim 2R\sqrt T$ (constant ratio) | $p^{\lfloor\frac1\alpha\log_p T\rfloor}$, ratio $p^{-\{\cdot\}}$ oscillates in $[p^{-1},1]$ |
| Heat trace small $t$ | $R\sqrt\pi\,t^{-1/2}(1+2\sum_{n\ge1}e^{-\pi^2R^2n^2/t})$ | $1+\sum_{n\ge1}(p-1)p^{n-1}e^{-tp^{\alpha n}}$; for $\alpha=2$: $t^{-1/2}\frac{p-1}{p}F(\frac12\log_p t)+o(t^{-1/2})$ |
| Weyl coefficient | constant $R\sqrt\pi$ | nonconstant smooth $1$-periodic $G(y)=\frac{p-1}{p}F(y)$, mean $\frac{p-1}{p}\frac{\Gamma(1/\alpha)}{\alpha\log p}$ |
| Spectral zeta | $2R^{2s}\zeta_{\mathbb R}(2s)$ | $\frac{p-1}{p^{\alpha s}-p}$ |
| Poles | simple pole $s=1/2$, residue $R$ | simple poles $s=\frac1\alpha+\frac{2\pi i k}{\alpha\log p}$, all residue $\frac{p-1}{p\alpha\log p}$ |
| Zeros | trivial at $s=-n$ ($n\ge1$); nontrivial on $\Re s=1/4$ under RH | none |
| Euler product | over all primes | single local Euler factor at $p$ |
| Functional equation | $\xi(2s)=\xi(1-2s)$, reflection $s\mapsto1/2-s$, Gamma factor | $\zeta_\alpha(2/\alpha-s)=-p^{\alpha s-1}\zeta_\alpha(s)$, reflection center $1/\alpha$, no Gamma factor |
| Finite-level truncation | modes $|k|\le N$ | level $n$: eigenvalues $p^{\alpha r}$, $1\le r\le n$; $\zeta_{\alpha,n}$ entire with zeros on $\Re=1/\alpha$ |
| p-adic interpolation of zeta values | Kubota--Leopoldt interpolates $\zeta_{\mathbb R}(1-n)$ | impossible: values $\zeta_\alpha(\pm m)$ are everywhere discontinuous in $\mathbb Z_p$; no analytic weight cures it |
| Geometric positivity | Riemannian metric, positive Laplacian | no p-adic metric positivity; nonnegative operator defined spectrally by Fourier symbol |
| Scaling | $\zeta_R(s)=R^{2s}\zeta_1(s)$ | $\zeta_{\alpha,L}(s)=|L|_p^{\alpha s}\zeta_{\alpha,1}(s)$ |

**Relation to the dossier's prime-restricted tower.**  The prime-restricted zeta
$2R^{2s}P(2s)$ with $P(s)=\sum_p p^{-s}$ is obtained by restricting the archimedean winding number $|k|$ to
primes; it has singularities at $1/k$ and $\rho/k$ (squarefree $k$) and natural boundary $\Re s=0$.  The compact
p-adic circle zeta $\zeta_\alpha(s)$ is a different object: it comes from one internal prime $p$ and the
geometric multiplicity growth $(p-1)p^{n-1}$ of the Prüfer dual, with all poles on the single line
$\Re s=1/\alpha$ and no zeros.  There is no termwise identification between the two; a global object combining
them would be an adelic/restricted product, and Proposition 14 shows that the naive product of the local
compact-circle zetas degenerates.

**What does and does not survive.**

* Survives exactly: compactness of the internal group, discrete dual with finite multiplicities, Plancherel/Fourier
  decomposition, an exact KK mode expansion, trace-class heat semigroup for $t>0$, meromorphic spectral zeta with
  a functional equation, scaling law in the radius, and a Weyl law with the same power $t^{-1/\alpha}$
  (for $\alpha=2$, $t^{-1/2}$).
* Fails sharply: the constant Weyl coefficient (replaced by a nonconstant log-periodic function), the arithmetically
  discrete/ordered pole and zero pattern of the Riemann zeta (replaced by an arithmetic progression of poles and no
  zeros), the Euler product over external primes (single local factor; naive product degenerates), the Gamma-factor
  functional equation (replaced by an algebraic reflection with sign), and p-adic interpolation of integer zeta values
  (everywhere discontinuous).
* Not addressed here: nonlinear p-adic Einstein/KK equations, Berkovich/tropical geometry, curved p-adic internal
  spaces, and a renormalised adelic product; these belong to other directions and remain open in this framework.

---

## 7. Certified computations and reproducibility

All computations are in [`checks.py`](checks.py) and saved verbatim in [`checks.txt`](checks.txt).  Running

```bash
cd .ultramath/smxvenfuf/m2
python3 checks.py > checks.txt
```

takes about 5--15 seconds (depending on cache warmth) and ends with `ALL CHECKS COMPLETED SUCCESSFULLY.`  The script uses 60-digit mpmath
arithmetic, exact `fractions.Fraction` arithmetic, and SymPy polynomial identities.  It checks, in order:

1. **Finite-level multiplicities and Fourier orthogonality** for $p=2,3,5$, $n\le5$
   (multiplicity count exact; Fourier Gram matrix error $<10^{-50}$).
2. **Exact finite-level zeta identities** for $p=2,3,5$, $\alpha=1,2$, $n=1,2,3,5$, integer $s\in[-2,4]$:
   direct sum $=$ closed form; functional equation $\zeta_{\alpha,n}(2/\alpha-s)=p^{(n+1)(\alpha s-1)}\zeta_{\alpha,n}(s)$
   exact; zeta-polynomial factorization exact.
3. **Heat kernel**:
   * the infinite-level off-diagonal formula of Theorem 3 against direct character sums (errors $<10^{-59}$);
   * finite-level kernel at $z=0$ equals $\operatorname{Tr}_n$ and its average equals $1$ (error $<10^{-60}$);
   * Fourier expansion of $F$ against direct two-sided sums (errors $<10^{-41}$);
   * convergence of $t^{1/\alpha}\operatorname{Tr}(e^{-tD_\alpha})$ to $G(y_0)$ along $t=p^{\alpha(y_0-12)}$ with
     rigorous tail enclosures (widths $<10^{-40}$);
   * Table 1 values.
4. **Mellin transform** $\int_0^\infty t^{s-1}\operatorname{Tr}^*(e^{-tD_\alpha})dt=\Gamma(s)\zeta_\alpha(s)$
   numerically for $(p,\alpha,s)=(2,2,1),(2,1,2),(3,2,1),(3,1,2),(5,2,1),(5,1,2)$: agreement at the
   $10^{-16}$ level (exact identity is proved in Theorem 5(v); quadrature is a consistency check).
5. **p-adic valuations and interpolation obstruction**:
   $v_p(\zeta_\alpha(-m))=\alpha m$ exact for $m\le6$; along $m+p^j$ the positive values satisfy
   $v_p(\zeta_\alpha(m+p^j)+\frac{p-1}{p})=\alpha(m+p^j)-2\to\infty$ and the negative values have
   $v_p(\zeta_\alpha(-(m+p^j)))=\alpha(m+p^j)\to\infty$ (exact rational arithmetic);
   $\zeta_{\alpha,n}(1/\alpha)=(p-1)n/p$ exact for $n\le10$.
6. **Newton polygons**: exact characteristic-polynomial expansions and lower convex hulls for
   $(p,n,\alpha)=(2,2,1),(2,3,1),(2,4,1),(3,2,1),(3,3,1),(5,2,1),(2,2,2),(3,2,2)$ confirm slopes
   $-\alpha n,\dots,-\alpha$ and lengths $(p-1)p^{n-1},\dots,p-1$; zeta-polynomial collinearity checks
   for $p=2,3,5$, $n\le4$, $\alpha=1,2$.
7. **Naive adelic product** table for $\alpha=2$, $s=1.2$: the logarithm of $\Pi(X;s)$ decreases linearly-like
   in $X$, confirming Proposition 14 numerically (e.g. $\log\Pi(113)\approx-150.98$, $\Pi(113)\approx2.7\cdot10^{-66}$).

**Error-control remarks.**  The heat-trace enclosures use the explicit analytic tail bound of \S 3; positive
summands mean the partial sum is a lower bound and partial sum + bound an upper bound.  Exact rational and
polynomial checks are exact; high-precision Fourier/quadrature checks are stated at their observed precision and
are supplementary to the proofs.

---

## 8. Ledger: proved / computed / open

### Proved (rigorous, self-contained)

* Theorem 1: character basis, Plancherel, spectral decomposition of $D_\alpha$ and $D_{\alpha,n}$;
  multiplicities $(p-1)p^{n-1}$.
* Theorem 2: heat-kernel series, trace-class property, trace formula, finite-level monotone convergence,
  reduced-zeta convergence.
* Theorem 3: exact off-diagonal heat kernel $\kappa_t(z)$ (two-sided formula), finite-level kernel.
* Theorem 4: exact counting function $N(T)$, multiplicative periodicity, limit-point interval $[p^{-1},1]$;
  log-periodic heat-trace asymptotic, Fourier coefficients of $F$, nonconstancy, exact mean.
* Theorem 5: spectral zeta closed form, meromorphic continuation, simple poles and equal residues, absence of zeros,
  periodicity, limits at $\pm\infty$, reflection identity, Mellin transform.
* Theorem 6: finite-level entire zeta, removable point, zeros on $\Re s=1/\alpha$, functional equation, zero-to-pole
  accumulation.
* Proposition 7: scale law in $L$; Proposition 8: local p-adic Mellin integral and absence of a global strip.
* Theorem 9 and Corollary 10: sharp obstruction to p-adic interpolation of integer values, even after any analytic
  weight.
* Proposition 11: Mahler expansion at $s=1/\alpha$.
* Propositions 12--13: Newton polygons of the characteristic polynomial and of the zeta polynomial.
* Proposition 14: degeneration of the naive product of local circle zetas.

### Computed (certified / reproducible)

* All items in \S 7: exact finite-level multiplicities, finite Fourier orthogonality, exact finite-level zeta and
  functional-equation identities, exact kernel identities, Fourier/direct-sum comparisons, Table 1 periodic Weyl
  coefficient, Mellin quadrature, exact p-adic valuations and discontinuity sequences, Mahler values, Newton
  polygon slopes/lengths, and adelic product table.  Outputs: [`checks.txt`](checks.txt).

### Open / not attempted

1. **Canonical renormalised p-adic L-function.**  The raw integer values of $\zeta_\alpha$ are everywhere
   discontinuous; no continuous/analytic weight can fix this (Theorem 9(c)).  Whether some non-continuous or
   finite-level-family renormalisation (e.g. a measure on the level variable, or a restricted-adic product) gives a
   canonical p-adic avatar remains open.
2. **Adelic restricted product.**  Proposition 14 rules out the naive product; constructing a restricted/renormalised
   adelic KK partition function and relating it to the prime-restricted real tower $P(s)$ is a separate adelic problem.
3. **Completion/functional equation.**  The infinite zeta has the algebraic reflection
   $\zeta_\alpha(2/\alpha-s)=-p^{\alpha s-1}\zeta_\alpha(s)$ with no Gamma factor; whether there is a natural
   completion (e.g. via a p-adic gamma or a product over $k$) is open.
4. **Higher-dimensional p-adic tori.**  Replacing $\mathbb Z_p$ by $\mathbb Z_p^d$ should give multiplicities
   $p^{dn}-p^{d(n-1)}=p^{d(n-1)}(p^d-1)$ and a log-periodic $t^{-d/\alpha}$ Weyl law; this is a straightforward
   extension not detailed here.
5. **Nonlinear/curved p-adic KK and positivity.**  p-adic Einstein equations, Berkovich spaces, and a p-adic
   analogue of metric positivity are outside this spectral/Fourier report.
6. **Relation to the prime-restricted real tower.**  The real prime-restricted zeta $2R^{2s}P(2s)$ has natural
   boundary $\Re s=0$ and singularities at $1/k,\rho/k$; the compact-circle zeta here is a single local Euler
   factor.  A global object combining both (e.g. a product over/adeles with a restricted rule) is not constructed.

---

## Appendix A: Fourier/Plancherel and character conventions

For completeness, the finite Fourier transform used in Theorem 1 is:
for $C_n=\mathbb Z/p^n\mathbb Z$, characters $\chi_a(x)=e^{2\pi i ax/p^n}$, $a\in\mathbb Z/p^n\mathbb Z$, and
$\widehat f(a)=p^{-n}\sum_{x\bmod p^n}f(x)e^{-2\pi i ax/p^n}$; then
$f(x)=\sum_a\widehat f(a)e^{2\pi i ax/p^n}$ and
$\sum_{x\bmod p^n}|f(x)|^2=p^n\sum_a|\widehat f(a)|^2$.  In the p-adic parametrisation
$\xi=a/p^n\in p^{-n}\mathbb Z_p/\mathbb Z_p$ and $\widehat f(\xi)=\int_{\mathbb Z_p}f(x)\overline{\chi_\xi(x)}dx$,
so the measure $dx$ normalised by $\int_{\mathbb Z_p}dx=1$ gives exactly the Parseval identity
$\|f\|_2^2=\sum_\xi|\widehat f(\xi)|^2$ on locally constant functions, extended by density.

The p-adic fractional part used in $\psi$ is the standard section
$\{x\}_p=\sum_{j=-N}^{-1}a_jp^j+\mathbb Z\in\mathbb Z[1/p]/\mathbb Z$ for
$x=\sum_{j=-N}^\infty a_jp^j$; it satisfies $\{x+y\}_p=\{x\}_p+\{y\}_p$ in $\mathbb Q/\mathbb Z$, so
$\psi(x+y)=\psi(x)\psi(y)$.

## Appendix B: exact finite-level example

For $p=2$, $n=2$, $\alpha=1$: $C_2=\mathbb Z/4\mathbb Z$; the momenta $\xi=a/4$, $a=0,1,2,3$, have
$|\xi|_2=0,4,2,4$ respectively, so
$$\operatorname{Tr}_2(t)=1+e^{-2t}+2e^{-4t},\qquad
\zeta_{1,2}(s)=2^{-s}+2\cdot4^{-s}=\frac{1-2^{2(1-s)}}{2^s-2}.$$
At $s=0$ this gives $3=p^2-1$; at $s=1$ it gives $\zeta_{1,2}(1)=\frac12$ (the removable value $\frac{p-1}{p}n=\frac12$ at $s=1/\alpha=1$); at $s=2$ it gives $3/8$.  The characteristic polynomial on nonzero modes is
$(T-2)(T-4)^2=T^3-10T^2+32T-32$; its coefficient valuations are $(5,5,1,0)$ at degrees $0,1,2,3$,
whose lower convex hull has vertices $(0,5),(2,1),(3,0)$: slopes $-2$ (length $2$, roots $4$) and $-1$
(length $1$, root $2$), matching Proposition 12.
