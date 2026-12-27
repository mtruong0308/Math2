# p-adic Kaluza--Klein with polynomial momentum dispersion: Igusa local zeta functions, Newton polygons and p-adic stationary phase

*Member m4, swarm `smxvenfuf`, direction d8.  All computations are in
[`padic_kk_polynomial_zeta.py`](padic_kk_polynomial_zeta.py), saved output in
[`padic_kk_polynomial_zeta.txt`](padic_kk_polynomial_zeta.txt).*

## 0. Summary

Over a p-adic field there is no positive-definite metric and no discrete
momentum lattice of the archimedean circle type.  The natural Kaluza--Klein
(KK) object with a **polynomial dispersion relation** is a scalar field on
$\mathbb R^{1,D-2}\times\mathbb Q_p^d$ whose internal kinetic operator is the
pseudodifferential operator with symbol $|P(\xi)|_p^\alpha$, where
$P\in\mathbb Z_p[x_1,\ldots,x_d]$ is a polynomial and $\alpha>0$.  Because
$\mathbb Q_p^d$ is noncompact, the global trace diverges; the canonical
KK quantity is the **spectral zeta density per unit p-adic momentum cell**,
an Igusa local zeta function
$$
Z_P(\sigma)=\int_{\mathbb Z_p^d}|P(\xi)|_p^\sigma\,d\mu(\xi),\qquad
\zeta_P(s)=Z_P(-\alpha s).
$$
We prove exact closed forms for the principal classes of dispersions and
identify sharp arithmetic obstructions and Newton-polygon structures.

Main proved results:

1. **Monomial (normal-crossing) dispersions** (Theorem 3.1):
   $Z_{\prod x_i^{m_i}}(\sigma)=\prod_{i=1}^r
   \frac{1-p^{-1}}{1-p^{-1-m_i\sigma}}$, with explicit poles and residues.
2. **Nondegenerate diagonal quadratic forms** over odd $p$ (Theorem 4.1):
   an exact rational formula in $q=p^{-\sigma}$ depending only on $d$ and on
   the Legendre symbol $e=\eta((-1)^{d/2}\det Q)$ for even $d$.  For even
   $d=2m$ the denominator is $(p-q)(p^m-eq)$; for odd $d=2m+1$ it is
   $(p-q)(p^{2m+1}-q^2)$.  The Legendre symbol controls a genuine
   **arithmetic splitting**: for $d=2$ an isotropic form has a double pole at
   $q=p$ (semisimple vs unipotent/ramified dichotomy), an anisotropic form
   has simple poles at $q=\pm p$; odd $d\ge3$ has a zero at
   $\sigma=-d$.
3. **The cusp dispersion $P=x^2+y^3$** (Theorem 5.1), all odd $p$:
   $$
   Z_{x^2+y^3}(\sigma)=
   \frac{(p-1)\bigl(p^5+p^3q^2-p^3q-q^5\bigr)}
        {(p-q)(p^5-q^6)},\qquad q=p^{-\sigma}.
   $$
   Poles on $\operatorname{Re}\sigma=-1$ and $\operatorname{Re}\sigma=-5/6$
   (six residues classes, spacing $\pi/(3\log p)$); zeros with real parts
   $-2$ and $-3/4$; Newton-polygon slopes of numerator and denominator
   computed exactly.
4. **p-adic quadratic Gauss/oscillatory integrals** (Theorem 6.1): exact
   evaluation of $\int_{\mathbb Z_p}\psi(c x^2)\,dx$ and
   $\int_{\mathbb Z_p^d}\psi(\lambda Q(x))\,dx$; stationary-phase decay
   $|I(\lambda)|_p=|\lambda|_p^{-d/2}$ for $|\lambda|_p\ge p$, matching the
   origin pole line $\operatorname{Re}\sigma=-d/2$.
5. **Sharp obstructions** (Propositions 1.2 and 7.2): a nonconstant
   polynomial dispersion $|P(\xi)|_p$ with $P(0)=0$ does not descend to the
   compact dual torus $(\mathbb Q_p/\mathbb Z_p)^d$; and
   $\int_{\mathbb Q_p^d}|P|_p^\sigma\,d\xi=\infty$ for every $\sigma$ when
   $P$ is homogeneous of positive degree.  Thus the local zeta density over
   a compact momentum cell is the only canonical finite object.
6. **Archimedean comparison** (Section 7): the p-adic zeta is rational in
   $p^{-\sigma}$ with infinitely many vertical pole lines, no gamma factors,
   no $s\mapsto d/2-s$ Epstein symmetry, and an arithmetic pole splitting
   controlled by $\eta(\pm\det Q)$; the archimedean Epstein zeta has a single
   pole at $d/2$, a functional equation with $\Gamma$-factors and trivial
   zeros at nonpositive integers.
7. All identities are cross-checked symbolically and numerically at
   60-digit precision (Section 8): exact solution counts modulo $p^k$,
   rational-function Taylor expansions, Newton polygons, residues, Gauss sums,
   and the Epstein functional equation for $Q=x^2+y^2$.

---

## 1. The p-adic KK object

Let $p$ be an odd prime, $\mu$ the Haar measure on $\mathbb Q_p$ normalized by
$\mu(\mathbb Z_p)=1$.  Let
$$
\psi:\mathbb Q_p\longrightarrow \mathbb C^\times,\qquad
\psi(x)=e^{2\pi i\{x\}_p},
$$
be the standard additive character trivial on $\mathbb Z_p$; every character
of $\mathbb Q_p$ is $\psi_\xi(x)=\psi(\xi x)$, $\xi\in\mathbb Q_p$.
For $P\in\mathbb Z_p[x_1,\dots,x_d]\setminus\{0\}$ and $\alpha>0$, define
the nonnegative self-adjoint operator on $L^2(\mathbb Q_p^d)$ by
$$
D_P^\alpha\,\psi_\xi=|P(\xi)|_p^\alpha\,\psi_\xi,\qquad
\xi\in\mathbb Q_p^d,
$$
i.e. the Fourier multiplier by the continuous symbol $|P(\xi)|_p^\alpha$.

**KK interpretation.**  A free real scalar field
$\Phi=\Phi(t,\mathbf x,\xi)$ on
$\mathbb R^{1,D-2}\times\mathbb Q_p^d$ with action
$$
S[\Phi]=\frac12\int_{\mathbb R^{1,D-2}}\!\!\int_{\mathbb Q_p^d}
\left(|\partial_t\Phi|^2-|\nabla_{\mathbf x}\Phi|^2
      -\overline{\Phi}\,D_P^\alpha\Phi\right)d\mu(\xi)\,dt\,d\mathbf x
$$
has KK mode equation
$$
\bigl(\Box_{\mathbb R^{1,D-2}}+|P(\xi)|_p^\alpha\bigr)\widehat\Phi(\xi)=0,
$$
so the KK mass-squared of the mode $\xi$ is $m(\xi)^2=|P(\xi)|_p^\alpha$.
Because $\mathbb Q_p^d$ is noncompact, the sum over KK modes is replaced by
the **local spectral zeta density over one momentum cell**
$$
\zeta_P(s):=\int_{\mathbb Z_p^d}|P(\xi)|_p^{-\alpha s}\,d\mu(\xi)
           =Z_P(\sigma)\big|_{\sigma=-\alpha s}.
\tag{1.1}
$$
Since $P\neq0$, its zero set has Haar measure $0$, so $|P|_p^{\sigma}$ is
locally integrable for $\operatorname{Re}\sigma$ sufficiently large
(Proposition 2.1).  Poles of $\zeta_P(s)$ on positive real lines are the
p-adic KK spectral thresholds; their residues are local state densities;
zeros of $\zeta_P$ can occur in the holomorphy half-plane (unlike the
one-dimensional quadratic case, see Theorem 5.1).

### 1.1 Sharp obstructions to a compact polynomial dispersion

**Proposition 1.2 (no polynomial dispersion on the compact dual torus).**
Let $P\in\mathbb Z_p[x_1,\dots,x_d]$ satisfy $P(0)=0$ and $P\not\equiv0$.
Then the function $|P(\xi)|_p$ is not well defined on
$(\mathbb Q_p/\mathbb Z_p)^d$: there exist a class
$\bar\xi\in(\mathbb Q_p/\mathbb Z_p)^d$ with two representatives
$\xi,\xi'\in\mathbb Q_p^d$ (i.e. $\xi-\xi'\in\mathbb Z_p^d$) such that
$|P(\xi)|_p\neq|P(\xi')|_p$.

*Proof.*  Choose $y\in\mathbb Z_p^d$ with $P(y)\neq0$, and let $D\ge1$ be
the smallest degree such that the homogeneous component $P_D$ satisfies
$P_D(y)\neq0$ (such a $D$ exists because $P(0)=0$ and $P\not\equiv0$).
For every $k\ge0$, the points $\xi_k=p^k y$ and $\xi'_k=0$ are both
representatives of the same class $0\in(\mathbb Q_p/\mathbb Z_p)^d$.
As $k\to\infty$,
$$
P(p^k y)=p^{kD}P_D(y)+O(p^{k(D+1)})\longrightarrow0
\quad\text{in }\mathbb Q_p,
$$
so $|P(p^k y)|_p\to0$, while $|P(y)|_p>0$.  Taking $k$ sufficiently
large yields two representatives with different $|P|_p$-values.  (Already
$P(\xi)=\xi$ shows the failure: the class $0\in\mathbb Q_p/\mathbb Z_p$
has representatives $0$ and $p^n$ with $|0|_p=0\ne p^{-n}=|p^n|_p$.)
$\square$

Therefore a polynomial dispersion relation must be formulated on noncompact
momentum space $\mathbb Q_p^d$ (or on a chosen compact fundamental cell),
not on the Pontryagin dual torus of a compact p-adic circle.

**Proposition 1.3 (divergence of the global trace).**
Let $P\in\mathbb Z_p[x_1,\dots,x_d]$ be homogeneous of degree $D\ge1$ and
suppose $P$ does not vanish identically on any shell $|x|=p^n$.  Then
$\int_{\mathbb Q_p^d}|P(x)|_p^\sigma\,dx$ diverges for every
$\sigma\in\mathbb C$.

*Proof.*  Fix $\tau=\operatorname{Re}\sigma\in\mathbb R$.  On the shell
$|x|_p=p^{-n}$ ($n\in\mathbb Z$), write $x=p^{-n}u$ with $|u|_p=1$; by
homogeneity $|P(x)|_p^\tau=p^{nD\tau}|P(u)|_p^\tau$ and the shell has
measure $(1-p^{-d})p^{-nd}$.  Thus the shell integral of the positive
function $|P|_p^\tau$ equals
$$
(1-p^{-d})p^{-n(d+D\tau)}\int_{|u|=1}|P(u)|_p^\tau\,du.
$$
The angular integral is strictly positive because $|P(u)|_p^\tau>0$ on the
open dense set of $u$ with $P(u)\ne0$.  Summing over all $n\in\mathbb Z$
diverges (geometrically in both directions; if $d+D\tau=0$ every shell
contributes the same positive constant).  Hence
$\int_{\mathbb Q_p^d}|P|_p^{\operatorname{Re}\sigma}\,dx=\infty$ for every
$\sigma\in\mathbb C$, so the complex integral never converges absolutely.
$\square$

Hence (1.1) is indeed the canonical KK spectral density.  Notice also
that, in contrast with the discrete compact-circle spectral zeta of d1,
$Z_P(0)=\int_{\mathbb Z_p^d}1\,d\xi=1$ for every $P$.

### 1.2 Elementary p-adic integrals used below

For $\operatorname{Re} a>-1$ put
$$
I(a):=\int_{\mathbb Z_p}|x|_p^a\,dx
=\sum_{k\ge0}(1-p^{-1})p^{-k(1+a)}
=\frac{1-p^{-1}}{1-p^{-1-a}}.
\tag{1.2}
$$
For $\operatorname{Re}a,\operatorname{Re}b>-1$ define the p-adic beta
integral
$$
J(a,b):=\int_{\mathbb Z_p}|x|_p^a|1+x|_p^b\,dx.
\tag{1.3}
$$
Splitting $\mathbb Z_p$ into $p\mathbb Z_p$ (where $|1+x|_p=1$) and
$\mathbb Z_p^\times$ (substitute $z=1+x$) gives
$$
J(a,b)=p^{-1-a}I(a)+I(b)-p^{-1}.
\tag{1.4}
$$
Indeed, on $p\mathbb Z_p$, $x=py$ gives
$\int_{p\mathbb Z_p}|x|_p^a dx=p^{-1-a}I(a)$; on units,
$z=1+x$ ranges over $\mathbb Z_p\setminus(1+p\mathbb Z_p)$ and
$\int_{\mathbb Z_p}|z|_p^b dz-\int_{1+p\mathbb Z_p}1\,dz=I(b)-p^{-1}$.

---

## 2. Convergence and Igusa rationality

**Proposition 2.1.**  Let $P\in\mathbb Z_p[x_1,\dots,x_d]\setminus\{0\}$.
There exists $c(P)>0$ (the log canonical threshold of $P$ at the unit
polytope) such that the integral $Z_P(\sigma)$ converges absolutely for
$\operatorname{Re}\sigma>-c(P)$ and extends to a rational function of
$q=p^{-\sigma}$ with coefficients in $\mathbb Q$.  Equivalently,
$\zeta_P(s)=Z_P(-\alpha s)$ is meromorphic on $\mathbb C$ and rational in
$p^{\alpha s}$.

*Proof (standard resolution argument).*  By embedded resolution of
singularities over $\mathbb Q_p$ (Hironaka), there is a proper birational
morphism $\pi:Y\to\mathbb A^d_{\mathbb Q_p}$ which is an isomorphism over
the complement of a divisor of measure zero and such that in local
coordinates $(y_1,\dots,y_d)$ on $Y$,
$$
P\circ\pi=u(y)\prod_{j=1}^d y_j^{N_j},\qquad
|\det d\pi|=|\det(\partial\pi)|_p=\prod_{j=1}^d |y_j|_p^{\nu_j}
$$
with $u$ a unit and $N_j,\nu_j\in\mathbb Z_{\ge0}$.  The change of variables
formula (valid for p-adic analytic maps) yields a finite sum over charts of
products of one-dimensional integrals
$$
\int_{\mathbb Z_p}|y_j|_p^{N_j\sigma+\nu_j}\,dy_j
=\frac{1-p^{-1}}{1-p^{-1-N_j\sigma-\nu_j}},
$$
which are rational in $p^{-\sigma}$; the maximal real pole bounds the
half-plane of convergence.  Since $\pi$ is proper, only finitely many charts
meet the compact unit polytope. $\square$

The explicit theorems below avoid resolution theory and compute $Z_P$ from
scratch in the cases $P=\prod x_i^{m_i}$, diagonal quadratic forms, and
$P=x^2+y^3$.

---

## 3. Normal-crossing monomial dispersions

**Theorem 3.1.**  Let $P(x)=\prod_{i=1}^r x_i^{m_i}$ on $\mathbb Z_p^d$,
$1\le r\le d$, $m_i\ge1$.  Then for $\operatorname{Re}\sigma>
-\min_i(1/m_i)$,
$$
Z_P(\sigma)=\prod_{i=1}^r
\frac{1-p^{-1}}{1-p^{-1-m_i\sigma}},
\qquad
Z_P(\sigma)=
\prod_{i=1}^r\frac{(p-1)q^{m_i}}{p-q^{m_i}}
\quad(q=p^{-\sigma}).
\tag{3.1}
$$
Poles (in $\sigma$) are simple at
$$
\sigma_{i,k}=-\frac{1+2\pi i k/\log p}{m_i},\qquad k\in\mathbb Z,
$$
unless two $m_i$ coincide, in which case the pole order is the multiplicity
of that $m_i$.  The residue at a simple pole is
$$
\operatorname*{Res}_{\sigma=\sigma_{i,k}} Z_P(\sigma)
=
\frac{1-p^{-1}}{m_i\log p}
\prod_{\substack{j\ne i}}
\frac{1-p^{-1}}{1-p^{-1-m_j\sigma_{i,k}}}.
\tag{3.2}
$$
The Newton polygon of the denominator $\prod_i(p-q^{m_i})$ has slopes
$-1/m_i$ with horizontal length $m_i$; hence the pole real parts are exactly
the Newton slopes and the pole valuations $v_p(q)=\operatorname{Re}\sigma$
are $-1/m_i$ (equivalently root valuations $1/m_i$).

*Proof.*  Fubini and (1.2).  For the residue, near $\sigma_{i,k}$,
$1-p^{-1-m_i\sigma}\sim m_i\log p\,(\sigma-\sigma_{i,k})$ (the sign
disappears in the residue formula); the other factors are evaluated at
$\sigma_{i,k}$.  The Newton polygon statement is the standard Newton
polygon theorem applied to $p-q^{m_i}$. $\square$

---

## 4. Nondegenerate diagonal quadratic forms

Let $p$ be odd and
$Q(x)=\sum_{i=1}^d a_i x_i^2$ with $a_i\in\mathbb Z_p^\times$; put
$\Delta=\prod_i a_i\in\mathbb Z_p^\times$.  Define
$$
e=\begin{cases}
1,&d\ \text{odd},\\[2mm]
\eta\bigl((-1)^{d/2}\Delta\bigr),&d\ \text{even},
\end{cases}
\qquad \eta=\text{Legendre symbol mod }p.
\tag{4.1}
$$
Let $q=p^{-\sigma}$.

**Theorem 4.1.**  For every odd prime $p$ and every $d\ge1$,
$$
Z_Q(\sigma)=\int_{\mathbb Z_p^d}|Q(x)|_p^\sigma\,dx
$$
is given by the following rational functions of $q$:
$$
Z_Q(q)=
\begin{cases}
\dfrac{p-1}{p-q^2},&d=1,\\[3mm]
\dfrac{(p-1)(p^m-e)}{(p-q)(p^m-eq)},&d=2m\ \text{even},\\[3mm]
\dfrac{(p-1)(p^{2m+1}-q)}{(p-q)(p^{2m+1}-q^2)},&d=2m+1\ \text{odd}.
\end{cases}
\tag{4.2}
$$
In particular $Z_Q$ depends only on $d$ and on $e$, not on the individual
unit coefficients $a_i$.

*Proof.*  Let $M_k=\#\{x\bmod p^k:Q(x)\equiv0\pmod{p^k}\}$, $M_0=1$.
The number of zeros of $Q$ over $\mathbb F_p$ is
$$
M_1=\begin{cases}
p^{d-1},&d\ \text{odd},\\
p^{d-1}+(p-1)p^{d/2-1}e,&d\ \text{even},
\end{cases}
\qquad N:=M_1-1.
\tag{4.3}
$$
(This is the standard quadratic-form count over $\mathbb F_p$; for $d$ odd
it follows by a character sum, for $d$ even by the standard Gauss-sum
formula.)  Every nonzero zero of $Q$ mod $p$ is nonsingular because
$\nabla Q(x)=2Ax\neq0$ when $x\ne0$ and $A=\operatorname{diag}(a_i)$ is
invertible; hence each of the $N$ nonzero zeros lifts to
$p^{(d-1)(k-1)}$ solutions modulo $p^k$.  Solutions with all coordinates
divisible by $p$ are $x=py$ with $Q(y)\equiv0\pmod{p^{k-2}}$ and contribute
$p^dM_{k-2}$ (for $k\ge2$).  Thus
$$
M_k=Np^{(d-1)(k-1)}+p^dM_{k-2}\qquad(k\ge2).
\tag{4.4}
$$
Let $M(t)=\sum_{k\ge0}M_kt^k$; with $a=p^{d-1}$, $b=p^d$,
$$
M(t)=\frac{1+(1+N)t+\dfrac{Na t^2}{1-at}}{1-bt^2}.
\tag{4.5}
$$
Since $|Q|_p^\sigma=q^{v(Q)}$ and
$q^v=1+(q-1)\sum_{k=1}^v q^{k-1}$ for $v\ge0$, we obtain
$$
Z_Q(\sigma)=1+(q-1)\sum_{k\ge1}q^{k-1}p^{-dk}M_k
=1+\frac{q-1}{q}\left(M\!\left(\frac{q}{p^d}\right)-1\right).
\tag{4.6}
$$
Substituting (4.5) and $N$ from (4.3) yields (4.2) after elementary
cancellations (checked symbolically for $d\le6$, e=±1, in the script).
The original series converges for $|q|<1$, i.e. $\operatorname{Re}\sigma>0$;
the rational right-hand side gives the meromorphic continuation. $\square$

**Corollary 4.2 (poles, residues, zeros).**

(a) $d=1$: poles at $q=\pm\sqrt p$, i.e.
$\operatorname{Re}\sigma=-\tfrac12$ with imaginary parts
$\frac{\pi k}{\log p}$, all simple; no zeros; convergence
$\operatorname{Re}\sigma>-\tfrac12$.

(b) $d=2m$ even:
$$
\operatorname{den}(Z_Q)=(p-q)(p^m-eq).
$$
There are poles on $\operatorname{Re}\sigma=-1$ (from $q=p$, spacing
$2\pi/\log p$) and on $\operatorname{Re}\sigma=-m$ (from $q=ep^m$;
spacing $2\pi/\log p$, offset $0$ if $e=1$ and offset $\pi/\log p$ if
$e=-1$).  For $m\ge2$ all are simple.  For $m=1$:
$e=1$ (isotropic binary form, e.g. $x^2+y^2$ for $p\equiv1\pmod4$ or
$xy$ after a $\mathbb Q_p$-linear change) gives a **double pole** at
$q=p$; $e=-1$ (anisotropic binary form, e.g. $x^2+y^2$ for
$p\equiv3\pmod4$) gives two **simple** pole families at $q=\pm p$,
which interlace to imaginary spacing $\pi/\log p$ on $\operatorname{Re}\sigma=-1$.
There are no zeros.

(c) $d=2m+1$ odd, $m\ge1$: poles at $q=p$ ($\operatorname{Re}\sigma=-1$,
spacing $2\pi/\log p$) and at $q=\pm p^{d/2}$
($\operatorname{Re}\sigma=-d/2$, union of two lattices = spacing
$\pi/\log p$); all simple.  There is one simple zero at $q=p^d$, i.e.
$\sigma=-d$.  For $d=1$ the factor $p-q$ cancels and there is no zero.

In particular the log canonical threshold is
$\operatorname{lct}(Q)=1$ for $d\ge2$ and $1/2$ for $d=1$; the first pole
on the right is always at $\operatorname{Re}\sigma=-1$ for $d\ge2$
(except the double pole at $-1$ for $d=2,e=1$) and at $-1/2$ for $d=1$.
The origin pole line $\operatorname{Re}\sigma=-d/2$ is present for all
$d\ge2$; it matches the stationary-phase exponent $d/2$ of Theorem 6.1.

*Proof.*  Read off (4.2); zeros come from the numerator $p^{2m+1}-q$.
The Newton polygons are computed in Section 8 (Table 4.1).  Residues in
$\sigma$ follow from the change of variables $q=p^{-\sigma}$:
$$
\operatorname*{Res}_{\sigma=\sigma_0}Z_Q(\sigma)
=-\frac{\operatorname*{Res}_{q=q_0}Z_Q(q)}{\log p\; q_0},
\qquad q_0=p^{-\sigma_0}.
\tag{4.7}
$$
For instance, at the simple pole $q=p$ (i.e. $\sigma=-1$),
$$
\operatorname*{Res}_{q=p}Z_Q(q)=
\begin{cases}
-\dfrac{(p-1)(p^m-e)}{p^m-ep},&d=2m,\\[2mm]
-\dfrac{(p-1)(p^d-p)}{p^d-p^2},&d=2m+1,\ m\ge1,
\end{cases}
\tag{4.8}
$$
and at $q=ep^m$ ($d=2m$) the residue is
$-(p-1)(p^m-e)/(e(p-ep^m))$ (with the double-pole case $m=e=1$ read
separately). $\square$

**Table 4.1 (Newton polygon = pole/zero lines).**  For $q=p^{-\sigma}$,
the slopes of the Newton polygon of a polynomial in $q$ equal the real
parts of its roots in $\overline{\mathbb Q}_p$ (standard convention:
slope $s=-\text{valuation}$).

| denominator | vertices $(k,v_p)$ | slopes = $\operatorname{Re}\sigma$ of poles |
|---|---|---|
| $p-q^2$ ($d=1$) | $(0,1),(2,0)$ | $-1/2$ (2) |
| $(p-q)(p-q)=(p-q)^2$ ($d=2,e=1$) | $(0,2),(2,0)$ | $-1$ (2, double) |
| $p^2-q^2$ ($d=2,e=-1$) | $(0,2),(2,0)$ | $-1$ (2 simple roots $\pm p$) |
| $(p-q)(p^3-q^2)$ ($d=3$) | $(0,4),(2,1),(3,0)$ | $-3/2$ (2), $-1$ (1) |
| $(p-q)(p^2-q)$ ($d=4,e=1$) | $(0,3),(1,1),(2,0)$ | $-2$ (1), $-1$ (1) |
| $(p-q)(p^2+q)$ ($d=4,e=-1$) | $(0,3),(1,1),(2,0)$ | $-2$ (1), $-1$ (1) |
| $(p-q)(p^5-q^2)$ ($d=5$) | $(0,6),(2,1),(3,0)$ | $-5/2$ (2), $-1$ (1) |
| numerator $p^3-q$ ($d=3$ zero) | $(0,3),(1,0)$ | $-3$ (zero) |

---

## 5. The cusp dispersion $P(x,y)=x^2+y^3$

**Theorem 5.1.**  For every odd prime $p$ and all $\sigma\in\mathbb C$,
with $q=p^{-\sigma}$,
$$
Z_{x^2+y^3}(\sigma)
:=\int_{\mathbb Z_p^2}|x^2+y^3|_p^\sigma\,dx\,dy
=\frac{(p-1)\bigl(p^5+p^3q^2-p^3q-q^5\bigr)}
       {(p-q)(p^5-q^6)}.
\tag{5.1}
$$
The rational function is meromorphic on $\mathbb C$; the integral converges
absolutely for $\operatorname{Re}\sigma>-\frac56$ and (5.1) is its
meromorphic continuation.  In particular
$Z_{x^2+y^3}(0)=1$ (check $q=1$).

*Proof.*  Decompose $\mathbb Z_p^2$ (up to the measure-zero coordinate axes)
by the valuations $a=v_p(x)$, $b=v_p(y)$ into three regions.
Write $x=p^a u$, $y=p^b v$ with $u,v\in\mathbb Z_p^\times$; then
$dx\,dy=p^{-a-b}du\,dv$ and $|P|_p^\sigma=q^{v(P(x,y))}$ with
$q=p^{-\sigma}$.

**Region I: $2a<3b$.**  Here $|x^2+y^3|_p=|x|_p^2=p^{-2a}$, so
$$
Z_I=(1-p^{-1})\sum_{a\ge0}p^{-a}q^{2a}
      p^{-(\lfloor 2a/3\rfloor+1)}.
\tag{5.2}
$$
Indeed, for fixed $a$, summing the $y$-shells with $b\ge\lfloor2a/3\rfloor+1$
gives $\sum_{b\ge B}(1-p^{-1})p^{-b}=p^{-B}$.

**Region II: $2a>3b$.**  Here $|x^2+y^3|_p=|y|_p^3=p^{-3b}$, so
$$
Z_{II}=(1-p^{-1})\sum_{b\ge0}p^{-b}q^{3b}
      p^{-(\lfloor 3b/2\rfloor+1)}.
\tag{5.3}
$$

**Region III: $2a=3b$.**  Then $a=3k$, $b=2k$, $k\ge0$; writing
$x=p^{3k}u$, $y=p^{2k}v$ with $u,v$ units gives
$x^2+y^3=p^{6k}(u^2+v^3)$ and
$$
Z_{III}=\sum_{k\ge0}p^{-5k}q^{6k}
\int_{\mathbb Z_p^\times{}^2}|u^2+v^3|_p^\sigma\,du\,dv
=\frac{C(\sigma)}{1-q^6/p^5},
\tag{5.4}
$$
where $C(\sigma)=\int_{\mathbb Z_p^{\times 2}}|u^2+v^3|_p^\sigma\,du\,dv$.

We compute $C(\sigma)$.  For fixed $v\in\mathbb Z_p^\times$, the equation
$u^2=-v^3$ has either no solution mod $p$ (if $\eta(-v)=-1$) or exactly
two simple solutions $\pm u_0\pmod p$ (if $\eta(-v)=1$), which lift by
Hensel to roots $\pm u_0(v)\in\mathbb Z_p^\times$ of $u^2=-v^3$.  In the
second case, for $u$ in the two residue balls modulo $p$ around
$\pm u_0(v)$,
$$
|u^2+v^3|_p=|u-u_0(v)|_p\,|u+u_0(v)|_p
             =|u-u_0(v)|_p,
$$
the second factor being a unit; outside these two balls
$|u^2+v^3|_p=1$.  The integral over one ball is
$$
\int_{u\equiv u_0(v)\,(p)}|u-u_0(v)|_p^\sigma\,du
=p^{-1-\sigma}I(\sigma)=p^{-1-\sigma}K(\sigma),
\quad
K(\sigma):=I(\sigma)=\frac{1-p^{-1}}{1-p^{-1-\sigma}}.
$$
The two balls have total measure $2p^{-1}$; the complement among units has
measure $(1-p^{-1})-2p^{-1}=1-3p^{-1}$ (which is $0$ when $p=3$, still
correct).  Hence for $\eta(-v)=1$ the inner integral equals
$2p^{-1-\sigma}K(\sigma)+1-3p^{-1}$, while for $\eta(-v)=-1$ it equals
the total measure $1-p^{-1}$ of units.  Exactly half of the $p-1$ nonzero
residue classes $v\bmod p$ satisfy $\eta(-v)=1$ (because $v\mapsto-v$ is
a bijection and $\eta$ takes $\pm1$ equally).  Therefore
$$
\begin{aligned}
C(\sigma)
&=(1-p^{-1})\cdot\frac12\Bigl[(1-p^{-1})
  +\bigl(2p^{-1-\sigma}K(\sigma)+1-3p^{-1}\bigr)\Bigr]\\
&=(1-p^{-1})\Bigl(1-2p^{-1}+p^{-1-\sigma}K(\sigma)\Bigr).
\end{aligned}
\tag{5.5}
$$
Substituting (5.2)--(5.5), splitting $a\bmod3$ and $b\bmod2$ in the
geometric sums, gives (5.1) after elementary algebra; the identity was
verified symbolically (Section 8).  The right side has its first pole on
the line $\operatorname{Re}\sigma=-5/6$ (see Corollary 5.2), and the
series/integral converges for $\operatorname{Re}\sigma>-5/6$. $\square$

**Corollary 5.2 (poles, residues, zeros, Newton polygons).**  For
$q=p^{-\sigma}$, write $N(q)=p^5+p^3q^2-p^3q-q^5$ and
$D(q)=(p-q)(p^5-q^6)=p^6-p^5q-pq^6+q^7$.

*Poles.*  $D$ has the simple root $q=p$ and the six simple roots
$q^6=p^5$; the resultant
$\operatorname{Res}_q(N,D)=p^{27}(p-1)^2(p+1)^2(p^4+p^3+p^2+p+1)\neq0$
(at $p=5$ it equals $3351688385009765625000000$), so none cancels.  Thus:
- one simple pole family at $q=p$, i.e.
  $\sigma=-1+2\pi i k/\log p$ (sign of $k$ immaterial), with
  $\operatorname{Res}_{q=p}Z=1/p$ and
  $\operatorname{Res}_{\sigma=-1}Z=-1/(p^2\log p)$;
- six families at $q=p^{5/6}\zeta_6^k$, i.e.
  $\sigma=-\frac56+\frac{\pi i k}{3\log p}$ ($k\in\mathbb Z$;
  all poles on $\operatorname{Re}\sigma=-\frac56$ with spacing
  $\pi/(3\log p)$), simple.

*Newton polygon of $D$.*  Points $(k,v_p(D_k))$ are
$(0,6),(1,5),(6,1),(7,0)$; the lower convex hull is
$(0,6)\to(1,5)\to(7,0)$ with slopes $-1$ and $-5/6$.  Thus one pole has
$\operatorname{Re}\sigma=-1$ and six have $\operatorname{Re}\sigma=-5/6$,
in agreement with the roots above.  The log canonical threshold is
$\operatorname{lct}(x^2+y^3)=5/6$.

*Zeros.*  The numerator has degree $5$, with valuation points
$(0,5),(1,3),(2,3),(5,0)$.  Its lower convex hull is
$(0,5)\to(1,3)\to(5,0)$, slopes $-2$ and $-3/4$.  Since $N$ and $D$
are coprime, $Z$ has five zeros in $\overline{\mathbb Q}_p^\times$:
one with $v_p(q)=2$ (i.e. $\operatorname{Re}\sigma=-2$) and four with
$v_p(q)=3/4$ (i.e. $\operatorname{Re}\sigma=-3/4$, nonreal).  In
particular the spectral zeta density has zeros inside the holomorphy
half-plane $\operatorname{Re}\sigma>-5/6$.

(The case $p=2$ is not covered by this proof because $2$ is not a unit;
we leave it open.)

---

## 6. p-adic quadratic Gauss sums and oscillatory integrals

Let $p$ be odd and $\psi(x)=e^{2\pi i\{x\}_p}$ as before.

**Theorem 6.1.**  For $c\in\mathbb Q_p$, define
$G(c)=\int_{\mathbb Z_p}\psi(cx^2)\,dx$.  Then:
$$
G(c)=
\begin{cases}
1,&v_p(c)\ge1,\\[1mm]
\eta(c)\,\varepsilon_p\,p^{-1/2},&v_p(c)=0,\\[1mm]
p^{-k/2},&v_p(c)=-k,\ k\ge1\ \text{even},\\[1mm]
\eta(u)\,\varepsilon_p\,p^{-k/2},&c=p^{-k}u,\ k\ge1\ \text{odd},
\end{cases}
\tag{6.1}
$$
where $u\in\mathbb Z_p^\times$ and
$$
\varepsilon_p=\begin{cases}1,&p\equiv1\pmod4,\\ i,&p\equiv3\pmod4.\end{cases}
\tag{6.2}
$$
For $Q(x)=\sum_{i=1}^d a_i x_i^2$ with $a_i\in\mathbb Z_p^\times$ and
$\lambda\in\mathbb Q_p^\times$,
$$
I(\lambda):=\int_{\mathbb Z_p^d}\psi(\lambda Q(x))\,dx
=\prod_{i=1}^d G(\lambda a_i).
\tag{6.3}
$$
Consequently:
- if $|\lambda|_p\le p^{-1}$ (i.e. $v_p(\lambda)\ge1$), then $I(\lambda)=1$;
- if $|\lambda|_p=1$, then
  $I(\lambda)=\eta(\lambda^d\Delta)\varepsilon_p^d p^{-d/2}$;
- if $|\lambda|_p=p^k$ with $k\ge1$ (i.e. $\lambda=p^{-k}u$), then
  $$
  |I(\lambda)|_p=p^{-dk/2}=|\lambda|_p^{-d/2},
  \qquad
  I(\lambda)=p^{-dk/2}
  \begin{cases}
  1,&k\ \text{even},\\
  \eta(u^d\Delta)\varepsilon_p^d,&k\ \text{odd}.
  \end{cases}
  \tag{6.4}
  $$

*Proof.*  Since $\psi$ is trivial on $\mathbb Z_p$, $cx^2\in\mathbb Z_p$
for all $x\in\mathbb Z_p$ when $v_p(c)\ge1$, giving $G(c)=1$.  For
$v_p(c)=0$, the integrand is constant on cosets mod $p$:
$$
G(c)=\frac1p\sum_{x\bmod p}e^{2\pi i c x^2/p}
    =\frac1p S(c),
$$
and the classical quadratic Gauss sum is
$S(c)=\sum_{x\in\mathbb F_p}e^{2\pi i c x^2/p}
=\eta(c)\varepsilon_p\sqrt p$, giving the second line.  For
$c=p^{-k}u$ with $k\ge1$, the integrand depends on $x\bmod p^k$, so
$$
G(c)=p^{-k}T_k(u),\qquad
T_k(u)=\sum_{x\bmod p^k}e^{2\pi i u x^2/p^k}.
$$
The standard evaluation of the prime-power quadratic Gauss sum is
$$
T_k(u)=
\begin{cases}
p^{k/2},&k\ \text{even},\\
\eta(u)\,\varepsilon_p\,p^{k/2},&k\ \text{odd}.
\end{cases}
\tag{6.5}
$$
(It follows from $T_1(u)=S(u)$ and the recursion obtained by splitting
$x\bmod p^{j}$; alternatively by $p$-adic stationary phase.)  Dividing by
$p^k$ gives the last two lines of (6.1).  Formula (6.3) is Fubini.  The
explicit cases follow by multiplying the unit parts and using the
multiplicativity of $\eta$.  $\square$

**Remark 6.2 (stationary phase and the zeta pole).**
For $d\ge2$ the pole line $\operatorname{Re}\sigma=-d/2$ of Theorem 4.1
coincides with the decay exponent in (6.4): the p-adic Fresnel
integral decays as $|\lambda|_p^{-d/2}$ as $|\lambda|_p\to\infty$, just as
the archimedean Fresnel integral decays as $|\lambda|^{-d/2}$.  The
outer pole $\operatorname{Re}\sigma=-1$ comes from the smooth zero locus
of $Q$ and has no oscillatory-integral counterpart for the unit ball
cutoff at $\lambda$ integral (where $I(\lambda)=1$).

Numerical verification to 60 digits for $p=3,5,7$, $u$ units, $0\le k\le4$
gives maximum error $\approx 2.6\times10^{-61}$ (Section 8).

---

## 7. Comparison with the archimedean Epstein zeta

For a positive-definite integral quadratic form $Q$ in $d$ variables, the
archimedean analogue of $Z_Q$ is the Epstein zeta
$$
Z_Q^{\infty}(s)=\sum_{m\in\mathbb Z^d\setminus\{0\}}Q(m)^{-s},
\qquad \operatorname{Re}s>d/2,
\tag{7.1}
$$
satisfying
$$
\Lambda_Q(s):=\pi^{-s}\Gamma(s)Z_Q^{\infty}(s)
=(\det Q)^{-1/2}\Lambda_{Q^{-1}}(d/2-s).
\tag{7.2}
$$
It has a simple pole at $s=d/2$ with residue
$\pi^{d/2}/(\Gamma(d/2)\sqrt{\det Q})$, and trivial zeros at negative
integers (except possibly when $Q$ is degenerate; for integral positive
definite $Q$, $Z_Q^{\infty}(-n)=0$ for $n\ge1$ because $1/\Gamma(s)$
vanishes).  For example, for $Q=x^2+y^2$,
$Z_Q^\infty(s)=4\zeta(s)\beta(s)$
($\beta$ the Dirichlet beta function), and the completed
$\Lambda(s)=\pi^{-s}\Gamma(s)4\zeta(s)\beta(s)$ is symmetric
$s\mapsto1-s$; numerical check at $s=0.3,0.7$ gives
$|\Lambda(0.3)-\Lambda(0.7)|=1.24\times10^{-60}$, and the residue at
$s=1$ is $\pi$ to $10^{-8}$.

The p-adic local zeta behaves very differently:

| feature | archimedean Epstein $Z_Q^\infty(s)$ | p-adic local $Z_Q(\sigma)$ |
|---|---|---|
| definition | lattice sum over $\mathbb Z^d\setminus0$ | Haar integral over $\mathbb Z_p^d$ |
| analytic shape | $\pi^{-s}\Gamma(s)Z$ functional equation | rational in $q=p^{-\sigma}$; no $\Gamma$ |
| poles | single critical pole $s=d/2$ | finitely many vertical lines $\operatorname{Re}\sigma=-1,-d/2$ (and $-1/2$ for $d=1$) with infinite towers spaced $2\pi/\log p$ or $\pi/\log p$ |
| arithmetic dependence | $\det Q$ in residue and dual form $Q^{-1}$ | Legendre symbol $e=\eta((-1)^{d/2}\det Q)$ controls cancellations and double vs simple poles |
| zeros | trivial zeros at $s=-n$ | even $d$: none; odd $d\ge3$: $Q_d$ has zero at $\sigma=-d$; cusp: zeros with real parts $-2,-3/4$ |
| Weyl/oscillation | $\Gamma$ factors | p-adic stationary phase $|\lambda|_p^{-d/2}$ matches origin pole |

A naive p-adic analogue of (7.2) obtained by dropping $\Gamma$ and
replacing $s$ by $\sigma$ is **false** as a symmetry statement: the pole
set of $Z_Q(\sigma)$ lies entirely in $\operatorname{Re}\sigma<0$ (for
$\operatorname{Re}\sigma\ge0$ the integral is holomorphic and equal to
$1$ at $\sigma=0$), while $Z_{Q^{-1}}(d/2-\sigma)$ would have poles only
for $\operatorname{Re}\sigma>d/2$.  The correct p-adic functional equation
is Tate's local functional equation for Fourier transforms of homogeneous
distributions (with p-adic gamma/Gauss factors), not a direct
$s\mapsto d/2-s$ symmetry of the unit-ball integral.  This is a sharp
structural difference from the archimedean KK circle.

---

## 8. Certified computation

The script [`padic_kk_polynomial_zeta.py`](padic_kk_polynomial_zeta.py)
uses exact `fractions`/`sympy` arithmetic for all rational identities,
Newton polygons and residues, and `mpmath` at 60 decimal digits for
numerical checks; its full output is
[`padic_kk_polynomial_zeta.txt`](padic_kk_polynomial_zeta.txt).
Reproduce with
```
python3 padic_kk_polynomial_zeta.py > padic_kk_polynomial_zeta.txt
```

Checks performed and results:

1. **Exact solution counts.**  The recurrence (4.4) for $Q$ is compared
   with brute-force counting modulo $p^k$ for $(p,d)=(3,2),(5,2),(7,2),
   (5,3),(3,3)$ and $k\le3$: all match (e.g. $p=5,d=3,k=2$:
   $725=725$).
2. **Symbolic generating-function identities.**  Substitution of $N$ from
   (4.3) into (4.5)--(4.6) is simplified by `sympy` and equals (4.2) for
   $d=1,\ldots,6$ and $e=\pm1$ (output `True`).
3. **Quadratic-form series checks.**  The closed formulas (4.2) are
   compared with the exact $M_k$-series (4.6) for $K=250$ at $q=0.1,0.5$
   for several $(p,d,e)$; residuals are $\le 2\times10^{-61}$ (limited only
   by 60-digit arithmetic).
4. **Cusp exact counts and Taylor checks.**  $M_k$ is computed exactly for
   $p=3$ ($k\le9$), $p=5$ ($k\le8$), $p=7$ ($k\le6$); the first
   $8$ Taylor coefficients of the rational function (5.1) agree exactly
   with $\mu_k=p^{-2k}M_k-p^{-2(k+1)}M_{k+1}$; at $q=0.2,0.5,0.8$ the
   $120$-term exact Taylor expansion agrees with (5.1) to $\le 1.3\times
   10^{-60}$; and $Z_{x^2+y^3}(0)=1.00000000000000000000$.  The
   valuation-region identity leading to (5.1) is checked symbolically
   (`True`).
5. **Newton polygons and residues.**  Lower convex hulls and slopes for
   $P=x^m$, $Q_d$ ($d\le5$, $e=\pm1$) and the cusp are printed in
   Table 4.1 and Corollary 5.2; the resultant of cusp numerator and
   denominator is nonzero (at $p=5$ it is
   $3351688385009765625000000$), so all five zeros and seven poles are
   genuine.
6. **Gauss sums.**  Finite sums $p^{-k}\sum_{x\bmod p^k}
   e^{2\pi i u x^2/p^k}$ agree with (6.1) for $p=3,5,7$, units $u$ and
   $0\le k\le4$ to $\le 2.6\times10^{-61}$; products for $d=2,3$ and
   $\lambda=1,2/p,1/p^2$ match (6.3)--(6.4).
7. **Archimedean comparison.**  For $Q=x^2+y^2$,
   $Z=4\zeta(s)\beta(s)$; $|\Lambda(0.3)-\Lambda(0.7)|=1.24\times
   10^{-60}$ and the residue at $s=1$ is $3.14159267944$ (expected $\pi$,
   limited by the finite-difference step $10^{-8}$).

**Remark on the p-adic Gauss sums.**  For $p=3,5,7$ and $k\ge1$ the
formula (6.5) is exact; note in particular the exceptional equalities
$G(u)=G(u/p)=\eta(u)\varepsilon_p p^{-1/2}$ for units $u$ and the
non-generic dependence on $u$ for even $k$.

---

## 9. Proved / computed / open ledger

### Proved (self-contained in this report)
- Definition of the p-adic polynomial-dispersion KK object and local
  spectral zeta density $\zeta_P(s)$.
- Propositions 1.2 (compact-dual obstruction) and 1.3 (global divergence).
- Proposition 2.1 (Igusa rationality; standard resolution proof sketch).
- Theorem 3.1 (monomial normal crossings, poles, residues, Newton polygon).
- Theorem 4.1 and Corollary 4.2 (all diagonal nondegenerate quadratic
  forms over odd $p$, explicit rational zeta, poles, residues, zeros,
  arithmetic splitting by the Legendre symbol).
- Theorem 5.1 and Corollary 5.2 (cusp $x^2+y^3$, all odd $p$, exact
  zeta, poles, residues, zeros, Newton polygon).
- Theorem 6.1 (p-adic quadratic Gauss sums and oscillatory integral
  stationary phase).
- Section 7 comparison with archimedean Epstein zeta (including proof by
  pole location that no naive p-adic Epstein symmetry holds).

### Computed and certified
- Exact counts $M_k$ and symbolic verification of all rational identities
  and Newton polygons (Section 8, script/output).
- 60-digit numerical verification of series, Taylor expansions, residues,
  Gauss sums and archimedean Epstein functional equation.

### Open / limitations
- **$p=2$ quadratic forms and cusp**: our proofs use $2\in\mathbb Z_p^\times$
  (and $3$ for the derivative? the cusp proof uses only $2$ unit and
  $p\ge3$; p=2 requires a separate dyadic calculation).  We did not treat
  $p=2$.
- **General non-diagonal quadratic forms with non-unit coefficients and
  general Newton-nondegenerate polynomials**: Theorem 4.1 covers unit
  diagonal forms, i.e. good reduction; forms with coefficients divisible
  by $p$ have different reduction types and are not covered.  For general
  $P$, Igusa's rationality (Proposition 2.1) is cited/proved by resolution
  sketch, while an explicit Denef--Hoornaert/Varchenko formula in terms of
  a subdivision of the Newton polyhedron is not derived here.
- **Global KK/field-theoretic construction**: no canonical p-adic
  functional integral or partition function over the infinite-dimensional
  field space is constructed; Propositions 1.2--1.3 show why the local
  momentum-cell zeta is the well-defined finite object instead.  The
  physical normalization of $\alpha$ and coupling to external Minkowski
  modes is formal.
- **Tate local functional equation**: the exact p-adic Fourier-transform
  functional equation with p-adic gamma factors is stated as the correct
  replacement of (7.2) but not derived in full generality; only the
  obstruction to the naive $\sigma\mapsto d/2-\sigma$ symmetry is proved.
- **p-adic zero distribution**: zeros of the cusp numerator in
  $\overline{\mathbb Q}_p$ are located by valuation only; their exact
  arguments and any Newton-polygon refinement are not computed.

---

## 10. References (standard background)

- J. Igusa, *An Introduction to the Theory of Local Zeta Functions*,
  AMS/IP Studies in Advanced Mathematics 14 (2000).
- J. Denef, *Report on Igusa's local zeta function*, Séminaire Bourbaki
  741 (1991).
- J. Denef and F. Loeser, *Motivic integration, quotient singularities
  and the McKay correspondence*, Compositio Math. 105 (1997); and
  Denef--Hoornaert, *Newton polyhedra and Igusa's local zeta function*,
  J. Number Theory 89 (2001).
- N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*,
  2nd ed., Springer GTM 58 (1984) (Newton polygons, Gauss sums).
- V. S. Vladimirov, I. V. Volovich, E. I. Zelenov, *p-adic Analysis and
  Mathematical Physics*, World Scientific (1994).
- A. Weil, *Basic Number Theory* (quadratic forms over local fields,
  Gauss sums).
- D. Mumford, *Tata Lectures on Theta I* (Epstein zeta functional
  equation).
