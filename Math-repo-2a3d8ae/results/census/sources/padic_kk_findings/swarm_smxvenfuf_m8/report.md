# Bruhat–Tits tree Kaluza–Klein theory

**Swarm `smxvenfuf`, member `m8`, direction `d3`.**
Companion files: reproducible script [kk_tree.py](kk_tree.py), full computed output
[kk_tree_output.txt](kk_tree_output.txt), exact graph6/characteristic-polynomial
certificates [certificates.txt](certificates.txt).  All paths are in this directory
`.ultramath/smxvenfuf/m8/`.

---

## 0. Executive summary

The p-adic/ultrametric internal space studied here is the **Bruhat–Tits tree**
$T_p$ of $\mathrm{PGL}_2(\mathbb Q_p)$, the $(p+1)$-regular tree whose boundary is
$\mathbb P^1(\mathbb Q_p)$ (Serre, *Trees*).  A compact level-$p$ Kaluza–Klein (KK)
internal space is a finite connected $(p+1)$-regular graph
$X=\Gamma\backslash T_p$, the quotient by the free cocompact deck group
$\Gamma\le \mathrm{Aut}(T_p)$ (of rank
$r=E-V+1=\frac{p-1}{2}V+1$).  The KK Laplacian is
$$\Delta_X=(p+1)I-A_X,\qquad \mu_j=p+1-\lambda_j(A_X),\qquad m_j=\sqrt{\mu_j},$$
so that a massless scalar on $\mathbb R^{1,D-2}\times X$ reduces to a tower of
external fields of real masses $m_j$.  A second, non-compact object is the
**loxodromic quotient** $X_\gamma=\langle\gamma\rangle\backslash T_p$ for a
hyperbolic $\gamma\in\mathrm{PGL}_2(\mathbb Q_p)$ of translation length
$\ell=|v_p(\alpha/\beta)|\ge1$; it is the graph version of the p-adic BTZ
exterior: an $\ell$-cycle with $p-1$ infinite rooted $p$-ary trees attached at
each cycle vertex.

**What is proved.**  (i) Exact Ihara–Bass determinant, reciprocity
$D_X(u)=(pu^2)^V D_X(1/(pu))$, a non-backtracking trace formula, and the
matrix-tree identity $D_X'(1)=(p-1)V\tau(X)$; a Ramanujan characterization by
the location of the nontrivial Ihara poles (after removing the trivial
factors $(1\mp u)(1\mp pu)$).  (ii) The Kesten–McKay
measure appears as the $V\to\infty$ (girth $\to\infty$) spectral limit; the
heat trace and spectral zeta of $T_p$ are given explicitly, the zeta is entire
and its positive integer values are rational functions of $p$ with explicit
formulae.  (iii) A self-contained girth-form Alon–Boppana bound proves that no
family of compact quotients with injectivity radius $\to\infty$ can have a KK
mass gap larger than $(\sqrt p-1)^2$; Ramanujan quotients attain this bound,
and explicit non-Ramanujan quotients are certified by exact integer root
counts.  (iv) For the loxodromic quotient $X_\gamma$, the resolvent is computed
exactly by periodisation; the spectrum of $\Delta_{X_\gamma}$ is purely
absolutely continuous and equals the band
$[(\sqrt p-1)^2,(\sqrt p+1)^2]$ — there is **no discrete KK tower** — while
the second-sheet poles (quasinormal modes) lie exactly on the ellipse
$(p+1)\cos\phi+i(p-1)\sin\phi$, $\phi\in\frac{2\pi}{\ell}\mathbb Z$.  (v) The
p-adic Newton polygon of the Ihara polynomial has all slopes in $[0,1]$,
symmetric under $\alpha\mapsto1-\alpha$, of total slope $V$; the slopes are
determined from the $p$-adic Newton slopes of the adjacency characteristic
polynomial by an explicit transformation.

**What is obstructed.**  The archimedean KK features that fail are the
unbounded momentum tower (the tree Laplacian is bounded), the $t^{-1/2}$
Weyl/heat-trace divergence and the $s=1/2$ spectral-zeta pole (the zeta is
entire), a uniform positive lower gap above $(\sqrt p-1)^2$ (Alon–Boppana),
and a p-adic notion of positive mass (no ordering of $\mathbb Q_p$; the
p-adic arithmetic invariant is instead the Newton polygon of the Ihara
polynomial).  The loxodromic quotient has no normalisable KK modes at all.
The archimedean prime-restricted zeta $P(s)$ (natural boundary $\Re s=0$)
also has no direct tree counterpart: the tree Euler product is over closed
geodesics (conjugacy classes in $\Gamma$) and is rational; since the
non-backtracking matrix $B$ has row sums $p$, its convergence disc is always
$|u|<1/p$.  The $q$-dependence of the *nontrivial* pole structure is
nevertheless arithmetic: after removing the trivial factors
$(1-u)(1-pu)$ (and $(1+u)(1+pu)$ when $X$ is bipartite), all remaining
poles lie outside $|u|<p^{-1/2}$ exactly when $X$ is Ramanujan in the
standard sense (all eigenvalues $|\lambda_i|\le2\sqrt p$, except the trivial
$\pm(p+1)$).

**Certified computations.**  200 finite regular graphs were verified
symbolically (exact integer polynomials): Ihara–Bass, reciprocity, trace
formula through $n=10$, and $D'(1)=(p-1)V\tau$.  Exact moment checks
$\operatorname{tr}(A^{2k})/V=m_{2k}$ hold for all pairs with $2k<\operatorname{girth}$.
The spectral zeta at fractional arguments is enclosed by rigorous interval
arithmetic; the theta series is given with an explicit tail bound
$<10^{-100}$ at the tested points.  Non-Ramanujan and Ramanujan examples are
certified by exact rational root counting of integer characteristic
polynomials.  Loxodromic periodisation and resolvent recurrences are verified
to $6\cdot10^{-51}$; the spectral density integrates to $1$ at 40-digit
precision.

---

## 1. The p-adic KK object

### 1.1 The Bruhat–Tits tree

Let $p$ be a prime.  The Bruhat–Tits tree $T=T_p$ of
$\mathrm{PGL}_2(\mathbb Q_p)$ is the graph whose vertices are homothety classes
$[L]$ of $\mathbb Z_p$-lattices $L\subset\mathbb Q_p^2$; two classes are
adjacent if they have representatives $L\supset L'\supset pL$ with
$[L:L']=p$.  It is a tree, is $(p+1)$-regular (the $p+1$ neighbours of
$[\mathbb Z_p^2]$ correspond to the $p+1$ lines in $\mathbb F_p^2$), and
$\mathrm{PGL}_2(\mathbb Q_p)$ acts transitively on vertices with stabiliser
$\mathrm{PGL}_2(\mathbb Z_p)$.  Its boundary is $\partial T=\mathbb P^1(\mathbb Q_p)$.
We use the combinatorial path metric with all edges of length $1$.

### 1.2 Compact internal spaces and the KK reduction

**Definition 1.1 (p-adic tree KK space).**  A *compact level-$p$ tree KK
space* is a finite connected $(p+1)$-regular graph $X$.  Equivalently
$X\simeq\Gamma\backslash T_p$, where $\Gamma\le\mathrm{Aut}(T_p)$ is the free
cocompact deck group of the universal covering $T_p\to X$, of rank
$$r=E-V+1=\frac{p-1}{2}V+1.$$
When $\Gamma$ is required to lie in the arithmetic subgroup
$\mathrm{PGL}_2(\mathbb Q_p)\le\mathrm{Aut}(T_p)$ one obtains the arithmetic
subclass; all identities below depend only on the graph $X$ and hold for the
full class.  (We make no claim about which finite $(p+1)$-regular graphs are
quotients by lattices in $\mathrm{PGL}_2(\mathbb Q_p)$; the deck group in
$\mathrm{Aut}(T_p)$ suffices for the spectral theory.)

**Definition 1.2 (KK reduction).**  Let $D\ge2$ and let $\Phi$ be a real scalar
field on $\mathbb R^{1,D-2}\times X$ with action
$$S[\Phi]=\frac12\int_{\mathbb R^{1,D-2}\times X}
\left((\partial_t\Phi)^2-|\nabla_{\mathbb R^{D-2}}\Phi|^2
-\langle\Phi,\Delta_X\Phi\rangle_X\right)\,dt\,dx\,d\nu_X,$$
where $d\nu_X$ is counting measure on vertices and
$$\Delta_X=(p+1)I-A_X.$$
Expanding in an orthonormal eigenbasis of $\Delta_X$ gives external fields
$\phi_j$ of masses
$$m_j^2=\mu_j=p+1-\lambda_j(A_X),\qquad j=0,\dots,V-1,$$
with $\lambda_0(A_X)=p+1$ (constants) and $\mu_0=0$.  The **KK spectrum** is
the multiset $\{m_j\}_{j=0}^{V-1}$; the **KK mass gap** is
$$\gamma(X):=\min_{j:\mu_j>0}\sqrt{\mu_j}=\sqrt{p+1-\lambda_2(X)},$$
where $\lambda_2$ is the second largest adjacency eigenvalue (with
$\lambda_1=p+1$).  We write
$$\mathcal S(X)=\{(\mu_j,m_j)\}_{j=0}^{V-1},\qquad
\zeta_X(s)=\sum_{j:\mu_j>0}\mu_j^{-s}.$$

### 1.3 Loxodromic quotient

**Definition 1.3 (p-adic BTZ exterior).**  An element
$\gamma\in\mathrm{PGL}_2(\mathbb Q_p)$ is hyperbolic (loxodromic) if its
eigenvalues $\alpha,\beta\in\mathbb Q_p^\times$ satisfy
$|\alpha/\beta|_p\ne1$; its translation length on $T_p$ is
$$\ell(\gamma)=|v_p(\alpha/\beta)|\in\mathbb Z_{\ge1}.$$
The quotient graph $X_\gamma=\langle\gamma\rangle\backslash T_p$ is a cycle of
length $\ell$ (a loop if $\ell=1$, two parallel edges if $\ell=2$) with
$p-1$ infinite rooted $p$-ary trees attached at each cycle vertex.  It is the
combinatorial p-adic analogue of the BTZ exterior.  The axis of $\gamma$ is
the unique bi-infinite geodesic joining its two fixed points
$\xi_\pm\in\mathbb P^1(\mathbb Q_p)$; after conjugation $\gamma$ acts on the
boundary by $z\mapsto p^\ell z$.

---

## 2. Exact identities for compact quotients

Throughout this section $X$ is a finite connected $(p+1)$-regular graph with
$V$ vertices, $E=\frac{p+1}{2}V$ edges, adjacency matrix $A=A_X$,
Laplacian $\Delta_X=(p+1)I-A$, and characteristic polynomial
$$P_X(t)=\det(tI-A)=\prod_{i=1}^V(t-\lambda_i).$$

### 2.1 The Ihara–Bass polynomial

Define the **Ihara polynomial**
$$D_X(u):=\det\!\left(I_V-Au+pu^2 I_V\right)=\prod_{i=1}^V(1-\lambda_i u+pu^2)
=u^V P_X(u^{-1}+pu)\in\mathbb Z[u].$$
Let $\vec E$ be the set of $2E$ directed edges and let $B$ be the $2E\times2E$
**non-backtracking matrix**: $B_{(e,f)}=1$ if $\operatorname{head}(e)=\operatorname{tail}(f)$
and $f\ne \bar e$ (the reversal of $e$), and $0$ otherwise.

**Theorem 2.1 (Ihara–Bass, reciprocity, trace formula).**
1. **Ihara–Bass determinant formula.**
   $$Z_X(u):=\det(I_{2E}-uB)^{-1}
   =\frac{1}{(1-u^2)^{E-V}D_X(u)}
   =\frac{1}{\det(I_{2E}-uB)}.$$
   Equivalently $Z_X(u)^{-1}=(1-u^2)^{E-V}D_X(u)$.
   This $Z_X$ is the Ihara zeta function
   $$\prod_{[C]}\left(1-u^{\ell(C)}\right)^{-1}$$
   over oriented prime reduced closed walks modulo cyclic shift.
2. **Reciprocity.**  $D_X$ has constant term $1$, leading coefficient $p^V$,
   and
   $$D_X(u)=(pu^2)^V D_X\!\left(\frac1{pu}\right).$$
   Equivalently the zeros of $D_X$ pair as $u\leftrightarrow 1/(pu)$; the
   "nontrivial" zeta $z_X(u):=D_X(u)^{-1}$ satisfies
   $$z_X\!\left(\frac1{pu}\right)=(pu^2)^V z_X(u).$$
3. **Trace formula.**  Let $\alpha_i,\beta_i$ be the two roots of
   $x^2-\lambda_i x+p=0$ (so $\alpha_i+\beta_i=\lambda_i$,
   $\alpha_i\beta_i=p$).  Then the number $N_n$ of closed non-backtracking
   walks of length $n$ in $X$ is
   $$N_n=\sum_{i=1}^V(\alpha_i^n+\beta_i^n)+2(E-V)\,\mathbf 1_{2\mid n},
   \qquad n\ge1,$$
   and for $|u|<\rho(B)^{-1}$,
   $$\log Z_X(u)=\sum_{n\ge1}\frac{N_n}{n}u^n.$$
   The eigenvalues of $B$ are the $2V$ numbers $\alpha_i,\beta_i$ together
   with $+1$ and $-1$, each with multiplicity $E-V$.
4. **Matrix-tree identity and pole order.**  Let $\tau(X)$ be the number of
   spanning trees of $X$.  Then
   $$D_X'(1)=(p-1)\prod_{i=2}^V\mu_i=(p-1)V\,\tau(X).$$
   Equivalently the pole order of $Z_X$ at $u=1$ is
   $E-V+1=r=\operatorname{rank}\pi_1(X)$.

**Proof.**
(1) Let $S,T$ be the $V\times2E$ tail and head matrices
($S_{v,e}=1$ iff $v=\operatorname{tail}(e)$, $T_{v,e}=1$ iff
$v=\operatorname{head}(e)$), and let $J$ be the reversal permutation matrix
($J_{e,f}=1$ iff $f=\bar e$).  Then
$$B=T^{\mathsf T}S-J,\qquad ST^{\mathsf T}=A,\qquad SJ=T,\qquad TT^{\mathsf T}=(p+1)I.$$
Check the last identity: $(SJT^{\mathsf T})=TT^{\mathsf T}$ has diagonal
$p+1$ and off-diagonal $0$ (a vertex is the head of exactly $p+1$ directed
edges; there is no directed edge whose head and tail are different fixed
vertices in the diagonal matrix $TT^{\mathsf T}$ — more explicitly
$(TT^{\mathsf T})_{v,w}=|\{e:\operatorname{head}(e)=v,\operatorname{head}(e)=w\}|=(p+1)\delta_{vw}$).
Since $J^2=I$ and $\operatorname{tr}J=0$, $\det(I+uJ)=(1-u^2)^E$ and
$(I+uJ)^{-1}=(1-u^2)^{-1}(I-uJ)$.  Using the rank-$V$ determinant lemma,
$$\begin{aligned}
\det(I_{2E}-uB)
&=\det(I+uJ-uT^{\mathsf T}S)\\
&=(1-u^2)^E\det\!\left(I_V-\frac{u}{1-u^2}S(I-uJ)T^{\mathsf T}\right)\\
&=(1-u^2)^E\det\!\left(I_V-\frac{u}{1-u^2}\bigl(A-u(p+1)I_V\bigr)\right)\\
&=(1-u^2)^{E-V}\det\!\left((1-u^2)I_V-uA+u^2(p+1)I_V\right)\\
&=(1-u^2)^{E-V}\det(I_V-uA+pu^2I_V).
\end{aligned}$$
The Euler product expansion
$\det(I-uB)^{-1}=\exp(\sum_{n\ge1}N_nu^n/n)$ proves the equivalence with the
Ihara product.

(2) From $D_X(u)=\prod_i(1-\lambda_i u+pu^2)$ and
$1-\lambda_i/(pu)+p/(p^2u^2)=(pu^2)^{-1}(1-\lambda_i u+pu^2)$ we get
$D_X(1/(pu))=(pu^2)^{-V}D_X(u)$.

(3) Evaluating the factorization
$\det(I-uB)=(1-u^2)^{E-V}\prod_i(1-\alpha_i u)(1-\beta_i u)$ gives the
eigenvalues of $B$, and
$$\operatorname{tr}(B^n)=\sum_i(\alpha_i^n+\beta_i^n)+(E-V)(1+(-1)^n).$$
Since $\operatorname{tr}(B^n)=N_n$, the trace formula follows.

(4) At $u=1$ the factor $i=1$ (with $\lambda_1=p+1$) is the only vanishing
factor of $D_X$; its derivative at $u=1$ is $p-1$, and for $i\ge2$ the factor
equals $\mu_i$.  Hence $D_X'(1)=(p-1)\prod_{i\ge2}\mu_i$.  Kirchhoff's
matrix-tree theorem for the graph Laplacian $\Delta_X=(p+1)I-A$ says
$\prod_{i\ge2}\mu_i=V\tau(X)$.  Finally, near $u=1$,
$Z_X^{-1}=(1-u^2)^{E-V}D_X(u)$ has a zero of order $E-V+1$, which is
$r=E-V+1$. $\square$

**Corollary 2.2 (Ramanujan criterion by the nontrivial Ihara poles).**
The non-backtracking matrix $B$ has row sums $p$; since $X$ is connected,
$\rho(B)=p$ and the Euler product defining $Z_X$ converges for $|u|<1/p$.
The factor $i=1$ ($\lambda_1=p+1$) of $D_X$ is $(1-u)(1-pu)$, so $Z_X$
always has a trivial pole at $u=1/p$ (and also at $u=-1/p$ when $X$ is
bipartite, from $\lambda_V=-(p+1)$).  Define $X$ to be *Ramanujan* if every
eigenvalue $\lambda_i$ satisfies either $|\lambda_i|\le2\sqrt p$ or
$\lambda_i=\pm(p+1)$ (only $+(p+1)$ occurs for non-bipartite $X$).  Put
$$D_X^{\mathrm{nr}}(u):=
\begin{cases}
\dfrac{D_X(u)}{(1-u)(1-pu)(1+u)(1+pu)},&X\text{ bipartite},\[3mm]
\dfrac{D_X(u)}{(1-u)(1-pu)},&X\text{ non-bipartite}.
\end{cases}$$
Then
$$X\text{ is Ramanujan}\iff
\text{all zeros of }D_X^{\mathrm{nr}}\text{ satisfy }|u|\ge\frac1{\sqrt p}.$$
Equivalently, every pole of $Z_X$ in $0<|u|<p^{-1/2}$ is one of the trivial
poles $u=1/p$ (and $u=-1/p$ in the bipartite case).  If $X$ has an
exceptional eigenvalue $\lambda_i\notin\{\pm(p+1)\}$ with
$|\lambda_i|>2\sqrt p$, then the corresponding root $\alpha_i$ or $\beta_i$
satisfies $\sqrt p<|\cdot|<p$, and $Z_X$ has a nontrivial pole at
$1/\alpha_i$ (or $1/\beta_i$) in the annulus $p^{-1}<|u|<p^{-1/2}$.

**Proof.**  Row sums $p$ give $\rho(B)=p$ (Perron–Frobenius, connected).
For an eigenvalue $\lambda_i$, the roots of $x^2-\lambda_i x+p=0$ satisfy
$|\alpha_i|=|\beta_i|=\sqrt p$ iff $|\lambda_i|\le2\sqrt p$; if
$|\lambda_i|>2\sqrt p$ and $\lambda_i\neq\pm(p+1)$, then
$\sqrt p<\max(|\alpha_i|,|\beta_i|)<p$ (the upper bound follows from
$|\lambda_i|\le p+1$, with equality only at $\pm(p+1)$; at
$\lambda=\pm(p+1)$ the roots are $\pm1,\pm p$).  The poles of
$Z_X=\det(I-uB)^{-1}$ are the reciprocals of the eigenvalues of $B$
besides the trivial $\pm1$ factors from $(1-u^2)^{E-V}$ at $|u|=1$.  The
claimed criterion follows. $\square$

**Example 2.3.**  For $K_{p+2}$ (complete graph, $V=p+2$) the eigenvalues are
$p+1$ and $-1$ (multiplicity $p+1$), so
$$D_{K_{p+2}}(u)=(1-u)(1-pu)(1+u+pu^2)^{p+1}.$$
For $K_{p+1,p+1}$ ($V=2p+2$) the eigenvalues are $\pm(p+1)$ and $0$ (mult
$2p$), so
$$D_{K_{p+1,p+1}}(u)=(1-u^2)(1-p^2u^2)(1+pu^2)^{2p}.$$
These formulae are used in §5.

### 2.2 The tree spectral measure and exact KK limit

Let $A=A_{T_p}$ be the adjacency operator on $\ell^2(T_p)$ (well defined by
$(Af)(x)=\sum_{d(x,y)=1}f(y)$).

**Theorem 2.4 (Kesten–McKay measure).**
1. The spectrum of $A$ on $\ell^2(T_p)$ is $[-2\sqrt p,2\sqrt p]$; it is
   purely absolutely continuous with spectral measure at the origin
   $$d\nu_p(\lambda)=\rho_p(\lambda)\,d\lambda,\qquad
   \rho_p(\lambda)=\frac{(p+1)\sqrt{4p-\lambda^2}}{2\pi\bigl((p+1)^2-\lambda^2\bigr)},
   \quad |\lambda|\le2\sqrt p.$$
2. Its Stieltjes transform is
   $$g_p(z):=\int\frac{d\nu_p(\lambda)}{1-z\lambda}
   =\frac{2p}{(p-1)+(p+1)\sqrt{1-4pz^2}},\qquad |z|<\frac1{2\sqrt p},$$
   and its moments are
   $$m_n:=\int\lambda^n\,d\nu_p(\lambda),\qquad
   m_{2k+1}=0,$$
   $$\boxed{\,m_{2k}=(p+1)^{2k}-\sum_{i=1}^k C_{i-1}p^i(p+1)^{2k-2i+1}\,},$$
   where $C_{i-1}=\frac1i\binom{2i-2}{i-1}$ are Catalan numbers.
   Equivalently $m_{2k}$ is the number of closed walks of length $2k$ from a
   vertex in $T_p$; the generating series is
   $$\sum_{k\ge0}m_{2k}z^{2k}
   =\frac{(p+1)\sqrt{1-4pz^2}-(p-1)}{2\bigl(1-(p+1)^2z^2\bigr)}.$$
   First values: $m_0=1,m_2=p+1,m_4=2p^2+3p+1,m_6=5p^3+9p^2+5p+1$.

**Proof.**  For $z\in\mathbb C\setminus[-2\sqrt p,2\sqrt p]$ let
$r=r(z)$ be the root of $p r^2-zr+1=0$ with $|r|<1/\sqrt p$.  The function
$$G_z(x,y):=-\frac{r^{\,d(x,y)+1}}{1-r^2}$$
satisfies $(A-z)G_z(\cdot,y)=\delta_y$: this is immediate for $d\ge1$ from
$z=r^{-1}+pr$, and at $d=0$ from $(p+1)G_z(1)-zG_z(0)=1$ and
$z-(p+1)r=(1-r^2)/r$.  Since $\sum_y|G_z(x,y)|^2<\infty$ for
$|r|<1/\sqrt p$ (the shells $\{d(x,y)=d\}$ have $(p+1)p^{d-1}$ vertices),
$G_z$ is a bounded (indeed Hilbert–Schmidt) inverse of $A-z$, so
$\sigma(A)\subset[-2\sqrt p,2\sqrt p]$.

For $\lambda=2\sqrt p\cos\theta$, $0<\theta<\pi$, the boundary value from the
upper half-plane is $r=e^{-i\theta}/\sqrt p$, and
$$G_{\lambda+i0}(0,0)=-\frac{\sqrt p}{(p-1)\cos\theta+i(p+1)\sin\theta}.$$
Taking imaginary parts and using
$(p-1)^2\cos^2\theta+(p+1)^2\sin^2\theta=(p+1)^2-\lambda^2$ gives
$\rho_p(\lambda)=\frac1\pi\operatorname{Im}G_{\lambda+i0}(0,0)$ equal to the
stated formula.  Stieltjes inversion gives the spectral measure; since
$G_z(0,0)\sim-1/z$ as $z\to\infty$, $\int\rho_p=1$.  This also shows the
support is the whole interval and there are no atoms.

The function $F(w):=\int(w-\lambda)^{-1}d\nu_p(\lambda)=-G_w(0,0)$ equals
$r(w)/(1-r(w)^2)$ with $r(w)=(w-\sqrt{w^2-4p})/(2p)$, and rationalising gives
$F(w)=2p/[(p-1)w+(p+1)\sqrt{w^2-4p}]$.  Then
$g_p(z)=F(1/z)/z=2p/[(p-1)+(p+1)\sqrt{1-4pz^2}]$, and the displayed formula
follows from
$\sqrt{1-4pz^2}=1-2\sum_{k\ge1}C_{k-1}p^kz^{2k}$ and
$(1-(p+1)^2z^2)^{-1}=\sum_{j\ge0}(p+1)^{2j}z^{2j}$. $\square$

**Theorem 2.5 (KK spectral zeta and heat trace).**
1. For a finite quotient $X$,
   $$\Theta_X(t):=\operatorname{Tr}e^{-t\Delta_X}
   =e^{-(p+1)t}\sum_{i=1}^V e^{t\lambda_i}\quad(t>0),$$
   and $\Theta_X(t)\to V$ as $t\to0^+$; it is entire in $t$ and bounded by
   $Ve^{2(p+1)|t|}$.  The spectral zeta
   $$\zeta_X(s)=\sum_{j:\mu_j>0}\mu_j^{-s}$$
   is an entire function of $s\in\mathbb C$ (a finite sum of exponentials
   $e^{-s\log\mu_j}$).
2. If $X_n$ is a sequence of finite connected $(p+1)$-regular graphs with
   $\operatorname{girth}(X_n)\to\infty$, then the empirical spectral measures
   $\mu_{X_n}:=\frac1{V_n}\sum_i\delta_{\lambda_i}$ converge weakly to
   $\nu_p$.  Consequently, uniformly for $t$ in compact subsets of
   $\mathbb C$,
   $$\lim_{n\to\infty}\frac{\Theta_{X_n}(t)}{V_n}
   =\Theta_{T_p}(t):=e^{-(p+1)t}\sum_{k\ge0}\frac{m_{2k}}{(2k)!}\,t^{2k},$$
   and for every $s\in\mathbb C$,
   $$\lim_{n\to\infty}\frac{\zeta_{X_n}(s)}{V_n}
   =\zeta_{T_p}(s):=\int_{(\sqrt p-1)^2}^{(\sqrt p+1)^2}\mu^{-s}\,d\nu_p(p+1-\mu).$$
   The series for $\Theta_{T_p}$ converges with the explicit tail bound
   $$\left|\Theta_{T_p}(t)e^{(p+1)t}
   -\sum_{k=0}^K\frac{m_{2k}}{(2k)!}t^{2k}\right|
   \le \frac{x^{2K+2}}{(2K+2)!}\frac{1}{1-\frac{x^2}{(2K+3)(2K+4)}},
   \qquad x=2\sqrt p\,|t|,\quad x^2<(2K+3)(2K+4).$$
3. $\zeta_{T_p}(s)$ is entire in $s$.  For every integer $n\ge1$,
   $$\zeta_{T_p}(n)=\frac{p\,P_n(p)}{(p-1)^{2n-1}(p+1)^n}\in\mathbb Q(p),$$
   where
   $$\begin{aligned}
   P_1&=1,\\
   P_2&=p^2+1,\\
   P_3&=p^4+p^3+4p^2+p+1,\\
   P_4&=p^6+3p^5+11p^4+10p^3+11p^2+3p+1,\\
   P_5&=p^8+6p^7+26p^6+46p^5+66p^4+46p^3+26p^2+6p+1,\\
   P_6&=p^{10}+10p^9+55p^8+150p^7+288p^6+336p^5+288p^4+150p^3+55p^2+10p+1.
   \end{aligned}$$
   Numerically $\zeta_{T_2}(1)=2/3$, $\zeta_{T_2}(2)=10/9$,
   $\zeta_{T_2}(3)=86/27$; $\zeta_{T_3}(1)=3/8$,
   $\zeta_{T_3}(2)=15/64$; $\zeta_{T_5}(1)=5/24$, etc.

**Proof.**  (1) is immediate from the spectral theorem; boundedness of
$\Delta_X$ (eigenvalues in $[0,2(p+1)]$) gives $\Theta_X(0)=V$.

(2) For fixed $k$ with $2k<\operatorname{girth}(X_n)$, every closed walk of
length $2k$ is backtracking-reducible (a reduced closed walk of length
$2k<\operatorname{girth}$ would contain a cycle of length $\le2k$), hence
lifts to a closed walk in $T_p$; therefore
$\frac1V\operatorname{tr}(A_{X_n}^{2k})=m_{2k}$ exactly.  Since
$\|A_{X_n}\|\le p+1$, moments converge and the empirical measures are tight
on $[-(p+1),p+1]$; polynomial approximation gives weak convergence to the
unique measure with moments $m_k$, namely $\nu_p$.  Since
$\lambda\mapsto e^{-t(p+1-\lambda)}$ is entire and bounded on the compact
spectral interval, the heat-trace limit follows.  The tail bound uses
$|m_{2k}|\le(2\sqrt p)^{2k}$ and the ratio estimate for the exponential
series.  For $\zeta$, the function
$g_s(\lambda)=(p+1-\lambda)^{-s}$ is continuous on $[-2\sqrt p,2\sqrt p]$
because $(\sqrt p-1)^2>0$ for $p\ge2$; weak convergence gives the limit.  The
limit is entire because $\mu\in[(\sqrt p-1)^2,(\sqrt p+1)^2]$ is bounded away
from $0$.

(3) Put $F(w)=\int d\nu_p(\lambda)/(w-\lambda)$.  From Theorem 2.4,
$$F(w)=\frac{2p}{(p-1)w+(p+1)\sqrt{w^2-4p}}
=\frac{(p+1)\sqrt{w^2-4p}-(p-1)w}{2(w^2-(p+1)^2)},$$
and $F$ satisfies the quadratic equation
$((p+1)^2-w^2)F(w)^2-(p-1)wF(w)+p=0$.  Since
$$\int\frac{d\nu_p(\lambda)}{(w-\lambda)^n}
=\frac{(-1)^{n-1}}{(n-1)!}F^{(n-1)}(w),$$
evaluating at $w=p+1$ gives the formula; extracting the Taylor expansion of
$F(p+1+\varepsilon)$ (or using the displayed quadratic equation) yields the
listed $P_n$.  $\square$

**Remark 2.6 (exact values are rational).**  The denominators
$(p-1)^{2n-1}(p+1)^n$ come from the branch point $w=p+1$ where
$\sqrt{w^2-4p}=\sqrt{(p-1)^2}$ is rational in $\mathbb Q_p$; this is a
genuine $p$-adic–rational phenomenon: all integer positive moments of the
tree spectral measure lie in $\mathbb Q(p)$.

---

## 3. Alon–Boppana no-gap theorem and Ramanujan quotients

Write the adjacency eigenvalues in decreasing order
$\lambda_1=p+1\ge\lambda_2\ge\dots\ge\lambda_V\ge-(p+1)$.

**Theorem 3.1 (quantitative Alon–Boppana, girth form).**
Let $X$ be a finite connected $(p+1)$-regular graph of girth $g$, and let
$2r+1<g$.  Put
$$S_r:=1+\frac{p+1}{p}\sum_{d=1}^r p^{d/2},\qquad
B_r:=1+\frac{p+1}{p-1}(p^r-1),\qquad
K_r:=\frac{S_r^2}{B_r},$$
and
$$F_r:=\langle f,f\rangle=1+\frac{r(p+1)}p,\qquad
\langle f,Af\rangle=\frac{2r(p+1)}{\sqrt p}=2\sqrt p\,(F_r-1).$$
If $2\sqrt p(F_r-1)>(p+1)K_r$, then
$$\lambda_2(X)\ge R_p(r):=
\frac{2\sqrt p\,(F_r-1)-(p+1)K_r}{F_r}
=2\sqrt p-\frac{2\sqrt p+(p+1)K_r}{F_r}.$$
Since $K_r\to K_\infty\in(0,\infty)$ and $F_r\to\infty$,
$\lim_{r\to\infty}R_p(r)=2\sqrt p$.  In particular, for any sequence
$X_n$ of connected $(p+1)$-regular graphs with $\operatorname{girth}(X_n)\to\infty$,
$$\liminf_{n\to\infty}\lambda_2(X_n)\ge2\sqrt p.$$
(The general Alon–Boppana–Nilli theorem gives the same conclusion for any
sequence with $V(X_n)\to\infty$; we cite Nilli (1991) for that generality.)

**Proof.**  Since $2r+1<g$, the ball $B_r(o)$ around any vertex $o$ is
isometric to the ball of radius $r$ in the $(p+1)$-regular tree (otherwise a
cycle in $B_r(o)$ would have length at most $2r+1$).  The number
of vertices at distance $d\ge1$ is $n_d=(p+1)p^{d-1}$.  Define
$$f(x)=\begin{cases}p^{-d(o,x)/2},&d(o,x)\le r,\\0,&d(o,x)>r.\end{cases}$$
Then
$$\langle f,f\rangle=1+\sum_{d=1}^r (p+1)p^{d-1}p^{-d}=1+\frac{r(p+1)}p=F_r,$$
and
$$\langle f,Af\rangle=2\sum_{d=0}^{r-1}n_{d+1}p^{-d/2}p^{-(d+1)/2}
=2\sum_{d=0}^{r-1}(p+1)p^{-1/2}=\frac{2r(p+1)}{\sqrt p}.$$
Also $S_r=\langle f,1\rangle$, and
$|B_r|=B_r=1+\frac{p+1}{p-1}(p^r-1)\le V$.  Let
$f'=f-\frac{S_r}{V}\mathbf1$.  Then $f'\perp\mathbf1$, and by
Cauchy–Schwarz $K_r\le F_r$, with
$$\langle f',f'\rangle=F_r-\frac{S_r^2}{V}\ge F_r-K_r>0,$$
$$\langle f',Af'\rangle
=\langle f,Af\rangle-(p+1)\frac{S_r^2}{V}
\ge2\sqrt p(F_r-1)-(p+1)K_r.$$
If the last expression is nonnegative, the Rayleigh quotient gives
$$\lambda_2(X)\ge\frac{\langle f',Af'\rangle}{\langle f',f'\rangle}
\ge\frac{2\sqrt p(F_r-1)-(p+1)K_r}{F_r}=R_p(r).$$
The asymptotics are immediate: $S_r\sim \frac{p+1}{\sqrt p(\sqrt p-1)}p^{r/2}$,
$B_r\sim\frac{p+1}{p-1}p^r$, so $K_r\to K_\infty<\infty$, while
$F_r\sim r(p+1)/p\to\infty$. $\square$

**Corollary 3.2 (no uniform KK gap above $(\sqrt p-1)^2$).**
For a compact quotient $X$ the KK mass gap squared is
$$\gamma(X)^2=p+1-\lambda_2(X).$$
1. If $\operatorname{girth}(X_n)\to\infty$, then
   $$\limsup_{n\to\infty}\gamma(X_n)^2\le p+1-2\sqrt p=(\sqrt p-1)^2.$$
2. $\gamma(X)^2\ge(\sqrt p-1)^2$ iff $\lambda_2(X)\le2\sqrt p$ (the
   one-sided Ramanujan bound; it holds in particular for every Ramanujan
   graph in the standard sense above).  Thus $(\sqrt p-1)^2$ is the optimal
   asymptotic KK gap and is attained by Ramanujan quotients.
3. For every $p$, $K_{p+2}$ and $K_{p+1,p+1}$ are Ramanujan and have gap
   squared $p+2$ and $p+1$ respectively; the Petersen graph ($p=2$,
   $\lambda_2=1$) and the Heawood graph ($p=2$, girth $6$, $\lambda_2=\sqrt2$)
   are Ramanujan.  Infinite families of Ramanujan quotients of $T_p$ are
   known by Lubotzky–Phillips–Sarnak (we do not reprove their construction).

**Proof.**  (1) is Theorem 3.1; (2) is the definition $\lambda_2\le2\sqrt p$;
(3) follows from the explicit spectra: $K_{p+2}$ has eigenvalues
$(p+1),-1,\dots,-1$; $K_{p+1,p+1}$ has $\pm(p+1)$ and $0$ with multiplicity
$2p$; Petersen has $3,1^5,(-2)^4$; Heawood has $\pm3,\pm\sqrt2$ (each
$\pm\sqrt2$ with multiplicity $6$). $\square$

**Exact certified counterexamples to a uniform gap.**
The script enumerates all connected simple $(p+1)$-regular graphs for
$p=2$ ($V\le14$), $p=3$ ($V\le12$), $p=5$ ($V\le10$), $p=7$ ($V\le10$) and
computes $\lambda_2$.  Summary:

| $p$ | $V$ | # graphs | $\lambda_2$ interval | $2\sqrt p$ | # non-Ramanujan |
|---|---:|---:|---|---:|---:|
| 2 | 4 | 1 | $[-1,-1]$ | 2.828427 | 0 |
| 2 | 6 | 2 | $[0,1]$ | 2.828427 | 0 |
| 2 | 8 | 5 | $[1,2.236068]$ | 2.828427 | 0 |
| 2 | 10 | 19 | $[1,2.778457]$ | 2.828427 | 0 |
| 2 | 12 | 85 | $[1.532089,2.832258]$ | 2.828427 | 1 |
| 2 | 14 | 509 | $[1.414214,2.895107]$ | 2.828427 | 29 |
| 3 | 6 | 1 | $[0,0]$ | 3.464102 | 0 |
| 3 | 8 | 6 | $[0,2]$ | 3.464102 | 0 |
| 3 | 10 | 59 | $[1,3.372281]$ | 3.464102 | 0 |
| 3 | 12 | 1544 | $[1,3.691863]$ | 3.464102 | 12 |
| 5 | 8 | 1 | $[0,0]$ | 4.472136 | 0 |
| 5 | 10 | 21 | $[1,2]$ | 4.472136 | 0 |
| 7 | 9 | 1 | $[-1,-1]$ | 5.291503 | 0 |
| 7 | 10 | 1 | $[0,0]$ | 5.291503 | 0 |

The exceptional (non-Ramanujan) graphs are certified exactly by integer
characteristic polynomial and Sturm/root counting, e.g.:
- $p=2,V=12$, nauty index 79, graph6 ``K?`CPbGP`gEG``: $P_X(t)=t^{12}-18t^{10}-10t^9+109t^8+112t^7-223t^6-326t^5+58t^4+196t^3+9t^2-36t$.
  Sympy `count_roots` in $(707107/250000,\,4)$ is $2$, hence
  $\lambda_2>707107/250000>2\sqrt2=2.828427\dots$ (numerically
  $\lambda_2=2.832257797\dots$).
- $p=2,V=14$, nauty index 45, graph6 ``M??CB@o[CaP_B_B_?``: same interval
  count $2$, $\lambda_2=2.855772507\dots>2\sqrt2$.
- $p=3,V=12$, nauty index 207, graph6 ``K?BEHrEmBoFG``: count in
  $(1732051/500000,5)$ is $2$, $\lambda_2=3.498199231\dots>2\sqrt3$.
- $p=3,V=12$, nauty index 1513, graph6 ``KCOcbQUdbWLG``: same count $2$,
  $\lambda_2=3.691862780\dots>2\sqrt3$.
- Ramanujan certificates: Petersen ($\lambda_2=1$), Heawood
  ($\lambda_2=\sqrt2$), $K_4,K_{3,3},K_5,K_7$ each have exactly one root
  above the rational upper bound $q>2\sqrt p$ (namely the Perron root
  $p+1$), hence $\lambda_2\le q<2\sqrt p$.

For all 156 enumerated (graph,$r$) pairs with $r=\lfloor(g-2)/2\rfloor$,
the bound $R_p(r)\le\lambda_2$ of Theorem 3.1 was checked with zero
violations.  The exact characteristic polynomials of the exceptional graphs
are in [certificates.txt](certificates.txt).

---

## 4. The loxodromic quotient $X_\gamma$ (p-adic BTZ)

Let $\gamma\in\mathrm{PGL}_2(\mathbb Q_p)$ be hyperbolic with translation
length $\ell\ge1$, and let $X_\gamma=\langle\gamma\rangle\backslash T_p$.
Denote by $A_\gamma$ the adjacency operator on $\ell^2(X_\gamma)$ and by
$\Delta_\gamma=(p+1)I-A_\gamma$.

**Theorem 4.1 (resolvent and spectrum).**
1. For $z\in\mathbb C\setminus[-2\sqrt p,2\sqrt p]$, let $r=r(z)$ be the
   analytic root of $pr^2-zr+1=0$ with $|r|<1/\sqrt p$.  For lifts
   $\tilde x,\tilde y\in T_p$ of $x,y\in X_\gamma$, the resolvent kernel is
   $$G_z^\gamma(x,y)=\sum_{n\in\mathbb Z}G_z(\tilde x,\gamma^n\tilde y)
   =-\frac{r}{1-r^2}\sum_{n\in\mathbb Z}r^{d(\tilde x,\gamma^n\tilde y)},$$
   which converges absolutely and defines the bounded inverse
   $(A_\gamma-z)^{-1}$.
2. For $x,y$ on the axis (cycle) indexed by $i,j\in\mathbb Z/\ell\mathbb Z$
   and $d\in\{0,\dots,\ell-1\}$ congruent to $j-i\bmod\ell$,
   $$G_z^\gamma(i,j)=-\frac{r}{1-r^2}\cdot\frac{r^d+r^{\ell-d}}{1-r^\ell}.$$
   For a vertex $x$ at distance $h$ from the axis,
   $$G_z^\gamma(x,x)=-\frac{r}{1-r^2}\left(1+\frac{2r^{2h+\ell}}{1-r^\ell}\right).$$
3. The spectrum of $A_\gamma$ is exactly $[-2\sqrt p,2\sqrt p]$ and is
   purely absolutely continuous; accordingly the spectrum of
   $\Delta_\gamma$ is exactly $[(\sqrt p-1)^2,(\sqrt p+1)^2]$.  In
   particular there are no discrete ($\ell^2$) KK eigenmodes: the
   non-compact p-adic BTZ exterior has no discrete KK tower.
4. The spectral measure at a vertex $x$ at depth $h$ has density
   $$\rho_x(\lambda)=\frac1\pi\operatorname{Im}G^\gamma_{\lambda+i0}(x,x)
   \ge0\quad\text{a.e.},\qquad \int_{-2\sqrt p}^{2\sqrt p}\rho_x(\lambda)\,d\lambda=1,$$
   with the boundary value obtained from $r=e^{-i\theta}/\sqrt p$,
   $\lambda=2\sqrt p\cos\theta$, $0<\theta<\pi$.

**Proof.**  On $T_p$ the kernel $G_z$ satisfies $(A-z)G_z=\delta$.  Averaging
over the deck group $\langle\gamma\rangle$ gives
$(A_\gamma-z)G_z^\gamma=\delta$ on the quotient; absolute convergence for
$|r|<1/\sqrt p$ follows from
$d(\tilde x,\gamma^n\tilde y)\ge \ell|n|-C_{x,y}$ and $|r|<1$.  Boundedness
(Hilbert–Schmidt) follows from
$\sum_{y\in X_\gamma}|G^\gamma_z(x,y)|^2<\infty$, using exponential growth
$\#\{y:d(x,y)=D\}\le C p^D$ and $p|r|^2<1$.  Hence
$\mathbb C\setminus[-2\sqrt p,2\sqrt p]$ is contained in the resolvent set.
The explicit formulae follow by summing geometric series; for $x$ at depth
$h$ one has $d(\tilde x,\gamma^n\tilde x)=2h+\ell|n|$ for $n\ne0$ and $0$
for $n=0$, giving the displayed diagonal formula.

To identify the spectrum inside the band, use the boundary value
$r=e^{-i\theta}/\sqrt p$: for $x$ at depth $h$ the diagonal Green function
is finite and has a limit on both sides of the band; Stieltjes inversion
gives a density $\rho_x\ge0$ (by positivity of the spectral measure) whose
integral equals $1$ because $G_z^\gamma(x,x)\sim-1/z$ as $z\to\infty$ and a
contour around the cut gives $\int\rho_x=1$.  Thus $\rho_x$ is not
identically zero; being real-analytic on $(0,\pi)$ it is positive except
possibly isolated zeros, so the spectral measure is absolutely continuous
with support the whole interval.  At the band edges the formula is bounded
($r=\pm1/\sqrt p$, $1-r^\ell\ne0$), so there are no atoms there either.
$\square$

**Theorem 4.2 (quasinormal poles / second sheet).**
For the axis-to-axis entries and the diagonal kernels above, the periodised
kernel as a function of $r$ has the rational meromorphic expression above
and continues meromorphically to the second sheet $1/\sqrt p<|r|$ (in
particular to the annulus $1/\sqrt p<|r|<1$, where the series converges).
Its poles occur at the $\ell$-th roots of unity:
- $r=1$ ($z=p+1$): double pole for every $\ell$;
- $r=-1$ ($z=-(p+1)$): double pole if $\ell$ is even, removable if $\ell$
  is odd;
- $r=e^{2\pi i k/\ell}$, $1\le k\le\ell-1$ with $k\ne\ell/2$ if $\ell$ is
  even: simple poles.

Their images in the adjacency spectral plane are
$$\boxed{\ z_k=p\,e^{2\pi i k/\ell}+e^{-2\pi i k/\ell}
=(p+1)\cos\frac{2\pi k}{\ell}+i(p-1)\sin\frac{2\pi k}{\ell},\qquad
k=0,\dots,\ell-1.\ }$$
They lie on the ellipse
$$\frac{(\Re z)^2}{(p+1)^2}+\frac{(\Im z)^2}{(p-1)^2}=1.$$
For the KK mass-squared variable $s=p+1-z$ they are
$$s_k=(p+1)\left(1-\cos\frac{2\pi k}{\ell}\right)
-i(p-1)\sin\frac{2\pi k}{\ell},$$
lying on $\frac{(\Re s-(p+1))^2}{(p+1)^2}+\frac{(\Im s)^2}{(p-1)^2}=1$.
For large $\ell$, the low-lying poles have
$$\operatorname{Im}z_k=\frac{2\pi(p-1)}{\ell}\,k+O(\ell^{-3}),\qquad
\Re z_k=(p+1)+O(\ell^{-2}),$$
with imaginary spacing $2\pi(p-1)/\ell$; the pole set depends only on
$(p,\ell)$, not on the unit part of the eigenvalues of $\gamma$.

**Proof.**  For $x$ on the axis, the diagonal formula
$G^\gamma_z(x,x)=-\frac r{1-r^2}\frac{1+r^\ell}{1-r^\ell}$ (and the depth-$h$
formula) shows poles where $1-r^\ell=0$ or $1-r^2=0$.  The order statements
follow from the numerators at roots of unity: at $r^\ell=1$, $r\ne\pm1$ the
numerator is $2$ (or $2r^{2h+\ell}$), while $1-r^2$ and $1-r^\ell$ are
non-zero/simple; at $r=\pm1$ both $1-r^2$ and (when applicable) $1-r^\ell$
vanish.  Since $z=pr+r^{-1}$ and $dz/dr=p-r^{-2}\ne0$ at $|r|=1$, the
orders in $z$ equal those in $r$.  The image formula is immediate. $\square$

**Numerical checks (from [kk_tree_output.txt](kk_tree_output.txt)).**
- For $p=2,3,5$ and $\ell=1,2,3,4$ the identity
  $z_k=pr_k+r_k^{-1}$ and the ellipse equation hold to $<10^{-45}$.
- The periodisation sum with 1201 terms agrees with the closed formula to
  $2.67\cdot10^{-51}$ at $z=1.3+0.7i$.
- The recurrence $(A_\gamma-z)G^\gamma=\delta$ at cycle and depth-1 vertices
  has maximal residual $5.98\cdot10^{-51}$.
- The density integral $\int\rho_x=1$ holds to $<10^{-25}$ for
  $p=2,3,5$, $\ell=1,2,3$, $h=0,1$, and the sampled density is positive
  (minimum sampled $9.2\cdot10^{-6}>0$).
- Finite truncations $X_{p,\ell,D}$ (cycle of length $\ell$, trees to depth
  $D\le6$) have all eigenvalues inside $[-2\sqrt p,2\sqrt p]$, with extreme
  eigenvalues approaching $\pm2\sqrt p$ as $D$ grows; e.g. for
  $p=2,\ell=2$: $D=2$ gives $\lambda_{\min}=-2.000000$, $D=6$ gives
  $\lambda_{\min}=-2.596598$ (band edge $-2.828427$).

---

## 5. Newton polygons of the p-adic Ihara zeta

Let $p$ be the prime defining $T_p$.  For a finite quotient $X$, the Ihara
polynomial $D_X(u)\in\mathbb Z[u]$ has constant term $1$ and leading
coefficient $p^V$.  We consider its Newton polygon with respect to the
$p$-adic valuation $v=v_p$: the lower convex hull of the points
$(i,v(a_i))$ for $D_X(u)=\sum_{i=0}^{2V}a_i u^i$.  Slopes of the Newton
polygon are the negatives of the $p$-adic valuations of the roots
$u\in\overline{\mathbb Q}_p$.

**Theorem 5.1 (Newton polygon of the Ihara polynomial).**
Let $P_X(t)=\det(tI-A)=\prod_{i=1}^V(t-\lambda_i)$ and let
$v_i=v_p(\lambda_i)\in\mathbb Q_{\ge0}\cup\{\infty\}$ (where
$v_i=\infty$ iff $\lambda_i=0$).  Then:
1. $D_X(u)=u^VP_X(u^{-1}+pu)\in\mathbb Z[u]$, $D_X(0)=1$,
   $D_X$ has degree $2V$ with leading coefficient $p^V$.
2. Every root $u$ of $D_X$ in $\overline{\mathbb Q}_p$ satisfies
   $$-1\le v_p(u)\le0,\qquad\text{equivalently}\qquad 1\le|u|_p\le p.$$
3. The multiset of Newton slopes of $D_X$ (determined by $P_X$'s slopes) is
   $$\bigcup_{i=1}^V
   \begin{cases}
   \{v_i,\,1-v_i\},&0\le v_i\le\tfrac12,\\[2mm]
   \{\tfrac12,\tfrac12\},&v_i\ge\tfrac12\ \text{or}\ v_i=\infty.
   \end{cases}$$
   In particular all slopes lie in $[0,1]$; the slope multiset is symmetric
   under $\alpha\mapsto1-\alpha$; the total horizontal length is $2V$, the
   vertical height is $V$, and the sum of slopes is $V$.
4. The trivial factor $(1-u^2)^{E-V}$ of $Z_X^{-1}$ contributes roots
   $u=\pm1$ of valuation $0$ (slope $0$), and the remaining zeros/poles of
   the Ihara zeta in $\overline{\mathbb Q}_p^\times$ lie in the annulus
   $1\le|u|_p\le p$.

**Proof.**  For each $i$, the factor
$1-\lambda_i u+pu^2$ has Newton polygon with points $(0,0)$,
$(1,v_i)$ (or no finite point if $\lambda_i=0$) and $(2,1)$; its lower
convex hull has slopes $v_i$ and $1-v_i$ if $v_i\le1/2$, and the single
slope $1/2$ (twice) if $v_i\ge1/2$ (for $v_i=\infty$ the factor is
$1+pu^2$ with two roots of valuation $-1/2$, slopes $1/2,1/2$).  The Newton
polygon of a product is the Minkowski sum of the factor Newton polygons, so
the slopes add as multisets, giving (3).  Since $v_i\ge0$ (the $\lambda_i$
are algebraic integers), all slopes lie in $[0,1]$; the symmetry
$v_i+(1-v_i)=1$ and $1/2+1/2=1$ gives (3); the total horizontal length is
$2V$ and the vertical rise is $v(D_X(0))-v(\text{leading})=0-V$, i.e. sum
of slopes $V$.  The root statements (2) and (4) follow from
$v_p(u)=-\text{slope}$. $\square$

**Examples (exact computations in [kk_tree_output.txt](kk_tree_output.txt)).**
- $K_{p+2}$: $D=(1-u)(1-pu)(1+u+pu^2)^{p+1}$ gives slopes
  $0$ (multiplicity $V$) and $1$ (multiplicity $V$); hull
  $(0,0)\to(V,0)\to(2V,V)$.
- $K_{p+1,p+1}$: $D=(1-u^2)(1-p^2u^2)(1+pu^2)^{2p}$ gives slopes
  $0$ (mult $2$), $1/2$ (mult $4p$), $1$ (mult $2$); for example
  $p=2,V=6$: $\{0^2,(\tfrac12)^8,1^2\}$; $p=5,V=12$:
  $\{0^2,(\tfrac12)^{20},1^2\}$.
- Petersen ($p=2,V=10$): $P$ slopes $-1$ (mult $4$), $0$ (mult $6$);
  $D$ slopes $0^6,(\tfrac12)^8,1^6$.
- Heawood ($p=2,V=14$): $P$ slopes $-\tfrac12$ (mult $12$), $0$ (mult $2$);
  $D$ slopes $0^2,(\tfrac12)^{24},1^2$.
- Non-Ramanujan cubic $V=12$ (#79): $P$ slopes $-2$ (mult 1), $0$ (mult 10),
  and one zero eigenvalue; $D$ slopes $0^{10},(\tfrac12)^4,1^{10}$.
- Non-Ramanujan 4-regular $V=12$ (#1513): $P$ slopes $0$ (mult 11) and one
  zero eigenvalue; $D$ slopes $0^{11},(\tfrac12)^2,1^{11}$.

All exact Newton polygons and the transformation from $P$ to $D$ were
verified symbolically for the listed graphs.

---

## 6. Comparison with the archimedean circle, and sharp obstructions

| Property | Archimedean circle $S^1(L)$ | Compact tree quotient $X=\Gamma\backslash T_p$ | Loxodromic $X_\gamma$ |
|---|---|---|---|
| Spectrum of $\Delta$ | $\{k^2/L^2:k\in\mathbb Z\}$ discrete, unbounded | finite $\{\mu_j\}\subset[0,2(p+1)]$, bounded | purely ac band $[(\sqrt p-1)^2,(\sqrt p+1)^2]$ |
| Momentum / UV | unbounded $|k|/L\to\infty$ | bounded ($A$ has spectrum in $[-2\sqrt p,2\sqrt p]$ on $T_p$; finite graphs in $[-(p+1),p+1]$) | bounded band |
| Heat trace $t\to0^+$ | $\sim L/\sqrt{4\pi t}\to\infty$ | $\Theta_X(t)\to V$ (finite) | density finite; no trace-class sum |
| Spectral zeta | $2L^{2s}\zeta(2s)$, simple pole at $s=1/2$, meromorphic | finite sum $\sum\mu_j^{-s}$ entire | integral $\int\mu^{-s}d\nu_x$ entire |
| Functional equation | completed Riemann zeta $s\leftrightarrow1-s$ | reciprocity $D_X(u)=(pu^2)^VD_X(1/(pu))$; zeros pair $u\leftrightarrow1/(pu)$ | no compact zeta; QNM poles on ellipse |
| Euler product | over rational primes (prime-restricted $P(s)$ has natural boundary $\Re s=0$) | Ihara product over closed geodesics; rational; converges for $|u|<1/p$; nontrivial poles in $|u|<p^{-1/2}$ iff non-Ramanujan | — |
| Zeros/poles | nontrivial zeros etc. | $p$-adic zeros in annulus $1\le|u|_p\le p$; Newton slopes in $[0,1]$ symmetric | second-sheet poles on ellipse |
| p-adic positivity | mass² $k^2/L^2\ge0$ in ordered $\mathbb R$ | mass² is real spectral value; $\mathbb Q_p$ not orderable | same |

### Sharp obstructions

**(O1) No uniform KK gap above $(\sqrt p-1)^2$.**  Theorem 3.1 and Corollary
3.2: for any sequence of compact level-$p$ quotients with girth $\to\infty$,
$\limsup\gamma(X_n)^2\le(\sqrt p-1)^2$.  Explicit non-Ramanujan quotients
attain gaps below this bound, e.g. the cubic $V=12$ graph #79 has
$\gamma^2=3-2.832257797\dots=0.167742\dots<(\sqrt2-1)^2=0.171573\dots$.
Thus an archimedean-style uniform positive gap is impossible in the
large-volume/girth limit; Ramanujan quotients are exactly the optimal ones.

**(O2) No discrete KK tower in the loxodromic exterior.**  Theorem 4.1(3):
for every hyperbolic $\gamma$, $\sigma(\Delta_{X_\gamma})=
[(\sqrt p-1)^2,(\sqrt p+1)^2]$ is purely absolutely continuous.  The
"horizon" cycle of length $\ell$ produces no bound states; only
second-sheet quasinormal poles (Theorem 4.2) exist.  This is a sharp
difference from the compact quotient, where every eigenvalue is discrete.

**(O3) No p-adic-valued positive mass.**  $\mathbb Q_p$ admits no ordering
(it contains $\mathbb Q$ densely and $p^n\to0$ while $p^n\to\infty$ in any
order extending the usual order on $\mathbb Q$; equivalently $-1$ is a sum
of squares in $\mathbb Q_p$).  Hence "mass²≥0" cannot be interpreted as a
$\mathbb Q_p$-valued inequality.  The Laplacian spectrum is a real spectrum
of the tree operator; the genuinely $p$-adic invariant attached to a
quotient is the arithmetic polynomial $D_X(u)\in\mathbb Z[u]$ and its
Newton polygon (Theorem 5.1), whose slopes are constrained to $[0,1]$ and
paired $\alpha\leftrightarrow1-\alpha$.

**(O4) No archimedean Weyl/heat-trace divergence or zeta pole.**  For a
finite quotient $X$, $\Theta_X(t)\to V$ as $t\to0^+$ and $\zeta_X(s)$ is
entire; the density limit $\zeta_{T_p}(s)$ is also entire (support
$[(\sqrt p-1)^2,(\sqrt p+1)^2]$ is compact and stays away from $0$).
There is no $t^{-1/2}$ Weyl term and no pole at $s=1/2$.  The analogue of a
Weyl law is the weak convergence of empirical spectral measures to the
Kesten–McKay density, which has square-root vanishing at the band edges
$\lambda=\pm2\sqrt p$.

**(O5) No direct analogue of the prime-restricted archimedean tower.**  The
prime-restricted archimedean zeta $2L^{2s}P(2s)$ has a natural boundary
$\Re s=0$ coming from the sum over rational primes.  The tree zeta is an
Ihara product over closed geodesics (conjugacy classes in the free group
$\Gamma$); it is a rational function of $u$ and has no natural boundary.
Because $B$ has row sums $p$, its Euler product converges in $|u|<1/p$ for
every quotient; the dependence on the graph is in the *nontrivial* poles:
after removing the trivial factors $(1\mp u)(1\mp pu)$, all remaining poles
have $|u|\ge p^{-1/2}$ exactly for Ramanujan quotients.  The p-adic
arithmetic complexity appears instead in the Newton polygon of $D_X$ in the
variable $u$, not in a horizontal complex variable $s$.

**(O6) No unique massless mode in the loxodromic quotient.**  On a compact
quotient the constant vector is the unique $\mu=0$ mode.  On $X_\gamma$ the
operator has infinite volume and purely continuous spectrum; there is no
normalisable constant mode.

---

## 7. Numerical certification

All computations are reproducible by
```bash
python3 kk_tree.py > kk_tree_output.txt
```
in this directory (requires `nauty-geng`, `numpy`, `sympy`, `networkx`,
`mpmath`; runtime about 3 minutes on the VM, dominated by the 108,000
interval evaluations for the rigorous zeta enclosures).

**Exact (integer symbolic) checks.**
- Ihara–Bass identity
  $\det(I-uB)=(1-u^2)^{E-V}D_X(u)$, reciprocity
  $D_X(u)=(pu^2)^VD_X(1/(pu))$, trace formula through $n=10$, and
  $D'(1)=(p-1)V\tau(X)$ were verified symbolically for 10 named graphs
  ($K_4,K_{3,3}$, Petersen, Heawood, non-Ramanujan $p=2$ $V=12$ #79,
  $K_5,K_{4,4}$, non-Ramanujan $p=3$ $V=12$ #1513, $K_7,K_{6,6}$) and for
  **all 200 graphs** in the enumerated families
  $p=2,V=4,6,8,10,12$; $p=3,V=6,8,10$; $p=5,V=8,10$: zero failures.
- Exact closed-walk moments: for every enumerated graph and every
  $k\ge1$ with $2k<\operatorname{girth}(X)$, the exact integer identity
  $\operatorname{tr}(A^{2k})/V=m_{2k}$ holds (e.g. 87 checks for the 85
  cubic graphs on 12 vertices, 59 checks for 4-regular on 10 vertices, etc.;
  all passed).
- Exact rational spectral zeta values $\zeta_{T_p}(n)$ for $n=1,\dots,6$,
  $p=2,3,5,7$, agree with 40-digit mpmath quadrature to $<10^{-25}$.
- Exact Ramanujan/non-Ramanujan certificates use `sympy.Poly.count_roots`
  on integer characteristic polynomials with rational comparison points;
  no floating-point comparison is used for these decisions.  All 156
  enumerated (graph,$r$) pairs satisfy $R_p(r)\le\lambda_2$ (violations 0).

**Rigorous interval enclosures.**  For $\zeta_{T_p}(s)$ at
$s=\frac12,\frac23,\frac32$, an interval Riemann sum over
$\theta\in[0,\pi]$ in the variable $\lambda=2\sqrt p\cos\theta$ (smooth
integrand after including the Jacobian) with $N=12000$ cells gives:

| $p$ | $s$ | rigorous interval | width |
|---|---:|---|---:|
| 2 | 1/2 | $[0.72590735,\,0.72682722]$ | $9.2\cdot10^{-4}$ |
| 2 | 2/3 | $[0.68597960,\,0.68698299]$ | $1.0\cdot10^{-3}$ |
| 2 | 3/2 | $[0.77956796,\,0.78173362]$ | $2.2\cdot10^{-3}$ |
| 3 | 1/2 | $[0.57514799,\,0.57566507]$ | $5.2\cdot10^{-4}$ |
| 3 | 2/3 | $[0.49139571,\,0.49188679]$ | $4.9\cdot10^{-4}$ |
| 3 | 3/2 | $[0.27875807,\,0.27922027]$ | $4.6\cdot10^{-4}$ |
| 5 | 1/2 | $[0.44204536,\,0.44234286]$ | $3.0\cdot10^{-4}$ |
| 5 | 2/3 | $[0.34145274,\,0.34170188]$ | $2.5\cdot10^{-4}$ |
| 5 | 3/2 | $[0.10487641,\,0.10498969]$ | $1.1\cdot10^{-4}$ |

The interval arithmetic is `mpmath.iv`; all interval operations are
outward-rounded at 30 digits.  For the theta series, the tail bound in
Theorem 2.5(2) gives, for example,
$\Theta_{T_2}(1)=0.1623222038907982173\pm2.5\cdot10^{-183}$,
$\Theta_{T_3}(0.5)=0.21358066441543194729\pm3.8\cdot10^{-213}$,
$\Theta_{T_5}(2)=0.0019203786615731073296\pm3.1\cdot10^{-116}$.

**Convergence illustrations.**
- Average over all cubic graphs at fixed $V$: at $t=1$, the average of
  $\Theta_X(t)$ decreases to the tree limit $0.162322\dots$:
  $0.263737$ ($V=4$), $0.204168$ ($V=6$), $0.190728$ ($V=8$),
  $0.185665$ ($V=10$), $0.182319$ ($V=12$).  For random cubic graphs
  ($V=20,40,80,160$, 15 samples, seed 2026) it gives
  $0.17181,0.16829,0.16495,0.16354$, approaching the limit; the second
  moment is exactly $3$ and $\operatorname{tr}(A^4)/V$ approaches $15$
  (values $15.93,15.52,15.21,15.09$).  The slow approach is expected
  because these random graphs still have short cycles.
- Quasinormal poles (Theorem 4.2): for $p=2,\ell=4$ they are
  $z=3,\ \pm i,\ -3$; for $p=3,\ell=3$: $z=4,\ -2\pm\sqrt3\,i$;
  for $p=5,\ell=4$: $z=6,\ \pm4i,\ -6$ (in exact arithmetic), all on the
  respective ellipses.

---

## 8. Honest proved / computed / open ledger

**Fully proved in this report.**
- Theorem 2.1 (Ihara–Bass, reciprocity, trace formula, matrix-tree identity).
- Theorem 2.4 (Kesten–McKay measure, Stieltjes transform, moments).
- Theorem 2.5 (finite heat trace/spectral zeta entire; Kesten–McKay limit
  under girth $\to\infty$; explicit theta tail bound; exact rational
  integer zeta values).
- Theorem 3.1 (quantitative girth-form Alon–Boppana) and Corollary 3.2
  (no uniform gap above $(\sqrt p-1)^2$, Ramanujan optimality).
- Theorem 4.1 and 4.2 (loxodromic resolvent, purely ac band spectrum, no
  discrete tower, exact quasinormal poles).
- Theorem 5.1 (Newton polygon of the Ihara polynomial; slopes in $[0,1]$,
  symmetry and transformation from the adjacency characteristic polynomial).

**Computed/certified.**
- 200 graphs symbolic Ihara–Bass/reciprocity/trace/$D'(1)$ checks.
- Moment checks for all pairs $2k<\operatorname{girth}$ in enumerated
  families.
- Exact root-count certificates for non-Ramanujan and Ramanujan examples.
- Interval Riemann enclosures of $\zeta_{T_p}(s)$ at fractional $s$;
  explicit theta tail bounds.
- 40-digit checks of the loxodromic periodisation, resolvent recursion,
  spectral density normalization and finite truncations.

**Cited standard facts not reproved.**
- Structure of the Bruhat–Tits tree and its automorphism/boundary
  (Serre, *Trees*).
- General Alon–Boppana–Nilli theorem for arbitrary sequences
  $V(X_n)\to\infty$ without a girth hypothesis (Nilli 1991); our
  self-contained proof is the girth form.
- Existence of infinite Ramanujan families (Lubotzky–Phillips–Sarnak);
  our explicit Ramanujan examples are small complete/bipartite/Petersen/
  Heawood graphs, verified exactly.
- Kirchhoff's matrix-tree theorem.

**Open / not addressed.**
- Which finite $(p+1)$-regular graphs arise as quotients by lattices in
  $\mathrm{PGL}_2(\mathbb Q_p)$ (arithmetic subclass) rather than by the
  full deck group in $\mathrm{Aut}(T_p)$; not needed for the spectral
  identities but relevant for arithmetic refinement.
- A p-adic interpolation of the rational values $\zeta_{T_p}(n)$ (a
  tree analogue of Kubota–Leopoldt) has not been constructed; the present
  Newton polygon theorem concerns the Ihara variable $u$, not a
  $p$-adic $L$-function in $s$.  This is left to the p-adic interpolation
  direction of the swarm.
- A fully developed p-adic AdS/CFT boundary correlator theory for these
  quotients (beyond the boundary fixed-point geometry and the resolvent
  formulas above) is not attempted here; the bulk-to-boundary Poisson
  kernel could be treated along the lines of the p-adic AdS/CFT literature.
- Higher-rank Bruhat–Tits buildings are not treated.
- The convergence of empirical spectra to Kesten–McKay requires
  girth $\to\infty$ (or Benjamini–Schramm convergence to $T_p$); for
  arbitrary $V\to\infty$ with bounded girth it can fail (many short cycles
  change moments), so no claim is made there.

---

## 9. References (standard background)

- J.-P. Serre, *Trees*, Springer, 1980 (Bruhat–Tits tree, boundary,
  lattices).
- Y. Ihara, On discrete subgroups of the two by two projective linear
  group over p-adic fields, *J. Math. Soc. Japan* 18 (1966).
- H. Bass, The Ihara–Selberg zeta function of a tree lattice,
  *Internat. J. Math.* 3 (1992).
- H. Kesten, Symmetric random walks on groups, *Trans. Amer. Math. Soc.*
  92 (1959); B. D. McKay, The expected eigenvalue distribution of a large
  regular graph, *Linear Algebra Appl.* 40 (1981).
- N. Alon, Eigenvalues and expanders, *Combinatorica* 6 (1986);
  A. Nilli, On the second eigenvalue of a graph, *Discrete Math.* 91
  (1991).
- A. Lubotzky, R. Phillips, P. Sarnak, Ramanujan graphs, *Combinatorica*
  8 (1988).
- S. S. Gubser, M. Heydeman, C. Jepsen, S. Parikh, I. Saberi, B. Stoica,
  A. Trundy, p-adic AdS/CFT, *Comm. Math. Phys.* 352 (2017) (context for
  the loxodromic/BTZ interpretation).
