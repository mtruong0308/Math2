# p-adic tachyon condensation and KK minisuperspace on p-adic circles

**Member:** `m1` (swarm `smxveokvc`, direction `d6`).
**Scope:** This report develops an explicit, self-contained model of a p-adic
Kaluza--Klein (KK) circle with a p-adic string tachyon, proves exact theorems on
its spectrum, Green kernel, nonlinear solvability, level-1 condensates,
resonances and obstructions, and certifies the identities with exact $p$-adic
arithmetic.  Everything is reproducible from the scripts in this directory;
the saved outputs are `out_*.txt`.

**Honest boundaries.**  Search access in this VM returned HTTP 402, so no fresh
literature check was performed.  Standard background (Volovich p-adic string
action, Vladimirov operator, Ramanujan sums, $p$-adic exponential) is used as
textbook material and, where needed, re-derived here.  The model below is a
p-adic *analogue*: its kinetic operator is the Vladimirov operator on the
internal circle, not the literal real-target operator $p^{-\Box/2}$ (see
\S7).  Claims are labelled proved / computed / open in \S9.

---

## 1. The p-adic KK circle and its Vladimirov operator

Fix a prime $p$ and let $\alpha\in\mathbb Z_{\ge1}$.  For $R\in\mathbb Q_p^\times$
put
$$K_R:=R\mathbb Z_p\subset\mathbb Q_p,\qquad \mu_R(K_R)=1,$$
with $\mu_R$ the normalised Haar measure (the image of the standard Haar
measure on $\mathbb Z_p$).  The dual group is
$$\widehat{K_R}\cong \mathbb Q_p/\mathbb Z_p,$$
via $\xi\in\mathbb Q_p/\mathbb Z_p$ and the character
$e_\xi(x)=\exp(2\pi i\{\xi x\}_p)$, where $\{\cdot\}_p$ is the natural map
$\mathbb Q_p\to\mathbb Q_p/\mathbb Z_p\subset\mathbb R/\mathbb Z$.
On $K_R$ the **Vladimirov KK/Laplace operator** is the Fourier multiplier
$$\Lambda_{\alpha,R}\,e_\xi=|\xi|_p^\alpha e_\xi,\qquad
|\xi|_p=p^{-v_p(\xi)}.$$
Equivalently, after the isometry $K_R\simeq\mathbb Z_p$ ($x=Ru$),
$$\Lambda_{\alpha,R}=|R|_p^{-\alpha}\Lambda_\alpha,\qquad
\Lambda_\alpha:=\Lambda_{\alpha,1}.$$

For $K_n:=\mathbb Z/p^n\mathbb Z$ (the finite circle of level $n$), characters
are $e_k(x)=e^{2\pi i kx/p^n}$, $k\in\mathbb Z/p^n\mathbb Z$, and
$$\Lambda_\alpha^{(n)}e_k=\Bigl|\frac{k}{p^n}\Bigr|_p^\alpha e_k
=\begin{cases}0,&k=0,\\ p^{\alpha(n-v_p(k))},&k\ne0.\end{cases}$$
Thus the nonzero eigenvalues of $\Lambda_\alpha^{(n)}$ are $p^{\alpha m}$,
$1\le m\le n$, each with multiplicity $\varphi(p^m)=p^{m-1}(p-1)$.  Passing
$n\to\infty$ gives the spectrum on $\mathbb Z_p$: $0$ with multiplicity $1$,
and $p^{\alpha m}$ with multiplicity $\varphi(p^m)$ for $m\ge1$.  In
particular
$$\|\Lambda_\alpha\|=p^{-\alpha}. \tag{1.1}$$

**Explicit kernel.**  Let
$$c_{p^k}(x):=\sum_{\substack{\xi\in\mathbb Q_p/\mathbb Z_p\\|\xi|_p=p^k}}e_\xi(x)
=\sum_{\substack{a\bmod p^k\\p\nmid a}}e^{2\pi i ax/p^k}\quad(x\in\mathbb Z_p)$$
be the Ramanujan sum.  Its elementary evaluation is
$$c_{p^k}(x)=\begin{cases}
p^{k-1}(p-1),&p^k\mid x,\\
-p^{k-1},&v_p(x)=k-1,\\
0,&v_p(x)\le k-2.
\end{cases} \tag{1.2}$$
Then $\Lambda_\alpha$ is convolution with the continuous kernel
$$K_\alpha(x)=\sum_{k\ge1}p^{\alpha k}c_{p^k}(x),\qquad
(\Lambda_\alpha f)(x)=\int_{\mathbb Z_p}K_\alpha(x-y)f(y)\,d\mu(y),
\tag{1.3}$$
the series converging uniformly since $p^{\alpha k}\to0$ in $\mathbb Q_p$ and
$|c_{p^k}(x)|_p\le p^{-(k-1)}$.

**KK reading.**  A field $\phi$ on $K_R$ has a mode expansion
$\phi(x)=\sum_{\xi}\widehat\phi(\xi)e_\xi(x)$; the KK tower of mass-squared
values is
$$M_k(R)^2=|R|_p^{-\alpha}p^{\alpha k},\qquad k\ge1,\qquad
\operatorname{mult}=\varphi(p^k), \tag{1.4}$$
together with the massless zero mode $k=0$ (the constant mode).  Because
$|R|_p=p^{-v_p(R)}$, the tower depends only on $v_p(R)\in\mathbb Z$: the unit
part of $R$ is an isometry of $\mathbb Z_p$.  This is a genuinely p-adic
feature: the "radius moduli space" is discrete, $\mathbb Q_p^\times/\mathbb Z_p^\times\cong\mathbb Z$
(see \S7).

**p-adic tachyon action on the circle (minisuperspace).**  We take the
p-adic KK minisuperspace action
$$S_R[\phi]=\int_{K_R}\left[\frac12\phi(\Lambda_{\alpha,R}+m^2)\phi
-\frac{g}{p+1}\phi^{p+1}\right]d\mu_R, \tag{1.5}$$
with $m^2\in\mathbb Q_p^\times$, $g\in\mathbb Q_p^\times$, and field
$\phi:K_R\to\mathbb Q_p$.  The Euler--Lagrange equation is
$$(\Lambda_{\alpha,R}+m^2)\phi=g\phi^p. \tag{1.6}$$
This is the p-adic analogue of the KK zero-mode sector of the Volovich p-adic
string tachyon equation; see \S7 for what is analogy and what fails.  We mostly
state results for $R=1$ and indicate the radius dependence at the end.

---

## 2. Theorem 1: exact spectrum, Green kernel, finite-level convergence

**Theorem 1.**  Let $p$ be prime, $\alpha\in\mathbb Z_{\ge1}$, and
$m^2\in\mathbb Q_p^\times$.

1. $\Lambda_\alpha$ is a compact bounded operator on the p-adic Banach space
   $C(\mathbb Z_p;\mathbb Q_p)$ with the sup norm; its eigenvalues and
   multiplicities are those in \S1, and \eqref{1.1} holds.
2. $L:=\Lambda_\alpha+m^2$ is invertible iff
   $$m^2\ne -p^{\alpha k}\qquad\text{for all }k\ge1. \tag{2.1}$$
3. When invertible, $L^{-1}$ is convolution with the continuous Green kernel
   $$G_m(x)=\frac1{m^2}+\sum_{k=1}^{\infty}
   \frac{c_{p^k}(x)}{p^{\alpha k}+m^2}, \tag{2.2}$$
   i.e. $(L^{-1}f)(x)=\int_{\mathbb Z_p}G_m(x-y)f(y)\,d\mu(y)$.  For $x\ne0$
   with $r=v_p(x)$, the sum is finite:
   $$G_m(x)=\frac1{m^2}+(p-1)\sum_{k=1}^{r}\frac{p^{k-1}}{p^{\alpha k}+m^2}
   -\frac{p^r}{p^{\alpha(r+1)}+m^2}. \tag{2.3}$$
   At $x=0$,
   $$G_m(0)=\frac1{m^2}+(p-1)\sum_{k=1}^{\infty}\frac{p^{k-1}}{p^{\alpha k}+m^2}.
   \tag{2.4}$$
4. The operator norm is bounded by
   $$\|L^{-1}\|\le M:= \max\Bigl(|m^2|_p^{-1},\ \max_{k\ge1}|p^{\alpha k}+m^2|_p^{-1}\Bigr),
   \tag{2.5}$$
   with equality over $C(\mathbb Z_p;\mathbb C_p)$.
5. **Finite-level convergence.**  On $K_n=\mathbb Z/p^n\mathbb Z$ the inverse
   matrix of $L_n=\Lambda_\alpha^{(n)}+m^2$ has entries
   $$\bigl(L_n^{-1}\bigr)_{xy}=\frac1{p^n}\left(\frac1{m^2}
   +\sum_{k=1}^{n}\frac{c_{p^k}(x-y)}{p^{\alpha k}+m^2}\right). \tag{2.6}$$
   For $x\ne y$ with $v_p(x-y)=r$, this equals $p^{-n}G_m(x-y)$ exactly as
   soon as $n\ge r+2$ (all further Ramanujan sums vanish).  For $x=y$ it
   converges to $G_m(0)$ with the explicit tail bound
   $$\left|G_m(0)-\frac1{m^2}-(p-1)\sum_{k=1}^{K}\frac{p^{k-1}}{p^{\alpha k}+m^2}\right|_p
   \le \frac{p^{t-K}}{1-p^{-1}},
   \qquad t=v_p(m^2), \tag{2.7}$$
   once $\alpha(K+1)>t$ (the displayed bound is the geometric tail bound; the
   scripts also check the first few non-geometric terms when $t$ is negative).

**Proof.**  On the dense union $V_\infty=\bigcup_n V_n$ of locally constant
functions, Fourier expansion on $K_n$ diagonalises $\Lambda_\alpha$ with the
listed eigenvalues.  On $V_n^\perp$ (frequencies $|\xi|_p\ge p^{n+1}$) one has
$\|\Lambda_\alpha\|_{V_n^\perp}\le p^{-\alpha(n+1)}$, so $\Lambda_\alpha$ is
compact and \eqref{1.1} follows.  The kernel \eqref{1.3} has Fourier transform
$\widehat{K_\alpha}(\xi)=|\xi|_p^\alpha$ for $\xi\ne0$ and $0$ at $\xi=0$;
this proves the eigenvalue statement by convolution.  Formula \eqref{2.2} is
the Fourier series of the inverse multiplier $1/(|\xi|_p^\alpha+m^2)$, and
\eqref{2.3}--\eqref{2.4} follow from \eqref{1.2}.  For uniform convergence at
$x=0$, use $|c_{p^k}(0)|_p=p^{-(k-1)}$ and $|p^{\alpha k}+m^2|_p=|m^2|_p$ for
$k$ large; the $x\ne0$ case is a finite sum.  Finally \eqref{2.6} is the
finite Fourier formula; the off-diagonal stabilisation and the tail bound
follow from \eqref{1.2}. $\square$

**Certified checks.**  `check_green.py` verifies \eqref{2.6} by exact rational
matrix inversion on $K_2$ ($p=3$), $K_3$ ($p=2$) and $K_2$ ($p=5$), checks
off-diagonal stabilisation, and evaluates \eqref{2.4} modulo $p^{10}$ with the
tail bound \eqref{2.7}.  Selected values (see `out_green.txt`):

| $p,\alpha,m^2$ | $G_m(0)\bmod p^{10}$ | tail bound |
|---|---|---|
| $3,1,1$ | $33843$ | $\le \tfrac12 3^{-24}$ |
| $2,1,\tfrac12$ | $1016$ | $\le 2^{-25}$ |
| $5,1,2$ | $1700320$ | $\le \tfrac14 5^{-24}$ |

Also $K_\alpha(1)=-p^\alpha$ and $\Lambda_\alpha(1)=0$ are checked exactly.

---

## 3. Theorem 2: nonlinear tachyon condensation with source

Let $L=\Lambda_\alpha+m^2$ satisfy \eqref{2.1}, and write $M$ for the bound
\eqref{2.5}.

**Theorem 2 (p-adic Banach fixed point).**  Let $f\in C(\mathbb Z_p;\mathbb Q_p)$
and $g\in\mathbb Q_p$.  Put $R=\|f\|_\infty$.  If
$$|g|_p\,M^p\,R^{p-1}<1 \qquad(\text{empty condition if }f=0), \tag{3.1}$$
then the equation
$$(\Lambda_\alpha+m^2)\phi=g\phi^p+f \tag{3.2}$$
has a unique solution in the closed ball
$B_{MR}:=\{\phi:\|\phi\|_\infty\le MR\}$.  It is obtained by the convergent
Picard iteration
$$\phi_0=0,\qquad \phi_{j+1}=L^{-1}\bigl(g\phi_j^p+f\bigr), \tag{3.3}$$
whose error satisfies
$$\|\phi_{j+1}-\phi_j\|_\infty\le |g|_p M (MR)^{p-1}\|\phi_j-\phi_{j-1}\|_\infty. \tag{3.4}$$
Moreover, with the same hypothesis, the solution is given by a convergent
power series in $g$,
$$\phi=\sum_{n\ge0}g^n\phi_n,\qquad \phi_0=L^{-1}f,\qquad
\phi_{n+1}=L^{-1}\!\!\sum_{j_1+\cdots+j_p=n}\!\!\phi_{j_1}\cdots\phi_{j_p},
\tag{3.5}$$
with $\|\phi_n\|_\infty\le MR\,\rho^n$, $\rho:=M^pR^{p-1}$; hence it is
p-adic analytic in $g$ for $|g|_p\rho<1$.  It depends Lipschitz-continuously on
$f$.

**Finite-level compatibility.**  If $f$ factors through $K_N=\mathbb Z/p^N\mathbb Z$
($N\le n$) and \eqref{3.1} holds, then the unique solution $\phi$ factors
through $K_N$; moreover it is the pullback of the unique solution on the
finite circle $K_N$ (or $K_n$).  Indeed $\Lambda_\alpha$ and multiplication by
polynomials preserve the finite-dimensional space $V_N$ of functions factoring
through $K_N$, and uniqueness in $B_{MR}$ identifies the finite and profinite
solutions.

**Proof.**  On $B_{MR}$, $T(\phi):=L^{-1}f+gL^{-1}(\phi^p)$ satisfies
$$\|T(\phi)\|_\infty\le MR+|g|_pM(MR)^p\le MR$$
by \eqref{3.1} in the ultrametric inequality, and
$$\|T(\phi)-T(\psi)\|_\infty
\le |g|_pM\|\phi^p-\psi^p\|_\infty
\le |g|_pM(MR)^{p-1}\|\phi-\psi\|_\infty,$$
because $\phi^p-\psi^p=(\phi-\psi)\sum_{j=0}^{p-1}\phi^{p-1-j}\psi^j$ and
the ultrametric bound gives no combinatorial factor.  The contraction
principle in the complete nonarchimedean space $C(\mathbb Z_p;\mathbb Q_p)$
yields existence, uniqueness and \eqref{3.3}--\eqref{3.4}.  For \eqref{3.5},
the recursion has the ultrametric bound
$\|\phi_{n+1}\|_\infty\le M\max_{j_1+\cdots+j_p=n}
\prod_i\|\phi_{j_i}\|_\infty$; induction with
$\|\phi_n\|_\infty\le MR\,\rho^n$ requires
$M(MR)^{p-1}=\rho$.  Convergence follows from $|g|_p\rho<1$. $\square$

**Corollary 2.1 (small-coupling gap).**  With $f=0$, if
$|g|_pM^pR^{p-1}<1$ then the only solution of
$(\Lambda_\alpha+m^2)\phi=g\phi^p$ with $\|\phi\|_\infty\le MR$ is
$\phi=0$.  Indeed $T(0)=0$ and $T$ is a contraction on $B_{MR}$.  Thus a
nonzero tachyon condensate of bounded norm can exist only when
$|g|_p\ge (M^pR^{p-1})^{-1}$.

**Certified checks.**  `check_nonlinear.py` solves \eqref{3.2} by \eqref{3.3}
modulo $p^{40}$ with exact rational arithmetic and verifies the residual is
exactly $0\bmod p^{40}$ (see `out_nonlinear.txt`):

| $p,\alpha,m^2,g,f$ | $M$ | solution mod $3^{10}$ or $2^{10}$ | residual |
|---|---|---|---|
| $3,1,1,3,(1,0,0)$ | $1$ | $(2957,15871,15871)$ | $0\bmod 3^{40}$ |
| $2,1,1,2,(1,0)$ | $1$ | $(76,887)$ | $0\bmod 2^{40}$ |
| $3,1,3,81,(-78,-78,-78)$ | $3$ | $(1,1,1)$ | $0\bmod 3^{40}$ |

For the first line, the valuations of successive differences are
$0,1,3,5,7,9,11,13,\dots$ (quadratic gain from the $p$-derivative); the
bound \eqref{3.4} predicts gain at least $1$.  The lift of the first source
to $K_2=\mathbb Z/9$ was also solved: the solution is constant on each class
mod $3$ and agrees with the level-1 solution repeated, with residual
$0\bmod 3^{40}$.

---

## 4. Theorem 3: constant condensates, KK mass, Hessian and resonance

Consider constant profiles $\phi\equiv c\in\mathbb Q_p$ in \eqref{1.6} with
$R=1$.

**Theorem 3.**  Let $m^2,g\in\mathbb Q_p^\times$.

1. **Constant solutions.**  $c=0$ always solves \eqref{1.6}.  Nonzero constant
   solutions are the solutions of
   $$c^{p-1}=m^2/g. \tag{4.1}$$
   For $p=2$ there is exactly one nonzero solution, $c=m^2/g$.  For odd $p$,
   writing $m^2/g=p^v u$ with $u\in\mathbb Z_p^\times$, \eqref{4.1} is
   solvable in $\mathbb Q_p^\times$ iff
   $$(p-1)\mid v\qquad\text{and}\qquad u\equiv1\pmod p, \tag{4.2}$$
   in which case there are exactly $p-1$ nonzero solutions (the
   Teichmüller multiples).
2. **Reduced potential.**  With
   $V(c)=\frac12m^2c^2-\frac{g}{p+1}c^{p+1}$ and \eqref{4.1},
   $$V(c)=\frac{g(p-1)}{2(p+1)}c^{p+1}\ne0. \tag{4.3}$$
   On-shell, every solution of \eqref{1.6} has
   $S[\phi]=\frac{g(p-1)}{2(p+1)}\int\phi^{p+1}$.
3. **Hessian.**  The second variation at a nonzero constant solution $c$ is
   $$H_c=\Lambda_\alpha-(p-1)m^2, \tag{4.4}$$
   with eigenvalues $-(p-1)m^2$ (on constants) and
   $p^{\alpha k}-(p-1)m^2$ (on the shell $|\xi|_p=p^k$, multiplicity
   $\varphi(p^k)$).  Hence $H_c$ is invertible iff
   $$(p-1)m^2\ne p^{\alpha k}\qquad\text{for all }k\ge1. \tag{4.5}$$
4. **Resonance/Fredholm obstruction.**  Suppose $(p-1)m^2=p^{\alpha k_0}$ for
   some $k_0\ge1$.  Then $\ker H_c$ has dimension $\varphi(p^{k_0})$ and
   consists of the $\mathbb Q_p$-valued functions constant on classes mod
   $p^{k_0}$ whose sum over each class mod $p^{k_0-1}$ is zero.  For
   $h\in C(\mathbb Z_p;\mathbb Q_p)$,
   $$H_c\psi=h\quad\text{is solvable}\iff h\text{ is constant on every
   residue class mod }p^{k_0-1} \tag{4.6}$$
   (i.e. $h$ factors through $K_{k_0-1}$).  In particular, for
   $h=\mathbf 1_{x\equiv0\bmod p^{k_0}}-\mathbf 1_{x\equiv p^{k_0-1}\bmod p^{k_0}}$
   the equation $H_c\psi=h$ has no solution, although $H_ch=0$.

**Proof.**  (1) is immediate; for odd $p$, $x^{p-1}=u$ reduces mod $p$ to
$x^{p-1}\equiv u\bmod p$, i.e. $u\equiv1\bmod p$, and Hensel applies with
derivative $(p-1)x^{p-2}\not\equiv0\bmod p$; the $p-1$ roots are the
Teichmüller multiples.  (2) substitute $m^2c^2=g c^{p+1}$.  (3) differentiate
\eqref{1.5}: the quadratic form is
$\int\psi(\Lambda_\alpha+m^2-gpc^{p-1})\psi$, and $gc^{p-1}=m^2$.  (4) The
kernel condition is the vanishing of the Fourier coefficients on the shell
$|\xi|_p=p^{k_0}$; on $K_{k_0}$ these are precisely the functions with zero
sum on every coset of $p^{k_0-1}\mathbb Z/p^{k_0}\mathbb Z$.  Since $H_c$ is
self-adjoint for the bilinear pairing $\int\phi\psi$, the range is the
orthogonal complement of the kernel, which is the space of functions constant
on each class mod $p^{k_0-1}$.  The last assertion is immediate. $\square$

`check_obstructions.py` verifies the resonance matrices exactly (see
`out_obstructions.txt`): for $(p,\alpha,k_0)=(3,1,1)$ with
$m^2=g=3/2,c=1$, $H_c=-J_3$ has rank $1$, kernel mean-zero, and
$h=(1,-1,0)$ gives rank$[H_c|h]=2$; for $(2,1,1)$ with $m^2=g=2$, $H_c=-J_2$,
rank $1$; for $(3,1,2)$ with $m^2=g=9/2$ on $K_2=\mathbb Z/9$, rank $H_c=3$,
kernel dimension $6$, and $h=\delta_0-\delta_3$ is in the kernel but not in
the range, while every vector factoring through mod $3$ is in the range.

---

## 5. Theorem 4: exact level-1 condensates

Level-1 functions are functions on $\mathbb Z_p$ constant on residue classes
mod $p$; equivalently vectors $c=(c_0,\dots,c_{p-1})\in\mathbb Q_p^p$.  On
this subspace
$$\Lambda_\alpha=p^\alpha(I-P),\qquad
(\Lambda_\alpha c)_i=p^\alpha c_i-p^{\alpha-1}s,\qquad s:=\sum_{j=0}^{p-1}c_j. \tag{5.1}$$
Hence the level-1 equation is the polynomial system
$$B c_i-C s=g c_i^p,\qquad B:=p^\alpha+m^2,\quad C:=p^{\alpha-1}. \tag{5.2}$$
Every level-1 solution lifts to an exact continuous solution on
$\mathbb Z_p$ (and on $K_R$ after rescaling $x=Ru$, using
$B_R=|R|_p^{-\alpha}p^\alpha+m^2$, $C_R=|R|_p^{-\alpha}p^{\alpha-1}$ in
\eqref{5.2}).  The lift holds because
functions factoring through $K_1$ have Fourier support in
$p^{-1}\mathbb Z_p/\mathbb Z_p$, where $\Lambda_\alpha$ acts by \eqref{5.1}.
This is checked exactly on $K_1,K_2,K_3$ in `check_lifting.py`.

### 5.1 Odd $p$: the Teichmüller all-distinct condensates

**Theorem 4a.**  Let $p$ be odd and suppose $(c_0,\dots,c_{p-1})$ is a
solution of \eqref{5.2} with all $p$ values distinct.  Then
$s=\sum c_i=0$, every $c_i$ satisfies $Bc_i=gc_i^p$, and consequently
$$B/g=a^{p-1}\quad\text{for some }a\in\mathbb Q_p^\times,\qquad
\{c_0,\dots,c_{p-1}\}=\{0\}\cup a\mu_{p-1}, \tag{5.3}$$
where $\mu_{p-1}\subset\mathbb Z_p^\times$ is the group of
$(p-1)$-th roots of unity.  Conversely, if $a^{p-1}=B/g$, then assigning the
$p$ values $\{0\}\cup a\mu_{p-1}$ bijectively to the $p$ residue classes
gives an exact solution of \eqref{1.6}.  For such a solution:
$$S[\phi]=\begin{cases}
\dfrac{B^2}{6g},&p=3,\\[2mm]
0,&p\ge5,
\end{cases} \qquad\qquad
\det H_\phi=(p-1)^{p-1}B^p. \tag{5.4}$$
In particular the Hessian is nondegenerate whenever $B\ne0$ (which is
automatic in the all-distinct branch), and for $p\ge5$ these are nonzero
critical points of zero action.

**Proof.**  For each fixed $i$, subtracting \eqref{5.2} for $j$ from that for
$i$ gives
$B(c_i-c_j)=g(c_i^p-c_j^p)$; hence all $c_0,\dots,c_{p-1}$ are roots of the
degree-$p$ polynomial $P_i(T)=g(T^p-c_i^p)-B(T-c_i)$.  As the $c_j$ are
distinct, $P_i(T)=g\prod_j(T-c_j)$.  Comparing the coefficient of $T^{p-1}$
gives $0=-g\sum_j c_j$, hence $s=0$; \eqref{5.2} then gives $Bc_i=gc_i^p$.
Thus the $p$ distinct $c_i$ are exactly the roots in $\mathbb Q_p$ of
$T(T^{p-1}-B/g)$; this requires $B/g$ to be a $(p-1)$-th power, and gives
\eqref{5.3}.  Conversely, for $c_i\in\{0\}\cup a\mu_{p-1}$ we have $s=0$,
and $Bc_i=gc_i^p$ by $a^{p-1}=B/g$ and $\zeta^{p-1}=1$, so \eqref{5.2}
holds.  The action formula follows from on-shell
$S=\frac{g(p-1)}{2(p+1)}\frac1p\sum c_i^{p+1}$; for
$c_i=a\zeta$ one has
$\sum_{\zeta\in\mu_{p-1}}\zeta^{p+1}=\sum_\zeta\zeta^2$, which is $0$ for
$p-1>2$ and $2$ for $p=3$.  For the Hessian write \eqref{5.2} as
$H=B I-CJ-pB D$, with $D=\operatorname{diag}(0,1,\dots,1)$ and $J$ the
all-ones matrix.  Put $A:=B I-pBD=\operatorname{diag}(B,-(p-1)B,\dots,-(p-1)B)$,
so $H=A-C\mathbf1\mathbf1^T$.  The matrix determinant lemma gives
$$\det H=\det A\bigl(1-C\mathbf1^TA^{-1}\mathbf1\bigr),\qquad
\mathbf1^TA^{-1}\mathbf1=\frac1B+\frac{p-1}{-(p-1)B}=0,$$
hence $\det H=\det A=(-1)^{p-1}(p-1)^{p-1}B^p=(p-1)^{p-1}B^p$. $\square$

**Examples and certified checks.**  `check_teich.py` (`out_teich.txt`) checks
\eqref{5.2} modulo $p^{12}$, the action and the determinant formula modulo
$p^{20}$ for $p=3,5,7$ with $\alpha=1,m^2=g=1$:

| $p$ | $B$ | $a^{p-1}=B$ | representative values mod $p^{12}$ | $S$ | $\det H=(p-1)^{p-1}B^p$ |
|---|---|---|---|---|---|
| $3$ | $4$ | $a^2=4$ | $\{0,-2,2\}$ | $8/3$ | $256$ |
| $5$ | $6$ | $a^4=6$ | $\{0,a,\zeta_4a,\zeta_4^2a,\zeta_4^3a\}$ | $0$ | $1\,990\,656$ |
| $7$ | $8$ | $a^6=8$ | $\{0\}\cup a\mu_6$ | $0$ | $97\,844\,723\,712$ |

For $p=3$, the simplest all-distinct solution is
$\phi=(0,2,-2)$ on $\mathbb Z/3\mathbb Z$, i.e.
$\phi(x)=2\mathbf1_{x\equiv1\bmod3}-2\mathbf1_{x\equiv2\bmod3}$ on
$\mathbb Z_3$; it has $S=8/3$ and $\det H=256$ ($v_3=0$).  Constant
solutions $c=\pm1$ have $\det H=-2$ ($v_3=0$) and $S=1/4$.

### 5.2 The prime $p=2$: complete level-1 classification

**Theorem 4b.**  Let $p=2$, $\alpha\ge1$, $m^2,g\in\mathbb Q_2^\times$.  Write
a level-1 function as $(x,y)$ (values at $0,1$).  Besides the constant
solutions $x=y=0$ and $x=y=m^2/g$, nonconstant level-1 solutions exist iff
$$\Delta:=\frac{m^4-2^{2\alpha}}{g^2}\in(\mathbb Q_2^\times)^2, \tag{5.5}$$
and then they are exactly the two functions
$$(x,y)=\left(\frac{s+\sqrt\Delta}{2},\frac{s-\sqrt\Delta}{2}\right),\qquad
s=\frac{m^2+2^\alpha}{g}, \tag{5.6}$$
with the sign of $\sqrt\Delta$ exchanged giving the same unordered pair.
(Recall $z\in\mathbb Q_2^\times$ is a square iff $v_2(z)$ is even and its
odd unit is $\equiv1\bmod8$.)

**Proof.**  The level-1 equations are
$$m^2x+2^{\alpha-1}(x-y)=gx^2,\qquad
m^2y+2^{\alpha-1}(y-x)=gy^2. \tag{5.7}$$
If $x\ne y$, subtracting gives $(m^2+2^\alpha)(x-y)=g(x^2-y^2)$, hence
$s=x+y=(m^2+2^\alpha)/g$.  Adding gives
$m^2s=g(x^2+y^2)=g(s^2-2xy)$, so $xy=(s^2-m^2s/g)/2$ and
$\Delta=(x-y)^2=s^2-4xy=(m^4-2^{2\alpha})/g^2$.  Conversely
\eqref{5.5}--\eqref{5.6} satisfy \eqref{5.7}. $\square$

**Example.**  With $\alpha=1$, $m^2=1/2$, $g=1$:
$\Delta=(1/4-4)=-15/4$, and $-15\equiv1\bmod8$ with $v_2(-15/4)=-2$ even,
so $\Delta$ is a square in $\mathbb Q_2$.  The two values are
$$x=\frac54+\frac14\sqrt{-15},\qquad
y=\frac54-\frac14\sqrt{-15}, \tag{5.8}$$
so $x+y=5/2$, $xy=5/2$; `check_level1.py` verifies
\eqref{5.7} exactly in $\mathbb Q(\sqrt{-15})$ and modulo $2^{14}$:
$\sqrt{-15}\equiv1241\pmod{2^{12}}$, $2x\equiv8815$,
$2y\equiv7574\pmod{2^{14}}$ (note $v_2(x)=-1$, $v_2(y)=0$).  The action is
$S=-25/96$, the Hessian determinant is $\det H=15/4$ ($v_2=-2$), and the
trace is $-2$.  This gives an exact nonconstant global solution on
$\mathbb Z_2$ (and on $K_R$ after rescaling).

**Nonexample.**  For $\alpha=1$, $m^2=g=1$, $\Delta=-3\equiv5\bmod8$ is not
a square in $\mathbb Q_2$, so there is no nonconstant level-1 solution; the
only level-1 solutions are the constants $0,1$.  This is a sharp
obstruction: the existence of a tachyon condensate can depend on a
$2$-adic square class of a rational invariant.

### 5.3 The prime $p=3$: complete level-1 classification

**Theorem 4c.**  Let $p=3$, $\alpha\ge1$, $m^2,g\in\mathbb Q_3^\times$, and
write a level-1 function as $(c_0,c_1,c_2)$.

1. **Constants:** $c_0=c_1=c_2=0$ and, if $m^2/g$ is a nonzero square in
   $\mathbb Q_3$, the two constants $c=\pm\sqrt{m^2/g}$.
2. **All distinct:** solutions exist iff $B/g=(3^\alpha+m^2)/g$ is a nonzero
   square in $\mathbb Q_3$; then they are the $6$ permutations of
   $(0,a,-a)$ with $a^2=B/g$ (these are the $p=3$ Teichmüller condensates of
   Theorem 4a).
3. **Exactly two equal:** solutions with $c_0=c_1=x\ne z=c_2$ (and
   permutations) exist iff there is $t\in\mathbb Q_3\setminus\{1\}$ such that
   $$C t^3-m^2t^2-m^2t+2C=0,\qquad C=3^{\alpha-1}, \tag{5.9}$$
   and $(C+m^2-Ct)/g\in(\mathbb Q_3^\times)^2$; then
   $$x^2=\frac{C+m^2-Ct}{g},\qquad z=tx. \tag{5.10}$$

**Proof.**  Use \eqref{5.2} with $p=3$, $B=3^\alpha+m^2$, $C=3^{\alpha-1}$.
All distinct is Theorem 4a.  If $c_0=c_1=x$ and $c_2=z\ne x$, then
subtracting the equations gives $B=g(x^2+xz+z^2)$ and the equation for $x$
gives $(C+m^2)x-Cz=gx^3$.  Note $x\ne0$ (otherwise $-Cz=0$, forcing $z=0$).
Put $t=z/x\ne1$; then $gx^2=C+m^2-Ct$ and
$B=(C+m^2-Ct)(1+t+t^2)$, which is exactly \eqref{5.9}.  Conversely these
relations imply \eqref{5.2}. $\square$

**Examples.**  (i) All distinct: $\alpha=1$, $m^2=g=1$, $B=4$, $a=2$,
$\phi=(0,2,-2)$, action $8/3$, $\det H=256$ (unit).
(ii) Two equal: take $\alpha=1$, $m^2=5/3$, $g=-3$, $C=1$.  Then $B=14/3$,
$t=2$ solves \eqref{5.9}, and
$E-Ct=C+m^2-Ct=1+5/3-2=2/3$, so
$(E-Ct)/g=(2/3)/(-3)=-2/9$, a square in $\mathbb Q_3$ (as $-2\equiv1\bmod3$).
Thus $x=\sqrt{-2}/3$ and $z=2x$ give the level-1 solution $(x,x,2x)$.
`check_level1.py` verifies the residual is exactly zero in
$\mathbb Q(\sqrt{-2})^3$; the action is $-2/9$ and
$\det H=-352/27$ ($v_3=-3$).

---

## 6. Radius dependence, KK tower and the minisuperspace truncation

Under $x=Ru$ ($u\in\mathbb Z_p$), a function $\phi$ on $K_R$ becomes
$\tilde\phi(u)=\phi(Ru)$ on $\mathbb Z_p$, and
$$\Lambda_{\alpha,R}\phi(Ru)=|R|_p^{-\alpha}(\Lambda_\alpha\tilde\phi)(u).
\tag{6.1}$$
Thus the equation on the circle of radius $R$ is
$$(\Lambda_\alpha+|R|_p^\alpha m^2)\tilde\phi
=g|R|_p^\alpha\tilde\phi^p, \tag{6.2}$$
or equivalently $(\Lambda_{\alpha,R}+m^2)\phi=g\phi^p$.  Consequences:

1. **KK mass formula.**  The nonzero KK masses on $K_R$ are
   $M_k(R)^2=|R|_p^{-\alpha}p^{\alpha k}=p^{\alpha(k+v_p(R))}$ with
   multiplicity $\varphi(p^k)$ ($k\ge1$), plus the massless zero mode.  The
   spectrum depends only on $v_p(R)\in\mathbb Z$; multiplication of $R$ by a
   unit in $\mathbb Z_p^\times$ is an isometry of the circle.  In particular
   there is **no continuous p-adic radius modulus**: the moduli space of
   p-adic circles (up to isometry) is $\mathbb Q_p^\times/\mathbb Z_p^\times\cong\mathbb Z$.
2. **Resonance lines.**  The Hessian at a nonzero constant solution on $K_R$
   is singular iff
   $$(p-1)m^2=|R|_p^{-\alpha}p^{\alpha k_0}=p^{\alpha(k_0+v_p(R))}
   \quad\text{for some }k_0\ge1. \tag{6.3}$$
   For fixed $m^2$, this selects a discrete set of radii $v_p(R)$ (and a
   unique resonance level $k_0$), with no accumulation in $\mathbb Q_p$.
3. **Minisuperspace truncation.**  In the KK expansion on $K_R$, the constant
   zero mode $c$ has reduced potential
   $V_0(c)=\frac12m^2c^2-\frac{g}{p+1}c^{p+1}$, independent of $R$; the
   nonzero KK modes only enter through the massive operator
   $\Lambda_{\alpha,R}$.  The classical "minisuperspace" equation for the
   homogeneous mode is therefore the algebraic equation
   $m^2c=gc^p$ (Theorem 3), while the inhomogeneous condensates of Section 5
   live in the first KK levels.  A full p-adic Wheeler--DeWitt equation would
   require a pseudo-differential operator in the radius variable $R\in\mathbb Q_p^\times$;
   that is **not** constructed here and is recorded as open in \S9.

**Certified check.**  `check_obstructions.py` (\S4) prints the level-1
eigenvalue $p^{\alpha(1+v_p(R))}$ for $R=\pm1,p^{\pm1},2,\dots$ and confirms
that independent radii with the same valuation have identical spectra.

---

## 7. Obstructions and what fails to have a p-adic counterpart

### 7.1 No p-adic analytic Gaussian tachyon profile

For $z\in\mathbb Q_p$, the series $\exp(z)=\sum_{n\ge0}z^n/n!$ converges iff
$v_p(z)>1/(p-1)$.  Indeed, by Legendre's formula
$v_p(n!)=(n-s_p(n))/(p-1)$, so
$$v_p\!\left(\frac{z^n}{n!}\right)
=n\left(v_p(z)-\frac1{p-1}\right)+\frac{s_p(n)}{p-1}. \tag{7.1}$$
If $v_p(z)>1/(p-1)$ this tends to $+\infty$; if $v_p(z)<1/(p-1)$ it tends
to $-\infty$ along $n=p^j$; if $v_p(z)=1/(p-1)$ (only possible for $p=2$,
where the value is $1$), the valuation is $s_2(n)\ge1$ but equals $1$ for
$n=2^j$, so the summands do not tend to $0$.  Consequently, for
$a\in\mathbb Q_p^\times$ and $x\in\mathbb Z_p^\times$,
$$\exp(-ax^2)\ \text{converges for all }x\in\mathbb Z_p
\iff v_p(a)>\frac1{p-1}
\iff\begin{cases}v_p(a)\ge1,&p\text{ odd},\\ v_2(a)\ge2,&p=2.\end{cases} \tag{7.2}$$
`check_obstructions.py` tabulates the term valuations for $p=2,3,5$ and
$v_p(a)=0,1,2,3$, confirming the divergence at $v_p(a)\le1/(p-1)$ and
convergence above the threshold.

For comparison, the real Volovich p-adic string equation
$p^{-\Box/2}\phi=\phi^p$ (with $\Box=\sum_i\partial_i^2$ on
$\mathbb R^d$) has the exact Gaussian solution
$$\phi_d(x)=p^{\,d/(2(p-1))}
\exp\!\left(-\frac{p-1}{2p\log p}|x|^2\right), \tag{7.3}$$
obtained from
$p^{-\Box/2}e^{-a|x|^2}=(1-2a\log p)^{-d/2}e^{-a|x|^2/(1-2a\log p)}$ with
$a=(p-1)/(2p\log p)$.  The coefficient (7.3) is archimedean (it contains
$\log p$).  There is no p-adic analytic Gaussian on the whole unit circle
unless its coefficient is highly divisible by $p$; so the real exact
Gaussian tachyon does **not** lift to a $\mathbb Q_p$-analytic profile on
$K_R$ for any $R$ with $v_p(R)$ fixed (the condition would be
$v_p(a)+v_p(R^2)>1/(p-1)$ after rescaling).  This is a sharp obstruction:
the Gaussian is not in the domain of the p-adic model on the whole circle.

### 7.2 The literal operator $p^{-\Box/2}$ degenerates over $\mathbb Q_p$

In the real p-adic string action, $p^{-\Box/2}
=\exp(-\frac12(\log p)\Box)$ uses $\log p\ne0$.  On a p-adic target,
$\Box$ would have eigenvalues in $\mathbb Q_p$ (or an extension), but the
p-adic logarithm satisfies $\log_p(p)=0$; the expression
$\exp(-\frac12\log_p(p)\,\lambda)$ is identically $1$ for every eigenvalue
$\lambda$, and there is no continuous $p$-adic function
$\lambda\mapsto p^\lambda$ extending integer powers (since
$\log_p p=0$).  Thus the literal Volovich kinetic operator has no nontrivial
$\mathbb Q_p$-valued analogue by this formula; we replace it by the
Vladimirov operator $\Lambda_{\alpha,R}$ with eigenvalues
$|\xi|_p^\alpha$.  This is an analogy choice, not a derivation from the
real p-adic string.

### 7.3 Absence of positivity/order and zero-action condensates

$\mathbb Q_p$ is not an ordered field, so "the tachyon potential is unbounded
below" or "the condensate has negative energy" has no literal meaning.  The
surviving algebraic notion of stability is **nondegeneracy of the Hessian**
(invertibility of $H_\phi$), which is what Theorem 3 and Theorem 4a compute.
In particular, for every odd $p\ge5$ the Teichmüller condensates of
Theorem 4a are nonzero critical points with
$$S[\phi]=0,\qquad \det H_\phi=(p-1)^{p-1}B^p\ne0. \tag{7.4}$$
Thus a nonzero p-adic tachyon condensate can have exactly the same action
($0$) as the trivial vacuum $c=0$, while being a nondegenerate critical
point.  This is a phenomenon with no archimedean analogue and illustrates
why "energy minimization" must be replaced by algebraic nondegeneracy.

### 7.4 Resonance obstruction

At $(p-1)m^2=p^{\alpha k_0}$ the linearised operator $H_c$ is not
invertible, and the Fredholm alternative (4.6) gives explicit sources $h$
for which $H_c\psi=h$ is unsolvable.  This is a sharp obstruction to
analytic continuation of a constant condensate across the resonance
hypersurface.  The nonlinear bifurcation problem at the resonance (solving
\eqref{1.6} near $c$ when $H_c$ has a $\varphi(p^{k_0})$-dimensional kernel)
is left open; only the linear obstruction is proved here.

---

## 8. Certified computation inventory

All arithmetic is exact (`fractions.Fraction`, integer residues modulo
$p^M$, Hensel lifting); no floating-point numbers enter the certificates.

| Script | What it certifies | Output |
|---|---|---|
| `padic_core.py` | $p$-adic valuations, residues, square/nth-root Hensel lifting, Teichmüller roots, Ramanujan sums utilities | library |
| `check_level1.py` | level-1 solutions $(0,2,-2)$ ($p=3$), $(x,y)$ ($p=2$), two-equal example; exact residuals in number fields, actions, Hessian determinants, non-existence checks | `out_level1.txt` |
| `check_green.py` | exact matrix inverse vs $G_m$ on $K_2,K_3$, off-diagonal stabilisation, $G_m(0)\bmod p^{10}$ with tail bounds, $K_\alpha$ and $\Lambda_\alpha(1)=0$ | `out_green.txt` |
| `check_nonlinear.py` | Picard iteration for \eqref{3.2} modulo $p^{40}$, residual $0$, contraction valuations, finite-level compatibility | `out_nonlinear.txt` |
| `check_obstructions.py` | exponential term valuations, resonance matrices and ranks, Fredholm obstruction, radius dependence | `out_obstructions.txt` |
| `check_lifting.py` | exact lift of level-1 solutions to $K_1,K_2,K_3$ for $p=2,3$ | `out_lifting.txt` |
| `check_teich.py` | Teichmüller condensates for $p=3,5,7$ mod $p^{12}$; action, Hessian determinant formula mod $p^{20}$ | `out_teich.txt` |
| `run_all.sh` | runs all six checks | terminal message |

**Error bounds.**  The only infinite sums evaluated numerically are the
Green-kernel value $G_m(0)$ and the $p$-adic exponential terms.  For
$G_m(0)$ the geometric tail bound \eqref{2.7} is used; selected bounds are
$\le\frac12 3^{-24}$ ($p=3$), $\le2^{-25}$ ($p=2$), $\le\frac14 5^{-24}$
($p=5$), so the residues modulo $p^{10}$ in the table of \S2 are certified.
For the nonlinear solutions, the residual is checked to be exactly $0$
modulo $p^{40}$ after 12--22 Picard iterations; the Picard iteration is
majorised by \eqref{3.4} and converges in the $p$-adic sup norm, so the
residue determines the exact solution in the stated ball.

**Reproduce.**  In this directory:
```bash
./run_all.sh
```
This regenerates all `out_*.txt` files; the run takes $<1$ second on the VM.

---

## 9. Proved/computed/open ledger

| Item | Status | Evidence |
|---|---|---|
| Spectrum/multiplicities of $\Lambda_{\alpha,R}$ on $K_R$ and $K_n$ | **Proved** | Thm 1, \eqref{1.1}, \eqref{1.4} |
| Invertibility criterion and explicit Green kernel $G_m$ | **Proved** | Thm 1, \eqref{2.1}--\eqref{2.7} |
| Finite-level inverse convergence and tail bounds | **Proved + certified** | Thm 1(5), `check_green.py` |
| Nonlinear contraction with source, uniqueness in $B_{MR}$, $g$-analyticity | **Proved** | Thm 2, \eqref{3.1}--\eqref{3.5} |
| Finite-level/profinite compatibility of the source solutions | **Proved + certified** | §3, `check_nonlinear.py` |
| Constant condensates, existence criterion, potential, Hessian | **Proved** | Thm 3(1)--(3) |
| Resonance kernel, dimension and Fredholm obstruction | **Proved + certified** | Thm 3(4), `check_obstructions.py` |
| Odd-$p$ Teichmüller all-distinct level-1 solutions, action and $\det H$ | **Proved + certified** | Thm 4a, `check_teich.py` |
| Complete $p=2$ and $p=3$ level-1 classification | **Proved + certified** | Thm 4b, 4c, `check_level1.py` |
| Exact lifting of level-1 solutions to $\mathbb Z_p$ | **Proved + certified** | §5, `check_lifting.py` |
| $p$-adic exponential/Gaussian obstruction | **Proved + certified** | §7.1, `check_obstructions.py` |
| Radius dependence only on $v_p(R)$; discrete radius moduli | **Proved** | §6 |
| Literal $p^{-\Box/2}$ has no nontrivial $\mathbb Q_p$ analogue | **Proved observation** | §7.2 |
| Classification of all continuous solutions of \eqref{1.6} on $\mathbb Z_p$ | **Open** | only level-1 and small-source solutions known here |
| Level $n\ge2$ nonlinear classification | **Open** | contraction gives local uniqueness, not global classification |
| Nonlinear bifurcation at resonance | **Open** | linear Fredholm obstruction proved |
| Full p-adic Wheeler--DeWitt equation in $R$ | **Open** | minisuperspace truncation only |
| Time-dependent p-adic tachyon rolling | **Open** | static circle model only |
| Literature priority/fresh web check | **Not done** | search returned HTTP 402 in this VM |
| Lean 4 formalisation | **Not done here** | out of scope of this direction (cf. `d5`) |

## 10. Analogy, new content, and failure ledger

**p-adic analogues.**  The circle $K_R=R\mathbb Z_p$, its dual
$\mathbb Q_p/\mathbb Z_p$, the Vladimirov operator $\Lambda_{\alpha,R}$ with
eigenvalues $|R|_p^{-\alpha}p^{\alpha k}$, and the action \eqref{1.5} are
p-adic analogues of the real KK circle, its momentum tower $k^2/R^2$, and the
Volovich p-adic string tachyon effective action in the internal zero-mode
(minisuperspace) sector.

**New/derived content in this report (no literature priority claimed).**
The explicit Ramanujan-sum Green kernel \eqref{2.2}--\eqref{2.7} with its
diagonal tail bound; the contraction theorem with explicit constant $M$ and
finite-level compatibility (Theorem 2); the complete level-1 classifications
for $p=2$ and $p=3$ (Theorems 4b,4c); the odd-$p$ Teichmüller family with
zero action for $p\ge5$ and Hessian determinant $(p-1)^{p-1}B^p$ (Theorem
4a); the Fredholm resonance obstruction (Theorem 3(4)); the exponential/Gaussian
obstruction (\S7.1); and the exact certified computations listed in \S8.

**What fails to have a p-adic counterpart.**  The literal real-target
operator $p^{-\Box/2}$ degenerates because $\log_p(p)=0$ (\S7.2); the real
Gaussian tachyon profile is not a $\mathbb Q_p$-analytic function on the
unit circle unless its coefficient has large valuation (\S7.1); there is no
ordered field structure, so positivity/energy minimisation is replaced by
Hessian nondegeneracy, and nonzero zero-action condensates occur for $p\ge5$
(\S7.3); the continuous radius modulus becomes the discrete valuation
$v_p(R)$ (\S6); and no full p-adic Wheeler--DeWitt operator in the radius is
constructed here (open, \S9).

**Summary.**  The p-adic KK circle with the Vladimirov operator has an
explicit spectral theory, an explicit Green kernel with certified
convergence, a rigorous nonlinear tachyon condensation theory with source,
completely classified level-1 condensates (including a zero-action family
for $p\ge5$), sharp resonance obstructions, and sharp no-go statements for
the archimedean Gaussian profile and the literal Volovich operator.  The
main open problems are the global classification of continuous solutions,
the nonlinear resonance bifurcation, and a full p-adic Wheeler--DeWitt
quantisation.
