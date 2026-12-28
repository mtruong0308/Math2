# p-adic Kaluza–Klein II: Bruhat–Tits tree quotients, p-adic BTZ and exact propagators

**Member m4 (direction d7), swarm `smxveokvc`.**  All files referenced below are in
`.ultramath/smxveokvc/m4/`.  Reproducible scripts are in `scripts/`, saved outputs in `outputs/`.

---

## 0. Summary

We work with the Bruhat–Tits tree $T_p$ of $\mathrm{PGL}_2(\mathbb Q_p)$, its geometric
boundary $\partial T_p\simeq\mathbb P^1(\mathbb Q_p)$, and the loxodromic quotient
$X_w=\langle\gamma_w\rangle\backslash T_p$, $\gamma_w=\mathrm{diag}(p^w,1)$ (the Tate curve /
p-adic BTZ geometry of Huang–Jepsen [HJ24], cf. Chen–Liu–Hung [CLH21]).  Main results:

1. **Exact propagators on $T_p$.**  The bulk-to-boundary kernel
   $K_s(B,x)=z_B^{\,s}/\max(z_B,|x-a_B|_p)^{2s}$ is an exact eigenfunction of the tree
   adjacency operator, $(A-\lambda_s)K_s=0$ with $\lambda_s=p^s+p^{1-s}$; its boundary
   limit gives the two-point function $c_\Delta |x-y|_p^{-2\Delta}$ with the exact
   coefficient $c_\Delta=u/(u^2-1)$, $u=p^{-\Delta}$ (Theorem 1.4–1.5).
2. **Exact spectrum of the p-adic BTZ quotient.**  For every prime $p$ and every $w\ge1$,
   $$\operatorname{spec}(A_{X_w})=[-2\sqrt p,\,2\sqrt p]$$
   is purely absolutely continuous with infinite multiplicity and **no eigenvalues**
   (Theorem 2.2).  Equivalently $\operatorname{spec}(L_{X_w})=[(\sqrt p-1)^2,(\sqrt p+1)^2]$
   with gap $(\sqrt p-1)^2$; the would-be zero mode (constant function) is a bounded
   resonance, not an $\ell^2$ eigenfunction.  **Corollary: there is no discrete KK tower on
   the Tate curve; the KK reduction is a direct integral over a continuum band with a gap.**
3. **Exact boundary two-point function on $X_w$.**  For $x_1,x_2\in\mathbb Q_p^\times$ not in
   the same $\gamma_w$-orbit, with $a=v_p(x_1)$, $b=v_p(x_2)$, $m=a-b$, $r\equiv m\pmod w\in\{0,\dots,w-1\}$, $u=p^{-\Delta}$ ($\Delta>1/2$),
   $$G_w(x_1,x_2)=\frac{u^{1-a-b}}{u^2-1}\times
   \begin{cases}
   \dfrac{u^r+u^{w-r}}{1-u^w},&r\ne0,\\[2ex]
   u^{-2\ell}+\dfrac{2u^w}{1-u^w},&r=0,\quad \ell=v_p(x_1/p^a-x_2/p^b),
   \end{cases}
   $$
   with divergence on coincident orbits (Theorem 2.4).  This is proved by
   method-of-images on the tree resolvent and agrees exactly with Huang–Jepsen [HJ24,
   eqs. (67)–(68)] after the normalisation $G_w=c_\Delta|x_1|_p^{-\Delta}|x_2|_p^{-\Delta}\cdot H^{\rm HJ}$.
4. **Sharp obstruction to naive images on $\mathbb P^1(\mathbb Q_p)$.**  The naive
   Poincaré series $\sum_{n\in\mathbb Z}|x-p^{wn}y|_p^{-2\Delta}$ diverges for all
   $x,y\in\mathbb Q_p^\times$ because its terms tend to $|x|_p^{-2\Delta}\ne0$
   (Proposition 2.5).  The compact quotient boundary and the scale-invariant distance are
   necessary.
5. **Exact local spectral measures and walk generating functions.**  With
   $\rho(z)=(1-\sqrt{1-4pz^2})/(2pz)$,
   $$G_{X_w,\ell}(z)=\sum_{n\ge0}W_n^{X_w(\ell)}z^n
   =F_0(z)\frac{1-\rho^w+2\rho^{w+2\ell}}{1-\rho^w},\qquad
   F_0(z)=\frac{1+p\rho^2}{1-\rho^2}=\frac{(p+1)\sqrt{1-4pz^2}-(p-1)}{2(1-(p+1)^2z^2)},$$
   with closed-walk formula $W_n^{X_w(\ell)}=W_n(0)+2\sum_{k\ge1}W_n(2\ell+wk)$ and
   explicit Stieltjes-inversion density (Theorem 2.3).  We also prove a **counterexample to
   naive volume-averaged density of states**: for the finite truncations $X_w^{(R)}$,
   $\frac1{|V|}\operatorname{Tr}(A^2)\to2$ whereas the tree Plancherel second moment is
   $W_2(0)=p+1$.
6. **Exact heat kernel / walk counts.**  $F_r(z)=F_0(z)\rho(z)^r$, exact integer counts
   $W_{2m}(0)=\frac{p+1}{m}\sum_{j=0}^{m-1}(m-j)\binom{2m}{j}p^j$, and rigorously bounded
   heat-kernel series (Section 2.7, `verify_tree.py`).

Everything is checked by exact rational arithmetic and 50-digit `mpmath` computations; the
proved/computed/open ledger is in Section 5.

---

## 1. Conventions and the KK dictionary

Let $p$ be a prime.  The **Bruhat–Tits tree** $T_p$ is the $(p+1)$-regular tree.  We use
its **ball model**:
$$V(T_p)=\{B(a,p^n\mathbb Z_p):\ a\in\mathbb Q_p,\ n\in\mathbb Z\},\qquad
B(a,p^n\mathbb Z_p)=a+p^n\mathbb Z_p,$$
where $B(a,p^n\mathbb Z_p)$ has level $n$ and radius $z(B):=p^{-n}$.  Two balls are
adjacent iff one contains the other with index $p$: a ball at level $n$ has $p$ children at
level $n+1$ (centres $a+jp^n$, $0\le j\le p-1$) and one parent at level $n-1$ (centre $a$).
This graph is $(p+1)$-regular and is isomorphic to the lattice model
$\mathrm{PGL}_2(\mathbb Q_p)/\mathrm{PGL}_2(\mathbb Z_p)$.

We write $A$ for the adjacency operator and
$$L:=(p+1)I-A,\qquad (L\phi)(z)=\sum_{z'\sim z}(\phi(z)-\phi(z')),$$
so $L$ is positive and $\|A\|_{\ell^2(T_p)}=2\sqrt p$ (Kesten).

**Boundary.**  $\partial T_p\simeq\mathbb P^1(\mathbb Q_p)=\mathbb Q_p\cup\{\infty\}$.
The point $x\in\mathbb Q_p$ is the end of the ray $B(x,p^n\mathbb Z_p)$, $n\to+\infty$; the
point $\infty$ is the end of $B(0,p^{-n}\mathbb Z_p)$, $n\to+\infty$.

**Scalar action.**  For a real/complex valued field $\phi$ on a graph $X=T_p$ or $X=X_w$
(quotient, Section 2), we use
$$S[\phi]=\frac{\kappa}{2}\sum_{z\in V(X)}\phi(z)(L\phi)(z)
+\frac{\kappa}{2}m_p^2\sum_{z\in V(X)}\phi(z)^2-\sum_z J_z\phi(z),
\qquad (L+m_p^2)\phi=J.$$
Thus the action mass $m_p^2$ corresponds to the spectral parameter
$\lambda=p+1+m_p^2$ of $A$: an eigenfunction $A\phi=\lambda\phi$ solves
$(L+m_p^2)\phi=0$ with
$$m_p^2=\lambda-(p+1)=-\big((p+1)-\lambda\big).$$
For $s\in\mathbb C$ put
$$\lambda_s:=p^s+p^{1-s},\qquad M_p^2(s):=p+1-\lambda_s=p+1-p^s-p^{1-s}.$$
Thus $LK_s=M_p^2(s)K_s$, and the action mass of $K_s$ is
$m_p^2=-M_p^2(s)=\lambda_s-p-1$.  The symmetry $s\leftrightarrow1-s$ is the standard
alternative-quantisation symmetry.
In the convention of Gubser–Knaute–Parikh–Samberg–Witaszczyk [GKP+17, eq. (32)]
(Hilbert space boundary dimension $n=1$, their $\square=L$),
$$m_{p,\mathrm{GKP}}^2=\lambda_s-p-1=-M_p^2(s),\qquad s=\Delta_{\mathrm{GKP}},$$
so their action mass agrees with ours.  The **BF bound** of [GKP+17] is
$m_{\mathrm{BF},p}^2=-(\sqrt p-1)^2=-\inf\operatorname{spec}(L)$; since
$\operatorname{spec}(L)=[(\sqrt p-1)^2,(\sqrt p+1)^2]$, the BF bound corresponds
exactly to the bottom of the $L$-spectrum, as expected.

**Plancherel.**  For $s\in\mathbb R$ (unitary spectrum) put $q=p^{is}$, so
$\lambda_s=2\sqrt p\cos\theta$ with $\theta=s\log p$.  The spherical function of $A$ is
$$\varphi_s(r)=p^{-r/2}\frac{(pq^2-1)q^r+(q^2-p)q^{-r}}{(p+1)(q^2-1)}
=\frac{p\,u^r+u^{-r}}{p+1}\ \text{with }u=p^{-1/2}q$$
(continuous limit at $q=\pm1$), and the Plancherel measure is
$$d\mu(\lambda)=\rho(\lambda)\,d\lambda,\qquad
\rho(\lambda)=\frac{\sqrt p\,(p+1)\sin\theta}{\pi\big((p-1)^2+4p\sin^2\theta\big)},
\qquad \lambda=2\sqrt p\cos\theta\in(-2\sqrt p,2\sqrt p).$$

---

## 2. The Bruhat–Tits tree: exact propagators and spectral theory

### Theorem 1.1 (spherical functions)
For $r\ge0$ and $s\in\mathbb C$ with $q=p^{is}\ne\pm1$,
$$\varphi_s(r)=p^{-r/2}\frac{(pq^2-1)q^r+(q^2-p)q^{-r}}{(p+1)(q^2-1)}$$
satisfies $\varphi_s(0)=1$, $\varphi_s(1)=\lambda_s/(p+1)$, and
$$p\,\varphi_s(r+1)+\varphi_s(r-1)=\lambda_s\varphi_s(r)\quad(r\ge1).$$
Consequently the radial function $x\mapsto\varphi_s(d(o,x))$ is an eigenfunction of $A$ with
eigenvalue $\lambda_s$.  For $s\in\mathbb R$, $|\varphi_s(r)|\le C(1+r)p^{-r/2}$.

*Proof.*  The characteristic equation of $p f(r+1)+f(r-1)=\lambda f(r)$ is
$pu^2-\lambda u+1=0$; with $\lambda=p^{1/2}(q+q^{-1})$ its roots are
$u_1=q/\sqrt p$ and $u_2=q^{-1}/\sqrt p$.  Solving $A+B=1$ and
$Au_1+Bu_2=\lambda/(p+1)$ gives $A=(pq^2-1)/((p+1)(q^2-1))$ and
$B=(q^2-p)/((p+1)(q^2-1))$, hence the formula.  At $r=0$ one has
$(p+1)\varphi_s(1)=\lambda_s$.  For $s\in\mathbb R$, $|q|=1$, and the estimate follows
from $|q^2-1|^{-1}=O(|\sin\theta|^{-1})$ together with the band-edge limit
$\varphi_0(r)=p^{-r/2}\big(1+r(p-1)/(p+1)\big)$. $\square$

### Theorem 1.2 (Plancherel and spectral theorem on $T_p$)
The operator $A$ on $\ell^2(V(T_p))$ is bounded self-adjoint with
$$\operatorname{spec}(A)=[-2\sqrt p,\,2\sqrt p],$$
purely absolutely continuous with infinite multiplicity.  The Plancherel measure of the
radial spherical transform is $d\mu=\rho(\lambda)d\lambda$ above, i.e.
$$\int_{-2\sqrt p}^{2\sqrt p}\rho(\lambda)\,d\lambda=1,\qquad
\int_{-2\sqrt p}^{2\sqrt p}\frac{\varphi_s(r)\,\rho(\lambda)}{\lambda-\lambda_0}\,d\lambda
=\frac{u_0^{r+1}}{u_0^2-1}\quad(\lambda_0\notin[-2\sqrt p,2\sqrt p]),$$
where $u_0$ is the root of $pu^2-\lambda_0 u+1=0$ with $|u_0|<p^{-1/2}$.

*Proof.*  The normalisation integral is elementary: writing $\lambda=2\sqrt p\cos\theta$,
$$d\mu=\frac{2p(p+1)\sin^2\theta}{\pi\big((p-1)^2+4p\sin^2\theta\big)}\,d\theta,$$
and $\int_0^\pi \frac{\sin^2\theta}{a+b\sin^2\theta}d\theta
=\frac{\pi}{b}\big(1-\sqrt{a/(a+b)}\big)$ with $a=(p-1)^2$, $b=4p$ gives $1$.  The
resolvent kernel $G_{\lambda_0}(r)=u_0^{r+1}/(u_0^2-1)$ solves
$(A-\lambda_0)G=\delta_o$ and is the unique $\ell^2$ solution (Theorem 1.3 below);
the displayed Stieltjes transform identity follows by contour deformation across the cut
$[-2\sqrt p,2\sqrt p]$, or by comparing the jump of both sides (Stieltjes inversion).
Since $\rho(\lambda)>0$ on $(-2\sqrt p,2\sqrt p)$ and the support is closed, the support is
the whole interval.  Infinite multiplicity follows because the boundary of the tree is
infinite (equivalently, $\ell^2(T_p)$ contains infinitely many orthogonal copies of the
cyclic subspace generated by $\delta_o$, e.g. supported on pairwise disjoint half-trees
sitting inside a fixed branch).
$\square$

### Theorem 1.3 (resolvent / bulk-to-bulk Green's function on $T_p$)
For $\lambda\in\mathbb C\setminus[-2\sqrt p,2\sqrt p]$, let $u=u(\lambda)$ be the root of
$pu^2-\lambda u+1=0$ with $|u|<p^{-1/2}$.  Then
$$G_\lambda(z,w):=\big((A-\lambda)^{-1}\big)(z,w)=\frac{u^{d(z,w)+1}}{u^2-1},\qquad z,w\in V(T_p),$$
and this is the unique $\ell^2$ solution of $(A-\lambda)G=\delta_{(\cdot,w)}$.

*Proof.*  $G$ is radial in $d(z,w)$ and $|u|<p^{-1/2}$ makes it square summable because
the tree volume grows like $p^r$.  At $d=0$,
$(A-\lambda)G(0)=(p+1)G(1)-\lambda G(0)
=\frac{(p+1)u^2-(pu+1/u)u}{u^2-1}=1$; at $d\ge1$,
$G(d-1)+pG(d+1)-\lambda G(d)=\frac{u^{d-1}+pu^{d+1}-(pu+1/u)u^d}{u^2-1}=0$.
Uniqueness is the standard maximum/Dirichlet argument at infinity using $|u|<p^{-1/2}$.
$\square$

### Theorem 1.4 (exact bulk-to-boundary propagator)
For $x\in\mathbb Q_p$ and $B=B(a,p^n\mathbb Z_p)$, define
$$b_x(B):=\begin{cases}-n,&v_p(x-a)\ge n,\\ n-2v_p(x-a),&v_p(x-a)<n,\end{cases}\qquad
K_s(B,x):=p^{-s\,b_x(B)}.$$
Then
$$K_s(B(a,p^n\mathbb Z_p),x)=\frac{z(B)^s}{\max(z(B),|x-a|_p)^{2s}}
=\begin{cases}p^{sn},&v_p(x-a)\ge n,\\ p^{s(2v_p(x-a)-n)},&v_p(x-a)<n,\end{cases}$$
and for every $s\in\mathbb C$,
$$(A-\lambda_s)K_s(\cdot,x)=0,\qquad \text{equivalently}\qquad (L-M_p^2(s))K_s(\cdot,x)=0.$$
Moreover:
* $K_s(B,x)>0$ for $s\in\mathbb R$;
* $K_s(B(x,p^N),x)=p^{sN}\to\infty$ as $N\to\infty$ (blow-up at the boundary point);
* for $y\ne x$, $K_s(B(x,p^N),y)=p^{-sN}|x-y|_p^{-2s}$ for $N$ large, so $K_s$ has
  boundary scaling dimension $s$;
* up to the normalisation $K_s(B,x)=\frac{\zeta_p(2s-1)}{\zeta_p(2s)}K^{\rm GKP}_s(B,x)$
  this is the propagator of [GKP+17, eq. (36)] for boundary dimension $n=1$:
  $K^{\rm GKP}_s=\frac{\zeta_p(2s)}{\zeta_p(2s-1)}\frac{|z_0|^s}{|(z_0,x-a)|_s^{2s}}$.

*Proof.*  The case check at a vertex $B$ is the computation of $b_x$ on its parent and $p$
children.  If $x\notin B$ ($v:=v_p(x-a)<n$), the parent has $b=b-1$, and all $p$ children
have centre $a+jp^n$ with $v_p(x-a-jp^n)=v$ (since $v<n$), hence $b=b+1$; therefore
$$(AK_s)(B)=p^{-s(b-1)}K_s(B)+p\,p^{-s(b+1)}K_s(B)
=(p^s+p^{1-s})K_s(B).$$
If $x\in B$ ($b=-n$), the parent has $b+1$, the unique child containing $x$ has $b-1$, and
the $p-1$ other children have $v_p(x-a-jp^n)=n$, hence $b=1-n=b+1$; therefore
$$(AK_s)(B)=\big[p^{-s(b+1)}+p^{-s(b-1)}+(p-1)p^{-s(b+1)}\big]K_s(B)
=(p^s+p^{1-s})K_s(B).$$
The explicit formula follows by evaluating $v_p(x-a)$ in the two cases.  The boundary
statements are immediate from the formula.  The comparison with [GKP+17] is a direct
substitution of their (36)–(37) with $q=p,n=1$ and $|(z_0,x)|_s=\max(|z_0|_p,|x|_p)$.
$\square$

### Theorem 1.5 (boundary two-point function from the tree resolvent)
Fix $\Delta>1/2$ and let $\lambda_\Delta=p^\Delta+p^{1-\Delta}$, $u=p^{-\Delta}$.
For $x\ne y\in\mathbb Q_p$,
$$\lim_{N,M\to\infty}p^{\Delta N}p^{\Delta M}\,
G_{\lambda_\Delta}\big(B(x,p^N),B(y,p^M)\big)
=c_\Delta\,|x-y|_p^{-2\Delta},\qquad
c_\Delta=\frac{u}{u^2-1}=-p^{-\Delta}\zeta_p(2\Delta),$$
where $\zeta_p(s)=(1-p^{-s})^{-1}$.

*Proof.*  Put $v=v_p(x-y)$.  For $N,M>v$, the two balls have levels $N$ and $M$ and their
centres differ by $|x-y|_p=p^{-v}$, so their distance in $T_p$ is
$d=N+M-2v$ (they are disjoint and the smallest ball containing them has level $v$).
Theorem 1.3 gives
$$G_{\lambda_\Delta}=\frac{u^{N+M-2v+1}}{u^2-1},$$
and multiplying by $p^{\Delta N}p^{\Delta M}=u^{-N-M}$ yields
$\frac{u^{1-2v}}{u^2-1}=\frac{u}{u^2-1}|x-y|_p^{-2\Delta}$. $\square$

**Alternative quantisation.**  For $0<\Delta<1/2$ the same mass $\lambda_\Delta=\lambda_{1-\Delta}$
has small root $u=p^{\Delta-1}$, and the same limit gives $c_{1-\Delta}|x-y|_p^{-2(1-\Delta)}$:
the two-point function extracted from the bulk Green's function has dimension $1-\Delta$,
while the propagator $K_\Delta$ still has boundary scaling dimension $\Delta$.  At
$\Delta=1/2$ the two roots coincide ($u=p^{-1/2}$), the band edge, and the limit is
logarithmically divergent; this is the p-adic analogue of the standard alternative
quantisation/contact-term ambiguity.

---

## 3. The p-adic BTZ / Tate curve $X_w$

### 3.1 Definition and graph structure

For $w\ge1$ let
$$\gamma_w=\begin{pmatrix}p^w&0\\0&1\end{pmatrix}\in\mathrm{PGL}_2(\mathbb Q_p),$$
acting on balls by $B(a,p^n\mathbb Z_p)\mapsto B(p^wa,p^{n+w}\mathbb Z_p)$ (note that both
centre and radius scale).  Its translation length on $T_p$ is $w$; the axis is
$\{B(0,p^n\mathbb Z_p):n\in\mathbb Z\}$.  We set
$$X_w:=\langle\gamma_w\rangle\backslash T_p.$$
The action is free and properly discontinuous (loxodromic), so $X_w$ is a graph which is
$(p+1)$-regular as a multigraph (loops and multiple edges occur for $w=1,2$).  Concretely, $X_w$ is a cycle $C_w$ of
length $w$ (with the standard conventions: a loop at one vertex for $w=1$, two parallel
edges for $w=2$) with $p-1$ rooted $p$-ary trees attached at each cycle vertex.
In particular, the truncation $X_w^{(R)}$ obtained by keeping vertices at distance $\le R$
from the cycle has
$$|V(X_w^{(R)})|=w\,p^R,\qquad |E(X_w^{(R)})|=w\,p^R.$$
This is verified computationally (`outputs/verify_tate.txt`, Section A).

### 3.2 Method of images: resolvent, spectrum, absence of a KK tower

### Theorem 2.1 (resolvent on $X_w$)
For $\lambda\notin[-2\sqrt p,2\sqrt p]$, $z,w\in V(X_w)$ and lifts $\tilde z,\tilde w\in V(T_p)$,
$$G^X_\lambda(z,w)=\sum_{n\in\mathbb Z}G^T_\lambda(\tilde z,\gamma_w^n\tilde w)$$
converges absolutely, is independent of the lifts, and equals
$\big((A_{X_w}-\lambda)^{-1}\big)(z,w)$.  The same series converges locally uniformly on
$\lambda\in(-2\sqrt p,2\sqrt p)$ (with $|u|=p^{-1/2}$), giving boundary values of the
resolvent on the band.

*Proof.*  Since $d(\tilde z,\gamma^n\tilde w)\ge w|n|-d(\tilde z,\tilde w)-2d(\tilde w,\mathrm{axis})$
and $|G^T_\lambda|=|u|^{d+1}/|u^2-1|$ with $|u|<p^{-1/2}$ (or $|u|=p^{-1/2}$ on the
band), the series is dominated by a geometric series $\sum_n p^{-w|n|/2}$.  Independence
of lifts is the reindexing $n\mapsto n+k$ plus invariance of $d$ under $\gamma_w$.
Applying $A-\lambda$ termwise produces $\sum_n\delta_{\tilde z,\gamma^n\tilde w}$, which
equals $\delta_{[z],[w]}$ because the action is free.  Uniqueness of the resolvent kernel
gives the identification. $\square$

### Theorem 2.2 (spectrum of $X_w$; no discrete KK tower)
For every prime $p$ and $w\ge1$,
$$\operatorname{spec}(A_{X_w})=[-2\sqrt p,2\sqrt p],$$
purely absolutely continuous, with infinite multiplicity and no eigenvalues.  Consequently
$$\operatorname{spec}(L_{X_w})=[(\sqrt p-1)^2,(\sqrt p+1)^2],\qquad
\inf\operatorname{spec}(L_{X_w})=( \sqrt p-1)^2>0.$$
The constant function $\mathbf 1$ satisfies $A\mathbf 1=(p+1)\mathbf 1$, $L\mathbf 1=0$,
but $\mathbf 1\notin\ell^2(V(X_w))$ and $p+1\notin[-2\sqrt p,2\sqrt p]$: the zero mode
of $L$ is a bounded resonance, not an $\ell^2$ eigenfunction.

*Proof.*
1. *Inclusion $[-2\sqrt p,2\sqrt p]\subset\operatorname{spec}(A_{X_w})$.*  Deep in any
   branch, balls of radius $R$ around a vertex are isometric to balls in $T_p$; testing
   on compactly supported functions supported in such balls, or using the limit-operator
   criterion, gives the inclusion (every $\lambda$ in the spectrum of $A_{T_p}$ is a limit
   of Rayleigh quotients).
2. *No spectrum outside $[-2\sqrt p,2\sqrt p]$.*  Let $\lambda\notin[-2\sqrt p,2\sqrt p]$
   and suppose $(A-\lambda)\phi=0$ with $\phi\in\ell^2$.  On a branch rooted at a cycle
   vertex, with $r$ the distance to the root, the equation is
   $p\phi_{r+1}+\phi_{r-1}=\lambda\phi_r$ for $r\ge1$; its characteristic roots
   $u_1,u_2$ satisfy $u_1u_2=1/p$, and exactly one has $|u|<p^{-1/2}$ (call it $u$).
   Since the branch volume grows like $p^r$, $\ell^2$ forces $\phi$ to be a multiple of
   $u^r$ on each branch.  At a cycle vertex $j$ this gives
   $$c_{j+1}+c_{j-1}=( \lambda-(p-1)u)c_j=:\mu c_j\qquad(j\in\mathbb Z/w\mathbb Z).$$
   For $\lambda>2\sqrt p$ one has $0<u<p^{-1/2}$, and
   $\mu(\lambda)=\lambda-(p-1)u(\lambda)$ satisfies $\mu(2\sqrt p)=\frac{p+1}{\sqrt p}>2$
   and $\mu'(\lambda)=1-(p-1)u'(\lambda)>0$ (as $u'<0$), hence $\mu>2$.  Similarly for
   $\lambda<-2\sqrt p$, $\mu<-\frac{p+1}{\sqrt p}<-2$.  Thus the transfer matrix
   $\begin{pmatrix}\mu&-1\\1&0\end{pmatrix}$ is hyperbolic and has no nonzero periodic
   orbit of length $w$; hence $c=0$ and $\phi=0$.  So no spectrum outside the band.
3. *No eigenvalues in the band.*  For $\lambda\in(-2\sqrt p,2\sqrt p)$ both roots have
   $|u_1|=|u_2|=p^{-1/2}$.  A nonzero solution on a branch grows like $p^{-r/2}$ in
   modulus, and $\sum_{r\ge0}p^r p^{-r}=\infty$, so it is not $\ell^2$; hence $\phi=0$
   on all branches, and the equation at a branch root then forces $c=0$.  At the band
   edges $u=\pm p^{-1/2}$ is a double root, solutions grow like $p^{-r/2}(a+br)$, still
   not $\ell^2$.  Hence no point spectrum.
4. *Absolute continuity.*  By Theorem 2.1 the resolvent has boundary values on
   $(-2\sqrt p,2\sqrt p)$; Stone's formula then yields an absolutely continuous spectral
   measure (the diagonal Herglotz functions have finite boundary values with positive
   imaginary part a.e.).  Infinite multiplicity follows from the infinitely many disjoint
   branches. $\square$

**KK consequence.**  For a scalar field on $\mathbb R_t\times X_w$ with action
$S=\frac12\int dt\,\langle\partial_t\Phi,\partial_t\Phi\rangle
-\frac12\int dt\,\langle\Phi,(L_{X_w}+m_0^2)\Phi\rangle$, the spectral theorem gives
$$\Phi(t,\cdot)=\int_{[(\sqrt p-1)^2,(\sqrt p+1)^2]}\widehat\Phi(t,\mu)\,dP(\mu),
\qquad
(\partial_t^2+\mu+m_0^2)\widehat\Phi(t,\mu)=0.$$
Thus the internal "KK masses" form the continuum
$\mu\in[(\sqrt p-1)^2,(\sqrt p+1)^2]$; there is **no discrete KK tower**, no normalisable
zero mode, and a mass gap $(\sqrt p-1)^2$.  Compare the archimedean circle
$S^1(L)$: internal Laplacian spectrum $(n/L)^2$, $n\in\mathbb Z$, discrete, with
heat trace $\sum_n e^{-tn^2/L^2}$ and spectral zeta $2L^{2s}\zeta(2s)$.

### 3.3 Local spectral measures and exact walk counts

### Theorem 2.3 (local spectral measures and closed walks)
Let $W_n(r)$ be the number of $n$-step walks in $T_p$ from a vertex $o$ to a fixed vertex
at distance $r$.  Then
$$F_r(z):=\sum_{n\ge0}W_n(r)z^n=F_0(z)\,\rho(z)^r,\qquad r\ge0,$$
where
$$\rho(z)=\frac{1-\sqrt{1-4pz^2}}{2pz}=\frac{2z}{1+\sqrt{1-4pz^2}},\qquad
z=\frac{\rho}{1+p\rho^2},$$
$$F_0(z)=\frac{1+p\rho^2}{1-\rho^2}
=\frac{(p+1)\sqrt{1-4pz^2}-(p-1)}{2\big(1-(p+1)^2z^2\big)}.$$
The radius of convergence is $1/(2\sqrt p)$; $W_{2m+1}(0)=0$ and, by Lagrange inversion,
$$W_{2m}(0)=\frac{p+1}{m}\sum_{j=0}^{m-1}(m-j)\binom{2m}{j}p^j .$$
For $v_\ell\in V(X_w)$ at distance $\ell\ge0$ from the cycle,
$$G_{X_w,\ell}(z):=\sum_{n\ge0}W_n^{X_w(\ell)}z^n
=\sum_{n\in\mathbb Z}F_{2\ell+w|n|}(z)\ \ (\text{with }d(v_\ell,\gamma_w^n v_\ell)=2\ell+w|n|\text{ for }n\ne0)
=F_0(z)\frac{1-\rho^w+2\rho^{w+2\ell}}{1-\rho^w}.$$
Equivalently
$$W_n^{X_w(\ell)}=W_n(0)+2\sum_{k\ge1}W_n(2\ell+wk).$$
The local spectral measures $\mu_{X_w,\ell}$ (supported on $[-2\sqrt p,2\sqrt p]$) have
moments $W_n^{X_w(\ell)}$, and for $x=2\sqrt p\cos\theta$, $R=p^{-1/2}e^{-i\theta}$,
their densities are
$$\rho_{X_w,\ell}(x)=-\frac1\pi\operatorname{Im}\left[
\frac{R}{1-R^2}\cdot\frac{1-R^w+2R^{w+2\ell}}{1-R^w}\right].$$
Moreover $\mu_{X_w,\ell}\Rightarrow\mu_T$ (the Plancherel measure of $T_p$) as
$\ell\to\infty$.

*Proof.*  The recurrences for $F_r$ are
$F_0=1+z(p+1)F_1$ and $F_r=z(F_{r-1}+pF_{r+1})$ ($r\ge1$), with $F_r\to0$ as $r\to\infty$
for small $|z|$.  The ansatz $F_r=F_0\rho^r$ gives $pz\rho^2-\rho+z=0$, hence the formula
for $\rho$; inserting into the $r=0$ equation gives
$F_0=1/(1-(p+1)z\rho)=(1+p\rho^2)/(1-\rho^2)$, and the closed form follows from
$z=\rho/(1+p\rho^2)$ and $\sqrt{1-4pz^2}=(1-p\rho^2)/(1+p\rho^2)$.  Lagrange inversion:
with $z=\rho/(1+p\rho^2)$,
$[z^n]f(\rho(z))=\frac1n[t^{n-1}]f'(t)(1+pt^2)^n$; for
$f(t)=(1+pt^2)/(1-t^2)$ one has $f'(t)=2(1+p)t/(1-t^2)^2$, giving the stated sum.
For the quotient, a closed $n$-step walk at $v_\ell$ lifts to a walk in $T_p$ from a lift
$\tilde v_\ell$ to $\gamma_w^k\tilde v_\ell$ for a unique $k\in\mathbb Z$ (since the
action is free); the distance is $0$ for $k=0$ and $2\ell+w|k|$ for $k\ne0$ (the path
goes from $v_\ell$ to its cycle vertex, along the cycle, and back into the translated
branch).  Summing over $k$ gives the formula and the generating function.  The Stieltjes
inversion uses $H_\ell(\zeta)=\int\frac{d\mu(\lambda)}{\zeta-\lambda}
=\frac1\zeta G_{X_w,\ell}(1/\zeta)$ and the cut parametrisation
$\rho(1/(x+i0))=p^{-1/2}e^{-i\theta}$; the density is
$-\frac1\pi\operatorname{Im}H_\ell(x+i0)$.  Finally, for fixed $n$,
$W_n^{X_w(\ell)}=W_n(0)$ as soon as $2\ell+w>n$, so all moments converge and (by
compact support) $\mu_{X_w,\ell}\Rightarrow\mu_T$. $\square$

**Counterexample to naive volume-averaged density of states.**  The finite truncations
$X_w^{(R)}$ have $|V|=|E|=wp^R$, and
$\operatorname{Tr}(A^2)=\sum_v\deg(v)+2(\text{loops})+2(\text{multiplicity excess})
=2|V|+O_w(1)$ (the $O_w(1)$ comes from the $w$ cycle edges: loops for $w=1$, double
edges for $w=2$).  Hence
$$\frac1{|V(X_w^{(R)})|}\operatorname{Tr}\big(A_{X_w^{(R)}}^2\big)\longrightarrow2
\qquad(R\to\infty),$$
whereas the tree/Plancherel second moment is $W_2(0)=p+1>2$.  So there is no canonical
volume-averaged density of states obtained from these finite truncations: the boundary
layers have a fixed volume fraction in a non-amenable graph.  The local spectral measures
$\mu_{X_w,\ell}$ (Theorem 2.3) are the correct invariants; their $\ell\to\infty$ limit
is $\mu_T$.  (The empirical eigenvalue distribution of $X_w^{(R)}$ therefore does not
converge to $\mu_T$; numerically it has second moment tending to $2$, see
`outputs/verify_tate.txt`, Section F.)

### 3.4 Boundary two-point function on the Tate curve

The boundary of the quotient (as a set) is
$$\partial X_w=\partial T_p/\langle\gamma_w\rangle
=\{0,\infty\}\ \sqcup\ \big(\mathbb Z/w\mathbb Z\times\mathbb Z_p^\times\big),
$$
since $\mathbb Q_p^\times=\bigsqcup_{m\in\mathbb Z}p^m\mathbb Z_p^\times$ and
$\gamma_w$ multiplies by $p^w$.  Every orbit in $\mathbb Q_p^\times$ accumulates at both
$0$ and $\infty$ ($|p^{wn}x|_p\to0$, $|p^{wn}x|_p\to\infty$), so the quotient topology is
not Hausdorff; the two-point function below is defined on pairs of boundary points that
are not in the same orbit.

### Theorem 2.4 (exact boundary two-point function on $X_w$)
Let $\Delta>1/2$, $u=p^{-\Delta}$, and $x_1,x_2\in\mathbb Q_p^\times$ not in the same
$\langle\gamma_w\rangle$-orbit.  Put $a=v_p(x_1)$, $b=v_p(x_2)$, $m=a-b$,
$r\equiv m\pmod w\in\{0,\dots,w-1\}$.  Then
$$\lim_{N,M\to\infty}p^{\Delta N}p^{\Delta M}\,
G^{X_w}_{\lambda_\Delta}\big(B(x_1,p^N),B(x_2,p^M)\big)
=G_w(x_1,x_2),$$
where
$$G_w(x_1,x_2)=\frac{u^{1-a-b}}{u^2-1}\times
\begin{cases}
\dfrac{u^r+u^{w-r}}{1-u^w},&r\ne0,\\[2ex]
u^{-2\ell}+\dfrac{2u^w}{1-u^w},&r=0,
\end{cases}
\qquad \ell:=v_p\!\left(\frac{x_1}{p^a}-\frac{x_2}{p^b}\right),$$
with the second case excluded (divergent) when $x_1/p^a=x_2/p^b$ (i.e. $x_1=\gamma_w^{m/w}x_2$,
the same boundary point of $X_w$).  Equivalently, after replacing $x_i$ by $\gamma_w^{-k_i}x_i$ so that the valuations satisfy
$0\le a,b<w$,
$$G_w(x_1,x_2)=c_\Delta\,|x_1|_p^{-\Delta}|x_2|_p^{-\Delta}\cdot
H^{\rm HJ}_{\Delta,w}(x_1,x_2),$$
where $H^{\rm HJ}$ is the bracket in Huang–Jepsen [HJ24, eqs. (67)–(68)] with $|\beta|=1$:
$$H^{\rm HJ}=
\begin{cases}
\dfrac{1}{|x_1-x_2|^{2\Delta}}+\dfrac{2\zeta_p(w\Delta)p^{-w\Delta}}{|\beta|^{2\Delta}},&
v(x_1)\equiv v(x_2)\pmod w,\\[2ex]
\dfrac{1}{|\beta|^{2\Delta}}\displaystyle\sum_{n\in\mathbb Z}p^{-\Delta|u+wn|},&
v(x_1)\not\equiv v(x_2)\pmod w,
\end{cases}
$$
with $|x_1-x_2|=|\beta|\,|x_1-x_2|_p/|x_1|_p$ and $u=v(x_1)-v(x_2)$.
Moreover $G_w$ is covariant:
$G_w(p^wx_1,p^wx_2)=p^{2w\Delta}G_w(x_1,x_2)$ and
$G_w(x_1,p^wx_2)=p^{w\Delta}G_w(x_1,x_2)$ (away from collisions).

*Proof.*  By Theorem 2.1,
$$G^{X_w}_{\lambda_\Delta}(B(x_1,p^N),B(x_2,p^M))
=\sum_{n\in\mathbb Z}G^T_{\lambda_\Delta}\!\big(B(x_1,p^N),B(p^{wn}x_2,p^{M+wn})\big).$$
Let $t_n=v_p(x_1-p^{wn}x_2)$ and $d_n$ be the tree distance between the two balls.  If
$t_n<\min(N,M+wn)$ (the generic case) then
$d_n=N+(M+wn)-2t_n$; otherwise the balls are nested and $d_n=|N-(M+wn)|$.  For fixed
$x_1,x_2$, as $|n|\to\infty$ one is in the generic case and
$d_n=N+M+w|n|+O(1)$, so the series is dominated and the limit $N,M\to\infty$ can be taken
termwise.  Multiplying by $p^{\Delta(N+M)}=u^{-N-M}$ and using
$G^T_{\lambda_\Delta}=u^{d_n+1}/(u^2-1)$ gives, for the generic $n$,
$u^{1-N-M+d_n}=u^{1+wn-2t_n}$ if $wn+b>a$ (i.e. $t_n=a$) and
$u^{1-wn-2t_n}=u^{1-wn-2(wn+b)}$ if $wn+b<a$ (i.e. $t_n=wn+b$).  Writing
$j=wn+b-a\in m+w\mathbb Z$, both cases combine to $u^{1-a-b-|j|}$.  If $r\ne0$, then
$0\notin m+w\mathbb Z$, no cancellation occurs, and
$$\sum_{j\in m+w\mathbb Z}u^{|j|}
=\frac{u^r+u^{w-r}}{1-u^w};$$
this proves the first case.  If $r=0$, the unique $n_0=m/w$ has $wn_0+b=a$, and the two
centres $x_1$ and $p^{wn_0}x_2$ have the same valuation; then
$t_{n_0}=a+\ell$ with $\ell=v_p(x_1/p^a-x_2/p^b)$ finite unless the two boundary points
coincide.  The $n_0$ term therefore contributes $u^{1-a-b-2\ell}$ instead of $u^{1-a-b}$,
while all other terms sum to $2u^{1-a-b}\sum_{k\ge1}u^{wk}=2u^{1-a-b}u^w/(1-u^w)$.
This gives the second case; $\ell=\infty$ is the coincident-orbit divergence.  The
comparison with [HJ24] is then a direct algebraic substitution: for $0\le a,b<w$,
$u^{1-a-b}/(u^2-1)=c_\Delta|x_1|_p^{-\Delta}|x_2|_p^{-\Delta}$, $(u^r+u^{w-r})/(1-u^w)
=\sum_{k}u^{|m+wk|}$, and $u^{-2\ell}=(|x_1-x_2|_p/|x_1|_p)^{-2\Delta}
=|x_1-x_2|^{-2\Delta}$ (with their dimensionless distance $|x_1-x_2|=|x_1-x_2|_p/|x_1|_p$), while
$u^w/(1-u^w)=\zeta_p(w\Delta)p^{-w\Delta}$.  The covariance identities follow by
substituting $a\mapsto a+w$, $b\mapsto b+w$ (or $b\mapsto b+w$). $\square$

**Numerical check.**  We evaluated the direct limit at $N=M=60$ against the closed form
for 21 samples ($p=2,3,5$, $w=1,2,3$, $\Delta=0.75,1,1.5$) with maximal error
$3.4\times10^{-49}$; exact rational values for integer $\Delta$ and comparison with
[HJ24] agree to $7\times10^{-49}$ (`outputs/verify_tate.txt`, Section B).  Example:
$p=2,w=3,\Delta=1,x_1=1,x_2=3$ gives $G_w=-20/7$; $p=3,w=1,\Delta=1,x_1=1,x_2=2$ gives
$G_w=-3/4$.

### 3.5 Sharp obstruction: the naive Poincaré series on $\mathbb P^1(\mathbb Q_p)$ diverges

### Proposition 2.5
For every $x,y\in\mathbb Q_p^\times$, every $w\ge1$ and every $\Delta>0$,
$$\sum_{n\in\mathbb Z}|x-p^{wn}y|_p^{-2\Delta}=+\infty,$$
and in fact the partial sums over $-N\le n\le N$ grow linearly:
$\sum_{n=-N}^N|x-p^{wn}y|_p^{-2\Delta}\sim N|x|_p^{-2\Delta}$ as $N\to\infty$.

*Proof.*  Since $p^{wn}y\to0$ in $\mathbb Q_p$ as $n\to+\infty$, and $|x|_p\ne0$,
the ultrametric inequality gives $|x-p^{wn}y|_p=|x|_p$ for all sufficiently large $n$.
Hence the summands tend to $|x|_p^{-2\Delta}\ne0$, so the series diverges and the
partial sums grow linearly with that slope.  (For $n\to-\infty$ the summands decay
like $p^{2\Delta wn}|y|_p^{-2\Delta}\to0$.) $\square$

Thus the naive method-of-images two-point function of a "p-adic BTZ" on the non-quotiented
boundary $\mathbb P^1(\mathbb Q_p)$ **does not exist**: the hyperbolic orbit accumulates
at the attracting fixed point $0$ at finite tree distance, unlike the archimedean BTZ
where images escape to infinity.  The correct object is the compact quotient boundary
with winding/scale-invariant distance, yielding Theorem 2.4; different regularisations
of the naive sum differ by local counterterms.

### 3.6 Geodesic and thermal data

The closed geodesics of $X_w$ are the iterates of the core cycle of length $w$ (any
closed reduced walk can only wind around the unique cycle); hence the Ihara zeta is
$\zeta_{X_w}(u)=(1-u^w)^{-1}$ in the standard convention.  The parameter $w$ is the
p-adic analogue of the BTZ horizon length/entropy [HJ24, §1.2]: the geodesic length
spectrum is $nw$ (in units of $\log p$, lengths $nw\log p$).  The boundary two-point
function (Theorem 2.4) has the thermal correction
$$\frac{2\zeta_p(w\Delta)p^{-w\Delta}}{|\beta|^{2\Delta}}
=2\sum_{n\ge1}\frac{p^{-nw\Delta}}{|\beta|^{2\Delta}},$$
a pure geometric "winding tower" with steps $w\Delta$; this is the closest p-adic
analogue of a KK tower, but it appears in the **boundary CFT**, not in the bulk internal
spectrum (which is the continuum of Theorem 2.2).

---

## 4. Heat kernel, walk counts, and certified numerics

### 4.1 Exact heat kernel on $T_p$

For $t\in\mathbb R$, $e^{tA}$ is well defined because $\|A\|=2\sqrt p$, and
$$K_t(r):=\big(e^{tA}\big)(o,x_r)=\sum_{n\ge0}\frac{W_n(r)}{n!}t^n
=\int_{-2\sqrt p}^{2\sqrt p}e^{t\lambda}\varphi_\lambda(r)\,\rho(\lambda)\,d\lambda .$$
The walk series converges absolutely and has the rigorous tail bound
$$\left|\sum_{n>N}\frac{W_n(r)}{n!}t^n\right|
\le\sum_{n>N}\frac{((p+1)t)^n}{n!}
\le\frac{((p+1)t)^{N+1}}{(N+1)!}\cdot\frac{1}{1-\frac{(p+1)t}{N+2}}
\qquad(N+2>(p+1)t).$$
On a ball $B_R$ in $T_p$ of radius $R$, $|B_R|=1+(p+1)(p^R-1)/(p-1)$ and by
transitivity
$$\operatorname{Tr}_{B_R}e^{tA}=|B_R|\,K_t(0).$$
On $X_w$, the heat kernel is
$$K^X_t(z,w)=\sum_{n\in\mathbb Z}K_t\big(d(\tilde z,\gamma_w^n\tilde w)\big),$$
absolutely convergent for all $t$ by the decay of $K_t(r)$ in $r$ (Theorem 2.1/2.3).

### 4.2 Certified computations saved in `outputs/`

All scripts run with Python 3, `sympy 1.14`, `mpmath 1.3` (50 decimal digits),
`numpy 2.5`, `scipy 1.18`.

* `scripts/verify_tree.py` → `outputs/verify_tree.txt`
  * 4480 exact rational checks of $(A-\lambda_s)K_s=0$ ($p=2,3,5,7$, $s=1,2,3,-1$,
    balls at levels $-3,\dots,4$, rational boundary points), **0 failures**.
  * 417 exact checks of the boundary scaling $K_s(z_x,x)=p^sK_s(z,x)$, 0 failures.
  * Symbolic identities for $\varphi_s$, $F_0$, $W_{2m}(0)$: residuals 0.
  * 50-digit checks of $\int\rho=1$ (error 0 at 50 digits) and resolution of the identity
    $\int\varphi_{\lambda'}(r)\rho(\lambda')/(\lambda'-\lambda)\,d\lambda'=G_\lambda(r)$
    (max error $1.0\times10^{-51}$), for $p=2,3,5,7$ and $r\le4$.
  * Boundary-limit check of Theorem 1.5: 120 evaluations, max error $7.6\times10^{-44}$.
  * Walk counts DP vs series ($W_n(0)$ etc. to $n=12$) and heat kernel walk-series vs
    spectral integral: differences $<10^{-50}$, tail bounds $<10^{-109}$ at $t=0.2$.
* `scripts/verify_tate.py` → `outputs/verify_tate.txt`
  * Graph structure $|V|=|E|=wp^R$ and degree set; finite truncations.
  * Theorem 2.4: direct $N=M=60$ limit vs closed form, max error $3.4\times10^{-49}$;
    exact rational table; comparison with [HJ24] max error $6.8\times10^{-49}$;
    scaling covariance max error $7.0\times10^{-46}$.
  * Proposition 2.5: divergence table, partial sums $S(40)-S(20)=20$ for slope 1.
  * Closed walks: image formula vs generating series vs brute-force matrix powers, all
    agree through $n=12$ for $p=2,3$ and several $w$.
  * Local spectral measures: Stieltjes-inversion mass $=1$ and moments $0\dots4$ match
    exact closed-walk counts to $<10^{-56}$; densities positive on samples.
  * Finite truncation eigenvalues: all inside $[-2\sqrt p,2\sqrt p]$ (e.g. $p=2$:
    $[-2.7762,2.7762]$ vs $2\sqrt2=2.8284$ at $R=10$); extremal eigenvalues approach
    the edges; counterexample $\frac1{|V|}\operatorname{Tr}(A^2)\to2\ne p+1=3$.
  * Truncated eigenvalues saved in `outputs/eigs_p*_w*_R*.txt`.
* `scripts/verify_spectrum.py` → `outputs/verify_spectrum.txt`
  * Transfer-matrix obstruction: for $p=2,3,5,7$ and $\lambda$ outside the band,
    $|\mu(\lambda)|=|\lambda-(p-1)u|>2$ (samples).
  * Boundary values of the resolvent: image sums converge like $p^{-w|n|/2}$; e.g.
    $p=2,w=3$: $|S(40)-S(20)|=3.7\times10^{-10}$; at $p=2,w=1$ the convergence is
    slower $O(2^{-N/2})$ as expected, $|S(40)-S(20)|=1.5\times10^{-3}$.
  * Stieltjes-inversion density equals $\operatorname{Im}G_{\lambda+i0}(v_0,v_0)/\pi$
    (differences $10^{-7}$ at $w=1$ due to truncation, $10^{-20}$–$10^{-30}$ for larger $w$).
  * Positivity and total mass $1$ of local densities for several $(p,w,\ell)$.

---

## 5. Proved / computed / open ledger

### 5.1 Proved in this report (or standard with proof included)

| # | Statement | Status / hypotheses |
|---|---|---|
| 1 | Theorem 1.1: spherical function formula, recurrence, boundedness | proved for all primes $p$ |
| 2 | Theorem 1.2: Plancherel density, resolution identity, $\operatorname{spec}(A_{T_p})=[-2\sqrt p,2\sqrt p]$ | proved (standard spherical Plancherel; proof via explicit resolvent/Herglotz) |
| 3 | Theorem 1.3: exact resolvent kernel $G_\lambda(z,w)=u^{d+1}/(u^2-1)$ | proved for all $p$ |
| 4 | Theorem 1.4: $K_s$ exact eigenfunction, boundary scaling, comparison with [GKP+17] | proved for all $p$, $s\in\mathbb C$ |
| 5 | Theorem 1.5: boundary two-point $c_\Delta|x-y|_p^{-2\Delta}$, exact $c_\Delta$, alternative quantisation | proved for $\Delta>1/2$; alternative $\Delta<1/2$ discussed |
| 6 | Theorem 2.1: method-of-images resolvent on $X_w$, absolute convergence | proved for all $p,w\ge1$ |
| 7 | Theorem 2.2: $\operatorname{spec}(A_{X_w})=[-2\sqrt p,2\sqrt p]$, purely ac, no eigenvalues, gap $(\sqrt p-1)^2$, resonance at $p+1$ | proved for all $p,w\ge1$ (no discrete KK tower) |
| 8 | Theorem 2.3: exact walk generating functions $F_r$, $F_0$, closed form $W_{2m}(0)$, local measures on $X_w$, Stieltjes density, $\mu_{X_w,\ell}\Rightarrow\mu_T$ | proved for all $p,w\ge1$ |
| 9 | Counterexample: $\frac1{|V|} \operatorname{Tr}(A_{X_w^{(R)}}^2)\to2\ne W_2(0)=p+1$ | proved for all $p,w$ (no naive volume-averaged density of states) |
| 10 | Theorem 2.4: exact boundary two-point on $X_w$ (general valuations, collision criterion), comparison with [HJ24] | proved for all $p,w$, $\Delta>1/2$; matches [HJ24] (67)–(68) |
| 11 | Proposition 2.5: divergence of the naive $\mathbb P^1(\mathbb Q_p)$ Poincaré series | proved for all $x,y\in\mathbb Q_p^\times$ |
| 12 | Heat kernel series, tail bound, finite-ball trace formula | proved for all $p$ |
| 13 | KK reduction on $X_w$ is a continuum band with gap $(\sqrt p-1)^2$; no discrete tower | corollary of Theorem 2.2 |

### 5.2 Computed / verified (exact arithmetic or certified numerics)

| Item | Result | Where |
|---|---|---|
| $(A-\lambda_s)K_s=0$ | 4480/4480 exact rational checks | `outputs/verify_tree.txt` A |
| $K_s$ boundary scaling | 417/417 exact checks | same |
| Plancherel normalisation & resolution | errors $\le10^{-50}$ | `verify_tree.txt` C |
| Boundary limit $T_p$ | max error $7.6\times10^{-44}$ | `verify_tree.txt` D |
| Walk counts vs series, heat kernel vs spectral integral | differences $<10^{-50}$, tail bounds given | `verify_tree.txt` E |
| Boundary two-point on $X_w$ | direct limit vs closed form $3.4\times10^{-49}$; [HJ24] $6.8\times10^{-49}$ | `verify_tate.txt` B |
| Exact rational $G_w$ samples | e.g. $-20/7,-3/4,-369/3200$ | `verify_tate.txt` B |
| Naive Poincaré divergence | linear growth slope $|x|_p^{-2\Delta}$ | `verify_tate.txt` C |
| Closed walks vs generating series vs graph powers | agreement through $n=12$ | `verify_tate.txt` D |
| Local spectral measures | mass 1, moments match to $<10^{-56}$ | `verify_tate.txt` E |
| Finite truncation spectra | all inside $[-2\sqrt p,2\sqrt p]$, edges approach; no outliers | `verify_tate.txt` F |
| Transfer-matrix $|\mu|>2$ | all sampled $\lambda$ outside band | `verify_spectrum.txt` 1 |
| Resolvent boundary values | geometric convergence; density agreement | `verify_spectrum.txt` 2 |

### 5.3 Literature status / what is new here

* The bulk-to-boundary propagator $K_\Delta$ and mass formula are from
  Gubser–Knaute–Parikh–Samberg–Witaszczyk [GKP+17, eqs. (31)–(40)]; the tree
  spherical/Plancherel theory is classical (Macdonald, Harish-Chandra; Kesten for the
  spectral radius).  Our contribution here is a self-contained exact proof of the
  eigenfunction identity, the exact resolvent coefficient $c_\Delta$, and the careful
  alternative-quantisation statement.
* The Tate curve boundary two-point functions (67)–(68) are due to Huang–Jepsen [HJ24]
  (building on Zabrodin [Zab89] and Gubser et al.); the p-adic BTZ geometry is studied in
  Chen–Liu–Hung [CLH21].  Our contribution is an independent method-of-images proof
  directly from the tree resolvent, the general formula valid for all valuations with the
  explicit collision/orbit criterion, and certified exact checks.
* To our knowledge the **spectral theorem for $X_w$** (purely ac band, no eigenvalues,
  gap, resonance), the **local spectral measures/walk generating functions**, the
  **counterexample to naive volume-averaged density of states**, and the **naive
  $\mathbb P^1$ Poincaré divergence** are not explicitly stated in the p-adic AdS/CFT
  papers; they are proved here.  (The graph-theoretic techniques—Schur complement /
  transfer matrix, Plancherel for trees—are standard.)

### 5.4 Explicitly open / not done

1. **Boundary at the fixed points $0,\infty$ and at coincident orbits.**  Theorem 2.4
   excludes $x_1=\gamma_w^n x_2$ (the correlator diverges) and does not treat the fixed
   points $0,\infty$ of $\gamma_w$; a complete boundary CFT on the non-Hausdorff quotient
   $\mathbb P^1(\mathbb Q_p)/\langle\gamma_w\rangle$ requires a prescription for these
   (contact terms / OPE limits).  We have not constructed it.
2. **Compact Bruhat–Tits quotients by uniform lattices.**  For a cocompact torsion-free
   lattice $\Gamma\subset\mathrm{PGL}_2(\mathbb Q_p)$ the quotient $\Gamma\backslash T_p$
   is a finite graph, whose adjacency spectrum is discrete; the p-adic Ramanujan bound
   (eigenvalues in $[-2\sqrt p,2\sqrt p]$) and the Ihara zeta of such graphs are not
   treated here.  Our $X_w$ is the non-compact (cyclic) case; this is exactly why there
   is no discrete KK tower.
3. **Interactions / Witten diagrams.**  Only the free scalar propagator and two-point
   function are proved.  One-loop, three-point, four-point and geodesic Witten diagrams
   on the Tate curve are computed in [HJ24], [Gubser–Parikh 1704.01149]; we did not
   re-derive or certify them.
4. **Gravity/backreaction and p-adic Einstein equations.**  The p-adic BTZ connection of
   [CLH21] and edge-length dynamics are not treated; no p-adic Einstein–Hilbert action is
   analysed here.
5. **Alternative quantisation at $\Delta=1/2$ and contact terms.**  We only indicate the
   logarithmic threshold; a full renormalised boundary action/contact-term classification
   is not done.
6. **Spectral zeta / Newton slopes.**  We did not define a p-adic spectral zeta function
   for $X_w$ (the infinite-volume heat trace diverges; local spectral zeta functions
   $\zeta_{X_w,\ell}(s)=\int \lambda^{-s}d\mu_{X_w,\ell}(\lambda)$ converge for
   $\operatorname{Re}s<3/2$ because the density vanishes like a square root at the band
   edges) nor compute its p-adic Newton polygon.  This is left for the finite-circle
   programme (direction d2) and p-adic $L$-function directions.
7. **Relation to $p$-adic strings / tachyon condensation / adelic products.**  Not treated
   here (other directions d4, d6); the present report is strictly the tree/tree-quotient
   spectral and boundary-correlator side.
8. **Rigorous error bounds for the finite-truncation eigenvalue convergence.**  We prove
   exact inclusion in $[-2\sqrt p,2\sqrt p]$ and give numerical evidence that the
   extremal eigenvalues approach $\pm2\sqrt p$ (Dirichlet boundary); we did not prove a
   rate.  The local spectral-measure convergence $\mu_{X_w,\ell}\Rightarrow\mu_T$ is
   proved exactly (moments converge), but the empirical spectral measures of the naive
   truncations do not converge to $\mu_T$ (Section 3.3 counterexample).

---

## References

* [GKP+17] S. S. Gubser, J. Knaute, S. Parikh, A. Samberg, P. Witaszczyk,
  *$p$-adic AdS/CFT*, Commun. Math. Phys. **352** (2017) 1019–1059,
  arXiv:1605.01061.
* [HJ24] A. Huang, C. B. Jepsen, *Finite Temperature at Finite Places*,
  arXiv:2408.04199, JHEP **03** (2025) 097.
* [CLH21] L. Chen, X. Liu, L.-Y. Hung, *Bending the Bruhat–Tits Tree II: the p-adic BTZ
  Black hole and Local Diffeomorphism on the Bruhat–Tits Tree*, JHEP **09** (2021) 097,
  arXiv:2102.12024.
* [Zab89] A. V. Zabrodin, *Nonarchimedean strings and Bruhat–Tits trees*,
  Commun. Math. Phys. **123** (1989) 463–483.
* [Gubser–Parikh 17] S. S. Gubser, S. Parikh, *Geodesic bulk diagrams on the
  Bruhat–Tits tree*, Phys. Rev. D **96** (2017) 066024, arXiv:1704.01149.
* I. G. Macdonald, *Spherical functions on a group of $p$-adic type*, Publ. Ramanujan
  Inst. **2** (1971); H. Kesten, *Symmetric random walks on groups*, Trans. AMS
  **92** (1959) 336–354.
* Internal dossier: `results/padic_prime_zeta_note.md`,
  `results/kk_findings/primetower_deep_dive/report.md`, and the prime-tower/KK reviews
  cited there.

---

## Appendix: reproduction

From `.ultramath/smxveokvc/m4/`:

```bash
python3 scripts/verify_tree.py      # -> outputs/verify_tree.txt
python3 scripts/verify_tate.py      # -> outputs/verify_tate.txt, outputs/eigs_*.txt
python3 scripts/verify_spectrum.py  # -> outputs/verify_spectrum.txt
```

All outputs are saved under `outputs/`.  The scripts use only standard Python 3 with
`sympy`, `mpmath`, `numpy`, `scipy`.
