# Two-point interaction for the spectral fractional Dirichlet Laplacian on $(0,1)$: Krein boundary triple, parity sectors, and a two-window spectral classification

**Member `m5`, swarm `smy5fptt7`, direction `d9`.**

**Status.** Complete, self-contained proof of the scalar point-interaction model
(Lemma A--E), of the two-point Krein boundary triple, and of the complete
spectral classification of all parity-preserving two-point self-adjoint
extensions, together with explicit critical values for $s=3/4$ and a
deterministic symbolic/numerical verification in `verify.py` (saved output in
`verify_output.txt`, ending in `ALL CHECKS PASSED`).  No literature-priority
claim is made.  Archived inputs, classical tools and new material are separated
in `sources.md`.

---

## 0. Summary

Let $1/2<s<1$ and let $A_s=(-\Delta_D)^s$ be the spectral fractional Dirichlet
Laplacian on $(0,1)$,
$$
e_k(x)=\sqrt2\sin(k\pi x),\qquad
A_s e_k=\mu_k e_k,\qquad
\mu_k=(k\pi)^{2s},\quad k\ge1 .
\tag{0.1}
$$
Put the two symmetric points $x_1=\tfrac14$, $x_2=\tfrac34$ and let
$E_i(u)=u(x_i)$.  On the Pontryagin space
$$
\mathsf H:=L^2(0,1)\oplus\mathbb C^2,\qquad
[(u,a),(v,b)]:=\langle u,v\rangle_{L^2}-\bar a_1b_1-\bar a_2b_2
\tag{0.2}
$$
(negative index $2$), define the densely defined operator
$$
D(S):=\{(u,a_1,a_2):\ E_1(u)=a_1,\ E_2(u)=a_2\},\qquad
S(u,a):=(A_su,0,0).
\tag{0.3}
$$
We prove:

1. **Full two-point Krein boundary triple.**  The Krein adjoint is
   $$
   D(S^\dagger)=\bigl\{\bigl(v_0+\beta_1w_1+\beta_2w_2,\,b\bigr):
   v_0\in D(A_s),\ \beta,b\in\mathbb C^2\bigr\},
   \quad
   S^\dagger(v_0+\textstyle\sum_i\beta_iw_i,b)=(A_sv_0,-\beta),
   \tag{0.4}
   $$
   where $w_i:=\sum_{k\ge1}(e_k(x_i)/\mu_k)e_k\in L^2(0,1)$ represents
   $E_i(u)=\langle w_i,A_su\rangle$ on $D(A_s)$.  With
   $p_i:=E_i(v_0)$ and $d_i:=p_i-b_i$, the boundary form is
   $$
   \Omega(x,y):=[S^\dagger x,y]-[x,S^\dagger y]
   =\sum_{i=1}^2\bigl(\bar d_i\beta_i'-\bar\beta_i d_i'\bigr).
   \tag{0.5}
   $$
   Hence $h:=i\Omega$ is a Hermitian form of signature $(2,2)$ on
   $D(S^\dagger)/D(S)\cong\mathbb C^4$.  All $[\cdot,\cdot]$-self-adjoint
   extensions of $S$ are obtained by choosing a maximal $h$-neutral complex
   $2$-plane $L\subset\mathbb C^4$ and restricting $S^\dagger$ to its inverse
   image.  The full $2\times2$ Weyl matrix on the point coordinates is
   $$
   M_{ij}(z)=E_i\bigl(A_s(A_s-z)^{-1}w_j\bigr)
   =\sum_{k\ge1}\frac{e_k(x_i)e_k(x_j)}{\mu_k-z},
   \qquad
   Q(z):=M(z)-M(0),\quad R(z):=Q(z)+\frac1z I_2 .
   \tag{0.6}
   $$
   It diagonalizes in the parity boundary coordinates
   $c_\pm=(a_1\pm a_2)/\sqrt2$:
   $R(z)=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}
   \operatorname{diag}(R_+(z),R_-(z))\tfrac1{\sqrt2}
   \begin{pmatrix}1&1\\1&-1\end{pmatrix}$.
2. **Parity factorization.**  Reflection $u\mapsto u(1-\cdot)$ decomposes
   $\mathsf H=\mathsf H_+\oplus_\perp\mathsf H_-$, each a Pontryagin space of
   index $1$, and $S=S_+\oplus S_-$, where $S_+$ and $S_-$ are abstract scalar
   point-interaction models with spectral data
   $$
   (\kappa_j^+,\gamma_j^+)=\bigl(((2j+1)\pi)^{2s},\,2\bigr)\quad(j\ge0),
   \qquad
   (\kappa_j^-,\gamma_j^-)=\bigl(((4j+2)\pi)^{2s},\,4\bigr)\quad(j\ge0),
   \tag{0.7}
   $$
   and with the dark modes $e_{4j}$, eigenvalues $((4j)\pi)^{2s}$ ($j\ge1$),
   of positive norm in the minus sector.
3. **Complete spectral classification of all parity-preserving extensions.**
   For every pair $(\theta_+,\theta_-)\in(\mathbb R\cup\{\infty\})^2$ the
   parity-preserving extension
   $S_{\theta_+,\theta_-}:=S^+_{\theta_+}\oplus S^-_{\theta_-}$ is
   $[\cdot,\cdot]$-self-adjoint and has compact resolvent.  Each scalar
   sector has its own Krein collision window
   $(\theta_-^\pm,\theta_c^\pm)$ with explicit series definitions and
   $\theta_-^\pm<0<\theta_c^\pm$.  The number of nonreal conjugate pairs in
   $\mathbb C^+$ of $S_{\theta_+,\theta_-}$ (counted with multiplicity) is
   $$
   N_+(\theta_+)+N_-(\theta_-),\qquad
   N_\pm(\theta):=\mathbf 1_{\{\theta_-^\pm<\theta<\theta_c^\pm\}}\in\{0,1\}.
   \tag{0.8}
   $$
   Thus two nonreal conjugate pairs occur simultaneously, for example, for
   the extension $S_{0,0}$ for every $1/2<s<1$.  At the critical values
   $\theta=\theta_c^\pm,\theta_-^\pm$ the relevant sector produces a double
   real eigenvalue with a Jordan chain of length $2$; all other eigenvalues
   are simple except at these collisions, and every simple real eigenvalue has
   Krein norm sign $\operatorname{sign}R_\pm'(\lambda)$.
   The explicit critical values for $s=3/4$ are listed in §4.

The remainder of the report gives complete proofs.  Lemma A--E in §2 treat an
abstract scalar point-interaction model containing both sectors of (0.7); §1
contains the parity reduction, §3 assembles the two-point boundary triple, and
§4 records the explicit constants and sharpness remarks.

---

## 1. The fractional operator, evaluation vectors and parity reduction

Let $1/2<s<1$.  The functions $e_k(x)=\sqrt2\sin(k\pi x)$ form an orthonormal
basis of $L^2(0,1)$ and $A_s e_k=\mu_k e_k$, $\mu_k=(k\pi)^{2s}$.  For
$u\in D(A_s)$ and $x\in(0,1)$ one has the point evaluation
$$
E_x(u)=u(x)=\sum_{k\ge1} e_k(x)\langle e_k,u\rangle .
\tag{1.1}
$$
Since
$$
\sum_{k\ge1}\frac{|e_k(x)|^2}{\mu_k^2}
\le 2\sum_{k\ge1}\frac{1}{(k\pi)^{4s}}<\infty
\qquad (4s>2),
\tag{1.2}
$$
the vector
$$
w_x:=\sum_{k\ge1}\frac{e_k(x)}{\mu_k}\,e_k
\tag{1.3}
$$
belongs to $L^2(0,1)$ and for $u\in D(A_s)$
$$
\langle w_x,A_su\rangle
=\sum_{k\ge1}\frac{e_k(x)}{\mu_k}\,\mu_k\langle e_k,u\rangle
=E_x(u).
\tag{1.4}
$$
The evaluation functional is bounded with respect to the graph norm of
$A_s$.  Also $w_x\notin D(A_s)$ because
$\sum_k\mu_k^2|e_k(x)/\mu_k|^2=\sum_k|e_k(x)|^2=\infty$.

Let $R$ be the reflection $(Ru)(x)=u(1-x)$.  Since
$Re_k=(-1)^{k+1}e_k$, $A_s$ commutes with $R$.  Set
$$
L^2_+:=L^2_{\rm even\ sine}:=\overline{\operatorname{span}}\{e_k:k\ \text{odd}\},
\qquad
L^2_-:=L^2_{\rm odd\ sine}:=\overline{\operatorname{span}}\{e_k:k\ \text{even}\}.
\tag{1.5}
$$
For $u\in L^2_+$ one has $u(\tfrac34)=u(\tfrac14)$; for $u\in L^2_-$ one has
$u(\tfrac34)=-u(\tfrac14)$.  Write $e_\pm$ for evaluation at $x_1=\tfrac14$
on $L^2_\pm$ and define
$$
F_\pm:=\sqrt2\,e_\pm .
\tag{1.6}
$$
For $u=u_++u_-\in D(A_s)$ (with $u_\pm\in L^2_\pm\cap D(A_s)$),
$$
E_1(u)=e_+(u_+)+e_-(u_-),\qquad
E_2(u)=e_+(u_+)-e_-(u_-).
\tag{1.7}
$$
On the boundary coordinates define the orthogonal change
$$
c_\pm:=\frac{a_1\pm a_2}{\sqrt2}\quad\Longleftrightarrow\quad
a_1=\frac{c_++c_-}{\sqrt2},\quad a_2=\frac{c_+-c_-}{\sqrt2}.
\tag{1.8}
$$
Then
$$
|a_1|^2+|a_2|^2=|c_+|^2+|c_-|^2
\quad\text{and}\quad
E_i(u)=a_i\ (i=1,2)\iff F_\pm(u_\pm)=c_\pm .
\tag{1.9}
$$
Indeed $E_1+E_2=2e_+(u_+)$ and $a_1+a_2=\sqrt2 c_+$ from (1.8) give
$F_+(u_+)=c_+$, and similarly for the minus sign.

Define the scalar model spaces $\mathsf H_\pm:=L^2_\pm\oplus\mathbb C$ with
the indefinite Hermitian forms
$$
[(u_+,c_+),(v_+,d_+)]_+:=\langle u_+,v_+\rangle-\bar c_+d_+,
\quad
[(u_-,c_-),(v_-,d_-)]_-:=\langle u_-,v_-\rangle-\bar c_-d_-,
\tag{1.10}
$$
and the operators
$$
D(S_\pm):=\{(u_\pm,c_\pm)\in (L^2_\pm\cap D(A_s))\oplus\mathbb C:
F_\pm(u_\pm)=c_\pm\},\qquad
S_\pm(u_\pm,c_\pm):=(A_su_\pm,0).
\tag{1.11}
$$
Then $(u,a)\mapsto(u_++u_-,c_+,c_-)$ is an isometric isomorphism
$\mathsf H\cong\mathsf H_+\oplus_\perp\mathsf H_-$ of Pontryagin spaces, and
under it $D(S)=D(S_+)\oplus D(S_-)$, $S=S_+\oplus S_-$.  Each $\mathsf H_\pm$
has negative index $1$.

We now compute the evaluation weights.  For $k$ odd,
$\sin^2(k\pi/4)=1/2$, so $e_k(1/4)^2=2\cdot\frac12=1$.  For $k\equiv2\pmod4$,
$\sin^2(k\pi/4)=1$, so $e_k(1/4)^2=2$.  For $k\equiv0\pmod4$,
$\sin(k\pi/4)=0$.  Therefore
$$
|F_+(e_k)|^2=2\quad(k\ \text{odd}),\qquad
|F_-(e_k)|^2=4\quad(k\equiv2\!\!\pmod4),\qquad
F_-(e_k)=0\quad(k\equiv0\!\!\pmod4).
\tag{1.12}
$$
Multiplying each basis vector by a unimodular scalar (which preserves
$A_s$, orthonormality and the decomposition $L^2=L^2_+\oplus L^2_-$) makes
all nonzero $F_\pm(e_k)$ real and positive; hence the scalar models depend
only on these squared weights.

Thus $S_+$ is the abstract scalar model of §2 with data
$(\kappa_j^+,\gamma_j^+)=(((2j+1)\pi)^{2s},2)$ ($j\ge0$), while
$S_-$ is the orthogonal direct sum of the abstract scalar model with data
$(\kappa_j^-,\gamma_j^-)=(((4j+2)\pi)^{2s},4)$ ($j\ge0$) and of the
self-adjoint multiplication operator $A_s$ on the dark subspace
$\overline{\operatorname{span}}\{e_{4j}:j\ge1\}$.  The dark eigenvalues
$$
\mu_{4j}=((4j)\pi)^{2s},\qquad j\ge1,
\tag{1.13}
$$
have positive Krein norm $[(e_{4j},0),(e_{4j},0)]=1$ and are decoupled from all
boundary conditions.  This proves the factorization claimed in §0.

---

## 2. Abstract scalar point-interaction model

Let $\nu>1$, let $(\kappa_j)_{j\ge0}$ be a strictly increasing sequence with
$\kappa_j\to\infty$, and let $(\gamma_j)_{j\ge0}$ be real weights.  We assume
there are constants $0<c_1\le c_2$, $0<\gamma_*\le\gamma^*<\infty$ such
that
$$
0< \gamma_*\le\gamma_j\le\gamma^*<\infty,\qquad
2\le\gamma_*\le\gamma^*<\infty,\qquad
c_1(j+1)^\nu\le\kappa_j\le c_2(j+1)^\nu\qquad(j\ge0).
\tag{2.0}
$$
(For the two applications in (0.7), $\nu=2s\in(1,2)$ and
$\gamma_j\in\{2,4\}$.)

Let $\mathcal H=\ell^2(\mathbb N_0)$ with orthonormal basis $(e_j)_{j\ge0}$,
let $A e_j=\kappa_j e_j$ with
$D(A)=\{u:\sum_j\kappa_j^2|\langle e_j,u\rangle|^2<\infty\}$,
let $\alpha_j:=\sqrt{\gamma_j}>0$ and put
$$
F(u):=\sum_{j\ge0}\alpha_j\langle e_j,u\rangle,\qquad
w:=\sum_{j\ge0}\frac{\alpha_j}{\kappa_j}e_j\in L^2 .
\tag{2.1}
$$
Then $F(u)=\langle w,Au\rangle$ for $u\in D(A)$, $w\notin D(A)$ (since
$\sum_j\kappa_j^2|\alpha_j/\kappa_j|^2=\sum_j\gamma_j=\infty$), and
$$
m_0:=m(0)=\sum_{j\ge0}\frac{\gamma_j}{\kappa_j}<\infty,
\qquad
\sum_{j\ge0}\frac{\gamma_j}{\kappa_j^2}<\infty
\tag{2.2}
$$
(the first because $\kappa_j\ge c_1(j+1)^\nu$ and $\nu>1$, the second because
$2\nu>2$).  Let $\Pi_1:=\mathcal H\oplus\mathbb C$ with
$[(u,a),(v,b)]:=\langle u,v\rangle-\bar a b$, and define
$$
D(S):=\{(u,a):u\in D(A),\ F(u)=a\},\qquad S(u,a):=(Au,0).
\tag{2.3}
$$

### Lemma A (boundary triple and all self-adjoint extensions)

1. $D(S)$ is dense in $\Pi_1$.  The Krein adjoint is
   $$
   D(S^\dagger)=\{(v_0+\beta w,b):v_0\in D(A),\ \beta,b\in\mathbb C\},
   \qquad S^\dagger(v_0+\beta w,b)=(Av_0,-\beta).
   \tag{2.4}
   $$
   (The representation is unique because $w\notin D(A)$.)
2. With $p:=F(v_0)$ and $d:=p-b$, the boundary form is
   $$
   \Omega(x,y):=[S^\dagger x,y]-[x,S^\dagger y]=\bar d\,\beta'-\bar\beta\,d'.
   \tag{2.5}
   $$
   Hence $h:=i\Omega$ is a Hermitian form of signature $(1,1)$ on
   $D(S^\dagger)/D(S)\cong\mathbb C^2_{(\beta,d)}$.
3. For each $\theta\in\mathbb R\cup\{\infty\}$ define
   $$
   D(S_\theta):=\bigl\{(v_0+\beta w,b)\in D(S^\dagger):
   d=\theta\beta\ \ (\theta\in\mathbb R),\quad \beta=0\ (\theta=\infty)\bigr\},
   \quad S_\theta:=S^\dagger|_{D(S_\theta)}.
   \tag{2.6}
   $$
   Then $S_\theta$ is closed, densely defined and
   $[\cdot,\cdot]$-self-adjoint, and every $[\cdot,\cdot]$-self-adjoint
   extension of $S$ equals a unique $S_\theta$.

**Proof.** (1) Suppose $(f,b)\perp D(S)$ in the metric: for all $u\in D(A)$,
$0=\langle f,u\rangle-\bar b F(u)$.  Put
$$
v_N:=\sum_{j=N}^{2N}\frac{\alpha_j}{\kappa_j}e_j .
$$
Then $F(v_N)=\sum_{j=N}^{2N}\gamma_j/\kappa_j$ while
$\|v_N\|^2=\sum_{j=N}^{2N}\gamma_j/\kappa_j^2$.  Using
$\kappa_j\le c_2(j+1)^\nu$, $\gamma_j\in[\gamma_*,\gamma^*]$,
$$
F(v_N)\ge \frac{\gamma_*}{c_2}\sum_{j=N}^{2N}(j+1)^{-\nu}
\ge c\,N^{1-\nu},
\qquad
\|v_N\|^2\le \frac{\gamma^*}{c_1^2}\sum_{j=N}^{2N}(j+1)^{-2\nu}
\le C\,N^{1-2\nu}.
$$
Hence $F(v_N)/\|v_N\|\ge c' N^{1/2}\to\infty$.  Setting
$u_N:=v_N/F(v_N)$ gives $F(u_N)=1$ and $\|u_N\|\to0$.  If $b\ne0$ then
$|\bar b|=|\langle f,u_N\rangle|\le\|f\|\,\|u_N\|\to0$, contradiction.
Thus $b=0$, then $f\perp D(A)$ and $D(A)$ is dense in $\mathcal H$, so
$f=0$.  This proves density.

For the Krein adjoint, let $y=(v,b)\in\Pi_1$.  It lies in $D(S^\dagger)$ iff
there is $f=(g,d)\in\Pi_1$ with
$$
\langle Au,v\rangle=[(u,F(u)),(g,d)]
=\langle u,g\rangle-\overline{F(u)}\,d
=\langle u,g\rangle-d\langle Au,w\rangle
\qquad\forall u\in D(A),
$$
because $\overline{F(u)}=\overline{\langle w,Au\rangle}=\langle Au,w\rangle$.
Since $A(D(A))=\mathcal H$, this is equivalent to
$v=A^{-1}g-dw$.  Putting $v_0:=A^{-1}g$ and $\beta:=-d$ gives (2.4).  The
converse and closedness are immediate from the same computation; in
particular for $x\in D(S)$ and $y\in D(S^\dagger)$ one has
$[Sx,y]=[x,S^\dagger y]$.  More explicitly, for
$x=(v_0+\beta w,b)$ and $y=(v_0'+\beta'w,b')$,
$$
[S^\dagger x,y]-[x,S^\dagger y]
=\bar p\,\beta'-\bar\beta\,p'+\bar\beta\,b'-\bar b\,\beta',
$$
and substituting $p=d+b$ gives (2.5).

(3) $D(S_\theta)$ is closed and contains $D(S)$; it is dense.  On
$D(S_\theta)$, (2.5) gives
$$
\Omega(x,y)=\bar\theta\,\bar\beta\,\beta'-\bar\beta\,\theta\,\beta'
=(\bar\theta-\theta)\bar\beta\,\beta',
$$
so $S_\theta$ is symmetric for real $\theta$ or $\theta=\infty$.  If
$y\in D(S_\theta^\dagger)\subset D(S^\dagger)$ has boundary coordinates
$(\beta',d')$, then $\Omega(x,y)=0$ for all $x\in D(S_\theta)$ because
$S_\theta$ is symmetric.  Thus $(\beta',d')$ is $h$-orthogonal to the neutral
line $\{d=\theta\beta\}$ (or $\{\beta=0\}$).  In a two-dimensional Hermitian
space of signature $(1,1)$ the orthogonal complement of a maximal isotropic
line is itself, hence $d'=\theta\beta'$ (or $\beta'=0$) and
$y\in D(S_\theta)$.  Thus $S_\theta=S_\theta^\dagger$.

Conversely, if $T=T^\dagger$ extends $S$, then $S\subset T\subset S^\dagger$
and $L_T:=D(T)/D(S)$ is a maximal isotropic subspace of
$(\mathbb C^2,h)$, i.e. a complex line.  Its isotropy condition reads
$(\bar\theta-\theta)\bar\beta\beta'=0$ for a parametrizing slope $\theta$, so
either $\theta\in\mathbb R$ or the line is $\beta=0$.  Maximality plus the
same orthogonal-complement argument gives $T=S_\theta$.  $\square$

### Lemma B (Weyl function, resolvent and eigenvalue equation)

For $z\in\mathbb C\setminus\{0,\kappa_j:j\ge0\}$ put
$$
m(z):=\sum_{j\ge0}\frac{\gamma_j}{\kappa_j-z},\qquad
m_0:=m(0),\qquad
Q(z):=m(z)-m_0=\sum_{j\ge0}\frac{\gamma_jz}{\kappa_j(\kappa_j-z)},
\tag{2.7}
$$
$$
R(z):=Q(z)+\frac1z=\sum_{j\ge0}\frac{\gamma_jz}{\kappa_j(\kappa_j-z)}+\frac1z .
\tag{2.8}
$$
1. $m$ and $Q$ are holomorphic on $\mathbb C\setminus\{\kappa_j\}$ and
   Herglotz: $\operatorname{Im}m(z)>0$, $\operatorname{Im}Q(z)>0$ for
   $\operatorname{Im}z>0$.  The Schur kernel
   $$
   K_Q(z,w):=\frac{Q(z)-\overline{Q(w)}}{z-\bar w}
   =\sum_{j\ge0}\frac{\gamma_j}{(\kappa_j-z)(\kappa_j-\bar w)}
   \tag{2.9}
   $$
   is positive definite on $\mathbb C^+$, and
   $K_Q(z,z)=\sum_j\gamma_j/|\kappa_j-z|^2$.
2. For $\theta\in\mathbb R$, if $z\notin\sigma(A)\cup\{0\}$ and
   $R(z)\ne\theta$, then $z\in\rho(S_\theta)$ with
   $$
   (S_\theta-z)^{-1}(f,g)=(v,b),\qquad
   \begin{aligned}
   e(z)&:=F((A-z)^{-1}f),&
   \beta&:=-\frac{e(z)+g/z}{R(z)-\theta},\\
   v&:=(A-z)^{-1}f+\beta A(A-z)^{-1}w,&
   b&:=-\frac{g+\beta}{z}.
   \end{aligned}
   \tag{2.10}
   $$
   In particular $S_\theta$ has compact resolvent.
3. Eigenvalues of $S_\theta$ ($\theta$ finite real) are exactly the numbers
   $\lambda\in\mathbb C\setminus(\{0\}\cup\{\kappa_j\})$ satisfying
   $$
   R(\lambda)=\theta .
   \tag{2.11}
   $$
   For a solution with $R'(\lambda)\ne0$, the vector
   $$
   x_\lambda:=\bigl(A(A-\lambda)^{-1}w,\,-\tfrac1\lambda\bigr)\in D(S_\theta)
   \tag{2.12}
   $$
   is an eigenvector and
   $$
   [x_\lambda,x_\lambda]=\sum_{j\ge0}\frac{\gamma_j}{(\kappa_j-\lambda)^2}
   -\frac1{\lambda^2}=R'(\lambda).
   \tag{2.13}
   $$
   For $\theta=\infty$, $S_\infty=A\oplus0$ on $D(A)\oplus\mathbb C$, with
   spectrum $\{\kappa_j:j\ge0\}\cup\{0\}$ and eigenvector $(0,1)$ of norm
   $-1$ at eigenvalue $0$.

**Proof.** The Herglotz and Schur-kernel statements follow from
$\operatorname{Im}(\kappa_j-z)^{-1}=\operatorname{Im}z/|\kappa_j-z|^2$ and
the absolutely convergent double sum in (2.9) (justified by
$\sum\gamma/\kappa^2<\infty$).  For (2.10), set
$v_0:=(A-z)^{-1}f+\beta z(A-z)^{-1}w\in D(A)$ and
$v=v_0+\beta w$.  Then $(A-z)v_0=f+z\beta w$, so
$Av_0-zv=f$, and $-\beta-zb=g$.  Moreover
$$
F((A-z)^{-1}w)=\sum_{j\ge0}\frac{\gamma_j}{\kappa_j(\kappa_j-z)}=:\Phi(z),
\qquad z\Phi(z)=Q(z),
$$
while $F(v_0)=e(z)+\beta z\Phi(z)=e(z)+\beta Q(z)$.  Therefore
$$
F(v_0)-b=e(z)+\beta Q(z)+\frac{g+\beta}{z}
=\left(e(z)+\frac gz\right)+\beta R(z)=\theta\beta
$$
by the defining choice of $\beta$.  Hence $(v,b)\in D(S_\theta)$ and
$(S_\theta-z)(v,b)=(f,g)$; uniqueness is forced by the same equations, and
the map is bounded, so $z\in\rho(S_\theta)$.  Compactness of resolvent follows
from (2.10) because $S_\theta$ is a finite-rank resolvent perturbation of
$A\oplus(-1/z)$.

For (2.11), an eigenvector $(v_0+\beta w,b)$ satisfies
$Av_0=\lambda(v_0+\beta w)$, $-\beta=\lambda b$,
$F(v_0)-b=\theta\beta$.  If $\beta=0$ and $\lambda\ne0$, then $b=0$ and
$v_0$ is an eigenvector of $A$, but $F(v_0)=0$ is impossible because
$F(e_j)=\alpha_j\ne0$.  If $\beta=0$, $\lambda=0$ gives $v_0=0,b=0$.  If
$\beta\ne0$, then $\lambda\ne0$ and $v_0=\lambda\beta(A-\lambda)^{-1}w$;
since $F((A-\lambda)^{-1}w)=\Phi(\lambda)=Q(\lambda)/\lambda$, we get
$F(v_0)=\beta Q(\lambda)$ and $F(v_0)-b=\beta(Q(\lambda)+1/\lambda)
=\beta R(\lambda)$, hence (2.11).  Conversely these choices construct an
eigenvector.  For $\beta=1$ one obtains (2.12) and (2.13) from
$\|A(A-\lambda)^{-1}w\|^2=\sum_j\gamma_j/(\kappa_j-\lambda)^2$.  $\square$

### Lemma C (real critical points and monotonicity)

On $\mathbb R\setminus(\{0\}\cup\{\kappa_j:j\ge0\})$,
$$
R'(x)=\sum_{j\ge0}\frac{\gamma_j}{(\kappa_j-x)^2}-\frac1{x^2}.
\tag{2.14}
$$
1. There is a unique $\lambda_c\in(0,\kappa_0)$ with $R'(\lambda_c)=0$; it
   is a strict minimum, $\theta_c:=R(\lambda_c)>0$, and
   $R''(\lambda_c)>0$.
2. There is a unique $\lambda_-<0$ with $R'(\lambda_-)=0$; writing
   $\lambda_-=-t_-$, $t_->0$ is the unique solution of
   $$
   t^2\sum_{j\ge0}\frac{\gamma_j}{(\kappa_j+t)^2}=1 .
   \tag{2.15}
   $$
   It is a strict maximum, $\theta_-:=R(\lambda_-)<0$,
   $\theta_->-m_0$, and $R''(\lambda_-)<0$.
3. $R'(x)>0$ on every gap $(\kappa_j,\kappa_{j+1})$, $j\ge0$; on
   $(-\infty,0)$, $R'>0$ on $(-\infty,\lambda_-)$ and $R'<0$ on
   $(\lambda_-,0)$; on $(0,\kappa_0)$, $R'<0$ on $(0,\lambda_c)$ and
   $R'>0$ on $(\lambda_c,\kappa_0)$.
4. Consequently:
   - $R$ maps each gap $(\kappa_j,\kappa_{j+1})$ strictly increasingly onto
     $\mathbb R$;
   - on $(0,\kappa_0)$: $R$ decreases from $+\infty$ to $\theta_c$ on
     $(0,\lambda_c)$ and increases from $\theta_c$ to $+\infty$ on
     $(\lambda_c,\kappa_0)$;
   - on $(-\infty,0)$: $R$ increases from $-m_0$ to $\theta_-$ on
     $(-\infty,\lambda_-)$ and decreases from $\theta_-$ to $-\infty$ on
     $(\lambda_-,0)$.

**Proof.** On $(0,\kappa_0)$,
$R''(x)=\sum_j2\gamma_j/(\kappa_j-x)^3+2/x^3>0$, and (2.14) gives
$R'(0+)=-\infty$, $R'(\kappa_0-)=+\infty$, so there is a unique zero
$\lambda_c$, a strict minimum.  The terms of $Q(x)$ and $1/x$ are positive
there, hence $\theta_c>0$.

For a gap $(\kappa_j,\kappa_{j+1})$, write $x=\kappa_j+td$ with
$d=\kappa_{j+1}-\kappa_j$ and $t\in(0,1)$.  Keeping only the two adjacent
terms in (2.14) and using $\gamma_j,\gamma_{j+1}\ge2$,
$$
x^2R'(x)+1=x^2\sum_{i\ge0}\frac{\gamma_i}{(\kappa_i-x)^2}
\ge t^2\left(\frac{\gamma_j}{t^2}
+\frac{\gamma_{j+1}}{(1-t)^2}\right)
\ge \gamma_j+\gamma_{j+1}\frac{t^2}{(1-t)^2}>2>1.
$$
For $x=-t$, $t>0$, put $g(t):=t^2\sum_j\gamma_j/(\kappa_j+t)^2$.  Each
summand $\gamma_j(t/(\kappa_j+t))^2$ is strictly increasing in $t>0$,
$g(0)=0$, and $g(t)\to\infty$ as $t\to\infty$ since for all $\kappa_j\le t$
one has each summand $\ge\gamma_j/4\ge1/2$ and there are infinitely many such
$j$.  Thus (2.15) has a unique solution $t_->0$, and
$R'(-t)=(g(t)-1)/t^2$ gives the sign statements.  Since all terms of $Q(x)$
and $1/x$ are negative for $x<0$, $\theta_-<0$.  Moreover, with
$f(t):=R(-t)+m_0$,
$f'(t)=(1-g(t))/t^2$ and $f(t)\to0$ as $t\to\infty$, so
$f(t)=\int_t^\infty(g(s)-1)/s^2\,ds>0$ at $t=t_-$; hence
$\theta_->-m_0$.

For $R''(\lambda_-)$, write $x_j:=t_-/(\kappa_j+t_-)\in(0,1)$.  Then
$\sum_j\gamma_jx_j^2=1$ and
$$
R''(-t_-)=\sum_{j\ge0}\frac{2\gamma_j}{(\kappa_j+t_-)^3}-\frac2{t_-^3}
=\frac2{t_-^3}\left(\sum_{j\ge0}\gamma_jx_j^3-1\right)<0,
$$
because $x_j^3<x_j^2$ and $\gamma_j>0$.  The limits at the poles
($R(x)\sim\gamma_j/(\kappa_j-x)$ near $\kappa_j$, $R(x)\sim1/x$ near $0$)
and $R(x)\to-m_0$ as $x\to-\infty$ (from (2.8) and
$\sum\gamma_j/\kappa_j=m_0$) give the monotonicity ranges in (4).  $\square$

### Lemma D (nonreal zeros of $R-\theta$)

Let $\theta\in\mathbb R$.

1. For every $z\in\mathbb C^+$ with $R(z)=\theta$,
   $$
   \sum_{j\ge0}\frac{\gamma_j}{|\kappa_j-z|^2}=\frac1{|z|^2},
   \qquad
   \theta+m_0=\sum_{j\ge0}\frac{\gamma_j\kappa_j}{|\kappa_j-z|^2}>0 .
   \tag{2.16}
   $$
   In particular there is no such zero if $\theta\le-m_0$.
2. The equation $R(z)=\theta$ has at most one zero in $\mathbb C^+$, counted
   with multiplicity; every zero in $\mathbb C^+$ is simple.
3. The level set $\{z\in\mathbb C^+:\operatorname{Im}R(z)=0\}$ is bounded.
4. The number
   $N(\theta):=\#\{z\in\mathbb C^+ : R(z)=\theta\}$ (multiplicity) is
   constant on every open interval not containing $\theta_-$ or $\theta_c$.
5. $N(\theta)=1$ for $\theta_-<\theta<\theta_c$ and $N(\theta)=0$ for
   $\theta\notin(\theta_-,\theta_c)$.

**Proof.** (1) Write $z=u+iv$, $v>0$.  Taking imaginary parts of
$R(z)=Q(z)+1/z=\theta$ gives
$0=v\bigl(\sum_j\gamma_j/|\kappa_j-z|^2-1/|z|^2\bigr)$, proving the first
identity.  Taking real parts of $R(z)+m_0=m(z)+1/z=\theta+m_0$ and using it,
$$
\theta+m_0=\sum_{j\ge0}\frac{\gamma_j(\kappa_j-u)}{|\kappa_j-z|^2}
+\frac{u}{|z|^2}
=\sum_{j\ge0}\frac{\gamma_j\kappa_j}{|\kappa_j-z|^2}>0 .
$$

(2) If $z,w\in\mathbb C^+$ both satisfy $R=\theta$, then
$Q(z)-\overline{Q(w)}=1/\bar w-1/z=(z-\bar w)/(z\bar w)$, so
$K_Q(z,w)=1/(z\bar w)$.  By (2.9), $K_Q(z,z)=1/|z|^2$ and
$K_Q(w,w)=1/|w|^2$; hence
$|K_Q(z,w)|^2=K_Q(z,z)K_Q(w,w)$, equality in Cauchy--Schwarz for the
positive kernel.  In the presentation (2.9) equality means the vectors
$(\sqrt{\gamma_j}/(\kappa_j-z))_j$ and $(\sqrt{\gamma_j}/(\kappa_j-w))_j$
are proportional: $1/(\kappa_j-z)=c/(\kappa_j-w)$ for all $j$.  Since
$\gamma_j>0$ and the $\kappa_j$ are infinitely many distinct numbers, this
forces $c=1$ and $z=w$.  If a zero had multiplicity $m\ge2$, Rouché's theorem
applied to $R-(\theta+\varepsilon)$ for small generic real $\varepsilon$
would give $m\ge2$ distinct zeros in $\mathbb C^+$ near it, contradiction;
hence simple.

(3) For $z\in\mathbb C^+$ with $\operatorname{Im}R(z)=0$, (2.16) holds.  Set
$r=|z|$ and let $M(r)$ be the least $j$ with $\kappa_j>2r$.  From
$\kappa_j\ge c_1(j+1)^\nu$, $M(r)=O(r^{1/\nu})$, while from
$\kappa_j\le c_2(j+1)^\nu$ and $\gamma_j\ge\gamma_*$,
$$
r^2\sum_{j\ge M(r)}\frac{\gamma_j}{|\kappa_j-z|^2}
\ge r^2\sum_{\kappa_j>2r}\frac{\gamma_j}{(\kappa_j+r)^2}
\ge \frac{4\gamma_* r^2}{9c_2^2}\sum_{j\ge M(r)}\frac1{(j+1)^{2\nu}}
\ge C r^2M(r)^{1-2\nu}
\ge c\,r^{2+(1-2\nu)/\nu}=c\,r^{1/\nu}\to\infty,
$$
contradicting (2.16).  Hence no such $z$ with $r$ large exists.

(4) If $\theta_0$ is not critical, zeros of $R-\theta$ cannot accumulate at
infinity by (3).  A nonreal zero can leave $\mathbb C^+$ as $\theta$ varies
only by converging to a real zero $x$ of $R(x)=\theta_0$.  If
$R'(x)\ne0$, the implicit function theorem gives a unique local holomorphic
solution near $x$, and because $R$ is real on the real line and $\theta$ is
real, that local inverse branch is real; so nonreal zeros cannot cross the
real axis at regular real points.  The only real critical points are
$\lambda_\pm$ (Lemma C), whose critical values are $\theta_\pm$.  Thus for
$\theta_0\notin\{\theta_-,\theta_c\}$ all zeros stay simple, away from the
real axis and bounded; the argument principle gives local constancy of
$N(\theta)$.

(5) By (4), $N$ is constant on the three intervals
$(-\infty,\theta_-)$, $(\theta_-,\theta_c)$ and $(\theta_c,\infty)$.  We
show $N=0$ for large $|\theta|$, hence on the two outer intervals.  Since any
zero lies in a fixed compact set (by (3)), a sequence of zeros with
$|\theta_n|\to\infty$ would have a subsequence converging to a point of
$\overline{\mathbb C^+}$; it cannot converge into $\mathbb C^+$ because $R$
is finite there while $R(z_n)=\theta_n\to\infty$, so it converges to a pole
$p\in\{0,\kappa_j\}$.  Near a pole $p$, write
$R(\zeta)=c_p/(\zeta-p)+H_p(\zeta)$ with $c_p\in\mathbb R\setminus\{0\}$
and $H_p$ holomorphic in a fixed disk around $p$.  On a small circle
$|\zeta-p|=\rho$, for large $|\theta|$ the function
$c_p/(\zeta-p)-\theta$ dominates $H_p$, so Rouché gives exactly one zero of
$R-\theta$ in the disk; it is the only zero and, by conjugation symmetry and
reality on $\mathbb R$, must be real.  Covering the finitely many poles in
the compact set by disjoint such disks gives $N(\theta)=0$ for large
$|\theta|$.

At $\theta_c$, $R-\theta_c$ has a double zero at $\lambda_c$ with
$R''(\lambda_c)>0$ and no other zero in a small disk.  For
$\theta<\theta_c$ sufficiently close to $\theta_c$ (and $\theta>\theta_-$),
Rouché shows exactly two zeros of $R-\theta$ in that disk; by Lemma C, there
are no real zeros of $R=\theta$ near $\lambda_c$ (indeed no real zeros in
$(0,\kappa_0)$ for $\theta<\theta_c$), so the two zeros are a nonreal
conjugate pair; exactly one lies in $\mathbb C^+$.  By (2), it is the only
zero in $\mathbb C^+$, so $N(\theta)=1$ near $\theta_c^-$.  Constancy on
$(\theta_-,\theta_c)$ yields $N=1$ throughout that interval.  At
$\theta=\theta_c$ there is no nonreal zero (any such simple zero would
persist for a small increase of $\theta$ into $(\theta_c,\infty)$, where
$N=0$).  Similarly near $\theta_-$, the maximum with $R''(\lambda_-)<0$
gives two nonreal zeros for $\theta>\theta_-$ close (so $N=1$ inside the
window) and two real roots for $\theta<\theta_-$ close (so $N=0$ below); at
$\theta=\theta_-$ there is no nonreal zero by persistence downward.  This
proves (5).  $\square$

### Lemma E (scalar spectral theorem)

For $\theta\in\mathbb R$:

1. $S_\theta$ is closed, densely defined, $[\cdot,\cdot]$-self-adjoint and
   has compact resolvent; its spectrum is discrete.
2. $S_\theta$ has exactly one pair of nonreal conjugate eigenvalues in
   $\mathbb C^+$ (counted with multiplicity) iff
   $\theta\in(\theta_-,\theta_c)$; otherwise all eigenvalues are real.
3. For $\theta\notin\{\theta_-,\theta_c\}$ the eigenvalues are simple and
   consist of:
   - one simple real root of $R(\lambda)=\theta$ in each gap
     $(\kappa_j,\kappa_{j+1})$, $j\ge0$ (all of positive Krein norm
     $R'(\lambda)>0$);
   - if $\theta>\theta_c$: two additional simple real roots in
     $(0,\kappa_0)$, one in $(0,\lambda_c)$ with $R'<0$ (negative norm) and
     one in $(\lambda_c,\kappa_0)$ with $R'>0$;
   - if $\theta_-<\theta<\theta_c$: no additional real roots in
     $(-\infty,\kappa_0)$;
   - if $-m_0<\theta<\theta_-$: one simple root in $(\lambda_-,0)$ with
     $R'<0$ and one simple root in $(-\infty,\lambda_-)$ with $R'>0$;
   - if $\theta\le -m_0$ and $\theta<\theta_-$: one simple root in
     $(\lambda_-,0)$ with $R'<0$ and no root in $(-\infty,\lambda_-)$;
   - if $\theta=\theta_c$: the double eigenvalue $\lambda_c$ with a Jordan
     chain of length $2$, no other roots in $(0,\kappa_0)$;
   - if $\theta=\theta_-$: the double eigenvalue $\lambda_-$ with a Jordan
     chain of length $2$, no other roots in $(-\infty,0)$.
4. At $\theta=\theta_c$ (respectively $\theta_-$),
   $$
   x_c:=\bigl(A(A-\lambda_c)^{-1}w,-\lambda_c^{-1}\bigr),\qquad
   y_c:=\bigl((A-\lambda_c)^{-1}A(A-\lambda_c)^{-1}w,\lambda_c^{-2}\bigr)
   \tag{2.17}
   $$
   (and the analogous formulas at $\lambda_-$) satisfy
   $S_{\theta_c}x_c=\lambda_cx_c$,
   $(S_{\theta_c}-\lambda_c)y_c=x_c$ and
   $[x_c,x_c]=R'(\lambda_c)=0$.
5. Every simple real eigenvalue $\lambda$ has Krein norm
   $[x_\lambda,x_\lambda]=R'(\lambda)$; hence its sign is the sign of
   $R'(\lambda)$.  The unique negative square of the ambient Pontryagin space
   $\Pi_1$ is carried by a real eigenvector exactly when
   $\theta\notin[\theta_-,\theta_c]$: for $\theta>\theta_c$ by the root in
   $(0,\lambda_c)$, for $\theta<\theta_-$ by the root in $(\lambda_-,0)$;
   inside the window there is no negative-norm real eigenvalue and the
   negative direction lies in the real two-plane spanned by the nonreal pair.

**Proof.** Parts 1 and 2 follow from Lemmas B and D and the compact resolvent
in (2.10).  Part 3 collects the ranges of Lemma C and the simplicity/nonreal
count of Lemma D; note that $R$ is a strictly monotone bijection on each gap
and on the listed subintervals, so roots are unique there.  For part 4, using
$F(V_c)=\sum_j\gamma_j/(\kappa_j-\lambda_c)^2=Q'(\lambda_c)=1/\lambda_c^2$
from $R'(\lambda_c)=0$, the boundary condition
$F(V_c)-\lambda_c^{-2}=0$ shows $y_c\in D(S_{\theta_c})$, and the two
algebraic identities follow by applying $S^\dagger$.  Part 5 is (2.13) and
Lemma C; for the nonreal pair, let $x=p+iq$ be an eigenvector at
$z\in\mathbb C^+$ with real $p,q$; since $[x,x]=0$ one has
$[p,p]+[q,q]=0$, and $[p,p],[p,q]$ cannot both vanish (otherwise the
complex two-plane $\operatorname{span}\{x,\bar x\}$ would be totally
isotropic, impossible in $\Pi_1$), so the real Gram determinant
$[p,p][q,q]-[p,q]^2<0$ and the real two-plane has signature $(1,1)$.  $\square$

---

## 3. Full two-point boundary triple and the explicit Weyl matrix

We return to $\mathsf H=L^2(0,1)\oplus\mathbb C^2$ with metric (0.2) and the
operator $S$ of (0.3).  Let $w_i:=w_{x_i}$ be the evaluation vectors (1.3) at
$x_1=\tfrac14$, $x_2=\tfrac34$.  Since $S\cong S_+\oplus S_-$ and each
scalar model satisfies Lemma A, $D(S)$ is dense in $\mathsf H$.  A direct
computation (identical to the proof of Lemma A with two evaluation
functionals) gives
$$
D(S^\dagger)=\{(v_0+\beta_1w_1+\beta_2w_2,b):
v_0\in D(A_s),\ \beta,b\in\mathbb C^2\},
\tag{3.1}
$$
with $S^\dagger(v_0+\sum_i\beta_iw_i,b)=(A_sv_0,-\beta)$; the representation
is unique because $w_1,w_2$ are linearly independent modulo $D(A_s)$ (their
odd/even sine components are nonzero and disjoint).  With
$p_i:=E_i(v_0)$ and $d_i:=p_i-b_i$, the boundary form is
$$
\Omega(x,y)=\sum_{i=1}^2(\bar p_i\beta_i'-\bar\beta_i p_i'
+\bar\beta_i b_i'-\bar b_i\beta_i')
=\sum_{i=1}^2(\bar d_i\beta_i'-\bar\beta_i d_i'),
\tag{3.2}
$$
so $h=i\Omega$ has signature $(2,2)$ on $D(S^\dagger)/D(S)\cong\mathbb C^4$.

**Theorem 1 (two-point boundary triple).**
(a) The operator $S$ has a complete Krein-space boundary triple with boundary
space $(\mathbb C^4,h)$ of signature $(2,2)$; every
$[\cdot,\cdot]$-self-adjoint extension of $S$ is obtained as in Lemma A(3)
from a maximal $h$-neutral complex $2$-plane $L\subset\mathbb C^4$.
(b) With $M,Q,R$ given by (0.6), for every Hermitian $2\times2$ matrix
$\Theta$, the boundary condition $d=\Theta\beta$ defines a
$[\cdot,\cdot]$-self-adjoint extension $S_\Theta$ of $S$; its eigenvalues away
from the dark modes are the zeros of
$\det(R(z)-\Theta)=0$ (with eigenvector determined by choosing a nonzero
$\beta\in\ker(R(z)-\Theta)$).
(c) The parity-invariant maximal neutral planes are exactly the products
$L=L_+\oplus L_-$ of one maximal neutral line in each scalar boundary plane
of signature $(1,1)$.  They are parametrized by
$(\theta_+,\theta_-)\in(\mathbb R\cup\{\infty\})^2$ and yield
$S_{\theta_+,\theta_-}=S_{\theta_+}^+\oplus S_{\theta_-}^-$.

**Proof.** (a) is the two-coordinate version of the proof of Lemma A; the
only new point is the dimension count: $D(S^\dagger)/D(S)\cong\mathbb C^4$
with coordinates $(\beta,d)$, $h=i\Omega$ has matrix
$\begin{pmatrix}0&-iI_2\\ iI_2&0\end{pmatrix}$ of eigenvalues $\pm1$ each
with multiplicity $2$; maximal isotropy and the orthogonal-complement
argument give the bijection with self-adjoint extensions.  For (b), if
$d=\Theta\beta$ with $\Theta=\Theta^*$ then
$\Omega(x,y)=\beta^*\Theta^*\beta'-\beta^*\Theta\beta'=0$, so the extension
is symmetric; self-adjointness follows from the same argument as Lemma A(3).
For an eigenvector with boundary coefficient $\beta$, the eigenvalue
equations give $v_0=\lambda(A_s-\lambda)^{-1}\sum_j\beta_jw_j$ and
$p_i=E_i(v_0)=\sum_j\bigl(E_i(A_s(A_s-\lambda)^{-1}w_j)
-\langle w_i,w_j\rangle\bigr)\beta_j
=\sum_jQ_{ij}(\lambda)\beta_j$ (here
$\langle w_i,w_j\rangle=M_{ij}(0)$), hence
$d=p-\lambda^{-1}\beta=(Q(\lambda)+\lambda^{-1}I_2)\beta=R(\lambda)\beta$;
so $d=\Theta\beta$ is $(R(\lambda)-\Theta)\beta=0$.
Part (c) follows from the orthogonal decomposition
$\mathsf H=\mathsf H_+\oplus\mathsf H_-$: if $L$ is invariant under the
parity involution it decomposes as $L_+\oplus L_-$, and maximality forces each
summand to be a maximal neutral line in its $2$-dimensional signature $(1,1)$
boundary plane.  By Lemma A(3) these are exactly the lines
$\{d_\pm=\theta_\pm\beta_\pm\}$ with $\theta_\pm\in\mathbb R$ or
$\{\beta_\pm=0\}$ ($\theta_\pm=\infty$).  The direct-sum self-adjointness
then follows from Lemma A(3).  $\square$

**Diagonalization of $R$.**  Let $O:=\frac1{\sqrt2}
\begin{pmatrix}1&1\\1&-1\end{pmatrix}$.  For $i\ne j$, using the parity
signs $e_k(3/4)=(-1)^{k+1}e_k(1/4)$ one checks
$$
M_{11}(z)=M_{22}(z)=\frac12\bigl(m_+(z)+m_-(z)\bigr),\qquad
M_{12}(z)=M_{21}(z)=\frac12\bigl(m_+(z)-m_-(z)\bigr),
\tag{3.3}
$$
where $m_\pm$ are the scalar functions (2.7) for the two data sets (0.7).
Hence $M=O\operatorname{diag}(m_+,m_-)O$ and, since $O^2=I_2$,
$$
Q=O\operatorname{diag}(Q_+,Q_-)O,\qquad
R=O\operatorname{diag}(R_+,R_-)O .
\tag{3.4}
$$
Thus in the parity boundary coordinates $\beta_\pm=(O\beta)_\pm$,
$d_\pm=(Od)_\pm$, the boundary condition of Theorem 1(c) is simply
$d_+=\theta_+\beta_+$, $d_-=\theta_-\beta_-$, and all statements reduce to
the two scalar models of §2.  This proves (0.6) and (3.4).

---

## 4. The two-point parity-preserving spectral theorem and explicit constants

For the two data sets (0.7), define
$$
\begin{aligned}
m_+(z)&=\sum_{j=0}^{\infty}\frac{2}{((2j+1)\pi)^{2s}-z},
&
m_0^+&=\sum_{j=0}^{\infty}\frac{2}{((2j+1)\pi)^{2s}}
=\frac{2\,\zeta(2s)}{\pi^{2s}}\bigl(1-2^{-2s}\bigr),\\
m_-(z)&=\sum_{j=0}^{\infty}\frac{4}{((4j+2)\pi)^{2s}-z},
&
m_0^-&=\sum_{j=0}^{\infty}\frac{4}{((4j+2)\pi)^{2s}}
=2^{1-2s}m_0^+ .
\end{aligned}
\tag{4.1}
$$
Put $Q_\pm=m_\pm-m_0^\pm$ and
$R_\pm(z)=Q_\pm(z)+1/z$.  Both data sets satisfy the hypotheses of §2
(with $\nu=2s\in(1,2)$ and $\gamma_j=2$ or $4$), so Lemmas A--E apply and
yield unique critical points and critical values
$$
\lambda_c^\pm\in(0,\kappa_0^\pm),\quad
\theta_c^\pm=R_\pm(\lambda_c^\pm)>0,
\qquad
\lambda_-^\pm<0,\quad
\theta_-^\pm=R_\pm(\lambda_-^\pm)<0,
\quad \theta_-^\pm>-m_0^\pm .
\tag{4.2}
$$
Here $\kappa_0^+=\pi^{2s}$ and $\kappa_0^-=(2\pi)^{2s}$.

**Theorem 2 (two-point parity-preserving extensions).**
Let $1/2<s<1$ and $(\theta_+,\theta_-)\in(\mathbb R\cup\{\infty\})^2$.
Then $S_{\theta_+,\theta_-}:=S_{\theta_+}^+\oplus S_{\theta_-}^-$ is a
closed, densely defined $[\cdot,\cdot]$-self-adjoint extension of the
two-point minimal operator $S$ (0.3), with compact resolvent.  Its spectrum
consists of:

1. the dark modes $\mu_{4j}=((4j)\pi)^{2s}$, $j\ge1$, each simple with
   positive Krein norm $1$;
2. for each choice of sign $\pm$, the spectrum of the scalar sector
   $S_{\theta_\pm}^\pm$ described in Lemma E (with data
   $(\kappa_j^\pm,\gamma_j^\pm)$ and functions $R_\pm$):
   simple real roots of $R_\pm(\lambda)=\theta_\pm$ in every gap plus the
   possible extra roots in $(-\infty,\kappa_0^\pm)$ according to
   Lemma E(3) (with $\lambda_c^\pm,\lambda_-^\pm,\theta_c^\pm,\theta_-^\pm$);
   at $\theta_\pm=\theta_c^\pm$ or $\theta_-^\pm$ the corresponding double
   Jordan block (length $2$);
   and a nonreal conjugate pair iff
   $\theta_\pm\in(\theta_-^\pm,\theta_c^\pm)$.

In particular the number of nonreal conjugate pairs in $\mathbb C^+$ counted
with multiplicity is
$$
\#\sigma_{\rm nr}(S_{\theta_+,\theta_-})
=\mathbf 1_{\{\theta_-^+<\theta_+<\theta_c^+\}}
+\mathbf 1_{\{\theta_-^-<\theta_-<\theta_c^-\}},
\tag{4.3}
$$
so it can be $0$, $1$ or $2$.  For every $1/2<s<1$ one has
$\theta_-^\pm<0<\theta_c^\pm$; hence the extension with
$\theta_+=\theta_-=0$ has exactly two nonreal conjugate pairs in
$\mathbb C^+$ (one from each sector) and all remaining eigenvalues real.
The unique negative square of each scalar Pontryagin sector is accounted for
as in Lemma E(5); the total Pontryagin index of $\mathsf H$ is $2$.

**Explicit values at $s=3/4$.**  Using (4.1) and solving the monotone
equations of Lemma C numerically to high precision gives
$$
\begin{array}{c|c|c}
 & + & -\\ \hline
m_0 & 0.606559522936\ldots & 0.428902351862\ldots\\
\kappa_0 & 5.568327996832\ldots & 15.749609945722\ldots\\
\lambda_c & 2.292770253031\ldots & 5.205307088858\ldots\\
\theta_c & 0.695755387619\ldots & 0.322075639907\ldots\\
\lambda_- & -9.636989535238\ldots & -13.844488781012\ldots\\
\theta_- & -0.356936905656\ldots & -0.201233598647\ldots
\end{array}
\tag{4.4}
$$
The $+$ row coincides with the archived single-point model at $x_0=1/2$
(consistency check, not claimed as new); the $-$ row is new and gives
$\theta_-^-=-0.20123\ldots<0<0.32207\ldots=\theta_c^-$.  For $s=0.6$ and
$s=0.9$ the corresponding numerical values are produced and checked in
`verify.py`.  As an explicit witness of the two-pair phenomenon, at
$s=3/4$ and $\theta_+=\theta_-=0$ the two nonreal zeros in $\mathbb C^+$
of $R_+$ and $R_-$ are numerically
$$
z_+=1.2861343206+3.6526534192\,i+\ldots,\qquad
z_-=1.8059055945+7.4958147836\,i+\ldots,
\tag{4.5}
$$
with residuals below $10^{-39}$ in `verify.py`; the pairs
$\{z_+,\overline{z_+}\}$ and $\{z_-,\overline{z_-}\}$ are the two nonreal
conjugate pairs of $S_{0,0}$.

**Proof of Theorem 2.**  The parity-preserving extension is the direct sum
of two scalar self-adjoint extensions by Theorem 1(c); hence self-adjointness
and compact resolvent follow from Lemma E(1).  Since the direct sum is
orthogonal and invariant, its spectrum is the union of the two sector
spectra and of the dark eigenvalues; the scalar descriptions are Lemma E(2)--
(5).  The dark modes have norm $1$ because $e_{4j}$ is a unit vector with
zero boundary coordinate.  The statement $\theta_-^\pm<0<\theta_c^\pm$
follows from Lemma C (strict signs) and from $m_0^\pm>0$; hence $0$ lies in
both windows and Lemma D gives one nonreal pair per sector for
$\theta_\pm=0$.  $\square$

### Sharpness and new phenomena

- The single-point model of archived Krein I m2 has at most one nonreal
  conjugate pair, because its boundary quotient has signature $(1,1)$ and
  its window is one interval $(\theta_-,\theta_c)$.  The two-point model has
  two independent windows: (4.3) is a sum of two indicator functions.
  Choosing $\theta_+=0,\theta_-=0$ realizes the maximal count $2$ for every
  $s\in(1/2,1)$; choosing one parameter inside and the other outside a
  window realizes $1$; choosing both outside realizes $0$.
- At $\theta_\pm=\theta_c^\pm$ (respectively $\theta_-^\pm$) the sector has a
  size-two Jordan chain at $\lambda_c^\pm$ (respectively $\lambda_-^\pm$),
  while the other sector remains free to be in any of its three regimes.
  This gives simultaneous/non-simultaneous Krein collisions controlled by
  two real parameters.
- The boundary space is genuinely larger: signature $(2,2)$ vs $(1,1)$;
  the parity-invariant extensions are the product neutral planes, while
  entangled maximal neutral planes also exist (not spectrally classified
  here; see Scope).

---

## 5. Scope, limitations, and relation to archived work

**What is proved.**  Complete boundary triple for the minimal operator with
two symmetric point evaluations for the spectral fractional Dirichlet
Laplacian on $(0,1)$, for $1/2<s<1$; explicit $2\times2$ Weyl matrix and its
parity diagonalization; complete spectral classification of all
parity-preserving self-adjoint extensions, including critical points,
Krein-signature rule, Jordan chains and exact count of nonreal conjugate
pairs; explicit critical constants at $s=3/4$.

**What is not claimed.**
1. Only the symmetric point pair $x_1=1/4,x_2=3/4$ is treated.  The parity
   reduction uses $x_2=1-x_1$; non-symmetric pairs are not covered.
2. Only the spectral (functional-calculus) fractional Dirichlet Laplacian is
   treated, not restricted fractional Laplacians, Caputo/Riemann--Liouville
   operators, or other boundary conditions.
3. For a general (entangled) maximal $h$-neutral plane in $\mathbb C^4$ we
   prove self-adjointness and the abstract parametrization, but we do not give
   an explicit root classification/nonreal count for the coupled
   $2\times2$ generalized Nevanlinna determinant
   $\det(R(z)-\Theta)=0$ beyond the parity-preserving (diagonal in parity
   coordinates) subclass.  The explicit Weyl matrix $R$ is provided for that
   problem.
4. No claim about $s\le1/2$ or $s\ge1$ (at $s=1/2$ the series for $m_0$ and
   the evaluation representation need modified assumptions).  No claim about
   continuum limits, interacting fields, physical ghosts or reflection
   positivity.
5. The numerical critical values are rounded; rigorous statements define
   them as the unique roots of the explicit monotone equations (2.14)--(2.15)
   and the series (4.1).  Verification is corroborative; the analytic proofs
   are in §2--§4.

**Relation to archived work.**  The archived Krein I m2 report constructed a
Krein-space boundary triple and a full spectral classification for a single
point interaction at $x_0=1/2$ in $L^2\oplus\mathbb C$ (ambient index $1$,
boundary signature $(1,1)$) and explicitly recorded as not claimed: "no
classification of all boundary conditions for a multi-point interaction".
The present report answers that open point for a symmetric two-point
interaction: ambient signature $(2,2)$, boundary signature $(2,2)$, explicit
$2\times2$ Weyl matrix, and complete spectral classification of all
parity-preserving extensions.  It does not reprove archived results; the
$+$ sector is exactly the archived model restricted to an equivalent
evaluation normalization (recorded only as consistency), while the two-point
decomposition, the minus sector with weights $4$ and eigenvalues
$((4j+2)\pi)^{2s}$, and the two-window theorem are new.  No claim is made
about overlap with other archived volumes; no literature-priority claim is
made.

---

## 6. Files and verification

- `report.md` — this file: statement, complete proof, sharpness, scope.
- `sources.md` — archived inputs, classical tools, new material, non-claims.
- `verify.py` — deterministic SymPy/mpmath script.
- `verify_output.txt` — saved output of `python3 verify.py`, ending in
  `ALL CHECKS PASSED`.

`verify.py` checks: exact trigonometric weights (1.12); exact parity/Hadamard
identities (1.8)--(1.9) and (3.4); symbolic boundary-form algebra (3.2);
the signatures $(1,1)$ and $(2,2)$; the zeta formulas (4.1); high-precision
solutions of (2.14)--(2.15) and the signs of Lemma C at $s=3/4$ (and
corroboration at $s=0.6,0.9$); the nonreal zeros of $R_\pm(z)=0$ at
$s=3/4$ with residuals; and the consistency of the $+$ sector with the
archived single-point values.  The output ends in `ALL CHECKS PASSED`.
