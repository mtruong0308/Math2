# PT-symmetric rank-two perturbations of the fractional Laplacian on the circle: exact real-spectrum cones, exceptional rays, and an explicit positive metric

**Member:** `m4` — **swarm:** `smy5apaiy` — **direction:** `d7`.

**Status.** Complete, self-contained proofs of Theorems A–D below, with
deterministic symbolic/numerical verification in `verify.py` and saved
output in `verify_output.txt` ending in `ALL CHECKS PASSED`.  No
literature-priority claim is made.  Archived inputs, classical facts and
new material are separated in `sources.md`.

---

## 1. Setting and statement of results

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ and
$$
   \mathcal H=L^2\!\left(\mathbb T,\frac{dx}{2\pi}\right),\qquad
   \langle f,g\rangle=\int_{\mathbb T} f(x)\,\overline{g(x)}\,\frac{dx}{2\pi},
$$
linear in the first variable and conjugate-linear in the second (the
conventions of Part VIII of `results/fractional_operator_spectral_theory_findings.tex`).
The functions $e_n(x)=e^{inx}$, $n\in\mathbb Z$, form an orthonormal
basis.  For $\alpha>0$ let $A_\alpha=|D|^\alpha$ be the Fourier
multiplier $\widehat{A_\alpha f}(n)=|n|^\alpha\widehat f(n)$ with domain
$H^\alpha(\mathbb T)$, and put
$$
   B_\alpha:=-A_\alpha,\qquad
   B_\alpha e_0=0,\quad B_\alpha e_{\pm k}=-k^\alpha e_{\pm k}\quad(k\ge1).
\tag{1.1}
$$

Fix an integer $N\ge1$ and set
$$
   c:=N^\alpha>0.\tag{1.2}
$$
Let
$$
   u_0:=1,\qquad u_c:=\sqrt2\cos(Nx),\qquad u_s:=\sqrt2\sin(Nx).
\tag{1.3}
$$
Then $u_0,u_c,u_s$ are real, orthonormal in $\mathcal H$, with
$B_\alpha u_0=0$ and
$B_\alpha u_c=-c\,u_c$, $B_\alpha u_s=-c\,u_s$.
Let $P$ be parity and $T$ complex conjugation:
$$
   (Pf)(x)=f(-x),\qquad Tf=\overline f,\qquad \Theta:=PT,\quad
   (\Theta f)(x)=\overline{f(-x)} .
\tag{1.4}
$$
Thus $\Theta$ is an antilinear involution.  Fix real numbers $p,q$ with
$pq\ne0$ and define the real profiles
$$
   \varphi:=p\,u_0+q\,u_s,\qquad
   \psi:=P\varphi=p\,u_0-q\,u_s .\tag{1.5}
$$
For a rank-one operator write $(f\otimes g)h:=\langle h,f\rangle g$.  For
$z=x+iy\in\mathbb C$ ($x,y\in\mathbb R$) define
$$
   H_z:=B_\alpha+z\,\varphi\otimes\varphi
                  +\overline z\,\psi\otimes\psi ,
   \qquad \operatorname{dom}(H_z)=H^\alpha(\mathbb T).
\tag{1.6}
$$
This is the PT-symmetric two-conjugate-rank-one-term perturbation of the
negative fractional Laplacian: the coefficient of $\varphi\otimes\varphi$
is $z$ and that of $(P\varphi)\otimes(P\varphi)$ is $\overline z$.

Put
$$
   A:=2xp^2,\qquad D:=-c+2xq^2,\qquad E:=2ypq,
\tag{1.7}
$$
and
$$
   \Delta(z):=(A-D)^2-4E^2
   =\bigl(c+2x(p^2-q^2)\bigr)^2-16y^2p^2q^2 .\tag{1.8}
$$

### Theorem A (PT symmetry, block reduction, exact spectrum)

Assume $\alpha>0$, $N\ge1$, $p,q\in\mathbb R$ with $pq\ne0$.  For every
$z\in\mathbb C$:

1. $H_z$ is a closed operator on $\mathcal H$ with domain
   $H^\alpha(\mathbb T)$ and compact resolvent.
2. $H_z$ is PT-symmetric and $P$-selfadjoint:
   $$
      \Theta H_z\Theta^{-1}=H_z,\qquad P H_z^* P=H_z .
   \tag{1.9}
   $$
3. With $u_0,u_c,u_s$ as in (1.3),
   $$
      H_z u_c=-c\,u_c,
   \tag{1.10}
   $$
   and the matrix of $H_z$ on $\operatorname{span}\{u_0,u_s\}$ in the
   orthonormal basis $(u_0,u_s)$ is
   $$
      M(z)=\begin{pmatrix} A & iE\\ iE & D\end{pmatrix},
   \qquad
      A=2xp^2,\quad D=-c+2xq^2,\quad E=2ypq .
   \tag{1.11}
   $$
4. The spectrum of $H_z$ is exactly
   $$
      \sigma(H_z)
      =\{-|k|^\alpha:\ k\in\mathbb Z,\ k\notin\{0,\pm N\}\}
       \cup\{-c\}\cup\{\lambda_+(z),\lambda_-(z)\},
   \tag{1.12}
   $$
   where
   $$
      \lambda_\pm(z)=\frac{A+D}{2}
        \pm \frac12\sqrt{\Delta(z)}
      =-c/2+x(p^2+q^2)
        \pm\frac12\sqrt{\bigl(c+2x(p^2-q^2)\bigr)^2-16y^2p^2q^2}.
   \tag{1.13}
   $$
   The square root is real when $\Delta(z)\ge0$; when $\Delta(z)<0$,
   $\lambda_\pm$ are a non-real complex-conjugate pair.

### Theorem B (phase diagram and Jordan structure)

Under the hypotheses of Theorem A:

1. **(Unbroken/real region.)**  If $\Delta(z)>0$, then $\lambda_\pm(z)$
   are distinct real numbers and $H_z$ has real spectrum and is
   diagonalizable.
2. **(Broken region.)**  If $\Delta(z)<0$, then $\lambda_\pm(z)$ are
   non-real complex conjugate numbers; the spectrum of $H_z$ is not real.
3. **(Boundary.)**  Suppose $\Delta(z)=0$.
   * If $E=0$ (equivalently $y=0$, since $pq\ne0$), then necessarily
     $p^2\ne q^2$ and
     $$
        x=x_v:=-\frac{c}{2(p^2-q^2)},\qquad
        M(z)=\mu I_2,\qquad
        \mu=-\frac{c\,p^2}{p^2-q^2}\in\mathbb R .
     \tag{1.14}
     $$
     In particular $H_z$ is diagonal in the orthonormal basis
     $\{u_0,u_c,u_s\}\cup\{e_k:k\notin\{0,\pm N\}\}$ with real diagonal
     entries.
   * If $E\ne0$, then (with $r:=(A-D)/2$ and $\mu:=(A+D)/2$)
     $$
        M(z)=\mu I_2+N,\qquad
        N=\begin{pmatrix}r&iE\\ iE&-r\end{pmatrix},\qquad
        N^2=0,\qquad N\ne0 .
     \tag{1.15}
     $$
     Thus $\mu$ is an eigenvalue of algebraic multiplicity $2$ and
     geometric multiplicity $1$: the active block is one $2\times2$
     Jordan block.

4. **(Geometry.)**
   * If $p^2\ne q^2$, then
     $$
        \Delta(z)=4(p^2-q^2)^2(x-x_v)^2-16y^2p^2q^2,
     \tag{1.16}
     $$
     and
     $$
        \Delta(z)\ge0
        \iff |y|\le \frac{|p^2-q^2|}{2|pq|}\,|x-x_v| .
     \tag{1.17}
     $$
     Thus the real-spectrum set is the union of two closed cones in the
     $z$-plane with common vertex $z_v:=x_v\in\mathbb R$.  On the two
     boundary rays with $(x,y)\ne(x_v,0)$ one has $E\ne0$ and a Jordan
     block (1.15); at the vertex $z_v$ one has (1.14).
   * If $p^2=q^2$ (so $|p|=|q|$), then
     $$
        \Delta(z)=c^2-16y^2p^4,
     \tag{1.18}
     $$
     and
     $$
        \Delta(z)\ge0
        \iff |y|\le \frac{c}{4p^2},
     \tag{1.19}
     $$
     independently of $x$.  Thus the real-spectrum set is the closed
     horizontal strip $|y|\le c/(4p^2)$.  On its two boundary lines
     $y=\pm c/(4p^2)$ one has $E\ne0$ and a Jordan block (1.15) for every
     $x\in\mathbb R$; there is no vertex in this case.

### Theorem C (explicit positive metric and sharp obstruction)

Let a **positive metric** for a closed operator $H$ mean a bounded
Hermitian operator $\eta$ on $\mathcal H$ with
$k_1 I\le\eta\le k_2 I$ for some $0<k_1\le k_2$ (equivalently, $\eta$
and $\eta^{-1}$ are bounded and $\eta>0$) such that
$$
   H^*\eta=\eta H
\tag{1.20}
$$
as operators (with $\operatorname{dom}(H^*)=\eta\operatorname{dom}(H)$).
Under the hypotheses of Theorem A, for every $z\in\mathbb C$:

1. **(Interior of the real region.)**  If $\Delta(z)>0$, put
   $$
      \gamma(z):=\frac{2E}{A-D}
        =\frac{4ypq}{\,c+2x(p^2-q^2)\,},
   \qquad
   \eta_N(z):=\begin{pmatrix}1&i\gamma(z)\\ -i\gamma(z)&1\end{pmatrix}.
   \tag{1.21}
   $$
   Then $|\gamma(z)|<1$, $\eta_N(z)>0$, and
   $$
      \eta_N(z)\,M(z)=M(z)^*\,\eta_N(z),\qquad
      \det\eta_N(z)=1-\gamma(z)^2
      =\frac{\Delta(z)}{(A-D)^2}.
   \tag{1.22}
   $$
   Let $\eta_z$ be the bounded operator on $\mathcal H$ which acts as
   $\eta_N(z)$ on $\operatorname{span}\{u_0,u_s\}$ and as the identity on
   the orthogonal complement
   $$
      \operatorname{span}\{u_c\}\oplus
      \overline{\operatorname{span}}\{e_k:\ k\notin\{0,\pm N\}\}.
   \tag{1.23}
   $$
   Then $\eta_z$ is a positive metric for $H_z$, with
   $$
      0<1-|\gamma(z)|\le \eta_z\le 1+|\gamma(z)|\le2,
   \tag{1.24}
   $$
   and $\eta_z$ has bounded inverse.
2. **(Vertex exception.)**  If $p^2\ne q^2$ and
   $z=z_v=x_v$ as in (1.14), then $H_z$ is selfadjoint on $\mathcal H$
   and $\eta=I$ is a positive metric.
3. **(Obstruction.)**  If $\Delta(z)<0$, or if $\Delta(z)=0$ and
   $E\ne0$, then $H_z$ admits **no** positive metric.
4. **(Degeneration at the boundary.)**  If $\Delta(z)=0$ and $E\ne0$,
   the formula (1.21) gives $\gamma(z)=E/r=\pm1$ (where
   $r=(A-D)/2$), and $\eta_N(z)$ is positive semidefinite of rank $1$:
   $$
      \eta_N(z)\ge0,\qquad \det\eta_N(z)=0,
      \qquad \ker\eta_N(z)=\operatorname{span}\{v\},
   \tag{1.25}
   $$
   where
   $$
      v=\begin{pmatrix}1\\ i\,r/E\end{pmatrix}
   \tag{1.26}
   $$
   is the unique (up to scalar) eigenvector of $M(z)$ at its double
   eigenvalue $\mu=(A+D)/2$.  At the vertex of case 2 of Theorem B the
   metric $I$ is non-degenerate; hence
   $$
      \exists\ \text{positive metric for }H_z
      \iff
      \Delta(z)>0\ \text{ or }\ z=z_v .
   \tag{1.27}
   $$

### Theorem D (Krein/Pontryagin structure)

Under the hypotheses of Theorem A, let
$V_N:=\operatorname{span}\{u_0,u_c,u_s\}$, on which
$P=\operatorname{diag}(1,1,-1)$ in the basis $(u_0,u_c,u_s)$.  Then:

1. For every $z\in\mathbb C$,
   $$
      P\,H_z^*\,P=H_z\quad\text{on }V_N,
   \tag{1.28}
   $$
   and $(V_N,\langle\cdot,P\cdot\rangle)$ is a Pontryagin space $\Pi_1$
   (negative index one).  The restriction $H_z|_{V_N}$ is selfadjoint in
   this $\Pi_1$; the active block on $\operatorname{span}\{u_0,u_s\}$
   carries $P_2=\operatorname{diag}(1,-1)$ and is selfadjoint in a
   two-dimensional Pontryagin space $\Pi_1$.
2. On the boundary rays $\Delta(z)=0$, $E\ne0$, the unique eigenvector
   (1.26) is $P_2$-neutral:
   $$
      \left\langle v,\begin{pmatrix}1&0\\0&-1\end{pmatrix}v\right\rangle
      =1-\left|\frac rE\right|^2=0 .
   \tag{1.29}
   $$
   At the vertex (1.14), the two vectors $u_0,u_s$ are eigenvectors with
   $P_2$-norms $+1$ and $-1$.
   Thus on the boundary the positive metric degenerates and the two real
   eigenvalues collide with a neutral eigenvector, while the indefinite
   Pontryagin metric $P$ remains a non-degenerate self-adjointness metric
   for all $z$.  Outside the real region ($\Delta<0$) the formula
   (1.21) still gives an invertible Hermitian intertwiner
   $\eta_N(z)\,M(z)=M(z)^*\eta_N(z)$ of signature $(1,1)$.

---

## 2. Proof of Theorem A

### 2.1 Closedness, domain, compact resolvent

$B_\alpha$ is selfadjoint with domain $H^\alpha(\mathbb T)$ and has
compact resolvent, since its eigenvalues $-|n|^\alpha$ tend to $-\infty$
with finite multiplicities.  The operator
$z\,\varphi\otimes\varphi+\overline z\,\psi\otimes\psi$ is a sum of two
rank-one operators with $\varphi,\psi\in\mathcal H$, hence bounded on
$\mathcal H$.  A bounded perturbation of a closed operator is closed on
the same domain, so $H_z$ is closed with domain
$H^\alpha(\mathbb T)$.  The compact resolvent follows either from the
standard bounded-perturbation theorem for compact resolvents or, more
directly, from the orthogonal decomposition proved in §2.2 below, which
exhibits $H_z$ as a finite matrix plus the diagonal operator
$B_\alpha$ on the invariant complement
$\{e_k:k\notin\{0,\pm N\}\}$; on that complement the resolvent
diagonal has entries $(\lambda+|k|^\alpha)^{-1}\to0$ and is therefore
compact.  This proves part 1.

### 2.2 Orthogonal decomposition and the active block

Because $B_\alpha e_n=-|n|^\alpha e_n$, $B_\alpha$ commutes with parity
$P$ and with conjugation $T$.  Set
$$
   V_N:=\operatorname{span}\{u_0,u_c,u_s\}
       =\operatorname{span}\{e_0,e_N,e_{-N}\}.
$$
The profiles $\varphi$ and $\psi=P\varphi$ belong to
$\operatorname{span}\{u_0,u_s\}\subset V_N$, so the range of
$\varphi\otimes\varphi$ and of $\psi\otimes\psi$ lies in $V_N$.  For
$k\notin\{0,\pm N\}$, the basis vector $e_k$ is orthogonal to
$V_N$ and hence to $\varphi$ and $\psi$:
$$
   \langle e_k,\varphi\rangle
   =\langle e_k,\psi\rangle=0 .
$$
Also $B_\alpha e_k=-|k|^\alpha e_k$.  Therefore
$$
   H_z e_k=-|k|^\alpha e_k
   \qquad(k\notin\{0,\pm N\}).
\tag{2.1}
$$
Similarly, $u_c=\sqrt2\cos(Nx)$ is orthogonal to $u_0$ and $u_s$,
hence to $\varphi$ and $\psi$, and
$B_\alpha u_c=-c\,u_c$.  Hence
$$
   H_z u_c=-c\,u_c .
\tag{2.2}
$$
On the two-dimensional space $\operatorname{span}\{u_0,u_s\}$ we use
the real orthonormal basis $(u_0,u_s)$.  Since $u_0,u_s$ are real,
$$
   \langle u_0,\varphi\rangle=p,\qquad
   \langle u_s,\varphi\rangle=q,\qquad
   \langle u_0,\psi\rangle=p,\qquad
   \langle u_s,\psi\rangle=-q .
$$
Therefore, using $(f\otimes g)h=\langle h,f\rangle g$,
$$
\begin{aligned}
   H_z u_0
     &=0+z\,\langle u_0,\varphi\rangle\varphi
          +\overline z\,\langle u_0,\psi\rangle\psi\\
     &=p\bigl(z\varphi+\overline z\,\psi\bigr)
      =p\bigl(2xp\,u_0+2iy\,q\,u_s\bigr)
      =2xp^2\,u_0+2iypq\,u_s,\\
   H_z u_s
     &=-c\,u_s
       +z\,\langle u_s,\varphi\rangle\varphi
       +\overline z\,\langle u_s,\psi\rangle\psi\\
     &=-c\,u_s+q\bigl(z\varphi-\overline z\,\psi\bigr)\\
     &=-c\,u_s+q\bigl(2iy\,p\,u_0+2x\,q\,u_s\bigr)
      =2iypq\,u_0+(-c+2xq^2)\,u_s .
\end{aligned}
\tag{2.3}
$$
Thus the matrix of $H_z$ in the ordered basis $(u_0,u_s)$ is exactly
(1.11):
$$
   M(z)=\begin{pmatrix}2xp^2 & 2iypq\\ 2iypq & -c+2xq^2\end{pmatrix}
   =\begin{pmatrix}A&iE\\ iE&D\end{pmatrix}.
$$
The decomposition
$$
   \mathcal H=V_N\oplus V_N^\perp,\qquad
   V_N=\operatorname{span}\{u_c\}\oplus\operatorname{span}\{u_0,u_s\}
$$
is orthogonal and invariant under $H_z$, with $H_z$ given by (2.1),
(2.2) and (1.11).  The eigenvalues on the complement are
$-|k|^\alpha$ for $k\notin\{0,\pm N\}$; $u_c$ contributes $-c$; the
active block contributes the two roots of its characteristic
polynomial.  This proves (1.12)–(1.13) once the characteristic
polynomial is computed.

### 2.3 Characteristic polynomial and eigenvalues

For $M(z)=\begin{pmatrix}A&iE\\ iE&D\end{pmatrix}$ with $A,D,E\in\mathbb R$,
$$
   \det(\lambda I_2-M)
   =(\lambda-A)(\lambda-D)-(iE)^2
   =(\lambda-A)(\lambda-D)+E^2 .
\tag{2.4}
$$
Its discriminant in $\lambda$ is
$$
   (A+D)^2-4(AD+E^2)=(A-D)^2-4E^2=\Delta .
\tag{2.5}
$$
Therefore its roots are
$$
   \lambda_\pm=\frac{A+D}{2}\pm\frac12\sqrt{\Delta} .
\tag{2.6}
$$
Substituting $A=2xp^2$, $D=-c+2xq^2$, $E=2ypq$ gives
$$
   \frac{A+D}{2}=-\frac c2+x(p^2+q^2),\qquad
   A-D=c+2x(p^2-q^2),\qquad
   4E^2=16y^2p^2q^2,
$$
which is (1.13) and (1.8).  This proves part 4.

### 2.4 PT symmetry and $P$-selfadjointness

The functions $\varphi,\psi$ are real, so
$\overline{\varphi\otimes\varphi}=\varphi\otimes\varphi$.  For the
antilinear involution $\Theta=PT$, using $P^2=T^2=1$ and
$TB_\alpha T=B_\alpha$, $PB_\alpha P=B_\alpha$, $P\varphi=\psi$,
$P\psi=\varphi$, we obtain
$$
\begin{aligned}
   \Theta(z\,\varphi\otimes\varphi)\Theta^{-1}
      &=\overline z\,(P\varphi)\otimes(P\varphi)
       =\overline z\,\psi\otimes\psi,\\
   \Theta(\overline z\,\psi\otimes\psi)\Theta^{-1}
      &=\,z\,\varphi\otimes\varphi .
\end{aligned}
$$
Hence $\Theta H_z\Theta^{-1}=B_\alpha+\overline z\,\psi\otimes\psi
+z\,\varphi\otimes\varphi=H_z$.

For the adjoint, since $\varphi,\psi$ are real,
$(\varphi\otimes\varphi)^*=\varphi\otimes\varphi$ and
$(\psi\otimes\psi)^*=\psi\otimes\psi$, so
$$
   H_z^*=B_\alpha+\overline z\,\varphi\otimes\varphi
                  +z\,\psi\otimes\psi .
$$
As $PB_\alpha P=B_\alpha$, $P\varphi=\psi$, $P\psi=\varphi$, we get
$$
   P H_z^* P
   =B_\alpha+\overline z\,\psi\otimes\psi
             +z\,\varphi\otimes\varphi=H_z .
$$
This proves (1.9) and completes the proof of Theorem A. $\square$

---

## 3. Proof of Theorem B

All assertions except the geometric ones follow immediately from the
characteristic-polynomial computation (2.4)–(2.6).

### 3.1 The regions $\Delta>0$ and $\Delta<0$

If $\Delta>0$, the two roots (2.6) are real and distinct, so the
$2\times2$ matrix $M(z)$ has two distinct real eigenvalues and is
diagonalizable.  Together with (2.1)–(2.2), all eigenvalues of $H_z$
are real.

If $\Delta<0$, write $\Delta=-|\Delta|$; then
$\lambda_\pm=(A+D)/2\pm \frac i2\sqrt{|\Delta|}$ are non-real complex
conjugates (since $E\ne0$ when $\Delta<0$), so $\sigma(H_z)$ is not
real.  This proves parts 1 and 2.

### 3.2 The boundary $\Delta=0$

Assume $\Delta=(A-D)^2-4E^2=0$ and put
$$
   r:=\frac{A-D}{2},\qquad \mu:=\frac{A+D}{2},\qquad
   N:=M(z)-\mu I_2
     =\begin{pmatrix}r&iE\\ iE&-r\end{pmatrix}.
$$
A direct multiplication gives
$$
   N^2=(r^2-E^2)I_2
\tag{3.1}
$$
(the off-diagonal terms cancel because $r(iE)+(iE)(-r)=0$).  Since
$\Delta=4(r^2-E^2)=0$, we have $N^2=0$.  If $E\ne0$, then
$N\ne0$; hence $M(z)=\mu I_2+N$ has a nonzero nilpotent part and
therefore one Jordan block of size $2$ at the double eigenvalue $\mu$.
This is (1.15).

Suppose now $E=0$.  Since $E=2ypq$ and $pq\ne0$, this gives $y=0$, so
$z=x\in\mathbb R$.  Then $\Delta=(A-D)^2=0$ gives $A=D$.  If
$p^2=q^2$, then $A-D=c+2x(p^2-q^2)=c>0$, contradicting $A=D$; hence
$p^2\ne q^2$, and $A=D$ gives
$$
   c+2x(p^2-q^2)=0
   \quad\Longrightarrow\quad
   x=-\frac{c}{2(p^2-q^2)}=x_v .
$$
Then $M(z)=A I_2=D I_2=\mu I_2$ with
$\mu=A=2x_vp^2=-cp^2/(p^2-q^2)\in\mathbb R$.  Formula (1.14) follows.
This proves part 3.

### 3.3 Geometry

If $p^2\ne q^2$, completing the square in (1.8) gives
$$
   \Delta(z)
   =4(p^2-q^2)^2(x-x_v)^2-16y^2p^2q^2,
   \qquad
   x_v=-\frac{c}{2(p^2-q^2)} .
\tag{3.2}
$$
Then $\Delta\ge0$ is equivalent to
$$
   4(p^2-q^2)^2(x-x_v)^2\ge16y^2p^2q^2
   \iff
   |y|\le\frac{|p^2-q^2|}{2|pq|}\,|x-x_v| .
\tag{3.3}
$$
This is the union of two opposite closed cones with vertex $(x_v,0)$.
On each boundary ray we have $(x,y)\ne(x_v,0)$ unless at the vertex;
there $|A-D|=2|E|$; since $|p^2-q^2|>0$ and $x\ne x_v$, $A-D\ne0$,
hence $E\ne0$.  Thus the Jordan case (1.15) applies on the rays,
whereas at the vertex $E=0$ and (1.14) applies.

If $p^2=q^2$, then $p^2-q^2=0$ and (1.8) becomes
$$
   \Delta(z)=c^2-16y^2p^2q^2=c^2-16y^2p^4
$$
because $q^2=p^2$.  Hence $\Delta\ge0$ iff $|y|\le c/(4p^2)$.
At $y=\pm c/(4p^2)$, $E=2ypq=\pm c\,pq/(2p^2)\ne0$ because
$pq\ne0$, so (1.15) applies for every $x$.  This proves part 4 and
Theorem B. $\square$

---

## 4. Proof of Theorem C

We first record the standard metric criterion in the form needed.

### Lemma 4.1 (positive metric implies real spectrum and no Jordan block)

Let $H$ be a closed operator on a complex Hilbert space and let
$\eta$ be bounded Hermitian with $0<k_1I\le\eta\le k_2I$ such that
$H^*\eta=\eta H$ (with $\operatorname{dom}(H^*)=\eta\operatorname{dom}(H)$).
Set
$$
   S:=\eta^{1/2}H\eta^{-1/2},
   \qquad \operatorname{dom}(S):=\eta^{1/2}\operatorname{dom}(H).
$$
Then $S$ is selfadjoint.  Consequently every closed operator $H$
admitting a positive metric has real spectrum and has no nontrivial
Jordan block: for every $\lambda\in\mathbb C$,
$$
   \ker (H-\lambda)^2=\ker(H-\lambda).
\tag{4.1}
$$

**Proof.**  Since $\eta$ and $\eta^{-1}$ are bounded and
$\eta^{1/2}$ is selfadjoint with bounded inverse $\eta^{-1/2}$, the
operator $S$ is closed (it is obtained from the closed operator $H$ by
bounded similarities).  Its adjoint has domain
$\operatorname{dom}(S^*)=\eta^{-1/2}\operatorname{dom}(H^*)
=\eta^{-1/2}\eta\operatorname{dom}(H)
=\eta^{1/2}\operatorname{dom}(H)=\operatorname{dom}(S)$, and on this
domain
$$
   S^*=\eta^{-1/2}H^*\eta^{1/2}
      =\eta^{-1/2}(\eta H\eta^{-1})\eta^{1/2}
      =\eta^{1/2}H\eta^{-1/2}=S .
$$
Thus $S=S^*$ is selfadjoint.  Its spectrum is real.  If $S$ is
selfadjoint and $(S-\lambda)^2 u=0$, then for real $\lambda$,
$$
   \|(S-\lambda)u\|^2
   =\langle (S-\lambda)u,(S-\lambda)u\rangle
   =\langle u,(S-\lambda)^2u\rangle=0,
$$
so $(S-\lambda)u=0$; for non-real $\lambda$, $S-\lambda$ is injective
(e.g. by the same reality of spectrum applied to the selfadjoint
operator with a complex shift).  Since $H=\eta^{-1/2}S\eta^{1/2}$ is
similar to $S$, the kernel dimensions in (4.1) are preserved, and the
spectrum of $H$ equals that of $S$ and is real. $\square$

### 4.2 Construction of the metric in the interior

Assume $\Delta(z)>0$.  Define $\gamma=\gamma(z)$ by (1.21) and
$\eta_N$ by
$$
   \eta_N=\begin{pmatrix}1&i\gamma\\ -i\gamma&1\end{pmatrix}.
$$
Its characteristic polynomial is $(1-\lambda)^2-\gamma^2$, so its
eigenvalues are $1\pm\gamma$ (real); in particular
$$
   \eta_N>0\iff |\gamma|<1,\qquad
   \det\eta_N=1-\gamma^2 .
\tag{4.2}
$$
Since $\Delta=(A-D)^2-4E^2>0$, we have $A-D\ne0$ and
$$
   1-\gamma^2
   =1-\frac{4E^2}{(A-D)^2}
   =\frac{\Delta}{(A-D)^2}>0,
$$
so $|\gamma|<1$ and $\eta_N>0$.  Now multiply $2\times2$ matrices.
With $M=\begin{pmatrix}A&iE\\ iE&D\end{pmatrix}$ and
$M^*=\begin{pmatrix}A&-iE\\ -iE&D\end{pmatrix}$,
$$
   (\eta_N M)_{12}=iE+i\gamma D=i(E+\gamma D),\qquad
   (M^*\eta_N)_{12}=i\gamma A-iE=i(\gamma A-E).
$$
These are equal because $2E=\gamma(A-D)$, i.e.
$E+\gamma D=\gamma A-E$.  The $(2,1)$ entries are the conjugates and
the diagonal entries are equal, so
$$
   \eta_N M=M^*\eta_N,\qquad
   \det\eta_N=\frac{\Delta}{(A-D)^2} .
$$
This proves (1.22).

Define $\eta_z$ by the matrix $\eta_N$ on
$\operatorname{span}\{u_0,u_s\}$ and by the identity on the orthogonal
complement (1.23).  Since $H_z$ is diagonal and real on that
complement (see (2.1)–(2.2)) and preserves the decomposition
$\operatorname{span}\{u_0,u_s\}\oplus
(\operatorname{span}\{u_c\}\oplus V_N^\perp)$, the intertwining
identity on the block implies $H_z^*\eta_z=\eta_z H_z$ globally.
Moreover, $\eta_z$ is Hermitian, its eigenvalue $1$ occurs on the
complement and its two eigenvalues on the block are $1\pm\gamma$,
which lie in $[1-|\gamma|,1+|\gamma|]\subset(0,2]$.  Hence
$1-|\gamma|\le\eta_z\le2$, so $\eta_z$ is a positive metric with
bounded inverse.  This proves part 1.

### 4.3 The vertex

Let $p^2\ne q^2$ and $z=z_v=x_v$, so $y=0$ and $A=D$ by (1.14).
Then $M(z)=\mu I_2$ with $\mu\in\mathbb R$; together with
(2.1)–(2.2), the operator $H_z$ is diagonal in the orthonormal basis
$\{u_0,u_s,u_c\}\cup\{e_k:k\notin\{0,\pm N\}\}$ with real diagonal
entries.  Hence $H_z=H_z^*$ is selfadjoint and $\eta=I$ satisfies
(1.20).  This proves part 2.

### 4.4 Nonexistence outside the interior and at the Jordan boundary

If $\Delta(z)<0$, then by Theorem B the spectrum of $H_z$ contains
the non-real eigenvalues $\lambda_\pm(z)$.  By Lemma 4.1 any operator
admitting a positive metric has real spectrum; hence no positive metric
exists.

If $\Delta(z)=0$ and $E\ne0$, then by (1.15) there is a vector
$w\in\operatorname{span}\{u_0,u_s\}\subset\mathcal H$ such that
$Nw=v\ne0$ for an eigenvector $v$ of $M$ (for instance, since $N$ has
rank one and $N^2=0$, choose $w$ with $Nw\ne0$; then $N(Nw)=0$).
Then $(H_z-\mu)w=v\ne0$ while $(H_z-\mu)^2w=0$, so
$\ker(H_z-\mu)^2\supsetneq\ker(H_z-\mu)$.  By (4.1) no positive
metric can exist.  This proves part 3.

### 4.5 Degeneration at the Jordan boundary

Now assume $\Delta=0$, $E\ne0$.  Then $r=(A-D)/2$ satisfies
$r^2=E^2$, so $r\ne0$, $E/r=\pm1$, and
$$
   \gamma=\frac{2E}{A-D}=\frac{E}{r}=\pm1.
$$
Thus $\eta_N=\begin{pmatrix}1&i\gamma\\ -i\gamma&1\end{pmatrix}$
has eigenvalues $1\pm\gamma\in\{0,2\}$, hence is positive
semidefinite of rank one and has one-dimensional kernel.  A direct
check gives
$$
   \eta_N\begin{pmatrix}1\\ i r/E\end{pmatrix}
   =
   \begin{pmatrix}1+i\gamma(i/\gamma)\\[1mm] -i\gamma+i/\gamma\end{pmatrix}
   =\begin{pmatrix}0\\0\end{pmatrix}
   \qquad(\gamma=E/r,\ \gamma^2=1).
$$
Hence the kernel is exactly the line spanned by
$v=(1,i r/E)^T$.

It remains to identify $v$ as the eigenvector of $M$.  With
$r=(A-D)/2$ and $\mu=(A+D)/2$,
$$
   (M-\mu I)v
   =\begin{pmatrix}r&iE\\ iE&-r\end{pmatrix}
    \begin{pmatrix}1\\ i r/E\end{pmatrix}
   =\begin{pmatrix}r+iE(i r/E)\\[1mm] iE-r(i r/E)\end{pmatrix}
   =\begin{pmatrix}0\\0\end{pmatrix}.
$$
Since $M$ has geometric multiplicity one at $\mu$ (it is a single
Jordan block), this eigenvector is unique up to scalar.  This proves
(1.25)–(1.26) and part 4.  The equivalence (1.27) follows from parts
1–3 together with the field-of-values computation in Section 3.3:
the set $\{\Delta\ge0\}$ is the union of $\{\Delta>0\}$ and the
boundary, and on the boundary the only point with a positive metric is
the vertex $z_v$, where part 2 applies; if $p^2=q^2$ there is no
vertex and every boundary point has $E\ne0$, so part 3 excludes the
whole boundary. $\square$

---

## 5. Proof of Theorem D

On $V_N=\operatorname{span}\{u_0,u_c,u_s\}$, $P$ acts as
$\operatorname{diag}(1,1,-1)$ because $u_0,u_c$ are even and $u_s$ is
odd.  Its negative index is $1$, so $(V_N,\langle\cdot,P\cdot\rangle)$
is a Pontryagin space $\Pi_1$.  We already proved in (1.9) that
$P H_z^*P=H_z$ on all of $\mathcal H$; restricting to $V_N$ gives
(1.28).  The active block $\operatorname{span}\{u_0,u_s\}$ is
$P$-invariant with $P_2=\operatorname{diag}(1,-1)$, also of
signature $(1,1)$, and for $M(z)=\begin{pmatrix}A&iE\\ iE&D\end{pmatrix}$,
$$
   \begin{pmatrix}1&0\\0&-1\end{pmatrix}
   \begin{pmatrix}A&-iE\\ -iE&D\end{pmatrix}
   \begin{pmatrix}1&0\\0&-1\end{pmatrix}
   =
   \begin{pmatrix}A&iE\\ iE&D\end{pmatrix}=M(z).
$$
Thus the block is selfadjoint in a two-dimensional Pontryagin space
for every $z$.  This proves part 1.

At a boundary ray $\Delta=0$, $E\ne0$, the eigenvector is
$v=(1,i r/E)^T$ by (1.26).  Its $P_2$-norm is
$$
   \langle v,P_2v\rangle
   =|1|^2-\left|\frac rE\right|^2
   =1-\frac{r^2}{E^2}=0
$$
because $r^2=E^2$ on the boundary.  At the vertex, $M=\mu I_2$ is
scalar and $u_0,u_s$ are eigenvectors with
$\langle u_0,P_2u_0\rangle=1$,
$\langle u_s,P_2u_s\rangle=-1$.  Finally, when $\Delta<0$ the
formula (1.21) defines an invertible Hermitian matrix $\eta_N$ with
$\det\eta_N=\Delta/(A-D)^2<0$, hence signature $(1,1)$, and it still
satisfies $\eta_NM=M^*\eta_N$ by the same algebra as in Section 4.2.
This proves part 2 and Theorem D. $\square$

---

## 6. Remarks, examples and endpoint discussion

### 6.1 The strip example $p=q=1$

Take $p=q=1$ (so $\varphi=u_0+u_s$).  Then $p^2=q^2$ and Theorem B
gives the exact threshold
$$
   \Delta(z)=c^2-16y^2\ge0
   \iff |y|\le\frac{c}{4}=\frac{N^\alpha}{4},
\tag{6.1}
$$
independent of $x=\operatorname{Re}z$.  The positive metric exists for
$|y|<N^\alpha/4$, with
$$
   \gamma=\frac{4y}{N^\alpha},\qquad
   \eta_N=\begin{pmatrix}1&i\gamma\\ -i\gamma&1\end{pmatrix},
$$
and fails on the two lines $y=\pm N^\alpha/4$ (Jordan blocks for every
$x$) and outside the strip (non-real pair).  This is a completely
explicit one-parameter threshold in the imaginary coupling.

### 6.2 A cone example $p=1,q=2$

Take $p=1$, $q=2$.  Then $p^2-q^2=-3$, $pq=2$, and
$$
   x_v=\frac{c}{6},\qquad
   \frac{|p^2-q^2|}{2|pq|}=\frac34,
$$
so the real-spectrum set is the double cone
$$
   |y|\le\frac34\,\left|x-\frac{c}{6}\right|,
   \qquad c=N^\alpha .
\tag{6.2}
$$
At the vertex $z_v=c/6$ the active block is scalar with eigenvalue
$\mu=c/3>0$; away from the vertex on the two boundary rays there are
$2\times2$ Jordan blocks; outside the cone there is a complex-conjugate
pair.  The positive metric is (1.21) with
$\gamma=8y/(c-6x)$.

### 6.3 Sharpness and endpoints

* The equality $\Delta=0$ is sharp: the open set $\{\Delta>0\}$ is
  exactly the set where the real eigenvalues are simple and the
  explicit positive metric exists; on the boundary rays the metric
  (1.21) becomes positive semidefinite of rank one and cannot be
  repaired, because the nonzero nilpotent Jordan block forbids any
  positive metric (Lemma 4.1).
* The vertex $z_v$ is the unique boundary point with a positive metric
  (when $p^2\ne q^2$).  Here the two eigenvalues cross without a
  Jordan block and $H_z$ is selfadjoint with $\eta=I$.  This is the
  endpoint exception in (1.27).
* If $p^2=q^2$, there is no vertex; the boundary consists of two
  parallel exceptional lines $y=\pm c/(4p^2)$, each supporting a
  Jordan block at every $x$.
* If $pq=0$ (excluded by hypothesis), then $\varphi$ is a parity
  eigenfunction and $\psi=\pm\varphi$, so the imaginary part of $z$
  drops out of $H_z$: $H_z=B_\alpha+2x\,p^2u_0\otimes u_0$ (when
  $q=0$) or $B_\alpha+2x\,q^2u_s\otimes u_s$ (when $p=0$), which is
  selfadjoint with $\eta=I$ for every $z$.  Thus the nonzero
  imaginary coupling and the parity mixing $pq\ne0$ are both necessary
  for the non-trivial phase diagram.
* The fractional order $\alpha>0$ enters only through
  $c=N^\alpha$ in (1.8); the threshold cone/strip, the exceptional
  rays and the metric formula are explicit in $N^\alpha$.  No
  continuation to $\alpha=0$ is claimed because the multiplier
  $|n|^\alpha$ at $\alpha=0$ is degenerate in the zero mode (and is
  not the operator $B_0$ used here).

### 6.4 Relation to the archived open point

Part VIII of `results/fractional_operator_spectral_theory_findings.tex`
studies $T_{\alpha,b}=-|D|^\alpha+ib\,\phi\otimes\phi$ for
$b\in\mathbb R$ and records, in its Open points item 2, that for
complex rank-one couplings $z\in\mathbb C$ (including the
PT-symmetric case with two conjugate rank-one terms) real-spectrum
islands and exceptional-point curves may occur and that a complete
phase diagram is beyond that report.  The present theorem gives a
complete exact phase diagram for the minimal nonzero Fourier-supported
PT-symmetric profile $\varphi=p\,u_0+q\,u_s$: the real-spectrum set is
explicitly the double cone (1.17) or strip (1.19), the exceptional set
is explicitly the two boundary rays (with Jordan blocks) plus the
vertex (where the block is scalar), and the positive metric is
explicit.  No claim is made for profiles with three or more active
Fourier modes, for which bounded real-spectrum islands may occur; that
remains outside this report.

---

## 7. Scope, limitations, and what is not claimed

**What is proved.**  Theorem A gives the exact spectral reduction and
PT/P-selfadjointness of the family (1.6) for all $\alpha>0$, $N\ge1$
and $p,q\in\mathbb R\setminus\{0\}$.  Theorem B classifies the
complete phase diagram in the coupling plane $z\in\mathbb C$ for this
two-active-mode family, including the exact Jordan structure at every
boundary point and the exceptional vertex.  Theorem C gives an
explicit bounded positive metric exactly in the unbroken region, with
the exact formula and its degeneration at the boundary, and proves
nonexistence at and outside the boundary.  Theorem D records the
persistent $\Pi_1$ Krein structure and the neutral boundary
eigenvector.

**What is not claimed.**

1. This is a finite-Fourier-support (two active modes) family.  We do
   not classify general real profiles $\phi$ with infinitely many
   Fourier coefficients, nor profiles involving three or more active
   modes; in particular, the occurrence of bounded real-spectrum
   islands in those cases is not decided here.
2. We do not claim uniqueness of the positive metric.  The metric
   (1.21) is one explicit bounded positive metric (and the identity at
   the vertex); the general bounded intertwiner $H_z^*\eta=\eta H_z$
   is not classified.
3. We make no claim about the physical interpretation as a ghost or
   PT-symmetric quantum model, about reflection positivity, about
   continuation to $\alpha=0$, about unbounded or non-smooth profiles,
   or about nonlinear fractional equations.
4. The archived results of Part VIII of
   `results/fractional_operator_spectral_theory_findings.tex` (rank-one
   perturbations with real $ib$), of the archived four-site PT model
   `results/fractional_krein_space_findings/swarm_smy58rl4k_m5/report.md`,
   and of the archived finite-rank indefinite-weight report
   `results/fractional_krein_space_findings/swarm_smy58rl4k_m4/report.md`
   are not re-proved and not used as inputs; the present model is an
   infinite-dimensional circle operator with a two-term PT-symmetric
   nonlocal perturbation, not a finite cycle or a selfadjoint Krein
   operator.  See `sources.md` for the exact quotes and separation of
   material.
5. No literature-priority claim is made.

---

## 8. Verification

The deterministic script `verify.py` (Python with SymPy and NumPy, no
randomness) checks symbolically:

* the characteristic polynomial (2.4), discriminant (2.5), the
  substitution (1.8), and the root formula (2.6);
* the metric identity (1.22), its determinant
  $\det\eta_N=\Delta/(A-D)^2$, and positivity condition;
* $P_2M^*P_2=M$ and the nilpotency identity (3.1);
* the boundary eigenvector identity $(M-\mu I)v=0$ and the neutral
  norm (1.29) in the branch $r=E$ (and by symmetry $r=-E$);
* the geometric formulas (3.2), (3.3), (6.1), (6.2).

Numerically (fixed deterministic parameter choices), it checks:

* the full Fourier truncation of $H_z$ for $\alpha=1.3$, $N=2$,
  $p=1$, $q=2$: the truncated eigenvalues match (1.12)–(1.13) in the
  interior, on the boundary (rank one nilpotent), outside (complex
  pair), and at the vertex;
* the strip example $p=q=1$ inside, on the boundary and outside;
* positivity of $\eta_N$ in the interior, its rank-one degeneration
  on the boundary, and its signature $(1,1)$ outside.

All symbolic checks are exact; the numerical checks are corroborative
only and use fixed deterministic parameter values.  The printed output
ends with `ALL CHECKS PASSED`.
