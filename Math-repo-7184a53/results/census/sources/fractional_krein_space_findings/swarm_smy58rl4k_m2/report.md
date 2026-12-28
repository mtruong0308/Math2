# Krein-space self-adjoint extensions and a Krein collision for a fractional Sturm–Liouville point interaction

**Member m2, swarm `smy58rl4k`, direction d6.**

**Status.** Complete, self-contained proofs of the results below together with an explicit deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made. All inputs from archived material are separated in `sources.md`.

---

## 0. Summary of results

Let $1/2<s<1$ and let $A_s=(-\Delta_D)^s$ be the spectral fractional Dirichlet Laplacian on $(0,1)$:
$$
e_k(x)=\sqrt2\,\sin(k\pi x),\qquad
A_s e_k=\mu_k e_k,\qquad
\mu_k=(k\pi)^{2s},\qquad k\ge1,
$$
with $(e_k)_{k\ge1}$ an orthonormal basis of $L^2(0,1)$. Put
$$
\lambda_m:=\mu_{2m+1}=\big((2m+1)\pi\big)^{2s}\quad(m\ge0),
\qquad
m_0:=\sum_{m=0}^\infty \frac{2}{\lambda_m}
=2\pi^{-2s}(1-2^{-2s})\zeta(2s)<\infty .
$$

Let $\mathsf H:=L^2(0,1)\oplus\mathbb C$ be the Pontryagin space $\Pi_1$ with indefinite Hermitian form
$$
[(u,a),(v,b)]:=\langle u,v\rangle_{L^2}-\bar a b,
$$
where $\langle\cdot,\cdot\rangle_{L^2}$ is antilinear in the first and linear in the second argument. Define the closed symmetric operator $S$ by
$$
D(S)=\{(u,a)\in D(A_s)\oplus\mathbb C:\ u(1/2)=a\},
\qquad
S(u,a)=(A_su,0).
\tag{0.1}
$$
Its Krein adjoint $S^\dagger$ is described in Lemma 2. In Theorem A below we classify **all** $[\cdot,\cdot]$-self-adjoint extensions of $S$: they form the one-parameter family $S_\theta$, $\theta\in\mathbb R\cup\{\infty\}$ (the neutral lines of a two-dimensional Krein boundary space of signature $(1,1)$). This is the infinite-dimensional fractional operator analogue of a two-point boundary triple, with a genuinely indefinite boundary form.

For $z\in\mathbb C\setminus(\{0\}\cup\{\lambda_m:m\ge0\})$ put
$$
m(z):=\sum_{m=0}^{\infty}\frac{2}{\lambda_m-z},
\qquad
Q(z):=m(z)-m_0=\sum_{m=0}^{\infty}\frac{2z}{\lambda_m(\lambda_m-z)},
\qquad
R(z):=Q(z)+\frac1z .
\tag{0.2}
$$
The function $Q$ is a Herglotz–Nevanlinna function with positive imaginary part in $\mathbb C^+$, while $R=Q+1/z$ is $Q$ minus the rank-one Herglotz term $1/(0-z)$; below we prove directly (without invoking general theory) that $R(\lambda)=\theta$ has at most one zero in $\mathbb C^+$.

**Main Theorem (spectral transition).**
1. **Extremal parameters.** On $\mathbb R\setminus(\{0\}\cup\{\lambda_m\})$,
   $$
   R'(x)=\sum_{m=0}^{\infty}\frac{2}{(\lambda_m-x)^2}-\frac{1}{x^2}.
   \tag{0.3}
   $$
   There are exactly two real critical points of $R$:
   * a unique $\lambda_c\in(0,\lambda_0)$ with $R'(\lambda_c)=0$, which is a strict minimum, $\theta_c:=R(\lambda_c)>0$;
   * a unique $\lambda_-=-t_-<0$, where $t_->0$ is the unique solution of
     $$
     \sum_{m=0}^{\infty}\frac{2t^2}{(\lambda_m+t)^2}=1,
     \tag{0.4}
     $$
     which is a strict maximum, $\theta_-:=R(\lambda_-)<0$.

   Moreover $\theta_->-m_0$ and
   $$
   R'>0\quad\text{on every gap }(\lambda_j,\lambda_{j+1}),\quad j\ge0,
   \qquad
   R'(x)\begin{cases}
   >0,&x<\lambda_- \text{ or } x>\lambda_c \text{ inside }(0,\lambda_0),\\
   <0,&\lambda_-<x<0\text{ or }0<x<\lambda_c.
   \end{cases}
   \tag{0.5}
   $$
2. **Real spectrum and Krein signature.** Let $\theta\in\mathbb R$ and $\theta\notin\{R(\mu_{2m}):m\ge1\}$. The spectrum of $S_\theta$ is discrete and consists of:
   * the simple eigenvalues $\mu_{2m}=(2m\pi)^{2s}$, $m\ge1$, with eigenvectors $(e_{2m},0)$ of positive norm $[(e_{2m},0),(e_{2m},0)]=1$ for every $\theta$;
   * for each $m\ge0$ exactly one simple real solution $\lambda\in(\lambda_m,\lambda_{m+1})$ of $R(\lambda)=\theta$, of positive norm;
   * in addition,
     - if $\theta>\theta_c$: two simple real roots in $(0,\lambda_0)$, one in $(0,\lambda_c)$ with $R'<0$ (negative norm) and one in $(\lambda_c,\lambda_0)$ with $R'>0$ (positive norm);
     - if $\theta=\theta_c$: the double root $\lambda_c$ (see item 4);
     - if $\theta_c>\theta>\theta_-$: no further real roots;
     - if $\theta=\theta_-$: the double root $\lambda_-$ (see item 4);
     - if $\theta<\theta_-$: one simple real root in $(\lambda_-,0)$ with $R'<0$ (negative norm), and, if $\theta>-m_0$, one further simple real root in $(-\infty,\lambda_-)$ with $R'>0$ (positive norm).

   If $\lambda\notin\{0,\lambda_m\}$ is real with $R(\lambda)=\theta$ and $R'(\lambda)\ne0$, then the eigenvector
   $$
   x_\lambda=\big(A_s(A_s-\lambda)^{-1}w,\,-1/\lambda\big),
   \qquad
   w:=\sum_{m=0}^{\infty}\frac{e_{2m+1}(1/2)}{\lambda_m}\,e_{2m+1}\in L^2(0,1),
   \tag{0.6}
   $$
   satisfies $S_\theta x_\lambda=\lambda x_\lambda$ and
   $$
   [x_\lambda,x_\lambda]=R'(\lambda).
   \tag{0.7}
   $$
3. **Nonreal spectrum; exact Krein window.** For every real $\theta$, $S_\theta$ has at most one pair of nonreal conjugate eigenvalues (and no Jordan blocks at nonreal eigenvalues). Moreover,
   $$
   S_\theta\text{ has a nonreal pair}\quad\Longleftrightarrow\quad \theta\in(\theta_-,\theta_c),
   \tag{0.8}
   $$
   and in that case the pair is exactly one simple conjugate pair $\{\lambda_+,\overline{\lambda_+}\}$ with $\lambda_+\in\mathbb C^+$. The nonreal pair satisfies
   $$
   \sum_{m=0}^{\infty}\frac{2}{|\lambda_m-\lambda_+|^2}=\frac{1}{|\lambda_+|^2}.
   \tag{0.9}
   $$
   For $\theta\notin(\theta_-,\theta_c)$ all eigenvalues are real. At $\theta=\infty$ the extension is the decoupled operator $S_\infty=A_s\oplus0$ on $D(A_s)\oplus\mathbb C$, with simple spectrum $\{0\}\cup\{\mu_k:k\ge1\}$; the eigenvalue $0$ has eigenvector $(0,1)$ of norm $-1$.
4. **Krein collision / exceptional points.** At $\theta=\theta_c$ (respectively $\theta=\theta_-$) the eigenvalue $\lambda_c$ (respectively $\lambda_-$) is a double eigenvalue with a size-two Jordan chain:
   $$
   x_c=\big(A_s(A_s-\lambda_c)^{-1}w,-1/\lambda_c\big),\qquad
   y_c=\big((A_s-\lambda_c)^{-1}A_s(A_s-\lambda_c)^{-1}w,\,1/\lambda_c^2\big),
   \tag{0.10}
   $$
   satisfies $S_{\theta_c}x_c=\lambda_c x_c$, $[x_c,x_c]=0$, $(S_{\theta_c}-\lambda_c)y_c=x_c$ and $y_c\in D(S_{\theta_c})$; similarly at $\lambda_-$ with $\theta_-$. On either side of the window the two colliding real eigenvalues have opposite Krein signature ($R'<0$ and $R'>0$); inside the window they are replaced by the neutral nonreal pair.
5. **Krein resolvent formula.** For $z\notin\sigma(A_s)\cup\{0\}$ and $R(z)\ne\theta$,
   $$
   (S_\theta-z)^{-1}(f,g)=(v,b),\qquad
   \begin{aligned}
   F(z)&:=E\big((A_s-z)^{-1}f\big),&
   \beta&:=-\frac{F(z)+g/z}{R(z)-\theta},\\
   v&:=(A_s-z)^{-1}f+\beta A_s(A_s-z)^{-1}w,&
   b&:=-\frac{g+\beta}{z},
   \end{aligned}
   \tag{0.11}
   $$
   where $E(u)=u(1/2)$. In particular $S_\theta$ has compact resolvent: $(S_\theta-z)^{-1}=(A_s-z)^{-1}\oplus(-1/z)$ plus a finite-rank (rank at most two) term.
6. **Exact negative directions.** The ambient space is a Pontryagin space of index $1$; the boundary space is a Krein space of signature $(1,1)$; the boundary form is $\bar d\beta'-\bar\beta d'$ in coordinates $(\beta,d)$. The unique negative square of the ambient metric is carried, for $\theta\notin\{\theta_-,\theta_c\}\cup(\theta_-,\theta_c)$, by the unique real eigenvalue with $R'<0$ (positive/negative Krein signature is the sign of $R'$), and for $\theta\in(\theta_-,\theta_c)$ by the real two-plane spanned by the nonreal pair; at the exceptional points $\theta=\theta_c,\theta_-$ the collision is neutral (the Jordan chain of item 4).

All constants are explicit as the unique solutions of (0.3)--(0.4); for $s=3/4$:
$$
m_0=0.606559522936266\ldots,\quad
\lambda_0=\pi^{3/2}=5.5683279968317\ldots,
$$
$$
\lambda_c=2.2927702530311\ldots,\quad \theta_c=0.6957553876192\ldots,
$$
$$
\lambda_-=-9.6369895352382\ldots,\quad \theta_-=-0.3569369056559\ldots.
$$
See `verify.py`/`verify_output.txt` for further values ($s=0.6,0.9$) and all checks.

---

## 1. The fractional operator and the Riesz vector

Throughout, inner products are antilinear in the first and linear in the second argument. Let $1/2<s<1$. The spectral fractional Dirichlet Laplacian $A_s$ is the positive self-adjoint operator with
$$
D(A_s)=\Big\{u\in L^2(0,1):\sum_{k\ge1}\mu_k^2|\langle u,e_k\rangle|^2<\infty\Big\},
\qquad
A_s u=\sum_{k\ge1}\mu_k\langle e_k,u\rangle e_k .
$$
The evaluation functional $E(u):=u(1/2)=\sum_k \langle e_k,u\rangle e_k(1/2)$ is well defined and bounded on $(D(A_s),\|\cdot\|_{A_s})$, because
$$
e_k(1/2)=
\begin{cases}
\sqrt2\,(-1)^{(k-1)/2},&k\text{ odd},\\
0,&k\text{ even},
\end{cases}
\qquad
\sum_{k\ge1}\frac{|e_k(1/2)|^2}{\mu_k^2}
=2\sum_{m=0}^\infty\frac{1}{\lambda_m^2}<\infty
\quad(4s>2).
\tag{1.1}
$$
Put
$$
w:=\sum_{m=0}^{\infty}\frac{e_{2m+1}(1/2)}{\lambda_m}\,e_{2m+1}
=\sqrt2\sum_{m=0}^{\infty}\frac{(-1)^m}{\lambda_m}\,e_{2m+1}\in L^2(0,1).
\tag{1.2}
$$
By (1.1), $\|w\|_{L^2}^2=2\sum_m\lambda_m^{-2}<\infty$, and for every $u\in D(A_s)$,
$$
\langle w,A_su\rangle
=\sum_{m\ge0}\frac{e_{2m+1}(1/2)}{\lambda_m}\,\lambda_m\langle e_{2m+1},u\rangle
=\sum_{k\ge1}e_k(1/2)\langle e_k,u\rangle
=E(u)=u(1/2).
\tag{1.3}
$$
In particular $w\notin D(A_s)$: if $w\in D(A_s)$ then
$\sum_k \mu_k^2|\langle w,e_k\rangle|^2=\sum_{k\ \mathrm{odd}}|e_k(1/2)|^2=\infty$, a contradiction. This non-domain membership is essential: it is what makes $D(S)$ dense below and gives the boundary quotient its two dimensions.

**Lemma 1 (density).** $D(S)$ defined in (0.1) is dense in $\mathsf H$.

*Proof.* Let $(f,b)\in\mathsf H$ satisfy $[(f,b),(u,E(u))]=0$ for all $u\in D(A_s)$. Then
$$
\langle f,u\rangle_{L^2}=\bar b\,E(u)=\bar b\,\langle w,A_su\rangle
\qquad\forall u\in D(A_s).
\tag{1.4}
$$
If $b\ne0$, choose a sequence $u_N\in D(A_s)$ with $E(u_N)=1$ and $\|u_N\|_{L^2}\to0$: indeed, let
$v_N:=\sum_{m=N}^{2N}\lambda_m^{-1}e_{2m+1}(1/2)\,e_{2m+1}\in D(A_s)$; then
$\|v_N\|_{L^2}^2=\sum_{m=N}^{2N}2/\lambda_m^2\to0$ while
$E(v_N)=\sum_{m=N}^{2N}2/\lambda_m\ge c\,N^{1-2s}\to\infty$ (since $1-2s<0$). Put $u_N:=v_N/E(v_N)$. Then (1.4) gives $|\bar b|=|\langle f,u_N\rangle|\le\|f\|\,\|u_N\|\to0$, so $b=0$. Hence $f\perp D(A_s)$, and $D(A_s)$ is dense in $L^2$; therefore $f=0$. $\square$

---

## 2. Krein adjoint and boundary form

Define
$$
D(S^\dagger):=\big\{(v_0+\beta w,b):\ v_0\in D(A_s),\ \beta,b\in\mathbb C\big\},
\qquad
S^\dagger(v_0+\beta w,b):=(A_sv_0,-\beta).
\tag{2.1}
$$

**Lemma 2.** $S^\dagger$ is the Krein adjoint of $S$: $y\in D(S^\dagger)$ if and only if there exists $f\in\mathsf H$ with $[Sx,y]=[x,f]$ for all $x\in D(S)$, and then $f=S^\dagger y$.

*Proof.* Let $x=(u,E(u))\in D(S)$, so $Sx=(A_su,0)$. For $y=(v,b)\in\mathsf H$,
$$
[Sx,y]=\langle A_su,v\rangle_{L^2}.
\tag{2.2}
$$
Suppose $f=(g,d)\in\mathsf H$ satisfies $[x,f]=\langle u,g\rangle-\overline{E(u)}\,d$ for all $u\in D(A_s)$. Since $\overline{E(u)}=\langle A_su,w\rangle$ by (1.3), we get
$$
\langle A_su,v\rangle=\langle u,g\rangle-d\,\langle A_su,w\rangle
=\langle A_su,\,(A_s^{-1}g)-d\,w\rangle
\qquad\forall u\in D(A_s).
\tag{2.3}
$$
As $A_s(D(A_s))=L^2$, this is equivalent to $v=A_s^{-1}g-d\,w$. Put $v_0:=A_s^{-1}g\in D(A_s)$ and $\beta:=-d$. Then $y=(v_0+\beta w,b)$ and $f=(g,d)=(A_sv_0,-\beta)=S^\dagger y$. Conversely, for such $y$ and any $x=(u,E(u))\in D(S)$,
$$
[Sx,y]=\langle A_su,v_0+\beta w\rangle
=\langle A_su,v_0\rangle+\beta\langle A_su,w\rangle
=\langle u,A_sv_0\rangle+\beta\overline{E(u)}
=[x,(A_sv_0,-\beta)],
\tag{2.4}
$$
because $[x,S^\dagger y]=\langle u,A_sv_0\rangle-\overline{E(u)}(-\beta)$. Finally, $S^\dagger$ is closed: if $x_n=(v_{0,n}+\beta_n w,b_n)\to x=(v,b)$ and $S^\dagger x_n=(A_sv_{0,n},-\beta_n)\to(f,-\beta)$, then $v_{0,n}=A_s^{-1}(A_sv_{0,n})\to A_s^{-1}f\in D(A_s)$ and $\beta_n\to\beta$, so $v=A_s^{-1}f+\beta w\in D(S^\dagger)$ and $S^\dagger x=(f,-\beta)$. $\square$

For $x=(v_0+\beta w,b)$, $y=(v_0'+\beta'w,b')\in D(S^\dagger)$ set
$p:=E(v_0)$, $p':=E(v_0')$, and define the boundary form
$$
\Omega(x,y):=[S^\dagger x,y]-[x,S^\dagger y].
\tag{2.5}
$$
A direct computation using (1.3) gives
$$
\Omega(x,y)=\bar p\,\beta'-\bar\beta\,p'+\bar\beta\,b'-\bar b\,\beta'.
\tag{2.6}
$$
Let $d:=p-b$. Substituting $p=d+b$ yields
$$
\Omega(x,y)=\bar d\,\beta'-\bar\beta\,d'.
\tag{2.7}
$$
Thus $\Omega$ vanishes identically on the subspace $\{d=\beta=0\}=\{p=b,\ \beta=0\}$; this subspace is precisely $D(S)$ expressed in the coordinates $(v_0,\beta,b)$ (indeed $D(S)$ consists of $\beta=0$ and $a=b=E(u)=p$). Hence $\Omega$ descends to the quotient $D(S^\dagger)/D(S)\cong\mathbb C^2$ with coordinates $(\beta,d)$, where it takes the standard symplectic form $\bar d\beta'-\bar\beta d'$.

Equip $\mathbb C^2_{(\beta,d)}$ with the Hermitian form
$$
h\big((\beta,d),(\beta',d')\big):=i\,\Omega=i(\bar d\,\beta'-\bar\beta\,d').
\tag{2.8}
$$
Its matrix in the basis $(1,0),(0,1)$ is $\begin{pmatrix}0&-i\\ i&0\end{pmatrix}$, which has eigenvalues $\pm1$. Thus $(\mathbb C^2,h)$ is a Krein space of signature $(1,1)$, i.e. the Pontryagin space $\Pi_1$. A line $L\subset\mathbb C^2$ is $h$-neutral iff $\Omega$ vanishes on $L$.

**Theorem A (classification of self-adjoint extensions).** For every $\theta\in\mathbb R\cup\{\infty\}$ define
$$
D(S_\theta):=\Big\{(v_0+\beta w,b)\in D(S^\dagger):
\begin{cases}
E(v_0)-b=\theta\beta,&\theta\in\mathbb R,\\
\beta=0,&\theta=\infty
\end{cases}\Big\},
\qquad
S_\theta:=S^\dagger\big|_{D(S_\theta)}.
\tag{2.9}
$$
Then:
1. $S_\theta$ is a closed, densely defined, $[\cdot,\cdot]$-self-adjoint extension of $S$ for every $\theta\in\mathbb R\cup\{\infty\}$.
2. Every $[\cdot,\cdot]$-self-adjoint extension $T$ of $S$ equals $S_\theta$ for a unique $\theta\in\mathbb R\cup\{\infty\}$.
3. $S_\theta$ is $[\cdot,\cdot]$-symmetric if and only if $\theta\in\mathbb R\cup\{\infty\}$; for $\theta\in\mathbb C\setminus\mathbb R$ the boundary condition in (2.9) gives a non-symmetric operator with boundary defect $\Omega(x,y)=(\bar\theta-\theta)\bar\beta\beta'$.

*Proof.* (1) $D(S_\theta)\supset D(S)$ is dense by Lemma 1. Since $S^\dagger$ is closed and the boundary condition is continuous in the graph norm of $S^\dagger$ (as $E(v_0)=\langle w,A_sv_0\rangle$), $S_\theta$ is closed. Symmetry: for $x,y\in D(S_\theta)$, (2.7) gives
$\Omega(x,y)=\bar d\beta'-\bar\beta d'=\bar\theta\bar\beta\beta'-\bar\beta\theta\beta'=(\bar\theta-\theta)\bar\beta\beta'$ (with the obvious interpretation $\beta=0$ for $\theta=\infty$), which vanishes for real $\theta$ and for $\theta=\infty$. Hence $[S_\theta x,y]=[x,S_\theta y]$. To prove self-adjointness it remains to show $D(S_\theta^\dagger)\subset D(S_\theta)$. Since $S\subset S_\theta=S_\theta^\dagger$ (symmetry plus $S\subset S_\theta$), we have $S_\theta^\dagger\subset S^\dagger$. Let $y\in D(S_\theta^\dagger)$ with boundary coordinates $(\beta',d')$. For all $x\in D(S_\theta)$,
$\Omega(x,y)=[S_\theta x,y]-[x,S_\theta y]=0$. Therefore the vector $(\beta',d')$ is $\Omega$-orthogonal to the neutral line $\{d=\theta\beta\}$; but the $\Omega$-orthogonal complement of a maximal isotropic line in a two-dimensional symplectic space is the line itself. Hence $(\beta',d')$ satisfies $d'=\theta\beta'$, i.e. $y\in D(S_\theta)$. Thus $D(S_\theta^\dagger)=D(S_\theta)$ and $S_\theta$ is self-adjoint.

(2) Let $T$ be a $[\cdot,\cdot]$-self-adjoint extension of $S$. Then $S\subset T=T^\dagger\subset S^\dagger$. The quotient $L_T:=D(T)/D(S)$ is a complex subspace of $D(S^\dagger)/D(S)\cong\mathbb C^2$. For $x,y\in D(T)$, symmetry of $T$ gives $\Omega(x,y)=0$; hence $L_T$ is isotropic for $\Omega$ (equivalently $h$-neutral). Maximality of $T=T^\dagger$ means $L_T$ is maximal isotropic. The maximal isotropic subspaces of $(\mathbb C^2,\Omega)$ are the complex lines: all lines $\{d=\theta\beta\}$ with the isotropy condition $(\bar\theta-\theta)\bar\beta\beta'=0$ forcing $\theta\in\mathbb R$, and the line $\{\beta=0\}$ corresponding to $\theta=\infty$. Thus $T=S_\theta$.

(3) The same boundary computation shows $\Omega(x,y)=(\bar\theta-\theta)\bar\beta\beta'$ on $D(S_\theta)$ for finite complex $\theta$; this vanishes for all $x,y$ iff $\theta\in\mathbb R$. $\square$

**Remark 2.1.** The four boundary quantities of the fractional Sturm–Liouville point interaction are encoded here by the two coordinates $(\beta,d)$ after quotienting by $D(S)$. The requirement that a boundary condition be self-adjoint in the Krein space is exactly the condition that the corresponding line be neutral for the indefinite form $h$, not merely a complex line — this is the central difference from the Hilbert-space case, where all Lagrangian planes are real.

---

## 3. Weyl function, Herglotz kernel, and Krein resolvent formula

For $z\in\mathbb C\setminus(\{0\}\cup\{\lambda_m\})$ define $m(z),Q(z),R(z)$ by (0.2). Since $2s>1$, the series for $m$ converges absolutely; since $4s>2$, the series for $Q$ converges absolutely and uniformly on compact sets avoiding the poles.

**Lemma 3 (Herglotz properties).**
1. $m$ and $Q$ are Herglotz: $\operatorname{Im}m(z)>0$, $\operatorname{Im}Q(z)>0$ for $\operatorname{Im}z>0$, and $Q(\bar z)=\overline{Q(z)}$, $Q(0)=0$.
2. $Q(z)=\int_{\mathbb R}\big(\frac1{t-z}-\frac1t\big)\,d\mu(t)$ with the positive measure $\mu=\sum_{m\ge0}2\,\delta_{\lambda_m}$ satisfying $\int t^{-1}d\mu=m_0<\infty$.
3. The Schur kernel
   $$
   K_Q(z,w):=\frac{Q(z)-\overline{Q(w)}}{z-\bar w}
   =\sum_{m=0}^{\infty}\frac{2}{(\lambda_m-z)(\lambda_m-\bar w)}
   \qquad(z,w\in\mathbb C^+)
   \tag{3.1}
   $$
   is positive definite, and $K_Q(z,z)=\operatorname{Im}Q(z)/\operatorname{Im}z$.
4. $R(x)\to -m_0$ as $x\to-\infty$.

*Proof.* For $z=u+iv$ with $v>0$,
$\operatorname{Im}\frac{2}{\lambda_m-z}=\frac{2v}{(\lambda_m-u)^2+v^2}>0$, and the sum is locally uniformly convergent because $2s>1$; this gives $\operatorname{Im}m>0$. The identity $Q=m-m_0$ and the partial-fraction identity
$\frac{2z}{\lambda_m(\lambda_m-z)}=\frac{2}{\lambda_m-z}-\frac{2}{\lambda_m}$
give (2). (3) follows by direct algebra:
$$
Q(z)-\overline{Q(w)}
=Q(z)-Q(\bar w)
=(z-\bar w)\sum_{m=0}^{\infty}\frac{2}{(\lambda_m-z)(\lambda_m-\bar w)}.
$$
Positivity follows because for finite sums $\sum_i c_i$ one has
$\sum_{i,j}\bar c_i c_j K_Q(z_i,z_j)
=\sum_{m\ge0}2\big|\sum_i c_i/(\lambda_m-z_i)\big|^2\ge0$.
For (4), put $x=-t$ with $t\to+\infty$. Then
$ig|R(-t)+m_0ig|\le \sum_m 2/(\lambda_m+t)+1/t\le 2m_0/t+1/t\to0$,
since $m_0=\sum_m 2/\lambda_m<\infty$. $\square$

**Lemma 4 (Krein resolvent formula).** Let $\theta\in\mathbb R$ and $z\in\mathbb C$ with $z\notin\sigma(A_s)\cup\{0\}$ and $R(z)\ne\theta$. Then $z\in\rho(S_\theta)$ and $(S_\theta-z)^{-1}$ is given by (0.11).

*Proof.* Let $y=(f,g)\in\mathsf H$ and define $(\beta,v,b)$ by (0.11), where
$F(z)=E((A_s-z)^{-1}f)$. (All quantities are well defined: $(A_s-z)^{-1}w\in D(A_s)$ and $A_s(A_s-z)^{-1}w=(I+z(A_s-z)^{-1})w\in L^2$.) Put $v_0:=(A_s-z)^{-1}f+z\beta(A_s-z)^{-1}w\in D(A_s)$ and $x:=(v_0+\beta w,b)\in D(S^\dagger)$ (the decomposition is the one used in (2.1), i.e. $\beta$ is the coefficient of $w$). Then
$$
E(v_0)=F(z)+z\beta\,E\big((A_s-z)^{-1}w\big).
$$
By (1.3),
$E\big((A_s-z)^{-1}w\big)=\langle w,A_s(A_s-z)^{-1}w\rangle
=\sum_{m\ge0}\frac{2}{\lambda_m(\lambda_m-z)}=\Phi(z)$,
so $z\Phi(z)=Q(z)$. Since $(A_s-z)v_0=f+z\beta w$, we get
$A_sv_0-zv_0-z\beta w=f$; as $v=v_0+\beta w$, this is $A_sv_0-zv=f$. Also
$-\beta-zb=-\beta+g+\beta=g$. Finally, using the definition of $\beta$,
$$
E(v_0)-b=F+z\beta\Phi+\frac{g+\beta}{z}
=\left(F+\frac gz\right)+\beta\left(Q+\frac1z\right)
=\left(F+\frac gz\right)+\beta R
=\theta\beta
$$
because $\beta=-(F+g/z)/(R-\theta)$. Thus $x\in D(S_\theta)$ and $(S_\theta-z)x=y$. Uniqueness of the solution follows since the construction is forced by the three equations. The map $(f,g)\mapsto x$ is bounded (the coefficients involve bounded functionals and resolvents of $A_s$), so $z\in\rho(S_\theta)$. The apparent pole at $z=0$ cancels: directly, at $z=0$ the equation $S_\theta x=(f,g)$ has the unique solution $x=(A_s^{-1}f-gw,\,E(A_s^{-1}f)+\theta g)\in D(S_\theta)$, so $0\in\rho(S_\theta)$. $\square$

Because $(S_\theta-z)^{-1}=(A_s-z)^{-1}\oplus(-1/z)$ plus a finite-rank term, $S_\theta$ has compact resolvent for every finite real $\theta$. Hence its spectrum is discrete and consists of eigenvalues.

**Lemma 5 (eigenvalue equation).** Let $\theta\in\mathbb R$.
1. The eigenvalues of $S_\theta$ are the numbers $\mu_{2m}$ ($m\ge1$) and the numbers $\lambda\in\mathbb C\setminus(\{0\}\cup\{\lambda_m\})$ satisfying
   $$
   R(\lambda)=\theta,
   \tag{3.2}
   $$
   together with the even $\mu_{2k}$ for which $R(\mu_{2k})=\theta$ (an extra algebraic multiplicity at most one).
2. For $\lambda$ satisfying (3.2) with $R'(\lambda)\ne0$, the vector (0.6) is an eigenvector, and (0.7) holds.
3. $S_\infty=A_s\oplus0$ on $D(A_s)\oplus\mathbb C$; its spectrum is $\{0\}\cup\{\mu_k:k\ge1\}$.

*Proof.* Write an eigenvector as $x=(v_0+\beta w,b)\in D(S_\theta)$, so $S_\theta x=(A_sv_0,-\beta)=\lambda(v_0+\beta w,b)$. Thus
$$
A_sv_0=\lambda(v_0+\beta w),\qquad -\beta=\lambda b,\qquad E(v_0)-b=\theta\beta.
\tag{3.3}
$$
If $\beta=0$, then $\lambda b=0$, $E(v_0)=b$, and $A_sv_0=\lambda v_0$ with $v_0\in D(A_s)$. For $\lambda\ne0$, $b=0$ and $v_0$ is an eigenvector of $A_s$ at $\lambda=\mu_k$ with $E(v_0)=0$, which forces $k$ even ($\mu_{2m}$). For $\lambda=0$, $v_0=0$ and then $b=0$.

If $\beta\ne0$, then $\lambda\ne0$, $b=-\beta/\lambda$, and $E(v_0)=(\theta-1/\lambda)\beta$. If $\lambda\notin\sigma(A_s)$, then $v_0=\lambda\beta(A_s-\lambda)^{-1}w$, and (1.3) gives
$E(v_0)=\lambda\beta\,E((A_s-\lambda)^{-1}w)=\beta\,Q(\lambda)$, leading to $Q(\lambda)=\theta-1/\lambda$, i.e. (3.2). If $\lambda=\mu_k$, solvability of $(A_s-\mu_k)v_0=\mu_k\beta w$ requires $\langle e_k,w\rangle=0$ i.e. $k$ even, and then (3.2) follows from the regular part; this gives the extra multiplicity possibility for even $\mu_{2k}$. Finally, for $\theta=\infty$, $D(S_\infty)=\{(v_0,b):v_0\in D(A_s),b\in\mathbb C\}$ and $S_\infty(v_0,b)=(A_sv_0,0)$, whose spectrum is immediate. Part (2): with $\beta=1$, $v_0=\lambda(A_s-\lambda)^{-1}w$, so $v=v_0+w=A_s(A_s-\lambda)^{-1}w$, $b=-1/\lambda$, giving (0.6); and
$$
[x_\lambda,x_\lambda]
=\|A_s(A_s-\lambda)^{-1}w\|^2-\frac1{\lambda^2}
=\sum_{m\ge0}\frac{2}{(\lambda_m-\lambda)^2}-\frac1{\lambda^2}
=R'(\lambda),
\tag{3.4}
$$
using $\|A_s(A_s-\lambda)^{-1}w\|^2=\sum_{m\ge0}|e_{2m+1}(1/2)|^2/(\lambda_m-\lambda)^2=\sum_m 2/(\lambda_m-\lambda)^2$. $\square$

---

## 4. Real critical points and Krein signature

**Lemma 6.** Let $R$ be as in (0.2) and $R'$ as in (0.3) on $\mathbb R\setminus(\{0\}\cup\{\lambda_m\})$.
1. On $(0,\lambda_0)$, $R''(x)=\sum_{m\ge0}\frac{4}{(\lambda_m-x)^3}+\frac{2}{x^3}>0$; $R'(0+)=-\infty$ and $R'(\lambda_0-)=+\infty$. Hence there is a unique $\lambda_c\in(0,\lambda_0)$ with $R'(\lambda_c)=0$; it is a strict minimum, $\theta_c=R(\lambda_c)>0$.
2. On every gap $(\lambda_j,\lambda_{j+1})$, $j\ge0$, one has $R'(x)>0$.
3. On $(-\infty,0)$ there is a unique $t_->0$ solving (0.4) and with $\lambda_-:=-t_-$ one has $R'(x)>0$ on $(-\infty,\lambda_-)$, $R'(x)<0$ on $(\lambda_-,0)$; $\lambda_-$ is a strict maximum with $\theta_-=R(\lambda_-)<0$, and $\theta_->-m_0$. Moreover $R''(\lambda_-)<0$.
4. $R$ is strictly increasing from $-\infty$ to $+\infty$ on each gap $(\lambda_j,\lambda_{j+1})$, $j\ge0$; on $(0,\lambda_0)$ it decreases from $+\infty$ to $\theta_c$ on $(0,\lambda_c)$ and increases from $\theta_c$ to $+\infty$ on $(\lambda_c,\lambda_0)$; on $(-\infty,0)$ it increases from $-m_0$ to $\theta_-$ on $(-\infty,\lambda_-)$ and decreases from $\theta_-$ to $-\infty$ on $(\lambda_-,0)$.

*Proof.* The derivative formula (0.3) is immediate from (0.2). For (1): $R''>0$ on $(0,\lambda_0)$ and the boundary limits follow from the term $2/(\lambda_0-x)^2$ and $-1/x^2$. Since every term of $R(x)=\sum 2x/[\lambda_m(\lambda_m-x)]+1/x$ is positive for $x\in(0,\lambda_0)$, $\theta_c>0$.

For (2), fix $x\in(\lambda_j,\lambda_{j+1})$, put $d:=\lambda_{j+1}-\lambda_j$ and $t:=(x-\lambda_j)/d\in(0,1)$, so $x=\lambda_j+td>td$. Keeping the two terms $m=j,j+1$ in $Q'(x)=\sum 2/(\lambda_m-x)^2$,
$$
x^2Q'(x)\ge x^2\left(\frac{2}{t^2d^2}+\frac{2}{(1-t)^2d^2}\right)
> 2t^2\left(\frac1{t^2}+\frac1{(1-t)^2}\right)
=2+\frac{2t^2}{(1-t)^2}>2>1.
$$
Hence $x^2R'(x)=x^2Q'(x)-1>1>0$.

For (3), put $x=-t$, $t>0$, and
$$
g(t):=\sum_{m=0}^{\infty}\frac{2t^2}{(\lambda_m+t)^2}.
$$
Each summand $2(t/(\lambda_m+t))^2$ is strictly increasing in $t$, and $g(0)=0$, $g(t)\to\infty$ as $t\to\infty$ (for $t\ge\lambda_m$ each summand is at least $1/2$, and the number of such $m$ tends to infinity). Hence there is a unique $t_->0$ with $g(t_-)=1$. Since
$R'(-t)=\frac1{t^2}(g(t)-1)$, the sign assertions follow. For $x<0$ all terms of $Q$ and $1/x$ are negative, so $\theta_-<0$. To see $\theta_->-m_0$, note that $R(-t)+m_0=\int_t^\infty (g(s)-1)/s^2\,ds$ (from $dR(-t)/dt=(1-g(t))/t^2$ and $R(-\infty)=-m_0$), and $g(s)>1$ for $s>t_-$. Finally, to prove $R''(\lambda_-)<0$, write $x_m:=t_-/(\lambda_m+t_-)\in(0,1)$; then $\sum_m 2x_m^2=1$ and
$$
R''(-t_-)=\sum_{m\ge0}\frac{4}{(\lambda_m+t_-)^3}-\frac{2}{t_-^3}
=\frac4{t_-^3}\left(\sum_{m\ge0}x_m^3-\frac12\right).
$$
Since $0<x_m<1$, $x_m^3<x_m^2$, so $\sum x_m^3<\sum x_m^2=\frac12$; hence $R''(\lambda_-)<0$.

Part (4) collects the monotonicity and the limits at the poles: near $\lambda_m$, $R(x)\sim2/(\lambda_m-x)$, so $R\to+\infty$ as $x\uparrow\lambda_m$ and $R\to-\infty$ as $x\downarrow\lambda_m$; at $0$, $R(x)\sim1/x$; as $x\to-\infty$, $R\to-m_0$ by Lemma 3(4). $\square$

**Corollary 7 (sign characteristic).** For real $\lambda\notin\{0,\lambda_m\}$ with $R(\lambda)=\theta$ and $R'(\lambda)\ne0$, the Krein norm of the eigenvector $x_\lambda$ is $R'(\lambda)$; hence its Krein signature is the sign of $R'(\lambda)$. In particular, for $\theta\notin(\theta_-,\theta_c)$ there is exactly one negative-norm simple real eigenvalue:
- for $\theta>\theta_c$: the root in $(0,\lambda_c)$;
- for $\theta<\theta_-$: the root in $(\lambda_-,0)$.
All other real eigenvalues (excluding the dark even modes, which have norm $+1$) have positive norm; for $\theta\in(\theta_-,\theta_c)$ all real eigenvalues have positive norm.

*Proof.* Formula (3.4) and Lemma 6; the dark modes have $[(e_{2m},0),(e_{2m},0)]=1$. $\square$

---

## 5. Nonreal zeros of $R-\theta$

Recall $R(z)=Q(z)+1/z=m(z)-m_0+1/z$.

**Lemma 8 (at most one zero in $\mathbb C^+$; imaginary-part identity).**
Let $\theta\in\mathbb R$.
1. For every $z\in\mathbb C^+$ with $R(z)=\theta$,
   $$
   \sum_{m=0}^{\infty}\frac{2}{|\lambda_m-z|^2}=\frac1{|z|^2},
   \qquad
   \theta+m_0=\sum_{m=0}^{\infty}\frac{2\lambda_m}{|\lambda_m-z|^2}>0.
   \tag{5.1}
   $$
2. If $z,w\in\mathbb C^+$ both satisfy $R(z)=R(w)=\theta$, then $z=w$. Consequently the equation $R(\lambda)=\theta$ has at most one zero in $\mathbb C^+$, counted with multiplicity, for every $\theta\in\mathbb R$.
3. In particular $N(\theta):=\#\{\text{zeros of }R-\theta\text{ in }\mathbb C^+\}=0$ whenever $\theta\le-m_0$.

*Proof.* (1) Write $z=u+iv$, $v>0$. Since $R(z)=Q(z)+1/z$ is real,
$$
0=\operatorname{Im}R(z)=\operatorname{Im}Q(z)-\frac{v}{|z|^2}
=v\left(\sum_{m\ge0}\frac{2}{|\lambda_m-z|^2}-\frac1{|z|^2}\right),
$$
which gives the first identity in (5.1). For the second,
$Q(z)=m(z)-m_0$ and $R(z)+m_0=m(z)+1/z$ is real, so
$$
\theta+m_0=\operatorname{Re}\big(m(z)+1/z\big)
=\sum_{m\ge0}\frac{2(\lambda_m-u)}{|\lambda_m-z|^2}+\frac{u}{|z|^2}
=\sum_{m\ge0}\frac{2\lambda_m}{|\lambda_m-z|^2}>0,
$$
where the first identity of (5.1) was used in the last step.

(2) Let $z,w\in\mathbb C^+$ satisfy $R(z)=R(w)=\theta$. Then
$Q(z)-Q(\bar w)=1/\bar w-1/z=(z-\bar w)/(z\bar w)$, so
$K_Q(z,w)=1/(z\bar w)$. Moreover $K_Q(z,z)=\operatorname{Im}Q(z)/\operatorname{Im}z=1/|z|^2$ and similarly $K_Q(w,w)=1/|w|^2$. Hence
$|K_Q(z,w)|^2=K_Q(z,z)K_Q(w,w)$: equality in the Cauchy–Schwarz inequality for the positive kernel (3.1). In the positive kernel $K_Q(z,w)=\sum_m 2/[(\lambda_m-z)(\lambda_m-\bar w)]$, equality holds iff the vectors
$u_m:=\sqrt2/(\lambda_m-z)$ and $v_m:=\sqrt2/(\lambda_m-w)$ are linearly dependent in $\ell^2$:
$u=c\,v$ for some $c\in\mathbb C$. Thus $\lambda_m-w=c(\lambda_m-z)$ for all $m\ge0$. Since the $\lambda_m$ are distinct and infinite, necessarily $c=1$ and $w=z$. (Multiplicity.) A zero $z\in\mathbb C^+$ of $R-\theta$ is automatically simple. Indeed, if its multiplicity were $m\ge2$, then for small real $\varepsilon$ Rouché's theorem in a small disk $D(z,\rho)\subset\mathbb C^+$ would give $m\ge2$ distinct zeros of $R-(\theta+\varepsilon)$ in $\mathbb C^+$ (for a generic $\varepsilon$), contradicting the just-proved uniqueness of distinct zeros. $\square$

**Lemma 9 (boundedness of the level set).** The set
$$
\{z\in\mathbb C^+:\operatorname{Im}R(z)=0\}
$$
is bounded. Consequently no sequence of nonreal zeros of $R-\theta$ with bounded $\theta$ can escape to infinity.

*Proof.* For $z\in\mathbb C^+$, using (5.1) (or directly),
\[
|z|^2\sum_{m\ge0}\frac{2}{|\lambda_m-z|^2}
\]
is bounded below by the contribution of the tail $\lambda_m>2|z|$:
$$
|z|^2\sum_{\lambda_m>2|z|}\frac{2}{|\lambda_m-z|^2}
\ge |z|^2\sum_{\lambda_m>2|z|}\frac{2}{(\lambda_m+|z|)^2}
\ge \frac{8}{9}|z|^2\sum_{\lambda_m>2|z|}\frac1{\lambda_m^2}.
$$
Let $R=|z|$ and let $M(R)$ be the least $m$ with $\lambda_m>2R$. Since $\lambda_m=((2m+1)\pi)^{2s}\ge(2m\pi)^{2s}$, all $m<M(R)$ satisfy $(2m\pi)^{2s}\le2R$, so $M(R)\ge cR^{1/(2s)}$ for large $R$. On the other hand, for $m\ge1$ one has $(2m+1)\le3m$, hence $\lambda_m\le(3\pi m)^{2s}$ and
$$
\sum_{m\ge M(R)}\frac1{\lambda_m^2}
\ge \frac{1}{(3\pi)^{4s}}\sum_{m\ge M(R)}m^{-4s}
\ge \frac{1}{(3\pi)^{4s}}\int_{M(R)}^{\infty}x^{-4s}\,dx
=c\,M(R)^{1-4s}
\ge c'\,R^{(1-4s)/(2s)}=c'\,R^{1/(2s)-2}.
$$
Therefore
$$
|z|^2\sum_{m\ge0}\frac{2}{|\lambda_m-z|^2}
\ge C R^2 R^{1/(2s)-2}=C R^{1/(2s)}\longrightarrow\infty .
$$
Since every nonreal zero of $R-\theta$ lies on $\{\operatorname{Im}R=0\}$ by Lemma 8(1), the result follows. $\square$

**Lemma 10 (constancy away from critical values).** Let $I\subset\mathbb R$ be an open interval containing neither $\theta_-$ nor $\theta_c$. Then $N(\theta)$ is constant on $I$.

*Proof.* Let $\theta_0\in I$. Zeros of $R-\theta$ in $\mathbb C^+$ cannot accumulate at infinity by Lemma 9, and can leave $\mathbb C^+$ only by converging to a real point $x$ with $R(x)=\theta_0$. If $R'(x)\ne0$, then $R$ is a local biholomorphism near $x$ mapping $\mathbb R$ to $\mathbb R$; for $\theta$ close to $\theta_0$ the equation $R(\lambda)=\theta$ has a unique local solution near $x$, and it is real (because the real equation has a simple local solution and the inverse branch is real on the real axis). Hence nonreal zeros cannot cross the real axis at a regular point. The only real points with $R'(x)=0$ are $\lambda_-,\lambda_c$ by Lemma 6. Since $\theta_0\notin\{\theta_-, \theta_c\}$, all zeros are simple and stay away from the real axis and infinity for $\theta$ in a neighborhood of $\theta_0$; the argument principle (or the implicit function theorem) gives constancy of $N$. $\square$

**Lemma 11 (local Rouché at the critical points).**
1. $R-\theta_c$ has a double zero at $\lambda_c$ and no other zero in a small disk $D(\lambda_c,\rho)$; for $\theta<\theta_c$ sufficiently close to $\theta_c$ there are exactly two zeros of $R-\theta$ in $D(\lambda_c,\rho)$ and they are nonreal conjugate, so $N(\theta)=1$.
2. $R-\theta_-$ has a double zero at $\lambda_-$ and no other zero in a small disk $D(\lambda_-,\rho)$; for $\theta<\theta_-$ sufficiently close to $\theta_-$ the two zeros in that disk are real (one on either side of $\lambda_-$), so $N(\theta)=0$; for $\theta>\theta_-$ sufficiently close to $\theta_-$ the two zeros in that disk are nonreal conjugate, so $N(\theta)=1$.

*Proof.* Since $R'(\lambda_c)=0$ and $R''(\lambda_c)>0$, we have $R(\lambda)-\theta_c=\frac12R''(\lambda_c)(\lambda-\lambda_c)^2+O((\lambda-\lambda_c)^3)$ in a small disk $D(\lambda_c,\rho)$, and $R-\theta_c\ne0$ on $\partial D$. Shrinking $\rho$ if necessary, $|R(\lambda)-\theta_c|\ge c\rho^2$ on $\partial D$ with $c>0$. For $|\theta-\theta_c|<c\rho^2/2$, Rouché's theorem gives exactly two zeros of $R-\theta$ in $D$, counted with multiplicity. For $\theta<\theta_c$, there are no real zeros in $(0,\lambda_0)$ (Lemma 6: $R\ge\theta_c$ there), so the two zeros in $D$ are nonreal conjugate and exactly one lies in $\mathbb C^+$; since Lemma 8(2) bounds the total number of distinct zeros in $\mathbb C^+$ by one, we get $N(\theta)=1$. At $\theta=\theta_c$ the two zeros coalesce at $\lambda_c$ with multiplicity two. The same proof with $R''(\lambda_-)<0$ gives the statements at $\theta_-$: for $\theta<\theta_-$ close, the two zeros near $\lambda_-$ are real because $R(\lambda)=\theta$ has one solution on each side of the strict maximum (Lemma 6), so there is no nonreal zero in the disk; for $\theta>\theta_-$ close, there is no real root near $\lambda_-$ and the two zeros in the disk form a conjugate pair, so $N(\theta)=1$ by Lemma 8(2) (one zero in $\mathbb C^+$ inside the disk, and at most one overall). $\square$

**Lemma 12 (large $|\theta|$).** $N(\theta)=0$ for $|\theta|$ sufficiently large.

*Proof.* By Lemma 9, any zero $z$ of $R-\theta$ in $\mathbb C^+$ satisfies $|z|\le R_0$ (independent of $\theta$). If there were a sequence $|\theta_n|\to\infty$ with zeros $z_n\in\mathbb C^+$, a subsequence would converge to some $z\in\overline{\mathbb C^+}$ with $|z|\le R_0$. We cannot have $z\in\mathbb C^+$ because $R(z)$ is finite while $R(z_n)=\theta_n\to\infty$. Hence $z\in\mathbb R$. Since $R$ is finite on $\mathbb R\setminus(\{0\}\cup\{\lambda_m\})$ and $R(z_n)\to\infty$, $z$ must be a pole: $z=0$ or $z=\lambda_m$.

Near a distant pole $p\in\{0,\lambda_m\}$, write $R(\zeta)=c_p/(\zeta-p)+H_p(\zeta)$ with $c_p\in\mathbb R\setminus\{0\}$ and $H_p$ holomorphic in a fixed small disk $|\zeta-p|<\rho$. For $|\theta|$ large, compare $f(\zeta)=R(\zeta)-\theta$ with $g(\zeta)=c_p/(\zeta-p)-\theta$ on the circle $|\zeta-p|=\rho$. On this circle $|g(\zeta)|\ge|\theta|-|c_p|/\rho\to\infty$, whereas $|H_p(\zeta)|\le M_p$; Rouché gives exactly one zero of $f$ in the disk. The disk is symmetric about the real axis and $f$ is real on $\mathbb R$; moreover $g$ has its unique zero at $p+c_p/\theta\in\mathbb R$. If the zero of $f$ were nonreal, its conjugate would be a second zero in the disk, contradiction. Hence the zero is real. As every zero must lie in one of finitely many such disks (for $|\theta|$ large, since $|z|\le R_0$ and $R(\zeta)-\theta\ne0$ outside a compact set of poles), all zeros are real and $N(\theta)=0$. $\square$

---

## 6. Main spectral theorem

**Theorem B.** Let $1/2<s<1$, $\theta\in\mathbb R$, and let $\theta_c,\theta_-$ be the numbers of Lemma 6.
1. $S_\theta$ has compact resolvent; its spectrum is discrete.
2. The number $N(\theta)$ of zeros of $R(\lambda)=\theta$ in $\mathbb C^+$ (counting multiplicity) is
   $$
   N(\theta)=
   \begin{cases}
   1,&\theta_-\!<\theta<\theta_c,\\
   0,&\theta\notin(\theta_-,\theta_c).
   \end{cases}
   \tag{6.1}
   $$
   Thus $S_\theta$ has exactly one pair of nonreal conjugate eigenvalues if and only if $\theta\in(\theta_-,\theta_c)$, and all eigenvalues are real otherwise.
3. For $\theta\notin\{\theta_-, \theta_c\}\cup\{R(\mu_{2m}):m\ge1\}$ the spectrum is simple, real except for the pair in (6.1), and consists precisely of the dark modes $\mu_{2m}$ ($m\ge1$, positive norm) together with the unique root of $R(\lambda)=\theta$ in each gap $(\lambda_j,\lambda_{j+1})$, $j\ge0$, and possibly the two additional roots in $(0,\lambda_0)$ (if $\theta>\theta_c$) or the two negative roots (if $\theta<\theta_-$), as listed in the Main Theorem.
4. At $\theta=\theta_c$ the vector (0.10) satisfies the Jordan-chain identities
   $$
   S_{\theta_c}x_c=\lambda_c x_c,\qquad (S_{\theta_c}-\lambda_c)y_c=x_c,\qquad [x_c,x_c]=0,
   \tag{6.2}
   $$
   and $\lambda_c$ has algebraic multiplicity $2$; the same holds at $\theta_-$ with $\lambda_-$.
5. For all $\theta$, the unique negative square of the ambient Pontryagin space is accounted for by the sign rule (0.7): if $\theta\notin\{\theta_-,\theta_c\}\cup(\theta_-,\theta_c)$, there is exactly one simple real eigenvalue of negative Krein norm (the root in $(0,\lambda_c)$ for $\theta>\theta_c$, or in $(\lambda_-,0)$ for $\theta<\theta_-$), while all other real eigenvalues have positive norm; inside the window there are no negative-norm real eigenvalues and the negative direction lies in the indefinite real two-plane spanned by the nonreal pair.

*Proof.* Part 1 follows from Lemma 4 (finite-rank resolvent correction). Part 2: by Lemma 10, $N$ is constant on each of the three intervals $(-\infty,\theta_-)$, $(\theta_-,\theta_c)$, $(\theta_c,\infty)$. By Lemma 12, $N=0$ on $(-\infty,\theta_-)$ (take $\theta$ large negative in that component) and on $(\theta_c,\infty)$ (take $\theta$ large positive). By Lemma 11(1), $N=1$ for $\theta$ just below $\theta_c$, hence by constancy $N=1$ on all of $(\theta_-,\theta_c)$. At the endpoints: any nonreal zero of $R-\theta_c$ would be simple (Lemma 8) and persist under a small increase of $\theta$ (the only critical point at value $\theta_c$ is the real point $\lambda_c$), contradicting $N=0$ on $(\theta_c,\infty)$; hence $N(\theta_c)=0$. Similarly $N(\theta_-)=0$ using $N=0$ on $(-\infty,\theta_-)$ and persistence under a small decrease of $\theta$. This proves (6.1). Part 3 is Lemma 5 and Lemma 6 (unique root in each gap because $R$ is a strictly increasing bijection from $(\lambda_j,\lambda_{j+1})$ onto $\mathbb R$; two roots in $(0,\lambda_0)$ for $\theta>\theta_c$ because $R$ decreases from $+\infty$ to $\theta_c$ then increases to $+\infty$; one or two negative roots as listed in Lemma 6). Part 4: we verify (6.2). Let $x_c=(A_s(A_s-\lambda_c)^{-1}w,-1/\lambda_c)$ and $y_c=(V_c,1/\lambda_c^2)$ with $V_c:=(A_s-\lambda_c)^{-1}A_s(A_s-\lambda_c)^{-1}w$. Since $V_c\in D(A_s)$ and $E(V_c)=\sum_m 2/(\lambda_m-\lambda_c)^2=Q'(\lambda_c)=1/\lambda_c^2$ (as $R'(\lambda_c)=Q'(\lambda_c)-1/\lambda_c^2=0$), $y_c$ satisfies the boundary condition $E(V_c)-b=0=\theta_c\cdot0$ (here $\beta=0$). Moreover
$$
(S_{\theta_c}-\lambda_c)y_c
=\big((A_s-\lambda_c)V_c,\,-\lambda_c\cdot\lambda_c^{-2}\big)
=\big(A_s(A_s-\lambda_c)^{-1}w,\,-1/\lambda_c\big)=x_c,
$$
and $x_c\in D(S_{\theta_c})$ because writing $x_c=(v_0+w,-1/\lambda_c)$ with $v_0=\lambda_c(A_s-\lambda_c)^{-1}w$ gives $E(v_0)-b=Q(\lambda_c)+1/\lambda_c=R(\lambda_c)=\theta_c=\theta_c\cdot1$. Also $[x_c,x_c]=R'(\lambda_c)=0$ by (3.4). The algebraic multiplicity is exactly $2$ because $R-\theta_c$ has a double zero at $\lambda_c$ and the boundary equation is nondegenerate there. The argument at $\lambda_-$ is identical, using $R'(\lambda_-)=0$ and $R''(\lambda_-)<0$. Part 5 follows from Corollary 7 and (6.1). For the signature of the real two-plane of the nonreal pair: let $x=p+iq$ be an eigenvector at $z\in\mathbb C^+$ with real vectors $p,q\in\mathsf H$ (in the real spectral coordinates). Since $[x,x]=0$, one has $[p,p]+[q,q]=0$. Moreover $[p,p]$ and $[p,q]$ cannot both vanish: otherwise the complex two-plane $\operatorname{span}_{\mathbb C}\{x,\bar x\}$ would be totally isotropic, impossible in $\Pi_1$ (maximal neutral complex dimension $1$). Hence the Gram determinant $[p,p][q,q]-[p,q]^2=-[p,p]^2-[p,q]^2<0$, so the real span has signature $(1,1)$. $\square$

**Corollary 13 (exact negative directions).** The ambient space $\mathsf H$ is Pontryagin of index $1$ and the boundary space has signature $(1,1)$; hence the extension problem has exactly one negative square. By (0.7), for $\theta\notin(\theta_-,\theta_c)$ exactly one simple real eigenvalue has negative Krein norm and all other simple real eigenvalues (apart from the dark modes, which have norm $+1$) have positive norm; for $\theta\in(\theta_-,\theta_c)$ there are no negative-norm real eigenvalues and the nonreal conjugate pair is neutral. Numerical evaluation of the real two-plane of the pair in `verify.py` gives signature $(1,1)$.

---

## 7. Scope, limitations, relation to archived work

* The theorem treats the **spectral fractional Dirichlet Laplacian** $A_s=(-\Delta_D)^s$ on $(0,1)$ with $1/2<s<1$ and a single point interaction at $x_0=1/2$. It does not treat the Caputo or Riemann–Liouville fractional derivatives, non-spectral fractional Laplacians, or boundary sizes other than one point. The restriction $s>1/2$ is used for the convergence of $\sum 2/\lambda_m=m_0$ and the clean asymptotics of $m$ at infinity; the operator itself can be defined for $s>1/4$, but the present proof of the large-$\theta$ limit uses $m_0<\infty$.
* The construction gives a complete boundary triple in Krein-space form for this two-point reduction (ambient index $1$, boundary index $1$). The Weyl function is the explicit Dirichlet series $m(z)$ of the fractional Laplacian, not a Mittag–Leffler function of the Caputo equation; the latter remains a different model.
* No literature-priority claim is made. The relation to archived volumes is as follows: the spectral fractional Laplacian, its Dirichlet eigenvalues and fractional Sturm–Liouville context appear in `results/fractional_qft_string_findings*.tex`, `results/fractional_operator_spectral_theory_findings.tex` and `results/fractional_pde_findings*.tex`; the archived Krein–Hamburger moment reconstruction and Mittag–Leffler zero analysis are separate objects. The present model and the Krein collision window $(\theta_-,\theta_c)$ are new here; they do not re-prove any archived theorem.
* What is not claimed: no statement about general non-spectral fractional operators, no classification of all boundary conditions for a multi-point interaction, and no claim that the numerical constants have closed elementary form (they are uniquely defined by the explicit equations (0.3)–(0.4) and are computed to high precision in `verify.py`).

---

## 8. Numerical verification

`verify.py` is deterministic (fixed parameters, no randomness) and uses only `numpy`, `scipy`, `sympy` and `mpmath`. Its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. It verifies:
1. convergence and tail evaluation of $m_0,m,Q,R,R'$ (Hurwitz-zeta tail estimates, comparison with direct sums);
2. the identity $E(u)=\langle w,A_su\rangle$ and the density/witness estimates (Riesz sequence);
3. the boundary-form identity (2.6)--(2.7), the signature $(1,1)$ of $h$, and symmetry for real $\theta$ vs non-symmetry for a complex $\theta$ in a finite-dimensional exact model of the boundary quotient;
4. the critical points $\lambda_c,\lambda_-$ and values $\theta_c,\theta_-$ for $s=3/4$ (and $s=0.6,0.9$), the sign of $R'$, and the inequality $\theta_->-m_0$;
5. the complex zero of $R-\theta$ for sample $\theta\in(\theta_-,\theta_c)$ (Newton iteration, $|R(z)-\theta|<10^{-20}$), its absence for sample $\theta\notin(\theta_-,\theta_c)$ (argument-principle winding number), and the identity $[x_\lambda,x_\lambda]=R'(\lambda)$ for real eigenvalues;
6. the Jordan chain at $\theta_c$ and the resolvent formula (0.11) (residuals below $10^{-12}$).
The analytic statements are proved in Sections 1–6; the numerical checks are corroboration, not a substitute for the proofs.
