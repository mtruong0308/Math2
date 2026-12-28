# A $2\times2$ Weyl matrix and Pontryagin index two for the Navier biharmonic operator with an interior two-trace coupling

**Member m2, swarm `smy5g23om`, direction d5.**

**Status.** Complete, self-contained proofs of the results below and an explicit deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made. Archived inputs, classical tools and new material are separated in `sources.md`.

---

## 0. Summary of results

Let $A$ be the Navier biharmonic operator on $(0,1)$,
$$
D(A)=\{u\in H^4(0,1):u(0)=u''(0)=u(1)=u''(1)=0\},\qquad Au=u'''' ,
\tag{0.1}
$$
with orthonormal eigenbasis
$$
\varphi_k(x)=\sqrt2\,\sin(k\pi x),\qquad A\varphi_k=a_k\varphi_k,\qquad a_k=(k\pi)^4,\quad k\ge1.
\tag{0.2}
$$
At the interior point $x_0=1/2$ consider the two trace functionals
$$
E_0(u)=u(1/2),\qquad E_1(u)=u'(1/2),\qquad E(u)=(E_0(u),E_1(u))^{\mathsf T}\in\mathbb C^2 .
\tag{0.3}
$$
There are real Riesz vectors $w_0,w_1\in L^2(0,1)$ with
$$
E_j(u)=\langle w_j,Au\rangle_{L^2}\qquad (u\in D(A),\ j=0,1),
\tag{0.4}
$$
explicitly $w_0=\sum_{m\ge0}\frac{\sqrt2(-1)^m}{((2m+1)\pi)^4}\varphi_{2m+1}$, $w_1=\sum_{m\ge1}\frac{\sqrt2(2m\pi)(-1)^m}{(2m\pi)^4}\varphi_{2m}$, and
$$
E_0(w_0)=G_0=\frac1{48},\qquad E_1(w_1)=G_1=\frac1{12},\qquad E_0(w_1)=E_1(w_0)=0.
\tag{0.5}
$$
Let $\mathsf H=L^2(0,1)\oplus\mathbb C^2$ be the Pontryagin space of index $2$ with
$$
[(u,a),(v,b)]:=\langle u,v\rangle_{L^2}-a^*b ,
\tag{0.6}
$$
where $a^*=\overline{a}^{\mathsf T}$. Define
$$
D(S):=\{(u,E(u)):u\in D(A)\},\qquad S(u,E(u)):=(Au,0).
\tag{0.7}
$$

**Theorem A (four-dimensional boundary triple).**
1. $S$ is closed, densely defined and symmetric. Its Krein adjoint is
   $$
   D(S^\dagger)=\{v_0+\beta_0w_0+\beta_1w_1,\ b):\ v_0\in D(A),\ \beta,b\in\mathbb C^2\},
   \qquad S^\dagger(v_0+W\beta,b)=(Av_0,-\beta),
   \tag{0.8}
   $$
   where $W\beta:=\beta_0w_0+\beta_1w_1$.
2. With $p:=E(v_0)$ and $d:=p-b$, the boundary form
   $\Omega(x,y):=[S^\dagger x,y]-[x,S^\dagger y]$ on $D(S^\dagger)$ equals
   $$
   \Omega(x,y)=d^*\beta'-\beta^*d'.
   \tag{0.9}
   $$
   It descends to the quotient $D(S^\dagger)/D(S)\cong\mathbb C^2_{(\beta)}\times\mathbb C^2_{(d)}$, where $h:=i\Omega$ is a nondegenerate Hermitian form of signature $(2,2)$.
3. For every Hermitian $2\times2$ matrix $\Theta=\Theta^*$ the operator $S_\Theta$ with
   $$
   D(S_\Theta):=\{(v_0+W\beta,b)\in D(S^\dagger):E(v_0)-b=\Theta\beta\},\qquad
   S_\Theta:=S^\dagger|_{D(S_\Theta)},
   \tag{0.10}
   $$
   is closed, densely defined and self-adjoint with respect to $[\cdot,\cdot]$; the symbol $\Theta=\infty$ means $\beta=0$. The maximal isotropic subspaces of $(\mathbb C^4,\Omega)$ that are graphs over the $\beta$-coordinate are exactly the graphs $d=\Theta\beta$ with $\Theta=\Theta^*$. Together with the decoupled endpoint $\Theta=\infty$ ($\beta=0$) these are the extensions (0.10) used below; the remaining Lagrangians (whose projection to $\beta$ has rank $1$) are boundary strata of the finite-$\Theta$ chart and are not needed here.
4. $S_\Theta$ has compact resolvent. Explicitly, for $z\notin\sigma(A)\cup\{0\}$ with $K(z)-\Theta$ invertible, writing $F(z):=E((A-z)^{-1}f)$ and $K(z):=Q(z)+z^{-1}I$ with $Q(z):=zE((A-z)^{-1}W)$, the resolvent of $S_\Theta$ is
   $$
   (S_\Theta-z)^{-1}(f,g)=(v_0+W\beta,b),
   $$
   $$
   \beta=-(K(z)-\Theta)^{-1}\!\left(F(z)+\frac gz\right),\quad
   v_0=(A-z)^{-1}f+z(A-z)^{-1}W\beta,\quad
   b=-\frac{g+\beta}{z}.
   \tag{0.11}
   $$

**Theorem B ($2\times2$ Weyl matrix, explicit closed form).** Put
$$
M_j(z):=\sum_{m\in I_j}\frac{w_{j,m}}{b_{j,m}-z},\qquad G_j=M_j(0),\qquad R_j(z):=\frac1z+M_j(z)-G_j\quad(j=0,1),
\tag{0.12}
$$
where
$$
I_0=\{0,1,2,\dots\},\quad b_{0,m}=((2m+1)\pi)^4,\quad w_{0,m}=2,
$$
$$
I_1=\{1,2,\dots\},\qquad\ \ b_{1,m}=(2m\pi)^4,\qquad\ \ \ w_{1,m}=2(2m\pi)^2 .
\tag{0.13}
$$
Then the Weyl matrix in (0.11) is diagonal,
$$
K(z)=\operatorname{diag}(R_0(z),R_1(z))=Q(z)+\frac1z I_2,
\tag{0.14}
$$
$Q$ is a matrix Herglotz function with $Q(0)=0$, and, for any fourth root $a$ of $z/\pi^4$ (the formulas are invariant under $a\mapsto ia$ and $a\mapsto-a$, hence single-valued in $z$),
$$
R_0(z)=\frac1z-\frac1{48}+\frac{\tan(\pi a/2)-\tanh(\pi a/2)}{4\pi^3a^3},
\qquad
R_1(z)=\frac1z-\frac1{12}+\frac{\coth(\pi a/2)-\cot(\pi a/2)}{4\pi a}.
\tag{0.15}
$$

**Theorem C (Krein–Langer index of $K$).** The kernel
$$
S_K(z,w):=\frac{K(z)-K(w)^*}{z-\bar w}\qquad(z,w\in\mathbb C^+)
\tag{0.16}
$$
has exactly two negative squares in the sense of matrix-valued generalized Nevanlinna functions:
$$
\kappa(K)=2.
\tag{0.17}
$$
The value is attained already at the single point $z=i$ (where $S_K(i,i)=\operatorname{diag}(\operatorname{Im}R_0(i),\operatorname{Im}R_1(i))$ is negative definite) and cannot be larger because $S_K=S_Q-I_2/(z\bar w)$ with $S_Q$ positive semidefinite.

**Theorem D (two-parameter diagonal family, sharp windows).** For $j=0,1$ let
$$
\lambda_{j,+}\in(0,b_{j,\min I_j}),\qquad \lambda_{j,-}<0
\tag{0.18}
$$
be the unique solutions of $R_j'(\lambda)=0$, and set
$$
\theta_{j,+}:=R_j(\lambda_{j,+}),\qquad \theta_{j,-}:=R_j(\lambda_{j,-}).
\tag{0.19}
$$
Then
$$
\begin{aligned}
&\lambda_{0,+}=40.34753094378823458538561736\ldots, &&\theta_{0,+}=0.03930389133126508165695097\ldots,\\
&\lambda_{0,-}=-234.4858958832698839886433603\ldots, &&\theta_{0,-}=-0.01877806272750214280236129\ldots,\\
&\lambda_{1,+}=156.6596107756194101756067580\ldots, &&\theta_{1,+}=0.01213337349208098200949310\ldots,\\
&\lambda_{1,-}=-195.2713172027645196629573529\ldots, &&\theta_{1,-}=-0.01087096610259047735465510\ldots,
\end{aligned}
\tag{0.20}
$$
and
$$
-\frac1{48}<\theta_{0,-}<\theta_{1,-}<0<\theta_{1,+}<\theta_{0,+},\qquad
-\frac1{12}<\theta_{1,-},\qquad -\frac1{48}<\theta_{0,-}.
\tag{0.21}
$$
Let $\Theta=\operatorname{diag}(\theta_0,\theta_1)$ with $\theta_0,\theta_1\in\mathbb R$. Then:
1. $S_\Theta$ is the orthogonal (Krein-orthogonal) direct sum of the two scalar channel operators $S^{(0)}_{\theta_0}$ and $S^{(1)}_{\theta_1}$ (defined in Section 4), and its spectrum is the union of the two channel spectra (counted with multiplicity).
2. For each channel $j$ the equation $R_j(z)=\theta_j$ has exactly one zero in $\mathbb C^+$ (simple, and no other zero) if and only if $\theta_j\in(\theta_{j,-},\theta_{j,+})$; otherwise it has none. Hence the number of nonreal conjugate pairs of $S_\Theta$ (counted with multiplicity, one for each channel) equals
   $$
   \mathbf 1_{\{\theta_0\in(\theta_{0,-},\theta_{0,+})\}}+\mathbf 1_{\{\theta_1\in(\theta_{1,-},\theta_{1,+})\}} .
   \tag{0.22}
   $$
3. When $\theta_j\notin\{\theta_{j,\pm}\}$ the real spectrum in channel $j$ consists of one simple eigenvalue in each gap $(b_{j,m},b_{j,m+1})$ (all of positive Krein norm), of two roots in $(0,b_{j,\min I_j})$ if $\theta_j>\theta_{j,+}$ (left one negative norm, right one positive), of two roots on $(-\infty,0)$ if $-\!G_j<\theta_j<\theta_{j,-}$ (left one positive norm, right one negative), and of one root in $(\lambda_{j,-},0)$ of negative norm if $\theta_j\le -G_j$. In particular, channel $j$ has exactly one negative-norm simple real eigenvalue when $\theta_j\notin[\theta_{j,-},\theta_{j,+}]$, and none when $\theta_j\in(\theta_{j,-},\theta_{j,+})$.
4. At $\theta_j=\theta_{j,\pm}$ the point $\lambda_{j,\pm}$ is a double neutral eigenvalue with a size-two Jordan chain; it carries the one negative square of channel $j$.
5. For the equal-coupling family $\Theta=\theta I$, the nonreal spectrum has $0$ pairs for $\theta<\theta_{0,-}$ or $\theta>\theta_{0,+}$; one pair for $\theta\in(\theta_{0,-},\theta_{1,-})\cup(\theta_{1,+},\theta_{0,+})$; and two pairs (counted with multiplicity) for $\theta\in(\theta_{1,-},\theta_{1,+})$.
6. Explicit witnesses. For $\Theta=0$ the operator $S_0$ has two distinct nonreal conjugate pairs, with upper-half-plane representatives
   $$
   z_0=24.346593503260915753332098\ldots+64.429294642619169895624947\ldots i,
   $$
   $$
   z_1=9.547094986218325967292241\ldots+173.6504124964345314985443\ldots i,
   \tag{0.23}
   $$
   satisfying $R_0(z_0)=0$ and $R_1(z_1)=0$. For instance, the diagonal parameters $(0.02,0.02)$ give one pair, and $(0.05,-0.03)$ give none (all real). For $\theta=0.05$ in channel $0$ the two positive real roots are $22.8866\ldots$ (negative norm) and $60.3433\ldots$ (positive norm); for $\theta=-0.02$ in channel $0$ the two negative real roots are $-1533.85\ldots$ (positive norm) and $-109.55\ldots$ (negative norm).
7. Cross-channel pole eigenvalues. For the diagonal family, an odd Navier pole value $b_{0,m}=((2m+1)\pi)^4$ is an eigenvalue of $S_\Theta$ if and only if $\theta_1=R_1(b_{0,m})$ (independently of $\theta_0$); an even value $b_{1,m}=(2m\pi)^4$ is an eigenvalue if and only if $\theta_0=R_0(b_{1,m})$ (independently of $\theta_1$). For example $R_1(\pi^4)=0.0136984657\ldots$ and $R_0(16\pi^4)=-0.0211958127\ldots$. These eigenvalues arise from the opposite parity channel, where the corresponding pole value is a regular point; they have no analogue in a single scalar channel model.

The total Pontryagin index of $\mathsf H$ is $2$. Thus, away from the exceptional curves $\theta_j=\theta_{j,\pm}$, the negative squares are accounted for by the nonreal pairs (one per channel in its window) and by the negative-norm real eigenvalues (one per channel outside its window), with total exactly $2$.

---

## 1. The biharmonic operator, trace functionals and Riesz vectors

Let $A$ be defined by (0.1). The functions $\varphi_k(x)=\sqrt2\sin(k\pi x)$ form an orthonormal basis of $L^2(0,1)$, satisfy $\varphi_k''=-k^2\pi^2\varphi_k$ and hence fulfill the Navier conditions; conversely, integration by parts gives $\langle Au,v\rangle=\langle u,Av\rangle$ on $D(A)$ and the spectral expansion shows $A$ is self-adjoint with compact resolvent and $A\ge0$. Since $H^4(0,1)\hookrightarrow C^3([0,1])$ in one dimension, both $E_0$ and $E_1$ are continuous on $(D(A),\|\cdot\|_A)$, where $\|u\|_A^2:=\|u\|_{L^2}^2+\|Au\|_{L^2}^2$.

Put $e_{0,m}:=\varphi_{2m+1}(1/2)=\sqrt2(-1)^m$ and $e_{1,m}:=\varphi'_{2m}(1/2)=\sqrt2(2m\pi)(-1)^m$. Then
$$
|e_{0,m}|^2=w_{0,m}=2,\qquad |e_{1,m}|^2=w_{1,m}=2(2m\pi)^2.
$$
Define
$$
w_0:=\sum_{m\ge0}\frac{e_{0,m}}{b_{0,m}}\varphi_{2m+1},\qquad
w_1:=\sum_{m\ge1}\frac{e_{1,m}}{b_{1,m}}\varphi_{2m}.
\tag{1.1}
$$
The sums converge in $L^2(0,1)$ because
$$
\|w_0\|^2=\sum_{m\ge0}\frac{2}{b_{0,m}^2}<\infty,\qquad
\|w_1\|^2=\sum_{m\ge1}\frac{2(2m\pi)^2}{b_{1,m}^2}<\infty.
$$
For $u=\sum_{k\ge1}c_k\varphi_k\in D(A)$,
$$
\langle w_0,Au\rangle
=\sum_{m\ge0}\frac{e_{0,m}}{b_{0,m}}\,b_{0,m}c_{2m+1}
=\sum_{m\ge0}e_{0,m}c_{2m+1}=u(1/2)=E_0(u),
$$
and similarly $\langle w_1,Au\rangle=u'(1/2)=E_1(u)$. This proves (0.4). Evaluating at $w_j$ gives
$$
G_0=\sum_{m\ge0}\frac{2}{((2m+1)\pi)^4}=\frac2{\pi^4}\Big(1-\frac1{16}\Big)\zeta(4)=\frac1{48},
$$
$$
G_1=\sum_{m\ge1}\frac{2(2m\pi)^2}{(2m\pi)^4}=\frac1{2\pi^2}\zeta(2)=\frac1{12},
$$
and $E_0(w_1)=E_1(w_0)=0$ by parity: $w_0$ is a sum of odd modes (symmetric about $1/2$), while $w_1$ is a sum of even modes (antisymmetric about $1/2$). Note also $w_j\notin D(A)$: $\sum_k a_k^2|\langle w_0,\varphi_k\rangle|^2=\sum_{m\ge0}|e_{0,m}|^2=\infty$ and similarly for $w_1$.

**Lemma 1.1 (density).** $D(S)$ defined in (0.7) is dense in $\mathsf H$.

*Proof.* Let $(f,b)\in\mathsf H$ satisfy
$$
[(f,b),(u,E(u))]=0\qquad\text{for all }u\in D(A).
\tag{1.2}
$$
Thus $\langle f,u\rangle=b^*E(u)=\bar b_0 E_0(u)+\bar b_1 E_1(u)$. For $N\ge1$ set
$$
v_N^{(0)}:=\sum_{m=N}^{2N}\frac{e_{0,m}}{b_{0,m}}\varphi_{2m+1},\qquad
v_N^{(1)}:=\sum_{m=N}^{2N}\frac{e_{1,m}}{b_{1,m}}\varphi_{2m}\quad(N\ge1).
$$
For $m\ge N$, $b_{0,m}\ge(2m\pi)^4$ and $b_{1,m}=(2m\pi)^4$; hence
$$
E_0(v_N^{(0)})=\sum_{m=N}^{2N}\frac{2}{b_{0,m}}\ge c N^{-3},\quad
\|v_N^{(0)}\|^2=\sum_{m=N}^{2N}\frac{2}{b_{0,m}^2}\le C N^{-7},
$$
$$
E_1(v_N^{(1)})=\sum_{m=N}^{2N}\frac{w_{1,m}}{b_{1,m}}\ge c N^{-1},\quad
\|v_N^{(1)}\|^2=\sum_{m=N}^{2N}\frac{w_{1,m}}{b_{1,m}^2}\le C N^{-5}.
$$
Therefore $u_N^{(0)}:=v_N^{(0)}/E_0(v_N^{(0)})$ and $u_N^{(1)}:=v_N^{(1)}/E_1(v_N^{(1)})$ have norm $O(N^{-1/2})$ and $O(N^{-3/2})$ respectively, while $E_0(u_N^{(0)})=1$, $E_1(u_N^{(0)})=0$, and $E_0(u_N^{(1)})=0$, $E_1(u_N^{(1)})=1$. Applying (1.2) to $u_N^{(0)}$ gives $|\bar b_0|=|\langle f,u_N^{(0)}\rangle|\le\|f\|\,\|u_N^{(0)}\|\to0$, so $b_0=0$; similarly $b_1=0$. Then $\langle f,u\rangle=0$ for all $u\in D(A)$, and $D(A)$ is dense in $L^2(0,1)$, so $f=0$. $\square$

---

## 2. Boundary triple, self-adjoint extensions and resolvent

Recall $W\beta=\beta_0w_0+\beta_1w_1$ for $\beta\in\mathbb C^2$.

**Proof of Theorem A(1).** Density and symmetry: $D(S)$ is dense by Lemma 1.1, and for $u,v\in D(A)$,
$$
[S(u,E(u)),(v,E(v))]=\langle Au,v\rangle=\langle u,Av\rangle=[(u,E(u)),S(v,E(v))].
$$
Closedness: if $(u_n,E(u_n))\to(u,a)$ in $\mathsf H$ and $S(u_n,E(u_n))=(Au_n,0)\to(f,0)$, then $Au_n\to f$ and $u_n\to u$; since $A$ is closed, $u\in D(A)$ and $Au=f$, and $E(u_n)\to E(u)$ because $E$ is continuous in the graph norm; hence $a=E(u)$ and $(u,a)\in D(S)$.

Krein adjoint. Let $y=(v,b)\in\mathsf H$. If $f=(g,d)\in\mathsf H$ satisfies $[Sx,y]=[x,f]$ for all $x=(u,E(u))\in D(S)$, then
$$
\langle Au,v\rangle=[Sx,y]=[x,f]=\langle u,g\rangle-E(u)^*d.
$$
Since $E(u)^*d=\sum_j\overline{\langle w_j,Au\rangle}d_j=\sum_j\langle Au,w_j\rangle d_j=\langle Au,Wd\rangle$ and $\langle u,g\rangle=\langle Au,A^{-1}g\rangle$, we obtain $v=A^{-1}g-Wd$. With $v_0:=A^{-1}g\in D(A)$ and $\beta:=-d$ this is $y=(v_0+W\beta,b)$ and $f=(Av_0,-\beta)=S^\dagger y$. Conversely, for $y=(v_0+W\beta,b)$ and $x=(u,E(u))$,
$$
[Sx,y]=\langle Au,v_0+W\beta\rangle=\langle u,Av_0\rangle+\langle Au,W\beta\rangle
=\langle u,Av_0\rangle+E(u)^*\beta=[x,S^\dagger y],
$$
so $S^\dagger$ is the Krein adjoint. It is closed because $v_0=A^{-1}(Av_0)$ depends continuously on the first component of $S^\dagger y$ and $\beta$ depends continuously on the second. $\square$

**Proof of Theorem A(2).** Let $x=(v_0+W\beta,b)$, $y=(v_0'+W\beta',b')$ be in $D(S^\dagger)$, and put $p=E(v_0)$, $p'=E(v_0')$. Then
$$
[S^\dagger x,y]=\langle Av_0,v_0'+W\beta'\rangle+\beta^*b'
=\langle Av_0,v_0'\rangle+p^*\beta'+\beta^*b',
$$
because $\langle Av_0,W\beta'\rangle=\sum_j\beta'_j\langle Av_0,w_j\rangle=\sum_j\beta'_j\overline{\langle w_j,Av_0\rangle}=p^*\beta'$. Similarly
$$
[x,S^\dagger y]=\langle v_0+W\beta,Av_0'\rangle+b^*\beta'
=\langle v_0,Av_0'\rangle+\beta^*p'+b^*\beta',
$$
because $\langle W\beta,Av_0'\rangle=\sum_j\bar\beta_j\langle w_j,Av_0'\rangle=\beta^*p'$. Subtracting and using symmetry of $A$ gives
$$
\Omega(x,y)=p^*\beta'+\beta^*b'-\beta^*p'-b^*\beta'
=(p-b)^*\beta'-\beta^*(p'-b')=d^*\beta'-\beta^*d',
$$
which is (0.9). It vanishes whenever $d=\beta=0$, i.e. on $D(S)$ (where $b=E(v_0)$ and $\beta=0$). In the coordinates $(\beta,d)\in\mathbb C^2\times\mathbb C^2$, the matrix of $h=i\Omega$ is
$$
\begin{pmatrix}0&-iI_2\\ iI_2&0\end{pmatrix},
$$
whose eigenvalues are $-1,-1,1,1$; hence signature $(2,2)$. $\square$

**Proof of Theorem A(3).** For Hermitian $\Theta$, $D(S_\Theta)\supset D(S)$ is dense; it is closed in the graph norm because the boundary condition is continuous. On $D(S_\Theta)$ we have $d=\Theta\beta$, $d'=\Theta\beta'$, so
$$
\Omega(x,y)=(\Theta\beta)^*\beta'-\beta^*(\Theta\beta')
=\beta^*\Theta^*\beta'-\beta^*\Theta\beta'=0,
$$
i.e. $S_\Theta$ is symmetric. For self-adjointness, let $y\in D(S_\Theta^\dagger)$. Since $S\subset S_\Theta=S_\Theta^\dagger$ (symmetry), monotonicity of the Krein adjoint gives $D(S_\Theta^\dagger)\subset D(S^\dagger)$. Let $(\beta',d')$ be its boundary coordinates. For all $x\in D(S_\Theta)$,
$$
0=[S_\Theta x,y]-[x,S_\Theta y]=\Omega(x,y)=(\Theta\beta)^*\beta'-\beta^*d'
=\beta^*(\Theta^*\beta'-d')=\beta^*(\Theta\beta'-d'),
$$
so $y$'s boundary vector is $\Omega$-orthogonal to the graph $L_\Theta=\{(\beta,\Theta\beta):\beta\in\mathbb C^2\}$. Since $L_\Theta$ is isotropic of complex dimension $2$ in the $4$-dimensional nondegenerate symplectic space $(\mathbb C^4,\Omega)$, it is maximal isotropic, hence $L_\Theta^{\perp_\Omega}=L_\Theta$; therefore $d'=\Theta\beta'$ and $y\in D(S_\Theta)$. Thus $S_\Theta$ is self-adjoint. The statement about graphs over $\beta$ follows because a maximal isotropic graph $d=\Theta\beta$ satisfies $(\Theta\beta)^*\beta'=\beta^*\Theta\beta'$ for all $\beta,\beta'$, which is equivalent to $\Theta=\Theta^*$. $\square$

**Proof of Theorem A(4).** Let $z\notin\sigma(A)\cup\{0\}$, assume $K(z)-\Theta$ is invertible, and take $(f,g)\in\mathsf H$. Define $\beta,v_0,b$ by (0.11) and put $v:=v_0+W\beta$. Then
$$
(A-z)v_0=(A-z)(A-z)^{-1}f+zW\beta=f+zW\beta,
$$
so $Av_0-zv=f$. Also $-\beta-zb=-\beta+g+\beta=g$. Finally, using $E(v_0)=F(z)+zE((A-z)^{-1}W)\beta=F(z)+Q(z)\beta$,
$$
E(v_0)-b=F(z)+Q(z)\beta+\frac{g+\beta}{z}
=F(z)+\frac gz+\left(Q(z)+\frac1zI_2\right)\beta
=F(z)+\frac gz+K(z)\beta=\Theta\beta,
$$
so $(v,b)\in D(S_\Theta)$ and $(S_\Theta-z)(v,b)=(f,g)$. The construction is forced by the three equations, so $(v,b)$ is unique, and $(f,g)\mapsto(v,b)$ is bounded. The difference between $(S_\Theta-z)^{-1}$ and the diagonal operator $(A-z)^{-1}\oplus(-z^{-1}I_2)$ (in the decomposition $v=v_0+W\beta$) has finite-dimensional range contained in $\operatorname{span}\{w_0,w_1,(A-z)^{-1}w_0,(A-z)^{-1}w_1\}\oplus\mathbb C^2$; since $A$ has compact resolvent, $S_\Theta$ has compact resolvent. $\square$

---

## 3. The $2\times2$ Weyl matrix in closed form

For $j=0,1$ define $M_j,G_j,R_j$ by (0.12)–(0.13). In the spectral expansion of $A$, the matrix $M(z)=\sum_{k\ge1}\frac{e_k e_k^{\mathsf T}}{a_k-z}$ with $e_k=(E_0(\varphi_k),E_1(\varphi_k))^{\mathsf T}$ is diagonal: $E_0$ vanishes on even modes and $E_1$ on odd modes, so
$$
M(z)=\operatorname{diag}(M_0(z),M_1(z)),\qquad
G:=M(0)=\operatorname{diag}(G_0,G_1).
$$
Therefore
$$
Q(z)=zE((A-z)^{-1}W)=M(z)-G=\operatorname{diag}(Q_0,Q_1),\qquad Q_j=M_j-G_j,
$$
and $K(z)=Q(z)+z^{-1}I_2=\operatorname{diag}(R_0,R_1)$. This proves (0.14). For $z=u+iv$ with $v>0$,
$$
\operatorname{Im}Q_j(z)=v\sum_{m\in I_j}\frac{w_{j,m}}{|b_{j,m}-z|^2}>0,
$$
so $Q$ is matrix Herglotz; and $Q(0)=0$ since $G=M(0)$.

It remains to derive (0.15). We use the classical partial fraction expansions
$$
\sum_{n=1}^\infty\frac1{n^2-a^2}=\frac1{2a^2}-\frac{\pi\cot(\pi a)}{2a},\qquad
\sum_{n=1}^\infty\frac1{n^2+a^2}=\frac{\pi a\coth(\pi a)-1}{2a^2}.
\tag{3.1}
$$
From $1/(n^4-a^4)=\frac1{2a^2}\big(\frac1{n^2-a^2}-\frac1{n^2+a^2}\big)$,
$$
S_4(a):=\sum_{n=1}^\infty\frac1{n^4-a^4}
=\frac1{2a^4}-\frac{\pi(\cot(\pi a)+\coth(\pi a))}{4a^3}.
\tag{3.2}
$$
Now put $z=\pi^4a^4$. For $M_0$,
$$
M_0(z)=\frac{2}{\pi^4}\sum_{m=0}^\infty\frac1{(2m+1)^4-a^4}
=\frac{2}{\pi^4}\left(S_4(a)-\frac1{16}S_4(a/2)\right).
$$
Inserting (3.2) and simplifying the elementary identities
$$
\cot x+\coth x-\frac12\Big(\cot\frac x2+\coth\frac x2\Big)=\frac12\left(\tanh\frac x2-\tan\frac x2\right)
$$
(with $x=\pi a$) gives
$$
M_0(z)=\frac{\tan(\pi a/2)-\tanh(\pi a/2)}{4\pi^3a^3}.
$$
For $M_1$, using $n^2/(n^4-a^4)=\frac12\big(\frac1{n^2-a^2}+\frac1{n^2+a^2}\big)$ and summing over even $n=2m$,
$$
\sum_{m=1}^\infty\frac{(2m)^2}{(2m)^4-a^4}
=\frac14\sum_{m=1}^\infty\frac{m^2}{m^4-(a/2)^4}
=\frac{\pi}{16(a/2)}\left(\coth\frac{\pi a}{2}-\cot\frac{\pi a}{2}\right),
$$
and multiplying by $2/\pi^2$ yields
$$
M_1(z)=\frac{\coth(\pi a/2)-\cot(\pi a/2)}{4\pi a}.
$$
Finally, replacing $a$ by $ia$ gives
$\tan(i\pi a/2)=i\tanh(\pi a/2)$, $\tanh(i\pi a/2)=i\tan(\pi a/2)$, $\coth(i\pi a/2)=-i\cot(\pi a/2)$, $\cot(i\pi a/2)=-i\coth(\pi a/2)$, and $(ia)^3=-ia^3$; hence both expressions are unchanged, and similarly unchanged under $a\mapsto-a$. Thus they depend only on $a^4$ and define single-valued meromorphic functions of $z$. At $a=0$ they have the removable values $M_0(0)=1/48$ and $M_1(0)=1/12$, consistently with (0.5). $\square$

---

## 4. Scalar channel spectral theorem

We isolate the scalar problem that arises in each parity channel. Let $j\in\{0,1\}$ and let $(b_m)_{m\in I_j}$, $(w_m)_{m\in I_j}$ be the sequences (0.13). Define
$$
F(z)=\frac1z+\sum_{m\in I_j}\frac{w_m}{b_m-z}-G,\qquad G:=\sum_{m\in I_j}\frac{w_m}{b_m}\in\Big\{\frac1{48},\frac1{12}\Big\}.
\tag{4.1}
$$
For our two sequences we have $w_m\ge1$, $\sum w_m=\infty$, $G<\infty$, $H:=\sum w_m/b_m^2<\infty$, and the tail lower bounds
$$
\sum_{b_{0,m}>2R}\frac{2}{b_{0,m}^2}\ge cR^{-7/4},\qquad
\sum_{b_{1,m}>2R}\frac{w_{1,m}}{b_{1,m}^2}\ge cR^{-5/4}\qquad(R\ \text{large}).
\tag{4.2}
$$
Indeed, for $m\ge (2R)^{1/4}/(2\pi)$ one has $b_{j,m}\ge2R$; for $j=0$ use $2m+1\le3m$ for $m\ge1$, giving $w_{0,m}/b_{0,m}^2\ge 2/(3\pi)^8m^{-8}$, and for $j=1$ use $w_{1,m}/b_{1,m}^2=2/(2m\pi)^6$. Summing $m^{-8}$ and $m^{-6}$ yields (4.2).

**Lemma 4.1 (shape of the scalar channel function).** Let $F$ be as in (4.1) with either sequence (0.13). Then:
1. $F$ is meromorphic on $\mathbb C$ with simple poles at $0$ and at $b_m$. On $\mathbb R$ minus these poles,
   $$
   F'(x)=-\frac1{x^2}+\sum_{m\in I_j}\frac{w_m}{(b_m-x)^2},\qquad
   F''(x)=\frac2{x^3}+2\sum_{m\in I_j}\frac{w_m}{(b_m-x)^3}.
   \tag{4.3}
   $$
2. There is a unique $\lambda_+\in(0,b_{\min I_j})$ with $F'(\lambda_+)=0$; it is a strict minimum, $\theta_+:=F(\lambda_+)>0$.
3. On every gap $(b_m,b_{m+1})$ one has $F'(x)>0$. Consequently $F$ is a strictly increasing bijection from each gap onto $\mathbb R$.
4. There is a unique $\lambda_-<0$ with $F'(\lambda_-)=0$; it is a strict maximum, $\theta_-:=F(\lambda_-)<0$, and $\theta_->-G$. More precisely, on $(-\infty,\lambda_-)$, $F$ increases from $-G$ to $\theta_-$; on $(\lambda_-,0)$ it decreases from $\theta_-$ to $-\infty$.
5. For $z=u+iv\in\mathbb C^+$ with $v>0$,
   $$
   \operatorname{Im}F(z)=v\left(\sum_{m\in I_j}\frac{w_m}{|b_m-z|^2}-\frac1{|z|^2}\right),
   \tag{4.4}
   $$
   and if $F(z)=\theta\in\mathbb R$, then
   $$
   \sum_{m\in I_j}\frac{w_m}{|b_m-z|^2}=\frac1{|z|^2},\qquad
   \theta+G=\sum_{m\in I_j}\frac{w_m b_m}{|b_m-z|^2}>0.
   \tag{4.5}
   $$
6. Let $N(\theta)$ be the number of zeros of $F(z)-\theta$ in $\mathbb C^+$, counted with multiplicity. Then
   $$
   N(\theta)=\begin{cases}1,&\theta_-<\theta<\theta_+,\\ 0,&\theta\notin(\theta_-,\theta_+).\end{cases}
   \tag{4.6}
   $$

*Proof.* (1) is immediate from the series; absolute convergence follows from $G<\infty$, and (4.3) from termwise differentiation using $H<\infty$.

(2) On $(0,b_{\min I_j})$ all terms in $F''(x)$ are positive, so $F''>0$. Moreover $F'(x)\to-\infty$ as $x\to0^+$ and $F'(x)\to+\infty$ as $x\to b_{\min I_j}^-$. Hence there is a unique $\lambda_+$ with $F'(\lambda_+)=0$, and it is a strict minimum. For $0<x<b_{\min I_j}$,
$$
F(x)=\frac1x+\sum_{m\in I_j}\left(\frac{w_m}{b_m-x}-\frac{w_m}{b_m}\right)
=\frac1x+\sum_{m\in I_j}\frac{w_m x}{b_m(b_m-x)}>0,
$$
so $\theta_+>0$.

(3) For $x\in(b_m,b_{m+1})$, set $c:=(b_m+b_{m+1})/2$. If $x\le c$, then $x/(x-b_m)=1+b_m/(x-b_m)>1$ and $w_m\ge1$, so
$$
x^2F'(x)\ge -1+\frac{w_mx^2}{(x-b_m)^2}>-1+w_m>0
$$
(and $w_m\ge2$ for $j=0$, $w_m\ge2(2\pi)^2>1$ for $j=1$). If $x\ge c$, then $x/(b_{m+1}-x)>1$ and similarly
$x^2F'(x)>-1+w_{m+1}>0$. As $x\downarrow b_m$ one has $F(x)\to-\infty$ and as $x\uparrow b_{m+1}$ one has $F(x)\to+\infty$; the stated bijection follows.

(4) Put $x=-t$, $t>0$, and
$$
g(t):=t^2\sum_{m\in I_j}\frac{w_m}{(b_m+t)^2}.
$$
Each term $w_m(t/(b_m+t))^2$ is strictly increasing in $t$ (its derivative is $2tw_mb_m/(b_m+t)^3>0$), so $g$ is strictly increasing. Also $g(0)=0$, and $g(t)\to\infty$ as $t\to\infty$ because $w_m\ge1$ and there are infinitely many terms (monotone convergence: each fixed summand tends to $w_m$, and $\sum w_m=\infty$). Hence there is a unique $t_->0$ with $g(t_-)=1$, i.e. a unique $\lambda_-=-t_-<0$ with
$$
F'(-t)=\frac{g(t)-1}{t^2}.
$$
Thus $F'>0$ on $(-\infty,\lambda_-)$ and $F'<0$ on $(\lambda_-,0)$, so $\lambda_-$ is a strict maximum with $\theta_-<0$ (all terms at $x<0$ are negative, and $F(-t)\to-\infty$ as $t\to0^+$). Finally, dominated convergence gives $F(-t)\to -G$ as $t\to\infty$ because $w_m/(b_m+t)\le w_m/b_m$ and $\sum w_m/b_m=G<\infty$. Therefore $F$ increases from $-G$ to $\theta_-$ on $(-\infty,\lambda_-)$, which gives $\theta_->-G$.

(5) Formula (4.4) follows from $\operatorname{Im}(1/z)=-v/|z|^2$ and $\operatorname{Im}(w/(b-z))=wv/|b-z|^2$. The first identity in (4.5) is (4.4) with $F(z)=\theta$. For the second, write
$$
\theta+G=\operatorname{Re}\left(\frac1z+\sum_m\frac{w_m}{b_m-z}\right)
=\frac{u}{|z|^2}+\sum_m\frac{w_m(b_m-u)}{|b_m-z|^2}
=\sum_m\frac{w_m b_m}{|b_m-z|^2},
$$
where the first identity in (4.5) was used to replace $u/|z|^2$ by $u\sum w_m/|b_m-z|^2$.

(6) Nonreal zeros of $F-\theta$ satisfy (4.5). Using only the terms with $b_m>2R$ (where $|b_m-z|\le b_m+R\le\frac32b_m$), for $|z|=R$,
$$
\frac1{R^2}=\sum_m\frac{w_m}{|b_m-z|^2}\ge\frac49\sum_{b_m>2R}\frac{w_m}{b_m^2}\ge cR^{-\alpha},
$$
with $\alpha=7/4$ or $5/4$ by (4.2). This is impossible for $R$ large, so all nonreal zeros lie in a fixed bounded set.

Next, $N(\theta)$ is locally constant on each component of $\mathbb R\setminus\{\theta_-,\theta_+\}$. Indeed, zeros cannot escape to infinity by the boundedness just proved, and a zero cannot cross the real axis at a regular real point $x_0$ with $F(x_0)=\theta_0$, $F'(x_0)\ne0$: by the inverse function theorem, near $x_0$ the local inverse $F^{-1}$ is holomorphic, maps a real neighbourhood of $\theta_0$ into a real neighbourhood of $x_0$ (as $F$ is real on the real axis), and hence the only solution of $F(z)=\theta$ near $x_0$ for real $\theta$ is real. The only real critical points of $F$ are $\lambda_\pm$ by (2)–(4). Thus $N$ can change only at $\theta_\pm$.

For $|\theta|$ large, $N(\theta)=0$: nonreal zeros stay in a fixed compact set; outside small disjoint disks around the finitely many poles in that set, $|F|$ is bounded, so no zero can occur there for large $|\theta|$; inside each disk around a pole $p$ with principal part $c_p/(z-p)$, Rouché's theorem gives exactly one zero of $F-\theta$ for large $|\theta|$, and it must be real because $F$ is real on the real axis and the disk is conjugation-invariant (a nonreal zero would force its conjugate to be a second zero in the disk). This also covers the pole at $0$.

At $\theta=\theta_+$, $F-\theta_+$ has a double zero at $\lambda_+$ with $F''(\lambda_+)>0$, and in a small disk $D$ around $\lambda_+$ there are no other zeros. If $F-\theta_+$ had a nonreal zero $z_0\in\mathbb C^+$, then by Rouché's theorem it would persist for all real $\theta$ sufficiently close to $\theta_+$, in particular for $\theta>\theta_+$; but we already know $N=0$ on $(\theta_+,\infty)$ (from large positive $\theta$ and constancy), contradiction. Hence $N(\theta_+)=0$. For $\theta<\theta_+$ close to $\theta_+$, Rouché gives exactly two zeros in $D$; there is no real solution there because $F\ge\theta_+$ on $(0,b_{\min I_j})$, so they are nonreal conjugate and $N(\theta)=1$; for $\theta>\theta_+$ close to $\theta_+$ the two zeros in $D$ are the two real roots (one on each side of the strict minimum), so $N=0$. By constancy, $N=1$ on $(\theta_-,\theta_+)$ and $N=0$ on $(\theta_+,\infty)$. The same analysis at the strict maximum $\lambda_-$ (where $N=0$ on $(-\infty,\theta_-)$ is already known from large negative $\theta$) gives $N(\theta_-)=0$, $N=0$ just below $\theta_-$ and $N=1$ just above; hence $N=0$ on $(-\infty,\theta_-)$. This proves (4.6). $\square$

### 4.1 The scalar channel operator

Decompose $L^2(0,1)=L^2_{\mathrm{sym}}\oplus L^2_{\mathrm{antisym}}$, where $L^2_{\mathrm{sym}}$ is spanned by $\varphi_{2m+1}$ and $L^2_{\mathrm{antisym}}$ by $\varphi_{2m}$. Clearly $A=A_0\oplus A_1$ with $A_0\varphi_{2m+1}=b_{0,m}\varphi_{2m+1}$ and $A_1\varphi_{2m}=b_{1,m}\varphi_{2m}$. Also $E_0$ vanishes on $L^2_{\mathrm{antisym}}$ and $E_1$ vanishes on $L^2_{\mathrm{sym}}$, while $w_0\in L^2_{\mathrm{sym}}$ and $w_1\in L^2_{\mathrm{antisym}}$. Put
$$
H_j:=L^2_{\mathrm{parity\ }j}\oplus\mathbb C,\qquad [(u,a),(v,b)]_j=\langle u,v\rangle-\bar a b,
$$
and define the scalar symmetric operator $S^{(j)}$ by $D(S^{(j)})=\{(u,E_j(u)):u\in D(A_j)\}$, $S^{(j)}(u,E_j(u))=(A_j u,0)$. Its self-adjoint extensions in the sense of (0.10) are
$$
D(S^{(j)}_\theta)=\{(v_0+\beta w_j,b):v_0\in D(A_j),\ \beta,b\in\mathbb C,\ E_j(v_0)-b=\theta\beta\},
\qquad S^{(j)}_\theta(v_0+\beta w_j,b)=(A_jv_0,-\beta).
\tag{4.7}
$$
The scalar boundary problem is the one-dimensional version of Theorem A; its Weyl function is exactly $R_j$.

**Proposition 4.2 (spectrum of $S^{(j)}_\theta$).** Let $\theta\in\mathbb R$ and let $\theta_{j,\pm},\lambda_{j,\pm}$ be the numbers of (0.18)–(0.19).
1. For $\lambda\notin\{0\}\cup\{b_{j,m}\}$ satisfying $R_j(\lambda)=\theta$, the vector
   $$
   x_\lambda:=\left(A_j(A_j-\lambda)^{-1}w_j,-\frac1\lambda\right)
   \tag{4.8}
   $$
   is an eigenvector of $S^{(j)}_\theta$ with eigenvalue $\lambda$, and
   $$
   [x_\lambda,x_\lambda]_j=\|A_j(A_j-\lambda)^{-1}w_j\|^2-\frac1{\lambda^2}
   =\sum_{m\in I_j}\frac{w_{j,m}}{(b_{j,m}-\lambda)^2}-\frac1{\lambda^2}=R_j'(\lambda).
   \tag{4.9}
   $$
   Conversely every eigenvalue of $S^{(j)}_\theta$ is of this form, except at $\theta=\theta_{j,\pm}$ where the double roots occur. There are no eigenvalues at $0$ or at the poles $b_{j,m}$ for finite $\theta$.
2. The zero set in $\mathbb C$ is the set of zeros of $R_j-\theta$, and the real spectrum is exactly as described in the proof below (equivalently Theorem D(3) for each channel $j$); in particular all real eigenvalues outside critical points are simple and the sign of their Krein norm is the sign of $R_j'$.
3. The number of nonreal conjugate pairs is one if $\theta\in(\theta_{j,-},\theta_{j,+})$ and zero otherwise.
4. At $\theta=\theta_{j,\pm}$, with $\lambda_*\in\{\lambda_{j,+},\lambda_{j,-}\}$,
   $$
   x_*=\left(A_j(A_j-\lambda_*)^{-1}w_j,-\frac1{\lambda_*}\right),\qquad
   y_*=\left((A_j-\lambda_*)^{-1}A_j(A_j-\lambda_*)^{-1}w_j,\frac1{\lambda_*^2}\right)
   \tag{4.10}
   $$
   satisfy
   $$
   S^{(j)}_{\theta_{j,\pm}}x_*=\lambda_*x_*,\qquad S^{(j)}_{\theta_{j,\pm}}y_*=\lambda_*y_*+x_*,\qquad [x_*,x_*]_j=R_j'(\lambda_*)=0.
   \tag{4.11}
   $$

*Proof.* Let $x=(v_0+\beta w_j,b)\in D(S^{(j)}_\theta)$ be an eigenvector with eigenvalue $\lambda$: $A_jv_0=\lambda(v_0+\beta w_j)$, $-\beta=\lambda b$, $E_j(v_0)-b=\theta\beta$. If $\beta=0$, then $\lambda b=0$; for $\lambda\ne0$ we get $b=0$ and $E_j(v_0)=0$, while $A_jv_0=\lambda v_0$. Hence $v_0=c\varphi_k$ for some mode in channel $j$, but $E_j(\varphi_k)\ne0$ for every mode in channel $j$; thus $c=0$. For $\lambda=0$, $v_0=0$ and then $b=0$. If $\beta\ne0$, then $\lambda\ne0$ and $b=-\beta/\lambda$. If $\lambda\notin\sigma(A_j)$, then $v_0=\lambda\beta(A_j-\lambda)^{-1}w_j$ and
$$
E_j(v_0)=\lambda\beta\,E_j((A_j-\lambda)^{-1}w_j)
=\beta\sum_m\frac{\lambda w_{j,m}}{b_{j,m}(b_{j,m}-\lambda)}
=\beta\,Q_j(\lambda),
$$
so the boundary condition becomes $R_j(\lambda)\beta=\theta\beta$, i.e. $R_j(\lambda)=\theta$. With $\beta=1$ this gives (4.8); (4.9) follows from the spectral theorem. If $\lambda=b_{j,m}$ is in the point spectrum of $A_j$, solvability of $(A_j-b_{j,m})v_0=b_{j,m}\beta w_j$ requires $\langle\varphi_m,w_j\rangle=e_{j,m}/b_{j,m}=0$, impossible since $e_{j,m}\ne0$; so no pole eigenvalue. This proves (1).

The real root count follows immediately from Lemma 4.1(2)–(4): on each gap $(b_m,b_{m+1})$ one root with $R_j'>0$; on $(0,b_{\min I_j})$ two roots for $\theta>\theta_{j,+}$, one double neutral root at $\theta_{j,+}$, none below; on $(-\infty,0)$ the monotonicity in Lemma 4.1(4) gives two roots when $-G_j<\theta<\theta_{j,-}$ (left $R_j'>0$, right $R_j'<0$), one root when $\theta\le-G_j$ (in $(\lambda_{j,-},0)$, $R_j'<0$), and none when $\theta>\theta_{j,-}$. This proves (2).

Part (3) is Lemma 4.1(6), and part (4) is checked directly: $E_j(A_j(A_j-\lambda_*)^{-1}w_j)=Q_j(\lambda_*)$, so the boundary condition for $x_*$ reads $Q_j(\lambda_*)+1/\lambda_*=R_j(\lambda_*)=\theta_{j,\pm}$. For $y_*$ we have $\beta=0$, $v_0=(A_j-\lambda_*)^{-1}A_j(A_j-\lambda_*)^{-1}w_j\in D(A_j)$ and
$$
E_j(v_0)=\sum_m\frac{w_{j,m}}{(b_{j,m}-\lambda_*)^2}
=R_j'(\lambda_*)+\frac1{\lambda_*^2}=\frac1{\lambda_*^2},
$$
so $E_j(v_0)-b=0=\theta_{j,\pm}\cdot0$. Moreover $(S_\theta-\lambda_*)y_*=(A_jv_0-\lambda_*v_0,-\lambda_*/\lambda_*^2)=(A_j(A_j-\lambda_*)^{-1}w_j,-1/\lambda_*)=x_*$, and $[x_*,x_*]_j=R_j'(\lambda_*)=0$. $\square$

### 4.2 Evaluation of the critical constants

The constants in (0.20) are obtained by solving $R_j'(\lambda)=0$ with the explicit closed forms (0.15) at 60-digit precision; the residuals $|R_j'(\lambda_{j,\pm})|$ are below $10^{-50}$ in `verify.py`. Uniqueness follows from Lemma 4.1(2),(4); the brackets used for bisection are $40<\lambda_{0,+}<41$, $-235<\lambda_{0,-}<-234$, $156<\lambda_{1,+}<157$, $-196<\lambda_{1,-}<-195$. The strict ordering (0.21) is separated by large margins and is checked directly in `verify.py` together with $G_0=1/48$ and $G_1=1/12$. (These are transcendental constants defined by the displayed equations; no closed elementary form is asserted.)

---

## 5. Proofs of the matrix theorems

### 5.1 Proof of Theorem C

Recall that the number of negative squares $\kappa(K)$ of a $\mathbb C^{2\times2}$-valued kernel $S_K$ on $\mathbb C^+$ is the maximal complex dimension of a subspace of finitely supported $\mathbb C^2$-valued data on $\mathbb C^+$ on which the Hermitian form $\sum_{\alpha,\beta}v_\alpha^*S_K(z_\alpha,z_\beta)v_\beta$ is negative definite. Let $Q(z)=\operatorname{diag}(Q_0(z),Q_1(z))$. For $z=u+iv\in\mathbb C^+$ and $\beta\in\mathbb C^2\setminus\{0\}$,
$$
\operatorname{Im}\big(\beta^*Q(z)\beta\big)
=v\sum_{k\ge1}\frac{|e_k^{\mathsf T}\beta|^2}{|a_k-z|^2}>0,
$$
because the vectors $e_k$ contain both coordinate directions (odd $k$ give $(e_{0,m},0)$ and even $k$ give $(0,e_{1,m})$). Thus the matrix Schur kernel
$$
S_Q(z,w):=\frac{Q(z)-Q(w)^*}{z-\bar w}
$$
is positive semidefinite: for finitely supported data $(z_\alpha,v_\alpha)$ one has $\sum_{\alpha,\beta}v_\alpha^*S_Q(z_\alpha,z_\beta)v_\beta\ge0$.

Now $K(z)=Q(z)+z^{-1}I_2$, so
$$
S_K(z,w)=S_Q(z,w)-\frac{1}{z\bar w}I_2.
\tag{5.1}
$$
Consequently, for any finite data,
$$
\sum_{\alpha,\beta}v_\alpha^*S_K(z_\alpha,z_\beta)v_\beta
=\sum_{\alpha,\beta}v_\alpha^*S_Q(z_\alpha,z_\beta)v_\beta
-\sum_{j=0}^1\left|\sum_\alpha\frac{\overline{v_{\alpha,j}}}{z_\alpha}\right|^2.
\tag{5.2}
$$
If a subspace of vector-valued data is negative definite for the form on the left, the two linear functionals $L_j(v):=\sum_\alpha\overline{v_{\alpha,j}}/z_\alpha$ must be injective on it (if both vanished, the right side of (5.2) would be $\ge0$); hence its dimension is at most $2$. Thus $\kappa(K)\le2$.

For the lower bound, take a single point $z=i$ and data supported there. Then
$$
S_K(i,i)=\frac{K(i)-K(i)^*}{2i}=\operatorname{diag}\big(\operatorname{Im}R_0(i),\operatorname{Im}R_1(i)\big).
$$
Using $\operatorname{Im}R_j(i)=-1+\sum_m w_{j,m}/(b_{j,m}^2+1)$ and the bounds
$$
\sum_{m\ge0}\frac{2}{b_{0,m}^2+1}
<\frac{2}{\pi^8}\sum_{m\ge0}\frac1{(2m+1)^8}
<\frac{2}{97^2}\sum_{m\ge0}\frac1{(2m+1)^8}<10^{-3}<1,
$$
$$
\sum_{m\ge1}\frac{2(2m\pi)^2}{b_{1,m}^2+1}
=\sum_{m\ge1}\frac{2(2m\pi)^2}{(2m\pi)^8+1}\le \frac{2}{(2\pi)^6}\sum_{m\ge1}\frac1{m^6}<10^{-3}<1
$$
(using $\pi^4>97$ and $(2m+1)\le3m$ for $m\ge1$ in the first line), we get $\operatorname{Im}R_j(i)<0$. Hence $S_K(i,i)$ is negative definite on the $2$-dimensional fiber $\mathbb C^2$ at $i$, giving $\kappa(K)\ge2$. Therefore $\kappa(K)=2$. $\square$

### 5.2 Proof of Theorem D

Because $A=A_0\oplus A_1$, $E_0$ vanishes on the antisymmetric subspace, $E_1$ vanishes on the symmetric subspace, $w_0\in L^2_{\mathrm{sym}}$ and $w_1\in L^2_{\mathrm{antisym}}$, the Pontryagin space decomposes as the Krein-orthogonal direct sum
$$
\mathsf H=\big(L^2_{\mathrm{sym}}\oplus\mathbb C e_0\big)\oplus\big(L^2_{\mathrm{antisym}}\oplus\mathbb C e_1\big),
$$
where $e_0,e_1$ is the standard basis of $\mathbb C^2$. For $\Theta=\operatorname{diag}(\theta_0,\theta_1)$ the boundary conditions (0.10) decouple coordinatewise:
$$
E_j(v_{0,j})-b_j=\theta_j\beta_j\qquad(j=0,1),
$$
and $S^\dagger(v_0+W\beta,b)=(Av_0,-\beta)$ preserves the decomposition. Hence
$$
S_{\operatorname{diag}(\theta_0,\theta_1)}
\cong S^{(0)}_{\theta_0}\oplus S^{(1)}_{\theta_1}
$$
as self-adjoint operators in Pontryagin spaces, with the direct sum orthogonal for $[\cdot,\cdot]$. The spectrum is the union of the two channel spectra with multiplicity, and the scalar Proposition 4.2 applied to each channel gives statements (2)–(4). Statement (5) follows from (0.21) and (0.22): the channel-$0$ window is the larger interval $(\theta_{0,-},\theta_{0,+})$, while the channel-$1$ window is $(\theta_{1,-},\theta_{1,+})\subset(\theta_{0,-},\theta_{0,+})$, so the sum (0.22) is $2$ precisely on the smaller window, $1$ on the two annular intervals, and $0$ outside the large window. Statement (6): at $\Theta=0$ both $0$'s lie in the two windows (since $\theta_{j,-}<0<\theta_{j,+}$), so Proposition 4.2 gives one simple zero $z_j\in\mathbb C^+$ of $R_j(z)=0$ in each channel; `verify.py` finds the values (0.23) with residuals below $10^{-45}$ and they are visibly distinct ($|z_0-z_1|\approx110.2$). The remaining numerical witnesses in (6) follow from Proposition 4.2; the stated roots solve $R_0(x)=\theta$ and their $R_0'$ signs are checked in `verify.txt`. Statement (7) follows because a pole value of one channel is a regular point of the other channel; solving $R_j(\lambda)=\theta_j$ there gives the stated equivalence and an eigenvector with $\beta=e_j$. For the negative-square ledger, write a scalar-channel eigenvector at $z\in\mathbb C^+$ as $x=p+iq$ with $p,q$ in the real form of $H_j$. Since the scalar operator has real coefficients, $\bar x$ is an eigenvector at $\bar z$ and $[x,x]=[p,p]+[q,q]=0$. The real span of $p,q$ cannot be totally isotropic because the negative index of $H_j$ is $1$; hence its Gram determinant $[p,p][q,q]-[p,q]^2=-[p,p]^2-[p,q]^2$ is strictly negative, so the real two-plane has signature $(1,1)$. Thus each nonreal pair accounts for exactly one negative square. Together with the positive-norm real eigenvalues and the scalar classification, this gives the stated ledger and uses the total index $2$ of $\mathsf H$. $\square$

---

## 6. Scope and limitations

* The theorem is for the **Navier** biharmonic operator $d^4/dx^4$ on $(0,1)$ with interior trace pair $(u(1/2),u'(1/2))$. It does not treat clamped or free boundary conditions, higher-order operators $d^{2m}$ with $m>2$, or general metric graphs. A rescaling to an interval of arbitrary length is immediate but is not stated separately.
* The boundary space constructed is four-dimensional with symplectic form $\Omega$ and Hermitian form $h$ of signature $(2,2)$. The parametrization $S_\Theta$ for Hermitian $2\times2$ matrices is the chart of Lagrangian planes transverse to $\{\beta=0\}$. Maximal isotropic planes not transverse to $\{\beta=0\}$ (e.g. mixed conditions $\beta_2=d_1=0$, which are limits of the chart) are part of the full boundary triple but their spectral classification is not claimed here. The full spectral classification is proved for the diagonal two-parameter family $\Theta=\operatorname{diag}(\theta_0,\theta_1)$ (which includes real scalar multiples $\theta I$); for general non-diagonal Hermitian $\Theta$ we claim only the boundary triple, the resolvent formula and the Weyl-matrix index $\kappa(K)=2$.
* The abstract Pontryagin-space operator $S_\Theta$ is the four-dimensional analogue of the scalar Pontryagin point-interaction model of Krein I m2. It is not a literal local operator on $L^2(0,1)$ alone with a classical $\delta$-potential; the two trace functionals are encoded by coupling to a two-dimensional indefinite fiber. No claim is made about self-adjoint realizations of the biharmonic form with classical boundary conditions beyond the boundary triple itself.
* No literature-priority claim is made. The classical partial fraction expansions (3.1), Sobolev embedding $H^4\hookrightarrow C^3$, the argument principle/Rouché theorem and elementary Pontryagin-space linear algebra are used as tools; the new material is the Navier two-trace boundary triple, the explicit $2\times2$ Weyl matrix (0.15), the index theorem $\kappa(K)=2$, and the sharp two-parameter spectral classification with constants (0.20)–(0.23).
* No claim is made about the ordering of the critical values except the strict inequalities (0.21), which are verified numerically to high precision from the explicit equations defining them; no closed elementary form for $\lambda_{j,\pm},\theta_{j,\pm}$ is asserted.

---

## 7. Verification summary

`verify.py` is deterministic (fixed seed `20241227`) and uses only NumPy, SymPy and mpmath (60-digit working precision). It performs 94 checks in eight groups:
1. exact values $G_0=1/48,G_1=1/12$ in SymPy; closed forms (0.15) against direct spectral series at real and complex points (errors $<10^{-40}$); strict Herglotz inequalities for $Q_0,Q_1$ at sample points;
2. parity annihilation $E_0(\text{even})=E_1(\text{odd})=0$, evaluation weights, density witnesses in both channels, and the Riesz identity $E_j(u)=\langle w_j,Au\rangle$ in finite Fourier truncations;
3. signature $(2,2)$ of $h=i\Omega$ and isotropy of Hermitian graphs $d=\Theta\beta$ versus failure for a non-Hermitian matrix;
4. critical points by bisection on explicit brackets, residuals $R_j'(\lambda_{j,\pm})<10^{-35}$, signs of $R_j''$, strict ordering (0.21), derivative signs in all regions and on gaps, and the identity $t_-^2\sum w/(b+t_-)^2=1$;
5. existence and residuals of the nonreal roots at $\theta=0$ and inside both windows, distinctness, and numerical winding numbers $1$ inside / $0$ outside both windows via a rectangular contour in $\mathbb C^+$;
6. $\operatorname{Im}R_j(i)<0$, negative definiteness of $S_K(i,i)$, positive semidefiniteness of the sampled $S_Q$ block matrix, and at most/attaining two negative eigenvalues for sampled $S_K$;
7. real root counts and signs of $R'$ in the regimes $\theta>\theta_+$, $-G<\theta<\theta_-$, $\theta<-G$, and inside the window; Jordan-chain endpoint derivative checks;
8. the diagonal two-parameter regime counts, mixed-channel nonreal witnesses, and the cross-channel pole-eigenvalue identities of Theorem D(7).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. The numerical checks corroborate the analytic proofs; the proofs do not depend on the numerical approximations except for the identification of the transcendental constants (0.20)–(0.21) and the numerical representatives in (0.23).
