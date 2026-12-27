# Krein-space spectrum of the fractional Laplacian with finite-rank indefinite weights, sharp two-mode thresholds, and exact finite-mode truncation indices for a sign-changing trigonometric weight

**Member:** `m4` — **swarm:** `smy58rl4k` — **direction:** `d8`.

**Status.** Complete, self-contained proofs of Theorem A, Theorem B and Theorem C
below, with deterministic symbolic/numerical verification in `verify.py` and
saved output in `verify_output.txt` ending in `ALL CHECKS PASSED`. No
literature-priority claim is made. Archived inputs, classical facts and new
material are separated in `sources.md`.

---

## 1. Summary of results

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$, with the inner product
$$
\langle f,g\rangle=\int_0^{2\pi}\overline{f(x)}\,g(x)\,dx
\qquad(\text{linear in the second argument}),
$$
and let
$$
e_n(x)=\frac{e^{inx}}{\sqrt{2\pi}}\quad(n\in\mathbb Z),\qquad
A_s:=(-\Delta)^s+m^2,\qquad
A_s e_n=a_n e_n,\qquad a_n:=|n|^{2s}+m^2,
\tag{1.1}
$$
where $s>0$ and $m>0$ are fixed. For $\varphi\in L^2(\mathbb T)$ write
$\widehat\varphi(n)=\frac1{2\pi}\int_0^{2\pi}e^{-inx}\varphi(x)\,dx$, so that
$\langle e_n,\varphi\rangle=\sqrt{2\pi}\,\widehat\varphi(n)$.

We study generalized eigenvalue problems
$$
A_s u=\lambda W u
\tag{1.2}
$$
with an **indefinite weight operator** $W$ which is a finite-rank perturbation
of the identity,
$$
W=I+\sum_{j=1}^k c_j\,|\varphi_j\rangle\langle\varphi_j|
  =I+\Phi C\Phi^*,
\qquad c_j\in\mathbb R\setminus\{0\},
\tag{1.3}
$$
where $|\varphi\rangle\langle\varphi|f:=\varphi\langle\varphi,f\rangle$,
$\Phi:\mathbb C^k\to L^2(\mathbb T)$ is $\Phi z=\sum_{j=1}^k z_j\varphi_j$, and
$C=\operatorname{diag}(c_1,\dots,c_k)$. We assume $\varphi_1,\dots,\varphi_k$
are linearly independent and put
$$
G:=\Phi^*\Phi=(G_{ij})_{1\le i,j\le k},\qquad
G_{ij}=\langle\varphi_i,\varphi_j\rangle .
\tag{1.4}
$$
Write $n_+(X)$ and $n_-(X)$ for the numbers of positive and negative
eigenvalues (counted with multiplicity) of a Hermitian matrix $X$, or for the
dimensions of maximal positive/negative subspaces of a Hermitian form.

### Theorem A (finite-rank indefinite weights: Krein space, exact spectrum, spectral shift and Weyl law)

Assume $C^{-1}+G$ is nonsingular and set
$$
q:=n_-(W)=n_+(C^{-1}+G)-n_+(C^{-1}).
\tag{1.5}
$$
Then $W$ is invertible, and:

1. **Krein/Pontryagin structure.** The space
   $$
   K_W:=\bigl(L^2(\mathbb T),\,[f,g]_W:=\langle f,Wg\rangle\bigr)
   \tag{1.6}
   $$
   is a Pontryagin space $\Pi_q$ with fundamental symmetry
   $J=\operatorname{sign}(W)$; its negative index is $q$. If $q=0$, $K_W$ is a
   Hilbert space (equivalent positive inner product).

2. **Krein self-adjointness and reality of the spectrum.** The operator
   $$
   T_s:=W^{-1}A_s,\qquad \operatorname{Dom}(T_s)=H^{2s}(\mathbb T),
   \tag{1.7}
   $$
   is self-adjoint in $K_W$ and has compact inverse
   $T_s^{-1}=A_s^{-1}W$. Its spectrum is real, discrete, of finite
   multiplicity and unbounded above; it consists of **exactly $q$ negative
   eigenvalues** (counted with multiplicity) and infinitely many positive
   eigenvalues. Every eigenvector $u\ne0$ of $T_s$ with eigenvalue $\lambda\in\mathbb R$ obeys
   $$
   [u,u]_W=\langle u,Wu\rangle=\frac{\langle u,A_su\rangle}{\lambda},
   \qquad\text{hence}\qquad
   \operatorname{sign}\,[u,u]_W=\operatorname{sign}\lambda .
   \tag{1.8}
   $$
   In particular the negative spectral subspace is negative definite in
   $K_W$ and has dimension $q$; the positive spectral subspace is positive
   definite.

3. **Secular determinant.** For $\lambda\in\mathbb C\setminus\sigma(A_s)$,
   $\lambda$ is an eigenvalue of $T_s$ if and only if
   $$
   \det\!\bigl(M(\lambda)-\lambda^{-1}C^{-1}\bigr)=0,
   \qquad
   M_{ij}(\lambda):=\bigl\langle\varphi_i,(A_s-\lambda)^{-1}\varphi_j\bigr\rangle
   =2\pi\sum_{n\in\mathbb Z}
   \frac{\overline{\widehat\varphi_i(n)}\,\widehat\varphi_j(n)}
        {a_n-\lambda}.
   \tag{1.9}
   $$
   For real $\lambda\notin\sigma(A_s)$ the matrix $M(\lambda)$ is Hermitian,
   and the matrix $M(\lambda)-\lambda^{-1}C^{-1}$ is real symmetric when the
   $\varphi_j$ are real.

4. **Exact spectral shift.** Let $\lambda>0$ satisfy
   $\lambda\notin\sigma(A_s)\cup\sigma(T_s)$ and define
   $$
   N_T(\lambda):=\#\{\mu\in\sigma(T_s):\mu<\lambda\},\qquad
   N_0(\lambda):=\#\{n\in\mathbb Z:a_n<\lambda\},
   \tag{1.10}
   $$
   both counted with multiplicity (both are finite). Then
   $$
   N_T(\lambda)-N_0(\lambda)
   =q+n_+\!\bigl(M(\lambda)-\lambda^{-1}C^{-1}\bigr)-n_-(C^{-1}).
   \tag{1.11}
   $$
   In particular the difference $N_T(\lambda)-N_0(\lambda)$ is an explicit
   integer-valued step function determined by the inertia of a $k\times k$
   Hermitian matrix.

5. **Exact and asymptotic Weyl law.** For $\lambda>m^2$ with
   $\lambda\notin\sigma(A_s)\cup\sigma(T_s)$ one has the exact identity
   $$
   N_T(\lambda)
   =2\Bigl\lfloor(\lambda-m^2)^{1/(2s)}\Bigr\rfloor+1
    +q+n_+\!\bigl(M(\lambda)-\lambda^{-1}C^{-1}\bigr)-n_-(C^{-1}).
   \tag{1.12}
   $$
   Consequently
   $$
   N_T(\lambda)=2\,\lambda^{1/(2s)}+O(1)\qquad(\lambda\to+\infty),
   \tag{1.13}
   $$
   and the positive eigenvalues $\lambda_1^+\le\lambda_2^+\le\cdots$ of
   $T_s$, counted with multiplicity, satisfy
   $$
   \lambda_j^+=\Bigl(\frac j2\Bigr)^{2s}\bigl(1+o(1)\bigr)\qquad(j\to\infty).
   \tag{1.14}
   $$

### Theorem B (one-mode and two-mode sharp thresholds; all constants algebraic)

**(a) One mode.** Let $\varphi(x)=\cos x$ and $W=I+c|\varphi\rangle\langle\varphi|$.
Then $W$ is invertible iff $c\ne-1/\pi$, and the Pontryagin index is
$$
q=\begin{cases}0,&c>-1/\pi,\\ 1,&c<-1/\pi.\end{cases}
\tag{1.15}
$$
The complete spectrum of $T_s$ is
$$
\left\{\frac{a_1}{1+\pi c}\right\}\ \cup\ \bigl\{a_n:n\in\mathbb Z,\ n\ne\pm1\bigr\}\ \cup\ \{a_1\},
\qquad a_1=1+m^2.
\tag{1.16}
$$
For $c<-1/\pi$ the eigenvalue $a_1/(1+\pi c)$ is negative and tends to
$-\infty$ as $c\uparrow-1/\pi$ (and to $0^-$ as $c\to-\infty$); for
$c\downarrow-1/\pi$ the same branch tends to $+\infty$. Thus $c=-1/\pi$ is a
sharp spectral-flow threshold through infinity.

**(b) Two overlapping modes.** Let
$$
\varphi_1(x)=\cos x,\qquad \varphi_2(x)=\cos x+\cos 2x,\qquad
W=I+c\bigl(|\varphi_1\rangle\langle\varphi_1|+|\varphi_2\rangle\langle\varphi_2|\bigr),
\tag{1.17}
$$
and set $a_1=1+m^2$, $a_2=4^s+m^2$,
$\mu_\pm:=\frac{3\pm\sqrt5}{2}$, and
$$
c_1^*:=-\frac{\mu_-}{\pi}=-\frac{3-\sqrt5}{2\pi}\approx-0.121584,
\qquad
c_2^*:=-\frac{\mu_+}{\pi}=-\frac{3+\sqrt5}{2\pi}\approx-0.833346 .
\tag{1.18}
$$
Then $W$ is invertible iff $c\ne c_1^*,c_2^*$, and
$$
q=\begin{cases}
0,&c>c_1^*,\\
1,&c_2^*<c<c_1^*,\\
2,&c<c_2^*.
\end{cases}
\tag{1.19}
$$
The complete spectrum of $T_s$ is the union of
$$
\{a_n: |n|\ge3\}\ \cup\ \{a_1\ (\text{mode }\sin x),\ a_2\ (\text{mode }\sin 2x)\}
\tag{1.20}
$$
and the two roots of the quadratic
$$
(1+3\pi c+\pi^2c^2)\lambda^2
-\bigl[a_1(1+\pi c)+a_2(1+2\pi c)\bigr]\lambda
+a_1a_2=0.
\tag{1.21}
$$
The roots are real; their signs are:
both positive for $c>c_1^*$; one positive and one negative for
$c_2^*<c<c_1^*$; both negative for $c<c_2^*$. Explicitly,
$$
\lambda_\pm(c)=\frac{a_1(1+\pi c)+a_2(1+2\pi c)
 \pm\sqrt{\Delta(c)}}{2(1+3\pi c+\pi^2c^2)},
\tag{1.22}
$$
where
$$
\Delta(c)=\bigl[a_1(1+\pi c)+a_2(1+2\pi c)\bigr]^2
 -4a_1a_2(1+3\pi c+\pi^2c^2)\ge0.
\tag{1.23}
$$
At $c=c_1^*$ (respectively $c=c_2^*$), one eigenvalue escapes through
infinity and the remaining finite root is positive (respectively negative).
The thresholds $c_1^*,c_2^*$ and the index $q$ are independent of $s>0$ and
$m>0$; only the locations (1.20) and (1.22) depend on $s,m$.

### Theorem C (sign-changing multiplication weight; exact Fourier–Galerkin index and infinite continuum index)

Let $b\in(-1,1)$ and $w_b(x):=\cos x+b$. Let $P_N$ be the orthogonal
projection of $L^2(\mathbb T)$ onto
$V_N=\operatorname{span}\{e_n:|n|\le N\}$ (dimension $2N+1$), and define the
Fourier–Galerkin truncations
$$
A_{s,N}:=P_NA_sP_N,\qquad W_{b,N}:=P_NM_{w_b}P_N,
\tag{1.24}
$$
where $M_{w_b}$ is multiplication by $w_b$.

1. **Infinite continuum index.** The quadratic form
   $q_b(g)=\int_0^{2\pi}w_b(x)|g(x)|^2\,dx$ on $C^\infty(\mathbb T)$ has
   infinite positive index and infinite negative index. Hence the indefinite
   weight problem $A_su=\lambda w_bu$ admits no Pontryagin-space realization
   with finite negative index.

2. **Exact finite-mode index.** The matrix $W_{b,N}$ has the $2N+1$
   eigenvalues
   $$
   b+\cos\frac{k\pi}{2N+2},\qquad k=1,\dots,2N+1.
   \tag{1.25}
   $$
   The truncated generalized eigenvalue problem
   $$
   A_{s,N}u=\lambda W_{b,N}u,\qquad 0\ne u\in V_N,
   \tag{1.26}
   $$
   has exactly
   $$
   q_N(b):=\left\lceil 2(N+1)\frac{\arccos b}{\pi}\right\rceil-1
   \tag{1.27}
   $$
   negative eigenvalues (counted with multiplicity; finite eigenvalues,
   including the case when $W_{b,N}$ is singular). Moreover
   $$
   \frac{q_N(b)}{2N+1}
   \longrightarrow \frac{\arccos b}{\pi}
   =\frac{\bigl|\{x\in[0,2\pi):w_b(x)<0\}\bigr|}{2\pi},
   \qquad N\to\infty .
   \tag{1.28}
   $$
   Both $q_N(b)$ and its limit are independent of $s>0$ and $m>0$.

**Ghost/positivity interpretation.** In $A_su=\lambda Wu$, the number
$q=n_-(W)$ is the number of negative-norm (ghost) modes: by (1.8) the Krein
norm of an eigenmode has the sign of its eigenvalue, so exactly the $q$
negative eigenvalues are ghosts and the negative spectral subspace is
negative definite of dimension $q$. If $q=0$ the problem is a positive-metric
Hilbert-space problem. A genuine sign-changing multiplication weight has
infinite negative index (Theorem C(1)), while its Fourier–Galerkin
truncations have the exact ghost count $q_N(b)$ of (1.27), growing like
$2N\arccos b/\pi$; the fractional order $s$ affects the locations of the
eigenvalues and the Weyl exponent, but not the index count.

---

## 2. Setup and elementary algebraic facts

We use the convention that $n_\pm(X)$ for a Hermitian $k\times k$ matrix $X$
is the number of positive/negative eigenvalues counted with multiplicity; for
an indefinite form on a Hilbert space it is the maximal dimension of a
subspace on which the form is positive/negative definite. The following
finite-rank inertia lemma is classical (Schur complement/Sylvester law); we
give a short complete proof adapted to the applications.

### Lemma 1 (finite-rank inertia shift)

Let $\mathcal H$ be a complex Hilbert space, let $A$ be a bounded
self-adjoint operator on $\mathcal H$ with $0\notin\sigma(A)$ and
$n_-(A)<\infty$, let $k\ge1$, let $\Phi:\mathbb C^k\to\mathcal H$ be bounded
with finite-dimensional range, and let $C$ be an invertible Hermitian
$k\times k$ matrix. Assume $A':=A+\Phi C\Phi^*$ is invertible. Then
$$
n_-(A')-n_-(A)
 =n_+\!\bigl(C^{-1}+\Phi^*A^{-1}\Phi\bigr)-n_+(C^{-1}).
\tag{2.1}
$$
In particular, if $A>0$ then $n_-(A+\Phi C\Phi^*)=n_+(C^{-1}+\Phi^*A^{-1}\Phi)-n_+(C^{-1})$.

**Proof.** *Step 1 (finite-dimensional case).* Let $S$ be an invertible
Hermitian $N\times N$ matrix, $\Phi:\mathbb C^k\to\mathbb C^N$,
$C=C^*$ invertible. Consider the bordered Hermitian matrix
\[
\mathscr B=
\begin{pmatrix} S & \Phi\\ \Phi^* & -C^{-1}\end{pmatrix}.
\]
Eliminating the invertible lower-right block gives the Schur complement
$S+\Phi C\Phi^*$; eliminating the invertible upper-left block gives the Schur
complement $-C^{-1}-\Phi^*S^{-1}\Phi$. Sylvester's law of inertia applied in
the two orders gives
\begin{align*}
n_+(\mathscr B)
 &=n_+(S+\Phi C\Phi^*)+n_+(-C^{-1})
  =n_+(S+\Phi C\Phi^*)+n_-(C^{-1}),\\
n_+(\mathscr B)
 &=n_+(S)+n_+\bigl(-(C^{-1}+\Phi^*S^{-1}\Phi)\bigr)
  =n_+(S)+n_-\bigl(C^{-1}+\Phi^*S^{-1}\Phi\bigr).
\end{align*}
Hence
$n_+(S+\Phi C\Phi^*)-n_+(S)=n_-(C^{-1}+\Phi^*S^{-1}\Phi)-n_-(C^{-1})$.
Since $k\times k$ matrices satisfy $n_-(X)=k-n_+(X)$,
\[
n_-(S+\Phi C\Phi^*)-n_-(S)
 =-\bigl(n_+(S+\Phi C\Phi^*)-n_+(S)\bigr)
 =n_+\bigl(C^{-1}+\Phi^*S^{-1}\Phi\bigr)-n_+(C^{-1}).
\]

*Step 2 (reduction to finite dimensions).* Let $E\subset\mathcal H$ be a
finite-dimensional subspace containing $\operatorname{ran}\Phi$ and the
finite-dimensional negative spectral subspace of $A$. Decompose
$\mathcal H=E\oplus E^\perp$. On $E^\perp$ the operator $A$ is positive
definite and, since $A$ is bounded and $0\notin\sigma(A)$, its compression
$A_{22}=P_{E^\perp}A|_{E^\perp}$ is a bounded positive definite operator on
$E^\perp$ with bounded inverse. Write blocks relative to $E\oplus E^\perp$:
\[
A=\begin{pmatrix} A_{11}&A_{12}\\ A_{21}&A_{22}\end{pmatrix},\qquad
A'=\begin{pmatrix} A_{11}+V_{11}&A_{12}\\ A_{21}&A_{22}\end{pmatrix},
\qquad V:=\Phi C\Phi^* ,
\]
where the last identity holds because $\operatorname{ran}V\subset E$ and
$V|_{E^\perp}=0$ (so $V$ has only the $11$-block). By the Schur complement
inertia formula (the congruence
$(x,y)\mapsto(x-A_{12}A_{22}^{-1}y,y)$ preserves inertia and diagonalizes
the form to $S\oplus A_{22}$), with finite-dimensional Schur complements
$S:=A_{11}-A_{12}A_{22}^{-1}A_{21}$ and $S+V_{11}$, one has
\[
n_-(A)=n_-(S),\qquad n_-(A')=n_-(S+V_{11}).
\]
Moreover, the $E$--$E$ block of $A^{-1}$ equals $S^{-1}$, and since
$\operatorname{ran}\Phi\subset E$ and $\Phi^*E^\perp=0$,
\[
\Phi^*A^{-1}\Phi=\Phi^*S^{-1}\Phi .
\]
Applying Step 1 to the finite-dimensional matrix $S$ and the perturbation
$V_{11}=\Phi C\Phi^*$ yields (2.1). $\square$

### Lemma 2 (inertia invariant under the positive fractional congruence)

Let $W$ be bounded self-adjoint invertible on $L^2(\mathbb T)$ and set
$B:=A_s^{-1/2}WA_s^{-1/2}$. Then
$$
n_-(B)=n_-(W),\qquad n_+(B)=n_+(W)=\infty .
\tag{2.2}
$$

**Proof.** The map $A_s^{-1/2}:L^2(\mathbb T)\to L^2(\mathbb T)$ is bounded,
injective and has dense range $H^s(\mathbb T)$ (in Fourier coordinates it
multiplies $\widehat f(n)$ by $a_n^{-1/2}$). For $f,g\in L^2$,
\[
\langle f,Bg\rangle=\langle A_s^{-1/2}f,\;W A_s^{-1/2}g\rangle .
\]
If $V$ is a finite-dimensional subspace on which $B$ is negative definite,
then $A_s^{-1/2}V$ has the same dimension and $W$ is negative definite on it;
hence $n_-(B)\le n_-(W)$ (and similarly $n_+(B)\le n_+(W)$). Conversely, let
$N\subset L^2$ be a $q$-dimensional negative subspace for $W$ ($q=n_-(W)$);
choose a basis $w_1,\dots,w_q$ and approximate each $w_j$ in $L^2$ by
$w_j^\varepsilon\in H^s=\operatorname{ran}A_s^{-1/2}$. The Gram matrix
$\bigl(\langle w_i^\varepsilon,Ww_j^\varepsilon\rangle\bigr)$ converges to
the negative definite matrix $\bigl(\langle w_i,Ww_j\rangle\bigr)$, hence is
negative definite for all small $\varepsilon$. Its span lies in
$H^s=\operatorname{ran}A_s^{-1/2}$, and its preimage under $A_s^{-1/2}$ is a
$q$-dimensional negative subspace for $B$. Thus $n_-(B)\ge q$. The same
approximation argument with positive subspaces gives $n_+(B)=n_+(W)$. Since
$W-I$ has finite rank, $n_+(W)=\infty$. $\square$

### Lemma 3 (invertibility and Woodbury formula)

Assume $\varphi_1,\dots,\varphi_k$ are linearly independent. Then $\Phi$ is
injective and $G=\Phi^*\Phi$ is positive definite. Moreover
$$
W=I+\Phi C\Phi^*\ \text{is invertible}
\quad\Longleftrightarrow\quad
C^{-1}+G\ \text{is invertible},
\tag{2.3}
$$
and in this case
$$
W^{-1}=I-\Phi\,(C^{-1}+G)^{-1}\Phi^* .
\tag{2.4}
$$

**Proof.** If $Wu=0$ then $u=-\Phi C\Phi^*u\in\operatorname{ran}\Phi$; write
$u=\Phi z$. Then
$0=Wu=\Phi(I+CG)z$; since $\Phi$ is injective, $(I+CG)z=0$. Conversely, if
$(I+CG)z=0$ with $z\ne0$, then $u=\Phi z\ne0$ and $Wu=0$. Thus $W$ is
invertible iff $I+CG$ is invertible, which (multiplying by $C^{-1}$ on the
left) holds iff $C^{-1}+G$ is invertible. The identity (2.4) is checked
directly:
\[
(I+\Phi C\Phi^*)(I-\Phi(C^{-1}+G)^{-1}\Phi^*)
=I+\Phi\Bigl[C-(C^{-1}+G)^{-1}-CG(C^{-1}+G)^{-1}\Bigr]\Phi^*
=I ,
\]
because $C-CG(C^{-1}+G)^{-1}
=\bigl(C(C^{-1}+G)-CG\bigr)(C^{-1}+G)^{-1}
=(C^{-1}+G)^{-1}$. $\square$

---

## 3. Proof of Theorem A

### 3.1 The Krein space and the index formula

By Lemma 1 with $A=I$ (bounded self-adjoint, $n_-(I)=0$),
\[
q:=n_-(W)=n_+(C^{-1}+G)-n_+(C^{-1}).
\tag{3.1}
\]
Since $W-I=\Phi C\Phi^*$ has finite rank, $W$ is bounded, self-adjoint and,
by assumption and Lemma 3, invertible. Its spectrum consists of the
eigenvalue $1$ of infinite multiplicity together with the (at most $k$)
eigenvalues of the finite-dimensional compression of $W$ to
$\operatorname{ran}\Phi$. Hence $n_-(W)=q<\infty$ and $n_+(W)=\infty$. With
$J=\operatorname{sign}(W)$ and $|W|=(W^2)^{1/2}$, the form
\[
(f,g)_{K_W}:=[f,Jg]_W=\langle f,|W|g\rangle
\]
is a positive definite inner product inducing a norm equivalent to the
$L^2$-norm (because $|W|$ is bounded and bounded below), and
$K_W=K_+\oplus K_-$ with $K_\pm=\{f:Jf=\pm f\}$,
$\dim K_-=n_-(W)=q$. Thus $K_W$ is a Pontryagin space $\Pi_q$. This proves
Theorem A(1).

### 3.2 Self-adjointness, compact inverse and real spectrum

Let $T_s=W^{-1}A_s$ with $\operatorname{Dom}(T_s)=H^{2s}(\mathbb T)$. For
$u,v\in H^{2s}$,
\[
[T_su,v]_W=\langle W^{-1}A_su,Wv\rangle=\langle A_su,v\rangle
=\langle u,A_sv\rangle=[u,T_sv]_W,
\]
because $W^{-1}$ and $A_s$ are self-adjoint. Moreover
$T_s^{-1}=A_s^{-1}W$ is bounded, and for $u,v\in L^2$,
\[
[T_s^{-1}u,v]_W=\langle A_s^{-1}Wu,Wv\rangle
=\langle Wu,A_s^{-1}Wv\rangle
=\langle u,WA_s^{-1}Wv\rangle=[u,T_s^{-1}v]_W,
\]
so $T_s^{-1}$ is $K_W$-self-adjoint. It is compact on $L^2$ because
$A_s^{-1}$ is compact and $W$ is bounded. Hence $T_s$ is self-adjoint in
$K_W$ with compact inverse, so its spectrum is discrete with finite
multiplicities and accumulates only at $\infty$.

To locate the spectrum and prove it is real, put
\[
B:=A_s^{-1/2}WA_s^{-1/2}=B_0+\Psi C\Psi^*,\qquad
B_0:=A_s^{-1},\quad \Psi:=A_s^{-1/2}\Phi .
\tag{3.2}
\]
Then $B$ is bounded self-adjoint and compact (a compact operator composed
with bounded operators). For $\mu\ne0$,
\[
Bv=\mu v
\quad\Longleftrightarrow\quad
T_s u=\mu^{-1}u\quad\text{with }u=A_s^{-1/2}v\ne0.
\tag{3.3}
\]
Indeed, if $Bv=\mu v$, then $A_s^{-1/2}WA_s^{-1/2}v=\mu v$; multiplying by
$A_s^{1/2}$ gives $Wu=\mu A_su$ with $u=A_s^{-1/2}v$, hence
$T_su=W^{-1}A_su=\mu^{-1}u$. Conversely, if $T_su=\mu^{-1}u$ with $\mu\ne0$,
then $A_su=\mu^{-1}Wu$; setting $v=A_s^{1/2}u$ gives $Bv=\mu v$. The two
maps $u\mapsto A_s^{1/2}u$ and $v\mapsto A_s^{-1/2}v$ are inverse bijections
between the corresponding eigenspaces (both are defined in the respective
domains because $A_s$ is invertible with discrete spectrum). Moreover, $B$ is
compact, self-adjoint and injective (if $Bv=0$, then
$WA_s^{-1/2}v=0$, hence $v=0$), so its normalized eigenvectors $\{v_j\}$
form an orthonormal basis of $L^2(\mathbb T)$. The vectors
$u_j:=A_s^{-1/2}v_j$ are complete in $L^2(\mathbb T)$: if
$f\perp u_j$ for all $j$, then
$\langle A_s^{-1/2}f,v_j\rangle=0$ for all $j$, whence
$A_s^{-1/2}f=0$ and $f=0$ by injectivity of $A_s^{-1/2}$. Thus $T_s$ has a
complete system of eigenvectors.

Since $B$ is compact and self-adjoint, all its nonzero eigenvalues are real
with finite multiplicities and only accumulate at $0$; by (3.3) all
eigenvalues of $T_s$ are real. By Lemma 2, $n_-(B)=n_-(W)=q$ and
$n_+(B)=\infty$. Hence $B$ has exactly $q$ negative eigenvalues and
infinitely many positive eigenvalues, and $T_s$ has exactly $q$ negative
eigenvalues and infinitely many positive eigenvalues with
$\lambda_j=1/\mu_j\to+\infty$. Formula (1.8) follows from
$A_su=\lambda Wu$:
$[u,u]_W=\langle u,Wu\rangle=\lambda^{-1}\langle u,A_su\rangle$; the last
number is nonzero of sign $\operatorname{sign}\lambda$ because $A_s>0$. In
particular the negative eigenvalues, being exactly $q$ in number, have
negative-norm eigenvectors, and the corresponding spectral subspace of
dimension $q$ is negative definite (distinct eigenvalues are
$W$-orthogonal: for eigenvectors $u_j,u_k$ with $\lambda_j\ne\lambda_k$,
$\lambda_j[u_j,u_k]_W=\langle u_j,A_su_k\rangle
=\overline{\langle u_k,A_su_j\rangle}=\overline{\lambda_k[u_k,u_j]_W}
=\lambda_k[u_j,u_k]_W$). This proves Theorem A(2).

### 3.3 Secular determinant

Let $\lambda\in\mathbb C\setminus\sigma(A_s)$, so $A_s-\lambda$ is invertible
on $L^2(\mathbb T)$. Suppose $T_su=\lambda u$ with $u\in H^{2s}$, $u\ne0$.
Then $(A_s-\lambda)u=\lambda Wu=\lambda\Phi C\Phi^*u$. Put
$v:=\Phi^*u\in\mathbb C^k$. Since $\Phi$ is injective, $v\ne0$ (if $v=0$,
then $(A_s-\lambda)u=0$, hence $u=0$). Applying $\Phi^*(A_s-\lambda)^{-1}$ to
the equation gives
\[
v=\lambda M(\lambda)Cv,\qquad
M(\lambda)=\Phi^*(A_s-\lambda)^{-1}\Phi .
\]
Thus $(I-\lambda M(\lambda)C)v=0$, equivalently
$\det(C^{-1}-\lambda M(\lambda))=0$, equivalently
\[
\det\!\bigl(M(\lambda)-\lambda^{-1}C^{-1}\bigr)=0.
\tag{3.4}
\]
Conversely, if (3.4) holds there is $0\ne v\in\mathbb C^k$ with
$v=\lambda C M(\lambda)v$ (equivalently $(I-\lambda CM(\lambda))v=0$). Set
$u:=(A_s-\lambda)^{-1}\Phi v$. Then $u\ne0$ because $\Phi v\ne0$ (injectivity
of $\Phi$), and
\[
(A_s-\lambda)u=\Phi v=\lambda\Phi C M(\lambda)v
=\lambda\Phi C\Phi^*u=\lambda Wu,
\]
so $T_su=\lambda u$. This proves (1.9). The Fourier series in (1.9) follows
from the spectral decomposition
$(A_s-\lambda)^{-1}=\sum_{n\in\mathbb Z}(a_n-\lambda)^{-1}e_n\otimes e_n$
and $\langle\varphi_i,e_n\rangle=\sqrt{2\pi}\,\overline{\widehat\varphi_i(n)}$;
the sum converges absolutely by Cauchy--Schwarz because
$\sum_n|\widehat\varphi_j(n)|^2<\infty$ and
$\sum_n|a_n-\lambda|^{-2}<\infty$. Hermiticity/symmetry are immediate from
the self-adjointness of $(A_s-\lambda)^{-1}$ and reality of
$\varphi_j,\lambda$. This proves Theorem A(3).

### 3.4 Exact spectral shift

Let $\lambda>0$, $\lambda\notin\sigma(A_s)\cup\sigma(T_s)$. Put
$$
A:=I-\lambda A_s^{-1}.
\tag{3.5}
$$
Then $A$ is bounded and self-adjoint with eigenvalues $1-\lambda a_n^{-1}$.
Since $\lambda\notin\sigma(A_s)$, $A$ is invertible, and because $a_n\to\infty$
only finitely many eigenvalues are negative, so $n_-(A)<\infty$. Also
\[
I-\lambda B=A+\Psi(-\lambda C)\Psi^*,
\qquad B=A_s^{-1/2}WA_s^{-1/2},\quad \Psi=A_s^{-1/2}\Phi .
\tag{3.6}
\]
Lemma 1 applied to $A$ and the perturbation $\Psi(-\lambda C)\Psi^*$ yields
\[
n_-(I-\lambda B)-n_-(A)
 =n_+\!\bigl((-\lambda C)^{-1}+\Psi^*A^{-1}\Psi\bigr)
  -n_+\!\bigl((-\lambda C)^{-1}\bigr).
\tag{3.7}
\]
Now $I-\lambda A_s^{-1}=A_s^{-1}(A_s-\lambda)$, hence
$A^{-1}=(A_s-\lambda)^{-1}A_s$ and
\[
\Psi^*A^{-1}\Psi
 =\Phi^*A_s^{-1/2}(A_s-\lambda)^{-1}A_sA_s^{-1/2}\Phi
 =\Phi^*(A_s-\lambda)^{-1}\Phi=M(\lambda).
\]
Also $(-\lambda C)^{-1}=-\lambda^{-1}C^{-1}$, so
$n_+((-\lambda C)^{-1})=n_+(-\lambda^{-1}C^{-1})=n_-(C^{-1})$ (because
$\lambda>0$ and $C^{-1}$ is nonsingular). Thus
\[
n_-(I-\lambda B)-n_-(A)
 =n_+\!\bigl(M(\lambda)-\lambda^{-1}C^{-1}\bigr)-n_-(C^{-1}).
\tag{3.8}
\]
It remains to identify the two indices with counting functions. First,
$A$ has eigenvalues $1-\lambda a_n^{-1}$, so
\[
n_-(A)=\#\{n\in\mathbb Z:a_n<\lambda\}=N_0(\lambda).
\tag{3.9}
\]
Second, on the form domain $H^s(\mathbb T)$ the quadratic form of
$A_s-\lambda W$ is
\[
\langle u,(A_s-\lambda W)u\rangle
 =\bigl\langle A_s^{1/2}u,\,(I-\lambda B)A_s^{1/2}u\bigr\rangle,\qquad
u\in H^s(\mathbb T),
\]
and $A_s^{1/2}:H^s(\mathbb T)\to L^2(\mathbb T)$ is a bijection. Hence
$n_-(A_s-\lambda W)=n_-(I-\lambda B)$ (as forms). Since $I-\lambda B$ is
invertible for $\lambda\notin\sigma(T_s)$ and $\lambda>0$,
\[
n_-(A_s-\lambda W)=n_-(I-\lambda B)=n_+\!\bigl(B-\lambda^{-1}I\bigr),
\tag{3.10}
\]
where the last equality is $I-\lambda B=-\lambda(B-\lambda^{-1}I)$ and
multiplication by a negative scalar swaps positive and negative indices.
Finally, the spectrum of $T_s$ is $\{1/\mu_j\}$ over the nonzero eigenvalues
$\mu_j$ of $B$; the eigenvalues of $B$ consist of $q$ negative numbers and
infinitely many positive numbers. Therefore the number of eigenvalues of
$T_s$ strictly below $\lambda>0$ is
\[
N_T(\lambda)
 =q+\#\{\mu_j>0:\mu_j>\lambda^{-1}\}
 =q+n_+\!\bigl(B-\lambda^{-1}I\bigr)
 =q+n_-(I-\lambda B).
\tag{3.11}
\]
Combining (3.8), (3.9) and (3.11) gives (1.11). This proves Theorem A(4).

### 3.5 Exact Weyl identity and asymptotics

For $\lambda>m^2$ and $\lambda\notin\sigma(A_s)$ the condition
$a_n=|n|^{2s}+m^2<\lambda$ is $|n|<(\lambda-m^2)^{1/(2s)}$. Since
$\lambda\notin\sigma(A_s)$, $(\lambda-m^2)^{1/(2s)}\notin\mathbb Z$, and the
number of integers with $|n|<L$ equals $2\lfloor L\rfloor+1$ for every
$L>0$. Thus
\[
N_0(\lambda)=2\Bigl\lfloor(\lambda-m^2)^{1/(2s)}\Bigr\rfloor+1
\qquad(\lambda>m^2,\ \lambda\notin\sigma(A_s)).
\tag{3.12}
\]
Inserting (3.12) in (1.11) gives (1.12). For the asymptotic, recall from
(3.2) that $B=B_0+\Psi C\Psi^*$ with $B_0=A_s^{-1}$ and
$\operatorname{rank}(B-B_0)\le k$. By the rank-$k$ eigenvalue interlacing
(min-max) for compact self-adjoint operators, for every $\mu>0$ the number
of positive eigenvalues of $B$ exceeding $\mu$ differs from that of $B_0$ by
at most $k$; equivalently, by (3.11), $N_T(\lambda)-N_0(\lambda)$ is bounded
in absolute value by $q+k$, uniformly in $\lambda>0\setminus(\sigma(A_s)\cup\sigma(T_s))$.
(Equivalently, this also follows from (1.11) because
$M(\lambda)-\lambda^{-1}C^{-1}$ is a $k\times k$ matrix, whose inertia is
bounded by $k$; the boundedness of the difference itself is the content of
the finite-rank interlacing.) Since
$2\lfloor(\lambda-m^2)^{1/(2s)}\rfloor+1=2\lambda^{1/(2s)}+O(1)$,
(1.13) follows. If
$0<\lambda_1^+\le\lambda_2^+\le\cdots$ are the positive eigenvalues counted
with multiplicity, then
$N_T(\lambda_j^+)=q+j$ (up to the harmless choice of strict inequality at
the eigenvalue), so
$2(\lambda_j^+)^{1/(2s)}-C\le j\le 2(\lambda_j^+)^{1/(2s)}+C$ for a
constant $C$, which gives $\lambda_j^+=(j/2)^{2s}(1+o(1))$. This proves
Theorem A(5). $\square$

---

## 4. Explicit finite-rank examples (Theorem B)

### 4.1 One mode

Let $\varphi(x)=\cos x$; then $\|\varphi\|^2=\int_0^{2\pi}\cos^2x\,dx=\pi$,
so $G=\pi$ and $W=I+c|\varphi\rangle\langle\varphi|$ has the eigenvalue
$1+\pi c$ on $\mathbb C\varphi$ and $1$ on $\varphi^\perp$. Lemma 3 gives
invertibility iff $1+\pi c\ne0$, and (1.5) gives
$q=n_+(c^{-1}+\pi)-n_+(c^{-1})$. If $c>0$: $q=0$. If $-\pi^{-1}<c<0$:
$c^{-1}<-\pi$, so $c^{-1}+\pi<0$ and $n_+(c^{-1})=n_+(c^{-1}+\pi)=0$:
$q=0$. If $c<-\pi^{-1}$: $c^{-1}>-\pi$, so $c^{-1}+\pi>0$ and
$n_+(c^{-1}+\pi)=1$, while $n_+(c^{-1})=0$: $q=1$. This proves (1.15).

Since $\cos x$ and $\sin x$ span the eigenspace of $A_s$ for the eigenvalue
$a_1=1+m^2$, and $W$ acts as multiplication by $1+\pi c$ on $\cos x$ and as
the identity on $\sin x$, the operator $T_s=W^{-1}A_s$ acts on this
eigenspace by
$$
T_s\cos x=\frac{a_1}{1+\pi c}\cos x,\qquad T_s\sin x=a_1\sin x .
$$
For $n\ne\pm1$, $\varphi$ is orthogonal to $e_n$, so
$We_n=e_n$ and $T_se_n=A_se_n=a_ne_n$. This gives (1.16). If
$c<-\pi^{-1}$, then $1+\pi c<0$ and $a_1/(1+\pi c)<0$; as
$c\uparrow-\pi^{-1}$ the denominator tends to $0^-$ and the eigenvalue tends
to $-\infty$, while as $c\downarrow-\pi^{-1}$ it tends to $+\infty$. This
proves Theorem B(a).

### 4.2 Two overlapping modes

Let $\varphi_1=\cos x$ and $\varphi_2=\cos x+\cos 2x$. Directly,
\[
\int_0^{2\pi}\cos^2x\,dx=\pi,\quad
\int_0^{2\pi}\cos x\cos2x\,dx=0,\quad
\int_0^{2\pi}\cos^2 2x\,dx=\pi,
\]
hence
$$
G=\begin{pmatrix}\pi&\pi\\ \pi&2\pi\end{pmatrix}=\pi\begin{pmatrix}1&1\\1&2\end{pmatrix}.
\tag{4.1}
$$
The matrix $M_0:=\begin{pmatrix}1&1\\1&2\end{pmatrix}$ has characteristic
polynomial $\mu^2-3\mu+1$, hence
$\mu_\pm=\frac{3\pm\sqrt5}{2}$, with $\mu_++\mu_-=3$ and
$\mu_+\mu_-=1$.

Put $E:=\operatorname{span}\{\cos x,\cos2x\}$ and use the orthonormal basis
$u_1=\cos x/\sqrt\pi$, $u_2=\cos2x/\sqrt\pi$ of $E$. Since
$\varphi_1=\sqrt\pi\,u_1$ and $\varphi_2=\sqrt\pi(u_1+u_2)$,
\[
|\varphi_1\rangle\langle\varphi_1|+|\varphi_2\rangle\langle\varphi_2|
 =\pi\begin{pmatrix}2&1\\1&1\end{pmatrix}=:\pi M .
\tag{4.2}
$$
The matrix $M$ has eigenvalues $\mu_\pm$ (the same characteristic polynomial
as $M_0$), so on $E$
$$
W_E=I_2+c\pi M,\qquad
\det W_E=\prod_{\sigma=\pm}(1+c\pi\mu_\sigma)=1+3\pi c+\pi^2c^2.
\tag{4.3}
$$
Since $E^\perp=\ker\Phi^*$ (the $\varphi_j$ are even and $G$ is
nonsingular), $W=I$ on $E^\perp$. Thus $W$ is invertible iff
$1+c\pi\mu_\pm\ne0$ for both signs, i.e. iff $c\ne c_1^*,c_2^*$ with
$c_1^*=-\mu_-/\pi$, $c_2^*=-\mu_+/\pi$. These are the values in (1.18).
By (1.5) or directly by counting negative eigenvalues of $W_E$ (the
complement contributes positive eigenvalues $1$):
\[
q=\#\{\sigma\in\{+,-\}:1+c\pi\mu_\sigma<0\},
\]
which gives (1.19) because $\mu_+>\mu_- >0$ and
$c_1^*\approx-0.1216>c_2^*\approx-0.8333$.

On $E$ in the orthonormal basis $\{u_1,u_2\}$, the operator $A_s$ is
$\operatorname{diag}(a_1,a_2)$. Therefore the generalized eigenvalues of
$T_s$ on $E$ are the roots of
\[
\det(A_E-\lambda W_E)
=\det\begin{pmatrix}
 a_1-\lambda(1+2\pi c)&-\lambda\pi c\\
 -\lambda\pi c&a_2-\lambda(1+\pi c)
\end{pmatrix}=0 .
\]
Expanding gives exactly (1.21):
\begin{align*}
0&=\bigl(a_1-\lambda(1+2\pi c)\bigr)\bigl(a_2-\lambda(1+\pi c)\bigr)
  -\lambda^2\pi^2c^2\nonumber\\
 &=a_1a_2-\lambda\bigl[a_1(1+\pi c)+a_2(1+2\pi c)\bigr]
   +\lambda^2\bigl((1+2\pi c)(1+\pi c)-\pi^2c^2\bigr),
\end{align*}
where $(1+2\pi c)(1+\pi c)-\pi^2c^2=1+3\pi c+\pi^2c^2$. The roots are real
because they are the inverses of the eigenvalues of the symmetric matrix
$A_E^{-1/2}W_EA_E^{-1/2}$ (equivalently, the discriminant (1.23) is
nonnegative). Their signs are determined by the inertia of the
symmetric definite pencil $A_E-\lambda W_E$:
- if $c>c_1^*$, then $W_E>0$ (both $1+c\pi\mu_\pm>0$), so
  $\lambda^{-1}\langle u,W_Eu\rangle=\langle u,A_Eu\rangle>0$ for all
  nonzero generalized eigenvectors, hence both roots are positive;
- if $c_2^*<c<c_1^*$, then $\det W_E<0$, so the product of the roots equals
  $a_1a_2/\det W_E<0$; hence one root is positive and one negative;
- if $c<c_2^*$, then $W_E<0$ (both $1+c\pi\mu_\pm<0$), so
  $\lambda^{-1}\langle u,W_Eu\rangle>0$ forces $\lambda<0$; both roots are
  negative.

On $E^\perp$ we have $W=I$, so $T_s=A_s$ there, with eigenvalues $a_1$
(mode $\sin x$, since $\langle\varphi_j,\sin x\rangle=0$), $a_2$ (mode
$\sin2x$), and $a_n$ for all $|n|\ge3$. This proves (1.20). At
$c=c_1^*$ the coefficient $1+3\pi c+\pi^2c^2$ vanishes and (1.21) reduces
to the linear equation
$a_1a_2-\lambda[a_1(1+\pi c)+a_2(1+2\pi c)]=0$; its root
$\lambda=a_1a_2/[a_1(1+\pi c)+a_2(1+2\pi c)]$ is positive at $c=c_1^*$
(since $1+\pi c_1^*=1-\mu_->0$ and $1+2\pi c_1^*=1-2\mu_->0$), while the
other root escapes to infinity. At $c=c_2^*$, both coefficients
$1+\pi c_2^*=1-\mu_+<0$ and $1+2\pi c_2^*=1-2\mu_+<0$ are negative, so the
unique finite root is negative. This proves Theorem B(b). $\square$

---

## 5. Sign-changing multiplication weight and finite-mode truncations (Theorem C)

### 5.1 Infinite continuum index

Let $b\in(-1,1)$ and $w_b(x)=\cos x+b$. The open sets
$U_\pm=\{x\in(0,2\pi):\pm w_b(x)>0\}$ are nonempty. Given any $N\ge1$, choose
$N$ pairwise disjoint nonempty open intervals $I_1,\dots,I_N\subset U_+$ and
nonzero functions $g_j\in C_c^\infty(I_j)$. Then
\[
\int_0^{2\pi}w_b(x)\Bigl|\sum_{j=1}^N c_jg_j(x)\Bigr|^2dx
 =\sum_{j=1}^N|c_j|^2\int_0^{2\pi}w_b(x)|g_j(x)|^2\,dx>0
\]
for every nonzero $(c_1,\dots,c_N)\in\mathbb C^N$; hence the positive index
of $q_b$ is at least $N$. As $N$ is arbitrary, $q_b$ has infinite positive
index. The same construction with $I_j\subset U_-$ gives infinite negative
index. A Pontryagin space has finite negative index by definition, so the
indefinite weight problem has no Pontryagin-space realization with finite
index. This proves Theorem C(1).

### 5.2 Eigenvalues of the truncated weight and exact index count

In the orthonormal basis $\{e_n\}_{|n|\le N}$ of $V_N$ (ordered
$n=-N,-N+1,\dots,N$), multiplication by $\cos x$ is
$$
P_NM_{\cos x}P_N=\frac12\mathscr A_{2N+1},
\tag{5.1}
$$
where $\mathscr A_m$ is the adjacency matrix of the path on $m$ vertices
(entries $1$ on the first off-diagonals and $0$ elsewhere). Indeed,
$\cos x\,e_n=\frac12(e^{i(n+1)x}+e^{i(n-1)x})/\sqrt{2\pi}$, and terms with
$|n\pm1|>N$ are annihilated by $P_N$. Since
$W_{b,N}=bI_{2N+1}+\frac12\mathscr A_{2N+1}$, it suffices to know the
spectrum of $\mathscr A_m$.

**Path spectrum.** For $m\ge1$ and $k=1,\dots,m$, set
$\theta_k:=k\pi/(m+1)$ and $v^{(k)}_j:=\sin(j\theta_k)$,
$j=1,\dots,m$, with $v^{(k)}_0=v^{(k)}_{m+1}=0$. The sine addition formula
gives
\[
(\mathscr A_m v^{(k)})_j=v^{(k)}_{j-1}+v^{(k)}_{j+1}
=2\cos\theta_k\,v^{(k)}_j,\qquad 1\le j\le m,
\]
and $\sin((m+1)\theta_k)=\sin(k\pi)=0$, so the boundary conditions hold.
The $m$ vectors $v^{(k)}$ are eigenvectors for the $m$ distinct eigenvalues
$2\cos(k\pi/(m+1))$, $k=1,\dots,m$, hence form a basis. With $m=2N+1$,
\[
\lambda_k(W_{b,N})=b+\cos\frac{k\pi}{2N+2},\qquad k=1,\dots,2N+1.
\tag{5.2}
\]
This proves (1.25).

**Counting formula.** Since $\theta\mapsto\cos\theta$ strictly decreases on
$(0,\pi)$, with $\alpha:=\arccos b/\pi\in(0,1)$ (as $b\in(-1,1)$), the
condition
\[
b+\cos\frac{k\pi}{2N+2}<0
\quad\Longleftrightarrow\quad
\frac{k\pi}{2N+2}>\arccos(-b)=\pi-\arccos b=\pi(1-\alpha)
\quad\Longleftrightarrow\quad
k>2(N+1)(1-\alpha).
\]
Among $k=1,\dots,2N+1$, the number of such integers is
$2N+1-\lfloor 2(N+1)(1-\alpha)\rfloor$. Since
$2(N+1)(1-\alpha)=2N+2-2(N+1)\alpha$ and
$\lfloor M-x\rfloor=M-\lceil x\rceil$ for integer $M$,
\[
\#\Bigl\{1\le k\le2N+1:\lambda_k(W_{b,N})<0\Bigr\}
=2N+1-\bigl(2N+2-\lceil2(N+1)\alpha\rceil\bigr)
=\lceil2(N+1)\alpha\rceil-1.
\]
This proves the formula (1.27) for $n_-(W_{b,N})$.

**Why this equals the negative index of the truncated pencil.** Let
$A:=A_{s,N}>0$ on $V_N$ and $W:=W_{b,N}=W^*$ on $V_N$ (possibly singular).
Put $B:=A^{-1/2}WA^{-1/2}$, a Hermitian matrix. For $\lambda\in\mathbb C$
and $u\in V_N$,
\[
Au=\lambda Wu\quad\Longleftrightarrow\quad
Bv=\lambda^{-1}v,\quad v:=A^{1/2}u,
\]
and the correspondence is a bijection for $\lambda\ne0$ (if $\lambda=0$,
$Au=0$ gives $u=0$). Hence finite eigenvalues of the pencil correspond
bijectively (with algebraic multiplicities) to the nonzero eigenvalues
$\mu$ of $B$ via $\lambda=1/\mu$. Since $A^{-1/2}$ is invertible,
Sylvester's law of inertia gives
$n_-(B)=n_-(A^{-1/2}WA^{-1/2})=n_-(W)$ (zero eigenvalues do not affect
$n_-$). Therefore the number of negative finite eigenvalues of the truncated
pencil equals $n_-(W_{b,N})=q_N(b)$, proving the index assertion of (1.27)
also when $W_{b,N}$ is singular (the kernel then produces eigenvalues at
infinity).

Finally, (1.27) gives
\[
\frac{q_N(b)}{2N+1}
=\frac{2(N+1)\alpha+O(1)}{2N+1}\longrightarrow\alpha
=\frac{\arccos b}{\pi}.
\]
The set $\{x:\cos x+b<0\}$ consists (modulo $2\pi$) of an interval of length
$2\arccos b$, so its normalized Lebesgue measure is
$\arccos b/\pi$. This proves (1.28) and Theorem C(2). $\square$

---

## 6. Scope, limitations, relation to archived work

**What is proved here.** Theorem A is an exact Krein-space spectral theorem
for the fractional Laplacian on the circle perturbed by an arbitrary
finite-rank indefinite weight: Pontryagin index, reality and compactness of
the spectrum, secular determinant, exact spectral-shift formula, and an exact
Weyl counting formula with the $O(1)$ correction explicit. Theorem B provides
two completely explicit sharp-threshold examples, one of which has an
algebraic (golden-ratio) double threshold and a closed quadratic spectrum.
Theorem C treats a genuine sign-changing *multiplication* weight
$w_b(x)=\cos x+b$: infinite continuum index, exact path-graph eigenvalues of
the Fourier–Galerkin weight compression, exact finite-mode negative index
formula, and its precise asymptotic density.

**What is not claimed.**

1. No general Weyl law for arbitrary smooth sign-changing multiplication
   weights is proved here; Theorem C gives the exact truncation index for the
   single trigonometric weight $w_b(x)=\cos x+b$ (where the compression is a
   path adjacency matrix) and the infinite-index no-go. For a general weight
   $w$ one would need a Szegő/Birman–Solomyak eigenvalue-distribution argument
   for $P_NM_wP_N$; that is outside this report.
2. No claim of optimal remainder terms, no sharp remainder for (1.13) beyond
   the exact identity (1.12), and no claim that the finite-rank examples
   represent physical ghosts or fields.
3. No literature-priority claim. The finite-rank Schur complement/Sylvester
   inertia lemma and the path adjacency spectrum are classical; the
   combination, the explicit fractional-Laplacian spectral-shift identities,
   the thresholds and the truncation index formula are the new content here.
4. No claim about general self-adjoint operators with nonreal boundary
   conditions, about PDE on noncompact domains, or about nonlinear fractional
   equations.

**Relation to archived work.** In `results/fractional_operator_spectral_theory_findings.tex`
(Part VI) the project studied Fourier multipliers on $\mathbb Z$, the
fractional discrete Laplacian, its positivity threshold $s\le1$, its
Krein–Hamburger Jacobi reconstruction and finite-Jacobi bandwidth; the open
points section explicitly leaves finite-interval/half-line compressed
fractional Laplacians and their spectral asymptotics untreated. The present
report treats instead the fractional Laplacian on the circle with indefinite
finite-rank weights and exact Fourier–Galerkin truncations for a sign-changing
multiplication weight, and proves exact spectral-shift/Weyl formulas. The
archived Källén–Lehmann positivity/ghost results in
`results/fractional_qft_string_findings.tex` (and the archived volumes
`fractional_qft_string_findings_iv` etc.) concern the covariance
$(p^2+m^2)^{-\gamma}$ and its reflection positivity threshold; they are not
used here and are not duplicated. The archived fractional QM/PDE volumes
concern equations with a positive spatial fractional Laplacian; here the
indefiniteness is introduced by the weight operator $W$, not by changing the
sign of the fractional Laplacian. Board directions `d1`–`d7` of the present
swarm concern respectively Källén–Lehmann moments, reflection-positivity
lattice covariances, generalized Nevanlinna $z^\alpha$, PT-symmetric finite
lattices, fractional Ostrogradsky oscillators, fractional Sturm–Liouville
boundary triples, and Grünwald–Letnikov Toeplitz Hermitian parts; the object
and method here (finite-rank indefinite weights for the spectral circle
fractional Laplacian, inertia-shift formula, path-adjacency truncation
counts) are distinct from all of them.

---

## 7. Verification

`verify.py` runs deterministic checks with `sympy`, `numpy` and `scipy`:

1. exact rational tests of Lemma 1 (finite-rank inertia shift) on seeded
   random symmetric rational matrices;
2. symbolic verification of the Gram matrix, the matrix $M$, the determinant
   identity, the quadratic (1.21), the thresholds $c_1^*,c_2^*$ and the
   factorization of $\det W_E$ over $\mathbb Q(\sqrt5,\pi)$;
3. symbolic/numerical verification of the one-mode formulas (1.15)–(1.16)
   and of a truncated matrix diagonalization for the two-mode example
   (comparison with the roots of (1.21), untouched eigenvalues $a_n$ and
   reality of the spectrum);
4. numerical verification of the spectral shift formula (1.11) for several
   values of $c$ and $\lambda$ in all three index regimes;
5. exact verification of the path-adjacency spectrum via Chebyshev
   polynomials and numerical verification of $q_N(b)$ for $b=1/2$ against
   (1.27), including direct generalized eigenvalue diagonalizations of the
   truncated pencil at several $N$;
6. numerical check of the density limit (1.28) for several $b\in(-1,1)$.

The full output is saved in `verify_output.txt`; its last line is
`ALL CHECKS PASSED`.
