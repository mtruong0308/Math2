# Krein–Langer negative index and finite Pick thresholds for a fractional Källén–Lehmann function with atomic ghosts

**Member:** `m5` — **swarm:** `smy5apaiy` — **direction:** `d4`.

**Status.** Complete, self-contained proof of Lemma 1, Theorem 1 and Corollaries 1–2 below, together with deterministic symbolic/high-precision verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Archived inputs are quoted and separated from the new material in `sources.md`. No literature-priority claim is made.

---

## 1. Setting and definitions

Let $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$. For a holomorphic function $f:\mathbb C_+\to\mathbb C$ define its Hermitian Nevanlinna (Pick) kernel
$$
K_f(z,w):=\frac{f(z)-\overline{f(w)}}{z-\bar w},
\qquad z,w\in\mathbb C_+,
\tag{1.1}
$$
and, for an $n$-tuple $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ of pairwise distinct points, the $n\times n$ Hermitian Pick matrix
$$
K_f(Z):=\bigl(K_f(z_a,z_b)\bigr)_{a,b=1}^n .
\tag{1.2}
$$
For a Hermitian matrix $A$, let $(n_+(A),n_-(A),n_0(A))$ be its inertia (numbers of positive, negative and zero eigenvalues counted with multiplicity). Following the archived definition (`results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md`, eqs. (1.1)–(1.4)), set
$$
\kappa_+(f):=\sup_{n,\;Z} n_+\bigl(K_f(Z)\bigr),
\qquad
\kappa_-(f):=\sup_{n,\;Z} n_-\bigl(K_f(Z)\bigr),
\tag{1.3}
$$
the suprema running over all $n\ge1$ and all pairwise distinct $Z\in\mathbb C_+^n$. We call $\kappa_-(f)$ the Krein–Langer negative-squares index (tested on $\mathbb C_+$; no meromorphic continuation across the real axis is required below). For an arbitrary Hermitian kernel $K$ on $\mathbb C_+$ we use the same notation $\kappa_\pm(K):=\sup_{n,Z}n_\pm(K(Z))$.

Fix a mass-squared threshold $M\ge0$ and an exponent
$$
0<\alpha<1.
\tag{1.4}
$$
Define, with the principal branch $\operatorname{Arg}\in(-\pi,\pi)$,
$$
h_\alpha(z):=(M-z)^{-\alpha},
\qquad z\in\mathbb C_+,
\tag{1.5}
$$
and let $K_\alpha:=K_{h_\alpha}$. Notice that for $z\in\mathbb C_+$ one has $\operatorname{Im}(M-z)<0$, so $M-z\notin(-\infty,0]$ and $h_\alpha$ is holomorphic on $\mathbb C_+$ with $\operatorname{Im}h_\alpha(z)>0$.

The function $h_\alpha$ is the Cauchy–Stieltjes transform of the positive fractional Källén–Lehmann density
$$
\rho_\alpha(u):=\frac{\sin(\pi\alpha)}{\pi}\,u^{-\alpha}>0,
\qquad u>0.
\tag{1.6}
$$
This is exactly the archived Källén–Lehmann weight $\rho_\alpha(m^2)=\frac{\sin(\pi\alpha)}{\pi}(m^2)^{-\alpha}$ of `results/fractional_qft_string_findings.tex`, Theorem `p2:thm:KL`, shifted to the variable $u=s-M$ above the threshold $s=M$ (the massless archived case is $M=0$). We use (1.6) only as the identification of the positive background; it is not re-proved as a new physical statement.

We add finitely many real point masses (atomic ghosts) at distinct locations $t_1,\dots,t_q\in\mathbb R$:
$$
F(z):=h_\alpha(z)-\sum_{j=1}^q \frac{c_j}{t_j-z},
\qquad c_j>0 .
\tag{1.7}
$$
Equivalently, $F$ is the Cauchy transform of the signed spectral distribution $\rho_\alpha(s-M)\,ds-\sum_j c_j\delta_{t_j}$ on $\mathbb R$. Its Nevanlinna kernel is
$$
K_F(z,w)=K_\alpha(z,w)-\sum_{j=1}^q\frac{c_j}{(t_j-z)(t_j-\bar w)} .
\tag{1.8}
$$

For the statement we also need the kernel
$$
K_{\mathrm{at}}(z,w)=\sum_{j=1}^N \frac{w_j}{(t_j-z)(t_j-\bar w)}
\tag{1.9}
$$
of a finite atomic real signed measure $\nu=\sum_{j=1}^N w_j\delta_{t_j}$.

---

## 2. Statement of results

### Lemma 1 (finite atomic signed measure)

Let $N\ge1$, let $t_1,\dots,t_N\in\mathbb R$ be pairwise distinct and let $w_1,\dots,w_N\in\mathbb R\setminus\{0\}$. Put
$$
p:=\#\{j:w_j>0\},\qquad q:=\#\{j:w_j<0\}.
$$
Set $H(z):=\sum_{j=1}^N w_j/(t_j-z)$ and let $K_{\mathrm{at}}$ be its kernel (1.9). Then
$$
\kappa_+(K_{\mathrm{at}})=p,\qquad \kappa_-(K_{\mathrm{at}})=q.
\tag{2.1}
$$
If some $w_j=0$, remove that atom; the formula applies to the remaining $N$ atoms. In particular the index is independent of the locations $t_j$ and of the magnitudes of the weights, and depends only on the signs and multiplicities of the atoms.

### Theorem 1 (fractional Källén–Lehmann background minus point ghosts)

Let $M\ge0$, $0<\alpha<1$, $q\ge1$, let $t_1,\dots,t_q\in\mathbb R$ be pairwise distinct, let $c_1,\dots,c_q>0$, and let $F$ be given by (1.7)–(1.8). Put $C:=\operatorname{diag}(c_1,\dots,c_q)$. For a pairwise distinct $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ define
$$
V(Z):=\Bigl(\frac{1}{t_j-z_a}\Bigr)_{\substack{1\le a\le n\\1\le j\le q}}\in\mathbb C^{n\times q},
\tag{2.2}
$$
$$
G(Z):=V(Z)^*K_\alpha(Z)^{-1}V(Z)\in\mathbb C^{q\times q},
\qquad
\mathsf M(Z):=C^{1/2}G(Z)C^{1/2}.
\tag{2.3}
$$
(These matrices are well defined because $K_\alpha(Z)\succ0$; see Proposition 1 below.) Let $\mu_1(Z),\dots,\mu_q(Z)$ be the eigenvalues of the Hermitian positive semidefinite matrix $\mathsf M(Z)$, counted with multiplicity.

**(A) Exact finite-section inertia.** For every $n\ge1$ and every $Z\in\mathbb C_+^n$ of pairwise distinct points,
$$
K_F(Z)=K_\alpha(Z)-V(Z)\,C\,V(Z)^*,
\tag{2.4}
$$
and
$$
n_-\bigl(K_F(Z)\bigr)=\#\{j:\mu_j(Z)>1\},\qquad
n_0\bigl(K_F(Z)\bigr)=\#\{j:\mu_j(Z)=1\},
\tag{2.5}
$$
$$
n_+\bigl(K_F(Z)\bigr)=n-\#\{j:\mu_j(Z)>1\}-\#\{j:\mu_j(Z)=1\}.
\tag{2.6}
$$
In particular:
$$
K_F(Z)\succ0 \iff \mu_j(Z)<1\ \text{for all }j,
\qquad
K_F(Z)\succeq0 \iff \mu_j(Z)\le1\ \text{for all }j,
\tag{2.7}
$$
and $n_-(K_F(Z))\le\min(n,q)$, $n_0(K_F(Z))\le q$.

**(B) Monotonicity under adding interpolation points.** If $Z'\supset Z$ is obtained by appending pairwise distinct points of $\mathbb C_+$, then
$$
G(Z')\succeq G(Z),\qquad \mathsf M(Z')\succeq \mathsf M(Z),
\tag{2.8}
$$
and consequently, with eigenvalues ordered increasingly, $\mu_j(Z')\ge\mu_j(Z)$ for every $j$, and the finite-section negative index $n_-(K_F(Z))$ is nondecreasing under adding points.

**(C) Sharp single-ghost threshold and its fractional three-regime asymptotics.** Let $q=1$, $t=t_1$, $c=c_1>0$, $v(Z):=(1/(t-z_a))_{a=1}^n$. Define
$$
c_*(Z):=\frac{1}{v(Z)^*K_\alpha(Z)^{-1}v(Z)}>0 .
\tag{2.9}
$$
Then $K_{h_\alpha-c\delta_t}(Z)$ is positive definite if $c<c_*(Z)$, has inertia $(n-1,0,1)$ if $c=c_*(Z)$, and has inertia $(n-1,1,0)$ if $c>c_*(Z)$. For a single point $Z=\{z\}$,
$$
c_*(\{z\})=|t-z|^2\,K_\alpha(z,z)
=|t-z|^2\,\frac{\operatorname{Im}h_\alpha(z)}{\operatorname{Im}z}.
\tag{2.10}
$$
For $z=t+i\varepsilon$, $\varepsilon>0$, the following exact formulas hold. Put $u:=t-M$.
- If $u>0$:
$$
c_*(\{t+i\varepsilon\})
=\varepsilon\,(u^2+\varepsilon^2)^{-\alpha/2}
\sin\!\bigl(\alpha\pi-\alpha\arctan(\varepsilon/u)\bigr).
\tag{2.11a}
$$
- If $u=0$:
$$
c_*(\{M+i\varepsilon\})
=\varepsilon^{1-\alpha}\sin\!\bigl(\tfrac{\pi\alpha}{2}\bigr).
\tag{2.11b}
$$
- If $u<0$, put $v:=-u=M-t>0$:
$$
c_*(\{t+i\varepsilon\})
=\varepsilon\,(v^2+\varepsilon^2)^{-\alpha/2}
\sin\!\bigl(\alpha\arctan(\varepsilon/v)\bigr).
\tag{2.11c}
$$
Consequently, as $\varepsilon\downarrow0$,
$$
\lim_{\varepsilon\downarrow0}\frac{c_*(\{t+i\varepsilon\})}{\varepsilon}
=\sin(\pi\alpha)\,(t-M)^{-\alpha}
=\pi\rho_\alpha(t-M)\qquad(t>M),
\tag{2.12a}
$$
$$
c_*(\{M+i\varepsilon\})
=\sin\!\bigl(\tfrac{\pi\alpha}{2}\bigr)\,\varepsilon^{1-\alpha}
\qquad(t=M),
\tag{2.12b}
$$
$$
\lim_{\varepsilon\downarrow0}\frac{c_*(\{t+i\varepsilon\})}{\varepsilon^2}
=\alpha\,(M-t)^{-\alpha-1}
\qquad(t<M).
\tag{2.12c}
$$
In particular, in all three regimes $c_*(\{t+i\varepsilon\})\to0$ as $\varepsilon\downarrow0$, with the respective rates $\varepsilon,\varepsilon^{1-\alpha},\varepsilon^2$.

**(D) Global Krein–Langer index.** For every $q\ge1$ and every $c_1,\dots,c_q>0$,
$$
\kappa_-(F)=q,\qquad \kappa_+(F)=\infty.
\tag{2.13}
$$
Thus any positive atomic ghost coupling produces exactly $q$ negative squares globally, even though every fixed finite Pick matrix $K_F(Z)$ is positive definite for all sufficiently small positive $c_1,\dots,c_q$ (by (2.7), as $\mathsf M(Z)\to0$ when $C\to0$). In particular the global negative index is not detected by any fixed finite Pick matrix, and it jumps from $0$ at $c_1=\cdots=c_q=0$ to $q$ as soon as all $c_j>0$.

### Corollary 1 (positive atom at the ghost site: sharp positive threshold)

Fix $q=1$, $t_0\in\mathbb R$, $a\ge0$, $c>0$, and let
$$
F_{a,c}(z):=h_\alpha(z)+\frac{a-c}{t_0-z}
=h_\alpha(z)-\frac{c-a}{t_0-z}.
\tag{2.14}
$$
Let $c_*^\alpha(Z)$ denote the pure-background threshold (2.9) at $t=t_0$. Then for every finite pairwise distinct $Z\in\mathbb C_+^n$:
$$
K_{F_{a,c}}(Z)\succ0 \iff c<a+c_*^\alpha(Z),
\tag{2.15a}
$$
$$
K_{F_{a,c}}(Z)\text{ has inertia }(n-1,0,1) \iff c=a+c_*^\alpha(Z),
\tag{2.15b}
$$
$$
K_{F_{a,c}}(Z)\text{ has inertia }(n-1,1,0) \iff c>a+c_*^\alpha(Z).
\tag{2.15c}
$$
Globally,
$$
\kappa_-(K_{F_{a,c}})=
\begin{cases}
0,&0<c\le a,\\
1,&c>a,
\end{cases}
\qquad
\kappa_+(K_{F_{a,c}})=\infty .
\tag{2.16}
$$
Thus a positive point mass of size $a$ at $t_0$ raises the exact global ghost threshold from $0$ (the pure continuous fractional background) to $a$; every finite Pick matrix instead sees the strictly larger threshold $a+c_*^\alpha(Z)>a$, which tends down to $a$ along any family of sets $Z$ containing a point $t_0+i\varepsilon$ with $\varepsilon\downarrow0$.

### Corollary 2 (several sites with positive masses)

Let $t_1,\dots,t_q$ be pairwise distinct real numbers, $a_j\ge0$, $c_j>0$, and
$$
F(z)=h_\alpha(z)+\sum_{j=1}^q\frac{a_j-c_j}{t_j-z}.
\tag{2.17}
$$
Then
$$
\kappa_-(K_F)=\#\{j:c_j>a_j\},\qquad \kappa_+(K_F)=\infty .
\tag{2.18}
$$

---

## 3. Proofs

### 3.1 Proposition 1 (Stieltjes representation and positive definiteness)

**Proposition 1.** For $M\ge0$, $0<\alpha<1$ and $z,w\in\mathbb C_+$,
$$
h_\alpha(z)=\int_M^\infty \frac{\rho_\alpha(s-M)}{s-z}\,ds,
\tag{3.1}
$$
$$
K_\alpha(z,w)=\int_M^\infty
\frac{\rho_\alpha(s-M)}{(s-z)(s-\bar w)}\,ds .
\tag{3.2}
$$
Consequently $K_\alpha(Z)\succ0$ for every $n\ge1$ and every pairwise distinct $Z\in\mathbb C_+^n$.

*Proof.* For $0<\beta<1$ and $x\notin(-\infty,0]$, the Beta integral gives
$$
\int_0^\infty \frac{v^{\beta-1}}{v+x}\,dv
=\frac{\pi}{\sin(\pi\beta)}\,x^{\beta-1}.
\tag{3.3}
$$
Indeed, for $x>0$ the substitution $v=xu$ gives $x^{\beta-1}\int_0^\infty u^{\beta-1}/(1+u)\,du=x^{\beta-1}\pi/\sin(\pi\beta)$ (the last integral is the standard Beta integral, obtained by a keyhole contour around $[0,\infty)$), and both sides are holomorphic on $\mathbb C\setminus(-\infty,0]$. Take $\beta=1-\alpha$ and $x=M-z$. Since $\operatorname{Im}(M-z)=-\operatorname{Im}z<0$, $x\notin(-\infty,0]$, and
$$
(M-z)^{-\alpha}
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty\frac{v^{-\alpha}}{v+M-z}\,dv .
\tag{3.4}
$$
Putting $s=M+v$ gives (3.1). Subtracting the identity for $\bar w$ and dividing by $z-\bar w$ gives
$$
K_\alpha(z,w)
=\int_M^\infty \rho_\alpha(s-M)\,
\frac{\frac1{s-z}-\frac1{s-\bar w}}{z-\bar w}\,ds
=\int_M^\infty\frac{\rho_\alpha(s-M)}{(s-z)(s-\bar w)}\,ds,
\tag{3.5}
$$
since $\frac1{s-z}-\frac1{s-\bar w}=\frac{z-\bar w}{(s-z)(s-\bar w)}$. The integral converges absolutely: near $s=M$ the integrand is $O((s-M)^{-\alpha})$ and $\alpha<1$; at infinity it is $O(s^{-2-\alpha})$.

For $c=(c_1,\dots,c_n)\in\mathbb C^n$ and $Z=(z_1,\dots,z_n)$,
$$
c^*K_\alpha(Z)c
=\int_M^\infty \rho_\alpha(s-M)\,
\Bigl|\sum_{a=1}^n\frac{c_a}{s-z_a}\Bigr|^2\,ds .
\tag{3.6}
$$
The rational function $s\mapsto\sum_a c_a/(s-z_a)$ is not identically zero on $(M,\infty)$ when $c\ne0$ (it has poles at the $z_a\in\mathbb C_+\setminus\mathbb R$), and $\rho_\alpha(s-M)>0$ on $(M,\infty)$; hence the integral in (3.6) is strictly positive. Thus $K_\alpha(Z)\succ0$. $\square$

### 3.2 Proof of Lemma 1

Let $W:=\operatorname{diag}(w_1,\dots,w_N)$ and for $Z=(z_1,\dots,z_n)\in\mathbb C_+^n$ define $V\in\mathbb C^{n\times N}$ by $V_{aj}:=1/(t_j-z_a)$. Then
$$
K_{\mathrm{at}}(Z)=VWV^*,
\tag{3.7}
$$
since $(VWV^*)_{ab}=\sum_j w_j/((t_j-z_a)(t_j-\bar z_b))=K_{\mathrm{at}}(z_a,z_b)$.

First we compute the rank of $V$. If $n\le N$ and $\sum_{a=1}^n\lambda_a V_{aj}=0$ for every $j$, then for $H(t):=\sum_{a=1}^n\lambda_a/(t-z_a)$ one has $H(t_j)=0$ for $j=1,\dots,N$. Multiplying by $\prod_a(t-z_a)$ gives a polynomial of degree at most $n-1$ with $N\ge n$ distinct zeros; hence it vanishes identically and $\lambda_1=\dots=\lambda_n=0$. Thus the $n$ rows of $V$ are independent. If $n>N$ and $Vc=0$ for $c\in\mathbb C^N$, the rational function $G(z):=\sum_j c_j/(t_j-z)$ vanishes at the $n$ distinct points $z_a$; its numerator after putting over the common denominator has degree at most $N-1<n$, so $G\equiv0$ and $c=0$. Hence
$$
\operatorname{rank}V=\min(n,N).
\tag{3.8}
$$

For $x\in\mathbb C^n$,
$$
x^*K_{\mathrm{at}}(Z)x=(V^*x)^*W(V^*x).
\tag{3.9}
$$
The form $(V^*x)^*W(V^*x)$ is the restriction of the diagonal form $y\mapsto y^*Wy$ on $\mathbb C^N$ to the range of $V^*$; therefore its negative index is at most the negative index $q$ of $W$, and its positive index is at most $p$. More explicitly, a subspace of $\mathbb C^n$ on which (3.9) is negative definite injects under $V^*$ (its intersection with $\ker V^*$ is trivial, since the form vanishes on $\ker V^*$) into a subspace of $\mathbb C^N$ on which $W$ is negative definite, whose dimension is at most $q$. Thus $n_-(K_{\mathrm{at}}(Z))\le q$ and $n_+(K_{\mathrm{at}}(Z))\le p$, and rank $K_{\mathrm{at}}(Z)=\operatorname{rank}V=\min(n,N)$.

For the lower bounds, let $j_1,\dots,j_q$ be the negative-weight indices and take
$Z_\varepsilon=(t_{j_1}+i\varepsilon,\dots,t_{j_q}+i\varepsilon)$. For $a=b$,
$$
\bigl(K_{\mathrm{at}}(Z_\varepsilon)\bigr)_{aa}
=\frac{w_{j_a}}{(t_{j_a}-z_a)(t_{j_a}-\bar z_a)}
+\sum_{j\ne j_a}\frac{w_j}{(t_j-z_a)(t_j-\bar z_a)}
=\frac{w_{j_a}}{\varepsilon^2}+O(1),
\tag{3.10}
$$
while for $a\ne b$ the two terms $j=j_a$ and $j=j_b$ are $O(1/\varepsilon)$ and all other terms are $O(1)$; hence
$$
\bigl(K_{\mathrm{at}}(Z_\varepsilon)\bigr)_{ab}=O(1/\varepsilon)
\qquad(a\ne b).
\tag{3.11}
$$
Multiplying by $\varepsilon^2$, we get
$$
\varepsilon^2 K_{\mathrm{at}}(Z_\varepsilon)\longrightarrow
\operatorname{diag}(w_{j_1},\dots,w_{j_q}),
\tag{3.12}
$$
a negative definite matrix. By continuity of eigenvalues, $K_{\mathrm{at}}(Z_\varepsilon)$ has $q$ negative eigenvalues for all sufficiently small $\varepsilon>0$; hence $\kappa_-\ge q$. Likewise, choosing the $p$ positive sites gives $\kappa_+\ge p$. Together with the upper bounds, (2.1) follows. $\square$

### 3.3 Finite-rank inertia and monotonicity lemmas

**Lemma 2 (rank-one inertia).** Let $A\in\mathbb C^{n\times n}$ be positive definite, $v\in\mathbb C^n\setminus\{0\}$, and put
$$
c_*:=\frac{1}{v^*A^{-1}v}>0 .
\tag{3.13}
$$
For $d\in\mathbb R$, the Hermitian matrix $A-dvv^*$ has inertia
$$
\begin{cases}
(n,0,0),&d<c_*,\\
(n-1,0,1),&d=c_*,\\
(n-1,1,0),&d>c_* .
\end{cases}
\tag{3.14}
$$

*Proof.* Write $A-dvv^*=A^{1/2}(I-dww^*)A^{1/2}$ with $w:=A^{-1/2}v$. Then $\|w\|^2=v^*A^{-1}v=1/c_*$. The Hermitian matrix $I-dww^*$ acts as $1-d\|w\|^2=1-d/c_*$ on the line $\mathbb Cw$ and as the identity on the orthogonal complement. Sylvester's law of inertia (congruence by the invertible $A^{1/2}$) gives (3.14). $\square$

**Lemma 3 (finite-rank Schur complement).** Let $A\in\mathbb C^{n\times n}$ be positive definite, $V\in\mathbb C^{n\times q}$, $C\in\mathbb C^{q\times q}$ positive definite, and put
$$
G:=V^*A^{-1}V,\qquad
M:=C^{1/2}GC^{1/2}=W^*W,
\tag{3.15}
$$
where $W:=A^{-1/2}VC^{1/2}\in\mathbb C^{n\times q}$. Let $\mu_1,\dots,\mu_q$ be the eigenvalues of the positive semidefinite matrix $M$. Then
$$
n_-\bigl(A-VCV^*\bigr)=\#\{j:\mu_j>1\},\quad
n_0\bigl(A-VCV^*\bigr)=\#\{j:\mu_j=1\},
\tag{3.16}
$$
and $n_+(A-VCV^*)=n-n_--n_0$. In particular $n_-\le q$ and $n_0\le q$.

*Proof.* We have
$$
A-VCV^*=A^{1/2}\bigl(I_n-WW^*\bigr)A^{1/2}.
\tag{3.17}
$$
The nonzero eigenvalues of $WW^*$ ($n\times n$) and $W^*W=M$ ($q\times q$) coincide with multiplicities; this is the standard fact that $\operatorname{tr}((WW^*)^k)=\operatorname{tr}((W^*W)^k)$ for all $k\ge1$, or equivalently the singular-value decomposition of $W$. Since $WW^*\succeq0$, its eigenvalues are nonnegative; the eigenvalue $1$ is nonzero, so the number of eigenvalues of $WW^*$ equal to $1$ is exactly $\#\{j:\mu_j=1\}$, and the number greater than $1$ is exactly $\#\{j:\mu_j>1\}$; all remaining eigenvalues of $I_n-WW^*$ are strictly positive (they are $1-\nu$ with $\nu\in[0,1)$), and the total number of eigenvalues of $I_n-WW^*$ is $n$. By Sylvester's law of inertia applied to the congruence (3.17), (3.16) follows. The bounds $n_-\le q,n_0\le q$ follow because $M$ is $q\times q$. $\square$

**Lemma 4 (monotonicity of the Gram matrix $G$).** Let $A(Z)$ be a positive definite kernel on finite subsets of $\mathbb C_+$ (here $A(Z)=K_\alpha(Z)$), and let $V(Z)$ have columns $v_j(Z)=(1/(t_j-z_a))_a$. If $Z'\supset Z$, then
$$
G(Z')-G(Z)\succeq0,\qquad
\mathsf M(Z')-\mathsf M(Z)\succeq0 .
\tag{3.18}
$$

*Proof.* Write $Z'$ as the concatenation of $Z$ and $Z_2$, so that
$$
K_\alpha(Z')=
\begin{pmatrix}
K_\alpha(Z)&B\\
B^*&D
\end{pmatrix},
\qquad
V(Z')=\begin{pmatrix}V(Z)\\ V_2\end{pmatrix}.
\tag{3.19}
$$
Since $K_\alpha(Z')\succ0$ and $K_\alpha(Z)\succ0$, the Schur complement $S:=D-B^*K_\alpha(Z)^{-1}B$ is positive definite, and the block inverse formula gives
$$
G(Z')=G(Z)+\bigl(V_2-B^*K_\alpha(Z)^{-1}V(Z)\bigr)^* S^{-1}
\bigl(V_2-B^*K_\alpha(Z)^{-1}V(Z)\bigr)\succeq G(Z).
\tag{3.20}
$$
Multiplying left and right by $C^{1/2}$ gives $\mathsf M(Z')\succeq\mathsf M(Z)$. $\square$

### 3.4 Proof of Theorem 1(A), (B)

Part (A) is immediate from (1.8): for $Z=(z_1,\dots,z_n)$,
$$
K_F(z_a,z_b)=K_\alpha(z_a,z_b)-\sum_{j=1}^q\frac{c_j}{(t_j-z_a)(t_j-\bar z_b)}
=\bigl(K_\alpha(Z)-V(Z)CV(Z)^*\bigr)_{ab},
\tag{3.21}
$$
because $(V(Z)CV(Z)^*)_{ab}=\sum_j V_{aj}c_j\overline{V_{bj}}=\sum_j c_j/((t_j-z_a)(t_j-\bar z_b))$. Apply Lemma 3 with $A=K_\alpha(Z)$ (positive definite by Proposition 1) and $V=V(Z)$. This gives (2.5)–(2.7) and the bounds.

Part (B) is Lemma 4 for the Loewner order. If $M'\succeq M$ are Hermitian, the Courant–Fischer min–max principle (or Weyl monotonicity) gives $\mu_j(M')\ge\mu_j(M)$ for all eigenvalues ordered increasingly. Hence the count $\#\{\mu_j>1\}$ cannot decrease, and by (2.5) $n_-(K_F(Z))$ is nondecreasing under adding points. $\square$

### 3.5 Proof of Theorem 1(C)

For $q=1$, $G(Z)=v(Z)^*K_\alpha(Z)^{-1}v(Z)>0$ is a positive scalar, so $\mathsf M(Z)=c\,G(Z)$ and the threshold $\mu_1(Z)=1$ is $c=1/G(Z)=c_*(Z)$. Part (A) (or Lemma 2 directly with $A=K_\alpha(Z)$ and $d=c$) gives the three inertia alternatives.

For $Z=\{z\}$, $K_\alpha(Z)=K_\alpha(z,z)=\operatorname{Im}h_\alpha(z)/\operatorname{Im}z$ and $|v(Z)|^2=1/|t-z|^2$, so
$$
c_*(\{z\})=\frac{1}{|v|^2/K_\alpha(z,z)}
=K_\alpha(z,z)\,|t-z|^2
=|t-z|^2\frac{\operatorname{Im}h_\alpha(z)}{\operatorname{Im}z},
$$
which is (2.10).

Now take $z=t+i\varepsilon$ and write $w:=M-z=M-t-i\varepsilon=-u-i\varepsilon$ with $u=t-M$.

*Case $u>0$.* Then $w$ has modulus $(u^2+\varepsilon^2)^{1/2}$ and principal argument $-\pi+\arctan(\varepsilon/u)\in(-\pi,-\pi/2)$. Hence
$$
h_\alpha(z)=w^{-\alpha}
=(u^2+\varepsilon^2)^{-\alpha/2}
e^{-i\alpha(-\pi+\arctan(\varepsilon/u))}
=(u^2+\varepsilon^2)^{-\alpha/2}
e^{i(\alpha\pi-\alpha\arctan(\varepsilon/u))},
$$
so $\operatorname{Im}h_\alpha(z)=(u^2+\varepsilon^2)^{-\alpha/2}\sin(\alpha\pi-\alpha\arctan(\varepsilon/u))$ and $c_*=\varepsilon\operatorname{Im}h_\alpha(z)$ gives (2.11a).

*Case $u=0$.* Then $w=-i\varepsilon$ has argument $-\pi/2$, so $h_\alpha(z)=\varepsilon^{-\alpha}e^{i\pi\alpha/2}$ and $c_*=\varepsilon\operatorname{Im}h_\alpha(z)=\varepsilon^{1-\alpha}\sin(\pi\alpha/2)$; this is (2.11b).

*Case $u<0$.* Put $v:=-u=M-t>0$; then $w=v-i\varepsilon$ has modulus $(v^2+\varepsilon^2)^{1/2}$ and argument $-\arctan(\varepsilon/v)$, so $h_\alpha(z)=(v^2+\varepsilon^2)^{-\alpha/2}e^{i\alpha\arctan(\varepsilon/v)}$, giving (2.11c).

The limits (2.12a)–(2.12c) follow from the elementary expansions, valid as $\varepsilon\downarrow0$ with fixed $u>0$ or $v>0$:
$$
(u^2+\varepsilon^2)^{-\alpha/2}=u^{-\alpha}\bigl(1+O(\varepsilon^2)\bigr),
\qquad
\sin\!\bigl(\alpha\pi-\alpha\arctan(\varepsilon/u)\bigr)
=\sin(\pi\alpha)+O(\varepsilon),
\tag{3.22}
$$
$$
\sin\!\bigl(\alpha\arctan(\varepsilon/v)\bigr)=\frac{\alpha\varepsilon}{v}+O(\varepsilon^3),
\qquad
(v^2+\varepsilon^2)^{-\alpha/2}=v^{-\alpha}\bigl(1+O(\varepsilon^2)\bigr).
\tag{3.23}
$$
Since $\sin(\pi\alpha)u^{-\alpha}=\pi\rho_\alpha(u)$ by (1.6), (2.12a) follows; (2.12b) is exact; and (2.12c) follows from (3.23). In all three cases the explicit right-hand sides tend to $0$. $\square$

### 3.6 Proof of Theorem 1(D)

**Upper bounds.** By (2.5)–(2.6), for every $Z$,
$$
n_-(K_F(Z))\le q,\qquad n_0(K_F(Z))\le q,\qquad
n_+(K_F(Z))\ge n-2q.
\tag{3.24}
$$
Letting $n\to\infty$ along any sequence of pairwise distinct points (and using (2.6)) gives $\kappa_+\ge n-2q$ for every $n$, hence $\kappa_+=\infty$; and $n_-\le q$ for every $Z$ gives $\kappa_-\le q$.

**Lower bound $\kappa_-\ge q$.** Let $Z_\varepsilon:=(t_1+i\varepsilon,\dots,t_q+i\varepsilon)$ with $\varepsilon>0$. We show
$$
\varepsilon^2 K_F(Z_\varepsilon)\longrightarrow -\operatorname{diag}(c_1,\dots,c_q).
\tag{3.25}
$$
For the diagonal entries, write $z_j=t_j+i\varepsilon$. We have
$$
K_F(z_j,z_j)
=K_\alpha(z_j,z_j)-\sum_{k=1}^q\frac{c_k}{|t_k-z_j|^2}
=K_\alpha(z_j,z_j)-\frac{c_j}{\varepsilon^2}+O(1),
\tag{3.26}
$$
because for $k\ne j$, $|t_k-z_j|^2\to(t_k-t_j)^2>0$. It remains to check $K_\alpha(z_j,z_j)=o(\varepsilon^{-2})$. This follows from the three cases of (2.12) and the identity
$$
K_\alpha(z_j,z_j)=\frac{\operatorname{Im}h_\alpha(z_j)}{\varepsilon},
\tag{3.27}
$$
namely:
- if $t_j>M$, then $\operatorname{Im}h_\alpha(t_j+i\varepsilon)\to\sin(\pi\alpha)(t_j-M)^{-\alpha}$ is finite, so $K_\alpha(z_j,z_j)=O(\varepsilon^{-1})=o(\varepsilon^{-2})$;
- if $t_j=M$, then $\operatorname{Im}h_\alpha(t_j+i\varepsilon)=\varepsilon^{-\alpha}\sin(\pi\alpha/2)$, so $K_\alpha(z_j,z_j)=\varepsilon^{-1-\alpha}\sin(\pi\alpha/2)=o(\varepsilon^{-2})$ since $\alpha<1$;
- if $t_j<M$, then $\operatorname{Im}h_\alpha(t_j+i\varepsilon)=O(\varepsilon)$ by (2.11c) and (3.23), so $K_\alpha(z_j,z_j)=O(1)=o(\varepsilon^{-2})$.

Thus $\varepsilon^2K_F(z_j,z_j)\to-c_j$.

For the off-diagonal entries $j\ne\ell$, first note that the positive kernel $K_\alpha$ satisfies the Cauchy–Schwarz inequality
$$
|K_\alpha(z,w)|^2\le K_\alpha(z,z)\,K_\alpha(w,w)
\tag{3.28}
$$
for all $z,w\in\mathbb C_+$ (it follows directly from (3.2) by the Cauchy–Schwarz inequality in $L^2((M,\infty),\rho_\alpha(s-M)\,ds)$). Since $K_\alpha(z_j,z_j)$ and $K_\alpha(z_\ell,z_\ell)$ are $o(\varepsilon^{-2})$, (3.28) gives $|K_\alpha(z_j,z_\ell)|=o(\varepsilon^{-2})$. On the other hand, in
$$
-\sum_{k=1}^q\frac{c_k}{(t_k-z_j)(t_k-\bar z_\ell)}
\tag{3.29}
$$
the terms $k=j$ and $k=\ell$ are $O(\varepsilon^{-1})$ (the denominators are $(-i\varepsilon)(t_j-t_\ell+i\varepsilon)$ and $(t_\ell-t_j-i\varepsilon)(i\varepsilon)$ up to signs, with nonzero $t_j-t_\ell$), and the remaining terms are $O(1)$. Thus the off-diagonal entries of $K_F(Z_\varepsilon)$ are $o(\varepsilon^{-2})$, and (3.25) follows.

By (3.25), $\varepsilon^2K_F(Z_\varepsilon)$ is arbitrarily close to the negative definite diagonal matrix $-\operatorname{diag}(c_1,\dots,c_q)$ for small $\varepsilon$; by continuity of eigenvalues (or the min–max principle applied to a small perturbation), $K_F(Z_\varepsilon)$ has $q$ negative eigenvalues for all sufficiently small $\varepsilon$. Hence $\kappa_-\ge q$. Combined with the upper bound, $\kappa_-=q$. This completes the proof of Theorem 1. $\square$

### 3.7 Proof of Corollaries 1 and 2

**Corollary 1.** From (2.14),
$$
F_{a,c}(z)=h_\alpha(z)-\frac{c-a}{t_0-z},
$$
so its kernel matrix is $K_\alpha(Z)-(c-a)v(Z)v(Z)^*$ with $v(Z)=(1/(t_0-z_a))_a$. Apply Lemma 2 with $A=K_\alpha(Z)$ and $d=c-a$; its threshold is $c_*^\alpha(Z)=1/(v^*K_\alpha(Z)^{-1}v)$. This gives (2.15a)–(2.15c) with the stated thresholds $c=a+c_*^\alpha(Z)$.

For the global index: if $0<c\le a$, then $K_\alpha(Z)+(a-c)v(Z)v(Z)^*\succ0$ for every $Z$ (as $a-c\ge0$ and $K_\alpha(Z)\succ0$), so $n_+(K_{F_{a,c}}(Z))=n$ for all $n$ and all $Z$, hence $\kappa_-(K_{F_{a,c}})=0$ and $\kappa_+(K_{F_{a,c}})=\infty$. If $c>a$, write $d:=c-a>0$; then $K_{F_{a,c}}=K_{h_\alpha-d\delta_{t_0}}$ in the sense of kernels, and Theorem 1(D) with $q=1$ and coupling $d>0$ gives $\kappa_-=1$ and $\kappa_+=\infty$. This proves (2.16).

Finally, the finite threshold satisfies $a+c_*^\alpha(Z)\to a$ along any family of sets $Z$ containing a point $z=t_0+i\varepsilon$ with $\varepsilon\downarrow0$: by (2.8), $0<c_*^\alpha(Z)\le c_*^\alpha(\{z\})$ (since $\{z\}\subset Z$), and $c_*^\alpha(\{z\})\to0$ by (2.11a)–(2.11c) and (2.12a)–(2.12c). $\square$

**Corollary 2.** Put $e_j:=c_j-a_j$ and split $\{1,\dots,q\}=I_+\sqcup I_-$, where $I_+:=\{j:e_j>0\}$ and $I_-:=\{j:e_j<0\}$. Then
$$
K_F(z,w)=K_b(z,w)-\sum_{j\in I_+}\frac{e_j}{(t_j-z)(t_j-\bar w)},
\tag{3.30}
$$
where
$$
K_b(z,w):=K_\alpha(z,w)+\sum_{j\in I_-}\frac{-e_j}{(t_j-z)(t_j-\bar w)}
\tag{3.31}
$$
is positive definite on every finite $Z$: it is a sum of the positive definite kernel $K_\alpha$ and positive rank-one Hermitian kernels. Let $q':=|I_+|=\#\{j:c_j>a_j\}$. If $q'=0$, then $K_F=K_b$ is positive definite on every finite $Z$, so $\kappa_-=0$ and $\kappa_+=\infty$. Assume $q'\ge1$. We claim that the proof of Theorem 1(D) applies verbatim to $K_b$ in place of $K_\alpha$ and the ghost couplings $e_j$ ($j\in I_+$), at the distinct sites $t_j$. Indeed:
- the finite-rank inertia formula (2.5)–(2.6) and monotonicity use only positive definiteness of $K_b(Z)$;
- at a ghost site $t_j$ with $j\in I_+$ and $z_j=t_j+i\varepsilon$, every extra term of $K_b$ has $k\in I_-$, so $t_k\ne t_j$ and
$$
K_b(z_j,z_j)=K_\alpha(z_j,z_j)+\sum_{k\in I_-}\frac{-e_k}{|t_k-z_j|^2}
=o(\varepsilon^{-2})+O(1)=o(\varepsilon^{-2}),
\tag{3.32}
$$
while for $j\ne\ell\in I_+$,
$$
K_b(z_j,z_\ell)=K_\alpha(z_j,z_\ell)+\sum_{k\in I_-}\frac{-e_k}{(t_k-z_j)(t_k-\bar z_\ell)}
=o(\varepsilon^{-2})+O(1)=o(\varepsilon^{-2})
\tag{3.33}
$$
(the extra terms are bounded because $t_k\ne t_j,t_\ell$). Hence $\varepsilon^2K_F(Z_\varepsilon)\to-\operatorname{diag}(e_j)_{j\in I_+}$, giving $q'$ negative eigenvalues for small $\varepsilon$; the upper bound $n_-\le q'$ and $n_0\le q'$ follows from the same rank-$q'$ Schur complement argument relative to $K_b$. Thus $\kappa_-=q'=\#\{j:c_j>a_j\}$ and $\kappa_+=\infty$. $\square$

---

## 4. Sharpness, endpoints and interpretation

1. **All positive couplings produce a global jump.** For $q=1$ and $a=0$, Theorem 1(D) gives $\kappa_-(K_{h_\alpha-c\delta_t})=1$ for every $c>0$ and $0$ for $c=0$. The global index is therefore discontinuous at $c=0$. In contrast, for every fixed finite $Z$ the map $c\mapsto n_-(K_F(Z))$ is governed by the positive threshold $c_*(Z)>0$: the section is positive definite for $c<c_*(Z)$, has one zero eigenvalue at $c=c_*(Z)$, and one negative square for $c>c_*(Z)$. This is the exact Pick-matrix analogue of "finite sections do not see the global ghost threshold".

2. **Fractional three-regime scaling.** The one-point threshold $c_*(\{t+i\varepsilon\})$ has three distinct exact behaviors depending on the position of $t$ relative to the Källén–Lehmann threshold $M$:
- above threshold ($t>M$): linear in $\varepsilon$, with coefficient $\sin(\pi\alpha)(t-M)^{-\alpha}=\pi\rho_\alpha(t-M)$, proportional to the fractional Källén–Lehmann density;
- at threshold ($t=M$): the fractional power law $\sin(\pi\alpha/2)\,\varepsilon^{1-\alpha}$;
- below threshold ($t<M$): quadratic in $\varepsilon$ with coefficient $\alpha(M-t)^{-\alpha-1}$.

The exponent $1-\alpha$ at $t=M$ is the only non-integer power and is a direct consequence of the branch point of $(M-z)^{-\alpha}$ at $z=M$.

3. **Positive atomic mass raises the threshold.** Corollary 1 shows that a positive atom of mass $a$ at the ghost site $t_0$ shifts the exact global threshold from $0$ to $a$: the kernel is positive semidefinite globally for $c\le a$, and has exactly one negative square for $c>a$. Every finite section sees the strictly larger threshold $a+c_*^\alpha(Z)>a$, which converges to $a$ along any sequence of interpolation sets containing a point approaching $t_0$ from $\mathbb C_+$. At $a=0$ this reduces to the pure fractional background. Positive atoms at sites disjoint from the ghost locations do not alter the global threshold ($0$ in the pure-ghost case), because in the lower-bound construction they contribute only $O(1)$ to the diagonal at $z_j=t_j+i\varepsilon$; only an atom at the ghost location itself raises the global threshold, to its mass.

4. **Endpoints $\alpha=0$ and $\alpha=1$.** The theorem is stated for $0<\alpha<1$, where $\rho_\alpha>0$ is integrable near the threshold $M$ and the Stieltjes representation (3.1)–(3.2) holds. As $\alpha\uparrow1$ with fixed $t>M$, the coefficient $\sin(\pi\alpha)(t-M)^{-\alpha}$ in (2.12a) tends to $0$, while at $t=M$ formula (2.12b) tends to $1$ (for fixed $\varepsilon$, $\varepsilon^{1-\alpha}\to1$); at $\alpha=1$ the function $h_1(z)=1/(M-z)$ has a simple pole at $M$ and no branch density on $(M,\infty)$, so the two limits are genuinely different. As $\alpha\downarrow0$, $h_\alpha\to1$, $K_\alpha\to0$ and all thresholds tend to $0$. The endpoints are excluded from the theorem; no claim is made at $\alpha=0$ or $\alpha=1$.

5. **Atomic dependence.** By Lemma 1 the positive and negative indices of a finite atomic signed measure depend only on the number of positive and negative atoms, not on the locations or magnitudes. In Theorem 1, the global negative index $q$ likewise depends only on the number of positive ghost couplings, not on their sizes or locations; what does depend on the locations and sizes are the finite-section thresholds $\mu_j(Z)$ in (2.5) and $c_*(Z)$ in (2.9).

---

## 5. Scope, limitations and what is not claimed

- **What is proved.** The complete finite-section inertia formula (2.5)–(2.6), monotonicity (2.8), single-ghost threshold and exact one-point formulas with fractional asymptotics (2.9)–(2.12), global index (2.13), and the sharp positive-atom threshold statements (2.15)–(2.18), all for the kernel on $\mathbb C_+$ of $h_\alpha(z)=(M-z)^{-\alpha}$ minus finitely many real point ghosts, $0<\alpha<1$.
- **What is not claimed.** No operator realization in a Pontryagin/Krein space is constructed; the result is a Pick-kernel/finite-dimensional inertia statement on $\mathbb C_+$ (as in the archived m3 convention, no meromorphic continuation across the real axis is asserted for $h_\alpha$). No Wightman field, reflection-positivity statement, spectral measure reconstruction, or physical ghost interpretation is claimed. The ghost-side continuous fractional background $1<\alpha<2$ (where $\rho_\alpha<0$ and the Stieltjes integral near the threshold diverges) is not treated; only the positive background $0<\alpha<1$ plus finitely many real point masses is covered. Continuous negative densities, non-real poles, and non-atomic singular measures are excluded. The threshold $M\ge0$, the exponent range $0<\alpha<1$, distinct real atom locations $t_j$ and positive couplings $c_j>0$ are standing hypotheses (except where Corollaries 1–2 allow $a_j\ge0$). No literature-priority claim is made; the classical tools used are listed in `sources.md`.
- **Relation to archived work.** The definitions of the Pick kernel and $\kappa_\pm$ are taken from `results/fractional_krein_space_findings/swarm_smy58rl4k_m3/report.md` (where they are applied to $z^\alpha$, not to $h_\alpha$). The archived m7 report (`.../swarm_smy58rl4k_m7/report.md`) computes the inertia of truncated Hankel moment matrices on a compact mass window for a continuous two-term signed density; the present report concerns Pick/Nevanlinna matrices in the complex upper half-plane and a rank-$q$ atomic perturbation with finite-section thresholds. The archived m1, m4, m5, m6, m8 and m2 reports treat different objects (finite-cycle covariance, fractional Laplacian with indefinite weights, PT-symmetric lattice, Grünwald–Letnikov Hermitian parts, Caputo work form, boundary triples); no theorem from them is used or reproved here. The archived Källén–Lehmann weight from `results/fractional_qft_string_findings.tex` is quoted only as the motivation and identification of (1.6).

---

## 6. Files and verification

- `report.md` — this file: statement, complete proof, sharpness, scope.
- `sources.md` — archived inputs, classical tools, new material, non-claims.
- `verify.py` — deterministic verification (SymPy, mpmath, NumPy; no randomness): checks the integral representation (3.2), positivity of $K_\alpha(Z)$, Lemma 1 for a rational atomic example, the rank-one threshold (3.14) and determinant identity, the one-point formulas (2.11a)–(2.11c) and asymptotics (2.12a)–(2.12c), the multi-ghost Schur/inertia formula (2.5)–(2.6), monotonicity (2.8), the global lower-bound scaling (3.25), the positive-atom threshold (2.15), and endpoint trends.
- `verify_output.txt` — saved output of `python3 verify.py`, ending in `ALL CHECKS PASSED`.

## 7. Classical tools used

The proof uses only: the Beta integral / Stieltjes representation of a fractional power (Proposition 1); Sylvester's law of inertia and congruence; the equality of nonzero eigenvalues of $WW^*$ and $W^*W$; block matrix inversion and Schur complements; Cauchy–Schwarz for positive semidefinite kernels; Courant–Fischer/Weyl monotonicity of eigenvalues; and continuity of eigenvalues of finite Hermitian matrices. All are standard; see `sources.md`.
