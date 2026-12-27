# Sharp Rényi-entropy concavity threshold on four-dimensional density matrices

**Member:** m2 (swarm `smy56e487`), direction `d2`  
**Status:** complete analytic theorem, exact one-variable threshold constant, rational counterexamples above the threshold, and deterministic numerical verification. No literature-priority claim is made.

---

## 0. Main result

Let

\[
\mathcal D_4:=\bigl\{\rho\in M_4(\mathbb C):\rho=\rho^*,\ \rho\ge0,\ \operatorname{Tr}\rho=1\bigr\}
\]

be the convex set of four-dimensional density matrices. For \(\alpha>0\), \(\alpha\ne1\), the Rényi entropy is

\[
S_\alpha(\rho):=\frac{1}{1-\alpha}\log\operatorname{Tr}(\rho^\alpha),
\]

where \(\rho^\alpha\) is defined by the spectral theorem and \(0^\alpha:=0\). At \(\alpha=1\),

\[
S_1(\rho):=-\operatorname{Tr}(\rho\log\rho),\qquad 0\log0:=0.
\]

Define, for \(L\ge0\),

\[
B_4(L):=\frac{6e^L}{(e^L+3)^2},
\qquad
M_4(\tau):=\sup_{L\ge0}B_4(L)\bigl(\cosh(\tau L)-1\bigr)
\quad(0\le\tau<1).
\tag{0.1}
\]

There is a unique constant \(\tau_4\in(0,1)\) such that

\[
M_4(\tau_4)=\tau_4,
\tag{0.2}
\]

and we write

\[
\alpha_4:=1+\tau_4.
\tag{0.3}
\]

**Theorem 0.1 (sharp concavity threshold on \(\mathcal D_4\)).**
The Rényi entropy \(S_\alpha\) is concave on \(\mathcal D_4\) if and only if

\[
\boxed{\ 0<\alpha\le\alpha_4\ },
\tag{0.4}
\]

with \(\alpha=1\) understood as the von Neumann entropy. Concavity holds at the endpoint \(\alpha=\alpha_4\). For every \(\alpha>\alpha_4\), \(S_\alpha\) is not concave on \(\mathcal D_4\); already diagonal four-dimensional states suffice.

The threshold constant is the unique root of the elementary scalar equation (0.2). Its numerical value is

\[
\tau_4=0.681094254245895083265576138783\ldots,
\qquad
\alpha_4=1.681094254245895083265576138783\ldots.
\tag{0.5}
\]

A rigorous elementary bracket proved below is

\[
\frac18<\tau_4<\frac34,
\qquad
\frac98<\alpha_4<\frac74<2.
\tag{0.6}
\]

The maximizing point at the endpoint is attained at \(L_*\approx3.4449435398859335\), and the corresponding equality probability vector is

\[
p_*=\left(\frac{u_*}{u_*+3},\frac1{u_*+3},\frac1{u_*+3},\frac1{u_*+3}\right),
\qquad u_*=e^{L_*}\approx31.341513851267013,
\tag{0.7}
\]

with \(p_{*,1}\approx0.9126421737552692\) and \(p_{*,2}=p_{*,3}=p_{*,4}\approx0.02911927541491027\). One has \(Q_{\alpha_4}(p_*)=\alpha_4\), where \(Q_\alpha(p):=q_\alpha(p)q_{2-\alpha}(p)\) and \(q_\gamma(p):=\sum_i p_i^\gamma\).

The proof has four independent ingredients:

1. quantum concavity on \(\mathcal D_4\) is equivalent to classical concavity of the Rényi entropy on the probability simplex \(\Delta_4\);
2. for \(\alpha>1\), concavity on \(\Delta_4\) is equivalent to the pointwise inequality \(Q_\alpha(p)\le\alpha\);
3. every interior maximizer of \(Q_\alpha\) has at most two distinct coordinates, reducing the four-dimensional problem to four two-value branches;
4. the lower branches \(n=2,3\) (covering \((1,1),(2,2),(1,2)\)) are controlled by elementary comparison inequalities, while the only new branch \((1,3)\) is governed exactly by the one-variable function \(M_4\).

No result of the archived two-dimensional or three-dimensional reports is needed as a logical input; they are used only as context.

---

## 1. Quantum–classical reduction

For a probability vector \(p=(p_1,p_2,p_3,p_4)\in\Delta_4\), i.e. \(p_i\ge0\) and \(\sum_{i=1}^4p_i=1\), put

\[
q_\gamma(p):=\sum_{i=1}^4p_i^\gamma\qquad(\gamma>0),
\]

and define the classical Rényi entropy

\[
S_\alpha^{\mathrm{cl}}(p):=\frac{1}{1-\alpha}\log q_\alpha(p)
\quad(\alpha>0,\ \alpha\ne1),
\qquad
S_1^{\mathrm{cl}}(p):=-\sum_{i=1}^4p_i\log p_i.
\tag{1.1}
\]

For a Hermitian matrix \(A\), let \(\lambda^\downarrow(A)\in\mathbb R^4\) be its eigenvalues in nonincreasing order.

### Lemma 1.1 (Ky Fan majorization of convex combinations)

If \(A,B\) are Hermitian \(4\times4\) matrices and \(t\in[0,1]\), then

\[
\lambda^\downarrow\bigl((1-t)A+tB\bigr)
\prec
(1-t)\lambda^\downarrow(A)+t\lambda^\downarrow(B),
\tag{1.2}
\]

where majorization \(x\prec y\) for vectors with equal total sum means

\[
\sum_{i=1}^k x_i^\downarrow\le\sum_{i=1}^k y_i^\downarrow
\qquad(k=1,2,3),
\tag{1.3}
\]

and \(x^\downarrow\) denotes the nonincreasing rearrangement.

#### Proof

For a Hermitian \(4\times4\) matrix \(A\), the Ky Fan maximum principle gives

\[
\sum_{i=1}^k\lambda_i^\downarrow(A)
=
\max_{\substack{P=P^*=P^2\\ \operatorname{rank}P=k}}
\operatorname{Tr}(PA),
\qquad k=1,2,3,4.
\tag{1.4}
\]

Indeed, the spectral projection onto the span of the \(k\) largest eigenvectors attains the maximum; conversely, von Neumann's trace inequality gives \(\operatorname{Tr}(PA)\le\sum_{i=1}^k\lambda_i^\downarrow(A)\) for every rank-\(k\) projection \(P\). For \(A_t:=(1-t)A+tB\) and any rank-\(k\) projection \(P\),

\[
\operatorname{Tr}(PA_t)
=(1-t)\operatorname{Tr}(PA)+t\operatorname{Tr}(PB)
\le(1-t)\sum_{i=1}^k\lambda_i^\downarrow(A)
+t\sum_{i=1}^k\lambda_i^\downarrow(B).
\]

Taking the maximum over \(P\) proves the weak majorization inequalities (1.3); the totals are both \(\operatorname{Tr}A_t=(1-t)\operatorname{Tr}A+t\operatorname{Tr}B\). \(\square\)

### Lemma 1.2 (Schur-concavity)

For every \(\alpha>0\), the classical Rényi entropy \(S_\alpha^{\mathrm{cl}}\) is symmetric and Schur-concave on \(\Delta_4\): if \(p\prec q\), then

\[
S_\alpha^{\mathrm{cl}}(p)\ge S_\alpha^{\mathrm{cl}}(q).
\tag{1.5}
\]

Consequently, for density matrices \(\rho,\sigma\),

\[
\lambda(\rho)\prec\lambda(\sigma)
\quad\Longrightarrow\quad
S_\alpha(\rho)\ge S_\alpha(\sigma).
\tag{1.6}
\]

#### Proof

By the Hardy–Littlewood–Pólya theorem, \(p\prec q\) implies \(p=Dq\) for a doubly stochastic matrix \(D\). If \(\varphi\) is convex on \([0,\infty)\), Jensen's inequality gives

\[
\sum_i\varphi(p_i)
=\sum_i\varphi\!\left(\sum_jD_{ij}q_j\right)
\le\sum_{i,j}D_{ij}\varphi(q_j)
=\sum_j\varphi(q_j).
\tag{1.7}
\]

For \(\alpha>1\), \(x^\alpha\) is convex, so \(q_\alpha(p)\le q_\alpha(q)\); since \(1-\alpha<0\), applying \(\log\) and dividing by \(1-\alpha\) gives (1.5). For \(0<\alpha<1\), \(x^\alpha\) is concave, so \(q_\alpha(p)\ge q_\alpha(q)\); now \(1-\alpha>0\), and (1.5) follows. For \(\alpha=1\), convexity of \(x\log x\) gives \(-\sum p_i\log p_i\ge-\sum q_i\log q_i\). Since \(S_\alpha(\rho)=S_\alpha^{\mathrm{cl}}(\lambda(\rho))\), (1.6) follows. \(\square\)

### Corollary 1.3 (quantum–classical equivalence in dimension four)

For every fixed \(\alpha>0\), the following are equivalent:

1. \(S_\alpha\) is concave on \(\mathcal D_4\);
2. \(S_\alpha^{\mathrm{cl}}\) is concave on \(\Delta_4\).

#### Proof

(1)\(\Rightarrow\)(2) by restricting to diagonal density matrices. Conversely, assume (2). Let \(\rho,\sigma\in\mathcal D_4\), \(t\in[0,1]\), and \(\rho_t=(1-t)\rho+t\sigma\). By Lemma 1.1,

\[
\lambda^\downarrow(\rho_t)\prec w:=(1-t)\lambda^\downarrow(\rho)+t\lambda^\downarrow(\sigma).
\]

By Lemma 1.2 and symmetry,

\[
S_\alpha(\rho_t)
=S_\alpha^{\mathrm{cl}}\bigl(\lambda^\downarrow(\rho_t)\bigr)
\ge S_\alpha^{\mathrm{cl}}(w)
\ge(1-t)S_\alpha^{\mathrm{cl}}\bigl(\lambda^\downarrow(\rho)\bigr)
+tS_\alpha^{\mathrm{cl}}\bigl(\lambda^\downarrow(\sigma)\bigr),
\]

where the last inequality is coordinatewise concavity of \(S_\alpha^{\mathrm{cl}}\). This gives concavity of \(S_\alpha\) on \(\mathcal D_4\). \(\square\)

We work on \(\Delta_4\) from now on.

---

## 2. Concavity for \(0<\alpha\le1\) and the Hessian criterion

### 2.1 The range \(0<\alpha\le1\)

If \(0<\alpha<1\), then \(x\mapsto x^\alpha\) is concave on \([0,\infty)\), so for \(p,q\in\Delta_4\) and \(t\in[0,1]\),

\[
q_\alpha((1-t)p+tq)\ge(1-t)q_\alpha(p)+tq_\alpha(q).
\]

Because \(q_\alpha>0\) on \(\Delta_4\) and \(\log\) is increasing and concave,

\[
\log q_\alpha((1-t)p+tq)
\ge\log\bigl((1-t)q_\alpha(p)+tq_\alpha(q)\bigr)
\ge(1-t)\log q_\alpha(p)+t\log q_\alpha(q).
\]

Multiplying by \(1/(1-\alpha)>0\) proves concavity of \(S_\alpha^{\mathrm{cl}}\). For \(\alpha=1\), the function \(-x\log x\) is concave on \([0,1]\), so \(S_1^{\mathrm{cl}}\) is concave. By Corollary 1.3, \(S_\alpha\) is concave on \(\mathcal D_4\) for every \(0<\alpha\le1\).

### 2.2 Exact Hessian criterion for \(\alpha>1\)

Fix \(\alpha>1\), and let \(p\) be in the relative interior of \(\Delta_4\), so \(p_i>0\) for all \(i\). Put

\[
f(p):=\log q_\alpha(p),\qquad
\beta:=2-\alpha,\qquad
q_\beta(p):=\sum_{i=1}^4p_i^\beta.
\]

Even when \(\beta\le0\), the quantity \(q_\beta(p)\) is finite and positive on the open simplex. Since

\[
S_\alpha^{\mathrm{cl}}(p)=-\frac{1}{\alpha-1}f(p)
\]

and \(\alpha-1>0\), the Hessian criterion says that \(S_\alpha^{\mathrm{cl}}\) is locally concave at \(p\) precisely when \(f\) is locally convex there.

### Lemma 2.1 (four-dimensional Hessian criterion)

Let \(\alpha>1\), \(p\in\operatorname{int}\Delta_4\), and \(v\in\mathbb R^4\) with \(\sum_{i=1}^4v_i=0\). Then

\[
D^2f_p(v,v)
=
\frac{\alpha(\alpha-1)}{q_\alpha(p)}\sum_{i=1}^4p_i^{\alpha-2}v_i^2
-\frac{\alpha^2}{q_\alpha(p)^2}
\left(\sum_{i=1}^4p_i^{\alpha-1}v_i\right)^2.
\tag{2.1}
\]

Moreover, the following are equivalent:

\[
D^2f_p(v,v)\ge0\quad\text{for all }v\text{ with }\sum_{i=1}^4v_i=0
\quad\Longleftrightarrow\quad
Q_\alpha(p):=q_\alpha(p)\,q_\beta(p)\le\alpha.
\tag{2.2}
\]

In fact,

\[
\min_{\substack{v\ne0\\ \sum_iv_i=0}}
\frac{D^2f_p(v,v)}{\sum_{i=1}^4p_i^{\alpha-2}v_i^2}
=
\frac{\alpha}{q_\alpha(p)^2q_\beta(p)}
\bigl(\alpha-q_\alpha(p)q_\beta(p)\bigr).
\tag{2.3}
\]

If \(Q_\alpha(p)>\alpha\), an explicit negative direction is

\[
v_i:=p_i-\frac{p_i^\beta}{q_\beta(p)},\qquad i=1,2,3,4,
\tag{2.4}
\]

for which \(\sum_i v_i=0\) and

\[
D^2f_p(v,v)
=
\left(q_\alpha(p)-\frac1{q_\beta(p)}\right)
\frac{\alpha}{q_\alpha(p)^2q_\beta(p)}
\bigl(\alpha-Q_\alpha(p)\bigr)<0.
\tag{2.5}
\]

#### Proof

Differentiating \(f=\log q_\alpha\) gives

\[
\partial_i f=\frac{\alpha p_i^{\alpha-1}}{q_\alpha},
\qquad
\partial_{ij}f
=
\frac{\alpha(\alpha-1)\delta_{ij}p_i^{\alpha-2}}{q_\alpha}
-\frac{\alpha^2p_i^{\alpha-1}p_j^{\alpha-1}}{q_\alpha^2},
\]

which yields (2.1).

Now set

\[
g_i:=p_i^{(\alpha-2)/2}v_i,\qquad
c_i:=p_i^{\alpha/2},\qquad
d_i:=p_i^{\beta/2}.
\]

Then \(\sum_i p_i^{\alpha-2}v_i^2=\|g\|^2\), the constraint \(\sum_iv_i=0\) becomes \(g\cdot d=0\), and

\[
\sum_i p_i^{\alpha-1}v_i=\sum_i c_ig_i=c\cdot g.
\]

Also

\[
\|c\|^2=q_\alpha,\qquad
\|d\|^2=q_\beta,\qquad
c\cdot d=\sum_i p_i^{(\alpha+\beta)/2}=\sum_i p_i=1.
\tag{2.6}
\]

By orthogonal projection in \(\mathbb R^4\),

\[
\max_{\substack{g\ne0\\ g\cdot d=0}}
\frac{(c\cdot g)^2}{\|g\|^2}
=
\|c\|^2-\frac{(c\cdot d)^2}{\|d\|^2}
=
q_\alpha-\frac1{q_\beta}.
\tag{2.7}
\]

Substituting into (2.1) gives (2.3). Since \(q_\alpha,q_\beta>0\), the minimum in (2.3) is nonnegative exactly when \(Q_\alpha\le\alpha\), proving (2.2).

Finally, for \(v\) in (2.4), \(\sum_i v_i=1-q_\beta/q_\beta=0\). The associated vector is \(g=c-d/q_\beta\), which satisfies \(g\cdot d=1-\|d\|^2/q_\beta=0\). Moreover \(\|g\|^2=q_\alpha-1/q_\beta=c\cdot g\). Substitution gives (2.5). If \(Q_\alpha>\alpha>1\), then Cauchy–Schwarz gives \(q_\alpha\ge1/q_\beta\), with equality only when all \(p_i\) are equal (where \(Q_\alpha=1<\alpha\)); hence \(q_\alpha-1/q_\beta>0\), so \(D^2f_p(v,v)<0\). \(\square\)

For completeness we record the standard consequence: if \(1<\alpha<2\) and \(Q_\alpha(p)\le\alpha\) for every \(p\in\operatorname{int}\Delta_4\), then \(f\) is convex on \(\operatorname{int}\Delta_4\), because every one-variable restriction along a segment has nonnegative second derivative; hence \(S_\alpha^{\mathrm{cl}}\) is concave on the interior, and by continuity of \(q_\alpha\) on the closed simplex it extends to \(\Delta_4\).

---

## 3. The one-variable threshold constant \(\tau_4\)

Throughout this section

\[
\psi_\tau(L):=B_4(L)\bigl(\cosh(\tau L)-1\bigr)
=\frac{6e^L}{(e^L+3)^2}\bigl(\cosh(\tau L)-1\bigr),
\qquad L\ge0,\quad 0\le\tau<1.
\tag{3.1}
\]

### Lemma 3.1 (basic properties of \(M_4\))

1. For every \(0\le\tau<1\), the supremum in (0.1) is attained. \(M_4(0)=0\).
2. \(M_4\) is continuous on \([0,\tau_0]\) for every \(0<\tau_0<1\).
3. \(M_4\) is strictly convex on \([0,1)\).
4. For \(0\le\tau\le\frac12\),
   \[
   M_4(\tau)\le\frac{48}{e^2}\tau^2.
   \tag{3.2}
   \]
   Consequently, with \(h(\tau):=M_4(\tau)-\tau\),
   \[
   h(\tau)<0\qquad(0<\tau\le\tfrac18).
   \tag{3.3}
   \]
5. At \(\tau=\frac34\),
   \[
   M_4\!\left(\frac34\right)>\frac34.
   \tag{3.4}
   \]

#### Proof

(1) For fixed \(0\le\tau<1\), \(\psi_\tau\) is continuous on \([0,\infty)\) and, as \(L\to\infty\),

\[
B_4(L)\sim6e^{-L},\qquad
\cosh(\tau L)-1\sim\frac12e^{\tau L},
\]

so

\[
\psi_\tau(L)\sim3e^{-(1-\tau)L}\longrightarrow0.
\tag{3.5}
\]

Since \(\psi_\tau(0)=0\), a maximum is attained. For \(\tau=0\), \(\psi_0\equiv0\), so \(M_4(0)=0\).

(2) Fix \(0<\tau_0<1\). For \(L\ge0\) and \(0\le\tau\le\tau_0\),

\[
0\le\psi_\tau(L)\le B_4(L)\bigl(\cosh(\tau_0L)-1\bigr)
\le 6e^{-(1-\tau_0)L},
\]

because \(B_4(L)\le6e^{-L}\) and \(\cosh(\tau_0L)-1\le\cosh(\tau_0L)\le e^{\tau_0L}\). The right side tends to \(0\) uniformly on \(0\le\tau\le\tau_0\) as \(L\to\infty\). On every compact interval \(0\le L\le R\), \((\tau,L)\mapsto\psi_\tau(L)\) is jointly continuous, so its supremum over \(L\in[0,R]\) is continuous in \(\tau\). Uniform tail bounds give continuity of \(M_4\) on \([0,\tau_0]\).

(3) For each fixed \(L>0\),

\[
\frac{\partial^2}{\partial\tau^2}\psi_\tau(L)
=B_4(L)L^2\cosh(\tau L)>0,
\]

so \(\tau\mapsto\psi_\tau(L)\) is strictly convex on \([0,1)\). A pointwise supremum of convex functions is convex. For strict convexity, let \(0\le\tau_1<\tau_2<1\) and \(\theta\in(0,1)\), with \(\tau_\theta=(1-\theta)\tau_1+\theta\tau_2\). If \(\tau_\theta>0\), choose a maximizer \(L_0>0\) for \(\tau_\theta\). Then

\[
M_4(\tau_\theta)=\psi_{\tau_\theta}(L_0)
<(1-\theta)\psi_{\tau_1}(L_0)+\theta\psi_{\tau_2}(L_0)
\le(1-\theta)M_4(\tau_1)+\theta M_4(\tau_2).
\]

(The case \(\tau_\theta=0\) is trivial.) This proves strict convexity.

(4) We use the elementary inequality, valid for \(s\ge0\),

\[
\cosh s-1\le\frac{s^2}{2}\cosh s,
\tag{3.6}
\]

which follows by comparing power series:
\(\frac{s^{2n}}{(2n)!}\le \frac{s^2}{2}\frac{s^{2(n-1)}}{(2n-2)!}\) for \(n\ge1\), since \(1\le n(2n-1)\).
Also \(\cosh s\le e^s\), \(B_4(L)\le6e^{-L}\). Hence, for \(0\le\tau\le\frac12\),

\[
\begin{aligned}
\psi_\tau(L)
&\le6e^{-L}\cdot\frac{\tau^2L^2}{2}\cosh(\tau L)\\
&\le3\tau^2L^2e^{-L}e^{\tau L}
\le3\tau^2L^2e^{-L/2}.
\end{aligned}
\]

The maximum of \(L^2e^{-L/2}\) on \([0,\infty)\) occurs at \(L=4\) and equals \(16e^{-2}\); therefore \(M_4(\tau)\le48e^{-2}\tau^2\), proving (3.2). If \(0<\tau\le1/8\), then

\[
h(\tau)\le \frac{48}{e^2}\tau^2-\tau
=\tau\left(\frac{48}{e^2}\tau-1\right)
\le\tau\left(\frac6{e^2}-1\right)<0,
\tag{3.7}
\]

because \(e>2.7\) gives \(e^2>7>6\). This proves (3.3).

(5) Elementary exponential bounds give \(2.7<e<2.8\): for instance,
\[
1+1+\frac12+\frac16+\frac1{24}=2.708\overline3>2.7,
\]
and the tail after \(4!\) is at most
\[
\frac1{5!}\left(1+\frac16+\frac1{6^2}+\cdots\right)=\frac1{100},
\]
so \(e<2.71834<2.8\).

Take \(L=4\), so \(x=e^4<2.8^4=61.4656<62\) and \(x>3\). Since \(B_4(x)=6x/(x+3)^2\) is decreasing for \(x>3\) (its derivative is \(6(3-x)/(x+3)^3\)), we get

\[
B_4(4)>B_4(62)=\frac{6\cdot62}{65^2}=\frac{372}{4225}>0.088.
\]

Also \(e^3>2.7^3=19.683\), hence

\[
\cosh\!\left(\frac34\cdot4\right)-1
=\cosh 3-1
=\frac{e^3+e^{-3}}2-1
>\frac{19.683}{2}-1
=8.8415.
\]

Therefore

\[
\psi_{3/4}(4)>0.088\cdot8.8415>0.77>\frac34,
\]

which proves \(M_4(3/4)>3/4\). \(\square\)

### Lemma 3.2 (existence, uniqueness and sign pattern)

There is a unique \(\tau_4\in(0,1)\) satisfying \(M_4(\tau_4)=\tau_4\). Moreover,

\[
M_4(\tau)<\tau\quad(0<\tau<\tau_4),
\qquad
M_4(\tau_4)=\tau_4,
\qquad
M_4(\tau)>\tau\quad(\tau_4<\tau<1),
\tag{3.8}
\]

and

\[
\frac18<\tau_4<\frac34.
\tag{3.9}
\]

#### Proof

Put \(h(\tau)=M_4(\tau)-\tau\). By Lemma 3.1, \(h\) is continuous and strictly convex on \([0,1)\), with \(h(0)=0\), \(h<0\) on \((0,1/8]\), and \(h(3/4)>0\). The intermediate value theorem gives a zero in \((1/8,3/4)\).

To prove uniqueness, suppose \(0<\tau_1<\tau_2<1\) were two distinct positive zeros of \(h\). Choose \(\delta\in(0,\min\{\tau_1,1/8\})\); then \(h(\delta)<0\). Applying strict convexity at \(\tau_1=(1-\theta)\delta+\theta\tau_2\), where \(\theta=(\tau_1-\delta)/(\tau_2-\delta)\in(0,1)\), gives

\[
h(\tau_1)
<(1-\theta)h(\delta)+\theta h(\tau_2)
=(1-\theta)h(\delta)<0,
\]

a contradiction. Thus there is at most one positive zero. Since \(h<0\) near \(0\) and \(h(3/4)>0\), a zero \(\tau_4\in(1/8,3/4)\) exists and is unique.

Because \(h\) is continuous and has no zero on \((0,\tau_4)\), its sign on that interval is the sign near \(0\), namely negative. Similarly it has no zero on \((\tau_4,1)\), and its sign there is the sign at \(3/4\), namely positive. This proves (3.8). \(\square\)

### 3.1 Endpoint equations and numerical value

At the unique positive maximizer \(L_*(\tau)\) of \(\psi_\tau\) (which is \(>0\)), differentiation gives

\[
\frac{3-e^L}{e^L+3}\bigl(\cosh(\tau L)-1\bigr)
+\tau\sinh(\tau L)=0.
\tag{3.10}
\]

Indeed, \(\partial_L B_4(L)/B_4(L)=(3-e^L)/(e^L+3)\). At the endpoint \(\tau=\tau_4\), equation \(M_4(\tau_4)=\tau_4\) together with (3.10) gives the system

\[
\begin{cases}
\dfrac{6e^L}{(e^L+3)^2}\bigl(\cosh(\tau L)-1\bigr)=\tau,\\[2ex]
\dfrac{3-e^L}{e^L+3}\bigl(\cosh(\tau L)-1\bigr)+\tau\sinh(\tau L)=0.
\end{cases}
\tag{3.11}
\]

Solving (3.11) numerically in the range \(L>\log3\), \(0<\tau<1\) gives

\[
\begin{aligned}
L_*&=3.444943539885933475719517023426\ldots,\\
\tau_4&=0.681094254245895083265576138783\ldots,\\
u_*=e^{L_*}&=31.341513851267012645718920018614\ldots.
\end{aligned}
\tag{3.12}
\]

The decimal values are numerical (checked in `verify.py`); the rigorous analytic statements are existence, uniqueness, and the bracket (3.9).

---

## 4. Maximization of \(Q_\alpha\) on the four-dimensional simplex

Fix \(0<\tau<1\), set \(\alpha=1+\tau\) and \(\beta=1-\tau\), and write

\[
Q_\tau(p):=q_{1+\tau}(p)\,q_{1-\tau}(p),\qquad p\in\Delta_4.
\tag{4.1}
\]

Since both exponents \(1\pm\tau\) are positive, \(Q_\tau\) is continuous on the compact simplex.

### Lemma 4.1 (structure of maximizers)

Let \(p\in\Delta_4\) be a global maximizer of \(Q_\tau\). Then one of the following holds:

1. \(Q_\tau(p)=1\) (this includes vertices and points whose positive coordinates are all equal on their support);
2. \(p\) has exactly two distinct positive values, with multiplicities \(m,k\) satisfying \(m+k\le4\); after multiplying all coordinates by a positive scalar and, if necessary, replacing \((u,m,k)\) by \((1/u,k,m)\), it has the form
   \[
   p=\frac1{mu+k}(u,\ldots,u,1,\ldots,1),
   \tag{4.2}
   \]
   with \(m\) entries equal to \(u\) and \(k\) entries equal to \(1\), and the unordered pair \(\{m,k\}\) is one of
   \[
   \{1,1\},\quad \{1,2\},\quad \{1,3\},\quad \{2,2\}.
   \tag{4.3}
   \]

#### Proof

Let \(S=\{i:p_i>0\}\) and \(d=|S|\). If \(d=1\), then \(p\) is a vertex and \(Q_\tau(p)=1\). If the positive coordinates are all equal, say \(p_i=1/d\) on \(S\), then

\[
q_{1+\tau}(p)=d\,d^{-1-\tau}=d^{-\tau},\qquad
q_{1-\tau}(p)=d\,d^{-1+\tau}=d^{\tau},
\]

so \(Q_\tau(p)=1\).

Otherwise \(d\ge2\) and \(p\) lies in the relative interior of the face determined by \(S\), but not at its symmetric point. Since \(p\) maximizes \(Q_\tau\) on that face, Lagrange multipliers give

\[
\frac{\partial Q_\tau}{\partial p_i}=\lambda,\qquad i\in S.
\]

Since \(Q_\tau=q_{1+\tau}q_{1-\tau}\),

\[
(1+\tau)q_{1-\tau}\,p_i^\tau+(1-\tau)q_{1+\tau}\,p_i^{-\tau}=\lambda.
\tag{4.4}
\]

Put \(y_i:=p_i^\tau>0\). Multiplying (4.4) by \(y_i\) gives

\[
(1+\tau)q_{1-\tau}\,y_i^2-\lambda y_i+(1-\tau)q_{1+\tau}=0.
\tag{4.5}
\]

The coefficients are independent of \(i\); since \(1+\tau>0\) and \(1-\tau>0\), this is a genuine quadratic and has at most two positive roots. Hence the \(p_i\) for \(i\in S\) take at most two distinct values. Because the problem is symmetric and homogeneous, we may scale the two values to \(u\) and \(1\), obtaining (4.2). The relation \(Q_{k,m}(1/u)=Q_{m,k}(u)\) (see (4.6) below) allows us to order \(m\le k\). Since \(m+k=d\le4\), the list (4.3) follows. \(\square\)

### Lemma 4.2 (hyperbolic normal forms on the four branches)

For \(u>0\) define

\[
Q_{m,k}(u):=\frac{(mu^{1+\tau}+k)(mu^{1-\tau}+k)}{(mu+k)^2}.
\tag{4.6}
\]

Then \(Q_{k,m}(1/u)=Q_{m,k}(u)\). The four branches of Lemma 4.1 reduce as follows.

1. For \((m,k)=(1,1)\) or \((2,2)\), with \(L=|\log u|\ge0\),
   \[
   Q_{m,k}(u)=1+B_2(L)\bigl(\cosh(\tau L)-1\bigr),
   \qquad
   B_2(L):=\frac{2e^L}{(e^L+1)^2}.
   \tag{4.7}
   \]
2. For \((m,k)=(1,2)\), with \(L=|\log u|\ge0\), one has
   \[
   Q_{1,2}(u)\le1+B_3(L)\bigl(\cosh(\tau L)-1\bigr),
   \qquad
   B_3(L):=\frac{4e^L}{(e^L+2)^2},
   \tag{4.8}
   \]
   with equality when \(u=e^L\ge1\).
3. For \((m,k)=(1,3)\), similarly with \(L=|\log u|\ge0\),
   \[
   Q_{1,3}(u)\le1+B_4(L)\bigl(\cosh(\tau L)-1\bigr),
   \qquad
   B_4(L)=\frac{6e^L}{(e^L+3)^2},
   \tag{4.9}
   \]
   with equality when \(u=e^L\ge1\).

In (4.8)–(4.9), the inequality for \(u<1\) follows from \(B_n^-(L)\le B_n^+(L)\), where

\[
B_n^+(L):=\frac{2(n-1)e^L}{(e^L+n-1)^2},
\qquad
B_n^-(L):=\frac{2(n-1)e^L}{(1+(n-1)e^L)^2},
\]

because for \(x=e^L\ge1\), \(1+(n-1)x\ge x+n-1\) when \(n\ge2\).

#### Proof

For \((m,k)=(1,n-1)\) and \(u=e^L\ge1\), with \(x=e^L\),

\[
\begin{aligned}
(mu^{1+\tau}+k)(mu^{1-\tau}+k)
&=(e^{(1+\tau)L}+n-1)(e^{(1-\tau)L}+n-1)\\
&=e^{2L}+(n-1)^2+2(n-1)e^L\cosh(\tau L),
\end{aligned}
\]

while

\[
(mu+k)^2=(e^L+n-1)^2=e^{2L}+2(n-1)e^L+(n-1)^2.
\]

Their difference is \(2(n-1)e^L(\cosh(\tau L)-1)\), which gives (4.8) for \(n=3\) and (4.9) for \(n=4\). For \(u=e^{-L}<1\), multiplying numerator and denominator by \(e^{2L}\) replaces \(B_n^+\) by \(B_n^-\). For \((m,k)=(2,2)\),

\[
Q_{2,2}(u)=\frac{(2u^{1+\tau}+2)(2u^{1-\tau}+2)}{(2u+2)^2}
=\frac{(u^{1+\tau}+1)(u^{1-\tau}+1)}{(u+1)^2},
\]

which is the \((1,1)\) expression; the latter is even under \(u\mapsto1/u\), giving (4.7). \(\square\)

### Lemma 4.3 (control of the lower branches)

Let \(0<\tau\le\tau_4\) and \(n\in\{2,3\}\). Then for every \(L\ge0\),

\[
B_n(L)\bigl(\cosh(\tau L)-1\bigr)\le\tau.
\tag{4.10}
\]

#### Proof

Recall \(B_n(L)=2(n-1)e^L/(e^L+n-1)^2\). By AM–GM, \((e^L+n-1)^2\ge4(n-1)e^L\), hence \(B_n(L)\le\frac12\).

If \(0\le L\le1\), then with \(s=\tau L\le1\), inequality (3.6) and \(\cosh s\le\cosh1<2\) give

\[
B_n(L)(\cosh(\tau L)-1)
\le\frac12\cdot\frac{\tau^2L^2}{2}\cosh(\tau L)
\le\frac{\tau^2}{2}<\tau
\quad(0<\tau<1).
\tag{4.11}
\]

(Here \(\cosh1<2\) follows from \(e<2.8\), \(e^{-1}<1\).)

If \(L\ge1\), put \(x=e^L\). Then \(x\ge e>2.7\), so \(x^2>7>6\). Direct comparison gives

\[
B_2(L)\le B_4(L)
\iff \frac{2}{(x+1)^2}\le\frac{6}{(x+3)^2}
\iff (x+3)^2\le3(x+1)^2
\iff x^2\ge3,
\]

and

\[
B_3(L)\le B_4(L)
\iff \frac{4}{(x+2)^2}\le\frac{6}{(x+3)^2}
\iff 2(x+3)^2\le3(x+2)^2
\iff x^2\ge6.
\]

Both hold for \(x\ge e\). Hence

\[
B_n(L)(\cosh(\tau L)-1)
\le B_4(L)(\cosh(\tau L)-1)
\le M_4(\tau).
\tag{4.12}
\]

For \(0<\tau\le\tau_4\), Lemma 3.2 gives \(M_4(\tau)\le\tau\), proving (4.10). \(\square\)

### Proposition 4.4 (simplex inequality in dimension four)

For \(0<\tau<1\),

\[
Q_\tau(p)\le1+\tau\quad\text{for every }p\in\Delta_4
\tag{4.13}
\]

if and only if \(0<\tau\le\tau_4\).

#### Proof

Assume first \(0<\tau\le\tau_4\). Let \(p\) be a global maximizer of \(Q_\tau\) on \(\Delta_4\), which exists by compactness. Apply Lemma 4.1.

- If \(p\) is in case (1), then \(Q_\tau(p)=1<1+\tau\).
- If \(p\) is in case (2), then by Lemma 4.2 it is bounded by \(1+B_n(L)(\cosh(\tau L)-1)\) for some \(n\in\{2,3,4\}\) and \(L\ge0\).

For \(n=4\), this is at most \(1+M_4(\tau)\le1+\tau\) by Lemma 3.2. For \(n=2,3\), it is at most \(1+\tau\) by Lemma 4.3. Hence (4.13) holds for all \(p\in\Delta_4\).

Conversely, if \(\tau_4<\tau<1\), Lemma 3.2 gives \(M_4(\tau)>\tau\). Choose \(L_0>0\) with

\[
B_4(L_0)\bigl(\cosh(\tau L_0)-1\bigr)>\tau
\]

and set \(u_0=e^{L_0}\),

\[
p_0:=\frac1{u_0+3}(u_0,1,1,1)\in\operatorname{int}\Delta_4.
\]

By (4.9) and Lemma 3.2,

\[
Q_\tau(p_0)
=1+B_4(L_0)\bigl(\cosh(\tau L_0)-1\bigr)
>1+\tau,
\]

so (4.13) fails. \(\square\)

---

## 5. Proof of Theorem 0.1

### 5.1 The range \(0<\alpha\le\alpha_4\)

For \(0<\alpha\le1\), concavity was proved in §2.1.

Now let \(1<\alpha\le\alpha_4=1+\tau_4\). Put \(\tau=\alpha-1\in(0,\tau_4]\). Then \(\beta=2-\alpha=1-\tau\in(0,1)\), so all exponents are positive. By Proposition 4.4,

\[
Q_\alpha(p)=q_\alpha(p)\,q_{2-\alpha}(p)\le\alpha
\qquad\text{for every }p\in\Delta_4.
\tag{5.1}
\]

By Lemma 2.1, \(D^2(\log q_\alpha)_p\ge0\) on the tangent space at every interior point \(p\in\operatorname{int}\Delta_4\). Hence \(\log q_\alpha\) is convex on \(\operatorname{int}\Delta_4\), so

\[
S_\alpha^{\mathrm{cl}}(p)=-\frac1{\alpha-1}\log q_\alpha(p)
\]

is concave on the interior. Both \(q_\alpha\) and \(S_\alpha^{\mathrm{cl}}\) are continuous on the closed simplex; approximating any \(p,q\in\Delta_4\) by convex combinations with an interior point and passing to the limit shows that \(S_\alpha^{\mathrm{cl}}\) is concave on all of \(\Delta_4\). By Corollary 1.3, \(S_\alpha\) is concave on \(\mathcal D_4\).

At the endpoint \(\alpha=\alpha_4\), the inequality \(Q_{\alpha_4}(p)\le\alpha_4\) is an equality at the two-value point \(p_*\) of (0.7), where the Hessian is positive semidefinite, not strictly positive; concavity still holds. This completes the proof of concavity for \(0<\alpha\le\alpha_4\).

### 5.2 Failure of concavity for \(\alpha>\alpha_4\)

First let \(\alpha_4<\alpha<2\), so \(\tau=\alpha-1\in(\tau_4,1)\). By Proposition 4.4 there exists \(p_0\in\operatorname{int}\Delta_4\) such that

\[
Q_\alpha(p_0)>\alpha.
\tag{5.2}
\]

Let \(\beta=2-\alpha\) and define \(v\) by (2.4). Lemma 2.1 gives \(\sum_i v_i=0\) and

\[
D^2(\log q_\alpha)_{p_0}(v,v)<0.
\]

Consequently,

\[
\left.\frac{d^2}{ds^2}S_\alpha^{\mathrm{cl}}(p_0+sv)\right|_{s=0}
=
-\frac1{\alpha-1}D^2(\log q_\alpha)_{p_0}(v,v)>0.
\tag{5.3}
\]

Thus \(s\mapsto S_\alpha^{\mathrm{cl}}(p_0+sv)\) is strictly convex near \(s=0\), contradicting concavity. Restricting to diagonal density matrices \(\rho_s=\operatorname{diag}(p_0+sv)\) shows that \(S_\alpha\) is not concave on \(\mathcal D_4\).

For \(\alpha=2\), take the explicit positive vector

\[
p^{(2)}:=\left(\frac{97}{100},\frac1{100},\frac1{100},\frac1{100}\right).
\tag{5.4}
\]

Then

\[
q_2(p^{(2)})
=\frac{97^2+3}{100^2}
=\frac{9412}{10000},
\qquad
q_0(p^{(2)})=4,
\]

and hence

\[
Q_2(p^{(2)})
=4\cdot\frac{9412}{10000}
=\frac{37648}{10000}
=3.7648>2.
\tag{5.5}
\]

Lemma 2.1 (with \(\beta=0\)) again produces a tangent direction with positive second derivative of \(S_2^{\mathrm{cl}}\), so concavity fails at \(\alpha=2\).

Finally, let \(\alpha>2\). Then \(\beta=2-\alpha<0\). For \(0<\varepsilon<\frac13\), put

\[
p^{(\varepsilon)}:=\left(1-3\varepsilon,\varepsilon,\varepsilon,\varepsilon\right)\in\operatorname{int}\Delta_4.
\tag{5.6}
\]

As \(\varepsilon\downarrow0\),

\[
q_\alpha(p^{(\varepsilon)})\longrightarrow1,
\qquad
q_\beta(p^{(\varepsilon)})=(1-3\varepsilon)^\beta+3\varepsilon^\beta\longrightarrow+\infty
\quad(\beta<0).
\]

Hence \(Q_\alpha(p^{(\varepsilon)})>\alpha\) for all sufficiently small \(\varepsilon>0\). Lemma 2.1 then gives a direction with \(D^2(\log q_\alpha)<0\) and hence \(D^2S_\alpha^{\mathrm{cl}}>0\), violating concavity. Thus \(S_\alpha\) is not concave on \(\mathcal D_4\) for every \(\alpha>\alpha_4\).

This completes the proof of Theorem 0.1. \(\square\)

---

## 6. Explicit examples and numerical checks

- At \(\alpha=1.6812>\alpha_4\), the rational four-dimensional probability vector
  \[
  p=\left(\frac{10}{11},\frac1{33},\frac1{33},\frac1{33}\right)
  \]
  satisfies
  \[
  Q_{1.6812}(p)-1.6812=0.0000160026\ldots>0,
  \]
  giving a strict concavity violation along the direction \(v_i=p_i-p_i^{2-\alpha}/q_{2-\alpha}(p)\).
- At \(\alpha=2\), (5.4)–(5.5) gives \(Q_2(p^{(2)})=3.7648>2\).
- At \(\alpha=2.5\), \(p^{(\varepsilon)}\) with \(\varepsilon=10^{-4}\) gives
  \[
  Q_{2.5}(p^{(\varepsilon)})\approx300.77445>2.5.
  \]

These are checked deterministically in `verify.py`.

---

## 7. Scope and limitations

- **Proved:** the exact sharp concavity interval \(0<\alpha\le\alpha_4\) for the Rényi entropy on \(4\times4\) density matrices, with \(\alpha_4=1+\tau_4\), existence and uniqueness of \(\tau_4\), rigorous bracket \(1/8<\tau_4<3/4\), and explicit counterexamples for every \(\alpha>\alpha_4\).
- **Not claimed:** a closed-form expression for \(\tau_4\) (it is the unique root of the scalar equation (0.2)); the sharp threshold for general \(n\times n\) density matrices or for Rényi divergences/data processing; strict concavity or quantitative stability; any literature-priority claim.
- **Numerics:** decimal values in (0.5), (0.7), (3.12) are high-precision numerical solutions of the displayed one-variable equations; the analytic proof itself only uses the rigorous bracket (3.9).
- **Independence:** the proof treats all faces of \(\Delta_4\) directly via Lemma 4.3 and does not rely on the archived \(2\times2\) or \(3\times3\) thresholds.

---

## 8. Deterministic verification

The accompanying script `verify.py` performs exact symbolic checks (Hessian formula, branch identities, comparison identities), high-precision checks of the endpoint system (3.11), bracket and monotonicity checks for \(M_4\), checks of the branch inequalities, and explicit counterexample checks at \(\alpha=1.6812,2,2.5\). Its saved output is `verification_output.txt`, ending with `ALL CHECKS PASSED`.
