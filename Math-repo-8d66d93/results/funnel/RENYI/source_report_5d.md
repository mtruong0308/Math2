# Sharp Rényi-entropy concavity threshold on five-dimensional density matrices, with failure in every dimension $n\ge 5$

**Member:** m5 (swarm `smy57rz97`), direction `d6`.  
**Status:** complete self-contained theorem, rigorous one-variable threshold characterization with explicit rational bracket, analytic proof, and deterministic numerical verification (`verify.py`, `verify_output.txt`). No literature-priority claim is made.

---

## 0. Main result

Let
\[
\mathcal D_5:=\bigl\{\rho\in M_5(\mathbb C):\rho=\rho^*,\ \rho\ge0,\ \operatorname{Tr}\rho=1\bigr\}
\]
be the convex set of five-dimensional density matrices. For $\alpha>0$, $\alpha\ne1$, the Rényi entropy is
\[
S_\alpha(\rho):=\frac{1}{1-\alpha}\log\operatorname{Tr}(\rho^\alpha),
\]
where $\rho^\alpha$ is defined by the spectral theorem and $0^\alpha:=0$ for $\alpha>0$. At $\alpha=1$,
\[
S_1(\rho):=-\operatorname{Tr}(\rho\log\rho),\qquad 0\log0:=0.
\]

For $L\ge0$ define
\[
B_5(L):=\frac{8e^L}{(e^L+4)^2},
\qquad
M_5(\tau):=\sup_{L\ge0}B_5(L)\bigl(\cosh(\tau L)-1\bigr)
\quad(0\le\tau<1).
\tag{0.1}
\]
There is a unique constant $\tau_5\in(0,1)$ such that
\[
M_5(\tau_5)=\tau_5,
\tag{0.2}
\]
and we write
\[
\alpha_5:=1+\tau_5.
\tag{0.3}
\]

**Theorem 0.1 (sharp concavity threshold on $\mathcal D_5$).**
1. For every $0<\alpha\le\alpha_5$, $S_\alpha$ is concave on $\mathcal D_5$. The endpoint $\alpha=\alpha_5$ is included.
2. For every $\alpha>\alpha_5$, $S_\alpha$ is not concave on $\mathcal D_5$; already diagonal five-dimensional states suffice.
3. A rigorous elementary bracket is
   \[
   \frac1{10}<\tau_5<\frac58,
   \qquad
   \frac{11}{10}<\alpha_5<\frac{13}{8}<2.
   \tag{0.4}
   \]
   Numerically,
   \[
   \begin{aligned}
   \tau_5&=0.5970256624344423580212516515797624088697\ldots,\\
   \alpha_5&=1.5970256624344423580212516515797624088697\ldots.
   \end{aligned}
   \tag{0.5}
   \]
   The maximum in (0.1) at $\tau=\tau_5$ is attained at
   \[
   L_*=3.4401554438795054533550030791769917317737\ldots,
   \qquad
   u_*=e^{L_*}=31.191806366878753473810548794954567449655\ldots,
   \tag{0.6}
   \]
   with equality vector
   \[
   p_*=\left(\frac{u_*}{u_*+4},\frac1{u_*+4},\frac1{u_*+4},\frac1{u_*+4},\frac1{u_*+4}\right)
   \approx(0.88633717865,\ 0.02841570534,\ \ldots).
   \tag{0.7}
   \]
   At this point $Q_{\alpha_5}(p_*)=\alpha_5$, where $Q_\alpha(p):=q_\alpha(p)q_{2-\alpha}(p)$ and $q_\gamma(p):=\sum_i p_i^\gamma$.
4. **All dimensions $n\ge5$.** For every $n\ge5$ and every $\alpha>\alpha_5$, $S_\alpha$ is not concave on the set $\mathcal D_n$ of $n\times n$ density matrices (pad the five-dimensional diagonal counterexample with zeros). Concavity for $0<\alpha\le1$ holds on $\mathcal D_n$ for every $n$. Defining
   \[
   \alpha_n^\#:=\sup\{\alpha>0: S_\alpha\text{ is concave on }\mathcal D_n\},
   \]
   this proves
   \[
   1\le\alpha_n^\#\le\alpha_5<2\qquad(n\ge5),
   \tag{0.8}
   \]
   with equality $\alpha_5^\#=\alpha_5$ by Parts (1)–(2). (The exact value of $\alpha_n^\#$ for $n\ge6$, and even whether the set of concave orders above $1$ is an interval there, are not claimed here.)

5. Explicit violations above $\alpha_5$:
   - at $\alpha=\frac53$ (which is $>\frac{13}{8}>\alpha_5$ by (0.4)), the rational diagonal state with probability vector
     \[
     p=\left(\frac89,\frac1{36},\frac1{36},\frac1{36},\frac1{36}\right)
     \tag{0.9}
     \]
     satisfies
     \[
     Q_{5/3}(p)=1.80776108\ldots>\frac53;
     \]
     this is certified with rational interval bounds on cube roots in `verify.py`;
   - at $\alpha=2$, the rational vector
     \[
     p^{(2)}=\left(\frac{21}{25},\frac1{25},\frac1{25},\frac1{25},\frac1{25}\right)
     \tag{0.10}
     \]
     gives exactly
     \[
     Q_2(p^{(2)})=5\cdot\frac{445}{625}=\frac{89}{25}=3.56>2.
     \]

The proof occupies §§1–5. It generalizes the method of the archived two-, three- and four-dimensional reports to dimension five, but is written self-containedly and does not import any of their theorem statements as logical inputs. The new point in dimension five is the presence of the additional two-value branch $(2,3)$, which is controlled by an elementary comparison inequality (Lemma 4.3).

---

## 1. Quantum–classical reduction in dimension five

Let
\[
\Delta_5:=\Bigl\{p=(p_1,\dots,p_5)\in\mathbb R^5:\ p_i\ge0,\ \sum_{i=1}^5p_i=1\Bigr\}.
\]
For $\gamma>0$ put $q_\gamma(p):=\sum_{i=1}^5p_i^\gamma$, and define the classical Rényi entropy
\[
S_\alpha^{\mathrm{cl}}(p):=\frac{1}{1-\alpha}\log q_\alpha(p)
\quad(\alpha>0,\ \alpha\ne1),
\qquad
S_1^{\mathrm{cl}}(p):=-\sum_{i=1}^5p_i\log p_i.
\tag{1.1}
\]
For a Hermitian $5\times5$ matrix $A$, let $\lambda^\downarrow(A)\in\mathbb R^5$ be its eigenvalues arranged in nonincreasing order.

### Lemma 1.1 (Ky Fan majorization of convex mixtures)

If $A,B$ are Hermitian $5\times5$ matrices and $t\in[0,1]$, then
\[
\lambda^\downarrow\bigl((1-t)A+tB\bigr)
\prec
(1-t)\lambda^\downarrow(A)+t\,\lambda^\downarrow(B),
\tag{1.2}
\]
where majorization $x\prec y$ for vectors of equal total sum means
\[
\sum_{i=1}^k x_i^\downarrow\le\sum_{i=1}^k y_i^\downarrow
\qquad(k=1,2,3,4),
\tag{1.3}
\]
with $x^\downarrow$ the nonincreasing rearrangement.

#### Proof

For Hermitian $A$ and $k\in\{1,\dots,5\}$, the Ky Fan maximum principle says
\[
\sum_{i=1}^k\lambda_i^\downarrow(A)
=
\max_{\substack{P=P^*=P^2\\ \operatorname{rank}P=k}}\operatorname{Tr}(PA).
\tag{1.4}
\]
Indeed, the spectral projection onto the span of the $k$ largest eigenvectors attains the maximum, while von Neumann's trace inequality gives $\operatorname{Tr}(PA)\le\sum_{i=1}^k\lambda_i^\downarrow(A)$ for every rank-$k$ orthogonal projection $P$. For $A_t:=(1-t)A+tB$ and any rank-$k$ projection $P$,
\[
\operatorname{Tr}(PA_t)
=(1-t)\operatorname{Tr}(PA)+t\operatorname{Tr}(PB)
\le(1-t)\sum_{i=1}^k\lambda_i^\downarrow(A)
+t\sum_{i=1}^k\lambda_i^\downarrow(B).
\]
Taking the maximum over $P$ gives the weak majorization inequalities, and the total traces are equal. $\square$

### Lemma 1.2 (Schur-concavity)

For every $\alpha>0$, the classical Rényi entropy $S_\alpha^{\mathrm{cl}}$ is symmetric and Schur-concave on $\Delta_5$: if $p\prec q$, then
\[
S_\alpha^{\mathrm{cl}}(p)\ge S_\alpha^{\mathrm{cl}}(q).
\tag{1.5}
\]
Consequently, for density matrices $\rho,\sigma$,
\[
\lambda(\rho)\prec\lambda(\sigma)
\quad\Longrightarrow\quad
S_\alpha(\rho)\ge S_\alpha(\sigma).
\tag{1.6}
\]

#### Proof

By the Hardy–Littlewood–Pólya theorem, $p\prec q$ implies $p=Dq$ for a doubly stochastic matrix $D$. If $\varphi$ is convex on $[0,\infty)$, Jensen's inequality gives
\[
\sum_i\varphi(p_i)
=\sum_i\varphi\!\left(\sum_jD_{ij}q_j\right)
\le\sum_{i,j}D_{ij}\varphi(q_j)
=\sum_j\varphi(q_j).
\tag{1.7}
\]
For $\alpha>1$, $x^\alpha$ is convex, so $q_\alpha(p)\le q_\alpha(q)$; since $1-\alpha<0$, applying $\log$ and dividing by $1-\alpha$ gives (1.5). For $0<\alpha<1$, $x^\alpha$ is concave, so $q_\alpha(p)\ge q_\alpha(q)$; now $1-\alpha>0$, and (1.5) follows. For $\alpha=1$, convexity of $x\log x$ gives $-\sum p_i\log p_i\ge-\sum q_i\log q_i$. Since $S_\alpha(\rho)=S_\alpha^{\mathrm{cl}}(\lambda(\rho))$, (1.6) follows. $\square$

### Corollary 1.3 (quantum–classical equivalence in dimension five)

For every fixed $\alpha>0$, the following are equivalent:
1. $S_\alpha$ is concave on $\mathcal D_5$;
2. $S_\alpha^{\mathrm{cl}}$ is concave on $\Delta_5$.

#### Proof

(1)$\Rightarrow$(2) by restriction to diagonal density matrices. Conversely, assume (2). Let $\rho,\sigma\in\mathcal D_5$, $t\in[0,1]$, and $\rho_t=(1-t)\rho+t\sigma$. By Lemma 1.1,
\[
\lambda^\downarrow(\rho_t)\prec w:=(1-t)\lambda^\downarrow(\rho)+t\,\lambda^\downarrow(\sigma).
\]
By Lemma 1.2 and symmetry of $S_\alpha^{\mathrm{cl}}$,
\[
\begin{aligned}
S_\alpha(\rho_t)
&=S_\alpha^{\mathrm{cl}}\bigl(\lambda^\downarrow(\rho_t)\bigr)
\ge S_\alpha^{\mathrm{cl}}(w)\\
&\ge(1-t)S_\alpha^{\mathrm{cl}}\bigl(\lambda^\downarrow(\rho)\bigr)
+tS_\alpha^{\mathrm{cl}}\bigl(\lambda^\downarrow(\sigma)\bigr),
\end{aligned}
\]
where the last inequality is coordinatewise concavity of $S_\alpha^{\mathrm{cl}}$. This is concavity of $S_\alpha$ on $\mathcal D_5$. $\square$

We work on $\Delta_5$ from now on.

---

## 2. Concavity for $0<\alpha\le1$ and the Hessian criterion

### 2.1 The range $0<\alpha\le1$

If $0<\alpha<1$, then $x\mapsto x^\alpha$ is concave on $[0,\infty)$, so for $p,q\in\Delta_5$ and $t\in[0,1]$,
\[
q_\alpha\bigl((1-t)p+tq\bigr)\ge(1-t)q_\alpha(p)+tq_\alpha(q).
\]
Because $q_\alpha>0$ on $\Delta_5$ and $\log$ is increasing and concave,
\[
\log q_\alpha\bigl((1-t)p+tq\bigr)
\ge\log\bigl((1-t)q_\alpha(p)+tq_\alpha(q)\bigr)
\ge(1-t)\log q_\alpha(p)+t\log q_\alpha(q).
\]
Since $1/(1-\alpha)>0$, $S_\alpha^{\mathrm{cl}}$ is concave on $\Delta_5$. At $\alpha=1$, the function $-x\log x$ is concave, so $S_1^{\mathrm{cl}}$ is concave. Corollary 1.3 gives concavity of $S_\alpha$ on $\mathcal D_5$ for every $0<\alpha\le1$.

### 2.2 Exact Hessian criterion for $\alpha>1$

Fix $\alpha>1$, let $p$ be in the interior of $\Delta_5$ (so $p_i>0$), and set
\[
f(p):=\log q_\alpha(p),\qquad \beta:=2-\alpha,\qquad q_\beta(p):=\sum_{i=1}^5p_i^\beta.
\]
Even when $\beta\le0$, $q_\beta$ is finite and positive on $\operatorname{int}\Delta_5$. Since
\[
S_\alpha^{\mathrm{cl}}(p)=-\frac1{\alpha-1}f(p)
\]
and $\alpha-1>0$, $S_\alpha^{\mathrm{cl}}$ is locally concave at $p$ precisely when $f$ is locally convex there.

### Lemma 2.1 (five-dimensional Hessian criterion)

Let $\alpha>1$, $p\in\operatorname{int}\Delta_5$, and $v\in\mathbb R^5$ with $\sum_{i=1}^5v_i=0$. Then
\[
D^2f_p(v,v)
=
\frac{\alpha(\alpha-1)}{q_\alpha(p)}\sum_{i=1}^5p_i^{\alpha-2}v_i^2
-\frac{\alpha^2}{q_\alpha(p)^2}
\left(\sum_{i=1}^5p_i^{\alpha-1}v_i\right)^2.
\tag{2.1}
\]
Moreover,
\[
D^2f_p(v,v)\ge0\quad\text{for all }v\text{ with }\sum_i v_i=0
\quad\Longleftrightarrow\quad
Q_\alpha(p):=q_\alpha(p)\,q_\beta(p)\le\alpha.
\tag{2.2}
\]
In fact,
\[
\min_{\substack{v\ne0\\ \sum_iv_i=0}}
\frac{D^2f_p(v,v)}{\sum_{i=1}^5p_i^{\alpha-2}v_i^2}
=
\frac{\alpha}{q_\alpha(p)^2q_\beta(p)}
\bigl(\alpha-q_\alpha(p)q_\beta(p)\bigr).
\tag{2.3}
\]
If $Q_\alpha(p)>\alpha$, an explicit negative direction is
\[
v_i:=p_i-\frac{p_i^\beta}{q_\beta(p)},\qquad i=1,\dots,5,
\tag{2.4}
\]
for which $\sum_i v_i=0$ and
\[
D^2f_p(v,v)
=
\frac{\alpha}{q_\alpha(p)^2q_\beta(p)}
\left(q_\alpha(p)-\frac1{q_\beta(p)}\right)
\bigl(\alpha-Q_\alpha(p)\bigr)<0.
\tag{2.5}
\]

#### Proof

Differentiating $f=\log q_\alpha$ gives
\[
\partial_i f=\frac{\alpha p_i^{\alpha-1}}{q_\alpha},
\qquad
\partial_{ij}f
=\frac{\alpha(\alpha-1)\delta_{ij}p_i^{\alpha-2}}{q_\alpha}
-\frac{\alpha^2p_i^{\alpha-1}p_j^{\alpha-1}}{q_\alpha^2},
\]
which yields (2.1).

Set
\[
g_i:=p_i^{(\alpha-2)/2}v_i,\qquad c_i:=p_i^{\alpha/2},\qquad d_i:=p_i^{\beta/2}.
\]
Then $\sum_i p_i^{\alpha-2}v_i^2=\|g\|^2$, the constraint $\sum_i v_i=0$ becomes $g\cdot d=0$, and
\[
\sum_i p_i^{\alpha-1}v_i=\sum_i c_ig_i=c\cdot g.
\]
Also
\[
\|c\|^2=q_\alpha,\qquad \|d\|^2=q_\beta,\qquad
c\cdot d=\sum_i p_i^{(\alpha+\beta)/2}=\sum_i p_i=1.
\tag{2.6}
\]
By orthogonal projection in $\mathbb R^5$,
\[
\max_{\substack{g\ne0\\ g\cdot d=0}}\frac{(c\cdot g)^2}{\|g\|^2}
=\|c\|^2-\frac{(c\cdot d)^2}{\|d\|^2}
=q_\alpha-\frac1{q_\beta}.
\tag{2.7}
\]
Substituting into (2.1) gives (2.3), and since $q_\alpha,q_\beta>0$, the minimum is nonnegative exactly when $Q_\alpha\le\alpha$. This proves (2.2).

For $v$ in (2.4), $\sum_i v_i=1-q_\beta/q_\beta=0$. The associated vector is $g=c-d/q_\beta$, which satisfies $g\cdot d=1-\|d\|^2/q_\beta=0$ and $\|g\|^2=q_\alpha-1/q_\beta=c\cdot g$; substitution gives (2.5). If $Q_\alpha> \alpha>1$, Cauchy–Schwarz gives $q_\alpha\ge1/q_\beta$, with equality only if $c$ and $d$ are proportional, i.e. $p_i^{\alpha-\beta}=p_i^2$ is independent of $i$, so all $p_i$ are equal and $Q_\alpha=1<\alpha$; hence $q_\alpha-1/q_\beta>0$ and $D^2f_p(v,v)<0$. $\square$

For later use we record the standard consequence: if $1<\alpha<2$ and $Q_\alpha(p)\le\alpha$ for every $p\in\operatorname{int}\Delta_5$, then $f$ is convex on $\operatorname{int}\Delta_5$ (every one-variable restriction along a line segment has nonnegative second derivative), hence $S_\alpha^{\mathrm{cl}}$ is concave on the interior and, by continuity of $q_\alpha$, on the closed simplex $\Delta_5$.

---

## 3. The one-variable threshold constant $\tau_5$

Recall
\[
\psi_\tau(L):=B_5(L)\bigl(\cosh(\tau L)-1\bigr)
=\frac{8e^L}{(e^L+4)^2}\bigl(\cosh(\tau L)-1\bigr),
\qquad L\ge0,\quad 0\le\tau<1.
\tag{3.1}
\]

### Lemma 3.1 (elementary properties of $M_5$)

1. For every $0\le\tau<1$, the supremum in (0.1) is attained, and $M_5(0)=0$.
2. $M_5$ is continuous on $[0,\tau_0]$ for every $0<\tau_0<1$.
3. $M_5$ is strictly convex on $[0,1)$.
4. For $0\le\tau\le\frac12$,
   \[
   M_5(\tau)\le \frac{64}{e^2}\tau^2.
   \tag{3.2}
   \]
   Consequently, with $h(\tau):=M_5(\tau)-\tau$,
   \[
   h(\tau)<0\qquad(0<\tau\le\tfrac1{10}).
   \tag{3.3}
   \]
5. At $\tau=\frac58$ and $L=\frac72$,
   \[
   \psi_{5/8}\!\left(\frac72\right)>\frac58,
   \qquad\text{hence}\qquad
   M_5\!\left(\frac58\right)>\frac58.
   \tag{3.4}
   \]

#### Proof

(1) For fixed $0\le\tau<1$, $\psi_\tau$ is continuous on $[0,\infty)$ and, as $L\to\infty$,
\[
B_5(L)\sim8e^{-L},\qquad
\cosh(\tau L)-1\sim\frac12e^{\tau L},
\]
so $\psi_\tau(L)\sim4e^{-(1-\tau)L}\to0$. Since $\psi_\tau(0)=0$, a maximum is attained. For $\tau=0$, $\psi_0\equiv0$.

(2) Fix $0<\tau_0<1$. For $L\ge0$ and $0\le\tau\le\tau_0$,
\[
0\le\psi_\tau(L)\le B_5(L)\bigl(\cosh(\tau_0 L)-1\bigr)
\le 8e^{-L}e^{\tau_0 L}=8e^{-(1-\tau_0)L},
\]
which tends to $0$ uniformly in $\tau\in[0,\tau_0]$. On every compact interval $0\le L\le R$, $(\tau,L)\mapsto\psi_\tau(L)$ is jointly continuous, so its supremum over $L\in[0,R]$ is continuous in $\tau$. Uniform tails give continuity of $M_5$ on $[0,\tau_0]$.

(3) For each fixed $L>0$,
\[
\frac{\partial^2}{\partial\tau^2}\psi_\tau(L)
=B_5(L)L^2\cosh(\tau L)>0,
\]
so $\tau\mapsto\psi_\tau(L)$ is strictly convex on $[0,1)$. A pointwise supremum of convex functions is convex. For strict convexity, let $0\le\tau_1<\tau_2<1$ and $\theta\in(0,1)$, with $\tau_\theta=(1-\theta)\tau_1+\theta\tau_2$. If $\tau_\theta>0$, choose a maximizer $L_0>0$ for $\tau_\theta$ (it cannot be $0$ because $M_5(\tau_\theta)>0$). Then
\[
M_5(\tau_\theta)=\psi_{\tau_\theta}(L_0)
<(1-\theta)\psi_{\tau_1}(L_0)+\theta\psi_{\tau_2}(L_0)
\le(1-\theta)M_5(\tau_1)+\theta M_5(\tau_2).
\]
The case $\tau_\theta=0$ is trivial. This proves strict convexity.

(4) We use the elementary inequality, valid for $s\ge0$,
\[
\cosh s-1\le\frac{s^2}{2}\cosh s,
\tag{3.5}
\]
proved by comparing power series: $(s^2/2)\cosh s=\sum_{n\ge1}s^{2n}/(2(2n-2)!)$, and $(2n)!\ge2(2n-2)!$ for $n\ge1$. Also $B_5(L)\le8e^{-L}$ because $(e^L+4)^2\ge e^{2L}$, and $\cosh(\tau L)\le e^{\tau L}$. Hence, for $0\le\tau\le\frac12$,
\[
\psi_\tau(L)
\le8e^{-L}\cdot\frac{\tau^2L^2}{2}\cosh(\tau L)
\le4\tau^2L^2e^{-(1-\tau)L}
\le4\tau^2L^2e^{-L/2}.
\]
The maximum of $L^2e^{-L/2}$ on $[0,\infty)$ occurs at $L=4$ and equals $16e^{-2}$; therefore $M_5(\tau)\le64e^{-2}\tau^2$, proving (3.2). For $0<\tau\le1/10$,
\[
h(\tau)\le\frac{64}{e^2}\tau^2-\tau
=\tau\left(\frac{64}{e^2}\tau-1\right)
\le\tau\left(\frac{6.4}{e^2}-1\right)<0,
\]
because $e>2.7$ gives $e^2>7.29>6.4$. This proves (3.3).

(5) We use the elementary bounds $2.7<e<2.72$ and $1.64<\sqrt e<1.65$ (indeed $1.64^2=2.6896<2.7<e$ and $1.65^2=2.7225>2.72>e$). Put $x=e^{7/2}=e^3\sqrt e$. Then
\[
2.7^3\cdot1.64=32.28012<x<2.72^3\cdot1.65=33.20402<34,
\]
so $32<x<34$. The function $x\mapsto8x/(x+4)^2$ is decreasing for $x>4$ (its derivative is $8(4-x)/(x+4)^3$), hence
\[
B_5\!\left(\frac72\right)=\frac{8x}{(x+4)^2}
>\frac{8\cdot34}{38^2}=\frac{68}{361}>0.188.
\tag{3.6}
\]
Next, $\tau L=\frac58\cdot\frac72=\frac{35}{16}=2+\frac3{16}$. Using $e^2>2.7^2=7.29$ and $e^t>1+t+t^2/2$ for $t>0$,
\[
e^{35/16}>7.29\left(1+\frac3{16}+\frac{9}{512}\right)
=7.29\cdot\frac{617}{512}>8.78.
\]
Therefore
\[
\cosh\!\left(\frac{35}{16}\right)-1
=\frac{e^{35/16}+e^{-35/16}}2-1
>\frac{8.78}{2}-1=3.39.
\tag{3.7}
\]
Combining (3.6) and (3.7),
\[
\psi_{5/8}\!\left(\frac72\right)
>\frac{68}{361}\cdot3.39
=\frac{230.52}{361}>0.638>\frac58,
\]
proving (3.4). $\square$

### Lemma 3.2 (existence, uniqueness and sign pattern of $\tau_5$)

There is a unique $\tau_5\in(0,1)$ satisfying $M_5(\tau_5)=\tau_5$. Moreover,
\[
M_5(\tau)<\tau\quad(0<\tau<\tau_5),\qquad
M_5(\tau_5)=\tau_5,\qquad
M_5(\tau)>\tau\quad(\tau_5<\tau<1),
\tag{3.8}
\]
and
\[
\frac1{10}<\tau_5<\frac58.
\tag{3.9}
\]

#### Proof

Put $h(\tau)=M_5(\tau)-\tau$. By Lemma 3.1, $h$ is continuous and strictly convex on $[0,1)$, with $h(0)=0$, $h<0$ on $(0,1/10]$, and $h(5/8)>0$. The intermediate value theorem gives a zero in $(1/10,5/8)$.

To prove uniqueness, suppose $0<\tau_1<\tau_2<1$ were two distinct positive zeros of $h$. Choose $\delta\in(0,\min\{\tau_1,1/10\})$; then $h(\delta)<0$. Applying strict convexity at $\tau_1=(1-\theta)\delta+\theta\tau_2$, where $\theta=(\tau_1-\delta)/(\tau_2-\delta)\in(0,1)$, gives
\[
h(\tau_1)<(1-\theta)h(\delta)+\theta h(\tau_2)=(1-\theta)h(\delta)<0,
\]
a contradiction. Thus there is at most one positive zero. The zero $\tau_5\in(1/10,5/8)$ therefore exists and is unique.

Because $h$ is continuous and has no zero on $(0,\tau_5)$, its sign there is the sign near $0$, namely negative. It has no zero on $(\tau_5,1)$; its sign on $(\tau_5,5/8)$ is positive, and for $\tau\in[5/8,1)$, convexity of $h$ at $\tau>5/8$ gives
\[
\frac{h(\tau)-h(5/8)}{\tau-5/8}
\ge\frac{h(5/8)-h(\tau_5)}{5/8-\tau_5}>0,
\]
so $h(\tau)>h(5/8)>0$. This proves (3.8). $\square$

### 3.1 Endpoint equations and numerical value

At a positive maximizer $L_*>0$ of $L\mapsto\psi_\tau(L)$, differentiation gives
\[
\frac{4-e^L}{e^L+4}\bigl(\cosh(\tau L)-1\bigr)
+\tau\sinh(\tau L)=0,
\tag{3.10}
\]
because $\partial_L B_5(L)/B_5(L)=1-2e^L/(e^L+4)=(4-e^L)/(e^L+4)$. At $\tau=\tau_5$, coupled with $M_5(\tau_5)=\tau_5$, the pair $(L_*,\tau_5)$ solves
\[
\begin{cases}
\dfrac{8e^L}{(e^L+4)^2}\bigl(\cosh(\tau L)-1\bigr)=\tau,\\[2ex]
\dfrac{4-e^L}{e^L+4}\bigl(\cosh(\tau L)-1\bigr)+\tau\sinh(\tau L)=0,
\end{cases}
\tag{3.11}
\]
with $L_*>\log4$, $0<\tau<1$. Numerically this gives the values in (0.5)–(0.7). The rigorous statements of the proof only use the bracket (3.9); the decimals are checked independently in `verify.py`.

---

## 4. Maximization of $Q_\alpha$ on the five-dimensional simplex

Fix $0<\tau<1$, set $\alpha=1+\tau$ and $\beta=1-\tau$, and write
\[
Q_\tau(p):=q_{1+\tau}(p)\,q_{1-\tau}(p),\qquad p\in\Delta_5.
\tag{4.1}
\]
Since both exponents are positive, $Q_\tau$ is continuous on the compact simplex.

### Lemma 4.1 (structure of maximizers)

Let $p\in\Delta_5$ be a global maximizer of $Q_\tau$. Then one of the following holds:
1. $Q_\tau(p)=1$ (this includes vertices and points whose positive coordinates are all equal on their support);
2. $p$ has exactly two distinct positive values. After multiplying all coordinates by a positive scalar and choosing the larger value as $u>1$, it has the form
   \[
   p=\frac1{mu+k}(u,\ldots,u,1,\ldots,1)
   \tag{4.2}
   \]
   with $m$ entries equal to $u$ and $k$ entries equal to $1$, where $m,k\ge1$, $m+k\le5$. Replacing $(m,k,u)$ by $(k,m,1/u)$ leaves the value unchanged; after this replacement we may, and do, assume $m\le k$, so the unordered pairs $\{m,k\}$ are
   \[
   \{1,1\},\quad\{1,2\},\quad\{2,2\},\quad\{1,3\},\quad\{2,3\},\quad\{1,4\}.
   \tag{4.3}
   \]

#### Proof

Let $S=\{i:p_i>0\}$ and $d=|S|$. If $d=1$, then $p$ is a vertex and $Q_\tau(p)=1$. If the positive coordinates are all equal, say $p_i=1/d$ on $S$, then
\[
q_{1+\tau}(p)=d^{- \tau},\qquad q_{1-\tau}(p)=d^{\tau},\qquad Q_\tau(p)=1.
\]
Otherwise $d\ge2$ and $p$ lies in the relative interior of the face determined by $S$, but not at its symmetric point. Since $p$ maximizes $Q_\tau$ on that face, Lagrange multipliers give
\[
\frac{\partial Q_\tau}{\partial p_i}=\lambda,\qquad i\in S.
\]
Since $Q_\tau=q_{1+\tau}q_{1-\tau}$,
\[
(1+\tau)q_{1-\tau}\,p_i^\tau+(1-\tau)q_{1+\tau}\,p_i^{-\tau}=\lambda.
\tag{4.4}
\]
Put $y_i:=p_i^\tau>0$ and multiply (4.4) by $y_i$:
\[
(1+\tau)q_{1-\tau}\,y_i^2-\lambda y_i+(1-\tau)q_{1+\tau}=0.
\tag{4.5}
\]
The coefficients are independent of $i$, and $1\pm\tau>0$, so this is a genuine quadratic with at most two positive roots. Hence the $p_i$ for $i\in S$ take at most two distinct values. Scaling the values to $u>1$ and $1$ gives (4.2). The relation
\[
Q_{k,m}(1/u)=Q_{m,k}(u)
\tag{4.6}
\]
follows from homogeneity (explicitly, $Q_{m,k}(u)=(mu^{1+\tau}+k)(mu^{1-\tau}+k)/(mu+k)^2$ and scaling numerator and denominator by $u^{-2}$ swaps $m,k$ and $u,1/u$). Hence the value only depends on the unordered pair $\{m,k\}$, and since $m+k\le5$, the list (4.3) follows. $\square$

### Lemma 4.2 (hyperbolic normal forms on the six branches)

For $u>0$ and integers $m,k\ge1$, define
\[
Q_{m,k}(u):=\frac{(mu^{1+\tau}+k)(mu^{1-\tau}+k)}{(mu+k)^2}.
\tag{4.7}
\]
For $u=e^L\ge1$, one has the identity
\[
Q_{m,k}(e^L)
=1+B_{m,k}(L)\bigl(\cosh(\tau L)-1\bigr),
\qquad
B_{m,k}(L):=\frac{2mk\,e^L}{(m e^L+k)^2}.
\tag{4.8}
\]
In particular, for the main branch $(m,k)=(1,4)$,
\[
B_{1,4}(L)=\frac{8e^L}{(e^L+4)^2}=B_5(L).
\tag{4.9}
\]
The other five canonical branches are
\[
\begin{array}{c|c}
(m,k)&B_{m,k}(L)\\ \hline
(1,1),(2,2)&\dfrac{2e^L}{(e^L+1)^2}\\[2ex]
(1,2)&\dfrac{4e^L}{(e^L+2)^2}\\[2ex]
(1,3)&\dfrac{6e^L}{(e^L+3)^2}\\[2ex]
(2,3)&\dfrac{12e^L}{(2e^L+3)^2}.
\end{array}
\tag{4.10}
\]
If $m>k$ and $u>1$, then
\[
Q_{m,k}(u)\le Q_{k,m}(u),
\tag{4.11}
\]
so it is enough to bound the canonical pairs with $m\le k$.

#### Proof

Expanding
\[
(mu^{1+\tau}+k)(mu^{1-\tau}+k)
=m^2u^2+k^2+mk\,u(u^\tau+u^{-\tau})
=m^2u^2+k^2+2mk\,u\cosh(\tau L),
\]
and subtracting $(mu+k)^2=m^2u^2+2mk\,u+k^2$, gives (4.8). If $m>k$ and $u>1$, then $(mu+k)^2-(ku+m)^2=(m-k)(u-1)(m u+m+k u+k)?$ more simply $mu+k>ku+m$, so $B_{m,k}(u)<B_{k,m}(u)$, whence (4.11). $\square$

### Lemma 4.3 (control of the five non-main branches)

Let $0<\tau\le\tau_5$. For every one of the five canonical pairs $(m,k)$ in (4.10) and every $L\ge0$,
\[
B_{m,k}(L)\bigl(\cosh(\tau L)-1\bigr)\le\tau.
\tag{4.12}
\]

#### Proof

We use the elementary inequality, valid for $0\le x\le\frac32$,
\[
\cosh x-1\le x.
\tag{4.13}
\]
To verify it, set $\varphi(x)=(\cosh x-1)/x$ for $x>0$. Its derivative has numerator $x\sinh x-\cosh x+1$, whose derivative is $x\cosh x>0$ and which vanishes at $0$; hence $\varphi$ is increasing. Thus it suffices to check $\cosh(3/2)-1\le3/2$, i.e. $\cosh(3/2)\le5/2$. Using $2.7<e<2.72$, $1.64<\sqrt e<1.65$ and $e^{-3/2}<1/4$ (as $e^{3/2}>2.7\cdot1.64>4$), we get
\[
\cosh\frac32=\frac{e^{3/2}+e^{-3/2}}2
<\frac{2.72\cdot1.65+1/4}{2}
=\frac{4.488+0.25}{2}
=2.369<2.5.
\]
This proves (4.13).

**Case $0\le L\le2$.** For all $m,k\ge1$,
\[
(m e^L+k)^2\ge4mk\,e^L
\]
by AM–GM, so $0\le B_{m,k}(L)\le\frac12$. With $x=\tau L<\frac58\cdot2=\frac54<\frac32$ (because $\tau\le\tau_5<\frac58$), (4.13) gives
\[
B_{m,k}(L)\bigl(\cosh(\tau L)-1\bigr)
\le\frac12(\cosh x-1)
\le\frac{x}{2}
=\frac{\tau L}{2}\le\tau.
\tag{4.14}
\]

**Case $L\ge2$.** Put $u=e^L$, so $u\ge e^2>2.7^2>7$, hence $u^2>49>12$. We compare each branch in (4.10) with $B_5(L)=8u/(u+4)^2$:
\[
\begin{aligned}
\frac{2u}{(u+1)^2}\le\frac{8u}{(u+4)^2}
&\iff (u+4)^2\le4(u+1)^2
\iff u^2\ge4,\\
\frac{4u}{(u+2)^2}\le\frac{8u}{(u+4)^2}
&\iff (u+4)^2\le2(u+2)^2
\iff u^2\ge8,\\
\frac{6u}{(u+3)^2}\le\frac{8u}{(u+4)^2}
&\iff 3(u+4)^2\le4(u+3)^2
\iff u^2\ge12,\\
\frac{12u}{(2u+3)^2}\le\frac{8u}{(u+4)^2}
&\iff 3(u+4)^2\le2(2u+3)^2
\iff u^2\ge6.
\end{aligned}
\tag{4.15}
\]
All four inequalities hold because $u^2>12$. Therefore each of the five non-main branches satisfies
\[
B_{m,k}(L)\le B_5(L),
\]
and hence, using $\tau\le\tau_5$ and Lemma 3.2,
\[
B_{m,k}(L)\bigl(\cosh(\tau L)-1\bigr)
\le B_5(L)\bigl(\cosh(\tau L)-1\bigr)
\le M_5(\tau)\le\tau.
\tag{4.16}
\]
Combining (4.14) and (4.16) proves (4.12). $\square$

### Proposition 4.4 (simplex inequality in dimension five)

For $0<\tau<1$,
\[
Q_\tau(p)\le1+\tau\quad\text{for every }p\in\Delta_5
\tag{4.17}
\]
if and only if $0<\tau\le\tau_5$.

#### Proof

Assume first $0<\tau\le\tau_5$. Let $p$ be a global maximizer of $Q_\tau$ on $\Delta_5$. Apply Lemma 4.1.

- In case (1), $Q_\tau(p)=1<1+\tau$.
- In case (2), by Lemma 4.2 and the reduction (4.11), $Q_\tau(p)$ is bounded by $1+B_{m,k}(L)(\cosh(\tau L)-1)$ for one of the six canonical pairs in (4.3), with $L=\log u\ge0$. For the main branch $(1,4)$, (4.9) and Lemma 3.2 give
  \[
  Q_\tau(p)\le1+M_5(\tau)\le1+\tau.
  \]
  For the other five branches, Lemma 4.3 gives
  \[
  Q_\tau(p)\le1+\tau.
  \]

Hence (4.17) holds for all $p\in\Delta_5$.

Conversely, if $\tau_5<\tau<1$, Lemma 3.2 gives $M_5(\tau)>\tau$. Choose $L_0>0$ with
\[
B_5(L_0)\bigl(\cosh(\tau L_0)-1\bigr)>\tau
\]
and set $u_0=e^{L_0}$,
\[
p_0:=\frac1{u_0+4}(u_0,1,1,1,1)\in\operatorname{int}\Delta_5.
\]
By (4.9),
\[
Q_\tau(p_0)=1+B_5(L_0)\bigl(\cosh(\tau L_0)-1\bigr)>1+\tau,
\]
so (4.17) fails. $\square$

---

## 5. Proof of Theorem 0.1

### 5.1 Concavity for $0<\alpha\le\alpha_5$

For $0<\alpha\le1$, concavity was proved in §2.1.

Now let $1<\alpha\le\alpha_5=1+\tau_5$. Put $\tau=\alpha-1\in(0,\tau_5]$ and $\beta=2-\alpha=1-\tau\in(0,1)$. By Proposition 4.4,
\[
Q_\alpha(p)=q_\alpha(p)\,q_{2-\alpha}(p)\le\alpha
\qquad\text{for every }p\in\operatorname{int}\Delta_5.
\tag{5.1}
\]
By Lemma 2.1, $D^2(\log q_\alpha)_p\ge0$ on the tangent space at every interior point $p\in\operatorname{int}\Delta_5$, so $\log q_\alpha$ is convex on $\operatorname{int}\Delta_5$. Hence
\[
S_\alpha^{\mathrm{cl}}(p)=-\frac1{\alpha-1}\log q_\alpha(p)
\]
is concave on the interior. Both $q_\alpha$ and $S_\alpha^{\mathrm{cl}}$ are continuous on the closed simplex; approximating arbitrary $p,q\in\Delta_5$ by convex combinations with an interior point and passing to the limit shows that $S_\alpha^{\mathrm{cl}}$ is concave on all of $\Delta_5$. By Corollary 1.3, $S_\alpha$ is concave on $\mathcal D_5$.

At the endpoint $\alpha=\alpha_5$, the inequality $Q_{\alpha_5}(p)\le\alpha_5$ is an equality at the two-value point $p_*$ in (0.7), where the Hessian is positive semidefinite but not strictly positive; concavity still holds. This proves Theorem 0.1(1).

### 5.2 Failure for $\alpha>\alpha_5$

First let $\alpha_5<\alpha<2$, so $\tau=\alpha-1\in(\tau_5,1)$. By Proposition 4.4 there exists $p_0\in\operatorname{int}\Delta_5$ such that
\[
Q_\alpha(p_0)>\alpha.
\tag{5.2}
\]
Let $\beta=2-\alpha$ and define $v$ by (2.4). Lemma 2.1 gives $\sum_i v_i=0$ and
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
Thus $s\mapsto S_\alpha^{\mathrm{cl}}(p_0+sv)$ is strictly convex near $s=0$, contradicting concavity of $S_\alpha^{\mathrm{cl}}$ on $\Delta_5$. Restricting to diagonal density matrices $\rho_s=\operatorname{diag}(p_0+sv)$ shows that $S_\alpha$ is not concave on $\mathcal D_5$.

For $\alpha=2$, take the explicit positive vector $p^{(2)}$ from (0.10). Then
\[
q_2(p^{(2)})=\frac{21^2+4}{25^2}=\frac{445}{625}=\frac{89}{125},
\qquad
q_0(p^{(2)})=5
\quad(\text{all five coordinates positive}),
\]
and hence $Q_2(p^{(2)})=5\cdot\frac{89}{125}=\frac{89}{25}=3.56>2$. Lemma 2.1 produces a tangent direction with positive second derivative of $S_2^{\mathrm{cl}}$, so concavity fails at $\alpha=2$.

Finally, let $\alpha>2$. Then $\beta=2-\alpha<0$. For $0<\varepsilon<\frac14$, put
\[
p^{(\varepsilon)}:=\left(1-4\varepsilon,\varepsilon,\varepsilon,\varepsilon,\varepsilon\right)\in\operatorname{int}\Delta_5.
\tag{5.4}
\]
As $\varepsilon\downarrow0$,
\[
q_\alpha(p^{(\varepsilon)})\longrightarrow1,
\qquad
q_\beta(p^{(\varepsilon)})=(1-4\varepsilon)^\beta+4\varepsilon^\beta\longrightarrow+\infty
\quad(\beta<0).
\]
Hence $Q_\alpha(p^{(\varepsilon)})>\alpha$ for all sufficiently small $\varepsilon>0$. Lemma 2.1 then gives a direction with $D^2(\log q_\alpha)<0$ and hence $D^2S_\alpha^{\mathrm{cl}}>0$, violating concavity. Thus $S_\alpha$ is not concave on $\mathcal D_5$ for every $\alpha>\alpha_5$. This proves Theorem 0.1(2).

### 5.3 Explicit violations above $\alpha_5$

By (0.4), $\alpha_5<\frac{13}{8}<\frac53$. For $\alpha=\frac53$ and the rational probability vector (0.9),
\[
q_{5/3}(p)=\left(\frac89\right)^{5/3}+4\left(\frac1{36}\right)^{5/3},
\qquad
q_{1/3}(p)=\left(\frac89\right)^{1/3}+4\left(\frac1{36}\right)^{1/3},
\]
and direct numerical evaluation gives
\[
Q_{5/3}(p)=q_{5/3}(p)q_{1/3}(p)=1.80776108\ldots>\frac53.
\]
In `verify.py` this inequality is certified using rational lower bounds for the cube roots (rational interval arithmetic), not just floating point. At $\alpha=2$ the exact rational identity $Q_2(p^{(2)})=\frac{89}{25}>2$ was already recorded. This proves Theorem 0.1(5).

### 5.4 All dimensions $n\ge5$

Let $n\ge5$ and embed $\Delta_5$ into $\Delta_n$ by appending $n-5$ zeros. If $\alpha>\alpha_5$, Part (2) provides two vectors $p,q\in\Delta_5$, $t\in[0,1]$ with
\[
S_\alpha^{\mathrm{cl}}\bigl((1-t)p+tq\bigr)<(1-t)S_\alpha^{\mathrm{cl}}(p)+tS_\alpha^{\mathrm{cl}}(q).
\]
The same inequality holds in $\Delta_n$ for the extended vectors, so $S_\alpha^{\mathrm{cl}}$ is not concave on $\Delta_n$ and hence $S_\alpha$ is not concave on $\mathcal D_n$ (diagonal states). Concavity for $0<\alpha\le1$ on every $\mathcal D_n$ follows from the proof in §2.1, which does not depend on the dimension. Thus (0.8) holds. This completes the proof of Theorem 0.1. $\square$

---

## 6. Deterministic verification

The script `verify.py` (saved output `verify_output.txt`) performs the following deterministic checks; all pass and the output ends with `ALL CHECKS PASSED`:

1. **High-precision threshold.** Using `mpmath` at 80 digits, it solves the endpoint system (3.11), obtaining $L_*,\tau_5$, verifies $M_5(\tau_5)=\tau_5$ and the derivative equation to better than $10^{-60}$, and checks the rigorous bracket $\frac1{10}<\tau_5<\frac58$ and the sign pattern of $M_5(\tau)-\tau$ on sample points on both sides.
2. **Elementary bounds used in the analytic proof.** It checks $\psi_{5/8}(7/2)>5/8$, the small-$\tau$ inequality $M_5(\tau)<\tau$ for $\tau\le1/10$, and the auxiliary inequality $\cosh x-1\le x$ on $[0,3/2]$.
3. **Branch comparison algebra.** With SymPy it verifies the four numerator identities in (4.15) and the hyperbolic normal form identity (4.8); numerically at 80 digits it checks $B_{m,k}(L)\le B_5(L)$ for all five non-main branches for $L\ge2$ (on a grid including $L=2$), and $B_{m,k}(L)(\cosh(\tau L)-1)\le\tau$ for $0\le L\le2$ at $\tau=5/8$.
4. **Exact Hessian and counterexample checks.** SymPy verifies the Hessian identity (2.1) and the explicit-direction identity (2.5) both symbolically and at sample rational points. The exact rational value $Q_2(p^{(2)})=\frac{89}{25}$ is checked with `fractions.Fraction`.
5. **Rational cube-root certification at $\alpha=5/3$.** Using exact integer inequalities to bound every cube root from below by a rational number, the script certifies $Q_{5/3}(p)>5/3$ for $p=(8/9,1/36,1/36,1/36,1/36)$, with a computed rigorous lower bound exceeding $1.807>5/3$.
6. **Equality vector and random diagnostic tests.** At $p_*$ from (0.7), $Q_{\alpha_5}(p_*)=\alpha_5$ is checked to 60 digits. For deterministic random pairs of full-rank non-commuting $5\times5$ density matrices, sampled concavity slacks are positive for orders below $\alpha_5$ (e.g. $\alpha=1.2,1.5,1.59$) and violate concavity above (e.g. $\alpha=1.7,2$); these tests are diagnostic only, the proof is analytic.

---

## 7. Scope, limitations, and relation to archived work

- **Proved:** the exact sharp concavity threshold $0<\alpha\le\alpha_5=1+\tau_5$ for Rényi entropy on $5\times5$ density matrices, with existence and uniqueness of $\tau_5$, the rigorous bracket $\frac1{10}<\tau_5<\frac58$, endpoint concavity, explicit violations for every $\alpha>\alpha_5$, and failure in every dimension $n\ge5$ for every $\alpha>\alpha_5$.
- **Not claimed:** the exact value of $\alpha_n^\#$ for $n\ge6$ (only $1\le\alpha_n^\#\le\alpha_5$ is proved); a closed-form expression for $\tau_5$; strict concavity; quantitative stability; quantum data processing for general channels or Rényi divergences; any literature-priority claim.
- **Relation to archived work:** Vol. I Open point 3 (`results/fractional_quantum_mechanics_findings.tex`) asked for the exact order/dimension concavity classification. Archived reports `smy530777/m7`, `smy54xc8w/m3`, and `smy56e487/m2` settled dimensions $2,3,4$ respectively; the four-dimensional report explicitly left general $n$ open. This report settles the next dimension $n=5$ sharply and shows that the same upper endpoint $\alpha_5$ rules out concavity above it in every $n\ge5$. No archived theorem is used as a logical input; the proof is self-contained. No result of the archived reports is re-proved here beyond the standard quantum–classical reduction, which is included for self-containedness.
