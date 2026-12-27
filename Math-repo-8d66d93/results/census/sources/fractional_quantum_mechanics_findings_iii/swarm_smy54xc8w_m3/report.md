# Sharp Rényi-entropy concavity threshold on three-dimensional density matrices

**Member:** m3 (swarm `smy54xc8w`), direction `d2`  
**Status:** complete analytic theorem, explicit threshold constant, and deterministic numerical verification. No literature-priority claim is made.

---

## 0. Main result

Let
\[
\mathcal D_3:=\{\rho\in M_3(\mathbb C):\rho=\rho^*,\ \rho\ge0,\ \operatorname{Tr}\rho=1\}
\]
be the convex set of qutrit density matrices. For \(\alpha>0\), \(\alpha\ne1\), define the Rényi entropy
\[
S_\alpha(\rho):=\frac{1}{1-\alpha}\log\operatorname{Tr}(\rho^\alpha),
\]
where \(\rho^\alpha\) is given by the spectral theorem, with \(0^\alpha:=0\). At \(\alpha=1\),
\[
S_1(\rho):=-\operatorname{Tr}(\rho\log\rho),\qquad 0\log0:=0.
\]

Define
\[
B(L):=\frac{4e^L}{(e^L+2)^2}\qquad(L\ge0),
\qquad
M(\tau):=\sup_{L\ge0}B(L)\bigl(\cosh(\tau L)-1\bigr)
\quad(0\le\tau\le1).
\tag{0.1}
\]
There is a unique constant \(\tau_*\in(0,1)\) satisfying
\[
M(\tau_*)=\tau_*,
\tag{0.2}
\]
and hence a unique \(\alpha_*:=1+\tau_*\in(1,2)\). Numerically,
\[
\tau_*=0.8092052676588483046255059862868305\ldots,
\qquad
\alpha_*=1.8092052676588483046255059862868305\ldots.
\tag{0.3}
\]

**Theorem 0.1 (sharp concavity threshold on \(\mathcal D_3\)).**
The Rényi entropy \(S_\alpha\) is concave on \(\mathcal D_3\) if and only if
\[
\boxed{\ 0<\alpha\le\alpha_*\ },
\tag{0.4}
\]
with \(\alpha=1\) understood as the von Neumann entropy. At the endpoint \(\alpha=\alpha_*\), concavity still holds. For every \(\alpha>\alpha_*\), \(S_\alpha\) is not concave on \(\mathcal D_3\) (already on commuting diagonal qutrit states).

The previous archived report `smy530777/m7` proved the sharp threshold \(0<\alpha\le2\) in dimension \(2\). Theorem 0.1 shows that in dimension \(3\) the endpoint drops strictly below \(2\): numerically \(\alpha_*\approx1.8092053<2\). The key ingredients are:

1. an exact reduction of quantum concavity to classical concavity on the probability simplex via Ky Fan majorization and Schur-concavity;
2. an exact Hessian criterion for the classical Rényi entropy for \(\alpha>1\);
3. a complete maximization of the resulting symmetric two-value functional on the three-dimensional simplex;
4. a one-variable convexity analysis yielding the unique endpoint \(\alpha_*\).

---

## 1. Conventions and reduction to the classical simplex

For a probability vector \(p=(p_1,p_2,p_3)\in\Delta_3\), \(p_i\ge0\), \(\sum_i p_i=1\), put
\[
q_\gamma(p):=\sum_{i=1}^3 p_i^\gamma\qquad(\gamma>0),
\]
and define the classical Rényi entropy
\[
S_\alpha^{\rm cl}(p):=\frac{1}{1-\alpha}\log q_\alpha(p)
\quad(\alpha>0,\ \alpha\ne1),
\qquad
S_1^{\rm cl}(p):=-\sum_{i=1}^3p_i\log p_i.
\tag{1.1}
\]
We use the same letter \(S_\alpha\) for the classical and quantum versions when no ambiguity can arise.

### Lemma 1.1 (Ky Fan majorization of convex mixtures)

Let \(A,B\) be \(3\times3\) Hermitian matrices and \(t\in[0,1]\). Write \(\lambda^\downarrow(A)\in\mathbb R^3\) for the eigenvalues of \(A\) arranged in nonincreasing order. Then
\[
\lambda^\downarrow\bigl((1-t)A+tB\bigr)
\prec
(1-t)\lambda^\downarrow(A)+t\lambda^\downarrow(B),
\tag{1.2}
\]
where \(\prec\) denotes majorization: for sorted vectors \(x,y\),
\[
x\prec y\quad\Longleftrightarrow\quad
\sum_{i=1}^k x_i\le\sum_{i=1}^k y_i\ \ (k=1,2),\qquad
\sum_{i=1}^3x_i=\sum_{i=1}^3y_i.
\tag{1.3}
\]

#### Proof

For a Hermitian \(3\times3\) matrix \(A\), the Ky Fan maximum principle gives
\[
\sum_{i=1}^k\lambda_i^\downarrow(A)
=\max_{\substack{P=P^*=P^2\\ \operatorname{rank}P=k}}\operatorname{Tr}(PA),
\qquad k=1,2,3.
\tag{1.4}
\]
Indeed, taking \(P\) to be the spectral projection onto the eigenspace of the \(k\) largest eigenvalues attains the right side, while for any rank-\(k\) projection \(P\), von Neumann's trace inequality gives \(\operatorname{Tr}(PA)\le\sum_{i=1}^k\lambda_i^\downarrow(A)\). For \(A_t:=(1-t)A+tB\) and any rank-\(k\) projection \(P\),
\[
\operatorname{Tr}(PA_t)
=(1-t)\operatorname{Tr}(PA)+t\operatorname{Tr}(PB)
\le(1-t)\sum_{i=1}^k\lambda_i^\downarrow(A)
+t\sum_{i=1}^k\lambda_i^\downarrow(B).
\]
Taking the maximum over \(P\) yields the weak majorization inequalities of (1.3). Equality of total traces gives full majorization. \(\square\)

### Lemma 1.2 (Schur-concavity of Rényi entropy)

For every \(\alpha>0\), the classical Rényi entropy \(S_\alpha^{\rm cl}\) is Schur-concave on \(\Delta_3\): if \(p\prec q\), then
\[
S_\alpha^{\rm cl}(p)\ge S_\alpha^{\rm cl}(q).
\tag{1.5}
\]
The same statement holds for the quantum entropy as a function of the eigenvalue vector:
\[
\lambda(\rho)\prec\lambda(\sigma)\quad\Longrightarrow\quad S_\alpha(\rho)\ge S_\alpha(\sigma).
\tag{1.6}
\]

#### Proof

By the Hardy–Littlewood–Pólya theorem, \(p\prec q\) means that \(p=Dq\) for some doubly stochastic matrix \(D\). If \(\varphi\) is convex on \([0,\infty)\), Jensen's inequality gives
\[
\sum_i\varphi(p_i)
=\sum_i\varphi\!\left(\sum_jD_{ij}q_j\right)
\le\sum_{i,j}D_{ij}\varphi(q_j)
=\sum_j\varphi(q_j),
\tag{1.7}
\]
because \(\sum_iD_{ij}=1\). For concave \(\varphi\), the inequality reverses.

- If \(\alpha>1\), \(\varphi(x)=x^\alpha\) is convex, so \(q_\alpha(p)\le q_\alpha(q)\). Since \((1-\alpha)<0\), applying \(\log\) and dividing by \(1-\alpha\) reverses the inequality to give (1.5).
- If \(0<\alpha<1\), \(\varphi(x)=x^\alpha\) is concave, so \(q_\alpha(p)\ge q_\alpha(q)\); now \(1-\alpha>0\), and (1.5) follows.
- If \(\alpha=1\), \(\varphi(x)=x\log x\) is convex, so \(\sum p_i\log p_i\le\sum q_i\log q_i\); multiplying by \(-1\) gives (1.5).

For a density matrix \(\rho\), \(S_\alpha(\rho)=S_\alpha^{\rm cl}(\lambda(\rho))\). Thus (1.6) follows from (1.5). \(\square\)

### Corollary 1.3 (quantum–classical equivalence)

For each fixed \(\alpha>0\), the following are equivalent:

1. \(S_\alpha\) is concave on the set \(\mathcal D_3\) of all qutrit density matrices;
2. \(S_\alpha^{\rm cl}\) is concave on the probability simplex \(\Delta_3\).

#### Proof

The implication (1) \(\Rightarrow\) (2) is immediate by restricting to diagonal density matrices \(\rho=\operatorname{diag}(p_1,p_2,p_3)\).

Conversely, suppose \(S_\alpha^{\rm cl}\) is concave on \(\Delta_3\). Let \(\rho,\sigma\in\mathcal D_3\), \(t\in[0,1]\), and set
\[
\rho_t:=(1-t)\rho+t\sigma,
\qquad
w:=(1-t)\lambda^\downarrow(\rho)+t\lambda^\downarrow(\sigma).
\]
By Lemma 1.1, \(\lambda^\downarrow(\rho_t)\prec w^\downarrow\). By Lemma 1.2 and symmetry of \(S_\alpha^{\rm cl}\),
\[
S_\alpha(\rho_t)
=S_\alpha^{\rm cl}\bigl(\lambda^\downarrow(\rho_t)\bigr)
\ge S_\alpha^{\rm cl}(w)
\ge (1-t)S_\alpha^{\rm cl}\bigl(\lambda^\downarrow(\rho)\bigr)
+tS_\alpha^{\rm cl}\bigl(\lambda^\downarrow(\sigma)\bigr),
\]
where the last inequality is coordinatewise concavity of \(S_\alpha^{\rm cl}\). Since \(S_\alpha^{\rm cl}(\lambda^\downarrow(\rho))=S_\alpha(\rho)\) and similarly for \(\sigma\), this is concavity of \(S_\alpha\) on \(\mathcal D_3\). \(\square\)

We may therefore work entirely on \(\Delta_3\) from now on.

---

## 2. Concavity for \(0<\alpha\le1\)

For \(0<\alpha<1\), the function \(x\mapsto x^\alpha\) is concave on \([0,\infty)\) (with \(0^\alpha:=0\)), hence
\[
q_\alpha\bigl((1-t)p+tq\bigr)\ge(1-t)q_\alpha(p)+tq_\alpha(q).
\]
Because \(q_\alpha(p)>0\) for every \(p\in\Delta_3\), and since \(\log\) is increasing and concave on \((0,\infty)\),
\[
\log q_\alpha\bigl((1-t)p+tq\bigr)
\ge\log\bigl((1-t)q_\alpha(p)+tq_\alpha(q)\bigr)
\ge(1-t)\log q_\alpha(p)+t\log q_\alpha(q).
\]
Multiplying by \(1/(1-\alpha)>0\) shows that \(S_\alpha^{\rm cl}\) is concave on \(\Delta_3\).

For \(\alpha=1\), the function \(x\mapsto-x\log x\) is strictly concave on \([0,1]\), so \(S_1^{\rm cl}(p)=-\sum_i p_i\log p_i\) is concave. Thus by Corollary 1.3, \(S_\alpha\) is concave on \(\mathcal D_3\) for every \(0<\alpha\le1\).

---

## 3. Hessian criterion for \(\alpha>1\)

Fix \(\alpha>1\), and let \(p=(p_1,p_2,p_3)\) be in the interior of \(\Delta_3\), so \(p_i>0\) for all \(i\). Put
\[
f(p):=\log q_\alpha(p),\qquad q_\alpha=q_\alpha(p).
\]
Since
\[
S_\alpha^{\rm cl}(p)=-\frac{1}{\alpha-1}f(p)
\]
and \(\alpha-1>0\), the Hessian criterion for concavity says that \(S_\alpha^{\rm cl}\) is locally concave at \(p\) precisely when \(f\) is locally convex there, i.e. when \(D^2f_p(v,v)\ge0\) for every tangent vector \(v\in\mathbb R^3\) with \(\sum_i v_i=0\).

### Lemma 3.1 (exact Hessian criterion)

Let \(\alpha>1\), \(p\in\operatorname{int}\Delta_3\), \(v\in\mathbb R^3\) with \(\sum_i v_i=0\). Then
\[
D^2f_p(v,v)
=\frac{\alpha(\alpha-1)}{q_\alpha}\sum_{i=1}^3p_i^{\alpha-2}v_i^2
-\frac{\alpha^2}{q_\alpha^2}
\left(\sum_{i=1}^3p_i^{\alpha-1}v_i\right)^2.
\tag{3.1}
\]
Define
\[
\beta:=2-\alpha,\qquad q_\beta(p):=\sum_{i=1}^3p_i^\beta>0
\]
(the exponent \(\beta\) may be negative when \(\alpha>2\), but all \(p_i>0\) so \(q_\beta\) is finite and positive). Then
\[
D^2f_p(v,v)\ge0\quad\text{for all }v\text{ with }\sum_i v_i=0
\tag{3.2}
\]
if and only if
\[
q_\alpha(p)\,q_\beta(p)\le\alpha.
\tag{3.3}
\]
In fact, the minimum of the Rayleigh quotient is explicitly
\[
\min_{\substack{v\ne0\\ \sum_iv_i=0}}
\frac{D^2f_p(v,v)}{\sum_{i=1}^3p_i^{\alpha-2}v_i^2}
=\frac{\alpha}{q_\alpha^2\,q_\beta}\bigl(\alpha-q_\alpha q_\beta\bigr).
\tag{3.4}
\]

#### Proof

Set
\[
g_i:=p_i^{(\alpha-2)/2}v_i.
\]
Then \(p_i^{\alpha-2}v_i^2=g_i^2\). Moreover, \(p_i^{(2-\alpha)/2}=p_i^{\beta/2}\), and
\[
\sum_{i=1}^3v_i=\sum_{i=1}^3g_i p_i^{\beta/2}=0.
\tag{3.5}
\]
Also,
\[
\sum_{i=1}^3p_i^{\alpha-1}v_i
=\sum_{i=1}^3p_i^{\alpha-1}p_i^{(2-\alpha)/2}g_i
=\sum_{i=1}^3p_i^{\alpha/2}g_i.
\tag{3.6}
\]
Let
\[
c:=(p_i^{\alpha/2})_{i=1}^3,\qquad d:=(p_i^{\beta/2})_{i=1}^3.
\]
Then (3.5) says \(g\cdot d=0\), while
\[
\|c\|^2=\sum_i p_i^\alpha=q_\alpha,\qquad
\|d\|^2=\sum_i p_i^\beta=q_\beta,\qquad
c\cdot d=\sum_i p_i^{(\alpha+\beta)/2}=\sum_i p_i=1.
\tag{3.7}
\]
By orthogonal projection in \(\mathbb R^3\), the maximum of \((c\cdot g)^2/\|g\|^2\) over nonzero \(g\) with \(g\cdot d=0\) is
\[
\|c\|^2-\frac{(c\cdot d)^2}{\|d\|^2}
=q_\alpha-\frac{1}{q_\beta}.
\tag{3.8}
\]
Substituting into (3.1), with \(\sum_i p_i^{\alpha-2}v_i^2=\|g\|^2\), shows that the minimum in (3.4) equals
\[
\frac{\alpha(\alpha-1)}{q_\alpha}
-\frac{\alpha^2}{q_\alpha^2}
\left(q_\alpha-\frac{1}{q_\beta}\right)
=\frac{\alpha}{q_\alpha^2 q_\beta}\bigl(\alpha-q_\alpha q_\beta\bigr).
\]
This is nonnegative exactly when (3.3) holds. \(\square\)

For \(1<\alpha<2\), all quantities in (3.3) are continuous up to the boundary of the closed simplex (since both \(\alpha>0\) and \(\beta>0\)). We therefore study the maximum of
\[
Q_\alpha(p):=q_\alpha(p)\,q_{2-\alpha}(p)
\tag{3.9}
\]
over \(\Delta_3\).

---

## 4. Maximization of \(Q_\alpha\) on the qutrit simplex for \(1<\alpha<2\)

Write
\[
\alpha=1+\tau,\qquad \beta=1-\tau,\qquad 0<\tau<1.
\tag{4.1}
\]
Then
\[
Q_{1+\tau}(p)=q_{1+\tau}(p)\,q_{1-\tau}(p),
\tag{4.2}
\]
which is symmetric and continuous on the compact simplex \(\Delta_3\).

### Lemma 4.1 (binary boundary bound)

For every \(0<\tau<1\) and every probability vector supported on at most two coordinates,
\[
Q_{1+\tau}(p)\le1+\tau=\alpha.
\tag{4.3}
\]

#### Proof

At a vertex, \(q_\alpha=q_\beta=1\), so \(Q=1\le1+\tau\). At a point supported on two coordinates, write it as
\[
p=\left(\frac{u}{1+u},\frac1{1+u},0\right),\qquad u>0.
\]
Put \(u=e^t\), \(t\in\mathbb R\). Formula (4.2) gives
\[
Q_{1+\tau}(p)
=\frac{(e^{\alpha t}+1)(e^{\beta t}+1)}{(e^t+1)^2}
=\frac{\cosh t+\cosh(\tau t)}{1+\cosh t}.
\tag{4.4}
\]
Here we used \(\alpha+\beta=2\), \(\alpha=1+\tau\), \(\beta=1-\tau\), and the identities \(e^s+1=2e^{s/2}\cosh(s/2)\) and \(\alpha-\beta=2\tau\). Since the right side of (4.4) is even in \(t\), assume \(t\ge0\). Inequality (4.4) \(\le1+\tau\) is equivalent to
\[
\cosh(\tau t)\le1+\tau+\tau\cosh t.
\tag{4.5}
\]
Define
\[
F(t):=1+\tau+\tau\cosh t-\cosh(\tau t).
\]
Then \(F(0)=2\tau>0\), and for \(t\ge0\),
\[
F'(t)=\tau\sinh t-\tau\sinh(\tau t)\ge0,
\tag{4.6}
\]
because \(0<\tau<1\) implies \(\tau t\le t\) and \(\sinh\) is increasing on \([0,\infty)\). Hence \(F(t)>0\) for all \(t\ge0\), proving (4.5) and therefore (4.3). \(\square\)

### Lemma 4.2 (interior maximizers have at most two distinct coordinates)

Let \(1<\alpha=1+\tau<2\). If \(p\in\operatorname{int}\Delta_3\) is a maximizer of \(Q_\alpha\) on \(\Delta_3\), then among \(p_1,p_2,p_3\) there are at most two distinct values.

#### Proof

At an interior constrained maximizer, Lagrange's multiplier rule gives
\[
\frac{\partial Q_\alpha}{\partial p_i}=\lambda,\qquad i=1,2,3,
\]
for some \(\lambda\in\mathbb R\). Since \(Q_\alpha=q_\alpha q_\beta\),
\[
\alpha p_i^{\alpha-1}q_\beta+\beta p_i^{\beta-1}q_\alpha=\lambda.
\tag{4.7}
\]
Put \(y_i:=p_i^{\alpha-1}=p_i^\tau>0\). Since \(\beta-1=-\tau\), equation (4.7) becomes
\[
\alpha q_\beta\,y_i+\frac{\beta q_\alpha}{y_i}=\lambda,
\]
or
\[
(\alpha q_\beta)y_i^2-\lambda y_i+\beta q_\alpha=0.
\tag{4.8}
\]
This is a quadratic equation in \(y_i\), so it has at most two positive roots. Since \(y\mapsto y^{1/\tau}\) is injective on \((0,\infty)\), the three numbers \(p_i\) take at most two distinct values. \(\square\)

If all three coordinates are equal, then \(p=(1/3,1/3,1/3)\) and
\[
Q_\alpha(p)=3^{1-\alpha}\,3^{1-\beta}=3^{1-\alpha+1-(2-\alpha)}=1<1+\tau.
\tag{4.9}
\]
If there are two distinct positive values, one occurs twice and the other once. After a permutation, write
\[
p=\left(\frac{u}{u+2},\frac1{u+2},\frac1{u+2}\right),
\qquad u>0.
\tag{4.10}
\]
By homogeneity of \(p\mapsto q_\alpha(p)q_\beta(p)\) (it has total degree \(\alpha+\beta=2\)), one obtains
\[
Q_{1+\tau}(p)
=:Q_\tau^{\rm two}(u)
=\frac{(u^{1+\tau}+2)(u^{1-\tau}+2)}{(u+2)^2}.
\tag{4.11}
\]

### Lemma 4.3 (reduction to \(u\ge1\) and hyperbolic normal form)

For \(0<\tau<1\) and \(u>0\),
\[
Q_\tau^{\rm two}(u)
=
\begin{cases}
1+\dfrac{4e^L}{(e^L+2)^2}\bigl(\cosh(\tau L)-1\bigr),
& u=e^L\ge1,\quad L\ge0,\\[2ex]
1+\dfrac{4e^L}{(1+2e^L)^2}\bigl(\cosh(\tau L)-1\bigr),
& u=e^{-L}\le1,\quad L\ge0.
\end{cases}
\tag{4.12}
\]
Consequently,
\[
0<u<1\quad\Longrightarrow\quad
Q_\tau^{\rm two}(u)<Q_\tau^{\rm two}(1/u).
\tag{4.13}
\]
Thus the supremum of \(Q_\alpha\) over the simplex is no larger than the supremum over the branch \(u\ge1\) in (4.10).

#### Proof

Let \(u=e^L\). Directly expanding the two factors in (4.11) gives
\[
(u^{1+\tau}+2)(u^{1-\tau}+2)
=u^2+2u^{1+\tau}+2u^{1-\tau}+4
=u^2+4+4u\cosh(\tau L),
\]
while
\[
(u^2+4+4u\cosh(\tau L))-(u+2)^2
=4u(\cosh(\tau L)-1).
\]
Dividing by \((u+2)^2\) yields
\[
Q_\tau^{\rm two}(e^L)
=1+\frac{4e^L}{(e^L+2)^2}\bigl(\cosh(\tau L)-1\bigr),
\]
which is the first formula of (4.12). For \(u=e^{-L}\), multiplying numerator and denominator of (4.11) by \(e^{2L}\) and using the same computation gives
\[
Q_\tau^{\rm two}(e^{-L})
=1+\frac{4e^L}{(1+2e^L)^2}\bigl(\cosh(\tau L)-1\bigr).
\]
For \(L>0\),
\[
(1+2e^L)^2-(e^L+2)^2
=3(e^{2L}-1)>0,
\]
so
\[
\frac{4e^L}{(1+2e^L)^2}<\frac{4e^L}{(e^L+2)^2}.
\]
Since \(\cosh(\tau L)-1>0\) for \(L>0\), (4.13) follows. \(\square\)

---

## 5. The one-variable constant \(\tau_*\)

Recall the definition
\[
B(L):=\frac{4e^L}{(e^L+2)^2},\qquad
M(\tau):=\sup_{L\ge0}B(L)\bigl(\cosh(\tau L)-1\bigr)
\quad(0\le\tau\le1).
\tag{5.1}
\]

### Lemma 5.1 (calculus of \(M\))

1. For every \(0\le\tau<1\), the function \(L\mapsto B(L)(\cosh(\tau L)-1)\) is continuous on \([0,\infty)\) and tends to \(0\) as \(L\to\infty\) (for \(\tau<1\)); hence the supremum defining \(M(\tau)\) is attained at some \(L\ge0\). For \(\tau=0\), \(M(0)=0\).
2. \(M\) is continuous on \([0,\tau_0]\) for every \(\tau_0<1\), and \(M(1)=2\).
3. \(M\) is strictly convex on \([0,1)\) (where finite).
4. As \(\tau\to0^+\), \(M(\tau)=O(\tau^2)\). More precisely, for \(0\le\tau\le1/2\),
   \[
   M(\tau)\le \frac{32}{e^2}\,\tau^2.
   \tag{5.2}
   \]
5. At \(\tau=9/10\),
   \[
   M(9/10)>9/10.
   \tag{5.3}
   \]

#### Proof

(1) For fixed \(0\le\tau<1\), continuity in \(L\) is clear. As \(L\to\infty\),
\[
B(L)\sim 4e^{-L},\qquad
\cosh(\tau L)-1\sim\frac12e^{\tau L},
\]
so
\[
B(L)\bigl(\cosh(\tau L)-1\bigr)\sim 2e^{-(1-\tau)L}\longrightarrow0.
\tag{5.4}
\]
At \(L=0\) the value is \(0\); hence a maximum over the compact interval obtained by cutting off a sufficiently large tail is attained.

(2) Fix \(0<\tau_0<1\). For \(L\ge0\), \(0\le\tau\le\tau_0\),
\[
0\le B(L)\bigl(\cosh(\tau L)-1\bigr)
\le B(L)\bigl(\cosh(\tau_0 L)-1\bigr),
\]
and the right side tends to \(0\) uniformly in \(\tau\in[0,\tau_0]\) as \(L\to\infty\), by (5.4). On a compact interval \(0\le L\le R\), the function \((\tau,L)\mapsto B(L)(\cosh(\tau L)-1)\) is jointly continuous, so its supremum over \(L\in[0,R]\) is continuous in \(\tau\). Uniform tail bounds then give continuity of \(M\) on \([0,\tau_0]\).

At \(\tau=1\), put \(x=e^L>0\). Then
\[
B(L)(\cosh L-1)
=\frac{4x}{(x+2)^2}\left(\frac{x+x^{-1}}2-1\right)
=2\frac{(x-1)^2}{(x+2)^2}.
\tag{5.5}
\]
This is strictly less than \(2\) and tends to \(2\) as \(x\to\infty\); hence \(M(1)=2\).

(3) For each fixed \(L>0\), the function
\[
\psi_L(\tau):=B(L)\bigl(\cosh(\tau L)-1\bigr)
\]
is strictly convex on \([0,1)\) because
\[
\psi_L''(\tau)=B(L)L^2\cosh(\tau L)>0.
\tag{5.6}
\]
The pointwise supremum of convex functions is convex, so \(M\) is convex. To see strict convexity, let \(0\le\tau_1<\tau_2<1\) and \(\theta\in(0,1)\). If \(\tau_\theta:=(1-\theta)\tau_1+\theta\tau_2>0\), choose \(L_0\) at which \(M(\tau_\theta)\) is attained. Necessarily \(L_0>0\) because \(M(\tau_\theta)>0=M_{\{L=0\}}\). Then strict convexity of \(\psi_{L_0}\) gives
\[
M(\tau_\theta)
=\psi_{L_0}(\tau_\theta)
<(1-\theta)\psi_{L_0}(\tau_1)+\theta\psi_{L_0}(\tau_2)
\le(1-\theta)M(\tau_1)+\theta M(\tau_2).
\]
Hence \(M\) is strictly convex. (The case \(\tau_\theta=0\) only occurs when \(\tau_1=\tau_2=0\), which is trivial.)

(4) For \(x\ge0\),
\[
\cosh x-1\le\frac{x^2}{2}\cosh x
\tag{5.7}
\]
(expand both sides in power series). Also \(B(L)\le 4e^{-L}\) because \((e^L+2)^2\ge e^{2L}\), and \(\cosh(\tau L)\le e^{\tau L}\). Hence, for \(0\le\tau\le1/2\),
\[
\begin{aligned}
B(L)\bigl(\cosh(\tau L)-1\bigr)
&\le 4e^{-L}\cdot\frac{\tau^2L^2}{2}\cosh(\tau L)\\
&\le 2\tau^2L^2e^{-(1-\tau)L}
\le 2\tau^2L^2e^{-L/2}.
\end{aligned}
\]
The maximum of \(L^2e^{-L/2}\) over \(L\ge0\) occurs at \(L=4\) and equals \(16e^{-2}\). Thus
\[
M(\tau)\le 32e^{-2}\tau^2,
\]
which is (5.2).

(5) Since \(M(\tau)\) is a supremum, it suffices to evaluate one trial point. Take \(\tau=9/10\) and \(L=4\). The elementary bounds from the exponential series give \(e^4<55\) and \(e^{3.6}>36\). Write \(x=e^4>2\). Since \(B(x)=4x/(x+2)^2\) is decreasing for \(x>2\) (its derivative is \(4(2-x)/(x+2)^3\)), \(x<55\) implies
\[
B(4)>B(55)=\frac{220}{57^2}=\frac{220}{3249}>0.0677.
\]
Also, by \(e^{3.6}>36\),
\[
\cosh(3.6)-1=\frac{e^{3.6}+e^{-3.6}}2-1>18-1=17.
\]
Consequently,
\[
B(4)\bigl(\cosh(\tau\cdot4)-1\bigr)
>0.0677\cdot17>1.15>0.9=\frac9{10}.
\]
Thus \(M(9/10)\ge\psi_4(9/10)>9/10\), proving (5.3). \(\square\)

### Lemma 5.2 (existence and uniqueness of \(\tau_*\))

There exists a unique \(\tau_*\in(0,1)\) such that
\[
M(\tau_*)=\tau_*.
\tag{5.8}
\]
Moreover,
\[
M(\tau)<\tau\quad(0<\tau<\tau_*),
\qquad
M(\tau)>\tau\quad(\tau_*<\tau<1),
\tag{5.9}
\]
and
\[
\frac15<\tau_*<\frac9{10}.
\tag{5.10}
\]

#### Proof

Set
\[
h(\tau):=M(\tau)-\tau.
\]
By Lemma 5.1 (2) and (3), \(h\) is strictly convex and continuous on every interval \([0,\tau_0]\), \(\tau_0<1\), with \(h(0)=0\).

For \(0<\tau\le1/5\), (5.2) gives
\[
h(\tau)=M(\tau)-\tau
\le \frac{32}{e^2}\tau^2-\tau
=\tau\left(\frac{32}{e^2}\tau-1\right)<0,
\tag{5.11}
\]
because \(\tau\le1/5\) implies \((32/e^2)\tau\le32/(5e^2)<1\) (indeed \(e^2>7>32/5\)). On the other hand, by (5.3), \(h(9/10)>0\). By the intermediate value theorem, there is at least one \(\tau_*\in(1/5,9/10)\) with \(h(\tau_*)=0\).

To prove uniqueness, suppose \(0<\tau_1<\tau_2\le9/10\) were two distinct zeros of \(h\). Pick \(0<\delta<\tau_1\) with \(h(\delta)<0\) (possible by (5.11)). Strict convexity at \(\tau_1\in(\delta,\tau_2)\) yields
\[
h(\tau_1)<\frac{\tau_2-\tau_1}{\tau_2-\delta}h(\delta)
+\frac{\tau_1-\delta}{\tau_2-\delta}h(\tau_2)<0,
\]
contradicting \(h(\tau_1)=0\). Hence the zero in \((0,9/10)\) is unique.

Since \(h<0\) on \((0,1/5]\) and \(h\) has no zero in \((1/5,9/10)\) except \(\tau_*\), with \(h(9/10)>0\), strict convexity implies the sign pattern in (5.9) on \((0,9/10]\). For \(\tau\in(9/10,1)\), convexity gives
\[
\frac{h(\tau)-h(9/10)}{\tau-9/10}
\ge
\frac{h(9/10)-h(\tau_*)}{9/10-\tau_*}>0,
\]
because \(h\) is convex and its secant slopes are nondecreasing. Thus \(h(\tau)>0\) for \(9/10<\tau<1\) as well, proving (5.9). \(\square\)

### Corollary 5.3 (simplex inequality)

For \(1<\alpha=1+\tau<2\),
\[
Q_\alpha(p)\le\alpha\quad\text{for all }p\in\Delta_3
\tag{5.12}
\]
holds whenever \(0<\tau\le\tau_*\). Conversely, if \(\tau_*<\tau<1\), there exists \(p\in\operatorname{int}\Delta_3\) with
\[
Q_\alpha(p)>\alpha.
\tag{5.13}
\]

#### Proof

Let \(p\in\Delta_3\). If \(p\) is on the boundary, Lemma 4.1 gives \(Q_\alpha(p)\le\alpha\). If \(p\) is interior and not a global maximizer, then \(Q_\alpha(p)\le\max_{\Delta_3}Q_\alpha\). Let \(\widehat p\) be any global maximizer (which exists by compactness). If \(\widehat p\) is on the boundary, Lemma 4.1 applies. If \(\widehat p\) is interior, Lemma 4.2 says it has at most two distinct coordinates. The all-equal case gives \(Q_\alpha(\widehat p)=1<\alpha\). In the two-value case, Lemma 4.3 bounds its value by \(Q_\tau^{\rm two}(u)\) for some \(u\ge1\). For such \(u=e^L\), (4.12) gives
\[
Q_\alpha(\widehat p)
\le 1+B(L)\bigl(\cosh(\tau L)-1\bigr)
\le 1+M(\tau).
\tag{5.14}
\]
If \(0<\tau\le\tau_*\), Lemma 5.2 gives \(M(\tau)\le\tau\), so \(Q_\alpha(\widehat p)\le1+\tau=\alpha\). Thus (5.12) holds.

Conversely, if \(\tau_*<\tau<1\), Lemma 5.2 gives \(M(\tau)>\tau\). Because \(M(\tau)\) is a supremum attained at some \(L_0>0\), choose \(L_0\) such that
\[
B(L_0)\bigl(\cosh(\tau L_0)-1\bigr)>\tau.
\]
Set \(u=e^{L_0}>1\) and
\[
p_0:=\left(\frac{u}{u+2},\frac1{u+2},\frac1{u+2}\right)\in\operatorname{int}\Delta_3.
\]
Then by (4.12),
\[
Q_\alpha(p_0)
=1+B(L_0)\bigl(\cosh(\tau L_0)-1\bigr)>1+\tau=\alpha,
\]
which is (5.13). \(\square\)

---

## 6. Completion of the proof of Theorem 0.1

### 6.1. Concavity for \(0<\alpha\le\alpha_*\)

For \(0<\alpha\le1\), concavity was proved in §2.

Now let \(1<\alpha\le\alpha_*=1+\tau_*\), so \(1<\alpha<2\) and \(0<\tau\le\tau_*\). By Corollary 5.3, for every \(p\in\Delta_3\) with \(p_i>0\),
\[
q_\alpha(p)\,q_{2-\alpha}(p)=Q_\alpha(p)\le\alpha.
\]
By Lemma 3.1, the function \(f(p)=\log q_\alpha(p)\) has positive semidefinite Hessian on the tangent space to the simplex at every interior point:
\[
D^2f_p(v,v)\ge0\qquad(v\cdot(1,1,1)=0).
\]
Therefore \(f\) is convex on \(\operatorname{int}\Delta_3\) (along every line segment in the interior, its one-variable restriction has nonnegative second derivative). Since \(S_\alpha^{\rm cl}=-f/(\alpha-1)\) with \(\alpha-1>0\), \(S_\alpha^{\rm cl}\) is concave on \(\operatorname{int}\Delta_3\). Both \(S_\alpha^{\rm cl}\) and \(q_\alpha\) are continuous on the closed simplex \(\Delta_3\), so interior concavity extends to the boundary by taking limits: for \(p,q\in\Delta_3\) and \(t\in[0,1]\), approximate \(p,q\) by \(p_\varepsilon:=(1-\varepsilon)p+\varepsilon u\), \(q_\varepsilon:=(1-\varepsilon)q+\varepsilon u\), where \(u=(1/3,1/3,1/3)\in\operatorname{int}\Delta_3\), apply concavity to \(p_\varepsilon,q_\varepsilon\), and let \(\varepsilon\downarrow0\). Thus \(S_\alpha^{\rm cl}\) is concave on \(\Delta_3\).

By Corollary 1.3, the quantum Rényi entropy \(S_\alpha\) is concave on \(\mathcal D_3\) for every \(0<\alpha\le\alpha_*\), including the endpoint \(\alpha_*\). At the endpoint, the inequality \(Q_\alpha(p)\le\alpha\) is an equality at the maximizing two-value probability vector corresponding to the maximizer \(L_*\) of \(M(\tau_*)\); the Hessian is then positive semidefinite, not strictly positive, which is consistent with concavity.

### 6.2. Failure of concavity for \(\alpha>\alpha_*\)

Let first \(\alpha_*=1+\tau_*<\alpha<2\), so \(\tau_*<\tau=\alpha-1<1\). By Corollary 5.3, there exists \(p_0\in\operatorname{int}\Delta_3\) such that
\[
q_\alpha(p_0)\,q_{2-\alpha}(p_0)=Q_\alpha(p_0)>\alpha.
\]
By the equivalence in Lemma 3.1, there exists a tangent vector \(v\in\mathbb R^3\) with \(\sum_i v_i=0\) such that
\[
D^2f_{p_0}(v,v)<0,
\]
and hence
\[
\left.\frac{d^2}{ds^2}S_\alpha^{\rm cl}(p_0+sv)\right|_{s=0}
=-\frac{1}{\alpha-1}D^2f_{p_0}(v,v)>0.
\]
Thus \(s\mapsto S_\alpha^{\rm cl}(p_0+sv)\) is strictly convex near \(s=0\), contradicting concavity. Taking the diagonal density matrices \(\rho_s=\operatorname{diag}(p_0+sv)\) shows that \(S_\alpha\) is not concave on \(\mathcal D_3\).

For \(\alpha=2\), take the explicit positive vector
\[
p^{(2)}:=\left(\frac{49}{50},\frac1{100},\frac1{100}\right).
\]
Then
\[
q_2(p^{(2)})
=\left(\frac{49}{50}\right)^2+2\left(\frac1{100}\right)^2
=\frac{9606}{10000},
\qquad
q_{0}(p^{(2)})=3
\]
(with \(p_i^0=1\) for positive entries), so
\[
Q_2(p^{(2)})=3\cdot\frac{9606}{10000}
=\frac{28818}{10000}=2.8818>2.
\]
Lemma 3.1 then yields a strict convexity direction, hence nonconcavity at \(\alpha=2\).

Finally, let \(\alpha>2\). Put \(\beta=2-\alpha<0\) and consider
\[
p^{(\varepsilon)}:=\left(1-2\varepsilon,\varepsilon,\varepsilon\right),
\qquad 0<\varepsilon<\frac12.
\]
As \(\varepsilon\downarrow0\),
\[
q_\alpha(p^{(\varepsilon)})\longrightarrow1,
\qquad
q_\beta(p^{(\varepsilon)})
=(1-2\varepsilon)^\beta+2\varepsilon^\beta\longrightarrow+\infty
\]
because \(\varepsilon^\beta\to\infty\) when \(\beta<0\). Hence \(Q_\alpha(p^{(\varepsilon)})>\alpha\) for all sufficiently small \(\varepsilon>0\). Again Lemma 3.1 gives a tangent direction with negative second derivative of \(f\), hence positive second derivative of \(S_\alpha^{\rm cl}\), violating concavity. This also follows directly by restricting to diagonal qutrit states.

This completes the proof of Theorem 0.1. \(\square\)

---

## 7. Explicit description and numerical values of the endpoint

For \(0<\tau<1\), a maximizer \(L_*(\tau)>0\) of \(L\mapsto B(L)(\cosh(\tau L)-1)\) satisfies the first-order equation
\[
\frac{2-e^L}{e^L+2}\bigl(\cosh(\tau L)-1\bigr)
+\tau\sinh(\tau L)=0.
\tag{7.1}
\]
At the endpoint \(\tau=\tau_*\), we also have \(M(\tau_*)=\tau_*\), so the pair \((L_*,\tau_*)\) is the unique solution with \(L_*>\log2\), \(0<\tau_*<1\) of
\[
\begin{cases}
B(L)(\cosh(\tau L)-1)=\tau,\\[1ex]
\dfrac{2-e^L}{e^L+2}\bigl(\cosh(\tau L)-1\bigr)+\tau\sinh(\tau L)=0.
\end{cases}
\tag{7.2}
\]
High-precision numerical solution gives
\[
\begin{aligned}
L_*&=3.632947157684412520190785731\ldots,\\
\tau_*&=0.8092052676588483046255059863\ldots,\\
\alpha_*=1+\tau_*&=1.8092052676588483046255059863\ldots,\\
u_*=e^{L_*}&=37.82412617732154186806225064\ldots.
\end{aligned}
\tag{7.3}
\]
The corresponding equality probability vector is
\[
p_*=\left(\frac{u_*}{u_*+2},\frac1{u_*+2},\frac1{u_*+2}\right)
=
(0.9497791868402895\ldots,\ 0.0251104065798552\ldots,\ 0.0251104065798552\ldots).
\tag{7.4}
\]
At \(\alpha=\alpha_*\), one has \(Q_{\alpha_*}(p_*)=\alpha_*\). For \(\alpha=1.8<\alpha_*\), \(Q_{1.8}\le1.8\) everywhere on \(\Delta_3\); for \(\alpha=1.81>\alpha_*\), already the rational point \((19/20,1/40,1/40)\) gives
\[
Q_{1.81}\!\left(\frac{19}{20},\frac1{40},\frac1{40}\right)
=1.8118070509\ldots>1.81.
\]
These numerical values are independently checked by `verify.py`.
