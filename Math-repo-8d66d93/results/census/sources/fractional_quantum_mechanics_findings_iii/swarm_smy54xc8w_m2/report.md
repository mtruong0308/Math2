# Real-order matrix monotonicity and convexity on the positive-definite cone

**Member:** m2 (swarm `smy54xc8w`), direction `d7`.  
**Status:** complete classification theorem with self-contained proofs of the new real-negative-order parts and deterministic numerical corroboration (`verify.py`, `verification_output.txt`). No literature-priority claim is made.

---

## 0. Main result

Let \(n\ge 2\) be an integer and let
\[
\mathcal P_n:=\{A\in M_n(\mathbb C): A=A^*,\ A>0\}.
\]
For \(p\in\mathbb R\) and \(A\in\mathcal P_n\), \(A^p\) is defined by the spectral theorem, using the positive branch \(t^p=e^{p\log t}\) on \((0,\infty)\); we use the convention \(A^0=I\).

Recall that a function \(f:(0,\infty)\to\mathbb R\) is

- **operator monotone nondecreasing** on \(\mathcal P_n\) if \(A\le B\) implies \(f(A)\le f(B)\);
- **operator monotone nonincreasing** on \(\mathcal P_n\) if \(A\le B\) implies \(f(A)\ge f(B)\);
- **matrix convex of order \(n\)** if \(f((1-\lambda)A+\lambda B)\le (1-\lambda)f(A)+\lambda f(B)\) for all \(A,B\in\mathcal P_n\) and \(\lambda\in[0,1]\);
- **matrix concave of order \(n\)** if the last inequality is reversed.

When the property holds for all \(n\ge 1\), one says operator monotone/convex without an order qualifier. For fixed \(n\), the first two notions below are matrix monotonicity of order \(n\), and the last two are matrix convexity/concavity of order \(n\).

### Theorem 0.1 (all real orders, \(n\ge 2\))

Fix an integer \(n\ge 2\) and \(p\in\mathbb R\). On \(\mathcal P_n\), for \(f_p(t)=t^p\):

\[
\boxed{
\begin{array}{c|c}
\text{property on }\mathcal P_n & \text{holds exactly for}\\ \hline
\text{operator monotone nondecreasing} & 0\le p\le 1\\[2pt]
\text{operator monotone nonincreasing} & -1\le p\le 0\\[2pt]
\text{matrix convex of order }n & p\in[-1,0]\cup[1,2]\\[2pt]
\text{matrix concave of order }n & 0\le p\le 1
\end{array}}
\tag{0.1}
\]

In particular, for \(n\ge 2\):

1. \(t^p\) is operator monotone in one of the two orientations iff \(-1\le p\le 1\); for \(p\notin[-1,1]\) it is neither nondecreasing nor nonincreasing.
2. \(t^p\) is operator convex (i.e. matrix convex of every order) iff \(p\in[-1,0]\cup[1,2]\).
3. The threshold is independent of the dimension \(n\ge 2\), because every failure in (0.1) is witnessed by explicit \(2\times2\) positive-definite matrices (Sections 3.1–3.4), which embed into \(M_n\) as \(A\oplus I_{n-2}\), \(B\oplus I_{n-2}\).
4. The endpoints are included: \(p=-1,0,1,2\). At \(p=0\) the constant map \(A\mapsto I\) is both convex and concave and both monotonic orientations hold; at \(p=1\) the identity map is affine; \(t^{-1}\) is convex and decreasing; \(t^2\) is convex.

For comparison, in dimension \(n=1\) (scalar positive numbers) the classes are larger:
\[
\begin{array}{c|c}
\text{scalar property on }(0,\infty) & \text{holds exactly for}\\ \hline
t^p\text{ nondecreasing} & p\ge 0\\
t^p\text{ nonincreasing} & p\le 0\\
t^p\text{ convex} & p\in(-\infty,0]\cup[1,\infty)\\
t^p\text{ concave} & 0\le p\le 1.
\end{array}
\tag{0.2}
\]
The genuinely matrix-theoretic convexity obstruction — where the scalar condition \(p\in(-\infty,0]\cup[1,\infty)\) is insufficient — occurs exactly in the ranges \(p\in(-\infty,-1)\cup(2,\infty)\). On \(p\in(0,1)\), convexity fails already for scalars (strict concavity).

Theorem 0.1 settles Open point 1 of the archived Part VI report `smy3ieoz7/m3`, which treated \(p\ge 0\) on \([0,\infty)\) and noted that the negative-order extension on \((0,\infty)\) was not carried out there.

---

## 1. Preliminaries

### 1.1. Spectral calculus and positivity

For \(A\in\mathcal P_n\) write \(A=\sum_{j=1}^n \lambda_j P_j\) with \(\lambda_j>0\) and orthogonal projections \(P_j\). Then \(A^p=\sum_j \lambda_j^p P_j\) for every real \(p\). Positivity and monotonicity are understood in the Loewner order: \(X\le Y\) means \(Y-X\) is positive semidefinite.

### 1.2. Resolvent lemma

**Lemma 1.1.** Let \(X\ge 0\) on a finite-dimensional Hilbert space and \(s>0\). Then:

1. \(X\mapsto (X+sI)^{-1}\) is operator monotone nonincreasing: \(0\le X\le Y\) implies \((X+sI)^{-1}\ge(Y+sI)^{-1}\).
2. \(X\mapsto (X+sI)^{-1}\) is operator convex on the positive semidefinite cone.
3. If \(X>0\), then \(X\mapsto X^{-1}\) is operator monotone nonincreasing and operator convex on \(\mathcal P_n\).

**Proof.** For fixed \(v\) and \(X\ge0\),
\[
\langle v,(X+sI)^{-1}v\rangle
 =\sup_{w}\bigl(2\operatorname{Re}\langle v,w\rangle-\langle w,(X+sI)w\rangle\bigr).
\tag{1.1}
\]
Indeed, the quadratic expression in \(w\) is strictly concave and coercive because \(X+sI\ge sI>0\), and its unique maximizer solves \((X+sI)w=v\).

For fixed \(w\), the expression in (1.1) is affine in \(X\), hence its supremum over \(w\) is convex in \(X\). Quadratic-form convexity for every \(v\) gives operator convexity. If \(X\le Y\), the expression for \(X\) is at least that for \(Y\) for every \(w\), so taking suprema gives monotonicity. Letting \(s\downarrow0\) in finite dimension gives the statements for \(X^{-1}\). \(\square\)

### 1.3. Integral representations

We shall use the following scalar identity; its Beta-integral proof is included because the negative-order case is new in this report.

**Lemma 1.2 (negative-order representation).** For \(-1<p<0\) and \(t>0\),
\[
t^p=\frac{\sin(-p\pi)}{\pi}\int_0^\infty \frac{s^p}{t+s}\,ds
   =\frac{-\sin(p\pi)}{\pi}\int_0^\infty \frac{s^p}{t+s}\,ds .
\tag{1.2}
\]
Consequently, for every \(A\in\mathcal P_n\),
\[
A^p=\frac{-\sin(p\pi)}{\pi}\int_0^\infty (A+sI)^{-1}s^p\,ds .
\tag{1.3}
\]
Both scalar and matrix integrals converge absolutely.

**Proof.** Put \(s=tu\). Then
\[
\int_0^\infty \frac{s^p}{t+s}\,ds
 =t^p\int_0^\infty \frac{u^p}{1+u}\,du .
\]
For \(-1<p<0\), put \(q=p+1\in(0,1)\); the classical Beta integral
\(\int_0^\infty u^{q-1}(1+u)^{-1}\,du=\pi/\sin(\pi q)\) gives
\(\int_0^\infty u^p/(1+u)\,du=\pi/\sin(\pi(p+1))=-\pi/\sin(\pi p)\).
This yields (1.2). The matrix identity follows by applying the scalar identity to the spectral resolution of \(A\). Convergence of (1.3) is immediate: since \(A>0\), \(\|(A+sI)^{-1}\|\le \|A^{-1}\|\) for \(s\ge0\), so the integrand is \(O(s^p)\) as \(s\downarrow0\), integrable because \(p>-1\); as \(s\to\infty\), \(\|(A+sI)^{-1}\|=O(s^{-1})\), so the integrand is \(O(s^{p-1})\), integrable because \(p<0\). \(\square\)

We shall also use the archived positive-order identities (proved in `smy3ieoz7/m3`, Lemma 2.2): for \(0<p<1\),
\[
t^p=\frac{\sin(\pi p)}{\pi}\int_0^\infty \frac{t}{t+s}\,s^{p-1}\,ds,
\qquad
A^p=\frac{\sin(\pi p)}{\pi}\int_0^\infty A(A+sI)^{-1}s^{p-1}\,ds,
\tag{1.4}
\]
and for \(1<p<2\),
\[
t^p=\frac{\sin(\pi(p-1))}{\pi}\int_0^\infty \frac{t^2}{t+s}\,s^{p-2}\,ds,
\qquad
A^p=\frac{\sin(\pi(p-1))}{\pi}\int_0^\infty A^2(A+sI)^{-1}s^{p-2}\,ds .
\tag{1.5}
\]
(Scalar identities follow by \(s=tu\) and the same Beta integral: for (1.4) the integrand becomes \(u^{p-1}/(1+u)\), and for (1.5) it becomes \(u^{p-2}/(1+u)\) with \(p-1\in(0,1)\).)

---

## 2. Sufficiency

### 2.1. The negative interval \(-1\le p\le 0\)

Let \(-1<p<0\). Because \(-\sin(\pi p)>0\), (1.3) is a positive scalar integral of the resolvent maps \(A\mapsto(A+sI)^{-1}\).

- By Lemma 1.1(1), each \(A\mapsto(A+sI)^{-1}\) is nonincreasing, hence \(A\mapsto A^p\) is nonincreasing.
- By Lemma 1.1(2), each \(A\mapsto(A+sI)^{-1}\) is operator convex; a positive integral of operator convex maps is operator convex, hence \(A\mapsto A^p\) is operator convex.

The endpoint \(p=-1\) is Lemma 1.1(3), and \(p=0\) is the constant map \(I\), which is both convex and concave and both nondecreasing and nonincreasing.

### 2.2. The interval \(0\le p\le 1\)

For \(0<p<1\), (1.4) together with
\[
A(A+sI)^{-1}=I-s(A+sI)^{-1}
\tag{2.1}
\]
and Lemma 1.1 gives, as in the archived Theorem 3.1, that \(A\mapsto A^p\) is operator monotone nondecreasing and operator concave. The endpoints are \(p=0\) (constant) and \(p=1\) (identity).

### 2.3. The interval \(1\le p\le 2\)

For \(1<p<2\), (1.5) together with
\[
A^2(A+sI)^{-1}=A-sI+s^2(A+sI)^{-1}
\tag{2.2}
\]
and Lemma 1.1(2) gives operator convexity (archived Theorem 3.2). At \(p=1\) the map is affine, and at \(p=2\),
\[
\lambda A^2+(1-\lambda)B^2-\bigl(\lambda A+(1-\lambda)B\bigr)^2
 =\lambda(1-\lambda)(A-B)^2\ge0.
\tag{2.3}
\]

This proves all sufficiency parts of (0.1).

---

## 3. Necessity and explicit counterexamples

All counterexamples below are \(2\times2\) positive-definite matrices, hence embed in every \(\mathcal P_n\) with \(n\ge2\).

### 3.1. Monotonicity

#### 3.1.1. Failure of nondecreasing monotonicity for \(p>1\)

We use the archived singular counterexample of `smy3ieoz7/m3`, Counterexample 4.1. Fix \(c\in(0,1)\), \(s:=\sqrt{1-c^2}\), \(v:=(c,s)^T\),
\[
A_0:=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
B_0:=A_0+vv^T.
\]
For every \(q>1\), the archived determinant computation gives
\[
\det(B_0^q-A_0^q)
 =(1-c^2)\left[(1-c^2)^{q-1}
   -\frac{(1+c)^{q-1}+(1-c)^{q-1}}2\right]<0.
\tag{3.1}
\]
(Indeed \(0<1-c^2<1\), and arithmetic–geometric mean gives
\((1-c^2)^{q-1}<((1+c)^{q-1}+(1-c)^{q-1})/2\).)

For \(\varepsilon>0\) define
\[
A_\varepsilon:=A_0+\varepsilon I,\qquad
B_\varepsilon:=B_0+\varepsilon I.
\]
Then \(A_\varepsilon,B_\varepsilon\in\mathcal P_2\) and \(A_\varepsilon\le B_\varepsilon\), because \(B_\varepsilon-A_\varepsilon=vv^T\ge0\). By continuity of the map \(X\mapsto X^q\) on positive semidefinite matrices (fixed \(q>0\)), the determinant in (3.1) depends continuously on \(\varepsilon\); since it is strictly negative at \(\varepsilon=0\), there exists \(\varepsilon_q>0\) such that
\[
\det(B_\varepsilon^q-A_\varepsilon^q)<0
\qquad(0<\varepsilon<\varepsilon_q).
\]
Then \(B_\varepsilon^q-A_\varepsilon^q\) has a negative eigenvalue, so \(A_\varepsilon^q\nleq B_\varepsilon^q\). Thus \(t^q\) is not operator monotone nondecreasing for any \(q>1\).

#### 3.1.2. Failure of nonincreasing monotonicity for \(p<-1\)

Let \(p=-q\) with \(q>1\). Take the positive-definite pair \(A_\varepsilon\le B_\varepsilon\) from §3.1.1, so
\(B_\varepsilon^q-A_\varepsilon^q\) is not positive semidefinite. Set
\[
X:=B_\varepsilon^{-1},\qquad Y:=A_\varepsilon^{-1}.
\]
Since \(A_\varepsilon\le B_\varepsilon\) and both are positive definite, inversion reverses the Loewner order (Lemma 1.1(3) with \(s\downarrow0\)), so \(0<X\le Y\). Moreover
\[
X^p=(B_\varepsilon^{-1})^{-q}=B_\varepsilon^q,
\qquad
Y^p=A_\varepsilon^q.
\]
Because \(B_\varepsilon^q\nleq A_\varepsilon^q\), we have \(X^p\ngeq Y^p\). Hence \(t^{-q}\) is not nonincreasing.

#### 3.1.3. Neither orientation outside \([-1,1]\)

If \(p>1\), then for scalars \(0<t<s\) one has \(t^p<s^p\), so \(t^p\) cannot be nonincreasing on the scalar subcone; together with §3.1.1 it is neither nondecreasing nor nonincreasing. If \(p<-1\), then \(t^p>s^p\) for \(0<t<s\), so it cannot be nondecreasing; together with §3.1.2 it is neither. This completes the monotonicity row of (0.1).

### 3.2. Scalar convexity/concavity failures for \(0<p<1\) and \(p\notin[0,1]\)

Take \(A=I_2\), \(B=3I_2\), so \((A+B)/2=2I_2\).

- If \(0<p<1\), strict concavity of \(t\mapsto t^p\) on \((0,\infty)\) gives
  \[
  2^p>\frac{1+3^p}{2}.
  \]
  Hence \(((A+B)/2)^p=2^pI\nleq (A^p+B^p)/2=\frac{1+3^p}{2}I\), so \(t^p\) is not convex.
- If \(p<0\) or \(p>1\), strict convexity gives \(2^p<(1+3^p)/2\), so convexity of \(t^p\) would require the reversed inequality; hence \(t^p\) is not concave.

This proves the concavity row of (0.1) (combined with §2.2) and the \((0,1)\) part of the convexity row.

It remains to exclude \(p>2\) and \(p<-1\) from convexity.

### 3.3. Failure of convexity for every \(p>2\)

Fix \(p>2\). Let \(e_1=(1,0)^T\), \(u=(1,1)^T/\sqrt2\), \(v=(1,-1)^T/\sqrt2\). Define the positive semidefinite matrices
\[
A:=|e_1\rangle\langle e_1|=\begin{pmatrix}1&0\\0&0\end{pmatrix},
\qquad
Q:=|u\rangle\langle u|=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},
\qquad
B_\lambda:=\lambda Q\quad(\lambda>0),
\]
and put
\[
M_\lambda:=\frac{A+B_\lambda}{2}.
\]
In the orthonormal basis \((u,v)\), using \(e_1=(u+v)/\sqrt2\),
\[
A=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad
B_\lambda=\begin{pmatrix}\lambda&0\\0&0\end{pmatrix},
\qquad
M_\lambda=\begin{pmatrix}\frac{\lambda}{2}+\frac14&\frac14\\[2pt]\frac14&\frac14\end{pmatrix}.
\tag{3.2}
\]
The eigenvalues of \(M_\lambda\) are
\[
r_\pm=\frac{\lambda+1\pm\sqrt{\lambda^2+1}}{4},
\tag{3.3}
\]
since \(\operatorname{tr}M_\lambda=(\lambda+1)/2\) and \(\det M_\lambda=\lambda/8\). For \(p>0\),
\[
A^p=A,\qquad B_\lambda^p=\lambda^p Q
\]
(as \(A,Q\) are projections). For any \(2\times2\) matrix \(M\) with distinct eigenvalues \(r_+>r_-\),
\[
M^p=\frac{r_+^p+r_-^p}{2}I
 +\frac{r_+^p-r_-^p}{r_+-r_-}\left(M-\frac{\operatorname{tr}M}{2}I\right).
\]
Applying this to \(M_\lambda\), where \(r_+-r_-=\sqrt{\lambda^2+1}/2\) and \((M_\lambda)_{22}-(\operatorname{tr}M_\lambda)/2=-\lambda/4\), gives
\[
(M_\lambda^p)_{22}
 =\frac{r_+^p+r_-^p}{2}
  -\frac{\lambda}{2\sqrt{\lambda^2+1}}(r_+^p-r_-^p)
 =\alpha_\lambda r_+^p+(1-\alpha_\lambda)r_-^p,
\tag{3.4}
\]
with
\[
\alpha_\lambda:=\frac12\left(1-\frac{\lambda}{\sqrt{\lambda^2+1}}\right)
 =\frac{1}{2\sqrt{\lambda^2+1}\bigl(\sqrt{\lambda^2+1}+\lambda\bigr)}>0.
\tag{3.5}
\]
Because \(r_\pm>0\), (3.4) implies \((M_\lambda^p)_{22}\ge \alpha_\lambda r_+^p\).

Now choose
\[
\lambda+1=2\cdot 4^{\,p/(p-2)},\qquad\text{i.e.}\qquad
\lambda=2\cdot 4^{\,p/(p-2)}-1>0.
\tag{3.6}
\]
For \(\lambda>0\), \(\sqrt{\lambda^2+1}\le\lambda+1\) and
\(\sqrt{\lambda^2+1}+\lambda\le 2(\lambda+1)\), hence by (3.5),
\[
\alpha_\lambda\ge \frac{1}{4(\lambda+1)^2}.
\]
Also \(r_+\ge(\lambda+1)/4\). Therefore
\[
\alpha_\lambda r_+^p
 \ge \frac{(\lambda+1)^{p-2}}{4^{p+1}}
 =\frac{2^{p-2}\,4^p}{4^{p+1}}
 =2^{p-4}>
 \frac14,
\tag{3.7}
\]
because \(p>2\). Consequently
\[
\delta_p:=2^{p-4}-\frac14>0,
\qquad
(M_\lambda^p)_{22}\ge 2^{p-4}=\frac14+\delta_p.
\tag{3.8}
\]

Let
\[
S_p^{(\lambda)}:=\frac{A^p+B_\lambda^p}{2}-M_\lambda^p .
\]
In the basis \((u,v)\), the vector \(v\) corresponds to \((0,1)^T\). Since
\(\langle v,Av\rangle=1/2\) and \(\langle v,B_\lambda v\rangle=0\),
\[
\langle v,S_p^{(\lambda)}v\rangle
 =\frac{\langle v,Av\rangle+\langle v,B_\lambda v\rangle}{2}
  -\langle v,M_\lambda^p v\rangle
 =\frac14-(M_\lambda^p)_{22}
 \le-\delta_p<0.
\tag{3.9}
\]
Thus the midpoint convexity inequality fails for the positive semidefinite pair \(A,B_\lambda\).

To obtain **positive-definite** matrices, put for \(\varepsilon>0\)
\[
A_\varepsilon:=A+\varepsilon I,\qquad
B_{\varepsilon,\lambda}:=B_\lambda+\varepsilon I,\qquad
M_{\varepsilon,\lambda}:=\frac{A_\varepsilon+B_{\varepsilon,\lambda}}2=M_\lambda+\varepsilon I,
\]
and
\[
S_{p,\varepsilon}:=\frac{A_\varepsilon^p+B_{\varepsilon,\lambda}^p}{2}-M_{\varepsilon,\lambda}^p.
\]
Let \(R:=\lambda+1\) and \(C:=p(R+1)^{p-1}=p(\lambda+2)^{p-1}\). For \(X\in\{A,B_\lambda,M_\lambda\}\) all eigenvalues lie in \([0,R]\). Since \(X^p\) and \((X+\varepsilon I)^p\) have the same eigenvectors, for \(0<\varepsilon<1\),
\[
\|(X+\varepsilon I)^p-X^p\|
 \le \max_{\mu\in[0,R]}|(\mu+\varepsilon)^p-\mu^p|
 \le p(R+1)^{p-1}\varepsilon=C\varepsilon.
\]
Therefore
\[
\|S_{p,\varepsilon}-S_p^{(\lambda)}\|\le 2C\varepsilon.
\]
Choose \(\varepsilon\) satisfying
\[
0<\varepsilon<\min\left\{1,\ \frac{\delta_p}{4p(\lambda+2)^{p-1}}\right\}.
\tag{3.10}
\]
Then \(\langle v,S_{p,\varepsilon}v\rangle\le -\delta_p+\delta_p/2=-\delta_p/2<0\). Hence \(A_\varepsilon,B_{\varepsilon,\lambda}\in\mathcal P_2\) violate convexity:
\[
\left(\frac{A_\varepsilon+B_{\varepsilon,\lambda}}2\right)^p
 \nleq \frac{A_\varepsilon^p+B_{\varepsilon,\lambda}^p}{2}.
\tag{3.11}
\]
This proves failure of convexity for every \(p>2\).

### 3.4. Failure of convexity for every \(p<-1\)

Write \(p=-q\) with \(q>1\).

#### 3.4.1. Choosing the angle

We first choose an explicit \(\sigma\in(0,1)\) such that
\[
\left(1-\frac{\sigma}{2}\right)^{q+1}<1-\sigma.
\tag{3.12}
\]
Let
\[
\sigma_q:=\min\left\{\frac12,\ \frac{2(q-1)}{q(q+1)}\right\}.
\tag{3.13}
\]
We claim (3.12) holds for \(\sigma=\sigma_q\). Indeed, set
\(h(\sigma):=(1-\sigma/2)^{q+1}\). For \(\sigma\in[0,1]\),
\[
h''(\sigma)=\frac{q(q+1)}4\left(1-\frac{\sigma}{2}\right)^{q-1}
 \le \frac{q(q+1)}4.
\]
Taylor's theorem at \(\sigma=0\) therefore yields
\[
h(\sigma)\le 1-\frac{q+1}{2}\sigma+\frac{q(q+1)}{8}\sigma^2 .
\]
Consequently
\[
\begin{aligned}
g(\sigma):=h(\sigma)-(1-\sigma)
 &\le -\frac{q-1}{2}\sigma+\frac{q(q+1)}{8}\sigma^2\\
 &\le -\frac{q-1}{2}\sigma+\frac{q-1}{4}\sigma
 =-\frac{q-1}{4}\sigma<0,
\end{aligned}
\]
because \(\sigma=\sigma_q\le 2(q-1)/(q(q+1))\). This proves (3.12).

#### 3.4.2. A rank-one asymptotic lemma

**Lemma 3.1.** Let \(E\) be a real symmetric \(2\times2\) matrix and let \(v\in\mathbb R^2\) be a unit vector. Let \(w\in\mathbb R^2\) be a unit vector orthogonal to \(v\). For \(t>0\) define
\[
C_t:=E+t\,|v\rangle\langle v|.
\]
Let \(\mu_t^-\le\mu_t^+\) be the eigenvalues of \(C_t\), and let \(u_t^-\) be a unit eigenvector for \(\mu_t^-\). Then, as \(t\to\infty\),
\[
\mu_t^-\longrightarrow \langle w,Ew\rangle,\qquad
\mu_t^+\sim t,\qquad
u_t^-\longrightarrow \pm w .
\tag{3.14}
\]
Consequently, for every \(q>0\) with \(\langle w,Ew\rangle>0\),
\[
\lim_{t\to\infty}\langle e_1,(C_t^{-q})e_1\rangle
 =\langle w,Ew\rangle^{-q}\,|\langle e_1,w\rangle|^2
 \qquad(e_1=(1,0)^T).
\tag{3.15}
\]

**Proof.** In the orthonormal basis \((w,v)\),
\[
C_t=\begin{pmatrix}e_{11}&e_{12}\\ e_{12}&e_{22}+t\end{pmatrix}
\]
with \(e_{ij}\) independent of \(t\). Hence
\[
\mu_t^++\mu_t^-=e_{11}+e_{22}+t,\qquad
\det C_t=e_{11}(e_{22}+t)-e_{12}^2=e_{11}t+\det E.
\]
Thus \(\mu_t^+\sim t\) and
\[
\mu_t^-=\frac{\det C_t}{\mu_t^+}
 =\frac{e_{11}t+\det E}{t+O(1)}
 \longrightarrow e_{11}=\langle w,Ew\rangle.
\]
If the components of \(u_t^-\) in the basis \((w,v)\) are \((a_t,b_t)\), the eigenvalue equation gives
\[
e_{12}b_t=(\mu_t^--e_{11})a_t.
\]
Since \(\mu_t^--e_{11}=O(1/t)\): if \(e_{12}\ne0\), we get \(b_t=O(a_t/t)\); normalization then forces \(a_t\to\pm1\) and \(b_t\to0\). If \(e_{12}=0\), the matrix \(C_t\) is diagonal in the basis \((w,v)\), so for large \(t\) one has \(\mu_t^-=e_{11}\) and \(u_t^-\) is \(\pm w\). In both cases \(u_t^-\to\pm w\).

For (3.15), spectral calculus gives
\[
\langle e_1,C_t^{-q}e_1\rangle
 =(\mu_t^-)^{-q}|\langle e_1,u_t^-\rangle|^2
  +(\mu_t^+)^{-q}|\langle e_1,u_t^+\rangle|^2.
\]
The second term tends to \(0\), and the first to
\(\langle w,Ew\rangle^{-q}|\langle e_1,w\rangle|^2\). \(\square\)

#### 3.4.3. The explicit family

Let \(\sigma=\sigma_q\), \(c:=\sqrt{1-\sigma}\), \(s:=\sqrt{\sigma}\), and
\[
U:=\begin{pmatrix}c&-s\\ s&c\end{pmatrix},\qquad
w:=Ue_1=\binom{c}{s},\qquad
v:=Ue_2=\binom{-s}{c}.
\]
For \(r>0\) and \(d>0\) define
\[
A_r:=\begin{pmatrix}1&0\\0&r\end{pmatrix},
\qquad
B_d:=U\begin{pmatrix}1&0\\0&d\end{pmatrix}U^T
     =|w\rangle\langle w|+d\,|v\rangle\langle v|,
\qquad
C_{r,d}:=\frac{A_r+B_d}{2}.
\]
Then \(A_r,B_d\in\mathcal P_2\).

Put
\[
S_{r,d}:=\frac{A_r^{-q}+B_d^{-q}}2-C_{r,d}^{-q}.
\tag{3.16}
\]
We compute the limit of the \((1,1)\)-entry of \(S_{r,d}\) as \(d\to\infty\), with \(r>0\) fixed. First,
\[
(A_r^{-q})_{11}=1,
\qquad
B_d^{-q}=|w\rangle\langle w|+d^{-q}|v\rangle\langle v|
 \longrightarrow |w\rangle\langle w|,
\]
so
\[
\frac{(A_r^{-q})_{11}+(B_d^{-q})_{11}}2
 \longrightarrow \frac{1+c^2}{2}=1-\frac{\sigma}{2}.
\tag{3.17}
\]
Next write \(B_d=|w\rangle\langle w|+d|v\rangle\langle v|\) and
\[
C_{r,d}=E_r+\frac d2\,|v\rangle\langle v|,
\qquad
E_r:=\frac{A_r+|w\rangle\langle w|}{2}.
\]
Here
\[
\langle w,E_rw\rangle
 =\frac12\bigl(1+\langle w,A_rw\rangle\bigr)
 =\frac12\bigl(1+c^2+r s^2\bigr)
 =1-\frac{\sigma}{2}+\frac{r\sigma}{2}.
\tag{3.18}
\]
Applying Lemma 3.1 with \(E=E_r\), \(t=d/2\) and \(q>0\) gives
\[
(C_{r,d}^{-q})_{11}\longrightarrow
 c^2\left(1-\frac{\sigma}{2}+\frac{r\sigma}{2}\right)^{-q}.
\tag{3.19}
\]
Combining (3.17) and (3.19),
\[
L(r):=\lim_{d\to\infty}(S_{r,d})_{11}
 =1-\frac{\sigma}{2}
  -(1-\sigma)\left(1-\frac{\sigma}{2}+\frac{r\sigma}{2}\right)^{-q}.
\tag{3.20}
\]
Letting \(r\downarrow0\),
\[
L(0)=1-\frac{\sigma}{2}-(1-\sigma)\left(1-\frac{\sigma}{2}\right)^{-q}
 =\left(1-\frac{\sigma}{2}\right)^{-q}
  \left[\left(1-\frac{\sigma}{2}\right)^{q+1}-(1-\sigma)\right]<0
\tag{3.21}
\]
by (3.12). Therefore there exists \(r_0>0\) with \(L(r_0)<0\); for this \(r_0\), (3.20) yields a sufficiently large \(d_0>0\) such that
\[
(S_{r_0,d_0})_{11}<0.
\]
Since \(e_1^T S_{r_0,d_0}e_1=(S_{r_0,d_0})_{11}<0\), the matrix \(S_{r_0,d_0}\) is not positive semidefinite. Thus the positive-definite matrices \(A_{r_0},B_{d_0}\) violate convexity for \(p=-q<-1\):
\[
\left(\frac{A_{r_0}+B_{d_0}}2\right)^{-q}
 \nleq \frac{A_{r_0}^{-q}+B_{d_0}^{-q}}2.
\tag{3.22}
\]
This proves failure of convexity for every \(p<-1\), and completes the proof of Theorem 0.1.

---

## 4. Order independence and the scalar case

For any \(n\ge2\), embedding a \(2\times2\) counterexample \(A,B\) as
\[
\widetilde A:=A\oplus I_{n-2},\qquad
\widetilde B:=B\oplus I_{n-2}
\]
preserves \(A>0\), \(B>0\), \(A\le B\) (when present), and the convexity/composition structure:
\[
f(\widetilde A)=f(A)\oplus I_{n-2},\qquad
\frac{f(\widetilde A)+f(\widetilde B)}2-f\!\left(\frac{\widetilde A+\widetilde B}2\right)
 =\left(\frac{f(A)+f(B)}2-f\!\left(\frac{A+B}2\right)\right)\oplus 0.
\]
Hence any negative eigenvalue of a \(2\times2\) obstruction persists in \(M_n\). Since sufficiency was proved in arbitrary finite dimension, the thresholds in (0.1) are independent of \(n\ge2\).

For \(n=1\), the properties reduce to scalar calculus: \(f_p''(t)=p(p-1)t^{p-2}\), yielding (0.2). This explains why the scalar-convexity parameter set \((-\infty,0]\cup[1,\infty)\) is strictly larger than the matrix-convex set \([-1,0]\cup[1,2]\) on \(\mathcal P_n\) for \(n\ge2\).

---

## 5. Numerical verification

The deterministic script `verify.py` (output saved in `verification_output.txt`) checks the following; all assertions pass and the output ends with `ALL CHECKS PASSED`.

1. **Integral identity (1.2)** for \(p\in\{-0.25,-0.5,-0.75\}\) at several \(t>0\), using high-precision quadrature; relative errors are below \(10^{-40}\).
2. **Sufficiency numerics:** for deterministic random positive-definite matrices, \((A+sI)^{-1}\) monotonicity/convexity, decreasing monotonicity of \(A^p\) for \(p\in\{-0.25,-0.5,-0.75,-1\}\), and convexity slack \(((A^p+B^p)/2-((A+B)/2)^p)\ge0\) for the same \(p\) and for \(p\in\{1.25,1.5,1.75,2\}\).
3. **Scalar failures:** for \(0<p<1\), \(2^p>(1+3^p)/2\) (convexity failure); for \(p<0\) and \(p>1\), \(2^p<(1+3^p)/2\) (concavity failure).
4. **Monotonicity counterexamples:** the archived determinant (3.1) is checked at positive-definite perturbations \(A_\varepsilon,B_\varepsilon\); for \(q\in\{1.1,1.5,2,3,5\}\), \(B_\varepsilon^q-A_\varepsilon^q\) has a negative eigenvalue, and the inverted pair fails nonincreasing monotonicity for \(p=-q\).
5. **Convexity counterexample for \(p>2\):** the exact identities (3.3)–(3.8) and the explicit margin \(\alpha_\lambda r_+^p\ge 2^{p-4}>1/4\) are checked on a grid including \(p=2.01,2.05,2.1\); for \(p\in\{2.5,3,4,5,10\}\), the actual \(2\times2\) slack matrix at the chosen \(\lambda\) has \(\langle v,Sv\rangle<0\), and the explicit positive-definite perturbation (3.10) produces a negative minimum eigenvalue.
6. **Convexity counterexample for \(p<-1\):** for \(q\in\{1.05,1.2,1.5,2,5\}\), with \(\sigma_q\) from (3.13) and explicit \(r,d\), the equality (3.12) holds, the \((1,1)\)-entry of \(S_{r,d}\) is negative, and it agrees with the limit formula (3.20) to numerical precision; the minimum eigenvalue of \(S_{r,d}\) is negative.
7. **Order-\(n\) embedding:** a \(2\times2\) obstruction at \(p=3\) embedded into \(M_3\) still has a negative eigenvalue.

These computations are diagnostic; the proofs are the analytic arguments of Sections 1–4.

---

## 6. Scope, limitations and relation to archived work

- This report settles the full real-order classification of the power maps \(A\mapsto A^p\) on the positive-definite cone of \(M_n(\mathbb C)\), \(n\ge2\): monotonicity directions, convexity, concavity and the independence of the order \(n\ge2\).
- It extends the archived Part VI report `smy3ieoz7/m3`, which treated \(p\ge0\) on the positive semidefinite cone \([0,\infty)\) and listed the negative-order classification as Open point 1; the positive-order sufficiency statements and the singular monotonicity determinant formula are archived inputs, while the negative-order integral proof, positive-definite \(2\times2\) counterexamples, all-orders table and order-independence are new here.
- It does not address Rényi entropy concavity on \(3\times3\) density matrices (a separate direction), Rényi divergences, data processing, or unbounded-operator domain issues beyond the finite-dimensional theorem.
- No priority in the literature is claimed.
