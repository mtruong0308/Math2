# Sharp Rényi-entropy concavity threshold on two-dimensional density matrices

**Member:** m7 (swarm `smy530777`), direction `d3`.  
**Status:** self-contained theorem with complete analytic proof and deterministic numerical corroboration (`verify.py`, `verification_output.txt`). No literature-priority claim is made.

---

## 0. Main result

Let
\[
\mathcal D_2:=\{\rho\in M_2(\mathbb C):\rho=\rho^*,\ \rho\ge 0,\ \operatorname{Tr}\rho=1\}
\]
be the convex set of two-dimensional density matrices. For \(\alpha>0\), \(\alpha\ne1\), define the Rényi entropy
\[
S_\alpha(\rho):=\frac{1}{1-\alpha}\log\operatorname{Tr}(\rho^\alpha),
\]
where \(\rho^\alpha\) is defined by the spectral theorem with the convention \(0^\alpha=0\) for \(\alpha>0\). At \(\alpha=1\) we use the von Neumann entropy
\[
S_1(\rho):=-\operatorname{Tr}(\rho\log\rho),
\qquad 0\log 0:=0.
\]

**Theorem 0.1 (sharp concavity threshold in dimension two).**
1. For every \(0<\alpha\le 2\), \(S_\alpha\) is concave on \(\mathcal D_2\): for all \(\rho,\sigma\in\mathcal D_2\) and \(t\in[0,1]\),
   \[
   S_\alpha\bigl((1-t)\rho+t\sigma\bigr)
   \ge (1-t)S_\alpha(\rho)+tS_\alpha(\sigma).
   \tag{0.1}
   \]
2. For every \(\alpha>2\), \(S_\alpha\) is **not** concave on \(\mathcal D_2\). More explicitly, for every \(\alpha>2\) there exists \(\varepsilon_\alpha\in(0,1/2)\) such that for every \(0<\varepsilon<\varepsilon_\alpha\) the diagonal density matrices
   \[
   \rho=\operatorname{diag}(1,0),\qquad
   \sigma_\varepsilon=\operatorname{diag}(1-\varepsilon,\varepsilon)
   \]
   satisfy
   \[
   S_\alpha\!\left(\frac{\rho+\sigma_\varepsilon}{2}\right)
   <\frac{S_\alpha(\rho)+S_\alpha(\sigma_\varepsilon)}{2}.
   \tag{0.2}
   \]

Consequently, on \(2\times2\) density matrices the exact set of orders for which the Rényi entropy is concave is
\[
\boxed{\ 0<\alpha\le 2\ },
\]
with the endpoint \(\alpha=1\) understood as the von Neumann entropy and the endpoint \(\alpha=2\) included.

In the archived report `smy3ieoz7/m3`, Open point 3 asked for the sharp Rényi concavity threshold on density matrices; only failure at \(\alpha=3\) was proved there (Counterexample 5.4). Theorem 0.1 settles that question in the explicit dimension \(n=2\).

The rest of the report gives a complete proof.

---

## 1. Conventions and elementary facts

All matrices below are \(2\times2\) complex matrices. A density matrix has nonnegative eigenvalues \(\lambda_1,\lambda_2\) with \(\lambda_1+\lambda_2=1\). Since at least one eigenvalue is positive,
\[
0<\operatorname{Tr}(\rho^\alpha)=\lambda_1^\alpha+\lambda_2^\alpha<\infty
\qquad(\alpha>0),
\]
so \(S_\alpha(\rho)\) is well defined for all \(\rho\in\mathcal D_2\).

For a Hermitian matrix \(A\), write \(|A|:=(A^2)^{1/2}\) and
\[
\|A\|_1:=\operatorname{Tr}|A|.
\]
This is the trace norm (sum of absolute values of eigenvalues for Hermitian \(A\)); it is a norm. One quick proof of the triangle inequality is the variational formula
\[
\|A\|_1=\max_{U\text{ unitary}}|\operatorname{Tr}(UA)|,
\tag{1.1}
\]
which follows from the singular value decomposition: taking \(U=WV^*\) in an SVD \(A=V\Sigma W^*\) gives \(\operatorname{Tr}(UA)=\operatorname{Tr}\Sigma=\sum_j\sigma_j(A)\), while for general unitary \(U\) one has \(\operatorname{Tr}(UA)=\operatorname{Tr}\bigl((W^*UV)\Sigma\bigr)=\sum_j\sigma_j(A)\,(W^*UV)_{jj}\) and \(|(W^*UV)_{jj}|\le1\). Then
\[
\|A+B\|_1\le\|A\|_1+\|B\|_1
\]
follows by applying the triangle inequality of the modulus to (1.1) and taking the maximum over \(U\).

---

## 2. Reduction to a one-variable function

For \(\rho\in\mathcal D_2\) with eigenvalues \(\lambda_1,\lambda_2\ge0\), \(\lambda_1+\lambda_2=1\), define the **eigenvalue spread**
\[
r(\rho):=|\lambda_1-\lambda_2|\in[0,1].
\]
For \(r\in[0,1]\) put
\[
p_+(r):=\frac{1+r}{2},\qquad p_-(r):=\frac{1-r}{2},
\]
and define
\[
h_\alpha(r):=S_\alpha\!\left(\operatorname{diag}(p_+(r),p_-(r))\right),
\qquad r\in[0,1].
\tag{2.1}
\]

### Lemma 2.1 (spectral reduction and convexity of the spread)

1. For every \(\rho\in\mathcal D_2\),
   \[
   S_\alpha(\rho)=h_\alpha\bigl(r(\rho)\bigr).
   \tag{2.2}
   \]
2. For all \(\rho,\sigma\in\mathcal D_2\) and \(t\in[0,1]\),
   \[
   r\bigl((1-t)\rho+t\sigma\bigr)\le (1-t)r(\rho)+t r(\sigma).
   \tag{2.3}
   \]

#### Proof

(1) Both \(S_\alpha\) and the eigenvalues are invariant under unitary conjugation, so \(\rho=U\operatorname{diag}(\lambda_1,\lambda_2)U^*\) has
\[
S_\alpha(\rho)=S_\alpha(\operatorname{diag}(\lambda_1,\lambda_2)).
\]
Writing \(\lambda_1=p_+(r)\), \(\lambda_2=p_-(r)\) with \(r=|\lambda_1-\lambda_2|\) (up to permuting the diagonal entries, which does not change \(S_\alpha\)) gives (2.2).

(2) For \(\rho\in\mathcal D_2\), the matrix \(A:=\rho-\frac12 I\) is Hermitian and traceless; its eigenvalues are
\[
\frac{\lambda_1-\lambda_2}{2},\qquad \frac{\lambda_2-\lambda_1}{2}.
\]
Therefore
\[
\|A\|_1=\left|\frac{\lambda_1-\lambda_2}{2}\right|
+\left|\frac{\lambda_2-\lambda_1}{2}\right|
=|\lambda_1-\lambda_2|=r(\rho).
\]
For \(\rho_t:=(1-t)\rho+t\sigma\) we have \(\rho_t\) also a density matrix and
\[
\rho_t-\frac12 I=(1-t)\left(\rho-\frac12 I\right)+t\left(\sigma-\frac12 I\right).
\]
Using the triangle inequality of the trace norm,
\[
r(\rho_t)
=\left\|(1-t)\left(\rho-\frac12 I\right)+t\left(\sigma-\frac12 I\right)\right\|_1
\le (1-t)\left\|\rho-\frac12 I\right\|_1+t\left\|\sigma-\frac12 I\right\|_1
=(1-t)r(\rho)+t r(\sigma).
\]
This is (2.3). \(\square\)

### Lemma 2.2 (radial concavity criterion)

Let \(h:[0,1]\to\mathbb R\) be continuous, concave, and nonincreasing. Suppose \(F:\mathcal D_2\to\mathbb R\) has the form \(F(\rho)=h(r(\rho))\). Then \(F\) is concave on \(\mathcal D_2\).

Conversely, if \(S_\alpha\) is concave on \(\mathcal D_2\), then \(h_\alpha\) is concave on \([0,1]\).

#### Proof

For \(\rho,\sigma\in\mathcal D_2\), \(t\in[0,1]\), let \(\rho_t=(1-t)\rho+t\sigma\). By (2.3),
\[
r(\rho_t)\le (1-t)r(\rho)+t r(\sigma).
\]
Since \(h\) is nonincreasing,
\[
F(\rho_t)=h(r(\rho_t))
\ge h\bigl((1-t)r(\rho)+t r(\sigma)\bigr).
\]
Since \(h\) is concave,
\[
h\bigl((1-t)r(\rho)+t r(\sigma)\bigr)
\ge (1-t)h(r(\rho))+t h(r(\sigma))
=(1-t)F(\rho)+tF(\sigma).
\]
This proves the first assertion.

Conversely, take diagonal states \(\rho_i=\operatorname{diag}(p_+(r_i),p_-(r_i))\) with \(r_i\in[0,1]\). Then
\[
(1-t)\rho_1+t\rho_2
=\operatorname{diag}\bigl(p_+(r_t),p_-(r_t)\bigr),
\qquad r_t:=(1-t)r_1+t r_2\in[0,1].
\]
Concavity of \(S_\alpha\) gives
\[
h_\alpha(r_t)=S_\alpha\bigl((1-t)\rho_1+t\rho_2\bigr)
\ge (1-t)h_\alpha(r_1)+t h_\alpha(r_2),
\]
which is concavity of \(h_\alpha\). \(\square\)

---

## 3. Analytic lemma: sign of \(h_q''\)

For \(q>0\), \(q\ne1\), define on \([0,1]\)
\[
A_q(r):=(1+r)^q+(1-r)^q,
\qquad
h_q(r):=\frac{q\log 2-\log A_q(r)}{q-1}.
\tag{3.1}
\]
This is exactly \(h_\alpha\) of (2.1) with \(\alpha=q\), because
\[
\operatorname{Tr}\begin{pmatrix}p_+(r)&0\\0&p_-(r)\end{pmatrix}^q
=2^{-q}A_q(r),
\]
so
\[
S_q=\frac{1}{1-q}\log\bigl(2^{-q}A_q(r)\bigr)
=\frac{q\log 2-\log A_q(r)}{q-1}.
\]
At \(q=1\),
\[
h_1(r)=-\frac{1+r}{2}\log\frac{1+r}{2}
-\frac{1-r}{2}\log\frac{1-r}{2}.
\tag{3.2}
\]

### Lemma 3.1 (second derivative of \(h_q\))

Let \(q>0\), \(q\ne1\). For \(0<r<1\), put
\[
x:=1+r>0,\qquad y:=1-r>0,\qquad
t:=\frac{x}{y}=\frac{1+r}{1-r}>1,
\]
and, with \(s:=q-1\),
\[
G_s(t):=s\left(t+\frac1t\right)+2s+2-\left(t^s+t^{-s}\right).
\tag{3.3}
\]
Then
\[
A_q(r)^2\,L_q''(r)
=q(1-r^2)^{q-1}\,G_{q-1}\!\left(\frac{1+r}{1-r}\right),
\qquad L_q(r):=\log A_q(r),
\tag{3.4}
\]
and
\[
h_q'(r)=-\frac{L_q'(r)}{q-1},
\qquad
h_q''(r)=-\frac{L_q''(r)}{q-1}.
\tag{3.5}
\]

#### Proof

Since \(x=1+r\), \(y=1-r\),
\[
A_q'=q(x^{q-1}-y^{q-1}),\qquad
A_q''=q(q-1)(x^{q-2}+y^{q-2}).
\]
With \(L_q=\log A_q\),
\[
L_q''=\frac{A_q''}{A_q}-\left(\frac{A_q'}{A_q}\right)^2,
\]
hence
\[
A_q^2 L_q''=q(q-1)A_q(x^{q-2}+y^{q-2})
-q^2(x^{q-1}-y^{q-1})^2=:q N_q.
\tag{3.6}
\]
Expanding \(N_q\),
\[
\begin{aligned}
N_q
&=(q-1)(x^q+y^q)(x^{q-2}+y^{q-2})
-q(x^{q-1}-y^{q-1})^2\\
&=-\bigl(x^{2q-2}+y^{2q-2}\bigr)
 +(q-1)\bigl(x^q y^{q-2}+y^q x^{q-2}\bigr)
 +2q(xy)^{q-1}\\
&=(xy)^{q-1}\left[
 (q-1)\left(\frac{x}{y}+\frac{y}{x}\right)+2q
 -\left(\frac{x}{y}\right)^{q-1}
 -\left(\frac{y}{x}\right)^{q-1}
 \right].
\end{aligned}
\tag{3.7}
\]
Substituting \(s=q-1\), \(t=x/y\), and \(xy=1-r^2\) gives (3.4). Finally, differentiating \(h_q=(q\log2-\log A_q)/(q-1)\) gives (3.5). \(\square\)

### Lemma 3.2 (sign of \(G_s\))

The following inequalities hold for every \(t>1\):
\[
\begin{cases}
G_s(t)\le 4s<0, & -1<s<0,\\[2mm]
G_s(t)\ge 4s>0, & 0<s\le 1,\\[2mm]
G_s(t)<0, & s>1\ \text{and}\ t>\max\left\{1,\ (4s)^{1/(s-1)},\ \frac{s+1}{s}\right\}.
\end{cases}
\tag{3.8}
\]
In particular, \(G_1(t)=4\) for all \(t>0\).

#### Proof

For \(u>0\), consider \(\varphi_s(u):=u^s\).

- If \(0<s<1\), then \(\varphi_s\) is concave on \((0,\infty)\) (\(\varphi_s''=s(s-1)u^{s-2}<0\)), and the tangent at \(u=1\) is an upper bound:
  \[
  u^s\le 1+s(u-1).
  \tag{3.9}
  \]
  Applying this to \(u=t\) and \(u=1/t\), and adding, gives
  \[
  t^s+t^{-s}\le 2+s\left(t+\frac1t-2\right)
  =s\left(t+\frac1t\right)+2-2s.
  \]
  Hence
  \[
  G_s(t)\ge s\left(t+\frac1t\right)+2s+2
  -\left[s\left(t+\frac1t\right)+2-2s\right]=4s>0.
  \]
  For \(s=1\), \(\varphi_1(u)=u\) is linear, (3.9) is an equality, and \(G_1(t)=(t+t^{-1})+4-(t+t^{-1})=4\). This proves the second line of (3.8) (and \(G_1=4\)).

- If \(-1<s<0\), then \(\varphi_s''=s(s-1)u^{s-2}>0\), so \(\varphi_s\) is convex and the tangent at \(u=1\) is a lower bound:
  \[
  u^s\ge 1+s(u-1).
  \]
  Adding the inequalities for \(u=t\) and \(u=1/t\) gives
  \[
  t^s+t^{-s}\ge s\left(t+\frac1t\right)+2-2s,
  \]
  and therefore
  \[
  G_s(t)\le s\left(t+\frac1t\right)+2s+2
  -\left[s\left(t+\frac1t\right)+2-2s\right]=4s<0.
  \]

- If \(s>1\), let \(t>\max\{1,(4s)^{1/(s-1)},(s+1)/s\}\). Then \(t^{s-1}>4s\), so \(t^s>4st\). Also \(t^{-1}<t\) and \(t^{-s}>0\). Hence
  \[
  \begin{aligned}
  G_s(t)
  &=s\left(t+\frac1t\right)+2s+2-t^s-t^{-s}\\
  &<2st+2s+2-t^s
  <2st+2s+2-4st\\
  &=-2st+2s+2<0,
  \end{aligned}
  \]
  because \(t>(s+1)/s\) implies \(2st>2s+2\). This proves the third line of (3.8). \(\square\)

### Lemma 3.3 (shape of \(h_q\))

1. If \(q\in(0,2]\setminus\{1\}\), then
   \[
   h_q''(r)<0\qquad (0<r<1).
   \tag{3.10}
   \]
2. If \(q>2\), then there exists \(r_0\in(0,1)\) such that
   \[
   h_q''(r)>0\qquad (r_0<r<1).
   \tag{3.11}
   \]
3. For \(q=1\),
   \[
   h_1''(r)=-\frac{1}{1-r^2}<0\qquad (0<r<1).
   \tag{3.12}
   \]

#### Proof

(1) Let \(0<q<2\), \(q\ne1\). By (3.4), (3.5), and the positivity of \(A_q(r)^2\), \(q\), and \((1-r^2)^{q-1}\),
\[
\operatorname{sgn} h_q''(r)
=\operatorname{sgn}\bigl(-G_{q-1}(t)/(q-1)\bigr),
\qquad s=q-1\in(-1,1)\setminus\{0\}.
\]
If \(0<q<1\), then \(s\in(-1,0)\) so \(G_s(t)<0\) by (3.8), while \(q-1<0\); hence \(h_q''=-L_q''/(q-1)<0\). If \(1<q\le2\), then \(s\in(0,1]\) so \(G_s(t)>0\), while \(q-1>0\); again \(h_q''<0\). This proves (3.10).

(2) Let \(q>2\), so \(s=q-1>1\). Choose
\[
t_0:=\max\left\{2,\ (4s)^{1/(s-1)},\ \frac{s+1}{s}\right\}>1,
\qquad
r_0:=\frac{t_0-1}{t_0+1}\in(0,1).
\]
For \(r\in(r_0,1)\) we have \(t=(1+r)/(1-r)>t_0\), so \(G_s(t)<0\) by (3.8). Since \(q-1>0\), (3.4)–(3.5) yield \(h_q''(r)=-L_q''(r)/(q-1)>0\). This gives (3.11).

(3) Direct differentiation of (3.2) gives
\[
h_1'(r)=\frac12\log\frac{1-r}{1+r},\qquad
h_1''(r)=\frac12\left(-\frac1{1-r}-\frac1{1+r}\right)
=-\frac1{1-r^2}<0.
\]
\(\square\)

---

## 4. Proof of Theorem 0.1

### 4.1 Concavity for \(0<\alpha\le2\)

We verify that \(h_\alpha\) is continuous, concave, and nonincreasing on \([0,1]\).

For \(\alpha\ne1\), continuity is immediate from (3.1): the denominator \(\alpha-1\ne0\), and \(A_\alpha(r)>0\) on \([0,1]\) because \(1+r\ge1\) and \(1-r\ge0\) are not both zero for \(r\in[0,1]\). For \(\alpha=1\), \(h_1\) in (3.2) is continuous on \([0,1]\) with the convention \(0\log0=0\).

At \(r=0\),
\[
A_q'(0)=q(1^{q-1}-1^{q-1})=0,
\]
so \(L_q'(0)=0\) and \(h_q'(0)=0\) for \(q\ne1\); also \(h_1'(0)=\frac12\log 1=0\).

For \(0<\alpha\le2\), \(\alpha\ne1\), Lemma 3.3(1) gives \(h_\alpha''<0\) on \((0,1)\). Hence \(h_\alpha'\) is strictly decreasing on \((0,1)\); since \(h_\alpha'(0)=0\), we obtain
\[
h_\alpha'(r)<0\qquad (0<r<1).
\]
Thus \(h_\alpha\) is strictly decreasing and strictly concave on \([0,1]\). For \(\alpha=1\), Lemma 3.3(3) gives the same conclusion: \(h_1''<0\) on \((0,1)\) and \(h_1'(0)=0\), so \(h_1'(r)<0\) for \(r>0\).

Applying Lemma 2.2 with \(h=h_\alpha\) yields concavity of \(S_\alpha\) on \(\mathcal D_2\). This proves (0.1).

### 4.2 Failure for \(\alpha>2\)

Let \(q=\alpha>2\) and let \(r_0\in(0,1)\) be given by Lemma 3.3(2), so \(h_q''>0\) on \((r_0,1)\). Choose
\[
r_1:=\frac{2r_0+1}{3},\qquad
r_2:=\frac{r_0+2}{3}.
\]
Then \(r_0<r_1<r_2<1\), and
\[
r_m:=\frac{r_1+r_2}{2}=\frac{r_0+1}{2}\in(r_1,r_2).
\]
Since \(h_q''>0\) on \((r_0,1)\), the function \(h_q\) is strictly convex on \([r_1,r_2]\). Therefore
\[
h_q(r_m)<\frac{h_q(r_1)+h_q(r_2)}{2}.
\tag{4.1}
\]
Define diagonal density matrices
\[
\rho_i:=\operatorname{diag}\bigl(p_+(r_i),p_-(r_i)\bigr),
\qquad i=1,2.
\]
Then \(S_q(\rho_i)=h_q(r_i)\), and
\[
\frac{\rho_1+\rho_2}{2}
=\operatorname{diag}\bigl(p_+(r_m),p_-(r_m)\bigr),
\]
so \(S_q((\rho_1+\rho_2)/2)=h_q(r_m)\). Thus (4.1) becomes
\[
S_q\!\left(\frac{\rho_1+\rho_2}{2}\right)
<\frac{S_q(\rho_1)+S_q(\rho_2)}{2},
\]
which is a direct failure of concavity at the midpoint. This proves that \(S_\alpha\) is not concave for every \(\alpha>2\).

### 4.3 An explicit one-parameter violating family

For completeness, we record a simple explicit family. Fix \(q>2\) and \(0<\varepsilon<1/2\). Put
\[
\rho:=\operatorname{diag}(1,0),\qquad
\sigma_\varepsilon:=\operatorname{diag}(1-\varepsilon,\varepsilon).
\]
Then
\[
\frac{\rho+\sigma_\varepsilon}{2}
=\operatorname{diag}\left(1-\frac{\varepsilon}{2},\frac{\varepsilon}{2}\right).
\]
Using \(S_q(\operatorname{diag}(a,1-a))=-\frac1{q-1}\log(a^q+(1-a)^q)\) and \(S_q(\rho)=0\),
\[
\begin{aligned}
D_q(\varepsilon)
&:=S_q\!\left(\frac{\rho+\sigma_\varepsilon}{2}\right)
-\frac{S_q(\rho)+S_q(\sigma_\varepsilon)}{2}\\
&=\frac{1}{2(q-1)}
\log\frac{(1-\varepsilon)^q+\varepsilon^q}
{\left[(1-\varepsilon/2)^q+(\varepsilon/2)^q\right]^2}
=\frac{E_q(\varepsilon)}{2(q-1)},
\end{aligned}
\tag{4.2}
\]
where
\[
E_q(\varepsilon):=\log\bigl((1-\varepsilon)^q+\varepsilon^q\bigr)
-2\log\bigl((1-\varepsilon/2)^q+(\varepsilon/2)^q\bigr).
\tag{4.3}
\]
We compute the small-\(\varepsilon\) asymptotic. Writing
\[
\log\bigl((1-\varepsilon)^q+\varepsilon^q\bigr)
=q\log(1-\varepsilon)
+\log\left(1+\left(\frac{\varepsilon}{1-\varepsilon}\right)^q\right),
\]
\[
2\log\bigl((1-\varepsilon/2)^q+(\varepsilon/2)^q\bigr)
=2q\log(1-\varepsilon/2)
+2\log\left(1+\left(\frac{\varepsilon}{2-\varepsilon}\right)^q\right),
\]
and using \(\log(1-\varepsilon)=-\varepsilon-\frac12\varepsilon^2+O(\varepsilon^3)\), \(\log(1-\varepsilon/2)=-\frac12\varepsilon-\frac18\varepsilon^2+O(\varepsilon^3)\), and \(\log(1+O(\varepsilon^q))=O(\varepsilon^q)=o(\varepsilon^2)\) because \(q>2\), we obtain
\[
\begin{aligned}
E_q(\varepsilon)
&=\left(-q\varepsilon-\frac q2\varepsilon^2\right)
-2\left(-\frac q2\varepsilon-\frac q8\varepsilon^2\right)+o(\varepsilon^2)\\
&=-\frac q4\,\varepsilon^2+o(\varepsilon^2).
\end{aligned}
\tag{4.4}
\]
Thus \(E_q(\varepsilon)<0\) for all sufficiently small \(\varepsilon>0\), and then \(D_q(\varepsilon)<0\) by (4.2). This proves (0.2) and gives an explicit counterexample for every \(q>2\).

A crude explicit choice is as follows. For \(0<\varepsilon<1/2\), using \(\log(1-\varepsilon)\le -\varepsilon-\frac12\varepsilon^2\), \(\log(1+u)\le u\), \((\varepsilon/(1-\varepsilon))^q\le(2\varepsilon)^q\), and
\[
-2q\log(1-\varepsilon/2)
=2q\sum_{n\ge1}\frac{(\varepsilon/2)^n}{n}
\le q\varepsilon+\frac q4\varepsilon^2+\frac q6\varepsilon^3,
\]
one obtains
\[
E_q(\varepsilon)\le -\frac q4\varepsilon^2+\frac q6\varepsilon^3+(2\varepsilon)^q
\le -\frac q6\varepsilon^2+(2\varepsilon)^q
\qquad(0<\varepsilon<1/2).
\]
Hence \(E_q(\varepsilon)<0\) for every
\[
0<\varepsilon<\varepsilon_q:=\min\left\{\frac14,\ \frac12\left(\frac{q}{6\cdot 2^q}\right)^{1/(q-2)}\right\}.
\tag{4.5}
\]
This supplies an explicit admissible constant in Theorem 0.1(2).

For example, at \(q=3\) the archived rational counterexample
\[
\rho=\operatorname{diag}(1/10,9/10),\qquad
\sigma=\operatorname{diag}(1/4,3/4)
\]
is a special case of the same failure mechanism: with \(T(p)=p^3+(1-p)^3\), one has \(T(7/40)^2-T(1/10)T(1/4)=\frac{5049}{2560000}>0\), which reverses the concavity inequality for \(S_3=-\frac12\log T\).

### 4.4 Endpoints

At \(q=2\), the formula simplifies to
\[
h_2(r)=-\log\frac{1+r^2}{2},\qquad
h_2''(r)=-\frac{2(1-r^2)}{(1+r^2)^2}<0\quad(0<r<1),
\tag{4.6}
\]
so the endpoint \(\alpha=2\) is indeed included. At \(\alpha=1\),
\(h_1''(r)=-1/(1-r^2)<0\). The explicit family in §4.3 shows failure for every \(\alpha>2\), so the threshold cannot be increased. This completes the proof of Theorem 0.1. \(\square\)

---

## 5. Numerical corroboration

The deterministic script `verify.py` (saved output in `verification_output.txt`) performs the following checks; all pass and the output ends with `ALL CHECKS PASSED`:

1. **Exact symbolic identities.** With SymPy, the identities \(A^2L''=qN\) and \(N=(xy)^{q-1}G_{q-1}(x/y)\) are simplified to zero; the second-derivative formula is checked by direct differentiation at \(q\in\{\frac12,\frac32,2,3,\frac73\}\); and the endpoint formulas \(h_1''=-1/(1-r^2)\), \(h_2=-\log((1+r^2)/2)\), \(h_2''=-2(1-r^2)/(1+r^2)^2\) are verified symbolically.
2. **Sign patterns of \(G_s\).** At 80-digit precision, \(G_s(t)\le 4s<0\) for \(-1<s<0\), \(G_s(t)\ge4s>0\) for \(0<s\le1\), and \(G_s(t)<0\) above the explicit threshold for \(s>1\), on representative grids.
3. **Sign of \(h_q''\) and monotonicity of \(h_q\).** On \(r\in\{0.01,0.02,\dots,0.99\}\), \(h_q''<0\) and \(h_q'<0\) for \(q\in\{0.1,0.25,0.5,0.75,0.9,1.1,1.25,1.5,1.75,1.9,2.0\}\), together with \(h_q'(0)=0\); separately for \(q=1\). For \(q\in\{2.01,2.1,2.5,3,4,5\}\), \(h_q''(0.999)>0\), illustrating the boundary convexity for \(q>2\).
4. **Matrix formula and random concavity tests.** For 100 random qubit states, \(|S_\alpha(\rho)-h_\alpha(r(\rho))|<4\times10^{-15}\) on the tested orders. For 150 random pairs of full-rank non-commuting qubit density matrices and \(t\in\{1/4,1/2,3/4\}\), all concavity slacks are positive on a grid of \(\alpha\in(0,2]\), with minimum observed slack \(>10^{-4}\).
5. **Explicit counterexamples for \(q>2\).** For \(q\in\{2.001,2.01,2.1,2.5,3,4,5\}\), the family of §4.3 at \(\varepsilon=10^{-4}\) gives \(D_q(\varepsilon)<0\), and the displayed formula agrees with direct evaluation of the three diagonal entropies to better than \(10^{-60}\). The crude upper bound on \(E_q(\varepsilon)\) used to obtain the explicit constant \(\varepsilon_q\) in (4.5) is also checked on 24 pairs \((q,\varepsilon)\). The archived order-3 rational identity \(5049/2560000\) is reproduced exactly.
6. **Boundary order \(q=2\).** The identity \(h_2(r)=-\log((1+r^2)/2)\) is checked directly.

These computations are diagnostic corroboration only; the proof of Theorem 0.1 is the analytic argument of §§2–4.

---

## 6. Scope, limitations, and relation to archived work

- The theorem concerns only **concavity of \(S_\alpha\) as a scalar function on \(2\times2\) density matrices**. It does not address higher-dimensional density matrices, Rényi divergence data processing, or the operator-monotonicity/convexity classification of \(A^\alpha\), which are separate questions in the archived report.
- The result is distinct from the archived Counterexample 5.4: that counterexample established failure at the single order \(\alpha=3\); here the complete order set \((0,2]\) is determined and failure is proved for every \(\alpha>2\).
- No priority in the literature is claimed. All classical inputs are elementary (spectral theorem, trace norm, tangent inequalities, Taylor expansion) and are separated in `references.md`; the proof above is self-contained.
