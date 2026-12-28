# Complete positivity of the Fréchet derivative of operator functions: infinite-dimensional Löwner characterization and fixed-state fractional-power thresholds

**Member:** m4, swarm `smy56e487`  
**Direction:** d6 (target P6, matrix functions, CP maps, and unbounded/infinite-dimensional operators)  
**Status:** complete analytic results with self-contained new proofs, explicit constants, and deterministic finite-dimensional verification (`verify.py`, saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). Classical Löwner theorem and Kato form perturbation are used only as explicitly identified inputs; no literature-priority claim is made.

---

## 0. Main results

Let \(\mathcal H\) be a complex Hilbert space, let \(\mathcal B(\mathcal H)\) be the algebra of bounded linear operators, and let
\[
\mathcal P_c(\mathcal H):=\{X\in\mathcal B(\mathcal H):X=X^*,\ X\ge cI\ \text{for some }c>0\}.
\]
For a function \(f:(0,\infty)\to\mathbb R\) and \(X\in\mathcal P_c(\mathcal H)\), let
\[
D_f(X)[Y]:=\left.\frac{d}{dt}\right|_{t=0} f(X+tY),\qquad Y=Y^*\in\mathcal B(\mathcal H),
\]
with the derivative in operator norm, and extend complex-linearly to all \(Y\in\mathcal B(\mathcal H)\). For \(f(t)=t^\alpha\) we write \(D_\alpha(X):=D_{t^\alpha}(X)\). For real-analytic \(f\) the derivative exists and is bounded (Lemma 2.4 below); for the operator-monotone functions used in the positive direction it is computed explicitly by the Löwner integral (Section 4).

Recall that a bounded linear map \(T:\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)\) is **completely positive (CP)** if \(T\otimes\mathrm{id}_{M_n}\) maps positive block matrices to positive block matrices for every \(n\ge1\), and **positive** if it maps positive operators to positive operators.

### Theorem 1.1 (Löwner–Fréchet CP theorem)

Let \(f:(0,\infty)\to\mathbb R\) be \(C^1\). The following are equivalent:

1. \(f\) is operator monotone nondecreasing on \((0,\infty)\): for all bounded self-adjoint \(A\le B\) with spectra in \((0,\infty)\), one has \(f(A)\le f(B)\).
2. For every \(n\ge1\) and every positive definite \(X\in M_n(\mathbb C)\), the Fréchet derivative \(D_f(X):M_n(\mathbb C)\to M_n(\mathbb C)\) is completely positive.

If in addition \(\mathcal H\) is infinite-dimensional and \(f\) is real-analytic on \((0,\infty)\), then 1 and 2 are also equivalent to:

3. For every \(X\in\mathcal P_c(\mathcal H)\), the map \(D_f(X):\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)\) is completely positive.

The finite-dimensional equivalence \(1\Leftrightarrow2\) already strengthens the archived finite-dimensional fractional-power theorem (`smy3ieoz7/m3`, Theorem 6.2): instead of checking membership in the power family \(t^\alpha\), it characterizes all \(C^1\) functions whose Fréchet derivative is everywhere completely positive by Löwner operator monotonicity. The infinite-dimensional statement \(1\Leftrightarrow3\) removes the finite-dimensional restriction of that open point for bounded self-adjoint operators. The unbounded-domain case is not claimed here; see Section 7.

### Theorem 1.2 (sharp fixed-state classification for fractional powers)

Let \(\mathcal H\) have dimension at least \(2\), let \(\alpha\in\mathbb R\), and let \(X\in\mathcal P_c(\mathcal H)\).

1. If \(0\le\alpha\le1\), then \(D_\alpha(X)\) is completely positive. For \(0<\alpha<1\),
   \[
   D_\alpha(X)[Y]
   =\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^\alpha (X+sI)^{-1}Y(X+sI)^{-1}\,ds,
   \tag{1.1}
   \]
   with the integral absolutely convergent in operator norm. For \(\alpha=1\), \(D_1(X)=\mathrm{id}\); for \(\alpha=0\), \(D_0(X)=0\).
2. If \(\alpha>1\), then
   \[
   D_\alpha(X)\text{ is completely positive}
   \quad\Longleftrightarrow\quad
   D_\alpha(X)\text{ is positive}
   \quad\Longleftrightarrow\quad
   X=cI\ \text{for some }c>0.
   \tag{1.2}
   \]
   If \(X\) is not scalar, \(D_\alpha(X)\) is not even positive, and an explicit two-dimensional spectral compression has a \(2\times2\) Loewner matrix with strictly negative determinant.
3. If \(\alpha<0\), then \(D_\alpha(X)\) is not positive for any \(X\in\mathcal P_c(\mathcal H)\), since
   \[
   D_\alpha(X)[I]=\alpha X^{\alpha-1}<0.
   \tag{1.3}
   \]

In particular, for every bounded self-adjoint \(X\) with spectrum bounded away from \(0\),
\[
D_\alpha(X)\text{ is CP for every such }X
\quad\Longleftrightarrow\quad
0\le\alpha\le1,
\tag{1.4}
\]
and for \(\alpha>1\) the archived existential counterexample is sharpened to an exact characterization of the exceptional states (precisely the scalar multiples of the identity).

### Corollary 1.3 (non-power example)

The function \(f(t)=\log t\) is operator monotone on \((0,\infty)\); for every \(X\in\mathcal P_c(\mathcal H)\),
\[
D_{\log}(X)[Y]
=\int_0^\infty (X+\lambda I)^{-1}Y(X+\lambda I)^{-1}\,d\lambda
\tag{1.5}
\]
is completely positive. More generally every operator-monotone \(f\) has the CP derivative representation (4.1) below.

### Theorem 1.4 (unbounded positive-order extension)

Let \(X\) be a self-adjoint operator on \(\mathcal H\), not necessarily bounded, with \(X\ge cI>0\) on its domain \(D(X)\). Let \(0<\alpha<1\). Then for every bounded self-adjoint \(Y\in\mathcal B(\mathcal H)\) and all sufficiently small real \(t\), the self-adjoint fractional powers \((X+tY)^\alpha\) and \(X^\alpha\) have the same domain and their difference is bounded, with
\[
(X+tY)^\alpha-X^\alpha
=t\,\Phi_{\alpha,X}(Y)+O(t^2)
\tag{1.6}
\]
in operator norm, where
\[
\Phi_{\alpha,X}(Y):=
\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
s^\alpha (X+sI)^{-1}Y(X+sI)^{-1}\,ds .
\tag{1.7}
\]
The map \(\Phi_{\alpha,X}:\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)\) is bounded and completely positive. Consequently the norm Fréchet derivative of the fractional power at an unbounded self-adjoint \(X\ge cI\) exists for \(0<\alpha<1\) and is CP; the endpoint cases are \(\Phi_{1,X}(Y)=Y\) and \(\Phi_{0,X}=0\).

---

## 0.1. Elementary facts on complete positivity

We use two standard finite-dimensional facts and prove them for completeness.

### Lemma 1.1 (Schur multipliers)

Let \(A=(a_{ij})\in M_n(\mathbb C)\) and define \(T_A:M_n(\mathbb C)\to M_n(\mathbb C)\) by
\[
T_A(Y)=A\circ Y,\qquad (A\circ Y)_{ij}=a_{ij}Y_{ij}.
\]
Then \(T_A\) is completely positive if and only if \(A\ge0\).

**Proof.** If \(A\ge0\), write \(A=\sum_{k=1}^n v_kv_k^*\). For a positive block matrix
\(Z=(Z_{ij})_{i,j=1}^m\in M_n(M_m(\mathbb C))\) and \(\xi=(\xi_1,\dots,\xi_m)\in\mathbb C^{nm}\),
\[
\langle \xi,(T_A\otimes\mathrm{id}_m)(Z)\xi\rangle
=\sum_{k=1}^n
\left\langle
\sum_{i=1}^m v_k(i)\xi_i,\,
Z\left(\sum_{j=1}^m v_k(j)\xi_j\right)
\right\rangle\ge0,
\]
because \(Z\ge0\). Hence \(T_A\) is CP. Conversely, if \(T_A\) is CP, it is positive; applying it to the positive rank-one matrix \(Y=ww^*\) with \(w=(1,\dots,1)^T\) gives \((T_A(Y))_{ij}=a_{ij}\), so \(A=T_A(Y)\ge0\). \(\square\)

### Lemma 1.2 (positive integral of elementary CP maps)

Let \(\nu\) be a positive Borel measure on \([0,\infty)\) with
\(\int_{[0,\infty)}(1+\lambda)^{-2}\,d\nu(\lambda)<\infty\), let \(b\ge0\), and suppose that for every \(\lambda\) in the support of \(\nu\), \(A_\lambda\in\mathcal B(\mathcal H)\). If the map
\[
T(Y)=bY+\int_{[0,\infty)} A_\lambda Y A_\lambda^*\,d\nu(\lambda)
\]
is defined by a norm-convergent integral on \(\mathcal B(\mathcal H)\), then \(T\) is completely positive.

**Proof.** For \(n\ge1\), let \(Z=(Z_{ij})_{i,j=1}^n\in M_n(\mathcal B(\mathcal H))\) be positive and let \(\xi=(\xi_1,\dots,\xi_n)\in\mathcal H^n\). Then
\[
\langle \xi,(T\otimes\mathrm{id}_n)(Z)\xi\rangle
=b\langle \xi,Z\xi\rangle
+\int_{[0,\infty)}
\langle (A_\lambda^*\xi_i)_{i=1}^n,\,Z\,(A_\lambda^*\xi_j)_{j=1}^n\rangle\,d\nu(\lambda)\ge0 .
\]
\(\square\)

---

## 2. Fréchet derivatives, Loewner matrices and classical Löwner input

### Lemma 2.1 (diagonal matrices and Loewner matrices)

Let \(f\in C^1(0,\infty)\), let \(X=\operatorname{diag}(\lambda_1,\dots,\lambda_n)\) with \(\lambda_i>0\), and let \(Y\in M_n(\mathbb C)\). Then
\[
D_f(X)[Y]_{ij}=f^{[1]}(\lambda_i,\lambda_j)\,Y_{ij},
\tag{2.2}
\]
where
\[
f^{[1]}(s,t):=
\begin{cases}
\dfrac{f(s)-f(t)}{s-t},&s\ne t,\\[6pt]
f'(s),&s=t.
\end{cases}
\tag{2.3}
\]
In particular \(D_f(X)=T_{L_f(\lambda)}\) is the Schur multiplier with the Loewner matrix
\[
L_f(\lambda):=\bigl(f^{[1]}(\lambda_i,\lambda_j)\bigr)_{i,j=1}^n.
\tag{2.4}
\]

**Proof.** For a polynomial \(p(t)=\sum_k c_kt^k\),
\[
D_p(X)[Y]=\sum_k c_k\sum_{r=0}^{k-1}X^rY X^{k-1-r},
\]
whose \((i,j)\)-entry is
\(\sum_k c_k\sum_{r=0}^{k-1}\lambda_i^r\lambda_j^{k-1-r}Y_{ij}=p^{[1]}(\lambda_i,\lambda_j)Y_{ij}\).
For general \(f\in C^1\), choose a Hermite interpolation polynomial \(p\) satisfying \(p(\lambda_i)=f(\lambda_i)\) and \(p'(\lambda_i)=f'(\lambda_i)\). Then \(p^{[1]}(\lambda_i,\lambda_j)=f^{[1]}(\lambda_i,\lambda_j)\) for all \(i,j\), and the mean-value theorem on the finite spectrum gives
\(\|(f-p)(X+tY)\|=o(t)\) as \(t\to0\), so \(D_f(X)=D_p(X)\). \(\square\)

### Lemma 2.2 (Schur-multiplier consequence)

For \(X=\operatorname{diag}(\lambda_1,\dots,\lambda_n)>0\) and \(f\in C^1(0,\infty)\),
\[
D_f(X)\text{ is CP}\quad\Longleftrightarrow\quad L_f(\lambda)\ge0.
\tag{2.5}
\]
This is immediate from (2.2) and Lemma 1.1.

### Lemma 2.3 (classical Löwner theorem; input)

We use the following standard theorem of Löwner (separated again in `sources.md`).

For \(f\in C^1(0,\infty)\), the following are equivalent:

1. \(f\) is operator monotone nondecreasing on \((0,\infty)\);
2. \(f\) is matrix monotone of all orders: for every \(n\), every \(A\le B\) in \(M_n(\mathbb C)\) with spectra in \((0,\infty)\), one has \(f(A)\le f(B)\);
3. for every \(n\ge1\) and every \((\lambda_1,\dots,\lambda_n)\in(0,\infty)^n\), the Loewner matrix \(L_f(\lambda)\) is positive semidefinite.

Moreover every such \(f\) is real-analytic on \((0,\infty)\) and admits the representation
\[
f(t)=a+bt+\int_{[0,\infty)}
\left(\frac{\lambda}{1+\lambda^2}-\frac{1}{t+\lambda}\right)\,d\nu(\lambda),
\qquad t>0,
\tag{2.6}
\]
with \(a\in\mathbb R\), \(b\ge0\), and a positive Borel measure \(\nu\) on \([0,\infty)\) satisfying
\[
\int_{[0,\infty)}\frac{d\nu(\lambda)}{1+\lambda^2}<\infty.
\tag{2.7}
\]

### Lemma 2.4 (Fréchet derivative for real-analytic functions on \(\mathcal B(\mathcal H)\))

Let \(f\) be real-analytic on \((0,\infty)\) and let \(X\in\mathcal P_c(\mathcal H)\). Then \(D_f(X)\) exists as a bounded complex-linear map on \(\mathcal B(\mathcal H)\). If \(\Gamma\) is a positively oriented finite contour lying in a complex neighbourhood of \(\sigma(X)\), enclosing \(\sigma(X)\), then
\[
D_f(X)[Y]
=\frac{1}{2\pi i}\oint_\Gamma f(z)(zI-X)^{-1}Y(zI-X)^{-1}\,dz .
\tag{2.8}
\]

**Proof.** For small \(\|tY\|\), the spectrum of \(X+tY\) remains inside \(\Gamma\), and the Riesz functional calculus gives
\(f(X+tY)=\frac{1}{2\pi i}\oint_\Gamma f(z)(zI-X-tY)^{-1}\,dz\).
Differentiating under the integral using
\(\frac{d}{dt}|_{t=0}(zI-X-tY)^{-1}=(zI-X)^{-1}Y(zI-X)^{-1}\)
gives (2.8). The contour integral is bounded by
\(C_\Gamma\|Y\|\). \(\square\)

---

## 3. Proof of Theorem 1.1: necessity

Assume first that condition 2 of Theorem 1.1 holds. Fix \(n\ge1\) and distinct \(\lambda_1,\dots,\lambda_n>0\). Set
\(X=\operatorname{diag}(\lambda_1,\dots,\lambda_n)>0\). By Lemma 2.2, \(L_f(\lambda)\ge0\). Since \(n\) and the tuple are arbitrary, condition 3 of Lemma 2.3 holds, and Löwner's theorem gives condition 1.

Now assume that \(\mathcal H\) is infinite-dimensional, \(f\) is real-analytic, and condition 3 of Theorem 1.1 holds. Fix \(n\ge1\) and \(\lambda_1,\dots,\lambda_n>0\). Choose an orthogonal decomposition \(\mathcal H=\mathcal H_0\oplus\mathcal H_0^\perp\) with \(\dim\mathcal H_0=n\), identify \(\mathcal H_0\) with \(\mathbb C^n\), and put
\[
X_\lambda:=\operatorname{diag}(\lambda_1,\dots,\lambda_n)\oplus I_{\mathcal H_0^\perp}.
\]
Then \(X_\lambda\in\mathcal P_c(\mathcal H)\). For any \(Y\in M_n(\mathbb C)\) embedded as \(Y\oplus0\) on \(\mathcal H_0\oplus\mathcal H_0^\perp\), block-diagonal functional calculus gives
\[
f(X_\lambda+t(Y\oplus0))=f(X+tY)\oplus f(I_{\mathcal H_0^\perp}),
\]
hence
\[
D_f(X_\lambda)[Y\oplus0]=D_f(X)[Y]\oplus0.
\tag{3.1}
\]
For every \(m\ge1\), the same identity holds after tensoring with \(\mathrm{id}_{M_m}\): if \(Z=(Z_{ij})\in M_m(M_n)\) is positive and \(\widetilde Z\) is its embedding into \(M_m(\mathcal B(\mathcal H))\) supported on \(\mathcal H_0\otimes\mathbb C^m\), then
\[
\bigl((D_f(X_\lambda)\otimes\mathrm{id}_m)(\widetilde Z)\bigr)\big|_{\mathcal H_0\otimes\mathbb C^m}
=(D_f(X)\otimes\mathrm{id}_m)(Z).
\]
Since \(D_f(X_\lambda)\) is CP, the left side is positive, so the right side is positive. Thus \(D_f(X)\) is CP. Lemma 2.2 yields \(L_f(\lambda)\ge0\). As above, Löwner's theorem concludes that \(f\) is operator monotone. This proves \(3\Rightarrow1\).

---

## 4. Proof of Theorem 1.1: sufficiency via the Löwner integral

Assume \(f\) is operator monotone nondecreasing on \((0,\infty)\). By Lemma 2.3, \(f\) is real-analytic and has representation (2.6)–(2.7).

Let \(X\in\mathcal P_c(\mathcal H)\), fix \(c>0\) with \(X\ge cI\), and let \(Y=Y^*\in\mathcal B(\mathcal H)\). For \(|t|<\delta\) small enough that \(X+tY\ge(c/2)I\), representation (2.6) gives, in operator norm,
\[
f(X+tY)-f(X)
=tbY+\int_{[0,\infty)}
\left[(X+\lambda I)^{-1}-(X+tY+\lambda I)^{-1}\right]d\nu(\lambda).
\]
The resolvent identity yields
\[
(X+\lambda I)^{-1}-(X+tY+\lambda I)^{-1}
=t(X+\lambda I)^{-1}Y(X+tY+\lambda I)^{-1}.
\]
For \(|t|<\delta\),
\[
\bigl\|(X+\lambda I)^{-1}\bigr\|
\le \frac{1}{\lambda+c},\qquad
\bigl\|(X+tY+\lambda I)^{-1}\bigr\|
\le \frac{1}{\lambda+c/2},
\]
so the integrand is dominated by
\(\|Y\|/((\lambda+c)(\lambda+c/2))\), which is integrable against \(\nu\) by (2.7). Dominated convergence in operator norm gives
\[
D_f(X)[Y]
=bY+\int_{[0,\infty)}(X+\lambda I)^{-1}Y(X+\lambda I)^{-1}\,d\nu(\lambda).
\tag{4.1}
\]
Each \(A_\lambda:=(X+\lambda I)^{-1}\) is a bounded self-adjoint positive operator, and the integral converges in norm because
\[
\|D_f(X)[Y]\|
\le b\|Y\|+\|Y\|\int_{[0,\infty)}
\frac{d\nu(\lambda)}{(\lambda+c)^2}<\infty.
\]
By Lemma 1.2 the map (4.1) is completely positive. This proves \(1\Rightarrow3\). The finite-dimensional implication \(1\Rightarrow2\) follows by restricting (4.1) to finite-dimensional blocks (or directly from Lemma 2.2). \(\square\)

---

## 5. Fractional powers: proof of Theorem 1.2

### 5.1 The range \(0<\alpha<1\)

For \(0<\alpha<1\), apply (4.1) to the classical representation
\[
t^\alpha=\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty \frac{t}{t+s}s^{\alpha-1}\,ds .
\]
The derivative formula (or direct differentiation of this identity) gives (1.1):
\[
D_\alpha(X)[Y]
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^\alpha (X+sI)^{-1}Y(X+sI)^{-1}\,ds .
\]
Here \(\sin(\pi\alpha)>0\), and the integrand coefficient is positive; convergence follows from \(\|(X+sI)^{-1}\|\le 1/(c+s)\) and \(\alpha<1\), since
\(\int_0^\infty s^\alpha/(c+s)^2\,ds<\infty\). Lemma 1.2 gives CP. The cases \(\alpha=0\) (\(D_0=0\)) and \(\alpha=1\) (\(D_1=\mathrm{id}\)) are immediate.

### 5.2 A determinant identity for \(\alpha>1\)

Let \(\alpha>1\), put \(\beta:=\alpha-1>0\), and let \(0<s<t\). Then
\[
f'(s)f'(t)=\alpha^2 s^{\alpha-1}t^{\alpha-1},
\qquad
f^{[1]}(s,t)=\frac{t^\alpha-s^\alpha}{t-s}.
\]
We claim
\[
f^{[1]}(s,t)^2>f'(s)f'(t)
\tag{5.1}
\]
for every \(0<s<t\). By homogeneity put \(u=t/s>1\) and \(w=\sqrt u>1\). Inequality (5.1) is equivalent to
\[
\frac{u^{\beta+1}-1}{(\beta+1)(u-1)}>u^{\beta/2},
\]
then to
\[
u^{\beta+1}-1-(\beta+1)(u-1)u^{\beta/2}>0.
\]
Dividing by \(u^{\beta/2}=w^\beta\), this is \(H(w)>0\), where
\[
H(w):=w^{\beta+2}-w^{-\beta}-(\beta+1)(w^2-1).
\]
A direct computation gives
\[
H(1)=H'(1)=H''(1)=0,
\]
and
\[
H'''(w)=\beta(\beta+1)(\beta+2)\bigl(w^{\beta-1}+w^{-\beta-3}\bigr)>0
\qquad(w\ge1).
\]
Hence \(H''>0\) on \((1,\infty)\), then \(H'>0\), then \(H>0\). This proves (5.1), and therefore
\[
\det\begin{pmatrix}
f'(s)&f^{[1]}(s,t)\\[2pt]
f^{[1]}(s,t)&f'(t)
\end{pmatrix}
=f'(s)f'(t)-f^{[1]}(s,t)^2<0.
\tag{5.2}
\]
Thus the \(2\times2\) Loewner matrix at any two distinct positive points is indefinite.

### 5.3 Non-scalar \(X\): failure of positivity for \(\alpha>1\)

Let \(X\in\mathcal P_c(\mathcal H)\) be non-scalar. Then \(\sigma(X)\) contains two distinct numbers \(0<\lambda_1<\lambda_2\). Let \(E_X\) be the projection-valued spectral measure of \(X\). Choose disjoint bounded open intervals \(U_1,U_2\subset(0,\infty)\) containing \(\lambda_1,\lambda_2\) respectively, with spectral projections \(P_i:=E_X(U_i)\ne0\). Choose unit vectors \(u_i\in\operatorname{Ran}P_i\); they are orthogonal. Define probability measures
\[
\mu_i(B):=\langle u_i,E_X(B)u_i\rangle,\qquad B\subseteq(0,\infty),
\]
which are supported on \(U_i\). Put \(v:=u_1+u_2\) and \(Y:=|v\rangle\langle v|\ge0\).

By the double-operator-integral formula following from (2.8), for \(i,j\in\{1,2\}\),
\[
\begin{aligned}
\langle u_i,D_\alpha(X)[Y]u_j\rangle
&=\int_{U_i}\int_{U_j}
K_\alpha(s,t)\,d\mu_i(s)\,d\mu_j(t),\\
K_\alpha(s,t)&:=\frac{t^\alpha-s^\alpha}{t-s}\quad(s\ne t),
\qquad K_\alpha(s,s):=\alpha s^{\alpha-1}.
\end{aligned}
\tag{5.3}
\]
Indeed, \(D_\alpha(X)[Y]=\iint K_\alpha(s,t)\,dE_X(s)\,Y\,dE_X(t)\), and for \(s\in U_i\), \(t\in U_j\) the orthogonality of the spectral subspaces gives
\(\langle u_i,dE_X(s)v\rangle=\mu_i(ds)\), \(\overline{\langle u_j,dE_X(t)v\rangle}=\mu_j(dt)\).

The kernel \(K_\alpha\) is continuous on \((0,\infty)^2\). Letting \(U_1,U_2\) shrink to \(\{\lambda_1\},\{\lambda_2\}\), the \(2\times2\) matrix
\[
M_{ij}:=\langle u_i,D_\alpha(X)[Y]u_j\rangle
\]
converges entrywise to the Loewner matrix
\[
L_\alpha(\lambda_1,\lambda_2)=
\begin{pmatrix}
\alpha\lambda_1^{\alpha-1} & K_\alpha(\lambda_1,\lambda_2)\\[2pt]
K_\alpha(\lambda_1,\lambda_2) & \alpha\lambda_2^{\alpha-1}
\end{pmatrix}.
\]
By (5.2), \(\det L_\alpha(\lambda_1,\lambda_2)<0\). Hence, for \(U_1,U_2\) sufficiently small, \(\det M<0\), so \(M\) is not positive semidefinite. If \(D_\alpha(X)[Y]\) were positive semidefinite on \(\mathcal H\), its compression to \(\operatorname{span}\{u_1,u_2\}\), namely \(M\), would be positive semidefinite. This is a contradiction. Thus \(D_\alpha(X)\) is not positive, hence not CP.

### 5.4 Scalar \(X\): complete positivity

If \(X=cI\) with \(c>0\), then for bounded self-adjoint \(Y\) and small real \(t\),
\[
(cI+tY)^\alpha=c^\alpha(I+(t/c)Y)^\alpha=c^\alpha I+\alpha c^{\alpha-1}tY+O(t^2)
\]
in operator norm (the binomial series converges for \(|t|\|Y\|/c<1\)). Hence
\[
D_\alpha(cI)[Y]=\alpha c^{\alpha-1}Y,
\]
which is a positive scalar multiple of the identity map and is completely positive. This proves (1.2).

### 5.5 Negative orders

Let \(\alpha<0\) and \(X\ge cI\). The scalar derivative formula gives
\[
D_\alpha(X)[I]=\alpha X^{\alpha-1}.
\]
Since \(\alpha<0\) and \(X^{\alpha-1}>0\) is a positive operator, \(D_\alpha(X)[I]<0\). Therefore \(D_\alpha(X)\) is not positive for any \(X\in\mathcal P_c(\mathcal H)\). This proves (1.3). \(\square\)

### 5.6 Unbounded self-adjoint extension: proof of Theorem 1.4

We need two standard facts, stated explicitly.

**Fact A (comparison of fractional powers).** If \(0<A\le B\) are positive self-adjoint operators and \(0<s\le1\), then \(A^s\le B^s\) (operator monotonicity of \(t^s\) on \([0,\infty)\)), and if \(aA\le B\le bA\) with \(a,b>0\), then
\[
a^s A^s\le B^s\le b^s A^s,
\tag{5.4}
\]
in particular \(D(B^{s/2})=D(A^{s/2})\) and the norms \(\|B^{s/2}u\|\) and \(\|A^{s/2}u\|\) are equivalent. This follows from the scalar representation of \(t^s\) used in Section 5.1 and the spectral theorem.

**Fact B (bounded form perturbation).** Let \(q_0,q_1\) be closed, symmetric, lower-bounded sesquilinear forms with common domain \(Q\), and suppose
\[
q_1(u,v)-q_0(u,v)=\langle u,Bv\rangle\qquad(u,v\in Q)
\]
for some bounded self-adjoint \(B\). Then the associated self-adjoint operators \(T_0,T_1\) have the same domain and \(T_1=T_0+B\). (Kato's representation theorem for bounded form perturbations.)

**Fact C (quadratic-form resolvent representation).** Let \(A\) be a positive self-adjoint operator with \(A\ge cI>0\), let \(0<\alpha<1\), and let \(u,v\in D(A^{\alpha/2})\). Then
\[
\langle u,A^\alpha v\rangle
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^{\alpha-1}
\langle u,A(A+sI)^{-1}v\rangle\,ds .
\tag{5.5}
\]
For \(u=v\), this follows from Tonelli's theorem applied to the spectral measure \(\mu_v\):
\[
\int_0^\infty s^{\alpha-1}\frac{\lambda}{\lambda+s}\,ds
=\lambda^\alpha\frac{\pi}{\sin(\pi\alpha)},
\]
so the right-hand side equals \(\int\lambda^\alpha\,d\mu_v(\lambda)=\|A^{\alpha/2}v\|^2\). The general case follows by polarization, and absolute convergence follows from Cauchy–Schwarz for the positive operator \(A(A+sI)^{-1}\).

Now fix \(0<\alpha<1\) and \(X\ge cI\) as in Theorem 1.4. Take \(|t|\le c/(4\|Y\|)\) when \(Y\ne0\), so that \(X_t:=X+tY\) is self-adjoint on \(D(X)\) and satisfies \(X_t\ge c/2 I\). Write \(d=|t|\|Y\|\). Since \(I\le X/c\),
\[
X_t=X+tY\ge (1-d/c)X,\qquad X_t\le (1+d/c)X .
\tag{5.6}
\]
By Fact A with \(s=\alpha/2\in(0,1)\), the operators \(X_t^\alpha\) and \(X^\alpha\) have the same form domain
\[
Q:=D(X^{\alpha/2})=D(X_t^{\alpha/2}).
\]
For \(u,v\in Q\), Fact C applied to \(X_t\) and to \(X\) gives
\[
\begin{aligned}
\langle u,(X_t^\alpha-X^\alpha)v\rangle
&=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^{\alpha-1}
\langle u,[X_t(X_t+sI)^{-1}-X(X+sI)^{-1}]v\rangle\,ds .
\end{aligned}
\]
Using \(A(A+sI)^{-1}=I-s(A+sI)^{-1}\) and the resolvent identity
\[
(X+sI)^{-1}-(X_t+sI)^{-1}
=t(X+sI)^{-1}Y(X_t+sI)^{-1},
\]
the bracket equals
\[
t\,s\,(X+sI)^{-1}Y(X_t+sI)^{-1},
\]
and hence
\[
\langle u,(X_t^\alpha-X^\alpha)v\rangle
=t\langle u,\Phi_{\alpha,X_t}(Y)v\rangle ,
\tag{5.7}
\]
where
\[
\Phi_{\alpha,X_t}(Y):=
\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
s^\alpha (X+sI)^{-1}Y(X_t+sI)^{-1}\,ds .
\tag{5.8}
\]
The integral (5.8) converges in operator norm: for all \(s>0\),
\[
\|(X+sI)^{-1}\|\le\frac{1}{c+s},\qquad
\|(X_t+sI)^{-1}\|\le\frac{1}{c/2+s},
\]
so the integrand is bounded in norm by
\(\|Y\|/((c+s)(c/2+s))\), and
\(\int_0^\infty s^\alpha/((c+s)(c/2+s))\,ds<\infty\) because \(0<\alpha<1\). Thus \(\Phi_{\alpha,X_t}(Y)\) is a bounded operator.

Consequently the symmetric quadratic form
\(q_t-q_0\), where \(q_t(u,v)=\langle u,X_t^\alpha v\rangle\) and \(q_0(u,v)=\langle u,X^\alpha v\rangle\), is bounded and represented by \(t\Phi_{\alpha,X_t}(Y)\). By Fact B, \(X_t^\alpha\) and \(X^\alpha\) have the same operator domain and
\[
X_t^\alpha-X^\alpha=t\,\Phi_{\alpha,X_t}(Y)
\tag{5.9}
\]
as bounded operators.

It remains to pass to the limit \(t\to0\). Since
\((X_t+sI)^{-1}-(X+sI)^{-1}=-t(X+sI)^{-1}Y(X_t+sI)^{-1}\),
we have
\[
\Phi_{\alpha,X_t}(Y)-\Phi_{\alpha,X}(Y)
=-t\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
s^\alpha (X+sI)^{-1}Y(X+sI)^{-1}Y(X_t+sI)^{-1}\,ds .
\]
The norm of the integral is at most
\[
\|Y\|^2\int_0^\infty
\frac{s^\alpha}{(c+s)^2(c/2+s)}\,ds<\infty,
\]
which is finite because \(0<\alpha<1\). Thus
\(\|\Phi_{\alpha,X_t}(Y)-\Phi_{\alpha,X}(Y)\|=O(|t|)\), and (5.9) yields
\[
(X+tY)^\alpha-X^\alpha
=t\,\Phi_{\alpha,X}(Y)+O(t^2)
\]
in operator norm. This proves (1.6) and (1.7).

Finally, each \((X+sI)^{-1}\) is a bounded self-adjoint operator. Since \(0<\alpha<1\) and the scalar coefficient \(\sin(\pi\alpha)/\pi\) is positive, Lemma 1.2 gives complete positivity of \(\Phi_{\alpha,X}\). This proves Theorem 1.4. \(\square\)

---

## 6. Non-power example and operator-monotone corollary

For \(f(t)=\log t\), the representation (2.6) holds with \(a=0\), \(b=0\), \(d\nu(\lambda)=d\lambda\):
\[
\log t=\int_0^\infty\left(\frac{1}{1+\lambda}-\frac{1}{t+\lambda}\right)d\lambda
\]
(since derivative is \(\int_0^\infty(t+\lambda)^{-2}d\lambda=1/t\) and both sides vanish at \(t=1\)). Thus \(f\) is operator monotone by the converse part of Löwner's theorem, and (4.1) gives
\[
D_{\log}(X)[Y]=\int_0^\infty (X+\lambda I)^{-1}Y(X+\lambda I)^{-1}\,d\lambda ,
\]
which is CP for every \(X\in\mathcal P_c(\mathcal H)\). Similarly, for any operator-monotone \(f\), (4.1) is the explicit CP representation.

Non-operator-monotone test example: for \(f(t)=t^2\),
\[
L_{t^2}(s,t)=\begin{pmatrix}2s&s+t\\ s+t&2t\end{pmatrix},
\qquad \det L_{t^2}(s,t)=-(t-s)^2<0
\]
for every \(s\ne t\), so \(D_{t^2}(\operatorname{diag}(s,t))\) is not positive. This is the \(\alpha=2\) instance of (5.2).

---

## 7. Scope, limitations and non-claims

1. **What is proved.** A complete characterization of when the Fréchet derivative \(D_f(X)\) is completely positive for bounded self-adjoint \(X\) with spectrum bounded away from \(0\), on arbitrary (in particular infinite-dimensional) complex Hilbert spaces: exactly when \(f\) is operator monotone, for real-analytic \(f\), and equivalently in finite dimensions for \(C^1\) functions. For fractional powers on bounded \(X\in\mathcal P_c(\mathcal H)\), the exact fixed-state classification: CP for \(0\le\alpha\le1\); for \(\alpha>1\), CP if and only if \(X\) is a positive scalar; for \(\alpha<0\), never positive. In addition, for unbounded self-adjoint \(X\ge cI\) and \(0<\alpha<1\), the norm derivative of \(X\mapsto X^\alpha\) exists, equals the bounded CP integral (1.7), and has the exact resolvent expansion (1.6).
2. **Unbounded operators.** The general Löwner–CP characterization (Theorem 1.1) is proved for bounded \(X\); the unbounded self-adjoint extension is proved for fractional powers in the positive order range \(0<\alpha<1\) (Theorem 1.4). For unbounded \(X\) and \(\alpha>1\), the difference \(f(X+tY)-f(X)\) is generally unbounded, so a bounded Fréchet derivative at \(X\) is not the appropriate object; the fixed-state classification of Theorem 1.2 for \(\alpha>1\) remains a bounded-operator theorem. Also, for \(X\) with \(0\in\sigma(X)\) and \(\alpha<1\), the derivative of \(t^\alpha\) is unbounded near \(0\); such states are outside the theorem.
3. **Non-invertible \(X\).** We assume \(X\ge cI>0\). For \(X\) with \(0\in\sigma(X)\) and \(\alpha<1\), the derivative of \(t^\alpha\) is unbounded near \(0\); such states are outside the theorem. For \(\alpha=1\) the identity map is CP regardless of invertibility, and for \(\alpha>1\) the scalar/non-scalar classification uses only spectral gaps, but we keep the uniform condition for a uniform statement.
4. **No physical interpretation claim.** The Fréchet derivative is a static linearized object and not a nonlinear quantum channel; no claim about physical realization of nonlinear fractional updates is made.
5. **No literature-priority claim.** The classical Löwner theorem and its integral representation are used as inputs; the new contributions are the CP formulation, the infinite-dimensional reduction, the exact fixed-state classification for powers, and the explicit determinant proof.

---

## 8. Deterministic verification (`verify.py`, `verify_output.txt`)

The script `verify.py` uses only deterministic grids and exact arithmetic where possible. It checks:

1. symbolic verification of
   \(H''' (w)=\beta(\beta+1)(\beta+2)(w^{\beta-1}+w^{-\beta-3})>0\);
2. negativity of the \(2\times2\) Loewner determinant for \(\alpha\in\{1.1,1.5,2,3\}\) on a deterministic grid of \(0<s<t\);
3. the finite-difference identity \(D_\alpha(X)[Y]_{ij}=f^{[1]}(\lambda_i,\lambda_j)Y_{ij}\) for diagonal \(X\) and several \(\alpha\);
4. the positive integral representation (1.1) for \(0<\alpha<1\) compared with direct matrix evaluation;
5. the non-power identity (1.5) for \(\log\), compared with a finite difference of `scipy.linalg.logm`;
6. the Schur-multiplier criterion: Loewner matrices for operator-monotone examples \(\sqrt t,\log t,t/(1+t)\) are positive semidefinite, while \(t^2\) and \(t^{1.5}\) are not;
7. a \(4\times4\) block embedding illustrating (3.1): the compression of the \(D_\alpha(X_\lambda)\) to a two-dimensional spectral subspace equals the \(2\times2\) Loewner matrix and has negative determinant for non-scalar \(X\);
8. the finite-\(t\) resolvent identity (5.9) for fractional powers, comparing the matrix difference \((X+tY)^\alpha-X^\alpha\) with the positive integral expression (5.8) on a deterministic diagonal example for several \(0<\alpha<1\).

The full saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
