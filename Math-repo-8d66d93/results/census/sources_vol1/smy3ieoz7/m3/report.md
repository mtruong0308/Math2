# Fractional powers of quantum observables and density matrices: sharp Löwner thresholds, operator-ordering obstructions, and entropy counterexamples

## Scope and status

This report studies the operation $A\mapsto A^\alpha$ on positive semidefinite operators and density matrices in finite dimension, with the standard extension to a separable Hilbert space by the spectral theorem. The purpose is to isolate what fractional powers of quantum objects can and cannot do independently of any particular choice of fractional spatial or temporal derivative: which orderings survive, which convexity and complete-positivity properties hold, and where explicit finite-dimensional counterexamples occur.

The report does not propose a physical replacement for standard quantum mechanics and makes no claim of priority in the literature. Classical results used as inputs are separated in `references.md` from the exact statements, proofs, counterexamples and numerical checks derived here. All operator conventions, domains, branch choices and dimensional remarks are stated below.

## 1. Conventions, definitions and dimensional remarks

### 1.1 Positive operators and fractional powers

Let $\mathcal H=\mathbb C^n$, $n\ge 2$, with the usual inner product and operator order: $A\le B$ means $B-A\ge 0$, where $A\ge0$ means $A$ is self-adjoint and $\langle v,Av\rangle\ge0$ for all $v\in\mathcal H$. Write $A>0$ for positive definite.

For $A\ge0$ and $\alpha>0$, the **fractional power** is defined by the spectral theorem. If
$$A=\sum_{j=1}^n a_j P_j,\qquad a_j\ge0,$$
is the spectral resolution, then
$$A^\alpha:=\sum_{j=1}^n a_j^\alpha P_j,$$
where $a^\alpha:=\exp(\alpha\log a)$ for $a>0$ and $0^\alpha:=0$. This is the unique nonnegative real branch on $[0,\infty)$; no branch cut in the complex plane is involved because $A$ is self-adjoint and nonnegative. We also use the standard convention $A^0=I$ when needed; for $\alpha>0$ the definition gives $0^\alpha=0$ on the kernel of $A$.

In infinite dimension the same definition is made by the spectral theorem, $A^\alpha=\int_{[0,\infty)} t^\alpha\,dE_A(t)$, on its natural domain. The finite-dimensional statements below extend whenever the relevant traces and integrals converge; this report concentrates on finite-dimensional exact statements and says explicitly where a classical infinite-dimensional theorem is invoked.

**Dimensional remark.** Fractional powers require $\alpha$ to be dimensionless. If $A$ carries a physical unit $u$, then $A^\alpha$ carries the unit $u^\alpha$. Operator inequalities such as $A^\alpha\le B^\alpha$ are meaningful only for operators of the same physical dimension (and hence dimensionless comparison after normalising by a common scale). For density matrices $\rho$ are dimensionless, so $\operatorname{Tr}\rho^\alpha$ is dimensionless; for a Hamiltonian $H$ with dimension energy, $H^\alpha$ has dimension $\text{energy}^\alpha$ and the corresponding physical Hamiltonian requires a scale factor with dimension $\text{energy}^{1-\alpha}$. The pure mathematics below is independent of that bookkeeping, but no dimensionally inconsistent comparison is asserted.

### 1.2 Operator monotonicity, convexity and traces

Let $I\subset[0,\infty)$ be an interval and $f:I\to\mathbb R$. The associated functional calculus map $A\mapsto f(A)$ on positive operators with spectrum in $I$ is:

* **operator monotone** if $A\le B$ implies $f(A)\le f(B)$;
* **operator convex** if for all $A,B$ and $\lambda\in[0,1]$,
  $$f(\lambda A+(1-\lambda)B)\le \lambda f(A)+(1-\lambda)f(B);$$
* **operator concave** if the inequality is reversed.

For $A,B\ge0$ we write $\operatorname{Tr}$ for the finite-dimensional trace; $A,B$ need not commute. A **density matrix** is $\rho\ge0$ with $\operatorname{Tr}\rho=1$. For $\alpha>0$, the **fractional purity** is
$$P_\alpha(\rho):=\operatorname{Tr}(\rho^\alpha),$$
and the **Rényi entropy** of order $\alpha\ne1$ is
$$S_\alpha(\rho):=\frac{1}{1-\alpha}\log\operatorname{Tr}(\rho^\alpha),$$
with the convention $S_1(\rho):=-\operatorname{Tr}(\rho\log\rho)$ (von Neumann entropy). For $0<\alpha<1$, $P_\alpha$ is called sublinear purity; for $\alpha>1$, superlinear purity.

### 1.3 Complete positivity and Fréchet derivatives

A linear map $\Phi:M_n(\mathbb C)\to M_n(\mathbb C)$ is **positive** if it maps positive semidefinite matrices to positive semidefinite matrices, and **completely positive (CP)** if $\Phi\otimes\mathrm{id}_k$ is positive for every $k\ge1$. A CP map with $\Phi(I)=I$ is unital; a CP map preserving trace is a quantum channel. We use the standard fact that a map of the form $Y\mapsto AYA$ with $A\ge0$ is CP.

For $f(t)=t^\alpha$, $\alpha>0$, and $X>0$, the Fréchet derivative at $X$ in direction $Y$ is
$$D_\alpha(X)[Y]:=\left.\frac{d}{dt}(X+tY)^\alpha\right|_{t=0}.$$
It is a linear map on Hermitian matrices (extended complex-linearly to $M_n$ where stated). Section 6 determines exactly when this linearisation is completely positive.

## 2. Elementary resolvent and integral representation lemmas

We give two elementary lemmas which make the proofs of the sharp operator inequalities self-contained.

### Lemma 2.1 (variational formula for the inverse and resolvent)

Let $X\ge0$ and $s>0$. For every $v\in\mathcal H$,
$$\langle v,(X+sI)^{-1}v\rangle
=\sup_{w\in\mathcal H}\Big(2\operatorname{Re}\langle v,w\rangle-\langle w,(X+sI)w\rangle\Big).$$
Consequently:

1. $X\mapsto (X+sI)^{-1}$ is operator monotone decreasing: if $0\le X\le Y$, then $(X+sI)^{-1}\ge(Y+sI)^{-1}$.
2. $X\mapsto (X+sI)^{-1}$ is operator convex on the positive semidefinite cone.

#### Proof

For fixed $v$, the quadratic function $w\mapsto 2\operatorname{Re}\langle v,w\rangle-\langle w,(X+sI)w\rangle$ is strictly concave and coercive because $X+sI\ge sI>0$. Its unique maximiser satisfies $(X+sI)w=v$, i.e. $w=(X+sI)^{-1}v$, and the maximum is $\langle v,(X+sI)^{-1}v\rangle$. This proves the formula.

For monotonicity, if $X\le Y$ then for every fixed $w$,
$2\operatorname{Re}\langle v,w\rangle-\langle w,(X+sI)w\rangle\ge 2\operatorname{Re}\langle v,w\rangle-\langle w,(Y+sI)w\rangle$. Taking suprema gives $(X+sI)^{-1}\ge(Y+sI)^{-1}$ in quadratic forms, hence in operator order.

For convexity, each function $X\mapsto 2\operatorname{Re}\langle v,w\rangle-\langle w,(X+sI)w\rangle$ is affine in $X$, so its supremum is convex in $X$. Thus for every $v$ the scalar function $X\mapsto\langle v,(X+sI)^{-1}v\rangle$ is convex; a self-adjoint operator inequality is equivalent to inequalities of all quadratic forms, so $X\mapsto(X+sI)^{-1}$ is operator convex. $\square$

### Lemma 2.2 (integral representations of fractional powers)

Let $A\ge0$.

1. For $0<\alpha<1$,
   $$t^\alpha=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty \frac{t}{t+s}\,s^{\alpha-1}\,ds\qquad(t\ge0),$$
   and therefore
   $$A^\alpha=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty A(A+sI)^{-1}s^{\alpha-1}\,ds.$$
2. For $1<\alpha<2$,
   $$t^\alpha=\frac{\sin(\pi(\alpha-1))}{\pi}\int_0^\infty \frac{t^2}{t+s}\,s^{\alpha-2}\,ds\qquad(t\ge0),$$
   and therefore
   $$A^\alpha=\frac{\sin(\pi(\alpha-1))}{\pi}\int_0^\infty A^2(A+sI)^{-1}s^{\alpha-2}\,ds.$$

In both formulas the scalar constant is positive and the operator integral converges strongly (indeed in finite dimension it is an ordinary convergent matrix integral).

#### Proof

For the first identity, substitute $s=tu$ for $t>0$:
$$\int_0^\infty \frac{t}{t+s}s^{\alpha-1}\,ds
=\int_0^\infty \frac{1}{1+u}(tu)^{\alpha-1}t\,du
=t^\alpha\int_0^\infty \frac{u^{\alpha-1}}{1+u}\,du.$$
The Beta integral $\int_0^\infty u^{p-1}/(1+u)\,du=\pi/\sin(\pi p)$ for $0<p<1$, with $p=\alpha$, gives the result. The case $t=0$ is immediate. For the second, substituting $s=tu$ gives
$$\int_0^\infty \frac{t^2}{t+s}s^{\alpha-2}\,ds
=t^\alpha\int_0^\infty \frac{u^{\alpha-2}}{1+u}\,du.$$
Now $p=\alpha-1\in(0,1)$ and $u^{\alpha-2}=u^{p-1}$, so the same Beta integral gives $\pi/\sin(\pi(\alpha-1))$. The operator statements follow from the spectral theorem applied to the scalar identity, since for each $t\ge0$ the integrands are bounded on the spectrum near $0$ and decay as $s^{-1}$ (respectively $s^{-1}$) at infinity with the asserted power integrability: for $0<\alpha<1$, $s^{\alpha-1}\cdot O(s^{-1})=O(s^{\alpha-2})$; for $1<\alpha<2$, $s^{\alpha-2}\cdot O(s^{-1})=O(s^{\alpha-3})$. $\square$

## 3. Sharp Löwner thresholds: sufficiency

### Theorem 3.1 (sublinear range: $0\le\alpha\le1$)

For every $\alpha\in[0,1]$ the function $t\mapsto t^\alpha$ is operator monotone and operator concave on $[0,\infty)$.

#### Proof

The cases $\alpha=0$ (constant $I$) and $\alpha=1$ (identity) are immediate. Assume $0<\alpha<1$ and put $c_\alpha=\sin(\pi\alpha)/\pi>0$. By Lemma 2.2,
$$A^\alpha=c_\alpha\int_0^\infty A(A+sI)^{-1}s^{\alpha-1}\,ds.$$

**Monotonicity.** If $0\le A\le B$, Lemma 2.1 gives $(A+sI)^{-1}\ge(B+sI)^{-1}$. Since
$$A(A+sI)^{-1}=I-s(A+sI)^{-1},$$
we have $A(A+sI)^{-1}\le B(B+sI)^{-1}$ for every $s>0$. Integrating with the positive weight $c_\alpha s^{\alpha-1}$ gives $A^\alpha\le B^\alpha$.

**Concavity.** For fixed $s>0$,
$$A(A+sI)^{-1}=I-s(A+sI)^{-1}.$$
By Lemma 2.1, $A\mapsto(A+sI)^{-1}$ is operator convex, so $A\mapsto I-s(A+sI)^{-1}$ is operator concave. Integrating a positive convex combination (integral with positive scalar weight) of operator concave functions is operator concave; hence $A\mapsto A^\alpha$ is operator concave. $\square$

### Theorem 3.2 (convex range: $1\le\alpha\le2$)

For every $\alpha\in[1,2]$ the function $t\mapsto t^\alpha$ is operator convex on $[0,\infty)$.

#### Proof

The case $\alpha=1$ is linear. For $1<\alpha<2$, put $d_\alpha=\sin(\pi(\alpha-1))/\pi>0$. By Lemma 2.2,
$$A^\alpha=d_\alpha\int_0^\infty A^2(A+sI)^{-1}s^{\alpha-2}\,ds.$$
For $s>0$ the algebraic identity
$$A^2(A+sI)^{-1}=A-sI+s^2(A+sI)^{-1}$$
holds by multiplication by $A+sI$. The map $A\mapsto A-sI$ is affine, and $A\mapsto s^2(A+sI)^{-1}$ is operator convex by Lemma 2.1. Hence $A\mapsto A^2(A+sI)^{-1}$ is operator convex; integrating with positive weight $d_\alpha s^{\alpha-2}$ gives operator convexity of $A^\alpha$.

For $\alpha=2$, directly:
$$\lambda A^2+(1-\lambda)B^2-(\lambda A+(1-\lambda)B)^2
=\lambda(1-\lambda)(A-B)^2\ge0,$$
so the convexity inequality holds. $\square$

## 4. Sharpness: explicit $2\times2$ counterexamples and the full classification

### Counterexample 4.1 (operator monotonicity fails for every $\alpha>1$)

Let $0<c<1$, $s:=\sqrt{1-c^2}$, and define
$$v:=\binom{c}{s},\qquad
A:=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
B:=A+|v\rangle\langle v|
=\begin{pmatrix}1+c^2&cs\\ cs&s^2\end{pmatrix}.$$
Then $0\le A\le B$ and $A^\alpha=A$ for every $\alpha>0$. For $\alpha>1$, however, $A^\alpha\le B^\alpha$ is false. In fact
$$\det\!\big(B^\alpha-A^\alpha\big)
=(1-c^2)\left[(1-c^2)^{\alpha-1}
-\frac{(1+c)^{\alpha-1}+(1-c)^{\alpha-1}}{2}\right]<0.$$
Thus $B^\alpha-A^\alpha$ has a negative eigenvalue.

#### Proof

Because $|v\rangle\langle v|$ is positive semidefinite, $B-A=|v\rangle\langle v|\ge0$, and $A^2=A$ gives $A^\alpha=A$.

We compute $B^\alpha$ explicitly. The eigenvalues of $B$ are $1+c$ and $1-c$: indeed $\operatorname{tr}B=1+c^2+s^2=2$ and $\det B=(1+c^2)s^2-c^2s^2=s^2=(1-c^2)$, so the characteristic polynomial is $(\lambda-1)^2-c^2$. Also
$$B-I=\begin{pmatrix}c^2&cs\\ cs&-c^2\end{pmatrix},
\qquad (B-I)^2=c^2I.$$
Since the eigenvalues of $B-I$ are $\pm c$, the interpolation polynomial for $t^\alpha$ on those two eigenvalues gives, with
$$a:=\frac{(1+c)^\alpha+(1-c)^\alpha}{2},\qquad
b:=\frac{(1+c)^\alpha-(1-c)^\alpha}{2},$$
the formula
$$B^\alpha=a\,I+\frac{b}{c}(B-I)
=\begin{pmatrix}a+bc&bs\\ bs&a-bc\end{pmatrix}.$$
Therefore
$$B^\alpha-A=\begin{pmatrix}a+bc-1&bs\\ bs&a-bc\end{pmatrix}.$$
Its determinant is
$$\begin{aligned}
\det(B^\alpha-A)
&=(a+bc-1)(a-bc)-b^2s^2\\
&=a(a-1)+bc-b^2.
\end{aligned}$$
Use $a^2-b^2=(1+c)^\alpha(1-c)^\alpha=(1-c^2)^\alpha=:u^\alpha v^\alpha$, where $u:=1+c$, $v:=1-c$ and $s^2=uv$. Then $a(a-1)=a^2-a=u^\alpha v^\alpha+b^2-a$, so
$$\det(B^\alpha-A)=u^\alpha v^\alpha-a+bc.$$
Moreover
$$a-bc=\frac{(u^\alpha+v^\alpha)-c(u^\alpha-v^\alpha)}2
=\frac{(1-c)u^\alpha+(1+c)v^\alpha}{2}
=\frac{vu^\alpha+uv^\alpha}{2},$$
because $1-c=v$ and $1+c=u$. Hence
$$\det(B^\alpha-A)
=(uv)^\alpha-\frac{vu^\alpha+uv^\alpha}{2}
=uv\left[(uv)^{\alpha-1}-\frac{u^{\alpha-1}+v^{\alpha-1}}2\right].$$
Now put $q:=\alpha-1>0$. Since $0<c<1$, we have $u,v>0$, $u\ne v$, and $0<uv=1-c^2<1$. Therefore
$$(uv)^q<(uv)^{q/2}\le\frac{u^q+v^q}{2},$$
where the last inequality is the arithmetic–geometric mean inequality (strict because $u^q\ne v^q$). Thus the bracket is negative and, since $uv>0$, the determinant is negative. A positive semidefinite matrix has nonnegative determinant; hence $B^\alpha-A^\alpha$ is not positive semidefinite (it has a negative eigenvalue, since its trace is positive). $\square$

### Corollary 4.2 (fractional Hamiltonian order reversal for every $\alpha>1$)

For every $\alpha>1$ there exist positive semidefinite operators $H_1,H_2$ with $0\le H_1\le H_2$ but $H_1^\alpha\nleq H_2^\alpha$. Take $H_1=A$ and $H_2=B$ from Counterexample 4.1. Thus the threshold $\alpha=1$ is sharp: fractional powers preserve the order of quantum Hamiltonians/observables exactly in the sublinear range $0\le\alpha\le1$, and fail in the superlinear range.

### Counterexample 4.3 (operator convexity fails outside $[1,2]$)

1. **$0<\alpha<1$:** take $A=I_2$ and $B=3I_2$, so $\frac{A+B}{2}=2I_2$. Strict concavity of $t\mapsto t^\alpha$ on $(0,\infty)$ gives
   $$2^\alpha=\left(\frac{1+3}{2}\right)^\alpha>\frac{1+3^\alpha}{2}.$$
   Hence
   $$\left(\frac{A+B}{2}\right)^\alpha=2^\alpha I_2
   \nleq \frac{I_2+3^\alpha I_2}{2}=\frac{A^\alpha+B^\alpha}{2}.$$
   So $t^\alpha$ is not operator convex for any $0<\alpha<1$.
2. **$\alpha=2$:** convex by Theorem 3.2.
3. **$\alpha=3$:** take
   $$A=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
   B=\begin{pmatrix}5/4&-1/4\\-1/4&1/4\end{pmatrix},\qquad
   C=\frac{A+B}{2}=\begin{pmatrix}9/8&-1/8\\-1/8&1/8\end{pmatrix}.$$
   Direct matrix multiplication gives
   $$\frac{A^3+B^3}{2}-C^3
   =\begin{pmatrix}13/128&-9/128\\-9/128&5/128\end{pmatrix},$$
   whose determinant is $(65-81)/128^2=-1/1024<0$ and whose eigenvalues are
   $$\frac{9\pm\sqrt{97}}{128},\qquad \frac{9-\sqrt{97}}{128}<0.$$
   Hence the convexity inequality fails at $\alpha=3$.
4. **Every $\alpha>2$:** by the classical Bendat–Sherman/Löwner characterization of operator convex functions, if $f$ is operator convex on $[0,\infty)$ and $f(0)=0$, then its divided difference at $0$, $t\mapsto f(t)/t$, is operator monotone on $(0,\infty)$. For $f(t)=t^\alpha$ this divided difference is $t^{\alpha-1}$. If $\alpha>2$, then $\alpha-1>1$, and Counterexample 4.1 shows that $t^{\alpha-1}$ is not operator monotone. Hence $t^\alpha$ is not operator convex for any $\alpha>2$.

### Counterexample 4.4 (operator concavity fails for every $\alpha>1$)

Take $A=I_2$, $B=3I_2$. Strict convexity of $t^\alpha$ for $\alpha>1$ gives
$$2^\alpha<\frac{1+3^\alpha}{2},$$
so the operator concavity inequality for the midpoint fails.

### Theorem 4.5 (complete sharp classification on $[0,\infty)$)

For $\alpha>0$, the map $A\mapsto A^\alpha$ on positive semidefinite operators satisfies:

| property | holds exactly for |
|---|---|
| operator monotone | $0\le\alpha\le1$ |
| operator concave | $0\le\alpha\le1$ |
| operator convex | $1\le\alpha\le2$ |

#### Proof

The sufficiency statements are Theorems 3.1 and 3.2 (together with the endpoint $\alpha=2$ in Theorem 3.2). The necessity statements are Counterexample 4.1 (monotonicity for $\alpha>1$), Counterexample 4.4 (concavity for $\alpha>1$; for $\alpha<1$ concavity is true by Theorem 3.1), Counterexample 4.3 (convexity for $\alpha<1$ and for $\alpha>2$, and $\alpha=2$ is true). $\square$

## 5. Trace powers, fractional purity and Rényi entropy

### PROPOSITION 5.1 (trace convexity and concavity)

Let $A,B\ge0$ and $\lambda\in[0,1]$. Then:

1. For $\alpha\ge1$,
   $$\operatorname{Tr}(\lambda A+(1-\lambda)B)^\alpha
   \le \lambda\operatorname{Tr}A^\alpha+(1-\lambda)\operatorname{Tr}B^\alpha.$$
2. For $0\le\alpha\le1$,
   $$\operatorname{Tr}(\lambda A+(1-\lambda)B)^\alpha
   \ge \lambda\operatorname{Tr}A^\alpha+(1-\lambda)\operatorname{Tr}B^\alpha.$$

#### Proof

For $0\le\alpha\le1$, the inequality is the trace of the operator concavity inequality of Theorem 3.1. For $1\le\alpha\le2$, it is the trace of operator convexity of Theorem 3.2. For $\alpha>2$, use classical Schatten duality: for $p=\alpha\ge1$ and $q=p/(p-1)$,
$$\operatorname{Tr}A^p=\|A\|_p^p=\sup_{Y\ne0}\frac{|\operatorname{Tr}(YA)|^p}{\|Y\|_q^p}.$$
For fixed $Y$, $A\mapsto|\operatorname{Tr}(YA)|^p$ is convex on the real vector space of Hermitian matrices because $A\mapsto\operatorname{Tr}(YA)$ is real-linear and $t\mapsto|t|^p$ is convex for $p\ge1$; a supremum of convex functions is convex. This gives the claim for all $p>1$; $p=1$ is linear. $\square$

### PROPOSITION 5.2 (fractional purity under unital quantum channels: sign flip at $\alpha=1$)

Let $\Phi:M_n(\mathbb C)\to M_n(\mathbb C)$ be a unital CPTP map and let $\rho$ be a density matrix. Then:
$$\operatorname{Tr}\big(\Phi(\rho)^\alpha\big)\ge\operatorname{Tr}(\rho^\alpha)
\quad(0<\alpha<1),$$
$$\operatorname{Tr}\big(\Phi(\rho)^\alpha\big)\le\operatorname{Tr}(\rho^\alpha)
\quad(1<\alpha\le2),$$
with equality at $\alpha=1$ trivially.

#### Proof

We use the classical Davis–Choi–Jensen operator inequality for a unital CPTP map $\Phi$: if $f$ is operator convex on an interval containing the spectrum of $A$, then $f(\Phi(A))\le\Phi(f(A))$; if $f$ is operator concave, the inequality is reversed. Applying this to $f(t)=t^\alpha$ and taking the trace, using trace preservation $\operatorname{Tr}\Phi(f(\rho))=\operatorname{Tr}f(\rho)$, gives the two assertions from Theorems 3.1 and 3.2. $\square$

### Corollary 5.3 (Rényi entropy is nondecreasing under unital noise for $0<\alpha\le2$)

Under the hypotheses of Proposition 5.2, for every $\alpha\in(0,2]$, $\alpha\ne1$,
$$S_\alpha(\Phi(\rho))\ge S_\alpha(\rho).$$
Equivalently, for $0<\alpha<1$ the increase of fractional purity is turned into an increase of entropy by the positive denominator $1-\alpha>0$, while for $1<\alpha\le2$ the decrease of fractional purity is turned into an increase of entropy by the negative denominator $1-\alpha<0$. For $\alpha=1$ the same monotonicity is the classical monotonicity of von Neumann entropy under unital channels. $\square$

### Counterexample 5.4 (Rényi entropy concavity fails at order $3$)

Let $\rho=\operatorname{diag}(1/10,9/10)$ and $\sigma=\operatorname{diag}(1/4,3/4)$. Then $S_3$ is not concave at the midpoint:
$$S_3\left(\frac{\rho+\sigma}{2}\right)
<\frac{S_3(\rho)+S_3(\sigma)}{2}.$$

#### Proof

For a diagonal density matrix with eigenvalues $p,1-p$,
$$T(p):=\operatorname{Tr}\rho^3=p^3+(1-p)^3,\qquad S_3(\rho)=-\frac12\log T(p).$$
Compute exactly:
$$T(1/10)=\frac{73}{100},\qquad
T(1/4)=\frac{7}{16},\qquad
\frac{\rho+\sigma}{2}=\operatorname{diag}\left(\frac{7}{40},\frac{33}{40}\right),\qquad
T(7/40)=\frac{907}{1600}.$$
Now
$$T(7/40)^2-T(1/10)T(1/4)
=\frac{907^2}{1600^2}-\frac{73}{100}\cdot\frac{7}{16}
=\frac{5049}{2560000}>0.$$
Equivalently $\log T(7/40)>\tfrac12[\log T(1/10)+\log T(1/4)]$. Multiplying by $-1/2$ reverses the inequality and gives the claimed failure of concavity. $\square$

Thus Rényi entropy is not concave in general for orders $\alpha>1$, even on commuting qubit states at order $3$; its von Neumann limit and the range $0<\alpha\le1$ are special.

## 6. Linearised fractional power and complete positivity

The unnormalised map $\rho\mapsto\rho^\alpha$ is not a quantum channel for $\alpha\ne1$: it fails linearity and trace preservation. Indeed, for $A=2I_2$,
$$(2I_2)^\alpha=2^\alpha I_2\ne 2 I_2=2(I_2)^\alpha\qquad(\alpha\ne1),$$
so homogeneity fails; and for $\rho=I_2/2$, $\operatorname{Tr}\rho^\alpha=2^{1-\alpha}\ne1$ unless $\alpha=1$. The normalised map $\rho\mapsto\rho^\alpha/\operatorname{Tr}\rho^\alpha$ is nonlinear. A natural linear object is the Fréchet derivative at a full-rank state; its complete positivity has a sharp threshold.

### Lemma 6.1 (Fréchet derivative as a Schur multiplier)

Let $X=\operatorname{diag}(\lambda_1,\dots,\lambda_n)>0$ and $\alpha>0$. Then, for every matrix $Y$,
$$\big(D_\alpha(X)[Y]\big)_{ij}
=C_{ij}Y_{ij},\qquad
C_{ij}:=\begin{cases}
\dfrac{\lambda_i^\alpha-\lambda_j^\alpha}{\lambda_i-\lambda_j},&i\ne j,\\[6pt]
\alpha\lambda_i^{\alpha-1},&i=j.
\end{cases}$$
In particular, for $0<\alpha<1$ one also has the positive integral representation
$$D_\alpha(X)[Y]
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^\alpha (X+sI)^{-1}Y(X+sI)^{-1}\,ds.$$

#### Proof

The divided-difference formula follows from the resolvent contour formula
$$D_\alpha(X)[Y]=\frac{1}{2\pi i}\oint_\Gamma z^\alpha (zI-X)^{-1}Y(zI-X)^{-1}\,dz$$
(or from the standard first-order perturbation theory in an eigenbasis of $X$); the $(i,j)$ entry picks the residues at $z=\lambda_i$ and $z=\lambda_j$ and gives $(\lambda_i^\alpha-\lambda_j^\alpha)/(\lambda_i-\lambda_j)Y_{ij}$, with the diagonal limit $\alpha\lambda_i^{\alpha-1}Y_{ii}$. For $0<\alpha<1$, differentiate the integral representation of Lemma 2.2: since $X(X+sI)^{-1}=I-s(X+sI)^{-1}$, the derivative of this identity in a direction $Y$ is $s(X+sI)^{-1}Y(X+sI)^{-1}$ (equivalently, differentiate $(X+sI)^{-1}$ and use the product rule); inserting this under the integral yields the stated positive representation. $\square$

### Theorem 6.2 (sharp complete-positivity threshold for the linearised fractional power)

Fix $\alpha>0$. The Fréchet derivative $D_\alpha(X)$ is a completely positive linear map for **every** positive definite $X$ if and only if $0<\alpha\le1$ (with $\alpha=1$ giving the identity map $D_1(X)[Y]=Y$). For every $\alpha>1$ there exists a positive definite $X$ at which $D_\alpha(X)$ is not even positive, hence not completely positive.

#### Proof

**(i) $0<\alpha\le1$: CP.** For $0<\alpha<1$, the integral representation in Lemma 6.1 is an integral with positive scalar weight of maps $Y\mapsto A_s Y A_s$ with $A_s=(X+sI)^{-1}>0$. Each such map is CP (a Kraus map with one Kraus operator $A_s$), and a positive integral of CP maps is CP. For $\alpha=1$, $D_1(X)$ is the identity map, which is CP.

**(ii) $\alpha>1$: failure.** Choose
$$X=\operatorname{diag}(1,r),\qquad r>1.$$
By Lemma 6.1 the multiplier matrix is
$$C(r)=\begin{pmatrix}
\alpha & K(r)\\[3pt]
K(r)&\alpha r^{\alpha-1}
\end{pmatrix},\qquad
K(r):=\frac{r^\alpha-1}{r-1}.$$
Its determinant is
$$\det C(r)=\alpha^2r^{\alpha-1}-K(r)^2.$$
As $r\to\infty$, $K(r)=r^{\alpha-1}(1+o(1))$, so
$$\det C(r)=r^{2\alpha-2}\big(\alpha^2r^{1-\alpha}-(1+o(1))^2\big)\longrightarrow-\infty$$
because $1-\alpha<0$. Thus for all sufficiently large $r$, $C(r)$ is indefinite. Take the positive semidefinite rank-one matrix $Y=|v\rangle\langle v|$ with $v=(1,1)^T$. Then, by Lemma 6.1, $D_\alpha(X)[Y]$ has matrix entries $C_{ij}Y_{ij}=C_{ij}$, i.e. $D_\alpha(X)[Y]=C(r)$, which is indefinite. Hence $D_\alpha(X)$ does not map this positive semidefinite $Y$ to a positive semidefinite matrix, so it is not positive and therefore not CP. Normalising $X$ to a density matrix $X/(1+r)$ multiplies the derivative by a positive scalar and preserves the failure of positivity. $\square$

### Corollary 6.3 (no complete-positivity of superlinear fractional linearisations)

For every $\alpha>1$, the tangent map to the fractional power operation at some full-rank density matrix is not a positive quantum operation, while for $0<\alpha\le1$ the tangent map is completely positive at every full-rank state. This is another sharp threshold at $\alpha=1$, independent of the operator-order and convexity thresholds.

## 7. Fractional powers of Hamiltonians and operator ordering

### PROPOSITION 7.1 (Hamiltonian order preservation is a sublinear phenomenon)

Let $H_1,H_2$ be bounded positive semidefinite operators on $\mathcal H$ with $0\le H_1\le H_2$. If $0\le\alpha\le1$, then $H_1^\alpha\le H_2^\alpha$. For every $\alpha>1$ there exist $0\le H_1\le H_2$ with $H_1^\alpha\nleq H_2^\alpha$.

#### Proof

For $0\le\alpha\le1$ this is the operator monotonicity statement of Theorem 3.1. For $\alpha>1$, take $H_1=A$, $H_2=B$ from Counterexample 4.1; clearly $0\le A\le B$ and the determinant computed there is negative, so $A^\alpha\nleq B^\alpha$. $\square$

Thus, if one constructs a "fractional Hamiltonian" $H^\alpha$ from a self-adjoint Hamiltonian by spectral calculus, the map is order-preserving only for $0\le\alpha\le1$. For superlinear powers, even a two-level system exhibits an order reversal: a positive perturbation of the Hamiltonian can decrease the fractional-power operator in the Loewner order. This is an operator-calculus obstruction independent of any choice between spectral, restricted, or other fractional Laplacians.

## 8. Numerical verification

The script `verify.py` performs the finite-dimensional checks and writes `verification_output.txt`. It uses `numpy` and `scipy.linalg.fractional_matrix_power` for matrix powers and `scipy.integrate.quad` for the scalar integral representations. The computations confirm:

* the scalar integral representations of Lemma 2.2 to numerical quadrature accuracy (relative errors below $10^{-7}$ on the tested grid);
* operator monotonicity of $A^\alpha$ for $0<\alpha\le1$ on 500 random $3\times3$ positive pairs for each tested $\alpha$ (minimum eigenvalue of $B^\alpha-A^\alpha$ nonnegative);
* the monotonicity counterexample of Counterexample 4.1 for every tested $\alpha>1$: the computed determinant agrees with the closed formula, e.g. at $\alpha=2$ both give $-0.25$, and the eigenvalues of $B^\alpha-A^\alpha$ include a negative one;
* operator convexity for $1\le\alpha\le2$ on random pairs, and failure at $\alpha=0.25,0.5,0.75$ and $\alpha=3,4,5$; at $\alpha=3$ the computed eigenvalues are $-0.0066317$ and $0.1472567$, matching $(9\pm\sqrt{97})/128$;
* trace concavity for $0<\alpha<1$ and trace convexity for $\alpha>1$ on random $3\times3$ positive matrices;
* the sign flip of Proposition 5.2 for random unital (random-unitary) channels: $\operatorname{Tr}(\Phi(\rho)^\alpha)-\operatorname{Tr}(\rho^\alpha)>0$ for $\alpha=0.5,0.8$ and $<0$ for $\alpha=1.2,1.5,2.0$;
* the exact rational Rényi-3 counterexample: $T(7/40)^2-T(1/10)T(1/4)=5049/2560000>0$ and $S_3((\rho+\sigma)/2)-(S_3(\rho)+S_3(\sigma))/2\approx-0.0015391$;
* the complete-positivity threshold for the linearised map at $X=\operatorname{diag}(1,16)$: the Loewner matrix determinant is positive for $\alpha=0.25,0.5,0.75$, zero at $\alpha=1$, and negative for $\alpha=1.25,1.5,2,3$ (e.g. $\det C=-225$ at $\alpha=2$).

These numerical checks are diagnostic only; the mathematical proofs are those of Sections 2–7.

## 9. Open points

1. **Non-positive/fractional negative orders.** We treated $\alpha\ge0$ on the positive semidefinite cone. On $X>0$, negative powers $X^\alpha$ ($\alpha<0$) have a different operator-monotonicity/convexity classification; extending the explicit $2\times2$ proof to all real $\alpha$ on $(0,\infty)$ is straightforward algebra but was not needed here.
2. **Infinite-dimensional CP thresholds.** The finite-dimensional Fréchet derivative and unital-channel results should be extended to bounded/ unbounded operators with domains; the integral representation of Lemma 2.2 is strong under natural domain conditions, but a full unbounded-operator theorem is left open.
3. **Sharp Rényi concavity threshold.** Counterexample 5.4 proves failure of concavity at order $3$; the exact set of orders $\alpha>1$ and dimensions $n$ for which $S_\alpha$ is concave on density matrices is a classical matrix-analysis question not settled here (it is known that concavity holds in the range $0<\alpha\le1$).
4. **Quantum data-processing for general CPTP maps and all $\alpha$.** Proposition 5.2 and Corollary 5.3 concern unital maps and $0<\alpha\le2$; the sharp order threshold for a general non-unital channel and for Rényi divergences is left open here.
5. **Physical interpretation.** Fractional powers of density matrices are not linear quantum channels; the derivative threshold of Theorem 6.2 says that any linearised superlinear fractional update cannot be completely positive at a non-scalar full-rank state. Whether specific nonlinear, normalised fractional dynamics can be physically realised as effective open-system dynamics is a separate dynamical question not answered by this static operator analysis.

## 10. References

See `references.md`. The classical inputs used in the proofs are the Löwner/Heinz operator monotonicity theory, the Bendat–Sherman operator-convex characterization, the Davis–Choi–Jensen operator inequality for unital CPTP maps, and Schatten duality. The sharp statements and explicit counterexamples in Sections 3–7 are proved in the present report; no priority claim is made.
