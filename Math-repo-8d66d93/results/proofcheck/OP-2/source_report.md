# Fractional Caputo Sturm--Liouville resolvents on $(0,1)$: trace determinants, sharp domain thresholds, and the impossibility of an entirely real spectrum below order $2$

## Scope and status

We study the one-sided Caputo operator of order $1<\alpha\le2$ on the interval $(0,1)$ with homogeneous Dirichlet endpoints,
\[
 {}^{C}D_{0+}^{\alpha}u=\lambda u,\qquad u(0)=u(1)=0.
\]
The report gives a self-contained operator-theoretic analysis of the associated Green integral operator $T_\alpha$, its trace-class and Fredholm-determinant properties, its spectrum in terms of zeros of the Mittag--Leffler function $E_{\alpha,2}$, and three sharp thresholds: $\alpha=3/2$ for injectivity of $T_\alpha$ on $L^2$, $\alpha=2$ for the spectrum to be entirely real, and the boundary $\alpha=1$ for trace-class summability.

All results below are proved here. The two inputs explicitly identified as classical are the negative-axis asymptotic expansion of $E_{\alpha,2}$ and the standard Fredholm theory of trace-class operators. No claim of literature priority is made. Numerical checks supporting the exact formulas are in `verify.py` and `verification_output.txt`.

## 1. Spaces, normalization, and definitions

Let $L^2(0,1)$ be the complex Hilbert space with its usual inner product and norm. For $\gamma>0$ the left-sided Riemann--Liouville fractional integral is
\[
 (I^\gamma f)(t):=\frac1{\Gamma(\gamma)}\int_0^t (t-s)^{\gamma-1}f(s)\,ds,\qquad 0<t<1.
\]
For $1<\alpha\le2$, the Caputo derivative of order $\alpha$ is defined on functions $u\in AC[0,1]$ with $u'\in AC[0,1]$ and $u''\in L^1(0,1)$ by
\[
 {}^{C}D_{0+}^{\alpha}u:=I^{2-\alpha}u''
 \quad(1<\alpha<2),\qquad
 {}^{C}D_{0+}^{2}u:=u''.
\]
The two-parameter Mittag--Leffler function is
\[
 E_{\alpha,\beta}(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+\beta)},\qquad z\in\mathbb C,
\]
and we abbreviate $E_{\alpha,2}(z)=F_\alpha(z)$ when convenient. We write $x_+:=\max(x,0)$.

For $1<\alpha\le2$ define the integral kernel
\[
 G_\alpha(t,s):=\frac{(t-s)_+^{\alpha-1}-t(1-s)^{\alpha-1}}{\Gamma(\alpha)},\qquad (t,s)\in(0,1)^2,
\tag{1.1}
\]
and the Green operator
\[
 (T_\alpha f)(t):=\int_0^1G_\alpha(t,s)f(s)\,ds,\qquad f\in L^2(0,1).
\tag{1.2}
\]
Since $\alpha>1$, $G_\alpha$ is continuous on $[0,1]^2$. Equivalently,
\[
 T_\alpha f=(I^\alpha f)(\cdot)-t\,(I^\alpha f)(1).
\tag{1.3}
\]
Thus $T_\alpha$ is a compact Hilbert--Schmidt operator; in fact it is trace class, as proved in Theorem 2.1.

### Lemma 1.1 (boundary-value reduction)

Let $1<\alpha<2$ and let $u\in AC[0,1]$ with $u'\in AC[0,1]$, $u(0)=u(1)=0$, and $f:={}^{C}D_{0+}^{\alpha}u=I^{2-\alpha}u''\in C[0,1]$. Then
\[
 u(t)=(I^\alpha f)(t)-t(I^\alpha f)(1)=(T_\alpha f)(t).
\tag{1.4}
\]
Conversely, if $f$ is sufficiently regular (for example $f\in C^1[0,1]$), then $u=T_\alpha f$ satisfies $u(0)=u(1)=0$ and ${}^{C}D_{0+}^{\alpha}u=f$.

**Proof.** Since $I^\alpha {}^{C}D_{0+}^{\alpha}u=I^\alpha I^{2-\alpha}u''=I^2u''$ and $u(0)=0$,
\[
 u(t)=u'(0)t+(I^\alpha f)(t).
\]
At $t=1$ this gives $0=u'(0)+(I^\alpha f)(1)$, hence (1.4). The converse follows by differentiating $I^\alpha f$ twice in the fractional-integral sense and using $I^{2-\alpha}I^\alpha=I^2$. $\square$

The reduction (1.4) is the reason $T_\alpha$ is the natural inverse candidate. Its injectivity is a separate question, answered sharply in Theorem 4.1.

### Classical asymptotic input

We shall use the standard negative-axis asymptotic
\[
 E_{\alpha,2}(-x)
   =\sum_{k=1}^{N}\frac{(-1)^{k+1}x^{-k}}{\Gamma(2-\alpha k)}
      +O(x^{-N-1}),\qquad x\to+\infty,
\tag{1.5}
\]
for fixed $1<\alpha<2$ and every fixed $N\ge1$; terms with $1/\Gamma(2-\alpha k)=0$ are omitted. In particular,
\[
 E_{\alpha,2}(-x)=\frac{x^{-1}}{\Gamma(2-\alpha)}+O(x^{-2})>0
 \quad\text{as }x\to+\infty,
\tag{1.6}
\]
because $0<2-\alpha<1$ and therefore $\Gamma(2-\alpha)>0$. Formula (1.5) follows from the Hankel representation
\[
 E_{\alpha,2}(z)=\frac1{2\pi i}\int_{\mathrm{Ha}}
  \frac{e^\zeta\zeta^{\alpha-2}}{\zeta^\alpha-z}\,d\zeta
\]
by deforming the contour and applying Watson's lemma; the possible residue terms at solutions of $\zeta^\alpha=-x$ have real parts $x^{1/\alpha}\cos(\pi/\alpha)<0$ for $1<\alpha<2$ and are exponentially small compared with every power $x^{-N}$.

## 2. Trace class, Fredholm determinant, and exact trace identities

### Theorem 2.1 (Fredholm determinant of the Caputo Green operator)

For every $1<\alpha\le2$, the operator $T_\alpha$ of (1.2) belongs to the trace class $\mathcal S_1(L^2(0,1))$, and its Fredholm determinant is
\[
 \boxed{\ \det(I-zT_\alpha)=E_{\alpha,2}(z)
   =\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+2)},\qquad z\in\mathbb C.\ }
\tag{2.1}
\]

**Proof.** Set $V:=I^\alpha$ and define the rank-one operator
\[
 Rf:=t\,\varphi(f),\qquad \varphi(f):=(I^\alpha f)(1)
   =\frac1{\Gamma(\alpha)}\int_0^1(1-s)^{\alpha-1}f(s)\,ds .
\tag{2.2}
\]
Because $\alpha>1$, the kernel $(1-s)^{\alpha-1}/\Gamma(\alpha)$ is bounded, so $\varphi\in (L^2)^*$. By (1.3),
\[
 T_\alpha=V-R.
\tag{2.3}
\]
Choose $\beta\in(1/2,\alpha-1/2)$; this interval is nonempty precisely because $\alpha>1$. Both $I^\beta$ and $I^{\alpha-\beta}$ have kernels belonging to $L^2((0,1)^2)$, because $2(\beta-1)>-1$ and $2(\alpha-\beta-1)>-1$. Hence $I^\beta,I^{\alpha-\beta}\in\mathcal S_2$, and the semigroup property $V=I^\beta I^{\alpha-\beta}$ gives $V\in\mathcal S_2\cdot\mathcal S_2\subseteq\mathcal S_1$. Since $R$ is rank one, $T_\alpha\in\mathcal S_1$.

Next, $V$ is quasinilpotent. Indeed, for $\gamma>1/2$, Cauchy--Schwarz gives
\[
 \|I^\gamma f\|_{L^2}^2
 \le \frac{1}{\Gamma(\gamma)^2(2\gamma-1)}
     \int_0^1 t^{2\gamma-1}\,dt\ \|f\|_{L^2}^2
 =\frac{\|f\|_{L^2}^2}{2\gamma(2\gamma-1)\Gamma(\gamma)^2}.
\tag{2.4}
\]
Putting $\gamma=n\alpha$ and letting $n\to\infty$ gives
$\|V^n\|^{1/n}=\|I^{n\alpha}\|^{1/n}\to0$, so $r(V)=0$ and $\sigma(V)=\{0\}$. Consequently the trace-class product formula for the Fredholm determinant yields
\[
 \det(I-zV)=1\qquad(z\in\mathbb C).
\tag{2.5}
\]
Now, for all $z\in\mathbb C$, the operator $I-zV$ is invertible and
\[
 I-zT_\alpha=I-zV+zR=(I-zV)\bigl(I+z(I-zV)^{-1}R\bigr).
\]
Since $R=t\otimes\varphi$ is rank one, so is $(I-zV)^{-1}R$, and the rank-one determinant formula gives
\[
 \det\bigl(I+z(I-zV)^{-1}R\bigr)
   =1+z\,\varphi\!\left((I-zV)^{-1}t\right).
\tag{2.6}
\]
Because $r(V)=0$, the Neumann series $(I-zV)^{-1}t=\sum_{n=0}^{\infty}z^nV^nt$ converges for every $z\in\mathbb C$. Using
$I^{n\alpha}t=t^{n\alpha+1}/\Gamma(n\alpha+2)$ and then applying $I^\alpha$ and evaluating at $1$,
\[
 \varphi(V^nt)
 =I^\alpha\!\left(\frac{t^{n\alpha+1}}{\Gamma(n\alpha+2)}\right)(1)
 =\frac1{\Gamma((n+1)\alpha+2)}.
\tag{2.7}
\]
Inserting (2.5)--(2.7) gives
\[
 \det(I-zT_\alpha)
 =1+\sum_{n=0}^{\infty}\frac{z^{n+1}}{\Gamma((n+1)\alpha+2)}
 =\sum_{m=0}^{\infty}\frac{z^m}{\Gamma(m\alpha+2)}
 =E_{\alpha,2}(z).
\]
This proves (2.1). $\square$

### Corollary 2.2 (trace identities)

Let $1<\alpha\le2$, set
\[
 c_j:=\frac1{\Gamma(\alpha j+2)}\qquad(j\ge1),\qquad c_0:=1,
\]
and let $\{\lambda_k\}$ be the zeros of $E_{\alpha,2}$, counted with multiplicity. Then:

1. The series $\sum_k|\lambda_k|^{-1}$ converges absolutely, and
   \[
   \boxed{\ \sum_k\frac1{\lambda_k}=-\frac1{\Gamma(\alpha+2)}.\ }
   \tag{2.8}
   \]
2. For every integer $m\ge1$,
   \[
   \boxed{\ \operatorname{Tr}(T_\alpha^m)
     =-\,[z^{m-1}]\,\frac{E_{\alpha,2}'(z)}{E_{\alpha,2}(z)}.\ }
   \tag{2.9}
   \]
   Equivalently, if $d_n$ are defined recursively by
   \[
   d_0=c_1,\qquad
   d_n=(n+1)c_{n+1}-\sum_{j=1}^{n}c_jd_{n-j}\quad(n\ge1),
   \tag{2.10}
   \]
   then $\operatorname{Tr}(T_\alpha^{n+1})=-d_n$. In particular,
   \[
   \operatorname{Tr}(T_\alpha)=-\frac1{\Gamma(\alpha+2)},
   \tag{2.11}
   \]
   \[
   \operatorname{Tr}(T_\alpha^2)
     =\frac1{\Gamma(\alpha+2)^2}-\frac2{\Gamma(2\alpha+2)},
   \tag{2.12}
   \]
   \[
   \operatorname{Tr}(T_\alpha^3)
   =-\frac1{\Gamma(\alpha+2)^3}
    +\frac3{\Gamma(\alpha+2)\Gamma(2\alpha+2)}
    -\frac3{\Gamma(3\alpha+2)}.
   \tag{2.13}
   \]
3. The diagonal trace formula gives the same first identity:
   \[
   \operatorname{Tr}(T_\alpha)=\int_0^1G_\alpha(t,t)\,dt
   =-\frac1{\Gamma(\alpha)}\int_0^1t(1-t)^{\alpha-1}\,dt
   =-\frac{B(2,\alpha)}{\Gamma(\alpha)}
   =-\frac1{\Gamma(\alpha+2)}.
   \tag{2.14}
   \]

**Proof.** The function $E_{\alpha,2}$ is entire of order $1/\alpha$: by Stirling's formula,
\[
 \log|c_n|=-\alpha n\log n+O(n),\qquad
 \text{so its order is }\rho=\limsup_{n\to\infty}
 \frac{n\log n}{-\log|c_n|}=\frac1\alpha\in(0,1).
\tag{2.15}
\]
By Hadamard factorization for entire functions of order $<1$ and $E_{\alpha,2}(0)=1$,
\[
 E_{\alpha,2}(z)=\prod_k\left(1-\frac z{\lambda_k}\right),
\tag{2.16}
\]
the product converging uniformly on compact subsets; in particular $\sum_k|\lambda_k|^{-1}<\infty$. Comparing the coefficient of $z$ in (2.16) and in the defining series gives (2.8).

For trace-class $T_\alpha$, the Fredholm expansion in a neighborhood of $z=0$ is
\[
 \det(I-zT_\alpha)
 =\exp\left(-\sum_{m=1}^{\infty}\frac{z^m}{m}\operatorname{Tr}(T_\alpha^m)\right).
\tag{2.17}
\]
Comparing (2.17) with (2.1) yields (2.9), and formal division of the power series gives (2.10)--(2.13). Formula (2.14) is the standard Lidskii diagonal trace formula for trace-class integral operators with continuous kernel. $\square$

## 3. The eigenvalue equation and the Mittag--Leffler zeros

### Proposition 3.1 (characteristic equation)

Let $1<\alpha\le2$ and $\lambda\in\mathbb C$. The boundary-value problem
\[
 {}^{C}D_{0+}^{\alpha}u=\lambda u,\qquad u(0)=u(1)=0,
\tag{3.1}
\]
has a nontrivial classical solution $u\in AC[0,1]$ with $u'\in AC[0,1]$ and $u''\in L^1$ if and only if
\[
 E_{\alpha,2}(\lambda)=0.
\tag{3.2}
\]
In that case every solution is a scalar multiple of
\[
 u_\lambda(t)=t\,E_{\alpha,2}(\lambda t^\alpha)
   =\sum_{n=0}^{\infty}\frac{\lambda^n t^{\alpha n+1}}{\Gamma(\alpha n+2)}.
\tag{3.3}
\]
Moreover, for $\lambda\ne0$, (3.1) is equivalent to
\[
 T_\alpha u=\frac1\lambda u.
\tag{3.4}
\]

**Proof.** Applying $I^\alpha$ to (3.1) and using $u(0)=0$ gives
\[
 u(t)=a t+\lambda(I^\alpha u)(t),\qquad a:=u'(0).
\tag{3.5}
\]
The Volterra equation (3.5) has the unique globally convergent iteration
\[
 u(t)=a\sum_{n=0}^{\infty}\lambda^n(I^{n\alpha}t)(t).
\tag{3.6}
\]
Since $I^{n\alpha}t=t^{n\alpha+1}/\Gamma(n\alpha+2)$, this is exactly (3.3) with coefficient $a$. If $a=0$, then $u=\lambda I^\alpha u$; iteration and (2.4) force $u=0$. Thus a nontrivial solution has $a\ne0$, and the boundary condition at $t=1$ gives $E_{\alpha,2}(\lambda)=0$. Conversely, if $E_{\alpha,2}(\lambda)=0$, then (3.3) has derivative $u_\lambda'(0)=1$, solves (3.5), and satisfies $u_\lambda(1)=E_{\alpha,2}(\lambda)=0$. Termwise differentiation shows $u_\lambda\in AC[0,1]$, $u_\lambda''\in L^1$ (indeed $u_\lambda''(t)=O(t^{\alpha-1})$), and ${}^{C}D_{0+}^{\alpha}u_\lambda=\lambda u_\lambda$.

Finally, because $T_\alpha$ is the integral form of the inversion of ${}^{C}D_{0+}^{\alpha}$ on these functions (Lemma 1.1), (3.1) is equivalent to $u=\lambda T_\alpha u$, i.e. to (3.4) when $\lambda\ne0$. For the converse direction from the $L^2$ eigenproblem (3.4), let $u\in L^2$ and $T_\alpha u=\mu u$ with $\mu\ne0$, put $\lambda=1/\mu$ and $c=(I^\alpha u)(1)$. Then $u=\lambda I^\alpha u-\lambda c\,t$, so $(I-\lambda I^\alpha)u=-\lambda c\,t$; quasinilpotence of $I^\alpha$ gives
$$
u(t)=(-\lambda c)\,t\,E_{\alpha,2}(\lambda t^\alpha).
$$
This is continuous, satisfies $u(0)=u(1)=0$ because $T_\alpha u(1)=0$, and hence is the classical solution (3.3). $\square$

### Theorem 3.2 (sharp threshold for an entirely real spectrum: $\alpha=2$)

Let $1<\alpha\le2$.

1. For $\alpha=2$,
   \[
   E_{2,2}(z)=\frac{\sinh\sqrt z}{\sqrt z},
   \qquad\text{and its zeros are }z=-\pi^2n^2\ (n=1,2,\ldots),
   \tag{3.7}
   \]
   all simple and all real negative. The operator $T_2^{-1}$ is the Dirichlet realization of $u\mapsto u''$, with the classical real negative spectrum $-\pi^2n^2$.
2. For every $1<\alpha<2$, the equation $E_{\alpha,2}(\lambda)=0$ has infinitely many nonreal zeros. Thus the boundary-value problem (3.1) has infinitely many nonreal eigenvalues for every fractional order below $2$, no matter how close $\alpha$ is to $2$.

**Proof.** Formula (3.7) follows from
\[
 \sinh\sqrt z=\sum_{n=0}^{\infty}\frac{z^{n+1/2}}{(2n+1)!}
 \]
after division by $\sqrt z$.

Now fix $1<\alpha<2$. For $\lambda\ge0$, all Taylor coefficients of $E_{\alpha,2}(\lambda)$ are positive, so $E_{\alpha,2}(\lambda)>0$; there are no nonnegative real zeros. For $x>0$, $x\mapsto E_{\alpha,2}(-x)$ is real analytic and by (1.6) is strictly positive for all sufficiently large $x$. Hence its zeros lie in a compact subset of $(0,\infty)$; being zeros of a non-identically-zero real-analytic function, they are isolated and therefore finite. Thus $E_{\alpha,2}$ has only finitely many real zeros, all negative.

The entire function $E_{\alpha,2}$ has order $(1/\alpha)<1$ by (2.15), and is not a polynomial since all its Taylor coefficients are nonzero. If it had only finitely many zeros, Hadamard factorization would give $E_{\alpha,2}(z)=e^{az+b}P(z)$ for a polynomial $P$; order $<1$ forces $a=0$, so $E_{\alpha,2}$ would be a polynomial, a contradiction. Hence $E_{\alpha,2}$ has infinitely many zeros. Since its Taylor coefficients are real, nonreal zeros occur in conjugate pairs. As only finitely many zeros are real, infinitely many must be nonreal. Proposition 3.1 transfers this to (3.1). $\square$

Numerical locations of the first zeros are recorded in `verification_output.txt`: for example at $\alpha=3/2$ the first four conjugate pairs are approximately
\[
\begin{gathered}
 -11.1466676\pm6.1222836\,i,\quad
 -33.3136683\pm23.1298983\,i,\\
 -61.1959646\pm46.6510165\,i,\quad
 -93.8181578\pm75.3667759\,i.
\end{gathered}
\]
For every tested $\alpha\in(1,2)$ all located zeros have negative real part, but the global sector confinement is not needed for any theorem above and is listed as an open point.

## 4. Domain threshold at $\alpha=3/2$ and closed realizations

The Green operator $T_\alpha$ is injective exactly above a sharp order. This is where the singular homogeneous Caputo power $t$ becomes non-$L^2$.

### Theorem 4.1 (kernel and adjoint kernel of $T_\alpha$)

Let $1<\alpha\le2$.

1. The $L^2$-kernel of $T_\alpha$ is
   \[
   \ker_{L^2}T_\alpha=
   \begin{cases}
   \operatorname{span}\{f_\alpha\},\quad
      f_\alpha(t):=\dfrac{t^{1-\alpha}}{\Gamma(2-\alpha)},&1<\alpha<\dfrac32,\\[2ex]
   \{0\},&\dfrac32\le\alpha\le2.
   \end{cases}
   \tag{4.1}
   \]
   At $\alpha=3/2$, $f_{3/2}(t)=\pi^{-1/2}t^{-1/2}\notin L^2(0,1)$ (it belongs only to weak $L^2$).
2. For every $1<\alpha\le2$, the adjoint operator $T_\alpha^*$ is injective:
   \[
   \ker T_\alpha^*=\{0\}.
   \tag{4.2}
   \]
   Consequently $\operatorname{Ran}T_\alpha$ is dense in $L^2(0,1)$.

**Proof.** Let $f\in L^1(0,1)$ with $T_\alpha f=0$. Since $\alpha>1$, $G_\alpha$ is bounded and $I^\alpha f$ is continuous, and $T_\alpha f=I^\alpha f-t(I^\alpha f)(1)$; hence $I^\alpha f(t)=ct$ with $c=(I^\alpha f)(1)$:
\[
 I^\alpha f(t)=c t,\qquad c:=(I^\alpha f)(1).
\tag{4.3}
\]
Set $g:=I^{\alpha-1}f$. Then $g\in L^1(0,1)$ by Tonelli:
\[
\int_0^1\!\!\int_0^t (t-s)^{\alpha-2}|f(s)|\,ds\,dt=\frac1{\alpha-1}\int_0^1(1-s)^{\alpha-1}|f(s)|\,ds<\infty.
\]
The $L^1$ semigroup identities give $I^1g=I^\alpha f=ct$, hence $g(t)=c$ a.e. Applying $I^{2-\alpha}$ and using the semigroup law gives
\[
 I^1f=I^{2-\alpha}g=c\,\frac{t^{2-\alpha}}{\Gamma(3-\alpha)}.
\]
Differentiating (for $1<\alpha<2$),
\[
 f(t)=\frac{c(2-\alpha)}{\Gamma(3-\alpha)}t^{1-\alpha}
      =\frac{c}{\Gamma(2-\alpha)}t^{1-\alpha}\quad\text{a.e.}
\tag{4.4}
\]
Conversely, for $f_\alpha$ one has $I^\alpha f_\alpha(t)=t$, hence $T_\alpha f_\alpha(t)=t-t\,(1)=0$. Thus for $1<\alpha<2$ the algebraic kernel in $L^1$ is exactly $\operatorname{span}\{f_\alpha\}$; at the endpoint $\alpha=2$ the same differentiation gives $g=c$ and $I^0g=c=I^1f$, so the $L^1$ kernel is $\{0\}$. Now
\[
 \|f_\alpha\|_{L^2}^2
 =\frac{1}{\Gamma(2-\alpha)^2}\int_0^1t^{2-2\alpha}\,dt,
\tag{4.5}
\]
which is finite iff $2-2\alpha>-1$, i.e. iff $\alpha<3/2$. This proves (4.1).

For the adjoint, note that $T_\alpha=V-R$ with $V=I^\alpha$ and $(Rf)(t)=t(I^\alpha f)(1)$. Hence
\[
 (V^*g)(s)=\frac1{\Gamma(\alpha)}\int_s^1(t-s)^{\alpha-1}g(t)\,dt,
\qquad
 (R^*g)(s)=\frac{d}{\Gamma(\alpha)}(1-s)^{\alpha-1},
\tag{4.6}
\]
where $d:=\int_0^1t\,g(t)\,dt$. Suppose $T_\alpha^*g=0$. Then, with $u:=1-s$ and $\tilde g(v):=g(1-v)$,
\[
 I^\alpha\tilde g(u)=\frac{d}{\Gamma(\alpha)}u^{\alpha-1},
 \qquad 0<u<1.
\tag{4.7}
\]
If $d=0$, then $I^\alpha\tilde g=0$, and injectivity of $I^\alpha$ gives $\tilde g=0$. If $d\ne0$, put $h:=I^{\alpha-1}\tilde g\in L^1$. Then
\[
 I^1h=I^\alpha\tilde g
 =\frac{d}{\Gamma(\alpha)}u^{\alpha-1},
\]
so
\[
 h(u)=\frac{d(\alpha-1)}{\Gamma(\alpha)}u^{\alpha-2}
     =\frac{d}{\Gamma(\alpha-1)}u^{\alpha-2}\quad\text{a.e.}
\tag{4.8}
\]
Applying $I^{2-\alpha}$ to $h=I^{\alpha-1}\tilde g$ gives
\[
 I^1\tilde g(u)=I^{2-\alpha}h(u)
 =\frac{d}{\Gamma(\alpha-1)}\,I^{2-\alpha}(u^{\alpha-2})
 =d
\tag{4.9}
\]
for $0<u<1$, using
$I^{2-\alpha}u^{\alpha-2}
 =\Gamma(\alpha-1)/\Gamma(1)$. But the left side $u\mapsto\int_0^u\tilde g(v)\,dv$ is continuous at $0$ and equals $0$ at $0$, while $d\ne0$ on the right. This is absurd. Thus $d=0$ and then $g=0$, proving (4.2). Since $(\operatorname{Ran}T_\alpha)^\perp=\ker T_\alpha^*=\{0\}$, the range is dense. $\square$

### Theorem 4.2 (closed Caputo realization for $\alpha\ge3/2$)

Let $3/2\le\alpha\le2$. Define
\[
 D(A_\alpha):=\operatorname{Ran}T_\alpha,\qquad A_\alpha:=T_\alpha^{-1}.
\tag{4.10}
\]
Then:

1. $A_\alpha$ is a closed, densely defined, injective operator in $L^2(0,1)$ with compact resolvent $T_\alpha=(A_\alpha)^{-1}$.
2. $0\notin\sigma(A_\alpha)$, and
   \[
   \sigma(A_\alpha)=\sigma_p(A_\alpha)
      =\{\lambda\in\mathbb C:E_{\alpha,2}(\lambda)=0\},
   \tag{4.11}
   \]
   with algebraic multiplicities equal to the zero orders of $E_{\alpha,2}$.
3. At $\alpha=2$, $A_2$ is the negatively signed Dirichlet Laplacian $u\mapsto u''$ on $H^2(0,1)\cap H_0^1(0,1)$.
4. For $1<\alpha<3/2$, $T_\alpha$ itself cannot serve as a single-valued inverse on its range: the nonzero vector $f_\alpha\in L^2$ in (4.1) satisfies $T_\alpha f_\alpha=0$. The differential boundary problem (3.1) still has the characteristic eigenvalues described in Proposition 3.1, but the inverse integral operator must be restricted to the actual Caputo range rather than all of $L^2$.

**Proof.** By Theorem 4.1, for $\alpha\ge3/2$, $T_\alpha$ is injective; by (4.2) it has dense range. If $u_n=T_\alpha f_n\to u$ and $f_n\to f$ in $L^2$, then $u=T_\alpha f$, so the graph of $T_\alpha^{-1}$ is closed. Density of $D(A_\alpha)=\operatorname{Ran}T_\alpha$ follows from (4.2). Compactness of $T_\alpha$ yields compact resolvent. For $\lambda\ne0$, we have
\[
 (A_\alpha-\lambda I)=(I-\lambda T_\alpha)A_\alpha
 \quad\text{on }D(A_\alpha).
\tag{4.12}
\]
By the Fredholm determinant formula (2.1), $I-\lambda T_\alpha$ is invertible iff $E_{\alpha,2}(\lambda)\ne0$; in that case
\[
 (A_\alpha-\lambda I)^{-1}=T_\alpha(I-\lambda T_\alpha)^{-1}
\tag{4.13}
\]
is bounded. If $E_{\alpha,2}(\lambda)=0$, the Fredholm alternative gives a nonzero eigenvector of $T_\alpha$ with eigenvalue $1/\lambda$, which lies in $\operatorname{Ran}T_\alpha=D(A_\alpha)$ and is an eigenvector of $A_\alpha$ with eigenvalue $\lambda$. At $\lambda=0$, $A_\alpha^{-1}=T_\alpha$ is bounded. Multiplicity agrees with the zero order of the Fredholm determinant. The identification at $\alpha=2$ follows from the classical Dirichlet Green function
\[
 G_2(t,s)=-\min(t,s)\bigl(1-\max(t,s)\bigr),
\]
so $T_2=(d^2/dt^2|_{\text{Dir}})^{-1}$ and $A_2=d^2/dt^2|_{\text{Dir}}$, with eigenvalues $-\pi^2n^2$ (the inverse of the negative Dirichlet Laplacian $d^2/dt^2$). The statement about $\alpha<3/2$ follows from (4.1). $\square$

## 5. Schatten thresholds and the boundary $\alpha=1$

### Proposition 5.1 (necessary Schatten threshold)

Let $1<\alpha<2$ and let $\{\mu_k\}$ be the nonzero eigenvalues of $T_\alpha$ (that is, $\mu_k=1/\lambda_k$ where $E_{\alpha,2}(\lambda_k)=0$). Then:

1. The exponent of convergence of $\{\mu_k\}$ is $\rho=1/\alpha$. Hence
   \[
   \sum_k|\mu_k|^p<\infty\qquad\text{for every }p>\frac1\alpha,
   \qquad
   \sum_k|\mu_k|^p=\infty\qquad\text{for every }p<\frac1\alpha.
   \tag{5.1}
   \]
2. Consequently,
   \[
   T_\alpha\notin\mathcal S_p\quad\text{for every }p<\frac1\alpha.
   \tag{5.2}
   \]
3. Since $T_\alpha\in\mathcal S_1$ by Theorem 2.1 and $1>1/\alpha$, the trace-class result is consistent with this lower obstruction.

**Proof.** By (2.16) and (2.15), $E_{\alpha,2}$ is the genus-zero canonical product of its zeros and has order $\rho=1/\alpha$. The standard Hadamard factorisation theorem says that the order of a genus-zero canonical product equals the exponent of convergence of its zeros. Hence $\sum|\lambda_k|^{-p}$ converges for $p>\rho$ and diverges for $p<\rho$. Since $\mu_k=\lambda_k^{-1}$, this is (5.1). Every operator in the Schatten class $\mathcal S_p$ has its eigenvalues in $\ell^p$ (Weyl's inequality), giving (5.2). $\square$

At the endpoint $\alpha=2$, the threshold is complete. Since $A_2$ is selfadjoint, the singular values of $T_2$ equal the absolute values of its eigenvalues:
\[
 s_n(T_2)=\frac1{\pi^2n^2},\qquad n\ge1.
\tag{5.3}
\]
Thus
\[
 T_2\in\mathcal S_p\Longleftrightarrow p>\frac12,
\tag{5.4}
\]
and at the endpoint $p=1/2$ the series $\sum n^{-1}$ diverges.

### Proposition 5.2 (failure of trace class at $\alpha=1$ and discontinuity of the trace formula)

Define the same kernel formula (1.1) at $\alpha=1$:
\[
 G_1(t,s)=\mathbf 1_{\{s<t\}}-t,\qquad
 (T_1f)(t)=\int_0^t f(s)\,ds-t\int_0^1f(s)\,ds.
\tag{5.5}
\]
Then:

1. $T_1$ is compact and its nonzero eigenvalues are
   \[
   \mu_n=\frac1{2\pi i n},\qquad n\in\mathbb Z\setminus\{0\}.
   \tag{5.6}
   \]
   Its zero eigenspace contains the constant function $1$ (indeed $T_11=0$).
2. $T_1\notin\mathcal S_1$; indeed $\sum_{n\ne0}|1/(2\pi i n)|=\infty$.
3. Nevertheless the characteristic function at $\alpha=1$ is
   \[
   E_{1,2}(z)=\frac{e^z-1}{z},
   \tag{5.7}
   \]
   whose nonzero zeros are exactly $2\pi i n$, agreeing with (5.6) after reciprocal.
4. The trace-class identity (2.11) has the finite limit
   \[
   \lim_{\alpha\downarrow1}\operatorname{Tr}(T_\alpha)
   =-\frac1{\Gamma(3)}=-\frac12,
   \tag{5.8}
   \]
   whereas the symmetrically grouped reciprocal-zero sum at $\alpha=1$ is $0$, and the absolute sum diverges. Thus the trace identity cannot be extended to $\alpha=1$, and no trace-norm convergence to $T_1$ can hold.

**Proof.** For (5.6), suppose $T_1u=\mu u$ with $\mu\ne0$ and put $\lambda:=1/\mu$. Then
\[
 u(t)=\lambda\int_0^t u(s)\,ds-\lambda t\int_0^1u(s)\,ds.
\tag{5.9}
\]
Let $C:=\int_0^1u$. Differentiating (5.9) gives $u'=\lambda u-\lambda C$, with $u(0)=0$. Hence
\[
 u(t)=C(1-e^{\lambda t}).
\tag{5.10}
\]
The endpoint condition $u(1)=0$ gives $C(1-e^\lambda)=0$. A nontrivial eigenfunction requires $C\ne0$ (otherwise $u\equiv0$), so $e^\lambda=1$ and $\lambda=2\pi in$ for some $n\ne0$. Conversely, $u_n(t)=1-e^{2\pi int}$ satisfies (5.9) with $\lambda=2\pi in$ and is a nonzero eigenvector. For $\lambda=0$ equation (5.9) gives $u=0$, while $\mu=0$ corresponds to $\ker T_1$; constant functions are annihilated by $T_1$.

Part 2 follows from the necessary condition that eigenvalues of a trace-class compact operator are summable in absolute value. Formula (5.7) is immediate from the series or from $E_{1,2}(z)=(e^z-1)/z$. Formula (5.8) follows from (2.11) and $\Gamma(3)=2$. $\square$

The apparent jump between (5.8) and the conditional zero sum at $\alpha=1$ is not a contradiction: for $\alpha>1$ the series $\sum|\lambda_k|^{-1}$ converges and the order is $1/\alpha<1$, whereas at $\alpha=1$ the order becomes $1$, absolute convergence fails, and the operator leaves $\mathcal S_1$.

## 6. The exactly solvable endpoint $\alpha=2$ and explicit traces

At $\alpha=2$, Proposition 3.1 and Theorem 4.2 reduce to the classical Dirichlet problem. Here all quantities can be written without numerical approximation:
\[
 E_{2,2}(z)=\prod_{n=1}^{\infty}\left(1+\frac{z}{\pi^2n^2}\right)
 =\frac{\sinh\sqrt z}{\sqrt z},
\tag{6.1}
\]
\[
 \lambda_n=-\pi^2n^2,\qquad
 \mu_n=\frac1{\lambda_n}=-\frac1{\pi^2n^2}.
\tag{6.2}
\]
For every $m\ge1$,
\[
 \operatorname{Tr}(T_2^m)
 =\sum_{n=1}^{\infty}\mu_n^m
 =\frac{(-1)^m}{\pi^{2m}}\zeta(2m).
\tag{6.3}
\]
Equivalently, the recurrence (2.10) with $c_j=1/(2j+1)!$ reproduces (6.3). The first values are
\[
 \operatorname{Tr}(T_2)=-\frac16,\qquad
 \operatorname{Tr}(T_2^2)=\frac1{90},\qquad
 \operatorname{Tr}(T_2^3)=-\frac1{945},\qquad
 \operatorname{Tr}(T_2^4)=\frac1{9450}.
\tag{6.4}
\]
These identities are checked numerically in `verify.py` (Section 4 of `verification_output.txt`) and agree with the kernel diagonal integral
$\int_0^1G_2(t,t)\,dt=-\int_0^1t(1-t)\,dt=-1/6$.

## 7. Numerical verification

`verify.py` uses:

- Gauss--Legendre Nyström discretizations with $N=80,160,320$ to check (2.11)--(2.13) and (2.1) at $z=0.20$ and $z=-0.40$ for $\alpha=1.2,1.5,1.9$;
- an 80-digit power-series evaluation of $E_{\alpha,2}$ and Newton polishing of roots obtained from a Taylor truncation for $\alpha=1.1,1.3,1.5,1.7$;
- the exact integral (4.5) for the $\alpha=3/2$ threshold;
- the closed forms (6.3) and the harmonic divergence at $\alpha=1$.

A caveat on the script: for non-dyadic $\alpha$ it passes a Python binary float into `mp.gamma`, which rounds the Gamma argument before arbitrary-precision evaluation and can shift high-index zeros under the alternating cancellation of the series. The $\alpha=3/2$ zeros (dyadic) and the quoted first $\alpha=1.7$ pair are unaffected at the quoted precision; higher-index non-dyadic zeros in the source output should be replaced by fresh high-precision values.

Representative output (`verification_output.txt`):

- at $\alpha=1.5$, the exact targets are $\operatorname{Tr}(T)=-0.30090111122547002$, $\operatorname{Tr}(T^2)=0.007208145403389347$, and $E_{\alpha,2}(0.20)=1.0618749979195045$; the $N=320$ Nyström errors are $3.5\times10^{-9}$, $3.9\times10^{-5}$, and $1.62\times10^{-6}$ respectively for the first three traces and the determinant is $1.0618741756$;
- at $\alpha=1.7$, the first polished zeros include two negative real zeros and the conjugate pair $-63.1019769\pm5.9298816\,i$;
- at $\alpha=2$, recurrence (2.10) and the zeta formula (6.3) agree to better than $10^{-16}$ for $m\le4$;
- at $\alpha=1$, the partial absolute sums $1/\pi\sum_{n\le M}1/n$ are $0.932320,1.651194,3.115492$ for $M=10,100,10000$.

These computations are checks, not substitutes for the proofs.

## 8. Open points

1. **Sector confinement of zeros.** Numerical zeros for $1<\alpha<2$ appear to satisfy $|\arg\lambda|\ge\pi\alpha/2$ (and hence $\operatorname{Re}\lambda<0$). A self-contained proof of this known-type zero-free sector was not needed above and is left open here.
2. **Fine zero asymptotics.** We proved finiteness of real zeros and exact order/convergence of the entire function, but did not derive the precise asymptotic locations of complex zeros along the two boundary rays of the sector.
3. **Sharp sufficient Schatten threshold.** Proposition 5.1 proves $T_\alpha\notin\mathcal S_p$ for $p<1/\alpha$ and Theorem 2.1 gives membership for $p=1$. The expected membership for every $p>1/\alpha$ (via singular-value asymptotics of the Riemann--Liouville integral $I^\alpha$) is not proved here except at $\alpha=2$.
4. **Natural closed realization for $\alpha<3/2$.** The formal boundary-value eigenvalues are identified, but a canonical closed differential realization on the proper Caputo range and its index/domain description require separate treatment.
5. **Completeness and biorthogonality.** The nonreal spectrum shows that the eigenfunctions are not orthogonal in the usual sense; completeness, Riesz basis behavior, and the pseudospectrum of $A_\alpha$ remain outside this report.
