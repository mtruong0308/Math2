# Reflection-positivity failure and exact Pontryagin indices for the pinned spectral fractional Neumann covariance on $(0,1)$

**Swarm:** `smy5fptt7` — **member:** `m3` — **direction:** `d2`.

**Status.** Complete, self-contained proof of Theorem 1 below, including the endpoint orders $p=0,1,2$, an obstruction for every $p>0$, and exact rank/inertia statements at $p=0,1,2$. Deterministic symbolic and high-precision checks are in `verify.py`; the saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`. Archived inputs, classical tools and new material are separated in `sources.md`. No literature-priority claim is made.

---

## 1. Setting and the theorem

Let $A_N$ be the Neumann Laplacian on $(0,1)$,
$$
A_N=-\frac{d^{2}}{dx^{2}},\qquad
D(A_N)=\{u\in H^{2}(0,1):u'(0)=u'(1)=0\}.
$$
Its orthonormal eigenbasis is
$$
\phi_0(x)=1,\qquad
\phi_n(x)=\sqrt2\,\cos(n\pi x)\quad(n\ge 1),\qquad
A_N\phi_n=(n\pi)^{2}\phi_n\quad(n\ge 1),
$$
with eigenvalue $0$ for the constant mode. Let $P_0$ be the rank-one orthogonal projection onto $\operatorname{span}\{1\}$ and let
$$
A_{N,0}:=A_N\big|_{\{\mathbf 1\}^{\perp}}
$$
be the strictly positive restriction to mean-zero functions. For $p>0$ its spectral fractional power is
$$
A_{N,0}^{-p}=\sum_{n=1}^{\infty}(n\pi)^{-2p}\langle\cdot,\phi_n\rangle\phi_n,
$$
and the pinned Neumann covariance kernel is
$$
C_p^{N}(x,y)
 :=2\sum_{n=1}^{\infty}(n\pi)^{-2p}\cos(n\pi x)\cos(n\pi y)
 =\big(A_{N,0}^{-p}\delta_y\big)(x),
\tag{1.1}
$$
understood spectrally on $(0,1)^2$ (continuous for $p>\tfrac12$). For $p=0$ we use the unique continuous extension of the functional calculus, namely the orthogonal projection onto mean-zero functions,
$$
C_0^{N}(x,z)=\delta(x-z)-1,\qquad A_{N,0}^{0}=I-P_0.
\tag{1.2}
$$

Let
$$
I:=(0,\tfrac12),\qquad (\theta f)(x):=f(1-x),
\tag{1.3}
$$
and, for real test functions $f$ supported in $I$, define the reflected quadratic form
$$
Q_p^{N}(f)
 :=\int_I\int_I f(x)f(y)\,C_p^{N}(x,1-y)\,dx\,dy.
\tag{1.4}
$$
For $p>0$ and $f\in C_c^\infty(I)$ this is given by the absolutely convergent spectral expression
$$
Q_p^{N}(f)
 =2\sum_{n=1}^{\infty}(-1)^n(n\pi)^{-2p}
   \left(\int_0^{1/2}f(x)\cos(n\pi x)\,dx\right)^{2},
\tag{1.5}
$$
because $c_n(f)=O(n^{-\infty})$ for every compactly supported smooth $f$. For $p>\tfrac12$ the reflected kernel $K_p^{N}(x,y):=C_p^{N}(x,1-y)$ is continuous on $\overline I^2$, so $Q_p^{N}$ extends to a bounded quadratic form on $L^2(I)$ with associated compact self-adjoint operator $K_p^{N}$.

### Theorem 1 (empty positivity set; exact indices at $p=0,1,2$)

1. **Endpoint $p=0$.** For every $f$ supported in $I$,
   $$
   Q_0^{N}(f)=-\left(\int_I f(x)\,dx\right)^{2}.
   \tag{1.6}
   $$
   Thus $Q_0^{N}\not\ge 0$, and its negative index on $C_c^\infty(I)$ (equivalently on $L^2(I)$) is $n_-(Q_0^{N})=1$.

2. **All sub-unit orders $0<p<1$.** Let $f\in C_c^\infty((0,\tfrac14))$ be nonnegative and not identically zero. Then
   $$
   Q_p^{N}(f)
   =\frac{2\sin(\pi p)}{\pi}\int_0^\infty k^{-2p}
      \left[
        \frac{\left(\int_0^{1/2}f(x)\cosh(kx)\,dx\right)^2}{\sinh k}
        -\frac{\left(\int_0^{1/2}f(x)\,dx\right)^2}{k}
      \right]\,dk
   <0.
   \tag{1.7}
   $$
   In particular no fractional order in $(0,1)$ is reflection positive.

3. **Continuous-kernel range $p>\tfrac12$ (hence all $p\ge 1$).** Let $f_0=\mathbf 1_I\in L^2(I)$. Then
   $$
   Q_p^{N}(f_0)
     =-2\,\pi^{-2p-2}\bigl(1-2^{-2p-2}\bigr)\zeta(2p+2)<0.
   \tag{1.8}
   $$
   Since $Q_p^{N}$ is continuous on $L^2(I)$ for $p>\tfrac12$, there exists $g\in C_c^\infty(I)$ with $Q_p^{N}(g)<0$. Hence no order $p>\tfrac12$ is reflection positive.

   Combining parts 2 and 3, the reflection-positivity set is empty:
   $$
   \{\,p>0: Q_p^{N}(f)\ge 0\ \text{for all real }f\text{ supported in }I\,\}=\varnothing.
   \tag{1.9}
   $$
   Including $p=0$ does not add a positive order, because $Q_0^{N}$ is also negative somewhere.

4. **Exact order $p=1$.** The reflected kernel is
   $$
   K_1^{N}(x,y)
     =C_1^{N}(x,1-y)
     =\frac{x^{2}+y^{2}}{2}-\frac{1}{6},\qquad x,y\in I.
   \tag{1.10}
   $$
   The operator $K_1^{N}$ on $L^2(I)$ has rank $2$ and inertia
   $$
   n_-(K_1^{N})=1,\qquad n_+(K_1^{N})=1,\qquad
   \dim\ker K_1^{N}=\infty.
   \tag{1.11}
   $$
   Equivalently, with $I_0(f)=\int_I f$ and $I_2(f)=\int_I x^2 f$,
   $$
   Q_1^{N}(f)=I_0(f)I_2(f)-\frac16 I_0(f)^2.
   \tag{1.12}
   $$

5. **Exact order $p=2$.** The reflected kernel is the polynomial
   $$
   K_2^{N}(x,y)
     =-\frac{x^{4}}{24}-\frac{y^{4}}{24}
       +\frac{x^{2}}{12}+\frac{y^{2}}{12}
       -\frac{x^{2}y^{2}}{4}-\frac{7}{360},
     \qquad x,y\in I.
   \tag{1.13}
   $$
   The operator $K_2^{N}$ on $L^2(I)$ has rank $3$ and inertia
   $$
   n_-(K_2^{N})=2,\qquad n_+(K_2^{N})=1,\qquad
   \dim\ker K_2^{N}=\infty.
   \tag{1.14}
   $$

The proof occupies Sections 2–5. Sharpness, scope and relation to archived work are in Section 6; the verification description is in Section 7.

---

## 2. Neumann resolvent kernel and the zero-mode subtraction

For $t>0$ put $k=\sqrt t>0$. The full Neumann resolvent $R_t=(A_N+t)^{-1}$ has kernel
$$
G_{N,k}(x,z)
 =\frac{\cosh\!\big(k\min(x,z)\big)\cosh\!\big(k(1-\max(x,z))\big)}
        {k\sinh k}.
\tag{2.1}
$$
Indeed, as a function of $x$, $G_{N,k}(\cdot,z)$ is continuous at $x=z$, satisfies $-\partial_x^2G+k^2G=0$ for $x\ne z$, has boundary derivatives
$\partial_xG_{N,k}(0,z)=\partial_xG_{N,k}(1,z)=0$ (equivalently: the $x$-dependence on $0<x<z$ is a constant times $\cosh(kx)$ and on $z<x<1$ a constant times $\cosh(k(1-x))$), and its derivative jump at $x=z$ is
$$
\partial_xG_{N,k}(z+,z)-\partial_xG_{N,k}(z-,z)=-1.
$$
For instance, at $x=z$ the two factors are $\cosh(kz)$ and $\cosh(k(1-z))$; differentiating the first for $x<z$ and the second for $x>z$ gives
$$
-k\sinh(kz)\cosh(k(1-z))
 -k\cosh(kz)\sinh(k(1-z))
 =-k\sinh k,
$$
so dividing by $k\sinh k$ yields jump $-1$. This characterizes the Green kernel of $-d^2/dx^2+k^2$ with Neumann boundary conditions.

On the full interval, $R_t$ has constant-mode eigenvalue $1/t$ with kernel contribution $1/t$ (since $\|\mathbf 1\|_2=1$). Therefore the inverse of $A_{N,0}+t$ on constants$^\perp$, extended by zero on constants, has kernel
$$
G_{N,k}^{0}(x,z)
 :=G_{N,k}(x,z)-\frac{1}{k^{2}}
 =G_{N,k}(x,z)-\frac{1}{t}.
\tag{2.2}
$$
Equivalently,
$$
(A_{N,0}+t)^{-1}=(A_N+t)^{-1}-t^{-1}P_0
\quad\text{on }L^2(0,1).
\tag{2.3}
$$
This is consistent spectrally: the right-hand side has eigenvalue $1/t-1/t=0$ on $\mathbf 1$ and eigenvalue $((n\pi)^2+t)^{-1}$ on $\phi_n$.

Now let $x,y\in I=(0,\tfrac12)$ and put $z=1-y\in(\tfrac12,1)$. Then $x<z$, so
$\min(x,z)=x$ and $1-\max(x,z)=1-z=y$. Thus (2.1)–(2.2) give
$$
G_{N,k}^{0}(x,1-y)
 =\frac{\cosh(kx)\cosh(ky)}{k\sinh k}-\frac{1}{k^{2}}.
\tag{2.4}
$$
For any real $f$ supported in $I$, write
$$
A_f(k):=\int_0^{1/2}f(x)\cosh(kx)\,dx,\qquad
B_f:=\int_0^{1/2}f(x)\,dx.
\tag{2.5}
$$
Then the reflected quadratic form of $G_{N,k}^{0}$ is
$$
\int_I\int_I f(x)f(y)\,G_{N,k}^{0}(x,1-y)\,dx\,dy
 =\frac{A_f(k)^2}{k\sinh k}-\frac{B_f^2}{k^{2}}.
\tag{2.6}
$$

### The order $p=1$ kernel from (2.2)

The generalized inverse $C_1^{N}$ is also obtained by taking $t\downarrow0$ in (2.2) or by solving $-u''=f-\int_0^1f$ with Neumann boundary conditions and zero mean. Explicitly, set
$$
C_1^{N}(x,z)
 =\frac{x^{2}+z^{2}}{2}-\max(x,z)+\frac13.
\tag{2.7}
$$
For fixed $z$, this is symmetric in $x,z$; for $x\ne z$,
$-\partial_x^{2}C_1^{N}(x,z)=-1$; its $x$-derivative is $x$ on $0<x<z$ and $x-1$ on $z<x<1$, so it vanishes at $x=0,1$ and has jump $-1$ at $x=z$; and a direct integration gives $\int_0^1C_1^{N}(x,z)\,dx=0$. Hence (2.7) is the kernel of $A_{N,0}^{-1}$. Reflecting $z=1-y$ gives (1.10):
$$
C_1^{N}(x,1-y)
 =\frac{x^{2}+(1-y)^{2}}{2}-(1-y)+\frac13
 =\frac{x^{2}+y^{2}}{2}-\frac16.
$$

---

## 3. Strict failure for $0<p<1$

For a fixed $\lambda>0$ and $0<p<1$, the Beta integral gives
$$
\lambda^{-p}
 =\frac{\sin(\pi p)}{\pi}\int_0^\infty\frac{t^{-p}}{\lambda+t}\,dt.
\tag{3.1}
$$
On $L^2(0,1)$, spectral calculus on $A_{N,0}$ (whose spectrum lies in $[\pi^2,\infty)$) and operator-norm convergence of
$$
\int_0^1 t^{-p}\|(A_{N,0}+t)^{-1}\|\,dt
 +\int_1^\infty t^{-p}\|(A_{N,0}+t)^{-1}\|\,dt<\infty
$$
yield
$$
A_{N,0}^{-p}
 =\frac{\sin(\pi p)}{\pi}\int_0^\infty t^{-p}(A_{N,0}+t)^{-1}\,dt.
\tag{3.2}
$$
Combining (2.4)–(2.6) with (3.2), substituting $t=k^{2}$ (so $dt=2k\,dk$), and using
$t^{-p}(A_{N,0}+t)^{-1}$ pointwise on test functions gives, for every real $f$ supported in $I$,
$$
Q_p^{N}(f)
 =\frac{2\sin(\pi p)}{\pi}\int_0^\infty k^{-2p}
   \left[\frac{A_f(k)^2}{\sinh k}-\frac{B_f^2}{k}\right]\,dk.
\tag{3.3}
$$
The integral converges at $k\to\infty$ because $f$ is compactly supported in $I$ (and $\cosh(kx)\le e^{kx}$ so $A_f(k)=O(e^{bk})$ for a support bound $b<\tfrac12$), and at $k\to0$ because
$$
\begin{aligned}
A_f(k)&=B_f+\frac{k^{2}}{2}\int_I x^{2}f(x)\,dx+O(k^{4}),\\
\frac{1}{\sinh k}&=\frac1k-\frac{k}{6}+O(k^{3}),
\end{aligned}
$$
so
$$
\frac{A_f(k)^2}{\sinh k}-\frac{B_f^2}{k}
 =k\left(B_f\int_I x^{2}f(x)\,dx-\frac{B_f^{2}}{6}\right)+O(k^{3}),
\tag{3.4}
$$
and $k^{-2p}\cdot k=k^{1-2p}$ is integrable near $0$ precisely for $p<1$.

Now suppose $f\ge0$ and $\operatorname{supp}f\subseteq[0,\tfrac14]$. Then $B_f>0$ (unless $f=0$) and
$0\le\cosh(kx)\le\cosh(k/4)$ for $0\le x\le\tfrac14$ and $k>0$. Hence
$$
0\le A_f(k)\le B_f\cosh(k/4).
\tag{3.5}
$$
We use the elementary inequality
$$
k\cosh^{2}(k/4)<\sinh k\qquad(k>0).
\tag{3.6}
$$
To prove (3.6), expand both sides in powers of $k$:
$$
k\cosh^{2}(k/4)
 =\frac{k}{2}\bigl(1+\cosh(k/2)\bigr)
 =k+\sum_{m=1}^{\infty}
   \frac{k^{2m+1}}{2^{2m+1}(2m)!},
\tag{3.7}
$$
whereas
$$
\sinh k
 =k+\sum_{m=1}^{\infty}\frac{k^{2m+1}}{(2m+1)!}
 =k+\sum_{m=1}^{\infty}\frac{k^{2m+1}}{(2m+1)(2m)!}.
\tag{3.8}
$$
For every $m\ge1$, $2^{2m+1}>2m+1$ (at $m=1$, $8>3$; multiplying by $4$ on the left and adding $2$ on the right preserves the strict inequality inductively). Therefore every coefficient of $k^{2m+1}$ ($m\ge1$) in (3.7) is strictly smaller than the corresponding coefficient in (3.8), while the coefficients of $k$ agree. This proves (3.6) for all $k>0$.

From (3.5)–(3.6),
$$
\frac{A_f(k)^2}{\sinh k}
 \le B_f^2\,\frac{\cosh^{2}(k/4)}{\sinh k}
 <\frac{B_f^2}{k}
\qquad(k>0).
\tag{3.9}
$$
Thus the bracket in (3.3) is strictly negative for every $k>0$. Since it is continuous and integrable against $k^{-2p}$, and since $\sin(\pi p)>0$ for $0<p<1$, we conclude
$$
Q_p^{N}(f)<0.
\tag{3.10}
$$
This proves part 2 of Theorem 1. Choosing any standard nonnegative bump $f\in C_c^\infty((0,\tfrac14))$ with $f\not\equiv0$ gives an explicit compactly supported negative direction; only its sign and support $\le\tfrac14$ matter.

---

## 4. Failure for $p>\tfrac12$ via the half-interval indicator

Let $f_0=\mathbf 1_I$ on $I=(0,\tfrac12)$. Its cosine moments are
$$
c_n(f_0)=\int_0^{1/2}\cos(n\pi x)\,dx
 =\frac{\sin(n\pi/2)}{n\pi}
 =\begin{cases}
 0,&n\ \text{even},\\[2mm]
 \dfrac{(-1)^{(n-1)/2}}{n\pi},&n\ \text{odd}.
 \end{cases}
\tag{4.1}
$$
For $p>\tfrac12$ the series (1.5) converges absolutely for $f_0$ because $c_n^2=O(n^{-2})$ and $2p+2>1$; it equals the double integral with the continuous kernel $K_p^{N}$ by uniform convergence of (1.1) on $\overline I^2$. Only odd $n$ survive, and for odd $n$ we have $(-1)^n=-1$ and $c_n^2=1/(n^2\pi^2)$. Therefore
$$
\begin{aligned}
Q_p^{N}(f_0)
 &=2\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}
     (-1)^n(n\pi)^{-2p}\frac{1}{n^{2}\pi^{2}}\\
 &=-2\pi^{-2p-2}\sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}n^{-(2p+2)}\\
 &=-2\pi^{-2p-2}\bigl(1-2^{-(2p+2)}\bigr)\zeta(2p+2)<0,
\end{aligned}
\tag{4.2}
$$
where we used
$\sum_{n\ \mathrm{odd}}n^{-s}=(1-2^{-s})\zeta(s)$ for $s=2p+2>1$. Every factor after the minus sign in (4.2) is strictly positive, proving (1.8).

For $p>\tfrac12$, $K_p^{N}$ is continuous on $\overline I^2$ since (1.1) converges uniformly absolutely by $\sum n^{-2p}<\infty$. Hence $Q_p^{N}$ is a bounded quadratic form on $L^2(I)$. Choose a sequence $\chi_\varepsilon\in C_c^\infty(I)$ with $\chi_\varepsilon\to f_0$ in $L^2(I)$ as $\varepsilon\downarrow0$ (for example, standard smooth cutoffs equal to $1$ away from the endpoints $0$ and $\tfrac12$). Then $Q_p^{N}(\chi_\varepsilon)\to Q_p^{N}(f_0)<0$, so $Q_p^{N}(\chi_\varepsilon)<0$ for sufficiently small $\varepsilon>0$. This proves part 3.

Part 2 already covers $0<p\le 1$, including $p=\tfrac12$; part 3 covers $p>\tfrac12$, including all $p\ge1$. Their union is all $p>0$, proving (1.9).

### Remark on $p=0$

For the projection kernel (1.2),
$$
C_0^{N}(x,1-y)=\delta(x-(1-y))-1=\delta(x+y-1)-1.
\tag{4.3}
$$
If $f$ is supported in $I$, then $x+y<1$ on the support of $f(x)f(y)$ (except a null set), so the delta term contributes zero and
$$
Q_0^{N}(f)=-\left(\int_I f\right)^2.
\tag{4.4}
$$
Thus $Q_0^{N}\le0$ and is strictly negative whenever $\int_I f\ne0$. On the space of test functions supported in $I$, the associated bilinear form is $-(f,g)\mapsto(\int f)(\int g)$, which has rank one and signature $(0,1)$; hence $n_-(Q_0^{N})=1$. This proves part 1.

---

## 5. Exact indices at $p=1$ and $p=2$

### 5.1 The order $p=1$

By (1.10),
$$
K_1^{N}(x,y)=\frac{x^{2}+y^{2}}{2}-\frac16.
\tag{5.1}
$$
For $f\in L^2(I)$, put
$$
I_0(f):=\int_I f(x)\,dx,\qquad
I_2(f):=\int_I x^{2}f(x)\,dx.
\tag{5.2}
$$
Then
$$
\begin{aligned}
Q_1^{N}(f)
 &=\int_I\int_I f(x)f(y)
   \left(\frac{x^{2}+y^{2}}{2}-\frac16\right)\,dx\,dy\\
 &=I_0(f)I_2(f)-\frac16 I_0(f)^2
 =\begin{pmatrix}I_0&I_2\end{pmatrix}
   A_1
   \begin{pmatrix}I_0\\ I_2\end{pmatrix},
\end{aligned}
\tag{5.3}
$$
with
$$
A_1=\begin{pmatrix}-\frac16&\frac12\\[1mm]\frac12&0\end{pmatrix}.
\tag{5.4}
$$
The linear map $f\mapsto(I_0(f),I_2(f))$ from $L^2(I)$ to $\mathbb R^2$ is surjective because $1$ and $x^2$ are linearly independent elements of $L^2(I)$. The leading principal minors of $A_1$ are
$$
\Delta_1=-\frac16<0,\qquad
\Delta_2=\det A_1=-\frac14<0.
\tag{5.5}
$$
Hence the LDL$^T$ pivots are $d_1=\Delta_1<0$ and $d_2=\Delta_2/\Delta_1>0$; by Sylvester's law of inertia, $A_1$ has inertia $(1,1)$. Pulling back by the surjective map $(I_0,I_2)$ shows that the form $Q_1^{N}$ has exactly one negative and one positive direction and an infinite-dimensional radical. Equivalently, the compact self-adjoint operator $K_1^{N}$ has rank $2$ (its range is $\operatorname{span}\{1,x^2\}$), exactly one negative eigenvalue, one positive eigenvalue, and infinite-dimensional kernel. This proves part 4. In particular,
$$
Q_1^{N}(\mathbf 1_I)=-\frac{1}{48},
\tag{5.6}
$$
in agreement with (4.2) at $p=1$.

### 5.2 The order $p=2$

Since $C_1^{N}$ is the kernel of $A_{N,0}^{-1}$ and has zero mean in each variable, the kernel of $A_{N,0}^{-2}$ is the convolution
$$
C_2^{N}(x,z)=\int_0^1C_1^{N}(x,w)\,C_1^{N}(w,z)\,dw.
\tag{5.7}
$$
Assume $0\le x\le z\le1$. Using (2.7),
$$
C_1^{N}(a,b)=\frac{a^{2}+b^{2}}{2}-\max(a,b)+\frac13,
$$
we split the integral in (5.7) at $w=x$ and $w=z$:
$$
C_2^{N}(x,z)
 =\int_0^x C_1^{N}(w,x)C_1^{N}(w,z)\,dw
 +\int_x^z C_1^{N}(x,w)C_1^{N}(w,z)\,dw
 +\int_z^1 C_1^{N}(x,w)C_1^{N}(z,w)\,dw.
\tag{5.8}
$$
The three integrands are polynomials in $w$. Carrying out the elementary integrations gives, for $0\le x\le z\le1$,
$$
C_2^{N}(x,z)
 =-\frac{15x^{4}+90x^{2}z^{2}-180x^{2}z+60x^{2}
              +15z^{4}-60z^{3}+60z^{2}-8}{360},
\tag{5.9}
$$
and $C_2^{N}(x,z)=C_2^{N}(z,x)$ for $x\ge z$. Formula (5.9) can be checked directly: for fixed $z$ it is continuous at $x=z$ with continuous first derivative, has $\partial_x$-values $0$ at $x=0,1$, has zero integral over $x\in[0,1]$, and satisfies $-\partial_x^{2}C_2^{N}(x,z)=C_1^{N}(x,z)$ away from the diagonal (and at the diagonal in the weak sense because $C_2^{N}\in C^1$). These conditions uniquely determine the kernel of $A_{N,0}^{-2}$.

Reflecting $z=1-y$ with $x,y\in I$ in (5.9) yields (1.13):
$$
K_2^{N}(x,y)
 =-\frac{x^{4}}{24}-\frac{y^{4}}{24}
  +\frac{x^{2}}{12}+\frac{y^{2}}{12}
  -\frac{x^{2}y^{2}}{4}-\frac{7}{360}.
\tag{5.10}
$$
Let
$$
J_0(f):=\int_I f,\qquad J_2(f):=\int_I x^{2}f,\qquad
J_4(f):=\int_I x^{4}f.
\tag{5.11}
$$
Then $Q_2^{N}(f)$ is the pullback by the surjective map
$f\mapsto(J_0(f),J_2(f),J_4(f))\in\mathbb R^3$ of the quadratic form with matrix
$$
A_2=
\begin{pmatrix}
-\frac{7}{360}&\frac{1}{12}&-\frac{1}{24}\\[2mm]
 \frac{1}{12}&-\frac14&0\\[2mm]
-\frac{1}{24}&0&0
\end{pmatrix}.
\tag{5.12}
$$
Indeed, the coefficients of $x^{2i}y^{2j}$ in (5.10) are the entries of $A_2$ for $2i,2j\in\{0,2,4\}$. The leading principal minors are
$$
\Delta_1=-\frac{7}{360}<0,\qquad
\Delta_2=-\frac{1}{480}<0,\qquad
\Delta_3=\det A_2=\frac{1}{2304}>0.
\tag{5.13}
$$
Let us verify (5.13) explicitly:
$$
\Delta_2
 =\left(-\frac{7}{360}\right)\left(-\frac14\right)-\left(\frac{1}{12}\right)^2
 =\frac{7}{1440}-\frac{1}{144}
 =-\frac{1}{480},
$$
and expanding along the first row directly:
$$
\det A_2
 =-\frac{7}{360}\cdot 0
  -\frac{1}{12}\left(\frac{1}{12}\cdot0-\left(-\frac1{24}\right)\cdot0\right)
  +\left(-\frac1{24}\right)
    \left(\frac1{12}\cdot0-\left(-\frac14\right)\left(-\frac1{24}\right)\right)
 =-\frac1{24}\left(-\frac{1}{4\cdot24}\right)
 =\frac{1}{2304}.
$$
Since $\Delta_1,\Delta_2,\Delta_3$ are all nonzero, the LDL$^T$ pivots are
$$
d_1=\Delta_1<0,\qquad
d_2=\frac{\Delta_2}{\Delta_1}>0,\qquad
d_3=\frac{\Delta_3}{\Delta_2}<0.
$$
Thus there are exactly two negative and one positive pivots. Therefore $A_2$ has inertia $(2,1)$. Since the moment map to $\mathbb R^3$ is surjective ($1,x^2,x^4$ are linearly independent in $L^2(I)$), $Q_2^{N}$ has exactly two negative and one positive direction and infinite-dimensional radical. Equivalently, $K_2^{N}$ has rank $3$, inertia $(2,1)$ and infinite-dimensional kernel. This proves part 5. As a consistency check,
$$
Q_2^{N}(\mathbf 1_I)=-\frac{1}{480},
\tag{5.14}
$$
in agreement with (4.2) at $p=2$.

---

## 6. Sharpness, relation to the archive, scope and limitations

1. **Sharpness.** The positivity set is empty: failure occurs for every $p>0$ (and at the limiting order $p=0$). There is no fractional order at which the pinned Neumann covariance is reflection positive. In contrast, the archived Dirichlet covariance is reflection positive precisely for $0<p\le1$ (Krein III `m3`), and the endpoint orders here have exact Pontryagin indices $n_-(K_1^N)=1$, $n_-(K_2^N)=2$, with $n_-(Q_0^N)=1$. The witnesses are explicit: $f_0=\mathbf 1_I$ for $p>\frac12$ with exact zeta value (4.2), and any nonzero nonnegative $f\in C_c^\infty((0,\frac14))$ for $0<p<1$ with sign certified by the pointwise inequality (3.6).

2. **What is archived and what is new.** The archived reports treat:
   - the Dirichlet spectral fractional Laplacian on $(0,1)$ and the threshold $0<p\le1$ (`results/fractional_krein_space_findings_iii/swarm_smy5elw3c_m3/report.md`);
   - the periodic Weyl covariance with zero mode set to zero and its exact obstruction for all $p>0$ (`results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m2/report.md`).

   The present report concerns a different operator and boundary condition: the spectral Neumann Laplacian on $(0,1)$ with its zero mode removed. It is not a re-proof of either archived statement. The new ingredients are: (i) the exact resolvent/zero-mode subtraction (2.2)–(2.6) and the integral representation (3.3) for the Neumann reflected form; (ii) the pointwise support inequality (3.6)–(3.9), which gives a compactly supported negative direction for the entire range $0<p<1$ without invoking a limiting indicator or a Fourier-series tail estimate; (iii) the exact half-interval zeta value (4.2) for the pinned Neumann cosine series and the continuity argument for $p>\frac12$; (iv) the exact polynomial kernels and Pontryagin inertias at $p=1$ and $p=2$. No archived theorem is used as a black box.

3. **Scope and what is not claimed.**
   - This is a one-dimensional, free, Euclidean-reflection-positivity statement for the spectral (functional-calculus) Neumann Laplacian with the zero mode pinned by orthogonal projection. It does not treat the restricted/regional fractional Laplacian with exterior data, nor nonlocal Neumann boundary operators, nor mixed Dirichlet–Neumann conditions, nor higher-dimensional domains.
   - We do not claim reflection positivity for any $p>0$; the theorem proves failure everywhere. We do not classify $p<0$.
   - We prove exact negative indices only at $p=0,1,2$. We do not decide the exact index $n_-(K_p^N)$ for $p\in(0,1)\cup(1,2)\cup(2,\infty)$ beyond $n_-(K_p^N)\ge1$ where the operator/form is defined.
   - No Osterwalder–Schrader reconstruction theorem, interacting field construction, Wightman field, or physical ghost interpretation is claimed.
   - No literature-priority claim is made; the classical tools used are listed in `sources.md`.

---

## 7. Deterministic verification

`verify.py` uses exact SymPy algebra and deterministic mpmath arithmetic (no random sampling) and checks:

1. the Neumann Green-kernel conditions for (2.1): boundary derivatives, continuity at $x=z$, derivative jump $-1$, and the reflected factorization (2.2);
2. the Stieltjes identity (3.1) numerically at several $(\lambda,p)$ and the operator-kernel algebra leading to (3.3);
3. the power-series coefficient inequality behind (3.6): $2^{2m+1}>2m+1$ for $m=1,\dots,20$, plus high-precision values of $\sinh k-k\cosh^2(k/4)$ on a deterministic grid of $k>0$;
4. the small-$k$ expansion (3.4) symbolically;
5. the cosine coefficients (4.1), the exact zeta expression (4.2) at sample $p$, and its specialization at $p=1,2$ ($-1/48$ and $-1/480$);
6. the polynomial kernels $K_1^N,K_2^N$, their boundary/mean/PDE identities, and the exact leading principal minors and inertia signs for $A_1,A_2$;
7. high-precision negative values of $Q_p^N$ from the integral formula (3.3) for a deterministic nonnegative polynomial test function supported in $[0,\frac14]$ at sample orders $p=\frac{1}{10},\frac14,\frac12,\frac34,\frac{9}{10}$.

The script exits only after printing `ALL CHECKS PASSED`.
