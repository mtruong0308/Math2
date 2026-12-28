# Two-sided Marchaud–Weyl fractional derivatives on the whole time line: exact adjointness, unitarity, contraction, and probability thresholds

**Member:** m1, swarm `smy54xc8w`  
**Direction:** d9 (QM2, two-sided Marchaud/Weyl time derivatives)

## Result

Let $0<\alpha\le 2$ and let $a,b\in\mathbb R$. On $L^2(\mathbb R)$ define the left and right whole-line Marchaud–Weyl fractional derivatives $D_+^\alpha,D_-^\alpha$ as the closed Fourier multipliers with principal symbols
$$
\widehat{D_+^\alpha f}(\xi)=(i\xi)^\alpha \widehat f(\xi),\qquad
\widehat{D_-^\alpha f}(\xi)=(-i\xi)^\alpha \widehat f(\xi),
\tag{0.1}
$$
and put
$$
L_{a,b}^{(\alpha)}:=aD_+^\alpha+bD_-^\alpha,\qquad \theta:=\frac{\pi\alpha}{2}.
\tag{0.2}
$$
The natural domain is $H^\alpha(\mathbb R)$ unless the symbol vanishes identically, in which case we take the zero operator on $L^2(\mathbb R)$.

> **Main theorem (sharp classification).**
>
> 1. **Adjointness and unitary groups.** For $0<\alpha\le2$:
>    $$
>    (L_{a,b}^{(\alpha)})^*=L_{b,a}^{(\alpha)}.
>    \tag{0.3}
>    $$
>    Hence $L_{a,b}^{(\alpha)}$ is self-adjoint if and only if
>    $$
>    (a-b)\sin\theta=0,
>    \tag{0.4}
>    $$
>    and is skew-adjoint if and only if
>    $$
>    (a+b)\cos\theta=0.
>    \tag{0.5}
>    $$
>    By Stone's theorem, $e^{-itL_{a,b}^{(\alpha)}}$ is a strongly continuous unitary group in $t\in\mathbb R$ if and only if (0.4) holds, while $e^{tL_{a,b}^{(\alpha)}}$ is a strongly continuous unitary group if and only if (0.5) holds. In particular:
>    - for $0<\alpha<2$, $\alpha\ne1$: $e^{-itL}$ is unitary exactly when $a=b$, and $e^{tL}$ is unitary exactly when $a=-b$;
>    - for $\alpha=1$: $L=(a-b)\partial_t$, so $e^{tL}$ is unitary for every $a,b$, while $e^{-itL}$ is unitary only when $a=b$;
>    - for $\alpha=2$: $L=-(a+b)\partial_t^2$, so $e^{-itL}$ is unitary for every $a,b$, while $e^{tL}$ is unitary only when $a+b=0$.
>
> 2. **Contraction semigroup and positive energy.** $e^{-tL_{a,b}^{(\alpha)}}$ is a contraction $C_0$-semigroup on $L^2(\mathbb R)$ exactly when
>    $$
>    (a+b)\cos\theta\ge0.
>    \tag{0.6}
>    $$
>    In the self-adjoint case (0.4), the multiplier of $L$ is $(a+b)\cos\theta\,|\xi|^\alpha$; consequently $L\ge0$ exactly when (0.6) holds (and $L=0$ is allowed). If (0.6) fails, the semigroup is not contractive and its multiplier grows exponentially at large $|\xi|$.
>
> 3. **Sharp probability/stable-law threshold.** Call $e^{-tL}$ a *convolution probability semigroup* if for every $t\ge0$ there is a Borel probability measure $\nu_t$ on $\mathbb R$ such that
>    $$
>    e^{-tL}f=\nu_t*f,\qquad
>    \widehat{\nu_t}(\xi)
>    =e^{-t| \xi|^\alpha[(a+b)\cos\theta+i(a-b)\operatorname{sgn}(\xi)\sin\theta]},
>    \tag{0.7}
>    $$
>    with $\nu_0=\delta_0$. For $0<\alpha<2$, $\alpha\ne1$, this happens if and only if either $a=b=0$, or
>    $$
>    (a+b)\cos\theta>0
>    \qquad\text{and}\qquad
>    ab\ge0.
>    \tag{0.8}
>    $$
>    In the nontrivial allowed case, put
>    $$
>    A:=(a+b)\cos\theta>0,\qquad
>    \beta:=-\frac{a-b}{a+b}\in[-1,1].
>    \tag{0.9}
>    $$
>    Then $\nu_t$ is the centered $\alpha$-stable probability law with scale $(tA)^{1/\alpha}$ and skewness $\beta$, namely
>    $$
>    \widehat{\nu_t}(\xi)
>    =\exp\!\Bigl\{-tA|\xi|^\alpha
>       \bigl(1-i\beta\,\operatorname{sgn}(\xi)\tan\theta\bigr)\Bigr\}.
>    \tag{0.10}
>    $$
>    If $(a+b)\cos\theta>0$ but $ab<0$, then $|\beta|>1$ and no probability measure exists. If $(a+b)\cos\theta<0$, then $|\widehat{\nu_t}(\xi)|>1$ for $\xi\ne0$, so no probability measure exists. If $(a+b)\cos\theta=0$ with $L\ne0$ and $\alpha\ne1$, the multiplier is unimodular but nonlinear in $\xi$, and again no probability measure exists.
>
>    At the two endpoints:
>    - for $\alpha=1$, every real pair $(a,b)$ gives the deterministic translation law $\nu_t=\delta_{t(a-b)}$;
>    - for $\alpha=2$, a convolution probability semigroup exists exactly when $a+b\le0$; if $a+b<0$, $\nu_t$ is the centered Gaussian with variance $-2t(a+b)$.
>
> 4. **Pseudo-unitary but not probabilistic.** For $0<\alpha<2$, $\alpha\ne1$, the antisymmetric operator
>    $$
>    A_\alpha:=D_+^\alpha-D_-^\alpha
>    \tag{0.11}
>    $$
>    is skew-adjoint and thus generates a genuine unitary group $e^{tA_\alpha}$ on $L^2(\mathbb R)$. Its Hamiltonian $H_\alpha:=-iA_\alpha$ (equivalently $iA_\alpha$) is self-adjoint with purely absolutely continuous spectrum $\mathbb R$ and symbol
>    $$
>    \pm 2\sin\theta\,\operatorname{sgn}(\xi)|\xi|^\alpha,
>    \tag{0.12}
>    $$
>    which is unbounded above and below. For the same operator, $e^{-tA_\alpha}$ is not a convolution probability semigroup. Thus this is a sharp pseudo-unitary realization, with no probabilistic time law and no positive-energy Hamiltonian, except at $\alpha=1$ where $A_1=2\partial_t$ yields ordinary deterministic translation.

All constants and thresholds are explicit. No claim of literature priority is made.

---

## 1. Whole-line Marchaud–Weyl operators and their Fourier symbols

Let
$$
\widehat f(\xi):=\int_{\mathbb R}e^{-it\xi}f(t)\,dt
$$
on the Schwartz class $\mathcal S(\mathbb R)$, with the standard Plancherel extension to $L^2(\mathbb R)$. For $0<\alpha<1$ and $f\in\mathcal S(\mathbb R)$, define
$$
D_+^\alpha f(t):=
\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty\frac{f(t)-f(t-s)}{s^{1+\alpha}}\,ds,
\tag{1.1}
$$
$$
D_-^\alpha f(t):=
\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty\frac{f(t)-f(t+s)}{s^{1+\alpha}}\,ds.
\tag{1.2}
$$
Both integrals converge absolutely for $f\in\mathcal S(\mathbb R)$ because $f(t)-f(t\mp s)=O(s)$ as $s\downarrow0$ and $\alpha<1$, while $s^{-1-\alpha}$ is integrable at infinity.

### Lemma 1.1 (Fourier multipliers)

For $0<\alpha<1$ and $f\in\mathcal S(\mathbb R)$,
$$
\widehat{D_+^\alpha f}(\xi)=(i\xi)^\alpha\widehat f(\xi),\qquad
\widehat{D_-^\alpha f}(\xi)=(-i\xi)^\alpha\widehat f(\xi),
\tag{1.3}
$$
where $z^\alpha$ is the principal power and, for real $\xi\ne0$,
$$
(i\xi)^\alpha
=|\xi|^\alpha e^{\,i\operatorname{sgn}(\xi)\pi\alpha/2},
\qquad
(-i\xi)^\alpha
=|\xi|^\alpha e^{-i\operatorname{sgn}(\xi)\pi\alpha/2}.
\tag{1.4}
$$

#### Proof

For the Fourier mode $f(t)=e^{it\xi}$ with $\xi>0$,
$$
D_+^\alpha e^{it\xi}
=e^{it\xi}\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-is\xi})s^{-1-\alpha}\,ds.
$$
Set $y=s\xi$ and
$$
I_\alpha:=\int_0^\infty(1-e^{-iy})y^{-1-\alpha}\,dy.
$$
Integrating by parts with $u=1-e^{-iy}$ and $dv=y^{-1-\alpha}dy$ gives
$$
I_\alpha=\frac{i}{\alpha}\int_0^\infty y^{-\alpha}e^{-iy}\,dy.
$$
Since $0<1-\alpha<1$, the standard Gamma integral yields
$$
\int_0^\infty y^{-\alpha}e^{-iy}\,dy
=\Gamma(1-\alpha)e^{-i\pi(1-\alpha)/2}.
$$
Therefore
$$
I_\alpha=\frac{\Gamma(1-\alpha)}{\alpha}e^{i\pi\alpha/2},
\qquad
\frac{\alpha}{\Gamma(1-\alpha)}I_\alpha=e^{i\pi\alpha/2}.
$$
Multiplying by $\xi^\alpha$ gives $(i\xi)^\alpha$ for $\xi>0$. For $\xi<0$, conjugating gives $|\xi|^\alpha e^{-i\pi\alpha/2}= (i\xi)^\alpha$. The right-handed integral is the reflection $t\mapsto -t$ and gives $(-i\xi)^\alpha$. By linearity and density this proves (1.3). $\square$

For $1\le\alpha\le2$ we define $D_\pm^\alpha$ as the closed operators in $L^2(\mathbb R)$ given by the same Fourier multipliers (1.4), with principal branch at $\xi\ne0$. Their common domain is
$$
\mathcal D_\alpha:=\left\{f\in L^2(\mathbb R):
\int_{\mathbb R}|\xi|^{2\alpha}|\widehat f(\xi)|^2\,d\xi<\infty\right\}
=H^\alpha(\mathbb R).
\tag{1.5}
$$
At $\alpha=1$, $(i\xi)^1=i\xi$ and $(-i\xi)^1=-i\xi$; hence
$$
D_+^1=\partial_t,\qquad D_-^1=-\partial_t.
\tag{1.6}
$$
At $\alpha=2$, both powers equal $-\xi^2$; hence
$$
D_+^2=D_-^2=-\partial_t^2.
\tag{1.7}
$$

For any $a,b\in\mathbb R$ and $0<\alpha\le2$, the operator
$$
L_{a,b}^{(\alpha)}=aD_+^\alpha+bD_-^\alpha
\tag{1.8}
$$
is the Fourier multiplier with symbol
$$
m_{a,b}^{(\alpha)}(\xi)
=a(i\xi)^\alpha+b(-i\xi)^\alpha.
\tag{1.9}
$$
For $\xi\ne0$, using (1.4) gives the central formula
$$
m_{a,b}^{(\alpha)}(\xi)
=|\xi|^\alpha\Bigl[(a+b)\cos\theta
+i\operatorname{sgn}(\xi)(a-b)\sin\theta\Bigr],
\qquad \theta=\frac{\pi\alpha}{2}.
\tag{1.10}
$$
If $m_{a,b}^{(\alpha)}\equiv0$, we take the zero operator; otherwise its domain is exactly $H^\alpha(\mathbb R)$, since $|m_{a,b}^{(\alpha)}(\xi)|=C|\xi|^\alpha$ on $\xi\ne0$ for a constant $C>0$.

---

## 2. Adjoints, self-adjointness, skew-adjointness, and unitarity

For a closed Fourier multiplier $M_m$ with domain $\{f:m\widehat f\in L^2\}$, its adjoint is the multiplier $M_{\overline m}$. Because $|m_{a,b}^{(\alpha)}|=|m_{b,a}^{(\alpha)}|$, the domains coincide and
$$
(L_{a,b}^{(\alpha)})^*=L_{b,a}^{(\alpha)}.
\tag{2.1}
$$
Thus $L_{a,b}^{(\alpha)}$ is self-adjoint precisely when $m_{a,b}^{(\alpha)}(\xi)\in\mathbb R$ for almost every $\xi$, i.e. by (1.10),
$$
(a-b)\sin\theta=0.
\tag{2.2}
$$
It is skew-adjoint precisely when $m_{a,b}^{(\alpha)}(\xi)\in i\mathbb R$ a.e., i.e.
$$
(a+b)\cos\theta=0.
\tag{2.3}
$$
The zero-symbol case satisfies both conditions trivially.

An explicit failure witness is immediate: choose a nonzero Schwartz function $f$ with $\operatorname{supp}\widehat f\subset(1,2)$. Plancherel gives
$$
\langle f,L_{a,b}^{(\alpha)}f\rangle
=\frac1{2\pi}\int_1^2m_{a,b}^{(\alpha)}(\xi)|\widehat f(\xi)|^2\,d\xi.
\tag{2.4}
$$
Hence if $(a-b)\sin\theta\ne0$, its imaginary part is nonzero, so $L$ is not self-adjoint; if $(a+b)\cos\theta\ne0$, its real part is nonzero, so $L$ is not skew-adjoint.

By Stone's theorem:
- $e^{-itL}$ is a strongly continuous one-parameter unitary group in $t\in\mathbb R$ if and only if $L$ is self-adjoint, i.e. (2.2) holds;
- $e^{tL}$ is a strongly continuous one-parameter unitary group if and only if $L$ is skew-adjoint, i.e. (2.3) holds.

The piecewise statements in the theorem follow by inserting $\alpha$:

- If $0<\alpha<2$ and $\alpha\ne1$, then $\sin\theta\ne0$ and $\cos\theta\ne0$. Thus $L$ is self-adjoint iff $a=b$, and skew-adjoint iff $a=-b$.
- If $\alpha=1$, then $\cos\theta=0$ and $\sin\theta=1$. Thus every $L=(a-b)\partial_t$ is skew-adjoint; it is self-adjoint only when $a=b$ (the zero operator).
- If $\alpha=2$, then $\sin\theta=0$ and $\cos\theta=-1$. Thus every $L=-(a+b)\partial_t^2$ is self-adjoint; it is skew-adjoint only when $a+b=0$ (zero).

When $L$ is self-adjoint, (1.10) shows its symbol is the real even function $(a+b)\cos\theta\,|\xi|^\alpha$. Therefore $L\ge0$ iff $(a+b)\cos\theta\ge0$. For $a=-b$ and generic $\alpha$, the symbol is pure imaginary and odd, so $L$ is skew-adjoint with spectrum $i\mathbb R$; the Hamiltonian $\pm iL$ has symbol proportional to $\pm\operatorname{sgn}(\xi)|\xi|^\alpha$, whose spectrum is all of $\mathbb R$ and is not bounded below.

---

## 3. Contraction semigroups

For $t>0$, the multiplier of $e^{-tL_{a,b}^{(\alpha)}}$ is $e^{-tm(\xi)}$, and Plancherel gives, for $f$ in the form domain,
$$
\|e^{-tL}f\|_2^2
=\frac1{2\pi}\int_{\mathbb R}
e^{-2t\operatorname{Re}m(\xi)}|\widehat f(\xi)|^2\,d\xi.
\tag{3.1}
$$
From (1.10),
$$
\operatorname{Re}m_{a,b}^{(\alpha)}(\xi)
=(a+b)\cos\theta\,|\xi|^\alpha.
\tag{3.2}
$$
If $(a+b)\cos\theta\ge0$, then (3.1) is at most $\|f\|_2^2$, so $e^{-tL}$ is a contraction semigroup (and $C_0$ by the Fourier multiplier semigroup; when the real part vanishes identically it is unitary). If $(a+b)\cos\theta<0$, then on frequencies $|\xi|\ge1$ the multiplier modulus grows like $e^{2t|(a+b)\cos\theta||\xi|^\alpha}$; choosing a nonzero $\widehat f$ supported in $\{1\le|\xi|\le2\}$ makes the norm in (3.1) grow exponentially in $t$, and at high frequencies the multiplier is unbounded. Thus the contraction threshold is exactly (0.6).

---

## 4. Probability interpretation and the stable-law cone

Let $0<\alpha<2$, $\alpha\ne1$. By (1.10), the desired characteristic function in (0.7) is
$$
\varphi_t(\xi)
:=\exp\!\Bigl\{-t|\xi|^\alpha
   \bigl(A+iB\operatorname{sgn}(\xi)\bigr)\Bigr\},
\tag{4.1}
$$
where
$$
A:=(a+b)\cos\theta,\qquad B:=(a-b)\sin\theta.
\tag{4.2}
$$
We use the standard classical characterization of one-dimensional strictly stable characteristic functions.

### Classical proposition (Lévy–Khintchine stable form)

Let $0<\alpha<2$, $\alpha\ne1$, $c\in\mathbb R$ and $\beta\in\mathbb R$. The function
$$
\Phi_{c,\beta}(\xi)
:=\exp\!\Bigl\{-c|\xi|^\alpha
   \bigl(1-i\beta\operatorname{sgn}(\xi)\tan\theta\bigr)\Bigr\}
\tag{4.3}
$$
is the characteristic function of a probability measure on $\mathbb R$ if and only if $c\ge0$ and, when $c>0$, $|\beta|\le1$. For $c>0$ and $|\beta|\le1$, it is the centered $\alpha$-stable law with scale $c^{1/\alpha}$ and skewness $\beta$. For $c=0$ it is the point mass at $0$.

This is the one-dimensional $\alpha\ne1$ parametrization from Lévy–Khintchine theory: integrability of the characteristic function follows from Lévy's continuity theorem; the Lévy measure of a homogeneous exponent of degree $\alpha$ has densities proportional to $x^{-1-\alpha}\mathbf 1_{x>0}$ and $|x|^{-1-\alpha}\mathbf 1_{x<0}$; nonnegativity of the two total tail coefficients is equivalent to $|\beta|\le1$. Conversely, every $\beta\in[-1,1]$ gives nonnegative tail coefficients and hence a probability law. (For $c<0$ the modulus exceeds $1$ at some $\xi$; for $|\beta|>1$ one Lévy tail coefficient is negative.)

### Proof of the probability threshold

We apply the proposition to (4.1).

**Case $A<0$.** Then for every $\xi\ne0$,
$$
|\varphi_t(\xi)|=e^{-tA|\xi|^\alpha}>1,
$$
so $\varphi_t$ cannot be a characteristic function.

**Case $A=0$ and $B\ne0$.** Then $|\varphi_t(\xi)|=1$ for all $\xi$. If a probability law has a unimodular characteristic function, it is a point mass; equivalently every continuous positive-definite function of modulus $1$ is a character $e^{i\gamma\xi}$. But here
$$
\varphi_t(1)=\exp(-itB),\qquad
\varphi_t(2)=\exp(-it\,2^\alpha B\operatorname{sgn}2)
=\exp(-it\,2^\alpha B),
$$
so the character identity $\varphi_t(2)=\varphi_t(1)^2=e^{-2itB}$ forces $(2^\alpha-2)B=0$, impossible for $\alpha\ne1$ and $B\ne0$.

**Case $A=0$ and $B=0$.** Since $\sin\theta\ne0$ and $\cos\theta\ne0$ in this range, $A=B=0$ implies $a=b=0$; then $\varphi_t\equiv1$ is $\delta_0$.

**Case $A>0$.** To match the stable parametrization (4.3), rewrite
$$
\varphi_t(\xi)
=\exp\!\left\{-tA|\xi|^\alpha
\left(1-\frac{iB}{A}\operatorname{sgn}(\xi)\right)\right\}.
\tag{4.4}
$$
Set $c=tA>0$. Comparing (4.4) with (4.3) gives
$$
\beta\tan\theta=-\frac{B}{A},
\qquad\text{so}\qquad
\beta=-\frac{B}{A\tan\theta}.
$$
Using $A=(a+b)\cos\theta$ and $B=(a-b)\sin\theta$, this becomes
$$
\beta=-\frac{a-b}{a+b},
\tag{4.5}
$$
which is exactly the skewness parameter in (0.9). Thus a probability measure exists exactly when $|\beta|\le1$, i.e. $|a-b|\le|a+b|$. Since $A>0$ implies $a+b\ne0$, squaring gives
$$
(a-b)^2\le(a+b)^2
\iff (a-b)^2-(a+b)^2=-4ab\le0
\iff ab\ge0.
\tag{4.6}
$$
Conversely, if $A>0$ and $ab\ge0$, then $|\beta|\le1$ and the classical proposition gives a probability measure $\nu_t$ with (0.7). Since $\varphi_{t_1}(\xi)\varphi_{t_2}(\xi)=\varphi_{t_1+t_2}(\xi)$, uniqueness of characteristic functions yields $\nu_{t_1}*\nu_{t_2}=\nu_{t_1+t_2}$. This proves the $0<\alpha<2$, $\alpha\ne1$ part.

### The endpoints

**$\alpha=1$.** Here $\theta=\pi/2$, $\cos\theta=0$, $\sin\theta=1$, so (1.10) gives
$$
m(\xi)=i(a-b)\xi.
$$
Thus
$$
\widehat{\nu_t}(\xi)=e^{-it(a-b)\xi}
=\int_{\mathbb R}e^{-ix\xi}\,d\delta_{t(a-b)}(x),
\tag{4.7}
$$
so $\nu_t=\delta_{t(a-b)}$ is a probability measure for every $a,b$.

**$\alpha=2$.** Here $\theta=\pi$, so $\cos\theta=-1$, $\sin\theta=0$, and
$$
m(\xi)=-(a+b)\xi^2,\qquad
\widehat{\nu_t}(\xi)=e^{t(a+b)\xi^2}.
\tag{4.8}
$$
If $a+b>0$, the modulus exceeds $1$ at every $\xi\ne0$. If $a+b=0$, the law is $\delta_0$. If $a+b<0$, then with $c:=-(a+b)>0$,
$$
\widehat{\nu_t}(\xi)=e^{-tc\xi^2}
=\int_{\mathbb R}e^{-ix\xi}
\frac{e^{-x^2/(4tc)}}{\sqrt{4\pi tc}}\,dx,
\tag{4.9}
$$
the characteristic function of $\mathcal N(0,2tc)=\mathcal N(0,-2t(a+b))$. This proves the endpoint statement.

An explicit failure of positive-definiteness when $A>0$ and $ab<0$ is also visible from (4.5): then $|B/A|>|\tan\theta|$, so one of the two Lévy tail coefficients is negative. In that case the Lévy–Khintchine representation cannot hold. This is not merely a failure of positivity of a density; the characteristic function itself is not positive definite.

---

## 5. Sharp consequences and the pseudo-unitary interpretation

1. **Symmetric combination.** For $0<\alpha<2$,
   $$
   D_+^\alpha+D_-^\alpha
   =2\cos\theta\,(-\partial_t^2)^{\alpha/2}
   =2\cos\theta\,|\partial_t|^\alpha
   \tag{5.1}
   $$
   on the Fourier side. It is self-adjoint. It is nonnegative for $0<\alpha<1$ (where $\cos\theta>0$) and nonpositive for $1<\alpha<2$ (where $\cos\theta<0$). The sign constant in (0.6) is therefore sharp, not removable.

2. **Antisymmetric combination and the pseudo-unitary group.** For $0<\alpha<2$, $\alpha\ne1$,
   $$
   D_+^\alpha-D_-^\alpha
   =2i\sin\theta\,\operatorname{sgn}(\xi)|\xi|^\alpha
   \tag{5.2}
   $$
   is skew-adjoint. Hence $U_\alpha(t):=e^{t(D_+^\alpha-D_-^\alpha)}$ is a strongly continuous unitary group on $L^2(\mathbb R)$. It is not a translation group for $\alpha\ne1$, and its Fourier multiplier $e^{2it\sin\theta\operatorname{sgn}(\xi)|\xi|^\alpha}$ is not the characteristic function of any probability measure (take $a=1,b=-1$; then $A=0$, $B=2\sin\theta\ne0$, and the argument of the preceding section applies). The associated self-adjoint Hamiltonian
   $$
   H_\alpha=-i(D_+^\alpha-D_-^\alpha)
   \tag{5.3}
   $$
   has symbol $2\sin\theta\operatorname{sgn}(\xi)|\xi|^\alpha$ (and $iA_\alpha$ has the opposite sign), whose spectrum is all of $\mathbb R$; it is not bounded below and has no ground state. Thus this is a genuine operator-level pseudo-unitary propagation, but it is neither a positive-energy quantum Hamiltonian nor a probabilistic time evolution. At $\alpha=1$ the operator is an ordinary transport generator, and $e^{-tL}$ becomes deterministic translation, exactly as the threshold predicts.

3. **What remains impossible.** For $0<\alpha<2$, $\alpha\ne1$, no nonzero real combination can simultaneously give:
   - a convolution probability semigroup for $e^{-tL}$ and
   - a skew-adjoint generator $L$ for $e^{tL}$.

   Indeed, skew-adjointness forces $a+b=0$, hence $A=0$; if $L\ne0$ then $B\ne0$, and the obstruction above rules out a probability law. This is the sharp no-go statement separating the probabilistic and pseudo-unitary interpretations in this class.

---

## 6. Scope and limitations

- The theorem treats constant-coefficient real linear combinations of the two whole-line Marchaud–Weyl derivatives $D_\pm^\alpha$ on $L^2(\mathbb R)$, with $0<\alpha\le2$. It does not treat variable coefficients, finite intervals, causal half-line initial data, or nonlinear equations.
- The probability statement is about translation-invariant convolution semigroups on the time variable, not a claim that the time variable of quantum mechanics should be given a probabilistic interpretation.
- For $0<\alpha<2$, the probability criterion is a genuine characteristic-function (positive-definiteness) criterion, not merely positivity of a formal kernel.
- Complex coefficients $a,b\in\mathbb C$ are not classified here; they include the real pairs used above by taking real and imaginary parts, but a full complex classification would require a separate careful statement about non-normal symbols.
- No physical replacement for standard quantum mechanics and no literature-priority claim are made.

---

## 7. Verification

The deterministic script `verify.py` in this directory was run and its full output saved in `verification_output.txt`. It checks:

1. the principal-branch identity
   $$
   a(i\xi)^\alpha+b(-i\xi)^\alpha
   =|\xi|^\alpha\bigl[(a+b)\cos\theta+i\operatorname{sgn}(\xi)(a-b)\sin\theta\bigr]
   $$
   over a grid of orders, coefficients, and frequencies;
2. the adjoint symmetry $\overline{(i\xi)^\alpha}=(-i\xi)^\alpha$;
3. for $0<\alpha<1$, the Marchaud integral identity
   $$
   \frac{\alpha}{\Gamma(1-\alpha)}
   \int_0^\infty(1-e^{-is})s^{-1-\alpha}\,ds=e^{i\pi\alpha/2}
   $$
   by deterministic quadrature;
4. the self-adjoint/skew-adjoint/contraction classification and the Stone unitarity criteria;
5. the symbolic and numerical equivalence $|a-b|\le|a+b|\iff ab\ge0$ and the stable toeplitz positivity cone $|\beta|\le1$ versus $|\beta|>1$;
6. the $\alpha=1$ drift and $\alpha=2$ Gaussian endpoints;
7. explicit obstructions for $A<0$, for $A=0$ with $B\ne0$, for $ab<0$, and for a generic combination that is neither self-adjoint nor skew-adjoint.

The output ends with `ALL CHECKS PASSED`.
