# Sharp modulational spectral threshold at $\alpha=1$ for plane waves of the defocusing space-fractional cubic Schrödinger equation

**Member / direction:** `m5`, swarm `smy3j7b6h`, direction `d8`.

**Status:** self-contained derivation and numerical verification of exact plane-wave and Bogoliubov formulas, the exponent threshold $\alpha=1$, exact amplitude thresholds on the torus, and explicit Jordan and exponentially growing counterexamples. The results here concern the **linearized (Bogoliubov) spectrum around exact plane waves**, not nonlinear orbital stability. No physical replacement and no literature priority is claimed. A related prior linear-stability result for the same equation is identified in `references.md`.

---

## 1. Scope, definitions, normalization, and function spaces

### 1.1 Fractional Laplacian and the equation

Let $\alpha>0$ (the standard fractional range is $0<\alpha\le 2$; the algebraic statements below also make sense for $\alpha>2$).

**Torus.** Let $\mathbb T_{2\pi}=\mathbb R/(2\pi\mathbb Z)$. For $u\in H^s(\mathbb T_{2\pi})$ with Fourier coefficients
$$
\widehat u_n=\frac{1}{2\pi}\int_0^{2\pi}u(x)e^{-inx}\,dx,\qquad
u(x)=\sum_{n\in\mathbb Z}\widehat u_n e^{inx},
$$
define the periodic fractional Laplacian $A_\alpha=(-\Delta)_{\mathbb T}^{\alpha/2}$ by the nonnegative Fourier multiplier
$$
\widehat{A_\alpha u}_n=|n|^\alpha\widehat u_n,\qquad n\in\mathbb Z.
$$
Thus $A_2=-\partial_x^2$ and $A_1$ is the periodic half-Laplacian. No additive constant or normalization factor is suppressed: the symbol is exactly $|n|^\alpha$.

We study the defocusing cubic space-fractional nonlinear Schrödinger equation on the torus,
\begin{equation}\label{eq:NLS}
i\,\partial_t u=A_\alpha u+|u|^2u,\qquad x\in\mathbb T_{2\pi},\quad t\in\mathbb R,
\end{equation}
with **periodic boundary conditions** $u(t,x+2\pi)=u(t,x)$. We work in the smooth class for plane waves and in $H^s(\mathbb T_{2\pi})$, $s\ge0$, for the linearized equation. Plane waves of \eqref{eq:NLS} are smooth; the Fourier-mode analysis is also valid in $H^s$ for every $s\in\mathbb R$.

**Euclidean space.** On $\mathbb R^d$, with
$$
\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,\qquad
f(x)=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot\xi}\widehat f(\xi)\,d\xi,
$$
define $A_\alpha=(-\Delta)^{\alpha/2}$ by $\widehat{A_\alpha f}(\xi)=|\xi|^\alpha\widehat f(\xi)$. This is the standard Riesz fractional Laplacian with symbol $|\xi|^\alpha$; again $A_2=-\Delta$. The equation is \eqref{eq:NLS} on $\mathbb R^d$ with no boundary condition, and the natural spaces are $H^s(\mathbb R^d)$; for wave-packet statements we use Schwartz-class data $f\in\mathcal S(\mathbb R^d)\subset L^2(\mathbb R^d)$.

The Fourier multiplier $|\xi|^\alpha=(\xi_1^2+\cdots+\xi_d^2)^{\alpha/2}$ is the nonnegative branch, so there is no ambiguity of sign or branch cut.

### 1.2 Dimensional consistency

In physical units write $i\hbar\partial_t\psi=D_\alpha(-\Delta)^{\alpha/2}\psi+g|\psi|^2\psi$ in $d$ space dimensions, where $|\psi|^2$ is a density so $[\psi]=L^{-d/2}$. Since $[(-\Delta)^{\alpha/2}]=L^{-\alpha}$, dimensional consistency gives $[D_\alpha]=E\,L^\alpha$ and $[g]=E\,L^d$. Setting $\hbar=1$ gives $[D_\alpha]=T^{-1}L^\alpha$ and $[g]=T^{-1}L^d$. Under $x=\ell X$, $t=\tau T$, $\psi=U v$ and dividing by $\hbar U/\tau$, the equation becomes
$$
i\partial_T v=\frac{D_\alpha\tau}{\hbar\,\ell^\alpha}(-\Delta_X)^{\alpha/2}v
+\frac{gU^2\tau}{\hbar}|v|^2v.
$$
With $\hbar=1$ the two dimensionless coefficients are $D_\alpha\tau/\ell^\alpha$ and $gU^2\tau$; choosing $\tau=\ell^\alpha/D_\alpha$ and $U=(g\tau)^{-1/2}$ sets both equal to $1$. Equation \eqref{eq:NLS} is this nondimensional normalization. Then the frequency $\omega$ in \eqref{eq:planewave}, $|k|^\alpha$, and $A^2$ all have dimension $T^{-1}$, while $k$ has dimension $L^{-1}$. In the torus setting the period chosen here is $2\pi$ (dimensionless), so $k\in\mathbb Z$; on a period-$L$ torus the momenta are $2\pi\mathbb Z/L$; the symbols $S,T$ and the squared-amplitude thresholds $A_c^2$ below then carry the factor $(2\pi/L)^\alpha$.

### 1.3 Exact plane waves and linearization

For $k\in\mathbb Z$ (torus) or $k\in\mathbb R^d$ (Euclidean) and real $A>0$, set
\begin{equation}\label{eq:planewave}
u_{k,A}(t,x)=A\,e^{i(k\cdot x-\omega t)},\qquad \omega=\omega(k,A)=|k|^\alpha+A^2.
\end{equation}
(In one dimension $k\cdot x=kx$; in the torus case $k\in\mathbb Z$.) We call $A$ the amplitude and $k$ the carrier momentum.

To linearize around \eqref{eq:planewave}, put
$$
u(t,x)=e^{i(k\cdot x-\omega t)}\bigl(A+w(t,x)\bigr)
$$
and retain terms up to first order in $w$. On the torus write
$$
w(t,x)=\sum_{m\in\mathbb Z}a_m(t)e^{imx}.
$$
Then for every $m\in\mathbb Z$,
\begin{equation}\label{eq:linear Fourier}
i\dot a_m=\bigl(|k+m|^\alpha-|k|^\alpha+A^2\bigr)a_m+A^2\,\overline{a_{-m}}+\text{(terms quadratic and higher in }a\text{)}.
\end{equation}
The linearized equation is obtained by deleting the nonlinear terms. The mode $m=0$ is special (it is real-coupled to itself); the nonconstant modes $m\neq0$ come in conjugate pairs $\{m,-m\}$.

For $m\neq0$ define
\begin{equation}\label{eq:aST}
a_m^{(k)}:=|k+m|^\alpha-|k|^\alpha,\qquad
a_{-m}^{(k)}:=|k-m|^\alpha-|k|^\alpha,
\end{equation}
and, with a slight abuse of notation in one dimension,
\begin{equation}\label{eq:S}
S_{k,\alpha}(m):=a_m^{(k)}+a_{-m}^{(k)}
=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha,
\end{equation}
\begin{equation}\label{eq:T}
T_{k,\alpha}(m):=a_m^{(k)}-a_{-m}^{(k)}
=|k+m|^\alpha-|k-m|^\alpha.
\end{equation}
(On $\mathbb R^d$, replace $m$ by $\ell\in\mathbb R^d\setminus\{0\}$; $S_{k,\alpha}(\ell)$ and $T_{k,\alpha}(\ell)$ are defined by the same formulas with $|k\pm\ell|$.)

Set $b_m:=a_m$ and $c_m:=\overline{a_{-m}}$. The linearized pair satisfies
\begin{equation}\label{eq:matrix}
i\frac{d}{dt}\binom{b_m}{c_m}
=M_m\binom{b_m}{c_m},\qquad
M_m=
\begin{pmatrix}
a_m^{(k)}+A^2 & A^2\\[2mm]
-A^2 & -a_{-m}^{(k)}-A^2
\end{pmatrix}.
\end{equation}
Indeed, the equation for $a_{-m}$ together with \eqref{eq:linear Fourier} gives
$i\dot c_m=-A^2b_m-(a_{-m}^{(k)}+A^2)c_m$. Note that choosing every $m\neq0$ double-counts the unordered pair $\{m,-m\}$; one may equivalently choose one representative of each pair. All statements below are invariant under $m\mapsto-m$.

**Stability terminology (linear spectral).** We say the plane wave \eqref{eq:planewave} is linearly spectrally stable if every Fourier pair $\{m,-m\}$ has bounded evolution $t\mapsto(b_m(t),c_m(t))$; it is exponentially unstable if some pair has a time eigenvalue of $-iM_m$ with strictly positive real part; it is neutrally degenerate (Jordan) if all time eigenvalues are purely imaginary but some mode has unbounded, polynomially growing, evolution. These are statements about the linearized equation, not about nonlinear stability.

---

## 2. Main results

### Theorem 2.1 (Exact plane waves and conserved quantities)

For every $\alpha>0$, $k\in\mathbb Z$ (or $k\in\mathbb R^d$), and $A>0$, the function $u_{k,A}$ in \eqref{eq:planewave} with $\omega=|k|^\alpha+A^2$ is a smooth exact solution of \eqref{eq:NLS}. Its mass and Hamiltonian
$$
\mathcal M(u):=\int |u|^2\,dx,\qquad
\mathcal H(u):=\int \overline u\,A_\alpha u\,dx+\frac12\int |u|^4\,dx
$$
(called $\int_{\mathbb R^d}$ in the Euclidean case and $\int_{\mathbb T_{2\pi}}$ in the torus case) take the values
$$
\mathcal M(u_{k,A})=2\pi A^2,\qquad
\mathcal H(u_{k,A})=2\pi\left(|k|^\alpha A^2+\frac12 A^4\right)
\quad\text{(torus)},
$$
and the corresponding densities per unit volume in $\mathbb R^d$. For smooth decaying or periodic solutions, $\mathcal M$ and $\mathcal H$ are conserved.

#### Proof

Substitution gives $i\partial_t u_{k,A}=\omega u_{k,A}$ and
$A_\alpha u_{k,A}+|u_{k,A}|^2u_{k,A}=(|k|^\alpha+A^2)u_{k,A}=\omega u_{k,A}$.
Periodicity is immediate when $k\in\mathbb Z$; smoothness is clear.

Differentiating the mass,
$$
\frac{d}{dt}\mathcal M(u)
=2\operatorname{Re}\int \overline u\,\partial_t u\,dx
=2\operatorname{Re}\int \overline u\bigl(-iA_\alpha u-i|u|^2u\bigr)\,dx=0,
$$
because $\int\overline u A_\alpha u=\sum |n|^\alpha|\widehat u_n|^2$ (or $\int|\xi|^\alpha|\widehat u(\xi)|^2\,d\xi/(2\pi)^d$) is real and $\int|u|^4$ is real. Similarly,
$$
\frac{d}{dt}\mathcal H(u)
=2\operatorname{Re}\int\overline{\partial_t u}\,A_\alpha u\,dx
+2\operatorname{Re}\int |u|^2\overline u\,\partial_t u\,dx
=2\operatorname{Re}\int\overline{\partial_t u}\bigl(A_\alpha u+|u|^2u\bigr)\,dx
$$
$$
=2\operatorname{Re}\int\overline{\partial_t u}\,(i\partial_t u)\,dx=-2\operatorname{Re}\int i|\partial_t u|^2\,dx=0.
$$
Evaluating $\mathcal M$ and $\mathcal H$ on \eqref{eq:planewave} gives the displayed values. $\square$

---

### Proposition 2.2 (Closed-form Bogoliubov matrix, discriminant, and mode classification)

Fix $k,A>0$, $\alpha>0$, and $m\neq0$. Define $a_m^{(k)},a_{-m}^{(k)},S=S_{k,\alpha}(m),T=T_{k,\alpha}(m)$ by \eqref{eq:aST}--\eqref{eq:T}. Then the linearized pair system is \eqref{eq:matrix}; the eigenvalues of $M_m$ are
\begin{equation}\label{eq:eigen}
\mu_\pm=\frac{T\pm\sqrt{\Delta}}{2},\qquad
\Delta=S\bigl(S+4A^2\bigr),
\end{equation}
and the time dependence of the pair is a linear combination of $e^{-i\mu_\pm t}$. More precisely:

1. If $\Delta>0$, then $\mu_+,\mu_-$ are distinct real numbers, $M_m$ is diagonalizable, and the mode is a bounded oscillatory mode.
2. If $\Delta<0$, then necessarily $-4A^2<S<0$, and
   $$
   \mu_\pm=\frac T2\pm\frac{i}{2}\sqrt{(-S)(S+4A^2)}.
   $$
   The time eigenvalues $-i\mu_\pm$ have real parts $\pm\gamma_m$ with
   \begin{equation}\label{eq:gamma}
   \gamma_m=\frac12\sqrt{(-S)(S+4A^2)}>0,
   \end{equation}
   so the mode grows exponentially at rate $\gamma_m$ in one eigendirection and decays at rate $\gamma_m$ in the other.
3. If $\Delta=0$ and $A>0$, then $M_m$ has the repeated eigenvalue $\mu=T/2$, is not scalar, and $N_m:=M_m-\mu I$ satisfies $N_m^2=0$, $N_m\neq0$. Every solution of the pair system has the form
   \begin{equation}\label{eq:Jordan}
   \binom{b_m(t)}{c_m(t)}=e^{-i\mu t}\bigl(I-iN_m t\bigr)\binom{b_m(0)}{c_m(0)}.
   \end{equation}
   Thus the mode has zero exponential growth rate but grows linearly in $t$ unless its initial vector lies in the kernel of $N_m$.

#### Proof

The matrix in \eqref{eq:matrix} has trace
$$
T=(a_m^{(k)}+A^2)+(-a_{-m}^{(k)}-A^2)=a_m^{(k)}-a_{-m}^{(k)}
$$
and determinant
$$
\det M_m=-(a_m^{(k)}+A^2)(a_{-m}^{(k)}+A^2)+A^4
=-a_m^{(k)}a_{-m}^{(k)}-A^2\bigl(a_m^{(k)}+a_{-m}^{(k)}\bigr).
$$
Its characteristic polynomial is $\mu^2-T\mu+\det M_m$. Its discriminant is
$$
T^2-4\det M_m
=(a_m^{(k)}-a_{-m}^{(k)})^2+4a_m^{(k)}a_{-m}^{(k)}+4A^2(a_m^{(k)}+a_{-m}^{(k)})
$$
$$
=(a_m^{(k)}+a_{-m}^{(k)})^2+4A^2(a_m^{(k)}+a_{-m}^{(k)})
=S(S+4A^2)=\Delta.
$$
This gives \eqref{eq:eigen}. The pair system is $i\dot v=M_m v$, i.e. $\dot v=-iM_m v$; hence its time eigenvalues are $-i\mu_\pm$.

If $\Delta>0$, $\mu_\pm$ are real and distinct, so $M_m$ is diagonalizable and every component is a sum of two terms of modulus one.

If $\Delta<0$, since $A>0$ we have $S(S+4A^2)<0$; the two factors cannot satisfy $S>0>S+4A^2$, so $-4A^2<S<0$. Formula \eqref{eq:gamma} follows from the quadratic formula and the fact that $\operatorname{Re}(-i\mu_\pm)=\pm\frac12\sqrt{-\Delta}$. (The sign is immaterial: one of the two real parts is $+\gamma_m$.)

If $\Delta=0$, the characteristic polynomial has the double root $\mu=T/2$; hence $N_m:=M_m-\mu I$ satisfies $N_m^2=0$ by Cayley--Hamilton. Since $A>0$, the $(1,2)$-entry of $N_m$ is $A^2\neq0$, so $N_m\neq0$. Solving $i\dot v=(\mu I+N_m)v$ gives $v(t)=e^{-i\mu t}e^{-iN_m t}v(0)=e^{-i\mu t}(I-iN_m t)v(0)$ because $N_m^2=0$. $\square$

---

### Lemma 2.3 (Sign of the dispersion curvature $S$)

Let $k\in\mathbb Z$ (or $k\in\mathbb R^d$) and $m\neq0$ (or $\ell\neq0$).

1. **Convex regime $\alpha>1$:** $S_{k,\alpha}(m)>0$ for all $m\neq0$ (and all $k$, including $k=0$).
2. **Linear regime $\alpha=1$:** in one dimension, with $k\neq0$,
   $$
   S_{k,1}(m)=2\Bigl(\max(|k|,|m|)-|k|\Bigr).
   $$
   Hence $S_{k,1}(m)=0$ for $0<|m|\le |k|$, and $S_{k,1}(m)=2(|m|-|k|)>0$ for $|m|>|k|$.
3. **Concave regime $0<\alpha<1$:** for $k\neq0$ and $m$ with $k\pm m$ nonzero and on the same side of $0$ (in particular for $m=1$ when $|k|\ge2$; and for $m=k$ for every integer $k\ge1$, using $0^\alpha=0$), one has $S_{k,\alpha}(m)<0$. In particular, for every integer $k\neq0$ the negative set
   $$
   \mathcal N(k,\alpha):=\{m\in\mathbb Z\setminus\{0\}:S_{k,\alpha}(m)<0\}
   $$
   is nonempty and finite, and
   $$
   S_*(k,\alpha):=\max_{m\in\mathcal N(k,\alpha)}S_{k,\alpha}(m)<0
   $$
   is well defined.
4. **Case $|k|=1$:** $\mathcal N(1,\alpha)=\{\pm1\}$ and
   \begin{equation}\label{eq:Sstar1}
   S_*(1,\alpha)=2^\alpha-2.
   \end{equation}

#### Proof

The function $f(t)=|t|^\alpha$ is strictly convex on $\mathbb R$ for $\alpha>1$, strictly concave on $[0,\infty)$ for $0<\alpha<1$, and affine on each half-line for $\alpha=1$.

For $\alpha>1$, $f$ is strictly convex and $k$ is the midpoint of $k+m$ and $k-m$ (vectors in $\mathbb R^d$), so
$$
|k+m|^\alpha+|k-m|^\alpha\ge 2|k|^\alpha
$$
with strict inequality because $m\neq0$ (the two points $k+m$ and $k-m$ are distinct; if $k=0$ the inequality is $2|m|^\alpha>0$). This proves 1.

For $\alpha=1$ in one dimension, $|k+m|+|k-m|=2\max(|k|,|m|)$ for any real $k,m$; subtracting $2|k|$ gives the formula in 2 and the stated cases.

For $0<\alpha<1$, $t\mapsto t^\alpha$ is strictly concave on $[0,\infty)$. If $k+m$ and $k-m$ are both positive, then
$$
\frac{(k+m)^\alpha+(k-m)^\alpha}{2}<k^\alpha,
$$
so $S_{k,\alpha}(m)<0$. If $m=k>0$, the two endpoints are $2k$ and $0$, and strict concavity of $t^\alpha$ on $[0,\infty)$ gives
$(2k)^\alpha+0^\alpha<2k^\alpha$ (for $k>0$); this is $S<0$. The cases with negative $k$ follow by symmetry $k\mapsto-k$ and $m\mapsto-m$. As $|m|\to\infty$,
\[
S_{k,\alpha}(m)=|m|^\alpha\bigl(|1+k/m|^\alpha+|1-k/m|^\alpha\bigr)-2|k|^\alpha\longrightarrow+\infty,
\]
so the negative set is finite. This proves 3.

For $|k|=1$ and $|m|\ge2$, we have $|1+m|=m+1\ge3$, $|1-m|=m-1\ge1$, so
\[
S_{1,\alpha}(m)=(1+m)^\alpha+(m-1)^\alpha-2>1+1-2=0
\]
(with strictness because $(m+1)^\alpha>1$ for $\alpha>0$; for $m=2$, $(m-1)^\alpha=1$ and $(m+1)^\alpha=3^\alpha>1$). For $m=1$,
$S_{1,\alpha}(1)=2^\alpha+0^\alpha-2=2^\alpha-2<0$ because $0<\alpha<1$. By symmetry $m=-1$ is the only other negative value, and \eqref{eq:Sstar1} follows. $\square$

---

### Theorem 2.4 (Sharp $\alpha=1$ dichotomy on the torus $\mathbb T_{2\pi}$)

Let $k\in\mathbb Z\setminus\{0\}$ and $A>0$.

**(i) Convex regime $1<\alpha\le2$ (indeed any $\alpha>1$).** For every $m\neq0$,
$S_{k,\alpha}(m)>0$, so $\Delta>0$, $M_m$ is diagonalizable, and every Fourier mode is a bounded oscillation. The plane wave is linearly spectrally stable.

**(ii) Threshold regime $\alpha=1$.** For $0<|m|\le|k|$ one has $S_{k,1}(m)=0$ and $\Delta=0$. Since $A>0$, every such mode is a non-diagonalizable Jordan block, and its linearized amplitude grows linearly in $t$ for generic initial data. For $|m|>|k|$, $S_{k,1}(m)>0$ and the mode is bounded. There is no exponential growth at $\alpha=1$.

**(iii) Concave regime $0<\alpha<1$.** Let $S_*(k,\alpha)<0$ be as in Lemma 2.3 and let
$$
\mathcal Z(k,\alpha):=\{m\in\mathbb Z\setminus\{0\}:S_{k,\alpha}(m)=0\}.
$$
Then:

- if $4A^2<-S_*(k,\alpha)$, there is no exponential growth. Modes with $S\neq0$ have $\Delta>0$ and are bounded; every mode in $\mathcal Z(k,\alpha)$ (if any) has $\Delta=0$ and is a non-diagonalizable Jordan block with linear growth. Thus the plane wave is linearly spectrally stable (all modes bounded) if and only if $\mathcal Z(k,\alpha)=\varnothing$, and otherwise has neutral zero-exponential-rate Jordan modes;
- if $4A^2=-S_*(k,\alpha)$, the maximizing mode attains $S=S_*(k,\alpha)=-4A^2$, hence $\Delta=0$ and a non-diagonalizable Jordan block; its amplitude grows linearly, with zero exponential rate;
- if $4A^2>-S_*(k,\alpha)$, the maximizing mode has $-4A^2<S_*(k,\alpha)<0$, hence $\Delta<0$ and exponential growth at rate
  $$
  \gamma_{m_*}=\frac12\sqrt{(-S_*(k,\alpha))\bigl(S_*(k,\alpha)+4A^2\bigr)}>0.
  $$

Consequently, the exact amplitude threshold for **exponential** instability is
\[
A_c(k,\alpha):=\frac12\sqrt{-S_*(k,\alpha)}.
\]
There is no exponential instability for $0<A<A_c(k,\alpha)$ (but neutral Jordan modes may still exist when $\mathcal Z(k,\alpha)\neq\varnothing$); at $A=A_c(k,\alpha)$ the threshold mode is a Jordan block with linear growth; and for $A>A_c(k,\alpha)$ the plane wave is exponentially unstable.

#### Proof

All mode conclusions follow directly from Proposition 2.2 combined with Lemma 2.3. For $\alpha>1$ we have $S>0$ for every $m\neq0$, so $\Delta=S(S+4A^2)>0$ (as $A>0$ and $S>0$). For $\alpha=1$, Lemma 2.3 gives $S=0$ for $0<|m|\le|k|$ and $S>0$ for $|m|>|k|$; Proposition 2.2(3) gives the Jordan formula for the former. For $0<\alpha<1$, if $4A^2<-S_*$, then for every negative $S\in\{S_{k,\alpha}(m)\}$ one has $S\le S_*<0$, hence $-S\ge -S_*$ and
$$
S+4A^2\le S_*+4A^2<0.
$$
Therefore $S(S+4A^2)>0$ for all negative $S$; for positive $S$ the product is also positive, and for $S=0$ the matrix is the Jordan case of Proposition 2.2(3). Hence all modes with $S\neq0$ have $\Delta>0$ and are bounded, while modes in $\mathcal Z(k,\alpha)$ have linear growth and zero exponential rate. If $4A^2>-S_*$, then at the mode attaining $S_*$ we have $S_*<0$ and $S_*+4A^2>0$, so $\Delta<0$ and \eqref{eq:gamma} gives exponential growth. If equality holds, $\Delta=0$ at that mode and Proposition 2.2(3) applies. $\square$

---

### Corollary 2.5 (Exact amplitude and exponent thresholds for carrier $|k|=1$)

Let $k=\pm1$, $0<\alpha<1$, and $A>0$. Then the negative set is $\mathcal N(1,\alpha)=\{\pm1\}$ and the zero set is $\mathcal Z(1,\alpha)=\varnothing$ (Lemma 2.3), and
\begin{equation}\label{eq:Ac1}
A_c(1,\alpha)=\frac12\sqrt{2-2^\alpha}.
\end{equation}
More explicitly:

- for $0<A<A_c(1,\alpha)$ all modes are bounded;
- for $A=A_c(1,\alpha)$ the mode $m=\pm1$ has $S=-4A^2$ and is a Jordan block (linear growth);
- for $A>A_c(1,\alpha)$ the mode $m=\pm1$ grows exponentially with exact rate
  \begin{equation}\label{eq:gamma1}
  \gamma(A,\alpha)=\frac12\sqrt{\bigl(2-2^\alpha\bigr)\bigl(4A^2-(2-2^\alpha)\bigr)}.
  \end{equation}

Equivalently, for fixed amplitude $A$:

- if $0<A<1/2$, put
  $$
  \alpha_c(A):=\log_2\bigl(2-4A^2\bigr)\in(0,1).
  $$
  Then the plane wave is spectrally stable for $0<\alpha<\alpha_c(A)$, critical (Jordan, linear growth) at $\alpha=\alpha_c(A)$, exponentially unstable for $\alpha_c(A)<\alpha<1$, neutrally degenerate at $\alpha=1$, and spectrally stable for $\alpha>1$;
- if $A\ge1/2$, then the plane wave is exponentially unstable for every $0<\alpha<1$, neutrally degenerate at $\alpha=1$, and spectrally stable for $\alpha>1$.

#### Proof

The formula $S_*(1,\alpha)=2^\alpha-2$ is \eqref{eq:Sstar1} of Lemma 2.3. Substituting into Theorem 2.4 gives \eqref{eq:Ac1} and \eqref{eq:gamma1}. The statements in terms of $\alpha$ follow from
$$
4A^2>2-2^\alpha \iff 2^\alpha>2-4A^2 \iff \alpha>\log_2(2-4A^2)
$$
when $0<A<1/2$ (so $1<2-4A^2<2$). If $A\ge1/2$, then $4A^2\ge1>2-2^\alpha$ for every $\alpha>0$, because $2^\alpha>1$ for $\alpha>0$. The case $\alpha=1$ was treated in Theorem 2.4. $\square$

---

### Theorem 2.6 (Sharp dichotomy on Euclidean space $\mathbb R^d$: no positive amplitude threshold in the concave regime)

Let $k\in\mathbb R^d$, $A>0$, and $0<\alpha\le2$. Consider the linearized Fourier symbols $M_\ell$ with $S_{k,\alpha}(\ell)=|k+\ell|^\alpha+|k-\ell|^\alpha-2|k|^\alpha$, $\ell\in\mathbb R^d\setminus\{0\}$.

1. If $k=0$, then $S_{0,\alpha}(\ell)=2|\ell|^\alpha>0$ for every $\ell\neq0$, and all modes are bounded for every $\alpha>0$.
2. If $k\neq0$ and $\alpha>1$, then $S_{k,\alpha}(\ell)>0$ for every $\ell\neq0$; the plane wave is linearly spectrally stable.
3. If $k\neq0$ and $\alpha=1$, then $S_{k,1}(\ell)\ge0$, with equality precisely on the radial segment
   $$
   \{\ell=t k:\ -1\le t\le1\}.
   $$
   On this segment (apart from $\ell=0$) the symbol has a Jordan block when $A>0$; on its complement the symbol is diagonalizable with purely imaginary time eigenvalues. In $d=1$ the segment has positive measure (an interval), so wave packets with Fourier support in it exhibit linear-in-$t$ growth; in $d\ge2$ the segment has measure zero.
4. If $k\neq0$ and $0<\alpha<1$, then for every (arbitrarily small) $A>0$ there exists an open set of frequencies $\ell$ on which $-4A^2<S_{k,\alpha}(\ell)<0$, hence $\gamma(\ell)>0$ and the linearized evolution has exponentially growing wave packets. Thus there is no positive amplitude threshold on $\mathbb R^d$. (There is also a sphere of zero-curvature frequencies with $S_{k,\alpha}(\ell)=0$ where the symbol is a Jordan block; these do not remove the open unstable set.)

Formally, in the unstable range the growth rate of a mode $\ell$ is
\begin{equation}\label{eq:gammaR}
\gamma_{k,\alpha,A}(\ell)=\frac12\sqrt{(-S_{k,\alpha}(\ell))\bigl(S_{k,\alpha}(\ell)+4A^2\bigr)}.
\end{equation}

#### Proof

Part 1 is immediate. Part 2 follows from strict convexity exactly as in Lemma 2.3.

For part 3, since $(k+\ell)+(k-\ell)=2k$, the triangle inequality gives
$$
2|k|=|(k+\ell)+(k-\ell)|\le |k+\ell|+|k-\ell|,
$$
hence $S\ge0$. Equality in the triangle inequality holds iff $k+\ell$ and $k-\ell$ are nonnegative multiples of the same vector; since their sum is $2k$, this means $k\pm\ell=(1\pm t)k$ for some $t\in[-1,1]$, i.e. $\ell=t k$ and $|t|\le1$ (including signs of $k$; this formula is valid for any nonzero $k$). At $t=\pm1$ one of $k\pm\ell$ is zero and the same formula holds. On this set $S=0$ and Proposition 2.2(3) applies; off it $S>0$ and Proposition 2.2(1) applies. The measure statements are immediate.

For part 4, write $e=k/|k|\in S^{d-1}$ and take $\ell=r e$ with $0<r<|k|$. Then $k\pm\ell=(|k|\pm r)e$ with positive coefficients, and strict concavity of $t^\alpha$ on $[0,\infty)$ gives
$$
S_{k,\alpha}(r e)=(|k|+r)^\alpha+(|k|-r)^\alpha-2|k|^\alpha<0.
$$
Moreover $S_{k,\alpha}(r e)\to0$ as $r\to0^+$. For any $A>0$ choose $r>0$ small so that $-S_{k,\alpha}(r e)<4A^2$; then $-4A^2<S<0$. By continuity in $\ell$, the strict inequalities persist in an open neighborhood of $r e$ in $\mathbb R^d$. On that neighborhood, Proposition 2.2(2) gives the positive real part $\gamma>0$ for the time eigenvalues. Taking a nonzero smooth wave packet whose Fourier transform is supported in that neighborhood gives exponential growth of its $L^2$ norm on any finite time interval (the linearized system preserves Fourier support because its coefficients in the factored frame are translation-invariant). $\square$

---

### Proposition 2.7 (Explicit Jordan and exponential solutions; counterexamples)

These explicit linearized solutions show that all the borderline cases and growth rates above are sharp.

**(a) Exact linear growth at $\alpha=1$ (counterexample to boundedness despite $S\ge0$).**
Take $k=m=1$, $\alpha=1$, $A>0$. Then
$$
a_1^{(1)}=1,\qquad a_{-1}^{(1)}=-1,\qquad S=0,\qquad T=2,
$$
and
$$
M_1=\begin{pmatrix}1+A^2&A^2\\-A^2&1-A^2\end{pmatrix},\qquad
M_1-I=A^2\begin{pmatrix}1&1\\-1&-1\end{pmatrix}=:N,\quad N^2=0.
$$
For the initial vector $(b_1(0),c_1(0))=(1,0)$, formula \eqref{eq:Jordan} gives the exact solution
\begin{equation}\label{eq:Jordansol}
b_1(t)=e^{-it}(1-iA^2t),\qquad c_1(t)=e^{-it}iA^2t.
\end{equation}
Since $a_{-1}=\overline{c_1}$, the corresponding perturbation in the factored frame is
$$
w(t,x)=e^{-it}(1-iA^2t)e^{ix}-iA^2t\,e^{it}e^{-ix},
$$
and its squared $L^2$ norm is exactly
\[
\|w(t)\|_{L^2(\mathbb T_{2\pi})}^2
=2\pi\bigl(|b_1(t)|^2+|a_{-1}(t)|^2\bigr)
=2\pi\bigl(1+2A^4t^2\bigr).
\]
Thus the linearized amplitude grows linearly in $t$, with zero exponential rate. This is an exact counterexample to the implication "$S\ge0$ $\Rightarrow$ uniform boundedness of linearized solutions" at the borderline $\alpha=1$.

**(b) Exact exponential growth for $0<\alpha<1$.**
Take $k=m=1$, $A>A_c(1,\alpha)= \frac12\sqrt{2-2^\alpha}$. Then $S=2^\alpha-2<0$, $T=2^\alpha$, and the time eigenvalues are
$$
-i\mu_\pm=\pm\frac12\sqrt{(2-2^\alpha)\bigl(4A^2-(2-2^\alpha)\bigr)}-\frac{i}{2}2^\alpha,
$$
with positive real part $\gamma(A,\alpha)$ in \eqref{eq:gamma1}. Thus there are initial data whose linearized Fourier pair grows like $e^{\gamma(A,\alpha)t}$ (multiplied by a bounded oscillation), and any nonzero component along the growing eigenvector has exponential growth. This is an explicit counterexample to spectral stability for every $0<\alpha<1$ and $A>A_c(1,\alpha)$.

**(c) Critical amplitude $A=A_c(1,\alpha)$.**
At equality $S=-4A^2$, hence $\Delta=0$; the symbol is a non-diagonalizable Jordan block by Proposition 2.2(3), and the amplitude grows linearly in $t$. Thus the transition from boundedness to exponential growth passes through a zero-exponential-rate Jordan point, not through a bounded diagonalizable phase.

**(d) A zero-curvature Jordan mode already at $0<\alpha<1$ below the exponential threshold.**
Take $\alpha=1/2$, $k=4$, $m=5$. Then
$$
S_{4,1/2}(5)=|9|^{1/2}+|-1|^{1/2}-2|4|^{1/2}=3+1-4=0,
$$
while $a_5^{(4)}=3-2=1$, $a_{-5}^{(4)}=1-2=-1$, $T=2$. Hence for every $A>0$,
$$
M_5=\begin{pmatrix}1+A^2&A^2\\-A^2&1-A^2\end{pmatrix},\qquad M_5-I=A^2\begin{pmatrix}1&1\\-1&-1\end{pmatrix},
$$
exactly the same Jordan matrix as in part (a). For the initial pair $(b_5(0),c_5(0))=(1,0)$ one has $b_5(t)=e^{-it}(1-iA^2t)$, $c_5(t)=e^{-it}iA^2t$, and linear growth $\|w(t)\|^2_{L^2}=2\pi(1+2A^4t^2)$ on the pair modes $\pm5$. Since $S_*(4,1/2)<0$ by Lemma 2.3, the exponential threshold $A_c(4,1/2)=\frac12\sqrt{-S_*(4,1/2)}$ is positive, so one can choose $0<A<A_c(4,1/2)$. This shows that below the exponential threshold zero-curvature Jordan modes can still exist; Lemma 2.3 shows that $|k|=1$ is free of this phenomenon.

#### Proof

Part (a) is direct substitution: $N^2=0$ as displayed, $\mu=T/2=1$, and $e^{-iNt}=I-iNt$. For the initial vector $(1,0)$, $N(1,0)^T=(A^2,-A^2)^T$, so $(I-iNt)(1,0)^T=(1-iA^2t,iA^2t)^T$, giving \eqref{eq:Jordansol}. The identity $a_{-1}=\overline{c_1}$ follows from $c_1=\overline{a_{-1}}$; the $L^2$ norm of $w$ is $2\pi(|b_1|^2+|a_{-1}|^2)$ by Parseval. Parts (b) and (c) are the eigenvector and Jordan formulas in Proposition 2.2. Part (d) is the same computation with $(k,m,\alpha)=(4,5,1/2)$ and $S=0$. $\square$

---

## 3. Consequences and interpretation

1. **Why $\alpha=1$?** The linearized spectrum depends on the discrete curvature
   $$
   S_{k,\alpha}(m)=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha,
   $$
   i.e. the second difference of the dispersion $\omega_0(n)=|n|^\alpha$. The transition from strict convexity to strict concavity of $t\mapsto t^\alpha$ occurs exactly at $\alpha=1$. For defocusing nonlinearity $+|u|^2u$, the instability condition is precisely $-4A^2<S<0$: negative curvature is required, and the amplitude must be large enough to overcome the stabilizing mass term $4A^2$.

2. **Torus versus Euclidean space.** On $\mathbb R^d$ with $\alpha<1$, radial modes with arbitrarily small $|\ell|$ have $S<0$ arbitrarily close to $0$, so every $A>0$ admits unstable modes; no positive amplitude threshold exists. On the torus, momentum is quantized and the discrete values of $S$ have a negative maximum $S_*(k,\alpha)<0$ closest to zero, producing the exact positive amplitude threshold $A_c(k,\alpha)=\frac12\sqrt{-S_*(k,\alpha)}$. For the simplest carrier $|k|=1$ only the sidebands $m=\pm1$ are unstable and $A_c=\frac12\sqrt{2-2^\alpha}$.

3. **Sharp exponent threshold.** In the defocusing case: $0<\alpha<1$ allows exponential modulational instability at sufficiently large amplitude (every positive amplitude on $\mathbb R^d$), $\alpha=1$ is the degenerate Jordan borderline, and $\alpha>1$ is spectrally stable for all amplitudes. On the torus for $|k|=1$ and $A<1/2$ this yields the exact critical exponent $\alpha_c(A)=\log_2(2-4A^2)$.

4. **What is not proved here.** Nonlinear orbital stability/instability, the nonlinear long-time dynamics after the exponential stage, and a rigorous nonlinear instability theorem from the linear spectral instability are outside the scope of this report. The results are exact for the linearized equation and are verified by the numerical script described below. See `open_points` at the end.

---

## 4. Numerical verification

The script `verify_modulational.py` (run with Python 3, numpy, scipy, sympy) produces `verification_output.txt`. It checks:

- symbolic matrix trace, determinant, characteristic polynomial, discriminant identity $\Delta=S(S+4A^2)$, and the nilpotency $N^2=0$ at $S=0$;
- exactness of the plane-wave dispersion $\omega=|k|^\alpha+A^2$ and the equilibrium of the projected nonlinear equation in the rotating frame;
- finite-difference linearization of the nonlinear Fourier equation against the $2\times2$ matrix $M_m$ over a grid (maximum error about $3.6\times10^{-11}$);
- numerical versus closed-form eigenvalues and growth rates over $1400$ parameter tuples (error at most $1.2\times10^{-7}$ in eigenvalues, explained by square-root sensitivity at defective Jordan points, and $8.4\times10^{-9}$ in growth rates);
- the sign classification of $S$ across $\alpha<1,\alpha=1,\alpha>1$;
- the exact $k=1$ threshold $A_c=\frac12\sqrt{2-2^\alpha}$, checking zero growth below threshold, Jordan behavior at threshold, and the exact growth formula \eqref{eq:gamma1} above it, together with the general-$k$ threshold $A_c(k,\alpha)=\frac12\sqrt{-S_*(k,\alpha)}$ below/at/above threshold;
- the exact Jordan solution \eqref{eq:Jordansol} with $\|v(t)\|^2=1+2A^4t^2$ at $\alpha=1$, versus bounded oscillations at $\alpha=2$, and the zero-curvature Jordan mode at $\alpha=1/2,k=4,m=5$ existing below the exponential threshold;
- numerical matrix-exponential propagation at $\alpha=0.5$ verifying the predicted exponential rate $\gamma=1/\sqrt2$ for $k=m=A=1$;
- Euclidean radial unstable bands for $0<\alpha<1$ for every tested $A>0$, and nonnegativity of $S$ for $\alpha\ge1$.

The output file records all tables and assertions; all checks passed.

---

## 5. Open points

1. **Nonlinear instability from spectral instability.** For $0<\alpha<1$ the linearized equation has positive growth rates, but a full nonlinear instability theorem (in the sense of escaping every neighborhood of the plane wave in $H^s$) requires a separate argument because the cubic nonlinearity is not globally Lipschitz and conserved mass/energy constrain the dynamics. This is left open here.
2. **Uniform-in-time $H^s$ boundedness for $\alpha>1$.** The mode-by-mode eigenvalues are purely imaginary and semisimple for $\alpha>1$. We did not prove a uniform operator bound for the full linearized propagator on $H^s$ as $t\to\infty$ (though the symbols suggest it).
3. **Sharp nonlinear threshold on the torus.** Whether the linear amplitude threshold $A_c(k,\alpha)$ coincides with a nonlinear stability threshold is not addressed.
4. **Focusing sign.** Replacing $+|u|^2u$ by $-|u|^2u$ changes the discriminant to $S(S-4A^2)$ and leads to a different (and, on $\mathbb R^d$, easier) instability picture; it is not developed here.
5. **Higher-order $\alpha>2$.** The algebraic classification of $S$ continues to hold for $\alpha>2$ (convex), but the standard probabilistic interpretation of $(-\Delta)^{\alpha/2}$ and the PDE well-posedness theory require separate treatment.

---

## Appendix A. Complete proof details for the algebra in Proposition 2.2

For completeness, the determinant and discriminant computation is expanded here. With $a=a_m^{(k)}$ and $b=a_{-m}^{(k)}$,
$$
M_m=\begin{pmatrix}a+A^2&A^2\\-A^2&-b-A^2\end{pmatrix}.
$$
Then
$$
\det M_m=(a+A^2)(-b-A^2)-A^2(-A^2)
=-(a+A^2)(b+A^2)+A^4
=-ab-A^2(a+b).
$$
Writing $S=a+b$ and $T=a-b$,
$$
\operatorname{tr}M_m=a-b=T,
$$
and
$$
T^2-4\det M_m
=(a-b)^2+4ab+4A^2(a+b)
=(a+b)^2+4A^2(a+b)=S(S+4A^2).
$$
The trace of $N_m=M_m-\mu I$ is zero when $\mu=T/2$, and $\det N_m=\det M_m-\mu T+\mu^2=0$ by the characteristic equation, so $N_m^2=0$ for a $2\times2$ matrix with zero trace and determinant. Since $A>0$, its $(1,2)$-entry is $A^2\neq0$, so $N_m\neq0$. $\square$

---

## Appendix B. Numerical values illustrating Corollary 2.5

For $|k|=1$:

| $\alpha$ | $A_c(1,\alpha)$ | $\gamma$ at $A=1.5A_c$ |
|---:|---:|---:|
| 0.20 | 0.4613300459 | 0.4758920869 |
| 0.35 | 0.4258636439 | 0.4055329377 |
| 0.50 | 0.3826834324 | 0.3274645737 |
| 0.70 | 0.3063883187 | 0.2099082022 |
| 0.85 | 0.2222043400 | 0.1104053392 |
| 0.95 | 0.1305060747 | 0.0380843420 |

These values are printed by `verify_modulational.py` and satisfy formula \eqref{eq:Ac1} and \eqref{eq:gamma1} to the precision shown.
