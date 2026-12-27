# The fractional $\Lambda>0$ minisuperspace Euler problem: two-sided Sturm–Liouville spectrum, exact trace identity, and uniqueness of the de Sitter saddle

**Member:** m1 (swarm `smy54b9w9`)  
**Direction:** GR5, fractional variational gravity with a cosmological constant.  
**Status:** complete report of the new results proved and verified in this run. No claim of literature priority is made.

---

## 0. Scope and relation to archived material

The archived report `smy3iinmw/m6` (included in volume I as Part IV) reduced the flat FLRW minisuperspace Einstein–Hilbert action with cosmological constant and dust, after the change of variable

\[
q:=a^{3/2}>0,
\]

to the gauge-fixed ($N=1$) action

\[
S_0=\int_0^T\left[-B\dot q^{\,2}-V_0\left(\rho_\Lambda q^2+\rho_{m0}\right)\right]dt,
\qquad
B=\frac{V_0}{6\pi G},
\qquad
\rho_\Lambda=\frac{\Lambda}{8\pi G},
\tag{0.1}
\]

and introduced the Caputo quadratic functional in the admissible class $q=I_{0+}^{\alpha}f$, $f\in L^2(0,T)$,
$q(0)=0$. For $0<\alpha<1$ it proved: the sharp trace threshold $\alpha>\tfrac12$ for a finite-action fixed-endpoint extremal, the exact $\Lambda=0$ dust profile, and several no-go obstructions. Its open point 1 reads:

> For $\Lambda>0$ the fractional Euler problem adds a nonlocal quadratic potential term; the spectrum of the associated two-sided fractional Sturm–Liouville operator and possible de Sitter saddle points are not solved here.

This report settles that open point. We do not re-prove the $\alpha=\tfrac12$ trace threshold or the $\Lambda=0$ dust model; the former is recovered inside a sharper $\Lambda>0$ statement and the latter appears as the $\gamma=0$ specialization of our formula.

New results established below:

1. a self-contained spectral theorem for the Dirichlet two-sided fractional Sturm–Liouville operator
   $L_\alpha=D_{T-}^{\alpha}\,{}^CD_{0+}^{\alpha}$ on $(0,T)$ for $\tfrac12<\alpha<1$, including its exact variational characterization, Cauchy interlacing with the positive trace-class operator $K=I_{T-}^{\alpha}I_{0+}^{\alpha}$, an **exact trace identity** for $\sum_n\lambda_n^{-1}$, and explicit two-sided bounds on $\lambda_1$ (Theorem 1);
2. complete solution of the $\Lambda>0$ fractional Euler problem: for every fixed endpoint $Q\ne0$ and every $\Lambda>0$ there is a unique de Sitter saddle, with explicit resolvent formula for its profile and action, negative-definite second variation, no nonzero zero-endpoint de Sitter mode, and the exact spectral characterization of the negative-$\Lambda$ degeneracy thresholds (Theorem 2);
3. the sharp statement that for $0<\alpha\le\tfrac12$ the $\Lambda>0$ fixed-endpoint action has infimum $0$ which is not attained, hence no finite-action saddle, and the exact classical $\alpha=1$ limit.

All proofs are self-contained; the only standard inputs are the definitions of fractional integrals/derivatives, the Beta–Gamma identity, Hilbert–Schmidt and trace-class operator theory, the compact self-adjoint spectral theorem, Cauchy interlacing and the Schur test. A classical singular-value asymptotic (Widom) is mentioned only as an optional corollary and is not used anywhere in the proofs.

---

## 1. Operators, spaces, and minisuperspace action

Fix $T>0$ and $\tfrac12<\alpha<1$. For $f\in L^1(0,T)$ define the left and right Riemann–Liouville fractional integrals

\[
(I_{0+}^{\alpha}f)(t):=\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}f(s)\,ds,
\qquad
(I_{T-}^{\alpha}f)(t):=\frac{1}{\Gamma(\alpha)}\int_t^T(s-t)^{\alpha-1}f(s)\,ds .
\tag{1.1}
\]

On the range $X_\alpha:=I_{0+}^{\alpha}(L^2(0,T))$ define the left Caputo derivative by
inversion of $I_{0+}^{\alpha}$:

\[
{}^CD_{0+}^{\alpha}q:=f
\quad\Longleftrightarrow\quad
q=I_{0+}^{\alpha}f,\qquad f\in L^2(0,T).
\tag{1.2}
\]

For smooth $q$ with $q(0)=0$ this agrees with the classical Caputo derivative
$I_{0+}^{1-\alpha}q'$. On smooth functions define the right Riemann–Liouville derivative

\[
D_{T-}^{\alpha}f:=-\frac{d}{dt}I_{T-}^{1-\alpha}f.
\tag{1.3}
\]

Put

\[
g_T(s):=\frac{(T-s)^{\alpha-1}}{\Gamma(\alpha)}.
\tag{1.4}
\]

Then for every $f\in L^2(0,T)$,

\[
q(T):=(I_{0+}^{\alpha}f)(T)=\int_0^T g_T(s)f(s)\,ds=\langle g_T,f\rangle_{L^2},
\tag{1.5}
\]

and $g_T\in L^2(0,T)$ precisely because $\alpha>\tfrac12$. Thus the endpoint condition
$q(T)=Q$ is a continuous affine constraint on $f\in L^2$. The Dirichlet space is

\[
H:=\{f\in L^2(0,T):\langle g_T,f\rangle=0\},
\qquad
X_{\alpha,0}:=I_{0+}^{\alpha}(H)=\{q\in X_\alpha:q(T)=0\}.
\tag{1.6}
\]

The quadratic form of the two-sided fractional Sturm–Liouville problem is

\[
Q_\alpha(q):=\|{}^CD_{0+}^{\alpha}q\|_{L^2}^2=\|f\|_{L^2}^2
\quad(q=I_{0+}^{\alpha}f).
\tag{1.7}
\]

Let

\[
K:=I_{T-}^{\alpha}I_{0+}^{\alpha}=(I_{0+}^{\alpha})^*I_{0+}^{\alpha}.
\tag{1.8}
\]

Finally, following `smy3iinmw/m6` verbatim, the fractional $\Lambda>0$ minisuperspace action ($\rho_{m0}=0$) is

\[
S_{\alpha,\mu,\Lambda}[q]
=-\kappa\int_0^T\left({}^CD_{0+}^{\alpha}q\right)^2dt
-\lambda\int_0^Tq^2\,dt,
\qquad
\kappa:=B\mu^{2-2\alpha}>0,
\quad
\lambda:=V_0\rho_\Lambda>0,
\tag{1.9}
\]

on the class $q\in X_\alpha$ with fixed endpoints $q(0)=0$, $q(T)=Q$. The dimensionless coupling is

\[
\gamma:=\frac{\lambda}{\kappa}
=\frac{V_0\Lambda/(8\pi G)}{V_0\mu^{2-2\alpha}/(6\pi G)}
=\frac{3\Lambda}{4}\mu^{2\alpha-2}>0.
\tag{1.10}
\]

For $\alpha=1$ one has $\gamma=\tfrac34\Lambda$.

---

## 2. Elementary identities

### Lemma 1

Let $\tfrac12<\alpha<1$ and $T>0$.

1. $g_T\in L^2(0,T)$ and
   \[
   \|g_T\|_2^2=\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2}.
   \tag{2.1}
   \]

2. $I_{0+}^{\alpha}\colon L^2(0,T)\to L^2(0,T)$ is Hilbert–Schmidt with
   \[
   \|I_{0+}^{\alpha}\|_{\mathrm{HS}}^2
   =\int_0^T\!\!\int_0^t\frac{(t-s)^{2\alpha-2}}{\Gamma(\alpha)^2}\,ds\,dt
   =\frac{T^{2\alpha}}{2\alpha(2\alpha-1)\Gamma(\alpha)^2}.
   \tag{2.2}
   \]
   Its adjoint is $I_{T-}^{\alpha}$. Hence $K=(I_{0+}^{\alpha})^*I_{0+}^{\alpha}$ is positive, self-adjoint, trace class, and
   \[
   \operatorname{tr}K=\|I_{0+}^{\alpha}\|_{\mathrm{HS}}^2
   =\frac{T^{2\alpha}}{2\alpha(2\alpha-1)\Gamma(\alpha)^2}.
   \tag{2.3}
   \]

3. The right derivative annihilates the endpoint kernel away from $T$:
   \[
   I_{T-}^{1-\alpha}g_T(t)=1\quad(0<t<T),
   \qquad
   D_{T-}^{\alpha}g_T(t)=0\quad(0<t<T).
   \tag{2.4}
   \]

4. For every $\alpha>0$ the Schur test gives
   \[
   \|I_{0+}^{\alpha}\|_{L^2\to L^2}\le \frac{T^\alpha}{\Gamma(\alpha+1)}.
   \tag{2.5}
   \]

5. For $f\in L^2$, the distributional identity
   \[
   D_{T-}^{\alpha}I_{T-}^{\alpha}f=f
   \tag{2.6}
   \]
   holds on $(0,T)$.

### Proof

(1) is a one-variable power integral:
$\int_0^T(T-s)^{2\alpha-2}ds=T^{2\alpha-1}/(2\alpha-1)$, finite iff $\alpha>\tfrac12$.

(2) The Hilbert–Schmidt norm is
\[
\int_0^T\int_0^t\frac{(t-s)^{2\alpha-2}}{\Gamma(\alpha)^2}\,ds\,dt
=\frac1{\Gamma(\alpha)^2}\int_0^T\frac{t^{2\alpha-1}}{2\alpha-1}\,dt
=\frac{T^{2\alpha}}{2\alpha(2\alpha-1)\Gamma(\alpha)^2}.
\]
Fubini gives
\[
\langle I_{0+}^{\alpha}f,h\rangle
=\frac1{\Gamma(\alpha)}\int_0^T h(t)\int_0^t(t-s)^{\alpha-1}f(s)\,ds\,dt
=\langle f,I_{T-}^{\alpha}h\rangle ,
\]
so $(I_{0+}^{\alpha})^*=I_{T-}^{\alpha}$. Thus $K$ is positive and trace class with trace equal to the Hilbert–Schmidt norm squared.

(3) Substituting $s=t+(T-t)u$ gives
\[
I_{T-}^{1-\alpha}g_T(t)
=\frac{1}{\Gamma(1-\alpha)\Gamma(\alpha)}
\int_t^T(s-t)^{-\alpha}(T-s)^{\alpha-1}ds
=\frac{B(1-\alpha,\alpha)}{\Gamma(1-\alpha)\Gamma(\alpha)}=1.
\]
Differentiating gives $D_{T-}^{\alpha}g_T=-d(1)/dt=0$.

(4) The kernel $k(t,s)=(t-s)^{\alpha-1}\mathbf 1_{s<t}/\Gamma(\alpha)$ is non-negative, with
\[
\sup_{0\le t\le T}\int_0^Tk(t,s)\,ds
=\sup_{0\le s\le T}\int_0^Tk(t,s)\,dt
=\frac{T^\alpha}{\Gamma(\alpha+1)}.
\]
Schur's test yields (2.5).

(5) $D_{T-}^{\alpha}I_{T-}^{\alpha}f
=-\frac{d}{dt}I_{T-}^{1-\alpha}I_{T-}^{\alpha}f
=-\frac{d}{dt}I_{T-}^{1}f=f$
by the semigroup property $I_{T-}^{1-\alpha}I_{T-}^{\alpha}=I_{T-}^1$ and the fundamental theorem of calculus. $\square$

---

## 3. Theorem 1: spectral theorem and exact trace identity for the two-sided operator

Consider the generalized Dirichlet eigenvalue problem

\[
Q_\alpha(q,v)=\lambda\int_0^Tq\,v\,dt
\qquad\text{for all }v\in X_{\alpha,0}.
\tag{3.1}
\]

### Theorem 1 (two-sided fractional Sturm–Liouville spectrum)

Let $\tfrac12<\alpha<1$ and $T>0$. Let
$A:=P_HKP_H$ be the compression of $K$ to $H$, and let
$\kappa_1\ge\kappa_2\ge\cdots>0$ be the eigenvalues of $K$ and
$\nu_1\ge\nu_2\ge\cdots>0$ those of $A$, each repeated according to multiplicity.

1. **Discrete spectrum.** $A$ is compact, self-adjoint and positive definite. Its eigenvalues satisfy $\nu_n\downarrow0$. Setting
   \[
   \lambda_n:=\frac1{\nu_n}\qquad(n=1,2,\dots),
   \tag{3.2}
   \]
   there are functions $q_n\in X_{\alpha,0}$ solving (3.1) with $\lambda=\lambda_n$, and
   \[
   0<\lambda_1\le\lambda_2\le\cdots\longrightarrow+\infty .
   \tag{3.3}
   \]
   The functions $q_n=I_{0+}^{\alpha}f_n$ (where $Af_n=\nu_nf_n$, $\|f_n\|_2=1$) are orthogonal in $L^2$ and form a complete orthogonal system; equivalently, $\{\sqrt{\lambda_n}\,q_n\}$ is an orthonormal basis of $L^2(0,T)$. The eigenvalues are characterized variationally by
   \[
   \lambda_n
   =\min_{\substack{V_n\subset X_{\alpha,0}\\ \dim V_n=n}}
     \max_{0\ne q\in V_n}\frac{Q_\alpha(q)}{\|q\|_2^2}
   =\min_{\substack{W_n\subset H\\ \dim W_n=n}}
     \max_{0\ne f\in W_n}\frac{\|f\|_2^2}{\langle f,Kf\rangle}.
   \tag{3.4}
   \]

2. **Cauchy interlacing.** For every $n\ge1$,
   \[
   \kappa_n\ge\nu_n\ge\kappa_{n+1},
   \qquad\text{equivalently}\qquad
   \frac1{\kappa_n}\le\lambda_n\le\frac1{\kappa_{n+1}}.
   \tag{3.5}
   \]

3. **Exact trace identity.** With
   \[
   J_0(\alpha):=\int_0^1\left[\int_0^u(u-v)^{\alpha-1}(1-v)^{\alpha-1}dv\right]^2du
   =\int_0^1\left[\frac{u^\alpha}{\alpha}\,
   {}_2F_1(1-\alpha,1;\alpha+1;u)\right]^2du ,
   \tag{3.6}
   \]
   one has
   \[
   \boxed{\;
   \sum_{n=1}^{\infty}\frac1{\lambda_n}
   =\frac{T^{2\alpha}}{\Gamma(\alpha)^2}
   \left[\frac{1}{2\alpha(2\alpha-1)}-(2\alpha-1)J_0(\alpha)\right].
   \;}
   \tag{3.7}
   \]
   Equivalently,
   \[
   \sum_{n=1}^{\infty}\frac1{\lambda_n}
   =\operatorname{tr}K
   -\frac{\|I_{0+}^{\alpha}g_T\|_2^2}{\|g_T\|_2^2},
   \tag{3.8}
   \]
   where
   \[
   \|I_{0+}^{\alpha}g_T\|_2^2
   =\frac{T^{4\alpha-1}}{\Gamma(\alpha)^4}\,J_0(\alpha).
   \tag{3.9}
   \]

4. **Explicit bounds.** For every $n\ge1$,
   \[
   \lambda_n\ge
   \frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}\,n,
   \tag{3.10}
   \]
   and, in particular,
   \[
   \boxed{\;
   \frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}
   \le\lambda_1\le
   \frac{\Gamma(\alpha+1)^2(\alpha^2-\alpha+1)(2\alpha+1)(2\alpha+2)(2\alpha+3)}
        {6\,T^{2\alpha}}.
   \;}
   \tag{3.11}
   \]
   Moreover the trace series converges and
   \[
   J_0(\alpha)<\frac{1}{2\alpha(2\alpha-1)^2}.
   \tag{3.12}
   \]

5. **Classical checks.** At $\alpha=1$, $\lambda_n=(n\pi/T)^2$,
   $J_0(1)=\tfrac13$, and (3.7) reduces to $\sum_n T^2/(n^2\pi^2)=T^2/6$, while (3.11) becomes $2/T^2\le\pi^2/T^2\le10/T^2$. At $\alpha=\tfrac12$, the integral (3.6) has the exact value
   \[
   J_0\!\left(\tfrac12\right)=8\log 2.
   \tag{3.13}
   \]
   (The trace identity (3.7) is stated for $\alpha>\tfrac12$, where its right side is finite.)

### Proof

**Step 1: compact operator formulation.**  
Let $H=\{f\in L^2:\langle g_T,f\rangle=0\}$, a closed hyperplane because $g_T\ne0$ (Lemma 1(1)). Since $I_{0+}^{\alpha}$ is Hilbert–Schmidt, it is compact and injective; the injectivity follows from (2.6) in the form $D_{0+}^{\alpha}I_{0+}^{\alpha}f=f$ (the left Riemann–Liouville derivative is a left inverse; equivalently use the Laplace transform on the zero extension). Thus $U\colon H\to X_{\alpha,0}$, $Uf:=I_{0+}^{\alpha}f$, is a bijection satisfying, for $f,h\in H$,
\[
Q_\alpha(Uf,Uh)=\langle f,h\rangle,\qquad
\int_0^T(Uf)(Uh)\,dt=\langle f,Kh\rangle .
\]
The equation (3.1) for $q=Uf$ and all $v=Uh$ is therefore equivalent to
\[
\langle f,h\rangle=\lambda\langle f,Kh\rangle
=\lambda\langle P_HKP_Hf,h\rangle
\qquad\forall h\in H,
\]
i.e. $Af=\lambda^{-1}f$, with $A=P_HKP_H$. Since $K$ is positive, self-adjoint and trace class, so is $A$. It is positive definite: if $f\in H$ and $\langle f,Kf\rangle=0$, then $\|I_{0+}^{\alpha}f\|_2=0$ and hence $f=0$ by injectivity. The Hilbert–Schmidt theorem for compact self-adjoint positive operators gives an orthonormal basis $\{f_n\}$ of $H$ and positive eigenvalues $\nu_n\downarrow0$ with $Af_n=\nu_nf_n$. Put $\lambda_n=\nu_n^{-1}$ and $q_n=Uf_n$. Then (3.1) and the first equality in (3.4) follow from the min–max principle for compact self-adjoint operators, applied to $A$ and to $K$ on the codimension-one subspace $H$.

**Step 2: completeness.**  
For $f_n,f_m$ orthonormal in $L^2$,
\[
\langle q_n,q_m\rangle_{L^2}
=\langle I_{0+}^{\alpha}f_n,I_{0+}^{\alpha}f_m\rangle
=\langle f_n,Kf_m\rangle
=\langle f_n,Af_m\rangle=\nu_m\delta_{nm}.
\]
Hence $q_n\perp q_m$ in $L^2$ for $n\ne m$, and
$\|q_n\|_2^2=\nu_n=\lambda_n^{-1}$. The span of the $q_n$ is dense in $X_{\alpha,0}$ in the $Q_\alpha$-norm (since $\{f_n\}$ is complete in $H$). By (2.2), $\|I_{0+}^{\alpha}f\|_2\le\|I_{0+}^{\alpha}\|_{\mathrm{HS}}\|f\|_2$, so convergence in the $Q_\alpha$-norm implies $L^2$-convergence. Every compactly supported smooth function $\varphi\in C_c^\infty(0,T)$ belongs to $X_{\alpha,0}$ (write $f=D_{0+}^{\alpha}\varphi\in L^2$; then $\varphi(T)=0$), and $C_c^\infty(0,T)$ is dense in $L^2(0,T)$. Thus the span of the $q_n$ is dense in $L^2$; finally $\{\sqrt{\lambda_n}\,q_n\}$ has norm $1$ and is an orthonormal basis.

**Step 3: interlacing.**  
Since $H$ has codimension one in $L^2$, the min–max characterization of eigenvalues of a compact self-adjoint operator under compression to a codimension-one subspace gives
\[
\kappa_1\ge\nu_1\ge\kappa_2\ge\nu_2\ge\kappa_3\ge\cdots .
\]
For completeness, if $\kappa_1\ge\kappa_2\ge\cdots$ are the eigenvalues of $K$, then for every $j$-dimensional subspace $W\subset H\subset L^2$,
$\min_{W}\langle f,Kf\rangle/\|f\|^2$ is at most the supremum over $j$-dimensional subspaces of $L^2$, etc.; the two inequalities follow by applying the min–max principle to $H$ and to the codimension-one extension $H\oplus\mathbb Cg_T$. Inverting preserves the inequalities up to reversing the order: $\nu_n^{-1}=\lambda_n$ satisfies $\kappa_n^{-1}\le\lambda_n\le\kappa_{n+1}^{-1}$.

**Step 4: exact trace identity.**  
Because $A=P_HKP_H$ is trace class,
\[
\operatorname{tr}A=\operatorname{tr}(P_HKP_H)
=\operatorname{tr}K-\langle e,Ke\rangle,
\qquad e:=\frac{g_T}{\|g_T\|_2}.
\]
On the other hand, $\operatorname{tr}A=\sum_n\nu_n=\sum_n\lambda_n^{-1}$, and
\[
\langle e,Ke\rangle
=\frac{\langle g_T,Kg_T\rangle}{\|g_T\|_2^2}
=\frac{\langle I_{0+}^{\alpha}g_T,I_{0+}^{\alpha}g_T\rangle}{\|g_T\|_2^2}
=\frac{\|I_{0+}^{\alpha}g_T\|_2^2}{\|g_T\|_2^2}.
\]
This gives (3.8). Now compute, using $s=tu$,
\[
(I_{0+}^{\alpha}g_T)(t)
=\frac{1}{\Gamma(\alpha)^2}\int_0^t(t-s)^{\alpha-1}(T-s)^{\alpha-1}ds .
\]
For $t=Tu$, the substitution $s=Tuv$ gives
\[
(I_{0+}^{\alpha}g_T)(Tu)
=\frac{T^{2\alpha-1}}{\Gamma(\alpha)^2}
\int_0^u(u-v)^{\alpha-1}(1-v)^{\alpha-1}dv .
\]
Therefore
\[
\|I_{0+}^{\alpha}g_T\|_2^2
=T^{4\alpha-1}\frac{J_0(\alpha)}{\Gamma(\alpha)^4}.
\]
Combining this with (2.1), (2.3) and (3.8) yields (3.7). The hypergeometric form in (3.6) follows from
\[
\int_0^1(1-v)^{\alpha-1}(1-uv)^{\alpha-1}dv
=\frac1\alpha\,{}_2F_1(1-\alpha,1;\alpha+1;u)
\]
(the Euler integral formula, with parameters $b=1$, $c=\alpha+1$ and exponent $-(1-\alpha)$).

**Step 5: bounds.**  
For the lower bound, the variational formula (3.4), the Hilbert–Schmidt estimate and Lemma 1(1) give
\[
\lambda_1=\inf_{0\ne f\in H}\frac{\|f\|_2^2}{\|I_{0+}^{\alpha}f\|_2^2}
\ge \frac1{\|I_{0+}^{\alpha}\|_{\mathrm{HS}}^2}
=\frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}.
\]
For all $n$, since $\nu_n\le\kappa_n$ by interlacing and, by positivity,
$n\kappa_n\le\sum_{j=1}^n\kappa_j\le\operatorname{tr}K$,
\[
\lambda_n=\frac1{\nu_n}\ge\frac1{\kappa_n}\ge\frac n{\operatorname{tr}K}
=\frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}\,n.
\]
For the upper bound on $\lambda_1$, take the admissible trial function
$q(t)=t^\alpha(T-t)$. It belongs to $X_{\alpha,0}$ because
\[
{}^CD_{0+}^{\alpha}q(t)
=T\frac{\Gamma(\alpha+1)}{\Gamma(1)}-\frac{\Gamma(\alpha+2)}{\Gamma(2)}\,t
=\Gamma(\alpha+1)\bigl[T-(\alpha+1)t\bigr],
\]
and $q(0)=q(T)=0$. Therefore
\[
\|{}^CD_{0+}^{\alpha}q\|_2^2
=T^3\Gamma(\alpha+1)^2\int_0^1\bigl(1-(\alpha+1)u\bigr)^2du
=T^3\Gamma(\alpha+1)^2\frac{\alpha^2-\alpha+1}{3},
\]
while
\[
\|q\|_2^2
=T^{2\alpha+3}\int_0^1u^{2\alpha}(1-u)^2du
=\frac{2T^{2\alpha+3}}{(2\alpha+1)(2\alpha+2)(2\alpha+3)}.
\]
The Rayleigh quotient gives the upper bound in (3.11). Inequality (3.12) is simply the strict positivity of (3.7) (the series diverges to $+\infty$ as $\alpha\downarrow\tfrac12$, but the formula is valid for every fixed $\alpha>\tfrac12$).

**Step 6: special values and classical checks.**  
At $\alpha=1$, $K=I_{T-}^1I_{0+}^1$ and the Dirichlet form is
$\int_0^T(q')^2dt$, so $\lambda_n=(n\pi/T)^2$. Also
$J_0(1)=\int_0^1u^2du=\tfrac13$; formula (3.7) becomes
$\sum_{n\ge1}T^2/(n^2\pi^2)=T^2/6$, which is Euler's classical identity. For $\alpha=\tfrac12$,
\[
F_0(u):=\int_0^u(u-v)^{-1/2}(1-v)^{-1/2}dv
=2\operatorname{artanh}\sqrt u
\]
as follows directly from the hypergeometric identity ${}_2F_1(1/2,1;3/2;u)=\operatorname{artanh}\sqrt u/\sqrt u$ (or by differentiating). Hence
\[
J_0\!\left(\tfrac12\right)
=4\int_0^1\operatorname{artanh}^2\sqrt u\,du
=8\log 2,
\]
where the last integral is evaluated by $x=\tanh\theta$:
\[
\int_0^1x\,\operatorname{artanh}^2x\,dx
=\int_0^\infty\theta^2\tanh\theta\,\mathrm{sech}^2\theta\,d\theta
=\int_0^\infty\theta\,\mathrm{sech}^2\theta\,d\theta
=\log 2.
\]
This proves (3.13). $\square$

### Remark (classical Weyl law; not used)

Widom's classical singular-value asymptotic for the Riemann–Liouville fractional integral operator gives
$s_n(I_{0+}^{\alpha})\sim(T/(\pi n))^{\alpha}$ as $n\to\infty$. Since the eigenvalues of $K$ are
$\kappa_n=s_n(I_{0+}^{\alpha})^2$ and the compression interlaces them by (3.5), one obtains
\[
\lambda_n=\left(\frac{\pi n}{T}\right)^{2\alpha}\bigl(1+o(1)\bigr).
\tag{3.14}
\]
This is a classical corollary and is never used in the self-contained proofs above. The exact trace identity (3.7) and the bounds (3.10)–(3.11) are proved without it.

---

## 4. Theorem 2: the $\Lambda>0$ fractional Euler problem and its saddle

Recall the constants $\kappa=B\mu^{2-2\alpha}>0$,
$\lambda=V_0\rho_\Lambda>0$ and $\gamma=\lambda/\kappa=\tfrac34\Lambda\mu^{2\alpha-2}$
from (1.9)–(1.10). For $q=I_{0+}^{\alpha}f$ we write

\[
E_\gamma[f]:=\kappa\|f\|_2^2+\lambda\|I_{0+}^{\alpha}f\|_2^2
=\langle f,(\kappa I+\lambda K)f\rangle ,
\qquad
S_{\alpha,\mu,\Lambda}[q]=-E_\gamma[f].
\tag{4.1}
\]

### Theorem 2 (exact de Sitter saddle and spectrum)

Let $\tfrac12<\alpha<1$, $T>0$, $\kappa>0$, $\lambda>0$, and fix $Q\ne0$.

1. **Existence, uniqueness and exact profile.** The affine problem
   \[
   \min\bigl\{E_\gamma[f]: f\in L^2(0,T),\ \langle g_T,f\rangle=Q\bigr\}
   \tag{4.2}
   \]
   has a unique minimizer
   \[
   \boxed{\;
   f_{\gamma,Q}
   =\frac{Q\,(\kappa I+\lambda K)^{-1}g_T}
          {\langle g_T,(\kappa I+\lambda K)^{-1}g_T\rangle},
   \qquad
   q_{\gamma,Q}:=I_{0+}^{\alpha}f_{\gamma,Q}.
   \;}
   \tag{4.3}
   \]
   Equivalently, $q_{\gamma,Q}$ is the unique stationary point of
   $S_{\alpha,\mu,\Lambda}$ on $q\in X_\alpha$ with $q(0)=0$, $q(T)=Q$.
   It satisfies the weak Euler equation
   \[
   \kappa Q_\alpha(q_{\gamma,Q},v)+\lambda\int_0^Tq_{\gamma,Q}v\,dt=0
   \qquad\forall v\in X_{\alpha,0},
   \tag{4.4}
   \]
   and distributionally on $(0,T)$ the two-sided fractional ODE
   \[
   \kappa\,D_{T-}^{\alpha}\,{}^CD_{0+}^{\alpha}q_{\gamma,Q}
   +\lambda q_{\gamma,Q}=0,
   \qquad q_{\gamma,Q}(0)=0,\quad q_{\gamma,Q}(T)=Q.
   \tag{4.5}
   \]

2. **Exact action and resolvent.** The extremal action value is
   \[
   \boxed{\;
   S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}]
   =-\frac{Q^2}{\langle g_T,(\kappa I+\lambda K)^{-1}g_T\rangle}.
   \;}
   \tag{4.6}
   \]
   In particular, for $|\gamma|<\gamma_*:=2\alpha(2\alpha-1)\Gamma(\alpha)^2/T^{2\alpha}$ (i.e. for sufficiently small $|\Lambda|$ at fixed $\mu$),
   \[
   S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}]
   =-\frac{\kappa Q^2}{\displaystyle\sum_{m=0}^{\infty}(-\gamma)^m m_m},
   \qquad
   m_m:=\langle g_T,K^mg_T\rangle\ge0,
   \tag{4.7}
   \]
   with
   \[
   m_0=\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2},
   \qquad
   m_1=\frac{T^{4\alpha-1}}{\Gamma(\alpha)^4}J_0(\alpha)
   \tag{4.8}
   \]
   and $J_0$ as in (3.6); the series converges absolutely because
   $\|K\|_{\mathrm{op}}\le\operatorname{tr}K=\gamma_*^{-1}$.
   Moreover, at fixed $\kappa,Q$, the positive energy
   $E_\gamma[f_{\gamma,Q}]=Q^2/\langle g_T,(\kappa I+\lambda K)^{-1}g_T\rangle$
   is strictly increasing in $\lambda>0$, with
   \[
   \frac{d}{d\lambda}E_\gamma[f_{\gamma,Q}]
   =\frac{Q^2\,\langle M^{-1}g_T,KM^{-1}g_T\rangle}
          {\langle g_T,M^{-1}g_T\rangle^2}>0,
   \qquad M=\kappa I+\lambda K,
   \tag{4.6b}
   \]
   and $E_\gamma[f_{\gamma,Q}]\to+\infty$ as $\lambda\to+\infty$
   (so $S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}]\to-\infty$).

3. **Strict maximum and nondegeneracy.** Every tangent variation $h\in H$ satisfies
   \[
   \left.\frac{d^2}{dt^2}\right|_{t=0}
   S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}+t\,I_{0+}^{\alpha}h]
   =-2\langle h,(\kappa I+\lambda K)h\rangle
   \le -2\kappa\|h\|_2^2<0.
   \tag{4.9}
   \]
   Thus the de Sitter saddle is a strict, nondegenerate maximum of the Lorentzian action on the fixed-endpoint class.

4. **No nontrivial zero-endpoint de Sitter mode for $\Lambda>0$.** If
   $q\in X_{\alpha,0}$ satisfies (4.4) (with $Q=0$), then $q=0$. Equivalently the shifted Dirichlet operator
   $\kappa L_\alpha+\lambda I$ has spectrum
   $\{\kappa\lambda_n+\lambda:n\ge1\}\subset(0,\infty)$ and is invertible for every $\lambda>0$.

5. **Exact negative-$\Lambda$ spectral thresholds.** For $\lambda<0$ put
   $\gamma=\lambda/\kappa=-|\gamma|<0$. On $H$, the quadratic form
   $E_\gamma$ is positive definite iff $|\gamma|<\lambda_1$, positive semidefinite with one-dimensional kernel iff $|\gamma|=\lambda_1$, and indefinite iff $|\gamma|>\lambda_1$. At $|\gamma|=\lambda_n$ the Dirichlet problem has the nontrivial solution $q_n$, and at $|\gamma|=\lambda_1$ the fixed-endpoint minimizer exists but is nonunique (an affine line). For $|\gamma|>\lambda_1$ the constrained problem (4.2) has no extremum (the quadratic form is unbounded below on the affine constraint).

6. **Sharp $\alpha=\tfrac12$ threshold for fixed endpoint.** For $0<\alpha\le\tfrac12$ and $Q\ne0$, in the admissible class $q=I_{0+}^{\alpha}f$ one has
   \[
   \inf_{\langle g_T,f\rangle=Q}E_\gamma[f]=0,
   \tag{4.10}
   \]
   and the infimum is not attained; moreover the weak equation
   $(\kappa I+\lambda K)f=cg_T$ has no solution in $L^2$. Hence no finite-action fixed-endpoint de Sitter saddle exists.

7. **Classical limit $\alpha=1$.** Let $\omega^2=\gamma=\tfrac34\Lambda$. Then
   \[
   q_{\gamma,Q}(t)=Q\,\frac{\sinh(\omega t)}{\sinh(\omega T)},
   \qquad
   S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}]
   =-\kappa Q^2\,\omega\coth(\omega T),
   \tag{4.11}
   \]
   and
   \[
   \langle g_T,(\kappa I+\lambda K_1)^{-1}g_T\rangle
   =\frac{\tanh(\omega T)}{\kappa\,\omega}.
   \tag{4.12}
   \]
   At $\Lambda=0$ ($\gamma=0$), formula (4.6) reduces to
   $S_{\alpha,\mu,0}[q_{0,Q}]=-\kappa Q^2/\|g_T\|_2^2
   =-\kappa Q^2(2\alpha-1)\Gamma(\alpha)^2/T^{2\alpha-1}$, which is exactly the archived dust value of Theorem 5 of `smy3iinmw/m6`.

### Proof

**Part 1.** By Lemma 1(1), $g_T\in L^2$, so $\langle g_T,f\rangle=Q$ defines a nonempty closed hyperplane in $L^2$ (nonempty because $Q\ne0$ and $g_T\ne0$). The operator $M:=\kappa I+\lambda K$ satisfies
$M\ge\kappa I$ because $K\ge0$ and $\lambda>0$. Hence $E_\gamma[f]=\langle f,Mf\rangle$ is strictly convex and coercive on $L^2$. On the affine hyperplane, $|Q|=|\langle g_T,f\rangle|\le\|g_T\|_2\|f\|_2$ gives coercivity uniformly. The unique minimizer is found by the Lagrange multiplier method: $Mf=\mu g_T$, and taking the scalar product with $M^{-1}g_T$ gives
\[
Q=\langle g_T,f\rangle
=\mu\langle g_T,M^{-1}g_T\rangle,
\]
so $\mu=Q/\langle g_T,M^{-1}g_T\rangle$ and (4.3) follows. Since $M$ is invertible (indeed $M\ge\kappa I$), the denominator is strictly positive.

For variations $h\in H$ (i.e. $q+tI_{0+}^{\alpha}h$ preserves the endpoint), differentiating
$E_\gamma[f+t h]$ at $t=0$ gives
$2\langle Mf_{\gamma,Q},h\rangle=2\mu\langle g_T,h\rangle=0$, which is (4.4) after writing
$Q_\alpha(q,v)=\langle f,h\rangle$ and
$\int qv=\langle f,Kh\rangle=\langle Kf,h\rangle$
for $v=I_{0+}^{\alpha}h$. Moreover, from $Mf_{\gamma,Q}=\mu g_T$ in $L^2$, applying the distributional identity (2.6) and (2.4) gives on $(0,T)$
\[
\kappa D_{T-}^{\alpha}D_{0+}^{\alpha}q_{\gamma,Q}
+\lambda q_{\gamma,Q}
=\mu D_{T-}^{\alpha}g_T=0,
\]
and the boundary values are immediate from $q_{\gamma,Q}=I_{0+}^{\alpha}f_{\gamma,Q}$ (q(0)=0) and (4.3) (q(T)=Q).

**Part 2.** At the minimizer $f_{\gamma,Q}=sM^{-1}g_T$ with $s=Q/\langle g_T,M^{-1}g_T\rangle$,
\[
E_\gamma[f_{\gamma,Q}]
=s^2\langle M^{-1}g_T,MM^{-1}g_T\rangle
=\frac{Q^2}{\langle g_T,M^{-1}g_T\rangle},
\]
so $S=-E$ gives (4.6). The Neumann expansion
\[
M^{-1}=\kappa^{-1}(I+\gamma K)^{-1}
=\kappa^{-1}\sum_{m=0}^{\infty}(-\gamma)^m K^m
\]
converges in operator norm whenever $|\gamma|\|K\|_{\mathrm{op}}<1$; since $K$ is positive trace class,
$\|K\|_{\mathrm{op}}\le\operatorname{tr}K=\gamma_*^{-1}$, which gives (4.7) and absolute convergence for $|\gamma|<\gamma_*$. $m_m=\langle g_T,K^mg_T\rangle=\|K^{m/2}g_T\|^2\ge0$. The values $m_0=\|g_T\|^2$ and $m_1=\|I_{0+}^{\alpha}g_T\|^2$ are (2.1) and (3.9).
For the monotonicity, differentiate $D(\lambda):=\langle g_T,M^{-1}g_T\rangle$:
$D'(\lambda)=-\langle M^{-1}g_T,KM^{-1}g_T\rangle<0$, since $M^{-1}g_T\ne0$ and $K$ is positive definite; hence $E=Q^2/D$ is strictly increasing and (4.6b) follows. As $\lambda\to\infty$, the spectral theorem for the compact positive operator $K$ writes
$D(\lambda)=\int_{[0,\infty)}(\kappa+\lambda\mu)^{-1}d\mu_g(\mu)$, where $\mu_g$ is the spectral measure of $g_T$ for $K$. It has no atom at $\mu=0$ because $\ker K=\{0\}$; dominated convergence then gives $D(\lambda)\to0$, hence $E\to+\infty$.

**Part 3.** For $h\in H$, $f_{\gamma,Q}+th$ remains on the affine constraint hyperplane. Expanding the positive quadratic form $E_\gamma$ gives
$E_\gamma[f+th]=E_\gamma[f]+2t\langle Mf,h\rangle+t^2\langle Mh,h\rangle
=E_\gamma[f]+t^2\langle Mh,h\rangle$, and $S=-E$ gives (4.9); positivity is $M\ge\kappa I$.

**Part 4.** If $q=I_{0+}^{\alpha}f\in X_{\alpha,0}$ solves (4.4), test with $v=q$ (which is allowed because $q\in X_{\alpha,0}$):
\[
\kappa\|f\|_2^2+\lambda\|q\|_2^2=0.
\]
Both terms are nonnegative and $\kappa>0$, $\lambda>0$, hence $f=0$, so $q=0$. The spectral statement follows from Theorem 1(1) and the compression characterization: the Dirichlet spectrum of $\kappa L_\alpha$ is $\{\kappa\lambda_n\}$.

**Part 5.** For $\lambda<0$ write $E_\gamma[f]=\kappa\|f\|^2-|\lambda|\langle f,Kf\rangle$. On $H$, by the spectral theorem for $A=P_HKP_H$ with eigenbasis $\{f_n\}$ and eigenvalues $\nu_n=\lambda_n^{-1}$,
\[
E_\gamma\!\left(\sum_nc_nf_n\right)
=\sum_n\left(\kappa-\frac{|\lambda|}{\lambda_n}\right)|c_n|^2.
\]
This is positive definite iff $|\lambda|/\lambda_1<1$, i.e. $|\gamma|=|\lambda|/\kappa<\lambda_1$, semidefinite with kernel $\mathbb C f_1$ at equality, and indefinite for $|\gamma|>\lambda_1$. Since the affine constraint is $\langle g_T,f\rangle=Q$ and $\langle g_T,f_n\rangle=0$ for all $n$ (as $f_n\in H$), the line $f=f_*+tf_1$ at $|\gamma|=\lambda_1$ has constant energy and stays on the constraint; for $|\gamma|>\lambda_1$ one can move along both positive and negative directions of $E_\gamma$ in $H$ without changing the constraint, so $E_\gamma$ is unbounded below and above on the affine hyperplane and no extremum exists. The Dirichlet equation $L_\alpha q=\lambda_n q$ (i.e. $\kappa L_\alpha q+\lambda q=0$ at $\lambda=-\kappa\lambda_n$) is (3.1)–(3.2).

**Part 6.** For $0<\alpha\le\tfrac12$ one has $g_T\notin L^2$ because
$\int_0^T(T-s)^{2\alpha-2}ds=+\infty$. Let $\chi_\varepsilon\in C_c^\infty([0,T))$ satisfy $0\le\chi_\varepsilon\le1$, $\chi_\varepsilon=1$ on $[0,T-2\varepsilon]$ and $\chi_\varepsilon=0$ near $T$, and put $g_\varepsilon=\chi_\varepsilon g_T$, $N_\varepsilon=\langle g_T,g_\varepsilon\rangle$, $D_\varepsilon=\|g_\varepsilon\|_2^2$. By monotone convergence $N_\varepsilon\to\|g_T\|_2^2=+\infty$, and $D_\varepsilon\le N_\varepsilon$ because $\chi_\varepsilon^2\le\chi_\varepsilon$. Define
\[
f_\varepsilon:=\frac{Q\,g_\varepsilon}{N_\varepsilon}.
\]
Then $\langle g_T,f_\varepsilon\rangle=Q$ and
\[
\|f_\varepsilon\|_2^2=\frac{Q^2D_\varepsilon}{N_\varepsilon^2}
\le\frac{Q^2}{N_\varepsilon}\longrightarrow0.
\]
Moreover, by the Schur bound (2.5),
\[
\|q_\varepsilon\|_2^2
=\|I_{0+}^{\alpha}f_\varepsilon\|_2^2
\le\frac{T^{2\alpha}}{\Gamma(\alpha+1)^2}\|f_\varepsilon\|_2^2
\longrightarrow0.
\]
Thus $E_\gamma[f_\varepsilon]=\kappa\|f_\varepsilon\|_2^2+\lambda\|q_\varepsilon\|_2^2\to0$. Since $E_\gamma[f]>0$ for $f\ne0$ and the constraint forces $f\ne0$, the infimum $0$ is not attained. If a weak stationary point $f\in L^2$ existed, it would satisfy $Mf=cg_T$ for some multiplier $c\in\mathbb R$; the left side lies in $L^2$ and $g_T\notin L^2$, so $c=0$, hence $f=0$ and $Q=0$, contradiction.

**Part 7.** At $\alpha=1$, $D_{T-}^1D_{0+}^1=-d^2/dt^2$, $Q_1(q)=\int_0^T(q')^2dt$, and (4.5) becomes
\[
-\kappa q''+\lambda q=0
\quad\Longleftrightarrow\quad
q''=\frac{\lambda}{\kappa}q=\omega^2q,
\qquad q(0)=0,\quad q(T)=Q.
\]
The unique solution is $q(t)=Q\sinh(\omega t)/\sinh(\omega T)$. A direct integration gives
\[
\int_0^T(q'^2+\omega^2q^2)\,dt
=\frac{Q^2\omega^2}{\sinh^2(\omega T)}
\int_0^T\cosh(2\omega t)\,dt
=Q^2\omega\coth(\omega T),
\]
so $S=-\kappa Q^2\omega\coth(\omega T)$, i.e. (4.11). Comparing with (4.6) yields
$\langle g_T,(\kappa I+\lambda K_1)^{-1}g_T\rangle=\tanh(\omega T)/(\kappa\omega)$,
which is (4.12). At $\gamma=0$, (4.6) becomes $
-\kappa Q^2/\|g_T\|_2^2$, and (2.1) gives the archived dust value. $\square$

---

## 5. Verification

The deterministic script `verify.py` (run with Python 3; numpy, scipy, sympy, mpmath) performs 63 checks and its saved output is `verification_output.txt`, ending in `ALL CHECKS PASSED`.

It verifies:

1. the symbolic Beta identity behind Lemma 1(2)–(3), the parameter identity (1.10), the classical $\alpha=1$ saddle and action (4.11), and the $\alpha=1$ trace identity $T^2/6$;
2. the high-precision special values $J_0(1)=\tfrac13$, $J_0(\tfrac12)=8\log2$, and positivity of the trace bracket for $\alpha=0.75,0.9$;
3. a conforming Galerkin discretization of the Dirichlet form using $\psi_m(t)=t^{m+\alpha}(1-t)$ on $[0,1]$: symmetry and positivity of mass/stiffness matrices, monotone convergence of the eigenvalues as the Galerkin dimension increases from $8$ to $10$, positive and increasing eigenvalues, the two-sided bounds (3.11), the all-$n$ lower bound (3.10), and the exact trace identity (3.7) with partial sums plus the classical $n^{-2\alpha}$ tail agreeing with the closed form to better than $5\%$ for $\alpha=0.6,0.75,0.9$;
4. Ritz approximations of the eigenvalues $\kappa_n$ of $K$ in the monomial basis $t^j$ (whose Gram and $K$-matrix entries are exact Beta/Gamma formulas) and the Cauchy interlacing inequalities (3.5);
5. two independent discretizations of the saddle (the conforming $q$-basis with $q(0)=0,q(1)=1$, and the $f$-basis $t^j$ with high-precision mpmath): positive energy, positive weak Hessian, machine-zero weak residual, agreement between the two independent bases for the resolvent/action formula, recovery of the archived $\gamma=0$ dust energy, and monotone increase of the energy with $\gamma$;
6. the sharp $\alpha\le\tfrac12$ spike sequence: $N_\varepsilon\to\infty$ and $\|f_\varepsilon\|_2^2\to0$ for $\alpha=0.4$ and $\alpha=0.5$.

Representative values from `verification_output.txt`:

- $\lambda_1^{(10)}(0.9)=7.053966$, bracketed by
  $1.644433\le\lambda_1\le7.164926$; exact trace RHS $0.257438$, partial sum $0.229863$ plus tail $0.024258$;
- $\lambda_1^{(10)}(0.75)=4.203436$, bracketed by $1.126235\le\lambda_1\le4.503838$; exact trace RHS $0.546361$, partial sum $0.424020$;
- $\lambda_1^{(10)}(0.6)=2.527242$, bracketed by $0.532246\le\lambda_1\le2.990118$; exact trace RHS $1.649447$;
- interlacing at $\alpha=0.9$: $\kappa_1=0.45668\ge\nu_1=0.14176\ge\kappa_2=0.06124$, $\kappa_2=0.06124\ge\nu_2=0.03845\ge\kappa_3=0.02450$, etc.;
- saddle energy at $\alpha=0.9$, $T=\kappa=Q=1$: $E=0.913822$ ($\gamma=0$, exact $0.913574$), $1.206907$ ($\gamma=1$), $2.749206$ ($\gamma=10$); two independent bases agree within $0.25\%$.

---

## 6. Scope, limitations, and what is not claimed

- The result concerns the gauge-fixed ($N=1$) Lorentzian minisuperspace action of the archived Part IV report. No Euclidean de Sitter instanton, no full lapse-varying fractional constraint, and no generally covariant action are constructed here.
- For $\Lambda>0$ the fixed-endpoint saddle is unique and is a strict maximum of the Lorentzian action; we do not claim that its profile $q_{\gamma,Q}$ is pointwise positive for all $\gamma>0$ (the classical $\alpha=1$ profile is positive, but for smaller $\alpha$ large $\gamma$ the finite Galerkin profiles can change sign; this is left as an open point).
- The spectral theorem is stated for $\tfrac12<\alpha<1$, the range in which the endpoint trace is continuous in $L^2$ and the archived finite-action class is defined. The behavior at $\alpha=\tfrac12$ is included only as the sharp non-attainment statement (4.10).
- The exact trace identity (3.7) is an identity for the spectrum of the Dirichlet two-sided operator; it is not a heat-kernel or determinant formula.
- The Widom asymptotic (3.14) is a quoted classical corollary, not used in the self-contained proof.
- No literature-priority claim is made. All classical and archived inputs are separated in `sources.md`.
