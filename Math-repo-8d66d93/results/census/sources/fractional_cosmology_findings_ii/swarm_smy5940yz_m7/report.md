# The fractional $\Lambda>0$ minisuperspace problem at orders $1<\alpha\le 2$: two-sided Sturm--Liouville spectrum, de Sitter saddle, and the sharp derivative-trace threshold $\alpha=\tfrac32$

**Member:** m7 (swarm `smy5940yz`)  
**Direction:** `d8` (fractional minisuperspace / Wheeler--DeWitt, spectral properties of the fractional de Sitter saddle)  
**Status:** one self-contained theorem package extending the archived $\tfrac12<\alpha<1$ spectral and saddle results of `smy54b9w9/m1` to the range $1<\alpha\le2$ in the same class $X_\alpha=I_{0+}^\alpha(L^2(0,T))$, together with the new sharp derivative-trace threshold at $\alpha=\tfrac32$ and the exact fourth-order spectrum at $\alpha=2$. No literature-priority claim is made.

---

## 0. Result and relation to archived work

The archived Volume I Part IV (`results/fractional_general_relativity_findings.tex`, section `p4:open-points`, item 3; report `smy3iinmw/m6`) introduced the gauge-fixed fractional $\Lambda>0$ minisuperspace action and proved the dust ($\Lambda=0$) results for $0<\alpha<1$, explicitly leaving orders $\alpha\in(1,2)$ and higher outside its proofs. The accepted report `smy54b9w9/m1` then solved the $\Lambda>0$ fractional Euler problem for $\tfrac12<\alpha<1$: it proved the two-sided fractional Sturm--Liouville spectral theorem, the exact trace identity, explicit two-sided bounds on $\lambda_1$, and existence/uniqueness of the fixed-endpoint de Sitter saddle. Its scope section states explicitly that the spectral theorem is proved for $\tfrac12<\alpha<1$. The positivity result `smy57uud3/m8` also concerns the range $\tfrac12<\alpha<1$. The local two-sheeted Wheeler--DeWitt analysis `smy57rzgn/m5` explicitly leaves a nonlocal Caputo quantization as a separate problem; it is not treated here.

This report settles the first part of opened order range: it extends the spectral theorem and the de Sitter saddle theorem to

$$
1<\alpha\le 2
$$

in the *same* admissible class $X_\alpha:=I_{0+}^\alpha(L^2(0,T))$ used by the archive. The proof is self-contained. The range $1<\alpha\le2$ has genuinely new boundary phenomena which do not occur for $\tfrac12<\alpha<1$:

1. **Sharp derivative-trace threshold at $\alpha=\tfrac32$.** On $(X_\alpha,Q_\alpha)$ the endpoint value $q(T)$ is always a bounded linear functional for $\alpha>\tfrac12$, but the endpoint derivative $q'(T)$ is a bounded linear functional if and only if $\alpha>\tfrac32$. For $1<\alpha\le\tfrac32$ we exhibit an explicit normalized sequence in $L^2$ with unbounded $q'(T)$. Correspondingly, for $\alpha>\tfrac32$ every $q\in X_\alpha$ is $C^1$ with $q'(0)=0$, whereas for $1<\alpha<\tfrac32$ the function $q(t)=t$ belongs to $X_\alpha$ and has $q'(0)=1$.
2. **Riemann--Liouville versus Caputo at $\alpha>1$.** In the class $X_\alpha$ the derivative obtained by inverting $I_{0+}^\alpha$ is the Riemann--Liouville derivative $D_{0+}^\alpha=(d/dt)^2I_{0+}^{2-\alpha}$. For smooth $q$ with $q(0)=0$,
   $$
   D_{0+}^\alpha q=I_{0+}^{2-\alpha}q''+\frac{q'(0)}{\Gamma(2-\alpha)}t^{1-\alpha};
   $$
   it coincides with the standard Caputo derivative $I_{0+}^{2-\alpha}q''$ precisely on the subclass $q'(0)=0$, which is automatic on $X_\alpha$ only for $\alpha>\tfrac32$. This explains why the $X_\alpha$-formulation is the natural continuation of the archived class and why $\alpha=\tfrac32$ is a sharp boundary.
3. **Exact fourth-order spectrum at $\alpha=2$.** $X_2=\{q\in H^2(0,T):q(0)=q'(0)=0\}$, $Q_2(q)=\int_0^T(q'')^2dt$, and the Dirichlet eigenvalues are
   $$
   \lambda_n=\frac{\mu_n^4}{T^4},\qquad \tan\mu_n=\tanh\mu_n,\qquad \mu_n\in(n\pi,n\pi+\tfrac{\pi}{2})\quad(n\ge1),
   $$
   each root simple. The exact trace identity specializes to the new identity
   $$
   \sum_{n=1}^\infty\frac{1}{\mu_n^4}=\frac{1}{210}.
   $$
   The explicit bounds $12\le\mu_1^4\le420$ hold and $12\le\lambda_1T^4\le420$.

For $\alpha\in(1,2]$ the spectral theorem has exactly the same form as in the archive; the new content is the order range, the sharp $\alpha=\tfrac32$ trace threshold, the Riemann--Liouville/Caputo compatibility statement, and the exact $\alpha=2$ fourth-order spectral problem and identity. We do **not** reprove or claim the archived range $\tfrac12<\alpha<1$; its results are quoted as inputs. We also do not claim pointwise positivity of the saddle profile for $\alpha>1$ (the Kato/Markov argument of `smy57uud3/m8` is specific to $\tfrac12<\alpha<1$ and $D_{0+}^\alpha=I_{0+}^{1-\alpha}q'$).

---

## 1. Definitions and elementary identities

Fix $T>0$ and $1<\alpha\le2$. For $f\in L^1(0,T)$ define the Riemann--Liouville integrals

$$
(I_{0+}^{\beta}f)(t):=\frac{1}{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}f(s)\,ds,
\qquad
(I_{T-}^{\beta}f)(t):=\frac{1}{\Gamma(\beta)}\int_t^T(s-t)^{\beta-1}f(s)\,ds
$$

for $\beta>0$. Following the archived class, define

$$
X_\alpha:=I_{0+}^{\alpha}(L^2(0,T)),
\qquad
Q_\alpha(q):=\|f\|_{L^2}^2
\quad\text{if }q=I_{0+}^{\alpha}f.
\tag{1.1}
$$

We write $D_{0+}^{\alpha}f:= (d/dt)^2 I_{0+}^{2-\alpha}f$ and $D_{T-}^{\alpha}f:=(-d/dt)^2 I_{T-}^{2-\alpha}f$ for the left and right Riemann--Liouville derivatives of order $\alpha\in(1,2]$ (for $\alpha=2$, $I^0$ is the identity and both operators are $\pm d^2/dt^2$ with the sign $(-1)^2=+1$ on the right). If $q=I_{0+}^{\alpha}f$, $f\in L^2$, then

$$
D_{0+}^{\alpha}q=f\quad\text{in }L^2(0,T),
\tag{1.2}
$$

because $I_{0+}^{2-\alpha}q=I_{0+}^{2-\alpha}I_{0+}^{\alpha}f=I_{0+}^{2}f$ and $(I_{0+}^{2}f)''=f$ a.e. Thus $Q_\alpha(q)=\|D_{0+}^{\alpha}q\|_2^2$ is the natural continuation of the archived Caputo form. Likewise $D_{T-}^{\alpha}I_{T-}^{\alpha}f=f$.

Put

$$
g_T(s):=\frac{(T-s)^{\alpha-1}}{\Gamma(\alpha)},
\qquad
H:=\{f\in L^2(0,T):\langle g_T,f\rangle=0\},
\qquad
X_{\alpha,0}:=I_{0+}^{\alpha}(H).
\tag{1.3}
$$

Then $X_\alpha$ is a real Hilbert space with inner product $Q_\alpha(q,v)=\langle D_{0+}^{\alpha}q,D_{0+}^{\alpha}v\rangle$; it is isometrically identified with $L^2(0,T)$ via $f\mapsto I_{0+}^{\alpha}f$. The closed subspace $X_{\alpha,0}$ is the set of $q\in X_\alpha$ with $q(T)=0$.

### Lemma 1 (elementary identities for $1<\alpha\le2$)

Let $1<\alpha\le2$ and $T>0$. Then:

1. $g_T\in L^2(0,T)$ and
   $$
   \|g_T\|_2^2=\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2}.
   \tag{1.4}
   $$
   For every $f\in L^2$, $q=I_{0+}^{\alpha}f$ is continuous on $[0,T]$, $q(0)=0$, and
   $$
   q(T)=\langle g_T,f\rangle,
   \qquad
   |q(t)|\le \frac{\|f\|_2\,t^{\alpha-1/2}}{\Gamma(\alpha)\sqrt{2\alpha-1}}\quad(0\le t\le T).
   \tag{1.5}
   $$
2. $I_{0+}^{\alpha}:L^2(0,T)\to L^2(0,T)$ is Hilbert--Schmidt, $(I_{0+}^{\alpha})^*=I_{T-}^{\alpha}$,
   $$
   \|I_{0+}^{\alpha}\|_{\mathrm{HS}}^2
   =\operatorname{tr}K
   =\frac{T^{2\alpha}}{2\alpha(2\alpha-1)\Gamma(\alpha)^2},
   \qquad
   K:=I_{T-}^{\alpha}I_{0+}^{\alpha},
   \tag{1.6}
   $$
   and $K$ is positive, self-adjoint and trace class.
3. The Schur test gives
   $$
   \|I_{0+}^{\alpha}\|_{L^2\to L^2}\le\frac{T^\alpha}{\Gamma(\alpha+1)}.
   \tag{1.7}
   $$
4. For $0<t<T$,
   $$
   I_{T-}^{2-\alpha}g_T(t)=T-t,
   \qquad
   D_{T-}^{\alpha}g_T(t)=0.
   \tag{1.8}
   $$
5. $q'=I_{0+}^{\alpha-1}f$ in the distributional sense; both sides lie in $L^1(0,T)$.
6. $C_c^\infty(0,T)\subset X_{\alpha,0}$, and $X_{\alpha,0}$ is dense in $L^2(0,T)$.

### Proof

(1) The norm computation
$\int_0^T(T-s)^{2\alpha-2}ds=T^{2\alpha-1}/(2\alpha-1)$ is finite because $2\alpha-2>-1$. The pointwise bound follows from Cauchy--Schwarz:
$$
|I_{0+}^{\alpha}f(t)|\le\frac{\|f\|_2}{\Gamma(\alpha)}
\left(\int_0^t(t-s)^{2\alpha-2}ds\right)^{1/2}
=\frac{\|f\|_2\,t^{\alpha-1/2}}{\Gamma(\alpha)\sqrt{2\alpha-1}}.
$$
For continuity, take $f_n\in C_c^\infty(0,T)$ with $f_n\to f$ in $L^2$. Each $I_{0+}^{\alpha}f_n$ is continuous, and the displayed bound gives
$\|I_{0+}^{\alpha}(f-f_n)\|_\infty\le C_T\|f-f_n\|_2\to0$, so the uniform limit $q$ is continuous. Taking $t=T$ along $f_n$ and using L² convergence gives $q(T)=\langle g_T,f\rangle$. Also $q(0)=0$ from the bound.

(2) The Hilbert--Schmidt norm is
$$
\int_0^T\!\!\!\int_0^t\frac{(t-s)^{2\alpha-2}}{\Gamma(\alpha)^2}\,ds\,dt
=\frac{1}{\Gamma(\alpha)^2}\int_0^T\frac{t^{2\alpha-1}}{2\alpha-1}\,dt
=\frac{T^{2\alpha}}{2\alpha(2\alpha-1)\Gamma(\alpha)^2}.
$$
Fubini gives $(I_{0+}^{\alpha})^*=I_{T-}^{\alpha}$. Hence $K=I_{T-}^{\alpha}I_{0+}^{\alpha}\ge0$ is self-adjoint and trace class with trace equal to the Hilbert--Schmidt norm squared.

(3) The kernel $k(t,s)=(t-s)^{\alpha-1}\mathbf 1_{s<t}/\Gamma(\alpha)$ is nonnegative and

$$
\sup_{0\le t\le T}\int_0^Tk(t,s)\,ds
=\sup_{0\le s\le T}\int_0^Tk(t,s)\,dt
=\frac{T^\alpha}{\Gamma(\alpha+1)},
$$

so Schur's test gives (1.7).

(4) For $0<\alpha\le2$, substitute $s=t+(T-t)u$:
$$
I_{T-}^{2-\alpha}g_T(t)
=\frac{1}{\Gamma(2-\alpha)\Gamma(\alpha)}
\int_t^T(s-t)^{1-\alpha}(T-s)^{\alpha-1}ds
=\frac{T-t}{\Gamma(2-\alpha)\Gamma(\alpha)}
\int_0^1u^{1-\alpha}(1-u)^{\alpha-1}du.
$$
The Beta integral equals $\Gamma(2-\alpha)\Gamma(\alpha)/\Gamma(2)=\Gamma(2-\alpha)\Gamma(\alpha)$, hence
$I_{T-}^{2-\alpha}g_T(t)=T-t$; applying $(-d/dt)^2$ gives (1.8). (At $\alpha=2$, $I_{T-}^0g_T=g_T=T-t$ and the same conclusion holds.)

(5) Put $\beta:=\alpha-1\in(0,1)$ and $g:=I_{0+}^{\beta}f$. By Tonelli's theorem,
$$
\int_0^T|g(t)|\,dt
\le\frac{1}{\Gamma(\beta)}\int_0^T|f(s)|\int_s^T(t-s)^{\beta-1}dt\,ds
=\frac{1}{\beta\Gamma(\beta)}\int_0^T|f(s)|(T-s)^\beta ds
\le C_\beta\|f\|_2<\infty,
$$
because $(T-s)^\beta\in L^2(0,T)$. Hence $g\in L^1(0,T)$, and $q=I_{0+}^{\alpha}f=I_{0+}^{1}g$ by the semigroup property. The fundamental theorem of calculus for $L^1$ functions gives $q'=g=I_{0+}^{\alpha-1}f$ distributionally.

(6) If $\varphi\in C_c^\infty(0,T)$, then $D_{0+}^{\alpha}\varphi=(I_{0+}^{2-\alpha}\varphi)''\in L^2$ and the Riemann--Liouville inversion theorem with zero initial traces gives $I_{0+}^{\alpha}D_{0+}^{\alpha}\varphi=\varphi$; also $\varphi(T)=0$, hence $\varphi\in X_{\alpha,0}$. Since $C_c^\infty(0,T)$ is dense in $L^2$, so is $X_{\alpha,0}$. $\square$

### Lemma 2 (Riemann--Liouville versus Caputo)

Let $1<\alpha\le2$ and let $q\in C^2([0,T])$ with $q(0)=0$. Then on $(0,T)$

$$
D_{0+}^{\alpha}q(t)=I_{0+}^{2-\alpha}q''(t)+\frac{q'(0)}{\Gamma(2-\alpha)}\,t^{1-\alpha}.
\tag{1.9}
$$

In particular $D_{0+}^{\alpha}q=I_{0+}^{2-\alpha}q''$ if and only if $q'(0)=0$. If $q\in X_\alpha$, then for $\alpha>\tfrac32$ one has $q\in C^1([0,T])$ and $q'(0)=0$; for $1<\alpha<\tfrac32$ the function $q(t)=t$ belongs to $X_\alpha$ and has $q'(0)=1$.

### Proof

Since $q(0)=0$, write $q(s)=\int_0^s q'(r)\,dr$. Fubini gives
$$
I_{0+}^{2-\alpha}q(t)
=\frac{1}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}\int_0^s q'(r)\,dr\,ds
=\frac{1}{\Gamma(3-\alpha)}\int_0^t(t-r)^{2-\alpha}q'(r)\,dr
=I_{0+}^{3-\alpha}q'(t).
$$
Writing $q'(r)=q'(0)+\int_0^r q''(u)\,du$ yields (using $I_{0+}^{3-\alpha}I_{0+}^{1}=I_{0+}^{4-\alpha}$)
$$
I_{0+}^{2-\alpha}q(t)
=\frac{q'(0)}{\Gamma(4-\alpha)}t^{3-\alpha}+I_{0+}^{4-\alpha}q''(t).
$$
Differentiating twice and using $(I_{0+}^{4-\alpha}q'')''=I_{0+}^{2-\alpha}q''$ gives (1.9).

If $q=I_{0+}^{\alpha}f\in X_\alpha$ and $\alpha>\tfrac32$, then $q'=I_{0+}^{\alpha-1}f$ with $\alpha-1>\tfrac12$; the Cauchy--Schwarz bound used in Lemma 1(1) with exponent $\alpha-1$ gives $q'\in C([0,T])$ and $|q'(t)|\le C\|f\|_2t^{\alpha-3/2}\to0$ as $t\to0$, so $q'(0)=0$. If $1<\alpha<\tfrac32$, set $f(s):=s^{1-\alpha}/\Gamma(2-\alpha)$; then
$\int_0^Tf^2ds=T^{3-2\alpha}/((3-2\alpha)\Gamma(2-\alpha)^2)<\infty$, so $f\in L^2$ and
$I_{0+}^{\alpha}f(t)=t$ by the Beta identity. $\square$

---

## 2. Theorem 1: two-sided fractional Sturm--Liouville spectrum for $1<\alpha\le2$

Consider the generalized Dirichlet eigenvalue problem

$$
Q_\alpha(q,v)=\lambda\int_0^Tq(t)v(t)\,dt
\qquad\text{for all }v\in X_{\alpha,0}.
\tag{2.1}
$$

Let $A:=P_HKP_H$ be the compression of $K$ to the closed hyperplane $H\subset L^2(0,T)$. Let
$\kappa_1\ge\kappa_2\ge\cdots>0$ be the eigenvalues of $K$ and
$\nu_1\ge\nu_2\ge\cdots>0$ those of $A$, each repeated according to multiplicity.

### Theorem 1

Let $1<\alpha\le2$ and $T>0$. Then:

1. **Discrete spectrum.** $A$ is compact, self-adjoint and positive definite, and $\nu_n\downarrow0$. Put $\lambda_n:=\nu_n^{-1}$. Then
   $$
   0<\lambda_1\le\lambda_2\le\cdots\longrightarrow+\infty,
   \tag{2.2}
   $$
   and there exist $q_n=I_{0+}^{\alpha}f_n\in X_{\alpha,0}$ with $Af_n=\nu_nf_n$, $\|f_n\|_2=1$, solving (2.1) with $\lambda=\lambda_n$. The functions $\{\sqrt{\lambda_n}\,q_n\}$ form an orthonormal basis of $L^2(0,T)$, and
   $$
   \lambda_n
   =\min_{\substack{V_n\subset X_{\alpha,0}\\ \dim V_n=n}}
     \max_{0\ne q\in V_n}\frac{Q_\alpha(q)}{\|q\|_2^2}.
   \tag{2.3}
   $$
2. **Cauchy interlacing.** For every $n\ge1$,
   $$
   \kappa_n\ge\nu_n\ge\kappa_{n+1},
   \qquad\text{equivalently}\qquad
   \frac1{\kappa_n}\le\lambda_n\le\frac1{\kappa_{n+1}}.
   \tag{2.4}
   $$
3. **Exact trace identity.** With
   $$
   J_0(\alpha):=\int_0^1\left[\int_0^u(u-v)^{\alpha-1}(1-v)^{\alpha-1}dv\right]^2du
   =\int_0^1\left[\frac{u^\alpha}{\alpha}\,{}_2F_1(1-\alpha,1;\alpha+1;u)\right]^2du,
   \tag{2.5}
   $$
   one has
   $$
   \boxed{\;
   \sum_{n=1}^{\infty}\frac1{\lambda_n}
   =\frac{T^{2\alpha}}{\Gamma(\alpha)^2}
   \left[\frac{1}{2\alpha(2\alpha-1)}-(2\alpha-1)J_0(\alpha)\right]
   =\operatorname{tr}K-\frac{\|I_{0+}^{\alpha}g_T\|_2^2}{\|g_T\|_2^2},
   \;}
   \tag{2.6}
   $$
   where $\|I_{0+}^{\alpha}g_T\|_2^2=T^{4\alpha-1}J_0(\alpha)/\Gamma(\alpha)^4$.
4. **Explicit bounds.** For every $n\ge1$,
   $$
   \lambda_n\ge\frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}\,n,
   \tag{2.7}
   $$
   and, in particular,
   $$
   \boxed{\;
   \frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}
   \le\lambda_1\le
   \frac{\Gamma(\alpha+1)^2(\alpha^2-\alpha+1)(2\alpha+1)(2\alpha+2)(2\alpha+3)}
        {6\,T^{2\alpha}}.
   \;}
   \tag{2.8}
   $$
   Moreover $J_0(\alpha)<1/[2\alpha(2\alpha-1)^2]$.
5. **Classical check at $\alpha=1$.** Formula (2.6) reduces to $\sum_nT^2/(n^2\pi^2)=T^2/6$ because $J_0(1)=1/3$; (2.8) becomes $2/T^2\le\pi^2/T^2\le10/T^2$.

### Proof

**Step 1: compact formulation.** Since $X_\alpha$ is isometrically identified with $L^2$ by $Uf:=I_{0+}^{\alpha}f$, the subspace $X_{\alpha,0}$ is identified with the closed hyperplane $H$. For $f,h\in H$,

$$
Q_\alpha(Uf,Uh)=\langle f,h\rangle,
\qquad
\int_0^T(Uf)(Uh)\,dt=\langle f,Kh\rangle.
$$

Hence (2.1) for $q=Uf$ and all $v=Uh$, $h\in H$, is equivalent to

$$
\langle f,h\rangle=\lambda\langle Ah,f\rangle\quad\forall h\in H,
$$

i.e. $Af=\lambda^{-1}f$. By Lemma 1(2), $K$ is trace class, hence $A=P_HKP_H$ is compact, self-adjoint and trace class. It is positive definite: if $\langle f,Kf\rangle=\|I_{0+}^{\alpha}f\|_2^2=0$, then $I_{0+}^{\alpha}f=0$ and applying $D_{0+}^{\alpha}$ gives $f=0$. The Hilbert--Schmidt theorem therefore yields an orthonormal basis $\{f_n\}$ of $H$ and positive eigenvalues $\nu_n\downarrow0$ with $Af_n=\nu_nf_n$; setting $\lambda_n=\nu_n^{-1}$ and $q_n=Uf_n$ gives (2.2), (2.1), and the min--max characterization (2.3).

**Step 2: completeness.** For $f_n,f_m$ orthonormal in $L^2$,

$$
\langle q_n,q_m\rangle_{L^2}
=\langle I_{0+}^{\alpha}f_n,I_{0+}^{\alpha}f_m\rangle
=\langle f_n,Kf_m\rangle
=\langle f_n,Af_m\rangle=\nu_m\delta_{nm}.
$$

Thus $q_n\perp q_m$ for $n\ne m$, $\|q_n\|_2^2=\nu_n=\lambda_n^{-1}$, and the span of the $q_n$ is dense in $X_{\alpha,0}$ in the $Q_\alpha$-norm. By the bound (1.7), convergence in $Q_\alpha$-norm implies $L^2$-convergence. By Lemma 1(6), $X_{\alpha,0}$ is dense in $L^2$. Hence $\{\sqrt{\lambda_n}q_n\}$ is orthonormal and complete in $L^2$.

**Step 3: interlacing.** Since $H$ has codimension one in $L^2$, the min--max characterization under a codimension-one compression gives
$\kappa_1\ge\nu_1\ge\kappa_2\ge\nu_2\ge\cdots$, i.e. (2.4). (This is the same standard argument as in the archive: compare the extremal values over $n$-dimensional subspaces of $H$ and of $L^2=H\oplus\mathbb Cg_T$.)

**Step 4: trace identity.** Since $A$ is trace class,
$$
\operatorname{tr}A
=\operatorname{tr}(P_HKP_H)
=\operatorname{tr}K-\langle e,Ke\rangle,
\qquad e:=\frac{g_T}{\|g_T\|_2}.
$$

As $\operatorname{tr}A=\sum_n\nu_n=\sum_n\lambda_n^{-1}$ and
$\langle e,Ke\rangle=\|I_{0+}^{\alpha}g_T\|_2^2/\|g_T\|_2^2$, we get the second equality in (2.6). For $t=Tu$ and $s=Tuv$,
$$
(I_{0+}^{\alpha}g_T)(Tu)
=\frac{T^{2\alpha-1}}{\Gamma(\alpha)^2}\int_0^u(u-v)^{\alpha-1}(1-v)^{\alpha-1}dv,
$$
hence $\|I_{0+}^{\alpha}g_T\|_2^2=T^{4\alpha-1}J_0(\alpha)/\Gamma(\alpha)^4$. Combining with (1.4) and (1.6) yields the first equality in (2.6). The hypergeometric expression in (2.5) is Euler's integral formula
$\int_0^1(1-v)^{\alpha-1}(1-uv)^{\alpha-1}dv=\frac1\alpha\,{}_2F_1(1-\alpha,1;\alpha+1;u)$ after the substitution $v=uw$ and $w\mapsto1-v$.

**Step 5: bounds.** From (2.3) and (1.6),
$\lambda_1\ge\|I_{0+}^{\alpha}\|_{\mathrm{HS}}^{-2}
=2\alpha(2\alpha-1)\Gamma(\alpha)^2/T^{2\alpha}$.
For all $n$, interlacing gives $\nu_n\le\kappa_n$, and positivity plus the trace bound gives
$n\kappa_n\le\sum_{j=1}^n\kappa_j\le\operatorname{tr}K$, hence
$$
\lambda_n=\frac1{\nu_n}\ge\frac1{\kappa_n}\ge\frac n{\operatorname{tr}K}
=\frac{2\alpha(2\alpha-1)\Gamma(\alpha)^2}{T^{2\alpha}}\,n.
$$
For the upper bound on $\lambda_1$, take the trial function
$q(t)=t^\alpha(T-t)=Tt^\alpha-t^{\alpha+1}\in X_{\alpha,0}$. By the Riemann--Liouville power rule,
$$
D_{0+}^{\alpha}q(t)
=T\Gamma(\alpha+1)-\Gamma(\alpha+2)t
=\Gamma(\alpha+1)\bigl[T-(\alpha+1)t\bigr].
$$
Therefore
$$
\|D_{0+}^{\alpha}q\|_2^2
=T^3\Gamma(\alpha+1)^2\frac{\alpha^2-\alpha+1}{3},
\qquad
\|q\|_2^2
=T^{2\alpha+3}\frac{2}{(2\alpha+1)(2\alpha+2)(2\alpha+3)}.
$$
The Rayleigh quotient gives the upper bound in (2.8). Since $\sum_n\lambda_n^{-1}>0$, the bracket in (2.6) is strictly positive, which is $J_0(\alpha)<1/[2\alpha(2\alpha-1)^2]$. $\square$

**Remark 2.1.** The proof is uniform in $\alpha>1/2$; we state it for $1<\alpha\le2$ because the archived report already proves the case $\tfrac12<\alpha<1$, which is not claimed here as new.

---

## 3. Theorem 2: the fractional de Sitter saddle for $1<\alpha\le2$

Let $\kappa>0$, $\lambda>0$, $\gamma:=\lambda/\kappa>0$, and $Q\ne0$. Following the archived notation put

$$
E_\gamma[f]:=\kappa\|f\|_2^2+\lambda\|I_{0+}^{\alpha}f\|_2^2
=\langle f,(\kappa I+\lambda K)f\rangle,
\qquad
S_{\alpha,\mu,\Lambda}[q]:=-E_\gamma[f]\quad(q=I_{0+}^{\alpha}f).
\tag{3.1}
$$

### Theorem 2

Let $1<\alpha\le2$, $T>0$, $\kappa,\lambda>0$ and $Q\ne0$. Then:

1. **Existence, uniqueness, exact profile.** The affine problem
   $$
   \min\bigl\{E_\gamma[f]:f\in L^2(0,T),\ \langle g_T,f\rangle=Q\bigr\}
   \tag{3.2}
   $$
   has a unique minimizer
   $$
   \boxed{\;
   f_{\gamma,Q}
   =\frac{Q\,(\kappa I+\lambda K)^{-1}g_T}
          {\langle g_T,(\kappa I+\lambda K)^{-1}g_T\rangle},
   \qquad
   q_{\gamma,Q}:=I_{0+}^{\alpha}f_{\gamma,Q}.
   \;}
   \tag{3.3}
   $$
   The profile $q_{\gamma,Q}\in X_\alpha$ is the unique stationary point of $S_{\alpha,\mu,\Lambda}$ on $q(0)=0$, $q(T)=Q$; it satisfies the weak Euler equation
   $$
   \kappa Q_\alpha(q_{\gamma,Q},v)+\lambda\int_0^Tq_{\gamma,Q}v\,dt=0
   \qquad\forall v\in X_{\alpha,0},
   \tag{3.4}
   $$
   and distributionally on $(0,T)$
   $$
   \kappa D_{T-}^{\alpha}D_{0+}^{\alpha}q_{\gamma,Q}+\lambda q_{\gamma,Q}=0,
   \qquad q_{\gamma,Q}(0)=0,\quad q_{\gamma,Q}(T)=Q.
   \tag{3.5}
   $$
2. **Exact action and monotonicity.** The extremal action is
   $$
   \boxed{\;
   S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}]
   =-\frac{Q^2}{\langle g_T,(\kappa I+\lambda K)^{-1}g_T\rangle}.
   \;}
   \tag{3.6}
   $$
   At fixed $\kappa,Q$, the positive energy $E_\gamma[f_{\gamma,Q}]$ is strictly increasing in $\lambda>0$ and tends to $+\infty$ as $\lambda\to+\infty$.
3. **Strict maximum and nondegeneracy.** Every tangent variation $h\in H$ satisfies
   $$
   \left.\frac{d^2}{dt^2}\right|_{t=0}
   S_{\alpha,\mu,\Lambda}[q_{\gamma,Q}+t\,I_{0+}^{\alpha}h]
   =-2\langle h,(\kappa I+\lambda K)h\rangle
   \le-2\kappa\|h\|_2^2<0.
   \tag{3.7}
   $$
   Thus the de Sitter saddle is a strict, nondegenerate maximum of the Lorentzian action.
4. **No nontrivial zero-endpoint mode.** If $q\in X_{\alpha,0}$ satisfies (3.4) with $Q=0$, then $q=0$. The shifted Dirichlet spectrum is $\{\kappa\lambda_n+\lambda:n\ge1\}\subset(0,\infty)$.
5. **Classical $\alpha=1$ and $\alpha=2$ limits.** At $\alpha=1$, (3.5) is $-\kappa q''+\lambda q=0$ with $q(0)=0$, $q(T)=Q$; at $\alpha=2$, (3.5) is $\kappa q''''+\lambda q=0$ with $q(0)=q'(0)=0$, $q(T)=Q$, and the natural condition $q''(T)=0$.

### Proof

**Part 1.** Clearly $E_\gamma[f]=\langle f,Mf\rangle$ with $M=\kappa I+\lambda K\ge\kappa I$, so $E_\gamma$ is strictly convex and coercive on $L^2$. On the affine hyperplane $\langle g_T,f\rangle=Q$, coercivity follows from $|Q|\le\|g_T\|_2\|f\|_2$. The Lagrange multiplier equation is $Mf=\mu g_T$; taking the scalar product with $M^{-1}g_T$ gives
$Q=\mu\langle g_T,M^{-1}g_T\rangle$, and since $M^{-1}\ge\kappa^{-1}I$ the denominator is positive. This yields (3.3). For $h\in H$, differentiating $E_\gamma[f_{\gamma,Q}+th]$ at $t=0$ gives
$2\langle Mf_{\gamma,Q},h\rangle=2\mu\langle g_T,h\rangle=0$, which is (3.4) after writing $Q_\alpha(q,v)=\langle f,h\rangle$ and $\int qv=\langle f,Kh\rangle$ for $v=I_{0+}^{\alpha}h$. From $Mf_{\gamma,Q}=\mu g_T$ in $L^2$, applying $D_{T-}^{\alpha}$ and using $D_{T-}^{\alpha}I_{T-}^{\alpha}=I$, $D_{T-}^{\alpha}g_T=0$ from (1.8) gives (3.5). The endpoint values follow from $q=I_{0+}^{\alpha}f$ and (1.5).

**Part 2.** At $f_{\gamma,Q}=sM^{-1}g_T$ with $s=Q/\langle g_T,M^{-1}g_T\rangle$,
$$
E_\gamma[f_{\gamma,Q}]
=s^2\langle M^{-1}g_T,MM^{-1}g_T\rangle
=\frac{Q^2}{\langle g_T,M^{-1}g_T\rangle},
$$
so $S=-E$ gives (3.6). For monotonicity, $D(\lambda):=\langle g_T,M^{-1}g_T\rangle$ satisfies
$D'(\lambda)=-\langle M^{-1}g_T,KM^{-1}g_T\rangle<0$ since $M^{-1}g_T\ne0$ and $K$ is positive definite, hence $E=Q^2/D$ is strictly increasing. As $\lambda\to\infty$, the spectral theorem for $K$ writes $D(\lambda)=\int_{[0,\infty)}(\kappa+\lambda\mu)^{-1}d\mu_g(\mu)$ with no atom at $\mu=0$ because $\ker K=\{0\}$; dominated convergence gives $D(\lambda)\to0$, hence $E\to\infty$.

**Part 3.** For $h\in H$, $f_{\gamma,Q}+th$ remains on the affine constraint hyperplane, and
$E_\gamma[f+th]=E_\gamma[f]+2t\langle Mf,h\rangle+t^2\langle Mh,h\rangle=E_\gamma[f]+t^2\langle Mh,h\rangle$; since $S=-E$ this gives (3.7) with $\langle Mh,h\rangle\ge\kappa\|h\|_2^2$.

**Part 4.** If $q=I_{0+}^{\alpha}f\in X_{\alpha,0}$ solves (3.4) with $Q=0$, test with $v=q$ (allowed since $q\in X_{\alpha,0}$):
$\kappa\|f\|_2^2+\lambda\|q\|_2^2=0$. Both terms are nonnegative and $\kappa>0$, so $f=0$ and $q=0$.

**Part 5.** At $\alpha=1$, $D_{T-}^1D_{0+}^1=-d^2/dt^2$; at $\alpha=2$, $D_{0+}^2=D_{T-}^2=d^2/dt^2$, so (3.5) is $\kappa q''''+\lambda q=0$. The boundary condition $q'(0)=0$ at $\alpha=2$ follows from Lemma 2; $q''(T)=0$ is the natural boundary condition from the integration-by-parts identity proved in Proposition 4 below. $\square$

---

## 4. Theorem 3: sharp boundary traces on $X_\alpha$

### Theorem 3

Let $1<\alpha\le2$ and $T>0$.

1. **Value trace.** The endpoint value $q(T)$ is a bounded linear functional on $(X_\alpha,Q_\alpha)$ for every $\alpha>\tfrac12$, with
   $$
   q(T)=\langle g_T,f\rangle,\qquad
   \|g_T\|_2^2=\frac{T^{2\alpha-1}}{(2\alpha-1)\Gamma(\alpha)^2}.
   $$
2. **Derivative trace for $\alpha>\tfrac32$.** If $\tfrac32<\alpha\le2$, then every $q=I_{0+}^{\alpha}f\in X_\alpha$ lies in $C^1([0,T])$,
   $$
   q'(t)=I_{0+}^{\alpha-1}f(t)
   =\frac{1}{\Gamma(\alpha-1)}\int_0^t(t-s)^{\alpha-2}f(s)\,ds,
   $$
   and
   $$
   q'(0)=0,
   \qquad
   q'(T)=\langle h_T,f\rangle,
   \qquad
   h_T(s):=\frac{(T-s)^{\alpha-2}}{\Gamma(\alpha-1)},
   \tag{4.1}
   $$
   with
   $$
   \|h_T\|_2^2=\frac{T^{2\alpha-3}}{(2\alpha-3)\Gamma(\alpha-1)^2},
   \qquad
   |q'(t)|\le\frac{\|f\|_2\,t^{\alpha-3/2}}{\Gamma(\alpha-1)\sqrt{2\alpha-3}}.
   \tag{4.2}
   $$
3. **Unbounded derivative trace for $1<\alpha\le\tfrac32$.** For every $1<\alpha\le\tfrac32$ the linear functional $f\mapsto(I_{0+}^{\alpha-1}f)(T)$ is unbounded on $L^2(0,T)$; equivalently, $q\mapsto q'(T)$ is unbounded on $(X_\alpha,Q_\alpha)$. Explicitly, put $\gamma:=2-\alpha\in[\tfrac12,1)$ and, for $0<\delta<T/2$,
   $$
   f_\delta(s):=c_\delta\,(T-s)^{-\gamma}\,
   \mathbf 1_{\{\delta<T-s<T/2\}}(s),
   \qquad
   c_\delta:=\left(\int_\delta^{T/2}u^{-2\gamma}du\right)^{-1/2}.
   \tag{4.3}
   $$
   Then $\|f_\delta\|_2=1$ and
   $$
   (I_{0+}^{\alpha-1}f_\delta)(T)
   =\frac{1}{\Gamma(\alpha-1)}
   \left(\int_\delta^{T/2}u^{-2\gamma}du\right)^{1/2}
   \longrightarrow+\infty
   \qquad(\delta\downarrow0).
   \tag{4.4}
   $$
4. **Vanishing slope at the origin.** For $\tfrac32<\alpha\le2$ one has $q'(0)=0$ for every $q\in X_\alpha$. For $1<\alpha<\tfrac32$ this fails: the function $q(t)=t$ belongs to $X_\alpha$ with $f(s)=s^{1-\alpha}/\Gamma(2-\alpha)\in L^2$ and $q'(0)=1$. At $\alpha=\tfrac32$, the function $q(t)=t$ is no longer in $X_{3/2}$ because $s^{-1/2}\notin L^2(0,T)$.

### Proof

Part 1 is Lemma 1(1). Part 4 was proved in Lemma 2.

For Part 2, since $q'=I_{0+}^{\alpha-1}f$ and $\alpha-1>\tfrac12$, the Cauchy--Schwarz bound gives
$$
|q'(t)|
\le\frac{\|f\|_2}{\Gamma(\alpha-1)}
\left(\int_0^t(t-s)^{2\alpha-4}ds\right)^{1/2}
=\frac{\|f\|_2\,t^{\alpha-3/2}}{\Gamma(\alpha-1)\sqrt{2\alpha-3}}.
$$
This proves $q'\in C([0,T])$, $q'(0)=0$, and at $t=T$ gives (4.1). The kernel $h_T(s)=(T-s)^{\alpha-2}/\Gamma(\alpha-1)$ lies in $L^2$ exactly when $2(\alpha-2)>-1$, i.e. $\alpha>\tfrac32$, and (4.2) follows by one power integral. At $\alpha=2$, $h_T\equiv1/\Gamma(1)=1$.

For Part 3, with $u=T-s$ we have $\alpha-2=-\gamma$, and
$$
(I_{0+}^{\alpha-1}f_\delta)(T)
=\frac{c_\delta}{\Gamma(\alpha-1)}\int_\delta^{T/2}u^{-2\gamma}du
=\frac{1}{\Gamma(\alpha-1)}\left(\int_\delta^{T/2}u^{-2\gamma}du\right)^{1/2}.
$$
If $\gamma>\tfrac12$ (i.e. $\alpha<\tfrac32$), then
$\int_\delta^{T/2}u^{-2\gamma}du=[(T/2)^{1-2\gamma}-\delta^{1-2\gamma}]/(2\gamma-1)\to\infty$.
If $\gamma=\tfrac12$ (i.e. $\alpha=\tfrac32$), the integral equals $\log(T/(2\delta))\to\infty$. In both cases (4.4) follows. Since $\|f_\delta\|_2=1$, the functional is unbounded. $\square$

**Remark 4.1 (why $\alpha=3/2$ is sharp).** For $\alpha>\tfrac32$ the kernel $h_T$ belongs to $L^2$ and $q'(T)$ is a bounded Riesz functional; for $\alpha\le\tfrac32$ it is not even in $L^2$ and (4.4) shows the failure is quantitative, not a technical artefact. This is the new boundary threshold absent in the archived range $\tfrac12<\alpha<1$.

---

## 5. Proposition 4: the fourth-order endpoint $\alpha=2$

### Proposition 4

Let $\alpha=2$. Then:

1. $X_2=\{q\in H^2(0,T):q(0)=q'(0)=0\}$ and
   $X_{2,0}=\{q\in H^2(0,T):q(0)=q'(0)=q(T)=0\}$; on this space $Q_2(q)=\int_0^T(q'')^2dt$.
2. The Dirichlet eigenvalue problem (2.1) is equivalent to
   $$
   q''''=\lambda q,\qquad q(0)=q'(0)=q(T)=0,\qquad q''(T)=0,
   \tag{5.1}
   $$
   and its eigenvalues are
   $$
   \lambda_n=\frac{\mu_n^4}{T^4},\qquad n\ge1,
   \tag{5.2}
   $$
   where $0<\mu_1<\mu_2<\cdots$ are the unique positive roots, one in each interval $(n\pi,n\pi+\tfrac{\pi}{2})$, of
   $$
   \tan\mu=\tanh\mu.
   \tag{5.3}
   $$
   Each root is simple.
3. The trace identity (2.6) at $\alpha=2$ gives the new identity
   $$
   \boxed{\;\sum_{n=1}^{\infty}\frac{1}{\mu_n^4}=\frac{1}{210}.\;}
   \tag{5.4}
   $$
   The bounds (2.8) give $12\le\mu_1^4\le420$.
4. At $\alpha=2$ the saddle equation (3.5) is the fourth-order BVP
   $$
   \kappa q''''+\lambda q=0,\qquad q(0)=q'(0)=0,\qquad q(T)=Q,\qquad q''(T)=0.
   \tag{5.5}
   $$

### Proof

(1) If $f\in L^2$ and $q=I_{0+}^2f(t)=\int_0^t(t-s)f(s)ds$, then $q(0)=0$, $q'(t)=\int_0^tf(s)ds$, $q'(0)=0$ and $q''=f\in L^2$. Conversely, if $q\in H^2$ and $q(0)=q'(0)=0$, Taylor's formula with integral remainder gives $q(t)=\int_0^t(t-s)q''(s)ds=I_{0+}^2q''$, so $q\in X_2$; adding $q(T)=0$ gives $X_{2,0}$.

(2) Since $Q_2(q)=\int_0^T(q'')^2dt$ is positive definite on $X_{2,0}$, every eigenvalue is $>0$. For $q,v\in X_{2,0}$, two integrations by parts give
$$
\int_0^Tq''v''dt
=\int_0^Tq''''v\,dt+q''(T)v'(T),
\tag{5.6}
$$
because $v(0)=v'(0)=v(T)=0$. Thus a weak solution of (5.1) is a function $q\in X_{2,0}$ with $q''''=\lambda q$ distributionally; since $q''\in L^2$ and $q''''=\lambda q\in L^2$, one has $q\in H^4$ and (5.6) with arbitrary $v'(T)$ gives $q''(T)=0$. Conversely, an eigenfunction of (5.1) satisfies the weak equation by (5.6). For $\lambda>0$ put $\mu=T\lambda^{1/4}>0$ and write
$$
q(t)=A\cosh(\mu t/T)+B\sinh(\mu t/T)+C\cos(\mu t/T)+D\sin(\mu t/T).
$$
The conditions at $t=0$ give $C=-A$, $D=-B$. The conditions $q(T)=0$ and $q''(T)=0$ give
$$
A(\cosh\mu-\cos\mu)+B(\sinh\mu-\sin\mu)=0,
$$
$$
A(\cosh\mu+\cos\mu)+B(\sinh\mu+\sin\mu)=0.
$$
The determinant is
$$
(\cosh\mu-\cos\mu)(\sinh\mu+\sin\mu)
-(\sinh\mu-\sin\mu)(\cosh\mu+\cos\mu)
=2(\cosh\mu\sin\mu-\sinh\mu\cos\mu),
$$
so a nontrivial solution exists iff $\tan\mu=\tanh\mu$. On each interval $(n\pi,n\pi+\tfrac{\pi}{2})$, $n\ge1$, the function
$$
h(\mu):=\tan\mu-\tanh\mu
$$
satisfies $h(n\pi)=-\tanh(n\pi)<0$, $h(\mu)\to+\infty$ as $\mu\uparrow n\pi+\tfrac{\pi}{2}$, and
$$
h'(\mu)=1+\tan^2\mu-\operatorname{sech}^2\mu
=\tan^2\mu+\tanh^2\mu>0,
$$
so there is exactly one root, and it is simple. These roots exhaust the spectrum because (5.1) has no other solution. This proves (5.2)--(5.3).

(3) At $\alpha=2$,
$$
J_0(2)=\int_0^1\left(\int_0^u(u-v)(1-v)dv\right)^2du
=\int_0^1\left(\frac{u^2}{2}-\frac{u^3}{6}\right)^2du
=\frac{1}{20}-\frac{1}{36}+\frac{1}{252}=\frac{11}{420}.
$$
The bracket in (2.6) is
$$
\frac{1}{2\cdot2\cdot3}-3\cdot\frac{11}{420}
=\frac{1}{12}-\frac{11}{140}=\frac{1}{210},
$$
and $\Gamma(2)=1$, so (2.6) yields (5.4). Formula (2.8) gives $12\le\mu_1^4\le420$ since $T=1$ without loss of generality.

(4) This is Theorem 2(5); the natural condition $q''(T)=0$ is (5.6) tested against all $v\in X_{2,0}$: the weak Euler equation is $\kappa\int q''v''+\lambda\int qv=0$; two integrations by parts give $\kappa\int q''''v+\lambda\int qv+\kappa q''(T)v'(T)=0$ for all $v\in X_{2,0}$, hence $\kappa q''''+\lambda q=0$ and $q''(T)=0$. $\square$

---

## 6. Deterministic verification

The script `verify.py` (Python 3 with NumPy, SciPy, SymPy, mpmath) performs deterministic symbolic and numerical checks and writes `verify_output.txt` ending in `ALL CHECKS PASSED`. It checks:

1. **Symbolic identities.** The Riemann--Liouville power rule for the basis functions $\phi_m(u)=u^{m+\alpha}(1-u)$, the trial-function integrals for the upper bound (2.8), the Euler integral representation of $J_0(\alpha)$, the exact values $J_0(1)=1/3$, $J_0(2)=11/420$, $J_0(1/2)=8\log2$, the trace arithmetic $1/12-3(11/420)=1/210$, the representer identity $\langle h_T,D_{0+}^{\alpha}\phi_m\rangle=\phi_m'(T)=-1$ for $\alpha>\tfrac32$, and the $\alpha=2$ determinant $2(\cosh\mu\sin\mu-\sinh\mu\cos\mu)$.
2. **Constants and trace bracket.** For $\alpha\in\{1.1,1.25,1.5,1.75,2.0\}$: numerical quadrature of $\|g_T\|_2^2$, $\|I_{0+}^{\alpha}\|_{\mathrm{HS}}^2$, $J_0(\alpha)$ and its hypergeometric representation, positivity of the trace bracket, and the bound $J_0(\alpha)<1/[2\alpha(2\alpha-1)^2]$.
3. **Galerkin spectrum and interlacing.** Conforming Galerkin matrices for the basis $\phi_m(t/T)$ with $N=8,10$; symmetry and positive definiteness, positive increasing eigenvalues, monotone decrease with $N$, two-sided bounds (2.8), lower bound (2.7), partial trace sums below the exact trace and agreement with the asymptotic tail, scaling $\lambda_n(T)=T^{-2\alpha}\lambda_n(1)$, Ritz eigenvalues of $K$ in a monomial basis, and interlacing (2.4).
4. **Saddle theorem.** Conforming Galerkin solution of (3.2) in the $\phi$-basis and an independent high-precision monomial $f$-basis evaluation of (3.6), for several $(\alpha,\gamma)$: positive energy, positive weak Hessian, residual, agreement of the two bases, recovery of the exact $\gamma=0$ dust value, and strict monotonicity in $\gamma$.
5. **Sharp trace threshold.** For $\alpha>\tfrac32$: representer norm (4.2) and pointwise derivative bound. For $\alpha\le\tfrac32$: the explicit sequence (4.3)--(4.4) with unit $L^2$-norm and functional values growing without bound. The $q(t)=t$ example for $1<\alpha<\tfrac32$ and its failure at $\alpha=\tfrac32$.
6. **The $\alpha=2$ endpoint.** High-precision roots of $\tan\mu=\tanh\mu$ in the intervals $(n\pi,n\pi+\pi/2)$, their simplicity, the Galerkin eigenvalues matching $\mu_n^4$ and $\mu_1^4\approx237.7210675$, the bounds $12\le\mu_1^4\le420$, and the root sum approaching $\sum\mu_n^{-4}=1/210$.

---

## 7. Scope, limitations, and non-claims

- **Archived inputs.** The class $X_\alpha=I_{0+}^{\alpha}(L^2(0,T))$, the action $S_{\alpha,\mu,\Lambda}$, the definitions of $g_T$, $K$, and $D_{T-}^{\alpha}$, and all results for $\tfrac12<\alpha<1$ are taken from `results/fractional_general_relativity_findings.tex` (Part IV, `smy3iinmw/m6`) and `smy54b9w9/m1`. The case $\tfrac12<\alpha<1$ is not re-proved or claimed as new here.
- **New content.** Theorems 1--3 and Proposition 4 for $1<\alpha\le2$, the Riemann--Liouville/Caputo compatibility formula (1.9), the sharp derivative-trace threshold at $\alpha=\tfrac32$ with explicit unbounded sequence (4.3)--(4.4), the boundary-slope example $q(t)=t$ for $1<\alpha<\tfrac32$, and the exact fourth-order spectral problem and identity (5.3)--(5.4) at $\alpha=2$.
- **Derivative convention at $\alpha>1$.** The derivative in $X_\alpha$ is the Riemann--Liouville derivative obtained by inverting $I_{0+}^{\alpha}$; it coincides with the standard Caputo derivative only on the subclass $q'(0)=0$ (automatic for $\alpha>\tfrac32$). No claim is made that this is the only possible fractional quantization at $\alpha>1$; other boundary-trace spaces beyond $I_{0+}^{\alpha}(L^2)$ and variable-order operators remain open.
- **Positivity of the saddle profile.** The pointwise positivity theorem of `smy57uud3/m8` is proved for $\tfrac12<\alpha<1$ using the Caputo representation $D_{0+}^{\alpha}q=I_{0+}^{1-\alpha}q'$ and its positive kernel. At $\alpha>1$ the derivative is not of this positivity-preserving form; we do not claim pointwise positivity of $q_{\gamma,Q}$ for $1<\alpha\le2$ (only numerical observation in the verification of the tested samples, not a theorem).
- **Model scope.** The result is about the gauge-fixed ($N=1$) fractional $\Lambda>0$ minisuperspace quadratic functional on $X_\alpha$. It does not construct a covariant fractional gravitational action or a nonlocal Caputo deformation of the local Wheeler--DeWitt operator on the two-sheeted scale-factor domain of `smy57rzgn/m5`; that remains a separate problem. It does not treat $\alpha>2$, variable-order operators, or boundary trace spaces other than $X_\alpha$.
- **No literature-priority claim.** All classical tools used (fractional integrals/derivatives, Beta--Gamma identities, Hilbert--Schmidt and trace-class theory, compact self-adjoint spectral theorem, Cauchy interlacing, Schur test, standard fourth-order ODE) are classical; no priority is claimed.
