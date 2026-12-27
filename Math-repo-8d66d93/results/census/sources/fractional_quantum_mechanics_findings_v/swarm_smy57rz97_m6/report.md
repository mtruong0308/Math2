# Unbounded Löwner–Fréchet complete-positivity theorem and the sharp boundary-zero case

**Member:** m6, swarm `smy57rz97`  
**Direction:** d4 (unbounded/infinite-dimensional fractional-power maps and operator functions)  
**Status:** complete analytic results with self-contained new proofs, explicit constants, sharp counterexamples, and deterministic verification (`verify.py`, saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). Classical Löwner theory, the spectral theorem and the resolvent identity are used only as explicitly identified inputs. No literature-priority claim is made.

---

## 0. Main results

Let \(\mathcal H\) be an infinite-dimensional complex Hilbert space (the finite-dimensional versions follow by restriction) and let \(\mathcal B(\mathcal H)\) be the algebra of bounded linear operators. For a self-adjoint operator \(X\) (possibly unbounded) the notation \(X\ge cI\) means
\[
\langle Xu,u\rangle\ge c\|u\|^2 \qquad (u\in D(X)).
\]
For a self-adjoint operator \(X\) with spectrum in \([0,\infty)\) and a finite-valued Borel function \(f\) on \(\sigma(X)\), \(f(X)\) is defined by the Borel functional calculus; when \(f(X)\) is unbounded it is a self-adjoint operator on its natural domain. If \(f(X+tY)\) and \(f(X)\) have the same domain and their difference is bounded, we write
\[
D_f(X)[Y]:=\lim_{t\to0}\frac{f(X+tY)-f(X)}{t}
\]
whenever the limit exists in operator norm; the map \(D_f(X):\mathcal B(\mathcal H)_{\rm sa}\to\mathcal B(\mathcal H)\) is extended complex-linearly. A bounded linear map \(T:\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)\) is **completely positive (CP)** if \(T\otimes\mathrm{id}_{M_n}\) maps positive block matrices to positive block matrices for every \(n\ge1\).

We use the classical Löwner representation of operator-monotone functions (stated explicitly as Lemma 2.3 below): if \(f:(0,\infty)\to\mathbb R\) is \(C^1\) and operator monotone nondecreasing, then \(f\) is real-analytic and there exist \(a\in\mathbb R\), \(b\ge0\) and a positive Borel measure \(\nu\) on \((0,\infty)\) with
\[
\int_0^\infty\frac{d\nu(\lambda)}{1+\lambda^2}<\infty
\]
such that
\[
f(t)=a+bt+\int_0^\infty\left(\frac{\lambda}{1+\lambda^2}-\frac1{t+\lambda}\right)d\nu(\lambda),
\qquad t>0. \tag{0.1}
\]
In particular \(\nu((0,1))<\infty\), and differentiation under the integral gives
\[
f'(t)=b+\int_0^\infty\frac{d\nu(\lambda)}{(t+\lambda)^2},
\qquad
f''(t)=-2\int_0^\infty\frac{d\nu(\lambda)}{(t+\lambda)^3}\le0. \tag{0.2}
\]

### Theorem 1.1 (Unbounded Löwner–Fréchet CP theorem)

Let \(f\in C^1(0,\infty)\) be real-valued. The following are equivalent.

1. \(f\) is operator monotone nondecreasing on \((0,\infty)\): for all bounded self-adjoint \(A\le B\) with spectra in \((0,\infty)\), one has \(f(A)\le f(B)\).
2. For every self-adjoint operator \(X\) on \(\mathcal H\), **bounded or unbounded**, with \(X\ge cI\) for some \(c>0\) depending on \(X\), and every bounded self-adjoint \(Y\in\mathcal B(\mathcal H)\), the norm derivative \(D_f(X)[Y]\) exists as a bounded operator and the map \(D_f(X):\mathcal B(\mathcal H)\to\mathcal B(\mathcal H)\) is completely positive.

More precisely, under condition 1, with the representation (0.1) and any \(X\ge cI>0\), \(Y=Y^*\in\mathcal B(\mathcal H)\), one has for every real \(t\) with \(|t|\le c/(4\|Y\|)\) (and all \(t\) if \(Y=0\))
\[
f(X+tY)-f(X)=t\,D_f(X)[Y]+R(t,Y), \tag{1.1}
\]
where
\[
D_f(X)[Y]=bY+\int_0^\infty (X+\lambda I)^{-1}Y(X+\lambda I)^{-1}\,d\nu(\lambda) \tag{1.2}
\]
is a bounded completely positive map satisfying
\[
\|D_f(X)[Y]\|\le f'(c)\,\|Y\| \tag{1.3}
\]
and the remainder obeys
\[
\|R(t,Y)\|\le \frac23\,|t|^2\|Y\|^2\bigl(-f''(c)\bigr). \tag{1.4}
\]
Here \(f''(c)=-2\int_0^\infty(\lambda+c)^{-3}d\nu(\lambda)\in(-\infty,0]\). Moreover, for every \(1\le p\le\infty\), \(D_f(X)\) restricts to a bounded map on the Schatten ideal \(\mathcal S_p(\mathcal H)\) with
\[
\|D_f(X)[Y]\|_p\le f'(c)\|Y\|_p \qquad (Y\in\mathcal S_p(\mathcal H)\cap\mathcal B(\mathcal H)_{\rm sa}). \tag{1.5}
\]

Specializing to \(f(t)=t^\alpha\), \(0<\alpha<1\), gives \(d\nu(s)=\frac{\sin(\pi\alpha)}{\pi}s^\alpha\,ds\), \(b=0\), so (1.2) recovers the archived unbounded fractional-power derivative (`iv/m4`, Theorem 1.4); nothing there is claimed as new. The new content here is the extension to all operator-monotone functions, the exact constants \(f'(c)\) and \(f''(c)\), and the boundary and sharpness theorems below.

### Theorem 1.2 (Boundary-zero extension, \(0\in\sigma(X)\) allowed)

Let \(f:(0,\infty)\to\mathbb R\) be operator monotone nondecreasing with
\[
f'(0+):=\lim_{t\downarrow0}f'(t)=b+\int_0^\infty\lambda^{-2}\,d\nu(\lambda)<\infty. \tag{1.6}
\]
Then \(f\) extends to a \(C^1\) function on \([0,\infty)\) (with \(f(0):=\lim_{t\downarrow0}f(t)\)). Let \(X\ge0\) be a self-adjoint operator, possibly unbounded, and let \(Y=Y^*\in\mathcal B(\mathcal H)\). Suppose that \(X_t:=X+tY\ge0\) for all \(|t|<\delta\) (respectively for \(t\in[0,\delta)\)). Then for such \(t\),
\[
f(X_t)-f(X)=t\,\Phi_{f,X,t}(Y),\qquad
\Phi_{f,X,t}(Y)=bY+\int_0^\infty(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1}\,d\nu(\lambda), \tag{1.7}
\]
all integrals converging in operator norm, and the derivative at \(t=0\) (two-sided, respectively right derivative) exists and equals
\[
\Phi_{f,X}(Y)=bY+\int_0^\infty(X+\lambda I)^{-1}Y(X+\lambda I)^{-1}\,d\nu(\lambda). \tag{1.8}
\]
This map is bounded, completely positive and satisfies
\[
\|\Phi_{f,X}(Y)\|\le f'(0+)\|Y\|. \tag{1.9}
\]
If in addition
\[
-f''(0+):=\lim_{t\downarrow0}\bigl(-f''(t)\bigr)=2\int_0^\infty\lambda^{-3}\,d\nu(\lambda)<\infty, \tag{1.10}
\]
then for all such \(t\),
\[
\|f(X_t)-f(X)-t\,\Phi_{f,X}(Y)\|
\le \frac12\,|t|^2\|Y\|^2\bigl(-f''(0+)\bigr). \tag{1.11}
\]
The same Schatten bound \(\|\Phi_{f,X}(Y)\|_p\le f'(0+)\|Y\|_p\) holds for \(1\le p\le\infty\).

The case \(0\in\sigma(X)\) is genuinely included: (1.6)–(1.11) apply, for example, to \(f(t)=\log(1+t)\) (then \(f'(0+)=1\), \(-f''(0+)=1\)) and to \(f(t)=(1+t)^\alpha-1\), \(0<\alpha<1\) (then \(f'(0+)=\alpha\), \(-f''(0+)=\alpha(1-\alpha)\)), at any \(X\ge0\), in particular at \(X=-\Delta\) on \(L^2(\mathbb R^d)\) or at any unbounded \(X\ge0\) with \(0\in\sigma(X)\), provided the perturbation preserves nonnegativity on the relevant side.

### Proposition 1.3 (sharp failure at the boundary when \(f'(0+)=\infty\))

Let \(0<\alpha<1\), let \(\mathcal H=\ell^2(\mathbb N_0)\) with orthonormal basis \(e_0,e_1,\dots\), let
\[
X=\operatorname{diag}(0,1,2,\dots),\qquad Y=P_0=|e_0\rangle\langle e_0|.
\]
Then \(X\ge0\) is unbounded, \(X+tY\ge0\) for \(t\ge0\), and
\[
(X+tY)^\alpha-X^\alpha=t^\alpha P_0,\qquad t>0. \tag{1.12}
\]
Hence
\[
\left\|\frac{(X+tY)^\alpha-X^\alpha}{t}\right\|=t^{\alpha-1}\longrightarrow+\infty
\qquad(t\downarrow0), \tag{1.13}
\]
so no bounded right Fréchet derivative at \(X\) in the direction \(Y\) exists. This shows that the hypothesis \(f'(0+)<\infty\) in Theorem 1.2 cannot be dropped.

### Proposition 1.4 (superlinear powers on unbounded spectrum: no bounded Fréchet derivative)

Let \(\alpha>1\), let \(X\ge cI>0\) be a self-adjoint operator (possibly unbounded) with \(\sup\sigma(X)=\infty\), and let \(Y=I_{\mathcal H}\). Then for every fixed \(t\ne0\) with \(c+t>0\) (in particular all sufficiently small \(t\)) the difference quotient
\[
\frac{(X+tI)^\alpha-X^\alpha}{t}
\]
is unbounded: choosing spectral parameters \(\lambda_n\in\sigma(X)\) with \(\lambda_n\to\infty\) and unit vectors with spectral support in shrinking intervals around \(\lambda_n\),
\[
\left\|\frac{(X+tI)^\alpha-X^\alpha}{t}u_n\right\|
\sim \left|\frac{(\lambda_n+t)^\alpha-\lambda_n^\alpha}{t}\right|
\sim \alpha\,\lambda_n^{\alpha-1}\longrightarrow\infty. \tag{1.14}
\]
Consequently the map \(Y\mapsto D_\alpha(X)[Y]\) cannot exist as a bounded linear operator on \(\mathcal B(\mathcal H)\) at such \(X\). This complements the archived bounded-state counterexample for \(\alpha>1\) (`iv/m4`, Theorem 1.2) in the genuinely unbounded setting.

### Concrete new examples from Theorems 1.1–1.2

For \(X\ge cI>0\) (possibly unbounded) and bounded self-adjoint \(Y\):

- \(f(t)=t^\alpha\), \(0<\alpha<1\): \(D_f(X)[Y]=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^\alpha(X+sI)^{-1}Y(X+sI)^{-1}ds\), \(\|D_f(X)[Y]\|\le \alpha c^{\alpha-1}\|Y\|\), and the remainder is at most \(\frac23\alpha(1-\alpha)|t|^2\|Y\|^2 c^{\alpha-2}\).
- \(f(t)=\log t\): \(D_{\log}(X)[Y]=\int_0^\infty(X+\lambda I)^{-1}Y(X+\lambda I)^{-1}d\lambda\), \(\|D_{\log}(X)[Y]\|\le c^{-1}\|Y\|\), and the remainder is at most \(\frac23|t|^2\|Y\|^2 c^{-2}\).
- \(f(t)=t/(1+t)\): \(D_f(X)[Y]=(X+I)^{-1}Y(X+I)^{-1}\), \(\|D_f(X)[Y]\|\le(1+c)^{-2}\|Y\|\), and the remainder is at most \(\frac43|t|^2\|Y\|^2(1+c)^{-3}\).

---

## 1. Elementary complete-positivity facts

We recall/prove the elementary CP lemma used below.

### Lemma 1.1 (positive integral of elementary CP maps)

Let \(\nu\) be a positive Borel measure and let \(A_\lambda\in\mathcal B(\mathcal H)\) be bounded self-adjoint operators for \(\lambda\) in a measure space. Let \(b\ge0\). If
\[
T(Y)=bY+\int A_\lambda Y A_\lambda^*\,d\nu(\lambda)
\]
is defined by a norm-convergent integral on \(\mathcal B(\mathcal H)\), then \(T\) is completely positive.

**Proof.** For \(n\ge1\), of a positive block matrix \(Z=(Z_{ij})_{i,j=1}^n\in M_n(\mathcal B(\mathcal H))\) and \(\xi=(\xi_1,\dots,\xi_n)\in\mathcal H^n\),
\[
\langle \xi,(T\otimes\mathrm{id}_n)(Z)\xi\rangle
=b\langle \xi,Z\xi\rangle
+\int\left\langle (A_\lambda^*\xi_i)_i,\;Z\,(A_\lambda^*\xi_j)_j\right\rangle d\nu(\lambda)\ge0,
\]
because \(b\ge0\) and \(Z\ge0\). \(\square\)

We also use the Schur-multiplier criterion: for a finite Hermitian matrix \(L=(L_{ij})\in M_n(\mathbb C)\), the map \(Y\mapsto L\circ Y\) (entrywise product) is completely positive if and only if \(L\ge0\). The proof is elementary: if \(L\ge0\), write \(L=\sum_k v_kv_k^*\) and apply positivity of \(Z\); conversely the image of the rank-one positive matrix \(ww^*\), \(w=(1,\dots,1)^T\), is \(L\).

---

## 2. Operator-monotone calculus on unbounded self-adjoint operators

### Lemma 2.1 (classical Löwner theorem; input)

Let \(f\in C^1(0,\infty)\). Then \(f\) is operator monotone nondecreasing if and only if, for every \(n\ge1\) and every \((\lambda_1,\dots,\lambda_n)\in(0,\infty)^n\), the Löwner matrix
\[
L_f(\lambda):=\bigl(f^{[1]}(\lambda_i,\lambda_j)\bigr)_{i,j=1}^n,
\qquad
f^{[1]}(s,t):=\begin{cases}\dfrac{f(s)-f(t)}{s-t},&s\ne t,\\[4pt]f'(s),&s=t,\end{cases}
\]
is positive semidefinite. In that case \(f\) is real-analytic and has the representation (0.1) with \(a\in\mathbb R\), \(b\ge0\) and \(\nu\ge0\), \(\int(1+\lambda^2)^{-1}d\nu(\lambda)<\infty\).

This is the standard Löwner representation theorem; its use as an input is separated in `sources.md` (as in `iv/m4`).

### Lemma 2.2 (scalar consequences of the representation)

Under (0.1):
1. \(\nu((0,1))<\infty\), and for every \(t>0\), \(f'(t)=b+\int_0^\infty(t+\lambda)^{-2}d\nu(\lambda)<\infty\).
2. For each \(t_0>0\), \(f(t)\le f(t_0)+f'(t_0)(t-t_0)\) for \(t\ge t_0\); hence \(|f(t)|\le C(1+t)\) on \([t_0,\infty)\).
3. If \(\int_0^1\lambda^{-2}d\nu(\lambda)<\infty\), then \(f(0+):=\lim_{t\downarrow0}f(t)\) exists finite, \(f'(0+)=b+\int_0^\infty\lambda^{-2}d\nu(\lambda)\), \(f(t)\le f(0+)+f'(0+)t\) for \(t\ge0\), and \(|f(t)|\le C(1+t)\) on \([0,\infty)\).
4. If \(I_3:=\int_0^1\lambda^{-3}d\nu(\lambda)<\infty\), then \(-f''(0+):=\lim_{t\downarrow0}(-f''(t))=2I_3<\infty\).

**Proof.** On \((0,1)\), \(1/(1+\lambda^2)\ge1/2\), so \(\nu((0,1))\le2\int d\nu/(1+\lambda^2)<\infty\). Differentiation under the integral sign is justified by dominated convergence: on \((0,1)\) the derivative \((t+\lambda)^{-2}\) is bounded by \(t^{-2}\); on \((1,\infty)\) it is bounded by \(\lambda^{-2}\le 2(1+\lambda^2)^{-1}\). By the mean value/ integral formula and monotonicity of \(f'\),
\(f(t)-f(t_0)=\int_{t_0}^t f'(s)\,ds\le f'(t_0)(t-t_0)\) for \(t\ge t_0>0\). The statements at \(0\) follow from monotone convergence applied to \((t+\lambda)^{-2}\uparrow\lambda^{-2}\) and \((t+\lambda)^{-3}\uparrow\lambda^{-3}\) as \(t\downarrow0\); convergence of \(f(t)\) at \(0\) follows from \(f(t)=f(1)-\int_t^1f'(s)ds\). \(\square\)

### Lemma 2.3 (resolvent-difference formula for unbounded operators)

Let \(f\) be operator monotone nondecreasing with representation (0.1). Let \(A,B\) be self-adjoint operators with a common domain \(D\), \(B-A=T\in\mathcal B(\mathcal H)\) self-adjoint, and \(A\ge0\), \(B\ge0\). Assume either

- (a) \(A\ge cI>0\) and \(B\ge cI>0\) for some \(c>0\); or
- (b) \(\int_0^1\lambda^{-2}d\nu(\lambda)<\infty\).

Then \(f(A)\) and \(f(B)\) (defined by Borel functional calculus) have the same domain, \(f(B)-f(A)\) is bounded, and
\[
f(B)-f(A)=bT+\int_0^\infty\bigl[(A+\lambda I)^{-1}-(B+\lambda I)^{-1}\bigr]\,d\nu(\lambda), \tag{2.1}
\]
where the integral converges in operator norm.

**Proof.** Write \(h_\lambda(t):=\lambda/(1+\lambda^2)-1/(t+\lambda)\). Since
\[
h_\lambda(t)=\frac{\lambda t-1}{(1+\lambda^2)(t+\lambda)},
\]
we have \(\partial_t h_\lambda(t)=(t+\lambda)^{-2}>0\), so \(h_\lambda\) is strictly increasing on \([0,\infty)\). Also \(h_\lambda\) is chosen so that \(f(t)=a+bt+\int h_\lambda(t)d\nu(\lambda)\).

For \(n\ge1\), truncate the measure: \(\nu_n:=1_{[1/n,n]}\nu\), and put
\[
h_n(t):=\int_{1/n}^{n}h_\lambda(t)\,d\nu(\lambda),\qquad
f_n(t):=a+bt+h_n(t).
\]
For \(\lambda\in[1/n,n]\), \(h_\lambda\) is bounded on \([c,\infty)\) (in case (a)) or on \([0,\infty)\) (in case (b)); indeed at \(t\to\infty\) it tends to \(\lambda/(1+\lambda^2)\) and at \(t=0\) equals \(-1/[\lambda(1+\lambda^2)]\). Hence the bounded functional calculus gives
\[
h_n(B)-h_n(A)=\int_{1/n}^{n}\bigl[(A+\lambda I)^{-1}-(B+\lambda I)^{-1}\bigr]d\nu(\lambda). \tag{2.2}
\]
Because \(A,B\ge0\), the resolvent identity yields
\[
\bigl\|(A+\lambda I)^{-1}-(B+\lambda I)^{-1}\bigr\|
=\bigl\|(A+\lambda I)^{-1}T(B+\lambda I)^{-1}\bigr\|
\le\frac{\|T\|}{\lambda^2}. \tag{2.3}
\]
In case (a), one has the sharper bound \(\|T\|/(\lambda+c)^2\). Therefore the right side of (2.2), plus \(bT\), converges in operator norm to the right side of (2.1) as \(n\to\infty\): in case (a), \(\int_0^1(\lambda+c)^{-2}d\nu\le c^{-2}\nu((0,1))<\infty\) and \(\int_1^\infty(\lambda+c)^{-2}d\nu\le\int_1^\infty\lambda^{-2}d\nu<\infty\) by the Löwner bound; in case (b), \(\int_0^1\lambda^{-2}d\nu<\infty\) and again \(\int_1^\infty\lambda^{-2}d\nu<\infty\). Call the limit \(R\in\mathcal B(\mathcal H)\).

We now show that for every \(v\in D(A)=D(B)\),
\[
f(B)v-f(A)v=Rv. \tag{2.4}
\]
First note that \(D(A)\) is dense and that \(v\in D(A)\) implies \(v\in D(f(A))\) and \(v\in D(f(B))\): indeed in case (a) \(|f(t)|\le C(1+t)\) on \([c,\infty)\) by Lemma 2.2(2), and in case (b) \(|f(t)|\le C(1+t)\) on \([0,\infty)\) by Lemma 2.2(3); hence by the spectral theorem
\[
\int |f(t)|^2\,d\mu^A_v(t)\le C^2\bigl(\|v\|^2+\|Av\|^2\bigr)<\infty,
\]
and similarly for \(B\) (using \(D(B)=D(A)\)).

Next, for fixed \(t\) in the spectral region (\(t\ge c\) in case (a), \(t\ge0\) in case (b)), \(|h_\lambda(t)|\) is integrable against \(\nu\): for \(\lambda\in(0,1)\) it is bounded uniformly by a constant depending on \(t\) and \(c\) (or \(t\)), and for \(\lambda\ge1\) one has \(|h_\lambda(t)|\le(t+1)/\lambda^2\le 2(t+1)/(1+\lambda^2)\). Therefore \(h_n(t)\to h(t)\) as \(n\to\infty\). Moreover, by monotonicity of \(h_\lambda\), with \(t_0=c\) in case (a) and \(t_0=0\) in case (b),
\[
0\le h_n(t)-h_n(t_0)=\int_{1/n}^n\bigl[h_\lambda(t)-h_\lambda(t_0)\bigr]d\nu
\le h(t)-h(t_0). \tag{2.5}
\]
Since \(h_n(t_0)\to h(t_0)\), the sequence \(h_n(t_0)\) is bounded, so (2.5) yields \(|h_n(t)|\le C_0+|h(t)|\) for all \(n\) and all \(t\) in the spectral region, with a constant \(C_0\) independent of \(n\) and \(t\). (Here \(|h(t)|\le C(1+t)\) as well.)

Consequently, for \(v\in D(A)\), the scalar spectral measure \(\mu_v^A\) gives
\[
\|h_n(A)v-h(A)v\|^2=\int |h_n(t)-h(t)|^2\,d\mu_v^A(t)\longrightarrow0
\]
by dominated convergence, because \(|h_n-h|^2\le C_1(1+|h|)^2\) and \(\int |h|^2d\mu_v^A<\infty\). The same argument gives \(h_n(B)v\to h(B)v\). Including the linear term \(bt\), we get \(f_n(A)v\to f(A)v\) and \(f_n(B)v\to f(B)v\). On the other hand, (2.2) gives \(f_n(B)v-f_n(A)v\to Rv\) in norm by the operator-norm convergence of the integrals. Passing to the limit yields (2.4).

Finally, \(D(A)\) is a core for \(f(A)\) and for \(f(B)\): for \(v\in D(f(A))\), the spectral truncations \(v_M:=E_A([0,M])v\) (respectively \(E_A([c,M])v\)) lie in \(D(A)\) and satisfy \(v_M\to v\), \(f(A)v_M\to f(A)v\) by dominated convergence. Now let \(v\in D(f(B))\), and choose \(v_k\in D(A)\) with \(v_k\to v\), \(f(B)v_k\to f(B)v\). Then by (2.4),
\[
f(A)v_k=f(B)v_k-Rv_k\longrightarrow f(B)v-Rv.
\]
Since \(f(A)\) is closed, \(v\in D(f(A))\) and \(f(A)v=f(B)v-Rv\). Thus \(D(f(B))\subseteq D(f(A))\) and \(f(B)-f(A)=R\) on \(D(f(B))\). Interchanging \(A\) and \(B\) gives the reverse inclusion. Hence the domains coincide and \(f(B)-f(A)=R\in\mathcal B(\mathcal H)\), proving (2.1). \(\square\)

### Remark 2.4

In the important special case \(f(t)=t^\alpha\), \(0<\alpha<1\), one has \(b=0\) and \(d\nu(s)=\frac{\sin(\pi\alpha)}{\pi}s^\alpha ds\). Then (2.1) is
\[
B^\alpha-A^\alpha
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty s^\alpha\bigl[(A+sI)^{-1}-(B+sI)^{-1}\bigr]ds.
\]
For bounded \(B-A=tY\) this is the starting point of the archived proof `iv/m4`, Theorem 1.4; Lemma 2.3 covers all operator-monotone \(f\) and both \(A,B\ge0\) touching \(0\) when \(f'(0+)<\infty\).

---

## 3. Proof of Theorem 1.1

### 3.1 Sufficiency: (1) implies (2)

Let \(f\) be operator monotone nondecreasing and let \(X\ge cI\), \(c>0\), be possibly unbounded. Let \(Y=Y^*\in\mathcal B(\mathcal H)\). If \(Y=0\), the statement is trivial; assume \(Y\ne0\) and let \(|t|\le c/(4\|Y\|)\). Then
\[
X_t:=X+tY\ge (c-|t|\|Y\|)I\ge \tfrac34 c\,I>0. \tag{3.1}
\]
Apply Lemma 2.3(a) with \(A=X\), \(B=X_t\), \(T=tY\):
\[
f(X_t)-f(X)
=btY+\int_0^\infty\bigl[(X+\lambda I)^{-1}-(X_t+\lambda I)^{-1}\bigr]d\nu(\lambda).
\]
The resolvent identity gives
\[
(X+\lambda I)^{-1}-(X_t+\lambda I)^{-1}
=t(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1}. \tag{3.2}
\]
Hence
\[
f(X_t)-f(X)=t\,\Phi_t(Y),\qquad
\Phi_t(Y)=bY+\int_0^\infty(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1}d\nu(\lambda). \tag{3.3}
\]
Since \(X_t\ge\frac34cI\) and \(X\ge cI\), the integral converges in operator norm and
\[
\|\Phi_t(Y)\|
\le \|Y\|\left(b+\int_0^\infty\frac{d\nu(\lambda)}{(\lambda+\frac34 c)(\lambda+c)}\right)
\le \|Y\|\left(b+\int_0^\infty\frac{d\nu(\lambda)}{(\lambda+c)^2}\right)
=f'(c)\|Y\|. \tag{3.4}
\]
Put
\[
\Phi(Y):=bY+\int_0^\infty(X+\lambda I)^{-1}Y(X+\lambda I)^{-1}d\nu(\lambda).
\]
Again \(\|\Phi(Y)\|\le f'(c)\|Y\|\), and by Lemma 1.1 with \(A_\lambda=(X+\lambda I)^{-1}\) (self-adjoint) and the positive measure \(\nu\), the map \(\Phi\) is completely positive.

For the difference,
\[
\Phi_t(Y)-\Phi(Y)
=\int_0^\infty\bigl[(X_t+\lambda I)^{-1}-(X+\lambda I)^{-1}\bigr]Y(X+\lambda I)^{-1}d\nu(\lambda).
\]
Using the resolvent identity in the form
\[
(X_t+\lambda I)^{-1}-(X+\lambda I)^{-1}
=-t(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1},
\]
we get
\[
\Phi_t(Y)-\Phi(Y)
=-t\int_0^\infty(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1}Y(X+\lambda I)^{-1}d\nu(\lambda). \tag{3.5}
\]
Taking norms and using \(X_t\ge\frac34cI\), \(X\ge cI\),
\[
\|\Phi_t(Y)-\Phi(Y)\|
\le |t|\,\|Y\|^2\int_0^\infty\frac{d\nu(\lambda)}{(\lambda+\frac34c)(\lambda+c)^2}.
\]
Since \(\lambda+\frac34c\ge\frac34(\lambda+c)\),
\[
\|\Phi_t(Y)-\Phi(Y)\|
\le \frac43|t|\,\|Y\|^2\int_0^\infty\frac{d\nu(\lambda)}{(\lambda+c)^3}
=\frac23|t|\,\|Y\|^2\bigl(-f''(c)\bigr), \tag{3.6}
\]
using (0.2). Combining (3.3) with \(\Phi=\Phi_0\) yields
\[
f(X_t)-f(X)=t\Phi(Y)+R(t,Y),\qquad
\|R(t,Y)\|=|t|\,\|\Phi_t(Y)-\Phi(Y)\|
\le \frac23|t|^2\|Y\|^2\bigl(-f''(c)\bigr).
\]
This is (1.1)–(1.4). Thus the norm derivative exists and equals \(\Phi=D_f(X)\), and is CP.

For the Schatten bound (1.5): for \(1\le p\le\infty\), \(\|A_\lambda Y A_\lambda\|_p\le\|A_\lambda\|^2\|Y\|_p\le(\lambda+c)^{-2}\|Y\|_p\); the integral converges in \(\mathcal S_p\) and the same estimate gives
\(\|\Phi(Y)\|_p\le(b+\int(\lambda+c)^{-2}d\nu)\|Y\|_p=f'(c)\|Y\|_p\).

### 3.2 Necessity: (2) implies (1)

Assume (2). It holds in particular for every bounded positive definite matrix \(X=\operatorname{diag}(\lambda_1,\dots,\lambda_n)\), embedded into \(\mathcal B(\mathcal H)\) (for finite-dimensional \(\mathcal H\) or by taking a finite-dimensional reducing subspace; the condition is assumed for all \(\mathcal H\)). For such \(X\), in the diagonal basis,
\[
D_f(X)[Y]_{ij}=f^{[1]}(\lambda_i,\lambda_j)\,Y_{ij};
\]
this follows by the standard polynomial/Hermite-interpolation argument for \(C^1\) functions (equivalently from the Schur multiplier formula, as in `iv/m4`, Lemma 2.1). Since \(D_f(X)\) is CP, the Schur multiplier criterion implies that the Löwner matrix \(L_f(\lambda_1,\dots,\lambda_n)\) is positive semidefinite. As \(n\) and \(\lambda_1,\dots,\lambda_n>0\) are arbitrary, Löwner's theorem (Lemma 2.1) says that \(f\) is operator monotone nondecreasing. \(\square\)

---

## 4. Proof of Theorem 1.2 (boundary zero)

Assume (1.6). Since \(f'(t)=b+\int(t+\lambda)^{-2}d\nu(\lambda)\downarrow b+\int\lambda^{-2}d\nu(\lambda)=f'(0+)<\infty\) as \(t\downarrow0\), monotone convergence gives \(\int_0^1\lambda^{-2}d\nu<\infty\). By Lemma 2.2, \(f\) extends \(C^1\) to \(0\), and \(|f(t)|\le C(1+t)\) for \(t\ge0\). Let \(X\ge0\) and \(Y=Y^*\) be as in the statement, and fix \(t\) with \(X_t=X+tY\ge0\). Lemma 2.3(b) with \(A=X\), \(B=X_t\), \(T=tY\) gives
\[
f(X_t)-f(X)=btY+\int_0^\infty\bigl[(X+\lambda I)^{-1}-(X_t+\lambda I)^{-1}\bigr]d\nu(\lambda).
\]
The resolvent identity and \(A,B\ge0\) give
\[
(X+\lambda I)^{-1}-(X_t+\lambda I)^{-1}
=t(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1},
\]
so (1.7) holds. The integral converges absolutely in operator norm because
\(\|(X_t+\lambda I)^{-1}\|\le\lambda^{-1}\), \(\|(X+\lambda I)^{-1}\|\le\lambda^{-1}\), and \(\int_0^\infty\lambda^{-2}d\nu<\infty\). Hence
\[
\|\Phi_{f,X,t}(Y)\|\le\|Y\|\left(b+\int_0^\infty\lambda^{-2}d\nu(\lambda)\right)
=f'(0+)\|Y\|.
\]
In particular, as \(t\to0\), (1.7) shows that the difference quotients converge in norm to \(\Phi_{f,X}(Y)\), given by (1.8); the same integral estimate gives (1.9). Complete positivity follows from Lemma 1.1 with \(A_\lambda=(X+\lambda I)^{-1}\). The proof of the Schatten bound is identical to (1.5).

For the remainder, using (1.7) with \(\Phi=\Phi_{f,X}(Y)\),
\[
\Phi_{f,X,t}(Y)-\Phi(Y)
=\int_0^\infty\bigl[(X_t+\lambda I)^{-1}-(X+\lambda I)^{-1}\bigr]Y(X+\lambda I)^{-1}d\nu
\]
\[
=-t\int_0^\infty(X_t+\lambda I)^{-1}Y(X+\lambda I)^{-1}Y(X+\lambda I)^{-1}d\nu(\lambda).
\]
Since \(X_t\ge0\) and \(X\ge0\), the norm is at most
\[
|t|\,\|Y\|^2\int_0^\infty\lambda^{-3}d\nu(\lambda)
=\frac12|t|\,\|Y\|^2\bigl(-f''(0+)\bigr)
\]
by (1.10). Multiplying by \(|t|\) from (1.7) gives (1.11). \(\square\)

---

## 5. Proofs of the sharpness propositions

### 5.1 Proposition 1.3

Here \(X=\operatorname{diag}(0,1,2,\dots)\) and \(Y=P_0\). For \(t>0\),
\[
X+tY=\operatorname{diag}(t,1,2,\dots),
\]
so by the spectral calculus,
\[
(X+tY)^\alpha-X^\alpha=\operatorname{diag}(t^\alpha,1^\alpha,2^\alpha,\dots)-\operatorname{diag}(0,1^\alpha,2^\alpha,\dots)
=t^\alpha P_0.
\]
Therefore the difference quotient is \(t^{\alpha-1}P_0\), whose operator norm is \(t^{\alpha-1}\to\infty\) as \(t\downarrow0\), since \(\alpha<1\). This proves (1.12)–(1.13) and shows that no finite right derivative exists. Note that \(f(t)=t^\alpha\) is operator monotone, so the obstruction is exactly the failure of \(f'(0+)<\infty\). \(\square\)

### 5.2 Proposition 1.4

Let \(\alpha>1\) and \(X\ge cI\) with \(\sup\sigma(X)=\infty\), and fix \(t\ne0\) with \(c+t>0\). Both \(X\) and \(X+tI\) are positive self-adjoint operators with the same domain and commute (with \(X+tI=A+tI\)); by the Borel functional calculus, on the common dense domain the difference quotient acts as multiplication by the scalar function
\[
g_t(\lambda):=\frac{(\lambda+t)^\alpha-\lambda^\alpha}{t},
\]
which satisfies \(|g_t(\lambda)|\sim\alpha\lambda^{\alpha-1}\to\infty\) as \(\lambda\to\infty\). Since \(\sup\sigma(X)=\infty\), there is a dyadic sequence \(M_n\to\infty\) with \(E_X([M_n,2M_n])\mathcal H\ne\{0\}\). Choosing a unit vector \(u_n\) in this spectral range (so \(u_n\) lies in the domain of both powers) gives
\[
\left\|\frac{(X+tI)^\alpha-X^\alpha}{t}u_n\right\|
\ge \inf_{\lambda\in[M_n,2M_n]}|g_t(\lambda)| \ge \frac{\alpha}{2}M_n^{\alpha-1}
\]
for all large \(n\). Hence the difference quotient is an unbounded operator and in particular is not in \(\mathcal B(\mathcal H)\) for any such \(t\ne0\). Thus no bounded Fréchet derivative at \(X\) in the direction \(I\) exists, and a fortiori the map \(Y\mapsto D_\alpha(X)[Y]\) cannot be a bounded linear map on \(\mathcal B(\mathcal H)\). \(\square\)

---

## 6. Relation to archived work, scope and limitations

### Relation to archived work

- `results/fractional_quantum_mechanics_findings_iv/swarm_smy56e487_m4/report.md` (swarm `smy56e487`, m4) proved:
  - the bounded infinite-dimensional Löwner–Fréchet CP theorem (Theorem 1.1 there);
  - the finite-dimensional and bounded fixed-state fractional-power classification (Theorem 1.2 there);
  - the unbounded fractional-power derivative for \(0<\alpha<1\) and \(X\ge cI>0\) (Theorem 1.4 there), and explicitly left "the unbounded-domain case" and the general unbounded-operator theorem open (Section 7 there).
- The present report settles that open unbounded-domain problem for **all operator-monotone functions** and \(X\ge cI\), proves the boundary-zero extension when \(0\in\sigma(X)\) and \(f'(0+)<\infty\), gives exact derivative/remainder constants, and supplies the sharp failure examples for \(f'(0+)=\infty\) and for superlinear powers on unbounded spectrum. The special case \(f(t)=t^\alpha\), \(0<\alpha<1\), \(X\ge cI\), overlaps the archived Theorem 1.4 and is stated only for comparison and for the explicit constants.
- The finite-dimensional Schur/Löwner matrix link and the bounded necessity direction are archived (`smy3ieoz7/m3`, `iv/m4`); in Section 3.2 they are cited/reproved briefly to keep the characterization self-contained. No archived result is claimed as new.

### Scope and limitations

1. **What is proved.** Theorem 1.1 gives the exact equivalence between operator monotonicity and existence/complete positivity of bounded norm derivatives at all self-adjoint \(X\ge cI>0\), bounded or unbounded, with explicit integral formula and constants. Theorem 1.2 extends the positive derivative theorem to \(X\ge0\) touching \(0\) when \(f'(0+)<\infty\) and the perturbation stays in the nonnegative cone, with the sharp \(O(t^2)\) constant when \(-f''(0+)<\infty\).
2. **Non-monotone functions.** For \(C^1\) functions that are not operator monotone, condition (2) of Theorem 1.1 fails already at some bounded finite matrix \(X\) (`iv/m4`), and Proposition 1.4 shows an additional unbounded-spectrum obstruction for superlinear powers.
3. **What is not claimed.** We do not classify bounded differentiability at \(X\ge0\) when \(f'(0+)=\infty\) for continuous-spectrum examples (Proposition 1.3 settles the eigenvalue case); we do not classify the case \(f'(0+)<\infty\) but \(-f''(0+)=\infty\) beyond the \(o(t)\) differentiability (the \(O(t^2)\) remainder bound (1.11) is not asserted there); we do not treat non-operator-monotone functions on unbounded \(X\) beyond the stated counterexamples; and we make no physical or literature-priority claim.
4. **Dependence on classical inputs.** Löwner's theorem (including the representation (0.1)), the spectral theorem/Borel functional calculus, and the resolvent identity for self-adjoint operators are classical inputs (separated in `sources.md`). All other steps—including Lemma 2.3, the CP integral representation, the boundary theorem, and the counterexamples—are proved in this report.

---

## 7. Deterministic verification (`verify.py`, `verify_output.txt`)

`verify.py` performs 46 deterministic checks (fixed grids and exact algebra; no randomness), in particular:

1. symbolic verification of the identities
   \(h_\lambda(t)=\lambda/(1+\lambda^2)-1/(t+\lambda)=(\lambda t-1)/((1+\lambda^2)(t+\lambda))\),
   \(\partial_t h_\lambda=(t+\lambda)^{-2}\), \(\partial_t^2h_\lambda=-2(t+\lambda)^{-3}\);
2. for \(f(t)=t^{0.3},t^{0.7},\log t,t/(1+t),(t+2)^{0.4}\) on a fixed diagonal \(X\) and Hermitian \(Y\): comparison of the Schur/Löwner derivative with central finite differences, and comparison of the integral representations with divided differences (relative errors below \(10^{-5}\) / \(10^{-7}\));
3. verification of the explicit bounds \(\|D_f(X)[Y]\|\le f'(c)\|Y\|\) and the remainder bound (1.4) for \(t^0.3,\log t,t/(1+t)\) on four values of \(t\);
4. boundary-zero tests at \(X=\operatorname{diag}(0,1,2.5,4)\) for \(f=\log(1+t)\) and \(f=(1+t)^{0.5}-1\), including the bounds (1.9), (1.11), and the one-sided \(Y=P_0\) test;
5. the sharp boundary counterexample \(t^\alpha\) at \(X=\operatorname{diag}(0,1,\dots,20)\), showing quotients \(t^{-1/2}=10,100,1000\) as \(t=10^{-2},10^{-4},10^{-6}\);
6. the superlinear unbounded-spectrum test for \(\alpha=1.5\) on truncations of \(\operatorname{diag}(1,2,\dots)\), with maximal difference quotient growing like \(\alpha N^{0.5}\);
7. complete-positivity sanity checks (positive Loewner matrices and positive images of rank-one matrices) and Hilbert-Schmidt norm bounds;
8. truncated-measure approximant checks \(0\le h_n(t)-h_n(t_0)\le h(t)-h(t_0)\) used in Lemma 2.3.

The complete saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED (46 checks)`.
