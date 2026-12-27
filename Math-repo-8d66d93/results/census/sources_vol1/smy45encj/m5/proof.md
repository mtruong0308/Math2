# Conformal fractional Laplacians, shadow transforms, and AdS boundary operators: exact spectral results and a no-go for naive spectral fractional operators

**Swarm:** smy45encj, member m5 (direction d5). **Date:** 2026-12-26.
**Files in this directory:** `proof.md` (this document), `verify.py`, `verify_output.txt`, `sources.md`.

---

## 0. Scope, conventions, and status of the claims

This report studies three mathematically different objects that are often conflated:

1. the **spectral fractional Laplacian** \(A_s:=(-\Delta_{S^d})^s\) on the round sphere \(S^d\), defined by functional calculus from the eigenvalues of \(-\Delta_{S^d}\);
2. the **conformally covariant fractional Laplacian** \(P_s\) (the GJMS operator for integer \(s\), the Branson/Graham–Zworski scattering operator in general), characterized among other things by its Weyl covariance law and by the spectrum \(\Gamma(k+d/2+s)/\Gamma(k+d/2-s)\);
3. the **CFT shadow transform** of a scalar primary and the **boundary quadratic kernel** obtained from a free massive scalar in Euclidean \(\mathrm{AdS}_{d+1}\).

The central exact result is that (1) and (2) are **not the same operator** on \(S^d\) except at the two critical pairs \((d,s)=(1,1/2)\) and \((2,1)\). In particular, \(A_s\) is not conformally covariant for any non-integer \(s\in(0,1)\); the only exception is the critical order \(s=d/2\) in \(d=1\), i.e. \(A_{1/2}\) on \(S^1\), where \(A_{1/2}=P_{1/2}=|D|\). This is an exact no-go theorem about the round-sphere spectral fractional operator, not about the flat-space fractional Laplacian \((-\Delta_{\mathbb R^d})^s=P_s^{\mathbb R^d}\), which **is** conformally covariant under Möbius transformations.

We separate three levels of statements throughout:

* **Exact theorems** (spectral identities, operator equalities, no-go statements, explicit kernels and constants, asymptotic expansions). These are proved and checked symbolically/numerically in `verify.py`.
* **Exact Euclidean bulk/boundary computation** for a free Gaussian scalar on hyperbolic space. The PDE computation is a theorem; identifying the boundary quadratic kernel with a CFT two-point function is the standard AdS/CFT dictionary and is a physical interpretation, not a theorem of mathematics.
* **Physics framing.** We do not claim that fractional calculus replaces standard QFT or string theory. The nonlocal Gaussian models here are free toy models. No claim is made about interacting nonlocal QFTs, renormalization, Lorentzian unitarity beyond the mode statements proved, or about string worldsheets (another swarm direction).

Terminology: \(s\) or \(\nu\) always denotes an **operator order** (the fractional Laplacian has order \(2s\) or \(2\nu\)), never a spacetime dimension, a fractional statistics parameter, or a spin. We restrict to scalar operators.

### Conventions on \(S^d\)

Let \(S^d\subset\mathbb R^{d+1}\) be the unit round sphere, \(d\ge1\), with Riemannian volume measure \(d\sigma\). Spherical harmonics of degree \(k\ge0\) satisfy
\[
-\Delta_{S^d}Y_k=k(k+d-1)Y_k,\qquad
\dim\mathcal H_k=\frac{(2k+d-1)(k+d-2)!}{k!\,(d-1)!},\qquad
|S^d|=\frac{2\pi^{(d+1)/2}}{\Gamma((d+1)/2)} .
\]
On \(\mathbb R^d\) we use the Fourier convention \(\widehat f(\xi)=\int_{\mathbb R^d}e^{-i\xi\cdot x}f(x)\,dx\), so that \((-\Delta)^s\) has symbol \(|\xi|^{2s}\).
The geodesic angle \(\theta\in[0,\pi]\) between \(n,m\in S^d\) is defined by \(n\cdot m=\cos\theta\), hence the chordal distance is \(|n-m|=2\sin(\theta/2)\).

---

## 1. The conformal fractional Laplacian \(P_s\) on \(S^d\)

### 1.1 Definition and exact spectrum

For \(d\ge1\) put
\[
\mathcal A:=\sqrt{-\Delta_{S^d}+\left(\frac{d-1}{2}\right)^2}.
\]
Thus \(\mathcal A Y_k=\bigl(k+\frac{d-1}{2}\bigr)Y_k\) on \(\mathcal H_k\). Following Branson and Graham–Zworski (see `sources.md`), the conformal fractional Laplacian of order \(2s\) is the spectral multiplier
\[
P_s^{S^d}:=\frac{\Gamma\!\left(\mathcal A+\frac12+s\right)}
{\Gamma\!\left(\mathcal A+\frac12-s\right)}.
\tag{1.1}
\]
For \(s\in(0,d/2)\) it is a positive self-adjoint elliptic pseudodifferential operator of order \(2s\); for general real \(s\) (away from poles of the denominator) (1.1) is a meromorphic family of pseudodifferential operators. On spherical harmonics,
\[
\boxed{\;P_s^{S^d}Y_k=\lambda_k(s)Y_k,\qquad
\lambda_k(s)=\frac{\Gamma\!\left(k+\frac d2+s\right)}
{\Gamma\!\left(k+\frac d2-s\right)}.\;}
\tag{1.2}
\]
In particular \(P_s(1)=\lambda_0(s)=\Gamma(d/2+s)/\Gamma(d/2-s)\) (the fractional \(Q\)-curvature of the round sphere).

**Weyl/conformal covariance.** For \(s\in(0,d/2)\) and \(h_u=u^{4/(d-2s)}h\), \(u>0\),
\[
P_s^{h_u}(\phi)=u^{-(d+2s)/(d-2s)}\,P_s^h\!\left(u\,\phi\right).
\tag{1.3}
\]
Equivalently, if \(\varphi^*h=e^{2\omega}h\) is a conformal diffeomorphism, then
\[
P_s\bigl(e^{(d/2-s)\omega}\phi\circ\varphi\bigr)
=e^{(d/2+s)\omega}\,(P_s\phi)\circ\varphi .
\tag{1.4}
\]
(Equation (1.4) is the form we use in §2; it is (1.3) rewritten for pullbacks.)

**Special values.**
* \(s=1\): \(P_1^{S^d}=-\Delta_{S^d}+\frac{d(d-2)}4\), the conformal (Yamabe) Laplacian. Only for \(d=2\) does this coincide with \(-\Delta_{S^2}\).
* \(s=1/2\): \(P_{1/2}^{S^d}=\mathcal A=\sqrt{-\Delta_{S^d}+((d-1)/2)^2}\). For \(d=1\), \(P_{1/2}^{S^1}=(-\Delta_{S^1})^{1/2}=|D|\).
* Integer \(s=k\in\{1,\dots\}\): \(P_k^{S^d}\) is local and equals the GJMS operator of order \(2k\), with the factorization
\[
P_k^{S^d}=\prod_{j=1}^k\left[-\Delta_{S^d}
+\left(\frac d2+j-1\right)\left(\frac d2-j\right)\right]
\tag{1.5}
\]
(valid in particular for \(k\le d/2\) in even \(d\), and as the natural continuation otherwise; see Graham–Jenne–Mason–Sparling 1992, Graham–Zworski 2003, Branson 1995, González 2016/2017).

### 1.2 Positivity strip and negative modes

From (1.2) and the sign of the Gamma function:

**Proposition 1.1 (positivity/no-positivity).**
1. If \(-d/2<s<d/2\), then \(\lambda_k(s)>0\) for every \(k\ge0\), so \(P_s^{S^d}\) is positive definite on \(C^\infty(S^d)\).
2. If \(s=d/2\), then \(\lambda_0(s)=0\) and \(\lambda_k(s)=k(k+1)\cdots(k+d-1)>0\) for \(k\ge1\); the kernel is the constants.
3. If \(d/2<s<d/2+1\), then \(\lambda_0(s)<0\) while \(\lambda_k(s)>0\) for all \(k\ge1\); \(P_s^{S^d}\) has exactly one negative eigenvalue, on the constants, equal to \(\Gamma(d/2+s)/\Gamma(d/2-s)<0\).
4. For \(s=-d/2\), \(P_{-d/2}\) has a pole at the constant mode (\(\Gamma(0)\) in the numerator); the natural power \(P_{-d/2}\) is not a bounded operator on \(L^2(S^d)\).

**Concrete cases.**
* \(d=1\): \(P_s^{S^1}\) has \(\lambda_0(s)=\Gamma(1/2+s)/\Gamma(1/2-s)\). For \(s\in(1/2,1)\) this is negative (at \(s=1\), \(\lambda_0=-1/4\)), although \(\lambda_k(s)>0\) for all \(|k|\ge1\). Thus the conformal fractional Laplacian of order \(2s>1\) on \(S^1\) is not positive.
* \(d=2\): \(\lambda_0(s)=\Gamma(1+s)/\Gamma(1-s)>0\) for \(0<s<1\), vanishes at \(s=1\), and \(P_1=-\Delta_{S^2}\).
* \(d=3\): \(P_1=-\Delta_{S^3}+3/4\), so the constant mode is \(+3/4>0\) (positive scalar curvature of the round sphere); \(d/2=3/2\) is the first zero.
* \(d=4\): \(P_1=-\Delta_{S^4}+2\), constant mode \(2>0\); \(d/2=2\) is the zero mode.

This is an exact spectral obstruction to using \(P_s\) as a positive kinetic operator or as a covariance operator on \(S^d\) outside \(|s|<d/2\). On \(\mathbb R^d\), by contrast, \((-\Delta)^s\) has symbol \(|\xi|^{2s}>0\) for every real \(s\); the loss of positivity is a curvature/compactness effect of the conformally covariant completion.

### 1.3 Stereographic formula

Let \(n\in S^d\) and use stereographic coordinates \(x\in\mathbb R^d\) with \(n=(\frac{2x}{1+|x|^2},\frac{|x|^2-1}{1+|x|^2})\) (the base point of this parametrization is \(-e_{d+1}\); the opposite-pole convention gives the same formula). With
\[
\Omega(x):=1-n_{d+1}=\frac{2}{1+|x|^2},\qquad g_{S^d}=\Omega^2\delta,
\]
conformal covariance (1.3) gives
\[
\boxed{\;P_s^{S^d}=\Omega^{-(d/2+s)}(-\Delta_{\mathbb R^d})^s
\Omega^{d/2-s}.\;}
\tag{1.6}
\]
For \(s=1\) this identity says
\(\Omega^{-(d/2+1)}(-\Delta)\Omega^{d/2-1}=-\Delta_{S^d}+d(d-2)/4\), which is the classical conformal Laplacian identity; for \(d=2\), \(P_1^{S^2}=\Omega^{-2}(-\Delta)=-\Delta_{S^2}\).

### 1.4 The exact integral kernel on \(S^d\)

On \(\mathbb R^d\), for \(\Delta\in(0,d)\) (and \(\Delta\ne d/2\)), the operator
\(P_{\Delta-d/2}^{\mathbb R^d}=(-\Delta)^{\Delta-d/2}\) has the Riesz kernel
\[
\boxed{\;
\bigl((-\Delta)^{\Delta-d/2}f\bigr)(x)
=\kappa_{d,\Delta}\int_{\mathbb R^d}|x-y|^{-2\Delta}f(y)\,dy,
\qquad
\kappa_{d,\Delta}:=\frac{\Gamma(\Delta)}
{\pi^{d/2}\,2^{\,d-2\Delta}\,\Gamma(d/2-\Delta)} .
\;}
\tag{1.7}
\]
For \(0<\Delta<d/2\) the integral is ordinary; for \(\Delta\ge d/2\) it is understood as the analytic continuation (Hadamard finite part) from \(\Delta<d/2\). The constant is fixed by the Fourier transform
\[
\int_{\mathbb R^d}e^{-i\xi\cdot x}|x|^{-2\Delta}\,dx
=\frac{\pi^{d/2}2^{\,d-2\Delta}\Gamma(d/2-\Delta)}{\Gamma(\Delta)}
|\xi|^{2\Delta-d}.
\tag{1.8}
\]

**Theorem 1.2 (sphere kernel).** For \(\Delta\in(0,d)\), \(\Delta\ne d/2\), the integral kernel of
\(P_{\Delta-d/2}^{S^d}\) with respect to the round measure \(d\sigma\) is
\[
\boxed{\;
K_{S^d}(n,m)=\kappa_{d,\Delta}\,[2\sin(\theta/2)]^{-2\Delta},
\qquad n\cdot m=\cos\theta.
\;}
\tag{1.9}
\]
At \(\Delta=d/2\) the distributional limit is the identity kernel:
\[
\lim_{\Delta\to d/2}\kappa_{d,\Delta}[2\sin(\theta/2)]^{-2\Delta}
=\delta_{S^d}(n,m)
\tag{1.10}
\]
(with respect to \(d\sigma\)); correspondingly \(P_0^{S^d}=\mathrm{Id}\).

**Proof.** Use (1.6) and convert the flat kernel (1.7) to the round measure. With \(g_{S^d}=\Omega^2\delta\), \(d\sigma=\Omega^d\,dy\), and \(f(y)=\phi(m)\) under stereographic projection,
\[
P_s^{S^d}\phi(n)
=\Omega(x)^{-a}\int_{\mathbb R^d}K_{\mathbb R^d}(x-y)\,
\Omega(y)^{b}\phi(m)\,dy,
\]
where \(a=d/2+s=\Delta\), \(b=d/2-s\), so \(\Omega(y)^{b-d}=\Omega(y)^{-a}\). Hence
\[
K_{S^d}(n,m)=\Omega(x)^{-a}\Omega(y)^{-a}\,
\kappa_{d,\Delta}|x-y|^{-2\Delta}.
\]
Now \(|n-m|^2=|x-y|^2\Omega(x)\Omega(y)\) (a direct substitution of the stereographic formula), so
\(|x-y|^{-2\Delta}=[\Omega(x)\Omega(y)]^{\Delta}[2\sin(\theta/2)]^{-2\Delta}\). Since \(a=\Delta\), the \(\Omega\)-factors cancel exactly and (1.9) follows. The limit (1.10) follows from (1.2) at \(s=0\) (or from the standard distributional limit of the Riesz kernel). ∎

**Consistency check.** Applying (1.9) to \(Y_k\) and using the Funk–Hecke formula gives
\[
\kappa_{d,\Delta}\int_{S^d}[2\sin(\theta/2)]^{-2\Delta}Y_k(m)\,d\sigma(m)
=\lambda_k(\Delta-d/2)Y_k(n),
\]
i.e.
\[
\boxed{\;
\int_{S^d}[2\sin(\theta/2)]^{-2\Delta}\frac{C_k^{(d-1)/2}(n\cdot m)}
{C_k^{(d-1)/2}(1)}\,d\sigma(m)
=\frac{\pi^{d/2}2^{d-2\Delta}\Gamma(d/2-\Delta)}{\Gamma(\Delta)}
\frac{\Gamma(k+\Delta)}{\Gamma(k+d-\Delta)} .
\;}
\tag{1.11}
\]
Formula (1.11) was checked numerically to \(2.7\times10^{-26}\) relative accuracy for \(d=2,3,4\), several \(\Delta\) below and above \(d/2\), and \(k=0,1,2,4\); see §6.

---

## 2. No-go: the spectral fractional Laplacian is not conformally covariant

### 2.1 Conformal covariance as principal-series intertwining

Let \(\varphi\) be a conformal diffeomorphism of \((S^d,g)\) with \(\varphi^*g=e^{2\omega}g\). For \(h\in\mathbb R\), define the spherical principal-series action
\[
(\pi_h(\varphi)f)(x):=e^{h\omega(x)}f(\varphi(x)).
\]
Infinitesimally, for a conformal Killing field \(X=\sin\theta\,\partial_\theta\) on \(S^d\) (with \(\theta\) the polar angle, \(t=\cos\theta\)), one has \(\mathcal L_X g=2\cos\theta\,g\), and the generator on densities of weight \(h\) is
\[
L_h:=\sin\theta\,\partial_\theta+h\cos\theta
=-(1-t^2)\frac{d}{dt}+h\,t .
\tag{2.1}
\]
Equation (1.4) says precisely that a conformally covariant operator \(P\) of order \(2s\) and weight \((d/2-s)\) satisfies
\[
P_s\,\pi_{d/2-s}(\varphi)=\pi_{d/2+s}(\varphi)\,P_s,
\qquad\text{equivalently}\qquad
P_s L_{h_-}=L_{h_+}P_s,
\tag{2.2}
\]
where
\[
h_-:=\frac d2-s,\qquad h_+:=\frac d2+s .
\tag{2.3}
\]

### 2.2 Action of \(L_h\) on zonal harmonics

Let \(\lambda=(d-1)/2\) and let \(C_k^\lambda(t)\) be the Gegenbauer polynomial (the zonal spherical harmonic of degree \(k\)), normalized by \(C_k^\lambda(1)=\binom{k+d-2}{k}\), so that \(-\Delta_{S^d}C_k^\lambda=k(k+d-1)C_k^\lambda\). Using the standard identities
\[
(1-t^2)\frac{d}{dt}C_k^\lambda=-k\,t\,C_k^\lambda+(k+2\lambda-1)C_{k-1}^\lambda,
\]
\[
t\,C_k^\lambda=\frac{k+1}{2(k+\lambda)}C_{k+1}^\lambda
+\frac{k+2\lambda-1}{2(k+\lambda)}C_{k-1}^\lambda,
\]
one gets the exact recurrence
\[
\boxed{\;
L_hC_k^\lambda=A_k(h)C_{k+1}^\lambda+B_k(h)C_{k-1}^\lambda,
\;}
\tag{2.4}
\]
where
\[
A_k(h)=\frac{(k+h)(k+1)}{2(k+\lambda)},\qquad
B_k(h)=\frac{(k+2\lambda-1)(h-k-2\lambda)}{2(k+\lambda)} .
\tag{2.5}
\]
For \(d\ge2\), \(\lambda=(d-1)/2>0\), and (2.4)–(2.5) were verified symbolically for \(k=1,\dots,6\) in `verify.py`. A spectral multiplier \(A=m(-\Delta_{S^d})\) has eigenvalues \(m_k\) on \(\mathcal H_k\); for the rigidity theorem below it is enough to treat real \(m_k\) (for complex multipliers, apply the same relations to \(m_k\) and \(\bar m_k\)).

### 2.3 Rigidity of conformally covariant spectral multipliers

**Theorem 2.1 (all conformally covariant spectral multipliers are multiples of \(P_s\)).**
Let \(A=m(-\Delta_{S^d})\) be a spectral multiplier with eigenvalues \(m_k\) on \(\mathcal H_k\). Suppose \(A\) satisfies the intertwining relation (2.2) with \(h_\pm=d/2\pm s\). If \(s\notin\{d/2+1,d/2+2,\dots\}\) (in particular, for all \(0<s\le1\) with \(d\ge1\), except the separately treated \(s=d/2\)), then \(A=c\,P_s^{S^d}\) for some constant \(c\). At \(s=d/2\) the same conclusion holds with \(P_{d/2}\). At the exceptional values \(s=d/2+k\), \(k=1,2,\dots\), the meromorphic family \(P_s\) has a zero on \(\mathcal H_k\) and the space of intertwiners can jump; these values do not enter the applications below. If, in addition, \(A\) has principal symbol \(|\xi|^{2s}\) equal to that of \(P_s\), then \(c=1\) and \(A=P_s\).

**Proof for \(d\ge2\).** Insert (2.4) into \(A L_{h_-}C_k^\lambda=L_{h_+}A C_k^\lambda\):
\[
A_k(h_-)m_{k+1}C_{k+1}^\lambda+B_k(h_-)m_{k-1}C_{k-1}^\lambda
=A_k(h_+)m_kC_{k+1}^\lambda+B_k(h_+)m_kC_{k-1}^\lambda .
\]
Since the \(C_{k+1}^\lambda\) are linearly independent,
\[
A_k(h_-)m_{k+1}=A_k(h_+)m_k\qquad(k\ge0),
\tag{2.6}
\]
where for \(k=0\) the term \(B_0(h)m_{-1}\) is absent; explicitly (2.6) at \(k=0\) is \(h_-m_1=h_+m_0\). For \(k\ge1\) the coefficient \(A_k(h_-)\) is nonzero, and (2.6) gives
\[
m_k=m_0\prod_{j=0}^{k-1}\frac{j+h_+}{j+h_-}
=m_0\,\frac{\Gamma(k+h_+)\Gamma(h_-)}
{\Gamma(h_+)\Gamma(k+h_-)}
=m_0\,\frac{\Gamma(k+d/2+s)}{\Gamma(k+d/2-s)}
\frac{\Gamma(d/2-s)}{\Gamma(d/2+s)}
\]
provided \(h_-\ne0\), i.e. \(s\ne d/2\). Since \(\lambda_k(s)= \Gamma(k+d/2+s)/\Gamma(k+d/2-s)\) and \(\lambda_0(s)=\Gamma(d/2+s)/\Gamma(d/2-s)\), this is \(m_k=(m_0/\lambda_0(s))\lambda_k(s)\), so \(A=cP_s\) with \(c=m_0/\lambda_0(s)\). If \(h_-=0\) (\(s=d/2\)), the \(k=0\) relation gives \(h_+m_0=d\,m_0=0\), hence \(m_0=0\); for \(k\ge1\), (2.6) with \(h_-=0\) gives \(m_k=m_1\prod_{j=1}^{k-1}\frac{j+d}{j}=\frac{m_1}{d!}\frac{\Gamma(k+d)}{\Gamma(k)}\), so \(m_k=(m_1/\lambda_1(d/2))\lambda_k(d/2)\) and again \(A=cP_{d/2}\).

**Proof for \(d=1\).** Use the Fourier basis \(e^{ik\theta}\), \(k\in\mathbb Z\). With \(X=\sin\theta\,\partial_\theta\),
\[
L_h e^{ik\theta}=\frac12\bigl[(k+h)e^{i(k+1)\theta}+(h-k)e^{i(k-1)\theta}\bigr].
\tag{2.7}
\]
A rotation-invariant spectral multiplier has \(m_{-k}=m_k\). Intertwining gives, for all \(k\),
\[
(k+h_-)m_{k+1}=(k+h_+)m_k,\qquad (h_--k)m_{k-1}=(h_+-k)m_k .
\tag{2.8}
\]
For \(k\ge0\), the first relation is exactly the same recurrence as above with \(h_\pm=1/2\pm s\) and \(\lambda_k(s)=\Gamma(k+1/2+s)/\Gamma(k+1/2-s)\) (and \(m_{-k}=m_k\) extends it to negative \(k\)). If \(h_-\ne0\) (\(s\ne1/2\)), \(m_k=(m_0/\lambda_0(s))\lambda_k(s)\); if \(h_-=0\), then \(m_0=0\) and \(m_k=m_1\lambda_k(1/2)/\lambda_1(1/2)=m_1k\). Hence \(A=cP_s\). ∎

**Remark 2.2 (relation to Knapp–Stein).** For \(d\ge2\) Theorem 2.1 is an elementary version, in the spectral-multiplier class, of the standard fact that the space of continuous \(\mathrm{SO}(d+1,1)\)-intertwiners between the spherical principal series \(\pi_{d/2-s}\) and \(\pi_{d/2+s}\) is one-dimensional and generated by \(P_s\) (Knapp–Stein 1971; Branson 1995; Juhl 2009). The proof above avoids representation-theoretic machinery and gives explicit recurrence coefficients.

### 2.4 The no-go theorem for \(A_s=(-\Delta_{S^d})^s\)

**Theorem 2.3 (classification of conformally covariant spectral fractional Laplacians).**
For \(d\ge1\) and \(0<s\le1\), the spectral fractional Laplacian
\[
A_s:=(-\Delta_{S^d})^s,\qquad
A_sY_k=[k(k+d-1)]^sY_k,
\tag{2.9}
\]
is conformally covariant in the sense of (2.2) if and only if
\[
\boxed{\;(d,s)=(1,\tfrac12)\quad\text{or}\quad(d,s)=(2,1).\;}
\tag{2.10}
\]
In the strictly fractional range \(0<s<1\), the only case is \((d,s)=(1,1/2)\). In the two exceptional cases \(A_s=P_s\) exactly:
\[
(-\Delta_{S^1})^{1/2}=P_{1/2}^{S^1}=|D|,\qquad
-\Delta_{S^2}=P_1^{S^2}.
\tag{2.11}
\]

For orientation, the eigenvalues on \(\mathcal H_0,\mathcal H_1,\mathcal H_2\) show the mismatch explicitly:
\[
\begin{array}{c|c|c}
(d,s) & A_s=(-\Delta_{S^d})^s & P_s^{S^d}\\ \hline
(1,\tfrac12) & (0,1,2) & (0,1,2)\\
(2,\tfrac12) & (0,\sqrt2,\sqrt6) & (\tfrac12,\tfrac32,\tfrac52)\\
(3,\tfrac12) & (0,\sqrt3,\sqrt8) & (1,2,3)\\
(4,1) & (0,4,10) & (2,6,12).
\end{array}
\tag{2.11b}
\]
Only the first row is a conformally covariant spectral fractional Laplacian in the strictly fractional range \(0<s<1\).

**Proof.** For \(A_s\) the eigenvalues are \(m_k=[k(k+d-1)]^s\). In particular \(m_0=0\) and \(m_1=d^s>0\). Suppose \(A_s\) satisfies (2.2). By Theorem 2.1 it must be \(cP_s\).

*If \(s\ne d/2\):* the \(k=0\) relation \(h_-m_1=h_+m_0\) reads \((d/2-s)d^s=0\), impossible since \(d^s>0\) and \(s\ne d/2\). Equivalently, Theorem 2.1 gives \(c=m_0/\lambda_0(s)=0\), so \(m_1=0\), contradiction.

*If \(s=d/2\):* Theorem 2.1 gives \(m_k=c\lambda_k(d/2)\) with \(c=m_1/\lambda_1(d/2)=d^{d/2}/\Gamma(d+1)=d^{d/2}/d!\). Conformal covariance alone permits any \(c\in\mathbb R\); the requirement that \(A_s\) and \(P_{d/2}\) have the same principal symbol \(|\xi|^d\) forces \(c=1\). Thus we need
\[
d^{d/2}=d!\,.
\tag{2.12}
\]
For \(d=1\) and \(d=2\), (2.12) holds: \(1=1\), \(2=2\). For \(d\ge3\), put \(r_d=d^{d/2}/d!\). Then \(r_3=3^{3/2}/6<1\) and
\[
\frac{r_{d+1}}{r_d}
=\frac{(d+1)^{(d+1)/2}/(d+1)!}{d^{d/2}/d!}
=\frac{(1+1/d)^{d/2}}{\sqrt{d+1}}<1
\]
because \((1+1/d)^d<e<d+1\) for \(d\ge3\). Hence \(r_d<1\) for all \(d\ge3\), i.e. \(d^{d/2}<d!\), and (2.12) fails. This proves (2.10). In the two surviving cases the eigenvalues agree term by term: for \((d,s)=(1,1/2)\), \([k(k+0)]^{1/2}=|k|=\Gamma(|k|+1)/\Gamma(|k|)=\lambda_k(1/2)\); for \((d,s)=(2,1)\), \(k(k+1)=\Gamma(k+2)/\Gamma(k)=\lambda_k(1)\). ∎

### 2.5 Explicit defect formulas

The failure of covariance of \(A_s\) is not merely nonexistence; it has an explicit local defect.

For \(d\ge2\) on zonal harmonics, using (2.4)–(2.5),
\[
\boxed{\;
D_sC_k^\lambda:=\bigl(A_sL_{h_-}-L_{h_+}A_s\bigr)C_k^\lambda
=\delta^+_k(s)C_{k+1}^\lambda+\delta^-_k(s)C_{k-1}^\lambda,
\;}
\tag{2.13}
\]
with
\[
\delta^+_k(s)=A_k(h_-)[(k+1)(k+d)]^s-A_k(h_+)[k(k+d-1)]^s,
\]
\[
\delta^-_k(s)=B_k(h_-)[(k-1)(k+d-2)]^s
-B_k(h_+)[k(k+d-1)]^s
\]
(for \(k=0\), the second term is absent and \([k(k+d-1)]^s|_{k=0}=0\)).
For \(d\ge2\), on the constant function \(C_0^\lambda=1\), using \(t=\cos\theta=C_1^\lambda/(d-1)\):
\[
\boxed{\;
D_s\,1=\left(\frac d2-s\right)d^s\,t
=\frac{(d/2-s)d^s}{d-1}\,C_1^\lambda .
\;}
\tag{2.14}
\]
(The expression \(D_s1=(d/2-s)d^s\cos\theta\) remains valid for \(d=1\); the Fourier-basis formula (2.16) below gives it. The division by \(d-1\) is used only for \(d\ge2\).) Thus the defect vanishes on constants exactly at the critical order \(s=d/2\) (for every \(d\ge1\); for \(d=1\) use (2.16)). At \(s=d/2\), the degree-one test gives (for \(d\ge2\))
\[
\boxed{\;
D_{d/2}C_1^\lambda
=\frac{2}{d+1}\Bigl([2(d+1)]^{d/2}-(d+1)d^{d/2}\Bigr)C_2^\lambda .
\;}
\tag{2.15}
\]
(The degree-zero term vanishes because \(B_1(d)=0\), so (2.15) is exact.) The coefficient of \(C_2^\lambda\) is nonzero precisely for \(d\ge3\); see `verify.py` where the values of
\(\chi_d:=[2(d+1)]^{d/2}-(d+1)d^{d/2}\) are \(0,0,1.843,20,163.4,1232,9124,6.811\times10^4\) for \(d=1,\dots,8\).
For \(d=1\), in the Fourier basis (2.7),
\[
D_s e^{ik\theta}=\frac12\bigl[(k+h_-)|k+1|^{2s}-(k+h_+)|k|^{2s}\bigr]e^{i(k+1)\theta}
+\frac12\bigl[(h_--k)|k-1|^{2s}-(h_+-k)|k|^{2s}\bigr]e^{i(k-1)\theta},
\tag{2.16}
\]
and on \(k=0\) this equals \(\frac12(1/2-s)(e^{i\theta}+e^{-i\theta})\), nonzero for \(s\ne1/2\). At \(s=1/2\), \(A_{1/2}=P_{1/2}=|D|\) and the defect vanishes identically.

*Remark:* Formula (2.15) is an exact identity: at \(s=d/2\) one has \(h_-=0,h_+=d\), and \(B_1(d)=0\); the \(C_0^\lambda\) term in \(L_hC_1^\lambda\) therefore vanishes on the right-hand side as well. The nonvanishing \(C_2^\lambda\) coefficient proves failure of conformal covariance for every \(d\ge3\) even at the critical order \(s=d/2\).

### 2.6 Flat-space versus sphere: what is and is not a no-go

The operator \((-\Delta_{\mathbb R^d})^s=P_s^{\mathbb R^d}\) **is** conformally covariant on flat space: under a conformal diffeomorphism \(\varphi\) of \(\mathbb R^d\) (dilations, translations, rotations, special conformal transformations) with \(\varphi^*\delta=e^{2\omega}\delta\),
\[
(-\Delta)^s\bigl(e^{(d/2-s)\omega}f\circ\varphi\bigr)
=e^{(d/2+s)\omega}\bigl((-\Delta)^sf\bigr)\circ\varphi .
\tag{2.17}
\]
Consequently the free nonlocal scalar action \(S=\frac12\int_{\mathbb R^d}\phi(-\Delta)^s\phi\) is classically conformally invariant in any \(d\) at the level of this free kinetic term; this is the flat-space conformal symmetry discussed by Rajabpour (2011) and Paulos–Rychkov–van Rees–Zan (2016). The no-go Theorem 2.3 concerns a different question: whether the **spectral fractional Laplacian of the round sphere metric** \((-\Delta_{S^d})^s\) is the conformally covariant operator on the curved sphere. It is not (except at the two critical pairs). One cannot infer the curved-space Weyl covariance of \(A_s\) from the flat-space Möbius covariance of \((-\Delta_{\mathbb R^d})^s\), because the stereographic conjugacy from \(\mathbb R^d\) to \(S^d\) is not unitary and produces the curvature terms in \(P_s\) (see (1.6)).

This distinction is also consistent with the long-range-Ising literature: the nonlocal flat-space theory may be conformal while lacking a local stress tensor (Paulos–Rychkov–van Rees–Zan 2016); on a curved sphere the Weyl-covariant operator is \(P_s\), not \(A_s\).

---

## 3. The shadow transform as a conformal fractional Laplacian

### 3.1 Definitions

In a \(d\)-dimensional Euclidean CFT, a scalar primary \(O_\Delta\) of scaling dimension \(\Delta\) has two-point function
\[
\langle O_\Delta(x)O_\Delta(0)\rangle=\frac{C_\Delta}{|x|^{2\Delta}}.
\]
The shadow transform is the conformal integral
\[
(T_\Delta O_\Delta)(x)
:=\int_{\mathbb R^d}\frac{O_\Delta(y)}{|x-y|^{2(d-\Delta)}}\,d^dy
\tag{3.1}
\]
(with analytic continuation/convergence understood when \(\Delta\ge d/2\)), normalized so that the composite has dimension \(d-\Delta\). The normalization of \(T_\Delta\) is convention-dependent; the following normalized operator is canonical because it is defined by the spectral calculus of \(P_s\) on the sphere:
\[
\boxed{\;S_\Delta:=P_{d/2-\Delta}^{S^d}\;}\qquad (0<\Delta<d).
\tag{3.2}
\]
On \(\mathbb R^d\), \(S_\Delta^{\mathbb R^d}=(-\Delta)^{d/2-\Delta}\).

### 3.2 Exact shadow/covariance identities

Define the integral operator \(K_\Delta\) with the CFT two-point kernel:
\[
\boxed{\;K_\Delta:=P_{\Delta-d/2}^{S^d}\;}\qquad (0<\Delta<d).
\tag{3.3}
\]
By Theorem 1.2 its kernel w.r.t. round measure is
\[
K_\Delta(n,m)=\kappa_{d,\Delta}[2\sin(\theta/2)]^{-2\Delta},
\tag{3.4}
\]
and on \(\mathbb R^d\) its kernel is \(\kappa_{d,\Delta}|x-y|^{-2\Delta}\).

**Theorem 3.1 (shadow = inverse covariance = conformal fractional Laplacian).**
Let \(0<\Delta<d\). Then:
1. \(S_\Delta\) and \(K_\Delta\) are positive self-adjoint operators on \(L^2(S^d)\) (eigenvalues \(\Gamma(k+d-\Delta)/\Gamma(k+\Delta)>0\) and \(\Gamma(k+\Delta)/\Gamma(k+d-\Delta)>0\), respectively), and
\[
\boxed{\;S_\Delta=K_\Delta^{-1}=P_{d/2-\Delta}^{S^d}.\;}
\tag{3.5}
\]
2. The raw integral (3.1) is
\[
(T_\Delta f)(x)=\kappa_{d,d-\Delta}^{-1}\,
\bigl(P_{d/2-\Delta}^{\mathbb R^d}f\bigr)(x)
\tag{3.6}
\]
on \(\mathbb R^d\), and the same relation holds on \(S^d\) with \(d^dy\) replaced by \(d\sigma\).
3. The inverse shadow property holds exactly:
\[
\boxed{\;S_{d-\Delta}S_\Delta
=P_{\Delta-d/2}^{S^d}P_{d/2-\Delta}^{S^d}=\mathrm{Id}.\;}
\tag{3.7}
\]
4. In a generalized free scalar field of dimension \(\Delta\), the two-point kernel is proportional to \(K_\Delta\) (we normalize it as \(K_\Delta\)); the shadow field \(S_\Delta O_\Delta\) has covariance
\[
S_\Delta K_\Delta S_\Delta=S_\Delta,
\tag{3.8}
\]
which is the two-point kernel of a primary of dimension \(d-\Delta\). Thus \(S_\Delta\) maps the covariance \(K_\Delta\) to the covariance \(K_{d-\Delta}=S_\Delta\).
5. For \(0<\Delta<d\) the normalized shadow operator \(S_\Delta\) is positive definite on \(C^\infty(S^d)\). Its order is \(d-2\Delta\), which is positive (a fractional Laplacian) for \(\Delta<d/2\), zero for \(\Delta=d/2\), and negative (a Riesz potential/fractional integral) for \(\Delta>d/2\).

**Proof.** From (1.2),
\[
\lambda_k(d/2-\Delta)=\frac{\Gamma(k+\Delta)}{\Gamma(k+d-\Delta)},\qquad
\lambda_k(\Delta-d/2)=\frac{\Gamma(k+d-\Delta)}{\Gamma(k+\Delta)},
\]
so the eigenvalues are positive for \(0<\Delta<d\) and multiply to 1; (3.5) and (3.7) follow. The kernel of \(P_{d/2-\Delta}\) is (3.4) with \(\Delta\) replaced by \(d-\Delta\):
\[
\kappa_{d,d-\Delta}=\frac{\Gamma(d-\Delta)}
{\pi^{d/2}2^{d-2(d-\Delta)}\Gamma(\Delta-d/2)}
=\frac{\Gamma(d-\Delta)}
{\pi^{d/2}2^{2\Delta-d}\Gamma(\Delta-d/2)} .
\]
Comparing with (3.1) gives (3.6). Equation (3.8) is immediate from (3.5). ∎

**Remarks.**
* Equation (3.5) is the precise operator-theoretic content of the common statement that “the shadow transform is a fractional Laplacian”: the normalized shadow operator is \(P_{d/2-\Delta}\), and it is the inverse of the operator \(P_{\Delta-d/2}\) whose integral kernel is the CFT two-point function.
* The equivalence is stated for scalar primaries; spinning shadows require spinor/tensor fractional operators.
* The normalization constant \(\kappa_{d,d-\Delta}^{-1}\) is explicit and matches the Riesz potential constant (1.8). In particular, the raw integral (3.1) for \(d=1\), \(\Delta=3/4\), has kernel \(|x|^{-1/2}\) and equals \(\sqrt{2\pi}\,P_{-1/4}^{\mathbb R}=\sqrt{2\pi}\,(-\Delta)^{-1/4}\) — a positive fractional integral, as it must be.

### 3.3 The one-dimensional case in full

For \(d=1\), \(P_s^{S^1}\) is diagonal in the Fourier basis \(e^{ik\theta}\), \(k\in\mathbb Z\), with
\[
P_s^{S^1}e^{ik\theta}
=\frac{\Gamma(|k|+\frac12+s)}{\Gamma(|k|+\frac12-s)}e^{ik\theta}.
\tag{3.9}
\]
For \(\Delta\in(0,1)\), setting \(s=\Delta-\frac12\),
\[
K_\Delta e^{ik\theta}
=\frac{\Gamma(|k|+\Delta)}{\Gamma(|k|+1-\Delta)}e^{ik\theta},
\qquad
S_\Delta e^{ik\theta}
=\frac{\Gamma(|k|+1-\Delta)}{\Gamma(|k|+\Delta)}e^{ik\theta}.
\tag{3.10}
\]
The kernel identity (3.4) becomes the classical Fourier series
\[
\boxed{\;
\kappa_{1,\Delta}[2\sin(\theta/2)]^{-2\Delta}
=\frac{1}{2\pi}\sum_{k\in\mathbb Z}
\frac{\Gamma(|k|+\Delta)}{\Gamma(|k|+1-\Delta)}e^{ik\theta},
\quad
\kappa_{1,\Delta}=\frac{\Gamma(\Delta)}
{\sqrt{\pi}\,2^{1-2\Delta}\Gamma(1/2-\Delta)} .
\;}
\tag{3.11}
\]
For \(0<\Delta<1/2\) the function \([2\sin(\theta/2)]^{-2\Delta}\) is integrable and its Fourier coefficients are
\[
\int_0^{2\pi}[2\sin(\theta/2)]^{-2\Delta}e^{-ik\theta}\frac{d\theta}{2\pi}
=\frac{\Gamma(1-2\Delta)\sin(\pi\Delta)}{\pi}
\frac{\Gamma(|k|+\Delta)}{\Gamma(|k|+1-\Delta)};
\tag{3.12}
\]
using the duplication and reflection formulas one checks
\(\kappa_{1,\Delta}\,\Gamma(1-2\Delta)\sin(\pi\Delta)/\pi=(2\pi)^{-1}\), which proves (3.11). For \(\Delta>1/2\) both sides are distributions (analytic continuation from \(\Delta<1/2\)); at \(\Delta=1/2\) the limit is the delta kernel \((2\pi)^{-1}\sum_k e^{ik\theta}\), corresponding to \(P_0=\mathrm{Id}\). Formula (3.11) was checked numerically to \(2\times 10^{-25}\) absolute accuracy in `verify.py`.

**One-dimensional generalized free field.** A Euclidean generalized free scalar \(O_\Delta\) on \(S^1\) with two-point function
\(\langle O_\Delta(\theta)O_\Delta(0)\rangle=C_\Delta[2\sin(\theta/2)]^{-2\Delta}\) has covariance \(C_\Delta[2\sin(\theta/2)]^{-2\Delta}=(C_\Delta/\kappa_{1,\Delta})K_\Delta\), proportional to \(K_\Delta\); its Fourier-mode weights are proportional to the positive numbers (3.10) for all \(\Delta\in(0,1)\). The shadow \(S_\Delta O_\Delta\) has two-point function proportional to \([2\sin(\theta/2)]^{-2(1-\Delta)}\), as follows from (3.8) and (3.4).

**Positivity outside the strip.** For \(\Delta\notin(0,1)\) the operator \(P_{1/2-\Delta}^{S^1}\) leaves the positivity strip of Proposition 1.1. For example, if \(\Delta\in(-1/2,0)\cup(1,3/2)\) then \(s=1/2-\Delta\in(1/2,1)\) or \((-1,-1/2)\), and \(\lambda_0(s)=\Gamma(1/2+s)/\Gamma(1/2-s)\) is negative or singular; hence the naive shadow integral cannot be positive definite there. The physical shadow strip \(0<\Delta<d\) is exactly the range where \(S_\Delta>0\).

### 3.4 The two-dimensional case and nontrivial spectral check

For \(d=2\), the naive spectral fractional Laplacian and \(P_s\) already differ at \(s=1/2\):
\[
A_{1/2}=(-\Delta_{S^2})^{1/2}:\quad k(k+1)\mapsto\sqrt{k(k+1)},\qquad
P_{1/2}:\quad k(k+1)\mapsto k+\frac12 .
\tag{3.13}
\]
They even differ on constants (\(0\) vs \(1/2\)). Thus on \(S^2\), \(P_{1/2}=(-\Delta_{S^2}+1/4)^{1/2}\) is the first-order conformal operator (the square root of the shifted Laplacian, i.e. the boundary Dirichlet-to-Neumann operator of the ball up to normalization), while the spectral fractional Laplacian \((-\Delta_{S^2})^{1/2}\) is a different, non-conformally-covariant operator.

---

## 4. AdS boundary operators: a free bulk scalar gives \(P_\nu\)

### 4.1 Bulk scalar in Euclidean AdS

Let \(\mathbb H^{d+1}=\{z>0,\ x\in\mathbb R^d\}\) with metric
\(ds^2=z^{-2}(dz^2+dx^2)\). Consider the quadratic Euclidean action for a real scalar field \(\Phi\) of mass \(m\),
\[
S[\Phi]=\frac12\int_{\mathbb H^{d+1}}\sqrt g\,\bigl(g^{MN}\partial_M\Phi\partial_N\Phi+m^2\Phi^2\bigr).
\tag{4.1}
\]
Define
\[
\nu:=\sqrt{m^2+\frac{d^2}{4}}\ge0,\qquad \Delta:=\frac d2+\nu .
\tag{4.2}
\]
The equation of motion is \((-\Box_{\mathbb H^{d+1}}+m^2)\Phi=0\). For a plane-wave boundary profile \(e^{ik\cdot x}\) the regular-at-\(z=\infty\) solution is
\[
\widehat\Phi(z,k)=A_\nu\,z^{d/2}|k|^\nu K_\nu(|k|z)\,
\widehat\phi_0(k),
\qquad
A_\nu:=\frac{2^{1-\nu}}{\Gamma(\nu)} .
\tag{4.3}
\]
For non-integer \(\nu\), the small-\(z\) expansion is
\[
K_\nu(y)=\frac12\Gamma(\nu)\Bigl(\frac y2\Bigr)^{-\nu}
+\frac12\Gamma(-\nu)\Bigl(\frac y2\Bigr)^{\nu}
+O\bigl(y^{2-\nu},y^{2+\nu}\bigr),
\tag{4.4}
\]
so
\[
\widehat\Phi(z,k)
=z^{d-\Delta}\widehat\phi_0(k)
+B_\nu\,|k|^{2\nu}z^{\Delta}\widehat\phi_0(k)+O(z^{\Delta+2}),
\qquad
B_\nu:=2^{-2\nu}\frac{\Gamma(-\nu)}{\Gamma(\nu)} .
\tag{4.5}
\]
Thus \(\phi_0\) is the coefficient of the source branch \(z^{d-\Delta}\), and \(B_\nu|k|^{2\nu}\phi_0\) is the coefficient of the normalizable branch \(z^\Delta\). In the standard quantization window \(0<\nu<d/2\) (equivalently \(d/2<\Delta<d\)), \(d-\Delta=d/2-\nu>0\), so the source branch vanishes at the boundary; for \(d\ge2\) this holds for all \(0<\nu<1\), while for \(d=1\) it requires \(\nu<1/2\).

The position-space propagator obtained from (4.3) is the standard bulk-to-boundary propagator
\[
K_\Delta(z,x;y)
=\frac{\Gamma(\Delta)}{\pi^{d/2}\Gamma(\nu)}
\left(\frac{z}{z^2+|x-y|^2}\right)^{\Delta},
\tag{4.6}
\]
which satisfies \(\lim_{z\to0}z^{\Delta-d}\int_{\mathbb R^d}K_\Delta(z,x;y)\phi_0(y)\,dy=\phi_0(x)\) in the distributional sense (for \(z\to0\), \(\int K_\Delta(z,x;y)dy=z^{d-\Delta}\) exactly).

### 4.2 Exact boundary term

We now compute the on-shell action in the convention in which the Euclidean generating functional is \(W=-\log Z=S_{\rm on-shell}\) after subtracting local counterterms. With a cutoff at \(z=\varepsilon>0\), the on-shell boundary term is
\[
S_{\rm bdy}(\varepsilon)
=-\frac12\,\varepsilon^{1-d}\int_{\mathbb R^d}\Phi(\varepsilon,x)\,
\partial_\varepsilon\Phi(\varepsilon,x)\,dx .
\tag{4.7}
\]
(The sign is fixed by the outward unit normal \(n=-\varepsilon\partial_\varepsilon\) at \(z=\varepsilon\) and \(\sqrt h=\varepsilon^{-d}\).) In momentum space and for fixed nonzero \(k\), using (4.5),
\[
\Phi(\varepsilon,k)
=\varepsilon^{d-\Delta}\phi_0(k)+B_\nu k^{2\nu}\varepsilon^\Delta\phi_0(k)+\cdots
\]
Writing \(f(\varepsilon)=\varepsilon^{d-\Delta}+B_\nu k^{2\nu}\varepsilon^\Delta\), one has the exact expansion
\[
-\frac12\varepsilon^{1-d}f(\varepsilon)f'(\varepsilon)
=-\frac{d-\Delta}{2}\varepsilon^{-2\nu}
-\frac{d\,B_\nu}{2}k^{2\nu}
-\frac{\Delta B_\nu^2}{2}k^{4\nu}\varepsilon^{2\nu},
\]
so, integrating over \(k\),
\[
S_{\rm bdy}(\varepsilon)
=-\frac12\varepsilon^{1-d}\int\frac{d^dk}{(2\pi)^d}
\widehat\Phi(\varepsilon,k)\partial_\varepsilon
\widehat\Phi(\varepsilon,-k)
\]
\[
=\frac12\int\frac{d^dk}{(2\pi)^d}|\widehat\phi_0(k)|^2
\left[-\frac{d-\Delta}{\varepsilon^{2\nu}}
-d\,B_\nu\,k^{2\nu}
-\Delta B_\nu^2\,k^{4\nu}\varepsilon^{2\nu}\right].
\tag{4.8}
\]
Thus the counterterm \(+\frac{d-\Delta}{2}\varepsilon^{-2\nu}\int|\widehat\phi_0|^2\) removes the power divergence, and the finite part is
\[
\boxed{\;
W_{\rm ren}
=\frac12\int\frac{d^dk}{(2\pi)^d}
\widehat\phi_0(k)\widehat\phi_0(-k)\,
\mathcal N_\nu\,|k|^{2\nu}+\text{(local contact terms)},
\;}
\tag{4.9}
\]
where
\[
\boxed{\;
\mathcal N_\nu:=-\,d\,2^{-2\nu}\frac{\Gamma(-\nu)}{\Gamma(\nu)}
>0\qquad(0<\nu<1).
\;}
\tag{4.10}
\]
Equivalently, in position space the nonlocal quadratic kernel is
\[
\boxed{\;
K_{\rm bdy}(x-y)
=-\,\frac{d\,\Gamma(\Delta)}{\pi^{d/2}\Gamma(\nu)}
\,\frac1{|x-y|^{2\Delta}},
\qquad \Delta=\frac d2+\nu,
\;}
\tag{4.11}
\]
because the kernel of \(P_\nu^{\mathbb R^d}=(-\Delta)^\nu\) is
\(\kappa_{d,\Delta}|x-y|^{-2\Delta}\) and
\(\mathcal N_\nu\kappa_{d,\Delta}=-d\Gamma(\Delta)/(\pi^{d/2}\Gamma(\nu))\).
For \(0<\nu<1\), \(\mathcal N_\nu>0\) while \(\kappa_{d,\Delta}\) has the sign of \(\Gamma(d/2-\Delta)=\Gamma(-\nu)\), which is negative; hence the product is the nonzero constant (4.11). The important exact statement is the operator identity
\[
\boxed{\;W_{\rm ren}=\frac12\mathcal N_\nu\langle\phi_0,P_\nu^{\mathbb R^d}\phi_0\rangle
+\text{local terms},\qquad \mathcal N_\nu\ne0.\;}
\tag{4.12}
\]

**Remark on normalization and sign.** The overall constant \(\mathcal N_\nu\) depends on the normalization of the bulk field and of the boundary operator, and the sign depends on the convention \(W=\pm S_{\rm on-shell}\). The coefficient \(B_\nu\) in the expansion (4.5) is unambiguous; the holographic two-point function in the standard dictionary is proportional to \(B_\nu|k|^{2\nu}\), with a convention-dependent factor (compare Witten 1998, La Nave–Phillips 2019, and standard holographic renormalization). What is independent of these conventions is that the boundary quadratic kernel is a nonzero scalar multiple of the conformal fractional Laplacian \(P_\nu\), equivalently of the two-point function \(|x-y|^{-2\Delta}\). Formula (4.8)–(4.10) was checked numerically for \(d=1,2,3,4\) and \(\nu=0.3,0.5,0.75\) at \(z=10^{-7}\) (`verify.py`), with the expected \(O(z^{2\nu})\) approach.

### 4.3 The sphere and the GJMS interpolation

On the Poincaré ball \(B^{d+1}\) with boundary \(S^d\), the same computation is \(\mathrm{SO}(d+1)\)-covariant at the boundary. The unique (up to scale) conformally invariant scalar two-point kernel of dimension \(\Delta\) on \(S^d\) is \([2\sin(\theta/2)]^{-2\Delta}\), and it agrees near a boundary point with the flat kernel \(|x-y|^{-2\Delta}\). By Theorem 1.2 it is exactly the kernel of \(P_{\Delta-d/2}^{S^d}=P_\nu^{S^d}\):
\[
\boxed{\;K_{\rm bdy}^{S^d}(\theta)
\propto [2\sin(\theta/2)]^{-2\Delta}
\propto K_{P_\nu^{S^d}}(\theta),\qquad \nu=\Delta-\frac d2.\;}
\tag{4.13}
\]
For non-integer \(\nu\) this is a nonlocal pseudodifferential operator of order \(2\nu\); for integer \(\nu=k\), \(P_k^{S^d}\) is the local GJMS operator (1.5). In particular:
* \(\nu=1\): \(P_1^{S^d}=-\Delta_{S^d}+d(d-2)/4\) (local second order); for \(\nu=1\) the bulk mass is \(m^2=1-d^2/4\);
* \(\nu\to0\): \(P_0=\mathrm{Id}\), \(\Delta=d/2\) (the Breitenlohner–Freedman value \(m^2=-d^2/4\)); the bulk mode expansion has a logarithm and the boundary kernel is contact/renormalized;
* for \(\nu\in(0,1)\) the boundary operator is nonlocal of order \(2\nu\).

### 4.4 AdS/CFT corollary of the no-go theorem

Combining Theorem 2.3 with the bulk computation gives:

**Corollary 4.1 (naive spectral boundary operator fails the conformal Ward identities).**
Let \(d\ge1\). Suppose one replaces the holographic boundary quadratic kernel \(P_\nu^{S^d}\) by the spectral fractional Laplacian \((-\Delta_{S^d})^\nu\). Then the resulting boundary kernel is not conformally covariant, hence does not satisfy the Euclidean conformal Ward identities of the boundary CFT, unless
\[
(d,\nu)=(1,\tfrac12)\quad\text{or}\quad(d,\nu)=(2,1).
\tag{4.14}
\]
In the range \(0<\nu<1\) only the first case survives. In particular, for \(d\ge2\) and \(0<\nu<1\) no spectral fractional Laplacian on the round sphere can be the boundary operator dual to a free bulk scalar in the standard quantization. This is a sharp obstruction to “putting a fractional Laplacian on the sphere” while retaining holographic conformal symmetry.

For \(0<\nu<d/2\) (equivalently \(d/2<\Delta<d\)), \(P_\nu^{S^d}\) is positive definite by Proposition 1.1, and the nonlocal boundary kernel is a nonzero multiple of this positive operator (the overall sign is fixed by the convention for \(W_{\rm ren}\)). For \(d/2<\nu<d/2+1\) (\(d\ge1\)), the constant mode eigenvalue \(\lambda_0(\nu)=\Gamma(d/2+\nu)/\Gamma(d/2-\nu)\) is negative (and its sign alternates as \(\nu\) crosses the poles \(d/2+1,d/2+2,\dots\)); then \(P_\nu^{S^d}\) is no longer a positive covariance/kinetic operator on \(S^d\), and the standard source branch \(z^{d-\Delta}\) is no longer decaying at the boundary. Thus the window \(0<\nu<d/2\) is the natural range for a positive Euclidean boundary Gaussian model on \(S^d\) in the standard quantization.

---

## 5. Prior art, repository comparison, and novelty statement

### 5.1 What is already known (primary sources)

A detailed bibliography is in `sources.md`. The key points are:

* **GJMS operators and conformal fractional Laplacians.** C. R. Graham, R. Jenne, L. J. Mason, G. A. J. Sparling, *Conformally invariant powers of the Laplacian I: Existence*, J. London Math. Soc. **46** (1992) 557–565, DOI [10.1112/jlms/s2-46.3.557](https://doi.org/10.1112/jlms/s2-46.3.557); C. R. Graham, M. Zworski, *Scattering matrix in conformal geometry*, Invent. Math. **152** (2003) 89–118, DOI [10.1007/s00222-002-0268-1](https://doi.org/10.1007/s00222-002-0268-1); S.-Y. A. Chang, M. d. M. González, *Fractional Laplacian in conformal geometry*, Adv. Math. **226** (2011) 1410–1432, DOI [10.1016/j.aim.2010.07.016](https://doi.org/10.1016/j.aim.2010.07.016); J. S. Case, S.-Y. A. Chang, *On fractional GJMS operators*, Comm. Pure Appl. Math. **69** (2016) 1017–1061, DOI [10.1002/cpa.21564](https://doi.org/10.1002/cpa.21564); A. Juhl, *Families of Conformally Covariant Differential Operators, Q-Curvature and Holography*, Birkhäuser 2009, DOI [10.1007/978-3-7643-9900-9](https://doi.org/10.1007/978-3-7643-9900-9); C. R. Graham, *Conformal powers of the Laplacian via stereographic projection*, SIGMA **3** (2007) 121, DOI [10.3842/SIGMA.2007.121](https://doi.org/10.3842/SIGMA.2007.121).
* **Exact sphere spectrum and kernel.** T. P. Branson, *Sharp inequalities, the functional determinant, and the complementary series*, Trans. Amer. Math. Soc. **347** (1995) 3671–3742, DOI [10.1090/S0002-9947-1995-1316845-2](https://doi.org/10.1090/S0002-9947-1995-1316845-2); M. d. M. González, *Recent progress on the fractional Laplacian in conformal geometry*, in *Recent Developments in Nonlocal Theory*, De Gruyter 2017, DOI [10.1515/9783110571561-008](https://doi.org/10.1515/9783110571561-008), arXiv:[1609.08988](https://arxiv.org/abs/1609.08988). These give \(P_s^{S^d}=\Gamma(\mathcal A+1/2+s)/\Gamma(\mathcal A+1/2-s)\), its eigenvalues, the \(Q\)-curvature \(Q_s=P_s(1)\), and singular-integral representations; the kernel formula (1.9) is a standard consequence of stereographic projection and the Riesz kernel.
* **Uniqueness of intertwiners.** A. W. Knapp, E. M. Stein, *Intertwining operators for semisimple groups*, Ann. of Math. **93** (1971) 489–578, DOI [10.2307/1970887](https://doi.org/10.2307/1970887). This is the representation-theoretic source of the one-dimensionality of the space of intertwiners, which underlies Theorem 2.1.
* **Spectral fractional Laplacian on the sphere.** P. L. De Nápoli, P. R. Stinga, *Fractional Laplacians on the sphere, the Minakshisundaram zeta function and semigroups*, Contemp. Math. **723** (2019), DOI [10.1090/conm/723/14545](https://doi.org/10.1090/conm/723/14545), arXiv:[1709.00448](https://arxiv.org/abs/1709.00448). This treats the spectral operator \((-\Delta_{S^{n-1}})^s\) via heat semigroups and zeta functions; it is a study of the spectral operator, not of \(P_s\) (and the spectral operator is not conformally covariant except in the two critical cases proved here).
* **CFT shadow formalism.** S. Ferrara, A. F. Grillo, R. Gatto, *Tensor representations of conformal algebra and conformally covariant operator product expansion*, Ann. Phys. **76** (1973) 161–188, DOI [10.1016/0003-4916(73)90446-6](https://doi.org/10.1016/0003-4916(73)90446-6); F. A. Dolan, H. Osborn, *Conformal partial waves and the operator product expansion*, Nucl. Phys. B **678** (2004) 491–507, DOI [10.1016/j.nuclphysb.2003.11.016](https://doi.org/10.1016/j.nuclphysb.2003.11.016); D. Simmons-Duffin, *The Conformal Bootstrap*, TASI lectures, arXiv:[1602.07982](https://arxiv.org/abs/1602.07982). The shadow transform is standard; the identification \(S_\Delta=P_{d/2-\Delta}\) with the conformal fractional Laplacian and the inverse-covariance statement (3.5) are essentially the Riesz-potential representation of the conformal integral. The exact constants on \(S^d\) and the Fourier series (3.11) are those of the Riesz kernel.
* **Flat-space conformal symmetry of nonlocal free scalars.** M. A. Rajabpour, *Conformal symmetry in non-local field theories*, JHEP **06** (2011) 076, DOI [10.1007/JHEP06(2011)076](https://doi.org/10.1007/JHEP06(2011)076), arXiv:[1103.3625](https://arxiv.org/abs/1103.3625); M. F. Paulos, S. Rychkov, B. C. van Rees, B. Zan, *Conformal Invariance in the Long-Range Ising Model*, Nucl. Phys. B **902** (2016) 246–291, DOI [10.1016/j.nuclphysb.2015.10.018](https://doi.org/10.1016/j.nuclphysb.2015.10.018), arXiv:[1509.00008](https://arxiv.org/abs/1509.00008). They discuss flat-space conformal invariance and the absence of a local stress tensor; neither identifies the spectral fractional Laplacian on the round sphere with the Weyl-covariant \(P_s\).
* **AdS/CFT scalar two-point functions and GJMS operators.** E. Witten, *Anti de Sitter space and holography*, Adv. Theor. Math. Phys. **2** (1998) 253–291, DOI [10.4310/ATMP.1998.v2.n2.a2](https://doi.org/10.4310/ATMP.1998.v2.n2.a2), arXiv:[hep-th/9802150](https://arxiv.org/abs/hep-th/9802150); S. S. Gubser, I. R. Klebanov, A. M. Polyakov, *Gauge theory correlators from non-critical string theory*, Phys. Lett. B **428** (1998) 105–114, arXiv:[hep-th/9802109](https://arxiv.org/abs/hep-th/9802109); D. E. Díaz, *Polyakov formulas for GJMS operators from AdS/CFT*, JHEP **07** (2008) 103, DOI [10.1088/1126-6708/2008/07/103](https://doi.org/10.1088/1126-6708/2008/07/103), arXiv:[0803.0571](https://arxiv.org/abs/0803.0571); F. Bugini, D. E. Díaz, *Holographic Weyl anomaly for GJMS operators: one Laplacian to rule them all*, JHEP **02** (2019) 188, DOI [10.1007/JHEP02(2019)188](https://doi.org/10.1007/JHEP02(2019)188), arXiv:[1811.10380](https://arxiv.org/abs/1811.10380); G. La Nave, P. W. Phillips, *Exact Form of Boundary Operators Dual to Interacting Bulk Scalar Fields in the AdS/CFT Correspondence*, arXiv:[1702.00038](https://arxiv.org/abs/1702.00038), and *Fractional Virasoro Algebras*, Adv. Theor. Math. Phys. **23** (2019) 1631, DOI [10.4310/ATMP.2019.v23.n6.a5](https://doi.org/10.4310/ATMP.2019.v23.n6.a5), arXiv:[1704.05065](https://arxiv.org/abs/1704.05065). Witten and Gubser–Klebanov–Polyakov establish the bulk scalar computation; Díaz and Bugini–Díaz connect the boundary two-point kernel to GJMS operators/scattering operators; La Nave–Phillips argue that the boundary operator dual to a bulk scalar is a conformal fractional Laplacian. Our §4 is a self-contained version of this standard calculation with explicit constants and signs.
* **Recent sphere literature.** H. A. Chang-Lara, J. C. Fernández, A. Saldaña, *Fractional \(Q\)-curvature on the sphere and optimal partitions*, arXiv:[2504.16882](https://arxiv.org/abs/2504.16882) (J. London Math. Soc. 2025, DOI [10.1112/jlms.70366](https://doi.org/10.1112/jlms.70366)), gives a scattering-free definition and further properties of \(P_s^{S^d}\); J. S. Case, *The GJMS operators in geometry, analysis and physics*, J. London Math. Soc. (2026), DOI [10.1112/jlms.70375](https://doi.org/10.1112/jlms.70375), is a recent survey.

### 5.2 Repository comparison

The repository already contains:
* `results/fractional_quantum_mechanics_findings.tex` Part IV: space-fractional Klein–Gordon equation (positive energy, unitary flow, finite propagation only for order 2, superluminal thresholds), but not conformal fractional geometry or AdS boundary operators.
* `results/fractional_calculus_survey.tex`: fractional Laplacian definitions on \(\mathbb R^d\), bounded domains, spectral vs integral operators, Caffarelli–Silvestre extension, etc. It does not state or prove the sphere results here.
* `results/fractional_calculus_verified_theorems.tex`, Part IV (GR-2, fractional conformal initial data): explicitly notes (open points, item 2) that the conformal fractional Laplacian on \(S^2\) differs from the Euclidean multiplier and is outside that report's definition; its model uses the flat-space operator \((-\Delta)^s\) in a fixed conformally flat chart. It also cites Chang–González 2011 as a different, genuinely conformal operator.
* `results/padic_adelic_kk_paper.tex` and `results/adelic_kk_findings/` treat p-adic/adelic Kaluza–Klein material, unrelated to the present conformal fractional operators.

No existing repository file gives the spectrum of \(P_s^{S^d}\) (1.2), the no-go Theorem 2.3, the kernel identity (1.9), the shadow/inverse-covariance identity (3.5)–(3.8), or the AdS boundary calculation of §4. The present report therefore does not duplicate an existing repository result.

### 5.3 Novelty relative to the literature

We make no claim that the building blocks are new. The following are classical or already present in the literature as indicated above: the operator \(P_s\), its Weyl covariance, its spectrum on \(S^d\), the GJMS integer case, the Riesz kernel, the shadow formalism, and the fact that a bulk scalar induces a conformal fractional boundary operator.

The narrower statements that we did not find stated in this explicit form in the sources checked are:

1. **The sharp no-go/classification Theorem 2.3:** among the spectral fractional Laplacians \((-\Delta_{S^d})^s\), \(0<s\le1\), conformal covariance holds exactly for \((d,s)=(1,1/2)\) and \((2,1)\), and for \(0<s<1\) only for \((d,s)=(1,1/2)\). This follows from the standard uniqueness of Knapp–Stein intertwiners, but the explicit elementary proof via the spectral-multiplier recurrence and the explicit defect formulas (2.13)–(2.16) make the obstruction directly checkable. It rules out a natural but incorrect “fractionalize the sphere by spectral calculus” construction.
2. **The exact intertwining defect (2.13)–(2.15)** for \(A_s\) under the conformal generator on \(S^d\), and the critical-order values \(\chi_d\) showing the failure for all \(d\ge3\) even at \(s=d/2\).
3. **The explicit kernel/shadow dictionary (3.4)–(3.8) with constants** on \(S^d\) and the \(d=1\) Fourier series (3.11)–(3.12). The operator identity \(S_\Delta=P_{d/2-\Delta}=K_\Delta^{-1}\) is a compact exact statement of the shadow/covariance relation; the constants are those that make it an exact operator identity rather than a proportionality.
4. **The positivity window \(0<\Delta<d\) vs the spectral strip \(|s|<d/2\)** and the resulting exact sign statement for the sphere conformal completion (Proposition 1.1 and Corollary 4.1). In particular, for \(d=1\) \(P_s^{S^1}\) has a negative constant mode for \(\frac12<s<1\), and for \(d\ge1\) \(P_\nu^{S^d}\) is positive exactly in \(|\nu|<d/2\), so the standard holographic window \(0<\nu<d/2\) is also the positivity window on the sphere.
5. **The self-contained AdS boundary calculation (4.7)–(4.12) with the exact finite coefficient \(\mathcal N_\nu=-d2^{-2\nu}\Gamma(-\nu)/\Gamma(\nu)\)** in the stated convention, together with the explicit position kernel (4.11) and numerical verification. The overall coefficient is convention-dependent; the operator identity is standard. We present it to make the normalization and the relation to \(P_\nu\) fully explicit.

---

## 6. Verification summary

The file `verify.py` performs independent exact algebraic and high-precision numerical checks; its output is in `verify_output.txt`. All checks pass:

1. **Gegenbauer action** (2.4)–(2.5): exact symbolic identity for \(k=1,\dots,6\) (SymPy).
2. **Intertwining of \(P_s\)**: \(\lambda_k(s)\) satisfies \(A_k(h_-)\lambda_{k+1}=A_k(h_+)\lambda_k\) and the \(B_k\) relation for \(k=0,\dots,4\), symbolically for general \(d,s\).
3. **Constant defect**: using the stated Gegenbauer normalization \(C_1^\lambda=(d-1)t\), `verify.py` computes \(L_{h_-}1\) and \(A_sL_{h_-}1\) directly and confirms
\(D_s1=(d/2-s)d^s t=\frac{(d/2-s)d^s}{d-1}C_1^\lambda\) for \(d\ge2\); for \(d=1\) it checks the Fourier formula \(D_s1=(1/2-s)\cos\theta\). It vanishes iff \(s=d/2\).
4. **Critical-order defect**: symbolic \(C_1,C_2\) decomposition confirms \(D_{d/2}C_1^\lambda=\frac{2}{d+1}\chi_d C_2^\lambda\); \(\chi_d=0\) for \(d=1,2\); \(\chi_3=1.843,\chi_4=20,\chi_5=163.4,\chi_6=1232,\chi_7=9124,\chi_8=6.811\times10^4\) (exact SymPy rational/radical expressions, evaluated to 25 digits).
5. **Sphere kernel identity** (1.9)/(1.11): 30 eigenvalue checks on \(S^2,S^3,S^4\), for \(\Delta=0.3,0.7\) and \(\Delta=1.3\) (where integrable), \(k=0,1,2,4\); maximal relative error \(2.7\times10^{-26}\) (mpmath quadrature, 60-digit precision).
6. **\(S^1\) Fourier series** (3.11)–(3.12): numerical Fourier coefficients and kernel normalizations for \(\Delta=0.3\), \(k=0,1,2,5,10\); maximal absolute error \(2.3\times10^{-25}\).
7. **Shadow involution** (3.7) on the spectrum: \(P_sP_{-s}=1\) for \(d=1,2,3,4\), \(s=d/2-\Delta\), \(\Delta=0.2,0.7,1.3\); maximal error \(1.6\times10^{-61}\).
8. **AdS boundary finite term** (4.8)–(4.10): 12 cases (\(d=1,2,3,4\); \(\nu=0.3,0.5,0.75\)), \(z=10^{-7}\), matching \(\mathcal N_\nu/2\) with error \(1.2\times10^{-3}\) (the expected \(O(z^{2\nu})\) remainder; at \(\nu=0.3\), \(z^{0.6}\approx2.5\times10^{-4}\)). The leading divergence subtraction is exactly \((d-\Delta)\varepsilon^{-2\nu}/2\).

No numerical check substitutes for the proofs above; the checks guard against constant and sign errors, which are the main risk in this subject.

---

## 7. Limitations and open directions

* **Free Gaussian bulk and boundary.** Everything proved here is for free quadratic operators. Interacting bulk fields, renormalization of composite boundary operators, and unitarity of interacting nonlocal boundary theories are not addressed.
* **AdS/CFT status.** The bulk computation (4.1)–(4.12) is an exact analysis of a free scalar on hyperbolic space. The identification of its boundary kernel with a CFT two-point function is the holographic dictionary, a physical interpretation. No claim is made about stringy corrections or about the full AdS/CFT conjecture.
* **General manifolds.** On a general conformal manifold the conformal fractional Laplacian depends on the choice of a Poincaré–Einstein filling (González 2016/2017); on the round sphere and \(\mathbb R^d\) it is canonical. The no-go Theorem 2.3 is specific to the round sphere spectral operator; on a general metric, both \(A_s\) and \(P_s\) are different and \(P_s\) itself is filling-dependent.
* **Non-scalar operators and interactions.** The shadow/covariance identity (3.5) is for scalar primaries. Spinning shadows, conserved currents, stress tensors, and anomalies require spinor/tensor versions of \(P_s\) and are not treated.
* **Lorentzian and thermal aspects.** We work in Euclidean signature. Wick rotation, KMS, and Lorentzian causality for these models are separate questions (see other swarm directions).
* **Fractional calculus vs fractional statistics/dimension.** Our order parameter \(s\) is not a spacetime dimension or a statistics parameter; no such identification is made or implied.

---

## Appendix A. Useful formulas

* Gegenbauer recurrence:
  \(L_hC_k^\lambda=A_k(h)C_{k+1}^\lambda+B_k(h)C_{k-1}^\lambda\) with \(A_k,B_k\) in (2.5).
* Eigenvalues:
  \(\lambda_k(s)=\Gamma(k+d/2+s)/\Gamma(k+d/2-s)\).
* Riesz kernel constant:
  \(\kappa_{d,\Delta}=\Gamma(\Delta)/[\pi^{d/2}2^{d-2\Delta}\Gamma(d/2-\Delta)]\).
* Shadow:
  \(S_\Delta=P_{d/2-\Delta}\), \(K_\Delta=P_{\Delta-d/2}=S_\Delta^{-1}\).
* AdS:
  \(\nu=\sqrt{m^2+d^2/4}\), \(\Delta=d/2+\nu\),
  \(B_\nu=2^{-2\nu}\Gamma(-\nu)/\Gamma(\nu)\),
  \(\mathcal N_\nu=-d\,B_\nu\),
  \(K_{\rm bdy}(x-y)=-\frac{d\,\Gamma(\Delta)}{\pi^{d/2}\Gamma(\nu)}|x-y|^{-2\Delta}\).

## Appendix B. Derivation of the Riesz constant (1.7)–(1.8)

In \(d\) dimensions, for \(0<\alpha<d\),
\[
\int_{\mathbb R^d}e^{-i\xi\cdot x}|x|^{-(d-\alpha)}\,dx
=\frac{\pi^{d/2}2^\alpha\Gamma(\alpha/2)}{\Gamma((d-\alpha)/2)}|\xi|^{-\alpha}.
\tag{B.1}
\]
Setting \(\alpha=d-2\Delta\) gives (1.8). The operator with symbol \(|\xi|^{2s}\) has kernel
\(\int\frac{d^d\xi}{(2\pi)^d}e^{i\xi\cdot x}|\xi|^{2s}\); using (B.1) analytically continued to \(\alpha=-2s\) gives
\(\int\frac{d^d\xi}{(2\pi)^d}e^{i\xi\cdot x}|\xi|^{2s}=c_{d,-2s}^{-1}|x|^{-(d+2s)}\) with
\(c_{d,-2s}=\pi^{d/2}2^{-2s}\Gamma(-s)/\Gamma(d/2+s)\), hence kernel coefficient
\(c_{d,-2s}^{-1}=\Gamma(d/2+s)/(\pi^{d/2}2^{-2s}\Gamma(-s))\). With \(s=\Delta-d/2\), this is \(\kappa_{d,\Delta}\) in (1.7). ∎
