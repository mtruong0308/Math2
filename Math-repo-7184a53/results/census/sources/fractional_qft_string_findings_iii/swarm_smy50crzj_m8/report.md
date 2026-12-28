# Nonlocal stress tensor of the spectral fractional scalar: null-energy threshold, explicit counterexample, and flat-torus modular Ward identity

**Swarm `smy50crzj`, member `m8`, direction `d4` (target N10).**

**Status.** Complete proofs of the results below, with deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). The classical inputs and the archived results that are used (not re-proved) are listed in §7 and detailed in `sources.md`.

---

## 0. Summary of results

Let \(A_g=-\Delta_g\) be the positive Laplacian on scalars and let \(0<s<\infty\). On a flat Euclidean worldsheet, the spectral fractional scalar has action
\[
S_s[X;g]=\frac12\int d^2x\,\sqrt g\,X\,A_g^sX ,
\tag{0.1}
\]
with \(X\) a scalar of Weyl weight zero. Define the nonlocal metric stress tensor \(T^{(s)}_{\mu\nu}\) by
\[
\delta S_s=\frac12\int d^2x\,\sqrt g\,T^{(s)}_{\mu\nu}\,\delta g^{\mu\nu}
=-\frac12\int d^2x\,\sqrt g\,T^{(s)\mu\nu}\,\delta g_{\mu\nu}.
\tag{0.2}
\]
At \(s=1\), \(T^{(1)}_{\mu\nu}=\partial_\mu X\partial_\nu X-\tfrac12g_{\mu\nu}(\partial X)^2\). For non-integer \(s\) this is a nonlocal pseudodifferential bilinear; the archived no-go theorem rules out a *local* weight-\((2,0)\) stress tensor/Virasoro field for \(0<s<1\) and is imported, not re-proved (see §7).

**Theorem 1 (null–null Fourier kernel).** On flat \(\mathbb R^2\), in the convention \(X(x)=\int(dp)\,e^{ip\cdot x}\widehat X(p)\), \((dp)=d^2p/(2\pi)^2\), for any null vector \(\kappa\) (\(\kappa^2=0\)),
\[
\boxed{\ \widehat T^{(s)}_{\kappa\kappa}(p,q)
=-(\kappa\!\cdot p)(\kappa\!\cdot q)\,L_s(p^2,q^2)\ },
\qquad
L_s(a,b):=\frac{a^s-b^s}{a-b},\quad L_s(a,a)=s\,a^{s-1}.
\tag{0.3}
\]
The integrated trace obeys
\[
\int\sqrt g\,T^{(s)\mu}{}_{\mu}=-2(1-s)S_s[X;g].
\tag{0.4}
\]
For \(s=2\), \(L_2(a,b)=a+b\) and \(T^{(2)}_{\kappa\kappa}=-2(\kappa\!\cdot\partial\Delta X)(\kappa\!\cdot\partial X)\).

**Theorem 2 (null-energy positivity threshold).** Continue the kernel (0.3) to \(1+1\)-dimensional Minkowski space and restrict to real classical test fields whose Fourier transform is supported in the spacelike cone
\[
\mathcal S=\{p=(p^0,p^1):\ \lambda(p):=(p^1)^2-(p^0)^2>0\}.
\tag{0.5}
\]
In this real Lorentzian domain the null–null component is real and, for every real null vector \(\kappa\),
\[
T^{(s)}_{\kappa\kappa}(x)=\int_{\mathcal S}dp\,dr\;
D_pD_r^*\,L_s(\lambda(p),\lambda(r)),
\qquad
D_p:=(\kappa\!\cdot p)\widehat X(p)e^{ip\cdot x},
\tag{0.6}
\]
with \(D_{-p}=-D_p^*\). Then:
1. **\(0<s<1\):** \(T^{(s)}_{\kappa\kappa}(x)\ge 0\) for every such \(X\), every null \(\kappa\), and every \(x\). Explicitly,
   \[
   L_s(a,b)=\int_0^\infty \frac{\sin(\pi s)}{\pi}\frac{t^s}{(a+t)(b+t)}\,dt,
   \qquad a,b>0,
   \tag{0.7}
   \]
   so \(T^{(s)}_{\kappa\kappa}(x)=\int_0^\infty \frac{\sin(\pi s)}{\pi}t^s
   \Big|\int_{\mathcal S}\frac{D_p}{\lambda(p)+t}\,dp\Big|^2dt\ge0\).
2. **\(s=1\):** \(L_1=1\) and \(T^{(1)}_{\kappa\kappa}(x)=(\kappa\!\cdot\partial X)^2\ge0\). Thus the classical null energy condition (NEC) holds for \(0<s\le1\).
3. **\(s>1\):** the NEC fails. For any distinct \(a,b>0\),
   \[
   L_s(a,a)L_s(b,b)-L_s(a,b)^2<0.
   \tag{0.8}
   \]
   Explicit fractional counterexample at \(s=\tfrac32\): with \(a=4,b=1\), the Loewner matrix is
   \(\begin{pmatrix}3&7/3\\7/3&3/2\end{pmatrix}\) and \(c=(1,-2)\) gives \(c^T L c=-1/3<0\).
   At \(s=2\), \(c=(1,-2)\) gives \(-4<0\); an explicit real Gaussian wavepacket gives
   \(T^{(2)}_{\kappa\kappa}(0)=-\frac{1536\pi^2}{15625}<0\).
Thus, on the real spacelike (Euclidean-positive) Lorentzian domain of the spectral fractional symbol, classical null-energy positivity holds **iff \(0<s\le1\)**.

**Theorem 3 (flat-torus nonlocal stress tensor and modular Ward identity).** For the flat torus \(g_{\tau,A}\) of area \(A\) and modulus \(\tau=x+iy\), with the full zero-mode-normalized partition function of \(D\) scalar components,
\[
Z_s^{\rm full}(\tau,A)=A^{D/2}\bigl(A\,y\,|\eta(\tau)|^4\bigr)^{-sD/2},
\qquad
W_s:=-\log Z_s^{\rm full},
\tag{0.9}
\]
(imported determinant from the archived report), define the translation-averaged stress tensor by
\[
\delta W_s=-\frac12\int d^2\sigma\,\sqrt g\,T_s^{ij}\,\delta g_{ij},
\qquad \text{i.e.}\quad
T_s^{11}=-\frac{2}{A}\frac{\partial W_s}{\partial g_{11}},\quad
T_s^{12}=T_s^{21}=-\frac{1}{A}\frac{\partial W_s}{\partial g_{12}},\quad
T_s^{22}=-\frac{2}{A}\frac{\partial W_s}{\partial g_{22}},
\tag{0.10}
\]
where the on-shell metric has area \(A\). Then:
\[
T_s^{ij}=s\,T_1^{ij}+\frac{D(1-s)}{2A}\,g^{ij},
\qquad
g_{ij}T_s^{ij}=\frac{D(1-s)}{A},
\qquad
\int\sqrt g\,T_s^\mu{}_\mu=D(1-s),
\tag{0.11}
\]
and
\[
\boxed{\ \partial_\tau W_s(\tau,A)
=sD\left[-\frac{i}{4y}+\frac{\pi i}{12}E_2(\tau)\right]\ },
\tag{0.12}
\]
where \(E_2(\tau)=1-24\sum_{n\ge1}\sigma_1(n)e^{2\pi in\tau}\) is the quasimodular Eisenstein series. For every \(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\),
\[
W_s(\gamma\tau,A)=W_s(\tau,A),
\qquad
\partial_\tau W_s(\gamma\tau,A)=(c\tau+d)^2\,\partial_\tau W_s(\tau,A).
\tag{0.13}
\]
This is the modular Ward identity at fixed area. The coefficient of the holomorphic \(E_2\) term is \(sD\), the effective central charge. At the square torus \(\tau=i\), \(E_2(i)=3/\pi\), \(T_1^{ij}=0\), and for \(A=1\),
\[
T_s^{ij}(i,1)=2\pi^2D(1-s)\,\delta^{ij}.
\tag{0.14}
\]
For the raw metric \(A=4\pi^2y\), (0.9) gives \(W_s^{\rm raw}(\gamma\tau)-W_s^{\rm raw}(\tau)=D(1-s)\log|c\tau+d|\), equivalently \(Z_s^{\rm full,raw}(\gamma\tau)=|c\tau+d|^{D(s-1)}Z_s^{\rm full,raw}(\tau)\), recovering the archived zero-mode modular anomaly and identifying its weight with the trace (0.11). The linearity \(W_s=sW_1+\frac D2(s-1)\log A\) also implies that the connected vacuum stress-tensor two-point function obtained by two metric variations is exactly \(s\) times the local CFT one, which is positive for every \(s>0\); the \(s=1\) threshold of Theorem 2 is a property of the nonlocal bilinear null-energy form, not of the stress-tensor two-point function.

---

## 1. Definitions and conventions

We work in Euclidean signature on flat \(\mathbb R^2\) unless stated otherwise. \(A_g=-\Delta_g=-g^{-1/2}\partial_\mu(g^{\mu\nu}\sqrt g\,\partial_\nu)\) is the nonnegative Laplace-type operator on scalar functions, and \(A_g^s\) is its spectral fractional power (functional calculus on \(L^2(d^2x)\) with the metric measure \(\sqrt g\,d^2x\)). The stress tensor is defined by (0.2) with \(X\) held fixed; this is the same convention as the archived worldsheet report, in which the constant-Weyl scaling and the absence of a local weight-\((2,0)\) field for \(0<s<1\) were established (see §7).

Fourier conventions:
\[
X(x)=\int\frac{d^2p}{(2\pi)^2}\,e^{ip\cdot x}\widehat X(p),\qquad
\widehat X(-p)=\widehat X(p)^*\quad(X\ \text{real}).
\tag{1.1}
\]
A vector \(\kappa\) is null if \(\kappa^2=0\) in the relevant (Euclidean complexified or Minkowski) metric. In \(1+1\) Minkowski signature \((+,-)\), \(\kappa=(1,1)\) is null, and the spacelike cone is \(\mathcal S=\{p:(p^0)^2<(p^1)^2\}\).

The flat torus is parametrized by \(\sigma=(\sigma^1,\sigma^2)\in[0,2\pi)^2\) with
\[
g_{\tau,A}=\frac{A}{4\pi^2y}\big|d\sigma^1+\tau\,d\sigma^2\big|^2,\qquad y=\operatorname{Im}\tau>0,
\tag{1.2}
\]
whose area is \(A\); its metric matrix is
\[
g_{11}=\frac{A}{4\pi^2y},\quad g_{12}=g_{21}=\frac{Ax}{4\pi^2y},\quad
g_{22}=\frac{A(x^2+y^2)}{4\pi^2y}.
\tag{1.3}
\]
The Dedekind eta function is \(\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi in\tau})\).

---

## 2. The nonlocal metric stress tensor and its null–null kernel

### 2.1 Metric variation of \(A_g^s\)

Put \(g^{\mu\nu}=\delta^{\mu\nu}+k^{\mu\nu}\) and \(k:=\delta_{\mu\nu}k^{\mu\nu}\). Then \(\sqrt g=1-\tfrac12k+O(k^2)\). Expanding \(A_g=-\sqrt g^{-1}\partial_\mu(\sqrt g\,g^{\mu\nu}\partial_\nu)\) to first order gives
\[
\delta A=-\frac12k\,\partial^2-\partial_\mu k^{\mu\nu}\partial_\nu+\frac12\partial_\mu(k\partial^\mu)
=-(\partial_\mu k^{\mu\nu})\partial_\nu-k^{\mu\nu}\partial_\mu\partial_\nu+\frac12(\partial_\mu k)\partial^\mu.
\tag{2.1}
\]
(One verifies directly that for constant \(k^{\mu\nu}=\varepsilon\delta^{\mu\nu}\) this gives \(\delta A=-\varepsilon\partial^2\), as required by \(A_{(1+\varepsilon)^{-1}\delta}=-(1+\varepsilon)\partial^2\).)

For a differentiable family of self-adjoint operators \(A(\varepsilon)=A+\varepsilon\,\delta A+O(\varepsilon^2)\) and the function \(f(\lambda)=\lambda^s\), the spectral functional calculus gives, in the plane-wave basis \(A|p\rangle=p^2|p\rangle\),
\[
\langle p|\,\delta(A^s)\,|q\rangle
=L_s(p^2,q^2)\,\langle p|\,\delta A\,|q\rangle,
\qquad
L_s(a,b)=\frac{a^s-b^s}{a-b}\quad(a\ne b),\qquad L_s(a,a)=s\,a^{s-1}.
\tag{2.2}
\]
This is the standard divided-difference formula; for \(0<s<1\) it also follows from the integral representation (3.1) below.

The quadratic action is \(S_s=\tfrac12\int d^2x\,X\,B_gX\) with \(B_g:=\sqrt g\,A_g^s\). Under a null shear \(k^{\mu\nu}=\kappa^\mu\kappa^\nu\sigma(x)\) with \(\kappa^2=0\), we have \(k=\delta_{\mu\nu}k^{\mu\nu}=0\), so \(\delta\sqrt g=0\) and \(\delta B_g=\delta(A_g^s)\). From (2.1), acting on \(e^{iq\cdot x}\) and writing \(\sigma(x)=\int(d\ell)e^{i\ell\cdot x}\widehat\sigma(\ell)\),
\[
\delta A\,e^{iq\cdot x}
=\Big[(\ell\!\cdot\kappa)(q\!\cdot\kappa)+(q\!\cdot\kappa)^2\Big]\widehat\sigma(\ell)e^{i(q+\ell)\cdot x}
=(\kappa\!\cdot p)(\kappa\!\cdot q)\,\widehat\sigma(p-q)\,e^{ip\cdot x},
\tag{2.3}
\]
where \(\ell=p-q\). Hence the variation of \(S_s\) contains the coefficient (with \(p\mapsto -p\) to write the real quadratic form)
\[
-\tfrac12(\kappa\!\cdot p)(\kappa\!\cdot q)L_s(p^2,q^2)
\]
multiplying \(\widehat X(p)\widehat X(q)\widehat\sigma(-p-q)\). Comparing with \(\delta S_s=\tfrac12\int d^2x\,T^{(s)}_{\kappa\kappa}(x)\sigma(x)\) yields
\[
T^{(s)}_{\kappa\kappa}(x)=\int\!\!\int(dp)(dq)\,e^{i(p+q)\cdot x}
\Big[-(\kappa\!\cdot p)(\kappa\!\cdot q)L_s(p^2,q^2)\Big]\widehat X(p)\widehat X(q),
\tag{2.4}
\]
which is (0.3). For \(s=1\), \(L_1\equiv1\), and (2.4) equals \((\kappa\!\cdot\partial X)^2\), the null–null contraction of \(T^{(1)}_{\mu\nu}=\partial_\mu X\partial_\nu X-\tfrac12\delta_{\mu\nu}(\partial X)^2\). For \(s=2\), \(L_2(a,b)=a+b\); replacing \(p^2\widehat X(p)\) by \(-\widehat{\Delta X}(p)\) in (2.4) gives \(T^{(2)}_{\kappa\kappa}=-2(\kappa\!\cdot\partial\Delta X)(\kappa\!\cdot\partial X)\). This proves Theorem 1 except for (0.4), which we now prove.

### 2.2 Integrated trace (normalization check of the archived identity)

In two dimensions constant rescaling of the metric has the exact effect
\[
A_{\lambda^2g}=\lambda^{-2}A_g,\qquad
S_s[X;\lambda^2g]=\lambda^{2-2s}S_s[X;g].
\tag{2.5}
\]
The archived worldsheet report proves by this constant Weyl scaling that
\[
\int\sqrt g\,T^{(s)\mu}{}_\mu=-2(1-s)S_s[X;g].
\tag{2.6}
\]
We repeat the one-line variation only to fix the sign and normalization used in (0.2): varying \(\lambda^2=1+\varepsilon\) gives \(\delta S_s=(1-s)\varepsilon S_s\), while \(\delta g_{\mu\nu}=\varepsilon g_{\mu\nu}\) turns (0.2) into \(\delta S_s=-\frac{\varepsilon}{2}\int\sqrt g\,T^{(s)\mu}{}_\mu\); this yields (2.6). At \(s=1\) the classical trace vanishes on flat space; the torus counterpart, including the zero-mode measure, is the scale Ward identity (4.6).

---

## 3. Null-energy positivity and its sharp threshold

### 3.1 The Loewner kernel \(L_s\)

For \(0<s<1\) and \(a>0\), the beta identity
\[
a^s=\frac{\sin(\pi s)}{\pi}\int_0^\infty t^{s-1}\frac{a}{a+t}\,dt
\tag{3.1}
\]
holds: the integral converges at \(t\downarrow0\) and \(t\to\infty\) exactly for \(0<s<1\), and evaluating it by \(u=t/a\) gives \(\frac{\sin\pi s}{\pi}\int_0^\infty u^{s-1}\frac{du}{1+u}=\frac{\sin\pi s}{\pi}\frac{\pi}{\sin\pi s}=1\). Subtracting the identity with \(b\) and dividing by \(a-b\),
\[
L_s(a,b)=\frac{a^s-b^s}{a-b}
=\frac{\sin(\pi s)}{\pi}\int_0^\infty \frac{t^{s-1}}{(a+t)(b+t)}\,dt
=\frac{\sin(\pi s)}{\pi}\int_0^\infty \frac{t^s\,dt}{(a+t)(b+t)}.
\tag{3.2}
\]
Since \(\sin(\pi s)>0\), this exhibits \(L_s\) as a positive-semidefinite kernel on \((0,\infty)\):
\[
L_s(a,b)=\int_0^\infty \frac{\sin(\pi s)}{\pi}\,t^s\,\frac{1}{a+t}\frac{1}{b+t}\,dt.
\tag{3.3}
\]
At \(s=1\), \(L_1(a,b)=1\) is rank-one positive semidefinite.

For \(s>1\), let \(a>b>0\) and write \(x=a/b>1\), \(p=s-1>0\). Put \(x=e^{2u}\) (\(u>0\)). Then
\[
\frac{L_s(a,b)}{s\,b^{s-1}}
=\frac1{x-1}\int_1^x t^{s-1}\,dt
=x^{p/2}\,\frac{\sinh((p+1)u)}{(p+1)\sinh u}.
\tag{3.4}
\]
Since \(z\mapsto \sinh z/z\) is strictly increasing on \(z>0\) and \((p+1)u>u\), we have \(\frac{\sinh((p+1)u)}{(p+1)u}>\frac{\sinh u}{u}\), hence
\[
L_s(a,b)>s\,x^{p/2}b^{s-1}=s\sqrt{ab}^{\,s-1}.
\tag{3.5}
\]
Therefore
\[
L_s(a,a)L_s(b,b)-L_s(a,b)^2=s^2a^{s-1}b^{s-1}-L_s(a,b)^2<0.
\tag{3.6}
\]
So the \(2\times2\) Loewner matrix on two distinct points is indefinite (one negative eigenvalue), for every \(s>1\). This proves the algebraic part of Theorem 2.

### 3.2 Reality on the spacelike cone and the energy quadratic form

In \(1+1\) Minkowski signature \((+,-)\) use the Fourier convention
\(X(x)=\int(dp)\,e^{ip\cdot x}\widehat X(p)\), \(p\cdot x=p^0x^0-p^1x^1\), so that \(\partial_\mu\mapsto ip_\mu\) and \((\kappa\!\cdot\partial X)(x)=i\int(dp)\,(\kappa\!\cdot p)\widehat X(p)e^{ip\cdot x}\) for a real null vector \(\kappa\). The Euclidean momentum is continued by \(p_E^0=i p^0,\ p_E^1=p^1\), so
\[
p_E^2=-(p_M^2)=\lambda(p):=(p^1)^2-(p^0)^2.
\tag{3.7}
\]
Under the same continuation a real Minkowski null vector \(\kappa\) corresponds to the complex Euclidean null vector \(\kappa_E=(i\kappa^0,\kappa^1)\), and \(\kappa_E\!\cdot p_E=-(\kappa\!\cdot p)\). Since the kernel (0.3) contains the product \((\kappa_E\!\cdot p_E)(\kappa_E\!\cdot q_E)\), the two minus signs cancel and the continued kernel has the same real form (0.6) on the spacelike cone \(\mathcal S=\{\lambda(p)>0\}\). On \(\mathcal S\), \(\lambda(p)^s\) is real and positive. Thus for a real Schwartz field whose Fourier transform is supported in \(\mathcal S\), the continued null–null stress tensor is real. Define \(D_p=(\kappa\!\cdot p)\widehat X(p)e^{ip\cdot x}\) with \(\kappa=(1,1)\). Since \(X\) is real, \(\widehat X(-p)=\widehat X(p)^*\), \(\kappa\!\cdot(-p)=-\kappa\!\cdot p\), hence \(D_{-p}=-D_p^*\). Starting from (2.4) in Minkowski form,
\[
T^{(s)}_{\kappa\kappa}(x)
=-\int dp\,dq\,D_pD_q\,L_s(\lambda(p),\lambda(q)),
\tag{3.8}
\]
and substituting \(q=-r\) gives (0.6):
\[
T^{(s)}_{\kappa\kappa}(x)=\int dp\,dr\,D_pD_r^*\,L_s(\lambda(p),\lambda(r)).
\tag{3.9}
\]
For \(0<s<1\), inserting (3.3) into (3.9),
\[
T^{(s)}_{\kappa\kappa}(x)
=\int_0^\infty\frac{\sin(\pi s)}{\pi}t^s
\left|\int_{\mathcal S}\frac{D_p}{\lambda(p)+t}\,dp\right|^2dt\ge0.
\tag{3.10}
\]
For \(s=1\), \(L_1=1\), so
\[
T^{(1)}_{\kappa\kappa}(x)
=\left|\int_{\mathcal S}D_p\,dp\right|^2
=\big|{-}i(\kappa\!\cdot\partial X)(x)\big|^2
=(\kappa\!\cdot\partial X(x))^2\ge0.
\]
Thus the classical NEC holds on the real spacelike domain for every \(0<s\le1\). (The \(s=1\) identity agrees with the local formula \(T^{(1)}_{\mu\nu}=\partial_\mu X\partial_\nu X-\tfrac12g_{\mu\nu}(\partial X)^2\).)

### 3.3 Explicit counterexamples for \(s>1\)

If the Loewner matrix is indefinite as in (3.6), choose \(c=(c_1,c_2)\in\mathbb R^2\) with \(\sum_{i,j}c_ic_jL_s(a_i,a_j)<0\). Choose two spacelike momenta \(p_1,p_2\in\mathcal S\) with \(\lambda(p_i)=a_i\) and \(\kappa\!\cdot p_i\ne0\). Let \(g_\varepsilon\in C_c^\infty(B_\varepsilon(0))\), \(g_\varepsilon\ge0\), \(\int g_\varepsilon=1\), and define the real Schwartz field
\[
\widehat X_\varepsilon(p)=\sum_{i=1}^2\left(
A_i\,g_\varepsilon(p-p_i)+A_i^*\,g_\varepsilon(p+p_i)\right),
\qquad A_i=\frac{i c_i}{\kappa\!\cdot p_i},
\tag{3.11}
\]
whose Fourier support lies in \(\mathcal S\) for small \(\varepsilon>0\). Then \(D_p=(\kappa\!\cdot p)\widehat X_\varepsilon(p)\) has \(D_{p_i}=ic_i+O(\varepsilon)\) and \(D_{-p_i}=ic_i+O(\varepsilon)\), and the four bumps are disjoint for \(\varepsilon\) smaller than half the pairwise distances. Since \(\lambda(p_i)=\lambda(-p_i)=a_i\), inserting (3.11) into (3.9) and letting \(\varepsilon\downarrow0\) gives
\[
T^{(s)}_{\kappa\kappa}(0)
=4\sum_{i,j=1}^2 c_ic_jL_s(a_i,a_j)+O(\varepsilon)
<0
\tag{3.12}
\]
for sufficiently small \(\varepsilon>0\). This proves failure of NEC for every \(s>1\). (For \(s=2\) the kernel is a polynomial and extends beyond \(\mathcal S\); the next example is a closed Gaussian evaluation.)

Two explicit exact values:
- At \(s=\tfrac32\), \(a=4\), \(b=1\):
  \[
  L_{3/2}=\begin{pmatrix}3&7/3\\7/3&3/2\end{pmatrix},\qquad
  c=(1,-2):\quad c^TL_{3/2}c=3-\frac{28}{3}+6=-\frac13<0.
  \tag{3.13}
  \]
- At \(s=2\), \(a=4,b=1\):
  \[
  L_2=\begin{pmatrix}8&5\\5&2\end{pmatrix},\qquad
  c=(1,-2):\quad c^TL_2c=8-20+8=-4<0.
  \tag{3.14}
  \]
  An explicit real Gaussian realization at \(s=2\) is as follows. Work in momentum variables \(p=(\omega,k)\), \(\kappa=(1,1)\), \(\lambda=k^2-\omega^2\), \(\varepsilon=1/5\), and set
  \[
  \widehat X(\omega,k)=
  A_1e^{-[\omega^2+(k-2)^2]/(2\varepsilon^2)}
  +A_1^*e^{-[\omega^2+(k+2)^2]/(2\varepsilon^2)}
  +A_2e^{-[\omega^2+(k-1)^2]/(2\varepsilon^2)}
  +A_2^*e^{-[\omega^2+(k+1)^2]/(2\varepsilon^2)},
  \tag{3.15}
  \]
  with \(A_1=-i/2\), \(A_2=2i\); then \(\widehat X(-p)=\widehat X(p)^*\). With \(D_p=(\kappa\!\cdot p)\widehat X(p)\) and \(I_m:=\int dp\,D_p\,\lambda(p)^m\) (no \((2\pi)^{-2}\) normalization; the sign is unchanged), formula (3.9) for \(s=2\) gives
  \[
  T^{(2)}_{\kappa\kappa}(0)=\int dp\,dr\,D_pD_r^*(\lambda(p)+\lambda(r))
  =2\operatorname{Re}(I_0^*I_1).
  \tag{3.16}
  \]
  Direct Gaussian integration gives \(I_0=-4\pi i/25\), \(I_1=192\pi i/625\), hence
  \[
  T^{(2)}_{\kappa\kappa}(0)=2\operatorname{Re}\left(\frac{4\pi i}{25}\frac{192\pi i}{625}\right)
  =-\frac{1536\pi^2}{15625}<0.
  \tag{3.17}
  \]
  This value is reproduced in `verify.py`.

**Remark 3.4 (domain of reality).** For timelike momenta \(\lambda(p)<0\), the analytic continuation of \(\lambda^s\) has a branch cut and is complex; the classical real stress-tensor quadratic form is naturally defined on the spacelike cone \(\mathcal S\). The theorem is therefore stated on this real Lorentzian domain. At \(s=1\) the polynomial \(L_1=1\) extends to all real fields and recovers the local NEC. We make no claim for a timelike branch choice; the sharp obstruction/failure above concerns the real Euclidean-positive sector and is exactly the sector used in the archived OS reconstruction.

---

## 4. Flat-torus stress tensor and modular Ward identity

### 4.1 The torus effective action

We import from the archived second swarm (`smy4zfn80_m5`) the exact primed determinant and full zero-mode-normalized partition function:
\[
\det{}'\bigl(A_{g_{\tau,A}}\bigr)=A\,y\,|\eta(\tau)|^4,
\qquad
Z_s^{\rm full}(\tau,A)=A^{D/2}\bigl(A\,y\,|\eta(\tau)|^4\bigr)^{-sD/2}.
\tag{4.1}
\]
Thus
\[
W_s=-\log Z_s^{\rm full}
=\frac D2(s-1)\log A+\frac{sD}{2}\log y+\frac{sD}{2}\log|\eta(\tau)|^4
=s\,W_1+\frac D2(s-1)\log A,
\tag{4.2}
\]
where
\[
W_1=\frac D2\log y+2D\log|\eta(\tau)|.
\tag{4.3}
\]
Here \(W_s\) is the full (zero-mode-included) effective action; the primed oscillator-only determinant is \(W_s^{\rm osc}=\frac{sD}{2}[\log A+\log y+4\log|\eta|]\) and differs by the standard Gaussian Jacobian \(A^{D/2}\) discussed in the archived report.

### 4.2 Stress tensor on the torus

Let \(g_{ij}=(g_{11},g_{12},g_{22}),(a,b,c)\). Since \(A=4\pi^2\sqrt{ac-b^2}\), \(x=b/a\), \(y=\sqrt{ac-b^2}/a\), differentiating (4.2) with prescribed flat metric variations yields the translation-averaged stress tensor (0.10). We use the symmetric convention: because \(g_{12}=g_{21}=b\) is one variable, \(T^{12}=T^{21}=-(1/A)\partial W/\partial b\); this is the unique symmetric tensor satisfying \(\delta W=-\frac12 A\sum_{i,j}T^{ij}\delta g_{ij}\). Equivalently, with \(T^{11}=-(2/A)W_a\), \(T^{12}=-(1/A)W_b\), \(T^{22}=-(2/A)W_c\).

From (4.2), varying the \(A\)-dependent term only,
\[
\delta\log A=\frac12 g^{ij}\delta g_{ij},
\qquad
\delta\left[\frac D2(s-1)\log A\right]
=\frac D4(s-1)g^{ij}\delta g_{ij}
\tag{4.4}
\]
(note \(g^{ij}\) is the inverse of the metric matrix \(g_{ij}\)). Comparing with \(\delta W=-\frac12 A\,T_s^{ij}\delta g_{ij}\) gives
\[
T_s^{ij}=s\,T_1^{ij}+\frac{D(1-s)}{2A}g^{ij}.
\tag{4.5}
\]
Also \(W_1\) depends on \(g_{ij}\) only through \(\tau\), hence is invariant under overall scaling \(g_{ij}\mapsto\lambda g_{ij}\); Euler's identity gives \(g_{ij}\partial W_1/\partial g_{ij}=0\), i.e. \(g_{ij}T_1^{ij}=0\). Therefore
\[
g_{ij}T_s^{ij}=\frac{D(1-s)}{2A}g_{ij}g^{ij}= \frac{D(1-s)}{A},
\qquad
\int\sqrt g\,T_s^\mu{}_\mu
=A\,g_{ij}T_s^{ij}=D(1-s).
\tag{4.6}
\]
This is the torus form of the scale/trace Ward identity, consistent with (2.6) after the zero-mode normalization.

### 4.3 Modular Ward identity

Use the standard eta identities
\[
\partial_\tau\log\eta(\tau)=\frac{\pi i}{12}E_2(\tau),\qquad
\partial_\tau\log y=-\frac{i}{2y},
\tag{4.7}
\]
where \(E_2=1-24\sum_{n\ge1}\sigma_1(n)e^{2\pi in\tau}\). (The first is immediate from the product formula for \(\eta\); the second from \(y=(\tau-\bar\tau)/(2i)\).) Since \(\log|\eta|=\tfrac12(\log\eta+\log\bar\eta)\) and \(\partial_\tau\bar\eta=0\) in the Wirtinger sense,
\[
\partial_\tau W_1
=D\left[-\frac{i}{4y}+\frac{\pi i}{12}E_2(\tau)\right],
\tag{4.8}
\]
and because \(W_s=sW_1+\frac D2(s-1)\log A\) with \(A\) fixed,
\[
\partial_\tau W_s=sD\left[-\frac{i}{4y}+\frac{\pi i}{12}E_2(\tau)\right].
\tag{4.9}
\]
This proves (0.12). Now let \(\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\). From the eta transformation laws
\[
|\eta(\gamma\tau)|^2=|c\tau+d|\,|\eta(\tau)|^2,
\qquad
\operatorname{Im}(\gamma\tau)=\frac{y}{|c\tau+d|^2},
\tag{4.10}
\]
we get \(y(\gamma\tau)|\eta(\gamma\tau)|^4=y|\eta(\tau)|^4\), hence (4.1) gives \(W_s(\gamma\tau,A)=W_s(\tau,A)\). Differentiating this identity with respect to \(\tau\), using \(d(\gamma\tau)/d\tau=(c\tau+d)^{-2}\), gives
\[
\partial_\tau W_s(\gamma\tau,A)=(c\tau+d)^2\,\partial_\tau W_s(\tau,A),
\tag{4.11}
\]
which is the modular Ward identity (0.13). Equivalently, (4.9) is a weight-2 nonholomorphic object: the \(E_2\) quasimodular anomaly is canceled by the \(-i/(4y)\) term.

At \(\tau=i\), \(E_2(i)=3/\pi\), and (4.8) gives \(\partial_\tau W_1(i)=D[-i/4+i/4]=0\). Together with its complex conjugate, this makes both the \(x\)- and \(y\)-derivatives of \(W_1\) vanish at \(x=0,y=1\); since \(W_1\) is independent of \(A\), direct differentiation of (4.3) gives \(T_1^{ij}=0\). Then (4.5) gives \(T_s^{ij}=D(1-s)/(2A)g^{ij}\); at \(A=1\), \(g^{ij}=4\pi^2\delta^{ij}\), hence (0.14).

Finally, the raw metric \(g_\tau=g_{\tau,A(\tau)}\) with \(A(\tau)=4\pi^2y\) gives
\[
W_s^{\rm raw}(\tau)=\frac D2(s-1)\log(4\pi^2y)+\frac{sD}{2}\log y+\frac{sD}{2}\log|\eta|^4
=\text{const}+\frac{D(2s-1)}{2}\log y+\frac{sD}{2}\log|\eta|^4.
\tag{4.12}
\]
Under \(\tau\mapsto\gamma\tau\), \(\log y\mapsto\log y-2\log|c\tau+d|\) and \(\log|\eta|^4\mapsto\log|\eta|^4+2\log|c\tau+d|\), so
\[
W_s^{\rm raw}(\gamma\tau)-W_s^{\rm raw}(\tau)
=\Big[-D(2s-1)+sD\Big]\log|c\tau+d|
=D(1-s)\log|c\tau+d|,
\tag{4.13}
\]
or \(Z_s^{\rm full,raw}(\gamma\tau)=|c\tau+d|^{D(s-1)}Z_s^{\rm full,raw}(\tau)\), the archived zero-mode modular anomaly. The holomorphic \(E_2\) coefficient in (4.9) is \(sD\), which is the natural "effective central charge" of the nonlocal stress tensor.

---

## 5. Relation between the two notions of positivity

The determinant identity \(W_s-sW_1=\frac D2(s-1)\log A\) on the torus (and \(W_s=sW_1\) on flat noncompact space up to local counterterms) has an important consequence: the *connected vacuum two-point function* of \(T^{(s)}\), obtained by two metric variations of \(W_s\), is exactly \(s\) times the local free-boson stress-tensor two-point function. Since \(s>0\), it has the same positive reflection-positive/spectral structure as the \(s=1\) CFT two-point function for every \(s>0\). By contrast, the classical bilinear null-energy quadratic form (0.6) has the sharp threshold \(0<s\le1\) proved in §3. Thus:
- the quantum stress-tensor *two-point* positivity does not detect the fractional threshold;
- the obstruction for \(s>1\) is in the pointwise/classical null-energy quadratic form (and reflects the known failure of reflection positivity/ghost nature for \(s>1\));
- for \(0<s<1\) the stress tensor is nonlocal (the kernel \(L_s\) is not polynomial) but its null-null quadratic form remains nonnegative on the spacelike real Lorentzian domain; this is compatible with, and complementary to, the archived no-go statement that no *local* weight-\((2,0)\) field exists.

---

## 6. What is proved, imported, and open

**New in this report.**
1. The exact null–null Fourier kernel (0.3) of the metric-variation stress tensor for all \(s>0\), including the reduction to the local identities at \(s=1,2\) (Theorem 1).
2. The positive-measure representation (3.2) and the sharp null-energy threshold \(0<s\le1\) on the real spacelike Lorentzian domain, with the elementary determinant proof (3.6) for \(s>1\), the exact fractional \(s=3/2\) matrix witness \(-1/3\), and the exact Gaussian \(s=2\) value \(-1536\pi^2/15625\) (Theorem 2).
3. The torus stress-tensor decomposition \(T_s=sT_1+\frac{D(1-s)}{2A}g^{ij}\), its trace, the modular Ward identity (0.13), the explicit \(E_2\) formula (0.12), and the square-torus value (0.14) (Theorem 3). The raw-metric anomaly (4.13) is a re-derivation/consistency check of the archived determinant, not claimed as new.

**Imported and not re-proved.**
- The spectral fractional action, determinant power identity, constant-Weyl scaling \(S_s[\lambda^2g]=\lambda^{2-2s}S_s[g]\), integrated trace, reflection-positivity threshold, and the no-go theorem for a local stress tensor/Virasoro field for \(0<s<1\): archived swarm `smy45encj`, especially `swarm_smy45encj_m4` (see `sources.md`).
- The exact flat-torus primed determinant \(\det'(A_{g_{\tau,A}})=A y|\eta|^4\), the full partition function (4.1), the raw/fixed-area modular anomaly, and the zero-mode twisted-sector analysis: archived swarm `smy4zfn80_m5`, `report.md`.
- Standard facts: spectral functional calculus and the divided-difference formula; Fourier transforms; constant conformal covariance of the 2D Laplacian; the beta integral (3.1) (proved here); the eta product formula and \(\partial_\tau\log\eta=\frac{\pi i}{12}E_2\); the eta modular laws; the quasimodular/weight-2 covariance; the value \(E_2(i)=3/\pi\) (verified numerically in `verify.py`).

**Open.**
- A timelike branch prescription for the nonlocal stress tensor and a genuinely Lorentzian Wilsonian construction of the spectral fractional worldsheet.
- Quantum (state-dependent) NEC for the nonlocal stress tensor; as in any 2D CFT, pointwise quantum null energy is not expected to hold for arbitrary superpositions even at \(s=1\), and we have only established the exact classical/bilinear threshold on the spacelike real domain and the quantum two-point statement.
- Interacting fractional worldsheets and a local stress tensor/Virasoro algebra for \(0<s<1\) remain open.

---

## 7. Verification

`verify.py` is deterministic, uses `mpmath` (50 decimal digits) and `sympy`, with fixed truncation (`eta` product up to \(n=400\)) and fixed quadrature subdivisions. It checks:

1. The integral representation (3.2) for \(s=1/2\) at several \((a,b)\), and positive semidefiniteness of discretized \(L_s\) matrices at \(s=0.5,0.9\).
2. The sign of the \(2\times2\) determinant (3.6) for \(s>1\), and the exact witnesses (3.13)–(3.14).
3. The s=1 local identity \(T^{(1)}_{\kappa\kappa}=(\kappa\cdot\partial X)^2\), the s=2 local identity \(T^{(2)}_{\kappa\kappa}=-2(\kappa\cdot\partial\Delta X)(\kappa\cdot\partial X)\), and the exact Gaussian value (3.17).
4. The eta laws, the decomposition \(W_s=sW_1+\frac D2(s-1)\log A\), the derivatives (4.8)–(4.9) (checked against numerical Wirtinger derivatives), the modular covariance (4.11), and the raw-metric anomaly (4.13).
5. The numerical torus stress tensor (0.10): the trace (4.6), the decomposition (4.5), and the square-torus value (0.14).
6. The constant-Weyl exponent \(S_s[\lambda^2g]=\lambda^{2-2s}S_s[g]\) and the trace identity (2.6).

The saved output is in `verify_output.txt`; its final line is `ALL CHECKS PASSED`.
