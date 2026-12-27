# Higher-order fractional Lichnerowicz initial data for $1<s<\tfrac32$: unique decaying solutions, divergent ADM flux, and the $s=\tfrac54$ geometric transition

**Member:** m6 (swarm `smy54b9w9`)  
**Status:** self-contained proofs, symbolic verification and deterministic numerical checks completed. This is a controlled initial-data model in a fixed conformally flat chart, not a claim of a physical replacement for Einstein gravity and not a literature-priority claim.

---

## 1. Scope and main results

The archived Part VI (member m8, swarm `smy3iinmw`) studied the fractional conformal-curvature prescription
\[
\gamma_{ij}=\psi^4\delta_{ij},\qquad
\mathcal R_s[\psi]:=8\psi^{-5}A_s\psi,\qquad A_s:=(-\Delta)^s,
\]
in the principal range $0<s<1$, where the integral definition and the maximum principle are unambiguous. Its Section 9, item 4 explicitly left open the higher-order range $s>1$: the extension of the radial power through $q:=3-2s$ was called a *formal Fourier continuation* and not a complete boundary-value problem.

This report settles the higher-order range
\[
1<s<\frac32,\qquad q:=3-2s\in(0,1).
\tag{1.1}
\]
This is exactly the range in which the continued power $|x|^{-q}$ is a locally integrable, decaying fundamental solution of $A_s$. We replace the missing higher-order boundary conditions by the global decay condition $u(x)\to0$ at infinity, prove that this selects a unique solution, compute its exact far-field tail and ADM flux, classify the continued point-defect geometry across the new critical order $s=\tfrac54$ ($q=\tfrac12$), and prove both small-source existence and a global no-finite-mass theorem for the nonlinear fractional Hamiltonian constraint.

Define throughout
\[
\kappa_s:=2^{2s}\pi^{3/2}\frac{\Gamma(s)}{\Gamma(q/2)}
=2^{3-q}\pi^{3/2}\frac{\Gamma\!\left(\frac{3-q}{2}\right)}{\Gamma(q/2)}>0,
\qquad q=3-2s\in(0,1).
\tag{1.2}
\]

### Theorem A (fundamental solution and the decaying boundary-value problem)

Let $1<s<\tfrac32$, $q=3-2s\in(0,1)$ and define $G_s(x):=\kappa_s^{-1}|x|^{-q}$.

1. **Fundamental solution.** In $\mathcal S'(\mathbb R^3)$,
   \[
   A_s|x|^{-q}=(-\Delta)^s|x|^{-q}=\kappa_s\,\delta_0,\qquad A_sG_s=\delta_0 .
   \tag{1.3}
   \]
2. **Existence, regularity and uniqueness.** For every $\sigma\in C_c(\mathbb R^3)$ there exists a unique
   $u\in C^2(\mathbb R^3)\cap C_0(\mathbb R^3)$ satisfying
   \[
   A_su=\sigma\quad\text{in }\mathcal S'(\mathbb R^3),\qquad u(x)\to0\quad(|x|\to\infty).
   \tag{1.4}
   \]
   It is given explicitly by
   \[
   u(x)=G_s*\sigma(x)=\frac{1}{\kappa_s}\int_{\mathbb R^3}|x-y|^{-q}\sigma(y)\,dy .
   \tag{1.5}
   \]
   If $\sigma\ge0$ and $\sigma\not\equiv0$, then $u(x)>0$ for every $x\in\mathbb R^3$.
3. **Explicit far-field tail.** Suppose $\operatorname{supp}\sigma\subset B(0,R_0)$, and put
   $Q:=\int_{\mathbb R^3}\sigma$, $m:=\int_{\mathbb R^3}y\,\sigma(y)\,dy$. For $|x|=r\ge4R_0$, with $\omega=x/r$,
   \[
   u(r\omega)=\frac{Q}{\kappa_s}r^{-q}+\frac{q\,(\omega\cdot m)}{\kappa_s}r^{-q-1}+E(x),
   \tag{1.6}
   \]
   where, with the explicit constant
   \[
   C_E(q):=\frac{81}{256}\,q(q+2)\left(\frac{16}{7}\right)^{\frac q2+2},
   \tag{1.7}
   \]
   one has
   \[
   |E(x)|\le \frac{C_E(q)R_0^2\|\sigma\|_{L^1}}{\kappa_s\,r^{q+2}}.
   \tag{1.8}
   \]
   The radial derivative obeys
   \[
   \partial_r u(r\omega)=-\frac{qQ}{\kappa_s}r^{-q-1}+O\!\left(\frac{R_0\|\sigma\|_{L^1}}{r^{q+2}}\right),
   \tag{1.9}
   \]
   with an explicit constant given in (3.14) below.
4. **ADM flux dichotomy.** Define the spherical ADM flux
   \[
   \mathcal M_\sigma(r):=-\frac{r^2}{2\pi}\int_{S^2}\partial_r u(r\omega)\,d\omega .
   \tag{1.10}
   \]
   Then
   \[
   \mathcal M_\sigma(r)=\frac{2qQ}{\kappa_s}\,r^{1-q}
   +O\!\left(\frac{R_0\|\sigma\|_{L^1}}{r^{q}}\right).
   \tag{1.11}
   \]
   Consequently:
   - if $Q\ne0$, then $\mathcal M_\sigma(r)\to\operatorname{sgn}(Q)\,\infty$ as $r\to\infty$; the ADM mass integral diverges and no finite ADM mass exists;
   - if $Q=0$, then $\mathcal M_\sigma(r)=O(r^{-q})\to0$; the ADM mass exists and equals $0$.

   In particular, for $1<s<\tfrac32$ no compactly supported continuous source produces a finite nonzero ADM mass: the mass functional is either $0$ (when $Q=0$) or divergent with sign $\operatorname{sgn}Q$.

### Theorem B (exact point-defect family)

For every $C>0$,
\[
\psi_C(r):=1+Cr^{-q},\qquad q=3-2s\in(0,1),
\tag{1.12}
\]
is positive and smooth on $\mathbb R^3\setminus\{0\}$, satisfies
\[
A_s\psi_C=C\kappa_s\,\delta_0\quad\text{in }\mathcal S'(\mathbb R^3),
\qquad
\mathcal R_s[\psi_C]=0\quad\text{on }\mathbb R^3\setminus\{0\},
\tag{1.13}
\]
and its conformal metric $\gamma_C=\psi_C^4\delta$ has spherical ADM flux
\[
\mathcal M_C(r)=2Cq\,r^{1-q}+O(r^{-q})\longrightarrow+\infty
\qquad(r\to\infty).
\tag{1.14}
\]
Thus the formal divergence $2Cq\,r^{1-q}$ recorded in the archived report is the exact leading term of a unique decaying distributional boundary-value problem.

### Theorem C (geometry of the continued family and the $s=\tfrac54$ transition)

Let $1<s<\tfrac32$, $q=3-2s\in(0,1)$, $C>0$, and
\[
\gamma_C=(1+Cr^{-q})^4\bigl(dr^2+r^2d\Omega_2^2\bigr),\qquad r\in(0,\infty).
\tag{1.15}
\]
Its areal radius is
\[
R(r)=r\psi_C(r)^2=r+2Cr^{1-q}+C^2r^{1-2q},
\tag{1.16}
\]
and
\[
R'(r)=(1+x)\bigl(1-(2q-1)x\bigr),\qquad x:=Cr^{-q}>0.
\tag{1.17}
\]
There are three regimes separated by $s=\tfrac54$ ($q=\tfrac12$):

1. **Regime I: $1<s<\tfrac54$** ($\tfrac12<q<1$, $a:=2q-1=5-4s\in(0,1)$).  
   There is a unique rotational minimal sphere, at
   \[
   r_h=(Ca)^{1/q},\qquad
   \psi_C(r_h)=\frac{2q}{2q-1},\qquad
   R_h=(Ca)^{1/q}\left(\frac{2q}{2q-1}\right)^2,
   \tag{1.18}
   \]
   and it is a strict minimum of $R$, with
   \[
   R''(r_h)=\frac{2q^2}{(2q-1)r_h}>0.
   \tag{1.19}
   \]
   The metric is complete: the proper distance from any fixed radius to both $r\to0$ and $r\to\infty$ diverges. As $r\to0$,
   \[
   R(r)\sim C^2r^{-(2q-1)},\qquad
   L_0(r):=\int_r^{r_0}\psi_C(u)^2\,du\sim \frac{C^2}{2q-1}r^{-(2q-1)},
   \tag{1.20}
   \]
   so
   \[
   \lim_{r\to0}\frac{R(r)}{L_0(r)}=2q-1=a,
   \qquad
   \lim_{r\to0}\frac{dR}{dL_0}=a .
   \tag{1.21}
   \]
   The second end is asymptotically conical with cone factor $a\in(0,1)$; its Misner--Sharp mass diverges:
   \[
   \frac{R}{2}\left[1-\left(\frac{dR}{dL_0}\right)^2\right]
   \sim \frac{1-a^2}{2}\,C^2r^{-(2q-1)}\longrightarrow+\infty .
   \tag{1.22}
   \]
2. **Regime II: $s=\tfrac54$** ($q=\tfrac12$).  
   $R'(r)=1+Cr^{-1/2}>0$ for all $r>0$, so there is no rotational minimal sphere. As $r\to0$,
   \[
   R(r)=C^2+2Cr^{1/2}+r\longrightarrow C^2,
   \qquad
   L_0(r)=C^2\log\frac1r+r_0+4C\sqrt{r_0}+C^2\log r_0+o(1)\longrightarrow\infty .
   \tag{1.23}
   \]
   The second end is asymptotically cylindrical with limiting areal radius $C^2$ at infinite proper distance; $dR/dL_0\to0$.
3. **Regime III: $\tfrac54<s<\tfrac32$** ($0<q<\tfrac12$).  
   $R'(r)=1+2(1-q)x+(1-2q)x^2>0$ for all $r>0$, so there is no rotational minimal sphere. The radial distance to $r=0$ is finite:
   \[
   L_{\max}:=\int_0^{r_0}\psi_C(u)^2\,du<\infty,
   \tag{1.24}
   \]
   and, as $r\to0$,
   \[
   L_{\max}-L_0(r)=\int_0^r\psi_C(u)^2\,du
   \sim \frac{C^2}{1-2q}\,r^{1-2q},
   \qquad
   R(r)\sim C^2r^{1-2q},
   \tag{1.25}
   \]
   hence
   \[
   \lim_{r\to0}\frac{R(r)}{L_{\max}-L_0(r)}=1-2q=4s-5\in(0,1).
   \tag{1.26}
   \]
   The metric completion adds a conical point at finite proper distance with cone angle $2\pi(1-2q)$; the punctured manifold is incomplete.

In all three regimes the outer end $r\to\infty$ has $\psi_C\to1$ and $R/r\to1$, but $\psi_C-1=Cr^{-q}$ with $q<1$, so it fails the standard ADM asymptotic condition $\psi-1=O(r^{-1})$ and its ADM flux diverges as in (1.14). Moreover the ordinary scalar curvature is strictly positive:
\[
{}^{(3)}R[\gamma_C]=-8\psi_C^{-5}\Delta\psi_C
=\frac{8Cq(1-q)\,r^{-q-2}}{(1+Cr^{-q})^5}>0
\quad(r>0).
\tag{1.27}
\]

### Theorem D (nonlinear fractional Hamiltonian constraint)

Consider
\[
A_s\psi=2\pi G\rho\,\psi^5\quad\text{in }\mathcal S'(\mathbb R^3),\qquad
\psi>0,\qquad \psi(x)\to1\quad(|x|\to\infty),
\tag{1.28}
\]
with $1<s<\tfrac32$ and $0\le\rho\in C_c(\mathbb R^3)$.

1. **Small-source existence and uniqueness.** Let $\operatorname{supp}\rho\subset B(0,R)$ and put $g:=2\pi G\rho$. Define
   \[
   M_R:=\frac{4\pi(3R)^{3-q}}{(3-q)\kappa_s}.
   \tag{1.29}
   \]
   If
   \[
   M_R\|g\|_{L^\infty}\le \frac1{64},
   \tag{1.30}
   \]
   then (1.28) has a unique solution with $\|u\|_{L^\infty}\le\tfrac12$, where $u:=\psi-1$. It satisfies $u\in C^2\cap C_0$, $\psi\ge1$, and if $\rho\not\equiv0$ then $\psi>1$ everywhere. Its tail and flux obey Theorem A with the positive effective charge
   \[
   Q_{\rm eff}:=\int_{\mathbb R^3}g(x)\psi(x)^5\,dx>0,
   \qquad
   u(r\omega)=\frac{Q_{\rm eff}}{\kappa_s}r^{-q}+O(r^{-q-1}),
   \tag{1.31}
   \]
   and therefore $\mathcal M(r)\sim 2qQ_{\rm eff}\kappa_s^{-1}r^{1-q}\to+\infty$.
2. **Global no-finite-mass theorem (no smallness assumption).** Let $g=2\pi G\rho\in C_c(\mathbb R^3)$, $g\ge0$, $g\not\equiv0$, and let $\psi\in C^2(\mathbb R^3)$ be any positive solution of $A_s\psi=g\psi^5$ with $\psi(x)\to1$ at infinity. Then
   \[
   Q_{\rm eff}=\int g\psi^5>0,\qquad
   \psi(x)-1=\frac{Q_{\rm eff}}{\kappa_s}r^{-q}+O(r^{-q-1}),
   \tag{1.32}
   \]
   and the ADM flux diverges to $+\infty$ as $2qQ_{\rm eff}\kappa_s^{-1}r^{1-q}$. In particular, no positive decaying solution with compactly supported nonnegative source can be asymptotically flat with finite ADM mass.

All constants in (1.2), (1.7), (1.11), (1.18), (1.19), (1.23), (1.26), (1.29), (1.30) are explicit.

---

## 2. Definitions, Fourier conventions and the fundamental solution

### 2.1 The fractional operator on tempered distributions

Let $\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx$ be the Fourier transform, extended to $\mathcal S'(\mathbb R^3)$ by duality. For every real $s>0$ define
\[
A_s:=(-\Delta)^s,\qquad
\widehat{A_su}(\xi)=|\xi|^{2s}\widehat u(\xi)\quad\text{in }\mathcal S'(\mathbb R^3).
\tag{2.1}
\]
For $s=1$, $A_1=-\Delta$. For $0<s<1$ this agrees with the integral fractional Laplacian of the archived report; for $1<s<\tfrac32$ we use (2.1), which is the same Fourier multiplier and is the natural higher-order nonlocal operator. Since $2s\in(2,3)$ in our range, the symbol grows at infinity but remains smooth away from $\xi=0$, and $A_s$ is locally hypoelliptic there.

The conformal fractional curvature is still
\[
\mathcal R_s[\psi]:=8\psi^{-5}A_s\psi\qquad(\psi>0),
\tag{2.2}
\]
interpreted distributionally when $A_s\psi$ is a distribution. The archived dilation obstruction (weight $\lambda^{2-2s}$) remains in force; our results are deliberately restricted to the fixed Euclidean chart, exactly as in Part VI.

### 2.2 Homogeneous Fourier transform and the constant $\kappa_s$

**Lemma 2.1.** For every $0<q<3$,
\[
\widehat{|x|^{-q}}(\xi)
=2^{3-q}\pi^{3/2}
\frac{\Gamma\!\left(\frac{3-q}{2}\right)}{\Gamma(q/2)}
\,|\xi|^{q-3}
\quad\text{in }\mathcal S'(\mathbb R^3).
\tag{2.3}
\]

**Proof.** For $0<q<3$ and $x\ne0$,
\[
|x|^{-q}=\frac{1}{\Gamma(q/2)}\int_0^\infty t^{q/2-1}e^{-t|x|^2}\,dt .
\tag{2.4}
\]
The Gaussian Fourier transform is $\widehat{e^{-t|x|^2}}(\xi)=(\pi/t)^{3/2}e^{-|\xi|^2/(4t)}$, hence
\[
\widehat{|x|^{-q}}(\xi)
=\frac{\pi^{3/2}}{\Gamma(q/2)}
\int_0^\infty t^{q/2-5/2}e^{-|\xi|^2/(4t)}\,dt .
\tag{2.5}
\]
For $\xi\ne0$, substitute $u=|\xi|^2/(4t)$ (so $t=|\xi|^2/(4u)$ and $dt=-|\xi|^2u^{-2}du/4$). This gives
\[
\widehat{|x|^{-q}}(\xi)
=\frac{\pi^{3/2}2^{3-q}}{\Gamma(q/2)}\,|\xi|^{q-3}
\int_0^\infty e^{-u}u^{\frac{3-q}{2}-1}\,du
=2^{3-q}\pi^{3/2}\frac{\Gamma\!\left(\frac{3-q}{2}\right)}{\Gamma(q/2)}|\xi|^{q-3},
\]
which is locally integrable at $\xi=0$ precisely because $q-3>-3$, and is integrable at infinity because $q-3<-3<0$. The Fubini steps are justified by the absolute integrability of the $t$-integrand near $0$ and $\infty$ for $\xi\ne0$; both sides are locally integrable tempered distributions, so the identity holds in $\mathcal S'$. $\square$

**Corollary 2.2 (fundamental solution).** Let $1<s<\tfrac32$, $q=3-2s\in(0,1)$, and let $\kappa_s$ be as in (1.2). Then
\[
\widehat{|x|^{-q}}(\xi)=\kappa_s|\xi|^{-2s}.
\tag{2.6}
\]
Since $|\xi|^{-2s}$ is locally integrable at $0$ exactly when $2s<3$, multiplying (2.6) by $|\xi|^{2s}$ gives $\kappa_s$ in $\mathcal S'$; hence (1.3) holds.

**Remark 2.3 (normalisation checks and boundary).** At $s=1$ ($q=1$), $\kappa_1=2^2\pi^{3/2}\Gamma(1)/\Gamma(1/2)=4\pi$, recovering $-\Delta(1/r)=4\pi\delta_0$. At $s\uparrow\tfrac32$ ($q\downarrow0$),
\[
\kappa_s\sim 2\pi^2 q=2\pi^2(3-2s)\longrightarrow0,
\tag{2.7}
\]
because $\Gamma(q/2)\sim 2/q$ and $2^3\pi^{3/2}\Gamma(3/2)=4\pi^2$. Thus the fundamental solution degenerates at $s=\tfrac32$: the power $|x|^{-q}$ tends to the constant $1$ while its coefficient tends to zero. The boundary $s=\tfrac32$ (where $2s=3$ and $|x|^{-q}$ ceases to decay) is excluded from the present theorem.

---

## 3. The decaying BVP for $1<s<\tfrac32$

We prove Theorem A in four steps.

### 3.1 Existence, regularity and positivity

Let $\sigma\in C_c(\mathbb R^3)$. Since $\sigma$ has compact support, $\widehat\sigma$ is Schwartz: all moments $x^\alpha\sigma$ are in $L^1$, so $\widehat\sigma\in C^\infty$ with all derivatives bounded. For $1<s<\tfrac32$, the function $|\xi|^{-2s}$ is locally integrable near $0$ and smooth away from $0$; hence
\[
H(\xi):=|\xi|^{-2s}\widehat\sigma(\xi)\in\mathcal S'(\mathbb R^3).
\tag{3.1}
\]
Its inverse Fourier transform is $u=G_s*\sigma$ because $\widehat{G_s}=|\xi|^{-2s}$ by (2.6). Multiplying (3.1) by $|\xi|^{2s}$ gives $\widehat\sigma$, so $A_su=\sigma$ in $\mathcal S'$.

**Regularity.** Since $q\in(0,1)$,
\[
\partial^\alpha G_s(x)=O(|x|^{-q-|\alpha|})\qquad(|\alpha|\le2),
\tag{3.2}
\]
and $q+2<3$, so $\partial^\alpha G_s\in L^1_{\mathrm{loc}}(\mathbb R^3)$ for $|\alpha|\le2$. Because $\sigma$ is bounded and compactly supported, differentiating under the convolution integral is justified and gives $u\in C^2(\mathbb R^3)$ with
\[
\partial_i\partial_j u(x)=\int_{\mathbb R^3}\partial_i\partial_jG_s(x-y)\,\sigma(y)\,dy .
\tag{3.3}
\]
At infinity, for $|x|=r\ge2R_0$ and $y\in\operatorname{supp}\sigma$,
\[
|x-y|^{-q}\le (r-R_0)^{-q}\le 2^q r^{-q},
\tag{3.4}
\]
so $|u(x)|\le2^q r^{-q}\|\sigma\|_{L^1}/\kappa_s\to0$. Thus $u\in C^2\cap C_0$. If $\sigma\ge0$ and nonzero, the kernel $|x-y|^{-q}>0$ for $y\ne x$ gives $u(x)>0$ at every $x$ (the single point $y=x$ has measure zero).

### 3.2 Uniqueness via the polynomial kernel

Suppose $u\in C^2(\mathbb R^3)\cap C_0(\mathbb R^3)$ solves $A_su=\sigma$ in $\mathcal S'$. Then $u\in L^\infty\subset\mathcal S'$, and
\[
|\xi|^{2s}\widehat u=\widehat\sigma .
\tag{3.5}
\]
Let $H=|\xi|^{-2s}\widehat\sigma$ as above and let $u_0=G_s*\sigma$. Then $|\xi|^{2s}(\widehat u-H)=0$. Since $|\xi|^{2s}$ is a smooth nonvanishing function away from $\xi=0$, the distribution $\widehat u-H$ is supported at $\{0\}$. Every distribution supported at a point is a finite linear combination of derivatives of $\delta_0$, hence its inverse Fourier transform is a polynomial $P(x)$. Therefore
\[
u=u_0+P .
\tag{3.6}
\]
Both $u$ and $u_0$ tend to $0$ as $|x|\to\infty$, so $P(x)\to0$ as $|x|\to\infty$; a polynomial with this property is identically zero. Thus $u=u_0$, proving uniqueness.

**Remark 3.1 (the extra higher-order conditions).** In the terminology of the open point, for $1<s<\tfrac32$ the operator $A_s$ has order $2s\in(2,3)$; globally on $\mathbb R^3$ its tempered homogeneous kernel contains the polynomials. The single global condition $u(x)\to0$ at infinity eliminates all of them, and the proof above shows that no further boundary condition is needed for the whole-space decaying problem. On a bounded domain, boundary traces would instead be required; we do not treat that setting.

### 3.3 Explicit far-field expansion

Let $\operatorname{supp}\sigma\subset B(0,R_0)$, $|x|=r\ge4R_0$, $\omega=x/r$, $y\in\operatorname{supp}\sigma$. Put
\[
z:= -2\frac{\omega\cdot y}{r}+\frac{|y|^2}{r^2}.
\tag{3.7}
\]
Since $r\ge4R_0$ and $|y|\le R_0$,
\[
|z|\le2\frac{R_0}{r}+\frac{R_0^2}{r^2}\le\frac12+\frac1{16}=\frac9{16}<1.
\tag{3.8}
\]
Taylor's theorem for $f(z)=(1+z)^{-q/2}$ gives
\[
(1+z)^{-q/2}=1-\frac q2 z+\frac{f''(\xi)}2z^2,
\tag{3.9}
\]
and for $|z|\le9/16$,
\[
|f''(\xi)|\le\frac{q(q+2)}8\left(1-\frac9{16}\right)^{-\frac q2-2}
=\frac{q(q+2)}8\left(\frac{16}{7}\right)^{\frac q2+2}.
\tag{3.10}
\]
Moreover, using $R_0/r\le1/4$,
\[
z^2\le\left(2\frac{R_0}{r}+\frac{R_0^2}{r^2}\right)^2
\le\frac{81}{16}\frac{R_0^2}{r^2}.
\tag{3.11}
\]
Since $|x-y|^{-q}=r^{-q}(1+z)^{-q/2}$ and $-\frac q2z = q(\omega\cdot y)/r-\frac q2|y|^2/r^2$, inserting (3.9)--(3.11) and integrating against $\sigma$ yields (1.6) with
\[
|E(x)|\le \frac{r^{-q}}{\kappa_s}
\left[\frac{q(q+2)}{16}\left(\frac{16}{7}\right)^{\frac q2+2}\right]
\frac{81}{16}\frac{R_0^2}{r^2}\int|\sigma(y)|\,dy
=\frac{C_E(q)R_0^2\|\sigma\|_{L^1}}{\kappa_s r^{q+2}},
\]
which is (1.8) with (1.7).

For the radial derivative, differentiate $|r\omega-y|^{-q}$:
\[
\partial_r u(r\omega)=\frac{1}{\kappa_s}\int_{\mathbb R^3}
-q(r-\omega\cdot y)|r\omega-y|^{-q-2}\sigma(y)\,dy.
\tag{3.12}
\]
Write \(r-\omega\cdot y=r(1-a)\) with \(a=(\omega\cdot y)/r\), and
\(|r\omega-y|^{-q-2}=r^{-q-2}(1+z)^{-(q+2)/2}\). For $r\ge4R_0$, $|a|\le1/4$ and $|z|\le9/16$. Put $h(a,z):=(1-a)(1+z)^{-(q+2)/2}$. Then $h(0,0)=1$ and
\[
|h(a,z)-1|\le C_2(q)\frac{R_0}{r},
\tag{3.13}
\]
where explicitly one may take
\[
C_2(q):=\left(\frac{16}{7}\right)^{\frac{q+2}{2}}
+\frac{9(q+2)}{8}\left(\frac{16}{7}\right)^{\frac{q+2}{2}+1}.
\]
Indeed, on $|z|\le9/16$ one has $|(1+z)^{-(q+2)/2}|\le(16/7)^{(q+2)/2}$ and
$\bigl|\frac{d}{dz}(1+z)^{-(q+2)/2}\bigr|\le\frac{q+2}{2}(16/7)^{(q+2)/2+1}$,
while $|a|\le R_0/r$ and $|z|\le\frac94R_0/r$.
Therefore
\[
\partial_r u(r\omega)
=-\frac{q}{\kappa_s r^{q+1}}\int_{\mathbb R^3}\bigl(1+O(C_2(q)R_0/r)\bigr)\sigma(y)\,dy
=-\frac{qQ}{\kappa_s r^{q+1}}+R_{\partial}(r),
\tag{3.14}
\]
with
\[
|R_\partial(r)|\le \frac{q\,C_2(q)R_0\|\sigma\|_{L^1}}{\kappa_s r^{q+2}}.
\tag{3.15}
\]
This is (1.9) with explicit constants.

### 3.4 The ADM flux

Define $\mathcal M_\sigma(r)$ by (1.10). Inserting (3.14) and integrating over $S^2$ (area $4\pi$) gives
\[
\mathcal M_\sigma(r)
=-\frac{r^2}{2\pi}\left[-\frac{4\pi qQ}{\kappa_s r^{q+1}}+O\!\left(\frac{R_0\|\sigma\|_{L^1}}{r^{q+2}}\right)\right]
=\frac{2qQ}{\kappa_s}r^{1-q}+O\!\left(\frac{R_0\|\sigma\|_{L^1}}{r^q}\right),
\tag{3.16}
\]
with the explicit error bound
\[
\left|\mathcal M_\sigma(r)-\frac{2qQ}{\kappa_s}r^{1-q}\right|
\le \frac{2qC_2(q)R_0\|\sigma\|_{L^1}}{\kappa_s r^q}.
\tag{3.17}
\]
For $q\in(0,1)$, $1-q>0$. If $Q\ne0$, the leading term has magnitude $\asymp r^{1-q}\to\infty$ and sign $\operatorname{sgn}Q$, while the error is $O(r^{-q})\to0$. If $Q=0$, the leading term vanishes and the bound (3.17) gives $\mathcal M_\sigma(r)=O(r^{-q})\to0$.

This proves Theorem A. Note also that the leading coefficient is continuous into $s=1$:
\[
\lim_{s\downarrow1}\frac{2q}{\kappa_s}\Big|_{q=3-2s}
=\frac{2}{4\pi}=\frac{1}{2\pi},
\tag{3.18}
\]
recovering the archived $s=1$ value $m_{\rm ADM}=Q/(2\pi)$; for every fixed $s>1$, however, the factor $r^{1-q}$ diverges as $r\to\infty$. This is the precise sense in which the $s\downarrow1$ and $r\to\infty$ limits do not commute for the higher-order continuation.

### 3.5 The point-defect family

Equation (1.3) and $A_s(1)=0$ give $A_s\psi_C=C\kappa_s\delta_0$. Away from $0$, $\delta_0$ vanishes, and $\psi_C>0$, so $\mathcal R_s[\psi_C]=8\psi_C^{-5}A_s\psi_C=0$ there; this proves Theorem B with $Q=C\kappa_s$ in (1.11) and \(2q(C\kappa_s)/\kappa_s=2Cq\).

---

## 4. Geometry of the continued family: proof of Theorem C

Let $\psi=\psi_C=1+Cr^{-q}$, $R(r)=r\psi^2=r+2Cr^{1-q}+C^2r^{1-2q}$. Put $x=Cr^{-q}>0$. Then
\[
R'(r)=1+2(1-q)x+(1-2q)x^2=(1+x)\bigl(1-(2q-1)x\bigr),
\tag{4.1}
\]
which is (1.17). Equivalently, in powers of $r$,
\[
R'(r)=\frac{(C+r^q)\bigl(r^q-C(2q-1)\bigr)}{r^{2q}}.
\tag{4.2}
\]

### 4.1 Regime I: $1<s<\tfrac54$, equivalently $\tfrac12<q<1$

Here $a:=2q-1\in(0,1)$. By (4.2), $R'(r)=0$ exactly when $r^q=Ca$, i.e.
\[
r_h=(Ca)^{1/q},
\tag{4.3}
\]
and $R'<0$ for $r<r_h$, $R'>0$ for $r>r_h$. Hence $r_h$ is the unique critical radius and a strict minimum. With $x_h=1/a$,
\[
\psi(r_h)=1+x_h=1+\frac1a=\frac{2q}{2q-1},
\]
and
\[
R_h=r_h\psi(r_h)^2=(Ca)^{1/q}\left(\frac{2q}{2q-1}\right)^2,
\]
which is (1.18). For a rotational sphere $r=\mathrm{const}$ in a spherically symmetric metric, the mean curvature is proportional to $dR/d\ell=R'/\psi^2$ (up to a positive factor); hence $R'=0$ is exactly the minimal-sphere condition. There are no other rotational minimal spheres.

To compute $R''(r_h)$, differentiate $R'=(1+x)(1-ax)$ with respect to $x$:
\[
\frac{dR'}{dx}= (1-ax)-a(1+x),\qquad
\left.\frac{dR'}{dx}\right|_{x=1/a}=0-(a+1)=-2q.
\]
Since $dx/dr=-qCr^{-q-1}=-qx/r$, at $r=r_h$,
\[
R''(r_h)=(-2q)\left(-\frac{q}{a r_h}\right)=\frac{2q^2}{(2q-1)r_h}>0,
\]
proving (1.19).

Near $r\to0$,
\[
R(r)=C^2r^{-(2q-1)}+2Cr^{1-q}+r
\sim C^2r^{-(2q-1)},
\tag{4.4}
\]
because $1-q>1-2q$ (their difference is $q>0$). For the proper radial distance from a fixed $r_0>0$ to $r<r_0$,
\[
L_0(r):=\int_r^{r_0}\psi(u)^2\,du
=\int_r^{r_0}\left(1+2Cu^{-q}+C^2u^{-2q}\right)du .
\tag{4.5}
\]
Here
\[
\int_r^{r_0}C^2u^{-2q}\,du
=\frac{C^2}{2q-1}\left(r^{1-2q}-r_0^{1-2q}\right)
\sim\frac{C^2}{2q-1}r^{-(2q-1)},
\]
while $\int_r^{r_0}2Cu^{-q}du=O(r^{1-q})\to0$ and $\int_r^{r_0}1\,du=O(1)$. Therefore $L_0(r)\sim C^2(2q-1)^{-1}r^{-(2q-1)}$, and (1.20) follows. Consequently
\[
\frac{R(r)}{L_0(r)}\longrightarrow\frac{C^2}{C^2/(2q-1)}=2q-1=a.
\tag{4.6}
\]
Since $dL_0/dr=-\psi^2$,
\[
\frac{dR}{dL_0}=-\frac{R'}{\psi^2}
=-\frac{C^2(1-2q)r^{-2q}+2C(1-q)r^{-q}+1}
{1+2Cr^{-q}+C^2r^{-2q}}
\longrightarrow 2q-1=a.
\tag{4.7}
\]
The Misner--Sharp mass of the rotational spheres is
\[
m_{\rm MS}(r)=\frac{R(r)}2\left[1-\left(\frac{dR}{dL_0}\right)^2\right]
\sim\frac{C^2r^{-(2q-1)}}2(1-a^2)\longrightarrow+\infty
\tag{4.8}
\]
because $R\to\infty$ and $1-a^2>0$. At the outer end $r\to\infty$, $R\sim r$ and $\int^{r}\psi^2du\sim r\to\infty$, so the metric is complete at both ends.

### 4.2 Regime II: $s=\tfrac54$, equivalently $q=\tfrac12$

Now $2q-1=0$, so (4.1) gives
\[
R'(r)=1+Cr^{-1/2}>0\qquad(r>0).
\tag{4.9}
\]
Thus there is no rotational minimal sphere. Moreover
\[
R(r)=r+2Cr^{1/2}+C^2\longrightarrow C^2\quad(r\to0).
\tag{4.10}
\]
The radial distance is, with $r_0>0$ fixed,
\[
L_0(r)=\int_r^{r_0}\left(1+2Cu^{-1/2}+C^2u^{-1}\right)du
=C^2\log\frac{r_0}{r}+4C(\sqrt{r_0}-\sqrt r)+(r_0-r),
\]
so
\[
L_0(r)=C^2\log\frac1r+\left(r_0+4C\sqrt{r_0}+C^2\log r_0\right)+o(1)\longrightarrow\infty .
\tag{4.11}
\]
Finally
\[
\frac{dR}{dL_0}=-\frac{R'}{\psi^2}
=-\frac{1+Cr^{-1/2}}{(1+Cr^{-1/2})^2}
=-\frac{1}{1+Cr^{-1/2}}\longrightarrow0,
\tag{4.12}
\]
so the areal radius tends to the finite value $C^2$ at infinite proper distance: an asymptotically cylindrical end.

### 4.3 Regime III: $\tfrac54<s<\tfrac32$, equivalently $0<q<\tfrac12$

Here $1-2q>0$, and
\[
R'(r)=1+2(1-q)x+(1-2q)x^2>0\qquad(x>0),
\tag{4.13}
\]
so again there is no rotational minimal sphere. As $r\to0$, every power term in $R$ tends to zero, so $R(r)\to0$; explicitly
\[
R(r)=C^2r^{1-2q}+2Cr^{1-q}+r\sim C^2r^{1-2q}
\tag{4.14}
\]
because $1-2q<1-q<1$. The radial distance from $r$ to $r_0$ has the finite limit
\[
L_{\max}:=\int_0^{r_0}\psi(u)^2\,du<\infty
\tag{4.15}
\]
since $2q<1$ makes $\int_0^{r_0}u^{-2q}du$ converge. Moreover
\[
L_{\max}-L_0(r)=\int_0^r\left(1+2Cu^{-q}+C^2u^{-2q}\right)du
=\frac{C^2}{1-2q}r^{1-2q}+O(r^{1-q}),
\tag{4.16}
\]
so
\[
\frac{R(r)}{L_{\max}-L_0(r)}\longrightarrow
\frac{C^2}{C^2/(1-2q)}=1-2q=4s-5\in(0,1).
\tag{4.17}
\]
Thus in the metric completion the boundary $r=0$ is reached at finite proper distance $L_{\max}$, and the areal radius vanishes linearly in the remaining distance $s_{\rm tip}:=L_{\max}-L_0(r)$ with slope $1-2q$. This is a conical point with cone angle $2\pi(1-2q)$; the punctured manifold is incomplete.

### 4.4 The outer end and ordinary scalar curvature

For all $q\in(0,1)$, as $r\to\infty$,
\[
\psi_C(r)=1+Cr^{-q}\to1,\qquad \frac{R(r)}r=\psi_C(r)^2\to1,\qquad
\int_{r_0}^{r}\psi_C^2\,du\longrightarrow\infty.
\tag{4.18}
\]
However, $\psi_C-1=Cr^{-q}$ with $q<1$ decays more slowly than $r^{-1}$, so the standard ADM asymptotic condition is violated and (1.14) gives a divergent ADM flux. Notice that the decay rate $r^{-q}$ is *slower* than $r^{-1}$ precisely because $q<1$, which is another expression of $s>1$.

For the ordinary scalar curvature, using $A_1=-\Delta$, $\Delta\psi_C=\psi_C''+2\psi_C'/r=Cq(q-1)r^{-q-2}$, we get
\[
{}^{(3)}R[\gamma_C]=-8\psi_C^{-5}\Delta\psi_C
=-8\frac{Cq(q-1)r^{-q-2}}{(1+Cr^{-q})^5}
=\frac{8Cq(1-q)r^{-q-2}}{(1+Cr^{-q})^5}>0.
\tag{4.19}
\]
Its endpoint behaviours are
\[
{}^{(3)}R[\gamma_C]\sim 8Cq(1-q)r^{-q-2}\to0^+\quad(r\to\infty),
\tag{4.20}
\]
and
\[
{}^{(3)}R[\gamma_C]\sim 8q(1-q)C^{-4}r^{4q-2}\quad(r\to0).
\tag{4.21}
\]
Thus in Regime I it tends to $0$ at the conical end; in Regime II it tends to the finite positive value $2C^{-4}$; and in Regime III it diverges to $+\infty$ as \(8q(1-q)/[(1-2q)^2(L_{\max}-L_0)^2]\). This is the opposite sign to the archived $0<s<1$ family, where the ordinary scalar curvature was strictly negative. Therefore the Penrose obstruction of the archived range does not reappear here; instead positive scalar curvature coexists with an infinite ADM mass.

This proves Theorem C.

---

## 5. The nonlinear fractional Hamiltonian constraint

The time-symmetric fractional constraint is
\[
8\psi^{-5}A_s\psi=16\pi G\rho\quad\Longleftrightarrow\quad
A_s\psi=2\pi G\rho\,\psi^5 .
\tag{5.1}
\]
Set $g:=2\pi G\rho\in C_c(\mathbb R^3)$, $g\ge0$, $u:=\psi-1$. Then (5.1) becomes
\[
A_su=g(1+u)^5,\qquad u\to0\quad\text{at infinity}.
\tag{5.2}
\]
By Theorem A, any $u\in C^2\cap C_0$ solving (5.2) with $\sigma:=g(1+u)^5\in C_c$ must satisfy $u=G_s*\sigma$.

### 5.1 Small-source existence: proof of Theorem D(1)

Assume $\operatorname{supp}g\subset B(0,R)$. For every $x\in\mathbb R^3$ we claim
\[
\int_{B(0,R)}|x-y|^{-q}\,dy\le \frac{4\pi(3R)^{3-q}}{3-q}.
\tag{5.3}
\]
Indeed, if $|x|\le2R$, then $B(0,R)\subset B(x,3R)$ and the integral is at most $\int_{B(x,3R)}|x-y|^{-q}dy=4\pi(3R)^{3-q}/(3-q)$. If $|x|\ge2R$, then $|x-y|\ge|x|-R\ge|x|/2\ge R$ on $B(0,R)$, so the integral is at most $|B(0,R)|R^{-q}=\frac{4\pi}{3}R^{3-q}\le4\pi(3R)^{3-q}/(3-q)$ because $(3-q)3^{3-q}\ge3$ for $q\in(0,1)$. This proves (5.3), and hence, with $M_R$ from (1.29),
\[
\sup_{x\in\mathbb R^3}\int_{\mathbb R^3}G_s(x-y)g(y)\,dy
\le M_R\|g\|_{L^\infty}.
\tag{5.4}
\]

Let $K:=M_R\|g\|_{L^\infty}$ and assume $K\le1/64$. Consider the closed ball
\[
\mathcal B:=\{u\in C_b(\mathbb R^3):\|u\|_{L^\infty}\le\tfrac12\}
\]
and the map
\[
(Tu)(x):=\int_{\mathbb R^3}G_s(x-y)g(y)(1+u(y))^5\,dy .
\tag{5.5}
\]
For $u\in\mathcal B$, $1+u\in[\tfrac12,\tfrac32]$, so $0\le(1+u)^5\le(3/2)^5$. By (5.4),
\[
\|Tu\|_{L^\infty}\le K\left(\frac32\right)^5
\le \frac{243}{2048}<\frac12,
\tag{5.6}
\]
so $T(\mathcal B)\subset\mathcal B$. For $u,v\in\mathcal B$,
\[
|(1+u)^5-(1+v)^5|
\le 5\left(\frac32\right)^4|u-v|,
\]
and therefore
\[
\|Tu-Tv\|_{L^\infty}
\le 5K\left(\frac32\right)^4\|u-v\|_{L^\infty}
\le\frac{405}{1024}\|u-v\|_{L^\infty}.
\tag{5.7}
\]
Since the constant is $<1$, Banach's fixed-point theorem gives a unique $u\in\mathcal B$ with $u=Tu$. Because $g\ge0$ and $1+u>0$, $u=Tu\ge0$; if $g\not\equiv0$, the strict positivity of the kernel gives $u(x)>0$ for all $x$. As $g(1+u)^5$ is continuous and compactly supported, Theorem A gives $u\in C^2\cap C_0$. Setting $\psi:=1+u$ gives the solution of (1.28).

Finally, $\sigma:=g(1+u)^5\ge0$ is nonzero compactly supported and $Q_{\rm eff}=\int\sigma>0$; the far-field formula (1.6) and flux (1.11) give (1.31) and divergence of $\mathcal M$ to $+\infty$. This proves Theorem D(1).

### 5.2 Global no-finite-mass theorem: proof of Theorem D(2)

Let $\psi\in C^2$ be positive, $\psi\to1$ at infinity, and satisfy $A_s\psi=g\psi^5$ with $g\in C_c$, $g\ge0$ nonzero. Then $u:=\psi-1$ is bounded, tends to $0$, and $\sigma:=g\psi^5$ is continuous with compact support. By the proof of Theorem A (which only used $\sigma\in C_c$), $u=G_s*\sigma$. Since $g\ge0$, $\psi>0$, and $g\not\equiv0$, we have
\[
Q_{\rm eff}=\int\sigma=\int g\psi^5>0.
\tag{5.8}
\]
Theorem A then gives
\[
u(r\omega)=\frac{Q_{\rm eff}}{\kappa_s}r^{-q}+O(r^{-q-1}),\qquad
\mathcal M(r)=\frac{2qQ_{\rm eff}}{\kappa_s}r^{1-q}+O(r^{-q})\longrightarrow+\infty.
\tag{5.9}
\]
This proves Theorem D(2) with no smallness hypothesis. Notice that the theorem rules out a finite-mass asymptotically flat positive solution for any amplitude of a nonnegative compact source in the range $1<s<\tfrac32$; it does not assert nonexistence of the positive decaying solution (indeed the small-source theorem produces one).

---

## 6. Explicit constants and numerical verification

The main exact constants are:

- fundamental-solution coefficient \(\displaystyle \kappa_s=2^{2s}\pi^{3/2}\Gamma(s)/\Gamma\!\left(\frac{3-2s}{2}\right)\), with \(\kappa_1=4\pi\) and \(\kappa_s\sim2\pi^2(3-2s)\) as \(s\uparrow\frac32\);
- far-field coefficient \(Q/\kappa_s\) and radial-derivative coefficient \(-qQ/\kappa_s\), \(q=3-2s\);
- ADM-flux leading coefficient \(2qQ/\kappa_s=2(3-2s)Q/\kappa_s\);
- expansion error constant \(C_E(q)=\frac{81}{256}q(q+2)(16/7)^{q/2+2}\);
- derivative error constant \(C_2(q)=(16/7)^{(q+2)/2}+\frac{9(q+2)}{8}(16/7)^{(q+2)/2+1}\);
- minimal-sphere data \(a=2q-1=5-4s\), \(r_h=(Ca)^{1/q}\), \(R_h=(Ca)^{1/q}(2q/(2q-1))^2\), \(R''(r_h)=2q^2/[(2q-1)r_h]\);
- transition order \(s=\frac54\) (\(q=\frac12\));
- nonlinear smallness constant \(M_R\|g\|_\infty\le1/64\) with \(M_R=4\pi(3R)^{3-q}/((3-q)\kappa_s)\).

The deterministic script `verify.py` performs independent checks:

1. symbolic verification of the factorization of \(R'\), the threshold \(q=\frac12\), the minimal-sphere formulas, the scalar-curvature sign and the equality of the two expressions for \(\kappa_s\);
2. 50-digit evaluations of \(\kappa_s\) at several \(s\in(1,3/2)\) and checks of \(\kappa_1=4\pi\), positivity, and the asymptotic \(\kappa_s/(2\pi^2(3-2s))\to1\) as \(s\uparrow3/2\);
3. numerical evaluation of the exact radial convolution formula for \(u=G_s*\sigma\) for smooth compactly supported radial sources, checking the far-field tail \(Q/\kappa_s r^{-q}\), the pointwise radial derivative \( -qQ/\kappa_s r^{-q-1}\), the ADM-flux divergence \(2qQ/\kappa_s r^{1-q}\), and the explicit error bound (1.8);
4. a sign-changing zero-charge source verifying that the ADM flux tends to \(0\);
5. numerical checks of all three geometric regimes, including \(R'(r_h)=0\), \(R''(r_h)>0\), the limits \(R/L_0\to2q-1\), the cylindrical limit at \(q=\frac12\) with the exact finite constant in (1.23), and the conical limit at \(q=\frac12^-\) in (1.26);
6. a deterministic Gauss--Legendre fixed-point iteration for the nonlinear radial problem at a parameter satisfying (1.30), verifying convergence, positivity and the tail coefficient \(Q_{\rm eff}/\kappa_s\).

The saved output ends with `ALL CHECKS PASSED`.

---

## 7. Hypotheses, limitations and open points

1. **Range \(1<s<\tfrac32\).** The theorem uses \(2s<3\), so that \(|x|^{-q}\) with \(q=3-2s>0\) is a locally integrable decaying fundamental solution. At \(s=\tfrac32\) the coefficient \(\kappa_s\) vanishes; for \(s\ge\tfrac32\) the fundamental solution is no longer a decaying function and additional moment conditions on the source would be needed for a decaying solution. That higher range is not claimed here. In particular, the formal continuation for \(s\in[3/2,2)\) remains a separate problem.
2. **Fixed conformally flat chart.** The archived dilation obstruction is unchanged: \(\mathcal R_s\) has weight \(\lambda^{2-2s}\), equal to \(1\) only at \(s=1\). All statements are for the specified Euclidean operator \(A_s\), not a covariant geometric fractional Laplacian.
3. **Time-symmetric initial data.** Only the Hamiltonian constraint on a time-symmetric slice is analyzed; no Lorentzian evolution or constraint algebra is claimed.
4. **Decaying whole-space BVP.** The uniqueness class is \(u\in C^2\cap C_0\). We do not classify growing or polynomial solutions, nor boundary-value problems on bounded domains with prescribed traces. The minimal-sphere classification is for rotational spheres only.
5. **Nonlinear problem.** The small-source condition (1.30) is sufficient but not claimed sharp. The global no-finite-mass statement is unconditional for nonnegative compact sources, but existence of a positive decaying solution for large sources is not proved.
6. **No literature priority.** All formulas are derived here for the specified model; no claim of priority in the fractional-gravity or fractional-PDE literature is made.

---

## 8. Provenance

The separation between classical ingredients, the archived Part VI material and the results newly derived in this report is given in `sources.md`. The archived Part VI report is `.ultramath/smy3iinmw/m8/report.md` (and Part VI of `results/fractional_general_relativity_findings.tex`). The present work does not reprove any archived $0<s<1$ result; it supplies the missing higher-order \(1<s<3/2\) boundary-value classification, far-field/ADM analysis, geometric transition and nonlinear statements.
