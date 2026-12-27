# Fractional $\Phi^4_3$ at one loop: exact fish integrals, marginal beta function, and sharp UV classification

**Member:** m3 (swarm `smy50crzj`, direction d9 / narrow target N5).  
**Date:** 26 December 2026.  
**Files:** `report.md`, `verify.py`, `verify_output.txt`, `sources.md`.

## 0. Summary of the result

Work in Euclidean $d=3$ with $0<s<1$, mass parameter $m>0$ and quartic coupling $g\ge0$. Two standard realizations of a fractional scalar kinetic term with the same UV symbol $|p|^{2s}$ are treated side by side:
\[
\begin{aligned}
\text{Model A:}\qquad &S_A[\varphi]=\int_{\mathbb R^3}\Big[\frac12\varphi(-\Delta)^s\varphi+\frac12 m^{2s}\varphi^2+\frac{g}{4!}\varphi^4\Big]dx,
&&\widehat C_A(p)=\frac1{|p|^{2s}+m^{2s}},\\
\text{Model B:}\qquad &S_B[\varphi]=\int_{\mathbb R^3}\Big[\frac12\varphi(-\Delta+m^2)^s\varphi+\frac{g}{4!}\varphi^4\Big]dx,
&&\widehat C_B(p)=\frac1{(|p|^2+m^2)^s}.
\end{aligned}
\]
Model A is the inverse-sum spectral fractional $\Phi^4_3$ action (the free covariance used in the fractional $\Phi^4_3$ construction); Model B is the fractional-power massive covariance. Both are reflection positive for $0<s<1$ (Section 1), and both have the same UV scaling.

The theorem package proved here is:

1. **Sharp power-counting classification (Theorem 1).** The canonical dimension is $\Delta_\varphi=(3-2s)/2$, the quartic coupling has dimension $[g]=4s-3$, and a graph with $V$ quartic vertices and $E$ external legs has superficial degree
   \[
   D_s(V,E)=3+(3-4s)V-\frac{3-2s}{2}E .
   \]
   The threshold is $s=3/4$:
   * for $3/4<s<1$: finitely many primitively divergent diagrams; all $E\ge4$ diagrams are UV finite; the theory is power-counting superrenormalizable;
   * at $s=3/4$: $D_{3/4}(V,E)=3-\frac34 E$ is independent of $V$; only $E=2$ (power, mass) and $E=4$ (marginal) diverge; power-counting renormalizable;
   * for $0<s<3/4$: $D_s(V,4)=(3-4s)(V-1)$ grows linearly in $V$; infinitely many superficially divergent four-point graphs occur; power-counting nonrenormalizable.

2. **Exact one-loop four-point (fish) integrals (Theorem 2).** For $3/4<s<1$ the one-loop fish integral converges absolutely and, at zero external momentum,
   \[
   F_A(0;m,s)=\frac{m^{3-4s}}{4\pi^2 s}\;
   B\!\left(\frac{3}{2s},\,2-\frac{3}{2s}\right),
   \qquad
   F_B(0;m,s)=\frac{\Gamma(2s-\frac32)}{(4\pi)^{3/2}\Gamma(2s)}\,m^{3-4s},
   \]
   where $B$ is Euler's beta function. For Model B the full external-momentum dependence is also exact:
   \[
   F_B(P;m,s)=\frac{\Gamma(2s-\frac32)}{(4\pi)^{3/2}\Gamma(s)^2}
   \int_0^1du\,u^{s-1}(1-u)^{s-1}
   \big[m^2+u(1-u)P^2\big]^{\frac32-2s}.
   \]
   As $s\downarrow3/4$,
   \[
   F_A(0;m,s)=\frac{1}{8\pi^2(s-\frac34)}
   +\frac{-\log m-\frac23}{2\pi^2}+O(s-\tfrac34),
   \quad
   F_B(0;m,s)=\frac{1}{8\pi^2(s-\frac34)}
   +\frac{\log(2/m)-1}{2\pi^2}+O(s-\tfrac34).
   \]
   At $s=3/4$, with a radial cutoff $|k|\le\Lambda$,
   \[
   \int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}\,G_A(k)^2
   =\frac{1}{2\pi^2}\log\Lambda+\frac{-\log m-\frac23}{2\pi^2}+o(1),
   \]
   \[
   \int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}\,G_B(k)^2
   =\frac{1}{2\pi^2}\log\Lambda+\frac{\log(2/m)-1}{2\pi^2}+o(1).
   \]

3. **One-loop renormalization and marginal beta function (Theorem 3).** At order $g$ the two-point function is momentum independent (a tadpole only), so there is no one-loop wave-function renormalization: $Z_\varphi=1+O(g^2)$ and $\gamma_\varphi=0$ at one loop. The tadpole has UV degree $3-2s>0$ for every $0<s<1$ and
   \[
   \int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}\,G_{A,B}(k)
   =\frac{\Lambda^{3-2s}}{2\pi^2(3-2s)}+o(\Lambda^{3-2s}),
   \]
   hence it is a pure mass renormalization. At the marginal point $s=3/4$, the one-loop 1PI four-point function with the standard normalization $g\varphi^4/4!$ has UV divergence
   \[
   \Gamma^{(4)}_{1\text{-loop}}(P_i)
   =g-\frac{3g^2}{4\pi^2}\log\frac{\Lambda}{\mu}+\text{finite}+O(g^3),
   \]
   and therefore the minimal-subtraction coupling $g_R(\mu)=g-\frac{3g^2}{4\pi^2}\log(\Lambda/\mu)+O(g^3)$ obeys
   \[
   \beta(g_R):=\mu\frac{\partial g_R}{\partial\mu}\Big|_{g,\Lambda}
   =\frac{3g_R^2}{4\pi^2}+O(g_R^3)>0 .
   \]
   This is exactly four times the standard four-dimensional $\varphi^4$ one-loop coefficient $3g^2/(16\pi^2)$, because the one-loop scalar measure coefficient at $s=3/4$ is
   $\int d^3k/(2\pi)^3\,k^{-3}= \frac{1}{2\pi^2}\log\Lambda$ rather than the four-dimensional $ \frac{1}{8\pi^2}\log\Lambda$.

4. **Sharp consequences.**
   * For $3/4<s<1$ the four-point sector is UV finite at one loop and in fact at every loop (Theorem 1), so the quartic coupling needs no UV renormalization; only the finitely many two-point divergences need mass/kinetic counterterms.
   * At $s=3/4$ the one-loop beta function is strictly positive; within one-loop perturbation theory the coupling increases towards the UV (Landau-pole behavior), so this marginal point is not asymptotically free.
   * For $0<s<3/4$ the UV degree of the four-point graphs grows with the number of vertices, so no finite set of local counterterms can renormalize the theory at the level of power counting.

The new content is the exact one-loop renormalization package (Theorems 1--3 with exact constants and beta function). The reflection-positivity/OS background of Section 1 is standard and imported from the archived swarm results and the constructive fractional $\Phi^4_3$ literature; it is recorded to fix the model and is not claimed as new.

---

## 1. Models, conventions, and imported OS background

### 1.1 Fourier conventions and propagators

Use
\[
\widehat f(p)=\int_{\mathbb R^3}e^{-ip\cdot x}f(x)\,dx,\qquad
f(x)=\int_{\mathbb R^3}\frac{d^3p}{(2\pi)^3}e^{ip\cdot x}\widehat f(p).
\]
The free Euclidean two-point functions (covariances) are
\[
\widehat C_A(p)=\frac1{|p|^{2s}+m^{2s}},\qquad
\widehat C_B(p)=\frac1{(|p|^2+m^2)^s}.
\]
$(-\Delta)^s$ is the spectral fractional Laplacian with symbol $|p|^{2s}$ (the normalization is the one of the standard fractional Laplacian, equivalently the Dirichlet form $\int |p|^{2s}|\widehat\varphi|^2dp$). In Model B, $(-\Delta+m^2)^s$ has symbol $(|p|^2+m^2)^s$. Both propagators behave as $G(p)=|p|^{-2s}(1+O(|p|^{-2s}))$ (Model A) or $|p|^{-2s}(1+O(|p|^{-2}))$ (Model B) as $|p|\to\infty$.

### 1.2 Positive Källén--Lehmann representations (imported Stieltjes facts)

For $0<s<1$ both covariances are positive superpositions of local massive scalar covariances $(p^2+M^2)^{-1}$:
\[
\widehat C_A(p)=\int_0^\infty\frac{\rho_{A}(M^2)}{p^2+M^2}\,dM^2,
\qquad
\rho_{A}(M^2)=\frac{\sin(\pi s)}{\pi}\,
\frac{(M^2)^s}{m^{4s}+2m^{2s}(M^2)^s\cos(\pi s)+(M^2)^{2s}}>0,
\tag{1.1}
\]
\[
\widehat C_B(p)=\int_{m^2}^\infty\frac{\rho_{B}(M^2)}{p^2+M^2}\,dM^2,
\qquad
\rho_{B}(M^2)=\frac{\sin(\pi s)}{\pi}(M^2-m^2)^{-s}>0.
\tag{1.2}
\]
The formula (1.1) is the Stieltjes/Källén--Lehmann density of the inverse-sum covariance proved in the archived report `swarm_smy45encj_m1`; (1.2) follows from the elementary Stieltjes inversion of $(p^2+m^2)^{-s}$ (equivalently the standard identity $\int_0^\infty u^{-s}/(u+a)\,du=\pi a^{-s}/\sin\pi s$). Positivity of the denominators in (1.1) follows from
$m^{4s}+2m^{2s}(M^2)^s\cos(\pi s)+(M^2)^{2s}=|m^{2s}+(M^2)^s e^{i\pi s}|^2>0$.

**OS consequence (standard, imported).** A Gaussian measure whose covariance is a positive superposition of local massive scalar covariances on $\mathbb R^3$ is Osterwalder--Schrader reflection positive in every Euclidean direction (this is the standard free-field OS theorem; for the two kernels it is also the reflection-positivity statement of the archived reports `swarm_smy45encj_m1` and `swarm_smy45encj_m8`). Consequently both continuum free covariances (A) and (B) are reflection positive for every $0<s<1$. For Model A, the constructive fractional $\Phi^4_3$ measures of Duch--Gubinelli--Rinaldi (discrete spectral fractional Laplacian on a lattice, $3/4<s\le1$) are reflection positive and converge to non-Gaussian, translation-invariant accumulation points; this is prior art, recorded here for the OS setting. We make no new claim about reflection positivity, and in particular we do not claim rotation invariance, uniqueness of accumulation points, or the full OS axiom set for the continuum interacting limit (these remain open; see the archived `m8` report). The one-loop computations below are formal Euclidean perturbation theory for the actions (A) and (B); they do not require a particular finite-volume regulator.

### 1.3 Dimensions

From the quadratic action, assign the engineering dimension $\Delta_\varphi$ by requiring $\int d^3x\,\varphi(-\Delta)^s\varphi$ dimensionless:
\[
2\Delta_\varphi+2s=3\quad\Longrightarrow\quad \Delta_\varphi=\frac{3-2s}{2}.
\]
The quartic coupling then has dimension
\[
[g]=3-4\Delta_\varphi=3-2(3-2s)=4s-3.
\]
Thus $[g]>0$ for $s>3/4$, $[g]=0$ at $s=3/4$, and $[g]<0$ for $s<3/4$. The mass parameter $m$ has ordinary mass dimension $1$ in both models ($m^{2s}$ has dimension $2s$ in Model A; $m^2$ has dimension $2$ inside $(p^2+m^2)^s$ in Model B).

---

## 2. Theorem 1: power counting and the sharp UV classification

**Theorem 1.** Consider a connected 1PI Feynman graph of Models A or B with $V$ quartic vertices, $E\ge2$ external legs, $I$ internal lines and $L$ loops. Its superficial UV degree is
\[
D_s(V,E)=3L-2sI=3+(3-4s)V-\frac{3-2s}{2}E .
\tag{2.1}
\]
Consequently:
1. If $3/4<s<1$, then $D_s(V,E)<0$ for every $E\ge4$ and $V\ge2$, while for $E=2$,
   $D_s(V,2)=(3-4s)V+2s$, which is positive only for $V<2s/(4s-3)$ (and vanishes at the endpoint). Hence only finitely many diagrams are superficially divergent; the theory is power-counting superrenormalizable.
2. If $s=3/4$, then $D_s(V,E)=3-\frac34 E$, independent of $V$. Only $E=2$ (degree $3/2$) and $E=4$ (degree $0$, logarithmic) are superficially divergent; all $E\ge6$ graphs are UV finite. The theory is power-counting renormalizable (mass, kinetic/wave-function and $\varphi^4$ counterterms are allowed by power counting; at one loop only the mass and $\varphi^4$ counterterms are actually needed).
3. If $0<s<3/4$, then $D_s(V,4)=(3-4s)(V-1)$ is strictly positive for every $V\ge2$ and grows linearly in $V$. Hence there are infinitely many superficially divergent four-point graphs whose superficial degree of overall divergence grows linearly in $V$; for $V\ge2$ it is positive, so a momentum-independent local four-scalar counterterm cannot absorb the generic overall divergence and standard power counting classifies the theory as nonrenormalizable.

**Proof.** A $\varphi^4$ graph satisfies $4V=2I+E$, hence $I=2V-E/2$. The loop number is $L=I-V+1=V+1-E/2$. Each loop contributes $d^3k$ (degree $3$), each propagator contributes $|k|^{-2s}$ (degree $-2s$). Therefore
\[
D_s(V,E)=3L-2sI
=3\Big(V+1-\frac E2\Big)-2s\Big(2V-\frac E2\Big)
=(3-4s)V+3-\frac{3-2s}{2}E .
\]
The three cases follow by inspection:
* If $3-4s<0$, then for fixed $E\ge4$ the right side is maximal at the smallest allowed $V$, namely $V=1$ for $E=4$ (where $D_s(1,4)=0$, the tree vertex) and $V=2$ for $E=6$ (where $D_s(2,6)=2(3-4s)+3-3(3-2s)=-2s<0$); increasing $V$ strictly decreases $D_s$. For $E=2$, $D_s(V,2)=(3-4s)V+2s>0$ only for $V<2s/(4s-3)$, a finite set of integers. This proves (1).
* At $s=3/4$, $3-4s=0$ and $(3-2s)/2=3/4$, giving $D_{3/4}(V,E)=3-\frac34E$, which proves (2).
* If $3-4s>0$, $D_s(V,4)=(3-4s)V-(3-2s)\cdot2+3=(3-4s)(V-1)$. For $V=1$ this is the tree vertex; for $V\ge2$ it is strictly positive and grows linearly in $V$, which is the standard power-counting nonrenormalizability criterion. $\square$

**Remark (relation to archived statements).** The threshold $s>3/4$ is the $d=3$ specialization $s>d/4$ of the subcriticality condition already stated in the constructive fractional $\Phi^4_3$ literature and in the archived report `swarm_smy45encj_m8`. The content added here is the exact degree formula, the explicit classification of all channels, and the exact one-loop computations of Theorems 2--3.

---

## 3. Theorem 2: exact one-loop fish integrals

Let $G_A(k)=(|k|^{2s}+m^{2s})^{-1}$, $G_B(k)=(|k|^2+m^2)^{-s}$, and define the one-loop fish integral at external momentum $P$:
\[
F_{A}(P;m,s)=\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\,G_A(k)G_A(k+P),
\qquad
F_{B}(P;m,s)=\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\,G_B(k)G_B(k+P).
\tag{3.1}
\]

**Theorem 2.**
1. For each fixed $P\in\mathbb R^3$ and $m>0$, both integrals converge absolutely if and only if $s>3/4$.
2. For $3/4<s<1$,
   \[
   F_A(0;m,s)=\frac{m^{3-4s}}{4\pi^2 s}\,
   B\!\left(\frac{3}{2s},2-\frac{3}{2s}\right),
   \tag{3.2}
   \]
   \[
   F_B(0;m,s)=\frac{\Gamma(2s-\frac32)}{(4\pi)^{3/2}\Gamma(2s)}\,m^{3-4s},
   \tag{3.3}
   \]
   where $B(x,y)=\Gamma(x)\Gamma(y)/\Gamma(x+y)$. For Model B, for every $P$ with $P^2>-4m^2$ (and in particular for all real $P$) and $3/4<s<1$,
   \[
   F_B(P;m,s)=\frac{\Gamma(2s-\frac32)}{(4\pi)^{3/2}\Gamma(s)^2}
   \int_0^1du\,u^{s-1}(1-u)^{s-1}
   \big[m^2+u(1-u)P^2\big]^{\frac32-2s}.
   \tag{3.4}
   \]
3. As $s\downarrow3/4$ with $m>0$ fixed,
   \[
   F_A(0;m,s)=\frac{1}{8\pi^2\varepsilon}
   +\frac{-\log m-\frac23}{2\pi^2}+O(\varepsilon),
   \qquad
   F_B(0;m,s)=\frac{1}{8\pi^2\varepsilon}
   +\frac{\log(2/m)-1}{2\pi^2}+O(\varepsilon),
   \tag{3.5}
   \]
   with $\varepsilon=s-\frac34$.
4. At $s=3/4$, with the sharp radial cutoff $|k|\le\Lambda$,
   \[
   F_A^{(\Lambda)}(0;m,\tfrac34)
   :=\int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}G_A(k)^2
   =\frac{1}{2\pi^2}\log\Lambda+\frac{-\log m-\frac23}{2\pi^2}+o(1),
   \tag{3.6}
   \]
   \[
   F_B^{(\Lambda)}(0;m,\tfrac34)
   :=\int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}G_B(k)^2
   =\frac{1}{2\pi^2}\log\Lambda+\frac{\log(2/m)-1}{2\pi^2}+o(1).
   \tag{3.7}
   \]

**Proof.**

**Convergence.** As $|k|\to\infty$, $G_{A,B}(k)=\Theta(|k|^{-2s})$, hence the integrand of (3.1) is $\Theta(|k|^{-4s})$ and
\[
\int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}k^{-4s}
=\frac{1}{2\pi^2}\int_0^\Lambda k^{2-4s}\,dk
=\frac{1}{2\pi^2}\frac{\Lambda^{3-4s}}{3-4s}.
\]
This converges as $\Lambda\to\infty$ iff $3-4s<0$, i.e. $s>3/4$. The $P$-dependence only modifies the large-$k$ expansion by lower powers, so the threshold is uniform on compact $P$-sets. This proves (1).

**Model A at $P=0$.** In spherical coordinates,
\[
F_A(0;m,s)=\frac{1}{2\pi^2}\int_0^\infty
\frac{k^2\,dk}{(k^{2s}+m^{2s})^2}.
\]
Set $k=mq$ and then $t=q^{2s}$; $q^2dq=\frac{1}{2s}t^{\frac{3}{2s}-1}dt$. Thus
\[
F_A(0;m,s)=\frac{m^{3-4s}}{4\pi^2 s}
\int_0^\infty\frac{t^{\frac{3}{2s}-1}}{(1+t)^2}\,dt .
\]
The integral is the beta integral $\int_0^\infty t^{a-1}(1+t)^{-2}dt=\Gamma(a)\Gamma(2-a)=B(a,2-a)$ with $a=3/(2s)$. It converges precisely for $0<a<2$, i.e. $s>3/4$. This proves (3.2).

**Model B at $P=0$ and at general $P$.** Start from the standard Feynman-parameter identity for $0<s<1$:
\[
\frac{1}{A^sB^s}
=\frac{\Gamma(2s)}{\Gamma(s)^2}\int_0^1 du\,
u^{s-1}(1-u)^{s-1}\frac{1}{\big[uA+(1-u)B\big]^{2s}}.
\]
Take $A=k^2+m^2$, $B=(k+P)^2+m^2$. Completing the square,
$uA+(1-u)B=(k+(1-u)P)^2+m^2+u(1-u)P^2$, and shifting $k$ gives
\[
F_B(P)=\frac{\Gamma(2s)}{\Gamma(s)^2}\int_0^1du\,u^{s-1}(1-u)^{s-1}
\int_{\mathbb R^3}\frac{d^3\ell}{(2\pi)^3}
\frac{1}{(\ell^2+M_u^2)^{2s}},
\]
with $M_u^2=m^2+u(1-u)P^2$. The momentum integral is absolutely convergent iff $2s>3/2$ and equals
\[
\int_{\mathbb R^3}\frac{d^3\ell}{(2\pi)^3}\frac{1}{(\ell^2+M^2)^{2s}}
=\frac{\Gamma(2s-\frac32)}{(4\pi)^{3/2}\Gamma(2s)}\,(M^2)^{\frac32-2s};
\]
this is the standard Schwinger-parameter computation:
\[
\int\frac{d^3\ell}{(2\pi)^3}(\ell^2+M^2)^{-a}
=\frac{1}{\Gamma(a)}\int_0^\infty dt\,t^{a-1}e^{-tM^2}
\int\frac{d^3\ell}{(2\pi)^3}e^{-t\ell^2}
=\frac{1}{(4\pi)^{3/2}\Gamma(a)}\int_0^\infty t^{a-5/2}e^{-tM^2}dt
=\frac{\Gamma(a-\frac32)}{(4\pi)^{3/2}\Gamma(a)}M^{3-2a}.
\]
Putting $a=2s$ and cancelling $\Gamma(2s)$ gives (3.4); setting $P=0$ gives the beta integral
$\int_0^1 u^{s-1}(1-u)^{s-1}du=\Gamma(s)^2/\Gamma(2s)$ and hence (3.3). $\square$

**Proof of (3.5).** Put $\varepsilon=s-\frac34$. In Model A, $a=\frac{3}{2s}=\frac{3}{3/2+2\varepsilon}
=2-\delta$ with $\delta=\frac{8}{3}\varepsilon+O(\varepsilon^2)$. Use
$\Gamma(\delta)=1/\delta-\gamma+O(\delta)$ and
$\Gamma(2-\delta)=(1-\delta)\Gamma(1-\delta)=1+(\gamma-1)\delta+O(\delta^2)$; then
\[
B(2-\delta,\delta)=\Gamma(2-\delta)\Gamma(\delta)
=\frac{1}{\delta}-1+O(\delta)
=\frac{3}{8\varepsilon}-\frac12+O(\varepsilon).
\]
Also $m^{3-4s}=m^{-4\varepsilon}=1-4\varepsilon\log m+O(\varepsilon^2)$ and
$\frac{1}{4\pi^2s}=\frac{1}{3\pi^2}(1-\frac43\varepsilon+O(\varepsilon^2))$. Multiplying gives
\[
F_A(0;m,s)=\frac{1}{3\pi^2}\Big(\frac{3}{8\varepsilon}-\frac12\Big)
\Big(1-\frac43\varepsilon\Big)\big(1-4\varepsilon\log m\big)+O(\varepsilon)
=\frac{1}{8\pi^2\varepsilon}+\frac{-\log m-\frac23}{2\pi^2}+O(\varepsilon).
\]
Indeed the constant is $\frac{1}{3\pi^2}(-\frac12-\frac12)=\frac{-1}{3\pi^2}
=\frac{-2/3}{2\pi^2}$ from the first two terms and
$\frac{1}{3\pi^2}\frac{3}{8\varepsilon}(-4\varepsilon\log m)
=-\frac{1}{2\pi^2}\log m$.

For Model B, write $\Gamma(2s-\frac32)=\Gamma(2\varepsilon)=\frac{1}{2\varepsilon}-\gamma+O(\varepsilon)$ and
$\Gamma(\frac32+2\varepsilon)=\Gamma(\frac32)\big(1+2\varepsilon\psi(\frac32)+O(\varepsilon^2)\big)$ with
$\psi(\frac32)=-\gamma-2\log2+2$. Since $(4\pi)^{3/2}\Gamma(\frac32)=4\pi^2$,
\[
F_B(0;m,s)
=\frac{m^{-4\varepsilon}}{4\pi^2}
\Big(\frac{1}{2\varepsilon}-\gamma+O(\varepsilon)\Big)
\big(1-2\varepsilon\psi(\tfrac32)+O(\varepsilon^2)\big)
=\frac{1}{8\pi^2\varepsilon}+\frac{\log(2/m)-1}{2\pi^2}+O(\varepsilon),
\]
where the Euler constant cancels: $-\gamma-\psi(\frac32)=\log2-2$ times $1/(4\pi^2)$ together with the $-\frac{\log m}{2\pi^2}$ from $m^{-4\varepsilon}$ gives $\frac{\log2-2-2\log m}{4\pi^2}=\frac{\log(2/m)-1}{2\pi^2}$. This proves (3.5).

**Proof of (3.6)--(3.7).** At $s=3/4$, $G_A(k)^2=(k^{3/2}+m^{3/2})^{-2}$ and $G_B(k)^2=(k^2+m^2)^{-3/2}$. For Model B an elementary antiderivative gives
\[
\int_0^\Lambda\frac{k^2\,dk}{(k^2+m^2)^{3/2}}
=\operatorname{arsinh}\frac{\Lambda}{m}-\frac{\Lambda}{\sqrt{\Lambda^2+m^2}}
=\log\frac{2\Lambda}{m}-1+O\Big(\frac{m^2}{\Lambda^2}\Big).
\]
Dividing by $2\pi^2$ gives (3.7). For Model A, set $k=mq$; then
\[
F_A^{(\Lambda)}(0;m,\tfrac34)
=\frac{1}{2\pi^2}\int_0^{\Lambda/m}\frac{q^2\,dq}{(q^{3/2}+1)^2}.
\]
We claim that the integral from $0$ to $L$ equals $\log L-\frac23+o(1)$ as $L\to\infty$. To see this, subtract the asymptotic $1/q$: for large $q$,
\[
\frac{q^2}{(q^{3/2}+1)^2}=\frac{1}{q}\frac{1}{(1+q^{-3/2})^2}
=\frac1q+O(q^{-5/2}),
\]
so
\[
\int_0^L\frac{q^2\,dq}{(q^{3/2}+1)^2}
=\log L+C_0+O(L^{-3/2}),\qquad
C_0=\int_0^1\frac{q^2\,dq}{(q^{3/2}+1)^2}
+\int_1^\infty\Big[\frac{q^2}{(q^{3/2}+1)^2}-\frac1q\Big]dq .
\]
The constant is readily evaluated by the beta-function limit already proved: from the expansion of (3.2) at $m=1$, $F_A(0;1,3/4+\varepsilon)
\sim \frac{1}{8\pi^2\varepsilon}-\frac{1}{3\pi^2}$ while the cutoff integral at $s=3/4+\varepsilon$ is
$\frac{1}{2\pi^2}(\Lambda^{3-4s}/(3-4s))+\dots$; matching the $\varepsilon$ poles gives
$C_0/ (2\pi^2)=-1/(3\pi^2)$, i.e. $C_0=-\frac23$. Reinstating $m$ by $\Lambda\to\Lambda/m$ gives (3.6). This proves the theorem. $\square$

**Remark.** The finite constants in (3.5)--(3.7) agree exactly; this is a nontrivial check of the cutoff/analytic-continuation matching at the marginal point.

---

## 4. Theorem 3: one-loop renormalization, tadpole, and beta function

### 4.1 Tadpole and absence of one-loop wave-function renormalization

At order $g$, the one-loop two-point 1PI function is the tadpole
\[
\Gamma^{(2)}_{1\text{-loop}}(p)
=(p^{2s}+m^{2s})+\frac{g}{2}\,T_{A,B}^{(\Lambda)}+O(g^2)
\quad(\text{Model A}),
\]
and similarly for Model B with $(p^2+m^2)^s$. Here
\[
T_{A,B}^{(\Lambda)}=\int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}G_{A,B}(k).
\]
Since $G_{A,B}(k)\sim |k|^{-2s}$,
\[
T_{A,B}^{(\Lambda)}
=\frac{1}{2\pi^2}\int_0^\Lambda k^{2-2s}(1+o(1))\,dk
=\frac{\Lambda^{3-2s}}{2\pi^2(3-2s)}+o(\Lambda^{3-2s}),
\tag{4.1}
\]
which is positive and more singular than $\log\Lambda$ for every $0<s<1$ ($3-2s\in(1,3)$). The tadpole is independent of $p$, so it is absorbed by a mass counterterm; there is no $p^2$ (or $p^{2s}$) divergence at order $g$. Thus
\[
Z_\varphi=1+O(g^2),\qquad \gamma_\varphi=O(g^2),
\tag{4.2}
\]
and at one loop $\gamma_\varphi=0$. Equivalently, the leading mass divergence is
\[
\delta m_{\text{quad}}^{2s}\sim \frac{g}{2}\frac{\Lambda^{3-2s}}{2\pi^2(3-2s)}+o(\Lambda^{3-2s}).
\tag{4.3}
\]
This explains the mass counterterm $r_{\varepsilon,M}$ used in the constructive fractional $\Phi^4_3$ measure; the exact leading power is (4.1).

### 4.2 The one-loop four-point function and the beta function at $s=3/4$

In Euclidean normalization $S_{\rm int}=\int(g/4!)\varphi^4$, the tree-level 1PI four-point function is $g$ and the one-loop 1PI four-point function is
\[
\Gamma^{(4)}_{1\text{-loop}}(P_1,\dots,P_4)
=g-\frac{g^2}{2}\Big[
F(P_1+P_2)+F(P_1+P_3)+F(P_1+P_4)\Big]+O(g^3),
\tag{4.4}
\]
where $F$ is the fish integral (3.1) (the sign is the standard one-loop sign; it is also checked by the zero-dimensional expansion of $\frac12\log(m^2+g\varphi^2/2)$ in `verify.py`).

At $s=3/4$, Theorem 2 gives, for each channel and for fixed $P$,
\[
F^{(\Lambda)}(P)=\frac{1}{2\pi^2}\log\frac{\Lambda}{\mu}+
\text{finite}_{\mu}(P,m)+o(1),
\tag{4.5}
\]
where the coefficient of $\log\Lambda$ is independent of $P$, $m$, and of the arbitrary subtraction scale $\mu$. Inserting (4.5) into (4.4),
\[
\Gamma^{(4)}_{1\text{-loop}}(P_i)
=g-\frac{g^2}{2}\cdot3\cdot\frac{1}{2\pi^2}\log\frac{\Lambda}{\mu}+\text{finite}_{\mu}+O(g^3)
=g-\frac{3g^2}{4\pi^2}\log\frac{\Lambda}{\mu}+\text{finite}_{\mu}+O(g^3).
\tag{4.6}
\]
Define the renormalized coupling at subtraction scale $\mu$ by minimal subtraction of this logarithm:
\[
g_R(\mu)=g-\frac{3g^2}{4\pi^2}\log\frac{\Lambda}{\mu}+O(g^3).
\tag{4.7}
\]
(Equivalently, $\Gamma^{(4)}$ expressed in terms of $g_R$ is finite at one loop up to the finite parts absorbed at scale $\mu$.) Differentiating with respect to $\log\mu$ at fixed bare coupling and cutoff,
\[
\beta(g_R):=\mu\frac{\partial g_R}{\partial\mu}\Big|_{g,\Lambda}
=\frac{3g^2}{4\pi^2}+O(g^3)
=\frac{3g_R^2}{4\pi^2}+O(g_R^3).
\tag{4.8}
\]
This proves the beta function formula.

**Comparison with $\varphi^4_4$.** In four dimensions the same computation has
\[
\int_{|k|\le\Lambda}\frac{d^4k}{(2\pi)^4}\frac1{k^4}
=\frac{1}{8\pi^2}\log\Lambda+O(1),
\]
so the standard one-loop coefficient is $\frac32\cdot\frac{1}{8\pi^2}=\frac{3}{16\pi^2}$.
At $s=3/4$ in three dimensions,
\[
\int_{|k|\le\Lambda}\frac{d^3k}{(2\pi)^3}\frac1{k^3}
=\frac{1}{2\pi^2}\log\Lambda+O(1),
\qquad
\frac{1/(2\pi^2)}{1/(8\pi^2)}=4.
\]
Thus the ratio of the two beta functions is exactly $4$:
\[
\beta_{s=3/4}(g)=4\,\beta_{\varphi^4_4}(g)\Big|_{\text{one loop}}
=\frac{3g^2}{4\pi^2}+O(g^3).
\tag{4.9}
\]
This factor comes only from the measure of loop momenta; the combinatorics (three channels, symmetry factor $1/2$) is identical. $\square$

**Remark (scheme independence).** The one-loop coefficient of a beta function in a renormalizable theory is scheme independent. Here at $s=3/4$ the coupling is dimensionless and the four-point divergence is logarithmic, so the coefficient $3/(4\pi^2)$ is the physical one-loop coefficient in any mass-independent scheme. For $3/4<s<1$ the tree coupling has positive dimension $[g]=4s-3$; the natural dimensionless coupling is $\tilde g=g\,m^{3-4s}$ (or $g\mu^{3-4s}$ in a subtraction scheme), and the four-point amplitude is UV finite, so there is no perturbative coupling renormalization at all at one loop.

---

## 5. Sharp statements and scope

1. **Superrenormalizable window $3/4<s<1$.** From (2.1), all $E\ge4$ graphs with $V\ge2$ have $D_s<0$ (the tree vertex $V=1,E=4$ has $D_s=0$); only the tadpole and finitely many higher 2-point graphs need counterterms. For each fixed $s$, the number of divergent 2-point graphs is finite, since $D_s(V,2)=(3-4s)V+2s$ is negative for $V>2s/(4s-3)$. The four-point function is UV finite at one loop with exact values (3.2)--(3.4).
2. **Marginal point $s=3/4$.** The quartic coupling is dimensionless, the one-loop divergence is logarithmic with coefficient $3/(4\pi^2)$, and $\beta(g)=3g^2/(4\pi^2)+O(g^3)>0$. Thus at weak coupling the running coupling increases towards the UV; the one-loop beta function is not asymptotically free. We make no nonperturbative triviality claim; the statement is the exact one-loop renormalization result (4.6)--(4.8).
3. **Nonrenormalizable range $0<s<3/4$.** $D_s(V,4)=(3-4s)(V-1)$ grows linearly with $V$, so infinitely many superficially divergent four-point graphs occur. At power-counting level no finite set of local counterterms can remove all momentum-dependent overall divergences. This is a power-counting obstruction, not a proof against all nonperturbative constructions.
4. **OS status.** Reflection positivity of the free covariances (1.1)--(1.2) and of finite-volume lattice $\varphi^4$ perturbations is standard and imported (Section 1.2). The full OS reconstruction (in particular rotation invariance of subsequential limits, uniqueness, and the continuum interacting measure) is not proved here and remains open, consistent with the archived `m8` report. The present theorem concerns the exact one-loop UV structure of these fractional $\Phi^4_3$ regularizations.
5. **Model dependence.** The UV classification, divergence coefficients at $s=3/4$, beta function, and leading tadpole power are identical for Models A and B. The exact finite parts of the fish integrals at $P=0$ differ and are given separately in (3.2), (3.3), (3.5). At $s>3/4$ Model B has the closed form (3.4) for all external momenta; Model A is given exactly at $P=0$ and converges uniformly on compact $P$-sets.

---

## 6. Numerical verification

`verify.py` is deterministic (fixed `mpmath` precision and fixed finite loops) and checks:

* Stieltjes/Källén--Lehmann identities for (1.1), (1.2) at several $s,p,m$, and positivity of the densities on a grid;
* reflection positivity (Hankel positivity) of the kernel $C(t_i+t_j)$ on four distinct positive Euclidean times for both covariances (using the exact 3D Bessel formula for Model B and the positive Källén--Lehmann integral for Model A);
* the exact fish formulas (3.2), (3.3) against direct radial quadrature for several $s\in(3/4,1)$ and $m$ values;
* the nonzero-momentum formula (3.4) for Model B against a direct 2D momentum integral;
* the asymptotic expansions (3.5) as $s\downarrow3/4$ and the exact cutoff asymptotics (3.6)--(3.7) at $s=3/4$;
* the tadpole leading power (4.1);
* the power-counting table (2.1) and the beta-function coefficient identity (4.9), including the zero-dimensional sign check of the one-loop vertex.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Files

* `report.md` -- this report (complete statements and proofs).
* `verify.py` -- deterministic numerical/symbolic verification.
* `verify_output.txt` -- saved output ending in `ALL CHECKS PASSED`.
* `sources.md` -- imported facts, archived references, and prior-art positioning.
