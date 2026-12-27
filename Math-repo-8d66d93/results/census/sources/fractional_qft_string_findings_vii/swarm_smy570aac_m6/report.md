# Second shape variation of the Steklov determinant on rotationally symmetric Riemannian annuli: a nondegenerate hyperbolic-collar minimum and a flat-cone obstruction

**Swarm `smy570aac`, member `m6` (direction `d3`, target: QFT3 extension beyond planar annuli).**

**Status.** Complete proofs of Theorems A, B and Propositions C, D below. The deterministic script `verify.py` uses exact SymPy algebra, 60-digit mpmath arithmetic, and an independent spectral collocation solve of the nonlinear Dirichlet problem; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED` (52 checks). All classical and archived inputs are isolated in §1 and separated in `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

Let \(a<b\), and let \(F\in C^\infty([a,b])\) be strictly positive. Consider the compact oriented Riemannian annulus
\[
  M_{a,b,F}:=\bigl([a,b]\times\mathbb S^1,\; g_F=dr^2+F(r)^2d\theta^2\bigr),
  \qquad \theta\sim\theta+2\pi .
\tag{0.1}
\]
Put
\[
  F_a:=F(a),\quad F_b:=F(b),\quad
  F'_a:=F'(a),\quad F'_b:=F'(b),\quad
  F''_a:=F''(a),\quad F''_b:=F''(b),
\tag{0.2}
\]
and define its conformal modulus
\[
  H:=\int_a^b\frac{dr}{F(r)}>0.
\tag{0.3}
\]
Thus \(u(r):=\int_a^r ds/F(s)\) sends \(g_F\) to \(F(r(u))^2(du^2+d\theta^2)\); \(M_{a,b,F}\) is conformally equivalent to the round annulus of modulus \(H\).

For \(g,f\in C^\infty(\mathbb S^1;\mathbb R)\) with Fourier expansions
\[
  g(\theta)=\sum_{n\in\mathbb Z}g_n e^{in\theta},\qquad
  f(\theta)=\sum_{n\in\mathbb Z}f_n e^{in\theta},
  \qquad g_{-n}=\overline{g_n},\quad f_{-n}=\overline{f_n},
\tag{0.4}
\]
and sufficiently small \(|\varepsilon|\), let
\[
  \Omega_\varepsilon:=\{(r,\theta):\ a+\varepsilon g(\theta)<r<b+\varepsilon f(\theta)\}\subset M_{a,b,F}
\tag{0.5}
\]
with the restricted metric \(g_F\). Let \(L(\varepsilon):=L_{g_F}(\partial\Omega_\varepsilon)\) be the total boundary length and \(h(\varepsilon):=h_{g_F}(\Omega_\varepsilon)\) its conformal modulus. For \(n\in\mathbb Z\) set
\[
  c_0:=d_0:=\frac1H,\qquad
  c_n:=|n|\coth(|n|H),\qquad
  d_n:=|n|\operatorname{csch}(|n|H)\quad(n\ne0),
\tag{0.6}
\]
and put \(S:=F_a+F_b\).

### Theorem A (exact determinant and second shape variation on rotational annuli)

1. **(Exact determinant.)** For every compact smooth oriented annulus \((M,g)\) (in particular every smooth annulus \(\Omega\subset M_{a,b,F}\) and every bounded doubly connected planar domain),
   \[
     \det{}'_\zeta\Lambda_{g}
       =\frac{2\pi\,L_{g}(\partial M)}{h_{g}(M)},
     \qquad
     \det{}'_\zeta\!\left(\Lambda_{g}^{\gamma}\right)
       =\left(\frac{2\pi\,L_{g}(\partial M)}{h_{g}(M)}\right)^{\gamma}
     \quad(\gamma>0).
   \tag{0.7}
   \]
   In particular, for the undeformed annulus \(M_{a,b,F}\),
   \[
     \det{}'_\zeta\Lambda_{g_F,M_{a,b,F}}
       =\frac{4\pi^2\,(F_a+F_b)}{H}.
   \tag{0.8}
   \]
2. **(Perimeter and modulus expansions.)** As \(|\varepsilon|\to0\),
   \[
     L(\varepsilon)=L_0+\varepsilon L_1+\varepsilon^2L_2+O(\varepsilon^3),
   \tag{0.9}
   \]
   with
   \[
     \begin{aligned}
       L_0&=2\pi S,\\
       L_1&=2\pi\bigl(F'_a g_0+F'_b f_0\bigr),\\
       L_2&=\pi\sum_{n\in\mathbb Z}
        \left[\left(F''_a+\frac{n^2}{F_a}\right)|g_n|^2
             +\left(F''_b+\frac{n^2}{F_b}\right)|f_n|^2\right],
     \end{aligned}
   \tag{0.10}
   \]
   and \(h(\varepsilon)=H+\varepsilon h_1+\varepsilon^2h_2+O(\varepsilon^3)\) with
   \[
     \begin{aligned}
       h_1&=\frac{f_0}{F_b}-\frac{g_0}{F_a},\\[1mm]
       h_2&=\frac{F'_a}{2F_a^2}\sum_{n\in\mathbb Z}|g_n|^2
            -\frac{F'_b}{2F_b^2}\sum_{n\in\mathbb Z}|f_n|^2\\
          &\quad-\sum_{n\in\mathbb Z\setminus\{0\}}
            \left[
              c_n\left(\frac{|g_n|^2}{F_a^2}+\frac{|f_n|^2}{F_b^2}\right)
              -\frac{d_n}{F_aF_b}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr)
            \right].
     \end{aligned}
   \tag{0.11}
   \]
3. **(Second variation of the determinant.)** For every \(\gamma>0\),
   \[
     \log\det{}'_\zeta\!\left(\Lambda_{g_F,\Omega_\varepsilon}^{\gamma}\right)
     -\log\det{}'_\zeta\!\left(\Lambda_{g_F,M_{a,b,F}}^{\gamma}\right)
     =\gamma\bigl[\varepsilon\Phi_1+\varepsilon^2\Phi_2+O(\varepsilon^3)\bigr],
   \tag{0.12}
   \]
   where
   \[
     \Phi_1
       =g_0\left(\frac{F'_a}{S}+\frac1{HF_a}\right)
        +f_0\left(\frac{F'_b}{S}-\frac1{HF_b}\right),
   \tag{0.13}
   \]
   and
   \[
     \Phi_2=Q_0(x,y)+\sum_{n\in\mathbb Z\setminus\{0\}}Q_n,
     \qquad x:=\frac{g_0}{F_a},\quad y:=\frac{f_0}{F_b},
   \tag{0.14}
   \]
   with
   \[
     \begin{aligned}
       Q_0(x,y)
        &=\frac{F''_aF_a^2x^2+F''_bF_b^2y^2}{2S}
          -\frac12\left(\frac{F'_aF_a}{S}x+\frac{F'_bF_b}{S}y\right)^2\\
        &\quad-\frac{F'_a x^2-F'_b y^2}{2H}
          +\frac{(x-y)^2}{2H^2},
     \end{aligned}
   \tag{0.15}
   \]
   and, for \(n\ne0\),
   \[
     Q_n:=\alpha_n|g_n|^2+\beta_n|f_n|^2
          -\frac{d_n}{HF_aF_b}\bigl(\overline{f_n}g_n+\overline{g_n}f_n\bigr),
   \tag{0.16}
   \]
   \[
     \alpha_n:=\frac{F''_a+n^2/F_a}{2S}
              +\frac{c_n-\frac12 F'_a}{HF_a^2},
     \qquad
     \beta_n:=\frac{F''_b+n^2/F_b}{2S}
              +\frac{c_n+\frac12 F'_b}{HF_b^2}.
   \tag{0.17}
   \]
   All series converge absolutely for \(g,f\in C^\infty(\mathbb S^1)\).

Setting \(F(r)=r\), \(a,b>0\), \(H=\log(b/a)\) reduces (0.9)–(0.17) to the archived planar-annulus formulas of `smy550znf/m6` (see §7); this reduction is a check, not new content.

### Corollary A.1 (criticality and mode positivity)

1. **Critical mean shifts.** The first variation \(\Phi_1\) vanishes identically in \((g_0,f_0)\) if and only if
   \[
     F'_aF_a=-\frac{S}{H},\qquad F'_bF_b=\frac{S}{H}.
   \tag{0.18}
   \]
   Necessarily \(F'_a<0<F'_b\). In particular no Euclidean annulus \(F(r)=r\) can satisfy (0.18).
2. **Nonconstant modes.** For \(n\ne0\), put
   \[
     A_n:=c_n-\frac{F'_a}{2}+\frac{HF_a^2F''_a}{2S}
          +\frac{HF_a}{2S}n^2,
     \qquad
     B_n:=c_n+\frac{F'_b}{2}+\frac{HF_b^2F''_b}{2S}
          +\frac{HF_b}{2S}n^2.
   \tag{0.19}
   \]
   Then \(Q_n\) is positive definite if and only if
   \[
     A_n>0,\qquad A_nB_n>\frac{d_n^2}{4}.
   \tag{0.20}
   \]
   Both \(A_n\) and \(B_n\) are strictly increasing in \(n\ge1\), while \(d_n\) is strictly decreasing; hence all nonconstant modes \(Q_n\) (\(n\ne0\)) are positive definite if and only if (0.20) holds at \(n=1\).

### Theorem B (the symmetric hyperbolic collar: a nondegenerate local minimum)

Fix \(L>0\) and let
\[
  M_L:=\bigl([-L,L]\times\mathbb S^1,\; dr^2+\cosh^2r\,d\theta^2\bigr).
\tag{0.21}
\]
This is the portion \(|r|\le L\) of the hyperbolic plane \(\mathbb H^2\) in Fermi coordinates around a closed geodesic of length \(2\pi\); its Gaussian curvature is \(K=-F''/F=-1\).

1. **Exact determinant.** With \(F=\cosh L\), \(P=\sinh L\),
   \[
     H(L)=2\arctan P,\qquad L_g(\partial M_L)=4\pi F,
   \tag{0.22}
   \]
   and
   \[
     \det{}'_\zeta\Lambda_{M_L}
       =\frac{4\pi^2\cosh L}{\arctan(\sinh L)}
       =\frac{4\pi^2F}{\arctan P}.
   \tag{0.23}
   \]
2. **Unique critical width.** The first variation \(\Phi_1\) vanishes identically if and only if
   \[
     P\arctan P=1.
   \tag{0.24}
   \]
   This equation has a unique root \(P_*>0\),
   \[
     P_*=1.162339832784878203930104444\ldots,\qquad
     L_*=\operatorname{arsinh}P_*
       =0.991638614827917266592291501\ldots .
   \tag{0.25}
   \]
   At \(L=L_*\), \(\Phi_1\equiv0\) and
   \[
     \det{}'_\zeta\Lambda_{M_{L_*}}
       =4\pi^2P_*\sqrt{1+P_*^2}
       =70.3594283499237750\ldots .
   \tag{0.26}
   \]
   Moreover \(L_*\) is the unique global minimizer of \(L\mapsto\det{}'_\zeta\Lambda_{M_L}\) on \((0,\infty)\); indeed
   \[
     \frac{d}{dL}\log\det{}'_\zeta\Lambda_{M_L}
       =\frac{P\arctan P-1}{F\arctan P}.
   \tag{0.27}
   \]
3. **Positive-definite Hessian for every \(L>0\).** For the symmetric collar (0.21), the constant-mode form (0.15) diagonalizes in
   \(u=(x+y)/\sqrt2\), \(v=(y-x)/\sqrt2\):
   \[
     Q_0=A_0\,u^2+A_v\,v^2,
     \qquad
     A_0=\frac{F^2}{4}+\frac{P}{2H}>0,
     \quad
     A_v=\frac14+\frac{P}{2H}+\frac1{H^2}>0.
   \tag{0.28}
   \]
   At \(L=L_*\), \(A_0=A_v=(F^2+P^2)/4=\cosh(2L_*)/4\), so \(Q_0=(F^2+P^2)(x^2+y^2)/4\).
   For every \(n\ne0\) and every \(L>0\),
   \[
     \alpha_n=\beta_n=\frac{A_n}{HF^2},
     \qquad
     A_n=B_n=\frac{H(F^2+n^2)}4+c_n+\frac{P}{2}.
   \tag{0.29}
   \]
   Since \(c_n>d_n>\frac12d_n\) and \(H(F^2+n^2)/4+P/2>0\), we have \(A_n>\frac12 d_n\), hence
   \[
     \Delta_n:=\alpha_n\beta_n-\frac{d_n^2}{4H^2F^4}
       =\frac{A_n^2-d_n^2/4}{H^2F^4}>0.
   \tag{0.30}
   \]
   Thus every nonconstant mode is strictly positive definite for every \(L>0\).
4. **Consequences.**
   - For every \(L>0\), every nonzero smooth mean-zero simultaneous deformation (\(g_0=f_0=0\)) strictly increases \(\det{}'_\zeta\Lambda^{\gamma}\) for sufficiently small \(\varepsilon\): \(M_L\) is a strict local minimum in the mean-zero two-boundary deformation space.
   - At \(L=L_*\), the first variation vanishes in all directions and the full Hessian (constant plus nonconstant modes) is positive definite. Hence \(L_*\) is a nondegenerate critical point and a strict local minimum of \(\det{}'_\zeta\Lambda_{M_L}^{\gamma}\) in the full space of simultaneous \(C^\infty\) deformations of both boundary circles.
   - For every \(L\ne L_*\), \(\partial\Phi_1/\partial g_0=(2-PH)/(2HF)\ne0\), so the collar is not a critical point and hence is not a local extremum in the full two-boundary deformation space.

For comparison, in the Euclidean planar annulus \(F(r)=r\) one has \(F'_a=F'_b=1>0\), so (0.18) is impossible and no round planar annulus is critical (this recovers the obstruction of `smy550znf/m6`).

### Proposition C (a flat-cone obstruction to nonconstant positivity)

Let
\[
  a=0,\quad b=1,\quad F(r)=1+10r .
\tag{0.31}
\]
The metric \(dr^2+(1+10r)^2d\theta^2\) is flat (\(K=-F''/F=0\)); it is the flat annulus of cone angle \(20\pi\) (a \(10\)-fold cover of a planar annulus). Then
\[
  H=\frac{\log 11}{10},\quad F_a=1,\quad F_b=11,\quad
  F'_a=F'_b=10,\quad F''_a=F''_b=0,
\tag{0.32}
\]
and
\[
  \alpha_1=\frac1{24}+\frac{\coth H-5}{H}
    =-3.0862888203368655\ldots<0.
\tag{0.33}
\]
Indeed \(4<\coth H<9/2\) (proof in §6), so \(5-\coth H>1/2\), while \(H<3/10\), giving \(\alpha_1<1/24-5/3<0\). Consequently the mean-zero deformation
\[
  g(\theta)=2\cos\theta,\qquad f(\theta)=0
\tag{0.34}
\]
has \(\Phi_1=0\) and
\[
  \Phi_2=Q_1+Q_{-1}=2\alpha_1<0;
\tag{0.35}
\]
hence \(\det{}'_\zeta\Lambda^{\gamma}\) strictly decreases for small \(\varepsilon\ne0\). Thus the strict positivity of all nonconstant modes proved for Euclidean annuli in `smy550znf/m6` is not topological or conformal: it fails already for a flat rotational annulus with cone angle \(20\pi\).

### Proposition D (non-concentric planar annuli, §6.1)

For the eccentric planar annulus \(\Omega_{R_1,R_2,d}\) bounded by \(|z|=R_2\) and \(|z-d|=R_1\),
\[
  h=\operatorname{arcosh}\frac{R_1^2+R_2^2-d^2}{2R_1R_2},\qquad
  \det{}'_\zeta\Lambda
   =\frac{4\pi^2(R_1+R_2)}{h}.
\tag{0.36}
\]
For fixed \(R_1,R_2\), the determinant is strictly increasing in the eccentricity \(d\in[0,R_2-R_1)\), so the concentric annulus is the unique global minimizer among eccentric placements. This gives an all-order non-concentric planar family complementing the local formulas of Theorem A.

The proof is given in §§1–6. Imported results are listed in §1 and separated in `sources.md`.

---

## 1. Definitions and imported inputs

### 1.1. Steklov operator and zeta determinant

For a compact oriented Riemannian surface \((M,g)\) with smooth boundary, the Dirichlet-to-Neumann operator \(\Lambda_g\) is defined by \(\Lambda_g\psi=\partial_\nu u|_{\partial M}\), where \(\Delta_g u=0\) in \(M\), \(u|_{\partial M}=\psi\), and \(\nu\) is the outward unit normal. It is self-adjoint and nonnegative on \(L^2(\partial M,ds_g)\) with kernel the constants, and it is an elliptic pseudodifferential operator of order \(1\). For \(\gamma>0\),
\[
  \det{}'_\zeta(\Lambda_g^\gamma)
   =\exp\bigl(-\gamma\zeta_{\Lambda_g}'(0)\bigr)
   =\bigl(\det{}'_\zeta\Lambda_g\bigr)^\gamma .
\tag{1.1}
\]

### 1.2. Imported results

**(I1) Guillarmou–Guillopé conformal invariance.** For every compact oriented Riemannian surface \((M,g)\) with smooth boundary, \(\det{}'_\zeta\Lambda_g/L_g(\partial M)\) depends only on the conformal class of \(g\). This is Theorem 1.1 of C. Guillarmou and L. Guillopé, *The determinant of the Dirichlet-to-Neumann map for surfaces with boundary*, Int. Math. Res. Not. IMRN 2007, no. 22, Art. ID rnm099, arXiv:math/0701727. It is quoted in the archived reports `smy53ro7n/m3` and `smy52f1ow/m5`.

**(I2) Archived round-annulus determinant.** For \(A_{a,b}=\{a<|z|<b\}\) with the Euclidean metric,
\[
  \det{}'_\zeta\Lambda_{A_{a,b}}=\frac{4\pi^2(a+b)}{\log(b/a)}.
\tag{1.2}
\]
This is Proposition 5 of the archived report `smy52f1ow/m5`; it is used here only to fix the constant in (0.7)–(0.8) and is not re-proved.

**(I3) Elementary analytic facts.** We use: uniformization of doubly connected surfaces (every smooth annulus is conformally equivalent to a round annulus, with unique modulus \(H>0\)); conformal invariance of the Dirichlet integral in two dimensions; the divergence theorem; Fourier expansion and Parseval; smooth dependence of the Dirichlet problem on smooth boundary perturbations (after pullback to a fixed annulus), justifying the Eulerian expansions of §3. These are standard.

**Reduction to the prior planar report.** Setting \(F(r)=r\) in Theorem A yields formulas (0.2)–(0.8) of `smy53ro7n/m3` and (0.3)–(0.8) of `smy550znf/m6`; we verify this symbolically in `verify.py` and do not re-prove those archived statements.

---

## 2. Exact determinant on rotational annuli

**Proof of Theorem A(1).** Let \((M,g)\) be any compact smooth oriented annulus. By uniformization of doubly connected surfaces, \((M,g)\) is conformally equivalent to a flat round annulus \(A_{1,e^h}\) with unique modulus \(h>0\). By (I1),
\[
  \frac{\det{}'_\zeta\Lambda_{g}}{L_{g}(\partial M)}
  =\frac{\det{}'_\zeta\Lambda_{A_{1,e^h}}}{L_{A_{1,e^h}}}
  =\frac{1}{L_{A_{1,e^h}}}\cdot\frac{4\pi^2(1+e^h)}h
  =\frac{2\pi}{h},
\]
because \(L_{A_{1,e^h}}=2\pi(1+e^h)\) by (I2). This proves (0.7); evaluating at \(M=M_{a,b,F}\), where \(u(r)=\int_a^r ds/F(s)\) gives the conformality to a flat cylinder of modulus \(H=\int_a^b dr/F\), so \(h=H\) and \(L_g(\partial M)=2\pi(F_a+F_b)\), gives (0.8). Notice that the metric need not be Euclidean or rotationally symmetric; only the conformal class and boundary length enter. \(\square\)

---

## 3. Capacity, modulus and determinant expansions

Throughout this section \(a+ \varepsilon g(\theta)\) and \(b+\varepsilon f(\theta)\) stay in a compact subinterval of \((0,\infty)\) (or of the domain of smoothness of \(F\)) and remain ordered, which holds for sufficiently small \(|\varepsilon|\) uniformly in \(\theta\).

### 3.1. Conformal coordinate and boundary graphs

Let \(u(r)=\int_a^r ds/F(s)\) and \(H=u(b)\). Put
\[
  \alpha(\theta):=\frac{g(\theta)}{F_a},\qquad
  \beta(\theta):=-\frac{F'_a\,g(\theta)^2}{2F_a^2},
  \qquad
  \gamma(\theta):=\frac{f(\theta)}{F_b},\qquad
  \delta(\theta):=-\frac{F'_b\,f(\theta)^2}{2F_b^2}.
\tag{3.1}
\]
Taylor expansion using \(u'(a)=1/F_a\), \(u''(a)=-F'_a/F_a^2\) (and the analogous formulas at \(b\)) gives the images of the boundary curves in the \((u,\theta)\)-cylinder:
\[
  u_{\rm in}(\theta)=\varepsilon\alpha(\theta)+\varepsilon^2\beta(\theta)+O(\varepsilon^3),
  \qquad
  u_{\rm out}(\theta)=H+\varepsilon\gamma(\theta)+\varepsilon^2\delta(\theta)+O(\varepsilon^3).
\tag{3.2}
\]

### 3.2. Cylinder Dirichlet-to-Neumann block and capacity

Let \(\widetilde\Omega_\varepsilon\) be the flat cylinder domain between the two graphs (3.2), and let \(w_\varepsilon\) be harmonic in \(\widetilde\Omega_\varepsilon\) with \(w_\varepsilon=0\) on \(u=u_{\rm in}\) and \(w_\varepsilon=1\) on \(u=u_{\rm out}\). Its Dirichlet energy is
\[
  E(\varepsilon):=\int_{\widetilde\Omega_\varepsilon}|\nabla w_\varepsilon|^2\,du\,d\theta
   =\frac{2\pi}{h(\varepsilon)}.
\tag{3.3}
\]
Indeed, in two dimensions Dirichlet energy is conformally invariant, and on a flat annulus of modulus \(h\) the function with boundary values \(0,1\) has energy \(2\pi/h\) (the same argument as in `smy53ro7n/m3`, §3.2). Equivalently, \(h(\varepsilon)=2\pi/E(\varepsilon)\).

On the flat cylinder \(0<u<H\), for \(n\in\mathbb Z\) and the constants (0.6), a harmonic function \(w\) with boundary values \(A_n\) at \(u=0\) and \(B_n\) at \(u=H\) satisfies
\[
  (w_u(0))_n=-c_nA_n+d_nB_n,\qquad
  (w_u(H))_n=c_nB_n-d_nA_n,
\tag{3.4}
\]
where for \(n=0\) this is the linear solution \(w_0'(u)=(B_0-A_0)/H\). Identity \(c_n^2-d_n^2=n^2\) holds for \(n\ne0\).

Expand \(w_\varepsilon=u/H+\varepsilon w_1+\varepsilon^2w_2+O(\varepsilon^3)\), with \(w_j\) harmonic on the cylinder. Taylor expanding the boundary conditions at (3.2) gives
\[
  w_1(0)=-\frac{\alpha}{H},\qquad
  w_1(H)=-\frac{\gamma}{H},
\tag{3.5}
\]
\[
  w_2(0)=-\frac{\beta}{H}-\alpha\,w_{1,u}(0),
  \qquad
  w_2(H)=-\frac{\delta}{H}-\gamma\,w_{1,u}(H),
\tag{3.6}
\]
because \(u/H\) is linear so its second and third derivatives vanish. Applying (3.4) to \(w_1\),
\[
  (w_{1,u}(0))_n=\frac{c_n\alpha_n-d_n\gamma_n}{H},\qquad
  (w_{1,u}(H))_n=\frac{-c_n\gamma_n+d_n\alpha_n}{H}.
\tag{3.7}
\]

On the outer curve \(u=R(\theta)=H+\varepsilon\gamma(\theta)+\varepsilon^2\delta(\theta)\), the outward normal flux in the flat metric is \((w_u-R'w_\theta)\,d\theta\) (the factors \(\sqrt{1+R'^2}\) cancel). By Green's identity, since \(w_\varepsilon=0\) on the inner boundary,
\[
  E(\varepsilon)=\int_0^{2\pi}\bigl[w_{\varepsilon,u}(R(\theta),\theta)
      -R'(\theta)w_{\varepsilon,\theta}(R(\theta),\theta)\bigr]\,d\theta.
\tag{3.8}
\]
Expanding and using \(w_0''=w_0'''=0\),
\[
  E(\varepsilon)=\frac{2\pi}{H}+\varepsilon E_1+\varepsilon^2E_2+O(\varepsilon^3),
\tag{3.9}
\]
with
\[
  E_1=\int_0^{2\pi}w_{1,u}(H,\theta)\,d\theta
     =\frac{2\pi(\alpha_0-\gamma_0)}{H^2},
\tag{3.10}
\]
and
\[
  E_2=\int_0^{2\pi}\bigl[\gamma w_{1,uu}(H)+w_{2,u}(H)-\gamma' w_{1,\theta}(H)\bigr]\,d\theta.
\]
Using harmonicity \(w_{1,uu}=-w_{1,\theta\theta}\) and integration by parts,
\[
  \int_0^{2\pi}\gamma w_{1,uu}(H)\,d\theta
   =-\int_0^{2\pi}\gamma'' w_1(H)\,d\theta,
  \qquad
  -\int_0^{2\pi}\gamma' w_{1,\theta}(H)\,d\theta
   =\int_0^{2\pi}\gamma'' w_1(H)\,d\theta,
\]
so these two terms cancel and
\[
  E_2=\int_0^{2\pi}w_{2,u}(H,\theta)\,d\theta
     =\frac{2\pi}{H}\bigl(B_0^{(2)}-A_0^{(2)}\bigr),
\tag{3.11}
\]
where \(A^{(2)}=w_2(0)\), \(B^{(2)}=w_2(H)\). By (3.6)–(3.7) and Parseval,
\[
  B_0^{(2)}-A_0^{(2)}
   =\frac{\beta_0-\delta_0}{H}
    +\langle\alpha\,w_{1,u}(0)\rangle
    -\langle\gamma\,w_{1,u}(H)\rangle,
\]
where \(\langle \cdot\rangle=(2\pi)^{-1}\int_0^{2\pi}\cdot\,d\theta\). Since \(\alpha,\gamma\) are real,
\[
  \langle\alpha\,w_{1,u}(0)\rangle-\langle\gamma\,w_{1,u}(H)\rangle
   =\frac1H\sum_{n\in\mathbb Z}\left[
       c_n|\alpha_n|^2+c_n|\gamma_n|^2
       -d_n\bigl(\overline{\alpha_n}\gamma_n+\overline{\gamma_n}\alpha_n\bigr)
     \right].
\]
Consequently
\[
  E_2=\frac{2\pi}{H^2}\left[
     \beta_0-\delta_0+
     \sum_{n\in\mathbb Z}\left(
       c_n|\alpha_n|^2+c_n|\gamma_n|^2
       -d_n(\overline{\alpha_n}\gamma_n+\overline{\gamma_n}\alpha_n)
     \right)\right].
\tag{3.12}
\]

### 3.3. Modulus expansion

From \(h(\varepsilon)=2\pi/E(\varepsilon)\), \(E_0=2\pi/H\), (3.10) and (3.12),
\[
  h_1=-\frac{H^2E_1}{2\pi}=\gamma_0-\alpha_0,
  \qquad
  h_2=\frac{H^3E_1^2}{4\pi^2}-\frac{H^2E_2}{2\pi}.
\tag{3.13}
\]
The \(n=0\) term in the sum of (3.12) is \((\alpha_0-\gamma_0)^2/H\), which cancels the first term in \(h_2\); hence
\[
  h_2=-(\beta_0-\delta_0)
      -\sum_{n\ne0}\left[
        c_n|\alpha_n|^2+c_n|\gamma_n|^2
        -d_n(\overline{\alpha_n}\gamma_n+\overline{\gamma_n}\alpha_n)
      \right].
\tag{3.14}
\]
Now
\[
  \beta_0=-\frac{F'_a}{2F_a^2}\langle g^2\rangle
        =-\frac{F'_a}{2F_a^2}\sum_{n\in\mathbb Z}|g_n|^2,\qquad
  \delta_0=-\frac{F'_b}{2F_b^2}\sum_{n\in\mathbb Z}|f_n|^2,
\]
and \(\alpha_n=g_n/F_a\), \(\gamma_n=f_n/F_b\). Substituting into (3.14) gives
\[
  h_1=\frac{f_0}{F_b}-\frac{g_0}{F_a},
\]
\[
  h_2=\frac{F'_a}{2F_a^2}\sum_{n\in\mathbb Z}|g_n|^2
      -\frac{F'_b}{2F_b^2}\sum_{n\in\mathbb Z}|f_n|^2
      -\sum_{n\ne0}\left[
        c_n\left(\frac{|g_n|^2}{F_a^2}+\frac{|f_n|^2}{F_b^2}\right)
        -\frac{d_n}{F_aF_b}(\overline{f_n}g_n+\overline{g_n}f_n)
      \right],
\]
which is (0.11). The sums converge absolutely since \(c_n\sim|n|\), \(d_n\sim2|n|e^{-|n|H}\), and \(g_n,f_n\) decay faster than any power. This proves (0.11).

### 3.4. Perimeter expansion

For a curve \(r=R(\theta)\), the \(g_F\)-length element is \(\sqrt{R'(\theta)^2+F(R(\theta))^2}\,d\theta\). For the inner boundary \(R=a+\varepsilon g\),
\[
  \sqrt{\varepsilon^2(g')^2+F(a+\varepsilon g)^2}
   =F_a+\varepsilon F'_a g
    +\varepsilon^2\left(\frac{F''_a}{2}g^2+\frac{(g')^2}{2F_a}\right)
    +O(\varepsilon^3),
\]
and analogously on the outer boundary. Integrating and using
\(\int g^2=2\pi\sum|g_n|^2\),
\(\int (g')^2=2\pi\sum n^2|g_n|^2\), we obtain (0.10). This proves (0.9)–(0.10).

### 3.5. Expansion of \(\log\det{}'_\zeta\Lambda^{\gamma}\)

By (0.7),
\[
  \log\det{}'_\zeta\!\left(\Lambda_{g_F,\Omega_\varepsilon}^{\gamma}\right)
   =\gamma\bigl[\log(2\pi)+\log L(\varepsilon)-\log h(\varepsilon)\bigr].
\]
Expanding logarithms with (0.9)–(0.11),
\[
  \Phi_1=\frac{L_1}{L_0}-\frac{h_1}{H},
  \qquad
  \Phi_2=\frac{L_2}{L_0}-\frac{L_1^2}{2L_0^2}
        -\frac{h_2}{H}+\frac{h_1^2}{2H^2}.
\tag{3.15}
\]
Substituting \(L_0=2\pi S\), \(L_1=2\pi(F'_a g_0+F'_b f_0)\), and (0.11) gives (0.13). For \(\Phi_2\), split into the \(n=0\) parts and the \(n\ne0\) parts. Put \(x=g_0/F_a\), \(y=f_0/F_b\). The constant parts of \(L_2/L_0\), \(L_1/L_0\), \(h_2/H\), \(h_1/H\) are
\[
  \frac{F''_aF_a^2x^2+F''_bF_b^2y^2}{2S},\qquad
  \frac{F'_aF_a}{S}x+\frac{F'_bF_b}{S}y,\qquad
  \frac{F'_ax^2-F'_by^2}{2H},\qquad y-x,
\]
which upon substitution in (3.15) gives (0.15). For \(n\ne0\), the contribution to \(\Phi_2\) is
\[
  \frac{F''_a+n^2/F_a}{2S}|g_n|^2
  +\frac{F''_b+n^2/F_b}{2S}|f_n|^2
  +\frac1H\left[
     \left(\frac{c_n}{F_a^2}-\frac{F'_a}{2F_a^2}\right)|g_n|^2
    +\left(\frac{c_n}{F_b^2}+\frac{F'_b}{2F_b^2}\right)|f_n|^2
    -\frac{d_n}{F_aF_b}(\overline{f_n}g_n+\overline{g_n}f_n)
  \right],
\]
which is precisely (0.16)–(0.17). Absolute convergence follows again from smoothness of \(g,f\). This proves Theorem A. \(\square\)

---

## 4. Positivity and criticality criteria

### 4.1. First variation

From (0.13),
\[
  \frac{\partial\Phi_1}{\partial g_0}=\frac{F'_a}{S}+\frac1{HF_a},
  \qquad
  \frac{\partial\Phi_1}{\partial f_0}=\frac{F'_b}{S}-\frac1{HF_b}.
\tag{4.1}
\]
Both vanish iff \(F'_aF_a=-S/H\) and \(F'_bF_b=S/H\), which is (0.18). Since \(S,H,F_a,F_b>0\), this requires \(F'_a<0<F'_b\). For \(F(r)=r\), \(F'_a=F'_b=1\), impossible. This proves Corollary A.1(1).

### 4.2. Nonconstant modes

For \(n\ne0\), \(Q_n\) is the Hermitian form
\[
  Q_n=\begin{pmatrix}\overline{g_n}&\overline{f_n}\end{pmatrix}
  \begin{pmatrix}
     \alpha_n & -\dfrac{d_n}{2HF_aF_b}\\[2mm]
     -\dfrac{d_n}{2HF_aF_b} & \beta_n
  \end{pmatrix}
  \begin{pmatrix}g_n\\ f_n\end{pmatrix}.
\tag{4.2}
\]
Using (0.17) and the definitions (0.19),
\[
  HF_a^2\alpha_n=A_n,\qquad HF_b^2\beta_n=B_n,
\]
so
\[
  \det\begin{pmatrix}\alpha_n&-\frac{d_n}{2HF_aF_b}\\[1mm]
   -\frac{d_n}{2HF_aF_b}&\beta_n\end{pmatrix}
   =\frac{A_nB_n-d_n^2/4}{H^2F_a^2F_b^2}.
\tag{4.3}
\]
Thus \(Q_n\) is positive definite iff \(A_n>0\) and \(A_nB_n>d_n^2/4\) (the condition \(B_n>0\) then follows from the product inequality). This proves (0.20).

For fixed \(H>0\), the functions \(x\mapsto x\coth x\) and \(x\mapsto x\operatorname{csch}x\) on \((0,\infty)\) satisfy
\[
  \frac{d}{dx}(x\coth x)
   =\frac{\sinh x\cosh x-x}{\sinh^2x}>0,
  \qquad
  \frac{d}{dx}(x\operatorname{csch}x)
   =\operatorname{csch}x\,(1-x\coth x)<0,
\]
because \(\sinh(2x)>2x\) and \(\sinh x<x\cosh x\) for \(x>0\). Hence \(c_n\) increases and \(d_n\) decreases for integer \(n\ge1\). The terms \(HF_a n^2/(2S)\), \(HF_b n^2/(2S)\) also increase, so \(A_n,B_n\) strictly increase and \(d_n^2\) strictly decreases in \(n\ge1\). Thus if (0.20) holds at \(n=1\), then \(A_n>0\) and \(A_nB_n\ge A_1B_1>d_1^2/4\ge d_n^2/4\) for all \(n\ge1\); the converse is immediate. This proves Corollary A.1(2). \(\square\)

---

## 5. The symmetric hyperbolic collar

### 5.1. Geometry and exact determinant

For \(F(r)=\cosh r\) on \([-L,L]\), \(F''=F\), so \(K=-F''/F=-1\). With \(u(r)=\arctan(\sinh r)\) (whose derivative is \(1/\cosh r\)),
\[
  H(L)=\int_{-L}^L\operatorname{sech}r\,dr
      =2\arctan(\sinh L)=2\arctan P,
  \qquad P:=\sinh L.
\]
The two boundary circles have total length \(2\cdot2\pi\cosh L=4\pi F\), \(F:=\cosh L\). Formula (0.8) gives (0.23). This proves Theorem B(1).

### 5.2. Critical width and global one-parameter minimum

For the symmetric collar, (4.1) becomes
\[
  \frac{\partial\Phi_1}{\partial g_0}
   =-\frac{P}{2F}+\frac1{HF}=\frac{2-PH}{2HF},
  \qquad
  \frac{\partial\Phi_1}{\partial f_0}
   =\frac{P}{2F}-\frac1{HF}=-\frac{2-PH}{2HF}.
\]
Thus \(\Phi_1\equiv0\) iff \(PH=2\). Since \(H=2\arctan P\), this is \(2P\arctan P=2\), i.e. (0.24). Let \(q(P):=P\arctan P\). For \(P>0\),
\[
  q'(P)=\arctan P+\frac{P}{1+P^2}>0,\qquad q(0)=0,\qquad \lim_{P\to\infty}q(P)=\infty,
\]
so \(q(P)=1\) has a unique positive solution \(P_*\), which we compute as in (0.25). Then \(L_*=\operatorname{arsinh}P_*\).

Differentiating (0.23) with \(F'=P\), \(P'=F\), \(d(\arctan P)/dP=1/F^2\),
\[
  \frac{d}{dL}\log\frac{4\pi^2F}{\arctan P}
   =\frac{P}{F}-\frac{1}{F\arctan P}
   =\frac{P\arctan P-1}{F\arctan P}.
\]
Since \(P\arctan P\) is strictly increasing, the derivative is negative for \(L<L_*\) and positive for \(L>L_*\). As \(L\to0^+\), \(\det{}'_\zeta\Lambda_{M_L}\sim4\pi^2/L\to\infty\); as \(L\to\infty\), \(\det{}'_\zeta\Lambda_{M_L}\sim4\pi e^L\to\infty\). Hence \(L_*\) is the unique global minimizer of \(L\mapsto\det{}'_\zeta\Lambda_{M_L}\) on \((0,\infty)\). This proves Theorem B(2).

### 5.3. Positivity of the Hessian

For the symmetric collar,
\[
  F_a=F_b=F,\quad F'_a=-P,\quad F'_b=P,\quad F''_a=F''_b=F,\quad S=2F.
\]
Substituting in (0.15) gives
\[
  Q_0=\frac{F^2}{4}(x^2+y^2)
      -\frac12\left(\frac{-P}{2}x+\frac{P}{2}y\right)^2
      +\frac{P(x^2+y^2)}{2H}
      +\frac{(x-y)^2}{2H^2}.
\]
Thus
\[
  Q_0=\left(\frac{F^2}{4}+\frac{P}{2H}\right)(x^2+y^2)
      +\left(\frac{1}{2H^2}-\frac{P^2}{8}\right)(x-y)^2.
\]
In the orthonormal coordinates \(u=(x+y)/\sqrt2\), \(v=(y-x)/\sqrt2\), this is
\[
  Q_0=\left(\frac{F^2}{4}+\frac{P}{2H}\right)u^2
      +\left(\frac14+\frac{P}{2H}+\frac1{H^2}\right)v^2,
\]
using \(F^2-P^2=1\). Both coefficients are strictly positive; at \(H=2/P\) they both equal \((F^2+P^2)/4\). This proves (0.28).

For \(n\ne0\), from (0.17),
\[
  \alpha_n=\frac{F+n^2/F}{4F}+\frac{c_n+P/2}{HF^2}
          =\frac{1}{4}+\frac{n^2}{4F^2}+\frac{c_n+P/2}{HF^2},
\]
and the same formula holds for \(\beta_n\) because \(F'_b=P\). Equivalently, with \(A_n:=HF^2\alpha_n\),
\[
  A_n=HF^2\left(\frac{F+n^2/F}{4F}\right)+c_n+\frac{P}{2}
     =\frac{H(F^2+n^2)}4+c_n+\frac{P}{2}=:A_n,
\]
and \(\beta_n\) has the same \(B_n=A_n\). Since \(c_n>d_n>\frac12d_n\), we have \(A_n>\frac12d_n\), hence
\[
  \Delta_n=\frac{A_n^2-d_n^2/4}{H^2F^4}>0,\qquad \alpha_n=\beta_n>0,
\]
so every \(Q_n\) is positive definite for every \(L>0\). This proves (0.29)–(0.30) and Theorem B(3).

### 5.4. Local-minimum statements

If \(g_0=f_0=0\), then \(\Phi_1=0\), and for every nonzero smooth \((g,f)\) with zero means, \(\Phi_2=\sum_{n\ne0}Q_n>0\) because every \(Q_n\) is positive definite. Hence (0.12) gives a strict increase for sufficiently small \(\varepsilon\ne0\), proving the mean-zero statement of Theorem B(4).

At \(L=L_*\), \(\Phi_1\equiv0\) in all directions. The full Hessian is \(Q_0+\sum_{n\ne0}Q_n\), with all terms strictly positive definite (on nonzero Fourier data), so \(\Phi_2>0\) for every nonzero \((g,f)\). Hence \(L_*\) is a nondegenerate critical point and a strict local minimum in the full space of simultaneous \(C^\infty\) two-boundary deformations (in the directional sense of the Taylor expansion (0.12)).

For \(L\ne L_*\), \(\partial\Phi_1/\partial g_0=(2-PH)/(2HF)\ne0\), so the gradient is nonzero and no local extremum is possible. This proves Theorem B(4). \(\square\)

---

## 6. The flat-cone obstruction

Take \(a=0\), \(b=1\), \(F(r)=1+10r\). Then \(F>0\) on \([0,1]\), \(F''=0\), so \(K=0\); with \(u=(1/10)\log(1+10r)\), the metric is \(F^2(du^2+d\theta^2)\), the flat annulus of cone angle \(20\pi\) (a \(10\)-fold cover of the planar annulus with radii \(1/10\) and \(11/10\)). We have
\[
  H=\int_0^1\frac{dr}{1+10r}=\frac{\log11}{10},\qquad
  F_a=1,\quad F_b=11,\quad F'_a=F'_b=10.
\]
For \(n=1\), (0.17) gives
\[
  \alpha_1=\frac{1/F_a}{2S}+\frac{c_1-5}{HF_a^2}
          =\frac{1}{24}+\frac{\coth H-5}{H}.
\]
To see that this is negative, put \(q:=11^{1/5}\), so \(e^{2H}=q\) and
\[
  \coth H=\frac{e^{2H}+1}{e^{2H}-1}
          =\frac{q+1}{q-1}.
\]
Since \((11/7)^5=161051/16807<11\) and \((5/3)^5=3125/243>11\), we have \(11/7<q<5/3\). As \(q\mapsto(q+1)/(q-1)\) is decreasing on \(q>1\),
\[
  4<\coth H<\frac{11/7+1}{11/7-1}=\frac92.
\]
Also \(H=\log(11)/10<3/10\) because \(11<e^3\). Therefore
\[
  5-\coth H>\frac12,\qquad
  \frac{5-\coth H}{H}>\frac{1/2}{3/10}=\frac53,
\]
and hence \(\alpha_1<1/24-5/3<0\). Numerically \(\alpha_1=-3.0862888203368655\ldots\), as in (0.33).

For the deformation \(g(\theta)=2\cos\theta\), \(f(\theta)=0\), we have \(g_0=f_0=0\), \(g_1=g_{-1}=1\), and all other coefficients zero. Thus \(\Phi_1=0\) and
\[
  \Phi_2=Q_1+Q_{-1}=\alpha_1+\alpha_1=2\alpha_1<0.
\]
By (0.12), \(\log\det{}'_\zeta\Lambda_{\Omega_\varepsilon}^{\gamma}-\log\det{}'_\zeta\Lambda_{\Omega_0}^{\gamma}
=2\gamma\alpha_1\varepsilon^2+O(\varepsilon^3)<0\) for small \(\varepsilon\ne0\). This proves Proposition C. \(\square\)

### 6.1. Proposition D (non-concentric planar annuli)

Let \(R_2>R_1>0\) and \(0\le d<R_2-R_1\). Let
\[
  \Omega_{R_1,R_2,d}:=\{z\in\mathbb C:\ |z|<R_2\}\setminus\overline{\{z:\ |z-d|\le R_1\}}
\tag{6.1}
\]
be the eccentric planar annulus bounded by the outer circle \(|z|=R_2\) and the inner circle \(|z-d|=R_1\). Then
\[
  L(\partial\Omega_{R_1,R_2,d})=2\pi(R_1+R_2),
\tag{6.2}
\]
\[
  h(\Omega_{R_1,R_2,d})
   =\operatorname{arcosh}\frac{R_1^2+R_2^2-d^2}{2R_1R_2},
\tag{6.3}
\]
and
\[
  \det{}'_\zeta\Lambda_{\Omega_{R_1,R_2,d}}
   =\frac{4\pi^2(R_1+R_2)}
          {\operatorname{arcosh}\!\left(\dfrac{R_1^2+R_2^2-d^2}{2R_1R_2}\right)}.
\tag{6.4}
\]
For fixed \(R_1,R_2\), the function \(d\mapsto\det{}'_\zeta\Lambda_{\Omega_{R_1,R_2,d}}\) is strictly increasing on \([0,R_2-R_1)\). Hence the concentric annulus \(d=0\) is the unique global minimizer of the determinant among all eccentric placements of the inner circle with fixed radii; as \(d\to(R_2-R_1)^-\), the modulus tends to \(0\) and the determinant tends to \(+\infty\).

**Proof.** Formula (6.2) is immediate. For two disjoint circles with centres at distance \(d\) and radii \(R_1,R_2\), their inversive distance is
\[
  I:=\frac{R_1^2+R_2^2-d^2}{2R_1R_2}>1.
\]
It is invariant under Möbius transformations. For concentric circles of radii \(\rho_1<\rho_2\),
\[
  I=\frac{\rho_1^2+\rho_2^2}{2\rho_1\rho_2}
   =\cosh\!\left(\log\frac{\rho_2}{\rho_1}\right),
\]
so \(h=\log(\rho_2/\rho_1)=\operatorname{arcosh}I\). Conversely, the maps \(T_t(w)=w/(1+tw)\) (\(t>0\)) send circles \(|w|=\rho\) to circles with centre \(-\rho^2t/(1-\rho^2t^2)\) and radius \(\rho/|1-\rho^2t^2|\), and a direct computation of \(I\) for the image pair again gives \((\rho_1^2+\rho_2^2)/(2\rho_1\rho_2)\). Since any two disjoint circles are Möbius equivalent to a concentric pair (standard coaxal-circle classification; equivalently, after mapping the outer circle to the unit circle, an automorphism of the disk moves the hyperbolic center of the inner circle to \(0\)), the modulus of any disjoint-circle annulus is \(h=\operatorname{arcosh}I\). This gives (6.3), and (6.4) follows from (0.7).

For fixed \(R_1,R_2\), \(I'(d)=-d/(R_1R_2)\le0\), with strict inequality for \(d>0\), and \(\operatorname{arcosh}\) is strictly increasing on \((1,\infty)\); hence \(h\) strictly decreases with \(d\), so (6.4) strictly increases. At \(d=0\), \(h=\log(R_2/R_1)\); as \(d\to(R_2-R_1)^-\), \(I\to1^+\), so \(h\to0^+\). This proves the remaining assertions. \(\square\)

---

## 7. Relation to prior and archived material; scope

* **Archived/prior inputs (not re-proved).**
  - Guillarmou–Guillopé conformal invariance (I1), as used in `smy53ro7n/m3` and `smy52f1ow/m5`.
  - Round-annulus determinant (I2), Proposition 5 of `smy52f1ow/m5`.
  - The planar-annulus determinant identity and the single-boundary second variation of `smy53ro7n/m3`.
  - The simultaneous two-boundary planar second variation of `smy550znf/m6`; our formulas reduce to it at \(F(r)=r\) (checked symbolically in `verify.py`).
* **New content.**
  1. The exact determinant identity (0.7)–(0.8) for arbitrary compact smooth annuli, in particular for rotational Riemannian annuli (a direct consequence of (I1)–(I2), included to fix normalization).
  2. The complete exact second simultaneous boundary variation on a general rotational annulus \(M_{a,b,F}\), formulas (0.9)–(0.17), including all \(F,F',F''\) terms.
  3. The sharp critical-mean-shift condition (0.18) and the sharp nonconstant-mode positivity criterion (0.19)–(0.20), with the monotonicity reduction to \(n=1\).
  4. The hyperbolic-collar theorem (Theorem B): exact critical width \(P_*\arctan P_*=1\), global one-parameter minimization, positive-definite full Hessian at \(L_*\), hence a nondegenerate strict local minimum in the full simultaneous two-boundary deformation space; and strict local minimality in mean-zero directions for every \(L>0\).
  5. The flat-cone example \(F(r)=1+10r\) (Proposition C) where \(\alpha_1<0\), proving that nonconstant-mode positivity is not a topological or conformal invariant and fails for a flat cone angle \(20\pi\).
  6. Proposition D: the explicit conformal modulus and determinant of every non-concentric planar annulus bounded by two circles, and the global strict monotonicity of the determinant in the eccentricity \(d\) at fixed radii (concentric placement is the unique global minimizer).
* **Not claimed.**
  - No claim of literature priority or exhaustive literature search.
  - No treatment of higher-genus surfaces as a whole; the hyperbolic collar is only the standard Fermi-coordinate piece around a closed geodesic, not a complete higher-genus surface. No gluing or determinant formula for a closed higher-genus surface is claimed.
  - No global extremality over all metrics or over all domains of fixed topology; the global statement in Theorem B(2) is only along the one-parameter family of symmetric hyperbolic collars, and the local statements are Taylor-expansion statements in the smooth deformation space.
  - No non-rotational curved metrics, no non-smooth boundaries, no boundary conditions other than Steklov, and no interacting or quantum field-theoretic claims beyond the spectral-geometric determinant identities.
  - Numerical computations in `verify.py` corroborate and do not replace the analytic proofs.

---

## 8. Deterministic verification

`verify.py` performs deterministic checks in three blocks; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.

1. **Symbolic checks (SymPy).** The script verifies the cylinder Dirichlet-to-Neumann block and \(c_n^2-d_n^2=n^2\); the perimeter second variation (0.10); the modulus formula (0.11) by checking its reduction to the archived planar formula at \(F(r)=r\) term by term (constant and nonconstant modes separately); the full \(\Phi_2=Q_0+\sum Q_n\) assembly (0.15)–(0.17); the Hermitian determinant identity (4.3); the hyperbolic-collar diagonalization (0.28) and \(A_n=B_n=H(F^2+n^2)/4+c_n+P/2\) in (0.29); the critical equation \(P\arctan P=1\) and the derivative formula (0.27); the flat-cone value (0.33); and the Möbius/inversive-distance identities behind Proposition D.
2. **High-precision checks (mpmath, 60 digits).** It computes \(P_*\) and \(L_*\) from (0.24)–(0.25), checks their printed values and bounds, evaluates \(\det{}'_\zeta\Lambda_{M_{L_*}}\) against (0.26), checks \(Q_0>0\) and (0.28) on a grid of \(L\), checks the nonconstant positivity (0.29)–(0.30) on a grid of \(L,n\), checks \(d\log\det/dL=0\) at \(L_*\), checks the numerical value and sign of \(\alpha_1\) in (0.33) together with the rational bounds used in §6, and checks the monotonicity in \(d\) of the eccentric-annulus determinant of Proposition D.
3. **Independent spectral-collocation corroboration.** A Chebyshev–Fourier collocation solver computes the nonlinear Dirichlet capacity \(E(\varepsilon)\) on the flat cylinder after the conformal change of coordinates, and integrates the boundary length directly in the metric \(dr^2+F(r)^2d\theta^2\). Finite differences at \(\varepsilon=\pm10^{-3},0\) are compared with the closed formulas for (a) a mixed two-boundary deformation on the hyperbolic collar \(L=0.7\), (b) a mixed deformation at the critical collar \(L=L_*\) (checking \(\Phi_1\approx0\), \(\Phi_2>0\)), and (c) the cone deformation (0.34) (checking \(\Phi_2<0\)). The collocation computation is corroborative only.

The saved output contains 52 checks and ends with `ALL CHECKS PASSED`.
