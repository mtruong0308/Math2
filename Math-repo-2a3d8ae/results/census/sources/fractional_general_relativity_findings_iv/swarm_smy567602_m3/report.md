# Fractional Yamabe non-uniqueness versus Lichnerowicz rigidity on the round sphere

**Member:** `m3` (swarm `smy567602`)  
**Direction:** `d10` — P2 (Part I, nonlinear fractional constraints)  
**Status:** complete, self-contained report with deterministic symbolic/numerical verification (`verify.py`, saved output in `verify_output.txt`).

---

## 1. Question and summary of results

Part I of the archived fractional-GR findings volume determined the exact spectrum, positivity range and Green kernel of the conformal fractional Laplacian \(P_\alpha\) on the round sphere \(S^n_R\), but left the nonlinear fractional Yamabe/Lichnerowicz equations on \(S^n\) open (Part I, Open point 3). This report settles a precise nonlinear piece of that question.

Let \(n\ge 2\), \(0<\alpha<n/2\), and put
\[
p_\alpha(\ell):=\frac{\Gamma\!\left(\ell+\frac n2+\alpha\right)}
{\Gamma\!\left(\ell+\frac n2-\alpha\right)},\qquad
\lambda_\alpha:=p_\alpha(0)=\frac{\Gamma\!\left(\frac n2+\alpha\right)}
{\Gamma\!\left(\frac n2-\alpha\right)}>0,
\qquad
p:=\frac{n+2\alpha}{n-2\alpha}>1 .
\tag{1.1}
\]
On \(S^n_R\) the eigenvalues of \(P_\alpha\) are \(R^{-2\alpha}p_\alpha(\ell)\); write
\[
\lambda_{\alpha,R}:=R^{-2\alpha}\lambda_\alpha>0.
\tag{1.2}
\]

We prove two complementary exact statements.

**Theorem A (explicit Möbius non-uniqueness for the fractional Yamabe exponent).**
For every \(\lambda>0\), in the stereographic chart \(x\in\mathbb R^n\) of \(S^n_R\), the positive smooth function
\[
\Omega_\lambda(x):=\lambda\,\frac{1+|x|^2}{1+\lambda^2|x|^2},
\qquad
u_\lambda(x):=\Omega_\lambda(x)^{\frac{n-2\alpha}{2}}
\tag{1.3}
\]
solves
\[
P_\alpha^{S^n_R}u_\lambda
  =\lambda_{\alpha,R}\,u_\lambda^{\,p}.
\tag{1.4}
\]
For \(\lambda=1\), \(u_1\equiv1\). For every \(\lambda\ne1\), \(u_\lambda\) is nonconstant, with
\[
u_\lambda(0)=\lambda^{\frac{n-2\alpha}{2}}
\ne \lambda^{-\frac{n-2\alpha}{2}}
=\lim_{|x|\to\infty}u_\lambda(x).
\tag{1.5}
\]
Thus at the round-sphere coefficient \(\lambda_{\alpha,R}\) the fractional Yamabe equation
\(P_\alpha u=\lambda_{\alpha,R}u^p\) has a noncompact one-parameter family of positive smooth solutions, all related to the round metric by Möbius transformations.

**Theorem B (rigidity for the fractional Lichnerowicz inverse exponent).**
Let \(\rho\in C^\infty(S^n_R)\) satisfy \(\rho\ge0\) and \(\rho\not\equiv0\). Then the fractional Lichnerowicz equation
\[
P_\alpha^{S^n_R}u=\rho\,u^{-p},\qquad u>0,
\tag{1.6}
\]
has **at most one** positive smooth solution.

More precisely:

1. If \(\rho=\rho_0>0\) is constant, the unique positive solution is the constant
   \[
   u_0=\left(\frac{\rho_0}{\lambda_{\alpha,R}}\right)^{\frac{1}{p+1}}
      =\left(\frac{\rho_0 R^{2\alpha}}{\lambda_\alpha}\right)^{\frac{n-2\alpha}{2n}}>0 .
   \tag{1.7}
   \]
2. If \(\rho=\rho_0<0\) is constant, there is no positive solution; if \(\rho\equiv0\), there is no positive solution (the only solution is \(u=0\)).
3. Nonconstant positive sources do occur, and uniqueness is sharp: for every \(\lambda>0\) the source
   \[
   \rho_\lambda(x):=\lambda_{\alpha,R}\,u_\lambda(x)^{2p}
   \tag{1.8}
   \]
   is positive and smooth, nonconstant exactly when \(\lambda\ne1\), and \(u_\lambda\) is the unique positive solution of \(P_\alpha u=\rho_\lambda u^{-p}\).
4. **Local solvability near constant sources.** Fix \(\rho_0>0\) and \(\sigma>n/2\). There is a neighborhood of \(\rho_0\) in the affine space \(\rho_0+H^\sigma(S^n_R)\) on which (1.6) has a unique positive smooth solution \(u(\rho)\), and the map \(\rho\mapsto u(\rho)\) is real-analytic into \(H^\sigma\) (and smooth into \(C^\infty\)) near \(\rho_0\). In particular every sufficiently small smooth perturbation of a positive constant source is solvable.

The contrast is sharp: for the Yamabe exponent \(+p\) the equation at \(c=\lambda_{\alpha,R}\) is non-unique because of the Möbius orbit (Theorem A), while for the Lichnerowicz inverse exponent \(-p\) any nonnegative source gives at most one positive conformal factor (Theorem B).

---

## 2. Imported operator facts

We use the following exact facts established in Part I of the archived volume (equations (1.7)–(1.10), Theorem 4.1 and Theorem 5.1 there). They are classical properties of the Branson/Graham–Jenne–Mason–Sparling conformal fractional Laplacian, recalled here with the same normalization.

1. **Conformal covariance and naturality.** For a conformal metric \(g'=\Omega^2g\),
   \[
   P_\alpha^{g'}\varphi
     =\Omega^{-(n/2+\alpha)}
       P_\alpha^{g}\!\left(\Omega^{\,n/2-\alpha}\varphi\right),
   \tag{2.1}
   \]
   and for every diffeomorphism \(F\),
   \[
   P_\alpha^{F^*g}(\varphi\circ F)=F^*\bigl(P_\alpha^g\varphi\bigr).
   \tag{2.1b}
   \]
   In particular \(P_\alpha^{S^n_1}(1)=p_\alpha(0)\).
2. **Sphere eigenvalues.** On \(S^n_1\),
   \[
   P_\alpha^{S^n_1}Y_\ell=p_\alpha(\ell)Y_\ell
   \tag{2.2}
   \]
   on spherical harmonics of degree \(\ell\), with \(p_\alpha(\ell)\) given by (1.1). On \(S^n_R\), eigenvalues are \(R^{-2\alpha}p_\alpha(\ell)\).
3. **Positivity.** For \(0<\alpha<n/2\),
   \[
   p_\alpha(\ell+1)/p_\alpha(\ell)
     =\frac{\ell+\frac n2+\alpha}{\ell+\frac n2-\alpha}>1,
   \qquad \ell\ge0,
   \tag{2.3}
   \]
   because \(\ell+n/2-\alpha\ge n/2-\alpha>0\). Hence \(P_\alpha^{S^n_R}\) is self-adjoint and strictly positive:
   \[
   \langle f,P_\alpha^{S^n_R}f\rangle_{L^2(dV_g)}
     \ge \lambda_{\alpha,R}\,\|f\|_{L^2(dV_g)}^2
   \qquad(f\in L^2(S^n_R)),
   \tag{2.4}
   \]
   with \(\lambda_{\alpha,R}>0\).
4. **Classical order \(\alpha=1\).** For \(n\ge3\),
   \[
   P_1=-\Delta_g+\frac{n-2}{4(n-1)}R_g,
   \qquad
   p_1(\ell)=\ell(\ell+n-1)+\frac{n(n-2)}4,
   \qquad
   \lambda_1=\frac{n(n-2)}4 .
   \tag{2.5}
   \]
5. **Green kernel.** For \(0<\alpha<n/2\),
   \[
   G_{\alpha,R}(x,y)
     =\frac{\Gamma\!\left(\frac n2-\alpha\right)}
       {4^\alpha\pi^{n/2}\Gamma(\alpha)}
       \left(2R\sin\frac{d(x,y)}{2R}\right)^{2\alpha-n}>0,
   \tag{2.6}
   \]
   so \(P_\alpha^{S^n_R}\) is invertible with positive inverse. (The rigidity proof below uses the spectral inequality (2.4) directly.)

---

## 3. Proof of Theorem A

Work first on the unit sphere \(S^n_1\). In stereographic coordinates \(x\in\mathbb R^n\), the round metric is
\[
g_{S^n_1}=\Omega_0^2\,dx^2,
\qquad
\Omega_0(x)=\frac{2}{1+|x|^2}.
\tag{3.1}
\]
For \(\lambda>0\) define the dilation \(F_\lambda(x):=\lambda x\). It extends to a smooth conformal diffeomorphism of \(S^n_1\) (a Möbius transformation). Its pullback metric is
\[
F_\lambda^*g_{S^n_1}
 =\Omega_0(\lambda x)^2\,\lambda^2\,dx^2
 =\Omega_\lambda^2\,g_{S^n_1},
\tag{3.2}
\]
where
\[
\Omega_\lambda(x)
 :=\lambda\,\frac{\Omega_0(\lambda x)}{\Omega_0(x)}
 =\lambda\,\frac{1+|x|^2}{1+\lambda^2|x|^2}.
\tag{3.3}
\]
This is exactly (1.3). It is positive and smooth on \(S^n_1\); at \(x=0\) it equals \(\lambda\), and as \(|x|\to\infty\) it tends to \(1/\lambda\).

Since \(P_\alpha\) is natural under diffeomorphisms, \(P_\alpha^{F_\lambda^*g}(1)=F_\lambda^*(P_\alpha^g1)=p_\alpha(0)\). Applying the conformal covariance (2.1) with \(g=g_{S^n_1}\), \(g'=F_\lambda^*g=\Omega_\lambda^2g\), and \(\varphi=1\) gives
\[
p_\alpha(0)
 =P_\alpha^{g'}(1)
 =\Omega_\lambda^{-(n/2+\alpha)}
   P_\alpha^{g}\!\left(\Omega_\lambda^{\,n/2-\alpha}\right).
\tag{3.4}
\]
Now \(n/2-\alpha=(n-2\alpha)/2\), so \(\Omega_\lambda^{n/2-\alpha}=u_\lambda\). Therefore
\[
P_\alpha^{S^n_1}u_\lambda
 =p_\alpha(0)\,\Omega_\lambda^{\,n/2+\alpha}
 =p_\alpha(0)\,u_\lambda^{\,p},
\tag{3.5}
\]
because
\[
p\cdot\frac{n-2\alpha}{2}
 =\frac{n+2\alpha}{n-2\alpha}\cdot\frac{n-2\alpha}{2}
 =\frac{n+2\alpha}{2}
 =n/2+\alpha .
\tag{3.6}
\]
This proves (1.4) for \(R=1\). For general radius \(R\), \(P_\alpha^{S^n_R}=R^{-2\alpha}P_\alpha^{S^n_1}\), so the same \(u_\lambda\) solves (1.4) with \(\lambda_{\alpha,R}=R^{-2\alpha}p_\alpha(0)\).

For \(\lambda=1\), \(\Omega_1\equiv1\) and \(u_1\equiv1\). For \(\lambda\ne1\), the endpoint values (1.5) are unequal because \(\lambda^{(n-2\alpha)/2}=\lambda^{-(n-2\alpha)/2}\) with \(n-2\alpha>0\) and \(\lambda>0\) forces \(\lambda=1\). Hence \(u_\lambda\) is nonconstant. This proves Theorem A. \(\square\)

**Remark 3.1 (why the Möbius family solves the Yamabe equation at \(c=\lambda_{\alpha,R}\)).** If \(g_u:=u^{4/(n-2\alpha)}g\), then (2.1) with \(\Omega=u^{2/(n-2\alpha)}\) gives
\[
P_\alpha^{g_u}(1)
 =u^{-p}P_\alpha^{g}(u).
\tag{3.7}
\]
Thus \(P_\alpha^g u=c\,u^p\) is equivalent to \(P_\alpha^{g_u}(1)=c\). The functions \(u_\lambda\) are precisely the conformal factors of the Möbius pullbacks of the round metric, so they all yield the same constant fractional curvature \(c=\lambda_{\alpha,R}\).

---

## 4. Proof of Theorem B

Let \(u,v\in C^\infty(S^n_R)\) be two positive solutions of (1.6) for the same nonnegative nonzero \(\rho\). (Positive solutions are understood pointwise positive; once \(u>0\) is continuous, the right side of (1.6) is smooth and elliptic regularity for \(P_\alpha\) makes \(u\) smooth.) Multiplying the difference of the two equations by \(u-v\) and integrating against \(dV_g\) gives
\[
\int_{S^n_R}(u-v)\,P_\alpha^{S^n_R}(u-v)\,dV_g
 =\int_{S^n_R}\rho\,(u-v)\bigl(u^{-p}-v^{-p}\bigr)\,dV_g .
\tag{4.1}
\]
The left side is nonnegative by the spectral bound (2.4):
\[
\int_{S^n_R}(u-v)\,P_\alpha^{S^n_R}(u-v)\,dV_g
 \ge \lambda_{\alpha,R}\|u-v\|_{L^2}^2\ge0.
\tag{4.2}
\]
For the right side, the function \(t\mapsto t^{-p}\) is strictly decreasing on \((0,\infty)\) because \(p>0\). Hence
\[
(u-v)\bigl(u^{-p}-v^{-p}\bigr)\le0
\quad\text{pointwise on }S^n_R.
\tag{4.3}
\]
Since \(\rho\ge0\), the right side of (4.1) is \(\le0\). Therefore both sides vanish, and (4.2) gives \(\lambda_{\alpha,R}\|u-v\|_{L^2}^2=0\), hence \(u=v\) almost everywhere and, by continuity, everywhere. Thus there is at most one positive smooth solution. This proves the first assertion of Theorem B.

For constant \(\rho=\rho_0>0\), set
\[
u_0:=\left(\frac{\rho_0}{\lambda_{\alpha,R}}\right)^{\frac{1}{p+1}}>0 .
\tag{4.4}
\]
Then \(u_0^{p+1}=\rho_0/\lambda_{\alpha,R}\), so \(\lambda_{\alpha,R}u_0=\rho_0u_0^{-p}\). Since \(u_0\) is constant and \(P_\alpha^{S^n_R}u_0=\lambda_{\alpha,R}u_0\), the function \(u_0\) solves (1.6). Uniqueness proves (1.7). Using \(p+1=2n/(n-2\alpha)\) gives the second expression in (1.7).

If \(\rho=\rho_0<0\) is constant and \(u>0\) solves \(P_\alpha u=\rho_0u^{-p}\), multiply by \(u\) and integrate:
\[
\int_{S^n_R}u\,P_\alpha u\,dV_g
 =\rho_0\int_{S^n_R}u^{1-p}\,dV_g .
\tag{4.5}
\]
The left side is \(\ge\lambda_{\alpha,R}\|u\|_{L^2}^2>0\) by (2.4), while \(u^{1-p}>0\) because \(p>1\), so the right side is \(<0\). Contradiction. If \(\rho\equiv0\), then \(P_\alpha u=0\), and (2.4) forces \(u=0\), so there is no positive solution. This proves Theorem B(2).

Finally, let \(\lambda>0\) and let \(u_\lambda\) be the solution from Theorem A. Define \(\rho_\lambda\) by (1.8). Since \(u_\lambda>0\) is smooth, \(\rho_\lambda>0\) is smooth. Then
\[
\rho_\lambda u_\lambda^{-p}
 =\lambda_{\alpha,R}u_\lambda^{2p}u_\lambda^{-p}
 =\lambda_{\alpha,R}u_\lambda^p
 =P_\alpha^{S^n_R}u_\lambda .
\tag{4.6}
\]
Thus \(u_\lambda\) solves the Lichnerowicz equation with source \(\rho_\lambda\), and Theorem B's uniqueness makes it the unique positive solution. If \(\lambda\ne1\), \(u_\lambda\) is nonconstant by Theorem A, hence \(\rho_\lambda\) is nonconstant as well. This proves Theorem B(3).

For Theorem B(4), take \(\sigma>n/2\) and set \(X:=H^\sigma(S^n_R)\), \(Y:=H^{\sigma-2\alpha}(S^n_R)\). Since \(\sigma>n/2\), \(X\) is a Banach algebra under pointwise multiplication. On a neighborhood of \(u_0>0\) in \(X\), the map
\[
F(u,\rho):=P_\alpha u-\rho\,u^{-p}:X\times(\rho_0+X)\longrightarrow Y
\tag{4.7}
\]
is well defined and real-analytic (the map \(u\mapsto u^{-p}\) is analytic on the open set \(\inf u>0\), and \(P_\alpha:H^\sigma\to H^{\sigma-2\alpha}\) is bounded). We have \(F(u_0,\rho_0)=0\). Moreover,
\[
\partial_uF(u_0,\rho_0)
 =P_\alpha+p\rho_0u_0^{-p-1}
 =P_\alpha+p\lambda_{\alpha,R},
\tag{4.8}
\]
because \(\rho_0u_0^{-p-1}=\lambda_{\alpha,R}\) by (1.7). The operator \(P_\alpha+p\lambda_{\alpha,R}\) is self-adjoint, positive and bounded below by \((1+p)\lambda_{\alpha,R}\), hence is an isomorphism \(X\to Y\). By the Banach-space implicit function theorem, there is a neighborhood of \(\rho_0\) in \(\rho_0+X\) and a unique analytic branch \(u(\rho)\in X\) with \(F(u(\rho),\rho)=0\) and \(u(\rho)\) close to \(u_0\). For smooth \(\rho\), elliptic regularity for \(P_\alpha\) gives \(u(\rho)\in C^\infty\). Since small perturbations of \(\rho_0\) remain nonnegative, Theorem B's global uniqueness identifies this branch with the unique positive solution. This proves Theorem B(4). \(\square\)

---

## 5. Exact special cases

All constants below are on \(S^n_1\) unless \(R\) is kept explicitly.

1. **\(n=3,\ \alpha=1\).** Here \(p_1(\ell)=\ell(\ell+2)+3/4\), \(\lambda_1=3/4\), \(p=5\), \(P_1=-\Delta_{S^3}+3/4\), and
   \[
   u_\lambda=\Omega_\lambda^{1/2},\qquad
   \left(-\Delta_{S^3}+\frac34\right)u_\lambda
     =\frac34\,u_\lambda^5 .
   \tag{5.1}
   \]
   For constant source \(\rho_0>0\) on \(S^3_R\), the unique positive solution of \(P_1u=\rho_0u^{-5}\) is the constant \(u_0=(4\rho_0R^2/3)^{1/6}\). Direct symbolic computation in stereographic coordinates verifies (5.1) (see `verify.py`).
2. **\(n=4,\ \alpha=1\).** Here \(\lambda_1=2\), \(p=3\), \(P_1=-\Delta_{S^4}+2\) on the unit sphere, and
   \[
   u_\lambda=\Omega_\lambda,\qquad
   \left(-\Delta_{S^4}+2\right)u_\lambda=2\,u_\lambda^3 .
   \tag{5.2}
   \]
   The constant solution of \(P_1u=\rho_0u^{-3}\) on \(S^4_R\) is \(u_0=(\rho_0R^2/2)^{1/4}\).
3. **\(n=2,\ \alpha=\tfrac12\).** Here \(\lambda_{1/2}=\Gamma(3/2)/\Gamma(1/2)=\tfrac12\), \(p=3\), and
   \[
   u_\lambda=\Omega_\lambda^{1/2},\qquad
   P_{1/2}^{S^2_1}u_\lambda=\frac12\,u_\lambda^3 .
   \tag{5.3}
   \]
   On \(S^2_R\), the constant solution of \(P_{1/2}u=\rho_0u^{-3}\) is \(u_0=(2\rho_0R)^{1/4}\).

---

## 6. Scope, limitations, and what is not claimed

- **Operator and range.** The results concern the conformal fractional Laplacian \(P_\alpha\) on round \(S^n_R\) in the subcritical range \(0<\alpha<n/2\). The spectral fractional Laplacian \(L_g^\alpha\), non-round or inhomogeneous slices, and the critical/supercritical ranges \(\alpha\ge n/2\) are not treated.
- **Yamabe classification.** Theorem A gives an explicit nonconstant Möbius family at the round-sphere coefficient \(\lambda_{\alpha,R}\). It does not classify all positive solutions of \(P_\alpha u=c\,u^p\) for arbitrary \(c\), nor does it assert that the Möbius orbit is the full solution set.
- **Lichnerowicz class.** Theorem B is an at-most-one theorem for nonnegative sources \(\rho\ge0\) and the pure inverse exponent \(-p\). It is not an existence theorem for arbitrary nonconstant \(\rho\); existence is proved for constant positive \(\rho\), for the explicit family \(\rho_\lambda\), and locally near constant positive sources (Theorem B(4)). Sign-changing sources are not analyzed. The mixed Yamabe–Lichnerowicz equation containing both \(+p\) and \(-p\) powers simultaneously is outside this report.
- **Constraints and covariance.** The equations are nonlinear conformal-curvature equations on the round sphere; no claim is made about the full fractional momentum constraint, the ADM constraint algebra, Bianchi identities, or a generally covariant four-dimensional theory.
- **Priority.** No literature-priority claim is made. The classical covariance and spectrum are imported from Part I and the standard conformal-fractional-Laplacian literature; the explicit family and the rigidity/sign results are derived here.

---

## 7. Verification

`verify.py` is deterministic and uses symbolic algebra (`sympy`) and high-precision arithmetic (`mpmath`, `numpy`). It checks:

1. the eigen-ratio identity (2.3), strict positivity and monotonicity of \(p_\alpha(\ell)\) for representative \((n,\alpha)\);
2. the classical formula \(p_1(\ell)=\ell(\ell+n-1)+n(n-2)/4\) and the values \(\lambda_1=3/4,2\) and \(\lambda_{1/2}=1/2\) used in Section 5;
3. the conformal-factor algebra for \(\Omega_\lambda\), its endpoint values, and the exponent identity \(p(n-2\alpha)/2=n/2+\alpha\);
4. direct symbolic verification of the \(P_1\) equations (5.1) and (5.2) in stereographic coordinates;
5. the constant-solution identity (1.7) for representative parameters;
6. the pointwise monotonicity sign (4.3) and the spectral gap (2.4) numerically;
7. the sign obstruction (4.5) and the sharp source identity (4.6);
8. positivity/nonconstancy of \(\rho_\lambda\) and equality \(u_\lambda(0)\ne u_\lambda(\infty)\) for \(\lambda\ne1\).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
