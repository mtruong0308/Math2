# Exact time delay of the fractional point lens: Fermat identities, a sharp lower bound, and the time-delay distance

**Member:** m2 (swarm `smy57uud3`, direction `d11`)  
**Status:** complete, self-contained theorem package for the controlled static thin-lens model of archived Part III. All numbered statements are proved below; all symbolic and numerical checks are reproduced by `verify.py` and saved in `verify_output.txt`, which ends with `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 0. Scope, architecture, and relation to archived material

The archived fractional thin-lens report (volume I, Part III; `.ultramath/smy3iinmw/m1`) constructed the static two-dimensional fractional point lens of order \(0<s<2\): for a point mass density \(\kappa=m\delta_{\mathbf 0}\) it obtained the exact deflection
\[
\boldsymbol\alpha_s(r)=K_s m\,r^{-p}\,\widehat{\boldsymbol\theta},
\qquad p:=3-s\in(1,3),
\qquad K_s=\frac{2^{\,2-s}\Gamma\!\left(2-\frac{s}{2}\right)}{\pi\Gamma\!\left(\frac{s}{2}\right)}>0,
\tag{0.1}
\]
the Einstein radius \(\theta_E=(K_sm)^{1/(p+1)}\), and the two images. Its Open Point 3 explicitly noted that the fractional potential defines the Fermat function \(\mathcal T=\frac12|\theta-\beta|^2-\psi_s(\theta)\), while the time-delay analysis was left unperformed. The later multi-plane report (volume IV, member m7) constructed a multi-plane Fermat functional and proved global existence and continuity of its *minimal* value, but did not compute the point-lens two-image time delay, its identities, or the time-delay distance.

The present report supplies that missing exact calculation in the same static paraxial model. Nothing already archived (the order barrier, the deflection formula, the image count, or the magnification formulas) is re-proved. The new results are:

1. an exact closed-form inversion of the fractional lens equation in terms of the observable image-radius ratio \(\rho=|\theta_-|/\theta_+\), for every \(p\in(1,3)\);
2. the exact Fermat time delay between the two images and the identity
   \[
   \frac{d}{du}\Delta T_p(u)=x(u)+y(u)>2,
   \]
   which yields strict monotonicity, strict convexity, and the sharp lower bound \(\Delta T_p(u)>2u\);
3. exact caustic and far-source asymptotic expansions, with the universal leading caustic delay \(2u\) independent of the fractional order;
4. the exact fractional time-delay distance formula in terms of \(\theta_+\), \(\rho\), and \(p\), and the exact bias ratio when the same images and delay are interpreted in the general-relativistic (\(p=1\)) point-lens model, including its two exact limits.

What is **not** claimed: a generally covariant metric completion of the fractional Poisson equation, finite-size or regularized lenses, multi-plane time delays, source-size corrections, actual astronomical data fits, or literature priority. The model is the archived controlled static thin-lens reduction, now with its arrival-time sector computed.

---

## 1. Archived inputs and dimensionless normalization

We use only the archived point-lens solution of Part III (equations (2.6)–(2.8), (3.1)–(3.6) there). For \(\kappa=m\delta_{\mathbf 0}\), \(m>0\), and \(0<s<2\), the potential is
\[
\psi_s(\mathbf x)=-2m\,c_{2,s}\,|\mathbf x|^{s-2},
\qquad
c_{2,s}=\frac{\Gamma\!\left(1-\frac{s}{2}\right)}{2^s\pi\,\Gamma\!\left(\frac{s}{2}\right)},
\tag{1.1}
\]
so that \(\boldsymbol\alpha_s(\mathbf x)=\nabla\psi_s(\mathbf x)=mK_s\,r^{-p}\widehat{\mathbf x}\). The archived Fermat function is
\[
\mathcal T_{s}(\boldsymbol\theta)
=\frac12|\boldsymbol\theta-\boldsymbol\beta|^2-\psi_s(|\boldsymbol\theta|)
=\frac12|\boldsymbol\theta-\boldsymbol\beta|^2
+2mc_{2,s}|\boldsymbol\theta|^{s-2}.
\tag{1.2}
\]
Put
\[
p:=3-s\in(1,3),\qquad q:=p+1=4-s\in(2,4),
\qquad \theta_E:=(mK_s)^{1/q}.
\tag{1.3}
\]
Since \(2mc_{2,s}=mK_s/(2-s)=\theta_E^{q}/(p-1)\), the change of variables
\[
\boldsymbol\vartheta=\frac{\boldsymbol\theta}{\theta_E},
\qquad \mathbf u=\frac{\boldsymbol\beta}{\theta_E},
\qquad u:=|\mathbf u|
\tag{1.4}
\]
turns (1.2) into the exact identity
\[
\mathcal T_s(\theta_E\boldsymbol\vartheta;\theta_E\mathbf u)
=\theta_E^2\,F_p(\boldsymbol\vartheta;\mathbf u),
\qquad
F_p(\boldsymbol\vartheta;\mathbf u)
=\frac12|\boldsymbol\vartheta-\mathbf u|^2+
\frac{1}{p-1}|\boldsymbol\vartheta|^{-(p-1)}.
\tag{1.5}
\]
Statement (1.5) is the normalization used everywhere below. The endpoint \(p=1\) (equivalently \(s=2\)) is the archived general-relativistic limit; the potential term in (1.5) has a distributional limit after dropping an additive constant:
\[
\frac{1}{p-1}r^{-(p-1)}=\frac{1}{p-1}-\log r+O(p-1)\qquad(p\downarrow1),
\tag{1.6}
\]
so that, with the additive constant irrelevant for arrival-time differences,
\(F_1(\boldsymbol\vartheta;\mathbf u)=\frac12|\boldsymbol\vartheta-\mathbf u|^2-\log|\boldsymbol\vartheta|\).

The archived lens equation in these variables is
\[
\mathbf u=\boldsymbol\vartheta-\frac{\boldsymbol\vartheta}{|\boldsymbol\vartheta|^{\,q}},
\qquad q=p+1.
\tag{1.7}
\]
For \(u>0\), the two solutions are collinear with \(\mathbf u\):
\[
\boldsymbol\vartheta_+=y\,\widehat{\mathbf u},\quad y>1,
\qquad
\boldsymbol\vartheta_-=-x\,\widehat{\mathbf u},\quad 0<x<1,
\tag{1.8}
\]
where \(y,x\) are the unique positive solutions of
\[
y-y^{-p}=u,
\qquad
x^{-p}-x=u.
\tag{1.9}
\]
Existence and uniqueness follow from strict monotonicity of \(r\mapsto r-r^{-p}\) on \((0,\infty)\) and of \(r\mapsto r^{-p}-r\), with values \(0\) at \(r=1\) (the archived Proposition 3). At \(u=0\), \(y=x=1\) and the two points are part of the Einstein ring.

---

## 2. Main theorems

### Theorem 1 (Exact image-ratio inversion)

Fix \(p\in(1,3)\). For every \(u>0\), let \(y(u)>1\) and \(x(u)\in(0,1)\) be the solutions of (1.9). Then:

1. \(y,x\) are real-analytic in \(u>0\), with
   \[
   y'(u)=\frac{1}{1+p\,y^{-p-1}}>0,
   \qquad
   x'(u)=-\frac{1}{1+p\,x^{-p-1}}<0.
   \tag{2.1}
   \]
2. The image-radius ratio
   \[
   \rho(u):=\frac{x(u)}{y(u)}\in(0,1)
   \tag{2.2}
   \]
   is a strictly decreasing real-analytic bijection from \((0,\infty)\) onto \((0,1)\).
3. Its explicit inverse is, for every \(\rho\in(0,1)\),
   \[
   \boxed{\;
   y(\rho)=\left(\frac{1+\rho^{-p}}{1+\rho}\right)^{1/(p+1)},
   \qquad
   x(\rho)=\rho\,y(\rho),
   \qquad
   u(\rho)=y(\rho)-y(\rho)^{-p}.
   \;}
   \tag{2.3}
   \]
   Equivalently, the dimensionless source position and the two image radii are reconstructed algebraically from \(\rho=|\theta_-|/\theta_+\) and \(p\), without solving a transcendental equation.
4. For every \(u>0\),
   \[
   y(u)+x(u)>2.
   \tag{2.4}
   \]

**Proof.** Differentiating (1.9) gives (2.1). Since \(y>1>x>0\), (2.1) yields \((x/y)'=(x'y-xy')/y^2<0\); limits \(\rho(0^+)=1\) and \(\rho(\infty)=0\) follow from \(x\to1,y\to1\) as \(u\downarrow0\) and \(x\to0,y\to\infty\) as \(u\to\infty\). Hence \(\rho\) is a bijection.

To obtain (2.3), equate the two expressions in (1.9):
\[
y-y^{-p}=x^{-p}-x=(\rho y)^{-p}-\rho y.
\]
Multiplying by \(y^p\) and collecting the \(y\)-terms gives
\[
y^{p+1}(1+\rho)=1+\rho^{-p},
\]
which is the first identity in (2.3), and the other two follow from \(x=\rho y\) and (1.9).

For (2.4), put \(S(u):=y(u)+x(u)\). Then \(S(0^+)=2\), and by (2.1)
\[
S'(u)=\frac{1}{1+p\,y^{-p-1}}-\frac{1}{1+p\,x^{-p-1}}>0,
\tag{2.5}
\]
because \(y>x>0\) implies \(y^{-p-1}<x^{-p-1}\), so the first denominator is smaller than the second. Thus \(S(u)>2\) for \(u>0\). \(\square\)

---

### Theorem 2 (Exact time delay, monotonicity, convexity, and sharp bound)

Fix \(p\in(1,3)\) and \(u>0\). Define
\[
h_p(r):=\frac12 r^{-2p}+\frac{1}{p-1}r^{-(p-1)},\qquad r>0.
\tag{2.6}
\]
Then:

1. **Fermat values at the images.** At the two critical points (1.8),
   \[
   F_p(\boldsymbol\vartheta_+;\mathbf u)=h_p(y),
   \qquad
   F_p(\boldsymbol\vartheta_-;\mathbf u)=h_p(x).
   \tag{2.7}
   \]
   Hence the reduced time delay (inner relative to outer, with the sign convention that the outer image arrives first) is
   \[
   \boxed{\;
   \Delta T_p(u):=F_p(\boldsymbol\vartheta_-;\mathbf u)-F_p(\boldsymbol\vartheta_+;\mathbf u)
   =h_p(x)-h_p(y)>0.
   \;}
   \tag{2.8}
   \]
   Explicitly,
   \[
   \Delta T_p(u)
   =\frac12\left(x^{-2p}-y^{-2p}\right)
   +\frac{1}{p-1}\left(x^{-(p-1)}-y^{-(p-1)}\right).
   \tag{2.9}
   \]
2. **Exact derivative identity.** With \(x=x(u)\), \(y=y(u)\),
   \[
   \boxed{\;
   \frac{d}{du}\Delta T_p(u)=x(u)+y(u),
   \qquad
   \Delta T_p(0^+)=0.
   \;}
   \tag{2.10}
   \]
3. **Convexity and sharp lower bound.** \(\Delta T_p\) is strictly increasing and strictly convex on \((0,\infty)\), and
   \[
   \boxed{\;\Delta T_p(u)>2u\qquad\text{for every }u>0,\;}
   \tag{2.11}
   \]
   with the constant \(2\) sharp:
   \[
   \lim_{u\downarrow0}\frac{\Delta T_p(u)}{u}=2.
   \tag{2.12}
   \]
4. **Caustic expansion.** As \(u\downarrow0\),
   \[
   \boxed{\;
   \Delta T_p(u)
   =2u+\frac{p}{3(p+1)^2}u^3+O(u^5).
   \;}
   \tag{2.13}
   \]
   In particular, \(2u\) is the universal leading caustic delay for every fractional order \(p\in(1,3)\).
5. **Far-source expansion.** As \(u\to\infty\),
   \[
   \boxed{\;
   \Delta T_p(u)
   =\frac12u^2+\frac{p}{p-1}u^{1-1/p}
   -\frac{1}{p-1}u^{-(p-1)}
   +O\!\left(u^{-2/p}\right).
   \;}
   \tag{2.14}
   \]
6. **General-relativistic endpoint \(p=1\).** Putting \(x=1/y\),
   \(y=(u+\sqrt{u^2+4})/2\), one has
   \[
   \Delta T_1(u)=
   \frac12u\sqrt{u^2+4}
   +2\log\frac{u+\sqrt{u^2+4}}{2}.
   \tag{2.15}
   \]

**Proof.**

*Part 1.* At the outer image, \(y-u=y^{-p}\) by (1.9), so
\(|\boldsymbol\vartheta_+-\mathbf u|^2=(y-u)^2=y^{-2p}\); substituting into (1.5) gives \(h_p(y)\). At the inner image, \(\boldsymbol\vartheta_-=-x\widehat{\mathbf u}\), so
\(|\boldsymbol\vartheta_--\mathbf u|=x+u=x^{-p}\), again by (1.9); this gives \(h_p(x)\). Since \(x<1<y\) and \(h_p'(r)=-p r^{-2p-1}-r^{-p}<0\) on \(r>0\), we have \(h_p(x)>h_p(y)\), proving (2.8).

*Part 2.* At a critical point of \(F_p(\cdot;\mathbf u)\), the envelope theorem gives \(\frac{d}{du}F_p(\boldsymbol\vartheta_\pm(u);\mathbf u)=\partial_u F_p(\boldsymbol\vartheta_\pm(u);\mathbf u)\). For the outer point,
\(\partial_u\frac12(y^2+u^2-2yu)=u-y=-y^{-p}\). For the inner point,
\(\partial_u\frac12(x^2+u^2+2xu)=u+x=x^{-p}\). Subtracting,
\[
\frac{d}{du}\Delta T_p(u)=x^{-p}+y^{-p}=x+u+y-u=x+y,
\]
which is (2.10). Since \(x,y\to1\) as \(u\downarrow0\), \(\Delta T_p(u)\to0\).

*Part 3.* Combine (2.10) with Theorem 1(4): \(\Delta T_p'(u)=x+y>2\). Integrating from \(0\) to \(u\) gives (2.11). By (2.5), \(\Delta T_p''(u)=S'(u)>0\), so \(\Delta T_p\) is strictly convex. The limit \(\Delta T_p(u)/u\to2\) follows from \(x+y\to2\) as \(u\downarrow0\).

*Part 4.* Write \(y=1+\delta\), \(x=1-\varepsilon\). Solving (1.9) by Taylor expansion gives
\[
y=1+\frac{u}{q}+\frac{p}{2q^2}u^2+\frac{p(p-1)}{3q^3}u^3+O(u^4),
\]
\[
x=1-\frac{u}{q}+\frac{p}{2q^2}u^2-\frac{p(p-1)}{3q^3}u^3+O(u^4),
\qquad q=p+1.
\]
Hence
\[
x+y=2+\frac{p}{q^2}u^2+O(u^4),\qquad u\downarrow0.
\]
Integrating (2.10) yields (2.13).

*Part 5.* As \(u\to\infty\), (1.9) gives \(y=u+O(u^{-p})\) and, with \(w=x^{-p}=u+x\),
\(x=w^{-1/p}=u^{-1/p}+O(u^{-1-2/p})\), so
\(w=u+u^{-1/p}+O(u^{-1-2/p})\). Therefore
\[
h_p(x)=\frac12w^2+\frac{1}{p-1}w^{(p-1)/p}
=\frac12u^2+u^{1-1/p}
+\frac{1}{p-1}u^{1-1/p}+O(u^{-2/p}),
\]
while
\[
h_p(y)=\frac{1}{p-1}u^{-(p-1)}+O(u^{-2p}),
\]
and (2.14) follows because \(2p>2/p\) for \(p>1\).

*Part 6.* As \(p\downarrow1\), the singular constants in the two potential terms of (2.9) cancel and give the logarithmic difference \(\log(y/x)\), while \(\lim_{p\to1}(1/(p-1))(r_1^{-(p-1)}-r_2^{-(p-1)})=\log(r_2/r_1)\). At \(p=1\), (1.9) becomes \(y-y^{-1}=u\) and \(x^{-1}-x=u\), whose roots satisfy \(x=1/y\) and \(y=(u+\sqrt{u^2+4})/2\). Thus
\(\Delta T_1=\frac12(y^2-y^{-2})+2\log y\), which is (2.15). \(\square\)

---

### Corollary 3 (Time-delay distance and the GR-interpretation bias)

In the standard thin-lens reduction on a flat Friedmann–Lemaître–Robertson–Walker line of sight, let \(z_L\) be the lens redshift and \(D_d,D_s,D_{ds}\) the angular diameter distances to the lens, to the source, and between lens and source. Define \(D_{\Delta t}:=D_dD_s/D_{ds}\). For a fractional point lens of order \(s\in(0,2)\), \(p=3-s\), with observed images at angular radii
\[
\theta_+>0,\qquad |\theta_-|=\rho\,\theta_+,\qquad 0<\rho<1,
\tag{2.16}
\]
the physical arrival-time difference is
\[
\boxed{\;
\Delta t
=\frac{1+z_L}{c}\,D_{\Delta t}\,\theta_E^2\,\Delta T_p(u)
=\frac{1+z_L}{c}\,D_{\Delta t}\,\theta_+^2\,
\frac{\Delta T_p(\rho)}{y(\rho)^2},
\;}
\tag{2.17}
\]
where \(y(\rho)\) is the explicit function (2.3) and \(\Delta T_p(\rho)\) is given by (2.9) with \(x=\rho y\). Equivalently, if \(p\) is known, the exact fractional time-delay distance inferred from the two images and the delay is
\[
\boxed{\;
D_{\Delta t}^{(p)}
=\frac{c\,\Delta t}{(1+z_L)\,\theta_+^2}\,
\frac{y(\rho)^2}{\Delta T_p(\rho)}.
\;}
\tag{2.18}
\]
The (dimensionless) source position is reconstructed as
\(u(\rho)=y(\rho)-y(\rho)^{-p}\), i.e. \(\beta=\theta_+\,u(\rho)/y(\rho)\).

If instead the same image positions and delay are interpreted with the general-relativistic point-lens formula (\(p=1\)), the inferred time-delay distance is
\[
D_{\Delta t}^{\rm GR}
=\frac{c\,\Delta t}{(1+z_L)\,\theta_+|\theta_-|\,\Delta T_1(\rho)},
\qquad
\Delta T_1(\rho)=\frac12\left(\rho^{-1}-\rho\right)+\log\frac1\rho .
\tag{2.19}
\]
Consequently the exact ratio of the GR-inferred to the true fractional time-delay distance is
\[
\boxed{\;
R_p(\rho):=\frac{D_{\Delta t}^{\rm GR}}{D_{\Delta t}^{(p)}}
=\frac{\Delta T_p(\rho)}
{\rho\,y(\rho)^2\,\Delta T_1(\rho)},
\;}
\tag{2.20}
\]
with the two exact limits
\[
\boxed{\;
\lim_{\rho\uparrow1}R_p(\rho)=\frac{p+1}{2}=\frac{4-s}{2},
\qquad
\lim_{\rho\downarrow0}R_p(\rho)=1.
\;}
\tag{2.21}
\]
Thus near the caustic (\(\rho\uparrow1\)) a GR interpretation overestimates the true time-delay distance by the factor \((p+1)/2\in(1,2)\), while for far-separated images (\(\rho\downarrow0\)) the bias tends to unity.

**Proof.** Equation (2.17) is the standard Fermat time-delay relation with \(\mathcal T_s=\theta_E^2F_p=\theta_E^2\Delta T_p\) at the two images and \(\theta_E=\theta_+/y\); (2.18) is its rearrangement. For the GR formula, at \(p=1\) the two image radii satisfy \(\theta_+|\theta_-|=\theta_E^2\), the lens equation gives \(u=y-y^{-1}\) with \(y=\rho^{-1/2}\), and (2.15) yields \(\Delta T_1(\rho)=\frac12(\rho^{-1}-\rho)+\log(1/\rho)\). Dividing the two expressions for \(c\Delta t/(1+z_L)\) gives (2.20).

For the caustic limit, (2.13) and Theorem 1 give
\(\Delta T_p(u)=2u+O(u^3)\), \(x+y=2+O(u^2)\), hence \(\rho=x/y=1-2u/(p+1)+O(u^2)\); also \(\Delta T_1(\rho)=2(1-\rho)+O((1-\rho)^2)\). Therefore
\(R_p(\rho)\to 2u/[2\cdot 2u/(p+1)]=(p+1)/2\). For the far-source limit, \(y\sim u\), \(x\sim u^{-1/p}\), hence \(\rho\sim u^{-1-1/p}\) and
\(\Delta T_p\sim\frac12u^2\), while \(\Delta T_1(\rho)\sim1/(2\rho)\); then
\(\rho y^2\Delta T_1\sim \rho\,u^2/(2\rho)=u^2/2\), giving \(R_p\to1\). \(\square\)

---

## 3. Remarks on the fractional content

For \(s\in(0,2)\), \(p=3-s\). The archived scales \(s=1\) (i.e. \(p=2\)) and \(s\to2\) (GR, \(p\to1\)) are included. The bound (2.11) and the caustic coefficient in (2.13) are the main new quantitative statements:

* \(\Delta T_p(u)>2u\) holds for every fractional order, with the same sharp constant as in GR; fractional order changes the first correction, which is \(p\,u^3/[3(p+1)^2]>0\).
* The exact derivative identity (2.10) makes the delay monotone and convex for every \(p\in(1,3)\), independently of the sign changes of \(h_p\).
* The GR bias limits (2.21) give a concrete observable signature: a near-caustic fractional lens with \(p>1\) makes the GR-inferred \(D_{\Delta t}\) larger than the true one, with maximum limiting factor \((p+1)/2\), whereas the far-image bias approaches one from the exact function (2.20).

No numerical fit or claim that such a lens is physically realized is made.

---

## 4. Scope, limitations, and what is not claimed

1. **Controlled model.** The calculation uses the archived static fractional Poisson potential and its paraxial thin-lens Fermat function. It does not construct a covariant metric whose weak-field limit is the fractional Poisson equation (archived Open Point 1), nor does it address finite-thickness/regularized lens profiles.
2. **Point source and point lens.** The lens is the distributional point source \(m\delta_{\mathbf 0}\); source and lens are collinear as in (1.8). Extended sources, binary/elliptical lenses, and non-axisymmetric caustics are not treated.
3. **Single screen.** Multi-plane fractional chains have their own global existence theory (archived m7); exact multi-plane time delays are not computed here.
4. **Cosmological distances.** Equation (2.17) uses the standard thin-lens distance combination \(D_dD_s/D_{ds}\) of a flat FLRW background. No claim about distance-duality violation or modified cosmological propagation is made.
5. **No priority claim.** The derivation is self-contained and deterministic; classical facts (Mittag-Leffler not even needed here) are elementary calculus and the archived lens inputs.

---

## 5. Verification record

`verify.py` uses `mpmath` at 60–80 decimal digits and `sympy` for algebraic identities. It checks, for a grid of \(p\in\{1.1,1.5,2.0,2.5,2.9\}\) and \(u\in\{0.01,0.1,0.5,1,2,5,10\}\):

* the archived lens equations (1.9) by high-precision bisection and the image-ratio inversion (2.3) to better than \(10^{-25}\);
* the identities \(F_p(\vartheta_\pm)=h_p(y,x)\), positivity of \(\Delta T_p\), the sharp bound \(\Delta T_p>2u\), and the derivative identity \(\Delta T_p'=x+y\) by numerical differentiation;
* strict convexity \(S'=y'+x'>0\);
* the caustic coefficient \(p/[3(p+1)^2]\) in (2.13);
* the far-source expansion (2.14) and the \(O(u^{-2/p})\) remainder scaling;
* the GR endpoint formula (2.15) and the two bias limits (2.21);
* symbolic checks of \(h_p'(r)=-p r^{-2p-1}-r^{-p}\) and of the Taylor coefficients in (2.13).

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED`.
