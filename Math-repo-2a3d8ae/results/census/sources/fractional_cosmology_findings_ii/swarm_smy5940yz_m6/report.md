# Exact image count, collinearity and ring structure of a coaxial two-plane fractional point-lens chain

**Member:** `m6` (swarm `smy5940yz`, direction `d10`)  
**Status:** one narrow, self-contained theorem with complete proof, explicit constants and deterministic numerical verification (`verify.py`, saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result in one paragraph

We consider the archived flat-FLRW multi-plane fractional thin-lens model (volume IV, `smy567602/m7`) for a chain of \(N=2\) fractional point lenses of orders \(0<s_1,s_2<2\) whose centers coincide on the optical axis, \(a_1=a_2=0\). The archived report proved global existence of a minimizer and properness of the lens map, but explicitly left open the number of images for \(N\ge 2\). We prove that for every nonzero source position \(\beta\in\mathbb R^2\) the chain has **exactly four images**, all collinear with \(\beta\); there are precisely two images on each side of the optical axis (two with \(\theta_1=r\hat\beta\), \(r>0\), and two with \(\theta_1=-r\hat\beta\), \(r>0\)). The four radii are uniquely characterized as the roots of one explicit strictly increasing scalar function \(F\) on the two intervals cut by the second-plane Einstein radius
\[
r_0:=(\eta_{21}K_{s_1}m_1)^{1/(4-s_1)},
\]
and satisfy the strict ordering
\[
0<r_-(-u)<r_-(u)<r_0<r_+(-u)<r_+(u),\qquad u:=|\beta|>0.
\]
At \(\beta=0\) the image set is exactly the union of two concentric Einstein rings \(\{|\theta_1|=r_-(0)\}\) and \(\{|\theta_1|=r_+(0)\}\). The two positive-axis images have positive Jacobian determinant (orientation preserving) and the two negative-axis images have negative Jacobian determinant (orientation reversing), with an explicit determinant formula.

---

## 1. Archived setting and definitions

We use the reduced multi-plane model of `results/fractional_general_relativity_findings_iv/swarm_smy567602_m7/report.md`, specialized to \(N=2\). Let \(0=\chi_0<\chi_1<\chi_2<\chi_3=\chi_s\) be the comoving observer, lens and source distances on a flat FLRW line of sight, with \(a_0=1\). Define
\[
g_j=\frac{\chi_s-\chi_j}{\chi_s}\in(0,1),\qquad
W_j=\frac{\chi_j}{g_j}=\frac{\chi_j\chi_s}{\chi_s-\chi_j}>0\quad(j=1,2),
\]
and the positive multi-plane coefficient
\[
\eta:=\eta_{21}:=\frac{\chi_s(\chi_2-\chi_1)}{\chi_2(\chi_s-\chi_1)}>0.
\]
For \(0<s<2\) put
\[
K_s:=\frac{2^{\,2-s}\Gamma\!\left(2-\frac{s}{2}\right)}{\pi\,\Gamma\!\left(\frac{s}{2}\right)}>0,\qquad
p_j:=3-s_j\in(1,3),\qquad q_j:=4-s_j=p_j+1\in(2,4),
\]
and \(c_j:=K_{s_j}m_j>0\) for point masses \(m_j>0\). On the \(j\)-th screen we take the fractional point-lens center at \(a_j=0\); the archived potential and deflection are
\[
\psi_j(\theta)=-\frac{c_j}{p_j-1}\,|\theta|^{-(p_j-1)},\qquad
\alpha_j(\theta):=\nabla_\theta\psi_j(\theta)=c_j\,\frac{\theta}{|\theta|^{\,q_j}}\qquad(\theta\ne0).
\]
The reduced deflection field is independent of the overall angular scale \(\chi_1\); it is the archived \(\alpha_j\) with \(K_{s_j}m_j=c_j\).

The two-plane lens recursion and total reduced deflection are
\[
\theta_1(\theta)=\theta,\qquad
\theta_2(\theta)=\theta-\eta\,\alpha_1(\theta_1(\theta)),
\]
\[
\mathcal A(\theta)=\alpha_1(\theta_1(\theta))+\alpha_2(\theta_2(\theta)),
\qquad
\mathcal L(\theta)=\theta-\mathcal A(\theta).
\]
The lens equation for a source at \(\beta\in\mathbb R^2\) is \(\mathcal L(\theta)=\beta\). By the archived Theorem 3.1, its solutions on the domain \(\{\theta:\theta\ne0,\ \theta_2(\theta)\ne0\}\) are exactly the critical points of the archived multi-plane Fermat functional
\[
\mathcal T_\beta(X_1,X_2)
=\frac{|X_1|^2}{2\chi_1}
+\frac{|X_2-X_1|^2}{2(\chi_2-\chi_1)}
+\frac{|\chi_s\beta-X_2|^2}{2(\chi_s-\chi_2)}
-\sum_{j=1}^2 W_j\,\psi_j\!\left(\frac{X_j}{\chi_j}\right),
\]
on the domain \(X_j\ne0\ (j=1,2)\), through the substitution \(X_j=\chi_j\theta_j\). Only the definitions and the image/critical-point equivalence are imported from the archived report; the image count, collinearity, root ordering, ring structure and determinant signs are new.

---

## 2. Main theorem

**Theorem 1 (coaxial two-plane fractional point lens: exact image count).**
Let \(0<\chi_1<\chi_2<\chi_s\), \(0<s_1,s_2<2\), \(m_1,m_2>0\), and place both lens centers at \(a_1=a_2=0\). Let \(p_j=3-s_j\), \(c_j=K_{s_j}m_j\), \(\eta=\eta_{21}>0\) as above, and set
\[
r_0:=(\eta\,c_1)^{\,1/(p_1+1)}>0.
\]
For \(\rho\in(0,\infty)\setminus\{r_0\}\) define
\[
t_2(\rho):=\rho-\eta\,c_1\rho^{-p_1},
\]
\[
\boxed{\;
F(\rho):=\rho-c_1\rho^{-p_1}
-c_2\,\operatorname{sgn}\!\bigl(t_2(\rho)\bigr)\,\bigl|t_2(\rho)\bigr|^{-p_2}.
\;}
\tag{2.1}
\]
Then:

1. **(Scalar reduction, strict monotonicity.)** \(t_2(\rho)<0\) on \((0,r_0)\), \(t_2(\rho)>0\) on \((r_0,\infty)\), and \(F\in C^\infty((0,r_0))\cap C^\infty((r_0,\infty))\) is strictly increasing on each interval, with
   \[
   F'(\rho)=1+p_1c_1\rho^{-p_1-1}
   +p_2c_2\,|t_2(\rho)|^{-p_2-1}
   \Bigl(1+\eta p_1c_1\rho^{-p_1-1}\Bigr)>0.
   \tag{2.2}
   \]
   Its limits are
   \[
   \lim_{\rho\downarrow0}F(\rho)=-\infty,\qquad
   \lim_{\rho\uparrow r_0}F(\rho)=+\infty,\qquad
   \lim_{\rho\downarrow r_0}F(\rho)=-\infty,\qquad
   \lim_{\rho\to\infty}F(\rho)=+\infty.
   \tag{2.3}
   \]
   Consequently, for every \(v\in\mathbb R\) there is exactly one number \(r_-(v)\in(0,r_0)\) and exactly one number \(r_+(v)\in(r_0,\infty)\) with
   \[
   F\bigl(r_-(v)\bigr)=F\bigl(r_+(v)\bigr)=v.
   \tag{2.4}
   \]
   Both maps \(v\mapsto r_\pm(v)\) are \(C^\infty\) and strictly increasing.

2. **(Exact image count and collinearity.)** Let \(\beta=u\widehat\beta\) with \(u>0\) and \(|\widehat\beta|=1\). The lens equation has **exactly four** solutions, and they are all collinear with \(\beta\):
   \[
   \boxed{\;
   \begin{aligned}
   \theta^{(1)}&=r_-(u)\,\widehat\beta,\qquad
   \theta^{(2)}=r_+(u)\,\widehat\beta,\\
   \theta^{(3)}&=-r_-(-u)\,\widehat\beta,\qquad
   \theta^{(4)}=-r_+(-u)\,\widehat\beta.
   \end{aligned}
   \;}
   \tag{2.5}
   \]
   Their signed radii \(\rho\) along \(\widehat\beta\) satisfy
   \[
   0<r_-(-u)<r_-(u)<r_0<r_+(-u)<r_+(u).
   \tag{2.6}
   \]
   There are no other solutions, including no off-axis solutions. For each of the four images, the intermediate-plane position is \(\theta_2=\operatorname{sgn}(\rho)\,t_2(|\rho|)\,\widehat\beta\), i.e. it points opposite to \(\theta_1\) for the two roots below \(r_0\) and in the same direction for the two roots above \(r_0\).

3. **(Caustic at \(\beta=0\): exactly two Einstein rings.)** At \(\beta=0\) the image set is
   \[
   \bigl\{\,\theta\in\mathbb R^2:\ |\theta|=r_-(0)\ \text{or}\ |\theta|=r_+(0)\,\bigr\},
   \tag{2.7}
   \]
   i.e. exactly two concentric circles, with \(0<r_-(0)<r_0<r_+(0)\); these are the only images of the origin.

4. **(Nondegeneracy and image parity.)** The derivative \(D\mathcal L\) is invertible at all four images. In the orthonormal polar frame \((\widehat\theta,\widehat\theta_\perp)\),
   \[
   D\mathcal L(\theta)
   =\operatorname{diag}\!\left(F'(\rho),\,\frac{F(\rho)}{\rho}\right),
   \qquad \rho=|\theta|,
   \tag{2.8}
   \]
   and hence
   \[
   \det D\mathcal L(\theta^{(1,2)})
   =\frac{u\,F'(r_\pm(u))}{r_\pm(u)}>0,\qquad
   \det D\mathcal L(\theta^{(3,4)})
   =-\frac{u\,F'(r_\pm(-u))}{r_\pm(-u)}<0.
   \tag{2.9}
   \]
   Thus the two images in the source direction are orientation preserving and the two images opposite to the source direction are orientation reversing.

5. **(Monotonic motion in the source offset.)** As \(u\downarrow0\), the four radii converge to the ring radii: \(r_\pm(u),r_\pm(-u)\to r_\pm(0)\). For every \(u>0\),
   \[
   \frac{d}{du}r_\pm(u)=\frac1{F'(r_\pm(u))}>0,\qquad
   \frac{d}{du}r_\pm(-u)=-\frac1{F'(r_\pm(-u))}<0.
   \]
   Thus the two radii \(r_\pm(u)\) of the co-directional images increase strictly with \(u\), while the magnitudes \(r_\pm(-u)\) of the counter-directional images decrease strictly with \(u\).

**Remark 2.1 (sharpness of the count).** In the archived single-plane case \(N=1\) every nonzero source has exactly two images and \(\beta=0\) has one Einstein ring. The aligned two-plane chain therefore doubles both the image count and the ring count; the four images of (2.5) are all genuine finite solutions and there are no further solutions.

**Remark 2.2 (explicit constants).** All constants are explicit: \(p_j=3-s_j\), \(c_j=K_{s_j}m_j\) with the closed formula for \(K_s\) recalled above, and \(r_0^{p_1+1}=\eta K_{s_1}m_1\). For example, at \(s=1\) one has \(K_1=1/\pi\).

---

## 3. Proof

### 3.1 Collinearity and oddness

Write \(q_j=p_j+1\). For \(\lambda>0\),
\[
\alpha_j(\lambda\theta)
=c_j\frac{\lambda\theta}{(\lambda|\theta|)^{q_j}}
=\lambda^{1-q_j}\alpha_j(\theta)
=\lambda^{-p_j}\alpha_j(\theta),
\tag{3.1}
\]
so \(\alpha_j\) is radial: \(\alpha_j(\theta)=c_j|\theta|^{-p_j}\widehat\theta\). In particular \(\alpha_j(-\theta)=-\alpha_j(\theta)\).

Let \(\theta\) be any solution of \(\mathcal L(\theta)=\beta\). Since \(\theta_1=\theta\), the vector \(\alpha_1(\theta_1)\) is a real multiple of \(\theta\), so
\[
\theta_2(\theta)=\theta-\eta\alpha_1(\theta)
\quad\text{is a real multiple of }\theta.
\]
Therefore \(\alpha_2(\theta_2(\theta))\) is also a real multiple of \(\theta\), and so
\[
\beta=\mathcal L(\theta)=\theta-\alpha_1(\theta)-\alpha_2(\theta_2(\theta))
\]
is a real multiple of \(\theta\). If \(\beta\ne0\), this forces \(\theta\) to be collinear with \(\beta\): \(\theta=\rho e\) with \(e=\pm\widehat\beta\) and \(\rho=|\theta|>0\). If \(\beta=0\), no direction is distinguished, but the same radial computation applies to every direction.

Conversely, if \(\theta=\rho e\) with \(\rho>0\), then by radiality \(\alpha_1(\rho e)=c_1\rho^{-p_1}e\), so
\[
\theta_2(\rho e)=\bigl(\rho-\eta c_1\rho^{-p_1}\bigr)e=t_2(\rho)e,
\]
and, for \(t_2(\rho)\ne0\),
\[
\begin{aligned}
\mathcal L(\rho e)
&=\rho e-c_1\rho^{-p_1}e
-c_2\operatorname{sgn}(t_2(\rho))|t_2(\rho)|^{-p_2}e\\
&=F(\rho)e.
\end{aligned}
\tag{3.2}
\]
In particular \(\mathcal L(-\rho e)=-\mathcal L(\rho e)\) because \(t_2(-\rho)=-t_2(\rho)\) and \(\operatorname{sgn}\) is odd; equivalently \(F\) is the positive-radius scalar map (3.2). The domain condition \(\theta_2\ne0\) is exactly \(\rho\ne r_0\), since \(t_2(\rho)=0\) iff \(\rho-\eta c_1\rho^{-p_1}=0\) iff \(\rho^{p_1+1}=\eta c_1\), i.e. \(\rho=r_0\).

### 3.2 The scalar map \(F\)

Set \(a_1(\rho)=c_1\rho^{-p_1}\) and \(b(\rho)=c_2\operatorname{sgn}(t_2(\rho))|t_2(\rho)|^{-p_2}\) for \(\rho>0\), \(\rho\ne r_0\). Then \(F=\mathrm{id}-a_1-b\).

First, \(a_1'(\rho)=-p_1c_1\rho^{-p_1-1}<0\), so
\[
t_2'(\rho)=1-\eta a_1'(\rho)=1+\eta p_1c_1\rho^{-p_1-1}>0,
\tag{3.3}
\]
i.e. \(t_2\) is strictly increasing. This proves \(t_2<0\) on \((0,r_0)\) and \(t_2>0\) on \((r_0,\infty)\) because \(t_2(0+)=-\infty<t_2(r_0)=0<t_2(\infty)=+\infty\).

Next, for \(t\ne0\),
\[
\frac{d}{dt}\Bigl(\operatorname{sgn}(t)\,|t|^{-p_2}\Bigr)
=-p_2\,|t|^{-p_2-1}.
\tag{3.4}
\]
Hence
\[
b'(\rho)
=-p_2c_2|t_2(\rho)|^{-p_2-1}t_2'(\rho)<0.
\tag{3.5}
\]
Therefore
\[
F'(\rho)
=1-a_1'(\rho)-b'(\rho)
=1+p_1c_1\rho^{-p_1-1}
+p_2c_2|t_2(\rho)|^{-p_2-1}
\Bigl(1+\eta p_1c_1\rho^{-p_1-1}\Bigr)>0,
\]
which is (2.2). Thus \(F\) is strictly increasing on each of \((0,r_0)\) and \((r_0,\infty)\).

For the limits, as \(\rho\downarrow0\) we have \(a_1(\rho)=c_1\rho^{-p_1}\to+\infty\), \(t_2(\rho)\to-\infty\), so \(b(\rho)=-c_2|t_2(\rho)|^{-p_2}\to0^{-}\), and therefore \(F(\rho)=\rho-a_1(\rho)-b(\rho)\to-\infty\). As \(\rho\uparrow r_0\) we have \(t_2(\rho)\uparrow0^-\), so \(\operatorname{sgn}(t_2)=-1\), \(|t_2|^{-p_2}\to+\infty\), hence \(b(\rho)\to-\infty\) and \(F(\rho)=\rho-a_1(\rho)-b(\rho)\to+\infty\). As \(\rho\downarrow r_0\) we have \(t_2(\rho)\downarrow0^+\), so \(b(\rho)\to+\infty\) and \(F(\rho)\to-\infty\). As \(\rho\to\infty\), \(a_1\to0\), \(t_2\sim\rho\), \(b\to0^+\), and \(F\sim\rho\to+\infty\). This proves (2.3).

By strict monotonicity and the limits, \(F\) maps each of \((0,r_0)\) and \((r_0,\infty)\) bijectively onto \(\mathbb R\); hence (2.4) holds uniquely. Smoothness follows from \(F'(\rho)>0\) on each interval and the smoothness of \(F\) there; the inverse-function theorem gives \((r_\pm)'(v)=1/F'(r_\pm(v))>0\).

### 3.3 Image count, ordering, and rings

Let \(\beta=u\widehat\beta\), \(u>0\). By §3.1 any solution is \(\theta=\rho e\), \(e\in\{\pm\widehat\beta\}\), and by (3.2) the lens equation becomes
\[
F(\rho)e=u\widehat\beta.
\]
If \(e=\widehat\beta\), this is \(F(\rho)=u>0\); by (2.4) it has the two roots \(\rho=r_-(u),r_+(u)\) in the two intervals, giving \(\theta^{(1)},\theta^{(2)}\) in (2.5). If \(e=-\widehat\beta\), it is \(F(\rho)=-u<0\); it has the two roots \(\rho=r_-(-u),r_+(-u)\) in the two intervals, giving \(\theta^{(3)}=-r_-(-u)\widehat\beta\) and \(\theta^{(4)}=-r_+(-u)\widehat\beta\). Since \(F\) is strictly increasing on each interval, \(r_\pm(-u)<r_\pm(u)\); and since the two intervals are disjoint at \(r_0\), (2.6) follows. These four points are distinct and exhaust all collinear solutions; §3.1 excludes any non-collinear solution. This proves (2.5)–(2.6).

For \(\beta=0\), (3.2) becomes \(F(\rho)e=0\), i.e. \(F(\rho)=0\). By (2.4) with \(v=0\), the possible radii are precisely \(r_-(0)\in(0,r_0)\) and \(r_+(0)\in(r_0,\infty)\), and every direction \(e\in S^1\) is allowed. Thus the image set is the union of the two circles (2.7); no other radii and no other points occur. \(\square\)

### 3.4 Jacobian and parity

Fix \(\theta=\rho e\), \(\rho>0\), \(|e|=1\), with \(\rho\ne r_0\). Since \(\mathcal L(\rho e)=F(\rho)e\), differentiating in the orthonormal polar frame gives
\[
D\mathcal L(\rho e)\,\widehat\theta=F'(\rho)\widehat\theta,
\qquad
D\mathcal L(\rho e)\,\widehat\theta_\perp
=\frac{F(\rho)}{\rho}\,\widehat\theta_\perp,
\]
where \(\widehat\theta=e\) and \(\widehat\theta_\perp\) is perpendicular to \(e\). (The second identity follows by differentiating \(\mathcal L(\rho e(\varphi))=F(\rho)e(\varphi)\) with respect to the angle \(\varphi\): \(\partial_\varphi \mathcal L=F(\rho)e_\perp\), while \(\partial_\varphi\theta=\rho e_\perp\).) Hence
\[
D\mathcal L(\rho e)=
\begin{pmatrix}F'(\rho)&0\\0&F(\rho)/\rho\end{pmatrix}
\]
in the orthonormal frame, which is (2.8), and
\[
\det D\mathcal L(\rho e)=F'(\rho)\frac{F(\rho)}{\rho}.
\]
At \(\theta^{(1,2)}\), \(e=\widehat\beta\) and \(F=u\), so \(\det =uF'/\rho>0\); at \(\theta^{(3,4)}\), \(e=-\widehat\beta\) and \(F=-u\), so \(\det=-uF'/\rho<0\). Since \(F'>0\), this gives (2.9) and nondegeneracy. \(\square\)

### 3.5 Monotonic motion

The roots \(r_\pm(v)\) satisfy \(F(r_\pm(v))=v\), so differentiating in \(v\) yields
\[
r_\pm'(v)=\frac{1}{F'(r_\pm(v))}>0.
\tag{3.6}
\]
Since \(v\mapsto r_\pm(v)\) is strictly increasing, \(u\mapsto r_\pm(-u)\) is strictly decreasing; equivalently the signed radii \(-r_\pm(-u)\) increase toward \(0\) and the magnitudes \(r_\pm(-u)\) decrease. This proves the final assertion.

---

## 4. Scope, limitations, and relation to archived work

### 4.1 Relation to archived work

- **Archived inputs.** The flat-FLRW multi-plane thin-lens setting, the coefficient \(\eta_{21}\), the Fermat weights \(W_j\), the fractional potential/deflection \(\psi_j,\alpha_j\) with \(K_s\), the lens recursion \(\theta_j(\theta)\), the lens map \(\mathcal L\), and the equivalence between images and critical points of the multi-plane Fermat functional are taken from `results/fractional_general_relativity_findings_iv/swarm_smy567602_m7/report.md` (volume IV, m7; see its §§1–3, Theorem 3.1). The single-plane two-image count is from the archived Part III / `smy55p1ko/m5`; the point-lens time-delay report `smy57uud3/m2` is not used here except for background context.
- **New material.** The scalar reduction \(F\), the explicit critical radius \(r_0=(\eta_{21}K_{s_1}m_1)^{1/(4-s_1)}\), the strict monotonicity (2.2), the exact root count and ordering (2.4)–(2.6), the two-ring structure at \(\beta=0\), the determinant/parity formulas (2.8)–(2.9), and the monotonic-motion statements are new. In particular, this report settles a narrow aligned subcase of the open item in `smy567602/m7` §8: “We do not classify caustic topology, bound the number of images for \(N\ge2\), prove that the minimizer is unique, or compute magnification sums.” It gives the exact image count and exact caustic ring set for the coaxial two-plane fractional point-lens family; it does not claim the general displaced-center case.

### 4.2 Limitations and what is not claimed

- **Aligned centers.** Both fractional point lenses have center \(a_1=a_2=0\) in angular coordinates (coaxial chain). General displaced centers \(a_1\ne a_2\) are not analyzed; the collinearity reduction fails there. Within the aligned class the result is exhaustive and sharp.
- **Reduced static thin-lens model.** As in the archived report, this is the paraxial flat-FLRW thin-lens reduction with static fractional Poisson potentials; no covariant metric completion, finite-thickness lenses, or time-dependent lens potentials are claimed.
- **No uniqueness of minimizer / no magnification sums.** We prove the exact number (four) and orientation signs of images, but do not identify which image minimizes the Fermat functional in general, do not compute signed/unsigned magnification sums, and do not treat \(N\ge3\). The general analysis of arbitrary multi-plane caustics remains open.
- **Order range.** Only \(0<s_1,s_2<2\) is treated. The endpoint \(s=2\) (GR limit) and \(s=0\) are limits outside the archived order hypotheses.
- **No literature-priority claim.** The result is self-contained in the archived model; no priority in the lensing literature is asserted.

---

## 5. Verification record

The deterministic script `verify.py` in this directory uses SymPy for exact algebra and mpmath at 70 decimal digits. It checks, for several parameter sets covering both orders \(s_j\) and mass/geometry choices:

1. the algebraic formula for \(K_s\) (including \(K_1=1/\pi\)), the critical radius identity \(r_0^{p_1+1}=\eta c_1\), and the derivative formulas (2.2), (3.4), (3.6);
2. strict positivity of \(F'\) on dense grids of both intervals and the four endpoint limits (2.3);
3. high-precision bisection of the four roots for a grid of source offsets \(u>0\), the ordering (2.6), and residuals \(|F(r)-(\pm u)|<10^{-40}\);
4. the full two-dimensional multi-plane lens equation (recursion \(\theta_2=\theta-\eta\alpha_1(\theta_1)\) and \(\mathcal L(\theta)=\beta\)) at all four images, collinearity, and the absence of any additional roots on dense radial scans of both intervals;
5. the two-ring solution at \(\beta=0\), including residuals \(|\mathcal L(\rho e)|<10^{-40}\) for several directions \(e\);
6. the Jacobian determinant signs in (2.9), by direct differentiation of the two-dimensional lens map and comparison with \(F'F/\rho\).

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED`. The analytic proof is primary; the numerical checks are a deterministic consistency record.
