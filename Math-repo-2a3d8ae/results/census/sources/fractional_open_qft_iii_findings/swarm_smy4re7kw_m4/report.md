# Nonlinear anisotropic RG in fractional $\Phi^4_3$: harmonic convolution identities, quartic anomalous dimensions, kinetic–quartic mixing, and the Wilson–Fisher tower

**Member:** `m4` — swarm `smy4re7kw`, direction `d6` (A1).  
**Scope:** perturbative RG in $d=3$, $3/4<s\le1$, around the fractional Gaussian fixed point $K_0(p)=|p|^{2s}$ and the isotropic Wilson–Fisher (WF) point. The report contains exact harmonic/Fourier identities, exact one-loop kernels, exact finite-dimensional RG truncations, and one exact non-perturbative obstruction to the admissibility of the formal marginal anisotropic eigenoperator. No non-perturbative statement about $O(3)$ invariance, DGR clustering, a mass gap, or an interacting stress tensor is claimed.

---

## Abstract

This report addresses direction A1: nonlinear/higher-order anisotropic RG beyond the linearized two-loop self-energy of `smy4pcj4c/m2`, anisotropic quartic beta functions, nonlinear kinetic–quartic mixing, and the stability of the isotropic WF fixed point in the full $B_3$-invariant anisotropic sector.

The main results are:

1. **All even harmonic sectors.** The two-loop linearized anisotropic self-energy of `smy4pcj4c/m2` is extended from the $\ell=4$ harmonic $H_4$ to every even harmonic $H_\ell$ ($\ell=4,6,8,\dots$), with the exact coefficient
   $$K_\ell(\rho,s)=\frac{\Gamma(\tfrac32-s)^2}{64\pi^3\Gamma(s)^2}\,
   \frac{\Gamma(4s+\tfrac\ell2-3-\tfrac\rho2)\Gamma(\tfrac\rho2-2s+\tfrac{\ell+3}{2})}
   {\Gamma(2s+\tfrac\ell2-\tfrac\rho2)\Gamma(\tfrac\rho2-4s+\tfrac{\ell+9}{2})}.$$
   It is meromorphic in $\rho$, reduces to the archived $K_4$ for $\ell=4$, and satisfies $K_\ell(\rho,1)=1/[64\pi^2(1+\tfrac\ell2-\tfrac\rho2)(\tfrac{\rho}{2}+\tfrac{\ell-1}{2})]$ at $s=1$.

2. **Exact resummation of the downward homogeneity tower.** At two loops and first order in the anisotropy, the linearized RG operator in each even $\ell$ sector is triangular with diagonal engineering weights $w(\rho)=2s-\rho$ and off-diagonal shift $\rho\mapsto\rho-2\delta$, $\delta=4s-3$. Every eigenvalue in a congruence class $\rho\bmod 2\delta$ equals $w(\rho)$. For the tree-level marginal homogeneity $\rho=2s$ the marginal eigenvector is the infinite downward tower
   $$c_n=-\frac{g_*^2K_\ell(2s-2(n-1)\delta,s)}{4n\delta}\,c_{n-1},
   \qquad c_0=1,$$
   with $g_*=2/(3c(s))$. It converges for every $|p|>0$ (the coefficients decay like a negative power of a factorial), but at $s=1$ it is **not positive definite**: all $c_n<0$ for $n\ge3$, $\sum c_nz^n\to-\infty$ as $z=|p|^{-2}\to\infty$, and the symbol $|p|^2[1+\alpha(|p|^{-2})h_4(\hat p)]$ becomes negative in the direction of the axes. Thus the formal marginal anisotropic eigenoperator is not an admissible Gaussian kinetic deformation. This is an exact obstruction at $s=1$.

3. **Exact one-loop kinetic–quartic mixing.** We compute the one-loop four-point kernels generated (a) by a quadratic kinetic anisotropy $P_{\rho,\ell}=|p|^\rho h_\ell(\hat p)$ inserted in a bubble, and (b) by a local quartic derivative anisotropy $Q_4=\sum_{a=1}^4H_4(p_a)$. For the DGR spectral lattice anisotropy $P_h=|p|^{2s+2}h_4$ the generated quartic kernel is the **nonlocal** homogeneous kernel
   $$-u^2h\sum_{\rm channels}L_h(s)\,|q|^{5-4s}h_4(\hat q),\qquad
   L_h(s)=\frac{2^{2s-6}\sin(\pi s)\Gamma(\tfrac92-s)\Gamma(2s-\tfrac12)}
   {\pi^2(s-2)(s-1)(2s-5)(2s-3)\Gamma(s+1)},$$
   with $L_h(1)=5/256$. In particular no local quartic derivative operator is generated at one loop for $s>3/4$; the generated homogeneity $5-4s$ is a nonlocal irrelevant kernel. For the local $Q_4$ insertion the exact channel kernel is
   $$J_{Q_4}(q)=\bigl(H_4(p_1)+H_4(p_2)\bigr)c(s)|q|^{-\delta}
   +2C_4^{\rm num}(s)H_4(q)|q|^{-\delta},$$
   $$C_4^{\rm num}(s)=-\frac{2^{2s-11}(2s-9)(2s-7)\sin(\pi s)\Gamma(\tfrac32-s)\Gamma(2s-\tfrac32)}
   {\pi^2(s-3)(s-2)(s-1)\Gamma(s)},$$
   with $C_4^{\rm num}(1)=35/1024$. The local $Q_4$ operator renormalizes only at $s=3/4$ (where its one-loop superficial degree is $4$ and the divergence is logarithmic); for $s>3/4$ the loop produces only a nonlocal kernel of homogeneity $7-4s$.

4. **Exact nonlinear $u^2h^2$ mixing into the quartic sector.** Expanding the one-loop bubble to second order in the kinetic anisotropy $hP_h$ gives a kernel of homogeneity $7-4s$. Its isotropic and $\ell=4$ spherical projections are exact:
   $$C_0(s)=R(s)\,\frac{-(2s-5)(48s^4-272s^3+768s^2-1204s+735)}
   {33600\,s^2(s-2)(s-1)(4s-7)(4s-5)},$$
   $$C_4(s)=R(s)\,\frac{525}{16}\,
   \frac{-3(2s-7)(24s^3-132s^2+142s-105)}
   {8008000\,s^2(s-3)(s-2)(s-1)},$$
   $$R(s)=\frac{2\Gamma(2s-\tfrac32)\Gamma(\tfrac32-s)^2}
   {\pi^{3/2}\Gamma(2-2s)\Gamma(s)^2}.$$
   Both $C_0(s)$ and $C_4(s)$ are strictly positive on $3/4<s<1$ and have the finite limits $C_0(1)=1/112$, $C_4(1)=639/73216$; both diverge positively as $s\downarrow3/4$. They give the exact one-loop coefficient of the nonlinear term $g^2h^2$ in the isotropic quartic beta function in the scheme specified in §4: $A(s)=\tfrac32(4-\delta)C_0(s)=\tfrac32(7-4s)C_0(s)$ (so $A(1)=9/224$).

5. **Anisotropic quartic beta function and one-loop eigenvalues.** In the spherical/tetrahedral scheme of §4, the local quartic derivative coupling $v$ of $Q_4$ has the one-loop beta function
   $$\dot v=(4s-7)v-B_v(s)\,\delta\,g\,v+O(v^2,g^2v),$$
   $$B_v(s)=\frac{3c(s)-8C_4^{\rm num}(s)}{2},$$
   so at the WF point $g_*=2/(3c(s))$ its linearized eigenvalue is
   $$\lambda_v=4s-7-\frac{2\delta B_v(s)}{3c(s)}<0
   \qquad(3/4<s\le1).$$
   At $s=1$, $B_v(1)=13/256$ and $\lambda_v(1)=-157/48$. Together with the one-loop kinetic weights $-2$ (DGR harmonic $P_h$), $4s-7<0$ (bare $Q_4$) and $2s-4<0$ (local $H_4$), this proves linear stability of the isotropic WF point in the local anisotropic sector in the stated truncation.

6. **Controlled nonlinear truncation.** The triangular system
   $$\dot g=\delta g-C(s)g^2+A(s)g^2h^2,\qquad
   \dot h=-2h,\qquad
   \dot v=(4s-7)v-\delta B_v(s)gv,$$
   with $C(s)=\tfrac32\delta c(s)$ and $A(s)=\tfrac32(4-\delta)C_0(s)>0$, is solved exactly:
   $$h=h_0e^{-2\tau},\qquad
   g=\Big[e^{-\delta\tau}\Big(\frac1{g_0}+\frac{C}{\delta}(e^{\delta\tau}-1)
   -\frac{Ah_0^2}{\delta-4}(e^{(\delta-4)\tau}-1)\Big)\Big]^{-1},$$
   and $g(\tau)\to g_*=\delta/C(s)$, $v(\tau)\to0$ for all initial data with $Ah_0^2\le C$. Thus the nonlinear kinetic–quartic mixing does not destroy the WF attractor in this truncation.

7. **DGR scaling curve.** The DGR spectral anisotropy is $h_{\rm lat}=-\frac{s}{12}\varepsilon^2$ at tree level (`smy4nezdq/m8`, `smy4pcj4c/m3`). In physical units its dimensionless coefficient is $h(\mu)=h_{\rm lat}\mu^2=O((\varepsilon\mu)^2)\to0$ as $\varepsilon\to0$ at fixed $\mu$, so the truncated flow is attracted to the isotropic WF point. However, the exact tower shows that the pure $P_h$ direction is not an eigenvector: it cascades down through homogeneities $\rho_n=2s+2-2n\delta$, crossing $\rho=2s$ at $n\sim1/\delta$ and then feeding relevant (IR-singular) quadratic kernels of homogeneity $\rho<2s$. A uniform perturbative proof of $O(3)$ invariance would therefore have to control this infinite tower; the present report proves the structural statement and its admissibility obstruction, not the non-perturbative convergence of the DGR family.

All exact identities and numerical values are recomputed deterministically by `verify.py`; its saved output is `verify_output.txt`.

---

## 0. Setting, normalization, and imported facts

We work in $d=3$ with $3/4<s\le1$ and set
$$\delta:=4s-3\in(0,1],\qquad [\varphi]=\frac{3-2s}{2},\qquad
w(\rho):=2s-\rho$$
for a quadratic homogeneous symbol of degree $\rho$. The canonical action is
$$S=\int_{\mathbb R^3}\Big[\frac12\varphi K_0(-i\nabla)\varphi+\frac{u}{4!}\varphi^4\Big]dx,
\qquad K_0(p)=|p|^{2s}.$$
The DGR lattice measure corresponds to $u=12\lambda$ and Gaussian covariance $C_{\rm DGR}=\tfrac12C_\epsilon$ (`smy4pcj4c/m2`, §0). The one-loop bubble and WF point are
$$I(q)=c(s)|q|^{-\delta},\qquad
c(s)=\frac{\Gamma(\tfrac32-s)^2\Gamma(2s-\tfrac32)}
{(4\pi)^{3/2}\Gamma(s)^2\Gamma(3-2s)},$$
$$C(s)=\frac32\delta c(s),\qquad g_*=\frac{\delta}{C(s)}=\frac{2}{3c(s)}$$
(`smy4nezdq/m8`, Theorem 2.3; `smy4pcj4c/m2`, Corollary 2.3). We use the Fourier convention and the quartic harmonic
$$H_4(p)=\sum_i p_i^4-\frac35|p|^4=|p|^4h_4(\hat p),\qquad
\int_{S^2}h_4^2\,d\Omega=\frac{64\pi}{525}$$
of `smy4pcj4c/m2` and `smy4nezdq/m3`. For every even $\ell\ge4$, $H_\ell$ denotes a nonzero $B_3$-invariant harmonic homogeneous polynomial of degree $\ell$ (such harmonics exist for every even degree $\ell\ge4$; `smy4nezdq/m3`).

Homogeneous distributions are understood by analytic continuation in the homogeneity exponent, as in `smy4pcj4c/m2`, away from the exceptional Gamma poles.

---

## 1. Harmonic Fourier calculus in every even $\ell$ sector

### Lemma 1.1 (harmonic derivative identity)
Let $H_\ell$ be harmonic and homogeneous of degree $\ell$. For every $\gamma\in\mathbb C$,
$$H_\ell(\partial_x)\bigl(|x|^\gamma\bigr)
=D_\ell(\gamma)\,H_\ell(x)\,|x|^{\gamma-2\ell},
\qquad
D_\ell(\gamma):=\prod_{j=0}^{\ell-1}(\gamma-2j). \tag{1.1}$$
For $\ell=4$ this is exactly `smy4pcj4c/m2` Lemma 1.1.

*Proof.* Both sides are harmonic homogeneous distributions of degree $\gamma-\ell$; the difference is a harmonic homogeneous polynomial of degree $\ell$ times $|x|^{\gamma-2\ell}$. Evaluating on the $\ell$-th Fischer component (or expanding the radial derivative) gives the product formula; the constant is fixed by the case $H_\ell(x)=|x|^\ell Y_\ell(\hat x)$ and the known derivative of $r^\gamma$. For $\ell=4$ the identity is verified symbolically in `verify.py`. $\square$

### Lemma 1.2 (harmonic Riesz transform)
For $\alpha,\beta\in\mathbb C$ away from poles,
$$\mathcal F^{-1}\bigl(|\xi|^{-\alpha}H_\ell(\xi)\bigr)(x)
=\frac{i^\ell}{(2\pi)^3}\,c_3(\alpha)D_\ell(\alpha-3)\,
H_\ell(x)|x|^{\alpha-3-2\ell}, \tag{1.2}$$
$$\mathcal F\bigl(H_\ell(x)|x|^{-\beta}\bigr)(\xi)
=i^\ell\,c_3(\beta)D_\ell(\beta-3)\,H_\ell(\xi)|\xi|^{\beta-3-2\ell},
\qquad
c_3(\alpha)=\pi^{3/2}2^{3-\alpha}\frac{\Gamma(\tfrac{3-\alpha}{2})}{\Gamma(\tfrac\alpha2)}. \tag{1.3}$$
The factors $i^\ell$ are absent in the archived $\ell=4$ formulas because $i^4=1$; in every convolution below the two factors multiply to $i^{2\ell}=1$ for even $\ell$.

*Proof.* Formula (1.3) follows from the standard radial Riesz transform and Lemma 1.1 applied to $H_\ell(i\partial_\xi)$; (1.2) is the inverse transform for the even symbol $|\xi|^{-\alpha}H_\ell(\xi)$, using $\mathcal F^{-1}g=(2\pi)^{-3}\mathcal Fg$ for even $g$. $\square$

### Corollary 1.3 (massless propagator and bubble)
For $s\in(3/4,1)$,
$$\mathcal F^{-1}\bigl(|p|^{-2s}\bigr)(x)=c_{3,s}|x|^{2s-3},
\qquad
c_{3,s}=\frac{\Gamma(\tfrac32-s)}{4^s\pi^{3/2}\Gamma(s)}, \tag{1.4}$$
and the one-loop bubble is
$$\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\frac{1}{|k|^{2s}|q-k|^{2s}}
=c(s)|q|^{-\delta}. \tag{1.5}$$
These are the archived formulas (`smy4pcj4c/m2` Corollary 1.3; `smy4nezdq/m8` Lemma 2.2).

### Theorem 1.4 (two-loop linearized self-energy for every even $\ell$)
Let $P_{\rho,\ell}(p):=|p|^\rho h_\ell(\hat p)=|p|^{\rho-\ell}H_\ell(p)$. In the massless $1$PI two-point function, inserting $P_{\rho,\ell}$ in one of the three propagators of the sunset gives
$$\Sigma^{(2)}_{P_{\rho,\ell}}(p)
=\frac{u^2}{2}K_\ell(\rho,s)\,
|p|^{\rho-2\delta}h_\ell(\hat p), \tag{1.6}$$
where
$$K_\ell(\rho,s)=\frac{\Gamma(\tfrac32-s)^2}{64\pi^3\Gamma(s)^2}\,
\frac{\Gamma\bigl(4s+\tfrac\ell2-3-\tfrac\rho2\bigr)
\Gamma\bigl(\tfrac\rho2-2s+\tfrac{\ell+3}{2}\bigr)}
{\Gamma\bigl(2s+\tfrac\ell2-\tfrac\rho2\bigr)
\Gamma\bigl(\tfrac\rho2-4s+\tfrac{\ell+9}{2}\bigr)}. \tag{1.7}$$
For $\ell=4$ this is exactly `smy4pcj4c/m2` Theorem 2.2. At $s=1$,
$$K_\ell(\rho,1)=\frac{1}{64\pi^2\bigl(1+\tfrac\ell2-\tfrac\rho2\bigr)
\bigl(\tfrac\rho2+\tfrac{\ell-1}{2}\bigr)}, \tag{1.8}$$
in particular $K_4(\rho,1)=1/[16\pi^2(6-\rho)(\rho+3)]$, $K_4(2,1)=1/(320\pi^2)$, $K_4(4,1)=1/(224\pi^2)$.

*Proof.* The proof is the one of `smy4pcj4c/m2` Theorem 2.2 with $H_4$ replaced by $H_\ell$. Set
$$C_0^2P_{\rho,\ell}(k)=|k|^{-4s+\rho-\ell}H_\ell(k)
=|k|^{-\alpha}H_\ell(k),\qquad \alpha=4s+\ell-\rho.$$
By (1.2), its inverse Fourier transform is a constant times $H_\ell(x)|x|^{\alpha-3-2\ell}$; multiplying by the two propagators $c_{3,s}|x|^{2s-3}$ gives $H_\ell(x)|x|^{-\beta}$ with
$$\beta=2\ell+9-\alpha-4s.$$
Applying (1.3) gives $H_\ell(p)|p|^{\beta-3-2\ell}$ and $\beta-3-2\ell=\rho+2-8s=\rho-2\delta$. Simplifying the product of $c_3$'s and $c_{3,s}$ by Gamma identities gives (1.7); the $\ell=4$ specialization is (2.10) of `smy4pcj4c/m2`. The $s=1$ expression follows from $\Gamma(z+1)=z\Gamma(z)$. All steps are checked symbolically in `verify.py`. $\square$

**Asymptotics.** For fixed $s\in(3/4,1]$ and $|\rho|\to\infty$ away from the poles,
$$K_\ell(\rho,s)=O\bigl(|\rho|^{-(6-4s)}\bigr), \tag{1.9}$$
with exponent $6-4s=3-\delta\in[2,3)$. This follows from Stirling's formula; `verify.py` checks the scaled limits numerically.

---

## 2. The linearized anisotropy tower and stability of the WF point

Fix an even $\ell\ge4$ and let $h_\rho$ be the coefficient of $\tfrac12\int\varphi P_{\rho,\ell}(-i\nabla)\varphi$. The linearized mixing operator at two loops and first order in the anisotropy is, in the truncated scheme where only $K_\ell$ is retained,
$$(\mathcal M_\ell h)_\rho
=w(\rho)h_\rho+\frac{g_*^2}{2}K_\ell(\rho+2\delta,s)h_{\rho+2\delta},
\qquad w(\rho)=2s-\rho. \tag{2.1}$$
The second term is the feedback of the homogeneity $\rho+2\delta$ on $\rho$ discovered in `smy4pcj4c/m2`; the sign convention is fixed by writing the 1PI kernel as a downward shift. The operator is triangular on each congruence class $\rho\bmod2\delta$ (in the ordering of decreasing $\rho$). Every finite truncation of it therefore has spectrum equal to the corresponding diagonal entries; the formal eigenvectors of Theorem 2.1 diagonalize the infinite operator in the sense of convergent series. The diagonal is
$$\operatorname{diag}(\mathcal M_\ell)=\{w(\rho)\}_{\rho\in\mathbb R}
=\{2s-\rho\}_{\rho\in\mathbb R}. \tag{2.2}$$

### Theorem 2.1 (eigenvectors of the tower)
For every $\rho_0\in\mathbb R$ the vector $c(\rho_0)$ with
$$c_{\rho_0}=1,\qquad
c_{\rho_0-2n\delta}
=-\frac{g_*^2K_\ell(\rho_0-2(n-1)\delta,s)}{4n\delta}\,
c_{\rho_0-2(n-1)\delta},\quad n\ge1, \tag{2.3}$$
and $c_\rho=0$ for $\rho>\rho_0$, satisfies
$\mathcal M_\ell c=w(\rho_0)c$ formally. The series converges absolutely for every value of the spectral variable: using (1.9),
$$|c_{\rho_0-2n\delta}|\le \frac{(C_sg_*^2/(4\delta))^n}{(n!)^{4-\delta}}
\quad(n\ge1), \tag{2.4}$$
so the eigenvector is entire of order at most $1/(4-\delta)<1$ in $z=|p|^{-2\delta}$.

*Proof.* The eigenvalue equation at row $\rho=\rho_0-2n\delta$ reads
$$(w(\rho_0)-w(\rho_0-2n\delta))c_{\rho_0-2n\delta}
=\frac{g_*^2}{2}K_\ell(\rho_0-2(n-1)\delta,s)c_{\rho_0-2(n-1)\delta}.$$
Since $w(\rho_0)-w(\rho_0-2n\delta)=-2n\delta$, this is (2.3). Rows with $\rho>\rho_0$ have no source and vanish. The bound (2.4) follows from (1.9). $\square$

### Theorem 2.2 (the marginal eigenoperator and its non-admissibility at $s=1$)
Take $\rho_0=2s$, so $w(\rho_0)=0$. At $s=1$ the coefficients of the would-be marginal eigenoperator are explicitly
$$c_0=1,\qquad
c_n=\prod_{j=1}^n\left(-\frac{1}{9\pi^2\,j(j+1)(\tfrac72-j)}\right)
\quad(n\ge1). \tag{2.5}$$
In particular $c_1=-1/(45\pi^2)$, and $c_n<0$ for every $n\ge3$. Consequently, with $z=|p|^{-2}$ and
$$\alpha(z):=\sum_{n\ge0}c_nz^n,$$
one has $\alpha(z)\to-\infty$ as $z\to+\infty$. Therefore the quadratic symbol
$$K_{\rm eff}(p)=|p|^2\bigl[1+\alpha(|p|^{-2})h_4(\hat p)\bigr]$$
is negative for small $|p|$ in every direction with $h_4(\hat p)>0$ (in particular on the coordinate axes, where $h_4=2/5$). Hence the formal marginal anisotropic eigenoperator is not a positive (and a fortiori not a reflection-positive) quadratic kinetic deformation. This is an exact obstruction at $s=1$.

*Proof.* At $s=1$, (1.8) gives
$$K_4(\rho_n,1)=\frac{1}{64\pi^2(n+2)(\tfrac52-n)},
\qquad \rho_n=2-2n.$$
Then (2.3) with $g_*^2=256/9$ becomes
$$c_n=-\frac{1}{9\pi^2n(n+1)(\tfrac72-n)}c_{n-1},$$
which is (2.5). For $n\ge4$ all factors $j(j+1)(\tfrac72-j)$ are negative, and $c_3<0$, so $c_n<0$ for all $n\ge3$. Since infinitely many coefficients are negative, the power series $\sum_{n\ge3}|c_n|z^n$ tends to $+\infty$ as $z\to+\infty$ (all coefficients are positive and not eventually zero), hence $\alpha(z)\to-\infty$. Along the axis $h_4=2/5$, choose $r=|p|$ small enough that $1+\tfrac25\alpha(r^{-2})<0$. $\square$

**Remark 2.3 (generic differential sign pattern).** For general $s$, the signs of $K_\ell(\rho_n,s)$ are given by Gamma-function signs. On the tower
$$B_n=\frac{\ell+3}{2}-s-n\delta,\qquad
D_n=\frac{\ell+9}{2}-3s-n\delta,\qquad D_n-B_n=3-2s\in(1,\tfrac32),$$
and for $n$ large $K_\ell$ has the sign $(-1)^{\lfloor -B_n\rfloor+\lfloor -D_n\rfloor}$. The fractional part of $-B_n$ changes by $\delta$ at each step. For rational $\delta$ the sign pattern is eventually periodic. At $s=1$ it is eventually constant negative and the unboundedness is proved above; at $s=4/5$ and $s=9/10$ the sign patterns are eventually periodic and not alternating (e.g. $+\cdots+-\cdots$), and the corresponding entire functions are unbounded on $\mathbb R_{>0}$ numerically; we state the general rational-$\delta$ case as a verification-level observation, not a theorem beyond $s=1$.

### Corollary 2.4 (cascade of the DGR lattice anisotropy; stable truncation)
The DGR spectral anisotropy is $P_h=P_{2s+2,4}$ (`smy4nezdq/m8` Proposition 1.4; `smy4pcj4c/m3`). Its weights along the tower are
$$w_n=w(2s+2-2n\delta)=-2+2n\delta. \tag{2.6}$$
Thus:
1. For $n<1/\delta$, $w_n<0$; the first $n\le\lfloor1/\delta\rfloor$ generated modes are strictly irrelevant. At rational $s$ with $1/\delta\in\mathbb N$, the mode $n=1/\delta$ is marginal; otherwise the first mode with positive weight is $n=\lfloor1/\delta\rfloor+1$.
2. The finite triangular truncation to modes with $w_n<0$ is linearly stable: every eigenvalue is negative and every generated coefficient converges to $0$ like $e^{w_n\tau}$.
3. The finite truncation with modes $\rho_n\ge2s$ is stable, but the infinite tower is not closed: every eigenvector of a class extends to homogeneities $\rho\to-\infty$, and at $s=1$ the marginal eigenvector fails positivity by Theorem 2.2. Consequently the isotropic WF point is perturbatively stable in the admissible local/anisotropic sector, but the downward cascade into $\rho<2s$ is an IR-singularity obstruction that any non-perturbative argument has to control; it is not by itself a proof of instability of the physical DGR limit.

---

## 3. Exact one-loop kernels and kinetic–quartic mixing

### Lemma 3.1 (bubble with a kinetic-anisotropy insertion)
For $P_{\rho,\ell}=|p|^\rho h_\ell(\hat p)$,
$$\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}
\frac{C_0(k)^2P_{\rho,\ell}(k)}{|k+q|^{2s}}
=L_\ell(\rho,s)\,|q|^{\rho+3-6s}h_\ell(\hat q), \tag{3.1}$$
$$L_\ell(\rho,s)=
\frac{c_{3,s}}{(2\pi)^3}c_3(4s+\ell-\rho)
D_\ell(4s+\ell-\rho-3)\,
c_3(\ell+6+\rho-6s)D_\ell(\ell+3+\rho-6s). \tag{3.2}$$
For $\ell=4$ and $\rho=2s+2$ this simplifies to
$$L_h(s):=L_4(2s+2,s)
=\frac{2^{2s-6}\sin(\pi s)\Gamma(\tfrac92-s)\Gamma(2s-\tfrac12)}
{\pi^2(s-2)(s-1)(2s-5)(2s-3)\Gamma(s+1)}, \tag{3.3}$$
with $L_h(1)=5/256$, $L_h(4/5)=0.0105192482281655\ldots$, $L_h(9/10)=0.0139887532138267\ldots$.

*Proof.* Use $C_0^2P_{\rho,\ell}=|k|^{-4s+\rho-\ell}H_\ell(k)$, (1.2) with $\alpha=4s+\ell-\rho$, multiply by the propagator (1.4), and apply (1.3). The resulting homogeneity is $\rho+3-6s$; for $\rho=2s+2$ it is $5-4s$. The Gamma simplification and the listed values are checked in `verify.py`. $\square$

### Lemma 3.2 (bubble with a harmonic numerator)
$$\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}
\frac{H_\ell(k)}{|k|^{2s}|k+q|^{2s}}
=C_\ell^{\rm num}(s)\,H_\ell(q)|q|^{3-4s}, \tag{3.4}$$
$$C_\ell^{\rm num}(s)=
\frac{c_{3,s}}{(2\pi)^3}c_3(2s)D_\ell(2s-3)\,
c_3(2\ell+6-4s)D_\ell(2\ell+3-4s). \tag{3.5}$$
For $\ell=4$,
$$C_4^{\rm num}(s)=
-\frac{2^{2s-11}(2s-9)(2s-7)\sin(\pi s)\Gamma(\tfrac32-s)\Gamma(2s-\tfrac32)}
{\pi^2(s-3)(s-2)(s-1)\Gamma(s)}, \tag{3.6}$$
with $C_4^{\rm num}(1)=35/1024$, $C_4^{\rm num}(4/5)=0.0707658517167498\ldots$, $C_4^{\rm num}(9/10)=0.0359710796926973\ldots$.

*Proof.* Same convolution argument as in Lemma 3.1, with $\alpha=2s$ and the external harmonic produced by the forward transform. The exact simplification is checked in `verify.py`, where the polynomial integration is also tested against (3.6) and against the scalar bubble (1.5). $\square$

### Theorem 3.3 (one-loop four-point kernels)
In the canonical normalization, the one-loop $1$PI four-point kernel is
$$\Gamma^{(4)}(p_1,\dots,p_4)=-u+\frac{u^2}{2}\sum_{\rm channels}I(q)+O(u^3), \tag{3.7}$$
with $q$ the channel momentum.

1. **Kinetic anisotropy at order $u^2h$.** For $K=K_0+hP_{\rho,\ell}$,
$$\Gamma^{(4)}_{u^2h}(p_i)
=-u^2h\sum_{\rm channels}L_\ell(\rho,s)\,
|q|^{\rho+3-6s}h_\ell(\hat q). \tag{3.8}$$
For the DGR spectral harmonic $P_h=P_{2s+2,4}$ the generated quartic kernel is nonlocal:
$$\Gamma^{(4)}_{u^2h}
=-u^2h\,L_h(s)\sum_{\rm channels}|q|^{5-4s}h_4(\hat q). \tag{3.9}$$
For $s>3/4$ its coefficient dimension is $8s-8<0$; at $s=1$ it is marginal as a nonlocal quartic kernel of homogeneity $1$. No local quartic derivative operator is generated for $s>3/4$.

2. **Local quartic anisotropy at order $uv$.** Let $Q_4(p_1,\dots,p_4)=\sum_{a=1}^4H_4(p_a)$ and $V=u+vQ_4$. In a channel with $q=p_1+p_2$,
$$\int\frac{d^3k}{(2\pi)^3}\frac{Q_4(p_1,p_2,k,-q-k)}
{|k|^{2s}|k+q|^{2s}}
=\bigl(H_4(p_1)+H_4(p_2)\bigr)c(s)|q|^{-\delta}
+2C_4^{\rm num}(s)H_4(q)|q|^{-\delta}. \tag{3.10}$$
Consequently the $uv$ part of $\Gamma^{(4)}$ is
$$\frac{uv}{2}\sum_{\rm channels}\Bigl[
Q_4(p)\,c(s)|q|^{-\delta}
+4C_4^{\rm num}(s)H_4(q)|q|^{-\delta}\Bigr], \tag{3.11}$$
where in the first term we used $Q_4(p)=H_4(p_1)+\cdots+H_4(p_4)$ and the two vertex assignments.

*Proof.* (3.8) follows from expanding each of the two propagators of the bubble to first order in $h$ and using Lemma 3.1; the two terms give $-2hL_\ell$ and the overall $1/2$ of (3.7) gives (3.8). For (3.10), expand $Q_4$ at the first vertex and use Lemma 3.2 for $H_4(k)$ and $H_4(q+k)$; the two terms are equal by $k\mapsto-q-k$. The second term is the same after the other vertex assignment and $k\mapsto-q-k$. $\square$

### Corollary 3.4 (locality of the induced quartic kernels)
At one loop:
- the DGR harmonic $P_h$ generates the nonlocal kernel $|q|^{5-4s}h_4(\hat q)$, homogeneity $5-4s\in(1,2)$;
- the local $Q_4$ generates a kernel with the same homogeneity $7-4s$ as the $Q_4$ counterterm only at $s=3/4$, where $7-4s=4$ and a logarithmic local renormalization is possible;
- for $s>3/4$, $7-4s<4$ and the $H_4(q)|q|^{-\delta}$ term is nonlocal; there is no local $Q_4$ counterterm, in agreement with `smy4pcj4c/m2` Theorem 3.1 and `smy4nezdq/m8` §1.3.

### Lemma 3.5 (tadpole kinetic–quartic mixing)
The one-loop tadpole with one $Q_4$ vertex is
$$\int\frac{d^3k}{(2\pi)^3}\frac{Q_4(p,-p,k,-k)}{|k|^{2s}}
=2H_4(p)\int\frac{d^3k}{(2\pi)^3}\frac{1}{|k|^{2s}}. \tag{3.12}$$
The angular part of $H_4(k)$ integrates to zero. In dimensional regularization the scaleless integral vanishes; in a sharp cutoff $\Lambda$ it equals $4\pi\Lambda^{3-2s}/((2\pi)^3(3-2s))=\Lambda^{3-2s}/[2\pi^2(3-2s)]$. Thus $Q_4$ can generate the local quadratic anisotropy $H_4(p)$ through a power-divergent tadpole; this mixing is scheme-dependent and is not a universal beta function of a marginal coupling.

---

## 4. Nonlinear $u^2h^2$ mixing and the quartic beta functions

### Theorem 4.1 (exact $u^2h^2$ projections)
Let $P_h=|p|^{2s+2}h_4(\hat p)$ and expand the one-loop bubble $C_h(k)C_h(k+q)$ to second order in $h$. Then
$$\int\frac{d^3k}{(2\pi)^3}C_h(k)C_h(k+q)\Big|_{\text{order }h^2}
=|q|^{7-4s}\Bigl[C_0(s)+C_4(s)h_4(\hat q)+\cdots\Bigr], \tag{4.1}$$
where $C_0,C_4$ are given in the Abstract and the dots denote harmonics $\ell\ge6$. Both functions are real, positive on $3/4<s<1$, and satisfy
$$C_0(1)=\frac1{112},\qquad C_4(1)=\frac{639}{73216},$$
$$C_0(s)\sim\frac{877}{72000\,\pi^2(s-\tfrac34)},\qquad
C_4(s)>0,\quad C_4(s)\to+\infty\quad(s\downarrow\tfrac34).$$

*Proof (sketch and exact algorithm).* Write $P_h(k)=|k|^{2s-2}H_4(k)$ and
$$C_h(k)C_h(k+q)=C(k)C(k+q)-h\bigl(C^2P_h(k)C(k+q)+C(k)C^2P_h(k+q)\bigr)
+h^2\bigl(C^3P_h^2(k)C(k+q)+C(k)C^3P_h^2(k+q)+C^2P_h(k)C^2P_h(k+q)\bigr).$$
The $h^2$ term is $2A(q)+B(q)$ with
$$A(q)=\int\frac{d^3k}{(2\pi)^3}\frac{H_4(k)^2}
{|k|^{2s+4}|k+q|^{2s}},\qquad
B(q)=\int\frac{d^3k}{(2\pi)^3}\frac{H_4(k)H_4(k+q)}
{|k|^{2s+2}|k+q|^{2s+2}}.$$
Both integrals are evaluated by the Feynman parametrization
$$\frac1{|k|^{2a}|k+q|^{2b}}
=\frac{\Gamma(a+b)}{\Gamma(a)\Gamma(b)}
\int_0^1du\,\frac{u^{a-1}(1-u)^{b-1}}
{[u|k|^2+(1-u)|k+q|^2]^{a+b}},$$
the shift $k=l-(1-u)q$, and the exact $d=3$ Gaussian/tensor moments
$$\int\frac{d^3l}{(2\pi)^3}\frac{l_{i_1}\cdots l_{i_{2m}}}{(l^2+\Delta)^c}
=\frac{(4\pi)^{-3/2}(\tfrac32)_m\Gamma(c-m-\tfrac32)}
{\Gamma(c)}\Delta^{m+\tfrac32-c}\,
\overline{\hat l_{i_1}\cdots\hat l_{i_{2m}}}.$$
Because the numerator has degree $8$, all $u$-integrals are Beta functions. Summing the finite polynomial gives (4.1); the resulting rational functions are the ones displayed in the Abstract. The $h^2$ kernel is not a local quartic operator: its homogeneity $7-4s$ is non-integer for $s\in(3/4,1)$.

*Exact checks in* `verify.py`: the same Feynman routine reproduces the scalar bubble (1.5) and the archived harmonic bubble (3.6); the projected values at $s=4/5,9/10,99/100$ agree with the closed forms to $10^{-20}$ relative accuracy; the limits at $s=1$ and $s\downarrow3/4$ are checked symbolically. $\square$

### 4.1 A renormalization scheme and one-loop beta functions

We now state the beta functions precisely as one-loop massless renormalized perturbation theory in a fixed scheme. The scheme is:

- The isotropic quartic coupling $g(\mu)$ is defined from the $O(3)$-averaged one-loop four-point kernel at channel momentum $|q|=\mu$ and all three channels at the same scale.
- The local quartic derivative coupling $v(\mu)$ is defined at the $B_3$-symmetric tetrahedral configuration $p_a=\frac\mu2(\pm1,\pm1,\pm1)$, $\prod$ signs $=+1$, normalized by $Q_4(p)$ (so $Q_4=-3\mu^4/5$ and every channel has $|q|=\mu$).
- The kinetic anisotropy $h(\mu)$ denotes the dimensionless coefficient of $P_h$, i.e. $h(\mu)=h_{\rm ph}\mu^2$ with $h_{\rm ph}$ of dimension $-2$; the local quadratic anisotropy $k(\mu)$ is normalized analogously with dimension $2s-4$.

In this scheme the exact one-loop calculations of §§3–4 give
$$\boxed{\ \dot g=\delta g-C(s)g^2+\tfrac32(4-\delta)C_0(s)\,g^2h^2+O(g^3,g^2h^4,gvh)\ } \tag{4.2}$$
with $C(s)=\tfrac32\delta c(s)$, and
$$\boxed{\ \dot v=(4s-7)v-B_v(s)\delta gv+O(v^2,g^2v)\ },\qquad
B_v(s)=\frac{3c(s)-8C_4^{\rm num}(s)}{2}. \tag{4.3}$$
The linearized eigenvalues at $g=g_*$ are
$$\lambda_g=-\delta,\qquad
\lambda_h=-2,\qquad
\lambda_k=2s-4,\qquad
\lambda_v=4s-7-\frac{2\delta B_v(s)}{3c(s)}. \tag{4.4}$$
All are strictly negative on $3/4<s\le1$. At $s=1$:
$$C_0(1)=\frac1{112},\quad A(1)=\frac{9}{224},\quad
B_v(1)=\frac{13}{256},\quad \lambda_v(1)=-\frac{157}{48}.$$
Thus the isotropic WF point is linearly stable in the local $B_3$-invariant anisotropic sector at this order. The nonlinear term $+\tfrac32(4-\delta)C_0g^2h^2$ is positive because $C_0>0$ and $4-\delta\ge3$; it does not create instability.

*Derivation of (4.2) (complete chain rule).* The one-loop $u^2h^2$ contribution to the isotropic four-point coupling is $(3/2)u_0^2h_{\rm ph}^2C_0\mu^{7-4s}=(3/2)u_0^2h_{\rm ph}^2C_0\mu^{4-\delta}$, where $u_0,h_{\rm ph}$ are the bare couplings. Define the renormalized action coupling by $U(\mu)=u_0-\tfrac32c\,u_0^2\mu^{-\delta}-\tfrac32C_0u_0^2h_{\rm ph}^2\mu^{4-\delta}+\cdots$ and $g(\mu)=U(\mu)\mu^{-\delta}$. With $y=u_0\mu^{-\delta}$ and $h=h_{\rm ph}\mu^2$ this is exactly
$$g=y-\tfrac32c\,y^2-\tfrac32C_0y^2h^2+O(g^3),\qquad
\frac{dy}{d\ln\mu}=-\delta y,\quad\frac{dh}{d\ln\mu}=2h .$$
Differentiating and using the inverse relation $y=g+\tfrac32c\,g^2+\tfrac32C_0g^2h^2+O(g^3)$ gives
$$\frac{dg}{d\ln\mu}=-\delta y+3\delta c\,y^2-3(2-\delta)C_0y^2h^2
=-\delta g+\tfrac32\delta c\,g^2+\tfrac32(\delta-4)C_0g^2h^2+O(g^3).$$
(The conversion $y=g+O(g^2)$ is essential: the term $-\delta g$ contributes an additional $-\tfrac32\delta C_0g^2h^2$ on top of the explicit $-3(2-\delta)C_0g^2h^2$ from the $y^2h^2$ term.) Hence $dg/d\tau=-dg/d\ln\mu$ gives (4.2). A symbolic verification of this chain rule is included in `verify.py`. $\square$

*Derivation of (4.3).* At the tetrahedral point, the $uv$ kernel of (3.11) has
$$\sum_{\rm channels}Q_4(p)c|q|^{-\delta}
=3Q_4c\mu^{-\delta},\qquad
\sum_{\rm channels}4C_4^{\rm num}H_4(q)|q|^{-\delta}
=\frac{24}{5}C_4^{\rm num}\mu^4\mu^{-\delta},$$
because $Q_4(p)=-\tfrac35\mu^4$ and each $H_4(q)=\tfrac25\mu^4$. Writing the result as a correction to the $Q_4$ coefficient gives
$$v_R=v-\frac{3c-8C_4^{\rm num}}{2}uv\mu^{-\delta}
=v-B_v(s)uv\mu^{-\delta}.$$
Then $k=v_R\mu^{7-4s}$ and $y=u_0\mu^{-\delta}$ give (4.3) exactly as in the quartic case. $\square$

**Remark 4.2 (scheme dependence).** The coefficients of irrelevant operators are scheme-dependent beyond leading order; the statements (4.2)–(4.4) are exact in the stated scheme and at the displayed order. Within this truncation the sign of $\tfrac32(4-\delta)C_0$ is fixed (it is positive) and all eigenvalues displayed are strictly negative; we do not claim scheme independence beyond the stated order. The leading two-loop kinetic mixing $K_\ell$ is not a local counterterm and is treated separately in §2.

---

## 5. Controlled nonlinear truncation: exact solution and DGR scaling

### Theorem 5.1 (exact nonlinear truncation)
Let $\delta\in(0,1]$, $C,C_0>0$, $A=\tfrac32(4-\delta)C_0>0$, and $B_v\in\mathbb R$. For initial data $g_0>0$, $h_0\in\mathbb R$, $v_0\in\mathbb R$ with $Ah_0^2\le C$, the solution of
$$\dot g=\delta g-Cg^2+Ag^2h^2,\qquad
\dot h=-2h,\qquad
\dot v=(4s-7)v-\delta B_vgv \tag{5.1}$$
is global and satisfies
$$g(\tau)\longrightarrow g_*=\frac{\delta}{C},\qquad
h(\tau)=h_0e^{-2\tau}\longrightarrow0,\qquad
v(\tau)\longrightarrow0. \tag{5.2}$$
The exact solution is the one displayed in the Abstract. In particular, the nonlinear kinetic–quartic mixing does not destabilize the isotropic WF attractor in this truncation.

*Proof.* Put $H(\tau)=C-Ah_0^2e^{-4\tau}$, so $\dot g=g(\delta-H(\tau)g)$ and $y=1/g$ obeys $\dot y=-\delta y+H(\tau)$. With $y_0=1/g_0$,
$$y(\tau)=e^{-\delta\tau}\Bigl[y_0+\frac{C}{\delta}(e^{\delta\tau}-1)
-\frac{Ah_0^2}{\delta-4}(e^{(\delta-4)\tau}-1)\Bigr].$$
Since $\delta<4$ and $Ah_0^2\le C$, $y(\tau)\ge e^{-\delta\tau}y_0>0$ for all $\tau$, and $y(\tau)\to C/\delta$, hence $g\to\delta/C$. The equation for $v$ gives
$$v(\tau)=v_0\exp\Bigl[(4s-7)\tau-\delta B_v\int_0^\tau g(u)\,du\Bigr];$$
since $4s-7<0$ and $g$ is bounded, $v\to0$. $\square$

### Proposition 5.2 (finite tower truncation)
Let $N$ be such that $w_n=-2+2n\delta<0$ for $n=0,\dots,N$ (for the DGR harmonic class $\rho_n=2s+2-2n\delta$). The finite system
$$\dot h_n=w_nh_n+\frac{g_*^2}{2}K_4(\rho_{n-1},s)h_{n-1},
\qquad n=0,\dots,N,\quad h_{-1}=0,$$
has the exact solution $h_n(\tau)\to0$ for every initial data; all eigenvalues $w_n$ are negative. If $N$ is the first index with $w_N\ge0$ and $K_4(\rho_{N-1},s)\ne0$, then a nonzero initial $h_0$ generates a nonzero coefficient $h_N$ at the first relevant/marginal mode. The first crossing is $N=\lfloor1/\delta\rfloor$ if $1/\delta\in\mathbb N$ (marginal) and $N=\lfloor1/\delta\rfloor+1$ otherwise.

*Proof.* The system is triangular; the eigenvalues are $w_n$. The recurrence solution is explicit. The crossing formula follows from $2s+2-2N\delta\le2s\iff N\ge1/\delta$. $\square$

### 5.1 DGR scaling curve
The DGR lattice symbol has the expansion
$$q_\epsilon(k)^{2s}=|k|^{2s}-\frac{s\epsilon^2}{12}|k|^{2s+2}
\Bigl(\frac35+h_4(\hat k)\Bigr)+O(\epsilon^4|k|^{2s+4})$$
(`smy4nezdq/m8` (1.1), Proposition 1.4; `smy4pcj4c/m3` §3). Thus the initial coefficient of $P_h$ is $h_{\rm lat}=-\frac{s}{12}\epsilon^2$, of dimension $-2$, and all local anisotropic quartic/kinetic operators have strictly negative weights (the leading local quartic anisotropy has weight $4s-7\le-3$; the local $H_4$ quadratic operator has weight $2s-4\le-2$). At a fixed physical scale $\mu$,
$$h(\mu)=h_{\rm lat}\mu^2=-\frac{s}{12}(\epsilon\mu)^2\longrightarrow0. \tag{5.3}$$
Therefore in the truncated perturbative flow the DGR curve is attracted to the isotropic WF point. The exact tower of §2 shows, however, that a pure $P_h$ perturbation is not an eigenvector: it generates the downward chain $\rho_n=2s+2-2n\delta$. The first modes with $\rho_n<2s$ are relevant and IR-singular, and the formal marginal eigenvector fails positivity at $s=1$. Hence a non-perturbative proof of $O(3)$ invariance cannot be replaced by the assertion that all anisotropy is irrelevant: one needs uniform control of the infinite downward tower (or a rotation-covariant construction). This report establishes the structural obstruction and the exact coefficients; it does not prove DGR $O(3)$ invariance.

---

## 6. What is proved, what is perturbative, what remains open

**Exact (no perturbative error):**
- Lemma 1.1, Lemma 1.2, Corollary 1.3, Theorem 1.4 (all even $\ell$), including the $s=1$ rational formula (1.8).
- Theorem 2.1, Theorem 2.2, Corollary 2.4 and the sign/positivity obstruction at $s=1$.
- Lemmas 3.1–3.2, Theorem 3.3, Corollary 3.4, Lemma 3.5.
- Theorem 4.1 and the exact values/limits of $C_0,C_4$.
- The finite-dimensional ODE statements of Theorem 5.1 and Proposition 5.2.

**One-loop/two-loop perturbative statements in the stated scheme:**
- The beta functions (4.2)–(4.3), eigenvalues (4.4), and the interpretation of $\mathcal M_\ell$ as the linearized anisotropic RG operator at two loops and first order in $h$.
- The DGR attraction statement (5.3) is perturbative/truncated.

**Open (not claimed):**
- Non-perturbative $O(3)$ invariance of DGR accumulation points.
- Clustering, mass gap, or uniqueness of DGR limits.
- Existence of an interacting local stress tensor.
- Non-perturbative control of the downward homogeneity tower, including whether the $s=1$ positivity obstruction can be cured by nonperturbative effects.
- The exact $V\ge3$ one-insertion coefficients of `smy4pcj4c/m2` remain uncomputed; the present report only uses the exact $K_\ell$ for one insertion.

---

## 7. Deterministic verification

`verify.py` (Python 3, SymPy, mpmath) performs 115 checks, including:

1. The symbolic harmonic derivative identity (Lemma 1.1) and $H_6$ harmonicity.
2. The Fourier inversion product for $\ell=4,6$.
3. The general $K_\ell$ Gamma formula against the convolution product for $\ell=4,6$; the $s=1$ rational formula and the archived $K_4$ values; the $|\rho|^{-(6-4s)}$ asymptotic scaling.
4. The exact $c(s)$, $L_h(s)$, $C_4^{\rm num}(s)$ formulas, their convolution representations, positivity at $s=4/5,9/10,99/100$, and exact limits at $s=1$.
5. The Feynman-parameter integrator: reproduction of the scalar bubble and the harmonic bubble; exact evaluation of the $u^2h^2$ projections $C_0,C_4$ at three $s$ values against the closed forms to $10^{-20}$ relative accuracy; exact limits at $s=1$ and $s\downarrow3/4$.
6. The positivity of $C_0,C_4,A$ and the negativity of $\lambda_v$; exact $s=1$ values $A(1)=9/224$, $B_v(1)=13/256$, $\lambda_v(1)=-157/48$; and the complete symbolic chain-rule verification that $dg/d\ln\mu=-\delta g+\tfrac32\delta c g^2+\tfrac32(\delta-4)C_0g^2h^2$, hence $A=\tfrac32(4-\delta)C_0$.
7. The sharp-cutoff tadpole integral $\int_{|k|<\Lambda}d^3k/(2\pi)^3 k^{-2s}=\Lambda^{3-2s}/[2\pi^2(3-2s)]$ (antiderivative and sample values).
8. The exact nonlinear ODE solution and its $g\to g_*$ limit.
9. The $s=1$ tower: exact $K_n$ formula, recurrence, $c_1=-1/(45\pi^2)$, $c_n<0$ for $3\le n\le39$, $\alpha(1000)<0$, and negativity of $K_{\rm eff}$ on the axis.
10. The first-relevant crossing index for $s=4/5,9/10,1$, and sign certificates for $C_0,C_4$.

The transcript is `verify_output.txt`; it ends with `ALL CHECKS PASSED`.
