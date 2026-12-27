# m5 / d2 — Gap-axis geometry of the Israel–Khan two-rod family near contact

**Status key:** (A) archived input from `results/gr_findings/d1_two_rod/`; (N) new derivation/proposition in this directory; (V) checked by `verify.py` → `verify_output.txt`.

## 1. Setting and archived inputs

Use $G=c=1$ and the static axisymmetric Weyl metric
$$ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big].$$
The two rods are
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2>0,\quad d>0,$$
with $M:=m_1+m_2$ the ADM mass.  The gap (strut) axis is
$$G_d=\{(t,\rho,z,\phi):\rho=0,\ z\in(-d/2,d/2)\}.$$
Introduce the two distances from the inner tips
$$p:=z+\frac d2>0,\qquad q:=\frac d2-z>0,\qquad p+q=d.$$
The inner tips are $p=0$ (left, rod 1) and $q=0$ (right, rod 2).

The following exact facts are **archived inputs (A)** and are not re-proved here:

- the two-rod family and its ADM mass $M=m_1+m_2$ (`report.md` §2);
- on the gap axis $\gamma$ is constant, with
  $$e^{\gamma_{\rm gap}(d)}=\frac{d(d+2M)}{(d+2m_1)(d+2m_2)}<1; \tag{A1}$$
- the conical angle excess is
  $$\frac{\Delta\phi}{2\pi}=e^{-\gamma_{\rm gap}}=1+4P,\qquad P=\frac{m_1m_2}{d(d+2M)}>0. \tag{A2}$$
  We will only use (A1) and the geometric interpretation of $e^{-\gamma_{\rm gap}}$; the tension $P$ itself is not used in any new formula.

## 2. Exact fields on the gap axis and the conical geometry

**Lemma 1 (gap-axis fields; N,V).** On $G_d$,
$$U(0,z)=\frac12\ln\frac{pq}{(p+2m_1)(q+2m_2)},\qquad
e^{2U(0,z)}=\frac{pq}{(p+2m_1)(q+2m_2)}, \tag{1}$$
and $\gamma(0,z)=\gamma_{\rm gap}(d)$ is independent of $z$.  In particular,
$$U\to-\infty\quad (p\to0^+\ \text{or}\ q\to0^+),\qquad
e^{-U(0,z)}=\sqrt{\frac{(p+2m_1)(q+2m_2)}{pq}}. \tag{2}$$

*Proof.*  A single rod on $[a,b]$ has Weyl potential
$U_{[a,b]}=\frac12\ln\frac{R_a+R_b-(b-a)}{R_a+R_b+(b-a)}$.  On the axis to the right of the rod this is $\frac12\ln\frac{z-b}{z-a}$, and to the left it is $\frac12\ln\frac{a-z}{b-z}$.  Applying this to $I_1$ (to its right) and $I_2$ (to its left) gives
$U_1=\frac12\ln\frac{z+d/2}{z+d/2+2m_1}=\frac12\ln\frac{p}{p+2m_1}$,
$U_2=\frac12\ln\frac{d/2-z}{d/2+2m_2-z}=\frac12\ln\frac{q}{q+2m_2}$; adding gives (1).  The Weyl equation $\gamma_z=2\rho U_\rho U_z$ at $\rho=0$ gives $\partial_z\gamma(0,z)=0$; with (A1) this proves constancy. $\square$

**Conical transverse geometry (A,V).**  At fixed $t,z$, the metric transverse to the axis is
$$ds_\perp^2=e^{-2U(0,z)+2\gamma_{\rm gap}}\big[d\rho^2+e^{-2\gamma_{\rm gap}}\rho^2d\phi^2\big].$$
A circle of coordinate radius $\rho$ has proper radius $R=e^{-U(0,z)+\gamma_{\rm gap}}\rho$ and circumference $C=2\pi\rho e^{-U(0,z)}=2\pi e^{-\gamma_{\rm gap}}R$.  Thus the cone angle is $\Delta\phi=2\pi e^{-\gamma_{\rm gap}}$, consistently with (A2).  As $d\to0^+$,
$$\Delta\phi(d)=2\pi\frac{(d+2m_1)(d+2m_2)}{d(d+2M)}
=\frac{4\pi m_1m_2}{Md}\Big[1+O(d)\Big]\longrightarrow+\infty. \tag{3}$$

## 3. Proper length of the gap axis

The proper length of $G_d$ at fixed $t$ is the convergent integral
$$L(d):=\int_{-d/2}^{d/2}e^{\gamma_{\rm gap}-U(0,z)}\,dz
=\int_{-d/2}^{d/2}\sqrt{g_{zz}(0,z)}\,dz. \tag{4}$$

**Theorem 1 (proper length; N,V).**  Put $a=d/2$.
(a) With the substitution $z=a(1-2t)$ followed by $t=\sin^2(\theta/2)$,
$$L(d)=4e^{\gamma_{\rm gap}(d)}\int_0^{\pi/2}
\sqrt{\Big(m_1+\frac d2\cos^2\varphi\Big)\Big(m_2+\frac d2\sin^2\varphi\Big)}\,d\varphi. \tag{5}$$
Equivalently,
$$L(d)=4e^{\gamma_{\rm gap}(d)}\sqrt{m_1m_2}\,
\int_0^{\pi/2}\sqrt{(1+\tfrac d{2m_1}\cos^2\varphi)(1+\tfrac d{2m_2}\sin^2\varphi)}\,d\varphi.$$

(b) Define
$$G(d):=\frac{1+d/(2M)}{(1+d/(2m_1))(1+d/(2m_2))}=\sum_{n=0}^{\infty}g_nd^n, \tag{6}$$
and, for $n\ge0$,
$$I_n:=\sqrt{m_1m_2}\,\frac{\pi}{2}
\sum_{j=0}^{n}\binom{1/2}{j}\binom{1/2}{n-j}
\frac{(2j)!\,(2(n-j))!}{4^n\,j!\,(n-j)!\,n!}\frac{1}{m_1^j\,m_2^{n-j}}. \tag{7}$$
Then the Taylor series of $L$ at $d=0$ is
$$L(d)=\frac{2M}{m_1m_2}\sum_{N=0}^{\infty}
\left(\sum_{j+k=N}g_j\,\frac{I_k}{2^k}\right)d^{N+1}. \tag{8}$$
Its radius of convergence is exactly $2\min(m_1,m_2)$.

(c) In particular,
$$L(d)=\frac{\pi M}{\sqrt{m_1m_2}}\,d\Big[1+\lambda_1d+\lambda_2d^2+\lambda_3d^3+\lambda_4d^4+O(d^5)\Big], \tag{9}$$
where
$$\begin{aligned}
\lambda_1&=-\frac{3m_1^2+2m_1m_2+3m_2^2}{8m_1m_2M},\\
\lambda_2&=\frac{45m_1^2-14m_1m_2+45m_2^2}{256m_1^2m_2^2},\\
\lambda_3&=-\frac{175m_1^4+120m_1^3m_2+114m_1^2m_2^2+120m_1m_2^3+175m_2^4}
{2048m_1^3m_2^3M},\\
\lambda_4&=\frac{11025m_1^4-3500m_1^3m_2+10502m_1^2m_2^2-3500m_1m_2^3+11025m_2^4}
{262144m_1^4m_2^4}.
\end{aligned}$$
For equal masses $m_1=m_2=m$, (9) reduces to
$L=2\pi d\,[1-\frac d{2m}+\frac{19d^2}{64m^2}-\frac{11d^3}{64m^3}+O(d^4)]$.

*Proof.*  Substituting $z=a(1-2t)$ into (4), using (2) with $p=2a(1-t)=d(1-t)$, $q=2at=dt$ and $|dz|=2a\,dt=d\,dt$, gives
$$L=2e^{\gamma_{\rm gap}}\int_0^1
\sqrt{\frac{(m_1+a(1-t))(m_2+at)}{t(1-t)}}\,dt.$$
Then $t=\sin^2(\theta/2)$ gives $dt/\sqrt{t(1-t)}=d\theta$ and
$1-t=\cos^2(\theta/2)$, hence $L=2e^{\gamma_{\rm gap}}\int_0^\pi
\sqrt{(m_1+a\cos^2(\theta/2))(m_2+a\sin^2(\theta/2))}\,d\theta$; setting $\varphi=\theta/2$ yields (5).

For (b), factor $e^{\gamma_{\rm gap}}=d\,\frac{M}{2m_1m_2}G(d)$ (a direct algebraic identity from (A1) and (6)), and set
$p_a=a/m_1=d/(2m_1)$, $q_a=a/m_2=d/(2m_2)$.  The binomial expansion
$$\sqrt{(1+p_a\cos^2\varphi)(1+q_a\sin^2\varphi)}
=\sum_{j,k\ge0}\binom{1/2}{j}\binom{1/2}{k}
p_a^j q_a^k\cos^{2j}\varphi\sin^{2k}\varphi$$
is uniformly convergent for $|p_a|<1$, $|q_a|<1$, and
$$\int_0^{\pi/2}\cos^{2j}\varphi\sin^{2k}\varphi\,d\varphi
=\frac{\pi}{2}\frac{(2j)!(2k)!}{4^{j+k}j!k!(j+k)!}.$$
Collecting powers of $d$ gives (7)–(8).  For $|a|<\min(m_1,m_2)$, both factors under the square root in (5) have modulus bounded away from zero uniformly in $\varphi$, so $I(d)$ is analytic there; hence $L$ is analytic in |d|<2min(m1,m2).  At $d=-2m_1$ (if $m_1\le m_2$), the factor $m_1+a\cos^2\varphi$ vanishes at $\varphi=0$ and the endpoint expansion produces a $\delta\ln\delta$ term ($\delta=a+m_1$), while $e^{\gamma_{\rm gap}}$ has a simple pole in $\delta$ (the numerator $d(d+2M)$ is $-4m_1m_2\ne0$ there); hence the series cannot be continued through $d=-2m_1$.  Thus the radius is exactly $2\min(m_1,m_2)$.  The displayed $\lambda_i$ follow by exact expansion of (8); see `verify.py`.  As a check, the same formula gives $L(d)/d\to1$ as $d\to\infty$ (since $e^{\gamma_{\rm gap}}\to1$ and the integral is asymptotic to $d/4$). $\square$

*Remark.*  Integral (5) is a complete elliptic-type integral with a quartic radical; (7)–(8) give its exact convergent Taylor coefficients at $d=0$ without naming a special-function normalization.

## 4. Kretschmann scalar on the gap axis

The gap axis is a conical singular line; the invariant below is the vacuum-side limit
$K_0(z):=\lim_{\rho\to0^+}R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma}(\rho,z)$ for $z\in(-d/2,d/2)$.  It does not include any distributional curvature at the conical apex.

**Lemma 2 (general axis formula for Weyl metrics; N,V).**  Let $U,\gamma$ solve the vacuum Weyl equations off the axis, with $U(0,z)=u(z)$ and $\gamma(0,z)=g$ locally constant along an axis segment.  Assume $U,\gamma$ are even in $\rho$ there.  Then the vacuum-side Kretschmann scalar at $\rho=0$ is
$$K_0=12\,e^{4(u-g)}\big(2u'(z)^2+u''(z)\big)^2. \tag{10}$$

*Proof.*  The vacuum Weyl equations are
$$U_{\rho\rho}+\frac1\rho U_\rho+U_{zz}=0,\qquad
\gamma_\rho=\rho(U_\rho^2-U_z^2),\qquad
\gamma_z=2\rho U_\rho U_z.$$
Since $U$ is even in $\rho$, write $U=u+u_2\rho^2+O(\rho^4)$; harmonicity at $\rho=0$ gives $4u_2+u''=0$, so $u_2=-u''/4$.  From $\gamma_z(0,z)=0$ we have $\gamma(0,z)=g$, and writing $\gamma=g+\gamma_2\rho^2+O(\rho^4)$, the $\gamma_\rho$ equation gives $\gamma_\rho=-(u')^2\rho+O(\rho^3)$, hence $\gamma_2=-(u')^2/2$.  Thus the 2-jet of the metric at $\rho=0$ is
$$U=u-\tfrac14u''\rho^2+O(\rho^4),\qquad
\gamma=g-\tfrac12(u')^2\rho^2+O(\rho^4). \tag{11}$$
Substituting (11) into the Christoffel and Riemann formulas in coordinates $(t,\rho,z,\phi)$ and taking $\rho\to0^+$:  the isometries $t\mapsto-t$ and $\phi\mapsto-\phi$ force every component with an odd number of $t$ or $\phi$ indices to vanish.  In the orthonormal coframe
$e^{\hat0}=e^u dt$, $e^{\hat1}=e^{-u+g}d\rho$, $e^{\hat2}=e^{-u+g}dz$, $e^{\hat3}=e^{-u}\rho d\phi$,
the only possibly nonzero independent components are the six pairs
$(01),(02),(03),(12),(13),(23)$; direct computation gives, with
$S:=2u'^2+u''$,
$$\begin{aligned}
|R_{\hat0\hat1\hat0\hat1}|&=\tfrac12|S|e^{2u-2g},&
|R_{\hat0\hat2\hat0\hat2}|&=|S|e^{2u-2g},&
|R_{\hat0\hat3\hat0\hat3}|&=\tfrac12|S|e^{2u-2g},\\
|R_{\hat1\hat2\hat1\hat2}|&=\tfrac12|S|e^{2u-2g},&
|R_{\hat1\hat3\hat1\hat3}|&=|S|e^{2u-2g},&
|R_{\hat2\hat3\hat2\hat3}|&=\tfrac12|S|e^{2u-2g}.
\end{aligned} \tag{12}$$
Each independent pair occurs four times in $R_{\hat a\hat b\hat c\hat d}R^{\hat a\hat b\hat c\hat d}$ (the two swaps and their product), so
$$K_0=4\Big(\frac14+1+\frac14+\frac14+1+\frac14\Big)S^2e^{4u-4g}
=12S^2e^{4u-4g}. \qquad\square$$
(The same calculation is performed symbolically in `verify.py`; the pair multipliers are checked to be $[1,4,1,1,4,1]$.)

**Theorem 2 (exact gap-axis Kretschmann; N,V).**  For $p,q>0$, $p+q=d$, define
$$\begin{aligned}
\Phi(p,q;m_1,m_2):={}&8m_1^2m_2^2+4m_1^2m_2(p+q)+4m_1m_2^2(p+q)\\
&+4m_1m_2(p^2+q^2)+2m_1m_2pq+m_1q^3+m_2p^3. \tag{13}
\end{aligned}$$
Then on the gap axis (equivalently $p=z+d/2$, $q=d/2-z$),
$$\boxed{\;
K_0(z)=
\frac{48\,(2m_1+p+q)^4(2m_2+p+q)^4\,\Phi(p,q;m_1,m_2)^2}
{(2m_1+p)^6(2m_2+q)^6(p+q)^4(2m_1+2m_2+p+q)^4}\;}. \tag{14}$$
In particular $K_0(z)>0$ for every $z\in(-d/2,d/2)$.

*Proof.*  From (1), with the fixed-$d$ derivative rule $d/dz=\partial_p-\partial_q$ (because $p=z+d/2$, $q=d/2-z$),
$$2U_z^2+U_{zz}=-\frac{2\Phi(p,q)}{p\,q\,(p+2m_1)^2(q+2m_2)^2}. \tag{15}$$
This is an exact rational identity (checked symbolically).  Also
$$e^{4U}=\frac{p^2q^2}{(p+2m_1)^2(q+2m_2)^2},\qquad
e^{-4\gamma_{\rm gap}}=\frac{(d+2m_1)^4(d+2m_2)^4}{d^4(d+2M)^4},$$
with $d=p+q$.  Substituting (15) and these expressions into (10) gives
$12\cdot 4\,\Phi^2$ times the factors in (14), after cancellation of $p^2q^2$. $\square$

### 4.1 Values at the midpoint and at the inner tips

Evaluating (14) at $p=q=d/2$ and at the two endpoint limits gives closed forms.

**Proposition 3 (special values; N,V).**
$$K_{\rm mid}(d):=K_0(z=0)
=\frac{3072(d+2m_1)^4(d+2m_2)^4\,Q(d)^2}
{d^4(d+4m_1)^6(d+4m_2)^6(d+2M)^4}, \tag{16}$$
where
$$Q(d)=d^3M+20d^2m_1m_2+32dm_1m_2M+64m_1^2m_2^2.$$
For the left inner tip ($p=0,q=d$; $z=-d/2$ approaching from the gap),
$$K_{\rm tip,1}(d):=\lim_{z\to(-d/2)^+}K_0(z)
=\frac{3(2m_1+d)^4\,\Psi_1(d)^2}
{4m_1^6(2m_2+d)^2d^4(2M+d)^4}, \tag{17}$$
$$\Psi_1(d)=8m_1^2m_2^2+4m_1m_2Md+4m_1m_2d^2+m_1d^3.$$
At the right inner tip ($p=d,q=0$; $z\to(d/2)^-$),
$$K_{\rm tip,2}(d)=\frac{3(2m_2+d)^4\,\Psi_2(d)^2}
{4m_2^6(2m_1+d)^2d^4(2M+d)^4}, \tag{18}$$
$$\Psi_2(d)=8m_1^2m_2^2+4m_1m_2Md+4m_1m_2d^2+m_2d^3.$$
For fixed $d>0$, $K_0$ extends continuously to both inner tips; the apparent $p^{-2}$ singularity in (10) cancels in the combination (15).  In particular, at fixed separation there is **no** curvature blow-up on the gap axis at the inner tips.

*Proof.*  Substitution into (14); the ratios to (16)–(18) are verified symbolically to be $1$ in `verify.py`. $\square$

**Near-tip metric behaviour (N,V).**  Although $K_0$ stays finite at a fixed-$d$ tip, the proper-length density diverges integrably there.  From (2) and $q\to d$ as $p\to0^+$,
$$\frac{d\ell}{dz}(z)=e^{\gamma_{\rm gap}-U(0,z)}
\sim e^{\gamma_{\rm gap}}\sqrt{\frac{2m_1(d+2m_2)}{d}}\;p^{-1/2}
\qquad (p\to0^+), \tag{19}$$
and similarly $\sim e^{\gamma_{\rm gap}}\sqrt{(d+2m_1)2m_2/d}\;q^{-1/2}$ at the right tip.  Hence the proper distance from the left tip to any point $p>0$ is
$2e^{\gamma_{\rm gap}}\sqrt{2m_1(d+2m_2)/d}\,\sqrt{p}\,(1+o(1))$, so the endpoint is at finite proper distance and the integral (4) converges.

### 4.2 Uniform near-contact scaling $d\to0$

Write $x:=p/d\in[0,1]$, so $q=d(1-x)$.

**Theorem 4 (uniform curvature blow-up and profile; N,V).**  As $d\to0^+$,
$$K_0\big(p=dx,q=d(1-x)\big)
=\frac{12m_1^2m_2^2}{M^4\,d^4}
\left[1+d\,c_1(x)+O(d^2)\right], \tag{20}$$
uniformly for $x\in[0,1]$, where
$$c_1(x)=\frac{3m_1^2x+m_1m_2-3m_2^2x+3m_2^2}{m_1m_2M}
=\frac{3(m_2+x(m_1-m_2))}{m_1m_2}-\frac{2}{M}. \tag{21}$$
Equivalently, with the tip/midpoint locations,
$$c_1(0)=\frac{m_1+3m_2}{m_1M},\qquad
c_1\!\left(\tfrac12\right)=\frac{3m_1^2+2m_1m_2+3m_2^2}{2m_1m_2M},\qquad
c_1(1)=\frac{3m_1+m_2}{m_2M}. \tag{22}$$
In particular, the leading coefficient $12m_1^2m_2^2/(M^4d^4)$ is independent of the position $x$ on the gap axis (including the two inner-tip limits and the midpoint).  For equal masses $m_1=m_2=m$, $c_1(x)=2/m$ is also $x$-independent.

*Proof.*  Formula (14) with $p=dx$, $q=d(1-x)$ has $d^4K_0$ rational and analytic in $d$ in a neighbourhood of $d=0$ uniformly for $x\in[0,1]$ (all denominators tend to nonzero constants $2m_i$ or $2M$).  At $d=0$, $\Phi(0,0)=8m_1^2m_2^2$ and the factors give the constant $12m_1^2m_2^2/M^4$.  Differentiating $\ln(d^4K_0)$ term by term from (14) at fixed $x$ yields exactly (21); the symbolic expansion is checked in `verify.py`. $\square$

*Details of the first correction.*  With
$f(d,x):=d^4K_0(dx,d(1-x))$, one has
$$\frac{f'(0,x)}{f(0,x)}
=\frac4{2m_1}+\frac4{2m_2}-\frac4{2M}
+2\frac{\Phi'(0,x)}{\Phi(0,x)}
-\frac{6x}{2m_1}-\frac{6(1-x)}{2m_2},$$
where
$\Phi(d,x)=8m_1^2m_2^2+4m_1m_2Md+m_1m_2d^2(4-6x+6x^2)+d^3[m_1(1-x)^3+m_2x^3]$
and $\Phi'(0,x)=4m_1m_2M$.  Simplifying gives (21).

**Corollary 5 (dimensionless and integrated curvature; N,V).**
(a) For every fixed $x\in[0,1]$,
$$\lim_{d\to0^+}K_0(dx,d(1-x))\,L(d)^4=12\pi^4, \tag{23}$$
a mass-independent universal number (combine (9), (20)).
(b) The proper-length integral of the Kretschmann scalar along the gap,
$\mathcal K_{\rm gap}(d):=\int_{G_d}K_0\,d\ell$, satisfies
$$\mathcal K_{\rm gap}(d)
=\frac{12\pi\,(m_1m_2)^{3/2}}{M^3\,d^3}\big[1+O(d)\big]. \tag{24}$$
*Proof.*  (23) is immediate from $K_0=12m_1^2m_2^2/(M^4d^4)(1+O(d))$ uniformly and
$L=\pi M d/\sqrt{m_1m_2}(1+O(d))$.  For (24), insert the uniform expansion (20) into $\int K_0\,d\ell$ and use (9); the leading term is the product of the two leading constants. $\square$

## 5. Numerical verification

`verify.py` uses exact sympy algebra and 80-digit mpmath arithmetic, has no network dependence, and saves its output in `verify_output.txt` (which ends with `ALL CHECKS PASSED`).  It checks:

1. the archived cone-factor identity $e^{-\gamma_{\rm gap}}=1+4P$ and the axis field (1);
2. the symbolic curvature calculation of Lemma 2 (including the pair multipliers $[1,4,1,1,4,1]$);
3. the rational identities (14)–(18) and the expansion (20)–(22);
4. the all-order coefficient formula (7)–(8) and the first five coefficients $\lambda_0,\dots,\lambda_4$;
5. high-precision quadrature: the $z$-integral (4) equals the $\varphi$-integral (5) to $>35$ digits, and the rational $K_0$ equals the derivative formula (10) at three interior points for three parameter sets;
6. the series (9) against quadrature, the limits (20), and the universal product (23).

For orientation, two samples from `verify_output.txt`:
- $(m_1,m_2,d)=(1,2,0.1)$: $L=0.6412750788383900267\ldots$, $K_{\rm mid}=6903.496433927359398\ldots$, $K_{\rm tip,1}=7450.94047524812686\ldots$, $K_{\rm tip,2}=6448.27694851991114\ldots$.
- $(m_1,m_2,d)=(1,1,0.5)$: $L=2.536817793103193629\ldots$, $K_{\rm mid}=27.1926233201061102\ldots$, $K_{\rm tip,1}=K_{\rm tip,2}=31.507201646090535\ldots$.

## 6. Scope, limitations, non-claims

- **Static family only.**  Everything is exact for the neutral Israel–Khan/Bach–Weyl two-rod vacuum family.  No dynamical merger, radiation, numerical relativity, or non-axisymmetric deformation is treated or claimed.
- **Gap axis only.**  The Kretschmann formula (14) is the vacuum-side limit at $\rho=0$ along the strut segment.  It is not the off-axis Kretschmann field, and it does not include the distributional curvature of the conical singularity itself.  The induced horizon geometry is a separate direction (d6); multipoles, light rings, thermodynamics, and Petrov invariants are separate directions (d1,d3,d5,d8).
- **No new physical claims.**  The conical deficit angle and tension are archived inputs (A1)–(2); they are used only to set the geometric context.  Formula (3) is just their $d\to0$ expansion.  No literature-priority claim is made; the Weyl metric and two-rod family are classical (see `sources.md`).
- **What is proved here.**  New material (N): Lemma 1 (gap-axis fields), Theorem 1 (proper length integral, all-order series coefficients, exact convergence radius, first coefficients), Lemma 2 (general axis Kretschmann formula), Theorem 2 (exact two-rod gap-axis Kretschmann rational formula), Proposition 3 (midpoint/tip values and near-tip integrable singularity), Theorem 4 (uniform $d^{-4}$ scaling and first profile correction), Corollary 5 (universal $K L^4$ limit and integrated-curvature divergence).  All are checked symbolically and numerically in `verify.py`.
- **Numerical versus proof.**  Numerical checks are high-precision consistency tests; the proofs are the symbolic/algebraic arguments above and the exact symbolic derivations performed in `verify.py`.
