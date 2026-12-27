# Sharp restricted fractional Hardy inequalities on half-spaces: exact power actions, ground-state remainder, and a dimension-free optimal constant

**Member directory:** `.ultramath/smy3j7b6h/m4/`  
**Scope and status:** rigorous self-contained derivation, with numerical checks. All numbered statements below are proved in full. The results concern the restricted (integral, Fourier-multiplier) fractional Laplacian on a half-space with zero exterior data. No physical interpretation is claimed, and no literature-priority claim is made. The survey `results/fractional_calculus_survey.tex` is used only as background; none of the sharp constants, explicit extremizing ratios, or gap identities below are taken from it.

---

## 1. Definitions, normalizations, spaces, and boundary conditions

Let \(s\in(0,1)\) and \(d\ge 1\). Write \(x=(x',x_d)\in\mathbb R^{d-1}\times\mathbb R\) and
\[
H:=\{x\in\mathbb R^d:x_d>0\},\qquad H^c=\{x\in\mathbb R^d:x_d\le 0\}.
\]
For a tempered distribution \(f\) on \(\mathbb R^d\), with Fourier transform
\[
\widehat f(\xi):=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,
\]
the **restricted (integral) fractional Laplacian** of order \(2s\) is defined by the Fourier multiplier
\[
\widehat{(-\Delta)^s f}(\xi)=|\xi|^{2s}\widehat f(\xi).
\]
For \(u\in C_c^\infty(\mathbb R^d)\) and \(x\in\mathbb R^d\),
\[
(-\Delta)^s u(x)
=c_{d,s}\,\mathrm{PV}\!\int_{\mathbb R^d}\frac{u(x)-u(y)}{|x-y|^{d+2s}}\,dy,
\tag{1.1}
\]
where
\[
c_{d,s}:=\frac{4^s\,\Gamma\!\left(\frac d2+s\right)}{\pi^{d/2}\,|\Gamma(-s)|}
=\frac{4^s s\,\Gamma\!\left(\frac d2+s\right)}{\pi^{d/2}\,\Gamma(1-s)}>0.
\tag{1.2}
\]
In \(d=1\), write \(c_{1,s}=4^s\Gamma(s+\tfrac12)/(\sqrt\pi\,|\Gamma(-s)|)\). The principal value in (1.1) is the symmetric \(\varepsilon\)-ball principal value.

Define the homogeneous quadratic form
\[
Q_s(u):=\int_{\mathbb R^d}|\xi|^{2s}|\widehat u(\xi)|^2\,\frac{d\xi}{(2\pi)^d},
\qquad u\in H^s(\mathbb R^d).
\tag{1.3}
\]
Equivalently,
\[
Q_s(u)=\frac{c_{d,s}}2\iint_{\mathbb R^d\times\mathbb R^d}
\frac{(u(x)-u(y))^2}{|x-y|^{d+2s}}\,dx\,dy,\qquad u\in H^s(\mathbb R^d).
\tag{1.4}
\]
Here \(H^s(\mathbb R^d)\) is the Fourier Sobolev space with norm
\(\|u\|_{H^s}^2=\int(1+|\xi|^2)^s|\widehat u(\xi)|^2\,d\xi/(2\pi)^d\).

The **zero-exterior (restricted) Dirichlet space** on the half-space is
\[
H^s_0(H):=\{u\in H^s(\mathbb R^d):u=0\ \text{a.e. on }H^c\},
\tag{1.5}
\]
equivalently the closure of \(C_c^\infty(H)\) in \(H^s(\mathbb R^d)\). Every \(u\in H^s_0(H)\) is extended by \(0\) to all of \(\mathbb R^d\) before applying (1.1) or (1.4). Thus the boundary condition is the **exterior Dirichlet condition** \(u=0\) on \(H^c\); for \(s>1/2\) this forces the trace on \(\partial H\) to vanish as well, while for \(0<s\le 1/2\) the condition is still meaningful in the form domain even though no continuous trace exists. This operator is the restricted fractional Laplacian, not the spectral fractional Dirichlet Laplacian (the latter is not used in any theorem below).

For \(\alpha\in\mathbb R\) we use the one-sided power notation
\[
x_+^\alpha:=x^\alpha\,\mathbf 1_{(0,\infty)}(x);
\]
for \(d\)-dimensional functions depending only on the distance variable we write
\[
x_{d,+}^\alpha:=x_d^\alpha\,\mathbf 1_{\{x_d>0\}}.
\]
All powers are real powers of positive numbers; no complex branch cut is involved.

**Scaling and dimensional consistency.** If \(u_\lambda(x):=u(\lambda x)\) for \(\lambda>0\), then
\[
Q_s(u_\lambda)=\lambda^{2s-d}Q_s(u),\qquad
\int_H |u_\lambda(x)|^2 x_d^{-2s}\,dx
=\lambda^{2s-d}\int_H |u(x)|^2 x_d^{-2s}\,dx.
\tag{1.6}
\]
Hence the quotient \(Q_s(u)/\int_H |u|^2x_d^{-2s}\,dx\) is scale invariant and all sharp constants below are dimensionless. In physical units, if \(x\) has length \(L\), then \(Q_s\) and \(\int_H|u|^2x_d^{-2s}\,dx\) both have units \(L^{d-2s}\times(\text{amplitude})^2\); every constant stated below is dimensionless.

**Notation for the sharp constants.** We denote
\[
C_+(s):=\frac{\Gamma\!\left(s+\tfrac12\right)^2}{\pi},
\qquad 0<s<1,
\tag{1.7}
\]
and, for \(0<s<1/2\),
\[
C_{\mathrm H}(s):=2^{2s}\frac{\Gamma\!\left(\frac{1+2s}{4}\right)^2}
{\Gamma\!\left(\frac{1-2s}{4}\right)^2}.
\tag{1.8}
\]
The constant \(C_{\mathrm H}(s)\) is the classical whole-line Herbst constant; it appears below only for comparison with the half-space constant \(C_+(s)\).

---

## 2. Exact fractional Laplacian of one-sided powers and the membership threshold

### Lemma 1 (sharp local \(H^s\)-membership threshold for one-sided powers)

Fix \(s\in(0,1)\) and let \(\chi\in C_c^\infty(\mathbb R)\) satisfy \(\chi=1\) in a neighborhood of \(0\). Set
\[
f_\alpha(x):=\chi(x)\,x_+^\alpha,\qquad \alpha>-1.
\]
Then:
1. \(f_\alpha\in H^s(\mathbb R)\) **if and only if**
   \[
   \alpha>s-\frac12.
   \tag{2.1}
   \]
2. At the critical exponent \(\alpha=s-\tfrac12\) the \(H^s\)-seminorm diverges logarithmically: the cross-boundary contribution equals
   \[
   \int_0^\delta x^{2\alpha}\left(\int_{-\infty}^0|x-y|^{-1-2s}\,dy\right)dx
   =\frac{1}{2s}\int_0^\delta x^{2\alpha-2s}\,dx
   =\frac{1}{2s}\log\frac1\delta+O(1)
   \quad(\delta\downarrow0).
   \tag{2.2}
   \]

**Proof.** The integral in (1.4) over \(x\in(0,\delta)\), \(y<0\) is exactly the expression in (2.2), because for \(y<0\),
\[
\int_{-\infty}^0|x-y|^{-1-2s}\,dy=\int_x^\infty z^{-1-2s}\,dz=\frac{1}{2s}x^{-2s}.
\]
It converges at \(0\) iff \(2\alpha-2s>-1\), i.e. iff \(\alpha>s-\frac12\). This proves necessity and the logarithmic divergence at equality.

For sufficiency, assume \(\alpha>s-\tfrac12\), and consider the remaining pieces near \(0\). For \(x,y\in(0,\delta)\) write \(y=xt\). On the region \(\tfrac12<t<2\), the homogeneity gives
\[
\int_0^\delta\int_{x/2}^{2x}\frac{|x^\alpha-y^\alpha|^2}{|x-y|^{1+2s}}\,dy\,dx
=\left(\int_{x/2}^{2x}\ldots\right)\le C_\alpha\int_0^\delta x^{2\alpha-2s}\,dx<\infty.
\]
For \(y\ge 2x\), using \(|x^\alpha-y^\alpha|\le C(x^\alpha+y^\alpha)\) and \(|x-y|\asymp y\), the region \(y\ge2x\) is bounded by
\[
C\int_0^\delta\int_{2x}^\delta \frac{x^{2\alpha}+y^{2\alpha}}{y^{1+2s}}\,dy\,dx
\le C\int_0^\delta y^{2\alpha-2s}\,dy<\infty
\]
(splitting \(\alpha\ge0\) and \(\alpha<0\) gives this bound; in the first case the inner \(x\)-integral contributes a factor \(y\), and in the second case one integrates first in \(y\)). The region \(y\le x/2\) is handled symmetrically. The region away from \(0\) is smooth, so \(f_\alpha\in H^s(\mathbb R)\). \(\square\)

For functions of \(x_d\) with a smooth tangential cutoff, the same computation in the normal variable gives the identical criterion \(\alpha>s-\tfrac12\).

---

### Lemma 2 (exact action on one-sided powers)

Fix \(0<s<1\). For every \(\alpha\in(-1,2s)\), with the gamma expression below interpreted by continuity at its removable singularities, and for all \(x>0\),
\[
\boxed{\ (-\Delta)^s x_+^\alpha(x)=\mathcal C_s(\alpha)\,x^{\alpha-2s}\ }
\tag{2.3}
\]
where, in the generic range \(s\ne\tfrac12\),
\[
\mathcal C_s(\alpha)
=\frac{c_{1,s}\,\Gamma(1-2s)}{2s}
\left(
\frac{\Gamma(1+\alpha)}{\Gamma(1+\alpha-2s)}
+\frac{\Gamma(2s-\alpha)}{\Gamma(-\alpha)}
\right)
\tag{2.4}
\]
with the convention \(1/\Gamma(m)=0\) for \(m=0,-1,-2,\dots\). Equivalently,
\[
\mathcal C_s(\alpha)
=\frac{\Gamma\!\left(s+\tfrac12\right)\Gamma\!\left(\tfrac12-s\right)}{2\pi}
\left(
\frac{\Gamma(1+\alpha)}{\Gamma(1+\alpha-2s)}
+\frac{\Gamma(2s-\alpha)}{\Gamma(-\alpha)}
\right),
\tag{2.5}
\]
and, whenever no denominator vanishes,
\[
\mathcal C_s(\alpha)
=\frac{\Gamma(1+\alpha)}{\Gamma(1+\alpha-2s)}
\frac{\sin\pi(s-\alpha)}{\sin\pi(2s-\alpha)}.
\tag{2.6}
\]
At \(s=\tfrac12\) the continuous limit is particularly simple:
\[
(-\Delta)^{1/2}x_+^\alpha(x)
=\alpha\cot(\pi\alpha)\,x^{\alpha-1},\qquad -1<\alpha<1,\quad x>0,
\tag{2.7}
\]
with \(\alpha\cot(\pi\alpha)\) at \(\alpha=0\) understood as the limit \(1/\pi\).

**Proof.** By translation/dilation covariance, set \(x=1\):
\[
(-\Delta)^s x_+^\alpha(x)
=c_{1,s}x^{\alpha-2s}
I_{s,\alpha},\qquad
I_{s,\alpha}:=\mathrm{PV}\!\int_{\mathbb R}\frac{1-y_+^\alpha}{|1-y|^{1+2s}}\,dy.
\]
First take \(0<s<\tfrac12\), \(0<\alpha<2s\), where the integral is absolutely convergent away from \(y=1\) and locally integrable at \(y=1\). Split at \(y=0,1\):
\[
I_{s,\alpha}=J_-+I_0+I_\infty ,
\]
with
\[
J_-:=\int_{-\infty}^0(1-y)^{-1-2s}\,dy=\frac{1}{2s}.
\]
For the interval \(0<y<1\), integration by parts with \(v=(1-y)^{-2s}/(2s)\) gives
\[
I_0=\int_0^1\frac{1-y^\alpha}{(1-y)^{1+2s}}\,dy
=-\frac{1}{2s}+\frac{\alpha}{2s}\int_0^1y^{\alpha-1}(1-y)^{-2s}\,dy
=-\frac{1}{2s}+\frac{\alpha}{2s}B(\alpha,1-2s).
\tag{2.8}
\]
For \(y>1\), substitute \(t=1/y\):
\[
I_\infty
=\int_1^\infty\frac{1-y^\alpha}{(y-1)^{1+2s}}\,dy
=\int_0^1\frac{t^{2s-1}-t^{2s-1-\alpha}}{(1-t)^{1+2s}}\,dt.
\tag{2.9}
\]
The last integral converges absolutely at \(t=0\) because \(\alpha<2s\), and at \(t=1\) it behaves like \(-\alpha(1-t)^{-2s}\), which is integrable for \(s<\tfrac12\). It is the analytic continuation (regulator \(b=-2s+\varepsilon\), \(\varepsilon\downarrow0\), followed by cancellation of the two endpoint divergences) of
\[
B(2s,-2s)-B(2s-\alpha,-2s)
=0-\frac{\Gamma(2s-\alpha)\Gamma(-2s)}{\Gamma(-\alpha)} ,
\tag{2.10}
\]
where \(B(2s,-2s)=0\) because \(1/\Gamma(0)=0\). Combining (2.8)–(2.10), and using
\(-\Gamma(-2s)=\Gamma(1-2s)/(2s)\) and \(\alpha\Gamma(\alpha)=\Gamma(1+\alpha)\), gives
\[
I_{s,\alpha}
=\frac{\Gamma(1-2s)}{2s}
\left(
\frac{\Gamma(1+\alpha)}{\Gamma(1+\alpha-2s)}
+\frac{\Gamma(2s-\alpha)}{\Gamma(-\alpha)}
\right).
\tag{2.11}
\]
Multiplying by \(c_{1,s}\) yields (2.4).

To pass to \(-1<\alpha<2s\) and to \(\tfrac12\le s<1\), note that the symmetric principal value in (1.1) exists for every \(-1<\alpha<2s\) (near \(y=1\) the odd linear term cancels in the symmetric principal value and the quadratic term is \(O(|y-1|^{1-2s})\), integrable for \(s<1\); near \(y=0\) integrability is \(\alpha>-1\); at infinity integrability is \(\alpha<2s\)). The right-hand side of (2.4)–(2.5) is meromorphic in \((s,\alpha)\) on this connected strip, and the identity holds on the nonempty open set \(0<s<\tfrac12\), \(0<\alpha<2s\), so it extends by analytic continuation; apparent poles are removable (or are limits of the given finite integral) and are interpreted by continuity.

The simplification to (2.5) uses Legendre duplication
\[
\Gamma(1-2s)=2^{-2s}\pi^{-1/2}\Gamma(\tfrac12-s)\Gamma(1-s),
\]
and
\[
\frac{c_{1,s}\Gamma(1-2s)}{2s}
=\frac{\Gamma(s+\tfrac12)\Gamma(\tfrac12-s)}{2\pi}.
\]
Using reflection \(\Gamma(-\alpha)\Gamma(1+\alpha)=-\pi/\sin(\pi\alpha)\) and
\(\Gamma(2s-\alpha)\Gamma(1+\alpha-2s)=\pi/\sin\pi(2s-\alpha)\), one rewrites the bracket as
\[
\frac{\Gamma(1+\alpha)}{\Gamma(1+\alpha-2s)}
\left(1-\frac{\sin\pi\alpha}{\sin\pi(2s-\alpha)}\right),
\]
and the identity \(\sin(2\pi s-\pi\alpha)-\sin\pi\alpha
=2\cos(\pi s)\sin\pi(s-\alpha)\), together with
\(\Gamma(\tfrac12-s)\Gamma(\tfrac12+s)=\pi/\cos(\pi s)\), yields (2.6). The \(s=\tfrac12\) formula follows by taking the limit (or directly from (2.6)):
\[
\mathcal C_{1/2}(\alpha)
=\frac{\Gamma(1+\alpha)}{\Gamma(\alpha)}
\frac{\sin\pi(\tfrac12-\alpha)}{\sin\pi(1-\alpha)}
=\alpha\,\frac{\cos\pi\alpha}{\sin\pi\alpha}
=\alpha\cot(\pi\alpha).
\]
This proves the lemma. \(\square\)

**Remark 1 (exceptional values).** We will use the following exact values:
\[
\mathcal C_s(s)=0,\qquad
\mathcal C_s\!\left(s-\tfrac12\right)=\frac{\Gamma\!\left(s+\tfrac12\right)^2}{\pi}=C_+(s),
\tag{2.12}
\]
for every \(0<s<1\). The first is immediate from \(\sin\pi(s-s)=0\). For the second, (2.6) gives
\[
\mathcal C_s\!\left(s-\tfrac12\right)
=\frac{\Gamma(s+\tfrac12)}{\Gamma(\tfrac12-s)}
\frac{\sin(\pi/2)}{\sin\pi(s+\tfrac12)}
=\frac{\Gamma(s+\tfrac12)}{\Gamma(\tfrac12-s)\cos(\pi s)}
=\frac{\Gamma(s+\tfrac12)^2}{\pi}.
\]
Also, from (2.6) at generic \(\alpha\),
\[
\mathcal C_s(0)=\frac{1}{2s\cos(\pi s)}
\quad(s\ne\tfrac12),
\qquad
\mathcal C_{1/2}(0)=\frac1\pi .
\tag{2.13}
\]

---

### Proposition 3 (sign threshold \(\alpha=s\), non-uniqueness of harmonic powers, and counterexample)

Let \(0<s<\tfrac12\). For every \(0\le\alpha<2s\),
\[
\operatorname{sgn}\mathcal C_s(\alpha)=
\begin{cases}
+1,&0\le\alpha<s,\\
0,&\alpha=s,\\
-1,&s<\alpha<2s.
\end{cases}
\tag{2.14}
\]
Consequently:
1. \((-\Delta)^s x_+^\alpha>0\) on \((0,\infty)\) for \(0\le\alpha<s\), while \((-\Delta)^s x_+^\alpha<0\) on \((0,\infty)\) for \(s<\alpha<2s\). In particular the nonnegative function \(x_+^\alpha\) can have a strictly negative fractional Laplacian.
2. **Exact \(s\)-harmonic power:** \(u_s(x):=x_+^s\) satisfies
   \[
   (-\Delta)^s u_s=0 \quad\text{in }(0,\infty),\qquad u_s=0\text{ on }(-\infty,0].
   \tag{2.15}
   \]
   In \(d\) dimensions, \(u_s(x):=x_{d,+}^s\) likewise satisfies \((-\Delta)^s u_s=0\) in \(H\) and \(u_s=0\) on \(H^c\). Hence the zero-exterior Dirichlet problem \((-\Delta)^su=0\) in \(H\), \(u=0\) on \(H^c\) is **not unique** in any class allowing the growth of \(x_{d,+}^s\): both \(u\equiv0\) and \(u=x_{d,+}^s\) are solutions (and \(u\in H^s_{\mathrm{loc}}(\mathbb R^d)\cap C^\infty(H)\cap C^0(\overline H)\), but \(u\notin H^s(\mathbb R^d)\)).
3. For \(s=\tfrac12\), the explicit harmonic power is
   \[
   (-\Delta)^{1/2}\sqrt{x_+}=0\quad\text{on }(0,\infty),
   \tag{2.16}
   \]
   which is the \(s=\tfrac12\) case of (2.15).

**Proof.** For \(0<s<\tfrac12\) and \(0\le\alpha<2s\), formula (2.6) has:
\(\Gamma(1+\alpha)>0\); \(\Gamma(1+\alpha-2s)>0\) because \(1+\alpha-2s>1-2s>0\); \(\sin\pi(2s-\alpha)\ge0\) because \(2s-\alpha\in(0,2s]\subset(0,1]\) (and is \(>0\) for \(\alpha<2s\)); and \(\sin\pi(s-\alpha)\) is positive for \(\alpha<s\), zero at \(\alpha=s\), and negative for \(s<\alpha<2s\) because \(s-\alpha\in(-s,s]\subset(-\tfrac12,\tfrac12]\). This proves (2.14). The \(s=\tfrac12\) case follows from \(\alpha\cot(\pi\alpha)\) on \(0<\alpha<1\) and the continuous limit at \(\alpha=0\). The \(d\)-dimensional assertion follows because \(x_{d,+}^\alpha\) depends only on \(x_d\): its Fourier transform in \(x'\) is supported at \(\xi'=0\), where \(|\xi|^{2s}=|\xi_d|^{2s}\), so the \(d\)-dimensional operator reduces to the one-dimensional one (or directly integrate the tangential kernel in (1.1) using the beta integral). Finally \(x_{d,+}^s\) vanishes on \(H^c\), is smooth in \(H\), and is locally in \(H^s\) near \(x_d=0\) by Lemma 1 since \(s>s-\tfrac12\); it is not in \(H^s(\mathbb R^d)\) because \(x_d^{2s}\,\mathbf1_{x_d>0}\) is not integrable at \(x_d=\infty\). \(\square\)

---

## 3. Ground-state identity and the sharp half-space Hardy inequality

Let \(h_s\) denote the positive function
\[
h_s(x):=x_{d,+}^{\,s-\frac12}=\left(x_d\right)^{s-\frac12}\mathbf 1_{\{x_d>0\}},
\qquad x=(x',x_d)\in\mathbb R^d,
\tag{3.1}
\]
and set \(C_+(s)=\Gamma(s+\tfrac12)^2/\pi\). Because \(h_s\) depends only on \(x_d\), its Fourier transform in the tangential variable \(x'\) is supported at \(\xi'=0\), where \(|(\xi',\xi_d)|^{2s}=|\xi_d|^{2s}\); hence the \(d\)-dimensional operator acting on \(h_s\) coincides with the one-dimensional operator acting on \(x\mapsto x_+^{s-1/2}\). By Lemma 2 and (2.12), in the principal-value sense on \(H\),
\[
(-\Delta)^s h_s(x)=C_+(s)\,x_d^{-2s}h_s(x),\qquad x_d>0.
\tag{3.2}
\]
Notice that \(h_s>0\) in the interior of \(H\), is locally integrable near \(x_d=0\) (since \(s-\tfrac12>-\tfrac12>-1\)), and is not in \(H^s(\mathbb R^d)\) (indeed its square \(x_d^{2s-1}\) is not integrable at infinity, and by Lemma 1 it is at the borderline). It is therefore a **formal ground state**, not an admissible \(H^s\)-function.

### Theorem 4 (exact ground-state identity on a half-space)

Let \(0<s<1\), \(d\ge1\). For every \(u\in C_c^\infty(H)\) define \(w(x):=u(x)/h_s(x)\) for \(x\in H\) and \(w:=0\) on \(H^c\). Then
\[
\boxed{
Q_s(u)=\int_H h_s(x)w(x)^2\,(-\Delta)^s h_s(x)\,dx
+\frac{c_{d,s}}2\iint_{H\times H}
\frac{h_s(x)h_s(y)\,(w(x)-w(y))^2}{|x-y|^{d+2s}}\,dx\,dy .
}
\tag{3.3}
\]
Consequently,
\[
Q_s(u)=C_+(s)\int_H \frac{|u(x)|^2}{x_d^{2s}}\,dx
+\frac{c_{d,s}}2\iint_{H\times H}
\frac{h_s(x)h_s(y)\,(w(x)-w(y))^2}{|x-y|^{d+2s}}\,dx\,dy\ge
C_+(s)\int_H \frac{|u(x)|^2}{x_d^{2s}}\,dx .
\tag{3.4}
\]
In one dimension \(d=1\), (3.4) reads
\[
Q_s(u)=\int_{(0,\infty)}|\xi|^{2s}|\widehat u(\xi)|^2\,\frac{d\xi}{2\pi}
=\frac{c_{1,s}}2\iint_{0}^{\infty}\frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}\,dx\,dy,
\tag{3.5}
\]
and the same identity holds with \(h_s(x)=x_+^{s-1/2}\).

**Proof.** We use the algebraic identity, valid for arbitrary real numbers \(a,b,p,q\),
\[
(ap-bq)^2=ab(p-q)^2+(a-b)(a p^2-b q^2).
\tag{3.6}
\]
Take \(a=h_s(x)\), \(b=h_s(y)\), \(p=w(x)\), \(q=w(y)\). Since \(u=h_sw\) on all of \(\mathbb R^d\) (both sides vanish on \(H^c\)), and since \(u\in C_c^\infty(H)\) while \(h_s\) is smooth and positive on a neighborhood of \(\operatorname{supp}u\), all integrals below are absolutely convergent. Integrating (3.6) against \(\frac{c_{d,s}}2|x-y|^{-d-2s}\) over \(\mathbb R^d\times\mathbb R^d\) gives
\[
Q_s(u)=I_{\mathrm{rem}}+I_{\mathrm{pot}},
\tag{3.7}
\]
where
\[
I_{\mathrm{rem}}:=\frac{c_{d,s}}2\iint_{\mathbb R^d\times\mathbb R^d}
\frac{h_s(x)h_s(y)(w(x)-w(y))^2}{|x-y|^{d+2s}}\,dx\,dy.
\]
Since \(h_s(x)h_s(y)=0\) unless \(x,y\in H\), the integral reduces to \(H\times H\) and \(I_{\mathrm{rem}}\ge0\).

For the second term, using symmetry under exchange \(x\leftrightarrow y\),
\[
I_{\mathrm{pot}}
:=\frac{c_{d,s}}2\iint_{\mathbb R^d\times\mathbb R^d}
\frac{(h_s(x)-h_s(y))(h_s(x)w(x)^2-h_s(y)w(y)^2)}{|x-y|^{d+2s}}\,dx\,dy.
\]
Expand the numerator and use the antisymmetry of \(h_s(x)-h_s(y)\):
\[
I_{\mathrm{pot}}
=c_{d,s}\int_{\mathbb R^d}h_s(x)w(x)^2
\left(\mathrm{PV}\int_{\mathbb R^d}\frac{h_s(x)-h_s(y)}{|x-y|^{d+2s}}\,dy\right)dx.
\]
(The two cross terms are equal after interchanging \(x,y\).) The inner principal value is \((-\Delta)^s h_s(x)\) by (1.1). Since the outer factor \(h_s(x)\) vanishes for \(x\notin H\), only \(x\in H\) contributes:
\[
I_{\mathrm{pot}}=\int_H h_s(x)w(x)^2(-\Delta)^s h_s(x)\,dx
=C_+(s)\int_H h_s(x)w(x)^2\,x_d^{-2s}h_s(x)\,dx
=C_+(s)\int_H \frac{u(x)^2}{x_d^{2s}}\,dx
\]
by (3.2) and \(h_s w=u\). This proves (3.3)–(3.4). \(\square\)

### Theorem 5 (sharp restricted fractional Hardy inequality on half-spaces)

Let \(0<s<1\) and \(d\ge1\). For every \(u\in H^s_0(H)\),
\[
\boxed{
Q_s(u)\ge C_+(s)\int_H\frac{|u(x)|^2}{x_d^{2s}}\,dx,
\qquad
C_+(s)=\frac{\Gamma\!\left(s+\tfrac12\right)^2}{\pi}.
}
\tag{3.8}
\]
If the right-hand side is infinite, the inequality is trivially true. For every nonzero \(u\in C_c^\infty(H)\) the inequality is strict (Corollary 7 below). The constant \(C_+(s)\) is **sharp** for every \(d\ge1\) and every \(0<s<1\), and it is independent of the dimension \(d\).

**Proof.** The lower bound for \(u\in C_c^\infty(H)\) is (3.4). Let now \(u\in H^s_0(H)\). By the definition (1.5), choose \(u_n\in C_c^\infty(H)\) with \(u_n\to u\) in \(H^s(\mathbb R^d)\). Then \(Q_s(u_n)\to Q_s(u)\) by continuity of the quadratic form. Passing to a subsequence that converges to \(u\) a.e. and using Fatou's lemma,
\[
C_+(s)\int_H\frac{|u(x)|^2}{x_d^{2s}}\,dx
\le C_+(s)\liminf_{n\to\infty}\int_H\frac{|u_n(x)|^2}{x_d^{2s}}\,dx
\le \liminf_{n\to\infty}Q_s(u_n)=Q_s(u).
\]
This proves (3.8). Sharpness is proved in Theorem 6. \(\square\)

---

## 4. Explicit extremizing sequence, exact ratio, and critical failure

### Theorem 6 (sharpness: exact ratio for an explicit family)

Let \(0<s<1\), \(\eta>0\), \(\varepsilon>0\). In one dimension define
\[
v_{\eta,\varepsilon}(x):=x^{s-\frac12+\eta}e^{-\varepsilon x}\,\mathbf 1_{\{x>0\}}.
\tag{4.1}
\]
Then \(v_{\eta,\varepsilon}\in H^s_0((0,\infty))\), and
\[
\boxed{
\frac{Q_s(v_{\eta,\varepsilon})}
{\displaystyle\int_0^\infty |v_{\eta,\varepsilon}(x)|^2x^{-2s}\,dx}
=
\mathcal R_s(\eta):=
\frac{\Gamma\!\left(s+\tfrac12+\eta\right)\Gamma\!\left(s+\tfrac12\right)}
{\sqrt\pi\,\Gamma\!\left(\eta+\tfrac12\right)} ,
}
\tag{4.2}
\]
which is independent of \(\varepsilon>0\). Moreover,
\[
\lim_{\eta\downarrow0}\mathcal R_s(\eta)=C_+(s)=\frac{\Gamma(\tfrac12+s)^2}{\pi},
\tag{4.3}
\]
so \(C_+(s)\) is sharp in \(d=1\).

In \(d\ge1\), fix any nonzero real \(\phi\in C_c^\infty(\mathbb R^{d-1})\) and set \(\phi_L(x'):=\phi(x'/L)\), \(L>0\), and
\[
u_{\eta,\varepsilon,L}(x',x_d):=
v_{\eta,\varepsilon}(x_d)\,\phi_L(x'),\qquad x=(x',x_d)\in H.
\tag{4.4}
\]
Then \(u_{\eta,\varepsilon,L}\in H^s_0(H)\) and
\[
\lim_{L\to\infty}
\frac{Q_s(u_{\eta,\varepsilon,L})}
{\displaystyle\int_H |u_{\eta,\varepsilon,L}(x)|^2x_d^{-2s}\,dx}
=\mathcal R_s(\eta),
\tag{4.5}
\]
so letting \(L\to\infty\) and then \(\eta\downarrow0\) proves sharpness of \(C_+(s)\) in every dimension \(d\ge1\).

**Proof.** **One dimension.** Let \(\alpha:=s-\tfrac12+\eta\). By Lemma 1 (with a smooth cutoff equal to \(1\) near \(0\) and to \(1\) at infinity since \(v\) decays exponentially), \(v_{\eta,\varepsilon}\in H^s(\mathbb R)\) because \(\alpha>s-\tfrac12\).

For \(\xi\in\mathbb R\),
\[
\widehat v(\xi)=\int_0^\infty x^\alpha e^{-(\varepsilon+i\xi)x}\,dx
=\frac{\Gamma(\alpha+1)}{(\varepsilon+i\xi)^{\alpha+1}},
\tag{4.6}
\]
since \(\alpha>-1/2>-1\). Hence, by Plancherel,
\[
Q_s(v)=\frac{\Gamma(\alpha+1)^2}{2\pi}
\int_{\mathbb R}\frac{|\xi|^{2s}}{(\varepsilon^2+\xi^2)^{\alpha+1}}\,d\xi
=\frac{\Gamma(\alpha+1)^2}{\pi}
\int_0^\infty\frac{\xi^{2s}}{(\varepsilon^2+\xi^2)^{\alpha+1}}\,d\xi .
\tag{4.7}
\]
Substituting \(\xi=\varepsilon t\) and using
\[
\int_0^\infty\frac{t^{2s}}{(1+t^2)^{\alpha+1}}\,dt
=\frac12 B\!\left(s+\tfrac12,\alpha+\tfrac12-s\right)
=\frac12 B\!\left(s+\tfrac12,\eta\right),
\tag{4.8}
\]
we obtain
\[
Q_s(v)=\frac{\Gamma(\alpha+1)^2}{2\pi}\,
\varepsilon^{2s-2\alpha-1}\,
B\!\left(s+\tfrac12,\eta\right)
=\frac{\Gamma(\alpha+1)^2}{2\pi}\varepsilon^{-2\eta}\,
B\!\left(s+\tfrac12,\eta\right).
\tag{4.9}
\]
On the other hand,
\[
\int_0^\infty x^{2\alpha-2s}e^{-2\varepsilon x}\,dx
=(2\varepsilon)^{-(2\alpha-2s+1)}\Gamma(2\alpha-2s+1)
=2^{-2\eta}\varepsilon^{-2\eta}\Gamma(2\eta).
\tag{4.10}
\]
Taking the quotient of (4.9) and (4.10),
\[
\frac{Q_s(v)}{\int_0^\infty x^{2\alpha-2s}e^{-2\varepsilon x}\,dx}
=
\frac{\Gamma(\alpha+1)^2}{2\pi}\,
\frac{B(s+\tfrac12,\eta)}{2^{-2\eta}\Gamma(2\eta)}.
\]
Using \(B(s+\tfrac12,\eta)=\Gamma(s+\tfrac12)\Gamma(\eta)/\Gamma(s+\tfrac12+\eta)\) and Legendre duplication
\[
\Gamma(2\eta)=2^{2\eta-1}\pi^{-1/2}\Gamma(\eta)\Gamma(\eta+\tfrac12),
\]
this simplifies to (4.2). Notice that every factor of \(\varepsilon\) cancels, so the ratio is independent of \(\varepsilon\). Letting \(\eta\downarrow0\),
\[
\mathcal R_s(\eta)\longrightarrow
\frac{\Gamma(s+\tfrac12)\Gamma(s+\tfrac12)}
{\sqrt\pi\,\Gamma(\tfrac12)}
=\frac{\Gamma(s+\tfrac12)^2}{\pi}=C_+(s),
\]
which proves (4.3).

**Higher dimensions.** For \(u(x',x_d)=v(x_d)\phi_L(x')\), the Hardy denominator factorizes:
\[
\int_H |u|^2x_d^{-2s}\,dx
=\left(\int_0^\infty |v(x_d)|^2x_d^{-2s}\,dx_d\right)
\left(\int_{\mathbb R^{d-1}}|\phi_L(x')|^2\,dx'\right)
=L^{d-1}\|\phi\|_2^2\int_0^\infty |v|^2x_d^{-2s}\,dx_d .
\tag{4.11}
\]
For the quadratic form, Plancherel gives
\[
Q_s(u)=L^{d-1}\int_{\mathbb R}\left[
\frac1{(2\pi)^{d-1}}\int_{\mathbb R^{d-1}}
\left(\frac{|\xi'|^2}{L^2}+\xi_d^2\right)^s
|\widehat\phi(\xi')|^2\,d\xi'
\right]|\widehat v(\xi_d)|^2\,\frac{d\xi_d}{2\pi},
\tag{4.12}
\]
after the change of variables \(\xi'=\xi'/L\), because
\(\widehat{\phi_L}(\xi')=L^{d-1}\widehat\phi(L\xi')\). As \(L\to\infty\), the bracket converges pointwise to
\[
\left(\frac1{(2\pi)^{d-1}}\int_{\mathbb R^{d-1}}|\widehat\phi(\xi')|^2\,d\xi'\right)|\xi_d|^{2s}
=\|\phi\|_2^2\,|\xi_d|^{2s}
\]
by Parseval. Dominated convergence is justified by
\[
\left(\frac{|\xi'|^2}{L^2}+\xi_d^2\right)^s
\le (|\xi'|^2+\xi_d^2)^s
\le C_s(|\xi'|^{2s}+|\xi_d|^{2s}),
\]
since \(\phi\in C_c^\infty\) gives \(\widehat\phi\) rapidly decaying, and
\(\widehat v(\xi_d)=O(|\xi_d|^{-\alpha-1})\) at infinity while \(\alpha>s-\tfrac12\) makes \(|\xi_d|^{2s}|\widehat v|^2\) integrable. Therefore
\[
\lim_{L\to\infty}Q_s(u)
=\|\phi\|_2^2\,L^{d-1}Q_s(v)
\]
(compare (4.11)), and (4.5) follows. \(\square\)

### Corollary 7 (non-attainment on \(C_c^\infty\) and critical endpoint failure)

1. For every \(0<s<1,d\ge1\), no nonzero \(u\in C_c^\infty(H)\) attains equality in (3.8). Indeed, equality in (3.4) forces the nonnegative double integral to vanish; since \(h_s>0\) on \(H\), this forces \(w\) to be constant on \(H\) (the difference \(w(x)-w(y)\) vanishes for a.e. \(x,y\in H\), so \(w=\mathrm{const}\) a.e.). But \(u\in C_c^\infty(H)\) implies \(w=u/h_s\) is compactly supported away from \(x_d=0\), hence the constant is \(0\), and \(u=0\).
2. The formal ground-state profile \(h_s=x_{d,+}^{s-1/2}\) is not in \(H^s(\mathbb R^d)\): by Lemma 1 it sits exactly at the critical exponent \(\alpha=s-\tfrac12\), and its square is not integrable at \(x_d=\infty\). Thus the natural Euler–Lagrange optimizer is not an admissible test function; the sharp constant is reached only by the concentrating family (4.4) with \(\eta\downarrow0\).
3. At the critical exponent \(\alpha=s-\tfrac12\), the local \(H^s\)-seminorm diverges logarithmically as in (2.2), while every \(\eta>0\) in (4.4) gives an admissible function in \(H^s_0(H)\).

**Proof.** Statements (1) and (2) follow from (3.4), Lemma 1 and (3.1). Statement (3) is Lemma 1(2). \(\square\)

---

## 5. Comparison with the whole-line constant in one dimension

For \(d=1\) and \(0<s<1/2\), the whole-line sharp Hardy constant is the classical Herbst constant (1.8). The half-space constant \(C_+(s)\) is strictly larger; here is an exact derivation of the gap using the same ground-state method.

### Proposition 8 (whole-line even power action and exact gap)

Let \(0<s<1/2\) and \(-1<\alpha<2s\). For \(x\ne0\),
\[
(-\Delta)^s|x|^\alpha(x)=\mathcal E_s(\alpha)\,|x|^{\alpha-2s},
\tag{5.1}
\]
where
\[
\mathcal E_s(\alpha)
=c_{1,s}\left[
I_{s,\alpha}^{\mathrm{tot}}
-\frac{\Gamma(1+\alpha)\Gamma(2s-\alpha)}{\Gamma(2s+1)}
\right],
\tag{5.2}
\]
with \(I_{s,\alpha}^{\mathrm{tot}}\) the full-line integral computed in (2.11) (note that \(I_{s,\alpha}^{\mathrm{tot}}\) is the integral over all \(y\in\mathbb R\) of \((1-y_+^\alpha)/|1-y|^{1+2s}\), while (5.1) pairs the two sides \(y>0\) and \(y<0\)).
At \(\alpha=s-\tfrac12\),
\[
\mathcal E_s\!\left(s-\tfrac12\right)
=C_{\mathrm H}(s)
=2^{2s}\frac{\Gamma\!\left(\frac{1+2s}{4}\right)^2}
{\Gamma\!\left(\frac{1-2s}{4}\right)^2}>0,
\tag{5.3}
\]
and
\[
\boxed{
C_+(s)-C_{\mathrm H}(s)
=\frac{4^s\,s\,\Gamma\!\left(s+\tfrac12\right)^3}
{\sqrt\pi\,\Gamma(1-s)\,\Gamma(2s+1)}
>0.
}
\tag{5.4}
\]
Consequently, for every \(u\in H^s_0((0,\infty))\subset H^s(\mathbb R)\),
\[
Q_s(u)\ge C_{\mathrm H}(s)\int_0^\infty\frac{|u(x)|^2}{x^{2s}}\,dx,
\tag{5.5}
\]
and the half-space constant \(C_+(s)\) is strictly larger than the whole-line lower bound (5.5).

**Proof.** At \(x=1\), integration over the two half-lines of the even profile \(y\mapsto|y|^\alpha\) gives
\[
(-\Delta)^s|x|^\alpha(1)
=c_{1,s}\int_0^\infty (1-y^\alpha)
\left[(1-y)^{-1-2s}+(1+y)^{-1-2s}\right]dy
=:c_{1,s}I_{\mathrm{even}}.
\]
Write \(I_{\mathrm{even}}=A+B\), where
\[
A:=\int_0^\infty\frac{1-y^\alpha}{(1-y)^{1+2s}}\,dy
=I_{s,\alpha}^{\mathrm{tot}}-\frac1{2s}
\]
(the subtraction removes the \(y<0\) contribution \(J_-=1/(2s)\) from (2.11)), and
\[
B:=\int_0^\infty\frac{1-y^\alpha}{(1+y)^{1+2s}}\,dy.
\]
Substituting \(y=t/(1-t)\), \(t\in(0,1)\), gives
\[
B=\int_0^1\left[(1-t)^{2s-1}-t^\alpha(1-t)^{2s-1-\alpha}\right]dt
=\frac1{2s}-\frac{\Gamma(1+\alpha)\Gamma(2s-\alpha)}{\Gamma(2s+1)}.
\]
Adding \(A+B\) yields (5.2). At \(\alpha=s-\tfrac12\), using (2.11) for \(I^{\mathrm{tot}}\),
\[
I^{\mathrm{tot}}_{s,s-1/2}
=\frac{\Gamma(1-2s)\Gamma(s+\tfrac12)}{s\,\Gamma(\tfrac12-s)},
\]
and hence
\[
I_{\mathrm{even}}
=\frac{\Gamma(1-2s)\Gamma(s+\tfrac12)}{s\,\Gamma(\tfrac12-s)}
-\frac{\Gamma(s+\tfrac12)^2}{\Gamma(2s+1)}.
\]
Multiplying by \(c_{1,s}\) and simplifying with duplication gives
\[
\mathcal E_s(s-\tfrac12)
=C_+(s)-T(s),
\qquad
T(s):=\frac{4^s\,s\,\Gamma(s+\tfrac12)^3}
{\sqrt\pi\,\Gamma(1-s)\,\Gamma(2s+1)}.
\]
Using \(\Gamma(2s+1)=2^{2s}\pi^{-1/2}\Gamma(s+\tfrac12)\Gamma(s+1)\) and
\(\Gamma(s+1)\Gamma(1-s)=s\pi/\sin(\pi s)\), one finds
\[
\frac{T(s)}{C_+(s)}=\sin(\pi s),
\qquad\text{so}\qquad
\mathcal E_s(s-\tfrac12)=C_+(s)(1-\sin\pi s).
\]
Now let \(A=\frac{1+2s}{4}\), \(B=\frac{1-2s}{4}\) (so \(A+B=\tfrac12\), \(s+\tfrac12=2A\)). By Legendre duplication and reflection,
\[
\Gamma(s+\tfrac12)
=2^{s-1/2}\pi^{-1/2}\Gamma(A)\Gamma(A+\tfrac12)
=2^{s-1/2}\sqrt\pi\,\frac{\Gamma(A)}{\Gamma(B)\sin(\pi B)},
\]
and \(\sin^2(\pi B)=\sin^2(\tfrac\pi4-\tfrac{\pi s}{2})=(1-\sin\pi s)/2\). Hence
\[
\mathcal E_s(s-\tfrac12)
=\frac{\Gamma(s+\tfrac12)^2}{\pi}(1-\sin\pi s)
=2^{2s}\frac{\Gamma(A)^2}{\Gamma(B)^2}
=2^{2s}\frac{\Gamma\!\left(\frac{1+2s}{4}\right)^2}
{\Gamma\!\left(\frac{1-2s}{4}\right)^2}
=C_{\mathrm H}(s).
\]
This proves (5.3). Comparing this with \(\mathcal E_s=C_+(s)-T(s)\), and using
\(T(s)=C_+(s)\sin\pi s\), gives (5.4).

Finally, apply the ground-state identity (3.3) on \(\mathbb R\) with the even positive formal ground state \(h_{\mathrm{ev}}(x)=|x|^{s-1/2}\) and with \(u\in C_c^\infty(\mathbb R\setminus\{0\})\); the same algebra as in Theorem 4 gives
\[
Q_s(u)=\int_{\mathbb R}h_{\mathrm{ev}}w^2(-\Delta)^s h_{\mathrm{ev}}\,dx
+\frac{c_{1,s}}2\iint_{\mathbb R^2}\frac{h_{\mathrm{ev}}(x)h_{\mathrm{ev}}(y)(w(x)-w(y))^2}{|x-y|^{1+2s}}\,dx\,dy
\ge C_{\mathrm H}(s)\int_{\mathbb R}\frac{|u|^2}{|x|^{2s}}\,dx.
\]
Approximating a general \(u\in H^s(\mathbb R)\) by cutoff functions and passing to the limit gives (5.5). For \(u\in H^s_0((0,\infty))\), \(u=0\) on \((-\infty,0)\), so \(\int_{\mathbb R}|u|^2/|x|^{2s}=\int_0^\infty|u|^2/x^{2s}\). \(\square\)

**Remark 2 (why \(C_+(s)>C_{\mathrm H}(s)\)).** In \(d=1\), the restricted half-space form \(Q_s\) is the full-line Gagliardo form of the zero extension, so it contains both the interior interactions on \((0,\infty)\) and the exterior cross interactions between \((0,\infty)\) and \((-\infty,0)\). The whole-line Herbst bound uses both half-lines as independent variables and therefore cannot see the Dirichlet restriction; the exact positive gap (5.4) quantifies the cost of setting \(u=0\) on the negative half-line.

---

## 6. Endpoint values and consistency checks

### Proposition 9 (endpoint and \(s=\tfrac12\) values)

The sharp constant (1.7) satisfies
\[
C_+(0+):=\lim_{s\downarrow0}C_+(s)=1,
\qquad
C_+(1-):=\lim_{s\uparrow1}C_+(s)=\frac{\Gamma(\tfrac32)^2}{\pi}=\frac14,
\qquad
C_+(\tfrac12)=\frac1\pi .
\tag{6.1}
\]
Thus the formula interpolates between the formal \(s=0\) value \(1\) (where \(Q_0=\|u\|_2^2\) and the weight is \(1\)) and the classical one-dimensional Hardy constant \(1/4\) at \(s=1\).

**Proof.** Put \(s\to0^+\): \(\Gamma(s+\tfrac12)^2/\pi\to\Gamma(\tfrac12)^2/\pi=1\). Put \(s\to1^-\): \(\Gamma(s+\tfrac12)^2/\pi\to\Gamma(\tfrac32)^2/\pi=(\sqrt\pi/2)^2/\pi=1/4\). At \(s=\tfrac12\): \(\Gamma(1)^2/\pi=1/\pi\). \(\square\)

---

## 7. Numerical verification

The script [`verify_hardy.py`](verify_hardy.py) uses `mpmath` with 60 decimal digits and saves its full output in [`verification_output.txt`](verification_output.txt). It performs the following independent checks.

1. **Direct principal-value quadrature versus formula (2.3)–(2.6).** For a grid of \((s,\alpha)\) covering \(s<1/2\), \(s=1/2\), \(s>1/2\), positive, negative, and critical \(\alpha=s\) and \(\alpha=s-\tfrac12\), the direct symmetric principal-value integral in (2.4) is evaluated and compared with the closed form. The maximum absolute error in the saved run is \(2.8\times10^{-27}\) (the largest entry is at \(s=0.9\), where the integral is closest to the upper endpoint \(\alpha=2s\)).
2. **Ground-state constant (1.7).** Comparing the direct integral at \(\alpha=s-\tfrac12\) with \(\Gamma(s+\tfrac12)^2/\pi\) for \(s\in\{0.05,0.1,0.25,0.4,0.5,0.6,0.75,0.9,0.95\}\) gives maximum absolute error \(2.7\times10^{-14}\) in the saved run.
3. **Test function \(e^{-x}\).** For \(s=0.1,0.25,0.4\), the exact Fourier quotient \(Q_s(e^{-x})/\int_0^\infty e^{-2x}x^{-2s}dx\) is \(0.7862288866\ldots\), \(0.5641895835\ldots\), \(0.4048565139\ldots\), respectively. Each is strictly larger than \(C_+(s)=0.7059137827\ldots\), \(0.4779887975\ldots\), \(0.3634994822\ldots\), as required by (3.8).
4. **Sharpness family (4.2).** The exact ratio \(\mathcal R_s(\eta)\) is recorded for \(s=0.25,0.5,0.8\) and \(\eta=1,0.5,0.1,0.01,10^{-4},10^{-8}\); it decreases to \(C_+(s)\). For example at \(s=0.25\), \(\mathcal R_s(10^{-8})=0.47798880168\ldots\), differing from \(C_+(0.25)=0.47798879749\ldots\) by \(4.2\times10^{-9}\). Independence of \(\varepsilon\) is checked directly from (4.9)–(4.10) for \(\varepsilon=0.5,1,2\).
5. **Whole-line comparison.** Direct evaluation of the even power action (5.2) at \(\alpha=s-\tfrac12\) for \(s=0.1,0.25,0.4,0.45\) agrees with \(C_{\mathrm H}(s)\) in (5.3) to at most \(1.2\times10^{-13}\), and the gap identity (5.4) is verified algebraically/numerically to the same precision.
6. **Critical logarithmic divergence.** The exact cross-boundary term \((2s)^{-1}\log(1/\delta)\) from (2.2) is tabulated for decreasing \(\delta\); the values (for \(s=0.25\): \(9.2103\ldots,18.4207\ldots,36.8414\ldots,73.6827\ldots\) at \(\delta=10^{-2},10^{-4},10^{-8},10^{-16}\)) confirm the logarithmic divergence.
7. **Endpoint limits (6.1)** are tabulated for \(s\) from \(0.001\) to \(0.999\).

These numerical checks are consistency checks only; all stated identities and inequalities are proved analytically in Sections 2–6.

---

## 8. Open points

1. **Bounded intervals.** On a bounded interval \((0,L)\) with zero exterior data there are two boundary components; the exact sharp constant for \(\int_0^L|u|^2\operatorname{dist}(x,\{0,L\})^{-2s}dx\) is not given by a single power ground state, and no closed formula is obtained here. The half-space theorem gives a lower bound by localization, but its sharpness on bounded intervals is not addressed.
2. **Existence of a genuine \(H^s_0(H)\) extremizer.** We proved non-attainment on \(C_c^\infty(H)\) and identified the non-admissible formal ground state \(x_{d,+}^{s-1/2}\). Whether the infimum over the whole space \(H^s_0(H)\) (with finite weighted norm) could be attained by a non-smooth function is not settled here; the concentrating family (4.4) shows that any such extremizer would have to concentrate at the boundary at \(x_d=0\) and escape at infinity.
3. **Critical logarithmic Hardy inequality.** At the endpoint \(\alpha=s-\tfrac12\) the power is not in \(H^s\); a sharp Hardy inequality with a logarithmic correction at this endpoint is not derived here.
4. **Comparison with the censored/regional form.** The classical Bogdan–Dyda sharp constant on half-spaces concerns the censored Dirichlet form \(\frac12\iint_{H\times H}\), not the restricted form (1.4) containing exterior cross interactions. We did not derive a comparison between the censored constant and \(C_+(s)\) in \(d\ge2\); the \(d=1\) whole-line comparison is Proposition 8.
5. **Higher-order operators.** The analysis is restricted to \(0<s<1\) (order \(0<2s<2\)). Sharp Rellich-type inequalities for higher powers \((-\Delta)^m\) or fractional \(s>1\) with exterior Dirichlet conditions are not treated.
6. **Weighted and non-translation-invariant variants.** Hardy inequalities with weights other than \(x_d^{-2s}\), with magnetic fields, or for variable-order/general Lévy kernels are outside the scope of this report.
7. **Spectral fractional Laplacian on a half-line.** The spectral Dirichlet fractional Laplacian on \((0,\infty)\) (sine transform, \(H^s\) form with trace condition) has a different quadratic form; its sharp Hardy constant is not determined here.

---

## References

See [`references.md`](references.md) for the separation between classical/prior results and the results derived in this report.
