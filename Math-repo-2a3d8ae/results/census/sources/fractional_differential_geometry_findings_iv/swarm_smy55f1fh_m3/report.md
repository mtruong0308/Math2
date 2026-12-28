# Riemann–Liouville and Hadamard fractional parallel transport: singular endpoint obstruction and exact cocycle/gauge defects

**Member:** `m3` — **swarm:** `smy55f1fh` — **direction:** `d3` (P2).

**Status.** Complete, self-contained no-go result with explicit constants and a deterministic verification script (`verify.py`, saved output in `verify_output.txt`). No literature-priority claim is made.

---

## 0. Result in one paragraph

Along a bundle path, replace ordinary parallel transport by either the plain Riemann–Liouville (RL) equation
\[
D_{0+}^{\mathrm{RL},\alpha}U(t)=-\kappa A(t)U(t),\qquad 0<\alpha<1,\quad \kappa>0,
\]
or the natural Hadamard equation on a positive parameter interval,
\[
D_{a+}^{\mathrm H,\alpha}U(t)=-\kappa\,tA(t)\,U(t),\qquad 0<a<b,\quad \kappa>0.
\]
First, neither equation admits a bounded continuous solution with endpoint identity \(U(0)=I\) (respectively \(U(a)=I\)); in fact the only bounded continuous solution of either homogeneous equation is \(U\equiv0\). The obstruction is the nonzero singular term \(t^{-\alpha}U(0)/\Gamma(1-\alpha)\) in the RL derivative, equivalently \(x^{-\alpha}U(a)/\Gamma(1-\alpha)\) with \(x=\log(t/a)\) for Hadamard.

Second, the unique singular fundamental solution with fractional initial weight \(I\) can be normalized to a finite endpoint value \(I\). For RL it is
\[
U(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)}I
-\frac{\kappa}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}A(s)U(s)\,ds,
\qquad
\widehat U(t):=\Gamma(\alpha)t^{1-\alpha}U(t),
\quad \widehat U(0)=I,
\]
and for constant \(A(t)\equiv A_0\),
\[
U(t)=t^{\alpha-1}E_{\alpha,\alpha}(-\kappa t^\alpha A_0),\qquad
\widehat U(t)=\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa t^\alpha A_0).
\]
The normalized transport still fails both the re-anchored cocycle law and time-dependent gauge covariance, with exact leading defects:
\[
\widehat U_{A_0}(t+s)-\widehat U_{A_0}(s)\widehat U_{A_0}(t)
=-\kappa c_\alpha\bigl((t+s)^\alpha-t^\alpha-s^\alpha\bigr)A_0+O((t+s)^{2\alpha}),
\]
and, under the pure gauge transformation from \(A=0\) to \(A'=X\) via \(g(t)=e^{tX}\),
\[
t^{-\alpha}\bigl(\widehat U_X(t)-e^{-tX}\bigr)\xrightarrow[t\downarrow0]{}
-\kappa c_\alpha X\ne0,
\qquad c_\alpha:=\frac{\Gamma(\alpha)}{\Gamma(2\alpha)}>0.
\]
At \(t=s\) the cocycle coefficient is \(-\kappa c_\alpha(2^\alpha-2)A_0\ne0\) because \(2^\alpha<2\). Hadamard transport has identical defects in the logarithmic variable \(x=\log(t/a)\), after the change \(g(x)=U(ae^x)\). All obstructions vanish at \(\alpha=1,\ \kappa=1\), where both equations reduce to ordinary parallel transport.

---

## 1. Conventions and definitions

Let \(\mathbb K=\mathbb R\) or \(\mathbb C\), \(d\ge 1\), and let \(A(t)\in\mathrm{Mat}_d(\mathbb K)\) be the pullback connection coefficient along a path in a local frame, with the convention of archived Part II:
\[
\nabla_{\dot\gamma}\mathcal V=e(t)\bigl(\dot v(t)+A(t)v(t)\bigr).
\]
For \(\alpha\in(0,1)\) and \(\beta>0\), define the RL integral
\[
(I_{0+}^{\beta}f)(t)=\frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds.
\]
For \(f\in L^1(0,T)\) such that \(I_{0+}^{1-\alpha}f\) is absolutely continuous on \([0,T]\), define
\[
D_{0+}^{\mathrm{RL},\alpha}f(t)
  =\frac{d}{dt}\,(I_{0+}^{1-\alpha}f)(t).
\tag{1.1}
\]
We use the standard semigroup \(I_{0+}^{\beta}I_{0+}^{\gamma}=I_{0+}^{\beta+\gamma}\) and
\[
I_{0+}^{\beta}\left(\frac{t^{\gamma-1}}{\Gamma(\gamma)}\right)
=\frac{t^{\beta+\gamma-1}}{\Gamma(\beta+\gamma)},\qquad \beta,\gamma>0,
\tag{1.2}
\]
which follows directly from the beta integral.

### 1.1 Riemann–Liouville fractional transport

The plain RL replacement of \(\dot U+A(t)U=0\) is
\[
D_{0+}^{\mathrm{RL},\alpha}U(t)=-\kappa A(t)U(t),\qquad 0<t\le T,
\tag{1.3}
\]
with the attempted endpoint condition \(U(0)=I\), where \(A\in L^\infty([0,T];\mathrm{Mat}_d(\mathbb K))\).

### 1.2 Hadamard fractional transport

For \(0<a<b\), define the Hadamard integral and derivative of order \(\alpha\in(0,1)\) by
\[
(I_{a+}^{\mathrm H,\alpha}f)(t)
=\frac{1}{\Gamma(\alpha)}\int_a^t
  \left(\log\frac ts\right)^{\alpha-1}f(s)\,\frac{ds}{s},
\tag{1.4}
\]
\[
D_{a+}^{\mathrm H,\alpha}f(t)
=t\frac{d}{dt}\,(I_{a+}^{\mathrm H,1-\alpha}f)(t).
\tag{1.5}
\]
Set \(t=ae^x\) and \(g(x)=f(ae^x)\). Because \(ds/s=dy\) for \(s=ae^y\) and
\(\log(t/s)=x-y\),
\[
(I_{a+}^{\mathrm H,\alpha}f)(ae^x)=I_{0+,x}^{\alpha}g(x),
\qquad
D_{a+}^{\mathrm H,\alpha}f(ae^x)=D_{0+,x}^{\mathrm{RL},\alpha}g(x).
\tag{1.6}
\]
At \(\alpha=1\), \(D_{a+}^{\mathrm H,1}=t\,d/dt\), so the ordinary transport equation
\(\dot U+A(t)U=0\) is equivalently
\[
D_{a+}^{\mathrm H,1}U(t)+tA(t)U(t)=0.
\]
We therefore define Hadamard fractional transport by the natural dimensionless coefficient
\(C(t):=tA(t)\):
\[
D_{a+}^{\mathrm H,\alpha}U(t)=-\kappa\,C(t)U(t),\qquad t\in[a,b].
\tag{1.7}
\]
Under \(x=\log(t/a)\), (1.7) becomes exactly an RL equation with bounded coefficient
\(C_x(x):=C(ae^x)\):
\[
D_{0+,x}^{\mathrm{RL},\alpha}g(x)=-\kappa C_x(x)g(x),\qquad g(x)=U(ae^x).
\tag{1.8}
\]
Thus all RL conclusions below transfer verbatim to Hadamard in the variable \(x\).

---

## 2. No bounded endpoint-identity solution

**Theorem 2.1 (RL singular endpoint obstruction).**
Let \(0<\alpha<1\), \(\kappa>0\), and \(A\in L^\infty([0,T];\mathrm{Mat}_d(\mathbb K))\). If
\(U\in C([0,T];\mathrm{Mat}_d(\mathbb K))\) satisfies (1.3) in the sense that
\(I_{0+}^{1-\alpha}U\in AC([0,T])\) and (1.3) holds a.e., then \(U\equiv0\).
In particular, there is no bounded continuous solution with \(U(0)=I\), even for \(A\equiv0\).

*Proof.* Put \(v:=I_{0+}^{1-\alpha}U\). Since \(U\) is bounded on \([0,T]\),
\[
\|v(t)\|\le \frac{\|U\|_\infty}{\Gamma(1-\alpha)}
 \int_0^t(t-s)^{-\alpha}\,ds
 =\frac{\|U\|_\infty\,t^{1-\alpha}}{\Gamma(2-\alpha)}
 \xrightarrow[t\downarrow0]{}0,
\tag{2.1}
\]
so \(v(0)=0\). By (1.3), \(v'=-\kappa AU\in L^\infty\) a.e. Since \(v(0)=0\),
\(v=I_{0+}^{1}v'\). Using the semigroup \(I_{0+}^{\alpha}I_{0+}^{1}=I_{0+}^{\alpha+1}\) and
\(I_{0+}^{\alpha}I_{0+}^{1-\alpha}=I_{0+}^{1}\),
\[
I_{0+}^{\alpha}v
=I_{0+}^{\alpha}I_{0+}^{1}v'
=I_{0+}^{\alpha+1}v',
\qquad
I_{0+}^{\alpha}v
=I_{0+}^{\alpha}I_{0+}^{1-\alpha}U
=I_{0+}^{1}U.
\]
Differentiating the first identity gives \(I_{0+}^{\alpha}v'\), while differentiating the
second gives \(U\). Hence
\[
U(t)=I_{0+}^{\alpha}v'(t)
=-\frac{\kappa}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}A(s)U(s)\,ds.
\tag{2.2}
\]
Let \(M=\sup_{[0,T]}\|A\|\) and \(B=\|U\|_\infty\). Iterating (2.2) gives, for every
integer \(n\ge1\),
\[
\|U(t)\|\le \frac{(\kappa M)^n B\,t^{n\alpha}}{\Gamma(n\alpha+1)}.
\tag{2.3}
\]
Indeed, (2.2) is the case \(n=1\), and if (2.3) holds for \(n\), then
\[
\|U(t)\|\le \frac{\kappa M}{\Gamma(\alpha)}
\int_0^t(t-s)^{\alpha-1}\frac{(\kappa M)^n B s^{n\alpha}}{\Gamma(n\alpha+1)}\,ds
=\frac{(\kappa M)^{n+1}B\,t^{(n+1)\alpha}}
{\Gamma(\alpha)\Gamma(n\alpha+1)}
 B_\alpha(\alpha,n\alpha+1),
\]
where \(B_\alpha(\alpha,n\alpha+1)=\Gamma(\alpha)\Gamma(n\alpha+1)/\Gamma((n+1)\alpha+1)\);
this yields (2.3) with \(n+1\). Since \(\Gamma(n\alpha+1)\) grows faster than any
exponential, the right side of (2.3) tends to \(0\) as \(n\to\infty\) for each fixed
\(t\in[0,T]\). Hence \(U(t)=0\). \(\square\)

**Corollary 2.2 (Hadamard singular endpoint obstruction).**
Let \(A\in C([a,b];\mathrm{Mat}_d(\mathbb K))\) (or \(A(ae^x)\) bounded), \(0<a<b\).
Equation (1.7) has no bounded continuous solution with \(U(a)=I\); its only bounded
continuous solution is \(U\equiv0\).

*Proof.* Apply Theorem 2.1 to \(g(x)=U(ae^x)\) on \(0\le x\le\log(b/a)\) using (1.8). \(\square\)

*Remark 2.3.* The obstruction is the boundary term in the RL derivative: if
\(U(0)\ne0\), then formally
\[
D_{0+}^{\mathrm{RL},\alpha}U(t)
=\frac{U(0)}{\Gamma(1-\alpha)}t^{-\alpha}+O(1),
\]
whereas the right side of (1.3) remains bounded. Hadamard has the same boundary term
in \(x=\log(t/a)\), namely \(x^{-\alpha}U(a)/\Gamma(1-\alpha)\). This is why plain
RL/Hadamard transport cannot be anchored at the initial endpoint with the identity
fibre map.

---

## 3. Canonical singular fundamental solution and its normalization

The unnormalized RL fundamental matrix diverges as \(t^{\alpha-1}\) at the initial endpoint. The canonical RL fundamental matrix is therefore defined by replacing the endpoint condition \(U(0)=I\) with the fractional initial weight
\[
\lim_{t\downarrow0}(I_{0+}^{1-\alpha}U)(t)=I.
\]
Applying \(I_{0+}^{\alpha}\) to (1.3) and using
\(I_{0+}^{\alpha}D_{0+}^{\mathrm{RL},\alpha}U
=U-(I_{0+}^{1-\alpha}U)(0+)\,t^{\alpha-1}/\Gamma(\alpha)\)
gives the equivalent Volterra equation
\[
U(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)}I
-\frac{\kappa}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}A(s)U(s)\,ds,
\qquad 0\le t\le T.
\tag{3.1}
\]
Its scalar normalization
\[
\widehat U(t):=\Gamma(\alpha)t^{1-\alpha}U(t)
\tag{3.2}
\]
has the finite endpoint value \(\widehat U(0)=I\). Uniqueness and existence in this class are established next.

**Theorem 3.1 (existence, uniqueness, normalization).**
Assume \(A\in C([0,T];\mathrm{Mat}_d(\mathbb K))\), \(0<\alpha<1\), \(\kappa>0\). Put
\(M=\|A\|_{C([0,T])}\). Then (3.1) has a unique solution \(U\) continuous on \((0,T]\)
with \(t^{1-\alpha}U(t)\) bounded near \(0\); it is given by the uniformly convergent
normalized Neumann series
\[
U(t)=\sum_{n=0}^{\infty}(T_A^n S_0)(t),\qquad
S_0(t):=\frac{t^{\alpha-1}}{\Gamma(\alpha)}I,
\quad
(T_A f)(t):=-\frac{\kappa}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}A(s)f(s)\,ds.
\tag{3.3}
\]
Moreover,
\[
\widehat U(t)=\Gamma(\alpha)t^{1-\alpha}U(t)\in C([0,T]),\qquad \widehat U(0)=I,
\tag{3.4}
\]
and \(U\) satisfies the RL equation (1.3) on \((0,T]\).

*Proof.* By (1.2) and induction,
\[
\|(T_A^n S_0)(t)\|
\le \frac{(\kappa M)^n t^{(n+1)\alpha-1}}{\Gamma((n+1)\alpha)}.
\tag{3.5}
\]
After multiplication by \(\Gamma(\alpha)t^{1-\alpha}\),
\[
\Gamma(\alpha)t^{1-\alpha}\|(T_A^n S_0)(t)\|
\le \Gamma(\alpha)\frac{(\kappa M T^\alpha)^n}{\Gamma((n+1)\alpha)}
\]
uniformly for \(0\le t\le T\). Since the Mittag–Leffler series converges everywhere,
the Neumann series converges uniformly after normalization, and only the \(n=0\) term
contributes at \(t=0\), giving (3.4).

For uniqueness, if \(V\) is the difference of two solutions satisfying (3.1) and
\(C_V:=\sup_{0<t\le T}\|t^{1-\alpha}V(t)\|< \infty\), then \(V=T_A V\), and induction
with the beta integral yields
\[
\|(T_A^nV)(t)\|
\le \frac{(\kappa M)^n\Gamma(\alpha)}{\Gamma((n+1)\alpha)}\,C_V\,
t^{(n+1)\alpha-1}\xrightarrow[n\to\infty]{}0
\]
for every fixed \(t\in(0,T]\). Hence \(V=0\).

Finally, let \(v:=I_{0+}^{1-\alpha}U\). From (3.1),
\[
U=\frac{t^{\alpha-1}}{\Gamma(\alpha)}I-\kappa I_{0+}^{\alpha}(AU),
\]
so \(v=I-\kappa I_{0+}^{1}(AU)\), because \(I_{0+}^{1-\alpha}(t^{\alpha-1}/\Gamma(\alpha))=1\)
and \(I_{0+}^{1-\alpha}I_{0+}^{\alpha}=I_{0+}^{1}\). Thus \(v\in AC([0,T])\) and
\(v'=-\kappa AU\), i.e. \(D_{0+}^{\mathrm{RL},\alpha}U=-\kappa AU\) on \((0,T]\). \(\square\)

**Proposition 3.2 (constant coefficient, exact).**
If \(A(t)\equiv A_0\), then the solution of (3.1) is exactly
\[
U(t)=t^{\alpha-1}E_{\alpha,\alpha}(-\kappa t^\alpha A_0)
=\sum_{n=0}^{\infty}(-\kappa)^n\frac{t^{(n+1)\alpha-1}}{\Gamma((n+1)\alpha)}A_0^n,
\tag{3.6}
\]
and therefore
\[
\widehat U(t)
=\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa t^\alpha A_0)
=\sum_{n=0}^{\infty}\Gamma(\alpha)\frac{(-\kappa t^\alpha)^n}{\Gamma((n+1)\alpha)}A_0^n.
\tag{3.7}
\]
Here \(E_{\alpha,\beta}(z)=\sum_{n=0}^\infty z^n/\Gamma(\alpha n+\beta)\) is the
two-parameter Mittag–Leffler function.

*Proof.* For constant \(A_0\), \(T_A^nS_0(t)=(-\kappa)^nA_0^n I_{0+}^{n\alpha}(t^{\alpha-1}/\Gamma(\alpha))I\).
By (1.2) this equals \((-\kappa)^nA_0^n t^{(n+1)\alpha-1}/\Gamma((n+1)\alpha)\), and summing
gives (3.6)–(3.7). \(\square\)

**Corollary 3.3 (Hadamard singular fundamental solution).**
For \(C\in C([a,b];\mathrm{Mat}_d(\mathbb K))\), define \(C_x(x):=C(ae^x)\) and
\[
g(x)=\frac{x^{\alpha-1}}{\Gamma(\alpha)}I
-\frac{\kappa}{\Gamma(\alpha)}\int_0^x(x-y)^{\alpha-1}C_x(y)g(y)\,dy,
\qquad x=\log(t/a).
\tag{3.8}
\]
Then \(U(t):=g(\log(t/a))\) is the unique Hadamard fundamental solution of (1.7)
with fractional initial weight \(I\) at \(a\), and
\[
\widehat U(t):=\Gamma(\alpha)\bigl(\log(t/a)\bigr)^{1-\alpha}g\bigl(\log(t/a)\bigr)
=\Gamma(\alpha)x^{1-\alpha}g(x)
\tag{3.9}
\]
extends continuously to \(\widehat U(a)=I\). If \(C(t)\equiv C_0\), then
\[
\widehat U(ae^x)=\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa x^\alpha C_0).
\tag{3.10}
\]

*Proof.* Immediate from (1.8) and Proposition 3.2. \(\square\)

---

## 4. Cocycle-law obstruction with exact leading constant

In a trivial bundle along a straight segment, let \(A(t)\equiv A_0\in\mathrm{Mat}_d(\mathbb K)\).
For the normalized RL transport (3.7), define the re-anchored transport over a segment
of parameter length \(\tau\) by
\[
T_{A_0}(\tau):=\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa\tau^\alpha A_0),
\quad \tau>0,\qquad T_{A_0}(0):=I.
\tag{4.1}
\]
The path-groupoid cocycle law for a straight segment split into lengths \(t\) and \(s\)
requires \(T_{A_0}(t+s)=T_{A_0}(s)T_{A_0}(t)\).

**Theorem 4.1 (exact cocycle defect).**
Let \(0<\alpha<1\), \(\kappa>0\), \(A_0\ne0\), and \(t,s>0\). Put
\[
c_\alpha:=\frac{\Gamma(\alpha)}{\Gamma(2\alpha)}>0.
\]
Then, as \(t,s\downarrow0\),
\[
\boxed{\ 
T_{A_0}(t+s)-T_{A_0}(s)T_{A_0}(t)
=-\kappa c_\alpha\bigl((t+s)^\alpha-t^\alpha-s^\alpha\bigr)A_0
+O\bigl((t+s)^{2\alpha}\bigr).
\ }
\tag{4.2}
\]
In particular, for \(t=s>0\) small,
\[
\boxed{\ 
T_{A_0}(2t)-T_{A_0}(t)^2
=-\kappa c_\alpha(2^\alpha-2)\,A_0\,t^\alpha+O(t^{2\alpha})\ne0.
\ }
\tag{4.3}
\]
Thus the normalized RL transport fails the re-anchored cocycle law for every
\(0<\alpha<1\), \(\kappa>0\), and \(A_0\ne0\).

*Proof.* From (3.7),
\[
T_{A_0}(\tau)
=I-\kappa c_\alpha A_0\tau^\alpha
+\kappa^2 d_\alpha A_0^2\tau^{2\alpha}+O(\tau^{3\alpha}),
\qquad
d_\alpha:=\frac{\Gamma(\alpha)}{\Gamma(3\alpha)}.
\tag{4.4}
\]
Because both \(T_{A_0}(t+s)\) and \(T_{A_0}(s)T_{A_0}(t)\) are scalar-coefficient series
in powers of the single matrix \(A_0\), their first-order terms give (4.2), with
remainder \(O((t+s)^{2\alpha})\) in matrix norm. At \(t=s\), the scalar factor is
\(2^\alpha-2<0\), and \(A_0\ne0\), so the leading term is a nonzero matrix. \(\square\)

*Remark 4.2.* The general concavity inequality \((t+s)^\alpha<t^\alpha+s^\alpha\)
for \(0<\alpha<1\) shows that the leading coefficient in (4.2) is nonzero for every
\(t,s>0\). For example, if \(\alpha=\tfrac12\) and \(A_0=a\in\mathbb C\setminus\{0\}\),
then \(c_{1/2}=\sqrt\pi\) and (4.3) becomes
\[
T_a(2t)-T_a(t)^2
=\kappa\sqrt\pi\,(2-\sqrt2)\,a\,t^{1/2}+O(t).
\]
Equivalently, the coefficient in the stated sign convention is
\(-\kappa\sqrt\pi(\sqrt2-2)a=\kappa\sqrt\pi(2-\sqrt2)a\).

**Corollary 4.3 (Hadamard cocycle defect).**
Let \(C(t)\equiv C_0\) in (1.7), and split the parameter interval multiplicatively:
\(t_0=a,\ t_1=ae^x,\ t_2=ae^{2x}\). With the re-anchored Hadamard normalized
transport (3.10), the direct transport over log-length \(2x\) differs from the product
of the two log-length-\(x\) transports by
\[
\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa(2x)^\alpha C_0)
-\bigl[\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa x^\alpha C_0)\bigr]^2
=-\kappa c_\alpha(2^\alpha-2)C_0\,x^\alpha+O(x^{2\alpha}),
\tag{4.5}
\]
which is nonzero for \(C_0\ne0\). Hence Hadamard transport also fails the cocycle law.

*Proof.* Apply (4.3) with \(t=x\) and \(C_0\) in place of \(A_0\). \(\square\)

*Remark 4.4 (robustness against connection-dependent scalar renormalization).*
The cocycle obstruction is not removed by an arbitrary scalar prefactor depending on
the connection. Indeed, take \(d=2\) and \(A_0=\operatorname{diag}(a,b)\) with
\(a,b\in\mathbb C\setminus\{0\}\), \(a\ne b\). Any scalar normalization
\(T_{A_0}(\tau)=c_{A_0}(\tau)U_{A_0}(\tau)\) that tends to \(I\) at \(\tau\downarrow0\)
must have \(c_{A_0}(\tau)=\Gamma(\alpha)\tau^{1-\alpha}h(\tau)\) with \(h(0)=1\), so
\[
T_{A_0}(\tau)=h(\tau)\operatorname{diag}\bigl(f_a(\tau),f_b(\tau)\bigr),
\qquad
f_z(\tau):=\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa z\tau^\alpha).
\]
The equal-split cocycle condition \(T_{A_0}(2t)=T_{A_0}(t)^2\) would force
\[
\frac{f_a(t)^2}{f_a(2t)}=\frac{h(2t)}{h(t)^2}=\frac{f_b(t)^2}{f_b(2t)}.
\]
However, from \(f_z(t)=1-\kappa c_\alpha z\,t^\alpha+O(t^{2\alpha})\),
\[
\frac{f_z(t)^2}{f_z(2t)}
=1-\kappa c_\alpha(2-2^\alpha)z\,t^\alpha+O(t^{2\alpha}).
\tag{4.6}
\]
For \(a\ne b\) the two ratios differ at leading order
\(-\kappa c_\alpha(2-2^\alpha)(a-b)t^\alpha\ne0\). Hence the cocycle law cannot be
restored by any scalar renormalization, even a connection-dependent one, as soon as
the bundle rank is at least two. (A non-scalar matrix renormalization is not
classified here.)

---

## 5. Gauge-covariance obstruction

Consider a time-dependent change of frame \(e'(t)=e(t)g(t)\) with \(g(0)=I\). The
connection coefficient transforms as
\[
A'(t)=g(t)^{-1}A(t)g(t)+g(t)^{-1}\dot g(t).
\tag{5.1}
\]
Covariance of a transport matrix would mean
\[
U_{A'}(t)=g(t)^{-1}U_A(t)g(0)=g(t)^{-1}U_A(t)
\qquad\text{for all }t.
\tag{5.2}
\]

**Theorem 5.1 (RL gauge covariance fails).**
Fix \(0<\alpha<1\), \(\kappa>0\), and any \(X\in\mathrm{Mat}_d(\mathbb K)\setminus\{0\}\).
Take the straight segment with \(A(t)\equiv0\) and the pure gauge
\(g(t)=e^{tX}\), \(g(0)=I\), so \(A'(t)\equiv X\). Then the canonical normalized RL
transport satisfies
\[
\boxed{\ 
\widehat U_X(t)-e^{-tX}
=-\kappa c_\alpha X\,t^\alpha+tX+O(t^{2\alpha}),
\ }
\tag{5.3}
\]
and hence
\[
t^{-\alpha}\bigl(\widehat U_X(t)-e^{-tX}\bigr)
\xrightarrow[t\downarrow0]{}-\kappa c_\alpha X\ne0.
\tag{5.4}
\]
Therefore time-dependent gauge covariance (5.2) fails for every \(0<\alpha<1\),
\(\kappa>0\), and \(0\ne X\in\mathrm{Mat}_d(\mathbb K)\).

*Proof.* For \(A=0\), (3.1) gives \(U_0(t)=t^{\alpha-1}I/\Gamma(\alpha)\), so
\(\widehat U_0(t)=I\). For \(A'=X\), (3.7) gives \(\widehat U_X(t)=\Gamma(\alpha)
E_{\alpha,\alpha}(-\kappa t^\alpha X)\). Expanding,
\[
\widehat U_X(t)=I-\kappa c_\alpha X t^\alpha+O(t^{2\alpha}),
\qquad
e^{-tX}=I-tX+\frac{t^2}{2}X^2+O(t^3).
\]
Since \(0<\alpha<1\) implies \(2\alpha<2\), so \(O(t^2)\subset O(t^{2\alpha})\),
subtraction gives (5.3). Dividing by \(t^\alpha\) yields (5.4). \(\square\)

*Remark 5.2 (robustness against scalar renormalization and connection dependence).*
The failure in (5.4) is not an artifact of the particular scalar factor
\(\Gamma(\alpha)t^{1-\alpha}\). Suppose one replaces \(U_A(t)\) by
\(c_A(t)U_A(t)\) where \(c_A(t)\ne0\) is an arbitrary scalar function chosen so that
\(c_A(t)U_A(t)\to I\) as \(t\downarrow0\). Then \(c_A(t)=\Gamma(\alpha)t^{1-\alpha}h_A(t)\)
with \(h_A(0)=1\), and \(c_AU_A=h_A\widehat U_A\). Gauge covariance between \(A=0\)
and \(A'=X\) would force
\[
\widehat U_X(t)=\frac{h_0(t)}{h_X(t)}\,e^{-tX}.
\tag{5.5}
\]
Take \(d=2\) and \(X=\operatorname{diag}(1,0)\). Then \(\widehat U_X(t)=
\operatorname{diag}(\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa t^\alpha),1)\).
The second diagonal entry of (5.5) forces \(h_0/h_X=1\), and then the first diagonal
entry requires \(\Gamma(\alpha)E_{\alpha,\alpha}(-\kappa t^\alpha)=e^{-t}\), which
is false at order \(t^\alpha\). Thus gauge covariance fails even if a
connection-dependent scalar normalization is allowed.

If the scalar prefactor \(h(t)\) is independent of the connection and continuous at
\(0\) with \(h(0)=1\), then the cocycle defect (4.2) is unchanged: \(h\) cancels from
both \(T_{A_0}(t+s)\) and \(T_{A_0}(s)T_{A_0}(t)\) provided the trivial connection
obeys the cocycle law, which forces \(h(t+s)=h(s)h(t)\).

**Corollary 5.3 (Hadamard gauge covariance fails).**
For Hadamard transport (1.7), take \(C\equiv0\) and the frame change
\[
h(t)=\exp\!\Bigl(\log\frac ta\,X\Bigr)=\Bigl(\frac ta\Bigr)^X,\qquad h(a)=I.
\]
Then \(C'=h^{-1}Ch+h^{-1}t\dot h\equiv X\). Gauge covariance would require
\(\widehat U_X(ae^x)=h(t)^{-1}=e^{-xX}\). But by (3.10),
\[
\widehat U_X(ae^x)-e^{-xX}
=-\kappa c_\alpha X\,x^\alpha+xX+O(x^{2\alpha}),
\tag{5.6}
\]
so \(x^{-\alpha}(\widehat U_X(ae^x)-e^{-xX})\to-\kappa c_\alpha X\ne0\).
Thus the Hadamard variant fails gauge covariance as well.

*Proof.* Insert (3.10) into the expansion of \(E_{\alpha,\alpha}\); the algebra is
identical to (5.3)–(5.4). \(\square\)

---

## 6. Sharpness at \(\alpha=1\)

At \(\alpha=1\), the derivative \(D_{0+}^{\mathrm{RL},1}=d/dt\) and
\(D_{a+}^{\mathrm H,1}=t\,d/dt\). With \(\kappa=1\):
- RL equation (1.3) is \(\dot U+A(t)U=0\), and the singular weight
  \(t^{\alpha-1}/\Gamma(\alpha)\) becomes \(I\); the normalized solution (3.7) is
  \(e^{-tA_0}\) for constant \(A_0\), which satisfies the exact semigroup law
  \(T(t+s)=T(s)T(t)\).
- Hadamard equation (1.7) is \(t\dot U+tA(t)U=0\), i.e. ordinary parallel transport;
  in \(x=\log(t/a)\), \(T(x)=e^{-xC_0}\) is an exact semigroup.
- The leading cocycle coefficient \(-\kappa c_\alpha(2^\alpha-2)\) is
  \(-(2-2)=0\), and the gauge defect (5.3) becomes \(e^{-tX}-e^{-tX}=0\) when
  \(\kappa=1\).

Thus \(\alpha=1,\ \kappa=1\) is the sharp threshold at which both obstructions
disappear.

*Remark 6.1 (Hadamard–Caputo).* If one modifies the Hadamard derivative by
subtracting the anchor value, \((D_{a+}^{\mathrm H,C})^\alpha U=D_{a+}^{\mathrm H,\alpha}(U-U(a))\),
then under \(x=\log(t/a)\) it becomes the Caputo derivative of archived Part II.
Consequently that variant inherits the archived Caputo cocycle and gauge
obstructions (with \(x\) replacing \(t\) and \(C(ae^x)\) replacing \(A\)); it does not
restore either property. The present report concerns the plain Hadamard derivative
as stated in (1.5).

---

## 7. Computational verification

`verify.py` performs deterministic symbolic and high-precision checks:
1. verifies the beta/gamma identities and the exact constant-coefficient series
   (3.6)–(3.7);
2. checks the no-bounded-solution singular exponent \(t^{-\alpha}/\Gamma(1-\alpha)\)
   for the constant function;
3. verifies the canonical singular Volterra equation (3.1) numerically against
   \(t^{\alpha-1}E_{\alpha,\alpha}(-\kappa a t^\alpha)\);
4. checks the leading cocycle coefficient (4.3) and gauge coefficient (5.4) for
   several \(\alpha\in(0,1)\), with ratios to the predicted constants tending to \(1\);
5. checks the \(\alpha=\tfrac12\) closed form
   \(E_{1/2,1/2}(z)=1/\sqrt\pi+z e^{z^2}\operatorname{erfc}(-z)\);
6. checks the scalar-renormalization cocycle obstruction (4.6) and the
   \(\operatorname{diag}(1,0)\) gauge obstruction of Remark 5.2;
7. checks the Hadamard log-coordinate formula (3.10) and its cocycle defect;
8. checks the exact vanishing at \(\alpha=1,\ \kappa=1\).

The saved output ends with `ALL CHECKS PASSED`.

---

## 8. Scope, limitations and not claimed

- **What is proved.** For \(0<\alpha<1\), \(\kappa>0\), finite-dimensional
  \(\mathbb K\)-vector bundles along smooth paths: (i) plain RL and plain Hadamard
  equations have no bounded endpoint-identity solution; (ii) their unique singular
  fundamental matrices normalized to identity at the initial point fail the
  re-anchored cocycle law and time-dependent gauge covariance, with the explicit
  leading constants above.
- **Definition dependence.** For RL/Hadamard, the plain derivative cannot be paired
  with \(U(\text{start})=I\); we analyze the unique canonical singular fundamental
  solution and its scalar normalization. Other constructions using memory variables,
  enlarged bundles, path-space connections, or non-scalar renormalizations are not
  classified here.
- **Remaining freedom.** Both failures are proved for the canonical normalization
  and persist under arbitrary connection-dependent scalar renormalizations:
  gauge failure in Remark 5.2, and cocycle failure in Remark 4.4 (rank at least
  two). Non-scalar matrix renormalizations are not classified.
- **Not claimed.** Nothing is asserted about fractional transports of order
  \(\alpha\ge1\), about the Caputo nonzero-\(U'(0)\) problem (settled separately in
  `results/fractional_differential_geometry_findings_iv/swarm_smy53zv3c_m3`), or
  about possible positive constructions in an enlarged state space. No literature
  priority is claimed.
- **Hadamard parameter anchor.** Since \(D_{a+}^{\mathrm H,\alpha}\) requires
  \(a>0\), a path parameter must be placed on a positive interval; the anchor \(a\)
  and the logarithmic coordinate are part of the definition. Our counterexamples
  hold for every fixed \(a>0\).

---

## 9. Summary

Plain Riemann–Liouville and Hadamard fractional derivatives cannot anchor a
parallel-transport identity at the initial point at all: the endpoint term is
singular for \(0<\alpha<1\). The canonical singular fundamental matrix has an exact
Mittag–Leffler form for constant connections, and normalizing it to identity at the
start still leaves unavoidable, explicitly computable cocycle and gauge defects of
orders \(t^\alpha\) and \(x^\alpha\), respectively. Both defects vanish sharply at
\(\alpha=1,\ \kappa=1\).
