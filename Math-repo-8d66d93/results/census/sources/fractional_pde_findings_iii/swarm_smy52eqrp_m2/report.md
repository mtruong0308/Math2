# Exact evaluation of the open constant \(I_{2,1/2}\) for the Caputo boundary-gradient problem

**Member:** `m2` (swarm `smy52eqrp`), direction `d9`, target P9 / Part IV open point 2.
**Archive context:** `results/fractional_pde_findings.tex`, Part IV (Caputo
time-fractional heat equation on \((0,\pi)\)). Theorem 3, formulas (3.14)
and (3.17), introduces
\[
I_{2,\alpha}:=\int_0^\infty E_\alpha(-u^2)^2\,du
\]
and proves
\[
\lim_{t\downarrow0}t^{\alpha/4}
  \|\partial_xU_\alpha(t,\cdot)\|_{L^2(0,\pi)}
  =2\sqrt{\frac{I_{2,\alpha}}{\pi}},
  \qquad 0<\alpha<1.
\tag{0.1}
\]
The *Open points* of Part IV (item 2) state that no closed form for
\(I_{2,\alpha}\), in terms of Gamma values or otherwise, is established
there. This report gives an exact closed-form evaluation of the single
interior value \(I_{2,1/2}\) in terms of the incomplete beta function and
a single Gauss hypergeometric value, together with a two-parameter
companion identity and the resulting exact sharp \(L^2\) constant in
(0.1). No claim of literature priority is made.

## 0. Statement of results

Let \(E_{1/2}(-z)=\sum_{n=0}^\infty(-z)^n/\Gamma(1+n/2)\) be the
Mittag--Leffler function and let
\(B_z(p,q)=\int_0^z s^{p-1}(1-s)^{q-1}\,ds\) be the incomplete beta
function.

**Theorem 1 (exact values).**
1. For all \(a,b>0\),
   \[
   \int_0^\infty E_{1/2}(-a^2u^2)\,E_{1/2}(-b^2u^2)\,du
   =\frac{\Gamma(3/4)}{\sqrt{2\pi}}
    \int_0^{\pi/2}\frac{d\theta}
      {\sqrt{a^2\cos\theta+b^2\sin\theta}} .
   \tag{0.2}
   \]
2. In particular, with \(a=b=1\),
   \[
   I_{2,1/2}:=\int_0^\infty E_{1/2}(-u^2)^2\,du
   =\frac{\Gamma(3/4)}{2^{3/4}\sqrt{\pi}}\,
      B_{1/2}\!\left(\frac12,\frac14\right)
   =\frac{\Gamma(3/4)}{2^{1/4}\sqrt{\pi}}\,
      {}_2F_1\!\left(\frac12,\frac34;\frac32;\frac12\right).
   \tag{0.3}
   \]
   Numerically,
   \(I_{2,1/2}=0.6831453857762202141152094457\ldots\) .
   Also \(a^{-1}I_{2,1/2}\) is the diagonal \(a=b\) value of (0.2).

**Corollary 1 (sharp \(L^2\) boundary-gradient constant at \(\alpha=\tfrac12\)).**
Let \(U_{1/2}\) be the constant-data Caputo solution of archive Part IV,
Theorem 2. Then
\[
\lim_{t\downarrow0}t^{1/8}
  \|\partial_xU_{1/2}(t,\cdot)\|_{L^2(0,\pi)}
 =2\sqrt{\frac{I_{2,1/2}}{\pi}}
 =\frac{2^{5/8}\Gamma(3/4)^{1/2}}{\pi^{3/4}}
   B_{1/2}\!\left(\frac12,\frac14\right)^{1/2}.
\tag{0.4}
\]
Numerically the right-hand side is \(0.93263482669994782278\ldots\) .

All steps below are elementary and self-contained except for the
explicitly listed archived formula (0.1) used only to read off
Corollary 1.

---

## 1. Imported and classical facts

We use only the following facts.

**(C1) Gamma recurrence and Fresnel integral.** \(\Gamma(z+1)=z\Gamma(z)\)
for \(z>0\), \(\Gamma(1/2)=\sqrt\pi\), and
\(\int_0^\infty r^{1/2}e^{-r^2}\,dr=\frac12\Gamma(3/4)\) (substitute
\(y=r^2\)).

**(C2) Fubini--Tonelli and polar coordinates.** All integrands below are
nonnegative, so interchange of integrals is justified by Tonelli's
theorem; \(\int_0^\infty\int_0^\infty \Phi(r\cos\theta,r\sin\theta)
\,r\,dr\,d\theta\) is the standard polar-coordinate formula on the first
quadrant.

**(C3) Incomplete beta and hypergeometric identities.** For \(p,q>0\),
\(0<z<1\),
\[
B_z(p,q)=\int_0^z s^{p-1}(1-s)^{q-1}\,ds
       =\frac{z^p}{p}\,{}_2F_1(p,1-q;p+1;z),
\tag{1.1}
\]
obtained by integrating the binomial series of \((1-s)^{q-1}\). At
\(z=\frac12\), \(p=\frac12\), \(q=\frac14\), this gives
\(B_{1/2}(\frac12,\frac14)
=\sqrt2\,{}_2F_1(\frac12,\frac34;\frac32;\frac12)\).

**(A1) Archived input (only for Corollary 1).**
`results/fractional_pde_findings.tex`, Part IV, Theorem 3, formula
(3.17), with the definition of \(I_{2,\alpha}\) in the same theorem:
for every \(0<\alpha<1\),
\[
\lim_{t\downarrow0}t^{\alpha/4}
  \|\partial_xU_\alpha(t,\cdot)\|_{L^2(0,\pi)}
  =2\sqrt{\frac{I_{2,\alpha}}{\pi}},
\qquad
I_{2,\alpha}=\int_0^\infty E_\alpha(-u^2)^2\,du.
\tag{1.2}
\]
This is the only archived assertion used. It is not reproved here.

---

## 2. A preliminary lemma

**Lemma 1.** For every \(z\ge0\),
\[
E_{1/2}(-z)=e^{z^2}\operatorname{erfc}(z)
=\frac{2}{\sqrt\pi}\int_0^\infty e^{-2zs-s^2}\,ds .
\tag{2.1}
\]

*Proof.* Write \(F(z)=E_{1/2}(-z)\). The defining power series converges
absolutely on \(\mathbb C\), so termwise differentiation is allowed. For
\(m\ge0\) the coefficient of \((-z)^m\) in \(F'(z)\) is
\[
-\frac{m+1}{\Gamma(1+(m+1)/2)}
=-\frac{2}{\Gamma((m+1)/2)},
\]
where the Gamma recurrence was used with \(x=(m+1)/2\):
\(\Gamma(1+x)=x\Gamma(x)\) and \((m+1)/x=2\). On the other hand, the
coefficient of \((-z)^0\) in \(2zF(z)-2/\sqrt\pi\) is \(-2/\sqrt\pi
=-2/\Gamma(1/2)\), and for \(m\ge1\) the coefficient of \((-z)^m\) in
\(2zF(z)\) is \(-2/\Gamma(1+(m-1)/2)=-2/\Gamma((m+1)/2)\). Hence
\[
F'(z)=2zF(z)-\frac{2}{\sqrt\pi},\qquad F(0)=1.
\tag{2.2}
\]
Let \(g(z)=e^{z^2}\operatorname{erfc}(z)\). Since
\(\operatorname{erfc}'(z)=-2e^{-z^2}/\sqrt\pi\), one has
\[
g'(z)=2z\,e^{z^2}\operatorname{erfc}(z)-\frac{2}{\sqrt\pi}
     =2z\,g(z)-\frac{2}{\sqrt\pi},
\qquad g(0)=1.
\]
By uniqueness for the linear ODE (2.2), \(F=g\) on \([0,\infty)\).

Finally, from \(\operatorname{erfc}(z)=\frac{2}{\sqrt\pi}\int_z^\infty
e^{-t^2}\,dt\), the substitution \(t=z+s\) gives
\[
e^{z^2}\operatorname{erfc}(z)
=\frac{2}{\sqrt\pi}\int_0^\infty e^{-(z+s)^2+z^2}\,ds
=\frac{2}{\sqrt\pi}\int_0^\infty e^{-2zs-s^2}\,ds.
\]
This proves (2.1). \(\square\)

---

## 3. Proof of Theorem 1

### Part 1: the two-parameter identity

Fix \(a,b>0\). Applying (2.1) with \(z=a^2u^2\) and \(z=b^2u^2\)
gives, for every \(u\ge0\),
\[
E_{1/2}(-a^2u^2)\,E_{1/2}(-b^2u^2)
=\frac{4}{\pi}\int_0^\infty\!\!\int_0^\infty
 e^{-s^2-t^2}e^{-2u^2(a^2s+b^2t)}\,ds\,dt .
\]
The integrand is nonnegative, so Tonelli's theorem allows us to integrate
first in \(u\). Using the Gaussian integral
\[
\int_0^\infty e^{-2u^2 A}\,du=\frac{\sqrt\pi}{2\sqrt{2A}}
\qquad(A>0),
\]
we obtain
\[
\int_0^\infty E_{1/2}(-a^2u^2)\,E_{1/2}(-b^2u^2)\,du
=\frac{4}{\pi}\frac{\sqrt\pi}{2\sqrt2}
 \int_0^\infty\!\!\int_0^\infty
 \frac{e^{-s^2-t^2}}{\sqrt{a^2s+b^2t}}\,ds\,dt .
\]
The prefactor is
\(\frac{4}{\pi}\cdot\frac{\sqrt\pi}{2\sqrt2}
 =\sqrt{2/\pi}\). Now pass to polar coordinates
\(s=r\cos\theta\), \(t=r\sin\theta\), \(r>0\), \(0<\theta<\pi/2\):
\[
\frac{ds\,dt}{\sqrt{a^2s+b^2t}}
=\frac{r\,dr\,d\theta}
 {r^{1/2}\sqrt{a^2\cos\theta+b^2\sin\theta}}
=\frac{r^{1/2}\,dr\,d\theta}
 {\sqrt{a^2\cos\theta+b^2\sin\theta}}.
\]
Therefore
\[
\int_0^\infty E_{1/2}(-a^2u^2)\,E_{1/2}(-b^2u^2)\,du
=\sqrt{\frac2\pi}
 \left(\int_0^\infty r^{1/2}e^{-r^2}\,dr\right)
 \int_0^{\pi/2}\frac{d\theta}
 {\sqrt{a^2\cos\theta+b^2\sin\theta}}.
\]
Since \(\int_0^\infty r^{1/2}e^{-r^2}\,dr=\frac12\Gamma(3/4)\) and
\(\sqrt{2/\pi}\cdot\frac12\Gamma(3/4)
=\Gamma(3/4)/\sqrt{2\pi}\), this is (0.2).

### Part 2: the value at \(a=b=1\)

Set
\[
J_0:=\int_0^{\pi/2}\frac{d\theta}{\sqrt{\cos\theta+\sin\theta}}.
\]
By (0.2) with \(a=b=1\),
\[
I_{2,1/2}=\frac{\Gamma(3/4)}{\sqrt{2\pi}}\,J_0.
\tag{3.1}
\]
Write \(\cos\theta+\sin\theta
=\sqrt2\cos(\theta-\pi/4)\). Then
\[
J_0=2^{-1/4}\int_{-\pi/4}^{\pi/4}
      \frac{d\phi}{\sqrt{\cos\phi}}
   =2^{3/4}\int_0^{\pi/4}
      \frac{d\phi}{\sqrt{\cos\phi}},
\tag{3.2}
\]
using the evenness of \(\cos\phi\). In the last integral put
\(s=\sin^2\phi\). Then \(ds=2\sin\phi\cos\phi\,d\phi\), so
\[
d\phi=\frac{ds}{2\sqrt{s}\sqrt{1-s}},
\qquad
\frac{1}{\sqrt{\cos\phi}}=(1-s)^{-1/4},
\]
and \(\phi\in[0,\pi/4]\) corresponds to \(s\in[0,\frac12]\). Hence
\[
\int_0^{\pi/4}\frac{d\phi}{\sqrt{\cos\phi}}
=\frac12\int_0^{1/2}s^{-1/2}(1-s)^{-3/4}\,ds
=\frac12 B_{1/2}\!\left(\frac12,\frac14\right).
\tag{3.3}
\]
Combining (3.1), (3.2), (3.3) and \(2^{3/4}/2=2^{-1/4}\),
\[
I_{2,1/2}
=\frac{\Gamma(3/4)}{\sqrt{2\pi}}\cdot 2^{-1/4}
 B_{1/2}\!\left(\frac12,\frac14\right)
=\frac{\Gamma(3/4)}{2^{3/4}\sqrt\pi}
 B_{1/2}\!\left(\frac12,\frac14\right),
\]
which is the first equality in (0.3). The second equality follows from
(1.1). Finally, the diagonal assertion is just scaling: replacing \(u\)
by \(u/a\) in (0.2) with \(a=b\) gives
\(a^{-1}\int_0^\infty E_{1/2}(-v^2)^2dv\). This proves Theorem 1.
\(\square\)

---

## 4. Proof of Corollary 1

Apply the archived identity (1.2) with \(\alpha=\frac12\). Since
\(\alpha/4=1/8\), it reads
\[
\lim_{t\downarrow0}t^{1/8}
  \|\partial_xU_{1/2}(t,\cdot)\|_{L^2(0,\pi)}
 =2\sqrt{\frac{I_{2,1/2}}{\pi}}.
\]
Substituting (0.3) gives
\[
2\sqrt{\frac{I_{2,1/2}}{\pi}}
=2\left(\frac{\Gamma(3/4)B_{1/2}(\frac12,\frac14)}
 {2^{3/4}\pi^{3/2}}\right)^{1/2}
=\frac{2^{5/8}\Gamma(3/4)^{1/2}}{\pi^{3/4}}\,
 B_{1/2}\!\left(\frac12,\frac14\right)^{1/2},
\]
because \(2\cdot2^{-3/8}=2^{5/8}\). This is (0.4). \(\square\)

---

## 5. Numerical verification

`verify.py` uses `mpmath` at 70 decimal digits with a fixed deterministic
set of quadrature nodes/breakpoints. It verifies:

* **V1** the identity \(E_{1/2}(-z)=e^{z^2}\operatorname{erfc}z\) from
  the defining series at six positive points, and the ODE
  \(F'=2zF-2/\sqrt\pi\) by centered differences;
* **V2** the integral representation (2.1) against
  \(e^{z^2}\operatorname{erfc}z\) at fixed points;
* **V3** the direct quadrature
  \(\int_0^\infty E_{1/2}(-u^2)^2du\) against the beta value (0.3) and
  against the hypergeometric value, to better than \(10^{-25}\);
* **V4** the two-parameter identity (0.2) for
  \((a,b)=(1,2)\) and \((a,b)=(0.7,1.3)\) by independent quadrature,
  to better than \(10^{-25}\);
* **V5** the incomplete-beta definition \(B_{1/2}(1/2,1/4)\) and the
  hypergeometric series value in (1.1) against each other;
* **V6** the sharp constant (0.4) computed two ways (from \(I_{2,1/2}\)
  and from the beta expression) and its numerical value.

The numerical checks corroborate the proof and do not replace it.

---

## 6. Scope and limitations

* Proved here: the exact two-parameter identity (0.2); the closed-form
  evaluation (0.3) of the single open constant \(I_{2,1/2}\); and the
  resulting exact sharp \(L^2\) boundary-gradient constant (0.4) at
  \(\alpha=\frac12\).
* The value (0.3) is expressed in terms of the incomplete beta function
  \(B_{1/2}(\frac12,\frac14)\) (equivalently one Gauss hypergeometric
  value). No reduction to a finite combination of Gamma values is
  claimed or proved.
* Not proved here: closed forms for \(I_{2,\alpha}\) for general
  \(\alpha\in(0,1)\), for general \(p\) in the sharp \(L^p\) constants
  \(2\int_0^\infty G_\alpha(y)^p\,dy\), or endpoint transition
  asymptotics as \(\alpha\downarrow0\) or \(\alpha\uparrow1\).
* Only the archived identity (1.2) is imported; all other steps are
  contained in this report. No literature-priority claim is made.
