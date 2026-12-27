# Critical and supercritical fractional Lichnerowicz orders: the sharp threshold at $s=\tfrac32$, logarithmic fundamental solution, and nonexistence of positive decaying compact-source data

**Member:** m1 (swarm `smy55p1ko`)  
**Status:** self-contained proofs and deterministic verification completed. This is a controlled Euclidean/fixed-chart continuation of the accepted fractional Lichnerowicz model; it is not a claim of a covariant replacement for Einstein gravity and makes no literature-priority claim.

---

## 1. Scope and main results

The accepted report of swarm `smy54b9w9`, member m6, settled the range
\[
1<s<\frac32,\qquad q=3-2s\in(0,1),
\]
where $A_s:=(-\Delta)^s$ has the positive, decaying fundamental solution $\kappa_s^{-1}|x|^{-q}$. Its Section 7 explicitly left open the critical order $s=\tfrac32$ and the range $\tfrac32<s<2$, where the coefficient changes sign and the fundamental solution ceases to decay. The archived Part VI report likewise treated its power $r^{-q}$ beyond $1<s<\tfrac32$ only as a formal continuation.

This report settles the remaining interval
\[
\frac32\le s<2.
\tag{1.1}
\]
Put
\[
p:=2s-3\in[0,1).
\tag{1.2}
\]
For $p=0$ ($s=\tfrac32$) the fundamental solution is logarithmic; for $p\in(0,1)$ it is the growing power $|x|^p$ with a negative normalization. The condition that a compact-source solution tend to zero at infinity changes from an arbitrary-charge condition in $1<s<\tfrac32$ to the exact zero-charge condition $\int\sigma=0$. As a consequence, no compactly supported nonnegative source admits a positive decaying solution of the fractional Hamiltonian constraint anywhere in $[3/2,2)$.

Throughout,
\[
\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx,
\qquad
\widehat{A_su}(\xi)=|\xi|^{2s}\widehat u(\xi)
\quad\text{in }\mathcal S'(\mathbb R^3),
\tag{1.3}
\]
with $A_1=-\Delta$. This is the same Fourier-multiplier extension used in the archived Part VI and in m6.

For $3/2<s<2$ define
\[
\kappa_s:=2^{2s}\pi^{3/2}\frac{\Gamma(s)}
{\Gamma\!\left(\frac{3-2s}{2}\right)}<0,
\tag{1.4}
\]
the analytic continuation of the archived coefficient $\kappa_s$ (the denominator is $\Gamma(-p/2)<0$). For $s=\tfrac32$ the formula has a pole and is replaced by the logarithmic kernel below.

### Theorem A (fundamental solutions and the decaying boundary-value problem)

1. **Critical order $s=\tfrac32$.** The locally integrable tempered function
   \[
   K_{3/2}(x):=-\frac{1}{2\pi^2}\log|x|
   \tag{1.5}
   \]
   satisfies, in $\mathcal S'(\mathbb R^3)$,
   \[
   A_{3/2}K_{3/2}=\delta_0,
   \qquad\text{equivalently}\qquad
   A_{3/2}\log|x|=-2\pi^2\delta_0.
   \tag{1.6}
   \]

2. **Supercritical orders $\tfrac32<s<2$.** With $p=2s-3\in(0,1)$ and $\kappa_s$ as in (1.4),
   \[
   A_s|x|^p=\kappa_s\,\delta_0,
   \qquad
   K_s(x):=\kappa_s^{-1}|x|^p,\qquad A_sK_s=\delta_0.
   \tag{1.7}
   \]
   In particular $K_s\asymp -|x|^p$ grows at infinity and $\kappa_s<0$.

3. **Exact solvability criterion for compactly supported sources.** Let
   $3/2\le s<2$ and $\sigma\in C_c(\mathbb R^3)$, and put
   \[
   Q:=\int_{\mathbb R^3}\sigma(y)\,dy.
   \tag{1.8}
   \]
   There exists a solution $u\in C^2(\mathbb R^3)\cap C_0(\mathbb R^3)$ of
   \[
   A_su=\sigma\quad\text{in }\mathcal S'(\mathbb R^3),
   \qquad u(x)\to0\quad(|x|\to\infty),
   \tag{1.9}
   \]
   **if and only if $Q=0$**. When $Q=0$, the solution is unique and is given by
   \[
   u(x)=\int_{\mathbb R^3}K_s(x-y)\,\sigma(y)\,dy .
   \tag{1.10}
   \]
   The regularity is $u\in C^2$ at $s=\tfrac32$, and $u\in C^3$ for $\tfrac32<s<2$. If $Q\ne0$, no solution of (1.9) exists in $C^2\cap C_0$. For $\sigma=0$ the unique decaying solution is $u=0$.

4. **No decaying point defect in $[3/2,2)$.** For every $3/2\le s<2$, the fundamental solution of $\delta_0$ grows at infinity (logarithmically at $s=\tfrac32$, as $|x|^p$ for $s>\tfrac32$). No distributional point-defect equation $A_su=\delta_0$ has a solution tending to $0$ at infinity.

### Theorem B (explicit far-field tails when $Q=0$)

Let $\operatorname{supp}\sigma\subset B(0,R_0)$, $Q=0$,
\[
m:=\int_{\mathbb R^3}y\,\sigma(y)\,dy\in\mathbb R^3,
\qquad
Q_2:=\int_{\mathbb R^3}|y|^2\sigma(y)\,dy,
\qquad
\|\sigma\|_1:=\int_{\mathbb R^3}|\sigma(y)|\,dy .
\tag{1.11}
\]
For $|x|=r\ge4R_0$ and $\omega=x/r$:

1. **At $s=\tfrac32$:**
   \[
   u(x)=\frac{\omega\cdot m}{2\pi^2\,r}+E_{3/2}(x),
   \qquad
   |E_{3/2}(x)|\le
   \frac{697}{196\pi^2}\frac{R_0^2\|\sigma\|_1}{r^2}.
   \tag{1.12}
   \]

2. **For $\tfrac32<s<2$:** define
   \[
   M_p:=\frac{p(2-p)}4\left(\frac{16}{7}\right)^{2-p/2}>0,
   \qquad
   C_p:=|\kappa_s|^{-1}\left(\frac p2+\frac{81}{32}M_p\right)>0,
   \qquad
   B_p:=-\frac p{\kappa_s}>0.
   \tag{1.13}
   \]
   Then $p-1=2s-4\in(-1,0)$ and
   \[
   u(x)=B_p\,(\omega\cdot m)\,r^{p-1}+E_p(x),
   \qquad
   |E_p(x)|\le
   C_p\,R_0^2\|\sigma\|_1\,r^{p-2}.
   \tag{1.14}
   \]
   The leading coefficient is continuous into the critical value:
   \[
   \lim_{p\downarrow0}B_p=\frac{1}{2\pi^2}.
   \tag{1.15}
   \]

If in addition $m=0$, then the displayed leading terms vanish and
$u(x)=O(r^{-2})$ at $s=\tfrac32$ and $u(x)=O(r^{p-2})=O(r^{2s-5})$ for $s>\tfrac32$.

### Theorem C (global obstruction for the nonlinear fractional Hamiltonian constraint)

Let $3/2\le s<2$, let $g\in C_c(\mathbb R^3)$ with $g\ge0$, and suppose
\[
\psi\in C^2(\mathbb R^3),\qquad \psi>0,\qquad \psi(x)\to1\quad(|x|\to\infty),
\qquad
A_s\psi=g\,\psi^5
\quad\text{in }\mathcal S'(\mathbb R^3).
\tag{1.16}
\]
If $g\not\equiv0$, no such $\psi$ exists. If $g\equiv0$, then $\psi\equiv1$ is the unique solution in this class.

More generally, for every compactly supported continuous source $\sigma$ whose equation admits a decaying solution, necessarily $\int\sigma=0$; at $s=\tfrac32$ this zero-charge condition is both necessary and sufficient, and the solution is the unique logarithmic convolution (1.5)--(1.10). In the nonlinear equation (1.16), $\psi>0$ forces $\int g\psi^5>0$ whenever $g\ge0$ is nonzero, giving the obstruction.

Thus the sharp boundary of existence of decaying nonnegative compact-source data in the continued fractional Lichnerowicz model is exactly
\[
s=\frac32.
\tag{1.17}
\]
For $1<s<\tfrac32$, m6 proved existence of a positive decaying solution with nonzero charge (and divergent ADM flux); at $s=\tfrac32$ the charge must vanish; for $\tfrac32<s<2$ it must again vanish, with a slower power tail $r^{-(4-2s)}$ only for signed zero-charge sources.

All constants in (1.4), (1.5), (1.6), (1.12), (1.13), (1.14) are explicit.

---

## 2. Distributional fundamental solutions

### 2.1 Homogeneous Fourier transforms

We use the following standard identity, already used in the archived Part VI and proved in m6 for the stated range.

**Lemma 2.1 (negative powers).** For every $0<q'<3$,
\[
\widehat{|x|^{-q'}}(\xi)
=c(q')\,|\xi|^{q'-3},
\qquad
c(q'):=2^{3-q'}\pi^{3/2}
\frac{\Gamma\!\left(\frac{3-q'}2\right)}{\Gamma\!\left(\frac{q'}2\right)}>0,
\tag{2.1}
\]
in $\mathcal S'(\mathbb R^3)$.

**Proof.** This is Lemma 2.1 of m6 (for the same range $0<q'<3$): use
$|x|^{-q'}=\Gamma(q'/2)^{-1}\int_0^\infty t^{q'/2-1}e^{-t|x|^2}dt$,
the Gaussian Fourier transform, and the substitution $u=|\xi|^2/(4t)$. $\square$

**Lemma 2.2 (analytic continuation to positive powers).** For $0<\alpha<1$,
\[
\widehat{|x|^{\alpha}}(\xi)
=c_+(\alpha)\,|\xi|^{-\alpha-3},
\qquad
c_+(\alpha):=
2^{\alpha+3}\pi^{3/2}
\frac{\Gamma\!\left(\frac{\alpha+3}{2}\right)}
{\Gamma\!\left(-\frac{\alpha}{2}\right)},
\tag{2.2}
\]
in the sense of homogeneous distributions (analytic continuation from the strip $-3<\operatorname{Re}\alpha<0$). Near $\alpha=0$,
\[
c_+(\alpha)=-2\pi^2\alpha+O(\alpha^2),
\qquad c_+'(0)=-2\pi^2.
\tag{2.3}
\]

**Proof.** For $-3<\operatorname{Re}\alpha<0$ the right side is the standard Fourier transform of the homogeneous locally integrable distribution $|x|^\alpha$; both sides are meromorphic in $\alpha$, with no poles in $0<\alpha<1$ (the poles of the numerator are at $\alpha=-3,-5,\dots$). This gives (2.2). Since $1/\Gamma(z)=z+O(z^2)$ at $z=0$ and
$2^3\pi^{3/2}\Gamma(3/2)=4\pi^2$, setting $z=-\alpha/2$ yields
$c_+(\alpha)=4\pi^2(-\alpha/2)+O(\alpha^2)=-2\pi^2\alpha+O(\alpha^2)$. $\square$

### 2.2 The critical fundamental solution $s=\tfrac32$

We apply the semigroup property $(-\Delta)^{\alpha+\beta}=(-\Delta)^\alpha(-\Delta)^\beta$ on tempered distributions.

For $0<\alpha<1$ in Lemma 2.2, the symbol of $A_{1/2}$ multiplies (2.2) by $|\xi|$, giving
\[
\widehat{A_{1/2}|x|^\alpha}(\xi)
=c_+(\alpha)|\xi|^{-\alpha-2}.
\tag{2.4}
\]
For $0<\alpha<1$, the right side is locally integrable near $\xi=0$ (the exponent lies in $(-3,-2)$). Differentiating (2.4) at $\alpha=0$ in $\mathcal S'$ is therefore justified; $\partial_\alpha|x|^\alpha|_{\alpha=0}=\log|x|$ and $c_+(0)=0$, so
\[
\widehat{A_{1/2}\log|x|}(\xi)
=c_+'(0)|\xi|^{-2}
=-2\pi^2|\xi|^{-2}.
\tag{2.5}
\]
By (2.1) with $q'=1$, $\widehat{|x|^{-1}}=4\pi|\xi|^{-2}$. Hence necessarily
\[
A_{1/2}\log|x|=-\frac{\pi}{2|x|}.
\tag{2.6}
\]
Now $A_{3/2}=A_1A_{1/2}$ and $A_1(1/|x|)=-\Delta(1/|x|)=4\pi\delta_0$, so
\[
A_{3/2}\log|x|
=A_1\left(-\frac{\pi}{2|x|}\right)
=-\frac{\pi}{2}\,4\pi\delta_0
=-2\pi^2\delta_0.
\tag{2.7}
\]
Dividing by $-2\pi^2$ proves (1.5)--(1.6). $\square$

### 2.3 The supercritical fundamental solution $\tfrac32<s<2$

Let $p=2s-3\in(0,1)$ and $s_0:=s-1\in(1/2,1)$, so $s=s_0+1$. Put $q':=2-p=5-2s\in(1,2)$.

First, in the weak/distributional sense,
\[
A_1|x|^p=-\Delta|x|^p=-p(p+1)|x|^{p-2}=-p(p+1)|x|^{-q'}.
\tag{2.8}
\]
Indeed, away from $0$ this is the ordinary radial Laplacian $\Delta r^p=p(p+1)r^{p-2}$; integration by parts on $B_\varepsilon$ against a test function has boundary flux $O(\varepsilon^{p+1})\to0$ because $p>0$, while $|x|^{p-2}=|x|^{-q'}$ is locally integrable in $\mathbb R^3$ since $q'<3$.

Next apply $A_{s_0}$ using (2.1) for $|x|^{-q'}$:
\[
\widehat{|x|^{-q'}}=c(q')|\xi|^{q'-3},
\qquad
\widehat{A_{s_0}|x|^{-q'}}
=|\xi|^{2s_0}c(q')|\xi|^{q'-3}.
\tag{2.9}
\]
Since
\[
2s_0+q'-3
=2(s-1)+(2-p)-3
=2s-2+5-2s-3=0,
\tag{2.10}
\]
the right side is the constant $c(q')$. Its inverse Fourier transform is $c(q')\delta_0$, so
\[
A_s|x|^p
=A_{s_0}\bigl(A_1|x|^p\bigr)
=-p(p+1)c(q')\delta_0.
\tag{2.11}
\]
It remains to identify the coefficient. With $q'=2-p$,
\[
c(2-p)=2^{1+p}\pi^{3/2}\frac{\Gamma\!\left(\frac{1+p}{2}\right)}
{\Gamma\!\left(1-\frac p2\right)}.
\]
Using $s=(p+3)/2$ and $3-2s=-p$, one has
\[
\frac{\kappa_s}{-p(p+1)c(2-p)}
=
\frac{2^{p+3}\Gamma\!\left(\frac{p+3}{2}\right)/\Gamma(-p/2)}
{-p(p+1)\,2^{1+p}\Gamma\!\left(\frac{p+1}{2}\right)/\Gamma(1-p/2)}
\tag{2.12}
\]
which simplifies, using
$\Gamma\!\left(\frac{p+3}{2}\right)/\Gamma\!\left(\frac{p+1}{2}\right)=\frac{p+1}{2}$
and $\Gamma(1-p/2)=(-p/2)\Gamma(-p/2)$, to
\[
\frac{4\cdot\frac{p+1}{2}\cdot\left(-\frac p2\right)}
{-p(p+1)}=1.
\tag{2.13}
\]
Thus $-p(p+1)c(2-p)=\kappa_s$, proving (1.7). Because $\Gamma(s)>0$ and $\Gamma(-p/2)<0$ for $p\in(0,1)$, one has $\kappa_s<0$. $\square$

---

## 3. The decaying boundary-value problem

### 3.1 Existence, regularity and convolution representation

Let $\sigma\in C_c(\mathbb R^3)$. Since $K_s$ is locally integrable and tempered ($\log|x|$ at criticality, $|x|^p$ with $p<1$ otherwise), the convolution
\[
u_0(x):=\int_{\mathbb R^3}K_s(x-y)\sigma(y)\,dy
\tag{3.1}
\]
is well defined as a function (the $(x-y)$-integral is over the compact support of $\sigma$) and belongs to $\mathcal S'$. Convolution with compactly supported distributions gives
\[
A_su_0=(A_sK_s)*\sigma=\delta_0*\sigma=\sigma
\quad\text{in }\mathcal S'.
\tag{3.2}
\]

**Regularity.**

- At $s=\tfrac32$, $K_{3/2}(z)=-\frac{1}{2\pi^2}\log|z|$ has derivatives of order $k=1,2$ bounded by $C_k|z|^{-k}$. In dimension $3$,
  $|z|^{-1},|z|^{-2}\in L^1_{\mathrm{loc}}(\mathbb R^3)$
  because $\int_0^\varepsilon r^{2-k}dr<\infty$ for $k<3$. Translation continuity in $L^1_{\mathrm{loc}}$ then gives
  $u_0\in C^2(\mathbb R^3)$.

- For $p\in(0,1)$, the kernel $|z|^p$ has derivatives of order $|\alpha|\le3$ bounded by $C_\alpha|z|^{p-|\alpha|}$. Since $p-3>-3$, these derivatives lie in $L^1_{\mathrm{loc}}(\mathbb R^3)$ because
  $\int_0^\varepsilon r^{2+p-3}dr=\int_0^\varepsilon r^{p-1}dr<\infty$. Hence $u_0\in C^3(\mathbb R^3)\subset C^2(\mathbb R^3)$.

Thus the constructed solution always lies in $C^2$. $\square$

### 3.2 Far-field expansion and the zero-charge condition

Let $\operatorname{supp}\sigma\subset B(0,R_0)$ and $|x|=r\ge4R_0$, $\omega=x/r$. For $y\in\operatorname{supp}\sigma$ put
\[
a:=\frac{\omega\cdot y}{r},\qquad
b:=\frac{|y|^2}{r^2},\qquad
z:=-2a+b.
\tag{3.3}
\]
Then $|a|\le R_0/r\le1/4$, $|b|\le1/16$, and
\[
|z|\le 2\frac{R_0}{r}+\frac{R_0^2}{r^2}\le\frac9{16},
\qquad
z^2\le\frac{81}{16}\frac{R_0^2}{r^2}.
\tag{3.4}
\]
Also
\[
|x-y|=r|1+z|^{1/2}.
\tag{3.5}
\]

#### 3.2.1 Critical case $s=\tfrac32$

Here
\[
\frac12\log(1+z)=\frac z2+h(z),\qquad
h(z):=\frac12\log(1+z)-\frac z2 .
\tag{3.6}
\]
On $|z|\le9/16$, $|h''(z)|=\frac{1}{2(1+z)^2}\le\frac{128}{49}$, so Taylor's formula at $z=0$ (where $h(0)=h'(0)=0$) gives
\[
|h(z)|\le\frac12\sup_{|\zeta|\le9/16}|h''(\zeta)|\,z^2
\le\frac{64}{49}z^2
\le\frac{324}{49}\frac{R_0^2}{r^2}.
\tag{3.7}
\]
Since
\[
\log|r\omega-y|=\log r+\frac12\log(1+z)
=\log r-a+\frac b2+h(z),
\tag{3.8}
\]
we have, for $u_0=K_{3/2}*\sigma$,
\[
u_0(r\omega)
=-\frac{1}{2\pi^2}\int_{\mathbb R^3}
\left[\log r-a+\frac b2+h(z)\right]\sigma(y)\,dy .
\tag{3.9}
\]
If $Q\ne0$, the term $-\frac{Q}{2\pi^2}\log r$ dominates and the remaining integrals are uniformly bounded as $r\to\infty$:
\[
u_0(r\omega)
=-\frac{Q}{2\pi^2}\log r+O(1)
\qquad(r\to\infty).
\tag{3.10}
\]
If $Q=0$, the $\log r$ term drops. Since $\int a\,\sigma=(\omega\cdot m)/r$,
\[
u_0(r\omega)
=\frac{\omega\cdot m}{2\pi^2r}
-\frac{1}{4\pi^2}\int b\,\sigma
-\frac{1}{2\pi^2}\int h(z)\sigma .
\tag{3.11}
\]
Using $|b|\le R_0^2/r^2$ and (3.7),
\[
\left|u_0(r\omega)-\frac{\omega\cdot m}{2\pi^2r}\right|
\le\left(\frac{1}{4\pi^2}+\frac{324}{49}\frac{1}{2\pi^2}\right)
\frac{R_0^2\|\sigma\|_1}{r^2}
=
\frac{1}{2\pi^2}\left(\frac12+\frac{324}{49}\right)
\frac{R_0^2\|\sigma\|_1}{r^2}
=
\frac{697}{196\pi^2}\frac{R_0^2\|\sigma\|_1}{r^2},
\tag{3.12}
\]
which is (1.12).

#### 3.2.2 Supercritical case $\tfrac32<s<2$

Put $f_p(z):=(1+z)^{p/2}$. On $|z|\le9/16$, $1+z\ge7/16$, and
\[
f_p''(z)=\frac p2\left(\frac p2-1\right)(1+z)^{p/2-2},
\tag{3.13}
\]
so, because $p\in(0,1)$,
\[
|f_p''(z)|
\le\frac{p(2-p)}4(1+z)^{p/2-2}
\le M_p:=\frac{p(2-p)}4\left(\frac{16}{7}\right)^{2-p/2}.
\tag{3.14}
\]
Taylor's formula gives
\[
(1+z)^{p/2}=1+\frac p2 z+r_p(z),
\qquad
|r_p(z)|\le\frac{M_p}{2}z^2
\le\frac{81M_p}{32}\frac{R_0^2}{r^2}.
\tag{3.15}
\]
Since
\[
|r\omega-y|^p=r^p(1+z)^{p/2}
=r^p-\frac p2 r^p z+r^p r_p(z)
\tag{3.16}
\]
and $\frac p2 r^p z=-p r^{p-1}(\omega\cdot y)+\frac p2 r^{p-2}|y|^2$, we obtain
\[
u_0(r\omega)
=\kappa_s^{-1}\int_{\mathbb R^3}
\left[r^p-p\,r^{p-1}(\omega\cdot y)
+\frac p2 r^{p-2}|y|^2+r^p r_p(z)\right]\sigma(y)\,dy .
\tag{3.17}
\]
If $Q\ne0$, the leading term is $\kappa_s^{-1}Qr^p$, with $p>0$:
\[
u_0(r\omega)
=\kappa_s^{-1}Q\,r^p+O(r^{p-1})
\qquad(r\to\infty).
\tag{3.18}
\]
If $Q=0$, the $r^p$ term drops and
\[
u_0(r\omega)
=\frac{-p}{\kappa_s}(\omega\cdot m)r^{p-1}
+\kappa_s^{-1}\left(\frac p2 r^{p-2}Q_2+r^p\int r_p(z)\sigma\right),
\tag{3.19}
\]
so with $B_p=-p/\kappa_s$ and (3.15),
\[
\left|u_0(r\omega)-B_p(\omega\cdot m)r^{p-1}\right|
\le
|\kappa_s|^{-1}
\left(\frac p2+\frac{81M_p}{32}\right)
R_0^2\|\sigma\|_1 r^{p-2},
\tag{3.20}
\]
which is (1.14) with $C_p$ from (1.13).

Finally, as $p\downarrow0$ we have $\Gamma(-p/2)\sim-2/p$, so
\[
\kappa_s\sim 2^{3}\pi^{3/2}\Gamma\!\left(\frac32\right)
\frac{1}{-2/p}
=4\pi^2\left(-\frac p2\right)
=-2\pi^2p,
\tag{3.21}
\]
and therefore
\[
B_p=-\frac p{\kappa_s}\longrightarrow\frac{1}{2\pi^2},
\tag{3.22}
\]
which proves (1.15). $\square$

### 3.3 Uniqueness and necessity of $Q=0$

Let $u\in C^2(\mathbb R^3)\cap C_0(\mathbb R^3)$ solve $A_su=\sigma$, and let $u_0=K_s*\sigma$ be the convolution constructed above. Both $u$ and $u_0$ are tempered distributions (indeed $u$ is bounded, and $u_0=O(\log r)$ or $O(r^p)$ for large $r$). Thus
\[
|\xi|^{2s}\bigl(\widehat u-\widehat u_0\bigr)=0
\quad\text{in }\mathcal S'.
\tag{3.23}
\]
On $\mathbb R^3\setminus\{0\}$ the multiplier $|\xi|^{2s}$ is smooth and nonzero, so $\widehat u-\widehat u_0$ vanishes there; hence it is supported at $\{0\}$. Every distribution supported at one point is a finite linear combination of derivatives of $\delta_0$, whose inverse Fourier transform is a polynomial. Therefore
\[
u(x)=u_0(x)+P(x)
\tag{3.24}
\]
for some polynomial $P$.

Now fix any ray $\omega_0\in S^2$ and let $r\to\infty$.

- If $s=\tfrac32$ and $Q\ne0$, (3.10) and $u(r\omega_0)\to0$ would force
  $P(r\omega_0)=\frac{Q}{2\pi^2}\log r+O(1)$. But $r\mapsto P(r\omega_0)$ is a univariate polynomial; dividing by $\log r$, a nonzero polynomial of positive degree diverges faster than $\log r$, while a constant divided by $\log r$ tends to $0$. It cannot tend to the nonzero value $Q/(2\pi^2)$. Contradiction.

- If $\tfrac32<s<2$ and $Q\ne0$, (3.18) and $u(r\omega_0)\to0$ force
  \[
  P(r\omega_0)=-\kappa_s^{-1}Q\,r^p+O(r^{p-1}).
  \]
  Dividing by $r^p$ gives $P(r\omega_0)/r^p\to-\kappa_s^{-1}Q\ne0$. For a polynomial and $0<p<1$, however, $P(r\omega_0)/r^p$ tends to $0$ if $P$ is constant and has absolute value growing like $r^{d-p}\to\infty$ if its degree is $d\ge1$; it cannot have a finite nonzero limit. Contradiction.

Thus necessarily $Q=0$.

Conversely, if $Q=0$, the estimates (1.12) and (1.14) give $u_0(r\omega)\to0$ uniformly in $\omega$, so $u_0\in C_0(\mathbb R^3)$. Then (3.24) and $u,u_0\to0$ imply $P(r\omega)\to0$ as $r\to\infty$ along every ray. A polynomial with this property is identically zero (look at its highest homogeneous part). Hence $P=0$ and $u=u_0$. This proves uniqueness and the sufficiency of $Q=0$, completing Theorem A and Theorem B. $\square$

### 3.4 Point defects

Suppose $A_su=\delta_0$ and $u\to0$. The same Fourier-support argument gives $u-Q_0K_s$ equal to a polynomial for every constant $Q_0$. At $s=\tfrac32$, $K_{3/2}$ grows like $-(1/(2\pi^2))\log r$; at $s>\tfrac32$, $K_s$ grows like $\kappa_s^{-1}r^p$ with a noninteger exponent $p\in(0,1)$ and negative coefficient. Along any ray, no polynomial can cancel a logarithmic divergence or a noninteger power $r^p$ to leave a limit $0$. Hence no decaying point-defect solution exists. This also shows why the formal continued family $\psi_C=1+Cr^{-q}$ with $q=3-2s\le0$ cannot serve as a decaying defect: at $s=\tfrac32$ it is constant, and for $s>\tfrac32$ it grows like $r^{2s-3}\to\infty$. $\square$

---

## 4. The nonlinear fractional Hamiltonian constraint

Consider the time-symmetric fractional Hamiltonian constraint in the fixed Euclidean chart,
\[
A_s\psi=g\,\psi^5,\qquad
g:=2\pi G\rho\in C_c(\mathbb R^3),\quad g\ge0,
\qquad
\psi>0,\quad \psi(x)\to1.
\tag{4.1}
\]
Since $A_s1=0$ for every $s>0$, setting $u:=\psi-1$ gives
\[
A_su=g(1+u)^5,\qquad u\to0.
\tag{4.2}
\]
If $\psi\in C^2$ and $\psi\to1$, then $u\in C^2\cap C_0$, and
$\sigma:=g(1+u)^5$ is continuous with compact support (because $g\in C_c$ and $\psi$ is continuous, hence bounded on the compact support of $g$). By Theorem A, a solution can exist only if
\[
0=Q=\int_{\mathbb R^3}\sigma(x)\,dx
=\int_{\mathbb R^3}g(x)\psi(x)^5\,dx .
\tag{4.3}
\]
If $g\not\equiv0$, then $g\ge0$ and $\psi>0$ imply $\int g\psi^5>0$, contradicting (4.3). Hence no positive decaying solution exists. If $g\equiv0$, then $\sigma=0$ and Theorem A gives $u=0$, i.e. $\psi\equiv1$.

This proves Theorem C. At the critical order $s=\tfrac32$ the obstruction is purely the zero-total-charge condition for the logarithmic kernel; for $s\in(\tfrac32,2)$ the growing fundamental solution $|x|^p$ makes the same condition necessary. By contrast, for $1<s<\tfrac32$ the exponent $q=3-2s$ is positive, the kernel decays, and m6 constructed positive solutions with $Q>0$ (whose ADM flux nevertheless diverges). Thus $s=\tfrac32$ is the exact threshold. $\square$

---

## 5. Deterministic verification

The script `verify.py` performs independent symbolic and numerical checks:

1. high-precision checks at several $p\in(0,1)$ of the normalization identity
   $\kappa_s=-p(p+1)c(2-p)$, of $\kappa_s<0$, and of the critical limits
   $\kappa_s/(-2\pi^2p)\to1$ and $B_p=-p/\kappa_s\to1/(2\pi^2)$;
2. verification of the critical Fourier constant
   $c_+'(0)=-2\pi^2$ and of the semigroup constants leading to
   $A_{3/2}\log|x|=-2\pi^2\delta_0$ and
   $K_{3/2}(x)=-(1/(2\pi^2))\log|x|$;
3. deterministic two-dimensional Gauss--Legendre quadrature of the convolution
   $K_s*\sigma$ for a compactly supported zero-charge nonradial source
   $\sigma(y)=y_3(1-|y|^2)^3\mathbf 1_{\{|y|<1\}}$ with nonzero dipole moment,
   at $s=\tfrac32$ and at $s=1.625,1.75,1.875$; comparison of the numerical value
   with the leading terms (1.12) and (1.14) and verification of the explicit
   error bounds $C_0$ and $C_p$;
4. quadrature of the convolution for a nonzero-charge radial source
   $\sigma(y)=(1-|y|^2)^3\mathbf 1_{\{|y|<1\}}$, verifying the logarithmic
   increment $-(Q/(2\pi^2))\log 2$ at the critical order and the growth
   $\kappa_s^{-1}Q r^p$ for $p\in(0,1)$;
5. checks that all declared constants are positive and that the saved output
   ends with `ALL CHECKS PASSED`.

The script uses only deterministic Gauss--Legendre nodes and high-precision
`mpmath` arithmetic for constants; no random sampling is used. Its full saved
output is in `verify_output.txt`.

---

## 6. Hypotheses, limitations and open points

1. **Fixed Euclidean chart and inherited dilation obstruction.** The operator is $A_s=(-\Delta)^s$ in the isotropic chart, with
   $\mathcal R_s[\psi]=8\psi^{-5}A_s\psi$. The archived dilation obstruction
   (weight $\lambda^{2-2s}$) is unchanged. No covariant geometric fractional conformal Laplacian is analyzed, and no statement about general relativity beyond this prescribed constraint model is asserted.
2. **Order interval.** The report covers $\tfrac32\le s<2$. At $s=2$ one has $p=1$ and the decay exponent $4-2s$ vanishes; the kernel is no longer $C^3$-smooth and the decaying classification changes. Orders $s\ge2$ are not treated. On the other hand, $1<s<\tfrac32$ was settled by m6 and is not reproved here.
3. **Uniqueness class.** Uniqueness is proved in $C^2\cap C_0$. Polynomial or growing solutions are not classified except insofar as they appear in the Fourier-kernel argument. Boundary-value problems on bounded domains with prescribed traces are not treated.
4. **Signed zero-charge sources.** For $s\in[3/2,2)$ and $Q=0$, existence and uniqueness hold for every $\sigma\in C_c$. Their pointwise sign is not controlled: at $s>\tfrac32$ the kernel $|x|^p$ has a negative coefficient and at $s=\tfrac32$ the logarithm changes sign. No maximum principle, positivity, minimal-sphere/throat geometry, or mass inequality is claimed for these zero-charge solutions.
5. **Nonlinear equation.** The no-solution theorem is unconditional for nonnegative compact sources in $[3/2,2)$, but no existence theorem for signed sources satisfying a nonlinear zero-charge compatibility condition is given. The small-source existence of m6 remains restricted to $1<s<\tfrac32$.
6. **No literature priority.** All identities are derived from standard distribution theory and Fourier analysis for the specified model; no claim is made about priority in the fractional-PDE or fractional-gravity literature.

---

## 7. Provenance

The separation between classical ingredients, archived/accepted prior material, and results newly obtained here is recorded in `sources.md`. The prior reports are the archived Part VI report `.ultramath/smy3iinmw/m8/report.md` and the accepted m6 report `results/fractional_general_relativity_findings_ii/swarm_smy54b9w9_m6/report.md`. The present report does not reprove any archived $0<s<1$ or accepted $1<s<\tfrac32$ theorem; it settles the critical and supercritical remainder $\tfrac32\le s<2$ left open by their scope sections.
