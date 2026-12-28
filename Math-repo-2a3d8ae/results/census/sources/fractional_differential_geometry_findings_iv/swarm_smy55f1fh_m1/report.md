# Regional fractional-harmonic profiles on an interval: critical rigidity, exact boundary layer, and critical point capacity

**Member:** `m1` — **swarm:** `smy55f1fh` — **direction:** `d4` (target P7, Part VI open point 1 and 3).
**Status:** complete self-contained proofs for the critical/ subcritical rigidity and point-capacity results; the supercritical boundary-layer theorem uses two explicitly stated classical boundary-regularity/Hopf inputs (Fall 2022; Abatangelo--Fall--Temgoua 2022). Deterministic verification in `verify.py`; saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`. No claim of literature priority is made. Provenance is separated in `sources.md`.

---

## 0. Results in one page

Let \(0<s<1\) and let \(L_s\) be the unnormalized **regional fractional Laplacian** on the interval \((0,1)\),
\[
 L_s u(x):=\operatorname{PV}\int_0^1\frac{u(x)-u(y)}{|x-y|^{1+2s}}\,dy ,
 \qquad x\in(0,1),
\tag{0.1}
\]
with regional Gagliardo energy
\[
 E_s(u):=\int_0^1\int_0^1\frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}\,dx\,dy .
\tag{0.2}
\]
Multiplying (0.1) by a positive normalizing constant does not affect the equation \(L_su=0\) or the capacity discussed below. This is precisely the operator \(\mathcal L_\alpha\) and the energy of Part VI of the archived volume I with \(\alpha=s\).

### Theorem A (critical and subcritical rigidity)

1. **Subcritical orders \(0<s<\frac12\).** If \(u\in C([0,1])\) is bounded and \(L_su(x)=0\) for every \(x\in(0,1)\) in the symmetric principal-value sense, then \(u\) is constant. In particular, no nonconstant regional fractional-harmonic profile exists with Dirichlet endpoint traces \(u(0)=0,u(1)=1\).
2. **Critical order \(s=\frac12\).** If \(u\in L^\infty(0,1)\), \(E_{1/2}(u)<\infty\), and \(L_{1/2}u=0\) in the weak sense
   \[
   \int_0^1\int_0^1 \frac{(u(x)-u(y))(\varphi(x)-\varphi(y))}{|x-y|^2}\,dx\,dy=0
   \qquad\forall\,\varphi\in C_c^\infty(0,1),
   \tag{0.3}
   \]
   then \(u\) is constant a.e. (and continuous representatives are constant on \([0,1]\)).
3. **Sharpness at \(s=\frac12\).** The critical form is conformally equivalent to the translation-invariant form on \(\mathbb R\)
   \[
   Q(v):=\int_{\mathbb R}\int_{\mathbb R}\frac{(v(t)-v(s))^2}{4\sinh^2\!\big((t-s)/2\big)}\,dt\,ds,
   \qquad v(t)=u\!\left(\frac{e^t}{1+e^t}\right),
   \tag{0.4}
   \]
   whose Fourier multiplier is the explicit positive function
   \[
   \lambda(\xi)=\pi|\xi|\coth(\pi|\xi|)-1,\qquad \xi\ne0,\qquad \lambda(0)=0,
   \tag{0.5}
   \]
   and
   \[
   Q(v)=\frac1\pi\int_{\mathbb R}\lambda(\xi)\,|\widehat v(\xi)|^2\,d\xi
   \quad (v\in C_c^\infty(\mathbb R)).
   \tag{0.6}
   \]
   The zeros of \(\lambda\) are exactly \(\{0\}\), with \(\lambda(\xi)\sim\frac{\pi^2}{3}\xi^2\); this yields Theorem A(2).

### Theorem B (supercritical existence and exact boundary layer)

Let \(\frac12<s<1\), put \(\beta:=2s-1\in(0,1)\). Define
\[
 \mathcal A_s:=\{u\in H^s(0,1): u(0)=0,\ u(1)=1\}.
\tag{0.7}
\]
Then:
1. \(E_s\) attains a unique minimum on \(\mathcal A_s\). The minimizer \(u_s\) is in \(C^\infty(0,1)\cap C([0,1])\), solves \(L_su_s=0\) pointwise in \((0,1)\) and weakly, and satisfies
   \[
   0\le u_s(x)+u_s(1-x)=1,\qquad
   1-(1-x)^\beta\le u_s(x)\le x^\beta
   \quad(0\le x\le1).
   \tag{0.8}
   \]
   In particular \(u_s(x)+u_s(1-x)=1\) (symmetry about \(\tfrac12\)).
2. There exists a constant \(C_s\in(0,1]\) such that
   \[
   \boxed{\ \lim_{x\downarrow0}\frac{u_s(x)}{x^{2s-1}}
   =\lim_{x\uparrow1}\frac{1-u_s(x)}{(1-x)^{2s-1}}=C_s\in(0,1].\ }
   \tag{0.9}
   \]
   Thus the exact boundary layer at both endpoints is \(x^{2s-1}\) (resp. \((1-x)^{2s-1}\)), and \(u_s(x)/x^{2s-1}\) and \((1-u_s(x))/(1-x)^{2s-1}\) extend continuously to the endpoints with the same strictly positive value.
3. Equivalently, for every \(\varepsilon>0\) there is \(x_\varepsilon\in(0,1)\) and a constant \(C(\varepsilon,s)>0\) such that
   \[
   |u_s(x)-C_s x^{2s-1}|\le C(\varepsilon,s)\,x^{2s-1+\frac12}
   \quad (0<x\le\varepsilon),
   \tag{0.10}
   \]
   so the convergence in (0.9) is at least \(O(x^{1/2})\). The constant \(C_s\) is characterized by the limit (0.9); an exact closed form for it is not claimed. Numerical collocation values (not used in the proof) are given in Section 5: e.g. \(C_{3/4}=0.6460\ldots\), \(C_{0.9}=0.8276\ldots\).

### Theorem C (critical capacity of a point on the interval)

For compact \(K\subset(0,1)\) define the regional capacity
\[
 \operatorname{cap}_s(K):=\inf\Big\{\int_0^1\int_0^1
 \frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}\,dx\,dy:\ 
 u\in C_c^\infty(0,1),\ u\ge1\text{ on }K\Big\}.
\tag{0.11}
\]
Then:
1. For every \(0<s\le\frac12\) and every point \(x_0\in(0,1)\) one has \(\operatorname{cap}_s(\{x_0\})=0\).
2. At the critical line \(s=\frac12\) the vanishing is quantitative. For \(x_0\in(0,1)\), put \(t_0:=\log\frac{x_0}{1-x_0}\) and, for \(R>1\),
   \[
   v_R(t):=\Big(1-\frac{|t-t_0|}{R}\Big)_+,\qquad
   u_R(x):=v_R\!\left(\log\frac{x}{1-x}\right).
   \tag{0.12}
   \]
   Then \(u_R\in C_c(0,1)\cap H^{1/2}(0,1)\), \(u_R(x_0)=1\), \(0\le u_R\le1\), and
   \[
   E_{1/2}(u_R)=\frac{4\pi^2}{3R}+O(R^{-3/2})\qquad(R\to\infty).
   \tag{0.13}
   \]
   Consequently \(\operatorname{cap}_{1/2}(\{x_0\})=0\), with the explicit logarithmic rate \(O(1/R)\).
3. For \(\frac12<s<1\) and every \(x_0\in(0,1)\), \(\operatorname{cap}_s(\{x_0\})>0\).

Thus \(s=\frac12\) is a sharp critical order for the regional kernel on an interval: point capacity vanishes at and below \(s=\frac12\), has the exact logarithmic trial profile (0.13) at \(s=\frac12\), and becomes strictly positive above it.

---

## 1. Setup, the conformal critical form, and the Fourier multiplier

All integrals in (0.2) are over \((0,1)^2\). For \(0<s<1\), the kernel \(|x-y|^{-1-2s}\) is integrable in \((0,1)^2\) only for \(s<\frac12\); for \(s\ge\frac12\) the definition of \(L_su\) is the symmetric principal value, and \(E_s\) is always finite for \(u\in H^s(0,1)\) because the numerator cancels linearly near the diagonal. We write
\[
 B_s(u,v):=\int_0^1\int_0^1
 \frac{(u(x)-u(y))(v(x)-v(y))}{|x-y|^{1+2s}}\,dx\,dy,
 \qquad B_s(u,u)=E_s(u).
\tag{1.1}
\]

### 1.1 Conformal change at \(s=\frac12\)

Let
\[
 \sigma(t):=\frac{e^t}{1+e^t},\qquad t\in\mathbb R,\qquad
 \sigma'(t)=\sigma(t)(1-\sigma(t))>0,
\tag{1.2}
\]
with inverse \(\sigma^{-1}(x)=\log\frac{x}{1-x}\). For \(x=\sigma(t)\), \(y=\sigma(s)\),
\[
 x-y=\frac{e^t-e^s}{(1+e^t)(1+e^s)}
      =\frac{2e^{(t+s)/2}\sinh\!\big((t-s)/2\big)}
              {(1+e^t)(1+e^s)} .
\]
Since \(dx=\frac{e^t}{(1+e^t)^2}dt\), \(dy=\frac{e^s}{(1+e^s)^2}ds\), direct cancellation yields the exact identity
\[
 \frac{dx\,dy}{|x-y|^2}
 =\frac{dt\,ds}{4\sinh^2\!\big((t-s)/2\big)}
 =:K(t-s)\,dt\,ds .
\tag{1.3}
\]
This is the change of variables used in Part VI of volume I in the critical case \(\alpha p=1\).

### 1.2 Fourier symbol of the critical kernel

Let \(K(r):=(4\sinh^2(r/2))^{-1}\). For \(r\ne0\),
\[
 K(r)=\sum_{n=1}^{\infty}n\,e^{-n|r|}.
\tag{1.4}
\]
Indeed, for \(r>0\), \(4\sinh^2(r/2)=e^r(1-e^{-r})^2\), so \(K(r)=e^{-r}(1-e^{-r})^{-2}=\sum_{n\ge1}ne^{-nr}\). For \(v\in C_c^\infty(\mathbb R)\) set
\[
 Q(v):=\int_{\mathbb R}\int_{\mathbb R}(v(t)-v(s))^2K(t-s)\,dt\,ds .
\tag{1.5}
\]
Substituting \(s=t-r\) and using Parseval in \(t\),
\[
 Q(v)=\frac1\pi\int_{\mathbb R}\lambda(\xi)\,|\widehat v(\xi)|^2\,d\xi,
 \qquad
 \lambda(\xi):=\int_{\mathbb R}(1-e^{-i\xi r})K(r)\,dr
 =\int_{\mathbb R}(1-\cos\xi r)K(r)\,dr .
\tag{1.6}
\]
Using (1.4) and absolute convergence for fixed \(\xi\),
\[
 \begin{aligned}
 \lambda(\xi)
 &=2\sum_{n=1}^\infty n\int_0^\infty (1-\cos\xi r)e^{-nr}\,dr\\
 &=2\sum_{n=1}^\infty n\Big(\frac1n-\frac{n}{n^2+\xi^2}\Big)
 =2\xi^2\sum_{n=1}^\infty\frac1{n^2+\xi^2}.
 \end{aligned}
\tag{1.7}
\]
The partial-fraction identity
\(\sum_{n=1}^\infty\frac1{n^2+a^2}=\frac{\pi a\coth(\pi a)-1}{2a^2}\)
(for \(a>0\)) gives
\[
 \lambda(\xi)=\pi|\xi|\coth(\pi|\xi|)-1 .
\tag{1.8}
\]
At \(\xi=0\) this extends smoothly by \(\lambda(0)=0\), since
\[
 \lambda(\xi)=2\xi^2\sum_{n\ge1}\frac1{n^2+\xi^2}
 =\frac{\pi^2}{3}\xi^2-\frac{\pi^4}{45}\xi^4+\cdots .
\tag{1.9}
\]
For every \(\xi\ne0\), \(\coth(\pi|\xi|)>1/(\pi|\xi|)\), hence \(\lambda(\xi)>0\); thus
\[
 \{\xi\in\mathbb R:\lambda(\xi)=0\}=\{0\}.
\tag{1.10}
\]
We shall also use the global bounds, immediate from (1.7) and the elementary inequalities \(\coth y\le1+1/y\) and \(1/(n^2+\xi^2)\le1/n^2\),
\[
 0<\lambda(\xi)\le\min\big(\pi|\xi|,\tfrac{\pi^2}{3}\xi^2\big)\qquad(\xi\ne0).
\tag{1.11}
\]

---

## 2. Proof of Theorem A: critical and subcritical rigidity

### 2.1 Subcritical order \(0<s<\frac12\)

Assume \(u\in C([0,1])\) is bounded and \(L_su(x)=0\) for all \(x\in(0,1)\) in the symmetric principal-value sense. Since \(s<1/2\), the kernel is integrable in the square:
\[
 \int_0^1\int_0^1\frac{dx\,dy}{|x-y|^{1+2s}}
 =2\int_0^1\int_0^y (y-x)^{-1-2s}\,dx\,dy
 =\frac{1}{s(1-2s)}<\infty .
\tag{2.1}
\]
Therefore
\[
 \int_0^1\int_0^1 |u(x)(u(x)-u(y))|\,|x-y|^{-1-2s}\,dx\,dy
 \le 2\|u\|_\infty^2\cdot\frac{1}{s(1-2s)}<\infty .
\tag{2.2}
\]
For \(\varepsilon>0\), put
\[
 I_\varepsilon:=\int_{\{|x-y|>\varepsilon\}}u(x)\frac{u(x)-u(y)}{|x-y|^{1+2s}}\,dx\,dy .
\]
By Fubini and the dominated convergence theorem (with the integrable majorant from (2.2)) and the pointwise equation \(L_su(x)=0\),
\[
 \lim_{\varepsilon\downarrow0}I_\varepsilon
 =\int_0^1 u(x)\left(\operatorname{PV}\int_0^1\frac{u(x)-u(y)}{|x-y|^{1+2s}}\,dy\right)dx
 =0 .
\tag{2.3}
\]
On the other hand, by interchanging \(x\) and \(y\) on the same symmetric truncated domain,
\(2I_\varepsilon=\int_{\{|x-y|>\varepsilon\}}(u(x)-u(y))^2|x-y|^{-1-2s}dxdy\).
Letting \(\varepsilon\downarrow0\) gives
\[
 0=2\lim_{\varepsilon\downarrow0}I_\varepsilon=E_s(u).
\tag{2.4}
\]
Since the kernel is strictly positive off the diagonal, \(E_s(u)=0\) implies \(u(x)=u(y)\) for a.e. \((x,y)\), hence \(u\) is constant a.e.; continuity gives constant everywhere. This proves Theorem A(1).

### 2.2 Critical order \(s=\frac12\)

Assume \(u\in L^\infty(0,1)\), \(E_{1/2}(u)<\infty\), and (0.3) holds. Set \(v(t):=u(\sigma(t))\), where \(\sigma\) is given by (1.2). By (1.3),
\[
 Q(v)=\int_{\mathbb R}\int_{\mathbb R}(v(t)-v(s))^2K(t-s)\,dt\,ds
 =E_{1/2}(u)<\infty .
\tag{2.5}
\]
For any \(\psi\in C_c^\infty(\mathbb R)\), the function \(\varphi(x):=\psi(\sigma^{-1}(x))\) lies in \(C_c^\infty(0,1)\), and (1.3) gives
\[
 0=B_{1/2}(u,\varphi)
 =\int_{\mathbb R}\int_{\mathbb R}(v(t)-v(s))(\psi(t)-\psi(s))K(t-s)\,dt\,ds
 =B_Q(v,\psi).
\tag{2.6a}
\]
Here we use the elementary symmetry identity
\[
 B_Q(v,\psi)=2\int_{\mathbb R}v(t)\,(L_Q\psi)(t)\,dt,
 \qquad (L_Q\psi)(t):=\operatorname{PV}\int_{\mathbb R}(\psi(t)-\psi(s))K(t-s)\,ds,
\tag{2.6b}
\]
which follows by truncating \(|t-s|>\varepsilon\), splitting the difference and interchanging \(t,s\) in the second term, then letting \(\varepsilon\downarrow0\); because \(v\in L^\infty\) and \(\psi\in C_c^\infty(\mathbb R)\), the resulting integrals are absolutely convergent. The operator \(L_Q\) has Fourier symbol \(\lambda\) by (1.6)--(1.7). Since \(v\in L^\infty(\mathbb R)\) and \(\psi\) is compactly supported, \(L_Q\psi(t)\) decays exponentially as \(|t|\to\infty\) (indeed it is a convolution of \(\psi\) with \(K\), whose tail is \(O(e^{-|t|})\)), so \(\int v\,L_Q\psi\) is finite and
\[
 0=B_Q(v,\psi)
 =2\int_{\mathbb R}v(t)(L_Q\psi)(t)\,dt
 =2\langle \lambda\widehat v,\widehat\psi\rangle .
\tag{2.7}
\]
Dividing by \(2\), and since (2.7) holds for every \(\psi\in C_c^\infty(\mathbb R)\), the distribution \(\widehat v\) satisfies
\[
 \lambda(\xi)\widehat v(\xi)=0\qquad\text{in }\mathcal D'(\mathbb R).
\tag{2.8}
\]
By (1.10), \(\lambda\) vanishes only at \(\xi=0\). Dividing by the smooth nonvanishing function \(\lambda\) away from \(0\) shows \(\operatorname{supp}\widehat v\subset\{0\}\). Every distribution supported at the origin is a finite linear combination of derivatives of the Dirac mass, hence \(v\) is a polynomial. Since \(v\) is bounded on \(\mathbb R\), this polynomial is constant. Therefore \(u=\text{const}\) a.e. on \((0,1)\). This proves Theorem A(2).

---

## 3. Proof of Theorem B: supercritical existence and exact boundary layer

Throughout this section \(1/2<s<1\), \(\beta=2s-1\in(0,1)\), and \(H^s(0,1)\) is the fractional Sobolev space with norm
\(\|u\|_{H^s}^2:=\|u\|_{L^2}^2+E_s(u)\).

### 3.1 Classical Sobolev input

We use the standard one-dimensional fractional Sobolev facts (see `sources.md`):

* **(S1) Trace and embedding.** For \(1/2<s<1\), \(H^s(0,1)\hookrightarrow C^{0,s-1/2}([0,1])\). The endpoint traces \(u(0),u(1)\) are continuous linear functionals, \(H^s_0(0,1)=\{u\in H^s(0,1):u(0)=u(1)=0\}\) is the closure of \(C_c^\infty(0,1)\), and \(E_s(u)^{1/2}\) is a Hilbert norm on \(H^s_0(0,1)\) equivalent to the homogeneous \(H^s\) norm.
* **(S2) Poincaré and coercivity.** There are constants \(0<c_s,C_s<\infty\) such that for every \(u\in H^s(0,1)\),
  \[
  E_s(u)+\Big|\int_0^1u\Big|^2\ge c_s\|u\|_{H^s}^2 .
  \tag{3.1}
  \]
  In particular \(E_s\) is bounded below on \(\mathcal A_s\), and minimizing sequences in \(\mathcal A_s\) with bounded \(E_s\) are bounded in \(H^s(0,1)\).
* **(S3) Interior regularity.** A weak solution of \(L_su=0\) in an open subinterval of \((0,1)\) is \(C^\infty\) there and satisfies the pointwise principal-value equation (0.1). (The regional kernel on a compact subinterval of \((0,1)\) differs from the whole-line fractional kernel by a smooth kernel.)

### 3.2 Existence, uniqueness and symmetry

Let \(u_j\in\mathcal A_s\) be a minimizing sequence for \(E_s\), with \(E_s(u_j)\le M\). By (S1)--(S2), \(u_j\) is bounded in \(H^s(0,1)\), hence has a weakly convergent subsequence \(u_{j_k}\rightharpoonup u\). Weak closedness of the trace constraints gives \(u(0)=0,u(1)=1\), so \(u\in\mathcal A_s\). The quadratic functional \(E_s\) is convex and continuous, hence weakly lower semicontinuous; therefore
\[
 E_s(u)\le\liminf_{k\to\infty}E_s(u_{j_k})=\inf_{\mathcal A_s}E_s .
\]
Thus a minimizer exists. Uniqueness follows from strict convexity of \(E_s\) together with the fact that \(E_s(w)=0\Rightarrow w\) constant and \(w\in H^s_0\Rightarrow w=0\).

For any \(v\in H^s_0(0,1)\) and small \(t\in\mathbb R\), \(u_s+tv\in\mathcal A_s\), so
\[
 0=\left.\frac d{dt}\right|_{t=0}E_s(u_s+tv)=2B_s(u_s,v),
\]
i.e.
\[
 B_s(u_s,v)=0\qquad\forall\,v\in H^s_0(0,1).
\tag{3.2}
\]
In particular \(u_s\) is a weak solution; by (S3) it solves \(L_su_s=0\) pointwise in \((0,1)\).

For any \(u\in\mathcal A_s\), define its complementary reflection \(\widetilde u(x):=1-u(1-x)\). Then \(\widetilde u(0)=1-u(1)=0\), \(\widetilde u(1)=1-u(0)=1\), so \(\widetilde u\in\mathcal A_s\), and because constants do not change energy differences and the kernel is reflection-symmetric,
\[
 E_s(\widetilde u)=\int_0^1\int_0^1\frac{(u(1-x)-u(1-y))^2}{|x-y|^{1+2s}}\,dx\,dy=E_s(u).
\]
Hence \(\widetilde{u_s}\) is also a minimizer, and uniqueness gives \(u_s=\widetilde{u_s}\), i.e.
\[
 u_s(x)+u_s(1-x)=1\qquad(0\le x\le1).
\tag{3.3}
\]

Finally, let \(\operatorname{clip}(t):=\min(1,\max(0,t))\). Since \(\operatorname{clip}\) is 1-Lipschitz, \(\tilde u:=\operatorname{clip}\circ u_s\) belongs to \(\mathcal A_s\) and \(E_s(\tilde u)\le E_s(u_s)\), while \(\operatorname{clip}(0)=0,\operatorname{clip}(1)=1\). Uniqueness gives \(\tilde u=u_s\), so
\[
 0\le u_s(x)\le1\qquad(0\le x\le1).
\tag{3.4}
\]

### 3.3 Explicit barriers

We need the half-line homogeneity identity. For \(0<\gamma<2s\),
\[
 I(\gamma,s):=\operatorname{PV}\int_0^\infty
 \frac{1-t^\gamma}{|1-t|^{1+2s}}\,dt
 =-\frac{1}{2s}
 -\frac{\Gamma(\gamma+1)\Gamma(-2s)}{\Gamma(\gamma+1-2s)}
 -\frac{\Gamma(2s-\gamma)\Gamma(-2s)}{\Gamma(-\gamma)} .
\tag{3.5}
\]
This follows by splitting the integral at \(t=1\), substituting \(t=1/u\) in the second half and using the analytic continuation of the beta integral \(\int_0^1(1-u)^{-1-2s}u^{a-1}du=B(a,-2s)\); all boundary terms cancel. At the special value \(\gamma=\beta=2s-1\), the second term has \(\Gamma(0)\) in the denominator and vanishes, while \(\Gamma(2s-\beta)=\Gamma(1)\), \(\Gamma(-\beta)=\Gamma(1-2s)=-2s\Gamma(-2s)\), so
\[
 I(\beta,s)=-\frac{1}{2s}+0+\frac{1}{2s}=0.
\tag{3.6}
\]
Equivalently, \(x^\beta=x^{2s-1}\) is regional fractional-harmonic on the half-line \((0,\infty)\):
\[
 \operatorname{PV}\int_0^\infty\frac{x^\beta-y^\beta}{|x-y|^{1+2s}}\,dy=0
 \qquad(x>0).
\tag{3.7}
\]

Now let \(x\in(0,1)\). Splitting (0.1) for \(x^\beta\) into \((0,1)\) and \((1,\infty)\) and using (3.7) gives
\[
 L_s(x^\beta)(x)
 =-\int_1^\infty\frac{x^\beta-y^\beta}{(y-x)^{1+2s}}\,dy
 =\int_1^\infty\frac{y^\beta-x^\beta}{(y-x)^{1+2s}}\,dy
 =:R_s(x)>0.
\tag{3.8}
\]
The positivity is clear because \(y\ge1\ge x\), \(y^\beta\ge1\ge x^\beta\), and the denominator is positive. Near \(x=0\), \(R_s(x)\to\int_1^\infty y^{-2}dy=1\). Near \(x=1\), putting \(d:=1-x\) and substituting \(y=1+dt\) gives
\[
 R_s(1-d)=d^{-\beta-1}\int_0^\infty\frac{(1+dt)^\beta-(1-d)^\beta}{(1+t)^{\beta+2}}\,dt
 \sim \beta d^{-\beta}\int_0^\infty\frac{1+t}{(1+t)^{\beta+2}}\,dt
 =\beta d^{-\beta}\int_1^\infty u^{-\beta-1}du=d^{-\beta},
\]
so \(R_s\sim(1-x)^{-\beta}\in L^1(0,1)\). Integrating against test functions gives the weak identity
\[
 B_s(x^\beta,v)=2\int_0^1 R_s(x)v(x)\,dx\qquad
 \forall\,v\in H^s_0(0,1),\ v\ge0,
\tag{3.9}
\]
understood as follows: for \(v\in C_c^\infty(0,1)\) the identity follows by truncating the symmetric region \(|x-y|>\varepsilon\), using the symmetry of the kernel (the factor \(2\) arises exactly as in (2.6)), and passing to the limit using (3.8); both sides are continuous in \(v\in H^s_0(0,1)\) (the left by Cauchy--Schwarz, the right because it defines the distribution \(2L_s(x^\beta)\in H^{-s}(0,1)\), and \(C_c^\infty(0,1)\) is dense in \(H^s_0(0,1)\)), so the identity extends by density. In particular \(R_s\) is locally integrable and positive; near \(x=1\), \(R_s(x)\asymp(1-x)^{-\beta}\) with \(\beta<1\).

We next prove the weak maximum principle for \(s>1/2\): if \(w\in H^s_0(0,1)\) satisfies \(B_s(w,v)\le0\) for all \(v\in H^s_0\), \(v\ge0\), then \(w\le0\). Indeed, put \(v:=w_+:=\max(w,0)\in H^s_0\). Pointwise,
\[
 (w(x)-w(y))(w_+(x)-w_+(y))\ge0
\]
(check the three cases \(w(x),w(y)\ge0\), both \(\le0\), and opposite signs), so \(B_s(w,w_+)\ge0\). Together with the hypothesis this forces \(B_s(w,w_+)=0\); the pointwise nonnegative integrand then vanishes a.e., which is possible only if \(w_+\equiv0\) (the cross region where \(w(x)>0>w(y)\) has a strictly positive integrand). Hence \(w\le0\). Similarly, if \(B_s(w,v)\ge0\) for all \(v\ge0\), applying the preceding result to \(-w\) yields \(w\ge0\).

Apply this to \(w:=u_s-x^\beta\in H^s_0(0,1)\). From (3.2) and (3.9), for every \(v\in H^s_0\), \(v\ge0\),
\[
 B_s(w,v)=-B_s(x^\beta,v)=-2\int_0^1R_sv\le0.
\]
Therefore \(w\le0\), i.e.
\[
 u_s(x)\le x^\beta .
\tag{3.10}
\]
Using the symmetry (3.3) in (3.10) at \(1-x\) gives
\[
 1-u_s(x)=u_s(1-x)\le(1-x)^\beta,
\]
hence
\[
 u_s(x)\ge1-(1-x)^\beta .
\tag{3.11}
\]
Combining (3.10) and (3.11) proves (0.8).

### 3.4 Exact boundary limits

We now use the classical boundary-regularity and Hopf inputs (stated precisely in `sources.md`, Section B):

* **(BR) Fall's boundary regularity theorem.** Let \(N=1\), \(s\in(1/2,1)\), \(p>1\), \(w\in H^s_0(0,1)\) and \(L_sw=f\in L^p(0,1)\). Then
  \[
  w(x)/\delta(x)^{2s-1}\in C^{1-1/p}([0,1]),\qquad \delta(x):=\operatorname{dist}(x,\partial(0,1))=\min(x,1-x).
  \tag{3.12}
  \]
* **(H) Abatangelo--Fall--Temgoua Hopf lemma.** Let \(u\ge0\), \(u\not\equiv0\), be a weak super-solution of \(L_su=c(x)u\) in a bounded interval, with \(c\) bounded. Then
  \[
  \liminf_{x\to\partial(0,1)}\frac{u(x)}{\delta(x)^{2s-1}}>0 .
  \tag{3.13}
  \]

Let \(\chi\in C_c^\infty(0,1)\) equal \(1\) on \((0,\frac14)\) and vanish on \((\frac12,1)\), and put \(w:=\chi u_s\). Then \(w\in H^s_0(0,1)\) because \(w(0)=\chi(0)u_s(0)=0\) and \(w(1)=0\). Since \(L_su_s=0\) in the open support of \(\chi\) and the commutator \([\chi,L_s]\) is smoothing on \((0,1)\), we have
\(L_sw=f\) with \(f\in L^\infty(0,1)\subset L^p(0,1)\) for every \(p>1\). (For instance \(f(x)=\int_0^1u_s(y)(\chi(x)-\chi(y))|x-y|^{-1-2s}dy\), a principal value that is bounded; near \(x=0\) the singular linear term cancels symmetrically and the remainder is \(O(1)\).) Applying (3.12) with \(p=2\), and noting \(w=u_s\) near \(0\),
\[
 \lim_{x\downarrow0}\frac{u_s(x)}{x^{2s-1}}\quad\text{exists and is finite}.
\tag{3.14}
\]
Since \(u_s\ge0\), \(u_s\not\equiv0\) (as \(u_s(1)=1\)) and \(L_su_s=0\), (H) gives
\[
 \liminf_{x\downarrow0}\frac{u_s(x)}{x^{2s-1}}>0.
\]
Together with (3.14), this shows that
\[
 C_s:=\lim_{x\downarrow0}\frac{u_s(x)}{x^{2s-1}}\in(0,\infty)
\tag{3.15}
\]
is well defined and strictly positive. The explicit upper bound (3.10) gives \(C_s\le1\).

By (3.3), \(1-u_s(x)=u_s(1-x)\), so
\[
 \lim_{x\uparrow1}\frac{1-u_s(x)}{(1-x)^{2s-1}}
 =\lim_{y\downarrow0}\frac{u_s(y)}{y^{2s-1}}=C_s .
\tag{3.16}
\]
Applying (3.12) again near \(x=1\) (or reading it from the localization above on the reflected function) gives the \(O(x^{1/2})\) rate: for \(0<x\le\varepsilon\),
\[
 \left|\frac{u_s(x)}{x^{2s-1}}-C_s\right|\le C(\varepsilon,s)\,x^{1/2},
\]
which is (0.10). This proves Theorem B(2); Theorem B(1) was proved in Sections 3.2--3.3.

---

## 4. Proof of Theorem C: point capacity and the critical line

### 4.1 Vanishing at and below \(s=\frac12\)

For \(0<s<\frac12\), let \(x_0\in(0,1)\). Choose \(\delta_0>0\) with \((x_0-\delta_0,x_0+\delta_0)\subset(0,1)\), and for \(0<\delta<\delta_0\) define \(u_\delta\in C_c^\infty(0,1)\) (or continuous compactly supported) by \(u_\delta=1\) on \([x_0-\delta/2,x_0+\delta/2]\), decreasing linearly to \(0\) on \([x_0-\delta,x_0-\delta/2]\) and \([x_0+\delta/2,x_0+\delta]\), and \(0\) outside. On the support region all differences are supported in a ball of radius \(2\delta\), and rescaling \(x=x_0+\delta\xi\) gives, for an explicit constant \(C_{\rm tent}(s)<\infty\),
\[
 E_s(u_\delta)\le C_{\rm tent}(s)\,\delta^{1-2s}\longrightarrow0
 \qquad(\delta\downarrow0),
\tag{4.1}
\]
because \(1-2s>0\). (The double integral has homogeneity \(2-(1+2s)=1-2s\) in \(\delta\).) Hence \(\operatorname{cap}_s(\{x_0\})=0\). (We do not assert vanishing for arbitrary compact sets; in \(W^{s,2}\) with \(2s<1\) positive-measure sets can have positive capacity even though points do not.)

For \(s=\frac12\), let \(x_0\in(0,1)\), \(t_0=\log\frac{x_0}{1-x_0}\), and define \(v_R\), \(u_R\) by (0.12). Then \(v_R\in H^{1/2}(\mathbb R)\cap C_c(\mathbb R)\) (its derivative is bounded and has two jumps, so \(\widehat{v_R}(\xi)=O(\xi^{-2})\) and \(\int(1+|\xi|)|\widehat{v_R}(\xi)|^2d\xi<\infty\)), and \(u_R\in H^{1/2}(0,1)\cap C_c(0,1)\) by the conformal identity (1.3). Clearly \(u_R(x_0)=1\), \(0\le u_R\le1\), and \(u_R\) is supported in \((\sigma(t_0-R),\sigma(t_0+R))\subset(0,1)\). Since \(C_c^\infty(0,1)\) is dense in \(H^s_0(0,1)\), smoothing \(u_R\) and clipping produces \(C_c^\infty\) functions with energy arbitrarily close to \(E_{1/2}(u_R)\). Thus \(E_{1/2}(u_R)\to0\) implies \(\operatorname{cap}_{1/2}(\{x_0\})=0\).

### 4.2 Exact critical trial energy (proof of (0.13))

Put \(t=t_0+\tau\) so that \(v_R(t_0+\tau)=w_R(\tau):=(1-|\tau|/R)_+\). Translation in \(t\) does not change \(Q\). We have
\[
 w_R'(\tau)=\frac1R\,\mathbf 1_{(-R,0)}-\frac1R\,\mathbf 1_{(0,R)},
\]
hence
\[
 \widehat{w_R'}(\xi)
 =\frac1R\left(\frac{e^{i\xi R}-1}{i(\xi)}-\frac{1-e^{-i\xi R}}{i\xi}\right)
 =\frac{4i\sin^2(\xi R/2)}{R\xi},
\]
and therefore
\[
 |\widehat{w_R}(\xi)|^2
 =\frac{|\widehat{w_R'}(\xi)|^2}{\xi^2}
 =\frac{16\sin^4(\xi R/2)}{R^2\xi^4}.
\tag{4.2}
\]
By (1.6) and symmetry,
\[
 Q(w_R)=\frac1\pi\int_{\mathbb R}\lambda(\xi)|\widehat{w_R}(\xi)|^2d\xi
 =\frac{32R}{\pi}\int_0^\infty\lambda(u/R)\,\frac{\sin^4(u/2)}{u^4}\,du .
\tag{4.3}
\]
We split the last integral at \(u=R^{1/2}\) and \(u=R\).

* For \(0\le u\le R^{1/2}\), use the Taylor expansion
  \(\lambda(x)=\frac{\pi^2}{3}x^2+O(x^4)\) as \(x\to0\). The leading term is
  \[
  \frac{32R}{\pi}\cdot\frac{\pi^2}{3R^2}
  \int_0^{R^{1/2}}\frac{\sin^4(u/2)}{u^2}\,du .
  \]
  Since
  \[
  \int_0^\infty\frac{\sin^4(u/2)}{u^2}\,du
  =\frac12\int_0^\infty\frac{\sin^4 v}{v^2}\,dv
  =\frac12\cdot\frac{\pi}{4}=\frac{\pi}{8},
  \tag{4.4}
  \]
  this contribution is
  \[
  \frac{32R}{\pi}\cdot\frac{\pi^2}{3R^2}\cdot\frac{\pi}{8}
  =\frac{4\pi^2}{3R},
  \]
  with error
  \[
  \frac{32R}{\pi}\int_0^{R^{1/2}}\frac{O(u^4)}{R^4}\frac{\sin^4(u/2)}{u^4}\,du
  =O\!\left(\frac{R}{R^4}\int_0^{R^{1/2}}u^0\,du\right)
  =O(R^{-5/2}).
  \]
  The difference between
  \(\int_0^{R^{1/2}}\) and \(\int_0^\infty\) is
  \(\int_{R^{1/2}}^\infty O(u^{-2})du=O(R^{-1/2})\), which after multiplication by
  \(\frac{32R}{\pi}\cdot\frac{\pi^2}{3R^2}\) contributes \(O(R^{-3/2})\).
* For \(R^{1/2}\le u\le R\), use (1.11), \(\lambda(u/R)\le\frac{\pi^2u^2}{3R^2}\):
  \[
  \frac{32R}{\pi}\int_{R^{1/2}}^R \frac{\pi^2u^2}{3R^2}\frac{\sin^4(u/2)}{u^4}\,du
  \le C R^{-1}\int_{R^{1/2}}^\infty u^{-2}\,du
  =O(R^{-3/2}).
  \]
* For \(u\ge R\), use \(\lambda(u/R)\le\pi u/R\):
  \[
  \frac{32R}{\pi}\int_R^\infty \frac{\pi u}{R}\frac{1}{u^4}\,du
  =O\!\left(\int_R^\infty u^{-3}\,du\right)=O(R^{-2}).
  \]

Collecting terms gives
\[
 Q(w_R)=\frac{4\pi^2}{3R}+O(R^{-3/2}),
\]
which is (0.13) (and proves \(\operatorname{cap}_{1/2}(\{x_0\})=0\) since \(R\to\infty\)).

For comparison, a one-sided ramp \(r_R(t)=0\) for \(t\le-R\), \(r_R(t)=(t+R)/(2R)\) for \(-R\le t\le R\), \(r_R(t)=1\) for \(t\ge R\), has
\(|\widehat{r_R}(\xi)|^2=\sin^2(\xi R)/(R^2\xi^4)\), and the same split gives the useful auxiliary asymptotic
\[
 Q(r_R)=\frac{\pi^2}{3R}+O(R^{-3/2}).
\tag{4.5}
\]
Both (4.5) and (0.13) are checked numerically in `verify.py`.

### 4.3 Positivity of point capacity for \(s>\frac12\)

Let \(1/2<s<1\) and \(x_0\in(0,1)\). By (S1), \(H^s(0,1)\hookrightarrow C^{0,s-1/2}([0,1])\), and for \(u\in H^s_0(0,1)\) the fractional Poincaré inequality gives \(\|u\|_{H^s}\le \kappa_sE_s(u)^{1/2}\) (because \(u\) has zero trace and \(E_s\) is the homogeneous seminorm). Hence, for some \(\kappa'_s>0\),
\[
 |u(x_0)|\le \kappa'_s\|u\|_{H^s}\le \kappa_s\kappa'_s E_s(u)^{1/2}.
\]
If \(u\in C_c^\infty(0,1)\) and \(u\ge1\) on \(\{x_0\}\), then \(E_s(u)\ge(\kappa_s\kappa'_s)^{-2}>0\). Taking the infimum gives \(\operatorname{cap}_s(\{x_0\})\ge(\kappa_s\kappa'_s)^{-2}>0\). This proves Theorem C(3).

---

## 5. Numerical corroboration (not used in the proofs)

The script `verify.py` implements deterministic mpmath checks of all analytic identities and a collocation approximation for \(u_s\). The collocation basis is
\[
\begin{aligned}
 u(x)={}&\frac12+a_0\big(x^\beta-(1-x)^\beta\big)+c_1(2x-1)\\
 &+\sum_{n=1}^{N_b}b_n\big(x^\beta(1-x)^n-(1-x)^\beta x^n\big)\\
 &+\sum_{m=2}^{M}c_m\big(x^m-(1-x)^m-2x+1\big),
\end{aligned}
\tag{5.1}
\]
which satisfies the symmetry \(u(1-x)=1-u(x)\) identically and has boundary values \(u(0)=0,u(1)=1\) when \(a_0+c_1=\frac12\). The action \(L_s(x^\gamma)\) for real \(\gamma>0\) is computed from the exact principal-value representation
\[
 L_s(x^\gamma)(x)=x^{\gamma-2s}I_\gamma(1/x),
\tag{5.2}
\]
with
\[
\begin{aligned}
 I_\gamma(R)={}&\gamma J_s(R)
 +\int_0^1 Q_\gamma(t)(1-t)^{-2s-1}\,dt
 +\int_1^R Q_\gamma(t)(t-1)^{-2s-1}\,dt,\\
 Q_\gamma(t)={}&1-t^\gamma+\gamma(t-1),\qquad
 J_s(R)=\frac{1-(R-1)^{1-2s}}{1-2s},
\end{aligned}
\tag{5.3}
\]
and \(J_{1/2}(R)=-\log(R-1)\). This follows by subtracting the linear term \(\gamma(t-1)\) at \(t=1\) and integrating the symmetric principal value; (5.3) is checked against direct principal-value quadrature in `verify.py`.

Solving the collocation equations \(L_su(x_i)=0\) at Chebyshev interior points together with \(a_0+c_1=\frac12\), with \(N_b=5,M=11\), gives the following indicative values (the residual is evaluated away from the boundary layer; the series is not used to prove existence or regularity):

\[
\begin{array}{c|ccccccc}
 s & 0.55 & 0.60 & 0.70 & 0.75 & 0.80 & 0.85 & 0.90\\ \hline
 C_s\ (\text{numerical}) &0.5093&0.5315&0.6009&0.6460&0.6983&0.7585&0.8276
\end{array}
\]

All values lie in \((0,1]\), increase with \(s\), and the ratio \(u(x)/x^{2s-1}\) is observed to decrease toward the tabulated \(C_s\) as \(x\downarrow0\). The verification script checks the interior residual, symmetry, the explicit barriers (0.8), and the endpoint ratio trend at \(s=0.6\) and \(s=0.75\). These numbers are corroborative only.

---

## 6. Scope, limitations, and what is not claimed

* **What is proved completely and self-containedly here.** The critical/subcritical rigidity Theorem A(1)--(2); the conformal/Fourier multiplier identity (1.3)--(1.11); the subcritical and critical point-capacity vanishing Theorem C(1)--(2), including the exact critical trial energy (0.13); and the positivity of point capacity for \(s>1/2\) (given the standard fractional Sobolev embedding/ Poincaré (S1)).
* **Classical inputs used in Theorem B.** Existence/uniqueness/symmetry/barriers are proved here. The existence of the finite positive boundary limit in (0.9) and its \(O(x^{1/2})\) rate use the published boundary regularity theorem of Fall (2022) and the Hopf lemma of Abatangelo--Fall--Temgoua (2022). These are stated precisely in `sources.md`; no priority is claimed for them.
* **Not claimed.** No closed-form formula for \(C_s\) is given, and no claim is made that \(C_s\) is elementary. The numerical values of \(C_s\) in Section 5 are approximations, not interval-certified enclosures. No statement is made for higher-dimensional domains, for non-interval regions, for the restricted (zero-exterior) fractional Laplacian, or for the spectral fractional Laplacian. The critical Fourier argument is specific to \(s=\frac12\); the subcritical Fubini argument is specific to \(s<\frac12\). No literature-priority claim is made for any statement.

---

## 7. Summary

For the regional fractional Laplacian \(L_s\) on \((0,1)\):

* for \(0<s\le\frac12\), the only bounded finite-energy regional fractional-harmonic functions are constants, so a nonconstant Dirichlet fractional-harmonic profile does not exist; the critical kernel is conformally equivalent to the explicit multiplier \(\lambda(\xi)=\pi|\xi|\coth(\pi|\xi|)-1\);
* for \(\frac12<s<1\), a unique variational Dirichlet profile \(u_s\) exists, satisfies the explicit barrier bounds \(1-(1-x)^{2s-1}\le u_s(x)\le x^{2s-1}\), and has exact boundary-layer asymptotics \(u_s(x)\sim C_sx^{2s-1}\) with \(C_s\in(0,1]\) at both endpoints;
* the regional capacity of a point is zero for \(s\le\frac12\), with the exact critical trial energy \(\frac{4\pi^2}{3R}+O(R^{-3/2})\), and is strictly positive for \(s>\frac12\).

These results settle the boundary-regularity/asymptotic part of Part VI open point 1 in the critical and supercritical ranges, and the critical-capacity question in open point 3, with explicit constants and deterministic checks.
