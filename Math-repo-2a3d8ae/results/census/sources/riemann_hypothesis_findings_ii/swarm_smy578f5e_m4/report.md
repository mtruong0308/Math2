# Variable-order fractional Riesz means in the intermediate regime: a uniform RH bound, mean-square sharpness, and power-mode thresholds

**Author:** member `m4` of swarm `smy578f5e`  
**Status:** self-contained theorem. RH is never proved or assumed unconditionally; it is invoked only as an explicitly labelled hypothesis. This report extends Part VI of the project volume (`results/riemann_hypothesis_findings.tex`, originally archived as `.ultramath/smy3fiw8o/m8/`) and settles the intermediate variable-order regime explicitly left open there.

---

## 1. Scope and summary

For real \(\alpha>0\) put
\[
\psi(x)=\sum_{n\le x}\Lambda(n),\qquad
S_\alpha(x):=\sum_{n\le x}\Lambda(n)\Bigl(1-\frac nx\Bigr)^\alpha ,
\qquad
H_\alpha(x):=S_\alpha(x)-\frac{x}{\alpha+1}.
\tag{1.1}
\]
Equivalently \(S_\alpha(x)=\Gamma(\alpha+1)x^{-\alpha}I_{0+}^{\alpha}\psi(x)\), where \(I_{0+}^{\alpha}\) is the Riemann--Liouville fractional integral. The archived Part VI proves, for every fixed \(\alpha>0\), the exact zero expansion
\[
H_\alpha(x)=-\sum_{\rho}\frac{\Gamma(\alpha+1)\Gamma(\rho)}
 {\Gamma(\rho+\alpha+1)}\,x^\rho-\log(2\pi)+O_\alpha(x^{-1}),
\qquad \alpha>0,\ x\ge2,
\tag{1.2}
\]
with zeros counted with multiplicity and the sum absolutely convergent; it also proves that \(H_\alpha=O(x^{1/2})\) is equivalent to RH when \(\alpha>0\) is fixed. For variable order, the archived report establishes the elementary automatic bound whenever \(\alpha(x)\ge\sqrt x\), and a single power-mode countermodel at \(\alpha=\sqrt x\); it explicitly leaves open the intermediate range
\[
1\ll \alpha(x)\ll \sqrt x
\qquad\text{and the regime}\qquad \alpha(x)\downarrow0.
\tag{1.3}
\]

This report settles the intermediate regime \(\alpha(x)\to\infty\) (including \(1\ll\alpha(x)\ll\sqrt x\)) by three narrow statements.

**Theorem 1 (Uniform RH bound; all \(\alpha\ge1\)).**  
*Assume RH. Then for every real \(x\ge2\) and every real \(\alpha\ge1\),*
\[
\left|S_\alpha(x)-\frac{x}{\alpha+1}\right|
   \le K\,x^{1/2}\alpha^{-1/2},
\qquad K:=350.
\tag{1.4}
\]
*Consequently, for every function \(\alpha:(2,\infty)\to[1,\infty)\) with \(\alpha(x)\to\infty\) as \(x\to\infty\),*
\[
S_{\alpha(x)}(x)-\frac{x}{\alpha(x)+1}
   =O\!\left(x^{1/2}\alpha(x)^{-1/2}\right)
   =o(x^{1/2}).
\tag{1.5}
\]
In particular the intermediate range \(1\ll\alpha(x)\ll\sqrt x\) satisfies the RH-looking \(O(x^{1/2})\) estimate under RH; the constant in (1.4) is independent of both \(x\) and \(\alpha\).

**Theorem 2 (Mean-square sharpness of the exponent \(-\tfrac12\)).**  
*Assume RH. Fix \(\alpha\ge1\) and put \(G_\alpha(y):=e^{-y/2}H_\alpha(e^y)\) for \(y\ge\log2\). Then the mean square exists and equals*
\[
M(\alpha):=\lim_{Y\to\infty}\frac1Y\int_0^Y |G_\alpha(y)|^2\,dy
 =\sum_{\rho}\bigl|m_\rho\,c_\alpha(\rho)\bigr|^2,
\qquad
c_\alpha(\rho):=\frac{\Gamma(\alpha+1)\Gamma(\rho)}
 {\Gamma(\rho+\alpha+1)},
\tag{1.6}
\]
*where the sum runs over distinct zeros \(\rho\) and \(m_\rho\) is the multiplicity of \(\rho\). For every nontrivial zero*
\(\rho_0=\tfrac12+i\gamma_0\) *of \(\zeta\) (all zeros lie on the critical line under RH),*
\[
\liminf_{\alpha\to\infty}\alpha\,M(\alpha)
   \ \ge\ 2\,|\Gamma(\rho_0)|^2
   \ =\ \frac{2\pi}{\cosh(\pi\gamma_0)}>0,
\qquad
M(\alpha)\le K^2\alpha^{-1}.
\tag{1.7}
\]
Thus the rate \(\alpha^{-1/2}\) in Theorem 1 is sharp in mean square and cannot be improved to \(o(\alpha^{-1/2})\) uniformly in \(x\).

**Theorem 3 (Sharp power-mode thresholds in the variable-order regime).**  
Let \(\rho=\beta+i\gamma\) with \(\tfrac12<\beta<1\), and consider the single power mode \(F_\rho(t):=t^\rho\) (\(t\ge0\)) with its normalized fractional Riesz average
\[
H_\alpha^{[\rho]}(x):=
\frac{\alpha}{x^\alpha}\int_0^x(x-t)^{\alpha-1}t^\rho\,dt
=\frac{\Gamma(\alpha+1)\Gamma(\rho+1)}
       {\Gamma(\rho+\alpha+1)}\,x^\rho .
\tag{1.8}
\]
Define the mode threshold
\[
c_\beta:=\frac{\beta-\tfrac12}{\beta}=1-\frac1{2\beta}\in(0,\tfrac12).
\tag{1.9}
\]
For any \(\alpha=\alpha(x)\to\infty\),
\[
\frac{|H_{\alpha(x)}^{[\rho]}(x)|}{x^{1/2}}
 =\bigl|\Gamma(\rho+1)\bigr|
   \left(\frac{x^{c_\beta}}{\alpha(x)}\right)^{\!\beta}
   \bigl(1+O_\rho(1/\alpha(x))\bigr).
\tag{1.10}
\]
Consequently \(H_{\alpha(x)}^{[\rho]}(x)=O(x^{1/2})\) holds if
\(\liminf_{x\to\infty}\alpha(x)/x^{c_\beta}>0\); it fails (the ratio in (1.10) tends to \(+\infty\)) if \(\alpha(x)/x^{c_\beta}\to0\); and it is \(o(x^{1/2})\) if \(\alpha(x)/x^{c_\beta}\to\infty\).

In particular, if \(\alpha(x)=x^{c+o(1)}\) with \(0<c<\tfrac12\), then modes with
\[
\beta>\frac{1}{2(1-c)}
\tag{1.11}
\]
violate \(O(x^{1/2})\), while every mode with
\(\tfrac12<\beta<\frac{1}{2(1-c)}\) yields a single-mode non-RH model satisfying even \(o(x^{1/2})\). If \(\alpha(x)=x^{o(1)}\), every fixed mode with \(\beta>\tfrac12\) violates \(O(x^{1/2})\); if \(\alpha(x)\ge c\sqrt x\) (\(c>0\)), \(O(x^{1/2})\) is automatic for all functions by the archived Chebyshev argument. Hence within the power-mode class the threshold at \(\sqrt x\) is sharp, and no fixed growth exponent \(0<c<\tfrac12\) can retain detection of all off-critical modes.

---

## 2. Conventions and relation to the archived Part VI

We use the notation of Part VI of `results/riemann_hypothesis_findings.tex` and of its archived source `.ultramath/smy3fiw8o/m8/report.md`:

* \(\Lambda(n)\) is the von Mangoldt function, \(\psi(x)=\sum_{n\le x}\Lambda(n)\), and nontrivial zeros \(\rho\) of \(\zeta\) are counted with multiplicity \(m_\rho\).
* \(B(s,\alpha+1)=\Gamma(s)\Gamma(\alpha+1)/\Gamma(s+\alpha+1)\) for \(\Re s>0\), continued meromorphically in \(s\).
* \(c_\alpha(\rho)=\Gamma(\alpha+1)\Gamma(\rho)/\Gamma(\rho+\alpha+1)\).
* \(N(T)=\#\{0<\Im\rho\le T\}\) counted with multiplicity; \(N(T)\le 2T\log(T+2)\) for \(T\ge1\) (classical explicit Riemann--von Mangoldt bound).
* Chebyshev's elementary bound \(\psi(t)\le t\log 4\) for \(t\ge1\); see Section 3 for a one-line proof.

The archived Part VI already proves (1.2), its constant \(-\log(2\pi)\), the fixed-\(\alpha\) equivalence with RH, the elementary variable-order bound for \(\alpha\ge\sqrt x\), and the \(O_\alpha(x^{-1})+\) zero expansion. We do not re-prove those as new results; we only use them as inputs and strengthen them uniformly in \(\alpha\ge1\). The single-mode formula (1.8) is the archived finite-mode identity of Part VI, Theorem 8.2; here we extract its exact variable-order threshold (Theorem 3). The mean-square identity and the uniform constants are new.

RH is used in Theorems 1 and 2 only. Theorem 3 is unconditional. No claim of a proof of RH is made.

---

## 3. Basic estimates

### 3.1 Chebyshev's bound and its consequence

For \(m=\lfloor t\rfloor\), \(\log\operatorname{lcm}(1,\dots,m)=\sum_{p^k\le m}\log p=\psi(m)\). Since \(\operatorname{lcm}(1,\dots,m)\le4^m\) (standard binomial estimate), \(\psi(t)=\psi(m)\le t\log4\). For \(\alpha>0\),
\[
S_\alpha(x)=\frac{\alpha}{x^\alpha}\int_0^x(x-t)^{\alpha-1}\psi(t)\,dt
 \le \frac{\alpha\log4}{x^\alpha}\int_0^x(x-t)^{\alpha-1}t\,dt
 =\frac{\log4}{\alpha+1}\,x.
\tag{3.1}
\]
Hence unconditionally
\[
|H_\alpha(x)|\le (1+\log4)\frac{x}{\alpha+1}
\qquad(x\ge2,\ \alpha>0).
\tag{3.2}
\]
In particular, if \(\alpha\ge x\), then \(x/\alpha\le1\) and therefore
\[
|H_\alpha(x)|\le(1+\log4)\frac{x}{\alpha}
 \le (1+\log4)\left(\frac{x}{\alpha}\right)^{1/2}
 =(1+\log4)x^{1/2}\alpha^{-1/2}.
\tag{3.3}
\]
This gives the \(\alpha\ge x\) half of Theorem 1. The same bound gives the archived automatic statement for \(\alpha\ge c\sqrt x\).

### 3.2 The Beta coefficient as a Fourier transform

For \(\alpha>0\) and \(\rho=\tfrac12+i\gamma\),
\[
c_\alpha(\rho)=B(\tfrac12+i\gamma,\alpha+1)
 =\int_0^1 t^{-1/2+i\gamma}(1-t)^\alpha\,dt
 =\int_0^\infty e^{-u/2}(1-e^{-u})^\alpha e^{-i\gamma u}\,du.
\tag{3.4}
\]
Put
\[
f_\alpha(u):=e^{-u/2}(1-e^{-u})^\alpha\qquad(u>0),
\tag{3.5}
\]
so that \(B(\tfrac12+it,\alpha+1)=\widehat f_\alpha(t)\).

**Lemma 3.1.** For every \(\alpha\ge1\),
\[
B_1(\alpha):=B(\tfrac12,\alpha+1)
 =\int_0^1 t^{-1/2}(1-t)^\alpha\,dt
 \le \sqrt\pi\,\alpha^{-1/2},
\tag{3.6}
\]
\[
\|f_\alpha\|_{L^1(0,\infty)}=B_1(\alpha),
\qquad
\|f_\alpha''\|_{L^1(0,\infty)}\le2B_1(\alpha),
\tag{3.7}
\]
and
\[
\bigl|\widehat f_\alpha(t)\bigr|
 \le B_1(\alpha)\min\!\left(1,\frac{3}{t^2}\right)
\qquad(t\ne0).
\tag{3.8}
\]
For \(\alpha>1\), \(3\) in (3.8) can be replaced by \(2\).

*Proof.* Formula (3.6) follows from \((1-t)^\alpha\le e^{-\alpha t}\):
\(B_1(\alpha)\le\int_0^\infty t^{-1/2}e^{-\alpha t}dt=\sqrt\pi\,\alpha^{-1/2}\).
For the derivatives, write \(a=\tfrac12\) and \(g=(1-e^{-u})^\alpha\). Then
\[
f_\alpha''=e^{-u/2}\Bigl[\tfrac14g-2\alpha e^{-u}(1-e^{-u})^{\alpha-1}
 +\alpha(\alpha-1)e^{-2u}(1-e^{-u})^{\alpha-2}\Bigr].
\tag{3.9}
\]
Using \(\int_0^\infty e^{-(k+1/2)u}(1-e^{-u})^{\alpha-\ell}du
=B(k+\tfrac12,\alpha-\ell+1)\) (substitute \(v=e^{-u}\)), the three terms have \(L^1\)-norms
\[
\tfrac14 B(\tfrac12,\alpha+1),\quad
2\alpha B(\tfrac32,\alpha),\quad
\alpha(\alpha-1)B(\tfrac52,\alpha-1).
\tag{3.10}
\]
The Beta ratios are
\[
\frac{B(\tfrac32,\alpha)}{B(\tfrac12,\alpha+1)}=\frac1{2\alpha},
\qquad
\frac{\alpha(\alpha-1)B(\tfrac52,\alpha-1)}{B(\tfrac12,\alpha+1)}
 =\frac34,
\tag{3.11}
\]
so the sum is \((\tfrac14+1+\tfrac34)B_1(\alpha)=2B_1(\alpha)\). This proves (3.7).

For \(\alpha>1\), \(f_\alpha(0)=f_\alpha'(0)=0\); two integrations by parts give
\(\widehat f_\alpha(t)=-t^{-2}\int_0^\infty f_\alpha''(u)e^{-itu}du\), hence
\(|\widehat f_\alpha(t)|\le2B_1(\alpha)/t^2\). For \(\alpha=1\), \(f_1'(0)=1\), so the second integration by parts adds the boundary term \(-f_1'(0)/t^2\), giving
\(|\widehat f_\alpha(t)|\le (1+2B_1(\alpha))/t^2\le3B_1(\alpha)/t^2\), since \(B_1(1)=\tfrac43\). Also \(|\widehat f_\alpha(t)|\le\|f_\alpha\|_1=B_1(\alpha)\) always. ∎

**Corollary 3.2 (Uniform coefficient summability on the critical line).** Assume RH. Then for every \(\alpha\ge1\),
\[
C_\alpha:=\sum_{\rho}\bigl|c_\alpha(\rho)\bigr|
 \le 78\,\alpha^{-1/2}.
\tag{3.12}
\]
*Proof.* Under RH write \(\rho=\tfrac12+i\gamma\), \(\gamma\ne0\). The zeros with \(\gamma\) and \(-\gamma\) are conjugate; let \(N(T)\) count positive ordinates \(0<\gamma\le T\). By (3.8), for \(|\gamma|\ge1\),
\[
|c_\alpha(\rho)|\le 3B_1(\alpha)\gamma^{-2}.
\tag{3.13}
\]
Let \(\gamma_j\) be the positive ordinates. Since \(N(1)\le2\log3<2.2\) and
\[
\sum_{\gamma_j>1}\gamma_j^{-2}
 =-N(1)+2\int_1^\infty N(t)t^{-3}\,dt
 \le 2\int_1^\infty 2t\log(t+2)t^{-3}\,dt
 =4\cdot\frac32\log3=6\log3,
\tag{3.14}
\]
where the integration-by-parts boundary at \(T\to\infty\) vanishes by
\(N(T)=O(T\log T)\), we get
\[
\begin{aligned}
C_\alpha
&\le 2N(1)B_1(\alpha)+2\sum_{\gamma_j>1}3B_1(\alpha)\gamma_j^{-2}\\
&\le B_1(\alpha)\bigl(2\cdot2.2+36\log3\bigr)
 \le 44\,B_1(\alpha)
 \le 44\sqrt\pi\,\alpha^{-1/2}<78\,\alpha^{-1/2}.
\end{aligned}
\tag{3.15}
\]
∎

### 3.3 An explicit logarithmic-derivative bound on \(\Re s=-\tfrac12\)

**Lemma 3.3.** For every real \(t\),
\[
\left|\frac{\zeta'}{\zeta}\!\left(-\tfrac12+it\right)\right|
 \le 25\,\log(|t|+2).
\tag{3.16}
\]

*Proof.* By the functional equation \(\zeta(s)=\chi(s)\zeta(1-s)\) with
\(\chi(s)=\pi^{s-1/2}\Gamma((1-s)/2)/\Gamma(s/2)\),
\[
\frac{\zeta'}{\zeta}(s)=\frac{\chi'}{\chi}(s)-\frac{\zeta'}{\zeta}(1-s),
\qquad
\frac{\chi'}{\chi}(s)=\log\pi-\frac12\psi\!\left(\frac{1-s}{2}\right)
 -\frac12\psi\!\left(\frac s2\right),
\tag{3.17}
\]
where \(\psi=\Gamma'/\Gamma\). At \(s=-\tfrac12+it\), the arguments of \(\psi\) are
\(\tfrac34-\tfrac{it}{2}\) and \(-\tfrac14+\tfrac{it}{2}\).

We use the elementary digamma estimate
\[
|\psi(a+iy)|\le3\log(|y|+2)+6\quad(a=\tfrac34),\qquad
|\psi(a+iy)|\le3\log(|y|+2)+10\quad(a=-\tfrac14).
\tag{3.18}
\]
For \(a=\tfrac34\), this follows from the absolutely convergent series
\(\psi(z)=-\gamma+\sum_{n\ge0}\bigl(\frac1{n+1}-\frac1{n+z}\bigr)
 =-\gamma+(z-1)\sum_{n\ge0}\frac1{(n+1)(n+z)}\): splitting
\(n\le|y|\) and \(n>|y|\) yields (3.18); the case \(a=-\tfrac14\) follows from
the recurrence \(\psi(z+1)=\psi(z)+1/z\), since
\(|{-}\tfrac14+iy|^{-1}\le4\).

Next, at \(s=-\tfrac12+it\), \(1-s=\tfrac32-it\), and the Dirichlet series for
\(-\zeta'/\zeta\) converges absolutely there:
\[
\left|\frac{\zeta'}{\zeta}\!\left(\tfrac32-it\right)\right|
 \le \sum_{n\ge2}\frac{\Lambda(n)}{n^{3/2}}
 =-\frac{\zeta'}{\zeta}\!\left(\tfrac32\right)
 \le3\log4,
\tag{3.19}
\]
by partial summation and \(\psi(t)\le t\log4\). Inserting (3.18)--(3.19) into
(3.17) gives, with \(y=t/2\),
\[
\left|\frac{\zeta'}{\zeta}\!\left(-\tfrac12+it\right)\right|
 \le 3\log(|t|+2)+\log\pi+8+3\log4
 \le 3\log(|t|+2)+13.31.
\tag{3.20}
\]
Since \(3\log(|t|+2)+13.31\le25\log(|t|+2)\) holds for \(|t|\ge0\)
(\(25\log2=17.329>13.31\)), (3.16) follows. ∎

**Lemma 3.4 (Uniform bound on \(B(-\tfrac12+it,\alpha+1)\)).** For every
\(\alpha\ge1\) and real \(t\),
\[
\left|B\!\left(-\tfrac12+it,\alpha+1\right)\right|
 \le (2\alpha+1)\,B_1(\alpha)\min\!\left(1,\frac{3}{t^2}\right).
\tag{3.21}
\]
*Proof.* The recurrence
\(B(s,\alpha+1)=\frac{s+\alpha+1}{s}\,B(s+1,\alpha+1)\)
at \(s=-\tfrac12+it\) gives
\[
|B(-\tfrac12+it,\alpha+1)|
 \le \frac{|\alpha+\tfrac12+it|}{|-\tfrac12+it|}\,
 \bigl|\widehat f_\alpha(t)\bigr|
 \le (2\alpha+1)\bigl|\widehat f_\alpha(t)\bigr|,
\tag{3.22}
\]
because
\((\alpha+\tfrac12)^2+t^2\le(2\alpha+1)^2(\tfrac14+t^2)\).
Now use (3.8). ∎

---

## 4. A uniform zero expansion on the line \(\Re s=-\tfrac12\)

The archived inverse Mellin representation (Part VI, Lemma 5.1 and (5.8)) gives, for
\(c>1\) and \(x>0\) not a prime power,
\[
S_\alpha(x)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
 \left(-\frac{\zeta'}{\zeta}(s)\right)B(s,\alpha+1)x^s\,ds .
\tag{4.1}
\]
Under RH all nontrivial zeros lie on \(\Re s=\tfrac12\). Shift the contour to
\(\Re s=-\tfrac12\). The crossed poles are \(s=1\), every nontrivial zero \(\rho\)
(a simple pole of \(-\zeta'/\zeta\) with residue \(m_\rho\)), and \(s=0\)
(a simple pole of \(B(s,\alpha+1)\) with residue \(1\)). The trivial zeros
\(s=-2,-4,\dots\) and the poles of \(B\) at \(s=-1,-2,\dots\) lie to the left of
\(\Re s=-\tfrac12\) and are not crossed. By Lemma 3.3 and Lemma 3.4 the vertical
integral converges absolutely. Collecting residues yields
\[
H_\alpha(x):=S_\alpha(x)-\frac{x}{\alpha+1}
 =-\sum_\rho m_\rho c_\alpha(\rho)x^\rho-\log(2\pi)+I_\alpha(x),
\tag{4.2}
\]
where
\[
I_\alpha(x)=\frac1{2\pi i}\int_{-1/2-i\infty}^{-1/2+i\infty}
 \left(-\frac{\zeta'}{\zeta}(s)\right)B(s,\alpha+1)x^s\,ds .
\tag{4.3}
\]
The zero series in (4.2) converges absolutely uniformly on compact subsets of
\((0,\infty)\) by Corollary 3.2 (under RH, \(|x^\rho|=x^{1/2}\)); \(I_\alpha(x)\) is
continuous in \(x>0\) by dominated convergence (Lemma 3.3--3.4). The left side is
continuous in \(x\) for \(\alpha>0\) (archived Proposition 3.1). Hence (4.2)
extends to all \(x\ge2\), including prime powers.

**Lemma 4.1 (Uniform remainder bound).** For every \(\alpha\ge1\) and \(x\ge2\),
\[
|I_\alpha(x)|\le 250\,x^{-1/2}\alpha^{1/2}.
\tag{4.4}
\]
*Proof.* By (4.3), substituting \(s=-\tfrac12+it\),
\[
|I_\alpha(x)|\le\frac{x^{-1/2}}{2\pi}\int_{-\infty}^{\infty}
 \left|\frac{\zeta'}{\zeta}\!\left(-\tfrac12+it\right)\right|
 \left|B\!\left(-\tfrac12+it,\alpha+1\right)\right|\,dt .
\tag{4.5}
\]
Use Lemma 3.3 and Lemma 3.4. Put \(L:=\log(|t|+2)\). Since
\(B_1(\alpha)\le\sqrt\pi\,\alpha^{-1/2}\), the integral is at most
\[
25\log(|t|+2)\,(2\alpha+1)B_1(\alpha)
 \min\!\left(1,\frac3{t^2}\right).
\tag{4.6}
\]
The elementary integrals are
\[
\int_{-1}^1\log(|t|+2)\,dt=6\log3-4\log2-2,
\tag{4.7}
\]
\[
\int_{|t|\ge1}\frac{\log(|t|+2)}{t^2}\,dt
 =2\int_1^\infty\frac{\log(t+2)}{t^2}\,dt
 =3\log3 .
\tag{4.8}
\]
Therefore, using \(2\alpha+1\le3\alpha\),
\[
\begin{aligned}
\int_{-\infty}^{\infty}25\log(|t|+2)\,(2\alpha+1)B_1(\alpha)
 \min\!\left(1,\frac3{t^2}\right)\,dt\\
&\le 25(2\alpha+1)B_1(\alpha)\bigl[(6\log3-4\log2-2)+9\log3\bigr]\\
&\le 25\cdot3\sqrt\pi\,(15\log3-4\log2-2)\,\alpha^{1/2}
 <1560\,\alpha^{1/2}.
\end{aligned}
\tag{4.9}
\]
Since \(1560/(2\pi)=248.3<250\), (4.4) follows. ∎

*Remark 4.2 (What is new here).* The archived Part VI shifted to a fixed line
\(\Re s=-1-\delta\) and allowed constants depending on \(\alpha\). The point of
shift to \(\Re s=-\tfrac12\) is that Lemmas 3.1, 3.3, 3.4 give uniform control
for all \(\alpha\ge1\), producing the \(\alpha\)-independent \(K\) in Theorem 1.

---

## 5. Proof of Theorem 1

Fix \(x\ge2\) and \(\alpha\ge1\).

**Case \(\alpha\ge x\).** Bound (3.3) gives
\[
|H_\alpha(x)|\le(1+\log4)x^{1/2}\alpha^{-1/2}
 <350\,x^{1/2}\alpha^{-1/2}.
\tag{5.1}
\]

**Case \(1\le\alpha\le x\).** From (4.2), Corollary 3.2, and Lemma 4.1,
\[
\begin{aligned}
|H_\alpha(x)|
&\le x^{1/2}C_\alpha+\log(2\pi)+|I_\alpha(x)|\\
&\le 78\,x^{1/2}\alpha^{-1/2}+\log(2\pi)+250\,x^{-1/2}\alpha^{1/2}.
\end{aligned}
\tag{5.2}
\]
Since \(\alpha\le x\),
\[
x^{-1/2}\alpha^{1/2}
 =\frac{\alpha}{x}\,x^{1/2}\alpha^{-1/2}
 \le x^{1/2}\alpha^{-1/2},
\tag{5.3}
\]
and \(x^{1/2}\alpha^{-1/2}\ge1\), so \(\log(2\pi)\le\log(2\pi)x^{1/2}\alpha^{-1/2}\).
Thus
\[
|H_\alpha(x)|\le\bigl(78+250+\log(2\pi)\bigr)x^{1/2}\alpha^{-1/2}
 <330\,x^{1/2}\alpha^{-1/2}.
\tag{5.4}
\]
The combination of (5.1) and (5.4) proves (1.4) with \(K=350\).

For the consequence (1.5), if \(\alpha(x)\to\infty\) then
\(\alpha(x)^{-1/2}\to0\), so \(O(x^{1/2}\alpha(x)^{-1/2})=o(x^{1/2})\).
This includes the intermediate range \(1\ll\alpha(x)\ll\sqrt x\); no restriction
between \(\alpha(x)\) and \(x\) is needed beyond \(\alpha(x)\ge1\). ∎

---

## 6. Proof of Theorem 2: mean-square sharpness

Assume RH and fix \(\alpha\ge1\). Let \(y=\log x\), so \(x=e^y\ge2\) and
\(\rho=\tfrac12+i\gamma\). From (4.2),
\[
G_\alpha(y):=e^{-y/2}H_\alpha(e^y)
 =-\sum_\rho m_\rho c_\alpha(\rho)e^{i\gamma y}
   -\log(2\pi)e^{-y/2}+e^{-y/2}I_\alpha(e^y).
\tag{6.1}
\]
By (3.12), \(\sum_\rho m_\rho|c_\alpha(\rho)|<\infty\), so the exponential
series converges absolutely and uniformly on \(y\in\mathbb R\) (zeros are
grouped by their ordinates; under RH distinct ordinates correspond to distinct
zeros, and \(\gamma\) and \(-\gamma\) are conjugate). By Lemma 4.1,
\(|e^{-y/2}I_\alpha(e^y)|\le250\,e^{-y}\alpha^{1/2}\to0\). Hence
\[
G_\alpha(y)=-\sum_\rho m_\rho c_\alpha(\rho)e^{i\gamma y}+o(1)
\qquad(y\to\infty).
\tag{6.2}
\]
For an absolutely convergent exponential series one may integrate termwise:
\[
\frac1Y\int_0^Y
 \left|\sum_\rho a_\rho e^{i\gamma y}\right|^2dy
 \longrightarrow \sum_\rho |a_\rho|^2
\qquad(Y\to\infty),
\tag{6.3}
\]
because \(\frac1Y\int_0^Y e^{i(\gamma-\gamma')y}dy=0\) if \(\gamma\ne\gamma'\)
and \(=1\) if \(\gamma=\gamma'\), and absolute summability permits exchanging
the limit and the double sum. The two \(o(1)\) terms in (6.2) contribute \(0\)
in the mean-square limit. This proves (1.6).

Now fix any nontrivial zero \(\rho_0=\tfrac12+i\gamma_0\) (such zeros exist
classically). Since the conjugate \(\bar\rho_0\) is also a zero, (1.6) gives
\[
M(\alpha)\ge \bigl|m_{\rho_0}c_\alpha(\rho_0)\bigr|^2
 +\bigl|m_{\bar\rho_0}c_\alpha(\bar\rho_0)\bigr|^2
 \ge 2|c_\alpha(\rho_0)|^2.
\tag{6.4}
\]
As \(\alpha\to\infty\), Stirling's ratio formula
\(\Gamma(\alpha+1)/\Gamma(\alpha+1+\rho_0)=\alpha^{-\rho_0}(1+o(1))\)
gives
\[
|c_\alpha(\rho_0)|^2
 =|\Gamma(\rho_0)|^2\,\alpha^{-1}(1+o(1)).
\tag{6.5}
\]
Therefore \(\liminf_{\alpha\to\infty}\alpha M(\alpha)\ge2|\Gamma(\rho_0)|^2\).
Finally, Theorem 1 gives \(|G_\alpha(y)|\le K\alpha^{-1/2}\) for all \(y\ge\log2\), so
\(M(\alpha)\le K^2\alpha^{-1}\). Using \(|\Gamma(\tfrac12+i\gamma_0)|^2
=\pi/\cosh(\pi\gamma_0)\) gives (1.7). ∎

---

## 7. Proof of Theorem 3: sharp power-mode thresholds

For \(\rho=\beta+i\gamma\) with \(\beta\in(\tfrac12,1)\),
\[
H_\alpha^{[\rho]}(x)
=\frac{\Gamma(\alpha+1)\Gamma(\rho+1)}{\Gamma(\rho+\alpha+1)}x^\rho
\tag{7.1}
\]
(the Beta integral gives (7.1) exactly). As \(\alpha\to\infty\), Stirling's formula
gives, for fixed \(\rho\),
\[
\frac{\Gamma(\alpha+1)}{\Gamma(\alpha+\rho+1)}
 =\alpha^{-\rho}\bigl(1+O_\rho(\alpha^{-1})\bigr).
\tag{7.2}
\]
Hence
\[
\frac{|H_\alpha^{[\rho]}(x)|}{x^{1/2}}
 =|\Gamma(\rho+1)|\,\alpha^{-\beta}x^{\beta-1/2}
 \bigl(1+O_\rho(\alpha^{-1})\bigr).
\tag{7.3}
\]
Since \(\beta\,c_\beta=\beta-\tfrac12\), (7.3) is exactly (1.10). The three
conclusions follow immediately from the behavior of \((x^{c_\beta}/\alpha)^\beta\).

For \(\alpha(x)=x^{c+o(1)}\), \(x^{c_\beta}/\alpha(x)
 =x^{c_\beta-c+o(1)}\), so (1.10) tends to \(+\infty\) when
\(c_\beta>c\), i.e. when \(\beta>1/[2(1-c)]\), and tends to \(0\) when
\(c_\beta<c\). In the latter case the single-mode model satisfies even
\(o(x^{1/2})\). For \(c=1/2\), the threshold \(1/[2(1-c)]=1\) exceeds every
\(\beta<1\), consistent with the automatic Chebyshev bound (3.2); for
\(\alpha(x)=x^{o(1)}\) one has \(c_\beta>0\), so every fixed \(\beta>\tfrac12\)
violates \(O(x^{1/2})\). ∎

---

## 8. Explicit constants and what is new

The constants in the chain of estimates are explicit:
\[
\begin{array}{c|c}
\text{quantity} & \text{bound}\\ \hline
B_1(\alpha)=B(\tfrac12,\alpha+1) & \le\sqrt\pi\,\alpha^{-1/2}\\
\|f_\alpha''\|_{L^1} & \le2B_1(\alpha)\\
|c_\alpha(\rho)|,\ |\gamma|\ge1 & \le3B_1(\alpha)\gamma^{-2}\\
C_\alpha=\sum_\rho |c_\alpha(\rho)| & \le78\,\alpha^{-1/2}\\
|\zeta'/\zeta(-\tfrac12+it)| & \le25\log(|t|+2)\\
|I_\alpha(x)| & \le250\,x^{-1/2}\alpha^{1/2}\\
|H_\alpha(x)|,\ \alpha\ge1,\ x\ge2 & \le350\,x^{1/2}\alpha^{-1/2}
\end{array}
\]
These constants are far from optimal; they are chosen for simple explicit
proofs. The quantitative content of Theorems 1--2 does not depend on their
sharpness.

**New in this report.**

1. The two-sided derivative bound (3.7) and Fourier bound (3.8) for the
   Beta kernel, uniform for all \(\alpha\ge1\); consequently the uniform
   critical-line coefficient sum \(C_\alpha\le78\,\alpha^{-1/2}\) (Corollary 3.2).
2. The explicit logarithmic-derivative bound (3.16) on \(\Re s=-\tfrac12\)
   and the uniform contour remainder bound (4.4).
3. Theorem 1: the \(\alpha\)-independent bound \(|H_\alpha(x)|\le Kx^{1/2}\alpha^{-1/2}\)
   under RH for all \(\alpha\ge1\), resolving the intermediate range
   \(1\ll\alpha(x)\ll\sqrt x\) by giving \(o(x^{1/2})\) when \(\alpha(x)\to\infty\).
4. Theorem 2: the almost-periodic mean-square identity (1.6) and the explicit
   positive lower bound for \(\liminf\alpha M(\alpha)\), showing the exponent
   \(-\tfrac12\) is optimal in mean square.
5. Theorem 3: the exact variable-order threshold \(c_\beta=1-\frac1{2\beta}\)
   for every power mode \(t^\beta\), the sharp phase diagram at
   \(\alpha(x)=x^{c+o(1)}\), and the resulting no-go statement for fixed growth
   exponents \(0<c<\tfrac12\).

**Classical / archived inputs used.** Chebyshev's \(\psi(t)\le t\log4\);
the Riemann--von Mangoldt zero count; the functional equation and Euler product
of \(\zeta\); the Beta/Gamma integral and Stirling ratio; the principal branch
of powers; the archived exact zero expansion and its inverse-Mellin derivation
(Part VI of the volume, `.ultramath/smy3fiw8o/m8/`); the archived single-mode
identity (8.2) of that report.

---

## 9. What is not claimed, limitations, and open points

* **RH is not proved.** Theorems 1 and 2 are conditional on the explicitly
  labelled hypothesis RH. Theorem 3 is an unconditional statement about power
  modes, not about the actual zero set of \(\zeta\).
* **No converse from variable-order bounds to RH is proved here.** Theorems 1
  and 2 prove the positive direction under RH; Theorem 3 shows that in the
  class of single power modes, a fixed growth exponent \(0<c<\tfrac12\) hides
  some off-critical modes, so a naive converse cannot hold in that model class.
  Whether a variable-order bound with \(\alpha(x)=x^{o(1)}\) along the actual
  \(\zeta\) could imply RH is left open.
* **The regime \(\alpha(x)\downarrow0\) is not addressed.** The archived report
  leaves both the intermediate range and the small-order regime open; this
  report settles the former (for \(\alpha\ge1\)) and says nothing about
  \(\alpha(x)\to0\).
* **Constants are not optimized.** \(K=350\) and the constants in Section 8 are
  explicit but deliberately crude. The mean-square lower bound involves the
  tiny constant \(\pi/\cosh(\pi\gamma_0)\) for the first zero; it is positive
  and explicit, not numerically useful.
* **No claim about the Mertens endpoint or the prime-counting \(J_\alpha\)
  branch points** is made; those are different open points of Part VI.
* **No literature-priority claim** is made. All analytic inputs are standard
  and the project-internal inputs are listed in `sources.md`.

---

## 10. Verification

The deterministic script `verify.py` (saved output `verification_output.txt`)
checks numerically and symbolically:

1. the bounds \(B_1(\alpha)\le\sqrt\pi\alpha^{-1/2}\),
   \(\|f_\alpha''\|_1\le2B_1(\alpha)\), and
   \(|\widehat f_\alpha(t)|\le3B_1(\alpha)/t^2\) on a grid of \(\alpha\);
2. the coefficient tail bound \(|c_\alpha(\rho)|\le3B_1(\alpha)/\gamma^2\)
   and the explicit zero-count bound on sample heights;
3. the logarithmic-derivative bound (3.16) on a grid of \(t\);
4. the truncated zero expansion (4.2) against exact finite sums for several
   \(x,\alpha\), and the uniform inequality (1.4) for a grid of \(x,\alpha\)
   including \(\alpha\ge x\);
5. the mean-square Parseval identity on finite exponential truncations and
   the validity of the lower bound in (1.7);
6. the power-mode threshold formula (1.10) at exponent \(c_\beta\) and on both
   sides of the threshold.

Numerical verification corroborates the identities and inequalities; it is not
used as a proof. All proofs are those of Sections 3--7.
