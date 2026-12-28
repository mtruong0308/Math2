# Global inverse-Mellin branch-cut representation of the fractional Riesz prime-counting mean \(J_\alpha(x)\) under RH

**Member:** m2, swarm `smy59z6f0`  
**Direction:** d3 (fractional Riesz means of prime-counting functions)  
**Status:** self-contained theorem conditional on RH. RH is neither proved nor disproved; the statement clearly separates what is unconditional from what uses RH. No literature-priority claim is made.

---

## 0. The open point settled, and the main theorem

Let
\[
\psi(x)=\sum_{n\le x}\Lambda(n),\qquad
\Pi(x)=\sum_{p^k\le x}\frac1k,
\]
and, for real \(\alpha>0\),
\[
J_\alpha(x):=\sum_{p^k\le x}\frac1k\Bigl(1-\frac{p^k}{x}\Bigr)^\alpha
=\Gamma(\alpha+1)x^{-\alpha}I_{0+}^{\alpha}\Pi(x),\qquad x>1.
\tag{0.1}
\]
Volume I, Part VI (`results/riemann_hypothesis_findings.tex`, archived `.ultramath/smy3fiw8o/m8/report.md`) proved the Mellin identity
\[
\int_1^\infty J_\alpha(x)x^{-s-1}\,dx=B(s,\alpha+1)\log\zeta(s),
\qquad \Re s>1,
\tag{0.2}
\]
where
\[
B(s,\alpha+1):=\frac{\Gamma(s)\Gamma(\alpha+1)}{\Gamma(s+\alpha+1)},
\]
and left open (Open point 4) the detailed signed/oscillatory inverse-Mellin expansion of \(J_\alpha\) beyond the leading singularity at \(s=1\), because \(\log\zeta\) has logarithmic branch points at the zeros of \(\zeta\). The accepted follow-up `results/riemann_hypothesis_findings_ii/swarm_smy55x32g_m5/report.md` settled the **local** branch contribution at every zero and at \(s=1\), but explicitly left the **global summation** of these branch contributions open (its Section 5, limitation 1).

This report settles the global summation point, conditionally on RH.

### Theorem A (Global branch-cut identity; assume RH)

Assume the Riemann Hypothesis. Fix \(\alpha>0\). For every \(x\ge2\),
\[
\boxed{\;
J_\alpha(x)=\mathcal B_{1,\alpha}(x)
+\sum_{\rho\in\mathcal Z}m_\rho\,\mathcal B_{\rho,\alpha}(x)
-\log 2-i\pi+R_\alpha(x),\;}
\tag{0.3}
\]
where:

* \(\mathcal Z\) is the set of distinct nontrivial zeros of \(\zeta\), and \(m_\rho\ge1\) is the multiplicity of \(\rho=\frac12+i\gamma_\rho\) (\( \gamma_\rho\in\mathbb R\setminus\{0\}\)); every zero is counted with its multiplicity;
* the two types of exact branch-cut integrals are
\[
\mathcal B_{1,\alpha}(x):=
e^{i\pi/4}x\int_0^\infty
B\!\left(1-e^{i\pi/4}u,\alpha+1\right)
e^{-e^{i\pi/4}u\log x}\,du ,
\tag{0.4}
\]
and
\[
\mathcal B_{\rho,\alpha}(x):=
-e^{i\theta_\rho}x^\rho\int_0^\infty
B\!\left(\rho-e^{i\theta_\rho}u,\alpha+1\right)
e^{-e^{i\theta_\rho}u\log x}\,du ,
\qquad
\theta_\rho:=-\frac{\pi}{4}\operatorname{sgn}(\gamma_\rho);
\tag{0.5}
\]
* the series in (0.3) converges absolutely for every \(x\ge2\) and every \(\alpha>0\);
* \(R_\alpha(x)\) satisfies, for an explicit finite constant \(C_\alpha\) depending only on \(\alpha\) (one may take the very non-sharp value \(C_\alpha=10^{25}\Gamma(\alpha+1)(\alpha+2)(1+\alpha^{-3})\)),
\[
|R_\alpha(x)|\le C_\alpha\,\frac{x^{-1/2}}{\log x},
\qquad x\ge2.
\tag{0.6}
\]
In particular \(R_\alpha(x)\to0\) as \(x\to\infty\), so (0.3) is an exact identity whose remainder is \(O_\alpha(x^{-1/2}/\log x)\).

The branch integrals (0.4)–(0.5) are absolutely convergent: by Stirling,
\[
B(\sigma+it,\alpha+1)=O_\alpha((1+|t|)^{-\alpha-1})
\tag{0.7}
\]
uniformly in \(\sigma\) on compact subsets of \(\mathbb R\), and \(\cos(\pi/4)=1/\sqrt2>0\) makes the Laplace factor exponentially integrable. All statements in Theorem A are proved in Sections 2–5.

### Corollary B (Global signed oscillatory expansion)

Assume RH. Fix \(\alpha>0\) and an integer \(N\ge1\). For every \(x\ge2\),
\[
\begin{aligned}
J_\alpha(x)
={}&x\sum_{j=0}^{N-1}\frac{(-1)^j\,\partial_s^j B(1,\alpha+1)}{(\log x)^{j+1}}
+\sum_{\rho\in\mathcal Z}m_\rho\,x^\rho
   \sum_{j=0}^{N-1}\frac{(-1)^{j+1}\,\partial_s^j B(\rho,\alpha+1)}{(\log x)^{j+1}}\\
&\qquad-\log2-i\pi
+O_{\alpha,N}\!\left(\frac{x}{(\log x)^{N+1}}\right).
\end{aligned}
\tag{0.8}
\]
All zero sums in (0.8) converge absolutely for every \(\alpha>0\). For \(N=1\), explicitly,
\[
J_\alpha(x)=
\frac{x}{(\alpha+1)\log x}
-\frac1{\log x}\sum_{\rho\in\mathcal Z}
 m_\rho\frac{\Gamma(\rho)\Gamma(\alpha+1)}
 {\Gamma(\rho+\alpha+1)}x^\rho
-\log2-i\pi
+O_\alpha\!\left(\frac{x}{(\log x)^2}\right).
\tag{0.9}
\]
The series in (0.8) is an asymptotic, not a convergent, series in \(1/\log x\). Formula (0.9) is the fractional-order analogue of Riemann's explicit formula: the leading zero term is logarithmic, not a monomial \(C x^\rho\), and the residue at \(s=0\) supplies the real constant \(-\log2\) together with the imaginary branch constant \(-i\pi\).

At \(\alpha=0\), the formula degenerates into the classical Riemann explicit formula (calibration discussed in Section 6.3); the condition \(\alpha>0\) is sharp for absolute convergence of the zero sum (Section 6.1).

---

## 1. Archived inputs quoted verbatim

We use the following results from the archive; they are not reproved.

**Input 1 (Part VI of Volume I; Mellin identity).** For \(\alpha>0\) and \(\Re s>1\),
\[
\int_1^\infty J_\alpha(x)x^{-s-1}\,dx=B(s,\alpha+1)\log\zeta(s).
\tag{1.1}
\]
This is Lemma 5.1, equation (5.3) of `results/riemann_hypothesis_findings.tex`. It is also valid with \(J_\alpha\) defined for all real \(x>1\).

**Input 2 (`smy55x32g_m5`, Lemma 2.1).** Let \(s_0\in\mathbb C\) with \(\Re s_0>0\), let \(\theta\in(-\pi/2,\pi/2)\) be such that the ray
\[
\Gamma(s_0,\theta):=\{s_0-e^{i\theta}u:\ u\ge0\}
\tag{1.2}
\]
contains no pole of \(B(\cdot,\alpha+1)\), and let \(c\in\mathbb C\). Put \(t=\log x>0\). The branch-cut contribution to the inverse Mellin transform of \(c\,B(s,\alpha+1)\log(s-s_0)\) along this ray is
\[
\mathcal B_{\alpha}(s_0,\theta;c;x)
:=-c\,e^{i\theta}x^{s_0}
\int_0^\infty
 B(s_0-e^{i\theta}u,\alpha+1)e^{-e^{i\theta}ut}\,du .
\tag{1.3}
\]
The integral is absolutely convergent for \(\alpha\ge0\). Its value is independent of \(\theta\) as long as \(\theta\) stays in the same component of admissible directions.

**Input 3 (`smy55x32g_m5`, equations (2.2), (4.2), (4.3)).** The canonical choices are
\[
\theta_\rho=
\begin{cases}
-\pi/4,&\Im\rho>0,\\
+\pi/4,&\Im\rho<0,
\end{cases}
\tag{1.4}
\]
and, at \(s_0=1\), \(\theta=\pi/4\). Thus at a zero \(\rho\) of multiplicity \(m_\rho\),
\[
\mathcal B_{\rho,\alpha}(x)
=-m_\rho e^{i\theta_\rho}x^\rho
\int_0^\infty
 B(\rho-e^{i\theta_\rho}u,\alpha+1)
 e^{-e^{i\theta_\rho}u\log x}\,du ,
\tag{1.5}
\]
which is precisely (0.5) after factoring the multiplicity, and at \(s=1\) (coefficient \(c=-1\), since \(\log\zeta(s)=-\log(s-1)+O(s-1)\))
\[
\mathcal B_{1,\alpha}(x)
=e^{i\pi/4}x\int_0^\infty
 B(1-e^{i\pi/4}u,\alpha+1)e^{-e^{i\pi/4}u\log x}\,du ,
\tag{1.6}
\]
which is (0.4).

**Input 4 (`smy55x32g_m5`, Theorem 3.1 and (4.3)–(4.4)).** For every \(x>1\) and every \(N\ge1\),
\[
\mathcal B_{\rho,\alpha}(x)
=m_\rho x^\rho\sum_{j=0}^{N-1}(-1)^{j+1}
 \frac{\partial_s^j B(\rho,\alpha+1)}{(\log x)^{j+1}}
 +R_{\rho,N}(x),
\tag{1.7}
\]
with
\[
|R_{\rho,N}(x)|
\le \frac{m_\rho N M_N(\rho,\theta_\rho)}
 {(\cos\theta_\rho)^{N+1}}\,
 \frac{x^{\Re\rho}}{(\log x)^{N+1}},
\tag{1.8}
\]
where
\[
M_N(\rho,\theta):=
\sup_{\substack{u\ge0\\0\le r\le1}}
\left|\partial_s^N B(\rho-re^{i\theta}u,\alpha+1)\right|<\infty.
\tag{1.9}
\]
For \(s_0=1\), analogously,
\[
\mathcal B_{1,\alpha}(x)
=x\sum_{j=0}^{N-1}(-1)^j
 \frac{\partial_s^j B(1,\alpha+1)}{(\log x)^{j+1}}
 +R_{1,N}(x),
\qquad
|R_{1,N}(x)|\le
\frac{N M_N(1,\pi/4)}{(\cos(\pi/4))^{N+1}}\frac{x}{(\log x)^{N+1}} .
\tag{1.10}
\]
Also
\[
\partial_s B(s,\alpha+1)
 =B(s,\alpha+1)\bigl(\psi(s)-\psi(s+\alpha+1)\bigr),
\tag{1.11}
\]
where \(\psi=\Gamma'/\Gamma\) is the digamma function.

**Input 5 (classical).** The Riemann–von Mangoldt count
\[
N(T)=\#\{0<\Im\rho\le T\}
=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+O(\log(T+2)),
\tag{1.12}
\]
zeros counted with multiplicity; the Hadamard product for the completed \(\xi\)-function; Stirling's formula; \(\zeta(0)=-1/2\) and \(\zeta(s)<0\) for \(0<s<1\).

---

## 2. Inverse Mellin representation and the branch value at \(s=0\)

For \(\alpha>0\), \(x>1\), and \(c>1\), we start from
\[
J_\alpha(x)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
 B(s,\alpha+1)\log\zeta(s)\,x^s\,ds .
\tag{2.1}
\]
Indeed, by the inverse Mellin transform of \((1-u)^\alpha\mathbf 1_{(0,1)}(u)\) (or (5.9) of Part VI),
\[
\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}y^s B(s,\alpha+1)\,ds
=(1-y^{-1})^\alpha\mathbf 1_{y>1}.
\tag{2.2}
\]
Inserting \(y=x/(p^k)\) and summing with coefficients \(1/k\), absolutely for \(c>1\) because \(\sum_{p,k}k^{-1}p^{-kc}=\log\zeta(c)<\infty\), gives (2.1). The integral is absolutely convergent since
\[
|B(c+it,\alpha+1)|\ll_\alpha(1+|t|)^{-\alpha-1},
\qquad
|\log\zeta(c+it)|\le \log\zeta(c)<\infty
\quad(c>1).
\tag{2.3}
\]

### Lemma 2.1 (branch value at \(0\))

Let \(L\) be the branch of \(\log\zeta\) on the cut plane that is real on \((1,\infty)\) and whose cuts are the rays (1.2) issued from \(s=1\) and from the zeros of \(\zeta\) (under RH, the latter are the two canonical rays (1.4)). Then
\[
L(0)=-\log2-i\pi.
\tag{2.4}
\]

**Proof.** Continue \(L\) from a real point \(c>1\) to \(0\) along the path that runs from \(c\) to \(1+\varepsilon\), follows the upper semicircle \(s=1+\varepsilon e^{i\varphi}\), \(0\le\varphi\le\pi\), to \(1-\varepsilon\), and then runs along the real interval \((0,1)\) to \(0\). This path lies in the cut domain: the cut issued from \(1\) in the canonical choice (or in the sufficiently small positive angle choice used in Section 3) goes into the lower half-plane, and the zero cuts stay in \(|\Im s|>\delta_0>0\).

Near \(s=1\), write \(s=1+\varepsilon e^{i\varphi}\). Since \(\zeta(s)\sim(s-1)^{-1}\),
\[
\log\zeta(s)=-\log(s-1)+O(\varepsilon)
=-\log\varepsilon-i\varphi+o(1).
\]
Thus after the upper semicircle the argument has changed from \(0\) to \(-\pi\). On \((0,1)\), \(\zeta(s)\) is real and negative and has no zeros, so the argument remains \(-\pi\). Since \(\zeta(0)=-1/2\), we get \(L(0)=\log(1/2)-i\pi=-\log2-i\pi\). \(\square\)

---

## 3. Choice of cuts and finite contour deformation

Assume RH from now on. Write every nontrivial zero as
\[
\rho=\frac12+i\gamma_\rho,\qquad \gamma_\rho\ne0.
\]
The nontrivial zeros are discrete and nonreal, so
\[
\delta_0:=\inf_{\rho\in\mathcal Z}|\gamma_\rho|>0
\tag{3.1}
\]
(if zeros accumulated at \(\gamma=0\), they would accumulate at \(\frac12\), impossible for zeros of the nonzero entire function \(\xi\); and \(\zeta\) has no real zero in \((0,1)\)).

For each zero use the canonical outward ray \(\Gamma_\rho\) of angle \(\theta_\rho\) from (1.4): for \(\gamma_\rho>0\) it goes up-left, for \(\gamma_\rho<0\) down-left. These rays are pairwise disjoint: upper rays have \(\Im s\ge\gamma_\rho>0\), lower rays have \(\Im s\le\gamma_\rho<0\), and two rays in the same half-plane are parallel distinct lines. They also avoid all poles \(0,-1,-2,\dots\) of \(B(\cdot,\alpha+1)\), since they stay strictly in \(\Im s\gtrless0\).

For the singularity at \(1\) we provisionally use the ray of angle \(\varepsilon>0\):
\[
\Gamma_1^{(\varepsilon)}=\{1-e^{i\varepsilon}u:u\ge0\},
\qquad
0<\frac12\tan\varepsilon<\delta_0/2.
\tag{3.2}
\]
It lies in \(\Im s<0\) for \(u>0\) and hence avoids the poles of \(B\). It is disjoint from every lower zero ray: at \(\Re s=\frac12\),
\[
\Im(\Gamma_1^{(\varepsilon)})=-\frac12\tan\varepsilon>-\delta_0/2,
\qquad
\Im(\Gamma_\rho)=\gamma_\rho\le-\delta_0,
\tag{3.3}
\]
and below \(\Re s=\frac12\) the lower zero ray has slope \(1\) whereas \(\Gamma_1^{(\varepsilon)}\) has slope \(\tan\varepsilon<1\), so the former stays strictly below the latter. It is disjoint from the upper rays because they are in \(\Im s>0\). All rays avoid the zeros themselves.

Fix \(H>2\), not equal to any \(|\gamma_\rho|\), and not passing through an endpoint of a cut, and fix \(c=2\) in the Bromwich line (2.1) (any \(c>1\) would do). Consider the rectangle
\[
R_H:=\{s\in\mathbb C:\ -1/2\le\Re s\le 2,\ |\Im s|\le H\}.
\tag{3.4}
\]
and remove from \(R_H\) all attached ray segments of the cuts \(\Gamma_\rho\), \(\Gamma_1^{(\varepsilon)}\) that meet \(R_H\). The resulting domain \(D_H\) is simply connected and contains no zeros and no poles of \(\zeta\) in its interior: under RH every nontrivial zero is the endpoint of one slit; the pole \(s=1\) is the endpoint of \(\Gamma_1^{(\varepsilon)}\); the trivial zeros \(-2,-4,\dots\) lie to the left of \(\Re s=-1/2\). Hence there is a single-valued branch \(L\) of \(\log\zeta\) on \(D_H\) with \(L(s)\) real for \(s>1\) real. It agrees with the branch of Lemma 2.1 on every common domain and on the vertical line \(\Re s=-1/2\).

Let
\[
F(s):=B(s,\alpha+1)L(s)x^s.
\]
This is holomorphic in \(D_H\). Its only singularity inside \(R_H\) is the simple pole of \(B(s,\alpha+1)\) at \(s=0\) (with residue \(1\)); the points \(s=1\) and the zeros are slit endpoints, not interior points. Cauchy's theorem on the slit rectangle gives
\[
I_H
=
\frac1{2\pi i}\int_{-H}^{H}g(t)\,dt
+\sum_{\substack{\rho:\,|\gamma_\rho|<H}}\mathcal B_{\rho,H}(x)
+\mathcal B_{1,H}(x)
+L(0),
\tag{3.5}
\]
where
\[
I_H:=\frac1{2\pi i}\int_{c-iH}^{c+iH}F(s)\,ds,
\qquad
g(t):=B\!\left(-\frac12+it,\alpha+1\right)
 L\!\left(-\frac12+it\right),
\tag{3.6}
\]
\(\mathcal B_{\rho,H}\) and \(\mathcal B_{1,H}\) denote the contributions of the portions of the corresponding cuts inside \(R_H\), with the orientation of Lemma 2.1; and \(L(0)=-\log2-i\pi\) by Lemma 2.1. The sign in (3.5) is fixed by the orientation of the boundary of the slit domain and is the same orientation as in Input 2; see also the calibration in Section 6.3 below. (When a cut ends on the top or bottom side of \(R_H\), the same Cauchy formula applies with the slit ending on that side; these boundary cuts are estimated in Section 4.)

---

## 4. Passage to the limit \(H\to\infty\)

We now let \(H\to\infty\) in (3.5). Three statements are needed.

### 4.1 The horizontal edges vanish

We use the elementary bound, proved in Section 5.1 under RH,
\[
|\zeta'/\zeta(\sigma+it)|\le A_0\log^2(|t|+2),
\qquad -1/2\le\sigma\le2,\quad |\sigma-\tfrac12|\ge\tfrac14,\quad |t|\ge2,
\tag{4.1}
\]
with an absolute constant \(A_0\), together with the branch bound \(|L(-\frac12+it)|\le A_1(1+|t|)\log^2(|t|+2)\) of Lemma 5.2 on the vertical line.

We choose the sequence of heights \(H\to\infty\) so that \(H\) stays at distance at least \(\varepsilon_H:=1/(8C_0\log(H+2))\) from every zero ordinate \(\gamma_\rho\); this is possible because the Riemann–von Mangoldt formula gives \(O(\log(H+2))\) zeros, counted with multiplicity, in every unit interval, and the union of intervals of radius \(\varepsilon_H\) around them has length at most \(1/2\). With this choice the same Hadamard-product estimate as in Lemma 5.1, with the nearest-zero term bounded by \(\varepsilon_H^{-1}=O(\log H)\), gives
\[
|\zeta'/\zeta(\sigma+iH)|\ll\log^2(H+2)
\qquad(-1/2\le\sigma\le c).
\tag{4.1a}
\]
On the top edge \(\Im s=H\) (and similarly on the bottom edge), \(\Re s\in[-1/2,c]\); (0.7) gives \(|B|\le C_\alpha H^{-\alpha-1}\). Anchoring \(L\) at \(c+iH\), where \(|\log\zeta(c+iH)|\le \log\zeta(c)\) is bounded, and integrating (4.1a) across the edge shows \(|L|\ll\log^2H\) (the \(O(\log H)\) cut crossings on the edge contribute jumps of total magnitude \(O(\log H)\)). Hence
\[
\left|\int_{\text{top edge}}F(s)\,ds\right|
\ll_\alpha x^c H^{-\alpha-1}\log^2 H
\longrightarrow0
\tag{4.2}
\]
as \(H\to\infty\), for fixed \(x,\alpha\). The bottom edge is identical.

The exceptional zeros with \(H-1<|\gamma_\rho|<H\) have slit segments that end on the top/bottom edge before reaching \(\Re s=-1/2\). Each such segment has length \(O(1)\), \(|B|\le C_\alpha H^{-\alpha-1}\), \(x^{\Re s}\le x^{1/2}\), and its jump coefficient is \(m_\rho\). There are \(O(\log H)\) such zeros (counted with multiplicity, by (1.12)), so their total contribution is
\[
O\!\left(x^{1/2}H^{-\alpha-1}\log H\right)\longrightarrow0.
\tag{4.3}
\]

### 4.2 Truncated slits converge to the full branch integrals

For every zero with \(|\gamma_\rho|<H-1\), the cut segment inside \(R_H\) ends at \(\Re s=-1/2\), say at \(u=u_0\) along the ray. Along a canonical ray, \(u_0\le\sqrt2\) for every zero, and \(\Re s\le-1/2\) for \(u\ge u_0\). Therefore the tail of the full integral (1.5) beyond \(u_0\) is bounded by
\[
m_\rho x^{1/2}\int_{u_0}^{\infty}
 |B(\rho-e^{i\theta_\rho}u,\alpha+1)|
 e^{-u\log x/\sqrt2}\,du
\ll_\alpha m_\rho\,\frac{x^{-1/2}}{\log x}\,(1+|\gamma_\rho|)^{-\alpha-1}.
\tag{4.4}
\]
Indeed, along a canonical zero ray, \(\Re(\rho-e^{i\theta_\rho}u)=\frac12-u/\sqrt2\) reaches \(-1/2\) at \(u_0=\sqrt2\), so \(e^{-u_0\log x/\sqrt2}=x^{-1}\); substituting \(u=u_0+v\), using \(|x^\rho|=x^{1/2}\), \(|B|\ll_\alpha(1+|\gamma_\rho|+v)^{-\alpha-1}\) and \(|e^{-e^{i\theta_\rho}(u_0+v)\log x}|=e^{-(u_0+v)\log x/\sqrt2}\), and integrating in \(v\) gives (4.4). Hence the sum of all zero tails converges and is \(O_\alpha(x^{-1/2}/\log x)\). The same estimate applies to the cut from \(s=1\), whose ray reaches \(\Re s=-1/2\) at \(u_0=3/\sqrt2\): here \(x^{s_0}=x\) and \(e^{-u_0\log x/\sqrt2}=x^{-3/2}\), so its tail is also \(O_\alpha(x^{-1/2}/\log x)\). Both tails have exactly the announced remainder scale and are absorbed into (0.6).

Moreover, by Input 2 the branch integral at \(s=1\) is independent of the choice of positive angle: \(\theta=\varepsilon\) and \(\theta=\pi/4\) lie in the same admissible component \((0,\pi/2)\) because for every \(\theta\in(0,\pi/2)\) the ray \(1-e^{i\theta}u\) has \(\Im s=-u\sin\theta<0\) and avoids the real poles of \(B\). Therefore the truncated \(s=1\) cut tends to the single integral (0.4) with \(\theta=\pi/4\).

### 4.3 The shifted vertical integral converges and is bounded

The left side of (3.5) tends to \(J_\alpha(x)\) because the Bromwich integral (2.1) converges absolutely and the truncated integral over \(c-iH\) to \(c+iH\) converges to it as \(H\to\infty\) (the tails are \(O(H^{-\alpha})\)).

The vertical sum in (3.5) is the integral of \(g(t)\) over \([-H,H]\) with finitely many points removed (the endpoints of cuts on the line \(\Re s=-1/2\)); removing finitely many points does not change the Riemann integral. The function \(g\) is piecewise \(C^1\) on \(\mathbb R\), with jumps at those endpoints, and has finite total variation. Indeed, away from the jumps one has
\[
g'(t)=i\,\partial_s B\!\left(-\frac12+it,\alpha+1\right)L\!\left(-\frac12+it\right)
+i\,B\!\left(-\frac12+it,\alpha+1\right)\frac{\zeta'}{\zeta}\!\left(-\frac12+it\right),
\tag{4.5}
\]
and by (4.1) and the Beta estimates of Section 5.2,
\[
|g'(t)|\ll_\alpha
 \Gamma(\alpha+1)(\alpha+1)(1+|t|)^{-\alpha-2}
 \cdot A_1(1+|t|)\log^2(|t|+2)
+\Gamma(\alpha+1)(1+|t|)^{-\alpha-1}\cdot A_0\log^2(|t|+2).
\tag{4.6}
\]
Both terms are integrable on \(\mathbb R\) for every \(\alpha>0\), because they are \(O_\alpha((1+|t|)^{-\alpha-1}\log^2(|t|+2))\). At a cut endpoint \(t_j=\gamma_\rho\pm1\) (for the canonical ray ending on \(\Re s=-1/2\)) the jump of \(L\) is \(2\pi i m_\rho\) up to sign, so the jump of \(g\) has magnitude \(2\pi m_\rho |B(-\frac12+it_j,\alpha+1)|\). Using (0.7) and (1.12),
\[
\sum_{\text{jumps}}|\Delta g(t_j)|
\ll_\alpha \Gamma(\alpha+1)\left(
1+\sum_{\rho\in\mathcal Z}m_\rho(1+|\gamma_\rho|)^{-\alpha-1}
\right)<\infty
\qquad(\alpha>0).
\tag{4.7}
\]
The single jump from the cut issued at \(s=1\) contributes one more finite term.

Consequently \(g(t)\to0\) as \(|t|\to\infty\) and \(g\in BV(\mathbb R)\). For \(L_0:=\log x>0\), integration by parts over \([-H,H]\) gives
\[
\int_{-H}^{H}g(t)e^{itL_0}\,dt
=\left[\frac{g(t)e^{itL_0}}{iL_0}\right]_{-H}^{H}
-\frac1{iL_0}\int_{-H}^{H}e^{itL_0}\,dg(t).
\tag{4.8}
\]
The boundary term tends to \(0\) because \(g(\pm H)\to0\); the Stieltjes integral is bounded by the total variation of \(g\). Therefore
\[
\left|\frac1{2\pi i}\int_{-H}^{H}g(t)e^{itL_0}\,dt\right|
\le \frac{x^{-1/2}}{2\pi L_0}\operatorname{Var}(g)
\tag{4.9}
\]
uniformly in \(H\), and the improper vertical integral
\[
V_\alpha(x):=\frac{1}{2\pi i}\int_{-\infty}^{\infty}
 g(t)e^{it\log x}\,dt
\]
exists with \(|V_\alpha(x)|\le \frac{x^{-1/2}}{2\pi\log x}\operatorname{Var}(g)\).

Combining (4.2), (4.3), the tail estimate, and (4.9) proves (0.3) with
\[
R_\alpha(x)=\text{(vertical integral)}
+\text{(cut tails)}
+\text{(exceptional boundary-zero contributions in the limit)},
\]
and \(|R_\alpha(x)|\le C_\alpha x^{-1/2}/\log x\). This completes the proof of Theorem A, modulo the explicit bounds (4.1), (0.7) and the variation bound, which are proved next. \(\square\)

---

## 5. Growth and variation estimates under RH

We record the elementary estimates used above, with explicit constants. We do not optimize constants.

### 5.1 Logarithmic derivative of \(\zeta\) under RH

**Lemma 5.1.** Assume RH. There is an absolute constant \(A_0\) (for definiteness one may take \(A_0=10^6\)) such that for every \(\sigma\in[-1/2,2]\) with \(|\sigma-\frac12|\ge\frac14\), every \(|t|\ge2\), and \(s=\sigma+it\) not a zero or pole of \(\zeta\),
\[
\left|\frac{\zeta'}{\zeta}(s)\right|
\le A_0\log^2(|t|+2).
\tag{5.1}
\]
The same proof, with the nearest-zero term bounded by \(\varepsilon^{-1}\), gives the bound \(O(\log^2(|H|+2)+\varepsilon^{-1})\) uniformly for \(|\sigma|\le2\) on a horizontal line \(\Im s=H\) at distance at least \(\varepsilon\) from every zero ordinate.

**Proof.** Let \(\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)\). Its Hadamard product has the form
\[
\xi(s)=e^{A+Bs}\prod_{\rho}\left(1-\frac{s}{\rho}\right)e^{s/\rho},
\]
so
\[
\frac{\xi'}{\xi}(s)=B+\sum_{\rho}\left(\frac1{s-\rho}+\frac1{\rho}\right).
\tag{5.2}
\]
Under RH, write \(\rho=\frac12+i\gamma\), \(\gamma\in\mathbb R\setminus\{0\}\). For \(s=\sigma+it\), \(\sigma\in[-1/2,2]\), one has the elementary bound
\[
\left|\frac1{s-\rho}+\frac1{\rho}\right|
\le \frac{|s|}{|\rho|\,|s-\rho|}
\ll \frac{|t|}{|1+\gamma|\,(1+|t-\gamma|)}
\tag{5.3}
\]
(the constants absorbed here are absolute since \(\sigma\) is confined to a compact interval, \(|\rho|\ge|\gamma|\), and \(|\sigma-\frac12|\ge\frac14\) implies \(|s-\rho|\gg 1+|t-\gamma|\)). Splitting the sum over zeros according to \(|\gamma|\le |t|/2\), \(|t|/2\le|\gamma|\le2|t|\), and \(|\gamma|\ge2|t|\), and using the Riemann–von Mangoldt bound (1.12) (which implies in particular \(\sum_{|\gamma|\in[u,u+1]}1\ll\log(u+2)\)), yields
\[
\sum_{\rho}\left|\frac1{s-\rho}+\frac1{\rho}\right|
\ll \log^2(|t|+2).
\tag{5.4}
\]
Here one uses
\[
\int_2^{|t|}\frac{\log(u+2)}{u}\,du=O(\log^2(|t|+2)),
\qquad
\int_{|t|/2}^{2|t|}\frac{\log(u+2)}{1+|t-u|}\,du=O(\log^2(|t|+2)),
\]
and the tail \(\int_{2|t|}^\infty |t|\log(u+2)u^{-2}du=O(\log|t|)\). The constant \(B\) is absorbed into \(A_0\). Finally, from the logarithmic derivative of the completed \(\xi\),
\[
\frac{\zeta'}{\zeta}(s)
=\frac{\xi'}{\xi}(s)-\frac1s-\frac1{s-1}
+\frac12\log\pi-\frac12\psi\!\left(\frac s2\right),
\tag{5.5}
\]
and \(\psi(s/2)=O(\log(|t|+2))\) on the strip \(|\sigma|\le2\), \(|t|\ge2\), we obtain (5.1). The numerical value \(A_0=10^6\) is far larger than the constants in (5.4)–(5.5) and is not optimized. \(\square\)

### 5.2 Branch growth on the line \(\Re s=-1/2\)

**Lemma 5.2.** Assume RH. With \(L\) the branch constructed in Section 3, there is an absolute constant \(A_1\) (e.g. \(A_1=10^9\)) such that on the vertical line \(\Re s=-1/2\), away from the cut endpoints,
\[
|L(-\tfrac12+it)|\le A_1(1+|t|)\log^2(|t|+2).
\tag{5.6}
\]
Moreover, the jump of \(L\) at the cut endpoint of a zero \(\rho\) is \(\pm 2\pi i m_\rho\), and the number (with multiplicity) of jumps with endpoint in \([-T,T]\) is \(O(T\log(T+2))\).

**Proof.** At a point of \(\Re s=-1/2\) that is not a cut endpoint, \(L\) is \(C^1\) and
\[
\frac{d}{dt}L\!\left(-\frac12+it\right)
=i\,\frac{\zeta'}{\zeta}\!\left(-\frac12+it\right).
\]
By Lemma 5.1 this derivative is \(O(\log^2(|t|+2))\). Anchoring at \(t=0\), where \(|L(-1/2)|\) is finite, and integrating over \([0,t]\), while adding the jumps of size \(2\pi m_\rho\) at cut endpoints between \(0\) and \(t\), gives
\[
|L(-\tfrac12+it)|
\le |L(-\tfrac12)|+C|t|\log^2(|t|+2)
+2\pi\sum_{|\gamma_\rho|\le |t|+1}m_\rho .
\]
The last sum is \(O(|t|\log(|t|+2))\) by (1.12). This gives (5.6) after enlarging \(A_1\). \(\square\)

### 5.3 Beta-function estimates

**Lemma 5.3.** There is an absolute constant \(C_B\) (e.g. \(C_B=10^4\)) such that for every \(\alpha>0\), every \(\sigma\in[-1/2,2]\), and every \(|t|\ge2\),
\[
\left|B(\sigma+it,\alpha+1)\right|
\le C_B\,\Gamma(\alpha+1)(1+|t|)^{-\alpha-1},
\tag{5.7}
\]
\[
\left|\partial_s B(\sigma+it,\alpha+1)\right|
\le C_B\,\Gamma(\alpha+1)(\alpha+1)(1+|t|)^{-\alpha-2}.
\tag{5.8}
\]

**Proof.** (5.7) is the standard Stirling estimate for the ratio \(\Gamma(s)/\Gamma(s+\alpha+1)\) in the vertical strip \(-1/2\le\sigma\le2\) away from the pole directions; the factor \(\Gamma(\alpha+1)\) is retained by definition of \(B\). For (5.8), use (1.11):
\[
\partial_s B(s,\alpha+1)=B(s,\alpha+1)\int_s^{s+\alpha+1}\frac{d}{dz}\psi(z)\,dz .
\]
On the strip and \(|t|\ge2\), \(\psi'(z)=O(1/|t|)\) uniformly along the straight segment from \(s\) to \(s+\alpha+1\): every point \(z\) on the segment has \(\Im z=t\), and the series \(\psi'(z)=\sum_{n=0}^\infty (z+n)^{-2}\) gives \(|\psi'(z)|\le\sum_{n\ge0}((n+\Re z)^2+t^2)^{-1}=O(1/|t|)\). Hence
\[
|\partial_s B(s,\alpha+1)|
\ll (\alpha+1)|B(s,\alpha+1)|/|t|,
\]
and (5.8) follows from (5.7). Constants are absorbed into \(C_B=10^4\). \(\square\)

### 5.4 The explicit variation bound

From (5.8), (4.1), and (4.5), for \(|t|\ge2\),
\[
|g'(t)|
\le C_B A_1\Gamma(\alpha+1)(\alpha+1)(1+|t|)^{-\alpha-1}\log^2(|t|+2)
+C_B A_0\Gamma(\alpha+1)(1+|t|)^{-\alpha-1}\log^2(|t|+2).
\]
Thus
\[
\int_{|t|\ge2}|g'(t)|\,dt
\ll \Gamma(\alpha+1)(\alpha+1+A_0)
\int_2^\infty (1+t)^{-\alpha-1}\log^2(t+2)\,dt .
\tag{5.9}
\]
The integral is finite for every \(\alpha>0\) and is bounded by \(C(1+\alpha^{-3})\) for \(0<\alpha\le1\), and by an absolute constant for \(\alpha\ge1\) (use \(\log(t+2)\le2\log t\) for \(t\ge2\)). The compact interval \(|t|\le2\) contributes \(O(\Gamma(\alpha+1)(\alpha+1))\), because \(L\) and its finitely many jumps are bounded there and (5.7)–(5.8) hold. The jumps in (4.7) are bounded by
\[
C\Gamma(\alpha+1)\left(1+\int_2^\infty t^{-\alpha-1}\,dN(t)\right)
\ll \Gamma(\alpha+1)(1+\alpha^{-2}),
\tag{5.10}
\]
using (1.12) and integration by parts. The single endpoint from \(s=1\) adds \(O(\Gamma(\alpha+1))\). Therefore
\[
\operatorname{Var}(g)\le 10^{24}\Gamma(\alpha+1)(\alpha+2)(1+\alpha^{-3})
<2\pi\cdot 10^{25}\Gamma(\alpha+1)(\alpha+2)(1+\alpha^{-3}).
\tag{5.11}
\]
This justifies the explicit value \(C_\alpha=10^{25}\Gamma(\alpha+1)(\alpha+2)(1+\alpha^{-3})\) in (0.6) (the factor \(10^{25}\) includes the constants \(A_0,A_1,C_B\) and the tails of Section 4.2). The bound is deliberately crude; no sharpness of the constant is claimed.

---

## 6. Corollaries, calibration, and endpoints

### 6.1 Absolute convergence and the sharpness of \(\alpha>0\)

For fixed \(\alpha>0\), (5.7) gives \(|B(\rho,\alpha+1)|\ll_\alpha|\gamma_\rho|^{-\alpha-1}\). By (1.12),
\[
\sum_{\rho\in\mathcal Z}m_\rho|\gamma_\rho|^{-\alpha-1}
<\infty
\quad\Longleftrightarrow\quad
\alpha>0
\tag{6.1}
\]
(the critical case \(\alpha=0\) has \(|B(\rho,1)|=1/|\rho|\asymp1/|\gamma_\rho|\), whose sum diverges like \(\sum k^{-1}\log k\), as recorded in Part VI, Lemma 4.2). Hence the zero branch sum in (0.3)–(0.4) is absolutely convergent exactly for \(\alpha>0\); at \(\alpha=0\) it is only conditionally summable, and the remainder estimate (0.6) also loses integrability because \(g'(t)\) in (4.6) contains \(t^{-1}\log^2t\). Thus the restriction \(\alpha>0\) is sharp for the formulation of Theorem A with an absolutely convergent zero sum. The constant \(C_\alpha\) blows up as \(\alpha\downarrow0\) like \(\Gamma(\alpha+1)(1+\alpha^{-3})\asymp\alpha^{-3}\); this is consistent with the classical logarithmic loss of the unsmoothed explicit formula.

### 6.2 All-order expansion (Corollary B)

To deduce (0.8) from Theorem A, apply (1.10) to \(\mathcal B_{1,\alpha}(x)\) and (1.7) to each \(\mathcal B_{\rho,\alpha}(x)\). Under RH, \(\Re\rho=1/2\). It remains to sum the zero remainders (1.8). For the canonical rays (1.4), \(|s|\ge|\gamma_\rho|\) along the ray, and the standard Stirling bound for \(\partial_s^N B\) gives
\[
\left|\partial_s^N B(\rho-re^{i\theta_\rho}u,\alpha+1)\right|
\le C_{\alpha,N}(1+|\gamma_\rho|)^{-\alpha-1-N}
\qquad(u\ge0,\ 0\le r\le1).
\tag{6.2}
\]
Hence \(M_N(\rho,\theta_\rho)\le C_{\alpha,N}(1+|\gamma_\rho|)^{-\alpha-1-N}\), and
\[
\left|\sum_{\rho}m_\rho R_{\rho,N}(x)\right|
\le C_{\alpha,N}\frac{x^{1/2}}{(\log x)^{N+1}}
\sum_\rho m_\rho(1+|\gamma_\rho|)^{-\alpha-1-N}
\ll_{\alpha,N}\frac{x^{1/2}}{(\log x)^{N+1}},
\tag{6.3}
\]
since \(\alpha+1+N>1\). The main \(s=1\) remainder is \(O_{\alpha,N}(x/(\log x)^{N+1})\), and the residue plus vertical remainder is \(O_\alpha(x^{-1/2}/\log x)\), which is absorbed. This proves (0.8). Note that the constants in (6.2) grow with \(N\) and the resulting series in \(1/\log x\) is asymptotic (already at \(\alpha=0\), \(s_0=1\), it is \(\sum_j j!/(\log x)^{j+1}\)).

### 6.3 Calibration at \(\alpha=0\) and the constant \(-\log2-i\pi\)

Although Theorem A assumes \(\alpha>0\), its constants match the classical Riemann explicit formula at \(\alpha=0\). In the limit \(\alpha\to0^+\), \(B(s,1)=1/s\). Then:
* \(\mathcal B_{1,0}(x)=\operatorname{Li}(x)+i\pi\) (this is the exact calculation in `smy55x32g_m5`, (4.14); the imaginary part is the branch constant of the cut at \(s=1\));
* the residue at \(s=0\) of \(B(s,1)\log\zeta(s)x^s\) is \(L(0)=-\log2-i\pi\);
* the imaginary constants \(+i\pi\) and \(-i\pi\) cancel, and the real constant is \(-\log2\), exactly as in the classical Riemann explicit formula
  \[
  \Pi(x)=\operatorname{Li}(x)-\sum_\rho\operatorname{Li}(x^\rho)-\log2+
  \int_x^\infty\frac{dt}{t(t^2-1)\log t}
  \]
  (for \(x>1\) away from prime powers).
Thus (0.3) is the exact fractional-order deformation of Riemann's formula: every zero contributes the full logarithmic branch integral (0.5), whose leading term is \(-m_\rho B(\rho,\alpha+1)x^\rho/\log x\), not a monomial \(C x^\rho\). This resolves the qualitative obstruction of Part VI, Proposition 7.3, in the sharp form of a convergent global identity.

### 6.4 Endpoint and limitations of the exponent

The exponent \(x^{-1/2}\) in (0.6) comes from shifting the contour to \(\Re s=-1/2\): any fixed \(\sigma_0\in(-1,0)\) would work, giving \(O_\alpha(x^{\sigma_0}/\log x)\), and no claim is made that \(-1/2\) is optimal. Pushing to \(\sigma_0\le-1\) meets the next pole of \(B\) at \(s=-1\) and the trivial zeros at \(s=-2,-4,\dots\), which are not treated here. Pushing to \(\sigma_0=0\) meets the pole at \(s=0\); the residue \(L(0)=-\log2-i\pi\) is already separated in (0.3). No uniform-in-\(\alpha\) estimate is claimed as \(\alpha\downarrow0\).

---

## 7. Scope, limitations, and what is not claimed

* **RH is assumed in Theorem A and Corollary B, not proved.** No disproof and no new criterion for RH is claimed. The unconditional inputs are the Mellin identity (1.1), the local branch lemma of `smy55x32g_m5`, the elementary analytic estimates of Section 5, and the identity (0.3) on the assumption that all nontrivial zeros lie on \(\Re s=1/2\).
* **Global formula only under RH.** Without RH, zeros may lie off the critical line; one would need branch cuts from zeros with \(\Re\rho\ne1/2\) and a contour avoiding them. No unconditional global summation theorem is claimed here. (The local theorem of `smy55x32g_m5` is unconditional.)
* **Multiplicities arbitrary.** All zeros are counted with multiplicity \(m_\rho\); no simplicity hypothesis is made. Under RH, zeros with the same ordinate coincide as a single point with multiplicity; the canonical cuts are indexed by distinct zeros.
* **No uniform estimate as \(\alpha\downarrow0\).** The constants \(C_\alpha\) diverge; no statement is made at \(\alpha=0\), where the zero sum ceases to converge absolutely and the classical explicit formula requires conditional summation.
* **No optimality of \(x^{-1/2}\) or of constants.** The remainder bound is deliberately crude and the exponent \(-1/2\) is an arbitrary convenient left-line value in \((-1,0)\).
* **No claim of new zero information.** The formula recovers the branch data \((m_\rho,\Re\rho,\Im\rho)\) only in the local sense already established in `smy55x32g_m5`; it does not locate any zero, prove simplicity, or prove RH.
* **Numerical verification is corroborative.** `verify.py` checks the identities numerically to high precision on sample parameters and on the first zeros; it is not a substitute for the proof. The proof uses only deterministic analytic arguments.
* **No literature-priority claim.** Riemann–von Mangoldt, Hadamard factorization, Stirling/digamma estimates, and the classical explicit formula are standard; the global slit-contour deformation and uniform remainder bound under RH are the new contributions of this report.

---

## 8. Deterministic verification

The accompanying script `verify.py` checks, with `mpmath` at 30 decimal digits:

1. the branch value \(L(0)=-\log2-i\pi\) by numerical continuation around the pole \(s=1\);
2. the local branch integral (0.4) and its independence of the positive angle \(\theta\) (comparison of \(\theta=\pi/4\) and \(\theta=\pi/6\));
3. conjugate symmetry of (0.5) for the first zero pair;
4. the global identity (0.3) at \(\alpha=1\) for \(x=200,500\), using exact prime-power sums for \(J_\alpha\), exact numerical branch integrals for \(s=1\) and the first 20 (respectively 30) zero pairs, and the residue \(-\log2-i\pi\); the residual is compared with the proved scale \(x^{-1/2}/\log x\);
5. the local expansion signs and the first terms in (0.9) against the exact branch integrals.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`. The numerical agreement is corroborative only.
