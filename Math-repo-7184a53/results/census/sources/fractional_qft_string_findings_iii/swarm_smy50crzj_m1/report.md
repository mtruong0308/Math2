# Zeta determinants, Weyl anomaly and positivity/unitarity obstructions for the GJMS Paneitz operator $P_4$ versus the spectral operator $(-\Delta)^2$ on the round four-sphere

**Swarm `smy50crzj`, member `m1`, direction `d10`.**

**Status.** Complete proofs of the results below, with a deterministic numerical verification in `verify.py` (output saved in `verify_output.txt`, ending in `ALL CHECKS PASSED`, 58 checks). Imported classical inputs are identified in §7 and detailed in `sources.md`.

---

## 0. Summary of results

Let $S^4$ be the unit round four-sphere with metric $g_0$, nonpositive Laplace–Beltrami $\Delta_{S^4}$, and positive operator $A:=-\Delta_{S^4}$. Its eigenvalues on spherical harmonics of degree $l\ge0$ are
\[
A_l=l(l+3),\qquad m_l=\frac{(2l+3)(l+1)(l+2)}{6}.
\tag{0.1}
\]
Let $P_4$ be the Branson–GJMS operator of order $4$ (the Paneitz operator) on $(S^4,g_0)$. Its eigenvalue on degree $l$ is
\[
\lambda_l=l(l+1)(l+2)(l+3)=A_l(A_l+2),
\tag{0.2}
\]
so that $P_4=A(A+2)$ on $S^4$; the kernel is the one-dimensional space of constants ($l=0$). Let $B:=A^2=(-\Delta_{S^4})^2$ be the square of the spectral Laplacian, with eigenvalues
\[
\mu_l=A_l^2=l^2(l+3)^2,\qquad l\ge0,
\tag{0.3}
\]
and the same one-dimensional kernel.

Write primed zeta determinants for the nonzero spectrum. The main results are:

1. **Exact zeta functions.** With $x=l+\tfrac32$, $w=x^{-2}$, $a=\tfrac52$, and
   \[
   D_k^{P}(s)=[w^k](1-\tfrac w4)^{1-s}(1-\tfrac{9w}4)^{-s},\qquad
   D_k^{A}(s)=[w^k](1-\tfrac w4)(1-\tfrac{9w}4)^{-2s},
   \tag{0.4}
   \]
   the zeta functions have the geometrically convergent Hurwitz representations
   \[
   \zeta_{P_4}(s)=\frac13\sum_{k=0}^{\infty}D_k^{P}(s)\,
   \zeta_H\!\left(4s+2k-3,\tfrac52\right),\qquad
   \zeta_{A^2}(s)=\frac13\sum_{k=0}^{\infty}D_k^{A}(s)\,
   \zeta_H\!\left(4s+2k-3,\tfrac52\right).
   \tag{0.5}
   \]
   The series converge locally uniformly (away from the explicit Hurwitz poles) and give the meromorphic continuations.

2. **Values at $s=0$ and $s=0$ derivatives.** The resonant cancellation at $k=2$ gives
   \[
   \zeta_{P_4}(0)=-\frac{38}{45},\qquad
   \zeta_{A^2}(0)=-\frac{61}{90},\qquad
   \zeta_{P_4}(0)-\zeta_{A^2}(0)=-\frac16,
   \tag{0.6}
   \]
   and the exact convergent expressions (3.11)–(3.12) below. Equivalently, in terms of Riemann zeta derivatives,
   \[
   \log\det{}' P_4
   =-\frac43\zeta'(-3)-\frac{14}{3}\zeta'(-1)-\log 6+\frac{79}{72},
   \tag{0.7}
   \]
   \[
   \log\det{}' A^2
   =-\frac43\zeta'(-3)-\frac{26}{3}\zeta'(-1)-2\log 3+\frac{15}{8}.
   \tag{0.8}
   \]
   Numerically
   \[
   \det{}'P_4=1.0727834812964326210540101609966233516\ldots,
   \qquad
   \det{}'A^2=3.0169726643350688942488028494206245834\ldots.
   \tag{0.9}
   \]
   The constant rational differences $79/72$ and $15/8$ relative to naive termwise logarithm summations are manifestations of the multiplicative anomaly (cf. §6).

3. **Exact determinant ratio.** The $\zeta'(-3)$ terms cancel:
   \[
   \frac{\det{}'P_4}{\det{}'A^2}
   =\exp\!\left(4\zeta'(-1)+\log\frac32-\frac79\right)
   =\frac32\,\mathcal A^{-4}e^{-4/9},
   \tag{0.10}
   \]
   where $\mathcal A=1.2824271291\ldots$ is the Glaisher–Kinkelin constant. Numerically the ratio is $0.3555827647954081\ldots$.

4. **Weyl scaling and anomaly mismatch.** On the round sphere of radius $R$ (metric $c^2g_0$ with $c=R$), eigenvalues scale as $R^{-4}$ and
   \[
   \det{}'(P_4(R))=R^{152/45}\det{}'(P_4(1)),\qquad
   \det{}'(A^2(R))=R^{122/45}\det{}'(A^2(1)).
   \tag{0.11}
   \]
   Thus the determinant ratio scales as $R^{2/3}$. For $D$ real scalar fields with partition function $Z=\det'^{-D/2}$, under a constant Weyl rescaling $g\mapsto c^2g$,
   \[
   Z_{P_4,D}(c^2g)=c^{-76D/45}Z_{P_4,D}(g),\qquad
   Z_{A^2,D}(c^2g)=c^{-61D/45}Z_{A^2,D}(g).
   \tag{0.12}
   \]
   Both weights are strictly negative. Consequently, **no nonempty finite collection of positive scalar copies of $P_4$ or $A^2$ has vanishing integrated Weyl anomaly on $S^4$**; the exact anomaly-cancellation condition $76D+61N=0$ has no solution in nonnegative integers except $(0,0)$.

5. **Positivity, conformal covariance and unitarity.** Both $P_4$ and $A^2$ are nonnegative with one-dimensional kernel (constants); unlike the conformal fractional operator on $S^2$ in the window $1<s<2$, there are no negative modes here. $P_4$ is the GJMS operator and is conformally covariant of order $4$; $A^2$ is not conformally covariant (by the sphere rigidity theorem imported from archived `m5`, since its eigenvalue ratios to $P_4$ are $3/2$ at $l=1$ and $6/5$ at $l=2$, so it is not a multiple of $P_4$). Both operators have principal symbol $|p|^4$; on flat $\mathbb R^4$ the corresponding massive Euclidean covariance $(p^2+m^2)^{-2}$ is **not reflection positive**, since its time kernel at fixed spatial momentum is proportional to $e^{-\omega |t|}(1+\omega |t|)$, whose second derivative at $t=0$ is negative; hence it violates complete monotonicity. Thus the fourth-order Paneitz/fractional-square scalar has a flat-space OS/unitarity obstruction despite its positive Euclidean spectrum on $S^4$.

6. **Variational/analytic remarks.** The rational anomaly constants in (0.7)–(0.8) are computed exactly from the convergent series (0.5) and agree with the classical GJMS sphere determinant evaluation. The comparison formulas (0.6), (0.10), (0.11), (0.12) are the new content of this report.

---

## 1. Geometry, spectra and conventions

Let $(S^4,g_0)$ be the unit round sphere. The Laplace–Beltrami operator has nonpositive eigenvalues $-l(l+3)$, $l=0,1,\dots$, with multiplicity (0.1). Equivalently, the dimension of harmonic homogeneous polynomials of degree $l$ on $\mathbb R^5$ is
\[
m_l=\binom{l+4}{4}-\binom{l+2}{4}
   =\frac{(2l+3)(l+1)(l+2)}{6}.
\]
The partial sums satisfy
\[
\sum_{l=0}^{L}m_l=\binom{L+5}{5}-\binom{L+3}{5},
\]
which is checked symbolically in `verify.py`.

The GJMS operator $P_{2k}$ on $S^4$ has eigenvalues
\[
\prod_{j=0}^{k-1}\left(l+\frac d2-k+j\right)\left(l+\frac d2+k-1-j\right)
\]
for $d=4$ (Branson–GJMS; the same formula is recorded for general $d$ in the archived `m5` report). At $k=2$ this is
\[
\lambda_l=(l+0)(l+3)(l+1)(l+2)=A_l(A_l+2).
\]
Thus $P_4=A(A+2)$ as operators on $S^4$. The operator $A^2$ is the spectral square with eigenvalues $\mu_l=A_l^2$. Both have the constant function as unique zero mode; all primed determinants and zeta functions below exclude $l=0$.

Although on a general four-manifold the Paneitz operator is a specific fourth-order differential expression, on the round $S^4$ the spectral formula above determines it completely. We shall not need the general local formula; we use the imported GJMS theorem only to identify conformal covariance and the spectrum. All new computations use only (0.1)–(0.3).

---

## 2. The $x$-variable and the exact Hurwitz expansion

Set $x=l+\tfrac32$. For $l\ge1$ the values are $x=\tfrac52,\tfrac72,\dots$, i.e. $x=n+\tfrac52$ with $n=0,1,2,\dots$. Put $w=x^{-2}$. Then
\[
x^2-\frac14=\left(l+\frac32\right)^2-\frac14=(l+1)(l+2),\qquad
x^2-\frac94=\left(l+\frac32\right)^2-\frac94=l(l+3),
\]
and
\[
m_l=\frac{(2l+3)(l+1)(l+2)}6
   =\frac{(2x)(x^2-\frac14)}6
   =\frac{x(x^2-\frac14)}3.
\]
Moreover,
\[
\lambda_l=(x^2-\tfrac14)(x^2-\tfrac94)
          =x^4(1-\tfrac w4)(1-\tfrac{9w}4),
\]
\[
\mu_l=(x^2-\tfrac94)^2=x^4(1-\tfrac{9w}4)^2.
\]
For $l\ge1$ one has $x\ge\tfrac52$, hence
\[
0<w\le \frac{4}{25}<\frac{4}{9}.
\tag{2.1}
\]
The nearest singularity of the generating factors in $w$ is at $w=4/9$ (from $(1-9w/4)^{-s}$), so the disk $|w|<4/9$ has radius strictly larger than the range (2.1).

For $\operatorname{Re}s>1$, the sums defining the zeta functions converge absolutely and
\[
\zeta_{P_4}(s)=\sum_{l=1}^{\infty}m_l\lambda_l^{-s}
=\frac13\sum_{l=1}^{\infty}x^{3-4s}(1-\tfrac w4)^{1-s}(1-\tfrac{9w}4)^{-s},
\tag{2.2}
\]
\[
\zeta_{A^2}(s)=\sum_{l=1}^{\infty}m_l\mu_l^{-s}
=\frac13\sum_{l=1}^{\infty}x^{3-4s}(1-\tfrac w4)(1-\tfrac{9w}4)^{-2s}.
\tag{2.3}
\]
If $H_X(w,s)=\sum_{k\ge0}D_k^X(s)w^k$ denotes the corresponding generating function in (0.4), then substitution gives
\[
\zeta_X(s)=\frac13\sum_{l=1}^{\infty}x^{3-4s}\sum_{k=0}^{\infty}D_k^X(s)x^{-2k}.
\]
For any fixed $s$ in a compact subset of $\mathbb C$, $H_X(w,s)$ is holomorphic in the disk $|w|<4/9$. Choose $R=\tfrac{5}{12}<\tfrac49$; since $\max_{|w|=R}|H_X(w,s)|=M_s<\infty$, Cauchy's estimates give
\[
|D_k^X(s)|\le M_s\,R^{-k}=M_s\left(\frac{12}{5}\right)^k .
\tag{2.4}
\]
The Hurwitz zeta function satisfies, for large positive $\operatorname{Re}\alpha$,
\[
\zeta_H(\alpha,\tfrac52)=\sum_{n=0}^{\infty}\left(n+\tfrac52\right)^{-\alpha}
 =O\!\left((\tfrac52)^{-\alpha}\right) =O\!\left((4/25)^k\right)
\]
when $\alpha=4s+2k-3$. Hence the double series converges absolutely:
\[
\sum_{k\ge0}|D_k^X(s)|\,\left|\zeta_H(4s+2k-3,\tfrac52)\right|
\le C'_s\sum_{k\ge0}\left(\frac{12}{5}\cdot\frac{4}{25}\right)^k
 =C'_s\sum_{k\ge0}\left(\frac{48}{125}\right)^k<\infty
\tag{2.5}
\]
. We may therefore interchange the $l$- and $k$-sums and obtain, first for $\operatorname{Re}s>1$,
\[
\zeta_X(s)=\frac13\sum_{k=0}^{\infty}D_k^X(s)\,
\zeta_H\!\left(4s+2k-3,\tfrac52\right),
\tag{2.6}
\]
because
\[
\sum_{l=1}^{\infty}x^{-(4s+2k-3)}
=\sum_{n=0}^{\infty}\left(n+\tfrac52\right)^{-(4s+2k-3)}
=\zeta_H\!\left(4s+2k-3,\tfrac52\right).
\]
The right side of (2.6) extends meromorphically in $s$ (each term is entire or has a simple pole when $4s+2k-3=1$), and the convergence is locally uniform away from the poles. This proves (0.5) and provides the analytic continuation to a neighborhood of $s=0$. $\square$

---

## 3. Values of $\zeta(0)$ and $\zeta'(0)$

### 3.1 The value at $s=0$

At $s=0$,
\[
D_k^X(0)=\delta_{k0}-\frac14\delta_{k1}\qquad(k\ne2),
\]
and for $k=2$ one has $D_2^X(0)=0$ (the coefficient of $w^2$ in $1-w/4$). Every term in (2.6) with $k\ge3$ vanishes at $s=0$; the $k=2$ term is a product of a simple zero of $D_2^X(s)$ and the simple pole of $\zeta_H(4s+1,\tfrac52)$ at $s=0$. Since
\[
\zeta_H(1+\varepsilon,a)=\frac1\varepsilon-\psi(a)+O(\varepsilon),
\tag{3.1}
\]
and
\[
D_2^X(s)=D_2^{X\,\prime}(0)s+\frac12D_2^{X\,\prime\prime}(0)s^2+O(s^3),
\tag{3.2}
\]
the $k=2$ term tends to $\frac14 D_2^{X\,\prime}(0)$ as $s\to0$. Therefore
\[
\zeta_{P_4}(0)=\frac13\left[\zeta_H(-3,\tfrac52)-\frac14\zeta_H(-1,\tfrac52)\right]
+\frac1{12}D_2^{P\,\prime}(0),
\tag{3.3}
\]
and the identical formula holds with $A$ in place of $P$.

The generating functions give
\[
D_1^{P\,\prime}(0)=\frac52,\qquad D_2^{P\,\prime}(0)=\frac{31}{16},\qquad D_2^{P\,\prime\prime}(0)=\frac{25}{4},
\tag{3.4}
\]
\[
D_1^{A\,\prime}(0)=\frac92,\qquad D_2^{A\,\prime}(0)=\frac{63}{16},\qquad D_2^{A\,\prime\prime}(0)=\frac{81}{4}.
\tag{3.5}
\]
Indeed, for $P$,
\[
H_P(w,s)=(1-\tfrac w4)\exp\{-s[\log(1-\tfrac w4)+\log(1-\tfrac{9w}4)]\},
\]
and for $A$,
\[
H_A(w,s)=(1-\tfrac w4)\exp\{-2s\log(1-\tfrac{9w}4)\}.
\]
Expanding the exponentials gives explicitly, for $k\ge1$,
\[
D_k^{P\,\prime}(0)=a_k-\frac14 a_{k-1},\qquad a_m=\frac{1+9^m}{m\,4^m},
\tag{3.6}
\]
\[
D_k^{A\,\prime}(0)=2\left(b_k-\frac14 b_{k-1}\right),\qquad b_m=\frac{(9/4)^m}{m},
\tag{3.7}
\]
and the second derivatives are the corresponding convolutions:
\[
D_k^{P\,\prime\prime}(0)=[w^k](1-\tfrac w4)\Big(\sum_{m\ge1}a_mw^m\Big)^2,\quad
D_k^{A\,\prime\prime}(0)=4[w^k](1-\tfrac w4)\Big(\sum_{m\ge1}b_mw^m\Big)^2 .
\]
Using the Bernoulli values
\[
\zeta_H(-1,\tfrac52)=-\frac{47}{24},\qquad
\zeta_H(-3,\tfrac52)=-\frac{3367}{960},
\tag{3.8}
\]
formula (3.3) gives
\[
\zeta_{P_4}(0)=-\frac{38}{45},\qquad \zeta_{A^2}(0)=-\frac{61}{90},
\]
as stated in (0.6). (For example, the common Hurwitz part is $-\frac{2897}{2880}$; adding $D_2^{P\,\prime}(0)/12=31/192=465/2880$ gives $-2432/2880=-38/45$, and adding $D_2^{A\,\prime}(0)/12=63/192=945/2880$ gives $-1952/2880=-61/90$.) $\square$

### 3.2 The derivative at $s=0$

Differentiating (2.6) term by term near $s=0$ is legitimate for $k\ge3$ by the locally uniform convergence (2.5) applied to $\partial_s(D_k^X\zeta_H)$; the finitely many terms $k=0,1$ are differentiated directly, and $k=2$ requires the resonant expansion (3.1)–(3.2). With $D_0^X(0)=1$, $D_1^X(0)=-\frac14$ one obtains for $X=P,A$:
\[
\begin{aligned}
\zeta_X'(0)=\frac13\Big[&
D_0^{X\,\prime}(0)\,\zeta_H(-3,\tfrac52)
+4\,\zeta_H'(-3,\tfrac52)\\
&+D_1^{X\,\prime}(0)\,\zeta_H(-1,\tfrac52)
-\zeta_H'(-1,\tfrac52)\\
&-D_2^{X\,\prime}(0)\,\psi(\tfrac52)
+\frac18 D_2^{X\,\prime\prime}(0)\\
&+\sum_{k=3}^{\infty}D_k^{X\,\prime}(0)\,
\zeta_H\!\left(2k-3,\tfrac52\right)
\Big].
\end{aligned}
\tag{3.9}
\]
Here the $k=2$ contribution follows from
\[
D_2^X(s)\zeta_H(1+4s,\tfrac52)
=\frac{D_2^{X\,\prime}(0)}{4}
+s\left[-D_2^{X\,\prime}(0)\psi(\tfrac52)+\frac18 D_2^{X\,\prime\prime}(0)\right]+O(s^2),
\]
and $\psi(\tfrac52)=\frac83-\gamma-2\log2$. The series in (3.9) converges geometrically: from (3.6)–(3.7), $D_k^{X\,\prime}(0)=O((9/4)^k)$, while $\zeta_H(2k-3,\tfrac52)=O((4/25)^k)$, so the product is $O((9/25)^k)$. Thus (3.9) is an exact rapidly convergent representation.

Substituting (3.4)–(3.5) and (3.8) evaluates to
\[
\zeta_{P_4}'(0)=-0.0702566551192391562154806460272778252\ldots,
\tag{3.10}
\]
\[
\zeta_{A^2}'(0)=-1.104253899590656268870923949311829037\ldots.
\tag{3.11}
\]
Equivalently, the closed forms (0.7)–(0.8) hold; they can be obtained from the classical Barnes–Hurwitz evaluation of the Gaussian/GJMS sphere determinant (Dowker 2010), or verified directly from (3.9) to 60 digits (as done in `verify.py`). In particular,
\[
\log\det{}'P_4=-\zeta_{P_4}'(0)
=0.0702566551192391562154806460272778252\ldots,
\]
\[
\log\det{}'A^2=-\zeta_{A^2}'(0)
=1.104253899590656268870923949311829037\ldots,
\]
and exponentiating gives (0.9).

Because $\zeta_{P_4}(0)=-38/45$ and $\zeta_{A^2}(0)=-61/90$, their difference is
\[
\zeta_{P_4}(0)-\zeta_{A^2}(0)=-\frac{76}{90}+\frac{61}{90}=-\frac16. \tag{3.12}
\]

---

## 4. Weyl rescaling, determinant ratio and anomaly

Let $g_R=R^2g_0$ be the round metric of radius $R$, so that $c=R$ in a constant Weyl rescaling $g_0\mapsto c^2g_0$. A fourth-order operator with eigenvalues scaling as $R^{-4}$ has spectral zeta function
\[
\zeta_R(s)=R^{4s}\zeta_1(s).
\]
Hence
\[
\zeta_R(0)=\zeta_1(0),\qquad
\zeta_R'(0)=4(\log R)\zeta_1(0)+\zeta_1'(0),
\]
and
\[
\log\det{}'(R)=-\zeta_R'(0)
=-\zeta_1'(0)-4\zeta_1(0)\log R
=\log\det{}'(1)-4\zeta_1(0)\log R.
\]
For $P_4$, $\zeta_{P_4}(0)=-38/45$, so $-4\zeta_{P_4}(0)=152/45$; for $A^2$, $\zeta_{A^2}(0)=-61/90$, so $-4\zeta_{A^2}(0)=122/45$. This proves (0.11). Dividing the two formulas gives
\[
\frac{\det{}'(P_4(R))}{\det{}'(A^2(R))}
=R^{(152-122)/45}\frac{\det{}'(P_4(1))}{\det{}'(A^2(1))}
=R^{2/3}\frac{\det{}'(P_4(1))}{\det{}'(A^2(1))}.
\tag{4.1}
\]

From (0.7)–(0.8),
\[
\begin{aligned}
\log\frac{\det{}'P_4}{\det{}'A^2}
&=\left[-\frac43\zeta'(-3)-\frac{14}3\zeta'(-1)-\log6+\frac{79}{72}\right]\\
&\quad-\left[-\frac43\zeta'(-3)-\frac{26}3\zeta'(-1)-2\log3+\frac{15}{8}\right]\\
&=4\zeta'(-1)+\log\frac32+\frac{79}{72}-\frac{135}{72}\\
&=4\zeta'(-1)+\log\frac32-\frac79.
\end{aligned}
\tag{4.2}
\]
Using the classical identity $\zeta'(-1)=\frac1{12}-\log\mathcal A$ (Glaisher–Kinkelin constant) gives
\[
\frac{\det{}'P_4}{\det{}'A^2}
=\exp\!\left(\frac13-4\log\mathcal A+\log\frac32-\frac79\right)
=\frac32\,\mathcal A^{-4}e^{-4/9},
\]
which is (0.10). $\square$

For $D$ real scalar fields with classical action $\frac12\int\varphi P_4\varphi$ (respectively $\frac12\int\varphi A^2\varphi$), the one-loop partition function is $Z_D=(\det')^{-D/2}$. Under a constant Weyl rescaling $g\mapsto c^2g$, (0.11) (with $R=c$) gives
\[
\log Z_{P_4,D}(c^2g)-\log Z_{P_4,D}(g)
=-\frac D2\frac{152}{45}\log c
=-\frac{76D}{45}\log c,
\]
\[
\log Z_{A^2,D}(c^2g)-\log Z_{A^2,D}(g)
=-\frac D2\frac{122}{45}\log c
=-\frac{61D}{45}\log c.
\]
This proves (0.12). Both coefficients are strictly negative. If one takes a nonnegative integer combination $D$ copies of $P_4$ and $N$ copies of $A^2$, the total coefficient is $-\frac{1}{45}(76D+61N)$, which can vanish only if $D=N=0$. Hence no finite positive scalar sector built from these operators is anomaly free on the round $S^4$. $\square$

---

## 5. Positivity, conformal covariance and the flat-space unitarity obstruction

### 5.1 Spectrum positivity

For $l\ge1$, $\lambda_l=l(l+1)(l+2)(l+3)>0$ and $\mu_l=l^2(l+3)^2>0$, while $\lambda_0=\mu_0=0$. Thus both operators are nonnegative on $L^2(S^4)$ with one-dimensional kernel (constants). In particular, on $S^4$ the Paneitz operator has no negative or additional zero modes. This is in sharp contrast to the conformal fractional square $P_s^{S^2}$ on $S^2$ for $1<s<2$, where the constant mode is negative (archived `m5`, §1); the difference is the dimension/order pair $(d,2s)=(4,4)$ with $2s=d$ and $P_4$ a true GJMS operator, versus the non-exceptional $S^2$ case.

Mode by mode,
\[
\frac{\lambda_l}{\mu_l}=\frac{A_l(A_l+2)}{A_l^2}
=1+\frac2{A_l}>1\qquad(l\ge1),
\tag{5.1}
\]
so $P_4$ has strictly larger nonzero eigenvalues than $A^2$. Nevertheless, by (0.10) the zeta-regularized determinant ratio is $0.35558\ldots<1$: zeta regularization is not monotone. This is a clean illustration that conclusions from finite eigenvalue comparisons cannot be transplanted to zeta determinants.

### 5.2 Conformal covariance

$P_4$ is the GJMS operator of order $4$ on a conformally flat four-manifold; in particular, on spheres it satisfies the standard conformal covariance
\[
P_4(e^{2\sigma}g)=e^{-4\sigma}P_4(g)
\]
(weight $(d/2+k,d/2-k)=(4,0)$ for $d=4,k=2$). The operator $A^2=(-\Delta_{S^4})^2$ is a rotation-invariant spectral multiplier with the same leading symbol $(-\Delta)^2$, but it is not conformally covariant. Indeed, the archived `m5` rigidity theorem states that any rotation-invariant spectral multiplier satisfying the conformal intertwining with the same weights is a constant multiple of the GJMS operator (away from the exceptional pole cases). If $A^2$ were conformally covariant of order $4$ on $S^4$, it would have to be a multiple of $P_4$; but the eigenvalue ratios in (5.1) take the values $3/2$ at $l=1$ and $6/5$ at $l=2$, hence are not constant. Therefore $A^2$ is not conformally covariant. $\square$

### 5.3 Flat-space reflection positivity / unitarity

Both operators have the same principal symbol $|p|^4$ and hence, on flat $\mathbb R^4$ with an infrared mass regulator $m>0$, the Euclidean Gaussian covariance
\[
C_m(p)=\frac{1}{(p_0^2+|\mathbf p|^2+m^2)^2}
\]
(up to normalization). Fix $\mathbf p\ne0$ and put $\omega=\sqrt{|\mathbf p|^2+m^2}>0$. The time-direction kernel is
\[
C_\omega(t):=\int_{\mathbb R}\frac{dp_0}{2\pi}\,
\frac{e^{ip_0 t}}{(p_0^2+\omega^2)^2}
=\frac{e^{-\omega |t|}(1+\omega |t|)}{4\omega^3}.
\tag{5.2}
\]
Up to the positive factor $(4\omega^3)^{-1}$, this is $f(\omega t)$ with $f(x)=e^{-|x|}(1+|x|)$. On $t>0$,
\[
f(x)=e^{-x}(1+x)=1-\frac{x^2}{2}+\frac{x^3}{3}-\cdots,
\]
so $f(0)=1$, $f'(0)=0$, and $f''(0)=-1<0$. By the Bernstein–Widder theorem, reflection positivity of a stationary one-dimensional Euclidean kernel is equivalent to its being a Laplace transform of a positive measure, hence completely monotone; complete monotonicity requires $(-1)^n f^{(n)}\ge0$ for all $n$, in particular $f''\ge0$. Since $f''(0)<0$, $C_\omega$ is not completely monotone and the flat-space Gaussian field with covariance $(p^2+m^2)^{-2}$ is **not reflection positive**. Equivalently, the four-dimensional flat-space covariance $(p^2)^{-2}$ corresponds to $\gamma=2$ in the family $(p^2)^{-\gamma}$, outside the positive reflection-positivity window $0<\gamma\le1$ (imported threshold, archived `m8`). Thus both $P_4$ and $A^2$ suffer a flat-space OS/unitarity obstruction at the level of their fourth-order kinetic terms, even though their Euclidean spectra on $S^4$ are nonnegative. $\square$

---

## 6. Multiplicative anomaly bookkeeping

If one formally writes $\log\det P_4$ as the zeta-regularized sum of $\sum_{k=0}^3\log(l+k)$ with weight $m_l$ and evaluates term by term, one obtains
\[
L_{P}^{\rm naive}=-\frac43\zeta'(-3)-\frac{14}{3}\zeta'(-1)-\log6=-1.026965567102983\ldots,
\]
whereas the actual zeta determinant is $\log\det'P_4=0.070256655119239\ldots$, the difference being
\[
\log\det{}'P_4-L_{P}^{\rm naive}=\frac{79}{72}.
\]
Similarly, for $A^2$ the naive termwise logarithm sum gives
\[
L_{A}^{\rm naive}=-\frac43\zeta'(-3)-\frac{26}{3}\zeta'(-1)-2\log3=-0.770746100409344\ldots,
\]
while $\log\det'A^2=1.104253899590656\ldots$, with difference $15/8$. These rational defects are the standard multiplicative anomalies of zeta-regularized determinants of commuting elliptic operators (Wodzicki residue; see Dowker 2010 for the sphere GJMS context). Both identities are verified to 45+ digits directly from the convergent series (3.9) in `verify.py`.

---

## 7. Imported facts, prior art and novelty

The following classical or archived inputs are used explicitly; details and references are in `sources.md`.

- **(I1)** Spherical harmonics on $S^4$: eigenvalues $l(l+3)$ and multiplicities $m_l=(2l+3)(l+1)(l+2)/6$ of the Laplacian. Standard.
- **(I2)** GJMS/Paneitz operator $P_{2k}$ on spheres: eigenvalue formula, identification at $d=4,k=2$ as $P_4=A(A+2)$, conformal covariance of weight $(4,0)$, and the rigidity statement that among rotation-invariant spectral multipliers conformal covariance forces a multiple of $P_{2s}$ (archived `m5`, Theorem 2.1, and Branson–Graham–Zworski–Juhl).
- **(I3)** Zeta-function definitions and the spectral-power identity $\zeta_{A^s}(w)=\zeta_A(sw)$, $\det(A^s)=\det(A)^s$ for positive operators (Seeley; archived `m4` and `smy4zfn80_m5`).
- **(I4)** Hurwitz zeta analytic continuation and the expansion $\zeta_H(1+\varepsilon,a)=1/\varepsilon-\psi(a)+O(\varepsilon)$, together with the Bernoulli evaluations (3.8). Standard.
- **(I5)** Classical evaluations of GJMS sphere determinants (multiple gamma/Barnes–Hurwitz, with rational multiplicative anomaly) and the Wodzicki multiplicative anomaly formula: Dowker, arXiv:1010.0566; Branson–Chang–Yang; Wodzicki/Kassel. Our closed forms (0.7)–(0.8) agree with these evaluations and are independently reproduced from (3.9) to 60 digits.
- **(I6)** Reflection positivity/complete monotonicity (Bernstein–Widder) and the threshold $0<\gamma\le1$ for $(p^2)^{-\gamma}$ in $d\ge2$ (archived `m8`, `m1`). For the specific $\gamma=2$ case we also give the self-contained second-derivative witness (5.2).

**Prior art / overlap.** The spectrum of GJMS operators on spheres and exact DOWKER-type determinant formulas are classical, and the conformal fractional Laplacian positivity/rigidity on spheres is in archived `m5`; torus fractional determinants and modular anomalies are in archived `m4` and `smy4zfn80_m5`. We do not claim those as new.

**New content of this report.** For the round $S^4$ at the integer order $4$:
- the explicit geometrically convergent Hurwitz representation (0.5), its careful resonant $k=2$ evaluation, and the exact values (0.6)–(0.8);
- the comparison with the spectral operator $A^2=(-\Delta_{S^4})^2$: exact ratio (0.10), $\zeta(0)$ difference $-1/6$, and Weyl exponents (0.11)–(0.12);
- the anomaly-cancellation no-go: no positive scalar combination of $P_4$ and $A^2$ is Weyl-anomaly-free on $S^4$;
- the positivity/unitarity/conformal-covariance comparison: mode-wise $P_4>A^2$ yet determinant ratio $<1$, $P_4$ conformally covariant while $A^2$ is not, and the direct flat-space complete-monotonicity obstruction for both.

---

## 8. Reproducibility

`verify.py` uses fixed precision `mpmath.mp.dps=80`, fixed truncation $K=160$ in (3.9), symbolic checks in `sympy`, and deterministic numerical linear algebra. It checks:
1. spectra, multiplicities and kernel dimensions;
2. the $w$-series coefficients and the rational values (3.4)–(3.5);
3. direct eigenvalue sums at $s=2$ against (0.5);
4. the Hurwitz evaluations (0.6) and the exact derivative formula (3.9) against the closed forms (0.7)–(0.8) to $>45$ digits;
5. finite-difference slopes at $s=0$;
6. scaling exponents, ratio formula (0.10) and anomaly positivity;
7. positivity, conformal non-equivalence, and the flat-space non-complete-monotonicity witness;
8. the rational multiplicative anomalies $79/72$ and $15/8$.

Run `python3 verify.py`; the saved output `verify_output.txt` ends with `ALL CHECKS PASSED (58 checks)`.
