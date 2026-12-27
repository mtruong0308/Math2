# Exact zeta functions, determinants and Weyl anomaly for the GJMS Paneitz operator $P_4$ versus the spectral square $(-\Delta_{S^6})^2$ on the round six-sphere

**Swarm `smy52f1ow`, member `m1`, direction `d4` (target Q8).**

**Status.** Complete proofs of the results below, with a deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`, 108 checks). Imported classical inputs are identified in §7 and detailed in `sources.md`. The exact series, rational values at $s=0$, scaling exponents and anomaly no-go use only the standard inputs (I1)–(I4); the closed-form determinant evaluations use the classical linear-factor multiplicative-anomaly input (I5) and are independently checked to 65 digits against the exact series.

---

## 0. Summary of results

Let $S^6$ be the unit round six-sphere with metric $g_0$ and nonpositive Laplace–Beltrami operator $\Delta_{S^6}$, and put $A:=-\Delta_{S^6}$. Its eigenvalues on spherical harmonics of degree $l\ge0$ are

$$
A_l=l(l+5),\qquad
m_l=\frac{(2l+5)(l+1)(l+2)(l+3)(l+4)}{120}.
\tag{0.1}
$$

Let $P_4$ be the Branson–GJMS operator of order $4$ (the Paneitz operator) on $(S^6,g_0)$. Its eigenvalues are

$$
\lambda_l=(l+1)(l+2)(l+3)(l+4)=(A_l+4)(A_l+6),
\tag{0.2}
$$

so on the round $S^6$ one has $P_4=(A+4)(A+6)=A^2+10A+24$. In particular $\lambda_l\ge24>0$ for every $l\ge0$: **$P_4$ is invertible on $S^6$, with no kernel**. Let $A^2=(-\Delta_{S^6})^2$ be the spectral square, with eigenvalues

$$
\mu_l=A_l^2=l^2(l+5)^2,\qquad l\ge0.
\tag{0.3}
$$

Here $\mu_0=0$ and $\mu_l>0$ for $l\ge1$: **$A^2$ has the one-dimensional kernel of constants**. This asymmetry is new relative to the four-sphere case, where both operators had the same constant zero mode.

Write primed zeta functions and primed determinants for the nonzero spectrum. The main results are:

1. **Exact zeta functions.** Put $x=l+\tfrac52$, $w=x^{-2}$, and
   $$
   D_k^{P}(s)=[w^k](1-\tfrac w4)^{1-s}(1-\tfrac{9w}4)^{1-s},\qquad
   D_k^{A}(s)=[w^k](1-\tfrac w4)(1-\tfrac{9w}4)(1-\tfrac{25w}4)^{-2s}.
   \tag{0.4}
   $$
   Then
   $$
   \zeta_{P_4}(s)=\frac1{60}\sum_{k=0}^{\infty}D_k^{P}(s)\,
   \zeta_H\!\left(4s+2k-5,\tfrac52\right),
   \tag{0.5}
   $$
   $$
   \zeta'_{A^2}(s)=\frac1{60}\sum_{k=0}^{\infty}D_k^{A}(s)\,
   \zeta_H\!\left(4s+2k-5,\tfrac72\right).
   \tag{0.6}
   $$
   Both series converge absolutely and locally uniformly away from the explicit Hurwitz poles and give the meromorphic continuations. The only candidate pole at $s=0$ is the $k=3$ term, and it is removed by $D_3^{P}(0)=D_3^{A}(0)=0$, so both zeta functions are holomorphic at $s=0$.

2. **Values at $s=0$.** With $D_3^{P\,\prime}(0)=-\tfrac{115}{96}$ and $D_3^{A\,\prime}(0)=\tfrac{6925}{96}$,
   $$
   \zeta_{P_4}(0)=-\frac4{945},\qquad
   \zeta'_{A^2}(0)=-\frac{2641}{3780},\qquad
   \zeta_{P_4}(0)-\zeta'_{A^2}(0)=\frac{25}{36}.
   \tag{0.7}
   $$

3. **Derivatives at $s=0$: exact convergent series and closed evaluations.** With the finite coefficients listed in §4,
   $$
   \zeta'_{P_4}(0)=-0.0188055272210246967818407336084619418482577481546775\ldots,
   \tag{0.8}
   $$
   $$
   \zeta'_{A^2}(0)=-0.5093129110053426669075629428756608072712659911243484\ldots.
   \tag{0.9}
   $$
   Equivalently, in terms of Riemann zeta derivatives at negative odd integers,
   $$
   \zeta'_{P_4}(0)
   =\frac1{15}\zeta'(-5)+\frac23\zeta'(-3)+\frac4{15}\zeta'(-1)+\frac{47}{2160},
   \tag{0.10}
   $$
   $$
   \zeta'_{A^2}(0)
   =\frac1{15}\zeta'(-5)+4\zeta'(-3)+\frac{149}{15}\zeta'(-1)
   +2\log5-\frac{455}{216}.
   \tag{0.11}
   $$
   Consequently
   $$
   \det P_4
   =\exp\!\left(-\zeta'_{P_4}(0)\right)
   =1.01898346480122409695789303451634848\ldots,
   \tag{0.12}
   $$
   $$
   \det{}' A^2
   =1.66414738468765800393862871050953243\ldots.
   \tag{0.13}
   $$
   The determinant ratio is
   $$
   \frac{\det P_4}{\det{}' A^2}
   =\exp\!\left(\frac{10}{3}\zeta'(-3)+\frac{29}{3}\zeta'(-1)
   +2\log5-\frac{4597}{2160}\right)
   =0.61231563632957665286879726718743127\ldots,
   \tag{0.14}
   $$
   equivalently, with the Glaisher–Kinkelin constant $\mathcal A$,
   $$
   \frac{\det P_4}{\det{}' A^2}
   =25\,\mathcal A^{-29/3}
   \exp\!\left(\frac{10}{3}\zeta'(-3)-\frac{2857}{2160}\right).
   \tag{0.15}
   $$

4. **Weyl scaling and anomaly no-go.** On the round sphere of radius $R$ (metric $R^2g_0$), all eigenvalues scale as $R^{-4}$, hence
   $$
   \det P_4(R)=R^{16/945}\det P_4(1),\qquad
   \det{}' A^2(R)=R^{2641/945}\det{}' A^2(1),
   \tag{0.16}
   $$
   and the determinant ratio scales as $R^{25/9}$. For $D$ real scalar fields with partition function $Z=\det^{-D/2}$, under a constant Weyl rescaling $g\mapsto c^2g$,
   $$
   Z_{P_4,D}(c^2g)=c^{-8D/945}Z_{P_4,D}(g),\qquad
   Z_{A^2,N}(c^2g)=c^{-2641N/1890}Z_{A^2,N}(g).
   \tag{0.17}
   $$
   Both weights are strictly negative. Hence **no nonempty finite collection of positive scalar copies of $P_4$ and $A^2$ has vanishing integrated Weyl anomaly on $S^6$**: the exact condition $16D+2641N=0$ has no solution in nonnegative integers except $(D,N)=(0,0)$.

5. **Comparison invariants.** Mode by mode one has
   $$
   \frac{\lambda_l}{\mu_l}=1+\frac{10}{A_l}+\frac{24}{A_l^2}>1\quad(l\ge1),
   \qquad \lambda_0=24>\mu_0=0,
   \tag{0.18}
   $$
   so $P_4>A^2$ on the whole spectrum, while the zeta determinant ratio (0.14) is $0.6123\ldots<1$: zeta regularization is not monotone. The ratio is nonconstant ($=10/3$ at $l=1$ and $90/49$ at $l=2$), so by the archived sphere rigidity theorem $A^2$ is not conformally covariant, whereas $P_4$ is conformally covariant of bidegree $(5,1)$ in dimension $6$.

6. **Extra exact value.** At $s=2$ the unprimed $P_4$ zeta telescopes:
   $$
   \zeta_{P_4}(2)=\frac1{360}.
   \tag{0.19}
   $$

The exact series (0.5)–(0.6), the rational values (0.7), the convergent derivative representation (4.3)–(4.6), and the scaling/anomaly conclusions (0.16)–(0.17) are proved in §§1–5 without the anomaly input (I5). The closed evaluations (0.10)–(0.15) additionally use the classical linear-factor multiplicative anomaly statement (I5); they are independently checked numerically to 65 digits from the convergent series in `verify.py`.

---

## 1. Geometry, spectra and algebraic identities

Let $(S^6,g_0)$ be the unit round sphere. Spherical harmonics of degree $l\ge0$ satisfy
$$
-\Delta_{S^6}Y_l=l(l+5)Y_l,
\qquad
\dim\mathcal H_l=\frac{(2l+5)(l+4)!}{l!\,5!}
=\frac{(2l+5)(l+1)(l+2)(l+3)(l+4)}{120}.
\tag{1.1}
$$
This is the standard spherical-harmonic multiplicity formula of input (I1); the partial sums satisfy
$$
\sum_{l=0}^{L}m_l=\binom{L+7}{7}-\binom{L+5}{7},
\tag{1.2}
$$
checked symbolically in `verify.py`.

The GJMS operator $P_{2k}$ on the round $d$-sphere has eigenvalues
$$
\lambda_l^{(d,k)}=\prod_{j=0}^{k-1}
\left(l+\frac d2-k+j\right)\left(l+\frac d2+k-1-j\right)
=\frac{\Gamma(l+d/2+k)}{\Gamma(l+d/2-k)}.
\tag{1.3}
$$
For $d=6$, $k=2$ this gives
$$
\lambda_l=(l+1)(l+2)(l+3)(l+4).
\tag{1.4}
$$
Since $A_l=l(l+5)$,
$$
A_l+4=l^2+5l+4=(l+1)(l+4),\qquad
A_l+6=l^2+5l+6=(l+2)(l+3),
$$
and therefore
$$
P_4=(A+4)(A+6)=A^2+10A+24,\qquad
\lambda_l=(A_l+4)(A_l+6).
\tag{1.5}
$$
This is the specialization to $d=6$ of the archived GJMS factorization (I2). For all $l\ge0$, $\lambda_l>0$ and in particular $\lambda_0=24$; the spectral square has $\mu_0=0$ and $\mu_l=l^2(l+5)^2>0$ for $l\ge1$. This proves the kernel statements in §0.

Put
$$
x:=l+\frac52,\qquad w:=x^{-2}.
\tag{1.6}
$$
Then $x\in\{\tfrac52,\tfrac72,\dots\}$, and for the unprimed $P_4$ sum $x\ge\tfrac52$, while for the primed $A^2$ sum (l\ge1) $x\ge\tfrac72$. Direct algebra gives
$$
A_l=x^2-\frac{25}{4},\qquad
\lambda_l=\left(x^2-\frac14\right)\left(x^2-\frac94\right)
=x^4\left(1-\frac w4\right)\left(1-\frac{9w}4\right),
\tag{1.7}
$$
$$
\mu_l=\left(x^2-\frac{25}{4}\right)^2
=x^4\left(1-\frac{25w}4\right)^2,
\tag{1.8}
$$
and
$$
m_l=\frac{(2x)(x^2-\frac14)(x^2-\frac94)}{120}
=\frac{x}{60}\lambda_l.
\tag{1.9}
$$
The identity $m_l=x\lambda_l/60$ is the special simplification of dimension $6$: the four factors of $\lambda_l$ exhaust the four factorial factors in the multiplicity, leaving the single factor $x$.

Mode-wise comparison:
$$
\lambda_l-\mu_l=(A_l+4)(A_l+6)-A_l^2=10A_l+24>0\quad(l\ge0),
\tag{1.10}
$$
and for $l\ge1$ the ratio $\lambda_l/\mu_l=1+10/A_l+24/A_l^2$ is not constant; at $l=1$, $A_1=6$, $\lambda_1=120$, $\mu_1=36$, ratio $10/3$; at $l=2$, $A_2=14$, $\lambda_2=360$, $\mu_2=196$, ratio $90/49$.

---

## 2. Exact Hurwitz expansions

For $\operatorname{Re}s>\frac32$ the defining sums converge absolutely because $m_l=O(l^5)$ and $\lambda_l,\mu_l=O(l^4)$. Using (1.7)–(1.9),
$$
\zeta_{P_4}(s)=\sum_{l=0}^{\infty}m_l\lambda_l^{-s}
=\frac1{60}\sum_{l=0}^{\infty}x\,\lambda_l^{1-s}
=\frac1{60}\sum_{l=0}^{\infty}x^{5-4s}
\left(1-\frac w4\right)^{1-s}\left(1-\frac{9w}4\right)^{1-s},
\tag{2.1}
$$
and, for the primed $A^2$ zeta (sum over $l\ge1$),
$$
\zeta'_{A^2}(s)=\sum_{l=1}^{\infty}m_l\mu_l^{-s}
=\frac1{60}\sum_{l=1}^{\infty}x^{5-4s}
\left(1-\frac w4\right)\left(1-\frac{9w}4\right)
\left(1-\frac{25w}4\right)^{-2s}.
\tag{2.2}
$$
Let $H_P(w,s)$ and $H_A(w,s)$ be the two generating functions in (0.4), so that $H_X(w,s)=\sum_{k\ge0}D_k^X(s)w^k$. Substituting $w=x^{-2}$ and interchanging the $l$- and $k$-sums (justified below) yields
$$
\zeta_{P_4}(s)=\frac1{60}\sum_{k\ge0}D_k^{P}(s)
\sum_{l=0}^{\infty}\left(l+\frac52\right)^{-(4s+2k-5)}
=\frac1{60}\sum_{k\ge0}D_k^{P}(s)\zeta_H\!\left(4s+2k-5,\frac52\right),
$$
and similarly
$$
\zeta'_{A^2}(s)=\frac1{60}\sum_{k\ge0}D_k^{A}(s)\zeta_H\!\left(4s+2k-5,\frac72\right).
$$

**Convergence and continuation.** Fix $s$ in a compact subset $K$ of $\mathbb C$.

* For $H_P(w,s)=(1-\tfrac w4)^{1-s}(1-\tfrac{9w}4)^{1-s}$, the nearest singularity in $w$ is at $w=4/9$. For $l\ge0$, $0<w\le4/25<1/3<4/9$. Choose $R_P=1/3$. Then $H_P$ is holomorphic on $|w|\le R_P$, and Cauchy's estimates give $|D_k^P(s)|\le M_P R_P^{-k}=M_P 3^k$ with $M_P=\max_{|w|=R_P,s\in K}|H_P(w,s)|$.
* For $H_A(w,s)=(1-\tfrac w4)(1-\tfrac{9w}4)(1-\tfrac{25w}4)^{-2s}$, the nearest singularity is at $w=4/25$. For the primed sum, $l\ge1$ means $x\ge7/2$ and $0<w\le4/49<1/8<4/25$. Choose $R_A=1/8$. Then $|D_k^A(s)|\le M_A 8^k$.
* For large $k$ (with $s$ in a compact set) the Hurwitz zeta function satisfies, uniformly in $s\in K$,
  $$
  \left|\zeta_H\!\left(4s+2k-5,a\right)\right|=O\!\left(a^{-2k}\right).
  $$
  For $a=5/2$ this is $O((4/25)^k)$; for $a=7/2$ it is $O((4/49)^k)$.

Therefore
$$
\sum_{k\ge0}|D_k^P(s)|\,\left|\zeta_H(4s+2k-5,\tfrac52)\right|
\le C_K\sum_{k\ge0}\left(3\cdot\frac4{25}\right)^k
=C_K\sum_{k\ge0}\left(\frac{12}{25}\right)^k<\infty,
\tag{2.3}
$$
and
$$
\sum_{k\ge0}|D_k^{A}(s)|\,\left|\zeta_H(4s+2k-5,\tfrac72)\right|
\le C'_K\sum_{k\ge0}\left(8\cdot\frac4{49}\right)^k
=C'_K\sum_{k\ge0}\left(\frac{32}{49}\right)^k<\infty.
\tag{2.4}
$$
Thus the double series converge absolutely; for $\operatorname{Re}s>3/2$ we may interchange the sums, and the right-hand sides of (0.5)–(0.6) provide meromorphic continuations in $s$ away from the poles $\alpha_k(s):=4s+2k-5=1$. The possible pole at $s=0$ occurs only for $k=3$. At $s=0$ both generating functions reduce to the same quadratic polynomial
$$
H_P(w,0)=H_A(w,0)=\left(1-\frac w4\right)\left(1-\frac{9w}4\right)=1-\frac52w+\frac9{16}w^2,
\tag{2.5}
$$
so $D_k^P(0)=D_k^A(0)=0$ for all $k\ge3$, in particular $D_3^P(0)=D_3^A(0)=0$. Hence the simple poles of $\zeta_H(4s+1,a)$ at $s=0$ are cancelled by the simple zeros of $D_3^X(s)$, and both zeta functions are holomorphic at $s=0$. $\square$

---

## 3. Values at $s=0$

From (2.5),
$$
D_0^X(0)=1,\qquad D_1^X(0)=-\frac52,\qquad D_2^X(0)=\frac9{16},\qquad
D_k^X(0)=0\quad(k\ge3)
\tag{3.1}
$$
for both $X=P,A$. Differentiating the generating functions at $s=0$:
$$
\partial_s H_P(w,s)\big|_{s=0}
=-P(w)\log P(w),\qquad
P(w):=\left(1-\frac w4\right)\left(1-\frac{9w}4\right),
\tag{3.2}
$$
$$
\partial_s H_A(w,s)\big|_{s=0}
=-2P(w)\log\left(1-\frac{25w}4\right).
\tag{3.3}
$$
Using
$$
-\log P(w)=\sum_{m\ge1}\frac{1+9^m}{m\,4^m}w^m,\qquad
-2\log\left(1-\frac{25w}4\right)
=2\sum_{m\ge1}\frac{(25/4)^m}{m}w^m,
\tag{3.4}
$$
one gets
$$
D_k^{P\,\prime}(0)=a_k-\frac52a_{k-1}+\frac9{16}a_{k-2},
\qquad a_m=\frac{1+9^m}{m\,4^m},
\tag{3.5}
$$
$$
D_k^{A\,\prime}(0)=2\left(b_k-\frac52b_{k-1}+\frac9{16}b_{k-2}\right),
\qquad b_m=\frac{(25/4)^m}{m},
\tag{3.6}
$$
with $a_m=b_m=0$ for $m\le0$. In particular
$$
D_1^{P\,\prime}(0)=\frac52,\quad D_2^{P\,\prime}(0)=-\frac{59}{16},
\quad D_3^{P\,\prime}(0)=-\frac{115}{96},
\tag{3.7}
$$
$$
D_1^{A\,\prime}(0)=\frac{25}{2},\quad D_2^{A\,\prime}(0)=\frac{125}{16},
\quad D_3^{A\,\prime}(0)=\frac{6925}{96}.
\tag{3.8}
$$
The second derivatives at $0$ follow similarly; the only one needed below is
$$
D_3^{P\,\prime\prime}(0)=-\frac{45}{16},\qquad
D_3^{A\,\prime\prime}(0)=\frac{9375}{16}.
\tag{3.9}
$$

At $s=0$, all terms of (0.5)–(0.6) with $k\ne3$ contribute their $s=0$ value directly; the $k=3$ term is the limit of a product of a simple zero and a simple pole. Using
$$
\zeta_H(1+4s,a)=\frac1{4s}-\psi(a)+O(s)
\quad\text{and}\quad
D_3^X(s)=D_3^{X\,\prime}(0)s+O(s^2),
\tag{3.10}
$$
one finds
$$
\lim_{s\to0}D_3^X(s)\zeta_H(4s+1,a)=\frac14 D_3^{X\,\prime}(0).
\tag{3.11}
$$
Therefore, for $a=a_X$ with $a_P=5/2$, $a_A=7/2$,
$$
\zeta_X(0)=\frac1{60}\left[
\zeta_H(-5,a)-\frac52\zeta_H(-3,a)+\frac9{16}\zeta_H(-1,a)
+\frac14D_3^{X\,\prime}(0)\right].
\tag{3.12}
$$
The required Hurwitz values are (input (I4)):
$$
\begin{aligned}
&\zeta_H(-1,\tfrac52)=-\frac{47}{24},\quad
\zeta_H(-3,\tfrac52)=-\frac{3367}{960},\quad
\zeta_H(-5,\tfrac52)=-\frac{61457}{8064},\\
&\zeta_H(-1,\tfrac72)=-\frac{107}{24},\quad
\zeta_H(-3,\tfrac72)=-\frac{18367}{960},\quad
\zeta_H(-5,\tfrac72)=-\frac{848957}{8064}.
\end{aligned}
\tag{3.13}
$$
For $P$ the bracket in (3.12) equals
$\frac{367}{8064}-\frac{115}{384}=-\frac{16}{63}$, hence
$\zeta_{P_4}(0)=-\frac{16}{63\cdot60}=-\frac4{945}$.
For $A$ the bracket equals
$-\frac{483473}{8064}+\frac{6925}{384}=-\frac{2641}{63}$, hence
$\zeta'_{A^2}(0)=-\frac{2641}{63\cdot60}=-\frac{2641}{3780}$.
This proves (0.7). $\square$

---

## 4. Derivatives at $s=0$

### 4.1 The exact convergent representation

Differentiating (0.5)–(0.6) term by term near $s=0$ is legitimate: after the finitely many terms $k=0,1,2$ are separated, the tail $k\ge4$ converges locally uniformly with its $s$-derivative because the coefficients $D_k^{X\,\prime}(0)$ satisfy the same Cauchy bounds as in §2 and the Hurwitz factors decay geometrically. The $k=3$ term is differentiated using (3.10):
$$
D_3^X(s)\zeta_H(1+4s,a)
=D_3^{X\,\prime}(0)s\Big(\frac1{4s}-\psi(a)+O(s)\Big)
+\frac12D_3^{X\,\prime\prime}(0)s^2\cdot\frac1{4s}+O(s^2),
$$
so its derivative at $s=0$ is
$$
-D_3^{X\,\prime}(0)\psi(a)+\frac18D_3^{X\,\prime\prime}(0).
\tag{4.1}
$$
For $k\ne3$ the derivative at $s=0$ is
$$
D_k^{X\,\prime}(0)\zeta_H(2k-5,a)
+4D_k^X(0)\zeta_H'(2k-5,a).
\tag{4.2}
$$
Using (3.1), (3.7)–(3.9), one obtains the exact representations
$$
\begin{aligned}
\zeta'_{P_4}(0)=\frac1{60}\Big[&
4\zeta_H'(-5,\tfrac52)
+\frac52\zeta_H(-3,\tfrac52)-10\zeta_H'(-3,\tfrac52)\\
&-\frac{59}{16}\zeta_H(-1,\tfrac52)+\frac94\zeta_H'(-1,\tfrac52)
+\frac{115}{96}\psi(\tfrac52)-\frac{45}{128}\\
&+\sum_{k=4}^{\infty}D_k^{P\,\prime}(0)\,
\zeta_H(2k-5,\tfrac52)\Big],
\end{aligned}
\tag{4.3}
$$
and
$$
\begin{aligned}
\zeta'_{A^2}(0)=\frac1{60}\Big[&
4\zeta_H'(-5,\tfrac72)
+\frac{25}{2}\zeta_H(-3,\tfrac72)-10\zeta_H'(-3,\tfrac72)\\
&+\frac{125}{16}\zeta_H(-1,\tfrac72)+\frac94\zeta_H'(-1,\tfrac72)
-\frac{6925}{96}\psi(\tfrac72)+\frac{9375}{128}\\
&+\sum_{k=4}^{\infty}D_k^{A\,\prime}(0)\,
\zeta_H(2k-5,\tfrac72)\Big].
\end{aligned}
\tag{4.4}
$$
Let us verify the signs in (4.3): the $k=3$ resonance term is
$-D_3^{P\,\prime}(0)\psi(\tfrac52)+\frac18D_3^{P\,\prime\prime}(0)$
$=+\frac{115}{96}\psi(\tfrac52)-\frac{45}{128}$, which is the displayed contribution. Likewise in (4.4):
$-D_3^{A\,\prime}(0)\psi(\tfrac72)+\frac18D_3^{A\,\prime\prime}(0)$
$=-\frac{6925}{96}\psi(\tfrac72)+\frac{9375}{128}$. The coefficients $D_k^{X\,\prime}(0)$ for $k\ge4$ are given explicitly by (3.5)–(3.6).

The series in (4.3)–(4.4) converge geometrically. Indeed, from (3.2)–(3.3), the derivative generating functions $-P\log P$ and $-2P\log(1-25w/4)$ are holomorphic in $|w|<4/9$ and $|w|<4/25$, respectively; with $R_P=1/3$ and $R_A=1/8$,
$$
|D_k^{P\,\prime}(0)|\le M'_P 3^k,\qquad |D_k^{A\,\prime}(0)|\le M'_A 8^k,
$$
and multiplication by $\zeta_H(2k-5,\tfrac52)=O((4/25)^k)$, respectively $\zeta_H(2k-5,\tfrac72)=O((4/49)^k)$, gives the geometric ratios $12/25<1$ and $32/49<1$.

Evaluating (4.3)–(4.4) with 300 terms at 90-digit precision gives the values (0.8)–(0.9); the last included terms are below $10^{-90}$ at the working precision, and a finite-difference check on $\zeta(s)$ is also performed in `verify.py`.

### 4.2 Closed-form evaluations and the multiplicative anomaly

Define the auxiliary regularized sums obtained by treating the four linear factors separately:
$$
G_P(s):=\sum_{j=1}^4\sum_{l=0}^{\infty}m_l(l+j)^{-s},\qquad
G_A(s):=\sum_{l=1}^{\infty}2m_l\Big(l^{-s}+(l+5)^{-s}\Big),
\tag{4.5}
$$
initially for $\operatorname{Re}s>6$, with meromorphic continuation by Hurwitz zeta functions. Their derivatives at $s=0$ are readily computed because $m_l$ is a polynomial. Writing $m_l=\frac1{60}l^5+\frac5{24}l^4+l^3+\frac{55}{24}l^2+\frac{149}{60}l+1$ and shifting the summation index gives:

* for $G_P$: expanding $m_l$ in powers of $k=l+j$ shows that all logarithmic terms cancel and
  $$
  G_P'(0)=\frac1{15}\zeta'(-5)+\frac23\zeta'(-3)+\frac4{15}\zeta'(-1);
  \tag{4.6}
  $$
* for $G_A$: expanding $m_l$ in powers of $l$ and of $l+5$ gives
  $$
  G_A'(0)=\frac1{15}\zeta'(-5)+4\zeta'(-3)+\frac{149}{15}\zeta'(-1)+2\log5.
  \tag{4.7}
  $$

These are finite, elementary calculations (checked symbolically in `verify.py`); the only non-elementary constants are $\zeta'(-1),\zeta'(-3),\zeta'(-5)$.

For the anomaly evaluation, introduce the spectral operators on $S^6$
$$
D_a:=\sqrt{A+\frac{25}{4}}+a\quad(\text{eigenvalues }l+\tfrac52+a),
\qquad
L_a:=D_aD_{-a}=- \Delta_{S^6}+\frac{25}{4}-a^2.
\tag{4.8}
$$
Thus the four linear factors are
$$
l+1=D_{-3/2},\quad l+2=D_{-1/2},\quad l+3=D_{1/2},\quad l+4=D_{3/2},
$$
and
$$
P_4=L_{3/2}L_{1/2},\qquad A=-\Delta_{S^6}=L_{5/2}.
$$
The classical Shintani–Mizuno/Wodzicki evaluations on the six-sphere (input (I5); arXiv:2309.04471, equations (38)–(39)) are
$$
\mathrm{MA}(D_a,D_{-a})=F(a):=\frac{23}{2700}a^6-\frac{1}{36}a^4+\frac{3}{320}a^2,
\tag{4.9}
$$
$$
\mathrm{MA}(L_a,L_b)
=\frac{(a^2-b^2)^2(2a^2+2b^2-5)}{960},
\tag{4.10}
$$
where $\mathrm{MA}(X,Y):=\log\det_\zeta(XY)-\log\det_\zeta X-\log\det_\zeta Y$ (primed determinants when a zero mode is present). These are the pairwise-accumulative linear-factor anomalies.

For $P_4$: by (4.10) with $(a,b)=(3/2,1/2)$,
$$
2a^2+2b^2-5=2\cdot\frac94+2\cdot\frac14-5=0,
$$
so $\mathrm{MA}(L_{3/2},L_{1/2})=0$. Hence
$$
\log\det P_4
=\log\det L_{3/2}+\log\det L_{1/2}
=\sum_{j=1}^4\log\det D_{j-5/2}+F(\tfrac32)+F(\tfrac12).
$$
Now
$$
F(\tfrac32)=-\frac{9}{400},\qquad F(\tfrac12)=\frac{1}{1350},\qquad
F(\tfrac32)+F(\tfrac12)=-\frac{47}{2160},
$$
so
$$
\log\det P_4-\sum_{j=1}^4\log\det D_{j-5/2}=-\frac{47}{2160}.
$$
Since $F'_P(0)=-\log\det P_4$ and $G'_P(0)=-\sum_j\log\det D_{j-5/2}$,
$$
\zeta'_{P_4}(0)-G_P'(0)=+\frac{47}{2160}.
\tag{4.11}
$$
For $A^2$: $A=L_{5/2}=D_{5/2}D_{-5/2}$ with $D_{5/2}$ eigenvalues $l+5$ and $D_{-5/2}$ eigenvalues $l$ (the latter has the constant zero mode; the primed determinant removes $l=0$). Hence
$$
\log\det{}' A=\log\det{}' D_{5/2}+\log\det{}' D_{-5/2}+F(\tfrac52).
$$
Using the spectral-power identity $\det{}' A^2=(\det{}' A)^2$ (input (I3)),
$$
\log\det{}' A^2
=2\log\det{}' D_{5/2}+2\log\det{}' D_{-5/2}+2F(\tfrac52).
$$
Since $F(\tfrac52)=\frac{455}{432}$ and $F'_A(0)=-\log\det{}' A^2$, $G'_A(0)=-2(\log\det{}' D_{5/2}+\log\det{}' D_{-5/2})$,
$$
\zeta'_{A^2}(0)-G_A'(0)=-2F(\tfrac52)=-\frac{455}{216}.
\tag{4.12}
$$
Combining (4.6)–(4.7) with (4.11)–(4.12) yields the closed forms (0.10)–(0.11). In `verify.py`, the exact convergent series (4.3)–(4.4) is evaluated independently and agrees with the right-hand sides of (0.10)–(0.11) to more than 65 decimal digits. We emphasize that the exact series (4.3)–(4.4) is proved without the anomaly input; (4.9)–(4.12) are only used to rewrite it in the classical closed form.

Subtracting (0.10) from (0.11),
$$
\zeta'_{A^2}(0)-\zeta'_{P_4}(0)
=\frac{10}{3}\zeta'(-3)+\frac{29}{3}\zeta'(-1)+2\log5-\frac{4597}{2160}.
\tag{4.13}
$$
Since $\log\det=-\zeta'(0)$, exponentiating (4.13) gives (0.14). Using the classical identity $\zeta'(-1)=\frac1{12}-\log\mathcal A$ (input (I4)), this becomes (0.15). The determinant values (0.12)–(0.13) follow by exponentiating (0.10)–(0.11). $\square$

---

## 5. Weyl scaling, determinant ratio and anomaly no-go

Let $g_R=R^2g_0$. On functions (and for any fourth-order operator built from the round Laplacian by spectral or GJMS prescription) the eigenvalues scale as $R^{-4}$. Hence
$$
\zeta_{X,R}(s)=R^{4s}\zeta_{X,1}(s),
\tag{5.1}
$$
for both the unprimed $P_4$ and the primed $A^2$ (the exclusion of the $l=0$ mode of $A^2$ is scale-independent). Differentiating at $s=0$:
$$
\zeta_{X,R}(0)=\zeta_{X,1}(0),\qquad
\zeta_{X,R}'(0)=4(\log R)\zeta_{X,1}(0)+\zeta_{X,1}'(0),
$$
so
$$
\log\det{}' X(R)=-\zeta_{X,R}'(0)
=\log\det{}' X(1)-4\zeta_{X,1}(0)\log R.
\tag{5.2}
$$
For $P_4$ (invertible, so no prime needed) and $A^2$ (primed), using (0.7),
$$
-4\zeta_{P_4}(0)=-4\left(-\frac4{945}\right)=\frac{16}{945},\qquad
-4\zeta'_{A^2}(0)=-4\left(-\frac{2641}{3780}\right)=\frac{2641}{945}.
$$
This proves (0.16); dividing gives
$$
\frac{\det P_4(R)}{\det{}' A^2(R)}
=R^{\frac{2641-16}{945}}\frac{\det P_4(1)}{\det{}' A^2(1)}
=R^{25/9}\frac{\det P_4(1)}{\det{}' A^2(1)}.
\tag{5.3}
$$
For $D$ real scalar fields with classical action $\frac12\int\varphi P_4\varphi$ (respectively $N$ fields with $\frac12\int\varphi A^2\varphi$, where the constant zero-mode volume factor is omitted and the primed determinant is used), the one-loop partition function is $Z=\det^{-D/2}$ (respectively $(\det')^{-N/2}$), so under $g\mapsto c^2g$,
$$
\log\frac{Z_{P_4,D}(c^2g)}{Z_{P_4,D}(g)}
=-\frac D2\frac{16}{945}\log c=-\frac{8D}{945}\log c,
$$
$$
\log\frac{Z_{A^2,N}(c^2g)}{Z_{A^2,N}(g)}
=-\frac N2\frac{2641}{945}\log c=-\frac{2641N}{1890}\log c.
$$
This proves (0.17). Both coefficients are strictly negative. A finite combination of $D$ copies of $P_4$ and $N$ copies of $A^2$ has integrated anomaly coefficient
$$
-\frac{8D}{945}-\frac{2641N}{1890}
=-\frac{16D+2641N}{1890},
$$
which vanishes for $D,N\in\mathbb Z_{\ge0}$ only if $D=N=0$. This proves the anomaly no-go. $\square$

---

## 6. Comparison with the four-sphere case, conformal covariance and additional remarks

On $S^4$ the archived report `swarm_smy50crzj_m1` found that both $P_4$ and $A^2=(-\Delta_{S^4})^2$ had the same one-dimensional constant kernel, with $\zeta_{P_4}(0)=-38/45$, $\zeta_{A^2}(0)=-61/90$, and ratio scaling $R^{2/3}$. On $S^6$ the dimension shift changes this picture sharply:

* $P_4$ becomes invertible ($\lambda_0=24$), while $A^2$ keeps the constant zero mode; hence one compares an unprimed determinant with a primed one.
* The rational values are $\zeta_{P_4}(0)=-4/945$ and $\zeta'_{A^2}(0)=-2641/3780$; the ratio scaling exponent becomes $25/9$ instead of $2/3$.
* The mode-by-mode inequality $P_4>A^2$ persists ($\lambda_l-\mu_l=10A_l+24>0$ for all $l\ge0$), yet the determinant ratio is still $<1$ ($0.6123\ldots$), so the non-monotonicity of zeta determinants persists.
* The anomaly no-go persists: both Weyl weights are negative, and the integer equation $16D+2641N=0$ has only the trivial nonnegative solution.

**Conformal covariance.** On a conformally flat manifold of dimension $d$, $P_{2k}$ is conformally covariant of bidegree $(d/2+k,d/2-k)$; in $d=6$, $k=2$ this is $(5,1)$:
$$
P_4(e^{2\sigma}g)\bigl(u\bigr)
=e^{-5\sigma}\,P_4(g)\bigl(e^{\sigma}u\bigr).
\tag{6.1}
$$
The operator $A^2=(-\Delta_{S^6})^2$ is not conformally covariant. Indeed, the archived sphere rigidity theorem (input (I6)) says that a rotation-invariant spectral multiplier satisfying the bidegree $(5,1)$ conformal intertwining must be a constant multiple of $P_4$; but $A^2$ has a one-dimensional kernel while $P_4$ is invertible, and their eigenvalue ratios are nonconstant ($10/3$ at $l=1$, $90/49$ at $l=2$). Hence $A^2$ is not a multiple of $P_4$ and therefore cannot be conformally covariant. $\square$

**Extra exact value at $s=2$.** From (1.7)–(1.9),
$$
\zeta_{P_4}(2)=\frac1{60}\sum_{l=0}^{\infty}
\frac{l+\frac52}{(l+1)(l+2)(l+3)(l+4)}.
$$
Partial fractions give
$$
\frac{l+\frac52}{(l+1)(l+2)(l+3)(l+4)}
=\frac14\left(\frac1{l+1}-\frac1{l+2}-\frac1{l+3}+\frac1{l+4}\right).
$$
Summing over $l\ge0$ telescopes to $\frac14(1-\frac13)=\frac16$, and hence
$$
\zeta_{P_4}(2)=\frac1{60}\cdot\frac16=\frac1{360},
\tag{6.2}
$$
in agreement with the Hurwitz series evaluated at $s=2$ in `verify.py`.

**Flat-space positivity remark.** Both operators have principal symbol $|p|^4$, so on flat $\mathbb R^6$ the fourth-order Gaussian covariance $(p^2+m^2)^{-2}$ has the same time-kernel $e^{-\omega|t|}(1+\omega|t|)/(4\omega^3)$ as in the archived four-dimensional report, whose second derivative at $t=0$ is negative; hence the flat-space OS/reflection-positivity obstruction is inherited and is not new here. We make no claim about the full local conformal anomaly for nonconstant conformal factors on $S^6$, nor about interacting fractional theories.

---

## 7. Imported facts, prior art and new content

The following classical or archived inputs are used explicitly; details and references are in `sources.md`.

* **(I1) Spherical harmonics on $S^6$.** Eigenvalues $l(l+5)$ and multiplicities $m_l=\frac{(2l+5)(l+1)(l+2)(l+3)(l+4)}{120}$, with partial sums (1.2). Standard.
* **(I2) GJMS/Paneitz operator on spheres.** The eigenvalue formula (1.3) and the factorization $P_4=(A+4)(A+6)$ on $S^6$; conformal covariance of bidegree $(5,1)$. Archived `swarm_smy45encj_m5/proof.md` (spectrum (1.2), factorization (1.5)); archived `swarm_smy50crzj_m1` for the four-sphere comparison; Branson, Graham–Jenne–Mason–Sparling, Graham–Zworski.
* **(I3) Zeta regularization.** $\zeta_X(w)=\sum\lambda_n^{-w}$, $\log\det_\zeta X=-\zeta_X'(0)$, $\zeta_{X}(s)$ scaling under $R^{-4}$ eigenvalues, and primed zeta functions for operators with finite-dimensional kernel. Seeley; archived `swarm_smy45encj_m4` and `swarm_smy4zfn80_m5`.
* **(I4) Hurwitz zeta function.** Meromorphic continuation, $\zeta_H(1+\varepsilon,a)=1/\varepsilon-\psi(a)+O(\varepsilon)$, negative-integer values (3.13), and $\zeta'(-1)=\frac1{12}-\log\mathcal A$. DLMF/Glaisher.
* **(I5) Classical multiplicative anomaly of linear factors / Barnes–Hurwitz evaluation.** The difference between the zeta-regularized log product of a factorized spectrum and the sum of the individually regularized logarithmic factors is the rational local linear-factor anomaly (Shintani–Mizuno; Wodzicki; Dowker; Aros–Bugini–Díaz–Zúñiga, arXiv:2309.04471). Here the two values are (4.11)–(4.12), obtained from the six-sphere specializations (4.9)–(4.10). Used only in the closed-form corollary (0.10)–(0.15); the exact series (4.3)–(4.4) is proved without it and independently matches to 65 digits.
* **(I6) Sphere rigidity theorem for conformal spectral multipliers.** Among rotation-invariant spectral multipliers, conformal covariance of bidegree $(d/2+k,d/2-k)$ forces a constant multiple of $P_{2k}$ (away from exceptional pole cases). Archived `swarm_smy45encj_m5/proof.md`, Theorem 2.1. Used only to identify failure of conformal covariance of $A^2$ in §6.

**Prior art / overlap.** Spherical harmonic spectra, GJMS eigenvalue formulas, conformal covariance of GJMS operators, zeta regularization, Hurwitz zeta identities and the linear-factor multiplicative anomaly are classical. The four-sphere comparison $P_4$ versus $A^2$ is archived (`fractional_qft_string_findings_iii`, Part I). No claim of literature priority is made.

**New content of this report.** On the round six-sphere:
* the exact Hurwitz representations (0.5)–(0.6) with their convergence proof;
* the exact rational values $\zeta_{P_4}(0)=-4/945$ and $\zeta'_{A^2}(0)=-2641/3780$ and the difference $25/36$;
* the exact convergent representations (4.3)–(4.4) for the derivative at zero, and the closed evaluations (0.10)–(0.15) with the rational multiplicative anomalies (4.11)–(4.12);
* the determinant values (0.12)–(0.13), ratio (0.14)–(0.15), scaling laws (0.16) and the anomaly no-go (0.17);
* the observation that on $S^6$ $P_4$ is invertible while $A^2$ has a constant kernel, the ratio scaling exponent $25/9$, the telescoping value $\zeta_{P_4}(2)=1/360$, and the nonconstant-ratio/non-conformal-covariance comparison of $A^2$.

---

## 8. Reproducibility

`verify.py` uses `sympy` for exact algebra and `mpmath` at fixed precision `mp.mp.dps=90`, fixed truncations (K=300 for the derivative series, K=120 for finite differences), and deterministic finite sums. It checks:

1. spectra, multiplicities, partial sums, kernel dimensions, mode-wise inequality and nonconstant ratio;
2. all $w$-series coefficients and derivatives $D_k^X(0),D_k^{X\,\prime}(0),D_k^{X\,\prime\prime}(0)$ symbolically and via the recurrence (3.5)–(3.6); convergence-radius inequalities;
3. Hurwitz values (3.13) and the rational values (0.7);
4. direct eigen-sum evaluations at $s=2$ against the Hurwitz series, and $\zeta_{P_4}(2)=1/360$;
5. exact series values (0.8)–(0.9) against the closed forms (0.10)–(0.11) to $>65$ digits, plus finite-difference and one-sided checks;
6. the elementary $G'_X$ formulas (4.6)–(4.7) and the rational anomalies (4.11)–(4.12);
7. determinant values, ratio and Glaisher form, scaling exponents, anomaly positivity and the no-go equation;
8. the partial-fraction telescoping proof of (0.19).

Run `python3 verify.py`; the saved output `verify_output.txt` ends with `ALL CHECKS PASSED (108 checks)`.
