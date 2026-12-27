# Exact fractional zeta functions, determinants and heat-trace data for the magnetic monopole Laplacian and twisted Dirac operator on $S^2$

**Swarm `smy550znf`, member `m7`, direction `d3` (target QFT7).**

**Status.** Complete self-contained proofs of Lemmas 1–3, Theorems 1–4 and Corollary 3.1 below. The deterministic verification script `verify.py` uses only exact algebra (`sympy`) and fixed-precision numerics (`mpmath`); its saved output `verify_output.txt` ends in `ALL CHECKS PASSED` (202 checks). All classical and archived inputs are separated in §6 and in `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

Let $S^2\subset\mathbb R^3$ be the unit round two-sphere with metric $g_0$, area $4\pi$ and scalar curvature $R=2$. For $n\in\mathbb Z$ let $L_n\to S^2$ be the unitary line bundle of first Chern number (degree) $n$ with a connection whose curvature satisfies
$$
\frac1{2\pi}\int_{S^2}F_n=n
\tag{0.1}
$$
(so the total flux is $2\pi n$; this is the flux-quantization convention of the archived fractional-Maxwell report [A2]). Let
$$
A_n:=\nabla_n^*\nabla_n\ge 0
\tag{0.2}
$$
be the positive covariant Laplacian on smooth sections of $L_n$, and let $\mathcal D_n$ be the self-adjoint Dirac operator on the spinor bundle twisted by $L_n$. Charge conjugation identifies $L_{-n}$ with $\overline{L_n}$ and preserves both spectra; we take $n\ge0$ without loss of generality. All zeta functions below are spectral zeta functions continued meromorphically; a prime denotes omission of the kernel (for $A_n$ only $\ker A_0$ is non-zero, and it is one-dimensional; for $\mathcal D_n$ the kernel has dimension $n$ by Lemma 2 below).

The new results are:

1. **Exact spectra and gaps in the monopole sector (Theorem 1).**
   For $n\ge1$ the eigenvalues and multiplicities of $A_n$ are
   $$
   \Lambda_k^{(n)}=k^2+(n+1)k+\frac n2
   =\Bigl(k+\frac{n+1}{2}\Bigr)^2-\frac{n^2+1}{4},
   \qquad
   d_k^{(n)}=2k+n+1,\qquad k=0,1,2,\ldots,
   \tag{0.3}
   $$
   with strictly positive spectrum and gap $\Lambda_0^{(n)}=n/2$ (multiplicity $n+1$). For $n=0$, $\Lambda_k^{(0)}=k(k+1)$ with multiplicity $2k+1$, and the kernel is the constants.
   The twisted Dirac operator $\mathcal D_n$ has kernel of dimension $n$ (all in one chirality), and its non-zero spectrum is symmetric:
   $$
   \operatorname{spec}(\mathcal D_n)\setminus\{0\}
   =\bigl\{\pm\sqrt{m(m+n)}:\ m=1,2,\ldots\bigr\},
   \qquad \text{multiplicity }2m+n\text{ for each sign}.
   \tag{0.4}
   $$
   In particular the first non-zero Dirac level is $\mu_1^{(n)}=\sqrt{n+1}$.

2. **Exact scalar monopole zeta function (Theorem 2).** For $n\ge1$ put
   $$
   a_n:=\frac{n+1}{2},\qquad c_n:=\frac{n^2+1}{4}\qquad (0<c_n<a_n^2).
   \tag{0.5}
   $$
   With $p_j(s)=(s)_j/j!=\Gamma(s+j)/(\Gamma(s)j!)$,
   $$
   \boxed{\ 
   \zeta_n(s):=\operatorname{Tr}A_n^{-s}
   =2\sum_{k=0}^{\infty}(k+a_n)\bigl((k+a_n)^2-c_n\bigr)^{-s}
   =2\sum_{j=0}^{\infty}p_j(s)\,c_n^{\,j}\,\zeta_H(2s+2j-1,a_n).
   \ }
   \tag{0.6}
   $$
   The right-hand side gives the meromorphic continuation of $\zeta_n$ to $\mathbb C$; it has a unique pole, a simple pole at $s=1$ with residue $1$, and is regular at $s=0$ with
   $$
   \boxed{\ \zeta_n(0)=\frac13\ }
   \tag{0.7}
   $$
   for every $n\ge1$. Its derivative at zero is
   $$
   \boxed{\ 
   \zeta_n'(0)=4\zeta_H'(-1,a_n)-2c_n\psi(a_n)+c_n^2\zeta_H(3,a_n)
   +2\sum_{j=3}^{\infty}\frac{c_n^{\,j}}{j}\,\zeta_H(2j-1,a_n),
   \ }
   \tag{0.8}
   $$
   an absolutely convergent series. For $n=0$, with $a=\frac32,c=\frac14$, the same formulas give the primed scalar Laplacian values $\zeta_0(0)=-\frac23$ and $\zeta_0'(0)=-1.16168457480180371685\ldots$; this is the archived $S^2$ result [A1] and is used only as a consistency check.

3. **Fractional spectral Laplacian, determinant and locality (Theorem 3).** For $\alpha>0$ let $A_n^\alpha$ be the spectral fractional power (eigenvalues $(\Lambda_k^{(n)})^\alpha$ with the same multiplicities). Then, for every $n\ge1$ and $\alpha>0$,
   $$
   \zeta_{n,\alpha}(w):=\operatorname{Tr}(A_n^\alpha)^{-w}=\zeta_n(\alpha w)
   \tag{0.9}
   $$
   is meromorphic with a unique simple pole at $w=1/\alpha$ of residue $1/\alpha$; it is regular at $w=0$ with
   $$
   \zeta_{n,\alpha}(0)=\frac13,\qquad
   -\zeta_{n,\alpha}'(0)=\alpha\log\det\nolimits_\zeta A_n
   =-\alpha\zeta_n'(0),\qquad
   \det\nolimits_\zeta A_n^\alpha=(\det\nolimits_\zeta A_n)^\alpha .
   \tag{0.10}
   $$
   Under a constant Weyl rescaling $g_0\mapsto R^2g_0$ ($R>0$),
   $$
   \log\frac{\det_\zeta (A_n^\alpha)_{R^2g_0}}{\det_\zeta (A_n^\alpha)_{g_0}}
   =-\frac{2\alpha}{3}\log R .
   \tag{0.11}
   $$
   As $t\downarrow0$, for every integer $N\ge0$,
   $$
   \boxed{\ 
   \operatorname{Tr}e^{-tA_n^\alpha}
   =\Gamma\!\Bigl(1+\frac1\alpha\Bigr)t^{-1/\alpha}
   +\sum_{k=0}^{N}\frac{(-1)^k}{k!}\,\zeta_n(-k\alpha)\,t^k
   +O(t^{N+1}).
   \ }
   \tag{0.12}
   $$
   In particular the leading coefficient is $\Gamma(1+1/\alpha)$ and the constant term is $\zeta_n(0)=1/3$, both independent of the flux $n\ge1$; the spectral dimension is $d_s=2/\alpha$. By contrast, for $n=0$ (primed) the constant term is $-2/3$ and the constant-Weyl exponent is $+4\alpha/3$. Thus the zero-flux sector differs from every non-zero-flux sector by an exact jump of $1$ in $\zeta(0)$ and of $2\alpha$ in the constant-Weyl exponent.

   At $n=1$, the derivative admits the closed Riemann-zeta series
   $$
   \zeta_1'(0)=\frac13-4\log A_G+\gamma+\frac{\zeta_R(3)}4
   +2\sum_{j=3}^{\infty}\frac{\zeta_R(2j-1)}{j\,2^j},
   \tag{0.13}
   $$
   where $A_G$ is the Glaisher–Kinkelin constant and $\gamma$ is Euler's constant.

4. **Twisted Dirac operator, fractional determinant and eta invariant (Theorem 4).** For $n\ge0$ put
   $$
   b_n:=1+\frac n2,\qquad d_n:=\frac{n^2}{4}\qquad (0\le d_n<b_n^2),
   \tag{0.14}
   $$
   and
   $$
   Z_n(s):=\operatorname{Tr}'(\mathcal D_n^2)^{-s}
   =2\sum_{m=1}^{\infty}(2m+n)\bigl[m(m+n)\bigr]^{-s}
   =4\sum_{j=0}^{\infty}p_j(s)\,d_n^{\,j}\,\zeta_H(2s+2j-1,b_n).
   \tag{0.15}
   $$
   This continues meromorphically to $\mathbb C$ with a unique simple pole at $s=1$ of residue $2$, is regular at $0$ with
   $$
   Z_n(0)=-n-\frac13,
   \tag{0.16}
   $$
   and
   $$
   Z_n'(0)=8\zeta_H'(-1,b_n)-4d_n\psi(b_n)+2d_n^2\zeta_H(3,b_n)
   +4\sum_{j=3}^{\infty}\frac{d_n^{\,j}}{j}\,\zeta_H(2j-1,b_n).
   \tag{0.17}
   $$
   For the fractional Dirac operator $|\mathcal D_n|^\alpha$ one has
   $$
   \zeta_{|\mathcal D_n|^\alpha}(w)=Z_n\!\Bigl(\frac{\alpha w}{2}\Bigr),
   \tag{0.18}
   $$
   a unique simple pole at $w=2/\alpha$ of residue $4/\alpha$, value $Z_n(0)=-n-\frac13$ at $0$, and
   $$
   \log\det\nolimits_\zeta|\mathcal D_n|^\alpha=-\frac{\alpha}{2}Z_n'(0),
   \qquad
   \log\frac{\det_\zeta(|\mathcal D_n|^\alpha)_{R^2g_0}}{\det_\zeta(|\mathcal D_n|^\alpha)_{g_0}}
   =\alpha\Bigl(n+\frac13\Bigr)\log R,
   \tag{0.19}
   $$
   with small-$t$ heat trace
   $$
   \operatorname{Tr}'e^{-t|\mathcal D_n|^\alpha}
   =\frac{4}{\alpha}\Gamma\!\Bigl(\frac2\alpha\Bigr)t^{-2/\alpha}
   +\sum_{k=0}^{N}\frac{(-1)^k}{k!}\,Z_n\!\Bigl(-\frac{k\alpha}{2}\Bigr)t^k
   +O(t^{N+1}).
   \tag{0.20}
   $$
   The spectral eta function including the reduced definition is
   $$
   \eta_n(w):=\sum_{\lambda\ne0}\operatorname{sgn}(\lambda)|\lambda|^{-w}\equiv0,
   \qquad
   \xi_n:=\frac{\eta_n(0)+\dim\ker\mathcal D_n}{2}=\frac n2,
   \qquad
   |\operatorname{ind}(\mathcal D_n^+)|=n .
   \tag{0.21}
   $$
   At $n=0$, (0.15) reduces to $Z_0(s)=4\zeta_R(2s-1)$ and $\log|\det_\zeta\mathcal D_0|=4\log A_G-\frac13$, the archived $S^2$ value [A3]. At $n=1$ one obtains the exact duality $Z_1(s)=2\zeta_0^{\mathrm{primed}}(s)$ with the unfluxed scalar Laplacian, hence $\log|\det_\zeta\mathcal D_1|=\log\det'_\zeta(-\Delta_{S^2})=1.16168457480180371685\ldots$.

5. **Explicit numerical values** (from `verify.py`):
   $$
   \begin{array}{c|c|c|c}
   n & \zeta_n'(0)\ (\text{scalar}) & \log\det_\zeta A_n & \log|\det_\zeta\mathcal D_n|\\ \hline
   0\ (\text{scalar primed}) & -1.16168457480180 & 1.16168457480180 & 0.66168457480180\\
   1 & 0.355705891185950 & -0.355705891185950 & 1.16168457480180\\
   2 & -0.291882797769805 & 0.291882797769805 & 1.27539021368191\\
   3 & -0.798268825513882 & 0.798268825513882 & 1.17270052823753\\
   4 & -1.25327783197947 & 1.25327783197947 & 0.919282552986022\\
   5 & -1.68181605509673 & 1.68181605509673 & 0.550146821163466\\
   6 & -2.09424076888714 & 2.09424076888714 & 0.087081748577182
   \end{array}
   \tag{0.22}
   $$

---

## 1. Geometry, monopole bundles and exact spectra

### 1.1 The round two-sphere and the bundles $L_n$

Let $S^2=\{x\in\mathbb R^3:|x|=1\}$ with the round metric $g_0$ of sectional curvature $1$. Then
$$
\operatorname{Area}(S^2,g_0)=4\pi,\qquad R=2,\qquad \operatorname{Ric}=g_0.
\tag{1.1}
$$
A unitary line bundle $L\to S^2$ is classified by $c_1(L)\in H^2(S^2;\mathbb Z)\cong\mathbb Z$. We denote by $L_n$ the class with $c_1(L_n)=n$, and choose on it a unitary connection with curvature $F_n$ satisfying (0.1). On a fixed line bundle all unitary connections differ by a closed $1$-form, and $H^1(S^2)=0$, so they are gauge equivalent; $A_n$ is therefore independent of the chosen representative up to unitary equivalence.

For $n=0$, $L_0$ is the trivial bundle and $A_0=-\Delta_{S^2}$. For $n\ge1$, $A_n$ is strictly positive; this is proved below from its spectrum.

### 1.2 Scalar monopole spectrum

**Lemma 1 (spectrum of $A_n$).** For $n\ge0$, the spectrum of $A_n=\nabla_n^*\nabla_n$ is
$$
\Lambda_j^{(n)}=j(j+1)-\frac{n^2}{4},\qquad j=\frac n2,\frac n2+1,\frac n2+2,\ldots,
\qquad \text{multiplicity } 2j+1.
\tag{1.2}
$$
Equivalently, with $k=j-n/2\in\mathbb Z_{\ge0}$,
$$
\Lambda_k^{(n)}=k^2+(n+1)k+\frac n2,\qquad \text{multiplicity }2k+n+1.
\tag{1.3}
$$
For $n\ge1$ the lowest level is $\Lambda_0^{(n)}=n/2>0$, with multiplicity $n+1$; for $n=0$ the lowest level is $k=0$ with eigenvalue $0$ and multiplicity $1$ (the constants).

**Proof.** Identify $S^2\cong SU(2)/U(1)$, where $U(1)\subset SU(2)$ is the maximal torus of diagonal matrices $T_\theta=\operatorname{diag}(e^{i\theta},e^{-i\theta})$. The round metric of area $4\pi$ is the quotient metric induced from the round $S^3$ of radius $2$ (the Hopf fibration); in this normalisation the $SU(2)$ Casimir $C_{SU(2)}$ equals the horizontal Laplacian on right-$T_\theta$-invariant functions, with eigenvalues $j(j+1)$ and multiplicity $2j+1$, $j\in\mathbb Z_{\ge0}$ (the standard spherical-harmonic spectrum, which fixes the normalisation). On functions $f:SU(2)\to\mathbb C$ of right $T_\theta$-weight $\mu\in\frac12\mathbb Z$ the vertical and horizontal Laplacians add up to the Casimir, so
$$
-\Delta_{\mathrm{hor}}f=\bigl(C_{SU(2)}-\mu^2\bigr)f,
\tag{1.4}
$$
where $C_{SU(2)}$ acts as the Casimir eigenvalue $j(j+1)$ on the spin-$j$ representation $V_j$.

A section of $L_n$ is a function $f$ on $SU(2)$ satisfying $f(gT_\theta)=e^{-in\theta/2}f(g)$ (the weight $n/2$ is the character of the associated line bundle of degree $n$: the fundamental weight $\mu=\frac12$ gives the Hopf line bundle of degree $1$; replacing $n$ by $-n$ does not change the spectrum). By the Peter–Weyl theorem,
$$
L^2(SU(2))=\widehat{\bigoplus}_{j\in\frac12\mathbb Z_{\ge0}}V_j\otimes V_j^* .
$$
Fixing the right $T_\theta$-weight $\mu=n/2$ leaves in $V_j^*$ its one-dimensional weight space whenever $j\ge|n|/2$ and $j-|n|/2\in\mathbb Z_{\ge0}$, and fixes it canonically up to phase. Hence the space of sections of $L_n$ decomposes, as a left $SU(2)$-module, as
$$
\Gamma(L_n)\cong\widehat{\bigoplus}_{j\ge|n|/2,\ j-|n|/2\in\mathbb Z_{\ge0}} V_j ,
\tag{1.5}
$$
each $V_j$ occurring once. By (1.4) the Laplacian acts on $V_j$ by $j(j+1)-n^2/4$, and its multiplicity is $\dim V_j=2j+1$. This proves (1.2); (1.3) follows by substituting $j=k+n/2$:
$$
\Bigl(k+\frac n2\Bigr)\Bigl(k+\frac n2+1\Bigr)-\frac{n^2}{4}
=k^2+(n+1)k+\frac n2 .
\tag{1.6}
$$
Finally, $\Lambda_{k+1}^{(n)}-\Lambda_k^{(n)}=2k+n+2>0$, and $\Lambda_0^{(n)}=n/2$, giving the gap statement for $n\ge1$. $\square$

**Remark 1.1.** Formula (1.2) is the standard scalar monopole-harmonic spectrum (Wu–Yang). The Peter–Weyl proof above is included to fix the normalisation and the role of the $n=0$ calibration; the spectrum is also independently checked against the heat-kernel coefficient $\zeta_0(0)=-2/3$ and the Weyl law in `verify.py`.

### 1.3 Twisted Dirac spectrum

Let $\mathcal D_n$ be the self-adjoint Dirac operator on $S^2$ twisted by $(L_n,\nabla_n)$. On the round two-sphere the spinor bundle splits into chiral line bundles $S^+\oplus S^-$ with $S^\pm\otimes L_n\cong L_{n\pm1}$ (the degree signs depend on orientation; we fix the labelling so that $S^+\otimes L_n\cong L_{n+1}$ and $S^-\otimes L_n\cong L_{n-1}$). The standard twisted Lichnerowicz–Weitzenböck formula on a round surface reads
$$
\mathcal D_n^2=\nabla_{L_n}^*\nabla_{L_n}+\frac R4+\operatorname{Cliff}(F_n),
\tag{1.7}
$$
where the curvature term acts by $\pm n/2$ on the two chiral summands (since $F_n=(n/2)\,d\mathrm{vol}_{g_0}$ in our normalisation) and the rough Laplacian on the chiral line bundle $L_{n\pm1}$ is $A_{n\pm1}$. With $R/4=1/2$ this gives
$$
\mathcal D_n^2\big|_{L_{n+1}}=A_{n+1}+\frac{n+1}{2},
\qquad
\mathcal D_n^2\big|_{L_{n-1}}=A_{n-1}-\frac{n-1}{2}.
\tag{1.8}
$$
(Here $A_{-1}=A_1$ by complex conjugation.)

**Lemma 2 (spectrum of $\mathcal D_n$).** For $n\ge0$, the kernel of $\mathcal D_n$ has dimension $n$ (empty for $n=0$) and lies in one chirality. The non-zero eigenvalues are
$$
\pm\sqrt{m(m+n)},\qquad m=1,2,\ldots,
\tag{1.9}
$$
and for either sign the multiplicity is $2m+n$. Equivalently, the non-zero spectrum of $\mathcal D_n^2$ has eigenvalue $m(m+n)$ with total multiplicity $2(2m+n)$.

**Proof.** Insert (1.2) with $n\mapsto n+1$ into the first identity of (1.8). For $k\ge0$ the eigenvalue is
$$
k^2+(n+2)k+\frac{n+1}{2}+\frac{n+1}{2}
=k^2+(n+2)k+n+1=(k+1)(k+n+1).
$$
Writing $m=k+1\ge1$ gives $m(m+n)$, with multiplicity $2k+n+2=2m+n$. For the second identity of (1.8), (1.2) with $n\mapsto n-1$ ($n\ge1$; for $n=0$ use $A_{-1}=A_1$) gives
$$
k^2+nk+\frac{n-1}{2}-\frac{n-1}{2}=k(k+n).
$$
For $k=0$ this is zero, with multiplicity $2\cdot0+n=n$; for $k=m\ge1$ it is $m(m+n)$ with multiplicity $2m+n$. The two chiralities therefore have the same non-zero spectrum (as they must, since $\mathcal D_n$ maps one to the other), while the kernel sits entirely in the second chirality of dimension $n$. The case $n=0$ is included: $A_{-1}=A_1$ and the first identity gives $(k+1)^2$ with multiplicity $2k+2=2m$ ($m=k+1$), matching the archived Dirac spectrum on $S^2$ [A3]. $\square$

**Remark 1.2.** The non-zero spectrum is symmetric under $\lambda\mapsto-\lambda$ with equal multiplicities, and the first non-zero absolute value is $\mu_1^{(n)}=\sqrt{n+1}$ (at $m=1$). Also $Z_n(0)=-n-\frac13$ below complies with the Fredholm index of absolute value $n$ and the heat coefficient $a_2=-1/3$ of the twisted Dirac Laplacian: $\zeta_{\mathcal D_n^2}(0)=a_2-\dim\ker\mathcal D_n$.

Together, Lemma 1 and Lemma 2 prove **Theorem 1** of §0.

---

## 2. Hurwitz-series lemma and scalar monopole zeta functions

We use the standard Hurwitz zeta function $\zeta_H(w,a)=\sum_{k=0}^{\infty}(k+a)^{-w}$ ($a>0$), meromorphic with a single simple pole at $w=1$:
$$
\zeta_H(w,a)=\frac1{w-1}-\psi(a)+O(w-1),\qquad
\zeta_H(-m,a)=-\frac{B_{m+1}(a)}{m+1},
\tag{2.1}
$$
and the special derivative value $\zeta_H'(0,a)=\log\Gamma(a)-\frac12\log(2\pi)$ (DLMF §25.11). We also write
$$
p_j(s):=\frac{(s)_j}{j!}=\frac{\Gamma(s+j)}{\Gamma(s)\,j!},\qquad p_0=1.
\tag{2.2}
$$

**Lemma 3 (Hurwitz-series representation).** Let $a>0$ and $0\le c<a^2$, and define for $\operatorname{Re}s>1$
$$
G_{a,c}(s):=\sum_{k=0}^{\infty}(k+a)\bigl((k+a)^2-c\bigr)^{-s}.
\tag{2.3}
$$
Then
$$
G_{a,c}(s)=\sum_{j=0}^{\infty}p_j(s)\,c^j\,\zeta_H(2s+2j-1,a).
\tag{2.4}
$$
The right-hand side converges locally uniformly on $\mathbb C$ away from the pole of the $j=0$ term and gives a meromorphic continuation of $G_{a,c}$ to all of $\mathbb C$, with a unique simple pole at $s=1$ of residue $1/2$; all apparent poles at $s=1-j$ ($j\ge1$) cancel. At $s=0$ and $s=0$ derivative one has
$$
G_{a,c}(0)=\zeta_H(-1,a)+\frac c2,
\tag{2.5}
$$
$$
G_{a,c}'(0)=2\zeta_H'(-1,a)-c\psi(a)+\frac{c^2}{2}\zeta_H(3,a)
+\sum_{j=3}^{\infty}\frac{c^j}{j}\,\zeta_H(2j-1,a).
\tag{2.6}
$$

**Proof.** For $\operatorname{Re}s>1$ and $k\ge0$,
$$
\frac{c}{(k+a)^2}\le\frac{c}{a^2}<1,
$$
so the binomial series
$$
\Bigl(1-\frac{c}{(k+a)^2}\Bigr)^{-s}
=\sum_{j=0}^{\infty}p_j(s)\,\frac{c^j}{(k+a)^{2j}}
\tag{2.7}
$$
converges absolutely (uniformly for $s$ in compact sets, since $|p_j(s)|\le C_K j^{\max(\operatorname{Re}s,0)-1}$). Multiplying by $(k+a)^{1-2s}$ and summing over $k\ge0$ is justified by absolute convergence for $\operatorname{Re}s>1$, and yields (2.4) because $\sum_{k\ge0}(k+a)^{-(2s+2j-1)}=\zeta_H(2s+2j-1,a)$.

For the continuation, write (2.4) as the $j=0$ term plus the $j\ge1$ sum. The $j=0$ term has the simple pole $\zeta_H(2s-1,a)$ at $s=1$, with $\zeta_H(2s-1,a)\sim(2s-2)^{-1}=\frac1{2(s-1)}$, so its residue is $1/2$. For $j\ge1$, the only possible pole of $\zeta_H(2s+2j-1,a)$ is at $s=1-j$; but $p_j(s)=\frac1{j!}\prod_{r=0}^{j-1}(s+r)$ has a simple zero at $s=1-j$ (the factor $s+j-1$), so the product is entire. On a compact $K\subset\mathbb C$ and for $j$ large enough that $\operatorname{Re}(2s+2j-1)\ge2$ on $K$,
$$
|\zeta_H(2s+2j-1,a)|
\le \sum_{k=0}^{\infty}(k+a)^{-2j+O(1)}
\le C_K\,a^{-2j}
\tag{2.8}
$$
(using $a\ge a_0>0$; here $a\ge1$ in all concrete applications, and $a=3/2$ for the $n=0$ primed check). Since $|p_j(s)|\le C_K j^{M_K}$ and $c/a^2<1$, the $j\ge1$ series converges locally uniformly on $\mathbb C$. This proves the meromorphic continuation and the pole statement.

For (2.5) set $s=0$ in (2.4). The $j=0$ term is $\zeta_H(-1,a)$. The $j=1$ term is
$$
p_1(s)c\,\zeta_H(1+2s,a)=c\,s\Bigl(\frac1{2s}-\psi(a)+O(s)\Bigr)=\frac c2-c\psi(a)s+O(s^2),
\tag{2.9}
$$
whose value at $0$ is $c/2$. For $j\ge2$, $p_j(0)=0$ and $\zeta_H(2j-1,a)$ is finite (argument $2j-1\ge3$), so all vanish at $s=0$; this gives (2.5).

For (2.6), differentiate termwise (justified by the local uniform convergence and the bound (2.8) with a derivative bound $\partial_sp_j(s)=O(j^{M_K})$):
* $j=0$: derivative of $\zeta_H(2s-1,a)$ at $0$ is $2\zeta_H'(-1,a)$.
* $j=1$: from (2.9), derivative is $-c\psi(a)$.
* $j=2$: $p_2(s)=s(s+1)/2$ has $p_2'(0)=1/2$, and $\zeta_H(2s+3,a)$ is regular at $0$ with value $\zeta_H(3,a)$; contribution $\frac{c^2}{2}\zeta_H(3,a)$.
* $j\ge3$: $p_j'(0)=1/j$ and the Hurwitz factor is regular at $0$; contribution $\frac{c^j}{j}\zeta_H(2j-1,a)$.

This proves (2.6). $\square$

### 2.1 Proof of Theorem 2

For $n\ge1$, formula (0.3) gives $2k+n+1=2(k+a_n)$ and
$$
\Lambda_k^{(n)}=(k+a_n)^2-c_n,\qquad a_n=\frac{n+1}{2},\quad c_n=\frac{n^2+1}{4}.
\tag{2.10}
$$
Notice that $a_n^2-c_n=\frac{(n+1)^2-(n^2+1)}4=\frac n2>0$, so $c_n<a_n^2$ for all $n\ge1$ (and $c_n\ge0$). Hence Lemma 3 applies with $a=a_n,c=c_n$, and
$$
\zeta_n(s)=\sum_{k\ge0}(2k+n+1)(\Lambda_k^{(n)})^{-s}=2G_{a_n,c_n}(s),
\tag{2.11}
$$
which is exactly (0.6). The pole statement and residue $2\cdot\frac12=1$ follow from Lemma 3. The value at zero is
$$
\zeta_n(0)=2G_{a_n,c_n}(0)=2\zeta_H(-1,a_n)+c_n.
\tag{2.12}
$$
Using $\zeta_H(-1,a)=-\frac12B_2(a)=-\frac12(a^2-a+\frac16)$, we compute
$$
2\zeta_H(-1,a_n)+c_n
=-\Bigl(a_n^2-a_n+\frac16\Bigr)+c_n.
$$
Now $a_n=(n+1)/2$ and $c_n=(n^2+1)/4$, so
$$
a_n^2=\frac{n^2+2n+1}{4},\qquad a_n^2-a_n=\frac{n^2+2n+1-2n-2}{4}=\frac{n^2-1}{4};
$$
hence
$$
2\zeta_H(-1,a_n)+c_n
=-\frac{n^2-1}{4}-\frac16+\frac{n^2+1}{4}
=\frac{2}{4}-\frac16=\frac12-\frac16=\frac13,
\tag{2.13}
$$
which is (0.7). Finally, by (2.6),
$$
\zeta_n'(0)=2G_{a_n,c_n}'(0)
=4\zeta_H'(-1,a_n)-2c_n\psi(a_n)+c_n^2\zeta_H(3,a_n)
+2\sum_{j=3}^{\infty}\frac{c_n^j}{j}\zeta_H(2j-1,a_n),
$$
which is (0.8). The series converges absolutely like $\sum_j(c_n/a_n^2)^j j^{-1}$ with $c_n/a_n^2=\frac{n^2+1}{(n+1)^2}<1$. $\square$

**Remark 2.1 (the $n=0$ check).** Setting $a=\frac32,c=\frac14$ in Lemma 3 gives the primed scalar Laplacian on the unfluxed sphere: $\zeta_0(s)=2\sum_{k\ge1}(k+\frac12)[(k+\frac12)^2-\frac14]^{-s}=2\sum_{k\ge1}(k+\frac12)[k(k+1)]^{-s}$. Then $2\zeta_H(-1,\frac32)+\frac14=-\frac{11}{12}+\frac14=-\frac23$, and (2.6) reproduces term-by-term the archived representation of $\zeta_0'(0)$ in [A1, Lemma 5.1]; numerically $\zeta_0'(0)=-1.16168457480180371685\ldots$. This special case is not counted as new; it serves as a calibration of all normalisations.

---

## 3. Fractional spectral Laplacian, determinant and locality

### 3.1 Proof of Theorem 3

For $\alpha>0$, the spectral fractional power $A_n^\alpha$ has eigenvalues $(\Lambda_k^{(n)})^\alpha$ with the same multiplicities, hence
$$
\zeta_{n,\alpha}(w)=\operatorname{Tr}(A_n^\alpha)^{-w}
=\sum_{k\ge0}d_k^{(n)}(\Lambda_k^{(n)})^{-\alpha w}
=\zeta_n(\alpha w).
\tag{3.1}
$$
This immediately gives the meromorphic continuation from Theorem 2: since $\zeta_n$ has a unique simple pole at $s=1$ with residue $1$, $\zeta_{n,\alpha}$ has a unique simple pole at $w=1/\alpha$ with residue $1/\alpha$, and is regular at $w=0$ with $\zeta_{n,\alpha}(0)=\zeta_n(0)=1/3$. Its derivative at $0$ is $\zeta_{n,\alpha}'(0)=\alpha\zeta_n'(0)$. Since $\log\det_\zeta A_n^\alpha=-\zeta_{n,\alpha}'(0)$ and $\log\det_\zeta A_n=-\zeta_n'(0)$, we get (0.10).

For the constant Weyl rescaling, let $g_R=R^2g_0$ ($R>0$). On the round sphere of radius $R$, lengths scale by $R$ and all eigenvalues of a Laplace-type operator of order $2$ scale by $R^{-2}$; this follows from the explicit spectrum (1.2) since the Casimir normalization scales as $j(j+1)\mapsto R^{-2}j(j+1)$ and the connection curvature term $n^2/4$ likewise scales by $R^{-2}$ (the topological flux $n$ is unchanged). Equivalently, $A_n^{g_R}=R^{-2}A_n^{g_0}$ in the natural unitary identification of the bundles. Therefore
$$
\zeta_{n,\alpha}^{g_R}(w)=R^{2\alpha w}\zeta_{n,\alpha}^{g_0}(w),
\qquad
\zeta_{n,\alpha}^{g_R}(0)=\zeta_{n,\alpha}^{g_0}(0),
\tag{3.2}
$$
and differentiating at $w=0$ gives
$$
\log\frac{\det_\zeta (A_n^\alpha)_{R^2g_0}}{\det_\zeta (A_n^\alpha)_{g_0}}
=-2\alpha\,\zeta_{n,\alpha}^{g_0}(0)\log R
=-\frac{2\alpha}{3}\log R .
\tag{3.3}
$$
This proves (0.11).

For the heat trace, recall the standard Mellin inversion formula for a positive elliptic pseudodifferential operator of order $2\alpha$ on the closed surface $S^2$:
$$
\operatorname{Tr}e^{-tA_n^\alpha}
=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(w)\zeta_{n,\alpha}(w)\,t^{-w}\,dw,
\qquad c>\frac1\alpha.
\tag{3.4}
$$
The integrand is analytic in the strip $-N-1<\operatorname{Re}w<c$ except for the simple pole of $\zeta_{n,\alpha}$ at $w=1/\alpha$ and the poles of $\Gamma$ at $w=0,-1,\ldots,-N$. (The explicit representation (0.6) shows that $\zeta_n$ has polynomial growth in vertical strips, so the contour shift is justified; this is also the standard theorem for zeta functions of elliptic operators.) Shifting the contour to $\operatorname{Re}w=-N-1$ and collecting residues gives
$$
\operatorname{Tr}e^{-tA_n^\alpha}
=\Gamma\!\Bigl(\frac1\alpha\Bigr)\frac{1}{\alpha}\,t^{-1/\alpha}
+\sum_{k=0}^{N}\frac{(-1)^k}{k!}\zeta_n(-\alpha k)\,t^k
+O(t^{N+1}),
\tag{3.5}
$$
where we used the residue of $\zeta_{n,\alpha}$ at $1/\alpha$ and the standard residues $\operatorname{Res}_{w=-k}\Gamma(w)=(-1)^k/k!$. Since $\Gamma(1/\alpha)/\alpha=\Gamma(1+1/\alpha)$, this is (0.12). The leading term is $\Gamma(1+1/\alpha)t^{-1/\alpha}$; the constant term is $\zeta_n(0)=1/3$. The coefficient of $t$ is $-\zeta_n(-\alpha)$, etc.

### 3.2 Spectral dimension, locality and the zero-flux jump

Define the small-$t$ spectral dimension by $d_s:=-2\lim_{t\downarrow0}\log\operatorname{Tr}e^{-tA_n^\alpha}/\log t$. Equation (0.12) gives $d_s=2/\alpha$ for every $n\ge1$. The leading coefficient $\Gamma(1+1/\alpha)$ and the constant term $\zeta_n(0)=1/3$ are independent of $n$. This is consistent with the local heat-kernel formula for a rank-one connection Laplacian on a closed surface: the first two Seeley–DeWitt coefficients are
$$
a_0=\frac{\operatorname{Area}}{4\pi}=1,\qquad
a_2=\frac{1}{4\pi}\int_{S^2}\frac R6\,dA=\frac{1}{4\pi}\cdot\frac{2}{6}\cdot4\pi=\frac13,
\tag{3.6}
$$
neither of which involves the curvature $F_n$ of the line bundle. Thus the local heat coefficients at $t^{-1/\alpha}$ and $t^0$ cannot detect the flux; the flux dependence of $\log\det_\zeta A_n^\alpha$ displayed in (0.22) is a genuinely global spectral invariant.

For $n=0$ the kernel is one-dimensional (constants). With the zero mode omitted, the primed heat trace is $\operatorname{Tr}'e^{-tA_0^\alpha}=\operatorname{Tr}e^{-tA_0^\alpha}-1$, hence
$$
\operatorname{Tr}'e^{-tA_0^\alpha}
=\Gamma\!\Bigl(1+\frac1\alpha\Bigr)t^{-1/\alpha}-\frac23+O(t).
\tag{3.7}
$$
Similarly $\zeta_0^{\mathrm{primed}}(0)=-2/3$ and the constant-Weyl exponent is
$$
-2\alpha\zeta_0^{\mathrm{primed}}(0)=\frac{4\alpha}{3}.
\tag{3.8}
$$
Comparison with the $n\ge1$ values gives:
$$
\zeta_n(0)-\zeta_0^{\mathrm{primed}}(0)=\frac13-\Bigl(-\frac23\Bigr)=1,
\qquad
\Bigl(-\frac{2\alpha}{3}\Bigr)-\frac{4\alpha}{3}=-2\alpha,
\tag{3.9}
$$
and the jump is exactly accounted for by the single constant zero mode of $A_0$. In particular, because the flux is quantized ($n\in\mathbb Z$), there is no continuous limit $n\to0$ of non-zero-flux determinants: every non-zero flux changes the sign of the constant-Weyl anomaly.

### 3.3 Explicit $n=1$ scalar determinant

For $n=1$ we have $a_1=1$, $c_1=1/2$. Since $\zeta_H(w,1)=\zeta_R(w)$ and $\psi(1)=-\gamma$, formula (0.8) becomes
$$
\zeta_1'(0)=4\zeta_R'(-1)+\gamma+\frac{\zeta_R(3)}{4}
+2\sum_{j=3}^{\infty}\frac{\zeta_R(2j-1)}{j\,2^j}.
\tag{3.10}
$$
Using $\zeta_R'(-1)=\frac1{12}-\log A_G$ gives (0.13). Consequently
$$
\log\det\nolimits_\zeta A_1
=4\log A_G-\frac13-\gamma-\frac{\zeta_R(3)}4
-2\sum_{j=3}^{\infty}\frac{\zeta_R(2j-1)}{j\,2^j}
=-0.35570589118594959192\ldots
\tag{3.11}
$$
The series converges geometrically (terms bounded by $2^{-j}\zeta_R(2j-1)/j=O(2^{-j}/j)$), so this is an explicit convergent formula for the determinant.

**Corollary 3.1 (first heat coefficient at $n=1,\alpha=1$).** For $A_1$ one has $\zeta_1(-1)=-\frac1{40}$, so the small-$t$ expansion (0.12) at $n=1,\alpha=1$ reads
$$
\operatorname{Tr}e^{-tA_1}=\frac1t+\frac13+\frac{t}{40}+O(t^2).
\tag{3.12}
$$
Indeed, evaluating the analytic continuation (0.6) at $s=-1$ (the $j=2$ term has a removable pole with limit $-c^2/4$, while all $j\ge3$ terms vanish at $s=-1$) gives
$$
G_{1,1/2}(-1)=\zeta_H(-3,1)-c\,\zeta_H(-1,1)-\frac{c^2}{4}
=\frac1{120}+\frac1{24}-\frac1{16}=-\frac1{80},
\tag{3.13}
$$
so $\zeta_1(-1)=2G_{1,1/2}(-1)=-\frac1{40}$; the coefficient of $t$ in (0.12) is $-\zeta_1(-1)=\frac1{40}$. (The same number is verified numerically in `verify.py` against the direct heat trace.)

---

## 4. Twisted Dirac operator in the monopole background

### 4.1 Proof of Theorem 4

From Lemma 2, the non-zero squared Dirac eigenvalues are $m(m+n)$, with total multiplicity $2(2m+n)$ for $m\ge1$; hence (0.15):
$$
Z_n(s)=\operatorname{Tr}'(\mathcal D_n^2)^{-s}
=2\sum_{m=1}^{\infty}(2m+n)\bigl[m(m+n)\bigr]^{-s}.
\tag{4.1}
$$
Write
$$
m(m+n)=\Bigl(m+\frac n2\Bigr)^2-\frac{n^2}{4}.
$$
Putting $m=1+k$, $k\ge0$, $b_n=1+\frac n2$, $d_n=\frac{n^2}{4}$, we have $m+\frac n2=k+b_n$ and $2m+n=2(m+\frac n2)=2(k+b_n)$. Therefore
$$
Z_n(s)=4\sum_{k=0}^{\infty}(k+b_n)\bigl((k+b_n)^2-d_n\bigr)^{-s}
=4G_{b_n,d_n}(s)
\tag{4.2}
$$
by Lemma 3, provided $0\le d_n<b_n^2$, which holds since $b_n^2-d_n=1+n>0$. The representation (0.15), meromorphic continuation, pole at $s=1$ with residue $4\cdot\frac12=2$, and formulas (0.16)–(0.17) follow directly from Lemma 3:
$$
Z_n(0)=4\Bigl(\zeta_H(-1,b_n)+\frac{d_n}{2}\Bigr)=4\zeta_H(-1,b_n)+2d_n.
\tag{4.3}
$$
Using $\zeta_H(-1,b)=-\frac12B_2(b)$, and $b_n=1+\frac n2$, $d_n=\frac{n^2}{4}$,
$$
Z_n(0)=-2\Bigl(b_n^2-b_n+\frac16\Bigr)+2d_n
=-2\Bigl(1+n+\frac{n^2}{4}-1-\frac n2+\frac16\Bigr)+\frac{n^2}{2}
=-n-\frac13.
$$
The derivative formula (0.17) is the specialization of (2.6) multiplied by $4$.

For the fractional absolute Dirac operator $|\mathcal D_n|^\alpha$ (eigenvalues $(m(m+n))^{\alpha/2}$), the zeta function is
$$
\zeta_{|\mathcal D_n|^\alpha}(w)=\operatorname{Tr}'|\mathcal D_n|^{-\alpha w}
=Z_n\!\Bigl(\frac{\alpha w}{2}\Bigr).
\tag{4.4}
$$
Hence its only pole is that of $Z_n$ at $\alpha w/2=1$, i.e. $w=2/\alpha$, with residue $(2/\alpha)\cdot2=4/\alpha$. Its value at zero is $Z_n(0)=-n-\frac13$ and its derivative at zero is $(\alpha/2)Z_n'(0)$, giving the first identity in (0.19). Under $g_0\mapsto R^2g_0$, the Dirac operator scales by $R^{-1}$ (from the explicit spectrum (1.9), $m(m+n)\mapsto R^{-2}m(m+n)$), so $|\mathcal D_n|^\alpha$ scales by $R^{-\alpha}$. Thus $\zeta_{|\mathcal D_n|^\alpha}^{g_R}(w)=R^{\alpha w}\zeta^{g_0}(w)$ and
$$
\log\frac{\det_\zeta(|\mathcal D_n|^\alpha)_{R^2g_0}}{\det_\zeta(|\mathcal D_n|^\alpha)_{g_0}}
=-\alpha\,\zeta_{|\mathcal D_n|^\alpha}^{g_0}(0)\log R
=\alpha\Bigl(n+\frac13\Bigr)\log R,
$$
which proves (0.19). The heat expansion (0.20) is obtained by the same Mellin contour shift as in §3.1: the leading term is $\Gamma(2/\alpha)\cdot(4/\alpha)= \frac4\alpha\Gamma(2/\alpha)$ times $t^{-2/\alpha}$, and the residue at $w=-k$ gives $\frac{(-1)^k}{k!}Z_n(-k\alpha/2)t^k$. The spectral dimension of $|\mathcal D_n|^\alpha$ is $4/\alpha$.

Finally, because the non-zero spectrum of $\mathcal D_n$ is symmetric ($\pm\sqrt{m(m+n)}$ with equal multiplicities), the eta function $\eta_n(w)=\sum_{\lambda\ne0}\operatorname{sgn}(\lambda)|\lambda|^{-w}$ vanishes identically for $\operatorname{Re}w>1$, hence for all $w$ by analytic continuation. The kernel has dimension $n$ in one chirality, so $\xi_n=(\eta_n(0)+n)/2=n/2$ and $|\operatorname{ind}(\mathcal D_n^+)|=n$. The same symmetry makes the fractional eta function $\operatorname{Tr}'(\operatorname{sgn}\mathcal D_n|\mathcal D_n|^{-\alpha w})$ identically zero; the whole spectral asymmetry is in the kernel. $\square$

### 4.2 Calibration identities at $n=0$ and $n=1$

At $n=0$ we have $b_0=1,d_0=0$ and (0.15) gives
$$
Z_0(s)=4\zeta_H(2s-1,1)=4\zeta_R(2s-1).
\tag{4.5}
$$
Thus $Z_0(0)=4\zeta_R(-1)=-\frac13$, $Z_0'(0)=8\zeta_R'(-1)$, and
$$
\log|\det\nolimits_\zeta\mathcal D_0|
=-\frac12 Z_0'(0)=-4\zeta_R'(-1)
=4\log A_G-\frac13=0.66168457480180371685\ldots,
\tag{4.6}
$$
in exact agreement with the archived $S^2$ Dirac determinant [A3]. At $n=1$, $b_1=\frac32,d_1=\frac14$, while the primed scalar Laplacian on the unfluxed sphere has $a=\frac32,c=\frac14$ in Lemma 3. Therefore
$$
Z_1(s)=4G_{3/2,1/4}(s)=2\zeta_0^{\mathrm{primed}}(s),
\tag{4.7}
$$
and
$$
\log|\det\nolimits_\zeta\mathcal D_1|
=-\frac12 Z_1'(0)=-\zeta_0^{\mathrm{primed}\,\prime}(0)
=\log\det\nolimits_\zeta(-\Delta_{S^2})_{\mathrm{primed}}
=1.16168457480180371685\ldots .
\tag{4.8}
$$
This is a genuine isospectral identity between the non-zero squared Dirac spectrum at flux $2\pi$ and two copies of the non-constant scalar Laplacian spectrum on $S^2$:
$$
\operatorname{spec}'(\mathcal D_1^2)=\bigl\{m(m+1)\text{ with total multiplicity }2(2m+1)\bigr\}
=2\,\operatorname{spec}'(-\Delta_{S^2}).
\tag{4.9}
$$

---

## 5. Numerical verification

The deterministic script `verify.py` (Python 3, `sympy` and `mpmath`, fixed precision `mp.mp.dps=80`, no randomness, no network) performs 202 checks and prints `ALL CHECKS PASSED`. It checks, among other things:

1. symbolic identities for the spectra, multiplicities, gaps and zeta values (0.7), (0.16);
2. the identities $p_j'(0)=1/j$ and the coefficients in (0.8), (0.17);
3. the Hurwitz representation (0.6), (0.15) against direct spectral sums in the convergence region ($s=3.5$ and $s=2.5$) for several $n$;
4. the derivative formulas (0.8), (0.17) against numerical differentiation of the analytic continuation at $s=0$;
5. the $n=0$ scalar formula against the archived expression, the $n=1$ closed series (3.10), and the Dirac $n=0,1$ calibration identities (4.6)–(4.8);
6. the pole residues $1,2$ of $\zeta_n,Z_n$ and $1/\alpha,4/\alpha$ of the fractional operators;
7. the fractional determinant law (0.10), the constant-Weyl exponents (0.11), (0.19) and the heat-trace constants in (0.12), (0.20) by direct spectral summation;
8. the symmetry of the Dirac non-zero spectrum and the eta/index statements (0.21);
9. high-precision numerical evaluation of the table (0.22).

All numerical checks serve only as corroboration; the analytic proofs are in §§2–4.

---

## 6. Scope, imported inputs, and what is not claimed

### 6.1 Imported classical inputs (not re-proved)

* The Peter–Weyl decomposition of $L^2(SU(2))$ and the Casimir eigenvalues $j(j+1)$; the identification $S^2\cong SU(2)/U(1)$ and the horizontal Laplacian formula (1.4).
* The standard scalar monopole-harmonic eigenvalues (Wu–Yang) — here re-derived in Lemma 1 to fix normalisation.
* The twisted Lichnerowicz–Weitzenböck formula (1.7)–(1.8) on the round two-sphere.
* The Hurwitz zeta function: meromorphic continuation, simple pole at $1$, values at non-positive integers via Bernoulli polynomials, $\psi(a)$ expansion, and $\zeta_H'(0,a)=\log\Gamma(a)-\frac12\log(2\pi)$ (DLMF §25.11–§25.12).
* Standard heat-kernel and zeta-determinant theory for positive elliptic (pseudo)differential operators, Mellin inversion and residues of $\Gamma$ (Seeley; Gilkey; Vassilevich).
* The special value $\zeta_R'(-1)=\frac1{12}-\log A_G$ with the Glaisher–Kinkelin constant $A_G$; Euler's constant $\gamma$.
* The Atiyah–Singer index theorem and the APS reduced eta invariant, used only for the interpretation of (0.21); the identity (0.21) itself is proved from the explicit spectrum.

### 6.2 Archived inputs (used only for normalisation/consistency checks)

* [A1] `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m2/report.md`, Lemma 5.1: the $n=0$ primed scalar Laplacian zeta representation and numerical value. Our Lemma 3 reduces to it at $a=\frac32,c=\frac14$; this special case is not claimed as new.
* [A2] `results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m4/report.md`: quantum flux quantization on $S^2$, $\int_{S^2}F=2\pi n$, and the fractional spectral multiplier framework in a fixed flux sector.
* [A3] `results/fractional_qft_string_findings_iv/swarm_smy52f1ow_m7/report.md`: the unfluxed $S^2$ Dirac spectrum $\pm k$ (multiplicity $2k$ for each sign) and the determinant $\log|\det_\zeta\mathcal D|=4\log A_G-\frac13$; our formulas reduce to these at $n=0$.
* The main volume `results/fractional_qft_string_findings.tex`, Part IV: the definition and scaling law of the spectral fractional Laplacian $A_h^s$ and the identity $\det'_\zeta(A_h^s)=(\det'_\zeta A_h)^s$ in the unprimed/critical context; we use it as the definitional background, not as a new input.
* `results/fractional_qft_string_findings_v/swarm_smy53ro7n_m4/report.md` and `.ultramath/smy53ro7n/m7/report.md` (round-sphere $P_s$ and $\mathbb{CP}^2$ GJMS/spectral determinants): context only; no formula from them is used in the proofs.

### 6.3 New content proved in this report

* All $n\ge1$ scalar monopole results: the spectrum (Lemma 1), the Hurwitz representation (0.6), the meromorphic continuation and pole structure, $\zeta_n(0)=1/3$ for all $n\ge1$, the derivative series (0.8), the fractional determinant law (0.10), the constant-Weyl exponent (0.11), the all-order heat-trace expansion (0.12), the spectral dimension and the sharp zero-flux jump (3.9), the explicit $n=1$ closed series (0.13) and the first heat coefficient (3.12).
* All $n\ge0$ twisted Dirac monopole results beyond the archived $n=0$ check: Lemma 2, formulas (0.15)–(0.21), the fractional Dirac determinant and Weyl law, the eta/index statement, and the $n=1$ duality (4.7)–(4.9).
* The numerical table (0.22) as a consequence of the exact formulas.

### 6.4 What is not claimed

* No claim of literature priority. The scalar monopole spectrum and the index theorem are classical; the explicit fractional zeta/determinant formulas and the zero-flux jump are the new statements proved here in this normalisation.
* No treatment of non-Abelian monopoles, interacting charged matter, dynamical gauge fields, or non-quantized flux (which does not define a line bundle on $S^2$).
* No non-round metrics beyond constant Weyl rescalings $g_0\mapsto R^2g_0$; no variation of the determinant with respect to the connection or the complex structure.
* No claim about Lorentzian reflection positivity, unitarity, or any physical interpretation; these are exact Euclidean spectral-geometric identities.
* No claim about reconstructing the full non-perturbative partition function; only the free one-loop spectral determinants of $A_n^\alpha$ and $|\mathcal D_n|^\alpha$ are computed.

---

## Short references (full list in `sources.md`)

[A1] Archived report `swarm_smy50crzj_m2`, *Exact zeta determinant, constant-Weyl anomaly, and spectral-fractional mismatch of the conformal fractional Laplacian $P_{1/2}$ on $S^2$*, Lemma 5.1.

[A2] Archived report `swarm_smy52f1ow_m4`, *Fractional Maxwell on the round two-sphere: magnetic-flux sectors, curved-space completions, and exact determinants*.

[A3] Archived report `swarm_smy52f1ow_m7`, *Curved-space zeta anomaly of fractional Dirac operators on round spheres*.

[WY] T. T. Wu and C. N. Yang, *Dirac monopole without strings: monopole harmonics*, Nucl. Phys. B **107** (1976), 365–380.

[DLMF] *NIST Digital Library of Mathematical Functions*, §§25.11–25.12 (Hurwitz zeta).

[G] P. B. Gilkey, *Invariance Theory, the Heat Equation and the Atiyah–Singer Index Theorem*, CRC Press, 1995.

[V] D. V. Vassilevich, *Heat kernel expansion: user's manual*, Phys. Rept. **388** (2003), 279–360.
