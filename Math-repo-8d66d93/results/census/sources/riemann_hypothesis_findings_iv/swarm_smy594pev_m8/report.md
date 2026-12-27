# The $\beta=2$ Poincaré–Lelong endpoint and the first-order renormalized finite part of the two-dimensional Riesz fractional Laplacian of $\log|\xi|$

**Status.** The Riemann Hypothesis is neither assumed nor proved. Every statement below is unconditional. This report is a follow-up to the accepted reports `smy578f5e/m1` (the two-dimensional Riesz fractional Laplacian of $\log|\xi|$) and `smy58ipnt/m5` (the critical weak-$L^p$ endpoint and the $\beta=1$ finite part). It settles the remaining endpoint $\beta=2$ explicitly left aside in the scope sections of both reports: it proves the distributional limit to the classical Poincaré–Lelong identity and determines the exact first-order renormalized finite part of the family as $\beta\to2^-$.

---

## 0. Summary

Identify $s=\sigma+it\in\mathbb C$ with $x=(\sigma,t)\in\mathbb R^2$, write $d^2s$ for planar Lebesgue measure, and put
$$
\xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac s2\right)\zeta(s),
\qquad
F(s):=\log|\xi(s)|.
$$
Let $\mathcal Z=\{\rho\in\mathbb C:\xi(\rho)=0\}$ be the multiset of zeros of $\xi$ counted with multiplicity $m_\rho\ge1$. For $0<\beta<2$ let
$$
D_R^\beta:=(-\Delta)^{\beta/2},
\qquad
A_\beta:=\frac{2^{\beta-1}\Gamma(\beta/2)}{\Gamma(1-\beta/2)}>0,
$$
with symbol $|\eta|^\beta$ under the Fourier convention of `smy578f5e/m1`.

For $1<\beta<2$, the archived zero-sum identity (`smy578f5e/m1`, Theorem 1.1) says that $D_R^\beta F$ is the locally integrable function
$$
T_\beta(s):=D_R^\beta F(s)
=-A_\beta\sum_{\rho\in\mathcal Z}m_\rho\,|s-\rho|^{-\beta},
\qquad s\notin\mathcal Z,
\tag{0.1}
$$
and that this identity holds in $\mathcal D'(\mathbb R^2)$ for every test function. At $\beta=2$, $D_R^2=-\Delta$ and the classical Poincaré–Lelong identity gives
$$
T_2:=D_R^2 F=-\Delta\log|\xi|
=-2\pi\sum_{\rho\in\mathcal Z}m_\rho\,\delta_\rho .
\tag{0.2}
$$
Since $|s-\rho|^{-2}$ is not locally integrable at a zero, (0.1) has no direct $\beta=2$ interpretation. The theorem below supplies the exact first-order endpoint expansion. Define, for $\varphi\in C_c^\infty(\mathbb R^2)$ and $\rho\in\mathbb C$,
$$
\operatorname{FP}_\rho(\varphi)
:=\lim_{\delta\downarrow0}\left[
 \int_{\mathbb R^2\setminus B(\rho,\delta)}
 \frac{\varphi(s)}{|s-\rho|^2}\,d^2s
 -2\pi\varphi(\rho)\log\frac1\delta\right],
\tag{0.3}
$$
where $B(\rho,\delta)$ is the Euclidean disc. Equivalently, splitting the integral at radius $1$,
$$
\operatorname{FP}_\rho(\varphi)
=\int_{|s-\rho|<1}\frac{\varphi(s)-\varphi(\rho)}{|s-\rho|^2}\,d^2s
 +\int_{|s-\rho|\ge1}\frac{\varphi(s)}{|s-\rho|^2}\,d^2s .
\tag{0.4}
$$
Let $\gamma$ be the Euler–Mascheroni constant and $\log$ the natural logarithm. Define the distribution $\mathcal S_2\in\mathcal D'(\mathbb R^2)$ by
$$
\boxed{\ 
\langle\mathcal S_2,\varphi\rangle
:=\sum_{\rho\in\mathcal Z}m_\rho
\left[\operatorname{FP}_\rho(\varphi)
      +2\pi(\gamma-\log2)\,\varphi(\rho)\right].
\ }
\tag{0.5}
$$
The sum converges absolutely for every $\varphi\in C_c^\infty(\mathbb R^2)$ (Lemma 2.1 and the proof of Theorem 1.1 below).

**Theorem 1.1 (the $\beta=2$ endpoint with first-order finite part).** As $\beta\to2^-$ in $\mathcal D'(\mathbb R^2)$,
$$
\boxed{\ 
D_R^\beta\log|\xi|
=-2\pi\sum_{\rho\in\mathcal Z}m_\rho\,\delta_\rho
 +(\beta-2)\,\mathcal S_2
 +O\!\left((\beta-2)^2\right).
\ }
\tag{0.6}
$$
Thus, for every $\varphi\in C_c^\infty(\mathbb R^2)$,
$$
\langle D_R^\beta\log|\xi|,\varphi\rangle
=-2\pi\sum_{\rho\in\mathcal Z}m_\rho\varphi(\rho)
 +(\beta-2)\sum_{\rho\in\mathcal Z}m_\rho
 \Big[\operatorname{FP}_\rho(\varphi)+2\pi(\gamma-\log2)\varphi(\rho)\Big]
 +O_\varphi\!\left((\beta-2)^2\right).
\tag{0.7}
$$
In particular,
$$
\lim_{\beta\to2^-}D_R^\beta\log|\xi|
=-2\pi\sum_{\rho\in\mathcal Z}m_\rho\,\delta_\rho
=-\Delta\log|\xi|
\quad\text{in }\mathcal D'(\mathbb R^2),
\tag{0.8}
$$
which is the $\beta=2$ Poincaré–Lelong endpoint, and the convergence has a nonzero first-order coefficient:
$$
\lim_{\beta\to2^-}\frac{D_R^\beta\log|\xi|-(-\Delta\log|\xi|)}{\beta-2}
=\mathcal S_2
\quad\text{in }\mathcal D'(\mathbb R^2).
\tag{0.9}
$$

**Corollary 1.2 (local density and non-vanishing of the first-order term).**
On the open set $\mathbb R^2\setminus\mathcal Z$, the distribution $\mathcal S_2$ is represented by the locally integrable function
$$
Z_2(s):=\sum_{\rho\in\mathcal Z}\frac{m_\rho}{|s-\rho|^2}.
\tag{0.10}
$$
More precisely, if $\varphi\in C_c^\infty(\mathbb R^2)$ is supported in a compact subset of $\mathbb R^2\setminus\mathcal Z$, then
$$
\langle\mathcal S_2,\varphi\rangle
=\int_{\mathbb R^2}\varphi(s)Z_2(s)\,d^2s .
\tag{0.11}
$$
In particular, choosing any nonzero $\varphi\ge0$ supported in $\mathbb R^2\setminus\mathcal Z$ gives $\langle\mathcal S_2,\varphi\rangle>0$; hence $\mathcal S_2\ne0$.

**Corollary 1.3 (pointwise first-order expansion off the zeros).** For every fixed $s_0\in\mathbb C\setminus\mathcal Z$,
$$
D_R^\beta F(s_0)=-A_\beta\sum_{\rho\in\mathcal Z}m_\rho|s_0-\rho|^{-\beta}
=-(2-\beta)\sum_{\rho\in\mathcal Z}\frac{m_\rho}{|s_0-\rho|^2}
 +O_{s_0}\!\left((2-\beta)^2\right)
\tag{0.12}
$$
as $\beta\to2^-$.

---

## 1. Archived inputs and what is new

**Archived / already accepted (not re-proved here).**
- From `smy578f5e/m1`: the definition and constants $D_R^\beta=(-\Delta)^{\beta/2}$, $A_\beta$; Theorem 1.1 (the distributional zero-sum identity (0.1) for $1<\beta<2$, with no zero-mean restriction); Theorem 1.2 (pointwise principal-value representation for $1<\beta<2$); and Lemma 2.3 (the explicit zero count $N(T)\le C_Z T\log(e+T)$ with $C_Z=10^4$, and in particular $\sum_\rho m_\rho|\rho|^{-2}<\infty$).
- From `smy58ipnt/m5`: the endpoint analysis at $\beta p=2$ and at $\beta=1$, and its explicit scope statement restricting to $0<\beta<2$ and leaving the $\beta=2$ kernel non-integrable at each zero outside its theorem. No result of `smy58ipnt/m5` is needed in the proofs below except context.

**Classical ingredients.**
- The completed zeta function $\xi$ is entire of order one, satisfies $\xi(1-s)=\xi(s)$, $\xi(0)=\xi(1)=\frac12$, and its zeros are precisely the nontrivial zeros of $\zeta$, none real, all in $0<\Re s<1$, with no finite accumulation point.
- The differential identity $\Delta\log|z|=2\pi\delta_0$ in $\mathbb R^2$.
- Standard asymptotics of the Gamma function near $0$ and $1$: $\Gamma(z)=1/z-\gamma+O(z)$ as $z\to0$ and $\Gamma(1+z)=1-\gamma z+O(z^2)$.

**New material proved here.**
1. Lemma 2.1: the logarithmic weighted zero sums $\sum_\rho m_\rho|\rho|^{-2}\log(e+|\rho|)<\infty$ (and the general $\sigma>1$ bounds) derived from the archived explicit zero count.
2. Lemma 2.2: the Gamma-constant expansion $A_{2-\varepsilon}=\varepsilon+(\gamma-\log2)\varepsilon^2+O(\varepsilon^3)$.
3. Lemma 2.3: the exact single-kernel finite-part expansion
   $A_{2-\varepsilon}\int |s-\rho|^{-2+\varepsilon}\varphi(s)\,d^2s
   =2\pi\varphi(\rho)+\varepsilon[\operatorname{FP}_\rho(\varphi)+2\pi(\gamma-\log2)\varphi(\rho)]+O_{\rho,\varphi}(\varepsilon^2)$.
4. Theorem 1.1: the distributional endpoint expansion (0.6)–(0.9), assembling the zero sum uniformly over infinitely many zeros.
5. Corollaries 1.2–1.3: local density and non-vanishing of the first-order term, and the exact pointwise expansion away from zeros.

---

## 2. Preliminary lemmas

### 2.1 Weighted zero sums

**Lemma 2.1.** Let $\mathcal Z$ be the multiset of zeros of $\xi$ with multiplicities. Then:
1. For every $\sigma>1$,
   $$
   \sum_{\rho\in\mathcal Z}\frac{m_\rho}{|\rho|^\sigma}<\infty .
   \tag{2.1}
   $$
2. Moreover,
   $$
   \sum_{\rho\in\mathcal Z}\frac{m_\rho\log(e+|\rho|)}{|\rho|^2}<\infty .
   \tag{2.2}
   $$
3. For every fixed $s_0\notin\mathcal Z$,
   $$
   \sum_{\rho\in\mathcal Z}\frac{m_\rho\log(e+|s_0-\rho|)}{|s_0-\rho|^2}<\infty .
   \tag{2.3}
   $$

**Proof.** Let $N_{\mathrm{abs}}(R):=\#\{\rho\in\mathcal Z:|\rho|\le R\}$ counted with multiplicity. Every $\rho$ with $|\rho|\le R$ satisfies $|\operatorname{Im}\rho|\le R$, so by the archived zero count (`smy578f5e/m1`, Lemma 2.3, with $C_Z=10^4$ admissible)
$$
N_{\mathrm{abs}}(R)\le N(R):=\#\{\rho\in\mathcal Z:|\operatorname{Im}\rho|\le R\}
\le C_Z R\log(e+R),\qquad R\ge2.
\tag{2.4}
$$
Fix $R\ge2$ and split into dyadic shells $2^{k-1}R<|\rho|\le2^kR$ for $k\ge1$ (the finitely many zeros with $|\rho|\le R$ contribute a finite amount). On the $k$-th shell,
$$
\sum_{2^{k-1}R<|\rho|\le2^kR}m_\rho|\rho|^{-\sigma}
\le (2^{k-1}R)^{-\sigma}N_{\mathrm{abs}}(2^kR)
\le 2^{\sigma}C_Z\,R^{1-\sigma}\,2^{-k(\sigma-1)}(k+1)\log(e+R),
$$
because $\log(e+2^kR)\le(k+1)\log(e+R)$ for $k\ge0$, $R\ge2$. Summing over $k\ge1$ gives (2.1) with an explicit finite constant for every $\sigma>1$.

For (2.2), multiply the shell bound at $\sigma=2$ by
$\log(e+|\rho|)\le\log(e+2^kR)\le(k+1)\log(e+R)$. This gives
$$
\sum_{2^{k-1}R<|\rho|\le2^kR}\frac{m_\rho\log(e+|\rho|)}{|\rho|^2}
\le 4C_Z\,R^{-1}\log^2(e+R)\,(k+1)^2\,2^{-k},
$$
and $\sum_{k\ge1}(k+1)^2 2^{-k}<\infty$. This proves (2.2).

For (2.3), fix $s_0\notin\mathcal Z$. Since $\mathcal Z$ has no finite accumulation point, $d_0:=\operatorname{dist}(s_0,\mathcal Z)>0$. Hence the zeros with $|s_0-\rho|\le1$ contribute finitely many bounded terms. For all but finitely many zeros one has $|\rho|\ge2|s_0|$, hence $|s_0-\rho|\ge\frac12|\rho|$ and $\log(e+|s_0-\rho|)\le C_{s_0}\log(e+|\rho|)$; the remaining finitely many terms are finite, and (2.2) concludes the proof. $\square$

### 2.2 Expansion of the normalizing constant

**Lemma 2.2.** Put $\varepsilon:=2-\beta$. As $\varepsilon\downarrow0$,
$$
A_{2-\varepsilon}
=\frac{2^{1-\varepsilon}\Gamma(1-\varepsilon/2)}{\Gamma(\varepsilon/2)}
=\varepsilon+(\gamma-\log2)\varepsilon^2+O(\varepsilon^3).
\tag{2.5}
$$

**Proof.** Using $\Gamma(\varepsilon/2)=2/\varepsilon-\gamma+O(\varepsilon)$ and $\Gamma(1-\varepsilon/2)=1+\gamma\varepsilon/2+O(\varepsilon^2)$,
$$
\frac1{\Gamma(\varepsilon/2)}
=\frac{\varepsilon}{2}+\frac{\gamma}{4}\varepsilon^2+O(\varepsilon^3),
\qquad
\frac{\Gamma(1-\varepsilon/2)}{\Gamma(\varepsilon/2)}
=\frac{\varepsilon}{2}+\frac{\gamma}{2}\varepsilon^2+O(\varepsilon^3).
$$
Multiplying by $2^{1-\varepsilon}=2(1-\varepsilon\log2+O(\varepsilon^2))$ yields (2.5). $\square$

### 2.3 Single-kernel finite-part expansion

For $\rho\in\mathbb C$ and $\varepsilon>0$ define
$$
I_\rho(\varepsilon;\varphi):=\int_{\mathbb R^2}|s-\rho|^{-2+\varepsilon}\varphi(s)\,d^2s .
\tag{2.6}
$$
The integral converges absolutely near $\rho$ because $\varphi\in C_c^\infty$ and $\int_{|x|<1}|x|^{-2+\varepsilon}d^2x=2\pi/\varepsilon<\infty$ for every $\varepsilon>0$.

**Lemma 2.3.** Let $\rho\in\mathbb C$ and $\varphi\in C_c^\infty(\mathbb R^2)$. Then, as $\varepsilon\downarrow0$,
$$
A_{2-\varepsilon}\,I_\rho(\varepsilon;\varphi)
=2\pi\varphi(\rho)
+\varepsilon\Big[\operatorname{FP}_\rho(\varphi)+2\pi(\gamma-\log2)\varphi(\rho)\Big]
+O_{\rho,\varphi}(\varepsilon^2).
\tag{2.7}
$$
The finite part $\operatorname{FP}_\rho(\varphi)$ is given by (0.3)–(0.4).

**Proof.** Put $x=s-\rho$ and split $I_\rho(\varepsilon;\varphi)$ at $|x|=1$. On $|x|<1$, write $\varphi(\rho+x)=\varphi(\rho)+\psi_\rho(x)$, where $|\psi_\rho(x)|\le \|\nabla\varphi\|_\infty |x|$. Then
$$
\int_{|x|<1}|x|^{-2+\varepsilon}\varphi(\rho+x)\,d^2x
=\frac{2\pi\varphi(\rho)}{\varepsilon}
 +\int_{|x|<1}|x|^{-2}\psi_\rho(x)\,d^2x
 +O\!\left(\varepsilon\|\nabla\varphi\|_\infty\right).
\tag{2.8}
$$
Indeed, for $0<|x|<1$, $|\,|x|^{\varepsilon}-1\,|\le\varepsilon|\log|x||$, and
$\int_{|x|<1}|x|^{-2}\,|\psi_\rho(x)|\,|\log|x||\,d^2x
\le \|\nabla\varphi\|_\infty\int_{|x|<1}|x|^{-1}|\log|x||\,d^2x
=2\pi\|\nabla\varphi\|_\infty$.
On $|x|\ge1$, the support of $\varphi(\rho+x)$ is bounded, and
$|\,|x|^{\varepsilon}-1\,|\le C_{\rho,\varphi}\varepsilon$ uniformly on that support for $0<\varepsilon\le1$; hence
$$
\int_{|x|\ge1}|x|^{-2+\varepsilon}\varphi(\rho+x)\,d^2x
=\int_{|x|\ge1}|x|^{-2}\varphi(\rho+x)\,d^2x
+O_{\rho,\varphi}(\varepsilon).
\tag{2.9}
$$
Combining (2.8) and (2.9),
$$
I_\rho(\varepsilon;\varphi)
=\frac{2\pi\varphi(\rho)}{\varepsilon}
+\operatorname{FP}_\rho(\varphi)
+O_{\rho,\varphi}(\varepsilon).
\tag{2.10}
$$
Multiplying (2.10) by (2.5) gives
$$
A_{2-\varepsilon}I_\rho(\varepsilon;\varphi)
=\big(\varepsilon+(\gamma-\log2)\varepsilon^2+O(\varepsilon^3)\big)
\left(\frac{2\pi\varphi(\rho)}{\varepsilon}
+\operatorname{FP}_\rho(\varphi)+O(\varepsilon)\right),
$$
and (2.7) follows. $\square$

---

## 3. Proof of Theorem 1.1 and corollaries

### 3.1 Distributional expansion

Let $\varphi\in C_c^\infty(\mathbb R^2)$ be fixed, with $\operatorname{supp}\varphi\subset B(0,R_0)$. Choose $R:=2R_0+4$ and put $\varepsilon:=2-\beta\in(0,\tfrac12]$ (so $\beta\in[\tfrac32,2)$). For $1<\beta<2$, the archived identity (0.1) gives
$$
\langle T_\beta,\varphi\rangle
=-A_{2-\varepsilon}\sum_{\rho\in\mathcal Z}m_\rho
   I_\rho(\varepsilon;\varphi).
\tag{3.1}
$$
The double sum is absolutely convergent: the zeros with $|\rho|\le R$ are finite, while for $|\rho|>R$ one has $|s-\rho|\ge|\rho|/2$ for all $s\in\operatorname{supp}\varphi$, so
$$
\int_{\mathbb R^2}|s-\rho|^{-2+\varepsilon}|\varphi(s)|\,d^2s
\le 2^{2-\varepsilon}|\rho|^{-2+\varepsilon}\|\varphi\|_1
\le 4|\rho|^{-3/2}\|\varphi\|_1\qquad(0<\varepsilon\le\tfrac12),
$$
and the sum over $|\rho|>R$ converges by Lemma 2.1(1) with $\sigma=3/2$. (This also re-derives the absolute convergence in (0.1) for the range needed below.)

**Finitely many zeros with $|\rho|\le R$.** By Lemma 2.3 applied to each such zero,
$$
-A_{2-\varepsilon}I_\rho(\varepsilon;\varphi)
=-2\pi\varphi(\rho)
-\varepsilon\Big[\operatorname{FP}_\rho(\varphi)+2\pi(\gamma-\log2)\varphi(\rho)\Big]
+O_{\rho,\varphi}(\varepsilon^2).
\tag{3.2}
$$
Since there are finitely many such zeros, summing (3.2) yields an $O_\varphi(\varepsilon^2)$ remainder.

**Infinitely many zeros with $|\rho|>R$.** Here $\rho\notin\operatorname{supp}\varphi$, so $\varphi(\rho)=0$, and
$$
\operatorname{FP}_\rho(\varphi)=J_\rho(\varphi):=\int_{\mathbb R^2}\frac{\varphi(s)}{|s-\rho|^2}\,d^2s,
\qquad
|J_\rho(\varphi)|\le 4|\rho|^{-2}\|\varphi\|_1.
\tag{3.3}
$$
Write $I_\rho(\varepsilon;\varphi)=\int|s-\rho|^{-2+\varepsilon}\varphi(s)\,d^2s$. Since $|s-\rho|\ge|\rho|/2\ge1$ on the support of $\varphi$ for $|\rho|>R$,
$$
\big|I_\rho(\varepsilon;\varphi)-J_\rho(\varphi)\big|
\le C\varepsilon\log(e+|\rho|)\,|\rho|^{-2}\|\varphi\|_1
\tag{3.4}
$$
for $0<\varepsilon\le1$: indeed
$||s-\rho|^{-2+\varepsilon}-|s-\rho|^{-2}|
=|s-\rho|^{-2}\big(e^{\varepsilon\log|s-\rho|}-1\big)
\le C\varepsilon\log(e+|\rho|)|s-\rho|^{-2}$.
By Lemma 2.2, $A_{2-\varepsilon}=O(\varepsilon)$ and $|A_{2-\varepsilon}-\varepsilon|=O(\varepsilon^2)$. Combining these two estimates,
$$
\big|A_{2-\varepsilon}I_\rho(\varepsilon;\varphi)-\varepsilon J_\rho(\varphi)\big|
\le C_\varphi\,\varepsilon^2\frac{\log(e+|\rho|)}{|\rho|^2},
\qquad |\rho|>R,
\tag{3.5}
$$
for a constant $C_\varphi<\infty$ independent of $\rho$ and $\varepsilon\in(0,1/2]$. By Lemma 2.1(2),
$$
\sum_{\substack{\rho\in\mathcal Z\\|\rho|>R}}m_\rho
\frac{\log(e+|\rho|)}{|\rho|^2}<\infty .
\tag{3.6}
$$
Therefore the tail of the right side of (3.1) satisfies
$$
-A_{2-\varepsilon}\sum_{|\rho|>R}m_\rho I_\rho(\varepsilon;\varphi)
=-\varepsilon\sum_{|\rho|>R}m_\rho J_\rho(\varphi)
+O_\varphi(\varepsilon^2).
\tag{3.7}
$$
The constant in $O_\varphi(\varepsilon^2)$ can be chosen explicitly from $R_0$, $\|\varphi\|_1$, $\|\nabla\varphi\|_\infty$, the finite near-zero sum, and the admissible archived value $C_Z=10^4$ through the dyadic bounds of Lemma 2.1.
Combining (3.2) and (3.7) and using $\varphi(\rho)=0$ for $|\rho|>R$ gives
$$
\langle T_{2-\varepsilon},\varphi\rangle
=-2\pi\sum_{\rho\in\mathcal Z}m_\rho\varphi(\rho)
-\varepsilon\sum_{\rho\in\mathcal Z}m_\rho
\Big[\operatorname{FP}_\rho(\varphi)+2\pi(\gamma-\log2)\varphi(\rho)\Big]
+O_\varphi(\varepsilon^2).
\tag{3.8}
$$
The series defining $\mathcal S_2$ in (0.5) converges absolutely because it is a finite sum over $|\rho|\le R$ plus the absolutely convergent series (3.6) (with (3.3) for the unweighted part). Replacing $\varepsilon$ by $2-\beta$ in (3.8) yields (0.7), hence (0.6) in $\mathcal D'(\mathbb R^2)$. $\square$

### 3.2 The Poincaré–Lelong identity and the endpoint limit

For completeness we record the elementary proof of (0.2). If $s_0\notin\mathcal Z$, then $\xi$ is holomorphic and nonvanishing near $s_0$, so $F=\log|\xi|$ is harmonic near $s_0$ and $\Delta F=0$ there. If $s_0=\rho\in\mathcal Z$ with multiplicity $m_\rho$, write $\xi(s)=(s-\rho)^{m_\rho}g(s)$ with $g$ holomorphic and $g(\rho)\ne0$ near $\rho$. Then $\log|\xi(s)|=m_\rho\log|s-\rho|+\log|g(s)|$, and $\log|g|$ is harmonic near $\rho$. Since $\Delta\log|s-\rho|=2\pi\delta_\rho$, we get $\Delta F=2\pi m_\rho\delta_\rho$ near $\rho$. The zeros are locally finite, so these local identities patch together:
$$
\Delta\log|\xi|=2\pi\sum_{\rho\in\mathcal Z}m_\rho\,\delta_\rho
\quad\text{in }\mathcal D'(\mathbb R^2).
\tag{3.9}
$$
Multiplying by $-1$ gives $D_R^2F=-\Delta F=-2\pi\sum m_\rho\delta_\rho$, which is (0.2). Letting $\beta\to2^-$ in (0.6) now gives (0.8), and subtracting $T_2$ and dividing by $\beta-2$ gives (0.9). Thus the endpoint theorem recovers the Poincaré–Lelong identity as the limit of the fractional zero-sum representation and identifies the exact rate and first-order coefficient.

### 3.3 Proof of Corollary 1.2

Let $\varphi\in C_c^\infty(\mathbb R^2)$ have compact support $K\subset\mathbb R^2\setminus\mathcal Z$. Since $K$ is compact and $\mathcal Z$ is closed and discrete, $d:=\operatorname{dist}(K,\mathcal Z)>0$. Hence for every $\rho\in\mathcal Z$ and every $s\in K$, $|s-\rho|\ge d>0$, so $\varphi(\rho)=0$ and no singularity occurs in the integral:
$$
\operatorname{FP}_\rho(\varphi)=\int_{\mathbb R^2}\frac{\varphi(s)}{|s-\rho|^2}\,d^2s.
$$
Moreover, the series $\sum_\rho m_\rho|s-\rho|^{-2}$ converges uniformly for $s\in K$: zeros with $|\rho|$ bounded give a finite sum of continuous functions, and for $|\rho|$ large $|s-\rho|\ge|\rho|/2$, so the tail is bounded by $4\sum_{|\rho|>R}m_\rho|\rho|^{-2}<\infty$ by Lemma 2.1(1). Thus $Z_2(s):=\sum_\rho m_\rho|s-\rho|^{-2}$ is continuous on $\mathbb R^2\setminus\mathcal Z$. Termwise integration (justified by uniform convergence on $K$) gives
$$
\langle\mathcal S_2,\varphi\rangle
=\sum_{\rho\in\mathcal Z}m_\rho\int_K\frac{\varphi(s)}{|s-\rho|^2}\,d^2s
=\int_K\varphi(s)Z_2(s)\,d^2s .
$$
This is (0.11). Taking a nonzero $\varphi\ge0$ supported in a small disc contained in $\mathbb R^2\setminus\mathcal Z$ gives $\langle\mathcal S_2,\varphi\rangle=\int\varphi Z_2>0$, so $\mathcal S_2\ne0$. $\square$

### 3.4 Proof of Corollary 1.3

Fix $s_0\notin\mathcal Z$. Put $r_\rho:=|s_0-\rho|$ and
$$
Z_\beta(s_0):=\sum_{\rho\in\mathcal Z}m_\rho r_\rho^{-\beta}.
\tag{3.10}
$$
By Lemma 2.1(3), the differentiated series $\sum m_\rho r_\rho^{-\beta}\log r_\rho$ converges absolutely and uniformly for $\beta$ in a compact subset of $(1,2]$ (split at $r_\rho=1$ and use $r_\rho\ge|\rho|/2$ for large $|\rho|$). Hence $\beta\mapsto Z_\beta(s_0)$ is holomorphic near $\beta=2$ and
$$
Z_{2-\varepsilon}(s_0)
=\sum_\rho m_\rho r_\rho^{-2}+\varepsilon\sum_\rho m_\rho r_\rho^{-2}\log r_\rho
+O_{s_0}(\varepsilon^2)
=:Z_2(s_0)+\varepsilon L(s_0)+O_{s_0}(\varepsilon^2).
\tag{3.11}
$$
The pointwise principal-value identity of `smy578f5e/m1`, Theorem 1.2 gives, for $1<\beta<2$, $s_0\notin\mathcal Z$,
$$
D_R^\beta F(s_0)=-A_\beta Z_\beta(s_0).
\tag{3.12}
$$
Inserting (2.5) and (3.11) into (3.12) yields
$$
D_R^\beta F(s_0)
=-\big(\varepsilon+(\gamma-\log2)\varepsilon^2+O(\varepsilon^3)\big)
 \big(Z_2(s_0)+\varepsilon L(s_0)+O(\varepsilon^2)\big)
=-\varepsilon Z_2(s_0)+O_{s_0}(\varepsilon^2),
$$
which is (0.12). $\square$

---

## 4. Deterministic numerical verification

The script `verify.py` in this directory corroborates the algebraic and analytic formulas at high precision. It checks:

1. the Gamma-constant expansion (2.5): $A_{2-\varepsilon}=\varepsilon+(\gamma-\log2)\varepsilon^2+O(\varepsilon^3)$ for several small $\varepsilon$, with a bounded remainder quotient;
2. the exact radial Gaussian test: for $\varphi(s)=e^{-|s|^2}$ and $\rho=0$,
   $A_{2-\varepsilon}\int_{\mathbb R^2}|s|^{-2+\varepsilon}e^{-|s|^2}d^2s
   =\pi2^{1-\varepsilon}\Gamma(1-\varepsilon/2)$
   and its expansion $2\pi+\varepsilon\pi(\gamma-2\log2)+O(\varepsilon^2)$, which agrees with (0.5) because $\operatorname{FP}_0(\varphi)=-\pi\gamma$;
3. the shifted Gaussian test $\varphi(s)=e^{-|s|^2}$ with a zero at distance $r=0.7\ne0$: the finite-part limit (0.3) approaches $\operatorname{FP}_\rho(\varphi)$ and the single-kernel expansion (2.7) holds with remainder $O(\varepsilon^2)$;
4. the definition (0.3) against the split formula (0.4) by direct truncated integration;
5. a finite multi-zero model with multiplicities: additivity and the exact sign of the first-order coefficient in (0.7), checking $(T_\beta-T_2)/\varepsilon\to-\mathcal S_2$;
6. the pointwise expansion (0.12) at an off-zero point for the same finite model.

All numerical evaluations use `mpmath` at fixed precision and deterministic quadrature; they are corroboration only and are not used as proofs. The script's output ends in `ALL CHECKS PASSED`.

---

## 5. Scope, limitations, and what is not claimed

- **No RH.** Nothing here assumes, proves, or gives a criterion for the Riemann Hypothesis. The zero set is used only through its local finiteness, the classical identity (3.9), and the archived unconditional zero-count bound with $C_Z=10^4$.
- **Range of $\beta$.** The expansion is taken from below, $1<\beta<2\to2^-$. The higher orders $\beta>2$ are not treated. Only the first-order coefficient at $\beta=2$ is identified; no full asymptotic series is claimed.
- **Renormalization scheme.** The finite part (0.3) is the canonical Euclidean-ball centered at $\rho$ with subtraction $2\pi\varphi(\rho)\log(1/\delta)$, and the constant $2\pi(\gamma-\log2)$ in (0.5) is fixed by the Gamma-function expansion (2.5). Other regularizations differ by explicit multiples of $\delta_\rho$ (and shape-dependent constants); no scheme-independence is claimed.
- **Distributional nature at zeros.** At a zero $\rho$, $|s-\rho|^{-2}$ is not locally integrable; the endpoint is distributional. No pointwise value of $D_R^2F$ at a zero is asserted beyond (3.9). Away from zeros, the pointwise statement is Corollary 1.3.
- **No arithmetic information about zeros.** The coefficients $Z_2(s)$ and $\mathcal S_2$ depend on the actual zero locations; the theorem gives identities valid for the actual $\xi$ zeros but does not locate, count, or constrain them beyond the archived zero count.
- **No literature-priority claim.** The classical Poincaré–Lelong identity and Gamma asymptotics are standard; the new content is the explicit first-order fractional endpoint expansion and its uniform zero-sum proof.
