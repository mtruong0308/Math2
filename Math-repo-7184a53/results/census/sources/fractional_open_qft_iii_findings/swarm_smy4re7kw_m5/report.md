# Constant-mode and susceptibility bounds in the nonconvex fractional $\Phi^4$ regime

**Member:** `m5` (direction `d5` = B4), swarm `smy4re7kw`  
**Scope.** Exact finite-volume theorems for the quartic lattice measures with a possibly negative quadratic coefficient (the DGR mass-renormalised regime $a<0$), explicitly labelled finite-volume/conditional consequences for DGR, and an exact mean-field benchmark. No statement below asserts $O(3)$ invariance, clustering, a mass gap, or a phase transition for the DGR fractional $\Phi^4_3$ accumulation points.

---

## 0. Summary of new results

Consider on a finite torus $\Lambda=(\mathbb Z/L\mathbb Z)^d$ (and in §5 on the complete graph), $|\Lambda|=N$, the probability measure

$$
d\mu_{c,a,g}(\psi)=\frac1{Z}\exp\Bigl\{-c\Bigl[\frac12\langle\psi,L\psi\rangle+\sum_{x\in\Lambda}\Bigl(\frac a2\psi_x^2+\frac g4\psi_x^4\Bigr)\Bigr]\Bigr\}\prod_{x\in\Lambda}d\psi_x,
\tag{0.1}
$$

where $c>0$, $a\in\mathbb R$ (possibly negative), $g>0$, $L$ is symmetric positive semidefinite with $L\mathbf 1=0$, and $\langle f,g\rangle=\sum_x f_xg_x$. Write

$$
M:=\mathbb E[\psi_0^2],\qquad
\bar\psi:=\frac1N\sum_x\psi_x,\qquad
\chi:=\sum_{y\in\Lambda}\mathbb E[\psi_0\psi_y]=N\mathbb E[\bar\psi^2],
\qquad
G_L(0):=\frac1N\sum_{j=1}^{N-1}\frac1{\lambda_j},
\tag{0.2}
$$

where $0=\lambda_0<\lambda_1\le\cdots\le\lambda_{N-1}$ are the eigenvalues of $L$ on the constant and mean-zero subspaces (on a torus, $G_L(0)=N^{-1}\sum_{k\ne0}\lambda_s(k)^{-1}$).

The main new facts are:

1. **Exact two-sided bounds on the local second moment for all signs of $a$** (Theorem 2.1):
   $$
   \frac{\sqrt{a^2+\frac{12g}{cN}}-a}{6g}
   \;\le\;M\;\le\;
   \frac{\sqrt{a^2+\frac{4g}{c}}-a}{2g}.
   $$
   They follow from the exact Schwinger–Dyson identity, the fractional Gaussian-domination energy bound, and the Lebowitz inequality. In particular they give an exact uniform-in-volume strong-coupling disorder bound: as $g\to\infty$ at fixed $a$, $0\le\mathbb E[\bar\psi^2]\le M\le 1/\sqrt{cg}\to0$ uniformly in $N,L$.

2. **An improved zero-mode lower bound and a sharp nonconvex coexistence criterion** (Theorem 3.1–Corollary 3.2):
   $$
   \mathbb E[\bar\psi^2]\ \ge\ \frac{\sqrt{a^2+\frac{12g}{cN}}-a}{6g}-\frac1cG_L(0)
   \ \ge\ \frac{\sqrt{a^2+\frac{12g}{cN}}-a}{6g}-\frac1cG_s(0)+o_L(1)
   \quad(d=3,\ 2s<3).
   $$
   If $a<0$ and the right-hand side is positive, then $\mathbb E[\bar\psi^2]\ge\delta>0$ and $\chi\ge N\delta$ on every torus with those parameters. In the thermodynamic limit this occurs whenever
   $$
   \liminf\frac{-a}{g}>\frac3c G_s(0),\qquad G_s(0)=\frac1{(2\pi)^3}\int_{[-\pi,\pi]^3}\frac{d^3k}{\bigl(\sum_{j=1}^3(2-2\cos k_j)\bigr)^s}.
   $$
   For the DGR scaling ($c=2$, $a=(m^2-r_{\varepsilon,M})\varepsilon^{2s}$, $g=\lambda\varepsilon^{4s-3}$, $N=(M/\varepsilon)^3$; §4) this is
   $$
   \liminf_{\varepsilon\downarrow0}\frac{(r_{\varepsilon,M}-m^2)\varepsilon^{3-2s}}{\lambda}
   \;>\;\frac32 A_{3,s},\qquad A_{3,s}:=G_s(0).
   \tag{0.3}
   $$
   The formal one-loop DGR counterterm $r_{\varepsilon,M}\sim \frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}$ sits **exactly at the boundary** of (0.3). Hence any DGR-like sequence whose exact counterterm lies strictly above the one-loop coefficient in the scaled sense (0.3) has nonvanishing constant-mode variance and divergent susceptibility $\chi\ge N\delta$; under the local-covariance convergence hypothesis used in prior `smy4nezdq/m2` Corollary 2.4, such a sequence cannot have a clustering limit. If the counterterm is at or below the one-loop coefficient, the criterion is silent; no claim is made for the actual DGR counterterm.

3. **Constant-mode probability and susceptibility bounds** (Corollary 3.3, Theorem 3.4):
   when $\delta>0$ as above and $M_+:=(\sqrt{a^2+4g/c}-a)/(2g)$,
   $$
   \mathbb P\bigl(\bar\psi^2>\delta/2\bigr)\ \ge\ \frac{\delta^2}{12 M_+^2},
   \qquad
   \chi\ \ge\ \frac1{c(a+3gM)}\ \ge\ \frac{2}{c\bigl(3\sqrt{a^2+4g/c}-a\bigr)},
   \qquad
   \chi\le N M_+.
   $$
   For $a>0$ the FKG identity also gives $\chi\le 1/(ca)$ for all $g>0$, recovering the Brascamp–Lieb susceptibility bound without convexity of the interaction.

4. **Exact complete-graph benchmark and the genuine gap** (Section 5). The Curie–Weiss double-well model of prior `smy4nezdq/m2` is the special case $c=1$, $a=-1$, $g=\lambda$, $L=L_N=I-J/N$. Its exact critical point is $\lambda_c=[2\Gamma(3/4)/\Gamma(1/4)]^2\approx0.45694658$; the new criterion proves the ordered/zero-mode regime for $\lambda<1/3$ (asymptotically). The interval $(1/3,\lambda_c)$ is a genuine gap where the model is ordered but the theorem is silent, while for $\lambda>\lambda_c$ the model is disordered even though $a=-1<0$. Thus a negative bare quadratic coefficient does **not** by itself force a divergent susceptibility or a nonzero constant-mode variance. The unresolved window in the general parameter $a$ is exactly $-\frac{3g}{c}G_s(0)\le a\le0$.

---

## 1. Exact finite-volume identities

We collect the imported inputs used below.

* **(I1) Finite moments.** For $g>0$ and every $c>0,a\in\mathbb R$, all moments of (0.1) exist (quartic confinement).
* **(I2) Gaussian domination / energy bound.** For every $c>0$ and every mean-zero source $h$,
  $$
  \log\mathbb E_{\mu_{c,a,g}}\exp\Bigl(\sum_xh_x\psi_x\Bigr)\le \frac1{2c}\langle h,L^+h\rangle,
  \qquad
  \mathbb E_{\mu_{c,a,g}}\langle\psi,L\psi\rangle\le\frac{N-1}{c}.
  \tag{1.1}
  $$
  These are Theorem 3.2 and Remark 3.4 / eq. (3.7) of `smy4920nh/m4`, valid for every confining potential and every sign of the quadratic coefficient, hence for every $a\in\mathbb R$. (For the DGR lattice with $c=2$, this is $\mathbb E[\varepsilon^3\sum_x\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)]\le(|\Lambda|-1)/2$.)
* **(I3) GHS/Lebowitz inequalities.** For $0<s\le1$ and every finite torus, every $a\in\mathbb R$ (every mass counterterm $r$), the DGR quartic measure satisfies
  $$
  \kappa_4(\psi_{x_1},\psi_{x_2},\psi_{x_3},\psi_{x_4})\le0
  \qquad\text{for all }x_1,\ldots,x_4,
  \tag{1.2}
  $$
  and in particular
  $$
  \mathbb E[\psi_0^4]\le 3M^2,
  \qquad
  \kappa_4(\psi_0,\psi_0,\psi_0,\psi_y)\le0\quad\text{for every }y.
  \tag{1.3}
  $$
  This is Theorem 1.1 and Corollaries 1.2–1.3 of `smy4pcj4c/m4` (GHS holds for class $\mathcal G$ potentials independently of the sign of the quadratic coefficient). By FKG (Theorem 2.1 of `smy4920nh/m4`; eq. (4.7) of `smy4nezdq/m5`), for every $y$,
  $$
  \mathbb E[\psi_0^3\psi_y]=\operatorname{Cov}(\psi_0^3,\psi_y)\ge0,
  \tag{1.4}
  $$
  since $\psi\mapsto\psi_0^3$ and $\psi\mapsto\psi_y$ are coordinatewise increasing and both have zero mean by field parity.
* **(I4) Archived zero-mode inequality.** From Theorem 2.3, eqs. (2.6) and (2.8) of `smy4nezdq/m2`,
  $$
  \mathbb E[\bar\psi^2]\ge M-\frac1cG_L(0),
  \qquad
  \chi\ge NM-\frac NcG_L(0).
  \tag{1.5}
  $$
  For a torus in $d=3$ and $0<s\le1$, $2s<3$, one has $G_L(0)\to G_s(0)=A_{3,s}<\infty$ (`smy4nezdq/m2`, §2.4–2.5; `smy4920nh/m6`, Proposition 4.5).

### Lemma 1.1 (Schwinger–Dyson / integration-by-parts identities)

For every $0<s\le1$ and $a\in\mathbb R$:

$$
\frac1c=\mathbb E[\psi_x(L\psi)_x]+aM+g\,\mathbb E[\psi_0^4]
=\frac1N\mathbb E[\langle\psi,L\psi\rangle]+aM+g\,\mathbb E[\psi_0^4].
\tag{1.6}
$$

Furthermore, with $T:=\sum_{y\in\Lambda}\psi_y=N\bar\psi$,

$$
\frac1c=a\chi+g\,\mathbb E[T\psi_0^3]
=a\chi+g\sum_{y\in\Lambda}\mathbb E[\psi_0^3\psi_y].
\tag{1.7}
$$

**Proof.** Since the density is proportional to $\exp(-c[\frac12\langle\psi,L\psi\rangle+\sum_x V(\psi_x)])$ with $V(u)=\frac a2u^2+\frac g4u^4$, integration by parts gives for every $x$
$$
0=\int\partial_{\psi_x}\bigl(\psi_x e^{-c[\cdots]}\bigr)\,d\psi
=1-c\,\mathbb E\bigl[\psi_x(L\psi)_x+a\psi_x^2+g\psi_x^4\bigr].
$$
By translation/permutation symmetry $\mathbb E[\psi_x^4]$ is independent of $x$, and summing over $x$ gives (1.6).

For (1.7), integrate $\partial_{\psi_0}(\psi_y e^{-c[\cdots]})$ and sum over $y$:
$$
1=c\sum_y\mathbb E\bigl[\psi_y(L\psi)_0+a\psi_y\psi_0+g\psi_y\psi_0^3\bigr].
$$
The kinetic term vanishes after summing:
$$
\sum_y\mathbb E[\psi_y(L\psi)_0]
=\sum_{z}L_{0z}\sum_y\mathbb E[\psi_y\psi_z]
=\sum_zL_{0z}\chi=\chi\sum_zL_{0z}=0,
$$
using translation invariance $C(y,z)=\mathbb E[\psi_y\psi_z]=C(y-z)$ and $L\mathbf1=0$. The remaining sums give $1=c(a\chi+g\sum_y\mathbb E[\psi_0^3\psi_y])$. $\square$

### Corollary 1.2 (one-sided consequences)

For all $a\in\mathbb R$, $g>0$, $c>0$:

$$
\frac1{cN}\ \le\ aM+g\,\mathbb E[\psi_0^4]\ \le\ \frac1c .
\tag{1.8}
$$

Moreover $a+3gM>0$, and

$$
\chi\ge\frac1{c(a+3gM)}.
\tag{1.9}
$$

If $a>0$, then also

$$
\chi\le\frac1{ca}.
\tag{1.10}
$$

**Proof.** Equation (1.8) follows from (1.6) and (1.1): the energy term is nonnegative, and $\mathbb E\langle\psi,L\psi\rangle/N\le(N-1)/(cN)$, so $aM+g\mathbb E\psi_0^4$ is at most $1/c$ and at least $1/c-(N-1)/(cN)=1/(cN)$.

By (1.3), $\kappa_4(\psi_0,\psi_0,\psi_0,\psi_y)=\mathbb E[\psi_0^3\psi_y]-3M\mathbb E[\psi_0\psi_y]\le0$, so
$$
\mathbb E[T\psi_0^3]=\sum_y\mathbb E[\psi_0^3\psi_y]\le3M\sum_y\mathbb E[\psi_0\psi_y]=3M\chi.
$$
Inserting this in (1.7) yields $1/c\le(a+3gM)\chi$, which proves both $a+3gM>0$ and (1.9). Finally, (1.4) gives $\mathbb E[T\psi_0^3]\ge0$, hence $a\chi\le1/c$ by (1.7); for $a>0$ this is (1.10). $\square$

---

## 2. Exact two-sided bounds on the local second moment

### Theorem 2.1

For every finite torus (and for the complete graph of §5) with $L\ge0$, $L\mathbf1=0$, every $c>0$, $a\in\mathbb R$, $g>0$ and $N\ge1$,

$$
\boxed{\displaystyle
\frac{\sqrt{a^2+\frac{12g}{cN}}-a}{6g}
\;\le\;
M=\mathbb E[\psi_0^2]
\;\le\;
\frac{\sqrt{a^2+\frac{4g}{c}}-a}{2g}.
}
\tag{2.1}
$$

**Proof.** From the upper bound in (1.8), $aM+gM^2\le aM+g\mathbb E[\psi_0^4]\le1/c$, where we used Cauchy–Schwarz $\mathbb E[\psi_0^4]\ge(\mathbb E[\psi_0^2])^2=M^2$. Since $g>0$ and $M\ge0$, $gM^2+aM-1/c\le0$, whose nonnegative root is the upper bound in (2.1).

From the lower bound in (1.8) and the Lebowitz inequality $\mathbb E[\psi_0^4]\le3M^2$ from (1.3),
$$
\frac1{cN}\le aM+g\mathbb E[\psi_0^4]\le aM+3gM^2.
$$
Since $g>0$ and $M\ge0$, $3gM^2+aM-1/(cN)\ge0$, whose nonnegative root is the lower bound in (2.1). $\square$

### Remarks 2.2

1. **Zero-dimensional ($N=1$) sharpness.** For $N=1$, $L=0$, the exact single-site measure gives
   $$
   M_{\rm exact}(a,g,c)=\frac{\int_{\mathbb R}u^2e^{-c(au^2/2+gu^4/4)}\,du}
   {\int_{\mathbb R}e^{-c(au^2/2+gu^4/4)}\,du}.
   $$
   At $a=0$,
   $$
   M_{\rm exact}(0,g,c)=\sqrt{\frac4{cg}}\,\frac{\Gamma(3/4)}{\Gamma(1/4)}
   \approx\frac{0.675978}{\sqrt{cg}},
   $$
   while (2.1) gives $1/\sqrt{3cg}\le M\le1/\sqrt{cg}$; both bounds hold and are sharp only in the weak sense ($0.577<0.676<1$).
2. **Convex/large-mass boundary.** If $a>0$ and $g/(ca^2)\to0$, the upper bound tends to $1/(ca)$, matching the leading Brascamp–Lieb covariance scale $\sum_y\operatorname{Cov}\le1/(ca)$ (prior `smy4nezdq/m2` Theorem 3.1; `smy4920nh/m6`). The new feature is that (2.1) holds for **all** $g>0$ and **all** signs of $a$, without convexity or a small-$\lambda$ assumption.
3. **Strong-coupling disorder, uniform in volume.** For fixed $a$ and $g\to\infty$,
   $$
   0\le\mathbb E[\bar\psi^2]\le M\le \frac{\sqrt{a^2+4g/c}-a}{2g}\longrightarrow\frac1{\sqrt{cg}}\to0.
   $$
   The right side is independent of the lattice size $N$ and of the smallest nonzero eigenvalue of $L$. Thus at strong bare quartic coupling the constant mode is uniformly small on all tori, in agreement with the large-$\lambda$ phase of the complete-graph benchmark and with the high-temperature expansions of `smy4nezdq/m5`.
4. **Nonconvex regime $a<0$.** Writing $b=-a>0$,
   $$
   \frac{b+\sqrt{b^2+\frac{12g}{cN}}}{6g}\le M\le
   \frac{b+\sqrt{b^2+\frac{4g}{c}}}{2g}.
   $$
   For $b/g\to\infty$ at fixed $N,g$, both bounds are of order $b/g$ (with constants $1/3$ and $1$), so the local second moment is pinned to the double-well scale $b/g$ up to a factor between $1/3$ and $1$.

---

## 3. Zero-mode and susceptibility bounds; the nonconvex criterion

### Theorem 3.1 (improved zero-mode lower bound)

Under the hypotheses of Theorem 2.1,

$$
\boxed{\displaystyle
\mathbb E[\bar\psi^2]\ \ge\
\frac{\sqrt{a^2+\frac{12g}{cN}}-a}{6g}-\frac1cG_L(0),
\qquad
\chi=N\mathbb E[\bar\psi^2]\ \ge\
N\Bigl[
\frac{\sqrt{a^2+\frac{12g}{cN}}-a}{6g}-\frac1cG_L(0)
\Bigr].
}
\tag{3.1}
$$
In addition,

$$
\boxed{\displaystyle
\chi\ \le\ N M\ \le\ N\,\frac{\sqrt{a^2+\frac{4g}{c}}-a}{2g},
\qquad
\mathbb E[\bar\psi^2]\le M.
}
\tag{3.2}
$$

**Proof.** Combine (1.5) with the lower bound in (2.1). The upper bounds follow from $\bar\psi^2\le N^{-1}\sum_x\psi_x^2$ (Cauchy–Schwarz) and (2.1). $\square$

### Corollary 3.2 (exact finite-volume criterion and thermodynamic form)

Suppose $a<0$ and write $b=-a>0$. Define
$$
\delta_N:= \frac{b+\sqrt{b^2+\frac{12g}{cN}}}{6g}-\frac{G_L(0)}c.
\tag{3.3}
$$
Then $\mathbb E[\bar\psi^2]\ge\delta_N$ and $\chi\ge N\delta_N$. Moreover,
$$
\delta_N>0
\quad\Longleftrightarrow\quad
b>b_*:=\max\Bigl\{0,\ \frac{3g}{c}G_L(0)-\frac1{N\,G_L(0)}\Bigr\}.
\tag{3.4}
$$
If $L$ is the spectral fractional Laplacian on a torus with $2s<d$ and $L\to\infty$, $G_L(0)\to G_s(0)$, so the asymptotic sufficient condition is
$$
\liminf\frac{b}{g}>\frac3cG_s(0).
\tag{3.5}
$$

**Proof.** Put $R:=6gG_L/c$. The inequality $\delta_N>0$ is $b+\sqrt{b^2+12g/(cN)}>R$. For $b\ge R$ it holds automatically; for $b<R$ it is equivalent after squaring to $b>3gG_L/c-1/(NG_L)=R/2-1/(NG_L)$. Since $R/2-1/(NG_L)<R$, both branches combine to $b>\max\{0,\,3gG_L/c-1/(NG_L)\}$, which is (3.4). The limit statement uses $G_L(0)\to G_s(0)$ from `smy4nezdq/m2` §2.4. $\square$

### Corollary 3.3 (constant-mode probability)

If $\delta_N>0$ and $M_+:=\bigl(\sqrt{a^2+4g/c}-a\bigr)/(2g)$ (the upper bound in (2.1)), then for $t:=\bar\psi$,

$$
\boxed{\displaystyle
\mathbb P\Bigl(t^2>\frac{\delta_N}{2}\Bigr)
\ \ge\ \frac{\delta_N^2}{12\,M_+^2}.
}
\tag{3.6}
$$

**Proof.** By Jensen's inequality applied to the convex function $u\mapsto u^4$,
$\mathbb E[t^4]\le\mathbb E[\psi_0^4]\le3M^2\le3M_+^2$ (using (1.3) and (2.1)). Let $v=\mathbb E[t^2]\ge\delta_N$. Paley–Zygmund gives
$$
\mathbb P(t^2>v/2)\ge\frac{(v/2)^2}{\mathbb E[t^4]}=\frac{v^2}{4\mathbb E[t^4]}
\ge\frac{\delta_N^2}{12M_+^2},
$$
and $\{t^2>v/2\}\subseteq\{t^2>\delta_N/2\}$. $\square$

### Theorem 3.4 (susceptibility bounds)

For every $a\in\mathbb R$, $g>0$, $c>0$, $N\ge1$,

$$
\boxed{\displaystyle
\frac1{c(a+3gM)}\ \le\ \chi\ \le\ N M_+,
\qquad
\chi\ \ge\ \frac{2}{c\bigl(3\sqrt{a^2+4g/c}-a\bigr)}.
}
\tag{3.7}
$$

If $a>0$, then $\chi\le 1/(ca)$. In the strong-coupling limit $g\to\infty$ at fixed $a$, $\chi\le N/\sqrt{cg}$ and $\mathbb E[\bar\psi^2]\le1/\sqrt{cg}$.

**Proof.** The first inequality is (1.9). The second is $\chi=N\mathbb E[\bar\psi^2]\le NM\le NM_+$ by (3.2). Since $M\le M_+$,
$$
0<a+3gM\le a+3gM_+\le a+\frac32\bigl(\sqrt{a^2+4g/c}-a\bigr)
=\frac{3\sqrt{a^2+4g/c}-a}{2},
$$
so $1/[c(a+3gM)]\ge2/[c(3\sqrt{a^2+4g/c}-a)]$, giving the second lower bound. The case $a>0$ is (1.10); the strong-coupling statements follow from (3.2) and $M_+\to1/\sqrt{cg}$. $\square$

**Remark 3.5 (comparison with Brascamp–Lieb and APS).** In the convex massive regime $a>0$ (and only there), Brascamp–Lieb gives the matrix Loewner bound $\operatorname{Cov}\le c^{-1}(L+aI)^{-1}$ (`smy4nezdq/m2` Theorem 3.1; `smy4920nh/m6` Proposition 3.2), which implies $\chi\le1/(ca)$ and $\mathbb E[\bar\psi^2]\le1/(cNa)$. Our Theorem 3.4 recovers the susceptibility bound (1.10) from FKG+IBP for every $g$, and adds the complementary nonconvex lower bounds. When $a<0$, the Brascamp–Lieb hypothesis fails (the potential has negative curvature at the origin), but (2.1), (3.1), (3.7) remain valid and provide two-sided control up to the unresolved strip $-\frac{3g}{c}G_L(0)\lesssim a<0$.

---

## 4. DGR rescaling, one-loop boundary, and the nonconvex strip

### 4.1 DGR variables

DGR's lattice action is (prior `smy4nezdq/m2` eq. (2.20); `smy4pcj4c/m4` §0.1)

$$
S_{\varepsilon,M}(\varphi)=2\varepsilon^3\sum_{x\in\Lambda_{\varepsilon,M}}
\Bigl[\frac{\lambda}{4}\varphi(x)^4+\frac{m^2-r_{\varepsilon,M}}2\varphi(x)^2
+\frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)\Bigr].
\tag{4.1}
$$

With $\psi_n=\varepsilon^{(3-2s)/2}\varphi(\varepsilon n)$, $n\in\Lambda_L=(\mathbb Z/L\mathbb Z)^3$, $L=M/\varepsilon$, $N=L^3$, prior `smy4nezdq/m2` eq. (2.22) gives

$$
S_{\varepsilon,M}(\varphi)
=2\Bigl[\frac12\langle\psi,L_s^{\rm unit}\psi\rangle
+\sum_{n\in\Lambda_L}\Bigl(\frac{\tau\varepsilon^{2s}}2\psi_n^2
+\frac{\lambda\varepsilon^{4s-3}}4\psi_n^4\Bigr)\Bigr],
\qquad \tau:=m^2-r_{\varepsilon,M}.
\tag{4.2}
$$

Thus (4.2) is the measure (0.1) with
$$
c=2,\qquad a=(\tau)\varepsilon^{2s}=(m^2-r_{\varepsilon,M})\varepsilon^{2s},\qquad
g=\lambda\varepsilon^{4s-3}>0\quad(s>3/4),\qquad N=(M/\varepsilon)^3.
\tag{4.3}
$$

### 4.2 The scaled criterion

Assume $a<0$ and set
$$
C_\varepsilon:=\frac{-a}{g}=\frac{(r_{\varepsilon,M}-m^2)\varepsilon^{3-2s}}{\lambda}>0.
\tag{4.4}
$$
The lower bound in Theorem 3.1 reads
$$
\mathbb E_{\nu_{\varepsilon,M}}[\bar\psi^2]\ \ge\
\frac16\Bigl(C_\varepsilon+\sqrt{C_\varepsilon^2+\frac{6}{gN}}\Bigr)-\frac12G_s^L(0),
\qquad
gN=\lambda M^3\varepsilon^{4s-6}\to\infty\quad(s<3/2),
\tag{4.5}
$$
and $G_s^L(0)\to A_{3,s}=G_s(0)$ as $L=M/\varepsilon\to\infty$. Hence

$$
\liminf_{\varepsilon\downarrow0} C_\varepsilon>\frac32 A_{3,s}
\quad\Longrightarrow\quad
\exists\,\delta>0:\quad
\mathbb E_{\nu_{\varepsilon,M}}[\bar\psi^2]\ge\delta,
\quad
\chi_\psi:=N\mathbb E_{\nu_{\varepsilon,M}}[\bar\psi^2]\ge N\delta
\tag{4.6}
$$
for all sufficiently small $\varepsilon$ along the sequence. The unscaled lattice susceptibility is $\chi_\varphi=\varepsilon^{-(3-2s)}\chi_\psi\ge N\delta\,\varepsilon^{-(3-2s)}$.

The formal one-loop tadpole counterterm (`smy4920nh/m6`, Proposition 4.6) is
$$
r_{\varepsilon,M}^{(1)}\sim 3\lambda C^{(0)}_\varepsilon(0,0)
\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3},
\tag{4.7}
$$
so $C_\varepsilon^{(1)}\to\frac32A_{3,s}$: the one-loop point is exactly the boundary in (4.6). Any sequence with $r_{\varepsilon,M}$ strictly above (4.7) in the scaled sense $C_\varepsilon>\frac32A_{3,s}+\eta$ is proved to have nonvanishing zero-mode variance and divergent unit-lattice susceptibility. If $r_{\varepsilon,M}$ sits at or below the one-loop coefficient (for example because the two-loop sunset mass correction is negative, as in standard $\varphi^4$ perturbation theory), (4.6) gives no conclusion.

**What is *not* claimed.** We do not know the sign of $r_{\varepsilon,M}-r^{(1)}_{\varepsilon,M}$ at order $\varepsilon^{2s-3}$ for the exact DGR counterterm, so we make no assertion about clustering of actual DGR accumulation points. Moreover, as noted in `smy4nezdq/m2` Remark 2.2, a uniform lower bound on $\mathbb E[\bar\psi^2]$ for the rescaled unit-lattice field is a finite-volume statement; passing it to a continuum statement about clustering requires local covariance convergence of the rescaled field, which is not established by DGR. Under that additional hypothesis, the Wiener-lemma argument of `smy4nezdq/m2` Corollary 2.4 excludes a clustering limit, and our bound (4.6) supplies the required positive lower bound purely in terms of the bare counterterm.

### 4.3 Relation to the APS/Brascamp–Lieb window

The convex APS/Brascamp–Lieb regime requires $m^2-r_{\varepsilon,M}>0$, i.e. $a>0$ (prior `smy4nezdq/m5`, §5 and `smy4920nh/m6` §3). Since $r_{\varepsilon,M}\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}\to+\infty$ for fixed $\lambda,m>0$, every DGR sequence has $a<0$ for small $\varepsilon$; hence the APS/Brascamp–Lieb expansion does not apply. Our Theorem 3.1 now controls the opposite side of the nonconvex strip:
$$
a<-\frac{3g}{2}A_{3,s}=-3\lambda\varepsilon^{4s-3}A_{3,s}/2
\qquad(c=2),
\tag{4.8}
$$
proving zero-mode persistence and $\chi\ge N\delta$. The window left undecided by these two rigorous methods is
$$
-\frac{3g}{2}A_{3,s}\le a\le0
\quad\Longleftrightarrow\quad
0\le C_\varepsilon\le\frac32A_{3,s}.
\tag{4.9}
$$
Its width in $a$ is $\frac{3g}{2}A_{3,s}\sim\varepsilon^{4s-3}\downarrow0$, but in the scaled variable $C_\varepsilon$ it is order one and contains the exact critical point. The complete-graph benchmark below shows that this window is genuine even in mean field.

---

## 5. Exact complete-graph benchmark and the necessity of the gap

Take the complete graph $L_N=I-\frac1NJ$ (so $L_N^s=L_N$ for all $s>0$, prior `smy4nezdq/m2` §5) with the double-well action
$$
H_N(\varphi)=\frac{\lambda}{4}\sum_{i=1}^N\varphi_i^4-\frac1{2N}\Bigl(\sum_{i=1}^N\varphi_i\Bigr)^2.
\tag{5.1}
$$
This is (0.1) with
$$
c=1,\qquad a=-1,\qquad g=\lambda,\qquad L=L_N,\qquad G_L(0)=\frac{N-1}{N}.
\tag{5.2}
$$
Prior `smy4nezdq/m2` proved the exact mean-field transition at
$$
\lambda_c=\Bigl(\frac{2\Gamma(3/4)}{\Gamma(1/4)}\Bigr)^2\approx0.456946581044,
\tag{5.3}
$$
with $\lim_{N\to\infty}\mathbb E[\bar\varphi^2]=x_*(\lambda)^2>0$ for $\lambda<\lambda_c$ and $0$ for large $\lambda$. The same GHS concavity argument on the single-site integral $I_\lambda(s)=\int e^{-\lambda u^4/4+su}du$ gives the threshold for all $\lambda>\lambda_c$: writing $m_\lambda(s)=(\log I_\lambda)'(s)$, GHS gives $m'_\lambda(s)\le m'_\lambda(0)=\chi_0(\lambda)$, so $\Psi_\lambda(s)=s^2/2-\log I_\lambda(s)$ satisfies $\Psi_\lambda''(s)=1-m'_\lambda(s)>0$ when $\chi_0(\lambda)<1$ and has unique minimum at $0$. The exact disordered susceptibility then follows by Laplace's method: in the Hubbard–Stratonovich representation $Z(h)=\sqrt{N/2\pi}\int dy\,e^{-Ny^2/2}I_\lambda(y+h)^N$ one has $\partial_h^2\log Z=N\mathbb E_q[m'_\lambda(y)]+N^2\operatorname{Var}_q(m_\lambda(y))\to N\chi_0(\lambda)+N\chi_0(\lambda)^2/(1-\chi_0(\lambda))$, so the susceptibility per site is $\chi_\infty=\lim_{N\to\infty}N\mathbb E[\bar\varphi^2]=\chi_0(\lambda)/(1-\chi_0(\lambda))$.

For our bounds (2.1) and (3.1) at (5.2):
$$
M_{\rm low}(N,\lambda)=\frac{1+\sqrt{1+\frac{12\lambda}{N}}}{6\lambda},
\qquad
M_{\rm up}(\lambda)=\frac{1+\sqrt{1+4\lambda}}{2\lambda},
\qquad
t^2_{\rm low}=M_{\rm low}-\frac{N-1}{N}.
\tag{5.4}
$$
As $N\to\infty$, $t^2_{\rm low}\to\frac1{3\lambda}-1$, so Corollary 3.2 proves
$$
\lambda<\frac13
\quad\Longrightarrow\quad
\liminf_{N\to\infty}\mathbb E[\bar\varphi^2]\ge\frac1{3\lambda}-1>0.
\tag{5.5}
$$
The exact transition is at $\lambda_c\approx0.4569>\frac13$. Thus:

* for $\lambda<\frac13$, the rigorous criterion fires and correctly proves the ordered/zero-mode phase;
* for $\frac13\le\lambda<\lambda_c$, the exact model is still ordered ($x_*^2>0$) but the inequalities (2.1)–(3.1) cannot certify it;
* for $\lambda>\lambda_c$, the exact model is disordered with $\mathbb E[\bar\varphi^2]\to0$ and finite susceptibility, **even though $a=-1<0$**.

The last point is an exact counterexample (in the mean-field class, not in the DGR lattice class) to the statement that a negative quadratic coefficient alone forces a divergent susceptibility or nonvanishing constant-mode variance. Numerically at $\lambda=0.25$: $x_*=1.5751008$, $x_*^2=2.48094>1/3$; at $\lambda=1/2>\lambda_c$: $\chi_0=0.955978<1$, $N\mathbb E[\bar\varphi^2]\to\chi_0/(1-\chi_0)\approx21.7157$ (finite-size values $18.72,21.30,21.67$ at $N=10^3,10^4,10^5$ and $21.71$ at $N=10^6$, verified in `verify.py` with $Y_{\max}=30$), and $\mathbb E[\bar\varphi^2]\sim21.7157/N\to0$.

---

## 6. What is and is not established for DGR

**Proved exactly (finite volume, $0<s\le1$, every $a\in\mathbb R$):**
(i) the two-sided local-moment bounds (2.1);
(ii) the improved zero-mode and susceptibility lower bounds (3.1), (3.4), (3.6), (3.7);
(iii) the strong-coupling bound $\mathbb E[\bar\psi^2]\le1/\sqrt{cg}\to0$ uniformly in lattice size;
(iv) the DGR-scaled criterion (4.6) phrased in terms of the bare counterterm;
(v) the complete-graph exact benchmark and the gap $(1/3,\lambda_c)$.

**Conditional/not proved:**
(1) Whether the exact DGR mass counterterm satisfies (4.6). The formal one-loop counterterm lies exactly at the boundary; any positive higher-order shift in the scaled coefficient would prove nonclustering, while the usual negative sunset shift would make the criterion silent.
(2) Passage from a uniform unit-lattice zero-mode variance bound to continuum clustering statements requires local covariance convergence of the rescaled field (as in prior `smy4nezdq/m2` Remark 2.2); no such convergence is proved here.
(3) The unresolved strip $-\frac{3g}{2}A_{3,s}\le a\le0$ in DGR variables: no sharp threshold for the ordered/disordered transition is claimed. The complete-graph analysis shows that inequalities of the type proved here cannot be sharp in general.

---

## 7. References to archived inputs

All imported facts are taken from the archived reports in this repository:

* `smy4nezdq/m2`, *Constant-mode criteria, convex massive bounds, and an exact Curie–Weiss double-well phase for fractional $\Phi^4$*: Theorem 2.3 / eqs. (2.6), (2.8), (2.14) (zero-mode inequality), §2.4–2.6 (Green function threshold, DGR rescaling), §3 (Brascamp–Lieb convex bound), §5 (complete-graph model, $\lambda_c$, $x_*$).
* `smy4nezdq/m5`, *High-temperature cluster expansions, zero radius, and covariance domination*: Theorem 4.1 / eq. (4.7) (FKG sign $\mathbb E[\varphi_z^3\varphi_y]\ge0$), §5 (DGR one-loop convexity obstruction).
* `smy4920nh/m4`, *Correlation inequalities, infrared bounds, and phase structure for fractional lattice $\Phi^4$*: Theorem 3.2 / Remark 3.4 / eqs. (3.5), (3.7) (fractional Gaussian domination and energy bound), Theorems 2.1–2.2 (FKG/GKS).
* `smy4920nh/m6`, *Constructive estimates and power counting*: Proposition 4.5 (Brillouin-zone constant $A_{3,s}$, unit-lattice Green function at $s=1$ and Watson integral), Proposition 4.6 (one-loop mass counterterm $r\sim\frac{3\lambda}{2}A_{3,s}\varepsilon^{2s-3}$).
* `smy4pcj4c/m4`, *Ferromagnetic correlation inequalities for fractional $\Phi^4_3$*: Theorem 1.1, Corollaries 1.2–1.3 (GHS, pointwise $\kappa_4\le0$, Lebowitz $\mathbb E[\varphi^4]\le3M^2$, valid for every mass counterterm $r\in\mathbb R$).
* `smy4pcj4c/m3` and `smy45encj/m1` (spectral fractional lattice Laplacian, reflection positivity, Green function background).
