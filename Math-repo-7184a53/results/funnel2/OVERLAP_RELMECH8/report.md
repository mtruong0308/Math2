# Lorentz-covariant prescriptions and Källén–Lehmann spectral densities for the massive fractional propagator

**Member:** m8, swarm `smy5akore`  
**Direction:** d4 (massive fractional wave operator / covariant propagator)  
**Status:** complete, self-contained proof of the results below; deterministic verification in `verify.py`, saved output in `verify_output.txt` ending in `ALL CHECKS PASSED`.

---

## 0. Summary

Let $d\ge1$, $n=d+1$, $m>0$, $p=(p^0,\mathbf p)$ a Minkowski covector with
\[
p^2=(p^0)^2-|\mathbf p|^2,\qquad \Box=\partial_t^2-\Delta_{\mathbf x},\qquad P_m=\Box+m^2.
\]
We settle Open Problem 5 of Part I of `results/relativistic_mechanics_findings.tex` for the massive fractional propagator. The main exact statements are:

1. **Boundary values and branch jump.** Put
   \[
   h_\alpha(z):=(m^2-z)^{-\alpha},
   \]
   principal branch on $\mathbb C\setminus[m^2,\infty)$ with $h_\alpha(z)>0$ for real $z<m^2$. For every noninteger $\alpha>0$ the two boundary values
   \[
   h_\alpha^\pm(p):=\lim_{\varepsilon\downarrow0}h_\alpha(p^2\pm i\varepsilon)
   \]
   exist as tempered Lorentz-invariant distributions, and
   \[
   h_\alpha^+(p)-h_\alpha^-(p)
   =2i\sin(\pi\alpha)\,F_\alpha(p),
   \qquad
   F_\alpha(p):=\Theta(p^2-m^2)\,(p^2-m^2)^{-\alpha},
   \tag{0.1}
   \]
   where $F_\alpha$ is the standard analytic family (locally integrable for $0<\alpha<1$, finite part for $\alpha\ge1$). At $\alpha=1$ the jump is $2\pi i\,\delta(p^2-m^2)$.

2. **Källén–Lehmann spectral density and sharp positivity threshold.** The mass spectral density determined by (0.1) is
   \[
   \rho_\alpha(s):=\frac{\sin(\pi\alpha)}{\pi}(s-m^2)^{-\alpha},
   \qquad s>m^2.
   \tag{0.2}
   \]
   It is a nonnegative measure on $[m^2,\infty)$ if and only if
   \[
   0<\alpha\le 1,
   \]
   with
   \[
   h_\alpha(z)=\int_{m^2}^\infty \frac{\rho_\alpha(s)}{s-z}\,ds
   \quad(0<\alpha<1),\qquad
   h_1(z)=\int_{m^2}^\infty\frac{\delta(s-m^2)}{s-z}\,ds.
   \tag{0.3}
   \]
   For every $\alpha>1$ (integer or noninteger) there is **no** positive Radon measure $\mu$ on $[m^2,\infty)$ and **no** polynomial $P$ such that
   $h_\alpha(z)=P(z)+\int_{m^2}^\infty (s-z)^{-1}d\mu(s)$ off the cut. Thus polynomial contact-term (Pauli–Villars-like) subtractions cannot repair the spectral positivity for $\alpha>1$.

3. **Classification of the Lorentz-covariant prescriptions.** Let $G_R^{(\alpha)}$ and $G_A^{(\alpha)}$ be the retarded and advanced kernels, with Fourier multipliers obtained from the future and past tubes:
   \[
   G_R^{(\alpha)}(p)=\lim_{\varepsilon\downarrow0}
     \bigl(m^2-(p^0+i\varepsilon)^2+|\mathbf p|^2\bigr)^{-\alpha},
   \qquad
   G_A^{(\alpha)}(p)=G_R^{(\alpha)}(-p).
   \tag{0.4}
   \]
   For every noninteger $\alpha>0$ (and in the limit $\alpha=1$),
   \[
   G_R^{(\alpha)}=h_\alpha^+-\mathbf 1_{\{p^0<0\}}\bigl(h_\alpha^+-h_\alpha^-\bigr),
   \qquad
   G_A^{(\alpha)}=h_\alpha^-+\mathbf 1_{\{p^0<0\}}\bigl(h_\alpha^+-h_\alpha^-\bigr),
   \tag{0.5}
   \]
   so that
   \[
   G_R^{(\alpha)}+G_A^{(\alpha)}=h_\alpha^++h_\alpha^-,
   \qquad
   G_R^{(\alpha)}-G_A^{(\alpha)}
     =\operatorname{sgn}(p^0)\bigl(h_\alpha^+-h_\alpha^-\bigr).
   \tag{0.6}
   \]
   The Feynman-type and anti-Feynman-type prescriptions are $h_\alpha^+$ and $h_\alpha^-$ respectively; in particular they are not retarded causal for any noninteger $\alpha>0$ (nor for $\alpha=1$).

4. **Causal Källén–Lehmann subordination for $0<\alpha<1$.** For every $d\ge1$, $m>0$, and $0<\alpha<1$,
   \[
   G_\alpha^{(d,m)}
   =\int_{m^2}^\infty \rho_\alpha(s)\,G_1^{(d,\sqrt{s})}\,ds
   \tag{0.7}
   \]
   in $\mathcal S'(\mathbb R^{1,d})$ (understood as an Abel limit, see Theorem 5.1). Here $G_1^{(d,M)}$ is the ordinary massive Klein–Gordon retarded kernel of mass $M$. Thus the fractional causal propagator is an exact positive superposition of local retarded massive propagators, with the same weight (0.2).

5. **Threshold-subtracted finite-part representation for $1<\alpha<2$.** For $z\notin[m^2,\infty)$,
   \[
   h_\alpha(z)=\frac{\sin(\pi\alpha)}{\pi}
   \operatorname{F.p.}\int_{m^2}^\infty \frac{(s-m^2)^{-\alpha}}{s-z}\,ds,
   \tag{0.8}
   \]
   where the finite part is explicit:
   \[
   \operatorname{F.p.}\int_{m^2}^\infty\frac{(s-m^2)^{-\alpha}}{s-z}\,ds
   =-\frac{1}{\alpha-1}\int_{m^2}^\infty
     \frac{(s-m^2)^{1-\alpha}}{(s-z)^2}\,ds.
   \tag{0.9}
   \]
   The right side is convergent and negative for real $z<m^2$; this is the precise one-subtraction (“Pauli–Villars-like”) dispersion relation at threshold and shows again that the would-be weight is not a positive measure.

6. **Endpoints.** As $\alpha\uparrow1$, $\rho_\alpha(s)\,ds\to\delta(s-m^2)$ weakly on $[m^2,\infty)$; at $\alpha=1$ one recovers exactly the local massive Klein–Gordon retarded kernel and its positive $\delta$ Källén–Lehmann weight. As $\alpha\downarrow0$ the density tends to $0$ (a contact term in position space).

The branch point at $p^2=m^2$ is therefore completely classified for the four canonical Lorentz-covariant prescriptions, and the only positive Källén–Lehmann situation is $0<\alpha\le1$.

---

## 1. Setting, archived inputs, and notation

We use the conventions of Part I of `results/relativistic_mechanics_findings.tex`:
\[
\eta=\operatorname{diag}(1,-1,\dots,-1),\quad
k\cdot x=k^0x^0-\mathbf k\cdot\mathbf x,\quad
k^2=(k^0)^2-|\mathbf k|^2,
\]
\[
\widehat f(k)=\int_{\mathbb R^{1,d}}e^{ik\cdot x}f(x)\,dx,
\qquad
f(x)=\frac1{(2\pi)^{1+d}}\int e^{-ik\cdot x}\widehat f(k)\,dk.
\tag{1.1}
\]
For a future-cone supported distribution $K$, Laplace transform $\mathcal L K(q)=\langle K,e^{-q\cdot x}\rangle$ is related to the Fourier multiplier by $q=-ik$; in particular $q^2=-k^2$.

The archived follow-up `results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m6/report.md` defines, for every $d\ge1$, $m>0$, $\alpha>0$, the unique future-supported tempered distribution $G_\alpha^{(d,m)}$ with
\[
\mathcal L G_\alpha^{(d,m)}(q)=(q^2+m^2)^{-\alpha}
\quad(q\text{ in the future tube}),
\tag{1.2}
\]
and proves:
- its support is the full closed future cone $\overline V_+$ for every $\alpha>0$, $m>0$ (no Huygens order);
- for $\alpha>\alpha_0=(d-1)/2$ it is the explicit locally integrable Bessel function (formula (0.4) there);
- for every $\alpha>0$ its restriction to $V_+$ is the Bessel function (0.6) there, via the finite-derivative representation $G_\alpha=P_m^N G_{\alpha+N}$ (0.5) there;
- it is never a positive distribution for $m>0$.

Those results are used as inputs and are not reproved. The present report adds the momentum-space branch and prescription classification, the Källén–Lehmann positivity/no-go theorems, and the exact causal subordination formula.

The open point addressed is quoted from `results/relativistic_mechanics_findings.tex`, Part I, §10, item 5:

> **Branch/pole prescriptions for mass-shell fractional equations.** The analytic function $(k^2-m^2)^\alpha$ has a branch point at the mass shell for noninteger $\alpha$. A classification of Lorentz-covariant boundary-value prescriptions (retarded, Feynman, Pauli–Villars-like subtractions) and their Källén–Lehmann spectral densities is needed.

The fractional propagator is the inverse power $(m^2-p^2)^{-\alpha}$; the same branch point $p^2=m^2$ is involved, and the prescriptions below classify its boundary values and spectral discontinuity.

We use $p$ rather than $k$ below; $p^2=m^2$ is the mass shell, equivalently $q^2=-m^2$ in the Laplace variable. Since $(m^2-p^2)^{-\alpha}$ and $(p^2-m^2)^{-\alpha}$ differ only by a constant phase $e^{\pm i\pi\alpha}$ depending on the chosen boundary, no positivity statement depends on that convention; we state the exact phase relation in (2.4).

---

## 2. The analytic function $h_\alpha$ and its boundary values

Let
\[
h_\alpha(z):=(m^2-z)^{-\alpha}
\]
be the principal branch on $\mathbb C\setminus[m^2,\infty)$, with argument of $m^2-z$ in $(-\pi,\pi)$ and $h_\alpha(z)>0$ for real $z<m^2$. Its only singularity is a branch point at $z=m^2$ and a cut along $[m^2,\infty)$.

### Lemma 2.1 (boundary values)
For every noninteger $\alpha>0$,
\[
h_\alpha^\pm(p):=\lim_{\varepsilon\downarrow0}h_\alpha(p^2\pm i\varepsilon)
\]
exist as tempered Lorentz-invariant distributions on $\mathbb R^{1,d}$. For $0<\alpha<1$ they are locally integrable functions, with
\[
h_\alpha^\pm(p)=
\begin{cases}
(m^2-p^2)^{-\alpha},&p^2<m^2,\\[2mm]
e^{\pm i\pi\alpha}(p^2-m^2)^{-\alpha},&p^2>m^2.
\end{cases}
\tag{2.1}
\]
For $\alpha>1$ they are obtained by repeated differentiation in the parameter $m^2$ from the range $0<\alpha<1$; in particular they remain tempered distributions.

*Proof.* For $0<\alpha<1$ and $s=p^2>m^2$,
$m^2-(s+i0)=-(s-m^2)-i0$ has argument $-\pi$, hence
$h_\alpha(s+i0)=e^{i\pi\alpha}(s-m^2)^{-\alpha}$; for $s-i0$ the argument is $+\pi$, giving $e^{-i\pi\alpha}$. Both are locally integrable near $s=m^2$ because $\alpha<1$, and they define tempered distributions (they are pullbacks of a polynomially bounded function of the invariant $p^2$ with an integrable normal singularity along the cut). The parameter identity
\[
\frac{\partial}{\partial m^2}h_\alpha(z)=-\alpha\,h_{\alpha+1}(z)
\tag{2.2}
\]
and the fact that boundary values commute with parameter differentiation extend the construction inductively from $(0,1)$ to every interval $(k,k+1)$; writing an arbitrary $\alpha>0$ as $\alpha=\beta+N$ with $0<\beta<1$,
\[
h_{\alpha}(z)=\frac{(-1)^N}{\beta(\beta+1)\cdots(\beta+N-1)}
  \left(\frac{\partial}{\partial m^2}\right)^N h_\beta(z).
\tag{2.3}
\]
This preserves temperedness and Lorentz invariance. At integer $\alpha$ the same boundary values exist as distributions with pole-type singularities on $p^2=m^2$; we treat $\alpha=1$ explicitly below. $\square$

**Phase relation to the standard notation.** On the cut, the standard Feynman combination $(p^2-m^2+i0)^{-\alpha}$ satisfies
\[
h_\alpha^+(p)=e^{i\pi\alpha}(p^2-m^2+i0)^{-\alpha},
\qquad
h_\alpha^-(p)=e^{-i\pi\alpha}(p^2-m^2-i0)^{-\alpha},
\tag{2.4}
\]
with the principal branches. Thus $h_\alpha^+$ is the Feynman-type boundary prescription up to the fixed constant phase $e^{i\pi\alpha}$; at $\alpha=1$ this phase is $-1$ and $h_1^+=-(p^2-m^2+i0)^{-1}$. The constant phase has no effect on the jump sign or on positivity of the spectral weight.

### Lemma 2.2 (jump across the cut)
For every noninteger $\alpha>0$, as distributions on $\mathbb R^{1,d}$,
\[
h_\alpha^+(p)-h_\alpha^-(p)
=2i\sin(\pi\alpha)\,F_\alpha(p),
\qquad
F_\alpha(p):=\Theta(p^2-m^2)\,(p^2-m^2)^{-\alpha},
\tag{2.5}
\]
where $F_\alpha$ is defined by analytic continuation in $\alpha$ (locally integrable for $0<\alpha<1$, finite part for $\alpha\ge1$). At $\alpha=1$,
\[
h_1^+-h_1^-=2\pi i\,\delta(p^2-m^2).
\tag{2.6}
\]

*Proof.* For $0<\alpha<1$, (2.1) gives on $p^2>m^2$
\[
h_\alpha^+-h_\alpha^-=(e^{i\pi\alpha}-e^{-i\pi\alpha})(p^2-m^2)^{-\alpha}
=2i\sin(\pi\alpha)(p^2-m^2)^{-\alpha},
\]
and both sides vanish on $p^2<m^2$ except at the cut. This proves (2.5) in the strip $0<\alpha<1$.

For the extension, let $F_\alpha=\Theta(p^2-m^2)(p^2-m^2)^{-\alpha}$. The distributional analytic family satisfies
\[
\frac{\partial}{\partial m^2}F_\alpha=\alpha F_{\alpha+1}
\tag{2.7}
\]
(initially for $0<\alpha<1$ by direct differentiation of the locally integrable function, then by analytic continuation in $\alpha$). Using (2.2) and (2.7),
\[
-\frac1\alpha\frac{\partial}{\partial m^2}\bigl(2i\sin(\pi\alpha)F_\alpha\bigr)
= -2i\sin(\pi\alpha)F_{\alpha+1}
=2i\sin(\pi(\alpha+1))F_{\alpha+1}.
\]
Together with the definition of $h_{\alpha+1}=-\alpha^{-1}\partial_{m^2}h_\alpha$, this proves (2.5) inductively from one strip to the next. The limit $\alpha\to1$ of $2i\sin(\pi\alpha)F_\alpha$ is $2\pi i\,\delta(p^2-m^2)$, because for $\alpha=1-\varepsilon$ one has $\sin(\pi(1-\varepsilon))u^{-1+\varepsilon}\to\pi\delta(u)$ in $\mathcal S'(\mathbb R)$. $\square$

---

## 3. Källén–Lehmann densities and the sharp positivity threshold

### Lemma 3.1 (Beta identity)
For $0<\alpha<1$ and $A\in\mathbb C\setminus(-\infty,0]$,
\[
\int_0^\infty \frac{u^{-\alpha}}{u+A}\,du
=\frac{\pi}{\sin(\pi\alpha)}\,A^{-\alpha}.
\tag{3.1}
\]
This is the classical Beta integral with $u=A t$:
$\int_0^\infty u^{-\alpha}(u+A)^{-1}du
=A^{-\alpha}\int_0^\infty t^{-\alpha}(1+t)^{-1}dt
=A^{-\alpha}\Gamma(1-\alpha)\Gamma(\alpha)
=A^{-\alpha}\pi/\sin(\pi\alpha)$.

### Theorem 3.2 (positive Källén–Lehmann representation for $0<\alpha\le1$)
Let $m>0$.
1. For $0<\alpha<1$ and $z\in\mathbb C\setminus[m^2,\infty)$,
   \[
   h_\alpha(z)
   =\int_{m^2}^\infty
     \frac{\sin(\pi\alpha)}{\pi}\frac{(s-m^2)^{-\alpha}}{s-z}\,ds.
   \tag{3.2}
   \]
   The density
   \[
   \rho_\alpha(s)=\frac{\sin(\pi\alpha)}{\pi}(s-m^2)^{-\alpha}>0,
   \qquad s>m^2,
   \]
   is positive and locally integrable on $[m^2,\infty)$ with an integrable inverse-power singularity at threshold.
2. At $\alpha=1$,
   \[
   h_1(z)=\frac{1}{m^2-z}=\int_{m^2}^\infty\frac{\delta(s-m^2)}{s-z}\,ds,
   \tag{3.3}
   \]
   a positive measure concentrated at the mass shell.
3. Consequently $h_\alpha^+$ is the boundary value of a positive Källén–Lehmann superposition of local propagators $(s-p^2-i0)^{-1}$ with positive weight $\rho_\alpha$, and the corresponding positive-energy spectral weight
   $2\pi\theta(p^0)\,\theta(p^2-m^2)\rho_\alpha(p^2)$ is positive.

*Proof.* Apply (3.1) with $A=m^2-z$:
\[
\int_{m^2}^\infty\frac{(s-m^2)^{-\alpha}}{s-z}\,ds
=\int_0^\infty\frac{u^{-\alpha}}{u+A}\,du
=\frac{\pi}{\sin(\pi\alpha)}(m^2-z)^{-\alpha}.
\]
Multiplying by $\sin(\pi\alpha)/\pi$ gives (3.2). The sign of $\rho_\alpha$ is the sign of $\sin(\pi\alpha)$, positive on $(0,1)$. The statements about $h_\alpha^+$ follow by taking $z=p^2+i0$ in (3.2) and using the Stieltjes boundary-value formula. For $\alpha=1$, (3.3) is immediate. $\square$

### Theorem 3.3 (no positive Källén–Lehmann representation for any $\alpha>1$, even with polynomial subtractions)
Let $\alpha>1$, $m>0$. There do not exist a positive Radon measure $\mu$ on $[m^2,\infty)$ and a polynomial $P$ such that
\[
h_\alpha(z)=P(z)+\int_{m^2}^\infty\frac{d\mu(s)}{s-z}
\qquad\text{for all }z\in\mathbb C\setminus[m^2,\infty)\text{ real }z<m^2.
\tag{3.4}
\]
In particular, no polynomial contact-term (“Pauli–Villars-like” subtraction) can produce a positive spectral density for $\alpha>1$, whether $\alpha$ is noninteger or integer.

*Proof.* Suppose (3.4) holds. For real $z=-R<m^2$, $R>0$,
\[
0<h_\alpha(-R)=(R+m^2)^{-\alpha}
=P(-R)+F(R),
\qquad
F(R):=\int_{m^2}^\infty\frac{d\mu(s)}{s+R}\ge0.
\tag{3.5}
\]
By dominated convergence $F(R)\downarrow0$ as $R\to\infty$: fixing any $R_0>0$, the equality (3.4) at $z=-R_0$ makes $1/(s+R_0)$ integrable against $\mu$, and $0\le1/(s+R)\le1/(s+R_0)$ for $R\ge R_0$. Moreover $F(R)$ is finite for every $R>0$ because the left side of (3.4) is finite.

If $P$ has degree $d\ge1$, then $|P(-R)|\to\infty$ as $R\to\infty$ while $F(R)\downarrow0$, contradicting $P(-R)+F(R)\to0$. Hence $P\equiv c$ is constant, and then $c+F(R)\to c$ must equal $0$, so $c=0$ and $P\equiv0$.

Now suppose $\mu\ne0$. Choose $s_0>m^2$ such that $c_0:=\mu([m^2,s_0])>0$ (possible because $\mu$ is a nonzero Radon measure on $[m^2,\infty)$). Then for all $R>0$,
\[
F(R)=\int_{m^2}^\infty\frac{d\mu(s)}{s+R}
\ge \int_{[m^2,s_0]}\frac{d\mu(s)}{s_0+R}
=\frac{c_0}{s_0+R}.
\tag{3.6}
\]
On the other hand (3.5) with $P=0$ gives $F(R)=(R+m^2)^{-\alpha}$. For $\alpha>1$,
\[
\frac{(R+m^2)^{-\alpha}}{c_0/(s_0+R)}
=\frac{s_0+R}{c_0(R+m^2)^\alpha}\longrightarrow0
\qquad(R\to\infty),
\]
contradicting (3.6) for large $R$. Hence $\mu=0$ and $h_\alpha\equiv P$, impossible for a non-polynomial $h_\alpha$ (and also impossible for integer $\alpha\ge2$ because $h_\alpha(z)\to0$ while nonzero polynomial does not). $\square$

### Corollary 3.4 (sharp threshold)
For the massive fractional propagator $h_\alpha(p^2)=(m^2-p^2)^{-\alpha}$ with $m>0$, a nonnegative Källén–Lehmann mass measure on $[m^2,\infty)$ exists if and only if
\[
0<\alpha\le1.
\]
At $\alpha=1$ it is the positive atom $\delta(s-m^2)$; for $0<\alpha<1$ it is the positive density (0.2). For every $\alpha>1$ no positive Källén–Lehmann measure exists, with or without polynomial subtractions. $\square$

**Remark 3.5 (sign bands beyond $\alpha=1$).** For noninteger $\alpha\in(1,2)$ the cut density (0.2) is strictly negative on all of $(m^2,\infty)$ and nonintegrable at threshold. For $\alpha\in(2k,2k+1)$ ($k\ge1$) one has $\sin(\pi\alpha)>0$ on the cut, but $(s-m^2)^{-\alpha}$ is nonintegrable at threshold to order $>1$ and its finite-part lift is not a Radon measure; Theorem 3.3 rules out a positive measure in every case $\alpha>1$. Thus the obstruction for $\alpha>1$ is twofold: wrong sign in $(1,2)$ (and alternating bands) and nonintegrability at the branch threshold in every band, and neither is curable by polynomial contact terms. $\square$

---

## 4. Classification of Lorentz-covariant boundary prescriptions

We now identify the canonical prescriptions.

### Definition 4.1 (the four prescriptions)
Let $\alpha>0$.
- **Feynman-type and anti-Feynman-type:** the boundary values $h_\alpha^+$ and $h_\alpha^-$ of $h_\alpha(p^2)$ from the upper and lower half-planes of the invariant $p^2$, respectively.
- **Retarded and advanced:** the Fourier multipliers of the causal kernels with Laplace symbols $(q^2+m^2)^{-\alpha}$ in the future and past tubes:
  \[
  G_R^{(\alpha)}(p):=\lim_{\varepsilon\downarrow0}
    \bigl(m^2-(p^0+i\varepsilon)^2+|\mathbf p|^2\bigr)^{-\alpha},
  \tag{4.1}
  \]
  \[
  G_A^{(\alpha)}(p):=\lim_{\varepsilon\downarrow0}
    \bigl(m^2-(p^0-i\varepsilon)^2+|\mathbf p|^2\bigr)^{-\alpha}
    =G_R^{(\alpha)}(-p).
  \tag{4.2}
  \]

The future-tube formula (4.1) is exactly the Fourier transform of the archived future-supported kernel $G_\alpha^{(d,m)}$: with $q=-ik$, the boundary condition $\operatorname{Im}k$ future timelike is $k=p+i0$ in the time component, and $q^2=-k^2=-(p^0+i0)^2+|\mathbf p|^2$.

### Theorem 4.2 (exact prescription relations)
Let $\alpha>0$ be noninteger (the formulas extend to $\alpha=1$ by the continuous limit with $h_1^+-h_1^-=2\pi i\delta(p^2-m^2)$). On $\mathbb R^{1,d}$ as tempered distributions,
\[
G_R^{(\alpha)}
=h_\alpha^+-\mathbf 1_{\{p^0<0\}}\bigl(h_\alpha^+-h_\alpha^-\bigr),
\tag{4.3}
\]
\[
G_A^{(\alpha)}
=h_\alpha^-+\mathbf 1_{\{p^0<0\}}\bigl(h_\alpha^+-h_\alpha^-\bigr).
\tag{4.4}
\]
Equivalently, using $J_\alpha:=h_\alpha^+-h_\alpha^-$,
\[
G_R^{(\alpha)}+G_A^{(\alpha)}=h_\alpha^++h_\alpha^-,
\qquad
G_R^{(\alpha)}-G_A^{(\alpha)}=\operatorname{sgn}(p^0)J_\alpha.
\tag{4.5}
\]
Moreover:
1. $G_R^{(\alpha)}$ is supported in $\overline V_+$ and $G_A^{(\alpha)}$ in $\overline V_-$.
2. $h_\alpha^+$ and $h_\alpha^-$ are not retarded causal for any noninteger $\alpha>0$ (nor at $\alpha=1$).
3. On the spacelike region $p^2<m^2$, all four prescriptions coincide and equal the real positive function $(m^2-p^2)^{-\alpha}$.
4. For $\alpha=1$, (4.5) becomes the standard local massive Klein–Gordon identities with $J_1=2\pi i\,\delta(p^2-m^2)$.

*Proof.* On the real momentum space, shift the time component in (4.1). For $p^0>0$,
\[
(p^0+i\varepsilon)^2-|\mathbf p|^2
=p^2+2i\varepsilon p^0-\varepsilon^2=p^2+i0,
\]
so $(m^2-(p^0+i\varepsilon)^2+|\mathbf p|^2)^{-\alpha}
\to h_\alpha(p^2+i0)=h_\alpha^+(p)$.

For $p^0<0$ the shift is $p^2-i0$, so the limit is $h_\alpha(p^2-i0)=h_\alpha^-(p)$. Since $h_\alpha^+=h_\alpha^-$ away from the cut $p^2\ge m^2$, this is exactly (4.3). The advanced formula (4.2) follows by replacing $p^0$ with $-p^0$, giving (4.4). Adding and subtracting (4.3)–(4.4) gives (4.5).

Statement 1 is the archived support theorem for $G_\alpha^{(d,m)}$ (its future support), and $G_A(p)=G_R(-p)$ reflects it to $\overline V_-$. For statement 2, (4.3) shows
$h_\alpha^+-G_R^{(\alpha)}=\mathbf 1_{\{p^0<0\}}J_\alpha$. For noninteger $\alpha$, $J_\alpha=2i\sin(\pi\alpha)\Theta(p^2-m^2)(p^2-m^2)^{-\alpha}$ is nonzero on the open past timelike region $p^0<-\sqrt{|\mathbf p|^2+m^2}$ because $\sin(\pi\alpha)\ne0$; hence the difference is a nonzero distribution. If $h_\alpha^+$ were supported in $\overline V_+$, uniqueness of the Laplace transform would force $h_\alpha^+=G_R^{(\alpha)}$, contradiction. At $\alpha=1$, $J_1=2\pi i\delta(p^2-m^2)$ is nonzero on the past sheet. The anti-Feynman case is analogous. Statement 3 follows from (2.1) and (4.3)–(4.4), since $J_\alpha$ vanishes on $p^2<m^2$. Statement 4 is the local limit. $\square$

**Interpretation.** Theorem 4.2 gives the complete classification of the four canonical Lorentz-covariant prescriptions attached to the branch point $p^2=m^2$:
- $h_\alpha^+$ (Feynman-type), $h_\alpha^-$ (anti-Feynman-type), $G_R^{(\alpha)}$ (retarded), $G_A^{(\alpha)}$ (advanced);
- they differ only on the timelike cut $p^2\ge m^2$;
- retarded and advanced differ from Feynman/anti-Feynman by the mass-shell-supported term $\mathbf 1_{\{p^0<0\}}J_\alpha$;
- the principal value average $(G_R+G_A)/2=(h_\alpha^++h_\alpha^-)/2$ is the real symmetrization;
- polynomial shifts $h_\alpha^{(P)}=h_\alpha-P(p^2)$ shift all four prescriptions by the same real polynomial and leave $J_\alpha$ unchanged, hence leave the Källén–Lehmann weight unchanged.

---

## 5. Causal subordination and the finite-part threshold subtraction

### Theorem 5.1 (positive retarded subordination for $0<\alpha<1$)
Let $d\ge1$, $m>0$, and $0<\alpha<1$. For every test function and in the Abel sense
\[
G_\alpha^{(d,m)}
=\lim_{\varepsilon\downarrow0}\int_{m^2}^\infty
e^{-\varepsilon s}\,\rho_\alpha(s)\,G_1^{(d,\sqrt{s})}\,ds
\quad\text{in }\mathcal S'(\mathbb R^{1,d}),
\tag{5.1}
\]
and the limit may be replaced by the distributional oscillatory integral in (0.7). Here $\rho_\alpha(s)=\frac{\sin(\pi\alpha)}{\pi}(s-m^2)^{-\alpha}$ and $G_1^{(d,\sqrt{s})}$ is the ordinary massive retarded Klein–Gordon kernel of mass $\sqrt{s}$ (the archived $G_\alpha^{(d,M)}$ at $\alpha=1$, $M=\sqrt{s}$).

*Proof.* Let $q$ be real future timelike, so $q^2>0$. By (3.1) with $A=q^2+m^2$,
\[
(q^2+m^2)^{-\alpha}
=\frac{\sin(\pi\alpha)}{\pi}\int_{m^2}^\infty
\frac{(s-m^2)^{-\alpha}}{s+q^2}\,ds
=\int_{m^2}^\infty \rho_\alpha(s)\,(q^2+s)^{-1}\,ds.
\tag{5.2}
\]
Now $(q^2+s)^{-1}=\mathcal L G_1^{(d,\sqrt{s})}(q)$ and $(q^2+m^2)^{-\alpha}=\mathcal L G_\alpha^{(d,m)}(q)$. For $\varepsilon>0$ put
\[
T_\varepsilon:=\int_{m^2}^\infty e^{-\varepsilon s}
\rho_\alpha(s)\,G_1^{(d,\sqrt{s})}\,ds.
\]
The exponential factor makes the integral converge in $\mathcal S'$ (the local massive Klein–Gordon kernels have at most polynomial growth in $\sqrt{s}$). Its Fourier multiplier is
\[
\widehat{T_\varepsilon}(p)
=\int_{m^2}^\infty e^{-\varepsilon s}\rho_\alpha(s)
\frac{ds}{s-\bigl((p^0+i0)^2-|\mathbf p|^2\bigr)},
\tag{5.3}
\]
where the denominator carries the future-tube prescription of $G_1^{(d,\sqrt{s})}$. As $\varepsilon\downarrow0$, (5.3) converges in $\mathcal S'$ to
\[
\int_{m^2}^\infty \frac{\rho_\alpha(s)}{s-A(p)}\,ds
=\bigl(m^2-A(p)\bigr)^{-\alpha},
\qquad
A(p):=(p^0+i0)^2-|\mathbf p|^2,
\tag{5.4}
\]
by the Stieltjes formula (3.2) applied on both sides of the cut; the right side is exactly $\widehat{G_\alpha^{(d,m)}}(p)$ from (4.1). Since Fourier transformation is an isomorphism of $\mathcal S'$, $T_\varepsilon\to G_\alpha^{(d,m)}$ as stated. $\square$

**Corollary 5.2.** For $0<\alpha<1$, $G_\alpha^{(d,m)}$ is an exact causal superposition of local massive Klein–Gordon retarded kernels with positive mass density $\rho_\alpha$. This gives an independent proof that its support is contained in $\overline V_+$ and hence finite propagation speed holds. $\square$

### Theorem 5.3 (threshold-subtracted finite-part representation for $1<\alpha<2$)
Let $1<\alpha<2$, $m>0$, and $z\in\mathbb C\setminus[m^2,\infty)$. Define
\[
\operatorname{F.p.}\int_{m^2}^\infty
\frac{(s-m^2)^{-\alpha}}{s-z}\,ds
:=\lim_{\epsilon\downarrow0}\left[
\int_{m^2+\epsilon}^\infty
\frac{(s-m^2)^{-\alpha}}{s-z}\,ds
-\frac{\epsilon^{1-\alpha}}{(\alpha-1)(\epsilon+m^2-z)}
\right].
\tag{5.5}
\]
Then the limit exists and
\[
\operatorname{F.p.}\int_{m^2}^\infty
\frac{(s-m^2)^{-\alpha}}{s-z}\,ds
=-\frac{1}{\alpha-1}\int_{m^2}^\infty
\frac{(s-m^2)^{1-\alpha}}{(s-z)^2}\,ds,
\tag{5.6}
\]
and consequently
\[
h_\alpha(z)=\frac{\sin(\pi\alpha)}{\pi}
\operatorname{F.p.}\int_{m^2}^\infty
\frac{(s-m^2)^{-\alpha}}{s-z}\,ds.
\tag{5.7}
\]
The same identity holds with $z=-q^2$ for every real future timelike $q$.

*Proof.* Put $u=s-m^2$, $A=m^2-z\notin(-\infty,0]$, and $\beta=\alpha-1\in(0,1)$. Integration by parts gives, for $\epsilon>0$,
\[
\int_\epsilon^\infty\frac{u^{-\alpha}}{u+A}\,du
=\frac{\epsilon^{-\beta}}{\beta(\epsilon+A)}
-\frac1\beta\int_\epsilon^\infty\frac{u^{-\beta}}{(u+A)^2}\,du.
\tag{5.8}
\]
Indeed $u^{-\alpha}=(-u^{-\beta}/\beta)'$ and the boundary term at infinity vanishes because $\beta>0$ while the boundary term at $\epsilon$ is the first term on the right. Letting $\epsilon\downarrow0$ gives (5.6). To evaluate the remaining integral, set $u=At$ (with the appropriate branch) or use the standard Beta integral:
\[
\int_0^\infty\frac{u^{-\beta}}{(u+A)^2}\,du
=A^{-\beta-1}\Gamma(1-\beta)\Gamma(1+\beta)
=A^{-\alpha}\frac{\pi\beta}{\sin(\pi\beta)}.
\]
Therefore
\[
-\frac1\beta\int_0^\infty\frac{u^{-\beta}}{(u+A)^2}\,du
=-A^{-\alpha}\frac{\pi}{\sin(\pi\beta)}
=A^{-\alpha}\frac{\pi}{\sin(\pi\alpha)},
\]
because $\sin(\pi\alpha)=\sin(\pi(1+\beta))=-\sin(\pi\beta)$. Multiplying by $\sin(\pi\alpha)/\pi$ gives $A^{-\alpha}=(m^2-z)^{-\alpha}=h_\alpha(z)$, proving (5.7). $\square$

**Remark 5.4 (why this is not a positive measure).** For $1<\alpha<2$ the finite-part expression (5.6) is negative for all real $A>0$ (equivalently for real $z<m^2$), because $\sin(\pi\alpha)<0$; it is the analytic continuation of the local integrable density (0.2) and requires one threshold subtraction. It is not a Radon measure, and Theorem 3.3 proves globally that no positive measure with any polynomial subtraction exists. This is the precise content of the “Pauli–Villars-like subtraction” alternative in the open problem: a subtraction makes the dispersion integral convergent, but it cannot convert the sign/nonintegrability obstruction at threshold into a positive Källén–Lehmann weight. $\square$

---

## 6. Endpoints and sharpness

### Proposition 6.1 (weak limit $\alpha\uparrow1$)
Let $\varphi\in C_c([m^2,\infty))$ and write $\psi(u):=\varphi(m^2+u)$, $u\ge0$. Then
\[
\lim_{\alpha\uparrow1}\int_{m^2}^\infty \rho_\alpha(s)\varphi(s)\,ds
=\varphi(m^2).
\tag{6.1}
\]
Thus the positive measures $\rho_\alpha(s)\,ds$ converge weakly to $\delta_{m^2}$ as $\alpha\uparrow1$, in agreement with the local $\alpha=1$ case (3.3).

*Proof.* Set $\alpha=1-\varepsilon$, $\varepsilon>0$. Then
\[
\int_{m^2}^\infty\rho_\alpha(s)\varphi(s)\,ds
=\frac{\sin(\pi\varepsilon)}{\pi}
\int_0^\infty u^{-1+\varepsilon}\psi(u)\,du.
\]
Let $M$ be such that $\operatorname{supp}\psi\subset[0,M]$. Choose $\delta\in(0,1)$. On $(0,\delta]$ we have $|\psi(u)-\psi(0)|\le\omega_\psi(\delta)$, where $\omega_\psi(\delta)\to0$ as $\delta\to0$ is the modulus of continuity of $\psi$. Hence
\[
\left|\int_0^\delta u^{-1+\varepsilon}(\psi(u)-\psi(0))\,du\right|
\le \omega_\psi(\delta)\frac{\delta^\varepsilon}{\varepsilon},
\]
while on $[\delta,M]$,
\[
\left|\int_\delta^M u^{-1+\varepsilon}(\psi(u)-\psi(0))\,du\right|
\le 2\|\psi\|_\infty\frac{M^\varepsilon-\delta^\varepsilon}{\varepsilon}.
\]
Using $\int_0^\delta u^{-1+\varepsilon}\psi(0)\,du=\delta^\varepsilon\psi(0)/\varepsilon$ and multiplying by $\sin(\pi\varepsilon)/\pi=O(\varepsilon)$, all terms except $\psi(0)$ vanish as $\varepsilon\downarrow0$ first, and then as $\delta\downarrow0$. Thus the limit is $\psi(0)=\varphi(m^2)$. $\square$

### Proposition 6.2 (limit $\alpha\downarrow0$)
For $\varphi$ as above,
\[
\int_{m^2}^\infty \rho_\alpha(s)\varphi(s)\,ds
\longrightarrow0\qquad(\alpha\downarrow0).
\tag{6.2}
\]
Indeed $\rho_\alpha(s)=\frac{\sin(\pi\alpha)}{\pi}(s-m^2)^{-\alpha}\to0$ pointwise on $s>m^2$ and is dominated on compact support; the corresponding propagator tends to the contact term $1$.

### Proposition 6.3 (local $\alpha=1$ limit)
At $\alpha=1$, $G_R^{(1)}$ is the archived massive Klein–Gordon retarded kernel of `smy59d7ve/m6` (with $1+1$ and $3+1$ formulas (0.9)–(0.10) there), and $G_R^{(1)}=h_1^+-\mathbf 1_{\{p^0<0\}}2\pi i\delta(p^2-m^2)$. The Källén–Lehmann mass measure is the positive atom $\delta_{m^2}$, and the subordination formula (0.7) collapses to the single term at $s=m^2$.

Thus the endpoint $\alpha=1$ is sharp in both directions:
- for $0<\alpha<1$ the weight is a positive continuous density and (0.7) holds as a positive mixture;
- at $\alpha=1$ it is a positive atom;
- for every $\alpha>1$ no positive Källén–Lehmann measure exists, even with polynomial subtractions. $\square$

---

## 7. Relation to archived work, scope, and what is not claimed

### 7.1 Archived and classical inputs

1. **Volume I, Part I** (`results/relativistic_mechanics_findings.tex`):
   - Minkowski and Fourier conventions (1.1);
   - the definitions of future-supported distributions, Laplace tube, and causal fractional inverse;
   - the statement of Open Problem 5 in §10, which is the open point settled here.
2. **`results/relativistic_mechanics_findings_iii/swarm_smy59d7ve_m6/report.md`**:
   - existence and uniqueness of the future-supported kernel $G_\alpha^{(d,m)}$ with Laplace transform $(q^2+m^2)^{-\alpha}$ (0.1);
   - its explicit Bessel form for $\alpha>\alpha_0=(d-1)/2$ (0.4), the finite-derivative representation for all $\alpha>0$ (0.5), the interior Bessel restriction (0.6), the full future-cone support (0.7), and the nonpositivity theorem for $m>0$.
3. **Classical distribution theory and special functions:** the principal branch of $(m^2-z)^{-\alpha}$, boundary values of holomorphic functions in a half-plane, the Beta integral and reflection formula $\Gamma(\alpha)\Gamma(1-\alpha)=\pi/\sin(\pi\alpha)$, the Stieltjes inversion formula, and Laplace-transform injectivity for future-cone supported distributions.

**Adjacent archive overlap check.** The Euclidean Stieltjes identity for the massive fractional Gaussian covariance $(p_E^2+m^2)^{-s}$ is already recorded in `results/fractional_qft_string_findings.tex` Part I §1.8 and in `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m3/report.md` eq. (1.2); the two-term mass-window moment problem is treated in `results/fractional_krein_space_findings/swarm_smy58rl4k_m7/report.md`. We do not claim those Euclidean density formulas or the elementary Stieltjes identity as new. The new content of this report is:
- the classification of the four Lorentz-covariant prescriptions and the exact identities (4.3)–(4.5);
- the no-go Theorem 3.3 for any $\alpha>1$ with polynomial contact-term subtractions;
- the causal retarded subordination formula (5.1)/(0.7) in $\mathcal S'(\mathbb R^{1,d})$;
- the explicit threshold-subtracted finite-part representation (5.5)–(5.7) for $1<\alpha<2$;
- the endpoint theorem (6.1) and the full all-$\alpha$ sharp threshold statement in the Lorentzian setting.

No literature-priority claim is made.

### 7.2 Scope and limitations

- **Setting.** Flat Minkowski space $\mathbb R^{1,d}$, $d\ge1$, $m>0$, translation-invariant Lorentz-covariant prescriptions built from $p^2=m^2$ and the future/past tubes. Curved spacetimes, finite temperature, and position-dependent/non-invariant operators are not treated.
- **Prescriptions.** We classify the four canonical Lorentz-covariant boundary prescriptions (retarded, advanced, Feynman-type, anti-Feynman-type) and polynomial contact-term subtractions. Multi-term heavy-mass superpositions or nonlocal modifications that change the cut are outside this result; the two-term mass-window model is in the adjacent Krein archive.
- **Positivity notion.** “Positive Källén–Lehmann measure” means positivity of the mass spectral measure on $[m^2,\infty)$ determined by the discontinuity (2.5). We do not prove Osterwalder–Schrader reflection positivity, Wightman reconstruction, or Hilbert-space unitarity of any interacting theory; those are separate questions.
- **Integer orders.** The main boundary-value/jump formulas are stated for noninteger $\alpha>0$; $\alpha=1$ is treated explicitly (and its limit agrees). Integer $\alpha\ge2$ has pole-type boundary distributions and is included in the no-go Theorem 3.3, but we do not write out the derivative-of-delta spectral densities separately.
- **Pauli–Villars.** The subtraction discussed is the polynomial contact-term subtraction and the explicit threshold subtraction (5.5)–(5.9). We do not claim a classification of all possible ghost-cancellation models with several higher-mass fields.
- **Numerical verification.** The numerical checks in `verify.py` (mpmath, mpmath quadrature, sympy identities) are consistency checks of the formulas and signs, not a substitute for the proofs.

---

## 8. Deterministic verification

The script `verify.py` runs deterministically from this directory and writes its output to `verify_output.txt`. It performs:
1. SymPy checks of $\Gamma(\alpha)\Gamma(1-\alpha)\sin(\pi\alpha)/\pi=1$, the recurrence $\partial_{m^2}h_\alpha=-\alpha h_{\alpha+1}$, the jump recurrence, the finite-part Beta coefficient, and the sign pattern of $\sin(\pi\alpha)$.
2. High-precision mpmath checks of the Stieltjes identity (3.2) for complex $z$ and $0<\alpha<1$ (using the smooth substitution $u=x^{1/(1-\alpha)}$), and of its real Laplace-variable version.
3. Checks of the finite-part identity (5.6)–(5.7) for $1<\alpha<2$ and of the regularized limit (5.5).
4. Pointwise boundary-value jump checks (2.5), phase relation (2.4), and the retarded/advanced/Feynman identities (4.3)–(4.5) at future-timelike, past-timelike, and spacelike momenta.
5. The limit $\alpha\to1^-$ of the density action on a test function.
6. Direct spacetime checks of the retarded subordination formula (0.7) in $d=3$ ($\alpha=0.9$) and $d=1$ ($\alpha=0.8$) against the explicit Bessel kernels of `smy59d7ve/m6`, with leading oscillatory tail correction.
7. The no-go asymptotic $R(R+m^2)^{-\alpha}\to0$ versus the positive-measure lower bound $\asymp R^{-1}$ for $\alpha>1$, and the endpoints $\alpha\uparrow1$ and $\alpha\downarrow0$.

The saved output ends with `ALL CHECKS PASSED`.
