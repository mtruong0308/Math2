# Small-order Weyl law for the one-dimensional quartic fractional oscillator

**Member:** m3, swarm `smy57rz97` (direction d1).  
**Target:** the general-$p$ case left open in the Scope section of archived report `smy56e487/m3` (swarm `smy56e487`, volume IV): the small-order Weyl law at fixed energy $E>\kappa$ was proved there only for quadratic confinement $p=2$. We settle the narrow case $d=1$, $p=4$ (quartic confinement).  
**Status:** complete, self-contained proof with explicit constants and deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. The archived quadratic case, the archived high-energy Weyl law, and the archived fixed-index order limit are not reproved; their role is recorded in `sources.md`.

---

## 0. Result in one page

Let $\kappa,g>0$, $0<\alpha\le 2$, and on $L^2(\mathbb R)$ let
$$
H_{\alpha,\kappa,g}^{(4)}:=\kappa\,|D|^\alpha+g\,x^4,
\qquad \widehat{|D|^\alpha f}(\xi)=|\xi|^\alpha\widehat f(\xi),
\tag{0.1}
$$
be the self-adjoint operator associated with the closed nonnegative form
$$
q_{\alpha,\kappa,g}(f)
=\kappa\int_{\mathbb R}|\xi|^\alpha|\widehat f(\xi)|^2\,d\xi
+g\int_{\mathbb R}x^4|f(x)|^2\,dx ,
\tag{0.2}
$$
on the form domain $H^{\alpha/2}(\mathbb R)\cap L^2(\mathbb R,x^4\,dx)$. Its spectrum is purely discrete; write
$0<E_0(\alpha)\le E_1(\alpha)\le\cdots$ for the eigenvalues counted with multiplicity and
$$
N_\alpha(E):=\#\{n\in\mathbb N_0:E_n(\alpha)\le E\}.
\tag{0.3}
$$

Define the quartic phase-space Weyl constant
$$
W_{\alpha,4}(E):=
\frac{1}{2\pi}\operatorname{Area}\{(x,\xi)\in\mathbb R^2:\ \kappa|\xi|^\alpha+g|x|^4\le E\}
=\frac{2}{\pi\,g^{1/4}}\,
\frac{\Gamma\!\left(1+\frac1\alpha\right)\Gamma\!\left(\frac54\right)}
     {\Gamma\!\left(\frac54+\frac1\alpha\right)}
\,E^{1/4}\left(\frac{E}{\kappa}\right)^{1/\alpha}.
\tag{0.4}
$$
Equivalently, with $R:=(E/\kappa)^{1/\alpha}$,
$$
W_{\alpha,4}(E)=\frac{1}{\pi g^{1/4}}\int_{-R}^{R}(E-\kappa|\xi|^\alpha)^{1/4}\,d\xi .
\tag{0.5}
$$
Formula (0.4) is the $d=1$, $p=4$ specialization of the phase-space constant of archived volume I, (3.17).

> **Main theorem (quartic small-order Weyl law).**
> For every $\kappa,g>0$ and every fixed $E>\kappa$ there is $\alpha_0=\alpha_0(\kappa,g,E)\in(0,\frac18]$ such that for all $0<\alpha\le\alpha_0$,
> $$
> N_\alpha(E)=(1+o(1))\,W_{\alpha,4}(E)\qquad(\alpha\downarrow0),
> \tag{0.6}
> $$
> with the quantitative bound
> $$
> \left|\frac{N_\alpha(E)}{W_{\alpha,4}(E)}-1\right|
> \le C_{\kappa,g,E}\,\alpha^{5/4}.
> \tag{0.7}
> $$
> Here $C_{\kappa,g,E}<\infty$ is explicit in the proof; the threshold $\alpha_0$ may be chosen as any number in $(0,\frac18]$ satisfying the finitely many elementary inequalities listed in §3. In particular,
> $$
> N_\alpha(E)
> =\exp\!\left(\frac1\alpha\log\frac{E}{\kappa}
> +O_{\kappa,g,E}\!\left(\log\frac1\alpha\right)\right),
> \qquad
> \lim_{\alpha\downarrow0}\alpha\log N_\alpha(E)
> =\log\frac{E}{\kappa}.
> \tag{0.8}
> $$

> **Corollary (accumulation at every energy above $\kappa$).**
> Let $0<\kappa<a<b$. Then
> $$
> N_\alpha(b)-N_\alpha(a)
> =W_{\alpha,4}(b)\bigl(1+o(1)\bigr)\qquad(\alpha\downarrow0),
> \tag{0.9}
> $$
> because
> $$
> \frac{W_{\alpha,4}(a)}{W_{\alpha,4}(b)}
> =\left(\frac ab\right)^{1/\alpha+1/4}\longrightarrow0.
> \tag{0.10}
> $$
> Consequently every interval contained in $(\kappa,\infty)$ contains asymptotically $W_{\alpha,4}$ eigenvalues for all sufficiently small $\alpha>0$; in particular the eigenvalue family becomes dense in $(\kappa,\infty)$ as $\alpha\downarrow0$.

The proof uses a genuinely different localization from the quadratic case: for $p=4$ the Fourier transform turns $x^4$ into the **local** fourth-order operator $\partial_\xi^4$. On intervals we use clamped fourth-order Dirichlet bracketing; the clamped beam eigenvalues are explicit in terms of the positive roots of $\cos z\cosh z=1$, and the natural (Neumann) fourth-order boundary problem differs in counting function by at most $4$ per interval.

---

## 1. Fourier representation

Let $\mathcal F:L^2(\mathbb R)\to L^2(\mathbb R)$ be the unitary Fourier transform,
$\widehat f(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi}f(x)\,dx$. On $C_c^\infty(\mathbb R)$,
$$
\widehat{xf}(\xi)=i\partial_\xi\widehat f(\xi),
\qquad
\widehat{x^4f}(\xi)=\partial_\xi^4\widehat f(\xi),
\tag{1.1}
$$
and Parseval together with two integrations by parts gives
$$
\int_{\mathbb R}x^4|f(x)|^2\,dx
=\langle \widehat f,\partial_\xi^4\widehat f\rangle
=\int_{\mathbb R}|\widehat f''(\xi)|^2\,d\xi .
\tag{1.2}
$$
Hence, with $u=\widehat f$,
$$
q_{\alpha,\kappa,g}(f)
=\widetilde q_\alpha(u):=
\kappa\int_{\mathbb R}|\xi|^\alpha|u(\xi)|^2\,d\xi
+g\int_{\mathbb R}|u''(\xi)|^2\,d\xi .
\tag{1.3}
$$
The closure of $C_c^\infty(\mathbb R)$ for $\widetilde q_\alpha$ is
$$
\mathcal D:=H^2(\mathbb R)\cap L^2(\mathbb R,|\xi|^\alpha\,d\xi),
\tag{1.4}
$$
which is therefore the form domain, and $H_{\alpha,\kappa,g}^{(4)}$ is unitarily equivalent to the self-adjoint operator $\widetilde H_{\alpha,\kappa,g}$ associated with $\widetilde q_\alpha$. We keep the notation $V(\xi):=\kappa|\xi|^\alpha$.

**Lemma 1 (discreteness).** For every $\alpha,\kappa>0$, $g>0$, the embedding $\mathcal D\hookrightarrow L^2(\mathbb R)$ is compact; hence $\widetilde H_{\alpha,\kappa,g}$ and $H_{\alpha,\kappa,g}^{(4)}$ have purely discrete spectrum.

*Proof.* Let $u_n$ be bounded in the form norm $\|u_n\|^2+\widetilde q_\alpha(u_n)$. Then $(u_n'')$ is bounded in $L^2(\mathbb R)$ and $\int|\xi|^\alpha|u_n|^2$ is bounded, so $(u_n)$ is bounded in $H^2(\mathbb R)$. The $H^2$ bound gives local compactness: after passing to a subsequence, $u_n\to u$ in $L^2((-K,K))$ for every $K$. Given $\varepsilon>0$, choose $K$ so large that $\kappa|\xi|^\alpha\ge1/\varepsilon$ for $|\xi|\ge K$. Then for all $n$
$$
\int_{|\xi|\ge K}|u_n(\xi)|^2\,d\xi
\le\varepsilon\int_{|\xi|\ge K}\kappa|\xi|^\alpha|u_n(\xi)|^2\,d\xi
\le C\varepsilon ,
$$
and the same bound holds for $u$ by lower semicontinuity. Thus the tails are uniformly small, and a diagonal subsequence converges in $L^2(\mathbb R)$. $\square$

---

## 2. Interval bracketing and clamped beam eigenvalues

Fix $\ell>0$ and let
$$
Q_z:=[z\ell,(z+1)\ell),\qquad z\in\mathbb Z,
\qquad
m_z:=\inf_{Q_z}V,\qquad M_z:=\sup_{Q_z}V .
\tag{2.1}
$$
For $\lambda\in\mathbb R$ define
$$
N_{\mathrm{cl}}(\ell,\lambda):=\#\Bigl\{n\ge1:\ g\Bigl(\frac{z_n}{\ell}\Bigr)^4\le\lambda\Bigr\},
\tag{2.2}
$$
where $0<z_1<z_2<\cdots$ are the positive roots of $\cos z\cosh z=1$; the sequence $(z_n)$ is studied in Lemma 3 below. By definition $N_{\mathrm{cl}}(\ell,\lambda)=0$ for $\lambda<0$.

**Lemma 2 (bracketing on intervals).** For every $\ell>0$ and every $E\in\mathbb R$,
$$
\sum_{z\in\mathbb Z}N_{\mathrm{cl}}(\ell,E-M_z)
\ \le\ N_\alpha(E)\ \le\
\sum_{\substack{z\in\mathbb Z\\ m_z\le E}}
\Bigl(N_{\mathrm{cl}}(\ell,E-m_z)+4\Bigr).
\tag{2.3}
$$
Only finitely many terms are nonzero.

*Proof.* For an interval $I=Q_z$ let $\widetilde q_{\alpha,z}(u)=g\int_I|u''|^2+\int_I V|u|^2$. Consider the forms on the intervals.

*Dirichlet (clamped) part.* For $u_z\in H_0^2(I)$ extended by zero, the sum over disjoint intervals is an element of $\mathcal D$, and the global form is the sum of the local forms because the kinetic form $\int|u''|^2$ and the potential are local in $\xi$. By the min--max principle, the eigenvalues of the direct sum of the clamped interval operators are not smaller than those of $\widetilde H_{\alpha,\kappa,g}$; hence
$$
N_\alpha(E)\ge\sum_z \#\{\text{eigenvalues of }\widetilde q_{\alpha,z}\text{ on }H_0^2(Q_z)\le E\}.
$$
Since $V\le M_z$ on $Q_z$, comparison of forms gives
$\#\{\widetilde q_{\alpha,z}|_{H_0^2(Q_z)}\le E\}\ge N_{\mathrm{cl}}(\ell,E-M_z)$:
the clamped problem with the constant upper potential $M_z$ is the fourth-order operator $g\,d^4/d\xi^4+M_z$ on $Q_z$ with clamped boundary conditions $u=u'=0$ at both endpoints. Its eigenvalues are computed in Lemma 3. This proves the left inequality.

*Neumann (natural) part.* Conversely, every $u\in H^2(\mathbb R)$ restricts to a tuple $(u|_{Q_z})\in\prod_z H^2(Q_z)$ with the same value of the form, because both terms in (1.3) are supported locally in $\xi$. Hence min--max yields
$$
N_\alpha(E)\le\sum_z \#\{\text{eigenvalues of the natural fourth-order problem on }H^2(Q_z)\le E\}.
$$
For each $z$ the natural problem is the form $g\int_{Q_z}|u''|^2+\int_{Q_z}V|u|^2$ on the Hilbert space $H^2(Q_z)$. Since $V\ge m_z$, its counting function is at most that of the constant-potential problem with $m_z$, i.e. at most the number $N_{\mathrm{nat}}(\ell,E-m_z)$ of eigenvalues of the form $g\int_{Q_z}|u''|^2+m_z\|u\|^2$ on $H^2(Q_z)$ not exceeding $E$. For $m_z>E$ this number is $0$. For every $\lambda\in\mathbb R$, domain monotonicity and the finite codimension of $H_0^2(Q_z)$ in $H^2(Q_z)$ give
$$
N_{\mathrm{nat}}(\ell,\lambda)\le N_{\mathrm{cl}}(\ell,\lambda)+4.
\tag{2.4}
$$
Indeed, $H_0^2(Q_z)$ is the kernel of the four continuous boundary-trace functionals $(u,u')\mapsto(u(a),u'(a),u(b),u'(b))$, so it has codimension $4$. If $N_{\mathrm{nat}}(\ell,\lambda)\ge N_{\mathrm{cl}}(\ell,\lambda)+5$, choose a subspace $M\subset H^2(Q_z)$ of dimension $N_{\mathrm{cl}}(\ell,\lambda)+5$ on which $g\int|u''|^2+m_z\|u\|^2\le\lambda\|u\|^2$. Then $\dim(M\cap H_0^2(Q_z))\ge N_{\mathrm{cl}}(\ell,\lambda)+1$, contradicting the definition of $N_{\mathrm{cl}}(\ell,\lambda)$. (The reverse inequality $N_{\mathrm{nat}}\ge N_{\mathrm{cl}}$ is domain monotonicity.) This proves the right inequality. Finiteness: $V(\xi)=\kappa|\xi|^\alpha\to\infty$ and only intervals with $m_z\le E$ contribute. $\square$

**Lemma 3 (clamped beam spectrum and root bounds).** Let $0<z_1<z_2<\cdots$ be the positive roots of
$$
\cos z\,\cosh z=1.
\tag{2.5}
$$
Then:

1. The roots are simple and satisfy
   $$
   n\pi<z_n<(n+1)\pi\qquad(n\ge 1).
   \tag{2.6}
   $$
2. For $\ell>0$, $g>0$ the eigenvalues of $g\,d^4/d\xi^4$ on $(0,\ell)$ with clamped boundary conditions $u(0)=u'(0)=u(\ell)=u'(\ell)=0$ are exactly
   $$
   \lambda_n^{\mathrm{cl}}=g\Bigl(\frac{z_n}{\ell}\Bigr)^4,
   \qquad n\ge1.
   \tag{2.7}
   $$
3. For every $\ell>0$, $g>0$, and $\lambda\in\mathbb R$,
   $$
   \left|N_{\mathrm{cl}}(\ell,\lambda)
   -\frac{\ell}{\pi}\left(\frac{(\lambda)_+}{g}\right)^{1/4}\right|
   \le 2.
   \tag{2.8}
   $$

*Proof.* **(1)** Put $f(z)=\cos z\cosh z$. On $(0,\pi/2)$,
$f'(z)=\cosh z\cos z(\tanh z-\tan z)<0$ (since $\tan z>z>\tanh z$) and $f(0)=1$, so $f(z)<1$ for $z\in(0,\pi/2)$: no positive root there. On the negative cosine lobes $f<0$. On each positive lobe
$I_k=(2\pi k-\frac\pi2,2\pi k+\frac\pi2)$, $k\ge1$, we have $f=0$ at the endpoints and $f(2\pi k)=\cosh(2\pi k)>1$. On the left half $(2\pi k-\frac\pi2,2\pi k)$ we have $\tan z<0<\tanh z$, so
$f'(z)=\cosh z\cos z(\tanh z-\tan z)>0$; $f$ increases strictly from $0$ to $\cosh(2\pi k)>1$, giving exactly one root. On the right half $(2\pi k,2\pi k+\frac\pi2)$, the function $\tan z-\tanh z$ is strictly increasing (its derivative is $\sec^2 z-\operatorname{sech}^2 z>0$), negative at $2\pi k$ and tending to $+\infty$ as $z\uparrow2\pi k+\frac\pi2$; hence $f$ has a unique critical point there, is strictly increasing then strictly decreasing, and crosses $1$ exactly once. Thus each positive lobe contains exactly two roots. Enumerating them in increasing order gives, for $k\ge1$,
$$
z_{2k-1}\in\Bigl(2\pi k-\frac\pi2,\,2\pi k\Bigr),\qquad
z_{2k}\in\Bigl(2\pi k,\,2\pi k+\frac\pi2\Bigr),
$$
and (2.6) follows because $n\pi$ and $(n+1)\pi$ contain these intervals: for $n=2k-1$, $(2k-1)\pi=2\pi k-\pi<2\pi k-\frac\pi2<z_{2k-1}<2\pi k=(n+1)\pi$; for $n=2k$, $n\pi=2\pi k<z_{2k}<2\pi k+\frac\pi2<(2k+1)\pi$. All roots are simple by strict monotonicity on the two halves of each lobe.

**(2)** For $\lambda=gk^4>0$ the equation $gu''''=\lambda u$ is $u''''=k^4u$, with general solution
$u=A\cos k\xi+B\sin k\xi+C\cosh k\xi+D\sinh k\xi$. The two boundary conditions at $\xi=0$ give $C=-A$, $D=-B$. The remaining two conditions at $\xi=\ell$ have a nontrivial solution iff
$$
\det\begin{pmatrix}
\cos z-\cosh z & \sin z-\sinh z\\
-\sin z-\sinh z & \cos z-\cosh z
\end{pmatrix}=0,
\qquad z=k\ell,
$$
whose determinant equals $2(1-\cos z\cosh z)$. Thus the positive eigenvalues correspond precisely to $z=z_n$, giving (2.7). The zero eigenvalue is absent: a cubic polynomial with $u(0)=u'(0)=u(\ell)=u'(\ell)=0$ vanishes identically.

**(3)** Put $\rho:=\ell((\lambda)_+/g)^{1/4}$ and $A:=\rho/\pi$. By (2.2) and (2.6),
- if $(n+1)\pi\le\rho$ then $z_n<\rho$, so all $n$ with $n+1\le A$ are counted; hence $N_{\mathrm{cl}}\ge\lfloor A\rfloor-1\ge A-2$ (the last inequality is vacuous for $A<2$);
- if $z_n\le\rho$ then $n\pi<z_n\le\rho$, so $n<A$; hence $N_{\mathrm{cl}}\le\#\{n\ge1:n<A\}\le A$ (and for $A<1$ both sides are $0$ or bounded by $A$).
Thus $A-2\le N_{\mathrm{cl}}\le A$, proving (2.8). $\square$

---

## 3. Riemann-sum estimates and proof of the theorem

Let $E>\kappa>0$ and $0<\alpha\le\frac18$. Put
$$
V(\xi):=\kappa|\xi|^\alpha,\qquad
F(s):=\frac{(E-s)_+^{1/4}}{\pi g^{1/4}},
\qquad
m_z,M_z\text{ as in (2.1)},
\tag{3.1}
$$
and define the Riemann sums
$$
S_D(\ell):=\sum_{z\in\mathbb Z}\ell\,F(M_z),
\qquad
S_N(\ell):=\sum_{z\in\mathbb Z}\ell\,F(m_z),
\qquad
J:=\int_{\mathbb R}F(V(\xi))\,d\xi .
\tag{3.2}
$$
By (2.8), for every $z$ and every $s\in\mathbb R$,
$$
\bigl|N_{\mathrm{cl}}(\ell,E-s)-\ell F(s)\bigr|\le2.
\tag{3.3}
$$
We first record the exact value of $J$.

**Lemma 4 (phase-space integral).** For every $E>0$,
$$
J=W_{\alpha,4}(E)
=\frac{2}{\pi g^{1/4}}\,
\frac{\Gamma\!\left(1+\frac1\alpha\right)\Gamma\!\left(\frac54\right)}
     {\Gamma\!\left(\frac54+\frac1\alpha\right)}
E^{1/4}\left(\frac{E}{\kappa}\right)^{1/\alpha}.
\tag{3.4}
$$
Moreover, with $R:=(E/\kappa)^{1/\alpha}$ and for every $0<\alpha\le1$,
$$
J\ge c_J\,E^{1/4}R\,\alpha^{1/4},
\qquad
c_J:=\frac{2}{\pi g^{1/4}}\,\Gamma\!\left(\frac54\right)2^{-1/4}.
\tag{3.5}
$$

*Proof.* With $\xi=Rt^{1/\alpha}$, $R=(E/\kappa)^{1/\alpha}$,
$$
\begin{aligned}
\int_{-R}^{R}(E-\kappa|\xi|^\alpha)^{1/4}d\xi
&= \frac{2E^{1/4}R}{\alpha}\int_0^1(1-t)^{1/4}t^{1/\alpha-1}\,dt\\
&= \frac{2E^{1/4}R}{\alpha}B\!\left(\frac1\alpha,\frac54\right)
=2E^{1/4}R\,\frac{\Gamma(1+1/\alpha)\Gamma(5/4)}{\Gamma(5/4+1/\alpha)} ,
\end{aligned}
$$
which gives (3.4) after multiplication by $(\pi g^{1/4})^{-1}$. For (3.5), let $w:=1+1/\alpha$ and let $T$ be a Gamma$(w,1)$ random variable. Since $0<1/4<1$, concavity of $t\mapsto t^{1/4}$ and Jensen give
$E[T^{1/4}]\le(E[T])^{1/4}=w^{1/4}$. But
$E[T^{1/4}]=\Gamma(w+1/4)/\Gamma(w)$, so
$\Gamma(w)/\Gamma(w+1/4)\ge w^{-1/4}$. For $0<\alpha\le1$,
$w=(1+\alpha)/\alpha\le2/\alpha$, hence $w^{-1/4}\ge2^{-1/4}\alpha^{1/4}$, proving (3.5). $\square$

**Lemma 5 (Riemann-sum bracketing).** Let $E>\kappa>0$, $0<\alpha\le\frac18$, and set
$$
\gamma:=\alpha^2,\qquad \delta:=\alpha^3,\qquad
\ell:=\alpha^{-4},\qquad
r_0:=\left(\frac{\kappa\ell\alpha}{\delta}\right)^{1/(1-\alpha)}
=\bigl(\kappa\alpha^{-6}\bigr)^{1/(1-\alpha)}.
\tag{3.6}
$$
Then there is $C_{0}=C_0(\kappa,g,E)$ (explicit in the proof below) such that
$$
|S_D(\ell)-J|+|S_N(\ell)-J|
\le C_0\,\alpha^{3/2}E^{1/4}(R+\ell)
+C_0\,E^{1/4}(r_0+\ell),
\tag{3.7}
$$
where $R=(E/\kappa)^{1/\alpha}$. More precisely, the first term on the right bounds the good-interval variation and the bad-interval contribution, and the second bounds the central region.

*Proof.* Let $\mathcal C$ be the set of intervals meeting $[-r_0,r_0]$, and call the remaining intervals noncentral. For a noncentral $Q_z$ we have $|\xi|\ge r_0$ on $Q_z$ and
$$
M_z-m_z\le \ell\sup_{Q_z}|V'|
\le \ell\,\kappa\alpha\,r_0^{\alpha-1}=\delta
\tag{3.8}
$$
by the definition of $r_0$.

*Central region.* Since $0\le F\le c_0E^{1/4}$ with $c_0=(\pi g^{1/4})^{-1}$, the total contribution of the intervals $\mathcal C$ to $S_D,S_N$ and of $[-r_0,r_0]$ (enlarged by the intervals) to $J$ is bounded by
$$
C\,c_0E^{1/4}(r_0+\ell).
\tag{3.9}
$$

*Good intervals.* A noncentral interval is good if $M_z\le E-\gamma$. On such an interval $E-V(\xi)\ge\gamma$, and $F$ is decreasing, so
$$
\ell F(M_z)\le\int_{Q_z}F(V)\le\ell F(m_z).
\tag{3.10}
$$
Moreover, for $s\in[m_z,M_z]$,
$$
|F'(s)|=\frac{c_0}{4}(E-s)^{-3/4}\le \frac{c_0}{4}\gamma^{-3/4},
\tag{3.11}
$$
whence by the mean-value theorem and (3.8)
$$
\ell\bigl(F(m_z)-F(M_z)\bigr)
\le \ell\,\frac{c_0}{4}\gamma^{-3/4}\delta .
\tag{3.12}
$$
Summed over all good intervals, whose total length is at most $C(R+\ell)$ (every good interval meets $[-R,R]$), this gives a total variation at most
$$
\Delta_{\mathrm{good}}\le C\,c_0\,\delta\gamma^{-3/4}(R+\ell).
\tag{3.13}
$$

*Bad intervals.* A noncentral interval is bad if $M_z>E-\gamma$ and $m_z\le E$. By (3.8), every $\xi\in Q_z$ satisfies
$$
E-\gamma-\delta<m_z\le V(\xi)\le M_z\le E+\delta.
\tag{3.14}
$$
Hence the union of all bad intervals is contained in
$B:=\{E-\gamma-\delta\le V\le E+\delta\}$, and on a bad interval
$F(m_z),F(M_z)\le c_0(\gamma+\delta)^{1/4}\le Cc_0\gamma^{1/4}$.
Assume $\alpha\le\alpha_0$ with $2\alpha^2<E/2$; then on $B$ we have $E-\gamma-\delta\ge E/2$, and the mean-value theorem applied to $v\mapsto\kappa^{-1/\alpha}v^{1/\alpha}$ yields
$$
|B|
\le \frac{2}{\alpha}\kappa^{-1/\alpha}(E+\delta)^{1/\alpha-1}(\gamma+2\delta)
\le C_E\,\frac{\gamma}{\alpha}\,R .
\tag{3.15}
$$
(Here $(E+\delta)^{1/\alpha}\le 2E^{1/\alpha}$ for $\alpha\le\alpha_0$ chosen small enough, and $\kappa^{-1/\alpha}E^{1/\alpha}=R$.) Therefore the total contribution of the bad intervals to $S_D,S_N$ and of $B$ to $J$ is at most
$$
C\,c_0\,\gamma^{1/4}\cdot C_E\frac{\gamma}{\alpha}R
\le C\,c_0\,\frac{\alpha^{3/2}}{E}\,R
\qquad(\gamma=\alpha^2,\ \delta=\alpha^3).
\tag{3.16}
$$

Combining (3.9), (3.13), (3.16) gives (3.7). $\square$

**Proof of the main theorem.** Use the bracketing (2.3), the one-dimensional bound (3.3), and the fact that the number
$$
Z:=\#\{z\in\mathbb Z:m_z\le E\}
\tag{3.17}
$$
satisfies $Z\le 2(R+\ell)/\ell+3$: if $m_z\le E$ then $Q_z$ meets $[-R,R]$. From (2.3) and (3.3),
$$
S_D(\ell)-2Z\le \sum_z N_{\mathrm{cl}}(\ell,E-M_z)\le N_\alpha(E)
\le \sum_{z:m_z\le E}\bigl(N_{\mathrm{cl}}(\ell,E-m_z)+4\bigr)
\le S_N(\ell)+6Z .
\tag{3.18}
$$
Consequently
$$
|N_\alpha(E)-J|\le \max\bigl(|S_D(\ell)-J|,|S_N(\ell)-J|\bigr)+6Z.
\tag{3.19}
$$
Now insert (3.7) and (3.6). Since $\delta\gamma^{-3/4}=\alpha^3\alpha^{-3/2}=\alpha^{3/2}$ and $\gamma^{1/4}\gamma/\alpha=\alpha^{5/2}/\alpha=\alpha^{3/2}$, both main error terms in (3.7) are at most
$C\,c_0\,\alpha^{3/2}E^{-1}(R+\ell)$ up to harmless $E$-factors. The central term is $C c_0E^{1/4}(r_0+\ell)\le C' c_0E^{1/4}\alpha^{-8}$, and
$Z\le C(R\alpha^4+1)$ because $\ell=\alpha^{-4}$. Dividing (3.19) by
$J\ge c_JE^{1/4}R\alpha^{1/4}$ (Lemma 4), and noting that
$R=(E/\kappa)^{1/\alpha}=e^{(\log(E/\kappa))/\alpha}$ grows faster than any inverse power of $\alpha$ while $\alpha^{-8}$ and $\ell=\alpha^{-4}$ grow only polynomially, we obtain
$$
\frac{|N_\alpha(E)-J|}{J}
\le C_{\kappa,g,E}\,\alpha^{5/4}
\tag{3.20}
$$
for all sufficiently small $\alpha\le\alpha_0$ (explicitly, any $\alpha_0\in(0,\frac18]$ with $2\alpha_0^2+\alpha_0^3\le E/2$, $R\alpha^4\ge1$, and $(r_0+\ell)/(R\alpha^{1/4})\le\alpha^{5/4}$). Since $J=W_{\alpha,4}(E)$ by Lemma 4, this proves (0.6)--(0.7). The logarithmic limit (0.8) follows from the Gamma asymptotics $\Gamma(1+1/\alpha)/\Gamma(5/4+1/\alpha)\sim\alpha^{1/4}$ (or directly from (3.4)--(3.5) and the polynomial upper bound). $\square$

**Proof of the corollary.** From (0.6) applied at $a$ and $b$,
$$
N_\alpha(b)-N_\alpha(a)
=W_{\alpha,4}(b)-W_{\alpha,4}(a)+o(W_{\alpha,4}(b))+o(W_{\alpha,4}(a)).
$$
Since $a<b$,
$$
\frac{W_{\alpha,4}(a)}{W_{\alpha,4}(b)}
=\frac{(a/\kappa)^{1/\alpha}(a/g)^{1/4}}{(b/\kappa)^{1/\alpha}(b/g)^{1/4}}
=\left(\frac ab\right)^{1/\alpha+1/4}\longrightarrow0
\qquad(\alpha\downarrow0),
$$
which gives (0.9)--(0.10). $\square$

---

## 4. Scope, limitations, and relation to archived results

1. **What is proved.** For the one-dimensional quartic confined fractional oscillator $H=\kappa|D|^\alpha+g x^4$, at every fixed energy $E>\kappa$ the exact phase-space Weyl formula $W_{\alpha,4}(E)$ is valid as $\alpha\downarrow0$, with the explicit quantitative relative error $O_{\kappa,g,E}(\alpha^{5/4})$. This gives the sharp exponential growth rate (0.8) and the accumulation statement (0.9).
2. **Relation to archived work.** Archived volume IV `smy56e487/m3` proved the analogous small-order law only for $p=2$ (all $d\ge1$) and explicitly stated in its Scope section that "Only $p=2$ (quadratic confinement) is treated; ... General $p\ne2$ would require a different localization argument." The present report supplies such a localization for $d=1$, $p=4$: Fourier transformation makes $x^4$ the local operator $\partial_\xi^4$. It does not reprove the $p=2$ theorem. Archived volume I, Theorem 3 gives the fixed-$\alpha$, high-energy Weyl law with the same phase-space constant (3.17); our theorem is the complementary small-$\alpha$, fixed-$E>\kappa$ regime. Archived volume II `smy530777/m1` gives the fixed-index limit $E_n\to\kappa$ with first-order asymptotics for all $p>0$; it is not used in the proof and is complementary (it concerns fixed $n$, ours the counting function at fixed $E>\kappa$).
3. **What is not proved / limitations.**
   - Only $d=1$ and $p=4$ are treated. General $p\notin\{2,4\}$ is not claimed; even integer $p\ge6$ in $d=1$ would require counting clamped $2m$-th order beam eigenvalues, and $d\ge2$ would require higher-dimensional clamped polyharmonic bracketing beyond the finite-codimension argument used here.
   - The rate $\alpha^{5/4}$ is far from optimal; no second-order term in $\alpha$ is claimed.
   - The borderline energies $E\le\kappa$ are not treated here. For $E<\kappa$ the archived fixed-index order limit shows $N_\alpha(E)=0$ for small $\alpha$.
   - No claim of literature priority is made.
4. **Explicit constants.** The proof displays the key constants: $c_0=(\pi g^{1/4})^{-1}$ in $F$, $c_J=\frac{2}{\pi g^{1/4}}\Gamma(\frac54)2^{-1/4}$ in the lower bound (3.5), the exact root bracket $n\pi<z_n<(n+1)\pi$ with counting error $2$ in (2.8), and the finite-codimension loss $4$ in (2.4). The remaining constants in (3.7), (3.17), (3.15) depend only on $\kappa,g,E$ and are explicit from the displayed estimates.

---

## 5. Deterministic verification (`verify.py`)

`verify.py` is deterministic (no random sampling) and ends with `ALL CHECKS PASSED`. It checks:

1. **Phase-space formula (0.4)--(0.5):** for several $\alpha\in(0,1)$, $E>\kappa$, and $(\kappa,g)$, the Gamma/formula value $W_{\alpha,4}(E)$ agrees with direct numerical quadrature of $\frac1{2\pi}\int_{-R}^R 2((E-\kappa|\xi|^\alpha)/g)^{1/4}_+\,d\xi$ to better than $10^{-9}$ relative error.
2. **Clamped beam roots (Lemma 3):** numerical roots of $\cos z\cosh z=1$ satisfy $n\pi<z_n<(n+1)\pi$ for $n=1,\ldots,30$, are simple (derivative bounded away from $0$), and the clamped counting bound (2.8) holds across a grid of $(\ell,\lambda,g)$ with error $\le2$.
3. **Explicit interval bracketing (2.3):** computing the sums in (2.3) from the exact roots $z_n$, the Fourier-grid eigenvalue count of $H_{\alpha,1,1}^{(4)}$ falls strictly between the lower and upper bounds for several pairs $(\alpha,\ell)$.
4. **Fourier-grid diagonalization:** spectral discretization of $\kappa|D|^\alpha+g x^4$ on a periodic box (matrices of size $N=512$--$1024$, checked stable under $N,L$ refinement) gives eigenvalue counts below $E=2$ for $\alpha=0.3,0.2,0.15,0.12$ agreeing with $W_{\alpha,4}(2)$ within the stated tolerances (at $\alpha=0.12$ within $0.1\%$).
5. **Corollary algebra:** the exact power law $W_{\alpha,4}(a)/W_{\alpha,4}(b)=(a/b)^{1/\alpha+1/4}$ and its convergence to $0$.
6. **Gamma lower bound (3.5):** numerical check of $\Gamma(1+1/\alpha)/\Gamma(5/4+1/\alpha)\ge2^{-1/4}\alpha^{1/4}$ over the tested range.
7. **Remainder bookkeeping:** numerical verification of the parameter relations (3.6), positivity of the error exponents, and $Z\le2(R+\ell)/\ell+3$ on sample parameters.

Numerical finite-box eigenvalues are used only as corroboration of the proved theorem, never as inputs to the proof.
