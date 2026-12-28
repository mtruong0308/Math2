# Sharp comparison, unique crossing, crossover asymptotics and diffusive limit for the Bessel-tempered fractional heat kernel at $s=\tfrac12$

**Member:** `m3`, swarm `smy4zvbn2`, direction `d5` (target N6).
**Status.** Complete proofs of the new results summarised in §0. The archived closed form and the archived tail/moment identities are *inputs* and are labelled **[ARCHIVE]**; they are not re-proved. Everything else is proved below from the classical facts listed in §1.3 (also recorded in `sources.md`). `verify.py` reproduces `verify_output.txt`, which ends in `ALL CHECKS PASSED`.

---

## 0. Setting and summary of the new results

Let $\lambda>0$, $t>0$, $x\in\mathbb R$, $s=\frac12$, $d=1$. With the Fourier convention $\hat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$ consider the **Bessel-tempered (mass-tempered) operator of order $2s=1$**

$$
\widehat{L_{\lambda,1/2}u}(\xi)=\big(\sqrt{\lambda^{2}+\xi^{2}}-\lambda\big)\,\hat u(\xi),
\qquad\text{i.e.}\qquad
L_{\lambda,1/2}=(\lambda^{2}-\partial_x^{2})^{1/2}-\lambda ,
$$

the $s=\frac12$, $d=1$ member of the archived family $L_{\lambda,s}=(\lambda^2-\Delta)^s-\lambda^{2s}$ of Part VI of the findings volume. (The symbol $(\xi^2-\lambda^2)^s$ of the target statement is read elliptically: with the standard convention $\Delta\leftrightarrow-|\xi|^2$ one has $\lambda^2-\Delta\leftrightarrow\lambda^2+\xi^2$. The literal $(\xi^2-\lambda^2)^{1/2}$ is not real on $|\xi|<\lambda$ and generates no positivity-preserving semigroup; the elliptic operator $(\lambda^2-\Delta)^{1/2}$ is the operator of the archive, and is the one meant by "Bessel-tempered".) Write also

$$
A_\lambda:=(\lambda^{2}-\partial_x^{2})^{1/2},\qquad \widehat{A_\lambda u}(\xi)=(\lambda^2+\xi^2)^{1/2}\hat u(\xi),
\qquad L_{\lambda,1/2}=A_\lambda-\lambda,\quad e^{-tL_{\lambda,1/2}}=e^{\lambda t}e^{-tA_\lambda}.
$$

The kernels are

$$
p_{\lambda,t}(x)=e^{\lambda t}\,\frac{\lambda t}{\pi\sqrt{t^{2}+x^{2}}}\,K_1\!\big(\lambda\sqrt{t^{2}+x^{2}}\big)
\quad\text{**[ARCHIVE, Thm 6.1]**},\qquad
p_{0,t}(x)=\frac{t}{\pi(t^{2}+x^{2})}
\quad\text{**[ARCHIVE, Cor 6.2]**},
$$

and we set

$$
q_{\lambda,t}(x):=e^{-\lambda t}p_{\lambda,t}(x)
=\frac{\lambda t}{\pi\sqrt{t^{2}+x^{2}}}\,K_1\!\big(\lambda\sqrt{t^{2}+x^{2}}\big),
$$

the kernel of the mass-decaying semigroup $e^{-tA_\lambda}$ (total mass $e^{-\lambda t}$). Put

$$
\tau:=\lambda t>0,\qquad z:=z(x):=\lambda\sqrt{t^{2}+x^{2}}=\sqrt{\tau^{2}+\lambda^{2}x^{2}} .
$$

$K_\nu$ is the modified Bessel function of the second kind, $J_\nu$ the Bessel function of the first kind, $\gamma$ Euler's constant.

### New results (all proved below)

**Theorem 1 (pointwise comparison, monotone likelihood ratio, unique crossing, global bounds).**

(a) $\rho_{\lambda,t}(x):=p_{\lambda,t}(x)/p_{0,t}(x)=e^{\lambda t}\,zK_1(z)$ is a *strictly decreasing* function of $|x|$, with $\rho_{\lambda,t}(0)=e^{\tau}\tau K_1(\tau)>1$ and $\lim_{|x|\to\infty}\rho_{\lambda,t}(x)=0$. Hence there is a unique crossing radius $x_*=x_*(\lambda,t)>0$ with $p_{\lambda,t}(x_*)=p_{0,t}(x_*)$, and $p_{\lambda,t}>p_{0,t}$ on $(-x_*,x_*)$, $p_{\lambda,t}<p_{0,t}$ on $\{|x|>x_*\}$.

(b) With $A(\tau):=\tau e^{\tau}K_1(\tau)$: $A$ is strictly increasing on $(0,\infty)$, $A(0^+)=1$, $A(\infty)=\infty$; in particular $A(\tau)>1$ for all $\tau>0$.

(c) $x_*$ is explicit in terms of the unique root $z_*(\tau)\in(\tau,\infty)$ of $zK_1(z)=e^{-\tau}$:
$$
z_*(\lambda t)\,K_1\big(z_*(\lambda t)\big)=e^{-\lambda t},
\qquad
x_*(\lambda,t)^{2}=\frac{z_*(\lambda t)^{2}-\lambda^{2}t^{2}}{\lambda^{2}} .
\tag{0.1}
$$

(d) (mass-decaying kernel) $0<q_{\lambda,t}(x)<p_{0,t}(x)$ for all $x\in\mathbb R$, $\lambda,t>0$; and $\lim_{\lambda\downarrow0}q_{\lambda,t}(x)=p_{0,t}(x)$.

(e) (uniform two-sided bounds) For all $z>0$,
$$
\sqrt{\frac{\pi z}{2}}\,e^{-z}<zK_1(z)<\min\Big(1,\ \sqrt{\frac{\pi z}{2}}\,e^{-z}\Big(1+\frac1z\Big)\Big),
\qquad
zK_1(z)\ge e^{-1}\sqrt{\frac{\pi}{2}}>0.44\quad(0<z\le 1),
\tag{0.2}
$$
hence, for all $x\in\mathbb R$, $\lambda,t>0$ and $z=\lambda\sqrt{t^{2}+x^{2}}$,
$$
e^{\lambda t}\sqrt{\frac{\pi z}{2}}\,e^{-z}\,p_{0,t}(x)
<p_{\lambda,t}(x)<
e^{\lambda t}\min\Big(1,\sqrt{\frac{\pi z}{2}}\,e^{-z}\Big(1+\frac1z\Big)\Big)\,p_{0,t}(x).
\tag{0.3}
$$

**Theorem 2 (exact crossover asymptotics).** With $z_*,x_*$ from (0.1):

(i) as $\tau=\lambda t\downarrow0$,
$$
z_*(\tau)^{2}=\frac{4\tau}{\ln(1/\tau)}\Big(1+O\Big(\frac{\ln\ln(1/\tau)}{\ln(1/\tau)}\Big)\Big),
\qquad
x_*(\lambda,t)^{2}=\frac{4t}{\lambda\,\ln(1/(\lambda t))}\big(1+o(1)\big);
\tag{0.4}
$$
(ii) as $\tau=\lambda t\to\infty$,
$$
z_*(\tau)=\tau+\frac12\ln\frac{\pi\tau}{2}+\frac{\ln(\pi\tau/2)}{4\tau}+\frac{3}{8\tau}+O\Big(\frac{(\ln\tau)^{2}}{\tau^{2}}\Big),
\qquad
x_*(\lambda,t)^{2}=\frac{t}{\lambda}\ln\frac{\pi\lambda t}{2}\Big(1+O\Big(\frac{\ln(\lambda t)}{\lambda t}\Big)\Big).
\tag{0.5}
$$

**Theorem 3 (diffusive limit with sharp first correction).** Fix $t>0$ and $\phi_t(y)=(2\pi t)^{-1/2}e^{-y^{2}/(2t)}$. Then, uniformly in $y\in\mathbb R$,
$$
\lambda^{-1/2}p_{\lambda,t}\big(\lambda^{-1/2}y\big)
=\phi_t(y)+\frac{t}{8\lambda}\,\phi_t^{(4)}(y)+O(\lambda^{-2}),
\qquad \lambda\to\infty,
\tag{0.6}
$$
where $\phi_t^{(4)}(y)=\big(y^{4}/t^{4}-6y^{2}/t^{3}+3/t^{2}\big)\phi_t(y)$, and the $O(\lambda^{-2})$ constant is explicit (Theorem 3.1). Consequently, if $X_\lambda$ has density $p_{\lambda,t}$, the law of $\sqrt\lambda\,X_\lambda$ converges to $\mathcal N(0,t)$ with the explicit first correction $\frac{t}{8}\phi_t^{(4)}$.

**Theorem 4 (short-time asymptotics).**

(a) *(diagonal)* $\pi t\,p_{\lambda,t}(0)=A(\lambda t)$ and, as $\tau=\lambda t\downarrow0$,
$$
A(\tau)=1+\tau+\frac{\tau^{2}}{2}\Big(\ln\frac{\tau}{2}+\gamma+\frac12\Big)
+\frac{\tau^{3}}{6}+\frac{\tau^{3}}{2}\Big(\ln\frac{\tau}{2}+\gamma-\frac12\Big)
+O\big(\tau^{4}|\ln\tau|\big).
\tag{0.7}
$$

(b) *(off-diagonal, fixed $x\ne0$)* with $F(r):=K_1(\lambda r)/r$, as $t\downarrow0$,
$$
p_{\lambda,t}(x)=\frac{\lambda}{\pi}\left[F(|x|)\,t+\lambda F(|x|)\,t^{2}
+\Big(\frac{\lambda^{2}}{2}F(|x|)+\frac{F'(|x|)}{2|x|}\Big)t^{3}\right]+O(t^{4}),
\tag{0.8}
$$
where $F'(|x|)=-\dfrac{\lambda K_0(\lambda|x|)}{|x|}-\dfrac{2K_1(\lambda|x|)}{|x|^{2}}$.

(c) *(Cauchy scaling limit with rate)* for $y$ in compact subsets of $\mathbb R$, as $\tau=\lambda t\downarrow0$,
$$
t\,p_{\lambda,t}(ty)=\frac{1}{\pi(1+y^{2})}\,e^{\tau}
\left[1+\frac{\tau^{2}(1+y^{2})}{2}\Big(\ln\frac{\tau\sqrt{1+y^{2}}}{2}+\gamma-\frac12\Big)
+O(\tau^{4}|\ln\tau|)\right]\longrightarrow\frac{1}{\pi(1+y^{2})}.
\tag{0.9}
$$

**Theorem 5 (exact $L^{2}$ norms; total-variation identity).**
$$
\|p_{\lambda,t}\|_{2}^{2}=\frac{\lambda\,e^{2\lambda t}}{\pi}K_1(2\lambda t),
\qquad
\|q_{\lambda,t}\|_{2}^{2}=\frac{\lambda}{\pi}K_1(2\lambda t)<\frac{1}{2\pi t}=\|p_{0,t}\|_{2}^{2},
\tag{0.10}
$$
and, with $x_*$ from Theorem 1,
$$
\|p_{\lambda,t}-p_{0,t}\|_{L^{1}(\mathbb R)}=2\int_{\{|x|>x_*\}}\big(p_{0,t}-p_{\lambda,t}\big)\,dx,
\qquad
\mathrm{TV}(p_{\lambda,t},p_{0,t})=\int_{\{|x|>x_*\}}\big(p_{0,t}-p_{\lambda,t}\big)\,dx .
\tag{0.11}
$$

**Theorem 6 (wave complement: finite propagation, exact Klein–Gordon kernel, zero set).** For $\lambda\ge0$ and $t>0$ let
$$
W_t(x):=\frac{1}{2\pi}\int_{\mathbb R}e^{i\xi x}\,
\frac{\sin\big(t\sqrt{\lambda^{2}+\xi^{2}}\big)}{\sqrt{\lambda^{2}+\xi^{2}}}\,d\xi .
$$
Then (i) $\operatorname{supp}W_t\subset[-t,t]$ (finite propagation); (ii) for $\lambda>0$ and every $x\ne\pm t$,
$$
W_t(x)=\frac12\,J_0\!\big(\lambda\sqrt{t^{2}-x^{2}}\big)\ \ \text{for }|x|<t,
\qquad W_t(x)=0\ \ \text{for }|x|>t;
\tag{0.12}
$$
(iii) the zero set of $W_t$ inside the open light cone $\{t>0,\ |x|<t\}$ is exactly
$$
\bigcup_{k\ge1:\ j_{0,k}<\lambda t}\Big\{t^{2}-x^{2}=\frac{j_{0,k}^{2}}{\lambda^{2}}\Big\},
\qquad 0<j_{0,1}<j_{0,2}<\dots\ \text{the zeros of } J_0 ,
\tag{0.13}
$$
so $W_t$ has no zero in $\{|x|<t\}$ when $\lambda t\le j_{0,1}=2.40482555769\ldots$. In contrast, by Theorem 1 (and $K_1>0$), $p_{\lambda,t}(x)>0$ for all $x$: the tempered *heat* equation has infinite propagation speed.

---

## 1. Inputs and classical facts

### 1.1 Archived inputs (not re-proved)

* **[ARCHIVE-A]** (Theorem 6.1 of Part VI of `results/fractional_pde_findings.tex`; member `m2` of swarm `smy3j7b6h`):
  $$p_{\lambda,t}(x)=e^{\lambda t}\frac{\lambda t}{\pi\sqrt{t^{2}+x^{2}}}K_1\big(\lambda\sqrt{t^{2}+x^{2}}\big),\qquad \lambda>0,\ t>0,\ x\in\mathbb R,$$
  equivalently $\widehat{p_{\lambda,t}}(\xi)=\exp\{-t(\sqrt{\lambda^{2}+\xi^{2}}-\lambda)\}$, and $p_{0,t}(x)=\lim_{\lambda\downarrow0}p_{\lambda,t}(x)=t/[\pi(t^{2}+x^{2})]$ (Corollary 6.2).
* **[ARCHIVE-B]** (Theorem 2.3 and 5.1 of Part VI): $p_{\lambda,t}$ is a probability density; $\int x^{2}p_{\lambda,t}=t/\lambda$; $\int x^{4}p_{\lambda,t}=3t(1+\lambda t)/\lambda^{3}$ (case $s=1/2$, $d=1$). We use these only as consistency checks.

### 1.2 Classical facts imported (recorded in `sources.md`)

* **(C1)** $K_\nu(z)=\int_0^\infty e^{-z\cosh s}\cosh(\nu s)\,ds$ for $\nu\in\mathbb R$, $z>0$; hence $K_\nu(z)>0$, $K_\nu$ is strictly increasing in $\nu\ge0$, and $K_0<K_1$.
* **(C2)** $K_{1/2}(z)=\sqrt{\pi/(2z)}\,e^{-z}$ and $K_{3/2}(z)=\sqrt{\pi/(2z)}\,e^{-z}(1+1/z)$ (direct check in $z^{2}K''+zK'-(z^{2}+\nu^{2})K=0$).
* **(C3)** $K_0'=-K_1$, $K_1'=-K_0-K_1/z$; hence $\dfrac{d}{dz}\big(zK_1(z)\big)=-zK_0(z)$.
* **(C4)** As $z\downarrow0$: $K_1(z)=\dfrac1z+\dfrac z2\big(\ln\frac z2+\gamma-\tfrac12\big)+O\big(z^{3}|\ln z|\big)$. As $z\to\infty$: $K_1(z)=\sqrt{\dfrac{\pi}{2z}}\,e^{-z}\big(1+\dfrac{3}{8z}+O(z^{-2})\big)$.
* **(C5)** Macdonald's integral $\displaystyle\int_0^\infty\cos(x\xi)\frac{e^{-t\sqrt{\xi^{2}+\lambda^{2}}}}{\sqrt{\xi^{2}+\lambda^{2}}}d\xi=K_0\big(\lambda\sqrt{x^{2}+t^{2}}\big)$; at $x=0$ differentiated in $t$ it gives $\displaystyle\int_0^\infty e^{-a\sqrt{\lambda^{2}+\xi^{2}}}d\xi=\lambda K_1(a\lambda)$ ($a>0$).
* **(C6)** Paley–Wiener–Schwartz theorem: a tempered distribution whose Fourier transform is (a.e. equal to) an entire function of exponential type $\le t$ is supported in $[-t,t]$.
* **(C7)** Sonine's integral $\displaystyle\int_0^t\cos(\xi x)\,J_0\big(\lambda\sqrt{t^{2}-x^{2}}\big)dx=\frac{\sin(t\sqrt{\lambda^{2}+\xi^{2}})}{\sqrt{\lambda^{2}+\xi^{2}}}$.
* **(C8)** $J_0$ solves $J_0''+\frac1zJ_0'+J_0=0$, $J_0(0)=1$, with simple positive zeros $0<j_{0,1}<j_{0,2}<\dots$, $j_{0,1}=2.40482555769\ldots$.
* **(C9)** Plancherel; dominated convergence; Gaussian integrals $\int_{\mathbb R}e^{-a\eta^{2}}d\eta=\sqrt{\pi/a}$, $\int_{\mathbb R}\eta^{2m}e^{-a\eta^{2}}d\eta=\sqrt{\pi}\,(2m-1)!!/(2^{m}a^{m+1/2})$.

### 1.3 Immediate consequences

From (C1), (C3), (C4): $z\mapsto zK_1(z)$ has derivative $-zK_0(z)<0$, tends to $1$ as $z\downarrow0$ and to $0$ as $z\to\infty$. Hence
$$
0<zK_1(z)<1\quad(z>0),\qquad zK_1(z)\to1\ (z\downarrow0),\qquad zK_1(z)\to0\ (z\to\infty).
\tag{1.1}
$$
Moreover $\dfrac{d}{d\tau}\big(\tau e^{\tau}K_1(\tau)\big)=e^{\tau}\tau\big(K_1(\tau)-K_0(\tau)\big)>0$ by (C1), and $\tau e^{\tau}K_1(\tau)\to1$ as $\tau\downarrow0$.

---

## 2. Proof of Theorem 1

By [ARCHIVE-A],
$$
\frac{p_{\lambda,t}(x)}{p_{0,t}(x)}
=\frac{e^{\lambda t}\lambda t\,K_1(z)/\big(\pi\sqrt{t^{2}+x^{2}}\big)}{t/\big(\pi(t^{2}+x^{2})\big)}
=e^{\lambda t}\,zK_1(z),\qquad z=\lambda\sqrt{t^{2}+x^{2}}.
\tag{2.1}
$$

**(a),(b).** For $x>0$, $\frac{dz}{dx}=\lambda^{2}x/z>0$ and $z\mapsto zK_1(z)$ is strictly decreasing by (1.1); hence $\rho_{\lambda,t}$ is strictly decreasing in $|x|$ on $[0,\infty)$. By (1.1), $\rho_{\lambda,t}(x)\to0$ as $|x|\to\infty$. At $x=0$, $z=\lambda t=\tau$, so $\rho_{\lambda,t}(0)=A(\tau)=\tau e^{\tau}K_1(\tau)$, which is strictly increasing with $A(0^+)=1$ by §1.3; hence $A(\tau)>1$ for all $\tau>0$. So $\rho_{\lambda,t}$ is continuous, even, strictly decreasing on $[0,\infty)$, with $\rho_{\lambda,t}(0)>1$ and limit $0$: there is a unique $x_*>0$ with $\rho_{\lambda,t}(x_*)=1$, and $\rho_{\lambda,t}>1$ on $[0,x_*)$, $\rho_{\lambda,t}<1$ on $(x_*,\infty)$. Multiplying by $p_{0,t}>0$ gives the sign pattern of $p_{\lambda,t}-p_{0,t}$.

**(c).** $\rho_{\lambda,t}(x_*)=1$ is $e^{\tau}z_*K_1(z_*)=1$ with $z_*=\lambda\sqrt{t^{2}+x_*^{2}}$, i.e. $z_*K_1(z_*)=e^{-\tau}\in(0,1)$. By (1.1) there is exactly one solution $z_*=z_*(\tau)$, and it satisfies $z_*>\tau$ because $e^{-\tau}<\tau K_1(\tau)$ (as $A(\tau)>1$). Hence $x_*^{2}=(z_*^{2}-\tau^{2})/\lambda^{2}>0$, which is (0.1).

**(d).** $q_{\lambda,t}/p_{0,t}=zK_1(z)\in(0,1)$ by (1.1), so $0<q_{\lambda,t}<p_{0,t}$ strictly; and for fixed $t,x$, $z\downarrow0$ as $\lambda\downarrow0$, so $q_{\lambda,t}(x)\to p_{0,t}(x)$.

**(e).** By (C1) and $0<\frac12<1<\frac32$, we have $K_{1/2}(z)<K_1(z)<K_{3/2}(z)$ for $z>0$; with (C2) and multiplying by $z$,
$$
\sqrt{\frac{\pi z}{2}}\,e^{-z}<zK_1(z)<\sqrt{\frac{\pi z}{2}}\,e^{-z}\Big(1+\frac1z\Big).
\tag{2.2}
$$
Together with (1.1) this gives the first inequality of (0.2). For the last inequality: $K_1(1)=\int_0^\infty e^{-\cosh s}\cosh s\,ds=\int_0^\infty e^{-\sqrt{1+u^{2}}}du$ (substitute $u=\sinh s$), and $\sqrt{1+u^{2}}\le1+u^{2}/2$, so
$$
K_1(1)\ge e^{-1}\int_0^\infty e^{-u^{2}/2}\,du=e^{-1}\sqrt{\frac{\pi}{2}}=0.46107\ldots>0.44 .
$$
Since $z\mapsto zK_1(z)$ is decreasing, $zK_1(z)\ge 1\cdot K_1(1)\ge e^{-1}\sqrt{\pi/2}=0.46107\ldots>0.44$ for $0<z\le1$. Multiplying (0.2) by $e^{\lambda t}p_{0,t}(x)>0$ yields (0.3). $\square$

**Remark 2.1.** The special value $K_1(1)=0.601907230197\ldots$ shows that the constant in the last inequality of (0.2) is far from optimal; the proof above only needs the elementary Gaussian bound.

---

## 3. Proof of Theorem 2

### 3.1 Small-$\tau$ asymptotics

Let $\tau\downarrow0$ and $z=z_*(\tau)\downarrow0$. By (C4),
$$
zK_1(z)=1+\frac{z^{2}}{2}\Big(\ln\frac z2+\gamma-\frac12\Big)+O\big(z^{4}|\ln z|\big),
\qquad e^{-\tau}=1-\tau+O(\tau^{2}).
$$
Since $z\downarrow0$, $\ln\frac z2+\gamma-\frac12\to-\infty$, so the $O(z^{4}|\ln z|)$ term is $o\!\big(z^{2}|\ln z|\big)$; equating $zK_1(z)=e^{-\tau}$ gives
$$
\frac{z^{2}}{2}\Big(\ln\frac2z+\frac12-\gamma\Big)=\tau\big(1+O(\tau)\big)+O\big(z^{4}|\ln z|\big)=\tau(1+O(\tau)).
\tag{3.1}
$$
Put $L:=\ln(1/z)\to\infty$; then $\ln\frac2z+\frac12-\gamma=L+O(1)$, so $z^{2}=\frac{2\tau(1+O(\tau))}{L+O(1)}$ and, taking logarithms,
$-2L=\ln(2\tau)-\ln(L+O(1))+O(\tau)$, i.e. $2L=\ln\frac1\tau-\ln2+\ln L+O(1)$, whence
$$
L=\frac12\ln\frac1\tau\Big(1+O\Big(\frac{\ln\ln(1/\tau)}{\ln(1/\tau)}\Big)\Big).
$$
Substituting into (3.1) gives the first relation of (0.4). For the second, note $\tau^{2}=o(z_*^{2})$ (since $z_*^{2}\ln(1/\tau)/(4\tau)\to1$ and $\tau\ln(1/\tau)\to0$), so by (0.1)
$$
x_*^{2}=\frac{z_*^{2}-\tau^{2}}{\lambda^{2}}=\frac{z_*^{2}}{\lambda^{2}}\big(1+o(1)\big)
=\frac{4\tau}{\lambda^{2}\ln(1/\tau)}\big(1+o(1)\big)
=\frac{4t}{\lambda\ln(1/(\lambda t))}\big(1+o(1)\big).
$$

### 3.2 Large-$\tau$ asymptotics

Let $\tau\to\infty$, $z=z_*(\tau)\to\infty$. By (C4), $zK_1(z)=\sqrt{\frac{\pi z}{2}}\,e^{-z}\big(1+\frac{3}{8z}+O(z^{-2})\big)$; taking logarithms of $zK_1(z)=e^{-\tau}$,
$$
-z+\frac12\ln\frac{\pi z}{2}+\ln\Big(1+\frac{3}{8z}+O(z^{-2})\Big)=-\tau,
\qquad\text{i.e.}\qquad
z=\tau+\frac12\ln\frac{\pi z}{2}+\frac{3}{8z}+O(z^{-2}).
\tag{3.2}
$$
Since $\frac12\ln\frac{\pi z}{2}=\frac12\ln\frac{\pi\tau}{2}+\frac12\ln\frac z\tau$ and $\frac z\tau=1+O(\frac{\ln\tau}{\tau})$, we get $\frac12\ln\frac{\pi z}2=\frac12\ln\frac{\pi\tau}2+O(\frac{\ln\tau}\tau)$, and one more substitution of the leading form into (3.2) gives
$$
z_*(\tau)=\tau+\frac12\ln\frac{\pi\tau}{2}+\frac{\ln(\pi\tau/2)}{4\tau}+\frac{3}{8\tau}+O\Big(\frac{(\ln\tau)^{2}}{\tau^{2}}\Big),
$$
because $\frac{3}{8z}=\frac{3}{8\tau}+O\big(\frac{\ln\tau}{\tau^{2}}\big)$. This is the first relation of (0.5). For the second, write $\delta:=z_*-\tau=\frac12\ln\frac{\pi\tau}2+O(\frac{\ln\tau}{\tau})$; then
$$
x_*^{2}=\frac{z_*^{2}-\tau^{2}}{\lambda^{2}}=\frac{\delta(2\tau+\delta)}{\lambda^{2}}
=\frac{\delta\cdot2\tau}{\lambda^{2}}\Big(1+O\Big(\frac{\ln\tau}{\tau}\Big)\Big)
=\frac{t}{\lambda}\ln\frac{\pi\lambda t}{2}\Big(1+O\Big(\frac{\ln(\lambda t)}{\lambda t}\Big)\Big). \qquad\square
$$

---

## 4. Proof of Theorem 3

### 4.1 Fourier representation of the scaled density

Let $X_\lambda$ have density $p_{\lambda,t}$ and put $Y_\lambda:=\sqrt\lambda\,X_\lambda$. Its density is
$$
p^{(\lambda)}(y):=\lambda^{-1/2}p_{\lambda,t}\big(\lambda^{-1/2}y\big),
$$
with characteristic function (using [ARCHIVE-A])
$$
\widehat{p^{(\lambda)}}(\eta)=\hat p_{\lambda,t}(\sqrt\lambda\,\eta)
=\exp\Big\{-t\big(\sqrt{\lambda^{2}+\lambda\eta^{2}}-\lambda\big)\Big\}.
$$
Rationalising,
$$
\sqrt{\lambda^{2}+\lambda\eta^{2}}-\lambda=\frac{\lambda\eta^{2}}{\sqrt{\lambda^{2}+\lambda\eta^{2}}+\lambda}
=\frac{\eta^{2}}{\sqrt{1+\eta^{2}/\lambda}+1}=\frac{\eta^{2}}{2}-\Delta_\lambda(\eta),
\tag{4.1}
$$
where, with $s:=\eta^{2}/\lambda\ge0$,
$$
\Delta_\lambda(\eta)=\frac{\eta^{2}}{2}\cdot\frac{\sqrt{1+s}-1}{\sqrt{1+s}+1}
=\frac{\eta^{4}}{8\lambda}\,g(s),\qquad g(s):=\frac{4}{(\sqrt{1+s}+1)^{2}}\in(0,1].
\tag{4.2}
$$
Hence
$$
\widehat{p^{(\lambda)}}(\eta)=e^{-t\eta^{2}/2}\,e^{\,t\Delta_\lambda(\eta)}.
\tag{4.3}
$$
Recall $\hat\phi_t(\eta)=e^{-t\eta^{2}/2}$ and $\widehat{\phi_t^{(4)}}(\eta)=\eta^{4}e^{-t\eta^{2}/2}$ (since $\partial_y\mapsto i\eta$).

### 4.2 Two elementary inequalities

(i) $1-g(s)\le\frac s2$ for all $s\ge0$. Indeed, with $u=\sqrt{1+s}\ge1$,
$1-g(s)=\frac{(u+1)^{2}-4}{(u+1)^{2}}=\frac{(u-1)(u+3)}{(u+1)^{2}}$ and $\frac s2=\frac{(u-1)(u+1)}{2}$, $u+1>0$, so the claim is $2(u+3)\le(u+1)^{3}$, true for $u\ge1$ (equality at $u=1$, and $3(u+1)^{2}\ge12>2$).

(ii) If $0\le s\le2$ then $t\Delta_\lambda(\eta)\le\frac{t\eta^{2}}{4}$. Indeed $t\Delta_\lambda=\frac{t\eta^{4}}{8\lambda}g(s)\le\frac{t\eta^{4}}{8\lambda}=\frac{t\eta^{2}s}{8}\le\frac{t\eta^{2}}4$.

(iii) If $s=\eta^{2}/\lambda\ge2$ then $\sqrt{1+s}+1\le2\sqrt s$ (the ratio $(\sqrt{1+s}+1)/\sqrt s$ is decreasing on $s\ge2$ and equals $(\sqrt3+1)/\sqrt2=1.93\ldots$ at $s=2$). Hence, by (4.1), for $|\eta|\ge\sqrt{2\lambda}$
$$
\sqrt{\lambda^{2}+\lambda\eta^{2}}-\lambda=\frac{\eta^{2}}{\sqrt{1+s}+1}\ge\frac{\eta^{2}}{2\sqrt s}=\frac{\sqrt\lambda\,|\eta|}{2},
\qquad |\widehat{p^{(\lambda)}}(\eta)|\le e^{-\frac t2\sqrt\lambda\,|\eta|}.
$$

### 4.3 The estimate

Write $u:=t\Delta_\lambda(\eta)=\frac{t\eta^{4}}{8\lambda}g(s)$. By (4.3),
$$
\widehat{p^{(\lambda)}}-\hat\phi_t-\frac{t}{8\lambda}\eta^{4}\hat\phi_t
=e^{-t\eta^{2}/2}\Big(e^{u}-1-\frac{t\eta^{4}}{8\lambda}\Big)
=e^{-t\eta^{2}/2}\Big[(e^{u}-1-u)-\frac{t\eta^{4}}{8\lambda}\big(1-g(s)\big)\Big].
$$
Using $0\le e^{u}-1-u\le\frac{u^{2}}{2}e^{u}$ for $u\ge0$ and (i),
$$
\Big|\widehat{p^{(\lambda)}}-\hat\phi_t-\frac{t}{8\lambda}\eta^{4}\hat\phi_t\Big|
\le e^{-t\eta^{2}/2}\,\frac{u^{2}}{2}\,e^{u}+\frac{t\eta^{6}}{16\lambda^{2}}e^{-t\eta^{2}/2}.
\tag{4.4}
$$
On $|\eta|\le\sqrt{2\lambda}$ (i.e. $s\le2$) we have by (ii) $e^{-t\eta^{2}/2}e^{u}\le e^{-t\eta^{2}/4}$, and $u^{2}\le\frac{t^{2}\eta^{8}}{64\lambda^{2}}$; so by (4.4)
$$
\Big|\widehat{p^{(\lambda)}}-\hat\phi_t-\frac{t}{8\lambda}\eta^{4}\hat\phi_t\Big|
\le\frac{1}{\lambda^{2}}e^{-t\eta^{2}/4}\Big(\frac{t^{2}\eta^{8}}{128}+\frac{t\eta^{6}}{16}\Big).
$$
On $|\eta|>\sqrt{2\lambda}$ we use (iii) together with $\eta^{4}e^{-t\eta^{2}/2}\le C_1t^{-2}e^{-t\eta^{2}/4}$, $\sup_{\rho\ge0}\rho^{4}e^{-t\rho^{2}/4}=C_1t^{-2}$, to get
$$
\int_{|\eta|>\sqrt{2\lambda}}\Big(|\widehat{p^{(\lambda)}}|+|\hat\phi_t|+\Big|\frac{t\eta^{4}}{8\lambda}\hat\phi_t\Big|\Big)d\eta
\le\frac{4}{t\sqrt\lambda}e^{-\frac t2\lambda\sqrt2}+C_1t^{-5/2}e^{-t\lambda/5}+\frac{C_1t^{-5/2}}{8\lambda}e^{-t\lambda/5}\le C_2\,t^{-5/2}\lambda^{-2}
$$
for $\lambda\ge1$ (using $e^{-x}\le2x^{-2}$); here $C_1,C_2$ are absolute constants.

Now by Fourier inversion and Plancherel's $L^{1}(\hat{}\to L^{\infty})$ bound,
$$
\sup_{y\in\mathbb R}\Big|\lambda^{-1/2}p_{\lambda,t}(\lambda^{-1/2}y)-\phi_t(y)-\frac{t}{8\lambda}\phi_t^{(4)}(y)\Big|
\le\frac{1}{2\pi}\int_{\mathbb R}\Big|\widehat{p^{(\lambda)}}(\eta)-\hat\phi_t(\eta)-\frac{t}{8\lambda}\eta^{4}\hat\phi_t(\eta)\Big|\,d\eta .
$$
The contribution of $\{|\eta|\le\sqrt{2\lambda}\}$ is (C9)
$$
\frac{1}{2\pi\lambda^{2}}\Big[\frac{t^{2}}{128}\int_{\mathbb R}\eta^{8}e^{-t\eta^{2}/4}d\eta+\frac{t}{16}\int_{\mathbb R}\eta^{6}e^{-t\eta^{2}/4}d\eta\Big]
=\frac{1}{2\pi\lambda^{2}}\Big[\frac{t^{2}}{128}\,3360\sqrt\pi\,t^{-9/2}+\frac{t}{16}\,240\sqrt\pi\,t^{-7/2}\Big]
=\frac{165}{8\sqrt\pi\,t^{5/2}\lambda^{2}},
$$
and the contribution of $\{|\eta|>\sqrt{2\lambda}\}$ is at most $C_2t^{-5/2}\lambda^{-2}$ by the estimate above.

### 4.4 Statement

**Theorem 3.1.** For all $\lambda\ge1$, $t>0$ and all $y\in\mathbb R$,
$$
\Big|\lambda^{-1/2}p_{\lambda,t}(\lambda^{-1/2}y)-\phi_t(y)-\frac{t}{8\lambda}\phi_t^{(4)}(y)\Big|
\le\Big(\frac{165}{8\sqrt\pi}+C_2\Big)\,t^{-5/2}\lambda^{-2},
$$
with $C_2$ the absolute constant of the tail estimate above. In particular (0.6) holds. $\square$

*Consistency.* $\int_{\mathbb R}\phi_t^{(4)}=0$ and $\int_{\mathbb R}y^{2}\phi_t^{(4)}(y)dy=0$ (integration by parts), so Theorem 3.1 predicts no $\lambda^{-1}$-correction to the total mass or to the second moment, in agreement with the exact identities $\int p_{\lambda,t}=1$, $\int x^{2}p_{\lambda,t}=t/\lambda$ of [ARCHIVE-B]. The first affected moment is the fourth (verified in §8).

---

## 5. Proof of Theorem 4

**(a).** By [ARCHIVE-A], $\pi t\,p_{\lambda,t}(0)=\pi t\,e^{\lambda t}\frac{\lambda t}{\pi t}K_1(\lambda t)=\tau e^{\tau}K_1(\tau)=A(\tau)$. By (C4), $\tau K_1(\tau)=1+\frac{\tau^{2}}{2}(\ln\frac\tau2+\gamma-\frac12)+O(\tau^{4}|\ln\tau|)$; multiplying by $e^{\tau}=1+\tau+\frac{\tau^{2}}{2}+\frac{\tau^{3}}{6}+O(\tau^{4})$ gives
$$
A(\tau)=1+\tau+\frac{\tau^{2}}{2}+\frac{\tau^{3}}{6}+\frac{\tau^{2}}{2}\Big(\ln\frac\tau2+\gamma-\frac12\Big)+\frac{\tau^{3}}{2}\Big(\ln\frac\tau2+\gamma-\frac12\Big)+O(\tau^{4}|\ln\tau|),
$$
which is (0.7).

**(b).** Write $r(t):=\sqrt{x^{2}+t^{2}}=|x|+\frac{t^{2}}{2|x|}+O(t^{4})$ and $F(r):=K_1(\lambda r)/r$. Then $F(r(t))=F(|x|)+\frac{F'(|x|)}{2|x|}t^{2}+O(t^{4})$, while $e^{\lambda t}=1+\lambda t+\frac{\lambda^{2}t^{2}}{2}+O(t^{3})$. By [ARCHIVE-A],
$$
p_{\lambda,t}(x)=\frac{\lambda}{\pi}\,t\,e^{\lambda t}F(r(t))
=\frac{\lambda}{\pi}\Big[t+\lambda t^{2}+\frac{\lambda^{2}}{2}t^{3}+O(t^{4})\Big]\Big[F+\frac{F'}{2|x|}t^{2}+O(t^{4})\Big],
$$
which gives (0.8); and by (C3), $F'(r)=\frac{\lambda K_1'(\lambda r)}{r}-\frac{K_1(\lambda r)}{r^{2}}=-\frac{\lambda K_0(\lambda r)}{r}-\frac{2K_1(\lambda r)}{r^{2}}$.

**(c).** By [ARCHIVE-A] with $x=ty$,
$$
t\,p_{\lambda,t}(ty)=e^{\tau}\frac{\lambda t^{2}}{\pi\,t\sqrt{1+y^{2}}}\,K_1\big(\tau\sqrt{1+y^{2}}\big)
=\frac{e^{\tau}}{\pi(1+y^{2})}\,\tau\sqrt{1+y^{2}}\,K_1\big(\tau\sqrt{1+y^{2}}\big).
$$
Applying (C4) with $z=\tau\sqrt{1+y^{2}}$ gives (0.9), uniformly for $y$ in compact sets. $\square$

---

## 6. Proof of Theorem 5

By Plancherel and [ARCHIVE-A], $\hat p_{\lambda,t}(\xi)=e^{-t(\sqrt{\lambda^{2}+\xi^{2}}-\lambda)}$, so
$$
\|p_{\lambda,t}\|_{2}^{2}=\frac{1}{2\pi}\int_{\mathbb R}e^{-2t(\sqrt{\lambda^{2}+\xi^{2}}-\lambda)}d\xi
=\frac{e^{2\lambda t}}{\pi}\int_0^\infty e^{-2t\sqrt{\lambda^{2}+\xi^{2}}}\,d\xi
=\frac{\lambda e^{2\lambda t}}{\pi}K_1(2\lambda t),
$$
where (C5) was used with $a=2t$. Since $q_{\lambda,t}=e^{-\lambda t}p_{\lambda,t}$, $\|q_{\lambda,t}\|_{2}^{2}=\frac{\lambda}{\pi}K_1(2\lambda t)$; by (1.1), $2\lambda tK_1(2\lambda t)<1$, hence $\|q_{\lambda,t}\|_{2}^{2}<\frac{1}{2\pi t}$. Finally
$\|p_{0,t}\|_{2}^{2}=\frac{t^{2}}{\pi^{2}}\int_{\mathbb R}(t^{2}+x^{2})^{-2}dx=\frac{t^{2}}{\pi^{2}}\cdot\frac{\pi}{2t^{3}}=\frac{1}{2\pi t}$.

For (0.11): by Theorem 1(a), $p_{\lambda,t}-p_{0,t}>0$ on $(-x_*,x_*)$ and $<0$ on $\{|x|>x_*\}$; since $\int(p_{\lambda,t}-p_{0,t})=1-1=0$,
$\int_{\mathbb R}|p_{\lambda,t}-p_{0,t}|=2\int_{\{|x|>x_*\}}(p_{0,t}-p_{\lambda,t})$; and $\mathrm{TV}=\frac12\|\cdot\|_{L^{1}}$. $\square$

---

## 7. Proof of Theorem 6

**(i).** Let $g_\lambda(\xi):=\dfrac{\sin(t\sqrt{\lambda^{2}+\xi^{2}})}{\sqrt{\lambda^{2}+\xi^{2}}}$. As a function of $w=\xi^{2}+\lambda^{2}$, $\frac{\sin(t\sqrt w)}{\sqrt w}=\sum_{k\ge0}\frac{(-1)^{k}t^{2k+1}}{(2k+1)!}w^{k}$ is entire, so $g_\lambda$ is entire in $\xi$. For $\xi=\xi_1+i\xi_2$ in the closed upper half-plane, the principal branch of $\sqrt{\xi^{2}+\lambda^{2}}$ is holomorphic (since $\xi^{2}+\lambda^{2}\in(-\infty,0]$ forces $\xi=\pm iy$, $y\ge\lambda$, i.e. $\mathrm{Im}\,\xi\ne0$ or a boundary point), and $|\mathrm{Im}\sqrt{\xi^{2}+\lambda^{2}}|\le|\xi_2|$: with $a=\xi_1^{2}+\lambda^{2}$, $b=\xi_2^{2}$ one has $|\xi^{2}+\lambda^{2}|^{2}=(a-b)^{2}+4\xi_1^{2}\xi_2^{2}=(a+b)^{2}-4\lambda^{2}\xi_2^{2}\le(a+b)^{2}$, so $v^{2}=\frac{|\xi^{2}+\lambda^{2}|-(a-b)}{2}\le\frac{(a+b)-(a-b)}{2}=b$. Hence $|\sin(t\sqrt{\xi^{2}+\lambda^{2}})|\le e^{t|\xi_2|}$ and $|g_\lambda(\xi)|\le C_\lambda e^{t|\mathrm{Im}\,\xi|}$ (with $C_\lambda$ from $|\sqrt{\xi^{2}+\lambda^{2}}|\ge c(1+|\xi|)$ for $|\xi|\ge2\lambda$). By (C6), $\operatorname{supp}W_t\subset[-t,t]$. (For $\lambda=0$, $g_0(\xi)=\sin(t\xi)/\xi$ is entire of exponential type $t$; the same argument applies. This finite-propagation statement at $s=1$ is also Part V of the archive; the proof is included only for completeness.)

**(ii).** For $\lambda>0$ and $|x|<t$ put $V_t(x):=\frac12J_0(\lambda\sqrt{t^{2}-x^{2}})$ and $V_t(x):=0$ for $|x|\ge t$ (so $V_t$ is the right side of (0.12)). Then $V_t\in L^{1}(\mathbb R)$ and, by (C7) and evenness of the integrand,
$$
\widehat{V_t}(\xi)=\int_{-t}^{t}e^{-i\xi x}\tfrac12J_0\big(\lambda\sqrt{t^{2}-x^{2}}\big)dx
=\int_0^t\cos(\xi x)J_0\big(\lambda\sqrt{t^{2}-x^{2}}\big)dx
=\frac{\sin(t\sqrt{\lambda^{2}+\xi^{2}})}{\sqrt{\lambda^{2}+\xi^{2}}}=\widehat{W_t}(\xi).
$$
Since $V_t\in L^{1}$, the identity $\widehat{V_t}=\widehat{W_t}$ gives $W_t=V_t$ in $\mathcal S'$ and hence a.e.

It remains to compare pointwise. Write $\omega_\lambda(\xi):=\sqrt{\lambda^{2}+\xi^{2}}$. For $|\xi|\to\infty$,
$$\omega_\lambda(\xi)-|\xi|=\frac{\lambda^{2}}{\omega_\lambda(\xi)+|\xi|}=O(|\xi|^{-1}),\qquad
\frac{1}{\omega_\lambda(\xi)}-\frac{1}{|\xi|}=O(|\xi|^{-3}),$$
so, using $|\sin a-\sin b|\le|a-b|$,
$$\frac{\sin(t\omega_\lambda(\xi))}{\omega_\lambda(\xi)}-\frac{\sin(t|\xi|)}{|\xi|}=O(|\xi|^{-2})\in L^{1}(\mathbb R);$$
the difference is also bounded near $\xi=0$ (both terms are smooth and even). Hence
$\widehat{W_t}(\xi)=\frac{\sin(t|\xi|)}{|\xi|}+\rho(\xi)$ with $\rho\in L^{1}(\mathbb R)$, so
$$W_t(x)=\frac{1}{2\pi}\int_{\mathbb R}e^{ix\xi}\frac{\sin(t|\xi|)}{|\xi|}\,d\xi+\frac{1}{2\pi}\int_{\mathbb R}e^{ix\xi}\rho(\xi)\,d\xi
=\frac{1}{2}\mathbf 1_{\{|x|<t\}}+\frac{1}{4}\mathbf 1_{\{|x|=t\}}+\text{(continuous in }x),$$
by the classical Dirichlet integral. Therefore $W_t$ is continuous on $\mathbb R\setminus\{\pm t\}$, and so is $V_t$; being equal a.e., they coincide at every $x\ne\pm t$. This proves (0.12) for $|x|\ne t$ (and hence the zero set (0.13) in the open cone).

**(iii).** By (0.12) and (C8), $W_t(x)=0$ with $|x|<t$ iff $\lambda\sqrt{t^{2}-x^{2}}=j_{0,k}$ for some $k\ge1$; this requires $j_{0,k}<\lambda t$ and gives $t^{2}-x^{2}=j_{0,k}^{2}/\lambda^{2}$. This is (0.13); and no $k$ is available when $\lambda t\le j_{0,1}$.

Finally, $p_{\lambda,t}(x)>0$ for all $x\in\mathbb R$ and $t>0$ by [ARCHIVE-A] and $K_1>0$ (C1): no finite propagation for the heat semigroup. $\square$

---

## 8. Numerical verification

`verify.py` (Python 3, `mpmath`, 50 decimal digits, fixed grids and loops, no randomness) reproduces `verify_output.txt`. The checks (all deterministic) cover:

1. the closed form against high-precision Fourier quadrature (relative error $<10^{-25}$);
2. normalisation $\int p_{\lambda,t}=1$, and [ARCHIVE-B] moments $m_2=t/\lambda$, $m_4=3t(1+\lambda t)/\lambda^{3}$;
3. monotonicity of $x\mapsto\rho_{\lambda,t}(x)$ on grids, $\rho_{\lambda,t}(0)>1$, and strict increase of $A(\tau)$;
4. the unique crossing: residual $|p_{\lambda,t}(x_*)-p_{0,t}(x_*)|<10^{-30}$, sign pattern, and agreement of $x_*$ with (0.1);
5. the crossover asymptotics (0.4), (0.5) including the refined two-term formula for $z_*$ and the ratio tests for $x_*^{2}$;
6. the diffusive limit (0.6): $\max_y|\lambda(p^{(\lambda)}(y)-\phi_t(y))-\frac t8\phi_t^{(4)}(y)|$ decreasing like $\lambda^{-1}$ and $\lambda\max_y|p^{(\lambda)}-\phi_t|$ converging to $\max_y|\frac t8\phi_t^{(4)}(y)|$;
7. the short-time expansions (0.7), (0.8), (0.9) with their error orders;
8. the $L^{2}$ identities (0.10) and the total-variation identity (0.11);
9. the Bessel bounds (0.2), the domination (d), and the inequalities $K_{1/2}<K_1<K_{3/2}$, $K_0<K_1$;
10. the Klein–Gordon formula (0.12) against Fourier quadrature, vanishing outside $|x|<t$, and the zero set (0.13) (first zero of $J_0$).

Quoted values (all from `verify_output.txt`):

* closed form vs Fourier quadrature: relative errors $2.7\times10^{-51}$, $1.3\times10^{-51}$, $8.0\times10^{-51}$;
* small-$\tau$ crossing: $z_*^{2}\ln(1/\tau)/(4\tau)=0.80098,\ 0.83923,\ 0.86376,\ 0.88105,\ 0.89399,\ 0.91224$ at $\tau=10^{-4},10^{-6},10^{-8},10^{-10},10^{-12},10^{-16}$ (increasing to $1$), and the same values for $x_*^{2}\lambda\ln(1/(\lambda t))/(4t)$ at $\lambda=1$;
* large-$\tau$ crossing: $z_*-(\tau+\frac12\ln\frac{\pi\tau}{2})=0.10024$ ($\tau=10$), $0.016203$ ($10^2$), $0.0022110$ ($10^4$), $3.3660\times10^{-5}$ ($10^5$); refined two-term error $-6.11\times10^{-3},-1.89\times10^{-4},-6.44\times10^{-8},-9.69\times10^{-10}$; $x_*^{2}/(\frac{t}{\lambda}\ln\frac{\pi\lambda t}{2})=1.000299$ ($\tau=10^4$), $1.000036$ ($\tau=10^5$);
* diffusive limit ($t=0.7$): $\max_y|\lambda(p^{(\lambda)}(y)-\phi_t(y))-\frac t8\phi_t^{(4)}(y)|=0.02153,\ 2.494\times10^{-3},\ 2.533\times10^{-4},\ 2.537\times10^{-5}$ for $\lambda=10,10^2,10^3,10^4$; $\lambda\max_y|p^{(\lambda)}-\phi_t|=0.255432$ vs $\max_y|\frac t8\phi_t^{(4)}|=0.255443$; $\int\phi_t^{(4)}=\int y^{2}\phi_t^{(4)}=0$ to $10^{-40}$;
* $L^{2}$: relative error $2.7\times10^{-51}$; $\mathrm{TV}=0.124573$ for $(\lambda,t)=(1.3,0.7)$ and $0.099206$ for $(0.2,3.0)$, with $\|p_{\lambda,t}-p_{0,t}\|_{1}=2\,\mathrm{TV}$ to $10^{-22}$;
* Klein--Gordon: $j_{0,1}=2.404825557695773$, zero of $W$ at $t^{2}-x^{2}=j_{0,1}^{2}/\lambda^{2}$ to $10^{-40}$, no zero for $\lambda t<j_{0,1}$ (grid minimum $0.93847$).

---

## 9. Scope, novelty and what is not claimed

* The closed form [ARCHIVE-A], the limits [ARCHIVE-A], the tail asymptotics and the moment formulas [ARCHIVE-B] are archived results of Part VI and are **not** re-proved here.
* New here: Theorems 1–5 in full, Theorem 6(ii)–(iii) (the exact 1+1D Klein–Gordon kernel and its zero set), the explicit two-sided bounds (0.2)–(0.3) (partially answering Open Point 3 of the archived report), and the exact first corrections and rates in (0.6), (0.7), (0.9).
* No claim of literature priority is made, and no physical or nonlinear application is asserted. All statements concern the explicitly specified operator $L_{\lambda,1/2}$/$A_\lambda$ on $\mathbb R$.
