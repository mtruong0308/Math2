# Sharp fractional Hardy inequalities on bounded intervals for every order $s\in(0,1)$

**Member:** m8, swarm `smy59stgp`, direction **d5**.
**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (exact separation of archived, classical and new inputs), `verify.py` (deterministic sympy/numpy/mpmath verification), `verify_output.txt` (saved output ending in `ALL CHECKS PASSED`).

---

## 0. Statement of the result and the archived open point it settles

This report settles **Open Point 1 of Part VII** of `results/fractional_pde_findings.tex` for the restricted (integral/Fourier-multiplier) fractional Laplacian on a bounded interval, for **every** order $s\in(0,1)$ (not only $s=\frac12$). The relevant archived statements are:

* `results/fractional_pde_findings.tex`, Part VII, *Open points*, item 1: “**Bounded intervals.** On a bounded interval $(0,L)$ with zero exterior data there are two boundary components; the exact sharp constant for $\int_0^L |u|^2\operatorname{dist}(x,\{0,L\})^{-2s}\,dx$ is not given by a single power ground state, and no closed formula is obtained here. The half-space theorem gives a lower bound by localization, but its sharpness on bounded intervals is not addressed.”
* `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m1/report.md`, §7: the case $s=\frac12$ was settled there, and “for $s\ne\frac12$ a Möbius map multiplies the kernel by nonconstant Jacobian factors, so Open Point 1 of the archive remains open for $s\ne\frac12$.”
* `results/fractional_pde_findings_iii/swarm_smy52eqrp_m6/report.md`, §7: “the extension of interval Hardy constants to $s\ne\frac12$ remains open.”

Throughout, $0<s<1$, $L>0$, $\widehat u(\xi)=\int_{\mathbb R}e^{-ix\xi}u(x)\,dx$ and
$$
Q_s(u):=\int_{\mathbb R}|\xi|^{2s}|\widehat u(\xi)|^2\,\frac{d\xi}{2\pi}
=\frac{c_{1,s}}{2}\iint_{\mathbb R^2}\frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}\,dx\,dy,
\qquad
c_{1,s}:=\frac{4^s\Gamma(s+\frac12)}{\sqrt\pi\,|\Gamma(-s)|}.
$$
These are the archived normalisations of Part VII, (1.1)–(1.4) of `results/fractional_pde_findings.tex`. We write
$$
C_+(s):=\frac{\Gamma(s+\frac12)^2}{\pi},
\qquad
H^s_0(0,L):=\{u\in H^s(\mathbb R):\ u=0\ \text{a.e. on }\mathbb R\setminus(0,L)\},
$$
where $u$ is extended by $0$ before $Q_s$ is applied; $H^s_0(0,L)$ is the closure of $C_c^\infty(0,L)$ in $H^s(\mathbb R)$. Put
$$
H_{s,L}(x):=[x(L-x)]^{s-\frac12}\quad(0<x<L),\qquad H_{s,L}:=0\text{ outside }(0,L),
$$
and
$$
W_L(x):=L^{2s}[x(L-x)]^{-2s},\qquad \delta_L(x):=\min(x,L-x)\qquad(0<x<L).
$$

### Theorem 1 (sharp interval Hardy inequalities for all orders)

Let $0<s<1$ and $L>0$. For every $u\in H^s_0(0,L)$,
$$
\boxed{\quad Q_s(u)\ \ge\ C_+(s)L^{2s}\int_0^L\frac{|u(x)|^2}{[x(L-x)]^{2s}}\,dx
\ =\ C_+(s)\int_0^L W_L(x)|u(x)|^2\,dx,\quad}\tag{T1}
$$
and, consequently,
$$
\boxed{\quad Q_s(u)\ \ge\ C_+(s)\int_0^L\frac{|u(x)|^2}{\delta_L(x)^{2s}}\,dx .
\quad}\tag{T2}
$$
The constants in (T1) and (T2) are **sharp**:
$$
\inf_{0\ne u\in C_c^\infty(0,L)}
\frac{Q_s(u)}{\displaystyle\int_0^L W_L(x)|u(x)|^2\,dx}
=C_+(s),
\qquad
\inf_{0\ne u\in C_c^\infty(0,L)}
\frac{Q_s(u)}{\displaystyle\int_0^L \delta_L(x)^{-2s}|u(x)|^2\,dx}
=C_+(s).
\tag{T3}
$$
(and the same infima are obtained over $H^s_0(0,L)\setminus\{0\}$, by density and (T1)–(T2)). Moreover:

1. **(Exact remainder identity.)** For every $u\in C_c^\infty(0,L)$, with $\varphi:=u/H_{s,L}$ (extended by $0$ outside its support),
   $$
   Q_s(u)=C_+(s)\int_0^L W_L(x)|u(x)|^2\,dx
   +\frac{c_{1,s}}{2}\iint_{\mathbb R^2}
   \frac{H_{s,L}(x)H_{s,L}(y)\,(\varphi(x)-\varphi(y))^2}{|x-y|^{1+2s}}\,dx\,dy .
   \tag{T4}
   $$
   In particular, (T1) is strict for every nonzero $u\in C_c^\infty(0,L)$; equality in (T1) for such a $u$ would force $u$ to be a constant multiple of $H_{s,L}$. Since $H_{s,L}\notin H^s(\mathbb R)$ (Lemma 4 below), no nonzero function of the form $cH_{s,L}$ belongs to $H^s_0(0,L)$.
2. **(Strictness of (T2) and non-attainment.)** Inequality (T2) is strict for every nonzero $u\in H^s_0(0,L)$. Hence the constant in (T2) is not attained by any nonzero $u\in H^s_0(0,L)$; the constant in (T1) is not attained by any nonzero $u\in C_c^\infty(0,L)$.
3. **(Length independence.)** The sharp constant $C_+(s)$ in (T2) is independent of $L$ and equals the archived half-space constant (Part VII, (1.7)). The factor $L^{2s}$ in (T1) is exactly the scaling required by the weight $W_L$.

### Corollary 2 (symmetric interval and recovery of the archived $s=\frac12$ result)

For $u\in H^s_0(-1,1)$ (zero extension),
$$
Q_s(u)\ \ge\ 2^{2s}C_+(s)\int_{-1}^1\frac{|u(x)|^2}{(1-x^2)^{2s}}\,dx,
\qquad
Q_s(u)\ \ge\ C_+(s)\int_{-1}^1\frac{|u(x)|^2}{(1-|x|)^{2s}}\,dx,
\tag{C1}
$$
and both constants are sharp. At $s=\frac12$, since $2^{2s}C_+(s)=\frac2\pi$ and $C_+(s)=\frac1\pi$, the two inequalities become exactly Theorem 1 of `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m1/report.md`:
$$
Q_{1/2}(u)\ge\frac2\pi\int_{-1}^1\frac{u(x)^2}{1-x^2}\,dx,
\qquad
Q_{1/2}(u)\ge\frac1\pi\int_{-1}^1\frac{u(x)^2}{\operatorname{dist}(x,\{-1,1\})}\,dx .
$$
Thus (T1)–(T2) extend both archived interval inequalities from $s=\frac12$ to all $s\in(0,1)$.

---

## 1. Imported facts

All imported facts are listed again with exact references in `sources.md`.

### 1.1 Archived definitions (Part VII of `results/fractional_pde_findings.tex`)

We use the normalisations (1.1)–(1.7) of Part VII:
$$
(-\Delta)^s u(x)=c_{1,s}\,\mathrm{PV}\!\int_{\mathbb R}\frac{u(x)-u(y)}{|x-y|^{1+2s}}\,dy,
\qquad
Q_s(u)=\langle u,(-\Delta)^s u\rangle
=\frac{c_{1,s}}{2}\iint_{\mathbb R^2}\frac{(u(x)-u(y))^2}{|x-y|^{1+2s}}\,dx\,dy,
$$
with $c_{1,s}=4^s\Gamma(s+\frac12)/(\sqrt\pi|\Gamma(-s)|)$, and the sharp half-space constant
$$
C_+(s)=\frac{\Gamma(s+\frac12)^2}{\pi}.
\tag{1.1}
$$

### 1.2 Classical input: Dyda's fractional Laplacian of $(1-x^2)_+^p$ in one dimension

Let $0<\alpha<2$, $p>-1$, $u_p(x):=(1-x^2)_+^p$ on $\mathbb R$, and define
$$
\Delta^{\alpha/2}u(x)
:=\mathcal A_{1,-\alpha}\lim_{\varepsilon\downarrow0}
\int_{|y-x|>\varepsilon}\frac{u(y)-u(x)}{|y-x|^{1+\alpha}}\,dy,
\qquad
\mathcal A_{1,-\alpha}:=\frac{2^\alpha\Gamma(\frac{\alpha+1}{2})}{\sqrt\pi\,|\Gamma(-\frac\alpha2)|}.
\tag{1.2}
$$
Note that with $\alpha=2s$ one has $\mathcal A_{1,-2s}=c_{1,s}$ and, comparing the two displayed principal-value definitions,
$$
\Delta^{s}u=-(-\Delta)^s u .
\tag{1.3}
$$
We use the following special case of Dyda's formula (Dyda, arXiv:1103.3387v2, Theorem 1 and Lemma 5, formulae (18)–(19); see `sources.md` for the exact quotation): for $|x|<1$,
$$
\Delta^{\alpha/2}u_p(x)
=\mathcal A_{1,-\alpha}B\!\left(-\frac\alpha2,p+1\right)
{}_2F_1\!\left(\frac{\alpha+1}{2},-p+\frac{\alpha}{2};\frac12;x^2\right)
\tag{1.4}
$$
and equivalently
$$
\Delta^{\alpha/2}u_p(x)
=\mathcal A_{1,-\alpha}B\!\left(-\frac\alpha2,p+1\right)
{}_2F_1\!\left(-\frac\alpha2,p+\frac12-\frac\alpha2;\frac12;x^2\right)(1-x^2)^{p-\alpha}.
\tag{1.5}
$$
Here $B$ is Euler's beta function and ${}_2F_1$ is Gauss's hypergeometric function. We shall only need (1.5) at $p=s-\frac12$, $\alpha=2s$, where the second parameter of ${}_2F_1$ vanishes.

### 1.3 Classical analytic facts

We use: the gamma identities
$$
\Gamma\!\left(\tfrac12\right)=\sqrt\pi,\qquad
\Gamma(z)\Gamma(1-z)=\frac{\pi}{\sin(\pi z)},\qquad
\Gamma(-s)=-\frac{\Gamma(1-s)}{s}<0\quad(0<s<1),
\tag{1.6}
$$
the fact that ${}_2F_1(a,0;c;z)=1$, the elementary Fourier scaling
$$
(-\Delta)^s_x f(ax+b)=|a|^{2s}\big[(-\Delta)^s f\big](ax+b)
\quad(a\in\mathbb R\setminus\{0\}),
\tag{1.7}
$$
which follows directly from $\widehat{f(a\cdot+b)}(\xi)=|a|^{-1}e^{ib\xi/a}\widehat f(\xi/a)$, and the density of $C_c^\infty(0,L)$ in $H^s_0(0,L)$ for $0<s<1$.

### 1.4 Archived sharpness family on the half-line

Part VII, Theorems 5–6 of `results/fractional_pde_findings.tex` prove
$$
Q_s(v)\ge C_+(s)\int_0^\infty |v(y)|^2y^{-2s}\,dy\qquad(v\in H^s_0(0,\infty)),
\tag{1.8}
$$
and the explicit family $v_{\eta,\varepsilon}(y)=y^{s-\frac12+\eta}e^{-\varepsilon y}\mathbf 1_{(0,\infty)}$ has
$$
\frac{Q_s(v_{\eta,\varepsilon})}{\int_0^\infty |v_{\eta,\varepsilon}(y)|^2y^{-2s}\,dy}
=\mathcal R_s(\eta)
:=\frac{\Gamma(s+\frac12+\eta)\Gamma(s+\frac12)}{\sqrt\pi\,\Gamma(\eta+\frac12)}
\ \xrightarrow[\eta\downarrow0]{}\ C_+(s).
\tag{1.9}
$$
We use (1.8)–(1.9) only for sharpness of the interval constants.

---

## 2. The exact fractional Laplacian of the interval ground-state profile

### Lemma 1 (pointwise identity on $(-1,1)$)

For every $0<s<1$ and every $|x|<1$,
$$
\boxed{\quad
(-\Delta)^s(1-x^2)_+^{s-\frac12}(x)
=\frac{4^s\Gamma(s+\frac12)^2}{\pi}\,(1-x^2)^{-s-\frac12}.
\quad}\tag{2.1}
$$

**Proof.** Put $\alpha=2s$ and $p=s-\frac12$ in (1.5). Then $\alpha\in(0,2)$, $p>-\frac12>-1$, and
$$
-p+\frac{\alpha}{2}=-\left(s-\frac12\right)+s=\frac12\neq 0,
$$
while the second parameter in (1.5) is
$$
p+\frac12-\frac\alpha2=\left(s-\frac12\right)+\frac12-s=0.
$$
Hence ${}_2F_1(-\frac\alpha2,0;\frac12;x^2)=1$ and (1.5) gives
$$
\Delta^{s}(1-x^2)_+^{s-\frac12}(x)
=\mathcal A_{1,-2s}B\!\left(-s,s+\frac12\right)(1-x^2)^{-s-\frac12}.
$$
Now $\mathcal A_{1,-2s}=c_{1,s}=4^s\Gamma(s+\frac12)/(\sqrt\pi|\Gamma(-s)|)$, and
$$
B\!\left(-s,s+\frac12\right)
=\frac{\Gamma(-s)\Gamma(s+\frac12)}{\Gamma(\frac12)}
=\frac{\Gamma(-s)\Gamma(s+\frac12)}{\sqrt\pi}.
$$
Using $|\Gamma(-s)|=-\Gamma(-s)$ for $0<s<1$,
$$
\mathcal A_{1,-2s}B\!\left(-s,s+\frac12\right)
=-\frac{4^s\Gamma(s+\frac12)^2}{\pi}.
$$
By (1.3), $(-\Delta)^s=-\Delta^s$, which yields (2.1). $\square$

**Remark.** Evaluated at $x=0$, identity (2.1) reduces (after $t=y^2$) to
$$
c_{1,s}\left(\int_0^1\big(1-(1-t)^{s-\frac12}\big)t^{-1-s}\,dt+\frac1s\right)
=4^s\frac{\Gamma(s+\frac12)^2}{\pi},
$$
which also follows by one integration by parts; `verify.py` checks this independently by high-precision quadrature and by the closed Gamma form.

### Lemma 2 (scaling to an arbitrary interval)

For every $L>0$ and $0<x<L$,
$$
\boxed{\quad
(-\Delta)^s H_{s,L}(x)
=C_+(s)L^{2s}\,[x(L-x)]^{-s-\frac12}.
\quad}\tag{2.2}
$$

**Proof.** Set $a=2/L$ and $y=ax-1\in(-1,1)$, so $x=\frac L2(y+1)$ and
$$
1-y^2=1-\left(\frac{2x}{L}-1\right)^2=\frac{4x(L-x)}{L^2}.
\tag{2.3}
$$
Also $H_{s,L}(x)=[x(L-x)]^{s-\frac12}=\left(\frac{L^2}{4}\right)^{s-\frac12}(1-y^2)^{s-\frac12}
=\left(\frac L2\right)^{2s-1}(1-y^2)_+^{s-\frac12}(y)$. By (1.7) and (2.1),
$$
\begin{aligned}
(-\Delta)^s H_{s,L}(x)
&=\left(\frac L2\right)^{2s-1}a^{2s}\,
\frac{4^s\Gamma(s+\frac12)^2}{\pi}(1-y^2)^{-s-\frac12} \\
&=\left(\frac L2\right)^{2s-1}\left(\frac2L\right)^{2s}
\frac{4^s\Gamma(s+\frac12)^2}{\pi}
\left(\frac{4x(L-x)}{L^2}\right)^{-s-\frac12}\\
&=\frac{2}{L}\cdot 4^s\cdot 4^{-s-\frac12}L^{2s+1}\,
\frac{\Gamma(s+\frac12)^2}{\pi}\,[x(L-x)]^{-s-\frac12}\\
&=L^{2s}\frac{\Gamma(s+\frac12)^2}{\pi}\,[x(L-x)]^{-s-\frac12},
\end{aligned}
$$
which is (2.2). $\square$

---

## 3. Ground-state representation and proof of Theorem 1

### Lemma 3 (exact ground-state remainder identity)

Let $u\in C_c^\infty(0,L)$ and put $\varphi:=u/H_{s,L}$ on $(0,L)$ and $\varphi:=0$ outside $(0,L)$. Then all integrals below converge absolutely and
$$
Q_s(u)=C_+(s)\int_0^L W_L(x)|u(x)|^2\,dx
+\frac{c_{1,s}}{2}\iint_{\mathbb R^2}
\frac{H_{s,L}(x)H_{s,L}(y)(\varphi(x)-\varphi(y))^2}{|x-y|^{1+2s}}\,dx\,dy .
\tag{3.1}
$$
In particular,
$$
Q_s(u)\ge C_+(s)\int_0^L W_L(x)|u(x)|^2\,dx
\qquad(u\in C_c^\infty(0,L)),
\tag{3.2}
$$
with equality if and only if $\varphi$ is constant on $(0,L)$.

**Proof.** Write $H:=H_{s,L}$ and extend $\varphi$ by $0$ outside $(0,L)$; then $H\varphi=u$ everywhere on $\mathbb R$. Expanding the square in the double integral defining $Q_s$,
$$
\begin{aligned}
\frac{c_{1,s}}2\iint_{\mathbb R^2}
\frac{(H(x)\varphi(x)-H(y)\varphi(y))^2}{|x-y|^{1+2s}}\,dx\,dy
&=\frac{c_{1,s}}2\iint_{\mathbb R^2}
\frac{H(x)H(y)(\varphi(x)-\varphi(y))^2}{|x-y|^{1+2s}}\,dx\,dy \\
&\quad +\frac{c_{1,s}}2\iint_{\mathbb R^2}
\frac{\varphi(x)^2\big(H(x)^2-H(x)H(y)\big)
+\varphi(y)^2\big(H(y)^2-H(y)H(x)\big)}{|x-y|^{1+2s}}\,dx\,dy .
\end{aligned}
\tag{3.3}
$$
The last double integral is symmetric under exchanging $x$ and $y$, hence equals
$$
c_{1,s}\int_{\mathbb R}\varphi(x)^2H(x)
\left(\int_{\mathbb R}\frac{H(x)-H(y)}{|x-y|^{1+2s}}\,dy\right)dx
=\int_0^L \varphi(x)^2H(x)\,(-\Delta)^sH(x)\,dx .
\tag{3.4}
$$
The use of Fubini and of the principal value is justified as follows. On $\operatorname{supp}u\subset\subset(0,L)$, both $H$ and $\varphi$ are smooth and bounded; $H(y)\sim C y^{s-\frac12}$ as $y\downarrow0$ and $H(y)\sim C(L-y)^{s-\frac12}$ as $y\uparrow L$, with $s-\frac12>-1$, so $\int_0^L H(y)\,dy<\infty$. For the first term in (3.3), near $y=x$ the integrand is controlled by $(\varphi(x)-\varphi(y))^2/|x-y|^{1+2s}=O(|x-y|^{1-2s})$, which is integrable because $s<1$. The last double integral in (3.3) consists of two pieces which are equal after exchanging $x$ and $y$; hence it equals
$$
c_{1,s}\iint_{\mathbb R^2}\varphi(x)^2H(x)\frac{H(x)-H(y)}{|x-y|^{1+2s}}\,dx\,dy .
$$
For fixed $x\in\operatorname{supp}u$, the $y$-integral is taken in the symmetric principal-value sense. Near $y=x$, $H(x)-H(y)=-H'(x)(y-x)+O((y-x)^2)$; the linear term is odd in $y-x$ and cancels in the symmetric principal value, while the quadratic remainder divided by $|x-y|^{1+2s}$ is $O(|x-y|^{1-2s})$, which is absolutely integrable near $y=x$ because $s<1$. Far from $y=x$, $|x-y|^{-1-2s}$ is bounded on compact subsets and $H(y)$ is integrable near the endpoints of $(0,L)$ and zero outside $(0,L)$. Therefore the inner principal value is precisely $(-\Delta)^sH(x)$ as defined in §1.1, and (3.4) follows. Finally, by (2.2),
$$
H(x)\,(-\Delta)^sH(x)
=C_+(s)L^{2s}[x(L-x)]^{s-\frac12}[x(L-x)]^{-s-\frac12}
=C_+(s)L^{2s}[x(L-x)]^{-2s}=C_+(s)W_L(x),
$$
and $\varphi^2H^2=u^2$. Substituting this into (3.4) and then into (3.3) gives (3.1). The equality condition is immediate because $H(x)H(y)|x-y|^{-1-2s}>0$ a.e. on $(0,L)^2$: the double integral in (3.1) vanishes iff $\varphi$ is constant on $(0,L)$. $\square$

### Lemma 4 (the formal ground state is not admissible)

The function $H_{s,L}$ does not belong to $H^s(\mathbb R)$.

**Proof.** Since $H_{s,L}=0$ outside $(0,L)$,
$$
Q_s(H_{s,L})
\ge \frac{c_{1,s}}2\int_0^\delta\int_{-\infty}^0
\frac{H_{s,L}(x)^2}{(x-y)^{1+2s}}\,dy\,dx
=\frac{c_{1,s}}{4s}\int_0^\delta \frac{H_{s,L}(x)^2}{x^{2s}}\,dx .
$$
On $(0,\delta)$ with $\delta<L/2$, $H_{s,L}(x)^2=[x(L-x)]^{2s-1}=x^{2s-1}(L-x)^{2s-1}\ge C_{\delta}x^{2s-1}$, so the last integral is at least a positive multiple of
$$
\int_0^\delta x^{2s-1}x^{-2s}\,dx=\int_0^\delta\frac{dx}{x}=+\infty .
$$
Hence $Q_s(H_{s,L})=\infty$ and $H_{s,L}\notin H^s(\mathbb R)$. $\square$

### Proof of Theorem 1

**Step 1: inequality (T1) on $C_c^\infty(0,L)$.** This is (3.2).

**Step 2: extension to $H^s_0(0,L)$.** Let $u\in H^s_0(0,L)$ and choose $u_n\in C_c^\infty(0,L)$ with $u_n\to u$ in $H^s(\mathbb R)$. By (3.2) applied to $u_n-u_m$,
$$
C_+(s)\int_0^L W_L(x)|u_n(x)-u_m(x)|^2\,dx
\le Q_s(u_n-u_m)\longrightarrow0 .
$$
Thus $(u_n)$ is Cauchy in $L^2((0,L),W_Ldx)$; its limit is $u$ a.e. (because a subsequence converges a.e. and $u_n\to u$ in $L^2(0,L)$). Passing to the limit in (3.2) for $u_n$ gives (T1) for $u$.

**Step 3: inequality (T2).** For $0<x<L$ one has
$$
W_L(x)=L^{2s}[x(L-x)]^{-2s}\ge \delta_L(x)^{-2s}.
\tag{3.5}
$$
Indeed, if $0<x\le L/2$ then $\delta_L(x)=x$ and
$$
\frac{L}{x(L-x)}\ge\frac1x
\iff L\ge L-x,
$$
which is true (strictly for $x>0$); the case $L/2\le x<L$ is symmetric. Multiplying (3.5) by $|u(x)|^2$, integrating and using (T1) yields (T2). Note that (3.5) is strict at every $x\in(0,L)$.

**Step 4: strictness and non-attainment.**

* For $u\in C_c^\infty(0,L)$ nonzero, $\varphi=u/H_{s,L}$ is continuous on $(0,L)$, vanishes near the endpoints, and is not constant (otherwise $u=cH_{s,L}$ would not vanish near the endpoints, since $H_{s,L}>0$ on $(0,L)$). Hence the double integral in (3.1) is strictly positive, so (T1) is strict. If equality held in (T1), the same double integral would vanish, forcing $\varphi$ constant, i.e. $u=cH_{s,L}$; by Lemma 4 this is impossible for $u\in H^s_0(0,L)$ and $c\ne0$. Thus the constant in (T1) is not attained on $C_c^\infty(0,L)$.
* If $u\in H^s_0(0,L)$ is nonzero, then $|u|^2>0$ on a set of positive measure in $(0,L)$. Combining (T1) and the strict inequality (3.5),
  $$
  Q_s(u)\ge C_+(s)\int_0^L W_L|u|^2\,dx
  >C_+(s)\int_0^L \delta_L^{-2s}|u|^2\,dx .
  $$
  Thus (T2) is strict for every nonzero $u\in H^s_0(0,L)$; in particular its constant is not attained.

**Step 5: sharpness.** Let $\Phi\in C_c^\infty(0,L)$ be nonzero and, for $\lambda>0$ large enough that $\operatorname{supp}\Phi\subset(0,L)$ and $\lambda>2/L$, set
$$
u_\lambda(x):=\Phi(\lambda x).
\tag{3.6}
$$
Then $u_\lambda\in C_c^\infty(0,L)$ (its support lies in $(0,L/\lambda)\subset(0,L)$) and, by (1.7) and the change of variables $y=\lambda x$,
$$
Q_s(u_\lambda)=\lambda^{2s-1}Q_s(\Phi).
\tag{3.7}
$$
For the $\delta_L$ denominator, $\operatorname{supp}u_\lambda\subset(0,L/\lambda)\subset(0,L/2)$, so $\delta_L(x)=x$ on $\operatorname{supp}u_\lambda$. Hence
$$
\begin{aligned}
\int_0^L\delta_L(x)^{-2s}|u_\lambda(x)|^2\,dx
&=\frac1\lambda\int_0^{L\lambda}\delta_L(y/\lambda)^{-2s}\Phi(y)^2\,dy
=\frac1\lambda\int_0^L\left(\frac{y}{\lambda}\right)^{-2s}\Phi(y)^2\,dy \\
&=\lambda^{2s-1}\int_0^L\Phi(y)^2y^{-2s}\,dy ,
\end{aligned}
\tag{3.8}
$$
where the second equality uses $\operatorname{supp}\Phi\subset(0,L)$ and $\lambda>2$. Dividing (3.7) by (3.8),
$$
\frac{Q_s(u_\lambda)}{\int_0^L\delta_L(x)^{-2s}|u_\lambda(x)|^2\,dx}
=\frac{Q_s(\Phi)}{\int_0^L\Phi(y)^2y^{-2s}\,dy},
\tag{3.9}
$$
independent of $\lambda$ for all large $\lambda$.

For the $W_L$ denominator, substituting $y=\lambda x$ gives, for $\lambda>2$,
$$
\begin{aligned}
\int_0^L W_L(x)|u_\lambda(x)|^2\,dx
&=\frac1\lambda\int_0^{L\lambda}L^{2s}
\left[\frac{y}{\lambda}\left(L-\frac{y}{\lambda}\right)\right]^{-2s}\Phi(y)^2\,dy \\
&=L^{2s}\lambda^{4s-1}\int_0^L\frac{\Phi(y)^2}{y^{2s}(\lambda L-y)^{2s}}\,dy .
\end{aligned}
$$
Since $(\lambda L-y)^{-2s}\sim(\lambda L)^{-2s}=\lambda^{-2s}L^{-2s}$ uniformly on $\operatorname{supp}\Phi$,
$$
\int_0^L W_L(x)|u_\lambda(x)|^2\,dx
\sim L^{2s}\lambda^{4s-1}\lambda^{-2s}L^{-2s}\int_0^L\Phi(y)^2y^{-2s}\,dy
=\lambda^{2s-1}\int_0^L\Phi(y)^2y^{-2s}\,dy .
\tag{3.10}
$$
Combining (3.7) and (3.10),
$$
\lim_{\lambda\to\infty}
\frac{Q_s(u_\lambda)}{\int_0^L W_L(x)|u_\lambda(x)|^2\,dx}
=\frac{Q_s(\Phi)}{\int_0^L\Phi(y)^2y^{-2s}\,dy}.
\tag{3.11}
$$
Finally, by the archived half-space inequality (1.8), the infimum of the right-hand side of (3.11) over nonzero $\Phi\in C_c^\infty(0,L)$ equals $C_+(s)$. Indeed, (1.8) gives the lower bound $C_+(s)$ for every such $\Phi$ (extended by $0$ to $(0,\infty)$). Conversely, $C_c^\infty(0,\infty)$ is dense in $H^s_0(0,\infty)$ and (1.8) controls $\int_0^\infty |v|^2y^{-2s}dy$ by $C_+(s)^{-1}Q_s(v)$; hence, given $\varepsilon>0$, the sharpness family (1.9) (or any near-extremiser) can be approximated by a function in $C_c^\infty(0,R)$ for some $R$, and, for any $M>R/L$, the rescaled function $\Phi(y)=v(y/M)$ has support in $(0,R/M)\subset(0,L)$ and the same quotient (both $Q_s$ and $\int|\cdot|^2y^{-2s}dy$ acquire the common factor $M^{1-2s}$). Thus the infimum is at most $C_+(s)+\varepsilon$ for every $\varepsilon>0$. Therefore (3.9) and (3.11) yield (T3) for both weights. $\square$

### Proof of Corollary 2

Apply (T1)–(T2) with $L=2$ and the change of variables $x=y+1\in(-1,1)$. Then $x(2-x)=1-y^2$ and $\delta_2(y+1)=\min(1+y,1-y)=1-|y|$. Since $W_2(y+1)=2^{2s}(1-y^2)^{-2s}$, (T1) gives the first inequality of (C1) and (T2) gives the second. Sharpness follows from (T3). At $s=\frac12$, $2^{2s}C_+(s)=\frac2\pi$ and $C_+(s)=\frac1\pi$, recovering Theorem 1 of `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m1/report.md`. $\square$

---

## 4. Endpoint and consistency discussion

1. **$s\to\frac12$.** $C_+(s)\to\frac1\pi$ and $2^{2s}C_+(s)\to\frac2\pi$; the weights become $(1-x^2)^{-1}$ and $(1-|x|)^{-1}$, so Corollary 2 recovers exactly the archived critical-order result.
2. **$s\to1^-$.** $C_+(s)\to\Gamma(\frac32)^2/\pi=\frac14$, and $Q_s(u)\to\int_{\mathbb R}|u'|^2\,dx$ for $u\in H^1_0(0,L)$; (T2) tends to the classical Hardy inequality $\int_0^L|u'|^2\,dx\ge\frac14\int_0^L|u|^2/\delta_L^2\,dx$, sharp. The strong weight tends to $L^2/[x(L-x)]^2$ with constant $\frac14$. This is a non-trivial consistency check because the proof uses the restricted fractional operator throughout.
3. **$s\to0^+$.** $C_+(s)\to\Gamma(\frac12)^2/\pi=1$, $\delta_L^{-2s}\to1$ and $Q_s(u)\to\|u\|_{L^2(\mathbb R)}^2=\|u\|_{L^2(0,L)}^2$; the inequality tends to the identity $\|u\|_2^2\ge\|u\|_2^2$. Thus the endpoint $s=0$ is not attained but is approached continuously.
4. **Dependence on $L$.** In (T2) both the numerator $Q_s(u)$ and the denominator $\int|u|^2\delta_L^{-2s}dx$ scale as $L^{1-2s}$ under $u(x)\mapsto u(x/L)$, so the sharp constant must be independent of $L$; this is exactly what Theorem 1 gives. In (T1) the weight $W_L=L^{2s}[x(L-x)]^{-2s}$ also scales as $L^{-2s}$, hence the factor $L^{2s}$ in the constant.
5. **Positivity.** $C_+(s)=\Gamma(s+\frac12)^2/\pi>0$ for every $s\in(0,1)$; no degeneracy occurs in the interior of the range.

---

## 5. Scope, limitations, and what is not claimed

* **Proved.** Lemmas 1–4, Theorem 1, its exact remainder identity (T4), sharpness (T3), strictness/non-attainment statements, and Corollary 2 for every $0<s<1$ and $L>0$.
* **Operator.** Only the restricted (integral, Fourier-multiplier) fractional Laplacian $(-\Delta)^s$ with zero exterior data is treated. The spectral Dirichlet fractional Laplacian on an interval has a different quadratic form and is not considered here; its sharp interval Hardy constant is not claimed.
* **Dimension and geometry.** Only one-dimensional bounded intervals are treated. Higher-dimensional balls, general bounded domains, exterior domains, or sets with more than two boundary points are not addressed.
* **Weights and order.** Only the two weights $(x(L-x))^{-2s}$ and $\delta_L^{-2s}$ are treated, for $0<s<1$. The endpoint $s=0$, the limit $s=1$ (stated only as a consistency remark), the range $s\ge1$, higher-order operators, logarithmic weights, magnetic fields or variable coefficients are not treated.
* **Attainment.** We prove non-attainment of the constant in (T2) on $H^s_0(0,L)$ and non-attainment of the constant in (T1) on $C_c^\infty(0,L)$. We do not determine whether the infimum of (T1) over the full space $H^s_0(0,L)$ could be attained by some nonsmooth function; the formal ground state $H_{s,L}$ is not in $H^s(\mathbb R)$ (Lemma 4).
* **Literature.** The pointwise identity (2.1) is a classical special case of Dyda's formula for the fractional Laplacian of $(1-|x|^2)_+^p$; the use of that formula is acknowledged and quoted exactly in `sources.md`. No literature-priority claim is made for any statement in this report. The new content relative to the project archive is the interval theorem (T1)–(T4) for all $s\in(0,1)$, which settles the archived open point left after the $s=\frac12$ report.
* **No other claims.** Nothing is claimed about evolution equations, nonlinear problems, boundary-layer asymptotics, or any unsolved conjecture.
