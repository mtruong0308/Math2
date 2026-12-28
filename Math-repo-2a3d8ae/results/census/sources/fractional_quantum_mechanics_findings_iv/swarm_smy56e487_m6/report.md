# Sharp exterior decay of the free fractional Klein--Gordon cosine kernel at order $\alpha=1$ in dimensions $d\ge2$

**Member:** m6, swarm `smy56e487`, direction `d4`.
**Status:** one self-contained analytic theorem with explicit constants, a complete proof, and a deterministic numerical verification (`verify.py`, saved output in `verification_output.txt`). No literature-priority claim is made.

---

## 0. Main result

Let $d\ge2$. Consider the free space-fractional Klein--Gordon equation of Part IV of the archived volume,
$$
c^{-2}\partial_t^2\psi+\kappa_*^{\,2-\alpha}(-\Delta)^{\alpha/2}\psi+\mu^2\psi=0,
\qquad 0<\alpha\le2,
$$
with Fourier dispersion
$$
\omega_\alpha(p)=c\sqrt{\kappa_*^{\,2-\alpha}|p|^\alpha+\mu^2}.
$$
Its distributional cosine kernel is
$$
K_{\alpha,t}^{(d)}(x)
 :=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{ip\cdot x}\cos\!\bigl(t\,\omega_\alpha(p)\bigr)\,dp ,
\tag{0.1}
$$
understood as an oscillatory/Abel-regularized integral (equivalently, the inverse Fourier transform in $\mathcal S'(\mathbb R^d)$).

Put
$$
\eta:=\frac{\mu}{\kappa_*}>0,\qquad
\sigma:=\frac{v}{c}>0,\qquad
\tau:=tc\kappa_*>0,\qquad x=t v n,\quad n\in S^{d-1}.
\tag{0.2}
$$
At $\alpha=1$ we have
$$
\frac{\omega_1(p)}{c\kappa_*}=\sqrt{|q|+\eta^2}\qquad(p=\kappa_*q),
$$
and the kernel reduces, by $p=\kappa_*q$, to
$$
K_{1,t}^{(d)}(t v n)=\kappa_*^{\,d}\,
F_{1,\eta,\sigma}^{(d)}(\tau;n),
\tag{0.3}
$$
where
$$
F_{1,\eta,\sigma}^{(d)}(\tau;n)
 :=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{i\tau\sigma\,n\cdot q}\cos\!\bigl(\tau\sqrt{|q|+\eta^2}\bigr)\,dq .
\tag{0.4}
$$
Since the symbol is radial, $F_{1,\eta,\sigma}^{(d)}$ is independent of $n\in S^{d-1}$.

For $\alpha=1$, the radial group-speed symbol of Part IV is
$$
\beta_1(r)=\frac{1}{2\sqrt{r+\eta^2}},\qquad
B_1(\eta):=\sup_{r\ge0}\beta_1(r)=\frac1{2\eta}.
\tag{0.5}
$$
We work in the subluminal exterior regime $\sigma>B_1(\eta)=1/(2\eta)$. In particular, when $\eta\ge\tfrac12$ (the physical subluminal domain $B_1(\eta)\le1$), every exterior ray $v>c$ satisfies $\sigma=v/c>1\ge B_1(\eta)$.

### Theorem 0.1 (sharp exterior asymptotics at $\alpha=1$, $d\ge2$)

Let $d\ge2$, $\eta>0$, and $\sigma>\frac1{2\eta}$. Set
$$
a:=\frac1{2\eta},\qquad D:=\sigma^2-a^2>0,\qquad s:=\frac{d+1}{2},
\tag{0.6}
$$
and define
$$
A_d(\eta,\sigma)
 :=\frac{\Gamma(s)}{2\eta\,\pi^{s}}\;D^{-s}
 =\frac{\Gamma(d)}{(4\pi)^{d/2}\,\eta\,\Gamma(d/2)}\;D^{-s}>0,
\tag{0.7}
$$
and
$$
B_d(\eta,\sigma)
 :=A_d(\eta,\sigma)\,
 \frac{(d+1)\bigl(3\sigma^2+d/(4\eta^2)\bigr)}
 {8\eta^3 D^2}.
\tag{0.8}
$$
Then, as $\tau\to\infty$,
$$
F_{1,\eta,\sigma}^{(d)}(\tau;n)
 =
 A_d(\eta,\sigma)\,
 \frac{\sin(\eta\tau)}{\tau^{d}}
 +
 B_d(\eta,\sigma)\,
 \frac{\cos(\eta\tau)}{\tau^{d+1}}
 +
 O\!\left(\tau^{-(d+2)}\right).
\tag{0.9}
$$
The constant in the $O$-term depends only on $d,\eta,\sigma$ (and not on $n$).

### Corollary 0.2 (sharp limsup/liminf)

Under the hypotheses of Theorem 0.1,
$$
\limsup_{\tau\to\infty}\tau^d\bigl|F_{1,\eta,\sigma}^{(d)}(\tau;n)\bigr|
 =A_d(\eta,\sigma)>0,
\qquad
\liminf_{\tau\to\infty}\tau^d\bigl|F_{1,\eta,\sigma}^{(d)}(\tau;n)\bigr|
 =0.
\tag{0.10}
$$
Thus the exterior tail at $\alpha=1$ is precisely of power order $\tau^{-d}$ and oscillates at the mass frequency $\eta\tau=\mu ct$; it is not exponential.

### Corollary 0.3 (physical variables)

Under the hypotheses of Theorem 0.1, for $x=t v n$ and $t\to\infty$,
$$
K_{1,t}^{(d)}(t v n)
 =
 (ct)^{-d}A_d\!\left(\frac{\mu}{\kappa_*},\frac vc\right)\sin(\mu c t)
 +
 \frac{1}{\kappa_*(ct)^{d+1}}
 B_d\!\left(\frac{\mu}{\kappa_*},\frac vc\right)\cos(\mu c t)
 +
 O\!\left(t^{-(d+2)}\right).
\tag{0.11}
$$
When $\eta=\mu/\kappa_*\ge\tfrac12$ and $v>c$, all hypotheses hold, so (0.11) settles every physical subluminal exterior ray at the endpoint $\alpha=1$ in dimensions $d\ge2$.

**Relation to the archived work.** Archived report `smy530777/m6` treats $d=1$ for $1\le\alpha<2$ (including the $\alpha=1$ endpoint and the leading coefficient (0.7) in $d=1$); archived report `smy54xc8w/m5` treats $d\ge2$ for $1<\alpha<2$ and explicitly excludes the endpoint $\alpha=1$ in its Scope section. The case $d\ge2$, $\alpha=1$ was therefore open. The present report settles exactly that endpoint; it does not reprove the archived ranges.

---

## 1. Proof

### 1.1 Distributional Fourier transforms of the Poisson model

We use the convention of (0.4). For $a>0$ and $x\in\mathbb R^d$, the classical Poisson kernel formula is
$$
\int_{\mathbb R^d}e^{-a|q|}e^{ix\cdot q}\,dq
 =\frac{(2\pi)^d\,\pi^{-(d+1)/2}\Gamma\!\bigl(\frac{d+1}{2}\bigr)\,
 a}{(a^2+|x|^2)^{(d+1)/2}} .
\tag{1.1}
$$
Equivalently, with
$$
C_d:=\pi^{-(d+1)/2}\Gamma\!\bigl(\tfrac{d+1}{2}\bigr),\qquad s:=\frac{d+1}{2},
\tag{1.2}
$$
we have
$$
P_d(x;a):=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot q}e^{-a|q|}\,dq
 =C_d\,\frac{a}{(a^2+|x|^2)^s}.
\tag{1.3}
$$

#### Lemma 1.1 (analytic continuation to imaginary mass)

For real $b$ with $|b|<|x|$,
$$
P_d(x;b):=\frac1{(2\pi)^d}\int_{\mathbb R^d}e^{ix\cdot q}e^{ib|q|}\,dq
 =C_d\,\frac{-ib}{(|x|^2-b^2)^s}
\tag{1.4}
$$
in the distributional sense; outside the sphere $|x|=|b|$ the right-hand side is a smooth function and equals the distributional Fourier transform pointwise.

More generally, for every integer $m\ge0$,
$$
\frac1{(2\pi)^d}\int_{\mathbb R^d}|q|^m e^{ib|q|}e^{ix\cdot q}\,dq
 =i^{-m}\,\partial_b^m P_d(x;b),
\qquad |x|>|b|.
\tag{1.5}
$$
In particular, for $m=2$,
$$
\frac1{(2\pi)^d}\int_{\mathbb R^d}|q|^2e^{ib|q|}e^{ix\cdot q}\,dq
 =-\partial_b^2 P_d(x;b)
 =i\,C_d\,\frac{2s\,b\,\bigl(3|x|^2+(2s-1)b^2\bigr)}
 {(|x|^2-b^2)^{s+2}} .
\tag{1.6}
$$

#### Proof

For $a>0$, formula (1.3) is the classical Fourier transform of the Poisson kernel $e^{-a|q|}$ (obtained by radial integration in $d$ dimensions; it is the $d$-dimensional Cauchy/Poisson kernel). Both sides are holomorphic in $a$ in the right half-plane $\Re a>0$, and for fixed $x\ne0$ the right-hand side extends holomorphically to $a$ near $-ib$ whenever $|b|<|x|$ (the only singularities in $a$ are at $a=\pm i|x|$). On the other hand, as $\varepsilon\downarrow0$,
$$
e^{-(\varepsilon-ib)|q|}=e^{-\varepsilon|q|}e^{ib|q|}
 \longrightarrow e^{ib|q|}
 \quad\text{in }\mathcal S'(\mathbb R^d),
$$
by dominated convergence against Schwartz test functions. Passing to the Fourier transform in $\mathcal S'$, and identifying the limit on the open set $\{|x|>|b|\}$ where the limiting function is smooth, gives (1.4). Finally (1.5) follows by differentiating $P_d(x;b)=\frac1{(2\pi)^d}\int e^{ix\cdot q}e^{ib|q|}dq$ with respect to $b$:
$\partial_b^m P_d=i^m\frac1{(2\pi)^d}\int |q|^m e^{ib|q|}e^{ix\cdot q}dq$.
Formula (1.6) is a direct differentiation:
write $P_d=C_d(-ib)D^{-s}$ with $D=|x|^2-b^2$; then
$$
\partial_b^2P_d
 =-iC_d\,\frac{2s\,b\,\bigl(3|x|^2+(2s-1)b^2\bigr)}{D^{s+2}},
\tag{1.7}
$$
and $- \partial_b^2 P_d$ is (1.6). $\square$

---

### 1.2 Non-stationary exterior

Let
$$
h(r):=\sqrt{\eta^2+r}-\eta\qquad(r\ge0),
\tag{1.8}
$$
so that $h'(r)=\frac{1}{2\sqrt{\eta^2+r}}\le a=\frac1{2\eta}$, and all derivatives $h^{(j)}$, $j\ge2$, decay as $r\to\infty$. For
$$
\Phi(q):=\sigma\,n\cdot q+h(|q|),\qquad q\ne0,
$$
we have
$$
\bigl|\nabla\Phi(q)\bigr|
 =\left|\sigma n+\frac{q}{2|q|\sqrt{\eta^2+|q|}}\right|
 \ge \sigma-\frac1{2\eta}=\sigma-a=:\delta>0.
\tag{1.9}
$$

#### Lemma 1.2 (rapid decay away from the origin)

Let $\chi\in C_c^\infty(\mathbb R^d)$ be radial, equal to $1$ near $0$ and supported in a small ball. For every polynomial $P$ and every integer $N\ge1$,
$$
\int_{\mathbb R^d}(1-\chi(q))\,P(q)\,
 e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq
 =O_N(\tau^{-N}),\qquad \tau\to\infty ,
\tag{1.10}
$$
where the integral is defined by Abel or distributional regularization. The same statement holds with $h(|q|)$ replaced by $a|q|$.

#### Proof

On any compact annulus separated from $0$, $\Phi$ is $C^\infty$ and $|\nabla\Phi|\ge\delta$ by (1.9). Repeated integration by parts with the operator
$$
L:=\frac{1}{i\tau}\,\frac{\nabla\Phi}{|\nabla\Phi|^2}\cdot\nabla
\tag{1.11}
$$
gives $O(\tau^{-N})$ with constants uniform on compact sets; derivatives of $P$ are polynomials and cause no difficulty. At infinity, $h'(r)=\frac{1}{2\sqrt{\eta^2+r}}=O(r^{-1/2})$ and $h^{(j)}(r)=O(r^{1/2-j})$ decay. Cover the exterior by dyadic annuli $2^k\le|q|\le2^{k+1}$ ($k\ge0$). On each annulus, apply (1.11) enough times that the resulting bound is summable in $k$; the polynomial factor $P(q)$ is controlled by choosing the number of integrations larger than its degree plus $d$. Taking first the Abel limit $e^{-\varepsilon|q|^2}$ and then $\varepsilon\downarrow0$ gives (1.10). The proof for phase $a|q|$ is identical (there $h'=a$ and all higher derivatives vanish). $\square$

---

### 1.3 Resummed conormal expansion

We now expand the localized integral. Since the order $\alpha=1$ is degenerate for a term-by-term expansion in ordinary powers of $|q|$ (all orders of the linear term $a|q|$ contribute at the same $\tau^{-d}$ order), we first factor the exactly solvable linear phase $e^{i\tau a|q|}$ and use the Poisson transform (1.4) to resum it.

Choose $\chi\in C_c^\infty(\mathbb R^d)$ radial, $0\le\chi\le1$, equal to $1$ for $|q|\le\rho_0$ and $0$ for $|q|\ge\rho$, where $0<\rho<\eta^2$ is fixed. Since
$$
\sqrt{\eta^2+r}=\eta+\frac{r}{2\eta}-\frac{r^2}{8\eta^3}
 +\frac{r^3}{16\eta^5}+O(r^4)
\qquad(r\to0),
\tag{1.12}
$$
we can write on $\operatorname{supp}\chi$
$$
h(r)=a r+g(r),\qquad
g(r)=-c_2r^2+c_3r^3+O(r^4),
\quad
c_2:=\frac{1}{8\eta^3},\quad c_3:=\frac{1}{16\eta^5}.
\tag{1.13}
$$
The expansion is uniform on the support of $\chi$.

#### Lemma 1.3A (conormal moment bound for a Lipschitz radial phase)

Let $d\ge1$, $a>0$, $\sigma>a$, and let $\psi\in C^\infty([0,\rho])$ satisfy
$0\le\psi'(r)\le a$ (right derivative at $0$). Let $A(r)=r^m B(r)$ with $m\in\mathbb N_0$ and $B\in C^\infty([0,\rho])$. Then, with $\chi$ supported in $|q|\le\rho$ and equal to $1$ near $0$,
$$
\frac1{(2\pi)^d}\int_{\mathbb R^d}\chi(q)A(|q|)
 e^{i\tau(\sigma n\cdot q+\psi(|q|))}\,dq
 =O\!\left(\tau^{-d-m}\right),\qquad \tau\to\infty.
\tag{1.14a}
$$

#### Proof

Set $q=y/\tau$:
$$
\frac1{(2\pi)^d}\int\chi(y/\tau)A(|y|/\tau)
 e^{i(\sigma n\cdot y+\tau\psi(|y|/\tau))}\,\frac{dy}{\tau^d}
=\frac{\tau^{-d-m}}{(2\pi)^d}
 \int\chi(y/\tau)|y|^mB(|y|/\tau)\,
 e^{i\Theta_\tau(y)}\,dy ,
$$
where $\Theta_\tau(y)=\sigma n\cdot y+\tau\psi(|y|/\tau)$. For $y\ne0$,
$\nabla_y\Theta_\tau(y)=\sigma n+\psi'(|y|/\tau)\,n_y$ with $n_y=y/|y|$, so
$|\nabla_y\Theta_\tau(y)|\ge\sigma-\psi'(|y|/\tau)\ge\sigma-a=\delta>0$.
The integral over $|y|\le1$ is bounded by a constant (absolute convergence).
On each dyadic annulus $2^k\le|y|\le2^{k+1}$, $1\le k\le \log_2(\rho\tau)+1$,
scale $y=2^k z$. The phase has the large factor $2^k$ in front of a smooth unit-frequency phase whose gradient is bounded below by $\delta$ and whose derivatives are bounded uniformly in $\tau$ (because $\psi$ is smooth on $[0,\rho]$ and the arguments $2^k|z|/\tau\le2\rho$). Repeated integration by parts on the annulus gives the bound $2^{k(d+m-N)}$ for every fixed $N$ (derivatives of the amplitude $|z|^mB(2^k|z|/\tau)\chi(\cdot)$ are uniformly bounded). Choosing $N>d+m+1$ makes the geometric sum over $k$ converge to a constant independent of $\tau$. This proves (1.14a). $\square$

#### Lemma 1.3 (resummed conormal expansion)

Let $d\ge1$, $\eta>0$, $a=1/(2\eta)$, $\sigma>a$, $n\in S^{d-1}$. With $\chi$ as above,
$$
\frac1{(2\pi)^d}\int_{\mathbb R^d}\chi(q)\,
 e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq
 =
 \tau^{-d}P_d(\sigma n;a)
 +\tau^{-d-1}B_d(\eta,\sigma)
 +O\!\left(\tau^{-d-2}\right),
\tag{1.14}
$$
where $P_d$ is (1.4) and
$$
B_d(\eta,\sigma)
 :=c_2\,C_d\,2s\,a\,\bigl(3\sigma^2+(2s-1)a^2\bigr)(\sigma^2-a^2)^{-s-2}\in\mathbb R .
\tag{1.15}
$$

#### Proof

Write
$$
e^{i\tau(\sigma n\cdot q+h(|q|))}
 =e^{i\tau(\sigma n\cdot q+a|q|)}e^{i\tau g(|q|)}.
$$
On $\operatorname{supp}\chi$, $|g(r)|\le C r^2$. Taylor's formula with integral remainder for the exponential gives
$$
e^{i\tau g(r)}
 =1+i\tau g(r)-\frac{\tau^2g(r)^2}{2}
 +\frac{(i\tau)^3}{2}\,g(r)^3\int_0^1(1-s)^2e^{is\tau g(r)}\,ds .
\tag{1.16}
$$
Insert $g(r)=-c_2r^2+\widetilde g(r)$ with $\widetilde g(r)=c_3r^3+O(r^4)=O(r^3)$:
$$
e^{i\tau g(r)}=1-i\tau c_2r^2+i\tau\widetilde g(r)-\frac{\tau^2g(r)^2}{2}
 +\frac{(i\tau)^3}{2}\,g(r)^3\int_0^1(1-s)^2e^{is\tau g(r)}\,ds .
\tag{1.17}
$$
We apply Lemma 1.3A to the last three terms, with the phase $\psi_s(r):=a r+s g(r)=(1-s)a r+s h(r)$ in the last term. For $0\le s\le1$,
$$
0\le\psi_s'(r)=(1-s)a+s h'(r)\le a,
$$
since $0<h'(r)\le a$; and $\psi_s$ is smooth on $[0,\rho]$ because $\rho<\eta^2$. The amplitudes are respectively
$$
i\tau\widetilde g(r)=O(\tau r^3),\qquad
-\frac{\tau^2}{2}g(r)^2=O(\tau^2r^4),\qquad
\frac{(i\tau)^3}{2}g(r)^3=O(\tau^3r^6).
$$
Lemma 1.3A therefore gives the bounds
$$
O(\tau\cdot\tau^{-d-3})=O(\tau^{-d-2}),\qquad
O(\tau^2\cdot\tau^{-d-4})=O(\tau^{-d-2}),\qquad
O(\tau^3\cdot\tau^{-d-6})=O(\tau^{-d-3}),
$$
respectively. It remains to treat the first two terms in (1.17).

The first term gives
$$
\frac1{(2\pi)^d}\int_{\mathbb R^d}\chi(q)e^{i\tau(\sigma n\cdot q+a|q|)}\,dq
 =\tau^{-d}P_d(\sigma n;a)+O_N(\tau^{-N})
\tag{1.18}
$$
by scaling $x\mapsto\tau x$, $b\mapsto\tau a$ in (1.4) and using Lemma 1.2 to remove the cutoff (with $h=a|\cdot|$).

The second term gives, using (1.5) with $m=2$ and $b=\tau a$,
$$
\begin{aligned}
-\frac{i\tau c_2}{(2\pi)^d}\int_{\mathbb R^d}\chi(q)|q|^2
 e^{i\tau(\sigma n\cdot q+a|q|)}\,dq
 &=-\frac{i\tau c_2}{(2\pi)^d}\int_{\mathbb R^d}|q|^2
 e^{i\tau\sigma n\cdot q+i(\tau a)|q|}\,dq+O_N(\tau^{-N}) \\
 &=i\tau c_2\,\partial_b^2P_d(\tau\sigma n;b)\big|_{b=\tau a}
  +O_N(\tau^{-N}).
\end{aligned}
\tag{1.19}
$$
Now use homogeneity:
$$
P_d(\tau\sigma n;\tau a)=\tau^{-d}P_d(\sigma n;a),
\qquad
\partial_b^2P_d(\tau\sigma n;\tau a)
 =\tau^{-d-2}\partial_b^2P_d(\sigma n;a).
\tag{1.20}
$$
Inserting (1.7) with $|x|=\sigma$, $b=a$ and $2s-1=d$, the real number in (1.19) equals
$$
\tau^{-d-1}\,
 c_2 C_d\,2s\,a\bigl(3\sigma^2+d a^2\bigr)(\sigma^2-a^2)^{-s-2}
 =\tau^{-d-1}B_d(\eta,\sigma).
\tag{1.21}
$$
Combining the estimates above with (1.18)--(1.21) proves (1.14). $\square$

---

### 1.4 Completion of the proof of Theorem 0.1

Split the Fourier integral (0.4) with the cutoff $\chi$:
$$
F_{1,\eta,\sigma}^{(d)}(\tau;n)
 =\operatorname{Re}\!\left[
 e^{i\tau\eta}\bigl(I_\chi(\tau)+I_{\rm ext}(\tau)\bigr)
 \right],
\tag{1.22}
$$
where
$$
I_\chi(\tau):=\frac1{(2\pi)^d}\int_{\mathbb R^d}\chi(q)
 e^{i\tau(\sigma n\cdot q+h(|q|))}\,dq,
\qquad I_{\rm ext}(\tau):=I_\chi\text{ with }\chi\text{ replaced by }1-\chi .
$$
Lemma 1.2 gives $I_{\rm ext}(\tau)=O_N(\tau^{-N})$ for every $N$, hence it is absorbed into $O(\tau^{-d-2})$. Lemma 1.3 gives
$$
I_\chi(\tau)=\tau^{-d}P_d(\sigma n;a)+\tau^{-d-1}B_d+O(\tau^{-d-2}).
\tag{1.23}
$$
By (1.4),
$$
P_d(\sigma n;a)=C_d\,\frac{-ia}{(\sigma^2-a^2)^s},
\qquad
\operatorname{Re}\bigl(e^{i\tau\eta}P_d(\sigma n;a)\bigr)
 =C_d\,a\,D^{-s}\sin(\eta\tau)
 =A_d\sin(\eta\tau).
\tag{1.24}
$$
Indeed $\operatorname{Re}(-i e^{i\theta})=\sin\theta$, and
$C_d aD^{-s}=\frac{\Gamma(s)}{\pi^s}\frac1{2\eta}D^{-s}=A_d$. Since $B_d$ is real,
$\operatorname{Re}(e^{i\tau\eta}B_d)=B_d\cos(\eta\tau)$. Inserting these facts into (1.22)--(1.23) yields (0.9). $\square$

---

### 1.5 Proof of the corollaries

**Corollary 0.2.** Dividing (0.9) by $\tau^{-d}$ gives
$$
\tau^d F_{1,\eta,\sigma}^{(d)}(\tau;n)
 =A_d\sin(\eta\tau)+O(\tau^{-1}).
\tag{1.25}
$$
Since $\eta>0$, $\sin(\eta\tau)$ attains values arbitrarily close to $+1$ and $-1$ for arbitrarily large $\tau$, and vanishes along $\tau=k\pi/\eta$. Hence
$\limsup_{\tau\to\infty}|\tau^dF|=A_d$ and $\liminf_{\tau\to\infty}|\tau^dF|=0$.

**Corollary 0.3.** Insert $\tau=tc\kappa_*$, $\eta=\mu/\kappa_*$ and (0.3) into (0.9):
$\sin(\eta\tau)=\sin(\mu ct)$ and
$\kappa_*^d\tau^{-d}= (ct)^{-d}$,
$\kappa_*^d\tau^{-d-1}=\kappa_*^{-1}(ct)^{-d-1}$. This gives (0.11). $\square$

---

## 2. Numerical verification

`verify.py` is deterministic and uses `mpmath` only. For the direct quadrature it uses the radial Bessel representation (obtained by angular integration, with $\nu=d/2-1$):
$$
F_{1,\eta,\sigma}^{(d)}(\tau;n)
 =\frac{(2\pi)^{-d/2}\sigma^{\,1-d/2}}{\tau^{d}}
 \int_0^\infty u^{\,d/2}J_{d/2-1}(\sigma u)\,
 \cos\!\Bigl(\tau\sqrt{\eta^2+u/\tau}\Bigr)\,du ,
\tag{2.1}
$$
which is the $u=\tau r$ form of the radial integral. It checks:

1. The equivalence of the two formulas for $A_d$ in (0.7) and the derivative formula (1.6)/(1.7) by high-precision numerical differentiation of $P_d$.
2. The physical reduction: for several choices of $\kappa_*,c,\mu$ and $v>c$ in the physical subluminal range $\eta\ge1/2$, equation (0.11) agrees with the scaled formula (0.9).
3. Direct numerical evaluation of the radial Bessel representation of $F^{(d)}_{1,\eta,\sigma}$ by oscillatory quadrature (`mp.quadosc`) for $d=2,3,4$ and several $(\eta,\sigma,\tau)$. It verifies that the residual after the leading term is $O(\tau^{-1})$ and the residual after both terms in (0.9) scales like $O(\tau^{-(d+2)})$.
4. Sharp oscillation: along sequences $\eta\tau\to\pi/2\pmod{2\pi}$ and $\eta\tau\to0\pmod{\pi}$, the scaled values $\tau^dF$ approach $\pm A_d$ and $0$, respectively.

The saved output ends with `ALL CHECKS PASSED`. Numerical values corroborate the analytic theorem; they are not used as a substitute for its proof.

---

## 3. Scope and limitations

- This report treats only the free linear fractional Klein--Gordon equation in the **exterior subluminal regime** $\sigma>B_1(\eta)=1/(2\eta)$ at the endpoint $\alpha=1$ in dimensions $d\ge2$. For $\alpha=1$ and $\sigma\le B_1(\eta)$ there are real stationary points of the phase and the leading term is different (oscillatory stationary-phase of order $\tau^{-1/2}$), which is outside this report.
- For $0<\alpha<1$ the subluminal regime is empty since $B_\alpha(\eta)=\infty$ (see archived `smy54xc8w/m5`); for $\alpha=2$ the kernel has compact support (finite propagation, archived Part IV). Thus together with the archived results for $d=1$ and for $1<\alpha<2$, the present theorem closes the subluminal exterior classification at $\alpha=1,d\ge2$.
- Only the distributional cosine kernel is studied; the sine propagator, nonlinearities, potentials, quantization and higher-order corrections beyond $\tau^{-d-2}$ are not claimed. No literature-priority claim is made.
- The $O(\tau^{-d-2})$ constant is not given a closed numerical expression; it is explicit in principle from the cutoff and integration-by-parts proof, and may blow up as $\sigma\downarrow 1/(2\eta)$ (where $D\downarrow0$). The leading and first subleading coefficients $A_d(\eta,\sigma)$ and $B_d(\eta,\sigma)$ are explicit.
