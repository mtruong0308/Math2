# Non-Archimedean heat-kernel geometry and compact adelic products

**Member m4, swarm `smxvgo1ze`, direction d5.**

This report studies the compact $p$-adic Kaluza--Klein (KK) circles $S^1_p(L)=L\mathbb Z_p$ at the level of their **heat kernels, Markov semigroups, jump kernels and potential kernels**, and then builds the compact product group
$$X_{\mathrm{glob}}=\prod_p \mathbb Z_p=\widehat{\mathbb Z},\qquad
X_{\mathrm{ad}}=(\mathbb R/2\pi R\mathbb Z)\times\prod_p\mathbb Z_p$$
with the sum-energy KK operator whose local factors are exactly the archimedean circle and all $p$-adic compact circles. The product heat trace factorizes, defines a genuine trace-class Feller/Markov semigroup, and is shown to have a **super-polynomial small-$t$ singularity** (essential singularity at $t=0$); its spectral zeta diverges for every complex $s$. We also prove sharp two-sided off-diagonal heat-kernel bounds, compute the exact jump kernel and Dirichlet form, compute the potential (Green) kernel and its phase transition at $\alpha=1$, and prove that diagonal normalization of the infinite tensor product destroys the semigroup law.

The local spectral facts (spectrum, exact trace, exact off-diagonal formula of m2, spectral zeta, finite levels) are **known input** from `.ultramath/smxvenfuf/m2/report.md` (swarm `smxvenfuf`, accepted). They are cited as [m2] and are not re-proved here. The new results of this report are Theorems 1--8 and their corollaries. All numerical checks are in [`scripts/m4_checks.py`](scripts/m4_checks.py) with saved output [`outputs/m4_checks.txt`](outputs/m4_checks.txt).

---

## 0. Summary and ledger

| # | Result | Status |
|---|---|---|
| Thm 1 | Summatory positivity representation $\kappa_t(z)=\sum_{r=0}^{m(z)}p^r(e^{-t\lambda_r}-e^{-t\lambda_{r+1}})$; strict positivity $K_t(x,y)>0$ | proved |
| Thm 2 | Sharp two-sided off-diagonal bounds $\kappa_t(z)\asymp\Phi(t,z)$ and $\asymp\Psi(t,z)$ | proved |
| Cor 3 | $\Theta_p(t)\asymp 1+t^{-1/\alpha}$; spectral dimension $2/\alpha$; exact gap and mixing rate | proved |
| Thm 4 | $K_t$ is a probability Markov density, irreducible, reversible; exact $L^2$ gap $p^\alpha$ and pointwise mixing profile $\Theta_p(t)-1$ | proved |
| Prop 4.1 | Exact ball occupancy $\mathbb P_x(X_t\in B_n(x))=p^{-n}\Theta_{p,n}(t)$ and Kac mean return time $p^n$ | proved |
| Thm 5 | Exact jump kernel $K_\alpha(z)$ and Dirichlet form $\mathcal E(f,f)=\frac12\iint|f(x)-f(y)|^2K_\alpha(x-y)\,dx\,dy$ | proved |
| Thm 6 | Exact potential (Green) kernel $G(z)=\int_0^\infty(K_t(z)-1)dt$; phase transition at $\alpha=1$ | proved |
| Thm 7 | Compact product $X_{\mathrm{glob}}=\widehat{\mathbb Z}$: compact resolvent, product kernel, $\Theta_{\mathrm{glob}}(t)=\prod_p\Theta_p(t)$, exact small-$t$ law, spectral zeta divergence for all $s$, normalized-product obstruction | proved |
| Thm 8 | Archimedean$\times p$-adic product $X_{\mathrm{ad}}$: exact product heat trace, small-$t$ law, spectral-zeta divergence; no power-law global Weyl law | proved |
| §7 | High-precision checks of all identities, bounds, Green functions, product traces and counting | computed |
| §8 | Proved/computed/open ledger | — |

Throughout $p$ is prime, $\alpha>0$, $q:=p^\alpha>1$, $\lambda_0:=0$, $\lambda_r:=p^{\alpha r}$ for $r\ge1$. For $z\in\mathbb Z_p$ put
$$m(z):=\begin{cases}v_p(z),&z\ne0,\\ \infty,&z=0,\end{cases}
\qquad p^\infty:=\infty.$$
The additive character is $\chi_\xi(x)=e^{2\pi i\{\xi x\}_p}$ for $\xi\in\mathbb Q_p/\mathbb Z_p$, $x\in\mathbb Z_p$; $dx$ is Haar probability measure on $\mathbb Z_p$. The operator $D_\alpha$ is the compact Vladimirov fractional Laplacian of [m2, §1.2], with eigenvalues $0$ and $\lambda_r=p^{\alpha r}$ of multiplicity $(p-1)p^{r-1}$. Its heat kernel is
$$K_t(x,y)=\kappa_t(x-y),\qquad
\kappa_t(z)=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}e^{-t|\xi|_p^\alpha}\chi_\xi(z),$$
and by [m2, Thm. 2--3]
$$\Theta_p(t):=\operatorname{Tr}(e^{-tD_\alpha})=\kappa_t(0)
=1+\sum_{r\ge1}(p-1)p^{r-1}e^{-tp^{\alpha r}},$$
$$\kappa_t(z)=1+\sum_{r=1}^{m(z)}(p-1)p^{r-1}e^{-tp^{\alpha r}}
-p^{m(z)}e^{-tp^{\alpha(m(z)+1)}}\qquad(z\ne0). \tag{0.1}$$
The scale $L\in\mathbb Q_p^\times$ only enters through $|L|_p$: under $x=Ly$,
$$D_{\alpha,L}\cong |L|_p^{-\alpha}D_{\alpha,1},\qquad
K_t^{(L)}(x,y)=\kappa_{t|L|_p^{-\alpha}}\!\left(\frac{x-y}{L}\right) \tag{0.2}$$
with respect to the probability Haar measure on $L\mathbb Z_p$ ([m2, Prop. 7]). Thus all bounds below transfer to $L\mathbb Z_p$ by replacing $t$ with $t|L|_p^{-\alpha}$ and measuring $|x-y|_p/|L|_p$.

---

## 1. Summatory positivity representation

The formula (0.1) is a difference of a growing sum and a single boundary term; positivity of the heat kernel is not immediate from it. The following exact summation by parts makes positivity manifest.

**Theorem 1 (summatory representation).** For every $t>0$ and $z\in\mathbb Z_p$,
$$\boxed{\ \kappa_t(z)=\sum_{r=0}^{m(z)}p^r\left(e^{-t\lambda_r}-e^{-t\lambda_{r+1}}\right)\ } \tag{1.1}$$
where for $m(z)=\infty$ the series is absolutely convergent. Every summand is strictly positive. Consequently
$$\kappa_t(z)>0\quad(t>0,\ z\in\mathbb Z_p),\qquad K_t(x,y)>0\quad(x,y\in\mathbb Z_p). \tag{1.2}$$

**Proof.** For $z\ne0$ with $m=v_p(z)$ and for $0\le r\le m$, put
$$S_r(z):=\sum_{\xi\in p^{-r}\mathbb Z_p/\mathbb Z_p}\chi_\xi(z).$$
The finite geometric sum gives $S_r(z)=p^r$ if $z\in p^r\mathbb Z_p$ and $0$ otherwise. The shell $\{|\xi|_p=p^r\}$ ($r\ge1$) is the difference of the balls $p^{-r}\mathbb Z_p/\mathbb Z_p$ and $p^{-(r-1)}\mathbb Z_p/\mathbb Z_p$, so its character sum is $S_r(z)-S_{r-1}(z)$, with $S_0(z)=1$ (the trivial character). For $z\ne0$ with $m=v_p(z)$, one has $S_r(z)=p^r$ for $r\le m$ and $S_r(z)=0$ for $r>m$. Therefore the shell sums are $(p-1)p^{r-1}$ for $1\le r\le m$, $-p^m$ for $r=m+1$, and $0$ for $r\ge m+2$. Inserting into the character expansion of $\kappa_t$ gives (0.1). On the other hand, summation by parts of the finite sum yields
$$\sum_{r=0}^{m}p^r\left(e^{-t\lambda_r}-e^{-t\lambda_{r+1}}\right)
=1+\sum_{r=1}^{m}(p-1)p^{r-1}e^{-t\lambda_r}-p^me^{-t\lambda_{m+1}}=\kappa_t(z),$$
because $\lambda_0=0$ and $e^{-t\lambda_0}=1$. For $z=0$ this is the partial sum of the absolutely convergent trace series: the boundary term $p^Me^{-tp^{\alpha(M+1)}}\to0$ as $M\to\infty$. Positivity is immediate from $\lambda_{r+1}>\lambda_r$; strict positivity because the $r=0$ term equals $1-e^{-tp^\alpha}>0$. $\square$

**Remark 1.1 (finite levels).** For the finite-level operator on $C_n\cong\mathbb Z/p^n\mathbb Z$ of [m2, §1.3], the same summation gives
$$K_{t,n}(z)=\sum_{r=0}^{\min(m(z),n)}p^r\left(e^{-t\lambda_r}-e^{-t\lambda_{r+1}}\right),$$
which is [m2, Thm. 3]. Thus Theorem 1 is the infinite-level summatory form; its positivity is inherited by every finite level.

---

## 2. Sharp two-sided off-diagonal heat-kernel bounds

Define for $t>0$ and $z\in\mathbb Z_p$ the comparison functions
$$\Phi(t,z):=\min\!\left(|z|_p^{-1},\,1+t^{-1/\alpha}\right)\min\!\left(1,\,t\,p^\alpha |z|_p^{-\alpha}\right)\quad(z\ne0),
\qquad \Phi(t,0):=1+t^{-1/\alpha}, \tag{2.1}$$
and
$$\Psi(t,z):=\left(1+t^{-1/\alpha}\right)\mathbf 1_{\{|z|_p\le t^{1/\alpha}\}}
+t\,|z|_p^{-1-\alpha}\,\mathbf 1_{\{|z|_p>t^{1/\alpha}\}}\quad(z\ne0),
\qquad \Psi(t,0):=1+t^{-1/\alpha}. \tag{2.2}$$
(Recall $|z|_p=p^{-m}$ for $z\ne0$, and $|z|_p^{-\alpha}=p^{\alpha m}$.)

**Theorem 2 (sharp off-diagonal bounds).** Fix $p$ and $\alpha>0$. There exist constants $0<c_{p,\alpha}\le C_{p,\alpha}<\infty$, depending only on $p$ and $\alpha$, such that for all $t>0$ and all $z\in\mathbb Z_p$,
$$\boxed{\ c_{p,\alpha}\,\Phi(t,z)\le \kappa_t(z)\le C_{p,\alpha}\,\Phi(t,z)\ } \tag{2.3}$$
and
$$\boxed{\ c'_{p,\alpha}\,\Psi(t,z)\le \kappa_t(z)\le C'_{p,\alpha}\,\Psi(t,z)\ }. \tag{2.4}$$
More explicitly, there are constants $c,C>0$ depending only on $p,\alpha$ such that
$$\kappa_t(z)\asymp
\begin{cases}
1+t^{-1/\alpha},& |z|_p\le t^{1/\alpha},\\[2mm]
t\,|z|_p^{-1-\alpha},& |z|_p>t^{1/\alpha},
\end{cases} \tag{2.5}$$
uniformly in $t>0$ and $z\in\mathbb Z_p$, with the convention that at $|z|_p=t^{1/\alpha}$ both branches are comparable to $t^{-1/\alpha}$.

**Proof.** We first record the $m=\infty$ (diagonal) case of the same summation, which will also be used in Case B. For $t\ge1$, $\Theta_p(t)\le1+\sum_{r\ge1}(p-1)p^{r-1}e^{-p^{\alpha r}}\le C_{p,\alpha}$ and $\Theta_p(t)\ge1$. For $0<t<1$, let $r_*$ be the largest integer with $a_{r_*}:=t p^{\alpha r_*}\le1$ (so $a_{r_*}>1/q$ since $q a_{r_*}>1$). For $1\le r\le r_*$ we use (2.6) below, giving
$$\sum_{r=1}^{r_*}p^r f(a_r)\asymp t\sum_{r=1}^{r_*}p^{(1+\alpha)r}\asymp t\,p^{(1+\alpha)r_*}=t\,p^{r_*}p^{\alpha r_*}\asymp t\cdot t^{-1/\alpha}\cdot t^{-1}=t^{-1/\alpha},$$
because $p^{r_*}=(p^{\alpha r_*})^{1/\alpha}=(a_{r_*}/t)^{1/\alpha}\asymp t^{-1/\alpha}$; the tail $r>r_*$ is bounded by $\sum_{r>r_*}p^r e^{-a_r}\le C_{p,\alpha}p^{r_*}$ since $a_r$ grows geometrically and is $>1$. Together with $T_0=1-e^{-a_1}$, this gives
$$\Theta_p(t)\asymp 1+t^{-1/\alpha}\qquad(t>0). \tag{2.6a}$$
Now put $q=p^\alpha$ and $a_r:=tq^r=t p^{\alpha r}$ for $r\ge1$, so $a_{r+1}=q a_r$. For $r\ge1$ the summand in (1.1) is
$$T_r=p^r f(a_r),\qquad f(a):=e^{-a}-e^{-qa},\qquad T_0=1-e^{-a_1}.$$
The elementary estimates
$$c_1\min(a,1)\le f(a)\le C_1\min(a,1)\quad\text{for }0<a\le1,\qquad
c_2 e^{-a}\le f(a)\le e^{-a}\quad\text{for }a\ge 1/q, \tag{2.6}$$
with $c_1=e^{-1}(1-e^{-(q-1)})$, $C_1=q-1$, $c_2=1-e^{-(q-1)/q}$, follow from convexity of $1-e^{-x}$ and $e^{-a}\ge e^{-1}$ on $a\le1$. (We use $1-e^{-x}\ge(1-e^{-c})x/c$ for $0\le x\le c$ and $1-e^{-x}\ge1-e^{-c}$ for $x\ge c$.)

*Case A: $a_{m+1}\le1$.* Then $a_r\le1$ for $1\le r\le m$, so by the first bound in (2.6),
$$c_1t\sum_{r=1}^m p^{(1+\alpha)r}\le \sum_{r=1}^m T_r\le (q-1)t\sum_{r=1}^m p^{(1+\alpha)r}.$$
The geometric sum is comparable to $p^{(1+\alpha)m}$ (for $m\ge1$; for $m=0$ it is empty), i.e. $\sum_{r=1}^m T_r\asymp t p^{(1+\alpha)m}$. Since
$$\Phi(t,z)=p^m a_{m+1}=p^m t q^{m+1}=q\,t\,p^{(1+\alpha)m}$$
in Case A, this gives $\sum_{r=1}^mT_r\asymp\Phi$. The $r=0$ term satisfies $T_0=1-e^{-a_1}\asymp a_1$; for $m=0$, $\Phi=a_1$; for $m\ge1$, $a_1\le a_m\le \Phi/q$. Hence $T_0\le\Phi$ and (for $m=0$) $T_0\ge(1-e^{-1})\Phi$; altogether $\kappa_t(z)\asymp\Phi$.

*Case B: $a_{m+1}\ge1$.* Then $\min(1,a_{m+1})=1$, so $\Phi=\min(p^m,1+t^{-1/\alpha})$.

*Subcase B1: $p^m\le1+t^{-1/\alpha}$.* Then $\Phi=p^m$. From $a_{m+1}=tq(p^m)^\alpha\ge1$ we get $p^m\ge t^{-1/\alpha}/p$. If $t\ge1$, then $p^m\le1+t^{-1/\alpha}\le2$, and $\kappa_t(z)\le\Theta_p(t)\le C_{p,\alpha}$ (proved in (2.6a)), hence $\kappa_t\lesssim p^m$. If $t<1$, then
$$a_m=a_{m+1}/q=tq^m=t(p^m)^\alpha\in[q^{-1},2^\alpha],$$
so $T_m=p^m f(a_m)\asymp p^m$ by (2.6) and compactness of $[q^{-1},2^\alpha]$. For the upper bound, $\kappa_t\le\Theta_p(t)\lesssim1+t^{-1/\alpha}\le1+p\,p^m\lesssim p^m$ using $p^m\ge t^{-1/\alpha}/p$.

*Subcase B2: $p^m\ge1+t^{-1/\alpha}$.* Then $\Phi=1+t^{-1/\alpha}$, and the upper bound $\kappa_t\le\Theta_p(t)\lesssim\Phi$ is again (2.6a). For the lower bound, if $t\ge1$ then $T_0=1-e^{-tq}\ge1-e^{-q}>0$ and $\Phi\asymp1$. If $t<1$, let $r_*$ be the largest $r\le m$ with $a_r\le1$. If $tq\ge1$ then $r_*=0$ and $T_0\ge1-e^{-1}$, while $\Phi=1+t^{-1/\alpha}\le1+p$, so $T_0\gtrsim\Phi$. If $tq<1$, then $r_*\ge1$ and $a_{r_*}\in(1/q,1]$. Hence
$$\sum_{r=1}^{r_*}T_r\ge c_1t\sum_{r=1}^{r_*}p^{(1+\alpha)r}\ge c_1t\,p^{(1+\alpha)r_*}
=c_1t\,p^{r_*}p^{\alpha r_*}\ge c_1t\cdot\frac{t^{-1/\alpha}}{p}\cdot\frac{1}{qt}
=\frac{c_1}{pq}\,t^{-1/\alpha},$$
and $\Phi\le2t^{-1/\alpha}$. This proves (2.3).

Finally (2.4) follows from (2.3): if $|z|_p\le t^{1/\alpha}$ then $p^m\ge t^{-1/\alpha}$ and $t p^\alpha|z|_p^{-\alpha}\ge p^\alpha$, so $\Phi\asymp1+t^{-1/\alpha}$; if $|z|_p>t^{1/\alpha}$, then $p^m<t^{-1/\alpha}$, so the first minimum is $p^m$ and either $tp^\alpha|z|_p^{-\alpha}\ge1$, in which case $t|z|_p^{-1-\alpha}\ge p^{-1}|z|_p^{-1}$ and $\Phi=p^m\asymp t|z|_p^{-1-\alpha}$ (using $t|z|_p^{-\alpha}\in[p^{-\alpha},1]$), or $tp^\alpha|z|_p^{-\alpha}<1$, in which case $\Phi=t p^{1+\alpha}|z|_p^{-1-\alpha}=p^\alpha\Psi$. This gives (2.4)--(2.5). $\square$

**Corollary 3 (trace comparability, spectral dimension, exact mixing).**
*(a)* For all $t>0$,
$$c_{p,\alpha}\left(1+t^{-1/\alpha}\right)\le \Theta_p(t)\le C_{p,\alpha}\left(1+t^{-1/\alpha}\right). \tag{3.1}$$
In particular, as $t\downarrow0$, $\Theta_p(t)\asymp t^{-1/\alpha}$; the spectral dimension is $d_s=2/\alpha$. Since the jump kernel below behaves like $|z|_p^{-1-\alpha}$ and the Haar ball $\{v_p(z)\ge n\}$ has measure $p^{-n}$ (Hausdorff dimension $1$), this matches the formal relation $d_s=2d_f/d_w$ with walk dimension $d_w=\alpha$.
*(b)* For every $t>0$,
$$\sup_{x,y\in\mathbb Z_p}|K_t(x,y)-1|=\Theta_p(t)-1, \tag{3.2}$$
$$\|e^{-tD_\alpha}-P_0\|_{L^2\to L^2}=e^{-t p^\alpha},\qquad
\sup_{x,y\in\mathbb Z_p}|K_t(x,y)-1|=\Theta_p(t)-1, \tag{3.3}$$
where $P_0f=\int_{\mathbb Z_p}f\,dx$ is the rank-one projection onto constants. (The pointwise bound (3.3) also implies exponential mixing in total variation: $\frac12\int|K_t(x,y)-1|dy\le\frac12(\Theta_p(t)-1)$.) As $t\to\infty$,
$$\Theta_p(t)-1=(p-1)e^{-tp^\alpha}\left(1+O_{p,\alpha}\!\left(e^{-ct}\right)\right) \tag{3.4}$$
with $c=p^{2\alpha}-p^\alpha>0$ (indeed the ratio tends to $1$).

**Proof.** (a) is Theorem 2 at $z=0$ (where $m=\infty$ and $\Phi=1+t^{-1/\alpha}$); for $t\ge1$ the same proof gives $\Theta_p(t)\le C$ and $\ge1$. (b) From (1.1), $\kappa_t(z)$ is increasing in $m$ (the increment $T_m>0$) and tends to $\Theta_p(t)$ as $m\to\infty$; its minimum over $z$ is at $m=0$, equal to $1-e^{-tp^\alpha}$. Hence for all $z\ne0$,
$$1-e^{-tp^\alpha}\le\kappa_t(z)\le\Theta_p(t).$$
Therefore $|\kappa_t(z)-1|\le\max(\Theta_p(t)-1,e^{-tp^\alpha})=\Theta_p(t)-1$, because $\Theta_p(t)-1\ge(p-1)e^{-tp^\alpha}\ge e^{-tp^\alpha}$ for $p\ge2$. The value at $z=0$ equals $\Theta_p(t)$, so the supremum is $\Theta_p(t)-1$. The $L^2$ statement is immediate from the spectrum: $D_\alpha$ restricted to constants has eigenvalue $0$ and all other eigenvalues are $\ge p^\alpha$, with $p^\alpha$ attained on the first shell. Finally (3.4) follows by factoring out the $r=1$ term in $\Theta_p(t)-1$. $\square$

---

## 3. Markov semigroup, exact jump kernel and Dirichlet form

The positivity in Theorem 1 upgrades the spectral operator to a genuine Markov generator.

**Theorem 4 (Markov semigroup).** For every $t>0$, $K_t(x,y)=\kappa_t(x-y)$ is a symmetric, strictly positive, continuous probability density on $\mathbb Z_p\times\mathbb Z_p$ with respect to Haar probability measure, and $\{K_t\}_{t>0}$ is a Feller Markov semigroup:
$$K_t\ge0,\qquad \int_{\mathbb Z_p}K_t(x,y)\,dy=1,\qquad K_t*K_s=K_{t+s}. \tag{4.1}$$
The associated Markov process is irreducible, reversible with invariant probability measure $dx$, positive recurrent, and its generator extends $D_\alpha$ on locally constant functions. The law of the process is uniquely determined.

**Proof.** Positivity is (1.2); symmetry $\kappa_t(-z)=\overline{\kappa_t(z)}=\kappa_t(z)$ from the shell formula. The normalization follows from the zero-mode coefficient: $\int_{\mathbb Z_p}\kappa_t(z)dz=\widehat{\kappa_t}(0)=e^{-t\cdot0}=1$. The semigroup identity is the spectral theorem for $D_\alpha$; continuity of $\kappa_t$ is [m2, Thm. 3], and positivity plus continuity gives the Feller property. Strict positivity on the compact group gives irreducibility; symmetry gives reversibility; compactness plus invariant probability gives positive recurrence. Uniqueness of the law follows from the semigroup and initial distribution. $\square$

**Proposition 4.1 (exact ball occupancy and return time).** For $n\ge1$ and $x\in\mathbb Z_p$, let $B_n(x):=x+p^n\mathbb Z_p$. Then
$$\mathbb P_x\bigl(X_t\in B_n(x)\bigr)
=p^{-n}\left(1+\sum_{r=1}^n(p-1)p^{r-1}e^{-tp^{\alpha r}}\right)
=p^{-n}\Theta_{p,n}(t), \tag{4.2}$$
where $\Theta_{p,n}(t)=\operatorname{Tr}(e^{-tD_{\alpha,n}})$ is the finite-level trace of [m2, Thm. 2]. Consequently the stationary probability of $B_n(x)$ is $p^{-n}$, the return probability decays to $p^{-n}$ as $t\to\infty$, and by Kac's formula the mean return time to $B_n(x)$ from the normalized Haar measure on $B_n(x)$ is $1/\mu(B_n(x))=p^n$.

**Proof.** By translation invariance take $x=0$. Integrating the Fourier expansion of $\kappa_t$ over $y\in p^n\mathbb Z_p$,
$$\int_{p^n\mathbb Z_p}\kappa_t(-y)\,dy
=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p}e^{-t|\xi|_p^\alpha}\int_{p^n\mathbb Z_p}\chi_\xi(-y)\,dy
=p^{-n}\sum_{|\xi|_p\le p^n}e^{-t|\xi|_p^\alpha}
=p^{-n}\Theta_{p,n}(t),$$
because the characters trivial on $p^n\mathbb Z_p$ are precisely those with $|\xi|_p\le p^n$, and their total contribution at the identity is the finite-level trace. Kac's formula applies to the positive recurrent process of Theorem 4. $\square$

We now compute the generator as a nonlocal (jump) operator. Since the symbol $|\xi|_p^\alpha$ has heavy tail, the jump kernel is singular at $z=0$ and the generator is a principal value.

**Theorem 5 (exact jump kernel and Dirichlet form).** For $z\in\mathbb Z_p\setminus\{0\}$ with $m=v_p(z)$, define
$$\boxed{\ K_\alpha(z):=\frac{p^\alpha}{p^{\alpha+1}-1}\left[p(p^\alpha-1)\,|z|_p^{-(\alpha+1)}+(p-1)\right]\ } \tag{5.1}$$
and $K_\alpha(0):=+\infty$. Then $K_\alpha(z)>0$ on $\mathbb Z_p\setminus\{0\}$, and for every locally constant $f,g:\mathbb Z_p\to\mathbb C$,
$$\boxed{\ \mathcal E(f,g):=\langle f,D_\alpha g\rangle_{L^2(dx)}
=\frac12\int_{\mathbb Z_p}\int_{\mathbb Z_p}\bigl(f(x)-f(y)\bigr)\overline{\bigl(g(x)-g(y)\bigr)}\,K_\alpha(x-y)\,dx\,dy\ } \tag{5.2}$$
and
$$D_\alpha f(x)=\operatorname{PV}\int_{\mathbb Z_p}\bigl(f(x)-f(y)\bigr)K_\alpha(x-y)\,dy. \tag{5.3}$$
In particular the Dirichlet form of the process is local in time but **purely nonlocal in space**, with a symmetric $\alpha$-stable-type jump intensity $K_\alpha(z)\sim C_{p,\alpha}|z|_p^{-(\alpha+1)}$ as $z\to0$; $\int_{\mathbb Z_p}K_\alpha(z)dz=\infty$, so the principal value in (5.3) is necessary.

**Proof.** For $z\ne0$ with $m=v_p(z)$, use the shell identity from the proof of Theorem 1 with the weight $|\xi|_p^\alpha$:
$$J(z):=\sum_{\xi\in\mathbb Q_p/\mathbb Z_p\setminus\{0\}}|\xi|_p^\alpha\chi_\xi(z)
=\sum_{r=1}^m p^{\alpha r}(p^r-p^{r-1})+p^{\alpha(m+1)}(0-p^m).$$
The finite geometric sum gives
$$J(z)=\frac{p-1}{p}\frac{p^{\alpha+1}(p^{(\alpha+1)m}-1)}{p^{\alpha+1}-1}-p^{(\alpha+1)m+\alpha}
=-p^\alpha\left[\frac{p(p^\alpha-1)}{p^{\alpha+1}-1}\,p^{(\alpha+1)m}+\frac{p-1}{p^{\alpha+1}-1}\right],$$
which equals $-K_\alpha(z)$ because $p^{(\alpha+1)m}=|z|_p^{-(\alpha+1)}$. Thus $K_\alpha=-J$ has the stated form and is positive.

For locally constant $f,g$, only $z$ with $|z|_p\ge p^{-N}$ contribute to the difference $g(x)-g(y)$, so the integral in (5.2) is absolutely convergent; on that region $K_\alpha$ is bounded and the distributional Fourier series $K_\alpha(z)=-\sum_{\xi\ne0}|\xi|_p^\alpha\chi_\xi(z)$ converges after finite-level truncation. Expanding $f=\sum_\xi c_\xi\chi_\xi$ and $g=\sum_\xi d_\xi\chi_\xi$ in a finite character sum (locally constant functions are finite sums), orthogonality over $x$ gives
$$\frac12\iint (f(x)-f(y))\overline{(g(x)-g(y))}K_\alpha(x-y)\,dx\,dy
=\sum_{\xi\ne0}c_\xi\overline{d_\xi}\,|\xi|_p^\alpha
=\langle f,D_\alpha g\rangle,$$
using $\int_{\mathbb Z_p}K_\alpha(z)(1-\chi_\xi(z))dz=|\xi|_p^\alpha$, which follows directly from the Fourier coefficients $\widehat{K_\alpha}(\xi)=-|\xi|_p^\alpha$ for $\xi\ne0$ (and the mean-zero distributional value at $\xi=0$, see the shell computation above). Formula (5.3) is the same identity written as $D_\alpha f(x)=\int(f(x)-f(x-z))K_\alpha(z)dz$ and symmetrizing; the singular part at $z=0$ is integrable against the locally constant difference. $\square$

**Remark 5.1 (comparison with the inverse square distance).** On $\mathbb Z_p$, $|z|_p^{-(\alpha+1)}$ is large when $z$ is *p-adically small* (highly divisible by $p$), which reflects the ultrametric structure: the "singularities" of the jump kernel sit at deep $p$-adic balls, not at large distances. Formula (2.5) shows the same phenomenon for the heat kernel: for fixed $t>0$, $\kappa_t(z)$ is maximal at $z=0$ and minimal at units.

---

## 4. Potential (Green) kernel and the phase transition at $\alpha=1$

For $z\in\mathbb Z_p$ consider the potential kernel
$$G(z):=\int_0^\infty\bigl(K_t(z)-1\bigr)\,dt. \tag{6.1}$$
The integrand is continuous in $t$; at $t\to\infty$ it decays exponentially (Corollary 3(b)), and at $t\downarrow0$ it tends to $-1$ for $z\ne0$ and to $+\infty$ like $t^{-1/\alpha}$ at $z=0$. Thus off the diagonal $G(z)$ is always finite; at the diagonal it is finite iff $\alpha>1$.

**Theorem 6 (exact potential kernel).** For $z\in\mathbb Z_p\setminus\{0\}$ with $m=v_p(z)$,
$$\boxed{\ G(z)=\left(1-\frac1p\right)\sum_{r=1}^{m}p^{(1-\alpha)r}-p^{(1-\alpha)m-\alpha}\ } \tag{6.2}$$
with the empty sum for $m=0$. Explicitly:
- If $\alpha>1$,
$$G(z)=\frac{1-p^{-1}}{p^{\alpha-1}-1}
-\frac{1-p^{-1}}{p^{\alpha-1}-1}p^{-(\alpha-1)m}-p^{-(\alpha-1)m-\alpha}\ \xrightarrow[m\to\infty]{}\
G(0)=\frac{1-p^{-1}}{p^{\alpha-1}-1}. \tag{6.3}$$
- If $\alpha=1$,
$$G(z)=\left(1-\frac1p\right)m-\frac1p,\qquad G(0)=+\infty. \tag{6.4}$$
- If $0<\alpha<1$,
$$G(z)=\left(1-\frac1p\right)\frac{p^{1-\alpha}\bigl(p^{(1-\alpha)m}-1\bigr)}{p^{1-\alpha}-1}
-p^{(1-\alpha)m-\alpha}\ \sim\ C_{p,\alpha}\,|z|_p^{-(1-\alpha)}\quad(z\to0), \tag{6.5}$$
and $G(0)=+\infty$.

Thus $\alpha=1$ is a sharp potential-theoretic threshold: for $\alpha>1$ the potential kernel is bounded and continuous at $0$ (with the explicit value (6.3)); at $\alpha=1$ it diverges logarithmically in $v_p(z)$; for $\alpha<1$ it blows up like $|z|_p^{-(1-\alpha)}$.

**Proof.** For $z\ne0$ with $m=v_p(z)$, (1.1) gives the finite exponential sum
$$\kappa_t(z)-1=-e^{-t\lambda_1}+\sum_{r=1}^m p^r\bigl(e^{-t\lambda_r}-e^{-t\lambda_{r+1}}\bigr),$$
which is integrable on $(0,\infty)$ term by term. Hence
$$G(z)=-\frac1{\lambda_1}+\sum_{r=1}^m p^r\left(\frac1{\lambda_r}-\frac1{\lambda_{r+1}}\right)
=-p^{-\alpha}+\bigl(1-p^{-\alpha}\bigr)\sum_{r=1}^m p^{(1-\alpha)r}.$$
An elementary rearrangement (or the identity
$-p^{-\alpha}+(1-p^{-\alpha})\sum_{r=1}^m p^{(1-\alpha)r}
=(1-\frac1p)\sum_{r=1}^m p^{(1-\alpha)r}-p^{(1-\alpha)m-\alpha}$)
gives (6.2). Evaluating the geometric sums gives (6.3)--(6.5). For $z=0$, $G(0)=\int_0^\infty(\Theta_p(t)-1)dt$; by Corollary 3, $\Theta_p(t)-1\asymp t^{-1/\alpha}$ as $t\downarrow0$, which is integrable iff $\alpha>1$, in which case termwise integration gives
$$G(0)=\sum_{\xi\ne0}|\xi|_p^{-\alpha}=\sum_{r\ge1}(p-1)p^{r-1}p^{-\alpha r}
=\left(1-\frac1p\right)\sum_{r\ge1}p^{(1-\alpha)r}
=\frac{1-p^{-1}}{p^{\alpha-1}-1}. \quad\square$$

**Remark 6.1 (interpretation).** For a reversible Markov process, $G(x,y)$ is the Green potential (expected occupation density before stationarity); finiteness/continuity of $G$ at the diagonal is a potential-theoretic "transience at small scales" criterion. The threshold $\alpha=1$ is exactly where the spectral dimension $2/\alpha$ crosses $2$ and where the jump kernel $|z|_p^{-1-\alpha}$ crosses the integrability threshold at the diagonal.

---

## 5. The compact adelic product $X_{\mathrm{glob}}=\prod_p\mathbb Z_p=\widehat{\mathbb Z}$

We now take all primes simultaneously. Let
$$X_{\mathrm{glob}}:=\prod_{p}\mathbb Z_p$$
with the product topology and product Haar probability measure $\mu=\bigotimes_p dx_p$. By Tychonoff, $X_{\mathrm{glob}}$ is compact metrizable; as a topological group it is the profinite completion $\widehat{\mathbb Z}$ of $\mathbb Z$. Its Pontryagin dual is the discrete torsion group
$$\widehat{X_{\mathrm{glob}}}=\bigoplus_p \mathbb Q_p/\mathbb Z_p\cong\mathbb Q/\mathbb Z, \tag{7.1}$$
the isomorphism sending a finite-support tuple $(\xi_p)$ to $\sum_p\xi_p\in\mathbb Q/\mathbb Z$. For $\xi\in\mathbb Q/\mathbb Z$, write $\xi_p$ for its $p$-primary component and put
$$\lambda_\alpha(\xi):=\sum_{p}|\xi_p|_p^\alpha \qquad(\text{finite sum}), \tag{7.2}$$
where $|0|_p:=0$. Equivalently, if $\xi=a/N\in\mathbb Q/\mathbb Z$ with $(a,N)=1$ and $N=\prod_p p^{n_p}$, then $\lambda_\alpha(\xi)=\sum_{n_p>0}p^{\alpha n_p}$. Define the diagonal operator $L_\alpha$ on $L^2(X_{\mathrm{glob}},\mu)$ by
$$L_\alpha\chi_\xi=\lambda_\alpha(\xi)\chi_\xi,\qquad
\chi_\xi(x):=\prod_p\chi_{\xi_p}(x_p) \tag{7.3}$$
(the product is finite because $\xi$ has finite support).

**Theorem 7 (compact adelic product).**
*(i) (Spectrum and compact resolvent.)* The characters $\{\chi_\xi:\xi\in\mathbb Q/\mathbb Z\}$ form an orthonormal basis of $L^2(X_{\mathrm{glob}})$; $L_\alpha$ is nonnegative self-adjoint with compact resolvent and pure point spectrum
$$\sigma(L_\alpha)=\{\lambda_\alpha(\xi):\xi\in\mathbb Q/\mathbb Z\},\qquad
\operatorname{mult}(\lambda)=\#\{\xi:\lambda_\alpha(\xi)=\lambda\}. \tag{7.4}$$
The zero eigenvalue is simple, and every nonzero eigenvalue is $\ge 2^\alpha>1$.
*(ii) (Product heat kernel.)* For every $t>0$ the heat semigroup $e^{-tL_\alpha}$ is trace class with continuous, strictly positive integral kernel
$$\boxed{\ K_t(x,y)=\prod_p\kappa^{(p)}_t(x_p-y_p)\ }, \tag{7.5}$$
where $\kappa^{(p)}_t$ is the local kernel of (1.1) at prime $p$. The product converges absolutely and uniformly on $X_{\mathrm{glob}}\times X_{\mathrm{glob}}$, and
$$\boxed{\ \Theta_{\mathrm{glob}}(t):=\operatorname{Tr}(e^{-tL_\alpha})=\prod_p\Theta_p(t)<\infty\qquad(t>0)\ }. \tag{7.6}$$
The kernel $K_t$ is a symmetric probability Markov density; the associated process is irreducible, reversible and has invariant measure $\mu$.
*(iii) (Small-$t$ essential singularity.)* As $t\downarrow0$,
$$\boxed{\ \log\Theta_{\mathrm{glob}}(t)
=\frac{\alpha^{1-1/\alpha}}{\alpha+1}\,
t^{-1/\alpha}\bigl(\log(1/t)\bigr)^{1/\alpha}\bigl(1+o(1)\bigr)\ }. \tag{7.7}$$
In particular $\Theta_{\mathrm{glob}}(t)=\exp\!\bigl(c_\alpha t^{-1/\alpha+o(1)}\bigr)$ has an essential singularity at $t=0$ and grows faster than every negative power of $t$.
*(iv) (Spectral zeta divergence.)* For every $s\in\mathbb C$,
$$\boxed{\ \zeta_{\mathrm{glob}}(s):=\sum_{\xi\in\mathbb Q/\mathbb Z\setminus\{0\}}\lambda_\alpha(\xi)^{-s}=+\infty\ } \tag{7.8}$$
in the sense that the series diverges (there is no nonempty half-plane of convergence, hence no canonical spectral zeta for this product operator).
*(v) (Normalized tensor product obstruction.)* Let $f(t):=\log\Theta_{\mathrm{glob}}(t)$ and define the diagonal-normalized kernel
$$K_t^\#(x,y):=\prod_p\frac{\kappa^{(p)}_t(x_p-y_p)}{\Theta_p(t)}=e^{-f(t)}K_t(x,y). \tag{7.9}$$
Then $K_t^\#(0)=1$ and $\int_{X_{\mathrm{glob}}}K_t^\#(x,y)\,dy=e^{-f(t)}<1$, and $K_t^\#$ is not a semigroup:
$$K_{t+s}^\#=e^{\,f(t+s)-f(t)-f(s)}\,K_t^\#*K_s^\#\qquad(t,s>0), \tag{7.10}$$
and $f(t+s)-f(t)-f(s)$ is not identically zero; indeed $f$ is not additive on $(0,\infty)$ because $f(t)\to+\infty$ as $t\downarrow0$ while an additive finite function has the form $ct$. More generally, a scalar normalization $c(t)K_t$ is a semigroup iff $c(t)=e^{Ct}$, and then its diagonal at $0$ is $e^{Ct}\Theta_{\mathrm{glob}}(t)\to+\infty$ as $t\downarrow0$, so it can never equal $1$ for all $t$.

**Proof.**
*(i)* The dual of a product of compact abelian groups is the direct sum of the duals; explicitly every continuous character factors through a finite product of finite quotients $\mathbb Z_p/p^{n_p}\mathbb Z_p$, so it is a finite-support tuple. Characters form an ONB by Pontryagin duality (or by density of locally constant functions on the totally disconnected compact group $X_{\mathrm{glob}}$). The multiplier $\lambda_\alpha$ is real and tends to $+\infty$ in the discrete topology of $\mathbb Q/\mathbb Z$: if $\lambda_\alpha(\xi)\le T$, then every nonzero $p$-component has $p^\alpha\le T$, so only primes $p\le T^{1/\alpha}$ occur, and each exponent is bounded by $p^{\alpha n}\le T$. Thus the sublevel set is finite, proving compact resolvent and (7.4). The zero mode is $\xi=0$; any nonzero $\xi$ has a nonzero component with $|\xi_p|_p\ge p$, hence $\lambda_\alpha(\xi)\ge p^\alpha\ge2^\alpha>1$.

*(ii)* At each $p$ we have $0\le\kappa^{(p)}_t(z)\le\Theta_p(t)$ and, by Corollary 3, $\Theta_p(t)-1\le C_{p,\alpha}(1+t^{-1/\alpha})$ but more importantly for fixed $t>0$,
$$\Theta_p(t)-1\le (p-1)e^{-tp^\alpha}\sum_{n\ge0}\left(p e^{-t(p^{2\alpha}-p^\alpha)}\right)^n
\le C_{t,\alpha}\,p e^{-tp^\alpha}\qquad(t\text{ fixed}), \tag{7.11}$$
which is summable over primes (since $x e^{-tx^\alpha}$ decays super-exponentially). Hence $\sum_p(\Theta_p(t)-1)<\infty$ and $\prod_p\Theta_p(t)<\infty$. From (1.1) and $\kappa_t(z)\in(0,\Theta_p(t)]$, we have $|\kappa^{(p)}_t(z)-1|\le\Theta_p(t)-1$; therefore the product $\prod_p\kappa^{(p)}_t(x_p-y_p)$ converges absolutely and uniformly. Continuity follows from uniform convergence of continuous factors; positivity from Theorem 1; the semigroup identity from the local identities and Fubini/Tonelli (all factors nonnegative); normalization from $\int_{X}\prod_p\kappa_p\,d\mu=1$; and the trace from Tonelli:
$$\operatorname{Tr}(e^{-tL_\alpha})=\int_XK_t(x,x)\,d\mu(x)=\prod_p\int_{\mathbb Z_p}\kappa^{(p)}_t(0)\,dx_p=\prod_p\Theta_p(t).$$
The remaining Markov assertions follow as in Theorem 4.

*(iii)* We prove the asymptotic. Put $y:=t^{-1/\alpha}$, $L:=\log y=\frac1\alpha\log(1/t)$. Then $t=y^{-\alpha}$. For a prime $p$, write $z:=p/y$ (so $p=yz$) and
$$\Theta_p(t)=1+\sum_{n\ge1}(1-p^{-1})p^n e^{-y^{-\alpha}p^{\alpha n}}
=1+\sum_{n\ge1}(1-p^{-1})p^n e^{-z^\alpha y^{\alpha(n-1)}}. \tag{7.12}$$
We split the primes into three ranges, with a fixed small $\delta\in(0,1/4)$.

(a) *Small primes* $p\le y^{1/2+\delta}$. By the Chebyshev bound $\pi(y^{1/2+\delta})\le C y^{1/2+\delta}/\log y$. For each such $p$, the sum in (7.12) has at most $N_p:=1+\lceil 2L/\log p\rceil$ terms that are not exponentially small: indeed for $n>2L/\log p$ one has $t p^{\alpha n}=e^{\alpha(n\log p-L)}\ge e^{\alpha L}=y^\alpha$, so the tail is bounded by $\sum_{n>N_p}p^n e^{-y^\alpha}\le C_p y^2 e^{-y^\alpha}$. For $n\le N_p$, $p^n\le e^{2L}=y^2$ and the number of terms is $\le1+2L/\log 2\le CL$, so $\Theta_p(t)\le1+CLy^2+Cy^2e^{-y^\alpha}\le C'y^3$ for $y$ large, uniformly in $p\le y^{1/2+\delta}$; hence $\log\Theta_p(t)\le C''L$ uniformly. Therefore
$$\sum_{p\le y^{1/2+\delta}}\log\Theta_p(t)
\le C_\delta\,y^{1/2+\delta}\frac{L}{\log y}=O_\delta(y^{1/2+\delta})=o(y). \tag{7.13}$$

(b) *Large primes* $p>y^{1+\varepsilon}$ (take $\varepsilon=1$). Here $z=p/y>y$. For $z\ge y$ the higher-$n$ terms in (7.12) are negligible compared with $n=1$, so $\log\Theta_p(t)\le\Theta_p(t)-1\le C\sum_{n\ge1}p^n e^{-z^\alpha y^{\alpha(n-1)}}\le C' p e^{-z^\alpha}$. Therefore, by the prime-number theorem (or even the trivial bound $\pi(x)\le x$),
$$\sum_{p>y^2}\log\Theta_p(t)\le C'\sum_{p>y^2}p e^{-(p/y)^\alpha}\le C''\int_{y^2}^\infty x e^{-(x/y)^\alpha}\,dx=C''y^2\int_y^\infty u e^{-u^\alpha}\,du=o(y),$$
since after substituting $v=u^\alpha$ the last integral is $O(y^{2-\alpha}e^{-y^\alpha})$. This is $o(y)$ and in fact $o(yL^{1/\alpha})$.

(c) *Main range* $y^{1/2+\delta}<p\le y^{1+\varepsilon}$. Here $n=1$ dominates. Indeed, for $n\ge2$,
$$t p^{\alpha n}=y^{-\alpha}(yz)^{\alpha n}=y^{\alpha(n-1)}z^{\alpha n}\ge y^{\alpha}z^{2\alpha}\ge y^{2\alpha\delta},$$
so the ratio of the $n\ge2$ tail to the $n=1$ term is bounded by $O(p e^{-t(p^{2\alpha}-p^\alpha)})=O(e^{-c_\delta y^{2\alpha\delta}})$ uniformly in the range, and summing over primes gives $o(y)$. Also $p-1=p(1+O(1/p))$, so uniformly in the range
$$\log\Theta_p(t)=\log\bigl(1+y z e^{-z^\alpha}\bigr)+O(e^{-c_\delta y^{2\alpha\delta}})+O(1/(yz)). \tag{7.14}$$
By the prime number theorem with the classical de la Vallée Poussin error term $\pi(x)=\operatorname{Li}(x)+O(xe^{-c\sqrt{\log x}})$ and partial summation (the function $z\mapsto\log(1+y z e^{-z^\alpha})$ has total variation $O(L)$ on the range), the sum over primes is
$$\sum_{y^{1/2+\delta}<p\le y^{1+\varepsilon}}\log\Theta_p(t)
=y\int_{y^{-1/2+\delta}}^{y^\varepsilon}^{\!\!\!\!\!\!\!\!\!\!}\frac{\log(1+y z e^{-z^\alpha})}{\log(yz)}\,dz\,(1+o(1))+o(y). \tag{7.15}$$
(We absorb the endpoint errors and the replacement $p-1$ by $p$ into $o(y)$.) Extend the integral to $(0,\infty)$; the contribution from $z\le y^{-1/2+\delta}$ is $O(y^{1/2+\delta})=o(y)$ (the part $z\le1/y$, where $\log(yz)$ has a harmless integrable singularity, contributes $O(1)$), and from $z\ge y^\varepsilon$ is $o(y)$ as in (b). Thus
$$\log\Theta_{\mathrm{glob}}(t)=y\int_0^\infty\frac{\log(1+y z e^{-z^\alpha})}{\log(yz)}\,dz+o(y). \tag{7.16}$$
Set $z=z_y u$ with $z_y:=L^{1/\alpha}=(\log y)^{1/\alpha}$. Then
$$y z e^{-z^\alpha}=y z_y u\,e^{-L u^\alpha}=z_y u\,y^{\,1-u^\alpha},\qquad
\log(yz)=L+\log z_y+\log u.$$
For fixed $u\in(0,1)$, the numerator equals $(1-u^\alpha)L+O(\log L)$ and the denominator $L+O(\log L)$, so the integrand tends to $1-u^\alpha$; for $u>1$ it tends to $0$. Since the integrand is bounded by $1$ on $(0,1)$ and by $z_y u e^{-c L u^\alpha}$ on $(1,\infty)$ (integrable), dominated convergence gives
$$\frac{1}{z_y}\int_0^\infty\frac{\log(1+y z e^{-z^\alpha})}{\log(yz)}\,dz
\longrightarrow\int_0^1(1-u^\alpha)\,du=\frac{\alpha}{\alpha+1}.$$
Therefore
$$\log\Theta_{\mathrm{glob}}(t)\sim y\,z_y\,\frac{\alpha}{\alpha+1}
=\frac{\alpha}{\alpha+1}\,t^{-1/\alpha}\bigl(\log y\bigr)^{1/\alpha}
=\frac{\alpha^{1-1/\alpha}}{\alpha+1}\,t^{-1/\alpha}\bigl(\log(1/t)\bigr)^{1/\alpha},$$
which is (7.7).

*(iv)* Let $T$ be large and $y:=T^{1/(\alpha+1)}$. For every subset $S$ of the primes $p\le y$, let $\xi_S\in\mathbb Q/\mathbb Z$ be the element with $p$-component $1/p$ for $p\in S$ and $0$ otherwise. Then $|\xi_p|_p=p$ for $p\in S$, so
$$\lambda_\alpha(\xi_S)=\sum_{p\in S}p^\alpha\le \sum_{p\le y}p^\alpha\le y^\alpha\pi(y)\le y^{\alpha+1}=T.$$
The map $S\mapsto\xi_S$ is injective, so the characters $\xi_S$ are distinct; in fact the eigenvalue at $\xi_S$ has multiplicity $\prod_{p\in S}(p-1)\ge1$. By Chebyshev's lower bound $\pi(y)\ge c_0 y/\log y$ ($y\ge2$),
$$N(T):=\#\{\xi\in\mathbb Q/\mathbb Z:\lambda_\alpha(\xi)\le T\}\ge 2^{\pi(y)}
\ge \exp\!\left(c_0\,\frac{T^{1/(\alpha+1)}}{\log T}\right). \tag{7.17}$$
For any $\sigma>0$, summing over dyadic blocks $T=2^k$ and using (7.17) gives
$$\sum_{\xi\ne0}\lambda_\alpha(\xi)^{-\sigma}
=\sum_{k\ge1}\sum_{2^{k-1}<\lambda_\alpha(\xi)\le 2^k}\lambda_\alpha(\xi)^{-\sigma}
\ge \sum_{k\ge1}2^{-k\sigma}\bigl(N(2^k)-N(2^{k-1})\bigr)=\infty,$$
because $N(2^k)$ grows faster than any power of $2^k$ (indeed $(N(2^k)-N(2^{k-1}))/N(2^k)\to1$). For $\Re s=\sigma\le0$, $|\lambda_\alpha(\xi)^{-s}|=\lambda_\alpha(\xi)^{-\sigma}\ge1$ does not tend to $0$, so the series diverges as well.

*(v)* Formula (7.10) follows by multiplying the local Chapman--Kolmogorov identities and the definition of $K^\#$. The mass is $\int K_t^\#(x,y)dy=\prod_p\Theta_p(t)^{-1}=e^{-f(t)}<1$. If $K^\#_{t+s}=K^\#_t*K^\#_s$ for all $t,s>0$, then (7.10) gives $f(t+s)=f(t)+f(s)$ for all $t,s>0$. A measurable additive function on $(0,\infty)$ is linear, $f(t)=ct$ with $c\in\mathbb R$, contradicting (7.7) (or the weaker lower bound $f(t)\ge c't^{-1/\alpha}$ from (7.13) and the main range) as $t\downarrow0$. The scalar case is immediate: $c(t+s)K_{t+s}=c(t)c(s)K_t*K_s=c(t)c(s)K_{t+s}$ forces $c(t+s)=c(t)c(s)$, hence $c(t)=e^{Ct}$, and then $c(t)K_t(0)=e^{Ct+f(t)}\to\infty$ as $t\downarrow0$. $\square$

**Remark 7.1 (contrast with the additive adelic quotient).** For the compact group $\mathbb A_{\mathbb Q}/\mathbb Q$ of [smxveokvc/m8], the dual is $\mathbb Q$ and the product formula forces the naive product energy to collapse; the operator there requires non-idele weights $c_p=p^{-\alpha}$ and has counting function beating every power, with spectral zeta divergent for all positive $s$ ([smxveokvc/m8, Thm. 4.1]). Theorem 7 is a different compactification: $X_{\mathrm{glob}}=\prod_p\mathbb Z_p$, dual $\mathbb Q/\mathbb Z$, with *unit* local p-adic KK operators at every prime. It confirms the same structural verdict (super-polynomial density of states, no half-plane of convergence of the spectral zeta) in the genuinely product-of-local-KK-circles setting; the mechanism here is the product of local shell multiplicities $(p-1)p^{n-1}$ over infinitely many primes. Unlike [smxveokvc/m8], the heat semigroup here exists canonically as a product of probability kernels and is trace class for every $t>0$.

---

## 6. Including the archimedean circle: $X_{\mathrm{ad}}$

Let $R>0$ and let $\Delta_R$ be the Laplacian on the real circle $\mathbb R/2\pi R\mathbb Z$ with eigenvalues $k^2/R^2$ ($k\in\mathbb Z$) and heat trace
$$\Theta_R(t)=\sum_{k\in\mathbb Z}e^{-t k^2/R^2}
=R\sqrt{\frac{\pi}{t}}\sum_{n\in\mathbb Z}e^{-\pi^2R^2n^2/t}. \tag{8.1}$$
Define the compact group
$$X_{\mathrm{ad}}:=(\mathbb R/2\pi R\mathbb Z)\times X_{\mathrm{glob}},\qquad
L_{\alpha,R}:=\Delta_R\otimes 1+1\otimes L_\alpha. \tag{8.2}$$
Its dual is $\mathbb Z\oplus\mathbb Q/\mathbb Z$.

**Theorem 8 (archimedean$\times p$-adic product).** $L_{\alpha,R}$ is nonnegative self-adjoint with compact resolvent and strictly positive heat kernel
$$K_t^{\mathrm{ad}}((x,y),(x',y'))=K_t^{(R)}(x,x')\prod_p\kappa^{(p)}_t(y_p-y'_p), \tag{8.3}$$
and
$$\boxed{\ \Theta_{\mathrm{ad}}(t):=\operatorname{Tr}(e^{-tL_{\alpha,R}})
=\Theta_R(t)\,\Theta_{\mathrm{glob}}(t)<\infty\qquad(t>0)\ }. \tag{8.4}$$
As $t\downarrow0$,
$$\boxed{\ \log\Theta_{\mathrm{ad}}(t)
=\frac{\alpha^{1-1/\alpha}}{\alpha+1}\,t^{-1/\alpha}\bigl(\log(1/t)\bigr)^{1/\alpha}
+\frac12\log\frac{\pi R^2}{t}+o\!\left(t^{-1/\alpha}\bigl(\log(1/t)\bigr)^{1/\alpha}\right)\ }. \tag{8.5}$$
The spectral zeta $\sum_{(k,\xi)\ne(0,0)}(k^2/R^2+\lambda_\alpha(\xi))^{-s}$ diverges for every $s\in\mathbb C$. The semigroup is a trace-class Markov semigroup; normalized infinite tensor products fail to be semigroups exactly as in Theorem 7(v).

**Proof.** The dual of the product is $\mathbb Z\oplus\mathbb Q/\mathbb Z$; the eigenvalues are $k^2/R^2+\lambda_\alpha(\xi)$, which tend to $+\infty$ in the discrete topology. Positivity and product kernel follow from the local kernels; trace factorization from (7.6); (8.5) from (7.7) and $\log\Theta_R(t)=\frac12\log(\pi R^2/t)+O(e^{-c/t})$ as $t\downarrow0$ from (8.1). Divergence of the spectral zeta follows because the modes $k=0$ already give (7.8), and the sum over $(k,\xi)$ dominates it. $\square$

**Remark 8.1 (what this global framework does and does not contain).**
1. It contains the archimedean circle and every compact $p$-adic KK circle as exact local factors, with sum-energy spectrum; the heat kernel factors exactly.
2. It is *not* $\mathbb A_{\mathbb Q}/\mathbb Q$ (whose dual is $\mathbb Q$ and where the product formula collapses; [smxveokvc/m8]) and it is *not* the multiplicative idele class group $C_{\mathbb Q}^1$ (whose dual is primitive Dirichlet characters; [smxvenfuf/m3]). Its dual is the torsion group $\mathbb Z\oplus\mathbb Q/\mathbb Z$.
3. The price of taking all primes with unit local operators is severe: the global heat trace has an essential singularity at $t=0$, the eigenvalue counting function grows super-polynomially (already from (7.17)), and no spectral zeta half-plane exists. Thus "adelic unification by unrestricted tensor product" is mathematically canonical as a semigroup, but analytically non-tempered.
4. The archimedean **prime-restricted** tower is not a local factor of a compact abelian group: the set $\{\pm p:p\text{ prime}\}$ is not a subgroup of $\mathbb Z$. The prime-restricted series $2R^{2s}P(2s)$ is the spectral zeta of the restriction of $\Delta_R$ to the reducing subspace $\overline{\operatorname{span}}\{e^{ipx}:p\text{ prime}\}\subset L^2(S^1_R)$, not of a Laplacian on a compact circle with dual subgroup; assigning eigenvalue $0$ to composite modes would give infinite multiplicity zero, and assigning $+\infty$ would leave the domain of a self-adjoint operator on all of $L^2$.

---

## 7. Certified computations

The complete script is [`scripts/m4_checks.py`](scripts/m4_checks.py); its saved output is [`outputs/m4_checks.txt`](outputs/m4_checks.txt). It runs in about 40 seconds with `mpmath` at 50 decimal digits and exact integer dynamic programming for $N(T)$. The main checks are:

1. **Theorem 1 vs [m2] formula.** Over $p\in\{2,3,5\}$, $\alpha\in\{\frac12,1,\frac32,2\}$, $t\in\{10^{-3},0.01,0.1,1,10\}$, $m\in\{0,1,2,4,8,20\}$:
   $$\max|\kappa_t^{\mathrm{sum}}-\kappa_t^{\mathrm{m2}}|=5.61\cdot10^{-45},\qquad
   \max|\sum_{r\ge0}\cdots-\Theta_p(t)|=2.19\cdot10^{-47}.$$
   Positivity held at every grid point.
2. **Theorem 2 bounds.** Over the larger grid $p\in\{2,3,5,7\}$, $\alpha\in\{0.25,0.5,1,1.5,2,3\}$, $t\in\{10^{-8},\dots,10^4\}$, $m\in\{0,\dots,11,20,50,100\}$:
   $$\min\frac{\kappa_t(z)}{\Phi(t,z)}=0.1428\ldots,\qquad
   \max\frac{\kappa_t(z)}{\Phi(t,z)}=17.31\ldots,$$
   $$\min\frac{\kappa_t(z)}{\Psi(t,z)}=0.1373\ldots,\qquad
   \max\frac{\kappa_t(z)}{\Psi(t,z)}=343.0\ldots.$$
   The extrema depend on $p,\alpha$ exactly as the constants $c_{p,\alpha},C_{p,\alpha}$ in (2.3)--(2.4) are allowed to; no uniformity in $p,\alpha$ is claimed.
3. **Corollary 3.** $\Theta_p(t)/(1+t^{-1/\alpha})\in[0.2,4]$ on the checked grid; the exact mixing identity
   $$\max_{m\ge0}|\kappa_t(m)-1|=\Theta_p(t)-1$$
   was verified, and $(\Theta_p(t)-1)/e^{-tp^\alpha}\to p-1$ as $t\to\infty$ (e.g. $p=3$, $\alpha=2$, $t=10$: ratio $2.000000000000$).
4. **Theorem 5.** The jump-kernel identity $K_\alpha(z)=-J(z)$ held to $9.2\cdot10^{-41}$ over the grid; the Dirichlet energy of a character of exact order $p^n$ computed from the shell sum of $K_\alpha$ agreed with $p^{\alpha n}$ to $8.8\cdot10^{-47}$ for $p\in\{2,3,5\}$, $\alpha\in\{0.5,1,2\}$, $n\in\{1,2,3,5\}$.
5. **Theorem 6.** Numerical integration of $\int_0^\infty(\kappa_t(z)-1)dt$ against (6.2) over $p\in\{2,3\}$, $\alpha\in\{0.5,1,1.5,2\}$, $m\in\{0,1,2,5\}$ had maximal error $4.3\cdot10^{-50}$. At $z=0$ and $\alpha>1$, the integral matched (6.3) to $<2\cdot10^{-16}$ for $\alpha=1.5$ and $<4\cdot10^{-25}$ for $\alpha\in\{2,3\}$ (quadrature limited).
6. **Theorem 7(iii) asymptotic.** Sample values of $\log\Theta_{\mathrm{glob}}(t)$ divided by the predicted leading term $C_\alpha t^{-1/\alpha}(\log(1/t))^{1/\alpha}$, $C_\alpha=\alpha^{1-1/\alpha}/(\alpha+1)$:

   | $\alpha$ | $t$ | primes used | ratio |
   |---:|---:|---:|---:|
   | 2 | $10^{-5}$ | $p\le 5\cdot10^4$ | 1.0704 |
   | 2 | $10^{-6}$ | $p\le 5\cdot10^4$ | 1.0645 |
   | 2 | $10^{-7}$ | $p\le 5\cdot10^4$ | 1.0595 |
   | 2 | $10^{-8}$ | $p\le 5\cdot10^4$ | 1.0547 |
   | 1 | $10^{-3}$ | $p\le 2\cdot10^6$ | 1.2900 |
   | 1 | $10^{-4}$ | $p\le 2\cdot10^6$ | 1.2389 |
   | 1 | $10^{-5}$ | $p\le 2\cdot10^6$ | 1.2046 |

   The ratio approaches $1$ slowly (logarithmic corrections), consistent with (7.7).
7. **Theorem 7(iv) counting.** Exact dynamic programming gives (including the zero mode)
   $$N(100)=504,\quad N(1000)=47\,218\,872,\quad N(10^4)=3.166297433\cdot10^{19}\quad(\alpha=2),$$
   $$N(200)=1.815917406\cdot10^{15},\quad N(2000)=8.339250313\cdot10^{76}\quad(\alpha=1),$$
   already showing faster-than-power growth; the rigorous lower bound (7.17) is proved independently of the numerical values. The weighted partial sums $\sum_{0<\lambda\le T}\lambda^{-1/2}$ grow from $59.3$ ($T=100$, $\alpha=2$) to $3.26\cdot10^{17}$ ($T=10^4$, $\alpha=2$).
8. **Theorem 7(v).** Samples of $\Theta_p(t+s)/(\Theta_p(t)\Theta_p(s))$ are all $\ne1$ (e.g. $p=2$, $\alpha=1$, $t=s=0.5$: $0.399152\ldots$; $p=5$, $\alpha=2$, $t=s=0.5$: $0.999970\ldots$), confirming non-multiplicativity of $f$.

---

## 8. Ledger: proved / computed / open

### Proved (rigorous, self-contained given [m2])

* **Theorem 1:** summatory positivity representation of the local heat kernel; strict positivity on $\mathbb Z_p\times\mathbb Z_p$.
* **Theorem 2:** sharp two-sided off-diagonal bounds in the forms $\Phi$ and $\Psi$ (uniform in $t>0,z\in\mathbb Z_p$, constants depending only on $p,\alpha$).
* **Corollary 3:** trace comparability $\Theta_p(t)\asymp1+t^{-1/\alpha}$; spectral dimension $2/\alpha$; exact $L^2$ gap $p^\alpha$, exact pointwise mixing profile $\Theta_p(t)-1$, asymptotic $(p-1)e^{-tp^\alpha}$.
* **Theorem 4:** Feller/Markov semigroup, irreducibility, reversibility, uniqueness of invariant Haar probability.
* **Proposition 4.1:** exact finite-level ball occupancy and Kac return time.
* **Theorem 5:** exact jump kernel $K_\alpha(z)$ and Dirichlet form; principal-value generator.
* **Theorem 6:** exact potential/Green kernel and phase transition at $\alpha=1$.
* **Theorem 7:** compact adelic product $X_{\mathrm{glob}}=\widehat{\mathbb Z}$: spectrum/compact resolvent, product trace-class Markov kernel, exact small-$t$ asymptotic (7.7), spectral-zeta divergence for all $s\in\mathbb C$, and normalized-tensor-product obstruction.
* **Theorem 8:** archimedean$\times p$-adic compact product: product heat trace, small-$t$ law, spectral-zeta divergence.
* **Remark 8.1:** structural no-go for realizing the prime-restricted archimedean tower as a compact-group local model.

### Computed / certified

* All checks listed in §7; full output in [`outputs/m4_checks.txt`](outputs/m4_checks.txt). High-precision identity checks pass at $10^{-40}$ or better; rigorous tail bounds from Corollary 3 control the prime truncations, and the counting values are exact integers.
* The small-$t$ asymptotic ratios are numerical evidence for the proved $o(1)$ statement; the proof of (7.7) is analytic (PNT).

### Open / not attempted

1. **Sharp constant in the off-diagonal bounds.** The constants $c_{p,\alpha},C_{p,\alpha}$ in Theorem 2 are explicit in the proof but not optimized; the numerical extrema (§7.2) indicate a factor of order $10$–$300$ depending on $\alpha$.
2. **Exact logarithmic counting asymptotic for $N(T)$.** From (7.7) a Tauberian/saddle argument suggests $\log N(T)\asymp T^{2/(\alpha+2)}(\log T)^{-\alpha/(\alpha+2)}$; we prove only the super-polynomial lower bound (7.17) and do not carry out the Tauberian upper/lower equivalence.
3. **Variable exponents $\alpha_p$.** The product construction extends to a sequence $\alpha_p>0$ with, say, $\inf_p\alpha_p>0$ (the proofs of Theorem 7 adapt verbatim), but the critical case $\inf\alpha_p=0$ is not analyzed.
4. **Hitting times and capacity.** Theorem 6 gives the potential kernel and Proposition 4.1 gives the Kac mean return time to a ball; exact capacities and expected hitting times from deterministic starting points are not computed.
5. **Renormalized products / meromorphic zeta.** The spectral zeta of $L_\alpha$ diverges identically; whether a canonical renormalization exists is a separate problem, not claimed here.
6. **Prime-restricted archimedean heat trace.** Not a local compact-group factor (Remark 8.1); its detailed relation to the product model is not pursued here.

---

## References

* [m2] `.ultramath/smxvenfuf/m2/report.md`, swarm `smxvenfuf`, member m2 (accepted): compact $p$-adic circle, Vladimirov Laplacian, exact spectrum/trace/kernel, spectral zeta, finite levels, p-adic interpolation obstruction.
* [m3] `.ultramath/smxvenfuf/m3/report.md`: multiplicative adelic KK on $C_{\mathbb Q}^1$.
* [m8] `.ultramath/smxveokvc/m8/report.md`: additive adelic quotient $\mathbb A_{\mathbb Q}/\mathbb Q$, product-formula mass theorem, spectral-zeta divergence, Poisson trace formula.
* Dossier inputs: `results/kk_findings/primetower_deep_dive/report.md`, `results/prime_tower_deep_dive.md`.
