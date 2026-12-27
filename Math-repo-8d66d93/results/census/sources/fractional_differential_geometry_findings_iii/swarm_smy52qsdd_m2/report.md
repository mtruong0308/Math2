# Sharp higher-dimensional threshold for the intrinsic Gagliardo energy on $[0,1]^m$

**Member:** `m2` (swarm `smy52qsdd`, direction `d9`)  
**Status:** complete, self-contained theorem and proof, with deterministic symbolic/numerical corroboration in `verify.py` / `verify_output.txt`. No literature-priority claim is made. The separation of classical, archived and new inputs is in `sources.md`.

---

## 0. Result in one paragraph

Let $m\ge 2$, $0<\alpha<1$, $1\le p<\infty$, and let $(X,d)$ be a metric space. For a continuous map $\gamma:[0,1]^m\to X$ define the intrinsic $m$-dimensional Gagliardo energy
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma)
 :=\int_{[0,1]^m}\!\!\int_{[0,1]^m}
 \frac{d(\gamma(x),\gamma(y))^p}{|x-y|^{m+\alpha p}}\,dx\,dy ,
 \qquad [\gamma]_{\alpha,p}:=\mathcal E^{(m)}_{\alpha,p}(\gamma)^{1/p},
$$
with the diagonal integrand declared $0$, and define the atomic cost $\rho^{(m)}_{\alpha,p}(x,y)$ as the infimum of $[\gamma]_{\alpha,p}$ over continuous $\gamma$ with $\gamma(0,\dots,0)=x$ and $\gamma(1,\dots,1)=y$. We prove the sharp threshold
$$
\boxed{\ \alpha p>m\ }
$$
for non-degeneracy on every nontrivial geodesic space. In the supercritical regime $\alpha p>m$ we prove a cube fractional Morrey inequality with the exact exponent $\theta=\alpha-m/p$ and an explicit constant, deduce coercivity, existence of minimizers, and a chain metric $D^{(m)}_{\alpha,p}$ bi-Lipschitz equivalent to $d$ with explicit constants. In the subcritical regime $\alpha p<m$ an explicit radial transition layer gives energy $O(\varepsilon^{m-\alpha p})\to0$. On the critical line $\alpha p=m$ an explicit radial-logarithmic profile gives energy $O((\log(R/\varepsilon))^{1-p})\to0$ (with an exact asymptotic on the two-dimensional ball in the supplementary result of Section 4), so the atomic cost collapses even at the threshold. The Morrey exponent $\theta$ is sharp: no $\beta>\theta$ admits a uniform constant. This settles the higher-dimensional parameter-domain part of Part VI's open point 4 in `results/fractional_differential_geometry_findings.tex`, which left $m\ge2$ open.

---

## 1. Setting, notation, and relation to the archive

We work on the Euclidean cube $Q:=[0,1]^m\subset\mathbb R^m$, $m\ge2$, with its Euclidean norm $|x-y|$. Set
$$
\mathbf 0:=(0,\dots,0),\qquad \mathbf e:=(1,\dots,1),\qquad |\mathbf e|=\sqrt m=:R .
$$
Let $\sigma_{m-1}:=2\pi^{m/2}/\Gamma(m/2)$ be the surface area of the unit sphere $S^{m-1}$ and $\omega_m:=\pi^{m/2}/\Gamma(m/2+1)$ the volume of the unit ball $B_1\subset\mathbb R^m$; recall $\sigma_{m-1}=m\omega_m$.

For a metric space $(X,d)$, a continuous map $\gamma:Q\to X$ has energy as in Section 0. There is no hypothesis that $X$ be Riemannian; only the metric enters. The diagonal is a null set, so the value of the integrand there is irrelevant.

The atomic cost is
$$
\rho^{(m)}_{\alpha,p}(x,y)
 :=\inf\Bigl\{[\gamma]_{\alpha,p}:\ \gamma\in C(Q,X),\ \gamma(\mathbf 0)=x,\ \gamma(\mathbf e)=y,\ [\gamma]_{\alpha,p}<\infty\Bigr\},
$$
with $\rho^{(m)}_{\alpha,p}(x,x):=0$, and the chain metric is
$$
D^{(m)}_{\alpha,p}(x,y)
 :=\inf\Bigl\{\sum_{j=1}^N\rho^{(m)}_{\alpha,p}(x_{j-1},x_j):
 N\ge1,\ x=x_0,\dots,x_N=y\Bigr\}.
$$
For $m=1$ this is exactly the setting of Part VI of the archived volume and of the accepted follow-up `swarm_smy518nlu_m4`; the value $\alpha p=1$ and the one-dimensional Morrey exponent $\alpha-1/p$ were settled there. The present report treats $m\ge2$ and does not re-prove the $m=1$ results. Our proofs are self-contained and use only Hölder's inequality, the definition of the energy, and elementary Beta/Gamma integrals.

---

## 2. Main theorem

Throughout, put
$$
q:=p(1-\alpha)>0,\qquad \theta:=\alpha-\frac{m}{p}.
$$

### Theorem 1 (supercritical regime $\alpha p>m$)

Assume $m\ge2$, $0<\alpha<1$, $1\le p<\infty$, and $\alpha p>m$. Then $p>m\ge2$, hence $p>1$, and $\theta=\alpha-m/p\in(0,1)$. Define
$$
B_{m,\alpha,p}:=2^{m/p}\bigl(1-2^{-m}\bigr)^{1-1/p}m^{\frac{m+\alpha p}{2p}},
\qquad
C_{m,\alpha,p}:=\frac{2^{1+\theta}B_{m,\alpha,p}}{1-2^{-\theta}},
\tag{1}
$$
and
$$
I_{m,\alpha,p}:=\int_{\mathbb R^{m-1}}(1+|w|^2)^{-\frac{m+\alpha p}{2}}\,dw
 =\pi^{\frac{m-1}{2}}\frac{\Gamma\bigl(\frac{\alpha p+1}{2}\bigr)}{\Gamma\bigl(\frac{m+\alpha p}{2}\bigr)}<\infty .
\tag{2}
$$
Then:

1. **Cube fractional Morrey inequality.** For every continuous vector-valued $u:[0,1]^m\to\mathbb R^d$ of finite energy $[u]_{\alpha,p}:=(\iint_Q |u(x)-u(y)|^p|x-y|^{-m-\alpha p}dxdy)^{1/p}$ and all $x,y\in Q$,
   $$
   |u(x)-u(y)|\le C_{m,\alpha,p}\,[u]_{\alpha,p}\,|x-y|^{\theta}.
   \tag{3}
   $$
2. **Metric-space coercivity.** For every continuous $\gamma:Q\to X$ of finite energy and all $x,y\in Q$,
   $$
   d(\gamma(x),\gamma(y))
   \le C_{m,\alpha,p}\,[\gamma]_{\alpha,p}\,|x-y|^{\theta}.
   \tag{4}
   $$
   In particular,
   $$
   \rho^{(m)}_{\alpha,p}(x,y)\ge
   \frac{1}{C_{m,\alpha,p}\,m^{\theta/2}}\,d(x,y).
   \tag{5}
   $$
3. **Upper bound and chain metric.** If $X$ is a geodesic metric space, then
   $$
   \rho^{(m)}_{\alpha,p}(x,y)\le
   \left(\frac{2I_{m,\alpha,p}}{q(q+1)}\right)^{1/p}d(x,y),
   \tag{6}
   $$
   and $D^{(m)}_{\alpha,p}$ is a metric on $X$ bi-Lipschitz equivalent to $d$:
   $$
   \frac{d(x,y)}{C_{m,\alpha,p}m^{\theta/2}}
   \le D^{(m)}_{\alpha,p}(x,y)
   \le \left(\frac{2I_{m,\alpha,p}}{q(q+1)}\right)^{1/p}d(x,y).
   \tag{7}
   $$
4. **Existence of minimizers.** If in addition $X$ is compact (or proper), then for all $x,y\in X$ the infimum defining $\rho^{(m)}_{\alpha,p}(x,y)$ is attained by a continuous map $\gamma:Q\to X$.
5. **Sharpness of the exponent.** For every $\beta>\theta$ there is no finite constant $C$ such that $|u(x)-u(y)|\le C[u]_{\alpha,p}|x-y|^\beta$ holds for all continuous finite-energy $u:Q\to\mathbb R$ and all $x,y\in Q$.

### Theorem 2 (subcritical collapse, $\alpha p<m$)

Assume $m\ge2$, $0<\alpha<1$, $1\le p<\infty$, and $\alpha p<m$. Then on every nontrivial geodesic space,
$$
\rho^{(m)}_{\alpha,p}(x,y)=0,\qquad D^{(m)}_{\alpha,p}(x,y)=0
\qquad\text{for all }x,y\in X.
\tag{8}
$$
More precisely, for every $x\ne y$, every minimizing geodesic segment $\sigma:[0,1]\to X$ from $x$ to $y$ of length $L=d(x,y)$, every $\varepsilon\in(0,\sqrt m/2)$, the continuous radial profile
$$
f_\varepsilon(z):=
\begin{cases}
0,& |z|\le\varepsilon,\\[1mm]
\dfrac{|z|}{\varepsilon}-1,& \varepsilon<|z|<2\varepsilon,\\[1mm]
1,& |z|\ge2\varepsilon,
\end{cases}
\tag{9}
$$
satisfies $f_\varepsilon(\mathbf 0)=0$, $f_\varepsilon(\mathbf e)=1$ (because $|\mathbf e|=\sqrt m>2\varepsilon$) and
$$
\mathcal E^{(m)}_{\alpha,p}(\sigma\circ f_\varepsilon)
\le L^p\,\frac{2^{m+1}\omega_m\sigma_{m-1}}{\alpha q}\;\varepsilon^{\,m-\alpha p}\longrightarrow0
\qquad(\varepsilon\downarrow0).
\tag{10}
$$

### Theorem 3 (critical collapse, $\alpha p=m$)

Assume $m\ge2$, $0<\alpha<1$ and $\alpha p=m$; thus $p=m/\alpha>m\ge2$ and $p>1$. Put $R:=\sqrt m$. For $0<\varepsilon<R/e$ define
$$
L_\varepsilon:=\log\frac{R}{\varepsilon}>1,
\qquad
f_\varepsilon(z):=
\begin{cases}
0,& |z|\le\varepsilon,\\[1mm]
\dfrac{\log(|z|/\varepsilon)}{L_\varepsilon},& \varepsilon<|z|\le R .
\end{cases}
\tag{11}
$$
Then $f_\varepsilon$ is continuous on $Q$ (since $|z|\le R$ on $Q$), with $f_\varepsilon(\mathbf 0)=0$ and $f_\varepsilon(\mathbf e)=1$. Define
$$
\begin{aligned}
S^{(1)}_{m,p}&:=\sum_{k=1}^{\infty}2^{-mk}(k+1)^p,
&
S^{(2)}_{m,p}&:=\sum_{d=2}^{\infty}2^{-md}(d+1)^p,\\
I_{m,p}&:=\int_{B_4\times B_4}|U-V|^{p-2m}\,dU\,dV\in(0,\infty),
&
C^{\log}_{m,p}&:=\Bigl(3I_{m,p}+2\omega_m^2 2^{3m}(\log2)^p S^{(1)}_{m,p}\Bigr)
 +\frac{3I_{m,p}+2\omega_m^2 2^{4m}(\log2)^p S^{(2)}_{m,p}}{\log2}.
\end{aligned}
\tag{12}
$$
Then for every minimizing geodesic segment $\sigma$ from $x$ to $y$ of length $L=d(x,y)$,
$$
\mathcal E^{(m)}_{\alpha,p}(\sigma\circ f_\varepsilon)
\le L^p\,C^{\log}_{m,p}\;L_\varepsilon^{\,1-p}
=L^p C^{\log}_{m,p}\left(\log\frac{\sqrt m}{\varepsilon}\right)^{1-p}\longrightarrow0
\qquad(\varepsilon\downarrow0).
\tag{13}
$$
Consequently $\rho^{(m)}_{\alpha,p}(x,y)=0$ and $D^{(m)}_{\alpha,p}(x,y)=0$ for all $x,y$ in every nontrivial geodesic space.

### Corollary (sharp threshold)

For a nontrivial geodesic metric space $(X,d)$ and $m\ge2$:
- if $\alpha p>m$, then $\rho^{(m)}_{\alpha,p}$ is positive, finite, symmetric and satisfies the two-sided bounds (5)–(6), and $D^{(m)}_{\alpha,p}$ is a metric bi-Lipschitz equivalent to $d$;
- if $\alpha p\le m$, then $\rho^{(m)}_{\alpha,p}\equiv0$ and $D^{(m)}_{\alpha,p}\equiv0$.

Thus $\alpha p>m$ is necessary and sufficient for a non-degenerate intrinsic fractional path structure with the fixed clock cube $[0,1]^m$.

---

## 3. Proofs

### 3.1. Proof of Theorem 1: dyadic cube Morrey inequality

We first prove (3). Let $Q_0\subset Q$ be a cube of side $\ell$, with sides parallel to the coordinate axes; it is divided into $2^m$ closed children of side $\ell/2$. Fix one child $Q'$. Write
$$
A:=|Q'|=2^{-m}\ell^m,\qquad
B:=|Q\setminus Q'|=(1-2^{-m})\ell^m,\qquad A+B=\ell^m,
$$
and denote by $\bar u_E:=|E|^{-1}\int_E u$ the average over a measurable set $E$. Since
$\bar u_{Q_0}=2^{-m}\bar u_{Q'}+(1-2^{-m})\bar u_{Q_0\setminus Q'}$, we have
$$
|\bar u_{Q'}-\bar u_{Q_0}|
 \le (1-2^{-m})\,|\bar u_{Q'}-\bar u_{Q_0\setminus Q'}|.
\tag{14}
$$
For $x\in Q'$ and $y\in Q_0\setminus Q'$ one has $|x-y|\le\operatorname{diam}(Q_0)=\sqrt m\,\ell$. Therefore, writing $p'=p/(p-1)$ and using Hölder's inequality on $Q'\times(Q_0\setminus Q')$,
$$
\begin{aligned}
|\bar u_{Q'}-\bar u_{Q_0\setminus Q'}|
&\le \frac1{AB}\int_{Q'}\int_{Q_0\setminus Q'}|u(x)-u(y)|\,dx\,dy\\
&\le \frac{(\sqrt m\,\ell)^{\frac{m+\alpha p}{p}}}{AB}
 \int_{Q'}\int_{Q_0\setminus Q'}|u(x)-u(y)|\,|x-y|^{-\frac{m+\alpha p}{p}}dx\,dy\\
&\le \frac{(\sqrt m\,\ell)^{\frac{m+\alpha p}{p}}}{AB}
 (AB)^{1-\frac1p}\,[u]_{\alpha,p}\\
&=(\sqrt m\,\ell)^{\frac{m+\alpha p}{p}}(AB)^{-\frac1p}[u]_{\alpha,p}.
\end{aligned}
$$
Now $AB=2^{-m}(1-2^{-m})\ell^{2m}$, so $(AB)^{-1/p}=2^{m/p}(1-2^{-m})^{-1/p}\ell^{-2m/p}$. The power of $\ell$ is
$$
\frac{m+\alpha p}{p}-\frac{2m}{p}=\alpha-\frac{m}{p}=\theta.
$$
Consequently, with $B_{m,\alpha,p}$ as in (1),
$$
|\bar u_{Q'}-\bar u_{Q_0}|
\le B_{m,\alpha,p}\,\ell^\theta\,[u]_{\alpha,p}.
\tag{15}
$$
The same estimate holds for every one of the $2^m$ children.

Fix $x\in Q_0$ and choose nested cubes $Q_0\supset Q_1\supset\cdots$ with $x\in Q_j$, $\operatorname{side}(Q_j)=\ell\,2^{-j}$, and $Q_{j+1}$ a child of $Q_j$. Since $u$ is continuous on the compact cube and the side lengths tend to $0$, $\bar u_{Q_j}\to u(x)$. Summing (15) with $\ell_j=\ell 2^{-j}$ gives
$$
\begin{aligned}
|u(x)-\bar u_{Q_0}|
&\le \sum_{j=1}^{\infty}|\bar u_{Q_j}-\bar u_{Q_{j-1}}|
\le B_{m,\alpha,p}[u]_{\alpha,p}\sum_{j=1}^{\infty}(\ell 2^{-(j-1)})^\theta\\
&=\frac{B_{m,\alpha,p}}{1-2^{-\theta}}\,[u]_{\alpha,p}\,\ell^\theta.
\end{aligned}
\tag{16}
$$
Now let $x,y\in Q$, $x\ne y$. If $|x-y|\ge 1/2$, take $Q_0=Q$ ($\ell=1$); then (16) applied to $x$ and $y$ gives
$$
|u(x)-u(y)|\le \frac{2B_{m,\alpha,p}}{1-2^{-\theta}}[u]_{\alpha,p}
\le \frac{2^{1+\theta}B_{m,\alpha,p}}{1-2^{-\theta}}[u]_{\alpha,p}|x-y|^\theta,
$$
because $|x-y|\ge 1/2$ implies $|x-y|^\theta\ge 2^{-\theta}$.

If $0<|x-y|<1/2$, set $\ell:=2\max_{1\le i\le m}|x_i-y_i|$. Then $0<\ell\le 2|x-y|<1$. For each coordinate $i$, choose an interval $I_i\subset[0,1]$ of length $\ell$ containing both $x_i$ and $y_i$ (for instance $I_i=[\min(x_i,1-\ell),\min(x_i,1-\ell)+\ell]$); then $Q_0:=\prod_i I_i$ is a cube of side $\ell$ inside $Q$ containing $x,y$. Also $|x-y|\ge\max_i|x_i-y_i|=\ell/2$, hence $\ell^\theta\le 2^\theta|x-y|^\theta$. Applying (16) to $x$ and $y$ with the same average $\bar u_{Q_0}$ yields
$$
|u(x)-u(y)|\le \frac{2B_{m,\alpha,p}}{1-2^{-\theta}}[u]_{\alpha,p}\ell^\theta
\le \frac{2^{1+\theta}B_{m,\alpha,p}}{1-2^{-\theta}}[u]_{\alpha,p}|x-y|^\theta .
$$
This is (3) with the constant (1). The proof applies componentwise to vector-valued $u$ and uses only the triangle inequality and Hölder's inequality. $\square$

### 3.2. Proof of Theorem 1: coercivity, upper bound, chain metric, existence

**Coercivity (4).** Let $\gamma:Q\to X$ be continuous with finite energy and fix $z\in X$. The function $u_z(x):=d(\gamma(x),z)$ is continuous and, by the reverse triangle inequality, $|u_z(x)-u_z(y)|\le d(\gamma(x),\gamma(y))$; hence $[u_z]_{\alpha,p}\le[\gamma]_{\alpha,p}$. Applying (3) to $u_z$,
$$
|d(\gamma(x),z)-d(\gamma(y),z)|\le C_{m,\alpha,p}[\gamma]_{\alpha,p}|x-y|^\theta.
$$
Taking the supremum over $z\in X$ and using the metric identity
$\sup_{z\in X}|d(\gamma(x),z)-d(\gamma(y),z)|=d(\gamma(x),\gamma(y))$ (upper bound from the triangle inequality, equality at $z=\gamma(y)$) proves (4). Taking $x=\mathbf 0$, $y=\mathbf e$ and using $|\mathbf e|^\theta=m^{\theta/2}$ gives $d(x,y)\le C_{m,\alpha,p}m^{\theta/2}[\gamma]_{\alpha,p}$ for every admissible $\gamma$; infimizing proves (5).

**Upper bound (6).** Assume $X$ is geodesic, $x\ne y$, and let $\sigma:[0,1]\to X$ be a geodesic segment of speed $L=d(x,y)$, so $d(\sigma(t),\sigma(s))=L|t-s|$. Define $\gamma_1(z):=\sigma(z_1)$ for $z=(z_1,\dots,z_m)\in Q$. Then $\gamma_1(\mathbf 0)=\sigma(0)=x$, $\gamma_1(\mathbf e)=\sigma(1)=y$, and
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma_1)
 =L^p\int_Q\int_Q \frac{|z_1-w_1|^p}{|z-w|^{m+\alpha p}}\,dz\,dw.
$$
For fixed $\Delta:=z_1-w_1\ne0$, put $z'=(z_2,\dots,z_m)$, $w'=(w_2,\dots,w_m)$. Since
$$
\int_{[0,1]^{m-1}}\!\!\int_{[0,1]^{m-1}}
 (\Delta^2+|z'-w'|^2)^{-\frac{m+\alpha p}{2}}\,dz'\,dw'
 \le \int_{\mathbb R^{m-1}}(\Delta^2+|h|^2)^{-\frac{m+\alpha p}{2}}\,dh
 =|\Delta|^{-1-\alpha p}I_{m,\alpha,p},
$$
where the scaling $h=|\Delta|u$ gives the power $-(m+\alpha p)+(m-1)=-1-\alpha p$ and the Gamma integral (2), we obtain
$$
\begin{aligned}
\mathcal E^{(m)}_{\alpha,p}(\gamma_1)
&\le L^p I_{m,\alpha,p}\int_0^1\!\!\int_0^1 |z_1-w_1|^{p-1-\alpha p}\,dz_1\,dw_1\\
&=L^p I_{m,\alpha,p}\int_0^1\!\!\int_0^1 |z_1-w_1|^{q-1}\,dz_1\,dw_1
 =L^p I_{m,\alpha,p}\,\frac{2}{q(q+1)},
\end{aligned}
\tag{17}
$$
because $p-1-\alpha p=q-1$ and $\iint_{[0,1]^2}|t-s|^{q-1}dtds=2\int_0^1\int_0^t(t-s)^{q-1}ds\,dt=2/(q(q+1))$ for $q>0$. This proves (6). The Gamma evaluation in (2) is the standard formula $\int_{\mathbb R^k}(1+|u|^2)^{-\beta}du=\pi^{k/2}\Gamma(\beta-k/2)/\Gamma(\beta)$ with $k=m-1$, $\beta=(m+\alpha p)/2$.

**Chain metric (7).** Symmetry of $\rho^{(m)}_{\alpha,p}$ follows by reversing the clock: if $\gamma$ joins $x$ to $y$, then $\tilde\gamma(z):=\gamma(\mathbf e-z)$ joins $y$ to $x$, and $|\mathbf e-z-(\mathbf e-w)|=|z-w|$, so the energy is unchanged. For any finite chain $x=x_0,\dots,x_N=y$, (5) gives
$$
\sum_{j=1}^N\rho^{(m)}_{\alpha,p}(x_{j-1},x_j)
\ge \frac{1}{C_{m,\alpha,p}m^{\theta/2}}\sum_{j=1}^N d(x_{j-1},x_j)
\ge \frac{d(x,y)}{C_{m,\alpha,p}m^{\theta/2}}.
$$
Taking the infimum over chains yields the lower bound in (7), in particular positivity for $x\ne y$. The one-step chain and (6) give the upper bound. The triangle inequality for the chain infimum is the usual concatenation of finite chains, and symmetry is immediate. Thus $D^{(m)}_{\alpha,p}$ is a metric bi-Lipschitz equivalent to $d$.

**Existence (4).** Let $x,y\in X$ and let $\gamma_k$ be a minimizing sequence with $[\gamma_k]_{\alpha,p}\to\rho^{(m)}_{\alpha,p}(x,y)=:\rho<\infty$. By (4),
$$
d(\gamma_k(u),\gamma_k(v))\le C_{m,\alpha,p}[\gamma_k]_{\alpha,p}|u-v|^\theta
$$
with the right-hand side uniformly bounded; in particular $d(\gamma_k(u),x)\le C'|u-\mathbf 0|^\theta$ is uniformly bounded. If $X$ is compact, Arzelà–Ascoli yields a uniformly convergent subsequence $\gamma_{k_j}\to\gamma$; if $X$ is proper, the same diagonal Arzelà–Ascoli argument in closed bounded balls yields a subsequence converging uniformly on $Q$. Endpoint values are preserved. For each $(u,v)$ off the diagonal, $d(\gamma_{k_j}(u),\gamma_{k_j}(v))^p\to d(\gamma(u),\gamma(v))^p$; Fatou's lemma with the fixed nonnegative kernel $|u-v|^{-m-\alpha p}$ gives
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma)
\le\liminf_{j\to\infty}\mathcal E^{(m)}_{\alpha,p}(\gamma_{k_j})
=\rho^p.
$$
By definition of $\rho$, equality holds and $\gamma$ is a minimizer. $\square$

### 3.3. Proof of Theorem 1(5): sharpness of the Morrey exponent

Let $\varphi(x):=(1-|x|)_+$ on $\mathbb R^m$ and restrict it to $Q$. Then $\varphi$ is continuous on $Q$, $\varphi(\mathbf 0)=1$, $\varphi(e_1)=0$ for $e_1=(1,0,\dots,0)$, and $\varphi$ is $1$-Lipschitz. Since points of $Q$ have nonnegative coordinates, the support of $\varphi$ inside $Q$ is $\{x\in[0,\infty)^m:|x|<1\}\subset Q$. Its cube energy is finite: near the diagonal,
$$
\int_Q\int_Q\frac{|\varphi(x)-\varphi(y)|^p}{|x-y|^{m+\alpha p}}dx\,dy
\le 2|B_1|\int_{\mathbb R^m}\min(1,|h|)^p|h|^{-m-\alpha p}\,dh<\infty,
$$
because the radial integral equals $\sigma_{m-1}\bigl(\int_0^1r^{p-1-\alpha p}dr+\int_1^\infty r^{-1-\alpha p}dr\bigr)=\sigma_{m-1}(1/q+1/(\alpha p))<\infty$.

For $0<\delta<1$, set $u_\delta(x):=\varphi(x/\delta)$ for $x\in Q$. Since points of $Q$ are nonnegative and $\varphi$ is supported in $\{|x|<1\}$, $u_\delta$ is supported in $[0,\delta]^m\subset Q$. Changing variables $x=\delta X$, $y=\delta Y$ (the support of $\varphi$ in the scaled cube is contained in $Q$) gives
$$
\mathcal E^{(m)}_{\alpha,p}(u_\delta)
=\delta^{m-\alpha p}\mathcal E^{(m)}_{\alpha,p}(\varphi),
\qquad\text{hence}\qquad
[u_\delta]_{\alpha,p}=\delta^{-\theta}[\varphi]_{\alpha,p}
\tag{18}
$$
because $(m-\alpha p)/p=-\theta$. Now $u_\delta(\mathbf 0)=1$ and $u_\delta(\delta e_1)=\varphi(e_1)=0$, so $|u_\delta(\mathbf 0)-u_\delta(\delta e_1)|=1$ while $|\mathbf 0-\delta e_1|=\delta$. If (3) held with some exponent $\beta>\theta$ and a constant $C<\infty$, we would have
$$
1\le C[u_\delta]_{\alpha,p}\delta^\beta
=C[\varphi]_{\alpha,p}\delta^{\beta-\theta}\longrightarrow0,
$$
a contradiction. $\square$

### 3.4. Proof of Theorem 2: subcritical collapse

Let $x\ne y$, let $\sigma$ be a minimizing geodesic segment from $x$ to $y$ of length $L=d(x,y)>0$, and let $0<\varepsilon<\sqrt m/2$. The profile (9) is continuous on $\mathbb R^m$, satisfies $0\le f_\varepsilon\le1$, is $1/\varepsilon$-Lipschitz, $f_\varepsilon=0$ on $B_\varepsilon$, and $f_\varepsilon=1$ outside $B_{2\varepsilon}$. Since $|\mathbf e|=\sqrt m>2\varepsilon$, $f_\varepsilon(\mathbf 0)=0$ and $f_\varepsilon(\mathbf e)=1$. Put $\gamma_\varepsilon:=\sigma\circ f_\varepsilon$. Since $\sigma$ is constant-speed, $d(\gamma_\varepsilon(x),\gamma_\varepsilon(y))=L|f_\varepsilon(x)-f_\varepsilon(y)|$. Extending the integral from $Q$ to $\mathbb R^m$ (the integrand is nonnegative outside),
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma_\varepsilon)
\le L^p\int_{\mathbb R^m}\!\!\int_{\mathbb R^m}
 \frac{|f_\varepsilon(x)-f_\varepsilon(y)|^p}{|x-y|^{m+\alpha p}}\,dx\,dy .
$$
The difference $f_\varepsilon(x)-f_\varepsilon(y)$ is zero unless at least one of $x,y$ lies in $B_{2\varepsilon}$. Hence, using symmetry and nonnegativity,
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma_\varepsilon)
\le 2L^p\int_{B_{2\varepsilon}}dx\int_{\mathbb R^m}dy\,
 \frac{|f_\varepsilon(x)-f_\varepsilon(y)|^p}{|x-y|^{m+\alpha p}} .
$$
Because $f_\varepsilon$ is $1/\varepsilon$-Lipschitz and bounded by $1$,
$|f_\varepsilon(x)-f_\varepsilon(y)|\le\min(1,|x-y|/\varepsilon)$. Thus the inner integral is at most $J_\varepsilon:=\int_{\mathbb R^m}\min(1,|z|/\varepsilon)^p|z|^{-m-\alpha p}dz$. In polar coordinates,
$$
\begin{aligned}
J_\varepsilon
&=\sigma_{m-1}\left[
 \varepsilon^{-p}\int_0^\varepsilon r^{m-1+p-m-\alpha p}\,dr
 +\int_\varepsilon^\infty r^{m-1-m-\alpha p}\,dr\right]\\
&=\sigma_{m-1}\left[\frac{\varepsilon^{-\alpha p}}{q}+\frac{\varepsilon^{-\alpha p}}{\alpha p}\right]
=\frac{\sigma_{m-1}}{\alpha q}\,\varepsilon^{-\alpha p},
\end{aligned}
$$
where we used $p-1-\alpha p=q-1$ and $q+\alpha p=p$, hence $1/q+1/(\alpha p)=1/(\alpha q)$. Since $|B_{2\varepsilon}|=\omega_m(2\varepsilon)^m$,
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma_\varepsilon)
\le 2L^p\omega_m(2\varepsilon)^m\frac{\sigma_{m-1}}{\alpha q}\varepsilon^{-\alpha p}
=L^p\frac{2^{m+1}\omega_m\sigma_{m-1}}{\alpha q}\,\varepsilon^{m-\alpha p}.
$$
As $\alpha p<m$, the exponent $m-\alpha p$ is positive (relative to $\varepsilon\downarrow0$), so the right-hand side tends to $0$. Hence $\rho^{(m)}_{\alpha,p}(x,y)=0$ for all $x\ne y$; the definition gives $D^{(m)}_{\alpha,p}\equiv0$. $\square$

### 3.5. Proof of Theorem 3: critical collapse and the shell lemma

We prove (13). Let $\alpha p=m$, so $p=m/\alpha>m\ge2$. Fix $x\ne y$, a minimizing geodesic segment $\sigma$ of length $L=d(x,y)$, and $0<\varepsilon<R/e$ with $R=\sqrt m$. Let $L_\varepsilon=\log(R/\varepsilon)$ and let $f_\varepsilon$ be given by (11). Then $f_\varepsilon$ is continuous on $Q$ (on which $|z|\le R$), $f_\varepsilon(\mathbf 0)=0$, $f_\varepsilon(\mathbf e)=1$.

Set $\gamma_\varepsilon:=\sigma\circ f_\varepsilon$. Changing variables $z=\varepsilon X$ in the cube integral and using $|\varepsilon X-\varepsilon Y|^{-2m}=\varepsilon^{-2m}|X-Y|^{-2m}$, $dz\,dw=\varepsilon^{2m}dX\,dY$ (because $\alpha p=m$), we get
$$
\mathcal E^{(m)}_{\alpha,p}(\gamma_\varepsilon)
\le L^p\,\varepsilon^{2m-2m}L_\varepsilon^{-p}
\int_{B_M\times B_M}\frac{|\Phi(X)-\Phi(Y)|^p}{|X-Y|^{2m}}\,dX\,dY
=:L^p L_\varepsilon^{-p}J(M),
\tag{19}
$$
where $M:=R/\varepsilon$, $\Phi(X):=(\log |X|)_+=\max(0,\log|X|)$, and we extended the integral from the scaled cube to the ball $B_M$ of radius $M$ (the scaled cube is contained in $B_M$, and the integrand is nonnegative).

**Shell lemma.** For every $m\ge2$ and $p>m$,
$$
J(M)\le C^{\log}_{m,p}\,\log M\qquad(M\ge e),
\tag{20}
$$
with $C^{\log}_{m,p}$ given by (12). Consequently $L_\varepsilon^{-p}J(M)\le C^{\log}_{m,p}L_\varepsilon^{1-p}$, and since $p>1$ the right-hand side of (13) tends to $0$.

*Proof of the shell lemma.* Put $S_{-1}:=B_1$ and $S_k:=\{X:2^k\le|X|<2^{k+1}\}$ for $k\ge0$. Choose $K\ge0$ minimal with $2^{K+1}\ge M$; then $K\le\log_2 M$ and $B_M\subset S_{-1}\cup\bigcup_{k=0}^K S_k$. Replacing $B_M$ by the larger ball $B_{2^{K+1}}$ only increases the integral, so we sum over pairs of these regions. Recall that $I_{m,p}=\int_{B_4\times B_4}|U-V|^{p-2m}dUdV<\infty$ for $p>m$ (near the diagonal, in $2m$ dimensions, the integrand is $|h|^{p-2m}$ with measure $|h|^{m-1}d|h|$).

*Case A: both points in $S_{-1}$.* Here $\Phi=0$, so the contribution is $0$.

*Case B: one point in $S_{-1}$, one in $S_0$.* Both points lie in $B_2$. For $X\in S_{-1}$ and $Y\in S_0$, $|\Phi(X)-\Phi(Y)|=\log|Y|\le |Y|-1\le|X-Y|$ (since $|X|\le1$ and $\log r\le r-1$ for $r\ge1$). Hence the integrand is at most $|X-Y|^{p-2m}$, whose integral over $B_2\times B_2$ is at most $I_{m,p}$. The two orders contribute at most $2I_{m,p}$.

*Case C: one point in $S_{-1}$, one in $S_k$ with $k\ge1$.* Let $X\in S_{-1}$, $Y\in S_k$. Then $|X-Y|\ge|Y|-1\ge2^k-1\ge2^{k-1}$, so $|X-Y|^{-2m}\le2^{2m(1-k)}$. Also $|\Phi(X)-\Phi(Y)|=\log|Y|\le(k+1)\log2$. Using $|S_{-1}|=\omega_m$ and $|S_k|\le\omega_m2^{m(k+1)}$, the two orders contribute at most
$$
2\omega_m^2\,2^{m(k+1)}\bigl((k+1)\log2\bigr)^p2^{2m(1-k)}
=2\omega_m^2 2^{3m}(\log2)^p\,2^{-mk}(k+1)^p.
$$
Summing over $k\ge1$ gives $2\omega_m^2 2^{3m}(\log2)^pS^{(1)}_{m,p}$.

*Case D1: two shells $S_j,S_k$ with $j,k\ge0$ and $|j-k|\le1$.* Reindex by the larger index $k=\max(j,k)$. If $k=0$, both points lie in $B_2$ and $|\Phi(X)-\Phi(Y)|=|\log|X|-\log|Y||\le|X-Y|$ (since $\min(|X|,|Y|)\ge1$), so the contribution is at most $I_{m,p}$. For $k\ge1$, both points lie in $B_{2^{k+1}}$ and $\min(|X|,|Y|)\ge2^{k-1}$. By the mean value theorem,
$$
|\log|X|-\log|Y||\le\frac{|X-Y|}{\min(|X|,|Y|)}
\le 2^{-(k-1)}|X-Y|.
$$
Hence the integrand is at most $2^{-(k-1)p}|X-Y|^{p-2m}$. Scaling $X=2^{k-1}U$, $Y=2^{k-1}V$ (so $B_{2^{k+1}}$ becomes $B_4$) gives
$$
2^{-(k-1)p}\int_{B_{2^{k+1}}\times B_{2^{k+1}}}|X-Y|^{p-2m}dXdY
=2^{-(k-1)p}2^{2m(k-1)}2^{(k-1)(p-2m)}I_{m,p}
=I_{m,p}.
$$
There are at most three ordered pairs with maximal index $k$ and $|j-k|\le1$: $(k,k),(k,k-1),(k-1,k)$. Together with the $k=0$ term, Case D1 contributes at most $(1+3K)I_{m,p}$.

*Case D2: two shells $S_j,S_k$ with $j,k\ge0$ and $|j-k|\ge2$.* By symmetry it suffices to consider $j\le k-2$ and multiply by $2$. Put $d:=k-j\ge2$, $X\in S_k$, $Y\in S_j$. Then $|Y|\le2^{j+1}\le2^{k-1}\le|X|/2$, so $|X-Y|\ge|X|-|Y|\ge|X|/2\ge2^{k-1}$ and $|X-Y|^{-2m}\le2^{2m(1-k)}$. Also
$$
|\Phi(X)-\Phi(Y)|=\log\frac{|X|}{|Y|}
\le\log\frac{2^{k+1}}{2^j}=(d+1)\log2.
$$
Using $|S_k|\le\omega_m2^{m(k+1)}$ and $|S_j|\le\omega_m2^{m(j+1)}=\omega_m2^{m(k-d+1)}$, the contribution of this ordered pair is at most
$$
\omega_m^2\,2^{m(k+1)+m(k-d+1)}2^{2m(1-k)}\bigl((d+1)\log2\bigr)^p
=\omega_m^2 2^{m(4-d)}\bigl((d+1)\log2\bigr)^p.
$$
Summing over $d\ge2$ gives at most $\omega_m^2 2^{4m}(\log2)^pS^{(2)}_{m,p}$ for each $k$; summing over $k\le K$ and multiplying by $2$ for the two orders gives at most $2K\,\omega_m^2 2^{4m}(\log2)^pS^{(2)}_{m,p}$.

Adding Cases B, C, D1, D2 yields
$$
J(M)\le C_0+C_1K,
\quad
C_0:=3I_{m,p}+2\omega_m^2 2^{3m}(\log2)^pS^{(1)}_{m,p},
\quad
C_1:=3I_{m,p}+2\omega_m^2 2^{4m}(\log2)^pS^{(2)}_{m,p}.
$$
Since $K\le\log_2 M=\log M/\log2$ and $\log M\ge1$,
$$
J(M)\le C_0+C_1\frac{\log M}{\log2}
=\Bigl(C_0+\frac{C_1}{\log2}\Bigr)\log M
=C^{\log}_{m,p}\log M,
$$
which is (20). Note $S^{(1)}_{m,p}$ and $S^{(2)}_{m,p}$ converge because of the factor $2^{-mk}$ (or $2^{-md}$), and $I_{m,p}<\infty$ because $p>m$; hence $C^{\log}_{m,p}<\infty$. This proves the shell lemma and (13), and hence Theorem 3. Note that the critical profile is a continuum multiscale profile: the energy receives comparable contributions from logarithmically many dyadic annuli, which is exactly why $J(M)$ grows linearly in $\log M$ while $L_\varepsilon^{-p}J(M)$ tends to $0$ as $L_\varepsilon^{1-p}$. $\square$

---

## 4. Supplementary exact rate on the two-dimensional ball

The upper bound (13) has the optimal order $L^{1-p}$ for the radial-log profile, as the following exact reduction shows.

### Proposition 4 (exact ball asymptotic, $m=2$)

Let $m=2$, $0<\alpha<1$, $p=2/\alpha>2$. Let $R\ge1$, $0<\varepsilon<R/e$, $L:=\log(R/\varepsilon)$, and define on the disc $B_R\subset\mathbb R^2$
$$
U_\varepsilon(x):=
\begin{cases}
0,& |x|\le\varepsilon,\\[1mm]
\dfrac{\log(|x|/\varepsilon)}{L},& \varepsilon<|x|\le R.
\end{cases}
$$
For $\tau>0$ put
$$
K(\tau):=\frac{e^{2\tau}(1+e^{2\tau})}{(e^{2\tau}-1)^3},
$$
extend it evenly by $K(-\tau):=K(\tau)$, and set
$$
C_r:=\int_0^\infty\tau^rK(\tau)\,d\tau\quad(r>2).
$$
Then $0<C_r<\infty$ and, as $L\to\infty$,
$$
\int_{B_R}\!\!\int_{B_R}
\frac{|U_\varepsilon(x)-U_\varepsilon(y)|^p}{|x-y|^4}\,dx\,dy
=8\pi^2 C_p\,L^{1-p}
-\frac{8\pi^2 p}{p+1}C_{p+1}L^{-p}
+O\bigl((1+L)e^{-2L}\bigr).
\tag{21}
$$

*Proof.* In polar coordinates $x=r(\cos\theta,\sin\theta)$, $y=s(\cos\phi,\sin\phi)$, the angular integral is
$$
\int_0^{2\pi}\frac{d\phi}{(r^2+s^2-2rs\cos\phi)^2}
=\frac{2\pi(r^2+s^2)}{|r^2-s^2|^3},
$$
using $\int_0^{2\pi}(a-b\cos\phi)^{-2}d\phi=2\pi a(a^2-b^2)^{-3/2}$ with $a=r^2+s^2$, $b=2rs$. Therefore, with $t=\log r$, $v=\log s$ and $\tau=v-t$,
$$
\int_{B_R}\!\!\int_{B_R}\frac{|U_\varepsilon(x)-U_\varepsilon(y)|^p}{|x-y|^4}\,dx\,dy
=4\pi^2\int_{-\infty}^{\log R}\!\!\int_{-\infty}^{\log R}
 |U_\varepsilon(e^t)-U_\varepsilon(e^v)|^pK(v-t)\,dt\,dv .
$$
Shift the logarithm by $\log\varepsilon$: put $t=\log\varepsilon+T$, $v=\log\varepsilon+V$, with $T,V\le L$. Then $U_\varepsilon(e^t)=\max(0,T/L)$ and $V-T=v-t$. Splitting into pairs with both $T,V\in[0,L]$ and pairs with one of $T,V<0$ (where the profile is $0$) gives
$$
4\pi^2\left[
2L^{-p}\int_0^L(L-\tau)\tau^pK(\tau)\,d\tau
+2L^{-p}\int_0^L y^p\left(\int_y^\infty K(\tau)\,d\tau\right)dy
\right].
$$
Evaluating the second integral by Fubini and simplifying yields
$$
8\pi^2\left[
L^{1-p}\int_0^L\tau^pK(\tau)\,d\tau
-\frac{p}{p+1}L^{-p}\int_0^L\tau^{p+1}K(\tau)\,d\tau
+\frac{L}{p+1}\int_L^\infty K(\tau)\,d\tau
\right].
\tag{22}
$$
Near $\tau=0$, $K(\tau)\sim(4\tau^3)^{-1}$, so $\tau^rK(\tau)$ is integrable at $0$ for $r>2$; as $\tau\to\infty$, for $\tau\ge1$,
$K(\tau)\le 2(1-e^{-2})^{-3}e^{-2\tau}$, so $C_r<\infty$ and the tails in (22) are $O((1+L)e^{-2L})$ after multiplication by the prefactors. This gives (21). $\square$

For $m=2$, Theorem 3 uses the ball $B_{\sqrt2}$ as an upper bound for the cube energy. Thus (21) shows that the logarithmic rate $L^{1-p}$ in Theorem 3 is not an artifact of the shell estimates: the radial-log profile has exactly that leading order, with the explicit constant $8\pi^2C_p$.

---

## 5. Numerical corroboration (not part of the proof)

`verify.py` runs deterministic symbolic and high-precision checks and prints the corresponding values in `verify_output.txt`, which ends with `ALL CHECKS PASSED`. In summary it checks:

1. **Exponents and algebraic identities.** $\theta=\alpha-m/p$, $q=p(1-\alpha)>0$, $p-1-\alpha p=q-1$, $\iint_{[0,1]^2}|t-s|^{q-1}=2/(q(q+1))$, $q+\alpha p=p$, and the scaling exponent $(m-\alpha p)/p=-\theta$, for several rational parameter choices.
2. **Explicit constants.** Positivity and finiteness of $C_{m,\alpha,p}$, $I_{m,\alpha,p}$, $C^{\log}_{m,p}$, and agreement of the Gamma formula (2) with direct high-precision quadrature in $\mathbb R^{m-1}$ for $m=2$ and $m=3$.
3. **Dyadic Morrey constant.** For $m=2$, $\alpha=4/5$, $p=3$ (so $\alpha p=12/5>2$, $\theta=2/15$), the energy of the linear test function $u(x)=x_1$ is evaluated by deterministic quadrature; the dyadic average inequality (15) and the endpoint Morrey inequality (3) are checked numerically.
4. **Subcritical collapse.** The closed-form radial integral $J_\varepsilon$ is compared with numerical radial quadrature; the identity $1/q+1/(\alpha p)=1/(\alpha q)$ and the bound (10) are checked to decay like $\varepsilon^{m-\alpha p}$.
5. **Critical collapse and exact rate.** For $m=2$, $\alpha=3/4$, $p=8/3$ (so $\alpha p=2$), the script evaluates $K$, $C_p$, $C_{p+1}$ and formula (22) at $L=2,4,6,8,10,12$; it verifies that $J(M)=L^pE_{\mathrm{ball}}$ is below the explicit shell bound $C^{\log}_{2,p}L$, that $E_{\mathrm{ball}}$ is decreasing and proportional to $L^{1-p}$, and that the difference from $8\pi^2C_pL^{1-p}$ is bounded by the error terms of (21). For example $C_p=0.6709080866743\ldots$, $8\pi^2C_p=52.9727792397\ldots$, and for $L=12$ one gets $E_{\mathrm{ball}}=0.7856130987\ldots$ versus leading term $0.8422040953\ldots$.

The analytic proof does not depend on any numerical value.

---

## 6. Scope, limitations, and what is new

**New statements.** All results for parameter dimension $m\ge2$ are proved here: the exact cube Morrey exponent and explicit constant, the metric-space coercivity and upper bound, the chain-metric bi-Lipschitz equivalence, existence of minimizers, the subcritical and critical collapse profiles, sharpness of the Morrey exponent, and the exact two-dimensional ball asymptotic (21). The $m=1$ results of the archive are not reproved; $m=1$ is only mentioned for comparison.

**Classical ingredients.** The fractional Morrey inequality on a cube is a classical fractional Sobolev embedding; we give a self-contained dyadic proof valid for $m\ge2$ and with an explicit constant, and make no priority claim. Hölder's inequality, the Gamma integral, Arzelà–Ascoli and Fatou's lemma are classical.

**Limitations.** The theorem concerns the fixed Euclidean parameter cube $[0,1]^m$ and the Euclidean kernel $|x-y|^{-m-\alpha p}$; it does not compute the exact minimizer on a cube, nor the exact value of $\rho^{(m)}_{\alpha,p}$ for $\alpha p>m$. The exact asymptotic (21) is proved for the radial-log profile on a two-dimensional ball, not for the cube minimizer. The collapse profiles prove the threshold and give explicit upper bounds; they do not claim optimal constants for collapse. No statement is made about non-Euclidean parameter domains or about non-geodesic targets beyond the universal coercivity estimate.

---

## 7. References

- Archived volume: `results/fractional_differential_geometry_findings.tex`, Part VI (intrinsic fractional path-length geometry), especially Definition 1, Lemma 5, Theorem 6, Proposition 7, and the Open point 4 quoted in the text.
- Accepted follow-up: `results/fractional_differential_geometry_findings_ii/swarm_smy518nlu_m4/report.md` (the $m=1$ sharp triangle law), `swarm_smy518nlu_m8/report.md` (the $m=1$ critical-line staircase rate).
- Sources and separation of inputs: `sources.md` in this directory.
- Deterministic verification: `verify.py`, `verify_output.txt`.
