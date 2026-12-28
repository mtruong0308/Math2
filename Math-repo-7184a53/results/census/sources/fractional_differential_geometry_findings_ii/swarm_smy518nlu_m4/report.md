# Sharp triangle law for the one-step intrinsic Gagliardo cost

**Member:** `m4` (swarm `smy518nlu`, direction `d3`, target D6)  
**Status:** complete analytic theorem with deterministic numerical corroboration. No literature-priority claim is made.

## 1. Setting and statement

Fix \(0<\alpha<1\) and \(1\le p<\infty\) with \(\alpha p>1\). For a metric space \((X,d)\), a continuous curve \(\gamma:[0,1]\to X\), and \(x,y\in X\), use the definitions of Part VI of the archive:

\[
\mathcal E_{\alpha,p}(\gamma)
 :=\int_0^1\!\!\int_0^1
 \frac{d(\gamma(t),\gamma(s))^p}{|t-s|^{1+\alpha p}}\;ds\,dt,
 \qquad
\rho_{\alpha,p}(x,y)
 :=\inf_{\gamma}\mathcal E_{\alpha,p}(\gamma)^{1/p},
\]

where the infimum is over continuous curves with \(\gamma(0)=x,\gamma(1)=y\) and finite energy, and \(\rho_{\alpha,p}(x,x):=0\). The chain metric is

\[
D_{\alpha,p}(x,y)
 :=\inf\left\{\sum_{j=1}^N\rho_{\alpha,p}(x_{j-1},x_j):
 x=x_0,\ldots,x_N=y\right\}.
\]

Define the one-dimensional constant

\[
\boxed{\ \kappa_{\alpha,p}:=\rho_{\alpha,p}^{\mathbb R}(0,1)\ }
\]

for the target metric space \((\mathbb R,|\cdot|)\).

**Theorem (sharp metric law).** Let \(0<\alpha<1\), \(1\le p<\infty\), \(\alpha p>1\).

1. **(Positive finite constant.)** \(0<\kappa_{\alpha,p}<\infty\).
2. **(Universal lower bound.)** For every metric space \((X,d)\), every \(x,y\in X\), and every continuous curve \(\gamma\) from \(x\) to \(y\) of finite energy,
   \[
   \mathcal E_{\alpha,p}(\gamma)^{1/p}\ge \kappa_{\alpha,p}\,d(x,y),
   \qquad\text{hence}\qquad
   \rho_{\alpha,p}(x,y)\ge \kappa_{\alpha,p}\,d(x,y).
   \tag{1}
   \]
   The same inequality holds with \(+\infty\) on the left if no finite-energy curve exists.
3. **(Exact law on geodesic spaces.)** Assume every two points \(x\ne y\) of \(X\) are joined by a minimizing geodesic segment, i.e. there exists a continuous \(\sigma:[0,1]\to X\) with \(\sigma(0)=x,\sigma(1)=y\) and
   \[
   d(\sigma(a),\sigma(b))=d(x,y)\,|a-b|\qquad(a,b\in[0,1]).
   \tag{2}
   \]
   Then for every \(x,y\in X\),
   \[
   \boxed{\ \rho_{\alpha,p}(x,y)=\kappa_{\alpha,p}\,d(x,y).\ }
   \tag{3}
   \]
   In particular, on every geodesic metric space the one-step cost \(\rho_{\alpha,p}\) itself is a metric and satisfies the triangle inequality. Moreover
   \[
   D_{\alpha,p}(x,y)=\rho_{\alpha,p}(x,y)=\kappa_{\alpha,p}\,d(x,y),
   \tag{4}
   \]
   and the comparison bounds of archived Theorem 6(3) sharpen to the exact constant \(\kappa_{\alpha,p}\) on both sides.

**Corollary (the concrete spaces of target D6).**
- On \(X=[0,1]\) and on \(X=\mathbb R\) with the Euclidean metric, \(\rho_{\alpha,p}(x,y)=\kappa_{\alpha,p}|x-y|\); the triangle inequality holds, with equality whenever \(y\) lies between \(x\) and \(z\). Thus no counterexample to subadditivity exists on the unit interval.
- On a three-point metric space (necessarily discrete topologically), every continuous curve from \([0,1]\) is constant. Hence \(\rho_{\alpha,p}(x,y)=+\infty\) for distinct \(x,y\); the extended triangle inequality holds trivially.
- More generally, (3) settles D6 affirmatively on every geodesic metric space, including Euclidean spaces, flat tori, round spheres, real hyperbolic spaces, and Carnot groups with their Carnot--Carathéodory metrics.

## 2. Proof

### 2.1 The one-dimensional scaling identity

Let \(d>0\). For any continuous \(u:[0,1]\to\mathbb R\) with \(u(0)=0\) and \(u(1)=d\), set \(v(t):=u(t)/d\). Then \(v(0)=0\), \(v(1)=1\), and by the change of scale in the target,
\[
\mathcal E_{\alpha,p}(u)
 =\int_0^1\!\!\int_0^1
 \frac{|u(t)-u(s)|^p}{|t-s|^{1+\alpha p}}\,ds\,dt
 =d^p\,\mathcal E_{\alpha,p}(v).
\]
By definition of \(\kappa_{\alpha,p}\) as the infimum over such \(v\),
\[
\mathcal E_{\alpha,p}(u)^{1/p}\ge \kappa_{\alpha,p}\,d.
\tag{5}
\]
Conversely, if \(v\) is any admissible curve from \(0\) to \(1\), then \(u=d\,v\) is admissible from \(0\) to \(d\) with energy \(d^p\mathcal E_{\alpha,p}(v)\). Taking the infimum gives
\[
\rho_{\alpha,p}^{\mathbb R}(0,d)=\kappa_{\alpha,p}\,d
\qquad(d>0).
\tag{6}
\]

### 2.2 Positivity and finiteness of \(\kappa_{\alpha,p}\)

Because \(\alpha<1\) and \(\alpha p>1\), necessarily \(p>1\). The function \(\phi(t):=t\) has, with \(q:=p(1-\alpha)>0\),
\[
\mathcal E_{\alpha,p}(\phi)
 =\int_0^1\!\!\int_0^1 |t-s|^{p-1-\alpha p}\,ds\,dt
 =\int_0^1\!\!\int_0^1 |t-s|^{q-1}\,ds\,dt
 =\frac{2}{q(q+1)},
\tag{7}
\]
using \(p-1-\alpha p=p(1-\alpha)-1=q-1\). Hence \(\kappa_{\alpha,p}\le (2/[q(q+1)])^{1/p}<\infty\).

For positivity, let \(\phi_n\) be an admissible sequence from \(0\) to \(1\) with \(\mathcal E_{\alpha,p}(\phi_n)^{1/p}\to\kappa_{\alpha,p}\). Apply the archived one-dimensional fractional Morrey inequality (Part VI, Lemma 5): there is \(C_{\alpha,p}<\infty\) such that for every continuous finite-energy \(u:[0,1]\to\mathbb R\) and all \(x,y\in[0,1]\),
\[
|u(x)-u(y)|\le C_{\alpha,p}\,[u]_{\alpha,p}\,|x-y|^{\alpha-1/p},
\qquad [u]_{\alpha,p}:=\mathcal E_{\alpha,p}(u)^{1/p}.
\tag{8}
\]
With \(u=\phi_n\), \(x=1\), \(y=0\), this gives
\[
1=|\phi_n(1)-\phi_n(0)|
 \le C_{\alpha,p}\,\mathcal E_{\alpha,p}(\phi_n)^{1/p}.
\]
Letting \(n\to\infty\) yields \(1\le C_{\alpha,p}\kappa_{\alpha,p}\), so \(\kappa_{\alpha,p}>0\). This proves item 1.

### 2.3 Universal lower bound

Let \(\gamma\) be an admissible curve from \(x\) to \(y\) in an arbitrary metric space \((X,d)\), and put \(L:=d(x,y)\). If \(L=0\), then \(x=y\) and (1) is trivial. Assume \(L>0\). Define
\[
u(t):=d(\gamma(t),x)\qquad(0\le t\le1).
\]
Then \(u\) is continuous, \(u(0)=0\), \(u(1)=L\), and the reverse triangle inequality gives
\[
|u(t)-u(s)|
 =|d(\gamma(t),x)-d(\gamma(s),x)|
 \le d(\gamma(t),\gamma(s))
\qquad(s,t\in[0,1]).
\]
Therefore
\[
\mathcal E_{\alpha,p}(u)
 =\int_0^1\!\!\int_0^1
 \frac{|u(t)-u(s)|^p}{|t-s|^{1+\alpha p}}\,ds\,dt
 \le
 \int_0^1\!\!\int_0^1
 \frac{d(\gamma(t),\gamma(s))^p}{|t-s|^{1+\alpha p}}\,ds\,dt
 =\mathcal E_{\alpha,p}(\gamma).
\]
Applying (5) with \(d=L\) to the scalar curve \(u\) yields
\[
\mathcal E_{\alpha,p}(\gamma)^{1/p}
 \ge \mathcal E_{\alpha,p}(u)^{1/p}
 \ge \kappa_{\alpha,p}\,L.
\]
Taking the infimum over admissible \(\gamma\) gives (1). If no admissible curve exists the infimum is \(+\infty\), and the inequality is again valid. This proves item 2.

### 2.4 Exact law on a geodesic space

Let \(x\ne y\) in a geodesic space, \(L=d(x,y)>0\), and choose \(\sigma\) satisfying (2). By definition of \(\kappa_{\alpha,p}\), choose continuous curves \(\phi_n:[0,1]\to\mathbb R\) with \(\phi_n(0)=0\), \(\phi_n(1)=1\), and
\[
\mathcal E_{\alpha,p}(\phi_n)^{1/p}\le \kappa_{\alpha,p}+\frac1n .
\tag{9}
\]
Let \(C:\mathbb R\to[0,1]\), \(C(s):=\min(1,\max(0,s))\), be the clamp. It is \(1\)-Lipschitz, so \(\psi_n:=C\circ\phi_n\) still satisfies \(\psi_n(0)=0\), \(\psi_n(1)=1\), takes values in \([0,1]\), and
\[
\mathcal E_{\alpha,p}(\psi_n)\le\mathcal E_{\alpha,p}(\phi_n).
\tag{10}
\]
Define \(\gamma_n(t):=\sigma(\psi_n(t))\). Since \(\psi_n\) takes values in \([0,1]\), (2) gives for all \(s,t\in[0,1]\)
\[
d(\gamma_n(t),\gamma_n(s))
 =d(\sigma(\psi_n(t)),\sigma(\psi_n(s)))
 =L\,|\psi_n(t)-\psi_n(s)|.
\]
Consequently
\[
\mathcal E_{\alpha,p}(\gamma_n)
 =L^p\,\mathcal E_{\alpha,p}(\psi_n)
 \le L^p\,\mathcal E_{\alpha,p}(\phi_n).
\]
Taking \(p\)-th roots and using (9),
\[
\rho_{\alpha,p}(x,y)\le \mathcal E_{\alpha,p}(\gamma_n)^{1/p}
 \le L\left(\kappa_{\alpha,p}+\frac1n\right).
\]
Letting \(n\to\infty\) gives \(\rho_{\alpha,p}(x,y)\le\kappa_{\alpha,p}L\). Combining with the lower bound (1) yields (3). For \(x=y\), both sides are zero.

Finally, since \(\kappa_{\alpha,p}>0\) and \(d\) is a metric, (3) immediately implies the triangle inequality for \(\rho_{\alpha,p}\). For the chain metric, every finite chain obeys
\[
\sum_{j=1}^N\rho_{\alpha,p}(x_{j-1},x_j)
 =\kappa_{\alpha,p}\sum_{j=1}^Nd(x_{j-1},x_j)
 \ge \kappa_{\alpha,p}d(x,y),
\]
while the one-step chain gives the reverse inequality \(D_{\alpha,p}\le\rho_{\alpha,p}\). Hence (4). This proves item 3 and the theorem.

## 3. Numerical corroboration (not part of the proof)

`verify.py` runs deterministic checks in the representative case \(p=2\), \(\alpha=3/4\) (\(\alpha p=3/2\), \(q=1/2\)), using exact cell quadrature for piecewise-linear curves. It verifies:

- the exact affine energy \(\mathcal E_{\alpha,p}(\phi)=2/[q(q+1)]=8/3\) for \(\phi(t)=t\);
- exact \(p\)-homogeneity \(\mathcal E_{\alpha,p}(L\phi)=L^p\mathcal E_{\alpha,p}(\phi)\) on several deterministic test curves;
- that discrete minimization on two grid sizes yields a positive constant below the affine upper bound and decreasing with refinement; with \(N=24\) it gives \(\kappa_{\alpha,p}\approx 1.520\) (the exact limiting value is not needed in the proof);
- exact identity of scalar and geodesic-circle energies for angular separations \(L\le\pi\).

All checks pass in `verify_output.txt`, which ends with `ALL CHECKS PASSED`.

## 4. Scope and limitations

The equality \(\rho_{\alpha,p}=\kappa_{\alpha,p}d\) is proved for **geodesic** metric spaces. The universal lower bound (1) holds in every metric space, but equality can fail for non-geodesic spaces (already a disconnected two-point space has \(\rho_{\alpha,p}(x,y)=+\infty\)). The theorem does not compute the numerical value of \(\kappa_{\alpha,p}\), nor does it address triangle inequality for non-geodesic path-connected metric spaces; those remain outside this result.
