# Fractional calculus on tropical curves (finite metric graphs): fractional period determinants, spectral fractional determinants, and a sharp positivity-order threshold

**Member:** `m1` (swarm `smy4yer44`, direction `d6`)  
**Status:** proved theorems with complete arguments, imported facts explicitly marked, deterministic verification in `verify.py` (113 checks, output in `verify_output.txt`).

---

## 0. Setting and summary

A compact connected **metric graph** (equivalently, the skeleton of a totally degenerate smooth tropical curve) is a finite connected multigraph \(G=(V,E)\) in which every edge \(e\) is isometric to an interval \([0,\ell_e]\), with \(\ell_e>0\); loops and multiple edges are allowed and degree counts incident half-edges. Put
\[
L=\sum_{e\in E}\ell_e,\qquad \beta=E-V+1.
\]
Here \(\beta\) is the first Betti number (the genus of the tropical curve). The standard **Kirchhoff Laplacian** \(\Delta_\Gamma\) on \(L^2(\Gamma)=\bigoplus_{e}L^2(0,\ell_e)\) is
\[
\Delta_\Gamma f=-f''\quad\text{on each edge},\qquad
f\text{ continuous at all }v\in V,\qquad
\sum_{e\ni v}\partial_{\nu_e}f(v)=0,
\]
where \(\partial_{\nu_e}\) is the outward normal derivative. It is nonnegative self-adjoint with discrete spectrum
\[
0=\lambda_0<\lambda_1\le \lambda_2\le\cdots,\qquad \lambda_n\to\infty,
\]
zero simple for connected \(\Gamma\). For \(s>0\), \(\Delta_\Gamma^s\) is defined by the spectral theorem, with eigenvalues \(\lambda_n^s\) (\(n\ge0\)).

**Main conclusions.**

1. **Fractional Riemann–Liouville period determinant.** The Riemann–Liouville fractional integral of a harmonic \(1\)-form along an edge produces the fractional edge moments \(m_e(s)=\ell_e^{s+1}/\Gamma(s+2)\). For an integral cycle basis with matrix \(C\), the fractional period Gram matrix \(T_s=C\,\mathrm{diag}(m_e(s))\,C^{\mathsf T}\) satisfies the exact Cauchy–Binet/spanning-tree identity
   \[
   \det T_s=\Gamma(s+2)^{-\beta}\sum_{T\text{ spanning tree}}\prod_{e\notin T}\ell_e^{s+1}.
   \]
   At \(s=0\), this is the squared covolume of the tropical period lattice; for unit lengths it equals \(\tau(G)=|K(G)|\), the number of spanning trees and the order of the critical group. The exact second derivative and the large-\(s\) asymptotics are determined by the matroid of spanning trees and the minimum spanning tree.
2. **Spectral fractional Laplacian on metric graphs.** For \(\zeta_{\Gamma,s}(z)=\sum_{n\ge1}\lambda_n^{-sz}=\zeta_\Gamma(sz)\),
   \[
   \zeta_{\Gamma,s}(0)=\zeta_\Gamma(0)=-\frac{\beta+1}{2},\qquad
   \operatorname{Tr}e^{-t\Delta_\Gamma^s}
   =\frac{L\,\Gamma\!\left(1+\frac1{2s}\right)}{\pi}\,t^{-\frac1{2s}}
   +\frac{1-\beta}{2}+o(1)\quad(t\downarrow0).
   \]
   Moreover \(\det'(\Delta_\Gamma^s)=(\det'\Delta_\Gamma)^s\) and \(\det'(\Delta_{\lambda\Gamma}^s)=\lambda^{s(\beta+1)}\det'(\Delta_\Gamma^s)\). For an equilateral graph of edge length \(\ell\), the imported exact quantum-graph determinant formula of Harrison–Weyand gives the **fractional Matrix–Tree determinant formula**
   \[
   \det'(\Delta_{\Gamma_\ell}^s)
   =\left(\frac{E\,2^E\,\ell^{\beta+1}}{\prod_{v\in V} d_v}\,\tau(G)\right)^s
   =\left(\frac{E\,2^E\,\ell}{\prod_{v\in V} d_v}\,\det T_0\right)^s .
   \]
3. **Sharp positivity-order threshold.** Let \(K_t^{(s)}(x,y)\) be the heat kernel of \(e^{-t\Delta_\Gamma^s}\). For \(0<s\le1\), \(K_t^{(s)}\ge0\) for all \(t>0\). For \(s>1\) positivity fails: on a circle of length \(L\) the exact local scaling limit is the inverse Fourier transform of \(e^{-|\xi|^{2s}}\), which changes sign whenever \(2s>2\); explicit negative values occur for the circle fractional heat kernel at \(s=3/2,2\) and \(t=1/2\). Thus the fractional-order Markov/positivity threshold on metric graphs is exactly \(s=1\).
4. **Order-one check against tropical resistance.** If \(R(x,y)\) is the effective resistance on \(\Gamma\) and \(G_1(x,y)\) the mean-zero Green kernel of \(\Delta_\Gamma\), then \(R(x,y)=G_1(x,x)+G_1(y,y)-2G_1(x,y)\) and hence
   \[
   \zeta_\Gamma(1)=\operatorname{Tr}\Delta_\Gamma^{-1}
   =\int_\Gamma G_1(x,x)\,dx
   =\frac{1}{2L}\int_\Gamma\int_\Gamma R(x,y)\,dx\,dy.
   \]
   This is checked symbolically for intervals, circles and the three-star.

---

## 1. Imported facts and conventions

The following are imported, not claimed as new; exact sources are in `sources.md`.

* **(I1) Riemann–Liouville calculus.** For \(s>0\) the left-sided Riemann–Liouville fractional integral on an interval starting at \(u=0\) is
  \[
  (I_{0+}^s f)(x)=\frac1{\Gamma(s)}\int_0^x(x-t)^{s-1}f(t)\,dt .
  \]
  In particular \(I_{0+}^s 1=x^s/\Gamma(s+1)\). (Samko–Kilbas–Marichev; Kilbas–Srivastava–Trujillo.)
* **(I2) Spectral fractional powers.** For a nonnegative self-adjoint operator \(A\) with spectral resolution, \(A^s\) is defined by functional calculus; for \(s>0\) and \(t>0\), \(e^{-tA^s}\) is the corresponding spectral semigroup. (Seeley; Haase.)
* **(I3) Metric-graph spectral zeta at zero.** For any compact connected metric graph \(\Gamma\) with \(V\) vertices and \(E\) edges, the spectral zeta function \(\zeta_\Gamma(w)=\sum_{n\ge1}\lambda_n^{-w}\) has a simple pole at \(w=\frac12\) with residue \(L/(2\pi)\), extends meromorphically near \(w=0\), and
  \[
  \zeta_\Gamma(0)=\frac{\chi(G)}{2}-1=\frac{V-E-2}{2}=-\frac{\beta+1}{2},
  \qquad \chi(G)=V-E .
  \]
  (Jorgenson–Karlsson–Smajlović, arXiv:2611.37890, 2026; also computable from the standard quantum-graph heat expansion.) We use this only for the value at \(0\) and the residue at \(1/2\).
* **(I4) Equilateral quantum-graph determinant.** Let \(\Gamma_\ell\) be connected with every edge of length \(\ell\), degrees \(d_v\) counting half-edges, and \(\tau(G)\) the number of combinatorial spanning trees of the underlying multigraph (loops are never in a tree). Then
  \[
  \det{}'(\Delta_{\Gamma_\ell})
  =\frac{E\,2^E\,\ell^{\beta+1}}{\prod_{v\in V}d_v}\,\tau(G),
  \qquad \det{}'(\Delta_\Gamma):=\exp\!\big(-\zeta_\Gamma'(0)\big).
  \]
  (Harrison–Weyand, *Can one hear the spanning trees of a quantum graph?*, arXiv:2209.01284v2, Theorem 3.) The formula is consistent with direct spectral computation for the circle, interval, three-star, theta graph and bouquet of two loops (Section 4).
* **(I5) Matrix-tree and tropical Jacobian.** Kirchhoff's matrix-tree theorem: \(\tau(G)\) equals any cofactor of the combinatorial Laplacian and, for a connected graph, is the order of the critical (sandpile/Jacobian) group \(K(G)\). On a metric graph, \(H_1(\Gamma,\mathbb Z)\subset H_1(\Gamma,\mathbb R)\cong\mathbb R^\beta\) is the tropical period lattice and the tropical Jacobian is \(\operatorname{Jac}(\Gamma)=H^0(\Omega)^*/H_1(\Gamma,\mathbb Z)\). (Baker–Norine; Mikhalkin–Zharkov; standard algebraic graph theory.)
* **(I6) Subordination and Fourier inversion.** For \(0<s<1\), \(e^{-t\lambda^s}=\int_0^\infty e^{-u\lambda}\,\rho_{s,t}(u)\,du\) with a probability density \(\rho_{s,t}\ge0\) (Bochner subordination, \(s\mapsto\lambda^s\) Bernstein). The heat semigroup \(e^{-u\Delta_\Gamma}\) is positivity preserving on a metric graph. Fourier inversion on \(\mathbb R\) is used below for the stable scaling kernel; all moment arguments are elementary.

---

## 2. Theorem 1: the fractional Riemann–Liouville period determinant

### 2.1 Fractional edge moments from RL integration of harmonic forms

Orient every edge \(e\) and write a \(1\)-form as \(\omega=\sum_e\omega_e\,dx_e\) with constants \(\omega_e\in\mathbb C\). A **harmonic \(1\)-form** on \(\Gamma\) is a tuple \(\omega=(\omega_e)_{e\in E}\) satisfying Kirchhoff at every vertex:
\[
\sum_{e\ni v}\sigma_{ve}\,\omega_e=0\qquad(v\in V),
\]
where \(\sigma_{ve}=\pm1\) records whether \(e\) leaves or enters \(v\). The space \(H^0(\Omega)\) of harmonic \(1\)-forms has dimension \(\beta=E-V+1\) and is the cycle space \(\{x\in\mathbb C^E:Bx=0\}\) of the incidence matrix.

On an oriented edge \(e=[0,\ell_e]\) the restriction of \(\omega\) is the constant \(1\)-form \(\omega_e\,dx\). Its left-sided RL fractional integral is
\[
(I_{0+}^s\omega)_e(x)
=\frac{\omega_e}{\Gamma(s)}\int_0^x(x-t)^{s-1}\,dt
=\frac{\omega_e\,x^s}{\Gamma(s+1)},\qquad 0\le x\le\ell_e,
\]
for \(s>0\). Integrating this \(0\)-form along the edge gives the **fractional edge moment**
\[
m_e(s):=\int_0^{\ell_e}\frac{x^s}{\Gamma(s+1)}\,dx
=\frac{\ell_e^{s+1}}{\Gamma(s+2)} . \tag{2.1}
\]
Equivalently, if \(u_e(x)=(I_{0+}^s\omega)_e(x)\), then \(\int_e u_e\,dx=m_e(s)\,\omega_e\). Formula (2.1) extends meromorphically in \(s\) and is positive for real \(s>-1\).

Choose an integral cycle basis \(c_1,\dots,c_\beta\in H_1(\Gamma,\mathbb Z)\), represented as the rows of a \(\beta\times E\) integer matrix \(C=(c_{ie})\). Define the **fractional period Gram matrix**
\[
(T_s)_{ij}:=\sum_{e\in E}c_{ie}c_{je}\,m_e(s)
=\sum_e c_{ie}c_{je}\,\frac{\ell_e^{s+1}}{\Gamma(s+2)},\qquad
T_s=C\,\operatorname{diag}\big(m_e(s)\big)\,C^{\mathsf T}. \tag{2.2}
\]
Changing the integral cycle basis by \(U\in\mathrm{GL}_\beta(\mathbb Z)\) sends \(T_s\mapsto U T_sU^{\mathsf T}\), so \(\det T_s\) is independent of the basis (and even of its sign).

### 2.2 Exact determinant theorem

**Theorem 1.1 (Fractional period determinant of a tropical curve).**
Let \(\Gamma\) be a compact connected metric graph of genus \(\beta=E-V+1\), and let \(T_s\) be defined by (2.2). For every real \(s>-1\),
\[
\boxed{\ \det T_s
=\Gamma(s+2)^{-\beta}\sum_{T\text{ spanning tree of }G}\ \prod_{e\notin T}\ell_e^{\,s+1}\ } \tag{2.3}
\]
where the sum is over the \(\tau(G)\) combinatorial spanning trees of \(G\).

Consequently:

1. \(T_s\) is positive definite for \(s>-1\). At \(s=0\),
   \[
   \det T_0=\sum_{T}\prod_{e\notin T}\ell_e
   =\left(\prod_{e\in E}\ell_e\right)\sum_T\prod_{e\in T}\ell_e^{-1}
   =\left(\prod_e\ell_e\right)\tau_{1/\ell}(G), \tag{2.4}
   \]
   the weighted spanning-tree enumerator with conductances \(1/\ell_e\). If all \(\ell_e=1\), then \(\det T_0=\tau(G)=|K(G)|\). Geometrically, \(\sqrt{\det T_0}\) is the covolume of the tropical period lattice \(H_1(\Gamma,\mathbb Z)\) in the Hilbert space \((H_1(\Gamma,\mathbb R),\langle x,y\rangle_\ell=\sum_e\ell_e x_ey_e)\).
2. Let \(a_T:=\sum_{e\notin T}\log\ell_e\) and
   \[
   p_s(T):=\frac{e^{(s+1)a_T}}{\sum_{T'}e^{(s+1)a_{T'}}}.
   \]
   Then
   \[
   \frac{d^2}{ds^2}\log\det T_s
   =\operatorname{Var}_{p_s}(a_T)-\beta\,\psi'(s+2), \tag{2.5}
   \]
   where \(\psi=\Gamma'/\Gamma\) and \(\psi'(x)=\sum_{n\ge0}(x+n)^{-2}>0\). Hence \(\log\det T_s\) need not be convex; it is eventually strictly concave as \(s\to+\infty\) (and is strictly concave for all \(s>-1\) if all \(a_T\) coincide, e.g. for equilateral graphs).
3. Let
   \[
   A_{\max}:=\max_T a_T
   =\log\prod_{e\in E}\ell_e-\min_T\sum_{e\in T}\log\ell_e
   =\log\!\left(\frac{\prod_e\ell_e}{\min_T\prod_{e\in T}\ell_e}\right),
   \]
   and let \(N_{\max}=\#\{T:a_T=A_{\max}\}\). If not all \(a_T\) coincide, then with \(c=\max\{a_T:a_T<A_{\max}\}\) (so \(c<A_{\max}\)),
   \[
   \det T_s
   =\frac{N_{\max}\,e^{(s+1)A_{\max}}}{\Gamma(s+2)^\beta}
   \left(1+O\!\left(e^{-(A_{\max}-c)s}\right)\right)\qquad(s\to+\infty),
   \]
   while if all \(a_T=A_{\max}\) the equality without the \(O(\cdot)\) holds. In all cases
   \[
   \lim_{s\to+\infty}\frac1s\log\!\big(\Gamma(s+2)^\beta\det T_s\big)=A_{\max}. \tag{2.6}
   \]

**Proof.**
By Cauchy–Binet,
\[
\det T_s
=\sum_{\substack{S\subset E\\ |S|=\beta}}
\det(C_S)^2\prod_{e\in S}m_e(s),
\]
where \(C_S\) is the \(\beta\times\beta\) submatrix with columns \(S\). We use the standard cycle-matroid minor lemma:

*Lemma.* For a cycle basis matrix \(C\) of a connected graph, \(\det(C_S)\in\{0,\pm1\}\), and \(\det(C_S)\ne0\) if and only if \(E\setminus S\) is a spanning tree.  
*Proof of lemma.* Choose a spanning tree \(T_0\). The fundamental cycle matrix with non-tree columns ordered first has the form \([I_\beta\mid N]\), where \(N\) is a network matrix; it is totally unimodular (equivalently, its maximal minors are \(\pm1\) exactly for column sets whose complements are bases of the cographic matroid, i.e. spanning trees). Any other primitive integral cycle basis differs from this one by a matrix in \(\mathrm{GL}_\beta(\mathbb Z)\), which preserves all maximal minors up to sign. \(\square\)

Thus the only nonzero terms have \(S=E\setminus T\) with \(T\) a spanning tree, and then \(\det(C_S)^2=1\). This gives (2.3).

Positivity of \(m_e(s)>0\) for \(s>-1\) gives positive definiteness of \(T_s=C\,\mathrm{diag}(m_e)\,C^{\mathsf T}\) because \(C\) has full row rank. Formula (2.4) is immediate, and the covolume statement is the standard Gram-determinant formula for the lattice generated by rows of \(C\).

Write \(\det T_s=\Gamma(s+2)^{-\beta}\sum_T e^{(s+1)a_T}\). Differentiating twice,
\[
(\log\det T_s)''=\operatorname{Var}_{p_s}(a_T)-\beta(\log\Gamma)''(s+2)
=\operatorname{Var}_{p_s}(a_T)-\beta\psi'(s+2),
\]
which is (2.5). As \(s\to\infty\), \(p_s\) concentrates on the maximal set \(a_T=A_{\max}\), so \(\operatorname{Var}_{p_s}(a_T)\to0\) exponentially (or is identically \(0\)); meanwhile \(\psi'(s+2)\sim 1/(s+2)\), so the second derivative is eventually negative. The asymptotic formula is immediate from factoring out \(e^{(s+1)A_{\max}}\) in the finite sum; (2.6) follows from \(\log\Gamma(s+2)=o(s^2)\) (indeed \(\sim s\log s\)) and \(A_{\max}\) being fixed. \(\square\)

**Remark.** At \(s=0\), (2.3)–(2.4) are the tropical period/spanning-tree covolume formula. Formula (2.3) is its exact fractional-\(s\) interpolation. If one uses the RL fractional derivative instead, the same moments appear through analytic continuation of \(\ell_e^{s+1}/\Gamma(s+2)\), with poles at \(s=-1,-2,\dots\).

---

## 3. Theorem 2: spectral fractional Laplacian, heat trace and fractional determinants

Let \(\zeta_{\Gamma,s}(z):=\operatorname{Tr}'(\Delta_\Gamma^s)^{-z}=\sum_{n\ge1}\lambda_n^{-sz}\), where the prime denotes omission of the zero eigenvalue.

**Theorem 2.1 (Fractional spectral zeta and heat trace).**
For every \(s>0\),
\[
\zeta_{\Gamma,s}(z)=\zeta_\Gamma(sz)\qquad(\Re z>1/(2s)), \tag{3.1}
\]
the continuation is analytic at \(z=0\), and
\[
\zeta_{\Gamma,s}(0)=\zeta_\Gamma(0)=-\frac{\beta+1}{2},\qquad
\det{}'(\Delta_\Gamma^s)=e^{-\zeta'_{\Gamma,s}(0)}
=(\det{}'\Delta_\Gamma)^s. \tag{3.2}
\]
Moreover, as \(t\downarrow0\),
\[
\boxed{\ \operatorname{Tr}e^{-t\Delta_\Gamma^s}
=\frac{L\,\Gamma\!\left(1+\frac1{2s}\right)}{\pi}\,t^{-\frac1{2s}}
+\frac{1-\beta}{2}+o(1). \ } \tag{3.3}
\]
If all edge lengths are scaled by \(\lambda>0\) (i.e. \(\Gamma\mapsto\lambda\Gamma\)), then
\[
\zeta_{\lambda\Gamma}(w)=\lambda^{2w}\zeta_\Gamma(w),\qquad
\det{}'(\Delta_{\lambda\Gamma}^s)
=\lambda^{s(\beta+1)}\det{}'(\Delta_\Gamma^s),\qquad
\det{}'(\Delta_{\lambda\Gamma})=\lambda^{\beta+1}\det{}'(\Delta_\Gamma). \tag{3.4}
\]

**Proof.**
Equation (3.1) is immediate from \((\lambda_n^s)^{-z}=\lambda_n^{-sz}\); (3.2) follows by differentiating at \(z=0\) and using \(\zeta_\Gamma(0)=-(\beta+1)/2\) from (I3).

For (3.3), put \(K(t):=\operatorname{Tr}e^{-t\Delta_\Gamma^s}=1+K^*(t)\) with \(K^*(t)=\sum_{n\ge1}e^{-t\lambda_n^s}\). For \(\Re z>1/(2s)\),
\[
\Gamma(z)\zeta_{\Gamma,s}(z)=\int_0^\infty t^{z-1}K^*(t)\,dt.
\]
The meromorphic structure of \(\zeta_{\Gamma,s}(z)=\zeta_\Gamma(sz)\) gives a simple pole at \(z=1/(2s)\) with residue \(\frac{1}{s}\operatorname{Res}_{w=1/2}\zeta_\Gamma(w)=\frac{L}{2\pi s}\), and no pole at \(z=0\), where its value is \(\zeta_\Gamma(0)\). Shifting the Mellin contour to the left across \(z=1/(2s)\) and \(z=0\) yields
\[
K^*(t)= \Gamma\!\left(\frac1{2s}\right)\frac{L}{2\pi s}\,t^{-1/(2s)}
+\zeta_\Gamma(0)+o(1).
\]
Since \(\Gamma(\frac1{2s})\frac{L}{2\pi s}=L\Gamma(1+\frac1{2s})/\pi\), and \(K=1+K^*\), the constant term is \(1-(β+1)/2=(1-β)/2\), giving (3.3). (The \(o(1)\) remainder follows by shifting the contour to \(\Re z=-\delta\), using the exponential decay of \(\Gamma\) on vertical lines and polynomial bounds for \(\zeta_\Gamma\).)

For scaling, eigenvalues scale as \(\lambda^{-2}\), so \(\zeta_{\lambda\Gamma}(w)=\lambda^{2w}\zeta_\Gamma(w)\). Differentiating \(\zeta_{\lambda\Gamma,s}(z)=\lambda^{2sz}\zeta_\Gamma(sz)\) at \(z=0\) gives
\[
-\zeta'_{\lambda\Gamma,s}(0)
=s\bigl[-\zeta'_\Gamma(0)-2\log\lambda\,\zeta_\Gamma(0)\bigr]
=s\bigl[\log\det{}'\Delta_\Gamma+(\beta+1)\log\lambda\bigr],
\]
which is (3.4). \(\square\)

### 3.1 Fractional determinant of an equilateral graph and a link to the critical group

Combining (3.2) with the imported exact equilateral formula (I4) gives immediately:

**Corollary 2.2 (Fractional Matrix–Tree determinant).**
Let \(\Gamma_\ell\) be connected equilateral with all edge lengths \(\ell\). Then for every \(s>0\),
\[
\boxed{\
\det{}'(\Delta_{\Gamma_\ell}^s)
=\left(\frac{E\,2^E\,\ell^{\beta+1}}{\prod_{v\in V}d_v}\,\tau(G)\right)^s
=\left(\frac{E\,2^E\,\ell}{\prod_{v\in V}d_v}\,\det T_0\right)^s . \ } \tag{3.5}
\]
In particular, for the unit-length metric graph \(\Gamma_1\),
\[
\det{}'(\Delta_{\Gamma_1}^s)
=\left(\frac{E\,2^E}{\prod_{v\in V}d_v}\,|K(G)|\right)^s, \tag{3.6}
\]
because \(\tau(G)=|K(G)|\) is the order of the critical group. Equation (3.5) is the exact relation between the fractional spectral determinant and the fractional RL period determinant at \(s=0\).

**Proof.** (3.5) is (3.2) substituted into (I4); \(\det T_0=\ell^\beta\tau(G)\) by (2.4) at unit weights. Then (3.6) uses (I5). \(\square\)

### 3.2 Order-one Green kernel and tropical effective resistance

**Proposition 2.3.** Let \(G_1(x,y)\) be the mean-zero Green kernel of \(\Delta_\Gamma\) (i.e. \(-\Delta_xG_1(x,y)=\delta_y(x)-1/L\), \(\int_\Gamma G_1(x,y)\,dx=0\)), and let \(R(x,y)\) be the effective resistance between \(x,y\in\Gamma\). Then
\[
R(x,y)=G_1(x,x)+G_1(y,y)-2G_1(x,y), \tag{3.7}
\]
and consequently
\[
\boxed{\ \zeta_\Gamma(1)=\operatorname{Tr}\Delta_\Gamma^{-1}
=\int_\Gamma G_1(x,x)\,dx
=\frac{1}{2L}\int_\Gamma\int_\Gamma R(x,y)\,dx\,dy.\ } \tag{3.8}
\]

**Proof.** For \(x,y\in\Gamma\), \(u(z):=G_1(x,z)-G_1(y,z)\) satisfies \(-\Delta_zu=\delta_x-\delta_y\) and \(\int_\Gamma u=0\); \(u\) is the voltage potential of a unit current injected at \(x\) and extracted at \(y\). Its energy/dissipated power is the effective resistance:
\[
R(x,y)=\int_\Gamma |\nabla u|^2=\int_\Gamma u(-\Delta u)
=u(x)-u(y)=G_1(x,x)-2G_1(x,y)+G_1(y,y),
\]
which is (3.7). (For the energy identity \(\int u(-\Delta u)=u(x)-u(y)\) integrate by parts on each edge and use Kirchhoff; diagonal terms combine to the voltage difference.) Let \(A:=\int_\Gamma G_1(z,z)\,dz=\operatorname{Tr}\Delta_\Gamma^{-1}\). Integrating (3.7) over \(y\in\Gamma\) and using \(\int_\Gamma G_1(x,y)\,dy=0\) and \(\int_\Gamma G_1(y,y)\,dy=A\),
\[
\int_\Gamma R(x,y)\,dy=L\,G_1(x,x)+A.
\]
Integrating over \(x\) gives \(\int\int R=L A+L A=2LA\), proving (3.8). \(\square\)

---

## 4. Theorem 3: the sharp positivity-order threshold

Let \(K_t^{(s)}(x,y)\) be the integral kernel of \(e^{-t\Delta_\Gamma^s}\) (including the zero mode; on a connected graph it is the heat kernel of the fractional semigroup).

**Theorem 3.1 (Sharp threshold).**
1. If \(0<s\le1\), then \(K_t^{(s)}(x,y)\ge0\) for all \(t>0\) and all \(x,y\in\Gamma\); equivalently \(e^{-t\Delta_\Gamma^s}\) is positivity preserving.
2. If \(s>1\), positivity fails on the circle \(\mathbb S^1_L\). More precisely, set
   \[
   p_s(z):=\frac{1}{2\pi}\int_{\mathbb R}e^{-|\xi|^{2s}}e^{i\xi z}\,d\xi .
   \]
   For \(2s>2\), \(p_s\) changes sign. On the circle of length \(L\), for every \(x_0\) and every \(z\in\mathbb R\),
   \[
   \lim_{t\downarrow0} t^{\frac1{2s}}\,
   K_t^{(s)}\!\bigl(x_0+t^{\frac1{2s}}z,\,x_0\bigr)
   =p_s(z). \tag{4.1}
   \]
   Hence \(K_t^{(s)}\) takes negative values for all sufficiently small \(t>0\); equivalently \(e^{-t\Delta_{\mathbb S^1_L}^s}\) is not positivity preserving. The same conclusion holds on an interval with Neumann–Kirchhoff endpoints by even reflection to a circle.

**Proof.**
(1) For \(0<s<1\), \(\lambda\mapsto\lambda^s\) is a Bernstein function and the Bochner subordination formula gives
\[
e^{-t\lambda^s}=\int_0^\infty e^{-u\lambda}\,\rho_{s,t}(u)\,du,\qquad
\rho_{s,t}(u)\ge0,\quad \int_0^\infty\rho_{s,t}(u)\,du=1.
\]
By spectral calculus,
\[
e^{-t\Delta_\Gamma^s}=\int_0^\infty e^{-u\Delta_\Gamma}\,\rho_{s,t}(u)\,du.
\]
The metric-graph heat semigroup \(e^{-u\Delta_\Gamma}\) is positivity preserving (maximum principle / Dirichlet form), hence so is the positive mixture. For \(s=1\) this is the usual heat semigroup. This proves (1).

(2) Identify \(\mathbb S^1_L\) with \(\mathbb R/L\mathbb Z\); its Laplacian has eigenfunctions \(e^{2\pi inx/L}\) with eigenvalues \((2\pi n/L)^2\), \(n\in\mathbb Z\). Thus
\[
K_t^{(s)}(x,y)=\frac1L\sum_{n\in\mathbb Z}e^{-t(2\pi n/L)^{2s}}e^{2\pi in(x-y)/L}.
\]
Set \(\eta=t^{1/(2s)}\) and \(x=x_0+\eta z\), \(y=x_0\). Then
\[
\eta\,K_t^{(s)}(x_0+\eta z,x_0)
=\frac{1}{2\pi}\left(\frac{2\pi\eta}{L}\right)
\sum_{n\in\mathbb Z}e^{-|\eta 2\pi n/L|^{2s}}e^{i(\eta 2\pi n/L)z}.
\]
With \(h=2\pi\eta/L\to0\), this is the Riemann sum with mesh \(h\) for the Schwartz function \(\xi\mapsto e^{-|\xi|^{2s}}e^{i\xi z}\):
\[
\eta K_t^{(s)}(x_0+\eta z,x_0)\longrightarrow
\frac1{2\pi}\int_{\mathbb R}e^{-|\xi|^{2s}}e^{i\xi z}\,d\xi=p_s(z),
\]
which proves (4.1).

It remains to prove that \(p_s\) changes sign for \(2s>2\). Since \(e^{-|\xi|^{2s}}\) is Schwartz, its inverse Fourier transform \(p_s\) is Schwartz and \(\int_{\mathbb R}p_s(z)\,dz=1\). Suppose for contradiction \(p_s\ge0\). Then \(p_s\) is a probability density with characteristic function
\[
\widehat p_s(\xi):=\int_{\mathbb R}e^{i\xi z}p_s(z)\,dz=e^{-|\xi|^{2s}}.
\]
Because \(2s>2\), \(\widehat p_s(\xi)=1-|\xi|^{2s}+O(|\xi|^{4s})\), so its second derivative at \(0\) exists and equals \(0\). On the other hand, by the nonnegative-density moment argument (Fatou applied to \((1-\cos hz)/h^2\)),
\[
\int_{\mathbb R}\frac{z^2}{2}\,p_s(z)\,dz
\le\liminf_{h\to0}\frac{1-\widehat p_s(h)}{h^2}
=\liminf_{h\to0}|h|^{2s-2}=0.
\]
Hence \(p_s\) is supported at \(\{0\}\); since it is a density (or Schwartz function) with integral \(1\), this is impossible (its characteristic function would be identically \(1\), not \(e^{-|\xi|^{2s}}\)). Therefore \(p_s\) takes a negative value \(p_s(z_0)<0\). By (4.1), for small \(t>0\),
\[
K_t^{(s)}\!\bigl(x_0+t^{1/(2s)}z_0,x_0\bigr)<0,
\]
so positivity fails. \(\square\)

**Remark 4.1.** The proof of failure for \(s>1\) is completely explicit on the circle and interval. For a general compact metric graph, the same local scaling limit (4.1) holds away from vertices by the standard pseudodifferential parametrix of the spectral fractional operator \(\Delta_\Gamma^s\); we do not need that extension for the sharp threshold statement, since the circle is a metric graph. (The general local limit follows from the same Seeley/pseudodifferential construction as in (I2).)

**Numerical checks (see `verify.py`).** On the circle of length \(2\pi\), at \(s=3/2,t=1/2,x-y=\pi\) one finds \(K_t^{(s)}=-0.0280801496\ldots<0\), and at \(s=2,t=1/2\) one finds \(K_t^{(s)}=-0.0338029811\ldots<0\); at \(s=1\) the value is positive. Also \(p_s(4),p_s(5)<0\) for \(s=1.2,1.5,2\), while \(p_{1/2}(z)=1/(\pi(1+z^2))>0\) and \(p_1(z)=e^{-z^2/4}/(2\sqrt\pi)>0\).

---

## 5. Proof status, novelty and limitations

### Proved in this report
* Theorem 1.1: fractional RL period determinant (2.3), covolume/matrix-tree specialization (2.4), exact second-derivative formula (2.5), large-\(s\) asymptotics (2.6).
* Theorem 2.1: fractional zeta identity (3.1), \(\zeta_{\Gamma,s}(0)=-(\beta+1)/2\), fractional determinant scaling (3.2)/(3.4), fractional heat-trace asymptotics (3.3) (using imported (I3)).
* Corollary 2.2: fractional determinant of equilateral metric graphs (3.5)–(3.6), conditional only on imported (I4) and matrix-tree (I5).
* Proposition 2.3: Green kernel/effective resistance/trace formula (3.7)–(3.8), proved from first principles using standard network interpretation.
* Theorem 3.1: positivity for \(0<s\le1\) and failure for \(s>1\) on the circle/interval (local scaling + sign change of \(p_s\)).

### Imported (not claimed new)
* Riemann–Liouville definitions and spectral functional calculus (I1)–(I2).
* \(\zeta_\Gamma(0)=-(β+1)/2\) and pole/residue at \(w=1/2\) (I3, Jorgenson–Karlsson–Smajlović 2026).
* Equilateral quantum-graph determinant (I4, Harrison–Weyand 2023).
* Matrix-tree theorem, critical group, tropical Jacobian and effective resistance (I5).
* Bochner subordination, heat-kernel positivity, Fourier inversion (I6).

### Verified deterministically
`verify.py` runs 113 symbolic/numerical checks with mpmath at 60 decimal digits:
* Cauchy–Binet/spanning-tree determinants for fractional \(T_s\) on theta, bouquet and \(K_4\) with rational \(s\) and lengths; cycle-minors squared in \(\{0,1\}\); matrix-tree counts \(\tau(G)\).
* Positivity, exact second-derivative formula and large-\(s\) normalized asymptotics for \(T_s\) on \(K_4\).
* Exact Riemann/Hurwitz-zeta computations of \(\zeta(0)\), \(\zeta'(0)\) and \(\det'\) for five equilateral graphs; fractional determinant and scaling laws; spectral/period determinant link.
* Numerical fractional heat-trace leading and constant terms for circle and interval; local scaling limit \(p_s\); exact Cauchy/Gaussian kernels; sign changes for \(s>1\) and negative circle heat-kernel values.
* RL edge-moment identity; Green-resistance trace identity against exact spectral sums for interval, circle and three-star.

### Open / conditional / not claimed
* Nonpositivity for all compact metric graphs for \(s>1\) beyond circle/interval (expected from the local parametrix; standard but not proved here in detail).
* Explicit determination of the full fractional period spectrum beyond the determinant (e.g. individual eigenvalues of \(T_s\) in terms of spanning-tree matroid bases) is open.
* Literature priority is not certified; novelty labels below are conservative and based on the archive scan (`results/README.md` and fractional volumes; the archive's `fractional_differential_geometry_findings.tex`, Open point 4, explicitly left fractional Laplacians on continuous metric graphs unanalysed).

### Relation to the archive
The archive `results/fractional_differential_geometry_findings.tex` (Part V, Open point 4) explicitly states that the continuous metric-graph fractional Laplacian with Kirchhoff conditions was not defined or analyzed. The present report supplies a complete spectral/fractional analysis in the continuous metric-graph setting, including exact determinant formulas, the sharp positivity threshold and RL fractional period moments; it does not re-prove any archived theorem.

---

## 6. References (full bibliographic details in `sources.md`)

1. S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993.
2. A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006.
3. R. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967), 288–307; M. Haase, *The Functional Calculus for Sectorial Operators*, Birkhäuser, 2006.
4. G. Chinta, J. Jorgenson, A. Karlsson, *Zeta functions of quantum graphs*, J. Phys. A 45 (2012); J. Jorgenson, A. Karlsson, L. Smajlović, *An evaluation of spectral zeta functions of metric graphs at any integer argument*, arXiv:2611.37890 (2026).
5. J. Harrison, T. Weyand, *Can one hear the spanning trees of a quantum graph?*, arXiv:2209.01284v2 (2023), Theorem 3.
6. M. Baker, S. Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*, Adv. Math. 215 (2007); G. Mikhalkin, I. Zharkov, *Tropical curves, their Jacobians and theta functions*, 2008.
7. R. L. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*, de Gruyter, 2012.
8. G. Kirchhoff, *Über die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. 72 (1847), 497–508.
