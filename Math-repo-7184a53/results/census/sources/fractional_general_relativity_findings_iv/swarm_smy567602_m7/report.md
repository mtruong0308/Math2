# Multi-plane fractional thin-lens chains: Fermat functional, global existence and properness

**Member:** `m7`  
**Swarm:** `smy567602`  
**Direction:** `d4` (target P5, Part III, multi-plane fractional lensing)  
**Status:** complete reduced-model theorem with explicit constants and deterministic verification. No priority claim is made.

---

## 0. Result in one paragraph

Part III of the findings volume left open whether a chain of fractional thin-lens screens has a well-defined total deflection and arrival-time functional. We settle that question for a finite chain of fractional point lenses of arbitrary orders \(0<s_j<2\) on a flat-FLRW line of sight. Using the standard multi-plane thin-lens recursion expressed in reduced deflections, we construct the multi-plane Fermat arrival-time functional \(\mathcal T_\beta(X_1,\dots,X_N)\), prove that its critical points are exactly the multi-plane images, and prove that it is coercive with an explicit quadratic lower bound. Consequently, for **every** source position \(\beta\in\mathbb R^2\), the functional attains a global minimum, which is a finite multi-plane image avoiding all lens centers. We further prove that the multi-plane lens map is proper, so the image set of every source is compact; for every regular source the image set is finite and each image has a unique smooth, locally Lipschitz branch. At a global minimizer the minimal arrival time is continuous in \(\beta\), with explicit lower and (off the atoms) upper bounds. Finally, for regular lenses with bounded \(C^1\) deflections we give an explicit weighted contraction constant \(\Lambda\) in terms of the plane coefficients and Lipschitz constants: if \(\Lambda<1\), the image and total deflection are globally unique and Lipschitz in \(\beta\). All constants are explicit, and the single-plane reduction recovers the archived Fermat function exactly.

---

## 1. Setting: flat-FLRW multi-plane geometry and fractional point lenses

### 1.1 Geometry and distance coefficients

Work on a flat FLRW line of sight with comoving distance coordinate \(\chi\) and scale factor normalized by \(a_0=1\). Let the observer be at \(\chi=0\), let the \(N\ge 1\) thin lens planes be at comoving distances
\[
0=:\chi_0<\chi_1<\cdots<\chi_N<\chi_{N+1}:=\chi_s ,
\]
and let \(\Delta\chi_i:=\chi_{i+1}-\chi_i>0\) for \(i=0,\dots,N\). The source is at comoving distance \(\chi_s\) with angular source position \(\beta\in\mathbb R^2\); angular positions on plane \(j\) are denoted \(\theta_j\in\mathbb R^2\).

In flat FLRW the angular-diameter distances are
\[
D_i=\frac{\chi_i}{1+z_i}=a_i\chi_i,\qquad
D_{ij}=a_j(\chi_j-\chi_i)\quad(i<j),\qquad
D_s=a_s\chi_s,\qquad
D_{is}=a_s(\chi_s-\chi_i),
\]
where \(a_i=(1+z_i)^{-1}\). Define the positive standard multi-plane coefficients
\[
g_i:=\frac{D_{is}}{D_s}=\frac{\chi_s-\chi_i}{\chi_s}\in(0,1),
\qquad
\eta_{ji}:=\frac{D_{ij}D_s}{D_jD_{is}}
=\frac{\chi_s(\chi_j-\chi_i)}{\chi_j(\chi_s-\chi_i)}>0
\quad(1\le i<j\le N),
\tag{1.1}
\]
and the positive Fermat weights
\[
W_j:=\frac{\chi_j}{g_j}
=\frac{\chi_j\chi_s}{\chi_s-\chi_j}
=(1+z_j)\frac{D_jD_s}{D_{js}}>0 .
\tag{1.2}
\]
Equivalently \(h_{ji}:=D_{ij}/D_j=(\chi_j-\chi_i)/\chi_j\) and \(\eta_{ji}=h_{ji}/g_i\).

### 1.2 Fractional point-lens potential and deflection

For a fractional order \(0<s<2\), recall the positive constants from the archived Riesz-kernel calculation
\[
c_{2,s}:=\frac{\Gamma\!\left(\frac{2-s}{2}\right)}{2^s\pi\,\Gamma\!\left(\frac{s}{2}\right)}>0,
\qquad
K_s:=2(2-s)c_{2,s}
=\frac{2^{\,2-s}\Gamma\!\left(2-\frac{s}{2}\right)}{\pi\,\Gamma\!\left(\frac{s}{2}\right)}>0,
\tag{1.3}
\]
with \(\lim_{s\to2^-}K_s=1/\pi\). On the \(j\)-th screen let \(m_j>0\) be the reduced mass and \(a_j\in\mathbb R^2\) the point-lens position. Put
\[
p_j:=3-s_j\in(1,3),\qquad q_j:=4-s_j\in(2,4).
\tag{1.4}
\]
The fractional point-lens potential and its reduced deflection field are
\[
\psi_j(\theta)
:=-\frac{K_{s_j}m_j}{2-s_j}\,|\theta-a_j|^{\,s_j-2}
=-2c_{2,s_j}m_j\,|\theta-a_j|^{\,s_j-2},
\qquad
\alpha_j(\theta):=\nabla_\theta\psi_j(\theta)
=K_{s_j}m_j\,\frac{\theta-a_j}{|\theta-a_j|^{\,q_j}}
\quad(\theta\ne a_j).
\tag{1.5}
\]
Thus \(|\alpha_j(\theta)|=K_{s_j}m_j|\theta-a_j|^{-p_j}>0\), and \(\alpha_j\) points radially outward from \(a_j\). These formulas are the archived single-plane point-lens formulas; they are used as input and re-verified symbolically below. At \(N=1\) they reduce exactly to the archived model, including its GR limit \(s\to2\).

### 1.3 Multi-plane lens map

For \(\theta\in\mathbb R^2\), define recursively, whenever the right-hand side is finite,
\[
\theta_1(\theta):=\theta,\qquad
\theta_j(\theta):=\theta-\sum_{i=1}^{j-1}\eta_{ji}\,\alpha_i\!\bigl(\theta_i(\theta)\bigr)
\quad (j=2,\dots,N).
\tag{1.6}
\]
Define the domain
\[
\Omega:=\left\{\theta\in\mathbb R^2:\ \theta_j(\theta)\text{ is defined and }\theta_j(\theta)\ne a_j
\text{ for every }j=1,\dots,N\right\}.
\tag{1.7}
\]
This is open by induction and continuity. It contains the exterior of a sufficiently large disk: for \(|\theta|\to\infty\), induction gives \(\theta_j(\theta)\to\infty\) and \(\alpha_j(\theta_j(\theta))\to0\), so \(\theta_j(\theta)=\theta+o(1)\).

On \(\Omega\) define the total reduced deflection and the multi-plane lens map
\[
\mathcal A(\theta):=\sum_{j=1}^{N}\alpha_j\!\bigl(\theta_j(\theta)\bigr),
\qquad
\mathcal L(\theta):=\theta-\mathcal A(\theta).
\tag{1.8}
\]
The multi-plane lens equation for a source at \(\beta\) is
\[
\boxed{\ \mathcal L(\theta)=\beta,\qquad\text{i.e.}\qquad
\beta=\theta_1-\sum_{j=1}^{N}\alpha_j(\theta_j),\quad
\theta_j=\theta_1-\sum_{i=1}^{j-1}\eta_{ji}\alpha_i(\theta_i).\ }
\tag{1.9}
\]
In terms of the physical deflection \(\widehat\alpha_i:=\alpha_i/g_i\), equation (1.9) is the standard multi-plane recursion \(\theta_j=\theta_1-\sum_{i<j}(D_{ij}/D_j)\widehat\alpha_i(\theta_i)\) together with \(\beta=\theta_1-\sum_i(D_{is}/D_s)\widehat\alpha_i(\theta_i)\). The reduced form (1.9) is convenient because the source equation has coefficient \(1\), exactly as in the archived single-plane lens equation \(\beta=\theta-\alpha(\theta)\).

### 1.4 Fermat arrival-time functional

For \(X=(X_1,\dots,X_N)\in(\mathbb R^2)^N\) set \(X_0:=0\) and \(X_{N+1}:=\chi_s\beta\). Define
\[
\mathcal T_\beta(X_1,\dots,X_N)
:=\frac12\sum_{i=0}^{N}\frac{|X_{i+1}-X_i|^2}{\chi_{i+1}-\chi_i}
-\sum_{j=1}^{N}W_j\,\psi_j\!\left(\frac{X_j}{\chi_j}\right),
\tag{1.10}
\]
on the domain
\[
\mathcal M_X:=\left\{X\in(\mathbb R^2)^N:\ \frac{X_j}{\chi_j}\ne a_j
\text{ for all }j=1,\dots,N\right\}.
\tag{1.11}
\]
Here \(X_j\) is the transverse comoving ray position at plane \(j\); the first sum is the paraxial geometric path delay between consecutive planes and the second sum is the (reduced) Shapiro delay, with weight \(W_j\). An overall positive factor and a \(\beta\)-only additive constant are immaterial for stationarity; the normalization (1.2) is fixed so that \(N=1\) reproduces the archived Fermat function with coefficient \(1\).

**Proposition 1.1 (Single-plane reduction).** For \(N=1\), with \(\chi_1=\chi_d\), source distance \(\chi_s\), \(\theta=X_1/\chi_d\), and \(C:=\chi_d\chi_s/(\chi_s-\chi_d)=W_1>0\),
\[
\mathcal T_\beta(\chi_d\theta)
=\frac{\chi_s}{2}|\beta|^2
+C\left[\frac12|\theta-\beta|^2-\psi_1(\theta)\right].
\tag{1.12}
\]
In particular, the critical-point equation of \(\mathcal T_\beta\) is exactly the archived fractional thin-lens equation \(\beta=\theta-\nabla\psi_1(\theta)\).

*Proof.* Expanding the three terms of (1.10) gives
\[
\mathcal T_\beta(\chi_d\theta)
=\frac{\chi_s}{2}|\beta|^2
+\frac{\chi_d\chi_s}{2(\chi_s-\chi_d)}|\theta-\beta|^2
-\frac{\chi_d\chi_s}{\chi_s-\chi_d}\psi_1(\theta),
\]
which is (1.12). \(\square\)

---

## 2. Analytic lemma for the fractional point-lens kernel

**Lemma 2.1 (Regularity and derivative bounds).** Fix \(0<s<2\), \(m>0\), \(a\in\mathbb R^2\), and put \(p=3-s\in(1,3)\), \(q=4-s\in(2,4)\), \(K=K_s\) as in (1.3). For \(\psi(\theta)=-2c_{2,s}m|\theta-a|^{s-2}\) and \(\alpha(\theta)=\nabla\psi(\theta)\):

1. \(\psi\in C^\infty(\mathbb R^2\setminus\{a\})\), \(\nabla\psi=\alpha\) on \(\mathbb R^2\setminus\{a\}\), \(\psi<0\), \(\psi(\theta)\to0^-\) as \(|\theta-a|\to\infty\), and \(\psi(\theta)\to-\infty\) as \(\theta\to a\).
2. \(|\alpha(\theta)|=Km\,d^{-p}\) and \(|D\alpha(\theta)|\le \|D\alpha(\theta)\|_{\rm op}=pKm\,d^{-q}\) for \(d:=|\theta-a|>0\), where
\[
D\alpha(\theta)=Km\,d^{-q}\bigl(I-q\,e\,e^{T}\bigr),\qquad e:=\frac{\theta-a}{d},
\tag{2.1}
\]
with eigenvalues \(-pKm\,d^{-q}\) (radial) and \(Km\,d^{-q}\) (tangential).
3. For every compact \(K_0\subset\mathbb R^2\setminus\{a\}\), \(\alpha\) is \(C^\infty\) on \(K_0\).

*Proof.* Away from \(a\), \(d^{s-2}\) is smooth and
\[
\nabla\psi=-2c_{2,s}m(s-2)d^{s-3}e
=2(2-s)c_{2,s}m\,d^{s-3}e
=Km\,d^{-p}e=Km\,d^{-q}(\theta-a),
\]
using \(2c_{2,s}(2-s)=K_s\), \(p=3-s\), \(q=4-s=p+1\). Differentiating \(Km d^{-q}(\theta-a)\) yields (2.1); the eigenvalues are \(1-q=-p\) radial and \(1\) tangential. Since \(p>1\), the operator norm is \(pKm d^{-q}\). Statements about limits follow from \(s-2<0\) and \(s-3<0\). \(\square\)

Note that for point masses the potential is **not** \(C^1\) at \(\theta=a_j\): it tends to \(-\infty\) there. This is why the domain (1.7) excludes the atoms and why the lens map is naturally a proper map on a punctured domain.

---

## 3. The multi-plane Fermat principle

**Theorem 3.1 (Critical points equal multi-plane images).** Fix \(\beta\in\mathbb R^2\). Let \(X\in\mathcal M_X\) and define \(\theta_j:=X_j/\chi_j\) for \(j=1,\dots,N\), and
\[
v_i:=\frac{X_{i+1}-X_i}{\chi_{i+1}-\chi_i}\qquad (i=0,\dots,N).
\tag{3.1}
\]
Then \(\nabla\mathcal T_\beta(X)=0\) if and only if the following two conditions hold:
\[
v_0=\theta_1,\qquad
v_{j-1}-v_j=\frac{1}{g_j}\alpha_j(\theta_j)\quad(j=1,\dots,N),
\tag{3.2}
\]
and, equivalently, \(\theta:=\theta_1\in\Omega\) satisfies the multi-plane lens equation (1.9) with recursively defined \(\theta_j(\theta)\). The correspondence is a bijection
\[
\left\{X\in\mathcal M_X:\ \nabla\mathcal T_\beta(X)=0\right\}
\longleftrightarrow
\left\{\theta\in\Omega:\ \mathcal L(\theta)=\beta\right\},
\qquad
X_j=\chi_j\theta_j(\theta).
\tag{3.3}
\]

*Proof.* The geometric part of \(\mathcal T_\beta\) has partial derivative
\[
\frac{\partial}{\partial X_j}\left[
\frac12\frac{|X_j-X_{j-1}|^2}{\Delta\chi_{j-1}}
+\frac12\frac{|X_{j+1}-X_j|^2}{\Delta\chi_j}
\right]
=v_{j-1}-v_j.
\]
The potential term gives, by the chain rule and \(W_j/\chi_j=1/g_j\),
\[
\frac{\partial}{\partial X_j}
\left[-W_j\psi_j\!\left(\frac{X_j}{\chi_j}\right)\right]
=-\frac{W_j}{\chi_j}\alpha_j\!\left(\frac{X_j}{\chi_j}\right)
=-\frac{1}{g_j}\alpha_j(\theta_j).
\]
Hence
\[
\nabla_{X_j}\mathcal T_\beta(X)
=v_{j-1}-v_j-\frac{1}{g_j}\alpha_j(\theta_j),
\tag{3.4}
\]
which proves the equivalence with (3.2). Here \(v_0=(X_1-X_0)/\chi_1=X_1/\chi_1=\theta_1\).

Now suppose (3.2) holds. Then \(v_j=v_0-\sum_{k=1}^j\alpha_k(\theta_k)/g_k=\theta_1-\sum_{k=1}^j\alpha_k(\theta_k)/g_k\). Since \(X_j=\sum_{i=0}^{j-1}\Delta\chi_i v_i\) and \(\chi_k\) are defined by telescoping, for \(j\ge1\)
\[
\theta_j=\frac{X_j}{\chi_j}
=\theta_1-\sum_{k=1}^{j-1}\frac{\chi_j-\chi_k}{\chi_j g_k}\alpha_k(\theta_k)
=\theta_1-\sum_{k=1}^{j-1}\eta_{jk}\alpha_k(\theta_k),
\]
because \((\chi_j-\chi_k)/(\chi_j g_k)=\eta_{jk}\) by (1.1). Thus \(\theta_j=\theta_j(\theta_1)\) recursively, and \(\theta_1\in\Omega\) because \(X_j/\chi_j=\theta_j\ne a_j\). For the source,
\[
\chi_s\beta=X_{N+1}=\sum_{i=0}^{N}\Delta\chi_i v_i
=\chi_s\theta_1-\sum_{k=1}^{N}\frac{\chi_s-\chi_k}{g_k}\alpha_k(\theta_k)
=\chi_s\theta_1-\chi_s\sum_{k=1}^{N}\alpha_k(\theta_k),
\]
since \((\chi_s-\chi_k)/g_k=\chi_s\). Dividing by \(\chi_s\) gives \(\mathcal L(\theta_1)=\beta\).

Conversely, let \(\theta_1\in\Omega\) satisfy (1.9) and set \(X_j:=\chi_j\theta_j(\theta_1)\). From (1.6) and (1.9), for \(i=0,\dots,N\),
\[
\frac{X_{i+1}-X_i}{\Delta\chi_i}
=\theta_1-\sum_{k=1}^{i}\frac{\alpha_k(\theta_k)}{g_k}
\qquad(i<N),\qquad
\frac{X_{N+1}-X_N}{\Delta\chi_N}
=\theta_1-\sum_{k=1}^{N}\frac{\alpha_k(\theta_k)}{g_k},
\]
where the last identity follows from \(\beta=\theta_1-\sum_{k=1}^N\alpha_k\) and \(\chi_s-\chi_k=\chi_s g_k\). Hence \(v_{j-1}-v_j=\alpha_j(\theta_j)/g_j\) and \(v_0=\theta_1\), so \(\nabla\mathcal T_\beta(X)=0\). This proves the bijection. \(\square\)

---

## 4. Coercivity, global minimizers, and existence for every source

**Theorem 4.1 (Global minimizer and arrival time).** Assume \(0<s_j<2\), \(m_j>0\), \(a_j\in\mathbb R^2\) for all \(j=1,\dots,N\).

1. **(Quadratic coercivity.)** For every \(\beta\in\mathbb R^2\) and every \(X\in(\mathbb R^2)^N\), writing \(Y_j:=X_j-\chi_j\beta\),
\[
\frac12\sum_{i=0}^{N}\frac{|X_{i+1}-X_i|^2}{\Delta\chi_i}
=\frac{\chi_s}{2}|\beta|^2
+\frac12\sum_{i=0}^{N}\frac{|Y_{i+1}-Y_i|^2}{\Delta\chi_i}
\ge\frac{\chi_s}{2}|\beta|^2
+\frac{1}{2N\chi_s}\sum_{j=1}^{N}|Y_j|^2,
\tag{4.1}
\]
where \(Y_0=Y_{N+1}=0\).
2. **(Potential positivity.)** On \(\mathcal M_X\),
\[
V(X):=-\sum_{j=1}^{N}W_j\psi_j\!\left(\frac{X_j}{\chi_j}\right)
=\sum_{j=1}^{N}\frac{W_jK_{s_j}m_j}{2-s_j}
\left|\frac{X_j}{\chi_j}-a_j\right|^{s_j-2}\ge0.
\tag{4.2}
\]
3. **(Coercivity at infinity and at the singular set.)** For fixed \(\beta\), \(\mathcal T_\beta(X)\to+\infty\) whenever \(|X|\to\infty\) in \(\mathcal M_X\), and also whenever \(X_n\in\mathcal M_X\) is bounded and approaches a point where \(X_{j,n}/\chi_j\to a_j\) for some \(j\).
4. **(Existence.)** For every \(\beta\in\mathbb R^2\), \(\mathcal T_\beta\) attains a global minimum on \(\mathcal M_X\). Every global minimizer \(X^{(\beta)}\) satisfies \(\nabla\mathcal T_\beta(X^{(\beta)})=0\), hence gives a multi-plane image \(\theta^{(\beta)}_1=X_1^{(\beta)}/\chi_1\in\Omega\) of the source \(\beta\). In particular, every source has at least one finite image avoiding all lens centers.
5. **(Explicit bounds.)** Define
\[
\mathcal T_{\min}(\beta):=\min_{X\in\mathcal M_X}\mathcal T_\beta(X).
\tag{4.3}
\]
Then
\[
\frac{\chi_s}{2}|\beta|^2\le\mathcal T_{\min}(\beta).
\tag{4.4}
\]
If \(\beta\notin\{a_1,\dots,a_N\}\), the straight path \(X_j=\chi_j\beta\) lies in \(\mathcal M_X\), and
\[
\mathcal T_{\min}(\beta)\le
\frac{\chi_s}{2}|\beta|^2+
\sum_{j=1}^{N}\frac{W_jK_{s_j}m_j}{2-s_j}|\beta-a_j|^{s_j-2},
\tag{4.5}
\]
and every global minimizer satisfies the explicit localization bound
\[
\sum_{j=1}^{N}|X_j^{(\beta)}-\chi_j\beta|^2
\le2N\chi_s\sum_{j=1}^{N}\frac{W_jK_{s_j}m_j}{2-s_j}|\beta-a_j|^{s_j-2}.
\tag{4.6}
\]
6. **(Continuity of the minimal arrival time.)** The function \(\beta\mapsto\mathcal T_{\min}(\beta)\) is continuous on all of \(\mathbb R^2\).

*Proof.* (1) Put \(X_0=0\), \(X_{N+1}=\chi_s\beta\), so \(Y_0=Y_{N+1}=0\). Since \(X_{i+1}-X_i=(Y_{i+1}-Y_i)+\Delta\chi_i\beta\),
\[
\sum_{i=0}^{N}\frac{|X_{i+1}-X_i|^2}{2\Delta\chi_i}
=\sum_{i=0}^{N}\frac{|Y_{i+1}-Y_i|^2}{2\Delta\chi_i}
+\beta\cdot\sum_{i=0}^{N}(Y_{i+1}-Y_i)
+\frac{|\beta|^2}{2}\sum_{i=0}^{N}\Delta\chi_i.
\]
The middle sum telescopes to \(Y_{N+1}-Y_0=0\), and \(\sum\Delta\chi_i=\chi_s\), proving the equality in (4.1). For each \(j\),
\[
Y_j=Y_j-Y_0=\sum_{i=0}^{j-1}(Y_{i+1}-Y_i)
=\sum_{i=0}^{j-1}\sqrt{\Delta\chi_i}\,\frac{Y_{i+1}-Y_i}{\sqrt{\Delta\chi_i}}.
\]
Cauchy–Schwarz gives
\[
|Y_j|^2\le\left(\sum_{i=0}^{j-1}\Delta\chi_i\right)
\left(\sum_{i=0}^{j-1}\frac{|Y_{i+1}-Y_i|^2}{\Delta\chi_i}\right)
\le\chi_j E\le\chi_s E,
\]
where \(E:=\sum_{i=0}^{N}|Y_{i+1}-Y_i|^2/\Delta\chi_i\). Summing over \(j=1,\dots,N\) yields \(E\ge |Y|^2/(N\chi_s)\), proving (4.1).

(2) follows directly from (1.3), (1.5), \(W_j>0\), and \(s_j-2<0\).

(3) Since \(V\ge0\), \(\mathcal T_\beta=Q_\beta+V\) with \(Q_\beta\) the quadratic geometric term. By (4.1), if \(|X|\to\infty\) then \(|Y|\to\infty\), hence \(Q_\beta\to\infty\), proving the first assertion. For the second, if \(X_n\) is bounded and \(X_{j,n}/\chi_j\to a_j\), then the \(j\)-th potential term in (4.2) tends to \(+\infty\), while all other potential terms are nonnegative, so \(V(X_n)\to+\infty\).

(4) First \(\mathcal T_\beta\) is continuous on \(\mathcal M_X\) because \(X_j/\chi_j\ne a_j\) and each \(\psi_j\) is smooth off \(a_j\). It is finite somewhere: choose any \(X^0\in\mathcal M_X\) (for instance \(X_j=\chi_j\beta\) if \(\beta\notin\{a_j\}\), or a small perturbation otherwise). Let \(X_n\) be a minimizing sequence with \(\mathcal T_\beta(X_n)\to\inf_{\mathcal M_X}\mathcal T_\beta\le\mathcal T_\beta(X^0)<\infty\). If \(|X_n|\to\infty\) or if a subsequence approached the singular set, (3) would give \(\mathcal T_\beta(X_n)\to+\infty\), contradicting boundedness of \(\mathcal T_\beta(X_n)\). Hence \(X_n\) stays in a compact subset of \(\mathcal M_X\), and a subsequence converges to some \(X^{(\beta)}\in\mathcal M_X\). Continuity gives \(\mathcal T_\beta(X^{(\beta)})=\inf_{\mathcal M_X}\mathcal T_\beta\). Since \(\mathcal M_X\) is open, \(\nabla\mathcal T_\beta(X^{(\beta)})=0\); Theorem 3.1 gives an image.

(5) The lower bound (4.4) follows from (4.1) and \(V\ge0\). If \(\beta\notin\{a_j\}\), the straight path \(X_j=\chi_j\beta\) has \(\theta_j=\beta\ne a_j\), so it belongs to \(\mathcal M_X\); substituting \(X_j=\chi_j\beta\) in (1.10) gives (4.5). Combining \(Q_\beta+V\ge \chi_s|\beta|^2/2+|Y|^2/(2N\chi_s)\) with \(\mathcal T_{\min}\le\mathcal T_\beta(\text{straight})\) and \(V\ge0\) gives (4.6).

(6) Let \(\beta_n\to\beta\), and let \(X^{(n)}\) be a global minimizer for \(\beta_n\). Fix \(X^0\in\mathcal M_X\). Then
\[
\mathcal T_{\beta_n}(X^{(n)})\le\mathcal T_{\beta_n}(X^0).
\tag{4.7}
\]
The right-hand side is bounded as \(n\to\infty\), since the geometric quadratic term depends continuously on \(\beta_n\) and the potential term is fixed. By (4.1), \(X^{(n)}\) is bounded; by \(V(X^{(n)})\le\mathcal T_{\beta_n}(X^{(n)})\le C\), each \(X^{(n)}_j/\chi_j\) stays at a positive distance from \(a_j\). Hence a subsequence converges to some \(X^*\in\mathcal M_X\). Since \(Q_{\beta_n}\to Q_\beta\) uniformly on compact sets and the potential is independent of \(\beta\),
\[
\lim_{n\to\infty}\mathcal T_{\beta_n}(X^{(n)})
=\mathcal T_\beta(X^*)\ge\mathcal T_{\min}(\beta).
\]
Conversely, for a minimizer \(X^\beta\) of \(\mathcal T_\beta\),
\[
\mathcal T_{\beta_n}(X^{(n)})
\le\mathcal T_{\beta_n}(X^\beta)\longrightarrow \mathcal T_\beta(X^\beta)=\mathcal T_{\min}(\beta).
\]
Hence \(\mathcal T_{\beta_n}(X^{(n)})\to\mathcal T_{\min}(\beta)\). The same argument applies to every subsequence; therefore \(\mathcal T_{\min}(\beta_n)\to\mathcal T_{\min}(\beta)\). \(\square\)

**Remark 4.2 (Why a global minimizer exists even though the point-lens potential is singular).** For \(0<s_j<2\), \(-\psi_j(\theta)\sim |\theta-a_j|^{s_j-2}\to+\infty\) at the lens center, so the singular set is a repulsive barrier of the Fermat functional, not an attractor. For a single point lens this recovers the outer (global-minimum) image; the inner image is a saddle. For a multi-plane chain the same mechanism guarantees a global minimizer for every source.

---

## 5. Properness of the multi-plane lens map and local well-posedness

**Theorem 5.1 (Properness and compact image sets).** Under the assumptions of Theorem 4.1, the lens map \(\mathcal L:\Omega\to\mathbb R^2\) is \(C^\infty\) and proper: for every compact \(K\subset\mathbb R^2\), \(\mathcal L^{-1}(K)\) is a compact subset of \(\Omega\). Equivalently, if \(\theta_n\in\Omega\) and \(|\mathcal L(\theta_n)|\) is bounded, then \(\{\theta_n\}\) has a convergent subsequence in \(\Omega\). Consequently, for every \(\beta\in\mathbb R^2\):

1. the image set \(\mathcal S(\beta):=\{\theta\in\Omega:\mathcal L(\theta)=\beta\}\) is nonempty and compact in \(\Omega\);
2. the total reduced-deflection set
\[
\mathfrak A(\beta):=\{\theta-\beta:\theta\in\mathcal S(\beta)\}
=\left\{\sum_{j=1}^{N}\alpha_j(\theta_j):\theta\in\mathcal S(\beta)\right\}
\]
is compact;
3. away from the critical values of \(\mathcal L\), the set \(\mathcal S(\beta)\) is finite and consists of nondegenerate images; each image admits a unique \(C^\infty\) branch in a neighborhood of \(\beta\), with derivative \(D\mathcal L(\theta)^{-1}\), hence is locally Lipschitz in \(\beta\). Critical values have Lebesgue measure zero.

*Proof.* Smoothness on \(\Omega\) is immediate from Lemma 2.1 and the recursive definition (1.6). We prove properness. Let \(\theta_n\in\Omega\) with \(|\mathcal L(\theta_n)|\le C_0\).

**Step 1: \(\{\theta_n\}\) is bounded.** Suppose \(|\theta_n|\to\infty\). Then \(\theta_{1,n}=\theta_n\to\infty\). Inductively, if \(\theta_{i,n}\to\infty\) for \(i\le k\), then \(\alpha_i(\theta_{i,n})\to0\) for \(i\le k\), so
\[
\theta_{k+1,n}=\theta_n-\sum_{i=1}^{k}\eta_{k+1,i}\alpha_i(\theta_{i,n})
=\theta_n+o(1)\to\infty
\]
(and for \(k=N\) no further step is needed). Hence \(\theta_{j,n}\to\infty\) and \(\alpha_j(\theta_{j,n})\to0\) for all \(j\), so \(\mathcal L(\theta_n)=\theta_n-\sum_j\alpha_j(\theta_{j,n})=\theta_n+o(1)\to\infty\), contradicting boundedness of \(|\mathcal L(\theta_n)|\). Thus \(\{\theta_n\}\) is bounded.

**Step 2: every limit point lies in \(\Omega\).** Pass to a subsequence \(\theta_n\to\theta^*\in\mathbb R^2\). Suppose \(\theta^*\notin\Omega\). Then there is a smallest index \(k\in\{1,\dots,N\}\) such that either \(\theta_k(\theta^*)\) is undefined or equals \(a_k\); by minimality, for \(i<k\) the values \(\theta_i(\theta^*)\) are defined and different from \(a_i\), so \(\theta_k(\theta)\) is defined near \(\theta^*\) and \(\theta_k(\theta^*)=a_k\). Then \(\theta_{k,n}\to a_k\), hence \(|\alpha_k(\theta_{k,n})|\to\infty\). For \(i<k\), \(\alpha_i(\theta_{i,n})\) stays bounded. For \(j>k\), the term \(-\eta_{jk}\alpha_k(\theta_{k,n})\) in \(\theta_{j,n}\) forces \(|\theta_{j,n}|\to\infty\); more precisely, induction on \(j\) gives \(\theta_{j,n}\to\infty\) and \(\alpha_j(\theta_{j,n})\to0\) for every \(j>k\). Consequently,
\[
\sum_{j=1}^{N}\alpha_j(\theta_{j,n})
=\alpha_k(\theta_{k,n})+O(1)\to\infty,
\]
so \(|\mathcal L(\theta_n)|=|\theta_n-\sum_j\alpha_j(\theta_{j,n})|\to\infty\), contradicting boundedness. Therefore \(\theta^*\in\Omega\). This proves properness.

Statement 1 now follows from existence (Theorem 4.1(4)) and properness: \(\mathcal S(\beta)=\mathcal L^{-1}(\{\beta\})\) is closed in \(\Omega\) and compact. Statement 2 follows because the map \(\theta\mapsto\theta-\beta\) is continuous and \(\mathcal S(\beta)\) is compact. For statement 3, let \(C:=\{\theta\in\Omega:\det D\mathcal L(\theta)=0\}\). Since \(\mathcal L\) is \(C^\infty\), Sard's theorem gives \(\mathrm{meas}(\mathcal L(C))=0\). If \(\beta\notin\mathcal L(C)\), then each \(\theta\in\mathcal S(\beta)\) satisfies \(\det D\mathcal L(\theta)\ne0\); in particular \(\mathcal S(\beta)\) is discrete, and since it is compact it is finite. The inverse function theorem gives a unique local \(C^\infty\) inverse branch through each \(\theta\), with derivative \(D\mathcal L(\theta)^{-1}\), hence local Lipschitz continuity. Properness ensures no additional images enter from infinity or from the singular set in a sufficiently small neighborhood of \(\beta\); the number of images is locally constant. \(\square\)

**Remark 5.2 (Explicit derivative recursion).** If one wants to compute \(D\mathcal L\), differentiate (1.6):
\[
D\theta_1=I,\qquad
D\theta_j=I-\sum_{i=1}^{j-1}\eta_{ji}\,D\alpha_i(\theta_i)\,D\theta_i\quad(j\ge2),
\tag{5.1}
\]
\[
D\mathcal L(\theta)=I-\sum_{j=1}^{N}D\alpha_j(\theta_j)\,D\theta_j.
\tag{5.2}
\]
The operator norm bound \(\|D\alpha_j(\theta)\|_{\rm op}=p_jK_{s_j}m_j|\theta-a_j|^{-q_j}\) from Lemma 2.1 gives explicit local Lipschitz control on any compact subset of \(\Omega\) away from the atoms.

**Remark 5.3 (Local uniqueness is not global uniqueness).** For \(N=1\) the archived point lens already has two images for every \(\beta\ne0\). Thus global uniqueness cannot hold for singular point masses; the appropriate well-posedness statement is compactness of \(\mathcal S(\beta)\), existence of a minimizing image, and local smooth/Lipschitz branches on regular values. A genuine global uniqueness theorem holds in the regular weak-lens regime of the next section.

---

## 6. Explicit contraction theorem for weak regular lenses

The singular point-lens theorem above is complemented by an explicit uniqueness statement for regular (bounded, \(C^1\)) deflections, which are natural as smoothed/screened lens models.

**Theorem 6.1 (Weighted contraction).** Suppose each screen deflection \(\alpha_j=\nabla\psi_j\) is of class \(C^1\) on \(\mathbb R^2\), with \(\psi_j\in C^2(\mathbb R^2)\), and define
\[
M_j:=\sup_{\theta\in\mathbb R^2}|\alpha_j(\theta)|<\infty,
\qquad
L_j:=\sup_{\theta\in\mathbb R^2}\|D\alpha_j(\theta)\|_{\rm op}<\infty.
\tag{6.1}
\]
Define recursively
\[
R_1:=1,\qquad
R_j:=1+\sum_{i=1}^{j-1}\eta_{ji}L_iR_i\quad(j=2,\dots,N),
\qquad
\Lambda:=\sum_{j=1}^{N}L_jR_j.
\tag{6.2}
\]
If
\[
\boxed{\ \Lambda<1,\ }
\tag{6.3}
\]
then for every \(\beta\in\mathbb R^2\) there is a unique solution \(\theta^*(\beta)\in\mathbb R^2\) of the multi-plane lens equation (1.9), and it is the unique critical point and global minimizer of the regular Fermat functional (1.10). Moreover, for all \(\beta,\beta'\in\mathbb R^2\),
\[
|\theta^*(\beta)-\theta^*(\beta')|
\le\frac{1}{1-\Lambda}|\beta-\beta'|,
\tag{6.4}
\]
the \(j\)-th plane positions satisfy
\[
|\theta_j^*(\beta)-\theta_j^*(\beta')|
\le\frac{R_j}{1-\Lambda}|\beta-\beta'|,
\tag{6.5}
\]
and the total reduced deflection \(\mathcal A(\theta^*(\beta))=\theta^*(\beta)-\beta\) satisfies
\[
|\mathcal A(\theta^*(\beta))-\mathcal A(\theta^*(\beta'))|
\le\frac{\Lambda}{1-\Lambda}|\beta-\beta'|.
\tag{6.6}
\]
The minimal arrival time is locally Lipschitz: for all \(\beta,\beta'\) in a ball of radius \(\rho\),
\[
|\mathcal T_{\min}(\beta)-\mathcal T_{\min}(\beta')|
\le C_\rho\,|\beta-\beta'|,
\qquad
C_\rho:=\chi_s\left(\rho+\sum_{j=1}^{N}M_j+
\sum_{j=1}^{N}\frac{M_j}{g_j}\right).
\tag{6.7}
\]

*Proof.* For \(\theta\in\mathbb R^2\), write \(\theta_j(\theta)\) as in (1.6). Since \(T_1(\theta)=\theta\), induction using (6.1) and (6.2) gives
\[
|\theta_j(\theta)-\theta_j(\theta')|\le R_j|\theta-\theta'|
\qquad(j=1,\dots,N).
\tag{6.8}
\]
Hence the composition \(\mathcal A(\theta)=\sum_{j=1}^N\alpha_j(\theta_j(\theta))\) satisfies
\[
|\mathcal A(\theta)-\mathcal A(\theta')|
\le\sum_{j=1}^N L_j|\theta_j(\theta)-\theta_j(\theta')|
\le\Lambda|\theta-\theta'|.
\tag{6.9}
\]
Thus the map \(\Phi_\beta(\theta):=\beta+\mathcal A(\theta)\) is a contraction of \(\mathbb R^2\) with Lipschitz constant \(\Lambda<1\) by (6.3). The Banach fixed-point theorem gives a unique fixed point \(\theta^*(\beta)\), which is exactly a solution of (1.9); uniqueness of the fixed point gives uniqueness of the image. Iterating the inequality
\[
|\theta^*(\beta)-\theta^*(\beta')|
\le|\beta-\beta'|+\Lambda|\theta^*(\beta)-\theta^*(\beta')|
\]
yields (6.4), and then (6.5) follows from (6.8). The bound (6.6) follows from
\[
|\mathcal A(\theta^*(\beta))-\mathcal A(\theta^*(\beta'))|
\le\Lambda|\theta^*(\beta)-\theta^*(\beta')|
\le\frac{\Lambda}{1-\Lambda}|\beta-\beta'|.
\]
The Fermat functional is coercive because, with \(X_j=\chi_j\theta_j(\theta)\), the quadratic part satisfies (4.1) and the potential has at most linear growth: \(|\psi_j(\theta)|\le|\psi_j(0)|+M_j|\theta|\); hence a global minimizer exists. Since \(\mathcal L(\theta)=\beta\) has the unique fixed point, the minimizer must be that point, and it is the unique critical point.

We also note that the Hessian of \(\mathcal T_\beta\) at \(\theta^*(\beta)\) is nonsingular. Indeed, a nonzero null vector \(\delta X\) of that Hessian with \(\delta X_0=\delta X_{N+1}=0\) satisfies the linearized stationarity equations; putting \(\delta\theta_j=\delta X_j/\chi_j\), it produces a nonzero variation \(\delta\theta_1\) with \(D\mathcal L(\theta^*(\beta))\delta\theta_1=0\). But \(D\mathcal L=I-D\mathcal A\) and \(\|D\mathcal A\|\le\Lambda<1\), so \(D\mathcal L\) is invertible. Hence the implicit-function theorem applies to \(\nabla\mathcal T_\beta=0\), the minimizer \(X_j(\beta)=\chi_j\theta_j^*(\beta)\) is \(C^1\) in \(\beta\), and the envelope theorem justifies the derivative formula below.

For the arrival time, let \(\theta_j=\theta_j^*(\beta)\) and \(X_j=\chi_j\theta_j\). At a critical point, the stationarity equations (3.2) give
\[
v_N=\theta_1^*(\beta)-\sum_{j=1}^{N}\frac{1}{g_j}\alpha_j(\theta_j^*(\beta)).
\]
On the other hand, differentiating \(\mathcal T_\beta\) with respect to \(\beta\) at fixed \(X_1,\dots,X_N\) yields (envelope theorem; the minimizer is a critical point)
\[
\nabla_\beta\mathcal T_{\min}(\beta)
=\chi_s v_N
=\chi_s\left(\theta_1^*(\beta)-\sum_{j=1}^{N}\frac{1}{g_j}\alpha_j(\theta_j^*(\beta))\right).
\tag{6.10}
\]
From \(\theta^*=\beta+\mathcal A(\theta^*)\) and \(|\mathcal A|\le\sum M_j\),
\[
|\theta_1^*(\beta)|\le|\beta|+\sum_{j=1}^{N}M_j,
\]
so (6.10) gives
\[
|\nabla_\beta\mathcal T_{\min}(\beta)|
\le\chi_s\left(|\beta|+\sum_{j=1}^{N}M_j+
\sum_{j=1}^{N}\frac{M_j}{g_j}\right).
\]
Integrating along the segment from \(\beta\) to \(\beta'\) gives (6.7). \(\square\)

**Example 6.2 (Explicit regular model satisfying the criterion).** Take \(N=2\), \(\chi_s=1\), \((\chi_1,\chi_2)=(0.3,0.6)\), so \(\eta_{21}=5/7\). Let
\[
\alpha_j(x)=\lambda_j x\,e^{-|x|^2/(2\sigma_j^2)}
=\nabla\psi_j(x),\qquad
\psi_j(x)=-\sigma_j^2\lambda_j e^{-|x|^2/(2\sigma_j^2)},
\]
with \(\lambda_1=\lambda_2=0.1\), \(\sigma_1=0.5\), \(\sigma_2=0.7\). Then \(L_j=\lambda_j=0.1\), \(R_1=1\), \(R_2=1+(5/7)0.1=1.07142857\ldots\), and
\[
\Lambda=0.1+0.1\cdot1.07142857\ldots=0.207142857\ldots<1.
\]
Thus Theorem 6.1 applies; the deterministic verification checks unique fixed points, the Lipschitz bounds (6.4)–(6.6), and the Gaussian-gradient identity. This is an illustrative regular model only; the singular fractional point lenses of Theorem 4.1 are not globally unique.

---

## 7. Explicit two-plane fractional point-lens check

The following deterministic numerical example is supplementary to the analytic proofs above. Take \(N=2\), \(\chi=(0,0.3,0.6,1)\), orders \(s=(1.5,0.5)\), masses \(m=(0.05,0.08)\), centers \(a_1=(-0.1,0)\), \(a_2=(0.15,-0.05)\), and source \(\beta=(0.3,0.2)\). Then
\[
\eta_{21}=\frac57,\qquad g_1=\frac7{10},\qquad g_2=\frac25,\qquad
W_1=\frac37,\qquad W_2=\frac32,
\]
and \(K_{1.5}\approx0.332967935501700\), \(K_{0.5}\approx0.228222839587403\).

A 60-digit Newton solve of \(\nabla\mathcal T_\beta=0\) gives
\[
X_1\approx(0.121011674031943,\ 0.101837478232010),
\quad
X_2\approx(0.229518803900476,\ 0.195242288908973),
\]
equivalently
\[
\theta_1\approx(0.403372246773143,\ 0.339458260773367),\quad
\theta_2\approx(0.382531339834127,\ 0.325403814848288).
\]
The verification reports
\[
|\nabla\mathcal T_\beta|\approx4.89\times10^{-62},\qquad
\operatorname{spec}(D^2\mathcal T_\beta)\approx
(2.0178,\ 4.5516,\ 8.9865,\ 11.5763)>0,
\]
recursion and source residuals below \(10^{-45}\), and
\[
\mathcal T_{\min}\approx0.162625964553948
\in
\left[\frac{\chi_s}{2}|\beta|^2,\ \mathcal T_\beta(\text{straight})\right]
=[0.065,\ 0.202319187231991].
\]
The script also checks the properness asymptotic \(|L(\theta)-\theta|\to0\) at infinity and \(|L(\theta)|\to\infty\) near the first atom (with the expected fractional rates), the exact rational identities, the single-plane reduction, and the weak-lens contraction example.

---

## 8. Scope, limitations, and non-claims

1. **Reduced 2D thin-lens model.** This report works entirely in the static, paraxial, flat-FLRW multi-plane thin-lens reduction on \(\mathbb R^2\). It does not construct a generally covariant metric theory whose weak-field limit is the fractional Poisson equation; that is a separate open point (Part III, Open point 1) and is not claimed here.
2. **Point lenses and singular potentials.** The global existence theorem (Theorem 4.1) is for finite chains of point masses with \(0<s_j<2\). The potential \(\psi_j\to-\infty\) at the point center, so the functional is defined on the punctured domain \(\mathcal M_X\); the proof shows the center is a repulsive barrier. We do not claim a theorem for arbitrary non-smooth extended fractional sources (for which \(\psi_j\) may fail to be \(C^1\) when \(s_j\) is small); the regular-lens theorem (Theorem 6.1) assumes a bounded \(C^1\) deflection explicitly.
3. **Non-uniqueness of images.** Global uniqueness is false for point masses even at \(N=1\) (the archived point lens has two images for \(\beta\ne0\)). Our well-posedness is: every source has a global-minimizing image; the image set is compact and nonempty; on regular values all images are finite and locally uniquely Lipschitz; global uniqueness holds under the explicit contraction condition (6.3).
4. **What is not analyzed.** We do not classify caustic topology, bound the number of images for \(N\ge2\), prove that the minimizer is unique, or compute magnification sums. We also do not treat screens on \(S^2\), curved FLRW distance relations beyond flat FLRW, or the covariant-embedding obstruction.
5. **Numerical checks.** The Newton solve and properness grid are deterministic illustrative checks, not substitutes for the analytic proofs. All theorem statements are proved in Sections 3–6.
6. **No priority claim.** No literature-priority claim is made.

---

## 9. Sources and provenance

See `sources.md` for the separation between classical background, archived/prior results used as input, and the new results of this report. All symbolic and numerical checks are in `verify.py` with saved output `verify_output.txt`, whose final line is `ALL CHECKS PASSED`.
