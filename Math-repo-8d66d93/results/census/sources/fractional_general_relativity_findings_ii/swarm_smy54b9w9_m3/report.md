# Path-independent fractional order on a multidimensional thermodynamic manifold: a no-go theorem, a canonical fiberwise construction, and the Reissner–Nordström–AdS critical point

**Member:** `m3` (swarm `smy54b9w9`)  
**Direction:** `d7` — GR6 (Part V, horizon thermodynamics)  
**Status:** complete, self-contained, deterministic verification in `verify.py` (saved output in `verify_output.txt`).

---

## 1. Question and summary of results

The archived Part V of the fractional-GR findings volume proved that a Caputo derivative of a thermodynamic potential depends on its lower anchor (archived Proposition 5.1 and Theorem 5.2) and noted that at the Reissner–Nordström–AdS (RN–AdS) critical point \(Q=L/6\) paths in the two-dimensional \((T,Q)\) plane change the finite coefficient (Remark 4.4 and Open point 1). It left open whether a **path-independent fractional order** can be defined intrinsically on a multidimensional thermodynamic state manifold and be invariant under reparametrizations of the state space.

This report settles that question in the following sharp sense.

1. **No bare-manifold path-independent Caputo derivative exists.** On any connected smooth manifold \(M\) of positive dimension, for every noninteger order \(\alpha>0\) and every nonconstant smooth \(f\), there exist smooth paths \(\gamma_1,\gamma_2:[0,1]\to M\) with the same endpoints and the same parameter interval such that the Caputo derivatives of \(f\) along them differ. The difference is an explicit integral of a positive weight times a nonnegative function; its sign is \((-1)^{\lceil\alpha\rceil}\). This is Theorem 3.2 below. It is stronger than the archived one-dimensional anchor dependence: the endpoints are fixed and only the interior route changes.

2. **A canonical path-independent operator exists once a clock and the held-fixed charges are specified.** If \(M\) carries smooth state functions \(S,Q_1,\dots,Q_k\) with \(dS\wedge dQ_1\wedge\cdots\wedge dQ_k\ne0\), there is a unique vector field \(X\) with \(X(S)=1\) and \(X(Q_i)=0\). Its integral curves are the fixed-charge fibers, on which \(S\) is a clock. The resulting fiberwise Caputo operator \(\mathcal D^\alpha_{S\mid Q}\) is intrinsic, path-independent within each fiber, and natural under all state-space diffeomorphisms carrying the scalar functions \(S,Q\). It depends on the choice of the pair \((S,Q)\); under an affine rescaling \(\widetilde S=aS+b\) it scales by \(a^{-\alpha}\), and under a nonlinear clock change its kernel is distorted explicitly. This is Theorem 4.4 and Proposition 4.5.

3. **At the RN–AdS critical point the choice of clock has a sharp geometric signature.** At \(Q_c=L/6,\ r_c=L/\sqrt6\),
   \[
   T_{r}(r_c,Q_c)=T_{rr}(r_c,Q_c)=0,\qquad T_{rrr}(r_c,Q_c)=\frac{36}{\pi L^4},\qquad
   \det\frac{\partial(T,S)}{\partial(r,Q)}=\frac{Q}{r^2}\Big|_{c}=\frac1L\ne0,
   \]
   while \(\det\partial(T,Q)/\partial(r,Q)=T_r=0\). Thus the fixed-charge entropy clock \(S=\pi r^2\) gives a smooth vector field
   \(X_{S\mid Q}=(2\pi r)^{-1}\partial_r\) through the Davies point, whereas the fixed-charge temperature clock would require
   \(X_{T\mid Q}=T_r^{-1}\partial_r\), which has the explicit singularity
   \[
   \frac{1}{T_r(r,Q_c)}=\frac{\pi L^4}{18}(r-r_c)^{-2}
   +\frac{\sqrt6\,\pi L^3}{6}(r-r_c)^{-1}+O(1).
   \]
   Consequently, for the free energy \(F=M-TS\) and \(\alpha=\gamma=4/3\), the critical-anchored Caputo derivative along fixed \(Q=Q_c\) tends to \(-B_c\Gamma(7/3)\ne0\) with the archived amplitude \(B_c=6^{1/6}\pi^{4/3}L^{7/3}/4\), while along the fixed-entropy path \(r=r_c\) the same function is affine in \(T\) and its Caputo derivative of every order \(1<\alpha<2\) is exactly \(0\). This is Theorem 5.2.

All statements are exact identities or explicit obstructions. No literature-priority claim is made.

---

## 2. Definitions

Let \(M\) be a smooth connected manifold without boundary, \(\dim M\ge1\). A path \(\gamma:[0,1]\to M\) is called smooth if it extends smoothly to a neighborhood of \([0,1]\). Let \(f\in C^\infty(M)\).

For \(\alpha>0\) noninteger put
\[
n:=\lceil\alpha\rceil,\qquad n-1<\alpha<n .
\]
The (left) Caputo derivative of \(f\) along \(\gamma\) at the endpoint \(t=1\), anchored at \(t=0\), is
\[
{}^{C}D_{\gamma}^{\alpha}f
 :=\frac{1}{\Gamma(n-\alpha)}
   \int_0^1 (1-t)^{n-\alpha-1}
   \frac{d^n}{dt^n}\bigl(f\circ\gamma\bigr)(t)\,dt .
\tag{2.1}
\]
For \(0<\alpha<1\) this is \(n=1\); for \(1<\alpha<2\) it is \(n=2\) and agrees, after an affine change of parameter, with the left Caputo derivative used in Part V of the archived volume. The right-sided variant is defined analogously by integrating from the endpoint; nothing below depends on that distinction.

We say that an order-\(\alpha\) Caputo functional is **path-independent on \(M\)** if for every \(p,q\in M\), every \(f\in C^\infty(M)\) and every pair of smooth paths \(\gamma_1,\gamma_2:[0,1]\to M\) with \(\gamma_i(0)=p,\gamma_i(1)=q\), one has
\[
{}^{C}D_{\gamma_1}^{\alpha}f={}^{C}D_{\gamma_2}^{\alpha}f .
\tag{2.2}
\]

---

## 3. No path-independent Caputo derivative on a bare connected manifold

### Lemma 3.1 (positive kernel derivative)

Let \(\alpha>0\) be noninteger and \(n=\lceil\alpha\rceil\). Then for \(0<t<1\),
\[
\frac{d^n}{dt^n}(1-t)^{n-\alpha-1}
 =\frac{\Gamma(\alpha+1)}{\Gamma(\alpha+1-n)}(1-t)^{-\alpha-1}>0 .
\tag{3.1}
\]

**Proof.** The falling factorial is
\[
\frac{d^n}{dt^n}(1-t)^{n-\alpha-1}
 =(-1)^n\prod_{j=0}^{n-1}\bigl(n-\alpha-1-j\bigr)(1-t)^{-\alpha-1}
 =\prod_{r=1}^{n}(r-\alpha-1)(-1)^n(1-t)^{-\alpha-1}.
\]
Since \(n-1<\alpha<n\), all numbers \(\alpha+1-r\), \(r=1,\dots,n\), are positive, and
\[
\prod_{r=1}^n(\alpha+1-r)=\frac{\Gamma(\alpha+1)}{\Gamma(\alpha+1-n)}>0 .
\]
This gives (3.1). \(\square\)

### Theorem 3.2 (no path-independent Caputo derivative)

Let \(M\) be a connected smooth manifold of positive dimension, \(\alpha>0\) noninteger, and \(f\in C^\infty(M)\) nonconstant. For any two distinct points \(p,q\in M\) there exist smooth paths \(\gamma_1,\gamma_2:[0,1]\to M\) with
\(\gamma_i(0)=p,\ \gamma_i(1)=q\), such that
\[
{}^{C}D_{\gamma_2}^{\alpha}f-{}^{C}D_{\gamma_1}^{\alpha}f
 =\frac{(-1)^n}{\Gamma(n-\alpha)}
   \int_{t_0-\delta}^{t_0+\delta}
   \left[\frac{d^n}{dt^n}(1-t)^{n-\alpha-1}\right]
   \bigl[f(\gamma_2(t))-f(x_0)\bigr]\,dt
 \ne0 .
\tag{3.2}
\]
In particular, the integrand in (3.2) has constant sign \((-1)^n\) and is nonzero on a set of positive measure.

**Proof.** Since \(f\) is nonconstant, the open set \(\{x\in M:df_x\ne0\}\) is nonempty. Choose \(x_0\) with \(df_{x_0}\ne0\).

Because \(M\) is connected and smoothly path-connected, choose a smooth path \(\gamma_1:[0,1]\to M\) from \(p\) to \(q\) which passes through \(x_0\) and is constant on a nonempty open subinterval \((a,b)\subset(0,1)\): take smooth paths from \(p\) to \(x_0\) and from \(x_0\) to \(q\) whose derivatives of all orders vanish at the joining points (obtained by precomposing with flat bump functions), and insert a constant segment at \(x_0\). Let \(t_0\in(a,b)\) and choose \(\delta>0\) with \(t_0-\delta,t_0+\delta\in(a,b)\).

Choose a coordinate chart around \(x_0\) and a tangent vector \(v\) with
\[
\bigl\langle df_{x_0},v\bigr\rangle>0 .
\]
After shrinking \(v\) we may assume that the segment \(x_0+sv\) stays in the chart and
\[
f(x_0+sv)>f(x_0)\qquad\text{for }0<s\le \|v\| .
\tag{3.3}
\]
Let \(b\in C^\infty(\mathbb R)\) be a nonnegative bump function supported in
\((t_0-\delta,t_0+\delta)\) with \(\max b\) so small that \(b(t)v\) stays in the chosen segment, and with \(b\not\equiv0\). Define
\[
\gamma_2(t):=\gamma_1(t)\quad(t\notin(t_0-\delta,t_0+\delta)),\qquad
\gamma_2(t):=x_0+b(t)v\quad(|t-t_0|<\delta).
\]
Because \(b\) is flat at the endpoints of its support and \(\gamma_1=x_0\) on the whole interval, \(\gamma_2\) is smooth and has the same endpoints and the same derivatives as \(\gamma_1\) outside the bump interval.

On \((t_0-\delta,t_0+\delta)\), \(\gamma_1\equiv x_0\), so the Caputo integral for \(\gamma_1\) has integrand \(0\). Hence
\[
{}^{C}D_{\gamma_2}^{\alpha}f-{}^{C}D_{\gamma_1}^{\alpha}f
 =\frac{1}{\Gamma(n-\alpha)}
  \int_{t_0-\delta}^{t_0+\delta}(1-t)^{n-\alpha-1}
  \frac{d^n}{dt^n}\bigl[f(x_0+b(t)v)-f(x_0)\bigr]\,dt .
\]
Put \(h(t):=f(x_0+b(t)v)-f(x_0)\). Since \(b\) is flat at the endpoints, \(h,h',\dots,h^{(n-1)}\) vanish there. Integrating by parts \(n\) times gives
\[
\int_{t_0-\delta}^{t_0+\delta}(1-t)^{n-\alpha-1}h^{(n)}(t)\,dt
 =(-1)^n\int_{t_0-\delta}^{t_0+\delta}
 \left[\frac{d^n}{dt^n}(1-t)^{n-\alpha-1}\right]h(t)\,dt .
\]
By (3.3) and \(b\ge0\), one has \(h\ge0\) and \(h>0\) on the nonempty open set where \(b>0\). By Lemma 3.1 the bracket is strictly positive there. Thus the integral in (3.2) is strictly positive, and the difference has sign \((-1)^n\ne0\), proving (3.2). \(\square\)

### Corollary 3.3 (explicit two-path witness on \(\mathbb R^2\))

Let \(M=\mathbb R^2\), \(p=(0,0)\), \(q=(1,0)\), \(f(x,y)=x\). For \(n=\lceil\alpha\rceil\) put \(q_0:=n+1\) and \(b(t):=t^{q_0}(1-t)^{q_0}\). Then the two smooth paths
\[
\gamma_1(t)=(t,0),\qquad \gamma_2(t)=\bigl(t+b(t),0\bigr),\qquad 0\le t\le1,
\tag{3.4}
\]
have the same endpoints and
\[
{}^{C}D_{\gamma_2}^{\alpha}f-{}^{C}D_{\gamma_1}^{\alpha}f
 =\frac{(-1)^n\,\Gamma(\alpha+1)}
 {\Gamma(n-\alpha)\,\Gamma(\alpha+1-n)}
 B(q_0+1,q_0-\alpha)
 \ne0 ,
\tag{3.5}
\]
where \(B(\cdot,\cdot)\) is the Euler beta function. Hence the sign is \((-1)^n\), and the magnitude is strictly positive.

**Proof.** \(f\circ\gamma_1=t\), \(f\circ\gamma_2=t+b(t)\). Since \(b\) and all its derivatives vanish at \(t=0,1\) up to order \(n-1\) (indeed \(q_0=n+1\)), integration by parts \(n\) times as in Theorem 3.2 gives
\[
{}^{C}D_{\gamma_2}^{\alpha}f-{}^{C}D_{\gamma_1}^{\alpha}f
 =\frac{1}{\Gamma(n-\alpha)}\int_0^1(1-t)^{n-\alpha-1}b^{(n)}(t)\,dt
 =\frac{(-1)^n}{\Gamma(n-\alpha)}
   \int_0^1\left[\frac{d^n}{dt^n}(1-t)^{n-\alpha-1}\right]b(t)\,dt .
\]
Insert (3.1):
\[
=\frac{(-1)^n\Gamma(\alpha+1)}
 {\Gamma(n-\alpha)\Gamma(\alpha+1-n)}
 \int_0^1 t^{q_0}(1-t)^{q_0-\alpha-1}\,dt .
\]
The last integral is \(B(q_0+1,q_0-\alpha)\); convergence holds because \(q_0=n+1>\alpha\). This is (3.5), and its sign is \((-1)^n\). \(\square\)

**Remark 3.4 (relation to the archived anchor dependence).** Archived Part V (Proposition 5.1 and Theorem 5.2) compares Caputo derivatives with different lower terminals or different one-sided anchors at a fixed thermodynamic point. Corollary 3.3 keeps both endpoints and the order fixed and varies only the interior of the path. It is therefore a strictly different obstruction and proves that no bare-manifold “path-independent Caputo order” can exist.

---

## 4. Canonical fiberwise fractional operator given state functions

The no-go theorem shows that extra structure is necessary. The minimal natural structure is a clock function and a complete set of held-fixed charges.

### Setup 4.1

Let \(M\) be a connected smooth manifold of dimension \(k+1\), and let
\[
S\in C^\infty(M),\qquad Q=(Q_1,\dots,Q_k):M\to\mathbb R^k
\]
satisfy
\[
dS\wedge dQ_1\wedge\cdots\wedge dQ_k\ne0
\qquad\text{everywhere on }M.
\tag{4.1}
\]
We call \(S\) the clock and \(Q_i\) the held-fixed charges.

### Lemma 4.2 (existence and uniqueness of the clock vector field)

There is a unique smooth vector field \(X\) on \(M\) such that
\[
X(S)=1,\qquad X(Q_i)=0\quad(i=1,\dots,k).
\tag{4.2}
\]
Its integral curves are tangent to the fibers of \(Q\); on every connected component of a fiber, \(S\) is a local coordinate and \(X\) is the differentiation in the \(S\)-direction.

**Proof.** By (4.1), at every point \(p\in M\) the covectors
\(dS_p,dQ_{1,p},\dots,dQ_{k,p}\) form a basis of \(T_p^*M\). The equations (4.2) prescribe the value of \(X(p)\) on a basis, hence determine \(X(p)\) uniquely; its coefficients in any coordinate chart are smooth because they are the entries of the inverse of a smooth coframe matrix. Since \(X(Q_i)=0\), the flow preserves each \(Q_i\), and since \(X(S)=1\), \(S\) changes at unit rate along the flow. \(\square\)

### Definition 4.3 (fiberwise Caputo operator)

Let \(\mathcal U\subset M\) be a domain such that every \(Q\)-fiber component meeting \(\mathcal U\) intersects the level set \(\{S=S_0\}\) at most once and \(S\) maps the relevant segment bijectively onto an interval. For \(p\in\mathcal U\) with \(S(p)>S_0\), let \(\gamma:[S_0,S(p)]\to M\) be the unique segment in the fiber \(Q=Q(p)\) with
\[
S(\gamma(s))=s,\qquad s\in[S_0,S(p)].
\]
For \(\alpha>0\) noninteger, \(n=\lceil\alpha\rceil\), define
\[
\bigl(\mathcal D^{\alpha}_{S\mid Q}f\bigr)(p)
 :=\frac{1}{\Gamma(n-\alpha)}
  \int_{S_0}^{S(p)}
  \bigl(S(p)-s\bigr)^{n-\alpha-1}
  \frac{d^n}{ds^n}\bigl(f\circ\gamma\bigr)(s)\,ds .
\tag{4.3}
\]
For \(S(p)<S_0\) the analogous right-sided integral is used. Equivalently, if in the local coordinates \((S,Q)\) one writes \(f=F(S,Q)\), then
\[
\bigl(\mathcal D^{\alpha}_{S\mid Q}f\bigr)(S,Q)
 =\frac{1}{\Gamma(n-\alpha)}
  \int_{S_0}^{S}(S-s)^{n-\alpha-1}
  \partial_S^{\,n}F(s,Q)\,ds .
\tag{4.4}
\]

Because \(\gamma\) is the unique segment of the fixed-charge fiber from the reference level set to \(p\), (4.3) is path-independent within the defining foliation, and it does not depend on any parametrization of \(\gamma\) other than the physical scalar \(S\).

### Theorem 4.4 (geometric naturality under state-space reparametrizations)

Let \(\Phi:M\to\widetilde M\) be a diffeomorphism, and set
\[
\widetilde S:=S\circ\Phi^{-1},\qquad
\widetilde Q_i:=Q_i\circ\Phi^{-1}.
\]
Let \(\widetilde X\) be the clock vector field of \((\widetilde M,\widetilde S,\widetilde Q)\). Then
\[
\Phi_*X=\widetilde X,
\tag{4.5}
\]
and for every \(f\in C^\infty(\widetilde M)\),
\[
\bigl(\mathcal D^{\alpha}_{\widetilde S\mid\widetilde Q}f\bigr)(\Phi(p))
 =\bigl(\mathcal D^{\alpha}_{S\mid Q}(f\circ\Phi)\bigr)(p).
\tag{4.6}
\]
Thus \(\mathcal D^\alpha_{S\mid Q}\) is invariant under passive coordinate changes and covariant under active state-space diffeomorphisms carrying the physical scalars \(S,Q\).

**Proof.** Since \(\Phi\) is a diffeomorphism, \(\widetilde S,\widetilde Q\) satisfy (4.1). For any \(p\in M\),
\[
(\Phi_*X)(\widetilde S)(\Phi(p))=X(S)(p)=1,\qquad
(\Phi_*X)(\widetilde Q_i)(\Phi(p))=X(Q_i)(p)=0.
\]
By uniqueness in Lemma 4.2, \(\Phi_*X=\widetilde X\). The flow lines of \(X\) map to those of \(\widetilde X\), and \(S\) is preserved as a parameter. Changing variables \(s=S\) in (4.3) and using \(f\circ\Phi\) gives (4.6). \(\square\)

### Proposition 4.5 (clock reparametrization law)

Fix \(Q\). Let \(\varphi\) be a smooth strictly increasing function, and set \(\widetilde S=\varphi(S)\).

1. For \(0<\alpha<1\), the operator defined with clock \(\widetilde S\) is
   \[
   \bigl(\mathcal D^{\alpha}_{\varphi(S)\mid Q}f\bigr)(p)
   =\frac{1}{\Gamma(1-\alpha)}
    \int_{S_0}^{S(p)}
    \bigl[\varphi(S(p))-\varphi(s)\bigr]^{-\alpha}
    \frac{d}{ds}\bigl(f\circ\gamma\bigr)(s)\,ds .
   \tag{4.7}
   \]
   It equals \(\mathcal D^\alpha_{S\mid Q}f\) for every \(f\) and every \(p\) if and only if \(\varphi(S)=S+c\) is a translation on the relevant interval.
2. For affine \(\varphi(S)=aS+b\) with \(a>0\), at every noninteger order \(\alpha>0\),
   \[
   \mathcal D^{\alpha}_{\varphi(S)\mid Q}f=a^{-\alpha}\,
   \mathcal D^{\alpha}_{S\mid Q}f .
   \tag{4.8}
   \]
   This is the expected physical dimension \([f][S]^{-\alpha}\); a dimensionless order requires a reference entropy scale.

**Proof.** Part 2 follows by substituting \(\tilde s=aS+b\) in (4.4): the \(n\)-th derivative in \(\tilde s\) contributes \(a^{-n}\), the kernel contributes \(a^{n-\alpha-1}\), and \(d\tilde s=a\,ds\), giving \(a^{-\alpha}\). Part 1 is the substitution \(v=\varphi(s)\) in the Caputo integral written in the \(v\)-clock: the derivative \(d/dv\) times \(dv\) becomes \(d/ds\,ds\), while the kernel becomes \([\varphi(S(p))-\varphi(s)]^{-\alpha}\). Equality with the \(S\)-clock for all \(f\) forces the two kernels to coincide, hence \(\varphi(S(p))-\varphi(s)=S(p)-s\) for all \(s,p\), i.e. \(\varphi(S)=S+c\) is a translation. \(\square\)

**Remark 4.6 (general vector-field version and why \(dS\) alone is insufficient).** More generally, choose any smooth vector field \(X\) and a smooth hypersurface \(\Sigma\) transverse to \(X\), and suppose each integral curve meets \(\Sigma\) at most once in the relevant domain. If \(\Phi_s\) denotes the flow of \(X\), let \(\ell(p)\) be defined by \(\Phi_{\ell(p)}(b(p))=p\) with \(b(p)\in\Sigma\). Then
\[
\bigl(\mathcal D^\alpha_{X,\Sigma}f\bigr)(p)
 :=\frac{1}{\Gamma(n-\alpha)}
  \int_0^{\ell(p)}(\ell(p)-s)^{n-\alpha-1}
  \frac{d^n}{ds^n}f\bigl(\Phi_s(b(p))\bigr)\,ds
\tag{4.6b}
\]
is natural under diffeomorphisms \(\Psi\) carrying \(X\) to \(Y=\Psi_*X\) and \(\Sigma\) to \(\Sigma'\). Definition 4.3 is the special case \(X=X_{S\mid Q}\), \(\Sigma=\{S=S_0\}\), for which \(\ell(p)=S(p)-S_0\).

In dimension at least two, \(S\) alone does not determine such a vector field. On \(\mathbb R^2\) with \(S(x,y)=x\), both \(X_0=\partial_x\) and \(X_1=\partial_x+\partial_y\) satisfy \(X_i(S)=1\). For \(f(x,y)=y\), at \(p=(x,y)\) with \(x>0\), anchored on \(\Sigma=\{x=0\}\), one has
\[
\mathcal D^\alpha_{X_0,\Sigma}f=0,\qquad
\mathcal D^\alpha_{X_1,\Sigma}f=\frac{x^{1-\alpha}}{\Gamma(2-\alpha)}\ne0
\quad(0<\alpha<1).
\tag{4.6c}
\]
Thus a complete held-fixed-charge map \(Q\) (equivalently, a chosen transverse vector field) is genuinely necessary; no function of \(S\) alone can remove the choice.

**Remark 4.7 (Kerr and multi-charge families).** For any black-hole family with \(k\) independent held-fixed charges, the same construction applies whenever \(dS\wedge dQ_1\wedge\cdots\wedge dQ_k\ne0\). In particular, for rotating black holes one may use \(M=(r_+,a)\) and the pair \((S,J)\), provided the corresponding Jacobian is nonzero. The construction does not select a preferred thermodynamical potential by itself; it makes the required choice explicit and geometrically well-defined. The RN–AdS example below shows that at a Davies point different natural pairs can have different regularity properties.

---

## 5. The RN–AdS critical point: smooth and singular clocks

### 5.1 Thermodynamic functions

Work in Planck units \(G=c=\hbar=k_B=1\) as in Part V of the archive. For four-dimensional RN–AdS with \(\Lambda=-3/L^2\),
\[
M(r,Q)=\frac12\left(r+\frac{Q^2}{r}+\frac{r^3}{L^2}\right),
\qquad
S(r,Q)=\pi r^2,
\qquad
T(r,Q)=\frac{1}{4\pi}\left(\frac1r-\frac{Q^2}{r^3}+\frac{3r}{L^2}\right),
\tag{5.1}
\]
and the free energy at fixed charge is
\[
F=M-TS
 =\frac{r}{4}-\frac{r^3}{4L^2}+\frac{3Q^2}{4r}.
\tag{5.2}
\]
The critical point is
\[
Q_c=\frac{L}{6},\qquad r_c=\frac{L}{\sqrt6},\qquad
T_c=\frac{\sqrt6}{3\pi L},\qquad S_c=\frac{\pi L^2}{6},\qquad
F_c=\frac{\sqrt6\,L}{18}.
\tag{5.3}
\]

### 5.2 Exact critical-point identities

Direct differentiation gives
\[
T_r=\frac{3L^2Q^2-L^2r^2+3r^4}{4\pi L^2r^4},
\qquad
T_{rr}=\frac{r^2-6Q^2}{2\pi r^5},
\tag{5.4}
\]
and hence
\[
T_r(r_c,Q_c)=0,\qquad T_{rr}(r_c,Q_c)=0,\qquad
T_{rrr}(r_c,Q_c)=\frac{36}{\pi L^4}.
\tag{5.5}
\]
Also
\[
T_Q(r,Q)=-\frac{Q}{2\pi r^3},\qquad
T_Q(r_c,Q_c)=-\frac{\sqrt6}{2\pi L^2}\ne0,\qquad
S_r=2\pi r,\qquad S_r(r_c)= \frac{2\pi L}{\sqrt6}\ne0 .
\tag{5.6}
\]
The two Jacobians are
\[
\det\frac{\partial(T,S)}{\partial(r,Q)}
 =T_rS_Q-T_QS_r=-\left(-\frac{Q}{2\pi r^3}\right)2\pi r
 =\frac{Q}{r^2},
\tag{5.7}
\]
so
\[
\det\frac{\partial(T,S)}{\partial(r,Q)}\Big|_c=\frac{Q_c}{r_c^2}=\frac1L\ne0,
\qquad
\det\frac{\partial(T,Q)}{\partial(r,Q)}=T_r,\quad
T_r(r_c,Q_c)=0.
\tag{5.8}
\]
Thus \((T,S)\) are good local coordinates at the RN–AdS critical point, while \((T,Q)\) are not. Equivalently, the level sets of \(S\) (fixed horizon radius) are transverse to the level sets of \(T\), whereas the level sets of \(Q\) are tangent to the level sets of \(T\) at the critical point.

### 5.3 Vector fields and the singularity of the fixed-charge temperature clock

The unique clock vector fields associated with the three natural pairs are obtained by solving (4.2):

* For \((S,Q)\):
  \[
  X_{S\mid Q}=\frac{1}{S_r}\,\partial_r
  =\frac{1}{2\pi r}\,\partial_r .
  \tag{5.9}
  \]
  It is smooth on the entire region \(r>0\), including the critical point.

* For \((T,S)\):
  \[
  X_{T\mid S}=b\,\partial_Q,\qquad b=\frac{1}{T_Q}=-\frac{2\pi r^3}{Q}.
  \tag{5.10}
  \]
  It is smooth on \(Q>0\), including the critical point, where
  \(b(r_c,Q_c)=-\pi\sqrt6\,L^2/3\ne0\).

* For \((T,Q)\):
  \[
  X_{T\mid Q}=\frac{1}{T_r}\,\partial_r .
  \tag{5.11}
  \]
  Along \(Q=Q_c\), using (5.4) and (5.5),
  \[
  \frac{1}{T_r(r,Q_c)}
   =\frac{\pi L^4}{18}(r-r_c)^{-2}
    +\frac{\sqrt6\,\pi L^3}{6}(r-r_c)^{-1}+O(1).
  \tag{5.12}
  \]
  In particular it is unbounded at \(r=r_c\) and cannot be extended smoothly across the critical point.

**Proposition 5.1.** At the RN–AdS critical point \(Q_c=L/6\), the canonical entropy-clock operators \(\mathcal D^\alpha_{S\mid Q}\) and \(\mathcal D^\alpha_{T\mid S}\) are smooth for every smooth state function, whereas the temperature-clock operator \(\mathcal D^\alpha_{T\mid Q}\) is not even defined as a smooth flow at the critical point because its vector field has the quadratic pole (5.12).

**Proof.** Immediate from (5.9)–(5.12) and Definition 4.3 / Lemma 4.2. \(\square\)

### 5.4 Exact two-path contrast for the free energy at order \(4/3\)

We now compute the free-energy fractional derivative at the critical point along the two natural paths. The result is a concrete realization of the path dependence of the fractional derivative in a multidimensional thermodynamic state space.

#### (a) Fixed entropy \(r=r_c\)

At fixed \(r\), use \(Q^2=4\pi r^3(T_0(r)-T)\) with \(T_0(r)=T(r,0)=(L^2+3r^2)/(4\pi L^2r)\). Substituting into (5.2),
\[
F(r,T)=r+\frac{2r^3}{L^2}-3\pi r^2\,T .
\tag{5.13}
\]
For fixed \(r=r_c\), \(F\) is affine in \(T\). Since every linear function has zero Caputo derivative of order \(1<\alpha<2\), we have, in particular,
\[
\left.{}^{C}D^{\,4/3}_{T}\,F(r_c,T)\right|_{T=T_c}=0
\quad\text{(critical-anchored, from either side).}
\tag{5.14}
\]

#### (b) Fixed charge \(Q=Q_c\)

Put \(r=r_c+\delta\). From (5.5),
\[
T(r_c+\delta,Q_c)
 =T_c+\frac{6}{\pi L^4}\,\delta^3+O(\delta^4),
\tag{5.15}
\]
and from (5.2),
\[
F(r_c+\delta,Q_c)-F_c+S_c\bigl(T(r_c+\delta,Q_c)-T_c\bigr)
 =-\frac{3\sqrt6}{2L^3}\,\delta^4+O(\delta^5).
\tag{5.16}
\]
Let \(a:=6/(\pi L^4)\), so \(|T-T_c|=a|\delta|^3+O(|\delta|^4)\) and
\(|\delta|=a^{-1/3}|T-T_c|^{1/3}+O(|T-T_c|^{2/3})\). Hence
\[
F(T,Q_c)-F_c+S_c(T-T_c)
 =-B_c\,|T-T_c|^{4/3}+O(|T-T_c|^{5/3}),
\tag{5.17}
\]
where
\[
B_c=\frac{3\sqrt6}{2L^3}\,a^{-4/3}
 =\frac{6^{1/6}}{4}\,\pi^{4/3}L^{7/3},
\tag{5.18}
\]
which is exactly the archived amplitude of Part V, eq. (4.14).

For a power \(x^\gamma\) with \(\gamma=4/3\in(1,2)\), the critical-anchored Caputo derivative of order \(\alpha=\gamma\) has the finite nonzero limit \(\Gamma(\gamma+1)=\Gamma(7/3)\) (Part V, Lemma 3.1 / Theorem 3.2; we verify the Beta integral directly in `verify.py`). Therefore
\[
\lim_{T\uparrow T_c}{}^{C}D^{\,4/3}_{T}
 \bigl[F(T,Q_c)-F_c+S_c(T-T_c)\bigr]
 =-B_c\,\Gamma(7/3)\ne0,
\tag{5.19}
\]
and the limit from \(T\downarrow T_c\) is the same value (with the analogous one-sided convention). Adding the linear term \(S_c(T-T_c)\) does not change a Caputo derivative of order \(1<\alpha<2\).

#### (c) Conclusion (Theorem 5.2)

**Theorem 5.2 (fixed-charge versus fixed-entropy free-energy contrast).** At the same thermodynamic point \((r_c,Q_c)\), for the same order \(\alpha=4/3\) and the same function \(F\), the two smooth thermodynamic paths give
\[
\boxed{\ \lim {}^{C}D^{4/3}_{T}F\big|_{\text{fixed }Q=Q_c}
       =-B_c\,\Gamma(7/3)\ne0,
 \qquad
 {}^{C}D^{4/3}_{T}F\big|_{\text{fixed }r=r_c}=0 .\ }
\tag{5.20}
\]
Thus no single path-independent fractional derivative of the free energy exists on the bare \((T,Q)\) manifold. The canonical operator \(\mathcal D^\alpha_{S\mid Q}\) of Definition 4.3 (natural by Theorem 4.4) chooses the fixed-charge entropy fibers and is smooth at the critical point; the fixed-charge temperature clock is singular; the fixed-entropy temperature clock is smooth but gives a different value. The choice of clock is not a convention without content: it is fixed by the regularity and by the physical foliation one elects to use.

---

## 6. Scope, limitations, and what is not claimed

* **Only Caputo-type path functionals are classified.** The no-go theorem concerns operators that restrict to the Caputo derivative of \(f\circ\gamma\) along every smooth path. It does not rule out spectral fractional powers of a Laplace–Beltrami operator, which require an additional metric and do not restrict to one-dimensional Caputo derivatives along arbitrary curves. Those are different objects and were not needed here.
* **No physical replacement for Einstein gravity** is proposed, and no claim is made that \(\mathcal D^\alpha_{S\mid Q}\) is the uniquely “correct” physical fractional derivative. The theorem identifies the minimal geometric data (a clock and held-fixed charges) needed to make the notion well-defined and natural.
* **The RN–AdS identities use the archived thermodynamic background and archived amplitude \(B_c\)** from Part V of the volume. The new content is the global no-go theorem, the canonical construction and its naturality, the vector-field regularity classification, and the exact fixed-\(Q\) versus fixed-\(S\) free-energy contrast (5.20).
* **No literature-priority claim** is made.

---

## 7. Verification

The accompanying `verify.py` performs deterministic symbolic and high-precision checks:

1. Symbolic verification of the kernel identity (3.1) for \(n=1,2,3\), plus numerical positivity on representative \(\alpha\).
2. Direct high-precision quadrature versus the exact beta-function formula (3.5) for seven noninteger orders \(\alpha=0.3,0.5,0.8,1.2,4/3,1.7,2.4\); all differences nonzero with sign \((-1)^n\).
3. Exact nonlinear reparametrization defect formula \(D_{\text{rep}}/D_{\text{orig}}=12/[(4-\alpha)(3-\alpha)]\ne1\) and the kernel mismatch for \(0<\alpha<1\).
4. Symbolic naturality check of the fiberwise clock operator under a nonlinear passive coordinate transformation, plus the explicit \(S\)-alone non-uniqueness values (4.6c) for \(0<\alpha<1\).
5. Symbolic verification of all RN–AdS critical-point identities (5.3)–(5.12), including \(T_{rrr}=36/(\pi L^4)\), the Jacobians \(Q/r^2\to1/L\) and \(T_r\to0\), the smooth vector fields (5.9),(5.10), and the exact leading singularity \(\pi L^4(r-r_c)^{-2}/18\) of \(1/T_r\).
6. Symbolic verification of the fixed-\(r\) affine expression (5.13), the fixed-\(Q\) expansion coefficients (5.15)–(5.16), the identity \(B_c=6^{1/6}\pi^{4/3}L^{7/3}/4\), and the Beta-integral evaluation of \(\Gamma(7/3)\).

The saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`.
