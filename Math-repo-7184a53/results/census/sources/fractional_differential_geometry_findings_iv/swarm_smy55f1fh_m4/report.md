# Curvature obstructions to spectral fractionalization of twisted covariant exterior derivatives

**Member:** `m4` — **swarm:** `smy55f1fh` — **direction:** `d1` (Part I, open point 4: twisted bundles and nonflat connections).

**Status.** Complete, self-contained proof of one narrow result (a general exact commutator identity plus its sharp explicit evaluation on the magnetic monopole line bundle over $S^2$) with explicit constants and deterministic verification in `verify.py` / `verify_output.txt` (ending in `ALL CHECKS PASSED`). No claim of literature priority is made; classical, archived and new material are separated in `sources.md`.

---

## 0. Result

Let $M$ be a Riemannian manifold and let $E\to M$ be a Hermitian vector bundle with a metric connection $\nabla$. Write
\[
d:=d_\nabla:\Omega^k(E)\to\Omega^{k+1}(E),\qquad
\delta:=d_\nabla^*:\Omega^{k+1}(E)\to\Omega^k(E),
\]
and let $F_\nabla=d_\nabla^2\in\Omega^2(\operatorname{End}E)$ be the curvature $2$-form. The twisted Hodge Laplacian on $E$-valued forms is
\[
\Delta_E:=d_\nabla\delta_\nabla+\delta_\nabla d_\nabla .
\tag{0.1}
\]

The archived Part I proved that for a **flat** connection the spectral multiplier $A_{s,k}=\Delta_k^{(s-1)/2}$ commutes with $d_\nabla$, yielding a nilpotent fractional de Rham complex. We prove the exact nonflat obstruction and evaluate it on the first Chern class $1$ magnetic monopole line bundle over the unit sphere.

### Theorem A (exact commutator and flatness criterion; any bundle)

On smooth compactly supported $E$-valued forms one has the operator identity
\[
[\Delta_E,d_\nabla]=[\delta_\nabla,M_{F_\nabla}],
\qquad M_{F_\nabla}(\omega):=F_\nabla\wedge\omega ,
\tag{0.2}
\]
and hence, on sections $u\in\Gamma(E)$,
\[
[\Delta_E,d_\nabla]u=\delta_\nabla(F_\nabla\wedge u).
\tag{0.3}
\]
If $p\in M$ and $F_{\nabla,p}\ne0$, then the principal symbol of $[\Delta_E,d_\nabla]$ at $p$ is nonzero: as a map $E_p\to T_p^*M\otimes E_p$ it is, up to the standard factor $i$,
\[
\sigma_1([\Delta_E,d_\nabla])(p,\xi)\,u=-\iota_\xi F_{\nabla,p}\,u ,
\qquad \xi\in T_p^*M,\quad u\in E_p .
\tag{0.4}
\]
Consequently
\[
[\Delta_E,d_\nabla]=0\quad\Longleftrightarrow\quad F_\nabla\equiv0 ,
\tag{0.5}
\]
so spectral commutation with the ordinary twisted exterior derivative holds only for flat connections.

### Theorem B (explicit fractional defects on the monopole bundle over $S^2$)

Let $L=\mathcal O(1)\to S^2$ be the holomorphic line bundle of Chern number $1$ over the unit round sphere, equipped with its Chern connection $\nabla$ (explicit formulas in §2). Let $s>0$, and let $A_{s,k}$ be the spectral fractional multiplier
\[
A_{s,k}\phi=\lambda^{(s-1)/2}\phi\quad\text{if }\Delta_k\phi=\lambda\phi,\ \lambda>0,
\qquad A_{s,k}\phi=0\quad\text{if }\Delta_k\phi=0,
\tag{0.6}
\]
as in archived Part I, equation (0.1). Define
\[
d_\nabla^{(s)}|_{\Omega^k(E)}:=d_\nabla A_{s,k},\qquad
\delta_\nabla^{(s)}|_{\Omega^k(E)}:=A_{s,k-1}\delta_\nabla .
\tag{0.7}
\]
Let $\sigma\in\Gamma(L)$ be the global section which equals $1$ in the finite stereographic holomorphic frame (§2.1). Then $\Delta_0\sigma=\frac12\sigma$, $\Delta_1(d_\nabla\sigma)=d_\nabla\sigma$, and for every $s>0$:
\[
\boxed{\begin{aligned}
\big(A_{s,1}d_\nabla-d_\nabla A_{s,0}\big)\sigma
   &= \bigl(1-2^{(1-s)/2}\bigr)\,d_\nabla\sigma ,
   \tag{0.8}\\[2mm]
\big(d_\nabla^{(s)}\big)^2\sigma
   &= 2^{(1-s)/2}F_\nabla\sigma
    = -\frac{i}{2}\,2^{(1-s)/2}\,\sigma\,\mathrm{vol}_g ,
   \tag{0.9}\\[2mm]
\Big(d_\nabla^{(s)}\delta_\nabla^{(s)}
      +\delta_\nabla^{(s)}d_\nabla^{(s)}-\Delta_1^s\Big)(d_\nabla\sigma)
   &= \Bigl(2^{-s}-\frac12\Bigr)\,d_\nabla\sigma .
   \tag{0.10}
\end{aligned}}
\]
In particular:
* the degree-preserving spectral multiplier $A_{s,\bullet}$ fails to commute with $d_\nabla$ unless $s=1$ (first identity);
* the fractional exterior derivative is not nilpotent for any $s>0$: $F_\nabla\sigma\ne0$, and the coefficient in (0.9) equals $1$ exactly at $s=1$;
* the fractional twisted Hodge identity fails on the positive eigenform $d_\nabla\sigma$ unless $s=1$ (third identity).

All witnesses lie in the positive eigenspaces $\lambda=\frac12$ and $\lambda=1$, so the statements are independent of any convention on $\ker\Delta_k$.

Moreover, with the $L^2$ inner product on $S^2$,
\[
\langle\sigma,\sigma\rangle=2\pi,\qquad
\langle F_\nabla\sigma,\sigma\rangle=-i\pi,\qquad
\big\langle (d_\nabla^{(s)})^2\sigma,\sigma\big\rangle
   =-i\pi\,2^{(1-s)/2}.
\tag{0.11}
\]
Here $F_\nabla=-\frac{i}{2}\mathrm{vol}_g$, the total curvature is $\int_{S^2}\operatorname{tr}F_\nabla=-2\pi i$, and $\int_{S^2}\frac{i}{2\pi}\operatorname{tr}F_\nabla=1$; (0.11) gives the exact fractional-curvature pairing on the same section.

---

## 1. General commutator/Bianchi obstruction (proof of Theorem A)

We recall that for every $E$-valued form $\omega$,
\[
d_\nabla^2\omega=F_\nabla\wedge\omega=M_{F_\nabla}\omega,
\tag{1.1}
\]
the twisted Bianchi identity $d_\nabla F_\nabla=0$ being the usual consequence of $d_\nabla^3=0$ where defined. (We do not need the Bianchi identity itself below beyond (1.1).)

### 1.1 Proof of (0.2)

Using (1.1) twice,
\[
\begin{aligned}
(\Delta_E d_\nabla-d_\nabla\Delta_E)\omega
&=(d_\nabla\delta_\nabla+\delta_\nabla d_\nabla)d_\nabla\omega
 -d_\nabla(d_\nabla\delta_\nabla+\delta_\nabla d_\nabla)\omega\\
&=d_\nabla\delta_\nabla d_\nabla\omega
 +\delta_\nabla d_\nabla^2\omega
 -d_\nabla^2\delta_\nabla\omega
 -d_\nabla\delta_\nabla d_\nabla\omega\\
&=\delta_\nabla M_{F_\nabla}\omega-M_{F_\nabla}\delta_\nabla\omega,
\end{aligned}
\]
which is (0.2). On a section $u$ one has $\delta_\nabla u=0$ (there are no $(-1)$-forms), so (0.3) follows.

### 1.2 Principal symbol and flatness criterion

Fix $p\in M$ and a local orthonormal frame $e_1,\dots,e_n$ with $\nabla e_i(p)=0$. For a local section $u$ extending $u_p\in E_p$, differentiating $F_\nabla u$ gives
\[
\nabla_{e_i}(F_\nabla\wedge u)
   =(\nabla_{e_i}F_\nabla)\wedge u+F_\nabla\wedge\nabla_{e_i}u .
\]
Since $\delta_\nabla=-\sum_i\iota_{e_i}\nabla_{e_i}$ on $2$-forms in normal frame at $p$, the first-order part of $\delta_\nabla(F_\nabla\wedge u)$ is obtained by retaining only the ordinary derivative part of $\nabla_{e_i}u$ (the connection coefficient part is zero order) and contracting:
\[
\sigma_1\!\left([\Delta_E,d_\nabla]\right)(p,\xi)u
   = -\,\iota_\xi F_{\nabla,p}\,u .
\tag{1.2}
\]
Up to the conventional factor $i$ from $\partial_j\mapsto i\xi_j$, this is (0.4); the sign is immaterial for vanishing.

If $F_{\nabla,p}\ne0$, choose $X,Y\in T_pM$ with $F_{\nabla,p}(X,Y)\ne0$ in $\operatorname{End}(E_p)$. Then the linear map
\[
T_p^*M\to T_p^*M\otimes\operatorname{End}(E_p),
\qquad \xi\mapsto\iota_\xi F_{\nabla,p},
\]
is not identically zero (contractions determine an alternating form), so for some $\xi$ the map $u\mapsto -(\iota_\xi F_{\nabla,p})u$ is nonzero. Hence the principal symbol, and therefore the differential operator $[\Delta_E,d_\nabla]$, is nonzero. If this holds for one $p$, it is nonzero on a neighborhood, so $[\Delta_E,d_\nabla]\ne0$. Conversely, if $F_\nabla\equiv0$, then $d_\nabla^2=0$ and the displayed proof gives $[\Delta_E,d_\nabla]=0$ directly (equivalently, $d_\nabla$ commutes with the de Rham Hodge Laplacian). This proves (0.5).

**Order remark.** The curvature enters the twisted Hodge Laplacian through the zeroth-order term $M_{F_\nabla}$ in the Weitzenböck decomposition, but the commutator $[\Delta_E,d_\nabla]$ itself is a first-order differential operator with principal symbol (0.4). It is not an order-zero operator unless $F_\nabla\equiv0$; the exact formula (0.2) identifies both its first-order symbol and its zeroth-order $\nabla F_\nabla$ part.

---

## 2. The magnetic monopole line bundle on $S^2$

We use the stereographic coordinate $z=x+iy\in\mathbb C$ on $S^2\setminus\{\infty\}$ and the round metric of radius $1$:
\[
g=\frac{4\,|dz|^2}{(1+|z|^2)^2},\qquad
\mathrm{vol}_g=\frac{4\,dx\wedge dy}{(1+|z|^2)^2}
            =\frac{2i}{(1+|z|^2)^2}\,dz\wedge d\bar z .
\tag{2.1}
\]
The orientation is fixed by $\mathrm{vol}_g$. Put $r^2=x^2+y^2$. Since the metric is conformal to the Euclidean metric, the Hodge star on forms is
\[
*dz=-i\,dz,\qquad *d\bar z=i\,d\bar z,\qquad *\mathrm{vol}_g=1,
\tag{2.2}
\]
and for a scalar coefficient $h$,
\[
*\!\left(h\,dz\wedge d\bar z\right)=\frac{h\,(1+r^2)^2}{2i}
   =-i\,\frac{(1+r^2)^2}{2}\,h .
\tag{2.3}
\]

### 2.1 Line bundle, Hermitian metric and Chern connection

Let $L=\mathcal O(1)$ be given by two holomorphic frames $e_0$ over $U_0=\mathbb C$ (coordinate $z$) and $e_\infty$ over $U_\infty=\mathbb C$ (coordinate $w=1/z$), with transition
\[
e_\infty=z\,e_0\qquad (z=1/w).
\tag{2.4}
\]
Define Hermitian fibre metrics
\[
h_0(z)=\frac{1}{1+|z|^2},\qquad h_\infty(w)=\frac{1}{1+|w|^2},
\tag{2.5}
\]
i.e. $|e_0|^2=h_0$, $|e_\infty|^2=h_\infty$. They are compatible: on the overlap,
\[
|e_\infty|^2=|z|^2|e_0|^2=\frac{|z|^2}{1+|z|^2}
 =\frac{1}{1+|w|^2}.
\tag{2.6}
\]
In the holomorphic frame $e_0$ the Chern connection has $(0,1)$-part $\bar\partial$ and connection $1$-form
\[
A_0=h_0^{-1}\partial h_0=-\frac{\bar z}{1+|z|^2}\,dz .
\tag{2.7}
\]
In the chart $w=1/z$,
\[
A_\infty=-\frac{\bar w}{1+|w|^2}\,dw
          =A_0-\frac{dw}{w},
\tag{2.8}
\]
which is exactly the frame transformation $A_\infty=A_0+z^{-1}dz$ for $e_\infty=ze_0$ (since $z^{-1}dz=-w^{-1}dw$). Thus $\nabla$ is a globally defined unitary connection.

Its curvature is computed on $U_0$ by
\[
\partial_{\bar z}A_z=-\frac{1}{(1+|z|^2)^2},
\qquad
F_\nabla=d_\nabla^2=dA_0
 =\frac{dz\wedge d\bar z}{(1+|z|^2)^2}
 =-\frac{i}{2}\,\mathrm{vol}_g .
\tag{2.9}
\]
Consequently
\[
\int_{S^2}\operatorname{tr}F_\nabla
 =\left(-\frac{i}{2}\right)(4\pi)=-2\pi i,
\qquad
\int_{S^2}\frac{i}{2\pi}\operatorname{tr}F_\nabla=1.
\tag{2.10}
\]
Thus $L$ is the magnetic monopole line bundle with first Chern class $c_1(L)=1$ (with the standard convention $c_1=[\frac{i}{2\pi}F_\nabla]$).

### 2.2 The distinguished section and its first derivatives

Let $\sigma$ be the global smooth section whose holomorphic-frame coefficients are
\[
\sigma|_{U_0}=1\cdot e_0,\qquad
\sigma|_{U_\infty}=w\cdot e_\infty .
\tag{2.11}
\]
Indeed $e_\infty=z e_0$ gives $w e_\infty=(1/z)z e_0=e_0$ on the overlap, so (2.11) defines a global smooth (in fact holomorphic) section.

In $U_0$, using the covariant exterior derivative
\[
d_\nabla f=(\partial_z f+A_z f)\,dz+(\partial_{\bar z}f)\,d\bar z ,
\qquad A_z:=-\frac{\bar z}{1+|z|^2},
\tag{2.12}
\]
we obtain from $f=1$:
\[
d_\nabla\sigma=A_z\,dz=-\frac{\bar z}{1+|z|^2}\,dz ,
\qquad d_\nabla\sigma\ne0.
\tag{2.13}
\]
In $U_\infty$ the same form is $\frac{1}{1+|w|^2}\,dw\cdot e_\infty$, which is smooth at $w=0$.

For $E$-valued $1$- and $2$-forms in $2$ dimensions the formal adjoint of $d_\nabla$ is
\[
\delta_\nabla=-*d_\nabla *
\tag{2.14}
\]
(with $*$ acting complex-linearly on the form factor), and $\delta_\nabla=0$ on sections. We now compute all basic identities in the chart $U_0$; both sides are smooth global sections/forms, so equalities proved on the dense open chart extend to all of $S^2$.

First, from (2.13),
\[
*d_\nabla\sigma=* (A_z\,dz)=-iA_z\,dz .
\]
Since the coefficient is a section and $\partial_{\bar z}A_z=-(1+r^2)^{-2}$,
\[
d_\nabla(*d_\nabla\sigma)
  =\partial_{\bar z}(-iA_z)\,d\bar z\wedge dz
  =\frac{-i\,dz\wedge d\bar z}{(1+r^2)^2}.
\]
Applying $*$ via (2.3) gives $-1/2$, hence
\[
\delta_\nabla d_\nabla\sigma
  =-*d_\nabla*d_\nabla\sigma=\frac12\,\sigma,
\qquad\text{i.e.}\qquad
\Delta_0\sigma=\frac12\,\sigma .
\tag{2.15}
\]
Next,
\[
d_\nabla^2\sigma=F_\nabla\sigma
  =-\frac{i}{2}\,\sigma\,\mathrm{vol}_g ,
\tag{2.16}
\]
which also follows from (2.9) and equals one of the forms in (0.9). Its value as a $dz\wedge d\bar z$-form is $(1+r^2)^{-2}dz\wedge d\bar z$.

We also need $\delta_\nabla(F_\nabla\sigma)$. From (2.16), $*(F_\nabla\sigma)=-\frac i2\sigma$, hence
\[
d_\nabla*(F_\nabla\sigma)=-\frac i2\,d_\nabla\sigma,
\qquad
*(d_\nabla*(F_\nabla\sigma))=-\frac i2\,(*d_\nabla\sigma).
\]
Using $*d_\nabla\sigma=-i\,d_\nabla\sigma$,
\[
*(d_\nabla*(F_\nabla\sigma))=\Bigl(-\frac i2\Bigr)(-i)\,d_\nabla\sigma
   =-\frac12\,d_\nabla\sigma,
\]
and therefore
\[
\delta_\nabla(F_\nabla\sigma)=-\ast d_\nabla\ast(F_\nabla\sigma)
  =\frac12\,d_\nabla\sigma .
\tag{2.17}
\]
Finally, since $\delta_\nabla d_\nabla\sigma=\frac12\sigma$ and $d_\nabla^2\sigma=F_\nabla\sigma$, the twisted Hodge Laplacian on $1$-forms satisfies
\[
\Delta_1(d_\nabla\sigma)
 =d_\nabla\delta_\nabla d_\nabla\sigma
  +\delta_\nabla d_\nabla^2\sigma
 =\frac12\,d_\nabla\sigma+\frac12\,d_\nabla\sigma
 =d_\nabla\sigma .
\tag{2.18}
\]
Thus
\[
\Delta_0\sigma=\frac12\sigma,\qquad
\Delta_1(d_\nabla\sigma)=d_\nabla\sigma,\qquad
d_\nabla\sigma\ne0,\qquad F_\nabla\sigma\ne0.
\tag{2.19}
\]
(This also shows that all fractional powers below act by unambiguous positive scalars on the two vectors used.)

Note that $\Delta_0$ has no kernel: if $\Delta_0 f=0$, then $0=\langle\Delta_0 f,f\rangle=\|d_\nabla f\|^2$ so $d_\nabla f=0$, and then $0=d_\nabla^2 f=F_\nabla f=-\frac i2 f\,\mathrm{vol}_g$ forces $f=0$ since $F_\nabla$ is nowhere zero as a scalar $2$-form. No statement about $\ker\Delta_1$ is needed; the vector $d_\nabla\sigma$ is a positive eigenvector of eigenvalue $1$.

---

## 3. Fractional identities (proof of Theorem B)

Let $s>0$ and put $\alpha=(s-1)/2$. By (2.19) and the definition (0.6),
\[
A_{s,0}\sigma=\Bigl(\frac12\Bigr)^\alpha\sigma
   =2^{-\alpha}\sigma,\qquad
A_{s,1}(d_\nabla\sigma)=1^\alpha d_\nabla\sigma=d_\nabla\sigma .
\tag{3.1}
\]

### 3.1 Noncommutation (0.8)

Using (3.1),
\[
A_{s,1}d_\nabla\sigma-d_\nabla A_{s,0}\sigma
 =d_\nabla\sigma-2^{-\alpha}d_\nabla\sigma
 =\bigl(1-2^{-\alpha}\bigr)d_\nabla\sigma
 =\bigl(1-2^{(1-s)/2}\bigr)d_\nabla\sigma .
\]
Since $2^{(1-s)/2}=1$ iff $s=1$, this vanishes exactly at $s=1$. At $s=3$ ($\alpha=1$) it equals $\frac12 d_\nabla\sigma$, which agrees with the general identity (0.3) and (2.17): $[\Delta_E,d_\nabla]\sigma=\delta_\nabla(F_\nabla\sigma)=\frac12d_\nabla\sigma$. At $s=1$ ($\alpha=0$) $A_{1,\bullet}$ is the identity on the positive spectrum, so this particular commutator is zero; the failure of $\Delta_E$ itself to commute is the general obstruction of Theorem A.

### 3.2 Fractional nilpotence/curvature defect (0.9)

By definition,
\[
d_\nabla^{(s)}\sigma=d_\nabla A_{s,0}\sigma
 =2^{-\alpha}d_\nabla\sigma .
\]
Apply $d_\nabla^{(s)}$ once more:
\[
(d_\nabla^{(s)})^2\sigma
 =d_\nabla A_{s,1}\bigl(2^{-\alpha}d_\nabla\sigma\bigr)
 =2^{-\alpha}d_\nabla^2\sigma
 =2^{-\alpha}F_\nabla\sigma
 =2^{(1-s)/2}F_\nabla\sigma .
\]
This is (0.9). Since $F_\nabla\sigma=-\frac i2\sigma\,\mathrm{vol}_g\ne0$, the square is nonzero for every $s>0$. Its scalar factor relative to the ordinary curvature $F_\nabla\sigma$ is
\[
C(s):=2^{(1-s)/2},
\]
with $C(1)=1$ and $C(s)\ne1$ for $s\ne1$.

### 3.3 Fractional Hodge identity defect (0.10)

Put $\omega:=d_\nabla\sigma$. We compute both terms in $\Delta_1^{(s)}:=d_\nabla^{(s)}\delta_\nabla^{(s)}+\delta_\nabla^{(s)}d_\nabla^{(s)}$ acting on $\omega$.

First, $\delta_\nabla\omega=\Delta_0\sigma=\frac12\sigma$, so
\[
\delta_\nabla^{(s)}\omega
 =A_{s,0}\delta_\nabla\omega
 =\frac12\,A_{s,0}\sigma
 =\frac12\,2^{-\alpha}\sigma
 =2^{-(1+\alpha)}\sigma .
\]
Therefore, using $d_\nabla\sigma=\omega$ and $A_{s,0}\sigma=2^{-\alpha}\sigma$,
\[
d_\nabla^{(s)}\delta_\nabla^{(s)}\omega
 =d_\nabla A_{s,0}\bigl(2^{-(1+\alpha)}\sigma\bigr)
 =2^{-(1+\alpha)}2^{-\alpha}d_\nabla\sigma
 =2^{-(1+2\alpha)}\omega
 =2^{-s}\omega .
\tag{3.2}
\]
Second,
\[
d_\nabla^{(s)}\omega
 =d_\nabla A_{s,1}\omega
 =d_\nabla\omega
 =d_\nabla^2\sigma
 =F_\nabla\sigma .
\]
Apply $\delta_\nabla^{(s)}=A_{s,1}\delta_\nabla$ and use (2.17), (3.1):
\[
\delta_\nabla^{(s)}d_\nabla^{(s)}\omega
 =A_{s,1}\delta_\nabla(F_\nabla\sigma)
 =A_{s,1}\Bigl(\frac12\omega\Bigr)
 =\frac12\,\omega .
\tag{3.3}
\]
Combining (3.2) and (3.3),
\[
\Delta_1^{(s)}\omega=\Bigl(2^{-s}+\frac12\Bigr)\omega .
\tag{3.4}
\]
On the other hand, because $\omega$ is an eigenvector of $\Delta_1$ with eigenvalue $1$,
\[
\Delta_1^s\omega=1^s\omega=\omega .
\tag{3.5}
\]
Subtracting (3.5) from (3.4) gives
\[
\bigl(\Delta_1^{(s)}-\Delta_1^s\bigr)\omega
 =\Bigl(2^{-s}+\frac12-1\Bigr)\omega
 =\Bigl(2^{-s}-\frac12\Bigr)\omega ,
\]
which proves (0.10). The factor $2^{-s}-\frac12$ vanishes iff $s=1$.

### 3.4 Integral pairing (0.11)

The Hermitian norm of the section $\sigma$ in the frame $e_0$ is $|\sigma|^2=h_0=(1+r^2)^{-1}$. Using polar coordinates and (2.1),
\[
\langle\sigma,\sigma\rangle
 =\int_{\mathbb C}\frac{1}{1+r^2}\,\frac{4\,dx\,dy}{(1+r^2)^2}
 =\int_0^{2\pi}\!\!\int_0^\infty
   \frac{4r}{(1+r^2)^3}\,dr\,d\varphi
 =2\pi .
\tag{3.6}
\]
Since $F_\nabla\sigma=-\frac i2\sigma\,\mathrm{vol}_g$,
\[
\langle F_\nabla\sigma,\sigma\rangle
 =-\frac i2\langle\sigma,\sigma\rangle=-i\pi .
\tag{3.7}
\]
Combining with (0.9),
\[
\big\langle (d_\nabla^{(s)})^2\sigma,\sigma\big\rangle
 =2^{(1-s)/2}\langle F_\nabla\sigma,\sigma\rangle
 =-i\pi\,2^{(1-s)/2}.
\tag{3.8}
\]
This is the exact fractional-curvature pairing.

---

## 4. Consequences, scope and limitations

### 4.1 What is proved

1. **Exact general obstruction.** For any metric connection on any Hermitian vector bundle over a Riemannian manifold, $[\Delta_E,d_\nabla]=[\delta_\nabla,F_\nabla\wedge\cdot]$; its principal symbol on sections is $-\iota_\xi F_\nabla$, and $\Delta_E$ commutes with $d_\nabla$ if and only if $F_\nabla\equiv0$ (Theorem A). Thus the flat-connection hypothesis of archived Part I Lemma 1.1 is not a technical convenience: it is sharp.
2. **Explicit nonperturbative counterexample to fractional commutation/nilpotence/Hodge identity.** On the nontrivial magnetic monopole bundle $\mathcal O(1)\to S^2$ with $c_1=1$, the single explicit holomorphic section $\sigma$ gives the three exact identities (0.8)–(0.10) for every $s>0$, with constants $1-2^{(1-s)/2}$, $2^{(1-s)/2}$, and $2^{-s}-\frac12$.
3. **Quantitative pairing.** The fractional curvature expectation on $\sigma$ is exactly $-i\pi\,2^{(1-s)/2}$ (equation (0.11)), while the ordinary pairing is $-i\pi$ and the total curvature integral is $-2\pi i$, with Chern number $1$.

### 4.2 What is not claimed / limitations

* We do **not** compute the full spectra of $\Delta_1$ or $\Delta_2$ on $L=\mathcal O(1)$, nor the dimensions of their kernels. The identities only use the positive eigenlines $\Delta_0\sigma=\frac12\sigma$ and $\Delta_1(d_\nabla\sigma)=d_\nabla\sigma$.
* We do **not** construct a topological fractional characteristic class or claim that $C(s)=2^{(1-s)/2}$ is a topological invariant. It is an exact spectral scaling on the distinguished positive eigenline; equation (0.11) is a pairing, not a Chern--Weil integral of a closed fractional curvature form.
* Only degree-preserving spectral multipliers of $\Delta_E$ of the archived form (0.6) are treated. Other nonlinear functional calculi, non-unitary connections, manifolds with boundary, noncompact bases, infinite-rank bundles, and higher-dimensional monopole bundles are outside this report.
* For $0<s<1$ the multiplier $A_{s,k}=\Delta_k^{-(1-s)/2}$ is unbounded; the identities are proved on the smooth eigenvectors used (where all powers are finite sums), not as bounded-operator statements on all $L^2$ forms.
* No claim of literature priority is made; classical facts are separated in `sources.md`.

---

## 5. Deterministic verification

`verify.py` uses exact symbolic algebra (`sympy`) and deterministic high-precision exponent comparisons. It verifies:
* the stereographic curvature computation $F_\nabla=-\frac i2\mathrm{vol}_g$, the transition/gauge relation and the Chern density integral $1$;
* the global-section identities $\delta_\nabla d_\nabla\sigma=\frac12\sigma$, $d_\nabla^2\sigma=F_\nabla\sigma$, $\delta_\nabla(F_\nabla\sigma)=\frac12d_\nabla\sigma$, and $\Delta_1(d_\nabla\sigma)=d_\nabla\sigma$;
* the general identity $[\Delta_E,d_\nabla]u=\delta_\nabla(F_\nabla u)$ on a non-eigenfunction test section;
* the symbol formula $\|\iota_\xi F\|^2=|F|^2|\xi|^2$ in $2$ dimensions, confirming nonvanishing when $F_p\ne0$;
* the three fractional identities (0.8)–(0.10) at several values $s\in\{\frac12,1,\frac32,2,\frac52,3\}$, including the exact vanishing at $s=1$;
* the inner products (3.6)–(3.8) by exact radial integration;
* positivity of the two eigenvalues and nonvanishing of $d_\nabla\sigma$ and $F_\nabla\sigma$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
