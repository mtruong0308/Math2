# Fractional Conformal Curvature and Black-Hole Initial Data: A Sharp $s=1$ ADM-Mass Threshold and Failure of Positive-Mass Bounds

**Member:** m8 (swarm smy3iinmw)  
**Status:** self-contained exact derivations, symbolic verification, and high-precision numerical checks completed. This is a controlled initial-data model, not a claim of a physical replacement for Einstein gravity and not a priority claim.

---

## 1. Scope and main results

This report studies a fractional replacement of the scalar curvature in the conformally flat formulation of the three-dimensional Hamiltonian constraint of general relativity. On a time-symmetric slice, the extrinsic curvature (ADM canonical momentum) vanishes and the classical constraint is the scalar-curvature equation. For a conformally flat slice
$$
\gamma_{ij}=\psi^4\delta_{ij},\qquad \psi>0,
$$
the ordinary scalar curvature is
$$
{}^{(3)}R[\gamma]=-8\psi^{-5}\Delta\psi
=8\psi^{-5}(-\Delta)\psi ,
$$
where $\Delta=\delta^{ij}\partial_i\partial_j$ has negative Fourier symbol. We replace $-\Delta$ by the positive fractional Laplacian
$$
A_s:=(-\Delta)^s,\qquad \widehat{A_s f}(\xi)=|\xi|^{2s}\widehat f(\xi),
\qquad 0<s\le 1,
$$
and define
$$
\mathcal R_s[\psi]:=8\psi^{-5}A_s\psi .
\tag{1.1}
$$
Thus $\mathcal R_1$ is exactly the ordinary scalar curvature. We impose the fractional vacuum equation $\mathcal R_s[\psi]=0$ away from an isolated end/singularity and derive exact complete spherical geometries.

The main exact results are:

1. **Covariance/dimensional obstruction (Proposition 2.2).** Under a constant dilation $x'=\lambda x$, with the conformal factor rescaled so that the physical metric is unchanged, the prescription (1.1) changes by $\lambda^{\,2-2s}$. It is a scalar of the required dimension $L^{-2}$ only for $s=1$; for every $s\ne1$ it requires an explicit length scale. This is a sharp obstruction already at the level of units, before considering general diffeomorphisms.
2. **Exact fractional-harmonic radial field (Lemma 3.1, Proposition 3.2).** For $0<s<1$, set
   $$q:=3-2s\in(1,3),\qquad
   \kappa_s:=\frac{2^{2s}\pi^{3/2}\Gamma(s)}{\Gamma(q/2)}>0 .$$
   In $\mathbb R^3$,
   $$(-\Delta)^s |x|^{-q}=\kappa_s\delta_0 .$$
   Consequently, for every $C>0$,
   $$\psi_C(r)=1+C r^{-q}$$
   satisfies $A_s\psi_C=0$ on $\mathbb R^3\setminus\{0\}$ and hence $\mathcal R_s[\psi_C]=0$ there.
3. **Exact two-ended wormhole/minimal-sphere geometry (Theorem 4.1).** The metric
   $$\gamma_C=\psi_C(r)^4\bigl(dr^2+r^2d\Omega_2^2\bigr)$$
   on $r\in(0,\infty)$ is complete and possesses exactly one rotationally symmetric minimal surface (apparent horizon in time-symmetric initial data), at
   $$r_h=\bigl[C(2q-1)\bigr]^{1/q},\qquad
   \psi_h=\frac{2q}{2q-1},$$
   with areal radius
   $$R_h:=r_h\psi_h^2
   =\bigl[C(2q-1)\bigr]^{1/q}
     \left(\frac{2q}{2q-1}\right)^2 .
   \tag{1.2}$$
   The horizon area is $A_h=4\pi R_h^2$.
4. **Sharp ADM-mass threshold and compact-source no-go (Theorem 5.1 and Theorem 5.3).** For the above family,
   $$m_{\rm ADM}
   =-2\lim_{r\to\infty}r^2\psi_C'(r)
   =2Cq\lim_{r\to\infty}r^{1-q}
   =\begin{cases}
   0, & 0<s<1\quad(q>1),\\
   2C, & s=1\quad(q=1),\\
   +\infty, & 1<s<\tfrac32\quad(0<q<1).
   \end{cases}
   \tag{1.3}$$
   More generally, any compactly supported source in the linear fractional Poisson problem $A_s(\psi-1)=\sigma$ produces a far field
   $\psi-1=(Q/\kappa_s)r^{-q}+O(r^{-q-1})$ and therefore zero ADM mass for every $0<s<1$. Thus no localized fractional source can reproduce a nonzero Newtonian $1/r$ mass term; the threshold $s=1$ is sharp and the ADM mass is discontinuous there.
5. **Energy-condition and Penrose-bound failure (Theorem 6.1 and the bounds in §6.2).** For every $0<s<1$, the *ordinary* scalar curvature of $\gamma_C$ is strictly negative:
   $${}^{(3)}R[\gamma_C]
   =-\frac{8Cq(q-1)r^{-q-2}}{(1+Cr^{-q})^5}<0 .
   \tag{1.4}$$
   Hence the ordinary GR energy density is negative wherever the conformal metric is viewed as initial data for Einstein's equations. At the minimal sphere,
   $$m_{\rm ADM}=0<\sqrt{\frac{A_h}{16\pi}}=\frac{R_h}{2},
   \tag{1.5}$$
   so the Riemannian Penrose inequality and the corresponding Bekenstein--Hawking area/mass upper bound are violated. This does not disprove the classical theorems: rather, (1.4) shows that the fractional vacuum equation has traded positive mass for negative ordinary scalar curvature.
6. **Recovery of Schwarzschild at $s=1$.** At $s=1$, $q=1$, $C=m/2$, and
   $\psi=1+m/(2r)$; $\gamma_C$ is exactly the standard isotropic Schwarzschild time-symmetric slice, $R_h=2m$, $A_h=16\pi m^2$, and (1.5) is equality.

All signs, residues, roots, curvature signs, and limits are checked symbolically, and the fractional principal-value integral is checked numerically at 100-digit precision (`verify_fractional_lichnerowicz.py`, saved output in `verification_output.txt`).

---

## 2. Definitions, conventions, and the covariance obstruction

### 2.1 Fractional Laplacian

Let $\mathbb R^3$ carry the Euclidean metric $\delta_{ij}$ and $\Delta=\sum_{i=1}^3\partial_i^2$. For $0<s<1$ we use the normalization
$$
A_s f(x)=(-\Delta)^s f(x)
=c_{3,s}\,\mathrm{PV}\!\int_{\mathbb R^3}
\frac{f(x)-f(y)}{|x-y|^{3+2s}}\,dy ,
\tag{2.1}
$$
where
$$
c_{3,s}=\frac{2^{2s}s\,\Gamma\!\left(\frac{3+2s}{2}\right)}
{\pi^{3/2}\Gamma(1-s)}
=\frac{4^s\Gamma\!\left(\frac32+s\right)}
{\pi^{3/2}|\Gamma(-s)|}>0 .
\tag{2.2}
$$
Equivalently, in the Fourier convention
$\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx$,
$$
\widehat{A_s f}(\xi)=|\xi|^{2s}\widehat f(\xi),
\tag{2.3}
$$
and this formula extends $A_s$ to tempered distributions and to $s=1$, where $A_1=-\Delta$. We use the positive operator $A_s$ throughout. With the negative fractional Laplacian $\Delta_s:=-A_s$, formula (1.1) reads $\mathcal R_s=-8\psi^{-5}\Delta_s\psi$.

All dimensions below are stated with $c=1$; the Newton constant $G$ is kept only when it affects the interpretation of energy/entropy. Geometric units $G=1$ are used for ADM masses.

### 2.2 Conformal fractional curvature and time-symmetric constraint

For a positive scalar function $\psi$ on an open subset of $\mathbb R^3$, put
$$
\gamma=\psi^4\delta,\qquad \gamma_{ij}=\psi^4\delta_{ij},
\qquad \mathcal R_s[\psi]:=8\psi^{-5}A_s\psi .
\tag{2.4}
$$
At $s=1$,
$$
\mathcal R_1[\psi]=8\psi^{-5}(-\Delta\psi)
=-8\psi^{-5}\Delta\psi={}^{(3)}R[\gamma].
\tag{2.5}
$$
On a four-dimensional ADM initial data set with induced metric $\gamma_{ij}$ and extrinsic curvature $K_{ij}$, the Hamiltonian constraint in vacuum is
$${}^{(3)}R+K^2-K_{ij}K^{ij}=16\pi G\rho_{\rm mat}.$$
For a time-symmetric slice $K_{ij}=0$, it reduces to ${}^{(3)}R=16\pi G\rho$. Our fractional model is defined by replacing ${}^{(3)}R$ with $\mathcal R_s$:
$$
\mathcal R_s[\gamma]=16\pi G\rho_s\qquad (K_{ij}=0).
\tag{2.6}
$$
We analyze the vacuum equation $\mathcal R_s=0$ away from a defect/end, and separately linear compact-source solutions. Equation (2.6) is a prescribed nonlocal model in a fixed conformally flat chart; it is not asserted to be generally covariant.

### 2.3 Dimension and dilation obstruction

**Proposition 2.2.** *Let $\gamma=\psi^4\delta$ on $\mathbb R^3\setminus\{0\}$ and define $\mathcal R_s$ by (2.4). Under a constant coordinate dilation $x'=\lambda x$ ($\lambda>0$), set the transformed conformal factor so that the same physical metric is represented in the new coordinates:*
$$
\widetilde\psi(x'):=\lambda^{-1/2}\psi(x'/\lambda).
\tag{2.7}
$$
*Then at the corresponding point $x'=\lambda x$,*
$$
8\widetilde\psi(x')^{-5}(-\Delta_{x'})^s\widetilde\psi(x')
=\lambda^{\,2-2s}\,\mathcal R_s[\psi](x).
\tag{2.8}
$$
*Consequently, $\mathcal R_s$ transforms as a scalar field of dimension $L^{-2}$ under coordinate dilations if and only if $s=1$. For $s\ne1$, an explicit scale $\mu$ of dimension $L^{-1}$ must be introduced through $\mu^{2-2s}A_s$, so scale invariance is broken.*

**Proof.** From $x'=\lambda x$ one has $\partial/\partial x'=\lambda^{-1}\partial/\partial x$, hence
$\Delta_{x'}=\lambda^{-2}\Delta_x$ and
$(-\Delta_{x'})^s=\lambda^{-2s}(-\Delta_x)^s$.
Acting on $\widetilde\psi(x')=\lambda^{-1/2}\psi(x'/\lambda)$ gives
$$
(-\Delta_{x'})^s\widetilde\psi(x')
=\lambda^{-1/2-2s}(-\Delta_x)^s\psi(x'/\lambda).
$$
Moreover $\widetilde\psi^{-5}=\lambda^{5/2}\psi(x'/\lambda)^{-5}$. Multiplication yields (2.8). Setting the weight equal to $1$ for all $\lambda$ forces $2-2s=0$, i.e. $s=1$. ∎

**Remark 2.3.** At the level of dimensions, $A_s\psi$ has dimension $L^{-2s}$ while ${}^{(3)}R$ and $G\rho$ have dimension $L^{-2}$. Thus $s\ne1$ requires a dimensionful conversion factor already in vacuum/units; the dilation theorem makes this explicit. This is one of the central obstructions to promoting a fractional scalar curvature to a four-dimensional generally covariant field equation. It also means that comparing values at different $s$ while holding $C$ fixed is only a coordinate/scaling convention; the exact statements below keep $C$ as a parameter with dimension $[C]=L^q$.

---

## 3. Exact fractional-harmonic radial solutions

### 3.1 Fourier normalization and fundamental power

For $0<\alpha<3$, the Euclidean Fourier transform of the locally integrable homogeneous function $|x|^{-\alpha}$ is
$$
\mathcal F\bigl(|x|^{-\alpha}\bigr)(\xi)
=2^{3-\alpha}\pi^{3/2}
\frac{\Gamma\!\left(\frac{3-\alpha}{2}\right)}
     {\Gamma\!\left(\frac{\alpha}{2}\right)}
|\xi|^{\alpha-3}.
\tag{3.1}
$$
This is a standard distributional identity in $\mathbb R^3$.

**Lemma 3.1.** *Let $0<s<1$ and set $q=3-2s\in(1,3)$. Define*
$$
\kappa_s:=2^{2s}\pi^{3/2}\frac{\Gamma(s)}{\Gamma(q/2)}>0 .
\tag{3.2}
$$
*Then, as distributions on $\mathbb R^3$,*
$$
(-\Delta)^s |x|^{-q}=\kappa_s\delta_0.
\tag{3.3}
$$
*At $s=1$, $q=1$ and $\kappa_1=4\pi$, recovering $-\Delta(1/r)=4\pi\delta_0$.*

**Proof.** Apply (3.1) with $\alpha=q=3-2s$:
$$
\mathcal F\bigl(r^{-q}\bigr)(\xi)
=2^{2s}\pi^{3/2}\frac{\Gamma(s)}{\Gamma(q/2)}|\xi|^{-2s}
=\kappa_s|\xi|^{-2s}.
$$
Multiplying by the symbol $|\xi|^{2s}$ of $(-\Delta)^s$ gives the constant $\kappa_s$, which is the Fourier transform of $\kappa_s\delta_0$. This proves (3.3). At $s=1$, $\kappa_1=2^2\pi^{3/2}\Gamma(1)/\Gamma(1/2)=4\pi$. ∎

### 3.2 The radial family

**Proposition 3.2.** *For every $C>0$, the function*
$$
\psi_C(r)=1+C r^{-q},\qquad q=3-2s,\quad 0<s<1,
\tag{3.4}
$$
*is positive, smooth on $\mathbb R^3\setminus\{0\}$, and satisfies*
$$
A_s\psi_C=0\quad\text{in }\mathbb R^3\setminus\{0\},
\qquad\text{hence}\qquad
\mathcal R_s[\psi_C]=0\quad\text{on }\mathbb R^3\setminus\{0\}.
\tag{3.5}
$$
*Moreover, as a distribution on all of $\mathbb R^3$, $A_s\psi_C=C\kappa_s\delta_0$.*

**Proof.** $A_s(1)=0$, and Lemma 3.1 gives $A_s(Cr^{-q})=C\kappa_s\delta_0$. Away from $x=0$ the distribution is zero, so (3.5) follows from (2.4) and $\psi_C>0$. ∎

Numerically, the radial principal-value formula
$$
A_s f(x_0)=4\pi c_{3,s}\int_0^\infty
\bigl[f(r)-\langle f(x_0+\rho\omega)\rangle_{S^2}\bigr]
\rho^{-1-2s}\,d\rho
\tag{3.6}
$$
with the exact angular average
$$
\langle r^{-q}\rangle_\rho
=\frac{(r+\rho)^{2-q}-|r-\rho|^{2-q}}
       {2r\rho(2-q)}
\quad(q\ne2)
\tag{3.7}
$$
(and its logarithmic limit at $q=2$) evaluates to $0$ to between $1.0\times10^{-54}$ and $8.9\times10^{-28}$ for $s=0.25,0.50,0.60,0.75$ at $r=1$ in 100-digit arithmetic; see Section 8 of the verification output.

---

## 4. Complete geometry and the unique minimal sphere

Let
$$
M:=\mathbb R^3\setminus\{0\}\cong(0,\infty)\times S^2,\qquad
\gamma_C=\psi_C(r)^4\bigl(dr^2+r^2d\Omega_2^2\bigr),
\quad \psi_C=1+Cr^{-q}.
\tag{4.1}
$$
The areal radius is
$$
R(r):=r\psi_C(r)^2=r+2Cr^{1-q}+C^2r^{1-2q}.
\tag{4.2}
$$

### 4.1 Existence and uniqueness of the minimal sphere

**Theorem 4.1.** *Let $0<s<1$, $q=3-2s>1$, and $C>0$. Then:*

(i) *$R'(r)$ has a unique zero in $r>0$, at*
$$
x_h:=Cr_h^{-q}=\frac{1}{2q-1},
\qquad
r_h=\bigl[C(2q-1)\bigr]^{1/q}.
\tag{4.3}
$$
*There are no other rotational minimal spheres; $r=r_h$ is a strict radial minimum of the area $4\pi R(r)^2$ and hence a radially stable minimal sphere (marginally outer trapped surface in the time-symmetric slice).*

(ii) *The areal radius at the sphere is*
$$
R_h=r_h\psi_C(r_h)^2
=\bigl[C(2q-1)\bigr]^{1/q}
 \left(\frac{2q}{2q-1}\right)^2>0,
\tag{4.4}
$$
*and the area is $A_h=4\pi R_h^2$.*

(iii) *The metric $\gamma_C$ is complete: its proper radial distance to $r=\infty$ and to $r=0$ is infinite.*

**Proof.** Set $x=Cr^{-q}>0$. Differentiating (4.2),
$$
R'(r)=1+2(1-q)x+(1-2q)x^2
=(1+x)\bigl[1-(2q-1)x\bigr].
\tag{4.5}
$$
Since $1+x>0$ and $q>1$, the only positive root is
$x_h=(2q-1)^{-1}$. The negative root $x=-1$ is unattainable for $C>0$. Since $x$ decreases strictly as $r$ increases, $R'(r)<0$ for $0<r<r_h$ and $R'(r)>0$ for $r>r_h$. Thus $r_h$ is the unique minimum of $R$, and $A'(r)=8\pi R(r)R'(r)$ changes sign from negative to positive there.

For a rotational sphere $r=\mathrm{const}$ in a spherically symmetric metric, its mean curvature is proportional to $dR/d\ell$, where $d\ell=\psi^2 dr$ is proper radial length. Hence $dR/d\ell=0$ exactly when $R'(r)=0$. This proves (i). Formula (4.3) gives
$\psi_h=1+x_h=2q/(2q-1)$ and hence (4.4).

For completeness, the proper radial distance from a reference radius $r_0$ is
$$
L(r)=\int_r^{r_0}\psi_C(u)^2\,du
\quad\text{towards }r=0,
\tag{4.6}
$$
and $\int^{r}\psi_C(u)^2du\to+\infty$ as $r\to\infty$ and as $r\to0$ (the latter because $2q>1$ in the singular term $u^{-2q}$). Therefore both ends lie at infinite proper distance.

Finally, the radial area second derivative is positive:
$$
R''(r_h)=\frac{2q^2}{(2q-1)r_h}>0.
\tag{4.7}
$$
Indeed, writing $R'=(1+x)[1-(2q-1)x]$, one has
$\partial R'/\partial x|_{x_h}=-2q$ and $dx/dr|_{r_h}=-q x_h/r_h$,
so $R''=\partial_xR'\,dx/dr>0$. ∎

### 4.2 Asymptotic structure of the two ends

At $r\to\infty$, $x=Cr^{-q}\to0$ and
$$\psi_C=1+O(r^{-q}),\qquad q>1,$$
so $(\mathbb R^3\setminus\{0\},\gamma_C)$ is asymptotically Euclidean at this end, with no $O(r^{-1})$ term in the conformal factor. The minimal sphere bounds the region extending to this asymptotically flat end.

At $r\to0$, use proper coordinate $L$ from (4.6). Since
$$
\psi_C(r)^2=1+2Cr^{-q}+C^2r^{-2q},
$$
integration gives, for $q>1$,
$$
L(r)=\frac{C^2}{2q-1}r^{-(2q-1)}
     +\frac{2C}{q-1}r^{-(q-1)}+O(1)\longrightarrow+\infty .
\tag{4.8}
$$
On the other hand,
$$
R(r)=C^2r^{-(2q-1)}+2Cr^{-(q-1)}+r .
\tag{4.9}
$$
Therefore
$$
\lim_{r\to0}\frac{R(r)}{L(r)}=2q-1.
\tag{4.10}
$$
Thus the second end is asymptotic to a metric cone $dL^2+(2q-1)^2L^2d\Omega_2^2$ with cone-radius factor
$a:=2q-1>1$ whenever $0<s<1$. It is not asymptotically Euclidean. The corresponding Misner--Sharp mass behaves as
$$
\frac{R}{2}\left[1-\left(\frac{dR}{dL}\right)^2\right]
\sim \frac{a(1-a^2)}{2}\,L\longrightarrow-\infty
\qquad (L\to\infty),
\tag{4.11}
$$
so the conical end carries divergent negative mass. At $s=1$, $q=1$, and $a=1$; the second end becomes the second asymptotically flat end of the Schwarzschild slice (after Kelvin inversion). In terms of the full warped metric $dL^2+R(L)^2d\Omega_2^2$, $R/L\to a$ and the sectional curvatures tend to zero at both ends; the curvature scalar tends to its limits computed below.

The limit (4.10) is verified numerically for $q=2.5,2.0,1.5$ in Section 7 of the verification output.

---

## 5. ADM mass: sharp threshold and no-go for compact fractional sources

### 5.1 ADM mass of the exact family

For a conformally flat asymptotically Euclidean metric $\gamma=\psi^4\delta$ with
$\psi=1+O(r^{-1})$, the geometric ADM mass ($G=c=1$) is
$$
m_{\rm ADM}
=\frac{1}{16\pi}\lim_{r\to\infty}
\int_{S_r}\bigl(\partial^j h_{ij}-\partial_i h^j{}_j\bigr)n^i\,dS
=-2\lim_{r\to\infty}r^2\psi'(r),
\tag{5.1}
$$
where $h_{ij}=\gamma_{ij}-\delta_{ij}$. To verify the radial reduction, write $\psi=1+\phi$. To leading order $h_{ij}=4\phi\delta_{ij}+O(\phi^2)$. With indices raised by $\delta$, $h:=h^i{}_i=12\phi+O(\phi^2)$, $\partial^j h_{ij}=4\partial_i\phi+O(\phi\partial\phi)$, and therefore the flux density is
$(\partial^j h_{ij}-\partial_i h)n^i=-8\partial_r\phi+O(\phi\partial\phi)$. Integration over $S_r$ and division by $16\pi$ gives $m_{\rm ADM}=-2\lim_{r\to\infty}r^2\phi'(r)=-2\lim_{r\to\infty}r^2\psi'(r)$, which is $+2C$ for $\phi=C/r$ as required by the Schwarzschild normalization.

For $\psi_C=1+Cr^{-q}$,
$$
\psi_C'(r)=-Cq\,r^{-q-1},\qquad
m_{\rm ADM}=-2\lim_{r\to\infty}r^2(-Cq r^{-q-1})
=2Cq\lim_{r\to\infty}r^{1-q}.
\tag{5.2}
$$

**Theorem 5.1 (sharp $s=1$ mass threshold).** *For $0<s<1$, $q=3-2s>1$ and $C>0$, the first end $r\to\infty$ is asymptotically flat and has $m_{\rm ADM}=0$. At $s=1$, $q=1$, $m_{\rm ADM}=2C$. If one formally extends the radial power to $1<s<3/2$ ($0<q<1$), the expression diverges as $+2Cq\,r^{1-q}\to+\infty$ and the end does not have finite ADM mass.*

**Proof.** Immediate from (5.2) and the sign of $1-q$: for $q>1$ the power $r^{1-q}\to0$; for $q=1$ it is $2C$; for $0<q<1$ it diverges. ∎

**Corollary 5.2 (non-commuting limits).** *For fixed $C>0$ and every finite $r$, $\psi_C(r)\to1+C/r$ and $R_h(s,C)\to4C$ as $s\to1^{-}$. Nevertheless $m_{\rm ADM}(s)=0$ for every $s<1$, while $m_{\rm ADM}(1)=2C$. Thus*
$$
\begin{gathered}
\lim_{s\to1^-}m_{\rm ADM}(s)=0\ne2C=m_{\rm ADM}(1),\\
\lim_{r\to\infty}\lim_{s\to1^-}\bigl(-2r^2\psi_C'(r)\bigr)
=2C\ne0
=\lim_{s\to1^-}\lim_{r\to\infty}\bigl(-2r^2\psi_C'(r)\bigr).
\end{gathered}
\tag{5.3}
$$
Indeed, both iterated limits of $\psi_C$ itself equal $1$; the non-commutation is in the weighted ADM flux $-2r^2\psi_C'(r)=2Cq\,r^{1-q}$.
The $1/r$ Newtonian/ADM tail exists only exactly at $s=1$.

### 5.2 General compact-source no-go theorem

The zero ADM mass is not an artifact of the point-defect solution. It follows from the far-field behavior of the Riesz potential for every localized source.

**Theorem 5.3 (no localized fractional source produces finite nonzero ADM mass for $0<s<1$).** *Let $0<s<1$, $q=3-2s\in(1,3)$, and let $\sigma$ be compactly supported and integrable on $\mathbb R^3$ with total charge $Q=\int\sigma$. Suppose $u$ solves*
$$
(-\Delta)^s u=\sigma\quad\text{on }\mathbb R^3,
\qquad u(x)\to0\quad\text{as }|x|\to\infty
\tag{5.4}
$$
*in the standard decaying Green class. Then*
$$
u(x)=\frac{1}{\kappa_s}\int_{\mathbb R^3}
\frac{\sigma(y)}{|x-y|^{\,q}}\,dy,
\qquad
u(x)=\frac{Q}{\kappa_s r^q}+O(r^{-q-1}),
\quad
\partial_r u=-\frac{qQ}{\kappa_s}r^{-q-1}+O(r^{-q-2}),
\tag{5.5}
$$
*uniformly as $r\to\infty$. In particular, if $\psi=1+u$ is the conformal factor and $u=O(r^{-1})$ is required for finite ADM mass, then*
$$
m_{\rm ADM}
=-2\lim_{r\to\infty}r^2u'(r)
=\frac{2qQ}{\kappa_s}\lim_{r\to\infty}r^{1-q}
=0\qquad\text{for every }0<s<1.
\tag{5.6}
$$
*If $Q=0$, the leading term is absent and the decay is even faster, so again $m_{\rm ADM}=0$. For $1<s<3/2$ ($0<q<1$) and $Q\ne0$, the expression diverges; only at $s=1$ is the limit finite and nonzero, with $m_{\rm ADM}=Q/(2\pi)$.*

**Proof.** Equation (3.3) says that
$G_s(x)=\kappa_s^{-1}|x|^{-q}$ is the fundamental solution of $(-\Delta)^s$. Convolution gives (5.5); uniqueness in the class tending to zero at infinity follows from the maximum principle for $(-\Delta)^s$ on $\mathbb R^3$ (or Fourier inversion). For $|x|=r$ larger than the support radius and $y$ in the support,
$$
|x-y|^{-q}
=r^{-q}\left(1+O\!\left(\frac{|y|}{r}\right)\right)
=r^{-q}+O(r^{-q-1}),
$$
and differentiating under the integral gives the derivative estimate. Inserting into the ADM flux formula (5.1) gives (5.6). The $s=1$ constant follows from $\kappa_1=4\pi$ and $2\cdot1\cdot Q/(4\pi)=Q/(2\pi)$. ∎

**Corollary 5.4 (positive compact source still has zero mass).** *Under the hypotheses of Theorem 5.3, if in addition $\sigma$ is locally bounded (for example smooth on a neighbourhood of its support), and if $\sigma\ge0$ is not identically zero, then $u(x)>0$ is finite and continuous for all $x\in\mathbb R^3$, so $\psi=1+u>1$ is a globally positive continuous conformal factor (it is smooth whenever $\sigma$ is smooth, e.g.\ $\sigma\in C_c^\infty$). Nevertheless $m_{\rm ADM}=0$ for every $0<s<1$.*

**Proof.** The Green kernel $\kappa_s^{-1}|x-y|^{-q}$ is strictly positive for $x\ne y$, so $u(x)=\int G_s(x-y)\sigma(y)dy>0$ if $\sigma\ge0$ and nonzero; under the added local boundedness, the integral is finite at every point and continuous, giving the continuous conformal factor. The mass conclusion is already (5.6). Without local boundedness, one can have $u(x)=+\infty$ at an interior point: for $s=\frac12$ and $\sigma(y)=|y|^{-2}\mathbf 1_{\{|y|<1\}}\in L^1$, one gets $u(0)=+\infty$, while positivity in the extended sense and the zero-mass conclusion remain valid. ∎

**Remark 5.5 (application to the nonlinear Hamiltonian constraint).** In the fractional Hamiltonian constraint (2.6) at $K_{ij}=0$,
$$
8\psi^{-5}A_s\psi=16\pi G\rho_s
\quad\Longleftrightarrow\quad
A_s\psi=2\pi G\rho_s\psi^5.
$$
If $\rho_s$ is compactly supported and $\psi>0$ is bounded and smooth on its support, then $\sigma:=2\pi G\rho_s\psi^5$ is compactly supported and Theorem 5.3 applies to $u=\psi-1$. Thus every regular compactly supported energy density gives a far field $r^{-(3-2s)}$, zero ADM mass for $s<1$, and no $1/r$ Newtonian term. The only escape is to allow a non-decaying distributed source extending to infinity or to introduce an explicit scale/non-flat structure beyond the prescription (2.4). For a singular point defect, the explicit solution of Proposition 3.2 realizes the same tail at $Q=C\kappa_s$ and additionally gives a throat whenever $C>0$.

### 5.3 Dimensions of the parameter

Since $[r^{-q}]=L^{-q}$, one has $[C]=L^q$. At $s=1$, $q=1$, so $C$ has dimension of length (a mass in $G=c=1$). For $s\ne1$, $C$ is not a mass; the natural length scale of the family is $C^{1/q}$, and the throat radius scales with it. This is the concrete manifestation of Proposition 2.2: without a scale $\mu$ or a fixed unit, $C$ cannot be compared as a mass across different $s$.

---

## 6. Ordinary energy conditions, Penrose inequality, and entropy bound

The fractional equation $\mathcal R_s=0$ does not imply that the ordinary scalar curvature of the same Riemannian metric vanishes. For $\gamma_C$ we can compute the standard GR curvature explicitly.

### 6.1 Negative ordinary scalar curvature

**Theorem 6.1.** *Let $0<s<1$, $q=3-2s>1$, and $\psi_C=1+Cr^{-q}$. The ordinary scalar curvature of $\gamma_C=\psi_C^4\delta$ on $M$ is*
$$
{}^{(3)}R[\gamma_C]
=-8\psi_C^{-5}\Delta\psi_C
=-\frac{8Cq(q-1)\,r^{4q-2}}{(C+r^q)^5}
=-\frac{8Cq(q-1)\,r^{-q-2}}{(1+Cr^{-q})^5}<0
\tag{6.1}
$$
*for all $r>0$. It tends to $0$ as $r\to\infty$ and as $r\to0$. Its integral over the outer region is finite, while its integral toward the second end diverges to $-\infty$: as $r\to0$, $R_{\rm ord}\sqrt{\gamma_C}\sim -32\pi C^2q(q-1)r^{-2q}$ and $\int_\varepsilon r^{-2q}dr$ diverges for $q>1$.*

**Proof.** For a radial function,
$\Delta\psi=\psi''+2r^{-1}\psi'$. Here
$$
\Delta\psi_C=Cq(q-1)r^{-q-2}.
\tag{6.2}
$$
Inserting into the conformal curvature formula
${}^{(3)}R=-8\psi^{-5}\Delta\psi$ gives (6.1). The numerator is positive because $q>1$ and $C>0$; the denominator is positive. At $r\to0$, $r^{4q-2}\to0$ since $4q-2>2>0$. At $r\to\infty$, the expression decays as $r^{-q-2}$. The volume element is $\sqrt{\gamma_C}=r^2\sin\theta\,\psi_C^6$; averaging over angles gives
$$
{}^{(3)}R\sqrt{\gamma_C}
=-8\psi_C\,\Delta\psi_C\,r^2\sin\theta
\sim -8C^2q(q-1)r^{-2q}\sin\theta ,
$$
whose angular integral is $-32\pi C^2q(q-1)r^{-2q}$, nonintegrable at $0$ for $2q>1$. ∎

In the time-symmetric ADM interpretation, the ordinary Einstein Hamiltonian constraint $K_{ij}=0$, ${}^{(3)}R=16\pi G\rho_{\rm ord}$ would require
$$
\rho_{\rm ord}
=\frac{{}^{(3)}R_{\gamma_C}}{16\pi G}
=-\frac{Cq(q-1)r^{-q-2}}{2\pi G(1+Cr^{-q})^5}<0
\tag{6.3}
$$
everywhere in the outer region. Thus the weak and dominant energy conditions (which require $\rho\ge0$ on a time-symmetric slice) fail; the standard nonnegative-scalar-curvature hypothesis of the positive mass and Penrose theorems also fails. We do not infer a separate null-energy statement without specifying a Lorentzian extension and stresses. The fractional source at the defect is formally positive (Proposition 3.2), but ordinary curvature sees a negative energy density because the nonlocal operator changes the decay exponent from $r^{-1}$ to $r^{-(3-2s)}$.

For $s=1$, $q=1$, (6.2) vanishes and the ordinary scalar curvature is zero on $M$, as required for the Schwarzschild slice.

### 6.2 Failure of the Riemannian Penrose inequality and entropy bound

Let $m_{\rm ADM}$ be the geometric ADM mass at the asymptotic end and $A_{\min}$ the area of the outermost minimal surface. The Riemannian Penrose inequality (Huisken--Ilmanen; Bray) states that if ${}^{(3)}R\ge0$ and the manifold is asymptotically flat with appropriate regularity, then
$$
m_{\rm ADM}\ge \sqrt{\frac{A_{\min}}{16\pi}}.
\tag{6.4}
$$
For a rotationally symmetric outermost minimal sphere of areal radius $R_h$, the right side is $R_h/2$. Applying (4.4) and (5.2):

- At $s=1$, $q=1$: $R_h=4C$ and $m_{\rm ADM}=2C=R_h/2$, so equality holds; this is the Schwarzschild slice.
- For $0<s<1$: $m_{\rm ADM}=0$ but $R_h>0$, so
  $$
  0<\frac{R_h}{2}
  =\frac12\bigl[C(2q-1)\bigr]^{1/q}
    \left(\frac{2q}{2q-1}\right)^2,
  \tag{6.5}
  $$
  and (6.4) is violated by the positive amount $R_h/2$.

This is not a counterexample to the Penrose theorem because its hypothesis ${}^{(3)}R\ge0$ is violated by (6.1). It is a no-go statement for the fractional model: **imposing the fractional vacuum equation and retaining an asymptotically flat finite-mass end is incompatible with the ordinary positive energy/positive mass hypotheses; the model pays for the nonlocal zero-mass tail with strictly negative ordinary scalar curvature.** The equality at $s=1$ shows that restoring ordinary scalar curvature restores the Penrose saturation for Schwarzschild.

Formally, if one uses the Bekenstein--Hawking entropy $S_{\rm BH}=A/(4G)$ (with $c=\hbar=k_B=1$) and the classical area--mass bound $A\le16\pi G^2M^2$, the $s<1$ solution has $A_h>0$ while the physical ADM mass is zero, so $S_{\rm BH}>0$ violates $S_{\rm BH}\le4\pi GM^2$. Again, this bound is not an independent thermodynamic derivation here; it records the inconsistency of the formal mass/area data. A genuine Hawking temperature cannot be assigned from a time-symmetric slice alone and is left as an open point (Section 9).

### 6.3 Numerical sample (illustrative normalization $C=1$)

The following table is a check of the exact formulas, not a comparison of physical masses across orders because $[C]=L^q$:

| $s$ | $q=3-2s$ | $\kappa_s$ | $r_h$ | $R_h$ | $A_h$ | $m_{\rm ADM}$ | ${}^{(3)}R_{\rm ord}(r_h)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.10 | 2.80 | 68.58335 | 1.72464 | 2.55599 | 82.09734 | 0 | $-1.10208$ |
| 0.25 | 2.50 | 31.49922 | 1.74110 | 2.72047 | 93.00320 | 0 | $-0.81071$ |
| 0.50 | 2.00 | 19.73921 | 1.73205 | 3.07920 | 119.14781 | 0 | $-0.42188$ |
| 0.75 | 1.50 | 15.74961 | 1.58740 | 3.57165 | 160.30543 | 0 | $-0.15678$ |
| 1.00 | 1.00 | 12.56637 | 1.00000 | 4.00000 | 201.06193 | $2C$ | $0$ |

For every $s<1$ in the table, $m_{\rm ADM}=0$ while $R_h/2>0$; the violation amount in the normalized units is $1.277996,1.360235,1.539601,1.785826$, respectively.

---

## 7. Recovery of Schwarzschild at $s=1$

At $s=1$, $q=1$, $\kappa_1=4\pi$, and
$$
\psi_C(r)=1+\frac{C}{r}.
\tag{7.1}
$$
Writing $C=m/2$, the spatial metric is
$$
\gamma=\left(1+\frac{m}{2r}\right)^4
\bigl(dr^2+r^2d\Omega_2^2\bigr),
\tag{7.2}
$$
the standard isotropic-coordinate Schwarzschild time-symmetric slice. The minimal sphere is at $r_h=m/2$, with areal radius $R_h=4C=2m$ and area $A_h=16\pi m^2$; the ADM mass is $m=2C$; the Penrose bound and Bekenstein--Hawking mass-area relation are saturated. Formula (6.1) gives ${}^{(3)}R=0$ for $r>0$, as expected for vacuum Schwarzschild initial data. Thus our fractional family is a one-parameter deformation that reduces exactly to Schwarzschild at the critical order $s=1$, while losing the finite nonzero ADM mass and positivity for every $s<1$.

---

## 8. Verification

The script `verify_fractional_lichnerowicz.py` performs:

1. symbolic differentiation/factorization of $R(r)$ and $R_h$, verification of $R'(r_h)=0$ and $R''(r_h)>0$;
2. symbolic computation of $\Delta\psi_C$, the ordinary scalar curvature, and the ADM flux;
3. symbolic check of the dilation weight $\lambda^{2-2s}$ and its equality to one at $s=1$;
4. symbolic check of $\kappa_s$ and the Fourier coefficient, including $\kappa_1=4\pi$;
5. 50-digit sample table for $s=0.1,0.25,0.5,0.75,1$;
6. direct checks of the sign of $R'$ around $r_h$ and of the ADM flux at $r=10^{30}$;
7. numerical integration of the second-end proper distance showing $R/L\to 2q-1$;
8. a 100-digit numerical principal-value evaluation of $A_s r^{-q}$ at $r=1$, yielding values between $1.0\times10^{-54}$ and $8.9\times10^{-28}$ for $s=0.25,0.5,0.6,0.75$;
9. computation of the Penrose deficit $R_h/2-m_{\rm ADM}$.

Run with
```text
python3 verify_fractional_lichnerowicz.py > verification_output.txt
```
The complete saved output is `verification_output.txt`. All symbolic assertions passed.

A note on the fractional principal-value sign: the code and this report use $A_s=(-\Delta)^s$ with positive Fourier symbol $|\xi|^{2s}$, so $A_1=-\Delta$ and $\mathcal R_s=+8\psi^{-5}A_s\psi$. If a notation $\Delta^s=-(-\Delta)^s$ is used instead, the same formula is $\mathcal R_s=-8\psi^{-5}\Delta^s\psi$.

---

## 9. Hypotheses, limitations, and open points

1. **Fixed conformally flat chart.** The operator $A_s$ in (1.1) is the Euclidean fractional Laplacian in isotropic coordinates. It is rotation/translation invariant in those coordinates, but Proposition 2.2 already shows that $s\ne1$ fails scalar behavior under a constant dilation. A genuinely geometric construction would require a fractional conformal Laplacian defined by scattering, heat-kernel, or Dirichlet-to-Neumann methods on the curved metric; its radial fundamental solutions and mass tail are not analyzed here. The current results therefore establish an obstruction for the simple fractional Lichnerowicz prescription, not for every conceivable covariant fractional operator.
2. **Time-symmetric initial data only.** We did not evolve these data under a Lorentzian fractional constraint or check preservation of the Hamiltonian/momentum constraint algebra. A nonlocal constraint can be expected to introduce additional propagation/ellipticity issues; the present work gives exact static geometric consequences and a no-go for the two-ended vacuum family.
3. **Singular defect versus regular source.** Proposition 3.2 uses a distributional point defect at $r=0$, interpreted geometrically as a second complete end. The compact-source theorem (Theorem 5.3) shows the zero ADM mass persists for smooth compactly supported sources, but we did not prove that every sufficiently strong regular source produces a minimal sphere; the explicit throat is obtained in the distributional limit.
4. **Higher orders and boundary conditions.** For $s>1$, $(-\Delta)^s$ is a higher-order nonlocal/hypoelliptic operator requiring additional conditions; the extension in (5.2) is only the formal Fourier continuation $q=3-2s$ and not a complete boundary-value problem. The interval $0<s<1$ is the principal range where the integral definition (2.1) and maximum principle are unambiguous.
5. **Thermodynamics.** No Hawking temperature or Lorentzian surface gravity was assigned. The entropy statement is only the formal area bound that follows if one insists on the standard Bekenstein--Hawking identification; a full thermodynamic analysis would require a regular Euclidean section and a field equation controlling the lapse.
6. **Literature priority.** These exact formulas are derived here for the specified model; no claim of priority in the fractional-gravity literature is made.

---

## 10. References and attribution

See `references.md` for the separation between standard classical/fractional-analysis ingredients and results derived in this report. The classical inputs used are the conformal scalar curvature formula, the ADM mass formula, the Riemannian Penrose inequality (Huisken--Ilmanen and Bray), and standard fractional-Laplacian Fourier/Riesz identities (Di Nezza--Palatucci--Valdinoci and classical potential theory). All formulas in Theorems 2.2--6.1 and Corollaries 5.2 are derived and checked here.
