# Regular thin-shell sources force a minimal sphere in the 0<s<1 fractional Lichnerowicz problem

**Member:** m5 (swarm `smy567602`)  
**Status:** self-contained proof, explicit constants, deterministic numerical checks.  
No literature-priority claim is made. This is a controlled initial-data model in the fixed conformally flat chart of the archived Part VI model, not a generally covariant replacement of Einstein gravity.

---

## 1. Result and its place in the prior work

The archived Part VI report (`smy3iinmw` m8) studied the fractional scalar-curvature prescription

$$
\gamma_{ij}=\psi^4\delta_{ij},\qquad
\mathcal R_s[\psi]:=8\psi^{-5}A_s\psi,\qquad A_s:=(-\Delta)^s,
\tag{1.1}
$$

in dimension three. For $0<s<1$ and $q:=3-2s\in(1,3)$ it proved that the distributional point defect

$$
\psi_C(r)=1+Cr^{-q}
\tag{1.2}
$$

produces a complete two-ended geometry with a minimal sphere, while every bounded compactly supported source has zero ADM mass. Its Section 9, item 3 explicitly left open the following question: *does a sufficiently strong regular (non-distributional) compact source produce a minimal sphere?* The point-defect throat (1.2) is singular at the origin, and the archived compact-source theorem was linear/far-field and did not establish an interior throat.

This report settles a sharp geometric subcase of that question. Choose

$$
\frac12<s<1,\qquad q=3-2s\in(1,2),\qquad p:=2-q=2s-1\in(0,1).
\tag{1.3}
$$

The main theorem gives an explicit family of bounded, compactly supported radial shell densities $g_\varepsilon$ (no Dirac mass, no distribution) for which the nonlinear fractional Lichnerowicz equation

$$
A_s\psi=g_\varepsilon\psi^5\quad\text{in }\mathcal S'(\mathbb R^3),
\qquad \psi>0,\qquad \psi(x)\to1\quad(|x|\to\infty)
\tag{1.4}
$$

has a $C^1$ solution that is uniformly close to $1$, and yet the areal radius

$$
\mathcal A(r):=r\,\psi(r)^2
\tag{1.5}
$$

strictly decreases across the outer edge of the shell. Since $\mathcal A'(r)\to1$ at infinity, a minimal sphere necessarily exists outside the source. Varying the geometric parameters of the shell makes both its total source strength and its peak density arbitrarily large while preserving the conclusion.

### Main theorem (explicit form)

Let $\frac12<s<1$, set $q=3-2s$, $p=2-q\in(0,1)$, and put

$$
\kappa_s:=2^{2s}\pi^{3/2}\frac{\Gamma(s)}{\Gamma(q/2)}>0,
\qquad
C_q:=\frac{4\pi\,3^{\,2-q}}{2-q}=\frac{4\pi\,3^p}{p}>0 .
\tag{1.6}
$$

Define

$$
D(q):=\frac{\pi q\,2^{-1-q/2}}{ \kappa_s\,p}
       \left[\left(\frac34\right)^p-\left(\frac12\right)^p\right]>0,
\qquad
B_0:=\frac1{100},\qquad \eta:=\frac1{10},
\tag{1.7}
$$

and

$$
K(q):=\frac{2B_0D(q)\kappa_s}{C_q}>0,
\qquad
\delta_*(q):=\frac12\min\left\{
\frac14,\left(\frac{10K(q)}{11}\right)^{1/(q-1)}
\right\}\in\left(0,\frac18\right].
\tag{1.8}
$$

Choose any $a>0$ and any $0<\delta\le\delta_*(q)$. Set

$$
\varepsilon:=\delta a,
\qquad
\mu:=\frac{B_0\kappa_s}{C_q\,a^{\,2-q}},
\tag{1.9}
$$

and define the regular shell density

$$
g(x):=\frac{\mu}{\varepsilon}\,
\mathbf 1_{\{\,a-\varepsilon<|x|<a\,\}}(x).
\tag{1.10}
$$

Then:

1. **Regular nonlinear solution.** Equation (1.4) has a unique solution with
   $\|\psi-1\|_{L^\infty(\mathbb R^3)}\le\eta$. It is radial, belongs to $C^1(\mathbb R^3)$, and satisfies
   $$
   1\le\psi(x)\le\frac{11}{10}\quad(x\in\mathbb R^3).
   \tag{1.11}
   $$
   Moreover $g\in L^\infty_c(\mathbb R^3)$; no distributional source occurs.

2. **Strict decrease of areal radius at the shell edge.** The radial derivative exists and
   $$
   \mathcal A'(a)
   =\psi(a)\bigl[\psi(a)+2a\,\psi'(a)\bigr]<0.
   \tag{1.12}
   $$

3. **Minimal sphere outside the source.** As $r\to\infty$,
   $$
   \psi(r)\to1,\qquad \psi'(r)\to0,\qquad \mathcal A'(r)\to1.
   \tag{1.13}
   $$
   Hence $\mathcal A$ has a local minimum at some $r_h>a$; equivalently, $r=r_h$ is a rotational minimal sphere of $\gamma=\psi^4\delta$, lying strictly outside the support of the source. Its area is $4\pi\mathcal A(r_h)^2$.

4. **Arbitrarily strong regular sources.** The total source strength is
   $$
   Q(a,\delta):=\int_{\mathbb R^3}g(x)\,dx
   =\frac{4\pi B_0\kappa_s}{C_q}
     \left(1-\delta+\frac{\delta^2}{3}\right)a^q,
   \tag{1.14}
   $$
   and the peak density is
   $$
   \|g\|_\infty
   =\frac{B_0\kappa_s}{C_q\,\delta}\,a^{q-3}.
   \tag{1.15}
   $$
   Taking $a\to\infty$ and, for example, $\delta=a^{-3}$ (which is allowed for all sufficiently large $a$ because $\delta_*(q)>0$ is fixed), both $Q(a,\delta)\to\infty$ and $\|g\|_\infty\to\infty$. The effective source
   $Q_{\rm eff}:=\int g\psi^5$ also tends to infinity because $1\le\psi^5\le(11/10)^5$.

The proof occupies Sections 2--6. The constants in (1.6)--(1.8) are not optimized; they are chosen so every inequality is elementary and explicit.

---

## 2. The fractional Green kernel and nonlinear existence

### 2.1 Fractional Laplacian and its Green kernel

Let $\widehat f(\xi)=\int_{\mathbb R^3}e^{-ix\cdot\xi}f(x)\,dx$. The positive fractional Laplacian is

$$
A_s=(-\Delta)^s,\qquad \widehat{A_sf}(\xi)=|\xi|^{2s}\widehat f(\xi),
\tag{2.1}
$$

first on $\mathcal S(\mathbb R^3)$ and then by duality on $\mathcal S'(\mathbb R^3)$. For $0<s<1$ this is the same normalization as the integral principal-value operator used in Part VI.

For $0<q<3$, the standard homogeneous Fourier identity is

$$
\mathcal F\bigl(|x|^{-q}\bigr)(\xi)
=2^{3-q}\pi^{3/2}
 \frac{\Gamma\!\left(\frac{3-q}{2}\right)}{\Gamma(q/2)}
 |\xi|^{q-3}\qquad(\xi\ne0),
\tag{2.2}
$$

interpreted as a locally integrable tempered distribution. With $q=3-2s$,

$$
\widehat{|x|^{-q}}(\xi)=\kappa_s|\xi|^{-2s},
\qquad
\kappa_s=2^{2s}\pi^{3/2}\frac{\Gamma(s)}{\Gamma(q/2)}>0.
\tag{2.3}
$$

Multiplying by $|\xi|^{2s}$ gives

$$
A_s|x|^{-q}=\kappa_s\delta_0\quad\text{in }\mathcal S'(\mathbb R^3).
\tag{2.4}
$$

Consequently

$$
G_s(x):=\frac1{\kappa_s}|x|^{-q},
\qquad A_sG_s=\delta_0
\tag{2.5}
$$

is the fundamental solution, and for every bounded compactly supported $\sigma$ the potential

$$
K_s\sigma(x):=G_s*\sigma(x)
=\frac1{\kappa_s}\int_{\mathbb R^3}|x-y|^{-q}\sigma(y)\,dy
\tag{2.6}
$$

satisfies $A_s(K_s\sigma)=\sigma$ in $\mathcal S'(\mathbb R^3)$.

Two regularity facts will be used repeatedly.

**Lemma 2.1 (regularity and decay).** Let $q\in(1,2)$ and $\sigma\in L^\infty_c(\mathbb R^3)$.

(a) $K_s\sigma\in C^1(\mathbb R^3)\cap C_0(\mathbb R^3)$, with

$$
\nabla K_s\sigma(x)
=-\frac{q}{\kappa_s}\int_{\mathbb R^3}
 \frac{(x-y)\,\sigma(y)}{|x-y|^{q+2}}\,dy.
\tag{2.7}
$$

(b) If $\operatorname{supp}\sigma\subset B(0,a)$, then for $|x|=r\ge2a$,

$$
|K_s\sigma(x)|\le\frac{2^q}{\kappa_s r^q}\|\sigma\|_1,
\qquad
|\partial_r K_s\sigma(x)|
\le\frac{q\,2^{q+1}}{\kappa_s r^{q+1}}\|\sigma\|_1.
\tag{2.8}
$$

**Proof.** Since $q\in(1,2)$, the gradient integrand has modulus comparable to $|x-y|^{-q-1}$. In three dimensions its local radial majorant is $r^2r^{-q-1}=r^{1-q}$, and
$\int_0^\rho r^{1-q}\,dr=\rho^{2-q}/(2-q)<\infty$.
Because $\sigma$ is bounded and compactly supported, dominated convergence justifies differentiation under the integral and continuity of (2.7); the value kernel itself has the even weaker local majorant $r^{2-q}$. At infinity, for $|x|\ge2a$ and $y\in B(0,a)$, $|x-y|\ge r-a\ge r/2$, proving (2.8). This also gives $K_s\sigma(x)\to0$. $\square$

### 2.2 A uniform shell-potential estimate

We need an $a,\varepsilon$-uniform bound for the Riesz potential of a thin spherical shell.

**Lemma 2.2 (shell-potential bound).** Let $q\in(1,2)$, $p=2-q$, $a>0$, and $0<\varepsilon\le a/4$. Then

$$
\sup_{x\in\mathbb R^3}
\int_{a-\varepsilon<|y|<a}|x-y|^{-q}\,dy
\le C_q\,\varepsilon\,a^{\,2-q},
\qquad
C_q=\frac{4\pi\,3^{\,2-q}}{2-q}.
\tag{2.9}
$$

**Proof.** For $r=|x|>0$ and $\rho>0$, averaging over the sphere gives

$$
J(r,\rho):=\int_{S^2}|r e-\rho\omega|^{-q}\,d\Omega_\omega .
\tag{2.10}
$$

Writing $z=1-\cos\theta\in[0,2]$, $d\Omega=2\pi dz$, and using $p=2-q\in(0,1)$,

$$
J(r,\rho)
=\frac{2\pi}{p\,r\rho}
 \left[(r+\rho)^p-|r-\rho|^p\right].
\tag{2.11}
$$

Indeed,
$|re-\rho\omega|^2=(r-\rho)^2+2r\rho z$ and
$\int_0^2(A+bz)^{-q/2}dz$
$=[(A+2b)^{p/2}-A^{p/2}]/[(p/2)b]$. Hence

$$
I_\varepsilon(x):=\int_{a-\varepsilon<|y|<a}|x-y|^{-q}\,dy
=\int_{a-\varepsilon}^a\rho^2 J(r,\rho)\,d\rho
=\frac{2\pi}{p r}\int_{a-\varepsilon}^a
 \rho\left[(r+\rho)^p-|r-\rho|^p\right]d\rho .
\tag{2.12}
$$

The bracket is nonnegative. We consider three ranges.

*Range 1: $r\le a/2$.* Then $\rho-r\ge\rho/2$. As a function of $r$,
$$
\frac{d}{dr}\bigl[(\rho+r)^p-(\rho-r)^p\bigr]
=p\bigl[(\rho+r)^{p-1}+(\rho-r)^{p-1}\bigr]
\le 2p(\rho/2)^{p-1}=p\,2^{q}\rho^{1-q}.
$$
Since the bracket vanishes at $r=0$, it is at most $p2^{q}r\rho^{1-q}$. Inserting in (2.12),
$$
I_\varepsilon(x)
\le 2\pi 2^q\int_{a-\varepsilon}^a\rho^{2-q}\,d\rho
\le 2^{q+1}\pi\,\varepsilon a^{2-q}
\le C_q\,\varepsilon a^{2-q},
$$
where the last inequality uses $2^{q+1}\pi=2^{3-p}\pi\le8\pi\le 4\pi 3^p/p$ for $p\in(0,1)$: indeed $3^p\ge1+p\ln3>2p$ because $\ln3>1$ and $p\le1$ gives $1>p(2-\ln3)$.

*Range 2: $a/2<r\le2a$.* Drop the negative term in the bracket and use $r+\rho\le3a$, $r>a/2$:
$$
I_\varepsilon(x)
\le\frac{2\pi}{p r}\int_{a-\varepsilon}^a \rho(3a)^p\,d\rho
\le\frac{2\pi}{p(a/2)}\,a(3a)^p\,\varepsilon
=\frac{4\pi 3^p}{p}\,\varepsilon a^{2-q}
=C_q\,\varepsilon a^{2-q}.
$$

*Range 3: $r\ge2a$.* Now $r+\rho\le r+a\le3r/2$ and $p-1<0$, so
$r^{p-1}\le(2a)^{p-1}$. Thus
$$
I_\varepsilon(x)
\le\frac{2\pi}{p r}\int_{a-\varepsilon}^a\rho(r+\rho)^p\,d\rho
\le\frac{2\pi}{p r}\,a\,\varepsilon\left(\frac{3r}{2}\right)^p
\le \frac{\pi 3^p}{p}\,\varepsilon a^p
=\frac14 C_q\,\varepsilon a^{2-q}.
$$

The same domination was already checked by $3^p\ge1+p\ln3>2p$; hence the stated $C_q$ covers all three ranges. At $r=0$ the direct value is
$4\pi\int_{a-\varepsilon}^a\rho^{2-q}d\rho\le4\pi\varepsilon a^{2-q}\le C_q\varepsilon a^{2-q}$. $\square$

### 2.3 Small-source existence by Banach contraction

For the shell density (1.10), Lemma 2.2 yields

$$
\|K_sg\|_\infty
\le\frac{\mu}{\varepsilon\kappa_s}\,C_q\,\varepsilon a^{2-q}
=\frac{\mu C_q a^{2-q}}{\kappa_s}
=B_0=\frac1{100}.
\tag{2.13}
$$

Let $\eta=1/10$ and define the closed ball

$$
X_\eta:=\left\{u\in C_0(\mathbb R^3):\|u\|_\infty\le\eta\right\}.
\tag{2.14}
$$

Consider the map

$$
T(u):=K_s\bigl(g(1+u)^5\bigr).
\tag{2.15}
$$

Because $g\in L^\infty_c$ and $|1+u|\le1+\eta=1.1$, $T$ maps $X_\eta$ into $C_0(\mathbb R^3)$. For $u\in X_\eta$,
$$
\|T(u)\|_\infty
\le(1+\eta)^5\|K_sg\|_\infty
\le B_0(1.1)^5
=0.0161051\le\eta.
\tag{2.16}
$$
For $u,v\in X_\eta$, since $1+u,1+v\in[0.9,1.1]$,
$$
|(1+u)^5-(1+v)^5|
\le5(1+\eta)^4|u-v|.
\tag{2.17}
$$
Therefore
$$
\|T(u)-T(v)\|_\infty
\le B_0\,5(1.1)^4\|u-v\|_\infty
\le 0.073205\,\|u-v\|_\infty .
\tag{2.18}
$$

Since $0.073205<1$, $T$ is a contraction of $X_\eta$ into itself. By the Banach fixed-point theorem there is a unique $u\in X_\eta$ with $T(u)=u$. Put $\psi:=1+u$. Then $\psi\to1$ at infinity, and by Lemma 2.1(b), $A_s\psi=A_s u=g\psi^5$ in $\mathcal S'(\mathbb R^3)$.

Moreover $1+u\in[0.9,1.1]$ is positive on its support, so $Tu\ge0$ pointwise; hence $u=Tu\ge0$ and $1\le\psi\le1.1$. Since $g$ is radial, rotations map the unique fixed point in $X_\eta$ to itself, so $\psi$ is radial. Finally, $\sigma:=g\psi^5\in L^\infty_c$, and Lemma 2.1(a) gives $\psi\in C^1(\mathbb R^3)$. This proves Theorem, part 1.

---

## 3. Boundary-layer derivative at the outer shell edge

The key mechanism is that a very thin shell can have a bounded potential (Lemma 2.2) and at the same time an arbitrarily steep outward derivative at its outer edge. This is possible because $q\in(1,2)$ makes the derivative kernel $|x-y|^{-q-2}$ locally integrable in three dimensions: with surface density $\mu$ and volume density $\mu/\varepsilon$, the boundary derivative grows like $\mu\,\varepsilon^{1-q}$ even though the potential itself stays bounded by $C_q\mu a^{2-q}/\kappa_s$.

Let $g$ be the shell density (1.10), and let $v:=K_sg$. Fix the point $x_a:=a e$, $|e|=1$, on the outer sphere. The radial derivative of $v$ there is, by (2.7),

$$
v'(a)=e\cdot\nabla v(a)
=-\frac{q}{\kappa_s}\int_{\mathbb R^3}
\frac{a-e\cdot y}{|a e-y|^{q+2}}\,g(y)\,dy.
\tag{3.1}
$$

For every $y$ in the closed ball $|y|\le a$, one has $e\cdot y\le|y|\le a$, so the integrand is nonnegative in magnitude and $v'(a)\le0$.

To bound it below in absolute value, parametrize a subset of the shell by

$$
y=(a-t)e+z,\qquad z\perp e,\quad |z|=s,
\qquad \frac{\varepsilon}{2}\le t\le\frac{3\varepsilon}{4},
\quad 0\le s\le t.
\tag{3.2}
$$

We verify that this set lies inside the shell. Since $0<\varepsilon\le a/4$,
$$
|y|^2=a^2-2at+t^2+s^2.
$$
For the upper bound, $t^2+s^2\le2t^2<2at$ because $t\le3\varepsilon/4\le3a/16<a$. Thus $|y|<a$.
For the lower bound, since $s^2+t^2\ge0$ and $t\le3\varepsilon/4$,
$$
|y|^2-(a-\varepsilon)^2
=2a(\varepsilon-t)-\varepsilon^2+t^2+s^2
\ge\frac{a\varepsilon}{2}-\varepsilon^2>0,
$$
because $\varepsilon\le a/4$. Hence $a-\varepsilon<|y|<a$.

On this subset, $a-e\cdot y=t$ and $|ae-y|=(t^2+s^2)^{1/2}$, while the cylindrical volume element is $dy=2\pi s\,ds\,dt$. Therefore

$$
|v'(a)|
\ge \frac{q\mu}{\varepsilon\kappa_s}
\int_{\varepsilon/2}^{3\varepsilon/4}\int_0^t
\frac{t}{(t^2+s^2)^{(q+2)/2}}\,2\pi s\,ds\,dt.
\tag{3.3}
$$

For $0\le s\le t$, $t^2+s^2\le2t^2$, so
$$
(t^2+s^2)^{-(q+2)/2}\ge 2^{-(q+2)/2}t^{-(q+2)}.
$$
The $s$-integral gives $t^2/2$, and hence the double integral is at least

$$
\pi\,2^{-(q+2)/2}
\int_{\varepsilon/2}^{3\varepsilon/4}t^{\,1-q}\,dt
=\frac{\pi\,2^{-1-q/2}}{p}\,
\varepsilon^p\left[\left(\frac34\right)^p-\left(\frac12\right)^p\right],
\qquad p=2-q.
\tag{3.4}
$$

Multiplying by $q\mu/(\varepsilon\kappa_s)$ and using $p-1=1-q$, we obtain

$$
v'(a)\le -D(q)\,\mu\,\varepsilon^{1-q},
\tag{3.5}
$$

where $D(q)$ is exactly (1.7).

Now compare the nonlinear potential $\psi-1=K_s(g\psi^5)$ with $v=K_sg$. Since $\psi\ge1$ everywhere and the derivative kernel in (3.1) is nonpositive at $x_a$ for every $y$ in the support, the nonlinear extra mass only makes the derivative more negative:

$$
\psi'(a)
=-\frac{q}{\kappa_s}\int_{|y|<a}
\frac{a-e\cdot y}{|ae-y|^{q+2}}\,g(y)\psi(y)^5\,dy
\le v'(a)
\le -D(q)\,\mu\,\varepsilon^{1-q}.
\tag{3.6}
$$

This is the central estimate.

---

## 4. Existence of a minimal sphere outside the source

For a radial metric

$$
\gamma=\psi(r)^4\bigl(dr^2+r^2d\Omega_2^2\bigr)
=d\ell^2+\mathcal A(r)^2d\Omega_2^2,
\qquad d\ell=\psi(r)^2dr,\quad \mathcal A(r)=r\psi(r)^2,
\tag{4.1}
$$

a rotational sphere $r=\mathrm{const}$ has mean curvature equal to

$$
H(r)=\frac{2}{\mathcal A}\frac{d\mathcal A}{d\ell}
=\frac{2}{\mathcal A}\frac{\mathcal A'(r)}{\psi(r)^2}.
\tag{4.2}
$$

Thus rotational minimal spheres are exactly zeros of $\mathcal A'(r)$. Here

$$
\mathcal A'(r)=\psi(r)\bigl[\psi(r)+2r\psi'(r)\bigr].
\tag{4.3}
$$

At $r=a$, using $\psi(a)\le11/10$ and (3.6),

$$
\psi(a)+2a\,\psi'(a)
\le\frac{11}{10}-2a\,D(q)\,\mu\,\varepsilon^{1-q}.
\tag{4.4}
$$

It remains to evaluate the second term. Recall $\mu=B_0\kappa_s/(C_q a^{2-q})$ and $\varepsilon=\delta a$. Then

$$
2a\,D(q)\,\mu\,\varepsilon^{1-q}
=2D(q)\,\frac{B_0\kappa_s}{C_q}
 \,a^{1+(q-2)+(1-q)}\,\delta^{1-q}
=K(q)\,\delta^{-(q-1)}.
\tag{4.5}
$$

By the definition (1.8) of $\delta_*(q)$, every $0<\delta\le\delta_*(q)$ satisfies
$\delta^{-(q-1)}>10K(q)^{-1}/11$, i.e.

$$
K(q)\,\delta^{-(q-1)}>\frac{11}{10}.
\tag{4.6}
$$

Indeed, at $\delta=\delta_*(q)\le\frac12(10K/11)^{1/(q-1)}$ one has
$\delta^{q-1}<\frac{10K}{11}$, and smaller $\delta$ only increases $\delta^{-(q-1)}$. Inserting (4.6) into (4.4) gives

$$
\psi(a)+2a\,\psi'(a)<0,
\qquad\text{hence}\qquad
\mathcal A'(a)<0.
\tag{4.7}
$$

At infinity, by Lemma 2.1(b) with $\sigma=g\psi^5$ compactly supported in $B(0,a)$, for $r\ge2a$,

$$
\psi(r)=1+O(r^{-q}),\qquad
\psi'(r)=O(r^{-q-1}),
\tag{4.8}
$$

so

$$
\mathcal A'(r)
=\psi(r)^2+2r\psi(r)\psi'(r)
=1+O(r^{-q})\longrightarrow1>0.
\tag{4.9}
$$

The function $\mathcal A'$ is continuous on $(0,\infty)$ because $\psi\in C^1$. Since $\mathcal A'(a)<0$ and $\mathcal A'(r)>0$ for all sufficiently large $r$, the connected component of $\{r>a:\mathcal A'(r)<0\}$ containing a right-neighbourhood of $a$ is a bounded open interval $(c,d)$ with $d>a$. Continuity gives $\mathcal A'(d)=0$, while $\mathcal A'(r)<0$ just to the left of $d$ and $\mathcal A'(r)\ge0$ just to the right. Thus $r=r_h:=d>a$ is a strict local minimum point of $\mathcal A$ and hence a rotational minimal sphere outside the source. Its area is $4\pi\mathcal A(r_h)^2$. This proves parts 2 and 3 of the theorem.

**Remark 4.1 (inner maximum).** Since $\psi$ is radial and $C^1$, $\psi'(0)=0$ and $\mathcal A'(0)=\psi(0)^2>0$. Together with $\mathcal A'(a)<0$, the intermediate value theorem also gives a sphere of local maximum areal radius in $(0,a)$. The area profile therefore has the expected regular-center–maximum–throat shape, with the minimal sphere lying outside the shell, in contrast to the singular two-ended geometry (1.2).

---

## 5. Strength of the regular source

The shell volume is

$$
\int_{a-\varepsilon<|x|<a}dx
=\frac{4\pi}{3}\bigl[a^3-(a-\varepsilon)^3\bigr]
=4\pi(a^2\varepsilon-a\varepsilon^2+\varepsilon^3/3).
\tag{5.1}
$$

Since $g=\mu/\varepsilon$ on the shell,

$$
Q(a,\delta)=\int g\,dx
=4\pi\mu\left(a^2-a\varepsilon+\frac{\varepsilon^2}{3}\right).
\tag{5.2}
$$

Using $\mu=B_0\kappa_s/(C_q a^{2-q})=B_0\kappa_s a^{q-2}/C_q$ and $\varepsilon=\delta a$,

$$
Q(a,\delta)
=\frac{4\pi B_0\kappa_s}{C_q}
 \left(1-\delta+\frac{\delta^2}{3}\right)a^q,
\tag{5.3}
$$

which is (1.14). Also

$$
\|g\|_\infty=\frac{\mu}{\varepsilon}
=\frac{B_0\kappa_s}{C_q\,\delta}\,a^{q-3}.
\tag{5.4}
$$

For fixed $q\in(1,2)$, $\delta_*(q)>0$. Choose $a$ large enough that $a^{-3}\le\delta_*(q)$ and set $\delta:=a^{-3}$. Then $\varepsilon=\delta a=a^{-2}$, and

$$
Q(a,a^{-3})
=\frac{4\pi B_0\kappa_s}{C_q}
 \left(1-a^{-3}+\frac{a^{-6}}{3}\right)a^q\longrightarrow+\infty,
\tag{5.5}
$$

while

$$
\|g\|_\infty
=\frac{B_0\kappa_s}{C_q}\,a^{q}.
\tag{5.6}
$$

Both diverge because $q>1$. Since $1\le\psi^5\le(11/10)^5$, the effective charge
$Q_{\rm eff}=\int g\psi^5$ satisfies $Q\le Q_{\rm eff}\le(11/10)^5Q$ and also diverges. Thus these are arbitrarily strong regular sources both in total charge and in peak density, yet the throat conclusion is unaffected because the dimensionless smallness parameter is always $\|K_sg\|_\infty\le B_0$.

If desired, one can also make the peak density diverge at fixed shell radius $a$ by sending $\mu\to0$ and choosing $\varepsilon$ still smaller; the large-$a$ choice above already makes both strength measures diverge simultaneously.

---

## 6. Verification, scope, and limitations

### 6.1 Deterministic checks

The script `verify.py` performs the following independent checks:

1. For several $q\in(1,2)$, verifies $s=(3-q)/2\in(1/2,1)$, $\kappa_s>0$, $C_q>0$, $D(q)>0$, $K(q)>0$, $0<\delta_*(q)\le1/8$, and the strict throat inequality $K(q)\delta_*(q)^{-(q-1)}>11/10$.
2. Checks the fixed-point constants $B_0(1+\eta)^5\le\eta$ and $5B_0(1+\eta)^4<1$.
3. Numerically evaluates the angular integral (2.11) and the shell integral (2.12) over multiple radii, confirming the uniform bound (2.9).
4. Numerically evaluates the exact linear shell derivative $v'(a)$ and confirms the analytic lower bound (3.5), as well as the resulting negative sign of $\psi(a)+2a\psi'(a)$ under the theorem hypotheses.
5. Symbolically checks the total charge formula (5.3) and the large-$a$ divergence formulas (5.5)--(5.6).

The saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`.

### 6.2 Scope and limitations

- **Range of $s$.** The proof covers $\frac12<s<1$, equivalently $1<q<2$. At $s=\frac12$ ($q=2$), the surface-shell potential acquires a logarithmic divergence and the derivative estimates change. For $0<s\le\frac12$ ($2\le q<3$), a thin surface layer cannot keep the potential uniformly bounded; a different construction or a different limiting argument is needed. No claim is made there.
- **Thin, specially tailored regular source.** The theorem proves existence of a regular compactly supported source that produces a minimal sphere. It does not prove that every source with large total charge does so, nor does it establish a sharp minimal-charge threshold for a prescribed compact density. The fixed-point condition is sufficient, not necessary.
- **Fixed conformally flat chart.** As in archived Part VI, $A_s$ is the Euclidean Riesz fractional Laplacian in isotropic coordinates. The dilation obstruction of archived Proposition 2.2 remains; this is not a covariant fractional Yamabe construction.
- **Weak regularity at the shell edge.** The source is bounded and compactly supported but has jump discontinuities at the two shell boundaries. It is regular in the sense relevant to the open point: it is an $L^\infty$ density, not a Dirac distribution or derivative of one. Elliptic regularization gives $\psi\in C^1$; higher derivatives need not be continuous at the edges. Smooth radial approximations to the shell preserve the conclusion by a routine limiting or mollification argument, at the cost of replacing the exact constants by non-explicit ones; the sharp explicit constants above are stated for the piecewise-constant shell.
- **Only existence of a minimal sphere.** We prove at least one minimal sphere outside the source, and that its areal radius is a local minimum. We do not prove uniqueness of the outermost minimal sphere, stability beyond rotational variations, or any global mass/penrose inequality statement; the archived zero-ADM-mass theorem remains in force for this regular source.
- **Thermodynamics.** No Hawking temperature, surface gravity, or Lorentzian evolution is assigned. The result concerns time-symmetric Riemannian initial-data geometry only.
- **Literature priority.** The thin-shell function-theoretic estimates are proved directly here; no priority in the fractional-gravity or fractional-Yamabe literature is claimed.

---

## 7. Summary

For every $\frac12<s<1$, a regular thin spherical shell density $g\in L^\infty_c(\mathbb R^3)$ can be chosen so that the nonlinear fractional Lichnerowicz equation
$(-\Delta)^s\psi=g\psi^5$, $\psi\to1$, has a positive radial $C^1$ solution uniformly within $1/10$ of $1$, while the areal radius $r\psi(r)^2$ has negative derivative at the outer shell edge and tends to $r$ at infinity. Hence a rotational minimal sphere exists strictly outside the support of the source. Both the total source charge and the peak density can be made arbitrarily large. This realizes, with an explicit regular source, the throat mechanism that archived Part VI previously exhibited only in the singular point-defect limit.
