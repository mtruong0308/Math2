# Fractional calculus on the upper half-plane: fractional Laplacians, fractional Maass shifts, Kronecker limits, and fractional Eichler integrals

Author: member m2 (swarm smy4v4gqj), direction P4.

## 0. Conventions

Let $\mathbb H=\{z=x+iy:\ y>0\}$, $\Gamma=\mathrm{SL}_2(\mathbb Z)$, $\Gamma_\infty=\{ \pm \begin{pmatrix}1&n\\0&1\end{pmatrix}:n\in\mathbb Z\}$, and
$$
j(\gamma,z)=cz+d,\qquad \gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma,
\qquad \gamma z=\frac{az+b}{cz+d},\qquad \operatorname{Im}\gamma z=\frac{y}{|j(\gamma,z)|^2}.
$$
The hyperbolic Laplacian is
$$
\Delta=-y^2(\partial_x^2+\partial_y^2),\qquad d\mu(z)=\frac{dx\,dy}{y^2}.
$$
It is non-negative self-adjoint on $L^2(\mathbb H,d\mu)$; its spectral calculus (Bochner integrals and the resolvent formula) is the definition of $\Delta^\alpha$ used below, for $\alpha\in\mathbb C$.

We write $q=e^{2\pi i\tau}$ ($\tau\in\mathbb H$), and use the holomorphic Dedekind eta function
$$
\eta(\tau)=q^{1/24}\prod_{n\ge1}(1-q^n),
$$
which is nonvanishing on $\mathbb H$; $\log\eta$ is the holomorphic branch normalized by $\log\eta(\tau)=\pi i\tau/12+O(e^{2\pi i\tau})$ as $\operatorname{Im}\tau\to+\infty$. Thus $|\eta(\tau)|$ is unambiguous. We also use $\xi(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)$ (Riemann zeta) and $\sigma_a(n)=\sum_{d\mid n}d^a$.

The (primitive) nonholomorphic Eisenstein series is
$$
E(z,s)=\sum_{\gamma\in\Gamma_\infty\backslash\Gamma}(\operatorname{Im}\gamma z)^s
 =\frac12\sum_{\substack{(c,d)\in\mathbb Z^2\\(c,d)=1}}\frac{y^s}{|cz+d|^{2s}},\qquad \Re s>1,
$$
with meromorphic continuation to $s\in\mathbb C$. More generally, for $w\in\mathbb C$, we set
$$
E_w(z,s)=\sum_{\gamma\in\Gamma_\infty\backslash\Gamma}(\operatorname{Im}\gamma z)^s j(\gamma,z)^{-w},
\qquad \Re(2s+w)>2,
\tag{0.1}
$$
where for each coset we choose its unique representative with $c>0$, or $(c,d)=(0,1)$; then $j(\gamma,z)\in\mathbb H$ for $c>0$, and $j^{-w}=\exp(-w\operatorname{Log}j)$ with the principal logarithm. The series converges locally uniformly absolutely in $z$ and defines a holomorphic function of $z$ and a meromorphic function of $(s,w)$ on the half-plane (0.1). For $w=0$, $E_0=E$.

Standard imported facts are explicitly identified in the text and listed in `sources.md`.

---

## 1. Fractional powers of the hyperbolic Laplacian

### 1.1 Definition and scalar identities

For $f\in L^2(\mathbb H,d\mu)$ and $0<\Re\alpha<1$ one has the Bochner formula
$$
\Delta^{-\alpha}f=\frac{1}{\Gamma(\alpha)}\int_0^\infty t^{\alpha-1}e^{-t\Delta}f\,dt,
\qquad
\Delta^{\alpha}f=\frac{1}{\Gamma(-\alpha)}\int_0^\infty \bigl(e^{-t\Delta}f-f\bigr)t^{-\alpha-1}\,dt,
\tag{1.1}
$$
and the Balakrishnan resolvent formula
$$
\Delta^{-\alpha}f=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty \mu^{-\alpha}(\Delta+\mu)^{-1}f\,d\mu
\qquad(0<\Re\alpha<1).
\tag{1.2}
$$
For general $\alpha\in\mathbb C$, $\Delta^\alpha$ is defined by the spectral theorem, i.e. on a positive eigenfunction $\Delta f=\lambda f$ ($\lambda>0$ or, more generally, $\lambda\in\mathbb C\setminus(-\infty,0]$) one has $\Delta^\alpha f=\lambda^\alpha f$ with the principal power.

**Lemma 1.1 (scalar normalization).** For $\lambda>0$ and $0<\Re\alpha<1$:
$$
\frac{1}{\Gamma(-\alpha)}\int_0^\infty (e^{-t\lambda}-1)t^{-\alpha-1}\,dt=\lambda^\alpha,
\qquad
\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty \mu^{-\alpha}(\lambda+\mu)^{-1}\,d\mu=\lambda^{-\alpha}.
\tag{1.3}
$$
*Proof.* Substitute $u=t\lambda$ (resp. $\mu=\lambda v$). The first integral is $\lambda^\alpha\int_0^\infty(e^{-u}-1)u^{-\alpha-1}du$; integrating by parts gives $\Gamma(-\alpha)$. The second is $\lambda^{-\alpha}\int_0^\infty v^{-\alpha}(1+v)^{-1}dv=\lambda^{-\alpha}B(1-\alpha,\alpha)=\lambda^{-\alpha}\pi/\sin(\pi\alpha)$. $\square$

### 1.2 Eigenfunction action and Fourier–Bessel expansion

**Theorem 1.2.** Let $0<\Re s<1$ and $z\in\mathbb H$. Then
$$
\Delta E(z,s)=s(1-s)E(z,s),\qquad \Re(s(1-s))>0,
\tag{1.4}
$$
and for every $\alpha\in\mathbb C$,
$$
\Delta^\alpha E(z,s)=\bigl[s(1-s)\bigr]^\alpha E(z,s),
\tag{1.5}
$$
where the power is the principal one (the argument of $s(1-s)$ lies in $(-\pi/2,\pi/2)$ when $0<\Re s<1$).

Moreover, for $\Re s>1$ and then by meromorphic continuation,
$$
E(z,s)=y^s+\varphi(s)y^{1-s}
+\frac{2\sqrt y}{\xi(2s)}
 \sum_{n\ne0}|n|^{s-\frac12}\sigma_{1-2s}(|n|)\,K_{s-\frac12}\bigl(2\pi |n|y\bigr)e^{2\pi i n x},
\tag{1.6}
$$
where
$$
\varphi(s)=\frac{\xi(2s-1)}{\xi(2s)},\qquad
K_\nu(t)=\int_0^\infty e^{-t\cosh u}\cosh(\nu u)\,du
$$
is the $K$-Bessel function. The right-hand side of (1.6) is evaluated by grouping $n$ and $-n$.

*Proof.* Formula (1.6) is the standard Fourier expansion of the nonholomorphic Eisenstein series (Iwaniec, *Spectral Methods*, Ch. 3; Bump, *Automorphic Forms*, Ch. 3). We record how the constants are fixed. For a single coset term,
$$
\Delta y^s=s(1-s)y^s.
$$
For the $n$-th Fourier term
$$
u_n(z)=\sqrt y\,K_{s-\frac12}(2\pi |n|y)e^{2\pi i n x},
$$
the modified Bessel equation $t^2K_\nu''+tK_\nu'-(t^2+\nu^2)K_\nu=0$ with $t=2\pi |n|y$, $\nu=s-\frac12$, gives
$$
\Delta u_n=-y^2\bigl(\partial_y^2-(2\pi n)^2\bigr)u_n=s(1-s)u_n.
\tag{1.7}
$$
Hence every term in (1.6) is an eigenfunction of $\Delta$ with eigenvalue $s(1-s)$. Since $0<\Re s<1$ gives $\Re[s(1-s)]>0$, the heat semigroup acts on the analytically continued eigenfunction by $e^{-t\Delta}E=e^{-ts(1-s)}E$; equivalently, all terms of the locally uniformly convergent Fourier–Bessel series (1.6) have the same eigenvalue $\lambda=s(1-s)$, so the spectral multiplier acts on the whole series as multiplication by $\lambda^\alpha$. Inserting this into (1.1) gives (1.5) for $0<\Re\alpha<1$ and $\alpha=-\beta$, $0<\Re\beta<1$, and then for all $\alpha$ by the spectral law $\lambda^{\alpha+\beta}=\lambda^\alpha\lambda^\beta$ (or direct analytic continuation in $\alpha$). Formula (1.4) is the case $\alpha=1$ or the analytic continuation from $\Re s>1$ of the eigenfunction equation. $\square$

**Corollary 1.3 (special line).** For $t\in\mathbb R$,
$$
\Delta^\alpha E\!\left(z,\tfrac12+it\right)=\left(\tfrac14+t^2\right)^\alpha E\!\left(z,\tfrac12+it\right),
\tag{1.8}
$$
which is the spectral fractional Laplacian identity on the Eisenstein eigenfunction with spectral parameter $\tfrac14+t^2$.

**Remark (continuation in $s$).** For $\Re s>1$, the identity $\Delta E(z,s)=s(1-s)E(z,s)$ is the meromorphic eigenfunction identity obtained from (1.6). The spectral fractional power in (1.5) is defined by the heat/Balakrishnan integrals (1.1)–(1.2) on the strip $0<\Re s<1$, where $\Re[s(1-s)]>0$. For other complex $s$, $[s(1-s)]^\alpha E(z,s)$ is understood by analytic continuation in $s$ on a fixed branch avoiding $s(1-s)\in(-\infty,0]$; we do not use the spectral interpretation on the branch cut $s\in(1,\infty)$.

---

## 2. Weight-$w$ Eisenstein series and fractional Maass raising/lowering

Define the Maass raising/lowering operators on smooth functions (of weight $w\in\mathbb C$):
$$
R_w=i\partial_x+\partial_y+\frac{w}{y}=2i\partial_z+\frac{w}{y},
\qquad
L_w=y^2(\partial_y-i\partial_x)=-2iy^2\partial_{\bar z}.
\tag{2.1}
$$
For integer $w=k$, $R_k$ raises weight $k$ to $k+2$ and $L_k$ lowers weight $k$ to $k-2$; this is the standard Maass calculus (Bump, *Automorphic Forms*; Bringmann–Folsom–Ono–Rolen, Chapter 1).

**Lemma 2.1 (exact contiguous relations).** For $w\in\mathbb C$ and $\Re(2s+w)>2$,
$$
R_wE_w(z,s)=(s+w)E_{w+2}(z,s-1),\qquad
L_wE_w(z,s)=s\,E_{w-2}(z,s+1).
\tag{2.2}
$$
As identities of meromorphic functions, these extend in $(s,w)$ by analytic continuation wherever the two sides are defined.

*Proof.* Fix a coset with $j=cz+d\in\mathbb H$ and put $y_w=\operatorname{Im}(\gamma z)=y/(j\bar j)$, where $\bar j=c\bar z+d$. Then
$$
\partial_z y_w=\frac{1}{2i}j^{-2},\qquad \partial_{\bar z}y_w=-\frac{1}{2i}\bar j^{-2},\qquad
\partial_{\bar z}j^{-w}=0,
$$
and $y=y_w j\bar j$. Compute
$$
\begin{aligned}
R_w\bigl(y_w^s j^{-w}\bigr)
&=2i\left[s y_w^{s-1}\frac{1}{2i}j^{-2}j^{-w}-w c\,y_w^s j^{-w-1}\right]
   +w\,y_w^s j^{-w}\frac{1}{y}\\
&=s\,y_w^{s-1}j^{-w-2}
  +w\,y_w^{s-1}j^{-w-1}\left(\bar j^{-1}-2ic\,y_w\right).
\end{aligned}
$$
Since $y_w=y/(j\bar j)$ and $j-2icy=c(x+iy)+d-2icy=c(x-iy)+d=\bar j$,
$$
\bar j^{-1}-2ic\,y_w
=\frac{j-2icy}{j\bar j}=\frac1j.
$$
Thus $R_w(y_w^s j^{-w})=(s+w)y_w^{s-1}j^{-(w+2)}$. Similarly,
$$
\begin{aligned}
L_w\bigl(y_w^s j^{-w}\bigr)
&=-2iy^2\,s\,y_w^{s-1}\left(-\frac{1}{2i}\bar j^{-2}\right)j^{-w}
 =s\,y^2y_w^{s-1}j^{-w}\bar j^{-2}\\
&=s\,y_w^{s+1}j^{-w+2}
 =s\,y_w^{s+1}j^{-(w-2)}.
\end{aligned}
$$
Summing over cosets gives (2.2); the convergence condition is preserved under the shifts $(w,s)\mapsto(w\pm2,s\mp1)$ because $2(s-1)+(w+2)=2s+w=2(s+1)+(w-2)$. $\square$

**Corollary 2.2.** Define the weight-$k$ Casimir-type operator
$$
\mathcal C_k:=R_{k-2}L_k.
$$
On $E_k(z,s)$ one has
$$
\mathcal C_kE_k(z,s)=s(s+k-1)E_k(z,s),
\qquad
L_{k+2}R_kE_k(z,s)=(s-1)(s+k)E_k(z,s),
\tag{2.3}
$$
and as differential operators
$$
L_{k+2}R_k-R_{k-2}L_k=-k.
\tag{2.4}
$$
For $k=0$, $\mathcal C_0=-\Delta$. In particular $\Delta^\alpha E(z,s)=[s(1-s)]^\alpha E(z,s)$ in the strip $0<\Re s<1$, recovering (1.5).

*Proof.* (2.3) follows immediately from (2.2). For (2.4), direct expansion of (2.1) gives
$$
L_{k+2}R_k f=-\Delta f+\frac{k}{y}L_kf-kf,\qquad
R_{k-2}L_kf=-\Delta f+\frac{k}{y}L_kf,
$$
which also gives $\mathcal C_0=-\Delta$. $\square$

### 2.1 Fractional Maass shifts

The integer iterations of (2.2) are
$$
R_{k+2m-2}\cdots R_kE_k(z,s)=\frac{\Gamma(s+k+m)}{\Gamma(s+k)}E_{k+2m}(z,s-m),
\tag{2.5}
$$
$$
L_{k-2m+2}\cdots L_kE_k(z,s)=\frac{\Gamma(s+m)}{\Gamma(s)}E_{k-2m}(z,s+m).
\tag{2.6}
$$
This motivates the following fractional operators on the Eisenstein family. For $\alpha\in\mathbb C$ and admissible $(k,s)$ (away from poles of the Gamma factors; the identities extend meromorphically), define
$$
\mathscr R^\alpha E_k(z,s):=\frac{\Gamma(s+k+\alpha)}{\Gamma(s+k)}E_{k+2\alpha}(z,s-\alpha),
\tag{2.7}
$$
$$
\mathscr L^\alpha E_k(z,s):=\frac{\Gamma(s+\alpha)}{\Gamma(s)}E_{k-2\alpha}(z,s+\alpha).
\tag{2.8}
$$
The convergence condition is preserved: $2(s-\alpha)+(k+2\alpha)=2s+k$ and $2(s+\alpha)+(k-2\alpha)=2s+k$.

**Theorem 2.3 (fractional Maass semigroups).** For all $\alpha,\beta\in\mathbb C$ (meromorphically),
$$
\mathscr R^\alpha\mathscr R^\beta=\mathscr R^{\alpha+\beta},\qquad
\mathscr L^\alpha\mathscr L^\beta=\mathscr L^{\alpha+\beta},\qquad
\mathscr R^0=\mathscr L^0=1,
\tag{2.9}
$$
and for $m\in\mathbb Z_{\ge0}$,
$$
\mathscr R^mE_k=R_{k+2m-2}\cdots R_kE_k,\qquad
\mathscr L^mE_k=L_{k-2m+2}\cdots L_kE_k.
\tag{2.10}
$$
Moreover,
$$
\mathscr R^\alpha\mathscr L^\alpha E_k(z,s)
 =\frac{\Gamma(s+\alpha)\Gamma(s+k)}{\Gamma(s)\Gamma(s+k-\alpha)}E_k(z,s),
\tag{2.11}
$$
$$
\mathscr L^\alpha\mathscr R^\alpha E_k(z,s)
 =\frac{\Gamma(s+k+\alpha)\Gamma(s)}{\Gamma(s+k)\Gamma(s-\alpha)}E_k(z,s).
\tag{2.12}
$$

*Proof.* The semigroup law for $\mathscr R$ is the Gamma identity
$$
\frac{\Gamma(s+k+\beta)}{\Gamma(s+k)}
\frac{\Gamma(s+k+\alpha+\beta)}{\Gamma(s+k+\beta)}
=\frac{\Gamma(s+k+\alpha+\beta)}{\Gamma(s+k)},
$$
with parameter shifts $(s,k)\to(s-\beta,k+2\beta)\to(s-\alpha-\beta,k+2\alpha+2\beta)$. The $\mathscr L$ case is identical. The composition formulas follow by substituting (2.7)–(2.8); for example
$$
\mathscr L^\alpha\mathscr R^\alpha E_k
=\frac{\Gamma(s+k+\alpha)}{\Gamma(s+k)}
\frac{\Gamma((s-\alpha)+\alpha)}{\Gamma(s-\alpha)}
E_k(z,s)
=\frac{\Gamma(s+k+\alpha)\Gamma(s)}{\Gamma(s+k)\Gamma(s-\alpha)}E_k(z,s).
$$
Formula (2.10) is (2.5)–(2.6). $\square$

### 2.2 Comparison with the spectral fractional Casimir

For a weight-$k$ Eisenstein eigenfunction, the spectral fractional power of $\mathcal C_k$ is defined by
$$
\mathcal C_k^\alpha E_k(z,s):=\bigl[s(s+k-1)\bigr]^\alpha E_k(z,s)
\tag{2.13}
$$
on the branch where $s(s+k-1)\notin(-\infty,0]$.

**Proposition 2.4.** The two fractional constructions agree at $\alpha=0,1$:
$$
\mathscr R^1\mathscr L^1E_k=\mathcal C_kE_k,\qquad
\mathscr L^1\mathscr R^1E_k=L_{k+2}R_kE_k.
\tag{2.14}
$$
They do not agree in general. For every admissible $k,s$,
$$
\Big(\mathscr R^2\mathscr L^2-\mathcal C_k^2\Big)E_k(z,s)
=s(s+k-1)(k-2)E_k(z,s),
\tag{2.15}
$$
so the difference vanishes identically only at $k=2$. Also
$$
\left.\frac{d}{d\alpha}\right|_{\alpha=0}\mathscr R^\alpha\mathscr L^\alpha E_k
 =\bigl(\psi(s)+\psi(s+k)\bigr)E_k,
\qquad
\left.\frac{d}{d\alpha}\right|_{\alpha=0}\mathcal C_k^\alpha E_k
 =\log\bigl(s(s+k-1)\bigr)E_k,
\tag{2.16}
$$
where $\psi=\Gamma'/\Gamma$. Thus even the infinitesimal generators differ: the Gamma-normalized fractional Maass shift is not the naive fractional power of the Casimir.

*Proof.* At $\alpha=1$, (2.11) gives $s(s+k-1)$ and (2.12) gives $(s+k)(s-1)$, which are (2.3). At $\alpha=2$, (2.11) gives
$$
\frac{\Gamma(s+2)\Gamma(s+k)}{\Gamma(s)\Gamma(s+k-2)}
=s(s+1)(s+k-1)(s+k-2),
$$
while $[s(s+k-1)]^2=s^2(s+k-1)^2$; the difference is exactly $s(s+k-1)(k-2)$. Formula (2.16) follows from $\partial_\alpha\Gamma(s+\alpha)|_{\alpha=0}=\Gamma(s)\psi(s)$ and the analogous derivative in the denominator. $\square$

**Example 2.5 (holomorphic Eisenstein series and theta series).** For even $k\ge4$ and $z\in\mathbb H$, the series (0.1) at $s=0$ converges absolutely (for $2(0)+k>2$) and
$$
E_k(z,0)=\sum_{\gamma\in\Gamma_\infty\backslash\Gamma}j(\gamma,z)^{-k}
$$
is the normalized holomorphic Eisenstein series of weight $k$: $E_4(z,0)=1+240\sum_{n\ge1}\sigma_3(n)q^n$, $E_6(z,0)=1-504\sum_{n\ge1}\sigma_5(n)q^n$. In particular, the theta series of the $E_8$ lattice is $E_4(z,0)$:
$$
\theta_{E_8}(\tau)=1+240\sum_{n\ge1}\sigma_3(n)q^n=E_4(\tau,0).
\tag{2.17}
$$
From (2.2),
$$
R_kE_k(z,0)=k\,E_{k+2}(z,-1)
=2iE_k'(z)+\frac{k}{y}E_k(z),
\tag{2.18}
$$
which is the standard almost-holomorphic modular completion of the derivative of a holomorphic Eisenstein series; and $L_kE_k(z,0)=0$.

---

## 3. Kronecker limit formula and its fractional resolvent finite part

### 3.1 Expansion of the Gamma factors

Let $\gamma$ be Euler's constant. From $\zeta(1+\delta)=\delta^{-1}+\gamma+O(\delta)$ and $\Gamma(\frac12+\frac\delta2)=\Gamma(\frac12)(1+\frac\delta2\psi(\frac12)+\cdots)$, $\psi(\frac12)=-\gamma-2\log2$, one gets
$$
\xi(1+\delta)=\frac1\delta+A+O(\delta),\qquad
A=\frac{\gamma}{2}-\log2-\frac12\log\pi.
\tag{3.1}
$$
At $s=2$, $\xi(2)=\pi/6$ and
$$
d:=\frac{\xi'(2)}{\xi(2)}=-\frac12\log\pi-\frac\gamma2+\frac{\zeta'(2)}{\zeta(2)}.
\tag{3.2}
$$
Consequently, as $s=1+\varepsilon\to1$,
$$
\varphi(s)=\frac{\xi(2s-1)}{\xi(2s)}
=\frac{3}{\pi(s-1)}
+\frac{6}{\pi}\left(\gamma-\log2-\frac{\zeta'(2)}{\zeta(2)}\right)+O(s-1).
\tag{3.3}
$$

### 3.2 Kronecker limit

**Theorem 3.1 (Kronecker limit formula, normalized).** For every $z=x+iy\in\mathbb H$,
$$
E(z,s)=\frac{3}{\pi(s-1)}
+\frac{6}{\pi}\left(\gamma-\log2-\frac{\zeta'(2)}{\zeta(2)}-\log\bigl(\sqrt y\,|\eta(z)|^2\bigr)\right)
+O(s-1)\qquad(s\to1).
\tag{3.4}
$$
Equivalently, with
$$
G(z):=\lim_{s\to1}\left(E(z,s)-\frac{3}{\pi(s-1)}\right),
\tag{3.5}
$$
one has
$$
G(z)=\frac{6}{\pi}\left(\gamma-\log2-\frac{\zeta'(2)}{\zeta(2)}\right)
-\frac{3}{\pi}\log\bigl(y|\eta(z)|^4\bigr).
\tag{3.6}
$$

*Proof.* Write $s=1+\varepsilon$ and separate in (1.6)
$$
E=y^s+\varphi(s)y^{1-s}+B(z,s),
$$
where $B$ is the $n\ne0$ Fourier series. At $s=1$, $\xi(2)=\pi/6$ and
$K_{1/2}(t)=\sqrt{\pi/(2t)}e^{-t}$. For $n\ge1$,
$$
\frac{2\sqrt y}{\xi(2)}n^{1/2}\sigma_{-1}(n)K_{1/2}(2\pi ny)
=\frac{6}{\pi}\sigma_{-1}(n)e^{-2\pi ny}.
$$
Using the Fourier expansion of $\log\eta$,
$$
\log\eta(z)=\frac{\pi iz}{12}-\sum_{n\ge1}\sigma_{-1}(n)q^n,
$$
we get
$$
B(z,1)=\frac{6}{\pi}\sum_{n\ne0}\sigma_{-1}(n)e^{-2\pi|n|y}e^{2\pi inx}
=-\frac{12}{\pi}\log|\eta(z)|-y.
\tag{3.7}
$$
By (3.3),
$$
\varphi(1+\varepsilon)=
\frac{3}{\pi\varepsilon}
+\frac{6}{\pi}\left(\gamma-\log2-\frac{\zeta'(2)}{\zeta(2)}\right)+O(\varepsilon),
$$
and $y^{1-s}=y^{-\varepsilon}=1-\varepsilon\log y+O(\varepsilon^2)$, so the constant term of $\varphi(s)y^{1-s}$ is
$$
\frac{6}{\pi}\left(\gamma-\log2-\frac{\zeta'(2)}{\zeta(2)}\right)-\frac{3}{\pi}\log y.
$$
The constant term of $y^s$ is $y$, which cancels the $-y$ in (3.7). Adding the rest of (3.7) gives
$$
G(z)=\frac{6}{\pi}\left(\gamma-\log2-\frac{\zeta'(2)}{\zeta(2)}\right)
-\frac{3}{\pi}\log y-\frac{12}{\pi}\log|\eta(z)|,
$$
which is (3.6). $\square$

**Corollary 3.2.** On $\mathbb H$,
$$
\Delta\log y=1,\qquad \Delta\log|\eta(z)|=0,
\qquad
\Delta\log\bigl(y|\eta(z)|^4\bigr)=1,
\tag{3.8}
$$
and hence
$$
\Delta G(z)=-\frac{3}{\pi}.
\tag{3.9}
$$
(The identity $\Delta\log|\eta|=0$ holds because $\log|\eta|=\Re\log\eta$ is harmonic and $\eta$ has no zeros on $\mathbb H$.)

### 3.3 Fractional inverse Laplacian and the finite part at the cusp

For $0<u<1$ put $s=1-u$; then $\lambda(u)=u(1-u)>0$. By Theorem 1.2,
$$
\Delta^{-\alpha}E(z,1-u)=\bigl[u(1-u)\bigr]^{-\alpha}E(z,1-u)
\qquad(\alpha\in\mathbb C).
\tag{3.10}
$$

**Theorem 3.3 (fractional finite part).** For every $\alpha\in\mathbb C$ and $z\in\mathbb H$, as $u\to0^+$,
$$
\bigl[u(1-u)\bigr]^{-\alpha}E(z,1-u)
=-\frac{3}{\pi}u^{-1-\alpha}
+\left(G(z)-\frac{3\alpha}{\pi}\right)u^{-\alpha}
+O(u^{1-\alpha}),
\tag{3.11}
$$
with the principal branch of $u^{-\alpha}$. Equivalently,
$$
G(z)=\frac{3\alpha}{\pi}
+\lim_{u\to0^+}\left(
u^{\alpha}\bigl[u(1-u)\bigr]^{-\alpha}E(z,1-u)+\frac{3}{\pi u}
\right).
\tag{3.12}
$$
Thus the Kronecker limit function $G(z)$ is recovered, for every fractional order $\alpha$, as the finite part of the fractional inverse Laplacian $\Delta^{-\alpha}E$ at the pole $s=1$.

*Proof.* By (3.6), $E(z,1-u)=\frac{3}{\pi(-u)}+G(z)+O(u)=-\frac{3}{\pi u}+G(z)+O(u)$. Also $(1-u)^{-\alpha}=1+\alpha u+O(u^2)$. Multiplying gives (3.11); multiplying by $u^\alpha$ yields (3.12). $\square$

---

## 4. Fractional Eichler integrals and period functions

Let $f(\tau)=\sum_{n\ge1}a_ne^{2\pi in\tau}$ be a holomorphic cusp form of weight $2k$ for $\Gamma=\mathrm{SL}_2(\mathbb Z)$ (so $2k\ge4$ is even; for $f=\Delta$, $2k=12$, $k=6$). Then
$$
f(-1/\tau)=\tau^{2k}f(\tau),\qquad
f(it)=(-1)^k t^{-2k}f(i/t)\quad(t>0),
\tag{4.1}
$$
and the Hecke bound gives $a_n=O(n^k)$, hence for each fixed $\tau\in\mathbb H$ the series below is entire in $\alpha$ and holomorphic in $\tau$. The completed $L$-function
$$
\Lambda_f(s):=(2\pi)^{-s}\Gamma(s)L(f,s)=\int_0^\infty f(it)t^{s-1}\,dt
\tag{4.2}
$$
is entire and satisfies $\Lambda_f(2k-s)=(-1)^k\Lambda_f(s)$ (Apostol; Shimura).

Define the fractional Eichler integral of order $\alpha\in\mathbb C$:
$$
F_\alpha(\tau):=\sum_{n\ge1}a_n n^{-\alpha}e^{2\pi in\tau}.
\tag{4.3}
$$
For $\alpha=2k-1$ this is the classical normalized Eichler integral $\sum a_n n^{1-2k}q^n$.

**Theorem 4.1 (vertical Riemann–Liouville fractional integral).** For $\Re\alpha>0$ and $\tau\in\mathbb H$,
$$
F_\alpha(\tau)=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
\int_0^\infty u^{\alpha-1}f(\tau+i u)\,du.
\tag{4.4}
$$
The right-hand side has a meromorphic continuation in $\alpha$ equal to the entire function (4.3). Moreover,
$$
\frac{1}{2\pi i}\frac{\partial}{\partial\tau}F_\alpha(\tau)=F_{\alpha-1}(\tau),
\tag{4.5}
$$
and for $m\in\mathbb Z_{\ge1}$,
$$
F_m(\tau)=\frac{(2\pi)^m}{(m-1)!}\int_0^\infty u^{m-1}f(\tau+i u)\,du,
\qquad
\partial_\tau^mF_m(\tau)=(2\pi i)^m f(\tau).
\tag{4.6}
$$

*Proof.* Insert $f(\tau+iu)=\sum_{n\ge1}a_ne^{2\pi in\tau}e^{-2\pi nu}$ and use
$\int_0^\infty u^{\alpha-1}e^{-2\pi nu}du=\Gamma(\alpha)(2\pi n)^{-\alpha}$; absolute convergence for fixed $\tau$ justifies termwise integration. Formula (4.5) follows by differentiating (4.3), and (4.6) is the integer case. $\square$

**Theorem 4.2 (exact $S$-transform on the imaginary axis).** For $Y>0$ and $\Re\alpha>0$,
$$
F_\alpha(iY)=\frac{(-1)^k(2\pi)^\alpha}{\Gamma(\alpha)}
\int_0^{1/Y}(1-Yv)^{\alpha-1}v^{2k-1-\alpha}f(iv)\,dv.
\tag{4.7}
$$
The right-hand side has a meromorphic continuation in $\alpha$.

*Proof.* By (4.4) with $\tau=iY$,
$$
F_\alpha(iY)=\frac{(2\pi)^\alpha}{\Gamma(\alpha)}
\int_0^\infty u^{\alpha-1}f\bigl(i(Y+u)\bigr)\,du.
$$
Use (4.1) in the form $f(it)=(-1)^k t^{-2k}f(i/t)$ with $t=Y+u$, and substitute $v=1/(Y+u)$. Then $u=(1-Yv)/v$, $du=-v^{-2}dv$, $t^{-2k}=v^{2k}$, and the limits $u:0\to\infty$ correspond to $v:1/Y\to0$. This gives (4.7). $\square$

### 4.1 Fractional period expansion at the cusp $0$

For $N\ge1$ define
$$
P_{\alpha,N}(Y):=(-1)^k(2\pi)^{2\alpha-2k}
\sum_{j=0}^{N-1}
\frac{(-1)^j\,\Gamma(2k-\alpha+j)L(f,2k-\alpha+j)}
     {j!\,\Gamma(\alpha-j)}
\left(\frac{Y}{2\pi}\right)^j.
\tag{4.8}
$$

**Theorem 4.3 (fractional period asymptotics).** Fix $\alpha\in\mathbb C$ with $\Re\alpha>0$, $\alpha\notin\mathbb Z$ (the integer case is (4.10) below). As $Y\to0^+$,
$$
F_\alpha(iY)=P_{\alpha,N}(Y)+O_{\alpha,N,k,f}(Y^N)+O_{k,f}\bigl(e^{-\pi/Y}\bigr)
\qquad\text{for every }N\ge1.
\tag{4.9}
$$
If $m\in\mathbb Z_{\ge1}$, the expansion terminates:
$$
F_m(iY)=P_{m,m}(Y)+O_{k,f}\bigl(e^{-\pi/Y}\bigr)
=(-1)^k(2\pi)^{2m-2k}\sum_{j=0}^{m-1}
\frac{(-1)^j\,\Gamma(2k-m+j)L(f,2k-m+j)}{j!(m-1-j)!}
\left(\frac{Y}{2\pi}\right)^j
+O_{k,f}\bigl(e^{-\pi/Y}\bigr).
\tag{4.10}
$$
In particular, for $m=2k-1$ (the classical Eichler order),
$$
F_{2k-1}(iY)=(-1)^k(2\pi)^{2k-2}
\sum_{j=0}^{2k-2}\frac{(-1)^jL(f,j+1)}{(2k-2-j)!}
\left(\frac{Y}{2\pi}\right)^j
+O_{k,f}\bigl(e^{-\pi/Y}\bigr),
\tag{4.11}
$$
a polynomial of degree $2k-2$ (the period polynomial expressed in $L$-values), and for $m=1$,
$$
F_1(iY)=L(f,1)+O_{k,f}\bigl(e^{-\pi/Y}\bigr),
\tag{4.12}
$$
using the functional equation $\Lambda_f(2k-1)=(-1)^k\Lambda_f(1)$.

*Proof.* Start from (4.7). For $v\le 1/(2Y)$ expand
$$
(1-Yv)^{\alpha-1}=\sum_{j=0}^{N-1}\binom{\alpha-1}{j}(-Yv)^j
+O_N\bigl((Yv)^N\bigr).
$$
Integrating against $v^{2k-1-\alpha}f(iv)$, using the absolute convergence of $\int_0^\infty v^{2k-1-\alpha+j}f(iv)\,dv$, and the identity
$$
\int_0^\infty v^{s-1}f(iv)\,dv=\Lambda_f(s)
=(2\pi)^{-s}\Gamma(s)L(f,s)
\tag{4.13}
$$
gives the terms of (4.8) (note $\binom{\alpha-1}{j}/\Gamma(\alpha)=1/[j!\Gamma(\alpha-j)]$). On $v\ge 1/(2Y)$, $f(iv)=O(e^{-2\pi v})$ gives $O(e^{-\pi/Y})$. For integer $m$, the binomial sum terminates at $j=m-1$, and extending the integral from $[0,1/Y]$ to $[0,\infty)$ gives an error $O(e^{-2\pi/Y})$; simplifying $\binom{m-1}{j}\Gamma(2k-m+j)/(m-1)! = \Gamma(2k-m+j)/[j!(m-1-j)!]$ yields (4.10). Formula (4.11) is $m=2k-1$, and (4.12) follows from $2k-m+j=2k-1$ at $m=1$ together with the functional equation. $\square$

**Example 4.4 ($f=\Delta$, weight $12$, $k=6$).** Here $a_n=\tau(n)$ (Ramanujan), and (4.11) gives the degree-$10$ period polynomial
$$
F_{11}(iY)=\sum_{n\ge1}\frac{\tau(n)}{n^{11}}e^{-2\pi nY}
=(2\pi)^{10}\sum_{j=0}^{10}\frac{(-1)^jL(\Delta,j+1)}{(10-j)!}
\left(\frac{Y}{2\pi}\right)^j+O(e^{-\pi/Y}).
\tag{4.14}
$$
This is checked numerically to high precision in `verify.py`.

---

## 5. Scope and remarks

* All identities in Sections 1–4 are unconditional under the stated convergence hypotheses. The Fourier expansion (1.6), the functional equation and Hecke bound for cusp forms, and the standard Maass operator calculus are imported classical facts; the Kronecker limit formula, the contiguous relations (2.2), the fractional Maass semigroup laws, the fractional finite-part formula (3.11), and the fractional Eichler period asymptotics (4.9)–(4.12) are proved above.
* Branch conventions: all powers of positive real numbers are principal; powers $[s(1-s)]^\alpha$ are principal on the strip $0<\Re s<1$, where $\Re(s(1-s))>0$. For complex weight $w$, $j(\gamma,z)^{-w}$ is defined by the principal logarithm on the chosen coset representatives.
* No claim of modularity for nonholomorphic fractional Eichler integrals is made beyond the exact transformation formulas (4.7)–(4.12); (4.9) is an asymptotic expansion, not a convergent power series, for noninteger $\alpha$.
* `verify.py` checks every symbolic identity, numerical constant, integral representation, period polynomial coefficient and model expansion quoted above; `verify_output.txt` records the output.
