# Sharp complete-positivity threshold and nonzero-derivative positivity obstruction for the Caputo fractional Liouville equation

**Member:** m4 (swarm `smy54xc8w`)  
**Target:** Part I (time-fractional dynamics), open point 2 of the archived report `m1` of swarm `smy3ieoz7`, consolidated in `results/fractional_quantum_mechanics_findings.tex`.  
**Status:** complete analytic proofs with explicit constants, plus deterministic numerical verification in `verify.py` / `verify_output.txt`. No literature-priority claim is made.

---

## 0. Scope and the open point settled

The archived report `m1` proved that the energy-basis fractional Liouville equation

$$
i\,\frac{\hbar}{\tau^{1-\alpha}}\,{}^{C}D_{0+}^{\alpha}\rho(t)=[H,\rho(t)],
\qquad 0<\alpha\le 2,
\tag{0.1}
$$

has the diagonal Schur-multiplier solution

$$
\rho_{mn}(t)=\rho_{mn}(0)\,
E_{\alpha}\!\left(-i\,\frac{\tau^{1-\alpha}(E_m-E_n)}{\hbar}\,t^{\alpha}\right),
\qquad \rho'(0)=0\ \text{when }1<\alpha\le2,
\tag{0.2}
$$

and that the associated map is CPTP for $0<\alpha\le1$ (Theorem 4.2 of the archived volume) while it fails positivity at $\alpha=3/2$ in a three-level equally spaced model (Counterexample 4.4). The archived volume left as open point 2:

> "The behaviour for general $\alpha\in(1,3/2)$, non-equally spaced energies, or nonzero initial derivative $\rho'(0)$ remains to be classified."

Here we settle this open point in the following sharp form.

1. **Complete CP/positivity threshold for arbitrary finite spectra and all $0<\alpha\le2$.**  For every finite-dimensional $H$ with at least two distinct eigenvalues, the zero-derivative map is CPTP for all $t\ge0$ if and only if $0<\alpha\le1$.  For every $1<\alpha\le2$ it is not positive on an explicit nonempty short-time interval; already a two-level pure state (and the $2\times2$ principal minor of the Choi matrix) gives a negative determinant.  The leading coefficient is exact, $\kappa(\alpha)=\Gamma(\alpha+1)^{-2}-2\Gamma(2\alpha+1)^{-1}>0$, and an explicit interval $0<y\le y_*(\alpha)$ is given.  If all eigenvalues coincide, the map is the identity for every order.
2. **Sharp nonzero-initial-derivative obstruction.**  For $1<\alpha<3/2$, in the two-level case with distinct energies and maximally mixed initial state $\rho(0)=I_2/2$, the Caputo solution with arbitrary Hermitian initial derivative $\rho'(0)=\rho_1$ can be a density operator for every $t\ge0$ only when $\rho_1=0$.  Nonzero off-diagonal derivative produces exponential growth of $tE_{\alpha,2}(-iy)$, while nonzero diagonal derivative produces a linear drift that eventually violates positivity.
3. **Explicit $\alpha=3/2$ two-level counterexample.**  At $\alpha=3/2$, equally spaced energies $E_1-E_0=\hbar\omega>0$, and $0<y=\tau^{-1/2}\omega t^{3/2}\le1/2$, the two-level Choi compression has determinant $1-|E_{3/2}(-iy)|^2<0$ with exact leading coefficient $(16-3\pi)/(9\pi)$.  This is stronger than the archived three-level counterexample and requires no three-level determinant.

All statements concern the finite-dimensional bounded-$H$ equation (0.1). The archived CPTP result for $0<\alpha\le1$ is used as a theorem, not reproved.

---

## 1. Definitions, scalar propagator, and exact solution formula

For $\alpha>0$ and $\beta\in\mathbb C$ put

$$
E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+\beta)},
\qquad E_\alpha:=E_{\alpha,1}.
\tag{1.1}
$$

All series converge absolutely and locally uniformly. We use the principal branch for all complex powers. For $\alpha\in(1,2)$ the Caputo derivative is

$$
{}^{C}D_{0+}^{\alpha}f(t)
=\frac{1}{\Gamma(2-\alpha)}\int_0^t (t-s)^{1-\alpha} f''(s)\,ds
\tag{1.2}
$$

on functions with $f'\in AC[0,T]$, with the endpoint convention ${}^{C}D_{0+}^{2}f=f''$.

### Proposition 1.1 (scalar initial-value problem)

Let $1<\alpha\le2$, $\lambda\in\mathbb C$, $f_0,f_1\in\mathbb C$. The unique solution of

$$
{}^{C}D_{0+}^{\alpha}f(t)=\lambda f(t),\qquad
f(0)=f_0,\quad f'(0)=f_1,
\tag{1.3}
$$

is

$$
f(t)=f_0\,E_\alpha(\lambda t^\alpha)+f_1\,t\,E_{\alpha,2}(\lambda t^\alpha).
\tag{1.4}
$$

**Proof.** The Laplace-transform identities

$$
\int_0^\infty e^{-st} E_\alpha(\lambda t^\alpha)\,dt
=\frac{s^{\alpha-1}}{s^\alpha-\lambda},
\qquad
\int_0^\infty e^{-st} t\,E_{\alpha,2}(\lambda t^\alpha)\,dt
=\frac{s^{\alpha-2}}{s^\alpha-\lambda},
\tag{1.5}
$$

valid for $\operatorname{Re}s>|\lambda|^{1/\alpha}$, follow by termwise integration from (1.1). Taking the Laplace transform of (1.3) gives

$$
s^\alpha F(s)-s^{\alpha-1}f_0-s^{\alpha-2}f_1=\lambda F(s),
$$

so $F(s)=f_0s^{\alpha-1}/(s^\alpha-\lambda)+f_1s^{\alpha-2}/(s^\alpha-\lambda)$, which inverts to (1.4). Uniqueness follows from the Volterra form $f(t)=f_0+f_1t+(\lambda/\Gamma(\alpha))\int_0^t(t-s)^{\alpha-1}f(s)\,ds$. $\square$

### Corollary 1.2 (matrix equation)

Let $H|m\rangle=E_m|m\rangle$, $m=0,\dots,d-1$, and set

$$
\Omega_{mn}:=\frac{\tau^{1-\alpha}(E_m-E_n)}{\hbar},\qquad \Omega_{mm}=0.
\tag{1.6}
$$

For $1<\alpha\le2$, the unique solution of (0.1) with Hermitian initial data $\rho(0)=\rho_0$, $\rho'(0)=\rho_1$ is entrywise

$$
\rho_{mn}(t)=\rho_{mn}(0)E_\alpha(-i\Omega_{mn}t^\alpha)
+\rho_{mn}'(0)\,t\,E_{\alpha,2}(-i\Omega_{mn}t^\alpha).
\tag{1.7}
$$

For $1<\alpha\le2$ and $\rho_1=0$ this reduces to (0.2). In particular $\rho_{mm}(t)=\rho_{mm}(0)+t\rho_{mm}'(0)$ for all $m$.
$\square$

When $0<\alpha\le1$ the second datum is absent and the archived paper's formula (0.2) is used. Its diagonal entries are constant, so trace preservation holds for every $0<\alpha\le2$ when $\rho_1=0$.

---

## 2. Main results

### Theorem 2.1 (complete positivity threshold for zero initial derivative)

Let $2\le d<\infty$, let $H$ be Hermitian with eigenvalues $E_0,\dots,E_{d-1}$, let $0<\alpha\le2$, and for $1<\alpha\le2$ impose $\rho'(0)=0$. For $t\ge0$ let $\Phi_t$ be the solution map $\rho(0)\mapsto\rho(t)$ given by (0.2). Then:

**(a)** If $0<\alpha\le1$, then $\Phi_t$ is CPTP for every $t\ge0$. This is Theorem 4.2 of the archived volume (Pollard--Bernstein representation); it is used here as a known result.

**(b)** If $1<\alpha\le2$ and $H$ has at least two distinct eigenvalues, then $\Phi_t$ is not positive for every sufficiently small $t>0$. More explicitly, choose $m,n$ with $E_m\ne E_n$ and put
$$
y_{mn}:=|\Omega_{mn}|\,t^\alpha
=\frac{\tau^{1-\alpha}|E_m-E_n|}{\hbar}\,t^\alpha>0.
\tag{2.1}
$$
Define
$$
\kappa(\alpha):=\frac{1}{\Gamma(\alpha+1)^2}-\frac{2}{\Gamma(2\alpha+1)},
\qquad
G(\alpha):=\Gamma(3\alpha+1),
\tag{2.2}
$$
and
$$
y_*(\alpha):=\min\!\left\{
\frac12,\ \frac{\kappa(\alpha)G(\alpha)}{16},\
\left(\frac{\kappa(\alpha)G(\alpha)^2}{8}\right)^{1/4}
\right\}.
\tag{2.3}
$$
Then $\kappa(\alpha)>0$, $y_*(\alpha)>0$, and whenever $0<y_{mn}\le y_*(\alpha)$ the $2\times2$ principal submatrix of the Choi compression indexed by $(m,m)$ and $(n,n)$ is
$$
\begin{pmatrix}1 & c_{mn}(t)\\ \overline{c_{mn}(t)}&1\end{pmatrix},
\qquad |c_{mn}(t)|=|E_\alpha(-iy_{mn})|>1,
\tag{2.4}
$$
so its determinant is $1-|c_{mn}(t)|^2<0$. Consequently $\Phi_t$ is not completely positive. Moreover, the pure state
$\rho_0=|\psi\rangle\langle\psi|$, $\psi=(|m\rangle+|n\rangle)/\sqrt2$, evolves to a matrix whose $2\times2$ block has determinant $(1-|c_{mn}(t)|^2)/4<0$, so $\rho(t)$ is not positive semidefinite; hence $\Phi_t$ is not even positive.

**(c)** If all $E_m$ coincide, then $\Omega_{mn}=0$ and $c_{mn}(t)=1$ for all $m,n$, so $\Phi_t$ is the identity map, CPTP for every $\alpha>0$ and every $t\ge0$.

Therefore, for a finite-dimensional $H$ with at least two distinct eigenvalues, the zero-derivative fractional Liouville map is CPTP for all $t\ge0$ **if and only if** $0<\alpha\le1$.

In particular, taking the largest $t>0$ with $y_{mn}\le y_*(\alpha)$,
$$
0<t\le \left(\frac{\hbar\,y_*(\alpha)}
{\tau^{1-\alpha}|E_m-E_n|}\right)^{1/\alpha},
\tag{2.5}
$$
the map is not positive. This applies to equally spaced and non-equally spaced spectra alike, depending only on one nondegenerate pair of levels.

### Theorem 2.2 (nonzero initial derivative cannot preserve positivity globally)

Let $1<\alpha<3/2$, $d=2$, $H=\operatorname{diag}(E_0,E_1)$ with $E_1>E_0$. Put
$$
\omega:=\frac{E_1-E_0}{\hbar}>0,
\qquad
\omega_\alpha:=\tau^{1-\alpha}\omega>0.
\tag{2.6}
$$
Let $\rho(0)=I_2/2$ and let $\rho_1=\rho_1^*\in M_2(\mathbb C)$ be arbitrary. Let $\rho(t)$ be the solution (1.7) of (0.1) with these data. If $\rho(t)$ is a density operator (Hermitian, trace one, positive semidefinite) for every $t\ge0$, then necessarily $\rho_1=0$. Conversely, if $\rho_1=0$, then $\rho(t)\equiv I_2/2$.

Equivalently, in this regime a nonzero ordinary initial derivative $\rho'(0)$ can never produce a globally positive density-matrix trajectory.

### Corollary 2.3 (explicit two-level counterexample at $\alpha=3/2$)

Let $\alpha=3/2$, $d=2$, $E_1-E_0=\hbar\omega>0$, and $\rho'(0)=0$. Put $y=\tau^{-1/2}\omega t^{3/2}$. Then
$$
\kappa\!\left(\frac32\right)=\frac{16-3\pi}{9\pi}>0,
\qquad y_*\!\left(\frac32\right)=\frac12,
\tag{2.7}
$$
and for every $t>0$ with $0<y\le1/2$,
$$
|E_{3/2}(-iy)|^2
=1+\frac{16-3\pi}{9\pi}\,y^2+O(y^4)>1.
\tag{2.8}
$$
For $\rho_0=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}
=|\frac{|0\rangle+|1\rangle}{\sqrt2}\rangle\langle\frac{|0\rangle+|1\rangle}{\sqrt2}|$,
the evolved density matrix is
$$
\rho(t)=\frac12
\begin{pmatrix}
1&\overline{E_{3/2}(-iy)}\\ E_{3/2}(-iy)&1
\end{pmatrix},
\tag{2.9}
$$
with eigenvalues $(1\pm|E_{3/2}(-iy)|)/2$; the smaller one is strictly negative. Thus
$$
0<t\le\left(\frac{\hbar\sqrt{\tau}}{2(E_1-E_0)}\right)^{2/3}
\tag{2.10}
$$
is an explicit non-positivity interval. (The sign in the off-diagonal entry depends on the ordering $E_1>E_0$; its modulus is $|E_{3/2}(-iy)|$.)

### Proposition 2.4 (global failure at the endpoint $\alpha=2$)

Let $\alpha=2$ and $y>0$. Then $E_2(z)=\cosh(\sqrt z)$ and, with $a:=\sqrt{y/2}>0$,
$$
E_2(-iy)=\cosh\!\bigl(a(1-i)\bigr),
\qquad
|E_2(-iy)|^2=\cosh^2 a-\sin^2 a
=1+\sinh^2 a-\sin^2 a>1.
\tag{2.11}
$$
Indeed $|\sin a|\le a<\sinh a$ for $a>0$. Consequently, for $\alpha=2$ and any finite spectrum with $E_m\ne E_n$, the zero-derivative map fails positivity at **every** $t>0$ (not merely on a short-time interval): the $2\times2$ determinant is $1-|E_2(-iy_{mn})|^2<0$ for all $t>0$.

---

## 3. Proof of Theorem 2.1

### 3.1 Choi reduction and the two-level test

For a diagonal Schur multiplier $\Phi_t(X)_{mn}=c_{mn}(t)X_{mn}$ on $M_d(\mathbb C)$, its Choi matrix is, exactly as in the archived volume (4.8),
$$
J(\Phi_t)=\sum_{m,n=0}^{d-1}c_{mn}(t)\,|m,m\rangle\langle n,n|.
\tag{3.1}
$$
The compression of $J(\Phi_t)$ to $\operatorname{span}\{|0,0\rangle,\dots,|d-1,d-1\rangle\}$ is the matrix $C(t)=(c_{mn}(t))$. Hence $\Phi_t$ is completely positive if and only if $C(t)\ge0$. For any pair $m,n$ the corresponding $2\times2$ principal submatrix is
$$
C_{m,n}(t)=
\begin{pmatrix}
c_{mm}(t)&c_{mn}(t)\\
c_{nm}(t)&c_{nn}(t)
\end{pmatrix}
=
\begin{pmatrix}
1&c_{mn}(t)\\
\overline{c_{mn}(t)}&1
\end{pmatrix},
\tag{3.2}
$$
because $c_{mm}=c_{nn}=1$ and Hermiticity gives $c_{nm}=\overline{c_{mn}}$. Its determinant equals $1-|c_{mn}(t)|^2$. A negative principal minor of a Hermitian matrix implies that the matrix has a negative eigenvalue and is not positive semidefinite, so $\Phi_t$ is not completely positive.

To see failure of positivity on a state, take $\psi=(|m\rangle+|n\rangle)/\sqrt2$ and $\rho_0=|\psi\rangle\langle\psi|$. Then $\rho_0$ has all four entries in the $\{m,n\}$ block equal to $1/2$. Since $\Phi_t$ multiplies entries, the same block of $\rho(t)$ is
$$
\frac12
\begin{pmatrix}
1&c_{mn}(t)\\
\overline{c_{mn}(t)}&1
\end{pmatrix},
\tag{3.3}
$$
whose determinant is $\frac14(1-|c_{mn}(t)|^2)<0$ whenever $|c_{mn}(t)|>1$. Hence $\rho(t)$ has a negative eigenvalue.

### 3.2 Exact early-time modulus lemma

We now prove the required lower bound $|E_\alpha(-iy)|>1$ for small $y>0$ with explicit constant. Recall $E_\alpha(-iy)=\sum_{k\ge0}(-i)^k y^k/\Gamma(\alpha k+1)$.

**Lemma 3.1.** Let $1<\alpha\le2$. Then

$$
\kappa(\alpha)=\frac{1}{\Gamma(\alpha+1)^2}-\frac{2}{\Gamma(2\alpha+1)}
=\frac{H(\alpha)-2}{\Gamma(2\alpha+1)}>0,
\qquad
H(\alpha):=\frac{\Gamma(2\alpha+1)}{\Gamma(\alpha+1)^2}.
\tag{3.4}
$$

Moreover, with $G(\alpha)=\Gamma(3\alpha+1)$ and $y_*(\alpha)$ defined by (2.3), for every $0<y\le y_*(\alpha)$ one has $|E_\alpha(-iy)|^2>1$. In fact
$$
|E_\alpha(-iy)|^2=1+\kappa(\alpha)y^2+O(y^4)
\qquad (y\downarrow0).
\tag{3.5}
$$

**Proof.** Since $\Gamma$ is positive on $(0,\infty)$ and the digamma function $\psi=(\log\Gamma)'$ satisfies $\psi'(x)=\sum_{n=0}^\infty(x+n)^{-2}>0$, we have for $\alpha>1$
$$
\frac{d}{d\alpha}\log H(\alpha)
=2\psi(2\alpha+1)-2\psi(\alpha+1)>0
\quad\text{because }2\alpha+1>\alpha+1>0.
$$
Thus $H$ is strictly increasing on $(0,\infty)$ and $H(1)=\Gamma(3)/\Gamma(2)^2=2$, so $H(\alpha)>2$ for $\alpha>1$. This proves (3.4).

Put
$$
c:=\frac1{\Gamma(\alpha+1)}>0,\qquad
b:=\frac1{\Gamma(2\alpha+1)}>0,
\tag{3.6}
$$
so that, by separating the terms $k=0,1,2$ of the series,
$$
E_\alpha(-iy)=1-icy-by^2+r(y),
\qquad
r(y):=\sum_{k=3}^{\infty}\frac{(-i)^k y^k}{\Gamma(\alpha k+1)}.
\tag{3.7}
$$
Because $\alpha\in(1,2]$, we have $\alpha+1\in(2,3]$ and $2\alpha+1\in(3,5]$. The gamma function is increasing on $[2,\infty)$, hence
$$
c\le\frac1{\Gamma(2)}=1,\qquad b\le\frac1{\Gamma(3)}=\frac12.
\tag{3.8}
$$
Also $\alpha k+1\ge 3\alpha+1>4$ for $k\ge3$, so $\Gamma(\alpha k+1)\ge G(\alpha)$ and, for $0<y\le1/2$,
$$
|r(y)|\le\frac1{G(\alpha)}\sum_{k=3}^\infty y^k
=\frac{y^3}{G(\alpha)(1-y)}
\le\frac{2y^3}{G(\alpha)}.
\tag{3.9}
$$
For $0<y\le1/2$,
$$
|1-icy-by^2|\le 1+cy+by^2\le 1+\frac12+\frac18<2.
\tag{3.10}
$$
Now
$$
|1-icy-by^2|^2=(1-by^2)^2+c^2y^2
=1+(c^2-2b)y^2+b^2y^4
=1+\kappa(\alpha)y^2+b^2y^4.
$$
Using $|A+r|^2\ge |A|^2-2|A||r|-|r|^2$ with $A=1-icy-by^2$, (3.9) and (3.10) give
$$
|E_\alpha(-iy)|^2
\ge 1+\kappa(\alpha)y^2+b^2y^4-\frac{8y^3}{G(\alpha)}-\frac{4y^6}{G(\alpha)^2}.
\tag{3.11}
$$
For $0<y\le y_*(\alpha)\le1/2$ we have $8y/G(\alpha)\le\kappa(\alpha)/2$ and
$4y^4/G(\alpha)^2\le\kappa(\alpha)/2$ (by the two explicit terms in the minimum (2.3)), hence
$$
\kappa(\alpha)y^2-\frac{8y^3}{G(\alpha)}-\frac{4y^6}{G(\alpha)^2}
=y^2\!\left(\kappa(\alpha)-\frac{8y}{G(\alpha)}
-\frac{4y^4}{G(\alpha)^2}\right)\ge0.
\tag{3.12}
$$
Together with $b^2y^4>0$ for $y>0$, (3.11) yields $|E_\alpha(-iy)|^2>1$. The expansion (3.5) follows directly by squaring (3.7): the $y^3$ term has zero real part, so the first nonconstant term is $\kappa(\alpha)y^2$; equivalently $|E_\alpha(-iy)|^2$ is even in $y$ because $E_\alpha(iy)=\overline{E_\alpha(-iy)}$. $\square$

**Evaluation at $\alpha=3/2$.** Here
$$
\Gamma(5/2)=\frac{3\sqrt\pi}{4},\qquad
\Gamma(4)=6,\qquad
\kappa(3/2)=\frac{16}{9\pi}-\frac13=\frac{16-3\pi}{9\pi}>0.
$$
Also $G(3/2)=\Gamma(11/2)=945\sqrt\pi/32$. Using $3.14<\pi<3.15$, $1.77<\sqrt\pi<1.78$, one gets $\kappa(3/2)G(3/2)/16>0.75>1/2$ and $(\kappa(3/2)G(3/2)^2/8)^{1/4}>2>1/2$; hence $y_*(3/2)=1/2$. This proves (2.7)--(2.8).

### 3.3 Completion of the proof of Theorem 2.1

If $1<\alpha\le2$ and $E_m\ne E_n$, then for $t>0$,
$$
c_{mn}(t)=E_\alpha(-i\Omega_{mn}t^\alpha).
$$
Because $E_\alpha(iy)=\overline{E_\alpha(-iy)}$, its modulus equals $|E_\alpha(-iy_{mn})|$ with $y_{mn}=|\Omega_{mn}|t^\alpha$. Choosing $0<t$ so small that (2.1) satisfies $0<y_{mn}\le y_*(\alpha)$ (possible because $y_{mn}=C_{mn}t^\alpha\downarrow0$), Lemma 3.1 gives $|c_{mn}(t)|>1$. Then (3.2) has negative determinant, so the Choi matrix is not positive semidefinite and $\Phi_t$ is not completely positive; and (3.3) gives a pure state whose image has a negative eigenvalue, so $\Phi_t$ is not positive. This proves (b). Part (a) is the archived CPTP theorem, and part (c) is immediate since $c_{mn}=E_\alpha(0)=1$ gives the identity map. $\square$

**Proof of Proposition 2.4.** Since $\Gamma(2k+1)=(2k)!$, the series (1.1) at $\alpha=2$ gives $E_2(z)=\sum_{k\ge0}z^k/(2k)!=\cosh(\sqrt z)$. Put $\sqrt{-iy}=a(1-i)$ with $a=\sqrt{y/2}$ (principal square root, since $(a(1-i))^2=-2ia^2=-iy$). Then
$$
\cosh(a(1-i))=\cosh a\cos a-i\sinh a\sin a,
$$
so $|\cosh(a(1-i))|^2=\cosh^2a\cos^2a+\sinh^2a\sin^2a
=\cosh^2a-(\cosh^2a-\sinh^2a)\sin^2a
=\cosh^2a-\sin^2a=1+\sinh^2a-\sin^2a>1$,
because $|\sin a|\le a<\sinh a$ for $a>0$. Inserting $y=y_{mn}>0$ into the $2\times2$ determinant completes the proof. $\square$

---

## 4. Proof of Theorem 2.2

### 4.1 Reduction of the two-level nonzero-derivative equation

Let $1<\alpha<3/2$, $E_1>E_0$, and write an arbitrary Hermitian $2\times2$ matrix as
$$
\rho_1=\rho'(0)=
\begin{pmatrix}a&z\\ \bar z&\bar a\end{pmatrix},
\qquad a\in\mathbb R,\ z\in\mathbb C,\ \bar a\in\mathbb R.
\tag{4.1}
$$
By Corollary 1.2, with $\rho(0)=I_2/2$,
$$
\rho_{00}(t)=\frac12+at,\qquad
\rho_{11}(t)=\frac12+\bar a\,t,
\tag{4.2}
$$
and, using $\Omega_{10}=\tau^{1-\alpha}(E_1-E_0)/\hbar=\omega_\alpha>0$,
$$
\rho_{10}(t)
=\rho_{10}(0)E_\alpha(-i\omega_\alpha t^\alpha)
+\rho_{10}'(0)\,t\,E_{\alpha,2}(-i\omega_\alpha t^\alpha)
=z\,g_\alpha(t),
\tag{4.3}
$$
where
$$
g_\alpha(t):=t\,E_{\alpha,2}(-iy),\qquad y:=\omega_\alpha t^\alpha>0.
\tag{4.4}
$$
(The entry $\rho_{01}$ is the complex conjugate of $\rho_{10}$.)

Suppose $\rho(t)$ is a density operator for all $t\ge0$. Trace preservation gives
$$
1=\operatorname{Tr}\rho(t)=1+t(a+\bar a),
\qquad\text{so }a+\bar a=0,\quad \bar a=-a.
\tag{4.5}
$$
Hence
$$
\rho(t)=
\begin{pmatrix}
\frac12+at & \overline{z\,g_\alpha(t)}\\
z\,g_\alpha(t) & \frac12-at
\end{pmatrix},
\tag{4.6}
$$
and its determinant is
$$
\det\rho(t)=\left(\frac12+at\right)\left(\frac12-at\right)
-|z|^2|g_\alpha(t)|^2
=\frac14-a^2t^2-|z|^2|g_\alpha(t)|^2.
\tag{4.7}
$$
If $a\ne0$, one of the two diagonal entries in (4.6) is $\frac12-|a|t<0$ for $t>1/(2|a|)$, so $\rho(t)$ is not positive semidefinite. Thus positivity for all $t\ge0$ forces $a=0$. Then $\det\rho(t)=\frac14-|z|^2|g_\alpha(t)|^2$. It remains to show that $|g_\alpha(t)|$ is unbounded as $t\to\infty$; then any $z\ne0$ makes the determinant negative for large $t$.

### 4.2 Growth lemma for $E_{\alpha,2}$ and $E_\alpha$ on the negative imaginary axis

**Lemma 4.1.** Let $1<\alpha<3/2$, let $\beta\in\{1,2\}$, and let $y>0$. Put
$$
s_y:=y^{1/\alpha}e^{-i\pi/(2\alpha)},
\qquad s_y^\alpha=-iy,\qquad
\operatorname{Re}s_y=y^{1/\alpha}\cos\frac{\pi}{2\alpha}>0.
\tag{4.8}
$$
Then there is a constant $C_{\alpha,\beta}>0$, explicitly
$$
C_{\alpha,\beta}
:=\frac1\pi\left(
\frac{1}{\alpha-\beta+1}
+\frac{1}{e\,|\cos(\pi\alpha)|}
\right),
\tag{4.9}
$$
such that for every $y\ge2$,
$$
\left|
E_{\alpha,\beta}(-iy)
-\frac1\alpha\,s_y^{1-\beta}e^{s_y}
\right|
\le C_{\alpha,\beta}.
\tag{4.10}
$$
In particular,
$$
|E_{\alpha,\beta}(-iy)|
=\frac1\alpha\,y^{(1-\beta)/\alpha}
\exp\!\left(y^{1/\alpha}\cos\frac{\pi}{2\alpha}\right)
+O(1)
\qquad (y\to\infty).
\tag{4.11}
$$

**Proof.** The Laplace-transform identity (1.5) at $t=1$ with $\lambda=-iy$ and exponent $\beta$ (i.e. the identity for $t^{\beta-1}E_{\alpha,\beta}(\lambda t^\alpha)$ evaluated at $t=1$) yields
$$
E_{\alpha,\beta}(-iy)
=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
e^s\,\frac{s^{\alpha-\beta}}{s^\alpha+iy}\,ds,
\qquad c>\operatorname{Re}s_y,
\tag{4.12}
$$
where $s^{\alpha-\beta}$ and $s^\alpha$ use the principal logarithm with $\arg s\in(-\pi,\pi)$. Indeed, for $\beta=1$ this is the inverse Laplace transform of $s^{\alpha-1}/(s^\alpha+iy)$ at $t=1$, and for $\beta=2$ that of $s^{\alpha-2}/(s^\alpha+iy)$ at $t=1$; in both cases the function $t\mapsto t^{\beta-1}E_{\alpha,\beta}(-iyt^\alpha)$ at $t=1$ equals $E_{\alpha,\beta}(-iy)$.

For $1<\alpha<3/2$, on the principal sheet $\arg s=\theta\in(-\pi,\pi)$, the equation $s^\alpha=-iy$ reads
$r^\alpha e^{i\alpha\theta}=ye^{-i\pi/2}$. Since $|\alpha\theta|<\alpha\pi<3\pi/2$, the only admissible angle is $\alpha\theta=-\pi/2$, i.e. $\theta=-\pi/(2\alpha)\in(-\pi/2,0)$. Thus $s_y$ is the unique zero of $s^\alpha+iy$ in the principal sheet, and it lies in the right half-plane.

Deform the vertical Bromwich contour to the left. The large left semicircle contributes zero because $e^s$ decays exponentially and the rational factor decays algebraically. The boundary consists of the pole at $s_y$ and the two lips of the branch cut $(-\infty,0]$. The residue at $s_y$ is
$$
\operatorname{Res}_{s=s_y}e^s\frac{s^{\alpha-\beta}}{s^\alpha+iy}
=e^{s_y}\frac{s_y^{\alpha-\beta}}{\alpha s_y^{\alpha-1}}
=\frac1\alpha s_y^{1-\beta}e^{s_y}.
\tag{4.13}
$$
On the upper lip $s=-r+i0$ ($r>0$, $\arg s=\pi$) and lower lip $s=-r-i0$ ($\arg s=-\pi$),
$$
I_\pm(-r)=e^{-r}\frac{r^{\alpha-\beta}e^{\pm i\pi(\alpha-\beta)}}
{r^\alpha e^{\pm i\pi\alpha}+iy}.
\tag{4.14}
$$
With the choice of orientation used in the deformation, the cut contribution is
$-(1/(2\pi i))\int_0^\infty (I_+(-r)-I_-(-r))\,dr$; its exact sign is irrelevant for the modulus bound. We bound the absolute value of the integrand. For $0<r\le1$ and $y\ge2$,
$$
|r^\alpha e^{\pm i\pi\alpha}+iy|
\ge y-r^\alpha|\sin(\pi\alpha)|
\ge y-r^\alpha\ge y-1.
\tag{4.15}
$$
Hence
$$
\int_0^1 |I_+(-r)-I_-(-r)|\,dr
\le \frac{2}{y-1}\int_0^1 r^{\alpha-\beta}\,dr
=\frac{2}{(y-1)(\alpha-\beta+1)}.
\tag{4.16}
$$
For $r\ge1$, since $1<\alpha<3/2$ implies $\cos(\pi\alpha)<0$, the real part of both denominators is $r^\alpha\cos(\pi\alpha)$, so
$$
|r^\alpha e^{\pm i\pi\alpha}+iy|\ge r^\alpha|\cos(\pi\alpha)|.
\tag{4.17}
$$
Therefore
$$
\int_1^\infty |I_+(-r)-I_-(-r)|\,dr
\le \frac{2}{|\cos(\pi\alpha)|}\int_1^\infty e^{-r}r^{-\beta}\,dr
\le \frac{2}{e\,|\cos(\pi\alpha)|},
\tag{4.18}
$$
because for $\beta=1,2$ and $r\ge1$, $r^{-\beta}\le1$ and $\int_1^\infty e^{-r}dr=e^{-1}$. Combining (4.12), (4.13), (4.16), (4.18) (and using $(y-1)^{-1}\le1$ for $y\ge2$) gives (4.9)--(4.10). The asymptotic (4.11) follows because
$|s_y^{1-\beta}e^{s_y}|=y^{(1-\beta)/\alpha}e^{\operatorname{Re}s_y}$ and $\operatorname{Re}s_y=y^{1/\alpha}\cos(\pi/(2\alpha))$. $\square$

### 4.3 Unboundedness of $g_\alpha$ and end of the proof

For $y=\omega_\alpha t^\alpha$ with $\omega_\alpha>0$ and $t\to\infty$, Lemma 4.1 with $\beta=2$ gives
$$
E_{\alpha,2}(-iy)
=\frac1\alpha s_y^{-1}e^{s_y}+O(1).
$$
Since $|s_y|=y^{1/\alpha}=\omega_\alpha^{1/\alpha}t$,
$$
\left|t\,E_{\alpha,2}(-iy)\right|
\ge
\frac{1}{\alpha\,\omega_\alpha^{1/\alpha}}
\exp\!\left(\omega_\alpha^{1/\alpha}\cos\frac{\pi}{2\alpha}\,t\right)
-O(t)\longrightarrow+\infty.
\tag{4.19}
$$
Indeed $\cos(\pi/(2\alpha))>0$ for $1<\alpha<2$. Thus $|g_\alpha(t)|\to\infty$. Returning to (4.7), if $z\ne0$ then for all sufficiently large $t$,
$$
\det\rho(t)=\frac14-|z|^2|g_\alpha(t)|^2<0,
$$
contradicting positive semidefiniteness. Hence $a=0$ and $z=0$, i.e. $\rho_1=0$. Conversely $\rho_1=0$ leaves $\rho(t)\equiv I_2/2$. This proves Theorem 2.2. $\square$

---

## 5. Explicit two-level counterexample at $\alpha=3/2$

Take $\alpha=3/2$, $d=2$, $E_1>E_0$, $\rho'(0)=0$, and
$$
y=\tau^{-1/2}\omega t^{3/2}\in(0,1/2].
$$
By Lemma 3.1 and the evaluation $y_*(3/2)=1/2$,
$$
|E_{3/2}(-iy)|^2
=1+\frac{16-3\pi}{9\pi}y^2+O(y^4)>1.
$$
For the pure state $\rho_0=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$, formula (0.2) gives
$$
\rho(t)=\frac12\begin{pmatrix}
1&\overline{E_{3/2}(-iy)}\\ E_{3/2}(-iy)&1
\end{pmatrix},
$$
whose eigenvalues are $(1\pm|E_{3/2}(-iy)|)/2$. The smaller eigenvalue is strictly negative. Equivalently the determinant is $\frac14(1-|E_{3/2}(-iy)|^2)<0$. The condition $y\le1/2$ is $t\le(\hbar\sqrt{\tau}/(2(E_1-E_0)))^{2/3}$, which is nonempty. This uses only two levels and has leading coefficient of order $y^2$, whereas the archived three-level determinant vanished to order $y^6$.

---

## 6. Numerical verification

`verify.py` is deterministic and uses `mpmath` at high precision (plus `sympy`/`numpy` for exact identities). It checks, among other things:

1. the identity $\kappa(\alpha)=(H(\alpha)-2)/\Gamma(2\alpha+1)$ and positivity for a grid of $\alpha\in(1,2]$, including the exact value $\kappa(3/2)=(16-3\pi)/(9\pi)$;
2. the small-$y$ expansion $(|E_\alpha(-iy)|^2-1)/y^2\to\kappa(\alpha)$ and the rigorous bound $|E_\alpha(-iy)|^2>1$ on $0<y\le y_*(\alpha)$ for several $\alpha$;
3. the two-level Choi determinant $1-|E_\alpha(-iy)|^2<0$ and the pure-state determinant $(1-|E_\alpha(-iy)|^2)/4<0$ on the predicted interval, including $\alpha=3/2$, $y=0.05$, plus the exact global identity (2.11) for $\alpha=2$;
4. a non-equally spaced three-level spectrum, verifying that the two-level principal minor already fails positivity at small $t$;
5. the nonzero-derivative solution formula (initial value and derivative) and the diagonal-drift obstruction;
6. the exponential unboundedness of $tE_{\alpha,2}(-i\omega_\alpha t^\alpha)$ for $1<\alpha<3/2$, and the residue--remainder formula of Lemma 4.1 at numerically large $y$.

The saved run `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Scope, non-claims, and remaining open points

- The proof of failure for $1<\alpha<2$ in Theorem 2.1 is a short-time statement with an explicit interval. We do **not** prove the global modulus inequality $|E_\alpha(-iy)|>1$ for all $y>0$ throughout $1<\alpha<2$, although the asymptotic lemma gives growth for large $y$ and numerical evaluation suggests it; the endpoint $\alpha=2$ is settled globally by Proposition 2.4. Thus the question of fixed-time positivity windows for intermediate $t$ is not claimed.
- Theorem 2.2 is proved for $1<\alpha<3/2$ and the maximally mixed initial state in $d=2$. The same growth theorem (classical sector asymptotics of $E_{\alpha,2}$) extends the off-diagonal conclusion to $1<\alpha<2$; we have kept the self-contained contour proof in the range required by the open point.
- For $0<\alpha\le1$, the CPTP property is the archived Theorem 4.2 and is not reproved. We make no claim about two-parameter complete positivity of a map acting on the pair $(\rho(0),\rho'(0))$; Theorem 2.2 concerns whether a fixed initial pair yields a density operator for all $t\ge0$.
- No claim of literature priority is made.
