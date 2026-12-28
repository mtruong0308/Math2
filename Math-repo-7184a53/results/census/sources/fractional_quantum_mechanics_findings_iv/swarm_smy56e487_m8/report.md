# Complete-positivity threshold for time-fractional Lindblad dynamics with bounded generators

**Member:** m8, swarm `smy56e487` (direction `d3`)  
**Status:** complete analytic theorem with explicit constants, plus deterministic numerical verification (`verify.py`, saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Main result

Let $d\ge 1$ and let $M_d(\mathbb C)$ be the algebra of complex $d\times d$ matrices. A **bounded Lindblad generator** is a linear map $L:M_d(\mathbb C)\to M_d(\mathbb C)$ of the form
$$
L(X)=-i[H,X]+\sum_{k=1}^{m}\Bigl(V_kXV_k^*-\frac12\{V_k^*V_k,X\}\Bigr),
\tag{0.1}
$$
where $H=H^*$, $V_1,\dots,V_m\in M_d(\mathbb C)$, and $\{A,B\}=AB+BA$. For $0<\alpha\le2$ and a matrix-valued function $\rho$, let ${}^{C}D_{0+}^{\alpha}$ be the Caputo derivative
$$
{}^{C}D_{0+}^{\alpha}f(t)=
\begin{cases}
\displaystyle \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds, & 0<\alpha<1,\\[2mm]
f'(t), & \alpha=1,\\[1mm]
\displaystyle \frac{1}{\Gamma(2-\alpha)}\int_0^t (t-s)^{1-\alpha}f''(s)\,ds, & 1<\alpha<2,
\end{cases}
\tag{0.2}
$$
and ${}^{C}D_{0+}^{2}f=f''$. Set
$$
E_\alpha(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+1)}.
\tag{0.3}
$$

For a bounded Lindblad generator $L$, consider the time-fractional Lindblad initial-value problem
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=L\rho(t),\qquad
\rho(0)=\rho_0,\qquad
\rho'(0)=0\quad\text{when }1<\alpha\le2,
\tag{0.4}
$$
on $0\le t<\infty$, and its solution map
$$
\Phi_{\alpha,t}:=E_\alpha(t^\alpha L)
=\sum_{n=0}^{\infty}\frac{t^{\alpha n}}{\Gamma(\alpha n+1)}L^n,
\qquad t\ge0.
\tag{0.5}
$$

### Theorem 0.1 (all bounded Lindblad generators; orders $0<\alpha\le1$)

Let $0<\alpha\le1$ and let $L$ be any bounded Lindblad generator on $M_d(\mathbb C)$. Then:

1. For every $t\ge0$, $\Phi_{\alpha,t}$ is a completely positive trace-preserving (CPTP) map on $M_d(\mathbb C)$.
2. For every density matrix $\rho_0$ on $\mathbb C^d$, the function $\rho(t)=\Phi_{\alpha,t}\rho_0$ is the unique continuous solution of (0.4) and is a density matrix for every $t\ge0$.

### Theorem 0.2 (sharpness at order $1$; dissipative counterexample)

For every $1<\alpha\le2$ there exists a bounded Lindblad generator $L_\gamma$ on $M_2(\mathbb C)$ (qubit amplitude damping with rate $\gamma>0$) for which the Caputo map $\Phi_{\alpha,t}=E_\alpha(t^\alpha L_\gamma)$ is **not** completely positive whenever
$$
0<t\le \left(\frac{\delta(\alpha)}{\gamma}\right)^{1/\alpha}.
\tag{0.6}
$$
Here
$$
\delta(\alpha):=\min\!\left\{\frac12,\ \frac{c_2(\alpha)}{2K(\alpha)}\right\}>0,
\tag{0.7}
$$
with
$$
c_2(\alpha):=\frac{1}{4\Gamma(\alpha+1)^2}-\frac{1}{2\Gamma(2\alpha+1)}
=\frac{\Gamma(2\alpha+1)-2\Gamma(\alpha+1)^2}
{4\Gamma(\alpha+1)^2\Gamma(2\alpha+1)}>0,
\qquad
K(\alpha):=\frac{1}{4\Gamma(\alpha+1)\Gamma(2\alpha+1)}
+\frac{5}{2\Gamma(3\alpha+1)}>0.
\tag{0.8}
$$

Consequently, the largest order interval on which the Caputo Lindblad flow (0.4) is CPTP for **every** bounded Lindblad generator is exactly $(0,1]$. The failure in (0.6) is already detected by a $2\times2$ principal block of the Choi matrix; it is caused by the dissipative part of $L_\gamma$, not by a Hamiltonian commutator term.

Theorems 0.1 and 0.2 are proved in Sections 1--4. Section 5 records the deterministic numerical verification.

---

## 1. Scalar measure input and the matrix subordination identity

We use the following accepted archived result on the scalar Mittag-Leffler function (volume II, member m8, `smy530777/m8`, Theorem 1.1; the underlying classical theorem is Pollard's complete-monotonicity theorem together with Bernstein's theorem).

**Input 1.1 (Pollard--Feller measure).** For every $0<\alpha<1$ there is a non-atomic Borel probability measure $\nu_\alpha$ on $(0,\infty)$ such that, for every complex $z$ with $\operatorname{Re}z\ge0$,
$$
E_\alpha(-z)=\int_0^\infty e^{-zt}\,d\nu_\alpha(t).
\tag{1.1}
$$
For $\alpha=1$ we set $\nu_1:=\delta_1$, so that (1.1) reads $E_1(-z)=e^{-z}=\int_0^\infty e^{-zt}\,d\delta_1(t)$.

The following moment consequence is not contained explicitly in Input 1.1 and is derived here.

**Lemma 1.2 (moments of $\nu_\alpha$).** For every $0<\alpha\le1$ and every integer $n\ge0$,
$$
\int_0^\infty t^n\,d\nu_\alpha(t)=\frac{n!}{\Gamma(\alpha n+1)}<\infty.
\tag{1.2}
$$

*Proof.* For $\alpha=1$, $\nu_1=\delta_1$ and (1.2) is $1=n!/\Gamma(n+1)=1$. Let $0<\alpha<1$. For $x>0$ and $n\ge0$, the function $t\mapsto t^n e^{-xt}$ is bounded on $(0,\infty)$ by $(n/(ex))^n$ (with the obvious value at $n=0$), and $\nu_\alpha$ is a probability measure. Hence differentiation under the integral in (1.1) gives
$$
(-1)^n\frac{d^n}{dx^n}E_\alpha(-x)
=\int_0^\infty t^n e^{-xt}\,d\nu_\alpha(t),
\qquad x>0.
\tag{1.3}
$$
As $x\downarrow0$, the integrands increase monotonically to $t^n$; by monotone convergence and the power series (0.3),
$$
\int_0^\infty t^n\,d\nu_\alpha(t)
=\lim_{x\downarrow0}(-1)^n\frac{d^n}{dx^n}E_\alpha(-x)
=(-1)^n\left.\frac{d^n}{dx^n}\sum_{k=0}^\infty\frac{(-x)^k}{\Gamma(\alpha k+1)}\right|_{x=0}
=\frac{n!}{\Gamma(\alpha n+1)}.
\tag{1.4}
$$
The limit is finite, so all displayed integrals are finite. $\square$

**Lemma 1.3 (matrix subordination identity).** Let $L:M_d(\mathbb C)\to M_d(\mathbb C)$ be any linear map, $t\ge0$, and $0<\alpha\le1$. Then
$$
E_\alpha(t^\alpha L)=\int_0^\infty e^{s t^\alpha L}\,d\nu_\alpha(s),
\tag{1.5}
$$
where $e^{s t^\alpha L}=\sum_{n=0}^\infty (s t^\alpha L)^n/n!$ is the matrix exponential of the superoperator $L$.

*Proof.* For fixed $s\ge0$ the exponential series converges in the finite-dimensional operator norm. Using the nonnegative version of Tonelli's theorem and (1.2),
$$
\begin{aligned}
\int_0^\infty\sum_{n=0}^\infty
\frac{\|(s t^\alpha L)^n\|}{n!}\,d\nu_\alpha(s)
&=\sum_{n=0}^\infty \frac{t^{\alpha n}\|L\|^n}{n!}
\int_0^\infty s^n\,d\nu_\alpha(s)\\
&=\sum_{n=0}^\infty \frac{t^{\alpha n}\|L\|^n}{\Gamma(\alpha n+1)}<\infty,
\end{aligned}
\tag{1.6}
$$
because the Mittag-Leffler series (0.3) has infinite radius of convergence. Therefore termwise integration is justified and yields
$$
\int_0^\infty e^{s t^\alpha L}\,d\nu_\alpha(s)
=\sum_{n=0}^\infty \frac{t^{\alpha n}L^n}{n!}\int_0^\infty s^n\,d\nu_\alpha(s)
=\sum_{n=0}^\infty \frac{t^{\alpha n}L^n}{\Gamma(\alpha n+1)}
=E_\alpha(t^\alpha L).
\tag{1.7}
$$
For $t=0$, both sides equal the identity map. $\square$

---

## 2. Proof of Theorem 0.1

Let $0<\alpha\le1$ and let $L$ be a bounded Lindblad generator of the form (0.1). By the classical Gorini--Kossakowski--Sudarshan--Lindblad theorem (see `sources.md`), the semigroup $e^{\tau L}$ is CPTP for every $\tau\ge0$.

Fix $t\ge0$. By Lemma 1.3,
$$
\Phi_{\alpha,t}=E_\alpha(t^\alpha L)
=\int_0^\infty e^{s t^\alpha L}\,d\nu_\alpha(s).
\tag{2.1}
$$
For each $s\ge0$, $e^{s t^\alpha L}$ is CPTP because $s t^\alpha\ge0$. The set of CPTP maps is convex: if $\Lambda_s$ are CPTP and $\mu$ is a probability measure, then $\int\Lambda_s\,d\mu(s)$ is trace preserving, and for every $m$ its Choi matrix
$$
J\!\left(\int\Lambda_s\,d\mu(s)\right)
=\int J(\Lambda_s)\,d\mu(s)
\tag{2.2}
$$
is an integral of positive semidefinite matrices, hence positive semidefinite (Choi's criterion). Therefore the integral in (2.1) is CPTP. This proves part 1 of Theorem 0.1.

For part 2, let $\rho_0$ be a density matrix and put $\rho(t)=\Phi_{\alpha,t}\rho_0$. The function $t\mapsto E_\alpha(t^\alpha L)$ is continuous on $[0,\infty)$, and $\rho(0)=\rho_0$. We check the Volterra integral equation
$$
\rho(t)=\rho_0+\frac{1}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}L\rho(s)\,ds,
\qquad t\ge0.
\tag{2.3}
$$
Indeed, inserting the series (0.5) and using the Beta integral
$$
\frac{1}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}s^{\alpha(n-1)}\,ds
=\frac{\Gamma(\alpha(n-1)+1)}{\Gamma(\alpha n+1)}\,t^{\alpha n},
\qquad n\ge1,
\tag{2.4}
$$
together with absolute convergence of the series on compact $t$-intervals, gives (2.3). The standard equivalence between the Caputo equation (0.4) and the Volterra equation (2.3) (obtained by applying the Riemann--Liouville integral of order $\alpha$ and using ${}^{C}D_{0+}^{\alpha}I_{0+}^{\alpha}f=f$ for continuous $f$, with the initial conditions encoded in (2.3)) shows that $\rho$ solves (0.4). Equivalently, one may differentiate the series term by term.

For uniqueness, suppose $\rho,\sigma$ both solve (0.4) and are continuous. Their difference $u=\rho-\sigma$ satisfies $\|u(t)\|\le C\int_0^t (t-s)^{\alpha-1}\|u(s)\|\,ds$ with $C=\|L\|/\Gamma(\alpha)$. Iterating this inequality $k$ times yields
$$
\|u(t)\|\le
\frac{\|L\|^k}{\Gamma(k\alpha)}\int_0^t (t-s)^{k\alpha-1}\|u(s)\|\,ds
\le
\frac{\|L\|^k t^{k\alpha}}{\Gamma(k\alpha+1)}
\max_{0\le s\le t}\|u(s)\|.
\tag{2.5}
$$
As $k\to\infty$ the last factor tends to $0$, so $u=0$ on $[0,t]$; for every finite $t$ this gives uniqueness.

Finally, $\rho(t)=\Phi_{\alpha,t}\rho_0$ is a density matrix because $\Phi_{\alpha,t}$ is CPTP, $\rho_0\ge0$ and $\operatorname{Tr}\rho_0=1$ imply $\rho(t)\ge0$ and $\operatorname{Tr}\rho(t)=1$. $\square$

---

## 3. The qubit amplitude-damping generator and its exact map

Fix $\gamma>0$ and an orthonormal basis $\{|0\rangle,|1\rangle\}$ of $\mathbb C^2$. Define
$$
L_\gamma(X):=VXV^*-\frac12\{V^*V,X\},
\qquad V:=\sqrt{\gamma}\,|0\rangle\langle1|.
\tag{3.1}
$$
This is a bounded Lindblad generator of the form (0.1) with $H=0$ and one jump operator. On matrix units $E_{ij}:=|i\rangle\langle j|$ its action is
$$
L_\gamma(E_{00})=0,\qquad
L_\gamma(E_{11})=\gamma(E_{00}-E_{11}),\qquad
L_\gamma(E_{01})=-\frac{\gamma}{2}E_{01},\qquad
L_\gamma(E_{10})=-\frac{\gamma}{2}E_{10}.
\tag{3.2}
$$
Indeed, $V^*V=\gamma E_{11}$, $VE_{00}=0$, $VE_{11}V^*=\gamma E_{00}$, and direct substitution yields the four formulas.

Since $L_\gamma$ is diagonal on the basis $\{E_{00},E_{11},E_{01},E_{10}\}$,
$$
E_\alpha(t^\alpha L_\gamma)(E_{00})=E_{00},\qquad
E_\alpha(t^\alpha L_\gamma)(E_{11})=q(t)E_{11}+(1-q(t))E_{00},
\tag{3.3}
$$
and
$$
E_\alpha(t^\alpha L_\gamma)(E_{01})=c(t)E_{01},\qquad
E_\alpha(t^\alpha L_\gamma)(E_{10})=c(t)E_{10},
\tag{3.4}
$$
where, with $x:=\gamma t^\alpha\ge0$,
$$
q(t):=E_\alpha(-x),\qquad
c(t):=E_\alpha(-x/2).
\tag{3.5}
$$
Thus for an arbitrary qubit matrix $\rho=\begin{pmatrix}\rho_{00}&\rho_{01}\\\rho_{10}&\rho_{11}\end{pmatrix}$,
$$
\Phi_{\alpha,t}(\rho)=
\begin{pmatrix}
\rho_{00}+(1-q(t))\rho_{11} & c(t)\rho_{01}\\
c(t)\rho_{10} & q(t)\rho_{11}
\end{pmatrix}.
\tag{3.6}
$$
Here $q(t),c(t)\in\mathbb R$ for $t\ge0$ because $E_\alpha$ has real coefficients and $x\ge0$.

---

## 4. Choi matrix criterion and proof of Theorem 0.2

For a qubit map $\Phi$, let $| \Omega\rangle=\sum_{i=0}^1|i\rangle\otimes|i\rangle$ and compute the Choi matrix
$J(\Phi)=(\mathrm{id}\otimes\Phi)(|\Omega\rangle\langle\Omega|)$ in the ordered basis $(|00\rangle,|01\rangle,|10\rangle,|11\rangle)$. Using (3.3)--(3.4),
$$
J(\Phi_{\alpha,t})=
\begin{pmatrix}
1&0&0&c\\
0&0&0&0\\
0&0&1-q&0\\
c&0&0&q
\end{pmatrix}.
\tag{4.1}
$$
Indeed, $J=\sum_{i,j}|i\rangle\langle j|\otimes\Phi(E_{ij})$, so the four entries above are
$J_{00,00}=1$, $J_{00,11}=J_{11,00}=c$, $J_{11,11}=q$ and $J_{10,10}=1-q$.

The matrix (4.1) is positive semidefinite if and only if its $2\times2$ principal block $\begin{pmatrix}1&c\\c&q\end{pmatrix}$ is positive semidefinite and $1-q\ge0$. Since the first diagonal entry is $1>0$, this is equivalent to
$$
0\le q(t)\le1,\qquad c(t)^2\le q(t).
\tag{4.2}
$$
By Choi's criterion, $\Phi_{\alpha,t}$ is completely positive (it is automatically trace preserving) if and only if (4.2) holds. For $0<\alpha\le1$, (4.2) also follows directly from Cauchy--Schwarz applied to the probability measure $\nu_\alpha$:
$$
E_\alpha(-x/2)^2
=\left(\int_0^\infty e^{-(x/2)t}\,d\nu_\alpha(t)\right)^2
\le \int_0^\infty 1\,d\nu_\alpha(t)\int_0^\infty e^{-xt}\,d\nu_\alpha(t)
=E_\alpha(-x),
$$
and $0<E_\alpha(-x)\le1$ for $x\ge0$, so (4.2) holds for this family as required by Theorem 0.1.

Now assume $1<\alpha\le2$ and $x=\gamma t^\alpha>0$. From the entire series (0.3),
$$
E_\alpha(-y)=1-\frac{y}{\Gamma(\alpha+1)}+\frac{y^2}{\Gamma(2\alpha+1)}
-\frac{y^3}{\Gamma(3\alpha+1)}+O(y^4)\qquad(y\to0).
\tag{4.3}
$$
Set $A:=\Gamma(\alpha+1)^{-1}$, $B:=\Gamma(2\alpha+1)^{-1}$, so that
$$
q(t)=E_\alpha(-x)=1-Ax+Bx^2+O(x^3),\qquad
c(t)=E_\alpha(-x/2)=1-\frac{A}{2}x+\frac{B}{4}x^2+O(x^3).
\tag{4.4}
$$
Hence
$$
\begin{aligned}
c(t)^2-q(t)
&=\left(1-\frac A2 x+\frac B4 x^2\right)^2
-\left(1-Ax+Bx^2\right)+O(x^3)\\
&=\left(\frac{A^2}{4}-\frac B2\right)x^2+O(x^3).
\end{aligned}
\tag{4.5}
$$
We now show that the coefficient is strictly positive for $\alpha>1$. Put
$$
R(\alpha):=\frac{\Gamma(2\alpha+1)}{\Gamma(\alpha+1)^2}.
\tag{4.6}
$$
Then
$$
\frac{A^2}{4}-\frac B2
=\frac{1}{4\Gamma(\alpha+1)^2}-\frac{1}{2\Gamma(2\alpha+1)}
=\frac{R(\alpha)-2}{4\Gamma(2\alpha+1)}.
\tag{4.7}
$$
By the strict monotonicity of the digamma function $\psi$ on $(0,\infty)$,
$$
\frac{d}{d\alpha}\log R(\alpha)
=2\psi(2\alpha+1)-2\psi(\alpha+1)>0
\qquad(\alpha>0),
\tag{4.8}
$$
because $2\alpha+1>\alpha+1$. Since $R(1)=\Gamma(3)/\Gamma(2)^2=2$, it follows that $R(\alpha)>2$ for every $\alpha>1$. Therefore
$$
c_2(\alpha):=\frac{A^2}{4}-\frac B2=\frac{R(\alpha)-2}{4\Gamma(2\alpha+1)}>0.
\tag{4.9}
$$
This establishes the strict sign in (0.8) and the expansion
$$
c(t)^2-q(t)=c_2(\alpha)x^2+O(x^3)>0\qquad(x\downarrow0).
\tag{4.10}
$$
Equivalently $c_2(\alpha)=\kappa(\alpha)/4$, where
$\kappa(\alpha)=\Gamma(\alpha+1)^{-2}-2\Gamma(2\alpha+1)^{-1}>0$ is the scalar coefficient appearing in the archived commutator analysis.
Thus for every $1<\alpha\le2$ there is $\delta(\alpha)>0$ such that $c(t)^2>q(t)$ for $0<x=\gamma t^\alpha\le\delta(\alpha)$. In view of (4.2), $\Phi_{\alpha,t}$ is not completely positive on that interval.

To make $\delta(\alpha)$ explicit, use the following elementary estimate. For $0<y\le\frac12$,
$$
\left|E_\alpha(-y)-\left(1-Ay+By^2\right)\right|
=\left|\sum_{k=3}^{\infty}\frac{(-y)^k}{\Gamma(\alpha k+1)}\right|
\le \frac{y^3}{\Gamma(3\alpha+1)(1-y)}
\le \frac{2y^3}{\Gamma(3\alpha+1)}.
\tag{4.11}
$$
Here we used $\Gamma(\alpha k+1)\ge\Gamma(3\alpha+1)$ for $k\ge3$: indeed $\alpha\in(1,2]$ gives $\alpha k+1\ge 3\alpha+1\ge4$, and $\Gamma$ is increasing on $[2,\infty)$ (its unique minimum lies near $1.4616$). We also used $\sum_{k\ge3}y^k\le 2y^3$ for $y\le\frac12$.

Write $P(y):=1-Ay+By^2$. For $0\le x\le\frac12$, we have $P(x/2)\in[3/4,1]$: indeed $A\le1$, so $P(x/2)\ge1-A/4\ge3/4$, and $Ax/2\ge Bx^2/4$ because $A/B=\Gamma(2\alpha+1)/\Gamma(\alpha+1)\ge1$ and $x\le1/2$. Therefore, with $R_q:=E_\alpha(-x)-P(x)$ and $R_c:=E_\alpha(-x/2)-P(x/2)$, (4.11) gives
$$
|R_q|\le\frac{2x^3}{\Gamma(3\alpha+1)},\qquad
|R_c|\le\frac{x^3}{4\Gamma(3\alpha+1)}.
\tag{4.12}
$$
Now
$$
\begin{aligned}
c(t)^2-q(t)
&=P(x/2)^2-P(x)+2P(x/2)R_c+R_c^2-R_q\\
&=\left(\frac{A^2}{4}-\frac B2\right)x^2
-\frac{AB}{4}x^3+\frac{B^2}{16}x^4
+2P(x/2)R_c+R_c^2-R_q\\
&\ge c_2(\alpha)x^2-\left(\frac{AB}{4}+\frac{5}{2\Gamma(3\alpha+1)}\right)x^3
=c_2(\alpha)x^2-K(\alpha)x^3.
\end{aligned}
\tag{4.13}
$$
Here we dropped the nonnegative terms $\frac{B^2}{16}x^4$ and $R_c^2$, used $|P(x/2)|\le1$, and bounded $|R_q|$ and $|R_c|$ by (4.12). Consequently, if
$$
0<x\le\delta(\alpha):=\min\!\left\{\frac12,\frac{c_2(\alpha)}{2K(\alpha)}\right\},
\tag{4.14}
$$
then $c_2(\alpha)x^2-K(\alpha)x^3\ge\frac12 c_2(\alpha)x^2>0$, so $c(t)^2>q(t)$. This proves the non-complete-positivity statement (0.6) and Theorem 0.2. $\square$

**Remark 4.1 (why this is genuinely dissipative).** For $L_\gamma$ the map (3.6) is not a unitary conjugation even at $\alpha=1$; it is the ordinary amplitude-damping semigroup, which is CPTP. The failure for $1<\alpha\le2$ occurs because the fractional Caputo time change makes the population factor $q=E_\alpha(-x)$ and the coherence factor $c=E_\alpha(-x/2)$ cease to satisfy the exact semigroup relation $c^2=q$ (which holds at $\alpha=1$: $e^{-x}=(e^{-x/2})^2$). The leading violation is governed by the same Gamma ratio $R(\alpha)-2$ that controls the scalar coefficient $\kappa(\alpha)$ in the archived commutator analysis, but here it obstructs complete positivity of a **non-unital** Lindblad semigroup.

---

## 5. Deterministic numerical verification

The script `verify.py` is deterministic (no random numbers) and uses high-precision `mpmath`. Its full output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`. It checks:

1. **Constants and monotonicity.** $R(1)=2$, $R(\alpha)>2$ and the exact digamma derivative $2\psi(2\alpha+1)-2\psi(\alpha+1)>0$ on a grid of $\alpha\in(1,2]$; the two expressions for $c_2(\alpha)$ in (0.8)--(0.9) agree; $c_2(\alpha)>0$, $K(\alpha)>0$, $\delta(\alpha)>0$; a table of $(\alpha,c_2,K,\delta)$ is printed.
2. **Explicit small-time bound (4.13).** For several $1<\alpha\le2$ and $x\in(0,\delta(\alpha)]$, direct high-precision evaluation of $E_\alpha(-x)$ and $E_\alpha(-x/2)$ verifies $c^2-q>0$, the lower bound $c^2-q\ge c_2x^2-Kx^3$, and the leading ratio $(c^2-q)/(c_2x^2)\to1$ as $x\downarrow0$.
3. **Choi negativity for amplitude damping.** For $1<\alpha\le2$ and grid points in the interval (0.6), the Choi matrix (4.1) constructed both from (3.6) and from the Mittag-Leffler series has a strictly negative eigenvalue; its $2\times2$ block determinant $q-c^2$ is negative. At $\alpha=2$ the exact identity $q-c^2=\cos\sqrt{x}-\frac12-\frac12\cos\sqrt{2x}<0$ (for the tested grid $0<x\le2$) is checked independently.
4. **CPTP for $0<\alpha\le1$.** For several bounded Lindblad generators (amplitude damping; a qubit generator with both Hamiltonian and two jump terms; a qutrit generator with Hamiltonian and two jump terms) and grid points $0<\alpha\le1$, $t\ge0$, the Choi matrix of the series (0.5) is checked to have all eigenvalues $\ge -10^{-11}$, trace preservation and Hermiticity are checked, and $\operatorname{Tr}J=d$ is verified. At $\alpha=1$ the series is compared with the ordinary matrix exponential of $tL$.
5. **Scalar Mittag-Leffler identities.** The series (0.3) is checked against closed forms at $\alpha=1$ ($e^z$), $\alpha=2$ ($\cosh\sqrt z$), and against the Taylor coefficients $n!/\Gamma(\alpha n+1)$ of the moment formula (1.2); the exact amplitude-damping formula (3.3)--(3.6) is compared with direct application of the series (0.5) to $L_\gamma$.

The numerical checks corroborate but do not replace the proofs of Sections 1--4.

---

## 6. Scope and limitations

* The theorem treats finite-dimensional bounded Lindblad generators on $M_d(\mathbb C)$ and the Caputo time derivative of order $0<\alpha\le2$ with the stated initial data. It does not treat infinite-dimensional or unbounded generators, space-dependent coefficients, non-Caputo (Riemann--Liouville, Marchaud--Weyl) time derivatives, or time-dependent generators.
* Theorem 0.1 establishes CPTP for every bounded Lindblad generator when $0<\alpha\le1$. Theorem 0.2 shows that no larger uniform order interval is possible over the class of all bounded Lindblad generators; it does **not** classify the full set of times or the exact order threshold for each individual generator. For instance, a depolarizing generator may remain CPTP for some $\alpha>1$ and some times; such generator-specific questions are outside this report.
* The archived commutator counterexample (`smy54xc8w/m4`) shows failure of positivity for $1<\alpha\le2$ when $H$ has at least two distinct eigenvalues. The present result is independent: it concerns dissipative Lindblad generators with $H=0$, and the obstruction is failure of complete positivity via a Choi determinant, even though the $\alpha=1$ semigroup is a legitimate CPTP amplitude-damping flow.
* No claim of literature priority is made. Classical and archived inputs are separated from the new results in `sources.md`.
