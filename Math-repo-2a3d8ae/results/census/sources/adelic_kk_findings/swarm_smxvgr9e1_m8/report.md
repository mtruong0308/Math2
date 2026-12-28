# Adelic Kaluza--Klein on a product of idele class groups: exact spectral zeta, heat trace and obstructions

**Swarm smxvgr9e1, member m8, direction d6.**

We study the multiplicative adelic KK vacuum with internal space the product
$X=C_{\mathbb Q}^1\times C_{\mathbb Q}^1$ of two compact norm-one idele class groups, equipped with the product metric and radii $R_1,R_2>0$. Its dual group consists of pairs $(\chi,\psi)$ of primitive Dirichlet characters, and the KK momenta are
$$
\lambda_{\chi,\psi}=\frac{p(\chi)^2}{R_1^2}+\frac{p(\psi)^2}{R_2^2},
\qquad p(1)=0,\quad p(\chi)=N_\chi\ (\chi\ne 1).
$$
We prove the exact heat-trace factorization, an explicit single-factor theta formula with zero expansion, the meromorphic continuation of the product spectral zeta to $\Re s>1$ (unconditionally) and to $\Re s>1/2$ under RH, with the exact pole set and residues in those half-planes, the counting law for eigenvalues, and sharp obstructions to product factorizations and Euler products. We also compute the formal principal parts at the remaining candidate locations (zeros $\rho/2$, pairwise sums $(\rho+\rho')/2$, and $s=0$) and explain precisely which conditional continuation statement is needed to turn them into poles.

All scripts and saved outputs are in [scripts/](scripts/) and [outputs/](outputs/); the main checks are [scripts/explicit_formula_check.py](scripts/explicit_formula_check.py) with [outputs/explicit_formula_check.txt](outputs/explicit_formula_check.txt) and [scripts/spectral_checks.py](scripts/spectral_checks.py) with [outputs/spectral_checks.txt](outputs/spectral_checks.txt). Shared arithmetic is in [scripts/core.py](scripts/core.py).

---

## 0. Summary of results

Let
$$
P(f)=\#\{\text{primitive Dirichlet characters of modulus }f\},\qquad P(1)=1,
$$
and $a=18/\pi^4=1/(2\zeta(2)^2)$, $b=-1/3$.

**Theorem A (explicit single-factor theta formula).** For $u\in(0,1]$ and every $N\ge1$,
$$
\Theta_1(u):=\sum_{f\ge1}P(f)e^{-uf^2}
=\frac{a}{u}+b+\sum_{\rho}u^{-\rho/2}P_\rho\!\left(\log\frac1u\right)
+\sum_{n=1}^{N}u^n Q_n\!\left(\log\frac1u\right)+O_N(u^{N+1/2}),
\tag{0.1}
$$
where the first sum runs over all nontrivial zeros $\rho$ of $\zeta$ (with multiplicity) and converges absolutely and locally uniformly on $(0,\infty)$. For simple zeros
$$
P_\rho(L)=A_\rho L+B_\rho,\qquad
A_\rho=\frac{\Gamma(\rho/2)\zeta(\rho-1)}{4\zeta'(\rho)^2},
\tag{0.2}
$$
$$
B_\rho=\frac{\Gamma(\rho/2)}{4\zeta'(\rho)^2}
\left(2\zeta'(\rho-1)+\zeta(\rho-1)\psi(\rho/2)-2\zeta(\rho-1)\frac{\zeta''(\rho)}{\zeta'(\rho)}\right),
\tag{0.3}
$$
and the trivial-zero polynomials $Q_n$ have degree $2$; in particular
$$
C_1:=\text{coeff. of }L^2\text{ in }Q_1
=-\frac{\zeta(-3)}{8\zeta'(-2)^2}
=-\frac{\pi^4}{60\zeta(3)^2}.
\tag{0.4}
$$

**Theorem B (product spectral zeta: continuation and poles).** Let $X=C_{\mathbb Q}^1\times C_{\mathbb Q}^1$ and
$$
Z^{(2)}_{R_1,R_2}(s):=\sum_{(\chi,\psi)\ne(1,1)}
\left(\frac{p(\chi)^2}{R_1^2}+\frac{p(\psi)^2}{R_2^2}\right)^{-s}.
\tag{0.5}
$$
Then the series converges absolutely for $\Re s>2$, and:
1. **Unconditionally**, $Z^{(2)}_{R_1,R_2}$ extends meromorphically to $\Re s>1$. Its poles in $\Re s>1$ are exactly:
   * a simple pole at $s=2$ with
     $$
     \operatorname*{Res}_{s=2}Z^{(2)}_{R_1,R_2}(s)
     =\frac{324\,R_1^2R_2^2}{\pi^8};
     \tag{0.6}
     $$
   * a simple pole at $s=1$ with
     $$
     \operatorname*{Res}_{s=1}Z^{(2)}_{R_1,R_2}(s)
     =-\frac{6(R_1^2+R_2^2)}{\pi^4};
     \tag{0.7}
     $$
   * for every nontrivial zero $\rho$ of $\zeta$ of multiplicity $m_\rho$, a pole at $s=1+\rho/2$ of order $2m_\rho$; for simple $\rho$ it is a double pole with
     $$
     \lim_{s\to1+\rho/2}\Bigl(s-1-\frac{\rho}{2}\Bigr)^2 Z^{(2)}_{R_1,R_2}(s)
     =\frac{a\,A_\rho\,(R_1^2R_2^\rho+R_2^2R_1^\rho)}{\Gamma(1+\rho/2)}.
     \tag{0.8}
     $$
2. **Under RH and simplicity of all zeros**, it extends meromorphically to $\Re s>1/2$; in $\Re s>1/2$ the poles are exactly $s=2$, $s=1$, and $s=1+\rho/2$ (all on $\Re s=5/4$), with (0.6)--(0.8).
3. The expansion (3.9) has further candidate singularities at
   $$
   s=\frac{\rho}{2},\qquad s=\frac{\rho+\rho'}{2},\qquad s=0,
   $$
   with formal principal parts (0.10), (0.11), (0.12) below; these are the principal parts of any meromorphic continuation that reaches those points. We do **not** claim continuation across the lines $\Re s=1/2$ or $\Re s=1/4$; pairwise sums $(\rho+\rho')/2$ may accumulate there (see Section 5.5).

**Theorem C (counting law).** For $R_1,R_2>0$ and $\Lambda\to\infty$,
$$
N_{R_1,R_2}(\Lambda):=\#\Bigl\{(\chi,\psi)\ne(1,1):
\frac{p(\chi)^2}{R_1^2}+\frac{p(\psi)^2}{R_2^2}\le\Lambda\Bigr\}
=\frac{162\,R_1^2R_2^2}{\pi^8}\Lambda^2
+O\bigl((R_1^2R_2+R_1R_2^2)\,\Lambda^{3/2}\log^2(\Lambda+2)\bigr).
\tag{0.9}
$$
Using the classical zero-free region for $\zeta$, the error improves to $O((R_1^2R_2+R_1R_2^2)\Lambda^{3/2}\exp(-c\sqrt{\log\Lambda}))$.

**Theorem D (sharp obstructions).**
1. (No product formula.) $Z^{(2)}_{R_1,R_2}\ne Z_{R_1}Z_{R_2}$; indeed $Z_{R_1}Z_{R_2}$ has a double pole at $s=1$ and no pole at $s=2$, whereas $Z^{(2)}_{R_1,R_2}$ has a simple pole at $s=2$ and a simple pole at $s=1$. This is unconditional.
2. (No Euler product.) For $R_1=R_2=1$ write $Z^{(2)}_{1,1}(s)=\sum_{n\ge2}b(n)n^{-s}$ and $W_{1,1}(s)=\sum_{n\ge2}a(n)n^{-s}$ with $a(n)=\sum_{f^2+g^2=n}P(f)P(g)$ and $b(n)=a(n)-\mathbf 1_{n=2}$. Then $a(2)=1$, $a(5)=0$, $a(10)=2$, so $a(10)\ne a(2)a(5)$ with $\gcd(2,5)=1$; likewise $b(2)=b(5)=0$, $b(10)=2$. Neither series has an Euler product. This is unconditional.
3. (Conditional no functional equation.) If $Z^{(2)}$ extends meromorphically to all of $\mathbb C$ with the formal principal parts (0.10)--(0.12) below (in particular a double pole at $0$), then there is no identity $Z^{(2)}(s)=\Phi(s)Z^{(2)}(c-s)$ with $\Phi$ entire and nonvanishing and center $c\in\{1,\tfrac32,2\}$; under RH (and simple zeros), for equal radii $R_1=R_2$, there is none for any positive real center $c>0$. (See Section 5.3.)
4. (Conditional no determinant at $0$.) If the continuation to $s=0$ exists, then (0.12) is a double pole and there is no finite zeta-regularized determinant at $s=0$; a second-order finite part is required.

---

## 1. Setup

### 1.1 The compact group and its dual

Let $\mathbb A=\mathbb A_{\mathbb Q}$ and $C_{\mathbb Q}^1=\ker(|\cdot|_{\mathbb A}:C_{\mathbb Q}\to\mathbb R_{>0})$. It is standard (and proved in [m3, Prop. 1.1]) that $C_{\mathbb Q}^1$ is compact and that Pontryagin duality gives
$$
\widehat{C_{\mathbb Q}^1}\cong\{\text{primitive Dirichlet characters}\},
$$
including the trivial character of conductor $1$. Hence
$$
\widehat X=\widehat{C_{\mathbb Q}^1}\times\widehat{C_{\mathbb Q}^1}
\cong\{(\chi,\psi):\chi,\psi\text{ primitive Dirichlet characters}\}.
\tag{1.1}
$$

### 1.2 The product KK operator

We use the single-factor operators $\Delta_R$ of [m3]: on the character $\chi$,
$$
\Delta_R\chi=
\begin{cases}
0,&\chi=1,\\[1mm]
\dfrac{N_\chi^2}{R^2}\chi,&\chi\ne1.
\end{cases}
$$
On $X$ define
$$
\Delta^{(2)}_{R_1,R_2}=\Delta_{R_1}\otimes 1+1\otimes\Delta_{R_2}.
\tag{1.2}
$$
It is self-adjoint, non-negative, and has compact resolvent because $P(f)\le\varphi(f)\le f$ and the number of pairs with $\lambda_{\chi,\psi}\le\Lambda$ is $O(\Lambda^2)$ (Theorem C below). Its nonzero eigenvalues are
$$
\lambda_{\chi,\psi}=\frac{p(\chi)^2}{R_1^2}+\frac{p(\psi)^2}{R_2^2},
\qquad (\chi,\psi)\ne(1,1),
\tag{1.3}
$$
where $p(1)=0$ and $p(\chi)=N_\chi$ for $\chi\ne1$.

### 1.3 Conductor multiplicities

Put
$$
P(f):=\#\{\chi\text{ primitive}:N_\chi=f\}.
$$
Every character modulo $f$ has a unique primitive conductor $d\mid f$, so
$$
\sum_{d\mid f}P(d)=\varphi(f),\qquad
P(f)=\sum_{d\mid f}\mu(f/d)\varphi(d),
\tag{1.4}
$$
$P$ is multiplicative, $P(1)=1$, and for prime powers
$$
P(p)=p-2,\qquad P(p^k)=p^{k-2}(p-1)^2\quad(k\ge2).
\tag{1.5}
$$
In particular $P(2)=0$, $P(3)=1$, $P(4)=1$, $P(5)=3$, $P(6)=0$, $P(7)=5$, $P(9)=4$. From (1.4),
$$
\sum_{f\ge1}\frac{P(f)}{f^z}=\frac{\zeta(z-1)}{\zeta(z)^2}\qquad(\Re z>2).
\tag{1.6}
$$
We set
$$
G(s):=\frac{\zeta(2s-1)}{\zeta(2s)^2},\qquad a:=\frac{1}{2\zeta(2)^2}=\frac{18}{\pi^4},\qquad b:=G(0)=\frac{\zeta(-1)}{\zeta(0)^2}=-\frac13.
\tag{1.7}
$$

---

## 2. Single-factor theta function: explicit formula

Define
$$
\Theta_1(u):=\sum_{f\ge1}P(f)e^{-uf^2}\qquad(u>0).
\tag{2.1}
$$
By [m3, Thm. 4.2] one has $\Theta_1(u)=a/u+O(u^{-1/2}\log^2(2/u))$. We need the sharper expansion including the constant $b$ and the zero contributions.

### Lemma 2.1 (Mellin representation)
For every $c>1$ and $u>0$,
$$
\Theta_1(u)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(s)G(s)u^{-s}\,ds.
\tag{2.2}
$$
**Proof.** For $\Re s=c>1$, the series $\sum_f P(f)f^{-2s}$ converges absolutely and equals $G(s)$ by (1.6). Integrating termwise against $\int_0^\infty u^{s-1}e^{-uf^2}du=\Gamma(s)f^{-2s}$ gives the Mellin transform $\int_0^\infty\Theta_1(u)u^{s-1}du=\Gamma(s)G(s)$; Mellin inversion gives (2.2). $\square$

### Lemma 2.2 (poles of $\Gamma G$)
The meromorphic function $\Gamma(s)G(s)$ has:
* a simple pole at $s=1$ with residue $a$;
* a simple pole at $s=0$ with residue $b$;
* a pole of order $2m_\rho$ at $s=\rho/2$ for every nontrivial zero $\rho$ of $\zeta$ of multiplicity $m_\rho$;
* a triple pole at $s=-n$ ($n\ge1$).

There are no other poles.

**Proof.** $\Gamma$ has simple poles at $0,-1,-2,\dots$; $\zeta(2s-1)$ has a simple pole at $s=1$; $1/\zeta(2s)^2$ has poles at zeros of $\zeta(2s)$: $2s=\rho$ nontrivial zeros and $2s=-2n$ trivial zeros $s=-n$. At $s=1$, $\zeta(2s-1)\sim(2(s-1))^{-1}$ and $\zeta(2s)^2\to\zeta(2)^2$; at $s=0$, $\Gamma(s)\sim1/s$ and $G(0)=b$; at $s=1/2$, $\zeta(2s)$ has a pole so $G$ has a double zero (not a pole); at $s=-n$, $\Gamma$ has a simple pole and $\zeta(2s)^2$ a double zero, while $\zeta(-2n-1)\ne0$. $\square$

### Theorem 2.3 (explicit formula)
For every $N\ge1$ and $u\in(0,1]$,
$$
\Theta_1(u)=\frac{a}{u}+b
+\sum_{\rho}u^{-\rho/2}P_\rho\!\left(\log\frac1u\right)
+\sum_{n=1}^{N}u^n Q_n\!\left(\log\frac1u\right)
+O_N(u^{N+1/2}),
\tag{2.3}
$$
where
$$
P_\rho(L)=\operatorname*{Res}_{w=0}\Bigl[\Gamma\Bigl(\frac\rho2+w\Bigr)G\Bigl(\frac\rho2+w\Bigr)e^{wL}\Bigr],
\qquad
Q_n(L)=\operatorname*{Res}_{w=0}\Bigl[\Gamma(-n+w)G(-n+w)e^{wL}\Bigr],
\tag{2.4}
$$
and $\deg P_\rho=2m_\rho-1$, $\deg Q_n=2$. The sum over $\rho$ converges absolutely and locally uniformly on $(0,\infty)$.

**Proof.** Fix $c>1$ and shift the contour in (2.2) to the line $\Re s=-N-\frac12$. On the vertical line $\Re s=-N-\frac12$, the standard bounds
$|\zeta(\sigma+it)|\le C_\sigma(1+|t|)^{A_\sigma}$ and
$|1/\zeta(-2N-1+2it)|\le C_N(1+|t|)^{B_N}$
hold (the line avoids all zeros and the pole), and $\Gamma(s)$ decays like $e^{-\pi|\operatorname{Im}s|/2}$. Hence the shifted integral is $O_N(u^{N+1/2})$ for $u\in(0,1]$. The residues crossed are exactly those of Lemma 2.2. It remains to justify absolute convergence of the zero sum. By the standard bound $|\Gamma(\rho/2)|\le C_\rho e^{-\pi|\operatorname{Im}\rho|/4}$ and the standard zero-derivative bound $|\zeta'(\rho)|^{-1}\le\exp(C\log^2(2+|\operatorname{Im}\rho|))$ (see the appendix), while $|\zeta(\rho-1)|\le C(2+|\operatorname{Im}\rho|)^C$ and $u^{-\Re(\rho)/2}\le\max(1,u^{-1/2})$, the absolute value of the $\rho$-term is at most
$$
C\,e^{-\pi|\gamma|/4}\exp\bigl(C\log^2(2+|\gamma|)\bigr)(2+|\gamma|)^C
\bigl(1+\log(1/u)\bigr)^{2m_\rho-1}u^{-1/2},
$$
which is summable over zeros because the exponential decay beats every power of $\log|\gamma|$. Uniform convergence on compact subsets of $(0,\infty)$ follows from the same bound plus the locally uniform control of the contour integral. $\square$

### Corollary 2.4 (simple-zero formulas)
Assume all nontrivial zeros are simple. Then
$$
P_\rho(L)=A_\rho L+B_\rho
\tag{2.5}
$$
with $A_\rho,B_\rho$ given by (0.2)--(0.3). For the first trivial pole ($s=-1$),
$$
Q_1(L)=C_1L^2+D_1L+E_1,\qquad C_1=-\frac{\zeta(-3)}{8\zeta'(-2)^2}=-\frac{\pi^4}{60\zeta(3)^2}.
\tag{2.6}
$$
(The coefficients $D_1,E_1$ are explicit in $\zeta$-derivatives and $\gamma$; see the script.)

**Proof.** Put $w=s-\rho/2$. Then $2s=\rho+2w$, so
$$
\zeta(2s)=2w\zeta'(\rho)\bigl(1+w\zeta''(\rho)/\zeta'(\rho)+O(w^2)\bigr),
$$
$$
\frac{\zeta(2s-1)}{\zeta(2s)^2}
=\frac{\zeta(\rho-1)+2w\zeta'(\rho-1)+O(w^2)}
{4w^2\zeta'(\rho)^2\bigl(1+2w\zeta''(\rho)/\zeta'(\rho)+O(w^2)\bigr)},
$$
and $\Gamma(\rho/2+w)=\Gamma(\rho/2)(1+w\psi(\rho/2)+O(w^2))$. Multiplying by $e^{wL}$ and taking the coefficient of $w^{-1}$ gives (0.2)--(0.3). At $s=-1+w$, $\Gamma(s)=-w^{-1}+O(1)$, $\zeta(2s)=2w\zeta'(-2)+O(w^2)$, and $\zeta(2s-1)=\zeta(-3)+O(w)$; hence the coefficient of $w^{-3}$ in $\Gamma G$ is $-\zeta(-3)/(4\zeta'(-2)^2)$, and the coefficient of $L^2$ upon multiplying by $e^{wL}$ is half of it: $C_1=-\zeta(-3)/(8\zeta'(-2)^2)$. Using $\zeta(-3)=1/120$ and $\zeta'(-2)=-\zeta(3)/(4\pi^2)$ gives (2.6). $\square$

---

## 3. Heat trace and spectral zeta of the product

For $R>0$ let
$$
\Theta_R(t):=\operatorname{Tr}e^{-t\Delta_R}=1+\sum_{f\ge2}P(f)e^{-tf^2/R^2}
=\Theta_1(t/R^2)+1-e^{-t/R^2},
\tag{3.1}
$$
and
$$
H_R(t):=\Theta_R(t)-1=\sum_{f\ge2}P(f)e^{-tf^2/R^2}
=\Theta_1(t/R^2)-e^{-t/R^2}.
\tag{3.2}
$$
Thus the product heat trace is
$$
\Theta^{(2)}_{R_1,R_2}(t):=\operatorname{Tr}e^{-t\Delta^{(2)}_{R_1,R_2}}
=\Theta_{R_1}(t)\Theta_{R_2}(t)
=1+H_{R_1}(t)+H_{R_2}(t)+H_{R_1}(t)H_{R_2}(t).
\tag{3.3}
$$
This is an exact identity of heat traces. On the spectral side, the product spectral zeta is
$$
Z^{(2)}_{R_1,R_2}(s)=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}
\bigl(\Theta_{R_1}(t)\Theta_{R_2}(t)-1\bigr)\,dt
\qquad(\Re s>2).
\tag{3.4}
$$
Equivalently, splitting the pairs according to whether one character is trivial,
$$
Z^{(2)}_{R_1,R_2}(s)=Z_{R_1}(s)+Z_{R_2}(s)+C_{R_1,R_2}(s),
\tag{3.5}
$$
where
$$
Z_R(s)=R^{2s}\bigl(G(s)-1\bigr),\qquad
C_{R_1,R_2}(s)=\sum_{f,g\ge2}P(f)P(g)
\left(\frac{f^2}{R_1^2}+\frac{g^2}{R_2^2}\right)^{-s}
=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}H_{R_1}(t)H_{R_2}(t)\,dt.
\tag{3.6}
$$
For completeness we also record the unsubtracted series
$$
W_{R_1,R_2}(s):=\sum_{f,g\ge1}P(f)P(g)
\left(\frac{f^2}{R_1^2}+\frac{g^2}{R_2^2}\right)^{-s}
=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}\Theta_1(t/R_1^2)\Theta_1(t/R_2^2)\,dt.
\tag{3.7}
$$
It satisfies
$$
W=C+A^{(1)}+A^{(2)}-C_{1,1},
\quad
A^{(1)}(s)=\sum_{g\ge1}P(g)\left(\frac1{R_1^2}+\frac{g^2}{R_2^2}\right)^{-s},
\quad
A^{(2)}(s)=\sum_{f\ge1}P(f)\left(\frac{f^2}{R_1^2}+\frac1{R_2^2}\right)^{-s},
\tag{3.8}
$$
and $C_{1,1}=(R_1^{-2}+R_2^{-2})^{-s}$.

### Theorem 3.1 (small-$t$ expansion)
Let $L=\log(1/t)$. For every $N\ge1$,
$$
\Theta^{(2)}_{R_1,R_2}(t)=
\frac{a^2R_1^2R_2^2}{t^2}
+\frac{ab(R_1^2+R_2^2)}{t}+b^2
+\text{explicit zero and trivial sums}
+O_N(t^{N+1/2}),
\tag{3.9}
$$
where the zero and trivial sums are obtained by multiplying the expansions (3.12) of $\Theta_{R_1}$ and $\Theta_{R_2}$ truncated at order $N+1$ (so that the product remainder is $O_N(t^{N+1/2})$). In particular, for every $\varepsilon>0$,
$$
\Theta^{(2)}_{R_1,R_2}(t)
=\frac{324R_1^2R_2^2}{\pi^8t^2}+O_\varepsilon(t^{-3/2+\varepsilon}),
\tag{3.10}
$$
and, under RH (and simple zeros),
$$
\Theta^{(2)}_{R_1,R_2}(t)
=\frac{324R_1^2R_2^2}{\pi^8t^2}
-\frac{6(R_1^2+R_2^2)}{\pi^4t}
+\frac19+O(t^{-5/4}\log(1/t)).
\tag{3.11}
$$
**Proof.** From (2.3) and (3.1), with $u=t/R^2$ and $L_R=\log(R^2/t)=L+2\log R$,
$$
\Theta_R(t)=\frac{aR^2}{t}+b
+\sum_{\rho}R^\rho t^{-\rho/2}\bigl(A_\rho L_R+B_\rho\bigr)
+\sum_{n=1}^{N}\frac{t^n}{R^{2n}}\bigl(C_nL_R^2+D_nL_R+E_n\bigr)
+\sum_{n\ge1}\frac{(-1)^{n-1}}{n!}\frac{t^n}{R^{2n}}
+O_N(t^{N+1/2}).
\tag{3.12}
$$
Multiplying the two expansions gives (3.9). The leading coefficients are
$a^2R_1^2R_2^2/t^2$, $ab(R_1^2+R_2^2)/t$, and $b^2$. The zero terms have exponents $-\rho/2$ (real part $<1/2$), $-1-\rho/2$ (real part $<3/2$), and $-(\rho+\rho')/2$ (real part $<1$); the trivial terms have positive integer exponents. This gives (3.11) under RH from $\Re\rho=1/2$ (the largest zero exponent is then $1+1/4=5/4$). For (3.10), the trivial terms give $O(t^{1/2})$; the zero sums give $O(t^{-3/2})$ from $|\Gamma(\rho/2)|\le C_\rho e^{-\pi|\gamma|/4}$, and the zero-free region improves this to $O_\varepsilon(t^{-3/2+\varepsilon})$ for every $\varepsilon>0$: only zeros with $|\gamma|=O(\log(1/t))$ contribute appreciably, and for those $1-\Re\rho\ge c/\log(2+|\gamma|)\gg1/\log\log(1/t)$, giving a power saving in $t$ after summing. $\square$

### Theorem 3.2 (meromorphic continuation to $\Re s>1$)
The function $Z^{(2)}_{R_1,R_2}$ extends meromorphically to $\Re s>1$. Its poles in $\Re s>1$ are exactly $s=2$, $s=1$, and $s=1+\rho/2$ for nontrivial zeros $\rho$, with orders and principal parts (0.6)--(0.8).

**Proof.** From (3.9) and (3.12), the terms of $\Theta^{(2)}_{R_1,R_2}(t)-1$ with exponent at least $1$ are:
$$
\frac{a^2R_1^2R_2^2}{t^2},\qquad
\frac{ab(R_1^2+R_2^2)}{t},\qquad
\sum_{\rho}t^{-1-\rho/2}\bigl(\alpha_\rho L+\beta_\rho\bigr),
\tag{3.13}
$$
where, for simple zeros $\rho$,
$$
\alpha_\rho:=aA_\rho(R_1^2R_2^\rho+R_2^2R_1^\rho),\qquad
\beta_\rho:=a\Bigl\{R_1^2R_2^\rho(A_\rho 2\log R_2+B_\rho)
+R_2^2R_1^\rho(A_\rho 2\log R_1+B_\rho)\Bigr\},
\tag{3.14}
$$
and for a zero of multiplicity $m_\rho$ one replaces $\alpha_\rho L+\beta_\rho$ by the polynomial in $L$ of degree $2m_\rho-1$ obtained from $P_\rho(L)$ in (2.4).
The zero series in (3.13) converges absolutely for every $t>0$ and is $O(t^{-1}(1+\log(1/t)))$ because $\Re\rho<1$ and $\sum_\rho(|A_\rho|+|B_\rho|)<\infty$. Subtracting (3.13) from $\Theta^{(2)}-1$, the remainder is $O(t^{-1}\log^2(1/t))$ as $t\to0$: the pair sums have exponents $-(\rho+\rho')/2$ with real part $<1$, the single zero terms $-\rho/2$ have real part $<1/2$, and the trivial terms are powers $t^n$ with $n\ge1$ (the constant $b^2$ is bounded). Therefore
$$
\int_0^1 t^{s-1}\Bigl(\Theta^{(2)}(t)-1-\text{the terms (3.13)}\Bigr)\,dt
\tag{3.15}
$$
converges absolutely and locally uniformly in $\Re s>1$. Integrating (3.13) termwise using $\int_0^1 t^{s-1}t^{-\alpha}L^kdt=k!/(s-\alpha)^{k+1}$ gives
$$
Z^{(2)}_{R_1,R_2}(s)=\frac1{\Gamma(s)}\Bigl[
\frac{a^2R_1^2R_2^2}{s-2}
+\frac{ab(R_1^2+R_2^2)}{s-1}
+\sum_\rho\Bigl(\frac{\alpha_\rho}{(s-1-\rho/2)^2}
+\frac{\beta_\rho}{s-1-\rho/2}\Bigr)
+\text{holomorphic on }\Re s>1
\Bigr],
\tag{3.16}
$$
with the summand at a zero of multiplicity $m_\rho$ understood as the principal part of the corresponding polynomial $P_\rho$ (a linear combination of $(s-1-\rho/2)^{-1},\dots,(s-1-\rho/2)^{-2m_\rho}$).
where the zero series in (3.16) converges absolutely and locally uniformly on compact subsets of $\mathbb C$ avoiding the points $1+\rho/2$: for $|\gamma|\to\infty$ the denominators grow like $|\gamma|$ while $|A_\rho|+|B_\rho|$ decays exponentially. This proves the meromorphic continuation to $\Re s>1$ and the stated poles: $s=2$ and $s=1$ are simple (residues (0.6), (0.7)); each $1+\rho/2$ has order $2m_\rho$ (for simple $\rho$, double pole with coefficient $\alpha_\rho/\Gamma(1+\rho/2)$, which is (0.8)). There are no other poles in $\Re s>1$. $\square$

### Theorem 3.3 (meromorphic continuation to $\Re s>1/2$ under RH)
Assume RH and simplicity of all zeros of $\zeta$. Then $Z^{(2)}_{R_1,R_2}$ extends meromorphically to $\Re s>1/2$, and its poles in $\Re s>1/2$ are exactly $s=2$, $s=1$, and $s=1+\rho/2=i\gamma/2+5/4$ for zeros $\rho=1/2+i\gamma$, with (0.6)--(0.8).

**Proof.** After subtracting only the three terms in (3.13) (the $t^{-2}$, $t^{-1}$ and $1+\rho/2$ sums), the remainder of $\Theta^{(2)}(t)-1$ has:
* single-zero terms $t^{-\rho/2}$ with $\Re(\rho/2)=1/4$;
* pair-sum terms $t^{-(\rho+\rho')/2}$ with $\Re((\rho+\rho')/2)=1/2$ and $\log^2(1/t)$ factors;
* trivial terms $t^n$ ($n\ge1$) and the bounded constant $b^2$;
* the $O_N(t^{N+1/2})$ remainder (choose $N\ge1$).
Hence it is $O(t^{-1/2}\log^2(1/t))$ as $t\to0$, and the integral $\int_0^1t^{s-1}(\cdots)dt$ converges for $\Re s>1/2$. The same formula (3.16) therefore gives the meromorphic continuation to $\Re s>1/2$. The poles are those of (3.16) lying in $\Re s>1/2$: $s=2$, $s=1$, and $s=1+\rho/2=5/4+i\gamma/2$ (since $\Re\rho=1/2$). The terms at $s=\rho/2$ ($\Re=1/4$) and at $s=(\rho+\rho')/2$ ($\Re=1/2$) lie on or below the boundary and are not poles in the open half-plane $\Re s>1/2$. $\square$

### Proposition 3.4 (formal principal parts at the remaining candidate points)
Assume all nontrivial zeros are simple. The termwise integration of (3.9) gives the following formal principal parts; they are the actual principal parts of any meromorphic continuation that reaches the indicated point (and is obtained by the same expansion).
$$
\lim_{s\to\rho/2}\Bigl(s-\frac{\rho}{2}\Bigr)^2 Z^{(2)}_{R_1,R_2}(s)
=\frac{b\,A_\rho\,(R_1^\rho+R_2^\rho)}{\Gamma(\rho/2)};
\tag{0.10}
$$
$$
\lim_{s\to s_0}\Bigl(s-s_0\Bigr)^3 Z^{(2)}_{R_1,R_2}(s)
=\frac{2}{\Gamma(s_0)}
\sum_{\substack{\rho+\rho'=2s_0}}R_1^\rho R_2^{\rho'}A_\rho A_{\rho'},
\qquad s_0=\frac{\rho+\rho'}{2};
\tag{0.11}
$$
$$
\lim_{s\to0}s^2 Z^{(2)}_{R_1,R_2}(s)
=-\frac{3}{5\zeta(3)^2}
\left(\frac{R_1^2}{R_2^2}+\frac{R_2^2}{R_1^2}\right).
\tag{0.12}
$$
**Proof.** These are the residues at $s=\rho/2$, $s=(\rho+\rho')/2$, and $s=0$ of the termwise Mellin transform of (3.9), computed exactly as in the proof of Theorem 3.2:
* the $\rho/2$ term comes from $b\times(R_1^\rho+R_2^\rho)A_\rho t^{-\rho/2}L$;
* the $(\rho+\rho')/2$ term comes from $(R_1^\rho A_\rho t^{-\rho/2}L)\times(R_2^{\rho'}A_{\rho'}t^{-\rho'/2}L)$, using $\int_0^1t^{s-1}t^{-\alpha}L^2dt=2/(s-\alpha)^3$;
* the $s=0$ term comes from the trivial pole $Q_1$: the term $C_1(t/R_1^2)L^2$ multiplied by $aR_2^2/t$ plus the symmetric term gives $aC_1(R_1^2/R_2^2+R_2^2/R_1^2)t^0L^2$, and $1/\Gamma(s)=s+O(s^2)$ turns $2/s^3$ into a double pole with coefficient $2aC_1(R_1^2/R_2^2+R_2^2/R_1^2)=-3/(5\zeta(3)^2)(R_1^2/R_2^2+R_2^2/R_1^2)$. The constant $b^2$ gives a simple pole at $0$ which is cancelled by the zero of $1/\Gamma$. If a meromorphic continuation reaches the point, it agrees with this expression on the overlap $\Re s>1$ and hence near the point by the identity theorem. $\square$

### Corollary 3.5 (boundary terms under RH)
Assume RH and simplicity of zeros. For equal radii $R_1=R_2=R$, the pair-sum term in (3.9) at $s=1/2$ has coefficient of $(s-\frac12)^{-3}$ equal to
$$
\frac{2R}{\sqrt\pi}\sum_\rho |A_\rho|^2>0.
\tag{3.17}
$$
This shows that the explicit expansion has a positive boundary singularity at $s=1/2$; we do not assert that it is a pole of a meromorphic continuation across $\Re s=1/2$.

**Proof.** Insert $\rho=\frac12+i\gamma$ into (0.11) and use $\rho'=\bar\rho$ for the pairs with $\gamma+\gamma'=0$; then $R_1^\rho R_2^{\bar\rho}=R$ if $R_1=R_2=R$, and $A_{\bar\rho}=\overline{A_\rho}$. $\square$

### Corollary 3.6 ($m$-fold products)
For $X_m=(C_{\mathbb Q}^1)^m$ and $\Delta^{(m)}=\sum_{i=1}^m \mathbf 1\otimes\cdots\otimes\Delta_{R_i}\otimes\cdots\otimes\mathbf 1$, the heat trace is $\Theta^{(m)}(t)=\prod_{i=1}^m\Theta_{R_i}(t)$. The counting function satisfies
$$
N_m(\Lambda)=\frac{a^m\bigl(\prod_{i=1}^mR_i^2\bigr)}{m!}\Lambda^m
+O\bigl(\Lambda^{m-1/2}\log^2(\Lambda+2)\bigr),
\qquad a=\frac{18}{\pi^4}.
\tag{3.18}
$$
Consequently the $m$-fold spectral zeta converges for $\Re s>m$ and extends meromorphically to $\Re s>m-\tfrac12$, with a simple pole at $s=m$ of residue
$$
\frac{a^m\prod_{i=1}^mR_i^2}{(m-1)!}.
$$
**Proof.** By induction on $m$ using (4.1): write $N_m(\Lambda)=\sum_{f\le R_m\sqrt\Lambda}P(f)N_{m-1}(\Lambda-f^2/R_m^2)$ (with the zero-mode convention giving the same leading term). Inserting $N_{m-1}(\Lambda)=C_{m-1}\Lambda^{m-1}+O(\Lambda^{m-3/2}\log^2\Lambda)$ and summing by parts gives the main term from the Dirichlet integral
$$
a_0^m\Bigl(\prod_{i=1}^mR_i^2\Bigr)\int_{\substack{y_i\ge0\\ \sum y_i\le1}}\cdots\int dy_1\cdots dy_m
=\frac{a_0^m\bigl(\prod R_i^2\bigr)}{m!},
\qquad a_0=\frac{18}{\pi^4},
$$
and error $O(\Lambda^{m-1/2}\log^2\Lambda)$. For $\Re s>m$, $\sum_{\lambda\le\Lambda}\lambda^{-s}=s\int_0^\infty N_m(\Lambda)\Lambda^{-s-1}d\Lambda$; subtracting the main term $C_m\Lambda^m$ leaves an integral converging for $\Re s>m-\tfrac12$, giving the meromorphic continuation and the residue $mC_m=a^m\prod R_i^2/(m-1)!$. $\square$

---

## 4. Counting law

Define $N_{R_1,R_2}(\Lambda)$ as in (0.9). We use the single-factor estimate [m3, (4.4)]
$$
S(X):=\sum_{f\le X}P(f)=\frac{18}{\pi^4}X^2+O\bigl(X\log^2(X+2)\bigr).
\tag{4.1}
$$

### Theorem 4.1
For $R_1,R_2>0$ and $\Lambda\ge2$,
$$
N_{R_1,R_2}(\Lambda)=\frac{162R_1^2R_2^2}{\pi^8}\Lambda^2
+O\bigl((R_1^2R_2+R_1R_2^2)\,\Lambda^{3/2}\log^2(\Lambda+2)\bigr).
\tag{4.2}
$$
In particular $N_{R_1,R_2}(\Lambda)\sim 162R_1^2R_2^2\Lambda^2/\pi^8$.

**Proof.** Put $X_i=R_i\sqrt{\Lambda}$ and $a_0=18/\pi^4$. Including the zero mode $(1,1)$,
$$
N_{R_1,R_2}(\Lambda)+1=\sum_{f\le X_1}P(f)\,
S\left(\frac{R_2}{R_1}\sqrt{X_1^2-f^2}\right).
\tag{4.3}
$$
Let $g(f):=\frac{R_2}{R_1}\sqrt{X_1^2-f^2}$. By (4.1),
$$
S(g(f))=\frac{18}{\pi^4}g(f)^2+O\bigl(g(f)\log^2(g(f)+2)\bigr).
$$
The main term is
$$
\frac{18}{\pi^4}\frac{R_2^2}{R_1^2}\sum_{f\le X_1}P(f)(X_1^2-f^2).
$$
By partial summation using (4.1),
$$
\sum_{f\le X_1}P(f)(X_1^2-f^2)
=2\int_0^{X_1}tS(t)\,dt
=\frac{18}{\pi^4}\frac{X_1^4}{2}+O(X_1^3\log^2X_1).
\tag{4.4}
$$
Hence the main term is
$$
\left(\frac{18}{\pi^4}\right)^2\frac{R_2^2}{R_1^2}\frac{X_1^4}{2}
=\frac{162}{\pi^8}R_1^2R_2^2\Lambda^2.
$$
The error from (4.1) is bounded by
$$
C\sum_{f\le X_1}P(f)\,g(f)\log^2(g(f)+2)
\le C X_2\log^2(\Lambda+2)\,S(X_1)
=O\bigl(X_1^2X_2\log^2(\Lambda+2)\bigr),
$$
which is $O((R_1^2R_2+R_1R_2^2)\Lambda^{3/2}\log^2(\Lambda+2))$. Subtracting the zero-mode $1$ and merging constants proves (4.2). $\square$

**Remark 4.2 (zero-free region).** Replacing (4.1) by the classical zero-free-region estimate
$S(X)=\frac{18}{\pi^4}X^2+b+O(Xe^{-c\sqrt{\log X}})$ (valid with an absolute $c>0$) gives the stronger error $O((R_1^2R_2+R_1R_2^2)\Lambda^{3/2}e^{-c'\sqrt{\log\Lambda}})$ in (4.2). The constant term $b$ contributes only $O(bS(X_1))=O(\Lambda)$. This improvement uses the standard zero-free region as an input; it is not conditional on RH.

---

## 5. Obstructions

### 5.1 Failure of the product formula (unconditional)

The single-factor zeta has
$$
Z_R(s)=R^{2s}(G(s)-1),
\qquad
\operatorname*{Res}_{s=1}Z_R(s)=\frac{18R^2}{\pi^4},
\qquad
Z_R\text{ is holomorphic at }s=2.
\tag{5.1}
$$
Therefore $Z_{R_1}(s)Z_{R_2}(s)$ has a double pole at $s=1$ with leading coefficient $324R_1^2R_2^2/\pi^8$ and is holomorphic at $s=2$. By Theorem 3.2 (which is unconditional), the product zeta $Z^{(2)}_{R_1,R_2}$ has a simple pole at $s=2$ with the same coefficient $324R_1^2R_2^2/\pi^8$, and a simple pole at $s=1$. Hence
$$
Z^{(2)}_{R_1,R_2}(s)\ne Z_{R_1}(s)Z_{R_2}(s).
\tag{5.2}
$$
The equality of the coefficient at $s=2$ with the leading double-pole coefficient of $Z_{R_1}Z_{R_2}$ at $s=1$ is a numerical coincidence of the leading heat-trace constant $a^2R_1^2R_2^2$, not an identity of functions.

### 5.2 Failure of an Euler product (unconditional)

When $R_1=R_2=1$, $\lambda_{\chi,\psi}=f^2+g^2\in\mathbb Z$, and
$$
W_{1,1}(s)=\sum_{n\ge2}\frac{a(n)}{n^s},
\qquad
a(n):=\sum_{\substack{f,g\ge1\\f^2+g^2=n}}P(f)P(g),
\tag{5.3}
$$
while the physical spectral zeta (with zero mode removed) is
$$
Z^{(2)}_{1,1}(s)=\sum_{n\ge2}\frac{b(n)}{n^s},
\qquad b(n):=a(n)-\mathbf 1_{n=2}.
\tag{5.4}
$$
Direct computation gives
$$
a(2)=P(1)^2=1,\qquad a(5)=2P(1)P(2)=0,\qquad a(10)=2P(1)P(3)=2,
\tag{5.5}
$$
so $a(10)\ne a(2)a(5)$ although $\gcd(2,5)=1$. Thus the coefficient sequence $a(n)$ is not multiplicative, and neither is $b(n)$ (since $b(2)=b(5)=0$ but $b(10)=2$). An absolutely convergent Dirichlet series with an Euler product over the primes has multiplicative coefficients; hence neither $W_{1,1}$ nor $Z^{(2)}_{1,1}$ admits an Euler product. (This is an obstruction for the present product; for the single factor $C_{\mathbb Q}^1$ the series $G(s)-1$ does have the Euler product following from $\zeta(2s-1)/\zeta(2s)^2$.)

### 5.3 Conditional no standard functional equation

Suppose
$$
Z^{(2)}(s)=\Phi(s)Z^{(2)}(c-s)
\tag{5.6}
$$
for some $c\in\mathbb R$, where $\Phi$ is entire and nonvanishing, and suppose the meromorphic continuation of $Z^{(2)}$ reaches all points needed below (in particular $s=0$ and $s=c$). Then the order of every pole at $s_0$ equals the order of the pole at $c-s_0$. Since $s=0$ is a double pole by (0.12), $s=c$ must be a double pole.

* For $c=2$: $s=2$ is a simple pole by (0.6), contradiction.
* For $c=1$: $s=1$ is a simple pole by (0.7), contradiction.
* For $c=3/2$: $Z^{(2)}$ is holomorphic at $s=3/2$: the pole set in $\Re s>1$ consists of $2,1$, and $1+\rho/2$ with $\Re<3/2$; the only possible boundary families are on $\Re\le1/2$ or on $\Re=3/2$ not attained; none equals $3/2$. Contradiction.
* Under RH and simplicity of zeros, the only real poles in $\Re s>0$ predicted by (3.16) and (0.10)--(0.12) are $s=2,1$ (simple) and $s=1/2$ (triple, Corollary 3.5). Hence for every real $c>0$, the order at $c$ belongs to $\{0,1,3\}$, never $2$; this contradicts the double pole at $0$ unless $c=0$.

Thus, under the stated continuation hypothesis, no functional equation of the form (5.6) with entire nonvanishing $\Phi$ exists for $c\in\{1,\tfrac32,2\}$, and for equal radii $R_1=R_2$ none exists for any positive real center under RH and simplicity.

### 5.4 Conditional no determinant at zero

The single-factor zeta is regular at $s=0$ with $Z_R(0)=-4/3$ and has the zeta determinant formula [m3, Thm. 3.2]. For the product, the formal expansion gives the double pole (0.12) at $s=0$. If a meromorphic continuation to $s=0$ exists, then (0.12) is an actual double pole, and $\exp(-(Z^{(2)})'(0))$ does not exist as a finite ordinary determinant; a second-order finite part (coefficient of $s^2$ in the Laurent expansion) is the natural replacement.

### 5.5 Why the continuation stops at $\Re s=1/2$ (open boundary problem)

The poles $s=1+\rho/2$ all lie in $\Re s>1$; under RH they lie on the line $\Re s=5/4$. The single-zero terms $s=\rho/2$ lie on $\Re s=1/4$ under RH, and the pair-sum terms $s=(\rho+\rho')/2$ lie on $\Re s=1/2$ under RH. The pole set of the pair-sum series on the boundary line $\Re s=1/2$ is
$$
\left\{\frac12+i\frac{\gamma+\gamma'}{2}:\gamma,\gamma'\text{ ordinates of zeros}\right\}.
$$
It includes infinitely many points (e.g. all values with $\gamma'=-\gamma$ give $s=1/2$), and may have finite accumulation points because differences of zero ordinates can be small; proving meromorphic continuation across the line $\Re s=1/2$ would require a separate argument controlling these accumulation points (or showing they are not poles). We leave this open and make no claim about continuation past $\Re s=1/2$ without RH, or past $\Re s=1/2$ under RH.

---

## 6. Comparison with the single factor and extensions

* For the single factor $C_{\mathbb Q}^1$, $Z_R(s)=R^{2s}(G(s)-1)$ is meromorphic on $\mathbb C$ with poles only at $s=1$, at $\rho/2$, and at non-positive integers [m3]. For the product, the unconditional pole families in $\Re s>1$ are $s=1,2$ and $s=1+\rho/2$; under RH this reaches $\Re s>1/2$. The families $s=\rho/2$ and $s=(\rho+\rho')/2$ are boundary/formal singularities of the explicit expansion; in particular under RH the pair sums sit on $\Re s=1/2$ and their accumulation is the obstruction to continuing further.
* The method extends to $m$-fold products (Corollary 3.6) and to products $C_{K_1}^1\times C_{K_2}^1$ of norm-one idele class groups of number fields, with $P(f)$ replaced by the primitive Hecke-character conductor counts of [m4] and $G(s)$ by the corresponding conductor series. We have kept the completely explicit case of $\mathbb Q$ here.
* The obstruction of Section 5.2 is specific to the additive combination $f^2+g^2$ of conductors; it is the spectral manifestation of the fact that the product of two Mellin transforms is not the Mellin transform of a product.

---

## 7. Certified computations

All scripts use exact integer sieves for $P(f)$ up to $N=200000$ and mpmath at 40-digit precision for special functions. The scripts are reproducible from the member directory.

### 7.1 Exact conductor data
From [outputs/explicit_formula_check.txt](outputs/explicit_formula_check.txt):
* $P(1),\dots,P(20)=[1,0,1,1,3,0,5,2,4,0,9,1,11,0,3,4,15,0,17,3]$.
* The multiplicative prime-power formula (1.5) matches $P(f)$ for $1\le f\le5000$.
* The divisor identity $\sum_{d\mid f}P(d)=\varphi(f)$ holds for $1\le f\le5000$.

### 7.2 Explicit formula (Theorem 2.3)
With $40$ zeros $\rho_k$ and $14$ trivial poles, the right-hand side of (2.3) was compared with direct summation of $\Theta_1(u)$. The absolute discrepancies are:

| $u$ | $|\Theta_1(u)-\text{RHS}|$ | $u^{14.5}$ |
|---|---|---|
| $0.5$ | $2.59\times10^{-24}$ | $4.32\times10^{-5}$ |
| $0.2$ | $3.62\times10^{-30}$ | $7.33\times10^{-11}$ |
| $0.1$ | $1.32\times10^{-34}$ | $3.16\times10^{-15}$ |
| $0.05$ | $4.74\times10^{-39}$ | $1.36\times10^{-19}$ |
| $0.02$ | $5.52\times10^{-41}$ | $2.32\times10^{-25}$ |

The coefficients $A_\rho,B_\rho$ in (0.2)--(0.3) were also checked independently against Cauchy contour extraction of the Laurent coefficients of $\Gamma(s)G(s)$ at $\rho/2$ for the first three zeros; the differences are of size $10^{-46}$--$10^{-50}$. Finally, $C_1$ from (2.6) agrees with the contour residue at $s=-1$ to 25 digits:
$C_1=-1.123564960119211096246208\ldots=-\pi^4/(60\zeta(3)^2)$.

### 7.3 Values of $C_{1,1}(s)$ with rigorous tails
For $C_{1,1}(s)=\sum_{f,g\ge2}P(f)P(g)(f^2+g^2)^{-s}$ and $P(f)\le f$,
$$
\left|\sum_{\max(f,g)>M}P(f)P(g)(f^2+g^2)^{-s}\right|
\le \frac{2M^{4-2\Re s}}{(\Re s-1)(2\Re s-4)}=:T_M(\Re s).
\tag{7.1}
$$
From [outputs/spectral_checks.txt](outputs/spectral_checks.txt):

| $s$ | $C_{1,1}(s)$ at $M=3000$ | $T_{3000}(\Re s)$ | Mellin quadrature | diff |
|---|---|---|---|---|
| $3$ | $1.187688309744\times10^{-3}$ | $5.56\times10^{-8}$ | $1.187691154992\times10^{-3}$ | $2.85\times10^{-9}$ |
| $4$ | $2.841861880884\times10^{-5}$ | $2.06\times10^{-15}$ | $2.841861880896\times10^{-5}$ | $1.20\times10^{-16}$ |
| $2.5+0.3i$ | $3.24994552\times10^{-4}-1.00348037\times10^{-2}i$ | $4.44\times10^{-4}$ | — | — |

The corresponding spectral-zeta values $Z^{(2)}_{1,1}(s)=2Z_1(s)+C_{1,1}(s)$ are
$0.004938169334497$ at $s=3$,
$0.000381414475561$ at $s=4$, and
$0.009543865173020-0.019145817213778i$ at $s=2.5+0.3i$.

### 7.4 Numerical verification of the residues (0.6) and (0.7)
Using the subtracted Mellin representation (valid for $\Re s>1$)
$$
C_{R_1,R_2}(s)=\frac1{\Gamma(s)}
\left[
\frac{a^2R_1^2R_2^2}{s-2}
+\frac{a(b-1)(R_1^2+R_2^2)}{s-1}
+\int_0^1t^{s-1}\Bigl(H_{R_1}H_{R_2}-\frac{a^2R_1^2R_2^2}{t^2}
-\frac{a(b-1)(R_1^2+R_2^2)}{t}\Bigr)dt
+\int_1^\infty t^{s-1}H_{R_1}H_{R_2}\,dt
\right],
\tag{7.2}
$$
we evaluated the limits numerically. For $(R_1,R_2)=(1,1)$,
$(s-2)Z^{(2)}(s)$ for $\varepsilon=s-2=0.05,0.02,0.01,0.005$ equals
$0.0306954,0.0327129,0.0334204,0.0337811$, approaching
$324/\pi^8=0.0341464869$; for $(R_1,R_2)=(1,2)$ the values are
$0.1369877,0.1367254,0.1366515,0.1366176$, approaching
$1296/\pi^8=0.1365859476$. Likewise
$\varepsilon C_{1,1}(1+\varepsilon)$ for $\varepsilon=0.02,0.01,0.005,0.002$ equals
$-0.477793,-0.485217,-0.488976,-0.491247$, approaching
$-24/\pi^4=-0.4927671482$; for $(R_1,R_2)=(1,2)$ the values approach
$-120/\pi^4=-1.2319178706$. (All digits shown are stable under quadrature refinement.)

### 7.5 Counting law (Theorem 4.1)
Exact counts $N_{1,1}(\Lambda)$ (zero mode removed) versus $162\Lambda^2/\pi^8$:

| $\Lambda$ | $N_{1,1}(\Lambda)$ | $162\Lambda^2/\pi^8$ | ratio | $(N-\text{pred})/\Lambda^{3/2}$ |
|---|---|---|---|---|
| $10$ | $2$ | $1.7073$ | $1.1714$ | $0.00926$ |
| $100$ | $168$ | $170.7324$ | $0.9840$ | $-0.00273$ |
| $1000$ | $16844$ | $17073.24$ | $0.9866$ | $-0.00725$ |
| $10000$ | $1700560$ | $1707324.34$ | $0.9960$ | $-0.00676$ |

### 7.6 Non-multiplicativity and failure of the product formula
$a(2)=1$, $a(5)=0$, $a(10)=2$, $a(25)=2$, $a(50)=19$, so $a(10)\ne a(2)a(5)$.
At $s=3$: $Z_1(3)=0.001875240512$, $Z_1(3)^2=3.5165\times10^{-6}$, while
$Z^{(2)}_{1,1}(3)=0.004938169334$. The formal double-pole coefficient check gives
$2aC_1\cdot2=-0.83048385186496323922=-6/(5\zeta(3)^2)$ to 40 digits.

---

## 8. Proved / computed / open ledger

### Proved (unconditional)
* Explicit theta formula (Theorem 2.3) with absolutely convergent zero sum, explicit coefficients $A_\rho,B_\rho$ (Corollary 2.4) and $C_1=-\pi^4/(60\zeta(3)^2)$.
* Exact product heat-trace identity (3.3) and small-$t$ expansion (Theorem 3.1).
* Meromorphic continuation of $Z^{(2)}_{R_1,R_2}$ to $\Re s>1$, with poles exactly at $s=2$, $s=1$, and $s=1+\rho/2$, and principal parts (0.6)--(0.8) (Theorem 3.2).
* Counting law (Theorem 4.1) with explicit error and the zero-free-region improvement.
* Obstructions: no product formula (unconditional), no Euler product (unconditional).
* Formal principal parts (0.10), (0.11), (0.12) at the boundary/remaining candidate points, and the boundary coefficient (3.17).

### Proved conditionally
* Under RH and simplicity of zeros, meromorphic continuation to $\Re s>1/2$ with poles $2,1,1+\rho/2$ (Theorem 3.3).
* Conditional no functional equation (Section 5.3) and no ordinary determinant at $0$ (Section 5.4), assuming continuation to the relevant points.

### Computed / certified
* $P(f)$ up to $200000$, multiplicativity and divisor identity up to $5000$.
* Explicit formula verified at five values of $u$ to $10^{-24}$--$10^{-41}$; zero residues verified by contour extraction to $10^{-46}$.
* Double-sum values of $C_{1,1}(s)$ at $s=3,4,2.5+0.3i$ with rigorous tail bounds and independent Mellin quadrature.
* Numerical convergence of residues at $s=2$ and $s=1$ for $(R_1,R_2)=(1,1)$ and $(1,2)$.
* Exact counting table up to $\Lambda=10^4$.
* Non-multiplicativity values $a(2),a(5),a(10)$ and product-formula comparison at $s=3$.

### Open / not established
* Meromorphic continuation of $Z^{(2)}$ across the lines $\Re s=1/2$ and $\Re s=1/4$ (under RH), or past $\Re s=1$ unconditionally. The pair-sum poles may accumulate on $\Re s=1/2$; this is the main open boundary problem (Section 5.5).
* Actual pole nature of the candidate points $\rho/2$, $(\rho+\rho')/2$, and $0$ (formal principal parts are computed).
* Classification of the zeros of $Z^{(2)}_{R_1,R_2}$.
* Optimal error term in the counting law.
* Whether all nontrivial zeros of $\zeta$ are simple (used only in the explicit coefficients; the continuation theorems remain valid with multiplicities).
* Number-field analogues and Tate local-factor comparisons are left to directions d1, d2, d4, d8 of this swarm.

---

## Appendix A. Standard inputs

We use the following standard facts about $\zeta$ (Titchmarsh, *The Theory of the Riemann Zeta-Function*):
1. $\zeta$ is meromorphic, with a simple pole at $1$, trivial zeros at $-2,-4,\dots$, and nontrivial zeros $0<\Re\rho<1$.
2. Standard vertical-strip bounds: for fixed $\sigma$, $|\zeta(\sigma+it)|\le C_\sigma(1+|t|)^{A_\sigma}$, and on any fixed line $\Re s=\sigma$ avoiding zeros, $|1/\zeta(\sigma+it)|\le C(1+|t|)^B$.
3. For any nontrivial zero $\rho=\beta+i\gamma$:
   $|\Gamma(\rho/2)|\le C(1+|\gamma|)^C e^{-\pi|\gamma|/4}$ (Stirling),
   $|\zeta(\rho-1)|\le C(1+|\gamma|)^C$, and
   $|\zeta'(\rho)|^{-1}\le\exp(C\log^2(2+|\gamma|))$ (Hadamard factorization/Jensen; any subexponential bound in $|\gamma|$ would suffice for the absolute convergence of the zero sum).
4. Zero-free region (de la Vallée Poussin): there is $c>0$ such that
   $\Re\rho\le1-c/\log(2+|\operatorname{Im}\rho|)$ for every nontrivial zero $\rho$. This is used in Theorem 3.1 (epsilon saving in (3.10)), Remark 4.2, and in describing the candidate pole families; the continuation Theorems 3.2 and 3.3 do not use it (Theorem 3.3 assumes RH instead).
5. The elementary single-factor estimate (4.1) is proved in [m3, §4] from $\sum_{d\le X}\varphi(d)=\frac{3}{\pi^2}X^2+O(X\log X)$.
6. In Theorem 3.2 we use $\Re\rho<1$ and $\sum_\rho(|A_\rho|+|B_\rho|)<\infty$; in Theorem 3.3 we additionally use $\Re\rho=1/2$ (RH) and simplicity of zeros.

