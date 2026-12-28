# Conductor counting, Möbius inversion and exact spectral zetas over number fields

**Swarm smxvgr9e1, member m4, direction d1 (number-field conductor counting and Möbius inversion).**

All exact integer computations and 60-digit checks are in [conductor_checks.py](conductor_checks.py), with saved output [checks.txt](checks.txt). The input theorem over $\mathbb Q$ (dual group, conductor series $\zeta(z-1)/\zeta(z)^2$) is `.ultramath/smxvenfuf/m3/report.md`; the present report generalises it to number fields, evaluates the unit obstruction completely for imaginary quadratic fields, and certifies the results on explicit fields.

---

## 0. Summary of results

Let $K$ be a number field with ring of integers $\mathcal O_K$, discriminant $d_K$, class number $h_K$, narrow class number $h_K^+$, roots of unity $\mu_K$ ($w_K=|\mu_K|$), and totally positive units $\mathcal O_K^{\times,+}$.

For a nonzero integral ideal $\mathfrak f$ put
$$
\Phi_K(\mathfrak f):=|(\mathcal O_K/\mathfrak f)^\times|
   =N(\mathfrak f)\prod_{\mathfrak p\mid\mathfrak f}\Bigl(1-\frac1{N\mathfrak p}\Bigr),
\qquad
U_{\mathfrak f}^+:=\{u\in\mathcal O_K^{\times,+}:u\equiv1\pmod{\mathfrak f}\},
\qquad
\rho_K(\mathfrak f):=[\mathcal O_K^{\times,+}:U_{\mathfrak f}^+].
$$
Let $P_K(\mathfrak f)$ be the number of primitive finite-order Hecke characters of $K$ whose **finite conductor ideal** is exactly $\mathfrak f$ (the archimedean sign character is summed over; this is the exact analogue of “primitive Dirichlet character of conductor $f$” over $\mathbb Q$). Let $H_K(\mathfrak f)$ count finite-order Hecke characters whose finite conductor divides $\mathfrak f$. Put
$$
D_K(z):=\sum_{\mathfrak f\ne0}P_K(\mathfrak f)N(\mathfrak f)^{-z}.
$$

**Theorem A (general conductor identity).** For every number field $K$ and every nonzero integral ideal $\mathfrak f$,
$$
H_K(\mathfrak f)=|\mathrm{Cl}_{\mathfrak f\infty}|
 =\frac{h_K^+}{[ \mathcal O_K^{\times,+}:U_{\mathfrak f}^+ ]}\,\Phi_K(\mathfrak f)
 =\frac{h_K^+\Phi_K(\mathfrak f)}{\rho_K(\mathfrak f)},
\qquad
P_K(\mathfrak f)=\sum_{\mathfrak d\mid\mathfrak f}\mu_K(\mathfrak f/\mathfrak d)H_K(\mathfrak d),
\qquad P_K(\mathfrak f)\ge0,
$$
where $\mathrm{Cl}_{\mathfrak f\infty}$ is the ray class group modulo $\mathfrak f\cdot\infty$ ($\infty$ = product of all real places) and $\mu_K$ is the ideal-theoretic Möbius function. For $\Re z>2$,
$$
D_K(z)=\frac{h_K^+}{\zeta_K(z)}\sum_{\mathfrak f\ne0}\frac{\Phi_K(\mathfrak f)}{ \rho_K(\mathfrak f)}\,N(\mathfrak f)^{-z}. \tag{A.1}
$$
Moreover $P_K(\mathfrak f)=h_K^+ Q_K^+(\mathfrak f)$, where $Q_K^+(\mathfrak f)$ is the number of primitive characters of $(\mathcal O_K/\mathfrak f)^\times$ that are trivial on $\mathcal O_K^{\times,+}$.

**Theorem B (naive Möbius series and unit obstruction).** Define $Q_K(\mathfrak f)$ to be the number of primitive characters of $(\mathcal O_K/\mathfrak f)^\times$ (no global-unit condition). Then
$$
\sum_{\mathfrak f\ne0}Q_K(\mathfrak f)N(\mathfrak f)^{-z}
 =\sum_{\mathfrak f\ne0}\frac{\mu_K(\mathfrak f)}{\zeta_K(z)}
   \Phi_K(\mathfrak f)N(\mathfrak f)^{-z}
 =\frac{\zeta_K(z-1)}{\zeta_K(z)^2},\qquad \Re z>2. \tag{B.1}
$$
Always $P_K(\mathfrak f)\le h_K^+Q_K(\mathfrak f)$, with equality for all $\mathfrak f$ **if and only if $K=\mathbb Q$**. If $K\ne\mathbb Q$, there are infinitely many prime ideals $\mathfrak p$ with strict inequality. Hence the naive formula $\zeta_K(z-1)/\zeta_K(z)^2$ is **false** for every $K\ne\mathbb Q$ as a formula for primitive Hecke characters: the totally positive unit index $\rho_K(\mathfrak f)$ is the exact correction.

If $K$ has unit rank $r_1+r_2-1\ge1$, then $D_K(s)\to+\infty$ as $s\downarrow1$, so the abscissa of convergence satisfies
$$
1\le \sigma_a(D_K)\le2. \tag{B.2}
$$
In particular the true conductor series cannot have the naive value at $s=1$ (the naive series tends to $0$ there).

**Theorem C (imaginary quadratic fields: complete evaluation).** Let $K$ be imaginary quadratic, so $r_1=0,r_2=1$, $h_K^+=h_K$, and $w_K\in\{2,4,6\}$. Define the finite polynomial (a sum over ideals dividing some $\zeta-1$, $\zeta\in\mu_K\setminus\{1\}$)
$$
C_K(z):=\sum_{\substack{\mathfrak a\ \mid\ \zeta-1\ \text{for some }\zeta\in\mu_K\setminus\{1\}}}
 \Phi_K(\mathfrak a)\Bigl(\frac1{\rho_K(\mathfrak a)}-\frac1{w_K}\Bigr)N(\mathfrak a)^{-z}.
\tag{C.1}
$$
Then, for all $z$ away from poles,
$$
D_K(z)=\frac{h_K}{w_K}\,\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
      +\frac{h_K}{\zeta_K(z)}\,C_K(z). \tag{C.2}
$$
Explicitly:
$$
\begin{aligned}
w_K=2:\quad&
D_K(z)=\frac{h_K}{2\zeta_K(z)}
 \left[\frac{\zeta_K(z-1)}{\zeta_K(z)}+E_{K,2}(z)\right],\\
&E_{K,2}(z)=
 \begin{cases}
 (1+2^{-z})^2,&2\ \text{splits in }K,\\
 1+3\cdot4^{-z},&2\ \text{is inert in }K,\\
 1+2^{-z}+2\cdot4^{-z},&2\ \text{ramifies in }K;
 \end{cases}\\[2mm]
w_K=4\ (K=\mathbb Q(i)):\quad&
D_K(z)=\frac{1}{4\zeta_K(z)}
 \left[\frac{\zeta_K(z-1)}{\zeta_K(z)}+3+3\cdot2^{-z}+2\cdot4^{-z}\right];\\[1mm]
w_K=6\ (K=\mathbb Q(\sqrt{-3})):\quad&
D_K(z)=\frac{1}{6\zeta_K(z)}
 \left[\frac{\zeta_K(z-1)}{\zeta_K(z)}+5+3\cdot4^{-z}+4\cdot3^{-z}\right].
\end{aligned} \tag{C.3}
$$

**Corollaries of C.** Put $\kappa_K=\operatorname{Res}_{s=1}\zeta_K(s)=2\pi h_K/(w_K\sqrt{|d_K|})$.

1. $D_K$ is meromorphic on $\mathbb C$; its rightmost pole is a simple pole at $z=2$ with
   $$\operatorname{Res}_{z=2}D_K(z)=\frac{h_K}{w_K}\frac{\kappa_K}{\zeta_K(2)^2}. \tag{C.4}$$
   Consequently, with standard zero-free-region input for $\zeta_K$,
   $$S_K(X):=\sum_{N\mathfrak f\le X}P_K(\mathfrak f)
      =\frac{h_K\kappa_K}{2w_K\zeta_K(2)^2}X^2+o(X^2). \tag{C.5}$$
   The true count is asymptotically $1/w_K$ times the count $h_K^+$ times the naive primitive-character count.
2. In $0<\Re z<2$ the poles of $D_K$ are precisely the zeros $\rho$ of $\zeta_K$ (a zero of order $m_\rho$ gives a pole of order $2m_\rho$ at $z=\rho$). In the spectral variable $s=z/2$, the poles in $0<\Re s<1/2$ are $\rho/2$, and the Riemann hypothesis for $\zeta_K$ is equivalent to all of them having real part $1/4$.
3. $D_K(1)=0$ (simple), and
   $$D_K(0)=-2w_K\qquad(w_K=2,4,6). \tag{C.6}$$
4. With $\gamma_K(s)=|d_K|^{s/2}2(2\pi)^{-s}\Gamma(s)$ and
   $G_K(z)=\gamma_K(z)^2\gamma_K(2-z)/(\gamma_K(z-1)\gamma_K(1-z)^2)$,
   $$D_K(z)=\frac{h_K}{w_K}G_K(z)\frac{\zeta_K(2-z)}{\zeta_K(1-z)^2}
     +\frac{h_K C_K(z)\gamma_K(z)}{\gamma_K(1-z)\zeta_K(1-z)}. \tag{C.7}$$
5. For every radius $R>0$, on $L^2(\Gamma_K)$ with $\Gamma_K=C_K^1/C_K^{1,0}$, the operator with eigenvalue $N(\mathfrak f_\chi)^2/R^2$ is self-adjoint with compact resolvent; its spectral zeta is
   $$Z_{K,R}(s)=R^{2s}D_K(2s),$$
   with a simple pole at $s=1$ of residue $R^2 h_K\kappa_K/(2w_K\zeta_K(2)^2)$ and heat trace
   $\Theta_{K,R}(t)\sim R^2h_K\kappa_K/(2w_K\zeta_K(2)^2)\,t^{-1}$. For $K=\mathbb Q$ this is exactly the accepted theorem of m3.

**Theorem D (real quadratic / unit rank $\ge1$: positive density of non-naive primes).** If $K$ has a non-torsion totally positive unit, then the multiquadratic extension generated by square roots of a basis of $\mathcal O_K^{\times,+}$ has the following property: for a positive-density set of prime ideals $\mathfrak p$ of $K$ (of density at least $2^{-t}$, where $t\le r+1$ is the number of generators of $\mathcal O_K^{\times,+}$), every totally positive unit is a square modulo $\mathfrak p$, hence $\rho_K(\mathfrak p)\le(N\mathfrak p-1)/2$, hence
$$
P_K(\mathfrak p)=h_K^+\Bigl(\frac{N\mathfrak p-1}{\rho_K(\mathfrak p)}-1\Bigr)\ge h_K^+>0. \tag{D.1}
$$
This proves $D_K(s)\to\infty$ as $s\downarrow1$ in (B.2). For $K=\mathbb Q(\sqrt3)$ the zero-density of $P_K(\mathfrak p)$ is visibly positive (218 of 551 primes of norm $\le4000$ have $P_K(\mathfrak p)=0$), while for $K=\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26})$ every totally positive unit is a square in $K$ and all but the prime above $2$ have $P_K(\mathfrak p)\ge h_K^+$.

---

## 1. Conventions and the character group

Let $K$ be a number field, $r_1$ real places, $r_2$ complex places, $n=r_1+2r_2$, $D_K$ its discriminant (written $d_K$), and let $\infty$ denote the product of all real places. For an integral ideal $\mathfrak f\ne0$ we write $N\mathfrak f=|\mathcal O_K/\mathfrak f|$ and
$$\Phi_K(\mathfrak f)=|(\mathcal O_K/\mathfrak f)^\times|.$$
The narrow class number is $h_K^+=h_K\,2^{r_1}/s_K$, where $s_K=|\operatorname{sgn}(\mathcal O_K^\times)|\le2^{r_1}$ and
$\mathcal O_K^{\times,+}=\ker(\operatorname{sgn}:\mathcal O_K^\times\to\{\pm1\}^{r_1})$.

### 1.1 Finite-order Hecke characters as finite-order characters of $C_K^1$

Let $\mathbb A_K$ be the adele ring, $\mathbb A_K^1=\{x\in\mathbb A_K^\times:\prod_v|x|_v=1\}$, $C_K=\mathbb A_K^\times/K^\times$ and $C_K^1=\mathbb A_K^1/K^\times$. By the product formula $C_K^1$ is compact. Finite-order continuous characters of $C_K^1$ are the torsion subgroup of $\widehat{C_K^1}$. If $\chi$ is such a character, Pontryagin extension gives an extension $\widetilde\chi$ to $C_K$; some power $\widetilde\chi^N$ is trivial on $C_K^1$, hence factors through $C_K/C_K^1\simeq\mathbb R_{>0}$, so $\widetilde\chi^N=|\cdot|^{it}$. Multiplying by $|\cdot|^{-it/N}$ produces a finite-order extension. Thus finite-order characters of $C_K^1$ are exactly the restrictions of finite-order Hecke characters of $K$ trivial on $|\cdot|_{\mathbb A}$, i.e. of characters of ray class groups.

Let $\chi$ be such a character. Its local components at complex places are trivial (a finite-order character of $\mathbb C^\times$ is trivial because $\mathbb C^\times$ is connected), and at a real place $\chi_v$ is a sign character $\operatorname{sgn}^{\varepsilon_v}$, $\varepsilon_v\in\{0,1\}$. At finite places, $\chi_v$ is trivial on $1+\mathfrak p^{e}$ for $e$ large. The smallest integral ideal $\mathfrak f$ such that $\chi$ is trivial on $1+\mathfrak f\mathcal O_K$ at all finite places is the **finite conductor** of $\chi$. (If one includes also the archimedean sign support one obtains the usual Hecke conductor modulus $\mathfrak f\cdot\mathfrak m_\infty$; here we sum over all choices of the archimedean sign, exactly as “primitive Dirichlet character mod $f$” over $\mathbb Q$ includes both parities.)

Put
$$P_K(\mathfrak f):=\#\{\chi:\text{finite-order Hecke character of finite conductor }\mathfrak f\},
$$ and
$$H_K(\mathfrak f):=\#\{\chi:\text{finite-order Hecke character, finite conductor dividing }\mathfrak f\}.$$
Since every character of finite conductor dividing $\mathfrak f$ is trivial on the ray subgroup $U_{\mathfrak f\infty}$, and conversely, $H_K(\mathfrak f)=|\widehat{\mathrm{Cl}_{\mathfrak f\infty}}|=|\mathrm{Cl}_{\mathfrak f\infty}|$. A character of finite conductor $\mathfrak d$ lies in this set iff $\mathfrak d\mid\mathfrak f$, so
$$
H_K(\mathfrak f)=\sum_{\mathfrak d\mid\mathfrak f}P_K(\mathfrak d). \tag{1.1}
$$

### 1.2 Ray class group order

We use the standard exact sequence of ray class groups
$$
\mathcal O_K^\times\longrightarrow(\mathcal O_K/\mathfrak f)^\times\times\{\pm1\}^{r_1}
\longrightarrow \mathrm{Cl}_{\mathfrak f\infty}\longrightarrow \mathrm{Cl}_K\longrightarrow1,
\tag{1.2}
$$
where the first map is $u\mapsto(u\bmod\mathfrak f,\operatorname{sgn}u)$. (Equivalently, this is the idele quotient $\mathbb A_K^\times/(K^\times U_{\mathfrak f\infty})$ with
$U_{\mathfrak f\infty}=\prod_{\mathfrak p\mid\mathfrak f}(1+\mathfrak p^{e_{\mathfrak p}})\prod_{\mathfrak p\nmid\mathfrak f}\mathcal O_{\mathfrak p}^\times\prod_{v\mid\infty,\ \mathrm{real}}\mathbb R_{>0}\prod_{v\mid\infty,\ \mathrm{complex}}\mathbb C^\times$.) The kernel of $\mathcal O_K^\times\to(\mathcal O_K/\mathfrak f)^\times\times\{\pm1\}^{r_1}$ is $U_{\mathfrak f}^+$. Hence
$$
|\mathrm{Cl}_{\mathfrak f\infty}|
 =h_K\,\frac{\Phi_K(\mathfrak f)2^{r_1}}{|\mathcal O_K^\times/U_{\mathfrak f}^+|}
 =h_K\,\frac{\Phi_K(\mathfrak f)2^{r_1}}{s_K\rho_K(\mathfrak f)}
 =\frac{h_K^+\Phi_K(\mathfrak f)}{\rho_K(\mathfrak f)}, \tag{1.3}
$$
which proves the first formula of Theorem A. Möbius inversion in (1.1) over the ideal divisor lattice gives
$$
P_K(\mathfrak f)=\sum_{\mathfrak d\mid\mathfrak f}\mu_K(\mathfrak f/\mathfrak d)H_K(\mathfrak d). \tag{1.4}
$$
Because the right side equals a cardinality of a set, it is a nonnegative integer; this is a nontrivial integrality assertion for (1.4).

### 1.3 Primitive characters of $(\mathcal O_K/\mathfrak f)^\times$ and the unit condition

Let $Q_K(\mathfrak f)$ be the number of characters of $(\mathcal O_K/\mathfrak f)^\times$ that do not factor through $(\mathcal O_K/\mathfrak d)^\times$ for any proper divisor $\mathfrak d\mid\mathfrak f$ (“primitive characters of $(\mathcal O_K/\mathfrak f)^\times$”), and let $Q_K^+(\mathfrak f)$ be the number of those that are trivial on the image of $\mathcal O_K^{\times,+}$.

A character $\chi\in\widehat{\mathrm{Cl}_{\mathfrak f\infty}}$ restricts to a pair $(\chi_f,\varepsilon)\in\widehat{(\mathcal O_K/\mathfrak f)^\times}\times\widehat{\{\pm1\}^{r_1}}$ trivial on the image of $\mathcal O_K^\times$. The kernel of this restriction map is $\widehat{\mathrm{Cl}_K}$ (characters of $\mathrm{Cl}_{\mathfrak f\infty}$ trivial on the kernel in (1.2)), of order $h_K$. A pair $(\chi_f,\varepsilon)$ is trivial on units iff for all $u\in\mathcal O_K^\times$, $\chi_f(u)\varepsilon(\operatorname{sgn}u)=1$. Such an $\varepsilon$ exists iff $\chi_f$ is trivial on $\ker(\operatorname{sgn}|_{\mathcal O_K^\times})=\mathcal O_K^{\times,+}$; when it exists, the number of extensions $\varepsilon$ is
$|\{\pm1\}^{r_1}/\operatorname{sgn}(\mathcal O_K^\times)|=2^{r_1}/s_K=c_K$. Therefore
$$
H_K(\mathfrak f)=h_K\,c_K\,\#\{\chi_f\in\widehat{(\mathcal O_K/\mathfrak f)^\times}:\chi_f|_{\mathcal O_K^{\times,+}}=1\}
=h_K^+\,\frac{\Phi_K(\mathfrak f)}{\rho_K(\mathfrak f)}. \tag{1.5}
$$
Restricting to primitive $\chi_f$ (twisting by a class group character does not change the finite conductor) gives
$$
P_K(\mathfrak f)=h_K^+ Q_K^+(\mathfrak f). \tag{1.6}
$$
This proves the last assertion of Theorem A.

---

## 2. The general series and the unit obstruction

### 2.1 The general identity

For $\Re z>2$ we have $0\le P_K(\mathfrak f)\le h_K^+ Q_K(\mathfrak f)\le h_K^+\Phi_K(\mathfrak f)\le h_K^+N\mathfrak f$, and
$\sum_{\mathfrak f}N\mathfrak f^{-z}=\zeta_K(z)$ converges absolutely for $\Re z>1$. Hence the Dirichlet series below converges absolutely for $\Re z>2$, and
$$
D_K(z):=\sum_{\mathfrak f\ne0}P_K(\mathfrak f)N(\mathfrak f)^{-z}
 \stackrel{(1.4)}{=}\frac{h_K^+}{\zeta_K(z)}
 \sum_{\mathfrak f\ne0}\frac{\Phi_K(\mathfrak f)}{\rho_K(\mathfrak f)}N(\mathfrak f)^{-z},
\tag{2.1}
$$
which is (A.1).

### 2.2 The naive series

For a prime ideal $\mathfrak p$ and $e\ge1$,
$Q_K(\mathfrak p)=\Phi_K(\mathfrak p)-1=N\mathfrak p-2$, and for $e\ge2$,
$Q_K(\mathfrak p^e)=\Phi_K(\mathfrak p^e)-\Phi_K(\mathfrak p^{e-1})
 =N\mathfrak p^{e-2}(N\mathfrak p-1)^2$. Hence the local Euler factor of $\sum Q_K(\mathfrak f)N\mathfrak f^{-z}$ is, with $X=N\mathfrak p^{-z}$,
$$
1+(N\mathfrak p-2)X+\sum_{e\ge2}N\mathfrak p^{e-2}(N\mathfrak p-1)^2X^e
 =\frac{(1-X)^2}{1-N\mathfrak p X}. \tag{2.2}
$$
Taking the product over prime ideals gives (B.1):
$$
\sum_{\mathfrak f\ne0}Q_K(\mathfrak f)N\mathfrak f^{-z}
 =\prod_{\mathfrak p}\frac{(1-N\mathfrak p^{-z})^2}{1-N\mathfrak p^{1-z}}
 =\frac{\zeta_K(z-1)}{\zeta_K(z)^2}.
\tag{2.3}
$$
For $K=\mathbb Q$ this is exactly the formula of m3; for general $K$ it counts $Q_K$, not the Hecke characters $P_K$.

### 2.3 Strictness of the unit obstruction

By (1.6), $P_K(\mathfrak f)\le h_K^+Q_K(\mathfrak f)$. Suppose $K\ne\mathbb Q$. Then $\mathcal O_K^{\times,+}$ contains a nontrivial element $u$: if $K$ is imaginary quadratic, $-1\in\mathcal O_K^{\times,+}$; if $K$ has a real place and is not $\mathbb Q$, a nontrivial unit squared is totally positive; if $K$ has no real places and unit rank $\ge1$, the square of a non-torsion unit is totally positive. Choose a prime ideal $\mathfrak p$ not dividing $u-1$ and with $N\mathfrak p>2$ (infinitely many exist). Then $u\bmod\mathfrak p\ne1$, so $\rho_K(\mathfrak p)\ge2$. Characters of $(\mathcal O_K/\mathfrak p)^\times$ trivial on $\mathcal O_K^{\times,+}$ form a group of order $(N\mathfrak p-1)/\rho_K(\mathfrak p)$; primitivity at a prime ideal means nontriviality, hence
$$
Q_K^+(\mathfrak p)=\frac{N\mathfrak p-1}{\rho_K(\mathfrak p)}-1
 \le\frac{N\mathfrak p-3}{2}<N\mathfrak p-2=Q_K(\mathfrak p).
$$
Thus $P_K(\mathfrak p)=h_K^+Q_K^+(\mathfrak p)<h_K^+Q_K(\mathfrak p)$. Infinitely many such $\mathfrak p$ exist, so the two Dirichlet series differ. For $K=\mathbb Q$, $\mathcal O_{\mathbb Q}^{\times,+}=\{1\}$, $h_{\mathbb Q}^+=1$, hence $\rho_{\mathbb Q}(f)=1$ and $P_{\mathbb Q}=Q_{\mathbb Q}$, recovering m3. This proves Theorem B up to (B.2).

### 2.4 Divergence at $s=1$ when the unit rank is positive

Now assume $r_1+r_2-1\ge1$. Choose generators $u_1,\dots,u_t$ of the finitely generated group $\mathcal O_K^{\times,+}$ (including a generator of the torsion if $r_1=0$). Let $L=K(\sqrt{u_1},\dots,\sqrt{u_t})$. For every prime ideal $\mathfrak p$ unramified in $L$ with $N\mathfrak p$ odd that splits completely in $L$, each $u_i$ is a square in $(\mathcal O_K/\mathfrak p)^\times\simeq\mathbb F_{N\mathfrak p}^\times$. Hence the image of $\mathcal O_K^{\times,+}$ is contained in the subgroup of squares, of order $(N\mathfrak p-1)/2$. Consequently
$$
\rho_K(\mathfrak p)\le\frac{N\mathfrak p-1}{2},
\qquad
i(\mathfrak p):=\frac{N\mathfrak p-1}{\rho_K(\mathfrak p)}\ge2,
\qquad
P_K(\mathfrak p)=h_K^+(i(\mathfrak p)-1)\ge h_K^+.
$$
By the Chebotarev density theorem the set of prime ideals of $K$ splitting completely in $L$ has density $1/[L:K]\ge2^{-t}>0$. Excluding the finitely many ramified primes and primes above $2$ preserves positive density. By the prime ideal theorem the number of such $\mathfrak p$ with $N\mathfrak p\le X$ is $\asymp X/\log X$. Therefore, for real $s>1$,
$$
D_K(s)\ge\sum_{\mathfrak p\ \text{split}}P_K(\mathfrak p)N\mathfrak p^{-s}
 \ge h_K^+\sum_{\mathfrak p\ \text{split}}N\mathfrak p^{-s}
 \longrightarrow+\infty\qquad(s\downarrow1),
$$
because the last sum behaves like $\delta\log(1/(s-1))$. Thus the abscissa of convergence is at least $1$. On the other hand, the bound
$P_K(\mathfrak f)\le h_K^+N\mathfrak f$ gives
$D_K(s)\le h_K^+\sum_{\mathfrak f}N\mathfrak f^{1-s}=h_K^+\zeta_K(s-1)$
for $s>2$, so the abscissa is at most $2$. This proves (B.2) and Theorem D.

---

## 3. Imaginary quadratic fields: complete evaluation

### 3.1 Derivation of the general formula

Let $K$ be imaginary quadratic. Then $r_1=0$, $r_2=1$, $h_K^+=h_K$, and $\mathcal O_K^{\times,+}=\mathcal O_K^\times=\mu_K$ is finite cyclic of order $w_K\in\{2,4,6\}$ (with $w_K=4$ only for $K=\mathbb Q(i)$ and $w_K=6$ only for $K=\mathbb Q(\sqrt{-3})$). Thus
$$
\rho_K(\mathfrak f)=|\operatorname{im}(\mu_K\to(\mathcal O_K/\mathfrak f)^\times)|.
$$
Let
$$
\mathcal S_K:=\{\mathfrak p\ \text{prime ideal}:\ \mathfrak p\mid(\zeta-1)\text{ for some }\zeta\in\mu_K\setminus\{1\}\},
$$
a finite set of prime ideals (it is supported above $2$ and possibly $3$). Put
$$
S_{\mathcal S}(z):=\sum_{\mathfrak a\ \mathcal S\text{-smooth}}\Phi_K(\mathfrak a)N(\mathfrak a)^{-z}.
$$
Every ideal $\mathfrak f$ factors uniquely as $\mathfrak f=\mathfrak a\mathfrak b$ with $\mathfrak a$ $\mathcal S$-smooth and $(\mathfrak b,\prod_{\mathfrak p\in\mathcal S}\mathfrak p)=1$. If $\mathfrak b\ne1$, some prime ideal $\mathfrak q\notin\mathcal S$ divides $\mathfrak b$, and reduction modulo $\mathfrak q$ is injective on $\mu_K$; hence reduction modulo $\mathfrak b$ is injective on $\mu_K$, so the kernel of $\mu_K\to(\mathcal O_K/\mathfrak f)^\times$ is trivial and $\rho_K(\mathfrak f)=w_K$. If $\mathfrak b=1$, then $\rho_K(\mathfrak f)=\rho_K(\mathfrak a)$. Consequently
$$
\begin{aligned}
\sum_{\mathfrak f\ne0}\frac{\Phi_K(\mathfrak f)}{\rho_K(\mathfrak f)}N\mathfrak f^{-z}
 &=\sum_{\mathfrak a\in I_{\mathcal S}}\frac{\Phi_K(\mathfrak a)}{\rho_K(\mathfrak a)}N\mathfrak a^{-z}
  +\frac1{w_K}\sum_{\mathfrak a\in I_{\mathcal S}}\Phi_K(\mathfrak a)N\mathfrak a^{-z}
   \sum_{\substack{\mathfrak b\ne1\\(\mathfrak b,\mathcal S)=1}}\Phi_K(\mathfrak b)N\mathfrak b^{-z}\\
 &=A_{\mathcal S}(z)+\frac1{w_K}S_{\mathcal S}(z)\Bigl(\frac{\zeta_K(z-1)}{\zeta_K(z)S_{\mathcal S}(z)}-1\Bigr)\\
 &=\frac1{w_K}\frac{\zeta_K(z-1)}{\zeta_K(z)}
   +\underbrace{\sum_{\mathfrak a\in I_{\mathcal S}}
      \Phi_K(\mathfrak a)\Bigl(\frac1{\rho_K(\mathfrak a)}-\frac1{w_K}\Bigr)N\mathfrak a^{-z}}_{=C_K(z)}. \tag{3.1}
\end{aligned}
$$
Here we used
$$
\sum_{\mathfrak f\ne0}\Phi_K(\mathfrak f)N\mathfrak f^{-z}
 =\frac{\zeta_K(z-1)}{\zeta_K(z)} \qquad(\Re z>2),
\tag{3.2}
$$
whose local factor is $\sum_{e\ge0}\Phi_K(\mathfrak p^e)N\mathfrak p^{-ez}=(1-N\mathfrak p^{-z})/(1-N\mathfrak p^{1-z})$. Note that $1/\rho_K(\mathfrak a)-1/w_K=0$ whenever reduction modulo $\mathfrak a$ is injective on $\mu_K$; the nonzero terms are exactly those $\mathfrak a$ dividing some $\zeta-1$ with $\zeta\in\mu_K\setminus\{1\}$, a finite set. Thus $C_K(z)$ is a finite sum of exponentials $N\mathfrak a^{-z}$. Substituting (3.1) into (2.1) proves (C.2).

### 3.2 Local evaluations

**(i) $w_K=2$** (all imaginary quadratic fields except $\mathbb Q(i),\mathbb Q(\sqrt{-3})$). Here $\mu_K=\{\pm1\}$ and the only nontrivial $\zeta-1$ is $-2$. Thus the nonzero terms of $C_K$ are the divisors of $(2)$. If $\mathfrak a\mid(2)$, then $-1\equiv1\pmod{\mathfrak a}$, so $\rho_K(\mathfrak a)=1$; if $\mathfrak a\nmid(2)$, then $-1\not\equiv1\pmod{\mathfrak a}$ and $\rho_K(\mathfrak a)=2$. Hence
$$
C_K(z)=\sum_{\mathfrak a\mid(2)}\Phi_K(\mathfrak a)\Bigl(1-\frac12\Bigr)N\mathfrak a^{-z}
 =\frac12 E_{K,2}(z),\qquad
E_{K,2}(z):=\sum_{\mathfrak a\mid(2)}\Phi_K(\mathfrak a)N\mathfrak a^{-z}. \tag{3.3}
$$
Now evaluate $E_{K,2}$ according to the splitting of $2$:
- $2$ splits: $(2)=\mathfrak p\bar{\mathfrak p}$, $N\mathfrak p=N\bar{\mathfrak p}=2$, $\Phi(\mathfrak p)=\Phi(\bar{\mathfrak p})=\Phi((2))=1$, so $E=1+2\cdot2^{-z}+4^{-z}=(1+2^{-z})^2$.
- $2$ inert: $(2)=\mathfrak p$ prime, $N\mathfrak p=4$, $\Phi(\mathfrak p)=3$, so $E=1+3\cdot4^{-z}$.
- $2$ ramifies: $(2)=\mathfrak p^2$, $N\mathfrak p=2$, $\Phi(\mathfrak p)=1$, $\Phi(\mathfrak p^2)=4-2=2$, so $E=1+2^{-z}+2\cdot4^{-z}$.

This gives the first line of (C.3).

**(ii) $w_K=4$, $K=\mathbb Q(i)=\mathbb Q(\omega)$ with $\omega=i$.** Let $\lambda=(1+i)$, $N\lambda=2$, $(2)=\lambda^2$ up to a unit. For $\zeta\in\{-1,i,-i\}$, the valuations $v_\lambda(\zeta-1)$ are $2,1,1$. Thus the only ideals with nontrivial kernel are $1,\lambda,\lambda^2$:
$$
\rho(1)=1,\quad \rho(\lambda)=\frac44=1,\quad \rho(\lambda^2)=\frac42=2.
$$
Also $\Phi(1)=1,\Phi(\lambda)=1,\Phi(\lambda^2)=4-2=2$. Hence
$$
C_K(z)=\Bigl(1-\frac14\Bigr)+\Bigl(1-\frac14\Bigr)2^{-z}+2\Bigl(\frac12-\frac14\Bigr)4^{-z}
 =\frac34+\frac34\,2^{-z}+\frac12\,4^{-z}.
$$
Inserting into (C.2) gives the $w=4$ line of (C.3).

**(iii) $w_K=6$, $K=\mathbb Q(\sqrt{-3})=\mathbb Q(\omega)$, $\omega^2+\omega+1=0$.** Here $\mu_6=\{\pm1,\pm\omega,\pm\omega^2\}$. The nonunit values of $\zeta-1$ are:
- $\zeta=-1$: $\zeta-1=-2$; $2$ is inert, so $\mathfrak p_2=(2)$ has norm $4$;
- $\zeta=\omega,\omega^2$: $\zeta-1$ is a unit times $\pi=1-\omega$, the prime above $3$ of norm $3$;
- $\zeta=-\omega,-\omega^2$: $\zeta-1$ is a unit.
Thus only $1,\mathfrak p_2,\pi$ have nontrivial kernel:
$$\rho(1)=1,\qquad
\rho(\mathfrak p_2)=\frac62=3\ \ (\ker=\{\pm1\}),\qquad
\rho(\pi)=\frac63=2\ \ (\ker=\{1,\omega,\omega^2\}).$$
We have $\Phi(1)=1$, $\Phi(\mathfrak p_2)=4-1=3$, $\Phi(\pi)=3-1=2$. Hence
$$
C_K(z)=\frac56+3\Bigl(\frac13-\frac16\Bigr)4^{-z}
 +2\Bigl(\frac12-\frac16\Bigr)3^{-z}
 =\frac56+\frac12\,4^{-z}+\frac23\,3^{-z}.
$$
Inserting into (C.2) gives the $w=6$ line of (C.3). This completes the proof of Theorem C.

### 3.3 Residues, asymptotics and poles

By the class number formula, for imaginary quadratic $K$,
$$\kappa_K=\operatorname{Res}_{s=1}\zeta_K(s)=\frac{2\pi h_K}{w_K\sqrt{|d_K|}}>0.$$
In (C.2), $\zeta_K(z-1)$ has a simple pole at $z=2$ with residue $\kappa_K$, while $C_K(z)/\zeta_K(z)$ is holomorphic at $z=2$ because $\zeta_K(2)\ne0$ and $C_K$ is entire. Therefore
$$\operatorname{Res}_{z=2}D_K(z)=\frac{h_K}{w_K}\frac{\kappa_K}{\zeta_K(2)^2}.$$
Perron's formula, with the standard zero-free region for the Dedekind zeta function, gives (C.5); the leading term comes from the simple pole at $z=2$ and is $\frac12\operatorname{Res}_{z=2}D_K\cdot X^2$. Comparing with (B.1): the naive series $\zeta_K(z-1)/\zeta_K(z)^2$ has residue $\kappa_K/\zeta_K(2)^2$, so the true primitive Hecke count is asymptotically $1/w_K$ times the naive count (times $h_K^+$).

For poles in $0<\Re z<2$: $\zeta_K(z)$ has no zeros in $\Re z\ge1$, and for imaginary quadratic its zeros in $\Re z<0$ are the simple trivial zeros at $z=-1,-2,\dots$ (since $\gamma_K(s)=2|d_K|^{s/2}(2\pi)^{-s}\Gamma(s)$ has simple poles at all nonpositive integers and $\zeta_K(0)=-h_K/w_K\ne0$). At a nontrivial zero $\rho$ of multiplicity $m$, $\zeta_K(\rho-1)\ne0$ because $\Re(\rho-1)\in(-1,0)$ contains no zeros of $\zeta_K$; hence the first term of (C.2) has a pole of order $2m$ and the second a pole of order at most $m$, so the total order is $2m$. This proves the pole classification and the RH criterion in Corollary C.

At $z=1$: $\zeta_K(z)=\kappa_K/(z-1)+O(1)$, $\zeta_K(z-1)=\zeta_K(0)+O(z-1)=-h_K/w_K+O(z-1)$. The first term of (C.2) is $O((z-1)^2)$ and the second is $h_KC_K(1)(z-1)/\kappa_K+O((z-1)^2)$; since $C_K(1)>0$, $D_K$ has a simple zero at $z=1$.

At $z=0$: $\zeta_K(z-1)=\zeta_K(-1)+O(z)=O(z)$ (simple trivial zero) and $\zeta_K(0)=-h_K/w_K\ne0$. Using (C.2),
$$
D_K(0)=\frac{h_K}{\zeta_K(0)}C_K(0)=-\,w_K C_K(0). \tag{3.4}
$$
From the explicit polynomials: for $w=2$, $C_K(0)=\frac12E_{K,2}(0)=\frac12\sum_{\mathfrak a\mid(2)}\Phi_K(\mathfrak a)=\frac12N((2))=2$; for $w=4$, $C_K(0)=\frac34+\frac34+\frac12=2$; for $w=6$, $C_K(0)=\frac56+\frac12+\frac23=2$. Thus $D_K(0)=-2w_K$, proving (C.6). (Here we used the standard identity $\sum_{\mathfrak a\mid\mathfrak n}\Phi_K(\mathfrak a)=N\mathfrak n$.)

Finally, the functional equation of $\zeta_K$,
$$\zeta_K(s)=\frac{\gamma_K(1-s)}{\gamma_K(s)}\zeta_K(1-s),\qquad
\gamma_K(s)=|d_K|^{s/2}2(2\pi)^{-s}\Gamma(s),$$
gives
$$\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 =\frac{\gamma_K(z)^2\gamma_K(2-z)}{\gamma_K(z-1)\gamma_K(1-z)^2}\,
  \frac{\zeta_K(2-z)}{\zeta_K(1-z)^2},$$
and $1/\zeta_K(z)=\gamma_K(z)/\gamma_K(1-z)\zeta_K(1-z)^{-1}$; substituting into (C.2) gives (C.7). Notice that (C.7) is not a self-dual symmetry of $D_K$: the correction $C_K(z)$ transforms into a different term, reflecting the unit obstruction.

### 3.4 Spectral interpretation

Let $C_K^1$ be the compact norm-one idele class group and $\Gamma_K:=C_K^1/C_K^{1,0}$ its component group (compact totally disconnected). Its dual is the torsion group $T_K=\widehat{C_K^1}_{\rm tors}$ of finite-order characters, and the finite conductor $\mathfrak f_\chi$ is defined on $T_K$. Since $P_K(\mathfrak f)\le h_K^+\Phi_K(\mathfrak f)\le h_K^+N\mathfrak f$ and the number of integral ideals of norm $\le X$ is $O(X)$ (Minkowski/geometry of numbers), the counting function satisfies $S_K(X)=O(X^2)$. Hence the translation-invariant operator $\Delta_{K,R}$ on $L^2(\Gamma_K)$ with
$$\Delta_{K,R}\chi=\begin{cases}0,&\chi=1,\\ N(\mathfrak f_\chi)^2/R^2\,\chi,&\chi\ne1,\end{cases}
\qquad \chi\in T_K,$$
is self-adjoint with compact resolvent. Its spectral zeta is, for $\Re s>1$,
$$Z_{K,R}(s)=\sum_{\chi\ne1}\Bigl(\frac{N(\mathfrak f_\chi)^2}{R^2}\Bigr)^{-s}
 =R^{2s}D_K(2s).$$
For imaginary quadratic $K$, substituting (C.2) gives an explicit meromorphic continuation: the simple pole of $D_K$ at $z=2$ becomes a simple pole of $Z_{K,R}$ at $s=1$ with residue
$$\operatorname{Res}_{s=1}Z_{K,R}(s)=\frac{R^2}{2}\operatorname{Res}_{z=2}D_K(z)
 =\frac{R^2h_K\kappa_K}{2w_K\zeta_K(2)^2}.$$
The Mellin representation of the heat trace $\Theta_{K,R}(t)=\sum_{\chi}e^{-tN(\mathfrak f_\chi)^2/R^2}$ then gives the leading small-$t$ term
$\Theta_{K,R}(t)\sim \frac{R^2h_K\kappa_K}{2w_K\zeta_K(2)^2}\,t^{-1}$ (spectral dimension 2), and the poles at $s=\rho/2$ give the zero-pole correspondence. For $K=\mathbb Q$, $\Gamma_{\mathbb Q}=C_{\mathbb Q}^1$, $\kappa_{\mathbb Q}=1$, $D_{\mathbb Q}(z)=\zeta(z-1)/\zeta(z)^2$ (and the residue formula above with the convention $w=1$, since $\mathcal O_{\mathbb Q}^{\times,+}=\{1\}$), so everything reduces to m3's accepted theorem (e.g. residue $18R^2/\pi^4 t^{-1}$). We emphasize that for $K\ne\mathbb Q$ the full dual $\widehat{C_K^1}$ can contain infinite-order characters (e.g. archimedean-type Hecke characters, or circle-component characters for imaginary quadratic $K$); the operator above is the canonical one on the finite-order (torsion/conductor) sector. A conductor-only momentum on the full dual would give infinite multiplicities because infinitely many archimedean types share the same finite conductor.

---

## 4. Certified computations

The script [conductor_checks.py](conductor_checks.py) uses exact integer arithmetic (no floating point) to enumerate all integral ideals of norm $\le B$ in each quadratic ring $\mathcal O_K=\mathbb Z+\mathbb Z\omega$ via column Hermite normal forms, computes the unit image order $\rho_K(\mathfrak f)$, then $H_K(\mathfrak f)=h_K^+\Phi_K(\mathfrak f)/\rho_K(\mathfrak f)$, and finally $P_K(\mathfrak f)=\sum_{\mathfrak d\mid\mathfrak f}\mu_K(\mathfrak f/\mathfrak d)H_K(\mathfrak d)$ by Möbius inversion. It also computes the naive $Q_K(\mathfrak f)$ and checks $P_K\le h_K^+Q_K$. mpmath (60 digits) is used only for $\zeta_K$ and $L$-values; all identities with $\zeta_K$ are cross-checked against exact truncations with analytic tail bounds.

### 4.1 Imaginary quadratic fields

For all six fields $K=\mathbb Q(\sqrt{-1}),\mathbb Q(\sqrt{-3}),\mathbb Q(\sqrt{-2}),\mathbb Q(\sqrt{-5}),\mathbb Q(\sqrt{-7}),\mathbb Q(\sqrt{-11})$ (and also $\mathbb Q(\sqrt{-26})$, class number 6), with $B=20000$ (resp. $B=8000$ for $\mathbb Q(\sqrt{-26})$), the script verifies:
- $P_K(\mathfrak f)\ge0$, $h_K^+\mid P_K(\mathfrak f)$, $P_K(1)=h_K^+$;
- the convolution $\sum_{\mathfrak d\mid\mathfrak f}P_K(\mathfrak d)=H_K(\mathfrak f)$ for every enumerated ideal;
- $P_K(\mathfrak f)\le h_K^+Q_K(\mathfrak f)$ for every enumerated ideal;
- the prime-conductor formula $P_K(\mathfrak p)=h_K^+((N\mathfrak p-1)/w_K-1)$ for all prime ideals $\mathfrak p\notin\mathcal S_K$ with $N\mathfrak p\ge w_K+1$ (more than 2260 primes in each $B=20000$ field, 990 in $\mathbb Q(\sqrt{-26})$);
- the closed-form identity (C.2) versus the explicit formulas (C.3) at $z=3.7+0.6i$ to $>60$ digits;
- the functional equations for $\zeta_K$ and for $D_K$ (C.7) at sample complex points to $\sim10^{-60}$.

Key constants (mpmath 60 digits):

| $K$ | $d_K$ | $w_K$ | $h_K$ | $L(2,\chi_{d_K})$ | $\zeta_K(2)$ | $\kappa_K$ | $\operatorname{Res}_{z=2}D_K$ | asym. coeff. $\operatorname{Res}/2$ | $S(20000)/20000^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb Q(i)$ | $-4$ | 4 | 1 | 0.9159655941772190150546 | 1.5067030099229850308866 | $\pi/4=0.785398163397$ | 0.086491728886865008 | 0.0432458644434325 | 0.0432616925 |
| $\mathbb Q(\sqrt{-3})$ | $-3$ | 6 | 1 | 0.7813024128964862968672 | 1.2851909554841494029175 | $\pi/(3\sqrt3)=0.604599788078$ | 0.061007245817258070 | 0.0305036229086290 | 0.0305145900 |
| $\mathbb Q(\sqrt{-2})$ | $-8$ | 2 | 1 | 1.0647341710435033703928 | 1.7514175100868651336196 | $\pi/\sqrt8=1.110720734540$ | 0.181048740906018609 | 0.0905243704530093 | 0.0903922975 |
| $\mathbb Q(\sqrt{-5})$ | $-20$ | 2 | 2 | 1.1280433247409470728483 | 1.8555568937471206347627 | $1.404962946208$ | 0.408052760942809283 | 0.204026380471405 | 0.2035386900 |
| $\mathbb Q(\sqrt{-7})$ | $-7$ | 2 | 1 | 1.1519254705444910471017 | 1.8948414489688065289713 | $1.187410411724$ | 0.165357959550068252 | 0.0826789797750341 | 0.0829208600 |
| $\mathbb Q(\sqrt{-11})$ | $-11$ | 2 | 1 | 0.9095391053238837015321 | 1.4961318594779133782135 | $0.947225825099$ | 0.211584472055706216 | 0.105792236027853 | 0.1056825725 |
| $\mathbb Q(\sqrt{-26})$ | $-104$ | 2 | 6 | 1.1843971405741596153371 | 1.9482552052080629165068 | $1.848351028202$ | 1.460878231396851816 | 0.730439115698426 | 0.7276520625$^*$ |

$^*$ For $\mathbb Q(\sqrt{-26})$, $S(8000)/8000^2$. The agreement with the asymptotic coefficient is already visible at these cutoffs; the residual discrepancy is compatible with a power-saving Perron error from shifting the contour to $\Re z=1+\varepsilon$ and with the chosen cutoff $B$.

For $K=\mathbb Q(i)$ the script checks $\zeta_K(2)=\pi^2G/6$ ($G$ Catalan's constant) with discrepancy $0.0$ at 60-digit precision (i.e. below $10^{-59}$), and for $K=\mathbb Q(\sqrt{-3})$ the closed form of the residue in terms of $L(2,\chi_{-3})$ is
$\operatorname{Res}_{z=2}D_K=2/(\sqrt3\,\pi^3L(2,\chi_{-3})^2)$ (and similarly for the other $w=2$ fields from (C.4)). The special value checks give $D_K(0)=-8,-12,-4,-4,-4,-4,-4$ in the table order, matching $-2w_K$.

**Small values.** Selected exact values from [checks.txt](checks.txt):
- $K=\mathbb Q(i)$: $P(1)=1$, $P(\lambda)=0$, $P(\lambda^2)=0$, $P(\lambda^3)=0$, $P(\lambda^4)=1$, $P(\lambda^5)=2$, and for a split prime $\mathfrak p$ over $p\equiv1(4)$, $P(\mathfrak p)=(p-5)/4$ (e.g. $P(5\text{-prime})=0$, $P(13\text{-prime})=2$), while for the inert prime over $3$, $P((3))=(9-5)/4=1$.
- $K=\mathbb Q(\sqrt{-2})$: $P(1)=1$, $P(\mathfrak p_2)=0$, $P(\mathfrak p_2^2)=1$ (where $\mathfrak p_2=(\sqrt{-2})$, norm 2), $P(\mathfrak p_3)=0$ for the two split primes over $3$ (norm 3), $P(\mathfrak p_3^2)=2$.
- $K=\mathbb Q(\sqrt{-5})$: $P(1)=h_K=2$; for primes over $5$ (norm 5), $P=2$; for primes over $7$ (norm 7), $P=4$; etc.

**Non-multiplicativity of $P_K$.** Unlike $Q_K$, $P_K$ is not multiplicative. The script finds exact witnesses:
- $K=\mathbb Q(i)$: the two primes $\mathfrak p,\bar{\mathfrak p}$ over $5$ satisfy $P(\mathfrak p^2)=P(\bar{\mathfrak p}^2)=4$ but $P(\mathfrak p^2\bar{\mathfrak p}^2)=P((5)^2)=64\ne16$.
- $K=\mathbb Q(\sqrt{-3})$: $\mathfrak p_2=(2)$ (norm 4) and a prime $\mathfrak p_7$ over $7$ satisfy $P(\mathfrak p_2^2)=1$, $P(\mathfrak p_7^2)=6$, $P(\mathfrak p_2^2\mathfrak p_7^2)=54\ne6$.
- $K=\mathbb Q(\sqrt{-2})$: the two primes over $3$ satisfy $P(\mathfrak p_3^2)=P(\bar{\mathfrak p}_3^2)=2$ but $P(\mathfrak p_3^2\bar{\mathfrak p}_3^2)=8\ne4$.
- $K=\mathbb Q(\sqrt{-5})$: $\mathfrak p_2^2$ (norm 4) and a prime $\mathfrak p_3$ over $3$ satisfy $P(\mathfrak p_2^2)=2$, $P(\mathfrak p_3^2)=4$, $P(\mathfrak p_2^2\mathfrak p_3^2)=4\ne8$.

This non-multiplicativity is exactly the unit-index factor $\rho_K(\mathfrak f)$ in (A.1).

### 4.2 Rigorous tail certificates for the Dirichlet series

For the five class-number-one imaginary quadratic fields with $h_K=1$, the script computes the explicit constant $C_K$ in the geometric bound
$\#\{\text{integral ideals of norm}\le t\}\le C_Kt$ for $t\ge1$ (values $C_K=2.25,1.825\ldots,3.621\ldots,3.941\ldots,3.407\ldots$ for $\mathbb Q(i),\mathbb Q(\sqrt{-3}),\mathbb Q(\sqrt{-2}),\mathbb Q(\sqrt{-7}),\mathbb Q(\sqrt{-11})$). Since $P_K(\mathfrak f)\le h_K^+N\mathfrak f$, Stieltjes integration by parts gives for $\sigma>2$
$$\sum_{N\mathfrak f>B}P_K(\mathfrak f)N\mathfrak f^{-\sigma}
 \le h_K^+ C_K\,\frac{\sigma-1}{\sigma-2}\,B^{2-\sigma}. \tag{4.1}$$
The following table lists the discrepancy between the exact truncated sum over all ideals with $N\mathfrak f\le20000$ and the closed form (C.3); in every case it lies below the rigorous tail bound (4.1):

| $K$ | $s=3$: residual / bound | $s=4$: residual / bound | $s=5$: residual / bound |
|---|---|---|---|
| $\mathbb Q(i)$ | $4.32\cdot10^{-6}$ / $2.25\cdot10^{-4}$ | $1.08\cdot10^{-10}$ / $8.44\cdot10^{-9}$ | $3.60\cdot10^{-15}$ / $3.75\cdot10^{-13}$ |
| $\mathbb Q(\sqrt{-3})$ | $3.05\cdot10^{-6}$ / $1.83\cdot10^{-4}$ | $7.62\cdot10^{-11}$ / $6.85\cdot10^{-9}$ | $2.54\cdot10^{-15}$ / $3.04\cdot10^{-13}$ |
| $\mathbb Q(\sqrt{-2})$ | $9.06\cdot10^{-6}$ / $3.62\cdot10^{-4}$ | $2.27\cdot10^{-10}$ / $1.36\cdot10^{-8}$ | $7.56\cdot10^{-15}$ / $6.04\cdot10^{-13}$ |
| $\mathbb Q(\sqrt{-7})$ | $8.26\cdot10^{-6}$ / $3.94\cdot10^{-4}$ | $2.06\cdot10^{-10}$ / $1.48\cdot10^{-8}$ | $6.86\cdot10^{-15}$ / $6.57\cdot10^{-13}$ |
| $\mathbb Q(\sqrt{-11})$ | $1.06\cdot10^{-5}$ / $3.41\cdot10^{-4}$ | $2.65\cdot10^{-10}$ / $1.28\cdot10^{-8}$ | $8.83\cdot10^{-15}$ / $5.68\cdot10^{-13}$ |

For the class-number-two field $\mathbb Q(\sqrt{-5})$ and class-number-six $\mathbb Q(\sqrt{-26})$ the same exact enumeration gives residuals $5.1\cdot10^{-10}$, $1.7\cdot10^{-14}$ (resp. $1.15\cdot10^{-8}$, $9.6\cdot10^{-13}$) at $s=4,5$; no rigorous geometric $C_K$ is quoted there (the elementary bound is stated only for the $h_K=1$ fields; this is recorded as a minor omission, not an uncertainty in the identity).

### 4.3 Real quadratic fields and the unit obstruction

For $K=\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt3),\mathbb Q(\sqrt{26})$, the script enumerates all prime ideals of norm $\le4000$, computes the order of a generator of $\mathcal O_K^{\times,+}$ modulo each $\mathfrak p$ in the finite field $\mathbb F_{N\mathfrak p}$ (via factoring $N\mathfrak p-1$), and checks $P_K(\mathfrak p)=h_K^+((N\mathfrak p-1)/\rho_K(\mathfrak p)-1)$:

| $K$ | $h_K^+$ | generator $\varepsilon$ of $\mathcal O_K^{\times,+}$ | \# primes $N\le4000$ | $\sum i(\mathfrak p)$ | $\sum P(\mathfrak p)$ | \# with $P=0$ |
|---|---:|---|---:|---:|---:|---:|
| $\mathbb Q(\sqrt2)$ | 1 | $3+2\sqrt2=(1+\sqrt2)^2$ | 548 | 3535 | 2987 | 1 (only $\mathfrak p\mid2$) |
| $\mathbb Q(\sqrt5)$ | 1 | $(3+\sqrt5)/2=\varphi^2$ | 549 | 3945 | 3396 | 1 (only $\mathfrak p\mid2$) |
| $\mathbb Q(\sqrt3)$ | 2 | $2+\sqrt3$ | 551 | 3416 | 5730 | 218 |
| $\mathbb Q(\sqrt{26})$ | 2 | $51+10\sqrt{26}=(5+\sqrt{26})^2$ | 557 | 3661 | 6208 | 1 (only $\mathfrak p\mid2$) |

For $\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26})$, every totally positive unit is a square in $K$; hence for every odd-norm prime ideal the image lies in the squares and $i(\mathfrak p)\ge2$, which forces $P_K(\mathfrak p)\ge h_K^+$ (the single zero is the prime dividing $2$). For $\mathbb Q(\sqrt3)$, $2+\sqrt3$ is not a square in $K$; the zeros $P_K(\mathfrak p)=0$ are exactly the primes where $2+\sqrt3$ generates $\mathbb F_{N\mathfrak p}^\times$ (index 1), and their observed density $218/551\simeq0.396$ is compatible with the Artin primitive-root density. This is the concrete manifestation of the unit obstruction: $P_K(\mathfrak p)=0$ can occur with positive density, but the Chebotarev splitting set of Theorem D still gives positive density with $P_K(\mathfrak p)\ge h_K^+$, which is all that is needed for $D_K(s)\to\infty$ as $s\downarrow1$.

For example, the small-prime rows for $\mathbb Q(\sqrt3)$ are $(N\mathfrak p,\operatorname{ord}(\varepsilon),i,P)$: $(3,2,1,0)$, $(11,10,1,0)$ twice, $(13,12,1,0)$ twice, $(23,11,2,2)$ twice, $(25\text{ from }5,3,8,14)$. For $\mathbb Q(\sqrt{26})$, $(5,1,4,6)$ twice, $(13,2,6,10)$ etc.

### 4.4 Cross-checks and limitations of the numerics

- All integer quantities ($\Phi,H,\rho,P,Q$) are computed exactly; no floating point enters the nonnegativity, convolution or multiplicativity checks.
- All mpmath evaluations of $\zeta_K(s)=\zeta(s)L(s,\chi_{d_K})$ use the Hurwitz-zeta representation $L(s,\chi)=q^{-s}\sum_{a=1}^{q-1}\chi(a)\zeta(s,a/q)$ at 60 decimal digits; the functional-equation residuals are $\sim10^{-60}$.
- The Dirichlet series checks at $s=3,4,5$ are certified against (4.1) for the $h_K=1$ fields; for $h_K=2,6$ only numerical truncation residuals are reported.
- The script does not use interval arithmetic; precision of $\zeta_K$ evaluations is not itself a proof, but the exact integer checks plus the analytic tail bounds (4.1) certify the identities at the indicated precision.

---

## 5. Proved / computed / open ledger

### Proved (unconditional unless stated)

1. Ray class group order $|\mathrm{Cl}_{\mathfrak f\infty}|=h_K^+\Phi_K(\mathfrak f)/\rho_K(\mathfrak f)$ and the exact conductor Möbius formula $P_K=\mu_K*H_K$ (Theorem A, §1).
2. The exact general identity (A.1) and the identification $P_K(\mathfrak f)=h_K^+Q_K^+(\mathfrak f)$ (§1.3).
3. The naive series identity $\sum Q_K(\mathfrak f)N\mathfrak f^{-z}=\zeta_K(z-1)/\zeta_K(z)^2$ and the strict unit obstruction $P_K\ne h_K^+Q_K$ for every $K\ne\mathbb Q$ (Theorem B, §2).
4. Abscissa bounds $1\le\sigma_a(D_K)\le2$ and divergence $D_K(s)\to+\infty$ as $s\downarrow1$ for every $K$ of unit rank $\ge1$, via multiquadratic Chebotarev (Theorem D, §2.4).
5. The complete imaginary quadratic evaluation (C.2)-(C.3), including the three root-of-unity cases and all splitting types of $2$ for $w_K=2$ (Theorem C, §3).
6. Meromorphic continuation, simple pole at $z=2$ with residue (C.4), asymptotic (C.5) (with standard Dedekind zero-free region input), pole/RH criterion, zeros at $z=1$, special value $D_K(0)=-2w_K$, and functional equation (C.7) for imaginary quadratic $K$ (§3.3).
7. Non-multiplicativity of $P_K$ (exact counterexamples) and the compact-resolvent spectral-zeta/heat-trace interpretation on $L^2(\Gamma_K)$ (§3.4).

### Computed / certified

- Exact ideal enumeration up to $N\le20000$ (resp. $8000$) for seven imaginary quadratic fields; verification of $P\ge0$, $h^+\mid P$, convolution, prime-conductor formulas, and all listed special values.
- 60-digit evaluation of residues, asymptotic constants, $L(2,\chi_D)$, functional equations for $\zeta_K$ and $D_K$; rigorous tail certificates (4.1) for five $h_K=1$ fields at $s=3,4,5$.
- Prime-ideal statistics for four real quadratic fields up to norm 4000, including the positive-density zero phenomenon for $\mathbb Q(\sqrt3)$.

### Open / not established here

1. **Abscissa for unit rank $\ge1$.** We prove $1\le\sigma_a(D_K)\le2$ and divergence at $s=1$, but do not determine whether $\sigma_a(D_K)=1$ (and whether the singularity at $s=1$ is a pole, a logarithmic branch point, or worse) for a general number field of positive unit rank. For real quadratic fields the natural expectation (Artin/Hooley-type) is a simple pole at $s=1$ and linear growth $S_K(X)\asymp X$; this is not proved here and would require uniform average bounds for unit indices (Hooley/GRH-type input). The observed zero-density for $\mathbb Q(\sqrt3)$ shows one cannot expect $P_K(\mathfrak p)\ge h_K^+$ for all primes.
2. **Fixed archimedean conductor.** We sum over all archimedean sign characters. Counting primitive Hecke characters of exact conductor modulus $\mathfrak f\mathfrak m_\infty$ with a fixed subset $\mathfrak m_\infty$ of real places requires an extra inclusion-exclusion over signs; not carried out here (it would follow by the same exact sequence with restricted sign group).
3. **Full dual group.** For $K\ne\mathbb Q$, $C_K^1$ has infinite-order (archimedean-type) characters beyond the torsion group $T_K$; the conductor-momentum operator is defined here on the canonical finite-order sector $L^2(\Gamma_K)$. A spectral zeta involving archimedean types and conductors simultaneously is not developed here.
4. **Zeros of $D_K$.** We classify poles of $D_K$ but not its zeros (beyond $z=1$). The equation $D_K(z)=0$ couples $\zeta_K(z-1)$ and the finite polynomial $C_K(z)$; no RH-type interpretation of its zeros is claimed.
5. **General number fields of unit rank $\ge1$ beyond the general identity (A.1).** We do not evaluate the unit index sum in closed form for real quadratic or higher-degree fields; only the obstruction and positive-density results are proved. In particular no residue/asymptotic at $s=2$ is claimed for them (the naive residue would ignore units).
6. **Numerical $C_K$ tail bounds for $h_K>1$.** Tail certificates (4.1) are given only for $h_K=1$; for $h_K=2,6$ the checks are numerical truncations. Extending the elementary geometric bound to ideal classes is routine via Minkowski representatives but not implemented.
7. **p-adic / interpolation questions** (direction g) are not addressed; they belong to another member.

### Failed attempts / warnings recorded

- A first draft treated the denominator correction as $1/(4\zeta_K)$ with ratio $\zeta_K(z-1)/\zeta_K(z)^2$; numerical checks caught the missing factor and, separately, the Dedekind residue $\kappa_K$ (which is $1$ for $\mathbb Q$ but not for number fields). The corrected formulas (C.3)-(C.4) were then certified against exact partial sums and the geometric tail bound.
- The naive guess $P_K(\mathfrak f)=h_K^+Q_K(\mathfrak f)$ is false for every $K\ne\mathbb Q$ by §2.3; the numerical nonmultiplicativity witnesses in §4.1 show explicitly why no Euler product over ideals can hold for $P_K$ in the presence of nontrivial totally positive units.
- A direct attempt to use the crude lower bound $\rho_K(\mathfrak p)\ge c\log N\mathfrak p$ gives only $\sigma_a\le2$ and no divergence at $s=1$; the Chebotarev square-splitting argument of §2.4 is the correct replacement.
- The statement “$P_K(\mathfrak p)\ge h_K^+$ for all but finitely many $\mathfrak p$” is **false** in general, as shown by $\mathbb Q(\sqrt3)$ where $P_K(\mathfrak p)=0$ on a positive-density set of primes; only the positive-density splitting set of Theorem D is guaranteed.

---

## References to inputs used

- `.ultramath/smxvenfuf/m3/report.md`: the $\mathbb Q$ conductor series $\zeta(z-1)/\zeta(z)^2$, spectral zeta, pole/RH classification, heat trace.
- `.ultramath/smxvday9w/m1/report.md`: $L$-value factorizations and the real quadratic example $\mathbb Q(\sqrt{26})$ (class number 2); $\zeta_{\mathbb Q(\sqrt{26})}(s)=\zeta(s)L(s,\chi_{104})$ is used in the numerical checks.
- `.ultramath/smxvenfuf/m2/report.md`, `.ultramath/smxvday9w/m2/report.md`: local $p$-adic spectral zetas and prime-zeta obstructions; not re-proved here.

*End of report.*
