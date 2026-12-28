# Shintani cone decompositions and exact partial-zeta L-value identities for real quadratic fields

**Swarm smxvgr9e1, member m2 (direction d9).**
Object: narrow partial zeta functions of real quadratic fields, their Shintani cone decomposition, and exact special-value identities at all integers, with the principal test field $K=\mathbf Q(\sqrt{26})$ (discriminant $104=8\cdot 13$, class number $2$) and comparison with the $S_{10}$ identity of `.ultramath/smxvday9w/m1/report.md`.

All claims below are proved in this file or reduced to explicitly named standard theorems. Exact rational computations are in `partial_zeta_values.py` (output `partial_zeta_values.txt`), PARI/GP field certifications in `certify_fields.gp` (`certify_fields.txt`), and Shintani-cone checks in `shintani_cone_check.py` (`shintani_cone_check.txt`).  
All files are in `.ultramath/smxvgr9e1/m2/`.

---

## 0. Summary of results

1. **Shintani fundamental-cone theorem for real quadratic fields** (Theorem 1.2): for a real quadratic field $K=\mathbf Q(\sqrt d)$ with fundamental totally positive unit $\varepsilon_+$, the explicit cone
   $$C(1,\varepsilon_+)=\{x\in K_+:\ 1\le \sigma_1(x)/\sigma_2(x)\le \varepsilon_1^2\}$$
   is a fundamental domain for $\mathcal O_K^{\times,+}$ and every narrow partial zeta function is a single Shintani cone zeta $\zeta_{a,C}(s)=\sum_{\alpha\in a\cap C}N(\alpha)^{-s}$ (with one boundary ray removed). The finite Shintani parallelepiped $\Pi'=a\cap((0,1]v_1+[0,1)v_2)$ has size equal to the lattice index; explicit data for $\mathbf Q(\sqrt2),\mathbf Q(\sqrt5),\mathbf Q(\sqrt{26})$ are computed and checked numerically (Theorem 1.3 and §4).

2. **Exact narrow partial-zeta factorization** (Theorem 2.2): let $K$ be real quadratic with narrow class number $2$ and genus factorization $D=D_1D_2$ into fundamental discriminants. Then the two narrow partial zetas are
   $$\zeta_{[\pm]}^+(s)=\frac12\left(\zeta(s)L(s,\chi_D)\ \pm\ L(s,\chi_{D_1})L(s,\chi_{D_2})\right) \qquad (\Re s>1),$$
   and hence meromorphically on $\mathbf C$. For $K=\mathbf Q(\sqrt{26})$ this gives $\zeta_{[1]}^+(3)=S_{10}=\frac12(\zeta(3)L(3,\chi_{104})+L(3,\chi_8)L(3,\chi_{13}))$, recovering the identity used in the companion report, and extends it to all complex $s$ and all integers.

3. **Exact negative-integer values and parity dichotomy** (Theorem 3.1): for all $m\ge1$,
   $$\zeta_{[\pm]}^+(-m)=\frac12\left(\zeta(-m)L(-m,\chi_D)\pm L(-m,\chi_{D_1})L(-m,\chi_{D_2})\right),$$
   a rational number expressible by generalized Bernoulli numbers
   $$L(-m,\chi)=\frac{B_{m+1,\chi_D}}{(m+1)^2}\ \text{etc.}$$
   with exact parity rules: if $D_1,D_2>0$ both partial zetas vanish at every negative even integer and are nonzero rationals at negative odd integers; if $D_1,D_2<0$ they are equal at negative odd integers and opposite nonzero rationals at negative even integers; if $D_1D_2<0$ they are equal and vanish exactly at negative even integers. Tables for $D=8,5,13,104,24,12,28$ are certified.

4. **Self-dual ratio and rational positive-even values** (Theorem 3.2): for $D=D_1D_2>0$ with $D_i$ fundamental and positive, put
   $$R_D(s)=\frac{L(s,\chi_{D_1})L(s,\chi_{D_2})}{\zeta(s)L(s,\chi_D)}.$$
   Then $R_D(s)=R_D(1-s)$ exactly, and for every $k\ge1$
   $$R_D(2k)=\frac{B_{2k,\chi_{D_1}}B_{2k,\chi_{D_2}}}{B_{2k}B_{2k,\chi_D}}\in\mathbf Q.$$
   Equivalently,
   $$\zeta_{[\pm]}^+(2k)=\frac{1\pm R_D(2k)}2\,\zeta_K(2k)
   =\frac{1\pm R_D(2k)}2\,
   \frac{\sqrt D\,(2\pi)^{4k}B_{2k}B_{2k,\chi_D}}{4(2k)!^2 D^{2k}} ,$$
   and the ratios satisfy the exact duality
   $$\frac{\zeta_{[1]}^+(2k)}{\zeta_{[P]}^+(2k)}
   =\frac{1+R_D(2k)}{1-R_D(2k)}
   =\frac{\zeta_{[1]}^+(1-2k)}{\zeta_{[P]}^+(1-2k)}\qquad(k\ge1).$$
   For $\mathbf Q(\sqrt{26})$: $R_{104}(2)=12/25$, $R_{104}(4)=38280/43679$, $R_{104}(6)=3044196036/3141650005$, and the common ratios at $2k$ and $1-2k$ are respectively $37/13$, $81959/5399$, $6185846041/97453969$, $\dots$ (Table 3).

5. **Sharp parity obstruction** (Proposition 3.4): if one of the fundamental discriminant factors $D_i$ is negative (e.g. $D=12=(-3)(-4)$ or $D=24=(-8)(-3)$), then $\chi_{D_i}$ is odd and $B_{2k,\chi_{D_i}}=0$ for all $k\ge1$; the positive-even rational Bernoulli formula collapses to $0/0$, while $L(2k,\chi_{D_i})$ is a critical value of opposite parity. For $D=12$, $R_{12}(2)$ involves Catalan's constant $G=L(2,\chi_{-4})$. Thus the rational quotient law of Theorem 3.2 is special to the totally positive genus splitting $D_1,D_2>0$ (e.g. $104=8\cdot13$, $40=8\cdot5$, etc.).

---

## 1. Narrow partial zetas and the Shintani cone

### 1.1 Conventions

Let $K=\mathbf Q(\sqrt d)$ be real quadratic with ring of integers $\mathcal O_K$, discriminant $D$, embeddings $\sigma_1,\sigma_2$, and totally positive cone $K_+=\{x\in K:\sigma_1(x)>0,\sigma_2(x)>0\}$.
For a fractional ideal $a$, let $[a]^+\in Cl_K^+$ be its narrow ideal class and define
$$\zeta_{[a]}^+(s)=\sum_{\substack{I\subset\mathcal O_K\ \mathrm{integral}\\ [I]^+=[a]^+}} N(I)^{-s}.$$
Let $\mathcal O_K^{\times,+}=\{u\in\mathcal O_K^\times:u\gg0\}$ be the totally positive units. By Dirichlet's unit theorem $\mathcal O_K^{\times,+}=\langle \varepsilon_+\rangle$ for a unique fundamental unit $\varepsilon_+>1$ (in the first embedding).

### 1.2 Shintani fundamental cone and parallelepiped

**Theorem 1.1 (fundamental domain).** Put
$$C=C(1,\varepsilon_+)=\mathbf R_{\ge0}\,1+\mathbf R_{\ge0}\,\varepsilon_+\subset \mathbf R^2,$$
identified with a cone in $K_+$ via $\alpha\mapsto(\sigma_1(\alpha),\sigma_2(\alpha))$. Then the sets $\varepsilon_+^k C$, $k\in\mathbf Z$, are pairwise disjoint up to boundary rays and cover $K_+$. Consequently, with the half-open convention $C^\circ=C\setminus \mathbf R_{>0}\varepsilon_+$ (include the ray $\mathbf R_{>0}1$, exclude $\mathbf R_{>0}\varepsilon_+$), every orbit of $\mathcal O_K^{\times,+}$ on $K_+$ has a unique representative in $C^\circ$.

*Proof.* In embedding coordinates multiplication by $\varepsilon_+$ sends the slope $t=x_1/x_2$ to $t\,(\varepsilon_1/\varepsilon_2)=t\,\varepsilon_1^2$, because $N(\varepsilon_+)=\varepsilon_1\varepsilon_2=1$. The slopes of $C$ run over $[1,\varepsilon_1^2]$. Hence the intervals $[\varepsilon_1^{2k},\varepsilon_1^{2k+2})$ partition $(0,\infty)$; the statement follows. $\square$

**Theorem 1.2 (Shintani decomposition of narrow partial zetas).** Let $a$ be a fractional ideal and let $c>0$ be the least positive rational with $c\in a$; put $v_1=c\in a$, $v_2=c\varepsilon_+\in a$. Let
$$\Pi'(a)=\left\{\alpha\in a:\ \alpha=x_1v_1+x_2v_2,\ 0<x_1\le1,\ 0\le x_2<1\right\}.$$
Then $\Pi'(a)$ is finite, and every nonzero $\alpha\in a\cap C^\circ$ has a unique representation
$$\alpha=w+m_1v_1+m_2v_2,\qquad w\in\Pi'(a),\quad (m_1,m_2)\in\mathbf Z_{\ge0}^2.$$
Consequently, for $\Re s>1$,
$$\zeta_{[a]^{-1}}^+(s)=N(a)^s\sum_{\alpha\in a\cap C^\circ}N(\alpha)^{-s}
=N(a)^s\left(\sum_{\alpha\in a\cap C}N(\alpha)^{-s}-\sum_{m\ge1}N(mv_1)^{-s}\right),$$
where the subtracted ray is one of the two boundary rays (the other is identified by the unit action).

*Proof.* The cone $C$ is a rational simplicial cone with respect to the lattice $a$: its primitive lattice generators are $v_1$ and $v_2$. The quotient $a/(\mathbf Z v_1+\mathbf Z v_2)$ has $[a:\mathbf Z v_1+\mathbf Z v_2]$ cosets, represented by the half-open parallelogram $\{x_1v_1+x_2v_2:0<x_1\le1,\ 0\le x_2<1\}$. For a nonzero $\alpha=t_1v_1+t_2v_2\in a\cap C^\circ$ we have $t_1>0$ (the ray $t_1=0$ is exactly the excluded ray $\mathbf R_{>0}v_2$). Write $t_1=n_1+x_1$ with $n_1=\lceil t_1\rceil-1\ge0$ and $x_1=t_1-n_1\in(0,1]$, and $t_2=n_2+x_2$ with $n_2=\lfloor t_2\rfloor\ge0$ and $x_2=t_2-n_2\in[0,1)$. Then $w=x_1v_1+x_2v_2=\alpha-n_1v_1-n_2v_2\in a\cap\Pi'(a)$; this is unique because the fractional parts $(x_1,x_2)$ are. The index formula gives finiteness.

For the partial zeta: the map $\alpha\mapsto(\alpha)$ from $a\cap C^\circ$ modulo units to integral ideals in the class of $a^{-1}$ is bijective; more precisely, for $\alpha\in a$, $I=( \alpha )a^{-1}$ is an integral ideal of class $[a]^{-1}$ with $N(I)=N(\alpha)/N(a)$, and every integral ideal in $[a]^{-1}$ arises uniquely from a $u$-orbit in $a_+$. Theorem 1.1 selects a unique representative in $C^\circ$; hence the equality. The boundary rays of the closed cone $C$ are $m v_1$ and $m v_2$, and multiplication by $\varepsilon_+$ identifies them; the half-open convention removes the ray $m v_2$. Since $N(\varepsilon_+)=1$, both rays carry the same weight $N(mv_1)^{-s}$; this gives the displayed subtraction. $\square$

**Theorem 1.3 (explicit parallelepipeds).** In the three fields below the data are as follows (all verified exactly by `shintani_cone_check.py`).

| field | $\varepsilon_+$ | basis of $a$ | $v_1,v_2$ | $|\Pi'(a)|$ | points of $\Pi'(a)$ |
|---|---|---|---|---|---|
| $\mathbf Q(\sqrt2)$ | $3+2\sqrt2$ | $1,\sqrt2$ | $1,\varepsilon_+$ | $2$ | $1$ ($x=(1,0)$), $2+\sqrt2$ ($x=(1/2,1/2)$) |
| $\mathbf Q(\sqrt5)$ | $\frac{3+\sqrt5}{2}$ | $1,\phi$ | $1,\varepsilon_+$ | $1$ | $1$ ($x=(1,0)$) |
| $\mathbf Q(\sqrt{26})$, $a=\mathcal O_K$ | $51+10\sqrt{26}$ | $1,\sqrt{26}$ | $1,\varepsilon_+$ | $10$ | $1$ ($x=(1,0)$), $5j+1+j\sqrt{26}$ ($j=1,\dots,9$) |
| $\mathbf Q(\sqrt{26})$, $a=P=(5,\sqrt{26}-1)$ | $51+10\sqrt{26}$ | $5,\sqrt{26}-1$ | $5,5\varepsilon_+$ | $50$ | 50 points (first: $5$, $9+\sqrt{26}$, $13+2\sqrt{26}$, $17+3\sqrt{26}$, $21+4\sqrt{26},\dots$) |

Here for $\mathbf Q(\sqrt{26})$, $P=(5,\sqrt{26}-1)$ is the nonprincipal ideal of norm $5$ generating $Cl_K^+\cong\mathbf Z/2$ (certified by PARI in `certify_fields.txt`).

*Proof.* Direct computation: the index of $\mathbf Zv_1+\mathbf Zv_2$ in $a$ is $|\det(\sigma_i(v_j))|/\operatorname{covol}(a)$ and equals the cardinality of $\Pi'$. The coordinate matrices printed by the script are:
$M=\begin{pmatrix}1&-3/2\\0&1/2\end{pmatrix}$ for $\mathbf Q(\sqrt2)$,
$M=\begin{pmatrix}1&-1\\0&1\end{pmatrix}$ for $\mathbf Q(\sqrt5)$,
$M=\begin{pmatrix}1&-51/10\\0&1/10\end{pmatrix}$ for $\mathcal O_{\mathbf Q(\sqrt{26})}$,
$M=\begin{pmatrix}1&-1.22\\0&0.02\end{pmatrix}$ for $P$. $\square$

---

## 2. Exact narrow partial-zeta factorization

### 2.1 Class-group characters

Let $h^+=|Cl_K^+|$ and let $\widehat{Cl_K^+}$ be the group of characters. For each character $\eta$ let $L(s,\eta)$ be the Hecke $L$-function of the ideal class character (extended by $0$ on ideals divisible by the conductor). By orthogonality of characters on the finite abelian group $Cl_K^+$,
$$\zeta_{[c]}^+(s)=\frac1{h^+}\sum_{\eta\in\widehat{Cl_K^+}}\overline{\eta(c)}\,L(s,\eta)\qquad(\Re s>1). \tag{2.1}$$
This is standard: expand $L(s,\eta)=\sum_I\eta(I)N(I)^{-s}$ and sum over $\eta$ using $\sum_\eta \overline{\eta(c)}\eta(I)=h^+$ if $[I]^+=[c]^+$ and $0$ otherwise.

### 2.2 Narrow class number two and the genus field

Assume now $h^+=2$, so $Cl_K^+\cong\mathbf Z/2$. Let $\eta$ be its nontrivial character. Let $D=D_1D_2$ be a factorization of the fundamental discriminant $D$ into two fundamental discriminants; write $L=\mathbf Q(\sqrt{D_1},\sqrt{D_2})$, a biquadratic field containing $K=\mathbf Q(\sqrt D)$. This is the genus field of $K$; by genus theory it is the quadratic extension of $K$ inside the narrow Hilbert class field corresponding to $\eta$ (standard class field theory; equivalently it is the unique quadratic extension of $K$ unramified outside the infinite places, which exists because $h^+=2$).

**Theorem 2.1 (Artin/Dedekind factorization).** With the notation above,
$$L(s,\eta)=\frac{\zeta_L(s)}{\zeta_K(s)}
=L(s,\chi_{D_1})L(s,\chi_{D_2}). \tag{2.2}$$

*Proof.* The biquadratic field $L$ has the four Dirichlet characters $1,\chi_{D_1},\chi_{D_2},\chi_{D_1D_2}=\chi_D$ as characters of $\operatorname{Gal}(L/\mathbf Q)$. Dedekind zeta functions of abelian extensions factor over the characters of the Galois group (Euler factors: at an unramified prime $p$, the splitting type is determined by the values $\chi_{D_i}(p)$, and both sides have the same local factors; ramified primes follow from the conductor-discriminant identity or continuity). Hence
$$\zeta_L(s)=\zeta(s)L(s,\chi_{D_1})L(s,\chi_{D_2})L(s,\chi_D).$$
Since $\zeta_K(s)=\zeta(s)L(s,\chi_D)$ and $L/K$ is quadratic with nontrivial character $\eta$ corresponding to the quadratic extension $L/K$, Artin's definition gives $L(s,\eta)=\zeta_L(s)/\zeta_K(s)$. $\square$

**Theorem 2.2 (narrow partial zetas for $h^+=2$).** Let $K$ be real quadratic with $h^+=2$ and genus factorization $D=D_1D_2$ into fundamental discriminants. Then
$$\zeta_{[1]}^+(s)=\frac12\Big(\zeta(s)L(s,\chi_D)+L(s,\chi_{D_1})L(s,\chi_{D_2})\Big), \tag{2.3}$$
$$\zeta_{[P]}^+(s)=\frac12\Big(\zeta(s)L(s,\chi_D)-L(s,\chi_{D_1})L(s,\chi_{D_2})\Big), \tag{2.4}$$
where $[1]$ is the principal narrow class and $[P]$ the nonprincipal one. Both identities extend meromorphically to $\mathbf C$.

*Proof.* Apply (2.1) with $h^+=2$: the trivial character contributes $L(s,\eta_0)=\zeta_K(s)=\zeta(s)L(s,\chi_D)$; the nontrivial character contributes $\eta(c)=\pm1$, and $L(s,\eta)=L(s,\chi_{D_1})L(s,\chi_{D_2})$ by Theorem 2.1. $\square$

**Corollary 2.3 ($\mathbf Q(\sqrt{26})$).** Here $D=104=8\cdot13$, $h=h^+=2$, and
$$\zeta_{[1]}^+(s)=\frac{\zeta(s)L(s,\chi_{104})+L(s,\chi_8)L(s,\chi_{13})}{2},$$
$$\zeta_{[P]}^+(s)=\frac{\zeta(s)L(s,\chi_{104})-L(s,\chi_8)L(s,\chi_{13})}{2}. \tag{2.5}$$
At $s=3$, the first identity is precisely $S_{10}$ of `.ultramath/smxvday9w/m1/report.md`:
$$S_{10}=\zeta_{[1]}^+(3)=\frac{\zeta(3)L(3,\chi_{104})+L(3,\chi_8)L(3,\chi_{13})}{2}. \tag{2.6}$$
Thus (2.5) is the exact all-$s$ extension of the $S_{10}$ identity, and (2.6) shows the arithmetic meaning of $S_{10}$: it is the principal narrow partial zeta function at $s=3$.

*Proof.* Combine Theorem 2.2 with the PARI-certified invariants of $K$: $h=h^+=2$, fundamental unit $5+\sqrt{26}$ of norm $-1$ (so $h^+=h=2$), and $Cl_K^+$ generated by $P=(5,\sqrt{26}-1)$ (see `certify_fields.txt`, `bnfcertify=1`). $\square$

### 2.3 Other certified examples

`certify_fields.txt` gives (all with PARI `bnfcertify=1`):

| $K$ | $D$ | $h$ | $h^+$ | fundamental unit | factor $D=D_1D_2$ |
|---|---|---|---|---|---|
| $\mathbf Q(\sqrt2)$ | $8$ | $1$ | $1$ | $1+\sqrt2$ | — |
| $\mathbf Q(\sqrt3)$ | $12$ | $1$ | $2$ | $2+\sqrt3$ | $(-3)(-4)$ |
| $\mathbf Q(\sqrt5)$ | $5$ | $1$ | $1$ | $\frac{1+\sqrt5}{2}$ | — |
| $\mathbf Q(\sqrt6)$ | $24$ | $1$ | $2$ | $5+2\sqrt6$ | $(-8)(-3)$ |
| $\mathbf Q(\sqrt7)$ | $28$ | $1$ | $2$ | $8+3\sqrt7$ | $(-4)(-7)$ |
| $\mathbf Q(\sqrt{13})$ | $13$ | $1$ | $1$ | $\frac{3+\sqrt{13}}{2}$ | — |
| $\mathbf Q(\sqrt{26})$ | $104$ | $2$ | $2$ | $5+\sqrt{26}$ | $8\cdot13$ |

For $h^+=1$, $\zeta_{[1]}^+(s)=\zeta_K(s)=\zeta(s)L(s,\chi_D)$.

---

## 3. Special values

### 3.1 Standard inputs

We use the following standard classical facts (Dirichlet; provable by Poisson summation, and stated explicitly as inputs):

**(D1) Functional equation.** For a primitive Dirichlet character $\chi$ modulo $f$, parity $a\in\{0,1\}$ defined by $\chi(-1)=(-1)^a$, and completed function
$$\Lambda(s,\chi)=\left(\frac{f}{\pi}\right)^{(s+a)/2}\Gamma\!\left(\frac{s+a}{2}\right)L(s,\chi),$$
one has $\Lambda(s,\chi)=\varepsilon(\chi)\Lambda(1-s,\overline{\chi})$ with $|\varepsilon(\chi)|=1$. For a real primitive quadratic character $\chi_D$ of fundamental discriminant $D>0$ (even), $f=D$ and the Gauss sum is $\tau(\chi_D)=\sqrt D$, hence $\varepsilon(\chi_D)=1$ and $\Lambda(s,\chi_D)=\Lambda(1-s,\chi_D)$.

**(D2) Values at nonpositive integers.** For $n\ge1$,
$$L(1-n,\chi)=-\frac{B_{n,\chi}}{n},\qquad B_{n,\chi}=f^{\,n-1}\sum_{a=1}^{f}\chi(a)B_n\!\left(\frac af\right),$$
where $B_n(x)$ are the Bernoulli polynomials with generating function $\sum_{n\ge0}B_n(x)t^n/n!=te^{xt}/(e^t-1)$. In particular $B_{n,\chi}=0$ unless $\chi(-1)=(-1)^n$. Also $\zeta(-m)=-B_{m+1}/(m+1)$.

**(D3) Values at positive even integers.** For primitive even $\chi$ modulo $f$ and $k\ge1$,
$$L(2k,\chi)=\frac{(-1)^{k+1}\tau(\chi)}{2}\left(\frac{2\pi}{f}\right)^{2k}\frac{B_{2k,\overline\chi}}{(2k)!},
\qquad
\zeta(2k)=\frac{(-1)^{k+1}B_{2k}(2\pi)^{2k}}{2(2k)!}.$$
For real quadratic $\chi_D$ with $D>0$, $\tau(\chi_D)=\sqrt D$, so
$$\frac{L(2k,\chi_D)}{\zeta(2k)}=\frac{\sqrt D\,B_{2k,\chi_D}}{D^{2k}B_{2k}}. \tag{3.1}$$

### 3.2 Negative integers

**Theorem 3.1 (exact values at $s=-m$).** Let $K$ be real quadratic with fundamental discriminant $D$ and narrow class number $2$ with genus factorization $D=D_1D_2$. For every integer $m\ge1$, with $[\pm]=[1],[P]$,
$$\zeta_{[\pm]}^+(-m)=\frac12\left(-\frac{B_{m+1}}{m+1}\right)\left(-\frac{B_{m+1,\chi_D}}{m+1}\right)
\pm\frac12\left(-\frac{B_{m+1,\chi_{D_1}}}{m+1}\right)\left(-\frac{B_{m+1,\chi_{D_2}}}{m+1}\right). \tag{3.2}$$
Equivalently,
$$\zeta_{[\pm]}^+(-m)=\frac{B_{m+1}B_{m+1,\chi_D}\ \pm\ B_{m+1,\chi_{D_1}}B_{m+1,\chi_{D_2}}}{2(m+1)^2}. \tag{3.3}$$
All these numbers are rational. The vanishing pattern is:
- if $D_1,D_2>0$: $\zeta_{[1]}^+(-m)=\zeta_{[P]}^+(-m)=0$ for every even $m\ge2$; for odd $m\ge1$ both are nonzero rationals;
- if $D_1,D_2<0$: for odd $m$ the two values are equal and nonzero; for even $m$ they are opposite and nonzero;
- if $D_1D_2<0$: the two values are equal for all $m$, and vanish precisely for even $m$ (when $\zeta_K(-m)=0$).

*Proof.* Insert (2.3)–(2.4) and use (D2). The parity statements follow from the criterion $B_{n,\chi}\ne0\Rightarrow\chi(-1)=(-1)^n$ and $B_{2j+1}=0$ for $j\ge1$ (and $B_1=-1/2$). For the third line note $L(-m,\chi_{D_i})=0$ for one of the two factors for every $m$ because $\chi_{D_1}$ and $\chi_{D_2}$ have opposite parities. $\square$

Exact tables for $m=1,\dots,8$ in all seven fields, and $m=1,\dots,10$ for $\mathbf Q(\sqrt{26})$, are in `partial_zeta_values.txt` and reproduced in §5.

### 3.3 Positive even integers and the self-dual ratio

**Theorem 3.2.** Let $D=D_1D_2$ with $D_1,D_2>0$ fundamental discriminants and let $R_D(s)$ be as in the introduction. Then:
1. $R_D(s)=R_D(1-s)$ as meromorphic functions on $\mathbf C$.
2. For every $k\ge1$,
   $$R_D(2k)=\frac{B_{2k,\chi_{D_1}}B_{2k,\chi_{D_2}}}{B_{2k}B_{2k,\chi_D}}\in\mathbf Q. \tag{3.4}$$
3. For every $k\ge1$,
   $$\zeta_{[\pm]}^+(2k)=\frac{1\pm R_D(2k)}2\,\zeta_K(2k), \tag{3.5}$$
   and
   $$\zeta_K(2k)=\frac{\sqrt D\,(2\pi)^{4k}B_{2k}B_{2k,\chi_D}}{4(2k)!^2D^{2k}}. \tag{3.6}$$
4. The ratio duality holds:
   $$\frac{\zeta_{[1]}^+(2k)}{\zeta_{[P]}^+(2k)}
   =\frac{1+R_D(2k)}{1-R_D(2k)}
   =\frac{\zeta_{[1]}^+(1-2k)}{\zeta_{[P]}^+(1-2k)} \qquad(k\ge1). \tag{3.7}$$

*Proof.* (1) By (D1), $\Lambda(s,\chi)=\Lambda(1-s,\chi)$ for each of $\chi_{D_1},\chi_{D_2},\chi_D$ and for $\zeta$. Since
$$L(s,\chi)=\Lambda(s,\chi)\frac{\pi^{s/2}}{f^{s/2}\Gamma(s/2)},\qquad
\zeta(s)=\Lambda_\zeta(s)\frac{\pi^{s/2}}{\Gamma(s/2)},$$
the factors $\pi^{s/2}/\Gamma(s/2)$ cancel in $R_D(s)$, and the remaining $f^{s/2}$-factors cancel because $(D_1D_2)^{s/2}=D^{s/2}$. Hence $R_D(s)=\Lambda(s,\chi_{D_1})\Lambda(s,\chi_{D_2})/(\Lambda_\zeta(s)\Lambda(s,\chi_D))$, which is invariant under $s\mapsto1-s$.

(2) Apply (D3) to each of the four $L$-functions and divide; the Gauss sums contribute
$$\frac{\sqrt{D_1}\sqrt{D_2}}{\sqrt D}=1,$$
and the conductors contribute
$$\frac{D^{2k}}{D_1^{2k}D_2^{2k}}=1,$$
while the signs $((-1)^{k+1})^2$ cancel and the powers of $2\pi$ and $(2k)!$ cancel. This gives (3.4).

(3) Equation (3.5) is just (2.3)–(2.4) divided by $\zeta_K(2k)=\zeta(2k)L(2k,\chi_D)$. Equation (3.6) follows from (D3) multiplied:
$$\zeta(2k)L(2k,\chi_D)
=\frac{(-1)^{k+1}B_{2k}(2\pi)^{2k}}{2(2k)!}
\cdot\frac{(-1)^{k+1}\sqrt D}{2}\left(\frac{2\pi}{D}\right)^{2k}\frac{B_{2k,\chi_D}}{(2k)!}.$$

(4) By (2.3)–(2.4), $\zeta_{[1]}^+(s)/\zeta_{[P]}^+(s)=(1+R_D(s))/(1-R_D(s))$. At $s=2k$ this is $(1+R_D(2k))/(1-R_D(2k))$; at $s=1-2k$, use $R_D(1-2k)=R_D(2k)$ from (1). $\square$

**Corollary 3.3 ($\mathbf Q(\sqrt{26})$).** With $\chi_8,\chi_{13},\chi_{104}$:
$$R_{104}(2k)=\frac{B_{2k,\chi_8}B_{2k,\chi_{13}}}{B_{2k}B_{2k,\chi_{104}}}, \tag{3.8}$$
and
$$\zeta_{[1]}^+(2k)=\frac{1+R_{104}(2k)}2\zeta_K(2k),\qquad
\zeta_{[P]}^+(2k)=\frac{1-R_{104}(2k)}2\zeta_K(2k). \tag{3.9}$$
For $k=1,2,3$:
$$R_{104}(2)=\frac{12}{25},\quad
R_{104}(4)=\frac{38280}{43679},\quad
R_{104}(6)=\frac{3044196036}{3141650005},$$
and the ratios $\zeta_{[1]}^+/\zeta_{[P]}^+$ at both $s=2k$ and $s=1-2k$ are
$$\frac{37}{13},\qquad \frac{81959}{5399},\qquad \frac{6185846041}{97453969}.$$
The first equality $\zeta_{[1]}^+(2)/\zeta_{[P]}^+(2)=37/13=\zeta_{[1]}^+(-1)/\zeta_{[P]}^+(-1)$ is an exact global identity relating the KK-type spectral partial zeta at positive $s=2$ to its value at $s=-1$; similarly at $s=4\leftrightarrow -3$, $s=6\leftrightarrow -5$, etc.

### 3.4 Parity obstruction for indefinite genus splittings

**Proposition 3.4.** Suppose $D=D_1D_2$ with $D_1<0$ or $D_2<0$. Then $\chi_{D_i}$ is an odd character, so $B_{2k,\chi_{D_i}}=0$ for every $k\ge1$. Thus the right-hand side of (3.4) is $0/0$ and (3.4)–(3.6) do not give a rational Bernoulli evaluation of $R_D(2k)$. For $D=12=(-3)(-4)$ one has $L(2,\chi_{-4})=G$, Catalan's constant, and
$$R_{12}(2)=\frac{L(2,\chi_{-3})\,G}{\zeta(2)L(2,\chi_{12})},$$
so the positive-even quotient is a critical $L$-value not expressible by the generalized Bernoulli numbers occurring in (D2). At negative integers, by contrast, Theorem 3.1 still gives exact rationals (because there $m$ has the parity for which the odd characters are nonzero). For $D=24=(-8)(-3)$ and $D=12$ the negative-integer tables in §5 exhibit the predicted nonzero opposite values at even $m$ and equal values at odd $m$.

*Proof.* The parity of $\chi_D(-1)$ equals $\operatorname{sign}(D)$ for fundamental discriminants; hence if $D_i<0$ then $\chi_{D_i}(-1)=-1$ and $B_{2k,\chi_{D_i}}=0$ by (D2). The functional equation (D1) pairs $L(2k,\chi_{-4})$ with the derivative at the trivial zero $s=1-2k$, not with a Bernoulli value; for $k=1$, $L(2,\chi_{-4})=\sum_{n\ge0}(-1)^n/(2n+1)^2=G$ is the standard Catalan series. $\square$

*Remark (honest scope).* Proposition 3.4 is an obstruction to the Bernoulli-rationality method, not a proof that $R_{12}(2)$ is irrational (irrationality of Catalan's constant is open). We state exactly what is proved.

---

## 4. Shintani cone numerical certification

The script `shintani_cone_check.py` performs two independent computations:
1. it enumerates $\Pi'(a)$ exactly (Table 1.3) and verifies the unique decomposition
   $\alpha=w+m_1v_1+m_2v_2$;
2. it sums $N(\alpha)^{-s}$ over lattice points in the half-open fundamental cone with $N(\alpha)\le X$ and compares with the L-value evaluation of the narrow partial zeta.

Selected output (full output in `shintani_cone_check.txt`):

| field / class | $s$ | $X$ | half-open cone sum | L-value partial zeta | difference |
|---|---|---|---|---|---|
| $\mathbf Q(\sqrt2)$ | 2 | 2000 | 1.434658959379 | 1.434971433737 | $-3.12\cdot10^{-4}$ |
| $\mathbf Q(\sqrt2)$ | 3 | 2000 | 1.152027762927 | 1.152027841261 | $-7.8\cdot10^{-8}$ |
| $\mathbf Q(\sqrt5)$ | 2 | 2000 | 1.161456779559 | 1.161671195619 | $-2.14\cdot10^{-4}$ |
| $\mathbf Q(\sqrt5)$ | 3 | 2000 | 1.027547958333 | 1.027548011742 | $-5.3\cdot10^{-8}$ |
| $\mathbf Q(\sqrt{26})$, $[1]$ | 2 | 10000 | 1.132693963434 | 1.132739254894 | $-4.53\cdot10^{-5}$ |
| $\mathbf Q(\sqrt{26})$, $[1]$ | 3 | 10000 | 1.020435272968 | 1.020435275230 | $-2.26\cdot10^{-9}$ |
| $\mathbf Q(\sqrt{26})$, $[P]$ | 2 | 10000 | 0.397763746648 | 0.397989467936 | $-2.26\cdot10^{-4}$ |
| $\mathbf Q(\sqrt{26})$, $[P]$ | 3 | 10000 | 0.145905459184 | 0.145905515347 | $-5.6\cdot10^{-8}$ |

The differences are negative and tend to $0$ as $X\to\infty$; the sign is expected because the truncation omits terms with $N(\alpha)>X$. The convergence rate is consistent with the pole at $s=1$ ($\sim X^{1-s}$ for the tail). For $\mathbf Q(\sqrt{26})$ the comparison uses $N(P)^s\sum_{\alpha\in P\cap C^\circ}N(\alpha)^{-s}$ with $N(P)=5$ as in Theorem 1.2. In the raw script output the $(P)$ row at $s=2$ has $|\Pi'|=50$ and the boundary-ray subtraction; the table values above are the corrected half-open quantities printed by the script.

---

## 5. Exact tables (from `partial_zeta_values.txt`)

### 5.1 $\mathbf Q(\sqrt{26})$: narrow partial zetas at $s=-m$

| $m$ | $\zeta_{[1]}^+(-m)$ | $\zeta_{[P]}^+(-m)$ | sum $=\zeta_K(-m)$ |
|---|---|---|---|
| 1 | $37/12$ | $13/12$ | $25/6$ |
| 2 | $0$ | $0$ | $0$ |
| 3 | $81959/120$ | $5399/120$ | $43679/60$ |
| 4 | $0$ | $0$ | $0$ |
| 5 | $6185846041/3276$ | $97453969/3276$ | $241665385/126$ |
| 6 | $0$ | $0$ | $0$ |
| 7 | $5546398921439/240$ | $21694077119/240$ | $2784046499279/120$ |
| 8 | $0$ | $0$ | $0$ |
| 9 | $109743740567729797/132$ | $107194106438893/132$ | $54925467337084345/66$ |
| 10 | $0$ | $0$ | $0$ |

### 5.2 Positive even values and self-dual ratios for $\mathbf Q(\sqrt{26})$

| $k$ | $R_{104}(2k)$ | $\zeta_{[1]}^+(2k)/\zeta_{[P]}^+(2k)$ | same ratio at $s=1-2k$ |
|---|---|---|---|
| 1 | $12/25$ | $37/13$ | $37/13$ |
| 2 | $38280/43679$ | $81959/5399$ | $81959/5399$ |
| 3 | $3044196036/3141650005$ | $6185846041/97453969$ | $6185846041/97453969$ |
| 4 | $2762352422160/2784046499279$ | $5546398921439/21694077119$ | same |
| 5 | $54818273230645452/54925467337084345$ | $109743740567729797/107194106438893$ | same |
| 6 | $1143262258159621286199240/1143820646746791697235789$ | $2287082904906412983435029/558388587170411036549$ | same |

The numerical 45-digit checks of $R_{104}(2k)$ against the boundary-value sums via Hurwitz zeta in `partial_zeta_values.txt` have errors $\le 10^{-40}$ (e.g. $k=1$: $1.75\cdot10^{-46}$; $k=2$: $6.5\cdot10^{-42}$; $k=3$: $3.9\cdot10^{-41}$).

### 5.3 Other fields at negative integers

For $\mathbf Q(\sqrt3)$ ($D=12=(-3)(-4)$) and $\mathbf Q(\sqrt6)$ ($D=24=(-8)(-3)$), the parity dichotomy of Theorem 3.1 gives equal values at odd negative integers and opposite nonzero values at even negative integers; e.g.
$$\zeta_{[1]}^+(-2)=\frac1{18},\quad \zeta_{[P]}^+(-2)=-\frac1{18}\quad(D=12),$$
$$\zeta_{[1]}^+(-2)=\frac13,\quad \zeta_{[P]}^+(-2)=-\frac13\quad(D=24).$$
For $\mathbf Q(\sqrt2)$, $\mathbf Q(\sqrt5)$, $\mathbf Q(\sqrt{13})$ (narrow class number $1$) the partial zeta equals $\zeta_K$:
$\zeta_{\mathbf Q(\sqrt2)}(-1)=1/12$, $\zeta_{\mathbf Q(\sqrt5)}(-1)=1/30$, $\zeta_{\mathbf Q(\sqrt{13})}(-1)=1/6$.

---

## 6. Ledger

### Proved
- Theorem 1.1: fundamental cone for $\mathcal O_K^{\times,+}$ in real quadratic fields.
- Theorem 1.2: unique parallelepiped decomposition and equality of the Shintani cone zeta (half-open cone) with the narrow partial zeta.
- Theorem 1.3: explicit parallelepiped data for $\mathbf Q(\sqrt2),\mathbf Q(\sqrt5),\mathbf Q(\sqrt{26})$ and the nonprincipal ideal $P=(5,\sqrt{26}-1)$ (computed exactly in `shintani_cone_check.py`).
- Theorem 2.1: $L(s,\eta)=\zeta_L/\zeta_K=L(s,\chi_{D_1})L(s,\chi_{D_2})$ for the genus field $L=\mathbf Q(\sqrt{D_1},\sqrt{D_2})$.
- Theorem 2.2 and Corollary 2.3: exact all-$s$ narrow partial-zeta factorization for $h^+=2$; identification of $S_{10}$ from `.ultramath/smxvday9w/m1/report.md` as $\zeta_{[1]}^+(3)$.
- Theorem 3.1: exact negative-integer values (3.2)–(3.3) and the parity dichotomy.
- Theorem 3.2 and Corollary 3.3: self-duality $R_D(s)=R_D(1-s)$, rational Bernoulli quotient $R_D(2k)$, exact positive-even partial zeta values, and the ratio duality at $2k\leftrightarrow1-2k$.
- Proposition 3.4: parity obstruction for negative fundamental discriminant factors, with the $D=12$ Catalan example.

### Computed / certified
- PARI/GP `bnfinit`/`bnfcertify` for $d=2,3,5,6,7,13,26$ (`certify_fields.txt`): discriminants, class and narrow class groups, fundamental units, regulators, certification flags all $1$.
- Exact rational arithmetic (`partial_zeta_values.py`) for negative-integer partial zeta values in seven fields, and 45-digit checks of the positive-even $R_D(2k)$ against Hurwitz-zeta sums.
- Direct lattice enumeration (`shintani_cone_check.py`) verifying the Shintani decomposition and the L-value evaluation at $s=2,3$ for $\mathbf Q(\sqrt2),\mathbf Q(\sqrt5)$ and both narrow classes of $\mathbf Q(\sqrt{26})$.

### Standard inputs not reproved here
- Dirichlet's functional equation, Gauss sum evaluation $\tau(\chi_D)=\sqrt D$ for $D>0$, and the classical Bernoulli formulas (D1)–(D3).
- Class field theory/genus theory identifying the genus field with the narrow Hilbert class field for $h^+=2$ (used to identify $L(s,\eta)$).
- Shintani's general continuation/rationality theorem (Shintani 1976; Hida, lecture notes) — our Theorem 1.2 is the self-contained degree-2 cone decomposition; our evaluation at negative integers is obtained independently via the Hecke/Dirichlet L-factorization, so it does not require the general Shintani evaluation formula.

### Open / not claimed
- A direct proof of the trivial-character Shintani evaluation formula (Bernoulli-polynomial expression) without passing through $L$-functions was not completed here; the cone equality and the $L$-value computations give the values, but the explicit Shintani cocycle formula for trivial character is not derived.
- Irrationality of $R_{12}(2)$ / Catalan's constant is open and is not claimed.
- No claim is made for higher-degree totally real fields beyond the general cone definitions; the explicit theorem is degree $2$.

### Failed attempts / dead ends recorded
- Attempting to extract a naive multivariate Laurent coefficient $[t_1^k t_2^k]F(t)$ for the trivial-character Shintani integral fails because $1/(1-e^{-L_i(t)})$ has singularities along linear hyperplanes through the origin; the iterated residue requires Shintani's contour deformation. This is why we separated the geometric cone theorem from the $L$-value evaluation.
- Trying to extend the rational positive-even formula to $D=12$ naively gives $B_{2k,\chi_{-3}}=B_{2k,\chi_{-4}}=0$; the ratio is $0/0$ and the functional equation pairs it with trivial-zero derivatives, not Bernoulli values (Proposition 3.4).
- Initial script enumeration of the closed cone double-counted one boundary ray; subtracting the ray $m v_1$ (identified by $\varepsilon_+$ with $m v_2$) restored exact agreement with the partial zeta (see §4 and `shintani_cone_check.txt`).

---

## 7. Reproducibility

In `.ultramath/smxvgr9e1/m2/`:
- `shintani_cone_check.py` → `shintani_cone_check.txt`: exact cone/parallelepiped enumeration and numerical comparisons.
- `partial_zeta_values.py` → `partial_zeta_values.txt`: exact Bernoulli/generalized Bernoulli rational computations, 45-digit mpmath checks.
- `certify_fields.gp` → `certify_fields.txt`: PARI/GP certification of class groups, narrow class groups, fundamental units and regulators.
- `explore.py`: scratch exploration (not used for claims).
