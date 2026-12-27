# Multiplicative adelic Kaluza–Klein theory

**Swarm smxvenfuf, member m3, direction d5.**
Internal space: the compact norm-one idele class group \(C_{\mathbb Q}^1\). Dual modes: primitive Dirichlet/Hecke characters. Momentum: the conductor \(N_\chi\). Spectral zeta: \(\zeta(2s-1)/\zeta(2s)^2-1\). The poles of the resulting spectral zeta encode the nontrivial zeros of the Riemann zeta function.

All numerical checks are in [checks.py](checks.py), with saved output [checks.txt](checks.txt). The script uses 60-digit `mpmath` arithmetic plus elementary rigorous tail bounds.

---

## 1. The adelic compactification and its character group

Let \(\mathbb A=\mathbb A_{\mathbb Q}\) be the ring of adeles, with places \(v\in\{\infty,2,3,\dots\}\). Normalise
\[
|x|_p=p^{-v_p(x)},\qquad |\cdot|_\infty=\text{usual absolute value},\qquad
|x|_{\mathbb A}=\prod_v |x|_v .
\]
The product formula says
\[
\prod_v |q|_v=1\qquad(q\in\mathbb Q^\times).
\]
Let \(\mathbb A^\times\) be the idele group and
\[
C_{\mathbb Q}:=\mathbb A^\times/\mathbb Q^\times,\qquad
|\cdot|_{\mathbb A}:C_{\mathbb Q}\longrightarrow\mathbb R_{>0},\qquad
C_{\mathbb Q}^1:=\ker|\cdot|_{\mathbb A}.
\]
It is a standard theorem of adelic analysis that \(C_{\mathbb Q}^1\) is compact and abelian; it is totally disconnected because its dual below is torsion.

### Proposition 1.1 (dual group)
As a discrete abelian group,
\[
\widehat{C_{\mathbb Q}^1}
\cong
\{\text{primitive Dirichlet characters }\chi\pmod{N_\chi}\},
\]
including the trivial character of conductor \(N_\chi=1\). Here “primitive” means that \(N_\chi\) is the least modulus through which \(\chi\) factors.

#### Proof
Pontryagin extension for the closed subgroup \(C_{\mathbb Q}^1\subset C_{\mathbb Q}\) shows that every character \(\eta\) of \(C_{\mathbb Q}^1\) extends to a character \(\widetilde\eta\) of \(C_{\mathbb Q}\). Since characters of \(\mathbb R_{>0}\) have the form \(t\mapsto t^{it_0}\), we may multiply \(\widetilde\eta\) by the norm character \(|\cdot|_{\mathbb A}^{-it_0}\) and obtain an extension trivial on the embedded \(\mathbb R_{>0}\). This extension is unique: \(C_{\mathbb Q}\) is generated as a set by \(C_{\mathbb Q}^1\) and the embedded \(\mathbb R_{>0}\), because every \(g\in C_{\mathbb Q}\) has \(|g|\in\mathbb R_{>0}\).

Thus \(\widehat{C_{\mathbb Q}^1}\) is the group of Hecke characters of \(\mathbb Q\) trivial on \(\mathbb R_{>0}\). Write such a character as \(\prod_v\eta_v\) with \(\eta_v:\mathbb Q_v^\times\to U(1)\). At the infinite place, triviality on \(\mathbb R_{>0}\) forces
\[
\eta_\infty(x)=\operatorname{sgn}(x)^\varepsilon,\qquad \varepsilon\in\{0,1\}.
\]
At a finite place, write \(\eta_p(x)=\chi_p(x)|x|_p^{it_p}\), where \(\chi_p\) has finite order on \(\mathbb Q_p^\times\). Indeed, \(\mathbb Z_p^\times\) is profinite, its image in \(U(1)\) is a compact totally disconnected subgroup of \(U(1)\), hence finite.

Applying the Hecke-character condition to each positive prime \(\ell\in\mathbb Q_{>0}\) gives
\[
1=\prod_p\eta_p(\ell)=\Bigl(\prod_p\chi_p(\ell)\Bigr)\exp\!\Bigl(i\sum_p t_p\log|\ell|_p\Bigr),
\]
so \(t_\ell\log\ell\in2\pi\mathbb Z\) for every prime \(\ell\). Consequently each factor \(|x|_p^{it_p}\) is identically \(1\) on \(\mathbb Q_p^\times\), and all \(\eta_p=\chi_p\) have finite order. The product \(\prod_p\chi_p\) is a Dirichlet character modulo some integer \(N\), and the condition on \(\mathbb Q^\times\) says exactly that its parity matches \(\varepsilon\). Conversely every primitive Dirichlet character yields such a Hecke character. This proves the assertion. \(\square\)

### Definition 1.2 (conductor-momentum KK operator)
For a character \(\chi\in\widehat{C_{\mathbb Q}^1}\), let \(N_\chi\) be its conductor. For fixed \(R>0\), define the translation-invariant self-adjoint operator \(\Delta_R\) on \(L^2(C_{\mathbb Q}^1,\mu_{\mathrm{Haar}})\) by
\[
\Delta_R\chi=
\begin{cases}
0,&\chi=1,\\[2mm]
\dfrac{N_\chi^2}{R^2}\,\chi,&\chi\ne1.
\end{cases}
\]
Equivalently, its momentum is \(P\chi=(N_\chi/R)\chi\) for \(\chi\ne1\). Since the number of characters of conductor \(\le X\) is \(O(X^2)\) (Proposition 2.1 below), \(\Delta_R\) has compact resolvent. The trivial character is the zero mode; the first nonzero eigenvalue is \(9/R^2\) because \(P(2)=0\), \(P(3)=1\).

---

## 2. Conductor multiplicities

Let
\[
P(f):=\#\{\chi\text{ primitive}:N_\chi=f\}.
\]
Every character modulo \(f\) has a unique primitive conductor \(d\mid f\); hence
\[
\sum_{d\mid f}P(d)=\varphi(f). \tag{2.1}
\]
Möbius inversion gives
\[
P(f)=\sum_{d\mid f}\mu(f/d)\varphi(d). \tag{2.2}
\]
In particular \(P\) is multiplicative, and for a prime power \(p^k\),
\[
P(p^k)=
\begin{cases}
p-2,&k=1,\\[1mm]
p^{\,k-2}(p-1)^2,&k\ge2.
\end{cases} \tag{2.3}
\]
Thus \(P(2)=0\), \(P(3)=1\), \(P(4)=1\), \(P(5)=3\), \(P(6)=0\), \(P(7)=5\), \(P(8)=2\), \(P(9)=4\), \(P(11)=9\), etc.

### Proposition 2.1 (Dirichlet series of conductors)
For \(\Re z>2\),
\[
\sum_{f\ge1}P(f)f^{-z}
=\sum_{d,n\ge1}\mu(n)\varphi(d)(dn)^{-z}
=\frac{1}{\zeta(z)}\cdot\frac{\zeta(z-1)}{\zeta(z)}
=\frac{\zeta(z-1)}{\zeta(z)^2}. \tag{2.4}
\]
Equivalently, the Euler product is
\[
\sum_{f\ge1}P(f)f^{-z}
=\prod_p\frac{(1-p^{-z})^2}{1-p^{\,1-z}}. \tag{2.5}
\]
Indeed, putting \(X=p^{-z}\) in the local factor gives
\[
1+(p-2)X+\sum_{k\ge2}p^{k-2}(p-1)^2X^k
=1+(p-2)X+\frac{(p-1)^2X^2}{1-pX}
=\frac{(1-X)^2}{1-pX}.
\]

### Proposition 2.2 (p-adic Newton polygons of the local conductor factors)
Fix a prime \(p\), let \(v=v_p\), and define
\[
L_{p,n}(X)=\sum_{k=0}^{n}P(p^k)X^k,\qquad P(1)=1.
\]
For \(n\ge2\), the \(p\)-adic Newton polygon of \(L_{p,n}\) (lower convex hull of the points \((k,v(P(p^k)))\), omitting zero coefficients) has vertices
\[
(0,0),\quad (2,0),\quad (n,n-2),
\]
with slopes \(0\) (length \(2\)) and \(1\) (length \(n-2\)). For \(n=2\) only the horizontal slope \(0\) occurs.
#### Proof
For odd \(p\), (2.3) gives \(v(P(p^k))=0\) for \(k=0,1,2\) and \(v(P(p^k))=k-2\) for \(k\ge2\). For \(p=2\), the \(k=1\) coefficient \(P(2)=0\) is omitted, while \(P(2^k)=2^{k-2}\) for \(k\ge2\), so \(v_2(P(2^k))=k-2\). The assertions follow immediately. \(\square\)

This is a genuine \(p\)-adic Newton-polygon statement for the local conductor multiplicities; it is not a claim about a \(p\)-adic interpolation of the complex variable \(s\).

---

## 3. The spectral zeta function

### Theorem 3.1 (exact spectral zeta)
For \(\Re s>1\),
\[
Z_R(s):=\sum_{\chi\ne1}\left(\frac{N_\chi^2}{R^2}\right)^{-s}
=R^{2s}\sum_{f\ge2}P(f)f^{-2s}
=R^{2s}\left(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\right). \tag{3.1}
\]
The right-hand side gives a meromorphic continuation of \(Z_R\) to all \(s\in\mathbb C\).

#### Proof
Absolute convergence for \(\Re s>1\) follows from \(P(f)\le\varphi(f)\le f\). Insert (2.4) with \(z=2s\):
\[
\sum_{f\ge1}P(f)f^{-2s}=\frac{\zeta(2s-1)}{\zeta(2s)^2},
\qquad \Re(2s)>2.
\]
The trivial character has conductor \(1\) and is excluded, hence subtract \(P(1)=1\). The right-hand side is meromorphic because \(\zeta\) is meromorphic. \(\square\)

### Theorem 3.2 (poles, special values, functional equation)
Put
\[
F(s)=\frac{\zeta(2s-1)}{\zeta(2s)^2}-1.
\]
Then:

1. **Simple pole at \(s=1\):**
   \[
   \operatorname*{Res}_{s=1}F(s)=\frac{1}{2\zeta(2)^2}=\frac{18}{\pi^4},
   \qquad
   \operatorname*{Res}_{s=1}Z_R(s)=\frac{18R^2}{\pi^4}. \tag{3.2}
   \]
2. **Double poles at negative integers:** for every \(n\ge1\), \(s=-n\) is a double pole of \(F\) and of \(Z_R\).
3. **Poles at half of the nontrivial zeros:** if \(\rho\) is a nontrivial zero of \(\zeta\) of order \(m_\rho\), then \(s=\rho/2\) is a pole of order \(2m_\rho\).
4. **No other poles.** In particular, the nontrivial poles of \(Z_R\) in \(0<\Re s<1\) are exactly \(\rho/2\), with \(0<\Re\rho<1\). Hence
   \[
   \text{RH}\quad\Longleftrightarrow\quad
   \begin{array}{l}
   \text{every pole of }Z_R\text{ in }0<\Re s<\tfrac12\\
   \text{has real part }\tfrac14 .
   \end{array} \tag{3.3}
   \]
5. **Values at the zeros of \(\zeta(2s-1)\):**
   \(G(s):=\zeta(2s-1)/\zeta(2s)^2\) has a double zero at \(s=\tfrac12\), simple zeros at \(s=\tfrac12-n\) (\(n\ge1\)), and zeros at \(s=(\rho+1)/2\) for each nontrivial zero \(\rho\) of \(\zeta\). At all these points \(Z_R(s)=R^{2s}(G(s)-1)=-R^{2s}\ne0\). Zeros of \(Z_R\) itself solve \(\zeta(2s-1)=\zeta(2s)^2\) and are not classified here.
6. **Value and derivative at \(0\):**
   \[
   Z_R(0)=-\frac43, \tag{3.4}
   \]
   \[
   Z_R'(0)=-\frac83\log R+8\zeta'(-1)-\frac83\zeta'(0). \tag{3.5}
   \]
   Hence the zeta-regularised determinant is
   \[
   \det{}'\Delta_R=\exp(-Z_R'(0))
   =R^{8/3}\exp\!\left(-8\zeta'(-1)+\frac83\zeta'(0)\right). \tag{3.6}
   \]
7. **Explicit functional equation.** For all \(s\) where both sides are defined,
   \[
   \frac{\zeta(2s-1)}{\zeta(2s)^2}
   =
   \pi^{-2s-1/2}
   \frac{\Gamma(1-s)\Gamma(s)^2}
        {\Gamma(s-\tfrac12)\Gamma(\tfrac12-s)^2}
   \frac{\zeta(2-2s)}{\zeta(1-2s)^2}. \tag{3.7}
   \]

#### Proof
The statements about poles and residues follow directly from the standard facts that \(\zeta\) has a simple pole at \(1\), trivial zeros at \(-2,-4,\dots\), nontrivial zeros \(\rho\) with \(0<\Re\rho<1\), and no zeros in \(-1<\Re s<0\). At \(s=-n\ge-1\) the numerator is \(\zeta(-2n-1)=-B_{2n+2}/(2n+2)\ne0\), so the double zero of \(\zeta(2s)^2\) is not cancelled. At \(s=\rho/2\), the numerator is \(\zeta(\rho-1)\ne0\) because \(\Re(\rho-1)\in(-1,0)\) contains no zeros of \(\zeta\). At \(s=1/2\), \(\zeta(2s)\) has a pole while \(\zeta(2s-1)=\zeta(0)=-1/2\), giving a double zero of \(G\). The zeros of \(G\) from \(\zeta(2s-1)\) give \(s=1/2-n\) and \(s=(\rho+1)/2\).

For (3.4)–(3.5), use \(\zeta(-1)=-1/12\), \(\zeta(0)=-1/2\), and differentiate \(F=A/B^2-1\) at \(0\):
\[
F'(0)=\frac{A'(0)}{B(0)^2}-2\frac{A(0)B'(0)}{B(0)^3},\qquad
A(s)=\zeta(2s-1),\quad B(s)=\zeta(2s),
\]
which gives \(F'(0)=8\zeta'(-1)-\frac83\zeta'(0)\). Since \(Z_R(s)=R^{2s}F(s)\) and \(F(0)=-4/3\), one obtains \(Z_R'(0)=-(8/3)\log R+F'(0)\).

For (3.7), start from the Riemann functional equation in the form
\[
\zeta(2s)=\pi^{2s-1/2}\frac{\Gamma(\tfrac12-s)}{\Gamma(s)}\zeta(1-2s),
\qquad
\zeta(2s-1)=\pi^{2s-3/2}\frac{\Gamma(1-s)}{\Gamma(s-\tfrac12)}\zeta(2-2s),
\]
and divide the second identity by the square of the first. \(\square\)

### Remark 3.3 (comparison with the real circle and the prime tower)
For the real circle \(S^1(R)\), the spectral zeta is \(2R^{2s}\zeta(2s)\), with a simple pole at \(s=1/2\). For the prime-restricted tower it is \(2R^{2s}P(2s)\), which has a natural boundary at \(\Re s=0\). Here the multiplicative adelic tower has the meromorphic function (3.1), its rightmost pole is at \(s=1\), and the remaining poles are governed by the zeros of \(\zeta\) (including a criterion for RH). In particular the adelic tower is not the real circle and not the prime-restricted tower; it is a genuinely different Dirichlet series.

---

## 4. Heat trace

Define
\[
\Theta_R(t):=\operatorname{Tr}e^{-t\Delta_R}
=1+\sum_{\chi\ne1}e^{-tN_\chi^2/R^2}
=1+\sum_{f\ge2}P(f)e^{-t f^2/R^2}. \tag{4.1}
\]
Since \(P(f)\le f\), the series converges for every \(t>0\).

### Proposition 4.1 (Mellin representation)
For every \(c>1\) and \(t>0\),
\[
\Theta_R(t)=1+\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Gamma(s)\Bigl(\frac{t}{R^2}\Bigr)^{-s}
\left(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\right)\,ds. \tag{4.2}
\]
This is immediate from \(e^{-x}=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(s)x^{-s}ds\) and absolute convergence of \(\sum_f P(f)f^{-2c}\).

### Theorem 4.2 (small-\(t\) heat asymptotic)
For fixed \(R>0\), as \(t\downarrow0\),
\[
\Theta_R(t)
=\frac{18R^2}{\pi^4\,t}
+O\!\left(\frac{R}{\sqrt t}\left(1+\log\frac{R^2}{t}\right)^2\right). \tag{4.3}
\]
In particular the spectral dimension is \(2\): the leading heat trace is \(t^{-1}\), not the \(t^{-1/2}\) of a one-dimensional circle.

#### Proof
Let
\[
S(X):=\sum_{f\le X}P(f).
\]
From \(\sum_{d\le X}\varphi(d)=\frac{3}{\pi^2}X^2+O(X\log X)\) (obtained from \(\varphi(n)=n\sum_{d\mid n}\mu(d)/d\)) and (2.2),
\[
S(X)=\sum_{n\le X}\mu(n)\sum_{d\le X/n}\varphi(d)
=\frac{3}{\pi^2}X^2\sum_{n\le X}\frac{\mu(n)}{n^2}
+O\!\left(\sum_{n\le X}\frac{X}{n}\log\Bigl(\frac{X}{n}+2\Bigr)\right).
\]
Using \(\sum_{n\le X}\mu(n)/n^2=1/\zeta(2)+O(1/X)=6/\pi^2+O(1/X)\) and
\(\sum_{n\le X}\frac1n\log(\frac Xn+2)=O(\log^2 X)\), we obtain
\[
S(X)=\frac{18}{\pi^4}X^2+O(X\log^2(X+2)). \tag{4.4}
\]
Put \(a=t/R^2\). By Stieltjes integration and (4.4),
\[
\Theta_R(t)=\int_{0}^{\infty}e^{-a x^2}\,dS(x)
=2a\int_1^\infty x e^{-a x^2}S(x)\,dx.
\]
The main term is
\[
2a\cdot\frac{18}{\pi^4}\int_0^\infty x^3e^{-a x^2}\,dx
=\frac{18}{\pi^4 a}
=\frac{18R^2}{\pi^4 t}.
\]
The error is
\[
O\!\left(a\int_1^\infty x^2\log^2(x+2)e^{-a x^2}\,dx\right)
=O\!\left(a^{-1/2}\log^2(2/a)\right),
\]
by the substitution \(y=\sqrt a\,x\). Substituting \(a=t/R^2\) proves (4.3). \(\square\)

---

## 5. Obstructions and what does not carry over

### 5.1 The product-formula collapse for additive modes
On the compact additive solenoid \(\mathbb A/\mathbb Q\), whose dual is \(\mathbb Q\), a naive factorised momentum is
\[
|k|_{\mathbb A}=\prod_v|k|_v .
\]
By the product formula, \(|k|_{\mathbb A}=1\) for every \(k\in\mathbb Q^\times\). Therefore a factorised momentum operator with eigenvalues \(|k|_{\mathbb A}^2/R^2\) would have the single nonzero eigenvalue \(1/R^2\) with infinite multiplicity (all \(k\in\mathbb Q^\times\)), so its heat trace diverges for every \(t>0\). Likewise, any operator whose symbol uses only finitely many places has infinitely many rational modes in a bounded symbol range, since \(\mathbb Q\) is dense in the finitely many selected completions; compact resolvent fails. These are the precise reasons why the present KK object is built on the multiplicative idele class group with the conductor as momentum, rather than on additive \(\mathbb A/\mathbb Q\).

### 5.2 What is not obtained
- No real-analytic/p-adic Einstein equation or positivity argument is used: \(\Delta_R\) is defined spectrally.
- The poles at \(\rho/2\) give an RH criterion, not a proof of RH.
- The zeros of \(F\) solving \(\zeta(2s-1)=\zeta(2s)^2\) are not classified.
- The exact heat trace (4.2) is valid, but a full explicit expansion in terms of the zeros \(\rho/2\) is not carried out here; (4.3) only records the leading term with an elementary error bound.
- No \(p\)-adic interpolation of \(Z_R(s)\) in the complex variable \(s\) is constructed; the \(p\)-adic content here is the local Newton polygon of Proposition 2.2 and the adelic/Hecke interpretation.

---

## 6. Certified computations

The script [checks.py](checks.py) implements:

1. A linear sieve for \(\varphi,\mu\), and the convolution \(P(f)=\sum_{d\mid f}\mu(f/d)\varphi(d)\) up to \(N=200\,000\).
2. Exact checks of \(\sum_{d\mid f}P(d)=\varphi(f)\) for \(f\le5000\), multiplicativity for coprime \(a,b\le399\), and the prime-power formula (2.3).
3. Partial sums of \(R^{-2s}Z_R(s)=\sum_{f=2}^{N}P(f)f^{-2s}\) at \(s=2\), \(s=2.25+0.4i\), and \(s=3-1.1i\), compared with \(\zeta(2s-1)/\zeta(2s)^2-1\). The rigorous tail bound uses
   \[
   \left|\sum_{f>N}P(f)f^{-2s}\right|
   \le\sum_{f>N}\varphi(f)f^{-2\Re s}
   \le\sum_{f>N}f^{1-2\Re s}
   \le\frac{N^{2-2\Re s}}{2\Re s-2}
   \quad(\Re s>1).
   \]
4. Special values: \(Z_R(0)=-4/3\), the residue \(18/\pi^4\), and the derivative formula at \(0\).
5. Euler factors and the functional equation (3.7).
6. The Mellin representation (4.2) versus direct summation of the heat trace at \(R=1,a=0.35\).

Selected saved output (full output in [checks.txt](checks.txt)):
\[
\begin{array}{c|c|c|c}
s & \text{exact}-\text{partial sum} & \text{tail bound} & \text{status}\\ \hline
2 & 4.62\cdot10^{-12} & 1.25\cdot10^{-11} & \text{PASS}\\
2.25+0.4i & 7.87\cdot10^{-15} & 2.24\cdot10^{-14} & \text{PASS}\\
3-1.1i & 5.06\cdot10^{-23} & 1.56\cdot10^{-22} & \text{PASS}
\end{array}
\]
Other checks:
- \(P(f)\) for \(1\le f\le20\):
  \([1,0,1,1,3,0,5,2,4,0,9,1,11,0,3,4,15,0,17,3]\).
- Local \(p\)-adic valuation rows \(k=0,\ldots,6\) (with \(k=0\) meaning \(P(1)=1\)):
  \(p=2:[0,\mathrm{none},0,1,2,3,4]\), \(p=3:[0,0,0,1,2,3,4]\), \(p=5:[0,0,0,1,2,3,4]\), confirming the Newton-polygon vertices of Proposition 2.2.
- \(Z_R(0)=-1.333333333333333333333333333333333333333\) (matches \(-4/3\)).
- \(\operatorname{Res}_{s=1}Z_R(s)/R^2=0.1847876805843180334047500988081364945529=18/\pi^4\).
- Functional-equation discrepancy at \(s=2+0.3i\) and \(s=1.7-0.8i\): \(1.75\cdot10^{-61}\), \(1.64\cdot10^{-61}\).
- Heat trace direct sum versus Mellin integral at \(a=0.35\): discrepancy \(4.20\cdot10^{-41}\).
- Small-\(t\) trend (direct sum with tail \(<10^{-60}\)):
  \[
  \begin{array}{c|cccccc}
  t&0.5&0.2&0.1&0.05&0.02&0.01\\ \hline
  \Theta_1(t)/(18/(\pi^4 t))&2.7368&1.3275&1.0263&0.9615&0.9692&0.9820
  \end{array}
  \]
  The slow convergence is consistent with the \(O(t^{-1/2}\log^2(2/t))\) error in (4.3).

The mpmath evaluations are not interval arithmetic, but the analytic truncation bounds above dominate the observed discrepancies by factors \(2.7\), \(2.8\), and \(3.1\) respectively, so the identities are certified independently of the precision of the zeta evaluation.

---

## 7. Proved / computed / open ledger

### Proved
- Dual description \(\widehat{C_{\mathbb Q}^1}\cong\) primitive Dirichlet characters (Proposition 1.1, modulo standard Pontryagin/Hecke facts).
- Exact conductor multiplicity formula and Dirichlet series \(\zeta(z-1)/\zeta(z)^2\) (Section 2).
- Local \(p\)-adic Newton polygon with slopes \(0,1\) (Proposition 2.2).
- Exact spectral zeta and meromorphic continuation (Theorem 3.1).
- Pole classification, residue, special value at \(0\), zeta determinant, functional equation, and RH criterion (Theorem 3.2).
- Mellin representation and small-\(t\) leading heat trace with an explicit elementary error bound (Theorem 4.2).
- Product-formula additive collapse and finite-place obstruction (Section 5.1).

### Computed / certified
- Conductor counts and multiplicativity up to \(N=200\,000\).
- Three complex/real spectral-zeta partial sums with rigorous tail bounds.
- Residue, derivative at \(0\), Euler factors, functional equation, and heat-trace Mellin check.

### Open / not established
- Classification of all zeros of \(\zeta(2s-1)/\zeta(2s)^2-1\).
- A full explicit zero-expansion of the heat trace beyond (4.2) and leading term (4.3).
- A \(p\)-adic interpolation of the spectral zeta in \(s\) (not defined here; the conductor momentum is an archimedean integer, not a \(p\)-adic variable).
- Any derivation from a \(p\)-adic Einstein–Hilbert action or a positivity notion; this is a spectral/adelic formulation only.
