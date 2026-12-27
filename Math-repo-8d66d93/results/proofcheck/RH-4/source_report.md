# Fractional Riesz means of prime-counting summatory functions: exact zero sums, sharp thresholds, and no-go results

**Author:** member `m8` of swarm `smy3fiw8o`  
**Status:** self-contained investigation. RH is never proved; it is used only as an explicitly labelled hypothesis or equivalent condition.

---

## 1. Scope and summary

Let
\[
\psi(x)=\sum_{n\le x}\Lambda(n),\qquad
M(x)=\sum_{n\le x}\mu(n),\qquad
\Pi(x)=\sum_{p^k\le x}\frac1k ,
\]
where \(\Lambda\) is the von Mangoldt function and \(\mu\) the Möbius function. For a real order \(\alpha>0\), define the fractional Riesz means
\[
S_\alpha(x):=\sum_{n\le x}\Lambda(n)\Bigl(1-\frac n x\Bigr)^\alpha ,
\quad
T_\alpha(x):=\sum_{n\le x}\mu(n)\Bigl(1-\frac n x\Bigr)^\alpha ,
\quad
J_\alpha(x):=\sum_{p^k\le x}\frac1k\Bigl(1-\frac{p^k}{x}\Bigr)^\alpha .
\tag{1.1}
\]
These are precisely normalized Riemann–Liouville fractional integrals of the corresponding summatory functions:
\[
S_\alpha(x)=\Gamma(\alpha+1)x^{-\alpha}I_{0+}^{\alpha}\psi(x),
\qquad
T_\alpha(x)=\Gamma(\alpha+1)x^{-\alpha}I_{0+}^{\alpha}M(x),
\tag{1.2}
\]
where
\[
I_{0+}^{\alpha}f(x)=\frac1{\Gamma(\alpha)}
 \int_0^x (x-t)^{\alpha-1}f(t)\,dt
\quad(\alpha>0).
\tag{1.3}
\]
(The lower endpoint is harmless for \(\psi\) on \([0,2)\) and for \(M\) on \([0,1)\); the atom of \(M\) at \(n=1\) (with \(\mu(1)=1\)) is included explicitly in the Stieltjes/Riemann--Liouville sum, producing the \(n=1\) term \((1-1/x)^\alpha\) in \(T_\alpha\).)

The main conclusions are:

1. **Exact zero expansion for \(\alpha>0\).** For every fixed \(\alpha>0\) and \(x\ge2\),
   \[
   S_\alpha(x)=\frac{x}{\alpha+1}
   -\sum_{\rho}\frac{\Gamma(\alpha+1)\Gamma(\rho)}
       {\Gamma(\rho+\alpha+1)}\,x^\rho
   -\log(2\pi)+O_\alpha(x^{-1}),
   \tag{1.4}
   \]
   where \(\rho\) runs over all nontrivial zeros of \(\zeta\) counted with multiplicity, and the series converges absolutely. The constant is
   \(-\zeta'(0)/\zeta(0)=-\log(2\pi)\).

2. **A sharp order threshold \(\alpha_c=0\).** The coefficient
   \[
   c_\alpha(\rho):=\frac{\Gamma(\alpha+1)\Gamma(\rho)}
       {\Gamma(\rho+\alpha+1)}
   \tag{1.5}
   \]
   satisfies, uniformly for \(0\le\Re\rho\le1\),
   \[
   |c_\alpha(\rho)|
   =\Gamma(\alpha+1)\,|\gamma|^{-\alpha-1}\bigl(1+O_\alpha(|\gamma|^{-1})\bigr)
   \quad(\rho=\beta+i\gamma,\ |\gamma|\to\infty).
   \tag{1.6}
   \]
   Hence \(\sum_\rho|c_\alpha(\rho)|<\infty\) exactly when \(\alpha>0\).
   At \(\alpha=0\), \(|c_0(\rho)|=1/|\rho|\) and the absolute zero sum diverges.
   For \(-1<\alpha<0\) it diverges still faster; at \(\alpha=-1\) the factor
   \(\Gamma(\alpha+1)\) has a pole.

3. **Exact abscissa invariance for fixed \(\alpha>0\).** Put
   \[
   \mathcal Z=\{\rho=\beta+i\gamma:\zeta(\rho)=0,\ 0<\beta<1\},
   \qquad
   \Theta:=\sup_{\rho\in\mathcal Z}\Re\rho .
   \tag{1.7}
   \]
   Then for every fixed \(\alpha>0\),
   \[
   \inf\{\theta\in[0,1]:S_\alpha(x)-x/(\alpha+1)=O(x^\theta)\}=\Theta .
   \tag{1.8}
   \]
   Consequently, for every fixed \(\alpha>0\),
   \[
   \mathrm{RH}\iff
   S_\alpha(x)=\frac{x}{\alpha+1}+O_\alpha(x^{1/2}).
   \tag{1.9}
   \]
   More generally, a bound \(O(x^\theta)\) with \(0<\theta<1\) forces every zero into the symmetric strip
   \[
   1-\theta\le\Re\rho\le\theta.
   \tag{1.10}
   \]
   Thus \(O(x^\theta)\) with \(\theta>1/2\) only gives a zero-free strip, and
   \(O(x^{1/2})\) is equivalent to RH.

4. **Small-order degeneration.** As \(\alpha\downarrow0\),
   \[
   C_\alpha:=\sum_\rho|c_\alpha(\rho)|
   =\frac{\Gamma(\alpha+1)}{\pi\alpha^2}\bigl(1+o(1)\bigr)
   \sim \frac{1}{\pi\alpha^2}.
   \tag{1.11}
   \]
   Under RH this yields, by choosing \(\alpha=1/\log x\),
   \[
   S_{1/\log x}(x)-\frac{x}{1+1/\log x}
   =O\bigl(x^{1/2}(\log x)^2\bigr),
   \tag{1.12}
   \]
   recovering the classical logarithmic loss at order zero and showing why the
   constant cannot be sent uniformly to zero as \(\alpha\downarrow0\).

5. **Mertens and prime-counting versions.** The analogous Mellin identity for
   \(T_\alpha\) involves \(1/\zeta(s)\):
   \[
   \int_1^\infty T_\alpha(x)x^{-s-1}\,dx
   =B(s,\alpha+1)\frac1{\zeta(s)},\qquad \Re s>1.
   \tag{1.13}
   \]
   For fixed \(\alpha>0\),
   \[
   T_\alpha(x)=O(x^{1/2})\ \Longrightarrow\ \mathrm{RH},
   \tag{1.14}
   \]
   and in fact
   \[
   \mathrm{RH}\iff
   T_\alpha(x)=O_{\alpha,\varepsilon}(x^{1/2+\varepsilon})
   \quad\text{for every }\varepsilon>0.
   \tag{1.15}
   \]
   For \(J_\alpha\), the Mellin symbol is \(B(s,\alpha+1)\log\zeta(s)\); zeros
   of \(\zeta\) create logarithmic branch points, so no simple residue series
   of the form (1.4) exists for \(J_\alpha\).

6. **No-go results.**
   - A fixed finite \(\alpha>0\) never removes a zero from the rightmost-real-part
     exponent: \(c_\alpha(\rho)\ne0\) and \(\Theta\) is unchanged.
   - If the order is allowed to depend on \(x\), then every choice
     \(\alpha(x)\ge\sqrt{x}\) makes the RH-looking bound automatic from
     Chebyshev's elementary estimate \(\psi(t)\ll t\):
     \[
     \left|S_{\alpha(x)}(x)-\frac{x}{\alpha(x)+1}\right|=O(x/\alpha(x))=O(\sqrt x),
     \qquad
     |T_{\alpha(x)}(x)|=O(\sqrt x).
     \tag{1.16}
     \]
     Hence variable order can trivialize the criterion completely.
   - A finite-mode model with off-critical exponent \(\beta\in(1/2,1)\)
     illustrates the loss: at order \(\alpha=\sqrt x\), its contribution is
     \(O(x^{\beta/2})=o(x^{1/2})\) while \(\beta>1/2\).
   - Fractional differentiation has the opposite obstruction: for
     \(-1<\alpha<0\), the formal coefficients \(c_\alpha(\rho)\) decay only like
     \(|\gamma|^{-\alpha-1}\) with \(-\alpha-1\in(-1,0)\). Each coefficient
     tends to \(0\) as \(|\gamma|\to\infty\), but too slowly for absolute
     summation against the zero density \(dN(T)\asymp\log T\,dT\); hence
     termwise zero summation diverges. The Riemann–Liouville derivative of the
     step function \(\psi\) has integrable but unbounded singularities at every
     prime power.

No claim of a proof of RH is made. The value \(\Theta\) is unknown; RH is
exactly the assertion \(\Theta=1/2\).

---

## 2. Conventions

- \(\zeta(s)\) is the Riemann zeta function, analytically continued except at
  the simple pole \(s=1\). Nontrivial zeros are counted with multiplicity.
- \(\{\rho\}\) always denotes all nontrivial zeros, including both \(\rho\) and
  \(1-\rho\), \(\bar\rho\).
- \(x\ge2\) is real, \(\log x\) is the real logarithm, and for complex \(\rho\)
  we use the principal power \(x^\rho:=\exp(\rho\log x)\).
- \(\Gamma\) is Euler's Gamma function; the Beta function is
  \(B(s,\alpha+1)=\Gamma(s)\Gamma(\alpha+1)/\Gamma(s+\alpha+1)\).
- All fractional orders in the main theorems are real \(\alpha>0\), unless
  explicitly stated otherwise. No fractional order is dimensional; \(x\) and
  all ratios \(n/x\) are dimensionless.
- \(O_\alpha\), \(O_{\alpha,\varepsilon}\) indicate constants depending on the
  displayed subscripts; \(O\) is as \(x\to\infty\).
- Riemann–Liouville integral and derivative are
  \[
  I_{0+}^{\alpha}f(x)=\frac1{\Gamma(\alpha)}
    \int_0^x (x-t)^{\alpha-1}f(t)\,dt,
  \quad
  D_{0+}^{\beta}f(x)=\frac{d}{dx}I_{0+}^{1-\beta}f(x)
  \quad(0<\beta<1).
  \tag{2.1}
  \]
- We use two classical facts: the Riemann–von Mangoldt formula
  \[
  N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}
       +O(\log(T+2))
  \tag{2.2}
  \]
  for the number of zeros with \(0<\Im\rho\le T\), counted with
  multiplicity; and the classical zero-free line \(\Re s=1\), together with
  the functional equation symmetry \(\rho\leftrightarrow1-\rho\).
  Chebyshev's estimate \(\psi(t)\le C t\) is also used only in the no-go
  section.

---

## 3. Fractional-integral interpretation and regularity

### Proposition 3.1 (Riemann–Liouville representation)
For \(\alpha>0\) and \(x>0\),
\[
S_\alpha(x)=\Gamma(\alpha+1)x^{-\alpha}I_{0+}^{\alpha}\psi(x),
\qquad
T_\alpha(x)=\Gamma(\alpha+1)x^{-\alpha}I_{0+}^{\alpha}M(x).
\tag{3.1}
\]
Moreover \(S_\alpha\) is continuous on \([1,\infty)\). At a prime power \(q\),
with \(p\) prime and \(q=p^m\), its local expansion is
\[
S_\alpha(x)
=\sum_{\substack{n<q\\ n\text{ prime power}}}
  \Lambda(n)\Bigl(1-\frac n x\Bigr)^\alpha
  +\Lambda(q)\Bigl(1-\frac q x\Bigr)^\alpha\mathbf 1_{x\ge q},
\qquad x\ \text{near}\ q,
\tag{3.2}
\]
with \(\Lambda(q)=\log p\). Consequently \(S_\alpha\in C^{k}\) at \(q\) for
every integer \(k<\alpha\), but not at \(k=\alpha\) when \(\alpha\in\mathbb N\);
more precisely, \(S_\alpha\) is \(C^{\lceil\alpha\rceil-1}\) near \(q\), and
the next derivative has a finite jump (integer \(\alpha\)) or blows up
(\(\alpha\notin\mathbb N\)). Away from prime powers \(S_\alpha\) is real
analytic.

**Proof.** Inserting the atomic measure \(d\psi=\sum_n\Lambda(n)\delta_n\)
gives
\[
I_{0+}^{\alpha}\psi(x)
=\frac1{\Gamma(\alpha)}\int_0^x(x-t)^{\alpha-1}\psi(t)\,dt
=\frac1{\Gamma(\alpha+1)}\sum_{n\le x}\Lambda(n)(x-n)^\alpha .
\tag{3.3}
\]
Here the last identity follows by Fubini (finite sum for each fixed \(x\)).
Multiplying by \(\Gamma(\alpha+1)x^{-\alpha}\) gives (3.1). Formula (3.2)
follows directly from (1.1). Since \(\alpha>0\), the newly entering term
vanishes for \(x<q\) and, as \(x\downarrow q\) from above, it behaves like
\((x-q)^\alpha\); all finitely many terms with \(n<q\) are analytic near \(q\).
Differentiating the local term \(k\) times gives a multiple of
\((x-q)^{\alpha-k}\), yielding the stated regularity. \(\square\)

For the Möbius mean, the same argument gives cusps at every squarefree integer
\(n\) (with coefficient \(\mu(n)\)); at every non-squarefree integer the
Möbius value vanishes, so no singularity occurs there.

---

## 4. The Gamma coefficient and the sharp summability threshold

### Lemma 4.1 (Asymptotics of \(c_\alpha(\rho)\))
Fix \(\alpha\in\mathbb R\) with \(\alpha>-1\). For
\(\rho=\beta+i\gamma\) with \(0\le\beta\le1\) and \(|\gamma|\to\infty\),
\[
\frac{\Gamma(\rho)}{\Gamma(\rho+\alpha+1)}
=\rho^{-\alpha-1}\Bigl(1+O_\alpha(|\gamma|^{-1})\Bigr)
\quad\text{uniformly in }\beta,
\tag{4.1}
\]
where \(\rho^{-\alpha-1}\) uses the principal branch. In particular
\[
|c_\alpha(\rho)|=\Gamma(\alpha+1)\,|\gamma|^{-\alpha-1}
 \Bigl(1+O_\alpha(|\gamma|^{-1})\Bigr).
\tag{4.2}
\]
Here \(c_\alpha(\rho)=\Gamma(\alpha+1)\Gamma(\rho)/\Gamma(\rho+\alpha+1)\).

**Proof.** This is a direct consequence of Stirling's formula in the sector
around the positive imaginary axis: for fixed \(a\),
\(\Gamma(z+a)/\Gamma(z+b)\sim z^{a-b}\) uniformly when
\(|\arg z|\le\pi-\delta\). Taking \(a=0\), \(b=\alpha+1\), \(z=\rho\), and
using \(|\gamma|\to\infty\) gives (4.1). \(\square\)

### Lemma 4.2 (Exact summability threshold)
For every fixed \(\alpha>0\),
\[
\sum_{\rho}|c_\alpha(\rho)|<\infty.
\tag{4.3}
\]
For \(\alpha=0\) or \(-1<\alpha<0\), the same sum diverges:
\[
\sum_{\rho}|c_0(\rho)|
=\sum_\rho\frac1{|\rho|}=\infty,\qquad
\sum_\rho|c_\alpha(\rho)|=\infty\quad(-1<\alpha<0).
\tag{4.4}
\]
At \(\alpha=-1\), the factor \(\Gamma(\alpha+1)\) is undefined (a pole).

**Proof.** By (2.2), the number of zeros in the unit interval
\([T,T+1]\) is \(O(\log(T+2))\) (a dyadic block \([T,2T]\) contains \(O(T\log T)\) zeros). Hence, for fixed \(\alpha>-1\),
\[
\sum_\rho|c_\alpha(\rho)|
\asymp_\alpha \sum_{k\ge2}k^{-\alpha-1}\log(k+2).
\tag{4.5}
\]
The series converges exactly when \(\alpha+1>1\), i.e. \(\alpha>0\). At
\(\alpha=0\) it reduces to \(\sum k^{-1}\log k=\infty\); for \(-1<\alpha<0\) it
diverges even more strongly. The poles of \(\Gamma(\alpha+1)\) at
\(\alpha=-1,-2,\dots\) are immediate obstructions. \(\square\)

Similarly, if we truncate at ordinate \(T\),
\[
\sum_{|\gamma|>T}|c_\alpha(\rho)|
=O_\alpha\bigl(T^{-\alpha}(\log T)\bigr),\qquad
T\ge2,\ \alpha>0.
\tag{4.6}
\]
Thus fractional order controls the *tail at infinity*: high zeros are damped
like \(|\gamma|^{-\alpha-1}\), while every individual zero has nonzero
coefficient.

### Lemma 4.3 (Small-order mass)
Let \(C_\alpha=\sum_\rho|c_\alpha(\rho)|\). As \(\alpha\downarrow0\),
\[
C_\alpha=\frac{\Gamma(\alpha+1)}{\pi\alpha^2}(1+o(1))
\sim\frac1{\pi\alpha^2}.
\tag{4.7}
\]
In particular \(C_\alpha\le C\alpha^{-2}\) for \(0<\alpha\le1/2\).

**Proof.** The zeros come in conjugate pairs \(\rho,\bar\rho\). Let
\(\gamma_1\le\gamma_2\le\cdots\) be the positive ordinates. By (4.2),
\[
C_\alpha
=2\Gamma(\alpha+1)\sum_{j\ge1}\gamma_j^{-\alpha-1}
  \bigl(1+O_\alpha(\gamma_j^{-1})\bigr).
\tag{4.8}
\]
For the uniformity as \(\alpha\downarrow0\), the Stirling ratio satisfies, uniformly for \(0\le\Re\rho\le1\) and \(0<\alpha\le\frac12\),
\[
\left|\frac{\Gamma(\rho)}{\Gamma(\rho+\alpha+1)}\rho^{\alpha+1}-1\right|
\le C\,\frac{\alpha(1+\alpha)}{|\gamma|} ,
\]
so the relative error in (4.8) is \(O(\alpha(1+\alpha)/\gamma_j)\) uniformly in this range. Using (2.2) and summation by parts,
\[
\sum_{\gamma_j\le T}\gamma_j^{-\alpha-1}
=\int_{2}^{T}t^{-\alpha-1}\,dN(t).
\tag{4.9}
\]
For \(N(t)=\frac{t}{2\pi}\log\frac{t}{2\pi}-\frac{t}{2\pi}+O(\log t)\),
integration by parts gives
\[
\int_{2}^{\infty}t^{-\alpha-1}\,dN(t)
=\frac{1}{2\pi\alpha^2}+O\!\left(\frac1\alpha\right)
\quad(\alpha\downarrow0).
\tag{4.10}
\]
Indeed, the leading term is
\[
\frac{\alpha+1}{2\pi}\int_{2}^{\infty}t^{-\alpha-1}
  \log\frac{t}{2\pi}\,dt,
\]
whose \(1/\alpha^2\) contribution is \(1/(2\pi\alpha^2)\), while the
\(-\frac{t}{2\pi}\) part and the boundary term contribute
\(O(1/\alpha)\). The error from \(O(\log t)\) contributes \(O(1)\) after the
same integration by parts. By the uniform Stirling bound above, the error factor contributes at most \(C\alpha(1+\alpha)\sum_j\gamma_j^{-\alpha-2}=O(1)\) uniformly for \(0<\alpha\le\frac12\). Multiplying by \(2\Gamma(\alpha+1)\) gives (4.7). \(\square\)

---

## 5. Mellin transform and exact zero expansion for \(S_\alpha\)

### Lemma 5.1 (Mellin transform)
For every \(\alpha>0\) and \(\Re s>1\),
\[
\int_1^\infty S_\alpha(x)x^{-s-1}\,dx
=B(s,\alpha+1)\Bigl(-\frac{\zeta'(s)}{\zeta(s)}\Bigr),
\tag{5.1}
\]
and
\[
\int_1^\infty T_\alpha(x)x^{-s-1}\,dx
=B(s,\alpha+1)\frac1{\zeta(s)},
\tag{5.2}
\]
and
\[
\int_1^\infty J_\alpha(x)x^{-s-1}\,dx
=B(s,\alpha+1)\log\zeta(s).
\tag{5.3}
\]

**Proof.** For (5.1), insert (1.1) and interchange:
\[
\int_1^\infty S_\alpha(x)x^{-s-1}\,dx
=\sum_{n\ge2}\Lambda(n)\int_n^\infty
  \Bigl(1-\frac n x\Bigr)^\alpha x^{-s-1}\,dx .
\tag{5.4}
\]
Put \(u=n/x\); then \(x=n/u\), \(dx=-n u^{-2}du\), and
\[
\int_n^\infty \Bigl(1-\frac n x\Bigr)^\alpha x^{-s-1}\,dx
=n^{-s}\int_0^1u^{s-1}(1-u)^\alpha\,du
=n^{-s}B(s,\alpha+1).
\tag{5.5}
\]
Absolute convergence of the sum and of the Beta integral holds for
\(\Re s>1\), \(\alpha>0\). Since
\(\sum\Lambda(n)n^{-s}=-\zeta'(s)/\zeta(s)\), (5.1) follows. The same
interchange with coefficients \(\mu(n)\) and \(1/\log n\) (for prime powers)
gives (5.2) and (5.3), using \(\sum\mu(n)n^{-s}=1/\zeta(s)\) and
\(\sum_{n\ge2}\frac{\Lambda(n)}{\log n}n^{-s}=\log\zeta(s)\). \(\square\)

### Theorem 5.2 (Exact fractional Riesz–Perron zero expansion)
Let \(\alpha>0\). For every \(x\ge2\),
\[
\boxed{\;
S_\alpha(x)=\frac{x}{\alpha+1}
-\sum_{\rho}\frac{\Gamma(\alpha+1)\Gamma(\rho)}
  {\Gamma(\rho+\alpha+1)}x^\rho
-\log(2\pi)+R_\alpha(x),
\qquad |R_\alpha(x)|\le C_\alpha x^{-1},
\;}
\tag{5.6}
\]
with the zero sum absolutely convergent, zeros counted with multiplicity, and
\[
-\frac{\zeta'(0)}{\zeta(0)}=-\log(2\pi).
\tag{5.7}
\]

**Proof.** First suppose \(x\) is not a prime power, so \(x/n\ne1\) for every
\(n\) with \(\Lambda(n)\ne0\). By the inverse Mellin formula, for \(c>1\),
\[
S_\alpha(x)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
\left(-\frac{\zeta'(s)}{\zeta(s)}\right)
B(s,\alpha+1)x^s\,ds .
\tag{5.8}
\]
Indeed, for \(y>1\),
\[
\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
y^sB(s,\alpha+1)\,ds=(1-y^{-1})^\alpha,
\tag{5.9}
\]
because the left side is the inverse Mellin transform of
\(u\mapsto(1-u)^\alpha\mathbf 1_{(0,1)}(u)\); for \(y<1\) the integral is
zero. Formula (5.8) then follows by summing over \(n\) with \(y=x/n>1\).

Now move the contour to the vertical line \(\Re s=-1-\delta\), where
\(0<\delta<1\) is chosen so that the line avoids the poles of \(B(s,\alpha+1)\) and the zeta zeros. This strip contains the poles \(s=1\) and the nontrivial zeros \(\rho\); the poles of \(B\) at \(s=0,-1\) are handled explicitly below; the trivial zeros at \(s=-2k\) lie
strictly to the left and are not crossed. On the vertical line
\(\Re s=-1-\delta\), Stirling's formula gives
\(|B(s,\alpha+1)|\ll_\alpha |t|^{-\alpha-1}\) as \(|t|\to\infty\), and
\(\zeta'/\zeta(s)=O(\log(|t|+2))\) away from its poles. Therefore the shifted
vertical integral is \(O_\alpha(x^{-1-\delta})\), hence \(O_\alpha(x^{-1})\).

Compute residues in the crossed strip:

- At \(s=1\), \(\zeta(s)\sim1/(s-1)\), so
  \(-\zeta'(s)/\zeta(s)\sim1/(s-1)\). Since
  \(B(1,\alpha+1)=1/(\alpha+1)\), the residue is \(x/(\alpha+1)\).
- At a zero \(\rho\) of multiplicity \(m_\rho\),
  \(-\zeta'(s)/\zeta(s)\sim -m_\rho/(s-\rho)\); since
  \(B(\rho,\alpha+1)\) is finite and nonzero for \(\Re\rho>0\), the residue is
  \(-m_\rho B(\rho,\alpha+1)x^\rho\), which is the term in (5.6) summed with
  multiplicity.
- At \(s=0\), \(\Gamma(s)\) has residue \(1\) and
  \(\Gamma(\alpha+1)/\Gamma(s+\alpha+1)\to1\); hence
  \(\operatorname{Res}_{s=0}B(s,\alpha+1)=1\), and the residue is
  \(-\zeta'(0)/\zeta(0)=-\log(2\pi)\).
- At \(s=-1\), \(B(s,\alpha+1)\) has a simple pole and
  \(-\zeta'/\zeta(-1)\) is finite; the residue is a constant times
  \(x^{-1}\), absorbed into \(O_\alpha(x^{-1})\).

The sum of zero residues converges absolutely by Lemma 4.2, so collecting all
of them is legitimate. This proves (5.6) for non-prime-power \(x\). Both sides
are continuous at prime powers: the left side by Proposition 3.1, the right
side because the zero series converges uniformly on compact subsets of
\((0,\infty)\) by (4.6) and the remaining terms are continuous. Hence (5.6)
extends to all \(x\ge2\). \(\square\)

### Remark 5.3 (What smooths and what does not)
The coefficient \(c_\alpha(\rho)\) is nonzero for every zero \(\rho\) and every
\(\alpha>0\). Thus:
- increasing \(\alpha\) damps high ordinates like \(|\gamma|^{-\alpha-1}\);
- it never deletes a zero from the series;
- it never changes the rightmost real part appearing in the asymptotic
  exponential scale;
- the zeros of \(B(s,\alpha+1)\) in the complex \(s\)-plane occur at
  \(s=-\alpha-1,-\alpha-2,\dots\), all with negative real part, so the
  multiplier cannot cancel a zeta zero in \(0<\Re s<1\).

---

## 6. Abscissa invariance and RH criteria

### Theorem 6.1 (Exact abscissa formula)
Fix \(\alpha>0\) and put
\[
H_\alpha(x):=S_\alpha(x)-\frac{x}{\alpha+1}.
\tag{6.1}
\]
Let \(\Theta=\sup\{\Re\rho:\rho\in\mathcal Z\}\). Then
\[
\boxed{\quad
\inf\{\theta\in[0,1]:H_\alpha(x)=O(x^\theta)\}=\Theta,
\quad}
\tag{6.2}
\]
and \(H_\alpha(x)=O_\alpha(x^\Theta)\). In particular,
\[
\mathrm{RH}\iff H_\alpha(x)=O_\alpha(x^{1/2}).
\tag{6.3}
\]
More generally, if \(0<\theta<1\) and \(H_\alpha(x)=O(x^\theta)\), then
\[
1-\theta\le\Re\rho\le\theta
\quad\text{for every nontrivial zero }\rho.
\tag{6.4}
\]
If \(0<\theta<1/2\), no such bound can hold (nontrivial zeros exist); if
\(\theta=1/2\), the bound is equivalent to RH.

**Proof.** From (5.6),
\[
|H_\alpha(x)|
\le \sum_\rho|c_\alpha(\rho)|x^{\Re\rho}
 +\log(2\pi)+|R_\alpha(x)|
\le C_\alpha' x^\Theta,
\tag{6.5}
\]
because \(\sum|c_\alpha(\rho)|<\infty\) and \(1,x^{-1}=O(x^\Theta)\) for
\(\Theta\ge1/2\). Thus \(\Theta\) belongs to the set in (6.2), so the infimum
is at most \(\Theta\).

Conversely, suppose \(H_\alpha(x)=O(x^\theta)\) with \(\theta\in(0,1)\).
Then the Mellin integral
\[
\mathcal M_\alpha(s):=\int_1^\infty H_\alpha(x)x^{-s-1}\,dx
\tag{6.6}
\]
converges absolutely and defines a holomorphic function for \(\Re s>\theta\).
On the half-plane \(\Re s>1\), Lemma 5.1 gives
\[
\mathcal M_\alpha(s)
=B(s,\alpha+1)\left(-\frac{\zeta'(s)}{\zeta(s)}\right)
-\frac{1}{(\alpha+1)(s-1)}.
\tag{6.7}
\]
The right side is meromorphic for \(\Re s>0\). By uniqueness of analytic
continuation, it must be holomorphic for \(\Re s>\theta\). At any zero
\(\rho\in\mathcal Z\) with \(\Re\rho>0\), the term \(-\zeta'/\zeta(s)\) has
a pole, while \(B(\rho,\alpha+1)\) is finite and nonzero. The first term's
pole at \(s=1\) is canceled by the subtracted term
\(1/((\alpha+1)(s-1))\), so \(s=1\) is removable. Therefore no zero with
\(\Re\rho>\theta\) can exist. The functional equation pairs \(\rho\) with
\(1-\rho\), giving \(\Re\rho\ge1-\theta\) as well. This proves (6.4). If
\(\theta<\Theta\), we contradict the definition of \(\Theta\), so the infimum
is at least \(\Theta\), proving (6.2).

Finally, \(H_\alpha=O(x^{1/2})\) implies no zero has \(\Re\rho>1/2\), and
functional-equation symmetry implies all satisfy \(\Re\rho=1/2\), which is RH.
Conversely, under RH we have \(\Theta=1/2\), so (6.5) gives
\(H_\alpha=O_\alpha(x^{1/2})\). \(\square\)

### Corollary 6.2 (Exponent bounds weaker than RH)
If one proves only
\[
S_\alpha(x)=\frac{x}{\alpha+1}+O(x^\theta)
\tag{6.8}
\]
for some \(\theta>1/2\), the conclusion is only the symmetric zero-free strip
\(1-\theta\le\Re\rho\le\theta\). Since \(\Theta\) is unchanged, no fixed
fractional smoothing order improves the exponent threshold \(1/2\). Under RH
itself, every fixed \(\alpha>0\) removes the classical logarithmic factor and
gives \(O(x^{1/2})\).

### Corollary 6.3 (The \(\alpha=0\) and small-\(\alpha\) bridge)
At \(\alpha=0\), \(S_0(x)=\psi(x)\) has jumps and the zero sum
\(\sum x^\rho/\rho\) is only conditionally convergent; absolute convergence
fails by Lemma 4.2. Under RH, \(S_0(x)-x=O(x^{1/2}(\log x)^2)\) classically.
Under the same RH hypothesis, for every fixed \(\alpha>0\), (5.6) gives
\[
|H_\alpha(x)|\le C_\alpha x^{1/2}+O(1).
\tag{6.9}
\]
Choose \(\alpha=\alpha(x)=1/\log x\). By Lemma 4.3,
\(C_{\alpha(x)}\le C(\log x)^2\), so
\[
H_{1/\log x}(x)=O\bigl(x^{1/2}(\log x)^2\bigr).
\tag{6.10}
\]
Thus letting the order shrink like \(1/\log x\) continuously interpolates
between the fractional \(O(x^{1/2})\) bound and the endpoint
\(O(x^{1/2}(\log x)^2)\) for \(\psi\). The blow-up \(\alpha^{-2}\) is the
precise reason no uniform constant can survive at \(\alpha=0\).

---

## 7. Mertens and prime-counting means

### Theorem 7.1 (Mertens fractional mean)
Fix \(\alpha>0\). For \(T_\alpha\) defined in (1.1):

1. If \(T_\alpha(x)=O(x^\theta)\) for some \(0<\theta<1\), then every
   nontrivial zero satisfies \(\Re\rho\le\theta\), and by functional-equation
   symmetry \(1-\theta\le\Re\rho\le\theta\). In particular,
   \[
   T_\alpha(x)=O(x^{1/2})\Longrightarrow\mathrm{RH}.
   \tag{7.1}
   \]
2. Under RH, for every \(\varepsilon>0\),
   \[
   T_\alpha(x)=O_{\alpha,\varepsilon}(x^{1/2+\varepsilon}).
   \tag{7.2}
   \]
   Hence
   \[
   \mathrm{RH}\iff
   \Bigl(\forall\,\varepsilon>0:\ 
   T_\alpha(x)=O_{\alpha,\varepsilon}(x^{1/2+\varepsilon})\Bigr).
   \tag{7.3}
   \]

**Proof.** (1) If \(T_\alpha(x)=O(x^\theta)\), then its Mellin transform
\(\int_1^\infty T_\alpha(x)x^{-s-1}dx\) is holomorphic for \(\Re s>\theta\).
By (5.2) it equals \(B(s,\alpha+1)/\zeta(s)\). For \(\Re s>0\),
\(B(s,\alpha+1)\) is finite and nonzero; therefore a zero of \(\zeta\) with
\(\Re\rho>\theta\) would give a pole, contradiction. Symmetry gives the strip.

(2) Under RH, Littlewood's classical estimate gives \(M(t)=O_\varepsilon(t^{1/2+\varepsilon})\).
Integrating by parts,
\[
T_\alpha(x)=\frac{\alpha}{x}\int_0^x
  \Bigl(1-\frac t x\Bigr)^{\alpha-1}M(t)\,dt .
\tag{7.4}
\]
Insert \(|M(t)|\le C_\varepsilon t^{1/2+\varepsilon}\) and substitute
\(u=t/x\):
\[
|T_\alpha(x)|
\le C_\varepsilon\alpha x^{1/2+\varepsilon}
 \int_0^1(1-u)^{\alpha-1}u^{1/2+\varepsilon}\,du
=C_{\alpha,\varepsilon}x^{1/2+\varepsilon},
\tag{7.5}
\]
since the Beta integral converges for \(\alpha>0\) and
\(1/2+\varepsilon>-1\). This proves (7.2). The converse follows from part 1.
\(\square\)

### Remark 7.2 (Why \(O(x^{1/2})\) is not asserted under RH for \(T_\alpha\))
RH alone does not control multiplicities of zeros or small values of
\(\zeta'(\rho)\). In contour/residue form, \(1/\zeta(s)\) may have poles of
order \(m_\rho\ge1\), producing logarithmic factors, and even for simple zeros
one would need absolute control of \(1/|\zeta'(\rho)|\). Thus the safe
RH-equivalent formulation is the \(\varepsilon\)-one in (7.3). This is a
genuine difference from \(-\zeta'/\zeta\), whose poles are always simple even at
multiple zeros, because residues are \(m_\rho\) rather than derivatives of
\(\zeta^{-1}\).

### Proposition 7.3 (Riemann prime-counting mean and branch-point obstruction)
For \(J_\alpha\) defined in (1.1), the Mellin identity (5.3) holds. Unlike
\(S_\alpha\) and \(T_\alpha\), the factor \(\log\zeta(s)\) has logarithmic
branch points at every zero of \(\zeta\), so shifting the contour cannot yield
a meromorphic residue series analogous to (5.6). A zero gives a local term
\(m_\rho\log(s-\rho)\); its inverse Mellin contribution is not a single
monomial \(x^\rho\) but an infinite logarithmic-type expansion. Hence
fractional Riesz smoothing of \(\Pi(x)\) does not isolate zeros into additive
terms of the form \(x^\rho\) without passing to a derivative. Moreover the
pole of \(\zeta\) at \(s=1\) gives a logarithmic branch point in \(\log\zeta\),
whose inverse Mellin transform is the expected main growth of
Riemann's prime-counting function, not a pole residue.

---

## 8. No-go theorems and counterexamples

### Theorem 8.1 (Variable order at the \(\sqrt{x}\) threshold is vacuous)
Let \(\alpha=\alpha(x)>0\) be any order function with \(\alpha(x)\ge\sqrt x\)
for all sufficiently large \(x\). Then, without RH and indeed without PNT,
Chebyshev's elementary estimate \(\psi(t)\le Ct\) implies
\[
\left|S_{\alpha(x)}(x)-\frac{x}{\alpha(x)+1}\right|
\le (C+1)\frac{x}{\alpha(x)+1}=O(\sqrt x),
\tag{8.1}
\]
and, using \(|M(t)|\le t\),
\[
|T_{\alpha(x)}(x)|=O(\sqrt x).
\tag{8.2}
\]
Thus the estimates \(S_{\alpha(x)}-x/(\alpha(x)+1)=O(x^{1/2})\) and
\(T_{\alpha(x)}=O(x^{1/2})\) hold automatically once \(\alpha(x)\ge\sqrt x\).
They cannot distinguish RH from its failure; any implication from this
variable-order condition to RH would amount to an entirely new proof of RH
from Chebyshev's estimate alone.

**Proof.** From (3.1) and \(\psi(t)\ge0\),
\[
S_\alpha(x)=\frac{\alpha}{x^\alpha}
 \int_0^x(x-t)^{\alpha-1}\psi(t)\,dt
\le C\frac{\alpha}{x^\alpha}\int_0^x(x-t)^{\alpha-1}t\,dt
=C\frac{x}{\alpha+1}.
\tag{8.3}
\]
(The integral is \(x^{\alpha+1}/[\alpha(\alpha+1)]\).) Since
\(x/(\alpha+1)>0\), (8.1) follows. For \(T_\alpha\),
\[
|T_\alpha(x)|
\le \frac{\alpha}{x^\alpha}
 \int_0^x(x-t)^{\alpha-1}|M(t)|\,dt
\le \frac{\alpha}{x^\alpha}
 \int_0^x(x-t)^{\alpha-1}t\,dt
=\frac{x}{\alpha+1}=O(\sqrt x).
\tag{8.4}
\]
The constants are absolute. \(\square\)

### Theorem 8.2 (Finite-mode countermodel for variable order)
Let \(\beta\in(1/2,1)\) and \(\gamma\in\mathbb R\) be fixed, and let
\[
\rho=\beta+i\gamma,\qquad
F_\rho(t):=t^\rho\qquad(t\ge0).
\]
Define the fractional Riesz average
\[
H_\alpha^{[\rho]}(x):=
\frac{\alpha}{x^\alpha}\int_0^x
  (x-t)^{\alpha-1}t^\rho\,dt
=\frac{\Gamma(\alpha+1)\Gamma(\rho+1)}
       {\Gamma(\rho+\alpha+1)}\,x^\rho .
\tag{8.5}
\]
If \(\alpha=\alpha(x)=\sqrt x\), then as \(x\to\infty\),
\[
|H_{\sqrt x}^{[\rho]}(x)|=O_\rho\bigl(x^{\beta/2}\bigr)
=o(x^{1/2}),
\tag{8.6}
\]
because \(\beta<1\). Thus an \(O(x^{1/2})\) (even \(o(x^{1/2})\)) bound for
the fractional average at variable order \(\sqrt x\) is compatible with a
mode of real exponent \(\beta>1/2\). For fixed \(\alpha>0\), however, the
coefficient is never zero: \(c_\alpha(\rho)\ne0\), so the same mode survives in
the exact zero series.

**Proof.** By the Beta integral,
\[
\int_0^x(x-t)^{\alpha-1}t^\rho\,dt
=x^{\alpha+\rho}B(\rho+1,\alpha)
=\frac{\Gamma(\rho+1)\Gamma(\alpha)}
       {\Gamma(\rho+\alpha+1)}x^{\alpha+\rho};
\tag{8.7}
\]
multiplying by \(\alpha/x^\alpha\) and using \(\alpha\Gamma(\alpha)=\Gamma(\alpha+1)\)
gives (8.5). For fixed \(\rho\) and \(\alpha\to\infty\),
\[
\frac{\Gamma(\alpha+1)}{\Gamma(\alpha+\rho+1)}
\sim\alpha^{-\rho}
\tag{8.8}
\]
by Stirling's formula. Since \(\alpha=\sqrt x\), this gives
\[
|H_{\sqrt x}^{[\rho]}(x)|
\sim |\Gamma(\rho+1)|\,x^\beta(\sqrt x)^{-\beta}
=|\Gamma(\rho+1)|\,x^{\beta/2}.
\tag{8.9}
\]
As \(\beta<1\), \(\beta/2<1/2\), proving (8.6). \(\square\)

### Remark 8.3 (Interpretation)
Theorem 8.2 is a countermodel in the class of power-law expansions, not a claim
about the actual zeta zero set. It isolates why no general theorem can deduce
absence of off-critical modes from variable-order smoothing at
\(\alpha\asymp\sqrt x\).

### Theorem 8.4 (Negative orders and fractional differentiation)
Let \(-1<\alpha<0\), and let \(c_\alpha(\rho)\) be defined by (1.5) (then
\(\Gamma(\alpha+1)\) and \(\Gamma(\rho+\alpha+1)\) are finite). Then
\[
|c_\alpha(\rho)|
=\Gamma(\alpha+1)|\gamma|^{-\alpha-1}(1+o(1))\longrightarrow 0
\quad(\alpha<0,\ |\gamma|\to\infty),
\tag{8.10}
\]
because \(-\alpha-1\in(-1,0)\); the decay is nevertheless too slow for
summability:
\[
\sum_{\rho}|c_\alpha(\rho)|=\infty.
\tag{8.11}
\]
Indeed, since \(1+\alpha\in(0,1)\), the zero-counting density gives
\[
\sum_{\rho}|c_\alpha(\rho)|
\asymp_\alpha \int^\infty t^{-(1+\alpha)}\log t\;dt=\infty .
\tag{8.11a}
\]
At \(\alpha=-1\), \(\Gamma(\alpha+1)\) has a pole. Consequently one cannot
represent a fractional derivative of order \(|\alpha|\) by an absolutely
convergent zero-by-zero sum.

In the time domain, if \(0<\beta<1\), the Riemann–Liouville derivative of the
step function \(\psi\) exists almost everywhere away from prime powers and is
\[
D_{0+}^{\beta}\psi(x)
=\frac{1}{\Gamma(1-\beta)}
  \sum_{n\le x}\frac{\Lambda(n)}{(x-n)^\beta}
\quad(x\notin\{p^k\}),
\tag{8.12}
\]
with
\[
D_{0+}^{\beta}\psi(x)\sim
\frac{\Lambda(q)}{\Gamma(1-\beta)(x-q)^\beta}
\qquad(x\downarrow q,\ q=p^k).
\tag{8.13}
\]
Thus fractional differentiation produces an integrable singularity at every
prime power rather than a smooth global function.

**Proof.** Equation (8.10) is Lemma 4.1. Although the individual terms tend to
zero, \(-\alpha-1\in(-1,0)\); by (2.2) the zero sum behaves like
\[
\sum_{k\ge2}k^{-\alpha-1}\log(k+2),
\]
which diverges because the exponent \(-\alpha-1\) is greater than \(-1\).
Equivalently, \(\int^\infty t^{-\alpha-1}\log t\,dt=\infty\). Thus (8.11),
and (8.11a), as explained in the statement, follow. For (8.12),
\[
I_{0+}^{1-\beta}\psi(x)
=\frac{1}{\Gamma(2-\beta)}
  \sum_{n\le x}\Lambda(n)(x-n)^{1-\beta}.
\tag{8.14}
\]
Differentiating termwise away from the atoms gives
\[
D_{0+}^{\beta}\psi(x)
=\frac{1-\beta}{\Gamma(2-\beta)}
  \sum_{n\le x}\Lambda(n)(x-n)^{-\beta}
=\frac{1}{\Gamma(1-\beta)}
  \sum_{n\le x}\Lambda(n)(x-n)^{-\beta},
\tag{8.15}
\]
because \(\Gamma(2-\beta)=(1-\beta)\Gamma(1-\beta)\). The local asymptotic
(8.13) is then immediate. \(\square\)

### Corollary 8.5 (Positivity alone is uninformative)
Since \(\alpha>0\) and \(\Lambda(n)\ge0\),
\[
S_\alpha(x)>0\qquad(x>2).
\]
This positivity holds for every \(\alpha>0\) and gives no zero-location
information by itself. Likewise \(1-n/x\ge0\) and all Riesz weights are
nonnegative; any positivity statement about \(S_\alpha\) is independent of RH.

---

## 9. Numerical verification

The accompanying script `verify_fractional_riesz.py` performs exact finite
summations over prime powers and compares them with (5.6) truncated at the
first 150 nontrivial zeros (computed by `mpmath.zetazero`). It also checks:
- the constant \(-\log(2\pi)\);
- the Gamma-coefficient asymptotic (4.2);
- the automatic variable-order bound at \(\alpha=\sqrt x\);
- the slow decay of individual formal negative-order coefficients and the
  resulting unbounded growth of their positive-zero partial sums;
- values of \(T_\alpha\) to confirm the Mertens fractional summation.

Representative output is saved in `verification_output.txt`. Numerical
agreement corroborates the identities and the sign of the constant; it is not
used as a proof.

---

## 10. Open points and limitations

1. **\(\Theta\) is unknown.** Determining \(\Theta\) is exactly RH. The report
   proves that fixed-order fractional Riesz smoothing preserves \(\Theta\)
   exactly, so it cannot lower the difficulty of RH by changing the exponent.
2. **Variable order in the intermediate regime.** For fixed \(\alpha>0\), (6.2)
   is exact; for \(\alpha(x)\ge\sqrt x\), Theorem 8.1 trivializes the
   \(O(\sqrt x)\) condition. The intermediate range
   \(1\ll\alpha(x)\ll\sqrt x\), and separately the regime \(\alpha(x)\downarrow0\),
   are not settled here. The Mellin proof of Theorem 6.1 relies on a fixed
   \(\alpha\) and cannot be applied naively to variable order.
3. **Mertens endpoint.** Whether RH alone implies \(T_\alpha(x)=O(x^{1/2})\)
   (without \(+\varepsilon\)) is not decided. Multiple zeros or very small
   values of \(\zeta'\) may produce logarithmic or larger losses; the safe
   equivalence is (7.3).
4. **Prime-counting branch points.** The exact inverse Mellin asymptotic of
   \(J_\alpha\) beyond the leading pole at \(s=1\) involves branch cuts at the
   zeta zeros; a detailed signed/oscillatory expansion was not pursued.
5. **This report does not claim any new route to RH.** The genuine fractional
   contribution established here is structural: the Beta multiplier gives a
   sharp \(\alpha>0\) summability threshold, an exact zero expansion with
   complete constant and remainder, and exact exponent invariance; conversely,
   variable order above \(\sqrt x\) and negative-order differentiation have
   explicit no-go obstructions.

---

## 11. References within the project

See `references.md` for the classification into classical tools, prior
project inputs, and results proved here.
