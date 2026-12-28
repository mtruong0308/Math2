# Fractional powers of the Dedekind eta function and generalized Euler products

**Packet P3.** This note studies the analytic branches of \(\eta(\tau)^\alpha\) and
\((q;q)_\infty^{-\alpha}\) for arbitrary complex \(\alpha\), exact modular
transformation laws with real nonintegral powers, fractional calculus in the
parameter \(\alpha\), and rigorous cusp and coefficient asymptotics.

All numerical and symbolic identities quoted below are checked in `verify.py`;
the output is in `verify_output.txt`. Imported standard results are identified
in §7 and in `sources.md`.

---

## 1. Definitions, branches, and convergence

Let \(\mathbb H=\{\tau\in\mathbb C:\operatorname{Im}\tau>0\}\), \(q=e^{2\pi i\tau}\),
and use the principal logarithm \(\operatorname{Log}\) (argument in \((-\pi,\pi)\)).
The Dedekind eta function is
\[
  \eta(\tau)=e^{\pi i\tau/12}\prod_{n=1}^{\infty}(1-q^n).
\]
Since \(|q|<1\), the product converges absolutely and locally uniformly on
\(\mathbb H\), and \(\eta(\tau)\ne0\). We fix the holomorphic logarithm
\[
  L(\tau)=\frac{\pi i\tau}{12}
          +\sum_{n=1}^{\infty}\operatorname{Log}(1-q^n).
  \tag{1.1}
\]
Here \(\operatorname{Re}(1-q^n)>0\), so the principal logs are unambiguous.
Moreover \(L(iy)\in\mathbb R\) for \(y>0\). Set
\[
  \eta(\tau)^\alpha:=\exp\!\bigl(\alpha L(\tau)\bigr),
  \qquad \alpha\in\mathbb C.
  \tag{1.2}
\]
This is entire in \(\alpha\) for fixed \(\tau\), nonzero on \(\mathbb H\), and
for integer \(\alpha\) agrees with the ordinary integral power of \(\eta\).

For \(|q|<1\), define
\[
  B(q):=-\sum_{n=1}^{\infty}\operatorname{Log}(1-q^n)
       =\sum_{m=1}^{\infty}\frac{\sigma_1(m)}{m}\,q^m,
  \qquad
  P_\alpha(q):=(q;q)_\infty^{-\alpha}
       :=\exp\!\bigl(\alpha B(q)\bigr),
  \tag{1.3}
\]
where \(\sigma_1(m)=\sum_{d\mid m}d\). The equality of the two expressions for
\(B(q)\) follows from \(-\operatorname{Log}(1-x)=\sum_{r\ge1}x^r/r\) and absolute
convergence. Thus \(P_\alpha\) is entire in \(\alpha\) and holomorphic in
\(|q|<1\), extends the integer-power product, and satisfies
\[
  \eta(\tau)^\alpha=e^{\pi i\alpha\tau/12}P_{-\alpha}(q)
  =q^{\alpha/24}P_{-\alpha}(q),
  \qquad
  L(\tau)=\frac{\pi i\tau}{12}-B(q).
  \tag{1.4}
\]
Here \(q^{\alpha/24}:=\exp(\alpha\cdot 2\pi i\tau/24)\).

---

## 2. Exact transformation laws

Let \(((x))=x-\lfloor x\rfloor-\tfrac12\) when \(x\notin\mathbb Z\) and
\(((x))=0\) when \(x\in\mathbb Z\). The Dedekind sum is
\[
  s(d,c)=\sum_{r=1}^{c-1}\Bigl(\!\Bigl(\frac r c\Bigr)\!\Bigr)
                        \Bigl(\!\Bigl(\frac{dr}{c}\Bigr)\!\Bigr),
  \qquad c\ge1.
\]

### Theorem 2.1 (transformation of \(L\) and \(\eta^\alpha\))

1. For all \(\tau\in\mathbb H\),
   \[
     L(\tau+1)=L(\tau)+\frac{\pi i}{12},
     \qquad
     L(-1/\tau)=L(\tau)+\frac12\operatorname{Log}(-i\tau),
     \tag{2.1}
   \]
   where \(\operatorname{Log}(-i\tau)\) is principal (note
   \(\operatorname{Re}(-i\tau)=\operatorname{Im}\tau>0\)).
2. For every \(\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)\)
   with \(c>0\),
   \[
     L(\gamma\tau)=L(\tau)+\frac12\operatorname{Log}(c\tau+d)
       +\pi i\left(\frac{a+d}{12c}-s(d,c)-\frac14\right).
     \tag{2.2}
   \]
   Here \(\operatorname{Log}(c\tau+d)\) is principal because
   \(\operatorname{Im}(c\tau+d)=c\operatorname{Im}\tau>0\).
3. Consequently, for every \(\alpha\in\mathbb C\),
   \[
     \eta(\tau+1)^\alpha=e^{\pi i\alpha/12}\eta(\tau)^\alpha,
     \qquad
     \eta(-1/\tau)^\alpha
       =\exp\!\Bigl(\frac{\alpha}{2}\operatorname{Log}(-i\tau)\Bigr)
        \eta(\tau)^\alpha,
     \tag{2.3}
   \]
   and, for \(c>0\),
   \[
     \eta(\gamma\tau)^\alpha
       =\exp\!\bigl(\pi i\alpha E(\gamma)\bigr)
        \exp\!\Bigl(\frac{\alpha}{2}\operatorname{Log}(c\tau+d)\Bigr)
        \eta(\tau)^\alpha,
     \quad
     E(\gamma)=\frac{a+d}{12c}-s(d,c)-\frac14.
     \tag{2.4}
   \]
   For \(c=0\) one has the \(T\)-law with the appropriate power of \(T\).

#### Proof
The first identity in (2.1) is immediate from (1.1), since replacing
\(\tau\) by \(\tau+1\) leaves \(q\) unchanged. For the second, classical eta
duality gives
\[
  \eta(-1/\tau)=(-i\tau)^{1/2}\eta(\tau)
  \tag{2.5}
\]
with the principal square root. The difference between the two sides of the
second identity in (2.1) is holomorphic on the connected set \(\mathbb H\)
and takes values in \(2\pi i\mathbb Z\); it is therefore constant. Evaluating
on \(\tau=iy\), where both \(L(iy)\) and \(L(i/y)\) are real and
\(\eta(i/y)=y^{1/2}\eta(iy)\), shows that the constant is zero.

For (2.2), the classical Dedekind-Rademacher formula for \(c>0\) states
\[
  \eta(\gamma\tau)
    =\exp\!\bigl(\pi i E(\gamma)\bigr)(c\tau+d)^{1/2}\eta(\tau),
  \tag{2.6}
\]
with the principal square root. Taking logarithms, the ambiguity is a
continuous integer-valued multiple of \(2\pi i\), hence constant in \(\tau\).
The \(S\) and \(T\) cases above give integer \(0\); the Dedekind-sum cocycle
(Euclidean algorithm in \(c,d\)) propagates this to all \(c>0\). This proves
(2.2). Exponentiating (2.2) multiplied by \(\alpha\) gives (2.4); the displayed
special cases are \(c=0\) and \(\gamma=S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\),
for which \(E(S)=-1/4\) and
\(\frac12\operatorname{Log}(\tau)-\pi i/4
 =\frac12\operatorname{Log}(-i\tau)\). ∎

**Remark 2.2 (branch sensitivity).** Formula (2.4) is the exact statement for
complex \(\alpha\). Writing only \((c\tau+d)^{\alpha/2}\) without specifying
the branch loses the factor \(\exp(\pi i\alpha E(\gamma))\) and is not
sufficient for nonintegral \(\alpha\).

---

## 3. Which powers are classically modular?

We use “classical holomorphic modular form” in the usual sense: weight
\(\kappa\in\frac12\mathbb Z\), transforming under a finite-index subgroup
\(\Gamma\subseteq\mathrm{SL}_2(\mathbb Z)\) (on the metaplectic cover when
\(\kappa\in\mathbb Z+\frac12\)) with a nowhere-zero multiplier
\(\chi(\gamma)\):
\[
  f(\gamma\tau)=\chi(\gamma)(c\tau+d)^\kappa f(\tau).
  \tag{3.1}
\]

### Theorem 3.1 (modularity obstruction)

Let \(\alpha\in\mathbb C\).

1. If \(\eta(\tau)^\alpha\) is a classical holomorphic modular form on a
   finite-index subgroup of \(\mathrm{SL}_2(\mathbb Z)\), with any
   finite-order character/multiplier, then necessarily
   \(\kappa=\alpha/2\), and hence \(\alpha\in\mathbb Z\) (or
   \(\alpha\in2\mathbb Z\) if only integral weights are allowed).
2. In particular, no irrational \(\alpha\) and no nonintegral rational
   \(\alpha\) yields a classical holomorphic modular form.
3. Conversely, for \(m\ge1\),
   \(\eta^{2m}\) is a scalar holomorphic cusp form of weight \(m\) on
   \(\mathrm{SL}_2(\mathbb Z)\) with the finite-order character given by the
   \(2m\)-th power of the eta multiplier, and \(\eta^{2m+1}\) is a cusp form
   of weight \(m+\tfrac12\) with multiplier on the metaplectic cover. For
   \(\alpha=0\) one gets the constant form; negative integer powers are
   meromorphic modular forms with poles at the cusps.
   In particular \(\eta^{24}=\Delta\) is the weight-12 cusp form for
   \(\mathrm{SL}_2(\mathbb Z)\).

#### Proof
Let \(\Gamma\) be finite-index and suppose (3.1) holds for
\(f=\eta^\alpha\). Choose \(\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma\)
with \(c\ne0\) (a finite-index subgroup cannot lie in the upper triangular
Borel subgroup). Replacing \(\gamma\) by \(-\gamma\) if necessary, which acts
identically on \(\mathbb H\), take \(c>0\). Comparing (3.1) with (2.4) gives,
for all \(\tau\in\mathbb H\),
\[
  \chi(\gamma)(c\tau+d)^\kappa
   =e^{\pi i\alpha E(\gamma)}
     \exp\!\Bigl(\frac{\alpha}{2}\operatorname{Log}(c\tau+d)\Bigr).
  \tag{3.2}
\]
As \(\tau\) ranges over \(\mathbb H\), \(w=c\tau+d\) ranges over \(\mathbb H\).
Taking the logarithmic derivative in \(\tau\) yields
\((\kappa-\alpha/2)\,c/(c\tau+d)=0\), whence \(\kappa=\alpha/2\). Since
classical weights lie in \(\frac12\mathbb Z\), this forces
\(\alpha=2\kappa\in\mathbb Z\).

For the converse, when \(\alpha=2m\) the square root in (2.6) disappears:
\[
  \eta(\gamma\tau)^{2m}
   =e^{2m\pi iE(\gamma)}(c\tau+d)^m\eta(\tau)^{2m}.
  \tag{3.3}
\]
The multiplier has finite order since \(\eta^{24}=\Delta\) is invariant of
weight \(12\). At every cusp \(\eta\) has a positive fractional order of
vanishing, so \(\eta^{2m}\) and \(\eta^{2m+1}\) are cusp forms (the latter on
the metaplectic cover). Negative powers have poles at the cusps. ∎

---

## 4. Generalized Euler product and coefficient polynomials

### Theorem 4.1 (generalized Euler transform)

For \(\alpha\in\mathbb C\) and \(|q|<1\), write
\[
  P_\alpha(q)=\sum_{n=0}^{\infty}p_\alpha(n)q^n.
  \tag{4.1}
\]
Then:

1. Each \(p_\alpha(n)\) is a polynomial in \(\alpha\) of degree at most \(n\),
   with rational coefficients, \(p_\alpha(0)=1\), \(p_\alpha(n)|_{\alpha=0}=0\)
   for \(n\ge1\), and
   \[
     [\alpha^n]p_\alpha(n)=\frac1{n!},
     \qquad
     [\alpha^1]p_\alpha(n)=\frac{\sigma_1(n)}{n}.
     \tag{4.2}
   \]
2. The polynomials are determined by the recurrence
   \[
     p_\alpha(0)=1,\qquad
     p_\alpha(n)=\frac{\alpha}{n}\sum_{k=1}^{n}\sigma_1(k)\,
                    p_\alpha(n-k)\quad(n\ge1).
     \tag{4.3}
   \]
   Equivalently,
   \[
     p_\alpha(n)=\sum_{r=1}^{n}\frac{\alpha^r}{r!}
       \sum_{\substack{k_1+\cdots+k_r=n\\ k_i\ge1}}
       \frac{\sigma_1(k_1)\cdots\sigma_1(k_r)}
            {k_1\cdots k_r}.
     \tag{4.4}
   \]
3. All coefficients of every \(p_\alpha(n)\) as a polynomial in \(\alpha\) are
   nonnegative; hence \(p_\alpha(n)>0\) for \(\alpha>0\) and \(n\ge1\).
4. The first polynomials are
   \[
   \begin{aligned}
     p_\alpha(1)&=\alpha,\\
     p_\alpha(2)&=\frac{3\alpha}{2}+\frac{\alpha^2}{2},\\
     p_\alpha(3)&=\frac{4\alpha}{3}+\frac{3\alpha^2}{2}
        +\frac{\alpha^3}{6},\\
     p_\alpha(4)&=\frac{7\alpha}{4}+\frac{59\alpha^2}{24}
        +\frac{3\alpha^3}{4}+\frac{\alpha^4}{24},\\
     p_\alpha(5)&=\frac{6\alpha}{5}+\frac{15\alpha^2}{4}
        +\frac{43\alpha^3}{24}+\frac{\alpha^4}{4}
        +\frac{\alpha^5}{120}.
   \end{aligned}
   \tag{4.5}
   \]

#### Proof
Since
\[
  B(q)=\sum_{m\ge1}\frac{\sigma_1(m)}m q^m
\]
and \(B(q)\) begins with \(q\), expanding
\(\exp(\alpha B(q))=\sum_{r\ge0}\alpha^r B(q)^r/r!\) gives (4.4), hence
polynomiality, degree \(\le n\), and nonnegativity of all coefficients. The
formula for the coefficient of \(\alpha\) follows from \(r=1\); the leading
coefficient comes from \(r=n\) and \(B(q)^n=q^n+\cdots\). To obtain (4.3),
logarithmically differentiate:
\[
  q\frac{d}{dq}\log P_\alpha(q)
    =\alpha qB'(q)
    =\alpha\sum_{k\ge1}\sigma_1(k)q^k.
\]
Comparing coefficients of \(q^n\) in
\(qP_\alpha'(q)=\alpha P_\alpha(q)\sum_{k\ge1}\sigma_1(k)q^k\)
gives (4.3). ∎

**Specializations.**
- \(\alpha=1\): \(P_1(q)=1/(q;q)_\infty=\sum_{n\ge0}p(n)q^n\), the partition
  generating function.
- \(\alpha=m\in\mathbb Z_{>0}\): \(p_m(n)\) counts \(m\)-colored partitions.
- \(\alpha=-1\): Euler’s pentagonal theorem gives
  \[
    P_{-1}(q)=(q;q)_\infty
      =\sum_{k\in\mathbb Z}(-1)^k q^{k(3k-1)/2}.
    \tag{4.6}
  \]
- From (1.4), \(\eta(\tau)^\alpha=q^{\alpha/24}P_{-\alpha}(q)\). In particular
  \[
    \Delta(\tau)=\eta(\tau)^{24}=qP_{-24}(q)
      =\sum_{n\ge1}\tau(n)q^n,
  \tag{4.7}
  \]
  so the Ramanujan coefficients are \(p_{-24}(n-1)\); this is an integral
  specialization of the same polynomial recurrence.

---

## 5. Fractional calculus in the parameter \(\alpha\)

For \(q\in(0,1)\), \(B(q)>0\). Let \(s\in(0,1)\), \(\alpha>0\), and let
\(\gamma(s,z)=\int_0^z t^{s-1}e^{-t}\,dt\) be the lower incomplete gamma
function. Define the Riemann-Liouville integral and Caputo derivative in the
parameter by
\[
  (I_{0+}^s F)(\alpha)=\frac1{\Gamma(s)}
     \int_0^\alpha(\alpha-u)^{s-1}F(u)\,du,
  \qquad
  ({}^C D_{0+}^s F)(\alpha)=\frac1{\Gamma(1-s)}
     \int_0^\alpha(\alpha-u)^{-s}F'(u)\,du.
  \tag{5.1}
\]

### Theorem 5.1 (fractional parameter calculus of \(P_\alpha\))

For every \(q\in(0,1)\), \(s\in(0,1)\), and \(\alpha>0\),
\[
  I_{0+}^s\bigl(P_\alpha(q)\bigr)
   =B(q)^{-s}P_\alpha(q)\,
      \frac{\gamma(s,\alpha B(q))}{\Gamma(s)},
  \tag{5.2}
\]
\[
  {}^C D_{0+}^s\bigl(P_\alpha(q)\bigr)
   =B(q)^{s}P_\alpha(q)\,
      \frac{\gamma(1-s,\alpha B(q))}{\Gamma(1-s)}.
  \tag{5.3}
\]
Moreover, for \(p_\alpha(n)=\sum_{k=1}^{n}a_{n,k}\alpha^k\),
\[
  {}^C D_{0+}^s\bigl(p_\alpha(n)\bigr)
   =\sum_{k=1}^{n}a_{n,k}\,
      \frac{\Gamma(k+1)}{\Gamma(k+1-s)}\,\alpha^{k-s}.
  \tag{5.4}
\]
As \(s\uparrow1\),
\[
  {}^C D_{0+}^s\bigl(P_\alpha(q)\bigr)\longrightarrow
     B(q)P_\alpha(q)=\partial_\alpha P_\alpha(q),
  \qquad
  \lim_{\alpha\downarrow0}\partial_\alpha P_\alpha(q)=B(q).
  \tag{5.5}
\]
Thus the derivative at \(\alpha=0\) recovers the log-product:
\[
  \left.\partial_\alpha P_\alpha(q)\right|_{\alpha=0}
    =-\sum_{n\ge1}\operatorname{Log}(1-q^n)
    =\sum_{n=1}^{\infty}\frac{\sigma_1(n)}{n}q^n,
  \tag{5.6}
\]
and for the eta function,
\[
  \left.\partial_\alpha\eta(\tau)^\alpha\right|_{\alpha=0}
    =L(\tau)=\frac{\pi i\tau}{12}
      -\sum_{n=1}^{\infty}\frac{\sigma_1(n)}{n}e^{2\pi i n\tau}.
  \tag{5.7}
\]
Moreover, \({}^C D_{0+}^s p_\alpha(n)|_{\alpha=0}=0\) for \(0<s<1\), while
taking first \(s\uparrow1\) in (5.4) and then evaluating at \(\alpha=0\)
gives \(a_{n,1}=\sigma_1(n)/n\).

#### Proof
Write \(P_\alpha(q)=e^{\alpha B}\). For (5.2), substitute
\(v=\alpha-u\) and then \(t=Bv\):
\[
  \int_0^\alpha(\alpha-u)^{s-1}e^{uB}\,du
   =e^{\alpha B}\int_0^\alpha v^{s-1}e^{-Bv}\,dv
   =e^{\alpha B}B^{-s}\gamma(s,\alpha B),
\]
and divide by \(\Gamma(s)\). Similarly, for (5.3),
\[
  \int_0^\alpha(\alpha-u)^{-s}B e^{uB}\,du
   =B e^{\alpha B}\int_0^\alpha v^{-s}e^{-Bv}\,dv
   =B^{s}e^{\alpha B}\gamma(1-s,\alpha B),
\]
and divide by \(\Gamma(1-s)\). Formula (5.4) follows by linearity and the
Beta-integral identity
\[
  {}^C D_{0+}^s(\alpha^k)
    =\frac{k}{\Gamma(1-s)}\int_0^\alpha(\alpha-u)^{-s}u^{k-1}\,du
    =\frac{\Gamma(k+1)}{\Gamma(k+1-s)}\alpha^{k-s}.
\]
The limit \(s\uparrow1\) in (5.3) uses
\(\gamma(1-s,\alpha B)/\Gamma(1-s)\to1\) for \(\alpha B>0\). Formula (5.6)
is \(F'(0)=B\), and (5.7) follows from (1.4). ∎

---

## 6. Cusp asymptotics and rigorous coefficient asymptotics

### Theorem 6.1 (exact cusp expansion)

Let \(q=e^{-t}\), \(t>0\). As \(t\to0^+\),
\[
  \eta\!\left(\frac{it}{2\pi}\right)
   =\left(\frac{2\pi}{t}\right)^{1/2}
      e^{-\pi^2/(6t)}
      \bigl(1+O(e^{-4\pi^2/t})\bigr),
  \tag{6.1}
\]
and therefore, for every \(\alpha\in\mathbb C\),
\[
  P_\alpha(e^{-t})
   =\left(\frac{t}{2\pi}\right)^{\alpha/2}
      \exp\!\left(\frac{\alpha\pi^2}{6t}-\frac{\alpha t}{24}\right)
      \bigl(1+O(e^{-4\pi^2/t})\bigr),
  \tag{6.2}
\]
\[
  \eta\!\left(\frac{it}{2\pi}\right)^\alpha
   =\left(\frac{2\pi}{t}\right)^{\alpha/2}
      e^{-\alpha\pi^2/(6t)}
      \bigl(1+O(e^{-4\pi^2/t})\bigr).
  \tag{6.3}
\]

#### Proof
Put \(y=t/(2\pi)\). From (2.5),
\[
  \eta(iy)=y^{-1/2}\eta(i/y).
\]
Since \(1/y=2\pi/t\to\infty\),
\[
  \eta(i/y)=e^{-\pi/(12y)}\prod_{n\ge1}(1-e^{-2\pi n/y})
   =e^{-\pi^2/(6t)}\bigl(1+O(e^{-4\pi^2/t})\bigr).
\]
This gives (6.1). Since \((q;q)_\infty=e^{t/24}\eta(it/(2\pi))\)
and \(P_\alpha=(q;q)_\infty^{-\alpha}\), (6.2) follows; (6.3) follows from
\(\eta^\alpha=q^{\alpha/24}(q;q)_\infty^\alpha\). ∎

### Theorem 6.2 (coefficient asymptotics for \(\alpha>0\))

Let \(\alpha>0\) and \(p_\alpha(n)\) be as in (4.1).

1. Unconditionally, as \(N\to\infty\),
   \[
     \sum_{n=0}^{N}p_\alpha(n)
       \sim
       \frac{(2\pi)^{-\alpha/2}\,(\alpha\pi^2/6)^{(\alpha-1)/4}}
            {2\sqrt{\pi}\,N^{(\alpha+1)/4}}
       \exp\!\left(\pi\sqrt{\frac{2\alpha N}{3}}\right)
       \tag{6.4}
   \]
   \[
       =
       \frac{\alpha^{(\alpha-1)/4}}
            {\pi\,2^{3(\alpha+1)/4}3^{(\alpha-1)/4}}\,
       N^{-(\alpha+1)/4}
       \exp\!\left(\pi\sqrt{\frac{2\alpha N}{3}}\right).
   \]
2. If \(\alpha\ge1\), then
   \[
     p_\alpha(n)\sim
       \frac{\alpha^{(\alpha+1)/4}}
            {2^{\alpha/2+1}6^{(\alpha+1)/4}}\,
       n^{-(\alpha+3)/4}
       \exp\!\left(\pi\sqrt{\frac{2\alpha n}{3}}\right).
       \tag{6.5}
   \]
3. For \(\alpha=1\), (6.5) is the Hardy-Ramanujan formula
   \[
     p(n)\sim\frac{1}{4\sqrt3\,n}
       \exp\!\left(\pi\sqrt{\frac{2n}{3}}\right).
     \tag{6.6}
   \]

#### Proof
We apply Ingham’s Tauberian theorem in the form of Theorem 1.1 of
Bringmann-Jennings-Shaffer-Mahlburg [2] (see Ingham [1]). Their theorem
requires nonnegative coefficients, radius of convergence at least \(1\), a
real asymptotic along \(e^{-t}\), and a uniform bound for complex
\(e^{-z}\) in every sector \(|\operatorname{Im}z|\le\Delta\operatorname{Re}z\),
\(\operatorname{Re}z>0\).

Nonnegativity of \(p_\alpha(n)\) for \(\alpha>0\) is Theorem 4.1(3); the radius
is at least \(1\) because the product converges for \(|q|<1\). From (6.2),
\[
  P_\alpha(e^{-t})\sim \lambda\,t^{\beta}e^{\gamma/t},
  \qquad
  \lambda=(2\pi)^{-\alpha/2},\quad
  \beta=\frac{\alpha}{2},\quad
  \gamma=\frac{\alpha\pi^2}{6}.
  \tag{6.7}
\]

It remains to verify the sector bound. Let \(z=x+iy\) with \(x>0\),
\(|y|\le\Delta x\), and \(z\to0\). Put
\[
  \tau=\frac{iz}{2\pi},\qquad
  w=-\frac1\tau=\frac{2\pi i}{z}.
\]
Then \(\operatorname{Im}\tau=x/(2\pi)>0\) and
\[
  \operatorname{Im}w=\frac{2\pi x}{|z|^2}
    \ge \frac{c_\Delta}{|z|}
\]
for some \(c_\Delta>0\). By (2.5),
\[
  |\eta(\tau)|
   =|-i\tau|^{-1/2}|\eta(w)|.
\]
For \(\operatorname{Im}w\ge1\),
\[
  |\eta(w)|
   =e^{-\pi\operatorname{Im}w/12}
    \prod_{n\ge1}|1-e^{2\pi i n w}|
   \asymp e^{-\pi\operatorname{Im}w/12},
\]
with absolute implied constants. Since \(|-i\tau|=|z|/(2\pi)\) and
\(\operatorname{Im}w=2\pi x/|z|^2\),
\[
  |\eta(\tau)|^{-1}\ll |z|^{1/2}
     \exp\!\left(\frac{\pi^2x}{6|z|^2}\right)
   \le |z|^{1/2}\exp\!\left(\frac{\pi^2}{6|z|}\right).
\]
Now \(P_\alpha(e^{-z})=e^{-\alpha z/24}\eta(\tau)^{-\alpha}\), so
\[
  |P_\alpha(e^{-z})|
   \ll |z|^{\alpha/2}\exp\!\left(\frac{\alpha\pi^2}{6|z|}\right),
  \tag{6.8}
\]
which is exactly the required bound (with no logarithmic factor).

Ingham’s theorem now gives (6.4). For the individual asymptotic (6.5), the
same theorem also requires the \(p_\alpha(n)\) to be weakly increasing. For
\(\alpha\ge1\), write
\[
  P_\alpha(q)=P_1(q)P_{\alpha-1}(q).
\]
The partition numbers \(p(n)\) are weakly increasing (adding a part \(1\)
injects partitions of \(n\) into partitions of \(n+1\)), and the coefficients
of \(P_{\alpha-1}\) are nonnegative. The convolution of a weakly increasing
nonnegative sequence with a nonnegative sequence is weakly increasing: if
\(c_n=\sum_{k=0}^na_{n-k}b_k\), then
\[
  c_n-c_{n-1}
   =\sum_{k=0}^{n-1}(a_{n-k}-a_{n-1-k})b_k+a_0b_n\ge0.
\]
Thus \(p_\alpha(n)\) is weakly increasing for \(\alpha\ge1\), and (6.5)
follows. Substituting \(\alpha=1\) in (6.5) gives (6.6). ∎

**Remark 6.3.** The argument above proves the individual asymptotic (6.5)
only for \(\alpha\ge1\); for \(0<\alpha<1\) the coefficients are not weakly
increasing for small \(n\) (e.g. \(p_{1/10}(3)<p_{1/10}(2)\)), so the
monotone form of Ingham’s theorem does not directly apply. The cumulative
asymptotic (6.4) is unconditional for every \(\alpha>0\). No individual
asymptotic for \(0<\alpha<1\) is claimed here without an additional argument.

---

## 7. Provenance of imported facts and verification

Imported standard facts:
- Euler’s product and Dedekind eta transformation, including the
  Dedekind-Rademacher formula (2.6) and Dedekind sums: standard; see Apostol
  [3] and Rademacher [4].
- Euler pentagonal theorem (4.6): standard; see Andrews [5].
- Ingham’s Tauberian theorem as stated and used in Theorem 6.2: Ingham [1],
  with the precise complex-sector version in Bringmann-Jennings-Shaffer-Mahlburg
  [2, Theorem 1.1].
- Definitions of the Riemann-Liouville integral and Caputo derivative (5.1):
  standard fractional calculus; see Podlubny [6] or Kilbas-Srivastava-Trujillo
  [7]. All formulas used for them are proved directly in Theorem 5.1.
- Hardy-Ramanujan coefficient asymptotic (6.6): [8], recovered here as the
  special case \(\alpha=1\) of (6.5).

Everything new in Theorems 2.1–6.2 is proved above or has a clearly identified
sketch (only the propagation of the branch constant in (2.2) is described via
the standard Dedekind-sum cocycle). `verify.py` checks every explicit
coefficient, transformation law, incomplete-gamma formula, cusp constant, and
asymptotic prefactor symbolically or to high precision; see
`verify_output.txt`, ending in `ALL CHECKS PASSED`.
