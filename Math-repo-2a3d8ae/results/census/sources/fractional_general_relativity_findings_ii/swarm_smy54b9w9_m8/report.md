# Finite-offset demagnification of the fractional point lens for every low fractional order \(0<s\le 1\)

**Member:** `m8`  
**Swarm direction:** `d1` (GR4, fractional screens and lensing)  
**Status:** one new, self-contained elementary theorem completing the finite-offset magnification question left open in the archived thin-lens report. No priority claim is made.

---

## 0. Result in one paragraph

The archived fractional thin-lens report proved that a fractional point lens demagnifies **sufficiently distant** sources when \(1\le s<2\), amplifies them when \(0<s<1\), and observed numerically that transient below-unity magnifications occur for low orders. It left open an analytic proof of the finite-offset below-unity interval in the low-order regime \(0<s<1\). We prove here that for every \(0<s\le1\), equivalently \(p=3-s\in[2,3)\), the dimensionless source offset

\[
u=\frac{\beta}{\theta_E}=\frac32
\]

gives total unsigned magnification strictly below \(1\), with the explicit uniform bound

\[
\boxed{\ \mu_{\rm tot}\!\left(\frac32;s\right)<\frac{565}{567}<1
\qquad (0<s\le1).\ }
\tag{0.1}
\]

The proof uses only rational root brackets at \(u=3/2\). By continuity in \(u\), the inequality persists on an open interval around \(u=3/2\); by joint continuity on the compact order range it can be taken uniform in \(s\). Combining this theorem with the archived large-offset result for \(1<s<2\) yields a finite-offset below-unity interval for every \(0<s<2\), while the GR endpoint \(s=2\) never demagnifies.

---

## 1. Fractional point-lens formula used as input

We use the reduced thin-lens model and exact point-lens formulas of the archived report `smy3iinmw/m1` and of Part III of the findings volume; those formulas are not re-proved here.

Put

\[
0<s<2,\qquad p:=3-s\in(1,3),\qquad q:=p+1=4-s\in(2,4).
\tag{1.1}
\]

For a positive point source, after scaling image radius by the Einstein radius, a source offset \(u=\beta/\theta_E>0\) has two images:

- a positive-parity image \(y_+(u)>1\), denoted \(y\), solving
  \[
  y-y^{-p}=u;
  \tag{1.2}
  \]
- a negative-parity image at radius \(-x\theta_E\), with \(x=x_-(u)\in(0,1)\) solving
  \[
  x^{-p}-x=u.
  \tag{1.3}
  \]

For every \(u>0\) these roots are unique: \(f_p(y)=y-y^{-p}\) is strictly increasing on \((0,\infty)\), with \(f_p(1)=0\), while \(g_p(x)=x^{-p}-x\) is strictly decreasing on \((0,1)\), with \(g_p(1)=0\).

The unsigned magnifications from the archived exact formulas are

\[
\mu_+=\frac{1}{(1+p\,y^{-q})(1-y^{-q})},
\qquad
|\mu_-|=\frac{1}{(1+p\,x^{-q})(x^{-q}-1)}.
\tag{1.4}
\]

Define

\[
A:=y^{-q}\in(0,1),\qquad B:=x^{-q}>1.
\tag{1.5}
\]

Then (1.4) becomes

\[
\mu_+=\frac{1}{(1+pA)(1-A)},
\qquad
|\mu_-|=\frac{1}{(1+pB)(B-1)},
\tag{1.6}
\]

and the total unsigned magnification is
\(\mu_{\rm tot}:=\mu_++|\mu_-|\).

Multiplying (1.2) by nothing more than the definition of \(A\),
\[
u=y-y^{-p}=y\bigl(1-y^{-(p+1)}\bigr)=y(1-A),
\tag{1.7}
\]
so
\[
A=1-\frac{u}{y}.
\tag{1.8}
\]
Similarly, \(x^{-p}=x\,x^{-(p+1)}=xB\), so (1.3) gives
\[
u=x(B-1),\qquad B=1+\frac{u}{x}.
\tag{1.9}
\]

Equations (1.8)–(1.9) express the magnification variables directly in terms of the image positions.

---

## 2. Rational root brackets at \(u=3/2\)

### Lemma 1 (Bracketing lemma)

Fix \(u=\tfrac32\) and \(p\in[2,3]\). Let \(y>1\) solve (1.2) and \(x\in(0,1)\) solve (1.3). Then

\[
\frac{17}{10}<y<\frac{19}{10},
\qquad
\frac23<x<\frac45.
\tag{2.1}
\]

Consequently, with \(A=1-u/y\) and \(B=1+u/x\),

\[
\frac{2}{17}<A<\frac{4}{19},
\qquad
B>\frac{23}{8}.
\tag{2.2}
\]

#### Proof

For \(y>1\), the function \(p\mapsto y^{-p}\) is strictly decreasing, hence
\(f_p(y)=y-y^{-p}\) is increasing in \(p\). Therefore, on \(p\in[2,3]\),
\(f_2(y)\le f_p(y)\le f_3(y)\).

At \(y=17/10\), using the maximal subtraction at \(p=3\),

\[
f_3\!\left(\frac{17}{10}\right)
=\frac{17}{10}-\left(\frac{10}{17}\right)^3
=\frac{73521}{49130}
<\frac32,
\]
because \(2\cdot73521=147042<147390=3\cdot49130\). Thus
\(f_p(17/10)\le f_3(17/10)<3/2=f_p(y)\). Since \(f_p\) is strictly
increasing, this gives \(y>17/10\).

At \(y=19/10\), using the minimal subtraction at \(p=2\),

\[
f_2\!\left(\frac{19}{10}\right)
=\frac{19}{10}-\frac{100}{361}
>\frac{19}{10}-\frac{2}{5}
=\frac32,
\]
since \(100/361<2/5\) (\(500<722\)). Hence
\(f_p(19/10)\ge f_2(19/10)>3/2=f_p(y)\), so \(y<19/10\).

For \(x\in(0,1)\), the function \(p\mapsto x^{-p}\) is strictly increasing,
so \(g_p(x)=x^{-p}-x\) is increasing in \(p\), and for fixed \(p\),
\(g_p\) is strictly decreasing in \(x\).

At \(x=2/3\),

\[
g_2\!\left(\frac23\right)
=\left(\frac32\right)^2-\frac23
=\frac94-\frac23=\frac{19}{12}>\frac32.
\]
Thus \(g_p(2/3)\ge g_2(2/3)>3/2=g_p(x)\). Since \(g_p\) decreases, the
root lies to the right: \(x>2/3\).

At \(x=4/5\),

\[
g_3\!\left(\frac45\right)
=\left(\frac54\right)^3-\frac45
=\frac{125}{64}-\frac45
=\frac{369}{320}<\frac32
\]
(\(2\cdot369=738<960=3\cdot320\)). Hence
\(g_p(4/5)\le g_3(4/5)<3/2=g_p(x)\), so \(x<4/5\).

Finally, from \(A=1-\frac{3/2}{y}\) and (2.1),
\[
A>1-\frac{3/2}{17/10}=1-\frac{15}{17}=\frac{2}{17},
\qquad
A<1-\frac{3/2}{19/10}=1-\frac{15}{19}=\frac{4}{19}.
\]
From \(B=1+\frac{3/2}{x}\) and \(x<4/5\),
\[
B>1+\frac{3/2}{4/5}=1+\frac{15}{8}=\frac{23}{8}.
\]
This proves (2.2). ∎

---

## 3. Main theorem: uniform below-unity bound

### Theorem 2 (Explicit demagnification witness for \(0<s\le1\))

For every \(p\in[2,3]\) (equivalently \(0\le s=3-p\le1\)), at source offset \(u=3/2\),

\[
\mu_{\rm tot}\!\left(\frac32;p\right)
<\frac{289}{315}+\frac{32}{405}
=\frac{565}{567}
<1.
\tag{3.1}
\]

In particular, for every physical order \(0<s\le1\),

\[
\mu_{\rm tot}\!\left(\frac32;s\right)<1,
\qquad
1-\mu_{\rm tot}\!\left(\frac32;s\right)>\frac{2}{567}>0.
\tag{3.2}
\]

#### Proof

By Lemma 1, \(A\in(2/17,4/19)\) and \(B>23/8\), while \(p\ge2\).

For the positive-parity image, \(1-A>0\) and \(p\ge2\) imply

\[
(1+pA)(1-A)\ge (1+2A)(1-A)=1+A-2A^2=:h(A).
\tag{3.3}
\]

On the interval \(A\in[2/17,4/19]\subset(0,1/4)\), the derivative
\(h'(A)=1-4A\) is strictly positive. Therefore

\[
h(A)>h\!\left(\frac{2}{17}\right)
=\left(1+\frac{4}{17}\right)\left(1-\frac{2}{17}\right)
=\frac{21}{17}\cdot\frac{15}{17}
=\frac{315}{289}.
\tag{3.4}
\]

Using (1.6),

\[
\mu_+<\frac{289}{315}.
\tag{3.5}
\]

For the negative-parity image, \(B>23/8>1\) and \(p\ge2\) give

\[
(1+pB)(B-1)\ge(1+2B)(B-1)=2B^2-B-1=:k(B).
\tag{3.6}
\]

The derivative \(k'(B)=4B-1\) is positive for \(B>1/4\), so

\[
k(B)>k\!\left(\frac{23}{8}\right)
=\left(1+\frac{23}{4}\right)\left(\frac{23}{8}-1\right)
=\frac{27}{4}\cdot\frac{15}{8}
=\frac{405}{32}.
\tag{3.7}
\]

Hence

\[
|\mu_-|<\frac{32}{405}.
\tag{3.8}
\]

Adding (3.5) and (3.8),

\[
\mu_{\rm tot}=\mu_++|\mu_-|
<\frac{289}{315}+\frac{32}{405}
=\frac{2601+224}{2835}
=\frac{2825}{2835}
=\frac{565}{567}.
\tag{3.9}
\]

Since \(565<567\), this proves (3.1)–(3.2). ∎

---

## 4. Finite-offset interval and completion of all orders \(0<s<2\)

### Corollary 3 (Finite-offset interval for \(0<s\le1\))

For every \(p\in[2,3]\), there exists \(\varepsilon>0\) such that

\[
\mu_{\rm tot}(u;p)<1
\qquad\text{whenever}\qquad
\left|u-\frac32\right|<\varepsilon.
\tag{4.1}
\]

Moreover, \(\varepsilon\) may be chosen independent of \(p\in[2,3]\).

#### Proof

The implicit derivatives of (1.2)–(1.3) with respect to \(u\) are

\[
\frac{dy}{du}=\frac{1}{1+p\,y^{-p-1}}>0,
\qquad
\frac{dx}{du}=-\frac{1}{p\,x^{-p-1}+1}<0,
\tag{4.2}
\]

so \(y(u,p)\) and \(x(u,p)\), and hence by (1.8)–(1.9) the magnifications in (1.6), are continuous functions of \((u,p)\) on \((0,\infty)\times[2,3]\). Theorem 2 gives a strict inequality with margin \(2/567\) on the compact segment
\(\{u=3/2\}\times[2,3]\). Continuity therefore supplies a neighborhood
\(\{|u-3/2|<\varepsilon\}\) on which the inequality persists uniformly in \(p\). ∎

### Corollary 4 (All fractional orders \(0<s<2\))

For every \(0<s<2\), there is a finite positive source-offset interval on which the fractional point lens has total unsigned magnification strictly below unity.

#### Proof

- For \(0<s\le1\), this is Corollary 3 (with \(p=3-s\in[2,3)\)).
- For \(1<s<2\), equivalently \(p\in(1,2)\), the archived Proposition 5 of `smy3iinmw/m1` shows that the leading correction to \(\mu_{\rm tot}-1\) at large \(u\) is \(-(p-1)u^{-q}<0\); hence \(\mu_{\rm tot}(u;s)<1\) for all sufficiently large finite \(u\). This is the previously settled high-order regime and is cited, not re-proved.
- At \(s=1\), both statements apply (Theorem 2 gives the explicit finite witness \(u=3/2\)).

At the GR endpoint \(s=2\) (\(p=1\)), \(\mu_{\rm tot}>1\) for all \(u>0\) by the archived result, so the strict demagnification range cannot extend to \(s=2\). ∎

---

## 5. What is new and what is not

- **Input, not claimed new:** the exact fractional point-lens roots and magnification formulas (1.2)–(1.4), and the far-source asymptotic threshold for \(1\le s<2\), all come from the archived report `smy3iinmw/m1` and Part III of the findings volume.
- **New in this report:**
  1. the rational bracketing lemma at \(u=3/2\) for all \(p\in[2,3]\);
  2. the explicit uniform bound \(\mu_{\rm tot}(3/2)<565/567<1\) for every \(0<s\le1\);
  3. existence of a finite-offset below-unity interval in the previously open low-order regime \(0<s<1\), with the order-\(s=1\) endpoint included in the same elementary proof.
- The historical large-\(u\) behavior for \(s<1\) remains amplification; the theorem locates a transient finite-offset demagnification window that coexists with the positive far-source asymptotic.

---

## 6. Deterministic verification

`verify.py` performs:

1. exact rational checks of all bracketing comparisons in Lemma 1 and of the rational bound in Theorem 2;
2. symbolic verification of the identities \(A=1-u/y\), \(B=1+u/x\), and the algebra reducing \(289/315+32/405\) to \(565/567\);
3. high-precision (`mpmath`) root solves on a deterministic grid of \(p\in[2,3]\) at \(u=3/2\), confirming \(\mu_{\rm tot}<565/567<1\);
4. high-precision checks of the individual numerator/denominator bounds \(\mu_+<289/315\), \(|\mu_-|<32/405\);
5. a deterministic finite-difference check of continuity in \(u\) at \(u=3/2\).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
