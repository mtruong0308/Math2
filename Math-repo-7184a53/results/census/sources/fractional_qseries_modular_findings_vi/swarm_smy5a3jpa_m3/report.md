# A logarithmic cusp obstruction for the partial-theta fractional $q$-integral at order $\alpha=3$

**Member m3, swarm `smy5a3jpa`, direction d1.**

All statements below are unconditional.  The only imported transform is formula (5.2) of volume I `m3`; the class $\mathcal G$ and its leading cusp law (Lemma 4.2) are quoted from swarm `smy57ytle` `m4`.  The remaining lemmas and theorems are proved here.  Deterministic numerical checks are in `verify.py`, and `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 0. Result

For $0<q<1$, let
\[
  \vartheta(x):=\sum_{n=0}^{\infty}q^{n^2}x^n
\]
and let $I_q^\alpha$ be the Al--Salam fractional $q$-integral used in volume I `m3`.  Put
\[
  F_3(q):=I_q^3\vartheta(1).
\]

**Theorem A (second-order cusp asymptotic at $\alpha=3$).**
As $t\to0^+$ with $q=e^{-t}$,
\[
  F_3(e^{-t})
   =\frac14+\frac{t}{2}\log t+O(t).
\tag{A}
\]
In particular,
\[
  \lim_{q\to1^-}I_q^3\vartheta(1)=\frac14.
\tag{B}
\]

**Theorem B (no product/eta evaluation at $\alpha=3$).**
Let $\mathcal G$ be the class of functions which, for $q\in(0,1)$ sufficiently close to $1$, are finite $\mathbb C$-linear combinations of functions of the form
\[
   R(q^{1/M})\prod_{\nu=1}^{r}(q^{a_\nu};q^{b_\nu})_\infty^{m_\nu},
\tag{C}
\]
where $M\ge1$ and $r\ge0$ are integers, $R$ is a rational function with complex coefficients, $a_\nu,b_\nu\in\mathbb Q_{>0}$, and $m_\nu\in\mathbb Z$.  This is the class of archived swarm `smy57ytle` `m4`, containing all finite rational combinations of eta quotients and generalized $q$-Pochhammer products.  Then
\[
   I_q^3\vartheta(1)\notin\mathcal G.
\tag{D}
\]
Equivalently, the partial-theta fractional transform at $\alpha=3$ has no product or eta evaluation of the form (C).

The obstruction is quantitative already at the first nonconstant order: subtracting the limit $\frac14$ from (A) leaves a leading term $\frac12t\log t$, while every nonzero element of $\mathcal G$ left after subtraction has a leading asymptotic $c\,t^\beta e^{-A/t}$ with $A\in\pi^2\mathbb Q$ and $\beta\in\mathbb Q$, which cannot match $t\log t$.

---

## 1. Imported facts and a note on the archived $\alpha>1$ limit

Volume I `m3`, Theorem 5.1, formula (5.2), states that for $0<q<1$ and $\alpha>0$,
\[
  I_q^\alpha\vartheta(x)
   =\frac{x^\alpha}{\Gamma_q(1+\alpha)}
     \sum_{n=0}^{\infty}q^{n^2}\frac{(q;q)_n}{(q^{1+\alpha};q)_n}x^n .
\tag{1.1}
\]
We use (1.1) only at $x=1$ and $\alpha=3$.  The $q$-Gamma function is
\[
  \Gamma_q(z):=(1-q)^{1-z}\frac{(q;q)_\infty}{(q^z;q)_\infty},
\]
and satisfies the elementary recurrence
\[
   \Gamma_q(z+1)=\frac{1-q^z}{1-q}\,\Gamma_q(z),\qquad \Gamma_q(1)=1.
\tag{1.2}
\]

At $\alpha=3$, (1.1) together with (1.2) gives, for every $n\ge0$,
\[
   \frac{(q;q)_n}{\Gamma_q(4)(q^4;q)_n}
   =\frac{\Gamma_q(n+1)}{\Gamma_q(n+4)}
   =\frac{(1-q)^3}
      {(1-q^{n+1})(1-q^{n+2})(1-q^{n+3})}.
\tag{1.3}
\]
Indeed, iterating (1.2) three times gives
$\Gamma_q(n+4)=\Gamma_q(n+1)(1-q)^{-3}\prod_{j=1}^{3}(1-q^{n+j})$.
Thus
\[
   F_3(q)=\sum_{n=0}^{\infty}q^{n^2}
   \frac{(1-q)^3}
   {(1-q^{n+1})(1-q^{n+2})(1-q^{n+3})}.
\tag{1.4}
\]

**Archive caveat.**  Archived swarm `smy57ytle` `m4`, Theorem A(3), stated the limit $1/\Gamma(\alpha-1)$ for every $\alpha>1$.  Evaluating the dominated limit termwise at $\alpha=3$ gives $1/4$, not $1$.  More generally the termwise limit in (1.4) is
\[
   \sum_{n=0}^{\infty}\frac{1}{(n+1)(n+2)(n+3)}
   =\frac1{(\alpha-1)\Gamma(\alpha)}\quad\text{for general }\alpha>1,
   \qquad \frac1{(3-1)\Gamma(3)}=\frac14 .
\tag{1.5}
\]
The value $1/\Gamma(\alpha-1)$ in the archived report happens to agree at $\alpha=2$ (the only integer value checked in its `verify.py`).  This slip does not affect the archived logarithmic theorem at $\alpha=1$, which we do not use here; we record the correction to avoid an apparent conflict with (B).  All assertions below about $\alpha=3$ are proved directly from (1.4), not from the archived $\alpha>1$ limit.

---

## 2. Exact reduction to a power sum plus a controlled $q$-ratio

Write $t=-\log q>0$ and define, for $n\ge0$ and $0<t$ small,
\[
  a_n:=\frac{1}{(n+1)(n+2)(n+3)},
\tag{2.1}
\]
\[
  R_{n,t}:=\frac{(1-e^{-t})^3}
   {(1-e^{-(n+1)t})(1-e^{-(n+2)t})(1-e^{-(n+3)t})}.
\tag{2.2}
\]
Then (1.4) reads
\[
   F_3(e^{-t})=\sum_{n=0}^{\infty}e^{-tn^2}R_{n,t}.
\tag{2.3}
\]
Put
\[
  S(t):=\sum_{n=0}^{\infty}a_ne^{-tn^2},
  \qquad
  D(t):=\sum_{n=0}^{\infty}e^{-tn^2}(R_{n,t}-a_n).
\tag{2.4}
\]
We prove separately that
\[
   S(t)=\frac14+\frac t2\log t+O(t),
\tag{2.5}
\]
and
\[
   D(t)=O(t).
\tag{2.6}
\]
Equations (2.3)--(2.6) will give Theorem A.

---

## 3. The pure power sum $S(t)$

### Lemma 3.1 (summation of $a_n$ and comparison with $n^{-3}$)

For all $n\ge0$,
\[
   a_n=\frac12\left(\frac{1}{(n+1)(n+2)}
                    -\frac{1}{(n+2)(n+3)}\right),
\tag{3.1}
\]
and therefore
\[
   \sum_{n=0}^{\infty}a_n=\frac14.
\tag{3.2}
\]
For $n\ge1$ set $b_n:=a_n-n^{-3}$.  There is an absolute constant $C_0$ such that
\[
   |b_n|\le C_0\,n^{-4}\qquad(n\ge1).
\tag{3.3}
\]

*Proof.*  Formula (3.1) is the partial-fraction identity
\[
   \frac12\left(\frac{1}{(n+1)(n+2)}-\frac{1}{(n+2)(n+3)}\right)
   =\frac{(n+3)-(n+1)}{2(n+1)(n+2)(n+3)}
   =\frac1{(n+1)(n+2)(n+3)} .
\]
Summing (3.1) telescopes to $\frac12\cdot\frac{1}{1\cdot2}=\frac14$.  Finally,
\[
   b_n=n^{-3}\left(\frac1{(1+1/n)(1+2/n)(1+3/n)}-1\right)
      =n^{-3}\left(-\frac6n+O(n^{-2})\right),
\]
which gives (3.3) for an absolute constant. $\square$

### Lemma 3.2 (asymptotic of the cubic sum)

For $t\to0^+$,
\[
   S_3(t):=\sum_{n=1}^{\infty}n^{-3}e^{-tn^2}
   =\zeta(3)+\frac t2\log t+O(t).
\tag{3.4}
\]

*Proof.*  Put $N:=\lfloor t^{-1/2}\rfloor$ and $H_N:=\sum_{n=1}^N n^{-1}$.  For $t$ sufficiently small, $N\ge \frac12t^{-1/2}$ and $tn^2\le1$ for $1\le n\le N$.  Since
\[
   \left|e^{-x}-1+x\right|\le \frac{x^2}{2}\qquad(0\le x\le1),
\]
we obtain
\[
\begin{aligned}
 \sum_{n=1}^{N}n^{-3}(e^{-tn^2}-1)
   &=-t\sum_{n=1}^{N}\frac1n
      +O\!\left(t^2\sum_{n=1}^{N}n\right)  \\
   &=-tH_N+O(t^2N^2)
    =-tH_N+O(t).
\end{aligned}
\]
Because $H_N=\log N+\gamma+O(1/N)$ and
$\log N=-\frac12\log t+O(\sqrt t)$, this gives
\[
   \sum_{n=1}^{N}n^{-3}(e^{-tn^2}-1)
   =\frac t2\log t+O(t).
\tag{3.5}
\]
For the tail, $0\le1-e^{-tn^2}\le1$, so
\[
   0\le\sum_{n>N}n^{-3}(1-e^{-tn^2})
     \le\sum_{n>N}n^{-3}
     \le\int_N^\infty x^{-3}\,dx
     =\frac1{2N^2}=O(t).
\tag{3.6}
\]
Adding (3.5), (3.6), and the missing constant
$\zeta(3)=\sum_{n=1}^N n^{-3}+\sum_{n>N}n^{-3}$ yields (3.4). $\square$

### Proposition 3.3

As $t\to0^+$,
\[
   S(t)=\frac14+\frac t2\log t+O(t).
\tag{3.7}
\]

*Proof.*  By (2.1), (2.4), and $b_n=a_n-n^{-3}$ for $n\ge1$,
\[
   S(t)=a_0+S_3(t)+\sum_{n=1}^{\infty}b_ne^{-tn^2}.
\tag{3.8}
\]
The series $B:=\sum_{n=1}^{\infty}b_n$ converges absolutely by (3.3).  Since
$|e^{-x}-1|\le x$ for $x\ge0$,
\[
   \left|\sum_{n=1}^{\infty}b_n(e^{-tn^2}-1)\right|
   \le t\sum_{n=1}^{\infty}n^2|b_n|=O(t)
\tag{3.9}
\]
by (3.3).  Hence the last term in (3.8) equals
$B+O(t)$.  Using (3.2) and (3.4),
\[
   a_0+B+\zeta(3)
   =a_0+\sum_{n=1}^{\infty}(a_n-n^{-3})+\zeta(3)
   =\sum_{n=0}^{\infty}a_n=\frac14.
\]
Together with (3.4) and (3.9) this proves (3.7). $\square$

---

## 4. The controlled $q$-ratio $D(t)$

### Lemma 4.1 (logarithmic derivative of $h(u)=(1-e^{-u})/u$)

Extend $h$ to $u=0$ by $h(0)=1$, and put $L(u):=\log h(u)$ for $u\ge0$.  Then
\[
   L'(u)=\frac1{e^u-1}-\frac1u\quad(u>0),\qquad L'(0)=-\frac12,
\tag{4.1}
\]
and
\[
   |L'(u)|\le \frac12\qquad(u\ge0).
\tag{4.2}
\]
Consequently,
\[
   |L(u)-L(v)|\le \frac12|u-v|\qquad(u,v\ge0).
\tag{4.3}
\]

*Proof.*  For $u>0$,
$L'(u)=1/(e^u-1)-1/u<0$ because $e^u-1>u$.  Let
$M(u):=1/u-1/(e^u-1)>0$.  As $u\to0^+$, $M(u)\to1/2$; as $u\to\infty$, $M(u)\to0$.  Moreover,
\[
   M'(u)
   =-\frac1{u^2}+\frac{e^u}{(e^u-1)^2}
   =\frac{-1}{u^2(e^u-1)^2}
     \bigl((e^u-1)^2-u^2e^u\bigr)
   =\frac{-4e^u}{u^2(e^u-1)^2}
     \left(\sinh^2\frac u2-\frac{u^2}{4}\right)<0,
\]
since $\sinh v>v$ for $v>0$.  Hence $0<M(u)<1/2$, proving (4.2); (4.3) is its integrated form. $\square$

### Lemma 4.2 (uniform comparison of $R_{n,t}$ with $a_n$)

For all sufficiently small $t>0$,
\[
   \sum_{n=0}^{\infty}e^{-tn^2}|R_{n,t}-a_n|=O(t).
\tag{4.4}
\]

*Proof.*  Let $h(u)=(1-e^{-u})/u$ as above.  From (2.1), (2.2),
\[
\begin{aligned}
 \frac{R_{n,t}}{a_n}
 &=\frac{h(t)^3}
    {h(t(n+1))\,h(t(n+2))\,h(t(n+3))},
\end{aligned}
\tag{4.5}
\]
and therefore, by (4.3),
\[
   \left|\log\frac{R_{n,t}}{a_n}\right|
   \le \sum_{j=1}^{3}\bigl|L(t)-L(t(n+j))\bigr|
   \le \frac t2\sum_{j=1}^{3}(n+j-1)
   =\frac32\,t(n+1).
\tag{4.6}
\]

Restrict first to $0<t\le1$ and $0\le n\le1/t$.  Then
$\frac32t(n+1)\le\frac32(1+t)\le3$.  Writing
$z:=\log(R_{n,t}/a_n)$ and using $|e^z-1|\le e^{|z|}|z|$, we infer
\[
   |R_{n,t}-a_n|
    =a_n\left|\frac{R_{n,t}}{a_n}-1\right|
   \le C_1\,a_n\,t(n+1)
\tag{4.7}
\]
for an absolute constant $C_1$.  Hence
\[
 \sum_{0\le n\le1/t}e^{-tn^2}|R_{n,t}-a_n|
 \le C_1t\sum_{n=0}^{\infty}a_n(n+1)
 =C_1t\sum_{n=0}^{\infty}\frac{1}{(n+2)(n+3)}
 =\frac{C_1}{2}\,t.
\tag{4.8}
\]

Now let $n>1/t$.  Because $t(n+j)>1$ for $j=1,2,3$, we have
$1-e^{-t(n+j)}\ge1-e^{-1}$.  Also $1-e^{-t}\le t$, so
\[
   R_{n,t}\le \frac{t^3}{(1-e^{-1})^3}.
\tag{4.9}
\]
Furthermore $a_n\le n^{-3}<t^3$ because $n>1/t$.  Thus
$|R_{n,t}-a_n|\le C_2t^3$.  Since $tn>1$ implies $tn^2>n$,
\[
 \sum_{n>1/t}e^{-tn^2}|R_{n,t}-a_n|
 \le C_2t^3\sum_{n>1/t}e^{-n}
 \le C_2t^3\frac{e^{-1/t}}{1-e^{-1}}
 =o(t).
\tag{4.10}
\]
Adding (4.8) and (4.10) proves (4.4). $\square$

### Proof of Theorem A

Equations (2.3), (2.4), Proposition 3.3, and Lemma 4.2 give
\[
   F_3(e^{-t})=S(t)+D(t)
   =\frac14+\frac t2\log t+O(t).
\]
This is (A), and letting $t\downarrow0$ gives (B). $\square$

---

## 5. Imported leading cusp law for the class $\mathcal G$

We use the following exact archived result.  Archived swarm `smy57ytle` `m4`, Lemma 4.2, formula (4.3), states:

> If $H\in\mathcal G$ is not identically zero, then there exist
> $A\in\pi^2\mathbb Q$, $\beta\in\mathbb Q$, and $c\in\mathbb C\setminus\{0\}$
> such that
> \[
>    H(e^{-t})=c\,t^{\beta}e^{-A/t}\bigl(1+o(1)\bigr),
>    \qquad t\to0^+ .
> \tag{5.1}
> \]

This is the only structural fact about $\mathcal G$ needed below.  Notice that every constant function belongs to $\mathcal G$ (take $r=0$ and $R$ constant).  Hence, if $G\in\mathcal G$, then $H:=G-\frac14$ also belongs to $\mathcal G$.

---

## 6. Proof of Theorem B

Assume for contradiction that $F_3=G$ on $(0,1)$ near $q=1$ for some $G\in\mathcal G$ of the form (C).  By Theorem A,
\[
   G(e^{-t})=F_3(e^{-t})
    =\frac14+\frac t2\log t+O(t),
   \qquad t\to0^+.
\tag{6.1}
\]
Set
\[
   H:=G-\frac14\in\mathcal G.
\tag{6.2}
\]
Then
\[
   H(e^{-t})=\frac t2\log t+O(t),\qquad t\to0^+,
\tag{6.3}
\]
so $H$ is not identically zero.  Applying (5.1) to $H$, we obtain
\[
   H(e^{-t})=c\,t^\beta e^{-A/t}\bigl(1+o(1)\bigr)
\tag{6.4}
\]
with $c\ne0$, $A\in\pi^2\mathbb Q$, and $\beta\in\mathbb Q$.  Since (6.3) gives $H(e^{-t})\to0$, the right side of (6.4) forces
\[
   A>0,\quad\text{or}\quad A=0\ \text{and}\ \beta>0.
\tag{6.5}
\]
(Indeed, if $A<0$, or if $A=0$ and $\beta\le0$, the right side of (6.4) is unbounded or tends to $c\ne0$.)

On the other hand, dividing (6.3) by $\frac t2\log t$ gives
\[
   \lim_{t\to0^+}\frac{H(e^{-t})}{\frac t2\log t}
   =\lim_{t\to0^+}\frac{\frac t2\log t+O(t)}{\frac t2\log t}
   =1.
\tag{6.6}
\]
Using (6.4),
\[
\frac{H(e^{-t})}{\frac t2\log t}
 =\frac{c}{1/2}\,
   \frac{t^{\beta-1}e^{-A/t}}{\log t}\,\bigl(1+o(1)\bigr).
\tag{6.7}
\]
Now examine the two cases in (6.5).

* If $A>0$, then for every fixed real $\beta$, the factor
  $e^{-A/t}$ dominates every power of $t$, and
  \[
    \frac{t^{\beta-1}e^{-A/t}}{|\log t|}\longrightarrow0,
  \]
  contradicting (6.6).
* If $A=0$ and $\beta>0$, then
  \[
    \left|\frac{t^{\beta-1}}{\log t}\right|
    =\frac{t^{\beta-1}}{|\log t|}
    \longrightarrow
    \begin{cases}
      \infty,&0<\beta<1,\\
      0,&\beta\ge1,
    \end{cases}
  \]
  so its limit is never the finite nonzero number required by (6.6).

Both cases are impossible.  Hence no $G\in\mathcal G$ can satisfy (6.1), and therefore \(F_3\notin\mathcal G\).  This proves Theorem B. $\square$

---

## 7. Scope, limitations, and relation to archived work

* **What is new.**  Theorem A gives the second-order radial cusp asymptotic of the partial-theta fractional transform at $\alpha=3$, including the nonzero logarithmic term $\frac12t\log t$ and the corrected limit $1/4$.  Theorem B applies the archived leading cusp law for $\mathcal G$ to the *residual after subtracting the constant limit*, which upgrades the archived method from an $O(1)$-order logarithm at $\alpha=1$ to a first-order $t\log t$ logarithm at $\alpha=3$.
* **What is imported.**  Formula (1.1) is volume I `m3`, Theorem 5.1, formula (5.2).  The class $\mathcal G$ is defined in archived swarm `smy57ytle` `m4`, formula (0.5), and the leading cusp law (5.1) is that report's Lemma 4.2, formula (4.3).  The remaining arguments are proved here.  Classical ingredients are listed separately in `sources.md`.
* **What is not claimed.**  (i) We treat real $q\in(0,1)$ and the radial limit $q=e^{-t}$, $t\to0^+$; complex $q$ and other approaches are not treated.  (ii) We settle only $\alpha=3$, not every rational $\alpha$, not the fractional $q$-Airy transform, and not the $q\to1^-$ limit of the operators themselves.  (iii) The class $\mathcal G$ consists of finite rational combinations of generalized rational-argument $q$-Pochhammer products, rational functions and eta quotients.  Arbitrary infinite basic-hypergeometric sums, mock theta functions, or non-rational characteristics are not covered.  (iv) The negative statement is an asymptotic obstruction near $q=1$; no assertion is made about possible product formulas at other values of $q$.  (v) No literature-priority claim is made.  (vi) No proof or disproof of Riemann hypothesis or any other open conjecture is involved.
* **Relation to archived open points.**  Volume I `m3`, Remark 5.2, explicitly left product/eta evaluations of the partial-theta transforms open.  Archived `smy57ytle` `m4` settled the case $\alpha=1$ by a logarithmic $O(1)$ obstruction and stated in its Scope/Limitations §5(iv) that for $\alpha\ne1$ the leading cusp term alone does not exclude eta quotients.  The present report settles the next integer case $\alpha=3$ by subtracting the finite limit and using a *higher-order* $t\log t$ obstruction.
* **Correction to the archived $\alpha>1$ limit.**  As noted in §1, the limit (1.5) at $\alpha=3$ is $1/4$, correcting the value $1/\Gamma(2)=1$ that would follow from the displayed formula in `smy57ytle` `m4` Theorem A(3).  The correction is independent of the archived $\alpha=1$ theorem and of Lemma 4.2 used above.

---

## 8. Deterministic verification

`verify.py` uses fixed loops and `mpmath` at fixed precision (no randomness).  It checks:

1. the algebraic decomposition (3.1), the telescoping constant $1/4$, and the comparison bound (3.3) symbolically;
2. the archived transform (1.1) at $\alpha=3$ against the equivalent expression (1.3)--(1.4) numerically for several $q$;
3. the pure-sum formula (3.4) and the $S(t)$ asymptotics (3.7), with uniform residual bounds;
4. the full transform asymptotics (A) for $t=10^{-2},10^{-3},10^{-4},10^{-5}$, including the linear bound on the residual after subtracting $\frac14+\frac12t\log t$;
5. the corrected limit toward $1/4$ at $t=10^{-6}$ (separating it from the archived misstated value $1$).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
