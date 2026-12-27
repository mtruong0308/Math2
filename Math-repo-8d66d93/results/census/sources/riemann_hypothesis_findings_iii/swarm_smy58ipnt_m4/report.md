# Fractional Riesz means of the Liouville function: a fixed Mellin pole at \(s=\tfrac12\), an exact RH criterion, and an unconditional lower bound

**Author:** member `m4` of swarm `smy58ipnt`  
**Status:** self-contained theorem. RH is never proved or assumed unconditionally; it is used only as an explicitly labelled hypothesis or as a consequence of an explicitly labelled asymptotic. No literature-priority claim is made.

---

## 1. Scope and summary

Let \(\lambda(n)\) be the Liouville function:
\[
\lambda(1)=1,\qquad \lambda(n)=(-1)^{\Omega(n)}\quad(n\ge2),
\]
where \(\Omega(n)\) is the number of prime factors of \(n\) counted with multiplicity, and put
\[
L(x):=\sum_{n\le x}\lambda(n).
\]
For a real order \(\alpha>0\) define the fractional Riesz mean
\[
R_\alpha(x):=\sum_{n\le x}\lambda(n)\Bigl(1-\frac{n}{x}\Bigr)^\alpha ,
\qquad x\ge1,
\tag{1.1}
\]
with the convention \(0^\alpha=0\) (so the summand \(n=x\), when present, contributes \(0\)).

Part VI of the project volume (`results/riemann_hypothesis_findings.tex`, archived in `.ultramath/smy3fiw8o/m8`) studied the fractional Riesz means of \(\psi\), \(M(x)=\sum_{n\le x}\mu(n)\), and the prime-counting function \(\Pi\), and explicitly listed Möbius, Liouville, and other arithmetic functions as a remaining direction. The Dirichlet series of \(\lambda\) is
\[
\sum_{n\ge1}\frac{\lambda(n)}{n^s}=\frac{\zeta(2s)}{\zeta(s)}\qquad(\Re s>1),
\tag{1.2}
\]
so its Riesz mean has a *fixed* pole at \(s=\tfrac12\), coming from the pole of \(\zeta(2s)\); this is a structural feature absent from the Möbius case \(1/\zeta(s)\). The present report proves one narrow, complete result exploiting and controlling that pole.

**Main Theorem.** Let \(\alpha>0\) be fixed and let \(R_\alpha\) be defined by (1.1).

1. **(Mellin representation and the fixed pole.)** For \(\Re s>1\),
   \[
   \int_1^\infty R_\alpha(x)\,x^{-s-1}\,dx
   =B(s,\alpha+1)\,\frac{\zeta(2s)}{\zeta(s)} ,
   \tag{1.3}
   \]
   where \(B(s,\alpha+1)=\Gamma(s)\Gamma(\alpha+1)/\Gamma(s+\alpha+1)\). The right-hand side continues meromorphically to \(\mathbb C\); it has a simple pole at \(s=\tfrac12\) with the nonzero residue
   \[
   A_\alpha:=\frac{B(\tfrac12,\alpha+1)}{2\,\zeta(\tfrac12)}
   =\frac{1}{2\,\zeta(\tfrac12)}\int_0^1 t^{-1/2}(1-t)^\alpha\,dt
   \ \ne\ 0,
   \tag{1.4}
   \]
   and a simple pole at \(s=0\) with residue \(1\).

2. **(Unconditional lower bound and zero-free strips.)** There is no real \(\theta<\tfrac12\) for which \(R_\alpha(x)=O(x^\theta)\). Equivalently, for every \(\delta>0\),
   \[
   \limsup_{x\to\infty}\frac{|R_\alpha(x)|}{x^{1/2-\delta}}=+\infty .
   \tag{1.5}
   \]
   If \(R_\alpha(x)=O(x^\theta)\) for some \(\tfrac12\le\theta<1\), then every nontrivial zero \(\rho\) of \(\zeta\) satisfies
   \[
   1-\theta\le\Re\rho\le\theta .
   \tag{1.6}
   \]
   In particular, for every fixed \(\alpha>0\),
   \[
   R_\alpha(x)=O(x^{1/2})\quad\Longrightarrow\quad\mathrm{RH}.
   \tag{1.7}
   \]

3. **(Exact RH criterion and sharp exponent.)** Assume RH. Then for every \(\varepsilon>0\),
   \[
   R_\alpha(x)=O_{\alpha,\varepsilon}\!\bigl(x^{1/2+\varepsilon}\bigr),
   \tag{1.8}
   \]
   with the explicit dependence on the archived Möbius bound stated in (3.5) below. Consequently, for every fixed \(\alpha>0\),
   \[
   \boxed{\ \mathrm{RH}\quad\Longleftrightarrow\quad
   \Bigl(\forall\,\varepsilon>0:\ R_\alpha(x)=O_{\alpha,\varepsilon}
   \bigl(x^{1/2+\varepsilon}\bigr)\Bigr).\ }
   \tag{1.9}
   \]

In particular, under RH the power-bound abscissa
\(\inf\{\theta: R_\alpha(x)=O(x^\theta)\}\) equals \(\tfrac12\) for every fixed \(\alpha>0\)
(by (1.5) and (1.8)), although the endpoint \(O(x^{1/2})\) itself is not asserted.

For example, at \(\alpha=1\),
\[
A_1=\frac{B(\tfrac12,2)}{2\zeta(\tfrac12)}
=\frac{2}{3\,\zeta(\tfrac12)}\approx-0.4565101574,
\]
and at \(\alpha=\tfrac12\),
\[
A_{1/2}=\frac{B(\tfrac12,\tfrac32)}{2\zeta(\tfrac12)}
=\frac{\pi}{4\,\zeta(\tfrac12)} .
\]

The statement (1.5) is unconditional and is specific to the fixed pole of \(\zeta(2s)/\zeta(s)\) at \(s=\tfrac12\). The equivalence (1.9) is the Liouville analogue of the accepted Mertens criterion of Part VI (Theorem 7.1 there), with the additional pole producing the unconditional lower bound. Whether RH alone implies the endpoint bound \(R_\alpha(x)=O(x^{1/2})\) (without \(\varepsilon\)) is not decided here, exactly as for the Mertens endpoint in Part VI.

---

## 2. Elementary identities and the Mellin transform

### 2.1 The Dirichlet series and the square-divisor decomposition

**Lemma 2.1.** For \(\Re s>1\),
\[
\sum_{n\ge1}\frac{\lambda(n)}{n^s}=\frac{\zeta(2s)}{\zeta(s)}.
\tag{2.1}
\]
Moreover, for every \(n\ge1\),
\[
\lambda(n)=\sum_{d^2\mid n}\mu\left(\frac{n}{d^2}\right).
\tag{2.2}
\]

*Proof.* By the Euler product, for \(\Re s>1\),
\[
\frac{\zeta(2s)}{\zeta(s)}
=\prod_p\frac{1-p^{-s}}{1-p^{-2s}}
=\prod_p\frac{1}{1+p^{-s}}
=\prod_p\bigl(1-p^{-s}+p^{-2s}-p^{-3s}+\cdots\bigr)
=\sum_{n\ge1}\frac{\lambda(n)}{n^s},
\]
since the exponent of \(p\) in \(n\) determines the sign \((-1)^{\Omega(n)}\). Comparing Dirichlet coefficients in
\[
\frac{\zeta(2s)}{\zeta(s)}
=\Bigl(\sum_{d\ge1}\frac{\mu(d)}{d^{2s}}\Bigr)\Bigl(\sum_{m\ge1}\frac{1}{m^s}\Bigr)
\]
gives (2.2): the coefficient of \(n^{-s}\) is \(\sum_{d^2m=n}\mu(d)=\sum_{d^2\mid n}\mu(n/d^2)\). \(\square\)

### 2.2 The Mellin identity

**Lemma 2.2.** For every \(\alpha>0\) and \(\Re s>1\), the identity (1.3) holds, with absolute convergence of the integral on \(\Re s>1\).

*Proof.* Inserting (1.1) and using \(|(1-n/x)^\alpha|\le1\) for \(x\ge n\),
\[
\int_1^\infty\sum_{n\le x}|\lambda(n)|\Bigl(1-\frac{n}{x}\Bigr)^\alpha
 x^{-\sigma-1}\,dx
\le\sum_{n\ge1}\int_n^\infty\Bigl(1-\frac{n}{x}\Bigr)^\alpha
 x^{-\sigma-1}\,dx
\]
for \(\sigma=\Re s>1\). With \(u=n/x\), the inner integral equals
\[
n^{-\sigma}\int_0^1 u^{\sigma-1}(1-u)^\alpha\,du
=n^{-\sigma}B(\sigma,\alpha+1).
\]
Since \(|\lambda(n)|=1\) and \(\sum_{n\ge1}n^{-\sigma}=\zeta(\sigma)<\infty\) for \(\sigma>1\), Fubini's theorem gives
\[
\int_1^\infty R_\alpha(x)x^{-s-1}\,dx
=B(s,\alpha+1)\sum_{n\ge1}\frac{\lambda(n)}{n^s}
=B(s,\alpha+1)\frac{\zeta(2s)}{\zeta(s)} .
\]
\(\square\)

### 2.3 Poles of the meromorphic continuation

We record the two residues relevant below. The function
\[
F(s):=\frac{\zeta(2s)}{\zeta(s)}
\tag{2.3}
\]
is meromorphic on \(\mathbb C\), since \(\zeta\) is meromorphic, \(1/\zeta\) is meromorphic, and the zeros of \(\zeta\) are isolated. Also \(B(s,\alpha+1)\) is meromorphic, with simple poles at \(s=0,-1,-2,\dots\) unless cancelled by the denominator.

At \(s=\tfrac12\), \(\zeta(2s)=1/(2(s-\tfrac12))+O(1)\) and \(\zeta(s)\) is analytic and nonzero there, so
\[
\operatorname*{Res}_{s=1/2}\Bigl(B(s,\alpha+1)\frac{\zeta(2s)}{\zeta(s)}\Bigr)
=\frac{B(\tfrac12,\alpha+1)}{2\,\zeta(\tfrac12)} .
\tag{2.4}
\]
The value \(\zeta(\tfrac12)\) is finite and nonzero. Indeed, for \(\Re s>0\),
\[
\eta(s):=(1-2^{1-s})\zeta(s)=\sum_{n=1}^{\infty}(-1)^{n-1}n^{-s}
\]
is an alternating series at \(s=\tfrac12\), with decreasing positive terms tending to \(0\); hence \(0<\eta(\tfrac12)<1\), while \(1-2^{1/2}\ne0\). Thus \(\zeta(\tfrac12)=\eta(\tfrac12)/(1-\sqrt2)\) is finite and nonzero (and negative). Since \(B(\tfrac12,\alpha+1)=\int_0^1t^{-1/2}(1-t)^\alpha\,dt>0\), the residue (1.4) is nonzero.

At \(s=0\), \(\zeta(0)=-\tfrac12\), so \(F(0)=\zeta(0)/\zeta(0)=1\); \(B(s,\alpha+1)\sim1/s\) as \(s\to0\), hence the product has residue \(1\). At \(s=1\), \(1/\zeta(s)\) has a simple zero and \(\zeta(2s)\) is finite, so there is no pole; this is why \(R_\alpha\) has no term of order \(x\) beyond the decay of \(L(x)\).

---

## 3. Proof of the Main Theorem

### 3.1 Mellin convergence and the obstruction from the fixed pole

**Lemma 3.1.** Suppose \(R_\alpha(x)=O(x^\theta)\) for some real \(\theta<1\). Then the Mellin transform
\[
M_\alpha(s):=\int_1^\infty R_\alpha(x)x^{-s-1}\,dx
\]
converges absolutely and defines a holomorphic function on \(\Re s>\theta\), which coincides there with the meromorphic continuation of
\[
B(s,\alpha+1)\frac{\zeta(2s)}{\zeta(s)} .
\tag{3.1}
\]
Consequently, the meromorphic continuation of (3.1) has no pole in the half-plane \(\Re s>\theta\).

*Proof.* If \(|R_\alpha(x)|\le Cx^\theta\) for \(x\ge1\), then for \(\sigma=\Re s>\theta\),
\[
\int_1^\infty |R_\alpha(x)|x^{-\sigma-1}\,dx
\le C\int_1^\infty x^{\theta-\sigma-1}\,dx
=\frac{C}{\sigma-\theta}<\infty .
\]
Holomorphy in \(s\) follows by dominated convergence on compact subsets of \(\{\Re s>\theta\}\). The identity with (3.1) holds on \(\Re s>1\) by Lemma 2.2 and extends by analytic continuation to the connected half-plane \(\Re s>\theta\). \(\square\)

### 3.2 Unconditional lower bound (1.5)

Suppose, for contradiction, that \(R_\alpha(x)=O(x^\theta)\) for some \(\theta<\tfrac12\). By Lemma 3.1, (3.1) has no pole in \(\Re s>\theta\). But \(s=\tfrac12\) lies in this half-plane and is a pole with nonzero residue (2.4), contradiction. Thus no \(\theta<\tfrac12\) works, and therefore
\[
\forall\,\delta>0:\qquad
\limsup_{x\to\infty}\frac{|R_\alpha(x)|}{x^{1/2-\delta}}=+\infty .
\tag{3.2}
\]
Indeed, if the limsup were finite, then \(|R_\alpha(x)|\le C x^{1/2-\delta}\) for all sufficiently large \(x\), and adjusting the constant on the compact interval \([1,X_0]\) would give \(R_\alpha(x)=O(x^{1/2-\delta})\), contradiction. This proves (1.5) and the first assertion of part 2.

### 3.3 Zero-free strips from power bounds

Now suppose \(R_\alpha(x)=O(x^\theta)\) with \(\tfrac12\le\theta<1\). Let \(\rho\) be a nontrivial zero of \(\zeta\) with \(\Re\rho>\theta\). Then \(\Re\rho>\tfrac12\), so \(\Re(2\rho)>1\). By the Euler product \(\zeta(w)=\prod_p(1-p^{-w})^{-1}\) for \(\Re w>1\), we have \(\zeta(2\rho)\ne0\). Also \(B(\rho,\alpha+1)\) is finite and nonzero because \(\Re(\rho+\alpha+1)>\tfrac12+\alpha>0\) and \(\Gamma\) has neither zeros nor poles there; and \(1/\zeta(s)\) has a pole at \(s=\rho\). Hence the right side of (3.1) has a pole at \(s=\rho\) with \(\Re\rho>\theta\), contradicting Lemma 3.1. Thus \(\Re\rho\le\theta\) for every nontrivial zero \(\rho\). By the functional-equation symmetry \(\rho\mapsto1-\rho\) (already used in Part VI), \(1-\Re\rho\le\theta\), so \(1-\theta\le\Re\rho\le\theta\). This proves (1.6).

Taking \(\theta=\tfrac12\) in (1.6) gives \(\Re\rho=\tfrac12\) for every nontrivial zero, i.e. RH. This proves (1.7). More generally, if \(R_\alpha(x)=O_{\alpha,\varepsilon}(x^{1/2+\varepsilon})\) for every \(\varepsilon>0\), then for any zero \(\rho\) with \(\Re\rho>\tfrac12\) one chooses \(0<\varepsilon<\Re\rho-\tfrac12\) and obtains a contradiction from (1.6); hence RH.

### 3.4 The upper bound under RH and the exact criterion

Assume RH. We use the accepted archived bound for the Möbius fractional Riesz mean
\[
T_\alpha(y):=\sum_{m\le y}\mu(m)\Bigl(1-\frac{m}{y}\Bigr)^\alpha ,
\]
namely Part VI, Theorem 7.1(2): for every fixed \(\alpha>0\) and every \(\varepsilon>0\),
\[
T_\alpha(y)=O_{\alpha,\varepsilon}\bigl(y^{1/2+\varepsilon}\bigr)
\qquad(y\to\infty).
\tag{3.3}
\]
By (2.2), for every \(x\ge1\),
\[
\begin{aligned}
R_\alpha(x)
&=\sum_{n\le x}\ \sum_{d^2\mid n}\mu\!\left(\frac{n}{d^2}\right)
   \Bigl(1-\frac{n}{x}\Bigr)^\alpha \\
&=\sum_{d\le\sqrt x}\ \sum_{m\le x/d^2}
   \mu(m)\Bigl(1-\frac{m\,d^2}{x}\Bigr)^\alpha \\
&=\sum_{d\le\sqrt x}T_\alpha\!\left(\frac{x}{d^2}\right).
\end{aligned}
\tag{3.4}
\]
This is a finite identity. Insert (3.3): there is \(C_{\alpha,\varepsilon}<\infty\) such that
\[
|R_\alpha(x)|
\le C_{\alpha,\varepsilon}x^{1/2+\varepsilon}
   \sum_{d\le\sqrt x}d^{-1-2\varepsilon}
\le C_{\alpha,\varepsilon}\,\zeta(1+2\varepsilon)\,
   x^{1/2+\varepsilon}.
\tag{3.5}
\]
This proves (1.8) and, together with the converse proved in Section 3.3, the equivalence (1.9).

**Remark 3.2 (Direct constant from a Littlewood bound).** If one prefers to start from the classical bound \(M(t)=O_\varepsilon(t^{1/2+\varepsilon})\) under RH (the input used in Part VI), one gets \(L(x)=\sum_{d\le\sqrt x}M(x/d^2)=O_\varepsilon(x^{1/2+\varepsilon})\), and summation by parts gives
\[
R_\alpha(x)=\frac{\alpha}{x}\int_1^x\Bigl(1-\frac{t}{x}\Bigr)^{\alpha-1}L(t)\,dt,
\]
hence
\[
|R_\alpha(x)|\le C_\varepsilon\,\alpha B(\alpha,\tfrac32+\varepsilon)\,
x^{1/2+\varepsilon}
=C_\varepsilon\,
\frac{\Gamma(\alpha+1)\Gamma(\tfrac32+\varepsilon)}
     {\Gamma(\alpha+\tfrac32+\varepsilon)}
\,x^{1/2+\varepsilon}.
\tag{3.6}
\]
The two routes give the same conclusion; (3.5) uses only the accepted archived Möbius theorem.

---

## 4. Relation to the archived results and what is new

The following inputs are classical or previously archived and are not re-proved as new results:

* the Dirichlet series \(\sum\lambda(n)n^{-s}=\zeta(2s)/\zeta(s)\) and the functional equation of \(\zeta\);
* the Euler product for \(\Re s>1\) and the fact that \(\zeta(\tfrac12)\ne0\) (given a short proof in Section 2.3);
* the classical Mellin–Perron formalism in the form already used in Part VI, Lemma 5.1;
* the archived Möbius fractional Riesz mean theorem (Part VI, Theorem 7.1(2)), quoted as (3.3).

The new material of this report is:

1. the Liouville fractional-Riesz Mellin identity (1.3) and the identification of the fixed pole at \(s=\tfrac12\) with explicit nonzero residue (1.4);
2. the unconditional lower bound (1.5) showing that no power exponent below \(1/2\) is possible;
3. the zero-free strip implication (1.6) for \(R_\alpha\);
4. the exact RH criterion (1.9) for \(R_\alpha\), using the square-divisor decomposition (2.2) and the archived Möbius bound, with the explicit relation (3.5).

---

## 5. Limitations and what is not claimed

* **No proof of RH.** The statements containing RH are conditional implications or equivalences; the positivity/asymptotic on the right-hand side of (1.9) is not verified for the actual zeta function.
* **The endpoint \(O(x^{1/2})\).** Whether RH implies \(R_\alpha(x)=O(x^{1/2})\) without an \(\varepsilon\) is left open, as is the analogous Mertens endpoint in Part VI. The fixed pole at \(s=\tfrac12\) forces any valid power bound to have exponent at least \(1/2\), but it does not decide the endpoint.
* **No mean-square theorem.** For \(1/\zeta(s)\)-type Mellin symbols, residues at zeros involve \(1/\zeta'(\rho)\), and multiplicities may produce logarithmic factors; no mean-square law or uniform endpoint constant is claimed here.
* **No claim of optimal constants.** The constant in (3.5) inherits the unspecified constants of the archived Möbius theorem; the residue (1.4) and the Beta factor in (3.6) are explicit.
* **No literature-priority claim.** The arguments use classical Mellin transformation, Euler products and the accepted project theorem for \(T_\alpha\).

---

## 6. Deterministic verification

The file `verify.py` (saved output `verify_output.txt`, ending with `ALL CHECKS PASSED`) checks deterministically, without using any numerical result as a proof:

1. the Liouville values from a sieve and the identity \(\lambda(n)=\sum_{d^2\mid n}\mu(n/d^2)\) for \(n\le200\);
2. the finite identity \(R_\alpha(x)=\sum_{d\le\sqrt x}T_\alpha(x/d^2)\) for several real \(x\) and \(\alpha\);
3. the Mellin integral identity for individual summands \(\int_n^\infty(1-n/x)^\alpha x^{-s-1}dx=n^{-s}B(s,\alpha+1)\) on sample parameters;
4. the pole residue \(B(\tfrac12,\alpha+1)/(2\zeta(\tfrac12))\) by a high-precision limit at \(s\downarrow\tfrac12\), including the exact values \(B(\tfrac12,2)=4/3\) and \(B(\tfrac12,\tfrac32)=\pi/2\);
5. the Beta integral \(\alpha B(\alpha,\tfrac32+\varepsilon)\) appearing in the alternative constant (3.6), on a grid;
6. a finite-sum sanity table for \(R_\alpha(x)/x^{1/2-\delta}\) illustrating the unconditional lower-bound direction (only corroborative).
