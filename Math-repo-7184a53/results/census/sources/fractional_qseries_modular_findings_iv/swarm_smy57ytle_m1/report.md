# Rigidity and exact backward-orbit values for the fractional-calculus ${}_1\phi_1$ kernel

**Member:** `m1` (swarm `smy57ytle`, direction `d2`).  
**Setting:** \(0<q<1\) is real throughout, and all \(q\)-Pochhammer symbols use this fixed base \(q\).  
**Relation to the archived work:** the starting kernel \(E_a\), its recurrence, its Kummer evaluation at \(z=a/q\), and the fractional transforms of \(f_\beta(x)=(xq^\beta;q)_\infty\) are archived in swarm `smy4v4gqj`, member `m3` (Volume I, Part III). The present note proves a new rigidity classification for entire same-base \(q\)-Pochhammer products and a new exact evaluation along every point of the backward \(q\)-orbit of the Kummer point.

---

## 0. Main results

Put
\[
\mathcal A_q:=\mathbb C\setminus\{q^{-k}:k\in\mathbb N_0\}.
\]
For \(a\in\mathcal A_q\) define the entire function
\[
E_a(z):=\sum_{n=0}^{\infty}\frac{(-1)^n q^{n(n-1)/2}}{(a;q)_n}\,z^n ,
\qquad (a;q)_n=\prod_{j=0}^{n-1}(1-aq^j).
\tag{0.1}
\]
This is the normalized basic hypergeometric series \(E_a(z)={}_1\phi_1(q;a;q,z)\) with the numerator parameter cancelled against \((q;q)_n\).

The two new results are:

1. **Full rigidity for same-base \(q\)-Pochhammer product collapse.**  
   Let \(a\in\mathcal A_q\). Then \(E_a(z)\) is a finite product of same-base \(q\)-Pochhammers
   \[
   C\prod_{\ell=1}^{r}(\beta_\ell z;q)_{n_\ell},
   \qquad
   \beta_\ell\in\mathbb C,\quad n_\ell\in\mathbb N_0\cup\{\infty\},
   \tag{0.2}
   \]
   if and only if \(a=q\). In that case necessarily \(C=1\) and
   \[
   E_q(z)=(z;q)_\infty .
   \tag{0.3}
   \]
   Equivalently, \(E_a(z)\) is an entire finite quotient of same-base infinite \(q\)-Pochhammers if and only if \(a=q\), with the same formula (0.3). For every \(a\neq q\), \(E_a\) is neither a polynomial nor an entire finite \(q\)-Pochhammer quotient.

2. **Every backward iterate of the Kummer point is explicitly evaluable.**  
   Let \(a\in\mathcal A_q\), put \(A:=a/q\), and let \(k\in\mathbb N_0\). Then
   \[
   E_a\!\left(a q^{-k-1}\right)=(1-A)\,Q_k(A),
   \tag{0.4}
   \]
   where \(Q_0(A)=1\), and
   \[
   Q_k(A)=1-A\left(q^{-k}-1\right)Q_{k-1}(A)\quad(k\ge1).
   \tag{0.5}
   \]
   Equivalently, \(Q_k\) is the explicit finite \(q\)-Pochhammer polynomial
   \[
   Q_k(A)=\sum_{j=0}^{k}(-A)^j\,q^{-jk+j(j-1)/2}\,(q^{k-j+1};q)_j .
   \tag{0.6}
   \]
   The case \(k=0\) is the archived Kummer evaluation
   \(E_a(a/q)=1-a/q=(a/q;q)_\infty/(a;q)_\infty\); all \(k\ge1\) are new finite evaluations.

The fractional-calculus consequences are recorded in §4. For every positive order \(\alpha>0\), the entire \({}_1\phi_1\) factor has parameter \(a=q^{1+\alpha}\neq q\), so by Result 1 it has no uniform same-base \(q\)-Pochhammer-product collapse; the collapse occurs only at the distinguished backward orbit of point evaluations (0.4). The boundary \(\alpha=0\) is exactly the exceptional product case \(E_q(z)=(z;q)_\infty\).

---

## 1. Convergence, recurrence, and Kummer point

### 1.1 Entirety

Because \(a\in\mathcal A_q\), every \((a;q)_n\neq0\) and
\[
(a;q)_n\longrightarrow(a;q)_\infty\neq0 .
\]
Since \(q^{n(n-1)/2}\) decays faster than any exponential, the power series (0.1) has radius of convergence \(\infty\). Also every coefficient of \(E_a\) is nonzero:
\[
c_n:=\frac{(-1)^n q^{n(n-1)/2}}{(a;q)_n}\neq0\qquad(n\ge0).
\tag{1.1}
\]
In particular, \(E_a\) is never a polynomial.

### 1.2 First-order recurrence

The coefficients satisfy
\[
(1-aq^n)c_{n+1}=-q^n c_n\qquad(n\ge0).
\tag{1.2}
\]
Multiplying (1.2) by \(z^{n+1}\) and summing over \(n\ge0\) gives
\[
E_a(z)-1-\frac aq\bigl(E_a(qz)-1\bigr)=-zE_a(qz),
\]
and hence
\[
\boxed{\,E_a(z)+\left(z-\frac aq\right)E_a(qz)=1-\frac aq\,}
\qquad(z\in\mathbb C).
\tag{1.3}
\]
At \(z=a/q\), the second term vanishes and therefore
\[
E_a(a/q)=1-\frac aq .
\tag{1.4}
\]
Moreover,
\[
(a/q;q)_\infty=(1-a/q)(a;q)_\infty,
\]
so
\[
E_a(a/q)=\frac{(a/q;q)_\infty}{(a;q)_\infty}.
\tag{1.5}
\]
This is the archived Kummer collapse, rewritten as a quotient of same-base infinite \(q\)-Pochhammers.

For \(a=q\), equation (1.3) becomes
\[
E_q(z)=(1-z)E_q(qz).
\tag{1.6}
\]
Iterating (1.6) \(N\) times yields
\[
E_q(z)=(z;q)_N\,E_q(q^Nz),
\qquad (z;q)_N=\prod_{j=0}^{N-1}(1-zq^j).
\tag{1.7}
\]
On every compact subset of \(\mathbb C\), \((z;q)_N\to(z;q)_\infty\) uniformly and \(E_q(q^Nz)\to E_q(0)=1\), so
\[
E_q(z)=(z;q)_\infty .
\tag{1.8}
\]
This proves the special case (0.3) without invoking any basic-hypergeometric summation theorem.

---

## 2. Entire same-base \(q\)-Pochhammer quotients: canonical form

We use \(n=\infty\) in the notation
\[
(\beta z;q)_\infty:=\prod_{j=0}^{\infty}(1-\beta zq^j),
\qquad
(\beta z;q)_n:=\prod_{j=0}^{n-1}(1-\beta zq^j).
\tag{2.1}
\]

### Lemma 2.1 (canonical form)

Let \(r\ge1\), \(b_j\in\mathbb C^\times\), \(m_j\in\mathbb Z\), and
\[
F(z)=\prod_{j=1}^{r}(b_jz;q)_\infty^{m_j}.
\tag{2.2}
\]
If \(F\) is entire, then there exist finitely many \(\beta_\ell\in\mathbb C\) and
\(n_\ell\in\mathbb N_0\cup\{\infty\}\) such that
\[
F(z)=\prod_{\ell=1}^{s}(\beta_\ell z;q)_{n_\ell}.
\tag{2.3}
\]

*Proof.* The zeros of \((bz;q)_\infty\) are precisely
\[
z=q^{-k}/b,\qquad k\in\mathbb N_0.
\tag{2.4}
\]
Two sequences \(\{q^{-k}/b:k\ge0\}\) and \(\{q^{-k}/c:k\ge0\}\) intersect if and only if \(b/c\in q^{\mathbb Z}\). Group the parameters \(b_j\) into equivalence classes modulo multiplication by an integral power of \(q\). Fix one class and a representative \(c\), and write \(b_j=cq^{n_j}\) with \(n_j\in\mathbb Z\).

For \(M\in\mathbb Z\), examine the point \(z_M=q^{-M}/c\). The factor
\((cq^{n_j}z;q)_\infty\) vanishes at \(z_M\) exactly when \(M\ge n_j\). Hence the zero multiplicity of \(F\) at \(z_M\) is
\[
S_M:=\sum_{j:\,n_j\le M}m_j\in\mathbb Z.
\tag{2.5}
\]
Since \(F\) is entire, \(S_M\ge0\) for every \(M\in\mathbb Z\). Because there are finitely many \(n_j\), the sequence satisfies \(S_M=0\) for all sufficiently negative \(M\), and \(S_M\) is constant for all sufficiently positive \(M\); also \(S_M\) is bounded above and takes nonnegative integer values.

For each integer level \(\lambda=1,\dots,\max_M S_M\), consider
\[
\{M\in\mathbb Z:S_M\ge\lambda\}.
\]
It is a finite union of bounded integer intervals and, when \(\lambda\le S_{+\infty}\), one unbounded tail. Assign:
- to a bounded component \([u,v]\) the finite factor \((c q^u z;q)_{v-u+1}\);
- to a tail \([u,\infty)\) the infinite factor \((c q^u z;q)_\infty\).

The product \(P_c(z)\) of these finitely many factors has exactly the same zero multiplicity \(S_M\) at every \(z_M\), \(M\in\mathbb Z\). Applying this construction to every equivalence class and multiplying gives an entire product \(P\) of the form (2.3). The ratio \(F/P\) is a finite quotient of \(q\)-Pochhammers with zero multiplicity \(S_M-S_M=0\) at every point. In one class, if its net exponent at \(c q^n\) is \(r_n\), the condition of zero multiplicity at \(z_M\) is \(\sum_{n\le M}r_n=0\) for every \(M\); taking differences gives \(r_M=0\) for every \(M\). Thus all factors cancel algebraically. Both \(F\) and \(P\) equal \(1\) at \(z=0\), so \(F=P\). This proves (2.3). \(\square\)

---

## 3. Rigidity theorem and proof

### Theorem 3.1 (same-base product rigidity)

Let \(0<q<1\) and \(a\in\mathcal A_q\). Then the following assertions are equivalent:

1. \(E_a(z)\) is a finite product \(C\prod_{\ell=1}^{r}(\beta_\ell z;q)_{n_\ell}\) with \(n_\ell\in\mathbb N_0\cup\{\infty\}\).
2. \(E_a(z)\) is an entire finite quotient \(\prod_{j=1}^{r}(b_jz;q)_\infty^{m_j}\), \(m_j\in\mathbb Z\).
3. \(a=q\).

In this case \(C=1\) and \(E_q(z)=(z;q)_\infty\).

*Proof.* The implication \(1\Rightarrow2\) is immediate. By Lemma 2.1, \(2\Rightarrow1\). It remains to prove that 1 holds exactly when \(a=q\).

Assume first that
\[
E_a(z)=C\prod_{\ell=1}^{r}(\beta_\ell z;q)_{n_\ell}.
\tag{3.1}
\]
Evaluation at \(z=0\) gives \(C=E_a(0)=1\). If every \(n_\ell\) is finite, or if every factor with \(n_\ell=\infty\) has \(\beta_\ell=0\), then the right side is a polynomial, contradicting (1.1). Hence at least one factor has \(n_\ell=\infty\) and \(\beta_\ell\neq0\). Choose such a \(\beta=\beta_\ell\), and set
\[
z_0:=\frac{q^{-1}}{\beta}.
\tag{3.2}
\]
Then:
- in \(E_a(qz_0)\)'s product side, the factor \((\beta qz;q)_\infty\) becomes \((1;q)_\infty=0\), so \(E_a(qz_0)=0\);
- in \(E_a(z_0)\)'s product side, the factor \((\beta z;q)_\infty\) becomes \((q^{-1};q)_\infty=0\) (its \(j=1\) factor is \(1-q^{-1}q=0\)), so \(E_a(z_0)=0\).

Substituting \(z=z_0\) into the recurrence (1.3) gives
\[
0+\left(z_0-\frac aq\right)\cdot0=1-\frac aq,
\]
so \(a=q\).

Conversely, if \(a=q\), equation (1.8) gives \(E_q(z)=(z;q)_\infty\), which is of the stated form with \(C=1\). This proves all equivalences. \(\square\)

### Remark 3.2

The proof rules out finite products with arbitrarily many same-base \(q\)-Pochhammer factors, not merely single factors. It also shows that no polynomial collapse can occur for any admissible \(a\). The restriction to the same base \(q\) is essential to the statement; q-Pochhammers of another base (for example \(q^2\)) are not covered.

---

## 4. The entire backward orbit of the Kummer point

### Theorem 4.1 (backward orbit)

Let \(a\in\mathcal A_q\), \(A=a/q\), and \(k\in\mathbb N_0\). Then
\[
E_a\!\left(a q^{-k-1}\right)=(1-A)Q_k(A),
\tag{4.1}
\]
where
\[
Q_0(A)=1,\qquad
Q_k(A)=1-A(q^{-k}-1)Q_{k-1}(A)\quad(k\ge1),
\tag{4.2}
\]
or, in closed form,
\[
Q_k(A)=\sum_{j=0}^{k}(-A)^j q^{-jk+j(j-1)/2}(q^{k-j+1};q)_j.
\tag{4.3}
\]

*Proof.* Put \(z_k:=Aq^{-k}=a q^{-k-1}\) and \(F_k:=E_a(z_k)\). For \(k\ge1\), one has \(qz_k=Aq^{-(k-1)}=z_{k-1}\). The recurrence (1.3) at \(z=z_k\) therefore gives
\[
F_k+A(q^{-k}-1)F_{k-1}=1-A,
\]
i.e.
\[
F_k=1-A-A(q^{-k}-1)F_{k-1}.
\tag{4.4}
\]
For \(k=0\), (1.4) gives \(F_0=1-A\). Writing \(F_k=(1-A)Q_k\) gives exactly (4.2). Iterating (4.2) gives
\[
Q_k(A)=\sum_{j=0}^{k}(-A)^j\prod_{s=0}^{j-1}\left(q^{-(k-s)}-1\right).
\tag{4.5}
\]
Now
\[
\prod_{s=0}^{j-1}\left(q^{-(k-s)}-1\right)
=q^{-jk+j(j-1)/2}\prod_{s=0}^{j-1}(1-q^{k-s})
=q^{-jk+j(j-1)/2}(q^{k-j+1};q)_j,
\]
which yields (4.3). \(\square\)

At \(k=0\), (4.1) is exactly (1.4). For \(k\ge1\), (4.1) gives explicit finite polynomial values of the entire function \(E_a\) at the sequence \(a/q^2,a/q^3,\ldots\), obtained by iterating the first-order recurrence away from zero.

### Remark 4.2

When \(a=q\) (so \(A=1\)), formula (4.1) gives \(E_q(q^{-k})=(1-1)Q_k(1)=0\), in agreement with the zero set of \((z;q)_\infty\). When \(a=0\), all points in the sequence coincide with \(0\) and (4.1) gives \(1\), again consistently.

---

## 5. Consequences for the fractional \(q\)-calculus transforms

Recall the archived exact transforms for \(f_\beta(x)=(xq^\beta;q)_\infty\), \(\alpha>0\):
\[
I_q^\alpha f_\beta(x)=\frac{x^\alpha}{\Gamma_q(1+\alpha)}
E_{q^{1+\alpha}}\!\left(xq^\beta\right),
\tag{5.1}
\]
and, for \(\alpha\notin\mathbb N\),
\[
D_q^\alpha f_\beta(x)=\frac{x^{-\alpha}}{\Gamma_q(1-\alpha)}
E_{q^{1-\alpha}}\!\left(xq^\beta\right).
\tag{5.2}
\]
These are archived formulas (3.6)–(3.7) of swarm `smy4v4gqj`, member `m3`.

### Corollary 5.1 (fractional backward-orbit evaluations)

Let \(0<q<1\), \(\alpha>0\), \(\beta\in\mathbb R\), and \(k\in\mathbb N_0\).

1. For the fractional integral,
   \[
   \boxed{\;
   I_q^\alpha f_\beta\!\left(q^{\alpha-k-\beta}\right)
   =\frac{(1-q)\,q^{\alpha(\alpha-k-\beta)}}{\Gamma_q(\alpha)}
     \,Q_k(q^\alpha).
   \;}
   \tag{5.3}
   \]
2. If in addition \(\alpha\notin\mathbb N\), then for the fractional derivative,
   \[
   \boxed{\;
   D_q^\alpha f_\beta\!\left(q^{-\alpha-k-\beta}\right)
   =\frac{(1-q)\,q^{\alpha(\alpha+k+\beta)}}{\Gamma_q(-\alpha)}
     \,Q_k(q^{-\alpha}).
   \;}
   \tag{5.4}
   \]

*Proof.* In (5.1), take \(a=q^{1+\alpha}\) and \(x=q^{\alpha-k-\beta}\). Then \(xq^\beta=q^{\alpha-k}=a q^{-k-1}\). Theorem 4.1 with \(A=q^\alpha\) gives
\[
E_{q^{1+\alpha}}(xq^\beta)=(1-q^\alpha)Q_k(q^\alpha).
\]
Using \(\Gamma_q(1+\alpha)=[\alpha]_q\Gamma_q(\alpha)\) with \([\alpha]_q=(1-q^\alpha)/(1-q)\) yields
\[
\frac{1-q^\alpha}{\Gamma_q(1+\alpha)}=\frac{1-q}{\Gamma_q(\alpha)},
\]
which is (5.3). Similarly, in (5.2) set \(a=q^{1-\alpha}\), \(x=q^{-\alpha-k-\beta}\), so \(xq^\beta=q^{-\alpha-k}=a q^{-k-1}\), and \(A=q^{-\alpha}\). Using
\[
\frac{1-q^{-\alpha}}{\Gamma_q(1-\alpha)}
=\frac{1-q}{\Gamma_q(-\alpha)}
\]
(together with \(\Gamma_q(1-\alpha)=[-\alpha]_q\Gamma_q(-\alpha)\) and \([-\alpha]_q=(1-q^{-\alpha})/(1-q)\)) gives (5.4). \(\square\)

The terms \(k=0\) in (5.3)–(5.4) are the archived closed evaluations (3.8)–(3.9) of Volume I, Part III; the terms \(k\ge1\) are new.

### Corollary 5.2 (no uniform product collapse at positive fractional order)

Let \(\alpha>0\) and \(\beta\in\mathbb R\).

- For (5.1), the parameter of the \({}_1\phi_1\) factor is \(a_+=q^{1+\alpha}\). Since \(0<q<1\) and \(\alpha>0\), one has \(0<a_+<q\), hence \(a_+\neq q\) and \(a_+\in\mathcal A_q\). By Theorem 3.1, \(E_{a_+}(z)\) is not an entire same-base \(q\)-Pochhammer quotient.
- For (5.2), with \(\alpha\notin\mathbb N\), the parameter is \(a_-=q^{1-\alpha}\). It cannot equal \(q\) because \(\alpha>0\); it cannot equal any \(q^{-j}\) because that would force \(\alpha=1+j\in\mathbb N\). Thus \(a_-\in\mathcal A_q\setminus\{q\}\), and again \(E_{a_-}\) is not an entire same-base \(q\)-Pochhammer quotient.

Consequently, at every positive fractional order the \({}_1\phi_1\) factor resists uniform same-base product collapse. Exact product/q-Gamma evaluations occur at the point-evaluation orbit (5.3)–(5.4), beginning with the Kummer point \(k=0\), but not as product identities in the variable \(z=xq^\beta\). At the boundary order \(\alpha=0\), (5.1) reduces to the identity transform \(f_\beta(x)\), and the entire factor is \(E_q(xq^\beta)=(xq^\beta;q)_\infty\), the unique product case in Theorem 3.1.

Further, at the Kummer point \(k=0\), (5.3) is equivalent to the archived \(q\)-Gamma/product value
\[
I_q^\alpha f_\beta\!\left(q^{\alpha-\beta}\right)
=\frac{q^{\alpha(\alpha-\beta)}}{\Gamma_q(1+\alpha)}
(1-q^\alpha)
=\frac{q^{\alpha(\alpha-\beta)}}{\Gamma_q(1+\alpha)}
\frac{(q^\alpha;q)_\infty}{(q^{1+\alpha};q)_\infty}.
\tag{5.5}
\]
Formula (5.5) separates the \(q\)-Pochhammer quotient from the fractional prefactor; only at \(\alpha=0\) does this quotient extend to an identity for all values of the argument.

---

## 6. Scope and limitations

1. All \(q\)-Pochhammer products in the rigidity theorem have the **same base \(q\)**. Products involving other bases, eta-quotients after a change of base, or products with \(q^z\) in the exponent are not covered.
2. The classification is for the entire function \(E_a(z)\) in the variable \(z\). It does not assert that an arbitrary individual complex number \(E_a(z)\) for \(z\) outside the backward orbit has no accidental elementary representation; proving such pointwise non-representability would require different tools.
3. The theorem is for real \(0<q<1\), while \(a\) is allowed to be an arbitrary complex number outside \(\{q^{-k}:k\ge0\}\).
4. No claim is made about partial theta or Ramanujan \(q\)-Airy values, which remain outside the present kernel. No literature-priority claim is made.
5. The archived \(k=0\) evaluations are not claimed as new; the new content is the entire-product rigidity theorem, the canonical-form reduction, and the full backward-orbit evaluations \(k\ge1\).

---

## 7. Deterministic verification

The accompanying `verify.py` uses high-precision `mpmath` arithmetic and checks:

- the recurrence (1.3) and Kummer evaluation (1.4) at real and complex parameters;
- the product identity (1.8) for \(a=q\);
- the explicit formula (4.3) against direct summation of (0.1) for several \(k\ge0\), including complex \(a\);
- the recurrence (4.2) and the special \(a=q\) zeros;
- direct Jackson-sum evaluations of \(I_q^\alpha f_\beta\) and direct \(D_qI_q^{1-\alpha}\) evaluations against the orbit formulas (5.3)–(5.4);
- the \(q\)-Gamma identities and the \(q\)-Pochhammer quotient identity (1.5).

All checks are deterministic and independent of any archived numerical constants. The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.
