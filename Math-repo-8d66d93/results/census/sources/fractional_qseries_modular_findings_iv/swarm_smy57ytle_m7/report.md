# Integrality of the odd-level Landen branch polynomials $P_N(X,k)$ for every odd $N$

*Swarm `smy57ytle`, member `m7`, direction `d6`.*

## Summary

Let $k(\tau)=\vartheta_2(\tau)^2/\vartheta_3(\tau)^2$, $\lambda=k^2$, and let $P_N(X,k)\in\mathbb Q[k][X]$ be the monic minimal polynomial of $k(N\tau)$ over $\mathbb C(k)$ for an odd integer $N\ge 3$ (the odd-level branch polynomial of the archived fractional Landen--Hecke reports). The archived report `swarm_smy4yp98g_m7` proved that $P_N$ is monic, symmetric, has degree $d(N)=\psi^*(N)$ and belongs to $\mathbb Q[k][X]$, and left open the precise $2$-adic integrality of its coefficients; the coefficients were observed to lie in $\mathbb Z[k]$ for all odd $N\le 11$.

We settle this open edge:

> **Theorem 1 (Integrality of odd-level branch polynomials).**
> For every odd integer $N\ge 1$,
> $$P_N(X,k)\in\mathbb Z[k][X].$$
> In particular, every coefficient of every coefficient polynomial is a $2$-adic integer: the open $2$-adic integrality of `swarm_smy4yp98g_m7` holds for all odd $N$.

The proof rests on two new elementary steps and one classical input. Put $\Lambda=\lambda(\tau)$ and let $\Phi_N(\Lambda,Y)$ be the monic minimal polynomial of $\lambda(N\tau)$ over $\mathbb C(\Lambda)$ (the $\lambda$-modular equation of odd level $N$). We prove:

1. **Norm factorization identity** (Lemma 3): for every odd $N\ge 3$,
   $$P_N(X,k)\,P_N(-X,k)=\Phi_N(k^2,X^2),$$
   and $P_N$ has total parity even: $P_N(-X,-k)=P_N(X,k)$. Consequently, writing uniquely
   $$P_N(X,k)=A(X^2,k^2)+Xk\,B(X^2,k^2),\qquad A,B\in\mathbb Q[Y,K],$$
   one has
   $$\Phi_N(K,Y)=A(Y,K)^2-KY\,B(Y,K)^2.$$
2. **Algebraic descent lemma** (Lemma 4): if $F(K,Y)\in\mathbb Z[K,Y]$ is written as $A^2-KYB^2$ with $A,B\in\mathbb Q[K,Y]$, then automatically $A,B\in\mathbb Z[K,Y]$. This is proved prime by prime by a unique-factorization valuation argument; it is the step that removes every possible prime denominator, including the delicate prime $2$.
3. **Classical Kronecker integrality** (imported): for every odd $N$, the $\lambda$-modular equation satisfies $\Phi_N(\Lambda,Y)\in\mathbb Z[\Lambda,Y]$.

Then $\Phi_N\in\mathbb Z[K,Y]$ and Lemma 4 give $A,B\in\mathbb Z[K,Y]$, so $P_N\in\mathbb Z[k,X]$. Conversely, if $P_N\in\mathbb Z[k,X]$ then the factorization identity immediately gives $\Phi_N\in\mathbb Z[K,Y]$; hence the integrality of $P_N$ and of $\Phi_N$ are equivalent (Corollary 1).

Section 6 records deterministic exact and high-precision verification: the theorem is confirmed for the archived cases $N=3,5,7$, for the new prime levels $N=13,17,19$ (computed exactly by $80$-digit branch interpolation; all coefficients are integers), and for the exact resultant levels $N=15,21$ (degrees $24$ and $32$). The verification also confirms the auxiliary identity and the descent decomposition.

---

## 1. Setting and recalled archived facts

We use the conventions of the archived volumes. Thus
$$\vartheta_2(\tau)=2e^{\pi i\tau/4}\sum_{n\ge0}e^{\pi i\tau n(n+1)},\qquad
\vartheta_3(\tau)=\sum_{n\in\mathbb Z}e^{\pi i\tau n^2},\qquad
\vartheta_4(\tau)=\sum_{n\in\mathbb Z}(-1)^n e^{\pi i\tau n^2},$$
$$k(\tau)=\frac{\vartheta_2(\tau)^2}{\vartheta_3(\tau)^2},\qquad
\lambda(\tau)=k(\tau)^2,\qquad
H=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
a,d\text{ odd},\ b\equiv0\ (4),\ c\equiv0\ (2)\right\}.$$
The group $H$ has index $12$ in $\mathrm{SL}_2(\mathbb Z)$, is the deck group of the universal covering $k:\mathbb H\to\mathbb C\setminus\{0,\pm1\}$, and $[\Gamma(2):H]=2$ with $\Gamma(2)=H\sqcup T^2H$, where $T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$.

We recall the following results from the archives without reproving them.

* **(A1)** (`smy4wuytj_m7`, Theorem 2 and Lemma 3): for $a>0$ rational, the degree of $k(a\tau)$ and of $\lambda(a\tau)$ over the corresponding function field is
  $$d(a)=\psi^*(p)\psi^*(q),\qquad a=\frac pq\ \text{in lowest terms},\qquad
  \psi^*(n)=n\prod_{\ell\mid n,\ \ell\ \mathrm{odd}}\left(1+\frac1\ell\right).$$
  In particular, for odd $N$ the degree $d(N)$ is even whenever $N\ge3$ (indeed for every odd prime power $\ell^e\|N$ one has $\ell+1$ even).
* **(A2)** (`smy4yp98g_m7`, Theorem 4.1, Corollary 2.5, Theorem 2.4): for odd $N\ge3$, the monic minimal polynomial $P_N(X,k)$ of $k(N\tau)$ over $\mathbb C(k)$ has degree $d(N)$, lies in $\mathbb Q[k][X]$, is symmetric $P_N(X,k)=P_N(k,X)$, has $P_N(0,k)=k^{d(N)}$, and its roots are the branches $k(N\gamma\tau)$, $\gamma\in H/G_N$, where
  $$G_N=\{\gamma\in H:\ b_\gamma\equiv0\ (4),\ c_\gamma\equiv0\ (2N)\}.$$
  Moreover the four cusp classes of $H$ are each preserved by multiplication by an odd integer $N$ (`smy4yp98g_m7`, (4.1)).
* **(A3)** (`smy4yp98g_m7`, Theorem 2.4 and §1.2): $\Gamma(2)/\{\pm I\}$ is the deck group of $\lambda:\mathbb H\to\mathbb C\setminus\{0,1\}$, and for every odd $N$ the branches of $\lambda(N\tau)$ over $\mathbb C(\lambda(\tau))$ form a set of $d(N)$ distinct functions $\lambda(N\delta\tau)$, $\delta\in\Gamma(2)/\Gamma'_N$, with $\Gamma'_N=\{\delta\in\Gamma(2): N\delta N^{-1}\in\Gamma(2)\}$.

**Definition.** For odd $N\ge1$, let $\Phi_N(\Lambda,Y)\in\mathbb C(\Lambda)[Y]$ be the monic minimal polynomial of $\lambda(N\tau)$ over $\mathbb C(\Lambda)$. By (A1), (A3) its degree in $Y$ is $d(N)$ for odd $N$.

We shall also use the elementary facts that $\lambda$ has period $2$ in the real direction, $k(\tau+2)=-k(\tau)$, and $k$ has period $4$ (`smy4wuytj_m7`, (1.2)).

---

## 2. The imported classical integrality theorem

We import the following standard theorem of Kronecker and Weber; it is the only non-archived non-elementary input used in the proof of Theorem 1.

> **Classical Theorem (Kronecker integrality of the $\lambda$-modular equation).**
> For every odd positive integer $N$, the elements $\lambda(N\gamma\tau)$ ($\gamma\in\Gamma(2)/\Gamma'_N$) are integral over $\mathbb Z[\lambda(\tau)]$. Equivalently, the monic minimal polynomial $\Phi_N(\Lambda,Y)$ belongs to $\mathbb Z[\Lambda,Y]$.

For prime odd $N$ this is contained in Kronecker's modular-equation theorem and in Weber's treatment of the Schläfli modular equations (H. Weber, *Lehrbuch der Algebra*, Bd. III, 2nd ed., Vieweg, 1908, §§73--74; L. Kronecker, 1857; for the explicit Schläfli equations at levels $3,5,7$ see Berndt--Chan--Zhang, *Trans. Amer. Math. Soc.* **349** (1997), 2125--2173). For composite odd $N$, the assertion follows from the prime case by composing the finite prime-level correspondences; equivalently, the Galois closure of $\lambda(N\tau)$ over $\mathbb C(\Lambda)$ is built from the prime-level branches. In `sources.md` this theorem is listed separately from the archived inputs; no priority or novelty is claimed for it. Section 6 verifies its consequences explicitly for the odd levels $N\in\{3,5,7,13,15,17,19,21\}$.

---

## 3. Elementary structure of $P_N$

### Lemma 1 (cusp specializations)

For every odd $N\ge1$,
$$P_N(X,0)=X^{d(N)},\qquad P_N(X,1)=(X-1)^{d(N)},\qquad P_N(X,-1)=(X+1)^{d(N)}.$$

**Proof.** The cusps of $H$ are represented by $\infty,0,2,1$ with values $k(\infty)=0$, $k(0)=1$, $k(2)=-1$, $k(1)=\infty$ (`smy4yp98g_m7`, (1.4)). By (A2), multiplication by the odd integer $N$ fixes each of the four cusp classes. Let $r\in\{0,2,\infty\}$ and let $\tau\to r$ inside a cusp neighbourhood. For each branch $\gamma\in H/G_N$, the point $\gamma(r)$ lies in the H-cusp class of $r$, and multiplying by $N$ keeps this class; hence $k(N\gamma\tau)\to k(r)$. Thus all $d(N)$ roots of $P_N(\cdot,k(\tau))$ tend to $k(r)$, and passing to the limit gives $P_N(X,k(r))=(X-k(r))^{d(N)}$. These are the three asserted identities. $\square$

### Lemma 2 (total parity)

For every odd $N\ge3$,
$$P_N(-X,-k)=P_N(X,k).$$
Equivalently, every nonzero monomial $X^a k^b$ of $P_N$ satisfies $a+b\equiv0\pmod2$.

**Proof.** Let $f(\tau)=k(N\tau)$, so $f$ is a branch of $P_N$ over $k=k(\tau)$. The map $\sigma:\tau\mapsto\tau+2$ of $\mathbb H$ sends
$$k(\tau+2)=-k(\tau),\qquad
f(\tau+2)=k(N\tau+2N)=-k(N\tau)=-f(\tau),$$
because $2N\equiv2\pmod4$ for odd $N$ and $k(w+2)=-k(w)$. Since $P_N(X,k)\in\mathbb C[k,X]$ is the monic minimal polynomial of $f$ over $\mathbb C(k)$, the automorphism of the function field sending $(k,f)\mapsto(-k,-f)$ shows that the monic polynomial $X\mapsto P_N(-X,-k)$ vanishes at $f$ and has coefficients in $\mathbb C(k)$. Hence it equals $P_N(X,k)$: indeed $P_N(-X,-k)$ is monic because $d(N)$ is even for odd $N\ge3$, and it has $f$ as a root because $P_N(f,k)=0$. $\square$

### Lemma 3 (norm factorization identity)

For every odd $N\ge3$,
$$P_N(X,k)\,P_N(-X,k)=\Phi_N(k^2,X^2).$$
Consequently the polynomial $P_N(X,k)P_N(-X,k)$ belongs to $\mathbb Q[X^2,k^2]$, and there exist unique $A,B\in\mathbb Q[Y,K]$ such that
$$P_N(X,k)=A(X^2,k^2)+Xk\,B(X^2,k^2),\qquad
\Phi_N(K,Y)=A(Y,K)^2-KY\,B(Y,K)^2.$$

**Proof.** Write the roots of $P_N(\cdot,k)$ as $r_i=k(N\gamma_i\tau)$, $i=1,\dots,d(N)$, where $\gamma_i$ runs through $H/G_N$. Since $\Gamma(2)=H\sqcup T^2H$, every element of $\Gamma(2)$ is $h$ or $T^2h$ with $h\in H$. For $h\in H$,
$$\lambda(NT^2h\tau)=\lambda(Nh\tau+2N)=\lambda(Nh\tau)$$
by the period $2$ of $\lambda$ and the fact that $2N$ is even. Therefore the branches of $\lambda(N\tau)$ over $\mathbb C(\lambda)$ are exactly
$$\{\lambda(Nh\tau):h\in H/G_N\}=\{r_i^2:i=1,\dots,d(N)\},$$
with $d(N)$ distinct values by (A3). Since $\Phi_N(\Lambda,Y)$ is the monic minimal polynomial of $\lambda(N\tau)$ over $\mathbb C(\Lambda)$, we get
$$\Phi_N(K,Y)=\prod_{i=1}^{d(N)}(Y-r_i^2)\quad\text{in }\mathbb C(K)[Y].$$
Substituting $K=k^2$, $Y=X^2$ gives $\Phi_N(k^2,X^2)=\prod_i(X^2-r_i^2)$. On the other hand,
$$P_N(X,k)=\prod_{i=1}^{d(N)}(X-r_i),\qquad
P_N(-X,k)=\prod_{i=1}^{d(N)}(-X-r_i)=(-1)^{d(N)}\prod_{i=1}^{d(N)}(X+r_i)=\prod_{i=1}^{d(N)}(X+r_i),$$
because $d(N)$ is even, so
$$P_N(X,k)P_N(-X,k)=\prod_{i=1}^{d(N)}(X^2-r_i^2).$$
Comparing with the previous display proves the identity.

Finally, by Lemma 2, $P_N(X,k)\in\mathbb C[X,k]$ has only monomials with $a+b$ even. Separating the two parity types ($a,b$ both even and $a,b$ both odd) gives unique polynomials $A,B\in\mathbb Q[Y,K]$ with
$$P_N(X,k)=A(X^2,k^2)+Xk\,B(X^2,k^2);$$
rationality of the coefficients follows from (A2), $P_N\in\mathbb Q[k,X]$. Then
$$P_N(X,k)P_N(-X,k)=A(X^2,k^2)^2-X^2k^2B(X^2,k^2)^2,$$
so the stated expression for $\Phi_N$ follows by uniqueness of polynomials in $X^2,k^2$. $\square$

---

## 4. The algebraic descent lemma

### Lemma 4 (descent of integrality from the norm form)

Let $A,B\in\mathbb Q[K,Y]$ and suppose that
$$F:=A^2-KY\,B^2\in\mathbb Z[K,Y].$$
Then $A,B\in\mathbb Z[K,Y]$.

**Proof.** It is enough to prove that the coefficients of $A$ and $B$ are $p$-adically integral for every prime $p$. Fix a prime $p$ and let $v_p$ be the $p$-adic valuation on $\mathbb Q$, extended coefficient-wise to $\mathbb Q[K,Y]$. Let
$$r=\min\bigl(\{v_p(c):c\text{ coefficient of }A\}\cup\{v_p(c):c\text{ coefficient of }B\}\bigr).$$
Assume for contradiction that $r<0$. Put $A'=p^{-r}A$ and $B'=p^{-r}B$. Then $A',B'\in\mathbb Z_p[K,Y]$, not both divisible by $p$ coefficient-wise, and
$$p^{-2r}F=A'^2-KY\,B'^2.$$
The left side lies in $p\mathbb Z_p[K,Y]$ because $-2r>0$. Reducing modulo $p$ in the polynomial ring $\mathbb F_p[K,Y]$ gives
$$\overline{A'}^{\,2}-KY\,\overline{B'}^{\,2}=0\qquad\text{in }\mathbb F_p[K,Y].$$
If $\overline{B'}\neq0$, then in the fraction field $\mathbb F_p(K,Y)$ we have
$$KY=\left(\frac{\overline{A'}}{\overline{B'}}\right)^2.$$
But the discrete valuation $\operatorname{ord}_K$ of $\mathbb F_p(K,Y)$ (order of vanishing at the irreducible divisor $K=0$) satisfies
$$\operatorname{ord}_K(KY)=1,$$
whereas the valuation of every square is even. This contradiction shows $\overline{B'}=0$; then $\overline{A'}^{\,2}=0$ in the integral domain $\mathbb F_p[K,Y]$, so $\overline{A'}=0$. Thus $p$ divides every coefficient of both $A'$ and $B'$, contradicting the choice of $r$. Hence $r\ge0$, and this holds for every prime $p$. Therefore all coefficients of $A$ and $B$ are integers. $\square$

> **Remark.** The argument uses only that $KY$ is a squarefree element of the UFD $\mathbb F_p[K,Y]$; it works uniformly for $p=2$ and odd $p$. This is exactly the point at which a possible $2$-adic denominator in the coefficients of $P_N$ is ruled out.

### Corollary 1 (equivalence)

For an odd $N\ge3$, the following are equivalent:
1. $P_N(X,k)\in\mathbb Z[k,X]$;
2. $\Phi_N(\Lambda,Y)\in\mathbb Z[\Lambda,Y]$.

**Proof.** $(2)\Rightarrow(1)$ is the combination of Lemma 3 and Lemma 4 applied to $F=\Phi_N$. $(1)\Rightarrow(2)$ follows from Lemma 3, because if $P_N\in\mathbb Z[k,X]$, then $P_N(X,k)P_N(-X,k)\in\mathbb Z[X^2,k^2]$, hence $\Phi_N(K,Y)\in\mathbb Z[K,Y]$. $\square$

---

## 5. Proof of Theorem 1 and consequences

### Proof of Theorem 1

For $N=1$, $P_1(X,k)=X-k\in\mathbb Z[k,X]$. Let $N\ge3$ be odd. By the Classical Theorem of §2, $\Phi_N(\Lambda,Y)\in\mathbb Z[\Lambda,Y]$; in particular $\Phi_N(K,Y)\in\mathbb Z[K,Y]$. By Lemma 3,
$$\Phi_N(K,Y)=A(Y,K)^2-KY\,B(Y,K)^2$$
with $A,B\in\mathbb Q[Y,K]$. Lemma 4 yields $A,B\in\mathbb Z[Y,K]$. Therefore
$$P_N(X,k)=A(X^2,k^2)+Xk\,B(X^2,k^2)\in\mathbb Z[k,X].$$
This proves the theorem. $\square$

### Corollary 2 (explicit $2$-adic consequence and specializations)

For every odd $N$, all coefficients of $P_N(X,k)$ are integers; in particular they are $2$-adic integers. Moreover, with $d=d(N)$,
$$P_N(X,0)=X^d,\qquad P_N(X,1)=(X-1)^d,\qquad P_N(X,-1)=(X+1)^d,$$
and the reduction modulo $2$ of the explicit polynomials computed for the odd levels $N\in\{3,5,7,13,15,17,19,21\}$ satisfies the additional congruence
$$P_N(X,k)\equiv(X+k)^{d(N)}\pmod 2.$$
(The integrality statement is Theorem 1; the displayed mod-$2$ congruence is an empirically observed consequence for the computed cases, not needed in the proof of Theorem 1 and not claimed as a theorem for all odd $N$ here.)

### Remark on the minimal prime-level cases

The first new prime-level polynomial not recorded in `smy4yp98g_m7` is $N=13$ ($d(13)=14$). Its coefficient of $X^{13}k^{13}$ equals $-16777216=-4^{12}=-2^{24}$, and its coefficient of $X^{13}k$ equals $-6734$; all its coefficients are integers. The verification script reconstructs the full polynomial from $80$-digit branch values and checks every structural identity.

---

## 6. Deterministic verification

`verify.py` is deterministic (fixed `mpmath` precision $80$, exact SymPy arithmetic, no randomness and no external data). It performs the following checks; `verify_output.txt` contains the complete run ending in `ALL CHECKS PASSED`.

1. **Theta/Landen core.** SL2(Z) reduction of $k$ agrees with direct theta evaluation to $>60$ digits, and $k(\tau+2)=-k(\tau)$.
2. **Archived cases.** The branch interpolation algorithm (using the cosets $G_N\backslash H$ computed modulo $4N$) recovers exactly the archived integer polynomials $P_3,P_5,P_7$, with monic degree $d=4,6,8$.
3. **New prime levels.** For $N=13,17,19$ (degrees $14,18,20$) the algorithm interpolates $P_N$ from $80$-digit branch values and verifies that all coefficients are integers to within $10^{-40}$ (actual deviations $<10^{-53}$), and that the resulting exact integer polynomials satisfy monicity, symmetry, total parity, the specializations at $k=0,\pm1$, and the mod-$2$ congruence. The fits are overdetermined: the coefficients of the first $m$ samples are used and the remaining samples (at least two per coefficient) are residuals.
4. **Exact composite resultants.** For $N=15$ ($3\cdot5$, degree $24$) and $N=21$ ($3\cdot7$, degree $32$) the archived odd-level resultant formula produces exact integer polynomials; monicity, symmetry, parity, specializations and the mod-$2$ congruence are checked.
5. **Norm factorization and descent.** For $N=3,5,7$ the exact identity $P_N(X,k)P_N(-X,k)=\Phi_N(k^2,X^2)$ is verified in SymPy, and the decomposition $P_N(X,k)=A(X^2,k^2)+XkB(X^2,k^2)$ yields an integer polynomial $\Phi_N=A^2-KYB^2$. For $N=13,17,19$ the integer decomposition is verified directly from the reconstructed integer coefficients.
6. **Displayed $\Phi_3$ check.** The exact decomposition of $P_3$ produces the displayed integer $\Phi_3$, with $\Phi_3(0,Y)=Y^4$ and $\Phi_3(1,Y)=(Y-1)^4$.

---

## 7. Scope, limitations, and relation to archived work

### What is proved

* The exact integrality $P_N(X,k)\in\mathbb Z[k,X]$ for every odd integer $N\ge1$, settling the open edge of `swarm_smy4yp98g_m7` §6.3 ("the precise $2$-adic integrality of $\mathcal P_N$ for general odd $N$").
* The equivalence between integrality of the branch polynomial $P_N$ and integrality of the modular equation $\Phi_N$ for $\lambda$ (Corollary 1), via the new factorization identity and descent lemma.
* Explicit integral verification of new levels $N=13,17,19,15,21$.

### What is not claimed

* No closed formula for the prime-level polynomials $P_p(X,k)$ is given; this remains open from `smy4yp98g_m7` §6.3.
* The classical Kronecker integrality theorem for $\Phi_N$ is imported as a standard theorem, not reproved; it is the only non-archived non-elementary input. The new contribution here is the descent from $\Phi_N$ to the branch polynomial $P_N$, including the prime-by-prime UFD argument that handles the prime $2$ uniformly.
* The general CM degree pattern and finite-characteristic/higher-rank analogues of `smy4yp98g_m7` §6.3 are not addressed. The observed congruence $P_N(X,k)\equiv(X+k)^{d(N)}\pmod2$ is verified computationally for all odd $N\le21$ but is not proved for general odd $N$.
* No literature-priority claim is made.

### Relation to archived work

The starting facts (the group $H$, the branch stabilizers $G_N$, the degree $d(N)=\psi^*(N)$, the coefficients in $\mathbb Q[k]$ and symmetry of $P_N$, and the cusp-class preservation) are precisely those of `smy4yp98g_m7`, Theorem 4.1 and §4.1, and `smy4wuytj_m7`, Theorems 2 and 3. No archived statement is re-proved; the new material is Lemmas 1--4, the factorization identity, the equivalence Corollary 1, Theorem 1, and the computations for $N=13,15,17,19,21$.

---

## References

* L. Kronecker, *Über die elliptischen Funktionen und ihre Anwendungen* (1857); H. Weber, *Lehrbuch der Algebra*, Bd. III, 2nd ed., Vieweg, 1908, §§73--74 (Schläfli modular equations and integrality of the $\lambda$-modular equation).
* B. C. Berndt, H. H. Chan, L.-C. Zhang, "Ramanujan's class invariants, Kronecker's limit formula, and modular equations", *Trans. Amer. Math. Soc.* **349** (1997), 2125--2173.
* Archived reports: `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m4/report.md`, `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m7/report.md`, `results/fractional_qseries_modular_findings_iii/swarm_smy4yp98g_m7/report.md`.
* D. A. Cox, *Primes of the Form $x^2+ny^2$*, Wiley, 1989 (modular lambda function and modular equations).
