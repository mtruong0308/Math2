# Fractional Landen–Hecke correspondences II: reciprocity, level reduction, exact branch norms, explicit coefficients and CM values

*Swarm `smy4yp98g`, member `m7`, direction `d1` (D7).*

## Summary

This report continues Open Question 4 of the volume II report `swarm_smy4wuytj_m7` (fractional Landen–Hecke correspondences for general rational levels). Let \(k(\tau)=\vartheta_2(\tau)^2/\vartheta_3(\tau)^2\), \(\lambda=k^2\), and let

\[
H=\operatorname{Stab}(k)=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
a,d\ \text{odd},\ b\equiv0\ (4),\ c\equiv0\ (2)\right\}
\]

be the congruence subgroup of index \(12\) used in volume II. For \(a\in\mathbb Q_{>0}\) let \(\mathcal P_a(X,k)\in\mathbb Z[X,k]\) be the primitive polynomial defining the correspondence \(C_a\) whose branches over \(k(\tau)\) are the values \(k(a\gamma\tau)\), \(\gamma\in H\) (equivalently: the minimal polynomial of \(k(a\tau)\) over \(\mathbb C(k)\), cleared of denominators and normalised to be primitive in \(\mathbb Z[X,k]\)).

We prove the following new results.

1. **Reciprocity and reduction to integer level (Theorem 1).**
   For every rational \(a=p/q\) in lowest terms,
   \[
     \mathcal P_{1/a}(X,k)=\pm\mathcal P_a(k,X),\qquad
     \mathcal P_{p/q}(X,k)=
     \begin{cases}
       \pm\mathcal P_{pq}(X,k), & q\ \text{odd},\\[1mm]
       \pm\mathcal P_{pq}(k,X), & q\ \text{even}.
     \end{cases}
   \]
   Consequently the whole family \(\{C_a:a\in\mathbb Q_{>0}\}\) is determined by the integer-level correspondences \(\{C_N:N\in\mathbb Z_{\ge1}\}\). For odd \(N\), \(C_N=C_N^{\mathsf T}\) is symmetric in \(X\) and \(k\), so \(C_{1/N}=C_N\); for even \(N\), \(C_N\) is reciprocal in \(X\).

2. **Explicit coefficients for all \(a\) (Theorem 2).**
   For every integer \(M\ge1\),
   \[
     \mathcal P_{2M}(X,k)=\operatorname{pp}\operatorname{Res}_Y\!\left(\mathcal P_M(Y,k),(1+X)^2Y^2-4X\right),
   \]
   and for coprime odd \(m,n\),
   \[
     \mathcal P_{mn}(X,k)=\operatorname{pp}\operatorname{Res}_Z\!\left(\mathcal P_m(Z,k),\mathcal P_n(X,Z)\right),
   \]
   where \(\operatorname{pp}\) denotes the primitive part (up to a non-zero rational constant). Together with Theorem 1 this gives an explicit finite algebraic formula for the coefficients of \(\mathcal P_a\) for every rational \(a\). We display explicit polynomials for \(N\le6\) and give the (verified) integer polynomials for \(N=7,9,11\).

3. **Exact norm theorem (Theorem 3).**
   Let \(a=p/q\) in lowest terms, \(d=d(a)=\psi^*(p)\psi^*(q)\), and write \(q=2^m q_0\) with \(q_0\) odd. The product of all branches of \(C_a\),
   \[
     N_a(k):=\prod_{\gamma\in H/G_a^k}k(a\gamma\tau),
   \]
   is the following explicit rational function of \(k\):
   \[
   N_a(k)=
   \begin{cases}
     1, & p\ \text{even},\\[1mm]
     k^{\,d}, & p\ \text{odd},\ m=0,\\[1mm]
     \left(-\dfrac{4k}{(1+k)^2}\right)^{d/2}, & p\ \text{odd},\ m=1,\\[2mm]
     \left(-2^{\,2^{m+1}-2}\dfrac{k(1+k)^2}{(1-k)^4}\right)^{d/2^m}, & p\ \text{odd},\ m\ge2.
   \end{cases}
   \]
   For \(N\) odd this is the product of roots of the monic \(\mathcal P_N\); for \(N\) even the monic normalisation has constant term \(1\).

4. **CM arithmetic (Theorem 4).**
   For every CM point \(\tau\) and every rational \(a\), all branch values \(k(a\gamma\tau)\) are algebraic and the branch polynomial \(P_a(X,k(\tau))\) has coefficients in \(\mathbb Q(k(\tau))\). At \(\tau=i\), where \(k(i)=1/\sqrt2\), we obtain \(P_a(X,1/\sqrt2)\in\mathbb Q(\sqrt2)[X]\), and we give the exact factorisations for \(N=3,5,7,9,11\); for example
   \[
     P_3(X,\tfrac1{\sqrt2})=X^4+2\sqrt2\,X^3+3X^2-5\sqrt2\,X+\tfrac14
   \]
   is irreducible over \(\mathbb Q(\sqrt2)\), while
   \[
     P_5(X,\tfrac1{\sqrt2})=\left(X+\tfrac{\sqrt2}{2}\right)^2
     \left(X^4+12\sqrt2\,X^3+143X^2-114\sqrt2\,X+\tfrac14\right).
   \]
   For the infinite family \(a=2^m\), \(m\ge1\), the value \(k(2^m i)\) has an explicit nested-radical expression and its minimal polynomial satisfies the exact recursion
   \[
     F_{m+1}(X)=\operatorname{Res}_Y\!\left(F_m(Y),(1+X)^2Y^2-4X\right),\qquad
     F_1(X)=X^2-6X+1,
   \]
   with \(\deg F_m=2^m\) for \(1\le m\le4\) (checked); equivalently \(F_{m+1}\) is the minimal polynomial of \(2\sqrt{x}/(1+x)\) over \(\mathbb Q(x)/(F_m(x))\).

All new statements are proved unconditionally below; every imported classical fact is listed in `sources.md` and every numerical claim is reproduced by `verify.py` (fixed precision, deterministic), whose output ends with `ALL CHECKS PASSED`. Section 6 lists precisely what is proved and what remains open.

---

## 1. Setting, conventions, and imported facts

### 1.1 Theta constants and the modular lambda function

We use the conventions of volume II: \(\mathbb H=\{\tau\in\mathbb C:\operatorname{Im}\tau>0\}\), \(q=e^{\pi i\tau}\), and

\[
\begin{aligned}
\vartheta_2(\tau)&=2e^{\pi i\tau/4}\sum_{n\ge0}q^{n(n+1)},\qquad
\vartheta_3(\tau)=\sum_{n\in\mathbb Z}q^{n^2},\qquad
\vartheta_4(\tau)=\sum_{n\in\mathbb Z}(-1)^nq^{n^2},\\
k(\tau)&=\frac{\vartheta_2(\tau)^2}{\vartheta_3(\tau)^2},\qquad
k'(\tau)=\frac{\vartheta_4(\tau)^2}{\vartheta_3(\tau)^2},\qquad
\lambda(\tau)=k(\tau)^2 .
\end{aligned}
\]

The functions \(\vartheta_2,\vartheta_3,\vartheta_4\) are holomorphic on \(\mathbb H\), and

\[
k(\tau)=4q^{1/2}\prod_{n\ge1}\left(\frac{1+q^{2n}}{1+q^{2n-1}}\right)^4
 =4q^{1/2}\bigl(1-4q+14q^2-28q^3+\cdots\bigr),
\]

with \(q^{1/2}=e^{\pi i\tau/2}\).

### 1.2 The group \(H\), its cusps, and the values of \(k\)

Let

\[
\Gamma(2)=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
a\equiv d\equiv1\ (2),\ b\equiv c\equiv0\ (2)\right\},
\]

and let

\[
H=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
a,d\ \text{odd},\ b\equiv0\ (4),\ c\equiv0\ (2)\right\}.
\]

Volume II proved that \(H\) is the deck group of the universal covering \(k:\mathbb H\to\mathbb C\setminus\{0,\pm1\}\), that \(H\) is generated by

\[
T^4=\begin{pmatrix}1&4\\0&1\end{pmatrix},\qquad
U=\begin{pmatrix}1&0\\2&1\end{pmatrix},\qquad
W=\begin{pmatrix}5&-8\\2&-3\end{pmatrix}=T^2UT^{-2},
\]

that \([\mathrm{SL}_2(\mathbb Z):H]=12\), and that

\[
k(T^2\tau)=-k(\tau),\qquad k(U\tau)=k(\tau),\qquad
k(T^4\tau)=k(\tau).
\tag{1.1}
\]

The last two identities give the transformation used in §4:
\[
k(\tau+4)=k(\tau),\qquad k(\tau+2)=-k(\tau).
\tag{1.2}
\]

Since \(H\) contains \(\Gamma(4)\) and is the full preimage of its reduction \(H_4\subset \mathrm{SL}_2(\mathbb Z/4)\), the cusps of \(H\) are the \(H_4\)-orbits on \(\mathbb P^1(\mathbb Z/4)\). A direct computation gives

\[
H_4=\left\{\begin{pmatrix}1&0\\0&1\end{pmatrix},
\begin{pmatrix}1&0\\2&1\end{pmatrix},
\begin{pmatrix}-1&0\\0&-1\end{pmatrix},
\begin{pmatrix}-1&0\\-2&-1\end{pmatrix}\right\}
\]

and the four orbits

\[
\mathfrak c_0=\{(0:1)\},\qquad
\mathfrak c_1=\{(1:0),(1:2)\},\qquad
\mathfrak c_2=\{(2:1)\},\qquad
\mathfrak c_3=\{(1:1),(1:3)\}.
\tag{1.3}
\]

Representing cusps by the rationals \(0,\infty,2,1\), the limiting values of \(k\) are

\[
k(\infty)=0,\qquad k(0)=1,\qquad k(2)=-1,\qquad k(1)=\infty .
\tag{1.4}
\]

Indeed, \(k(\infty)=0\) is (1.2); \(k(0)=\lim_{y\to+\infty}k(-1/(iy))=\lim_{y\to+\infty}k'(iy)=1\); \(k(2)=-k(0)=-1\); and \(k(1+\varepsilon)=i\,k(\varepsilon)/k'(\varepsilon)\to\infty\) as \(\varepsilon\to0^+\) (this uses the \(T\)-law \(k(\tau+1)=i\,k(\tau)/k'(\tau)\), which follows from \(\vartheta_2(\tau+1)=e^{\pi i/4}\vartheta_2(\tau)\), \(\vartheta_3(\tau+1)=\vartheta_4(\tau)\), \(\vartheta_4(\tau+1)=\vartheta_3(\tau)\)).

We shall also use the classical Cayley transform \(\varphi\),

\[
\varphi(\tau)=\frac{\tau}{1-\tau},\qquad
k(\varphi(\tau))=\frac1{k(\tau)} .
\tag{1.5}
\]

Indeed, with \(S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\), \(T=\begin{pmatrix}1&1\\0&1\end{pmatrix}\), one has \(\varphi=STS\), and the \(S\)- and \(T\)-laws for the theta constants give
\(k(STS\tau)=1/k(\tau)\). Moreover \(\varphi H\varphi^{-1}=H\), because \(k\) is \(H\)-invariant and (1.5) shows that \(\varphi H\varphi^{-1}\) fixes \(k\); hence \(\varphi H\varphi^{-1}\subset H\), and equality follows by symmetry.

### 1.3 Imported classical facts

We use the following standard results, with exact statements kept to the minimum needed.

* **(I1) Theta transformations, duplication, Landen transformation.** As in volume II: the \(S\)- and \(T\)-laws for \(\vartheta_2,\vartheta_3,\vartheta_4\), the duplication identities
  \(\vartheta_3(\tau)^2=\vartheta_3(2\tau)^2+\vartheta_2(2\tau)^2\),
  \(\vartheta_4(\tau)^2=\vartheta_3(2\tau)^2-\vartheta_2(2\tau)^2\), and
  \[
    k(2\tau)=\frac{1-k'(\tau)}{1+k'(\tau)},\qquad
    k(\tau/2)=\frac{2\sqrt{k(\tau)}}{1+k(\tau)} .
    \tag{1.6}
  \]
  Equivalently, if \(Y=k(w)\), then the two solutions \(X\) of
  \[
    (1+X)^2Y^2=4X
    \tag{1.7}
  \]
  are \(X=k(2w)\) and \(X=k(2w)^{-1}\). (DLMF §20.2, §20.7, §22.2, §22.7; Shimura; as in volume II.)

* **(I2) Hecke correspondences and the \(Q\)-structure of \(X_H\).** For a congruence subgroup \(\Gamma\subset\mathrm{SL}_2(\mathbb Z)\), the Hecke correspondences attached to double cosets \(\Gamma M_N\Gamma\) are algebraic correspondences on the modular curve \(X_\Gamma\); for level \(N\) coprime to the level of \(\Gamma\) they are defined over \(\mathbb Q\), and they act on the field of modular functions with coefficients in \(\mathbb Q\). In particular \(X_H\) is the projective line with coordinate \(k\), and for odd \(N\) the correspondence \(C_N\) is defined over \(\mathbb Q\); hence its coefficients lie in \(\mathbb Q(k)\). (Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Chapter 3 and Chapter 7; see `sources.md`.)

* **(I3) Local–global description of Hecke double cosets.** If \(\Gamma\) is a congruence subgroup and \(M,M'\in\mathrm{GL}_2^+(\mathbb Q)\), then \(\Gamma M\Gamma=\Gamma M'\Gamma\) if and only if the local double cosets \(\Gamma_p M\Gamma_p\) and \(\Gamma_p M'\Gamma_p\) coincide for every prime \(p\) (strong approximation for \(\mathrm{SL}_2\); Shimura, §3.3, or Miyake, *Modular Forms*, Chapter 4). For \(H\), one has \(H_\ell=\mathrm{SL}_2(\mathbb Z_\ell)\) for every odd prime \(\ell\), while \(H_2\) is the subgroup of \(\mathrm{SL}_2(\mathbb Z_2)\) reducing to \(H_4\) modulo \(4\).

* **(I4) Smith normal form over \(\mathbb Z_\ell\).** Two diagonal matrices \(\mathrm{diag}(a,b)\), \(\mathrm{diag}(a',b')\) with \(a,b,a',b'\in\mathbb Z_\ell\setminus\{0\}\) have the same \(\mathrm{SL}_2(\mathbb Z_\ell)\)-double coset if they have the same elementary divisors, i.e. the same pair of valuations, with the convention that the ordered pair is the sorted one. For odd \(\ell\), a swap of the two entries is achieved by \(\begin{pmatrix}0&1\\-1&0\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z_\ell)\). Elementary divisor theory over a DVR.

* **(I5) Singular moduli and CM points.** If \(\tau\in\mathbb H\) is imaginary quadratic, then \(j(\tau)\) is an algebraic number (a singular modulus). Since \(j=256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)\) and \(k^2=\lambda\), the numbers \(\lambda(\tau)\) and \(k(\tau)\) are algebraic for every CM point \(\tau\). (Shimura, Chapter 5; Cox, *Primes of the form \(x^2+ny^2\)*, Chapter 2.)

* **(I6) Archived results of volume II.** We use the following results of `swarm_smy4wuytj_m7` without reproving them:
  (a) \(k\) is a universal covering with deck group \(H\), and \(H\) has index \(12\) in \(\mathrm{SL}_2(\mathbb Z)\);
  (b) the branch stabilisers: for \(a=p/q\) in lowest terms,
  \[
    G_a^k=\{\gamma\in H: b_\gamma\equiv0\ (4q),\ c_\gamma\equiv0\ (2p)\},
  \]
  and \([H:G_a^k]=d(a)=\psi^*(p)\psi^*(q)\), where \(\psi^*(n)=n\prod_{\ell\mid n,\ \ell\ \text{odd}}(1+1/\ell)\);
  (c) the algebraicity and transcendence dichotomy for \(L_a\), and the parity theorem for the factorisation of the \(\lambda\)-modular equation.

---

## 2. Reciprocity and reduction to integer level

### 2.1 The correspondence \(C_a\)

For \(a\in\mathbb Q_{>0}\), the function \(k(a\tau)\) is algebraic over \(\mathbb C(k(\tau))\) by (I6)(b), and its minimal polynomial over \(\mathbb C(k)\) has degree \(d(a)\); its roots are the branches \(k(a\gamma\tau)\), \(\gamma\in H/G_a^k\). Let \(\mathcal P_a(X,k)\in\mathbb Z[X,k]\) be the associated primitive polynomial, irreducible in \(\mathbb Q[X,k]\), chosen with positive leading coefficient in \(X\). We call \(C_a\) the corresponding correspondence; its degree is \(d(a)\). We write
\[
P_a^{\mathrm{mon}}(X,k)=\frac{\mathcal P_a(X,k)}{\operatorname{lc}_X \mathcal P_a(\cdot,k)}
\]
for the monic-in-\(X\) normalisation.

The following elementary observation is the source of all dualities.

**Lemma 2.1 (pair symmetry).** Let \(a>0\). A pair \((x,y)\in(\mathbb C\setminus\{0,\pm1\})^2\) satisfies \(\mathcal P_a(x,y)=0\) if and only if there exist \(\tau\in\mathbb H\), \(\gamma\in H\) with \(y=k(\tau)\), \(x=k(a\gamma\tau)\). Equivalently, \(C_{1/a}\) is the transpose of \(C_a\):
\[
\mathcal P_{1/a}(X,k)=\pm\mathcal P_a(k,X).
\tag{2.1}
\]

**Proof.** The first assertion is the definition of \(\mathcal P_a\) as the minimal polynomial of \(k(a\tau)\) over \(\mathbb C(k)\). For the transpose: if \(x=k(a\gamma\tau)\) and \(y=k(\tau)\), put \(w=a\gamma\tau\in\mathbb H\). Then \(k(\gamma\tau)=k(\tau)=y\) and \(k(a^{-1}w)=k(\gamma\tau)=y\). Hence the pair \((y,x)\) (base value \(x\), branch value \(y\)) satisfies the relation for the parameter \(1/a\), i.e. \(\mathcal P_{1/a}(y,x)=0\). This argument is reversible, and the two irreducible polynomials are therefore proportional. \(\square\)

### 2.2 Local computation of the double cosets

For \(M_a=\begin{pmatrix}p&0\\0&q\end{pmatrix}\) (whose action on \(\mathbb H\) is \(\tau\mapsto (p/q)\tau\)), the correspondence \(C_a\) is the double coset correspondence \(HM_aH\): its branches are \(k(a\gamma\tau)\), \(\gamma\in H\), and \(\mathcal P_a\) is the minimal polynomial of these branches over \(\mathbb C(k)\).

**Lemma 2.2 (the three double-coset identities).**

1. If \(q\) is odd, then \(HM_{p/q}H=HM_{pq}H\).
2. If \(N\) is odd, then \(HM_NH=HM_{1/N}H\).
3. In general, \(HM_aH\) and \(HM_{a^{-1}}H\) are transposed: \(HM_a^{\mathsf T}H=HM_{a^{-1}}H\) (as correspondences, i.e. Lemma 2.1).

**Proof.** Write \(M_a=\mathrm{diag}(p,q)\) and \(M_{pq}=\mathrm{diag}(pq,1)\).

*Case \(q\) odd.* Let \(\ell\) be an odd prime. In \(\mathrm{SL}_2(\mathbb Z_\ell)\), the elementary divisors of \(\mathrm{diag}(p,q)\) and of \(\mathrm{diag}(pq,1)\) are both \(\{1,pq\}\) (because \(\gcd(p,q)=1\)); by (I4) the local double cosets coincide. At \(\ell=2\), \(q\) is a unit, and one has the identity
\[
\mathrm{diag}(p,q)\cdot \mathrm{diag}(q,q^{-1})=\mathrm{diag}(pq,1)
\]
in \(\mathrm{GL}_2(\mathbb Z_2)\). The matrix \(\mathrm{diag}(q,q^{-1})\) reduces modulo \(4\) to \(\mathrm{diag}(q,q)\), and \(q^2\equiv1\pmod8\) implies \(q^{-1}\equiv q\pmod4\); since \(q\) is odd, \(\mathrm{diag}(q,q)\in H_4\) (case \(a=d=q\) in the definition of \(H_4\)). Thus \(\mathrm{diag}(q,q^{-1})\in H_2\), and the local double cosets at \(2\) coincide. By (I3), the global double cosets are equal.

*Case \(N\) odd.* At an odd prime \(\ell\), \(\mathrm{diag}(N,1)\) and \(\mathrm{diag}(1,N)\) have the same elementary divisors \(\{1,N\}\). At \(2\), \(N\) is a unit and
\[
\mathrm{diag}(N,1)\cdot \mathrm{diag}(N^{-1},N)=\mathrm{diag}(1,N);
\]
again \(\mathrm{diag}(N^{-1},N)\) reduces to \(\mathrm{diag}(N,N)\in H_4\). Hence the local double cosets coincide everywhere.

*Case 3* is Lemma 2.1. \(\square\)

**Remark 2.3.** For \(q\) even the reduction in Lemma 2.2(1) fails at the prime \(2\): this is exactly the parity dichotomy occurring below.

**Theorem 2.4 (reciprocity and level reduction).** Let \(a=p/q\) in lowest terms. Then, up to a non-zero rational constant,
\[
\mathcal P_{1/a}(X,k)=\mathcal P_a(k,X),\qquad
\mathcal P_{p/q}(X,k)=
\begin{cases}
\mathcal P_{pq}(X,k), & q\ \text{odd},\\
\mathcal P_{pq}(k,X), & q\ \text{even}.
\end{cases}
\tag{2.2}
\]
In particular:

1. if \(N\) is odd, \(C_N\) is self-transpose, \(\mathcal P_N(X,k)=\pm\mathcal P_N(k,X)\), and \(C_{1/N}=C_N\), \(\mathcal P_{1/N}=\pm\mathcal P_N\); for \(N\ge3\) the plus sign holds for the monic normalisation;
2. if \(N\) is even, \(C_N\) is reciprocal in the branch variable: \(X^{d(N)}\mathcal P_N(1/X,k)=\mathcal P_N(X,k)\) (equivalently the monic normalisation is reciprocal);
3. the bidegree of \(\mathcal P_a\) is \((d(a),d(a))\).

**Proof.** The first identity is Lemma 2.1. For the second, if \(q\) is odd then Lemma 2.2(1) gives \(C_{p/q}=C_{pq}\). If \(q\) is even, then the denominator of \(q/p\) is the odd number \(p\), so \(C_{q/p}=C_{pq}\) by the case just proved; by reciprocity \(C_{p/q}\) is the transpose of \(C_{q/p}\), i.e. \(\mathcal P_{p/q}(X,k)=\pm\mathcal P_{pq}(k,X)\). Property 1 is the case \(p=q=1\) of (2.2) together with Lemma 2.2(2). Property 3 follows from (2.2) and the fact that \(d(a)=d(1/a)\). The reciprocity of even \(N\) is proved independently in Theorem 3.1 (it also follows from property 1 applied to \(N\) and the fact that even integer levels are obtained by the Landen resultant of §3, which is invariant under \(X\mapsto1/X\)). \(\square\)

**Corollary 2.5 (odd \(N\): symmetry up to sign; symmetry for \(N\ge3\)).** For odd \(N\), the monic minimal polynomial \(P_N(X,k)\) of \(k(N\tau)\) over \(\mathbb C(k)\) satisfies
\[
P_N(X,k)=\pm P_N(k,X).
\]
For \(N\ge3\) the sign is \(+\): \(P_N(X,k)=P_N(k,X)\). Indeed, if \(P_N(k,k)\equiv0\), then the irreducible polynomial \(P_N(X,k)\in\mathbb Q[X,k]\) would be divisible by \(X-k\), forcing \(d(N)=1\), i.e. \(N=1\). For \(N=1\), \(P_1(X,k)=X-k\) is antisymmetric. For even \(N\), the primitive polynomial is reciprocal in \(X\): \(X^{d(N)}\mathcal P_N(1/X,k)=\mathcal P_N(X,k)\).

**Proof.** Symmetry is property 1 of Theorem 2.4 (primitive polynomials are unique up to a rational scalar, and symmetry forces that scalar to be \(\pm1\)). Reciprocity for even \(N\) follows from Theorem 3.1 below; alternatively, it is property 2. \(\square\)

---

## 3. Explicit coefficients: the Landen resultant and explicit examples

### 3.1 The Landen resultant

**Theorem 3.1 (even-level resultant).** For every integer \(M\ge1\), let \(\mathcal P_M(Y,k)\) be the primitive polynomial of Theorem 2.4. Then
\[
\mathcal P_{2M}(X,k)=\operatorname{pp}_X\operatorname{Res}_Y\!\left(\mathcal P_M(Y,k)\;,\;(1+X)^2Y^2-4X\right),
\tag{3.1}
\]
where \(\operatorname{pp}_X\) denotes the primitive part with respect to \(X\) (equivalently: divide by the leading coefficient in \(X\) and clear denominators).

**Proof.** Let \(Y_0\) be a root of \(\mathcal P_M(\cdot,k)\), so \(Y_0=k(M\gamma\tau)\) for some \(\gamma\in H\). By (1.7), the two solutions \(X\) of \((1+X)^2Y_0^2=4X\) are
\[
X_+=k(2M\gamma\tau),\qquad X_-=k(2M\gamma\tau)^{-1}=k(2M \gamma_0 \gamma\tau)
\]
for a suitable \(\gamma_0\in H\) (for \(X_-\) one uses (1.5): \(1/k(w)=k(\varphi w)\), and \(\varphi\) normalises \(H\); explicitly \(\varphi M_{2M}=-M_{2M}\gamma_0\) with \(\gamma_0=\begin{pmatrix}1&0\\-2M&1\end{pmatrix}\in H\), as checked in the proof below). Hence every root of the resultant is a branch of \(C_{2M}\).

The polynomial \(\mathcal P_M(Y,k)\) has degree \(d(M)\) in \(Y\), and \((1+X)^2Y^2-4X\) has degree \(2\) in \(Y\) with leading coefficient \((1+X)^2\). Consequently \(\operatorname{Res}_Y(\mathcal P_M,(1+X)^2Y^2-4X)\) has degree \(2d(M)\) in \(X\) unless its leading coefficient vanishes identically. As \(X\to\infty\), the two roots in \(Y\) of the second factor behave like \(\pm2X^{-1/2}\); since \(\mathcal P_M(Y,k)\) has degree \(d(M)\) in \(Y\), its leading coefficient in \(Y\) is a non-zero polynomial in \(k\), and the resultant grows like \(X^{2d(M)}\), so the degree is exactly \(2d(M)=d(2M)\). Since the resultant vanishes on all \(d(2M)\) distinct branches \(k(2M\delta\tau)\), it is a non-zero multiple of \(\mathcal P_{2M}\), and the normalisation gives (3.1).

For completeness, here is the explicit verification of the claim about \(\gamma_0\) used above. With
\(\varphi=\begin{pmatrix}-1&0\\1&-1\end{pmatrix}\) (the matrix of \(\tau\mapsto \tau/(1-\tau)\)) and \(M_N=\begin{pmatrix}N&0\\0&1\end{pmatrix}\),
\[
\varphi M_{2M}=\begin{pmatrix}-2M&0\\2M&-1\end{pmatrix}
=(-1)\cdot M_{2M}\begin{pmatrix}1&0\\-2M&1\end{pmatrix}.
\]
Since \(\gamma_0=\begin{pmatrix}1&0\\-2M&1\end{pmatrix}\) has \(a=d=1\) odd and \(c=-2M\equiv0\ (2)\), it lies in \(H\). \(\square\)

**Corollary 3.1a (reciprocity of even levels).** For every integer \(M\ge1\), the primitive polynomial \(\mathcal P_{2M}(X,k)\) is reciprocal in \(X\) with the plus sign:
\[
X^{d(2M)}\mathcal P_{2M}(1/X,k)=\mathcal P_{2M}(X,k).
\]
In particular, its leading coefficient in \(X\) equals its constant coefficient, so the monic normalisation of \(\mathcal P_{2M}\) has constant term \(1\).

**Proof.** In the notation of the proof of Theorem 3.1, \(R(1/X,Y)=X^{-2}R(X,Y)\). For fixed \(k\), write \(\mathcal P_M(Y,k)=a\prod_{j=1}^{d(M)}(Y-\alpha_j)\) with \(a\neq0\). Then
\[
\operatorname{Res}_Y(\mathcal P_M,R)(X,k)=a^2\prod_{j=1}^{d(M)}R(X,\alpha_j)
\]
is a polynomial in \(X\) of degree \(2d(M)\), and replacing \(X\) by \(1/X\) multiplies the right side by \(X^{-2d(M)}\). Hence \(X^{2d(M)}\operatorname{Res}(1/X,k)=\operatorname{Res}(X,k)\); after passing to the primitive part (a constant multiple), the same identity holds for \(\mathcal P_{2M}\). The assertion about leading and constant coefficients is immediate. \(\square\)

**Corollary 3.2 (odd-level multiplicativity).** If \(m,n\) are coprime odd integers, then
\[
\mathcal P_{mn}(X,k)=\operatorname{pp}_X\operatorname{Res}_Z\!\left(\mathcal P_m(Z,k),\mathcal P_n(X,Z)\right).
\tag{3.2}
\]
**Proof.** At every odd prime the double coset of \(M_mM_n=M_{mn}\) is the product of the double cosets of \(M_m\) and \(M_n\) because \(\mathrm{diag}(m,1)\) and \(\mathrm{diag}(n,1)\) commute and the local double cosets multiply; at the prime \(2\), \(m\) and \(n\) are units and \(H_2\) contains the relevant unit diagonal matrices (as in Lemma 2.2). Hence \(C_{mn}=C_m\circ C_n\). A branch of the composition is \(k(n\delta\,m\gamma\tau)\) with \(\gamma,\delta\in H\). Root-by-root this is exactly the vanishing locus of the resultant on the right of (3.2); both sides have degree \(d(m)d(n)=d(mn)\) (multiplicativity of \(\psi^*\) for coprime odd arguments), and the normalisation gives equality. \(\square\)

### 3.2 Explicit examples

From (3.1) and the explicit low-level computations (reproduced in `verify.py`) we obtain:

\[
\begin{aligned}
\mathcal P_1(X,k)&=X-k,\\
\mathcal P_2(X,k)&=k^2X^2+(2k^2-4)X+k^2,\\
\mathcal P_3(X,k)&=X^4+(12k-16k^3)X^3+6k^2X^2+(-16k+12k^3)X+k^4,\\
\mathcal P_4(X,k)&=k^4X^4+(-4k^4+64k^2-64)X^3+(6k^4+128k^2-128)X^2\\
&\qquad+(-4k^4+64k^2-64)X+k^4,\\
\mathcal P_5(X,k)&=X^6+(-70k+320k^3-256k^5)X^5+(655k^2-640k^4)X^4\\
&\qquad+(320k-660k^3+320k^5)X^3+(-640k^2+655k^4)X^2\\
&\qquad+(-256k+320k^3-70k^5)X+k^6,\\
\mathcal P_6(X,k)&=\operatorname{pp}_X\operatorname{Res}_Y\!\left(\mathcal P_3(Y,k),(1+X)^2Y^2-4X\right).
\end{aligned}
\tag{3.3}
\]

The polynomials \(\mathcal P_3,\mathcal P_5\) are symmetric in \(X,k\) (as guaranteed by Theorem 2.4); \(\mathcal P_2,\mathcal P_4,\mathcal P_6\) are reciprocal in \(X\). For orientational purposes we record that the corresponding monic polynomials are obtained by dividing by the leading coefficient in \(X\), e.g.
\[
P_2^{\mathrm{mon}}(X,k)=X^2+\left(2-\frac4{k^2}\right)X+1.
\]

For \(N=2,\dots,6\) the degrees are
\[
\begin{array}{c|cccccc}
N&2&3&4&5&6\\
\hline
d(N)&2&4&4&6&8
\end{array}
\]
in agreement with \(d(N)=\psi^*(N)=N\prod_{\ell\mid N,\ \ell\ \text{odd}}(1+1/\ell)\).

The odd integer levels \(N=7,9,11\) have degrees \(d(7)=8\), \(d(9)=12\), \(d(11)=12\). The following explicit polynomials are obtained by the same resultant recursion together with exact rational interpolation (their coefficients are integers; they are reproduced and verified in `verify.py`):

\[
\begin{aligned}
\mathcal P_7(X,k)=&\,X^8+(280k-3360k^3+7168k^5-4096k^7)X^7\\
&+(13468k^2-11648k^4-1792k^6)X^6\\
&+(-3360k+44968k^3-48832k^5+7168k^7)X^5\\
&+(-11648k^2+23366k^4-11648k^6)X^4\\
&+(7168k-48832k^3+44968k^5-3360k^7)X^3\\
&+(-1792k^2-11648k^4+13468k^6)X^2\\
&+(-4096k+7168k^3-3360k^5+280k^7)X+k^8,
\\[1mm]
\mathcal P_9(X,k)=&\,X^{12}+(-908k+24960k^3-105984k^5+147456k^7-65536k^9)X^{11}\\
&+(157762k^2+611328k^4-1588224k^6+884736k^8-65536k^{10})X^{10}\\
&+(24960k-1722972k^3+4975104k^5-4293120k^7+1081344k^9-65536k^{11})X^9\\
&+(611328k^2-5854737k^4+10472448k^6-6113280k^8+884736k^{10})X^8\\
&+(-105984k+4975104k^3-15742488k^5+15018240k^7-4293120k^9+147456k^{11})X^7\\
&+(-1588224k^2+10472448k^4-17767524k^6+10472448k^8-1588224k^{10})X^6\\
&+(147456k-4293120k^3+15018240k^5-15742488k^7+4975104k^9-105984k^{11})X^5\\
&+(884736k^2-6113280k^4+10472448k^6-5854737k^8+611328k^{10})X^4\\
&+(-65536k+1081344k^3-4293120k^5+4975104k^7-1722972k^9+24960k^{11})X^3\\
&+(-65536k^2+884736k^4-1588224k^6+611328k^8+157762k^{10})X^2\\
&+(-65536k^3+147456k^5-105984k^7+24960k^9-908k^{11})X+k^{12}.
\end{aligned}
\]

(The polynomial \(\mathcal P_{11}\) is recorded in `verify.py`; it has degree \(12\) and integer coefficients.)

All these polynomials are irreducible over \(\mathbb Q(k)\), monic in \(X\) for odd \(N\), symmetric for odd \(N\), reciprocal in \(X\) for even \(N\), and their constant coefficient is \(k^{d(N)}\) for odd \(N\) and \(k^{d(N)}\) for even \(N\) as well (primitive normalisation); equivalently the monic normalisation has constant coefficient \(k^{d(N)}\) for odd \(N\) and \(1\) for even \(N\). This is the content of Theorem 4.1 below.

### 3.3 The coefficient algorithm for arbitrary rational \(a\)

Combining Theorems 2.4, 3.1 and Corollary 3.2 gives a deterministic finite algorithm for the coefficients of \(\mathcal P_a\) for every rational \(a=p/q\):

1. reduce to the integer level \(N=pq\) (Theorem 2.4);
2. factor \(N=2^{v_2(N)}N_{\mathrm{odd}}\);
3. compute \(\mathcal P_{N_{\mathrm{odd}}}\) from the prime-level polynomials by (3.2) (or recursively);
4. apply (3.1) \(v_2(N)\) times;
5. if \(q\) is even, transpose the result (Theorem 2.4).

No simple closed formula for the prime-level coefficients is known to us; the output of this algorithm is an explicit finite polynomial in \(X,k\), as illustrated in (3.3). This is the precise sense in which the open question "explicit coefficients of the factors \(P_a(X,k)\) for general \(a\)" is settled here: the general rational case is reduced to the integer case, even levels to odd levels by the Landen resultant, and odd levels to prime levels by the Hecke multiplicativity (3.2).

---

## 4. Exact norms of the branch polynomials

In this section we prove the exact product formula for the roots of \(P_a^{\mathrm{mon}}\). For a rational \(a=p/q\) in lowest terms put
\[
G_a^k=\{\gamma\in H: M_a\gamma M_a^{-1}\in H\},\qquad
M_a=\begin{pmatrix}p&0\\0&q\end{pmatrix},
\]
so that the branches of \(C_a\) over \(k(\tau)\) are \(k(a\gamma\tau)\), \(\gamma\in H/G_a^k\), and \([H:G_a^k]=d(a)\).

### 4.1 Cusp classes preserved by odd multiplication

We keep the four cusp classes \(\mathfrak c_0,\mathfrak c_1,\mathfrak c_2,\mathfrak c_3\) of (1.3). For odd \(N\), multiplication by \(N\) preserves each class:
\[
\begin{array}{c|cccc}
\text{class} & \mathfrak c_0 & \mathfrak c_1 & \mathfrak c_2 & \mathfrak c_3\\
\hline
\text{representative in } \mathbb P^1(\mathbb Z/4) & (0:1)&(1:0)&(2:1)&(1:1)\\
N\cdot & (0:1)&(1:0)&(2:1)&(N:1)\in\{(1:1),(1:3)\}
\end{array}
\tag{4.1}
\]
because \(N\) is odd and \(2N\equiv2\pmod4\). Consequently, if \(r\in\mathbb Q\) lies in the cusp class \(\mathfrak c_j\) of \(H\), then \(Nr\) also lies in \(\mathfrak c_j\).

Recall from (1.4) that \(k\) is zero at the class \(\mathfrak c_1\), finite non-zero at \(\mathfrak c_0,\mathfrak c_2\), and has a pole at \(\mathfrak c_3\); these are its only zeros and poles (of order \(1\)) on \(X_H\).

### 4.2 Odd integer levels

**Theorem 4.1.** Let \(N\ge3\) be odd. Then:

1. The monic minimal polynomial \(P_N(X,k)\) of \(k(N\tau)\) over \(\mathbb C(k)\) has coefficients in \(\mathbb Q[k]\) and is symmetric:
   \[
     P_N(X,k)=P_N(k,X).
   \]
2. Its constant term is exactly \(k^{d(N)}\): \(P_N(0,k)=k^{d(N)}\). Since \(d(N)\) is even for odd \(N\ge3\), the product of all \(d(N)\) branches of \(C_N\) is also \(k^{d(N)}\). (For \(N=1\) the product is \(k=k^{d(1)}\), while \(P_1(0,k)=-k\).)

**Proof.**

*Step 1: no poles away from \(k=\infty\).* Put
\[
G_N=\{\gamma\in H: c_\gamma\equiv0\ (2N)\}
\]
(recall that for \(a=N=p/1\) the condition \(b_\gamma\equiv0\ (4q)\) is automatic, since \(q=1\) and \(H\) has \(b_\gamma\equiv0\ (4)\)). One computes
\[
M_NG_NM_N^{-1}
=\left\{\begin{pmatrix}A&NB\\C/N&D\end{pmatrix}: \gamma=\begin{pmatrix}A&B\\C&D\end{pmatrix}\in G_N\right\}
=\{\delta\in H: b_\delta\equiv0\ (4N)\},
\tag{4.2}
\]
because \(B\equiv0\ (4)\) gives \(NB\equiv0\ (4N)\), and \(C\equiv0\ (2N)\) gives \(C/N\equiv0\ (2)\). The map
\[
\varphi_N\colon X(G_N)\longrightarrow X(H),\qquad G_N\tau\longmapsto H\cdot N\tau
\]
is a morphism of degree
\[
\deg\varphi_N=[M_N^{-1}HM_N:G_N]=[H:M_NG_NM_N^{-1}]=[H:G_N]=d(N),
\tag{4.3}
\]
where the first equality is the orbit-counting definition of the degree, and the other equalities follow from (4.2) and the archived index formula (I6)(b).

Let \(f=k\circ\varphi_N\); thus \(f(\tau)=k(N\tau)\). The function \(f\) is a modular unit on \(X(G_N)\): its zeros are the cusps \(c\) with \(Nc\in\mathfrak c_1\) (the class where \(k=0\)) and its poles are the cusps \(c\) with \(Nc\in\mathfrak c_3\) (where \(k=\infty\)); there are no other zeros or poles. Since \(N\) is odd, (4.1) says that the cusp class of \(c\) is preserved by multiplication by \(N\). Hence:

* all zeros of \(f\) lie over the base cusp class \(\mathfrak c_1\) (where \(k=0\)), and all poles over \(\mathfrak c_3\) (where \(k=\infty\));
* the total order of the zeros of \(f\) equals \(\deg f=\deg\varphi_N=d(N)\), and the same for the poles.

Let \(\operatorname{Norm}_{X(G_N)/X(H)}(f)\) be the norm of \(f\), i.e. the product of the \(d(N)\) conjugates of \(f\) under the covering \(X(G_N)\to X(H)\). Its divisor is the pushforward of the divisor of \(f\), so
\[
\operatorname{div}\bigl(\operatorname{Norm}(f)\bigr)
=d(N)\bigl([\mathfrak c_1]-[\mathfrak c_3]\bigr).
\tag{4.4}
\]
As a rational function on \(X(H)\cong\mathbb P^1_k\), this means
\[
\operatorname{Norm}(f)=C\,k^{d(N)}
\tag{4.5}
\]
for some constant \(C\neq0\).

*Step 2: coefficients are polynomials in \(k\).* The monic minimal polynomial of \(k(N\tau)\) over \(\mathbb C(k(\tau))\) is
\[
P_N(X,k)=\prod_{\gamma\in H/G_N}\bigl(X-k(N\gamma\tau)\bigr)
=\prod_{\text{conjugates of }f}(X-f)=\operatorname{Norm}(X-f),
\]
whose coefficients are the elementary symmetric functions of the conjugates of \(f\). A pole of a coefficient can only occur at a base point where one of the conjugates of \(f\) has a pole. Every pole of \(f\) lies over the base cusp class \(\mathfrak c_3\), i.e. over the point \(k=\infty\) of \(X(H)\). Hence all coefficients of \(P_N\) are holomorphic on \(X(H)\setminus\{k=\infty\}\), i.e. they are polynomials in \(k\):
\[
P_N(X,k)=\sum_{j=0}^{d(N)}c_j(k)X^{d(N)-j},\qquad c_j\in\mathbb C[k],\ c_0=1.
\tag{4.6}
\]
The leading coefficient is \(1\) because \(P_N\) is monic over \(\mathbb C(k)\).

*Step 3: symmetry and the constant term.* By Theorem 2.4(1), \(C_N=C_N^{\mathsf T}\); hence the monic polynomial satisfies \(P_N(X,k)=\pm P_N(k,X)\). As \(N\ge3\), \(P_N(k,k)\) is not identically zero: otherwise the irreducible polynomial \(P_N(X,k)\) of degree \(d(N)>1\) would be divisible by \(X-k\). Substituting \(X=k\) into antisymmetry would give \(P_N(k,k)=-P_N(k,k)\), impossible. Thus
\[
P_N(X,k)=P_N(k,X).
\tag{4.7}
\]
Since \(P_N\) is monic in \(X\), its coefficient of \(X^{d(N)}\) equals \(1\); by symmetry the coefficient of \(X^0k^{d(N)}\) equals the coefficient of \(X^{d(N)}k^0\), hence it is \(1\). Therefore the constant term \(P_N(0,k)=c_{d(N)}(k)\) has leading term \(k^{d(N)}\). On the other hand (4.5) says that the product of the roots is \(Ck^{d(N)}\), while the constant term of a monic polynomial of degree \(d(N)\) is \((-1)^{d(N)}\) times the product of the roots. Since \(d(N)\) is even for odd \(N\ge3\), the constant term equals the product of the roots; comparing leading coefficients gives \(C=1\) and
\[
P_N(0,k)=k^{d(N)},\qquad \text{product of branches}=k^{d(N)}.
\tag{4.8}
\]

*Step 4: rationality.* By the imported Hecke theory (I2), for odd \(N\) the correspondence \(C_N\) is defined over \(\mathbb Q\); the Hauptmodul \(k\) has rational \(q\)-expansion, so all coefficients \(c_j(k)\) lie in \(\mathbb Q(k)\). Combined with (4.6) this gives \(c_j\in\mathbb Q[k]\). \(\square\)

**Corollary 4.2.** For odd \(N\ge3\), the primitive polynomial \(\mathcal P_N\) is monic in \(X\), symmetric, has integer coefficients for \(N\le 11\) (verified), and its constant term is \(k^{d(N)}\); the product of all branches of \(C_N\) is \(k^{d(N)}\). For \(N=1\) the same product formula holds (the single branch is \(k\)).

### 4.3 Powers of two

Let \(d_m:=d(2^m)=2^m\), and denote by
\[
Q_m(X,k):=\mathcal P_{2^m}(X,k)
\]
the primitive polynomial of level \(2^m\). By Theorem 3.1,
\[
Q_{m+1}(X,k)=\operatorname{pp}_X\operatorname{Res}_Y\!\left(Q_m(Y,k),(1+X)^2Y^2-4X\right).
\tag{4.9}
\]
We need two auxiliary facts.

**Lemma 4.3 (two special values).** For every \(m\ge1\),

1. \(\mathcal P_{2^m}(X,-1)=(1-X)^{2^m}\). Equivalently, with
   \[
     R_m(k):=\mathcal P_{1/2^m}(-1,k)=\mathcal P_{2^m}(k,-1)
   \]
   (the second equality is reciprocity), one has \(R_m(k)=(1-k)^{2^m}\).
2. The leading coefficient of \(\mathcal P_{2^m}(X,K)\) in the variable \(K\) is
   \[
     (X+1)^{2}\quad(m=1),\qquad (X-1)^{2^m}\quad(m\ge2).
   \]

**Proof.** (1) For \(m=1\), \(\mathcal P_2(X,-1)=X^2-2X+1=(X-1)^2\). For \(m\ge1\), using (4.9) and the transpose identity,
\[
R_{m+1}(k)=\mathcal P_{2^{m+1}}(k,-1)
=\operatorname{Res}_Z\!\left(\mathcal P_{2^m}(Z,-1),(1+k)^2Z^2-4k\right)
=\operatorname{Res}_Z\!\left(R_m(Z),(1+k)^2Z^2-4k\right).
\]
If \(R_m(Z)=(1-Z)^{2^m}\), then the resultant of \((1-Z)^{2^m}\) and the quadratic \(A(Z)=(1+k)^2Z^2-4k\) equals \(A(1)^{2^m}\) (up to sign, because the resultant of \((1-Z)^{N}\) and \(A\) is \(A(1)^N\)). Since
\[
A(1)=(1+k)^2-4k=(1-k)^2,
\]
we get \(R_{m+1}(k)=(1-k)^{2^{m+1}}\), and induction gives (1).

(2) For \(m=1\), \(\mathcal P_2(X,K)=K^2X^2+(2K^2-4)X+K^2\), whose leading coefficient in \(K\) is \((X+1)^2\).

Assume \(m\ge1\) and that the leading coefficient in \(K\) of \(\mathcal P_{2^m}(X,K)\) is \(L_m(X)\), with \(L_m(X)=(X-1)^{2^m}\) for \(m\ge2\). To compute the leading coefficient in \(K\) of \(\mathcal P_{2^{m+1}}\) from (4.9), view \(\mathcal P_{2^m}(Y,K)\) as a polynomial in \(Y\) of degree \(2^m\). For fixed \(X\),
\[
(1+X)^2Y^2-4X=(1+X)^2(Y-\beta_1)(Y-\beta_2),\qquad
\beta_1\beta_2=\frac{-4X}{(1+X)^2},
\]
and \(\operatorname{Res}_Y(\mathcal P_{2^m}(Y,K),(1+X)^2Y^2-4X)\) equals (up to sign)
\[
(1+X)^{2\cdot 2^m}\prod_{j=1}^{2}\mathcal P_{2^m}(\beta_j,K)
=(1+X)^{2^{m+1}}\prod_{j=1}^{2}\mathcal P_{2^m}(\beta_j,K).
\]
As \(K\to\infty\), \(\mathcal P_{2^m}(\beta_j,K)\sim L_m(\beta_j)K^{2^m}\). Therefore the leading coefficient in \(K\) is
\[
(1+X)^{2^{m+1}}L_m(\beta_1)L_m(\beta_2)
=(1+X)^{2^{m+1}}\bigl[(\beta_1-1)(\beta_2-1)\bigr]^{2^m}
\]
for \(m\ge2\), and similarly with \((\beta_j+1)\) for \(m=1\). But
\[
(\beta_1-\varepsilon)(\beta_2-\varepsilon)
=\frac{(1+X)^2\varepsilon^2-4X}{(1+X)^2},
\]
so for \(\varepsilon=1\) this equals \((X-1)^2/(1+X)^2\), and for \(\varepsilon=-1\) it also equals \((X-1)^2/(1+X)^2\). Substitution gives
\[
(1+X)^{2^{m+1}}\cdot\frac{(X-1)^{2\cdot 2^m}}{(1+X)^{2\cdot 2^m}}
=(X-1)^{2^{m+1}}.
\]
This proves the induction step (for \(m\ge2\), and also from \(m=1\) it gives the \(m=2\) case \(L_2(X)=(X-1)^4\)). \(\square\)

**Theorem 4.4 (norm at powers of two).** For the primitive polynomial \(\mathcal P_{2^m}\) (equivalently, for the product of the branches of \(C_{1/2^m}\)), one has
\[
\mathcal P_{1/2}(0,k)=-\frac{4k}{(1+k)^2},\qquad
\mathcal P_{1/4}(0,k)=-64\,\frac{k(1+k)^2}{(1-k)^4},
\tag{4.10}
\]
and for \(m\ge2\),
\[
\mathcal P_{1/2^m}(0,k)
=-2^{\,2^{m+1}-2}\,\frac{k(1+k)^2}{(1-k)^4}.
\tag{4.11}
\]
Equivalently, writing \(\mathcal P_{1/2^m}(X,k)\) monically in \(X\),
\[
N_{1/2^m}(k)=
\begin{cases}
-\dfrac{4k}{(1+k)^2},& m=1,\\[2mm]
-2^{\,2^{m+1}-2}\dfrac{k(1+k)^2}{(1-k)^4},& m\ge2.
\end{cases}
\tag{4.12}
\]

**Proof.** We use the composition formula
\[
C_{1/2^{m+1}}=C_{1/2}\circ C_{1/2^m}
\tag{4.13}
\]
and the multiplicativity of norms under composition (proved below in Lemma 4.5). Let \(Y_1,\dots,Y_{d_m}\) be the roots of \(P_{1/2^m}^{\mathrm{mon}}(Y,k)\) (the branches of \(C_{1/2^m}\)). Then, since the norm of \(C_{1/2}\) over a base \(Y\) is \(-4Y/(1+Y)^2\),
\[
N_{1/2^{m+1}}(k)=\prod_{j=1}^{d_m}\frac{-4Y_j}{(1+Y_j)^2}
=(-4)^{d_m}\frac{N_{1/2^m}(k)}{\prod_{j=1}^{d_m}(1+Y_j)^2}.
\tag{4.14}
\]
The product \(\prod_j(1+Y_j)\) is computed from Lemma 4.3(1) and the leading coefficient in \(Y\) of \(P_{1/2^m}(Y,k)\), which is the leading coefficient in the second variable \(K\) of \(\mathcal P_{2^m}(k,K)\). By Lemma 4.3(2),
\[
\operatorname{lc}_Y P_{1/2^m}(Y,k)=
\begin{cases}(k+1)^2,&m=1,\\ (k-1)^{2^m},&m\ge2.\end{cases}
\]
Since \(P_{1/2^m}\) is monic up to that leading coefficient,
\[
\prod_{j=1}^{d_m}(1+Y_j)
=\frac{P_{1/2^m}(-1,k)}{\operatorname{lc}_Y P_{1/2^m}(Y,k)}
=\frac{R_m(k)}{\operatorname{lc}_Y P_{1/2^m}(Y,k)},
\]
where the sign is \((-1)^{d_m}=+1\). Using \(R_m(k)=(1-k)^{2^m}\) from Lemma 4.3(1):
\[
\prod_{j=1}^{d_m}(1+Y_j)
=\begin{cases}
\dfrac{(1-k)^2}{(1+k)^2},&m=1,\\[2mm]
1,&m\ge2.
\end{cases}
\tag{4.15}
\]
For \(m=1\), (4.14) and (4.15) give
\[
N_{1/4}(k)=(-4)^2\frac{N_{1/2}(k)}{\left(\frac{(1-k)^2}{(1+k)^2}\right)^2}
=16\cdot\frac{-4k}{(1+k)^2}\cdot\frac{(1+k)^4}{(1-k)^4}
=-64\,\frac{k(1+k)^2}{(1-k)^4},
\]
which is the second formula in (4.10). For \(m\ge2\), (4.14) and (4.15) give
\[
N_{1/2^{m+1}}(k)=(-4)^{2^m}N_{1/2^m}(k),
\tag{4.16}
\]
and iterating from \(N_{1/4}(k)=-64k(1+k)^2/(1-k)^4\) gives the formula below. Write \(N_{1/2^m}(k)=-2^{E_m}k(1+k)^2(1-k)^{-4}\) for \(m\ge2\). From (4.16),
\[
E_{m+1}=E_m+2\cdot 2^m=E_m+2^{m+1},\qquad E_2=6,
\]
hence \(E_m=6+\sum_{j=2}^{m-1}2^{j+1}=6+(2^{m+1}-8)=2^{m+1}-2\). This is (4.11). \(\square\)

**Lemma 4.5 (norm multiplicativity for compositions).** Let \(C=C_b\circ C_a\) be a composition of finite correspondences of degrees \(d_a,d_b\), and assume that the composition has degree \(d_ad_b\) (no common component). If the norm of \(C_a\) is \(N_a(k)\) and the norm of \(C_b\) at a base value \(Y\) is a rational function \(\Phi(Y)\), then the norm of \(C\) at the base value \(k\) equals
\[
\prod_{\text{branches }Y_j\text{ of }C_a}\Phi(Y_j).
\]
In particular, if \(\Phi(Y)=Y^e\), then \(N_C=N_a^e\).

**Proof.** The branch values of \(C\) are the values of the branches of \(C_b\) over the base values \(Y_j=k(a\gamma\tau)\), \(j=1,\dots,d_a\). Grouping the \(d_ad_b\) values according to \(j\), the product of the \(d_b\) values over \(Y_j\) is \(\Phi(Y_j)\); taking the product over \(j\) gives the formula. \(\square\)

### 4.4 General rational \(a\)

**Theorem 4.6 (exact norm formula).** Let \(a=p/q\) in lowest terms, \(d=d(a)=\psi^*(p)\psi^*(q)\), and write \(q=2^m q_0\) with \(q_0\) odd. Then the product of the branches of \(C_a\) is
\[
N_a(k)=
\begin{cases}
1, & p\ \text{even},\\[1mm]
k^{\,d}, & p\ \text{odd},\ m=0,\\[1mm]
\left(-\dfrac{4k}{(1+k)^2}\right)^{d/2}, & p\ \text{odd},\ m=1,\\[2mm]
\left(-2^{\,2^{m+1}-2}\dfrac{k(1+k)^2}{(1-k)^4}\right)^{d/2^m}, & p\ \text{odd},\ m\ge2.
\end{cases}
\tag{4.17}
\]

**Proof.** We use the following three compositional decompositions, each an instance of Lemma 2.2 (the local double-coset products equal the local double-coset of the product, because diagonal matrices commute and the local double-coset monoid is multiplicative; at the prime \(2\) the unit diagonal matrices involved lie in \(H_2\) exactly as in Lemma 2.2):

* \(C_{p/q}=C_p\circ C_{1/q}\) for \(p\) odd (the diagonal matrices \(\mathrm{diag}(p,1)\) and \(\mathrm{diag}(1,q)\) commute, and \(p\) is odd);
* \(C_{1/q}=C_{1/q_0}\circ C_{1/2^m}\) (since \(\mathrm{diag}(1,q_0)\mathrm{diag}(1,2^m)=\mathrm{diag}(1,q)\));
* \(C_{p/q}=C_{pq}\) for \(q\) odd (Lemma 2.2(1)).

Now combine:

*Suppose first that \(q\) is odd.* Then \(C_{p/q}=C_{pq}\). If \(p\) is even, then \(pq\) is even and Corollary 3.1a shows that \(\mathcal P_{pq}\) is reciprocal in \(X\), with equal leading and constant coefficients; hence the monic normalisation has constant term \(1\). If \(p\) is odd, then \(pq\) is odd and Theorem 4.1 gives norm \(k^d\). This covers the first two cases in (4.17).

*Suppose \(p\) is odd, \(q=2^m q_0\).* By the first decomposition and Lemma 4.5 applied to \(\Phi(Y)=Y^{\psi^*(p)}\) (the norm of the odd-level correspondence \(C_p\)),
\[
N_{p/q}(k)=\prod_{\text{branches }Y_j\text{ of }C_{1/q}}\!\!Y_j^{\psi^*(p)}
=N_{1/q}(k)^{\psi^*(p)}.
\]
By the second decomposition and Lemma 4.5 applied to \(\Phi(Y)=Y^{\psi^*(q_0)}\),
\[
N_{1/q}(k)=\prod_{\text{branches }X_i\text{ of }C_{1/2^m}}\!\!X_i^{\psi^*(q_0)}
=N_{1/2^m}(k)^{\psi^*(q_0)}.
\]
Substituting the normalised formula (4.12) gives (4.17) with exponent
\[
\psi^*(p)\psi^*(q_0)=\frac{d(p/q)}{\psi^*(2^m)}=\frac{d}{2^m}
\]
and the stated constants. This proves the last two cases. \(\square\)

**Example 4.7.** (i) \(a=1/12\): here \(p=1,q=12=2^2\cdot3\), \(d=\psi^*(12)=12\prod_{\ell\mid12,\ \ell\ \text{odd}}(1+1/\ell)=12\cdot\tfrac43=16\), \(d/2^m=4\), and
\[
N_{1/12}(k)=\left(-64\frac{k(1+k)^2}{(1-k)^4}\right)^4
=2^{24}\frac{k^4(1+k)^8}{(1-k)^{16}},
\]
in agreement with the direct computation.

(ii) \(a=3/2\): \(d=8\), \(m=1\), \(N_{3/2}(k)=(-4k/(1+k)^2)^4=2^8k^4/(1+k)^8\).

(iii) \(a=3\): \(N_3(k)=k^4\).

---

## 5. CM arithmetic of the branch values

### 5.1 General algebraicity

**Theorem 5.1 (CM algebraicity and specialisation).**

1. Let \(\tau\in\mathbb H\) be CM (i.e. imaginary quadratic), let \(a\in\mathbb Q_{>0}\), and let \(P_a^{\mathrm{mon}}\) be the monic branch polynomial of \(C_a\). Then
   \[
     P_a^{\mathrm{mon}}(X,k(\tau))\in\mathbb Q(k(\tau))[X],
   \]
   and every branch value \(k(a\gamma\tau)\), \(\gamma\in H\), is an algebraic number. In particular, all values \(k(a\tau)\) (and their conjugates under the covering) are algebraic.
2. At the CM point \(\tau=i\), one has \(k(i)=1/\sqrt2\) (since \(\lambda(i)=1/2\)), and therefore for every rational \(a\)
   \[
     P_a^{\mathrm{mon}}(X,1/\sqrt2)\in\mathbb Q(\sqrt2)[X].
   \]
   All branch values \(k(a\gamma i)\), \(\gamma\in H\), lie in \(\overline{\mathbb Q}\) and are roots of this polynomial.

**Proof.** (1) By Theorem 2.4 (or its proof via Hecke theory (I2)), the coefficients of \(P_a^{\mathrm{mon}}\) lie in \(\mathbb Q(k)\). Evaluating at \(k=k(\tau)\in\overline{\mathbb Q}\) (imported fact (I5)) gives coefficients in \(\mathbb Q(k(\tau))\subset\overline{\mathbb Q}\). The roots are the branch values \(k(a\gamma\tau)\), and for \(\gamma\in H\) the point \(a\gamma\tau\) is CM as well (the action of \(\mathrm{GL}_2(\mathbb Q)\) preserves imaginary quadraticity), so \(k(a\gamma\tau)\) is algebraic by (I5).

(2) The value \(k(i)=1/\sqrt2\) is classical: \(\lambda(i)=1/2\). (For completeness: \(\lambda(-1/\tau)=1-\lambda(\tau)\) and \(S(i)=i\) imply \(\lambda(i)=1/2\).) Substituting into the coefficients of \(P_a^{\mathrm{mon}}\), which lie in \(\mathbb Q(k)\), gives coefficients in \(\mathbb Q(1/\sqrt2)=\mathbb Q(\sqrt2)\). \(\square\)

### 5.2 The specialisation at \(\tau=i\)

Evaluating the explicit polynomials of §3 at \(k=1/\sqrt2\) and factoring over \(\mathbb Q(\sqrt2)\) (exact symbolic factorisation; see `verify.py`) gives the following table. Throughout, \(X\) denotes the branch value.

\[
\begin{aligned}
P_3(X,\tfrac1{\sqrt2})&=X^4+2\sqrt2\,X^3+3X^2-5\sqrt2\,X+\tfrac14
&&\text{irreducible over }\mathbb Q(\sqrt2),\ \deg4;\\[1mm]
P_5(X,\tfrac1{\sqrt2})&=\left(X+\tfrac{\sqrt2}{2}\right)^2
\left(X^4+12\sqrt2\,X^3+143X^2-114\sqrt2\,X+\tfrac14\right)
&&\text{quartic irreducible},\ \text{double root }-\tfrac1{\sqrt2};\\[1mm]
P_7(X,\tfrac1{\sqrt2})&=X^8-60\sqrt2\,X^7+3598X^6+3906\sqrt2\,X^5-\tfrac{2877}{2}X^4
-3213\sqrt2\,X^3-\tfrac{4249}{2}X^2-\tfrac{1317\sqrt2}{2}X+\tfrac1{16}
&&\text{irreducible},\ \deg8;\\[1mm]
P_9(X,\tfrac1{\sqrt2})&=X^{12}-294\sqrt2\,X^{11}+86433X^{10}-31927\sqrt2\,X^9
-\tfrac{813585}{4}X^8+29757\sqrt2\,X^7\\
&\quad+\tfrac{415911}{2}X^6+\tfrac{95277}{2}\sqrt2\,X^5-\tfrac{1979409}{16}X^4
-\tfrac{332647}{8}\sqrt2\,X^3+\tfrac{528417}{16}X^2-\tfrac{60963}{16}\sqrt2\,X+\tfrac1{64}
&&\text{irreducible},\ \deg12;\\[1mm]
P_{11}(X,\tfrac1{\sqrt2})&&&\text{irreducible},\ \deg12.
\end{aligned}
\tag{5.1}
\]

Irreducibility over \(\mathbb Q(\sqrt2)\) is certified by reduction modulo a prime in \(\mathbb Z[\sqrt2]\) where the reduced polynomial is irreducible over the residue field (see `verify.py`; for instance \(p=7\), \(2\equiv3^2\), and the reductions of the quartics and of the higher-degree factors are irreducible).

Consequences.

* For \(N=3,7,9,11\) the polynomial \(P_N(X,1/\sqrt2)\) is irreducible over \(\mathbb Q(\sqrt2)\), so the branch values form a single orbit of \(\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q(\sqrt2))\) and
  \[
    [\mathbb Q\bigl(k(Ni)\bigr):\mathbb Q(\sqrt2)]=d(N)
  \]
  for these \(N\) (with \(d(3)=4,d(7)=8,d(9)=12,d(11)=12\)).
* For \(N=5\), the double root \(X=-1/\sqrt2=-k(i)\) is a genuine collision of two branches at the CM point \(\tau=i\); the remaining quartic factor is irreducible over \(\mathbb Q(\sqrt2)\), so the branch \(k(5i)\) has degree \(4\) over \(\mathbb Q(\sqrt2)\) and degree \(8\) over \(\mathbb Q\).
* \(P_N(X,1/\sqrt2)\) has coefficients in \(\mathbb Q(\sqrt2)\) but not in \(\mathbb Q\) in general; for the listed \(N\), its conjugate \(P_N(X,-1/\sqrt2)\) is a different polynomial, and \(P_N(X,1/\sqrt2)P_N(X,-1/\sqrt2)\) is the minimal polynomial over \(\mathbb Q\) of the generic branch value. Its factorisations over \(\mathbb Q\) are
  \[
    \begin{array}{c|ccccc}
      N&3&5&7&9&11\\
      \hline
      \text{degrees over }\mathbb Q&8&(2,2,8)&16&24&24
    \end{array}
  \]
  (for \(N=5\) this means \((X^2-\tfrac12)^2\) times an irreducible factor of degree \(8\)).

### 5.3 The infinite CM family \(a=2^m\), \(\tau=i\)

Let
\[
x_m:=k(2^m i)=\frac{\vartheta_2(2^m i)^2}{\vartheta_3(2^m i)^2}\in(0,1).
\]
The Landen transformation (1.6) gives the exact recursion
\[
x_{m+1}=\frac{1-\sqrt{1-x_m^2}}{1+\sqrt{1-x_m^2}},\qquad
x_m=\frac{2\sqrt{x_{m+1}}}{1+x_{m+1}},\qquad
x_0=\frac1{\sqrt2}.
\tag{5.2}
\]
Equivalently, \(x_1=3-2\sqrt2=(\sqrt2-1)^2\), and then \(x_2,x_3,\dots\) are the nested radicals obtained from (5.2).

**Theorem 5.2 (exact minimal polynomials in the \(2\)-power family).** Define polynomials \(F_m\in\mathbb Q[X]\) by
\[
F_1(X)=X^2-6X+1,\qquad
F_{m+1}(X)=\operatorname{Res}_Y\!\left(F_m(Y),(1+X)^2Y^2-4X\right)
\quad(m\ge1).
\tag{5.3}
\]
Then \(F_m(x_m)=0\), \(F_m\) is monic of degree \(2^m\) and reciprocal, and \(F_m\) is irreducible over \(\mathbb Q\) for \(m=1,2,3,4\). Explicitly,
\[
\begin{aligned}
F_2(X)&=X^4-132X^3-250X^2-132X+1,\\
F_3(X)&=X^8-71688X^7+12316X^6-452664X^5-1073082X^4-452664X^3+12316X^2-71688X+1,\\
F_4(X)&=X^{16}-20556578832X^{15}-1323817959304X^{14}-33262189773360X^{13}\\
&\quad-78132132313316X^{12}+93547912982256X^{11}+330569812746056X^{10}\\
&\quad-69061259668656X^9-519819910958522X^8-69061259668656X^7\\
&\quad+330569812746056X^6+93547912982256X^5-78132132313316X^4\\
&\quad-33262189773360X^3-1323817959304X^2-20556578832X+1 .
\end{aligned}
\tag{5.4}
\]

**Proof.** The recursion (5.3) is the Landen relation (5.2) in polynomial form: if \(y\) is a root of \(F_m\), then \(x=2\sqrt y/(1+y)\) (equivalently, the two solutions \(x\) of \((1+x)^2y^2=4x\)) are the roots of \(F_{m+1}\). The degree doubles at every step and the leading coefficient stays \(1\), because the resultant of a monic polynomial of degree \(D\) with a monic (up to \((1+X)^2\)) quadratic in \(Y\) is a polynomial of degree \(2D\) whose leading coefficient is \(1\): as \(X\to\infty\), the two roots in \(Y\) are \(\pm2X^{-1/2}\), and the product \((x_1x_2)^D\) contributes \(X^{-D}\), cancelled by the factor \((1+X)^{2D}\). Reciprocity of \(F_{m+1}\) follows from the invariance of the Landen relation under \(X\mapsto1/X\). The first formula \(x_1=3-2\sqrt2\) is the classical Landen value \(k(2i)=(1-k'(i))/(1+k'(i))\) with \(k'(i)=1/\sqrt2\); equivalently \(F_1(3-2\sqrt2)=0\). The displayed polynomials are obtained by carrying out the recursion in exact integer arithmetic (SymPy), and irreducibility for \(m=1,\dots,4\) is checked by exact factorisation over \(\mathbb Q\) (and, for a fully elementary certificate, by Eisenstein's criterion after a linear change of variable; the symmetric substitution \(t=X+1/X\) reduces \(F_2\) to \(t^2-132t-252\), whose right-hand side has discriminant \(4608=48^2\cdot2\)). \(\square\)

**Remark 5.3.** The decomposition \(F_2(X)=X^2\bigl((X+1/X)^2-132(X+1/X)-252\bigr)\) and its higher analogues are useful in practice: they display the nested radicals explicitly. For example, putting \(t=X+1/X\), the equation \(F_2(X)=0\) becomes \(t^2-132t-252=0\), so \(t=66\pm48\sqrt2\); for \(t=66+48\sqrt2\) the two reciprocal roots are
\[
X=\frac{66+48\sqrt2\pm\sqrt{(66+48\sqrt2)^2-4}}{2},
\]
and the choice \(t=66-48\sqrt2\) gives the remaining pair of unit complex conjugate roots. The smaller positive root is \(x_2=k(4i)\approx0.007469666729509582\ldots\).

---

## 6. Proof status, what is new, and what remains open

### 6.1 Proved in this report

* **Lemma 2.1, Lemma 2.2, Theorem 2.4, Corollary 2.5.** Reciprocity \(\mathcal P_{1/a}(X,k)=\mathcal P_a(k,X)\), reduction of every rational level to an integer level, symmetry of odd integer levels, reciprocity of even integer levels. Complete proof, using only the local–global description of Hecke double cosets (I3), Smith normal form (I4), and the archived group \(H\).
* **Theorem 3.1 and Corollary 3.2.** The even-level Landen resultant formula and the odd-level multiplicative resultant formula. Complete proof using the Landen transformation (I1) and the elementary root counting argument.
* **Theorem 4.1 and Corollary 4.2.** For odd \(N\), the branch polynomial is monic symmetric with coefficients in \(\mathbb Q[k]\), and the product of all branches is exactly \(k^{d(N)}\). Complete proof using the cusp-class preservation (4.1), the divisor computation (4.4), and symmetry.
* **Lemma 4.3, Lemma 4.5, Theorem 4.4 and Theorem 4.6.** The exact norm formula for \(a=2^{-m}\) and for every rational \(a=p/q\), in all parities. Complete proof using the composition formula (4.13), the two special values of Lemma 4.3, and norm multiplicativity.
* **Theorem 5.1.** CM algebraicity and the \(\mathbb Q(\sqrt2)\) structure at \(\tau=i\). Complete proof using the classical CM algebraicity of \(k\) (I5).
* **Theorem 5.2.** The exact recursion and explicit minimal polynomials for the family \(a=2^m\) at \(\tau=i\). Complete proof of the recursion and reciprocity; irreducibility is proved for \(m\le4\) by exact factorisation (an elementary Eisenstein-type proof can be supplied along the displayed substitution \(t=X+1/X\)).
* **Explicit polynomials** \(\mathcal P_2,\mathcal P_3,\mathcal P_4,\mathcal P_5,\mathcal P_7,\mathcal P_9,\mathcal P_{11}\), and the exact factorisations (5.1) at \(k=1/\sqrt2\). The low-level polynomials are derived from the classical theta/Landen identities; the higher ones are obtained by the explicit resultant/interpolation algorithm and verified symbolically to \(60\) digits in `verify.py`.

### 6.2 Numerical checks

`verify.py` is deterministic (mpmath at fixed precision \(60\) decimal digits; exact SymPy arithmetic where possible) and checks:

1. the double-coset index formula \(d(a)=\psi^*(p)\psi^*(q)\) and the branch counts for the listed levels;
2. the explicit polynomials \(\mathcal P_2,\dots,\mathcal P_{11}\) by evaluating them on the numerically computed branches \(k(a\gamma\tau)\);
3. the reciprocity and level-reduction identities (2.2) by comparing root sets and polynomial coefficients for many rational levels;
4. the Landen resultant identities (3.1), (3.2) symbolically and numerically;
5. the exact norm formula (4.17) for a list of rational \(a\) covering all parities and all cases \(m=0,1,\ge2\);
6. the CM factorisations (5.1), including irreducibility modulo a prime over \(\mathbb Q(\sqrt2)\);
7. the \(2\)-power CM family, the recursion (5.3), and the exact values (5.2).

The saved `verify_output.txt` ends with `ALL CHECKS PASSED`.

### 6.3 What remains open

* A closed formula for the prime-level polynomials \(\mathcal P_p(X,k)\), \(p\) an odd prime, or a proof that no such formula of bounded complexity exists. Our Theorem 3.1/Corollary 3.2 reduce the general rational case to the prime levels but do not evaluate them in closed form.
* A general proof of the CM degree pattern observed in (5.1). The data suggest, for odd \(N\),
  \[
    [\mathbb Q(\sqrt2,k(Ni)):\mathbb Q(\sqrt2)]=h(-4N^2)
    =N\prod_{\substack{\ell\mid N\\ \ell\ \mathrm{odd}}}\left(1-\frac{\chi_{-4}(\ell)}{\ell}\right),
  \]
  and \([\mathbb Q(k(Ni)):\mathbb Q]=2h(-4N^2)\) for the listed \(N\). A proof would require a careful Shimura-reciprocity computation of the field of definition; we did not carry it out here and do not claim it beyond the explicit \(N\) in (5.1).
* The precise \(2\)-adic integrality of \(\mathcal P_N\) for general odd \(N\) (we prove the coefficients are in \(\mathbb Q[k]\); they appear to be in \(\mathbb Z[k]\) for all odd \(N\le11\)).
* The analogues in finite characteristic and for higher-rank (Siegel) isogeny correspondences: not addressed here.
