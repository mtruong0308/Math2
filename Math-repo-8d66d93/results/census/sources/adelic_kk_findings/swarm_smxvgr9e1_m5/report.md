# Non-abelian adelic Kaluza–Klein spectra: compact Shimura curves, exact heat-trace coefficients, spectral-zeta values, and sharp obstructions

**Swarm smxvgr9e1, member m5, direction d7.**
Internal space: the compact adelic quotient \(X_D=B_D^\times(\mathbb Q)\backslash B_D^\times(\mathbb A)/K_\infty K_f\) attached to an indefinite quaternion algebra \(B_D/\mathbb Q\) of squarefree discriminant \(D\) with \(\omega(D)\) even (a compact Shimura curve).  We prove exact geometric, spectral and arithmetic identities for the KK Laplacian \(\Delta_D\) on \(L^2(X_D)\), contrast them with the abelian model \(C_{\mathbb Q}^1\) of the companion swarm, and certify all computations.

All numerical/symbolic claims are reproduced by the scripts in this directory, with outputs saved next to them:
[geometry.sage](geometry.sage) → [geometry.out](geometry.out);
[brandt.sage](brandt.sage) → [brandt.out](brandt.out);
[def_check.sage](def_check.sage) → [def_check.out](def_check.out);
[x26.sage](x26.sage) → [x26.out](x26.out);
[heat_coeffs.py](heat_coeffs.py) → [heat_coeffs.out](heat_coeffs.out).

---

## 0. Executive summary of results

Let \(D>1\) be squarefree.

* **Indefinite case** (\(\omega(D)\) even): \(B_D\) is split at \(\infty\) and ramified precisely at the primes \(p\mid D\).  The quotient \(X_D\) is a compact Riemann surface (compact Shimura curve) of hyperbolic area
  \[
  A_D=\frac{\pi}{3}\varphi(D),\qquad
  g(X_D)=1+\frac{\varphi(D)}{12}-\frac{e_2(D)}4-\frac{e_3(D)}3 ,
  \]
  with \(e_m(D)=\prod_{p\mid D}\bigl(1-\bigl(\frac{-m}{p}\bigr)\bigr)\) (Kronecker symbols).  It is torsion-free iff \(e_2(D)=e_3(D)=0\); among \(D\le 100\) this happens exactly for \(D=26,35,39,65,74,91,95\).

* **Exact heat trace** (Theorem 4.3). For torsion-free \(X_D\),
  \[
  \Theta_D(t):=\operatorname{Tr}(e^{-t\Delta_D})
  =\frac{\varphi(D)}{12}\left[\frac1t-\frac13+\frac{t}{15}
  -\frac{4t^2}{315}+\frac{t^3}{315}-\frac{4t^4}{3465}+\cdots\right]+O(e^{-c/t})
  \]
  as \(t\to0^+\), with the universal rational coefficients \(b_k\) of (4.6), and
  \(c>0\) depending only on \(X_D\). Equivalently,
  \(\Theta_D(t)=\frac{A_D}{4\pi}I(t)+O(e^{-c/t})\) with
  \(I(t)=e^{-t/4}J(t)\), \(J(t)=2\int_0^\infty r\tanh(\pi r)e^{-tr^2}\,dr\).

* **Exact spectral zeta** (Theorem 5.1). For torsion-free \(X_D\),
  \[
  \zeta_D(s):=\sum_{j\ge1}\lambda_j^{-s}
  \]
  (where \(0=\lambda_0<\lambda_1\le\cdots\) is the spectrum of \(\Delta_D\)) extends meromorphically to \(\mathbb C\) with **exactly one pole**, a simple pole at \(s=1\):
  \[
  \operatorname*{Res}_{s=1}\zeta_D(s)=\frac{\varphi(D)}{12}=g(X_D)-1 .
  \]
  It is holomorphic at every nonpositive integer, with
  \[
  \zeta_D(0)=-\frac{g+2}{3},\qquad
  \zeta_D(-k)=(-1)^k k!\,\frac{\varphi(D)}{12}\,b_k\quad(k\ge1).
  \]
  In particular for \(D=26\) (\(g=2\), \(\varphi=12\)):
  \[
  \operatorname*{Res}_{s=1}\zeta_{26}(s)=1,\quad
  \zeta_{26}(0)=-\frac43,\quad
  \zeta_{26}(-1)=-\frac1{15},\quad
  \zeta_{26}(-2)=-\frac8{315}.
  \]

* **Sharp obstruction** (Theorem 6.1). Let \(Z_R(s)=R^{2s}\bigl(\zeta(2s-1)/\zeta(2s)^2-1\bigr)\) be the \(C_{\mathbb Q}^1\) KK spectral zeta of the companion report. For every torsion-free \(X_D\),
  \[
  \zeta_D(s)\ne \sum_{i=1}^{m} c_i\,R_i^{\,2s}\Bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr)
  \]
  for every finite collection \(R_i>0\), \(c_i\in\mathbb C\) not all zero.  The reason is structural: the right side has double poles at every \(s=-n\), \(n\ge1\), whereas \(\zeta_D\) is holomorphic there.  Moreover the residues at \(s=1\) differ: \(\operatorname{Res}_{s=1}Z_R=18R^2/\pi^4\), while \(\operatorname{Res}_{s=1}\zeta_D=\varphi(D)/12\in\mathbb Q\).

* **Selberg zeta and determinant** (Theorem 5.3).  For torsion-free \(X_D\), writing \(Z_D(s)\) for the Selberg zeta and \(G\) for the Barnes \(G\)-function,
  \[
  \det{}'(\Delta_D)=e^{\widetilde C}Z_D(1)Z_I(1)
  \left(\frac{Z_D'(1)}{Z_D(1)}+\frac{Z_I'(1)}{Z_I(1)}\right)
  \]
  with \(Z_I(1)=(2\pi)^{2(g-1)}\), \(Z_I'(1)/Z_I(1)=2(g-1)\gamma\),
  \(\widetilde C=2(g-1)\bigl(2\zeta'(-1)-\log\sqrt{2\pi}\bigr)\); equivalently
  \[
  e^{-\zeta_D'(0)}=\exp\!\Bigl\{2(g-1)\bigl(2\zeta'(-1)+\tfrac12\log(2\pi)\bigr)\Bigr\}
  Z_D(1)\Bigl(\frac{Z_D'(1)}{Z_D(1)}+2(g-1)\gamma\Bigr).
  \]
  The Selberg zeta satisfies the exact functional equation
  \(Z_D(1-s)=Z_D(s)Z_I(s)/Z_I(1-s)\).

* **Definite quaternion algebras / Brandt matrices** (Section 7).  For squarefree \(D\) with \(\omega(D)\) odd, the definite algebra \(B_D\) has class number
  \[
  h(D)=\frac{\varphi(D)}{12}+\frac{e_2(D)}4+\frac{e_3(D)}3
      =1+\dim S_2^{\mathrm{new}}(\Gamma_0(D)).
  \]
  The finite adelic space \(V_D=\operatorname{Fun}(B_D^\times(\mathbb Q)\backslash B_D^\times(\mathbb A_f)/\widehat{\mathcal O}_D^\times)\)
  has \(\dim V_D=h(D)\); for \(p\nmid D\) the constant vector is a \(T_p\)-eigenvector with eigenvalue \(p+1\), and \(V_D/\mathbb C\) is isomorphic as a Hecke module to \(S_2^{\mathrm{new}}(\Gamma_0(D))\).  Exact Brandt characteristic polynomials for all primes \(D\le79\) are tabulated in Section 7 and in [brandt.out](brandt.out).

* **Explicit \(X_{26}\)** (Section 8). \(X_{26}\) is torsion-free of genus \(2\) and area \(4\pi\). Its holomorphic forms correspond to the two rational newforms of level \(26\),
  \(f_1=q-q^2+q^3+\cdots\), \(f_2=q+q^2-3q^3+\cdots\), attached to the elliptic curves \(26a1\), \(26b1\); hence \(L(H^1(X_{26}),s)=L(f_1,s)L(f_2,s)\).  Point counts over \(\mathbb F_p\) verify all \(a_p(f_i)\), \(3\le p\le37\).

---

## 1. Setup, notation, and explicitly stated standard inputs

We use the following standard facts, referred to below as **inputs**.

* **(Q1) Quaternion algebras over \(\mathbb Q\).**  A quaternion algebra \(B/\mathbb Q\) is determined up to isomorphism by its even set of ramified places.  For squarefree \(D>1\) there is a unique quaternion algebra \(B_D/\mathbb Q\) whose finite ramification set is \(\{p:p\mid D\}\); it is definite (ramified at \(\infty\)) if \(\omega(D)\) is odd and indefinite (split at \(\infty\)) if \(\omega(D)\) is even.  We fix a maximal order \(\mathcal O=\mathcal O_D\), put \(K_f=\widehat{\mathcal O}^\times\subset B_D^\times(\mathbb A_f)\) and \(K_\infty=\mathbb R_{>0}O(2)\subset B_D^\times(\mathbb R)\cong\mathrm{GL}_2(\mathbb R)\).
* **(Q2) Eichler mass / class number formula.**  If \(B_D\) is definite (so \(\omega(D)\) odd) with maximal order classes \([\mathcal O_i]\), then
  \[
  \sum_i\frac{1}{|O_i^\times/\{\pm1\}|}=\frac{\varphi(D)}{12},\qquad
  h(D)=\frac{\varphi(D)}{12}+\frac{e_2(D)}4+\frac{e_3(D)}3 ,
  \]
  where \(h(D)=\#\operatorname{Cl}(\mathcal O)\) and
  \(e_m(D)=\prod_{p\mid D}\bigl(1-\bigl(\frac{-m}{p}\bigr)\bigr)\) for \(m=2,3\).  Equivalently \(e_2(D)\) and \(e_3(D)\) count optimal embeddings of \(\mathbb Z[i]\) and \(\mathbb Z[\zeta_3]\) up to conjugation (allowing the local convention at \(2,3\) encoded by the Kronecker symbol).
* **(Q3) Eichler volume formula.**  If \(B_D\) is indefinite (\(\omega(D)\) even), the Shimura curve \(X_D=B_D^\times(\mathbb Q)\backslash B_D^\times(\mathbb A)/K_\infty K_f\) is compact and
  \[
  \operatorname{area}(X_D)=\frac{\pi}{3}\varphi(D),\qquad
  e_2(X_D)=e_2(D),\qquad e_3(X_D)=e_3(D),
  \]
  where \(e_m(X_D)\) is the number of elliptic points of order \(m\) in the orbifold \(X_D\).
* **(Q4) Selberg trace formula for compact hyperbolic surfaces.**  If \(X=\Gamma\backslash\mathbb H\) is compact torsion-free with area \(A\) and Laplace eigenvalues \(0=\lambda_0<\lambda_1\le\cdots\), write \(\lambda_j=\frac14+t_j^2\).  For every even \(h\) holomorphic in \(|\operatorname{Im}r|\le \frac12+\delta\) with \(|h(r)|\ll(1+|r|)^{-2-\delta}\), setting \(g(u)=\frac1{2\pi}\int_{-\infty}^\infty h(r)e^{-iru}\,dr\),
  \[
  \sum_{j\ge0}h(t_j)=\frac{A}{4\pi}\int_{-\infty}^{\infty}h(r)\,r\tanh(\pi r)\,dr
  +\sum_{\{\gamma\}\text{ prim.}}\sum_{k\ge1}\frac{\ell(\gamma)}{2\sinh(k\ell(\gamma)/2)}\,g(k\ell(\gamma)).
  \tag{1.1}
  \]
  Here \(t_0=i/2\) corresponds to \(\lambda_0=0\).
* **(Q5) Jacquet–Langlands correspondence.**  For indefinite \(B_D\) as above, the discrete spectrum of \(L^2(X_D)\) corresponds under JL to cusp forms on \(\mathrm{GL}_2(\mathbb A_{\mathbb Q})\) with trivial central character, spherical at \(\infty\), discrete series of weight \(2\) at \(p\mid D\), and unramified elsewhere; the holomorphic subspace \(H^{1,0}(X_D)\) is isomorphic as a Hecke module to \(S_2^{\mathrm{new}}(\Gamma_0(D))\).  For definite \(B_D\), the space of weight-\(2\) algebraic modular forms on the finite class set decomposes as constants \(\oplus S_2^{\mathrm{new}}(\Gamma_0(D))\).
* **(Q6) Determinant formula of Sarnak–Jorgenson–Smajlović–Spilioti.**  For a compact hyperbolic surface \(X=\Gamma\backslash\mathbb H\) without elliptic elements, with trivial character, define
  \[
  Z_I(s)=\exp\!\Bigl\{2C\bigl[s\log(2\pi)+s(1-s)+\log\Gamma(s)-2\log G(s+1)\bigr]\Bigr\},
  \qquad C=\frac{\operatorname{area}(X)}{4\pi},
  \]
  where \(G\) is the Barnes double gamma function, and
  \(\widetilde C=2C\bigl(2\zeta'(-1)-\log\sqrt{2\pi}\bigr)\).
  Then (Jorgenson–Smajlović–Spilioti, arXiv:2512.16681, Cor. 8.3.1–8.3.2; original result for trivial coefficients due to Sarnak):
  \[
  \det(\Delta_X+s(s-1))=Z_X(s)Z_I(s)e^{\widetilde C},
  \qquad
  \det{}'(\Delta_X)=e^{\widetilde C}\left.\frac{d}{ds}\bigl(Z_X(s)Z_I(s)\bigr)\right|_{s=1}.
  \tag{1.2}
  \]
* **(Q7) Weyl law.**  For compact hyperbolic surfaces, \(N_X(T):=\#\{j\ge1:\lambda_j\le T\}\sim \frac{A}{4\pi}T\); the sharper error \(O(T^{1/2}/\log T)\) is Selberg's theorem.  We shall prove the leading asymptotic from (1.1) by Karamata's Tauberian theorem.

We stress that no hypothesis such as RH or PNT is used anywhere; the only inputs are (Q1)–(Q7).

---

## 2. Geometry of the compact Shimura curves \(X_D\)

### Theorem 2.1 (Eichler–Shimura geometry)
Let \(D>1\) be squarefree with \(\omega(D)\) even and let \(B_D\), \(X_D\) be as in Section 1. Then:

1. \(X_D(\mathbb C)\cong\Gamma_D\backslash\mathbb H\) for a cocompact arithmetic lattice \(\Gamma_D\subset\mathrm{PSL}_2(\mathbb R)\), and \(X_D\) is compact.
2. The hyperbolic area is \(A_D=\frac{\pi}{3}\varphi(D)\).
3. The orbifold genus is
   \[
   g(X_D)=1+\frac{\varphi(D)}{12}-\frac{e_2(D)}4-\frac{e_3(D)}3 .
   \]
4. The number of elliptic points of order \(2\) is \(e_2(D)\), of order \(3\) is \(e_3(D)\); there are no elliptic points of other orders.
5. \(X_D\) is a smooth (torsion-free) Riemann surface iff \(e_2(D)=e_3(D)=0\); the torsion-free discriminants \(D\le100\) are \(26,35,39,65,74,91,95\).

#### Proof
The identification with \(\Gamma_D\backslash\mathbb H\) follows from \(B_D\otimes\mathbb R\cong M_2(\mathbb R)\) and strong approximation/Eichler; compactness follows because \(B_D\) is division, so \(B_D^\times(\mathbb Q)\) contains no nontrivial unipotent element (if \(u\in B_D^\times(\mathbb Q)\) has trace \(2\), then \((u-1)^2=0\) in the division algebra, hence \(u=1\)).  A finite-area Fuchsian group with no parabolic elements is cocompact.

The area and elliptic point counts are (Q3).  Gauss–Bonnet for the orbifold \(X_D\) gives
\[
A_D=2\pi\Bigl(2g-2+e_2(X_D)\bigl(1-\tfrac12\bigr)+e_3(X_D)\bigl(1-\tfrac13\bigr)\Bigr)
   =2\pi\Bigl(2g-2+\frac{e_2}{2}+\frac{2e_3}{3}\Bigr).
\]
Substituting \(A_D=\frac{\pi}{3}\varphi(D)\) and solving for \(g\) yields (3).  The last assertion is immediate from the definition of \(e_m(D)\).  \(\square\)

**Table 2.1 (indefinite discriminants \(D\le 40\), from [geometry.out](geometry.out)).**

| \(D\) | \(\omega(D)\) | \(\varphi(D)\) | \(e_2\) | \(e_3\) | \(g(X_D)\) | \(\dim S_2^{\mathrm{new}}(\Gamma_0(D))\) | torsion-free | \(A_D/\pi\) |
|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 2 | 2 | 2 | 0 | 0 | no | 2/3 |
| 10 | 2 | 4 | 0 | 4 | 0 | 0 | no | 4/3 |
| 14 | 2 | 6 | 2 | 0 | 1 | 1 | no | 2 |
| 15 | 2 | 8 | 0 | 2 | 1 | 1 | no | 8/3 |
| 21 | 2 | 12 | 4 | 0 | 1 | 1 | no | 4 |
| 22 | 2 | 10 | 2 | 4 | 0 | 0 | no | 10/3 |
| 26 | 2 | 12 | 0 | 0 | 2 | 2 | **yes** | 4 |
| 33 | 2 | 20 | 4 | 2 | 1 | 1 | no | 20/3 |
| 34 | 2 | 16 | 0 | 4 | 1 | 1 | no | 16/3 |
| 35 | 2 | 24 | 0 | 0 | 3 | 3 | **yes** | 8 |
| 38 | 2 | 18 | 2 | 0 | 2 | 2 | no | 6 |
| 39 | 2 | 24 | 0 | 0 | 3 | 3 | **yes** | 8 |

The script `geometry.sage` verifies for every squarefree \(D\le100\) with \(\omega(D)\) even that the genus formula equals \(\dim S_2^{\mathrm{new}}(\Gamma_0(D))\).  Note the instructive case \(D=22\): \(g(X_{22})=0\) while \(g(X_0(22))=2\); the oldforms from level \(11\) do not occur on the level-\(1\) Shimura curve \(X_{22}\).

For the definite case (\(\omega(D)\) odd), the script verifies (Q2) against Sage's Brandt modules for all primes \(D\le97\), and verifies \(h(D)=1+\dim S_2^{\mathrm{new}}(\Gamma_0(D))\) for all squarefree definite \(D\le100\), including the composite cases \(D=30,42,66,70,78\) ([def_check.out](def_check.out)).

---

## 3. Spectral decomposition and the Selberg trace formula

### Proposition 3.1 (spectral decomposition)
Let \(D\) be squarefree with \(\omega(D)\) even. Then \(L^2(X_D)=\mathbb C\mathbf 1\oplus L^2_0(X_D)\) with \(L^2_0(X_D)=\overline{\bigoplus_{j\ge1}\mathbb C\phi_j}\), where \(\Delta_D\phi_j=\lambda_j\phi_j\), \(0<\lambda_1\le\lambda_2\le\cdots\to\infty\), and \(\lambda_j=\frac14+t_j^2\), \(t_j\ge0\).  The Hecke operators \(T_n\), \((n,D)=1\), commute with \(\Delta_D\); under Jacquet–Langlands, \(L^2(X_D)\) corresponds to the space of Maass forms on \(\mathrm{GL}_2(\mathbb A_{\mathbb Q})\) whose local component at \(p\mid D\) is the weight-\(2\) discrete series and whose archimedean component is spherical; the holomorphic subspace \(H^{1,0}(X_D)\) is finite-dimensional, of dimension \(g(X_D)\), and is isomorphic as a Hecke module to \(S_2^{\mathrm{new}}(\Gamma_0(D))\).

#### Proof
Compactness of \(X_D\) (Theorem 2.1) makes \(\Delta_D\) have compact resolvent, hence purely discrete spectrum.  The identification of the spectrum with automorphic representations is (Q5); the archimedean spherical principal series has Casimir eigenvalue \(\lambda=\frac14+t^2\).  The holomorphic forms are the discrete series of weight \(2\) at \(\infty\), hence are not \(L^2\)-eigenfunctions on \(X_D\) but live in \(H^1(X_D)\); JL gives the stated Hecke-module isomorphism.  \(\square\)

### Theorem 3.2 (Selberg trace formula, specialized form)
Let \(X_D\) be torsion-free, area \(A=A_D\).  For \(h,g\) as in (Q4),
\[
\sum_{j\ge0}h(t_j)
=\frac{A}{4\pi}\int_{\mathbb R}h(r)r\tanh(\pi r)\,dr
+\sum_{\gamma\ \mathrm{prim}}\sum_{k\ge1}\frac{\ell(\gamma)}{2\sinh(k\ell(\gamma)/2)}g(k\ell(\gamma)).
\tag{3.1}
\]

#### Proof
This is exactly (Q4) for the compact torsion-free quotient \(X_D=\Gamma_D\backslash\mathbb H\), with \(A=A_D=\frac{\pi}{3}\varphi(D)\). \(\square\)

### Corollary 3.3 (Weyl law with explicit constant)
With \(N_D(T)=\#\{j\ge1:\lambda_j\le T\}\),
\[
N_D(T)\sim \frac{A_D}{4\pi}\,T=\frac{\varphi(D)}{12}\,T\qquad(T\to\infty).
\tag{3.2}
\]
If \(X_D\) is torsion-free, \(\frac{\varphi(D)}{12}=g(X_D)-1\).

#### Proof
Take \(h_t(r)=e^{-t(1/4+r^2)}\), \(t>0\), in (3.1).  Then
\[
g_t(u)=\frac1{2\pi}\int_{\mathbb R}e^{-t(1/4+r^2)}e^{-iru}\,dr
=\frac{e^{-t/4}e^{-u^2/(4t)}}{2\sqrt{\pi t}},
\tag{3.3}
\]
and the hyperbolic sum is bounded by \(\sum_\gamma \ell(\gamma)(\sinh(\ell/2))^{-1} \cdot \frac{e^{-t/4}}{\sqrt{\pi t}}e^{-\ell(\gamma)^2/(4t)}\), which is \(O(e^{-c/t})\) as \(t\to0^+\) for some \(c>0\) (using the standard upper bound for the number of closed geodesics of length \(\le L\)).  The identity integral is
\[
\int_{\mathbb R}e^{-t(1/4+r^2)}r\tanh(\pi r)\,dr=e^{-t/4}J(t),\qquad
J(t)=2\int_0^\infty r\tanh(\pi r)e^{-tr^2}\,dr=\frac1t+O(1)
\]
(proved in Lemma 4.1 below).  Hence
\[
1+\sum_{j\ge1}e^{-t\lambda_j}=\sum_{j\ge0}e^{-t\lambda_j}
=\frac{A_D}{4\pi}\left(\frac1t+O(1)\right)+O(e^{-c/t}),
\]
so \(\sum_{j\ge0}e^{-t\lambda_j}\sim \frac{A_D}{4\pi t}\) as \(t\to0^+\).  By Karamata's Tauberian theorem applied to the nondecreasing counting function \(N_D\), this gives (3.2). \(\square\)

**Remark 3.4.** Selberg's refinement of (3.2) gives \(N_D(T)=\frac{A_D}{4\pi}T+O(T^{1/2}/\log T)\) (see Iwaniec, *Spectral methods of automorphic forms*, or Hejhal Vol. II). We only need the leading term, which is proved above; the refined error is quoted as standard input (Q7).

---

## 4. Exact small-time heat-trace expansion

### Lemma 4.1 (the universal integral \(J\))
For \(t>0\), set
\[
J(t):=2\int_0^\infty r\tanh(\pi r)e^{-tr^2}\,dr.
\]
Then, as \(t\to0^+\),
\[
J(t)\sim \frac1t+\sum_{k=0}^{\infty}a_k t^k,\qquad
a_k=-\frac{\bigl(1-2^{-(2k+1)}\bigr)B_{2k+2}}{(k+1)!},
\tag{4.1}
\]
where \(B_{2m}\) are Bernoulli numbers.  In particular
\[
J(t)=\frac1t-\frac1{12}+\frac7{480}t-\frac{31}{8064}t^2+\frac{127}{92160}t^3-\cdots .
\tag{4.2}
\]

#### Proof
For \(r>0\), use the expansion \(\tanh(\pi r)=1+2\sum_{n\ge1}(-1)^ne^{-2\pi n r}\), valid for \(r>0\) (Abel summable at \(r=0\)); inserting it and using absolute convergence of the resulting sum of Gaussian integrals (for fixed \(t>0\)) gives
\[
J(t)=\frac1t+4\sum_{n\ge1}(-1)^n\int_0^\infty r e^{-tr^2-2\pi n r}\,dr.
\tag{4.3}
\]
Expanding \(e^{-tr^2}=\sum_{k\ge0}(-t)^k r^{2k}/k!\) and using
\(\int_0^\infty r^{2k+1}e^{-ar}dr=(2k+1)!/a^{2k+2}\) with \(a=2\pi n\), the coefficient of \(t^k\) is
\[
4\frac{(-1)^k}{k!}\frac{(2k+1)!}{(2\pi)^{2k+2}}\sum_{n\ge1}\frac{(-1)^n}{n^{2k+2}}.
\tag{4.4}
\]
Since \(\sum_{n\ge1}(-1)^n n^{-2m}=-\eta(2m)=-\bigl(1-2^{1-2m}\bigr)\zeta(2m)\) and
\(\zeta(2m)=(-1)^{m+1}\frac{B_{2m}(2\pi)^{2m}}{2(2m)!}\), substituting \(m=k+1\) in (4.4) yields
\[
a_k=4\frac{(-1)^k}{k!}\frac{(2k+1)!}{(2\pi)^{2k+2}}
\Bigl[-\bigl(1-2^{-(2k+1)}\bigr)(-1)^{k+2}\frac{B_{2k+2}(2\pi)^{2k+2}}{2(2k+2)!}\Bigr]
=-\frac{\bigl(1-2^{-(2k+1)}\bigr)B_{2k+2}}{(k+1)!}.
\]
This is (4.1).  The expansion is asymptotic; the displayed derivation is justified to every finite order by truncating the \(n\)-sum and applying Watson's lemma to the remainder. \(\square\)

### Lemma 4.2 (the integral \(I\))
Set \(I(t):=e^{-t/4}J(t)\). Then
\[
I(t)\sim \frac1t+\sum_{k=0}^\infty b_k t^k,\qquad
b_k=\sum_{j=0}^{k+1}\frac{(-1/4)^j}{j!}\,a_{k-j},
\quad a_{-1}:=1,
\tag{4.5}
\]
with
\[
b_0=-\frac13,\quad b_1=\frac1{15},\quad b_2=-\frac4{315},\quad
b_3=\frac1{315},\quad b_4=-\frac4{3465},\quad b_5=\frac{382}{675675},\dots
\tag{4.6}
\]
(see [heat_coeffs.out](heat_coeffs.out) for \(b_0,\dots,b_9\) and \(a_0,\dots,a_9\)).

#### Proof
Multiply the asymptotic series (4.1) by \(e^{-t/4}=\sum_{j\ge0}(-1/4)^j t^j/j!\) and collect powers; the \(1/t\) term contributes \((-1/4)^{k+1}/(k+1)!\), giving (4.5)–(4.6).  The first values are direct rational arithmetic. \(\square\)

### Theorem 4.3 (exact heat-trace expansion for torsion-free Shimura curves)
Let \(D\) be squarefree with \(\omega(D)\) even and \(e_2(D)=e_3(D)=0\) (for example \(D=26,35,39,65,74,91,95\)). Then
\[
\Theta_D(t):=\operatorname{Tr}(e^{-t\Delta_D})
=\frac{\varphi(D)}{12}\,I(t)+O(e^{-c/t})
=\frac{\varphi(D)}{12}\left[\frac1t+\sum_{k\ge0}b_k t^k\right]+O(e^{-c/t})
\tag{4.7}
\]
as \(t\to0^+\), where \(c>0\) depends on \(X_D\).  In particular,
\[
\Theta_D(t)=\frac{\varphi(D)}{12}\left[\frac1t-\frac13+\frac{t}{15}-\frac{4t^2}{315}
+\frac{t^3}{315}-\frac{4t^4}{3465}+\cdots\right]+O(e^{-c/t}).
\tag{4.8}
\]

#### Proof
Apply (3.1) with \(h=h_t\), \(g=g_t\) from (3.3).  The spectral side is \(\sum_{j\ge0}e^{-t\lambda_j}=\Theta_D(t)\) (including the zero mode \(j=0\)).  The identity term is
\[
\frac{A_D}{4\pi}\int_{\mathbb R}e^{-t(1/4+r^2)}r\tanh(\pi r)\,dr
=\frac{A_D}{4\pi}e^{-t/4}J(t)=\frac{A_D}{4\pi}I(t),
\]
and \(A_D/(4\pi)=\varphi(D)/12\).  The hyperbolic sum is \(O(e^{-c/t})\) as in Corollary 3.3.  Inserting (4.5)–(4.6) gives (4.7)–(4.8). \(\square\)

**Remark 4.4 (consistency with Gilkey's heat coefficients).**  For a closed surface the first heat coefficients are \(a_0=1\), \(a_1=\int R/6\), \(a_2=\int(5R^2-2|\mathrm{Ric}|^2+2|\mathrm{Riem}|^2)/360\).  On a hyperbolic surface \(R=-2\), so \(\frac{A_D}{4\pi}\cdot\frac{R}{6}=-\frac{A_D}{12\pi}=\frac{\chi(X_D)}6\).  Our constant term is \(\frac{\varphi(D)}{12}b_0=-\frac{\varphi(D)}{36}=-\frac{A_D}{12\pi}\).  For the \(t^1\) coefficient, \(R=-2\) gives \(5R^2-2|\mathrm{Ric}|^2+2|\mathrm{Riem}|^2=20-4+8=24\), so \(24/360=1/15\), matching \(\frac{\varphi(D)}{12}b_1=\frac{\varphi(D)}{12}\cdot\frac1{15}\).  Thus (4.8) matches the general heat-kernel expansion.

---

## 5. The KK spectral zeta function on \(X_D\)

### Theorem 5.1 (exact spectral zeta, residues, and values at nonpositive integers)
Let \(D\) be squarefree with \(\omega(D)\) even and \(e_2(D)=e_3(D)=0\), so \(X_D\) is torsion-free of genus \(g=1+\varphi(D)/12\). Define
\[
\zeta_D(s):=\sum_{j\ge1}\lambda_j^{-s}\qquad(\operatorname{Re}s>1).
\]
Then:

1. The series converges absolutely for \(\operatorname{Re}s>1\), and \(\zeta_D\) extends to a meromorphic function on \(\mathbb C\) with **exactly one pole**, a simple pole at \(s=1\), with
   \[
   \operatorname*{Res}_{s=1}\zeta_D(s)=\frac{A_D}{4\pi}
   =\frac{\varphi(D)}{12}=g-1.
   \tag{5.1}
   \]
   In particular \(\zeta_D\) is holomorphic at every \(s\in\mathbb Z_{\le0}\).
2. With \(c_0:=\frac{\varphi(D)}{12}b_0-1=-\frac{\varphi(D)}{36}-1=-\frac{g+2}{3}\) and \(c_k:=\frac{\varphi(D)}{12}b_k\) \((k\ge1)\),
   \[
   \zeta_D(0)=c_0=-\frac{g+2}{3},\qquad
   \zeta_D(-k)=(-1)^k k!\,c_k
   =(-1)^k k!\,\frac{\varphi(D)}{12}\,b_k\quad(k\ge1).
   \tag{5.2}
   \]
   In particular
   \[
   \zeta_D(-1)=-\frac{\varphi(D)}{180},\qquad
   \zeta_D(-2)=-\frac{\varphi(D)}{945},\qquad
   \zeta_D(-3)=-\frac{\varphi(D)}{630}.
   \]
3. Explicitly, with \(A_D/(4\pi)=\varphi(D)/12\),
   \[
   \zeta_D(s)=\frac1{\Gamma(s)}\left[\frac{A_D}{4\pi}\left(\frac1{s-1}+\sum_{k\ge0}\frac{b_k}{s+k}\right)-\frac1s\right]
   +H(s),
   \tag{5.3}
   \]
   where \(H(s)\) is entire.

#### Proof
For \(\operatorname{Re}s>1\),
\[
\zeta_D(s)=\frac1{\Gamma(s)}\int_0^\infty t^{s-1}\bigl(\Theta_D(t)-1\bigr)\,dt.
\tag{5.4}
\]
Split \(\int_0^\infty=\int_0^1+\int_1^\infty\).  On \([1,\infty)\), \(\Theta_D(t)-1=\sum_{j\ge1}e^{-t\lambda_j}\le e^{-\lambda_1t}/(1-e^{-\lambda_1 t})\) is integrable and the integral is entire in \(s\).  On \((0,1]\), insert (4.7) and the bound \(O(e^{-c/t})\), whose Mellin integral \(\int_0^1t^{s-1}e^{-c/t}\,dt\) is entire:
\[
\int_0^1 t^{s-1}(\Theta_D(t)-1)\,dt
=\frac{A_D}{4\pi}\left(\frac1{s-1}+\sum_{k\ge0}\frac{b_k}{s+k}\right)-\frac1s+R(s),
\]
with \(R(s)\) entire.  This gives (5.3), hence meromorphic continuation with at most a simple pole at \(s=1\).  Its residue is \(\frac{A_D}{4\pi}\cdot\frac1{\Gamma(1)}=\frac{A_D}{4\pi}\).

At \(s=0\), using \(1/\Gamma(s)=s+O(s^2)\), the term \(1/s\) in (5.3) gives
\(\lim_{s\to0}\frac1{\Gamma(s)}[-\frac1s]=-1\); the \(k=0\) term gives \(\frac{A_D}{4\pi}b_0\).  Hence \(\zeta_D(0)=\frac{A_D}{4\pi}b_0-1=-\frac{\varphi(D)}{36}-1\).  Since \(g=1+\varphi(D)/12\), this is \(-\frac{g+2}{3}\).

At \(s=-k\) (\(k\ge1\)), \(1/\Gamma(s)=(-1)^k k!(s+k)+O((s+k)^2)\), so only the term \(b_k/(s+k)\) contributes, giving \(\zeta_D(-k)=(-1)^k k!\frac{A_D}{4\pi}b_k\).  \(\square\)

**Corollary 5.2 (values for \(X_{26}\)).**  For \(D=26\): \(\varphi(26)=12\), \(g=2\), \(A_D=4\pi\), \(A_D/(4\pi)=1\).  Therefore
\[
\operatorname*{Res}_{s=1}\zeta_{26}(s)=1,\quad
\zeta_{26}(0)=-\frac43,\quad
\zeta_{26}(-1)=-\frac1{15},\quad
\zeta_{26}(-2)=-\frac8{315},\quad
\zeta_{26}(-3)=-\frac{2}{105}.
\]

More generally, Table 5.1 lists all torsion-free \(D\le100\).

**Table 5.1 (torsion-free indefinite \(D\le100\); from [heat_coeffs.out](heat_coeffs.out)).**

| \(D\) | \(\varphi(D)\) | \(g\) | \(\operatorname{Res}_{s=1}\zeta_D\) | \(\zeta_D(0)\) | \(\zeta_D(-1)\) | \(\zeta_D(-2)\) |
|---|---|---|---|---|---|---|
| 26 | 12 | 2 | 1 | \(-4/3\) | \(-1/15\) | \(-8/315\) |
| 35 | 24 | 3 | 2 | \(-5/3\) | \(-2/15\) | \(-16/315\) |
| 39 | 24 | 3 | 2 | \(-5/3\) | \(-2/15\) | \(-16/315\) |
| 65 | 48 | 5 | 4 | \(-7/3\) | \(-4/15\) | \(-32/315\) |
| 74 | 36 | 4 | 3 | \(-2\) | \(-1/5\) | \(-8/105\) |
| 91 | 72 | 7 | 6 | \(-3\) | \(-2/5\) | \(-16/105\) |
| 95 | 72 | 7 | 6 | \(-3\) | \(-2/5\) | \(-16/105\) |

### Theorem 5.3 (determinant and Selberg zeta functional equation)
Let \(X_D\) be torsion-free as above, \(g=g(X_D)\), \(Z_D(s)=\prod_{\gamma}\prod_{n\ge0}(1-e^{-(s+n)\ell(\gamma)})\) the Selberg zeta function, and
\[
Z_I(s)=\exp\!\Bigl\{2(g-1)\bigl[s\log(2\pi)+s(1-s)+\log\Gamma(s)-2\log G(s+1)\bigr]\Bigr\}.
\]
Then
\[
Z_D(1-s)=\frac{Z_I(s)}{Z_I(1-s)}\,Z_D(s)
\tag{5.5}
\]
and
\[
\det{}'(\Delta_D)=e^{-\zeta_D'(0)}
=\exp\!\Bigl\{2(g-1)\bigl(2\zeta'(-1)+\tfrac12\log(2\pi)\bigr)\Bigr\}
Z_D(1)\Bigl(\frac{Z_D'(1)}{Z_D(1)}+2(g-1)\gamma\Bigr).
\tag{5.6}
\]

#### Proof
By (Q6), with \(C=A_D/(4\pi)=g-1\), \(\widetilde C=2(g-1)(2\zeta'(-1)-\log\sqrt{2\pi})\),
\[
\det(\Delta_D+s(s-1))=Z_D(s)Z_I(s)e^{\widetilde C}.
\tag{5.7}
\]
The left side is invariant under \(s\mapsto1-s\), so \(Z_D(s)Z_I(s)=Z_D(1-s)Z_I(1-s)\), giving (5.5).  Differentiating (5.7) at \(s=1\): since \(\Delta_D+s(s-1)\) has a simple zero eigenvalue at \(s=1\) with derivative \(2s-1|_{s=1}=1\), while all other eigenvalues are nonzero at \(s=1\),
\[
\left.\frac{d}{ds}\det(\Delta_D+s(s-1))\right|_{s=1}=\det{}'(\Delta_D).
\]
Hence \(\det'(\Delta_D)=e^{\widetilde C}\frac{d}{ds}[Z_D(s)Z_I(s)]_{s=1}\).  We compute \(Z_I(1)\) and \(Z_I'(1)/Z_I(1)\): \(G(2)=1\), \(\Gamma(1)=1\), so \(Z_I(1)=e^{2(g-1)\log(2\pi)}=(2\pi)^{2(g-1)}\); and
\[
\frac{Z_I'(1)}{Z_I(1)}=2(g-1)\bigl[\log(2\pi)-1+\psi(1)-2G'(2)/G(2)\bigr].
\]
Using \(\psi(1)=-\gamma\) and \(G'(2)/G(2)=\frac12\log(2\pi)-\frac12-\gamma\) (which follows from the standard identity \(\int_0^z\log\Gamma(1+t)dt=\frac z2\log(2\pi)-\frac{z(z+1)}2+z\log\Gamma(z+1)-\log G(z+1)\) differentiated at \(z=1\)), we get \(Z_I'(1)/Z_I(1)=2(g-1)\gamma\).  Finally
\[
e^{\widetilde C}Z_I(1)=\exp\{2(g-1)(2\zeta'(-1)-\tfrac12\log(2\pi))\}\,(2\pi)^{2(g-1)}
=\exp\{2(g-1)(2\zeta'(-1)+\tfrac12\log(2\pi))\},
\]
giving (5.6). \(\square\)

**Remark 5.4.** Unlike the abelian \(C_{\mathbb Q}^1\) zeta \(Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)\), whose analytic structure is governed by \(\zeta\)-zeros and which has double poles at \(s=-n\), the non-abelian geometric zeta \(\zeta_D\) is holomorphic at every \(s\in\mathbb Z_{\le0}\).  This is the source of the sharp obstruction in Section 6.  Note also that (5.6) involves the derivative \(Z_D'(1)\), so unlike the flat torus there is no simple closed product formula for \(\det'\Delta_D\) in terms of elementary constants; this is an honest obstruction to a Kronecker-limit formula for compact Shimura curves.

---

## 6. Sharp obstructions to abelian/Hecke-conductor coincidences

Let \(Z_R(s)=R^{2s}\bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\bigr)\) be the \(C_{\mathbb Q}^1\) spectral zeta studied in the companion report (.ultramath/smxvenfuf/m3/report.md), with \(R>0\).  We recall from that report:
\[
\operatorname*{Res}_{s=1}Z_R(s)=\frac{18R^2}{\pi^4},\qquad
Z_R(0)=-\frac43,
\]
and \(Z_R(s)\) has a double pole at every \(s=-n\), \(n\ge1\) (because \(\zeta(2s)^2\) has a double zero at \(s=-n\) while \(\zeta(2s-1)=\zeta(-2n-1)\ne0\)).

### Theorem 6.1 (no finite abelian combination equals a non-abelian Shimura zeta)
Let \(D\) be squarefree, \(\omega(D)\) even and \(e_2(D)=e_3(D)=0\). Then for every \(m\ge1\), every \(R_1,\dots,R_m>0\) and every \((c_1,\dots,c_m)\in\mathbb C^m\setminus\{0\}\),
\[
\zeta_D(s)\ \ne\ \sum_{i=1}^m c_i\,Z_{R_i}(s)
\qquad\text{as meromorphic functions on }\mathbb C.
\tag{6.1}
\]
In particular \(\zeta_D\ne cZ_R\) for every \(c\in\mathbb C^\times\), \(R>0\).

#### Proof
Suppose equality holds.  Combine terms with equal \(R_i\); write the distinct positive numbers among the \(R_i\) as \(R_1,\dots,R_{m'}\), \(m'\ge1\), with coefficients \(c_i\ne0\).  Then
\[
\zeta_D(s)=P(s)\,F(s),\qquad
F(s)=\frac{\zeta(2s-1)}{\zeta(2s)^2}-1,\qquad
P(s)=\sum_{i=1}^{m'}c_i e^{2s\log R_i}.
\tag{6.2}
\]
By Theorem 5.1, \(\zeta_D\) is holomorphic at every \(s=-n\) with \(n\ge1\), whereas \(F\) has a double pole there.  Therefore \(P(s)\) must vanish at \(s=-n\) to order at least \(2\) for every \(n\ge1\); in particular \(P(-n)=0\) for all \(n\ge1\).

On the other hand, the functions \(e^{\lambda_1 x},\dots,e^{\lambda_{m'}x}\) with distinct real \(\lambda_i=2\log R_i\) form a Chebyshev system on \(\mathbb R\): their Wronskian is
\(\prod_i e^{\lambda_i x}\prod_{i<j}(\lambda_j-\lambda_i)\ne0\), so every nonzero linear combination has at most \(m'-1\) real zeros counted with multiplicity (standard consequence of repeated Rolle's theorem).  Thus a nonzero \(P\) cannot vanish at all \(s=-n\), \(n\ge1\).  Hence \(P\equiv0\), so all \(c_i=0\), contradiction. \(\square\)

### Proposition 6.2 (residue arithmetic obstruction at \(s=1\))
For every \(R>0\),
\(\operatorname*{Res}_{s=1}Z_R=18R^2/\pi^4\).  If \(R^2\in\overline{\mathbb Q}^{\,\times}\), then \(18R^2/\pi^4\) is transcendental (since \(\pi^4\) is transcendental), whereas \(\operatorname*{Res}_{s=1}\zeta_D=\varphi(D)/12\in\mathbb Q\).  Hence no identity \(\zeta_D=cZ_R\) can hold for algebraic \(R^2\ne0\); this is an independent check of the scalar case of Theorem 6.1.

### Proposition 6.3 (coincidence at \(0\) does not extend)
For \(X_{26}\), \(g=2\), and \(\zeta_{26}(0)=-4/3=Z_R(0)\) for every \(R>0\).  Nevertheless \(Z_R\) has a double pole at \(s=-1\), whereas \(\zeta_{26}\) is holomorphic at \(s=-1\) with \(\zeta_{26}(-1)=-1/15\ne0\).  Thus the equality at \(s=0\) is an isolated coincidence and cannot be promoted to an identity.

### Remark 6.4 (why a Hecke-conductor Dirichlet series cannot see \(\zeta_D\))
The abelian \(C_{\mathbb Q}^1\) spectral zeta is a Dirichlet series \(\sum_f P(f)(f/R)^{-2s}\) with arithmetic coefficients \(P(f)\); its poles at negative integers reflect the denominator \(\zeta(2s)^2\).  By contrast, \(\zeta_D\) is a genuine Laplace spectral zeta of a compact manifold; its only singularity is the Weyl pole at \(s=1\).  The arithmetic Hecke content of \(X_D\) sits in the **finite** holomorphic cohomology \(H^1(X_D)\) and in Hecke operators (Section 7), not in the singularity structure of the Laplace zeta \(\zeta_D\).

---

## 7. Definite quaternion algebras, Brandt matrices and Jacquet–Langlands

Let \(D\) be squarefree with \(\omega(D)\) odd, so \(B_D\) is the definite quaternion algebra ramified at \(\{p:p\mid D\}\cup\{\infty\}\).  Let \(\mathcal O\) be a maximal order and
\[
V_D=\operatorname{Fun}\bigl(Y_D\bigr),\qquad
Y_D=B_D^\times(\mathbb Q)\backslash B_D^\times(\mathbb A_f)/\widehat{\mathcal O}^\times .
\]
Then \(Y_D\) is a finite set of \(h(D)\) points (the class set of right ideal classes), and \(V_D\) is the space of weight-\(2\) algebraic modular forms on \(B_D^\times\).  For \((n,D)=1\), the Hecke operator \(T_n\) acts by the Brandt matrix \(B(n)\) with integer entries; for \(n=p\) prime not dividing \(D\), the entry \(B_{ij}(p)\) counts right ideals of reduced norm \(p\) in the classes \(i,j\).

### Theorem 7.1 (Eichler class number formula and JL dimension)
For squarefree \(D\) with \(\omega(D)\) odd,
\[
\dim V_D=h(D)=\frac{\varphi(D)}{12}+\frac{e_2(D)}4+\frac{e_3(D)}3
=1+\dim S_2^{\mathrm{new}}(\Gamma_0(D)).
\tag{7.1}
\]
Moreover the constant vector \(\mathbf 1\in V_D\) satisfies \(T_p\mathbf 1=(p+1)\mathbf 1\) for every prime \(p\nmid D\), and the orthogonal complement \(V_D^0\) (with respect to the standard inner product) is isomorphic as a Hecke module to \(S_2^{\mathrm{new}}(\Gamma_0(D))\).

#### Proof
The first equality is (Q2).  The second equality is the dimension statement of the Jacquet–Langlands correspondence (Q5) for the definite algebra \(B_D\): the discrete automorphic spectrum of \(B_D^\times\) of weight \(2\) is the direct sum of the trivial representation (constants) and the transfer of weight \(2\) newforms of level \(D\); equivalently \(h(D)-1=\dim S_2^{\mathrm{new}}(\Gamma_0(D))\).  The eigenvalue \(p+1\) on constants is the index of the \(p\)-th Hecke correspondence: the row sum of the Brandt matrix \(B(p)\) equals \(p+1\). \(\square\)

The equality (7.1) is verified for all squarefree definite \(D\le100\) in [geometry.out](geometry.out) and [def_check.out](def_check.out); for prime \(D\le97\) it is checked against Sage's `BrandtModule`.

### Computation 7.2 (exact Brandt characteristic polynomials)
The script [brandt.sage](brandt.sage) computes, for primes \(D\le79\), the exact characteristic polynomials of \(T_2,T_3,T_5\) on \(V_D\), and verifies the factorization
\[
\det(x-T_p\mid V_D)=(x-(p+1))\,\det(x-T_p\mid S_2^{\mathrm{new}}(\Gamma_0(D)))
\qquad(p\nmid D).
\]
Sample (full table in [brandt.out](brandt.out)):

| \(D\) | \(h(D)\) | \(\dim S_2^{\mathrm{new}}\) | \(\chi_{T_2}\) | \(\chi_{T_3}\) | \(\chi_{T_5}\) |
|---|---|---|---|---|---|
| 11 | 2 | 1 | \(x^2-x-6=(x-3)(x+2)\) | \(x^2-3x-4=(x-4)(x+1)\) | \(x^2-7x+6=(x-6)(x-1)\) |
| 17 | 2 | 1 | \(x^2-2x-3=(x-3)(x+1)\) | \(x^2-4x=(x-4)x\) | \(x^2-4x-12=(x-6)(x+2)\) |
| 19 | 2 | 1 | \(x^2-3x=(x-3)x\) | \(x^2-2x-8=(x-4)(x+2)\) | \(x^2-9x+18=(x-6)(x-3)\) |
| 23 | 3 | 2 | \(x^3-2x^2-4x+3=(x-3)(x^2+x-1)\) | \(x^3-4x^2-5x+20=(x-4)(x^2-5)\) | \(x^3-4x^2-16x+24\) |
| 29 | 3 | 2 | \((x-3)(x^2+2x-1)\) | \((x-4)(x^2-2x-1)\) | \((x-6)(x^2+2x-1)\) |
| 31 | 3 | 2 | \((x-3)(x^2-x-1)\) | \((x-4)(x^2+2x-4)\) | \((x-6)(x^2-2x-3)\) |
| 37 | 3 | 2 | \((x-3)x(x+2)\) | \((x-4)(x-1)(x+3)\) | \((x-6)(x^2-x-6)\) |

For \(D=11,17,19,23\) the actual Brandt matrices are computed and satisfy \(T_2T_3=T_6\) exactly, e.g.
\[
T_2^{(11)}=\begin{pmatrix}1&2\\3&0\end{pmatrix},\qquad
T_3^{(11)}=\begin{pmatrix}2&2\\3&1\end{pmatrix},\qquad
T_2T_3=\begin{pmatrix}8&4\\6&6\end{pmatrix}=T_6 .
\]
The eigenvalues of \(T_p\) on \(V_D^0\) are algebraic integers satisfying \(|a_p|\le 2\sqrt p\) (Ramanujan–Petersson, proved by Deligne for holomorphic weight \(2\) forms; this is used only as a check in [x26.out](x26.out), not as an input to the proofs).

### Proposition 7.3 (indefinite Hecke module \(H^1(X_D)\))
Let \(D\) be squarefree with \(\omega(D)\) even.  Then as a Hecke module
\[
H^1(X_D,\mathbb C)\cong \bigoplus_{f\in\mathrm{New}(D)/\mathrm{Gal}} H^1(X_D,\mathbb C)_f,
\qquad \dim_{\mathbb C}H^1(X_D,\mathbb C)_f=2\deg f,\quad
\dim_{\mathbb C}H^{1,0}(X_D)_f=\deg f,
\]
where \(f\) runs over Galois orbits of weight-\(2\) newforms of level \(D\); in particular \(g(X_D)=\dim S_2^{\mathrm{new}}(\Gamma_0(D))\) and
\[
L\bigl(H^1(X_D),s\bigr)=\prod_{f\in\mathrm{New}(D)/\mathrm{Gal}}L(f,s).
\tag{7.2}
\]
For \(D=26\), \(g=2\), the two rational newforms \(f_1,f_2\) give
\(L(H^1(X_{26}),s)=L(f_1,s)L(f_2,s)=L(E_{26a1},s)L(E_{26b1},s)\).

#### Proof
This is the Jacquet–Langlands correspondence (Q5) together with the Eichler–Shimura isomorphism \(H^{1,0}(X_D)\cong S_2^{\mathrm{new}}(\Gamma_0(D))\) for the quaternion algebra \(B_D\) of level \(1\) (the level is \(D\) on the \(\mathrm{GL}_2\) side).  The dimension equality was checked for all \(D\le100\) in Theorem 2.1's computation. \(\square\)

---

## 8. Explicit example: the torsion-free genus-2 curve \(X_{26}\)

For \(D=26=2\cdot 13\): \(\omega(26)=2\) even, so \(B_{26}\) is indefinite; \(\varphi(26)=12\), \(e_2(26)=0\), \(e_3(26)=0\). Hence \(X_{26}\) is a smooth compact Riemann surface of genus
\[
g=1+\frac{12}{12}=2,\qquad A_{26}=4\pi.
\]
It is the smallest torsion-free Shimura curve (genus \(2\)); the next examples are \(X_{35}\) and \(X_{39}\) (genus \(3\)).

### 8.1 Spectral data
By Theorem 4.3 with \(\varphi(26)/12=1\),
\[
\Theta_{26}(t)=\frac1t-\frac13+\frac{t}{15}-\frac{4t^2}{315}+\frac{t^3}{315}-\cdots+O(e^{-c/t}).
\]
By Theorem 5.1 and Corollary 5.2,
\[
\operatorname*{Res}_{s=1}\zeta_{26}(s)=1,\quad
\zeta_{26}(0)=-\frac43,\quad
\zeta_{26}(-1)=-\frac1{15},\quad
\zeta_{26}(-2)=-\frac8{315},\quad
\zeta_{26}(-3)=-\frac{2}{105}.
\]
The Weyl law reads \(N_{26}(T)\sim T\).

### 8.2 Holomorphic forms and Hecke eigenvalues
The space \(S_2^{\mathrm{new}}(\Gamma_0(26))\) is \(2\)-dimensional with basis of rational newforms (from [x26.out](x26.out)):
\[
\begin{aligned}
f_1&=q-q^2+q^3+q^4-3q^5-q^6-q^7-q^8-2q^9+3q^{10}+6q^{11}+\cdots,\\
f_2&=q+q^2-3q^3+q^4-q^5-3q^6+q^7+q^8+6q^9-q^{10}-2q^{11}+\cdots .
\end{aligned}
\]
They correspond to the elliptic curves
\[
E_{26a1}: y^2+xy+y=x^3-5x-8,\qquad
E_{26b1}: y^2+xy+y=x^3-x^2-3x+3
\]
of conductor \(26\).  Direct point counting over \(\mathbb F_p\) (exact enumeration in [x26.sage](x26.sage)) verifies \(a_p(f_i)=p+1-\#E_i(\mathbb F_p)\) for all \(3\le p\le37\), \(p\ne13\):

| \(p\) | 3 | 5 | 7 | 11 | 17 | 19 | 23 | 29 | 31 | 37 |
|---|---|---|---|---|---|---|---|---|---|---|
| \(a_p(f_1)\) | 1 | \(-3\) | \(-1\) | 6 | \(-3\) | 2 | 0 | 6 | \(-4\) | \(-7\) |
| \(a_p(f_2)\) | \(-3\) | \(-1\) | 1 | \(-2\) | \(-3\) | 6 | \(-4\) | 2 | 4 | 3 |
| sum | \(-2\) | \(-4\) | 0 | 4 | \(-6\) | 8 | \(-4\) | 8 | 0 | \(-4\) |

The Hasse bound \(|a_p|\le2\sqrt p\) is verified as well.  Thus \(L(H^1(X_{26}),s)=L(E_{26a1},s)L(E_{26b1},s)\) has degree-\(4\) Euler factors at \(p\notin\{2,13\}\).

### 8.3 Comparison with \(X_0(26)\)
Both \(X_0(26)\) and \(X_{26}\) have genus \(2\) and the same space of weight-\(2\) newforms.  But \(X_0(26)\) is noncompact with \(4\) cusps, so its Laplacian has continuous spectrum (Eisenstein series) and its spectral theory is entirely different from the compact torsion-free \(X_{26}\), whose Laplacian has purely discrete spectrum and whose spectral zeta has the exact properties of Theorem 5.1.  Thus \(X_{26}\) is a genuine compact non-abelian KK internal space with arithmetic Hecke data identical to \(X_0(26)\)'s newforms.

---

## 9. Numerical and symbolic verification

All scripts were run in this directory; outputs are saved.  We summarize what is verified and with what precision.

1. **[geometry.sage](geometry.sage) → [geometry.out](geometry.out).**
   - For every squarefree \(D\le100\): computes \(\varphi(D),e_2(D),e_3(D)\), type (definite/indefinite), genus/class-number formula, area/\(\pi\), torsion-free flag.
   - For every indefinite \(D\le100\): compares the genus formula with Sage's exact \(\dim S_2^{\mathrm{new}}(\Gamma_0(D))\) (all agree).
   - For every prime \(D\le97\): compares the Eichler class number formula with Sage's exact Brandt module dimension (all agree).
   - Lists the torsion-free discriminants \(D\le100\): \(26,35,39,65,74,91,95\).

2. **[def_check.sage](def_check.sage) → [def_check.out](def_check.out).**  Checks \(h(D)=1+\dim S_2^{\mathrm{new}}(\Gamma_0(D))\) for the composite squarefree definite discriminants \(D=30,42,66,70,78\).

3. **[brandt.sage](brandt.sage) → [brandt.out](brandt.out).**  For primes \(D\le79\), exact integer Brandt matrices and characteristic polynomials of \(T_2,T_3,T_5\), exact factorization check against the \((x-(p+1))\) Eisenstein factor times the newform characteristic polynomial, actual Brandt matrices for \(D=11,17,19,23\), and exact multiplicativity \(T_2T_3=T_6\).

4. **[x26.sage](x26.sage) → [x26.out](x26.out).**  Exact \(q\)-expansions to \(q^{30}\) of the two newforms of level \(26\); direct enumeration of \(\#E(\mathbb F_p)\) for the elliptic curves \(26a1\), \(26b1\) at \(p=3,5,7,11,17,19,23,29,31,37\); verification that \(a_p(f_i)=p+1-\#E_i(\mathbb F_p)\); Hasse bound check; genus checks for \(X_0(26)\) and \(X_{26}\).

5. **[heat_coeffs.py](heat_coeffs.py) → [heat_coeffs.out](heat_coeffs.out).**
   - Exact rational values of \(a_0,\dots,a_9\) in (4.1) and \(b_0,\dots,b_9\) in (4.6) using SymPy Bernoulli numbers.
   - Exact rational table for all torsion-free \(D\le100\): \(\varphi(D),g,\operatorname{Res}_{s=1}\zeta_D,\zeta_D(0),\zeta_D(-1),\zeta_D(-2)\).
   - High-precision (80 decimal digits) numerical evaluation of \(J(t)\) and \(I(t)\) at \(t=10^{-3},3\cdot10^{-4},10^{-4}\), compared with the partial sum of the first \(9\) terms; scaled errors at \(t=10^{-4}\) are \(1.898\times10^{-40}\) for \(I(t)\) and the error scales like \(t^9\) as predicted (see output).  This certifies the coefficients and sign conventions in (4.1)–(4.6).

6. **Exact check \(c_0=(\varphi(D)/12)b_0-1=-(g+2)/3\)** for all torsion-free \(D\le100\) (in `heat_coeffs.py`; asserts passed).

No numerical approximation of the actual Laplace eigenvalues \(\lambda_j\) of \(X_{26}\) is attempted; this remains open (see ledger).

---

## 10. Ledger: proved / computed / open

### Proved (from standard inputs (Q1)–(Q7), all stated in Section 1)
| Item | Statement | Status |
|---|---|---|
| Theorem 2.1 | Compactness, area \(\frac{\pi}{3}\varphi(D)\), genus formula, elliptic point counts, torsion-free criterion for \(X_D\) | proved from (Q1)–(Q3) |
| Proposition 3.1 | Discrete spectral decomposition, JL identification, \(H^{1,0}\cong S_2^{\mathrm{new}}\) | proved from (Q5) |
| Theorem 3.2 | Exact Selberg trace formula for compact torsion-free \(X_D\) | standard input (Q4), stated and specialized |
| Corollary 3.3 | Weyl law \(N_D(T)\sim \frac{\varphi(D)}{12}T\) | proved from (Q4) + Karamata |
| Lemmas 4.1–4.2 | Exact \(J(t),I(t)\) asymptotic expansions with Bernoulli coefficients | proved |
| Theorem 4.3 | Exact heat-trace expansion \(\Theta_D(t)=\frac{\varphi(D)}{12}I(t)+O(e^{-c/t})\) | proved |
| Theorem 5.1 | Meromorphic continuation, single pole at \(s=1\) residue \(\frac{\varphi(D)}{12}\), values at \(s=0,-k\) | proved |
| Theorem 5.3 | Determinant formula and Selberg zeta functional equation | proved from (Q6) |
| Theorem 6.1 | No finite linear combination of abelian \(Z_{R_i}\) equals \(\zeta_D\) | proved (Chebyshev system + pole orders) |
| Propositions 6.2–6.3 | Residue transcendence/coincidence at 0 | proved |
| Theorem 7.1 | Eichler class number formula \(h(D)=\frac{\varphi(D)}{12}+\frac{e_2}4+\frac{e_3}3=1+\dim S_2^{\mathrm{new}}\) | proved from (Q2),(Q5) |
| Proposition 7.3 | \(L(H^1(X_D),s)=\prod L(f,s)\) | proved from (Q5) |

### Computed / certified
- All geometric invariants and dimension comparisons for squarefree \(D\le100\) ([geometry.out](geometry.out), [def_check.out](def_check.out)).
- Exact Brandt matrices/characteristic polynomials for all primes \(D\le79\) ([brandt.out](brandt.out)).
- Exact level-26 newforms, elliptic curves and point counts for \(p\le37\) ([x26.out](x26.out)).
- Exact rational coefficients \(a_0,\dots,a_9,b_0,\dots,b_9\) and residues/values for torsion-free \(D\le100\) ([heat_coeffs.out](heat_coeffs.out)).
- 80-digit numerical verification of the \(J(t),I(t)\) expansions ([heat_coeffs.out](heat_coeffs.out)).

### Open / not proved here
- Explicit numerical computation of the Laplace eigenvalues \(\lambda_j\) of \(X_{26}\) (and of \(\det'\Delta_{X_{26}}\), \(Z_D(1)\)) — a serious spectral-geometry computation requiring uniformization of \(X_{26}\).
- A closed form for \(\det'\Delta_{X_D}\) or for \(Z_D(1)\) in terms of Dedekind/Hecke \(L\)-values; (5.6) reduces it to the Selberg zeta at \(1\) and its derivative, which are not known in closed form.
- Exact heat-trace coefficients for non-torsion-free \(X_D\) (\(D=6,10,14,\ldots\)): the orbifold trace formula includes elliptic terms; our geometry is computed, but the analytic expansion is restricted to torsion-free \(D\).
- A full proof of the sharp Weyl error \(O(T^{1/2}/\log T)\) (we quote Selberg; we prove only the leading term).
- Higher-rank number-field analogues (quaternion algebras over number fields, \(\mathrm{GL}_2\) over \(K\) with Hilbert–Blumenthal or quaternionic Shimura varieties): not attempted.

### Failed attempts / dead ends (recorded honestly)
- **Attempt to derive \(\zeta_D\) as a Dirichlet series over conductors.**  Impossible: the abelian formula \(Z_R(s)\) has double poles at negative integers, while \(\zeta_D\) is holomorphic there (Theorem 6.1).  Even scalar equality fails already at \(s=-1\).
- **Attempt to identify \(\zeta_D\) with a finite combination of Dedekind zeta ratios.**  Ruled out by Theorem 6.1 for combinations of the \(C_{\mathbb Q}^1\) form; no natural candidate of Hecke \(L\)-function type has the correct single-pole/entire structure with residue \(g-1\).
- **Attempt to use Sage's `BrandtModule` for composite squarefree \(D\).**  Sage 10.8 restricts `BrandtModule(N, weight=2)` to prime \(N\); worked around by using prime discriminants for explicit Brandt matrices and by checking the composite definite cases through \(h(D)=1+\dim S_2^{\mathrm{new}}(\Gamma_0(D))\) with modular forms.
- **Attempt to find a simple closed formula for \(\det'\Delta_{X_{26}}\).**  The exact JSS/Sarnak formula still involves \(Z_{26}(1)\) and \(Z_{26}'(1)\), which are not expressible through elementary constants; this is recorded as an open problem rather than claimed.
- **Attempt to treat orbifold cases \(D=6,10,14,\ldots\) uniformly.**  We restricted the spectral-zeta theorem to torsion-free discriminants; for the orbifold cases only the geometric invariants are certified here.

---

## Appendix A. Details of the standard inputs and their scope

* **Quaternion algebras (Q1).**  Standard; see e.g. Vignéras, *Arithmétique des algèbres de quaternions*, or Voight, *Quaternion Algebras* (GTM 288).  The parity condition on the ramification set is the Hilbert reciprocity law.
* **Eichler mass/class number formula (Q2).**  See Eichler (1955), Vignéras, or Voight for the class number formula; the optimal embedding counts \(e_m(D)\) are standard (Eichler's embedding formula).
* **Eichler volume formula (Q3).**  See Vignéras or Voight (the volume of the Shimura curve of squarefree discriminant \(D\) is \(\frac{\pi}{3}\prod_{p\mid D}(p-1)\)); this is the indefinite counterpart of the mass formula.
* **Selberg trace formula (Q4).**  Standard form for compact torsion-free quotients; see Hejhal, *The Selberg trace formula for \(\mathrm{PSL}(2,\mathbb R)\)*, Vol. I/II, or Iwaniec, *Spectral methods of automorphic forms*.  We use the convention \(g(u)=\frac1{2\pi}\int h(r)e^{-iru}dr\).
* **Jacquet–Langlands (Q5).**  Jacquet–Langlands (1970), *Automorphic forms on \(\mathrm{GL}(2)\)*; see also Voight, *Quaternion Algebras*, Chapters 33–34 for the quaternionic formulation.  The local correspondence at ramified primes sends the Steinberg/weight-\(2\) discrete series to the weight-\(2\) algebraic modular forms on the definite quaternion algebra, and the \(\infty\)-type weight \(2\) discrete series to holomorphic forms.
* **Determinant formula (Q6).**  Sarnak, *Determinants of Laplacians*, Comm. Math. Phys. 110 (1987), 113–120; exact orbifold version with explicit constants: Jorgenson, Smajlović, Spilioti, *Determinants of twisted Laplacians and the twisted Selberg zeta function*, arXiv:2512.16681, Corollary 8.3.1–8.3.2.  The simplification \(Z_I'(1)/Z_I(1)=2(g-1)\gamma\) uses \(G'(2)/G(2)=\frac12\log(2\pi)-\frac12-\gamma\), checked numerically and derivable from the standard Barnes \(G\) identity quoted in Theorem 5.3.
* **Weyl law (Q7).**  Leading term proved above; sharp error is Selberg's (see Iwaniec, Chapter 11, or Hejhal Vol. II).  We do not use the sharp error in any other theorem.

## Appendix B. Notation index

* \(D\): squarefree integer \(>1\); \(\omega(D)=\#\{p:p\mid D\}\).
* \(B_D\): quaternion algebra over \(\mathbb Q\) with finite ramification set \(\{p\mid D\}\).
* \(X_D\): compact Shimura curve \(B_D^\times(\mathbb Q)\backslash B_D^\times(\mathbb A)/K_\infty K_f\) for \(\omega(D)\) even.
* \(V_D\): finite-dimensional space of weight-\(2\) algebraic modular forms for definite \(B_D\) (\(\omega(D)\) odd).
* \(e_m(D)=\prod_{p\mid D}(1-(-m/p))\), \(m=2,3\).
* \(\Delta_D\): Laplace–Beltrami operator on \(X_D\); \(0=\lambda_0<\lambda_1\le\cdots\).
* \(\Theta_D(t)=\operatorname{Tr}(e^{-t\Delta_D})=\sum_{j\ge0}e^{-t\lambda_j}\).
* \(\zeta_D(s)=\sum_{j\ge1}\lambda_j^{-s}\).
* \(Z_D(s)\): Selberg zeta function of \(X_D\).
* \(J(t)=2\int_0^\infty r\tanh(\pi r)e^{-tr^2}dr\), \(I(t)=e^{-t/4}J(t)\), coefficients \(a_k,b_k\) in (4.1), (4.6).
* \(Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)\): abelian \(C_{\mathbb Q}^1\) spectral zeta.

---

*End of report.*
