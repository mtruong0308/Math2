# Fractional integrals, complex powers and Bernstein–Sato data at plane curve singularities

*Swarm `smy4yer44`, member `m7`, direction `d4` (complex powers and fractional calculus near singularities).*

## 0. Summary of results

This report proves a compact package of exact results linking fractional calculus to the local algebraic geometry of curve singularities.

1. **Fractional-integral semigroup of a branch.** For an irreducible algebroid plane curve branch \(O\subset\mathbb C\{t\}\) with uniformizer \(t\), define
   \[
   S(O):=\{n\in\mathbb Z_{\ge0}: I^n(O)\subseteq O\},
   \]
   where \(I^n\) is the Riemann–Liouville \(n\)-fold integral from \(0\). Then \(S(O)\) is a numerical semigroup whose conductor is the conductor \(c(O)\) of the branch, and \(S(O)\subseteq\Gamma(O)\), the value semigroup. Moreover \(S(O)=\Gamma(O)\) **iff** the branch is monomial in the chosen uniformizer, \(O=\mathbb C\{t^{\Gamma(O)}\}\). For a monomial branch \(\Gamma=\langle a,b\rangle\) with \(\gcd(a,b)=1\) this recovers \(\Gamma\), \(\delta=(a-1)(b-1)/2\), \(c=\mu=(a-1)(b-1)\) and \(\operatorname{lct}=1/a+1/b\). For a general branch the inclusion can fail: the two equisingular branches \(x=t^3,\ y=t^4\) (monomial) and \(x=t^3,\ y=t^4+t^5\) have the same \(\Gamma=\langle3,4\rangle\), but their fractional-integral semigroups are respectively \(\{0,3,4,6,\dots\}\) and \(\{0,3\}\cup\{n\ge6\}\). Thus \(S(O)\) is not a topological invariant of the singularity.

2. **Fractional-derivative no-go.** For an irreducible branch \(O\), no positive-order Riemann–Liouville fractional derivative preserves \(O\), except in the smooth case \(O=\mathbb C\{t\}\): if \(s\notin\mathbb Z\), \(D^s(1)=t^{-s}/\Gamma(1-s)\notin O\); if \(s=n\in\mathbb Z_{>0}\) and \(D^n(O)\subseteq O\), then the conductor \(c(O)\) would not be minimal unless \(c(O)=0\).

3. **Two smooth branches: mixed fractional orders recover the intersection multiplicity.** For two smooth branches meeting with intersection multiplicity \(k\ge1\), with branchwise fractional orders \((n_1,n_2)\),
   \[
   I^{(n_1,n_2)}(O)\subseteq O\iff n_1=n_2\ \text{ or }\ (n_1\ge k\ \text{and}\ n_2\ge k).
   \]
   Hence \(k=\min\{n\ge0: I^{(n,n+1)}(O)\subseteq O\}\). For the normal form \(f_k=y(y-x^k)\) one has \(\delta=k\), \(\mu=2k-1\), \(\operatorname{lct}(f_k)=(k+1)/(2k)\), and
   \[
   b_{f_k}(s)=(s+1)\prod_{i=0}^{2k-2}\left(s+\frac{k+1+i}{2k}\right).
   \]

4. **Weighted-ball complex powers and exact local zeta poles.** For a weighted homogeneous plane germ \(f\) of degree \(1\) with weights \(w_1,w_2\) and isolated singularity at \(0\), put \(\lambda=w_1+w_2\). On the weighted ball \(B_W=\{ |x|^{1/w_1}+|y|^{1/w_2}<1\}\),
   \[
   Z_f(c):=\int_{B_W}|f|^{-2c}\,dA_x\,dA_y
   =\frac{A_f(c)}{2(\lambda-c)},\qquad
   A_f(c)=\int_{\Sigma_W}|f|^{-2c}\,d\sigma_W .
   \]
   Here \(A_f\) is holomorphic in \(\Re c<1\) and positive for real \(c<1\), \(\operatorname{lct}_0(f)=\min(1,\lambda)\), and for \(\lambda<1\), \(Z_f\) has a simple pole at \(c=\lambda\) with residue \(-A_f(\lambda)/2<0\). For \(f=x^2+y^2\) (the \(\lambda=1\) collision) the exact formula is
   \[
   Z_{A_1}(c)=\pi^2\,2^{-2c}\frac{\Gamma(1-c)^2}{\Gamma(3-2c)},\qquad \Re c<1,
   \]
   with a double pole of coefficient \(\pi^2/4\) at \(c=1\), matching the double root \(-1\) of \(b_{x^2+y^2}(s)=(s+1)^2\). For \(f=xy\) on the unit ball the exact formula is \(\pi^2\Gamma(1-c)^2/\Gamma(3-2c)\), with double pole coefficient \(\pi^2\).

5. **Fractional derivatives of Gelfand–Leray periods and Bernstein–Sato resonances.** For weighted homogeneous \(f\) of degree \(1\) with isolated singularity and monomial basis \(x^iy^j\) of the Jacobian algebra, let \(\eta_{ij}=x^iy^j dx\wedge dy/df\). Then every period \(P(t)=\int_\gamma\eta_{ij}\) on the Milnor fiber \(f=t\) satisfies \(P(t)=t^{\alpha_{ij}-1}P(1)\) with \(\alpha_{ij}=(i+1)w_1+(j+1)w_2\); hence
   \[
   D_t^s P(t)=\frac{\Gamma(\alpha_{ij})}{\Gamma(\alpha_{ij}-s)}\,t^{\alpha_{ij}-s-1}P(1),
   \]
   and for \(P(1)\ne0\), \(D_t^sP\equiv0\) iff \(s\in\alpha_{ij}+\mathbb Z_{\ge0}\). For Brieskorn–Pham \(f=x^a+y^b\), the \(\alpha_{ij}\) are precisely the spectral numbers and, up to sign, the roots of the reduced Bernstein–Sato polynomial \(\widetilde b_f(s)=b_f(s)/(s+1)\); the smallest positive resonance order is \(\alpha_{00}=1/a+1/b=\operatorname{lct}(f)\).

All new statements are proved in §§1–5. Imported classical facts are explicitly identified in §6 and in `sources.md`. Numerical and symbolic checks are collected in `verify.py`; the saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 1. Conventions and basic facts

### 1.1 Riemann–Liouville fractional calculus

For a holomorphic germ \(f\) at \(0\in\mathbb C\), the Riemann–Liouville integral of order \(s\) with base \(0\) is
\[
(I^sf)(t)=\frac1{\Gamma(s)}\int_0^t (t-u)^{s-1}f(u)\,du\qquad(\Re s>0),
\tag{1.1}
\]
and the fractional derivative is
\[
D^sf=\frac{d^m}{dt^m}I^{m-s}f,\qquad m-1<\Re s<m
\tag{1.2}
\]
(with analytic continuation in \(s\); see `sources.md` for standard references). On monomials \(t^k\), \(k\in\mathbb Z_{\ge0}\),
\[
I^s(t^k)=\frac{\Gamma(k+1)}{\Gamma(k+s+1)}t^{k+s},\qquad
D^s(t^k)=\frac{\Gamma(k+1)}{\Gamma(k+1-s)}t^{k-s}.
\tag{1.3}
\]
In particular, for \(n\in\mathbb Z_{\ge0}\),
\[
I^n(t^k)=\frac{k!}{(k+n)!}\,t^{k+n},
\tag{1.4}
\]
and \(I^{s_1}I^{s_2}=I^{s_1+s_2}\). Also
\[
D^s(t^k)\equiv0\iff k+1-s\in\mathbb Z_{\le0}\iff s\in k+1+\mathbb Z_{\ge0},
\tag{1.5}
\]
because \(1/\Gamma\) is entire with simple zeros at \(0,-1,-2,\dots\).

### 1.2 Curve branches

Let \(O\subset\mathbb C\{t\}\) be the local ring at the origin of a reduced irreducible plane curve branch, with normalization \(\widetilde O=\mathbb C\{t\}\). Here \(t\) is any uniformizer. We write
\[
\Gamma(O):=\{v_t(g):g\in O\setminus\{0\}\}\cup\{0\}\subset\mathbb Z_{\ge0}
\]
for its value semigroup, \(\delta(O)=\dim_{\mathbb C}(\widetilde O/O)\) for its delta invariant, and
\[
\mathfrak c(O)=t^{c(O)}\mathbb C\{t\}
\]
for its conductor, i.e. \(c(O)\) is the smallest integer \(n\) with \(t^n\mathbb C\{t\}\subseteq O\). Standard local curve theory gives:
- \(\Gamma(O)\) is a numerical semigroup, and \(c(O)\) is its conductor, i.e. the smallest \(c\) with all integers \(\ge c\) in \(\Gamma(O)\);
- for a plane branch, \(\Gamma(O)\) is symmetric, \(c(O)=2\delta(O)\), and the Milnor number is \(\mu(O)=2\delta(O)\) (since \(\mu=2\delta-r+1\), \(r=1\));
- for a plane branch with multiplicity \(m=\operatorname{ord}_0(f)\) and second minimal semigroup generator \(v_1\) (equivalently the first Puiseux exponent divided by the multiplicity, written \(v_1/m\)), the log canonical threshold is
  \[
  \operatorname{lct}_0(f)=\frac1m+\frac1{v_1}.
  \tag{1.6}
  \]
We use the analytic characterization \(\operatorname{lct}_0(f)=\sup\{c>0: |f|^{-2c}\in L^1_{\mathrm{loc}}\}\) of the log canonical threshold (equivalently the first jumping number of the multiplier ideal; see `sources.md`). These classical facts are collected in §6 and `sources.md`.

### 1.3 Bernstein–Sato polynomial and spectrum

For \(f\in\mathbb C\{x,y\}\) with isolated singularity at \(0\), \(b_f(s)\in\mathbb C[s]\) denotes the (local) Bernstein–Sato polynomial. We shall use the following classical theorem of Malgrange and its standard consequence for weighted homogeneous germs (see §6): if \(f\) is weighted homogeneous of degree \(1\) with positive rational weights \(w_1,w_2\) and has an isolated singularity at \(0\), and if \(M\) is the set of exponent pairs \((i,j)\) of a monomial basis of the Jacobian algebra \(\mathbb C\{x,y\}/(\partial_xf,\partial_yf)\), then
\[
b_f(s)=(s+1)\prod_{(i,j)\in M}
  \bigl(s+{(i+1)w_1+(j+1)w_2}\bigr).
\tag{1.7}
\]
The numbers \(\alpha_{ij}=(i+1)w_1+(j+1)w_2\) are the spectral numbers of \(f\); the roots of the reduced polynomial \(\widetilde b_f(s)=b_f(s)/(s+1)\) are precisely \(-\alpha_{ij}\).

---

## 2. Fractional integration on curve branches

### 2.1 Monomial (toric) branches

Let \(\Gamma\subset\mathbb Z_{\ge0}\) be a numerical semigroup and let
\[
O_\Gamma:=\Bigl\{\sum_{\gamma\in\Gamma}a_\gamma t^\gamma\ \text{convergent}\Bigr\}\subset\mathbb C\{t\}
\]
be the corresponding monomial curve local ring (equivalently the completion of the semigroup algebra; for \(\Gamma=\langle a_1,\dots,a_r\rangle\) this is the local ring of \(t\mapsto(t^{a_1},\dots,t^{a_r})\)).

**Theorem 2.1 (fractional-integral semigroup of a monomial branch).**
*For every integer \(n\ge0\),*
\[
I^n(O_\Gamma)\subseteq O_\Gamma\iff n\in\Gamma.
\]
*If \(n\in\Gamma\), then \(I^n(O_\Gamma)=t^nO_\Gamma\) and \(\dim_{\mathbb C}O_\Gamma/t^nO_\Gamma=n\). Moreover, if \(s>0\) is not an integer, then \(I^s(O_\Gamma)\not\subseteq O_\Gamma\). Consequently,*
\[
S(O_\Gamma):=\{s\ge0:\ I^s(O_\Gamma)\subseteq O_\Gamma\}=\Gamma.
\tag{2.1}
\]

**Proof.** Necessity: if \(I^n(O_\Gamma)\subseteq O_\Gamma\), then \(I^n(1)=t^n/n!\in O_\Gamma\), so \(n\in\Gamma\) (and \(n\in\mathbb Z\)).

Sufficiency and equality: if \(n\in\Gamma\), then for \(\gamma\in\Gamma\),
\[
I^n(t^\gamma)=\frac{\gamma!}{(\gamma+n)!}t^{\gamma+n}\in t^nO_\Gamma\subseteq O_\Gamma,
\]
because \(\gamma+n\in\Gamma\). Conversely, given \(h=\sum_{\gamma\in\Gamma}b_\gamma t^{\gamma+n}\in t^nO_\Gamma\), the series
\[
g(t)=\sum_{\gamma\in\Gamma}b_\gamma\,\frac{(\gamma+n)!}{\gamma!}\,t^\gamma
\]
converges whenever \(h\) converges (the scalar factor grows only polynomially in \(\gamma\)) and has support in \(\Gamma\), so \(g\in O_\Gamma\) and \(I^ng=h\). Hence \(I^n(O_\Gamma)=t^nO_\Gamma\). For the codimension, both \(O_\Gamma\) and \(t^nO_\Gamma\) are cofinite subspaces in \(\mathbb C\{t\}\). The complement \(\mathbb Z_{\ge0}\setminus(n+\Gamma)\) consists of the \(n\) integers \(0,1,\dots,n-1\) (all missing because \(0+n=n\) is the smallest element of \(n+\Gamma\)) together with the \(\delta\) shifts \(n+\text{gap}\); hence its cardinality is \(n+\delta(O_\Gamma)\). Since \(\mathbb C\{t\}/O_\Gamma\) has dimension \(\delta\), \(\dim O_\Gamma/t^nO_\Gamma=n\).

For noninteger \(s>0\), \(I^s(1)=t^s/\Gamma(s+1)\notin O_\Gamma\), since every nonzero element of \(O_\Gamma\) has integer valuation. ∎

**Corollary 2.2 (monomial plane branches).** Let \(a,b\ge2\) with \(\gcd(a,b)=1\), and let \(O_{a,b}\) be the branch \(x=t^a,\ y=t^b\). Then
\[
S(O_{a,b})=\Gamma=\langle a,b\rangle,\qquad
\delta=\frac{(a-1)(b-1)}2,\qquad
c=\mu=(a-1)(b-1),\qquad
\operatorname{lct}_0(f)=\frac1a+\frac1b.
\]
Here the first three equalities are the Sylvester gap count for \(\langle a,b\rangle\) and plane-branch duality, and the last is (1.6) with \(m=\min(a,b)\), \(v_1=\max(a,b)\) (equivalently the weighted-homogeneous formula of Theorem 4.2 with weights \(1/a,1/b\)).

### 2.2 General branches, conductor and the fractional-integral semigroup

Now let \(O\) be an arbitrary irreducible branch with normalization \(\widetilde O=\mathbb C\{t\}\), not necessarily monomial.

**Theorem 2.3 (conductor and the \(S\)-semigroup).**
*Let \(O\subset\mathbb C\{t\}\) be an irreducible branch.*
1. *For every integer \(n\ge0\), \(I^n(\widetilde O)=t^n\widetilde O\). Therefore*
   \[
   I^n(\widetilde O)\subseteq O\iff n\ge c(O).
   \tag{2.2}
   \]
   *In particular, the conductor exponent is \(c(O)=\min\{n\ge0:I^n(\widetilde O)\subseteq O\}\). For a plane branch, \(c(O)=\mu(O)=2\delta(O)\).*
2. *Define \(S(O)=\{n\in\mathbb Z_{\ge0}:I^n(O)\subseteq O\}\). Then \(S(O)\) is a numerical semigroup with conductor \(c(O)\), and \(S(O)\subseteq\Gamma(O)\).*
3. *\(S(O)=\Gamma(O)\) iff \(O=\mathbb C\{t^{\Gamma(O)}\}\), i.e. the branch is monomial in the chosen uniformizer \(t\).*

**Proof.** (1) The map \(I^n:\widetilde O\to\widetilde O\) is the n-fold antiderivative with zero constants; by (1.4) its image is \(t^n\widetilde O\) (for \(h=t^ng\in t^n\widetilde O\), take \(g^{(n)}\in\widetilde O\), then \(I^n(g^{(n)})=t^ng\)). The equivalence with \(n\ge c(O)\) is the definition of the conductor.

(2) Clearly \(0\in S(O)\). If \(I^m(O)\subseteq O\) and \(I^n(O)\subseteq O\), then
\[
I^{n+m}(O)=I^n(I^m(O))\subseteq I^n(O)\subseteq O,
\]
so \(S(O)\) is a submonoid of \(\mathbb Z_{\ge0}\). If \(n\in S(O)\), then \(I^n(1)=t^n/n!\in O\), so \(n\in\Gamma(O)\); hence \(S(O)\subseteq\Gamma(O)\). If \(n\ge c(O)\), then \(I^n(O)\subseteq I^n(\widetilde O)=t^n\widetilde O\subseteq t^{c(O)}\widetilde O\subseteq O\), so all \(n\ge c(O)\) belong to \(S(O)\). Since \(c(O)-1\notin\Gamma(O)\) and \(S(O)\subseteq\Gamma(O)\), \(c(O)-1\notin S(O)\); thus the conductor of \(S(O)\) is exactly \(c(O)\).

(3) If \(S(O)=\Gamma(O)\), then for every \(\gamma\in\Gamma(O)\), \(I^\gamma(1)=t^\gamma/\gamma!\in O\), hence \(t^\gamma\in O\). The closed subring generated by all \(t^\gamma\) (\(\gamma\in\Gamma\)) is \(\mathbb C\{t^{\Gamma}\}\), so \(\mathbb C\{t^\Gamma\}\subseteq O\). Conversely, let \(f=\sum_{k\ge0}a_kt^k\in O\). Its smallest exponent with nonzero coefficient is in \(\Gamma\) (valuation). Suppose some coefficient \(a_g\) with \(g\notin\Gamma\) is nonzero; choose the smallest such \(g\). All terms with exponent \(<g\) have exponents in \(\Gamma\), hence the corresponding monomials \(t^k\) lie in \(O\); subtracting them leaves an element of \(O\) of valuation \(g\), contradiction. Thus all exponents of \(f\) lie in \(\Gamma\), so \(f\in\mathbb C\{t^\Gamma\}\). Hence \(O=\mathbb C\{t^\Gamma\}\). The reverse implication is Theorem 2.1. ∎

**Theorem 2.4 (fractional-derivative no-go).** *Let \(O\subset\mathbb C\{t\}\) be an irreducible branch. For real \(s>0\),*
\[
D^s(O)\subseteq O
\]
*holds iff \(s\in\mathbb Z_{\ge0}\) and \(O=\mathbb C\{t\}\) (the smooth case). In particular, no positive-order fractional derivative preserves the local ring of a singular branch.*

**Proof.** If \(s\notin\mathbb Z\), then
\[
D^s(1)=\frac{t^{-s}}{\Gamma(1-s)}
\]
has nonzero coefficient (since \(1-s\notin\mathbb Z_{\le0}\) when \(s\notin\mathbb Z\)) and nonintegral valuation \(-s\), so it is not in \(O\).

Let \(s=n\in\mathbb Z_{>0}\) and suppose \(D^n(O)\subseteq O\). For every \(k\in\Gamma(O)\) with \(k\ge n\), choose \(g\in O\) with \(v_t(g)=k\). By (1.5) and the leading-term rule, the leading term of \(D^ng\) is a nonzero multiple of \(t^{k-n}\); hence \(k-n\in\Gamma(O)\). Taking \(k\ge\max(c(O),n)\) (all such \(k\) are in \(\Gamma(O)\)) shows that every integer \(m\ge\max(c(O)-n,0)\) belongs to \(\Gamma(O)\). If \(c(O)>0\), this contradicts the minimality of \(c(O)\) (as \(\max(c-n,0)<c\)); if \(c(O)=0\), \(O=\mathbb C\{t\}\) is smooth and ordinary derivatives preserve \(O\). ∎

### 2.3 A sharp counterexample: fractional integration is not equisingular

The following two branches have the same value semigroup \(\Gamma=\langle3,4\rangle\) and hence the same \(\delta=3\), conductor \(c=6\), Milnor number \(\mu=6\) and log canonical threshold \(7/12\):
\[
O_{\mathrm{mon}}=\mathbb C\{t^3,t^4\},\qquad
O_{\mathrm{nm}}=\mathbb C\{t^3,\ t^4+t^5\}.
\]

**Proposition 2.5.**
\[
S(O_{\mathrm{mon}})=\{0,3,4,6,7,\dots\}=\langle3,4\rangle,
\]
*whereas*
\[
S(O_{\mathrm{nm}})=\{0,3\}\cup\{n\ge6\}=\{0,3,6,7,\dots\}.
\tag{2.3}
\]
*In particular \(4\notin S(O_{\mathrm{nm}})\) although \(4\in\Gamma(O_{\mathrm{nm}})\); the fractional-integral semigroup is not a topological/equisingularity invariant of a curve branch.*

**Proof.** For \(O_{\mathrm{mon}}\) this is Theorem 2.1. For \(O_{\mathrm{nm}}\), observe first that \(\Gamma(O_{\mathrm{nm}})=\langle3,4\rangle\): modulo \(t^6\), the ring \(O_{\mathrm{nm}}\) is spanned by \(1,\ t^3,\ t^4+t^5\), so its possible valuations below \(6\) are \(0,3,4\) (no elements of valuation \(1,2,5\)); and \(t^6=x^2\in O_{\mathrm{nm}}\), the valuations \(3\) and \(4\) generate all integers \(\ge6\), so \(\Gamma\) contains all integers \(\ge6\); there are no valuations \(1,2,5\); hence \(\Gamma=\langle3,4\rangle\), and by the standard conductor-semigroup theorem \(t^6\mathbb C\{t\}\subseteq O_{\mathrm{nm}}\).

Since \(5\notin\Gamma\), \(I^1(1),I^2(1)\notin O_{\mathrm{nm}}\). Also \(t^4\notin O_{\mathrm{nm}}\): any element of \(O_{\mathrm{nm}}\) congruent to \(t^4\) modulo \(t^6\) must be a multiple of \(t^4+t^5\) (because \(1,t^3,t^4+t^5\) are the basis modulo \(t^6\) and the coefficient of \(1,t^3\) must vanish), but no such multiple has zero coefficient of \(t^5\). Therefore \(I^4(1)=t^4/24\notin O_{\mathrm{nm}}\) and \(4\notin S(O_{\mathrm{nm}})\). The same argument shows \(1,2,4,5\notin S(O_{\mathrm{nm}})\).

Finally \(3\in S(O_{\mathrm{nm}})\): on the basis modulo \(t^6\), \(I^3(1)=t^3/6\in O_{\mathrm{nm}}\), \(I^3(t^3)=t^6/120\in t^6\mathbb C\{t\}\subseteq O_{\mathrm{nm}}\), and \(I^3(t^4+t^5)\in t^7\mathbb C\{t\}\subseteq O_{\mathrm{nm}}\); elements of order \(\ge6\) are automatically in \(O_{\mathrm{nm}}\) because \(t^6\mathbb C\{t\}\subseteq O_{\mathrm{nm}}\). All \(n\ge6\) are in \(S(O_{\mathrm{nm}})\) by Theorem 2.3(2). This proves (2.3). ∎

The same finite linear-algebra check modulo \(t^{c}\) is implemented exactly in `verify.py`; it uses that membership in \(O\) of a series is decided modulo \(t^c\) because \(t^c\mathbb C\{t\}\subseteq O\).

**Remark 2.6 (a second example).** The branch \(x=t^4,\ y=t^6+t^7\) has value semigroup \(\Gamma=\langle4,6,13\rangle\) (\(\delta=8\), \(c=16\)). Here \(4\notin S(O)\) as well: \(y=t^6+t^7\) and \(I^4(y)=\frac{6!}{10!}t^{10}+\frac{7!}{11!}t^{11}\); modulo \(t^{12}\) the only element of \(O\) with valuation \(10\) is a multiple of \(xy=t^{10}+t^{11}\), whereas the ratio of the \(t^{11}\)-coefficient to the \(t^{10}\)-coefficient of \(I^4(y)\) is \((7!/11!)/(6!/10!)=10/11\neq1\), so \(I^4(y)\notin O\). The exact finite computation in `verify.py` gives \(S(O)\cap[0,15]=\{0,12\}\), i.e. \(S(O)=\{0,12\}\cup\{n\ge16\}\), while the monomial space curve \(O_{\langle4,6,13\rangle}\) has \(S=\langle4,6,13\rangle\).

---

## 3. Two smooth branches and mixed fractional orders

Let \(C=C_1\cup C_2\) be the union of two smooth plane curve branches meeting at \(0\) with intersection multiplicity \(k\ge1\). Choosing \(y=0\) for \(C_1\) and using \(x\) as parameter on both branches, we may write \(C_2=\{y=\varphi(x)\}\) with \(\operatorname{ord}_0\varphi=k\), so \(\varphi(x)=x^ku(x)\) with \(u(0)\ne0\); the analytic change \(Y=y/u(x)\) keeps \(C_1=\{Y=0\}\) and sends \(C_2\) to \(\{Y=x^k\}\). Thus after an analytic change of coordinates,
\[
C_1=\{y=0\},\qquad C_2=\{y=x^k\},
\]
and the local ring is the subring
\[
O_k=\{(a,b)\in\mathbb C\{t\}\oplus\mathbb C\{t\}: a\equiv b\pmod{t^k}\}
\subset \widetilde O=\mathbb C\{t\}^{\oplus2},
\tag{3.1}
\]
where \(t\) is the common parameter \(x\) on both branches. We write
\[
I^{(n_1,n_2)}(a,b):=(I^{n_1}a,\ I^{n_2}b)
\]
for the branchwise Riemann–Liouville operator.

**Theorem 3.1 (mixed fractional orders and intersection multiplicity).** *Let \(O_k\) be as in (3.1). For integers \(n_1,n_2\ge0\),*
\[
I^{(n_1,n_2)}(O_k)\subseteq O_k
\iff n_1=n_2\quad\text{or}\quad (n_1\ge k\ \text{and}\ n_2\ge k).
\tag{3.2}
\]
*Consequently*
\[
k=\min\{n\ge0:\ I^{(n,n+1)}(O_k)\subseteq O_k\}.
\tag{3.3}
\]

**Proof.** If \(n_1=n_2=n\), then for \((a,b)\in O_k\), \(a-b\in t^k\mathbb C\{t\}\). Since
\[
I^n(a)-I^n(b)=I^n(a-b)\in t^{k+n}\mathbb C\{t\}\subseteq t^k\mathbb C\{t\},
\]
we get \(I^{(n,n)}(O_k)\subseteq O_k\).

If \(n_1\ge k\) and \(n_2\ge k\), then by (1.4) every series in the image of \(I^{n_i}\) has order at least \(n_i\ge k\); hence both components of \(I^{(n_1,n_2)}(a,b)\) are divisible by \(t^k\), so they are congruent modulo \(t^k\) and the pair lies in \(O_k\).

Conversely, suppose \(n_1\ne n_2\) and the right-hand side of (3.2) fails, so at least one of \(n_1,n_2\) is \(<k\); after swapping names assume \(n_1<k\). Consider \((1,1)\in O_k\). Its image under \(I^{(n_1,n_2)}\) is
\[
\left(\frac{t^{n_1}}{n_1!},\ \frac{t^{n_2}}{n_2!}\right).
\]
Since \(n_1<k\), the first component is not divisible by \(t^k\). For the pair to lie in \(O_k\), the second component must also be nonzero modulo \(t^k\), so \(n_2<k\); but then the congruence would require \(n_1=n_2\) and equal coefficients, contradicting \(n_1\ne n_2\) and \(n_1<k\). Hence the image is not in \(O_k\). This proves (3.2), and (3.3) follows by taking \(n_1=n, n_2=n+1\). ∎

**Theorem 3.2 (geometry of the normal form \(f_k\)).** Let \(f_k(x,y)=y(y-x^k)\). Then:
1. \(f_k\) has an isolated singularity at \(0\), with \(\delta=k\) and Milnor number \(\mu=2k-1\).
2. It is weighted homogeneous of degree \(1\) with weights \(w_x=\frac1{2k}\), \(w_y=\frac12\); the Jacobian algebra has monomial basis \(1,x,\dots,x^{2k-2}\).
3. The spectrum is
   \[
   \alpha_i=\frac{k+1+i}{2k}\qquad(0\le i\le2k-2),
   \qquad \min_i\alpha_i=\frac{k+1}{2k},\qquad \max_i\alpha_i=\frac{3k-1}{2k}=2-\frac{k+1}{2k}.
   \]
4. \(\operatorname{lct}_0(f_k)=\frac{k+1}{2k}\), and the Bernstein–Sato polynomial is
   \[
   b_{f_k}(s)=(s+1)\prod_{i=0}^{2k-2}\left(s+\frac{k+1+i}{2k}\right).
   \tag{3.4}
   \]
5. The fractional-order threshold \(k\) of Theorem 3.1 equals the intersection multiplicity, the delta invariant \(\delta=k\), and \((\mu+1)/2\).

**Proof.** The weighted homogeneity is immediate: \(y^2\) and \(x^ky\) both have weight \(1\) under \(w_x=1/(2k),w_y=1/2\). The gradient ideal is
\[
(\partial_x f_k,\partial_y f_k)=(-kx^{k-1}y,\ 2y-x^k).
\]
Modulo \(2y-x^k\) one has \(y=x^k/2\), hence \(x^{k-1}y=x^{2k-1}/2\); the quotient is \(\mathbb C\{x\}/(x^{2k-1})\), of dimension \(2k-1\), with basis \(1,x,\dots,x^{2k-2}\). Thus \(\mu=2k-1\). The two branches \(y=0\) and \(y=x^k\) are smooth, with intersection multiplicity \(k\) and individual delta invariants \(0\); the standard additivity \(\delta=\sum\delta_i+\sum_{i<j}I_{ij}\) gives \(\delta=k\), and \(\mu=2\delta-r+1=2k-2+1=2k-1\) with \(r=2\), consistent with the computation.

The spectral numbers are obtained from (1.7): \(w(x^i)=i/(2k)\), so \(\alpha_i=w(x^i)+w_x+w_y=i/(2k)+1/(2k)+1/2=(k+1+i)/(2k)\). Their minimum is \((k+1)/(2k)\). By Theorem 4.2 below, \(\operatorname{lct}_0(f_k)=\min(1,w_x+w_y)=(k+1)/(2k)\) (for \(k\ge1\) this is \(\le1\), with equality only \(k=1\)). Formula (3.4) is (1.7). ∎

For \(k=1\), \(f_1=xy\) (after linear change) is the ordinary node and (3.4) reads \(b=(s+1)^2\). For \(k=2\), \(b=(s+1)^2(s+3/4)(s+5/4)\).

---

## 4. Complex powers, weighted balls and local zeta poles

### 4.1 Weighted polar coordinates and the lct

Let \(f\in\mathbb C\{x,y\}\) be weighted homogeneous of degree \(1\) for positive rational weights \(w_1,w_2>0\), with an isolated singularity at \(0\). Set
\[
\lambda:=w_1+w_2,\qquad
\rho(x,y):=|x|^{1/w_1}+|y|^{1/w_2},\qquad
B_W:=\{\rho<1\},\qquad
\Sigma_W:=\{\rho=1\}.
\tag{4.1}
\]
For \(x,y\ne0\), write
\[
x=\rho^{w_1}r^{w_1}e^{i\theta},\qquad
y=\rho^{w_2}(1-r)^{w_2}e^{i\phi},
\qquad 0<r<1,\quad 0\le\theta,\phi<2\pi.
\tag{4.2}
\]
A direct Jacobian computation gives
\[
dA_x\,dA_y
=w_1w_2\,\rho^{2\lambda-1}r^{2w_1-1}(1-r)^{2w_2-1}
\,d\rho\,dr\,d\theta\,d\phi ,
\tag{4.3}
\]
where \(dA_x\) denotes Lebesgue measure on \(\mathbb C\). (In terms of \(a=1/w_1,b=1/w_2\), this is the determinant computation implemented symbolically in `verify.py`.)

Because \(f\) is weighted homogeneous of degree \(1\), \(f(\rho^{w_1}\xi,\rho^{w_2}\eta)=\rho f(\xi,\eta)\); hence for \(c\) with \(\Re c<\min(1,\lambda)\),
\[
Z_f(c):=\int_{B_W}|f|^{-2c}\,dA_x\,dA_y
=\int_{\Sigma_W}|f|^{-2c}\,d\sigma_W(\xi,\eta)
  \int_0^1\rho^{2\lambda-1-2c}\,d\rho
=\frac{A_f(c)}{2(\lambda-c)},
\tag{4.4}
\]
with
\[
A_f(c):=\int_{\Sigma_W}|f|^{-2c}\,d\sigma_W .
\tag{4.5}
\]
Here \(d\sigma_W\) is the positive smooth measure on \(\Sigma_W\) obtained from (4.3) by fixing \(\rho=1\).

**Lemma 4.1.** *On \(\Sigma_W\), the function \(f\) has only smooth zeros and no critical points; consequently \(A_f(c)\) extends holomorphically to \(\Re c<1\) and is positive and finite for real \(c<1\). Moreover \(A_f\) has a simple pole at \(c=1\) with positive residue.*

**Proof.** The critical locus of \(f\) is a cone (Euler vector field) and is \(\{0\}\) by the isolated singularity hypothesis; since \(0\notin\Sigma_W\), \(df\ne0\) on \(\Sigma_W\). At a zero \(z\in\Sigma_W\cap\{f=0\}\), \(df:T_z\Sigma_W\to\mathbb C\) has real rank \(2\): the real kernel of the complex-linear map \(df\) is a complex line; on \(f=0\) it contains the weighted Euler vector field, which is transverse to \(\Sigma_W\), so its intersection with \(T_z\Sigma_W\) is one real line and the restriction has rank \(2\). Hence the zero set is a smooth compact \(1\)-manifold and \(w=f\) is a local transverse complex coordinate near it. The model integral \(\int_{|w|<\varepsilon}|w|^{-2c}dA_w=\pi\varepsilon^{2-2c}/(1-c)\) converges for \(\Re c<1\) and has a simple pole at \(c=1\) with positive coefficient; integration over the compact zero manifold and the region away from it gives the assertions. ∎

**Theorem 4.2 (lct and leading pole from weighted scaling).** *Let \(f\) be as above with isolated singularity at \(0\). Then*
\[
\operatorname{lct}_0(f)=\min(1,\lambda),\qquad \lambda=w_1+w_2.
\tag{4.6}
\]
*If \(\lambda<1\), then \(Z_f(c)=\int_{B_W}|f|^{-2c}dA\) has a simple pole at \(c=\lambda\) with residue*
\[
\operatorname*{Res}_{c=\lambda} Z_f(c)=-\frac{A_f(\lambda)}2<0.
\tag{4.7}
\]
*If \(\lambda=1\), \(Z_f\) has a double pole at \(c=1\), the product of the simple pole of \(A_f\) at \(c=1\) and the radial pole \(1/(2(1-c))\); for the canonical quadratic \(f=x^2+y^2\) and the node \(f=xy\) the exact leading coefficients are computed in Theorem 4.4.*

**Proof.** For real \(c<\min(1,\lambda)\), (4.4) shows convergence (both factors finite by Lemma 4.1 and \(\Re c<\lambda\)); hence the integral converges, so \(\operatorname{lct}\ge\min(1,\lambda)\). If \(\lambda<1\) and \(c>\lambda\) with \(c<1\), the angular integral \(A_f(c)>0\) is finite while \(\int_0^1\rho^{2\lambda-1-2c}d\rho\) diverges at \(\rho=0\), so \(|f|^{-2c}\) is not locally integrable; thus \(\operatorname{lct}\le\lambda\). If \(\lambda\ge1\), then for \(c>1\) the singularity along the smooth zero locus of \(f\) away from \(0\) (Lemma 4.1) makes the integral diverge, so \(\operatorname{lct}\le1\). If \(\lambda=1\), the radial factor \(1/(2(1-c))\) has a simple pole at \(c=1\) and, by Lemma 4.1, \(A_f(c)\) has a simple pole there as well; their product gives a double pole. Formula (4.7) is the simple-pole statement of (4.4) at \(c=\lambda\) using \(A_f(\lambda)>0\). ∎

**Corollary 4.3 (Brieskorn–Pham).** For \(f_{a,b}(x,y)=x^a+y^b\), \(a,b\ge2\), one has \(w_1=1/a,\ w_2=1/b\), \(\lambda=1/a+1/b\le1\), hence
\[
\operatorname{lct}_0(f_{a,b})=\frac1a+\frac1b,
\tag{4.8}
\]
with equality \(\lambda=1\) only for \((a,b)=(2,2)\). For \((a,b)\ne(2,2)\), \(Z_{f_{a,b}}\) has a simple pole at \(c=1/a+1/b\) with residue \(-A_{f_{a,b}}(1/a+1/b)/2\). By (1.7), the Bernstein–Sato polynomial is
\[
b_{x^a+y^b}(s)=(s+1)\prod_{i=1}^{a-1}\prod_{j=1}^{b-1}
 \left(s+\frac ia+\frac jb\right),
\tag{4.9}
\]
whose largest root is \(-\operatorname{lct}_0(f_{a,b})\), while the factor \(s+1\) (root \(-1\)) corresponds to the simple pole of \(A_f\) at \(c=1\).

### 4.2 Exact zeta functions for the node and the normal crossing

**Theorem 4.4 (exact double-pole zeta functions).**
1. *For \(f(x,y)=x^2+y^2\) on the unit ball \(B=\{|x|^2+|y|^2<1\}\),*
   \[
   Z_{A_1}(c):=\int_B |x^2+y^2|^{-2c}\,dA_x\,dA_y
   =\pi^2\,2^{-2c}\,\frac{\Gamma(1-c)^2}{\Gamma(3-2c)},\qquad \Re c<1.
   \tag{4.10}
   \]
   *It has a double pole at \(c=1\) with leading coefficient \(\pi^2/4\):*
   \[
   Z_{A_1}(c)=\frac{\pi^2}{4(c-1)^2}-\frac{\pi^2\log2}{2(c-1)}+O(1).
   \tag{4.11}
   \]
2. *For \(f(x,y)=xy\) on the unit ball \(B\),*
   \[
   Z_{xy}(c):=\int_B |xy|^{-2c}\,dA_x\,dA_y
   =\pi^2\,\frac{\Gamma(1-c)^2}{\Gamma(3-2c)},\qquad \Re c<1,
   \tag{4.12}
   \]
   *with double pole coefficient \(\pi^2\) at \(c=1\). With the Gaussian weight,*
   \[
   \int_{\mathbb C^2}|xy|^{-2c}e^{-|x|^2-|y|^2}\,dA_x\,dA_y
   =\pi^2\,\Gamma(1-c)^2,\qquad \Re c<1.
   \tag{4.13}
   \]

**Proof.** (1) Make the linear change \(u=x+iy\), \(v=x-iy\), so \(x^2+y^2=uv\), \(|x|^2+|y|^2=(|u|^2+|v|^2)/2\), and \(dA_xdA_y=\frac14dA_udA_v\) (the complex Jacobian has modulus squared \(4\)). In bipolar variables \(U=|u|^2,V=|v|^2\), \(dA_u=\pi dU\), \(dA_v=\pi dV\), and the ball becomes \(U+V<2\). Thus
\[
Z_{A_1}(c)=\frac{\pi^2}{4}\int_{\substack{U,V\ge0\\ U+V<2}}U^{-c}V^{-c}\,dU\,dV
=\frac{\pi^2}{4}\,2^{2-2c}\frac{\Gamma(1-c)^2}{\Gamma(3-2c)}
=\pi^2 2^{-2c}\frac{\Gamma(1-c)^2}{\Gamma(3-2c)},
\]
where the Dirichlet integral \(\int_{s,t\ge0,s+t<1}s^{a-1}t^{b-1}dsdt=\Gamma(a)\Gamma(b)/\Gamma(a+b+1)\) was used. The expansion at \(c=1\) follows from \(\Gamma(1-c)=-1/(c-1)-\gamma+\dots\) and \(\Gamma(3-2c)=1+O(c-1)\); the logarithmic term comes from \(2^{-2c}\) and the next Gamma term. (Equivalently `verify.py` derives the series symbolically.)

(2) In polar coordinates \(U=|x|^2,V=|y|^2\), the ball is \(U+V<1\) and \(dA_x=\pi dU,dA_y=\pi dV\), so
\[
Z_{xy}(c)=\pi^2\int_{U+V<1}U^{-c}V^{-c}\,dUdV
=\pi^2\frac{\Gamma(1-c)^2}{\Gamma(3-2c)}.
\]
The Gaussian case factorizes:
\[
\int_{\mathbb C}|x|^{-2c}e^{-|x|^2}dA_x
=2\pi\int_0^\infty r^{1-2c}e^{-r^2}dr
=\pi\Gamma(1-c),
\]
and similarly for \(y\). ∎

**Remark 4.5 (double pole vs. Bernstein–Sato).** Both \(x^2+y^2\) and \(xy\) are nondegenerate quadratic forms; their Bernstein–Sato polynomial is \(b(s)=(s+1)^2\) (verified symbolically in `verify.py`: \(\Delta(x^2+y^2)^{s+1}=4(s+1)^2(x^2+y^2)^s\) and \(\partial_x\partial_y(xy)^{s+1}=(s+1)^2(xy)^s\)). The double pole of \(Z_f\) at \(c=1\) matches the double root \(-1\) of \(b_f\). For Brieskorn–Pham with \((a,b)\ne(2,2)\), the radial pole \(c=1/a+1/b\) and the smooth-zero-locus pole \(c=1\) are distinct, matching the simple root at \(-\operatorname{lct}\) and the universal factor \(s+1\).

---

**Remark 4.6 (multiplier-ideal reading).** Since the log canonical threshold is the first jumping number of the multiplier ideal, the pole computations above give the first multiplier-ideal jump: for every weighted homogeneous isolated germ, \(\mathcal J(c f)=\mathcal O\) for \(0\le c<\operatorname{lct}_0(f)\), while \(\mathcal J(\operatorname{lct}_0(f)\,f)\ne\mathcal O\). For the normal crossing \(f=xy\) (and hence also for \(f=x^2+y^2\) after the linear change used in Theorem 4.4), \(\mathcal J(c f)=\mathcal O(-\lfloor c\rfloor D_1-\lfloor c\rfloor D_2)\), so the jump at \(c=1\) is \(\mathcal O\leadsto(xy)=(f)\); for \(f_{a,b}=x^a+y^b\) the first jump is at \(c=1/a+1/b\).

---

## 5. Fractional derivatives of Picard–Fuchs periods and Bernstein–Sato resonances

Let \(f\in\mathbb C\{x,y\}\) be weighted homogeneous of degree \(1\), weights \(w_1,w_2\), with isolated singularity at \(0\). Let \(M\) be the set of monomials \(x^iy^j\) in a monomial basis of the Jacobian algebra and put
\[
\alpha_{ij}:=(i+1)w_1+(j+1)w_2.
\tag{5.1}
\]
Let \(\omega_{ij}=x^iy^j\,dx\wedge dy\) and let \(\eta_{ij}=\omega_{ij}/df\) be the Gelfand–Leray \(1\)-form on the Milnor fiber \(F_t=\{f=t\}\), \(t\ne0\) (defined by contracting \(\omega_{ij}\) with a vector field \(V\) satisfying \(df(V)=1\)).

**Theorem 5.1 (fractional-derivative resonances of periods).** *For every cycle \(\gamma\in H_1(F_t)\) and every \(t>0\) (on a fixed real branch), the period*
\[
P_{ij,\gamma}(t):=\int_{\gamma}\eta_{ij}
\]
*has the form*
\[
P_{ij,\gamma}(t)=C_{ij,\gamma}\,t^{\alpha_{ij}-1},\qquad C_{ij,\gamma}:=\int_{\gamma_1}\eta_{ij},\quad \gamma=S_t\gamma_1,\ \gamma_1\in H_1(F_1),
\tag{5.2}
\]
*where the constant is the period over the corresponding cycle in \(F_1\). More precisely, with the weighted scaling \(S_t(x,y)=(t^{w_1}x,t^{w_2}y)\), \(S_t^*\eta_{ij}=t^{\alpha_{ij}-1}\eta_{ij}\). Consequently, whenever \(C_{ij,\gamma}\ne0\),*
\[
D_t^s P_{ij,\gamma}(t)\equiv0
\iff
\frac{\Gamma(\alpha_{ij})}{\Gamma(\alpha_{ij}-s)}=0
\iff
s\in\alpha_{ij}+\mathbb Z_{\ge0}.
\tag{5.3}
\]
*Thus the positive fractional orders annihilating a nonzero monomial period are exactly \(\alpha_{ij},\alpha_{ij}+1,\dots\). For Brieskorn–Pham \(f=x^a+y^b\),*
\[
\{\alpha_{ij}\}=\left\{\frac{i+1}{a}+\frac{j+1}{b}:\ 0\le i\le a-2,\ 0\le j\le b-2\right\}
\tag{5.4}
\]
*is the spectrum, \(-\{\alpha_{ij}\}\) is the zero set of the reduced Bernstein–Sato polynomial \(\widetilde b_f\), and the smallest positive resonance order is*
\[
\min_{i,j}\alpha_{ij}=\frac1a+\frac1b=\operatorname{lct}_0(f).
\tag{5.5}
\]

**Proof.** Write \(E=\sum_k w_k x_k\partial_{x_k}\); weighted homogeneity of degree \(1\) gives \(E(f)=f\). Then \(V=E/f\) satisfies \(df(V)=1\) on \(F_t\), and one computes
\[
\eta_{ij}=\frac{1}{f}x^iy^j\bigl(w_1x\,dy-w_2y\,dx\bigr)
\tag{5.6}
\]
(up to sign convention; both terms scale identically). Since \(S_t^*f=tf\), \(S_t^*df=t\,df\), and \(S_t^*\omega_{ij}=t^{iw_1+jw_2+w_1+w_2}\omega_{ij}=t^{\alpha_{ij}}\omega_{ij}\), we obtain
\[
S_t^*\eta_{ij}=t^{\alpha_{ij}-1}\eta_{ij}.
\tag{5.7}
\]
For \(t>0\), push the cycle \(\gamma_1\in H_1(F_1)\) to \(F_t\) by \(S_t\); then \(P(t)=\int_{S_t\gamma_1}\eta_{ij}=\int_{\gamma_1}S_t^*\eta_{ij}=t^{\alpha_{ij}-1}P(1)\). Applying (1.3) with exponent \(k=\alpha_{ij}-1>-1\) (the monomial formula extends to this range by analytic continuation in \(s\), or directly by the beta integral for \(\Re s<\alpha_{ij}\)) gives
\[
D_t^s(t^{\alpha_{ij}-1})=\frac{\Gamma(\alpha_{ij})}{\Gamma(\alpha_{ij}-s)}t^{\alpha_{ij}-s-1}.
\]
Since \(\Gamma\) has no zeros, the coefficient vanishes precisely when \(\alpha_{ij}-s\in\mathbb Z_{\le0}\). The identifications of \(\alpha_{ij}\) with the spectrum and of \(-\alpha_{ij}\) with the roots of \(\widetilde b_f\) are the Malgrange formula (1.7); the minimum in (5.5) is (4.8). ∎

**Remark 5.2.** For \(f=x^2+y^2\) (\(\alpha_{00}=1\)), the period is constant and \(D_t^1P=0\), consistent with ordinary differentiation; for the cusp \(f=x^2+y^3\), the two spectral values \(5/6,7/6\) give resonances \(s=5/6,7/6\) mod integers, and \(D_t^{5/6}\) kills the \(t^{-1/6}\) period. The resonance set of a period is not a pole set of the period itself; rather the local zeta function \(Z_f(c)\) has its leading pole at \(c=\alpha_{00}=\operatorname{lct}_0(f)\) (Corollary 4.3), while the fractional derivative zero set is at \(s=\alpha_{ij}+\mathbb Z_{\ge0}\) (see (5.3)).

---

## 6. Proof status: proved, imported, open

### Proved in this report

- **Theorem 2.1** (fractional-integral semigroup of a monomial branch) and Corollary 2.2.
- **Theorem 2.3** (conductor via \(I^n(\widetilde O)\), numerical semigroup \(S(O)\), monomial characterization) and **Theorem 2.4** (fractional-derivative no-go).
- **Proposition 2.5** (explicit equisingular counterexample and the \(x=t^4,y=t^6+t^7\) family).
- **Theorem 3.1** (mixed fractional orders in two smooth branches recover \(k\)) and **Theorem 3.2** (normal-form spectrum, lct and \(b_f\)).
- **Lemma 4.1**, **Theorem 4.2** (weighted-ball scaling, lct and leading local zeta pole), **Corollary 4.3**.
- **Theorem 4.4** (exact zeta functions for \(x^2+y^2\) and \(xy\), double poles).
- **Theorem 5.1** (Gelfand–Leray scaling and fractional-derivative resonances of periods).

All these are unconditional over \(\mathbb C\), with the exact hypotheses stated in the theorems. No numerical observation is used as a substitute for proof; `verify.py` checks exact algebra and high-precision identities.

### Imported classical facts (all identified in `sources.md`)

1. **Riemann–Liouville calculus** on power monomials (1.3)–(1.5) and standard Gamma identities (Samko–Kilbas–Marichev; Podlubny; Kilbas–Srivastava–Trujillo).
2. **Local curve theory:** normalization of an irreducible branch as \(\mathbb C\{t\}\), value semigroup and its conductor, conductor ideal \(t^c\mathbb C\{t\}\subseteq O\), \(\delta=\dim(\widetilde O/O)\), additivity of \(\delta\) over branches (\(\delta=\sum_i\delta_i+\sum_{i<j}I_{ij}\)), and for plane branches symmetry of the semigroup, \(c=2\delta\), Milnor formula \(\mu=2\delta-r+1\) with \(r=1\). (Serre, *Local Fields*; Kunz 1970; Milnor, *Singular Points of Complex Hypersurfaces*; Wall.)
3. **Sylvester's gap formula** for \(\langle a,b\rangle\) with \(\gcd(a,b)=1\): \(\delta=(a-1)(b-1)/2\) (standard numerical-semigroup fact; verified in examples).
4. **Log canonical threshold formula for an irreducible plane branch:** \(\operatorname{lct}_0(f)=1/m+1/v_1\), with \(m\) the multiplicity and \(v_1\) the second minimal semigroup generator (the numerator of the first Puiseux exponent \(v_1/m\)). (Igusa 1977, Theorem 1; Kollár, *Singularities of pairs*, Example 8.9; see Mustaţă's lecture notes.)
5. **Weighted homogeneous isolated singularities:** finiteness of the Jacobian algebra, monomial basis of the Milnor algebra, and the Malgrange–Varchenko formula (1.7) identifying the roots of the reduced Bernstein–Sato polynomial with the negatives of the spectral numbers \(\alpha_{ij}=w(\text{monomial})+\sum w_i\). (Malgrange, *Le polynôme de Bernstein d'une singularité isolée*, 1975; Granger's lecture notes; Dimca.)
6. **Gelfand–Leray forms and Milnor fibration** on the Milnor fiber \(F_t\), and the fact that monomial forms \(x^iy^j dx\wedge dy/df\) for a monomial basis of the Jacobian algebra give a basis of the vanishing cohomology (Milnor; Brieskorn; standard singularity theory). In Theorem 5.1 we only use the scaling identity for each individual form and the existence of some cycle with nonzero period; both are standard.
7. **Standard Dirichlet/Beta integral** \(\int_{s,t\ge0,s+t<1}s^{a-1}t^{b-1}dsdt=\Gamma(a)\Gamma(b)/\Gamma(a+b+1)\), used in Theorem 4.4 (DLMF; elementary).
8. **Analytic normal form of two smooth branches of contact \(k\)** \(y(y-x^k)\) (Weierstrass preparation / elementary coordinate change; proved in the text).

### Conditionally stated / conjectural / open

No theorem in this report is conditional or conjectural. The following questions are left open:

1. **Intrinsic characterization of \(S(O)\).** For a non-monomial plane branch, \(S(O)\subsetneq\Gamma(O)\) has the same conductor \(c(O)\); a formula in terms of analytic invariants (Kähler differential values, Tjurina number, or the semigroup of the Jacobian ideal) is not established here. The examples show \(S(O)\) detects analytic moduli beyond equisingularity, but whether it is determined by the Tjurina number is open.
2. **Dependence on the uniformizer.** Changing \(t\mapsto t u(t)\) changes the coefficients in (1.4) and hence potentially \(S(O)\); a coordinate-invariant formulation (e.g. using a canonical differential or a coordinate-free fractional operator along the branch) remains to be found.
3. **Full local zeta pole set and all Bernstein roots.** For Brieskorn–Pham with \(a,b\) general, we proved the leading pole \(c=1/a+1/b\) and the smooth-zero pole \(c=1\); a closed formula for all poles and residues of \(Z_f(c)\) in terms of the angular integral \(A_f(c)\) (or a Beta/Gamma evaluation) is not given for \(a,b\notin\{(2,2)\}\).
4. **General plane curves.** Combining the weighted-ball method with a log resolution should give a fractional-calculus formula for every jumping number of an arbitrary plane curve singularity; this is beyond the present report.

---

## 7. Numerical and symbolic verification

`verify.py` performs deterministic checks using exact `sympy` algebra and `mpmath` at fixed 60-digit precision (no random data). It verifies:
- exact monomial fractional integral/derivative formulas and semigroup composition;
- numerical Riemann–Liouville integrals and derivatives against Gamma formulas;
- gap counts, conductors and fractional-integral semigroups for \(\Gamma=\langle2,3\rangle,\langle3,4\rangle,\langle4,6,13\rangle\), the monomial vs. non-monomial counterexamples, and the witness \(I^4(1)\notin O_{\mathrm{nm}}\);
- the fractional-derivative no-go witness for singular monomial branches;
- all cases \((n_1,n_2)\) of the two-branch criterion for \(k=1,2,3,4\), extraction of \(k\), Milnor numbers of \(f_k\) by Gröbner bases, and the spectrum/\(b\)-polynomial formulas;
- spectra, \(b\)-polynomials and lct for Brieskorn–Pham examples \((2,2),(2,3),(2,4),(3,4),(3,5)\), and the explicit Bernstein identities for \(x^2+y^2\) and \(xy\);
- the weighted polar Jacobian determinant, weighted-ball volumes, the exact \(Z_{A_1}\) and \(Z_{xy}\) formulas (at \(c=0,-1\), the two leading coefficients at \(c=1\), and numerical quadrature at \(c=1/2\));
- Gelfand–Leray scaling exponents and the fractional-derivative resonance gamma quotients for representative spectral values.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
