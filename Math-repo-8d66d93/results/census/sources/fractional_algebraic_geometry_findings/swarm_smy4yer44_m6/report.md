# Fractional compositional roots of Lattès maps on the equianharmonic elliptic curve

## 1. Main results

Let \(f^{\circ n}\) denote the \(n\)-fold composition of a rational map \(f\in\mathbb C(x)\) of degree at least \(2\). A compositional square root (a rational fractional iterate of order \(1/2\)) of \(f\) is a rational map \(g\) with
\[
 g^{\circ 2}=f.
\]
Because \(\deg(f^{\circ n})=(\deg f)^n\), a square root of a degree-\(4\) map must have degree \(2\).

Let
\[
 E:\ y^2=x^3+1,
 \qquad
 \omega=e^{2\pi i/3},\qquad
 \mathcal O=\mathbb Z[\omega].
\]
The curve has complex multiplication by the Eisenstein integers \(\mathcal O\), and \(\operatorname{End}(E)=\mathcal O\). Let \(q:E\to\mathbb P^1\) be the quotient by \(P\mapsto -P\), i.e. \(q(P)=x(P)\). For every nonzero \(\alpha\in\mathcal O\), let \(\mathcal L_\alpha\in\mathbb C(x)\) be the Lattès rational map induced by the endomorphism \([\alpha]\):
\[
 q([\alpha]P)=\mathcal L_\alpha(q(P)).
\]
Its degree is \(N(\alpha)=\alpha\overline{\alpha}\).

### Theorem A (elementary no-go theorem)

Let
\[
 F_2(x)=\frac{x^4-8x}{4(x^3+1)}\in\mathbb C(x).
\]
Then there is no \(g\in\mathbb C(x)\) such that
\[
 g(g(x))=F_2(x).
\]
Equivalently, the degree-\(4\) Lattès map induced by doubling on \(E:y^2=x^3+1\) has no rational compositional square root.

This statement is proved below completely elementarily, without the orbifold classification used in Theorem C.

### Theorem B (explicit positive contrast)

Let
\[
 G(x)=-\frac{x^3+4}{3x^2},
 \qquad
 \mathcal L_3(x)=\frac{x^9-96x^6+48x^3+64}{9x^2(x^3+4)^2}.
\]
Then
\[
 G(G(x))=\mathcal L_3(x).
\]
Here \(\mathcal L_3\) is the degree-\(9\) Lattès map induced by multiplication by \(3\) on \(E\). Thus, in contrast with theorem A, this degree-\(9\) Lattès map does admit a rational compositional square root, of degree \(3\).

### Theorem C (Eisenstein-arithmetic classification; uses the imported Lattès lifting theorem)

Let \(\alpha\in\mathcal O\) with \(N(\alpha)>1\), and let \(\mathcal L_\alpha\) be as above. Then:

1. \(\mathcal L_\alpha\) has a rational compositional square root if and only if
   \[
   v_{\mathfrak p}(\alpha)\in 2\mathbb Z
   \quad\text{for every prime ideal }\mathfrak p\subset\mathcal O,
   \]
   i.e. the principal ideal \((\alpha)\) is the square of an ideal of \(\mathcal O\).
2. When this holds, choose \(a\in\mathcal O\) with \(a^2=\pm\alpha\). Then the number of distinct rational square roots of \(\mathcal L_\alpha\) is
   \[
   \begin{cases}
   4,& a\equiv 1\pmod{2\mathcal O},\\
   1,& a\not\equiv 1\pmod{2\mathcal O}.
   \end{cases}
   \]
3. More generally, for \(n\ge2\), rational maps \(g\) with \(g^{\circ n}=\mathcal L_\alpha\) correspond bijectively (modulo the lift ambiguity \(a\mapsto -a\)) to pairs
   \[
   (a,b)\in\mathcal O\times E[2]
   \quad\text{satisfying}\quad
   a^n=\pm\alpha,\qquad
   (1+a+\cdots+a^{n-1})b=0\ \text{in }E.
   \]

Thus, for square roots, \(\mathcal L_2\) has none, \(\mathcal L_3\) has four, and among the two degree-\(49\) maps obtained from \(\alpha=7\) and \(\alpha=(3+\omega)^2\), the first has no square root while the second does.

---

## 2. The explicit maps

On \(E:y^2=x^3+1\), the duplication formula gives
\[
 x([2]P)=\frac{x^4-8x}{4(x^3+1)}=F_2(x).
\]
The tripling formula from the division polynomials gives
\[
 \mathcal L_3(x)
 =x-\frac{\psi_2\psi_4}{\psi_3^2},
\]
where
\[
 \psi_3=3x^4+12x,\qquad
 \psi_2\psi_4=8(x^3+1)(x^6+20x^3-8).
\]
Simplifying yields
\[
 \mathcal L_3(x)=\frac{x^9-96x^6+48x^3+64}{9x^2(x^3+4)^2}.
\]

---

## 3. Proof of Theorem A (self-contained)

Assume for contradiction that \(F_2=g^{\circ 2}\) for some \(g\in\mathbb C(x)\). Since \(\deg F_2=4\), we have \(\deg g=2\).

### 3.1 The critical portrait of \(F_2\)

Differentiating,
\[
 F_2'(x)=\frac{x^6+20x^3-8}{4(x^3+1)^2}.
\]
Put \(u=x^3\). The critical points satisfy
\[
 u^2+20u-8=0.
\]
The quadratic has discriminant \(432\neq0\) and nonzero product \(-8\), so it has two distinct nonzero roots \(u\), each yielding three distinct nonzero \(x\). Hence \(F_2\) has exactly six finite critical points, all simple. At the roots of \(x^3+1\) the poles are simple, and at \(\infty\) we have \(F_2(\infty)=\infty\) with local degree \(1\); none of these is critical.

If \(u=x^3\) satisfies \(u^2+20u-8=0\), then
\[
 u(u-8)^3+64(u+1)^3=(u^2+20u-8)^2=0.
\]
Since
\[
 F_2(x)=\frac{x(u-8)}{4(u+1)},
\]
we obtain \(F_2(x)^3=-1\). Thus every critical value belongs to
\[
 B=\{b\in\mathbb C:\ b^3=-1\}.
\]
Conversely, for \(b\in B\), the numerator of \(F_2(x)-b\) is
\[
 x^4-8x-4b(x^3+1)
 = (x^2-2bx-2b^2)^2 \qquad(b^3=-1).
\]
The quadratic \(x^2-2bx-2b^2\) has discriminant \(12b^2\neq0\), so it has two distinct roots, each double. Therefore each \(b\in B\) is attained as a critical value at exactly two simple critical points. (The three \(b\)'s account for all six critical points.)

Finally,
\[
 F_2(b)=\infty\quad(b\in B),\qquad F_2(\infty)=\infty.
\]
Thus \(\infty\) is a fourth postcritical point, distinct from the three elements of \(B\), and \(F_2\) maps all three critical values \(B\) to \(\infty\).

### 3.2 Necessary shape of a degree-2 square root

Let \(g\in\mathbb C(x)\) have degree \(2\). It has two distinct simple critical points \(c_1,c_2\). Put
\[
 v_i=g(c_i)\qquad(i=1,2).
\]
We have \(v_1\neq v_2\): if \(v_1=v_2=v\), then \(g(z)-v\) would have two double roots \(c_1,c_2\), impossible for a degree-\(2\) rational map.

Also \(g(c_i)\notin\{c_1,c_2\}\) for every \(i\): if \(g(c_i)=c_j\), then the local degree of \(g^{\circ2}\) at \(c_i\) would be \(2\cdot2=4\), contradicting that every critical point of \(F_2=g^{\circ2}\) is simple.

Consequently \(c_1,c_2\) are not critical values of \(g\), their fibers \(g^{-1}(c_1)\) and \(g^{-1}(c_2)\) each consist of two distinct ordinary points, and all six points
\[
 c_1,\ c_2,\quad g^{-1}(c_1),\quad g^{-1}(c_2)
\]
are distinct. They are precisely the six simple critical points of \(g^{\circ2}=F_2\).

For the two points \(y\in g^{-1}(c_i)\), we have
\[
 F_2(y)=g^{\circ2}(y)=g(c_i)=v_i.
\]
Therefore \(v_1\) and \(v_2\) are critical values of \(F_2\). Since every critical value lies in \(B\), we have \(v_1,v_2\in B\), and they have already received exactly two critical points each. Hence the remaining critical points \(c_1,c_2\) cannot map to \(v_1\) or \(v_2\). As
\[
 F_2(c_i)=g(v_i)
\]
must be a critical value of \(F_2\), and \(B\) has only three elements, we deduce that, writing \(v_3\) for the third element of \(B\),
\[
 g(v_1)=g(v_2)=v_3.
\]
Now \(F_2(v_1)=\infty\), so
\[
 g(v_3)=g(g(v_1))=F_2(v_1)=\infty.
\]
Then
\[
 g(\infty)=g(g(v_3))=F_2(v_3)=\infty.
\]
Thus \(g\) fixes \(\infty\).

### 3.3 Möbius normalization and algebraic contradiction

Choose the unique Möbius transformation \(M\) with
\[
 M(v_1)=0,\qquad M(v_2)=1,\qquad M(v_3)=\infty,
\]
and put \(h=MgM^{-1}\). Then:

- \(h\) has degree \(2\);
- its critical values are \(0\) and \(1\);
- \(h(0)=h(1)=\infty\);
- if \(w=M(\infty)\), then \(h(\infty)=w\) and \(h(w)=w\).

The three points \(v_1,v_2,v_3\) are the roots of \(z^3+1=0\), whose elementary symmetric sums are \(s_1=s_2=0\), \(s_3=-1\). For
\[
 w=M(\infty)=\frac{v_2-v_3}{v_2-v_1},
\]
one computes
\[
 \frac{(v_2-v_3)^2-(v_2-v_3)(v_2-v_1)+(v_2-v_1)^2}{(v_2-v_1)^2}
 =\frac{v_1^2+v_2^2+v_3^2-v_1v_2-v_1v_3-v_2v_3}{(v_2-v_1)^2}.
\]
The numerator is \(s_1^2-3s_2=0\). Hence
\[
 w^2-w+1=0. \tag{1}
\]

Since \(h(0)=h(1)=\infty\), we may write
\[
 h(z)=\frac{Az^2+Bz+C}{z(z-1)}
\]
with \(A,B,C\in\mathbb C\). For a finite value \(y\), the equation \(h(z)=y\) is
\[
 (A-y)z^2+(B+y)z+C=0,
\]
whose discriminant in \(z\) is
\[
 \Delta(y)=(B+y)^2-4C(A-y)
       =y^2+(2B+4C)y+(B^2-4AC).
\]
Its roots are precisely the two critical values \(0,1\), so
\[
 \Delta(y)=y(y-1).
\]
Comparing coefficients gives
\[
 B^2-4AC=0,\qquad 2B+4C=-1.
\]
The first equation says that the numerator is a square; hence for some \(p,q\in\mathbb C\),
\[
 A=p^2,\qquad B=2pq,\qquad C=q^2.
\]
The second equation becomes
\[
 4q(p+q)=-1. \tag{2}
\]
In particular \(q\neq0\). Also \(h(\infty)=A=p^2\), so
\[
 w=p^2. \tag{3}
\]
The fixed-point condition \(h(w)=w\), since \(w\notin\{0,1,\infty\}\), is
\[
 (pw+q)^2=w^2(w-1). \tag{4}
\]

Substitute \(w=p^2\) into (1) and (4):
\[
 p^4-p^2+1=0, \tag{5}
\]
\[
 p^4+2p^3q+q^2=0. \tag{6}
\]
Let \(r=p/q\), which is legitimate because \(q\neq0\). From (2),
\[
 q^2=-\frac{1}{4(r+1)}.
\]
Equation (6) divided by \(q^2\) gives
\[
 q^2(r^4+2r^3)+1=0,
\]
and substituting \(q^2\) yields
\[
 r^4+2r^3-4r-4=0. \tag{7}
\]
Equation (5), after substituting \(p=rq\) and the value of \(q^2\), becomes
\[
 r^4+4r^3+20r^2+32r+16=0. \tag{8}
\]
But
\[
 \operatorname{Res}_r\!\left(
 r^4+2r^3-4r-4,\,
 r^4+4r^3+20r^2+32r+16
 \right)=57600\neq0.
\]
Hence (7) and (8) have no common complex root, a contradiction. Therefore no such \(g\) exists. \(\square\)

---

## 4. Proof of Theorem B

A direct calculation gives
\[
 G(G(x))
 =-\frac{\left(-\frac{x^3+4}{3x^2}\right)^3+4}
        {3\left(-\frac{x^3+4}{3x^2}\right)^2}
 =\frac{x^9-96x^6+48x^3+64}{9x^2(x^3+4)^2}
 =\mathcal L_3(x).
\]
This is checked symbolically in `verify.py`. \(\square\)

---

## 5. Proof of Theorem C

### 5.1 Imported Lattès rigidity and lifting facts

We use the following standard result about Lattès maps and orbifolds.

**Imported fact.** Let \(E=\mathbb C/\Lambda\), let \(q:E\to\mathbb P^1\) be the quotient by \(\pm1\), and let \(\mathcal L_\alpha\) be induced by an endomorphism \(\alpha\in\operatorname{End}(E)\) of degree \(>1\). Give \(\mathbb P^1\) the orbifold structure \(\mathcal O\) of signature \((2,2,2,2)\), with order \(2\) at the four points of \(q(E[2]); then \(\mathcal L_\alpha:\mathcal O\to\mathcal O\) is a covering map. If a rational map \(G\) of degree at least \(2\) satisfies \(G^{\circ n}=\mathcal L_\alpha\) for some \(n\ge2\), then \(G\) is a minimal holomorphic self-map of the same orbifold \(\mathcal O\). Consequently \(G\) lifts to an affine holomorphic map
\[
 A(z)=az+b:\mathbb C\to\mathbb C
\]
which induces a map \(E\to E\), i.e. \(a\Lambda\subseteq\Lambda\) and \(b\in\frac12\Lambda/\Lambda=E[2]\).

This follows from Pakovich's Corollaries 4.6 and 4.7 (the signature \((2,2,2,2)\) is not among the exceptional signatures listed there), together with Milnor's construction of finite quotients of affine torus maps. Full references are in `sources.md`.

For completeness, the affine conclusion can also be seen directly from the lift to the universal orbifold cover \(\mathbb C\). If \(\widetilde G:\mathbb C\to\mathbb C\) is a lift of \(G\), then for every \(\lambda\in\Lambda\) there are a sign and a lattice element, varying locally constantly in \(z\), such that
\[
 \widetilde G(z+\lambda)=\pm\widetilde G(z)+\mu.
\]
After differentiating, \(\widetilde G'\) is periodic (possibly anti-periodic) under each lattice generator, hence under a full-rank sublattice of \(\mathbb C\). It is therefore doubly periodic and entire, so constant by Liouville's theorem. Thus \(\widetilde G(z)=az+b\). Since \(a\neq0\), comparison of the translation relations forces the plus sign and \(a\lambda\in\Lambda\) for all \(\lambda\in\Lambda\); applying the same relation to \(z\mapsto -z\) gives \(2b\in\Lambda\). Hence \(a\in\operatorname{End}(E)\) and \(b\in E[2]\).

We now derive the algebra from this fact. Write \(A(P)=[a]P+b\) on \(E\). Since \(b\in E[2]\), \(b=-b\), and
\[
 A(-P)=[-a]P+b=-(A(P)).
\]
Thus \(A\) preserves the fibers of \(q\) and induces a rational map \(G=\overline A\). Its degree equals \(N(a)\). Conversely every such pair \((a,b)\in\operatorname{End}(E)\times E[2]\) gives a rational map \(\overline A\).

Suppose \(G^{\circ n}=\mathcal L_\alpha\). Then
\[
 q(A^{\circ n}(P))=G^{\circ n}(q(P))=\mathcal L_\alpha(q(P))=q([\alpha]P)
\]
for every \(P\in E\). Since \(q(U)=q(V)\iff U=\pm V\), continuity forces one global sign:
\[
 A^{\circ n}(P)=\pm[\alpha]P
\]
for all \(P\). Now
\[
 A^{\circ n}(P)=[a^n]P+[1+a+\cdots+a^{n-1}]b.
\]
Comparing linear and constant terms gives
\[
 a^n=\pm\alpha,\qquad
 (1+a+\cdots+a^{n-1})b=0\quad\text{in }E. \tag{9}
\]
Conversely, any pair \((a,b)\in\mathcal O\times E[2]\) satisfying (9) induces a rational map \(G\) with \(G^{\circ n}=\mathcal L_\alpha\). This proves part 3.

The lift uniqueness is as follows. If two affine lifts \(A,A'\) induce the same rational map, then \(q\circ A=q\circ A'\), hence \(A'=\pm A\). Since \(2b=0\), \(-A\) is given by \((-a,b)\). Thus distinct induced maps correspond to pairs \((a,b)\) modulo \((a,b)\sim(-a,b)\).

### 5.2 Specialization to square roots

For \(n=2\), (9) becomes
\[
 a^2=\pm\alpha,\qquad (1+a)b=0. \tag{10}
\]

The ring \(\mathcal O=\mathbb Z[\omega]\) is a Euclidean domain, hence a UFD. Its unit group is
\[
 \mathcal O^\times=\{\pm1,\pm\omega,\pm\omega^2\}.
\]
The squares of units form \(\{1,\omega,\omega^2\}\), and adjoining \(\pm1\) covers all six units:
\[
 \{\pm u^2:u\in\mathcal O^\times\}=\mathcal O^\times.
\]
Therefore \(a^2=\pm\alpha\) has a solution \(a\in\mathcal O\) if and only if every prime-ideal valuation \(v_{\mathfrak p}(\alpha)\) is even. This proves part 1.

When all valuations are even, the solution \(a\) is unique up to sign: two solutions of \(a^2=\pm\alpha\) differ by a sign unless both \(\alpha\) and \(-\alpha\) were squares, which would give an element of \(\mathcal O\) whose square is \(-1\), impossible in \(\mathbb Q(\sqrt{-3})\).

It remains to count the possible translations \(b\in E[2]\) satisfying \((1+a)b=0\). Since \(\mathcal O\) has class number \(1\), after scaling the lattice we may identify \(\Lambda=\mathcal O\). Then
\[
 E[2]=\frac{\frac12\mathcal O}{\mathcal O}
     \cong \mathcal O/2\mathcal O
     \cong\mathbb F_2[t]/(t^2+t+1)
     \cong\mathbb F_4,
\]
a field. Multiplication by \(1+a\) on this field is either the zero map (if \(1+a\equiv0\pmod2\), i.e. \(a\equiv1\pmod2\) because \(1=-1\) in characteristic \(2\)) or an isomorphism (if \(1+a\not\equiv0\)). Thus there are \(4\) solutions \(b\) when \(a\equiv1\pmod2\), and only \(b=0\) otherwise. Since distinct \(b\)'s give distinct rational maps by the lift-uniqueness remark, part 2 follows.

### 5.3 Examples

- **\(\alpha=2\).** The ideal \((2)\) is prime in \(\mathcal O\), because \(\mathcal O/2\mathcal O\cong\mathbb F_4\), and \(v_{(2)}(2)=1\) is odd. Hence \(\mathcal L_2=F_2\) has no square root, in agreement with Theorem A.
- **\(\alpha=3\).** We have \((3)\) equal to a unit times \((1-\omega)^2\), so all valuations are even. Indeed
  \[
  (1+2\omega)^2=-3.
  \]
  Also \(1+2\omega\equiv1\pmod2\), so \(\mathcal L_3\) has four distinct square roots. One of them is the explicit map \(G\) of Theorem B.
- **\(\alpha=7\) and \(\alpha=(3+\omega)^2\).** In \(\mathcal O\),
  \[
  7=(3+\omega)(2-\omega)
  \]
  is a product of two distinct primes of norm \(7\), so the valuations of \(7\) are \(1,1\), both odd: \(\mathcal L_7\) has no square root. In contrast, \(\alpha=(3+\omega)^2\) has valuations \(2,0\), even; hence \(\mathcal L_{(3+\omega)^2}\) does have a square root. Both maps have degree \(N(\alpha)=49\).

This completes the proof of Theorem C. \(\square\)

---

## 6. Proof status

- **Proved without imported paper theorems:** Theorem A (complete elementary argument above) and Theorem B (explicit composition identity).
- **Proved using explicitly identified imported facts:** Theorem C, relying on Pakovich's orbifold rigidity of iterates of Lattès maps and Milnor's affine-lift description, plus standard facts about elliptic curves and Eisenstein integers listed in `sources.md`.
- **Conjectural statements:** None. No unproved assertion is used.
- The arithmetic count of roots in Theorem C includes the elementary observation that sequential translations by elements of \(E[2]\) produce distinct rational maps; this was proved above rather than quoted.

## 7. Deterministic verification

`verify.py` uses exact SymPy algebra and fixed-precision (`mp.dps=60`) mpmath spot checks, with no randomness. It verifies:

1. the derivative and critical-value identities of \(F_2\);
2. the exact square factorization over the three roots of \(b^3=-1\);
3. the cross-ratio identity \(w^2-w+1=0\);
4. the resultant \(57600\) and the Groebner basis \([1]\) excluding a square root;
5. the exact identity \(G(G(x))=\mathcal L_3(x)\), including its division-polynomial provenance;
6. the Eisenstein identities \((1+2\omega)^2=-3\), inertia of \(2\), absence of a square root of \(\pm7\), and the mod-\(2\) translation condition;
7. numerical mpmath checks of critical values, cross-ratios and \(G^{\circ2}=\mathcal L_3\).

The complete output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
