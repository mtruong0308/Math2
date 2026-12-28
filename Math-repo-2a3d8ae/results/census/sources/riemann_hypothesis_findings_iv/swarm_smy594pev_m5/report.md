# Shifted arithmetic progressions in the fractional Li criterion: sharp step-size threshold and a multi-quartet zero-sum obstruction

**Status and scope.** This report settles the shifted-progression limitation left open in the accepted report `smy55x32g/m4` (Remark 4.3 there): the homogeneous arithmetic-progression sufficiency theorem was proved for order sets \(\{qn:n\ge1\}\), while shifted sets \(\{c+qn:n\ge1\}\) were explicitly left open because a resonant dominant cosine can have a nonpositive mean. We prove three complementary results in the class of symmetric zero models of Li type used there.

1. **Full-class sufficiency for step sizes \(0<q\le1\)** (Theorem 2.1): for every \(c>0\) and every \(0<q\le1\), positivity of \(\lambda_{\mathcal Z}(c+qn)\) for all \(n\ge0\) forces every zero of \(\mathcal Z\) onto the critical line. In particular, for the actual \(\xi\)-function,
   \[
   \mathrm{RH}\iff \lambda(c+qn)\ge0\ \text{for all }n\ge0,
   \qquad\text{for any }c>0,\ 0<q\le1.
   \]
2. **Exact single-quartet classification for every \(c,q>0\)** (Theorem 2.2): a shifted progression is invisible to a single admissible off-critical quartet exactly when one of two explicit arithmetic conditions (I) or (II) below holds. For \(q=1\) neither condition can hold, so every shift of the integers suffices at the single-quartet level; for every \(q>1\), the shift \(c=q/2\) violates (II).
3. **A multi-quartet obstruction not visible to any single quartet** (Theorem 2.4): for the specific shifted progression with \(q=16/5\) and \(c=\frac{16}{5\pi}\arccos(3/4)\), no single admissible quartet is invisible (both (I) and (II) fail), yet an explicit finite symmetric zero model built from \(3\) copies of one quartet and \(4\) copies of another has \(\lambda_{\mathcal Z}(c+qn)=28>0\) for every \(n\ge0\) while all its zeros are off the critical line. This shows that the full-class failure mechanism is genuinely a multi-frequency zero-sum phenomenon, not merely the resonance of one dominant quartet.

No proof of RH is claimed; as in the archived arithmetic-progression theorem, the required positivity for the actual \(\xi\)-function is not verified here. No literature-priority claim is made. Archived inputs and new material are separated in `sources.md`.

---

## 1. Definitions and recalled quartet geometry

Let \(\mathcal Z\) be a multiset in the critical strip \(0<\Re\rho<1\), invariant under \(\rho\mapsto\bar\rho\) and \(\rho\mapsto1-\rho\), containing no reals, and satisfying
\[
N_{\mathcal Z}(T):=\#\{\rho\in\mathcal Z:\ |\rho|\le T\}=O(T\log T)\qquad(T\to\infty).
\tag{1.1}
\]
We call such a multiset a **symmetric zero model of Li type**. Put
\[
x_\rho:=1-\frac1\rho,\qquad
\lambda_{\mathcal Z}(\alpha):=
\sum_{\rho\in\mathcal Z}(1-x_\rho^\alpha)\quad(\alpha>0),
\tag{1.2}
\]
with principal powers. This is the real-order Li sum of Part I of the volume, specialized to the zero model \(\mathcal Z\); for \(\mathcal Z\) equal to the nontrivial zeros of \(\xi\) it is \(\lambda(\alpha)\).

Group \(\mathcal Z\) into symmetric quartets and critical conjugate pairs. For each off-critical quartet choose the representative \(\rho\) with \(\Re\rho>1/2\), \(\Im\rho>0\), and write
\[
x_\rho=e^{-a_\rho}e^{i\theta_\rho},\qquad a_\rho>0,\quad 0<\theta_\rho<\pi.
\tag{1.3}
\]
Then the quartet contribution is
\[
4\bigl[1-\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)\bigr],
\tag{1.4}
\]
and a critical pair contributes \(2[1-\cos(\alpha\theta_\rho)]\). These are the identities (1.3)–(1.4) and (2.4) of `smy55x32g/m4`.

Conversely, given \(\theta\in(0,\pi)\) and \(a>0\), put \(r:=e^{-a}\), \(x:=re^{i\theta}\) and
\[
\rho(\theta,a):=\frac1{1-x},\qquad
\mathcal Q(\theta,a):=\{\rho,\bar\rho,1-\rho,1-\bar\rho\}.
\tag{1.5}
\]
Then \(\Im\rho>0\), \(\Re\rho>1/2\), and
\[
\Re\rho<1\iff r>\cos\theta.
\tag{1.6}
\]
Thus \(\mathcal Q(\theta,a)\) is an admissible off-critical quartet precisely when \(0<a<a_*(\theta)\), where
\[
a_*(\theta):=
\begin{cases}
-\log\cos\theta,&\cos\theta>0,\\[2mm]
+\infty,&\cos\theta\le0.
\end{cases}
\tag{1.7}
\]
For such a quartet and every \(\alpha>0\),
\[
\lambda_{\mathcal Q(\theta,a)}(\alpha)
=4\bigl[1-\cosh(\alpha a)\cos(\alpha\theta)\bigr].
\tag{1.8}
\]
These are Lemma 2.1 and Theorem 2.1 of `smy55x32g/m4`; for completeness, (1.6) follows from
\[
\Re\frac1{1-re^{i\theta}}
=\frac{1-r\cos\theta}{1-2r\cos\theta+r^2},
\]
and (1.8) from summing \(x_\sigma^\alpha\) over the four \(x\)-values \(re^{\pm i\theta},r^{-1}e^{\pm i\theta}\).

We shall also use the archived asymptotic decomposition for a zero model having off-critical zeros; we restate it as a lemma with the constants displayed.

### Lemma 1.1 (Dominant-quartet decomposition; archived input, restated)

Suppose \(\mathcal Z\) is a symmetric zero model of Li type with at least one off-critical quartet. Let \(a_{\max}:=\sup a_\rho>0\) over all off-critical quartet representatives. Then the supremum is attained on a finite nonempty set \(K\) of quartets; write \(M:=|K|\) and let \(\theta_1,\dots,\theta_M\in(0,\pi)\) be their angles (repetitions allowed). For all \(\alpha\ge4\),
\[
\lambda_{\mathcal Z}(\alpha)
=4M-4\cosh(\alpha a_{\max})\,S(\alpha)+R(\alpha)+C(\alpha),
\qquad
S(\alpha):=\sum_{k=1}^M\cos(\alpha\theta_k),
\tag{1.9}
\]
where
\[
R(\alpha)=o\bigl(\cosh(\alpha a_{\max})\bigr)\quad(\alpha\to\infty),
\qquad
C(\alpha)=O(\alpha^2).
\tag{1.10}
\]

**Proof.** By the elementary bound \(|x_\rho-1|=|\rho|^{-1}\), \(|\Log x_\rho|\le2/|\rho|\) for \(|\rho|\ge2\), one has \(0<a_\rho,|\theta_\rho|\le2/|\rho|\) and \(a_\rho^2+\theta_\rho^2\le4/|\rho|^2\) (Lemma 1.1 of `smy55x32g/m4`). Hence \(a_\rho\to0\) as \(|\rho|\to\infty\), so the supremum \(a_{\max}\) is a maximum over finitely many quartets. Let \(a_2<a_{\max}\) be the maximum of \(a_\rho\) over all remaining off-critical quartet representatives, or \(a_2:=0\) if there are none.

Split the quartet sum into the dominant \(M\) quartets, the remaining off-critical quartets, and the critical pairs. The dominant part is \(4M-4\cosh(\alpha a_{\max})S(\alpha)\). For the tail \(|\rho|>\alpha^2\), using \(|\cosh u\cos v-1|\le(u^2+v^2)e^{|u|+|v|}\) for \(|u|+|v|\le1\) and \(N_{\mathcal Z}(T)\le C_N T\log T\), the same Stieltjes summation as (4.7) of `smy55x32g/m4` gives a bound \(O(\log\alpha)\) for the total tail. On \(|\rho|\le\alpha^2\), each non-dominant quartet contributes at most \(8\cosh(\alpha a_2)\), and there are \(O(\alpha^2\log\alpha)\) zeros, so the finite non-dominant part is \(O(\alpha^2\log\alpha\cosh(\alpha a_2))=o(\cosh(\alpha a_{\max}))\) because \(a_2<a_{\max}\). Finally, the critical-pair contribution is at most \(\alpha^2\sum\theta_\rho^2=O(\alpha^2)\) by \(1-\cos u\le u^2/2\) and the convergence of \(\sum\theta_\rho^2\). This is precisely (4.4)–(4.10) of `smy55x32g/m4`. \(\square\)

### Lemma 1.2 (Recurrence on a torus; archived Lemma 4.1 in vector form)

For every \(\beta\in\mathbb R^L/2\pi\mathbb Z^L\) there exists a strictly increasing sequence \(n_j\to\infty\) such that \(n_j\beta\to0\) in \(\mathbb R^L/2\pi\mathbb Z^L\).

**Proof.** By compactness of the torus, some subsequence \(n_j\beta\) converges to a limit \(\eta\). The differences \(d_j:=n_{j+1}-n_j\) satisfy \(d_j\beta\to0\). If the \(d_j\) are unbounded, choose a subsequence \(d_{j_k}\to\infty\); then \(n_{j_k}\) is the required sequence. If the \(d_j\) are bounded, some positive integer \(d\) occurs infinitely often as a difference, so \(d\beta=0\); then \(m_j:=jd\to\infty\) satisfies \(m_j\beta=0\). \(\square\)

---

## 2. Shifted arithmetic progressions: statements

For \(c>0\) and \(q>0\) write
\[
\mathcal A_{c,q}:=\{c+qn:n\in\mathbb Z_{\ge0}\}.
\tag{2.1}
\]
(Using \(n\ge1\) instead of \(n\ge0\) merely replaces \(c\) by \(c+q\).)

We prove the following three results.

### Theorem 2.1 (Full-class sufficiency for \(0<q\le1\))

Let \(c>0\), \(0<q\le1\). Let \(\mathcal Z\) be a symmetric zero model of Li type. If
\[
\lambda_{\mathcal Z}(c+qn)\ge0\qquad\text{for every }n\in\mathbb Z_{\ge0},
\tag{2.2}
\]
then every \(\rho\in\mathcal Z\) satisfies \(\Re\rho=\frac12\).

Consequently, for the nontrivial zeros of \(\xi\),
\[
\mathrm{RH}\iff \lambda(c+qn)\ge0\quad\text{for all }n\ge0,
\tag{2.3}
\]
for every \(c>0\) and every \(0<q\le1\).

### Theorem 2.2 (Exact single-quartet classification for every \(c,q>0\))

Let \(c,q>0\). There exist \(\theta\in(0,\pi)\) and \(a\in(0,a_*(\theta))\) such that
\[
\lambda_{\mathcal Q(\theta,a)}(c+qn)\ge0\qquad\text{for all }n\ge0
\tag{2.4}
\]
if and only if at least one of the following holds:

- **(I)** there is an integer \(k\) with \(1\le k<q/2\) and
  \[
  \cos\!\left(\frac{2\pi k c}{q}\right)\le0;
  \tag{2.5}
  \]
- **(II)** there is an odd positive integer \(m\) with \(m<q\) and
  \[
  \cos\!\left(\frac{m\pi c}{q}\right)=0.
  \tag{2.6}
  \]

Equivalently, all admissible single quartets are detected along \(\mathcal A_{c,q}\) (i.e. each has some \(n\) with \(\lambda<0\)) exactly when neither (I) nor (II) holds.

### Corollary 2.3 (Sharpness of the step threshold and integer shifts)

1. If \(0<q\le1\), neither (I) nor (II) can hold; thus every shifted progression with \(0<q\le1\) detects every single quartet.
2. If \(q=1\), neither (I) nor (II) can hold for any \(c>0\); every shift of the integer progression suffices already at the single-quartet level (and hence, by Theorem 2.1, in the full Li-type class).
3. For every \(q>1\), the shift \(c=q/2\) satisfies (II) with \(m=1\). The admissible quartet with \(\theta=\pi/q\) and any admissible \(a>0\) has
   \[
   \lambda_{\mathcal Q(\pi/q,a)}(c+qn)=4\qquad(n\ge0).
   \tag{2.7}
   \]
   Hence the restriction \(q\le1\) in Theorem 2.1 is sharp.

### Theorem 2.4 (A multi-quartet zero-sum obstruction invisible to every single quartet)

Put
\[
q:=\frac{16}{5},\qquad
\Phi:=\arccos\frac34\in(0,\pi/2),\qquad
c:=\frac{16\,\Phi}{5\pi},\qquad
a:=\frac1{10},
\tag{2.8}
\]
and define the angles
\[
\theta_1:=\frac{\pi}{q}=\frac{5\pi}{16},\qquad
\theta_2:=\frac{3\pi}{q}=\frac{15\pi}{16}.
\tag{2.9}
\]
Both \(\mathcal Q(\theta_1,a)\) and \(\mathcal Q(\theta_2,a)\) are admissible off-critical quartets. Let \(\mathcal Z\) be the finite multiset consisting of \(3\) copies of \(\mathcal Q(\theta_1,a)\) and \(4\) copies of \(\mathcal Q(\theta_2,a)\). Then:

1. \(\mathcal Z\) is a finite symmetric zero model of Li type, all of whose zeros lie off the critical line in \(0<\Re s<1\).
2. For every \(n\ge0\),
   \[
   \lambda_{\mathcal Z}(c+qn)=28>0.
   \tag{2.10}
   \]
3. Nevertheless, the pair \((c,q)\) satisfies neither (I) nor (II): every single admissible quartet has some order in \(\mathcal A_{c,q}\) with negative single-quartet \(\lambda\)-value.

Thus positivity along a shifted progression does not force the critical line in the full Li-type class, and this failure is not reducible to a single resonant quartet.

---

## 3. Proofs

### Proof of Theorem 2.1

Suppose for contradiction that \(\mathcal Z\) has at least one off-critical zero, and let \(a_{\max},M,\theta_1,\dots,\theta_M\) be as in Lemma 1.1. Group the angles into distinct values
\[
\vartheta_1,\dots,\vartheta_L\in(0,\pi)
\quad\text{with multiplicities }m_1,\dots,m_L\ge1,
\quad M=\sum_{\ell=1}^L m_\ell,
\tag{3.1}
\]
so that
\[
S(\alpha)=\sum_{\ell=1}^L m_\ell\cos(\alpha\vartheta_\ell).
\tag{3.2}
\]
Set
\[
\beta_\ell:=q\vartheta_\ell,\qquad \gamma_\ell:=c\vartheta_\ell
\quad(\ell=1,\dots,L),
\]
viewed as angles modulo \(2\pi\), and let \(H\subset(\mathbb R/2\pi\mathbb Z)^L\) be the closure of the cyclic subgroup \(\{n\beta:n\in\mathbb Z\}\). Define on the torus
\[
F(x):=\sum_{\ell=1}^L m_\ell\cos x_\ell.
\tag{3.3}
\]
Then \(S(c+qn)=F(\gamma+n\beta)\). We claim that \(F\) is strictly positive at some point of the coset \(\gamma+H\). Suppose not: \(F\le0\) on \(\gamma+H\), where \(H\) is a compact abelian group with normalized Haar measure \(dh\). For each \(\ell\),
\[
\int_H e^{ih_\ell}\,dh=0.
\tag{3.4}
\]
Indeed, the character \(h\mapsto e^{ih_\ell}\) is nontrivial on \(H\): if it were identically \(1\), then in particular, taking \(h=n\beta\) with \(n=1\), we would have \(e^{i q\vartheta_\ell}=1\), i.e. \(q\vartheta_\ell\in2\pi\mathbb Z\). This is impossible because \(0<q\le1\) and \(0<\vartheta_\ell<\pi\), so \(0<q\vartheta_\ell<\pi\). Since a continuous nonpositive function on the compact coset \(\gamma+H\) with Haar integral \(0\) must vanish everywhere there, we obtain
\[
F(\gamma+n\beta)=S(c+qn)=0\qquad\text{for all }n\ge0.
\tag{3.5}
\]
Expanding (3.5) in exponentials (with \(z_\ell:=e^{iq\vartheta_\ell}\)) gives
\[
0=\sum_{\ell=1}^L
m_\ell\left(e^{ic\vartheta_\ell}z_\ell^{\,n}
+e^{-ic\vartheta_\ell}z_\ell^{-n}\right)
\qquad(n\ge0).
\tag{3.6}
\]
We check that the \(2L\) complex numbers \(z_\ell,z_\ell^{-1}\) are all distinct. For \(\ell\ne k\),
\[
z_\ell=z_k\iff q(\vartheta_\ell-\vartheta_k)\in2\pi\mathbb Z;
\]
but \(|q(\vartheta_\ell-\vartheta_k)|<q\pi\le\pi<2\pi\), so this forces \(\vartheta_\ell=\vartheta_k\). Similarly,
\[
z_\ell=z_k^{-1}\iff q(\vartheta_\ell+\vartheta_k)\in2\pi\mathbb Z;
\]
but \(0<q(\vartheta_\ell+\vartheta_k)<q\cdot2\pi\le2\pi\), so equality to \(2\pi\) is impossible. Finally \(z_\ell=z_\ell^{-1}\) would mean \(e^{2iq\vartheta_\ell}=1\), hence \(q\vartheta_\ell\in\{0,\pi\}\pmod{2\pi}\), impossible since \(0<q\vartheta_\ell<\pi\). Thus (3.6) is a finite linear combination of the \(2L\) distinct exponential sequences \(n\mapsto w^n\), \(w\in\{z_\ell,z_\ell^{-1}\}\), with all coefficients \(m_\ell e^{\pm i c\vartheta_\ell}\) nonzero. Such sequences are linearly independent on \(n\ge0\) (Vandermonde on \(n=0,\dots,2L-1\)); contradiction.

Therefore there is \(y\in\gamma+H\) with \(F(y)>0\). Choose \(n_0\ge0\) with \(\gamma+n_0\beta\) close to \(y\), and by Lemma 1.2 choose \(n_j\to\infty\) with \(n_j\beta\to0\). Then
\[
S(c+q(n_0+n_j))=F(\gamma+(n_0+n_j)\beta)\longrightarrow F(y)>0.
\]
Choose \(\delta:=F(y)/2>0\); for all sufficiently large \(j\),
\[
S(c+q(n_0+n_j))\ge\delta.
\]
Put \(\alpha_j:=c+q(n_0+n_j)\to\infty\). By (1.9)–(1.10),
\[
\lambda_{\mathcal Z}(\alpha_j)
\le 4M-4\cosh(\alpha_j a_{\max})\delta
+o\bigl(\cosh(\alpha_j a_{\max})\bigr)+O(\alpha_j^2)
\longrightarrow-\infty,
\]
contradicting (2.2). Hence no off-critical zero exists. The RH equivalence (2.3) follows because under RH all real orders satisfy \(\lambda(\alpha)\ge0\) (Part I, Corollary 3.3), while the converse is the first part of the theorem. \(\square\)

### Proof of Theorem 2.2

By (1.8), for fixed \(\theta\in(0,\pi)\), \(a\in(0,a_*(\theta))\), and \(\alpha>0\),
\[
\lambda_{\mathcal Q(\theta,a)}(\alpha)<0
\iff \cosh(\alpha a)\cos(\alpha\theta)>1.
\tag{3.7}
\]
Let us first observe that if \(\cos((c+qn)\theta)\le0\) for every \(n\ge0\), then (2.4) holds, since then \(\cosh\cdot\cos\le0<1\) and \(\lambda\ge4\). Conversely, if there is some \(n_0\ge0\) with \(\cos((c+qn_0)\theta)>0\), then there are infinitely many \(n\to\infty\) with \(\cos((c+qn)\theta)\) bounded below by a positive constant: if \(q\theta/(2\pi)\) is rational the sequence is periodic and recurs at \(n_0+kM\), while if it is irrational it is dense modulo \(2\pi\). Along such \(n\), \(\alpha=c+qn\to\infty\) and \(\cosh(\alpha a)\to\infty\), so (3.7) holds for large \(n\). Therefore (2.4) is equivalent to
\[
\exists\,\theta\in(0,\pi)\quad\text{such that}\quad
\cos((c+qn)\theta)\le0\quad\text{for all }n\ge0.
\tag{3.8}
\]
(Note that admissibility only restricts \(a\), and for any \(\theta\in(0,\pi)\) there exists \(a\in(0,a_*(\theta))\).)

It remains to classify (3.8). Fix \(\theta\in(0,\pi)\). If \(\beta:=q\theta/(2\pi)\) is irrational, then \(\{n\beta\}\) is dense in \(\mathbb R/\mathbb Z\), so \(\cos(c\theta+2\pi n\beta)>0\) for some \(n\), and (3.8) fails. Hence \(\beta=p/M\) with \(p,M\) coprime positive integers. As \(n\) runs over \(\mathbb Z_{\ge0}\), the angles \((c+qn)\theta=c\theta+2\pi n p/M\) run over the full coset
\[
c\theta+\frac{2\pi}{M}\mathbb Z/\mathbb Z.
\]

- If \(M=1\), then \(q\theta=2\pi k\) for some integer \(k\ge1\) with \(\theta=2\pi k/q<\pi\), i.e. \(1\le k<q/2\). The cosine is constant and equal to \(\cos(2\pi k c/q)\). Thus (3.8) holds exactly when \(\cos(2\pi k c/q)\le0\), which is (I).
- If \(M\ge2\), the average of the \(M\) values \(\cos(c\theta+2\pi j/M)\), \(j=0,\dots,M-1\), is \(0\). If all are \(\le0\), all must vanish. The equation \(\cos x=0\) has only two solutions modulo \(2\pi\), so this is possible only for \(M=2\) (since the \(M\) points are distinct). When \(M=2\), \(q\theta/(2\pi)=p/2\) with \(p\) odd, so \(q\theta=p\pi\) with \(m:=p\) a positive odd integer and \(\theta=m\pi/q<\pi\), i.e. \(m<q\). The two values of the cosine are \(\pm\cos(c\theta)\); both are \(\le0\) exactly when \(\cos(c\theta)=\cos(m\pi c/q)=0\), which is (II).
- For \(M\ge3\), if some cosine is positive, then (3.8) fails; if none positive all would vanish, impossible.

This proves the equivalence between (2.4) and (I)\(\cup\)(II). \(\square\)

### Proof of Corollary 2.3

(1) If \(0<q\le1\), then \(k<q/2\le1/2\) admits no positive integer \(k\), and an odd positive integer \(m<q\le1\) does not exist. Thus neither (I) nor (II) holds.

(2) follows from (1) with \(q=1\).

(3) Let \(q>1\) and \(c=q/2\). Then \(m=1\) is an odd positive integer with \(m<q\), and \(\cos(m\pi c/q)=\cos(\pi/2)=0\), so (II) holds. For \(\theta=\pi/q\in(0,\pi)\), and any \(a\in(0,a_*(\theta))\) (nonempty; indeed \(a_*(\theta)>0\) for every \(\theta\)), we have \(q\theta=\pi\) and \(c\theta=\pi/2\), hence for every \(n\ge0\),
\[
(c+qn)\theta=\frac{\pi}{2}+n\pi,\qquad \cos((c+qn)\theta)=0.
\]
By (1.8), \(\lambda_{\mathcal Q(\pi/q,a)}(c+qn)=4\) for all \(n\ge0\). \(\square\)

### Proof of Theorem 2.4

**Admissibility.** For \(\theta_1=5\pi/16\), we have \(0<\theta_1<\pi/2\) and \(\cos\theta_1<\cos(\pi/4)=\sqrt2/2<9/10<e^{-1/10}=e^{-a}\). Thus \(e^{-a}>\cos\theta_1\) and \(\mathcal Q(\theta_1,a)\) is admissible by (1.6). For \(\theta_2=15\pi/16>\pi/2\), \(\cos\theta_2<0\), so the admissibility condition \(e^{-a}>\cos\theta_2\) holds for every \(a>0\), in particular \(a=1/10\). Hence both quartets are admissible, and so are their copies. The multiset is finite, symmetric, and satisfies (1.1); all its zeros lie off the critical line by (1.6).

**The exact zero-sum identity.** Put \(\Phi=\arccos(3/4)\). Then \(\cos\Phi=3/4\) and
\[
\cos(2\Phi)=2\cos^2\Phi-1=2\cdot\frac{9}{16}-1=\frac18>0,
\tag{3.9}
\]
\[
\cos(3\Phi)=4\cos^3\Phi-3\cos\Phi
=4\cdot\frac{27}{64}-\frac94
=\frac{27}{16}-\frac{36}{16}=-\frac{9}{16}.
\tag{3.10}
\]
Now \(q\theta_1=\pi\), \(q\theta_2=3\pi\), and
\[
c\theta_1=\frac{16\Phi}{5\pi}\cdot\frac{5\pi}{16}=\Phi,\qquad
c\theta_2=\frac{16\Phi}{5\pi}\cdot\frac{15\pi}{16}=3\Phi.
\]
Consequently, for \(\alpha_n:=c+qn\) and every \(n\ge0\),
\[
\cos(\alpha_n\theta_1)=\cos(\Phi+n\pi)=(-1)^n\cos\Phi=(-1)^n\frac34,
\tag{3.11}
\]
\[
\cos(\alpha_n\theta_2)
=\cos(3\Phi+3n\pi)=(-1)^{3n}\cos(3\Phi)=(-1)^n\left(-\frac{9}{16}\right).
\tag{3.12}
\]
Therefore
\[
3\cos(\alpha_n\theta_1)+4\cos(\alpha_n\theta_2)
=(-1)^n\left(3\cdot\frac34+4\cdot\left(-\frac{9}{16}\right)\right)
=(-1)^n\left(\frac94-\frac94\right)=0.
\tag{3.13}
\]
Summing (1.8) over the multiset \(\mathcal Z\) (three copies of \(\mathcal Q(\theta_1,a)\) and four of \(\mathcal Q(\theta_2,a)\) with the same \(a=1/10\)) gives
\[
\lambda_{\mathcal Z}(\alpha_n)
=3\cdot4\bigl[1-\cosh(\alpha_n a)\cos(\alpha_n\theta_1)\bigr]
+4\cdot4\bigl[1-\cosh(\alpha_n a)\cos(\alpha_n\theta_2)\bigr]
\]
\[
=4(3+4)-4\cosh(\alpha_n a)\bigl[3\cos(\alpha_n\theta_1)+4\cos(\alpha_n\theta_2)\bigr]
=28,
\]
using (3.13). This proves (2.10).

**No single-quartet failure for \((c,q)\).** Here \(c/q=\Phi/\pi\).
For (I): since \(q/2=8/5\), the only positive integer \(k<q/2\) is \(k=1\), and by (3.9)
\[
\cos\!\left(\frac{2\pi c}{q}\right)=\cos(2\Phi)=\frac18>0.
\]
For (II): the odd positive integers \(m<q=16/5\) are \(m=1,3\), and
\[
\cos\!\left(\frac{m\pi c}{q}\right)=\cos(m\Phi)
=\begin{cases}\frac34,&m=1,\\[1mm]-\frac{9}{16},&m=3,\end{cases}
\]
both nonzero. Hence neither (I) nor (II) holds; by Theorem 2.2 every single admissible quartet is detected somewhere along \(\mathcal A_{c,q}\), although the \(3+4\) multiset above is not. \(\square\)

---

## 4. Deterministic verification

The script `verify.py` in this directory uses `sympy` for exact algebraic identities and `mpmath` at \(60\) decimal digits for all numerical checks. It verifies:

1. The quartet parametrization and admissibility bounds for \((\theta_1,a)\) and \((\theta_2,a)\): \(0<\Re\rho<1\), \(\Im\rho>0\), and the direct four-term sum (1.8) against \(4[1-\cosh(\alpha a)\cos(\alpha\theta)]\).
2. The exact Chebyshev identities \(\cos(2\Phi)=1/8\), \(\cos(3\Phi)=-9/16\), and \(3\cos\Phi+4\cos(3\Phi)=0\) at \(\Phi=\arccos(3/4)\); the identities (3.11)–(3.13) for \(n=0,\dots,30\).
3. The direct sum over all \(7\) quartets (their four zeros each) in the multiset \(\mathcal Z\) equals \(28\) to more than \(40\) digits for \(n=0,\dots,20\).
4. The arithmetic conditions (I)/(II): they fail for \((c,q)=(16\Phi/(5\pi),16/5)\); (II) holds for \(q=2,c=1\) and \(q=3,c=1\) gives (I), with explicit invisible quartets and \(\lambda>0\); for \(q=1\) and arbitrary sampled \(c>0\) neither condition can hold and the single-quartet values become negative for some order in the shifted progression.
5. Sharpness examples in Corollary 2.3 at several \(q>1\) with \(c=q/2\) and \(\theta=\pi/q\): the cosines vanish and \(\lambda=4\) for \(n=0,\dots,20\).
6. A sampled check of the full-class mechanism for \(0<q\le1\): for a finite two-quartet model and several shifts \(c\) and steps \(q\le1\), the sequence \(\lambda_{\mathcal Z}(c+qn)\) is strictly negative for some moderate \(n\) (consistent with the divergence proved in Theorem 2.1).

The saved output is `verify_output.txt`, ending with `ALL CHECKS PASSED`.

---

## 5. Scope, limitations, and relation to archived work

- **What is settled.** The shifted-progression gap of `smy55x32g/m4` Remark 4.3 is resolved completely for step sizes \(0<q\le1\) in the full Li-type class, and completely for every \((c,q)\) in the single-quartet class by Theorem 2.2. The sharpness for \(q>1\) is explicit (Corollary 2.3), and Theorem 2.4 shows that full-class failures for \(q>1\) include genuine multi-quartet zero-sum cancellations invisible to the single-quartet criterion.
- **What is not claimed.** For \(q>1\) and shifts other than those satisfying (I)/(II), we do not classify all multi-quartet zero-sum configurations; Theorem 2.4 only exhibits an explicit one. We do not prove RH or verify positivity of \(\lambda\) for the actual \(\xi\)-function. The result applies to symmetric zero models of Li type, exactly the class of the archived theorem.
- **Relation to archived work.** The definitions, quartet geometry, dominant-quartet asymptotic decomposition, and the torus recurrence lemma are archived inputs of `smy55x32g/m4` and Part I of Volume I. The new material is Theorem 2.1 (the \(q\le1\) shifted-progression sufficiency), the arithmetic classification of Theorem 2.2, Corollary 2.3, and the explicit multi-quartet counterexample of Theorem 2.4 with its exact constants.
- **No literature-priority claim.** All proofs use only the archived estimates, elementary Fourier/character independence, Haar averaging on a compact torus, and Chebyshev identities for \(\cos(3\Phi)\).
