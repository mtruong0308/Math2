# Fractional Li positivity on unbounded order sequences: lacunary invisibility and arithmetic-progression sufficiency

**Scope and status.** This report settles one edge of Open Point 2 of Part I of the volume: the question of which unbounded order sets \(A\subset(0,\infty)\) have the property that positivity of the fractional Li function \(\lambda(\alpha)\) on \(A\) forces the Riemann Hypothesis (RH). We prove three complementary results.

1. An exact single-quartet criterion for order sets (Theorem 2.1).
2. A lacunary no-go theorem: if \(\alpha_{j+1}/\alpha_j\ge 8\) eventually, then an explicit admissible off-critical quartet is strictly positive on every \(\alpha_j\); hence such sparse unbounded sequences cannot replace the integers in a Li criterion, even in the class of finite symmetric zero models (Theorem 3.1). The sequence \(\alpha_j=2^j\) is settled explicitly as well (Example 3.2).
3. An arithmetic-progression sufficiency theorem: for every fixed \(q>0\), if the fractional Li function of a symmetric zero model of Li type satisfies \(\lambda(qn)\ge 0\) for every \(n\ge1\), then all its zeros lie on the critical line (Theorem 4.2). For the Riemann \(\xi\)-function this reads
\[
\text{RH}\quad\Longleftrightarrow\quad \lambda(qn)\ge0\ \text{for all }n\ge1,
\]
for any fixed \(q>0\). The condition remains unverified for the actual \(\xi\)-function; RH is not proved here.

We also record explicit sparse failures (primes, powers of \(2\), nonmultiples of \(3\)) and a sparse success (the squares, Theorem 5.4), showing that neither sparsity nor zero density alone decides the question. No literature-priority claim is made.

---

## 1. Definitions, zero models, and elementary estimates

Let \(\mathcal Z\) be a multiset of complex numbers in the critical strip \(0<\Re\rho<1\), invariant under both \(\rho\mapsto\bar\rho\) and \(\rho\mapsto1-\rho\), and containing no real numbers. For \(T\ge1\) let
\[
N_{\mathcal Z}(T):=\#\{\rho\in\mathcal Z:\ |\rho|\le T\}.
\]
We call \(\mathcal Z\) a **symmetric zero model of Li type** if \(N_{\mathcal Z}(T)<\infty\) for every \(T\) and
\[
N_{\mathcal Z}(T)=O(T\log T)\qquad (T\to\infty).
\tag{1.1}
\]
The nontrivial zeros of \(\xi\), with multiplicity, satisfy these conditions; this is the classical Riemann–von Mangoldt bound. The actual \(\xi\) has no real zeros in \((0,1)\) (as recorded in Part I), so the zero set of \(\xi\) is a symmetric zero model of Li type.

Put
\[
x_\rho:=1-\frac1\rho.
\tag{1.2}
\]
Then \(x_{1-\rho}=1/x_\rho\) and \(x_{\bar\rho}=\overline{x_\rho}\). Principal powers \(x_\rho^\alpha=\exp(\alpha\Log x_\rho)\) with \(\arg x_\rho\in(-\pi,\pi)\) are used throughout; the exclusion of real \(\rho\in(0,1)\) avoids the negative real axis.

Group \(\mathcal Z\) into:
- **quartets** \(\{\rho,\bar\rho,1-\rho,1-\bar\rho\}\) for zeros off the critical line; in each quartet choose the unique representative with \(\Re\rho>1/2\) and \(\Im\rho>0\), and write
  \[
  x_\rho=e^{-a_\rho}e^{i\theta_\rho},\qquad a_\rho>0,\quad 0<\theta_\rho<\pi;
  \tag{1.3}
  \]
- **conjugate pairs** \(\{\rho,\bar\rho\}\) with \(\Re\rho=1/2\), \(\Im\rho>0\); here \(|x_\rho|=1\), so \(x_\rho=e^{i\theta_\rho}\) with \(0<\theta_\rho<\pi\).

For \(\alpha>0\) define, following Part I,
\[
\lambda_{\mathcal Z}(\alpha):=
\sum_{\text{quartets}}4\bigl[1-\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)\bigr]
+\sum_{\text{critical pairs}}2\bigl[1-\cos(\alpha\theta_\rho)\bigr].
\tag{1.4}
\]
For \(\mathcal Z\) equal to the nontrivial zeros of \(\xi\) this is exactly \(\lambda(\alpha)\) of Part I, Definition 3.1.

### Lemma 1.1 (Uniform zero bounds and convergence of the series)

For every zero with \(|\rho|\ge2\),
\[
|x_\rho-1|=\frac1{|\rho|}\le\frac12,\qquad
\bigl|\Log x_\rho\bigr|\le\frac{2}{|\rho|}.
\tag{1.5}
\]
Consequently, in the off-critical representative notation (1.3),
\[
0<a_\rho\le\frac{2}{|\rho|},\qquad 0<\theta_\rho\le\frac{2}{|\rho|},
\qquad a_\rho^2+\theta_\rho^2=\bigl|\Log x_\rho\bigr|^2\le\frac4{|\rho|^2}.
\tag{1.6}
\]
Moreover the series (1.4) converges absolutely for every fixed \(\alpha>0\), and the convergence is uniform on compact \(\alpha\)-sets.

**Proof.** Since \(\Log(1-z)=-\sum_{k\ge1}z^k/k\) for \(|z|\le1/2\), we have
\[
|\Log x_\rho|=\left|\Log\left(1-\frac1\rho\right)\right|
\le\sum_{k\ge1}\frac{1}{k|\rho|^k}
\le\frac1{|\rho|}\frac1{1-1/|\rho|}
\le\frac2{|\rho|}.
\]
This gives (1.5)-(1.6). Next, for real \(u,v\) with \(|u|+|v|\le1\),
\[
|\cosh u\cos v-1|
\le|\cosh u-1|\,|\cos v|+|\cos v-1|
\le u^2e^{|u|}+v^2e^{|v|}
\le (u^2+v^2)e^{|u|+|v|}.
\tag{1.7}
\]
Apply this to \(u=\alpha a_\rho\), \(v=\alpha\theta_\rho\). For \(|\rho|\ge R\) with \(R\ge 4\alpha\), (1.6) gives \(|u|+|v|\le 2\sqrt2\,\alpha/|\rho|\le1\), so the quartet term is at most
\[
4e\,\alpha^2(a_\rho^2+\theta_\rho^2)
\le \frac{16e\,\alpha^2}{|\rho|^2}.
\]
The critical-pair term obeys \(2(1-\cos(\alpha\theta_\rho))\le\alpha^2\theta_\rho^2\le 4\alpha^2/|\rho|^2\). Finally, by (1.1) and Stieltjes summation,
\[
\sum_{\rho\in\mathcal Z,\ |\rho|>R}\frac1{|\rho|^2}
=2\int_R^\infty\frac{N_{\mathcal Z}(t)}{t^3}\,dt-\frac{N_{\mathcal Z}(R)}{R^2}
\le 2C_N\int_R^\infty \frac{\log t}{t^2}\,dt
=\frac{2C_N(\log R+1)}{R},
\tag{1.8}
\]
where \(C_N>0\) is any constant such that \(N_{\mathcal Z}(T)\le C_N T\log T\) for \(T\ge3\). Thus the tail is summable, proving absolute convergence. \(\square\)

---

## 2. Geometry of one quartet and the exact single-quartet criterion

### Lemma 2.1 (Quartet parametrization)

Let \(a>0\), \(\theta\in(0,\pi)\), \(r:=e^{-a}\), and put
\[
x:=r e^{i\theta},\qquad \rho:=\frac1{1-x},\qquad
\mathcal Z:=\{\rho,\bar\rho,1-\rho,1-\bar\rho\}.
\tag{2.1}
\]
Then \(\Im\rho>0\) and
\[
\Re\rho=\frac{1-r\cos\theta}{1-2r\cos\theta+r^2}.
\tag{2.2}
\]
In particular,
\[
\Re\rho>\frac12,\qquad
\Re\rho<1\iff r>\cos\theta\iff
\begin{cases}
a<-\log\cos\theta,&\cos\theta>0,\\
\text{no restriction},&\cos\theta\le0.
\end{cases}
\tag{2.3}
\]
Whenever (2.3) holds, \(\mathcal Z\) is a four-element symmetric zero model, all of whose elements lie off the critical line in the strip \(0<\Re s<1\). For every real \(\alpha>0\),
\[
\lambda_{\mathcal Z}(\alpha)
=4\bigl[1-\cosh(\alpha a)\cos(\alpha\theta)\bigr].
\tag{2.4}
\]

**Proof.** We have \(\Im x=r\sin\theta>0\), hence \(\Im\rho=\Im x/|1-x|^2>0\). Also
\[
\Re\rho=\frac{1-r\cos\theta}{|1-x|^2}
=\frac{1-r\cos\theta}{1-2r\cos\theta+r^2}.
\]
The difference \(\Re\rho-\tfrac12=(1-r^2)/(2|1-x|^2)>0\). The inequality \(\Re\rho<1\) is equivalent to
\[
1-r\cos\theta<1-2r\cos\theta+r^2
\iff r\cos\theta<r^2\iff \cos\theta<r,
\]
which gives (2.3). The \(x\)-values of the four elements of \(\mathcal Z\), using \(x_{1-\rho}=1/x_\rho\) and conjugation, are
\[
r e^{i\theta},\quad r e^{-i\theta},\quad r^{-1}e^{-i\theta},\quad r^{-1}e^{i\theta}.
\]
Their \(\alpha\)-th powers sum to
\[
(r^\alpha+r^{-\alpha})(e^{i\alpha\theta}+e^{-i\alpha\theta})
=4\cosh(\alpha a)\cos(\alpha\theta),
\]
so \(\lambda_{\mathcal Z}(\alpha)=\sum_{\sigma\in\mathcal Z}(1-x_\sigma^\alpha)=4[1-\cosh(\alpha a)\cos(\alpha\theta)]\). \(\square\)

For each \(\theta\in(0,\pi)\) set
\[
a_*(\theta):=
\begin{cases}
-\log\cos\theta,&\cos\theta>0,\\
+\infty,&\cos\theta\le0.
\end{cases}
\tag{2.5}
\]
Lemma 2.1 says that the admissible off-critical quartets are exactly those parametrized by \(\theta\in(0,\pi)\) and \(0<a<a_*(\theta)\).

### Theorem 2.1 (Exact criterion for a single quartet)

Let \(A\subset(0,\infty)\). The following are equivalent:

(i) Every admissible off-critical quartet \(\mathcal Z\) as in Lemma 2.1 satisfies \(\lambda_{\mathcal Z}(\alpha)<0\) for at least one \(\alpha\in A\) (equivalently, no admissible off-critical quartet has \(\lambda_{\mathcal Z}(\alpha)\ge0\) for all \(\alpha\in A\)).

(ii) For every \(\theta\in(0,\pi)\) and every \(a\in(0,a_*(\theta))\) there exists \(\alpha\in A\) such that
\[
\cosh(\alpha a)\cos(\alpha\theta)>1.
\tag{2.6}
\]

**Proof.** By (2.4), \(\lambda_{\mathcal Z}(\alpha)<0\) is equivalent to \(\cosh(\alpha a)\cos(\alpha\theta)>1\), and \(\lambda_{\mathcal Z}(\alpha)\ge0\) for all \(\alpha\in A\) is equivalent to \(\cosh(\alpha a)\cos(\alpha\theta)\le1\) for all \(\alpha\in A\). Thus the failure of (i) is precisely the failure of (ii). \(\square\)

---

## 3. Lacunary sequences: an explicit off-critical quartet invisible on all orders

### Theorem 3.1 (Lacunary no-go)

Let \(0<\alpha_1<\alpha_2<\cdots\) satisfy \(\alpha_j\to\infty\) and suppose there is \(J\) such that
\[
\alpha_{j+1}\ge 8\,\alpha_j\qquad\text{for all }j\ge J.
\tag{3.1}
\]
Then there exist \(\theta\in(\pi/2,\pi)\) and \(a>0\) such that the off-critical quartet \(\mathcal Z(\theta,a)\) of (2.1) is admissible and satisfies
\[
\lambda_{\mathcal Z(\theta,a)}(\alpha_j)>0\qquad\text{for every }j\ge1.
\tag{3.2}
\]
Consequently, positivity of the fractional Li values at every order of such a lacunary sequence does **not** force RH, even in the class of finite symmetric zero models.

**Proof.** Let
\[
E:=\{\phi\in\mathbb R:\ \cos\phi\le0\}
=\bigcup_{k\in\mathbb Z}\left[2\pi k+\frac\pi2,\ 2\pi k+\frac{3\pi}2\right].
\tag{3.3}
\]
Fix a closed base interval \(I_0\subset(\pi/2,\pi)\) of length \(\ell_0=\pi/8\). Choose \(J_0\ge J\) so large that
\[
\alpha_{J_0}\ell_0>8\pi.
\tag{3.4}
\]
Starting with \(I_{J_0-1}:=I_0\), we construct nested closed intervals \(I_j\) for \(j\ge J_0\). Suppose \(I_{j-1}\subset I_0\) has length \(\ell_{j-1}\) satisfying \(\alpha_j\ell_{j-1}\ge8\pi\) (for \(j=J_0\) this follows from (3.4); for \(j>J_0\) it will follow from the induction below). On \(I_{j-1}\), the function \(\theta\mapsto\alpha_j\theta\) increases by \(\alpha_j\ell_{j-1}\ge8\pi\). Any closed real interval of length at least \(8\pi\) contains at least three complete translates of the basic arc \([\frac\pi2,\frac{3\pi}2]\) shifted by multiples of \(2\pi\), and hence at least two disjoint such copies. Hence the preimage
\[
\{\theta\in I_{j-1}:\ \alpha_j\theta\in E\}
\]
contains at least two disjoint closed intervals of length exactly \(\pi/\alpha_j\). Let \(I_j\) be one of them; it automatically satisfies \(I_j\subset I_0\) and \(\ell_j:=\pi/\alpha_j\). Because \(\alpha_{j+1}\ge8\alpha_j\), the next interval satisfies \(\alpha_{j+1}\ell_j\ge8\alpha_j\cdot(\pi/\alpha_j)=8\pi\), so the induction continues.

Thus at each level \(j\ge J_0\) the set
\[
K_j:=\{\theta\in I_0:\ \cos(\alpha_i\theta)\le0\ \text{for all }J_0\le i\le j\}
\]
contains at least \(2^{j-J_0+1}\) disjoint closed intervals (each interval at level \(j-1\) contains at least two disjoint children at level \(j\)). By compactness of \(I_0\), the nested intersection
\[
K:=\{\theta\in I_0:\ \cos(\alpha_i\theta)\le0\ \text{for all }i\ge J_0\}
=\bigcap_{j\ge J_0}K_j
\]
is uncountable: each infinite binary branch has a nonempty nested intersection, and branches that diverge at some level lie in disjoint intervals. On the other hand, for each fixed \(i<J_0\) the set \(\{\theta\in I_0:\alpha_i\theta\in2\pi\mathbb Z\}\) is finite. Hence we may choose
\[
\theta\in K\setminus\bigcup_{i<J_0}\{\theta:\alpha_i\theta\in2\pi\mathbb Z\}.
\tag{3.5}
\]
Then \(\theta\in(\pi/2,\pi)\), so \(\cos\theta<0\) and the admissibility condition (2.3) holds for every \(a>0\).

For \(i<J_0\) we have \(c_i:=\cos(\alpha_i\theta)<1\). If \(c_i\le0\), no restriction on \(a>0\) is needed; if \(0<c_i<1\), the inequality \(\cosh(\alpha_i a)c_i<1\) is equivalent to
\[
0<a<\frac{\operatorname{arccosh}(1/c_i)}{\alpha_i}.
\]
Choose \(a>0\) smaller than all these finitely many positive bounds. Then for every \(i<J_0\),
\[
\cosh(\alpha_i a)\cos(\alpha_i\theta)<1,
\]
while for every \(i\ge J_0\), \(\cos(\alpha_i\theta)\le0<1\) and hence \(\cosh(\alpha_i a)\cos(\alpha_i\theta)\le0<1\). By (2.4),
\[
\lambda_{\mathcal Z(\theta,a)}(\alpha_i)
=4\bigl[1-\cosh(\alpha_i a)\cos(\alpha_i\theta)\bigr]>0
\]
for every \(i\ge1\). This proves (3.2). \(\square\)

### Example 3.2 (The sequence \(\alpha_j=2^j\))

For \(\alpha_j=2^j\) (\(j\ge1\)) one can take \(\theta=2\pi/3\) and any \(a>0\). Since \(2^j\equiv1\) or \(2\pmod3\), one has
\[
\cos\left(\frac{2\pi}{3}\,2^j\right)=-\frac12
\qquad(j\ge1).
\]
Here \(\cos\theta=\cos(2\pi/3)=-1/2<0\), so every \(a>0\) is admissible, and
\[
\lambda_{\mathcal Z(\theta,a)}(2^j)
=4\left[1+\frac12\cosh(2^j a)\right]>0
\qquad(j\ge1).
\tag{3.6}
\]
The same quartet has \(\lambda_{\mathcal Z}(3n)<0\) for every \(n\ge1\), because \(\cos(2\pi n)=1\). Thus the unbounded sparse sequence \(\{2^j\}\) is invisible to an explicit off-critical quartet, although the integer order \(3\) detects it.

### Remark 3.3

The quartet in Example 3.2 depends on the sequence only through its arithmetic: the sequence \(2^j\) avoids the resonance class \(0\bmod3\) at which the cosine equals \(1\). Theorem 3.1 covers all sequences that grow at least geometrically with ratio at least \(5\) eventually, including \(j!\), \(2^{2^j}\), and \(\lfloor 10^j\rfloor\), regardless of their arithmetic.

---

## 4. Arithmetic progressions: positivity at \(q n\) forces the critical line

### Lemma 4.1 (Recurrence of finite cosine sums)

Let \(\theta_1,\dots,\theta_M\in\mathbb R\) and \(q>0\). There exists a strictly increasing sequence of positive integers \(n_k\to\infty\) such that
\[
\sum_{m=1}^M\cos(q n_k\theta_m)\longrightarrow M.
\tag{4.1}
\]

**Proof.** Set \(\beta=(q\theta_1,\dots,q\theta_M)\pmod{2\pi}\in\mathbb T^M\). By compactness of the torus, the sequence \(n\beta\) has a convergent subsequence \(n_j\beta\to\eta\) with \(n_j\to\infty\). Put \(d_j:=n_{j+1}-n_j\ge1\). If \(d_j\) is unbounded, pass to a subsequence with \(d_j\to\infty\); then
\[
d_j\beta=(n_{j+1}-n_j)\beta\longrightarrow\eta-\eta=0
\quad\text{in }\mathbb T^M.
\]
If \(d_j\) is bounded, some integer \(d\ge1\) occurs infinitely often along a subsequence; then \(d\beta=0\) in \(\mathbb T^M\), and taking \(m_j:=j\,d\to\infty\) gives \(m_j\beta=0\). In either case there is a sequence \(m_j\to\infty\) with \(m_j\beta\to0\) in \(\mathbb T^M\). Thus \(m_j q\theta_\ell\in2\pi\mathbb Z+o(1)\) for every \(\ell\), hence \(\cos(q m_j\theta_\ell)\to1\) and the cosine sum tends to \(M\). \(\square\)

### Theorem 4.2 (Arithmetic-progression sufficiency)

Fix \(q>0\). Let \(\mathcal Z\) be a symmetric zero model of Li type (Section 1). If
\[
\lambda_{\mathcal Z}(q n)\ge0\qquad\text{for every }n\in\mathbb N,
\tag{4.2}
\]
then every \(\rho\in\mathcal Z\) satisfies \(\Re\rho=\frac12\). In particular, for the nontrivial zeros of \(\xi\),
\[
\text{RH}\quad\Longleftrightarrow\quad \lambda(q n)\ge0\ \text{for all }n\ge1
\qquad(\text{any fixed }q>0).
\tag{4.3}
\]

**Proof.** Assume, for contradiction, that \(\mathcal Z\) has at least one off-critical zero. Let
\[
a_{\max}:=\sup\{a_\rho:\ \rho\text{ is an off-critical quartet representative}\}>0.
\]
By (1.6), \(a_\rho\le2/|\rho|\to0\) as \(|\rho|\to\infty\). Hence only finitely many quartet representatives have \(a_\rho\ge a_{\max}/2\), and the supremum is attained and is a maximum over a finite nonempty set \(K\) of quartets. Write \(M:=|K|\), and enumerate their angles as \(\theta_1,\dots,\theta_M\in(0,\pi)\).

Let \(a_2<a_{\max}\) be the maximum of \(a_\rho\) over all non-dominant off-critical quartet representatives, if there are any; otherwise set \(a_2=0\). Since only finitely many representatives have \(a_\rho\ge a_{\max}/2\) and the remaining tail tends to \(0\), we have \(a_2<a_{\max}\) (with \(a_2=0\) if no other off-critical quartet exists).

For \(\alpha>0\) split (1.4) into the dominant quartets, all remaining off-critical quartets, and the critical pairs:
\[
\lambda_{\mathcal Z}(\alpha)
=4M-4\cosh(\alpha a_{\max})S(\alpha)+R(\alpha)+C(\alpha),
\tag{4.4}
\]
where
\[
S(\alpha):=\sum_{k=1}^M\cos(\alpha\theta_k),
\tag{4.5}
\]
and \(R(\alpha)\) is the contribution of non-dominant off-critical quartets (zero if there are none), while
\[
C(\alpha):=\sum_{\text{critical pairs}}2\left[1-\cos(\alpha\theta_\rho)\right]\ge0.
\tag{4.6}
\]

We estimate the remainder. Take \(\alpha\ge4\) and put \(R_\alpha:=\alpha^2\ge16\).

**Tail \(|\rho|>R_\alpha\).** For \(u=\alpha a_\rho\), \(v=\alpha\theta_\rho\), (1.6) gives
\[
|u|+|v|\le\sqrt2\,\alpha\sqrt{a_\rho^2+\theta_\rho^2}
\le \sqrt2\,\alpha\,\frac{2}{|\rho|}
\le\frac{2\sqrt2}{\alpha}\le1.
\]
Using (1.7), each quartet term in the tail is at most
\[
4e\,\alpha^2(a_\rho^2+\theta_\rho^2)
\le \frac{16e\,\alpha^2}{|\rho|^2}.
\]
Summing over quartet representatives and then over all zeros (a harmless factor \(4\)), and using (1.8) with \(R=R_\alpha=\alpha^2\),
\[
|R_{\mathrm{tail}}(\alpha)|
\le 16e\,\alpha^2\sum_{\rho\in\mathcal Z,\ |\rho|>\alpha^2}\frac1{|\rho|^2}
\le 32e\,C_N\frac{\alpha^2(\log(\alpha^2)+1)}{\alpha^2}
=32e\,C_N\bigl(2\log\alpha+1\bigr).
\tag{4.7}
\]
This is \(O(\log\alpha)\).

**Finite part \(|\rho|\le R_\alpha\).** Each non-dominant quartet term is bounded by
\[
4\bigl|\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)-1\bigr|
\le 4\bigl(\cosh(\alpha a_\rho)+1\bigr)
\le 8\cosh(\alpha a_\rho)
\le 8\cosh(\alpha a_2)
\]
for \(\alpha\) large (and the sum is zero if \(a_2=0\) and there are no non-dominant quartets). The number of zeros with \(|\rho|\le\alpha^2\) is at most \(C_N\alpha^2\log(\alpha^2)\le 2C_N\alpha^2\log\alpha\) for \(\alpha\ge2\). Hence
\[
|R_{\mathrm{fin}}(\alpha)|
\le 16 C_N\alpha^2(\log\alpha)\cosh(\alpha a_2).
\tag{4.8}
\]
Since \(a_2<a_{\max}\) and \(\alpha^2\log\alpha=o(e^{\alpha(a_{\max}-a_2)})\),
\[
R(\alpha)=o\bigl(\cosh(\alpha a_{\max})\bigr)\qquad(\alpha\to\infty).
\tag{4.9}
\]

**Critical pairs.** For a critical zero \(\rho=\frac12+i\gamma\) with \(|\rho|\ge2\), (1.6) with \(a_\rho=0\) gives \(|\theta_\rho|\le2/|\rho|\). For the finitely many critical zeros with \(|\rho|<2\), \(\theta_\rho\) is bounded. Since \(1-\cos u\le u^2/2\),
\[
C(\alpha)\le \alpha^2\sum_{\text{critical pairs}}\theta_\rho^2=O(\alpha^2).
\tag{4.10}
\]
Here \(\sum\theta_\rho^2<\infty\) by (1.6) and (1.8); the bound is uniform in \(\alpha\).

Now choose the sequence \(q n_k\) from Lemma 4.1 with \(n_k\to\infty\) and
\[
S(qn_k)\longrightarrow M.
\]
For all sufficiently large \(k\), \(S(qn_k)\ge M/2\). Evaluating (4.4) at \(\alpha=qn_k\) and using (4.9), (4.10), we get
\[
\lambda_{\mathcal Z}(q n_k)
\le 4M-4\cosh(q n_k a_{\max})\cdot\frac M2+o\bigl(\cosh(q n_k a_{\max})\bigr)+O(n_k^2)
\longrightarrow-\infty.
\]
This contradicts (4.2). Therefore no off-critical zero exists, so every zero lies on \(\Re s=\frac12\). For the actual \(\xi\)-function, the reverse implication RH \(\Rightarrow\lambda(qn)\ge0\) follows from Part I, Corollary 3.3 (under RH every real order satisfies \(\lambda(\alpha)\ge0\)). \(\square\)

### Remark 4.3

The proof uses only the discreteness of zeros, the bound \(N_{\mathcal Z}(T)=O(T\log T)\) (equivalently \(\sum|\rho|^{-2}<\infty\)), and the recurrence Lemma 4.1. No Euler product is used in the sufficiency direction. The case \(q=1\) recovers the Keiper–Li mechanism of Part I; the point here is that **any** homogeneous arithmetic progression of real orders \(\{q,2q,3q,\dots\}\) suffices, including progressions avoiding all integers.

---

## 5. Explicit sparse examples and contrast with the squares

The following consequences of Theorem 2.1 show that the arithmetic structure of \(A\), not merely its sparsity or density, controls single-quartet invisibility.

### Proposition 5.1 (Primes and nonmultiples of \(3\) fail)

1. Let \(A=\{p:\ p\text{ prime}\}\). Then the quartet with \(\theta=\pi/2\) and any \(a>0\) is admissible and satisfies
   \[
   \lambda_{\mathcal Z(\pi/2,a)}(p)>0\qquad\text{for every prime }p.
   \tag{5.1}
   \]
2. Let \(A=\{n\in\mathbb N:\ 3\nmid n\}\). Then the quartet with \(\theta=2\pi/3\) and any \(a>0\) is admissible and satisfies
   \[
   \lambda_{\mathcal Z(2\pi/3,a)}(n)>0\qquad\text{for every }n\in A.
   \tag{5.2}
   \]
   In particular, a set of natural density \(2/3\) can fail to force RH in the single-quartet class.

**Proof.** For \(\theta=\pi/2\), \(\cos(\pi\alpha/2)\) equals \(0\) for odd \(\alpha\) and \(-1\) for \(\alpha\equiv2\pmod4\). Primes are either \(2\) or odd, so \(\cos(p\pi/2)\in\{-1,0\}\), giving
\[
\lambda_{\mathcal Z(\pi/2,a)}(p)=4\left[1-\cosh(pa)\cos\frac{\pi p}{2}\right]>0.
\]
For \(\theta=2\pi/3\), if \(3\nmid n\) then \(\cos(2\pi n/3)=-1/2\), so
\[
\lambda_{\mathcal Z(2\pi/3,a)}(n)=4\left[1+\frac12\cosh(na)\right]>0.
\]
Admissibility follows from \(\cos\theta\le0\) and Lemma 2.1. \(\square\)

### Proposition 5.2 (Triple multiples)

If \(A\subset 3\mathbb N\) is any infinite sequence of multiples of \(3\), then the quartet \(\mathcal Z(2\pi/3,a)\) has \(\lambda_{\mathcal Z}(3m)=4[1-\cosh(3ma)]<0\) for every \(m\ge1\). Thus for that particular quartet, orders \(3m\) detect it while nonmultiples of \(3\) do not.

### Lemma 5.3 (Simultaneous recurrence along squares)

For any finite real numbers \(\theta_1,\dots,\theta_M\), there exists a strictly increasing sequence \(n_k\to\infty\) such that
\[
\frac{n_k^2\theta_m}{2\pi}\longrightarrow0\pmod1
\qquad(m=1,\dots,M).
\tag{5.3}
\]

**Proof.** Put \(\lambda_m:=\theta_m/(2\pi)\). Choose a \(\mathbb Q\)-basis of \(\mathbb R\) containing \(1\) and all \(\lambda_m\), and write
\[
\lambda_m=r_m+\sum_{l=1}^r c_{ml}\alpha_l,
\qquad r_m,c_{ml}\in\mathbb Q,
\]
where \(1,\alpha_1,\dots,\alpha_r\) are \(\mathbb Q\)-linearly independent. If \(r=0\), choose \(q\ge1\) with \(q^2r_m\in\mathbb Z\) for all \(m\); then \(n_k:=kq\) gives \(n_k^2\lambda_m\in\mathbb Z\). If \(r\ge1\), choose \(q\ge1\) such that \(q^2r_m\in\mathbb Z\) and \(q^2c_{ml}\in\mathbb Z\) for all \(m,l\). For \(n=qm\),
\[
n^2\lambda_m=m^2q^2r_m+\sum_{l=1}^r m^2q^2c_{ml}\alpha_l
\equiv \sum_{l=1}^r d_{ml}m^2\alpha_l\pmod1,
\qquad d_{ml}:=q^2c_{ml}\in\mathbb Z.
\]
By Weyl's criterion, the sequence \((m^2\alpha_1,\dots,m^2\alpha_r)\bmod1\) is equidistributed in \(\mathbb T^r\): for every nonzero \(h\in\mathbb Z^r\), the number \(h\cdot\alpha\) is irrational by the \(\mathbb Q\)-independence of \(1,\alpha_1,\dots,\alpha_r\), so \(m^2(h\cdot\alpha)\) is uniformly distributed modulo \(1\). In particular there is a subsequence \(m_k\to\infty\) with \(m_k^2\alpha_l\to0\pmod1\) for every \(l\). Then \(n_k:=qm_k\) satisfies (5.3). \(\square\)

### Theorem 5.4 (The squares suffice in the full Li class)

Let \(\mathcal Z\) be any symmetric zero model of Li type. If
\[
\lambda_{\mathcal Z}(n^2)\ge0\qquad\text{for every }n\ge1,
\tag{5.4}
\]
then every zero of \(\mathcal Z\) lies on \(\Re s=\frac12\). In particular, for the nontrivial zeros of \(\xi\),
\[
\text{RH}\quad\Longleftrightarrow\quad\lambda(n^2)\ge0\ \text{for all }n\ge1.
\tag{5.5}
\]

**Proof.** Suppose there is an off-critical quartet and keep the notation \(a_{\max},M,\theta_1,\dots,\theta_M,R(\alpha),C(\alpha)\) of the proof of Theorem 4.2. Thus (4.4) and the estimates (4.9)–(4.10) hold for all \(\alpha\ge4\). Let \(n_k\to\infty\) be the sequence from Lemma 5.3 and set \(\alpha_k:=n_k^2\). Then
\[
S(\alpha_k)=\sum_{m=1}^M\cos(\alpha_k\theta_m)
=\sum_{m=1}^M\cos\left(2\pi n_k^2\frac{\theta_m}{2\pi}\right)\longrightarrow M.
\]
For large \(k\), \(S(\alpha_k)\ge M/2\), and (4.4), (4.9), (4.10) give
\[
\lambda_{\mathcal Z}(n_k^2)
\le 4M-4\cosh(n_k^2a_{\max})\cdot\frac M2
+o\bigl(\cosh(n_k^2a_{\max})\bigr)+O(n_k^4)
\longrightarrow-\infty,
\]
contradicting (5.4). Hence no off-critical zero exists. The reverse implication under RH is again Part I, Corollary 3.3. \(\square\)

### Remark 5.5

The contrast is now complete across the full Li-type class: the powers of \(2\) (Example 3.2) and the primes (Proposition 5.1) are invisible to an explicit off-critical quartet, while the squares force the critical line in the full class (Theorem 5.4). All three sets have zero density or less, so sparsity and density alone do not determine sufficiency. A full classification of all sparse order sets remains outside this report, as noted in Section 7.

---

## 6. Numerical verification

The deterministic script `verify.py` in this directory verifies the algebra and the explicit nonlinear inequalities at 50 decimal digits using `mpmath`:

1. **Quartet identity (2.4):** for several parameter pairs \((a,\theta,\alpha)\), constructs \(\rho=1/(1-r e^{i\theta})\), checks \(0<\Re\rho<1\), \(\Im\rho>0\), and compares \(\sum_{\sigma\in\mathcal Z}(1-x_\sigma^\alpha)\) directly with \(4[1-\cosh(\alpha a)\cos(\alpha\theta)]\) to 40 digits.
2. **Explicit counterexample quartets:** checks \(\lambda_{\mathcal Z(\pi/2,a)}(p)>0\) for all primes \(p\le199\) at \(a=0.1\); \(\lambda_{\mathcal Z(2\pi/3,a)}(n)>0\) for \(1\le n\le60\), \(3\nmid n\), at \(a=0.2\); and \(\lambda_{\mathcal Z(2\pi/3,a)}(2^j)>0\) for \(1\le j\le12\) at \(a=0.05\), together with \(\lambda_{\mathcal Z(2\pi/3,a)}(3)<0\).
3. **Nested-interval lacunary construction:** runs the proof of Theorem 3.1 on the sequence \(\alpha_j=8^j\) (\(j=1,\dots,6\)), constructs a nested interval point \(\theta\), verifies \(\cos(\alpha_j\theta)\le0\) for all \(j\ge J_0\), selects an \(a>0\) satisfying the finitely many initial inequalities, and checks \(\lambda_{\mathcal Z(\theta,a)}(\alpha_j)>0\) for all \(j\).
4. **Progressions:** for a two-quartet model with parameters \((a_1,\theta_1)=(0.12,0.7)\), \((a_2,\theta_2)=(0.08,2.1)\), and several \(q>0\) (including irrational \(q=\sqrt2\)), scans \(1\le n\le2000\) and verifies that \(\lambda_{\mathcal Z}(qn)\) attains strictly negative values; also verifies the recurrence inequality \(S(qn)\ge M/2\) is attained for the dominant pair.
5. **Tail estimate:** checks inequality (1.7) on a deterministic grid \(|u|+|v|\le1\), and checks \(|\Log(1-1/\rho)|\le2/|\rho|\) for deterministic complex samples \(|\rho|\ge2\).
6. **Squares:** verifies the rational case \(\theta=2\pi/7\) at \(n=7\) gives \(\cos(n^2\theta)=1\) and \(\lambda_{\mathcal Z}(49)<0\), scans the irrational case \(\theta=\sqrt2\) (with \(n^2\theta/(2\pi)\)) for \(n\le1500\) to confirm there are large \(n\) with \(\cos(n^2\theta)>1/2\) and negative \(\lambda\), and checks that the two-quartet model above attains a negative value at \(\alpha=n^2\) for some \(n\le200\).

The saved output is `verify_output.txt`, ending with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and relation to the open problem

- **No proof of RH.** The theorem says positivity along an arithmetic progression of fractional orders is equivalent to RH for the actual \(\xi\)-function. As with the classical Keiper–Li criterion, the required positivity is not known and is not verified here. RH remains open.
- **Class of models.** The negative result Theorem 3.1 is an obstruction in the class of finite symmetric zero models, exactly as in Part I, Theorem 4.1 and Corollary 4.2. It does not construct a counterexample to RH for \(\xi\); it shows that no criterion based only on positivity at a lacunary order set can be valid in that class. The positive result Theorem 4.2 applies to every symmetric zero model of Li type, and in particular to the actual \(\xi\).
- **Lacunarity threshold.** Theorem 3.1 requires \(\alpha_{j+1}/\alpha_j\ge8\) eventually. The explicit sequence \(2^j\) shows failure already at ratio \(2\), but a sharp threshold for all ratios \(>1\) is not claimed. Sequences such as \(j^2\) (the squares) or \(\lfloor j\log j\rfloor\) are not covered by Theorem 3.1; the squares are instead settled in the full class by Theorem 5.4.
- **Sparse orders.** Theorem 3.1 excludes lacunary sequences with ratio at least \(8\) eventually, and Example 3.2 excludes \(2^j\); Proposition 5.1 excludes primes and nonmultiples of \(3\) in the single-quartet class. Theorem 5.4 shows that the sparse squares sequence \(\{n^2\}\) does force the critical line in the full class. Other sparse sequences (for example \(\lfloor j\log j\rfloor\)) remain unclassified.
- **Arithmetic progressions only.** Theorem 4.2 covers homogeneous arithmetic progressions \(\{q n\}\). Sets containing such a progression (for example \(q\mathbb N\) plus arbitrary extra points) also suffice. Shifted progressions \(\{c+qn\}\) are not covered: a resonant dominant frequency with \(q\theta\in2\pi\mathbb Z\) and \(\cos(c\theta)<0\) can have a negative mean for the dominant cosine sum, so the recurrence argument does not apply without modification.
- **No literature-priority claim.** The proofs use only classical zero counting, elementary compact-group recurrence, Weyl equidistribution for squares, and the definitions/results of archived Part I. The new material is the lacunary construction, the fractional AP and square-sequence sufficiency theorems, and the explicit sparse examples.

---

## Appendix A. Notation summary

- \(x_\rho=1-1/\rho\).
- \(a_\rho=-\log|x_\rho|\) for the off-critical representative with \(\Re\rho>1/2\); \(\theta_\rho=\arg x_\rho\in(0,\pi)\).
- \(\lambda_{\mathcal Z}(\alpha)=\sum_{\text{quartets}}4[1-\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)]+\sum_{\text{pairs}}2[1-\cos(\alpha\theta_\rho)]\).
- Quartet parametrization: \(x=e^{-a}e^{i\theta}\), \(r=e^{-a}\), \(\rho=1/(1-x)\); admissible iff \(r>\cos\theta\).
- Single-quartet value: \(\lambda_{\mathcal Z}(\alpha)=4[1-\cosh(\alpha a)\cos(\alpha\theta)]\).
- Lacunary no-go: \(\alpha_{j+1}\ge8\alpha_j\) eventually \(\Rightarrow\) an admissible quartet has \(\lambda_{\mathcal Z}(\alpha_j)>0\) for all \(j\).
- AP sufficiency: \(\lambda_{\mathcal Z}(q n)\ge0\ \forall n\ge1\Rightarrow\) all zeros of \(\mathcal Z\) satisfy \(\Re\rho=1/2\).
