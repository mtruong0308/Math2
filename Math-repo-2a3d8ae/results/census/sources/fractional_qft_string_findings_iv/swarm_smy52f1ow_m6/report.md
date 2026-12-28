# N6 (new run) — Entire-kinetic zeta on the p-adic Tate-curve worldsheet: a log-periodic obstruction and the exact fractional determinant

**Swarm `smy52f1ow`, member `m6`, direction `d2` (Q5).**

**Status.** Complete proof of the results below, with deterministic verification in
`verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`).
All imported data are listed explicitly in §1 and `sources.md`. No literature-priority
claim is made.

---

## 0. Summary

This report continues the archived Archimedean comparison of the spectral fractional
scalar and an entire-kinetic scalar on a flat two-torus
(`results/fractional_qft_string_findings_iii/swarm_smy50crzj_m6/report.md`). That
archive left open the non-Archimedean edge: *"It does not rule out ... non-Archimedean
(Bruhat–Tits tree) p-adic worldsheet constructions."* Here we settle the corresponding
one-loop free-scalar comparison on the compact p-adic one-loop worldsheet, the Tate
curve \(E=\mathbb Q_p^\times/p^{m\mathbb Z}\), with the boundary Vladimirov operator
\(D\) of the p-adic string worldsheet.

Let \(p\) be prime and \(m\ge 1\). We recall the operator \(D\) (defined in §1; the
same operator as in Huang–Jepsen, arXiv:2604.00970, eqs. (1.3)–(1.6)) and prove its
full spectrum from multiplicative characters. The main new one-loop facts are:

1. **Exact fractional side on the p-adic worldsheet (extending the operator and
   determinant of [HJ]).** The full spectral zeta of \(D\) (angular plus radial modes)
   is regular at \(0\), has
   \[
   \zeta_D(0)=-1,
   \qquad
   \det\nolimits_\zeta D
   =m^2\,\frac{1-p^{-1}}{(1-p^{-m})^2},
   \]
   and \(\zeta_D\) has simple poles at \(s=1+2\pi i k/\log p\) (\(k\in\mathbb Z\)) with
   \(\operatorname*{Res}_{s=1}\zeta_D(s)=\frac{m(p-1)}{p\log p}\).
   (The determinant identity is the \(p\)-adic one-loop determinant of [HJ, eq. (5.6)],
   rederived here; the full zeta normalization \(\zeta_D(0)=-1\), the negative value
   below, the fractional powers and the entire-kinetic analysis are proved in this
   report.) Therefore for every \(a>0\)
   \[
   \zeta_{D^a}(w)=\zeta_D(aw),\qquad
   \det\nolimits_\zeta(D^a)
   =\left(m^2\,\frac{1-p^{-1}}{(1-p^{-m})^2}\right)^a,
   \qquad
   \zeta_{D^a}(0)=-1,
   \]
   and under \(D\mapsto \rho D\) (\(\rho>0\)) the determinant scales as
   \(\rho^{-a}\). This mirrors the Archimedean torus fractional determinant formula
   \((\det'A)^s\), but with the explicit p-adic constant.

2. **Entire-kinetic obstruction with a new, genuinely p-adic singularity.** Let
   \(c>0\) and \(K_c=e^{cD}\), the entire deformation of the worldsheet kinetic
   operator. Its spectral zeta
   \[
   \zeta_{c}(w):=\sum_{\lambda>0}e^{-wc\lambda},\qquad \operatorname{Re}w>0,
   \]
   is absolutely convergent and holomorphic in \(\operatorname{Re}w>0\), but as
   \(w\to0^+\)
   \[
   \boxed{\;
   \zeta_{c}(w)
   =\frac{m(p-1)}{p\,c\log p\,w}\,
     Q\!\left(\log_p\!\big(c(p-1)w\big)\right)-1
   +\frac{2c\,m(p-1)^2}{(p+1)(p^m-1)}\,w
   +O\!\left(w^{1+\delta}\right)
   \;}
   \qquad\text{for every }\delta\in(0,1),
   \]
   where
   \[
   Q(x)=\sum_{k\in\mathbb Z}\Gamma\!\left(1+\frac{2\pi i k}{\log p}\right)e^{-2\pi i kx}
   \]
   is a real, \(C^\infty\), \(1\)-periodic, **nonconstant** function with mean \(1\).
   Consequently:
   * the singularity at \(w=0\) is **not a simple pole with constant residue**: the
     coefficient of \(w^{-1}\) is \(R\,Q(\log_p(c(p-1)w))\) with
     \(R=\frac{m(p-1)}{p\,c\log p}\), which oscillates log-periodically;
   * **no Hadamard finite part exists**: for no \(R'\in\mathbb C\) is
     \(\lim_{w\to0^+}[\zeta_c(w)-R'/w]\) finite;
   * the standard zeta determinant \(\exp(-\zeta_c'(0))\) does not exist;
   * the constant term \(-1\) and the first analytic Taylor coefficient
     \(2c\,m(p-1)^2/((p+1)(p^m-1))\) are still canonical.

3. **Negative integer value and failure of trace-log collapse.** On the Archimedean
   torus all negative-integer zeta values vanish, so the trace-log prescription makes
   an entire kinetic parameter \(c\) disappear. Here
   \[
   \zeta_D(-1)=-\frac{2m(p-1)^2}{(p+1)(p^m-1)}\ne0,
   \]
   and the trace-log prescription gives
   \[
   \log\det\nolimits_{\mathrm{TL}}(e^{cD})=c\,\zeta_D(-1)\ne0,
   \qquad
   \log\det\nolimits_{\mathrm{TL}}(D e^{cD})
   =\log\det\nolimits_\zeta D+c\,\zeta_D(-1).
   \]
   So \(c\) does not drop out on the p-adic worldsheet. (For the opposite sign
   \(c<0\), the series \(\sum e^{|c|w\lambda}\) diverges in every right half-plane
   \(\operatorname{Re}w>0\); it converges in \(\operatorname{Re}w<0\) and inherits the
   same log-periodic singularity at \(w=0\) from the left.)

**Scope.** This is an exact one-loop free-scalar statement on the explicit p-adic
worldsheet spectral triple. It does not construct an interacting p-adic scalar; see
§6.

---

## 1. Definitions and imported data

### 1.1 The compact p-adic one-loop worldsheet

Let \(p\) be a prime and \(m\in\mathbb N_{\ge1}\). Let \(\mathbb Z_p\) be the \(p\)-adic
integers with additive Haar measure normalized by \(\int_{\mathbb Z_p}dx=1\), so that
\(\mu(p^v\mathbb Z_p)=p^{-v}\) and \(\mu(p^v\mathbb Z_p^\times)=p^{-v}(p-1)\). Let
\[
E:=\bigcup_{v=0}^{m-1}p^v\mathbb Z_p^\times
   \;\simeq\;\mathbb Q_p^\times/p^{m\mathbb Z},
\]
with multiplicative Haar measure
\[
d^*x=\frac{dx}{|x|_p},
\qquad
\mu^*(E)=m\,\frac{p-1}{p}.
\]
Here \(E\) is a compact abelian multiplicative group, the boundary (Tate curve) of the
Bruhat–Tits tree quotient \(T_p/\langle\operatorname{diag}(p^m,1)\rangle\).

Define, for compactly supported locally constant \(\phi\colon E\to\mathbb C\),
\[
(D\phi)(x)
 :=-c_p\int_E H(z,x)\bigl(\phi(z)-\phi(x)\bigr)\,d^*z,
\tag{1.1}
\]
with
\[
H(z,x):=\frac{|x|_p\,|z|_p}{|x-z|_p^2}
 +\frac{1}{p^m-1}\left(\frac{|x|_p}{|z|_p}+\frac{|z|_p}{|x|_p}\right),
\qquad
c_p:=\frac{p(1-p^{-1})^2}{1-p^{-2}}=\frac{p(p-1)}{p+1}.
\tag{1.2}
\]
This is the boundary dual action operator of the p-adic one-loop string action
\(S=\int_E \phi(x)D\phi(x)\,d^*x\) from Huang–Jepsen [HJ, eqs. (1.3)–(1.5)]. We use
the operator as an input; the spectral and zeta analysis below is rederived.

**Elementary invariances.**
(1) \(H(\lambda z,\lambda x)=H(z,x)\) for all \(\lambda\in E\). Indeed, both numerator
and denominator of the first term scale by \(|\lambda|^2\), and the ratios in the
second term are unchanged.
(2) \(H(z,x)=H(z/x,1)\) by (1) with \(\lambda=x^{-1}\).
(3) \(d^*z\) is invariant under \(z\mapsto xz\). Thus if one sets
\[
(D\phi)(x)=-c_p\int_E H(w,1)\bigl(\phi(xw)-\phi(x)\bigr)\,d^*w,
\tag{1.3}
\]
\(D\) is a convolution-minus-identity operator on the compact abelian group \(E\).
It is self-adjoint and positive semidefinite, and its kernel contains the constants.

### 1.2 Characters of \(E\)

Write \(z=p^{v(z)}\hat z\) with \(v(z)\in\mathbb Z/m\mathbb Z\) and
\(\hat z\in\mathbb Z_p^\times\). Every continuous unitary character of \(E\) is
\[
\pi(z)=\zeta(v(z))\,\widehat\pi(\hat z),
\tag{1.4}
\]
where \(\zeta(v)=\omega^v\) for an \(m\)-th root of unity \(\omega\), and
\(\widehat\pi\colon\mathbb Z_p^\times\to U(1)\) is a continuous unitary character.
Since \(\mathbb Z_p^\times\cong(\mathbb Z/p^n\mathbb Z)^\times\) up to torsion, every
\(\widehat\pi\) has a finite conductor \(n\ge0\): the least \(n\ge1\) such that
\(\widehat\pi\) is trivial on \(1+p^n\mathbb Z_p\), if \(\widehat\pi\) is nontrivial
(\(\widehat\pi\not\equiv1\)); the trivial character has conductor \(0\).

### 1.3 Imported analytical facts (identified as such)

* **[I1] Mellin and Gamma facts** (classical): for \(\operatorname{Re}s>0\),
  \(\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt\); \(\Gamma\) is meromorphic with simple
  poles at \(0,-1,-2,\ldots\) and is never zero; Stirling's bound gives
  \(|\Gamma(\sigma+it)|\le C_\sigma (1+|t|)^{\sigma-1/2}e^{-\pi|t|/2}\), so the
  Fourier series of \(Q\) below converges with all derivatives.
* **[I2] p-adic characters and Haar measure** (classical): the character group of
  \(\mathbb Z_p^\times\) is discrete; characters of exact conductor \(n\ge2\) are
  precisely the characters of \((\mathbb Z/p^n\mathbb Z)^\times\) not factoring
  through \((\mathbb Z/p^{n-1}\mathbb Z)^\times\), of cardinality
  \(\varphi(p^n)-\varphi(p^{n-1})=p^{n-2}(p-1)^2\) (with the convention
  \(\varphi(p)=p-1\)); for \(n=1\) there are \(p-2\) nontrivial characters of
  \(\mathbb F_p^\times\). Orthogonality: the sum of a nontrivial character over a
  finite group is \(0\).
* **[I3] Huang–Jepsen operator** [HJ]: the definition (1.1)–(1.2) of \(D\) and the
  identification of the p-adic one-loop worldsheet with \(E\). We do **not** import
  the paper's spectrum or determinant (5.6) as black boxes; they are proved below
  (the finite-group counting and the p-adic integral \(J_n\) are elementary).
* **[I4] Archived Archimedean comparison**: the flat-torus entire-kinetic zeta
  boundary pole, trivial negative-integer values, and KL no-go from
  `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m6/report.md`.
  Nothing from that archive is used in the proofs of the new identities below; the
  archived statements are only the comparison target.

All other statements are proved here.

---

## 2. Complete spectrum of \(D\)

**Proposition 2.1 (eigenvalue functional).** Every character \(\pi\) of \(E\) is an
eigenfunction of \(D\), with eigenvalue
\[
\lambda_\pi=-c_p\int_E H(w,1)\bigl(\pi(w)-1\bigr)\,d^*w .
\tag{2.1}
\]
The constant character has eigenvalue \(0\).

**Proof.** From (1.3), using \(\pi(xw)=\pi(x)\pi(w)\), gives
\((D\pi)(x)=\pi(x)[-c_p\int_E H(w,1)(\pi(w)-1)d^*w]\). ∎

The compact abelian group \(E\) has a complete orthonormal system of characters in
\(L^2(E,d^*x)\); since \(D\) commutes with multiplication by every \(\lambda\in E\)
(it is convolution), the character basis diagonalizes \(D\). Thus (2.1) gives the
whole spectrum. We now evaluate it.

### 2.1 The p-adic character integral

**Lemma 2.2.** For a nontrivial continuous unitary character \(\widehat\pi\) of
\(\mathbb Z_p^\times\) with conductor \(n\ge1\), define
\[
J_n:=-\int_{\mathbb Z_p^\times}
\frac{\widehat\pi(z)-1}{|z-1|_p^2}\,d^*z
=\int_{\mathbb Z_p^\times}
\frac{1-\widehat\pi(z)}{|z-1|_p^2}\,d^*z .
\tag{2.2a}
\]
Then
\[
J_n=(p+1)p^{n-2}-\frac{2}{p}.
\tag{2.2b}
\]
Equivalently, \(\int_{\mathbb Z_p^\times}
\frac{\widehat\pi(z)-1}{|z-1|^2}d^*z=-(p+1)p^{n-2}+2/p\).

**Proof.** Since \(\widehat\pi\) is trivial on \(1+p^n\mathbb Z_p\), the class
\(z\equiv1\pmod{p^n}\) contributes \(0\). On a class
\(a\pmod{p^n}\), \(|z|_p=1\), so \(d^*z=dz\), the class has measure \(p^{-n}\), and
\(|z-1|_p=p^{-v_p(a-1)}=p^{-r}\). Hence
\[
J_n=p^{-n}\sum_{\substack{a\in(\mathbb Z/p^n\mathbb Z)^\times\\ a\not\equiv1\ (p^n)}}
   (\widehat\pi(a)-1)\,p^{2v_p(a-1)}.
\tag{2.3}
\]
For \(r=0,\dots,n-1\) let \(N_r\) be the number of classes with \(v_p(a-1)=r\), and
\(S_r=\sum_{v_p(a-1)=r}\widehat\pi(a)\). Let \(H_r=\{a\in U_n:a\equiv1\pmod{p^r}\}\)
(\(H_0=U_n\), \(H_n=\{1\}\)). Then \(|H_0|=\varphi(p^n)=p^{n-1}(p-1)\) and
\(|H_r|=p^{n-r}\) for \(1\le r\le n\). Since the conductor is \(n\),
\(\widehat\pi\) is nontrivial on \(H_{n-1}\), hence on every \(H_r\) with \(r\le n-1\);
therefore \(\sum_{H_r}\widehat\pi=0\) for \(r<n\), while \(\sum_{H_n}\widehat\pi=1\).
Thus \(S_r=\sum_{H_r}\widehat\pi-\sum_{H_{r+1}}\widehat\pi\) equals \(0\) for
\(r\le n-2\) and \(S_{n-1}=-1\). Moreover
\[
N_0=p^{n-1}(p-2),\qquad
N_r=p^{n-r-1}(p-1)\quad(1\le r\le n-1).
\]
Substituting into (2.3),
\[
\begin{aligned}
\int_{\mathbb Z_p^\times}\frac{\widehat\pi(z)-1}{|z-1|_p^2}\,d^*z
&=p^{-n}\left[-p^{2(n-1)}
  -p^{n-1}(p-2)-p^{n-1}(p-1)\sum_{r=1}^{n-1}p^r\right]\\
  &=p^{-n}\left[-p^{2(n-1)}-p^{n-1}(p^n-2)\right]
  =-\left((p+1)p^{n-2}-\frac2p\right).
\end{aligned}
\]
Multiplying by \(-1\) proves (2.2b).
∎

### 2.2 Radial characters

**Lemma 2.3 (radial eigenvalues).** Let \(\widehat\pi\) have conductor \(n\ge1\), and
let \(\zeta\) be any character of \(\mathbb Z/m\mathbb Z\). Then the eigenvalue of
\(\pi=\zeta\,\widehat\pi\) is independent of \(\zeta\) and \(m\), and equals
\[
\lambda_n=(p-1)p^{n-1}.
\tag{2.4}
\]
The multiplicity of \(\lambda_n\) is
\[
d_1=m(p-2)\quad(n=1),\qquad
d_n=m(p-1)^2p^{n-2}\quad(n\ge2).
\tag{2.5}
\]

**Proof.** Split the integral in (2.1) over the cells \(p^v\mathbb Z_p^\times\),
\(v=0,\dots,m-1\), writing \(w=p^v\widehat w\). For \(v\ge1\),
\[
H(w,1)=\frac{p^{m-v}+p^v}{p^m-1}=:H_v
\tag{2.6}
\]
(independent of \(\widehat w\)), while for \(v=0\),
\(H(w,1)=|w-1|^{-2}+2/(p^m-1)\). Let \(\mu_p=\mu(\mathbb Z_p^\times)=(p-1)/p\).

For \(v\ge1\): \(\int_{p^v\mathbb Z_p^\times}\pi(w)\,d^*w
=\zeta(v)\mu_p\int_{\mathbb Z_p^\times}\widehat\pi(\widehat w)\,d^*\widehat w=0\)
by orthogonality, and \(\int_{p^v\mathbb Z_p^\times}1\,d^*w=\mu_p\); hence the cell
contributes \(-\mu_p H_v\).

For \(v=0\): \(\pi=\widehat\pi\) and
\[
\int_{\mathbb Z_p^\times}\Bigl(\frac{1}{|w-1|^2}
+\frac{2}{p^m-1}\Bigr)(\widehat\pi(w)-1)\,d^*w
= -J_n-\frac{2\mu_p}{p^m-1}.
\]
Adding the \(v\ge1\) cells and using
\(\sum_{v=1}^{m-1}(p^{m-v}+p^v)=2p(p^{m-1}-1)/(p-1)\),
\[
\begin{aligned}
I:&=\int_E H(w,1)(\pi(w)-1)\,d^*w \\
  &= -J_n-\frac{2\mu_p}{p^m-1}
     -\mu_p\sum_{v=1}^{m-1}H_v \\
  &= -J_n-\frac{2(p-1)}{p(p^m-1)}
     -\frac{2(p^{m-1}-1)}{p^m-1}.
\end{aligned}
\]
Using Lemma 2.2, the last two terms combine with the \(2/p\) in \(J_n\) to cancel:
\(2/p-2(p-1)/(p(p^m-1))=2(p^{m-1}-1)/(p^m-1)\). Hence
\[
I=-J_n+(2/p)-2(p-1)/(p(p^m-1))-2(p^{m-1}-1)/(p^m-1)
   =-(p+1)p^{n-2}.
\]
Then \(\lambda_n=-c_p I=c_p(p+1)p^{n-2}=\frac{p(p-1)}{p+1}(p+1)p^{n-2}
=(p-1)p^{n-1}\).

Multiplicities: for \(n=1\) there are \(p-2\) nontrivial characters of
\((\mathbb Z/p)^\times\), times \(m\) choices of \(\zeta\); for \(n\ge2\) there are
\(\varphi(p^n)-\varphi(p^{n-1})=p^{n-2}(p-1)^2\), times \(m\). ∎

### 2.3 Angular characters

**Lemma 2.4 (angular eigenvalues).** Let \(\widehat\pi\) be trivial and
\(\pi(v)=\omega^v\) with \(\omega^m=1\), \(\omega\ne1\). Then
\[
\lambda_\omega
 =\frac{p(p-1)(2-\omega-\omega^{-1})}{p^2-p(\omega+\omega^{-1})+1}
 =(p-1)\left[1-\frac{(p-1)^2}{(p-\omega)(p-\omega^{-1})}\right]>0.
\tag{2.7}
\]
There are \(m-1\) such eigenvalues, one for each \(\omega\ne1\) (conjugate roots give
the same value and are counted with their multiplicity).

**Proof.** Here \(\widehat\pi=1\). The cell \(v=0\) contributes \(0\) because
\(\pi(w)-1=0\) on \(\mathbb Z_p^\times\). For \(v=1,\dots,m-1\), (2.6) gives
\[
I=\int_E H(w,1)(\omega^{v(w)}-1)\,d^*w
 =\frac{\mu_p}{p^m-1}\sum_{v=1}^{m-1}(p^{m-v}+p^v)(\omega^v-1).
\]
Using \(\omega^m=1\) and the geometric sums
\[
\sum_{v=1}^{m-1}p^v\omega^v=\frac{p\omega-p^m}{1-p\omega},
\qquad
\sum_{v=1}^{m-1}p^{m-v}\omega^v=\frac{p(p^m-1)}{p-\omega}-p^m,
\]
\[
\sum_{v=1}^{m-1}(p^{m-v}+p^v)=\frac{2p(p^{m-1}-1)}{p-1},
\]
and simplifying gives
\[
I=-\frac{(p+1)(2-\omega-\omega^{-1})}{p^2-p(\omega+\omega^{-1})+1}.
\]
Since \(c_p=p(p-1)/(p+1)\), \(\lambda_\omega=-c_p I\) is (2.7). Positivity follows
because \(2-\omega-\omega^{-1}=2-2\cos\theta\ge0\) and the denominator is
\(|p-\omega|^2>0\), with equality only for \(\omega=1\). The last expression in
(2.7) follows from
\(p(2-\omega-\omega^{-1}=p^2-p(\omega+\omega^{-1})+1-(p-1)^2\) (check by expansion:
\(p^2-p(\omega+\omega^{-1})+1-(p^2-2p+1)=2p-p(\omega+\omega^{-1})=p(2-\omega-\omega^{-1})\)).
∎

### 2.4 Spectrum theorem and Weyl count

**Theorem 2.5 (spectrum of \(D\)).** The spectrum of \(D\) on \(L^2(E,d^*x)\) consists
of the zero eigenvalue (constants) and:
* the \(m-1\) angular eigenvalues \(\lambda_\omega\) of (2.7), \(\omega^m=1\),
  \(\omega\ne1\);
* the radial eigenvalues \(\lambda_n=(p-1)p^{n-1}\), \(n\ge1\), with multiplicities
  \(d_1=m(p-2)\), \(d_n=m(p-1)^2p^{n-2}\) for \(n\ge2\).

In particular, counting eigenvalues \(\le\Lambda\) along \(\Lambda=\lambda_n\),
\[
N(\lambda_n)=m\lambda_n-1.
\tag{2.8}
\]

**Proof.** This is the combination of §1.2, Proposition 2.1 and Lemmas 2.3–2.4.
For (2.8), the radial multiplicity sum up to \(n\) plus \(m-1\) angular modes is
\(m(p-2)+m(p-1)(p^{n-1}-1)+(m-1)=m(p-1)p^{n-1}-1=m\lambda_n-1\). ∎

---

## 3. Full spectral zeta function, determinant and negative value

For \(\operatorname{Re}s>1\) define the full spectral zeta function (all nonzero
modes, zero mode excluded)
\[
\zeta_D(s):=\sum_{\lambda>0}\lambda^{-s}
 =\sum_{\omega\ne1}\lambda_\omega^{-s}
  +m(p-2)(p-1)^{-s}
  +m(p-1)^2\sum_{n=2}^{\infty}p^{n-2}\bigl((p-1)p^{n-1}\bigr)^{-s}.
\tag{3.1}
\]
The series converges absolutely for \(\operatorname{Re}s>1\).

**Proposition 3.1 (radial part).** Put
\[
\zeta_\pi(s):=m(p-2)(p-1)^{-s}
  +m(p-1)^2\sum_{n=2}^{\infty}p^{n-2}\bigl((p-1)p^{n-1}\bigr)^{-s}.
\tag{3.2}
\]
Then, initially for \(\operatorname{Re}s>1\) and then by analytic continuation,
\[
\zeta_\pi(s)
 =m\,\frac{p^{s+1}-2p^s+1}{(p^s-p)(p-1)^s}.
\tag{3.3}
\]
It is meromorphic with simple poles at \(s_k=1+2\pi i k/\log p\),
\(k\in\mathbb Z\); the residue at \(s_k\) is
\(\frac{m(p-1)}{p\log p}(p-1)^{-2\pi i k/\log p}\), in particular
\(\frac{m(p-1)}{p\log p}\) at \(s=1\).
Moreover
\[
\zeta_\pi(0)=-m,\qquad
\zeta_\pi'(0)=m\log\!\frac{p-1}{p}.
\tag{3.4}
\]

**Proof.** For \(\operatorname{Re}s>1\), put \(q=p^{1-s}\). Then
\[
\sum_{n=2}^\infty p^{n-2}p^{-s(n-1)}
 =p^{-s}\sum_{k=0}^\infty q^k=\frac{p^{-s}}{1-p^{1-s}}
 =\frac{1}{p^s-p}.
\]
Thus
\[
\zeta_\pi(s)
 =m(p-2)(p-1)^{-s}
  +m(p-1)^2(p-1)^{-s}\frac{1}{p^s-p}
 =\frac{m(p-1)^{-s}}{p^s-p}\bigl[(p-2)(p^s-p)+(p-1)^2\bigr],
\]
which simplifies to (3.3) because
\((p-2)(p^s-p)+(p-1)^2=(p-2)p^s-p^2+2p+p^2-2p+1=(p-2)p^s+1=p^{s+1}-2p^s+1\).
The poles occur where \(p^s=p\), i.e. \(s_k=1+2\pi ik/\log p\); the derivative of
\(p^s-p\) at \(s_k\) is \(p\log p\), the factor is
\((p-1)^{s_k}=(p-1)e^{2\pi ik\log(p-1)/\log p}\), and the numerator is
\(p^2-2p+1=(p-1)^2\), giving
\[
\operatorname*{Res}_{s=s_k}\zeta_\pi(s)
 =\frac{m(p-1)}{p\log p}\,e^{-2\pi ik\log(p-1)/\log p}.
\]
In particular, at \(s=1\) (\(k=0\)) the residue is \(m(p-1)/(p\log p)\).
At \(s=0\), the numerator is \(p-1\) and the denominator is \(1-p\), so
\(\zeta_\pi(0)=-m\). Differentiating at \(0\) (or using logarithmic differentiation
of numerator/denominator) gives
\[
\zeta_\pi'(0)=m\frac{(p-2)\log p(1-p)-(p-1)[\log p+(1-p)\log(p-1)]}{(1-p)^2}
 =m\log\frac{p-1}{p},
\]
as displayed in (3.4). ∎

**Proposition 3.2 (angular product).** For \(m\ge1\),
\[
P_{\mathrm{ang}}(p,m):=\prod_{\substack{\omega^m=1\\ \omega\ne1}}\lambda_\omega
 =\frac{m^2(p-1)^{m+1}p^{m-1}}{(p^m-1)^2}.
\tag{3.5}
\]
(The empty product for \(m=1\) is \(1\), and the formula gives \(1\).)

**Proof.** From (2.7),
\[
\lambda_\omega
 =\frac{p(p-1)(2-\omega-\omega^{-1})}{(p-\omega)(p-\omega^{-1})}
 =\frac{p(p-1)(1-\omega)(1-\omega^{-1})}{(p-\omega)(p-\omega^{-1})}.
\]
As \(\omega\) runs through the nontrivial \(m\)-th roots, so does \(\omega^{-1}\), and
\(\prod_{\omega\ne1}(1-\omega)=m\) (value at \(x=1\) of
\((x^m-1)/(x-1)\)), hence
\(\prod_{\omega\ne1}(2-\omega-\omega^{-1})=m^2\).
Also
\(\prod_{\omega\ne1}(p-\omega)=\frac{p^m-1}{p-1}\), and inversion permutes the roots,
so
\[
\prod_{\omega\ne1}(p-\omega)(p-\omega^{-1})
 =\left(\frac{p^m-1}{p-1}\right)^2.
\]
Combining gives (3.5). ∎

**Theorem 3.3 (full zeta values and determinant).** The full spectral zeta
\[
\zeta_D(s)=\sum_{\omega\ne1}\lambda_\omega^{-s}+\zeta_\pi(s)
\tag{3.6}
\]
extends meromorphically to \(\mathbb C\), has simple poles precisely at
\(s=1+2\pi ik/\log p\) (\(k\in\mathbb Z\)) with residue
\(\frac{m(p-1)}{p\log p}\) at \(s=1\), and is regular at \(s=0\). Its special values
are
\[
\zeta_D(0)=-1,
\qquad
\det\nolimits_\zeta D:=e^{-\zeta_D'(0)}
 =m^2\,\frac{1-p^{-1}}{(1-p^{-m})^2},
\tag{3.7}
\]
and
\[
\zeta_D(-1)
 =-\frac{2m(p-1)^2}{(p+1)(p^m-1)}\ne0.
\tag{3.8}
\]

**Proof.** The angular contribution \(\sum_{\omega\ne1}\lambda_\omega^{-s}\) is a
finite sum of entire functions. The poles and residue therefore come from
Proposition 3.1. At \(s=0\), angular contributes \(m-1\), and \(\zeta_\pi(0)=-m\);
hence \(\zeta_D(0)=-1\).

For the derivative,
\[
-\zeta_D'(0)=\sum_{\omega\ne1}\log\lambda_\omega-\zeta_\pi'(0)
 =\log P_{\mathrm{ang}}+\log\!\left(\frac{p}{p-1}\right)^m.
\]
Using (3.5) and (3.4),
\[
\det\nolimits_\zeta D
 =\frac{m^2(p-1)^{m+1}p^{m-1}}{(p^m-1)^2}
  \cdot\left(\frac{p}{p-1}\right)^m
 =\frac{m^2p^{2m-1}(p-1)}{(p^m-1)^2}
 =m^2\frac{1-p^{-1}}{(1-p^{-m})^2}.
\]

It remains to prove (3.8). First, from (3.3),
\[
\zeta_\pi(-1)
 =m\,\frac{p^{0}-2p^{-1}+1}{(p^{-1}-p)(p-1)^{-1}}
 =\frac{2m(1-p^{-1})}{-(p-p^{-1})}
 =-\frac{2m(p-1)}{p+1}.
\]
Second, write \(\lambda_\omega=(p-1)\bigl[1-(p-1)^2/(p-\omega)(p-\omega^{-1})\bigr]\)
from (2.7). The partial fraction
\[
\frac{1}{(p-\omega)(p-\omega^{-1})}
 =\frac{p}{p^2-1}\frac1{p-\omega}
 +\frac{1}{p(p^2-1)}\frac1{\omega-1/p}
\]
(check: multiply by \((p-\omega)(p-\omega^{-1})\) and use \(p\omega-1=p(\omega-p^{-1})\))
and the root sums
\[
\sum_{\omega^m=1}\frac1{p-\omega}=\frac{m p^{m-1}}{p^m-1},
\qquad
\sum_{\omega^m=1}\frac1{\omega-1/p}=\frac{m p}{p^m-1}
\]
(the second from \(\sum_\omega (x-\omega)^{-1}=m x^{m-1}/(x^m-1)\) at \(x=1/p\))
give
\[
\sum_{\omega\ne1}\frac{1}{(p-\omega)(p-\omega^{-1})}
 =\frac{m(p^m+1)}{(p^2-1)(p^m-1)}-\frac1{(p-1)^2}.
\]
Hence
\[
\sum_{\omega\ne1}\lambda_\omega
 =(m-1)(p-1)-(p-1)^3
 \left[\frac{m(p^m+1)}{(p^2-1)(p^m-1)}-\frac1{(p-1)^2}\right]
 =\frac{2mp(p-1)(p^{m-1}-1)}{(p+1)(p^m-1)}.
\]
Adding \(\zeta_\pi(-1)\) yields
\[
\zeta_D(-1)
 =\frac{2m(p-1)}{p+1}\left[\frac{p(p^{m-1}-1)}{p^m-1}-1\right]
 =-\frac{2m(p-1)^2}{(p+1)(p^m-1)}<0.
\]
∎

**Remark 3.4 (comparison of special values).** On the Archimedean torus
\(T^2\) with positive Laplacian \(A_g\), one has \(\zeta_{A_g}(0)=-1\) but
\(\zeta_{A_g}(-k)=0\) for all \(k\ge1\). On the p-adic Tate curve the value at
\(0\) is the same universal number \(-1\), while \(\zeta_D(-1)\) is nonzero and
negative. This difference is responsible for the failure of the trace-log
collapse in Proposition 5.6 below.

---

## 4. Spectral fractional kinetic \(D^a\)

For \(a>0\), define \(D^a\) on the orthogonal complement of the constants by the
spectral theorem (eigenvalues \(\lambda^a\), \(\lambda\in\operatorname{spec}(D)\setminus\{0\}\)).

**Theorem 4.1 (fractional determinant).** For every \(a>0\):
\[
\zeta_{D^a}(w)=\zeta_D(aw),\qquad
\det\nolimits_\zeta(D^a)=\bigl(\det\nolimits_\zeta D\bigr)^a
 =\left(m^2\frac{1-p^{-1}}{(1-p^{-m})^2}\right)^a,
\qquad
\zeta_{D^a}(0)=-1.
\tag{4.1}
\]
Here the equality \(\zeta_{D^a}(w)=\zeta_D(aw)\) holds initially for
\(\operatorname{Re}w>1/a\) and both sides extend meromorphically. If
\(D\mapsto\rho D\) with \(\rho>0\), then
\[
\det\nolimits_\zeta(\rho^aD^a)=\rho^{-a}\det\nolimits_\zeta(D^a).
\tag{4.2}
\]
Consequently \(D^a\) has zeta-determinant Weyl weight \(a\) (in the normalization
in which \(D\mapsto\rho D\) has weight \(1\)).

**Proof.** The eigenvalues of \(D^a\) are \(\lambda^a\), so
\(\zeta_{D^a}(w)=\sum\lambda^{-aw}=\zeta_D(aw)\). The analytic continuation is
regular at \(w=0\); differentiating gives
\(\zeta_{D^a}'(0)=a\zeta_D'(0)\), hence the determinant. The value at \(0\) is
\(\zeta_D(0)=-1\). Finally
\(\zeta_{\rho^aD^a}(w)=\rho^{-aw}\zeta_{D^a}(w)\), so
\[
\zeta_{\rho^aD^a}'(0)
 =-a\log\rho\,\zeta_D(0)+a\zeta_D'(0)
 =a\log\rho+a\zeta_D'(0),
\]
and
\(\det(\rho^aD^a)=e^{-\zeta_{\rho^aD^a}'(0)}
=\rho^{-a}e^{-a\zeta_D'(0)}=\rho^{-a}(\det D)^a\). ∎

---

## 5. Entire-kinetic operator \(e^{cD}\): exact zeta asymptotics and the log-periodic obstruction

Let \(c>0\) and \(K_c=e^{cD}\); this is the spectral analogue on the worldsheet
spectral triple of the p-adic target-space entire form factor
\(p^{-\Box/2}=e^{-(\ln p/2)\Box}\) (the same replacement of a Laplacian by its
exponential used in the archived flat-torus comparison). Its nonzero eigenvalues are
\(e^{c\lambda}>0\).
Define, for \(\operatorname{Re}w>0\),
\[
\zeta_c(w):=\sum_{\lambda>0}e^{-wc\lambda}.
\tag{5.1}
\]
Because \(\lambda_n=(p-1)p^{n-1}\) grows geometrically and the multiplicities grow
only like \(p^n\), the series converges absolutely and uniformly on compact subsets
of \(\{\operatorname{Re}w>0\}\); indeed the radial terms are
\(m(p-1)^2p^{j-1}e^{-wc(p-1)p^j}\).

Set
\[
\alpha:=c(p-1),\qquad
\beta:=\alpha w,\qquad
T(\beta):=\sum_{j=1}^{\infty}p^{j-1}e^{-\beta p^j}.
\tag{5.2}
\]
Then, separating angular, \(n=1\) and \(n\ge2\) radial eigenvalues,
\[
\zeta_c(w)
 =\sum_{\omega\ne1}e^{-wc\lambda_\omega}
  +m(p-2)e^{-\alpha w}
  +m(p-1)^2T(\alpha w).
\tag{5.3}
\]

### 5.1 Mellin transform of the radial sum

**Lemma 5.1.** Let \(L=\log p\). For \(\operatorname{Re}\beta>0\),
\[
T(\beta)=\frac1{2\pi i}\int_{\operatorname{Re}s=c_0}
 \Gamma(s)\beta^{-s}\frac{ds}{p\,(p^{s-1}-1)},
 \qquad c_0>1.
\tag{5.4}
\]
Moreover, with
\[
Q(x):=\sum_{k\in\mathbb Z}
 \Gamma\!\left(1+\frac{2\pi i k}{L}\right)e^{-2\pi i kx},
\tag{5.5}
\]
one has, for any \(\delta\in(0,1)\),
\[
T(\beta)
 =\frac{Q(\log_p\beta)}{p\,L\,\beta}
  -\frac{1}{p-1}
  +\frac{p\,\beta}{p^2-1}
  +O\!\left(\beta^{1+\delta}\right)
 \qquad(\beta\to0^+).
\tag{5.6}
\]

**Proof.** Interchanging sum and Mellin integral for \(c_0>1\),
\[
T(\beta)
 =\frac1{2\pi i}\int_{c_0-i\infty}^{c_0+i\infty}
   \Gamma(s)\beta^{-s}\sum_{j=1}^\infty p^{j-1}p^{-js}\,ds .
\]
The inner sum is
\(\sum_{j=1}^\infty p^{j(1-s)-1}=\frac1p\frac{p^{1-s}}{1-p^{1-s}}
 =\frac1{p(p^{s-1}-1)}\), giving (5.4).

Now move the vertical contour to \(\operatorname{Re}s=c'\) with \(-1<c'<0\).
The integrand is meromorphic; the crossed poles are:
* \(s_k=1+2\pi i k/L\), \(k\in\mathbb Z\), simple poles of
  \((p^{s-1}-1)^{-1}\), with residue \(\frac1L\Gamma(s_k)\beta^{-s_k}\);
* \(s=0\), a simple pole of \(\Gamma\) with residue \(1\), contributing
  \(\frac{\beta^0}{p(p^{-1}-1)}=-\frac1{p-1}\).

Therefore, using \(\beta^{-s_k}=\beta^{-1}e^{-2\pi i k\log\beta/L}
=\beta^{-1}e^{-2\pi i k\log_p\beta}\), the sum over \(k\) gives
\(Q(\log_p\beta)/(pL\beta)\). The remaining contour integral
\(\frac1{2\pi i}\int_{\operatorname{Re}s=c'}\Gamma(s)\beta^{-s}
\frac{ds}{p(p^{s-1}-1)}\) is bounded by
\(C\beta^{-c'}=O(\beta^{\delta})\) with \(\delta=-c'\in(0,1)\): on that line
\(|p^{s-1}-1|\ge1-p^{c'-1}>0\) and \(\int_{\mathbb R}|\Gamma(c'+it)|dt<\infty\).

To get the coefficient of \(\beta\), move further to \(\operatorname{Re}s=c''\in(-2,-1)\).
One crosses the simple pole of \(\Gamma\) at \(s=-1\), where
\(\operatorname{Res}_{s=-1}\Gamma(s)=-1\), giving
\[
(-1)\frac{\beta^{-(-1)}}{p(p^{-2}-1)}=\frac{p\beta}{p^2-1}.
\]
The remaining contour integral is \(O(\beta^{-c''})=O(\beta^{1+\delta})\)
with \(\delta=-c''-1\in(0,1)\). This proves (5.6).

Finally, the properties of \(Q\): Stirling's bound gives
\(|\Gamma(1+2\pi ik/L)|\le C(1+|k|)^{1/2}e^{-\pi^2|k|/L}\), so (5.5) converges
absolutely with all derivatives. Termwise integration gives
\(\int_0^1Q(x)dx=\Gamma(1)=1\). Conjugating \(k\leftrightarrow-k\) gives
\(\overline{Q(x)}=Q(x)\). The \(k=1\) Fourier coefficient is
\(\Gamma(1+2\pi i/L)\ne0\) (Gamma has no zeros and no pole at \(1+2\pi i/L\)),
so \(Q\) is not constant. ∎

### 5.2 Asymptotics of the entire-kinetic zeta

**Theorem 5.2 (log-periodic singularity).** For \(c>0\), with \(L=\log p\),
\(\alpha=c(p-1)\) and \(Q\) as in (5.5),
\[
\boxed{\;
\zeta_c(w)
 =\frac{m(p-1)}{p\,c\,L\,w}\,
   Q\!\left(\log_p(c(p-1)w)\right)
 -1
 +\frac{2c\,m(p-1)^2}{(p+1)(p^m-1)}\,w
 +O\!\left(w^{1+\delta}\right),
 \qquad w\to0^+,
 \;}
\tag{5.7}
\]
for every \(\delta\in(0,1)\).

**Proof.** From (5.3) and (5.6), with \(\beta=\alpha w= c(p-1)w\),
\[
\zeta_c(w)
 =\sum_{\omega\ne1}e^{-wc\lambda_\omega}
  +m(p-2)e^{-\alpha w}
  +\frac{m(p-1)^2}{pL\alpha w}Q(\log_p(\alpha w))
  -\frac{m(p-1)^2}{p-1}
  +\frac{m(p-1)^2p\alpha}{p^2-1}w
  +O(w^{1+\delta}).
\]
Now expand the first two bounded terms:
\[
\sum_{\omega\ne1}e^{-wc\lambda_\omega}
 =(m-1)-wc\sum_{\omega\ne1}\lambda_\omega+O(w^2),
\]
\[
m(p-2)e^{-\alpha w}=m(p-2)-m(p-2)\alpha w+O(w^2).
\]
The leading coefficient is
\[
\frac{m(p-1)^2}{pL\alpha w}=\frac{m(p-1)}{pLcw}.
\]
The constant terms sum to
\[
(m-1)+m(p-2)-\frac{m(p-1)^2}{p-1}=-1.
\]
The coefficient of \(w\) is
\[
-c\sum_{\omega\ne1}\lambda_\omega
 -m(p-2)\alpha
 +\frac{m(p-1)^2p\alpha}{p^2-1}.
\]
Using \(\sum_{\omega\ne1}\lambda_\omega
=\frac{2mp(p-1)(p^{m-1}-1)}{(p+1)(p^m-1)}\) from the proof of Theorem 3.3 and
\(\alpha=c(p-1)\), a direct simplification gives
\[
-c\left[
 \frac{2mp(p-1)(p^{m-1}-1)}{(p+1)(p^m-1)}
 +m(p-2)(p-1)
 -\frac{mp(p-1)^3}{p^2-1}
\right]
 =\frac{2c\,m(p-1)^2}{(p+1)(p^m-1)}.
\]
The remaining \(O(w^2)\) terms are absorbed into \(O(w^{1+\delta})\). ∎

**Corollary 5.3 (no Hadamard finite part and no zeta determinant).**
Let \(R:=\frac{m(p-1)}{p\,c\,\log p}>0\). Then:

1. \(\displaystyle w\zeta_c(w)=R\,Q(\log_p(\alpha w))+O(w)\), and
   \(Q\) is nonconstant \(1\)-periodic. Hence \(w\zeta_c(w)\) has no limit as
   \(w\to0^+\).
2. For no \(R'\in\mathbb C\) does \(\lim_{w\to0^+}(\zeta_c(w)-R'/w)\) exist.
   Indeed, if the limit were finite, multiplying by \(w\) would force
   \(w\zeta_c(w)\to R'\); but by (1) the left side visits periodically spaced values
   \(R\,Q(x)\) with \(x\to-\infty\), forcing \(Q\) to be constant, contradiction.
3. In particular \(\zeta_c\) is not a simple pole with a constant residue at
   \(w=0\); the standard zeta determinant \(\exp(-\zeta_c'(0))\) does not exist.
   The average residue over one period of \(\log_p w\) is \(R\), and the constant
   term \(-1\) in (5.7) is the unique phase-independent constant.

**Proof.** Item 1 is immediate from (5.7). Item 2 is the argument displayed. Item 3
follows from 1–2. ∎

**Remark 5.4 (contrast with the Archimedean torus).** On the flat two-torus,
the archived computation gives
\[
\zeta_{e^{cA_g}}^{\mathrm{torus}}(w)
 =\frac{A}{4\pi c\,w}
 \left(1+\sum_{(r,s)\ne(0,0)}
   e^{-\frac{A}{4ycw}|r-s\tau|^2}\right)-1
 =\frac{A}{4\pi c\,w}-1+O\!\left(e^{-\delta_\tau/(cw)}\right).
\]
There the coefficient \(A/(4\pi c)\) of \(1/w\) is constant, the remainder is
exponentially small, and a genuine Hadamard finite part \(-1\) exists. On the p-adic
Tate curve the geometric spectrum produces a nonconstant periodic coefficient
\(R Q(\log_p(c(p-1)w))\): the singularity is a logarithmic/periodic accumulation
rather than a simple pole, and no finite part exists. The universal constant term
\(-1\) agrees in both cases.

### 5.3 Opposite sign and trace-log prescription

**Proposition 5.5 (\(c<0\)).** Let \(c<0\) and \(a=-c>0\). Then
\[
\zeta_{c}(w):=\sum_{\lambda>0}e^{-wc\lambda}=\sum_{\lambda>0}e^{a w\lambda}
\tag{5.8}
\]
converges absolutely for \(\operatorname{Re}w<0\) and diverges for
\(\operatorname{Re}w>0\) (the terms do not tend to \(0\)); at \(\operatorname{Re}w=0\)
the series is \(\sum_{\lambda>0}1\), divergent. In the left half-plane it equals
\(\zeta_{a}(-w)\), where \(\zeta_a\) is the positive-parameter zeta of (5.1);
therefore it inherits the log-periodic singularity at \(w=0\) from the left:
\[
\zeta_c(w)
 =-\frac{m(p-1)}{p\,a\,L\,w}
   Q\!\left(\log_p(a(p-1)|w|)\right)-1+O(|w|),
 \qquad w\to0^-.
\tag{5.9}
\]
In particular no standard right-half-plane zeta determinant exists.

**Proof.** For \(\operatorname{Re}w<0\), put \(s=-w\) with \(\operatorname{Re}s>0\), then
\(\zeta_c(w)=\sum e^{-a s\lambda}=\zeta_a(s)\), and (5.7) applies. For
\(\operatorname{Re}w>0\), \(e^{a\lambda\operatorname{Re}w}\to+\infty\), so the
summands do not tend to \(0\). ∎

**Proposition 5.6 (trace-log regularization).** Suppose one bypasses the
nonexistence of \(\zeta_c'(0)\) by the zeta-regularized trace-log prescription
\(\log\det_{\mathrm{TL}}K:=\operatorname{Tr}_{\zeta}(\log K)\) used in the
Archimedean archive. Since the zeta function \(\zeta_D(s)\) is regular at \(s=0\)
and \(\operatorname{Tr}_{\zeta}(D)=\zeta_D(-1)\), one obtains
\[
\log\det\nolimits_{\mathrm{TL}}(e^{cD})
 =c\,\operatorname{Tr}_{\zeta}(D)
 =c\,\zeta_D(-1)
 =-\frac{2c\,m(p-1)^2}{(p+1)(p^m-1)}\ne0,
\tag{5.10}
\]
and, using \(\log(D e^{cD})=\log D+cD\),
\[
\log\det\nolimits_{\mathrm{TL}}(D e^{cD})
 =\log\det\nolimits_\zeta D+c\,\zeta_D(-1).
\tag{5.11}
\]
Thus the entire-kinetic parameter does not disappear on the p-adic worldsheet,
unlike the Archimedean torus where \(\zeta_{A_g}(-k)=0\) for all \(k\ge1\).

**Proof.** By definition of the regularized trace, \(\operatorname{Tr}_{\zeta}(D)\)
is the analytic continuation of \(\sum\lambda^{-s}=\zeta_D(s)\) at \(s=-1\). Then
(5.10)–(5.11) follow from (3.8) and (3.7). ∎

---

## 6. Scope, hypotheses, and open edges

* The p-adic operator \(D\) is the boundary dual worldsheet operator of the one-loop
  p-adic string action as defined in [HJ]; the spectrum and zeta analysis above are
  self-contained. The statements concern the one-loop free Gaussian scalar on this
  spectral triple and its spectral fractional/entire deformations \(D^a\) and
  \(e^{cD}\). They do not claim a physical p-adic string theory and do not assert any
  literature priority.
* The results are not a no-go for interacting p-adic/entire-kinetic scalars on
  finite graphs or trees; only the free spectral triple is analyzed. This matches the
  stated negative scope of the archived Archimedean report.
* The angular eigenvalues are real and positive for \(\omega\ne1\); for \(m=1\)
  there are no angular modes and the formulas reduce to the radial-only case (checked
  in `verify.py`).
* The failure of a Hadamard finite part is due to the discrete geometric spectrum
  \(\lambda_n=(p-1)p^{n-1}\); it is not caused by the angular modes, which contribute
  analytically.
* No numerical verification replaces a proof; `verify.py` only checks the algebraic
  identities, character integrals, zeta asymptotics and finite-precision constants
  deterministically.

---

## References / sources

See `sources.md` for exact statements and provenance. Key inputs:

* [HJ] A. Huang, C. Jepsen, *One-loop \(p\)-adic string theory and the Néron local
  height function*, arXiv:2604.00970v1 (2026), eqs. (1.3)–(1.6), (4.1)–(4.7),
  (5.6). The operator \(D\) and the p-adic one-loop worldsheet geometry are imported;
  the character-spectrum computations, the full zeta values and all entire-kinetic
  asymptotics are rederived/proved here.
* [ARCH] `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m6/report.md`:
  archived Archimedean flat-torus comparison (entire zeta pole, trivial negative
  zeta values, trace-log collapse, Källén–Lehmann obstruction). Used only for
  comparison; not a logical input to the new identities.
* Classical: \(p\)-adic Haar measure and character orthogonality; geometric sums;
  Gamma function and Mellin transform; Stirling bound.
