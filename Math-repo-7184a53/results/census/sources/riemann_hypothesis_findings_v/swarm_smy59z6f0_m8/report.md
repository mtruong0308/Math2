# Sharp Binet–digamma endpoint constants and complete monotonicity of the Binet remainder

**Status.** This is an unconditional theorem in classical special-function analysis (digamma and Gamma functions). It neither assumes nor proves any statement about the zeros of the Riemann zeta function or the Riemann Hypothesis. No literature-priority claim is made.

---

## 0. The open edge being settled

The accepted report `results/riemann_hypothesis_findings_ii/swarm_smy55x32g_m2/report.md`, Lemma 2.1, proves the Binet bound
\[
 \left|
   \operatorname{Re}\psi\!\Bigl(\frac14+iy\Bigr)
   -\frac12\log\!\Bigl(\frac1{16}+y^2\Bigr)
 \right|
 \le \frac{2}{3|y|}\qquad(|y|\ge 1),
 \tag{0.1}
\]
with \(\psi=\Gamma'/\Gamma\), and derives from it
\[
 \frac12 L(t)\le \phi(t)\le 2L(t)\qquad(|t|\ge8),
 \qquad
 L(t):=\log(e+|t|),\quad
 \phi(t):=\operatorname{Re}\psi\!\Bigl(\frac14+\frac{it}{2}\Bigr).
 \tag{0.2}
\]
The proof of (0.1) in the archive is a crude triangle-inequality estimate; it neither displays the exact order of the left side nor claims the constant \(2/3\) or the threshold \(8\) sharp. The follow-up report `results/riemann_hypothesis_findings_iv/swarm_smy594pev_m6/report.md` quotes (0.2) as input (I1) for \(|t|\ge8\), and `results/riemann_hypothesis_findings_ii/swarm_smy578f5e_m4/report.md` records its explicit constants as deliberately crude (Section 9, "Constants are not optimized"). This report settles the sharp endpoint left open by (0.1)–(0.2):

* the exact order is \(|y|^{-2}\), not \(|y|^{-1}\);
* the sharp asymptotic constant is \(1/24\);
* an explicit global bound \(|\,\cdot\,|\le 1/(12y^2)\) holds for \(|y|\ge1\), together with a strict sign;
* the threshold in (0.2) drops from \(8\) to \(6\) with an elementary proof;
* the Binet remainder of \(\log\Gamma\) itself is shown to be completely monotone with an explicit strictly positive Laplace density, giving exact fractional-integral positivity.

---

## 1. Definitions, classical input, and the Binet identity

Let \(b:=\frac14\), \(z:=b+iy\) with \(y\in\mathbb R\), and define the real Binet remainder
\[
 R(y):=\operatorname{Re}\psi(b+iy)-\log|b+iy|
       =\operatorname{Re}\bigl(\psi(z)-\log z\bigr).
 \tag{1.1}
\]
For \(x>0\) put
\[
 \mu(x):=\log\Gamma(x)-\Bigl(x-\frac12\Bigr)\log x+x-\frac12\log(2\pi).
 \tag{1.2}
\]

We use the classical Binet second formula (valid for \(\operatorname{Re}z>0\))
\[
 \log\Gamma(z)=\Bigl(z-\frac12\Bigr)\log z-z+\frac12\log(2\pi)
 +2\int_0^\infty \frac{\arctan(t/z)}{e^{2\pi t}-1}\,dt.
 \tag{1.3}
\]
Differentiating (1.3) with respect to \(z\) gives the classical Binet formula for the digamma function,
\[
 \psi(z)=\log z-\frac1{2z}
 -2\int_0^\infty\frac{t}{(t^2+z^2)(e^{2\pi t}-1)}\,dt
 \qquad(\operatorname{Re}z>0).
 \tag{1.4}
\]
Taking real parts in (1.4) yields, for every \(y\in\mathbb R\),
\[
 R(y)=-\operatorname{Re}\frac1{2z}
 -2\int_0^\infty
   \frac{t\,\operatorname{Re}\bigl((t^2+z^2)^{-1}\bigr)}
        {e^{2\pi t}-1}\,dt.
 \tag{1.5}
\]
All integrals in (1.3)–(1.5) converge absolutely for \(x=\operatorname{Re}z>0\); this follows, for instance, from \(|\arctan(t/z)|\le \pi/2\), \(|t^2+z^2|\ge |\operatorname{Im}z|^2/2\) at \(b=\frac14\), and \(e^{-2\pi t}\) decay.

Also define
\[
 A_k:=\int_0^\infty\frac{t^{2k+1}}{e^{2\pi t}-1}\,dt
     =\frac{(2k+1)!\,\zeta(2k+2)}{(2\pi)^{2k+2}}
 \qquad(k\ge0).
 \tag{1.6}
\]
The values used below are
\[
 A_0=\frac1{24},\qquad A_1=\frac1{240},\qquad A_2=\frac1{504},\qquad
 A_3=\frac1{480}.
 \tag{1.7}
\]

---

## 2. Main theorem

**Theorem 2.1 (sharp endpoint at \(\operatorname{Re}z=\frac14\)).**

**(a) Exact all-order expansion.** For every integer \(N\ge0\) and every \(y\in\mathbb R\setminus\{0\}\),
\[
 \boxed{\;
 R(y)=-\operatorname{Re}\frac1{2z}
 -2\sum_{k=0}^{N}(-1)^k A_k\,\operatorname{Re}\bigl(z^{-2k-2}\bigr)
 +E_N(y),\qquad
 |E_N(y)|\le \frac{4A_{N+1}}{|y|^{\,2N+3}} .
 \;}
 \tag{2.1}
\]
In particular, for \(N=1\),
\[
 R(y)=-\frac{1}{8|z|^2}
       -\frac1{12}\operatorname{Re}\bigl(z^{-2}\bigr)
       +\frac1{120}\operatorname{Re}\bigl(z^{-4}\bigr)
       +E_1(y),
 \qquad |E_1(y)|\le\frac{1}{126|y|^5}.
 \tag{2.2}
\]

**(b) Exact order, sign, global bound, and sharp constant.** For every real \(y\) with \(|y|\ge1\),
\[
 \boxed{\;
 R(y)<0,\qquad |R(y)|\le \frac{1}{12\,y^2}.
 \;}
 \tag{2.3}
\]
Moreover, as \(|y|\to\infty\),
\[
 \boxed{\;
 R(y)=-\frac{1}{24y^2}+\frac{1}{1920y^4}
      -\frac{13}{129024y^6}+O(y^{-8}),
 \;}
 \tag{2.4}
\]
and the constant \(1/24\) is sharp: if \(C\) is a real number such that
\(|R(y)|\le C y^{-2}\) for all sufficiently large \(|y|\), then \(C\ge 1/24\).
The archived estimate (0.1) is therefore improved from order \(|y|^{-1}\) with constant \(2/3\) to order \(|y|^{-2}\) with explicit constant \(1/12\) and sharp leading constant \(1/24\).

**(c) Complete monotonicity of the Binet remainder.** For \(x>0\),
\[
 \mu(x)=\int_0^\infty e^{-xs}\,G(s)\,ds,
 \qquad
 G(s):=\frac{1}{2s}\coth\!\Bigl(\frac s2\Bigr)-\frac1{s^2}>0\quad(s>0).
 \tag{2.5}
\]
Consequently \(\mu\) is completely monotone on \((0,\infty)\):
\[
 (-1)^n\mu^{(n)}(x)=\int_0^\infty s^n e^{-xs}G(s)\,ds>0
 \qquad(x>0,\ n\ge0),
 \tag{2.6}
\]
and \(\lim_{x\to\infty}x\mu(x)=1/12\). Every Riemann–Liouville fractional integral
\[
 (I_{0+}^{\alpha}\mu)(x)
 :=\frac1{\Gamma(\alpha)}\int_0^x (x-t)^{\alpha-1}\mu(t)\,dt
 \qquad(\alpha>0,\ x>0)
 \tag{2.7}
\]
is strictly positive.

**(d) Sharpened archived comparison.** With \(\phi(t)=\operatorname{Re}\psi(\frac14+\frac{it}{2})\) and \(L(t)=\log(e+|t|)\), one has
\[
 \boxed{\quad
 \frac12L(t)\le \phi(t)\le 2L(t)\qquad\text{for every }|t|\ge 6 ,
 \quad}
 \tag{2.8}
\]
improving the archived range \(|t|\ge8\) of (0.2). More precisely, for \(|t|\ge6\),
\[
 \log\frac{|t|}{2}-\frac{1}{3t^2}
 \le \phi(t)\le
 \log\frac{|t|}{2}+\frac{1}{8t^2}+\frac{1}{3t^2}
 \tag{2.9}
\]
(and \(\log\frac{|t|}{2}+\frac1{3t^2}\le\log(e+|t|)+\frac1{3t^2}\)). A numerical remark in Section 5 locates the actual crossing near \(t=5.8674\), which is not needed for (2.8).

---

## 3. Proofs

### 3.1 Proof of Theorem 2.1(a)

The identity (1.5) is exact. For \(k\ge0\),
\[
 A_k=\int_0^\infty \frac{t^{2k+1}}{e^{2\pi t}-1}\,dt
 =\frac{\Gamma(2k+2)\zeta(2k+2)}{(2\pi)^{2k+2}},
\]
by the standard Mellin integral \(\int_0^\infty u^{s-1}(e^u-1)^{-1}du=\Gamma(s)\zeta(s)\) and the substitution \(u=2\pi t\); this gives (1.6) and the rational values (1.7) since \(\zeta(2)=\pi^2/6\), \(\zeta(4)=\pi^4/90\), \(\zeta(6)=\pi^6/945\), \(\zeta(8)=\pi^8/9450\).

For real \(t\) and \(z=b+iy\) with \(b=\frac14\), the elementary geometric identity
\[
 \frac{1}{z^2+t^2}
 =\sum_{k=0}^{N}\frac{(-1)^k t^{2k}}{z^{2k+2}}
  +\frac{(-1)^{N+1}t^{2N+2}}{z^{2N+2}(z^2+t^2)}
 \tag{3.1}
\]
holds for every \(t\ge0\), \(z\ne0\), with no restriction on \(t/|z|\). Multiply (3.1) by
\(t/(e^{2\pi t}-1)\), integrate over \(t\in[0,\infty)\), take real parts, and insert the result in (1.5). The first sum gives exactly the finite sum in (2.1), because \(\int_0^\infty t^{2k+1}(e^{2\pi t}-1)^{-1}dt=A_k\).

For the remainder, use
\[
 |z^2+t^2|^2=(t^2+b^2-y^2)^2+4b^2y^2\ge4b^2y^2=\frac{y^2}{4},
 \qquad |z|\ge |y|,
 \tag{3.2}
\]
where \(b=1/4\). Consequently
\[
 |E_N(y)|
 \le 2\,|z|^{-2N-2}\int_0^\infty
 \frac{t^{2N+3}}{e^{2\pi t}-1}\,
 \frac{dt}{|z^2+t^2|}
 \le 2\,|y|^{-2N-2}\cdot\frac{2}{|y|}\,A_{N+1}
 =\frac{4A_{N+1}}{|y|^{2N+3}} .
\]
This proves (2.1) and (2.2); the numerical values in (2.2) follow from \(A_0=1/24\), \(A_1=1/240\), \(A_2=1/504\), because
\(-2A_0=-1/12\), \(2A_1=1/120\), and \(4A_2=4/504=1/126\).

### 3.2 Proof of Theorem 2.1(b)

For \(|y|\ge1\), combine the first two terms of (2.2). Since
\(\operatorname{Re}(1/z)=b/|z|^2=1/(8|z|^2)\) and
\(\operatorname{Re}(z^{-2})=(b^2-y^2)/|z|^4\), we obtain
\[
 -\operatorname{Re}\frac1{2z}
 -\frac1{12}\operatorname{Re}(z^{-2})
 =-\frac{b}{2|z|^2}-\frac{b^2-y^2}{12|z|^4}
 =-\frac{y^2+5/16}{24|z|^4}.
 \tag{3.3}
\]
Thus
\[
 R(y)=-\frac{y^2+5/16}{24|z|^4}
      +\frac1{120}\operatorname{Re}(z^{-4})+E_1(y).
 \tag{3.4}
\]
The explicit term in (3.4) is non-positive, while
\[
 \left|\frac1{120}\operatorname{Re}(z^{-4})\right|
 \le \frac{1}{120|z|^4}\le \frac{1}{120y^4}
 \le\frac{1}{120y^2},
 \qquad
 |E_1(y)|\le\frac{1}{126|y|^5}\le\frac{1}{126y^2}.
 \tag{3.5}
\]
For the negative leading term, \(|z|^2=y^2+1/16\le(17/16)y^2\) for \(|y|\ge1\), hence
\[
 \frac{y^2+5/16}{24|z|^4}\ge \frac{y^2}{24(17/16)^2y^4}
 =\frac{32}{867\,y^2}.
 \tag{3.6}
\]
Since
\[
 \frac{1}{120}+\frac{1}{126}=\frac{41}{2520}<\frac{32}{867}
 \tag{3.7}
\]
(\(41\cdot867=35547<80640=32\cdot2520\)), (3.4)–(3.6) imply \(R(y)<0\) for \(|y|\ge1\).

For the absolute bound, \((y^2+5/16)/|z|^4\le (y^2+5/16)/y^4\), so
\[
 |R(y)|\le
 \left(\frac1{24}+\frac{5}{384}\right)\frac1{y^2}
 +\frac{1}{120y^2}+\frac{1}{126y^2}
 =\left(\frac{7}{128}+\frac1{120}+\frac1{126}\right)\frac1{y^2}
 =\frac{2861}{40320}\frac1{y^2}
 <\frac1{12y^2},
 \tag{3.8}
\]
because \(2861/40320<3360/40320=1/12\). This proves (2.3).

For (2.4), take \(N=3\) in (2.1), so that
\[
 R(y)=-\operatorname{Re}\frac1{2z}
 -2A_0\operatorname{Re}(z^{-2})+2A_1\operatorname{Re}(z^{-4})
 -2A_2\operatorname{Re}(z^{-6})+2A_3\operatorname{Re}(z^{-8})
 +E_3(y),
\]
with \(|E_3(y)|\le4A_4|y|^{-9}=O(|y|^{-9})\). Expanding
\(z^{-m}=y^{-m}(i+b/y)^{-m}\) at \(b=1/4\) (or simply differentiating the elementary rational expression) gives
\[
 R(y)=-\frac{1}{24y^2}+\frac{1}{1920y^4}
 -\frac{13}{129024y^6}-\frac{7}{491520y^8}
 +O(y^{-10}), \tag{3.9}
\]
and (2.4) follows a fortiori. The leading identity
\(\lim_{|y|\to\infty}y^2R(y)=-1/24\) implies that no constant \(C<1/24\)
can satisfy \(|R(y)|\le C y^{-2}\) eventually. This proves the sharpness assertion.

### 3.3 Proof of Theorem 2.1(c)

Write \(\mu\) as in (1.2). From (1.3),
\[
 \mu(x)=2\int_0^\infty\frac{\arctan(t/x)}{e^{2\pi t}-1}\,dt
 \qquad(x>0).
 \tag{3.10}
\]
Use the standard integral representation
\[
 \arctan(t/x)=\int_0^\infty e^{-xs}\,\frac{\sin(ts)}{s}\,ds
 \qquad(x>0,\ t\ge0).
 \tag{3.11}
\]
Indeed, differentiating the right side of (3.11) with respect to \(t\) gives
\(\int_0^\infty e^{-xs}\cos(ts)ds=x/(x^2+t^2)\), and both sides vanish at \(t=0\).
Insert (3.11) into (3.10) and apply Fubini/Tonelli (the double integral is absolutely convergent since \(|\sin(ts)|\le ts\) and \((e^{2\pi t}-1)^{-1}\) is integrable against \(t\) near \(0\) and decays exponentially at infinity):
\[
 \mu(x)=\int_0^\infty e^{-xs}\,G(s)\,ds,
 \qquad
 G(s):=2\int_0^\infty\frac{\sin(ts)}{s(e^{2\pi t}-1)}\,dt .
 \tag{3.12}
\]
Now use \( (e^{2\pi t}-1)^{-1}=\sum_{n=1}^\infty e^{-2\pi nt} \), justified by absolute convergence, and the elementary integral \(\int_0^\infty e^{-2\pi nt}\sin(ts)dt=s/((2\pi n)^2+s^2)\). With the classical partial fraction identity
\[
 \sum_{n=1}^\infty\frac{s}{(2\pi n)^2+s^2}
 =\frac14\coth\!\Bigl(\frac s2\Bigr)-\frac1{2s}
 \qquad(s>0)
 \tag{3.13}
\]
(obtained from the standard product formula for \(\sinh\) or from the residue expansion of \(\coth\)), we get
\[
 G(s)=\frac2s\Bigl[\frac14\coth\!\Bigl(\frac s2\Bigr)-\frac1{2s}\Bigr]
 =\frac{1}{2s}\coth\!\Bigl(\frac s2\Bigr)-\frac1{s^2}.
 \tag{3.14}
\]
Since \(u\mapsto u\cosh u-\sinh u\) has derivative \(u\sinh u>0\) and vanishes at \(u=0\), we have \(\coth u>1/u\) for \(u>0\); with \(u=s/2\) this gives
\(\coth(s/2)>2/s\), hence \(G(s)>0\).

Differentiating (2.5) under the integral sign is justified because near \(s=0\), \(G(s)\) is bounded (indeed \(G(s)=1/12+O(s^2)\)), and as \(s\to\infty\), \(\coth(s/2)=1+O(e^{-s})\) gives \(G(s)\sim1/(2s)\); hence \(s^n e^{-xs}G(s)\) is integrable on \((0,\infty)\) for every \(n\ge0\), \(x>0\). Thus (2.6) holds. Also \(G(0^+)=1/12\) by the elementary expansion
\[
 \coth\frac s2=\frac2s+\frac{s}{6}-\frac{s^3}{360}+O(s^5),
\]
and a standard Abelian/dominated-convergence argument for Laplace transforms gives
\(\lim_{x\to\infty}x\mu(x)=G(0^+)=1/12\). Finally,
\[
 (I_{0+}^\alpha\mu)(x)
 =\frac1{\Gamma(\alpha)}\int_0^x (x-t)^{\alpha-1}
   \Bigl(\int_0^\infty e^{-ts}G(s)\,ds\Bigr)\,dt
 =\int_0^\infty G(s)\,
   \Bigl[\frac1{\Gamma(\alpha)}
     \int_0^x (x-t)^{\alpha-1}e^{-ts}\,dt\Bigr]\,ds>0
 \tag{3.15}
\]
because every bracket is strictly positive for \(x>0\), \(s\ge0\), \(\alpha>0\). This proves (2.7).

### 3.4 Proof of Theorem 2.1(d)

Let \(|t|\ge6\). Then \(|y|=|t|/2\ge3\ge1\), so (2.3) applies:
\[
 |R(t/2)|\le \frac{1}{12(t/2)^2}=\frac{1}{3t^2}.
 \tag{3.16}
\]
By definition (1.1),
\[
 \phi(t)=\operatorname{Re}\psi\Bigl(\frac14+\frac{it}{2}\Bigr)
       =\frac12\log\Bigl(\frac1{16}+\frac{t^2}{4}\Bigr)+R(t/2).
 \tag{3.17}
\]
Since \(\sqrt{1/16+t^2/4}\ge |t|/2\) and \(\sqrt{1/16+t^2/4}\le e+|t|\),
\[
 \log\frac{|t|}{2}-\frac1{3t^2}\le \phi(t)
 \le \log(e+|t|)+\frac1{3t^2}.
 \tag{3.18}
\]
To prove the lower comparison with \(\frac12L(t)=\frac12\log(e+|t|)\), define for \(t\ge6\)
\[
 h(t):=\log\frac t2-\frac1{3t^2}-\frac12\log(e+t).
 \tag{3.19}
\]
Then
\[
 h'(t)=\frac1t+\frac{2}{3t^3}-\frac1{2(e+t)}
 >\frac1t-\frac1{2(e+t)}
 =\frac{2(e+t)-t}{2t(e+t)}>0,
 \tag{3.20}
\]
so \(h\) is strictly increasing on \([6,\infty)\). At \(t=6\),
\[
 h(6)=\frac12\log\frac{9}{e+6}-\frac1{108}.
 \tag{3.21}
\]
Using \(e<2.72=68/25\), we have \(e+6<218/25\), hence
\[
 \frac{9}{e+6}>\frac{225}{218}>\frac{54}{53}.
\]
On the other hand, for \(0<x<1\), \(e^x<1/(1-x)\), and with \(x=1/54\) this gives \(e^{1/54}<54/53\). Therefore
\(\frac12\log\frac{9}{e+6}>\frac12\cdot\frac1{54}=\frac1{108}\), so \(h(6)>0\), and hence \(h(t)>0\) for all \(t\ge6\). This gives \(\phi(t)\ge\frac12L(t)\) for \(t\ge6\).

For the upper comparison, (3.18) gives \(\phi(t)\le L(t)+1/(3t^2)\). For \(t\ge6\), \(L(t)\ge\log(e+6)>1\) and \(1/(3t^2)\le1/108<L(t)\), so \(\phi(t)\le2L(t)\). This proves (2.8). The slightly more precise upper bound in (2.9) follows from \(\log\sqrt{1/16+t^2/4}=\log(t/2)+\frac12\log(1+1/(4t^2))\le \log(t/2)+1/(8t^2)\).

---

## 4. Relation to archived work, scope, and limitations

**Archived inputs.** Only the definitions of \(\phi,L\) and the non-sharp estimates (0.1)–(0.2) of `results/riemann_hypothesis_findings_ii/swarm_smy55x32g_m2/report.md` Lemma 2.1 are used as contextual inputs; they are quoted, not re-proved as new. The follow-up `results/riemann_hypothesis_findings_iv/swarm_smy594pev_m6/report.md`, input (I1), uses (0.2) for \(|t|\ge8\); our (2.8) improves that admissible range to \(|t|\ge6\). No other archived result is invoked.

**Classical external inputs.** The Binet formulas (1.3)–(1.4); the standard Mellin integral for \(\zeta\); the partial-fraction identity (3.13); the elementary estimate \(e<11/4\) and \(e^x<1/(1-x)\). These are classical and are isolated here; no literature-priority claim is made.

**New content.** The exact geometric-series expansion (2.1) with explicit remainder; the sign, order \(|y|^{-2}\), global constant \(1/12\), and sharp leading constant \(1/24\) in (2.3)–(2.4); the strictly positive Laplace density \(G\) and complete monotonicity of the Binet remainder (2.5)–(2.7); and the improved threshold \(|t|\ge6\) in (2.8).

**What is not claimed.**

* Nothing here concerns the zeros of \(\zeta\), the Riemann Hypothesis, or the constants \(C_{\mathrm{pt}},C_{\mathrm{arch}},K\) of the explicit-formula or arithmetic-mean reports; those are untouched.
* The global constant \(1/12\) in (2.3) is explicit but not claimed optimal. The sharp asymptotic constant is \(1/24\); the actual supremum of \(y^2|R(y)|\) on \(|y|\ge1\) is numerically near \(y=1\), where \(|R(1)|\approx0.0471395>1/24\approx0.0416667\). We do not claim to determine that supremum exactly.
* The threshold \(6\) in (2.8) is elementary and explicit but is not claimed to be the exact threshold. Numerically the crossing of \(\phi(t)=\frac12L(t)\) occurs at \(t\approx5.8674011\), below \(6\); a proof of the exact crossing is not needed for (2.8) and is not claimed.
* Complete monotonicity is proved for the Binet remainder \(\mu(x)\); we make no claim about complete monotonicity of \(R(y)\) in \(y\), nor a fractional-derivative preservation theorem beyond the fractional-integral positivity (2.7).
* No proof of RH is claimed or implied.

---

## 5. Deterministic verification

`verify.py` (deterministic, sympy/mpmath, no randomness; output saved in `verify_output.txt`) checks:

1. the rational values \(A_0=1/24,A_1=1/240,A_2=1/504,A_3=1/480,A_4=1/264\) symbolically;
2. the exact Binet identity (1.5) against `mp.digamma` at several real \(y\);
3. the first expansion coefficients \(-1/24,1/1920,-13/129024\) symbolically and against high-precision values;
4. the sign and bound \(R(y)<0\), \(|R(y)|\le1/(12y^2)\) for a deterministic grid \(y\ge1\), and the remainder bound \(|E_1(y)|\le1/(126y^5)\);
5. the Laplace identity (2.5) against `mp.loggamma` at sample \(x\), positivity of \(G(s)\), and the derivative signs of complete monotonicity at sample points;
6. the exact inequalities \(h'(t)>0\) and \(h(6)>0\) symbolically/numerically, and the comparison (2.8) on a grid \(|t|\ge6\);
7. the numerical location of the crossing \(\phi(t)=\frac12L(t)\) near \(5.8674\) as corroboration only.

All numerical checks are corroborative; every assertion of Theorem 2.1 is proved analytically in Section 3.
