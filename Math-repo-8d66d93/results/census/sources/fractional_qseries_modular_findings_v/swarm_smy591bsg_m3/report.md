# Theta moments with rational characteristics: an explicit modular system and the non-even obstruction

**Member:** `m3` (swarm `smy591bsg`, direction `d5`).
**Topic:** the non-even / characteristic case of the fractional theta moments
\(\mathcal F_s(\tau)=\sum_{m\in\mathbb Z\setminus\{0\}}|m|^s e^{\pi i\tau m^2}\)
left open after the archived even-moment completion of swarm `smy57ytle`, m3.
All statements below are unconditional. No literature-priority claim is made.

---

## 0. Results

Let
\[
  \theta[\alpha;\beta](\tau):=\sum_{n\in\mathbb Z}
    e^{\pi i\tau(n+\alpha)^2+2\pi i(n+\alpha)\beta}
    \qquad(\alpha,\beta\in\mathbb R,\ \tau\in\mathbb H),
\tag{0.1}
\]
and for \(m\in\mathbb Z_{\ge 0}\) define the shifted theta moment
\[
  M_m(\alpha,\beta;\tau):=\sum_{n\in\mathbb Z}(n+\alpha)^m
    e^{\pi i\tau(n+\alpha)^2+2\pi i(n+\alpha)\beta}
  =(2\pi i)^{-m}\partial_\beta^m\theta[\alpha;\beta](\tau).
\tag{0.2}
\]
For real \(s>0\) put, as in volume I, member m7,
\[
  \mathcal F_s(\tau):=\sum_{m\in\mathbb Z\setminus\{0\}}|m|^s e^{\pi i\tau m^2}
  =2\sum_{m\ge1}m^s e^{\pi i\tau m^2}
  =M_s(0,0;\tau)\quad(s\in 2\mathbb Z_{>0}).
\tag{0.3}
\]
Finally let \(\mathcal T\) be the complex linear span of all derivatives
\[
  \mathcal T:=\operatorname{span}_{\mathbb C}\Bigl\{
    \partial_\tau^a\partial_\beta^b\theta[\alpha;\beta](\tau):
    \alpha,\beta\in\mathbb Q,\ a,b\in\mathbb Z_{\ge0}\Bigr\}.
\tag{0.4}
\]

We prove four results.

### Theorem A (explicit finite-dimensional characteristic system)

For every \(m\in\mathbb Z_{\ge0}\), every \(\alpha,\beta\in\mathbb R\) and every \(\tau\in\mathbb H\),
\[
  \boxed{\ 
  M_m(\alpha,\beta;\tau+1)
    =e^{-\pi i\alpha(\alpha-1)}
     M_m\!\left(\alpha,\beta+\alpha-\tfrac12;\tau\right),
  \ }
\tag{A1}
\]
\[
  \boxed{\ 
  M_m\!\left(\alpha,\beta;-\frac1\tau\right)
    =(-i\tau)^{1/2}e^{2\pi i\alpha\beta}
     \sum_{r=0}^{\lfloor m/2\rfloor}
     \frac{m!}{(m-2r)!\,r!}
     \left(\frac{-i}{4\pi}\right)^r
     \tau^{\,m-r}\,
     M_{m-2r}(\beta,-\alpha;\tau),
  \ }
\tag{A2}
\]
with the principal branch of \((-i\tau)^{1/2}\). Moreover
\[
  \partial_\tau\theta[\alpha;\beta](\tau)
    =\frac{1}{4\pi i}\,\partial_\beta^2\theta[\alpha;\beta](\tau),
  \qquad\text{hence}\qquad
  \partial_\tau M_m(\alpha,\beta;\tau)=\pi i\,M_{m+2}(\alpha,\beta;\tau).
\tag{A3}
\]
Consequently, for every even \(M\ge2\) and \(B\ge0\), the finite-dimensional space
\[
  W_{M,B}:=\operatorname{span}_{\mathbb C}\Bigl\{
    M_m(\alpha,\beta;\tau):\ (m,\alpha,\beta)\in
    \{0,\dots,B\}\times \operatorname{frac}(M^{-1}\mathbb Z)^2\Bigr\}
\tag{A4}
\]
is stable under the \(S\)- and \(T\)-actions (A1)-(A2) after reducing characteristics modulo \(1\) with the already stated phases; these two generators give explicit finite matrices for every \(\gamma\in SL_2(\mathbb Z)\). In particular, every integer-order moment with rational characteristics, including every odd order, is a component of a finite-dimensional holomorphic theta-characteristic system of weight filtration \(m+\tfrac12\).

### Theorem B (the non-even obstruction inside \(\mathcal T\))

By (A3), \(\mathcal T\) equals the finite-linear span of the moments \(M_m(\alpha,\beta)\) with \(\alpha,\beta\in\mathbb Q\) and \(m\ge0\). For real \(s>0\),
\[
  \boxed{\ \mathcal F_s\in\mathcal T\quad\Longleftrightarrow\quad s\in 2\mathbb Z_{>0}.\ }
\tag{B1}
\]
For \(s=2j\) (\(j\ge1\)) this is the explicit identity
\(\mathcal F_{2j}=M_{2j}(0,0)\). For every real \(s>0\) that is not a positive even integer — in particular for every odd integer \(s=2j+1\), \(j\ge0\), and for every non-even real \(s>0\) — no finite \(\mathbb C\)-linear combination of derivatives
\(\partial_\tau^a\partial_\beta^b\theta[\alpha;\beta]\) at rational characteristics can equal \(\mathcal F_s\).

The quantitative reason is the cusp expansion (Lemma 3 below): every element of \(\mathcal T\) has an algebraic asymptotic expansion at \(\tau=it\to i0^+\) containing only powers \(t^{-1/2},t^{-3/2},t^{-5/2},\ldots\), while
\[
  \mathcal F_s(it)=A_s\,t^{-(s+1)/2}
    +2\sum_{j=0}^{N}\frac{(-1)^j\pi^j}{j!}\,
      \zeta(-s-2j)\,t^j+O_{s,N}(t^{N+1}),
  \qquad
  A_s=\pi^{-(s+1)/2}\Gamma\!\left(\frac{s+1}{2}\right)>0.
\tag{B2}
\]
For \(s\notin 2\mathbb Z_{>0}\) the singular exponent \(-(s+1)/2\) is not among the exponents in \(\mathcal T\).

### Theorem C (obstruction to finite almost-holomorphic characteristic completions)

Let \(s>0\) be real, \(R\ge0\), \(G_1,\dots,G_R\in\mathcal T\), and put
\[
  P(\tau):=\mathcal F_s(\tau)+\sum_{r=1}^{R}(\operatorname{Im}\tau)^{-r}G_r(\tau).
\tag{C1}
\]
Suppose that for some \(k\in\mathbb C\) and some one-dimensional multiplier \(\chi\in\mathbb C^\times\),
\[
  P(-1/\tau)=\chi\,(-i\tau)^kP(\tau)\qquad(\tau\in\mathbb H).
\tag{C2}
\]
Then necessarily \(s\in 2\mathbb Z_{>0}\). Equivalently, for every non-even \(s>0\) (and for all odd integers), \(\mathcal F_s\) admits no completion of the form (C1) with a scalar weight-\(k\) transformation law under inversion.

For positive even \(s=2j\) such completions do exist: the archived report `smy57ytle` m3 constructs them from iterated Maass raising of \(\theta=\theta[0;0]\), i.e. with \(G_r\) in the differential module generated by \(\theta\). Thus \(2\mathbb Z_{>0}\) is exactly the even-moment locus inside the class (C1).

### Corollary (twisted odd moments do live in the characteristic system)

Let \(\chi\) be a Dirichlet character modulo \(M\), extended by \(\chi(0)=0\), with Fourier expansion
\(\chi(n)=\sum_{a=0}^{M-1}\widehat\chi(a)e^{2\pi ian/M}\). For every \(m\ge0\),
\[
  \sum_{n\in\mathbb Z}\chi(n)n^m e^{\pi i\tau n^2}
    =\sum_{a=0}^{M-1}\widehat\chi(a)\,M_m\!\left(0,\frac aM;\tau\right)
    \in W_{2M,m}.
\tag{D1}
\]
For an odd character \(\chi\) and odd \(m\), the left side is
\(2\sum_{n\ge1}\chi(n)n^m e^{\pi i\tau n^2}\neq0\) in general (e.g.
\(\chi=\chi_4\), \(m=1\):
\(\sum_{n\in\mathbb Z}\chi_4(n)n\,e^{\pi i\tau n^2}
=-\frac i2M_1(0,\tfrac14)+\frac i2M_1(0,\tfrac34)\)).
Thus odd integer moments are not excluded from characteristic systems as long as a nontrivial rational characteristic or a nontrivial Dirichlet twist is present; only the unshifted absolute-value moment of Theorem B is obstructed.

---

## 1. Conventions and elementary identities

All theta series (0.1) converge absolutely on \(\mathbb H\), and all termwise derivatives below are justified by the Gaussian decay \(e^{-\pi\operatorname{Im}\tau\,(n+\alpha)^2}\). The characteristic shift rules
\[
  \theta[\alpha+1;\beta]=\theta[\alpha;\beta],
  \qquad
  \theta[\alpha;\beta+1]=e^{2\pi i\alpha}\theta[\alpha;\beta]
\tag{1.1}
\]
give
\[
  M_m(\alpha+1,\beta;\tau)=M_m(\alpha,\beta;\tau),
  \qquad
  M_m(\alpha,\beta+1;\tau)=e^{2\pi i\alpha}M_m(\alpha,\beta;\tau).
\tag{1.2}
\]
Differentiating (0.1) termwise yields the two characteristic identities
\[
  \partial_\alpha\theta[\alpha;\beta](\tau)
    =\tau\,\partial_\beta\theta[\alpha;\beta](\tau)
     +2\pi i\beta\,\theta[\alpha;\beta](\tau),
\tag{1.3}
\]
because \(2\pi i\tau(n+\alpha)+2\pi i\beta
=\tau\bigl(2\pi i(n+\alpha)\bigr)+2\pi i\beta\), and
\[
  \partial_\tau\theta[\alpha;\beta](\tau)
    =\frac{1}{4\pi i}\,\partial_\beta^2\theta[\alpha;\beta](\tau),
\tag{1.4}
\]
because \(\pi i(n+\alpha)^2=(4\pi i)^{-1}(2\pi i(n+\alpha))^2\). Multiplying (1.4) by \((2\pi i)^{-m}\) gives the second identity in (A3). Since \(\partial_\beta^{m}\theta=(2\pi i)^mM_m\), (1.4) also shows that every \(\partial_\tau^a\partial_\beta^b\theta\) is a nonzero constant multiple of \(M_{b+2a}(\alpha,\beta)\); hence \(\mathcal T=\operatorname{span}_{\mathbb C}\{M_m(\alpha,\beta):\alpha,\beta\in\mathbb Q,\ m\ge0\}\).

---

## 2. Proof of Theorem A

### 2.1 The \(T\)-law

Under \(\tau\mapsto\tau+1\),
\[
  e^{\pi i(n+\alpha)^2}=e^{\pi i(n^2+2n\alpha+\alpha^2)}
    =(-1)^n e^{2\pi in\alpha}e^{\pi i\alpha^2}.
\]
Setting \(\beta'=\beta+\alpha-\frac12\),
\[
  e^{2\pi i(n+\alpha)\beta'}
    =e^{2\pi i(n+\alpha)\beta}\,
     e^{2\pi in\alpha}\,e^{\pi in}\,e^{2\pi i\alpha^2}\,e^{-\pi i\alpha}.
\]
Therefore
\[
  e^{\pi i(n+\alpha)^2+2\pi i(n+\alpha)\beta}
    =e^{-\pi i\alpha^2-\pi i\alpha}\,
     e^{\pi i(n+\alpha)^2+2\pi i(n+\alpha)\beta'}
    =e^{-\pi i\alpha(\alpha-1)}
     e^{\pi i(n+\alpha)^2+2\pi i(n+\alpha)\beta'}.
\]
Summing over \(n\) gives
\[
  \theta[\alpha;\beta](\tau+1)
    =e^{-\pi i\alpha(\alpha-1)}
     \theta[\alpha;\beta+\alpha-\tfrac12](\tau).
\tag{2.1}
\]
Applying \((2\pi i)^{-m}\partial_\beta^m\) gives (A1), since the phase does not depend on \(\beta\) and \(\partial_\beta\beta'=1\).

### 2.2 The \(S\)-law

We use the classical characteristic transformation (deducible from Poisson summation; see `sources.md`)
\[
  \theta[\alpha;\beta]\!\left(-\frac1\tau\right)
    =(-i\tau)^{1/2}e^{2\pi i\alpha\beta}\,
     \theta[\beta;-\alpha](\tau),
  \qquad \tau\in\mathbb H,
\tag{2.2}
\]
with the principal square root. Let \(F(u,v):=\theta[u;v](\tau)\). By (1.3),
\(\partial_uF=\tau\partial_vF+2\pi iv\,F\); as differential operators in \(v\) at fixed \(u\),
\[
  \partial_u^kF=D^kF,\qquad D:=\tau\partial_v+2\pi i v
  \qquad(k\ge0),
\tag{2.3}
\]
because \(D\) commutes with \(\partial_u\) when acting on \(F\): indeed
\(\partial_u(DG)=\tau\partial_v(\partial_uG)+2\pi iv\,\partial_uG=D(\partial_uG)\) for any \(G\) obtained by differentiating \(F\). (For \(k=1\) this is (1.3); induction gives all \(k\).)

Now apply \((2\pi i)^{-m}\partial_\beta^m\) to the right side of (2.2), keeping \(v=-\alpha\) fixed and setting \(u=\beta\). By the Leibniz rule,
\[
  \partial_\beta^m\!\left[e^{2\pi i\alpha\beta}F(\beta,-\alpha)\right]
    =e^{2\pi i\alpha\beta}
     \bigl(\partial_u+2\pi i\alpha\bigr)^mF(u,v)\Big|_{u=\beta,\,v=-\alpha}.
\]
Put \(w=v+\alpha\), so that \(\partial_v=\partial_w\) and
\[
  L:=\partial_u+2\pi i\alpha=\tau\partial_v+2\pi i(v+\alpha)
    =\tau\partial_w+2\pi iw.
\tag{2.4}
\]
With \(h(w):=\pi i w^2/\tau\) one has
\[
  e^{-h}\,\tau\partial_w\,e^{h}=\tau\partial_w+\tau h'(w)
    =\tau\partial_w+2\pi iw=L.
\tag{2.5}
\]
Hence, since \(h(0)=0\),
\[
  L^mF\Big|_{w=0}
    =\tau^m\,\partial_w^m\!\left(e^{h(w)}F\right)\Big|_{w=0}.
\]
Only even derivatives of \(e^{h}=\sum_{r\ge0}(\pi i/\tau)^r w^{2r}/r!\) survive at \(w=0\):
\[
  \partial_w^{2r}e^{h}\Big|_{0}=\frac{(2r)!}{r!}\left(\frac{\pi i}{\tau}\right)^r,
  \qquad
  \partial_w^{2r+1}e^{h}\Big|_{0}=0.
\]
Leibniz therefore gives
\[
  L^mF\Big|_{w=0}
   =\tau^m\sum_{r=0}^{\lfloor m/2\rfloor}
      \binom{m}{2r}\frac{(2r)!}{r!}
      \left(\frac{\pi i}{\tau}\right)^r
      \partial_v^{m-2r}F(\beta,-\alpha)
   =\sum_{r=0}^{\lfloor m/2\rfloor}
      \frac{m!}{(m-2r)!\,r!}\,
      (\pi i)^r\tau^{m-r}\,
      (2\pi i)^{m-2r}M_{m-2r}(\beta,-\alpha;\tau).
\]
Substituting into (2.2) differentiated \(m\) times and dividing by \((2\pi i)^m\) yields
\[
  M_m\!\left(\alpha,\beta;-\frac1\tau\right)
   =(-i\tau)^{1/2}e^{2\pi i\alpha\beta}
    \sum_{r=0}^{\lfloor m/2\rfloor}
      \frac{m!}{(m-2r)!\,r!}\,
      \frac{(\pi i)^r}{(2\pi i)^{2r}}\,
      \tau^{m-r}M_{m-2r}(\beta,-\alpha;\tau).
\]
Since \((\pi i)/(2\pi i)^2=(\pi i)/(-4\pi^2)=-i/(4\pi)\), this is (A2). \(\square\)

**Explicit first cases of (A2).**
\[
\begin{aligned}
  M_0(\alpha,\beta;-\tfrac1\tau)
    &=(-i\tau)^{1/2}e^{2\pi i\alpha\beta}\,
      M_0(\beta,-\alpha;\tau),\
  M_1(\alpha,\beta;-\tfrac1\tau)
    &=(-i\tau)^{1/2}e^{2\pi i\alpha\beta}\,
      \tau\,M_1(\beta,-\alpha;\tau),\
  M_2(\alpha,\beta;-\tfrac1\tau)
    &=(-i\tau)^{1/2}e^{2\pi i\alpha\beta}
      \Bigl[\tau^2M_2(\beta,-\alpha;\tau)
      -\frac{i}{2\pi}\tau M_0(\beta,-\alpha;\tau)\Bigr],\
  M_4(\alpha,\beta;-\tfrac1\tau)
    &=(-i\tau)^{1/2}e^{2\pi i\alpha\beta}
      \Bigl[\tau^4M_4
      -\frac{3i}{\pi}\tau^3M_2
      -\frac{3}{4\pi^2}\tau^2M_0\Bigr](\beta,-\alpha;\tau).
\end{aligned}
\tag{2.6}
\]
For \(\alpha=\beta=0\) and even \(m=2j\), (A2) is precisely the archived vector-valued formula of `smy57ytle` m3 expressed in terms of moments; the present (A2) extends it to all \(m\ge0\) and all rational characteristics.

Finally, the action of the even denominator \(M\) in (A4): if \(\alpha,\beta\in M^{-1}\mathbb Z\) and \(M\) is even, then \(\beta+\alpha-\frac12\in M^{-1}\mathbb Z\) and \((\beta,-\alpha)\in(M^{-1}\mathbb Z)^2\). Reducing modulo \(1\) uses the phases (1.2). Since \(S\) and \(T\) generate \(SL_2(\mathbb Z)\), (A1)-(A2) determine an explicit finite-dimensional transformation for every word in \(S,T\). This proves Theorem A. \(\square\)

---

## 3. The cusp lemma

**Lemma 3.** Let \(\alpha,\beta\in\mathbb Q\), \(m\in\mathbb Z_{\ge0}\), and let \(t\to0^+\). Then:

1. If \(\beta\notin\mathbb Z\), put \(\delta_\beta:=\operatorname{dist}(\beta,\mathbb Z)>0\). Then
   \[
     M_m(\alpha,\beta;it)=O\!\left(e^{-\pi\delta_\beta^2/(4t)}\right).
   \tag{3.1}
   \]
2. If \(\beta\in\mathbb Z\), then:
   \[
   M_m(\alpha,\beta;it)=
   \begin{cases}
     e^{2\pi i\alpha\beta}\displaystyle
       \frac{m!}{(m/2)!\,(4\pi)^{m/2}}\,
       t^{-(m+1)/2}+O\!\left(e^{-\pi/(4t)}\right),
       & m\ \text{even},\[2ex]
     O\!\left(e^{-\pi/(4t)}\right), & m\ \text{odd}.
   \end{cases}
   \tag{3.2}
   \]
In particular, every finite \(\mathbb C\)-linear combination of moments with rational characteristics has an algebraic cusp expansion containing only powers \(t^{-1/2},t^{-3/2},t^{-5/2},\ldots\), with an exponentially small remainder.

**Proof.** Set \(\tau=i/t\) in (A2), so \(-1/\tau=it\) and \((-i\tau)^{1/2}=t^{-1/2}\):
\[
  M_m(\alpha,\beta;it)
   =t^{-1/2}e^{2\pi i\alpha\beta}
    \sum_{r=0}^{\lfloor m/2\rfloor}
      \frac{m!}{(m-2r)!\,r!}
      \left(\frac{-i}{4\pi}\right)^r
      \left(\frac{i}{t}\right)^{m-r}
      M_{m-2r}\!\left(\beta,-\alpha;\frac{i}{t}\right).
\tag{3.3}
\]
For the moments with argument \(i/t\) we use the defining series
\[
  M_j\!\left(\beta,-\alpha;\frac{i}{t}\right)
   =\sum_{n\in\mathbb Z}(n+\beta)^j\,
     e^{-\pi(n+\beta)^2/t}\,e^{-2\pi i(n+\beta)\alpha}.
\tag{3.4}
\]
If \(\beta\notin\mathbb Z\), all \(|n+\beta|\ge\delta_\beta>0\), and
\[
  \left|M_j\!\left(\beta,-\alpha;\frac{i}{t}\right)\right|
   \le \sum_{n\in\mathbb Z}|n+\beta|^je^{-\pi(n+\beta)^2/t}
   =O_{j,\beta}\!\left(e^{-\pi\delta_\beta^2/(2t)}\right)
\]
(the polynomial factor is absorbed into the exponential). Inserting this in (3.3) gives (3.1) after enlarging the absolute constant.

If \(\beta\in\mathbb Z\), use (1.2) to replace \(\beta\) by \(0\) in the first characteristic (the phase \(e^{2\pi i\alpha\beta}\) already present in (3.3) accounts for the reduction: \(M_j(\beta,-\alpha)=M_j(0,-\alpha)\)). Then in (3.4),
\[
  M_j\!\left(0,-\alpha;\frac{i}{t}\right)
   =\sum_{n\in\mathbb Z}n^j e^{-\pi n^2/t}e^{2\pi in\alpha}
   =\delta_{j0}+O_j\!\left(e^{-\pi/(2t)}\right),
\tag{3.5}
\]
since the \(n=0\) term is \(1\) for \(j=0\) and \(0\) for \(j\ge1\), while \(\sum_{n\ne0}|n|^je^{-\pi n^2/t}=O_j(e^{-\pi/(2t)})\).

If \(m\) is odd, then \(m-2r\ge1\) for every \(r\), so (3.5) gives only exponentially small terms in (3.3), proving the second line of (3.2). If \(m=2r_0\) is even, the only non-exponential contribution in (3.3) is \(r=r_0\) with \(m-2r=0\): it equals
\[
  t^{-1/2}e^{2\pi i\alpha\beta}\,
  \frac{m!}{0!\,r_0!}
  \left(\frac{-i}{4\pi}\right)^{r_0}
  \left(\frac{i}{t}\right)^{r_0}
  \cdot1
  =e^{2\pi i\alpha\beta}
   \frac{m!}{r_0!\,(4\pi)^{r_0}}\,
   t^{-(m+1)/2},
\]
because \((-i)^{r_0}i^{r_0}=1\). All other terms are exponentially small and can be absorbed into \(O(e^{-\pi/(4t)})\). This proves (3.2). \(\square\)

**Remark.** For \(m=2r\), \(\beta=0\) and any rational \(\alpha\), the constant in (3.2) is the integral leading term
\(\int_{\mathbb R}x^{2r}e^{-\pi tx^2}\,dx=(2r)!\,(r!(4\pi)^r)^{-1}t^{-r-1/2}\), independent of \(\alpha\). For odd \(m\) and \(\beta\in\mathbb Z\) the moment is exponentially small as \(t\to0^+\); for instance \(M_1(\alpha,0;it)=\sum_n(n+\alpha)e^{-\pi t(n+\alpha)^2}\) has vanishing Gaussian integral and decays like \(e^{-\pi/t}\) for rational \(\alpha\notin\mathbb Z\).

---

## 4. Proofs of Theorem B and Theorem C

### 4.1 Proof of Theorem B

By (1.4), every element of \(\mathcal T\) is a finite \(\mathbb C\)-linear combination of moments \(M_m(\alpha,\beta)\) with \(\alpha,\beta\in\mathbb Q\) and \(m\ge0\). By Lemma 3, any \(G\in\mathcal T\) has as \(t\to0^+\)
\[
  G(it)=\sum_{\substack{0\le j\le B\ j\ \mathrm{even}}}
     c_j\,t^{-(j+1)/2}+O\!\left(e^{-\delta/t}\right)
\tag{4.1}
\]
for some finite \(B\) and \(\delta>0\); the exponents all lie in
\(\{-\tfrac12,-\tfrac32,-\tfrac52,\ldots\}\).

Now let \(s>0\) be real. By the archived cusp expansion (B2) (volume I, m7, equation (6.4)),
\[
  \mathcal F_s(it)=A_s\,t^{-(s+1)/2}+O(1)
\]
more precisely with the displayed finite expansion, where \(A_s>0\). If \(\mathcal F_s\in\mathcal T\), uniqueness of asymptotic expansions as \(t\to0^+\) forces the leading exponent \(-(s+1)/2\) to belong to
\(\{-(j+1)/2:j\in2\mathbb Z_{\ge0}\}\). Thus \(-(s+1)/2=-(j+1)/2\), i.e. \(s=j\), with \(j\) even and \(j\ge0\). Since \(s>0\), \(s\in2\mathbb Z_{>0}\).

Conversely, for \(s=2j\), \(j\ge1\), the symmetry \(n\mapsto-n\) gives
\[
  M_{2j}(0,0;\tau)=\sum_{n\in\mathbb Z}n^{2j}e^{\pi i\tau n^2}
   =2\sum_{n\ge1}n^{2j}e^{\pi i\tau n^2}
   =\mathcal F_{2j}(\tau),
\tag{4.2}
\]
so \(\mathcal F_{2j}\in\mathcal T\). This proves (B1). \(\square\)

### 4.2 Proof of Theorem C

Assume (C1)-(C2) with \(s>0\) not a positive even integer. We derive a contradiction.

**Step 1: the modular-side expansion.** For every rational characteristic \((a,b)\) and every \(j\ge0\), as \(y=\operatorname{Im}\tau\to+\infty\),
\[
  M_j(a,b;iy)=c_{j,a,b}+O\!\left(e^{-\pi\delta^2y}\right),
\tag{4.3}
\]
where \(c_{j,a,b}=0\) unless \(j=0\) and \(a\in\mathbb Z\), in which case \(c_{j,a,b}=1\); here \(\delta>0\) depends on the finitely many characteristics occurring in \(G_r\). For \(a\notin\mathbb Z\), all \((n+a)^2\ge\delta_a^2>0\) give exponential decay; for \(a\in\mathbb Z\), reduction by (1.2) leaves the \(n=0\) term \(1\) exactly when \(j=0\). Hence each \(G_r(iy)=C_r+O(e^{-\pi\delta^2y})\), and because \(\mathcal F_s(iy)=O(e^{-\pi y})\),
\[
  P(iy)=\sum_{r=1}^{R}C_r\,y^{-r}+O\!\left(e^{-\pi\delta^2y}\right)
  \qquad(y\to+\infty).
\tag{4.4}
\]
Using (C2) at \(\tau=it\) gives \(P(i/t)=\chi t^kP(it)\), hence \(P(it)=\chi^{-1}t^{-k}P(i/t)\). Replacing \(y\) by \(1/t\) in (4.4),
\[
  P(it)=\chi^{-1}\sum_{r=1}^{R}C_r\,t^{\,r-k}
    +O\!\left(t^{-\operatorname{Re}k}e^{-\pi\delta^2/t}\right)
  \qquad(t\to0^+).
\tag{4.5}
\]
Thus the asymptotic expansion of \(P(it)\) predicted from the cusp \(i\infty\) side has only finitely many power exponents \(\{r-k:1\le r\le R\}\).

**Step 2: the direct cusp expansion.** By (B2),
\[
  \mathcal F_s(it)=A_s t^{-(s+1)/2}
   +2\sum_{j=0}^{N}\frac{(-1)^j\pi^j}{j!}\zeta(-s-2j)\,t^j
   +O_{s,N}(t^{N+1})
\tag{4.6}
\]
for every \(N\). Let \(c_j:=2(-1)^j\pi^j\zeta(-s-2j)/j!\). If \(c_j=0\) for some \(j\ge0\), then \(-s-2j\) is a zero of \(\zeta\) in the half-plane \(\operatorname{Re}w<0\), hence (by the functional equation of \(\zeta\) and the Euler product for \(\zeta(1-w)\) with \(\operatorname{Re}(1-w)>1\)) it is a trivial zero \(w=-2\ell\), \(\ell\ge1\). Then \(s=2(\ell-j)\in2\mathbb Z\). Since \(s>0\), this would make \(s\) a positive even integer, contrary to the hypothesis. Therefore
\[
  c_j\neq0\qquad\text{for every }j\ge0.
\tag{4.7}
\]
By Lemma 3, each nonholomorphic term \((\operatorname{Im}\tau)^{-r}G_r(\tau)\) evaluated at \(\tau=it\) has a finite algebraic expansion containing only powers \(t^{-r-(m+1)/2}\) with \(m\) even and \(\beta\in\mathbb Z\) as in (3.2), plus an exponentially small remainder. Hence the direct expansion of \(P(it)\) is (4.6) plus finitely many negative half-integer powers.

**Step 3: contradiction.** The exponents in the direct expansion include all integers \(j\ge0\), and the coefficient of \(t^j\) receives contributions only from \(c_j\) (because all exponents from \(G_r\) are \(\le -3/2<0\), and the singular exponent \(-(s+1)/2<0\)). On the other hand, (4.5) has nonzero coefficients for at most \(R\) exponents \(r-k\). Choose an integer \(j\ge0\) large enough that \(t^j\) is not among the finitely many powers appearing in (4.5) and is different from all negative exponents in the direct expansion. Comparing the coefficient of \(t^j\) in the two asymptotic expansions gives \(c_j=0\), contradicting (4.7). This proves Theorem C. \(\square\)

**Remark (why the even case escapes).** For \(s=2j\) positive even, all coefficients
\(c_{j'}=2(-1)^{j'}\pi^{j'}\zeta(-2j-2j')/j'!\) vanish because \(\zeta(-2m)=0\),
so the obstruction (4.7) disappears; indeed the archived construction `smy57ytle` m3 supplies \(P_j=\sum_r d_{j,r}y^{-(j-r)}\theta^{(r)}\) with \(G_r\) derivatives of \(\theta\in\mathcal T\), and \(P_j\) transforms by the scalar weight \(\frac12+2j\). Our Theorem C shows that this phenomenon is impossible for every non-even \(s>0\) within the theta-characteristic class (C1).

---

## 5. Proof of the Corollary

Write \(\widehat\chi(a)=M^{-1}\sum_{b=0}^{M-1}\chi(b)e^{-2\pi iab/M}\), so \(\chi(n)=\sum_a\widehat\chi(a)e^{2\pi ian/M}\). Then
\[
  \sum_{n\in\mathbb Z}\chi(n)n^m e^{\pi i\tau n^2}
   =\sum_{a=0}^{M-1}\widehat\chi(a)
     \sum_{n\in\mathbb Z}n^m e^{\pi i\tau n^2+2\pi in\,a/M}
   =\sum_{a=0}^{M-1}\widehat\chi(a)\,M_m\!\left(0,\frac aM;\tau\right),
\]
which is (D1) and belongs to \(W_{2M,m}\) since all characteristics \(a/M\) have denominator dividing \(2M\). For odd \(\chi\), \(\chi(-n)=-\chi(n)\), so the summand \(\chi(n)n^m\) is even for \(m\) odd and the full sum equals twice the positive half-sum. For \(\chi_4\) the two nonzero Fourier coefficients are \(\widehat\chi_4(1)=-i/2\), \(\widehat\chi_4(3)=i/2\), giving the displayed formula. \(\square\)

---

## 6. Deterministic verification

`verify.py` uses `mpmath` at 60 decimal digits, fixed truncations, fixed rational test characteristics and fixed complex points; it uses no randomness. It checks:

1. the \(T\)-law (A1) for \(m=0,\dots,5\) on several rational characteristics and two test values of \(\tau\);
2. the \(S\)-law (A2) for \(m=0,\dots,5\) on the same data, including the explicit lower-order mixing terms;
3. the heat identity (A3) for \(m=0,1,2\) by high-precision differentiation in \(\tau\);
4. the even-moment identity (4.2) for \(j=1,2,3\);
5. the cusp lemma: the exact leading constant in (3.2) for even \(m=0,2,4\) and \(\beta=0\), and exponential decay for odd \(m\) and for \(\beta=\frac12\);
6. the non-even cusp leading term (B2) for \(s=1,\frac32,3\), confirming that the singular exponent is not a half-integer of the form \(-\frac12-r\);
7. the twisted odd-moment identity (D1) for \(\chi_4\) and \(m=1,3\);
8. consistency of the \(S\)- and \(T\)-laws under composition (\(S^2\), \(T^2\) for rational characteristics).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and relation to archived work

* **What is new.** The explicit mixed-order \(S\)-law (A2) and \(T\)-law (A1) for arbitrary integer moments with rational characteristics; the characteristic finite system (A4); the cusp lemma with explicit constants; the equivalence (B1) showing precisely that only positive even integer powers \(|m|^s\) lie in the rational theta-characteristic derivative module \(\mathcal T\); the almost-holomorphic obstruction Theorem C for the class (C1); and the twisted odd-moment corollary (D1).
* **What is imported.** Equation (0.3) for \(\mathcal F_s\), its cusp expansion (B2) (volume I m7, (6.4)) and the scalar no-go of volume I m7 are archived inputs. The even-moment completion of `smy57ytle` m3 is the motivating archived result and is cited as an existence statement for \(s=2j\), not re-proved. The classical theta transformation (2.2) with characteristics and the elementary zeta zero fact are the only external classical ingredients; (1.3)-(1.4), (A1)-(A2) and all obstruction arguments are proved here.
* **What is not claimed.** (i) The obstruction is for the linear theta-characteristic module \(\mathcal T\) and the finite almost-holomorphic class (C1). Products of theta functions, nonlinear modular expressions, higher-weight mock objects with infinite shadow, or non-rational characteristics are not covered by Theorem B; products could generate integer cusp exponents and are outside this note. (ii) No quantum-modularity, harmonic-Maass shadow, or boundary-value statement at rational points is asserted. (iii) For \(s=2j\) the existence of completions is cited from the archive; no new formula for them is claimed. (iv) No literature-priority claim is made.
* **Relation to the archived open question.** Volume I m7 proved the scalar no-go for every \(s>0\) and left vector-valued/mock completions open; `smy57ytle` m3 settled the positive even integer case by holomorphic and almost-holomorphic completions. The present report covers the remaining non-even real \(s>0\) by a sharp obstruction in the natural theta-characteristic module, while also providing the characteristic extension (odd orders, rational characteristics) that was left outside the archived even unshifted theorem.
