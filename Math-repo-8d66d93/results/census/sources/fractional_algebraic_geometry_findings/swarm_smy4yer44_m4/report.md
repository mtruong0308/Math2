# Fractional Laplacians on weighted projective lines: exact spectra, fractional heat traces, and isospectrality

**Member m4, swarm `smy4yer44`. Direction d7.**

## 0. Result in one paragraph

Let \(\mathcal P(a,b)\) be the primitive weighted projective line (the weighted Hopf quotient of \(S^3\) by \(U(1)\) with weights \((a,b)\), \(\gcd(a,b)=1\)). Let \(\Delta_{a,b}\) be its Laplace–Beltrami operator and \((-\Delta_{a,b})^\alpha\), \(\alpha>0\), its spectral fractional Laplacian. We prove that the entire spectrum depends only on the sum \(A=a+b\), with multiplicity generating function
\[
\sum_{\ell\ge0}m_\ell t^\ell=\frac{1+t^A}{(1-t^2)(1-t^A)}.
\]
This gives the exact pole of the spectral zeta at \(s=1\), the exact value \(\zeta_A(0)=\frac{A^2-12A+4}{12A}\), and the small-time asymptotics of the fractional heat trace
\[
\operatorname{Tr}\bigl(e^{-t(-\Delta_{a,b})^\alpha}\bigr)
=\frac{\Gamma(1/\alpha)}{2A\alpha}\,t^{-1/\alpha}+\frac{A^2+4}{12A}+O(t)
\qquad(t\to0^+),
\]
whose constant term is **independent of the fractional order \(\alpha\)**. Consequently, for any fixed \(\alpha>0\), two primitive weighted projective lines \(\mathcal P(a,b)\) and \(\mathcal P(c,d)\) are fractionally isospectral if and only if \(a+b=c+d\). Since \(A=a+b\) is exactly the weight of the dualizing sheaf, \(\omega_{\mathcal P(a,b)}\cong\mathcal O(-A)\), the fractional spectrum recovers this canonical weight but cannot recover the individual orbifold weights. Explicitly, \(\mathcal P(1,4)\) and \(\mathcal P(2,3)\) are non-isomorphic (different isotropy orders and orbifold Euler characteristics \(5/4\) versus \(5/6\)) but have identical spectra for every \((-\Delta)^\alpha\).

---

## 1. Setup and definitions

Let \(a,b\in\mathbb Z_{>0}\) with \(\gcd(a,b)=1\). Let
\[
S^3=\{(z_1,z_2)\in\mathbb C^2:|z_1|^2+|z_2|^2=1\}
\]
carry the round metric induced from \(\mathbb R^4\), with Laplace–Beltrami operator \(\Delta_{S^3}\). Let \(U(1)\) act by
\[
\lambda\cdot(z_1,z_2)=(\lambda^a z_1,\lambda^b z_2),\qquad \lambda\in U(1).
\]
The action is isometric and locally free: at \(z_2=0\) the stabilizer is \(\mu_a\), at \(z_1=0\) it is \(\mu_b\), and elsewhere it is trivial (because \(\gcd(a,b)=1\)). (If the original weights \(w_0,w_1\) are not coprime, divide them by \(g=\gcd(w_0,w_1)\); the kernel \(\mu_g\) acts trivially on \(S^3\) and on the stack, and the primitive weights are \((a,b)=(w_0/g,w_1/g)\).) The quotient orbifold is the weighted projective line \(\mathcal P(a,b)\); its coarse space is \(\mathbb P^1\) and its two orbifold points have orders \(a\) and \(b\) (an order-\(1\) point being smooth). Let \(\Delta_{a,b}\) be the Laplace–Beltrami operator on orbifold functions, i.e. the restriction of \(\Delta_{S^3}\) to \(U(1)\)-invariant smooth functions (equivalently, the horizontal Laplacian on basic functions). It is nonnegative self-adjoint with compact resolvent.

For \(\alpha>0\), define the **spectral fractional Laplacian**
\[
L_{a,b,\alpha}:=(-\Delta_{a,b})^\alpha
\]
by the spectral theorem. Both \(\Delta_{a,b}\) and \(L_{a,b,\alpha}\) have a one-dimensional zero eigenspace (constant functions).

---

## 2. The invariant harmonic spectrum

Write \(z_1,z_2,\bar z_1,\bar z_2\) for the complex coordinates. Give a monomial
\(z_1^{p_1}z_2^{p_2}\bar z_1^{q_1}\bar z_2^{q_2}\) bidegree \((p,q)\) with \(p=p_1+p_2\), \(q=q_1+q_2\). It is \(U(1)\)-invariant iff
\[
a p_1+b p_2=a q_1+b q_2. \tag{2.1}
\]

### Lemma 2.1 (constant-term identity)
Let \(N_{p,q}\) be the dimension of the space of invariant polynomials of bidegree \((p,q)\). Then
\[
F_{a,b}(x,y):=\sum_{p,q\ge0}N_{p,q}x^p y^q
=\frac{1}{(1-xy)^2}\left(\frac{1}{1-x^b y^a}+\frac{x^a y^b}{1-x^a y^b}\right). \tag{2.2}
\]
In particular, with \(x=y=t\),
\[
F_{a,b}(t,t)=\frac{1+t^{a+b}}{(1-t^2)^2(1-t^{a+b})}. \tag{2.3}
\]

**Proof.** By \(\gcd(a,b)=1\), equation (2.1) is equivalent to
\[
p_1-q_1=bk,\qquad q_2-p_2=ak,\qquad k\in\mathbb Z.
\]
If \(k\ge0\), then \(p_1=q_1+bk\), \(q_2=p_2+ak\) with \(q_1,p_2\ge0\) arbitrary, and \(p=p_1+p_2\), \(q=q_1+q_2\). The generating contribution is
\[
\sum_{q_1,p_2\ge0}x^{q_1+p_2+bk}y^{q_1+p_2+ak}
=\frac{x^{bk}y^{ak}}{(1-xy)^2}.
\]
If \(k=-m<0\), then \(q_1=p_1+bm\ge bm\) and \(p_2=q_2+am\ge am\). Setting \(q_1'=q_1-bm\ge0\) and \(p_2'=p_2-am\ge0\) (so \(p_1=q_1'\) and \(q_2=p_2'\)) gives the contribution
\[
\sum_{p_1,q_2\ge0}x^{p_1+p_2}y^{q_1+q_2}
=\sum_{p_1,q_2\ge0}x^{p_1+q_2+am}y^{p_1+bm+q_2}
=\frac{x^{am}y^{bm}}{(1-xy)^2}.
\]
Summing over \(k\ge0\) and \(m\ge1\) yields (2.2). Setting \(x=y=t\) gives
\[
\frac{1}{(1-t^2)^2}\left(\frac1{1-t^A}+\frac{t^A}{1-t^A}\right)
=\frac{1+t^A}{(1-t^2)^2(1-t^A)},\qquad A=a+b,
\]
which is (2.3). \(\square\)

### Theorem 2.2 (spectrum of the weighted Hopf Laplacian)
Let \(A=a+b\). The eigenvalues of \(\Delta_{a,b}\) are
\[
\lambda_\ell=\ell(\ell+2),\qquad \ell=0,1,2,\ldots,
\]
and the multiplicity \(m_\ell\) of \(\lambda_\ell\) is the coefficient of \(t^\ell\) in
\[
M_A(t):=\frac{1+t^A}{(1-t^2)(1-t^A)}. \tag{2.4}
\]
Equivalently,
\[
m_\ell=p_A(\ell)+p_A(\ell-A),\qquad
p_A(n):=\#\{(u,v)\in\mathbb Z_{\ge0}^2:2u+Av=n\}, \tag{2.5}
\]
with \(p_A(n)=0\) for \(n<0\). In particular, the spectrum depends on \((a,b)\) only through \(A=a+b\).

**Proof.** By the standard decomposition of polynomials on \(\mathbb R^4\), every homogeneous polynomial of degree \(\ell\) is uniquely \(r^{2j}\) times a harmonic homogeneous polynomial of degree \(\ell-2j\), where \(r^2=|z_1|^2+|z_2|^2\). Since \(r^2\) is \(U(1)\)-invariant, the generating function for invariant polynomials is \(F_{a,b}(t,t)=M(t)/(1-t^2)\), where \(M(t)=\sum_{\ell\ge0}m_\ell t^\ell\) enumerates invariant harmonic homogeneous polynomials. Hence \(M(t)=(1-t^2)F_{a,b}(t,t)=(1+t^A)/((1-t^2)(1-t^A))\), proving (2.4) and (2.5). A homogeneous harmonic polynomial of total degree \(\ell\) on \(\mathbb R^4\) restricts to an eigenfunction of \(\Delta_{S^3}\) with eigenvalue \(\ell(\ell+2)\), and all eigenfunctions of the sphere arise this way. Taking invariants gives exactly the spectrum of the quotient orbifold. \(\square\)

### Corollary 2.3 (explicit multiplicities)
Let \(p_A(n)\) be as in (2.5).
- If \(A\) is even,
  \[
  m_\ell=\begin{cases}
  0,&\ell\ \text{odd},\\[1mm]
  2\lfloor \ell/A\rfloor+1,&\ell\ \text{even}.
  \end{cases} \tag{2.6}
  \]
- If \(A\) is odd, writing \(\ell=Aq+r\), \(0\le r<A\),
  \[
  m_\ell=\begin{cases}
  q+1,&r\ \text{even},\\
  q,&r\ \text{odd}.
  \end{cases} \tag{2.7}
  \]
In both cases the first nonzero eigenvalue is \(\lambda_2=8\); its multiplicity is \(3\) for \(A=2\) and \(1\) for \(A\ge3\).

**Proof.** From (2.4), \(m_\ell=p_A(\ell)+p_A(\ell-A)\). If \(A\) is even, \(p_A(n)=0\) for odd \(n\), while for even \(n\), \(p_A(n)=\lfloor n/A\rfloor+1\); this yields (2.6). If \(A\) is odd and \(n=Aq+r\), then \(v\) in \(2u+Av=n\) must satisfy \(0\le v\le q\) and \(v\equiv r\pmod2\); counting such \(v\) and adding the \(n=\ell-A\) term gives (2.7). \(\square\)

---

## 3. Spectral zeta function and the value at zero

For \(\operatorname{Re}s>1\) define
\[
\zeta_A(s):=\sum_{\ell=1}^{\infty}m_\ell\,[\ell(\ell+2)]^{-s}. \tag{3.1}
\]
(The \(\ell=0\) term is omitted.) The series converges absolutely for \(\operatorname{Re}s>1\), since \(m_\ell=O(\ell)\).

Define, for \(\operatorname{Re}w>2\),
\[
\widetilde N_A(w):=\sum_{\ell=0}^{\infty}m_\ell(\ell+1)^{-w},\qquad
N_A(w):=\widetilde N_A(w)-1=\sum_{\ell=1}^{\infty}m_\ell(\ell+1)^{-w}. \tag{3.2}
\]

### Lemma 3.1 (Hurwitz representation)
The functions \(\widetilde N_A,N_A\) continue meromorphically to \(\mathbb C\). They have exactly one pole, a simple pole at \(w=2\) with residue \(1/A\), and are analytic at \(w=1\). At \(w=0\),
\[
\widetilde N_A(0)=\frac{A^2-2}{12A},\qquad
N_A(0)=\frac{A^2-12A-2}{12A}. \tag{3.3}
\]

**Proof.** Put \(j=\ell+1\). We use the classical special values
\(\zeta_H(0,x)=\frac12-x\) and \(\zeta_H(-1,x)=-\frac12(x^2-x+\frac16)\).

If \(A\) is odd, write \(j=Aq+s\) with \(q\ge0\), \(1\le s\le A\), so \(\ell=Aq+s-1\). From (2.7), \(m_\ell=q+\epsilon_{s-1}\), where \(\epsilon_r=1\) if \(r\) is even and \(0\) otherwise. Hence
\[
\widetilde N_A(w)
=A^{-w}\sum_{s=1}^{A}\left[
\zeta_H(w-1,s/A)+\Bigl(\epsilon_{s-1}-\frac{s}{A}\Bigr)\zeta_H(w,s/A)
\right]. \tag{3.4}
\]
If \(A\) is even, \(m_\ell\) is nonzero exactly when \(j=Aq+s\) is odd, i.e. \(s\) is odd, and then \(m_\ell=2q+1\). Thus
\[
\widetilde N_A(w)
=A^{-w}\sum_{\substack{1\le s\le A\\s\ \mathrm{odd}}}
\left[2\zeta_H(w-1,s/A)+\Bigl(1-\frac{2s}{A}\Bigr)\zeta_H(w,s/A)\right]. \tag{3.5}
\]
In (3.4) the residue of \(\zeta_H(w-1,s/A)\) at \(w=2\) is \(1\), and \(\sum_{s=1}^A1=A\), giving residue \(A^{-2}A=1/A\). In (3.5) there are \(A/2\) odd \(s\)'s and coefficient \(2\), again giving residue \(A^{-2}\cdot 2(A/2)=1/A\). The residue at \(w=1\) is the sum of the coefficients of \(\zeta_H(w,\cdot)\): for odd \(A\),
\[
\sum_{s=1}^{A}\Bigl(\epsilon_{s-1}-\frac{s}{A}\Bigr)
=\frac{A+1}{2}-\frac{A+1}{2}=0,
\]
and for even \(A\),
\[
\sum_{\substack{1\le s\le A\\s\ \mathrm{odd}}}\Bigl(1-\frac{2s}{A}\Bigr)
=\frac A2-\frac{2}{A}\Bigl(\frac A2\Bigr)^2=0.
\]
Hurwitz zeta has no other poles, so (3.4)–(3.5) give the asserted meromorphic continuation.

At \(w=0\) the prefactor \(A^{-w}\) is \(1\). Substituting the values of \(\zeta_H(-1,x)\) and \(\zeta_H(0,x)\) into (3.4)–(3.5) and summing gives
\[
\widetilde N_A(0)=
\begin{cases}
\dfrac{4M^2-20M-13}{12(2M+1)},&A=2M+1,\\[3mm]
\dfrac{2M^2-12M-1}{12M},&A=2M,
\end{cases}
\]
and both expressions equal \((A^2-2)/(12A)\). Subtracting the \(\ell=0\) term \(1\) gives the second formula in (3.3). \(\square\)

### Lemma 3.2 (meromorphic continuation of \(\zeta_A\))
In the half-plane \(\operatorname{Re}s>1\),
\[
\zeta_A(s)=\sum_{k=0}^{\infty}\frac{(s)_k}{k!}\,N_A(2s+2k), \tag{3.6}
\]
where \((s)_k=s(s+1)\cdots(s+k-1)\). This series gives a meromorphic continuation of \(\zeta_A\) to \(\mathbb C\). It has a single simple pole, at \(s=1\), with residue \(1/(2A)\), and
\[
\zeta_A(0)=\frac{A^2-12A+4}{12A}. \tag{3.7}
\]

**Proof.** Since \(\ell(\ell+2)=(\ell+1)^2-1\), for \(\operatorname{Re}s>1\) and \(\ell\ge1\),
\[
[\ell(\ell+2)]^{-s}
=(\ell+1)^{-2s}\bigl(1-(\ell+1)^{-2}\bigr)^{-s}
=\sum_{k=0}^{\infty}\frac{(s)_k}{k!}(\ell+1)^{-2s-2k}.
\]
Because \((\ell+1)^{-2}\le1/4\), the series converges absolutely and can be summed over \(\ell\), yielding (3.6) for \(\operatorname{Re}s>1\). Each \(N_A(2s+2k)\) is meromorphic by Lemma 3.1, and the resulting series converges locally uniformly away from poles (one uses \(N_A(w)=O(w^{-1})\) as \(\operatorname{Re}w\to+\infty\) along vertical strips and the growth of \((s)_k/k!\)), so it provides the meromorphic continuation.

The term \(k=0\) contributes \(N_A(2s)\), whose pole occurs at \(2s=2\), i.e. \(s=1\), with residue \((1/A)\cdot\frac12=1/(2A)\). For \(k\ge1\), poles can only occur when \(2s+2k=2\), i.e. \(s=1-k\). At \(s=1-k\) the factor \((s)_k\) has a simple zero (one of \(s,s+1,\ldots,s+k-1\) vanishes), cancelling the simple pole of \(N_A\). Since \(N_A\) has no pole at \(w=1\), there are no further poles. Thus \(\zeta_A\) has only the simple pole at \(s=1\) with residue \(1/(2A)\).

At \(s=0\): the \(k=0\) term is \(N_A(0)\). The \(k=1\) term is \(sN_A(2+2s)\to \frac12\operatorname{Res}_{w=2}N_A(w)=\frac1{2A}\). For \(k\ge2\), \((s)_k/k!=O(s)\) while \(N_A(2s+2k)\) is analytic at \(s=0\) (its argument is \(2k\ge4\)), so these terms vanish at \(s=0\). Therefore
\[
\zeta_A(0)=N_A(0)+\frac1{2A}
=\frac{A^2-12A-2}{12A}+\frac1{2A}
=\frac{A^2-12A+4}{12A}. \qquad\square
\]

---

## 4. Fractional Laplacian: spectral zeta and heat trace

For \(\alpha>0\), let \(L_{A,\alpha}=(-\Delta_{a,b})^\alpha\) (the spectrum depends only on \(A\), by Theorem 2.2). Its spectral zeta function (zero mode omitted) is
\[
\zeta_{L_{A,\alpha}}(s)
=\sum_{\ell=1}^{\infty}[\ell(\ell+2)]^{-\alpha s}
=\zeta_A(\alpha s). \tag{4.1}
\]
In particular its residue at \(s=1/\alpha\) is \(1/(2A\alpha)\), its value at \(s=0\) equals \(\zeta_A(0)\) and is independent of \(\alpha\), and
\[
\zeta'_{L_{A,\alpha}}(0)=\alpha\zeta_A'(0),\qquad
\det\nolimits_{\zeta}L_{A,\alpha}
=\bigl(\det\nolimits_{\zeta}\Delta_{a,b}\bigr)^\alpha. \tag{4.2}
\]

Define the fractional heat trace
\[
K_{A,\alpha}(t):=\operatorname{Tr}\bigl(e^{-tL_{A,\alpha}}\bigr)
=\sum_{\ell=0}^{\infty}m_\ell e^{-t[\ell(\ell+2)]^\alpha},\qquad t>0. \tag{4.3}
\]

### Theorem 4.1 (fractional heat asymptotics)
For every \(\alpha>0\), as \(t\to0^+\),
\[
K_{A,\alpha}(t)
=\frac{\Gamma(1/\alpha)}{2A\alpha}\,t^{-1/\alpha}
+\frac{A^2+4}{12A}+O(t). \tag{4.4}
\]
The constant term \((A^2+4)/(12A)\) is independent of the fractional order \(\alpha\). For \(\alpha=1\), the leading coefficient \(1/(2A)\) equals \(\operatorname{Vol}(\mathcal P(a,b))/(4\pi)\), so the orbifold volume is
\[
\operatorname{Vol}(\mathcal P(a,b))=\frac{2\pi}{A}=\frac{2\pi}{a+b}. \tag{4.5}
\]

**Proof.** Remove the zero mode and put \(K^\circ_{A,\alpha}(t)=K_{A,\alpha}(t)-1=\sum_{\ell\ge1}m_\ell e^{-t\lambda_\ell^\alpha}\). Mellin inversion gives, for \(c>1/\alpha\),
\[
K^\circ_{A,\alpha}(t)=\frac{1}{2\pi i}\int_{\operatorname{Re}z=c}\Gamma(z)\zeta_A(\alpha z)t^{-z}\,dz.
\]
Shift the contour to the left. The poles of the integrand are:

- \(z=1/\alpha\) from the simple pole of \(\zeta_A(\alpha z)\) at \(\alpha z=1\), with residue
  \[
  \Gamma(1/\alpha)\cdot \frac{1}{2A\alpha}\cdot t^{-1/\alpha};
  \]
- \(z=0,-1,-2,\ldots\) from the poles of \(\Gamma\), giving powers \(t^k\).

At \(z=0\) the residue is \(\Gamma(z)\sim1/z\) times \(\zeta_A(0)\), hence equals \(\zeta_A(0)\). Therefore
\[
K^\circ_{A,\alpha}(t)
=\frac{\Gamma(1/\alpha)}{2A\alpha}t^{-1/\alpha}
+\zeta_A(0)+O(t).
\]
Adding the zero-mode term \(1\) and using (3.7),
\[
K_{A,\alpha}(t)
=\frac{\Gamma(1/\alpha)}{2A\alpha}t^{-1/\alpha}
+1+\frac{A^2-12A+4}{12A}+O(t)
=\frac{\Gamma(1/\alpha)}{2A\alpha}t^{-1/\alpha}
+\frac{A^2+4}{12A}+O(t).
\]
For \(\alpha=1\), the standard leading heat coefficient of a compact 2-dimensional Riemannian orbifold is \(\operatorname{Vol}/(4\pi t)\); comparing with \(1/(2At)\) gives (4.5). \(\square\)

---

## 5. Fractional isospectrality and the algebraic-geometric invariant

### Theorem 5.1 (isospectrality classification)
Let \(a,b,c,d\in\mathbb Z_{>0}\) with \(\gcd(a,b)=\gcd(c,d)=1\). Fix any \(\alpha>0\). The spectral fractional Laplacians \((-\Delta_{a,b})^\alpha\) and \((-\Delta_{c,d})^\alpha\) are unitarily equivalent (have the same spectrum with multiplicities) if and only if
\[
a+b=c+d. \tag{5.1}
\]
In particular, the same criterion holds simultaneously for all \(\alpha>0\).

**Proof.** If \(a+b=c+d=A\), Theorem 2.2 gives the same eigenvalues \(\ell(\ell+2)\) with the same multiplicities \(m_\ell\) for both orbifolds; applying the spectral functional calculus gives the same spectrum for every \(\alpha>0\). Conversely, if the spectra of \(L_{a,b,\alpha}\) and \(L_{c,d,\alpha}\) coincide for one \(\alpha>0\), their heat traces coincide for all \(t>0\), hence the coefficients in the small-\(t\) asymptotic (4.4) coincide. Comparing the leading coefficients \(\Gamma(1/\alpha)/(2A\alpha)\) and \(\Gamma(1/\alpha)/(2A'\alpha)\) gives \(A=A'\). (Alternatively, the constant terms \((A^2+4)/(12A)\) determine \(A\ge2\) uniquely.) \(\square\)

### Corollary 5.2 (spectral recovery of the canonical weight, failure to recover isotropy)
Let \(\mathcal P(a,b)\) be the weighted projective line stack with primitive weights \((a,b)\).
1. The fractional Laplacian spectrum (for any fixed \(\alpha>0\)) determines exactly the integer
   \[
   A=a+b,
   \]
   which is the weight in the dualizing sheaf \(\omega_{\mathcal P(a,b)}\cong\mathcal O(-A)\) (equivalently, the sum of the weights in the standard presentation \(\mathbb P(a,b)\)).
2. It does **not** determine the individual weights \(a,b\), nor the orbifold Euler characteristic
   \[
   \chi_{\mathrm{orb}}(\mathcal P(a,b))=\frac1a+\frac1b,
   \]
   nor the set of isotropy orders.

**Proof.** Part 1 follows from Theorem 5.1, since the heat asymptotic recovers \(A\), and from the standard weighted-projective calculation \(\omega_{\mathcal P(a,b)}=\mathcal O(-(a+b))\). For part 2, take
\[
\mathcal P(1,4)\quad\text{and}\quad \mathcal P(2,3).
\]
Both are primitive and have \(A=5\), hence are fractionally isospectral for every \(\alpha>0\). They are not isomorphic as orbifolds: \(\mathcal P(1,4)\) has one orbifold point of order \(4\) (the other point is smooth), whereas \(\mathcal P(2,3)\) has two orbifold points of orders \(2\) and \(3\). Equivalently,
\[
\chi_{\mathrm{orb}}(\mathcal P(1,4))=1+\frac14=\frac54,
\qquad
\chi_{\mathrm{orb}}(\mathcal P(2,3))=\frac12+\frac13=\frac56.
\]
Thus both the isotropy data and the orbifold Euler characteristic differ while all fractional Laplacian spectra agree. \(\square\)

### Corollary 5.3 (arbitrarily large isospectral families)
For every prime \(p\) and every integer \(1\le a<p\), the weighted projective lines
\(\mathcal P(a,p-a)\) are primitive and pairwise fractionally isospectral for every \(\alpha>0\). They are pairwise non-isomorphic as orbifolds, since the unordered isotropy-order pair \(\{a,p-a\}\) (with order \(1\) omitted) differs from pair to pair. Hence there are arbitrarily large finite families of pairwise non-isomorphic, fractionally isospectral bad orbifolds with their standard weighted Hopf metrics.

**Proof.** For prime \(p\), \(\gcd(a,p-a)=\gcd(a,p)=1\), and \(a+(p-a)=p\), so Theorem 5.1 applies. Non-isomorphism follows from the distinct unordered pairs of stabilizer orders. \(\square\)

---

## 6. Proof-status

**Proved in this report (complete proofs above):**

- Lemma 2.1: the constant-term generating identity (2.2)–(2.3).
- Theorem 2.2: spectrum of \(\Delta_{a,b}\) is \(\ell(\ell+2)\) with multiplicities given by (2.4)–(2.5), depending only on \(A=a+b\).
- Corollary 2.3: explicit parity formulas (2.6)–(2.7), first nonzero eigenvalue and its multiplicity.
- Lemma 3.1: meromorphic continuation of \(\widetilde N_A,N_A\), unique simple pole at \(w=2\) residue \(1/A\), and exact value at \(w=0\).
- Lemma 3.2: meromorphic continuation of \(\zeta_A\), unique pole at \(s=1\) residue \(1/(2A)\), and \(\zeta_A(0)=(A^2-12A+4)/(12A)\).
- Theorem 4.1: fractional heat trace asymptotics (4.4) and constant-term independence of \(\alpha\); orbifold volume \(2\pi/A\) via the standard leading heat coefficient.
- Theorem 5.1 and Corollaries 5.2–5.3: fractional isospectrality iff \(a+b=c+d\); recovery of canonical weight \(A\), failure to recover isotropy or \(\chi_{\mathrm{orb}}\); explicit counterexample and arbitrarily large isospectral families.

**Imported classical facts (identified in `sources.md`):**

- spherical harmonics on \(S^3\) and the Laplace eigenvalues \(\ell(\ell+2)\);
- weighted projective stack facts, in particular \(\omega_{\mathcal P(a,b)}\cong\mathcal O(-a-b)\);
- Hurwitz zeta continuation and special values \(\zeta_H(0,x),\zeta_H(-1,x)\);
- Mellin transform / spectral zeta heat asymptotics;
- leading 2-dimensional orbifold heat coefficient \(\operatorname{Vol}/(4\pi t)\).

**Not claimed / open:**

- No closed form for the zeta-regularized determinant \(\det_\zeta\Delta_{a,b}\) or for \(\zeta_A'(0)\) is asserted; (4.2) only relates the fractional operator determinant to the Laplacian determinant.
- No pointwise fractional Green kernel is computed; the theorem concerns the exact spectrum, spectral zeta, and heat trace.
- No priority claim is made beyond the literature search recorded in `sources.md`. The higher-dimensional weighted projective setting is different: the prior results of Abreu–Dryden–Freitas–Godinho and Weilandt concern complex dimension \(2\) and higher, with different conclusions.
