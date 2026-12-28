# Exact massive spacelike tail of the fractional Klein--Gordon field

**Swarm `smy570aac`, member `m1`, direction `d10`.** This report settles the explicit
open limitation of Volume I, Part II, `swarm_smy45encj_m2` (see its "Limitations" paragraph):
*"For \(\mu>0\) the tail is power-law for generic \(t\) but can have a vanishing leading
coefficient at special \(t\); a complete \(\mu>0\) tail analysis is not given."*

**Status.** Complete proof of Theorem 1 and Corollaries 1--3 below, with explicit constants,
for all \(d\ge1\), \(0<s<1\), \(\kappa>0\), \(\mu>0\), and every \(t\ne0\). The deterministic
verification script `verify.py` (27 checks) ends in `ALL CHECKS PASSED`. All imported
material is isolated in §1 and separated in `sources.md`; no literature-priority claim is made.

---

## 0. The result

Let \(d\ge1\), \(0<s<1\), \(\kappa>0\), \(\mu\ge0\), and
\[
 \omega_s(p):=\sqrt{\kappa^{\,2-2s}|p|^{2s}+\mu^2},\qquad p\in\mathbb R^d ,
\]
and recall the classical sine kernel and the fractional Klein--Gordon commutator
\[
 L_s(t,x):=\int_{\mathbb R^d}\frac{d^dp}{(2\pi)^d}\,
   \frac{\sin\bigl(t\omega_s(p)\bigr)}{\omega_s(p)}\,e^{ip\cdot x},
 \qquad
 [\phi(t,x),\phi(0,0)]=-2i\,L_s(t,x),
\tag{0.1}
\]
where the integral is understood in the oscillatory (tempered-distribution) sense and the
asymptotics below hold pointwise for \(x\ne0\).

Set
\[
 a:=\kappa^{\,2-2s}>0,\qquad u:=t\mu\ne0,
\tag{0.2}
\]
and define the entire function
\[
 G_u(y):=\frac{\sin\bigl(u\sqrt{1+y}\bigr)}{\sqrt{1+y}}=\sum_{k=0}^\infty b_k(u)y^k .
\tag{0.3}
\]
Its first coefficients are
\[
 \begin{aligned}
 b_0(u)&=\sin u,\\
 b_1(u)&=\frac{u\cos u-\sin u}{2},\\
 b_2(u)&=\frac{3(\sin u-u\cos u)-u^2\sin u}{8},\\
 b_3(u)&=\frac{-u^3\cos u+6u^2\sin u+15u\cos u-15\sin u}{48}.
 \end{aligned}
\tag{0.4}
\]
Let
\[
 S:=\{u\in\mathbb R\setminus\{0\}:\ \sin u=u\cos u\}
   =\{u\in\mathbb R\setminus\{0\}:\ \tan u=u\}.
\tag{0.5}
\]
On \(S\) one has \(\cos u\ne0\), \(u\ne0\), and by (0.4)
\[
 b_1(u)=0,\qquad b_2(u)=-\frac{u^3\cos u}{8}\ne0,\qquad
 b_3(u)=\frac{5u^3\cos u}{48}\ne0.
\tag{0.6}
\]
For \(\gamma\in(0,\infty)\setminus\mathbb Z_{\ge0}\) define
\[
 C_d(\gamma):=\frac{2^{2\gamma}\,\Gamma(\frac d2+\gamma)}
 {\pi^{d/2}\,\Gamma(-\gamma)} .
\tag{0.7}
\]
For \(d=1\) and \(\gamma=s\) this is \(-A_{d,s}\), with the constant
\(A_{d,s}=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}\) of the archived massless
theorem.

For \(u=t\mu\), define
\[
 k=k(s,u):=
 \begin{cases}
 1,&u\notin S,\\
 2,&u\in S\ \text{and}\ s\ne\frac12,\\
 3,&u\in S\ \text{and}\ s=\frac12.
 \end{cases}
\tag{0.8}
\]
In all three cases \(sk\notin\mathbb Z_{\ge0}\).

> **Theorem 1 (massive spacelike tail).**
> Let \(d\ge1\), \(0<s<1\), \(\kappa>0\), \(\mu>0\), and \(t\ne0\). Fix \(t\) and let
> \(|x|\to\infty\). Then
> \[
> \boxed{\;
> L_s(t,x)=
> C_d(sk)\;b_k(u)\;\frac{\kappa^{(2-2s)k}}{\mu^{2k+1}}\;
> |x|^{-d-2sk}\,\bigl(1+o(1)\bigr)
> \;}
> \tag{0.9}
> \]
> with \(u=t\mu\), \(b_k\) from (0.3)--(0.4), \(C_d\) from (0.7), and \(k\) from (0.8).
> In particular the leading coefficient is nonzero. Consequently
> \[
> [\phi(t,x),\phi(0,0)]
> =-2i\,C_d(sk)\,b_k(u)\,
> \frac{\kappa^{(2-2s)k}}{\mu^{2k+1}}\,
> |x|^{-d-2sk}\,\bigl(1+o(1)\bigr).
> \tag{0.10}
> \]

The three cases can be written out using (0.4), (0.6):

* **Generic case \(u\notin S\):**
  \[
  \boxed{\;
  L_s(t,x)=
  \frac{A_{d,s}\,\kappa^{\,2-2s}}{2\mu^3}
  \bigl(\sin u-u\cos u\bigr)\,
  |x|^{-d-2s}\,\bigl(1+o(1)\bigr),
  \;}
  \tag{0.11}
  \]
  where \(A_{d,s}=\frac{2^{2s}s\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)}>0\).

* **Exceptional case \(u\in S\), \(s\ne\frac12\):**
  \[
  \boxed{\;
  L_s(t,x)=
  -\,\frac{2^{4s}\Gamma(\frac d2+2s)}
     {\pi^{d/2}\Gamma(-2s)}\,
  \frac{u^3\cos u}{8}\,
  \frac{\kappa^{\,4-4s}}{\mu^5}\,
  |x|^{-d-4s}\,\bigl(1+o(1)\bigr).
  \;}
  \tag{0.12}
  \]

* **Resonant exceptional case \(u\in S\), \(s=\frac12\):**
  \[
  \boxed{\;
  L_{1/2}(t,x)=
  \frac{2^{3}\Gamma(\frac d2+\frac32)}
       {\pi^{d/2}\Gamma(-\frac32)}\,
  \frac{5u^3\cos u}{48}\,
  \frac{\kappa^{3}}{\mu^{7}}\,
  |x|^{-d-3}\,\bigl(1+o(1)\bigr).
  \;}
  \tag{0.13}
  \]

> **Corollary 1 (structure of the exceptional set).** The set \(S\) is discrete and
> symmetric. For every integer \(n\ge1\) there is exactly one root \(u_n\in(n\pi,n\pi+\frac\pi2)\)
> of \(\tan u=u\), and \(S=\{\pm u_n:n\ge1\}\). Thus for fixed \(\mu>0\) the exceptional
> times are \(t=\pm u_n/\mu\); the generic formula (0.11) applies at all other \(t\ne0\).
> The first positive exceptional time at \(\mu=1\) is \(u_1=4.493409457909064\ldots\).

> **Corollary 2 (massless reduction).** Let \(\mu\downarrow0\) with \(t\ne0\) fixed in (0.11).
> Since \(\frac{\sin u-u\cos u}{2\mu^3}=\frac{t^3}{6}+O(\mu^2t^5)\),
> \[
> L_s(t,x)\longrightarrow
> \frac{A_{d,s}}{6}\,\kappa^{\,2-2s}t^3\,|x|^{-d-2s},
> \]
> which is exactly the archived massless tail of `swarm_smy45encj_m2`, Theorem
> "Exact spacelike tail in the massless case".

> **Corollary 3 (order jump at exceptional times).** At a generic time the tail is
> \(O(|x|^{-d-2s})\). At an exceptional time \(u\in S\) the \(k=1\) coefficient vanishes, and
> the leading tail jumps to order \(O(|x|^{-d-4s})\); at the resonance \(s=\frac12\) the
> \(k=2\) power is \(|p|^2\), whose Fourier transform is local, so the first nonlocal term is
> \(k=3\) and the tail has order \(O(|x|^{-d-3})\).

---

## 1. Imported setup, conventions, and separation of material

### 1.1 Imported classical and archived inputs

1. **The model and its commutator.** From Volume I, Part II (`swarm_smy45encj_m2`,
   eqs. (2.1)--(2.8) and Theorem "Microcausality fails"): the dispersions
   \(\omega_s(p)=\sqrt{\kappa^{2-2s}|p|^{2s}+\mu^2}\) and the sine kernel \(L_s\) of (0.1)
   satisfy \([\phi(t,x),\phi(0,0)]=-2iL_s(t,x)\), with the integral understood
   distributionally. We use this as the definition; the present report analyzes its
   large-\(|x|\) asymptotics for \(\mu>0\).

2. **The archived massless tail.** From the same report, Theorem "Exact spacelike tail in
   the massless case": for \(\mu=0\), \(0<s<1\), \(t\ne0\),
   \[
   L_s(t,x)=\frac{A_{d,s}}{6}\kappa^{2-2s}t^3|x|^{-d-2s}(1+o(1)),
   \qquad
   A_{d,s}=\frac{2^{2s}s\Gamma(\frac d2+s)}{\pi^{d/2}\Gamma(1-s)}>0.
   \tag{1.1}
   \]
   This is used only as a consistency check in Corollary 2 and is not re-proved here.

3. **Fourier transforms of homogeneous distributions.** For \(\gamma\in\mathbb C\) with
   \(\operatorname{Re}\gamma>0\) and \(\gamma\notin\mathbb Z_{\ge0}\),
   \[
   \int_{\mathbb R^d}\frac{d^dp}{(2\pi)^d}\,e^{ip\cdot x}|p|^{2\gamma}
   =\frac{2^{2\gamma}\Gamma(\frac d2+\gamma)}
     {\pi^{d/2}\Gamma(-\gamma)}\,|x|^{-d-2\gamma}
   \qquad(x\ne0),
   \tag{1.2}
   \]
   by analytic continuation of the Gaussian/Gamma integral; at
   \(\gamma\in\mathbb Z_{\ge0}\), \(|p|^{2\gamma}\) is a polynomial and its inverse
   Fourier transform is supported at \(x=0\). Formula (1.2) is classical and already
   appears as (A.3) in Part II; it is recalled here with its normalization only.

### 1.2 New material

Everything in §2 (the Taylor structure (0.4), the vanishing pattern on \(S\), the Fourier
tail lemma with the explicit remainder argument) and Theorem 1 with its corollaries is
proved here. In particular the \(\mu>0\) classification (0.8), the constants in (0.9),
(0.11)--(0.13), and the resonance bookkeeping at \(s=\frac12\) are new relative to the
archive.

---

## 2. Proof of Theorem 1

### 2.1 Taylor expansion in the fractional variable

Set \(a=\kappa^{2-2s}>0\). Since
\[
 \omega_s(p)=\mu\sqrt{1+y},\qquad y:=\frac{a}{\mu^2}|p|^{2s},
\tag{2.1}
\]
with the positive square root for \(p\in\mathbb R^d\), we have
\[
 \frac{\sin\bigl(t\omega_s(p)\bigr)}{\omega_s(p)}
 =\frac1\mu\,\frac{\sin\bigl(u\sqrt{1+y}\bigr)}{\sqrt{1+y}}
 =\frac1\mu\,G_u(y),
 \qquad u=t\mu,
\tag{2.2}
\]
where \(G_u\) is the entire function (0.3). Indeed, \(\sin z/z\) is an entire even
function of \(z\), so \(y\mapsto \sin(u\sqrt{1+y})/\sqrt{1+y}\), being a power series in
\(u^2(1+y)\), is entire in \(y\).

Differentiating (0.3) at \(y=0\) (equivalently expanding in powers of \(y\)) gives
\[
 \begin{aligned}
 G_u(0)&=\sin u,\\
 G_u'(0)&=\frac{u\cos u-\sin u}{2},\\
 G_u''(0)&=\frac{3(\sin u-u\cos u)-u^2\sin u}{4}
   \quad\Longrightarrow\quad b_2=\frac{G_u''(0)}2,\\
 G_u'''(0)&=\frac{-u^3\cos u+6u^2\sin u+15u\cos u-15\sin u}{8}
   \quad\Longrightarrow\quad b_3=\frac{G_u'''(0)}6,
 \end{aligned}
\tag{2.3}
\]
which is (0.4). At a point \(u\in S\) we have \(\sin u=u\cos u\) with \(u\ne0\). If
\(\cos u=0\), this identity would give \(\sin u=0\), impossible; hence \(\cos u\ne0\).
Substituting \(\sin u=u\cos u\) in (0.4) gives
\[
 b_1(u)=0,\qquad
 b_2(u)=-\frac{u^3\cos u}{8},\qquad
 b_3(u)=\frac{5u^3\cos u}{48},
\tag{2.4}
\]
which is (0.6); both \(b_2,b_3\ne0\) because \(u\ne0\) and \(\cos u\ne0\).

Define the Taylor coefficients \(c_k\) of \(F_t\) by
\[
 F_t(z):=\frac{\sin\bigl(t\sqrt{\mu^2+a z}\bigr)}{\sqrt{\mu^2+a z}}
 =\sum_{k=0}^\infty c_k z^k,
\tag{2.5}
\]
so that by (2.1)--(2.2)
\[
 \frac{\sin\bigl(t\omega_s(p)\bigr)}{\omega_s(p)}
 =F_t\bigl(|p|^{2s}\bigr)
 =\sum_{k=0}^\infty c_k\,|p|^{2sk},
 \qquad
 c_k=\frac{b_k(u)\,a^k}{\mu^{2k+1}}
\tag{2.6}
\]
for \(|p|\) in a neighbourhood of \(0\) (in fact the expansion is in the entire variable
\(y=|p|^{2s}\), but the series in \(|p|\) need not converge for all \(p\); see §2.2).

### 2.2 Fourier tail lemma

We isolate the analytic fact that converts (2.6) into an asymptotic expansion.

**Lemma 1 (polyhomogeneous Fourier tail).** Let \(d\ge1\), \(0<s<1\), \(a>0\),
\(\mu>0\), \(t\ne0\), and put \(g(p)=F_t(a|p|^{2s})\) as in (2.5)--(2.6), with
coefficients \(c_k\). Assume \(g\) is smooth on \(\mathbb R^d\setminus\{0\}\) and, as
\(|p|\to\infty\), for every multi-index \(\alpha\)
\[
 |\partial_p^\alpha g(p)|\le C_\alpha\,|p|^{-s-|\alpha|(1-s)}.
\tag{2.7}
\]
Let \(K\ge1\) be the smallest integer with \(c_K\ne0\) and \(sK\notin\mathbb Z_{\ge0}\).
Then
\[
 \int_{\mathbb R^d}\frac{d^dp}{(2\pi)^d}\,
 e^{ip\cdot x}g(p)
 =c_K\,C_d(sK)\,|x|^{-d-2sK}\bigl(1+o(1)\bigr),
 \qquad |x|\to\infty .
\tag{2.8}
\]
Moreover, if \(g\) is a finite linear combination of terms \(|p|^{2\gamma_j}\) plus a
remainder of higher order at \(0\), the same conclusion holds with the smallest
non-integer \(\gamma_j\) carrying a nonzero coefficient.

**Proof.** Choose \(\chi\in C_c^\infty(\mathbb R^d)\) with \(\chi=1\) near \(0\), and write
\(g=\chi g+(1-\chi)g\).

*High-frequency piece.* Put \(h:=(1-\chi)g\). From (2.7), all derivatives of \(h\) of order
\(2M\) decay as \(|p|^{-s-2M(1-s)}\) at infinity. Choosing \(M\) so large that
\(d-1-s-2M(1-s)<-1\), all derivatives of \(h\) of order \(2M\) are in \(L^1(\mathbb R^d)\).
In particular \(\Delta^M h\in L^1(\mathbb R^d)\). Hence
\[
 |x|^{2M}\bigl|\mathcal F^{-1}h(x)\bigr|
 =\bigl|\mathcal F^{-1}(\Delta^M h)(x)\bigr|
 \le\|\Delta^M h\|_{L^1},
\tag{2.9}
\]
so \(\mathcal F^{-1}h(x)=O(|x|^{-2M})\) decays faster than any prescribed power.

*Principal terms.* Fix \(N>K\) so large that \(2s(N+1)>2M_0+1\), where \(M_0\) will be chosen
below. On the support of \(\chi\), Taylor's formula for the entire function \(F_t\) gives
\[
 \chi(p)g(p)
 =\sum_{k=0}^{N}c_k\,\chi(p)|p|^{2sk}+\chi(p)R_N(p),
 \qquad R_N(p)=O(|p|^{2s(N+1)}\to0\ \text{as }p\to0).
\tag{2.10}
\]
For each \(k\),
\[
 \chi(p)|p|^{2sk}=|p|^{2sk}-(1-\chi(p))|p|^{2sk}.
\tag{2.11}
\]
The second term is smooth on \(\mathbb R^d\), zero near \(0\), and has polynomial growth
\(O(|p|^{2sk})\) at infinity. For \(M\) sufficiently large, its Laplacian power
\(\Delta^M[(1-\chi)|p|^{2sk}]\) is in \(L^1\), so by the same Fourier argument as (2.9)
its inverse Fourier transform decays faster than any prescribed power. Therefore, for
every fixed \(M\),
\[
 \mathcal F^{-1}\bigl(\chi|\cdot|^{2sk}\bigr)(x)
 =\mathcal F^{-1}\bigl(|\cdot|^{2sk}\bigr)(x)+O(|x|^{-2M}).
\tag{2.12}
\]
If \(sk\notin\mathbb Z_{\ge0}\), the first term on the right is \(C_d(sk)|x|^{-d-2sk}\)
by (1.2). If \(sk\in\mathbb Z_{\ge0}\), it is supported at \(x=0\) and vanishes for
\(x\ne0\).

*Remainder.* By construction \(R_N(p)=O(|p|^{2s(N+1)})\) at the origin, so \(\chi R_N\) is
compactly supported and \(C^{2M_0}\) if \(2s(N+1)>2M_0+1\). Choosing \(M_0\) with
\(2M_0>d+2sK\), we get \(\Delta^{M_0}(\chi R_N)\in L^1\), hence
\[
 \mathcal F^{-1}(\chi R_N)(x)=O(|x|^{-2M_0})=o\bigl(|x|^{-d-2sK}\bigr).
\tag{2.13}
\]
Collecting (2.9)--(2.13): every index \(k<K\) with \(c_k\ne0\) has \(sk\in\mathbb Z_{\ge0}\)
and contributes only a distribution supported at \(x=0\) (zero for \(x\ne0\)); every index
\(k>K\) has \(sk>sK\) and contributes \(O(|x|^{-d-2sk})=o(|x|^{-d-2sK})\) (or a local
term). The unique term of order \(|x|^{-d-2sK}\) is \(k=K\), with the stated coefficient.
This proves (2.8). The last assertion is the same argument with a finite expansion. \(\square\)

### 2.3 Verification of the derivative bound (2.7)

For \(r=|p|\) large,
\[
 g(p)=\frac{\sin\bigl(t\sqrt{\mu^2+a r^{2s}}\bigr)}
           {\sqrt{\mu^2+a r^{2s}}},
 \qquad a=\kappa^{2-2s}.
\tag{2.14}
\]
The phase \(\varphi(r)=t\sqrt{\mu^2+a r^{2s}}\) has
\[
 \varphi'(r)=t\,\frac{a s r^{2s-1}}{\sqrt{\mu^2+a r^{2s}}}
 =O\bigl(r^{s-1}\bigr),
\tag{2.15}
\]
and higher radial derivatives satisfy \(|\varphi^{(j)}(r)|\le C r^{s-j}\). The amplitude
\(A(r)=(\mu^2+a r^{2s})^{-1/2}=O(r^{-s})\) has \(|A^{(j)}(r)|\le C r^{-s-j}\). Each
derivative \(\partial_p\) is a combination of a radial derivative \(\partial_r\) and an
angular factor \(1/r\); differentiating \(\sin\varphi\) or \(\cos\varphi\) a total of
\(|\alpha|\) times therefore produces terms bounded by a constant times
\[
 r^{-s-|\alpha|(1-s)}
\tag{2.16}
\]
(the worst choice is to apply all derivatives to the oscillatory phase, giving
\((r^{s-1})^{|\alpha|}\); derivatives hitting the amplitudes or angular factors give
faster decay because \(s<1\)). This proves (2.7).

### 2.4 Applying the lemma

By (2.6), \(c_k\ne0\) exactly when \(b_k(u)\ne0\). We determine the smallest \(k\ge1\)
with \(b_k(u)\ne0\) and \(sk\notin\mathbb Z_{\ge0}\):

* If \(u\notin S\), then \(b_1(u)\ne0\) by (0.5) and (0.4). Since \(0<s<1\), \(s\notin
  \mathbb Z_{\ge0}\), so \(k=1\).

* Let \(u\in S\). Then \(b_1(u)=0\) and \(b_2(u)\ne0\) by (2.4).
  - If \(s\ne\frac12\), then \(2s\in(0,2)\setminus\{1\}\), hence \(2s\notin\mathbb
    Z_{\ge0}\), so \(k=2\).
  - If \(s=\frac12\), then \(s\cdot2=1\in\mathbb Z_{\ge0}\), so the \(k=2\) term
    \(c_2|p|^2\) is a polynomial whose Fourier transform is supported at \(x=0\). By
    (2.4), \(b_3(u)\ne0\), and \(3s=\frac32\notin\mathbb Z_{\ge0}\), so \(k=3\).

Thus \(k=k(s,u)\) is exactly (0.8). Substituting \(c_k=b_k(u)a^k/\mu^{2k+1}\) with
\(a=\kappa^{2-2s}\) into (2.8) gives (0.9). Formula (0.10) follows from
\([\phi(t,x),\phi(0,0)]=-2iL_s(t,x)\).

Finally, in the generic case \(k=1\), (0.9) reads
\[
 L_s(t,x)=C_d(s)\,\frac{u\cos u-\sin u}{2}\,
 \frac{\kappa^{2-2s}}{\mu^3}\,|x|^{-d-2s}(1+o(1)).
\tag{2.17}
\]
Since \(C_d(s)=-A_{d,s}\) and \((u\cos u-\sin u)=-(\sin u-u\cos u)\), this is (0.11).
In the two exceptional cases substitution of (2.4) gives (0.12) and (0.13). \(\square\)

---

## 3. Proof of the corollaries

### 3.1 Corollary 1: roots of \(\tan u=u\)

On each interval \(I_n=(n\pi,n\pi+\frac\pi2)\), \(n\ge1\), the function
\(h(u)=\tan u-u\) satisfies \(h'(u)=\tan^2 u>0\) except at \(u=n\pi\) (where
\(\tan=0\)) so \(h\) is strictly increasing on \(I_n\). As \(u\downarrow n\pi\),
\(h(u)\to -n\pi<0\), while as \(u\uparrow n\pi+\frac\pi2\), \(\tan u\to+\infty\) and
\(h(u)\to+\infty\). Hence a unique root \(u_n\in I_n\). On the negative half-line the roots
are \(-u_n\) by oddness of \(\tan u-u\). There are no roots in \((n\pi+\frac\pi2,(n+1)\pi)\)
because there \(\tan u<0<u\) for \(u>0\). Thus
\(S=\{\pm u_n:n\ge1\}\). The numerical value
\(u_1=4.4934094579090641753\ldots\) is checked in `verify.py`. \(\square\)

### 3.2 Corollary 2: massless limit

In (0.11), put \(u=t\mu\). Expanding the analytic numerator,
\[
 \sin u-u\cos u
 =\left(u-\frac{u^3}{6}+\frac{u^5}{120}-\cdots\right)
  -u\left(1-\frac{u^2}{2}+\frac{u^4}{24}-\cdots\right)
 =\frac{u^3}{3}-\frac{u^5}{30}+\cdots .
\tag{3.1}
\]
Hence
\[
 \frac{\sin u-u\cos u}{2\mu^3}
 =\frac{t^3}{6}+O(\mu^2t^5),
\tag{3.2}
\]
and (0.11) reduces to (1.1). \(\square\)

### 3.3 Corollary 3

The order jump is immediate from (0.8) and (0.9): generic \(k=1\) gives
\(|x|^{-d-2s}\); at \(u\in S\) with \(s\ne\frac12\), \(k=2\) gives \(|x|^{-d-4s}\); at
\(u\in S\) with \(s=\frac12\), the \(k=2\) exponent is \(|p|^2\), whose inverse Fourier
transform is \(-\Delta\delta_0\), supported at \(x=0\), so the first nonlocal term is
\(k=3\) with exponent \(|x|^{-d-3}\). \(\square\)

---

## 4. What is proved, what is imported, and what is not claimed

**Proved here.**
1. The exact \(\mu>0\) leading spacelike tail (Theorem 1, formula (0.9)) for all \(d\ge1\),
   \(0<s<1\), \(\kappa>0\), \(\mu>0\), \(t\ne0\), with explicit constants and the complete
   classification (0.8) of generic, exceptional (\(\tan u=u\)), and resonant
   (\(s=\frac12\)) cases.
2. The explicit three-case formulas (0.11)--(0.13) and the commutator tail (0.10).
3. The structure of the exceptional set (Corollary 1), the exact reduction to the
   archived massless tail as \(\mu\downarrow0\) (Corollary 2), and the order jump
   (Corollary 3).

**Imported/classical (not new).** The definition of the fractional Klein--Gordon model,
the dispersion \(\omega_s\), the identification \([\phi,\phi]=-2iL_s\), and the archived
massless tail formula (1.1) from `swarm_smy45encj_m2`; the Fourier transform of
homogeneous distributions (1.2); standard entire-function Taylor calculus and the
elementary root count for \(\tan u=u\).

**Not claimed.**
- No claim of literature priority; no claim that the full asymptotic series beyond the
  leading term is new (the same Taylor expansion gives all higher powers, with possible
  skipping of integer \(sk\)).
- No analysis of the cosine kernel \(K_s(t,x)\) or of the Dirac trace kernel; the open
  limitation addressed is the sine kernel/commutator tail stated in Part II.
- No claim at \(\mu=0\) beyond the archived theorem; no claim at \(s=0\) or \(s=1\), where
  the model degenerates (at \(s=1\) the tail is supported on the light cone).
- No claim about \(t=0\) (the commutator vanishes identically there).
- Numerical checks corroborate the analytic proof; they are not used as proofs.

---

## 5. Deterministic verification

`verify.py` (Python 3, SymPy and mpmath at 100 decimal digits) performs 27 checks and
writes `verify_output.txt` ending in `ALL CHECKS PASSED`:

1. symbolic Taylor coefficients \(b_0,\dots,b_3\) of
   \(G_u(y)=\sin(u\sqrt{1+y})/\sqrt{1+y}\);
2. symbolic identities at \(\sin u=u\cos u\): \(b_1=0\),
   \(b_2=-u^3\cos u/8\), \(b_3=5u^3\cos u/48\);
3. high-precision location of the first positive root \(u_1\) of \(\tan u=u\), and
   nonvanishing of \(\cos u_1,b_2(u_1),b_3(u_1)\);
4. the identity \(C_d(s)=-A_{d,s}\) for \(d=1,\dots,5\) and several \(s\), and the
   massless limit \((\sin u-u\cos u)/(2\mu^3)\to t^3/6\);
5. existence of a root of \(\tan u=u\) in \((n\pi,n\pi+\pi/2)\) for \(n=1,2,3\);
6. independent exact evaluation of \(L_{1/2}(t,x)\) in \(d=1\) by Fresnel/erfc formulas,
   and convergence of the ratio \(L_{1/2}(t,x)/[\text{asymptotic coefficient}\cdot
   |x|^{-d-2sk}]\) to \(1\) at generic \(t=1.5\), at the exceptional time \(t=u_1\), and at
   an exceptional time with \(\kappa=1.6,\mu=1.3\);
7. resonance bookkeeping: \(2s\notin\mathbb Z\) for \(s\ne\frac12\), and for \(s=\frac12\)
   the first noninteger exponent among \(k=1,2,3\) is \(k=3\);
8. generic behaviour at \(u=n\pi\) (\(b_1\ne0\)) for \(n=1,2\).
