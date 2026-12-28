# Sharp finite-propagation criterion for passive memory kernels in the linearised relativistic sound sector

**Member m2, swarm smy59d7ve, direction d3.**  
**Follow-up to `results/relativistic_mechanics_findings_ii/swarm_smy587bzq_m2` (shear sector) and Part VII of `results/relativistic_mechanics_findings.tex` (sound sector).**

## Result in one paragraph

Consider the linearised longitudinal (sound) sector of a relativistic viscous fluid,
\[
\partial_t\,\delta\varepsilon+w\,\partial_x v=0,\qquad
w\,\partial_t v+\partial_x(c_s^2\,\delta\varepsilon)+\partial_x\Pi=0,\qquad
\Pi(t,x)=-(G*\partial_x v)(t,x),
\tag{L1}
\]
where \(w>0\), \(c_s>0\), and \(G\) is a real causal relaxation kernel whose Laplace transform \(\widehat G\) is strictly passive (holomorphic on \(\mathbb C_+\), real-symmetric, nonzero, and \(\operatorname{Re}\widehat G(s)>0\) for \(\operatorname{Re}s>0\)). Let
\[
Y(s):=\frac1{\widehat G(s)}=\lambda s+Z(s),\qquad \lambda\ge0,\quad \operatorname{Re}Z(s)\ge0\ \ (\operatorname{Re}s>0),
\tag{L2}
\]
be the Herglotz decomposition of the archived shear report (Lemma 1 of `smy587bzq/m2`), and put
\[
M:=\begin{cases}1/\lambda,&\lambda>0,\\[1mm]+\infty,&\lambda=0.\end{cases}
\tag{L3}
\]
Then \(M=\lim_{\sigma\to+\infty}\sigma\widehat G(\sigma)\in(0,+\infty]\), and for the causal fundamental solution of (L1) with \(v(0,x)=\delta(x)\), \(\delta\varepsilon(0,x)=0\) and zero stress prehistory:

1. **Finite speed.** If \(0<M<+\infty\), the exact sound propagation speed is
   \[
   v_L:=\sqrt{c_s^2+\frac{M}{w}}.
   \tag{L4}
   \]
   For every \(x\ne0\), each of the distributions \(v(\cdot,x)\), \(\delta\varepsilon(\cdot,x)\), \(\Pi(\cdot,x)\) is supported in \([\,|x|/v_L,\infty)\). Moreover this speed is exact: for every \(0<C<v_L\) and every \(x\ne0\), none of these three distributions is supported in \([\,|x|/C,\infty)\).
2. **No finite speed.** If \(M=+\infty\) (equivalently \(\lambda=0\)), then for every \(C>0\) and every \(x\ne0\), none of \(v(\cdot,x)\), \(\delta\varepsilon(\cdot,x)\), \(\Pi(\cdot,x)\) is supported in \([\,|x|/C,\infty)\).

Thus the sharp shear-sector criterion of `smy587bzq/m2` extends unchanged, with the exact speed shifted from \(\sqrt{M/w}\) to \(\sqrt{c_s^2+M/w}\), to the longitudinal acoustic sector for every strictly passive kernel, including non-power and log-periodic high-frequency behaviour. In particular, within the passive class there is no kernel with finite shear speed and infinite sound speed, or conversely.

---

## 1. Setting and archived inputs

Units have \(c=1\); the linearised equations and the longitudinal relaxation law are those of Part VII of the volume, equations (1.5), and the causal memory convention \(\widehat f(s)=\int_0^\infty e^{-st}f(t)\,dt\) for \(\operatorname{Re}s>0\). We consider the Cauchy problem for (L1) with
\[
v(0,x)=\delta(x),\qquad \delta\varepsilon(0,x)=0,\qquad \Pi(0,x)=0
\tag{1.1}
\]
(zero prehistory). The constitutive law is the causal convolution \(\Pi=-G*\partial_xv\).

**Passivity.** As in `smy587bzq/m2`, \(\widehat G\) is called strictly passive if it is holomorphic on \(\mathbb C_+=\{\operatorname{Re}s>0\}\), real-symmetric (\(\widehat G(\bar s)=\overline{\widehat G(s)}\)), never zero, and
\[
\operatorname{Re}\widehat G(s)>0\qquad(\operatorname{Re}s>0).
\tag{1.2}
\]
Then \(Y=1/\widehat G\) also has positive real part and is holomorphic and nonzero on \(\mathbb C_+\). We use verbatim the following archived input.

**Archived Herglotz lemma** (Lemma 1 of `smy587bzq/m2`). There exist \(\lambda\ge0\) and a holomorphic function \(Z\) on \(\mathbb C_+\) with
\[
Y(s)=\lambda s+Z(s),\qquad \operatorname{Re}Z(s)\ge0,\qquad Z(\bar s)=\overline{Z(s)},\qquad Z(\sigma)\in\mathbb R_{\ge0}\ (\sigma>0),
\tag{1.3}
\]
such that along the positive real axis, for \(\sigma\to+\infty\),
\[
\lambda=\lim_{\sigma\to+\infty}\frac{Y(\sigma)}{\sigma},\qquad Z(\sigma)=o(\sigma),\qquad 0\le Z(\sigma)\le \sigma\,\mu(\mathbb T)<\infty,
\tag{1.4}
\]
and for every \(\varepsilon>0\) there is \(C_\varepsilon>0\) with
\[
|Z(s)|\le C_\varepsilon(1+|s|)^2\qquad(\operatorname{Re}s\ge\varepsilon).
\tag{1.5}
\]
If \(\lambda=0\) and \(Y\not\equiv0\), then \(Z(\sigma)\ge \mu(\mathbb T)/\sigma\) for \(\sigma\ge1\) with \(\mu(\mathbb T)>0\). Consequently
\[
M:=\lim_{\sigma\to+\infty}\sigma\widehat G(\sigma)=\begin{cases}1/\lambda,&\lambda>0,\\[1mm]+\infty,&\lambda=0,\end{cases}
\tag{1.6}
\]
and, when \(\lambda=0\), \(Z(\sigma)=o(\sigma)\) and \(Z(\sigma)\ge \mu(\mathbb T)/\sigma\) imply
\[
A(\sigma):=c_s^2+\frac{\sigma}{w}\widehat G(\sigma)\longrightarrow+\infty
\quad\text{and}\quad
c_s^2+\frac1{w\mu(\mathbb T)}\le A(\sigma)\le c_s^2+\frac{\sigma^2}{w\mu(\mathbb T)}.
\tag{1.7}
\]
(Here \(A\) is defined below.) These consequences are direct substitutions in (1.4); no archived fractional-order theorem is re-proved.

**Sound resolvent.** Put
\[
A(s):=c_s^2+\frac{s}{w}\,\widehat G(s),\qquad
B(s):=\sqrt{A(s)},\qquad
q(s):=\frac{s}{B(s)},
\tag{1.8}
\]
with branches to be justified below. Laplace transformation in \(t\) and Fourier transformation in \(x\) (\(e^{st+ikx}\), \(\partial_t\mapsto s\), \(\partial_x\mapsto ik\)) of (L1) with (1.1) gives
\[
s\,\widehat{\delta\varepsilon}+w\,ik\,\widehat v=0,\qquad
w(s\widehat v-1)+c_s^2\,ik\,\widehat{\delta\varepsilon}+ik\,\widehat\Pi=0,\qquad
\widehat\Pi=-\widehat G(s)\,ik\,\widehat v,
\tag{1.9}
\]
hence
\[
\widehat v(s,k)=\frac{s}{s^2+A(s)k^2},\qquad
\widehat{\delta\varepsilon}(s,k)=-\frac{w\,ik}{s}\,\widehat v(s,k),\qquad
\widehat\Pi(s,k)=-\widehat G(s)\,ik\,\widehat v(s,k).
\tag{1.10}
\]
For real \(s=\sigma>0\) we have \(A(\sigma)>0\), and Fourier inversion in \(k\) gives
\[
\int_{\mathbb R}\frac{e^{ikx}}{2\pi}\,\frac{s}{s^2+Ak^2}\,dk
=\frac{1}{2B}e^{-|x|s/B}\qquad(A>0,\ B>0,\ \operatorname{Re}(s/B)>0).
\tag{1.11}
\]
The function on the right will be continued holomorphically to \(\mathbb C_+\) after proving the needed positivity.

---

## 2. A new complex inequality

**Lemma 1 (sound square-root inequality).** Let \(a,b\in\mathbb C\) with \(\operatorname{Re}a\ge0\), \(\operatorname{Re}b>0\), and let \(0<\kappa<1\). Put
\[
D:=1-\kappa\frac{a}{a+b}.
\tag{2.1}
\]
Then \(D\notin(-\infty,0]\) and, if \(B\in\mathbb C\) is the square root of \(D\) with \(\operatorname{Re}B>0\), one has
\[
\operatorname{Re}\!\left[b\left(\frac1B-1\right)\right]\ge0.
\tag{2.2}
\]
Equality holds if and only if \(a=0\) (in which case \(B=1\)).

**Proof.** Since \(\operatorname{Re}(a+b)\ge\operatorname{Re}b>0\), \(a+b\ne0\). Suppose \(D=-r\le0\) for some real \(r\ge0\). Then \(a/(a+b)=(1+r)/\kappa=:t\), so \(t\ge1/\kappa>1\) and \(a=t(a+b)\), hence
\[
a=\frac{t}{1-t}\,b.
\]
Because \(t>1\) and \(b\ne0\), \(\operatorname{Re}a=\frac{t}{1-t}\operatorname{Re}b<0\), a contradiction. Thus \(D\notin(-\infty,0]\), and the square root \(B=p+iq\) with \(\operatorname{Re}B=p>0\) exists. Let \(h:=1-\kappa\in(0,1)\).

From \(B^2=D\), write
\[
B^2(a+b)=b+ha
\quad\Longrightarrow\quad
\frac{a}{b}=\frac{1-B^2}{B^2-h}=:\omega=A_\omega+iC_\omega.
\tag{2.3}
\]
(The denominator cannot vanish: \(B^2=h\) would give \(b(1-B^2)=0\), impossible.) Since \(\operatorname{Re}b>0\), write \(b=\rho(1+it)\) with \(\rho>0\) and \(t\in\mathbb R\). The hypothesis \(\operatorname{Re}a\ge0\) is
\[
\rho\,\operatorname{Re}\bigl((1+it)(A_\omega+iC_\omega)\bigr)=\rho(A_\omega-C_\omega t)\ge0.
\tag{2.4}
\]
On the other hand
\[
\left(\frac1B-1\right)=\frac{p-iq-(p^2+q^2)}{p^2+q^2},
\]
so
\[
\operatorname{Re}\!\left[b\left(\frac1B-1\right)\right]
=\rho\,\frac{p+qt-(p^2+q^2)}{p^2+q^2}.
\tag{2.5}
\]
Thus (2.2) is equivalent to \(p+qt\ge p^2+q^2\).

It remains to check this implication under (2.4). Set \(z=B^2=(p^2-q^2)+2ipq\). Direct simplification gives
\[
C_\omega=\frac{2pq(h-1)}{|B^2-h|^2}=-\frac{2pq\kappa}{|B^2-h|^2},
\qquad
|B^2-h|^2=(p^2+q^2)^2-2h(p^2-q^2)+h^2>0,
\tag{2.6}
\]
and
\[
qA_\omega-C_\omega(p^2+q^2-p)
=-\,\frac{q\,\bigl((p-1)^2+q^2\bigr)\,\bigl(2hp+h+p^2+q^2\bigr)}{|B^2-h|^2}.
\tag{2.7}
\]
Every factor in the numerator of (2.7), apart from \(q\), is nonnegative and the last one is strictly positive; moreover \((p-1)^2+q^2=0\) only when \(p=1,q=0\).

We distinguish signs. If \(q=0\), then \(C_\omega=0\), (2.4) says \(A_\omega\ge0\), i.e. \((1-p^2)/(p^2-h)\ge0\). If \(p>1\), then \(p^2-h>0\) and \(1-p^2<0\), contradiction; hence \(0<p\le1\) and \(p\ge p^2\), which is \(p+qt\ge p^2+q^2\). If \(q>0\), then \(C_\omega<0\), and (2.4) implies \(t\ge A_\omega/C_\omega\). Now
\[
\frac{A_\omega}{C_\omega}-\frac{p^2+q^2-p}{q}
=\frac{qA_\omega-C_\omega(p^2+q^2-p)}{qC_\omega}>0,
\]
because the numerator is negative by (2.7) with \(q>0\) and the denominator \(qC_\omega\) is also negative. Hence \(t\ge A_\omega/C_\omega\ge(p^2+q^2-p)/q\), i.e. \(qt\ge p^2+q^2-p\). If \(q<0\), then \(C_\omega>0\), (2.4) gives \(t\le A_\omega/C_\omega\), and (2.7) gives \(qA_\omega-C_\omega(p^2+q^2-p)>0\). Therefore
\[
\frac{A_\omega}{C_\omega}-\frac{p^2+q^2-p}{q}
=\frac{qA_\omega-C_\omega(p^2+q^2-p)}{qC_\omega}<0,
\]
since \(qC_\omega<0\); hence \(t\le A_\omega/C_\omega\le(p^2+q^2-p)/q\), again equivalent to \(qt\ge p^2+q^2-p\). This proves (2.2). Equality in the \(q\ne0\) cases is impossible by (2.7); in the \(q=0\) case it forces \(p=1\), hence \(B=1\) and \(\omega=0\), i.e. \(a=0\). The converse \(a=0\Rightarrow D=1,B=1\) is immediate. \(\square\)

**Lemma 2 (the zero-linear-coefficient case).** Let \(s,Z\in\mathbb C_+\) and \(c_s,w>0\). Then
\[
\widetilde A(s):=c_s^2+\frac{s}{w\,Z(s)}\notin(-\infty,0]
\tag{2.8}
\]
and, for the square root \(\widetilde B\) with \(\operatorname{Re}\widetilde B>0\),
\[
\operatorname{Re}\frac{s}{\widetilde B(s)}>0.
\tag{2.9}
\]

**Proof.** Write \(\widetilde A=(s+c_s^2wZ)/(wZ)\). Both \(s\) and \(Z\) are in \(\mathbb C_+\), so \(s+c_s^2wZ\in\mathbb C_+\) and \(wZ\in\mathbb C_+\). If \(\widetilde A=-r\le0\), then \(s+c_s^2wZ=-rwZ\), i.e. \(s=-w(c_s^2+r)Z\), a negative real multiple of \(Z\in\mathbb C_+\), contradicting \(\operatorname{Re}s>0\). For (2.9), put \(\theta=\arg s\), \(\varphi=\arg Z\), \(\psi=\arg(s+c_s^2wZ)\), all in \((-\pi/2,\pi/2)\). Since \(s+c_s^2wZ\) is a positive linear combination of the two vectors \(s\) and \(Z\), \(\psi\) lies between \(\theta\) and \(\varphi\). Now
\[
\frac{s}{\widetilde B}=\frac{s\sqrt{wZ}}{\sqrt{s+c_s^2wZ}},
\]
where both square roots have arguments in \((-\pi/2,\pi/2)\) (because \(wZ\) and \(s+c_s^2wZ\) lie in \(\mathbb C_+\)). Its argument is
\[
\Theta=\theta+\frac{\varphi-\psi}{2}.
\]
If \(\theta\ge\varphi\), then \(\psi\in[\varphi,\theta]\) and \(\Theta\in[(\theta+\varphi)/2,\theta]\subset(-\pi/2,\pi/2)\); if \(\varphi\ge\theta\), then \(\psi\in[\theta,\varphi]\) and \(\Theta\in[\theta,(\theta+\varphi)/2]\subset(-\pi/2,\pi/2)\). Thus \(\operatorname{Re}(s/\widetilde B)>0\). \(\square\)

---

## 3. Analytic representation of the sound fundamental solution

Let \(Y=\lambda s+Z\), \(M=1/\lambda\) if \(\lambda>0\), and \(v_L=\sqrt{c_s^2+M/w}\).

### 3.1 The finite-\(M\) case \(\lambda>0\)

Set
\[
a:=M Z(s),\qquad b:=s,\qquad
\kappa:=\frac{M}{w\,v_L^2}\in(0,1),\qquad
h:=1-\kappa=\frac{c_s^2}{v_L^2}>0.
\tag{3.1}
\]
Since \(\widehat G=1/Y=1/(\lambda s+Z)=M/(s+MZ)=M/(a+b)\), we have
\[
A(s)=c_s^2+\frac{s}{w}\widehat G(s)
=c_s^2+\frac{M}{w}\frac{b}{a+b}
=v_L^2\left[\frac{c_s^2}{v_L^2}+\frac{M}{w v_L^2}\frac{b}{a+b}\right]
=v_L^2\,\frac{b+h a}{a+b}
=v_L^2 D(s),
\tag{3.2}
\]
where \(D(s)=1-\kappa a/(a+b)\) is exactly (2.1). Lemma 1 therefore shows that \(D(s)\notin(-\infty,0]\), so \(A(s)\notin(-\infty,0]\). Hence
\[
B(s):=v_L\sqrt{D(s)},\qquad \operatorname{Re}B(s)>0,
\tag{3.3}
\]
is holomorphic in \(\mathbb C_+\), and
\[
g(s):=q(s)-\frac{s}{v_L}=\frac{s}{v_L}\left(\frac1{\sqrt{D(s)}}-1\right)
\tag{3.4}
\]
satisfies, by Lemma 1 with \(a=MZ(s)\), \(\operatorname{Re}a\ge0\), \(b=s\), \(\operatorname{Re}b>0\),
\[
\operatorname{Re}g(s)\ge0\qquad(\operatorname{Re}s>0).
\tag{3.5}
\]
Consequently
\[
\operatorname{Re}q(s)=\operatorname{Re}\frac{s}{v_L}+\operatorname{Re}g(s)\ge\frac{\operatorname{Re}s}{v_L}>0.
\tag{3.6}
\]
This justifies the Fourier integral (1.11) by analytic continuation and gives the holomorphic branch on \(\mathbb C_+\).

**Polynomial bounds.** For every \(\varepsilon>0\) there are \(C_\varepsilon,c_\varepsilon>0\) such that, for \(\operatorname{Re}s\ge\varepsilon\),
\[
c_\varepsilon(1+|s|)^{-2}\le|D(s)|\le C_\varepsilon(1+|s|)^2.
\tag{3.7}
\]
Indeed, from (3.2), \(D=(b+ha)/(a+b)\) with \(a=MZ\). By the archived bound (1.5), \(|a|\le C_\varepsilon(1+|s|)^2\); also \(\operatorname{Re}(b+ha)\ge\operatorname{Re}b\ge\varepsilon\) and \(\operatorname{Re}(a+b)\ge\operatorname{Re}b\ge\varepsilon\). Therefore
\[
|D|\ge\frac{\operatorname{Re}(b+ha)}{|a+b|}
\ge\frac{\varepsilon}{|a|+|b|}
\ge\frac{\varepsilon}{C'_\varepsilon(1+|s|)^2},
\]
while the upper bound follows from
\(|D|\le(|b|+h|a|)/|a+b|\le C''_\varepsilon(1+|s|)^2/\varepsilon\).
Consequently
\[
c'_\varepsilon(1+|s|)^{-1}\le|B(s)|\le C'_\varepsilon(1+|s|),
\tag{3.8}
\]
so \(1/B(s)\) and \(1/A(s)\) are polynomially bounded on every half-plane \(\operatorname{Re}s\ge\varepsilon\).

### 3.2 The infinite-\(M\) case \(\lambda=0\)

Now \(Y=Z\), \(\operatorname{Re}Z(s)>0\) in \(\mathbb C_+\), and
\[
A(s)=c_s^2+\frac{s}{wZ(s)}=\frac{s+c_s^2wZ(s)}{wZ(s)}.
\tag{3.9}
\]
This is of the form (2.8), so \(\widetilde A=A\notin(-\infty,0]\), \(B=\sqrt A\) with \(\operatorname{Re}B>0\) is holomorphic in \(\mathbb C_+\), and Lemma 2 gives
\[
\operatorname{Re}q(s)=\operatorname{Re}\frac{s}{B(s)}>0.
\tag{3.10}
\]
From the Herglotz integral representation (as in the proof of the archived lemma), with the Cayley variable \(\chi=(s-1)/(s+1)\), for \(\operatorname{Re}s\ge\varepsilon\),
\[
\operatorname{Re}Z(s)=\int_{\mathbb T}\frac{1-|\chi|^2}{|\zeta-\chi|^2}\,d\mu(\zeta)
\ge \frac{1-|\chi|^2}{4}\,\mu(\mathbb T)
=\frac{\operatorname{Re}s}{|s+1|^2}\,\mu(\mathbb T)
\ge c_\varepsilon(1+|s|)^{-2}.
\]
Together with (1.5) this yields \(c_\varepsilon(1+|s|)^{-2}\le|Z(s)|\le C_\varepsilon(1+|s|)^2\). Writing \(A=(s+c_s^2wZ)/(wZ)\), the numerator has modulus at least \(\operatorname{Re}s\ge\varepsilon\) and the denominator has modulus at most \(C_\varepsilon(1+|s|)^2\); hence
\[
c_\varepsilon(1+|s|)^{-2}\le|A(s)|\le C_\varepsilon(1+|s|)^4,
\qquad
c_\varepsilon(1+|s|)^{-1}\le|B(s)|\le C_\varepsilon(1+|s|)^2.
\tag{3.11}
\]
Again \(1/B\) and \(1/A\) are polynomially bounded in every half-plane \(\operatorname{Re}s\ge\varepsilon\).

### 3.3 Fundamental-solution representation

For every \(x\ne0\) define
\[
\widehat v(s,x):=\frac{1}{2B(s)}\,e^{-|x|q(s)},
\qquad
\widehat{\delta\varepsilon}(s,x):=\frac{w\,\operatorname{sgn}(x)}{2A(s)}\,e^{-|x|q(s)},
\qquad
\widehat\Pi(s,x):=\frac{\operatorname{sgn}(x)\,s\,\widehat G(s)}{2A(s)}\,e^{-|x|q(s)}.
\tag{3.12}
\]
These functions are holomorphic in \(\mathbb C_+\). In the finite-\(M\) case, (3.5)–(3.6) give \(|e^{-|x|q(s)}|=e^{-|x|\operatorname{Re}q(s)}\le1\); in the infinite-\(M\) case the same follows from (3.10). The prefactors satisfy the polynomial bounds (3.8) or (3.11) (and \(\widehat G=1/Y\) is polynomially bounded in each half-plane, as follows from (1.5) and the lower bounds above). Hence \(\widehat v,\widehat{\delta\varepsilon},\widehat\Pi\) satisfy the one-sided Paley–Wiener hypothesis (Lemma 3(a) of `smy587bzq/m2`). Thus they are the Laplace transforms in \(t\) of tempered distributions supported in \([0,\infty)\).

Moreover, for real \(s=\sigma>0\), (1.11) gives
\[
\int_{\mathbb R}\frac{e^{ikx}}{2\pi}\frac{\sigma}{\sigma^2+A(\sigma)k^2}\,dk
=\frac{1}{2B(\sigma)}e^{-|x|\sigma/B(\sigma)}
=\widehat v(\sigma,x),
\]
and differentiating in \(x\) gives the other two identities in (3.12). Hence (3.12) is precisely the Laplace–Fourier transform of the causal fundamental solution of (L1) satisfying (1.1):
\[
v(t,x)=\mathcal L_s^{-1}\!\left[\frac{e^{-|x|q(s)}}{2B(s)}\right],\qquad
\delta\varepsilon(t,x)=\mathcal L_s^{-1}\!\left[\frac{w\,\operatorname{sgn}(x)e^{-|x|q(s)}}{2A(s)}\right],
\tag{3.13}
\]
and similarly for \(\Pi\). (Equivalently, after Fourier transformation in \(x\) and Laplace transformation in \(t\), (1.10) holds identically, so (L1) is satisfied distributionally and the initial data are those of (1.1).)

---

## 4. Main theorem and proof

**Theorem 1 (sharp sound-sector propagation criterion).** Let \(w>0\), \(c_s>0\), and let \(G\) be a real causal kernel with strictly passive Laplace transform \(\widehat G\). Let \(Y=\lambda s+Z\) be its Herglotz decomposition (1.3) and \(M\) as in (1.6). Then the fundamental solution of (L1)–(1.1) obeys the following dichotomy.

* **(i) Finite speed.** If \(0<M<+\infty\), set \(v_L=\sqrt{c_s^2+M/w}\). Then for every \(x\ne0\),
  \[
  \operatorname{supp}v(\cdot,x),\ \operatorname{supp}\delta\varepsilon(\cdot,x),\ \operatorname{supp}\Pi(\cdot,x)
  \subset[\,|x|/v_L,\infty),
  \tag{4.1}
  \]
  and for every \(0<C<v_L\) and every \(x\ne0\),
  \[
  \operatorname{supp}v(\cdot,x)\not\subset[\,|x|/C,\infty),\quad
  \operatorname{supp}\delta\varepsilon(\cdot,x)\not\subset[\,|x|/C,\infty),\quad
  \operatorname{supp}\Pi(\cdot,x)\not\subset[\,|x|/C,\infty).
  \tag{4.2}
  \]
* **(ii) No finite speed.** If \(M=+\infty\), then for every \(C>0\) and every \(x\ne0\), none of \(v(\cdot,x),\delta\varepsilon(\cdot,x),\Pi(\cdot,x)\) is supported in \([\,|x|/C,\infty)\).

**Proof.** All support statements are distributional in \(t\).

**(i) \(\lambda>0\).** By (3.5), \(q(s)=s/v_L+g(s)\) with \(\operatorname{Re}g(s)\ge0\). Define
\[
Q_x(s):=\frac{1}{2B(s)}e^{-|x|g(s)}.
\tag{4.3}
\]
Then \(Q_x\) is holomorphic in \(\mathbb C_+\), and by (3.8), \(Q_x\) has polynomial growth in every half-plane \(\operatorname{Re}s\ge\varepsilon\). Lemma 3(a) of `smy587bzq/m2` gives a tempered distribution \(q_x\) supported in \([0,\infty)\) with \(\widehat{q_x}=Q_x\). Since
\[
\widehat v(s,x)=e^{-s|x|/v_L}Q_x(s),
\]
uniqueness of the one-sided Laplace transform gives
\[
v(t,x)=q_x\bigl(t-|x|/v_L\bigr),
\tag{4.4}
\]
so \(\operatorname{supp}v(\cdot,x)\subset[|x|/v_L,\infty)\). The same argument with
\[
Q_x^{\varepsilon}(s):=\frac{w\,\operatorname{sgn}(x)}{2A(s)}e^{-|x|g(s)},\qquad
Q_x^{\Pi}(s):=\frac{\operatorname{sgn}(x)\,s\,\widehat G(s)}{2A(s)}e^{-|x|g(s)}
\]
(the polynomial bounds following from (3.8) and the polynomial bound on \(\widehat G\)) yields the support statements for \(\delta\varepsilon(\cdot,x)\) and \(\Pi(\cdot,x)\).

For sharpness, fix \(0<C<v_L\) and \(x\ne0\); assume for contradiction that, say, \(\operatorname{supp}v(\cdot,x)\subset[|x|/C,\infty)\). By Lemma 3(b) of `smy587bzq/m2`, there exist \(C_1,N>0\) such that for \(\sigma\ge1\),
\[
|\widehat v(\sigma,x)|\le C_1(1+\sigma)^N e^{-\sigma|x|/C}.
\tag{4.5}
\]
On the other hand, along the positive real axis, (1.4) gives \(Y(\sigma)=\lambda\sigma+o(\sigma)\), hence
\[
\widehat G(\sigma)=\frac{1}{\lambda\sigma+o(\sigma)},\qquad
A(\sigma)=c_s^2+\frac{\sigma}{w}\widehat G(\sigma)\longrightarrow
c_s^2+\frac{1}{\lambda w}=c_s^2+\frac{M}{w}=v_L^2.
\tag{4.6}
\]
Thus \(B(\sigma)\to v_L\), \(q(\sigma)/\sigma=1/B(\sigma)\to1/v_L\), and \(1/(2B(\sigma))\to1/(2v_L)\). Choose \(L>(N+1)/|x|\). Since \(1/C>1/v_L\), for all sufficiently large \(\sigma\),
\[
q(\sigma)<\frac{\sigma}{C}-L\log\sigma.
\tag{4.7}
\]
Therefore, using (3.12),
\[
|\widehat v(\sigma,x)|=\frac{1}{2B(\sigma)}e^{-|x|q(\sigma)}
\ge\frac{1}{3v_L}\,\sigma^{|x|L}e^{-\sigma|x|/C}
\qquad(\sigma\gg1),
\tag{4.8}
\]
which contradicts (4.5) as \(\sigma\to+\infty\). Hence \(\operatorname{supp}v(\cdot,x)\not\subset[|x|/C,\infty)\). The identical argument applies to \(\delta\varepsilon\) and \(\Pi\), because
\[
\frac{w}{2A(\sigma)}\longrightarrow\frac{w}{2v_L^2}>0,\qquad
\frac{\sigma\widehat G(\sigma)}{2A(\sigma)}\longrightarrow
\frac{M}{2v_L^2}>0.
\tag{4.9}
\]
This proves (4.2) and exactness of \(v_L\).

**(ii) \(\lambda=0\).** Fix \(C>0\), \(x\ne0\), and suppose \(\operatorname{supp}v(\cdot,x)\subset[|x|/C,\infty)\). Then the upper bound (4.5) holds. Along the positive real axis, \(Y=Z\) satisfies \(Z(\sigma)=o(\sigma)\) and \(\mu(\mathbb T)/\sigma\le Z(\sigma)\le\sigma\mu(\mathbb T)\) by (1.4). Hence
\[
A(\sigma)=c_s^2+\frac{\sigma}{wZ(\sigma)},\qquad
\frac{\sigma}{Z(\sigma)}\longrightarrow+\infty,\qquad
A(\sigma)\to+\infty,\qquad B(\sigma)\to+\infty,
\tag{4.10}
\]
while (1.7) gives \(A(\sigma)\le c_s^2+\sigma^2/(w\mu(\mathbb T))\le C'\sigma^2\), so \(B(\sigma)\le C''\sigma\). Consequently
\[
\frac{q(\sigma)}{\sigma}=\frac{1}{B(\sigma)}\to0,\qquad
\frac{1}{2B(\sigma)}\ge\frac{c}{\sigma}\qquad(\sigma\gg1).
\tag{4.11}
\]
For all sufficiently large \(\sigma\), \(q(\sigma)<\sigma/(2C)\), so by (3.12)
\[
|\widehat v(\sigma,x)|\ge\frac{c}{\sigma}e^{-\sigma|x|/(2C)}.
\tag{4.12}
\]
Combining (4.5) and (4.12),
\[
\frac{|\widehat v(\sigma,x)|}{C_1(1+\sigma)^N e^{-\sigma|x|/C}}
\ge\frac{c}{C_1\,\sigma(1+\sigma)^N}\,e^{\sigma|x|/(2C)}\longrightarrow+\infty,
\]
a contradiction. Thus \(v(\cdot,x)\) is not supported in \([|x|/C,\infty)\). For \(\delta\varepsilon\) we use \(w/(2A(\sigma))\ge c/\sigma^2\) from (1.7), which gives the same contradiction; for \(\Pi\), \(\sigma\widehat G(\sigma)/(2A(\sigma))=w(A(\sigma)-c_s^2)/(2A(\sigma))\to w/2\). This proves (ii). \(\square\)

**Remark 2 (boundary passivity and the excluded class).** Assumption (1.2) is the strict positive-real condition of `smy587bzq/m2` in the open half-plane. It already includes kernels whose boundary real part vanishes on part or all of the imaginary axis, e.g. \(\widehat G(s)=M/s\) (\(\operatorname{Re}\widehat G(i\omega)=0\) for \(\omega\ne0\)), since \(\operatorname{Re}\widehat G(s)=M\operatorname{Re}s/|s|^2>0\) for \(\operatorname{Re}s>0\). If a boundary-passive kernel admits a holomorphic continuation to \(\mathbb C_+\) with \(\operatorname{Re}\widehat G\ge0\) there, then either \(\operatorname{Re}\widehat G>0\) in \(\mathbb C_+\) or \(\widehat G\) is identically imaginary (which is excluded by real symmetry unless it is zero); thus the present theorem covers that boundary-passive class as well. The genuine exclusion, exactly as in the archived shear report, is a kernel that is passive only on the imaginary axis but whose continuation is not positive-real in the whole right half-plane.

---

## 5. Corollaries and explicit kernels

**Corollary 2 (Cattaneo/Israel–Stewart kernel).** Let \(\widehat G(s)=\eta/(1+\tau s)\) with \(\eta,\tau>0\). Then
\[
Y(s)=\frac{\tau}{\eta}s+\frac1\eta,
\qquad \lambda=\frac{\tau}{\eta},\qquad
M=\frac{\eta}{\tau},
\]
and Theorem 1 gives finite sound speed
\[
v_L=\sqrt{c_s^2+\frac{\eta}{w\tau}},
\tag{5.1}
\]
which is exactly the archived Cattaneo characteristic speed (Theorem 4.3 of Part VII). The finite-speed conclusion here is stronger than the archived first-order characteristic calculation: it identifies the exact front speed of the causal fundamental solution of the second-kind system.

**Corollary 3 (fractional Maxwell kernel, \(0<\gamma<1\)).** Let \(\widehat G_\gamma(s)=\eta/(1+\tau^\gamma s^\gamma)\), \(0<\gamma<1\). Then
\[
Y(s)=\frac{1+\tau^\gamma s^\gamma}{\eta},\qquad
\frac{Y(\sigma)}{\sigma}=\frac{\tau^\gamma}{\eta}\sigma^{\gamma-1}\longrightarrow0,
\]
so \(\lambda=0\), \(M=+\infty\), and Theorem 1(ii) gives **no finite propagation speed in the sound sector** for every \(c_s,w,\eta,\tau>0\). This complements the archived high-wavenumber divergence of the sound phase speed (Theorem 4.2(a) of Part VII) with a support statement: the sound fundamental solution is nonzero outside every sound cone. (The value \(\gamma=1\) is Corollary 2; \(\gamma>1\) is outside the strictly passive class.)

**Corollary 4 (non-completely-monotone rational kernel).** Take the strictly passive kernel of Example A of `smy587bzq/m2`,
\[
\widehat G(s)=\frac{s+1}{s^2+s+1},\qquad
Y(s)=s+\frac1{s+1}.
\]
Then \(\lambda=1\), \(M=1\), \(Z(s)=1/(s+1)\) has positive real part in \(\mathbb C_+\), and Theorem 1 gives finite sound speed
\[
v_L=\sqrt{c_s^2+\frac1w}
\]
even though the relaxation modulus changes sign and is not completely monotone. In particular, finite sound propagation is not a disguised complete-monotonicity property.

**Corollary 5 (non-power/log-periodic examples).** The one-sided lattice kernel of Example B of `smy587bzq/m2`,
\[
\widehat G(s)=\sum_{n=0}^\infty\frac{3\cdot4^{-n-1}}{s+16^n}
=\frac1s-\frac{P_L(u)}{s^{3/2}}\quad(s=16^L u,\ 1\le u<16),
\]
satisfies \(Y(\sigma)/\sigma\to1\), hence \(\lambda=1\), \(M=1\), and the sound front speed is still exactly \(\sqrt{c_s^2+1/w}\); the log-periodic \(s^{-3/2}\) correction does not change it. The two-sided lattice kernel of Example C,
\[
\widehat G(s)=\sum_{n\in\mathbb Z}\frac{4^n}{s+16^n}=s^{-1/2}P_\beta(u),
\]
satisfies \(Y(\sigma)/\sigma\to0\), hence \(M=+\infty\) and no finite sound speed, exactly as in Theorem 1(ii).

**Corollary 6 (Newtonian limit).** For \(\widehat G\equiv\eta>0\) (no memory, \(G=\eta\delta_0\)), one has \(\lambda=0\), \(M=+\infty\); the longitudinal system is parabolic and the fundamental solution has infinite sound propagation speed, consistent with Theorem 1(ii).

**Remark 3 (full linear 3+1D isotropic modes).** In the rest frame of an isotropic relativistic fluid, a Fourier mode with wave vector \(\mathbf k\) splits into two transverse shear polarisations and one longitudinal sound mode; these exhaust the linear modes (Part VII, Section 8). Applying the archived shear theorem of `smy587bzq/m2` to the transverse sectors and Theorem 1 to the longitudinal sector shows that a common passive kernel \(G\) with \(0<M<\infty\) yields the two exact linear speeds
\[
v_T=\sqrt{\frac{M}{w}},\qquad v_L=\sqrt{c_s^2+\frac{M}{w}},
\tag{5.2}
\]
with support in \(|\mathbf x|\le v_L|t|\) for the sound variables and \(|\mathbf x|\le v_T|t|\) for the shear variables (indeed \(v_T<v_L\)), while \(M=+\infty\) gives no finite speed in either sector. Rotating/anisotropic backgrounds and nonlinear constitutive laws remain outside the scope.

---

## 6. Scope, limitations, and relation to archived work

* **What is proved.** A complete sharp criterion for the longitudinal sound sector for arbitrary strictly passive causal kernels: finite positive front speed iff \(M=\lim_{\sigma\to\infty}\sigma\widehat G(\sigma)\in(0,\infty)\), with the exact speed \(v_L=\sqrt{c_s^2+M/w}\), including arbitrary non-power/log-periodic lower-order high-frequency corrections; if \(M=\infty\), no finite speed. This settles the sound-sector part of the open question "Other sectors and full 3+1D modes" and the longitudinal part of "What is not claimed" in `smy587bzq/m2`.
* **What is new.** Lemma 1 (the complex square-root inequality giving \(\operatorname{Re}[b(1/B-1)]\ge0\)), Lemma 2 (the \(\lambda=0\) positivity of \(s/\sqrt A\)), the sound resolvent bounds (3.7)–(3.11), the representation (3.12), and Theorem 1 with its sharpness and infinite-speed parts. The complex inequality is not present in the archived shear report; the shear proof used a different pointwise inequality for \(\sqrt{AB}\).
* **What is not claimed.** The system is linearised about a homogeneous rest state; nonlinear constitutive laws, rotating/anisotropic backgrounds, shock formation and global nonlinear well-posedness are not treated. The kernel is required to be strictly positive-real in \(\mathbb C_+\); active kernels such as fractional Maxwell with \(1<\alpha<2\) lie outside the theorem. The 3+1D statement in Remark 3 is the standard rest-frame mode decomposition, not a new nonlinear 3+1D well-posedness result. No literature-priority claim is made.
* **Relation to archived work.** The longitudinal equations, dispersion relation (L), Cattaneo speed and fractional sound dispersion are quoted from Part VII of the volume; the Herglotz decomposition (1.3)–(1.5) and Paley–Wiener support lemmas are quoted from `smy587bzq/m2`; the explicit rational and lattice kernels are the archived Examples A–C and are only used as consistency checks. The new results are proved in Sections 2–4 and Corollaries 2–6.

---

## 7. Deterministic verification

`verify.py` performs deterministic symbolic and high-precision numerical checks of all new identities and inequalities:

1. symbolic verification of the algebraic identities (2.6)–(2.7) and of \(D=(b+ha)/(a+b)=1-\kappa a/(a+b)\);
2. high-precision grid checks of Lemma 1 over an exhaustive set of parameters \((h,p,q,t)\), including boundary/interior constraints and the equality case \(a=0\);
3. random-grid (fixed seed) checks of Lemma 2 (\(\operatorname{Re}(s/\sqrt{\widetilde A})>0\), \(\widetilde A\notin(-\infty,0]\));
4. direct checks of (3.2), (3.4), (3.5) for the Cattaneo kernel and the non-completely-monotone rational kernel, and of the Cattaneo speed (5.1) against the archived characteristic polynomial;
5. quadrature checks of the Fourier inversion identity (1.11);
6. checks of the fractional Maxwell divergence \(A(\sigma)\to\infty\), \(q(\sigma)/\sigma\to0\) and of the one-sided/two-sided lattice asymptotics.

Running `python3 verify.py > verify_output.txt` ends with `ALL CHECKS PASSED`.
