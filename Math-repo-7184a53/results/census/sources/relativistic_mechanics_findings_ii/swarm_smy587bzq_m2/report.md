# Sharp finite-propagation criterion for passive memory kernels in the linearised relativistic shear sector

**Member m2, swarm smy587bzq, direction d6 (Part VII).**

## Result in one paragraph

For the linearised relativistic shear system
\[
w\,\partial_t v+\partial_x\pi=0,\qquad
\pi(t,x)=-\int_0^t G(t-s)\,\partial_x v(s,x)\,ds ,
\]
with a causal real relaxation kernel \(G\) whose Laplace transform
\(\widehat G\) is strictly passive in the Herglotz sense
(\(\operatorname{Re}\widehat G(s)>0\) for \(\operatorname{Re}s>0\)),
there is a sharp dichotomy.  Put \(Y=1/\widehat G\) and let \(\alpha\ge0\) be the Herglotz linear coefficient at infinity, equivalently
\[
\alpha=\lim_{\sigma\to+\infty}\frac{Y(\sigma)}{\sigma},\qquad
M=\frac1\alpha\quad(\alpha>0),\qquad M=+\infty\quad(\alpha=0).
\]
Then \(M=\lim_{\sigma\to+\infty}\sigma\widehat G(\sigma)\in(0,+\infty]\) always exists, and for the fundamental solution \(E(t,x)\) of the shear system with \(v(0,x)=\delta(x)\) and zero stress prehistory:

1. if \(0<M<+\infty\), then \(E(\cdot,x)\) is supported in
   \([\,|x|/c,\infty)\) for every \(x\ne0\), where
   \[
   c=\sqrt{M/w}.
   \]
   Moreover \(c\) is exact: for every \(C<c\) and every \(x\ne0\), \(E(\cdot,x)\) is **not** supported in \([\,|x|/C,\infty)\);
2. if \(M=+\infty\) (i.e. \(\alpha=0\)), then \(E\) has **no finite propagation speed**: for every \(C>0\) and every \(x\ne0\), \(E(\cdot,x)\) is not supported in \([\,|x|/C,\infty)\).

In particular, within the passive class the high-frequency exponent criterion suggested in the archived Part VII report is not merely necessary but sufficient: finite positive front speed holds iff
\(M=\lim_{\sigma\to\infty}\sigma\widehat G(\sigma)\in(0,\infty)\), i.e. iff
\(\widehat G(\sigma)\sim M/\sigma\).  Non-power, log-periodic or oscillatory lower-order corrections are proved harmless when \(M<\infty\); they cannot destroy finite speed.  When \(M=+\infty\) no finite speed is possible, even for passive kernels with pronounced non-power oscillations.

---

## 1. Setting and archived inputs

We use exactly the linearised shear sector and conventions of the archived Part VII report (member m1, `smy3daw2a/m1`).  Units have \(c=1\), \(w=\varepsilon+p>0\), and the causal shear law is
\[
w\,\partial_t v+\partial_x\pi=0,\qquad
\pi(t,x)=-\bigl(G*\partial_x v\bigr)(t,x),
\tag{1.1}
\]
where the convolution is over \(0<t<\infty\) with zero prehistory.  The shear relaxation modulus \(G\) is a real causal distribution (supported in \([0,\infty)\)) with Laplace transform
\[
\widehat f(s)=\int_0^\infty e^{-st}f(t)\,dt .
\]
For \(s>0\) real we use modes \(e^{st+ikx}\).  For general \(G\), Fourier–Laplace transformation of (1.1) with \(v(0,x)=\delta(x)\) gives
\[
\widehat E(s,k)=\frac{w}{w s+\widehat G(s)k^2}.
\tag{1.2}
\]
When \(\widehat G(s)>0\) for real \(s>0\), the inverse spatial Fourier transform is the Gaussian-type integral
\[
\widehat E(s,x)
=\frac{\sqrt w}{2\sqrt{s\widehat G(s)}}
 \exp\!\left(-|x|\sqrt{\frac{w s}{\widehat G(s)}}\right)
=\frac{H(s)}{2s}\,e^{-|x|H(s)},
\tag{1.3}
\]
with
\[
H(s):=\sqrt{\frac{w s}{\widehat G(s)}} .
\tag{1.4}
\]
For complex \(s\in\mathbb C_+\), the right-hand side of (1.3) is the holomorphic continuation of the real-\(s\) Fourier transform: for each fixed \(x\), both sides are holomorphic in \(\mathbb C_+\) (the denominator in the Fourier integral has real part \(w\operatorname{Re}s+k^2\operatorname{Re}\widehat G(s)>0\)) and agree for \(s>0\), so (1.3) holds throughout \(\mathbb C_+\).  For the fractional Maxwell kernel \(\widehat G_\alpha(s)=\eta/(1+\tau^\alpha s^\alpha)\) this is formula (5.2) of the archived report.  Formula (1.3) is used here as the starting representation for a general kernel; no archived fractional-order theorem is re-proved.

**Passivity convention.**  We call \(G\) **strictly passive** if \(\widehat G\) is holomorphic on the right half-plane \(\mathbb C_+=\{\operatorname{Re}s>0\}\), real-symmetric (\(\widehat G(\bar s)=\overline{\widehat G(s)}\)), never zero, and
\[
\operatorname{Re}\widehat G(s)>0\qquad(\operatorname{Re}s>0).
\tag{1.5}
\]
Then \(\widehat G(\sigma)>0\) for \(\sigma>0\).  This is the Herglotz positive-real class; it contains the fractional Maxwell kernels for \(0<\alpha\le1\) (archived Proposition 2.2), all finite positive Stieltjes mixtures with positive mass, and strictly passive rational kernels which are not completely monotone.  We also allow \(\operatorname{Re}\widehat G\ge0\) boundary passivity by approximation, but all proofs below are written for (1.5).

Let
\[
Y(s):=\frac{1}{\widehat G(s)} .
\tag{1.6}
\]
Then \(Y\) is holomorphic, real-symmetric and \(\operatorname{Re}Y(s)>0\) in \(\mathbb C_+\).  Moreover \(s\mapsto sY(s)\) avoids the negative real axis in \(\mathbb C_+\): if \(s=|s|e^{i\theta}\) and \(Y=|Y|e^{i\varphi}\) with \(\theta,\varphi\in(-\pi/2,\pi/2)\), then \(\theta+\varphi\in(-\pi,\pi)\).  Hence
\[
H(s)=\sqrt{w\,s\,Y(s)}
\tag{1.7}
\]
is a holomorphic branch on \(\mathbb C_+\) with \(\operatorname{Re}H(s)>0\), positive on \((0,\infty)\).

---

## 2. Three analytic lemmas

### Lemma 1 (Herglotz decomposition of an admittance)

Let \(Y\) be holomorphic in \(\mathbb C_+\), real-symmetric, and \(\operatorname{Re}Y(s)>0\).  Then there exist \(\alpha\ge0\) and a holomorphic function \(Z\) on \(\mathbb C_+\) with
\[
\operatorname{Re}Z(s)\ge0,\qquad Z(\bar s)=\overline{Z(s)},\qquad Z(\sigma)\in\mathbb R_{\ge0}\ (\sigma>0),
\]
such that
\[
Y(s)=\alpha s+Z(s).
\tag{2.1}
\]
Along the positive real axis,
\[
\alpha=\lim_{\sigma\to+\infty}\frac{Y(\sigma)}{\sigma},\qquad
Z(\sigma)=o(\sigma)\quad(\sigma\to+\infty),\qquad
0\le Z(\sigma)\le \sigma\,\mu(\mathbb T)<\infty .
\tag{2.2}
\]
Furthermore, for every \(\varepsilon>0\) there is \(C_\varepsilon>0\) such that
\[
|Z(s)|\le C_\varepsilon(1+|s|)^2\qquad(\operatorname{Re}s\ge\varepsilon).
\tag{2.3}
\]
If \(\alpha=0\) and \(Y\not\equiv0\), then \(Y(\sigma)=Z(\sigma)\ge \mu(\mathbb T)/\sigma\) for every \(\sigma\ge1\), with \(\mu(\mathbb T)>0\).

**Proof.**  Use the Cayley map \(w=(s-1)/(s+1)\), \(s=(1+w)/(1-w)\), which sends \(\mathbb C_+\) onto the unit disc \(\mathbb D\), and put \(F(w)=Y((1+w)/(1-w))\).  Then \(\operatorname{Re}F(w)>0\) in \(\mathbb D\).  The classical Herglotz representation theorem in the disc gives a finite positive Borel measure \(\mu\) on \(\mathbb T=\{\zeta\in\mathbb C:|\zeta|=1\}\) and a real constant \(\gamma\) such that
\[
F(w)=i\gamma+\int_{\mathbb T}\frac{\zeta+w}{\zeta-w}\,d\mu(\zeta).
\tag{2.4}
\]
At \(w=0\) (i.e. \(s=1\)), \(Y(1)=F(0)\) is real, so \(\gamma=0\) and \(\mu(\mathbb T)=Y(1)\).  Put \(\alpha:=\mu(\{1\})\).  Since \((\zeta+w)/(\zeta-w)=s\) for \(\zeta=1\), splitting the atom at \(\zeta=1\) gives
\[
Y(s)=\alpha s+Z(s),\qquad
Z(s)=\int_{\mathbb T\setminus\{1\}}\frac{\zeta+w}{\zeta-w}\,d\mu(\zeta).
\tag{2.5}
\]
For \(|\zeta|=1\) and \(|w|<1\),
\[
\operatorname{Re}\frac{\zeta+w}{\zeta-w}
=\frac{1-|w|^2}{|\zeta-w|^2}\ge0,
\tag{2.6}
\]
so \(\operatorname{Re}Z\ge0\).  Symmetry of \(Y\) on the positive real axis implies \(Z(\sigma)\in\mathbb R_{\ge0}\) there, hence \(Z(\sigma)=\operatorname{Re}Z(\sigma)\) for \(\sigma>0\).

For \(\sigma>1\) put \(w=(\sigma-1)/(\sigma+1)\in(0,1)\).  Since
\(|w+1|/|1-w|=\sigma\) and \(|w+1|\le1+w\), we have \(f(r):=(1-r^2)/|\zeta-r|^2\le\sigma\).  Thus \(Z(\sigma)\le\sigma\mu(\mathbb T)\).  For each fixed \(\zeta\ne1\), as \(\sigma\to\infty\),
\(1-w^2\sim4/\sigma\) and \(|\zeta-w|^2\to|\zeta-1|^2>0\), so \(f(w)/\sigma\to0\).  Since \(0\le f(w)/\sigma\le1\) and \(\mu\) is finite, dominated convergence gives \(Z(\sigma)/\sigma\to0\), proving (2.2).

For complex \(w\), \(|(\zeta+w)/(\zeta-w)|\le(1+|w|)/(1-|w|)\).  Since
\[
1-|w|^2=\frac{|s+1|^2-|s-1|^2}{|s+1|^2}
=\frac{4\operatorname{Re}s}{|s+1|^2},
\]
and \(1-|w|\ge(1-|w|^2)/2\), we get
\[
|Z(s)|\le \mu(\mathbb T)\frac{4}{1-|w|^2}
\le \mu(\mathbb T)\frac{|s+1|^2}{\operatorname{Re}s},
\tag{2.7}
\]
which yields (2.3).  Finally, if \(\alpha=0\) and \(Y\not\equiv0\), then \(\mu(\mathbb T)>0\) (otherwise \(F\equiv0\)).  For \(\sigma>1\), using \(|\zeta-w|\le1+w\),
\[
\operatorname{Re}\frac{\zeta+w}{\zeta-w}
\ge\frac{1-w^2}{(1+w)^2}=\frac{1-w}{1+w}=\frac1\sigma .
\tag{2.8}
\]
Integrating gives \(Y(\sigma)=Z(\sigma)=\operatorname{Re}Z(\sigma)\ge\mu(\mathbb T)/\sigma\). \(\square\)

### Lemma 2 (Pointwise square-root inequality)

For \(A,B\in\mathbb C\) with \(\operatorname{Re}A>0\) and \(\operatorname{Re}B>0\),
\[
\operatorname{Re}\sqrt{AB}\ \ge\ \min\bigl(\operatorname{Re}A,\operatorname{Re}B\bigr),
\tag{2.9}
\]
where \(\sqrt{\cdot}\) is the principal branch.

**Proof.**  Write \(A=a e^{i\varphi}\), \(B=b e^{i\psi}\) with \(a,b>0\) and \(\varphi,\psi\in(-\pi/2,\pi/2)\).  Then \((\varphi+\psi)/2\in(-\pi/2,\pi/2)\) and
\(\operatorname{Re}\sqrt{AB}=\sqrt{ab}\cos((\varphi+\psi)/2)\).
By symmetry assume \(\operatorname{Re}A\le\operatorname{Re}B\), i.e. \(a\cos\varphi\le b\cos\psi\), hence
\(b/a\ge\cos\varphi/\cos\psi\).  It suffices to show
\[
\frac{\cos\varphi}{\cos\psi}\cos^2\frac{\varphi+\psi}{2}\ge\cos^2\varphi .
\]
Since \(\cos\varphi,\cos\psi>0\), this is equivalent to
\(\cos^2((\varphi+\psi)/2)\ge\cos\varphi\cos\psi\), which follows from the identity
\[
\cos^2\frac{\varphi+\psi}{2}-\cos\varphi\cos\psi
=\frac{1-\cos(\varphi-\psi)}{2}\ge0 .
\tag{2.10}
\]
This proves (2.9). \(\square\)

### Lemma 3 (One-sided Laplace representation and support estimate)

(a) Let \(q\) be holomorphic in \(\mathbb C_+\) and suppose that for every \(\varepsilon>0\) there are \(C_\varepsilon,N_\varepsilon>0\) with
\[
|q(s)|\le C_\varepsilon(1+|s|)^{N_\varepsilon}
\qquad(\operatorname{Re}s\ge\varepsilon).
\tag{2.11}
\]
Then there is a tempered distribution \(T\) supported in \([0,\infty)\) such that
\[
q(s)=\langle T(t),e^{-st}\rangle\qquad(\operatorname{Re}s>0).
\tag{2.12}
\]
(b) Conversely, if \(T\) is a tempered distribution supported in \([a,\infty)\) with \(a\ge0\), then for \(s\ge1\)
\[
\bigl|\langle T(t),e^{-st}\rangle\bigr|
\le C(1+s)^N e^{-as}
\tag{2.13}
\]
for some \(C,N\) independent of \(s\).  In particular, when \(a=0\), the Laplace transform is \(O((1+s)^N)\) along the positive real axis.

**Proof sketch.**  Part (a) is the standard one-sided Paley–Wiener theorem for the Laplace transform.  Indeed, for \(\varepsilon>0\), \(\tau\mapsto q(\varepsilon+i\tau)\) is a tempered \(C^\infty\) function of polynomial growth which extends analytically to the half-plane \(\operatorname{Im}\tau<\varepsilon\); its inverse Fourier transform is therefore a tempered distribution \(T_\varepsilon\) supported in \([0,\infty)\).  For \(0<\varepsilon_1<\varepsilon_2\) uniqueness of the Fourier transform on the common strip gives \(T_{\varepsilon_1}=e^{(\varepsilon_2-\varepsilon_1)t}T_{\varepsilon_2}\), so \(T:=e^{\varepsilon t}T_\varepsilon\) is independent of \(\varepsilon\), is tempered, and is supported in \([0,\infty)\); then (2.12) follows.  Part (b) follows from the structure theorem for distributions supported in a half-line: write \(T\) as a finite sum of derivatives of continuous functions supported in \([a,\infty)\) (possibly shifted) and integrate by parts against \(e^{-st}\). \(\square\)

---

## 3. Main theorem

**Theorem 1 (Sharp finite-propagation criterion).**  Let \(w>0\) and let \(G\) be a real causal kernel whose Laplace transform \(\widehat G\) is strictly passive in the sense (1.5).  Put \(Y=1/\widehat G\), let \(\alpha\ge0\) and \(Z\) be as in Lemma 1, and define
\[
M:=\begin{cases}
1/\alpha,&\alpha>0,\\[1mm]
+\infty,&\alpha=0 .
\end{cases}
\tag{3.1}
\]
Then
\[
\lim_{\sigma\to+\infty}\sigma\widehat G(\sigma)=M\in(0,+\infty].
\tag{3.2}
\]
Let \(E\) be the shear fundamental solution of (1.1) with \(v(0,x)=\delta(x)\) and zero stress prehistory.

* **(i) Finite speed.**  If \(0<M<\infty\), then \(c:=\sqrt{M/w}\) is the exact propagation speed:
  \[
  \operatorname{supp}E(\cdot,x)\subset[\,|x|/c,\infty)\quad(x\ne0),
  \tag{3.3}
  \]
  and for every \(0<C<c\) and every \(x\ne0\),
  \[
  \operatorname{supp}E(\cdot,x)\not\subset[\,|x|/C,\infty).
  \tag{3.4}
  \]
* **(ii) No finite speed.**  If \(M=\infty\) (equivalently \(\alpha=0\)), then for every \(C>0\) and every \(x\ne0\),
  \[
  \operatorname{supp}E(\cdot,x)\not\subset[\,|x|/C,\infty).
  \tag{3.5}
  \]

All support statements are distributional in the time variable.  Equivalently, if
\[
c_{\mathrm{prop}}:=\inf\bigl\{C\ge0:\ \operatorname{supp}E(\cdot,x)\subset[|x|/C,\infty)\ \text{for all }x\ne0\bigr\},
\]
then \(c_{\mathrm{prop}}=c\) when \(0<M<\infty\), and \(c_{\mathrm{prop}}=+\infty\) when \(M=\infty\).

**Proof.**  From (1.7) and (1.3),
\[
\widehat E(s,x)=\frac{H(s)}{2s}e^{-|x|H(s)},\qquad
\frac{H(s)}{2s}=\frac12\sqrt{\frac{wY(s)}{s}} .
\tag{3.6}
\]
By Lemma 1, for \(\operatorname{Re}s\ge\varepsilon>0\),
\[
\left|\frac{H(s)}{2s}\right|
\le \frac{\sqrt w}{2}\sqrt{\alpha+\frac{|Z(s)|}{|s|}}
\le C_\varepsilon(1+|s|)^{1/2},
\tag{3.7}
\]
and \(\operatorname{Re}H(s)>0\), so \(|e^{-|x|H(s)}|\le1\).  Lemma 3(a) applied to (3.6) shows that for each \(x\) the function \(\widehat E(\cdot,x)\) is the Laplace transform of a tempered distribution \(E(\cdot,x)\) supported in \([0,\infty)\).

Assume first \(\alpha>0\).  Put \(c=1/\sqrt{w\alpha}=\sqrt{1/(w\alpha)}\).  Since \(Y=\alpha s+Z\), define
\[
g(s):=H(s)-\frac{s}{c}.
\tag{3.8}
\]
We claim
\[
\operatorname{Re}g(s)\ge0\qquad(\operatorname{Re}s>0).
\tag{3.9}
\]
Indeed, by (1.7)
\[
H(s)=\sqrt{w\alpha}\,\sqrt{s\Bigl(s+\frac{Z(s)}{\alpha}\Bigr)}
=\frac{1}{c}\sqrt{A B},
\]
with \(A:=s\) and \(B:=s+Z(s)/\alpha\).  Both \(A\) and \(B\) lie in the open right half-plane:
\(\operatorname{Re}A=\operatorname{Re}s>0\) and
\(\operatorname{Re}B=\operatorname{Re}s+\operatorname{Re}Z(s)/\alpha\ge\operatorname{Re}s>0\).
Lemma 2 gives
\[
\operatorname{Re}H(s)
\ge \frac{1}{c}\min(\operatorname{Re}A,\operatorname{Re}B)
=\frac{\operatorname{Re}s}{c},
\]
which is (3.9).

Now set
\[
Q_x(s):=\frac{H(s)}{2s}\,e^{-|x|g(s)}
\qquad(\operatorname{Re}s>0).
\tag{3.10}
\]
By (3.9), \(|e^{-|x|g(s)}|\le1\), and by (3.7) \(Q_x\) satisfies the polynomial bound (2.11).  Lemma 3(a) therefore yields a tempered distribution \(q_x\) supported in \([0,\infty)\) with \(\widehat{q_x}=Q_x\).  Since
\[
\widehat E(s,x)=e^{-s|x|/c}Q_x(s)
\tag{3.11}
\]
and both sides are Laplace transforms of tempered distributions supported in \([0,\infty)\), uniqueness of the one-sided Laplace transform gives
\[
E(t,x)=q_x\bigl(t-|x|/c\bigr),
\]
so (3.3) holds.

To prove sharpness, suppose \(0<C<c\) and \(x\ne0\), and assume for contradiction that \(\operatorname{supp}E(\cdot,x)\subset[|x|/C,\infty)\).  By Lemma 3(b) there exist \(C_1,N\) such that for \(s\ge1\)
\[
|\widehat E(s,x)|\le C_1(1+s)^N e^{-s|x|/C}.
\tag{3.12}
\]
On the other hand, along real \(s=\sigma\to+\infty\), Lemma 1 gives \(Y(\sigma)=\alpha\sigma+o(\sigma)\), hence
\[
\frac{H(\sigma)}{\sigma}=\sqrt{\frac{wY(\sigma)}{\sigma}}\longrightarrow\sqrt{w\alpha}=\frac1c,
\qquad
\frac{H(\sigma)}{2\sigma}\longrightarrow\frac1{2c}.
\tag{3.13}
\]
Thus, for every fixed \(L>0\) and all sufficiently large \(\sigma\),
\[
H(\sigma)<\frac{\sigma}{C}-L\log\sigma .
\tag{3.14}
\]
Using (3.6) with \(s=\sigma\) and \(\sigma\) large, we obtain
\[
|\widehat E(\sigma,x)|
\ge \frac{1}{4c}\exp\bigl(-|x|H(\sigma)\bigr)
\ge \frac{1}{4c}\,\sigma^{|x|L}e^{-\sigma|x|/C}.
\tag{3.15}
\]
Choose \(L>(N+1)/|x|\).  Then (3.15) contradicts (3.12) as \(\sigma\to+\infty\).  Hence (3.4) holds and \(c\) is exact.

Now assume \(\alpha=0\).  By Lemma 1, \(Y=Z\), \(H(\sigma)/\sigma=\sqrt{wY(\sigma)/\sigma}\to0\), and \(Y(\sigma)\ge\mu(\mathbb T)/\sigma\) for \(\sigma\ge1\), so
\[
\frac{H(\sigma)}{2\sigma}\ge\frac{\sqrt{w\mu(\mathbb T)}}{2\sigma},\qquad
H(\sigma)=\sqrt{w\sigma Y(\sigma)}.
\tag{3.16}
\]
Fix any \(C>0\) and assume for contradiction \(\operatorname{supp}E(\cdot,x)\subset[|x|/C,\infty)\).  Then (3.12) holds.  Since \(H(\sigma)/\sigma\to0\), for large \(\sigma\) we have \(H(\sigma)<\sigma/(2C)\), while (3.16) gives a lower bound
\[
|\widehat E(\sigma,x)|\ge\frac{\sqrt{w\mu(\mathbb T)}}{2\sigma}e^{-|x|H(\sigma)}
\ge\frac{\sqrt{w\mu(\mathbb T)}}{2\sigma}e^{-\sigma|x|/(2C)} .
\]
Dividing by the upper bound (3.12) gives, for large \(\sigma\),
\[
\frac{|\widehat E(\sigma,x)|}{C_1(1+\sigma)^N e^{-\sigma|x|/C}}
\ge \frac{\sqrt{w\mu(\mathbb T)}}{2C_1\,\sigma(1+\sigma)^N}\,
e^{\sigma|x|/(2C)}\longrightarrow+\infty,
\]
a contradiction.  This proves (3.5).

Finally, (3.2) follows from \(Y(\sigma)=\alpha\sigma+o(\sigma)\):
\[
\sigma\widehat G(\sigma)=\frac{\sigma}{Y(\sigma)}
=\begin{cases}\frac{1}{\alpha+o(1)}\to1/\alpha,& \alpha>0,\\[1mm]
\frac{1}{o(1)}\to+\infty,&\alpha=0.\end{cases}
\tag{3.17}
\]
\(\square\)

### Corollary 2 (Power laws and the archived fractional family)

Let \(\widehat G\) be strictly passive.

1. Strict passivity forces \(\sigma\widehat G(\sigma)\ge c_0>0\) for large \(\sigma\); in particular a power-law decay \(\widehat G(\sigma)\sim A\sigma^{-\beta}\), \(A>0\), is impossible for \(\beta>1\).
2. If \(0<\beta<1\) and \(\widehat G(\sigma)\sim A\sigma^{-\beta}\), then \(M=+\infty\) and there is no finite propagation speed.
3. If \(\beta=1\) and \(\widehat G(\sigma)\sim A\sigma^{-1}\), then \(\lim_{\sigma\to\infty}\sigma\widehat G(\sigma)=A\), the propagation speed is exactly
   \[
   c=\sqrt{A/w},
   \]
   and arbitrary lower-order non-power/log-periodic corrections in the passive class do not change this conclusion.
4. For the fractional Maxwell kernel \(\widehat G_\alpha(s)=\eta/(1+\tau^\alpha s^\alpha)\) one has \(Y=(\eta)^{-1}(1+\tau^\alpha s^\alpha)\) and:
   * \(0<\alpha<1\): \(Y(\sigma)/\sigma\sim\eta^{-1}\tau^\alpha\sigma^{\alpha-1}\to0\), so \(M=+\infty\) and there is no finite speed (consistent with Theorem 5.1 of the archived report);
   * \(\alpha=1\): \(Y(\sigma)/\sigma\to\tau/\eta\), so \(M=\eta/\tau\) and \(c=\sqrt{\eta/(w\tau)}\) (consistent with the archived Cattaneo value \(v_T\));
   * \(1<\alpha<2\): \(\operatorname{Re}\widehat G_\alpha(i\omega)<0\) at high frequency, so the kernel is active and lies outside the passive class.

**Proof.**  Items 1–3 follow from Lemma 1 and Theorem 1.  Item 4 is direct substitution; for \(1<\alpha<2\), see archived Proposition 2.2. \(\square\)

**Remark 3 (No oscillatory leading \(1/\sigma\) term in the passive class).**  Lemma 1 shows that for a strictly passive kernel the coefficient of \(\sigma\) in \(Y(\sigma)=1/\widehat G(\sigma)\) is a single scalar Herglotz atom \(\alpha\ge0\); all oscillatory, log-periodic or non-power structure is contained in \(Z(\sigma)=o(\sigma)\).  Hence an oscillatory or non-power high-frequency correction can never sit at the same order as the leading \(1/\sigma\) term inside the passive class: it is necessarily \(o(1/\sigma)\) relative to \(\widehat G\).  If \(\alpha>0\) (so \(M<\infty\)) such corrections are harmless by (3.9); if \(\alpha=0\) (so \(M=\infty\)) no finite speed is possible.  This is the precise sense in which Open Problem 7.2 is settled in the shear sector.

---

## 4. Explicit kernels: non-power, log-periodic, and non-completely-monotone cases

The theorem covers much more than fractional or completely monotone kernels.  Four explicit examples are checked numerically in `verify.py`.

### Example A (strictly passive, not completely monotone)

Take \(w=1\) and
\[
Y(s)=s+\frac1{s+1},\qquad
\widehat G(s)=\frac{s+1}{s^2+s+1}.
\tag{4.1}
\]
Since \(\operatorname{Re}(s+1)>0\) and \(\operatorname{Re}1/(s+1)>0\) in \(\mathbb C_+\), \(Y\) is strictly positive-real; hence \(\widehat G=1/Y\) is strictly passive, with \(M=\lim_{\sigma\to\infty}\sigma\widehat G(\sigma)=1\) and exact speed \(c=1\).  The inverse Laplace transform is
\[
G(t)=e^{-t/2}\left(\cos\frac{\sqrt3\,t}{2}+\frac1{\sqrt3}\sin\frac{\sqrt3\,t}{2}\right).
\tag{4.2}
\]
At \(t_*=8\pi/(3\sqrt3)\) one has \(\sqrt3\,t_*/2=4\pi/3\), so
\[
G(t_*)=-e^{-t_*/2}<0.
\tag{4.3}
\]
Thus \(G\) is not completely monotone (and not nonnegative), yet it is strictly passive and has finite propagation speed \(c=1\).  This shows that the criterion is not a disguised complete-monotonicity theorem.

### Example B (log-periodic non-power correction, finite speed)

Fix \(q=16\), \(\gamma=\tfrac12\), \(A=\tfrac34\).  Define the discrete positive measure on \([0,\infty)\)
\[
\mu=\sum_{n=0}^{\infty}a_n\,\delta_{q^n},\qquad
a_n=A q^{-\gamma n}=3\cdot 4^{-n-1},
\tag{4.4}
\]
and the completely monotone relaxation kernel \(G(t)=\int_0^\infty e^{-rt}\,d\mu(r)\).  Its total mass is
\[
M=\sum_{n=0}^{\infty}a_n=\frac{A}{1-q^{-\gamma}}
=\frac{3/4}{1-1/4}=1,
\tag{4.5}
\]
and
\[
\widehat G(s)=\sum_{n=0}^{\infty}\frac{3\cdot 4^{-n-1}}{s+16^n}.
\tag{4.6}
\]
This \(\widehat G\) is a Stieltjes transform of a positive measure, hence strictly passive.

Write any real \(s>0\) uniquely as \(s=16^L u\) with \(L\in\mathbb Z_{\ge0}\) and \(1\le u<16\).  Using
\(1/(s+r)=1/s-r/[s(s+r)]\), one obtains the exact identity
\[
\widehat G(s)=\frac1s-s^{-3/2}P_L(u),
\tag{4.7}
\]
where
\[
P_L(u)=\frac34\sqrt u\sum_{k=-L}^{\infty}\frac{4^k}{u+16^k},
\qquad
P(u)=\frac34\sqrt u\sum_{k\in\mathbb Z}\frac{4^k}{u+16^k}.
\tag{4.8}
\]
Indeed, the second sum is absolutely convergent and
\[
P(16u)=P(u),\qquad
|P_L(u)-P(u)|\le 4^{-(L+1)}.
\tag{4.9}
\]
The first identity is a shift \(k\mapsto k+1\); for the second, the omitted tail is bounded by
\[
\frac34\sqrt u\sum_{j=L+1}^{\infty}\frac{4^{-j}}{u+16^{-j}}
\le \frac34\frac{\sqrt u}{u}\frac{4^{-(L+1)}}{1-1/4}
=\frac{\sqrt u}{u}\,4^{-(L+1)}\le4^{-(L+1)}.
\]
Thus \(P\) is a nonconstant multiplicatively \(q\)-periodic factor (for instance \(P(1)\approx0.85257058\) and \(P(2)\approx0.84981530\)).  From (4.7),
\[
Y(s)=\frac1{\widehat G(s)}
=s\left(1-P_L(u)s^{-1/2}\right)^{-1},
\qquad
\frac{Y(\sigma)}{\sigma}\longrightarrow1,
\tag{4.10}
\]
so \(\alpha=1\), \(M=1\).  Consequently Theorem 1 gives finite propagation speed for every \(w>0\), with
\[
c=\sqrt{1/w}.
\]
Moreover
\[
H(s)=\sqrt{w\,s\,Y(s)}
=\frac{s}{c}
 +\frac{P(u)}{2c}\,s^{1/2}+O(1)
\qquad(s=16^L u,\ L\to\infty),
\tag{4.11}
\]
so \(H-s/c\) is positive-real, and the non-power correction of order \(s^{1/2}\) with log-periodic coefficient does **not** affect the front speed.  This is precisely the kind of oscillatory/non-power high-frequency behaviour left open in Part VII, now proved harmless within the passive class.

### Example C (exact log-periodic leading behaviour, no finite speed)

Take \(q=16\), \(\beta=\tfrac12\), and the two-sided positive lattice measure
\[
\mu=\sum_{n\in\mathbb Z}4^n\,\delta_{16^n},\qquad
\widehat G(s)=\sum_{n\in\mathbb Z}\frac{4^n}{s+16^n}.
\tag{4.12}
\]
The series converges absolutely for every \(s>0\) and defines a Stieltjes function, hence a strictly passive kernel.  It satisfies the exact homogeneity
\[
\widehat G(16s)=\frac14\,\widehat G(s).
\tag{4.13}
\]
Writing \(s=16^L u\), \(1\le u<16\), gives the exact log-periodic representation
\[
\widehat G(s)=s^{-1/2}P_\beta(u),\qquad
P_\beta(u):=\sqrt u\sum_{k\in\mathbb Z}\frac{4^k}{u+16^k},
\qquad P_\beta(16u)=P_\beta(u),
\tag{4.14}
\]
with \(P_\beta\) nonconstant.  Hence
\[
Y(s)=\frac{s^{1/2}}{P_\beta(u)},\qquad
\frac{Y(\sigma)}{\sigma}\to0,\qquad
\frac{H(\sigma)}{\sigma}\to0.
\tag{4.15}
\]
Thus \(\alpha=0\), \(M=\infty\), and Theorem 1(ii) shows that there is no finite propagation speed for any \(w>0\), despite the exact log-periodic high-frequency behaviour.  This is a non-power passive counterpart of the archived fractional \(0<\alpha<1\) acausality theorem.

---

## 5. Scope, limitations, and relation to archived work

* **What is proved.**  A complete sharp criterion in the linearised shear sector for arbitrary strictly passive causal kernels: finite positive front speed iff \(\lim_{\sigma\to\infty}\sigma\widehat G(\sigma)\in(0,\infty)\), with explicit exact speed \(c=\sqrt{M/w}\), including arbitrary non-power/log-periodic lower-order high-frequency corrections.  The result also shows that the archived fractional-power exponent condition \(\beta=1\) is necessary and sufficient in the passive class, resolving the caveat about oscillatory/non-power high-frequency behaviour in Open Problem 7.2 (Part VII).
* **What is not claimed.**  The longitudinal sound sector, nonlinear constitutive laws, rotating/anisotropic backgrounds and full 3+1D modes are not treated.  The theorem assumes strict positive-realness in the whole right half-plane; a kernel which is only passive on the imaginary axis but unbounded/growing in the right half-plane is outside the hypothesis (for bounded analytic kernels boundary passivity implies positive-realness by the Poisson representation).  No literature-priority claim is made.
* **Relation to archived work.**  The shear setup, the fractional Maxwell kernel, the dispersion relation, the formula (1.3) and the fractional dichotomy \(0<\alpha<1\)/\(\alpha=1\)/\(1<\alpha<2\) are quoted from the archived Part VII report.  The new material is Lemmas 1–3 (the Herglotz decomposition, pointwise square-root inequality, and Paley–Wiener support criterion), Theorem 1 and Corollary 2, and the explicit lattice/non-CM examples.  The fractional cases reappear only as consistency checks of Corollary 2(4); they are not re-proved as new results.

---

## 6. Deterministic verification

`verify.py` performs 24 deterministic checks, including:

* symbolic verification of the identity (2.10) and a 120 000-sample numerical stress test of Lemma 2;
* direct Fourier quadrature check of (1.3) for the Cattaneo kernel;
* positivity checks and \(\operatorname{Re}(H-s/c)\ge0\) grids for Cattaneo, the non-CM rational kernel (4.1), and the one-sided lattice kernel (4.6);
* exact high-frequency identity (4.7)–(4.9), periodicity/nonconstancy of \(P\), and the asymptotic constant (4.11) for the one-sided lattice;
* exact homogeneity (4.13), log-periodic representation (4.14), and decay \(Y(s)/s,H(s)/s\to0\) for the two-sided lattice;
* Herglotz decomposition checks \(\operatorname{Re}(Y-\alpha s)\ge0\) on sample kernels.

Running `python3 verify.py` produces `verify_output.txt`, whose last line is `ALL CHECKS PASSED`.
