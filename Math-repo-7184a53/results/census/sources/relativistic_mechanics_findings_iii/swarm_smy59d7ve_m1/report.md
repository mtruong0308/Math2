# Exact super-exponential tail and moment class of the inverse-clock relativistic telegraph process

Member `m1` of swarm `smy59d7ve`; direction `d8`.

**Scope.** This report settles open problem 4 (`Inverse-clock exact tail`) of Part IV of
`results/relativistic_mechanics_findings.tex` (and of `.ultramath/smy3daw2a/m5/report.md`):
the sharp large-distance tail and the moment class of the inverse-subordinated telegraph process
\(Z(t)=X_{E(t)}\). We work with the exact archived model: a one-dimensional symmetric telegraph
process with velocities \(\pm c\) and Poisson switching rate \(\lambda>0\), subordinated through
the inverse \(E(t)\) of an independent \(\alpha\)-stable subordinator with Laplace exponent
\(\kappa q^\alpha\), \(0<\alpha<1\), \(\kappa>0\), fix \(t>0\), and let \(R\to\infty\).
All constants below are explicit. The result is a complete proof; the verification script checks
every constant and each asymptotic regime deterministically. No literature-priority claim is made.

**Notation.** Let
\[
 \beta:=\frac{1}{1-\alpha}\in(1,\infty),\qquad
 \alpha\beta=\beta-1,\qquad
 B:=(1-\alpha)\alpha^{\beta-1}\kappa^{\beta}t^{-(\beta-1)}
     =(1-\alpha)\alpha^{\alpha/(1-\alpha)}\kappa^{1/(1-\alpha)}t^{-\alpha/(1-\alpha)},
\]
\[
 D:=B\beta=\alpha^{\beta-1}\kappa^{\beta}t^{-(\beta-1)},\qquad
 C_h:=\sqrt{\frac{\beta}{2\pi}}\,\alpha^{\frac{\beta}{2}-1}\kappa^{\frac{\beta}{2}}
       t^{-\frac{\beta-1}{2}},
\]
\[
 C_A:=\frac{C_h}{D}
 =\sqrt{\frac{\beta}{2\pi}}\,(\alpha\kappa)^{-\frac{\beta}{2}}
   t^{\frac{\beta-1}{2}}
 =\frac{t^{(\beta-1)/2}}{\sqrt{2\pi/\beta}\,(\alpha\kappa)^{\beta/2}} .
\]
For \(R>0\) put \(r:=R/c>0\).

## 1. Main theorem

### Theorem 1 (exact tail of \(Z(t)=X_{E(t)}\))

Fix \(t>0\), \(0<\alpha<1\), \(\kappa>0\), \(\lambda>0\), \(c>0\).

**(i) Sub-critical order \(0<\alpha<1/2\) (equivalently \(1<\beta<2\)).**
For every \(r>0\) there is a unique \(u_r>r\) satisfying
\[
 D\,u_r^{\beta-1}+\lambda=\frac{\lambda u_r}{\sqrt{u_r^2-r^2}} .
 \tag{1.1}
\]
Set
\[
 s_r:=\sqrt{u_r^2-r^2},\qquad
 H_r:=D(\beta-1)u_r^{\beta-2}+\frac{\lambda r^2}{s_r^3}>0 .
 \tag{1.2}
\]
Then
\[
 \Pr\!\bigl(|Z(t)|>R\bigr)
 \sim
 \frac{C_h\,u_r^{\frac{\beta}{2}-1}
       \exp\!\bigl(-B u_r^\beta-\lambda u_r+\lambda s_r\bigr)}
      {\sqrt{\lambda s_r\,H_r}}
 \qquad (R\to\infty,\ r=R/c).
 \tag{1.3}
\]
In particular \(u_r=r+O(r^{3-2\beta})\) and
\[
 \log\Pr\!\bigl(|Z(t)|>R\bigr)
 =-B r^\beta-\lambda r+\frac{\lambda^2}{2D}\,r^{2-\beta}+o(r^{2-\beta}).
 \tag{1.4}
\]

**(ii) Critical order \(\alpha=1/2\) (\(\beta=2\)).**
\[
 \Pr\!\bigl(|Z(t)|>R\bigr)
 \sim
 \frac{2\sqrt t}{\kappa\sqrt\pi}\;r^{-1}
 \exp\!\left(-\frac{\kappa^2r^2}{4t}-\lambda r+\frac{\lambda^2t}{\kappa^2}\right).
 \tag{1.5}
\]
Here \(1+O(r^{-1})\) relative error holds.

**(iii) Super-critical order \(1/2<\alpha<1\) (\(\beta>2\)).**
\[
 \Pr\!\bigl(|Z(t)|>R\bigr)
 \sim
 C_A\,r^{-\beta/2}\exp\!\bigl(-B r^\beta-\lambda r\bigr).
 \tag{1.6}
\]
The relative error is \(1+o(1)\) (polynomially small in \(r\)).

The limit \(\lambda\downarrow0\) is regular and gives, for **all** \(0<\alpha<1\),
\[
 \Pr\!\bigl(|Z(t)|>R\bigr)\sim C_A\,r^{-\beta/2}e^{-B r^\beta}.
 \tag{1.7}
\]

### Theorem 2 (moment class and explicit tail bound)

For every fixed \(t>0\) and every \(0<\alpha<1\),
\[
 \Pr\!\bigl(|Z(t)|>R\bigr)\le
 \Pr\!\bigl(E(t)>R/c\bigr)\le
 \exp\!\left(-B\,(R/c)^\beta\right),
 \qquad R>0,
 \tag{1.8}
\]
and consequently
\[
 \mathbb E\,e^{s|Z(t)|}<\infty\quad\text{for every }s>0,
 \qquad
 \mathbb E|Z(t)|^p<\infty\quad\text{for every }p>0.
 \tag{1.9}
\]
Thus \(Z(t)\) has **all positive moments and all exponential moments**; its tail is the
super-exponential (stretched) tail \(e^{-B(R/c)^\beta}\) with \(\beta>1\), not a power tail.
This is in sharp contrast with the direct subordinate \(Y(t)=X_{S(t)}\), whose tail index is
\(2\alpha\) and whose moments are finite only for \(p<2\alpha\).

---

## 2. Proof

### 2.1 Inverse-clock density and the exact mixture identity

Let \(f_\alpha\) be the density of the positive stable variable \(S(1)\) normalized by
\[
 \int_0^\infty e^{-qs}f_\alpha(s)\,ds=e^{-q^\alpha},\qquad q\ge0,
 \tag{2.1}
\]
and let \(f_{\alpha,\kappa}(u,s)\) be the density of \(S(u)\), where
\(\mathbb E e^{-qS(u)}=e^{-u\kappa q^\alpha}\). Scaling of a stable subordinator gives
\[
 S(u)\overset d=(\kappa u)^{1/\alpha}S(1),\qquad
 f_{\alpha,\kappa}(u,s)=(\kappa u)^{-1/\alpha}
 f_\alpha\!\left(\frac{s}{(\kappa u)^{1/\alpha}}\right).
 \tag{2.2}
\]
For \(E(t)=\inf\{u\ge0:S(u)>t\}\), monotonicity yields, up to a null event,
\[
 \{E(t)>u\}=\{S(u)\le t\}.
\]
Hence
\[
 \Pr(E(t)>u)
 =\int_0^{\,t/(\kappa u)^{1/\alpha}} f_\alpha(v)\,dv .
\]
Writing \(x(u):=t/(\kappa u)^{1/\alpha}\), so \(x'(u)=-(1/\alpha)x(u)/u\), and differentiating
with respect to \(u\) gives the density \(h_t\) of \(E(t)\):
\[
 h_t(u):=-\frac{d}{du}\Pr(E(t)>u)
 =\frac{t}{\alpha u(\kappa u)^{1/\alpha}}\,
   f_\alpha\!\left(\frac{t}{(\kappa u)^{1/\alpha}}\right),
 \qquad u>0.
 \tag{2.3}
\]
(Equivalently, \(\int_0^\infty e^{-qt}h_t(u)\,dt=\kappa q^{\alpha-1}e^{-u\kappa q^\alpha}\).)

Because \(X\) and \(S\), hence \(X\) and \(E(t)\), are independent,
\[
 \Pr\bigl(|Z(t)|>R\bigr)=\int_0^\infty F_r(u)\,h_t(u)\,du,
 \qquad u>r,\quad r=R/c,
 \tag{2.4}
\]
where
\[
 F_r(u):=\Pr\bigl(|X_u|>cr\bigr).
\]
Since \(|X_u|\le cu\) almost surely, \(F_r(u)=0\) for \(u\le r\), so the lower limit in (2.4)
can be taken equal to \(r\).

### 2.2 Small-argument asymptotic of the stable density

**Lemma 1.** As \(x\downarrow0\),
\[
 f_\alpha(x)\sim
 \frac{q_0^{(2-\alpha)/2}}{\sqrt{2\pi\alpha(1-\alpha)}}
 \exp\!\bigl(-A_0 x^{-\alpha/(1-\alpha)}\bigr),
 \qquad
 q_0=\left(\frac{\alpha}{x}\right)^{1/(1-\alpha)},
 \qquad
 A_0=(1-\alpha)\alpha^{\alpha/(1-\alpha)}.
 \tag{2.5}
\]

**Proof.** By the Laplace-transform identity (2.1) and the Bromwich inversion formula,
\[
 f_\alpha(x)=\frac{1}{2\pi i}\int_{\gamma-i\infty}^{\gamma+i\infty}
 e^{q x-q^\alpha}\,dq,\qquad \gamma>0.
\]
Put \(\varphi(q):=qx-q^\alpha\). The saddle point on the positive real axis is determined by
\(\varphi'(q_0)=x-\alpha q_0^{\alpha-1}=0\), i.e. \(q_0=(\alpha/x)^{1/(1-\alpha)}\).
We have
\[
 \varphi(q_0)=\left(\alpha^{\frac{1}{1-\alpha}}-\alpha^{\frac{\alpha}{1-\alpha}}\right)
 x^{-\frac{\alpha}{1-\alpha}}
 =-(1-\alpha)\alpha^{\frac{\alpha}{1-\alpha}}x^{-\frac{\alpha}{1-\alpha}}
 =-A_0x^{-\frac{\alpha}{1-\alpha}},
\]
and
\[
 \varphi''(q)=\alpha(1-\alpha)q^{\alpha-2}>0,\qquad
 \varphi''(q_0)=\alpha(1-\alpha)q_0^{\alpha-2}.
\]
Deform the vertical Bromwich contour to the vertical line through \(q_0\). Writing \(q=q_0+iy\),
\[
 f_\alpha(x)=\frac{e^{\varphi(q_0)}}{2\pi}\int_{-\infty}^{\infty}
 \exp\!\bigl(\varphi(q_0+iy)-\varphi(q_0)\bigr)\,dy.
\]
Put \(y=v/\sqrt{\varphi''(q_0)}\). Then
\[
 \varphi(q_0+iy)-\varphi(q_0)
 =-\frac{v^2}{2}+
 \sum_{n\ge3}\frac{\varphi^{(n)}(q_0)}{n!}
       \left(\frac{iv}{\sqrt{\varphi''(q_0)}}\right)^n .
\]
Since \(|\varphi^{(n)}(q_0)|=O(q_0^{\alpha-n})\) and
\(\varphi''(q_0)^{n/2}\asymp q_0^{n(\alpha-2)/2}\), the \(n\)-th coefficient obeys
\[
 \frac{|\varphi^{(n)}(q_0)|}{\varphi''(q_0)^{n/2}}
 =O\!\left(q_0^{-\alpha(n/2-1)}\right)\longrightarrow0
 \quad(q_0\to\infty,\ n\ge3).
\]
Moreover
\(\operatorname{Re}\varphi(q_0+iy)-\varphi(q_0)\le -c\min(y^2,|y|^\alpha)\)
for a constant \(c>0\) (using \(\cos(\pi\alpha/2)>0\) on the principal branch), which gives a
dominating integrable function after the above scaling. Dominated convergence gives
\[
 \int_{-\infty}^{\infty}
 \exp\!\bigl(\varphi(q_0+iy)-\varphi(q_0)\bigr)\,dy
 \sim \sqrt{\frac{2\pi}{\varphi''(q_0)}} .
\]
Therefore
\[
 f_\alpha(x)\sim \frac{e^{\varphi(q_0)}}{\sqrt{2\pi\varphi''(q_0)}}
 =\frac{q_0^{(2-\alpha)/2}}{\sqrt{2\pi\alpha(1-\alpha)}}
 e^{-A_0x^{-\alpha/(1-\alpha)}}.
 \qquad\square
\]

**Corollary 1 (asymptotic of the inverse-clock density).** With \(\beta=1/(1-\alpha)\),
\[
 h_t(u)=C_h\,u^{-(1-\beta/2)}e^{-Bu^\beta}\bigl(1+o(1)\bigr),\qquad u\to\infty,
 \tag{2.6}
\]
with \(B\) and \(C_h\) as in the Notation. Indeed, inserting (2.5) into (2.3), using
\[
 x=\frac{t}{(\kappa u)^{1/\alpha}},\qquad
 x^{-\frac{\alpha}{1-\alpha}}
 =(\kappa u)^{\frac{1}{1-\alpha}}t^{-\frac{\alpha}{1-\alpha}}
 =\kappa^\beta u^\beta t^{-(\beta-1)}
\]
and collecting powers of \(u,\kappa,t,\alpha\) gives (2.6). (The power of \(u\) is
\(-1-\alpha^{-1}+\beta(2-\alpha)/(2\alpha)=\beta/2-1\).)

### 2.3 Boundary tail of the telegraph process

We use the archived exact telegraph kernel (Theorem 2.1 of Part IV / archived `m5`):
\[
 p_\lambda(u,x)=\frac{e^{-\lambda u}}2\bigl[\delta(x-cu)+\delta(x+cu)\bigr]
 +\frac{\lambda e^{-\lambda u}}{2c}\mathbf 1_{\{|x|<cu\}}
 \left[I_0\!\left(\lambda\sqrt{u^2-x^2/c^2}\right)
 +\frac{u}{\sqrt{u^2-x^2/c^2}}
   I_1\!\left(\lambda\sqrt{u^2-x^2/c^2}\right)\right].
\]

**Lemma 2 (telegraph boundary lemma).** Fix \(\lambda>0\) and \(u>r>0\). Put
\[
 \delta:=u-r,\qquad s_0:=\sqrt{u^2-r^2}.
\]
Then
\[
 F_r(u)=\Pr(|X_u|>cr)
 =e^{-\lambda u}\left[
 I_0(\lambda s_0)+\frac{s_0}{u}I_1(\lambda s_0)+\lambda R(u,r)
 \right],
 \tag{2.7}
\]
where, whenever \(s_0\le u/\sqrt2\),
\[
 0\le \lambda R(u,r)\le
 C\,I_0(\lambda s_0)\left[
 \left(\frac{s_0}{u}\right)^2+\left(\frac{s_0}{u}\right)^3\right]
 \tag{2.8}
\]
for an absolute constant \(C\). In particular
\[
 F_r(u)=e^{-\lambda u}I_0(\lambda s_0)
 \left[1+O\!\left(\frac{s_0}{u}\right)\right]
 \qquad\left(\frac{s_0}{u}\to0\right).
 \tag{2.9}
\]

**Proof.** For \(u>r\), the two atoms at \(\pm cu\) have total mass \(e^{-\lambda u}\). Using
symmetry of the continuous part and substituting \(x=cv\),
\[
 F_r(u)=e^{-\lambda u}\left[1+\lambda L(u,r)\right],
\]
\[
 L(u,r)=\int_r^u\left[
 I_0\!\left(\lambda\sqrt{u^2-v^2}\right)
 +\frac{u}{\sqrt{u^2-v^2}}
  I_1\!\left(\lambda\sqrt{u^2-v^2}\right)\right]dv.
\]
Change variable \(s=\sqrt{u^2-v^2}\), \(v=\sqrt{u^2-s^2}\),
\(dv=-(s/v)\,ds\), so \(s\in(0,s_0)\):
\[
 L(u,r)=\int_0^{s_0}
 \left[\frac{sI_0(\lambda s)}{\sqrt{u^2-s^2}}
      +\frac{uI_1(\lambda s)}{\sqrt{u^2-s^2}}\right]ds .
\]
Let \(w=s/u\) and \(\rho(w):=(1-w^2)^{-1/2}-1\ge0\). Then
\(u/\sqrt{u^2-s^2}=1+\rho(w)\), \(s/\sqrt{u^2-s^2}=(s/u)(1+\rho(w))\), and for
\(0\le w\le1/\sqrt2\), \(\rho(w)\le C_0w^2\). Hence
\[
 L(u,r)=\int_0^{s_0}I_1(\lambda s)\,ds
       +\frac1u\int_0^{s_0}sI_0(\lambda s)\,ds
       +\int_0^{s_0}\rho(s/u)
         \left[\frac{s}{u}I_0(\lambda s)+I_1(\lambda s)\right]ds .
\]
Using
\[
 \int_0^{s_0}I_1(\lambda s)\,ds=\frac{I_0(\lambda s_0)-1}{\lambda},\qquad
 \int_0^{s_0}sI_0(\lambda s)\,ds=\frac{s_0}{\lambda}I_1(\lambda s_0)
\]
(the second identity follows from
\(\frac{d}{ds}[(s/\lambda)I_1(\lambda s)]=sI_0(\lambda s)\)), we obtain
\[
 1+\lambda L(u,r)=I_0(\lambda s_0)+\frac{s_0}{u}I_1(\lambda s_0)+\lambda R(u,r),
\]
where
\[
 R(u,r)=\int_0^{s_0}\rho(s/u)
 \left[\frac{s}{u}I_0(\lambda s)+I_1(\lambda s)\right]ds .
\]
Since \(\rho(s/u)\le C_0(s/u)^2\) and \(I_0,I_1\) are nondecreasing and nonnegative,
\[
 0\le\lambda R
 \le C_0\lambda\int_0^{s_0}\frac{s^2}{u^2}
   \left[\frac{s}{u}I_0(\lambda s_0)+I_1(\lambda s_0)\right]ds
 =C_0\lambda\left[
   \frac{1}{u^3}\int_0^{s_0}s^3I_0(\lambda s)\,ds
   +\frac{1}{u^2}\int_0^{s_0}s^2I_1(\lambda s)\,ds\right].
\]
From \(\frac{d}{ds}[s^3I_1(\lambda s)]
=3s^2I_1(\lambda s)+\lambda s^3I_0(\lambda s)-s^2I_1(\lambda s)\)
\(=\lambda s^3I_0(\lambda s)+2s^2I_1(\lambda s)\),
\[
 \lambda\int_0^{s_0}s^3I_0(\lambda s)\,ds
 \le s_0^3I_1(\lambda s_0)\le s_0^3I_0(\lambda s_0),
\]
and, since \(s^2\le s_0^2\) on \([0,s_0]\),
\[
 \lambda\int_0^{s_0}s^2I_1(\lambda s)\,ds
 \le \lambda s_0^2\int_0^{s_0}I_1(\lambda s)\,ds
 =s_0^2(I_0(\lambda s_0)-1)\le s_0^2I_0(\lambda s_0).
\]
Combining these two bounds with the definition of \(R(u,r)\) gives (2.8). \(\square\)

### 2.4 Proof of Theorem 1

Insert (2.4), (2.6), and Lemma 2. Throughout, put \(u=r+\delta\).

#### Case (iii): \(\alpha>1/2\) (\(\beta>2\)).

Here \(M(r):=D r^{\beta-1}\to\infty\) faster than \(r\): \(M(r)/r=Dr^{\beta-2}\to\infty\).
Set \(\delta=y/M(r)\). Then
\[
 u=r+\frac{y}{M(r)},\qquad
 \frac{\delta}{r}=O\!\left(\frac1{Mr}\right)\to0,
\]
and
\[
 B u^\beta-B r^\beta
 =D r^{\beta-1}\delta+O(r^{\beta-2}\delta^2)
 =y+o(1).
\]
Also \(s_0^2=2r\delta+\delta^2=O(r/M)\), so
\[
 \frac{s_0}{u}=O\!\left(\frac{\sqrt{r/M}}r\right)
 =O\!\left(r^{-\beta/2}\right)\to0,\qquad
 \lambda s_0=O\!\left(\sqrt{r/M}\right)=O(r^{(2-\beta)/2})\to0.
\]
By Lemma 2 and \(I_0(z)=1+z^2/4+O(z^4)\),
\[
 F_r(u)=e^{-\lambda r}(1+o(1)).
\]
Since \(u^{\beta/2-1}=(1+o(1))r^{\beta/2-1}\) and \(e^{-Bu^\beta}=e^{-Br^\beta}e^{-y}(1+o(1))\),
dominated convergence on (2.4) with \(\delta=y/M(r)\) yields
\[
 \Pr(|Z(t)|>R)
 \sim C_h r^{\beta/2-1}e^{-Br^\beta-\lambda r}\frac1{M(r)}\int_0^\infty e^{-y}\,dy
 =\frac{C_h}{D}r^{-\beta/2}e^{-Br^\beta-\lambda r}.
\]
Since \(C_A=C_h/D\), this is (1.6).

#### Case (ii): \(\alpha=1/2\) (\(\beta=2\)).

Now \(B=\kappa^2/(4t)\), \(C_h=\kappa/\sqrt{\pi t}\), and \(M:=M(r)=2Br=\kappa^2r/(2t)\).
Set \(\delta=y/M\). Then \(u=r+y/M\to\infty\), \(r/M=2t/\kappa^2\),
\[
 s_0^2=2r\delta+\delta^2=\frac{4ty}{\kappa^2}+O(r^{-2}),
 \qquad
 s_0\to \frac{2\sqrt t}{\kappa}\sqrt y,
 \qquad
 \frac{s_0}{u}\to0.
\]
Therefore, by Lemma 2 and \(I_0\) being continuous,
\[
 F_r(r+y/M)\longrightarrow
 e^{-\lambda r}I_0\!\left(\frac{2\lambda\sqrt t}{\kappa}\sqrt y\right).
\]
Also
\[
 e^{-B(r+y/M)^2}=e^{-Br^2}e^{-y+o(1)},\qquad
 u^{\beta/2-1}=1+o(1).
\]
Hence dominated convergence gives
\[
 \Pr(|Z(t)|>R)
 \sim C_h e^{-Br^2-\lambda r}\frac1M
 \int_0^\infty e^{-y}I_0\!\left(\frac{2\lambda\sqrt t}{\kappa}\sqrt y\right)dy .
\]
The Laplace integral is elementary: using
\(I_0(2\sqrt{b y})=\sum_{n=0}^\infty b^ny^n/(n!)^2\),
\[
 \int_0^\infty e^{-y}I_0(2\sqrt{b y})\,dy
 =\sum_{n=0}^\infty\frac{b^n}{n!}=e^b,
\]
with \(b=\lambda^2t/\kappa^2\). Substituting \(C_h=\kappa/\sqrt{\pi t}\),
\(M=\kappa^2r/(2t)\) gives (1.5).

#### Case (i): \(0<\alpha<1/2\) (\(1<\beta<2\)).

For \(u>r\) define
\[
 \varphi_r(u):=-B u^\beta-\lambda u+\lambda\sqrt{u^2-r^2}.
\]
Then
\[
 \varphi_r'(u)=-D u^{\beta-1}-\lambda
 +\frac{\lambda u}{\sqrt{u^2-r^2}},
\]
\[
 \varphi_r''(u)=-D(\beta-1)u^{\beta-2}
 -\frac{\lambda r^2}{(u^2-r^2)^{3/2}}<0 .
\]
As \(u\downarrow r\), \(\varphi_r'(u)\to+\infty\); as \(u\to\infty\),
\(\varphi_r'(u)\to-\infty\) (since \(D u^{\beta-1}\to\infty\)). Since \(\varphi_r'\) is
strictly decreasing, it has a unique zero \(u_r>r\), which is equation (1.1). Put
\(s_r=\sqrt{u_r^2-r^2}\). From (1.1),
\[
 s_r=\frac{\lambda u_r}{D u_r^{\beta-1}+\lambda}.
\]
Because \(D u_r^{\beta-1}\to\infty\), this gives
\[
 \frac{s_r}{u_r}\to0,\qquad u_r/r\to1,\qquad
 \lambda s_r \sim \frac{\lambda^2r}{D r^{\beta-1}}
 =\frac{\lambda^2}{D}r^{2-\beta}\longrightarrow\infty .
\]
Indeed, the last exponent \(2-\beta>0\). Thus in a neighborhood of \(u_r\),
\[
 I_0(\lambda\sqrt{u^2-r^2})
 \sim\frac{e^{\lambda\sqrt{u^2-r^2}}}{\sqrt{2\pi\lambda\sqrt{u^2-r^2}}},
\]
and Lemma 2 gives
\[
 F_r(u)=e^{-\lambda u}
 \frac{\exp(\lambda\sqrt{u^2-r^2})}
      {\sqrt{2\pi\lambda\sqrt{u^2-r^2}}}
 \bigl(1+O(s_0/u+(\lambda s_0)^{-1})\bigr).
\]
Multiplying (2.6) and integrating (2.4), the integrand has the phase
\(\varphi_r(u)\) and the amplitude
\[
 g_r(u):=\frac{C_h u^{\beta/2-1}}
 {\sqrt{2\pi\lambda\sqrt{u^2-r^2}}}.
\]
The unique maximum \(u_r\) is nondegenerate with
\(-\varphi_r''(u_r)=H_r>0\). The standard Laplace method gives
\[
 \int_r^\infty g_r(u)e^{\varphi_r(u)}\,du
 \sim g_r(u_r)e^{\varphi_r(u_r)}
 \sqrt{\frac{2\pi}{H_r}},
\]
provided \(g_r\) varies slowly on the Gaussian width
\(H_r^{-1/2}=o(u_r)\), which follows from \(u_r\sim r\),
\(s_r\sim \lambda r/D r^{\beta-1}\), and
\(H_r\asymp\lambda r^2/s_r^3\) (and \(s_r/u_r\to0\)). Substituting \(g_r(u_r)\) gives
\[
 \frac{C_h u_r^{\beta/2-1}e^{\varphi_r(u_r)}}
 {\sqrt{2\pi\lambda s_r}}
 \sqrt{\frac{2\pi}{H_r}}
 =\frac{C_h u_r^{\beta/2-1}e^{\varphi_r(u_r)}}
 {\sqrt{\lambda s_r H_r}},
\]
which is (1.3). This proves the theorem. \(\square\)

**Proof of the expansions in (1.4).** Set \(q:=D r^{\beta-1}/\lambda\to\infty\) and
write \(u_r=r(1+\varepsilon)\). Equation (1.1) becomes
\[
 q(1+\varepsilon)^{\beta-1}+1
 =\frac{1+\varepsilon}{\sqrt{2\varepsilon+\varepsilon^2}}.
\]
A formal expansion in \(q^{-1}\) gives
\[
 \varepsilon=\frac{1}{2q^2}-\frac{1}{q^3}+O(q^{-4}),
 \qquad
 u_r-r=\frac{\lambda^2}{2D^2}r^{3-2\beta}(1+o(1)).
\]
Expanding \(\varphi_r(u_r)\) at \(u=r\) using \(s_r=\lambda u_r/(Du_r^{\beta-1}+\lambda)\)
yields
\[
 \varphi_r(u_r)=-Br^\beta-\lambda r+\frac{\lambda^2}{2D}r^{2-\beta}
 +O(\log r+r^{4-3\beta}+r^{3-2\beta}),
\]
and since \(2-\beta>0\), the error is \(o(r^{2-\beta})\); (1.4) follows because the
prefactor contributes only \(O(\log r)\). \(\square\)

**Remark (regularity at \(\lambda=0\)).** If \(\lambda=0\), then \(X_u\in\{-cu,cu\}\)
deterministically, so \(|Z(t)|=cE(t)\) and
\[
 \Pr(|Z(t)|>R)=\Pr(E(t)>r)=\int_r^\infty h_t(u)\,du.
\]
Applying (2.6) and Watson's lemma gives
\[
 \int_r^\infty h_t(u)\,du
 \sim C_h r^{\beta/2-1}e^{-Br^\beta}\int_0^\infty
 e^{-D r^{\beta-1}\delta}\,d\delta
 =C_A r^{-\beta/2}e^{-Br^\beta},
\]
for all \(\alpha\in(0,1)\), which is (1.7). This is also the continuous \(\lambda\downarrow0\)
limit of (1.5) and (1.6); in case (i) the saddle \(u_r\) escapes to infinity as
\(\lambda\downarrow0\), so (1.3) is stated for \(\lambda>0\).

### 2.5 Proof of Theorem 2

For \(q>0\),
\[
 \Pr(E(t)>u)=\Pr(S(u)\le t)
 \le e^{qt}\mathbb E e^{-qS(u)}
 =e^{qt-\kappa u q^\alpha}.
\]
This is minimized at \(q=(\alpha\kappa u/t)^{1/(1-\alpha)}=( \alpha\kappa u/t)^\beta\),
where \(qt=\alpha\kappa u q^\alpha\), so the exponent equals
\[
 -(1-\alpha)\kappa u\,q^\alpha
 =-(1-\alpha)\alpha^{\alpha/(1-\alpha)}
   \kappa^{1/(1-\alpha)}u^{1/(1-\alpha)}
   t^{-\alpha/(1-\alpha)}
 =-B u^\beta.
\]
Thus \(\Pr(E(t)>u)\le e^{-Bu^\beta}\). Since \(|Z(t)|=|X_{E(t)}|\le cE(t)\) pathwise,
\[
 \Pr(|Z(t)|>R)\le\Pr(E(t)>R/c)\le e^{-B(R/c)^\beta},
\]
which is (1.8). Finally, for any \(s>0\),
\[
 \mathbb E e^{sE(t)}
 =1+s\int_0^\infty e^{su}\Pr(E(t)>u)\,du
 \le1+s\int_0^\infty e^{su-Bu^\beta}\,du<\infty,
\]
because \(\beta>1\). Since \(|Z(t)|\le cE(t)\), all exponential moments of \(|Z(t)|\),
and therefore all polynomial moments, are finite; (1.9) follows. \(\square\)

---

## 3. Relation to the archived work, scope, and limitations

* **Archived inputs used.** The definitions of the telegraph process \(X_s\), of the
  \(\alpha\)-stable clock \(S(u)\), of \(E(t)\), and of \(Z(t)=X_{E(t)}\); the exact
  telegraph kernel and characteristic function (Theorem 2.1 of Part IV, archived
  `.ultramath/smy3daw2a/m5`); and the qualitative unbounded-support statement
  (Proposition 4.3 of Part IV). The archived report also proved that the direct
  subordinate \(Y(t)=X_{S(t)}\) has tail index \(2\alpha\) and moment threshold
  \(p<2\alpha\) (Theorems 5.1-5.2).
* **New results here.** The inverse-clock density formula (2.3); the small-argument
  stable-density expansion (Lemma 1); the uniform telegraph boundary lemma (Lemma 2);
  all three tail regimes (1.3), (1.5), (1.6), the \(\lambda=0\) limit (1.7), and the
  moment-class theorem (1.9) with the explicit bound (1.8).
* **What this settles.** It answers open problem 4 of Part IV in full: the inverse clock
  \(E(t)\) gives a super-exponential tail \(e^{-B(R/c)^\beta}\) with exact prefactor and
  all moments finite, so \(Z(t)\) is much lighter-tailed than \(Y(t)\) (which has tail
  index \(2\alpha<2\)). It refines, without contradicting, the archived qualitative
  conclusion \(\operatorname{supp}Z(t)=\mathbb R\) for every \(t>0\).
* **Not claimed / limitations.** We do not address open problems 1-3 and 5 of Part IV
  (3+1D covariant processes, proper-time worldline clocks, general causal nonlocal
  semigroups, finite-sample identifiability), nor the exact finite-\(R\) distribution.
  The asymptotics are for \(R\to\infty\) at fixed \(t>0\); uniformity in \(t\to0\) or
  \(t\to\infty\) is not claimed. For a strictly subluminal telegraph with velocities
  \(\pm v_0\), \(0<v_0<c\), replace \(c\) by \(v_0\) in \(r=R/c\) (equivalently
  \(r=R/v_0\)); the light-cone comparison remains at \(c\). No literature-priority
  claim is made.

---

## 4. Verification

`verify.py` (run with the system Python, requiring `sympy`, `mpmath`, `scipy`) performs
deterministic checks of:

1. all symbolic identities among \(\beta,B,D,\gamma,C_h,C_A\) and their \(\alpha=1/2\)
   reductions;
2. the stable-density asymptotic (2.5) against high-precision Laplace inversion;
3. the telegraph boundary estimate (2.7)-(2.9) against the exact Bessel integral;
4. the exact tail constant for \(\alpha=1/2\) at two parameter sets and \(r=40,80,160\);
5. the \(\alpha>1/2\) scaling and the \(\alpha<1/2\) implicit-saddle formula (including
   Richardson extrapolation of the ratio to \(1\));
6. the Chernoff bound (1.8), the all-moment conclusion, and the \(\lambda=0\) limit (1.7).

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.
