# Cusp asymptotics of the fractional \(q\)-Airy transform and a product/eta obstruction at irrational order

**Member m5, swarm `smy591bsg`, direction `d4`.**

All statements below are unconditional. The two imported analytic inputs are the archived exact transform (5.3) of volume I `m3` and the archived cusp lemma/class \(\mathcal G\) of swarm `smy57ytle` `m4`; the remaining arguments (uniform \(q\)-Gamma asymptotics, the phase function, the tail bounds, the lattice Laplace lemma and the obstruction corollary) are proved here. Classical inputs are listed in `sources.md`. Deterministic numerical checks are in `verify.py`; `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 0. Result in brief

Let \(0<q<1\) and \(\alpha>0\). Put
\[
  \mathcal A_q(x):=\sum_{n=0}^{\infty}\frac{q^{n^2}}{(q;q)_n}x^n=A_q(-x),
\]
where \(A_q\) is Ramanujan's entire \(q\)-Airy function, and let \(I_q^\alpha\) be the Al--Salam fractional \(q\)-integral
\[
  (I_q^\alpha f)(x)=\frac{x^{\alpha-1}}{\Gamma_q(\alpha)}
  \int_0^x(qt/x;q)_{\alpha-1}f(t)\,d_qt,
  \qquad
  \int_0^x g(t)\,d_qt:=x(1-q)\sum_{k=0}^{\infty}q^k g(xq^k).
\tag{0.1}
\]
Define the radial q-Airy transform at \(x=1\):
\[
  F_\alpha(q):=I_q^\alpha\mathcal A_q(1).
\tag{0.2}
\]
By volume I `m3`, Theorem 5.1, formula (5.3) (the archived input (A1) below),
\[
  F_\alpha(q)=\frac{1}{\Gamma_q(1+\alpha)}
    \sum_{n=0}^{\infty}\frac{q^{n^2}}{(q^{1+\alpha};q)_n}.
\tag{0.3}
\]
Write \(q=e^{-t}\), \(t\to0^{+}\), and put
\[
  \varphi:=\frac{1+\sqrt5}{2}.
\]

**Theorem A (cusp asymptotics of the fractional q-Airy transform).**
For every \(\alpha>0\), as \(t\to0^{+}\),
\[
  F_\alpha(e^{-t})
   =\frac{\varphi^{2\alpha+1}}{\sqrt{2+\varphi}}\;
      t^\alpha e^{\pi^2/(15t)}\bigl(1+O_\alpha(t)\bigr)
   =5^{-1/4}\varphi^{\,2\alpha+1/2}\;
      t^\alpha e^{\pi^2/(15t)}\bigl(1+O_\alpha(t)\bigr).
\tag{0.4}
\]
The \(O_\alpha(t)\) is uniform for \(\alpha\) in any compact subset of \((0,\infty)\). In particular the leading constant is the explicit algebraic number
\[
  C(\alpha):=\frac{\varphi^{2\alpha+1}}{\sqrt{2+\varphi}}
  =5^{-1/4}\varphi^{\,2\alpha+1/2}.
\tag{0.5}
\]

**Theorem B (no product/eta evaluation at irrational order).**
Let \(\mathcal G\) be the class of finite \(\mathbb C\)-linear combinations of functions of the form
\[
  R(q^{1/M})\prod_{\nu=1}^{r}(q^{a_\nu};q^{b_\nu})_\infty^{m_\nu},
\tag{0.6}
\]
where \(M\ge1\), \(r\ge0\) are integers, \(R\) is a rational function, \(a_\nu,b_\nu\in\mathbb Q_{>0}\) and \(m_\nu\in\mathbb Z\) are fixed (the class of archived swarm `smy57ytle` `m4`, which contains all finite rational combinations of eta quotients). Then
\[
  \alpha\in\mathbb R_{>0}\setminus\mathbb Q
  \quad\Longrightarrow\quad
  F_\alpha\notin\mathcal G .
\tag{0.7}
\]
Thus the open product/eta evaluation question for the Ramanujan \(q\)-Airy transform of volume I `m3` has a negative answer for every irrational order \(\alpha>0\), in the precise class \(\mathcal G\).

**Remark C (the product case \(\alpha=0\) and Rogers--Ramanujan).**
At \(\alpha=0\), \(I_q^0=\mathrm{id}\) and
\[
  F_0(q)=\mathcal A_q(1)=A_q(-1)
   =\sum_{n=0}^{\infty}\frac{q^{n^2}}{(q;q)_n}
   =\frac{1}{(q;q^5)_\infty(q^4;q^5)_\infty}
\tag{0.8}
\]
by the first Rogers--Ramanujan identity (classical). Its cusp asymptotic is
\[
  F_0(e^{-t})=\frac{1}{2\sin(\pi/5)}\,e^{\pi^2/(15t)}\bigl(1+O(t)\bigr),
  \qquad
  \frac{1}{2\sin(\pi/5)}
  =5^{-1/4}\varphi^{1/2}=C(0),
\tag{0.9}
\]
so (0.4) is consistent with the exact product at \(\alpha=0\). The rational orders \(\alpha>0\) (in particular \(\alpha=1\)) are not decided by Theorem B.

---

## 1. Notation and imported inputs

We use the volume I `m3` conventions
\[
  (a;q)_n:=\prod_{k=0}^{n-1}(1-aq^k),\qquad
  (a;q)_\infty:=\prod_{k=0}^{\infty}(1-aq^k),
\]
\[
  \Gamma_q(z):=(1-q)^{1-z}\frac{(q;q)_\infty}{(q^z;q)_\infty},
  \qquad
  \frac{1}{\Gamma_q(z)}=(1-q)^{z-1}\frac{(q^z;q)_\infty}{(q;q)_\infty}.
\tag{1.1}
\]
The operator \(I_q^\alpha\) is (0.1). We import:

* **(A1)** Volume I `m3`, Theorem 5.1, formula (5.3): for \(0<q<1\), \(\alpha>0\) and all \(x\in\mathbb C\),
  \[
    I_q^\alpha\mathcal A_q(x)
     =\frac{x^\alpha}{\Gamma_q(1+\alpha)}
       \sum_{n=0}^{\infty}\frac{q^{n^2}}{(q^{1+\alpha};q)_n}x^n.
  \tag{1.2}
  \]
  At \(x=1\) this is (0.3).

* **(A2)** Swarm `smy57ytle` `m4`, class \(\mathcal G\) and Lemma 4.2: if \(G\in\mathcal G\) and \(G\not\equiv0\), then there exist \(c\ne0\), \(A\in\pi^2\mathbb Q\) and \(\beta\in\mathbb Q\) such that
  \[
    G(e^{-t})=c\,t^\beta e^{-A/t}\bigl(1+o(1)\bigr),
    \qquad t\to0^{+}.
  \tag{1.3}
  \]
  We also use the archived Lemma 4.1 of the same report in Remark C:
  \[
    (q^a;q^b)_\infty
      =\frac{\sqrt{2\pi}}{\Gamma(a/b)}(bt)^{1/2-a/b}
        e^{-\pi^2/(6bt)}\bigl(1+O(t)\bigr)
    \qquad(a,b>0).
  \tag{1.4}
  \]

Classical facts used: Euler--Maclaurin summation with remainder; the modular transformation of the Dedekind eta function, yielding
\[
  (e^{-t};e^{-t})_\infty=\sqrt{\frac{2\pi}{t}}\,
    e^{-\pi^2/(6t)+t/24}\bigl(1+O(e^{-4\pi^2/t})\bigr);
\tag{1.5}
\]
the dilogarithm identities (Euler reflection, Landen, duplication); the reflection formula for \(\Gamma\); and, only in Remark C, the first Rogers--Ramanujan identity. Full references are in `sources.md`.

We write \(\operatorname{Li}_2(z)=\sum_{k\ge1}z^k/k^2\) for \(0<z<1\).

---

## 2. Exact representations of \(F_\alpha\)

**Lemma 2.1.** For \(0<q<1\) and \(\alpha>0\),
\[
  F_\alpha(q)
   =\sum_{n=0}^{\infty}\frac{q^{n^2}(1-q)^{-n}}{\Gamma_q(n+1+\alpha)}
   =\frac{(1-q)^\alpha}{(q;q)_\infty}
     \sum_{n=0}^{\infty}q^{n^2}(q^{n+1+\alpha};q)_\infty .
\tag{2.1}
\]

*Proof.* From (1.1),
\[
  \Gamma_q(n+1+\alpha)
   =\Gamma_q(1+\alpha)\frac{(q^{1+\alpha};q)_n}{(1-q)^n},
\]
so
\[
  \frac{1}{\Gamma_q(1+\alpha)(q^{1+\alpha};q)_n}
   =\frac{(1-q)^{-n}}{\Gamma_q(n+1+\alpha)}.
\]
Inserting this in (0.3) gives the first equality of (2.1). For the second, apply (1.1) with \(z=n+1+\alpha\):
\[
  \frac{1}{\Gamma_q(n+1+\alpha)}
   =(1-q)^{n+\alpha}\frac{(q^{n+1+\alpha};q)_\infty}{(q;q)_\infty},
\]
and multiply by \((1-q)^{-n}q^{n^2}\). \(\square\)

---

## 3. Uniform \(q\)-Gamma asymptotic and the summand

**Lemma 3.1 (uniform q-Gamma asymptotic).** Let \(\alpha>0\) and let \(K\subset(0,\infty)\) be compact. For \(n\ge0\) with \(y:=tn\in K\),
\[
  \frac{1}{\Gamma_{e^{-t}}(n+1+\alpha)}
   =(2\pi)^{-1/2}t^{n+\alpha+1/2}e^{-y/2}
     (1-e^{-y})^{-(\alpha+1/2)}
     \exp\!\Bigl(\frac{\pi^2/6-\operatorname{Li}_2(e^{-y})}{t}\Bigr)
     \bigl(1+O_{K,\alpha}(t)\bigr).
\tag{3.1}
\]

*Proof.* Put \(q=e^{-t}\), \(z:=n+1+\alpha\), \(x:=tz=y+t(1+\alpha)\). We have
\[
  \Gamma_q(z)=(1-e^{-t})^{1-z}
    \frac{(e^{-t};e^{-t})_\infty}{(e^{-x};e^{-t})_\infty}.
\tag{3.2}
\]
First, by (1.5),
\[
  (e^{-t};e^{-t})_\infty
   =\sqrt{\frac{2\pi}{t}}\,e^{-\pi^2/(6t)}
     \bigl(1+O(t)\bigr),
\tag{3.3}
\]
uniformly for small \(t>0\).

Next we expand \(\log(e^{-x};e^{-t})_\infty\). Put \(G_x(u):=\log(1-e^{-x}e^{-u})\). Then
\[
  \log(e^{-x};e^{-t})_\infty
   =\sum_{j=0}^{\infty}G_x(tj).
\]
Euler--Maclaurin applied to this sum gives, uniformly for \(x\) in a compact subset of \((0,\infty)\),
\[
  \sum_{j=0}^{\infty}G_x(tj)
   =\frac1t\int_0^\infty G_x(u)\,du
     +\frac12G_x(0)-\frac{t}{12}G_x'(0)+O_K(t^2).
\]
Here \(\int_0^\infty G_x(u)\,du=-\operatorname{Li}_2(e^{-x})\), \(G_x(0)=\log(1-e^{-x})\) and
\(G_x'(0)=e^{-x}/(1-e^{-x})\). The \(O_K(t^2)\) is uniform because \(G_x''(u)=-a e^{-u}/(1-ae^{-u})^2\) with \(a=e^{-x}\) bounded away from \(0\) and \(1\) on the compact \(x\)-range. Hence
\[
  \log(e^{-x};e^{-t})_\infty
   =-\frac1t\operatorname{Li}_2(e^{-x})
     +\frac12\log(1-e^{-x})
     -\frac{t}{12}\frac{e^{-x}}{1-e^{-x}}
     +O_K(t^2).
\tag{3.4}
\]

For the first factor of (3.2), using \(\log(1-e^{-t})=\log t-t/2+O(t^2)\) and \(tz=x\),
\[
  (1-e^{-t})^{1-z}
   =t^{1-z}\exp\!\Bigl((1-z)\bigl(-t/2+O(t^2)\bigr)\Bigr)
   =t^{1-z}e^{x/2}\bigl(1+O_K(t)\bigr),
\tag{3.5}
\]
because \((1-z)(-t/2)=x/2-t/2\) and \(zt^2=O(t)\).

Combining (3.2), (3.3), (3.4), (3.5) yields
\[
  \Gamma_q(z)=\sqrt{2\pi}\,t^{1/2-z}e^{x/2}
    (1-e^{-x})^{-1/2}
    \exp\!\Bigl(\frac{\operatorname{Li}_2(e^{-x})-\pi^2/6}{t}\Bigr)
    \bigl(1+O_K(t)\bigr).
\]
Therefore
\[
  \frac1{\Gamma_q(z)}=(2\pi)^{-1/2}t^{z-1/2}e^{-x/2}
    (1-e^{-x})^{1/2}
    \exp\!\Bigl(\frac{\pi^2/6-\operatorname{Li}_2(e^{-x})}{t}\Bigr)
    \bigl(1+O_K(t)\bigr).
\tag{3.6}
\]
Now \(x=y+t(1+\alpha)\). Since \(z-1/2=n+\alpha+1/2\),
\(e^{-x/2}=e^{-y/2}(1+O(t))\), \((1-e^{-x})^{1/2}=(1-e^{-y})^{1/2}(1+O(t))\), and, because
\(\frac{d}{ds}\operatorname{Li}_2(e^{-s})=\log(1-e^{-s})\),
\[
  \operatorname{Li}_2(e^{-x})
   =\operatorname{Li}_2(e^{-y})
     +t(1+\alpha)\log(1-e^{-y})+O_K(t^2).
\]
Substituting into (3.6),
\[
  \exp\!\Bigl(\frac{\pi^2/6-\operatorname{Li}_2(e^{-x})}{t}\Bigr)
   =\exp\!\Bigl(\frac{\pi^2/6-\operatorname{Li}_2(e^{-y})}{t}\Bigr)
     (1-e^{-y})^{-(1+\alpha)}\bigl(1+O_K(t)\bigr).
\]
Multiplying the powers of \(1-e^{-y}\),
\((1-e^{-y})^{1/2}(1-e^{-y})^{-(1+\alpha)}
 =(1-e^{-y})^{-(\alpha+1/2)}\),
proves (3.1). \(\square\)

Define the summand
\[
  T_n(t,\alpha):=\frac{e^{-tn^2}(1-e^{-t})^{-n}}
    {\Gamma_{e^{-t}}(n+1+\alpha)},\qquad
  \Phi(y):=-y^2+\frac{\pi^2}{6}-\operatorname{Li}_2(e^{-y}).
\tag{3.7}
\]

**Corollary 3.2 (summand asymptotic).**
Let \(K\subset(0,\infty)\) be compact. For \(n\ge0\) with \(y=tn\in K\),
\[
  T_n(t,\alpha)
   =(2\pi)^{-1/2}t^{\alpha+1/2}
     (1-e^{-y})^{-(\alpha+1/2)}
     e^{\Phi(y)/t}\bigl(1+O_{K,\alpha}(t)\bigr).
\tag{3.8}
\]

*Proof.* Use Lemma 3.1, \(e^{-tn^2}=e^{-y^2/t}\), and
\[
  (1-e^{-t})^{-n}=t^{-n}\exp\!\bigl(-n\log((1-e^{-t})/t)\bigr)
   =t^{-n}e^{y/2}\bigl(1+O_K(t)\bigr),
\]
since \(\log((1-e^{-t})/t)=-t/2+O(t^2)\) and \(nt=y\). \(\square\)

---

## 4. The phase function

**Lemma 4.1.** Let \(\Phi(y)=-y^2+\pi^2/6-\operatorname{Li}_2(e^{-y})\), \(y>0\), and \(\varphi=(1+\sqrt5)/2\).
1. \(\Phi'(y)=-2y-\log(1-e^{-y})\) and \(\Phi''(y)=-2-e^{-y}/(1-e^{-y})<0\). Thus \(\Phi\) is strictly concave.
2. \(\Phi\) has a unique critical point \(y_*>0\), namely \(y_*=\log\varphi\), and it is the global maximum.
3. At this point,
   \[
     1-e^{-y_*}=\varphi^{-2},\qquad
     \Phi(y_*)=\frac{\pi^2}{15},\qquad
     \Phi''(y_*)=-(2+\varphi).
   \tag{4.1}
   \]
4. For \(0<y\le e^{-1}\),
   \[
     y\log(1/y)+y-y^2\le \Phi(y)\le y\log(1/y)+y\le 2y\log(1/y);
   \tag{4.1b}
   \]
   in particular \(\Phi(y)>0\). As \(y\to\infty\), \(\Phi(y)=\pi^2/6-y^2+o(1)\).

*Proof.* The derivative formula follows from \(\frac{d}{ds}\operatorname{Li}_2(e^{-s})=\log(1-e^{-s})\), and
\[
  \Phi''(y)=-2-\frac{e^{-y}}{1-e^{-y}}<0.
\]
For the critical point put \(u=e^{-y}\in(0,1)\). Then \(\Phi'(y)=0\) is equivalent to
\[
  2y=-\log(1-e^{-y})\quad\Longleftrightarrow\quad
  -\log u^2=-\log(1-u)\quad\Longleftrightarrow\quad u^2=1-u.
\]
The root in \((0,1)\) is \(u=(\sqrt5-1)/2=1/\varphi\), so \(y_*=\log\varphi\). Since \(\Phi''<0\) everywhere, it is the unique global maximum. Also \(1-e^{-y_*}=1-u=u^2=\varphi^{-2}\), and
\[
  \Phi''(y_*)=-2-\frac{u}{1-u}=-2-\frac{1}{u}=-(2+\varphi).
\]

It remains to evaluate \(\Phi(y_*)\). Put \(u=\varphi^{-1}\) and \(L:=\log\varphi\), so \(u^2=1-u\), \(\log u=-L\), \(\log(1-u)=-2L\), and \(1-u^2=u\). We use the classical dilogarithm identities, valid for \(0<z<1\):
\[
  \operatorname{Li}_2(z)+\operatorname{Li}_2(1-z)
    =\frac{\pi^2}{6}-\log z\log(1-z),
\tag{4.2}
\]
\[
  \operatorname{Li}_2(z)+\operatorname{Li}_2\!\Bigl(-\frac{z}{1-z}\Bigr)
    =-\frac12\log^2(1-z),
\tag{4.3}
\]
\[
  \operatorname{Li}_2(z)+\operatorname{Li}_2(-z)
    =\frac12\operatorname{Li}_2(z^2).
\tag{4.4}
\]
(Each follows by differentiation in \(z\).) Applying (4.2) at \(z=u\),
\[
  \operatorname{Li}_2(u)+\operatorname{Li}_2(u^2)
    =\frac{\pi^2}{6}-2L^2.
\tag{4.5}
\]
Applying (4.3) at \(z=u^2\), noting \(-u^2/(1-u^2)=-u\) and \(1-u^2=u\),
\[
  \operatorname{Li}_2(u^2)+\operatorname{Li}_2(-u)
    =-\frac12(\log u)^2=-\frac12L^2.
\tag{4.6}
\]
By (4.4) at \(z=u\), \(\operatorname{Li}_2(-u)=\frac12\operatorname{Li}_2(u^2)-\operatorname{Li}_2(u)\). Substituting into (4.6) and adding (4.5) gives
\[
  \frac52\operatorname{Li}_2(u^2)
   =\frac{\pi^2}{6}-\frac52L^2,
  \qquad\text{hence}\qquad
  \operatorname{Li}_2(u)=\frac{\pi^2}{10}-L^2.
\]
Consequently
\[
  \Phi(y_*)=-L^2+\frac{\pi^2}{6}-\Bigl(\frac{\pi^2}{10}-L^2\Bigr)
   =\frac{\pi^2}{15}.
\]
Finally, \(\Phi(0^+)=0\). For \(s>0\), \(1-e^{-s}\le s\) and \(1-e^{-s}\ge s e^{-s}\), hence
\[
  \log(1/s)\le -\log(1-e^{-s})\le \log(1/s)+s.
\]
Thus \(-2s+\log(1/s)\le \Phi'(s)\le \log(1/s)-s\le \log(1/s)\). Integrating from \(0\) to \(y\) gives
\(y\log(1/y)+y-y^2\le \Phi(y)\le y\log(1/y)+y\), and for \(y\le e^{-1}\) this yields (4.1b) (the lower bound is at least \(2y-y^2>0\)). The statement at infinity is immediate since \(\operatorname{Li}_2(e^{-y})\to0\). \(\square\)

---

## 5. Negligible ranges

**Lemma 5.1 (tails).** Fix \(\alpha>0\). There exist \(\delta\in(0,y_*)\) and \(M>y_*\) such that, as \(t\to0^+\),
\[
  T_0(t,\alpha)=O_\alpha(1),\qquad
  \sum_{\substack{1\le n\le \delta/t}}T_n(t,\alpha)
   =o\!\left(t^\alpha e^{\pi^2/(15t)}\right),
\tag{5.1}
\]
\[
  \sum_{n\ge M/t}T_n(t,\alpha)
   =o\!\left(t^\alpha e^{\pi^2/(15t)}\right).
\tag{5.2}
\]

*Proof.* The \(n=0\) term is
\(T_0=1/\Gamma_q(1+\alpha)\to1/\Gamma(1+\alpha)\).

For the small range let \(1\le n\le\delta/t\), \(y=tn\in(0,\delta]\), \(x=t(n+1+\alpha)=y+t(1+\alpha)\). By (1.1) and Lemma 2.1,
\[
  T_n=(1-e^{-t})^\alpha e^{-tn^2}
    \frac{(e^{-x};e^{-t})_\infty}{(e^{-t};e^{-t})_\infty}.
\tag{5.3}
\]
For \(0<a<1\),
\[
  \log(a;e^{-t})_\infty
   =-\sum_{k\ge1}\frac{a^k}{k(1-e^{-tk})}
   \le-\frac1t\operatorname{Li}_2(a),
\]
because \(1-e^{-tk}\le tk\). Also, by (1.5),
\(1/(e^{-t};e^{-t})_\infty\le C\sqrt t\,e^{\pi^2/(6t)}\) for small \(t\), and \((1-e^{-t})^\alpha\le t^\alpha\). Hence
\[
  T_n\le C_\alpha t^{\alpha+1/2}
    \exp\!\Bigl(\frac{-y^2-\operatorname{Li}_2(e^{-x})+\pi^2/6}{t}\Bigr).
\tag{5.4}
\]
For \(0<y\le\delta\) small,
\[
  \operatorname{Li}_2(e^{-y})-\operatorname{Li}_2(e^{-x})
   =\int_y^x\bigl(-\log(1-e^{-s})\bigr)\,ds
   \le t(1+\alpha)\bigl(\log(1/y)+C\bigr),
\]
and therefore
\[
  -\operatorname{Li}_2(e^{-x})
   \le-\operatorname{Li}_2(e^{-y})+t(1+\alpha)\bigl(\log(1/y)+C\bigr).
\]
Thus (5.4) yields
\[
  T_n\le C_\alpha t^{\alpha+1/2}y^{-(1+\alpha)}\,e^{\Phi(y)/t}.
\tag{5.5}
\]
By Lemma 4.1(4), \(\Phi(y)\le2y\log(1/y)\le\eta(\delta)\), where
\(\eta(\delta):=2\delta\log(1/\delta)\) is increasing for small \(\delta\). Since \(y=tn\ge t\) for \(n\ge1\),
\[
  \sum_{1\le n\le\delta/t}T_n
   \le C_\alpha t^{\alpha+1/2}t^{-(1+\alpha)}
      e^{\eta(\delta)/t}\cdot\frac{\delta}{t}
   =C_\alpha\delta\,t^{-3/2}e^{\eta(\delta)/t}.
\tag{5.6}
\]
Choosing \(\delta>0\) so small that \(\eta(\delta)<\pi^2/30\) makes this exponentially smaller than \(t^\alpha e^{\pi^2/(15t)}\), proving the second assertion of (5.1).

For the large range \(y=tn\ge M\), we simply use \((e^{-x};e^{-t})_\infty\le1\) in (5.3), together with (1.5) and \((1-e^{-t})^\alpha\le t^\alpha\):
\[
  T_n\le C t^{\alpha+1/2}\exp\!\Bigl(\frac{\pi^2/6-y^2}{t}\Bigr).
\]
For \(n\ge M/t\) we have \(tn^2\ge Mn\), so
\[
  \sum_{n\ge M/t}e^{-tn^2}\le\sum_{n\ge M/t}e^{-Mn}
   \le\frac{e^{-M^2/t}}{1-e^{-M}}.
\]
Hence
\[
  \sum_{n\ge M/t}T_n
   \le C_Mt^{\alpha+1/2}e^{(\pi^2/6-M^2)/t}.
\]
Choosing \(M\) large enough that \(\pi^2/6-M^2<\pi^2/30\) (for instance \(M=2\)) proves (5.2). \(\square\)

---

## 6. Discrete Laplace lemma and proof of Theorem A

We use the following standard lattice form of the Laplace method.

**Lemma 6.1 (lattice Laplace).** Let \([\delta,M]\subset(0,\infty)\), let \(\Phi,h\in C^4([\delta,M])\) with \(h>0\), and suppose that \(\Phi\) has a unique maximum at an interior point \(y_*\in(\delta,M)\) with \(\Phi''(y_*)<0\). Then, as \(t\to0^+\),
\[
  \sum_{\substack{n\in\mathbb Z\\ \delta\le tn\le M}}
    h(tn)e^{\Phi(tn)/t}
   =t^{-1/2}h(y_*)e^{\Phi(y_*)/t}
     \sqrt{\frac{2\pi}{|\Phi''(y_*)|}}\bigl(1+O(t)\bigr).
\tag{6.1}
\]
The \(O(t)\) depends only on \(\delta,M\) and bounds for the derivatives of \(\Phi,h\).

*Proof.* Put \(g_t(y):=h(y)e^{\Phi(y)/t}\), \(f(x):=g_t(tx)\), \(a:=\lceil\delta/t\rceil\), \(b:=\lfloor M/t\rfloor\). By Euler--Maclaurin to order \(4\),
\[
  \sum_{n=a}^{b}f(n)
   =\int_a^{b}f(x)\,dx
    +\text{boundary terms in }f^{(j)}(a),f^{(j)}(b)\ (j\le3)
    +R,
  \qquad |R|\le C\int_a^{b}|f^{(4)}(x)|\,dx.
\tag{6.2}
\]
Since \(y_*\) is an interior maximum and \(\Phi\) is strictly concave near it, there are
\(\varepsilon>0\) and \(\rho>0\) such that \(\Phi(y)\le\Phi(y_*)-\varepsilon\) on \([\delta,M]\setminus(y_*-\rho,y_*+\rho)\). Thus all boundary terms are \(O(e^{(\Phi(y_*)-\varepsilon)/t})\), uniformly in \(t\).

On \(|y-y_*|\le\rho\), we have \(|\Phi'(y)|\le C|y-y_*|\) and
\(\Phi(y)\le\Phi(y_*)-\frac{\kappa}{4}(y-y_*)^2\), where \(\kappa:=-\Phi''(y_*)>0\). By the product rule, using \(|\Phi'(y)|\le C|y-y_*|\) and the
boundedness of the higher derivatives of \(\Phi\) and \(h\) on \([\delta,M]\), the
\(t^{-4}\)-term of \(g_t^{(4)}\) is \((\Phi')^4e^{\Phi/t}\), the \(t^{-3}\)-term is
\(O(|y-y_*|^3t^{-3}e^{\Phi/t})\), the \(t^{-2}\)-term is \(O(t^{-2}e^{\Phi/t})\), and
the remaining terms are lower order. Using
\(\Phi(y)\le\Phi(y_*)-\kappa(y-y_*)^2/4\) on \(|y-y_*|\le\rho\) and Gaussian
integrals gives
\[
  \int_{|y-y_*|\le\rho}|g_t^{(4)}(y)|\,dy
   \le C t^{-3/2}e^{\Phi(y_*)/t}.
\]
The complement contributes \(O(e^{(\Phi(y_*)-\varepsilon)/t})\) because the derivatives of \(\Phi,h\) are bounded there. Since \(f^{(4)}(x)=t^4g_t^{(4)}(tx)\),
\[
  \int_a^b|f^{(4)}(x)|\,dx
   =t^3\int_{ta}^{tb}|g_t^{(4)}(y)|\,dy
   \le C t^{3/2}e^{\Phi(y_*)/t}.
\tag{6.3}
\]
Moreover, by the standard Laplace method (set \(y=y_*+\sqrt t\,u\) and use dominated convergence),
\[
  \int_\delta^M g_t(y)\,dy
   =\sqrt{\frac{2\pi t}{\kappa}}\,
      h(y_*)e^{\Phi(y_*)/t}\bigl(1+O(t)\bigr).
\tag{6.4}
\]
Since \(\int_a^b f(x)\,dx=t^{-1}\int_{ta}^{tb}g_t(y)\,dy\), (6.2)--(6.4) give (6.1). \(\square\)

### Completion of the proof of Theorem A

Fix \(\alpha>0\), choose \(\delta,M\) as in Lemma 5.1, and restrict to the intermediate range
\(\delta\le y=tn\le M\). Corollary 3.2 with \(K=[\delta,M]\) and \(h(y):=(1-e^{-y})^{-(\alpha+1/2)}\) gives
\[
  \sum_{\delta\le tn\le M}T_n(t,\alpha)
   =(2\pi)^{-1/2}t^{\alpha+1/2}\bigl(1+O_{\delta,M,\alpha}(t)\bigr)
     \sum_{\delta\le tn\le M}h(tn)e^{\Phi(tn)/t}.
\]
By Lemma 6.1 and (4.1),
\[
  \sum_{\delta\le tn\le M}h(tn)e^{\Phi(tn)/t}
   =t^{-1/2}h(y_*)e^{\pi^2/(15t)}
     \sqrt{\frac{2\pi}{2+\varphi}}\bigl(1+O(t)\bigr).
\]
Therefore
\[
  \sum_{\delta\le tn\le M}T_n(t,\alpha)
   =\frac{\varphi^{2\alpha+1}}{\sqrt{2+\varphi}}\,
     t^\alpha e^{\pi^2/(15t)}\bigl(1+O_{\delta,M,\alpha}(t)\bigr),
\tag{6.5}
\]
because \(h(y_*)=(1-e^{-y_*})^{-(\alpha+1/2)}=(\varphi^{-2})^{-(\alpha+1/2)}=\varphi^{2\alpha+1}\).
The \(n=0\) term and the two ranges of Lemma 5.1 are \(o(t^\alpha e^{\pi^2/(15t)})\) (the \(n=0\) term is \(O(1)\), and every positive power of \(t\) times \(e^{\pi^2/(15t)}\) dominates it). Hence (0.4) follows. Finally,
\[
  2+\varphi=\frac{5+\sqrt5}{2}=\sqrt5\,\varphi,
  \qquad
  \sqrt{2+\varphi}=5^{1/4}\varphi^{1/2},
\]
so \(\varphi^{2\alpha+1}/\sqrt{2+\varphi}=5^{-1/4}\varphi^{2\alpha+1/2}\). This proves Theorem A. \(\square\)

---

## 7. Proof of Theorem B

Let \(\alpha>0\) be irrational and suppose \(F_\alpha=G\) on \((0,1)\) for some \(G\in\mathcal G\) (or merely near \(q=1\)).
First, \(F_\alpha(q)>0\) for every \(0<q<1\) because all terms in (0.3) are positive; hence \(G\not\equiv0\).
By archived Lemma 4.2 (A2), there exist \(c\ne0\), \(A\in\pi^2\mathbb Q\) and \(\beta\in\mathbb Q\) such that
\[
  G(e^{-t})=c\,t^\beta e^{-A/t}\bigl(1+o(1)\bigr),
  \qquad t\to0^+.
\]
By Theorem A,
\[
  F_\alpha(e^{-t})=C(\alpha)\,t^\alpha e^{\pi^2/(15t)}\bigl(1+O_\alpha(t)\bigr),
  \qquad C(\alpha)\ne0.
\]
Taking the quotient,
\[
  1=\frac{F_\alpha(e^{-t})}{G(e^{-t})}
   =\frac{C(\alpha)}{c}\,
     t^{\alpha-\beta}
     e^{(\pi^2/15+A)/t}
     \bigl(1+o(1)\bigr).
\]
For the right-hand side to tend to \(1\) as \(t\to0^+\), one must have \(A=-\pi^2/15\in\pi^2\mathbb Q\) and \(\alpha-\beta=0\), i.e. \(\beta=\alpha\). But \(\beta\in\mathbb Q\) while \(\alpha\notin\mathbb Q\), a contradiction. Hence \(F_\alpha\notin\mathcal G\), proving (0.7). \(\square\)

---

## 8. Remark C: the exact product at \(\alpha=0\)

At \(\alpha=0\), \(I_q^0=\mathrm{id}\), so \(F_0(q)=\mathcal A_q(1)=A_q(-1)\). The first Rogers--Ramanujan identity gives (0.8). Using the archived product asymptotic (1.4) with \((a,b)=(1,5)\) and \((4,5)\),
\[
  (q;q^5)_\infty
   =\frac{\sqrt{2\pi}}{\Gamma(1/5)}(5t)^{3/10}e^{-\pi^2/(30t)}(1+O(t)),
\]
\[
  (q^4;q^5)_\infty
   =\frac{\sqrt{2\pi}}{\Gamma(4/5)}(5t)^{-3/10}e^{-\pi^2/(30t)}(1+O(t)).
\]
Their product is
\[
  \frac{2\pi}{\Gamma(1/5)\Gamma(4/5)}e^{-\pi^2/(15t)}(1+O(t))
  =2\sin(\pi/5)\,e^{-\pi^2/(15t)}(1+O(t)),
\]
by the reflection formula \(\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)\). Inverting gives (0.9). The equality
\[
  5^{-1/4}\varphi^{1/2}
   =\frac{1}{2\sin(\pi/5)}
\]
is checked by squaring: both squares equal \((5+\sqrt5)/10\). Thus the \(\alpha\to0^+\) limit of Theorem A recovers the exact product case; by contrast, at irrational \(\alpha>0\) Theorem B forbids any product/eta expression in \(\mathcal G\).

---

## 9. Scope, limitations, and relation to archived work

* **What is new.** Theorem A gives the complete leading radial cusp asymptotic of the fractional \(q\)-Airy transform \(I_q^\alpha\mathcal A_q(1)\) for every \(\alpha>0\), with the explicit leading constant \(C(\alpha)=5^{-1/4}\varphi^{2\alpha+1/2}\) and exponential rate \(\pi^2/15\). Theorem B converts the power \(t^\alpha\) into a rigorous negative answer to the product/eta evaluation question for every irrational \(\alpha>0\) in the class \(\mathcal G\). The proof isolates the phase function \(\Phi(y)=-y^2+\pi^2/6-\operatorname{Li}_2(e^{-y})\), whose maximum is at \(y_*=\log\varphi\) and whose value is \(\pi^2/15\).
* **What is imported.** The exact transform (0.3) is volume I `m3`, Theorem 5.1, formula (5.3). The class \(\mathcal G\) and Lemma 4.2 are archived swarm `smy57ytle` `m4`; Lemma 4.1 of the same report is used only in Remark C. The remaining lemmas (2.1, 3.1, 4.1, 5.1, 6.1) and Theorems A, B are proved here from the classical inputs listed in `sources.md`.
* **What is not claimed.** (i) We treat real \(\alpha>0\) and the radial limit \(q=e^{-t}\), \(t\to0^+\); complex \(\alpha\), complex \(q\), and boundary \(x\ne1\) are not treated. (ii) The product/eta status at rational \(\alpha>0\), in particular at \(\alpha=1\), is left open: the leading asymptotic (0.4) is compatible with a product/eta expression when \(\alpha\in\mathbb Q\), because the class \(\mathcal G\) allows rational leading powers. (iii) Only the leading term and the \(O_\alpha(t)\) remainder are proved; higher-order coefficients are not extracted. (iv) No modularity of \(F_\alpha\) is asserted, and no literature-priority claim is made.
* **Relation to archived open questions.** Volume I `m3` proved (1.2) and explicitly left product/eta evaluations of partial theta and Ramanujan \(q\)-Airy open. Swarm `smy57ytle` `m4` settled the partial-theta case at \(\alpha=1\) negatively via a logarithmic cusp invariant, and explicitly stated that the Ramanujan \(q\)-Airy transform was not treated. The present report supplies the cusp invariant for the \(q\)-Airy transform for all \(\alpha>0\) and uses it to settle the irrational-\(\alpha\) product/eta question negatively.

---

## 10. Numerical verification

`verify.py` uses fixed loops and `mpmath` at fixed precision (no randomness). It checks:

1. the archived transform (5.3) at \(x=1\) against the defining Jackson sum (0.1), for rational \(q\) and several \(\alpha\);
2. the two exact representations (2.1);
3. the uniform \(q\)-Gamma asymptotic (3.1) and the summand asymptotic (3.8) on grids of \(y=tn\), with residuals \(O(t)\);
4. the phase-function identities of Lemma 4.1, including the dilogarithm value \(\Phi(y_*)=\pi^2/15\), \(\Phi''(y_*)=-(2+\varphi)\), and the classical dilog identities at \(u=\varphi^{-1}\);
5. the cusp formula (0.4) for \(\alpha\in\{0.25,0.5,1,1.5,2,3\}\) at \(t=0.02,0.01,0.005\), including the linear decay of the relative error;
6. the \(\alpha=0\) Rogers--Ramanujan product value (0.8) and its cusp constant (0.9).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
