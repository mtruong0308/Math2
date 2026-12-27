# d5 — Exact thermodynamic deficit laws, monotonicity classes, and sharp bounds for the Israel–Khan two-rod family

**Member:** m1 (direction d5).
**Status:** every Proposition, Corollary and Remark below is proved in this directory unless explicitly marked *archived input*. Deterministic verification is in `verify.py` and its saved output `verify_output.txt`.

## 1. Setting, notation, and archived inputs

We work in the neutral static Israel–Khan/Bach–Weyl two-rod Weyl family with rods
$$I_1=[-d/2-2m_1,-d/2],\qquad I_2=[d/2,d/2+2m_2],\qquad m_1,m_2>0,\ d>0,$$
and set
$$M:=m_1+m_2,\qquad K(d):=(d+2m_1)(d+2m_2)=d^2+2Md+4m_1m_2.$$
Throughout, a prime denotes $d/dd$ at fixed rod parameters $m_1,m_2$, and $j\in\{1,2\}\setminus\{i\}$ denotes the other index. We use $G=c=1$.

The following exact formulas are the **archived inputs** taken from `results/gr_findings/d1_two_rod/report.md` and its symbolic/numeric audit (items (A1)–(A10)):

- **(A1)** Horizon areas
  $$A_i(d)=16\pi m_i^2\,\frac{d+2M}{d+2m_i},\qquad A_{\mathrm{tot}}=A_1+A_2 .$$
- **(A2)** Entropies and irreducible masses
  $$S_i(d)=\frac{A_i}{4}=4\pi m_i^2\,\frac{d+2M}{d+2m_i},\qquad
  M_{\mathrm{irr},i}^2:=\frac{A_i}{16\pi},\qquad M_{\mathrm{irr}}^2:=\frac{A_{\mathrm{tot}}}{16\pi}.$$
- **(A3)** Exact total-area deficit
  $$M_{\mathrm{irr}}^2=M^2-D(d),\qquad D(d):=\frac{2m_1m_2\,d(d+M)}{(d+2m_1)(d+2m_2)}=\frac{2m_1m_2\,d(d+M)}{K(d)}.$$
- **(A4)** Horizon temperatures
  $$T_{H,i}(d)=\frac{d+2m_i}{8\pi m_i(d+2M)}.$$
- **(A5)** Strut pressure and conical angle
  $$P(d)=\frac{m_1m_2}{d(d+2M)}>0,\qquad \frac{\Delta\phi}{2\pi}=e^{-\gamma_{\mathrm{gap}}}=1+4P(d).$$
- **(A6)** Thermodynamic length
  $$\ell(d)=\frac{d^2(d+2M)}{(d+2m_1)(d+2m_2)}=\frac{d}{1+4P(d)}.$$
- **(A7)** Individual Smarr relations
  $$2T_{H,i}(d)S_i(d)=m_i\qquad\text{for }d>0.$$
- **(A8)** Exact differential first law
  $$dM=T_{H,1}\,dS_1+T_{H,2}\,dS_2-\ell\,dP .$$
  Along the fixed-$(m_1,m_2)$ family ($dM=0$), this is
  $$T_{H,1}S_1'(d)+T_{H,2}S_2'(d)=\ell(d)P'(d).\tag{A8'}$$
- **(A9)** Hoop circumference on rod 1, parametrized from its outer end by $0<s<2m_1$:
  $$g_{\phi\phi}(s;d)=4s(2m_1-s)\frac{d+2M-s}{d+2m_1-s}.$$

We also use the abbreviations
$$W(d):=\ell(d)P(d),\qquad \mathcal H(p):=-p\ln p-(1-p)\ln(1-p)\quad(0<p<1).$$

## 2. Main results

### Proposition 1 (Exact area-deficit law and per-horizon mass budget)
For every $d>0$:

1. **Exact strut-work identity**
   $$W(d)=\ell(d)P(d)=\frac{m_1m_2\,d}{K(d)}=\frac{d-\ell(d)}{4}>0.$$
2. **Exact Penrose-deficit law**
   $$D(d)=M^2-M_{\mathrm{irr}}^2
   =\frac{2m_1m_2\,d(d+M)}{K(d)}
   =2(d+M)\,\ell(d)P(d)
   =\frac{d+M}{2}\,[d-\ell(d)].$$
3. **Per-horizon entropy gaps.** With $S_i(0)=4\pi m_iM$,
   $$S_i(0)-S_i(d)=\frac{4\pi m_i m_j\,d}{d+2m_i}>0,\qquad
   S_i(d)-4\pi m_i^2=\frac{8\pi m_i^2m_j}{d+2m_i}>0 .$$
   Summing over $i$ gives
   $$S_{\mathrm{tot}}(0)-S_{\mathrm{tot}}(d)=4\pi D(d),\qquad
   S_{\mathrm{tot}}(d)-4\pi(m_1^2+m_2^2)=4\pi\bigl(2m_1m_2-D(d)\bigr),$$
   where $S_{\mathrm{tot}}:=S_1+S_2=4\pi M_{\mathrm{irr}}^2$.
4. **Per-horizon irreducible-mass gaps**
   $$M_{\mathrm{irr},i}^2-m_i^2=\frac{2m_i^2m_j}{d+2m_i}>0,\qquad
   m_iM-M_{\mathrm{irr},i}^2=\frac{m_i m_j\,d}{d+2m_i}>0 .$$
   Consequently, for all finite $d>0$,
   $$m_i^2<M_{\mathrm{irr},i}^2<m_iM,\qquad
   m_1^2+m_2^2<M_{\mathrm{irr}}^2<M^2,$$
   and the total area obeys the strict two-sided bound
   $$\boxed{\,16\pi(m_1^2+m_2^2)<A_{\mathrm{tot}}(d)<16\pi M^2\,}\qquad(d>0),$$
   with the two endpoints attained only in the limits $d\to\infty$ and $d\to0^+$ respectively.

**Proof.** The first identity is direct multiplication:
$\ell P=\frac{d^2(d+2M)}{K}\frac{m_1m_2}{d(d+2M)}=\frac{m_1m_2d}{K}$.
Moreover
$d-\ell=\frac{d(K-d(d+2M))}{K}=\frac{4m_1m_2d}{K}=4\ell P$.
Substituting in (A3) gives the second chain of equalities. For the entropy gaps, subtract (A2) at $d$ from its value at $0$ (where $S_i(0)=4\pi m_iM$):
$$S_i(0)-S_i(d)
=4\pi m_i\left[M-\frac{m_i(d+2M)}{d+2m_i}\right]
=4\pi m_i\,\frac{(M-m_i)d}{d+2m_i}
=\frac{4\pi m_i m_j\,d}{d+2m_i}.$$
Likewise
$$S_i(d)-4\pi m_i^2
=4\pi m_i^2\,\frac{(d+2M)-(d+2m_i)}{d+2m_i}
=\frac{8\pi m_i^2m_j}{d+2m_i}>0.$$
Summing the first gap over $i$:
$4\pi m_1m_2d\bigl(\frac1{d+2m_1}+\frac1{d+2m_2}\bigr)
=4\pi m_1m_2d\,\frac{2d+2M}{K}=4\pi D$,
and summing the second gives the stated complement $4\pi(2m_1m_2-D)$. Dividing by $16\pi$ yields item 4; the remaining assertions follow because $m_i,d,m_j>0$ make every displayed numerator positive. $\square$

---

### Proposition 2 (Shape and monotonicity of the area deficit and irreducible masses)
For all $d>0$:
$$D'(d)=\frac{2m_1m_2\bigl(Md^2+8m_1m_2\,d+4Mm_1m_2\bigr)}{K(d)^2}>0,$$
$$D''(d)=-\frac{4m_1m_2\bigl[Md^3+12m_1m_2\,d^2+12Mm_1m_2\,d+8m_1m_2(m_1^2+m_2^2)\bigr]}{K(d)^3}<0.$$
Hence:
1. $D$ is strictly increasing and strictly concave on $(0,\infty)$, with
   $$D(0^+)=0,\qquad D(\infty)=2m_1m_2,\qquad D'(0^+)=\frac M2,\qquad D'(\infty)=0,$$
   and small-gap expansion
   $$D(d)=\frac M2\,d-\frac{m_1^2+m_2^2}{4m_1m_2}\,d^2+O(d^3).$$
2. $M_{\mathrm{irr}}^2=M^2-D$ is strictly decreasing and strictly convex on $(0,\infty)$; $M_{\mathrm{irr}}$ is strictly decreasing from $M$ to $\sqrt{m_1^2+m_2^2}$.
3. The mass deficit $M_\parallel(d):=M-M_{\mathrm{irr}}(d)$ is strictly increasing from $0$ to $M-\sqrt{m_1^2+m_2^2}$, with
   $$M_\parallel'(d)=\frac{D'(d)}{2M_{\mathrm{irr}}(d)}>0.$$

**Proof.** Differentiating (A3) and putting over the common denominator $K^2$ (respectively $K^3$) gives the displayed formulas; every term in the numerators of $D'$ and in the bracket of $D''$ is strictly positive for $d,m_1,m_2>0$, while the denominators $K^2,K^3$ are positive; the overall sign of $D''$ is therefore negative. The limits and the first two small-$d$ coefficients follow by expanding $D$ or taking limits. Since $2M_{\mathrm{irr}}M_{\mathrm{irr}}'=-D'<0$ and $M_{\mathrm{irr}}>0$, $M_{\mathrm{irr}}$ is strictly decreasing; $(M_{\mathrm{irr}}^2)''=-D''>0$ gives convexity; and $M_\parallel'=-M_{\mathrm{irr}}'=D'/(2M_{\mathrm{irr}})>0$. $\square$

---

### Proposition 3 (Complete monotonicity, log-convexity, and sharp two-sided bounds)
Let $n\ge1$ be any integer and $d>0$.

1. **Entropies.** For $n\ge1$,
   $$S_i^{(n)}(d)=\frac{8\pi m_i^2m_j}{(d+2m_i)^{n+1}}\,(-1)^n\,n! .$$
   Hence $S_i$ and $S_{\mathrm{tot}}$ are strictly completely monotone on $(0,\infty)$:
   $$(-1)^n S_i^{(n)}(d)>0\quad(n\ge0),\qquad (-1)^n S_{\mathrm{tot}}^{(n)}(d)>0\quad(n\ge0).$$
   Their Laplace representation is
   $$S_i(d)=4\pi m_i^2+8\pi m_i^2m_j\int_0^\infty e^{-(d+2m_i)t}\,dt .$$
   Moreover $S_i$ is strictly log-convex:
   $$\bigl(\log S_i\bigr)''(d)=\frac{4m_j\,(d+M+m_i)}{(d+2M)^2(d+2m_i)^2}>0 .$$
2. **Temperatures.** For $n\ge1$,
   $$T_{H,i}^{(n)}(d)=\frac{m_j}{4\pi m_i}\,\frac{(-1)^{n+1}\,n!}{(d+2M)^{n+1}} .$$
   Thus $T_{H,i}'>0$ is strictly completely monotone (i.e. $T_{H,i}$ is a strict Bernstein function). Moreover
   $$\bigl(\log T_{H,i}\bigr)''(d)=-\frac{4m_j\,(d+M+m_i)}{(d+2M)^2(d+2m_i)^2}<0,$$
   so $T_{H,i}$ is strictly log-concave, and $\log S_i+\log T_{H,i}=\log(m_i/2)$ is constant (equivalently $S_iT_{H,i}=m_i/2$, the archived Smarr relation).
3. **Pressure.** For $n\ge0$,
   $$P^{(n)}(d)=\frac{m_1m_2}{2M}(-1)^n n!\left[\frac1{d^{n+1}}-\frac1{(d+2M)^{n+1}}\right],$$
   and
   $$P(d)=\frac{m_1m_2}{2M}\int_0^{2M}\frac{dt}{(d+t)^2}.$$
   Hence $P$ is strictly completely monotone; in particular $P>0$, $P'<0$, $P''>0$, and $\Delta\phi-2\pi=8\pi P>0$.
4. **Sharp two-sided bounds with exact gaps.** For all finite $d>0$,
   $$4\pi m_i^2<S_i(d)<4\pi m_iM,\qquad
   \frac1{8\pi M}<T_{H,i}(d)<\frac1{8\pi m_i},$$
   with the exact gaps
   $$S_i(d)-4\pi m_i^2=\frac{8\pi m_i^2m_j}{d+2m_i},\qquad
   4\pi m_iM-S_i(d)=\frac{4\pi m_i m_j\,d}{d+2m_i},$$
   $$T_{H,i}(d)-\frac1{8\pi M}=\frac{d\,m_j}{8\pi m_iM(d+2M)},\qquad
   \frac1{8\pi m_i}-T_{H,i}(d)=\frac{m_j}{4\pi m_i(d+2M)} .$$
   For the total entropy,
   $$\boxed{\,4\pi(m_1^2+m_2^2)<S_{\mathrm{tot}}(d)<4\pi M^2\,}\qquad(d>0),$$
   with exact gaps
   $$S_{\mathrm{tot}}(d)-4\pi(m_1^2+m_2^2)=\frac{8\pi m_1m_2\,(Md+4m_1m_2)}{K(d)},$$
   $$4\pi M^2-S_{\mathrm{tot}}(d)=\frac{8\pi m_1m_2\,d(d+M)}{K(d)} .$$

**Proof.** Write $S_i=4\pi m_i^2+8\pi m_i^2m_j(d+2m_i)^{-1}$ and $T_{H,i}=\frac1{8\pi m_i}-\frac{m_j}{4\pi m_i(d+2M)}$. Differentiating $(d+a)^{-1}$ gives $\frac{d^n}{dd^n}(d+a)^{-1}=(-1)^n n!(d+a)^{-n-1}$ for all $n\ge0$, which yields the two derivative formulas (and proves them by induction on $n$). The signs are then $(-1)^n S_i^{(n)}>0$ for $n\ge1$, while $S_i^{(0)}=S_i>0$, and $(-1)^{n-1}T_{H,i}^{(n)}>0$ for $n\ge1$ because $(-1)^{n+1}=(-1)^{n-1}$; $T_{H,i}'>0$ is clear from the $n=1$ formula. The integrals are elementary: $\int_0^\infty e^{-(d+2m_i)t}dt=(d+2m_i)^{-1}$ and $\int_0^{2M}(d+t)^{-2}dt=d^{-1}-(d+2M)^{-1}$, reproducing the two decompositions. The logarithmic second derivatives follow by differentiating $\log S_i=\text{const}+\log(d+2M)-\log(d+2m_i)$ and $\log T_{H,i}=\text{const}+\log(d+2m_i)-\log(d+2M)$. The bounds follow from strict monotonicity and the limits $d\to0^+$ and $d\to\infty$; the displayed gaps follow from the algebraic decompositions above. $\square$

---

### Proposition 4 (Response identities, first-law split, and exact work integral)
For $d>0$:

1. **Horizon heat capacities along the family.** Define
   $$C_i(d):=T_{H,i}(d)\,\frac{S_i'(d)}{T_{H,i}'(d)} .$$
   Since $T_{H,i}'(d)>0$, this is well-defined, and the Smarr relation (A7) gives
   $$\boxed{\,C_i(d)=-S_i(d)<0\,}\qquad(d>0).$$
   Equivalently, $S_iT_{H,i}'=-T_{H,i}S_i'>0$.
2. **Exact split of the first law.** Pointwise,
   $$T_{H,i}(d)S_i'(d)=-\frac{m_im_j}{(d+2M)(d+2m_i)}<0,\qquad
   S_i(d)T_{H,i}'(d)=+\frac{m_im_j}{(d+2M)(d+2m_i)}>0,$$
   and summing gives the archived differential relation (A8'), in the equivalent explicit form
   $$\ell(d)P'(d)=T_{H,1}S_1'+T_{H,2}S_2'
   =-\frac{2m_1m_2(d+M)}{(d+2M)K(d)}<0 .$$
3. **Pressure response coefficient.** Define $\eta(d):=-\dfrac{d\,P'(d)}{P(d)}$. Then
   $$\eta(d)=\frac{2(d+M)}{d+2M},$$
   so $\eta$ is strictly increasing from $\eta(0^+)=1$ to $\eta(\infty)=2$.
4. **Exact first-law work integral.** Define
   $$I(d):=\int_0^d\ell(x)\bigl(-P'(x)\bigr)\,dx .$$
   Then
   $$\boxed{\ I(d)=\frac{m_1}{2}\ln\frac{M(d+2m_1)}{m_1(d+2M)}
   +\frac{m_2}{2}\ln\frac{M(d+2m_2)}{m_2(d+2M)}\ }$$
   and
   $$I'(d)=\ell(d)\bigl(-P'(d)\bigr)
   =\frac{2m_1m_2(d+M)}{(d+2M)K(d)}
   =S_1T_{H,1}'+S_2T_{H,2}'
   =-T_{H,1}S_1'-T_{H,2}S_2'>0 .$$
   Moreover $I$ is strictly increasing, and
   $$I(\infty)=\frac12\left[m_1\ln\frac M{m_1}+m_2\ln\frac M{m_2}\right]
   =\frac M2\,\mathcal H\!\left(\frac{m_1}{M}\right),$$
   $$I(\infty)-I(d)=\frac{m_1}{2}\ln\frac{d+2M}{d+2m_1}
   +\frac{m_2}{2}\ln\frac{d+2M}{d+2m_2}>0 .$$
   Consequently
   $$0<I(d)<I(\infty)\le\frac M2\ln2 ,$$
   with the last equality if and only if $m_1=m_2$.

**Proof.** Differentiating the Smarr relation $T_{H,i}S_i=m_i/2$ gives $T_{H,i}'S_i+T_{H,i}S_i'=0$, proving item 1. The explicit formulas in item 2 are direct products of (A2) and the derivative of (A4) (or the derivative of (A2)); adding the two terms gives
$-\frac{m_1m_2}{d+2M}\bigl(\frac1{d+2m_1}+\frac1{d+2m_2}\bigr)
=-\frac{2m_1m_2(d+M)}{(d+2M)K}$, which is also the direct derivative $\ell P'$. Item 3 is immediate from $P'/P=-(1/d+1/(d+2M))$ and $d(1/d+1/(d+2M))=2(d+M)/(d+2M)$, whose derivative in $d$ is $2M/(d+2M)^2>0$. For item 4, the integrand is
$$\ell(-P')=\frac{2m_1m_2(d+M)}{(d+2M)K}
=\frac{m_1}{2(d+2m_1)}+\frac{m_2}{2(d+2m_2)}-\frac{M}{2(d+2M)},$$
so termwise integration from $0$ to $d$ yields the displayed formula for $I(d)$. Its derivative is the integrand (which is positive, as shown in item 2), so $I$ is strictly increasing. Taking $d\to\infty$ gives $I(\infty)=\frac12[m_1\ln(M/m_1)+m_2\ln(M/m_2)]$, and subtracting the finite-$d$ formula yields the displayed positive remainder because $(d+2M)/(d+2m_i)>1$ for $M>m_i$. Finally $\mathcal H(p)\le\ln2$ for $p\in(0,1)$ since $\mathcal H'(p)=\ln((1-p)/p)$ has its unique zero at $p=1/2$ and $\mathcal H''(p)=-1/[p(1-p)]<0$; equality $p=1/2$ is $m_1=m_2$. $\square$

**Remark 4.1 (Correction of an archived integrated sentence).** The archived differential first-law relation (A8′) is correct and is used above. However, the integration step in the archived report,
$$\sum_i\bigl[S_i(d)-S_i(0)\bigr]\stackrel{\text{archived}}{=}\int_0^d\ell(x)P'(x)\,dx,$$
is not a consequence of (A8′) and is false in general: the left side is $S_{\mathrm{tot}}(d)-S_{\mathrm{tot}}(0)=-4\pi D(d)=-8\pi(d+M)W(d)$, while the right side is $-I(d)$ with the different closed form in Proposition 4(4). For $m_1=m_2=1$, $d=1$, the two sides are $-8\pi/3=-8.377580\ldots$ and $-\ln(6/5)=-0.182321\ldots$. The correct integrated content of (A8′) is $I(d)$ above together with the exact entropy gap of Proposition 1.

---

### Proposition 5 (Critical points, sharp maximum of strut work, and shape of the thermodynamic length)
For $d>0$:

1. **Sharp maximum of $W=\ell P$.**
   $$W'(d)=\frac{m_1m_2\bigl(4m_1m_2-d^2\bigr)}{K(d)^2}.$$
   Hence $W$ is strictly increasing on $(0,2\sqrt{m_1m_2})$, strictly decreasing on $(2\sqrt{m_1m_2},\infty)$, attains its unique strict global maximum at
   $$d_*=2\sqrt{m_1m_2},$$
   and
   $$\boxed{\ \max_{d>0}\ell(d)P(d)=W_{\max}
   =\frac{m_1m_2}{2\bigl(M+2\sqrt{m_1m_2}\bigr)}\ }$$
   (in particular $W_{\max}=m/8$ for $m_1=m_2=m$). Moreover $0<W(d)<d/4$ with exact gap
   $$\frac d4-W(d)=\frac{\ell(d)}4>0 .$$
2. **Shape of $\ell$.** The thermodynamic length is strictly increasing,
   $$\ell'(d)=\frac{d\bigl[d^3+4Md^2+4(M^2+3m_1m_2)d+16Mm_1m_2\bigr]}{K(d)^2}>0,$$
   and satisfies $0<\ell(d)<d$ with exact gap $d-\ell=4W$. Its second derivative is
   $$\ell''(d)=-\frac{8m_1m_2\,\bigl(d^3-12m_1m_2\,d-8m_1m_2M\bigr)}{K(d)^3}.$$
   The cubic $f(d):=d^3-12m_1m_2d-8m_1m_2M$ has exactly one positive root,
   $$d_c=4\sqrt{m_1m_2}\,\cosh\!\left[\frac13\operatorname{arcosh}\!\left(\frac{M}{2\sqrt{m_1m_2}}\right)\right]>d_*,$$
   so $\ell$ is strictly convex on $(0,d_c)$, strictly concave on $(d_c,\infty)$, and has a unique inflection point at $d_c$. Its limits are $\ell(0^+)=0$, $\ell(\infty)=\infty$ with $\ell(d)=d+O(d^{-1})$.
3. **Temperature ratio.** For $m_1\ne m_2$,
   $$\left(\frac{T_{H,1}}{T_{H,2}}\right)'=\frac{2m_2(m_2-m_1)}{m_1(d+2m_2)^2},$$
   so $T_{H,1}/T_{H,2}$ is strictly monotone (increasing if $m_2>m_1$, decreasing if $m_1>m_2$) from $1$ at $d=0^+$ to $m_2/m_1$ at $d=\infty$; for $m_1=m_2$ it is identically $1$.

**Proof.** Differentiating $W=m_1m_2d/K$ and using $K'=2(d+M)$ gives
$W'=m_1m_2(K-dK')/K^2=m_1m_2(4m_1m_2-d^2)/K^2$, whose sign is that of $4m_1m_2-d^2$. Substituting $d_*=2\sqrt{m_1m_2}$ gives
$W(d_*)=\frac{2m_1m_2\sqrt{m_1m_2}}{4m_1m_2+4M\sqrt{m_1m_2}+4m_1m_2}
=\frac{m_1m_2}{2(M+2\sqrt{m_1m_2})}$.
The exact gap $d/4-W=(d-4W)/4$ equals $\ell/4$ by Proposition 1(1). Differentiating
$\ell=d^2(d+2M)/K$ yields the displayed numerator; every coefficient in the bracket is positive. The formula for $\ell''$ is direct differentiation; its sign is opposite to the sign of $f(d)$. Now $f'(d)=3(d^2-4m_1m_2)$ vanishes at $d_*=2\sqrt{m_1m_2}$ where $f$ has its minimum on $(0,\infty)$; $f(0)=-8m_1m_2M<0$ and $f(d_*)<0$, while $f(d)\to+\infty$ as $d\to\infty$ and $f'>0$ for $d>d_*$; hence one root $d_c>d_*$. Setting $r=\sqrt{m_1m_2}$ and $c=\cosh u$ with $u=\frac13\operatorname{arcosh}(M/(2r))$ gives $\cosh(3u)=M/(2r)$, so for $d=4rc$,
$d^3-12r^2d=64r^3c^3-48r^3c=16r^3(4c^3-3c)=16r^3\cosh(3u)=8r^2M$,
i.e. $f(d_c)=0$. (The triple-angle identity also shows $d_c$ is the unique positive root.) Finally the ratio formula follows from $T_{H,1}/T_{H,2}=m_2(d+2m_1)/[m_1(d+2m_2)]$; differentiating gives the displayed expression, and limits are immediate. $\square$

---

### Proposition 6 (Exact pointwise remainder in the archived hoop bound)
On rod 1, with $0<s<2m_1$ and $d>0$,
$$4M^2-g_{\phi\phi}(s;d)=4(M-s)^2+\frac{8d\,m_2\,s}{d+2m_1-s}>0 .$$
The same formula holds on rod 2 after exchanging $(m_1,m_2)$. Hence every horizon latitude circle obeys $C(s;d)=2\pi\sqrt{g_{\phi\phi}(s;d)}<4\pi M$ strictly for all finite $d>0$; equality is approached only as $d\to0^+$ at the merged midpoint when it lies on the relevant rod.

**Proof.** From (A9), at $d=0$ one has $g_{\phi\phi}(s;0)=4s(2M-s)$, and the archived identity gives
$g_{\phi\phi}(s;0)-g_{\phi\phi}(s;d)=8d m_2s/(d+2m_1-s)>0$. Adding the elementary identity
$4M^2-4s(2M-s)=4(M-s)^2$ yields the displayed decomposition. This proposition only records the exact remainder of the archived hoop inequality; the inequality itself is archived input. $\square$

---

## 3. Limits and near-merger interpretation

The new exact laws are regular at the merger limit and give the following leading behavior (the first two archived limits remain as in the archived report):

| quantity | $d\to0^+$ | $d\to\infty$ |
|---|---|---|
| $D=M^2-M_{\mathrm{irr}}^2$ | $\frac M2 d-\frac{m_1^2+m_2^2}{4m_1m_2}d^2+O(d^3)$ | $2m_1m_2-\frac{2Mm_1m_2}{d}+O(d^{-2})$ |
| $W=\ell P$ | $\frac d4-\frac{M}{8m_1m_2}d^2+O(d^3)$ | $\frac{m_1m_2}{d}+O(d^{-2})$ |
| $\ell$ | $\frac{M}{2m_1m_2}d^2+O(d^3)$ | $d-\frac{4m_1m_2}{d}+O(d^{-2})$ |
| $I(d)$ | $\frac d4+O(d^2)$ | $I(\infty)-\frac{2m_1m_2}{d}+O(d^{-2})$ (monotone to $I(\infty)$) |
| $S_{\mathrm{tot}}$ | $4\pi M^2-2\pi Md+O(d^2)$ | $4\pi(m_1^2+m_2^2)+O(d^{-1})$ |
| $T_{H,i}$ | $\frac1{8\pi M}+O(d)$ | $\frac1{8\pi m_i}+O(d^{-1})$ |
| $\eta=-dP'/P$ | $1+O(d)$ | $2+O(d^{-1})$ |

In particular, the Penrose deficit vanishes linearly at contact with sharp slope $D'(0^+)=M/2$, equivalently $A_{\mathrm{tot}}(d)=16\pi M^2-8\pi Md+O(d^2)$; the exact all-$d$ law is $D=2(d+M)W=\frac12(d+M)(d-\ell)$. The strut work $W=\ell P$ is non-monotone in $d$, with the uniform sharp upper bound $W\le W_{\max}=m_1m_2/[2(M+2\sqrt{m_1m_2})]$ attained at $d_*=2\sqrt{m_1m_2}$. The exact first-law work integral $I$ increases to the mass-weighted binary entropy $\frac M2\mathcal H(m_1/M)\le\frac M2\ln2$.

*(In the table's $I(d)$, $d\to\infty$ entry, the monotone limit is $I(\infty)<\infty$; the displayed finite remainder is $\frac{m_i}{2}\ln\bigl((d+2M)/(d+2m_i)\bigr)$, which is $O(d^{-1})$ for each $i$.)*

## 4. Scope, limitations, and separation of inputs

- **Scope.** All results concern the exact neutral static Israel–Khan/Bach–Weyl two-rod vacuum family with $m_1,m_2>0$ and $d>0$. They are exact algebraic identities, derivative formulas, and inequalities along this family at fixed rod masses. No dynamical radiative merger, numerical relativity, or general non-axisymmetric statement is claimed.
- **Archived inputs.** (A1)–(A10) are taken from the archived audit in `results/gr_findings/d1_two_rod/`; the archived report already proves $A_i'(d)<0$, the area formula, $M_{\mathrm{irr}}^2$, the first-law differential identity, and the one-sided hoop/Penrose checks. We do not re-prove those inputs. Our new contributions are the exact deficit law $D=2(d+M)\ell P=\frac12(d+M)(d-\ell)$, the per-horizon mass/entropy budgets, the exact shape and complete-monotonicity theorems, the exact response identities ($C_i=-S_i$, $\eta$), the exact work integral $I(d)$ and its entropy limit, the sharp maximum of $W=\ell P$, the exact inflection point of $\ell$, the monotonicity of the temperature ratio, and the exact hoop remainder; Remark 4.1 corrects an invalid integration step in the archived report.
- **Literature.** No new external literature is used; the only classical input is the archived algebraic Smarr identity (A7) and the archived first law (A8). No priority claim is made. The binary-entropy inequality $\mathcal H\le\ln2$ is elementary calculus.
- **Inequality status.** The two-sided bounds in Proposition 3 and the pointwise hoop remainder in Proposition 6 are sharp statements on this exact family. They are not asserted as general theorems about arbitrary black-hole initial data; in particular the strut is a conical singularity and the archived report's caveat about global Penrose hypotheses remains in force.

## 5. Verification summary

`verify.py` performs deterministic checks with SymPy exact algebra plus 80-digit mpmath evaluations at several unequal/equal mass points and near/far separations. It checks every displayed identity, derivative formula, positivity sign, gap formula, limit, critical point, and the numerical counterexample in Remark 4.1; its saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.
