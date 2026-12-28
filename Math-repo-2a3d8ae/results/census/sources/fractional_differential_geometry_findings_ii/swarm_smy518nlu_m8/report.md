# Sharp critical-line staircase rate in Part VI

**Swarm:** smy518nlu, member m8 (direction d10).  
**Status:** complete self-contained proof; deterministic numerical corroboration in
`verify.py` / `verify_output.txt`. No literature priority is claimed.

---

## 0. Archived input and statement of the result

We take the definitions of Part VI of
`results/fractional_differential_geometry_findings.tex`:
on the critical line \(\alpha p=1\), \(p>1\), \(\alpha=1/p\in(0,1)\), and for
a geodesic segment of length \(L=d(x,y)\), Proposition 4 puts
\(t=e^{-\tau}\), \(s=e^{-\sigma}\) and obtains
\[
I(g):=\int_0^\infty\!\!\int_0^\infty
 \frac{|g(\sigma)-g(\tau)|^p}{4\sinh^2((\sigma-\tau)/2)}\,d\sigma\,d\tau,
 \qquad \mathcal E_{\alpha,p}(\gamma_N)=L^p I(g_N).
\tag{1}
\]
The staircase \(g_N\), \(N\ge4\), is the one constructed in the proof of
Proposition 4: with \(h=1/N\), \(M=N\) and centres \(c_k=kN\)
(\(k=1,\dots,N\)), \(g_N\ge0\) is non-increasing, \(g_N(0)=1\), it decreases
linearly by \(h\) on each interval
\(I_k=[c_k-\tfrac12,c_k+\tfrac12]\), stays constant between these intervals,
and \(g_N(\tau)=0\) for \(\tau\ge c_N+\tfrac12=N^2+\tfrac12\).  The archived
estimate is \(I(g_N)\le C_p N^{1-p}(1+\log N)\).

Below we write
\[
K(d):=\frac{1}{4\sinh^2(d/2)}\qquad(d>0).
\tag{2}
\]

**Main theorem (sharp critical staircase rate).** Let \(p>1\) and \(N\ge4\).
For the archived \(N\)-ramp staircase \(g_N\):

1. **(Exact constant.)** With \(E_p\) defined by (4)–(6) below,
   \[
   \lim_{N\to\infty} N^{p-1} I(g_N)=E_p>0.
   \tag{3a}
   \]
2. **(Improved two-sided bound.)** There exist explicit constants
   \(0<c_p\le C_p<\infty\), depending only on \(p\), such that for every
   \(N\ge4\)
   \[
   c_p\,N^{1-p}\le I(g_N)\le C_p\,N^{1-p}.
   \tag{3b}
   \]
   In particular the logarithmic factor in the archived
   \(N^{1-p}(1+\log N)\) estimate is not needed: the sharp rate of this
   staircase family is exactly \(N^{1-p}\).
3. **(Explicit error.)** For \(N\ge4\),
   \[
   \bigl|I(g_N)-N^{1-p}E_p\bigr|
   \le 8(1-e^{-1})^{-2}e\,N^2e^{-N}.
   \tag{3c}
   \]
4. **(\(p=2\).)** For \(p=2\) (i.e. \(\alpha=\tfrac12\)),
   \[
   E_2=\frac{2\pi^2}{3}-4\zeta(3)+4\operatorname{Li}_3(e^{-1}),
   \tag{3d}
   \]
   and numerically \(E_2=3.3194903515953276048\ldots\).

No step re-proves an archived theorem.  The only archived input is the
definition of \(g_N\), formula (1), and the environment \(\alpha p=1\).

---

## 1. The unit-ramp profile

Let
\[
\phi(t):=\begin{cases}
0,&t\le0,\\
t,&0\le t\le1,\\
1,&t\ge1.
\end{cases}
\]
For \(d\ge0\) define
\[
I_p(d):=\int_{\mathbb R}|\phi(t+d)-\phi(t)|^p\,dt.
\tag{4}
\]

**Lemma 1 (unit ramp).** For every \(p>1\) and \(d\ge0\),
\[
I_p(d)=
\begin{cases}
d^p\left(1-\dfrac{p-1}{p+1}\,d\right),&0\le d\le1,\\[2mm]
d-\dfrac{p-1}{p+1},&d\ge1.
\end{cases}
\tag{5}
\]
The function \(I_p\) is continuous on \([0,\infty)\), positive for \(d>0\),
behaves as \(I_p(d)\sim d^p\) for \(d\downarrow0\) and as \(I_p(d)\sim d\)
for \(d\to\infty\).

*Proof.* For fixed \(d\ge0\), \(A_d(t):=\phi(t+d)-\phi(t)\in[0,1]\).

If \(0\le d\le1\), \(A_d(t)\) is non-zero only for
\(t\in[-d,1]\).  On \([-d,0]\) one has \(A_d(t)=t+d\); on
\([0,1-d]\) both points lie on the linear ramp and \(A_d(t)=d\); on
\([1-d,1]\) one has \(A_d(t)=1-t\).  Therefore
\[
I_p(d)=\int_{-d}^0(t+d)^p\,dt+\int_0^{1-d}d^p\,dt
+\int_{1-d}^1(1-t)^p\,dt
=\frac{2d^{p+1}}{p+1}+d^p(1-d)
=d^p\Bigl(1-\frac{p-1}{p+1}d\Bigr).
\]
If \(d\ge1\), the non-zero range is \(t\in[-d,1]\): on \([-d,1-d]\)
\(A_d(t)=t+d\), on \([1-d,0]\) \(A_d(t)=1\), and on \([0,1]\)
\(A_d(t)=1-t\).  Hence
\[
I_p(d)=\int_0^1 u^p\,du+(d-1)+\int_0^1 v^p\,dv
=\frac{2}{p+1}+d-1
=d-\frac{p-1}{p+1}.
\]
At \(d=1\) both expressions give \(2/(p+1)\); all claims on signs and
asymptotics follow from \(p>1\). \(\square\)

Define the positive number
\[
E_p:=2\int_0^\infty I_p(d)K(d)\,dd
=\frac12\int_0^\infty \frac{I_p(d)}{\sinh^2(d/2)}\,dd>0.
\tag{6}
\]
The integral is finite: near \(d=0\), \(I_p(d)\sim d^p\) and
\(K(d)\sim d^{-2}\), so the integrand is \(O(d^{p-2})\) with \(p-2>-1\);
at infinity \(I_p(d)\sim d\) and \(K(d)=O(e^{-d})\).

**Lemma 2 (integration by parts and \(p=2\)).** For every \(p>1\),
\[
E_p=\int_0^1 d^{p-1}\bigl(p-(p-1)d\bigr)\left(\coth\frac d2-1\right)dd
 -2\log(1-e^{-1}).
\tag{7}
\]
For \(p=2\), with \(\operatorname{Li}_3\) the trilogarithm,
\[
E_2=\frac{2\pi^2}{3}-4\zeta(3)+4\operatorname{Li}_3(e^{-1}).
\tag{8}
\]

*Proof.* Since
\(\frac{d}{dd}(\coth(d/2)-1)=-\frac12\sinh^{-2}(d/2)\), integration by
parts in (6) gives
\[
E_p=-\int_0^\infty I_p(d)\,d\bigl(\coth(d/2)-1\bigr)
=\int_0^\infty I_p'(d)\bigl(\coth(d/2)-1\bigr)\,dd.
\]
There are no boundary terms: \(I_p(0)=0\) and
\(I_p(d)(\coth(d/2)-1)=O(d\,e^{-d})\to0\) as \(d\to\infty\).  Inserting
the derivative of (5) and splitting \([0,1]\) and \([1,\infty)\) yields
(7), because \(\int_1^\infty(\coth(d/2)-1)dd=-2\log(1-e^{-1})\).

For \(p=2\), write \(\coth(d/2)-1=2/(e^d-1)=2\sum_{n\ge1}e^{-nd}\)
for \(d>0\).  Termwise integration of the polynomial against
\(e^{-nd}\) on \([0,1]\) gives
\[
\int_0^1(2d-d^2)e^{-nd}\,dd
=\frac{2}{n^2}-\frac{2}{n^3}+e^{-n}\Bigl(\frac{2}{n^3}-\frac1n\Bigr).
\]
Multiplying by \(2\), summing over \(n\ge1\), and using
\(\sum n^{-2}=\zeta(2)\), \(\sum n^{-3}=\zeta(3)\) and
\(\sum_{n\ge1}e^{-n}/n=-\log(1-e^{-1})\) gives
\[
E_2=4\zeta(2)-4\zeta(3)+4\operatorname{Li}_3(e^{-1})
+2\log(1-e^{-1})-2\log(1-e^{-1}),
\]
which is (8) after \(\zeta(2)=\pi^2/6\). \(\square\)

---

## 2. Decomposition of the staircase energy

Extend \(g_N\) to a non-increasing function
\(\widetilde g_N:\mathbb R\to[0,1]\) by
\(\widetilde g_N(\tau)=1\) for \(\tau<0\); on \([0,\infty)\) it coincides
with \(g_N\), and it is \(0\) for \(\tau\ge N^2+\tfrac12\).  For \(d\ge0\)
put
\[
A_N(d):=\int_{\mathbb R}|\widetilde g_N(t+d)-\widetilde g_N(t)|^p\,dt.
\tag{9}
\]

**Lemma 3.** Let \(N\ge4\) and \(h=1/N\).

1. If \(0\le d<N-1\), then
   \[
   A_N(d)=N h^p I_p(d).
   \tag{10}
   \]
2. If \(d\ge N-1\), then
   \[
   0\le A_N(d)\le L_N+d,\qquad L_N:=N^2-N+1.
   \tag{11}
   \]

*Proof.* The ramp supports \(I_k=[kN-\tfrac12,kN+\tfrac12]\), \(k=1,\dots,N\),
have pairwise distance \(N-1\).  On \(\mathbb R\),
\[
\widetilde g_N(t)=1-\sum_{k=1}^N h\,\phi\bigl(t-(kN-\tfrac12)\bigr).
\tag{12}
\]
Indeed each summand increases from \(0\) to \(1\) across \(I_k\), so its
increment contributes the drop \(h\) of the \(k\)-th ramp; since the
supports are disjoint, the sum does not exceed \(1\).

For \(0\le d<N-1\), the interval \((t,t+d)\) can meet at most one support
\(I_k\).  If it meets none, \(\widetilde g_N(t+d)=\widetilde g_N(t)\).  If
it meets \(I_k\), only the \(k\)-th term of (12) changes, and
\(|\widetilde g_N(t+d)-\widetilde g_N(t)|^p
=h^p|\phi(t+d-kN+\tfrac12)-\phi(t-kN+\tfrac12)|^p\).  Integrating over
\(t\in\mathbb R\) gives \(h^p I_p(d)\) for this \(k\), and summing over
the \(N\) translates gives (10).

For \(d\ge N-1\), since \(0\le\widetilde g_N\le1\),
\(|\widetilde g_N(t+d)-\widetilde g_N(t)|^p\le1\).  The difference is
zero unless \(t+d\ge N-\tfrac12\) and \(t\le N^2+\tfrac12\);
this set of \(t\)'s is an interval of length
\(L_N+d\).  This proves (11). \(\square\)

Let
\[
J_N:=\int_{\mathbb R}\int_{\mathbb R}
 |\widetilde g_N(\sigma)-\widetilde g_N(\tau)|^p K(\sigma-\tau)\,d\sigma\,d\tau .
\]
By symmetry in \(\sigma,\tau\),
\[
J_N=2\int_0^\infty K(d)A_N(d)\,dd.
\]
Using (10)-(11) at \(d=N-1\),
\[
J_N=2Nh^p\int_0^{N-1}I_p(d)K(d)\,dd+R_N,
\tag{13}
\]
where \(Nh^p=N^{1-p}\) and
\[
0\le R_N\le 2\int_{N-1}^\infty (L_N+d)K(d)\,dd.
\tag{14}
\]
Let
\[
T_N:=2\int_{N-1}^\infty I_p(d)K(d)\,dd\ge0.
\]
Then (6) and (13) give
\[
J_N=N^{1-p}E_p-N^{1-p}T_N+R_N.
\tag{15}
\]

It remains to compare \(J_N\) with the archived integral
\(I(g_N)\), which is over \([0,\infty)^2\).  Since
\(\widetilde g_N(\tau)=1\) for \(\tau<0\),
\[
J_N=I(g_N)+C_N,
\tag{16}
\]
where
\[
C_N:=2\int_{-\infty}^0\int_0^\infty
 |\widetilde g_N(\sigma)-1|^pK(\sigma-\tau)\,d\sigma\,d\tau\ge0.
\]
Now \(\widetilde g_N(\sigma)=1\) for \(\sigma\le N-\tfrac12\), so the
integrand vanishes there; if \(\sigma\ge N-\tfrac12\) we bound it by \(1\)
and integrate over \(\tau<0\):
\[
C_N\le 2\int_{N-1/2}^\infty\left(\int_{-\infty}^0K(\sigma-\tau)\,d\tau\right)d\sigma
=2\int_{N-1/2}^\infty\left(\int_\sigma^\infty K(u)\,du\right)d\sigma
=2\int_{N-1/2}^\infty\bigl(u-(N-\tfrac12)\bigr)K(u)\,du.
\tag{17}
\]
Combining (15)-(16),
\[
I(g_N)=N^{1-p}E_p-N^{1-p}T_N+R_N-C_N.
\tag{18}
\]

---

## 3. Kernel bounds and proof of the theorem

We use only the elementary inequalities
\[
\sinh x\ge x\quad(x\ge0),\qquad
\sinh x=\frac{e^x-e^{-x}}2\ge \frac{1-e^{-1}}2e^x\quad(x\ge\tfrac12).
\]
Consequently
\[
K(d)\le \frac1{d^2}\quad(d>0),
\qquad
K(d)\le C_0e^{-d}\quad(d\ge1),
\qquad
C_0:=\frac{1}{(1-e^{-1})^2}.
\tag{19}
\]
Indeed the second inequality follows from
\(\sinh(d/2)\ge (1-e^{-1})e^{d/2}/2\) for \(d\ge1\).

For \(N\ge4\), all lower limits below are \(\ge1\).

*Tail \(T_N\).* For \(d\ge N-1\ge1\), (5) gives
\(I_p(d)=d-\frac{p-1}{p+1}\le d\); hence
\[
T_N\le 2C_0\int_{N-1}^\infty d e^{-d}\,dd
=2C_0\,N e^{-(N-1)}.
\tag{20}
\]

*Remainder \(R_N\).* Since \(L_N=N^2-N+1\),
\[
R_N\le 2C_0\int_{N-1}^\infty(L_N+d)e^{-d}\,dd
=2C_0(L_N+N)e^{-(N-1)}
=2C_0(N^2+1)e^{-(N-1)}.
\tag{21}
\]

*Extension defect \(C_N\).* From (17) and (19),
\[
C_N\le 2C_0\int_{N-1/2}^\infty \bigl(u-(N-\tfrac12)\bigr)e^{-u}\,du
=2C_0e^{-(N-1/2)}.
\tag{22}
\]
(In (22) we used \(\int_a^\infty(u-a)e^{-u}du=e^{-a}\).)

*Proof of (3a), (3c).* From (18) and (20)-(22),
\[
\bigl|I(g_N)-N^{1-p}E_p\bigr|
\le N^{1-p}T_N+R_N+C_N.
\]
For \(N\ge4\), \(e^{-(N-1)}=e\,e^{-N}\), \(e^{-(N-1/2)}\le e\,e^{-N}\),
\(N^{2-p}\le N^2\) (because \(p>1\)) and \(N^2+1\le\frac{17}{16}N^2<2N^2\).
Thus
\[
N^{1-p}T_N\le 2C_0e\,N^2e^{-N},\quad
R_N\le 4C_0e\,N^2e^{-N},\quad
C_N\le 2C_0e\,N^2e^{-N},
\]
and the sum is at most \(8C_0e\,N^2e^{-N}\).  This is (3c), with
\(C_0=(1-e^{-1})^{-2}\).  In particular the error is \(o(N^{1-p})\) by the
exponential factor, proving (3a) since \(E_p>0\) by (6).

*Proof of (3b): upper bound.* By (16), (13) and (14),
\[
I(g_N)\le J_N\le N^{1-p}E_p+R_N.
\]
Using (21) and \(N^2+1\le2N^2\),
\[
N^{p-1}I(g_N)
\le E_p+4C_0e\,N^{1+p}e^{-N}
\le E_p+4C_0e\left(\frac{1+p}{e}\right)^{1+p}=:C_p,
\]
because the maximum of \(x^{1+p}e^{-x}\) on \(x>0\) is attained at
\(x=1+p\).  Thus \(I(g_N)\le C_pN^{1-p}\).

*Proof of (3b): lower bound.* Restrict the double integral defining
\(I(g_N)\) to the \(N\) pairwise disjoint squares \(I_k\times I_k\).
On \(I_k\), \(g_N\) is affine with slope \(-h=-1/N\), so for
\(\sigma,\tau\in I_k\)
\[
|g_N(\sigma)-g_N(\tau)|=h|\sigma-\tau|.
\]
The contribution of one square is
\[
h^p\int_{I_k}\!\int_{I_k}|\sigma-\tau|^pK(\sigma-\tau)\,d\sigma\,d\tau
=h^p\,2\int_0^1(1-d)d^pK(d)\,dd =:h^p c_p .
\]
Since the integrand is nonnegative, summing over the \(N\) squares gives
\[
I(g_N)\ge N h^p c_p=c_p\,N^{1-p}.
\]
Moreover \(K(d)\ge \frac{1}{4\sinh^2(1/2)}d^{-2}\) for \(0<d\le1\) (because
\(\sinh(d/2)\le d\sinh(1/2)\) for \(0\le d\le1\)), so
\[
c_p=2\int_0^1(1-d)d^pK(d)\,dd
\ge \frac{1}{2\sinh^2(1/2)}\int_0^1(1-d)d^{p-2}\,dd
=\frac{1}{2\sinh^2(1/2)\,p(p-1)}>0.
\]
This proves the lower bound and completes the proof of (3b). \(\square\)

---

## 4. Remarks on the mechanism and on the archived logarithm

The archived logarithmic factor came from bounding the near-pair kernel
by \(d^{-2}\) also for large \(d\).  In fact \(K(d)\le C_0e^{-d}\) for
\(d\ge1\), so all cross-scale interactions of the separated ramps are
exponentially small.  For \(d<N-1\) an interval of length \(d\) meets at
most one ramp, which gives the exact identity (10) and reduces the
whole leading term to \(N\) copies of the unit-ramp profile \(I_p(d)\).
The exponentially small corrections are recorded in (20)-(22), and the
resulting limit \(E_p\) is the exact asymptotic constant of this staircase
family.  The lower bound in (3b) uses only the self-energy inside each
linear ramp and shows that the \(N^{1-p}\) order cannot be improved for
the archived family.

For \(p=2\) the exact constant (8),
\(E_2=\frac{2\pi^2}{3}-4\zeta(3)+4\operatorname{Li}_3(e^{-1})\),
is a closed polylogarithmic value; the numerical evaluation is
\(3.319490351595327604830873208\ldots\).
