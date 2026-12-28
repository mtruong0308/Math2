# An explicit negative-energy Kaluza–Klein bubble initial datum that starts out contracting

*Member m1 — direction d10 — swarm `smy5auys4` — 27 December 2026*

---

## 1. Result

We work in five-dimensional vacuum gravity with Kaluza–Klein asymptotics
$M^{3,1}\times S^1_R$, in the conventions of Horowitz–Lu (arXiv:2507.22120):
on a time-symmetric four-dimensional slice the spatial metric is written
$${}^{(4)}ds^2=f_1(\rho)\,d\rho^2+\rho^2\,d\Omega_2^2+f_2(\rho)\,d\varphi^2,
\qquad \varphi\sim\varphi+2\pi R, \tag{1}$$
with $f_1=1+2m/\rho+O(\rho^{-2})$, $f_2=1+4\mu/\rho+O(\rho^{-2})$, and the
Kaluza–Klein ADM energy is $E=m+\mu$ (in units $G_4=1$, $G_5=2\pi R$).
The bubble is the smooth bolt at $\rho=\rho_0$ where $f_2(\rho_0)=0$ and the
$S^1$ collapses; its area is $A=4\pi\rho_0^2$ at $t=0$, and at a moment of time
symmetry its initial acceleration is
$$\ddot A=-8\pi\,{}^{(4)}R_{\theta\theta}(\rho_0) \tag{2}$$
(Corley–Jacobson, gr-qc/9403017; archived in
`results/kk_findings/d4_witten_bubble/report.md`). Thus $\ddot A>0$ means the
bubble starts out expanding and $\ddot A<0$ means it starts out contracting.

Horowitz–Lu (arXiv:2507.22120, Sec. V) state as an open question:
> *"It remains an open question whether any time-symmetric Kaluza–Klein bubble
> spacetime with a negative energy always starts out expanding."*

**Theorem (counterexample).** For every $R$ satisfying
$$\frac{4}{7}<R^2<\frac{13}{21}, \tag{3}$$
there is a smooth, complete, time-symmetric vacuum initial datum of the form
(1) with a smooth bolt at $\rho_0=1$, asymptotic $S^1$ radius $R$, ADM energy
$$E(R)=\frac{147}{416}-\frac{7}{32R^2}, \tag{4}$$
and initial bubble acceleration
$$\ddot A(R)=-8\pi\left(1-\frac{4}{7R^2}\right). \tag{5}$$
On the interval (3), $E(R)<0$ while $\ddot A(R)<0$. Hence this datum has
negative ADM energy and starts out **contracting**; the quoted conjecture is
false. At $R^2=3/5$ (the representative point used in the verification
script),
$$E=-\frac{7}{624}<0,\qquad {}^{(4)}R_{\theta\theta}(1)=\frac{1}{21}>0,
\qquad \ddot A=-\frac{8\pi}{21}<0. \tag{6}$$
At $R^2=13/21$ the family has an additional exact zero-energy member with
$\ddot A=-8\pi/13<0$; it is not the Witten solution (whose $R=\rho_0$).

The rest of this report gives a self-contained proof of (4)–(6), including
the explicit metric and the regularity proof.

---

## 2. Setup and the two elementary identities

We use the ansatz
$$f_2=\alpha,\qquad f_1=\frac{1}{\alpha\beta},\qquad
ds_4^2=\frac{d\rho^2}{\alpha(\rho)\beta(\rho)}
+\rho^2 d\Omega_2^2+\alpha(\rho)\,d\varphi^2. \tag{7}$$
Define
$$h_1=\alpha+2\rho\alpha'+\frac{\rho^2}{2}\alpha'',\qquad
h_2=\rho\left(\alpha+\frac{\rho\alpha'}{4}\right). \tag{8}$$

### Lemma 1 (Hamiltonian constraint and smooth-bolt condition)
For the metric (7),
$$-\frac{\rho^2}{2}{}^{(4)}R=-1+h_1\beta+h_2\beta'. \tag{9}$$
Consequently ${}^{(4)}R=0$ if and only if
$$h_2\beta'+h_1\beta=1. \tag{10}$$
If $\alpha(\rho_0)=0$, $\alpha'(\rho_0)>0$, $\beta(\rho_0)>0$, and the solution
of (10) is smooth at $\rho_0$, then the metric is smooth at the bolt
$\rho=\rho_0$ precisely when
$$\frac{\alpha'(\rho_0)\,R^2\,\beta(\rho_0)}{4}=1. \tag{11}$$

**Proof.** Formula (9) is a direct Christoffel/Ricci computation; it is checked
symbolically in `verify.py` for arbitrary functions $\alpha,\beta$ (and then
again for the explicit functions below). For (11), put
$\rho=\rho_0+u^2$. Since $\alpha,\beta$ are smooth and $\alpha(\rho_0)=0$,
$\alpha(\rho_0+u^2)=\alpha'(\rho_0)u^2+O(u^4)$ and
$\beta(\rho_0+u^2)=\beta(\rho_0)+O(u^2)$. Hence
$f_1d\rho^2+ f_2d\varphi^2
=\frac{4\,du^2}{\alpha'(\rho_0)\beta(\rho_0)}\,(1+O(u^2))
+\alpha'(\rho_0)u^2d\varphi^2\,(1+O(u^2))$.
With $\varphi\in[0,2\pi R]$, set $s=2u/\sqrt{\alpha'(\rho_0)\beta(\rho_0)}$;
the metric is $ds^2+s^2d\varphi^2$ at leading order in every transverse
direction only when $\alpha'(\rho_0)R^2\beta(\rho_0)/4=1$. Conversely, under
(11), every metric coefficient is an analytic function of $s^2$ (even in $s$)
and the metric extends smoothly over $s=0$. $\square$

### Lemma 2 (initial acceleration)
Let $(M^4,g_4)$ be a smooth time-symmetric vacuum initial datum of the form (1)
with a smooth bolt at $\rho=\rho_0$, and let $A(t)$ be the area of the bolt
under the vacuum evolution. Then
$$\ddot A(0)=-8\pi\,{}^{(4)}R_{\theta\theta}(\rho_0). \tag{12}$$

**Proof.** The bolt is the fixed-point set of the $U(1)$ Killing field
$\partial_\varphi$; a fixed-point set of an isometry is totally geodesic. In
Gaussian normal coordinates based on the time-symmetric slice, the worldline
of a point of the bolt at fixed angles is therefore a geodesic, and
$A(t)=4\pi g_{\theta\theta}(\rho_0,t)$ with $t$ proper time. The standard
evolution (Gauss–Codazzi) identity at a moment of time symmetry, where the
extrinsic curvature $K_{ij}=0$, is
$\partial_t^2g_{ij}=2({}^{(5)}R_{ij}-{}^{(4)}R_{ij})$. Vacuum
${}^{(5)}R_{\theta\theta}=0$ gives
$\partial_t^2g_{\theta\theta}=-2{}^{(4)}R_{\theta\theta}$ and hence
$\ddot A=4\pi\partial_t^2g_{\theta\theta}
=-8\pi{}^{(4)}R_{\theta\theta}$. $\square$

For the family (7), a direct computation gives the exact bolt value
$${}^{(4)}R_{\theta\theta}(\rho_0)=1-\rho_0\alpha'(\rho_0)\beta(\rho_0)
\;\;\text{(when }\alpha(\rho_0)=0\text{)}; \tag{13}$$
this is checked symbolically in `verify.py` and agrees with the general
formula used in `d4_witten_bubble`.

---

## 3. The explicit family ($\rho_0=1$)

Fix $\rho_0=1$ (scaling $\rho\mapsto\rho_0\rho$, $R\mapsto\rho_0R$ gives the
general case). Choose
$$\alpha(\rho)=1-\rho^{-7},\qquad \rho\ge1. \tag{14}$$
Then
$$\alpha'(\rho)=7\rho^{-8},\qquad
h_1(\rho)=1-15\rho^{-7},\qquad
h_2(\rho)=\rho+\frac{3}{4\rho^6}>0. \tag{15}$$
Using Lemma 1, smoothness at $\rho=1$ requires
$$\beta(1)=\beta_0:=\frac{4}{\alpha'(1)^2R^2}=\frac{4}{49R^2}>0. \tag{16}$$

We solve (10) with this initial value. Define
$$e^{J(\rho)}:=\rho\left(\frac{4+3\rho^{-7}}{7}\right)^3
=\frac{(4\rho^7+3)^3}{343\,\rho^{20}}. \tag{17}$$
A direct differentiation gives
$$\frac{dJ}{d\rho}=\frac{h_1(\rho)}{h_2(\rho)}. \tag{18}$$
Indeed, with $u=\rho^{-7}$,
$$\frac{dJ}{d\rho}=\frac1\rho\left(1-\frac{63u}{4+3u}\right)
=\frac{4-60u}{\rho(4+3u)}
=\frac{1-15u}{\rho(1+\frac34u)}
=\frac{h_1}{h_2}. \tag{19}$$
Hence the general solution of (10) is
$$\beta(\rho)=e^{-J(\rho)}
\left[\beta_0+\int_1^\rho\frac{e^{J(y)}}{h_2(y)}\,dy\right]. \tag{20}$$
Now
$$\frac{e^{J}}{h_2}
=\frac{4}{343}(4+3\rho^{-7})^2
=\frac{64}{343}+\frac{96}{343}\rho^{-7}
+\frac{36}{343}\rho^{-14}. \tag{21}$$
Therefore the integral is elementary:
$$\int_1^\rho\frac{e^{J(y)}}{h_2(y)}dy
=\frac{64}{343}(\rho-1)+\frac{16}{343}(1-\rho^{-6})
+\frac{36}{4459}(1-\rho^{-13}), \tag{22}$$
and
$$Q(\rho):=\beta_0+\int_1^\rho\frac{e^{J(y)}}{h_2(y)}dy
=\beta_0+\frac{64}{343}\rho-\frac{588}{4459}
-\frac{16}{343}\rho^{-6}-\frac{36}{4459}\rho^{-13}, \tag{23}$$
$$\beta(\rho)=\frac{Q(\rho)}{e^{J(\rho)}}. \tag{24}$$

### Proposition 1 (regularity and positivity)
For every $R>0$, the metric (7), (14), (24) is a smooth, complete, four-dimensional
Riemannian manifold with a smooth bolt at $\rho=1$; it is asymptotically
$R^3\times S^1_R$, and satisfies ${}^{(4)}R=0$ identically.

**Proof.** Since $h_1,h_2$ are rational and $h_2>0$, the linear ODE (10) with
initial value (16) has a unique smooth solution on $[1,\infty)$; (24) is that
solution by (18)–(23). Positivity of $\beta$ is immediate from the explicit
bound
$$Q(\rho)\ge \beta_0+\frac{64}{343}(\rho-1)>0 \qquad(\rho\ge1), \tag{25}$$
because $\rho^{-6}\le1$ and $\rho^{-13}\le1$ imply
$$Q-\left(\beta_0+\frac{64}{343}(\rho-1)\right)
=\frac{244}{4459}-\frac{16}{343\rho^6}-\frac{36}{4459\rho^{13}}
\ge\frac{244}{4459}-\frac{16}{343}-\frac{36}{4459}=0.$$ Also
$e^{J}>0$ and $\alpha(\rho)>0$ for $\rho>1$. The smooth-bolt condition (11)
holds because $\alpha'(1)=7$ and $\beta_0=4/(49R^2)$:
$7\cdot R^2\cdot (4/(49R^2))/4=1$. Lemma 1 then gives smoothness at
$\rho=1$; for $\rho>1$ all coefficients are positive and smooth. At infinity
$\alpha\to1$, $\beta\to1$, so $f_1,f_2\to1$ and the circle has circumference
$2\pi R$, while $\int_1^\infty\sqrt{f_1}\,d\rho=\infty$, giving
completeness. Finally (10) is equivalent to ${}^{(4)}R=0$ by Lemma 1. $\square$

### Proposition 2 (ADM energy)
For the family above,
$$\beta(\rho)=1+\frac{b_1}{\rho}+O(\rho^{-6}),\qquad
b_1=\frac{7}{16R^2}-\frac{147}{208}, \tag{26}$$
and the KK ADM energy is
$$E(R)=m+\mu=-\frac{b_1}{2}
=\frac{147}{416}-\frac{7}{32R^2}. \tag{27}$$

**Proof.** Put $C=64/343$. From (17), $e^{J}=C\rho[1+O(\rho^{-7})]$. From
(23), $Q=C\rho+D+O(\rho^{-6})$ with
$D=\beta_0-588/4459$. Hence
$$\beta=\frac{Q}{e^J}
=1+\frac{D}{C\rho}+O(\rho^{-6}), \tag{28}$$
so $b_1=D/C$. Using $\beta_0=4/(49R^2)$ and $588/4459=12/91$,
$$\frac{D}{C}
=\frac{343}{64}\left(\frac{4}{49R^2}-\frac{12}{91}\right)
=\frac{7}{16R^2}-\frac{147}{208}. \tag{27'}$$
Now $\alpha=1-\rho^{-7}=1+O(\rho^{-7})$ gives
$f_2=1+0\cdot\rho^{-1}+O(\rho^{-2})$, hence $\mu=0$. Also
$\alpha\beta=1+b_1\rho^{-1}+O(\rho^{-2})$ gives
$f_1=1-b_1\rho^{-1}+O(\rho^{-2})$, hence $2m=-b_1$ and $m=-b_1/2$.
Therefore $E=m+\mu=-b_1/2$, which is (27). $\square$

### Proposition 3 (bolt Ricci component and acceleration)
For the family above,
$${}^{(4)}R_{\theta\theta}(1)=1-7\beta_0
=1-\frac{4}{7R^2}, \tag{29}$$
and
$$\ddot A(R)=-8\pi\left(1-\frac{4}{7R^2}\right). \tag{30}$$

**Proof.** By (13) and $\alpha'(1)=7$, ${}^{(4)}R_{\theta\theta}(1)
=1-7\beta_0$; substituting (16) gives (29). Equation (30) is Lemma 2. $\square$

---

## 4. Proof of the theorem and the sharp thresholds

From (27),
$$E(R)<0
\iff \frac{147}{416}<\frac{7}{32R^2}
\iff R^2<\frac{7\cdot416}{32\cdot147}
=\frac{13}{21}. \tag{31}$$
From (30),
$$\ddot A(R)<0
\iff 1-\frac{4}{7R^2}>0
\iff R^2>\frac{4}{7}. \tag{32}$$
Since
$$\frac{4}{7}=\frac{12}{21}<\frac{13}{21}, \tag{33}$$
the interval $\frac{4}{7}<R^2<\frac{13}{21}$ is nonempty. Every $R$ in this
interval satisfies both $E(R)<0$ and $\ddot A(R)<0$. This proves the theorem.

At the rational point $R^2=3/5$ (indeed $12/21<3/5=0.6<13/21\approx0.61905$),
$$\beta_0=\frac{4}{49\cdot(3/5)}=\frac{20}{147},\qquad
E=\frac{147}{416}-\frac{7}{32\cdot(3/5)}
=\frac{147}{416}-\frac{35}{96}=-\frac{7}{624}, \tag{34}$$
$${}^{(4)}R_{\theta\theta}(1)=1-\frac{4}{7\cdot(3/5)}
=1-\frac{20}{21}=\frac{1}{21},\qquad
\ddot A=-\frac{8\pi}{21}. \tag{35}$$
At $R^2=13/21$,
$$E=0,\qquad {}^{(4)}R_{\theta\theta}(1)
=1-\frac{4}{7\cdot(13/21)}=\frac{1}{13},\qquad
\ddot A=-\frac{8\pi}{13}, \tag{36}$$
so the family also contains an exact zero-energy non-Witten KK bubble initial
datum that starts out contracting.

---

## 5. Scope, limitations, and what is not claimed

1. **Initial data, not evolution.** The theorem concerns the initial data at a
   moment of time symmetry and the sign of the initial acceleration (2). We do
   not evolve the data, and we make no claim about whether the bubble later
   turns around, forms a horizon, or produces a singularity. In particular,
   this does not contradict the numerical observation of Corley–Jacobson that
   all *Brill–Horowitz* negative-energy bubbles expand initially; our family
   lies outside the Brill–Horowitz/Reissner–Nordström ansatz.
2. **Counterexample, not a classification.** We do not prove that all
   non-Brill–Horowitz negative-energy bubbles contract, nor characterize all
   time-symmetric KK data with negative energy. We give one explicit
   counterexample interval.
3. **Classical vacuum gravity.** No matter, no cosmological constant, no
   quantum gravity, no higher-curvature terms, and no claim about the
   positive-energy theorem or its spinor hypotheses are made.
4. **Zero-energy "small bubble" question.** The archived open item C1 also
   asks for zero-energy initial data resembling the KK vacuum outside a small
   region. The member (36) has bubble areal radius $\rho_0=1$ and asymptotic
   circle radius $R=\sqrt{13/21}<1$; it is an exact zero-energy datum but it
   is not in the small-bubble regime $\rho_0\ll R$. That separate question is
   not settled here.
5. **ADM conventions.** We use the standard KK ADM energy conventions of
   Horowitz–Lu (arXiv:2507.22120), namely $G_4=1$, $G_5=2\pi R$,
   $E=m+\mu$ for the asymptotic coefficients in (1). Changing the overall
   normalization rescales both $E$ and the acceleration; the sign conclusion
   is convention independent.

---

## 6. Relation to the archived programme and to the other board directions

The archived `results/kk_findings/d4_witten_bubble/report.md` established:
the Witten 5D Euclidean instanton and its action
$B=\pi R^2/(8G_4)=\pi^2R^3/(4G_5)$; the singular-instanton action and its
reconciliation with the defect tension; the Horowitz–Lu family with
$E\sim-p^3/(2^9R^2)$ and its Brill–Pfister check; and the spectator-scalar
Casimir potential with no minimum. Its open list (and `results/kk_roadmap.md`,
item **C1**) records precisely:
- zero-energy small-bubble initial data; and
- the conjecture "negative $E$ implies initial expansion" (quoted from
  arXiv:2507.22120v2, Sec. V).

This report addresses the second of those two open points: it refutes the
conjecture by the exact family (14), (24) with the closed-form energy (27)
and acceleration (30). The first point remains open. This work is disjoint
from active board directions d1 (higher-curvature reductions), d2 (black-hole
thermodynamics), d3 (M-theory/IIA), d5 (classical/null KK solutions), d6 (KK
graviton decays), d8 (Gregory–Laflamme), and d9 (p-adic/adelic KK).

---

## 7. Deterministic verification

`verify.py` in this directory performs, with SymPy and independently with
SciPy/NumPy:
1. the general identity (9), the bolt formula (13), and the smoothness
   condition (11);
2. the identities (15), (18), (21)–(24), the positivity bound (25), the
   series (26)–(28), and the exact expressions (27), (29), (30), (34)–(36);
3. a direct symbolic Ricci-tensor computation for the explicit metric at
   $R^2=3/5$, returning ${}^{(4)}R=0$ and ${}^{(4)}R_{\theta\theta}(1)=1/21$;
4. an independent numerical integration of the linear ODE (10) for several
   $R^2\in\{0.50,0.55,4/7,0.58,3/5,0.61,13/21,1.0\}$ with Radau tolerances
   $10^{-12}$, comparing both $\beta(\rho)$ and the extracted ADM energy
   against (24) and (27) to better than $10^{-7}$.

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED`.
