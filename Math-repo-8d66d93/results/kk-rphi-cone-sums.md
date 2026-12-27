# Cone-restricted indefinite KK sums at quadratic irrationals

**Normalisation, exact constants, the golden-ratio envelope, and other quadratic ratios**

Member `m7`, swarm `smxut12bf`.  Scripts are in `results/` (`k1_normalisation.py`, `k2_phi_certificate.py`,
`k3_quadratic.py`, `cone_core.py`) and the printed certificates in
`results/kphi_out/`; run `bash results/run_all_kphi.sh` to regenerate them.

---

## 0. Summary: the normalisation question, answered

The six-dimensional two-time KK tower has mode form
$Q(n_0,n_4)=(2\pi n_4/L_4)^2-(2\pi n_0/L_0)^2$ and weight $s=D/2=3$.
In the gauge $2\pi/L_4=1$ and with $r=L_4/L_0$,

$$q(n_0,n_4)=n_4^2-r^2n_0^2,\qquad S(k)=\sum_{n_4>k|n_0|}\bigl(n_4^2-r^2n_0^2\bigr)^{-3}
\quad(k>r>1). \tag{0.1}$$

The rapidity is $\eta=\operatorname{artanh}(r n_0/n_4)$; the chamber
$n_4>r|n_0|$ is all $\eta\in\mathbb R$, and the cone $n_4>k|n_0|$ is
$|\eta|<\eta_{\max}(k)$ with $\eta_{\max}(k)=\operatorname{artanh}(r/k)$.  Define the
one-sign rapidity sum and the chamber sum

$$\Phi^{\rm one}_r(T)=\sum_{\substack{q\ge1,\ p>rq\\ 0<\eta(p,q)<T}}(p^2-r^2q^2)^{-3},
\qquad
\Phi^{\rm ch}_r(T)=\sum_{\substack{n_4>r|n_0|\\ |\eta|<T}}q(n_0,n_4)^{-3}
=\zeta(6)+2\Phi^{\rm one}_r(T). \tag{0.2}$$

**The resolution at $r=\varphi=(1+\sqrt5)/2$.**  Put

$$\mathcal Z:=\zeta(3)L(3,\chi_5)=1.0275480117416704481\ldots,\qquad
A:=\Bigl(\frac{2\varphi}{\sqrt5}\Bigr)^{-3}=\frac{5\sqrt5}{8\varphi^3}
=0.32991502812526287949\ldots, \tag{0.3}$$

with $\chi_5$ the character of conductor $5$ ($\chi_5(\pm1)=1$,
$\chi_5(\pm2)=-1$, $\chi_5(0)=0$).  Then

$$\boxed{\ a_\eta(\varphi):=\lim_{T\to\infty}\frac{\Phi^{\rm ch}_\varphi(T)}{T}
=\frac{A\,\mathcal Z}{\log\varphi}
=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)
=0.70447880442634964756\ldots\ } \tag{0.4}$$

and, with $T=\eta_{\max}(k)=\operatorname{artanh}(\varphi/k)$,

$$\boxed{\ S(k)=\zeta(6)+a_\eta(\varphi)\,T+O(1)\ }\tag{0.5}$$

with the explicit proved constants

$$\Bigl|\Phi^{\rm one}_\varphi(T)-\frac{\Sigma_*}{2\log\varphi}T\Bigr|\le 0.404104
\quad(T\ge0),\qquad \Sigma_*:=A\mathcal Z=0.3390035311938111574\ldots, \tag{0.6}$$

$$\Bigl|S(k)-\zeta(6)-a_\eta(\varphi)\operatorname{artanh}\frac{\varphi}{k}\Bigr|\le 0.808209
\quad(k>\varphi). \tag{0.7}$$

Now the number in the problem statement,

$$\frac{5\sqrt5}{2\varphi^3\log\varphi}=4\,\frac{A}{\log\varphi}=2.7423684202639802249\ldots, \tag{0.8}$$

is **not** the coefficient of the cone sum (0.5), and it is not the coefficient of
any unweighted lattice sum either.  It is the **geometric single-orbit-per-sector
coefficient**: four sectors, the dominant-orbit limiting weight
$A=(2\varphi/\sqrt5)^{-3}$, and rapidity density $1/\log\varphi$ per sector give
$4A/\log\varphi$.  It omits the arithmetic orbit sum $\mathcal Z$ (and, if one
keeps all ray multiples of that orbit, multiplies by $\zeta(6)$ only, giving
$4\zeta(6)A/\log\varphi=2.78993\ldots$).  The exact relations are

$$4a_\eta(\varphi)=\frac{5\sqrt5}{2\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)
=2.8179152177053985902\ldots, \tag{0.9}$$

$$\frac{5\sqrt5/(2\varphi^3\log\varphi)}{a_\eta(\varphi)}
=\frac{4}{\zeta(3)L(3,\chi_5)}=3.8927621427830814585\ldots, \tag{0.10}$$

$$4a_\eta(\varphi)-\frac{5\sqrt5}{2\varphi^3\log\varphi}
=0.0755467974414183653\ldots
=\bigl(\zeta(3)L(3,\chi_5)-1\bigr)\frac{5\sqrt5}{2\varphi^3\log\varphi}. \tag{0.11}$$

The coefficient of the **full-lattice magnitude box sum**
$\sum_{\max(|n_0|,|n_4|)\le\Lambda}|q(n_0,n_4)|^{-3}$ is $4a_\eta(\varphi)=2.817915\ldots$
(two chambers and two wedge halves, each with coefficient $a_\eta$ because at
$\varphi$ the fundamental unit has norm $-1$); the coefficient of a **one-chamber**
magnitude box sum is $a_\eta(\varphi)$, the same as the cone.  Thus:

| sum at $r=\varphi$ | asymptotic variable | exact coefficient | numeric |
|---|---|---|---|
| one-sign rapidity sum $\Phi^{\rm one}_\varphi(T)$ | $T$ | $a_\eta/2=\Sigma_*/(2\log\varphi)$ | $0.3522394022132\ldots$ |
| chamber rapidity sum $\Phi^{\rm ch}_\varphi(T)$ | $T=\eta_{\max}$ | $a_\eta$ | $0.7044788044263\ldots$ |
| literal cone sum $S(k)$ | $\eta_{\max}=\operatorname{artanh}(\varphi/k)$ | $a_\eta$ | $0.7044788044263\ldots$ |
| cone sum in $\delta=k-\varphi$ | $\log(1/\delta)$ | $a_\eta/2$ | $0.3522394022132\ldots$ |
| magnitude box, one chamber | $\log\Lambda$ | $a_\eta$ | $0.7044788044263\ldots$ |
| magnitude box, full lattice | $\log\Lambda$ | $4a_\eta$ | $2.8179152177054\ldots$ |
| norm form $p^2-pq-q^2$, full box | $\log\Lambda$ | $4a_\eta/A=4\mathcal Z/\log\varphi$ | $8.5413364\ldots$ |
| primitive unit orbit $\times$ 4 sectors (no $\zeta(6)$, no $\mathcal Z$) | $\log\Lambda$ | $4A/\log\varphi$ | $2.7423684202640\ldots$ |

Two corrections to `results/kk-phi-lean.md` follow from this:
(i) the displayed value in `kk-phi-lean.md` was
$\Sigma_*=\frac{5\sqrt5}{8}\zeta(3)L(3,\chi_5)=0.3390035\ldots$, missing a
factor $\varphi^{-3}$ — the correct display is $\Sigma_*=\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)=0.3390035311938\ldots$
(the expression as printed equals $1.4360420027495\ldots$); the numerical value
quoted there is the correct one; this has since been corrected in `kk-phi-lean.md`;
(ii) the constants $0.42$ and $1.6$ were asserted there.  They are proved here, with
explicit bounds $0.404104$ and $0.808209$ (Result 7 below; the observed global
maximum is $0.391032$, attained just before the Fibonacci jump at
$T=\eta(2,1)=\operatorname{artanh}(\varphi/2)=1.124177\ldots$).

---

## 1. Conventions and the objects compared

Let $r>1$ be a real quadratic irrational with Galois conjugate $r'<r$.  Assume
$T_0:=r+r'\in\mathbb Z$, $N_0:=rr'\in\mathbb Z$ and $T_0\ge0$ (all cases below
satisfy this; $\sqrt D$ has $T_0=0$, $\varphi$ has $T_0=1$, $\varphi^2$ has
$T_0=3$, $1+\sqrt2$ has $T_0=2$, $(3+\sqrt{13})/2$ has $T_0=3$).  Put
$\Delta=T_0^2-4N_0>0$ and

$$Q(p,q)=(p-rq)(p-r'q)=p^2-T_0pq+N_0q^2\in\mathbb Z,\qquad
q_{\rm mod}(p,q)=p^2-r^2q^2. \tag{1.1}$$

For $r=\sqrt D$ one has $r'=-r$, $Q=q_{\rm mod}=p^2-Dq^2$; for
$r=\varphi$ one has $r'=\psi=-1/\varphi$, $Q=p^2-pq-q^2$ and
$q_{\rm mod}=p^2-\varphi^2q^2$.  The chamber is
$\mathcal C=\{q\ge1,\ p>rq\}$; on it both factors in (1.1) are positive.  The
rapidity is $\eta(p,q)=\operatorname{artanh}(rq/p)=\frac12\log\frac{p+rq}{p-rq}>0$.

Let $\varepsilon=d+cr>1$ ($c,d\in\mathbb Z$) be the fundamental totally positive
unit of the order $\mathbb Z[r]$ (so $N(\varepsilon)=(d+cr)(d+cr')=1$; if the
fundamental unit has norm $-1$, $\varepsilon$ is its square).  Define

$$u:=d+cT_0,\quad v:=c,\qquad
M=\begin{pmatrix}u&-cN_0\\ c&d\end{pmatrix}\in SL_2(\mathbb Z). \tag{1.2}$$

Then $M(r,1)=\varepsilon(r,1)$ and $M(r',1)=\varepsilon^{-1}(r',1)$.  The
fundamental domain is

$$\mathcal D=\{q\ge1,\ p/q\ge u/v\}. \tag{1.3}$$

**KK origin of the sum.**  On $M^6=\mathbb R^{3,1}\times S^1_{L_4}\times S^1_{L_0}$
with the second circle timelike, a free scalar of mass $m$ has mode expansion with
momenta $2\pi n_4/L_4$ and $2\pi n_0/L_0$, and the 4D mass-squared is
$M^2_{n_0n_4}=m^2+Q(n_0,n_4)$ with $Q=(2\pi n_4/L_4)^2-(2\pi n_0/L_0)^2$
(see `results/kk-6d-2time.md`, `results/kk-simul.md`).  The one-loop sum carries
$Q^{-s}$ with $s=D/2=3$.  Because $Q$ is indefinite, the unrestricted lattice sum
diverges: for irrational $r=L_4/L_0$ there are infinitely many pairs with $Q$
bounded (near the null rays), so no summation order converges.  Restricting to a
strict subcone $n_4>k|n_0|$ ($k>r$) keeps the lattice a fixed angle away from the
null rays and gives an absolutely convergent sum; in the rapidity
$\eta=\operatorname{artanh}(r n_0/n_4)$ the subcone is the window
$|\eta|<\eta_{\max}(k)=\operatorname{artanh}(r/k)$.  The price is that the
window is a choice of time orientation and maximal speed, i.e. of the causal
structure of the Lorentzian torus; the value depends on the window, and what is
canonical is its slope in $\eta$ (the amplitude $a_\eta(r)$ below).  The
comparison of the four sectors and the exact arithmetic constant are the subject
of this report; the background geometry and the Lorentzian no-go statements are
in `results/kk-simul.md` and `results/kk-ctc.md`.

The four sums compared in §0 are:
$S(k)=\sum_{n_4>k|n_0|}q_{\rm mod}(n_0,n_4)^{-3}$;
$\Phi^{\rm one}_r(T)=\sum_{\mathcal C,\ \eta<T}q_{\rm mod}^{-3}$;
$\Phi^{\rm ch}_r(T)=\sum_{n_4>r|n_0|,\ |\eta|<T}q_{\rm mod}^{-3}=\zeta(6)+2\Phi^{\rm one}_r(T)$ (the axis $n_0=0$ contributes $\zeta(6)$);
$B_{\rm ch}(\Lambda)=\sum_{n_4>r|n_0|,\ \max(|n_0|,|n_4|)\le\Lambda}|q_{\rm mod}|^{-3}$;
$B_{\rm full}(\Lambda)=\sum_{\max(|n_0|,|n_4|)\le\Lambda}|q_{\rm mod}|^{-3}$.

---

## 2. The exact normalisation identity

**Result 1 (model form versus norm form).**  Identically in $p,q,r,r'$,

$$\boxed{\ q_{\rm mod}(p,q)=\frac{2r}{r-r'}\,Q(p,q)-\frac{r+r'}{r-r'}(p-rq)^2\ } \tag{2.1}$$

*Proof.*  Factor $(p-rq)$:
$\frac{2r}{r-r'}(p-r'q)-\frac{r+r'}{r-r'}(p-rq)
=\frac{1}{r-r'}[(2r-r-r')p+(-2rr'+r^2+rr')q]
=\frac{1}{r-r'}[(r-r')p+(r^2-rr')q]=p+rq$. ∎

(Symbolic check: `k1_normalisation.py`, §1; it prints `0` for the difference.)

Consequently, along every orbit of $M$ the model weight approaches the norm
weight with an exactly known geometric rate:

**Result 2 (orbit law).**  Let $d=(p_0,q_0)\in\mathcal D$, $x:=p_0-rq_0>0$,
$v_0:=p_0-r'q_0>0$, $m_d:=Q(d)=xv_0\in\mathbb Z_{>0}$, and
$(p_k,q_k)=M^k d$.  Then for every $k\ge0$

$$p_k-rq_k=\varepsilon^{-k}x,\qquad p_k-r'q_k=\varepsilon^{k}v_0, \tag{2.2}$$

$$q_k=\frac{\varepsilon^{k}v_0-\varepsilon^{-k}x}{r-r'},\qquad
p_k=\frac{r\varepsilon^{k}v_0-r'\varepsilon^{-k}x}{r-r'}, \tag{2.3}$$

$$Q(p_k,q_k)=m_d,\qquad
q_{\rm mod}(p_k,q_k)=\frac{2r}{r-r'}m_d-\frac{r+r'}{r-r'}\varepsilon^{-2k}x^2
\;\uparrow\;\frac{2r}{r-r'}m_d. \tag{2.4}$$

The rapidity along the orbit is

$$\eta_k=k\log\varepsilon+\theta_d+\delta_k(d),\qquad
\theta_d:=\frac12\log\Bigl(\frac{2r}{r-r'}\frac{v_0}{x}\Bigr),\qquad
\delta_k(d):=\frac12\log\bigl(1-\beta_d\varepsilon^{-2k}\bigr), \tag{2.5}$$

with $\beta_d=\frac{r+r'}{2r}\frac{x}{v_0}\in[0,1)$.  In particular
$\delta_k\le0$, $\delta_k\to0$ and $|\delta_k|\le C_d\varepsilon^{-2k}$.

*Proof.*  $M$ acts by $(p_k-rq_k)=\varepsilon^{-k}(p_0-rq_0)$ and
$(p_k-r'q_k)=\varepsilon^{k}(p_0-r'q_0)$; (2.3) follows by solving the two linear
equations.  Then $Q(p_k,q_k)$ is the product of the two factors in (2.2).  For
(2.4) insert $p_k+rq_k=\frac{2rv_k-(r+r')u_k}{r-r'}$ with
$u_k=p_k-rq_k$, $v_k=p_k-r'q_k$.  For (2.5),
$e^{2\eta_k}=\frac{p_k+rq_k}{u_k}=\frac{2r}{r-r'}\frac{v_k}{u_k}-\frac{r+r'}{r-r'}$
and $v_k/u_k=(v_0/x)\varepsilon^{2k}$. ∎

(Numerical verification of (2.2)–(2.5) at
$r=\varphi,\sqrt2,\sqrt3,1+\sqrt2,\varphi^2$: `k1_normalisation.py`, §2, all `OK=True`.)

**Result 3 (fundamental-domain partition).**  $M$ maps $\mathcal C$ into
$\mathcal C$, and every point of $\mathcal C$ is uniquely $M^k d$ with $k\ge0$
and $d\in\mathcal D$; thus $\mathcal C=\bigsqcup_{k\ge0}M^k\mathcal D$.

*Proof.*  $p'-rq'=\varepsilon(p-rq)>0$ and
$q'=vp+dq>vrq+dq=\varepsilon q>0$, so $M\mathcal C\subset\mathcal C$.
Conversely $M^{-1}(p,q)=(dp+cN_0q,-cp+uq)$ satisfies
$p'-rq'=\varepsilon^{-1}(p-rq)>0$ and $q'=uq-cp$.  One has
$u/v-r=(u-rv)/v=(d+cr')/v>0$, so $u/v>r$.  If $p/q<u/v$ then $q'>0$ and
$q'=uq-cp<uq-crq=(u-cr)q=(d+cr')q=\varepsilon^{-1}q<q$; if $p/q\ge u/v$ then
$q'\le0$ and the point is in $\mathcal D$.  Descending by $M^{-1}$ strictly
decreases the positive integer $q$ until it lands in $\mathcal D$, where it stops;
uniqueness follows because $M^{-1}\mathcal D$ has $q'\le0$. ∎

**Result 4 (the arithmetic normalisation).**  With the convention that
$\Phi^{\rm one}$ is one-sign ($q\ge1$) and $\Phi^{\rm ch}$ is the full chamber
(both signs of $n_0$, axis included),

$$\boxed{\ \Phi^{\rm one}_r(T)=\frac{W_r}{\log\varepsilon}\,T+O(1),\qquad
\Phi^{\rm ch}_r(T)=a_\eta(r)\,T+O(1),\qquad
a_\eta(r)=\frac{2W_r}{\log\varepsilon}\ } \tag{2.6}$$

where

$$\boxed{\ W_r:=\sum_{d\in\mathcal D}w_d,\qquad
w_d:=\Bigl(\frac{r-r'}{2r\,m_d}\Bigr)^3,\qquad
W_r=\zeta(6)\Bigl(\frac{r-r'}{2r}\Bigr)^3
\sum_{\mathcal O\ {\rm primitive}}m_{\mathcal O}^{-3}\ } \tag{2.7}$$

(the last expression is the primitive-orbit form; the sum over all $d\in\mathcal D$
already includes the ray multiplicity $\zeta(6)$).  For the box sums,

$$B_{\rm ch}(\Lambda)\sim a_\eta(r)\log\Lambda,\qquad
B_{\rm full}(\Lambda)\sim 2\bigl(a_\eta(r)+a_\eta^-(r)\bigr)\log\Lambda, \tag{2.8}$$

where $a_\eta(r)$ is the chamber coefficient above and $a_\eta^-(r)$ the analogous
wedge coefficient (primitive orbits with $Q<0$).  At $r=\varphi$ (unit of norm
$-1$) $a_\eta^-=a_\eta$ and $B_{\rm full}(\Lambda)\sim4a_\eta\log\Lambda$.

*Proof.*  By Result 3, splitting the sum over $\mathcal C$ into orbits and using
(2.4), the $k$-th point has weight $w_d+O(\varepsilon^{-2k}x^2m_d^{-4})$; the
summability of both the main weights and the error is proved in Result 5 below.
The count of indices $k\ge0$ with
$\eta_k=k\log\varepsilon+\theta_d+\delta_k<T$ is
$\frac{T-\theta_d}{\log\varepsilon}+O(1)$ uniformly in $d$ (Result 5 gives the
explicit form).  Summing gives (2.6).  For the box condition, (2.3) gives
$p_k=\frac{r}{r-r'}\varepsilon^kv_0+O(\varepsilon^{-k})$, so
$p_k\le\Lambda$ is $k\le\frac{\log\Lambda}{\log\varepsilon}+C_d+o(1)$, and
each orbit meets the box in $\frac{\log\Lambda}{\log\varepsilon}+O(1)$ points;
summing $w_d$ gives the first asymptotic in (2.8).  The second is the same count
on the four sectors (two chambers, two halves of the wedge $|n_4|<r|n_0|$,
where $Q<0$ and the weights are $|Q|^{-3}=|q_{\rm mod}|^{-3}$). ∎

Numerical verification of (2.6)–(2.8) at $\varphi$ by exact orbit enumeration is
in `k1_normalisation.py` §4: the $q\ge1$ one-chamber slope over three periods
$\log\Lambda\mapsto\log\Lambda+6\log\varphi$ is
$0.352241093,0.352239693,0.352239403,0.352239402$ for
$\Lambda=10^2,10^3,10^4,10^5$, converging to $a_\eta/2=0.3522394022\ldots$.

**Corollary (staircase jumps).**  Lowering $k$ across a rational
$k=p/q>r$ admits the ray $(n_0,n_4)=(\pm mq,mp)$, $m\ge1$, contributing

$$\Delta S=2\sum_{m\ge1}\bigl(m^2(p^2-r^2q^2)\bigr)^{-3}
=\frac{2\zeta(6)}{(p^2-r^2q^2)^3}. \tag{2.9}$$

Verified numerically at $r=\varphi$ in `k1_normalisation.py` §5 for
$p/q=2/1,3/1,5/2,5/3,13/8,34/21$ (agreement to $10^{-50}$).

---

## 3. The orbit renormalisation theorem and rigorous $O(1)$ bounds

Throughout this section $T_0=r+r'\ge0$ as in §1.

**Theorem 5 (amplitude at a quadratic irrational).**  Let
$r>1$ be a real quadratic irrational with $r+r',rr'\in\mathbb Z$ and $T_0\ge0$,
$\varepsilon=d+cr>1$ the fundamental totally positive unit,
$\mathcal D=\{q\ge1,p/q\ge u/v\}$ with $u=d+cT_0$, $v=c$ as in (1.2), and
$\eta_0(d)=\frac12\log\frac{p_0+rq_0}{p_0-rq_0}$ for $d=(p_0,q_0)\in\mathcal D$.
Put

$$\theta_d=\frac12\log\Bigl(\frac{2r}{r-r'}\frac{p_0-r'q_0}{p_0-rq_0}\Bigr),\qquad
\Theta:=\sup_{d\in\mathcal D}\theta_d<\infty, \tag{3.1}$$

$$W=\sum_{d\in\mathcal D}w_d,\quad
c_r=\frac{1}{\log\varepsilon}\sum_{d\in\mathcal D}w_d\theta_d,\quad
E_{\rm drift}=\sum_{d\in\mathcal D}\sum_{k\ge0}
\Bigl(q_{\rm mod}(M^kd)^{-3}-w_d\Bigr)<\infty, \tag{3.2}$$

(the drift series has nonnegative terms), and
$E_{\rm extra}=\frac{1}{\log\varepsilon}\sum_d w_d|\delta_1(d)|$.  Then for all
$T\ge\Theta$,

$$\boxed{\ \Phi^{\rm one}_r(T)-\frac{W}{\log\varepsilon}T
=-c_r+F_r(T)+D_r(T)\ } \tag{3.3}$$

where

$$0\le F_r(T)=\sum_{d\in\mathcal D}w_d\,\psi_d(T)\le W+E_{\rm extra},
\qquad 0\le D_r(T)\le E_{\rm drift}, \tag{3.4}$$

with $\psi_d(T)=N_d(T)-(T-\theta_d)/\log\varepsilon\in[0,1+|\delta_1|/\log\varepsilon]$
and $N_d(T)=\#\{k\ge0:\eta_k(d)<T\}$.  Consequently

$$\lim_{T\to\infty}\frac{\Phi^{\rm one}_r(T)}{T}=\frac{W}{\log\varepsilon},
\qquad
a_\eta(r)=\frac{2W}{\log\varepsilon}, \tag{3.5}$$

and for all $T\ge\Theta$

$$-c_r\le \Phi^{\rm one}_r(T)-\frac{W}{\log\varepsilon}T
\le -c_r+W+E_{\rm drift}+E_{\rm extra}. \tag{3.6}$$

For $0\le T\le\Theta$ one has
$-\Theta W/\log\varepsilon\le\Phi^{\rm one}_r(T)-\frac{W}{\log\varepsilon}T
\le\Phi^{\rm one}_r(\Theta)$.

*Proof.*  The identities (2.2)–(2.5) are Result 2.  First check summability:
for $d=(p_0,q_0)\in\mathcal D$ one has $q_0\le vp_0/u$ and
$x=p_0-rq_0\ge (u/v-r)q_0=:c_0q_0$ with $c_0>0$; also
$m_d=xv_0\ge x^2$.  For fixed $q_0$,
$\sum_{p_0\ge(u/v)q_0}m_d^{-3}\le\sum_{p_0\ge c_0q_0}(p_0-rq_0)^{-6}
\le Cq_0^{-5}$, so $\sum_d w_d<\infty$.  The same bounds with
$x^{-6}$ give $\sum_d x^{-6}<\infty$.  Since $\theta_d$ is bounded (the ratio
$p_0/q_0\in[u/v,\infty)$ maps $z=(p_0+rq_0)/(p_0-rq_0)$ into $(1,z_{\max}]$ and
$z+(r+r')/(r-r')=e^{2\theta_d}$), $\sum_dw_d\theta_d$ converges absolutely.
For the drift, by (2.4) and $0\le\beta_d<1$,

$$0\le q_{\rm mod}(M^kd)^{-3}-w_d
\le 3(q_\infty-q_k)q_k^{-4}
\le 3\frac{r+r'}{r-r'}\varepsilon^{-2k}x^2m_d^{-4}
\le C\varepsilon^{-2k}x^{-6}, \tag{3.7}$$

which is summable over $k$ and $d$; hence $E_{\rm drift}<\infty$.

Now fix $T\ge\Theta$ and $d\in\mathcal D$, and write
$X_d=(T-\theta_d)/\log\varepsilon\ge0$, $M_d=\lfloor X_d\rfloor$.  Since
$\delta_k\le0$, all $k=0,\dots,M_d$ satisfy
$\eta_k\le k\log\varepsilon+\theta_d\le M_d\log\varepsilon+\theta_d\le T$
(with strict inequality at $k=M_d$ when $X_d$ is an integer, because
$\delta_{M_d}<0$).  Since $\delta_k\ge -|\delta_1|$ for $k\ge1$ and
$|\delta_1|<\log\varepsilon$ (indeed $\beta_d\le(r+r')/(2r)<1$ and
$\varepsilon^{-2}\le\varphi^{-4}<0.146$), any $k\ge M_d+2$ has
$\eta_k\ge(M_d+2)\log\varepsilon+\theta_d-|\delta_1|>T$.  Hence
$N_d(T)=M_d+1+\epsilon_d$ with $\epsilon_d\in\{0,1\}$.  Put
$\psi_d=N_d-X_d=M_d+1-X_d+\epsilon_d=1-\{X_d\}+\epsilon_d$.  If
$\epsilon_d=1$ then
$\log\varepsilon-|\delta_{M_d+1}|<T-\theta_d-M_d\log\varepsilon
=\rho_d\in[0,\log\varepsilon)$, so
$1-\{X_d\}=1-\rho_d/\log\varepsilon<|\delta_{M_d+1}|/\log\varepsilon
\le|\delta_1|/\log\varepsilon$; if $\epsilon_d=0$ then
$\psi_d=1-\{X_d\}\le1$.  Thus $0\le\psi_d\le1+|\delta_1|/\log\varepsilon$,
which gives (3.4) after summing against $w_d$.

Finally, using (2.4),

$$\Phi^{\rm one}_r(T)
=\sum_d\sum_{k=0}^{N_d-1}\bigl(w_d+O(\varepsilon^{-2k}x^2m_d^{-4})\bigr)
=\sum_d w_dN_d(T)+D_r(T),$$

with $0\le D_r(T)\le E_{\rm drift}$ (truncating the drift sum at $N_d(T)$).
Inserting $N_d=X_d+\psi_d=(T-\theta_d)/\log\varepsilon+\psi_d$ gives (3.3).  The
bounds (3.5) follow by letting $T\to\infty$ and using the fact that
$F_r/\log\varepsilon=O(1)$.  For $0\le T\le\Theta$, monotonicity of
$\Phi^{\rm one}_r$ and of $T\mapsto TW/\log\varepsilon$ gives the last claim. ∎

**Remark (normalisation convention).**  Equation (3.5) says
$a_\eta(r)=2W/\log\varepsilon$ for the chamber sum $\Phi^{\rm ch}$ (both signs of
$n_0$ and the axis included).  In the primitive-orbit convention of
`results/rapidity.tex` this is
$a_\eta(r)=\frac{2\zeta(6)}{\log\varepsilon}
\bigl(\frac{r-r'}{2r}\bigr)^3P^+_r(3)$, with
$P^+_r(3)=\sum_{\mathcal O\ {\rm prim}}m_{\mathcal O}^{-3}$ and
$W=\zeta(6)((r-r')/(2r))^3P^+_r(3)$.  This also fixes the "factor 2" convention
flagged in `results/tex/audit.tex`: the one-sign sum $\Phi^{\rm one}$ has slope
$a_\eta/2$, the both-sign chamber sum has slope $a_\eta$.

**Theorem 6 (Mellin/Abel form; the amplitude is a residue at $s=0$).**  For
$\operatorname{Re}s>0$ define

$$Z_r(s)=\sum_{d\in\mathcal D}\sum_{k\ge0}q_{\rm mod}(M^kd)^{-3}e^{-s\eta_k(d)}. \tag{3.8}$$

Then $Z_r(s)$ converges absolutely for $\operatorname{Re}s>0$,
$\int_0^\infty\Phi^{\rm one}_r(T)e^{-sT}\,dT=Z_r(s)/s$, and as $s\to0^+$

$$\boxed{\ s\,Z_r(s)\longrightarrow \frac{W}{\log\varepsilon}=\frac{a_\eta(r)}{2}\ }. \tag{3.9}$$

Equivalently, $Z_r(s)$ has a simple pole at $s=0$ with residue $W/\log\varepsilon$.

*Proof.*  Absolute convergence follows from (2.4)–(2.5) and the convergence of
$\sum_dw_d(1+|\theta_d|)$.  The Mellin identity is the Stieltjes integral
$\int_0^\infty e^{-sT}d\Phi^{\rm one}_r(T)=Z_r(s)$ (monotone convergence over the
lattice points) followed by integration by parts.  For (3.9), use (2.5):

$$sZ_r(s)=\sum_d w_d\,s\sum_{k\ge0}e^{-s(k\log\varepsilon+\theta_d)}(1+o(1))
\longrightarrow\sum_d w_d\frac{e^{-s\theta_d}}{\log\varepsilon}
\longrightarrow\frac{W}{\log\varepsilon},$$

by dominated convergence; the $o(1)$ is uniform and summable by (3.7). ∎

For $r=\sqrt D$ the sum over $k$ is exactly geometric (Result 9 below), so
(3.9) is also visible orbit by orbit.

**Result 7 (explicit bound at $r=\varphi$; proof of the $0.42$ and $1.6$ constants).**
At $r=\varphi$ one has $\varepsilon=\varphi^2$, $\log\varepsilon=2\log\varphi$,
$u=2,v=1$, $\mathcal D=\{p\ge2q,\,q\ge1\}$.  With the constant
$P=2000$ truncation and the tail bounds of `k2_phi_certificate.py` §1:

$$\begin{aligned}
W&=\sum_{d\in\mathcal D}w_d=\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)
=0.3390035311938111574\ldots &&(\text{tail}\le1.12\times10^{-12}),\\
\sum_dw_d\theta_d&=0.3872995291548\ldots,&\qquad
c_\varphi&=\frac{\sum_dw_d\theta_d}{2\log\varphi}=0.40242104307\ldots,\\
E_{\rm drift}&\le0.066324279912\ldots &&(\text{actual }0.059458299797\ldots),\\
\Theta&=\theta_{(2,1)}=\tfrac12\log\bigl(4\varphi+3+1/\sqrt5\bigr)
=1.147243674820456\ldots,\\
E_{\rm extra}&\le0.0081249158\ldots &&\bigl(|\delta_1|\le0.0230664591\bigr).
\end{aligned} \tag{3.10}$$

Then (3.6) gives, for $T\ge\Theta$,
$-0.4024210431\le\Phi^{\rm one}_\varphi(T)-\frac{T}{2\log\varphi}\Sigma_*\le0.0110316838$;
for $0\le T\le\Theta$, the main term is at most
$\Theta\Sigma_*/(2\log\varphi)=0.404104426213\ldots$ and
$\Phi^{\rm one}_\varphi(\Theta)=0.39040225\ldots$ (remainder $\le2.2\times10^{-4}$).
Therefore

$$\boxed{\ \Bigl|\Phi^{\rm one}_\varphi(T)-\frac{\Sigma_*}{2\log\varphi}T\Bigr|
\le0.4041044263\ldots<0.42\qquad(T\ge0)\ } \tag{3.11}$$

and, since $S(k)=\zeta(6)+2\Phi^{\rm one}_\varphi(\operatorname{artanh}(\varphi/k))$,

$$\boxed{\ \Bigl|S(k)-\zeta(6)-a_\eta(\varphi)\operatorname{artanh}\frac{\varphi}{k}\Bigr|
\le0.8082088525\ldots<1.6\qquad(k>\varphi)\ }. \tag{3.12}$$

A scan of all jump points generated by the orbits with $p_0\le80$ and
$\eta\le12$ (`k2_phi_certificate.py` §4; tail weight $\le3.5\times10^{-6}$) gives
the observed global maximum
$|E_\varphi|=0.39103167\ldots$, attained at
$T=\eta(2,1)-=1.12417722\ldots$; for $T\ge\eta(2,1)$ the observed maximum is
$0.34799\ldots$.  Thus (3.11) is not sharp by more than $0.013$, and the
constants $0.42$ and $1.6$ of `kk-phi-lean.md` are proved (with room).

---

## 4. The golden-ratio amplitude

### 4.1 Arithmetic: the orbit sum is $\zeta(3)L(3,\chi_5)$

**Result 8.**  For $r=\varphi$, $\mathcal D=\{p\ge2q,\ q\ge1\}$ and
$Q(p,q)=p^2-pq-q^2$.

$$\boxed{\ \sum_{d\in\mathcal D}Q(d)^{-3}=\zeta(3)L(3,\chi_5)=1.0275480117416704481\ldots\ } \tag{4.1}$$

Consequently $W_\varphi=A\,\zeta(3)L(3,\chi_5)=\Sigma_*$ and
$a_\eta(\varphi)=2W_\varphi/\log(\varphi^2)=W_\varphi/\log\varphi
=\frac{5\sqrt5}{8\varphi^3\log\varphi}\zeta(3)L(3,\chi_5)=0.7044788044263496476\ldots$.

*Proof.*  The map $(p,q)\mapsto\alpha=p-\varphi q$ is a bijection
$\mathbb Z^2\to\mathcal O_K=\mathbb Z[\varphi]$, $K=\mathbb Q(\sqrt5)$, with
$N_{K/\mathbb Q}(\alpha)=\alpha\alpha'=(p-\varphi q)(p-\psi q)=p^2-pq-q^2=Q(p,q)$
(writing $\psi=-\varphi^{-1}$).  On $\mathcal D$ one has $p\ge2q>0$, hence
$\alpha=p-\varphi q>0$ and $\alpha'=p-\psi q=p+\varphi^{-1}q>0$: $\alpha$ is
totally positive.  The unit group of $\mathcal O_K$ is
$\{\pm\varphi^n:n\in\mathbb Z\}$, because $\varphi$ has norm $-1$ and generates
the units; the totally positive units are $\langle\varphi^2\rangle$.  The matrix
$M=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ is multiplication by $\varphi^{-2}$ on
$\alpha$: $M(p,q)$ corresponds to
$(2p+q)-\varphi(p+q)=\varphi^{-2}(p-\varphi q)$.  By Result 3,
$\mathcal D$ is a fundamental domain for $\langle M\rangle=\langle\varphi^2\rangle$
on the totally positive cone.  Every nonzero integral ideal of $\mathcal O_K$ is
principal: the Minkowski bound for $K=\mathbb Q(\sqrt5)$ is
$\frac{2!}{2^2}\sqrt5=\frac{\sqrt5}{2}<2$, so every ideal class contains an ideal
of norm $1$.  Every nonzero ideal has a totally positive generator (multiply a
generator by $\pm\varphi^n$; the sign of the norm is flipped by $\varphi$), unique
up to $\langle\varphi^2\rangle$.  Hence $\mathcal D$ parametrises the nonzero
ideals of $\mathcal O_K$ once each, and

$$\sum_{d\in\mathcal D}Q(d)^{-3}=\sum_{I\ne0}N(I)^{-3}=\zeta_K(3).$$

Finally $\zeta_K(s)=\zeta(s)L(s,\chi_5)$ (Euler factors: the prime $5$ ramifies,
$\chi_5(p)=1$ splits, $-1$ is inert, by quadratic reciprocity since
$\mathbb Q(\sqrt5)$ has discriminant $5$). ∎

(Independent check: `k2_phi_certificate.py` §1 sums $w_d$ over the first
$10^6$ elements of $\mathcal D$ and finds
$\sum w_d=0.339003531193790$, differing from $A\zeta(3)L(3,\chi_5)$ by
$2.1\times10^{-14}$, with rigorous tail $\le1.12\times10^{-12}$.)

### 4.2 The exact orbit law and the Fibonacci stratum

**Result 9 (exact orbit law at $\varphi$).**  With $M=\begin{pmatrix}2&1\\1&1\end{pmatrix}$,
$d=(p_0,q_0)\in\mathcal D$, $x=p_0-\varphi q_0$, $N=p_0^2-p_0q_0-q_0^2$,
and $(p_k,q_k)=M^k d$:

$$\boxed{\ p_k-\varphi q_k=\varphi^{-2k}x,\qquad
q_{\rm mod}(p_k,q_k)=\frac{2\varphi}{\sqrt5}N-\frac{\varphi^{-4k}}{\sqrt5}x^2\ } \tag{4.2}$$

$$\eta_k=2k\log\varphi+\theta_d+\delta_k(d),\qquad
\theta_d=\frac12\log\Bigl(\frac{2\varphi}{\sqrt5}\frac{p_0-\psi q_0}{x}\Bigr),\qquad
\delta_k(d)=\frac12\log\Bigl(1-\frac{x}{2\varphi(p_0-\psi q_0)}\varphi^{-4k}\Bigr). \tag{4.3}
$$

*Proof.*  This is Result 2 with $r=\varphi$, $r'=\psi=-\varphi^{-1}$,
$\varepsilon=\varphi^2$, $r-r'=\sqrt5$, $r+r'=1$. ∎

The Fibonacci ray $d=(2,1)$ gives $x=2-\varphi=\varphi^{-2}$,
$N=1$, $p_k=F_{2k+3}$, $q_k=F_{2k+2}$, and (4.2) becomes the Lean-checked identity
$q_{2m}=F_{2m+1}^2-\varphi^2F_{2m}^2=\frac{2\varphi}{\sqrt5}-\frac{\varphi^{-4m}}{\sqrt5}$
(`results/lean/phi_rapidity.lean`, `qFib_closed`); the rapidity spacing is
$\eta_{m+1}-\eta_m\to2\log\varphi$ (`eta_spacing`).  Numerically
(`k2_phi_certificate.py` §5):

| $m$ | $q_{2m}$ | $|q_{2m}-2\varphi/\sqrt5|$ | $\varphi^{-4m}/\sqrt5$ | $\eta_m-\eta_{m-1}$ |
|---|---|---|---|---|
| 4 | $1.44701096129637194$ | $2.026342\times10^{-4}$ | $2.026342\times10^{-4}$ | $0.970089$ |
| 8 | $1.44721350368561939$ | $9.181434\times10^{-8}$ | $9.181434\times10^{-8}$ | $0.962441146$ |
| 16 | $1.44721359549993909$ | $1.884977\times10^{-14}$ | $1.884977\times10^{-14}$ | $0.962423650123$ |
| 20 | $1.44721359549995793$ | $8.540903\times10^{-18}$ | $8.540903\times10^{-18}$ | $0.962423650119$ |

with $2\log\varphi=0.962423650119206895$.  The primitive orbit $d=(2,1)$
alone contributes $A/\log\varphi=0.685592105065995$ to $a_\eta$; including all
its ray multiples $m(2,1)$ multiplies by $\zeta(6)$, giving
$\zeta(6)A/\log\varphi=0.697482371440204$, i.e. a fraction
$\zeta(6)/\mathcal Z=0.990068639479$ of $a_\eta$; the remaining $0.006996432986$
($0.993\%$) is the rest of the fundamental domain.  This reproduces and sharpens
the statement in `kk-phi-lean.md`.

---

## 5. The staircase at $\varphi$ and its envelope

**Result 10 (staircase and envelope).**  For $k>\varphi$,

$$S(k)=\sum_{n_4>k|n_0|}q(n_0,n_4)^{-3}=\zeta(6)+a_\eta(\varphi)\operatorname{artanh}\frac{\varphi}{k}+E_S(k),
\qquad |E_S(k)|\le0.808209. \tag{5.1}$$

$S$ is a monotone staircase in $k$ with upward jumps at every rational
$p/q>\varphi$ of size $2\zeta(6)/(p^2-\varphi^2q^2)^3$ (eq. (2.9)), dense in
$k$; as $k\downarrow\varphi$ it diverges like
$\frac{a_\eta}{2}\log\frac1{k-\varphi}+O(1)$, and as $k\to\infty$ it tends to
$\zeta(6)$ (the axis $n_0=0$).

*Proof.*  $S(k)=\zeta(6)+2\Phi^{\rm one}_\varphi(\operatorname{artanh}(\varphi/k))$
because $n_4>k|n_0|$ with $n_0\ne0$ is equivalent to
$\eta(n_0,n_4)<\operatorname{artanh}(\varphi/k)$ in both signs of $n_0$.  Insert
(3.11) and use the jump formula (2.9).  For $k-\varphi\to0$,
$\operatorname{artanh}(\varphi/k)
=\frac12\log\frac{k+\varphi}{k-\varphi}
=\frac12\log\frac{2\varphi}{k-\varphi}+O(k-\varphi)$. ∎

Numerical certificate (`k2_phi_certificate.py` §3 and §3b; the reduction used
is the exact one-term-per-denominator lemma: for fixed $q$ the points are
$p=\lceil q\varphi\rceil+j$, and the $j\ge1$ tail is
$\le2\zeta(3)^2(2\varphi)^{-3}=0.0853$; here $J=12$ terms are kept, remainder
$\le10^{-5}$):

| $T$ | $\Phi^{\rm one}_\varphi(T)$ | $\frac{\Sigma_*}{2\log\varphi}T$ | $E_\varphi(T)$ |
|---|---|---|---|
| 0.5 | 0.000567675 | 0.176119701 | $-0.175552$ |
| 1.0 | 0.004945936 | 0.352239402 | $-0.347293$ |
| 1.1242 | 0.390403222 | 0.395987536 | $-0.005584$ |
| 2.0 | 0.393952169 | 0.704478804 | $-0.310527$ |
| 4.0 | 1.079668795 | 1.408957609 | $-0.329289$ |
| 6.0 | 2.093477850 | 2.113436413 | $-0.019959$ |

| $k$ | $T=\operatorname{artanh}(\varphi/k)$ | $S(k)$ | $\zeta(6)+a_\eta T$ | diff |
|---|---|---|---|---|
| 2.00 | 1.12417722 | 1.027236566 | 1.809302083 | $-0.782066$ |
| 3.00 | 0.60323097 | 1.026347868 | 1.442306494 | $-0.415959$ |
| 4.00 | 0.42902779 | 1.018475697 | 1.319584045 | $-0.301108$ |
| 10.00 | 0.16323803 | 1.017347852 | 1.132340791 | $-0.114993$ |
| 100.00 | 0.01618175 | 1.017343062 | 1.028742763 | $-0.011400$ |

(The first row of the second table is at $k=2$, just below the first Fibonacci
jump at $k=\varphi/\tanh\eta(2,1)=2$; the strict inequality excludes the point
$(2,1)$ there.)

---

## 6. Other quadratic irrationals

### 6.1 $r=\sqrt D$: exact identity and sawtooth

**Result 11 (exact identity at $r=\sqrt D$).**  Let $D>1$ be squarefree,
$\varepsilon=u+v\sqrt D>1$ the least solution of $u^2-Dv^2=1$,
$\Delta=\log\varepsilon$, and $M=\begin{pmatrix}u&Dv\\v&u\end{pmatrix}$.
Then $Q=q_{\rm mod}=p^2-Dq^2$ is preserved by $M$ and
$\eta_k=\eta_0(d)+k\Delta$ exactly.  With
$\mathcal D=\{q\ge1,\ p/q\ge u/v\}$ and
$S_D:=\sum_{d\in\mathcal D}Q(d)^{-3}$,

$$\boxed{\ \Phi^{\rm one}_{\sqrt D}(T)=\sum_{d\in\mathcal D}\frac{1}{Q(d)^3}
\max\Bigl(0,\Bigl\lceil\frac{T-\eta_0(d)}{\Delta}\Bigr\rceil\Bigr)\ } \tag{6.1}$$

and for $T\ge\Delta$ (off the jump set)

$$\Phi^{\rm one}_{\sqrt D}(T)=\frac{S_D}{\Delta}T-c_D+\sum_{d\in\mathcal D}\frac{1}{Q(d)^3}
\Bigl(1-\Bigl\{\frac{T-\eta_0(d)}{\Delta}\Bigr\}\Bigr), \tag{6.2}$$

$$a_\eta(\sqrt D)=\frac{2S_D}{\Delta},\qquad
c_D=\frac{1}{\Delta}\sum_d\frac{\eta_0(d)}{Q(d)^3}. \tag{6.3}$$

Let $\Psi_D(\tau)=\sum_d Q(d)^{-3}\{\tau-\theta_d\}$, $\theta_d=\eta_0(d)/\Delta$.
Then $\operatorname{osc}\Psi_D=\operatorname{osc}E$ and

$$\boxed{\ \zeta(6)=\sum_{m\ge1}m^{-6}\le\operatorname{osc}\Psi_D\le S_D\ } \tag{6.4}$$

where the lower bound comes from the unit orbit $(u,v)$ and all its multiples
$m(u,v)$ (each has $Q=m^2$ and $\theta_d=1$).

*Proof.*  $Q(p_k,q_k)=Q(d)$ and $\eta_k=\eta_0(d)+k\Delta$ by Result 2 with
$r'=-r$ (then $q_{\rm mod}=Q$, and $\varepsilon^{k}(p_0+rq_0)/(p_0-rq_0)$ gives
the exact shift).  The count of $k\ge0$ with $\eta_0+k\Delta<T$ is
$\max(0,\lceil(T-\eta_0)/\Delta\rceil)$, giving (6.1).  For $T\ge\Delta$ every
$d\in\mathcal D$ has $\eta_0(d)\le\Delta$ (indeed $\eta_0\le
\operatorname{artanh}(\sqrt D\,v/u)=\log\varepsilon$), so the ceiling is
$\frac{T-\eta_0}{\Delta}+1-\{\cdot\}$ (off integers), giving (6.2).  A sawtooth
with slope $S_D$ and downward jumps of size $Q(d)^{-3}$ has
$\max_d Q(d)^{-3}\le\operatorname{osc}\le S_D$: the upper bound because
$\Psi(\tau_2)-\Psi(\tau_1)=S_D(\tau_2-\tau_1)-\sum_{\rm jumps}w\le S_D$ (and
similarly backwards); the lower bound because the unit orbit gives a jump
$\sum_{m\ge1}m^{-6}=\zeta(6)$. ∎

**Remark.**  In `results/rapidity.tex` the sum is over primitive orbits and
multiplied by $2\zeta(6)$; dividing (6.4) by $\zeta(6)$ gives
$1\le\operatorname{osc}\Psi_D^{\rm prim}\le S_D/\zeta(6)$, which is the
inequality proved there and recorded as a gap in `results/tex/audit.tex` (item 4:
equality asserted from a scan).  Our computation (`k3_quadratic.py` §4) tests
$D=2,3,5,6,7,10,11$ with reduced pairs $p\le700$ and finds
$\operatorname{osc}\Psi_D=\zeta(6)$ to the displayed accuracy

| $D$ | $\zeta(6)$ | $\operatorname{osc}\Psi_D$ | $S_D$ |
|---|---|---|---|
| 2 | 1.017343062 | 1.017343062 | 1.152027841 |
| 3 | 1.017343062 | 1.017343062 | 1.023327953 |
| 5 | 1.017343062 | 1.017343062 | 1.059658887 |
| 6 | 1.017343062 | 1.017343062 | 1.057663098 |
| 7 | 1.017343062 | 1.017343062 | 1.148099136 |
| 10 | 1.017343062 | 1.017343059 | 1.031520993 |
| 11 | 1.017343062 | 1.017343062 | 1.034733504 |

The equality $\operatorname{osc}\Psi_D=\zeta(6)$ is therefore a numerical
observation here (and in earlier notes), not a proof; it is labelled below.

### 6.2 Certified amplitudes for $r=\sqrt D$

**Result 12 (certified table).**  Using (6.3), the orbit sum over
$\mathcal D=\{q\ge1,p\ge\lceil(u/v)q\rceil\}$ truncated at $Q\le10^6$ and the
rigorous tail bound

$$\sum_{\substack{d\in\mathcal D\\Q(d)>X}}Q(d)^{-3}
\le\frac{(4/3)(1+\log(v\sqrt{2X}))+(2/9)\log2}{\sqrt D\,X^2}
+\frac{\sqrt2\,v}{1-2^{-5/2}}X^{-5/2} \tag{6.5}$$

(proof: $q\le v\sqrt Y$ and for each $q$ at most
$Y/(2\sqrt Dq)+1$ pairs with $Q\le Y$; sum dyadically over
$Q\in(2^jX,2^{j+1}X]$), `k3_quadratic.py` §1 gives:

| $D$ | $(u,v)$ | $S_D$ | tail | $a_\eta(\sqrt D)=2S_D/\log\varepsilon$ |
|---|---|---|---|---|
| 2 | (3,2) | 1.15202784126049 | $8.5\times10^{-12}$ | 1.307082329476 |
| 3 | (2,1) | 1.02332795268314 | $6.4\times10^{-12}$ | 1.554078463818 |
| 5 | (9,4) | 1.05965888710827 | $5.8\times10^{-12}$ | 0.734021091423 |
| 6 | (5,2) | 1.05766309815893 | $4.9\times10^{-12}$ | 0.922743401430 |
| 7 | (8,3) | 1.14809913594308 | $4.8\times10^{-12}$ | 0.829353833023 |
| 10 | (19,6) | 1.03152099252818 | $4.3\times10^{-12}$ | 0.567253980611 |
| 11 | (10,3) | 1.03473350439902 | $3.8\times10^{-12}$ | 0.691384208655 |
| 13 | (649,180) | 1.13116415191755 | $5.3\times10^{-12}$ | 0.315589492420 |
| 14 | (15,4) | 1.14649785625420 | $3.5\times10^{-12}$ | 0.674393760046 |
| 15 | (4,1) | 1.01867805775839 | $2.9\times10^{-12}$ | 0.987360431887 |
| 17 | (33,8) | 1.02341449672001 | $3.4\times10^{-12}$ | 0.488570375949 |
| 19 | (170,39) | 1.04667318681369 | $3.7\times10^{-12}$ | 0.359130041290 |
| 21 | (55,12) | 1.05306282389014 | $3.2\times10^{-12}$ | 0.448073924232 |
| 22 | (197,42) | 1.09741457325180 | $3.5\times10^{-12}$ | 0.367252784451 |
| 23 | (24,5) | 1.14572508175510 | $2.8\times10^{-12}$ | 0.591988704290 |
| 26 | (51,10) | 1.02043527522945 | $2.8\times10^{-12}$ | 0.441281074188 |

Every entry agrees with the corresponding entry of the 30-entry table of
`results/rapidity.tex` to at least $10^{-11}$ (script §1 prints the
differences; all $<5\times10^{-12}$).

**Result 13 (exact $L$-value closed forms).**  Among these, writing
$\chi_{\Delta}$ for the primitive quadratic character of discriminant $\Delta$
and $\beta(3)=L(3,\chi_{-4})=\pi^3/32$:

$$\begin{aligned}
S_2&=\zeta(3)L(3,\chi_8),\\
S_3&=\tfrac12\bigl[\zeta(3)L(3,\chi_{12})+\beta(3)L(3,\chi_{-3})\bigr],\\
S_5&=\tfrac{33}{32}\,\zeta(3)L(3,\chi_5),\\
S_7&=\tfrac12\bigl[\zeta(3)L(3,\chi_{28})+\beta(3)L(3,\chi_{-7})\bigr],\\
S_{11}&=\tfrac12\bigl[\zeta(3)L(3,\chi_{44})+\beta(3)L(3,\chi_{-11})\bigr],\\
S_{19}&=\tfrac12\bigl[\zeta(3)L(3,\chi_{76})+\beta(3)L(3,\chi_{-19})\bigr],\\
S_{23}&=\tfrac12\bigl[\zeta(3)L(3,\chi_{92})+\beta(3)L(3,\chi_{-23})\bigr].
\end{aligned} \tag{6.6}$$

The $D=2$ formula is proved by the same argument as Result 8 (with
$\chi_8$ in place of $\chi_5$: $\mathbb Q(\sqrt2)$ has discriminant $8$,
class number $1$, and a norm $-1$ unit $1+\sqrt2$, so $\mathcal D$
parametrises all nonzero ideals).  The $D\equiv3\bmod4$
formulas are the genus-character decomposition
$S_D=\frac12[\zeta_K(3)+\beta(3)L(3,\chi_{-D})]$ valid when
$\mathcal O_D=\mathbb Z[\sqrt D]$ is the maximal order of class number $1$ and
has no norm $-1$ unit; the identity is verified numerically to
$\le3.4\times10^{-13}$ in `k3_quadratic.py` §2 but the genus theory is quoted,
not reproved here.  The $D=5$ identity
$S_5=\frac{33}{32}\zeta(3)L(3,\chi_5)$ is verified to $3.2\times10^{-13}$; it
reflects the conductor-$2$ order $\mathbb Z[\sqrt5]$ (the primitive-generator
defect $37/33$ of `results/rapidity.tex` together with the $37/32$ local factor
of $\zeta_{\mathcal O_5}(3)$) and is labelled numerical in this report.

Thus, for example,
$$a_\eta(\sqrt2)=\frac{2\zeta(3)L(3,\chi_8)}{\log(3+2\sqrt2)}=1.307082329476\ldots,$$
$$a_\eta(\sqrt3)=\frac{\zeta(3)L(3,\chi_{12})+\beta(3)L(3,\chi_{-3})}{\log(2+\sqrt3)}
=1.554078463818\ldots,$$
$$a_\eta(\sqrt5)=\frac{33}{16}\frac{\zeta(3)L(3,\chi_5)}{\log(2+\sqrt5)}
=0.734021091423\ldots.$$

### 6.3 Non-square-root quadratic irrationals and the shift identity

**Result 14 (shift identity).**  Let $k\in\mathbb Z$ with $r+k>1$.  Then

$$\boxed{\ a_\eta(r+k)=\Bigl(\frac{r}{r+k}\Bigr)^3a_\eta(r)\ } \tag{6.7}$$

whenever either side exists (in particular at every quadratic irrational $r$).

*Proof.*  Put $T_0=r+r'$, $N_0=rr'$, and
$Q_r(p,q)=p^2-T_0pq+N_0q^2$.  With $A(p,q)=(p-kq,q)$ one has
$Q_{r+k}(p,q)=Q_r(A(p,q))$:
$p^2-(T_0+2k)pq+(N_0+kT_0+k^2)q^2=(p-kq)^2-T_0(p-kq)q+N_0q^2$.  The map
$A$ is a bijection $\mathbb Z^2\to\mathbb Z^2$ mapping the chamber
$p>(r+k)q$ onto $p-kq>rq$ and preserving $Q$-values and primitivity.  The
quadratic order $\mathbb Z[r+k]=\mathbb Z[r]$ and its unit $\varepsilon$ are
the same, so the orbit sum $\sum_{\mathcal D}Q^{-3}$ is unchanged.  By (3.5) applied at $r$ and $r+k$,

$$a_\eta(r+k)=\frac{2W}{\log\varepsilon}\Bigl(\frac{r-r'}{2(r+k)}\Bigr)^3
=\Bigl(\frac{r}{r+k}\Bigr)^3\frac{2W}{\log\varepsilon}
\Bigl(\frac{r-r'}{2r}\Bigr)^3=\Bigl(\frac{r}{r+k}\Bigr)^3a_\eta(r).\quad∎$$

**Result 15 (three non-square-root examples).**  Using the general orbit sum
(3.2) with $Q(p,q)=p^2-T_0pq+N_0q^2$ and $\mathcal D=\{p\ge(u/v)q\}$
(`k3_quadratic.py` §3):

| $r$ | $(T_0,N_0)$ | $(d,c)$ | $u/v$ | $S=\sum_{\mathcal D}Q^{-3}$ | tail | $a_\eta(r)$ |
|---|---|---|---|---|---|---|
| $\varphi^2$ | (3,1) | (0,1) | 3 | 1.02754801174166 | $9.7\times10^{-14}$ | 0.166304886552397 |
| $1+\sqrt2$ | (2,-1) | (1,2) | 5/2 | 1.15202784126075 | $2.5\times10^{-12}$ | 0.262736784755659 |
| $(3+\sqrt{13})/2$ | (3,-1) | (1,3) | 10/3 | 1.09688645034421 | $1.2\times10^{-10}$ | 0.149302696762376 |

The three orbit sums equal respectively $\zeta(3)L(3,\chi_5)$ (the order is
$\mathbb Z[\varphi]$, class number $1$), $\zeta(3)L(3,\chi_8)$ (the order is
$\mathbb Z[\sqrt2]$, class number $1$), and $\zeta(3)L(3,\chi_{13})$ (the order
is $\mathcal O_{\mathbb Q(\sqrt{13})}$, class number $1$), matching (4.1) and
(6.6) to the tails shown.  The first row is exactly the shift identity (6.7):
$a_\eta(\varphi^2)=a_\eta(\varphi)/(\varphi^3)=0.704478804426350/4.2360679
=0.166304886552398$.

---

## 7. What is proved, re-derived, numerical, or open

**Proved in this report (complete proofs).**

1. Result 1: exact model/norm identity (2.1).
2. Results 2–3: orbit law and fundamental-domain partition (2.2)–(2.5), (1.3).
3. Theorem 5: amplitude formula (3.5)–(3.6) at every real quadratic rational
   with $r+r',rr'\in\mathbb Z$, including the explicit decomposition
   (3.3)–(3.4) of the error.
4. Theorem 6: Mellin/Abel pole at $s=0$ with residue $a_\eta/2$.
5. Result 7: the explicit bounds $0.404104$ and $0.808209$ at $\varphi$,
   hence the asserted constants $0.42$ and $1.6$ of `kk-phi-lean.md`.
6. Result 8: the arithmetic identity $\sum_{\mathcal D}Q^{-3}=\zeta(3)L(3,\chi_5)$
   and the exact amplitude (0.4).
7. Result 9: exact orbit law at $\varphi$ and the Fibonacci identities
   (re-derived on paper; the Fibonacci identities themselves are machine-checked
   in `results/lean/phi_rapidity.lean`).
8. Result 10: staircase jumps and envelope (5.1).
9. Result 11: exact $\sqrt D$ identity (6.1)–(6.3) and the oscillation bounds
   (6.4).
10. Results 12, 14: certified orbit-sum enclosures (6.5) and the shift identity
    (6.7).

**Re-derivations / corrections of existing notes.**
The orbit renormalisation at $\varphi$ and $\sqrt D$, the values of
$a_\eta(\varphi),a_\eta(\sqrt2),a_\eta(\sqrt3),\ldots$ and the
$0.42/1.6$ constants are already stated in `results/kk-phi-lean.md`,
`results/kk-simul.md`, `results/rapidity.tex` and its audit
`results/tex/audit.tex`.  This report re-derives them independently, supplies
the missing proofs of the constants, fixes the $\Sigma_*$ typo, and puts the
normalisation statements in one compatible dictionary.  It also records that
the audit's "factor 2" for $\Phi$ is a convention: $\Phi^{\rm one}$ has slope
$a_\eta/2$, $\Phi^{\rm ch}$ has $a_\eta$.

**Numerical only (reproducible certificates).**

1. $\operatorname{osc}\Psi_D=\zeta(6)$ for $D=2,3,5,6,7,10,11$ (to
   $10^{-8}$–$10^{-6}$); only the two-sided bound
   $\zeta(6)\le\operatorname{osc}\le S_D$ is proved.
2. The $D=5$ identity $S_5=\frac{33}{32}\zeta(3)L(3,\chi_5)$ (agreement
   $3.2\times10^{-13}$).
3. The closed forms (6.6) at $D=3,7,11,19,23$ (agreement $\le3.4\times10^{-13}$;
   the genus theory behind them is standard but not reproved).
4. The table entries of Result 12 without closed forms; the enclosures rest on
   the rigorous tail bound (6.5) and the finite sums, so those are certified to
   the printed tails.  The bound (6.5) is proved analytically here; its
   constant is also checked against the actual increments
   $S_D(10^5)-S_D(X)$ at $X=10^2,10^3,10^4$ for $D=2,3,5,7$ in
   `k3_quadratic.py` §1 (`OK=True` throughout).
5. The observed maximum $0.39103167$ of $|E_\varphi|$ (compared with the proved
   $0.404104$).
6. The Mellin limit $sZ_r(s)\to a_\eta/2$ is only checked numerically at
   $s=0.01\ldots0.2$ (truncated $p\le120$); the theorem itself is proved.

**Open / conjecture.**

1. **Existence of $a_\eta(r)$ for non-quadratic badly approximable $r$.**  The
   orbit renormalisation is exact only for quadratic irrationals.  `rapidity.tex`
   reduces the general existence to the Abel limit
   $\lim_{s\to0^+}sZ_r(s)$ (Theorem 6 above in general form) and shows failure
   for almost every $r$; no digit criterion is known (see the section
   "When the amplitude exists" of `results/rapidity.tex`).
2. **Equality $\operatorname{osc}\Psi_D=\zeta(6)$** for every squarefree
   $D>1$: proved only as inequality; numerically true for the seven tested
   discriminants.  (Equivalently, the unit orbit's jump is the full
   oscillation; a proof would settle the audit's item 4.)
3. **Closed forms** beyond class number one / genus characters, and the order
   defect at nonmaximal orders (the $33/32$ at $D=5$ is an example).
4. Whether the number $5\sqrt5/(2\varphi^3\log\varphi)$ occurs as the exact
   coefficient of a natural *single-orbit* normalized sum: by the derivation
   above, it is $4A/\log\varphi$, i.e. the geometric coefficient obtained by
   keeping only the primitive unit orbit $d=(2,1)$ in each of the four sectors
   --- dropping both the ray multiplicity $\zeta(6)$ and the remaining orbit
   sum $\mathcal Z/\zeta(6)$ --- it is not the coefficient of the literal
   cone sum nor of the full lattice sum.

---

## Appendix A. Scripts and how to reproduce every number

All scripts are in `results/` and import `cone_core.py`.  Run
`bash results/run_all_kphi.sh`; it writes into `results/kphi_out/`:

| file | contents |
|---|---|
| `kphi_out/k1_normalisation.txt` | symbolic identity (sympy), orbit-law checks, normalisation dictionary and ratios, box-slope orbit check, jump formula |
| `kphi_out/k2_phi_certificate.txt` | $\varphi$ orbit sums with tails, rigorous constants $c_\varphi,E_{\rm drift},\Theta$, bounds $0.404104$/$0.808209$, finite $T$ table, $S(k)$ table, jump scan (observed $0.391032$), Fibonacci stratum, Mellin check |
| `kphi_out/k3_quadratic.txt` | certified $S_D,a_\eta(\sqrt D)$ for 16 $D$, closed-form $L$-values, non-square-root examples, sawtooth oscillation table |

Individual commands:

```bash
python3 k1_normalisation.py
python3 k2_phi_certificate.py
python3 k3_quadratic.py
```

Dependencies: Python 3 with `sympy`, `mpmath`, `numpy` (long double used for the
finite sums; tails are bounded analytically, not by rounding).

**Tolerances.**  The orbit sums in `k2` are computed over the first $10^6$
elements of $\mathcal D$ with the analytic tail
$\varphi^6/P^4=1.1\times10^{-12}$; the drift majorant tail is
$8\varphi^{12}/P^4\cdot3/(\sqrt5(1-\varphi^{-4}))=2.5\times10^{-10}$.  The
$\sqrt D$ sums in `k3` are computed over all pairs with $Q\le10^6$ with the
analytic tail (6.5) between $2.8\times10^{-12}$ and $8.5\times10^{-12}$; the
non-square-root sums use $P=5000$ and tails $\le1.2\times10^{-10}$.  The
finite-$T$ rapidity sums use the one-term-per-denominator lemma with $J=12$
and remainder $\le10^{-5}$.

## Appendix B. Key exact constants (all reproduced in the outputs)

$$\begin{aligned}
\varphi&=\tfrac{1+\sqrt5}{2},\quad \log\varphi=0.4812118250596034475\ldots,\\
\zeta(3)&=1.2020569031595942854\ldots,\quad
L(3,\chi_5)=0.8548247666485430102\ldots,\\
\mathcal Z=\zeta(3)L(3,\chi_5)&=1.0275480117416704481\ldots,\\
A=(2\varphi/\sqrt5)^{-3}=\frac{5\sqrt5}{8\varphi^3}&=0.3299150281252628795\ldots,\\
\Sigma_*=A\mathcal Z=0.3390035311938111574\ldots,\\
a_\eta(\varphi)=\Sigma_*/\log\varphi&=0.7044788044263496476\ldots,\\
4a_\eta(\varphi)&=2.8179152177053985902\ldots,\\
\frac{5\sqrt5}{2\varphi^3\log\varphi}=\frac{4A}{\log\varphi}&=2.7423684202639802249\ldots,\\
\frac{4a_\eta(\varphi)}{5\sqrt5/(2\varphi^3\log\varphi)}=\mathcal Z&=1.0275480117416704481\ldots,\\
\frac{5\sqrt5/(2\varphi^3\log\varphi)}{a_\eta(\varphi)}
=\frac4{\mathcal Z}&=3.8927621427830814585\ldots.
\end{aligned}$$

## Appendix C. References to the existing notes

* `results/kk-sum.md` — KK/Matsubara tower sum via Poisson and Bessel (background).
* `results/kk-primes.md` — prime-restricted momentum tower and winding-restricted $2P(D)$ (background).
* `results/kk-rh.md` — $P(s)$, natural boundary, RH equivalence (background).
* `results/kk-simul.md` — cone-restricted indefinite sums, rapidity, strict subcone; the $r=\sqrt2$ and $r=\varphi$ data and the rapidity-envelope normalisation question.
* `results/kk-phi-lean.md` — golden-ratio rapidity coefficient; the $\Sigma_*$ typo and the asserted constants $0.42,1.6$ corrected/proved here.
* `results/rapidity.tex`, `results/tex/audit.tex` — the long-form treatment and its audit; the primitive-orbit convention, the $30$-entry table, the sawtooth theorem, the $\sqrt D$ appendix, and the list of gaps which Results 7 and 11 address.
* `results/lean/phi_rapidity.lean` — machine-checked Fibonacci/golden-ratio identities quoted in Result 9.


## Appendix D. Lean status (19 December 2026)

* Theorem 5 (general real quadratic $r$) is proved in Lean in
  `results/lean/GeneralConeSum.lean` (`GeneralCone.Setup.Phi_decomp`,
  `tendsto_Phi_div`, `tendsto_aEta`; the $r=\varphi$ specialisation is
  `phiSetup_amplitude_eq`).
* The missing fibre identity (12.6) is now proved unconditionally in Lean:
  `FibreGlue.fibreIdentity_final` in `results/lean/kk_fibre_complete/Completion.lean`
  (with `fibreIdentity_int_final`, `squareDivSum_eq_fibreCount_final`).
* Hence Result 8 and the $r=\varphi$ amplitude theorem are unconditional in
  Lean: `FibreGlue.orbitZ_eq_zetaL_final`, `FibreGlue.amplitude_phi_Phi_final`,
  `FibreGlue.step4_closed_paper_final`, `FibreGlue.Ssum_asymptotic_final`,
  `FibreGlue.amplitude_summary_final`; build with
  `cd results/lean/kk_fibre_complete && bash build.sh`.
