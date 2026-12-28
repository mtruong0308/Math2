# Fractional gravitational-wave energy density under inverse-gamma fractional noise: exact cumulants, sharp almost-sure threshold and heavy-tail moment index

**Member:** `m4` (swarm `smy57rzgn`, direction `d4`)  
**Status:** one narrow, self-contained theorem package in an explicitly defined model. All statements below are proved here; `verify.py` performs deterministic symbolic/numerical checks and its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 0. Result in one paragraph

We keep the flat-space fractional TT mode model of Part VIII and of the archived reports `smy55p1ko/m7` (Gaussian fractional noise, $H\in[1/2,1)$) and replace the Gaussian circular mode source by an explicit **non-Gaussian inverse-gamma variance mixture** (a normal variance mixture / Student-$t$-type fractional noise): conditionally on independent positive variables $S_{\mathbf k,\lambda}$ with inverse-gamma law $(a,b)$, every spatial mode is the archived Gaussian fractional oscillator scaled by $\sqrt{S_{\mathbf k,\lambda}}$. On the $d$-torus we prove, for the spatially averaged energy density $\bar\rho(t)$:

1. **Exact mode law.** Each mode energy is $E_{\mathbf k,\lambda}=A_{\mathbf k}(t)S_{\mathbf k,\lambda}Q_{\mathbf k}(t)$, where $A_{\mathbf k}(t)=C_\beta(|\mathbf k|)\tau_H(|\mathbf k|,t)>0$ is the archived mean-energy weight and $Q_{\mathbf k}$ is an independent weighted $\chi^2_2$ variable with two explicit eigenvalues $\lambda_\pm(\mathbf k,t)$ of the $2\times2$ oscillator covariance matrix. For every $n>0$,
   $$\mathbb E[E_{\mathbf k,\lambda}^n]=n!\,\mathbb E[S^n]\,A_{\mathbf k}(t)^n(1+o(1))\qquad(|\mathbf k|\to\infty).$$
2. **Exact cumulants with explicit constants.** For every integer $n\ge1$, $\mathbb E[\bar\rho(t)^n]<\infty$ if and only if
   $$\mathbb E[S^n]<\infty\qquad\text{and}\qquad \beta+H>\frac{d+1}{2}.$$
   For inverse-gamma volatility this reads $n<a$ and $\beta+H>(d+1)/2$. We give the exact mean, variance and fourth cumulant as convergent lattice sums with explicit rational functions of $a$ and the covariance eigenvalues.
3. **Sharp almost-sure threshold.** The total energy $\bar\rho(t)$ is finite almost surely (and then the field belongs to $H^1(\mathbb T^d)$ almost surely) if and only if
   $$\begin{cases}
   \beta+H>\dfrac{d+a}{2a},&0<a<1,\\[2mm]
   \beta+H>\dfrac{d+1}{2},&a\ge 1,
   \end{cases}$$
   with the logarithmic criterion at $a=1$. In particular, for $0<a<1$ the mean energy is infinite while the realized energy can still be finite almost surely; for $a\ge1$ the threshold is the archived mean threshold.
4. **Sharp moment index.** When $\bar\rho(t)$ is realized, $a>1$ and $\beta+H>(d+1)/2$, the $p$-th moment is finite exactly for $1\le p<a$. For every finite sharp UV cutoff the tail has exact index $a$: $0<\liminf u^a\mathbb P(\bar\rho_\Lambda>u)\le\limsup u^a\mathbb P(\bar\rho_\Lambda>u)<\infty$.

All constants, thresholds and finite-cutoff formulas are given explicitly below. The model is only a narrow noise extension of the archived flat Fourier-mode model; scope limitations are collected in Section 8.

---

## 1. Scope and relation to archived work

Part VIII of `results/fractional_general_relativity_findings.tex` and the archived report `results/fractional_general_relativity_findings_iii/swarm_smy55p1ko_m7/report.md` establish, for the Gaussian fractional-noise model with $H\in[1/2,1)$ and spatial weight
$$C_\beta(k)=A^2(k^2+\mu^2)^{-\beta},\qquad A>0,\quad \mu>0,\quad \beta\in\mathbb R,\tag{1.1}$$
the sharp ultraviolet thresholds
$$\beta+H>\frac{d-1}{2}\quad\text{(strain)},\qquad \beta+H>\frac{d+1}{2}\quad\text{(mean energy density)},\tag{1.2}$$
the local covariance matrix, the exact local energy moments, and for the spatially averaged finite-volume energy the second-cumulant threshold
$$\beta+H>\frac{d+2}{4}.\tag{1.3}$$
The archived report `smy567602/m1` replaces the Gaussian law by an isotropic symmetric $\alpha$-stable Lévy law and obtains infinite Gaussian-type second moments, an almost-sure threshold $\beta>d/2$, and power tails of index $\alpha/2$. The archived report `smy567602/m8` treats the Gaussian $H<1/2$ distributional regime. The open point listed in the scopes of those reports is the analysis of *other noise laws* (not Gaussian and not $\alpha$-stable).

This report treats one such law, the inverse-gamma normal variance mixture, in the same flat torus Fourier-mode geometry. It does not re-prove archived Gaussian or stable results; it quotes only the archived definitions (1.1), the mode covariance integrals $p_{\dot h},p_h,p_{h\dot h}$ (rewritten explicitly in (2.5)--(2.7) below) and the archived high-frequency asymptotic (2.9). The new material is the volatility law, the exact quadratic-form moments, the non-Gaussian cumulants, the almost-sure three-series phase diagram, and the heavy-tail index.

---

## 2. The model

### 2.1 Torus, real Fourier basis and oscillator modes

Let $d\ge1$, $H\in[1/2,1)$, $\sigma>0$, $t>0$, and let $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ with normalized Lebesgue measure $(2\pi)^{-d}dx$. Let $K$ be a half-lattice containing exactly one vector from each pair $\{\mathbf k,-\mathbf k\}\subset\mathbb Z^d\setminus\{0\}$. Put
$$e_{\mathbf k,1}(x)=\sqrt2\cos(\mathbf k\cdot x),\qquad e_{\mathbf k,2}(x)=\sqrt2\sin(\mathbf k\cdot x),\qquad \mathbf k\in K.\tag{2.1}$$
These functions are orthonormal in $L^2(\mathbb T^d,(2\pi)^{-d}dx)$.

Let $N_{\rm pol}\ge1$ (in four dimensions $N_{\rm pol}=2$). For each polarization $\lambda=1,\dots,N_{\rm pol}$, each $\mathbf k\in K$ and $j=1,2$, let $q_{\mathbf k,j,\lambda}(t)$ be the real retarded oscillator driven by a real stationary centered Gaussian generalized process $\xi_{\mathbf k,j,\lambda}$ with covariance
$$\mathbb E[\xi_{\mathbf k,j,\lambda}(s)\xi_{\mathbf k,j,\lambda}(s')]
=\delta_{\lambda\lambda'}\delta_{\mathbf k\mathbf k'}\delta_{jj'}C_\beta(|\mathbf k|)C_H(s-s'),\tag{2.2}$$
where, using the archived convention (for example `smy567602/m8`, equation (0.1); equivalently `smy55p1ko/m7`, (1.2)),
$$C_{1/2}(\tau)=\sigma^2\delta(\tau),\qquad
C_H(\tau)=\sigma^2H(2H-1)|\tau|^{2H-2}\quad (1/2<H<1).\tag{2.3}$$
The mode equation, with zero initial data, is
$$\ddot q_{\mathbf k,j,\lambda}+|\mathbf k|^2q_{\mathbf k,j,\lambda}=\dot\xi_{\mathbf k,j,\lambda},\qquad
q_{\mathbf k,j,\lambda}(t)=\int_0^t\frac{\sin|\mathbf k|(t-s)}{|\mathbf k|}\,d\xi_{\mathbf k,j,\lambda}(s),\quad
\dot q_{\mathbf k,j,\lambda}(t)=\int_0^t\cos|\mathbf k|(t-s)\,d\xi_{\mathbf k,j,\lambda}(s).\tag{2.4}$$
Equivalently, in the notation of the archived Gaussian report, the two real quadratures are $q_1=h$ and $q_2$ corresponding to the cosine/sine Fourier amplitudes.

### 2.2 The oscillator covariance matrix

Define the three base covariance integrals (the archived $P_{\dot h},k^2P_h,kP_{h\dot h}$ with the factor $C_\beta(k)$ removed):
$$p_{11}(k,t):=\int_0^t\!\!\int_0^t\cos k(t-s)\cos k(t-s')\,C_H(s-s')\,ds\,ds',\tag{2.5}$$
$$p_{22}(k,t):=\int_0^t\!\!\int_0^t\sin k(t-s)\sin k(t-s')\,C_H(s-s')\,ds\,ds',\tag{2.6}$$
$$p_{12}(k,t):=\int_0^t\!\!\int_0^t\cos k(t-s)\sin k(t-s')\,C_H(s-s')\,ds\,ds'.\tag{2.7}$$
At fixed $t>0$, the pair $(\dot q_{\mathbf k,j,\lambda},|\mathbf k|q_{\mathbf k,j,\lambda})$ is centered real Gaussian with covariance $C_\beta(k)M(k,t)$, where
$$M(k,t):=\begin{pmatrix}p_{11}(k,t)&p_{12}(k,t)\\ p_{12}(k,t)&p_{22}(k,t)\end{pmatrix}.\tag{2.8}$$
Let $m_+(k,t)\ge m_-(k,t)\ge0$ be its eigenvalues, and put
$$\lambda_\pm(k,t):=C_\beta(k)\,m_\pm(k,t)>0,\qquad
\tau_H(k,t):=\operatorname{tr}M(k,t)=p_{11}+p_{22},\qquad
A_{\mathbf k}(t):=C_\beta(|\mathbf k|)\tau_H(|\mathbf k|,t).\tag{2.9}$$
(The strict positivity $\lambda_\pm>0$ for $t>0$ follows from positive definiteness of $C_H$; at $H=1/2$ it is explicit in (2.12).) The archived mean covariance is
$$\mathbb E[|\dot h_{\mathbf k}|^2+k^2|h_{\mathbf k}|^2]
=A_{\mathbf k}(t).\tag{2.10}$$
More precisely, the archived asymptotic (used in `smy55p1ko/m7`, equations (2.5)--(2.7)) is
$$\tau_H(k,t)=c_H(t)|k|^{1-2H}\bigl(1+o(1)\bigr)\quad(|k|\to\infty),\qquad
c_H(t):=\sigma^2\Gamma(1+2H)\sin(\pi H)\,t,\tag{2.11}$$
with the exact value $\tau_{1/2}(k,t)=\sigma^2t$ and the exact eigenvalues
$$m_\pm(k,t)=\sigma^2\left(\frac t2\pm\frac{|\sin kt|}{2k}\right),\qquad k>0,\tag{2.12}$$
at $H=1/2$. Consequently
$$A_{\mathbf k}(t)=\kappa_H(t)|\mathbf k|^{-s}\bigl(1+o(1)\bigr)\quad(|\mathbf k|\to\infty),\qquad
\kappa_H(t):=A^2c_H(t)>0,\qquad s:=2\beta+2H-1.\tag{2.13}$$
We prove the asymptotic (2.11) and the eigenvalue ratio needed below in Lemma 2.

### 2.3 Inverse-gamma volatility noise

Let $a>0$, $b>0$. Let $S_{\mathbf k,j,\lambda}$ be independent positive random variables, independent of all Gaussian fields, with inverse-gamma law
$$\mathbb P(S\in ds)=\frac{b^a}{\Gamma(a)}s^{-a-1}e^{-b/s}\,ds,\qquad s>0.\tag{2.14}$$
Define the non-Gaussian noise by
$$\xi^{\rm mix}_{\mathbf k,j,\lambda}(t):=\sqrt{S_{\mathbf k,j,\lambda}}\,\xi_{\mathbf k,j,\lambda}(t),\tag{2.15}$$
and let $q^{\rm mix}_{\mathbf k,j,\lambda}$ be the corresponding solution of (2.4) with $\xi$ replaced by $\xi^{\rm mix}$. Equivalently, conditionally on all $S$'s the field is Gaussian with modes scaled in variance by $S$. The law (2.14) is a normal variance mixture (Student-$t$ type for the single-time marginal). It is stationary in time and is defined in the fixed orthonormal Fourier basis (2.1); because independent volatility is attached to each real quadrature, the random field need not be translation invariant in law on $\mathbb T^d$. The object analyzed below is the spatially averaged energy density (2.16), whose law depends only on $|\mathbf k|$ and on the covariance eigenvalues, not on the basis orientation. When $a\to\infty$ with $b=a-1$ (then $S\to1$ in probability) the model reduces formally to the archived translation-invariant Gaussian law.

### 2.4 Energy density

For a cutoff $\Lambda>0$, define the spatially averaged energy density
$$\bar\rho_\Lambda(t):=\frac{1}{(2\pi)^d}\int_{\mathbb T^d}\sum_{\lambda=1}^{N_{\rm pol}}\left(|\partial_t h_\lambda(t,x)|^2+|\nabla h_\lambda(t,x)|^2\right)dx\Big|_{\text{modes }|\mathbf k|\le\Lambda},\tag{2.16}$$
where $h_\lambda(t,x)=\sum_{\mathbf k\in K}\sum_{j=1}^2 q^{\rm mix}_{\mathbf k,j,\lambda}(t)e_{\mathbf k,j}(x)$ with the sum restricted to $|\mathbf k|\le\Lambda$. By orthonormality of (2.1),
$$\bar\rho_\Lambda(t)=\sum_{\lambda=1}^{N_{\rm pol}}\sum_{\substack{\mathbf k\in K\\|\mathbf k|\le\Lambda}}\sum_{j=1}^2
\left(|\dot q^{\rm mix}_{\mathbf k,j,\lambda}(t)|^2+|\mathbf k|^2|q^{\rm mix}_{\mathbf k,j,\lambda}(t)|^2\right).\tag{2.17}$$
Set
$$\bar\rho(t):=\lim_{\Lambda\to\infty}\bar\rho_\Lambda(t)\in[0,\infty].\tag{2.18}$$
The limit exists by monotonicity of the nonnegative sum. Multiplication by the physical factor $(32\pi G)^{-1}$ only rescales cumulants and does not change any threshold; all statements below are for $\bar\rho$ as defined in (2.16)--(2.18).

---

## 3. Mode law and elementary distribution lemmas

### Lemma 1 (weighted chi-square mode law and its moments)

Let $Q_{\mathbf k}:=\lambda_+(k,t)X^2+\lambda_-(k,t)Y^2$, where $X,Y$ are independent standard normal and $\lambda_\pm>0$ are as in (2.9). Then:

1. For each mode $\mathcal E_{\mathbf k,j,\lambda}:=|\dot q^{\rm mix}_{\mathbf k,j,\lambda}|^2+|\mathbf k|^2|q^{\rm mix}_{\mathbf k,j,\lambda}|^2$, conditionally on $S_{\mathbf k,j,\lambda}=s$,
   $$\mathcal E_{\mathbf k,j,\lambda}\stackrel{d}{=}s\,Q_{\mathbf k}.\tag{3.1}$$
   The variables $\mathcal E_{\mathbf k,j,\lambda}$ are independent across $(\mathbf k,j,\lambda)$.
2. For $n=1,2,3,4$, writing $A=A_{\mathbf k}(t)$, $R_j=R_j(\mathbf k,t):=\lambda_+^j+\lambda_-^j$ (so $R_1=A$),
   $$q_1:=\mathbb E Q=A,\qquad q_2:=A^2+2R_2,\qquad q_3:=A^3+6AR_2+8R_3,\qquad q_4:=A^4+12A^2R_2+12R_2^2+32AR_3+48R_4.\tag{3.2}$$
   More generally, for every $n>0$, $q_n(k,t):=\mathbb E[Q_{\mathbf k}^n]$ is finite, and
   $$\mathbb E[\mathcal E_{\mathbf k,j,\lambda}^n]=\mathbb E[S^n]\,q_n(k,t).\tag{3.3}$$

#### Proof

The joint Gaussian pair $(\dot q,|\mathbf k|q)$ has covariance $C_\beta M$. Diagonalize $M$ by an orthogonal matrix; the two independent coordinates are $\sqrt{\lambda_\pm}\,X,\sqrt{\lambda_\pm}\,Y$ (with the $S$-scaling, $\sqrt{S\lambda_\pm}X$ etc.). Squaring and summing gives (3.1). Independence is inherited from the independent noises and independent $S$'s. For (3.2), use the moment generating function
$$\mathbb E e^{\theta Q}=\prod_{\pm}(1-2\lambda_\pm\theta)^{-1/2}
=\exp\left\{\sum_{n\ge1}\frac{2^{n-1}}{n}(\lambda_+^n+\lambda_-^n)\theta^n\right\},\tag{3.4}$$
whose Taylor coefficients give the cumulants $\kappa_n(Q)=2^{n-1}(n-1)!R_n$; expanding raw moments from cumulants yields (3.2). Equation (3.3) follows from independence of $S$ and $Q$. $\square$

### Lemma 2 (inverse-gamma moments and truncated-mean asymptotics)

Let $S$ have law (2.14) and let $G$ be an independent standard exponential ($\mathbb P(G>u)=e^{-u}$). Then:

1. For every $p>0$,
   $$\mathbb E[S^p]=\frac{b^p\Gamma(a-p)}{\Gamma(a)}\quad(0<p<a),\qquad \mathbb E[S^p]=+\infty\quad(p\ge a).\tag{3.5}$$
2. The product $Y:=SG$ has density
   $$f_Y(y)=\frac{a\,b^a}{(b+y)^{a+1}},\qquad y>0,\tag{3.6}$$
   exact tail $\mathbb P(Y>u)=(b/(b+u))^a$, and moments $\mathbb E[Y^p]=p!\,\mathbb E[S^p]$ for $0<p<a$.
3. As $c\downarrow0$,
   $$\mathbb E[\min(cS,1)]=
   \begin{cases}
   \dfrac{b^a}{\Gamma(a+1)(1-a)}\,c^a\bigl(1+o(1)\bigr),&0<a<1,\\[2mm]
   b\,c\log(1/c)\bigl(1+o(1)\bigr),&a=1,\\[2mm]
   \dfrac{b}{a-1}\,c\bigl(1+o(1)\bigr),&a>1.
   \end{cases}\tag{3.7}$$

#### Proof

(3.5) follows from the gamma integral $\int_0^\infty s^{p-a-1}e^{-b/s}ds=b^{p-a}\Gamma(a-p)$ (substitute $t=b/s$). For (3.6), condition on $S$:
$$f_Y(y)=\int_0^\infty f_S(s)\,s^{-1}e^{-y/s}\,ds
=\frac{b^a}{\Gamma(a)}\int_0^\infty s^{-a-2}e^{-(b+y)/s}\,ds
=\frac{a\,b^a}{(b+y)^{a+1}},\tag{3.8}$$
where the last integral is $\Gamma(a+1)/(b+y)^{a+1}$. The moments follow by the beta integral. For (3.7), write
$$\mathbb E[\min(cS,1)]=c\int_0^{1/c}\mathbb P(S>v)\,dv.\tag{3.9}$$
The tail of $S$ satisfies $\mathbb P(S>v)=\Gamma(a)^{-1}\Gamma(a,b/v)\sim b^a\Gamma(a+1)^{-1}v^{-a}$ as $v\to\infty$, and is bounded. Inserting this in (3.9) gives the three cases; for the first two, split the integral at $v=1$; for $a>1$, $\int_0^\infty\mathbb P(S>v)dv=\mathbb E S=b/(a-1)$. $\square$

**Remark.** Lemma 2 also shows that for $Z\ge0$ independent of $S$ with $\mathbb E[Z]=1$ and $\mathbb E[Z^a]<\infty$ (respectively $\mathbb E[Z|\log Z|]<\infty$ for $a=1$), conditioning and dominated convergence give, as $c\downarrow0$,
$$\mathbb E[\min(cSZ,1)]=
\begin{cases}
\dfrac{b^a}{\Gamma(a+1)(1-a)}\,c^a\mathbb E[Z^a]\bigl(1+o(1)\bigr),&0<a<1,\\[2mm]
b\,c\log(1/c)\bigl(1+o(1)\bigr),&a=1,\\[2mm]
\dfrac{b}{a-1}\,c\bigl(1+o(1)\bigr),&a>1.
\end{cases}\tag{3.10}$$
For $0<a<1$, (3.9) and the bound on the tail of $S$ give $\mathbb E[\min(cS,1)]\le Cc^a$ for small $c$, so $\mathbb E[\min(cSZ,1)]\le Cc^a\mathbb E[Z^a]$, and dominated convergence applies since $\mathbb E[Z^a]<\infty$. For $a=1$, the bound $\min(cSz,1)\le cSz$ controls the $\log(1/(cz))$ term because $\mathbb E[Z|\log Z|]<\infty$; for $a>1$, $\min(cSz,1)\le cSz$ and $\mathbb E[Z]=1$ give domination.

---

## 4. Spectral asymptotic, eigenvalues and lattice sums

### Lemma 3 (base covariance asymptotic and eigenvalue ratio)

Let $1/2<H<1$ and $\lambda:=2H-1\in(0,1)$. Put $\gamma_H:=\sigma^2H(2H-1)$. Then:

1. $$\tau_H(k,t)=2\gamma_H\int_0^t(t-u)u^{\lambda-1}\cos(ku)\,du.\tag{4.1}$$
   As $k\to+\infty$,
   $$\tau_H(k,t)=c_H(t)k^{-\lambda}\bigl(1+o(1)\bigr),\qquad c_H(t)=\sigma^2\Gamma(1+2H)\sin(\pi H)t.\tag{4.2}$$
   At $H=1/2$, $\tau_{1/2}(k,t)=\sigma^2t$ exactly.
2. For $H=1/2$, the eigenvalues of $M(k,t)$ are (2.12).
   For every $H\in(1/2,1)$, the off-trace entries satisfy
   $$p_{11}(k,t)-p_{22}(k,t)=O(k^{-1}),\qquad p_{12}(k,t)=O(k^{-1})\qquad(k\to\infty),\tag{4.3}$$
   uniformly in $H$ in compact subsets of $(1/2,1)$. Consequently
   $$\frac{m_\pm(k,t)}{\tau_H(k,t)}=\frac12\pm o(1),\qquad
   \frac{\lambda_\pm(k,t)}{A_{\mathbf k}(t)}=\frac12\pm o(1)\qquad(|\mathbf k|\to\infty).\tag{4.4}$$

#### Proof

At $H>1/2$, substituting $s-s'=u$ in the double integral gives (4.1). For (4.2), write $I(k)=\int_0^t(t-u)u^{\lambda-1}\cos ku\,du$. The standard cosine integral is
$$\int_0^\infty u^{\lambda-1}\cos(ku)\,du=\Gamma(\lambda)\cos(\pi\lambda/2)k^{-\lambda}=\Gamma(\lambda)\sin(\pi H)k^{-\lambda}.\tag{4.5}$$
Moreover,
$$I(k)=t\int_0^\infty u^{\lambda-1}\cos ku\,du
-t\int_t^\infty u^{\lambda-1}\cos ku\,du-\int_0^t u^\lambda\cos ku\,du.\tag{4.6}$$
Integration by parts gives $\int_t^\infty u^{\lambda-1}\cos ku\,du=O(k^{-1})$ and $\int_0^t u^\lambda\cos ku\,du=O(k^{-1})$ (the boundary terms are $O(k^{-1})$, and the remaining integral is $O(k^{-1-\lambda})$). Since $\lambda<1$, $k^{-1}=o(k^{-\lambda})$. Multiplying (4.5) by $2\gamma_H t$ and using $\Gamma(\lambda)=\Gamma(2H-1)$ gives $2\sigma^2H(2H-1)\Gamma(2H-1)=2\sigma^2H\Gamma(2H)=\sigma^2\Gamma(1+2H)$, proving (4.2). The case $H=1/2$ follows directly from the white-noise delta: $\tau=\sigma^2\int_0^t\int_0^t\cos k(s-s')\delta(s-s')dsds'=\sigma^2t$.

For (2.12), at $H=1/2$ the entries are
$$p_{11}=\sigma^2\left(\frac t2+\frac{\sin(2kt)}{4k}\right),\quad
p_{22}=\sigma^2\left(\frac t2-\frac{\sin(2kt)}{4k}\right),\quad
p_{12}=\sigma^2\frac{\sin^2(kt)}{2k},\tag{4.7}$$
so the eigenvalues are $\sigma^2(t/2\pm|\sin kt|/(2k))$.

For (4.3) at $H>1/2$, use product-to-sum identities:
$$p_{11}-p_{22}=\iint\cos\bigl(k(2t-s-s')\bigr)C_H(s-s')\,ds\,ds',\tag{4.8}$$
$$p_{12}=\frac12\iint\sin\bigl(k(2t-s-s')\bigr)C_H(s-s')\,ds\,ds',\tag{4.9}$$
because the term $\sin k(s-s')C_H(s-s')$ in the product-to-sum formula is odd in $s-s'$ and integrates to zero. Set $u=s-s'$, $v=(s+s')/2$; the domain is $|u|\le t$ and $|u|/2\le v\le t-|u|/2$, with Jacobian $1$. For each fixed $u$,
$$\left|\int_{|u|/2}^{t-|u|/2}e^{\pm2ik(t-v)}\,dv\right|\le\frac1k.\tag{4.10}$$
Integrating against the integrable kernel $\gamma_H|u|^{2H-2}$ over $|u|\le t$ gives $p_{11}-p_{22}=O(k^{-1})$ and $p_{12}=O(k^{-1})$. Therefore, for the eigenvalues $m_\pm=\tau_H/2\pm\Delta$,
$$2\Delta=\sqrt{(p_{11}-p_{22})^2+4p_{12}^2}=O(k^{-1})=o(\tau_H)\tag{4.11}$$
by (4.2), since $k^{-1}/k^{1-2H}=k^{2H-2}\to0$. This proves (4.4). $\square$

### Lemma 4 (lattice sums)

Let $A_{\mathbf k}(t)$ satisfy (2.13) with $s=2\beta+2H-1$. Then for every $p>0$,
$$\sum_{\mathbf k\in\mathbb Z^d\setminus\{0\}}A_{\mathbf k}(t)^p<\infty
\quad\Longleftrightarrow\quad
p\,s>d
\quad\Longleftrightarrow\quad
\beta+H>\frac{d+p}{2p}.\tag{4.12}$$
At equality (when $p s=d$) the sum diverges logarithmically in the cutoff radius. Moreover,
$$\sum_{\mathbf k\ne0}A_{\mathbf k}(t)\log\frac{1}{A_{\mathbf k}(t)}<\infty
\quad\Longleftrightarrow\quad s>d
\quad\Longleftrightarrow\quad
\beta+H>\frac{d+1}{2}.\tag{4.13}$$

#### Proof

From (2.13), $A_{\mathbf k}^p\sim\kappa_H^p|\mathbf k|^{-ps}$. Group lattice points into dyadic annuli $2^j\le|\mathbf k|<2^{j+1}$; the annulus contains $\asymp2^{dj}$ points and each summand is $\asymp2^{-jps}$. The series is comparable to $\sum_j2^{j(d-ps)}$, which converges if and only if $ps>d$; the case $ps=d$ gives $\sum_j1$ divergence (and in the sharp cutoff, $\asymp\log\Lambda$). Similarly $\sum|\mathbf k|^{-s}\log|\mathbf k|$ behaves like $\sum_j j\,2^{j(d-s)}$, which converges iff $s>d$; the finite number of $|\mathbf k|$ with small radius is harmless. $\square$

---

## 5. Exact moments and cumulants

### Theorem 1 (moment criterion and exact cumulants)

Let $p\ge1$ be real. Then
$$\mathbb E\bigl[\bar\rho(t)^p\bigr]<\infty
\quad\Longleftrightarrow\quad
\mathbb E[S^p]<\infty
\ \text{ and }\ 
\beta+H>\frac{d+1}{2}.\tag{5.1}$$
For the inverse-gamma law (2.14), this reads
$$\mathbb E[\bar\rho(t)^p]<\infty
\quad\Longleftrightarrow\quad
p<a
\ \text{ and }\ 
\beta+H>\frac{d+1}{2}.\tag{5.2}$$
In particular, for $a>1$ and $\beta+H>(d+1)/2$, all moments of order $p\in[1,a)$ are finite and all moments of order $p\ge a$ are infinite.

Whenever the corresponding moments exist, the cumulants of $\bar\rho$ are
$$\kappa_1(\bar\rho)=N_{\rm pol}\sum_{\mathbf k\in\mathbb Z^d\setminus\{0\}}\mathbb E[S]\,A_{\mathbf k}(t),\tag{5.3}$$
$$\kappa_2(\bar\rho)=N_{\rm pol}\sum_{\mathbf k\ne0}\left[\mathbb E[S^2]\bigl(A_{\mathbf k}^2+2R_{2,\mathbf k}\bigr)-\mathbb E[S]^2A_{\mathbf k}^2\right],\tag{5.4}$$
and, writing $s_j:=\mathbb E[S^j]$, $q_{1,\mathbf k}=A_{\mathbf k}$, $q_{2,\mathbf k}=A_{\mathbf k}^2+2R_{2,\mathbf k}$, $q_{3,\mathbf k}$ and $q_{4,\mathbf k}$ as in (3.2),
$$\kappa_4(\bar\rho)=N_{\rm pol}\sum_{\mathbf k\ne0}\Bigl[
s_4q_{4,\mathbf k}-4s_3q_{3,\mathbf k}s_1q_{1,\mathbf k}
-3(s_2q_{2,\mathbf k})^2
+12s_2q_{2,\mathbf k}(s_1q_{1,\mathbf k})^2
-6(s_1q_{1,\mathbf k})^4\Bigr].\tag{5.5}$$
For the normalized inverse-gamma choice $b=a-1$ (so $\mathbb E S=1$), the rational coefficients in (5.3)--(5.5) are
$$s_1=1,\quad s_2=\frac{a-1}{a-2},\quad s_3=\frac{(a-1)^2}{(a-2)(a-3)},\quad s_4=\frac{(a-1)^3}{(a-2)(a-3)(a-4)},\tag{5.6}$$
valid in the respective ranges $a>1,2,3,4$. Explicitly,
$$\kappa_1(\bar\rho)=N_{\rm pol}\sum_{\mathbf k\ne0}A_{\mathbf k},\tag{5.7}$$
$$\kappa_2(\bar\rho)=N_{\rm pol}\sum_{\mathbf k\ne0}\left[\frac{A_{\mathbf k}^2}{a-2}+\frac{2(a-1)}{a-2}R_{2,\mathbf k}\right]\qquad(a>2).\tag{5.8}$$

The leading ultraviolet contributions of the mode cumulants are
$$\kappa_2(\mathcal E_{\mathbf k})\sim \frac{a}{a-2}A_{\mathbf k}^2,\qquad
\kappa_4(\mathcal E_{\mathbf k})\sim \frac{6a(a^3+a^2-6a-2)}{(a-2)^2(a-3)(a-4)}A_{\mathbf k}^4\tag{5.9}$$
as $|\mathbf k|\to\infty$ (normalized $b=a-1$, ranges $a>2$ and $a>4$ respectively).

#### Proof

For the sufficiency in (5.1), assume $\mathbb E[S^p]<\infty$ and $\beta+H>(d+1)/2$. Let $Q_{\mathbf k}$ be as in Lemma 1 and $q_p(\mathbf k):=\mathbb E[Q_{\mathbf k}^p]$. Since $Q_{\mathbf k}/A_{\mathbf k}=\alpha_{\mathbf k}X^2+(1-\alpha_{\mathbf k})Y^2$ with $\alpha_{\mathbf k}:=\lambda_+(\mathbf k)/A_{\mathbf k}\in[0,1]$, the function
$$\Phi_p(\alpha):=\mathbb E\bigl[(\alpha X^2+(1-\alpha)Y^2)^p\bigr],\qquad \alpha\in[0,1],\tag{5.10}$$
is continuous and strictly positive on the compact interval $[0,1]$ (it is bounded above by $\mathbb E[(X^2+Y^2)^p]<\infty$). Hence there are constants $0<c_p\le C_p<\infty$ independent of $\mathbf k$ such that
$$c_pA_{\mathbf k}^p\le q_p(\mathbf k)\le C_pA_{\mathbf k}^p.\tag{5.11}$$
By independence and Lemma 1,
$$\|\mathcal E_{\mathbf k,j,\lambda}\|_p
=\bigl(\mathbb E[S^p]q_p(\mathbf k)\bigr)^{1/p}
\le C_p^{1/p}\mathbb E[S^p]^{1/p}\,A_{\mathbf k}.\tag{5.12}$$
By Lemma 4, $\sum_{\mathbf k\ne0}A_{\mathbf k}<\infty$ under $\beta+H>(d+1)/2$. Minkowski's inequality for finite partial sums, followed by monotone convergence of nonnegative partial sums, gives $\mathbb E[\bar\rho^p]<\infty$.

Conversely, if $\mathbb E[\bar\rho^p]<\infty$, then for $p\ge1$, Hölder's inequality on the probability space gives $\mathbb E[\bar\rho]<\infty$; by monotone convergence and $\mathbb E[\mathcal E_{\mathbf k,j,\lambda}]=\mathbb E[S]A_{\mathbf k}$,
$$\mathbb E[\bar\rho]=N_{\rm pol}\mathbb E[S]\sum_{\mathbf k\ne0}A_{\mathbf k}<\infty,\tag{5.13}$$
which forces $\mathbb E[S]<\infty$ and $\sum A_{\mathbf k}<\infty$, hence $\mathbb E[S^p]<\infty$ since $p\ge1$. Moreover, each summand $\mathcal E_{\mathbf k,j,\lambda}\le\bar\rho$, so $\mathcal E_{\mathbf k,j,\lambda}\in L^p$; since $A_{\mathbf k}>0$ and $q_p(\mathbf k)>0$, (3.3) forces $\mathbb E[S^p]<\infty$. This proves (5.1) and (5.2).

The cumulant formulas are immediate from independence (cumulants add over independent modes) and the definitions: for $E=SQ$ independent factors, the raw moments are $m_n=s_nq_n$, and cumulants are obtained from the moment-cumulant relations
$$\kappa_1=m_1,\quad \kappa_2=m_2-m_1^2,\quad
\kappa_4=m_4-4m_3m_1-3m_2^2+12m_2m_1^2-6m_1^4.\tag{5.14}$$
The multiplicity of modes in the full lattice is $N_{\rm pol}\sum_{\mathbf k\ne0}$ because the two quadratures $j=1,2$ on the half-lattice together with the half-lattice pairing give one copy per full lattice vector. (Adding the zero mode would add a finite constant and would not affect any threshold.) Equations (5.7)--(5.8) follow by inserting (5.6) into (5.3)--(5.4).

Finally, as $|\mathbf k|\to\infty$, (4.4) gives $\lambda_\pm/A\to1/2$, hence $R_j/A^j\to2^{1-j}$. Therefore $q_n(\mathbf k)/A_{\mathbf k}^n\to n!$ for every fixed $n$, so $\mathcal E_{\mathbf k}$ has the same high-moment coefficients as $A_{\mathbf k}S_{\mathbf k}G_{\mathbf k}$ with $G$ standard exponential. Inserting $q_n\sim n!A^n$, $s_1=1$, (5.6) into (5.14) gives (5.9). $\square$

### Corollary 1 (finite-cutoff cumulant thresholds and comparison with the archive)

For a sharp cutoff $\Lambda$, define $\bar\rho_\Lambda$ by (2.16)--(2.17). Assume the volatility moments needed for the cumulant in question are finite ($a>1$, $a>2$, $a>4$ respectively for the first, second and fourth cumulant; otherwise the corresponding single-mode cumulant is already infinite). Then:

1. The first cumulant sum in (5.3) converges as $\Lambda\to\infty$ if and only if $\beta+H>(d+1)/2$ (the archived mean threshold (1.2)).
2. The second cumulant sum in (5.4) (or (5.8)) converges if and only if $\beta+H>(d+2)/4$, because $\kappa_2(\mathcal E_{\mathbf k})=O(A_{\mathbf k}^2)$ and is comparable to $A_{\mathbf k}^2$ for large $|\mathbf k|$. This reproduces the archived finite-volume second-cumulant threshold (1.3).
3. The fourth cumulant sum in (5.5) converges if and only if $\beta+H>(d+4)/8$; for the inverse-gamma law and $a>4$ the leading mode coefficient is positive by (5.9).
4. In the Gaussian limit $S\equiv1$ (formally $a\to\infty$), (5.4) becomes $2N_{\rm pol}\sum_{\mathbf k\ne0}R_{2,\mathbf k}$, which is exactly the archived finite-volume variance formula (5.9) of `smy55p1ko/m7` on a torus in the real scalar polarization convention.

#### Proof

The order of $\kappa_2(\mathcal E_{\mathbf k})$ and $\kappa_4(\mathcal E_{\mathbf k})$ is read from (5.8)--(5.9) and Lemma 4: $R_{j,\mathbf k}\asymp A_{\mathbf k}^j$, so $\kappa_2$ is a positive combination of degree-2 terms and $\kappa_4$ is a degree-4 polynomial; the coefficients of the highest powers are positive in the ranges of moment finiteness. Inserting $p=2$ and $p=4$ in (4.12) gives the thresholds. For the Gaussian check, when $S\equiv1$, $q_2=A^2+2R_2$ and $\kappa_2=q_2-q_1^2=2R_2$; summing with multiplicity gives the archived trace formula $\operatorname{Tr}[(M_k\mathcal C_k)^2]=R_2=(k^2P_h)^2+P_{\dot h}^2+2k^2P_{h\dot h}^2$ (cf. (5.15)--(5.16) of that report). $\square$

---

## 6. Almost-sure realizability and the heavy-tail regime

### Theorem 2 (sharp almost-sure threshold)

Let $a>0$ and $H\in[1/2,1)$. Then:

1. For $0<a<1$,
   $$\bar\rho(t)<\infty\ \text{a.s.}\quad\Longleftrightarrow\quad
   \beta+H>\frac{d+a}{2a}.\tag{6.1}$$
2. For $a=1$,
   $$\bar\rho(t)<\infty\ \text{a.s.}\quad\Longleftrightarrow\quad
   \beta+H>\frac{d+1}{2},\tag{6.2}$$
   equivalently $\sum_{\mathbf k\ne0}A_{\mathbf k}(t)\log(1/A_{\mathbf k}(t))<\infty$.
3. For $a>1$,
   $$\bar\rho(t)<\infty\ \text{a.s.}\quad\Longleftrightarrow\quad
   \beta+H>\frac{d+1}{2}.\tag{6.3}$$
4. Whenever $\bar\rho(t)<\infty$ a.s., the random field $h(t,\cdot)$ belongs to $H^1(\mathbb T^d)$ (and $\partial_t h(t,\cdot)\in L^2$) almost surely.

At the boundary in (6.1)--(6.3) the corresponding series diverges: logarithmically for $0<a<1$ and $a>1$, and like $(\log\Lambda)^2$ at $a=1$ in the sharp-cutoff sum.

#### Proof

Write the mode energy as $\mathcal E_{\mathbf k,j,\lambda}=A_{\mathbf k}S\,Z_{\mathbf k}$, where
$$Z_{\mathbf k}:=\frac{Q_{\mathbf k}}{A_{\mathbf k}}
=\alpha_{\mathbf k}X^2+(1-\alpha_{\mathbf k})Y^2,\qquad
\alpha_{\mathbf k}:=\frac{\lambda_+(k,t)}{A_{\mathbf k}}\in[0,1].\tag{6.4}$$
Then $Z_{\mathbf k}\ge0$, $\mathbb E Z_{\mathbf k}=1$, and since $\alpha_{\mathbf k}\in[0,1]$, we have the pathwise domination $Z_{\mathbf k}\le X^2+Y^2=\chi^2_2$ when coupled with the same $X,Y$; hence all positive moments of $Z_{\mathbf k}$ are bounded uniformly in $\mathbf k$. By (4.4), $\alpha_{\mathbf k}\to1/2$ as $|\mathbf k|\to\infty$, so $\mathbb E[Z_{\mathbf k}^a]\to\mathbb E[(\chi^2_2/2)^a]=\Gamma(a+1)$ for every $a>0$.

Because the modes are independent and nonnegative, the Kolmogorov three-series criterion gives
$$\bar\rho(t)<\infty\ \text{a.s.}
\quad\Longleftrightarrow\quad
\sum_{\mathbf k\in K}\sum_{j=1}^2\sum_{\lambda=1}^{N_{\rm pol}}
\mathbb E\Bigl[\min\bigl(\mathcal E_{\mathbf k,j,\lambda},1\bigr)\Bigr]<\infty.\tag{6.5}$$
(The three-series theorem for independent nonnegative variables states convergence a.s. iff $\sum\mathbb E[X\wedge1]<\infty$; the equivalence is standard and also follows from splitting at $1$.) For each mode,
$$\mathbb E[\min(A_{\mathbf k}SZ_{\mathbf k},1)]\tag{6.6}$$
has, by (3.10) with $c=A_{\mathbf k}$ and $Z=Z_{\mathbf k}$, the asymptotic:
- if $0<a<1$, it is $\dfrac{b^a}{\Gamma(a+1)(1-a)}A_{\mathbf k}^a\mathbb E[Z_{\mathbf k}^a](1+o(1))$, and $\mathbb E[Z_{\mathbf k}^a]\to\Gamma(a+1)$, so the sum converges iff $\sum A_{\mathbf k}^a<\infty$;
- if $a=1$, it is $bA_{\mathbf k}\log(1/A_{\mathbf k})(1+o(1))$, so the sum converges iff $\sum A_{\mathbf k}\log(1/A_{\mathbf k})<\infty$;
- if $a>1$, it is $\dfrac{b}{a-1}A_{\mathbf k}(1+o(1))$, so the sum converges iff $\sum A_{\mathbf k}<\infty$.

These are finite sums over $j,\lambda$ and $K$; the two quadratures $j=1,2$ on the half-lattice give exactly the full lattice sum up to a finite factor, and the zero mode is absent. Applying Lemma 4 to the three cases gives (6.1)--(6.3). For $a=1$, $\sum A_{\mathbf k}\log(1/A_{\mathbf k})\asymp\sum|\mathbf k|^{-s}\log|\mathbf k|$ converges iff $s>d$, which is $\beta+H>(d+1)/2$. The boundary statements follow from the same dyadic comparison: at $ps=d$ the sum behaves like $\sum_j1$, at $s=d$ with a logarithm like $\sum_j j$, giving the asserted logarithmic and squared-logarithmic divergence.

Finally, if $\bar\rho<\infty$ a.s., then by (2.17) the sequence of Fourier coefficients of $h(t,\cdot)$ satisfies
$$\sum_{\mathbf k\in K}\sum_{j=1,2,\lambda}\left(|\dot q_{\mathbf k,j,\lambda}|^2+|\mathbf k|^2|q_{\mathbf k,j,\lambda}|^2\right)<\infty\quad\text{a.s.}\tag{6.7}$$
Since the basis (2.1) is orthonormal, this is precisely the squared $H^1$ norm of the field together with the squared $L^2$ norm of its time derivative; hence $h(t,\cdot)\in H^1$ and $\partial_t h\in L^2$ a.s. $\square$

### Proposition 1 (sharp tail index at finite cutoff and divergence at threshold)

Fix a finite sharp cutoff $\Lambda$. Let $\bar\rho_\Lambda$ be as in (2.16). Then as $u\to\infty$,
$$0<\liminf_{u\to\infty}u^a\mathbb P(\bar\rho_\Lambda>u)
\le\limsup_{u\to\infty}u^a\mathbb P(\bar\rho_\Lambda>u)<\infty.\tag{6.8}$$
More precisely, with $\mathcal M_\Lambda$ the finite set of modes $(\mathbf k,j,\lambda)$ with $|\mathbf k|\le\Lambda$ and $M=|\mathcal M_\Lambda|$,
$$\mathbb P(\bar\rho_\Lambda>u)\ge \max_{m\in\mathcal M_\Lambda}\mathbb P(E_m>u),\qquad
\mathbb P(\bar\rho_\Lambda>u)\le \sum_{m\in\mathcal M_\Lambda}\mathbb P(E_m>u/M).\tag{6.9}$$
For each mode
$$\mathbb P(E_{\mathbf k,j,\lambda}>u)
\sim \frac{b^a}{\Gamma(a+1)}\mathbb E[Z_{\mathbf k}^a]\,A_{\mathbf k}^a\,u^{-a}\qquad(u\to\infty).\tag{6.10}$$
Hence the tail index of the finite-cutoff energy is exactly $a$. If $a\ge1$ and the threshold in (6.1)--(6.3) is approached from below (or at equality), then $\bar\rho_\Lambda\to\infty$ a.s. as $\Lambda\to\infty$; in particular at the mean threshold $\beta+H=(d+1)/2$ with $a>1$, the cutoff mean diverges like $c\log\Lambda$ with $c>0$ (a positive explicit multiple of the leading lattice constant).

#### Proof

For one mode $E=ASZ$, conditioning on $Z$ gives
$$\mathbb P(ASZ>u)=\int_0^\infty\mathbb P\Bigl(S>\frac{u}{A z}\Bigr)\,d\mu_Z(z).\tag{6.11}$$
Since $\mathbb P(S>v)\sim b^a\Gamma(a+1)^{-1}v^{-a}$ and $Z$ has all positive moments finite, dominated convergence (using the bounds of Lemma 2 and $Z\le\chi^2_2$) yields (6.10). The two inequalities in (6.9) are the union bound at level $u/M$ and the single-term lower bound. Thus (6.8) holds because every $A_m>0$ and every $\mathbb E[Z_m^a]>0$. The divergence statement follows from the three-series criterion: at the boundary the sum in (6.5) diverges, so the monotone limit $\bar\rho_\Lambda$ is $+\infty$ a.s. The logarithmic mean divergence at $s=d$ for $a>1$ is immediate from $\mathbb E[\bar\rho_\Lambda]=N_{\rm pol}\mathbb E[S]\sum_{|\mathbf k|\le\Lambda}A_{\mathbf k}$ and the dyadic asymptotic. $\square$

---

## 7. Deterministic verification

`verify.py` checks, without randomness:

1. the exponential/chi-square moment formula and the weighted-chi-square moments (3.2) against symbolic and numerical integration;
2. the inverse-gamma moments (3.5), product density/tail (3.6), and truncated-mean asymptotics (3.7)--(3.10) at sample values of $a$ in all three regimes;
3. the exact $H=1/2$ covariance eigenvalues (2.12) and the trace identity $\tau_{1/2}=\sigma^2t$;
4. the asymptotic (4.2) by high-$k$ oscillatory quadrature for $H\in\{0.6,0.75,0.9\}$ and the exact $H=1/2$ case;
5. the equivalence (4.12) symbolically and by truncated lattice-sum growth tests;
6. the cumulant identities (5.3)--(5.9), including the high-frequency rational coefficients and their Gaussian limits;
7. the moment thresholds (5.1)--(5.2) and the almost-sure thresholds (6.1)--(6.3) as exact algebraic statements;
8. the finite-cutoff tail asymptotic (6.10) by deterministic quadrature over the product distribution.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 8. Scope, limitations, and what is not claimed

- **Model scope.** The theorem is for the flat torus Fourier-mode model (2.1)--(2.18) with real scalar polarizations, the archived fractional temporal covariance $C_H$ ($H\in[1/2,1)$), spatial weight $C_\beta$, and independent inverse-gamma volatility per mode. It is not a general non-Gaussian noise law; other non-Gaussian laws may have different moment thresholds and different tail constants. In particular, the $\alpha$-stable Lévy model of `smy567602/m1` is not a special case.
- **Mode convention.** The two quadratures on a half-lattice represent a real scalar field; the full-lattice sums in (5.3)--(5.9) incorporate the standard pairing factor. A different polarization normalization multiplies cumulants by an overall constant but leaves all thresholds, the tail index and the almost-sure phase diagram unchanged.
- **Torus vs. continuum.** The rigorous pathwise and almost-sure statements are on $\mathbb T^d$. The asymptotic thresholds are identical to the continuum spectral criteria (the lattice and continuum integral tests both give $ps>d$), but no infinite-volume pathwise construction or renormalization is claimed here.
- **Times.** All statements are for fixed $t>0$. We do not analyze $t\to0$ or $t\to\infty$ asymptotics, nor late-time limits of the random energy.
- **Moments.** We prove the integer/real $p\ge1$ moment criterion (5.1) and finite-cutoff tail index $a$; we do not claim the exact infinite-series tail constant or the exact tail law of the full infinite sum (the finite-cutoff bounds (6.8)--(6.10) and the moment criterion are sufficient for the stated results). We do not analyze spatially local energy density at a point, only the spatially averaged finite-volume energy density (2.16), which is the analogue of the archived finite-volume quantity (1.11) of `smy55p1ko/m7`.
- **Background and nonlinearities.** No curved FLRW or black-hole background, no $H<1/2$ or $H\ge1$ regime, no causality/independence-of-test-function question, no nonlinear backreaction, and no comparison with observation are claimed. The model is a linear stochastic probe.
- **Archived inputs.** The Gaussian covariance integrals, their high-frequency asymptotic and the finite-volume second-cumulant threshold are prior archived inputs (`smy55p1ko/m7`, `smy567602/m8`, Part VIII); they are quoted with explicit equations and used as background, not re-proved as new results.
- **No literature-priority claim.**

---

## Appendix A. Summary of constants

For the normalized inverse-gamma choice $b=a-1$ ($\mathbb E S=1$):

$$A_{\mathbf k}(t)=C_\beta(|\mathbf k|)\tau_H(|\mathbf k|,t),\qquad
C_\beta(k)=A^2(k^2+\mu^2)^{-\beta},$$
$$\tau_H(k,t)=c_H(t)|k|^{1-2H}(1+o(1)),\qquad c_H(t)=\sigma^2\Gamma(1+2H)\sin(\pi H)t,$$
$$s=2\beta+2H-1,\qquad
A_{\mathbf k}(t)=\kappa_H(t)|\mathbf k|^{-s}(1+o(1)),\qquad \kappa_H(t)=A^2c_H(t),$$
$$\text{mean finite}\iff a>1\ \&\ \beta+H>\frac{d+1}{2},$$
$$\text{variance finite}\iff a>2\ \&\ \beta+H>\frac{d+1}{2},$$
$$\text{fourth moment finite}\iff a>4\ \&\ \beta+H>\frac{d+1}{2},$$
$$\bar\rho<\infty\ \text{a.s.}\iff
\begin{cases}
\beta+H>\dfrac{d+a}{2a},&0<a<1,\\[1mm]
\beta+H>\dfrac{d+1}{2},&a\ge1,
\end{cases}$$
$$\kappa_2(\bar\rho)=N_{\rm pol}\sum_{\mathbf k\ne0}\left[\frac{A_{\mathbf k}^2}{a-2}+\frac{2(a-1)}{a-2}R_{2,\mathbf k}\right],$$
$$\kappa_4(\mathcal E_{\mathbf k})\sim
\frac{6a(a^3+a^2-6a-2)}{(a-2)^2(a-3)(a-4)}A_{\mathbf k}^4\qquad(|\mathbf k|\to\infty,\ a>4).$$
The finite-cutoff tail index is $a$ and the archived Gaussian finite-volume threshold $\beta+H>(d+2)/4$ is recovered as the convergence threshold of the second-cumulant sum (Corollary 1).
