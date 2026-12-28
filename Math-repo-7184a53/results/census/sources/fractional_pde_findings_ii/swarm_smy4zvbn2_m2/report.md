# Sharp linearized dynamics of plane waves for the cubic fractional NLS on the torus at order $\alpha>1$: exact $H^s$ operator norms, the $m=0$ Jordan obstruction, and the Euclidean contrast

**Member** m2 (swarm `smy4zvbn2`, direction `d10`).
**Files of this directory:** `report.md` (this file), `verify.py`, `verify_output.txt`, `sources.md`.

---

## 0. What is settled

The findings volume (*Fractional Calculus and Partial Differential Equations: Verified Findings*, Part VIII, member m5) proves a complete **mode-by-mode** classification of the linearization of the defocusing cubic space-fractional NLS on the torus $\mathbb T_{2\pi}$ at a plane wave, and lists two open points that this report settles:

* **(OP2) Uniform-in-time $H^s$ boundedness for $\alpha>1$.** *"The mode-by-mode eigenvalues are purely imaginary and semisimple for $\alpha>1$. We did not prove a uniform operator bound for the full linearized propagator on $H^s$ as $t\to\infty$ (though the symbols suggest it)."*
* **(OP4) Focusing sign.** *"Replacing $+|u|^2u$ by $-|u|^2u$ changes the discriminant to $S(S-4A^2)$ and leads to a different ... instability picture; it is not developed here."*

**Answer to (OP2) (Theorem 1–3 below). Link: NO on the whole space, YES on the gauge hyperplane, with exact constants.**

* The $H^s$ operator norm of the linearized propagator has the closed form (Theorem 1)
  $$\|\mathrm e^{tL}\|_{H^s\to H^s}=\max\Big\{A^2|t|+\sqrt{1+A^4t^2},\ \sup_{m\ge1}\Lambda_m(t)\Big\},\qquad
  \Lambda_m(t)=\frac{\sqrt{\Delta_m+4A^4\sin^2\theta_m}+2A^2|\sin\theta_m|}{\sqrt{\Delta_m}},\quad \theta_m=\tfrac{\sqrt{\Delta_m}}{2}t,$$
  with $\Delta_m=S_m(S_m+4A^2)$, $S_m=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha$.
* Consequently $\sup_{t\in\mathbb R}\|\mathrm e^{tL}\|_{H^s\to H^s}=+\infty$ and the growth is **exactly linear**, $\lim_{|t|\to\infty}\|\mathrm e^{tL}\|_{H^s}/(2A^2|t|)=1$ (Theorem 2(i)). The obstruction is precisely the **$m=0$ (phase/gauge) mode**, which is a non-scalar nilpotent Jordan block for *every* $\alpha>0$, $k$, $A>0$ (both signs); its exact block norm is $A^2|t|+\sqrt{1+A^4t^2}$ (Lemma 4).
* On the closed invariant hyperplane $\{\operatorname{Re}\int_0^{2\pi}w\,\mathrm dx=0\}$ — in particular on the subspace of zero-mean perturbations $\{a_0=0\}$ — the propagator **is** uniformly bounded in time, with the **attained sharp constant**
  $$\sup_{t\in\mathbb R,\,m\ge1}\|\mathrm e^{-\mathrm iM_mt}\|=\kappa_1:=\sqrt{1+\frac{4A^2}{S_1}},\qquad S_1=|k+1|^\alpha+|k-1|^\alpha-2|k|^\alpha,$$
  attained exactly at $t=(2j+1)\pi/\sqrt{\Delta_1}$ and at the pair $m=\pm1$ (Theorem 2(ii),(iii), Theorem 3).
* The individual pair blocks satisfy $\sup_t\|\mathrm e^{-\mathrm iM_mt}\|=\kappa_m=\sqrt{1+4A^2/S_m}$, strictly decreasing in $m\ge1$, with the explicit large-$m$ expansion $\kappa_m=1+A^2m^{-\alpha}+O(m^{-2\alpha})$ (Theorem 3).
* On $\mathbb R^d$ (continuum of modes) the pair-sector bound **fails for every $\alpha>1$**: $\kappa(\ell)=\sqrt{1+4A^2/S_{k,\alpha}(\ell)}\to\infty$ as $|\ell|\to0$ (Theorem 4). So (OP2) is a lattice phenomenon of the torus.

**Answer to (OP4), linear level (Theorem 5).** For the focusing sign and $\alpha>1$: the pair blocks have $\Delta_m=S_m(S_m-4A^2)$, so the plane wave is **exponentially unstable** iff $4A^2>S_1$. The unstable modes form the finite set $U=\{m\ge1:S_m<4A^2\}$, each growing at rate $\gamma_m=\frac12\sqrt{S_m(4A^2-S_m)}$, and the exact spectral abscissa is $\Gamma=\max_{m\in U}\gamma_m=\frac12\sqrt{4A^4-\delta^2}$ with $\delta=\min_{m\in U}|S_m-2A^2|$; i.e. the maximum is attained at an unstable mode whose $S_m$ is closest to $2A^2$, which in general is **not** $m=1$ (for $\alpha=2$, $k=1$ one has $S_m=2m^2$, and at $A^2=3$: $\gamma_1=\sqrt5<\gamma_2=\sqrt8$); at $4A^2=S_1$ mode $m=\pm1$ is a Jordan block; for $4A^2<S_1$ all pairs are bounded with $\sup_t\|\mathrm e^{-\mathrm iM_mt}\|=\sqrt{S_m/(S_m-4A^2)}$ and sharp pair-sector constant $\sqrt{S_1/(S_1-4A^2)}$. The critical amplitude for exponential instability is $A_c=\frac12\sqrt{S_1}$. The $m=0$ Jordan block is present for both signs and all parameters, so the full propagator is never uniformly bounded in time. (No *nonlinear* conclusion is claimed.)

Everything is proved from the definitions in §1–§3 and checked numerically (59 deterministic checks, `verify.py`, output ends with `ALL CHECKS PASSED`).

---

## 1. Setting, linearization, block decomposition

### 1.1 The equation and its plane waves

Let $\mathbb T=\mathbb T_{2\pi}=\mathbb R/(2\pi\mathbb Z)$ and $\alpha>0$. For $u\in H^s(\mathbb T)$ with Fourier coefficients $\widehat u_n=\frac1{2\pi}\int_0^{2\pi}u(x)\mathrm e^{-\mathrm inx}\mathrm dx$, $u=\sum_n\widehat u_n\mathrm e^{\mathrm inx}$, let $A_\alpha$ be the nonnegative Fourier multiplier
$$\widehat{A_\alpha u}_n=|n|^\alpha\widehat u_n .$$
Consider the cubic space-fractional NLS on $\mathbb T$ with sign $\sigma\in\{+1,-1\}$,
$$\mathrm i\,\partial_t u=A_\alpha u+\sigma|u|^2u .\tag{1.1}$$
For $k\in\mathbb Z$, $A>0$ put $\omega:=|k|^\alpha+\sigma A^2$. Then
$$u_{k,A}(t,x)=A\,\mathrm e^{\mathrm i(kx-\omega t)}\tag{1.2}$$
is an exact solution of (1.1) (verified in §1.2 below; this is Theorem 2.1 of the volume for $\sigma=+1$).

### 1.2 The rotating frame and the linearized equation

Write $u=\mathrm e^{\mathrm i(kx-\omega t)}\psi$, $\psi=A+w$, so that $w=\sum_{m\in\mathbb Z}a_m(t)\mathrm e^{\mathrm imx}$. Put
$$A_\alpha^{(k)}:=\sum_n|k+n|^\alpha\widehat\psi_n\mathrm e^{\mathrm inx}\qquad(\text{the Fourier multiplier }|k+n|^\alpha).$$
Since $\mathrm i\partial_tu=\mathrm e^{\mathrm i(kx-\omega t)}(\omega\psi+\mathrm i\partial_t\psi)$ and $A_\alpha u+\sigma|u|^2u=\mathrm e^{\mathrm i(kx-\omega t)}(A_\alpha^{(k)}\psi+\sigma|\psi|^2\psi)$, equation (1.1) is equivalent to
$$\mathrm i\,\partial_t\psi=(A_\alpha^{(k)}-\omega)\psi+\sigma|\psi|^2\psi .\tag{1.3}$$
Because $\omega=|k|^\alpha+\sigma A^2$, the constant part vanishes: $(|k|^\alpha-\omega)A+\sigma A^3=(-\sigma A^2)A+\sigma A^3=0$, so $\psi\equiv A$ is an exact solution of (1.3) — this proves (1.2). Expanding $|\psi|^2\psi=(A+w)(A+\bar w)(A+w)=A^3+A^2(2w+\bar w)+Aw^2+2A|w|^2+|w|^2w$, (1.3) becomes
$$\mathrm i\,\partial_tw=\underbrace{\big[(A_\alpha^{(k)}-|k|^\alpha)+\sigma A^2\big]w+\sigma A^2\bar w}_{=:\,Lw}+\sigma\big(Aw^2+2A|w|^2+|w|^2w\big).\tag{1.4}$$
The **linearized operator** $L$ is real-linear (not complex-linear) because of the term $\sigma A^2\bar w$. On Fourier modes, using $\widehat{w}_m=a_m$ and $\widehat{\bar w}_{m}=\overline{a_{-m}}$:
$$\mathrm i\,\dot a_m=\big(|k+m|^\alpha-|k|^\alpha+\sigma A^2\big)a_m+\sigma A^2\,\overline{a_{-m}}\qquad(m\in\mathbb Z),\tag{1.5}$$
which is equation (2.3) of the volume. We record this coefficient
$$c_m:=|k+m|^\alpha-|k|^\alpha+\sigma A^2\in\mathbb R .\tag{1.6}$$
(For $m=0$: $c_0=\sigma A^2$ and (1.5) reads $\mathrm i\dot a_0=2\sigma A^2\operatorname{Re}a_0$.)

### 1.3 Pair coordinates and the $m=0$ mode

For $m\ge1$ introduce the **pair** $(b_m,c_m):=(a_m,\overline{a_{-m}})\in\mathbb C^2$. Then (1.5) applied to $m$ and to $-m$ (and conjugated) gives
$$\mathrm i\,\frac{\mathrm d}{\mathrm dt}\binom{b_m}{c_m}=M_m\binom{b_m}{c_m},\qquad
M_m=\begin{pmatrix}a_m^{}+A^2\sigma & \sigma A^2\\[1mm] -\sigma A^2 & -a_{-m}^{}-A^2\sigma\end{pmatrix}\in M_2(\mathbb R),\tag{1.7}$$
where
$$a_m:=|k+m|^\alpha-|k|^\alpha,\qquad
T_m:=a_m-a_{-m},\qquad
S_m:=a_m+a_{-m}=|k+m|^\alpha+|k-m|^\alpha-2|k|^\alpha .\tag{1.8}$$
$M_m$ is real. Its trace and discriminant are
$$\operatorname{tr}M_m=T_m,\qquad
\Delta_m:=(\operatorname{tr}M_m)^2-4\det M_m=S_m\big(S_m+4\sigma A^2\big),\tag{1.9}$$
and moreover $(2M_m-T_mI)^2=\Delta_m I$ (an identity valid for every real $2\times2$ matrix $M$ with trace $T$ and discriminant $\Delta=T^2-4\det M$; checked symbolically, `verify.py` S1–S3).

The pair coordinates cover the whole perturbation except the constant mode. The **$m=0$ mode** $a_0=:p+\mathrm iq$ obeys, by (1.5),
$$\dot p=0,\qquad \dot q=-2\sigma A^2p,\qquad\text{i.e.}\qquad a_0(t)=p+\mathrm i\,(q-2\sigma A^2pt).\tag{1.10}$$

### 1.4 The $H^s$ norm and the block decomposition

For $s\in\mathbb R$ and $w=\sum_m a_m\mathrm e^{\mathrm imx}$,
$$\|w\|_{H^s(\mathbb T)}^2=\sum_{m\in\mathbb Z}(1+m^2)^s|a_m|^2=|a_0|^2+\sum_{m\ge1}(1+m^2)^s\big(|a_m|^2+|a_{-m}|^2\big)=|a_0|^2+\sum_{m\ge1}(1+m^2)^s\|(b_m,c_m)\|_{\mathbb C^2}^2 .\tag{1.11}$$
The linear flow $\mathrm e^{tL}$ (defined blockwise by (1.7) and (1.10)) preserves the orthogonal (in $H^s$) decomposition $\mathbb C\oplus\bigoplus_{m\ge1}\mathbb C^2$, and the weight $(1+m^2)^s$ is the same on both members of a pair. Hence
$$\|\mathrm e^{tL}\|_{H^s\to H^s}=\max\Big\{\ \|\mathrm e^{tL}\|_{H^s\to H^s}\big|_{\{a_0\}},\ \sup_{m\ge1}\ \|\mathrm e^{-\mathrm iM_mt}\|_{\mathbb C^2\to\mathbb C^2}\Big\},\tag{1.12}$$
the norm on the $m=0$ line being that of the real-linear map (1.10) computed in Lemma 4, and $\mathrm e^{-\mathrm iM_mt}$ being the matrix exponential of (1.7) (because $\dot v=-\mathrm iM_mv$).

Note also the invariant subspaces: $\{a_0=0\}$ is invariant by (1.10), and $p=\operatorname{Re}a_0=\frac1{2\pi}\operatorname{Re}\int_0^{2\pi}w\,\mathrm dx$ is conserved, so $\{\operatorname{Re}a_0=0\}=\{\operatorname{Re}\int w=0\}$ is invariant as well, with $a_0$ constant on it.

*Boundedness of $\mathrm e^{tL}$ on $H^s$ for fixed $t$ (needed to speak of an operator norm).* For $\alpha>1$, Lemma 1 gives $S_m\ge S_1>0$, so by (1.7), (1.9) and Lemma 2 the pair norms satisfy $\|\mathrm e^{-\mathrm iM_mt}\|\le\kappa_1<\infty$ uniformly in $m$; together with Lemma 4 this shows that the blockwise definition of $\mathrm e^{tL}$ yields, for every fixed $t$, a bounded operator on $H^s(\mathbb T)$, equal to the classical solution operator of the linearized equation (1.4). (The generator $L$ itself is unbounded on $H^s$ — its symbol grows like $|m|^\alpha$ — which is why the analysis is done on the block exponentials $\mathrm e^{-\mathrm iM_mt}$ rather than on $L$.)

---

## 2. Four lemmas

### Lemma 1 (order properties of $S_m$ for $\alpha>1$)

Let $\alpha>1$ and $k\in\mathbb Z$. Then $S_0=0$ and $S_m>0$ for all $m\neq0$; moreover $m\mapsto S_m$ is **strictly increasing** on $m\in\{0,1,2,\dots\}$, and $S_m\to+\infty$.

**Proof.** Let $f(x)=|x|^\alpha$. Since $\alpha>1$, $f$ is strictly convex, so for $m\neq0$ the midpoint strict inequality gives $S_m=f(k+m)+f(k-m)-2f(k)>0$. Symmetry $k\mapsto-k$ lets us assume $k\ge0$. Set $g(t)=|k+t|^\alpha+|k-t|^\alpha-2|k|^\alpha$, $t\ge0$. If $t\ge k$ then $g(t)=(t+k)^\alpha+(t-k)^\alpha-2k^\alpha$ is strictly increasing. If $0<t<k$ then $g'(t)=\alpha\big[(k+t)^{\alpha-1}-(k-t)^{\alpha-1}\big]>0$ because $\alpha-1>0$ and $k+t>k-t\ge0$. So $g$ is strictly increasing on $[0,\infty)$, hence $(S_m)_{m\ge0}$ is strictly increasing, and $S_m\ge S_1>0$ for $m\ge1$, with $S_m\sim 2m^\alpha\to\infty$. $\square$

### Lemma 2 (exact $2\times2$ exponential and its operator norm)

Let $M\in M_2(\mathbb R)$, $T=\operatorname{tr}M$, and assume $\Delta:=T^2-4\det M>0$. Put $K:=(2M-TI)/\sqrt\Delta$. Then $K^2=I$, $M=\frac T2I+\frac{\sqrt\Delta}{2}K$, and for all $t\in\mathbb R$
$$\mathrm e^{-\mathrm iMt}=\mathrm e^{-\mathrm iTt/2}\big(\cos\theta\, I-\mathrm i\sin\theta\,K\big),\qquad \theta=\frac{\sqrt\Delta}{2}\,t .\tag{2.1}$$
Moreover, if $\beta:=K_{12}$, then $K=\begin{pmatrix}\alpha&\beta\\-\beta&-\alpha\end{pmatrix}$ with $\alpha^2-\beta^2=1$, and for every $\theta\in\mathbb R$
$$\|\cos\theta\, I-\mathrm i\sin\theta\,K\|_{\mathbb C^2\to\mathbb C^2}=|\beta\sin\theta|+\sqrt{1+\beta^2\sin^2\theta}.\tag{2.2}$$
Consequently
$$\sup_{t\in\mathbb R}\|\mathrm e^{-\mathrm iMt}\|_{\mathbb C^2\to\mathbb C^2}=|\beta|+\sqrt{1+\beta^2},\qquad\text{attained iff }|\sin\theta|=1.\tag{2.3}$$

**Proof.** $2M-TI$ is real, traceless, and $(2M-TI)^2=\Delta I$ (Cayley–Hamilton for a traceless $2\times2$ matrix), so $K^2=I$ and $M=\frac T2I+\frac{\sqrt\Delta}{2}K$. Since $(\mathrm iK)^2=-I$, the Taylor series gives $\mathrm e^{-\mathrm i\theta K}=\cos\theta\,I-\mathrm i\sin\theta\,K$, hence (2.1) (the scalar factor $\mathrm e^{-\mathrm iTt/2}$ is unimodular).

Write $K=\begin{pmatrix}p&q\\r&-p\end{pmatrix}$ (real and traceless). Then $K^2=(p^2+qr)I$, so $p^2+qr=1$. Since $\beta:=K_{12}=2M_{12}/\sqrt\Delta=2\sigma A^2/\sqrt\Delta\neq0$ for the matrices (1.7) with $A>0$, we get $r=(1-p^2)/q=-\beta$; setting $\alpha:=p$ gives $K=\begin{pmatrix}\alpha&\beta\\-\beta&-\alpha\end{pmatrix}$ with $\alpha^2-\beta^2=1$. (In general, if $q=0$ then $K^2=I$ forces $r=0$ and $p=\pm1$, which is the same form with $\beta=0$, $\alpha=\pm1$; then (2.2) reads $1=1$.)

For $N(\theta):=\cos\theta I-\mathrm i\sin\theta K$, using $K^*=K^{\mathsf T}$, $K^*K=\begin{pmatrix}\alpha^2+\beta^2&2\alpha\beta\\2\alpha\beta&\alpha^2+\beta^2\end{pmatrix}$ and $K^*-K=\begin{pmatrix}0&-2\beta\\2\beta&0\end{pmatrix}$, a direct computation gives
$$N(\theta)^*N(\theta)=\begin{pmatrix}c^2+(\alpha^2+\beta^2)s^2 & 2\alpha\beta s^2-2\mathrm i\beta sc\\ 2\alpha\beta s^2+2\mathrm i\beta sc & c^2+(\alpha^2+\beta^2)s^2\end{pmatrix},\quad c=\cos\theta,\ s=\sin\theta.$$
Its two eigenvalues are
$$c^2+(\alpha^2+\beta^2)s^2\ \pm\ 2|\beta s|\sqrt{\alpha^2s^2+c^2}.$$
(Sum $=2c^2+2(\alpha^2+\beta^2)s^2$, product $=(c^2+(\alpha^2+\beta^2)s^2)^2-4\beta^2s^2(\alpha^2s^2+c^2)=(c^2+s^2(\alpha^2-\beta^2))^2=1$; verified symbolically S6–S7.) Using $\alpha^2=1+\beta^2$ and $c^2=1-s^2$ we get $\alpha^2s^2+c^2=1+\beta^2s^2$ and $c^2+(\alpha^2+\beta^2)s^2=1+2\beta^2s^2$, so
$$\|N(\theta)\|^2=1+2\beta^2s^2+2|\beta s|\sqrt{1+\beta^2s^2}=\big(|\beta s|+\sqrt{1+\beta^2s^2}\big)^2,$$
which is (2.2). The function $s\mapsto|\beta|s+\sqrt{1+\beta^2s^2}$ is nondecreasing on $[0,1]$ (derivative $|\beta|+\beta^2s/\sqrt{1+\beta^2s^2}\ge0$; strictly positive for $\beta\neq0$, $s>0$), hence (2.3). $\square$

### Lemma 3 (two algebraic collapses)

(i) For $S>0$, $A>0$:
$$\frac{2A^2}{\sqrt{S(S+4A^2)}}+\sqrt{1+\frac{4A^4}{S(S+4A^2)}}=\sqrt{1+\frac{4A^2}{S}}=\sqrt{\frac{S+4A^2}{S}}.\tag{2.4}$$
(ii) For $S>4A^2>0$:
$$\frac{2A^2}{\sqrt{S(S-4A^2)}}+\sqrt{1+\frac{4A^4}{S(S-4A^2)}}=\sqrt{\frac{S}{S-4A^2}}.\tag{2.5}$$

**Proof.** (i) $S(S+4A^2)+4A^4=(S+2A^2)^2$ with $S+2A^2>0$, so the left side equals $\big(2A^2+S+2A^2\big)/\sqrt{S(S+4A^2)}=(S+4A^2)/\sqrt{S(S+4A^2)}=\sqrt{(S+4A^2)/S}$. (ii) $S(S-4A^2)+4A^4=(S-2A^2)^2$ with $S-2A^2>0$ (as $S>4A^2$), so the left side is $\big(2A^2+S-2A^2\big)/\sqrt{S(S-4A^2)}=S/\sqrt{S(S-4A^2)}=\sqrt{S/(S-4A^2)}$. $\square$

### Lemma 4 (the $m=0$ block: exact norm)

Let $\alpha>0$, $k\in\mathbb Z$, $A>0$, $\sigma\in\{+1,-1\}$, $t\in\mathbb R$. The map $a_0(0)\mapsto a_0(t)$ defined by (1.10) is real-linear on $\mathbb C$ with operator norm
$$\|\text{$m=0$ block at time $t$}\|=A^2|t|+\sqrt{1+A^4t^2}.\tag{2.6}$$
Equivalently, in the pair coordinates $(b_0,c_0)=(a_0,\bar a_0)$ of (1.7), $M_0=\sigma A^2\begin{pmatrix}1&1\\-1&-1\end{pmatrix}$ is a non-scalar nilpotent matrix ($M_0^2=0$) for **every** $\alpha>0$, $k$, $A>0$, $\sigma$; the constant mode is a Jordan block of the linearized flow.

**Proof.** By (1.10), with $a_0(0)=p+\mathrm iq$ and $p^2+q^2=1$, $|a_0(t)|^2=p^2+(q-2\sigma A^2pt)^2=(p,q)\,G\,(p,q)^{\mathsf T}$ with $G=\begin{pmatrix}1+4A^4t^2&-2\sigma A^2t\\-2\sigma A^2t&1\end{pmatrix}$. Since $\operatorname{tr}G=2+4A^4t^2$ and $\det G=1$, the eigenvalues of $G$ are $1+2A^4t^2\pm 2A^2|t|\sqrt{1+A^4t^2}=\big(A^2|t|\pm\sqrt{1+A^4t^2}\big)^2$, and the larger one is $(A^2|t|+\sqrt{1+A^4t^2})^2$. Taking the square root gives (2.6). For the matrix statement, put $m=0$ in (1.7) (where now $b_0=a_0$, $c_0=\overline{a_{-0}}=\bar a_0$, and the coefficient $|k+0|^\alpha-|k|^\alpha$ vanishes): $M_0=\sigma A^2\begin{pmatrix}1&1\\-1&-1\end{pmatrix}$, so $M_0^2=(\sigma A^2)^2\begin{pmatrix}1&1\\-1&-1\end{pmatrix}^2=0$ and $M_0\neq0$; thus $\mathrm e^{-\mathrm iM_0t}=I-\mathrm iM_0t$ and the $m=0$ mode is a Jordan block. (Its $\mathbb C^2$ operator norm is again $A^2|t|+\sqrt{1+A^4t^2}$, consistent with (2.6).) $\square$

---

## 3. Main theorems

Throughout, $\alpha>1$, $k\in\mathbb Z$, $A>0$, $s\in\mathbb R$, $t\in\mathbb R$, $\sigma=+1$ (defocusing) unless stated otherwise, and $S_m,T_m,\Delta_m$ are as in (1.8)–(1.9), so $\Delta_m=S_m(S_m+4A^2)>0$ for $m\neq0$ by Lemma 1. Define for $m\ge1$
$$\beta_m:=\frac{2A^2}{\sqrt{\Delta_m}},\qquad \theta_m:=\frac{\sqrt{\Delta_m}}{2}\,t,\qquad
\Lambda_m(t):=|\beta_m\sin\theta_m|+\sqrt{1+\beta_m^2\sin^2\theta_m}
=\frac{\sqrt{\Delta_m+4A^4\sin^2\theta_m}+2A^2|\sin\theta_m|}{\sqrt{\Delta_m}}.\tag{3.1}$$

### Theorem 1 (exact $H^s$ operator norm of the linearized propagator at each time)

For all $\alpha>1$, $k\in\mathbb Z$, $A>0$, $s\in\mathbb R$ and $t\in\mathbb R$,
$$\boxed{\ \|\mathrm e^{tL}\|_{H^s(\mathbb T)\to H^s(\mathbb T)}=\max\Big\{A^2|t|+\sqrt{1+A^4t^2},\ \sup_{m\ge1}\Lambda_m(t)\Big\}. \ }\tag{3.2}$$

**Proof.** By (1.12) and the block-diagonality, the operator norm is the maximum of the $m=0$ block norm and of $\sup_{m\ge1}\|\mathrm e^{-\mathrm iM_mt}\|$. By Lemma 4 the $m=0$ block norm is $A^2|t|+\sqrt{1+A^4t^2}$. For $m\ge1$, $M_m$ is real with discriminant $\Delta_m>0$, so Lemma 2 applies, with $\beta=K_{12}=2\sigma A^2/\sqrt{\Delta_m}=\beta_m$; hence $\|\mathrm e^{-\mathrm iM_mt}\|=\Lambda_m(t)$. $\square$

### Theorem 2 (resolution of (OP2): the propagator is not uniformly bounded in time; exact growth; sharp bound on the gauge hyperplane)

Let $\alpha>1$, $k\in\mathbb Z$, $A>0$, $s\in\mathbb R$. Then:

**(i) No uniform-in-time $H^s$ bound on the full space.**
$$\sup_{t\in\mathbb R}\|\mathrm e^{tL}\|_{H^s\to H^s}=+\infty,\qquad
\|\mathrm e^{tL}\|_{H^s\to H^s}\ge 1+A^2|t|,\qquad
\lim_{|t|\to\infty}\frac{\|\mathrm e^{tL}\|_{H^s\to H^s}}{2A^2|t|}=1.\tag{3.3}$$

**(ii) Sharp pair-sector and restricted bounds.** Define
$$\kappa_m:=\sqrt{1+\frac{4A^2}{S_m}}\quad(m\ge1),\qquad \kappa_1=\sqrt{1+\frac{4A^2}{|k+1|^\alpha+|k-1|^\alpha-2|k|^\alpha}}>1 .\tag{3.4}$$
Then for every $m\ge1$,
$$\sup_{t\in\mathbb R}\|\mathrm e^{-\mathrm iM_mt}\|=\kappa_m,\qquad\text{attained iff } t=(2j+1)\frac{\pi}{\sqrt{\Delta_m}},\ j\in\mathbb Z,\tag{3.5}$$
and $\kappa_{m+1}<\kappa_m$. Hence the pair sector and the invariant hyperplane $\{\operatorname{Re}a_0=0\}=\{\operatorname{Re}\int_0^{2\pi}w\,\mathrm dx=0\}$ obey
$$\sup_{t\in\mathbb R}\ \sup_{m\ge1}\ \|\mathrm e^{-\mathrm iM_mt}\|=\sup_{t\in\mathbb R}\ \|\mathrm e^{tL}\|_{H^s\to H^s}\Big|_{\{\operatorname{Re}a_0=0\}}=\kappa_1,\tag{3.6}$$
attained at the pair $m=\pm1$ and at $t=(2j+1)\pi/\sqrt{\Delta_1}$; the same is true on $\{a_0=0\}$.

**(iii) The obstruction is exactly the $m=0$ Jordan block.** By (3.2), removing the $m=0$ mode replaces the first argument $A^2|t|+\sqrt{1+A^4t^2}$ by $0$, after which the norm is bounded by $\kappa_1$ for all $t$ and (by (3.6)) attains $\kappa_1$. For every $\alpha>0$, $k$, $A>0$ and both signs the $m=0$ block is non-diagonalizable ($M_0^2=0$, $M_0\neq0$, Lemma 4).

**Proof.** (i) By (3.2) and $\Lambda_m(t)\le\kappa_m\le\kappa_1$, the norm equals $\max\{A^2|t|+\sqrt{1+A^4t^2},\sigma(t)\}$ with $\sigma(t)\le\kappa_1<\infty$. Since $A^2|t|+\sqrt{1+A^4t^2}\ge 1+A^2|t|\to\infty$ and $A^2|t|+\sqrt{1+A^4t^2}=2A^2|t|+\frac{1}{2A^2|t|}+O(|t|^{-3})$ for $|t|\to\infty$ (from $\sqrt{1+\varepsilon}=1+\varepsilon/2+O(\varepsilon^2)$ with $\varepsilon=A^{-4}t^{-2}$), (3.3) follows.

(ii) By Lemma 2 and (3.1), $\sup_t\|\mathrm e^{-\mathrm iM_mt}\|=|\beta_m|+\sqrt{1+\beta_m^2}$, attained iff $|\sin\theta_m|=1$, i.e. $\theta_m\in\frac{\pi}{2}+\pi\mathbb Z$, i.e. $t\in(2\mathbb Z+1)\pi/\sqrt{\Delta_m}$. By Lemma 3(i) this equals $\sqrt{1+4A^2/S_m}=\kappa_m$. By Lemma 1, $S_m$ increases strictly, so $\kappa_m$ decreases strictly. On $\{a_0=0\}$ the $m=0$ block is absent and (1.12) gives $\sup_t=\sup_{t,m}\Lambda_m(t)=\sup_m\kappa_m=\kappa_1$. On $\{\operatorname{Re}a_0=0\}$ the $m=0$ block is the identity by (1.10) (norm $1\le\kappa_1$), so the same conclusion holds. (iii) is Lemma 4. $\square$

### Theorem 3 (mode monotonicity and asymptotics)

Let $\alpha>1$, $k\in\mathbb Z$, $A>0$. For $m\ge1$:
$$\kappa_m=\sqrt{1+\frac{4A^2}{S_m}}=1+\frac{A^2}{m^\alpha}+O\big(m^{-2\alpha}\big)\qquad(m\to\infty),\tag{3.7}$$
more precisely
$$S_m=2m^\alpha+\alpha(\alpha-1)k^2m^{\alpha-2}-2|k|^\alpha+O(m^{\alpha-4}),\tag{3.8}$$
$$\kappa_m=1+A^2m^{-\alpha}+\Big(A^2|k|^\alpha-\frac{A^4}{2}\Big)m^{-2\alpha}-\frac{A^2\alpha(\alpha-1)k^2}{2}\,m^{-\alpha-2}+o\big(m^{-2\alpha}+m^{-\alpha-2}\big).\tag{3.9}$$

**Proof.** (3.8): for $m>|k|$ the binomial series gives $(m\pm k)^\alpha=m^\alpha\sum_{j\ge0}\binom{\alpha}{j}(\pm k/m)^j$; adding, the odd terms cancel and $\binom{\alpha}{2}=\alpha(\alpha-1)/2$, so $S_m=2m^\alpha+2\binom{\alpha}{2}k^2m^{\alpha-2}+O(m^{\alpha-4})-2|k|^\alpha$.

(3.9): put $t:=A^2/S_m$. Then $\kappa_m=\sqrt{1+4t}=1+2t-2t^2+O(t^3)$ (from $\sqrt{1+x}=1+\frac x2-\frac{x^2}8+O(x^3)$). Now (3.8) gives
$$S_m=2m^\alpha\Big(1+\tfrac{\alpha(\alpha-1)k^2}{2}m^{-2}-|k|^\alpha m^{-\alpha}+O(m^{-4})\Big),$$
so $2t=\frac{2A^2}{S_m}=A^2m^{-\alpha}-A^2\frac{\alpha(\alpha-1)k^2}{2}m^{-\alpha-2}+A^2|k|^\alpha m^{-2\alpha}+O(m^{-3\alpha}\vee m^{-\alpha-4})$, and $2t^2=\frac{2A^4}{S_m^2}=\frac{A^4}{2}m^{-2\alpha}+O(m^{-3\alpha})$. Summing gives (3.9) (the $O(t^3)$ term is $O(m^{-3\alpha})$ and is absorbed). $\square$

### Corollary 3.1 (two completely explicit cases)

* Carrier $k=\pm1$: $S_1=2^\alpha-2$, so $\kappa_1=\sqrt{1+\dfrac{4A^2}{2^\alpha-2}}$.
* Carrier $k=0$: $S_m=2m^\alpha$, so $\kappa_m=\sqrt{1+2A^2m^{-\alpha}}$, $\ \kappa_1=\sqrt{1+2A^2}$.

### Theorem 4 (Euclidean contrast: the uniform bound fails for every $\alpha>1$ on $\mathbb R^d$)

Let $d\ge1$, $\alpha>1$, $k\in\mathbb R^d$, $A>0$ (defocusing sign), and for $\ell\in\mathbb R^d\setminus\{0\}$ put
$$S_{k,\alpha}(\ell):=|k+\ell|^\alpha+|k-\ell|^\alpha-2|k|^\alpha>0,\quad \Delta_{k,\alpha}(\ell):=S_{k,\alpha}(\ell)\big(S_{k,\alpha}(\ell)+4A^2\big).$$
Then each pair block obeys $\sup_t\|\mathrm e^{-\mathrm iM_\ell t}\|=\sqrt{1+4A^2/S_{k,\alpha}(\ell)}$, and
$$\sup_{\ell\neq0}\ \sup_{t\in\mathbb R}\|\mathrm e^{-\mathrm iM_\ell t}\|=+\infty .\tag{3.10}$$
Quantitatively, as $|\ell|\to0$:
* if $k\neq0$: $S_{k,\alpha}(\ell)=\alpha|k|^{\alpha-2}|\ell|^2\big(1+(\alpha-2)\cos^2\varphi\big)+O(|\ell|^3)$ where $\varphi=\angle(\ell,k)$, hence
  $$\sup_t\|\mathrm e^{-\mathrm iM_\ell t}\|\ \sim\ \frac{2A}{|\ell|\sqrt{\alpha|k|^{\alpha-2}\big(1+(\alpha-2)\cos^2\varphi\big)}}\ \to\infty;$$
* if $k=0$: $S_{0,\alpha}(\ell)=2|\ell|^\alpha$, hence $\sup_t\|\mathrm e^{-\mathrm iM_\ell t}\|=\sqrt{1+2A^2|\ell|^{-\alpha}}\to\infty$.

**Proof.** $\ell\mapsto|k+\ell|^\alpha+|k-\ell|^\alpha-2|k|^\alpha$ is strictly positive by strict convexity of $|\cdot|^\alpha$ (as $\ell\neq0$), so Lemma 2 applies with the same algebra as in Theorem 1–2 and gives the bound $\sqrt{1+4A^2/S}$. Since $f(y)=|y|^\alpha$ is $C^\infty$ on $\mathbb R^d\setminus\{0\}$, the second-order Taylor expansion $S_{k,\alpha}(\ell)=\langle D^2f(k)\ell,\ell\rangle+O(|\ell|^3)$ (for $k\neq0$) with $D^2f(k)=\alpha|k|^{\alpha-2}I+\alpha(\alpha-2)|k|^{\alpha-4}kk^{\mathsf T}$ gives the stated expansion, and $\sqrt{1+4A^2/S}\sim 2A/\sqrt{S}\to\infty$. For $k=0$, $S_{0,\alpha}(\ell)=2|\ell|^\alpha$. $\square$

**Remark.** On the torus $S_m\ge S_1>0$ (Lemma 1) gives a uniform gap and hence (3.6); on $\mathbb R^d$ the continuum reaches $S\to0$, the block conditioning degenerates and no uniform bound exists. Thus "$\alpha>1$ implies a uniform-in-time $H^s$ bound" is a lattice phenomenon.

### Theorem 5 (focusing sign $\sigma=-1$: linear threshold even for $\alpha>1$)

Let $\alpha>1$, $k\in\mathbb Z$, $A>0$, $\sigma=-1$. Then $\Delta_m=S_m(S_m-4A^2)$, and:

**(a)** If $4A^2>S_1$: the plane wave is **linearly exponentially unstable**. Let $U:=\{m\ge1:S_m<4A^2\}$; since $S_m$ is strictly increasing with $S_m\to\infty$ (Lemma 1), $U=\{1,\dots,m_{\max}\}$ is a finite initial segment, and $U\neq\varnothing$ iff $4A^2>S_1$. For every $m\in U$ the eigenvalues of $M_m$ are $\mu_\pm=\frac{T_m}{2}\pm\frac{\mathrm i}{2}\sqrt{-\Delta_m}$, so the time eigenvalues $-\mathrm i\mu_\pm$ have real parts $\pm\gamma_m$ with
$$\gamma_m=\frac12\sqrt{S_m(4A^2-S_m)}>0 .$$
The exact spectral abscissa of the pair sector is
$$\Gamma:=\max_{m\in U}\gamma_m=\frac12\sqrt{4A^4-\delta^2},\qquad \delta:=\min_{m\in U}|S_m-2A^2|,$$
i.e. the maximal rate is attained at an unstable mode $m_*\in U$ with $|S_{m_*}-2A^2|=\delta$ (a mode whose curvature $S_m$ is closest to $2A^2$). In general $m_*$ is **neither** $m=1$ **nor** the largest unstable mode: for $\alpha=2$, $k=1$ (so $S_m=2m^2$) and $A^2=3$ ($4A^2=12$) one has $U=\{1,2\}$, $\gamma_1=\frac12\sqrt{2\cdot10}=\sqrt5\approx2.2361<\gamma_2=\frac12\sqrt{8\cdot4}=\sqrt8\approx2.8284=\Gamma$; for $\alpha=2$, $k=1$, $A^2=10$ ($U=\{1,2,3,4\}$) the maximum is attained at $m=3$ ($\gamma_3=\frac12\sqrt{18\cdot22}\approx9.9499$, versus $\gamma_4=8$ and $\gamma_1\approx4.3589$). The mode $m=\pm1$ is merely the *first* unstable mode; it determines the *threshold*: instability holds iff $4A^2>S_1$.
**(b)** If $4A^2=S_1$: $\Delta_1=0$ and $M_1$ is a non-scalar Jordan block ($M_1-\frac{T_1}{2}I$ is nilpotent and nonzero), giving linear growth at mode $m=\pm1$.
**(c)** If $4A^2<S_1$: all pairs have $\Delta_m\ge\Delta_1>0$, and
$$\sup_{t\in\mathbb R}\|\mathrm e^{-\mathrm iM_mt}\|=\kappa_m^-:=\sqrt{\frac{S_m}{S_m-4A^2}},\qquad\sup_{t}\sup_{m\ge1}\|\mathrm e^{-\mathrm iM_mt}\|=\kappa_1^-=\sqrt{\frac{S_1}{S_1-4A^2}}$$
(the last constant attained at $m=\pm1$, $t=(2j+1)\pi/\sqrt{\Delta_1}$), and $\kappa_m^-$ is strictly decreasing in $m$.
**(d)** In all three cases the $m=0$ block is a Jordan block with exact norm $A^2|t|+\sqrt{1+A^4t^2}$ (Lemma 4 with $\sigma=-1$), so the full linearized propagator is never uniformly bounded in time. The exact linear amplitude threshold for exponential instability is $A_c=\frac12\sqrt{S_1}$.

**Proof.** (1.9) with $\sigma=-1$ gives $\Delta_m=S_m(S_m-4A^2)$. For $\Delta_m<0$ the eigenvalues of $M_m$ are $\frac{T_m}{2}\pm\frac{\mathrm i}{2}\sqrt{-\Delta_m}$ (characteristic polynomial $\mu^2-T_m\mu+\det M_m$), and the factor $\mathrm e^{-\mathrm i\mu_\pm t}$ has modulus $\mathrm e^{\mp\sqrt{-\Delta_m}t/2}$; moreover $\gamma_m=\frac12\sqrt{-\Delta_m}=\frac12\sqrt{S_m(4A^2-S_m)}$ and
$$\gamma(S)^2=\frac14 S(4A^2-S)=\frac14\big(4A^4-(S-2A^2)^2\big)$$
is maximal exactly when $|S-2A^2|$ is minimal; since $m\mapsto S_m$ is strictly increasing (Lemma 1), $\max_{m\in U}\gamma_m=\frac12\sqrt{4A^4-\delta^2}$ with $\delta=\min_{m\in U}|S_m-2A^2|$. (Note that $\gamma(S)$ increases on $(0,2A^2]$ and decreases on $[2A^2,4A^2)$, so the maximiser need not be the smallest nor the largest element of $U$; both examples quoted in (a) are checked numerically in `verify.py`, 7g–7k.) This is (a). For $4A^2=S_1$: $\Delta_m>0$ for $m\ge2$ by Lemma 1 and $\Delta_1=0$; then $N:=M_1-\frac{T_1}{2}I\neq0$ (its $(1,2)$-entry is $-\sigma A^2=A^2\neq0$) satisfies $N^2=-\frac{\Delta_1}{4}I=0$; this is (b). For (c): for $S_m>4A^2$ Lemma 2 gives $\sup_t=|\beta_m|+\sqrt{1+\beta_m^2}$ with $|\beta_m|=2A^2/\sqrt{S_m(S_m-4A^2)}$, which equals $\sqrt{S_m/(S_m-4A^2)}$ by Lemma 3(ii); $S_m\mapsto S_m/(S_m-4A^2)=1/(1-4A^2/S_m)$ is increasing while $S_m>4A^2$, so $\kappa_m^-$ decreases in $m$; (d) is Lemma 4. $\square$

---

## 4. Remarks on the relation to the volume and to (OP2), (OP4)

1. **Precise reading of Theorem 2.4(i) of the volume (Part VIII, m5).** That theorem says: for $1<\alpha\le2$ and every $m\neq0$, $S_m>0$, $\Delta_m>0$, $M_m$ is diagonalizable and every *Fourier mode* is a bounded oscillation; "the plane wave is linearly spectrally stable". Our Theorem 1 and Lemma 4 show that this must be read as "every mode $m\neq0$ is bounded": the constant mode $m=0$ satisfies the same linearized equation (1.5) and is a non-diagonalizable Jordan block for every $\alpha>0$, $A>0$. Hence the *full* linearized flow grows linearly. If the constant mode is counted among the "Fourier pairs" of the volume's stability definition (it is part of (2.3)), then the plane wave is not linearly spectrally stable for any $\alpha$; the precise statement is "all nontrivial pairs $m\ge1$ are bounded, with the sharp constant $\kappa_1=\sqrt{1+4A^2/S_1}$".
2. **(OP2) is settled with a negative answer on the full space and a positive sharp answer on the codimension-one invariant hyperplane.** No nonlinear statement is claimed here (see the volume's open point (1)); but any nonlinear stability analysis must first project out the two-dimensional generalized kernel generated by the $U(1)$ symmetry (phase) and amplitude modulation.
3. **(OP4), linear level.** Theorem 5 shows that for the focusing sign the convexity $\alpha>1$ no longer excludes instability: $4A^2>S_1$ gives exponential growth at an explicit rate. The two signs are thus sharply separated at $\alpha>1$ (defocusing: all $\kappa_m<\infty$; focusing: unstable above $A_c$).
4. **Sharpness.** Every constant in Theorems 1–3 and 5 is attained: the extremal time is $t=(2j+1)\pi/\sqrt{\Delta_m}$ (where $|\sin\theta_m|=1$), and the extremal pair is $m=\pm1$ by monotonicity of $S_m$. The extremal initial datum for a pair block is the top singular vector of $\cos\theta\,I-\mathrm i\sin\theta K$ at $\theta=\pi/2$, i.e. a singular vector of $K$ with singular value $\alpha+|\beta|$; for $m=0$ it is the top eigenvector of $G$ in Lemma 4.
5. **No literature-priority claim** is made; the volume itself states that no external priority audit was performed.

---

## 5. Imported facts (all elementary, identified)

| label | fact | where used |
|---|---|---|
| F1 | Fourier representation on $\mathbb T_{2\pi}$; $H^s(\mathbb T)$ norm as in (1.11); the multiplier $A_\alpha$ | §1 |
| F2 | Linearization of (1.1) about the plane wave (1.2) in the rotating frame: equations (1.4)–(1.7). This reproduces eqs. (2.3)–(2.5) of the volume (member m5, Part VIII); re-derived in §1.2 for self-containedness | §1.2–1.3 |
| F3 | Orthogonal direct sums: for a block-diagonal operator on a Hilbert space the operator norm equals the supremum of the block norms | (1.12) |
| F4 | Cayley–Hamilton in $M_2(\mathbb R)$: for traceless $N$, $N^2=(\frac12\mathrm{tr}N^2)I=(-\det N)I$ | Lemma 2 |
| F5 | Taylor series of the exponential: $(\mathrm iK)^2=-I\Rightarrow \mathrm e^{-\mathrm i\theta K}=\cos\theta I-\mathrm i\sin\theta K$ | Lemma 2 |
| F6 | Elementary linear algebra of real $2\times2$ matrices: eigenvalues $\frac{T}{2}\pm\frac12\sqrt{T^2-4\det}$; nilpotent Jordan structure when $\Delta=0$ | Lemma 2, Lemma 4, Thm 5 |
| F7 | Binomial series of $(m\pm k)^\alpha$ for $m>|k|$; $\sqrt{1+x}=1+x/2-x^2/8+O(x^3)$; second-order Taylor expansion of $|y|^\alpha$ | Theorem 3, Theorem 4 |
| F8 | Strict convexity of $y\mapsto|y|^\alpha$ for $\alpha>1$ | Lemma 1, Theorem 4 |
| F9 | The open points (2) and (4) of Part VIII of the volume | §0, §4 |

All nine items are standard; everything else (Lemmas 1–4, Theorems 1–5, Corollary 3.1) is proved in this report.

---

## 6. Numerical verification (`verify.py`, `verify_output.txt`)

`verify.py` runs 59 checks, deterministic (fixed parameters, fixed grids, no randomness), and ends with `ALL CHECKS PASSED`. Groups:

1. **Symbolic algebra (sympy, S1–S12).** $\operatorname{tr}M_m=T_m$; $T_m^2-4\det M_m=S_m(S_m+4\sigma A^2)$; $(2M_m-T_mI)^2=\Delta_mI$; $K^2=(\alpha^2-\beta^2)I$ with $\alpha^2-\beta^2=1$ on the locus; $N^*N$ trace/determinant; eigenvalues of $N^*N$ equal $(\sqrt{1+b^2s^2}\pm bs)^2$; monotonicity in $s$; supremum at $s=1$; the two collapses of Lemma 3.
2. **Block exponential norms (numpy/scipy `expm`).** For $( \alpha,k,A)\in\{(1.2,0,0.8),(1.5,2,0.7),(2.0,1,1.1),(3.0,3,0.35)\}$ and $m\in\{1,2,3,5,10\}$: $\|\mathrm e^{-\mathrm iM_mt}\|=\Lambda_m(t)$ to $3.8\times10^{-15}$ on a 65-point grid; the supremum over the grid never exceeds $\kappa_m$; the value at $t^*=\pi/\sqrt{\Delta_m}$ equals $\kappa_m=\sqrt{1+4A^2/S_m}$ to $10^{-10}$ relative.
3. **$m=0$ block.** $\|\text{block}\|=A^2|t|+\sqrt{1+A^4t^2}$ to $4\times10^{-15}$, both signs; the ratio to $2A^2|t|$ tends to $1$.
4. **Full finite-mode propagator, assembled independently from the ODE** (real-linear system in $x_m=\operatorname{Re}a_m$, $y_m=\operatorname{Im}a_m$, weighted by $(1+m^2)^s$): the $H^s$ norm of $\mathrm e^{tL}$ equals the right-hand side of (3.2) to $10^{-15}$ relative for $M=12$, 4 parameter sets, 6 times, 4 values of $s$; along $t=20,50,200$ the ratio $\|\mathrm e^{tL}\|/(2A^2t)\to1$; on $\{a_0=0\}$ the supremum equals $\kappa_1$.
5. **Monotonicity and large-$m$ asymptotics.** $S_m$ strictly increasing and $\kappa_m$ strictly decreasing for $m<40$; (3.8) to $10^{-14}$ relative at $m=4000$; (3.9) verified in 90-digit arithmetic at $m=2^{20}$ for four parameter sets (the remainder agrees with the two explicit correction terms to better than $10^{-4}$ relative).
6. **Euclidean contrast.** The $d=1$ and $d=2$ expansions of Theorem 4 to $10^{-6}$ relative, and the $k=0$ case to $10^{-12}$.
7. **Focusing sign.** $\Delta_m=S_m(S_m-4A^2)$; stable regime: block formula and $\kappa_m^-=\sqrt{S_m/(S_m-4A^2)}$ to $3\times10^{-15}$, full truncation to $4\times10^{-16}$; unstable regime: $\log(\|\mathrm e^{-\mathrm iM_m 2t}\|/\|\mathrm e^{-\mathrm iM_m t}\|)/t=\gamma_m$ to $10^{-10}$; at $4A^2=S_1$: $\Delta_1=0$ and $M_1$ is a non-scalar Jordan block; $m=0$ norm formula. **Multi-mode unstable regime (7g–7k):** the identity $\gamma(S)^2=(4A^4-(S-2A^2)^2)/4$; the counterexample $\alpha=2,k=1,A^2=3$ with $U=\{1,2\}$ and $\gamma_1=\sqrt5<\gamma_2=\sqrt8$, both growth rates confirmed numerically from `expm` (2.23607 and 2.82843); the sharp spectral abscissa $\max_{m\in U}\gamma_m=\frac12\sqrt{4A^4-\delta^2}$, $\delta=\min_{m\in U}|S_m-2A^2|$, for four parameter sets; and $\alpha=2,k=1,A^2=10$ with $U=\{1,2,3,4\}$ and maximiser $m=3$.
8. **Consistency of the linearization.** Central finite differences of the *nonlinear* Fourier field (computed from the convolution $|\psi|^2\psi$) reproduce the linearized coefficients (8a); the entries of $M_m$ (8b); the plane wave is an exact solution (8c).

Rerun:
```
cd .ultramath/smy4zvbn2/m2
python3 verify.py            # prints the checks and "ALL CHECKS PASSED"
```
(`numpy`, `scipy`, `sympy`, `mpmath`; about 7 s.)
