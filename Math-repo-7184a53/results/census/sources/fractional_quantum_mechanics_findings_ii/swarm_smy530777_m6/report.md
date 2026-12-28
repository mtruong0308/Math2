# Sharp exterior decay of the free fractional Klein--Gordon cosine kernel in the subluminal regime

**Member:** m6, swarm `smy530777`.
**Status:** self-contained analytic theorem with explicit constants, plus a deterministic numerical verification script (`verify.py`, output in `verify_output.txt`).
No literature-priority claim is made; classical inputs and archived inputs are separated in `references.md`.

---

## 0. Main result

Consider the free fractional Klein--Gordon equation of Part IV of the verified volume,

$$c^{-2}\partial_t^2\psi+\kappa_*^{\,2-\alpha}(-\Delta)^{\alpha/2}\psi+\mu^2\psi=0,\qquad 0<\alpha\le 2,$$

with Fourier dispersion

$$\omega_\alpha(p)=c\sqrt{\kappa_*^{\,2-\alpha}|p|^\alpha+\mu^2}.$$

We study in one spatial dimension the distributional cosine-propagator kernel $K_{\alpha,t}$, defined by

$$\widehat{K_{\alpha,t}}(p)=\cos\!\bigl(t\omega_\alpha(p)\bigr),\qquad
K_{\alpha,t}(x)=\frac{1}{2\pi}\int_{\mathbb R}e^{ipx}\cos\!\bigl(t\omega_\alpha(p)\bigr)\,dp.$$

Put, for $t>0$ and $x=vt$ with $v>0$,

$$\eta=\frac{\mu}{\kappa_*}>0,\qquad \sigma=\frac{v}{c}>0,\qquad \tau=tc\kappa_*>0.$$

Then, by the change of variables $p=\kappa_* q$,

$$K_{\alpha,t}(vt)=\kappa_*\,F_{\alpha,\eta,\sigma}(\tau),\qquad
F_{\alpha,\eta,\sigma}(\tau):=\frac1\pi\int_0^\infty
\cos(\sigma\tau q)\cos\!\bigl(\tau\sqrt{q^\alpha+\eta^2}\bigr)\,dq. \tag{0.1}$$

The **subluminal regime** $v_{\max}\le c$ of Part IV is the following (Theorem 3.2 of the archived Part IV):
for $0<\alpha<1$ it is empty when $\eta\ge0$ (because $\beta_\alpha(q)\to\infty$ as $q\downarrow0$);
for $\alpha=1$ it is $\eta\ge\frac12$ (then $\beta_1(q)=1/(2\sqrt{q+\eta^2})\le1/(2\eta)$);
for $1<\alpha<2$ it is $\eta\ge\eta_c(\alpha)$ where $\beta_\alpha(q)=\frac\alpha2 q^{\alpha-1}/\sqrt{q^\alpha+\eta^2}$ has maximum $C(\alpha)\eta^{-(2-\alpha)/\alpha}$;
and for $\alpha=2$ the kernel is supported in the light cone (Corollary 4.2, archived).

The open point in Part IV asked for the sharp exterior decay in this subluminal regime and suggested that complex stationary points of $vp-\omega_\alpha(p)$ should govern the tails. The purpose of this report is to settle that question. The answer is that, for every $1\le\alpha<2$ in the subluminal regime, the exterior tail is **algebraic** and oscillates at the mass frequency $\mu c t$; its exact leading term and sharp envelope are given below. Complex stationary points do exist (they are explicitly parametrized in Section 5) but have strictly positive imaginary phase, hence any steepest-descent contribution is exponentially small and is invisible in the algebraic asymptotic expansion.

### Theorem 0.1 (sharp subluminal exterior asymptotics, $d=1$)

Let $x=vt$ with $v>c$, and assume the dispersion is subluminal in the sense $\sup_{p\ge0}c\,\beta_\alpha(|p|/\kappa_*)\le c$ (equivalently $\beta_\alpha(q)\le1$ for all $q\ge0$; for $1<\alpha<2$ this is $\eta\ge\eta_c(\alpha)$, for $\alpha=1$ this is $\eta\ge\frac12$). Then $\sigma=v/c>1\ge\beta_\alpha(q)$ for all $q\ge0$, so in particular $\sigma>B_\alpha(\eta):=\sup_{q\ge0}\beta_\alpha(q)$.

**(A) The endpoint order $\alpha=1$.**
Assume $\alpha=1$, $\eta>0$, and $2\sigma\eta>1$ (which holds under the subluminal hypothesis $\eta\ge\frac12$, $\sigma>1$). Then

$$F_{1,\eta,\sigma}(\tau)
=\frac{2\eta}{\pi(4\sigma^2\eta^2-1)}\,\frac{\sin(\eta\tau)}{\tau}
+R_1(\tau), \tag{0.2}$$

where the remainder obeys the explicit bound

$$|R_1(\tau)|\le \frac{2}{\pi\tau^2}
\left(\frac{1}{(2\sigma\eta+1)^3}+\frac{1}{(2\sigma\eta-1)^3}\right),
\qquad \tau>0. \tag{0.3}$$

**(B) The fractional orders $1<\alpha<2$.**
Assume $1<\alpha<2$, $\eta>0$, and $\sigma>B_\alpha(\eta)$. Then

$$F_{\alpha,\eta,\sigma}(\tau)
=A(\alpha,\eta,\sigma)\,\frac{\sin(\eta\tau)}{\tau^\alpha}
+R_\alpha(\tau), \tag{0.4}$$

with

$$A(\alpha,\eta,\sigma):=
\frac{\Gamma(\alpha+1)\sin(\pi\alpha/2)}
     {2\pi\,\eta\,\sigma^{\alpha+1}}>0, \tag{0.5}$$

and there exists a finite constant $C=C(\alpha,\eta,\sigma)$ such that

$$|R_\alpha(\tau)|\le C\,\tau^{-(2\alpha-1)},\qquad \tau\ge1. \tag{0.6}$$

In fact the proof gives a full asymptotic series in powers $\tau^{-1-k(\alpha-1)}$, $k=0,1,2,\dots$, whose $k=1$ term is (0.5); (0.6) keeps the first two terms only.

**(C) Sharpness.** In case (A),
$$\limsup_{\tau\to\infty}\tau\,|F_{1,\eta,\sigma}(\tau)|=\frac{2\eta}{\pi(4\sigma^2\eta^2-1)}>0,
\qquad
\liminf_{\tau\to\infty}\tau\,|F_{1,\eta,\sigma}(\tau)|=0. \tag{0.7}$$
In case (B),
$$\limsup_{\tau\to\infty}\tau^\alpha\,|F_{\alpha,\eta,\sigma}(\tau)|=A(\alpha,\eta,\sigma)>0,
\qquad
\liminf_{\tau\to\infty}\tau^\alpha\,|F_{\alpha,\eta,\sigma}(\tau)|=0. \tag{0.8}$$
In particular the decay is precisely power-law $\tau^{-1}$ for $\alpha=1$ and $\tau^{-\alpha}$ for $1<\alpha<2$; it is not exponential.

**(D) The endpoint $\alpha=2$.** For $\alpha=2$ and any $\eta\ge0$, $F_{2,\eta,\sigma}(\tau)=0$ for every $\sigma>1$ and $\tau>0$ (finite propagation, Corollary 4.2 of the archived Part IV). Together with the emptiness of the subluminal regime for $0<\alpha<1$, parts (A)--(D) exhaust the subluminal exterior problem $0<\alpha\le2$.

Restoring constants, in case (B),

$$K_{\alpha,t}(vt)=\kappa_*\,A(\alpha,\eta,\sigma)\,(ct\kappa_*)^{-\alpha}
\sin(\mu c t)+O\!\left(t^{-(2\alpha-1)}\right),\qquad t\to\infty, \tag{0.9}$$

and in case (A)

$$K_{1,t}(vt)=\frac{2\mu}{\pi c t\kappa_*\left(\dfrac{4v^2\mu^2}{c^2\kappa_*^2}-1\right)}
\sin(\mu c t)+O(t^{-2}),\qquad t\to\infty. \tag{0.10}$$

---

## 1. Reduction and the elementary $\alpha=1$ proof

### 1.1 Starting representation

From (0.1) and $\cos A\cos B=\frac12[\cos(A-B)+\cos(A+B)]$, for any $\alpha>0$ and $\tau>0$,

$$F_{\alpha,\eta,\sigma}(\tau)
=\frac{1}{2\pi}\operatorname{Re}\bigl(J_+(\tau)+J_-(\tau)\bigr), \tag{1.1}$$

where

$$J_\pm(\tau):=\int_0^\infty e^{i\tau\phi_\pm(q)}\,dq,\qquad
\phi_\pm(q):=\sigma q\pm\omega(q),\qquad \omega(q):=\sqrt{q^\alpha+\eta^2}. \tag{1.2}$$

Indeed $\operatorname{Re}\int_0^\infty e^{i\tau\sigma q}2\cos(\tau\omega(q))\,dq
=2\int_0^\infty\cos(\sigma\tau q)\cos(\tau\omega(q))\,dq=2\pi F_{\alpha,\eta,\sigma}$. The integrals are understood as improper oscillatory integrals (they converge by Dirichlet's test, since $\phi_\pm'(q)$ is bounded away from zero in the regimes considered; equivalently as limits of $\int_0^\infty e^{-\varepsilon q}$).

For future use note the uniform lower bounds on the phase derivatives. For $q\ge0$,

$$\omega'(q)=\frac{\alpha}{2}\frac{q^{\alpha-1}}{\sqrt{q^\alpha+\eta^2}}\in[0,B_\alpha(\eta)]\quad (1<\alpha<2),
\qquad
\omega'(q)=\frac{1}{2\sqrt{q+\eta^2}}<\frac1{2\eta}\quad(\alpha=1), \tag{1.3}$$

and $\omega'(q)\to0$ as $q\to\infty$; for $0<\alpha<1$ one has $\omega'(q)\to\infty$ at $0$. Hence, whenever $\sigma>B_\alpha(\eta)$ (or $\sigma>1/(2\eta)$ when $\alpha=1$),

$$\phi_-'(q)=\sigma-\omega'(q)\ge c_0>0,\qquad \phi_+'(q)=\sigma+\omega'(q)\ge\sigma>0
\qquad(q\ge0). \tag{1.4}$$

### 1.2 Proof of Theorem 0.1(A): $\alpha=1$

Substitute $u=\sqrt{q+\eta^2}$ in (0.1), so $q=u^2-\eta^2$ and $dq=2u\,du$, $u\in[\eta,\infty)$:
$$
F_{1,\eta,\sigma}(\tau)
=\frac{2}{\pi}\int_\eta^\infty u\cos\!\bigl(\sigma\tau(u^2-\eta^2)\bigr)\cos(\tau u)\,du
=\frac{1}{\pi}\operatorname{Re}\sum_{s=\pm1} I_s(\tau),
$$
where
$$
I_s(\tau):=\int_\eta^\infty u\,e^{i\tau\varphi_s(u)}\,du,\qquad
\varphi_s(u):=\sigma(u^2-\eta^2)+s u.
$$
We have $\varphi_s'(u)=2\sigma u+s$. Because $2\sigma\eta>1$, the number $m:=2\sigma\eta-1$ is positive, and
$$
\varphi_s'(u)\ge 2\sigma\eta-1=:m>0\qquad(u\ge\eta,\ s=\pm1).
$$

Integrate by parts twice, using Abel damping at $u=\infty$ (or equivalently integrating over $[\eta,R]$ and letting $R\to\infty$, where the boundary terms are oscillatory and the remainders below are absolutely integrable). Put $a(u)=u$ and $b_s(u)=(a/\varphi_s')'=s/(2\sigma u+s)^2$. Then
$$
\int_\eta^\infty u e^{i\tau\varphi_s}\,du
=\frac{i\eta e^{i\tau\varphi_s(\eta)}}{\tau\varphi_s'(\eta)}
-\frac{b_s(\eta)e^{i\tau\varphi_s(\eta)}}{\tau^2\varphi_s'(\eta)}
-\frac{1}{\tau^2}K_s(\tau), \tag{1.5}
$$
where
$$
K_s(\tau):=\int_\eta^\infty \left(\frac{b_s}{\varphi_s'}\right)'(u)e^{i\tau\varphi_s(u)}\,du.
$$
The second derivative is explicit:
$$
\left(\frac{b_s}{\varphi_s'}\right)'(u)
=\frac{d}{du}\left(\frac{s}{(2\sigma u+s)^3}\right)
=-\frac{6\sigma s}{(2\sigma u+s)^4},
$$
so
$$
|K_s(\tau)|\le\int_\eta^\infty \frac{6\sigma}{(2\sigma u+s)^4}\,du
=\frac{1}{(2\sigma\eta+s)^3}. \tag{1.6}
$$
Since $\varphi_s(\eta)=s\eta$ and $\varphi_s'(\eta)=2\sigma\eta+s$, (1.5)--(1.6) give
$$
I_s(\tau)=\frac{i\eta e^{is\eta\tau}}{\tau(2\sigma\eta+s)}
-\frac{s\,e^{is\eta\tau}}{\tau^2(2\sigma\eta+s)^3}+E_s(\tau),
\qquad
|E_s(\tau)|\le \frac{1}{\tau^2(2\sigma\eta+s)^3}. \tag{1.7}
$$
The leading terms of $I_+$ and $I_-$ combine to a real part
$$
\operatorname{Re}\sum_{s=\pm1}\frac{i\eta e^{is\eta\tau}}{\tau(2\sigma\eta+s)}
=\frac{\eta\sin(\eta\tau)}{\tau}
\left(\frac{1}{2\sigma\eta-1}-\frac{1}{2\sigma\eta+1}\right)
=\frac{2\eta\sin(\eta\tau)}{\tau(4\sigma^2\eta^2-1)}.
$$
Every term in (1.7) of order $\tau^{-2}$ is bounded in absolute value by
$\frac{1}{\tau^2(2\sigma\eta+s)^3}$ (the middle term) and
$\frac{1}{\tau^2(2\sigma\eta+s)^3}$ (the $E_s$ term). Taking real parts and dividing by $\pi$ gives (0.2)--(0.3). This proves part (A).

Finally, (0.7) follows immediately from $2\sigma\eta>1$: at $\tau_n=(4n+1)\pi/(2\eta)$ one has $\sin(\eta\tau_n)=1$, while at $\tau_n'=n\pi/\eta$ one has $\sin(\eta\tau_n')=0$, and the remainder is $O(\tau^{-2})$.

---

## 2. A fractional endpoint (oscillatory Watson) lemma

The proof for $1<\alpha<2$ rests on a standard one-sided endpoint expansion which we state explicitly, because the phase is not $C^2$ at the endpoint $q=0$ (its second derivative blows up like $q^{\alpha-2}$; this is exactly the source of the fractional-power tail).

### Lemma 2.1 (fractional Watson lemma)

Let $0<\rho<1$, let $\varepsilon>0$, and let $\varphi\in C^\infty((0,\varepsilon])$ admit an expansion in powers $q^{1+k\rho}$ in the following sense: for every $K\ge1$,
$$
\varphi(q)=\varphi(0)+\sigma q+\sum_{k=1}^{K} d_k\,q^{1+k\rho}+O\!\left(q^{1+(K+1)\rho}\right)
\qquad(q\downarrow0), \tag{2.1}
$$
with $\sigma>0$ and $c:=d_1$, and suppose $\varphi'(q)>0$ on $(0,\varepsilon]$. Let $\chi\in C_c^\infty([0,\varepsilon))$ be equal to $1$ on a neighborhood of $0$. Then there exist real numbers $a_0,a_1$ (depending only on the local jet of $\varphi$) with
$$
a_0=\frac1\sigma,\qquad a_1=-c\,(1+\rho)\,\sigma^{-(2+\rho)}, \tag{2.2}
$$
such that for all $\tau\ge1$,
$$
\int_0^\varepsilon \chi(q)\,e^{i\tau\varphi(q)}\,dq
=e^{i\tau\varphi(0)}
\left[
a_0\,\Gamma(1)e^{i\pi/2}\tau^{-1}
+a_1\,\Gamma(1+\rho)e^{i\pi(1+\rho)/2}\tau^{-(1+\rho)}
\right]
+O\!\left(\tau^{-(1+2\rho)}\right). \tag{2.3}
$$
More generally, expanding $Q$ below to any finite order gives an asymptotic series in powers $\tau^{-1-k\rho}$, $k=0,1,2,\dots$, with a remainder of any prescribed order.

#### Proof

Because $\varphi'(q)>0$ on $(0,\varepsilon]$, $\varphi$ is strictly increasing; let $Q$ be the inverse of $s\mapsto\varphi(q)-\varphi(0)$ on a small interval $[0,s_0]$. Put $\alpha_0:=1+\rho$. By (2.1), $s=\sigma q+O(q^{1+\rho})=q\bigl(\sigma+O(q^\rho)\bigr)$; solving iteratively in the ring of asymptotic series in powers of $q^\rho$ (or, in the application below, in the convergent power series in $q^\rho$, since $\sqrt{\eta^2+q^\alpha}$ is analytic in $q^\alpha$ for $|q^\alpha|<\eta^2$) gives, for every $K$,
$$
Q(s)=\sum_{k=0}^{K}b_k s^{1+k\rho}+O\!\left(s^{1+(K+1)\rho}\right),
\qquad
b_0=\frac1\sigma,\qquad b_1=-c\,\sigma^{-\alpha_0-1}=-c\,\sigma^{-(2+\rho)}. \tag{2.4}
$$
Indeed, substituting $q=b_0s+b_1s^{1+\rho}+O(s^{1+2\rho})$ into
$\sigma q+cq^{\alpha_0}+O(q^{2\alpha_0})$ gives
$s+\bigl(\sigma b_1+c\sigma^{-\alpha_0}\bigr)s^{1+\rho}+O(s^{1+2\rho})$, whence the value of $b_1$; comparison of further powers gives the recursion for the remaining $b_k$.

Make the change of variable $s=\varphi(q)-\varphi(0)$ in the integral (2.3). With $A(s):=Q'(s)\chi(Q(s))$, which is smooth and compactly supported in $[0,s_0]$ and, by (2.4), has an expansion
$$
A(s)=\sum_{k=0}^{K}a_k s^{k\rho}+O\!\left(s^{(K+1)\rho}\right)
\quad\text{near }0,\qquad a_k=(1+k\rho)b_k, \tag{2.5}
$$
for every $K$, we get
$$
\int_0^\varepsilon \chi(q)e^{i\tau\varphi(q)}dq
=e^{i\tau\varphi(0)}\int_0^{s_0} e^{i\tau s}A(s)\,ds. \tag{2.6}
$$
We now use the standard one-sided oscillatory Watson formula. For every monomial cutoff term $\eta(s)s^{k\rho}$ with $\eta\in C_c^\infty([0,s_0))$, $\eta=1$ near $0$,
$$
\int_0^{s_0}\eta(s)s^{k\rho}e^{i\tau s}\,ds
=\Gamma(1+k\rho)e^{i\pi(1+k\rho)/2}\tau^{-(1+k\rho)}+O_N(\tau^{-N}) \tag{2.7}
$$
for every $N$ (this is obtained by scaling $s=u/\tau$ and using the Abel/analytic-continuation value $\int_0^\infty u^{k\rho}e^{iu}\,du=\Gamma(1+k\rho)e^{i\pi(1+k\rho)/2}$, valid for all $k\rho>-1$; the cutoff at $s_0$ is smooth and yields only the stated rapidly vanishing boundary terms after integration by parts). Choosing $K$ so large that $(K+1)\rho>N-1$, subtracting the finitely many monomial terms in (2.5), and integrating the remainder by parts $N$ times (all derivatives of the remainder are $O(s^{(K+1)\rho-j})$, $0\le j\le N$, hence integrable, and all boundary terms at $s=0$ vanish because $(K+1)\rho>N-1$) gives
$$
\int_0^{s_0}e^{i\tau s}A(s)\,ds
=\sum_{k=0}^{K} a_k\,\Gamma(1+k\rho)e^{i\pi(1+k\rho)/2}\tau^{-(1+k\rho)}
+O_N(\tau^{-N}). \tag{2.8}
$$
The summands with $k\ge2$ have exponents $1+k\rho\ge1+2\rho$. Taking $N\ge1+2\rho$ in (2.8) and absorbing all terms with $k\ge2$ into the error gives (2.3), with $a_0=b_0$, $a_1=(1+\rho)b_1=-c(1+\rho)\sigma^{-(2+\rho)}$. (If $k\rho$ happens to be an integer, the same formula follows by the same integration-by-parts computation.) $\square$

### 2.2 Nonstationary tail estimate

We shall also use the following elementary fact. If $\varphi\in C^\infty((0,\infty))$ satisfies $\varphi'(q)\ge c_0>0$ for $q\ge q_0>0$, and if for every $m$ the functions $\varphi^{(m)}(q)$ decay at infinity so that $(1/\varphi')^{(j)}\in L^1([q_0,\infty))$ for all $j$ (which holds in our applications because $\omega^{(j)}(q)=O(q^{\alpha/2-j})$ and $\varphi'\to\sigma$), then for every $N$,
$$
\int_{q_0}^\infty e^{i\tau\varphi(q)}\,dq=O_N(\tau^{-N}),\qquad \tau\to\infty. \tag{2.6}
$$
This follows by repeated integration by parts using $(1/(i\tau\varphi'))(d/dq)$; the Abel damping $e^{-\varepsilon q}$ makes all boundary terms at infinity vanish, the boundary terms at finite $q_0$ cancel against the cutoff part in a smooth partition of unity, and the remaining amplitude derivatives are absolutely integrable. In particular, for a smooth cutoff $\chi$ equal to $1$ near $0$ and compactly supported in $[0,\varepsilon)$, one has
$$
\int_0^\infty (1-\chi(q))e^{i\tau\varphi(q)}\,dq=O_N(\tau^{-N})\qquad(\forall N). \tag{2.7}
$$

---

## 3. Proof of Theorem 0.1(B): $1<\alpha<2$

Fix $1<\alpha<2$, $\eta>0$, and $\sigma>B_\alpha(\eta)$. Set
$$
\rho:=\alpha-1\in(0,1),\qquad \alpha=1+\rho.
$$
The phases $\phi_\pm$ of (1.2) satisfy, as $q\downarrow0$,
$$
\omega(q)=\sqrt{\eta^2+q^\alpha}
=\eta+\frac{q^\alpha}{2\eta}-\frac{q^{2\alpha}}{8\eta^3}+O(q^{3\alpha}),
$$
so
$$
\phi_\pm(q)=\pm\eta+\sigma q+c_\pm q^{1+\rho}+O(q^{2(1+\rho)}),
\qquad c_\pm:=\pm\frac{1}{2\eta}. \tag{3.1}
$$
Moreover, by (1.4), $\phi_\pm'(q)>0$ on $(0,\infty)$. Thus Lemma 2.1 applies with $\varphi=\phi_\pm$ and $\rho=\alpha-1$. Choose a smooth cutoff $\chi$ equal to $1$ near $0$ and supported in $[0,1)$. Split
$$
J_\pm(\tau)=\int_0^\infty \chi(q)e^{i\tau\phi_\pm(q)}\,dq
+\int_0^\infty(1-\chi(q))e^{i\tau\phi_\pm(q)}\,dq.
$$
The second integral is $O_N(\tau^{-N})$ for every $N$ by (2.7), and the first is given by Lemma 2.1. Since $\phi_\pm(0)=\pm\eta$, $1+\rho=\alpha$, and $a_{1,\pm}=-c_\pm\alpha\sigma^{-\alpha-1}$, we obtain
$$
J_\pm(\tau)=e^{\pm i\eta\tau}\left[
\frac{i}{\sigma\tau}
-c_\pm\,\alpha\,\sigma^{-\alpha-1}\Gamma(\alpha)e^{i\pi\alpha/2}\tau^{-\alpha}
\right]
+O\!\left(\tau^{-(2\alpha-1)}\right), \tag{3.2}
$$
because $1+2\rho=2\alpha-1$.

Now sum the two signs and take the real part. The $a_0$-terms give
$$
\frac{i}{\sigma\tau}\left(e^{i\eta\tau}+e^{-i\eta\tau}\right)
=\frac{2i\cos(\eta\tau)}{\sigma\tau},
$$
which is purely imaginary and contributes zero to the real part. For the singular terms, using $c_+=\frac1{2\eta}$ and $c_-=-\frac1{2\eta}$,
$$
\begin{aligned}
\sum_{s=\pm1}\left(-c_s\alpha\sigma^{-\alpha-1}\Gamma(\alpha)e^{i\pi\alpha/2}\tau^{-\alpha}e^{is\eta\tau}\right)
&=\frac{\alpha\Gamma(\alpha)}{2\eta\,\sigma^{\alpha+1}}e^{i\pi\alpha/2}\tau^{-\alpha}
\left(e^{-i\eta\tau}-e^{i\eta\tau}\right)\\
&=-i\,\frac{\Gamma(\alpha+1)}{\eta\,\sigma^{\alpha+1}}\,
\sin(\eta\tau)\,e^{i\pi\alpha/2}\tau^{-\alpha}.
\end{aligned}
$$
Since $\operatorname{Re}\bigl(-i e^{i\pi\alpha/2}\bigr)=\sin(\pi\alpha/2)$,
$$
\operatorname{Re}\left(J_+(\tau)+J_-(\tau)\right)
=\frac{\Gamma(\alpha+1)\sin(\pi\alpha/2)}{\eta\,\sigma^{\alpha+1}}\,
\sin(\eta\tau)\,\tau^{-\alpha}
+O\!\left(\tau^{-(2\alpha-1)}\right).
$$
Dividing by $2\pi$ and recalling (1.1) yields (0.4)--(0.6), with $A(\alpha,\eta,\sigma)$ as in (0.5). Since $1<\alpha<2$, $\sin(\pi\alpha/2)>0$, so $A>0$.

Sharpness (0.8): along $\tau_n=(4n+1)\pi/(2\eta)$ we have $\sin(\eta\tau_n)=1$, so $\tau_n^\alpha F_{\alpha,\eta,\sigma}(\tau_n)\to A$; along $\tau_n'=n\pi/\eta$ we have $\sin(\eta\tau_n')=0$, so $\tau_n'^\alpha F_{\alpha,\eta,\sigma}(\tau_n')=O((\tau_n')^{-(\alpha-1)})\to0$. This proves (0.8). $\square$

### Remark 3.1 (why no $\tau^{-1}$ term survives)

Individually, $J_+$ and $J_-$ have an endpoint term $i e^{\pm i\eta\tau}/(\sigma\tau)$ of order $\tau^{-1}$. These two terms add to a purely imaginary quantity, so the physical cosine kernel—being the real part—has no $\tau^{-1}$ term for $\alpha>1$. The first non-cancelling endpoint contribution is the fractional term $|q|^\alpha$, of order $\tau^{-\alpha}$. This is consistent with the direct Fourier-transformation argument: the leading singularity of $\cos(\tau\sqrt{\eta^2+|q|^\alpha})$ at $q=0$ is proportional to $\tau|q|^\alpha$, whose Fourier transform at frequency $\sigma\tau$ is $\propto\tau(\sigma\tau)^{-\alpha-1}=\tau^{-\alpha}$.

### Remark 3.2 (dependence on $\alpha$ and the singular limit $\alpha\downarrow1$)

For each fixed $1<\alpha<2$, the coefficient $A(\alpha,\eta,\sigma)$ is smooth in $\alpha$ and tends as $\alpha\downarrow1$ to $\Gamma(2)\sin(\pi/2)/(2\pi\eta\sigma^2)=1/(2\pi\eta\sigma^2)$, which is not the $\alpha=1$ coefficient $2\eta/[\pi(4\sigma^2\eta^2-1)]$. The limits $t\to\infty$ and $\alpha\downarrow1$ do not commute because at $\alpha=1$ all terms of the endpoint expansion have the same power $\tau^{-1}$ and resum to a coefficient depending nonlinearly on $2\sigma\eta$.

---

## 4. Subluminal parameter domain and consistency with Part IV

We record how the hypotheses of Theorem 0.1 match the archived classification.

* For $0<\alpha<1$: $\beta_\alpha(q)=\frac\alpha2 q^{\alpha-1}/\sqrt{q^\alpha+\eta^2}\to\infty$ as $q\downarrow0$ for every $\eta\ge0$ (when $\eta=0$, $\beta_\alpha(q)=\frac\alpha2q^{\alpha/2-1}\to\infty$). Hence $v_{\max}=\infty$ and there is no subluminal regime, as stated in Part IV, Theorem 3.2.
* For $\alpha=1$: $\beta_1(q)=(2\sqrt{q+\eta^2})^{-1}\le1/(2\eta)$, with equality at $q=0$ when $\eta>0$; hence $v_{\max}=c/(2\eta)\le c$ iff $\eta\ge\frac12$. For any $v>c$ and $\eta\ge\frac12$ we have $2\sigma\eta=2(v/c)\eta>2\eta\ge1$, so the proof of part (A) applies (strictly).
* For $1<\alpha<2$: $\beta_\alpha(q)\to0$ at $q\to0$ and $q\to\infty$, and its unique maximum equals $B_\alpha(\eta)=C(\alpha)\eta^{-(2-\alpha)/\alpha}$ (Part IV, Theorem 3.2). Thus $v_{\max}\le c$ iff $\eta\ge\eta_c(\alpha)$ where $\eta_c(\alpha)$ is the archived threshold. For any exterior $v>c$, $\sigma=v/c>1\ge B_\alpha(\eta)$ (with strict inequality $\sigma>B_\alpha(\eta)$ in all cases), so the proof of part (B) applies.
* For $\alpha=2$: the multiplier $\cos(tc\sqrt{|p|^2+\mu^2})$ is entire of exponential type $ct$, so its inverse Fourier transform is supported in $|x|\le ct$ (archived Corollary 4.2). Hence $K_{2,t}(vt)=0$ for $v>c$.

Thus Theorem 0.1 covers every case in which the subluminal hypothesis $v_{\max}\le c$ and an exterior ray $|x|=vt$, $v>c$, can occur.

---

## 5. The complex stationary points: existence, explicit parametrization, and positivity of the imaginary phase

The open point suggested that complex stationary points of the phase $q\mapsto\sigma q-\sqrt{q^\alpha+\eta^2}$ should govern the exterior tails. For completeness we show that they exist, are unique in the sector where the branch continued from $q>0$ is single-valued, and have $\operatorname{Im}\phi_-(q_*)>0$, which explains why their (formal) steepest-descent contributions are exponentially small and cannot affect the algebraic leading term proved above.

### Proposition 5.1

Let $1<\alpha<2$, $\eta>0$, and assume $\sigma>B_\alpha(\eta)$. Put
$$
\gamma:=2-\frac2\alpha=1-\frac1{\alpha}\in(0,1),\qquad
\lambda:=\frac{4\sigma^2}{\alpha^2}\,\eta^{\,4/\alpha-2}>0, \tag{5.1}
$$
and
$$
\Lambda_\gamma(\theta):=
\frac{\sin^\gamma(\gamma\theta)\,\sin^{1-\gamma}((1-\gamma)\theta)}{\sin\theta},
\qquad 0<\theta<\pi. \tag{5.2}
$$
Then:

1. $\Lambda_\gamma$ is strictly increasing on $(0,\pi)$, with
   $$\lim_{\theta\downarrow0}\Lambda_\gamma(\theta)=\lambda_c:=\gamma^\gamma(1-\gamma)^{1-\gamma},
   \qquad \lim_{\theta\uparrow\pi}\Lambda_\gamma(\theta)=+\infty.$$
   Moreover the subluminal condition $\sigma>B_\alpha(\eta)$ is equivalent to $\lambda>\lambda_c$.
2. There is a unique $\theta_*\in(0,\pi)$ with $\Lambda_\gamma(\theta_*)=\lambda$. Define
   $$r_*:=\frac{\sin(\gamma\theta_*)}{\sin((1-\gamma)\theta_*)},\qquad
   z_*:=r_*e^{i\theta_*},\qquad
   q_*:=\eta^{2/\alpha}z_*^{1/\alpha}, \tag{5.3}$$
   using the principal branch. Then $q_*$ lies in the open sector $0<\arg q_*<\pi/\alpha$, and it is the unique solution in that sector of the complex stationary equation
   $$\phi_-'(q)=\sigma-\frac{\alpha}{2}\frac{q^{\alpha-1}}{\sqrt{q^\alpha+\eta^2}}=0, \tag{5.4}$$
   with the branches continued analytically from the positive real axis. The conjugate $\overline{q_*}$ is the unique solution in the opposite sector $-\pi/\alpha<\arg q<0$.
3. With $\phi_-(q)=\sigma q-\sqrt{q^\alpha+\eta^2}$,
   $$\operatorname{Im}\phi_-(q_*)>0.$$
   More precisely, writing $w:=\sqrt{z_*+1}=\rho e^{i\gamma\theta_*/2}$,
   $$\phi_-(q_*)=-\eta\left(\left(1-\frac\alpha2\right)w+\frac{\alpha}{2w}\right),
   \qquad
   \operatorname{Im}\phi_-(q_*)
   =\eta\sin\!\left(\frac{\gamma\theta_*}{2}\right)
   \left[\frac{\alpha}{2\rho}-\left(1-\frac\alpha2\right)\rho\right]>0. \tag{5.5}$$

#### Proof

(1) For $z=re^{i\theta}$ with $\theta\in(0,\pi)$, the equation $z^\gamma=\lambda(z+1)$ (which is the squared stationary equation in the variable $z=q^\alpha/\eta^2$; see below) requires equality of arguments: $\arg(z^\gamma)=\gamma\theta$ and $\arg(z+1)\in(0,\pi)$ must coincide modulo $2\pi$; both lie in $(0,\pi)$ since $\gamma\theta<\gamma\pi<\pi$, so the condition is
$$\arg(z+1)=\gamma\theta. \tag{5.6}$$
Writing $z=re^{i\theta}$, the imaginary and real parts of $z+1$ give
$r\sin\theta=|z+1|\sin(\gamma\theta)$ and $1+r\cos\theta=|z+1|\cos(\gamma\theta)$; eliminating $|z+1|$ yields
$$
r\sin(\theta-\gamma\theta)=\sin(\gamma\theta),
\qquad\text{i.e.}\qquad
r=r(\theta):=\frac{\sin(\gamma\theta)}{\sin((1-\gamma)\theta)}>0. \tag{5.7}
$$
In fact, with this $r$, one has the exact identity
$$
z+1=\frac{\sin\theta}{\sin((1-\gamma)\theta)}\,e^{i\gamma\theta}
\qquad (z=r(\theta)e^{i\theta}), \tag{5.8}
$$
since $\sin(\gamma\theta)e^{i\theta}+\sin((1-\gamma)\theta)=\sin\theta\,e^{i\gamma\theta}$. Comparing moduli in $z^\gamma=\lambda(z+1)$ gives $\lambda=\Lambda_\gamma(\theta)$ with $\Lambda_\gamma$ as in (5.2). Thus solutions in the upper half-plane correspond bijectively to solutions of $\Lambda_\gamma(\theta)=\lambda$.

To prove monotonicity, differentiate $\log\Lambda_\gamma$:
$$
(\log\Lambda_\gamma)'(\theta)
=\gamma^2\cot(\gamma\theta)+(1-\gamma)^2\cot((1-\gamma)\theta)-\cot\theta.
$$
Set $x=\gamma\theta$, $y=(1-\gamma)\theta$, so $x,y>0$ and $x+y=\theta<\pi$. Since $\gamma=x/(x+y)$, $(1-\gamma)=y/(x+y)$, we must show
$$x^2\cot x+y^2\cot y-(x+y)^2\cot(x+y)>0.$$
For fixed $y\in(0,\pi)$ define $F(x):=x^2\cot x-(x+y)^2\cot(x+y)+y^2\cot y$ on $0<x<\pi-y$. Then $F(0^+)=0$ and
$F'(x)=q(x)-q(x+y)$ where $q(t):=2t\cot t-t^2\csc^2t$. A direct derivative gives
$$
q'(t)=2\csc^2 t\,\bigl[\sin t\cos t-2t+t^2\cot t\bigr]
=\frac{2\csc^2t}{\sin t}\,\bigl[\cos t\,(t^2+\sin^2t)-2t\sin t\bigr].
$$
For $t\in[\pi/2,\pi)$ the factor $\cos t\,(t^2+\sin^2t)-2t\sin t$ is negative since $\cos t\le0<2t\sin t$. For $t\in(0,\pi/2)$,
$\cos t\,(t^2+\sin^2t)<2t\sin t$ is equivalent to
$t\cot t+\dfrac{\sin t\cos t}{t}<2$, which holds because $t\cot t<1$ and $\sin t<t$ gives $\frac{\sin t\cos t}{t}<\cos t<1$. Hence $q'(t)<0$ on $(0,\pi)$, so $q$ is strictly decreasing. Therefore $F'(x)=q(x)-q(x+y)>0$ for $0<x<x+y<\pi$, and $F(x)>F(0)=0$. This proves $\Lambda_\gamma$ is strictly increasing.

The endpoint limits are immediate from (5.2): as $\theta\downarrow0$, $\sin(k\theta)\sim k\theta$, so $\Lambda_\gamma\to\gamma^\gamma(1-\gamma)^{1-\gamma}$; as $\theta\uparrow\pi$, the denominator $\sin\theta\to0$ while the numerator tends to $\sin^\gamma(\gamma\pi)\sin^{1-\gamma}((1-\gamma)\pi)>0$, so $\Lambda_\gamma\to\infty$.

Finally, the squared stationary equation is obtained from (5.4) by squaring:
$\sigma^2(q^\alpha+\eta^2)=\frac{\alpha^2}{4}q^{2\alpha-2}$. With $y:=q^\alpha=\eta^2z$ this becomes
$\sigma^2(z+1)=\frac{\alpha^2}{4}\eta^{2-4/\alpha}z^{2-2/\alpha}$, i.e. $z^\gamma/(z+1)=\lambda$ with $\lambda$ as in (5.1). At the threshold $\sigma=B_\alpha(\eta)$ the real positive saddle has $z(0^+)=\gamma/(1-\gamma)$ (indeed $r(0^+)=\gamma/(1-\gamma)$), so the corresponding $\lambda$ equals $\Lambda_\gamma(0^+)=\lambda_c$; since $\lambda$ is proportional to $\sigma^2$, $\sigma>B_\alpha(\eta)$ is equivalent to $\lambda>\lambda_c$. This proves (1).

(2) By strict monotonicity and the limits, there is a unique $\theta_*\in(0,\pi)$ with $\Lambda_\gamma(\theta_*)=\lambda$. The construction above gives the unique upper-half-plane solution $z_*$ of $z^\gamma=\lambda(z+1)$, hence the unique upper-half-plane solution $q_*=\eta^{2/\alpha}z_*^{1/\alpha}$ of the squared equation with $\arg q_*\in(0,\pi/\alpha)$; the unsquared equation (5.4) fixes the sign of the square root, and the branch is consistent because $\arg(q_*^\alpha)=\arg(\eta^2z_*)=\theta_*\in(0,\pi)$ and $\sqrt{q_*^\alpha+\eta^2}=\eta\sqrt{z_*+1}$ has argument $\gamma\theta_*/2\in(0,\pi/2)$. This proves (2).

(3) From (5.4), $\sigma q_*=\frac{\alpha}{2}q_*^\alpha/\sqrt{q_*^\alpha+\eta^2}=\frac{\alpha}{2}\eta z_*/\sqrt{z_*+1}$. Hence, with $w=\sqrt{z_*+1}$ (so $z_*=w^2-1$ and $\arg w=\gamma\theta_*/2$),
$$
\phi_-(q_*)=\sigma q_*-\sqrt{q_*^\alpha+\eta^2}
=\eta\left(\frac{\alpha}{2}\frac{w^2-1}{w}-w\right)
=-\eta\left(\left(1-\frac\alpha2\right)w+\frac{\alpha}{2w}\right).
$$
Write $w=\rho e^{i\gamma\theta_*/2}$ with $\rho>0$ and $0<\gamma\theta_*/2<\pi/2$. Then $\operatorname{Im}w=\rho\sin(\gamma\theta_*/2)$ and $\operatorname{Im}(1/w)=-\rho^{-1}\sin(\gamma\theta_*/2)$, giving the first equality in (5.5). It remains to check
$\rho^2<\alpha/(2-\alpha)$. By (5.8),
$$
\rho^2=|w|^2=|z_*+1|=\frac{\sin\theta_*}{\sin((1-\gamma)\theta_*)}.
$$
Since $1-\gamma\in(0,1)$ and $\theta_*\in(0,\pi)$, strict concavity of $\sin$ on $(0,\pi)$ gives
$\sin((1-\gamma)\theta_*)>(1-\gamma)\sin\theta_*$
(apply concavity to the convex combination $(1-\gamma)\theta_*+(1-(1-\gamma))\cdot0$). Therefore
$$
\rho^2<\frac{1}{1-\gamma}=\frac{\alpha}{2-\alpha}. \tag{5.9}
$$
Since $\sin(\gamma\theta_*/2)>0$, this proves $\operatorname{Im}\phi_-(q_*)>0$. $\square$

### 5.2 Why the saddles do not govern the subluminal tail

At a simple saddle $q_*$ with $\operatorname{Im}\phi_-(q_*)=I>0$, a formal steepest-descent deformation would contribute a term of order $\tau^{-1/2}e^{-\tau I}$ (times an oscillatory phase). For every $I>0$ and every $N$, $\tau^{-1/2}e^{-\tau I}=o(\tau^{-N})$. On the other hand, the endpoint expansion proved in Section 3 is an asymptotic series in integer powers of $\tau^{-1}$ (with exponents $1+k(\alpha-1)$), whose first term is $\tau^{-\alpha}$. Consequently any exponentially small saddle contribution is beyond all algebraic orders and cannot change the sharp exterior decay, which is $\tau^{-\alpha}$ for $1<\alpha<2$ (and $\tau^{-1}$ for $\alpha=1$, where the saddle degenerates to the real axis $\theta_*=0$; see (5.9) as $\alpha\downarrow1$ with $I\to0$). This settles the suggestion in the open point: complex stationary points exist and are explicit, but they are exponentially subdominant; the algebraic endpoint at $p=0$ governs the physical real-axis kernel.

---

## 6. Numerical verification

The script `verify.py` uses only `mpmath` and checks the following deterministic items; its output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

1. **Trig monotonicity lemma:** on a grid of $\theta$ and several $\gamma\in(0,1)$, $(\log\Lambda_\gamma)'(\theta)>0$ and $\Lambda_\gamma$ is increasing; $q'(t)<0$ on a grid of $t\in(0,\pi)$.
2. **Threshold identity:** for several $(\alpha,\eta)$, $\lambda$ evaluated at $\sigma=B_\alpha(\eta)$ equals $\lambda_c$ to high precision.
3. **Saddle existence and positivity:** for several $(\alpha,\eta,\sigma)$ with $\sigma>B_\alpha(\eta)$, bisection solves $\Lambda_\gamma(\theta_*)=\lambda$, verifies $|z_*^\gamma-\lambda(z_*+1)|$ is small, $0<\arg q_*<\pi/\alpha$, and $\operatorname{Im}\phi_-(q_*)>0$, checking formula (5.5).
4. **$\alpha=1$ exact asymptotics:** the exact Fresnel/$\operatorname{erfc}$ representation of $F_{1,\eta,\sigma}(\tau)$ (equivalent to the substitution of Section 1.2) is evaluated at several large $\tau$ for $\eta=1,\sigma=0.6$, and the difference from the leading term is checked to satisfy the explicit bound (0.3).
5. **$1<\alpha<2$ asymptotics:** the real integral is evaluated by contour deformation in the first quadrant (exact by Cauchy, using the inverse substitution $q=u^{2/\alpha}$ and the branch $u^{1/\alpha}$; the contour avoids the branch point) at $\tau=80$ for $(\alpha,\eta,\sigma)=(1.2,1,1),(1.5,1,1),(1.8,1,1)$ and at $\tau=70$ for $(1.5,2,0.5)$; the scaled residual $\tau^{2\alpha-1}(F-A\tau^{-\alpha}\sin(\eta\tau))$ is checked to be bounded.
6. **Consistency check:** `mp.quadosc` evaluation at moderate $\tau$ agrees with the contour evaluation.

Numerical values corroborate the analytic expansions; they are not used as a substitute for the proofs.

---

## 7. Scope and limitations

This report treats only the free linear fractional Klein--Gordon equation in $d=1$ and only its distributional cosine-propagator kernel. It proves the sharp decay of the exterior tail in the subluminal regime and clarifies the subdominant role of the complex stationary points. No claim is made about nonlinearities, potentials, $d\ge2$, quantization, or literature priority; the higher-dimensional radial extension is not treated here.
