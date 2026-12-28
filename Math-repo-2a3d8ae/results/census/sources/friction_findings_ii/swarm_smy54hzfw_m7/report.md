# The Caputo initial-value transient to the Weyl periodic state for the linear fractionally damped oscillator

**Member:** `m7` (swarm `smy54hzfw`)
**Target:** Part V (forced nonlinear fractional oscillators), open problem 4 of the archived friction volume, in the linear-friction case $g=0$.
**Status of the result:** complete proof, exact sharp leading coefficients, and explicit exponential remainder bounds.

---

## 1. Scope and statement of the result

We consider the linear fractionally damped oscillator with a Caputo derivative started at $0$:
\[
m x''(t)+a\,{}^{C}D_{0+}^{\alpha}x(t)+c x'(t)+k x(t)=F\cos(\omega t),
\qquad t>0,
\tag{1.1}
\]
with $m,a,c,k>0$, $0<\alpha<2$, $F\in\mathbb R$, $\omega>0$, and initial data
\[
x(0)=x_0,\qquad x'(0)=v_0.
\tag{1.2}
\]
For $0<\alpha<1$, ${}^{C}D_{0+}^{\alpha}x=I_{0+}^{1-\alpha}x'$; for $1<\alpha<2$, ${}^{C}D_{0+}^{\alpha}x=I_{0+}^{2-\alpha}x''$. These are the standard Caputo operators on $[0,\infty)$; a prescribed smooth prehistory $\varphi$ on $(-\infty,0]$ enters only through the initial values $x_0=\varphi(0)$, $v_0=\varphi'(0)$.

The periodic Weyl problem associated with (1.1) is
\[
m y''+a\,D_T^{\alpha}y+c y'+k y=F\cos(\omega t),
\qquad T=2\pi/\omega,
\tag{1.3}
\]
where $D_T^{\alpha}$ is the periodic Weyl derivative with Fourier multiplier $(in\omega)^{\alpha}$ on mode $n\ne0$ and multiplier $0$ on $n=0$. In the linear case its unique solution is first-harmonic:
\[
y(t)=A\cos(\omega t)+B\sin(\omega t),
\tag{1.4}
\]
where, with
\[
R:=k-m\omega^2+a\omega^{\alpha}\cos\frac{\pi\alpha}{2},
\qquad
I:=c\omega+a\omega^{\alpha}\sin\frac{\pi\alpha}{2}>0,
\tag{1.5}
\]
we have
\[
A:=\frac{F R}{R^2+I^2},\qquad B:=\frac{F I}{R^2+I^2}.
\tag{1.6}
\]
(The inequality $I>0$ holds for every $0<\alpha<2$ because $\sin(\pi\alpha/2)>0$ and $c>0$.)

The result proved here is the following sharp statement. It settles the linear-friction instance of the open problem "Caputo initial-value transient to the Weyl periodic state" of Part V: convergence holds, and the decay is an explicit algebraic tail whose exact leading coefficient is displayed in terms of the initial data and $a,m,k$ (and does not depend on the forcing or on $c$).

### 1.1 Constants used in the theorem

Let $s^\alpha=\exp(\alpha\operatorname{Log}s)$ be the principal power on the slit plane $\mathbb C\setminus(-\infty,0]$, with $\arg s\in(-\pi,\pi)$, and put
\[
\ell(s):=m s^2+a s^\alpha+c s+k.
\tag{1.7}
\]
Define
\[
\rho:=\min\left\{1,\frac{\omega}{2},\frac{k}{4c},
\left(\frac{k}{4a}\right)^{1/\alpha},\sqrt{\frac{k}{4m}}\right\},
\tag{1.8}
\]
\[
R_*:=\max\left\{1,\left(\frac{4a}{m}\right)^{1/(2-\alpha)},
\frac{4c}{m},2\sqrt{\frac{k}{m}}\right\},
\tag{1.9}
\]
\[
r_0:=\min\left\{1,\sqrt{\frac{k}{4m}},
\left(\frac{k}{4a}\right)^{1/\alpha}\right\},\qquad
m_0:=\min\left\{\frac{k}{2},c r_0\right\},
\tag{1.10}
\]
\[
D_*:=m(1+2R_*)+c+\mathbf 1_{\{\alpha>1\}}\,a\alpha R_*^{\alpha-1},
\tag{1.11}
\]
and
\[
\sigma_0:=
\begin{cases}
\min\left\{1,\dfrac{m_0}{4D_*},
\left(\dfrac{m_0}{4a}\right)^{1/\alpha}\right\},&0<\alpha<1,\\[2ex]
\min\left\{1,\dfrac{m_0}{4D_*}\right\},&1<\alpha<2,
\end{cases}
\qquad
\eta:=\frac12\min\{\rho,\sigma_0\}.
\tag{1.12}
\]
All these numbers are strictly positive and depend only on $m,a,c,k,\alpha,\omega$.

We also need the generalized Taylor coefficients of the Laplace transform near $s=0$. In the disk $|s|\le\rho$ the Neumann expansion
\[
\frac1{\ell(s)}=\frac1k\sum_{n=0}^{\infty}
\left(-\frac{cs+ms^2+a s^\alpha}{k}\right)^n
\tag{1.13}
\]
converges absolutely and uniformly (because $|cs+ms^2+a s^\alpha|\le 3k/4$ on $|s|\le\rho$). Inserting the explicit numerator defined in (2.6) below gives an absolutely convergent generalized power series
\[
\Phi(s)=\frac{Q(s)}{\ell(s)}
=\sum_{\gamma}c_\gamma s^\gamma,\qquad \gamma=p+q\alpha,\quad p\in\mathbb Z,\ q\in\mathbb Z_{\ge0},
\tag{1.14}
\]
with real coefficients $c_\gamma$; repeated values of $\gamma$ are combined into one coefficient. For real $E>-1$ define
\[
M_E:=\sum_{\gamma\ge E}|c_\gamma|\,\rho^{\gamma-E}<\infty.
\tag{1.15}
\]
For the cut $s=-r\pm i0$ ($r>0$) one has
\[
\left|\operatorname{Im}\Phi(-r+i0)
-\sum_{\substack{\gamma<E\\ \gamma\notin\mathbb Z}}
c_\gamma\sin(\pi\gamma)\,r^\gamma\right|
\le M_E\,r^E,\qquad 0<r\le\rho.
\tag{1.16}
\]
Finally define the finite explicit constants
\[
C_{\mathrm{vert}}:=\int_{-\infty}^{\infty}
\left|\Phi'(-\sigma_0+i\tau)\right|\,d\tau,
\qquad
C_{\mathrm{jump}}:=\left|\Phi(-\sigma_0+i0)\right|
+\left|\Phi(-\sigma_0-i0)\right|,
\tag{1.17}
\]
where the derivative integral is taken over $\tau\in\mathbb R\setminus\{0\}$ using the corresponding upper/lower branch limit; $\Phi'$ is bounded near $\tau=0$ (since $\ell(-\sigma_0)\ne0$ on both sides) and is $O(\tau^{-2})$ at infinity, so the integral is finite.
$$C_{\mathrm{seg}}:=\sup_{r\in[\rho,\sigma_0]\cap\mathbb R}
\left(|\operatorname{Im}\Phi(-r+i0)|
+\mathbf 1_{\mathrm{lead}}\,|c_{\mathrm{lead}}\sin(\pi\beta_0)|\,r^{\beta_0}\right),
\tag{1.18}$$
(supremum over the empty set is $0$), and for a leading exponent $\beta_0$ with coefficient $c_{\mathrm{lead}}$,
\[
C_{\mathrm{tail}}:=
\begin{cases}
|c_{\mathrm{lead}}\sin(\pi\beta_0)|\,\Gamma(\beta_0+1),
&\beta_0<0,\\[1ex]
|c_{\mathrm{lead}}\sin(\pi\beta_0)|(\sigma_0+1)^{\beta_0}
\displaystyle\int_0^\infty e^{-s}(1+s)^{\beta_0}\,ds,
&\beta_0\ge0,
\end{cases}
\tag{1.19}
\]
with $C_{\mathrm{tail}}:=0$ when no leading term is subtracted. Here $c_{\mathrm{lead}}$ and $\beta_0$ are the explicit quantities listed in Theorem 1.1 below.

### 1.2 Main theorem

**Theorem 1.1 (Caputo-to-Weyl transient).** Let $m,a,c,k>0$, $0<\alpha<2$, $\alpha\ne1$, $F\in\mathbb R$, $\omega>0$, $(x_0,v_0)\in\mathbb R^2$, and let $x$ be the solution of (1.1)--(1.2). Let $y$ be the periodic Weyl solution (1.4)--(1.6), and set
\[
w(t):=x(t)-y(t).
\]
Then $w(t)\to0$ as $t\to\infty$. More precisely, the following estimates hold for all $t\ge1$, with a single explicit constant $C=C_{\mathrm{alg}}+(C_{\mathrm{vert}}+C_{\mathrm{jump}})/(2\pi)+\sigma_0C_{\mathrm{seg}}+C_{\mathrm{tail}}$ (and $C_{\mathrm{alg}}$ specified case by case).

**(A) $0<\alpha<1$.**
1. If $x_0\ne0$, then
   \[
   w(t)=\frac{a x_0}{k\,\Gamma(1-\alpha)}\,t^{-\alpha}+R_0(t),
   \qquad
   |R_0(t)|\le C\bigl(t^{-2\alpha}+e^{-\eta t}\bigr),
   \tag{1.20}
   \]
   with $C_{\mathrm{alg}}=M_{2\alpha-1}\Gamma(2\alpha)/\pi$.
2. If $x_0=0$ and $v_0\ne0$, then
   \[
   w(t)=\frac{a m\alpha v_0}{k^2\,\Gamma(1-\alpha)}\,t^{-(\alpha+1)}+R_0(t),
   \qquad
   |R_0(t)|\le C\bigl(t^{-(2\alpha+1)}+e^{-\eta t}\bigr),
   \tag{1.21}
   \]
   with $C_{\mathrm{alg}}=M_{2\alpha}\Gamma(2\alpha+1)/\pi$.
3. If $x_0=v_0=0$, then
   \[
   |w(t)|\le C\bigl(t^{-(\alpha+2)}+e^{-\eta t}\bigr),
   \tag{1.22}
   \]
   with $C_{\mathrm{alg}}=M_{\alpha+1}\Gamma(\alpha+2)/\pi$.

**(B) $1<\alpha<2$.**
1. If $v_0\ne0$, then
   \[
   w(t)=\frac{a v_0}{k\,\Gamma(2-\alpha)}\,t^{-(\alpha-1)}+R_0(t),
   \qquad
   |R_0(t)|\le C\bigl(t^{-\alpha}+e^{-\eta t}\bigr),
   \tag{1.23}
   \]
   with $C_{\mathrm{alg}}=M_{\alpha-1}\Gamma(\alpha)/\pi$.
2. If $v_0=0$ and $x_0\ne0$, then
   \[
   w(t)=\frac{a x_0}{k\,\Gamma(1-\alpha)}\,t^{-\alpha}+R_0(t),
   \qquad
   |R_0(t)|\le C\bigl(t^{-(\alpha+1)}+e^{-\eta t}\bigr),
   \tag{1.24}
   \]
   with $C_{\mathrm{alg}}=M_{\alpha}\Gamma(\alpha+1)/\pi$.
3. If $x_0=v_0=0$, then
   \[
   |w(t)|\le C\bigl(t^{-(\alpha+2)}+e^{-\eta t}\bigr),
   \tag{1.25}
   \]
   with $C_{\mathrm{alg}}=M_{\alpha+1}\Gamma(\alpha+2)/\pi$.

In (1.20), (1.21), (1.23), and (1.24), $c_{\mathrm{lead}}$ and $\beta_0$ in (1.18)--(1.19) are the coefficients and exponents of the displayed leading terms:
\[
(c_{\mathrm{lead}},\beta_0)=
\begin{cases}
(a x_0/k,\ \alpha-1), & 0<\alpha<1,\ x_0\ne0,\\
(-am v_0/k^2,\ \alpha), & 0<\alpha<1,\ x_0=0,\ v_0\ne0,\\
(a v_0/k,\ \alpha-2), & 1<\alpha<2,\ v_0\ne0,\\
(a x_0/k,\ \alpha-1), & 1<\alpha<2,\ v_0=0,\ x_0\ne0.
\end{cases}
\tag{1.26}
\]
For the cases (1.22) and (1.25), no leading term is subtracted in the cut integral, so $c_{\mathrm{lead}}$ and $C_{\mathrm{tail}}$ are absent ($C_{\mathrm{tail}}=0$).

Note that $\Gamma(1-\alpha)<0$ for $1<\alpha<2$, so the coefficient in (1.24) has the sign of $-x_0$; all other displayed gamma factors are positive on their respective ranges. At the removed integer orders $\alpha=1$ and $\alpha=2$ the algebraic tail disappears and the decay is exponential; see Corollary 1.2.

**Corollary 1.2 (integer endpoints).** At $\alpha=1$ the equation is
$m x''+(a+c)x'+kx=F\cos\omega t$ and at $\alpha=2$ it is
$(m+a)x''+cx'+kx=F\cos\omega t$. Put $(M,C)=(m,a+c)$ for $\alpha=1$ and
$(M,C)=(m+a,c)$ for $\alpha=2$, and let $\Delta=C^2-4Mk$. Then with
\[
\lambda_*=
\begin{cases}
C/(2M),&\Delta\le0,\\
(C-\sqrt{\Delta})/(2M),&\Delta>0,
\end{cases}
\tag{1.27}
\]
one has (1.28)
\[
|w(t)|\le C_0(1+t)\,e^{-\lambda_* t}\qquad(t\ge0)
\tag{1.28}
\]
with an explicit constant: for instance, writing $w_0:=x_0-y(0)=x_0-A$ and
$w_1:=v_0-y'(0)=v_0-B\omega$, one may take
$$
C_0=
\begin{cases}
|w_0|+\dfrac{2M\,|w_1+\lambda_* w_0|}{\sqrt{-\Delta}},&\Delta<0,\\[2ex]
|w_0|+|w_1+\lambda_* w_0|,&\Delta=0,\\[1ex]
\dfrac{|w_1-r_2w_0|+|r_1w_0-w_1|}{|r_1-r_2|},&\Delta>0,
\end{cases}
$$
where $r_{1,2}=(-C\pm\sqrt{\Delta})/(2M)$. (The factor $(1+t)$ occurs only in the repeated-root case $\Delta=0$; if $\Delta\ne0$ the polynomial factor can be omitted.)

**Remark 1.3 (what is and is not asserted).** Theorem 1.1 treats linear friction $g=0$ for every $0<\alpha<2$. It gives the sharp leading power tail and an explicit exponential remainder; it does not address nonlinear friction $g\ne0$. The nonlinear version of the transient problem remains open, as does uniformity of the constants as $\alpha$ varies. At $\alpha\downarrow0$ or $\alpha\uparrow2$ the displayed tails are not uniform: for $\alpha\uparrow2$, $1/\Gamma(2-\alpha)\to0$ and the branch cut disappears; for $\alpha\downarrow0$ the exponent tends to $0$.

---

## 2. Laplace representation

For $T>0$ and a function $u$ with at most exponential growth write
$\widehat u(s)=\int_0^\infty e^{-st}u(t)\,dt$ for $\Re s$ large.
The linear Caputo initial-value problem (1.1)--(1.2) is a linear weakly singular Volterra equation and is globally well posed. Explicitly, for $0<\alpha<1$, setting $v=x'$ gives the weakly singular linear Volterra equation
\[
mv'+cv+aI_{0+}^{1-\alpha}v+k\Bigl(x_0+\int_0^tv\Bigr)=F\cos\omega t,\qquad v(0)=v_0.
\]
For $1<\alpha<2$, setting $z=x''$ and using ${}^{C}D_{0+}^{\alpha}x=I_{0+}^{2-\alpha}z$ gives
\[
m z(t)+a I_{0+}^{2-\alpha}z(t)
+c\Bigl(v_0+\int_0^tz\Bigr)
+k\Bigl(x_0+v_0t+\int_0^t(t-s)z(s)\,ds\Bigr)
=F\cos\omega t,
\]
again a linear weakly singular Volterra equation of the second kind for $z$. Standard Volterra theory gives a unique continuous global solution of at most exponential growth. The inverse Laplace construction below produces a continuous solution $x=y+w$ with $w=O(1)$, hence of at most exponential growth, so it is this unique solution and its Laplace transform is legitimate.

For $0<\alpha<1$, the classical Caputo Laplace identity is
\[
\widehat{{}^{C}D_{0+}^{\alpha}x}(s)
=s^\alpha\widehat x(s)-s^{\alpha-1}x(0).
\tag{2.1}
\]
For $1<\alpha<2$ it is
\[
\widehat{{}^{C}D_{0+}^{\alpha}x}(s)
=s^\alpha\widehat x(s)-s^{\alpha-1}x(0)-s^{\alpha-2}x'(0).
\tag{2.2}
\]
Applying these identities to (1.1) yields, for $\Re s$ large,
\[
\widehat x(s)=\frac{Fs/(s^2+\omega^2)+P(s)}{\ell(s)},
\tag{2.3}
\]
where
\[
P(s):=m(sx_0+v_0)+cx_0+a s^{\alpha-1}x_0
+\mathbf 1_{\{\alpha>1\}}a s^{\alpha-2}v_0 .
\tag{2.4}
\]
The Laplace transform of the periodic solution (1.4)--(1.6) is
\[
\widehat y(s)=\frac{As+B\omega}{s^2+\omega^2}.
\tag{2.5}
\]
Hence, for $\widehat w=\widehat x-\widehat y$,
\[
\widehat w(s)=\Phi(s):=\frac{Q(s)}{\ell(s)},
\tag{2.6}
\]
where
\[
Q(s):=P(s)+\frac{Fs-(As+B\omega)\ell(s)}{s^2+\omega^2}.
\tag{2.7}
\]
At $s=\pm i\omega$ the numerator of the second fraction vanishes:
indeed $\ell(i\omega)=R+iI$ and
\[
Ai\omega+B\omega=\omega(B+iA)
=i\omega\,\frac{F(R-iI)}{R^2+I^2}
=i\omega\,\frac{F}{R+iI},
\]
so $Fs-(As+B\omega)\ell(s)=0$ at $s=\pm i\omega$. Thus $Q$ is analytic on the slit plane away from the branch point $0$. Also $\ell(0)=k\ne0$.

---

## 3. The zero-free half-plane and an explicit zero-free strip

**Lemma 3.1.** The function $\ell$ has no zeros in the closed half-plane $\{\Re s\ge0\}$. In fact, with $R_*,r_0,m_0$ from (1.9)--(1.10):
\[
|\ell(i\tau)|\ge m_0\quad(\tau\in\mathbb R),\qquad
|\ell(s)|\ge \frac m4|s|^2\quad(|s|\ge R_*).
\tag{3.1}
\]

**Proof.** For the second inequality, if $r=|s|\ge R_*$, then by (1.9)
\[
a r^\alpha\le \frac m4 r^2,\qquad cr\le\frac m4r^2,\qquad k\le\frac m4r^2,
\]
so $|\ell(s)|\ge m r^2-\frac{3m}{4}r^2=\frac m4r^2$. For the first inequality, if
$|\tau|\le r_0$, then (1.10) gives
\[
\Re\ell(i\tau)=k-m\tau^2+a|\tau|^\alpha\cos\frac{\pi\alpha}{2}
\ge k-m r_0^2-a r_0^\alpha\ge k-\frac k4-\frac k4=\frac k2.
\]
If $|\tau|\ge r_0$, then
\[
\left|\Im\ell(i\tau)\right|
=|\tau|\left(c+a|\tau|^{\alpha-1}\sin\frac{\pi\alpha}{2}\right)
\ge c|\tau|\ge c r_0,
\]
because $\sin(\pi\alpha/2)>0$. Thus (3.1) holds with $m_0=\min\{k/2,cr_0\}$.

It remains to exclude zeros in $\{\Re s>0\}$. Since $\ell(i\tau)\ne0$ and
$\operatorname{Im}\ell(i\tau)$ has the sign of $\tau$, $\ell(i\tau)$ stays in the closed upper/lower half-plane for $\tau\gtrless0$ and $\ell(0)=k>0$. Take the positively oriented boundary of the right half-disk
$D_R=\{\Re s>0,\ |s|<R\}$ with $R>R_*$: the imaginary axis is traversed from
$iR$ down to $-iR$, and the right semicircle from $-iR$ to $iR$
($s=Re^{i\theta}$, $\theta$ increasing from $-\pi/2$ to $\pi/2$).
Along the imaginary axis the continuous argument changes by $2\pi+o(1)$
upward, hence by $-2\pi+o(1)$ downward. On the semicircle,
$\ell(s)=(m+o(1))s^2$ uniformly, so the argument change is exactly the
winding of $ms^2$, namely $+2\pi$. The total winding is an integer multiple of
$2\pi$ and tends to $0$ as $R\to\infty$; hence it is $0$ for all large $R$.
Therefore $\ell$ has no zeros in $D_R$. Letting $R\to\infty$ proves the claim. $\square$

**Lemma 3.2 (explicit zero-free strip).** With $\sigma_0$ defined in (1.12),
\[
\ell(s)\ne0\qquad\text{whenever }\Re s\ge-\sigma_0
\quad\text{and }s\notin(-\infty,0].
\tag{3.2}
\]
More precisely, in the strip $-\sigma_0\le\Re s\le0$ one has
$|\ell(s)|\ge m_0/2$.

**Proof.** By Lemma 3.1 we may assume $|s|<R_*$. Write
$s=-\delta+i\tau$ with $0\le\delta\le\sigma_0\le1$. Then $|\tau|<R_*$ and
\[
\ell(s)-\ell(i\tau)
=m\{s^2-(i\tau)^2\}+c(s-i\tau)+a\{s^\alpha-(i\tau)^\alpha\}.
\]
First,
\[
|m\{s^2-(i\tau)^2\}|=m|\delta^2-2i\delta\tau|
\le m\delta(1+2R_*),\qquad |c(s-i\tau)|=c\delta.
\]
For $0<\alpha<1$ we claim
\[
|s^\alpha-(i\tau)^\alpha|\le \delta^\alpha.
\tag{3.3}
\]
Indeed, parametrize $z(\sigma)=\sigma+i\tau$, $\sigma\in[-\delta,0]$; then
\[
|s^\alpha-(i\tau)^\alpha|
\le \int_{-\delta}^0\alpha|z(\sigma)|^{\alpha-1}\,d\sigma
\le \int_{-\delta}^0\alpha|\sigma|^{\alpha-1}\,d\sigma
=\delta^\alpha,
\]
because $|z(\sigma)|\ge|\sigma|$ and $\alpha-1<0$. (For $\tau=0$ take the limit $\tau\to0^\pm$; the bound is unchanged.) For $1<\alpha<2$, the segment between $i\tau$ and $-\delta+i\tau$ lies in the disk $|z|\le R_*$, so
\[
a|s^\alpha-(i\tau)^\alpha|
\le a\int_{-\delta}^0\alpha|z(\sigma)|^{\alpha-1}\,d\sigma
\le a\alpha R_*^{\alpha-1}\delta .
\]
Combining these bounds with (1.11)--(1.12) gives
\[
|\ell(s)-\ell(i\tau)|
\le D_*\delta+\mathbf 1_{\{\alpha<1\}}\,a\delta^\alpha
\le \frac{m_0}{4}+\mathbf 1_{\{\alpha<1\}}\frac{m_0}{4}
\le \frac{m_0}{2}.
\]
By (3.1), $|\ell(i\tau)|\ge m_0$, hence $|\ell(s)|\ge m_0/2$. $\square$

---

## 4. Contour representation and the branch-cut asymptotics

Put $\Phi(s)=Q(s)/\ell(s)$ as in (2.6). By Lemmas 3.1--3.2, $\Phi$ is analytic on
\[
\Omega:=\{s:\Re s>-\sigma_0\}\setminus(-\infty,0].
\]
It has a removable singularity at $s=\pm i\omega$, and (3.2) removes all zeros of $\ell$ from $\Omega$.

### 4.1 Large-$s$ behaviour

From (2.5)--(2.7), as $|s|\to\infty$ on the slit plane,
\[
\ell(s)=m s^2+O(|s|^\alpha+|s|),\qquad
Q(s)=O(|s|),\qquad
Q'(s)=O(1),\qquad
\ell'(s)=O(|s|).
\tag{4.1}
\]
(For $0<\alpha<1$, $s^{\alpha-1}$ and $s^{\alpha-2}$ decay; for $1<\alpha<2$, the same holds, and the rational term in $Q$ has expansion $O(|s|)$.) Consequently
\[
\Phi(s)=O(|s|^{-1}),\qquad \Phi'(s)=O(|s|^{-2}) \qquad(|s|\to\infty).
\tag{4.2}
\]
Also near $s=0$, the most singular powers in $\Phi$ are
$s^{\alpha-1}$ ($0<\alpha<1$) or $s^{\alpha-2}$ ($1<\alpha<2$), both with exponent $>-1$. Hence for some $\gamma<1$,
\[
|\Phi(s)|=O(|s|^{-\gamma})\qquad(s\to0,\ s\notin(-\infty,0]).
\tag{4.3}
\]

### 4.2 Deforming the Bromwich contour

We record the following standard consequence of Cauchy's theorem; the orientation is fixed by testing on $\Phi(s)=s^\beta$, $-1<\beta<0$, and on rational functions.

**Lemma 4.1.** For every $t>0$,
\[
w(t)=-\frac{1}{2\pi i}\int_0^{\sigma_0}e^{-rt}
\bigl[\Phi(-r+i0)-\Phi(-r-i0)\bigr]\,dr
+\frac{e^{-\sigma_0 t}}{2\pi}\int_{-\infty}^{\infty}
e^{i\tau t}\Phi(-\sigma_0+i\tau)\,d\tau.
\tag{4.4}
\]
Because the coefficients of $\Phi$ are real,
$\Phi(-r-i0)=\overline{\Phi(-r+i0)}$; if
$\varphi(r):=\operatorname{Im}\Phi(-r+i0)$, then
\[
w(t)=-\frac1\pi\int_0^{\sigma_0}e^{-rt}\varphi(r)\,dr
+\frac{e^{-\sigma_0 t}}{2\pi}\int_{-\infty}^{\infty}
e^{i\tau t}\Phi(-\sigma_0+i\tau)\,d\tau.
\tag{4.5}
\]

**Proof.** Deform the Bromwich line $\Re s=\gamma>0$ to the boundary of the slit rectangle
$\{-\sigma_0<\Re s<\gamma,\ |\Im s|<R\}$ with a small circular detour of radius $\varepsilon$ around $0$ and side slits along $(-\sigma_0,0]$. There are no poles in the domain because $\ell$ has no zeros in $\{\Re s\ge-\sigma_0\}$ and the points $\pm i\omega$ are removable. Top and bottom contributions vanish as $R\to\infty$ by $\Phi(s)=O(|s|^{-1})$. The circle around $0$ contributes $o(1)$ as $\varepsilon\to0$ by (4.3). The two sides of the slit give the first term of (4.4) (with the sign obtained from the orientation); the vertical segment $\Re s=-\sigma_0$ gives the second term. $\square$

The vertical term is exponentially small with an explicit constant. Split the integral at $\tau=0$ into the upper and lower branch limits and integrate by parts on each half-line, using $\Phi(-\sigma_0\pm i(\cdot))\to0$ as $|\tau|\to\infty$:
\[
\int_{-\infty}^{\infty}e^{i\tau t}\Phi(-\sigma_0+i\tau)\,d\tau
=\frac{\Phi(-\sigma_0-i0)-\Phi(-\sigma_0+i0)}{it}
-\frac1t\int_{\mathbb R}e^{i\tau t}
\bigl(\text{upper/lower }\Phi'\bigr)\,d\tau .
\]
Consequently
\[
\left|\int_{-\infty}^{\infty}e^{i\tau t}\Phi(-\sigma_0+i\tau)\,d\tau\right|
\le\frac{C_{\mathrm{vert}}+C_{\mathrm{jump}}}{t},
\tag{4.6}
\]
where $C_{\mathrm{jump}}$ accounts for the branch jump at $-\sigma_0$.
Thus, for $t\ge1$,
\[
\left|\frac{e^{-\sigma_0 t}}{2\pi}
\int_{-\infty}^{\infty}e^{i\tau t}\Phi(-\sigma_0+i\tau)\,d\tau\right|
\le \frac{C_{\mathrm{vert}}+C_{\mathrm{jump}}}{2\pi}\,e^{-\eta t}.
\tag{4.7}
\]

### 4.3 Generalized Taylor expansion on the cut

For $|s|\le\rho$ we have
$|cs+ms^2+a s^\alpha|\le 3k/4$ by (1.8), hence (1.13) holds uniformly. Also
$|s^2+\omega^2|\ge 3\omega^2/4$ on $|s|\le\rho$ because $\rho\le\omega/2$. Therefore the explicit numerator $Q$ in (2.7), and hence $\Phi=Q/\ell$, has an absolutely convergent generalized power series (1.14) with real coefficients. For any $E>-1$,
\[
\left|\operatorname{Im}\Phi(-r+i0)
-\sum_{\substack{\gamma<E\\ \gamma\notin\mathbb Z}}
c_\gamma\sin(\pi\gamma)\,r^\gamma\right|
\le M_E r^E,\qquad 0<r\le\rho,
\tag{4.8}
\]
which is (1.16). The reason is simply that for $s=-r+i0$,
$s^\gamma=r^\gamma e^{i\pi\gamma}$, so integer powers $\gamma\in\mathbb Z$ have zero imaginary part, while
$\operatorname{Im}s^\gamma=\sin(\pi\gamma)r^\gamma$ for $\gamma\notin\mathbb Z$; the omitted tail is bounded by
$\sum_{\gamma\ge E}|c_\gamma|r^\gamma\le M_E r^E$ since $r\le\rho\le1$.

We now record the first terms of the expansion. Multiplying (1.13) by (2.7) gives the following; all unlisted terms either are integer powers or have exponent strictly larger than the stated error exponent.

*For $0<\alpha<1$.* When $x_0\ne0$, direct multiplication gives
\[
\Phi(s)=\frac{a x_0}{k}\,s^{\alpha-1}
-\frac{a^2x_0}{k^2}\,s^{2\alpha-1}
+R(s),
\tag{4.9}
\]
where the remainder $R(s)$ has only integer powers or non-integer powers
strictly larger than $2\alpha-1$. When $x_0=0$ and $v_0\ne0$,
\[
\Phi(s)=-\frac{a m v_0}{k^2}\,s^{\alpha}
+\frac{a^2 m v_0}{k^3}\,s^{2\alpha}
+R(s),
\tag{4.10}
\]
where $R(s)$ has only integer powers or non-integer powers strictly larger
than $2\alpha$. If $x_0=v_0=0$, the coefficient of $s^\alpha$ cancels and the first non-integer power is $s^{\alpha+1}$:
\[
\Phi(s)=(\text{analytic at }0)+\text{terms with non-integer exponents }\ge\alpha+1.
\tag{4.11}
\]

*For $1<\alpha<2$.* When $v_0\ne0$,
\[
\Phi(s)=\frac{a v_0}{k}\,s^{\alpha-2}
+\left(\frac{a x_0}{k}-\frac{a c v_0}{k^2}\right)s^{\alpha-1}
+R(s),
\tag{4.12}
\]
where the remainder has only integer powers or non-integer powers strictly
larger than $\alpha-1$. When $v_0=0$ and $x_0\ne0$,
\[
\Phi(s)=\frac{a x_0}{k}\,s^{\alpha-1}
+R(s),
\tag{4.13}
\]
where the remainder has only integer powers or non-integer powers strictly
larger than $\alpha-1$. If $x_0=v_0=0$, again the first non-integer power is $s^{\alpha+1}$.

Let us verify the coefficients in (4.9)--(4.10) and (4.12)--(4.13) quickly. Near $s=0$,
\[
\frac1{\ell(s)}=\frac1k-\frac{cs+ms^2+as^\alpha}{k^2}
+\text{higher powers},
\tag{4.14}
\]
and
\[
Q(s)=P(s)+R(s),\qquad
R(s)=\frac{Fs-(As+B\omega)(k+cs+ms^2+as^\alpha)}{s^2+\omega^2}.
\]
For $0<\alpha<1$, $P(s)=ax_0s^{\alpha-1}+O(1)+O(s)$ and
$R(s)=-\frac{Bk}{\omega}+O(s)+O(s^\alpha)$. The coefficient of
$s^{\alpha-1}$ in $\Phi$ is therefore $ax_0/k$; multiplying the leading term by
$-as^\alpha/k^2$ gives $-a^2x_0/k^2$ at $s^{2\alpha-1}$. If $x_0=0$, the $s^\alpha$-coefficient is
\[
-\frac{Ba}{\omega k}-\frac{a}{k^2}\left(mv_0-\frac{Bk}{\omega}\right)
=-\frac{amv_0}{k^2},
\]
and multiplying it by $-as^\alpha/k^2$ gives $a^2mv_0/k^3$ at $s^{2\alpha}$.
For $1<\alpha<2$, $P(s)=av_0s^{\alpha-2}+ax_0s^{\alpha-1}+O(1)+O(s)$; the same multiplication gives (4.12)--(4.13). Finally, in the case $x_0=v_0=0$ write $\ell=\ell_0+as^\alpha$ with $\ell_0=k+cs+ms^2$, and write
\[
Q(s)=Q_0(s)+h(s)s^\alpha,\qquad
Q_0(0)=-\frac{Bk}{\omega},\quad h(0)=-\frac{aB}{\omega}
=\frac ak Q_0(0),
\]
where $Q_0,h$ are rational functions analytic at $0$. Then
\[
\frac{Q_0+h u}{\ell_0+au}
=\frac{Q_0}{\ell_0}+\sum_{n\ge1}
\left(-\frac a{\ell_0}\right)^n
\left(\frac{Q_0}{\ell_0}-\frac ha\right)u^n
+\text{(terms with positive integer powers of }s\text{ times }u^n),
\qquad u=s^\alpha.
\]
Since $Q_0(0)/\ell_0(0)-h(0)/a=0$, the bracket is $O(s)$; hence every non-integer power is at least $s^{1+\alpha}$, proving (4.11) and its analogue for $1<\alpha<2$.

### 4.4 Inversion of the cut integral

We use the elementary identity, valid for every real $\beta>-1$, $\beta\notin\mathbb Z$,
\[
-\frac1\pi\int_0^\infty e^{-rt}\sin(\pi\beta)\,r^\beta\,dr
=\frac{t^{-\beta-1}}{\Gamma(-\beta)}.
\tag{4.15}
\]
It follows from $\int_0^\infty e^{-rt}r^\beta dr=\Gamma(\beta+1)t^{-\beta-1}$ and the reflection formula
$\Gamma(\beta+1)\Gamma(-\beta)=-\pi/\sin(\pi\beta)$.

Now insert (4.8) into the first term of (4.5). For a term $c_\gamma s^\gamma$ with $\gamma\notin\mathbb Z$,
\[
-\frac1\pi\int_0^\infty e^{-rt}c_\gamma\sin(\pi\gamma)r^\gamma\,dr
=c_\gamma\frac{t^{-\gamma-1}}{\Gamma(-\gamma)}.
\tag{4.16}
\]
The cut integral in (4.5) stops at $\sigma_0$; extending the leading term(s) to $\infty$ introduces the tail bounded by $C_{\mathrm{tail}}e^{-\eta t}$ by (1.19). On $[\rho,\sigma_0]$, the integrand is controlled by $\sigma_0 C_{\mathrm{seg}}e^{-\rho t}$; on $[0,\rho]$, the remainder in (4.8) gives $M_E\Gamma(E+1)t^{-(E+1)}/\pi$. Together with the vertical bound (4.7), this proves all the estimates in Theorem 1.1.

Let us spell out the leading terms:
* $0<\alpha<1$, $x_0\ne0$: the $s^{\alpha-1}$ term gives
  \[
  c_{\mathrm{lead}}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
  =\frac{ax_0}{k\Gamma(1-\alpha)}t^{-\alpha};
  \]
  the next non-integer exponent is $2\alpha-1$, so (1.16) with $E=2\alpha-1$ gives $O(t^{-2\alpha})$.
* $0<\alpha<1$, $x_0=0$, $v_0\ne0$: the $s^\alpha$ term gives
  \[
  -\frac{amv_0}{k^2}\frac{t^{-(\alpha+1)}}{\Gamma(-\alpha)}
  =\frac{am\alpha v_0}{k^2\Gamma(1-\alpha)}t^{-(\alpha+1)}
  \]
  because $\Gamma(-\alpha)=-\Gamma(1-\alpha)/\alpha$. The next non-integer power is $2\alpha$, giving $O(t^{-(2\alpha+1)})$.
* $0<\alpha<1$, $x_0=v_0=0$: the first non-integer power is $\alpha+1$, giving $O(t^{-(\alpha+2)})$.
* $1<\alpha<2$, $v_0\ne0$: the $s^{\alpha-2}$ term gives
  \[
  \frac{av_0}{k}\frac{t^{-(\alpha-1)}}{\Gamma(2-\alpha)};
  \]
  the next non-integer exponent is $\alpha-1$, giving $O(t^{-\alpha})$.
* $1<\alpha<2$, $v_0=0$, $x_0\ne0$: the $s^{\alpha-1}$ term gives
  $\frac{ax_0}{k\Gamma(1-\alpha)}t^{-\alpha}$; the next non-integer exponent is $\alpha$, giving $O(t^{-(\alpha+1)})$.
* $1<\alpha<2$, $x_0=v_0=0$: first non-integer power $\alpha+1$, giving $O(t^{-(\alpha+2)})$.

This proves Theorem 1.1.

### 4.5 Integer endpoints

For $\alpha=1$, ${}^{C}D_{0+}^1=\partial_t$ and $D_T^1=\partial_t$, so (1.1) and (1.3) are the classical problems
$m x''+(a+c)x'+kx=F\cos\omega t$ and the same for $y$. Hence $w=x-y$ solves the homogeneous ODE
$mw''+(a+c)w'+kw=0$ with initial values $w(0)=x_0-y(0)$, $w'(0)=v_0-y'(0)$. The roots of
$m s^2+(a+c)s+k$ are $(-\gamma\pm\sqrt{\gamma^2-4mk})/(2m)$ with $\gamma=a+c$; both have negative real part and the slowest decay rate is $\lambda_*$ in (1.27) with $(M,C)=(m,a+c)$. The repeated-root case adds a factor $1+t$. At $\alpha=2$, ${}^{C}D_{0+}^2=\partial_t^2$ and the equation becomes $(m+a)x''+cx'+kx=F\cos\omega t$; the same argument with $(M,C)=(m+a,c)$ gives (1.28). $\square$

---

## 5. Verification

The deterministic script `verify.py` (found in this directory; run with Python 3) performs:
1. symbolic/numerical checks of the periodic first-harmonic response and positivity of $I(\alpha)$;
2. cancellation of the periodic poles of $\Phi(s)$ at $s=\pm i\omega$;
3. symbolic generalized-series checks of all leading and second coefficients in (4.9)--(4.13), including the cancellation of the $s^\alpha$ term when $x_0=v_0=0$;
4. the branch-cut Gamma identity (4.15);
5. grid checks of the explicit zero-free-strip constants (1.8)--(1.12) and of the location of the characteristic roots;
6. high-precision numerical inverse Laplace (Talbot) checks of the sharp leading terms in (1.20), (1.21), (1.23), (1.24) and of the rate $t^{-(\alpha+2)}$ in the all-zero cases;
7. exact classical ODE checks at $\alpha=1,2$;
8. a contour-decomposition sanity check of (4.5).

Its saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 6. What remains outside this note

The nonlinear transient for $g\ne0$ in (1.1) is not covered. In particular the question of convergence and of a decay rate uniform over the dissipative class (G) of Part V remains open. Also, our explicit rate $\eta$ is deliberately conservative (it comes from the elementary strip Lemma 3.2); replacing $-\sigma_0$ by a line just to the left of the finite zeros of $\ell$ would give the sharper exponential rate
$\min_{j}\{-\Re z_j\}$ in (4.7), while the algebraic leading terms and their coefficients are unchanged.
