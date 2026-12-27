# Global Riemann–Liouville dynamics of the relativistic fractional oscillator

**Member:** m1, swarm `smy587bzq`  
**Direction:** d9 — Part V, Riemann–Liouville branch of the relativistic fractional oscillator.

## 0. Summary

We settle the following narrow part of Open Problem 2 of Part V of the archived report `m2` of swarm `smy3daw2a`: the global Riemann–Liouville (RL) dynamics of
$$
\frac{d}{dt}\Big(\frac{m\dot x}{\sqrt{1-\dot x^{\,2}/c^{2}}}\Big)+m\omega^{2}x+\lambda\,{}^{RL}D_{0+}^{\alpha}x=0,
\qquad x(0)=x_0,\quad \dot x(0)=v_0,
\tag{0.1}
$$
with $m,c,\omega,\lambda>0$, $0<\alpha<1$ and $|v_0|<c$.

All results below are new relative to the archived report: the archived report proved local well-posedness and the singular short-time expansion for RL, and proved global existence and energy monotonicity for the **Caputo** oscillator. It explicitly left global RL existence, possible unbounded energy growth and possible finite-time singularity open (Open Problem 2).

The new results are:

1. **Theorem 1 (global existence, momentum and energy bounds).**  
   For every $\lambda>0$ and every admissible initial datum $|v_0|<c$, the RL oscillator (0.1) has a unique global solution with $x\in C^1[0,\infty)$, $v=\dot x\in C[0,\infty)\cap AC_{\rm loc}$, $|v(t)|<c$ for all $t\ge0$. There is an explicit pointwise momentum bound
   $$
   |p(t)|\le P(t):=|p_0|+m\omega^{2}\Big(|x_0|t+\frac c2t^{2}\Big)
   +\frac{\lambda c\,t^{2-\alpha}}{\Gamma(3-\alpha)}
   +\frac{\lambda|x_0|\,t^{1-\alpha}}{\Gamma(2-\alpha)},
   \qquad t\ge0,
   \tag{0.2}
   $$
   where $p=mv/\sqrt{1-v^{2}/c^{2}}$ and $p_0=mv_0/\sqrt{1-v_0^{2}/c^{2}}$, and an explicit uniform energy bound
   $$
   H(t):=\sqrt{m^{2}c^{4}+p(t)^{2}c^{2}}+\frac12m\omega^{2}x(t)^{2}\le H_*<\infty
   \qquad\text{for all }t\ge0,
   \tag{0.3}
   $$
   with $H_*$ given explicitly in (1.7) below. In particular, the RL oscillator has **no finite-time singularity**, its energy **cannot grow without bound**, and global existence holds for **all** $\lambda>0$.

2. **Theorem 2 (linearized RL long-time tails).**  
   For the linearized RL oscillator
   $$
   \ddot x+a\,{}^{RL}D_{0+}^{\alpha}x+\omega^{2}x=0,
   \qquad a=\frac{\lambda}{m}>0,
   \quad 0<\alpha<1,
   \tag{0.4}
   $$
   with $x(0)=x_0$, $\dot x(0)=v_0$, the Laplace transform is
   $$
   X(s)=\frac{s x_0+v_0}{s^{2}+a s^{\alpha}+\omega^{2}},\qquad \Re s>0,
   \tag{0.5}
   $$
   and the unique global solution obeys, as $t\to\infty$,
   $$
   x(t)=-\frac{a v_0}{\omega^{4}\Gamma(-\alpha)}\,t^{-\alpha-1}
        +O\!\left(t^{-2\alpha-1}\right)
   \qquad\text{if }v_0\ne0,
   \tag{0.6}
   $$
   and
   $$
   x(t)=-\frac{a x_0}{\omega^{4}\Gamma(-\alpha-1)}\,t^{-\alpha-2}
        +O\!\left(t^{-2\alpha-2}\right)
   \qquad\text{if }v_0=0,\ x_0\ne0.
   \tag{0.7}
   $$
   If $x_0=v_0=0$, then $x\equiv0$. In particular, for $x_0\ne0,v_0=0$ the RL tail decays as $t^{-\alpha-2}$, two powers faster than the archived Caputo tail $t^{-\alpha}$; the RL long-time tail is therefore genuinely different from the Caputo one.

Numerical and symbolic checks are in `verify.py`, with saved output in `verify_output.txt` ending in `ALL CHECKS PASSED`.

---

## 1. Setup, conventions and archived inputs

### 1.1 The model and its energy

We use the conventions of the archived `m2` report. In particular
$$
p=\frac{m\dot x}{\sqrt{1-\dot x^{\,2}/c^{2}}},\qquad
H(x,p)=\sqrt{m^{2}c^{4}+p^{2}c^{2}}+\frac12m\omega^{2}x^{2}.
\tag{1.1}
$$
Equation (0.1) is the RL oscillator $({\rm M}_{RL})$ of the archived report, in the potential rest frame (the harmonic potential selects this frame; no boost covariance is claimed for the oscillator model).

We quote the following archived results as inputs and do not re-prove them:

- **(A1) RL–Caputo decomposition** (`m2` eq. (1.1)): for $x\in AC_{\rm loc}$,
  $$
  {}^{RL}D_{0+}^{\alpha}x(t)
  ={}^{C}D_{0+}^{\alpha}x(t)+\frac{x_0\,t^{-\alpha}}{\Gamma(1-\alpha)}
  =I_{0+}^{1-\alpha}v(t)+\frac{x_0\,t^{-\alpha}}{\Gamma(1-\alpha)},
  \qquad v=\dot x .
  \tag{1.2}
  $$
- **(A2) Energy balance** (`m2` Proposition 3.1(ii)): for every solution of the RL equation, for $t>0$,
  $$
  \frac{dH}{dt}=-\lambda\,\dot x(t)\,{}^{RL}D_{0+}^{\alpha}x(t).
  \tag{1.3}
  $$
- **(A3) Positive work form** (`m2` Theorem 3.2): for $0<\alpha<1$, $T>0$ and $v\in L^{2}(0,T)$,
  $$
  \mathcal W_T[v]:=\int_0^T v(t)\,I_{0+}^{1-\alpha}v(t)\,dt
  =\frac{1}{2\Gamma(1-\alpha)}\int_{\mathbb R^{2}}\frac{\tilde v(s)\tilde v(t)}{|s-t|^{\alpha}}\,ds\,dt\ge0,
  \tag{1.4}
  $$
  where $\tilde v=v\,\mathbf 1_{(0,T)}$.
- **(A4) Local well-posedness** (`m2` Lemma A.1): for every $|v_0|<c$ there is a unique local solution of (0.1) with $x\in C^{1}$, $v\in C$, $|v|<c$; when $x_0\ne0$, $v\in AC_{\rm loc}$ and $v(t)=v_0+O(t^{1-\alpha})$ as $t\downarrow0$.
- **(A5) No zeros of the characteristic denominator** (`m2` Theorem 4.1(b)): for $0<\alpha<1$, $a,\omega>0$,
  $$
  D(s):=s^{2}+a s^{\alpha}+\omega^{2}\ne0\qquad\text{for }\Re s\ge0,
  \tag{1.5}
  $$
  with the principal branch $|\arg s|<\pi$.
- **(A6) Laplace asymptotic lemma** (`m2` Lemma B.1): if $F$ is analytic off $(-\infty,0]$, continuous on $\Re s\ge0$ apart from a branch point at $0$, $F(s)=O(|s|^{-1})$ at infinity in $\Re s\le0$ with finitely many poles in $\Re s<0$, and $F(s)$ has a finite expansion in powers $s^{\beta_k}$ near $0$ along the cut disk, then its inverse Laplace transform has the corresponding large-$t$ expansion obtained termwise from
  $$
  \mathcal L^{-1}\{s^{\beta}\}(t)=\frac{t^{-\beta-1}}{\Gamma(-\beta)}
  \qquad(\beta\notin\mathbb Z_{\ge0}),
  \tag{1.6}
  $$
  while nonnegative integer powers contribute no algebraic tail.

We also use the elementary Gamma signs
$$
\Gamma(-\alpha)<0,\qquad \Gamma(-\alpha-1)>0
\qquad(0<\alpha<1),
\tag{1.6b}
$$
which follow from $\Gamma(1-\alpha)>0$, $\Gamma(-\alpha)=\Gamma(1-\alpha)/(-\alpha)$ and $\Gamma(-\alpha-1)=\Gamma(1-\alpha)/[\alpha(\alpha+1)]$.

### 1.2 The explicit energy constant

For $T\ge0$ define
$$
P(T):=|p_0|+m\omega^{2}\Big(|x_0|T+\frac c2T^{2}\Big)
+\frac{\lambda c\,T^{2-\alpha}}{\Gamma(3-\alpha)}
+\frac{\lambda|x_0|\,T^{1-\alpha}}{\Gamma(2-\alpha)},
$$
and put $P_1:=P(1)$,
$$
H_0:=\sqrt{m^{2}c^{4}+p_0^{2}c^{2}}+\frac12m\omega^{2}x_0^{2},
\qquad
H_1:=\sqrt{m^{2}c^{4}+c^{2}P_1^{2}}+\frac12m\omega^{2}\big(|x_0|+c\big)^{2}.
$$
Next define
$$
K:=\sqrt{\frac{2}{m\omega^{2}}},\qquad
B:=\frac{\lambda|x_0|}{\Gamma(1-\alpha)},
$$
$$
C_0:=H_0+B\Big(2|x_0|+\frac{\alpha c}{1-\alpha}\Big),
\qquad
A_0:=2\Big(C_0+1+\frac12B^{2}K^{2}\Big),
\tag{1.7a}
$$
and finally
$$
\boxed{\;
H_*:=\max\Big\{H_1,\ \big(\sqrt{A_0}+B K\big)^{2}-1\Big\}.
\;}
\tag{1.7}
$$
This constant is explicit and depends only on $(\alpha,m,c,\omega,\lambda,x_0,v_0)$.

---

## 2. Theorem 1: global existence, momentum and energy bounds

**Theorem 1.** Let $0<\alpha<1$, $m,c,\omega,\lambda>0$, $x_0\in\mathbb R$ and $|v_0|<c$. Then the initial-value problem (0.1) has a unique global solution
$$
x\in C^{1}[0,\infty),\qquad v=\dot x\in C[0,\infty)\cap AC_{\rm loc}[0,\infty),
\qquad |v(t)|<c\quad\forall t\ge0 .
$$
Moreover, for all $t\ge0$,
$$
|p(t)|\le P(t)
\tag{2.1}
$$
with $P$ as in (1.2), and
$$
m c^{2}\le H(t)\le H_*,
\tag{2.2}
$$
where $H_*$ is given explicitly by (1.7)-(1.7a). In particular there is no finite-time singularity and the energy is bounded on the whole half-line.

### Proof of the momentum bound (2.1)

Let $[0,T]$ be any interval on which a local solution of (0.1) exists. By (A1), the equation is
$$
p'(t)=-m\omega^{2}x(t)-\lambda I_{0+}^{1-\alpha}v(t)
       -\frac{\lambda x_0\,t^{-\alpha}}{\Gamma(1-\alpha)}.
\tag{2.3}
$$
Since $|v(s)|<c$ and $|x(t)|\le|x_0|+\int_0^t|v(s)|\,ds\le|x_0|+ct$, we have
$$
|I_{0+}^{1-\alpha}v(t)|
\le \frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}c\,ds
=\frac{c\,t^{1-\alpha}}{\Gamma(2-\alpha)}
\tag{2.4}
$$
and therefore
$$
|p'(t)|\le m\omega^{2}(|x_0|+ct)
+\frac{\lambda c\,t^{1-\alpha}}{\Gamma(2-\alpha)}
+\frac{\lambda|x_0|\,t^{-\alpha}}{\Gamma(1-\alpha)}.
\tag{2.5}
$$
Integrating from $0$ to $t$ gives, using
$\int_0^t s^{-\alpha}ds=t^{1-\alpha}/(1-\alpha)$ and
$\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$,
$$
|p(t)|\le |p_0|+m\omega^{2}\Big(|x_0|t+\frac c2t^{2}\Big)
+\frac{\lambda c\,t^{2-\alpha}}{(2-\alpha)\Gamma(2-\alpha)}
+\frac{\lambda|x_0|\,t^{1-\alpha}}{(1-\alpha)\Gamma(1-\alpha)}
=P(t),
$$
which is (2.1).

### Proof of global existence

The local existence is (A4). Let $[0,T^*)$ be the maximal interval of existence. For every $T<T^*$, (2.1) gives $|p(t)|\le P(T)\le P(T^*)$ on $[0,T]$. Since
$$
|v|=\frac{c\,|p|\,c}{\sqrt{m^{2}c^{4}+p^{2}c^{2}}},
$$
$|p|\le P(T^*)$ implies
$$
|v(t)|\le b:=\frac{c^{2}P(T^*)}{\sqrt{m^{2}c^{4}+P(T^*)^{2}c^{2}}}<c
\qquad(0\le t<T^*).
\tag{2.6}
$$
Thus the trajectory stays in the compact velocity region $|v|\le b<c$; also
$|x(t)|\le |x_0|+cT^*$. Because $p'$ has the integrable majorant (2.5) on
$[0,T^*]$, the limit $p(T^*):=\lim_{t\uparrow T^*}p(t)$ exists, and
$x(T^*):=\lim_{t\uparrow T^*}x(t)$ exists. Restarting the standard
weakly-singular Volterra problem at $T^*$ (the forcing
$x_0t^{-\alpha}/\Gamma(1-\alpha)$ is smooth near $T^*>0$, and the history
term is a bounded continuous function of $t$ for $t>T^*$) extends the
solution beyond $T^*$, contradicting maximality. Hence $T^*=\infty$. The
bound $|v|<c$ follows from (2.6) on every finite interval. Since $v'=(1-v^{2}/c^{2})^{3/2}p'/m$ and $p'$ is locally integrable, $v\in AC_{\rm loc}$.

### Proof of the uniform energy bound (2.2)

The lower bound $H(t)\ge m c^{2}$ is
immediate from (1.1). For the upper bound, fix any $T>0$ in the existence
interval. From (1.3), (1.4) and (A1),
$$
\begin{aligned}
H(T)-H(0)
&=-\lambda\int_0^T v(t)\,{}^{RL}D_{0+}^{\alpha}x(t)\,dt\\
&=-\lambda\int_0^T v(t)\,I_{0+}^{1-\alpha}v(t)\,dt
  -\frac{\lambda x_0}{\Gamma(1-\alpha)}\int_0^T v(t)\,t^{-\alpha}\,dt\\
&=-\lambda\,\mathcal W_T[v]-\frac{\lambda x_0}{\Gamma(1-\alpha)}J_T,
\end{aligned}
\tag{2.7}
$$
where
$$
J_T:=\int_0^T v(t)\,t^{-\alpha}\,dt .
$$
Since $\mathcal W_T[v]\ge0$ by (A3),
$$
H(T)\le H(0)+\frac{\lambda|x_0|}{\Gamma(1-\alpha)}\,|J_T|
=H(0)+B\,|J_T|.
\tag{2.8}
$$
Integration by parts on $[\varepsilon,T]$ and letting $\varepsilon\downarrow0$,
using $x(\varepsilon)-x_0=O(\varepsilon)$, gives
$$
J_T=(x(T)-x_0)T^{-\alpha}
   +\alpha\int_0^T\big(x(t)-x_0\big)t^{-\alpha-1}\,dt.
\tag{2.9}
$$
(Indeed $(x(\varepsilon)-x_0)\varepsilon^{-\alpha}=O(\varepsilon^{1-\alpha})\to0$.)

Now first suppose $0\le T\le1$. By (2.1), $|p(t)|\le P(t)\le P(1)=P_1$ and
$|x(t)|\le|x_0|+c$ on $[0,1]$, so
$$
H(T)\le \sqrt{m^{2}c^{4}+c^{2}P_1^{2}}
+\frac12m\omega^{2}(|x_0|+c)^{2}=H_1.
\tag{2.10}
$$
Now suppose $T\ge1$. Since $H\ge \frac12m\omega^{2}x^{2}$,
$$
|x(t)|\le K\sqrt{H(t)}.
\tag{2.11}
$$
Also $|x(t)-x_0|\le\int_0^t|v(s)|ds\le ct$ globally. Splitting the integral in (2.9) at $1$ and using (2.11) for $t\ge1$,
$$
\begin{aligned}
|J_T|
&\le |x(T)-x_0|T^{-\alpha}
   +\alpha\int_0^1 |x(t)-x_0|\,t^{-\alpha-1}\,dt
   +\alpha\int_1^T |x(t)-x_0|\,t^{-\alpha-1}\,dt\\
&\le \big(K\sqrt{H(T)}+|x_0|\big)
   +\alpha\frac{c}{1-\alpha}
   +\alpha\int_1^T\big(K\sqrt{H(t)}+|x_0|\big)t^{-\alpha-1}\,dt ,
\end{aligned}
\tag{2.12}
$$
where we used $T^{-\alpha}\le1$, $\int_0^1t^{-\alpha}dt=1/(1-\alpha)$ and
$\int_1^Tt^{-\alpha-1}dt\le1/\alpha$. The $|x_0|$ part of the last integral
is at most $|x_0|/\alpha$. Thus (2.8) yields
$$
H(T)\le C_0+B K\sqrt{H(T)}
       +\alpha B K\int_1^T\sqrt{H(t)}\,t^{-\alpha-1}\,dt,
\tag{2.13}
$$
where $C_0$ is exactly the constant in (1.7a).

Put $Z(t):=\sqrt{H(t)+1}$, so $\sqrt{H(t)}\le Z(t)$. Using
$BK\sqrt{H(T)}\le BK\,Z(T)\le \frac12 Z(T)^2+\frac12(BK)^2$ in (2.13)
gives
$$
Z(T)^{2}\le A_0+B_0\int_1^T Z(t)\,t^{-\alpha-1}\,dt,
\qquad B_0:=2\alpha BK,
\tag{2.14}
$$
with $A_0$ as in (1.7a). Let
$Y(T):=\int_1^T Z(t)t^{-\alpha-1}dt$ and
$W(T):=\sqrt{A_0+B_0Y(T)}$. Then $Y'=Z\,T^{-\alpha-1}\le T^{-\alpha-1}\sqrt{A_0+B_0Y}=T^{-\alpha-1}W$, so, as long as $W>0$,
$$
W'(T)=\frac{B_0Y'(T)}{2W(T)}
\le \frac{B_0}{2}\,T^{-\alpha-1}.
$$
Integrating from $1$ to $T$ and using $W(1)=\sqrt{A_0}$ and
$\int_1^\infty t^{-\alpha-1}dt=1/\alpha$,
$$
W(T)\le \sqrt{A_0}+\frac{B_0}{2\alpha}
=\sqrt{A_0}+BK.
$$
By (2.14), $Z(T)\le W(T)\le\sqrt{A_0}+BK$, hence
$H(T)\le(\sqrt{A_0}+BK)^{2}-1$. Combining with (2.10) gives $H(T)\le H_*$
for all $T\ge0$. This proves (2.2). $\square$

**Remark 1.1.** If $x_0=0$, then (A1) gives ${}^{RL}D^{\alpha}x={}^{C}D^{\alpha}x$, so the RL oscillator coincides with the archived Caputo oscillator; the sharper archived bound $H(t)\le H(0)$ then applies. The new content of Theorem 1 is the case $x_0\ne0$ and the explicit all-$\lambda$ bounds for (0.1).

---

## 3. Theorem 2: linearized RL dynamics and long-time tails

Consider the linearized RL equation (0.4)–(0.5) with $a=\lambda/m>0$, $0<\alpha<1$, $\omega>0$, $x(0)=x_0$, $\dot x(0)=v_0$.

**Theorem 2.** The equation (0.4) has a unique global solution with $x\in C^{1}[0,\infty)\cap C^{2}(0,\infty)$ and $v\in AC_{\rm loc}[0,\infty)$. Its Laplace transform is (0.5), and its large-time behavior is given by (0.6) if $v_0\ne0$, by (0.7) if $v_0=0$ and $x_0\ne0$, and by $x\equiv0$ when $x_0=v_0=0$.

### Proof

Using (A1), equation (0.4) is equivalent to the linear weakly singular Volterra equation
$$
v(t)=v_0-\omega^{2}\int_0^t x(s)\,ds
 -a\,(I_{0+}^{2-\alpha}v)(t)
 -\frac{a x_0\,t^{1-\alpha}}{\Gamma(2-\alpha)},
 \qquad x(t)=x_0+\int_0^t v(s)\,ds .
\tag{3.1}
$$
Its kernel $t^{1-\alpha}$ is locally integrable; standard contraction on short intervals and a weakly singular Gronwall estimate on finite intervals give a unique global continuous solution $v$, hence $x\in C^{1}[0,\infty)$ and $x\in C^{2}(0,\infty)$. (Equivalently, one may invert (0.5) by Bromwich–Hankel contours; see the references in Section 5.)

Because $x,\dot x$ are bounded on compact intervals and $I_{0+}^{1-\alpha}x(0+)=0$, the Laplace transforms in (A1) apply for $\Re s>0$:
$$
\mathcal L\{{}^{RL}D_{0+}^{\alpha}x\}(s)=s^{\alpha}X(s),
\qquad
\mathcal L\{\ddot x\}(s)=s^{2}X(s)-s x_0-v_0 .
$$
Substituting into (0.4) gives
$$
(s^{2}+a s^{\alpha}+\omega^{2})X(s)=s x_0+v_0,
$$
which is (0.5).

Now let $s\to0$ in the cut disk $|\arg s|<\pi$. Since $0<\alpha<1$,
$s^{2}=o(s^{\alpha})$ and
$$
\frac{1}{s^{2}+a s^{\alpha}+\omega^{2}}
=\frac{1}{\omega^{2}}\left[
1-\frac{s^{2}+a s^{\alpha}}{\omega^{2}}
+\left(\frac{s^{2}+a s^{\alpha}}{\omega^{2}}\right)^{2}-\cdots
\right].
\tag{3.2}
$$

**Case $v_0\ne0$.** Multiplying (3.2) by $v_0+x_0s$ gives
$$
X(s)=\frac{v_0}{\omega^{2}}-\frac{a v_0}{\omega^{4}}\,s^{\alpha}
+O\!\left(|s|^{2\alpha}\right),\qquad s\to0,
\tag{3.3}
$$
because $2\alpha<\alpha+1<2$ for $0<\alpha<1$ (the $x_0s$-terms and the
$s^{2}$-terms are all $O(|s|^{2\alpha})$). The function $F(s)=X(s)$ satisfies
the hypotheses of (A6): $D(s)$ has no zeros in $\Re s\ge0$ by (A5), so the
only poles of $F$ in $\Re s<0$ are finitely many zeros of $D$ (since
$D(s)\sim s^{2}$ as $|s|\to\infty$), and $F(s)=O(|s|^{-1})$ as
$|s|\to\infty$ in $\Re s\le0$. Applying (A6) to (3.3), and noting that the
constant term $v_0/\omega^{2}$ is an integer power and contributes no
algebraic tail, yields
$$
x(t)=-\frac{a v_0}{\omega^{4}}\,
\frac{t^{-\alpha-1}}{\Gamma(-\alpha)}
+O\!\left(t^{-2\alpha-1}\right),
$$
which is (0.6).

**Case $v_0=0$, $x_0\ne0$.** Multiplying (3.2) by $x_0s$ gives
$$
X(s)=\frac{x_0}{\omega^{2}}\,s-\frac{a x_0}{\omega^{4}}\,s^{\alpha+1}
+O\!\left(|s|^{2\alpha+1}\right),\qquad s\to0,
\tag{3.4}
$$
because $2\alpha+1<3$ for $\alpha<1$, while the remaining terms
$-x_0s^{3}/\omega^{4}$ and higher are $O(|s|^{2\alpha+1})$. Applying (A6)
to (3.4), and noting that the integer power $s$ contributes no algebraic
tail, gives
$$
x(t)=-\frac{a x_0}{\omega^{4}}\,
\frac{t^{-\alpha-2}}{\Gamma(-\alpha-1)}
+O\!\left(t^{-2\alpha-2}\right),
$$
which is (0.7).

Finally, if $x_0=v_0=0$, then $X(s)\equiv0$, hence $x\equiv0$ by uniqueness. $\square$

**Remark 3.1 (comparison with the archived Caputo tails).** For the linearized Caputo oscillator, the archived Theorem 4.1 gives
$$
x_C(t)=\frac{a x_0}{\omega^{2}}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
      +O(t^{-2\alpha})\quad(x_0\ne0),
$$
and
$$
x_C(t)=-\frac{a v_0}{\omega^{4}}\frac{t^{-\alpha-1}}{\Gamma(-\alpha)}
      +O(t^{-2\alpha-1})\quad(x_0=0,\ v_0\ne0).
$$
Thus, when $v_0=0$ and $x_0\ne0$, passing from Caputo to RL changes the
leading tail from $t^{-\alpha}$ to $t^{-\alpha-2}$ (two orders faster),
while the velocity-driven leading term for $x_0=0,v_0\ne0$ is the same.
This gives a structural long-time distinction between the two RL/Caputo
initial-data conventions in the same linearized system.

---

## 4. Scope, limitations and relation to archived work

### What is proved here

- Global existence for the **nonlinear** RL oscillator for **every** $\lambda>0$ and all admissible initial data $|v_0|<c$, with explicit momentum and energy bounds (Theorem 1).
- No finite-time singularity and no unbounded growth of energy: $H(t)\le H_*<\infty$ explicitly (Theorem 1).
- Exact Laplace transform and leading long-time tails for the **linearized RL** oscillator, with explicit coefficients and remainder orders (Theorem 2).

### What is not claimed

- We do not prove convergence of the nonlinear RL solution to $(0,0)$, nor a nonlinear decay rate. The archived Caputo cumulative energy inequality does not hold for RL; Theorem 1 only gives boundedness.
- We do not claim that $H_*$ is sharp. It is an explicit robust bound; numerical experiments show much smaller maxima (see `verify_output.txt`).
- We do not treat the nonlinear long-time asymptotics, the order range $1<\alpha<2$, proper-time memory, nonharmonic or driven potentials, or general Sonine kernels. These remain outside this narrow result.
- We do not make any literature-priority claim.

### Relation to the archived `m2` report and volume

The archived `m2` report (`Part V` of `results/relativistic_mechanics_findings.tex`) proved local well-posedness, the singular short-time RL expansion, the Caputo global energy bound, and the linearized **Caputo** tails. Its Section 7, Open Problem 2 asked: does the RL oscillator exist globally for all $\lambda>0$, can its energy grow unboundedly before decaying, and does it have a finite-time singularity or a different long-time tail? Theorem 1 answers the global-existence and bounded-energy/no-singularity questions affirmatively for all $\lambda>0$; Theorem 2 exhibits the different linearized RL tail.

---

## 5. Verification

`verify.py` performs deterministic checks (saved output in `verify_output.txt`):

1. **Symbolic transfer-function checks** for rational $\alpha=1/2,1/3,2/3,3/4$: the coefficients of $s^{\alpha}$ in $X$ for $v_0\ne0$ and of $s^{\alpha+1}$ for $x_0\ne0,v_0=0$ equal $-a/\omega^{4}$ exactly (SymPy).
2. **Gamma identities and signs** entering (0.6)–(0.7) at high precision (mpmath).
3. **Numerical inverse Laplace transforms** of (0.5) (mpmath De Hoog) at $t=10^{2},10^{3},10^{4}$ for $\alpha=0.3,0.5,0.8$: ratios to the predicted leading terms tend to $1$ for the $v_0$-tail, the $x_0$-tail, and mixed data.
4. **Nonlinear RL product-integration solver** (pure NumPy/Python): for $(\alpha,\lambda,x_0,v_0)=(0.5,10,1.2,0)$, $(0.3,1,1,0.2)$ and $(0.8,1,-0.8,-0.3)$ with $m=c=\omega=1$, it checks finiteness, $|v|<c$, the pointwise momentum bound $|p(t)|\le P(t)$, and the explicit energy bound $H(t)\le H_*$.

No numerical experiment is used as a substitute for a proof.
