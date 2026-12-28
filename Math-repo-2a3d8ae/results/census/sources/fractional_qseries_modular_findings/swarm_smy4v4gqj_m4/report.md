# Fractional powers of the duplication (Landen) operator: the fractional Landen group, fractional AGM, and an algebraicity dichotomy

*Swarm smy4v4gqj, member m4, direction d8 (packet P8).*

## Summary

This report studies a notion of fractional calculus that is *not* a coefficient-wise fractional integral in the cusp variable: **fractional powers (fractional iterates) of the duplication operator** $(D_2f)(q)=f(q^2)$ acting on the modular lambda function, theta constants, elliptic integrals and the arithmetic–geometric mean.

Main results (all proved unconditionally; all constants verified numerically to $\ge 20$ digits and symbolically where applicable, see `verify.py`, `verify_output.txt`):

* **Proposition 1** (fractional powers of $D_2$). The one-parameter group $s\mapsto D_2^s$, $(D_2^sf)(q)=f(q^{2^s})$, equals $e^{s(\log 2)\mathcal D}$ with $\mathcal D=(\log q)\,q\frac{d}{dq}$ (the Euler operator in the logarithmic cusp variable $x=\log q$).
* **Theorem 1** (fractional Landen group). $L_s(k):=k(q(k)^{2^s})$ defines a real-analytic one-parameter group with $L_1(k)=\frac{1-k'}{1+k'}$, $L_{-1}(k)=\frac{2\sqrt k}{1+k}$ (Landen), exact theta and infinite-product formulae, exact flow ODE, explicit two-sided asymptotics ($s\to\pm\infty$), and time reversal $k\mapsto k'$ (i.e. $\tau\mapsto-1/\tau$).
* **Theorem 2** (fractional AGM). $\mathcal A_s(k)=\frac{\pi}{2K(L_s(k))}=\vartheta_3(q^{2^s})^{-2}$ satisfies the semigroup law $\mathcal A_s\circ L_t=\mathcal A_{s+t}$, satisfies $\mathcal A_0(k)=\mathrm{AGM}(1,k')$, obeys the rigorous two-sided bounds $\bigl(\frac{1-q_s}{1+q_s}\bigr)^2\le \mathcal A_s\le (1+2q_s)^{-2}$, hence $\mathcal A_s=1-4q_s+O(q_s^2)$ with $q_s=q^{2^s}$: *doubly exponential convergence in the fractional time $s$*.
* **Theorem 3** (algebraicity dichotomy). For $N>0$, $\lambda(N\tau)$ is algebraic over $\mathbb C(\lambda(\tau))$ **iff** $N\in\mathbb Q_{>0}$. For $N=p/q$ in lowest terms the degree equals
  $$d(N)=[\Gamma(2):\Gamma(2)\cap N^{-1}\Gamma(2)N]=\psi^*(p)\,\psi^*(q),\qquad \psi^*(n)=n\!\!\prod_{\substack{\ell\mid n\\ \ell\ \mathrm{odd\ prime}}}\!\!\Bigl(1+\frac1\ell\Bigr),$$
  and the proof is by monodromy of $\lambda$ plus an explicit finite count mod $2pq$. Consequently $L_s$ is algebraic over $\mathbb C(k)$ iff $2^s\in\mathbb Q$ (a dense set of times $s=\log_2\mathbb Q$); the degrees match the degrees $2,4,6,8$ of the classical modular equations of levels $2,3,5,7$.
* Concrete examples, including CM values such as $L_{1/2}\bigl(1/\sqrt2\bigr)=\sqrt2-1$ and $L_{-1/2}\bigl(1/\sqrt2\bigr)=\sqrt{2(\sqrt2-1)}$.

---

## 1. Setting and conventions

Following DLMF §20.2, §22.2, the nome is $q\in(0,1)$ and

$$\vartheta_2(q)=2q^{1/4}\sum_{n\ge0}q^{n(n+1)},\qquad \vartheta_3(q)=\sum_{n\in\mathbb Z}q^{n^2},\qquad \vartheta_4(q)=\sum_{n\in\mathbb Z}(-1)^n q^{n^2}.$$

Set
$$k=k(q):=\frac{\vartheta_2(q)^2}{\vartheta_3(q)^2}\in(0,1),\qquad k'=\sqrt{1-k^2}=\frac{\vartheta_4(q)^2}{\vartheta_3(q)^2},\qquad \lambda(q):=k(q)^2,$$
and $K(k)=\int_0^{\pi/2}(1-k^2\sin^2\theta)^{-1/2}d\theta$ the complete elliptic integral of the first kind, $K'=K(k')$. Then (DLMF 22.2.1–22.2.2, 22.2.12)
$$K=\tfrac{\pi}{2}\vartheta_3(q)^2,\qquad q=e^{-\pi K'/K}=e^{\pi i\tau},\qquad \tau=\frac{\log q}{\pi i}=\frac{iK'}{K}\in\mathbb H .$$
The map $q\mapsto k(q)$ is a real-analytic strictly increasing bijection $(0,1)\to(0,1)$; its inverse is the nome $q(k)=e^{-\pi K'(k)/K(k)}$. We write $\lambda(\tau):=k(e^{\pi i\tau})^2$ when $\tau\in\mathbb H$ is the variable; thus $\lambda\colon\mathbb H\to\mathbb C\setminus\{0,1\}$.

Classical inputs used below (cited, and all checked numerically in `verify.py`):

* **(L)** Landen transformations (DLMF §22.7): $k(q^2)=\frac{1-k'(q)}{1+k'(q)}$, $k(q^{1/2})=\frac{2\sqrt{k(q)}}{1+k(q)}$.
* **(P)** Jacobi product formulae (DLMF §20.5): $k(q)=4q^{1/2}\prod_{n\ge1}\bigl(\frac{1+q^{2n}}{1+q^{2n-1}}\bigr)^4$, $\vartheta_3(q)=\prod_{n\ge1}(1-q^{2n})(1+q^{2n-1})^2$.
* **(D)** $\dfrac{d\lambda}{d\tau}=\pi i\,\vartheta_3^4\,\lambda(1-\lambda)$, equivalently $\dfrac{d\lambda}{d\log q}=\dfrac{4K^2}{\pi^2}\lambda(1-\lambda)=\vartheta_3^4\lambda(1-\lambda)$ and $\dfrac{dk}{d\log q}=\dfrac{2K^2}{\pi^2}k(1-k^2)$.
  *Proof of (D) from Legendre's relation.* $K(m)=\frac{\pi}{2}\,{}_2F_1(\frac12,\frac12;1;m)$ satisfies $\frac{dK}{dm}=\frac{E-(1-m)K}{2m(1-m)}$, $\frac{dE}{dm}=\frac{E-K}{2m}$; differentiating $\tau=iK(1-m)/K(m)$ gives, using Legendre's relation $E(m)K(1-m)+E(1-m)K(m)-K(m)K(1-m)=\frac\pi2$ (DLMF 19.7.1),
  $$\frac{d\tau}{dm}=-\frac{i\pi}{4m(1-m)K(m)^2},\qquad\text{i.e.}\qquad \frac{dm}{d\tau}=\frac{4iK(m)^2}{\pi}m(1-m),$$
  and $4K^2/\pi^2=\vartheta_3^4$ by (22.2.2). $\square$
* **(S)** Schwarzian equation: $\displaystyle\{\tau,\lambda\}:=\frac{\tau'''}{\tau'}-\frac32\Bigl(\frac{\tau''}{\tau'}\Bigr)^2=\frac{1-\lambda+\lambda^2}{2\lambda^2(1-\lambda)^2}$.
  *Proof.* The hypergeometric equation for $K$ is $m(1-m)K''+(1-2m)K'-\frac14K=0$; after removing the first-derivative term the invariant is $I=\frac{1-m+m^2}{4m^2(1-m)^2}$, and a ratio of two solutions of $y''+Iy=0$ has Schwarzian $2I$. $\square$
* **(G)** Gauss's AGM theorem: $\mathrm{AGM}(1,k')=\frac{\pi}{2K(k)}=\vartheta_3(q)^{-2}$.
* **(M)** Modular equations of levels $2,3,5,7$ for $\lambda$ (Berndt–Chan–Zhang; see `sources.md`).
* **(F)** $\lambda$ is the universal covering $\Gamma(2)\backslash\mathbb H\to\mathbb C\setminus\{0,1\}$ with deck group $\Gamma(2)/\{\pm I\}$, $\Gamma(2)=\{\gamma\in SL_2(\mathbb Z):\gamma\equiv I\pmod 2\}$; and $\lambda(-1/\tau)=1-\lambda(\tau)$, $\lambda(\tau+1)=\lambda(\tau)/(\lambda(\tau)-1)$.

---

## 2. Fractional powers of the duplication operator

Let $q$ range in $(0,1)$ (or in a simply connected domain in $\mathbb C\setminus\{0\}$ carrying the principal branch of $\log q$). Write $x=\log q$ and put
$$\mathcal D:=(\log q)\,q\frac{d}{dq}=x\frac{d}{dx},\qquad (D_2 f)(q):=f(q^2).$$

**Proposition 1.** (i) For every $u\in\mathbb C$ and every holomorphic $F$ (on a neighbourhood of the image of $x=\log q$ in question),
$$\bigl(e^{u\mathcal D}F\bigr)(q)=F\bigl(q^{e^u}\bigr),\qquad e^{u\mathcal D}=\sum_{m\ge0}\frac{u^m}{m!}\mathcal D^m .$$
In particular $e^{u\mathcal D}q^a=q^{ae^u}$ for $a\in\mathbb C$.

(ii) The **fractional powers of $D_2$**, defined by $D_2^s:=e^{s(\log2)\mathcal D}$ ($s\in\mathbb C$), are the substitution operators
$$\bigl(D_2^s f\bigr)(q)=f\bigl(q^{2^s}\bigr),$$
and they form a one-parameter group: $D_2^sD_2^t=D_2^{s+t}$, $D_2^0=\mathrm{id}$, $D_2^1=D_2$, $D_2^s$ is continuous in $s$ and differentiable at $s=0$ with generator $(\log2)\mathcal D$.

*Proof.* In the variable $x=\log q$ we have $\mathcal D=x\frac{d}{dx}$ and $\mathcal D(x^k)=k x^k$, so $e^{u\mathcal D}x^k=e^{uk}x^k=(e^u x)^k$; summing a convergent power series gives $e^{u\mathcal D}f(x)=f(e^ux)$. Since $q^{e^u}=e^{e^u x}$, (i) and (ii) follow. $\square$

*Remark.* In the cusp variable $t=-\log q=-\!x$ one has $\mathcal D=t\frac{d}{dt}$ (since $x\partial_x=(-t)(-\partial_t)=t\partial_t$), so $e^{u\mathcal D}$ is the dilation $t\mapsto e^{u}t$. The operators $D_2^s$ act by substitution, not diagonally on $q^n$; they are not of the Weyl/Hadamard type (whose symbol on $q^n$ is $n^{-s}$).

---

## 3. The fractional Landen group

**Definition.** For $s\in\mathbb R$ and $k\in(0,1)$ set
$$L_s(k):=k\!\left(q(k)^{2^s}\right)=\bigl(D_2^s k\bigr)(q(k)).$$

**Theorem 1.** Let $k\in(0,1)$, $q=q(k)$, $k'=\sqrt{1-k^2}$.

1. *(Group law and classical special values.)* $L_s\circ L_t=L_{s+t}$, $L_0=\mathrm{id}$, $L_{-s}=L_s^{-1}$; each $L_s$ is real-analytic and strictly increasing in $k$ (while $s\mapsto L_s(k)$ is strictly decreasing); and
   $$L_1(k)=\frac{1-k'}{1+k'},\qquad L_{-1}(k)=\frac{2\sqrt k}{1+k}.$$
2. *(Exact theta and product formulae.)* With $q_s:=q^{2^s}\in(0,1)$,
   $$L_s(k)=\frac{\vartheta_2(q_s)^2}{\vartheta_3(q_s)^2}=4q_s^{1/2}\prod_{n\ge1}\left(\frac{1+q_s^{2n}}{1+q_s^{2n-1}}\right)^{4}.$$
3. *(Generator and flow ODE.)* In the phase-space variable $k$,
   $$\frac{dL_s}{ds}=(\log 2)\,(\log q_s)\,\frac{2K(L_s)^2}{\pi^2}\,L_s\bigl(1-L_s^2\bigr),\qquad q_s=q(k)^{2^s},$$
   equivalently
   $$\frac{dk}{d\log q}=\frac{2K(k)^2}{\pi^2}k(1-k^2)=\tfrac12\,\vartheta_3(q)^4\,k\,k'^2 .$$
   Equivalently, in the variable $t=\log(1/q)$ (so that $t_s=2^st$ and $\frac{d}{ds}=(\log2)\,t_s\frac{d}{dt_s}$), the curve $k_s=L_s(k)$ satisfies $\dot k_s=-(\log2)\,t_s\,H(k_s)$ with $H(k):=\frac{2K(k)^2}{\pi^2}k(1-k^2)$.
4. *(Asymptotics.)* With $u=\log(1/q)>0$:
   $$L_s(k)=4e^{-2^{s-1}u}\Bigl(1-4e^{-2^su}+O\bigl(e^{-2^{s+1}u}\bigr)\Bigr)\qquad(s\to+\infty),$$
   and, with $\tau=i u/\pi$ and $\tau_s=2^s\tau$,
   $$1-L_s(k)=\frac{1-L_s(k)^2}{1+L_s(k)}=\frac{\lambda\bigl(-1/\tau_s\bigr)}{1+L_s(k)}\ \sim\ 8\,e^{-\pi^2/(2^s u)}\qquad(s\to-\infty),$$
   where $1-L_s(k)^2=1-\lambda(q_s)=\lambda\bigl(-1/\tau_s\bigr)$ identically and $L_s(k)\to1$ as $s\to-\infty$.
5. *(Time reversal by the conjugate modulus.)* The involution $k\mapsto k'$ (i.e. $\lambda\mapsto1-\lambda$, i.e. $\tau\mapsto-1/\tau$) reverses the fractional time:
   $$L_s(k')=\sqrt{1-L_{-s}(k)^2}\qquad(s\in\mathbb R).$$
6. *(Differential identities.)* $q\partial_qk=\frac{2K^2}{\pi^2}k(1-k^2)$, $q\partial_q\lambda=\frac{4K^2}{\pi^2}\lambda(1-\lambda)$ and the Schwarzian equation (S) of §1 hold; equivalently $\frac{d\lambda}{d\tau}=\pi i\vartheta_3^4\lambda(1-\lambda)$.

*Proof.*
(1) By Proposition 1, $D_2^sD_2^t=D_2^{s+t}$, and $q\bigl(q(k)^{2^t}\bigr)=q(k)^{2^t}$, so $L_s(L_t(k))=k\bigl(q(k)^{2^{t}2^s}\bigr)=L_{s+t}(k)$. For fixed $s$, $k\mapsto L_s(k)=k(q(k)^{2^s})$ is a composition of strictly increasing maps, hence strictly increasing; for fixed $k$, $s\mapsto q^{2^s}$ is strictly decreasing, so $s\mapsto L_s(k)$ is strictly decreasing. The special values $L_{\pm1}$ are Landen's transformations (L): indeed $q(k(q^2))=q^2$, so $L_1(k(q))=k(q^2)$ and $L_{-1}(k(q))=k(q^{1/2})$.
(2) is (P) applied at the nome $q_s$.
(3) Differentiate $L_s=k(q_s)$ with $q_s=q^{2^s}$: $\frac{dq_s}{ds}=(\log2)\,q_s\log q_s$, so $\frac{dL_s}{ds}=(\log2)(\log q_s)\,q_s\partial_{q_s}k(q_s)$, and (D) gives the formula. For the second form use $\vartheta_3^4=4K^2/\pi^2$ (from $K=\frac\pi2\vartheta_3^2$), so that $\frac{2K^2}{\pi^2}=\frac12\vartheta_3^4$.
(4) Use $k(q_s)=4q_s^{1/2}(1-4q_s+14q_s^2+O(q_s^3))$ (from (P); checked symbolically): this gives the first line. For the second, the transformation law $\lambda(-1/\tau)=1-\lambda(\tau)$ with $\tau_s=2^s\tau$ gives $1-\lambda(q_s)=1-\lambda(2^s\tau)=\lambda(-1/(2^s\tau))$, hence $1-L_s(k)=\frac{1-\lambda(q_s)}{1+k(q_s)}=\frac{\lambda(-1/\tau_s)}{1+k(q_s)}$; now $q(-1/\tau_s)=e^{\pi i\cdot i\pi/(2^su)}=e^{-\pi^2/(2^su)}$, $\lambda(q)=16q+O(q^2)$, and $k(q_s)\to1$ as $s\to-\infty$, so $1-L_s(k)\sim\frac{16}{2}e^{-\pi^2/(2^su)}=8e^{-\pi^2/(2^su)}$.
(5) Let $k=k(q)$, $k'=k(-1/\tau)=k(q')$ with $q'=e^{-\pi^2/u}$ (the conjugate nome, $K'/K$ inverted). Then $L_s(k')=k((q')^{2^s})=k\bigl(e^{\pi i (-1/\tau)2^s}\bigr)=k(-2^s/\tau)$, while $1-\lambda(2^s\tau)=\lambda(-1/(2^s\tau))$ and the identity $1-\lambda(w)=\lambda(-1/w)$ with $w=\tau/2^s$ gives $\lambda(-2^s/\tau)=1-\lambda(\tau/2^s)$; hence $\sqrt{1-L_{-s}(k)^2}=\sqrt{1-\lambda(2^{-s}\tau)}=\sqrt{\lambda(-2^s/\tau)}=L_s(k')$ (all quantities in $(0,1)$).
(6) is (D) and (S). $\square$

---

## 4. Fractional AGM

**Definition.** For $s\in\mathbb R$, $k\in(0,1)$,
$$\mathcal A_s(k):=\frac{\pi}{2K(L_s(k))}=\vartheta_3\bigl(q(k)^{2^s}\bigr)^{-2}.$$

**Theorem 2.**

1. *(Gauss at $s=0$; semigroup.)* $\mathcal A_0(k)=\vartheta_3(q)^{-2}=\mathrm{AGM}(1,k')$, and for all $s,t\in\mathbb R$
   $$\mathcal A_s\bigl(L_t(k)\bigr)=\mathcal A_{s+t}(k).$$
2. *(Product formula.)* With $q_s=q^{2^s}$,
   $$\mathcal A_s(k)=\prod_{n\ge1}\frac{1}{(1-q_s^{2n})^2\,(1+q_s^{2n-1})^4}.$$
3. *(Rigorous two-sided bounds.)* For $0<q_s<1$,
   $$\left(\frac{1-q_s}{1+q_s}\right)^2\ \le\ \mathcal A_s(k)\ \le\ \frac{1}{(1+2q_s)^2},\qquad\text{hence}\qquad 1-4q_s\ \le\ \mathcal A_s(k)\ \le\ 1-4q_s+12q_s^2 .$$
   In particular $0<1-\mathcal A_s(k)\le 4q_s$ and $\mathcal A_s(k)=1-4q_s+O(q_s^2)$ as $s\to+\infty$: **convergence is doubly exponential in the fractional time $s$**, since $q_s=q^{2^s}$.
4. *(AGM interpretation.)* The classical arithmetic–geometric mean iteration is the sampling at integer times: with $a_0=1$, $b_0=k'$, $a_{n+1}=\frac{a_n+b_n}{2}$, $b_{n+1}=\sqrt{a_nb_n}$ and $k_n=\sqrt{1-b_n^2/a_n^2}$, one has $k_n=L_n(k)$ and $a_n=\mathcal A_0(k)/\mathcal A_n(k)$, so $\mathrm{AGM}(1,k')=\lim_na_n=\mathcal A_0(k)$; the $n$-th AGM step is $k\mapsto L_1(k)=\frac{1-k'}{1+k'}$. The family $\{\mathcal A_0/\mathcal A_s\}_{s\in\mathbb R}$ interpolates the AGM iterates in continuous time.

*Proof.*
(1) is (G) and Theorem 1(1): $\mathcal A_s(L_t(k))=\vartheta_3\bigl(q(L_t(k))^{2^s}\bigr)^{-2}=\vartheta_3\bigl((q^{2^t})^{2^s}\bigr)^{-2}=\mathcal A_{s+t}(k)$.
(2) is (P) for $\vartheta_3(q_s)$.
(3) Since $\vartheta_3(q_s)=1+2\sum_{n\ge1}q_s^{n^2}$, we have $1+2q_s\le\vartheta_3(q_s)\le 1+2\sum_{n\ge1}q_s^n=1+\frac{2q_s}{1-q_s}$; taking the reciprocal square and using $\frac{1-q_s}{1+q_s}=1-\frac{2q_s}{1+q_s}$ gives the bounds; the elementary inequalities $\bigl(\frac{1-q}{1+q}\bigr)^2\ge 1-4q$ (i.e. $(1-q)^2\ge(1-4q)(1+q)^2$) and $\frac{1}{(1+2q)^2}\le 1-4q+12q^2$ (i.e. $(1+2q)^2(1-4q+12q^2)=1+32q^3+48q^4\ge1$) finish.
(4) Run the AGM from $a_0=1$, $b_0=k'$ and put $k_n:=\sqrt{1-b_n^2/a_n^2}$. Then $k_1=\frac{1-k'}{1+k'}=L_1(k)$ (Theorem 1(1)), and inductively the AGM step is $k_n\mapsto k_{n+1}=\frac{1-k_n'}{1+k_n'}=L_1(k_n)$, so $k_n=L_n(k)$. Moreover the classical theta duplication identity $\vartheta_3(q^2)^2=\frac12\bigl(\vartheta_3(q)^2+\vartheta_4(q)^2\bigr)$ gives $\mathcal A_1(k)=\mathcal A_0(k)\cdot\frac{2}{1+k'}$, i.e. $a_1=\mathcal A_0/\mathcal A_1$; inductively $a_n=\mathcal A_0(k)/\mathcal A_n(k)$ and $\mathrm{AGM}(1,k')=\lim_na_n=\mathcal A_0(k)$ (G). Thus $\{\mathcal A_0/\mathcal A_s\}_{s\in\mathbb R}$ interpolates the AGM iterates $a_n$. $\square$

---

## 5. Algebraicity dichotomy

For $N>0$ write $\lambda(N\tau)$ for the function $\tau\mapsto\lambda(N\tau)$ on $\mathbb H$, and $\mathbb C(\lambda)$ for the field of modular functions for $\Gamma(2)$.

**Theorem 3.**
(a) For $N>0$, the function $\lambda(N\tau)$ is algebraic over $\mathbb C(\lambda(\tau))$ **if and only if** $N\in\mathbb Q_{>0}$.
(b) If $N=p/q$ with coprime $p,q\in\mathbb Z_{\ge1}$, then the degree equals
$$[\mathbb C(\lambda(N\tau)):\mathbb C(\lambda(\tau))]=d(N):=[\Gamma(2):\Gamma(2)\cap N^{-1}\Gamma(2)N]=|\overline\Gamma'|^{-1}|SL_2(\mathbb Z/2pq)|=\psi^*(p)\,\psi^*(q),$$
where $\Gamma'=\Gamma(2)\cap N^{-1}\Gamma(2)N=\Gamma^0(2p)\cap\Gamma_0(2q)$ and $\psi^*(n)=n\prod_{\ell\mid n,\ \ell\ \mathrm{odd\ prime}}(1+1/\ell)$. Explicitly,
$$d(N)=\frac{(2pq)^2\prod_{\ell\mid 2pq}(1+\ell^{-1})}{6\,pq}=pq\prod_{\substack{\ell\mid pq\\ \ell\ \mathrm{odd\ prime}}}\Bigl(1+\frac1\ell\Bigr).$$
(c) Consequently, for $s\in\mathbb R$, $L_s$ is algebraic over $\mathbb C(k)$ **iff** $2^s\in\mathbb Q$; the set of such times is the dense set $\{\log_2 r: r\in\mathbb Q_{>0}\}$, and the degree for $2^s=p/q$ is $\psi^*(p)\psi^*(q)$.

*Proof.*

**Step 1 (branches).** By (F), $\lambda\colon\mathbb H\to\mathbb C\setminus\{0,1\}$ is a universal covering with deck group $\Gamma(2)/\{\pm I\}$; in particular $\lambda(z_1)=\lambda(z_2)$ iff $z_1=\gamma z_2$ for some $\gamma\in\Gamma(2)$. Hence the analytic continuations of $f(\tau)=\lambda(N\tau)$ along loops in $\mathbb C\setminus\{0,1\}$ are the functions $\tau\mapsto\lambda(N\gamma\tau)$ ($\gamma\in\Gamma(2)$), and
$$\lambda(N\gamma_1\tau)=\lambda(N\gamma_2\tau)\ \ \forall\tau\in\mathbb H\quad\Longleftrightarrow\quad N\gamma_1\gamma_2^{-1}N^{-1}\in\Gamma(2)\quad\Longleftrightarrow\quad \gamma_1\gamma_2^{-1}\in\Gamma(2)\cap N^{-1}\Gamma(2)N .$$
So the number of distinct branches equals $[\Gamma(2):\Gamma']\in\mathbb N\cup\{\infty\}$.

**Step 2 (algebraic $\Rightarrow$ finitely many branches).** If $f$ is algebraic over $\mathbb C(\lambda)$ it satisfies a polynomial equation of some degree $d$ over $\mathbb C(\lambda)$; analytic continuation along loops permutes the roots, so $f$ has at most $d$ branches. Hence infinite index implies that $f$ is transcendental over $\mathbb C(\lambda)$.

**Step 3 ($N\notin\mathbb Q$).** Let $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma(2)$; then $N\gamma N^{-1}=\begin{pmatrix}a&b/N\\ cN&d\end{pmatrix}\in\Gamma(2)$ iff $b/N\in 2\mathbb Z$ and $cN\in2\mathbb Z$ (and $a\equiv d\equiv1$, $b,c\in2\mathbb Z$ already hold). If $N\notin\mathbb Q$, then $b=2Nm$ with $m\in\mathbb Z$ and $b\in2\mathbb Z$ force $mN\in\mathbb Z$, hence $m=0$, i.e. $b=0$; similarly $c=0$. Thus $\Gamma(2)\cap N^{-1}\Gamma(2)N=\{\pm I\}$ has infinite index in $\Gamma(2)$ (the elements $\pm\begin{pmatrix}1&2m\\0&1\end{pmatrix}$, $m\in\mathbb Z$, are pairwise inequivalent modulo $\{\pm I\}$), so $\lambda(N\tau)$ has infinitely many branches and is transcendental over $\mathbb C(\lambda)$.

**Step 4 ($N=p/q\in\mathbb Q$; finiteness and degree).** Here $N\gamma N^{-1}\in\Gamma(2)$ iff $bq/p\in 2\mathbb Z$ and $cp/q\in2\mathbb Z$. With $\gcd(p,q)=1$ this is equivalent to $b\in2p\mathbb Z$ and $c\in2q\mathbb Z$. Combining with $b,c\in2\mathbb Z$,
$$\Gamma'=\{\gamma\in SL_2(\mathbb Z):\ b\equiv0\ (2p),\ c\equiv0\ (2q)\}=\Gamma^0(2p)\cap\Gamma_0(2q)$$
(the congruences force $b,c$ even, hence $ad\equiv1\pmod 2$, hence $a,d$ odd, hence $\gamma\in\Gamma(2)$). In particular $\Gamma'$ has finite index. Since $f(\tau)=\lambda(p\tau/q)$ is holomorphic on $\mathbb H$, invariant under $\Gamma'$, and meromorphic at every cusp (because $\lambda$ is $\Gamma(2)$-invariant and takes the values $0,1,\infty$ at cusps, and $N\gamma$ maps cusps to rational cusps), $f$ lies in the function field $\mathbb C(X(\Gamma'))$, a finite extension of $\mathbb C(X(2))=\mathbb C(\lambda)$. By Step 1 its degree equals the number of branches $=[\Gamma(2):\Gamma']$.

**Step 5 (index count).** Put $L=2pq$. Since $\Gamma(2)$ has index $6$ in $SL_2(\mathbb Z)$,
$$d(N)=[\Gamma(2):\Gamma']=\frac{1}{6}\,[SL_2(\mathbb Z):\Gamma']=\frac{1}{6}\frac{|SL_2(\mathbb Z/L)|}{|\overline{\Gamma'}|},$$
where $\overline{\Gamma'}$ is the image of $\Gamma'$ in $SL_2(\mathbb Z/L)$ (the reduction $SL_2(\mathbb Z)\to SL_2(\mathbb Z/L)$ is onto and $\Gamma'$ is defined by congruences mod $L$). Count $\overline{\Gamma'}$: the condition $b\equiv0\ (2p)$ leaves $q$ possibilities for $b\bmod L$, and $c\equiv0\ (2q)$ leaves $p$ possibilities for $c$; then $bc\equiv0\pmod L$ and $\det=1$ reduce to $ad\equiv1\pmod L$, which for each unit $a$ ($\varphi(L)$ choices) determines $d$. Hence $|\overline{\Gamma'}|=pq\,\varphi(2pq)$. With $|SL_2(\mathbb Z/L)|=L^3\prod_{\ell\mid L}(1-\ell^{-2})$ and $\varphi(L)=L\prod_{\ell\mid L}(1-\ell^{-1})$,
$$d(N)=\frac{L^3\prod_{\ell\mid L}(1-\ell^{-2})}{6\,pq\,L\prod_{\ell\mid L}(1-\ell^{-1})}=\frac{L^2\prod_{\ell\mid L}(1+\ell^{-1})}{6\,pq}\ ,\qquad L=2pq .$$
Since $\prod_{\ell\mid 2pq}(1+\ell^{-1})=\frac32\prod_{\ell\mid pq,\ \ell\ \mathrm{odd}}(1+\ell^{-1})$ and $L^2/(pq)=4pq$, this equals $pq\prod_{\ell\mid pq,\ \ell\ \mathrm{odd}}(1+\ell^{-1})=\psi^*(p)\psi^*(q)$.

**Step 6 (part (c)).** In terms of $\tau$, $L_s(k(q))=k(q^{2^s})=\lambda(2^s\tau)^{1/2}$; so $L_s$ is algebraic over $\mathbb C(k)=\mathbb C(\lambda^{1/2})$ iff $\lambda(2^s\tau)$ is algebraic over $\mathbb C(\lambda(\tau))$, iff $2^s\in\mathbb Q$ by (a), with degree $\psi^*(p)\psi^*(q)$ for $2^s=p/q$ by (b). $\square$

**Corollary (dense algebraic times).** $\{s\in\mathbb R:\ L_s\ \text{algebraic over}\ \mathbb C(k)\}=\log_2\mathbb Q_{>0}$ is countable and dense in $\mathbb R$; for all other $s$, $L_s$ is transcendental over $\mathbb C(k)$.

**Corollary (CM specialisations may be algebraic).** Theorem 3 concerns algebraicity *as functions of* $k$ (i.e. over $\mathbb C(\lambda)$). At CM points $k$, algebraic special values can occur for irrational $2^s$ as well; e.g. $k(i)=1/\sqrt2$ and
$$L_{1/2}\Bigl(\frac1{\sqrt2}\Bigr)=k\bigl(e^{-\pi\sqrt2}\bigr)=\sqrt2-1,\qquad L_{-1/2}\Bigl(\frac1{\sqrt2}\Bigr)=k\bigl(e^{-\pi/\sqrt2}\bigr)=\sqrt{2(\sqrt2-1)} .$$

---

## 6. Examples, table of degrees, and comparison with classical modular equations

**6.1 Compatibility with classical modular equations.** Writing $u=\lambda(N\tau)^{1/8}=\bigl(L_{\log_2N}(k)\bigr)^{1/4}$, $v=\lambda(\tau)^{1/8}$, the classical modular equations read
$$N=2:\ (1+u^4)^2v^8-4u^4=0,\qquad N=3:\ u^4-v^4+2uv(1-u^2v^2)=0,$$
$$N=5:\ u^6-v^6+5u^2v^2(u^2-v^2)+4uv(1-u^4v^4)=0,\qquad N=7:\ (1-u^8)(1-v^8)-(1-uv)^8=0.$$
Their degrees in $u$ are $8,4,6,8$, while their degrees in $u^8=\lambda(N\tau)$ — equivalently the field degrees $d(N)=[\mathbb C(\lambda(N\tau)):\mathbb C(\lambda(\tau))]$ — are $2,4,6,8$, which equal $d(2),d(3),d(5),d(7)=\psi^*(2),\psi^*(3),\psi^*(5),\psi^*(7)$ — consistent with Theorem 3(b). (For $N=2$ the displayed equation is quadratic in $u^4$, hence degree $8$ in $u$ but degree $2$ in $u^8$.) (All four equations are verified numerically in `verify.py`.) The level-3 equation is equivalent to Ramanujan's $\sqrt{kk_3}+\sqrt{k'k_3'}=1$ with $k_3=L_{\log_23}(k)$; the level-2 equation is equivalent to $\lambda(2\tau)=\bigl(\frac{1-\sqrt{1-\lambda}}{1+\sqrt{1-\lambda}}\bigr)^2$.

**6.2 Degrees from Theorem 3(b)** (verified both by group-theoretic enumeration and by numerically counting the branches of $\lambda(N\tau)$):

| $N$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $12$ | $15$ | $3/2$ | $5/2$ | $2/3$ | $4/3$ | $5/3$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $d(N)$ | 2 | 4 | 4 | 6 | 8 | 8 | 8 | 12 | 12 | 16 | 24 | 8 | 12 | 8 | 16 | 24 |

**6.3 Fractional times vs. AGM steps.** $s=0,1,2,\dots$ are the Gauss AGM iterates; $s=\log_2N$ ($N\in\mathbb Q_{>0}$) are the modular correspondences of level $N$ (algebraic); generic $s$ gives a transcendental function of $k$, although the value $L_s(k)$ is computed in closed form by the theta quotient of Theorem 1(2).

**6.4 The time parameter.** With $u=\log(1/q)$, $L_s$ acts by $u\mapsto 2^su$; hence the fractional order $s$ is "$\log_2$ of the dilation factor", and the generator with respect to $s$ is $(\log2)\,\mathcal D$, with $\mathcal D=(\log q)q\frac{d}{dq}=t\frac{d}{dt}$ in $t=-\log q$.

---

## 7. Status of the claims

* **Unconditional and proved above:** Proposition 1; Theorem 1(1)–(6) (with (D), (S), (L), (P), (F) imported as classical inputs, and (D), (S) proved in §1); Theorem 2(1)–(4); Theorem 3(a)–(c) and the corollaries.
* **Classical, imported and checked numerically:** (L), (P), (D), (S), (G), (M), (F); the Legendre relation; $|SL_2(\mathbb Z/L)|=L^3\prod(1-\ell^{-2})$.
* **Numerical checks are not proofs.** They confirm every displayed formula, coefficient and constant of the report at 50-digit working precision (`verify.py`, 42 checks, all pass), including: the group law, the generator ODE, the factor $\frac12$ in $q\partial_qk=\frac12\vartheta_3^4kk'^2$, the sign in $\mathcal D=t\partial_t$ ($t=-\log q$), the time-reversal identity, the two relations $1-L_s^2=1-\lambda(q_s)=\lambda(-1/\tau_s)\sim16e^{-\pi^2/(2^su)}$ and $1-L_s=\lambda(-1/\tau_s)/(1+L_s)\sim8e^{-\pi^2/(2^su)}$ as $s\to-\infty$, the two-sided AGM bounds and expansion, the AGM interpolation $k_n=L_n(k)$, $a_n=\mathcal A_0/\mathcal A_n$, the product formulae, the degree formula $d(p/q)=\psi^*(p)\psi^*(q)$ for 21 rational $N$ (levels $\le30$), the branch counts for $N=2,3,5,3/2,2/3$, the four classical modular equations of degrees $8,4,6,8$ in $u$ (and $2,4,6,8$ in $u^8$), the group orders $|SL_2(\mathbb Z/L)|$, and the CM values.
* **To the author's knowledge** the packaging as "fractional powers of the duplication operator / fractional Landen group", the explicit generator ODE in the fractional-time parametrisation, the fractional AGM semigroup with rigorous bounds, and the degree formula $\psi^*(p)\psi^*(q)$ are not stated in standard references; they are elementary consequences of the classical inputs above and are proved here in full. No claim of priority in the literature is made.

---

## 8. References

See `sources.md` for the list of sources consulted.
