# Periodic response, global attraction, and sharp resonance for the driven linearised relativistic fractional oscillator

Member `m5` of swarm `smy587bzq`; direction `d10`.

**Scope.** This report studies the periodically forced linearised fractional oscillator that is the small-amplitude limit of the model of archived report m2 (Part V) in the rest frame of the harmonic potential:
\[
\ddot x(t)+a\,{}^{C}D_{0+}^{\alpha}x(t)+\omega^2 x(t)=F\cos(\Omega t),\qquad
0<\alpha<1,\quad a,\omega,\Omega,F>0 ,
\tag{0.1}
\]
with initial data $x(0)=x_0$, $\dot x(0)=v_0$.  Its Caputo derivative is
${}^{C}D_{0+}^{\alpha}x=I_{0+}^{1-\alpha}\dot x$,
$I_{0+}^{\beta}f(t)=\Gamma(\beta)^{-1}\int_0^t(t-s)^{\beta-1}f(s)\,ds$.

The result is a complete solution of the driven linear part of open problem 5 of the archived Part V report (and volume Part V), in the translation-invariant periodic (Weyl) formulation anticipated in Remark 4.4 of that report.  We prove:

1. **Unique periodic response and its exact amplitude.**  The periodic equation, with the Weyl fractional derivative on the period $T=2\pi/\Omega$, has a unique $T$-periodic solution $p$, and
   \[
   p(t)=\Re\frac{F\,e^{i\Omega t}}{D(i\Omega)},\qquad D(s)=s^2+a s^\alpha+\omega^2,
   \tag{0.2}
   \]
   with principal branch of $s^\alpha$.  Hence
   \[
   R(\Omega):=\max_{t\in\mathbb R}|p(t)|
   =\frac{F}{\sqrt{(\omega^2-\Omega^2+a\Omega^\alpha\cos(\pi\alpha/2))^2
   +(a\Omega^\alpha\sin(\pi\alpha/2))^2}}.
   \tag{0.3}
   \]
2. **Global attraction with exact algebraic transient.**  Every solution of the Caputo initial-value problem (0.1) exists on $[0,\infty)$ and converges to $p(t)$ as $t\to\infty$, with the following *sharp* leading asymptotics:
   \[
   x(t)-p(t)=
   \begin{cases}
   \displaystyle \frac{a x_0}{\omega^2}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}+O(t^{-2\alpha}),
     & x_0\ne0,\\[2mm]
   \displaystyle -\frac{a v_0}{\omega^4}\frac{t^{-\alpha-1}}{\Gamma(-\alpha)}
     +O(t^{-2\alpha-1}), & x_0=0,\ v_0\ne0,\\[2mm]
   \displaystyle -\frac{F a}{\Omega^2\omega^4}\frac{t^{-\alpha-2}}{\Gamma(-\alpha-1)}
     +O(t^{-2\alpha-2}), & x_0=v_0=0.
   \end{cases}
   \tag{0.4}
   \]
   (The $O$-terms may be replaced by the next non-integer powers in the Laurent-type expansion at $s=0$ plus exponentially decaying residues; see the proof.)  In particular the Caputo initial-value problem is globally attracted to the Weyl-periodic response, and the convergence rate is exactly $t^{-\alpha}$, $t^{-\alpha-1}$, $t^{-\alpha-2}$ in the three cases.
3. **Sharp resonance/amplification criterion.**  Let $\theta=\pi\alpha/2$, $c=\cos\theta$, $s_0=\sin\theta$, and define the dimensionless damping and frequency
   \[
   A=\frac{a}{\omega^{2-\alpha}},\qquad u=\frac{\Omega}{\omega}>0 .
   \tag{0.5}
   \]
   For $0<u\le u_{\max}:=\sqrt{1+1/s_0}$, put
   \[
   A_\pm(u)=\frac{c(u^2-1)\pm\sqrt{c^2+s_0^2(2u^2-u^4)}}{u^\alpha},
   \qquad A_+(u)\ \text{defined for }u\le u_{\max},\qquad
   \mathcal A_c(\alpha):=\max_{0<u\le u_{\max}}A_+(u).
   \tag{0.6}
   \]
   Then $\mathcal A_c(\alpha)$ is finite, positive, depends only on $\alpha$, and $\mathcal A_c(\alpha)\ge1$ (with $A_+(1)=1$).  Moreover:
   \[
   R(\Omega)>R(0)=\frac{F}{\omega^2}
   \iff
   0<u\le u_{\max}\ \text{ and }\ A_-(u)<A<A_+(u).
   \tag{0.7}
   \]
   Consequently there exists a forcing frequency with amplified response if and only if
   \[
   0<A<\mathcal A_c(\alpha)
   \iff 0<a<\omega^{2-\alpha}\mathcal A_c(\alpha),
   \tag{0.8}
   \]
   while for $A\ge\mathcal A_c(\alpha)$ one has $R(\Omega)\le R(0)$ for all $\Omega>0$.  The supremum $R_{\max}=\max_{\Omega>0}R(\Omega)$ is attained; when $A<\mathcal A_c$ it is strictly larger than the static response, and it is given by $F/\omega^2$ times the reciprocal square root of $\min_{u\ge0}|1-u^2+A u^\alpha e^{i\theta}|^2$.

The result extends the archived linear Caputo stability theorem (m2 Theorem 4.1) by adding periodic forcing and the periodic Weyl response; it neither reproves nor depends on the nonlinear energy identities, the turning-point rebound, or the RL results of the archived report.

---

## 1. Definitions and the periodic operator

Let $T=2\pi/\Omega$.  On $T$-periodic $C^\infty$ functions written in Fourier series
$g(t)=\sum_{n\in\mathbb Z}g_ne^{in\Omega t}$, define the translation-invariant periodic (Weyl) fractional derivative of order $\alpha\in(0,1)$ by
\[
{}^W D^\alpha g(t):=\sum_{n\in\mathbb Z}(in\Omega)^\alpha g_ne^{in\Omega t},
\qquad
(in\Omega)^\alpha:=|n|^\alpha\Omega^\alpha e^{i\,\mathrm{sgn}(n)\pi\alpha/2}\quad(n\ne0),
\quad (0)^\alpha:=0 .
\tag{1.1}
\]
For real $g$ the coefficients obey $g_{-n}=\overline{g_n}$, so ${}^W D^\alpha g$ is real-valued.  For $\alpha=1$ this is $\dot g$; for $\alpha\downarrow0$ it is $g-\langle g\rangle_T$.  It is the unique periodic derivative with Fourier symbol $(in\Omega)^\alpha$ vanishing on constants.

For $s$ in the slit plane $\mathbb C\setminus(-\infty,0]$ we use the principal power $s^\alpha=e^{\alpha\log s}$, $\log s=\log|s|+i\arg s$, $|\arg s|<\pi$; its boundary values on the negative axis are $r^\alpha e^{\pm i\pi\alpha}$.

---

## 2. Statement of the main theorem

**Theorem 2.1 (periodic response, attraction and resonance).**  Fix $0<\alpha<1$ and $a,\omega,F>0$, and let $\Omega>0$.

(a) *Periodic solution.*  The equation
\[
\ddot p(t)+a\,{}^W D^\alpha p(t)+\omega^2p(t)=F\cos(\Omega t)
\tag{2.1}
\]
has exactly one $T$-periodic $C^\infty$ solution, namely (0.2).  Its amplitude is (0.3).  It is the only $T$-periodic solution of (2.1) in the class of $T$-periodic distributions.

(b) *Global attraction of the Caputo problem.*  For every $(x_0,v_0)\in\mathbb R^2$, the Caputo equation (0.1) has a unique global solution $x\in C^2[0,\infty)$ (with ${}^C D_{0+}^\alpha x$ continuous on $(0,\infty)$), and $x(t)-p(t)\to0$.  Its exact leading transient is given by (0.4).  Equivalently,
\[
\lim_{t\to\infty}t^\alpha\bigl(x(t)-p(t)\bigr)=\frac{a x_0}{\omega^2\Gamma(1-\alpha)}
\quad(x_0\ne0),
\tag{2.2}
\]
and by the corresponding nonzero limits in the other two cases of (0.4).

(c) *Sharp resonance threshold.*  With the notation (0.5)–(0.6), the strict amplification criterion (0.7) holds, and the existential threshold is (0.8).  In particular $\mathcal A_c(\alpha)\in[1,\infty)$ is an explicit one-dimensional maximum depending only on $\alpha$.

---

## 3. Proof of Theorem 2.1(a): the periodic operator and unique solution

Write $g(t)=\sum_{n\in\mathbb Z}g_ne^{in\Omega t}$.  Applying (1.1) and comparing Fourier coefficients in (2.1) gives for every $n\in\mathbb Z$
\[
\bigl(-(n\Omega)^2+a(in\Omega)^\alpha+\omega^2\bigr)g_n=f_n,
\tag{3.1}
\]
where $f_0=0$, $f_{\pm1}=F/2$, and $f_n=0$ otherwise.  For $n=1$ the imaginary part of the symbol is $a\Omega^\alpha\sin(\pi\alpha/2)>0$ because $0<\alpha<1$; for $n\ge1$,
\[
\Im\bigl(-(n\Omega)^2+a(in\Omega)^\alpha+\omega^2\bigr)
=a(n\Omega)^\alpha\sin(\pi\alpha/2)>0,
\tag{3.2}
\]
and for $n\le-1$ it is negative.  For $n=0$ the symbol is $\omega^2>0$.  Hence no symbol vanishes, the coefficients $g_n$ are uniquely determined, and only $g_{\pm1}\ne0$:
\[
g_1=\frac{F}{2D(i\Omega)},\qquad g_{-1}=\frac{F}{2D(-i\Omega)}=\overline{g_1}.
\tag{3.3}
\]
Thus
\[
p(t)=g_1e^{i\Omega t}+g_{-1}e^{-i\Omega t}
=\Re\frac{F e^{i\Omega t}}{D(i\Omega)},
\tag{3.4}
\]
which is (0.2).  This proves uniqueness and existence in the periodic class and (0.3), since
\[
|D(i\Omega)|^2=\bigl(\omega^2-\Omega^2+a\Omega^\alpha\cos(\pi\alpha/2)\bigr)^2
+\bigl(a\Omega^\alpha\sin(\pi\alpha/2)\bigr)^2 .
\]
(The same coefficient comparison proves uniqueness among periodic distributions.)  $\square$

---

## 4. Laplace transform of the Caputo problem and its poles

By the linear Volterra well-posedness and resolvent estimates of archived report m2 (Appendix A, with the nonlinear factor replaced by $1$), the Caputo initial-value problem (0.1) has a unique solution on every finite interval.  Conversely, the Laplace transform calculation below produces an explicit global $C^2$ function on $(0,\infty)$ satisfying the same Volterra integral equation; uniqueness then identifies it with the solution, so the solution is global (and bounded, as the asymptotics below show).  Put
\[
D(s)=s^2+a s^\alpha+\omega^2,\qquad \Re s>0,\quad \text{principal }s^\alpha .
\tag{4.1}
\]
Using $\mathcal L\{{}^C D_{0+}^\alpha x\}(s)=s^\alpha\widehat x(s)-s^{\alpha-1}x_0$ and
$\mathcal L\{\cos(\Omega t)\}(s)=s/(s^2+\Omega^2)$, the transform of any solution is
\[
X(s):=\widehat x(s)
=\frac{(s+a s^{\alpha-1})x_0+v_0}{D(s)}
+\frac{F s}{(s^2+\Omega^2)D(s)} .
\tag{4.2}
\]

**Lemma 4.1 (denominator).**  On the principal slit plane, $D$ has no zeros in $\Re s\ge0$, and only finitely many zeros in $\Re s<0$; in particular it has no zeros on the cut $(-\infty,0)$.

*Proof.*  For $s=re^{i\theta}$ with $0<\theta<\pi/2$,
$\Im s^2=r^2\sin2\theta>0$ and
$\Im (a s^\alpha)=a r^\alpha\sin(\alpha\theta)>0$, so $\Im D(s)>0$.  For $-\pi/2<\theta<0$ both imaginary parts are negative, so $\Im D(s)<0$.  On $\theta=0$, $D(r)=r^2+ar^\alpha+\omega^2>0$; on $\theta=\pm\pi/2$, $s^2=-r^2$ is real while $a s^\alpha$ has imaginary part $\pm a r^\alpha\sin(\pi\alpha/2)\ne0$.  On the cut $s=-r\pm i0$, $\Im D=\pm a r^\alpha\sin(\pi\alpha)\ne0$ for $r>0$, and $D(0)=\omega^2\ne0$; finally $D(s)=s^2(1+o(1))$ as $|s|\to\infty$, so the zeros are bounded and cannot accumulate on the cut or at $0$.  Hence they are isolated in the open slit left half-plane and finite in number. $\square$

Now split (4.2) into its contributions.  Near $s=\pm i\Omega$, the elementary fractions of the forcing term have residues of
\[
P(s):=\frac{F s}{(s^2+\Omega^2)D(s)}
\]
at $s=i\Omega$ and $s=-i\Omega$ equal to
\[
\frac{F}{2D(i\Omega)},\qquad \frac{F}{2D(-i\Omega)},
\]
respectively.  Therefore, setting
\[
P_0(s):=\frac{F}{2D(i\Omega)}\frac{1}{s-i\Omega}
+\frac{F}{2D(-i\Omega)}\frac{1}{s+i\Omega},
\tag{4.3}
\]
the inverse Laplace transform of $P_0$ is, for $t>0$,
\[
\frac{F}{2D(i\Omega)}e^{i\Omega t}
+\frac{F}{2D(-i\Omega)}e^{-i\Omega t}
=\Re\frac{F e^{i\Omega t}}{D(i\Omega)}=p(t),
\tag{4.4}
\]
because $D(-i\Omega)=\overline{D(i\Omega)}$.  Thus the remainder
\[
R(s):=X(s)-P_0(s)
=\frac{(s+a s^{\alpha-1})x_0+v_0}{D(s)}
+\frac{F s}{(s^2+\Omega^2)D(s)}-P_0(s)
\tag{4.5}
\]
is analytic in $\Re s\ge0$ except for the branch point at $s=0$, has only the finite set of zeros of $D$ in $\Re s<0$ as poles, satisfies $R(s)=O(|s|^{-1})$ as $|s|\to\infty$ in $\Re s\le0$ (all three summands are $O(|s|^{-1})$), and
\[
\widehat{x}(t)=p(t)+\mathcal L^{-1}\{R\}(t).
\tag{4.6}
\]
This representation automatically gives a global $C^2$ solution on $(0,\infty)$; its initial values follow from $X(s)=x_0/s+v_0/s^2+O(|s|^{-2-\alpha})$ as $|s|\to\infty$, and uniqueness follows from the archived Volterra theory.

---

## 5. Laplace inversion lemma and exact transient

**Lemma 5.1 (Hankel asymptotic lemma).**  Let $R(s)$ be analytic in $\mathbb C\setminus(-\infty,0]$, continuous on $\Re s\ge0$ except possibly at the branch point $0$, satisfy $R(s)=O(|s|^{-1})$ uniformly as $|s|\to\infty$ in $\Re s\le0$, possess only finitely many poles in $\Re s<0$, and admit near $0$ an expansion in powers $s^{\beta_k}$ with $\beta_0<\beta_1<\cdots$, $\beta_k>-1$:
\[
R(s)=\sum_{k=0}^{N} c_k s^{\beta_k}+O(|s|^{\beta_{N+1}}).
\]
Then its inverse Laplace transform $r$ (supported in $t\ge0$) satisfies, as $t\to\infty$,
\[
r(t)=\sum_{\substack{0\le k\le N\\ \beta_k\notin\mathbb Z_{\ge0}}}
c_k\,\frac{t^{-\beta_k-1}}{\Gamma(-\beta_k)}
+O(t^{-\beta_{N+1}-1})+O(e^{-\gamma t})
\tag{5.1}
\]
for some $\gamma>0$.

*Proof.*  Deform the Bromwich contour to a Hankel contour $\mathcal H$ around the negative real axis together with small circles around the finite set of poles in $\Re s<0$.  The poles give exponentially decaying residues.  On the two sides of the cut, $s=-r\pm i0=re^{\pm i\pi}$; for $\beta\notin\mathbb Z_{\ge0}$,
\[
\mathcal L^{-1}\{s^\beta\}(t)
=\frac{1}{2\pi i}\int_{\mathcal H}e^{st}s^\beta\,ds
=-\frac{\Gamma(\beta+1)\sin(\pi\beta)}{\pi}\,t^{-\beta-1}
=\frac{t^{-\beta-1}}{\Gamma(-\beta)},
\]
using the reflection formula $\Gamma(\beta+1)\Gamma(-\beta)=-\pi/\sin(\pi\beta)$; if $\beta\in\mathbb Z_{\ge0}$, the discontinuity vanishes and the term represents a distribution supported at $t=0$.  Summing the finite expansion and bounding the remainder by the Hankel integral gives (5.1). $\square$

We apply Lemma 5.1 to $R$ in (4.5).  Since $P_0(s)$ is analytic at $s=0$ (its poles are at $\pm i\Omega\ne0$), its Taylor expansion at $0$ contains only nonnegative integer powers, which contribute nothing to the $t>0$ algebraic tail.  The non-integer powers of $R(s)$ near $0$ come from the explicit expressions in (4.2).  Expanding
\[
\frac1{D(s)}=\frac1{\omega^2}-\frac{a s^\alpha+s^2}{\omega^4}
+\frac{(a s^\alpha+s^2)^2}{\omega^6}+O\bigl(|s|^{3\alpha}+|s|^{2+\alpha}\bigr)
\tag{5.2}
\]
and
\[
\frac{s}{s^2+\Omega^2}=\frac{s}{\Omega^2}-\frac{s^3}{\Omega^4}+O(s^5),
\tag{5.3}
\]
we obtain, keeping the non-integer powers in increasing order:
\[
\frac{(s+a s^{\alpha-1})x_0}{D(s)}
=\frac{a x_0}{\omega^2}s^{\alpha-1}
-\frac{a^2x_0}{\omega^4}s^{2\alpha-1}
+\frac{x_0}{\omega^2}s+O(|s|^{\min(\alpha+1,3\alpha-1)}),
\tag{5.4}
\]
\[
\frac{v_0}{D(s)}=\frac{v_0}{\omega^2}-\frac{a v_0}{\omega^4}s^\alpha
+\frac{a^2v_0}{\omega^6}s^{2\alpha}+O(|s|^{\min(2+\alpha,3\alpha)}),
\tag{5.5}
\]
\[
\frac{F s}{(s^2+\Omega^2)D(s)}
=\frac{F}{\Omega^2\omega^2}s
-\frac{F a}{\Omega^2\omega^4}s^{\alpha+1}
+\frac{F a^2}{\Omega^2\omega^6}s^{2\alpha+1}
+O\bigl(|s|^3+|s|^{\alpha+3}+|s|^{3\alpha+1}\bigr).
\tag{5.6}
\]
(The nonnegative integer powers in (5.4)–(5.6) do not contribute for $t>0$.)

Applying Lemma 5.1 with
$\mathcal L^{-1}\{s^\beta\}=t^{-\beta-1}/\Gamma(-\beta)$ for noninteger $\beta$ yields:

* If $x_0\ne0$, the leading term is $a x_0\omega^{-2}s^{\alpha-1}$, giving
  $\dfrac{a x_0}{\omega^2}\dfrac{t^{-\alpha}}{\Gamma(1-\alpha)}$;
  the next non-integer exponent is $2\alpha-1$ (unless it is a nonnegative integer, in which case it is absent and the next one is larger), giving a remainder $O(t^{-2\alpha})$.
* If $x_0=0$ and $v_0\ne0$, the leading non-integer term is $-a v_0\omega^{-4}s^\alpha$, giving
  $-\dfrac{a v_0}{\omega^4}\dfrac{t^{-\alpha-1}}{\Gamma(-\alpha)}$; the next exponent is $2\alpha$ (or larger if absent), giving $O(t^{-2\alpha-1})$.
* If $x_0=v_0=0$, the leading non-integer term is $-Fa/(\Omega^2\omega^4)s^{\alpha+1}$, giving
  $-\dfrac{Fa}{\Omega^2\omega^4}\dfrac{t^{-\alpha-2}}{\Gamma(-\alpha-1)}$; the next exponent is $2\alpha+1$ (or larger), giving $O(t^{-2\alpha-2})$.
* All remaining terms decay faster, and the poles of $D$ in $\Re s<0$ contribute $O(e^{-\gamma t})$.

This proves (0.4) and (2.2), and therefore $x(t)-p(t)\to0$ in all cases.  Since the leading coefficients in (0.4) are nonzero for $a,F>0$ (and $\Gamma(1-\alpha),\Gamma(-\alpha),\Gamma(-\alpha-1)\ne0$ because $\alpha$ is noninteger), the stated rates are attained, i.e. they are sharp.  Global existence and uniqueness of the Caputo solution were recalled in Section 4.  $\square$

---

## 6. Proof of Theorem 2.1(c): exact amplitude geometry and sharp threshold

Let
\[
H(\Omega):=|D(i\Omega)|^2
=(\omega^2-\Omega^2)^2+2a\cos(\pi\alpha/2)\,\Omega^\alpha(\omega^2-\Omega^2)+a^2\Omega^{2\alpha}.
\tag{6.1}
\]
Since $R(\Omega)=F/\sqrt{H(\Omega)}$ and $R(0)=F/\omega^2$, the strict amplification condition $R(\Omega)>R(0)$ is
\[
H(\Omega)<\omega^4.
\tag{6.2}
\]
Put $\theta=\pi\alpha/2$, $c=\cos\theta>0$, $s_0=\sin\theta>0$, $\Omega=\omega u$ and $a=A\omega^{2-\alpha}$ (so $A$ is the dimensionless damping parameter).  Then
\[
H(\omega u)=\omega^4\bigl|1-u^2+A u^\alpha e^{i\theta}\bigr|^2,
\]
and (6.2) becomes
\[
\bigl|1-u^2+A u^\alpha e^{i\theta}\bigr|^2<1.
\tag{6.3}
\]
Set $x=A u^\alpha>0$.  Expanding (6.3) gives the quadratic inequality
\[
q_u(x):=x^2+2c(1-u^2)x+u^2(u^2-2)<0.
\tag{6.4}
\]
The discriminant of $q_u$ is $4\Delta(u)$ with
\[
\Delta(u)=c^2+s_0^2(2u^2-u^4).
\tag{6.5}
\]
Writing $w=u^2$, $\Delta\ge0$ iff $s_0^2 w(2-w)+c^2\ge0$, i.e.
$(w-1)^2\le 1+c^2/s_0^2=\csc^2\theta=1/s_0^2$, hence
\[
0<w\le 1+\frac1{s_0}\quad\Longleftrightarrow\quad
0<u\le u_{\max}:=\sqrt{1+\frac1{s_0}}.
\tag{6.6}
\]
For $u>u_{\max}$, $\Delta<0$ and $q_u(x)>0$ for all real $x$, so amplification is impossible.  For $0<u\le u_{\max}$, the two roots of $q_u$ are
\[
x_\pm(u)=c(u^2-1)\pm\sqrt{\Delta(u)},
\]
so
\[
A_\pm(u)=\frac{x_\pm(u)}{u^\alpha}
=\frac{c(u^2-1)\pm\sqrt{c^2+s_0^2(2u^2-u^4)}}{u^\alpha}.
\tag{6.7}
\]
Because $q_u$ is a convex quadratic, (6.4) is equivalent to $x_-(u)<x<x_+(u)$, i.e.
\[
A_-(u)<A<A_+(u).
\tag{6.8}
\]
(For $u<\sqrt2$, $x_-x_+=u^2(u^2-2)<0$, so $A_-(u)<0$ and only the upper inequality is effective.)  This proves the equivalence (0.7).

It remains to prove the global threshold statement.  The function $A_+$ is continuous on $(0,u_{\max}]$.  As $u\downarrow0$,
\[
\sqrt{\Delta(u)}=c+\frac{s_0^2}{c}u^2+O(u^4),\qquad
c(u^2-1)+\sqrt{\Delta(u)}=\frac{u^2}{c}+O(u^4),
\]
so $A_+(u)=u^{2-\alpha}/c+O(u^{4-\alpha})\to0$ because $2-\alpha>1$.  Also $A_+(u_{\max})=c(u_{\max}^2-1)/u_{\max}^\alpha=c/(s_0u_{\max}^\alpha)$ is finite, and $A_+(1)$ is obtained with $\Delta(1)=c^2+s_0^2=1$:
\[
A_+(1)=\frac{0+1}{1}=1.
\tag{6.9}
\]
Hence the maximum
\[
\mathcal A_c(\alpha):=\max_{0<u\le u_{\max}}A_+(u)
\]
is finite, positive and at least $1$.

If $A\ge\mathcal A_c(\alpha)$, then $A\ge A_+(u)$ for every $u\in(0,u_{\max}]$ and $q_u(Au^\alpha)\ge0$ everywhere (and $q_u>0$ for $u>u_{\max}$), so (6.3) never holds strictly; thus $R(\Omega)\le R(0)$ for all $\Omega>0$.

Conversely, suppose $0<A<\mathcal A_c(\alpha)$.  Let $u_0\in(0,u_{\max}]$ satisfy $A_+(u_0)=\mathcal A_c(\alpha)>A$.  If $u_0\le\sqrt2$, then $A_-(u_0)<0<A<A_+(u_0)$, and (6.8) holds at $u_0$.  If $u_0>\sqrt2$, then both roots are positive; if $A_-(u_0)<A$ we are done again.  Otherwise $A\ge A_-(u_0)$; if $A<1$, then at $u=1$ we have $A_-(1)=-1<A<1=A_+(1)$ and (6.8) holds.  If $A\ge1$, note $A_+(1)=1\le A<A_+(u_0)$; by continuity of $A_+$ there is a component interval starting at a first point $u_1\in[1,u_0)$ where $A_+(u_1)=A$, and for $u\in(u_1,u_0]$ we have $A_+(u)>A$; for $u$ just above $u_1$, $A_-(u)<A_+(u)$ and by choosing $u$ sufficiently close to $u_1$ (or simply because at $u_1$, $A_-(u_1)<A_+(u_1)=A$), we get $A_-(u)<A<A_+(u)$.  Thus (6.8) holds for some $u$, proving existence of an amplifying frequency and (0.8).

Finally, $u\mapsto h_A(u):=|1-u^2+A u^\alpha e^{i\theta}|^2$ is continuous on $[0,\infty)$ with $h_A(0)=1$ and $h_A(u)\to\infty$ as $u\to\infty$, so its minimum is attained on a compact set; therefore $\max_{\Omega>0}R(\Omega)=F/(\omega^2\min_{u\ge0}\sqrt{h_A(u)})$ is attained.  If $A<\mathcal A_c$, the minimum is strictly below $1$ by the above, so the resonant maximum is strictly larger than the static response; if $A\ge\mathcal A_c$, the minimum equals $1$ (attained at $u=0$, and possibly also at a boundary point when $A=\mathcal A_c$).  $\square$

---

## 7. Scope, limitations, and relation to archived work

* **Model scope.**  Equation (0.1) is the linearised (small-amplitude, nonrelativistic-limit) fractional oscillator of archived report m2 (Part V), with $a=\lambda/m$ and external periodic forcing added.  It is written in the rest frame of the harmonic potential; the preferred-frame no-go statement and the nonlinear finite-amplitude elliptic solutions of m2 are unchanged and are not reproved here.  The periodic steady state necessarily uses the translation-invariant Weyl derivative (1.1), as anticipated in m2 Remark 4.4; the Caputo initial-value problem is proved to converge to that Weyl-periodic response.
* **What is new relative to the archive.**  Archived m2 proves the homogeneous Caputo stability and algebraic tails (Theorem 4.1) and identifies the driven/nonharmonic problem as open (Open problem 5) and the periodic Weyl formulation as a different close problem (Remark 4.4).  The new results here are: the explicit unique Weyl-periodic response and its amplitude (0.2)–(0.3); the global attraction of the Caputo IVP with exact transient laws (0.4) including the new forcing-generated $t^{-\alpha-2}$ term in the zero-initial-data case; and the exact resonance geometry with the sharp threshold $\mathcal A_c(\alpha)$ and exact frequency criterion (0.7)–(0.8).  We use, without reproving, the archived linear Volterra well-posedness/resolvent estimates (m2 Appendix A) and the standard Hankel asymptotic lemma (proved here in Lemma 5.1 for completeness, matching m2 Lemma B.1).
* **What is not claimed.**  No claim is made for the nonlinear finite-amplitude relativistic oscillator, for the RL derivative, for $\alpha\ge1$, for non-sinusoidal or time-dependent forcing, or for a closed elementary formula for the one-variable constant $\mathcal A_c(\alpha)$ beyond the explicit maximization (0.6) and the exact criterion (0.7).  No literature-priority claim is made.  The numerical script `verify.py` is a deterministic verification tool; all assertions of the theorem are proved analytically above.

---

## Appendix A. Auxiliary details and verification summary

* The key inequality (6.4) is an identity in $x=A u^\alpha$; its discriminant computation (6.5) uses $c^2+s_0^2=1$.
* The formula $D(-i\Omega)=\overline{D(i\Omega)}$ follows from the principal branch because $\overline{(i\Omega)^\alpha}=(-i\Omega)^\alpha$ for $\Omega>0$.
* `verify.py` checks (i) the periodic residual and amplitude formula over a grid of $(\alpha,a,\omega,\Omega)$; (ii) the quadratic inequality/root criterion and the sharp threshold $\mathcal A_c(\alpha)$; (iii) the Laplace/Hankel tail coefficients (0.4) by independent high-precision numerical Laplace inversion; (iv) convergence of a deterministic product-integration discretisation of the Caputo IVP to the Weyl-periodic response; and (v) symbolic/rational identities for the leading expansion coefficients.  Its saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`.
