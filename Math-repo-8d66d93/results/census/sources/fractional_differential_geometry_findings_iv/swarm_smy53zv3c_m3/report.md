# Nonzero initial slope does not restore gauge covariance or the cocycle law for Caputo fractional parallel transport of order $1<\alpha<2$

**Member:** `m3` — **swarm:** `smy53zv3c` — **direction:** `d6` (DG3).

**Status.** Complete, self-contained no-go theorem with exact constants and a deterministic verification script (`verify.py`, output in `verify_output.txt`). No literature priority is claimed. The result closes the nonzero-$U'(0)$ case left open in archived Part II (Open point 4) and in the third-order follow-up report (scope limitation 3), for every order $1<\alpha<2$ and every positive scale $\kappa$.

---

## 0. Result in one paragraph

For the Caputo parallel-transport equation of order $1<\alpha<2$,
\[
{}^C D_{0+}^{\alpha}U(t)=-\kappa A(t)U(t),\qquad U(0)=I,\qquad U'(0)=B,
\]
the extra initial derivative $B=U'(0)$ is not supplied canonically by a connection. We prove that **no choice of $B$ whatsoever** — local or nonlocal in the connection, allowed to depend on $\alpha$, $\kappa$, the path and the frame — can restore either time-dependent gauge covariance or the path-groupoid cocycle law. The obstruction is quantitative and sharp:

* Under a pure gauge transformation $g(t)=e^{tX}$ from $A\equiv0$ to the constant coefficient $A'\equiv X$, covariance at $t=0$ forces the initial slopes to obey $B_X=B_0-X$. Inserting this into the exact constant-coefficient solution gives, for every $X\neq0$,
  \[
  U_X(t)-e^{-tX}(I+tB_0)
  =-\frac{\kappa}{\Gamma(\alpha+1)}X\,t^{\alpha}+O(t^2)
  \neq0\qquad(t\downarrow0),
  \]
  because $t^2=o(t^{\alpha})$ for $1<\alpha<2$. At $\alpha=\tfrac32$ the exact leading coefficient is $-\frac{4\kappa}{3\sqrt{\pi}}X$.
* For a constant nonzero coefficient $A_0$, any solution with $U(0)=I$ and any initial derivative obeys
  \[
  U(t)^2-U(2t)=\frac{\kappa(2^{\alpha}-2)}{\Gamma(\alpha+1)}A_0\,t^{\alpha}+o(t^{\alpha})\neq0
  \qquad(t\downarrow0).
  \]
  More generally, no continuous one-parameter matrix semigroup $U(t)=e^{tC}$ can satisfy the Caputo equation with $A_0\neq0$, since ${}^C D_{0+}^{\alpha}e^{tC}=O(t^{2-\alpha})\to0$ whereas $-\kappa A_0e^{tC}\to-\kappa A_0\neq0$.
* Consequently, the only initial slope compatible with first-order gauge covariance is the $\alpha$- and $\kappa$-independent classical expression $B(A)=-A(0)+B_0$ (and $B=-A(0)$ after normalizing $B(0)=0$). No $\alpha$-dependent rescaling survives, and the classical expression still fails at order $t^{\alpha}$.

The threshold $1<\alpha<2$ is genuine: at $\alpha=1$ the ordinary parallel transport is both gauge covariant and a cocycle, and all obstructions vanish.

---

## 1. Setup and preliminary lemmas

Let $\mathbb K=\mathbb R$ or $\mathbb C$, $d\ge1$, $\kappa>0$, $1<\alpha<2$, and $T>0$. Along a path $\gamma:[0,T]\to M$ in a local trivialization of a bundle, let $A\in C([0,T];\mathrm{Mat}_d(\mathbb K))$ be the pullback connection coefficient. We use the convention of archived Part II: a section with components $v(t)$ has covariant derivative $e(t)(\dot v+A v)$.

### 1.1 The Caputo problem and its Volterra form

For $U\in C^1([0,T];\mathrm{Mat}_d(\mathbb K))$ with $U'$ absolutely continuous on compact subintervals of $(0,T]$, the Caputo derivative of order $1<\alpha<2$ is
\[
{}^C D_{0+}^{\alpha}U(t)
=\frac{1}{\Gamma(2-\alpha)}\int_0^t (t-s)^{1-\alpha}U''(s)\,ds,\qquad 0<t\le T.
\tag{1.1}
\]
We impose
\[
U(0)=I,\qquad U'(0)=B\in\mathrm{Mat}_d(\mathbb K),
\tag{1.2}
\]
where $B$ is an arbitrary prescribed initial slope. The value of $B$ may in principle depend on $\alpha,\kappa$, on the connection, on the path and on any other data; the no-go results below allow this.

Let $I_{0+}^{\beta}$ denote the Riemann–Liouville integral of order $\beta>0$:
\[
(I_{0+}^{\beta}f)(t)=\frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds.
\]
Since $I_{0+}^{\alpha}I_{0+}^{2-\alpha}=I_{0+}^{2}$ and
\[
I_{0+}^{2}U''(t)=\int_0^t(t-s)U''(s)\,ds
=U(t)-U(0)-tU'(0),
\]
the Caputo equation ${}^C D_{0+}^{\alpha}U=-\kappa A(t)U$ with (1.2) is equivalent to the linear Volterra equation
\[
U(t)=I+tB-\frac{\kappa}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}A(s)U(s)\,ds,
\qquad 0\le t\le T.
\tag{1.3}
\]

**Lemma 1.1 (Volterra well-posedness for arbitrary initial slope).**
Let $A\in C([0,T];\mathrm{Mat}_d(\mathbb K))$, $M=\max_{[0,T]}\|A\|$ for a fixed submultiplicative matrix norm, and let $B\in\mathrm{Mat}_d(\mathbb K)$. Then (1.3) has a unique continuous solution $U\in C([0,T];\mathrm{Mat}_d(\mathbb K))$. It is given by the uniformly convergent Neumann series
\[
U(t)=\sum_{n=0}^{\infty}(T_A^n f)(t),\qquad f(t)=I+tB,
\tag{1.4}
\]
where
\[
(T_A g)(t):=-\frac{\kappa}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}A(s)g(s)\,ds.
\]
Moreover $\|T_A^n g(t)\|\le \dfrac{(\kappa M)^n\|g\|_{\infty,[0,T]}\,t^{n\alpha}}{\Gamma(n\alpha+1)}$, and every continuous solution of (1.3) automatically satisfies $U(t)=I+tB+O(t^{\alpha})$, hence $U'(0)=B$.

*Proof.* The bound on $T_A^n$ is proved by induction using the simplex identity
\[
\int_{0\le s_n\le\cdots\le s_1\le t}\prod_{j=1}^n\frac{(s_{j-1}-s_j)^{\alpha-1}}{\Gamma(\alpha)}\,ds_n\cdots ds_1
=\frac{t^{n\alpha}}{\Gamma(n\alpha+1)},\qquad s_0=t,
\]
which itself follows from the beta integral. Since $\Gamma(n\alpha+1)$ grows faster than any exponential, the series (1.4) converges uniformly on $[0,T]$ and telescopes to the unique continuous solution (the difference of two solutions is bounded by the $n$-th iterate bound, which tends to $0$). The last statement follows immediately from (1.3), because the integral is $O(t^{\alpha})=o(t)$ as $t\downarrow0$ for $\alpha>1$. $\square$

### 1.2 Exact constant-coefficient solution with nonzero initial slope

Let the two-parameter Mittag–Leffler function be
\[
E_{\alpha,\beta}(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+\beta)},\qquad \alpha>0,\ \beta\in\mathbb C,
\]
and for a matrix $X$ write $E_{\alpha,\beta}(X)=\sum_{n\ge0}X^n/\Gamma(\alpha n+\beta)$.

**Lemma 1.2 (constant coefficient, arbitrary initial slope).**
If $A(t)\equiv A_0\in\mathrm{Mat}_d(\mathbb K)$ is constant, the unique solution of (1.3) with $U(0)=I$, $U'(0)=B$ is, exactly,
\[
\boxed{\ U_{A_0,B}(t)
=E_{\alpha}(-\kappa t^{\alpha}A_0)
+t\,E_{\alpha,2}(-\kappa t^{\alpha}A_0)\,B\ }
\tag{1.5}
\]
where explicitly
\[
U_{A_0,B}(t)
=\sum_{n=0}^{\infty}\frac{(-\kappa t^{\alpha}A_0)^n}{\Gamma(n\alpha+1)}
+t\sum_{n=0}^{\infty}\frac{(-\kappa t^{\alpha}A_0)^n B}{\Gamma(n\alpha+2)}.
\tag{1.6}
\]
The factor $B$ is on the right; no commutativity between $A_0$ and $B$ is assumed.

*Proof.* For constant $A_0$, the operator $T_{A_0}$ maps $g$ to $-\kappa A_0 I_{0+}^{\alpha}g$. Hence
\[
T_{A_0}^n f(t)=(-\kappa)^n A_0^n\,I_{0+}^{n\alpha}(I+tB)(t).
\]
Using $I_{0+}^{n\alpha}(1)=t^{n\alpha}/\Gamma(n\alpha+1)$ and
$I_{0+}^{n\alpha}(tB)=t^{n\alpha+1}B/\Gamma(n\alpha+2)$ in (1.4) gives (1.6), which is (1.5). $\square$

**Lemma 1.3 (small-time expansion).**
For constant $A_0$ and arbitrary $B$, with $1<\alpha<2$,
\[
U_{A_0,B}(t)
=I+tB-\frac{\kappa A_0}{\Gamma(\alpha+1)}t^{\alpha}
-\frac{\kappa A_0B}{\Gamma(\alpha+2)}t^{\alpha+1}
+O(t^{2\alpha})\qquad(t\downarrow0).
\tag{1.7}
\]
In particular
\[
U_{A_0,B}(t)=I+tB-\frac{\kappa A_0}{\Gamma(\alpha+1)}t^{\alpha}+O(t^{\alpha+1}),
\qquad t^{\alpha+1}=o(t^{\alpha}).
\tag{1.8}
\]

*Proof.* The exponents appearing in (1.6) are $n\alpha$ and $n\alpha+1$. For $1<\alpha<2$ they start as
\[
0,\quad 1,\quad \alpha,\quad \alpha+1,\quad 2\alpha,\quad 2\alpha+1,\ldots
\]
with $2\alpha>\alpha+1$. Keeping the first four terms gives (1.7); retaining only the first three gives (1.8). All matrix series converge absolutely. $\square$

### 1.3 Caputo derivative of a matrix exponential

**Lemma 1.4 (exact exponential identity).**
For every $C\in\mathrm{Mat}_d(\mathbb K)$ and $1<\alpha<2$,
\[
{}^C D_{0+}^{\alpha}e^{tC}
=t^{2-\alpha}C^2\sum_{k=0}^{\infty}\frac{(tC)^k}{\Gamma(k+3-\alpha)}
=\frac{C^2}{\Gamma(3-\alpha)}\,t^{2-\alpha}+O(t^{3-\alpha})
\qquad(t\downarrow0).
\tag{1.9}
\]
In particular ${}^C D_{0+}^{\alpha}e^{tC}\to0$ as $t\downarrow0$.

*Proof.* Since $(e^{sC})''=C^2e^{sC}$,
\[
{}^C D_{0+}^{\alpha}e^{tC}
=\frac{C^2}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}e^{sC}\,ds.
\]
Expanding $e^{sC}=\sum_{k\ge0}s^kC^k/k!$ and using
\[
\int_0^t(t-s)^{1-\alpha}s^k\,ds
=t^{k+2-\alpha}\frac{\Gamma(2-\alpha)\,k!}{\Gamma(k+3-\alpha)}
\]
gives the first equality in (1.9); the asymptotics follow because $\Gamma(k+3-\alpha)^{-1}$ is bounded for $k\ge0$. Since $2-\alpha>0$, $t^{2-\alpha}\to0$. $\square$

### 1.4 Continuous matrix semigroups

**Lemma 1.5 (continuous semigroups are exponentials).**
If $U:[0,T]\to\mathrm{Mat}_d(\mathbb K)$ is continuous, $U(0)=I$, and
$U(t+s)=U(t)U(s)$ whenever $t,s\ge0$ and $t+s\le T$, then there is $C\in\mathrm{Mat}_d(\mathbb K)$ with $U(t)=e^{tC}$ for all $t\in[0,T]$.

*Proof.* Put $V(t)=\int_0^t U(r)\,dr$. All $U(r)$ commute because $U(r)U(s)=U(r+s)=U(s)U(r)$. For $t,h>0$ with $t+h\le T$,
\[
V(t+h)-V(t)=\int_0^h U(t+s)\,ds=U(t)\int_0^hU(s)\,ds=U(t)V(h).
\tag{1.10}
\]
Since $U(s)=I+o(1)$ as $s\downarrow0$ uniformly on $[0,h]$, we have $V(h)=hI+o(h)$; fix a small $h_0>0$ for which $V(h_0)$ is invertible. Then (1.10) gives, on $[0,T-h_0]$,
\[
U(t)=\bigl[V(t+h_0)-V(t)\bigr]V(h_0)^{-1}.
\tag{1.11}
\]
Also $(V(t+h)-V(t))/h=U(t)V(h)/h\to U(t)$ as $h\downarrow0$, so $V$ is $C^1$ with $V'=U$. By (1.11), $U$ is $C^1$. Let $C=U'(0)$. From
$U(t+h)-U(t)=U(t)(U(h)-I)=U(t)(hC+o(h))$ we get the right derivative $U'(t)=U(t)C$; the left difference quotient gives the same by continuity. Hence $U'=UC$ and $U(0)=I$, so $U(t)=e^{tC}$. $\square$

---

## 2. No finite initial derivative restores time-dependent gauge covariance

Along a fixed path, a change of frame $e'(t)=e(t)g(t)$ with $g(0)=I$ transforms
\[
A'(t)=g(t)^{-1}A(t)g(t)+g(t)^{-1}\dot g(t).
\tag{2.1}
\]
Gauge covariance of parallel transport means that if $U_A$ is the transport matrix computed in the old frame and $U_{A'}$ in the new frame, then
\[
U_{A'}(t)=g(t)^{-1}U_A(t)g(0)=g(t)^{-1}U_A(t)
\qquad\text{for all }t.
\tag{2.2}
\]
At $t=0$ this forces $U_{A'}'(0)=-\dot g(0)+U_A'(0)$.

**Theorem 2.1 (gauge-covariance no-go for every initial slope).**
Fix $1<\alpha<2$, $\kappa>0$, $d\ge1$. There is no assignment $A\mapsto U_A'(0)\in\mathrm{Mat}_d(\mathbb K)$ (depending on $\alpha,\kappa$, on the path, or on the connection in any way) for which the Caputo transport with $U(0)=I$ is time-dependent gauge covariant.

More precisely, take a straight segment and the constant connections $A\equiv0$ and $A\equiv X$, where $X\in\mathrm{Mat}_d(\mathbb K)$. Let $B_0$ and $B_X$ be the respective initial slopes of the chosen solutions. If gauge covariance holds for the frame change $g(t)=e^{tX}$ (so $g(0)=I$, $g^{-1}\dot g=X$, and $A'=X$), then necessarily
\[
B_X=B_0-X,
\tag{2.3}
\]
and consequently, for every $X\neq0$ and all sufficiently small $t>0$,
\[
\boxed{\ 
U_X(t)-e^{-tX}(I+tB_0)
=-\frac{\kappa}{\Gamma(\alpha+1)}X\,t^{\alpha}+O(t^2)\neq0.
\ }
\tag{2.4}
\]
Thus gauge covariance is impossible.

*Proof.* For $A\equiv0$, Lemma 1.2 gives exactly
$U_0(t)=I+tB_0$ (because $E_{\alpha,2}(0)=1$). Under $g(t)=e^{tX}$, equation (2.1) gives $A'(t)=X$ identically. Covariance (2.2) reads
\[
U_X(t)=e^{-tX}(I+tB_0).
\tag{2.5}
\]
Differentiating (2.5) at $t=0$ and using $U_X(0)=U_0(0)=I$ gives
$B_X=-X+B_0$, which is (2.3).

Now apply Lemma 1.2 to the constant coefficient $X$ and initial slope $B_X=B_0-X$:
\[
U_X(t)=E_{\alpha}(-\kappa t^{\alpha}X)
+t\,E_{\alpha,2}(-\kappa t^{\alpha}X)(B_0-X).
\]
By Lemma 1.3,
\[
U_X(t)=I+t(B_0-X)-\frac{\kappa X}{\Gamma(\alpha+1)}t^{\alpha}+O(t^{\alpha+1}).
\tag{2.6}
\]
On the other hand, expanding the exponential in (2.5),
\[
e^{-tX}(I+tB_0)
=I+t(B_0-X)+O(t^2).
\tag{2.7}
\]
Subtracting (2.7) from (2.6), and using $1<\alpha<2$ so that $t^2=o(t^{\alpha})$ and $t^{\alpha+1}=o(t^{\alpha})$, yields
\[
U_X(t)-e^{-tX}(I+tB_0)
=-\frac{\kappa X}{\Gamma(\alpha+1)}t^{\alpha}+O(t^2).
\tag{2.8}
\]
Equivalently,
\[
\lim_{t\downarrow0}\frac{1}{t^{\alpha}}
\Bigl(U_X(t)-e^{-tX}(I+tB_0)\Bigr)
=-\frac{\kappa}{\Gamma(\alpha+1)}X\neq0
\quad\text{if }X\neq0.
\tag{2.9}
\]
This contradicts (2.5) for every $X\neq0$; hence no initial-slope rule can make (2.2) hold. $\square$

**Corollary 2.2 (what first-order covariance forces, and explicit sharp defect).**
1. Suppose the initial slope is given by a local rule that on constant connections depends only on $A(0)$ (possibly on $\alpha,\kappa$): $B(A)=B_{\mathrm{loc}}(A(0))$. Then differentiating covariance at $t=0$ as in Theorem 2.1 forces
\[
B_{\mathrm{loc}}(X)=B_{\mathrm{loc}}(0)-X
\qquad\text{for every }X\in\mathrm{Mat}_d(\mathbb K).
\tag{2.10}
\]
Hence the only first-order gauge-compatible local rule is $B_{\mathrm{loc}}(A)=B_0-A(0)$, which is independent of $\alpha$ and $\kappa$. In particular, a linear rule $B(A)=-c(\alpha,\kappa)A(0)+B_0$ is compatible at first order only when $c\equiv1$. If one normalizes the trivial connection to have trivial transport, $U_0(t)\equiv I$, then $B_0=0$ and the unique candidate is the classical slope $B(A)=-A(0)$.
2. Even that unique candidate fails. For $A\equiv X$ and $B_X=-X$ (or $B_X=B_0-X$), with any $B_0$,
\[
U_X(t)-e^{-tX}(I+tB_0)
=-\frac{\kappa}{\Gamma(\alpha+1)}X\,t^{\alpha}+O(t^2).
\tag{2.11}
\]
At $\alpha=\tfrac32$, $\Gamma(\tfrac52)=\tfrac34\sqrt{\pi}$, so for $X\neq0$,
\[
U_X(t)-e^{-tX}(I+tB_0)
=-\frac{4\kappa}{3\sqrt{\pi}}X\,t^{3/2}+O(t^2),
\qquad
\frac{4\kappa}{3\sqrt{\pi}}>0.
\tag{2.12}
\]
3. For $d=1$ and $X=\lambda\in\mathbb K\setminus\{0\}$, all matrices commute and the exact defect is
\[
\begin{aligned}
D_{\lambda}(t)
&=E_{\alpha}(-\kappa\lambda t^{\alpha})
 -e^{-\lambda t} \\
&\quad+t\Bigl[E_{\alpha,2}(-\kappa\lambda t^{\alpha})(B_0-\lambda)
 -e^{-\lambda t}B_0\Bigr]
=-\frac{\kappa\lambda}{\Gamma(\alpha+1)}t^{\alpha}+O(t^2).
\end{aligned}
\tag{2.13}
\]
The leading coefficient is independent of $B_0$ and nonzero for every $\lambda\neq0$.

*Proof.* Item 1 is the derivative relation (2.3) evaluated at $X$ plus linearity: for $B(A)=-cA+B_0$ one has $B(X)=B_0-cX$, and equality with $B_0-X$ for all $X$ forces $c=1$. Items 2 and 3 are (2.8) and the scalar specialization of the exact formula (1.5). $\square$

---

## 3. No initial derivative restores the cocycle law

For a constant connection coefficient $A_0$ along a straight segment, the restriction of a path-groupoid cocycle to durations $t,s\ge0$ would read
\[
U_{A_0}(t+s)=U_{A_0}(s)\,U_{A_0}(t),\qquad U_{A_0}(0)=I.
\tag{3.1}
\]
In particular, when $s=t$, it requires $U(2t)=U(t)^2$.

**Theorem 3.1 (direct cocycle defect for arbitrary initial slope).**
Let $A_0\in\mathrm{Mat}_d(\mathbb K)\setminus\{0\}$ be constant and let $B\in\mathrm{Mat}_d(\mathbb K)$ be any initial derivative that is assigned independently of the duration (so the same rule gives the same $B$ for a segment of duration $t$ and one of duration $2t$). Then for $1<\alpha<2$ and $t\downarrow0$,
\[
\boxed{\ 
U_{A_0,B}(t)^2-U_{A_0,B}(2t)
=\frac{\kappa\,(2^{\alpha}-2)}{\Gamma(\alpha+1)}\,A_0\,t^{\alpha}+o(t^{\alpha}).
\ }
\tag{3.2}
\]
Since $2^{\alpha}>2$ for $\alpha>1$ and $A_0\neq0$, this is nonzero for every sufficiently small $t>0$. At $\alpha=\tfrac32$,
\[
U_{A_0,B}(t)^2-U_{A_0,B}(2t)
=\frac{8\kappa(\sqrt2-1)}{3\sqrt{\pi}}\,A_0\,t^{3/2}+o(t^{3/2}).
\tag{3.3}
\]

*Proof.* By Lemma 1.3,
\[
U(t)=I+tB-\frac{\kappa A_0}{\Gamma(\alpha+1)}t^{\alpha}+O(t^{\alpha+1})
=I+tB-\frac{\kappa A_0}{\Gamma(\alpha+1)}t^{\alpha}+O(t^{2}),
\]
because $\alpha+1>2$ for $\alpha>1$. Squaring and keeping the lowest-order terms (note $t^2=o(t^{\alpha})$ and $t^{\alpha+1}=o(t^{\alpha})$) gives
\[
U(t)^2
=I+2tB-\frac{2\kappa A_0}{\Gamma(\alpha+1)}t^{\alpha}+o(t^{\alpha}).
\]
Replacing $t$ by $2t$ in the same expansion gives
\[
U(2t)=I+2tB-\frac{\kappa 2^{\alpha}A_0}{\Gamma(\alpha+1)}t^{\alpha}+o(t^{\alpha}).
\]
Subtracting yields (3.2), and $2^{\alpha}-2>0$ at $\alpha=3/2$ gives (3.3). $\square$

**Theorem 3.2 (no continuous semigroup solution for any duration-dependent slope).**
Let $A_0\in\mathrm{Mat}_d(\mathbb K)\setminus\{0\}$ and $1<\alpha<2$. There is no continuous $U:[0,T]\to\mathrm{Mat}_d(\mathbb K)$ satisfying $U(0)=I$, the semigroup law $U(t+s)=U(t)U(s)$ for $t+s\le T$, and the Caputo equation ${}^C D_{0+}^{\alpha}U=-\kappa A_0 U$ on $(0,T]$, regardless of the initial slope $U'(0)$ (even if that slope is allowed to depend on $T$ or on the path).

*Proof.* By Lemma 1.5, a continuous semigroup with $U(0)=I$ has $U(t)=e^{tC}$ for some matrix $C$. By Lemma 1.4,
\[
{}^C D_{0+}^{\alpha}U(t)
=\frac{C^2}{\Gamma(3-\alpha)}t^{2-\alpha}+O(t^{3-\alpha})
\longrightarrow 0\qquad(t\downarrow0).
\]
But the right-hand side of the Caputo equation satisfies
\[
-\kappa A_0 e^{tC}\longrightarrow -\kappa A_0\neq0
\qquad(t\downarrow0).
\]
Taking $t\downarrow0$ in the equality gives $0=-\kappa A_0$, a contradiction. $\square$

**Corollary 3.3 (path-groupoid cocycle no-go).**
For $1<\alpha<2$ and any initial-derivative prescription, the Caputo transport cannot be a path-groupoid cocycle: its restriction to straight segments with a constant nonzero connection coefficient would be a continuous matrix semigroup solving the Caputo problem, contradicting Theorem 3.2. Theorem 3.1 quantifies the failure directly when the initial-derivative rule is duration-independent.

---

## 4. Sharpness, comparison with archived results, and scope

1. **Sharpness at $\alpha=1$.** At $\alpha=1$, ordinary parallel transport $U=e^{-tA_0}$ satisfies the cocycle law and gauge covariance, and there is no independent initial derivative. In (3.2), $2^{\alpha}-2$ vanishes at $\alpha=1$ (and is positive for $\alpha>1$), while the leading gauge defect (2.8) comes from the Caputo term of order $t^{\alpha}$ absent in the first-order equation. Thus the obstruction is specific to the non-integer order $1<\alpha<2$ and is not removable by initial data.
2. **Extension of archived results.** Archived Part II (Proposition 6.2) proved semigroup failure for the special zero slope $B=0$ and remarked that nonzero $U'(0)$ was left open. The follow-up third-order report explicitly excluded nonzero $U'(0)$ (scope limitation 3) and treated infinitesimal time-dependent gauge variations at zero slope. The present results extend both to arbitrary finite initial slope: Theorem 2.1 proves finite (not merely infinitesimal) gauge failure for every initial derivative; Theorem 3.1 gives the exact leading cocycle defect for arbitrary duration-independent $B$; Theorem 3.2 excludes even duration-dependent slopes.
3. **What is not claimed.** We do not classify modifications of the Caputo equation itself (e.g. adding memory variables, enlarging the bundle, changing the fractional derivative to Riemann–Liouville/Hadamard, or nonlocal path-space connections). We only prove that, for the Caputo initial-value problem (1.1)–(1.2) as used in archived Part II, adding or choosing the free datum $U'(0)$ cannot repair gauge covariance or the cocycle law. We also assume a finite initial derivative $B$; singular or distributional initial data are outside the scope.
4. **No commutativity assumption.** Lemmas 1.2–1.3, Theorem 2.1 and Theorem 3.1 use the matrix series (1.6); the factor $B$ remains on the right and no commutativity between $A_0$ (or $X$) and $B$ is used.
5. **Constants.** All constants are explicit: $\kappa/\Gamma(\alpha+1)$ in the gauge defect, $\kappa(2^{\alpha}-2)/\Gamma(\alpha+1)$ in the cocycle defect, and at $\alpha=3/2$ the values $4/(3\sqrt{\pi})$ and $8(\sqrt2-1)/(3\sqrt{\pi})$.

---

## 5. Computational verification

The script `verify.py` (Python 3, mpmath and sympy, deterministic) checks:

1. the symbolic constants $\Gamma(5/2)=3\sqrt{\pi}/4$, $\Gamma(3/2)=\sqrt{\pi}/2$, $2^{3/2}-2=2(\sqrt2-1)$, and the resulting coefficients in (2.12) and (3.3);
2. high-precision matrix Mittag–Leffler series evaluations of (1.5) and the small-time expansion (1.7) for several $\alpha\in(1,2)$ and noncommuting $2\times2$ matrices $A_0,B$;
3. an independent graded-mesh product-integration solver for the Volterra equation (1.3) with nonzero $B$, compared with (1.5), and a high-precision quadrature verification of the matrix identity (1.9);
4. the gauge relation $B_X=B_0-X$ and convergence of the normalized defect in (2.9) to $-\kappa X/\Gamma(\alpha+1)$, including independence of $B_0$ and nonvanishing for $X\neq0$;
5. the direct cocycle defect (3.2) and its predicted leading coefficient, and the vanishing of ${}^C D_{0+}^{\alpha}e^{tC}$ as $t\downarrow0$ against the nonzero right-hand side $-\kappa A_0$;
6. sharpness checks at $\alpha=1$ ($2^{\alpha}-2=0$) and positivity for $\alpha>1$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
