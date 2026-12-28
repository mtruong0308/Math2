# Strict monotonicity and exact supremum of the spectral-to-restricted torsion ratio on \((-1,1)\) at order \(s=\tfrac12\)

**Member:** `m4`, swarm `smy550zgn`, direction `d11` (target **PDE10 miscellany**, open edge of the accepted report `smy4zvbn2/m5`).

**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (separated classical / archived / new material), `verify.py` (deterministic verification), `verify_output.txt` (saved output ending in `ALL CHECKS PASSED`).

**Status.** Complete, self-contained proof of the strict monotonicity of the ratio \(u_S/u_I\) and of its exact supremum. The archived report `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m5/report.md` left the monotonicity of \(x\mapsto u_S(x)/u_I(x)\) on \([0,1)\) and the exact value of \(\sup_{(-1,1)}u_S/u_I\) as an explicitly unproved open edge (§8 item 3 and item 5(ii) there). Those two statements are settled here. No literature-priority claim is made.

---

## 0. Setting and statement

Let \(\Omega=(-1,1)\), and let \(A_I\) be the restricted (integral) fractional Laplacian of order \(s=\frac12\) with zero exterior data, and \(A_S=(-\Delta_D)^{1/2}\) the spectral Dirichlet fractional Laplacian on \(L^2(\Omega)\). As in the archived report `smy4zvbn2/m5`, put
\[
u_I:=A_I^{-1}\mathbf 1,\qquad u_S:=A_S^{-1}\mathbf 1 ,
\tag{0.1}
\]
so that, by the archived Theorems B and D,
\[
u_I(x)=\sqrt{1-x^2}\qquad(x\in[-1,1]),
\tag{0.2}
\]
\[
u_S(x)=\frac{4}{\pi^2}\left[\operatorname{Cl}_2\!\frac{\pi(1-x)}2+\operatorname{Cl}_2\!\frac{\pi(1+x)}2\right]
=\frac{4}{\pi^2}\int_0^{\frac{\pi(1-x)}2}\log\cot\frac t2\,dt ,
\tag{0.3}
\]
\[
u_S'(x)=\frac{2}{\pi}\log\cot\frac{\pi(x+1)}4
=-\frac{2}{\pi}\log\tan\frac{\pi(x+1)}4 ,
\qquad x\in(-1,1),
\tag{0.4}
\]
and
\[
u_S(\pm1)=0,\qquad u_S(0)=\frac{8G}{\pi^2},
\tag{0.5}
\]
where \(G=\sum_{n=0}^{\infty}(-1)^n/(2n+1)^2\) is Catalan's constant. Also \(u_S\) and \(u_I\) are even and strictly positive on \((-1,1)\).

Define the ratio
\[
R(x):=\frac{u_S(x)}{u_I(x)}=\frac{u_S(x)}{\sqrt{1-x^2}},
\qquad x\in(-1,1).
\tag{0.6}
\]

**Theorem 1 (strict monotonicity and exact supremum).**
The function \(R\) is even and continuous on \((-1,1)\), with
\[
\lim_{|x|\uparrow1}R(x)=0.
\tag{0.7}
\]
It is strictly decreasing on \([0,1)\) and strictly increasing on \((-1,0]\), and
\[
R'(x)<0\quad(0<x<1),\qquad R'(x)>0\quad(-1<x<0).
\tag{0.8}
\]
Consequently
\[
\boxed{\quad
0<R(x)<R(0)=\frac{8G}{\pi^2}
\quad\text{for every }0<|x|<1,
\qquad
\sup_{x\in(-1,1)}\frac{u_S(x)}{u_I(x)}
=\frac{u_S(0)}{u_I(0)}
=\frac{8G}{\pi^2}
=0.7424537454215443\ldots .
\quad}
\tag{0.9}
\]
The supremum is attained uniquely at \(x=0\).

**Remark.** The numerical observation `sup u_S/u_I = 8G/pi^2` and the monotonicity of \(R\) were recorded in `smy4zvbn2/m5`, §8 item 3 and checks C18a–C18b, as *numerically observed, NOT proved*. Theorem 1 proves both.

---

## 1. Imported material

All imported statements are listed separately in `sources.md`.

* **(A1) Archived torsion identities.** From `smy4zvbn2/m5`, Theorems B and D (equivalently `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m5/report.md`), we use (0.2)–(0.5): \(u_I=\sqrt{1-x^2}\); the closed form and derivative (0.3)–(0.4) of \(u_S\); \(u_S(\pm1)=0\); \(u_S(0)=8G/\pi^2\); evenness and strict positivity of \(u_S\) on \((-1,1)\). These are archived inputs and are not reproved here.
* **(C1) Elementary calculus.** For \(y\in(0,\frac{\pi}{2})\), \(\frac{d}{dy}\log\cot y=-1/(\sin y\cos y)\); \(\frac{d}{dy}\log\tan y=1/(\sin y\cos y)\); \(\sin(\frac{\pi u}{2})\ge u\) for \(u\in[0,1]\); \(\cos y<1\) on \((0,\frac{\pi}{2})\); integrability of \(\delta\log(1/\delta)\) at \(\delta=0\).

---

## 2. Auxiliary identities

Let
\[
w(x):=-u_S'(x)=\frac{2}{\pi}\log\tan\frac{\pi(x+1)}4,
\qquad x\in(-1,1).
\tag{2.1}
\]
For \(x\in[0,1)\) we have \(\frac{\pi(x+1)}4\in[\frac{\pi}{4},\frac{\pi}{2})\), so \(w(x)\ge0\) (strictly positive for \(x>0\); \(w(0)=0\)). Differentiating (2.1) with \(y=\frac{\pi(x+1)}4\) gives
\[
w'(x)=\frac{2}{\pi}\cdot\frac{1}{\sin y\cos y}\cdot\frac{\pi}{4}
=\frac{1}{2\sin y\cos y}
=\frac{1}{\sin(2y)}
=\frac{1}{\sin\frac{\pi(x+1)}2}
=\sec\frac{\pi x}{2}.
\tag{2.2}
\]
Since \(\frac{2}{\pi}<\sec\frac{\pi x}{2}\), and in fact \(\sec\frac{\pi x}{2}\ge1\) for \(x\in[0,1)\) with strict inequality for \(x>0\), we obtain from \(w(0)=0\)
\[
w(x)=\int_0^x \sec\frac{\pi t}{2}\,dt\ >\ x
\qquad(0<x<1).
\tag{2.3}
\]
Next,
\[
u_S''(x)=-w'(x)=-\sec\frac{\pi x}{2},
\qquad x\in(-1,1).
\tag{2.4}
\]
We shall also use the integral representation
\[
u_S(x)=\int_x^1 w(t)\,dt,\qquad x\in[0,1),
\tag{2.5}
\]
which follows from \(u_S'=-w\), \(u_S(1)=0\), and the integrability of \(w\) near \(1\) (indeed \(w(t)=O(\log(1/(1-t)))\) as \(t\uparrow1\)). Integrating (2.5) by parts over \([x,1-\varepsilon]\) and letting \(\varepsilon\downarrow0\) (the boundary term \(\varepsilon w(1-\varepsilon)\to0\), and \((1-t)w'(t)\le(1-t)\sec(\pi t/2)\) is bounded near \(t=1\)) gives
\[
u_S(x)=(1-x)w(x)+I(x),
\qquad
I(x):=\int_x^1(1-t)w'(t)\,dt
=\int_x^1(1-t)\sec\frac{\pi t}{2}\,dt .
\tag{2.6}
\]

---

## 3. Proof of Theorem 1

Let \(x\in(0,1)\). Since \(u_I(x)=\sqrt{1-x^2}>0\), differentiating (0.6) gives
\[
R'(x)
=\frac{u_S'(x)\sqrt{1-x^2}-u_S(x)\bigl(-\frac{x}{\sqrt{1-x^2}}\bigr)}{1-x^2}
=\frac{(1-x^2)u_S'(x)+x\,u_S(x)}{(1-x^2)^{3/2}} .
\tag{3.1}
\]
Set
\[
K(x):=(1-x^2)u_S'(x)+x\,u_S(x).
\tag{3.2}
\]
Using \(u_S'=-w\) and (2.6),
\[
K(x)=-(1-x^2)w(x)+x\bigl[(1-x)w(x)+I(x)\bigr]
=-(1-x)w(x)+x\,I(x).
\tag{3.3}
\]
We bound the two terms on the right in a form that makes the sign transparent. First, substituting \(u=1-t\) in the definition of \(I\) and using \(\cos(\pi t/2)=\sin(\pi u/2)\) gives
\[
I(x)=\int_0^{1-x}\frac{u}{\sin\frac{\pi u}{2}}\,du .
\tag{3.4}
\]
For \(u\in(0,1]\) we have \(\sin\frac{\pi u}{2}\ge u\): indeed \(f(u):=\sin(\frac{\pi u}{2})-u\) satisfies \(f(0)=f(1)=0\) and \(f''(u)=-(\pi/2)^2\sin(\frac{\pi u}{2})\le0\), so \(f\) is concave and nonnegative on \([0,1]\). Hence
\[
0<\frac{u}{\sin\frac{\pi u}{2}}\le1,
\qquad
I(x)\le\int_0^{1-x}1\,du=1-x .
\tag{3.5}
\]
Combining (2.3) and (3.5) in (3.3):
\[
K(x)=-(1-x)w(x)+x\,I(x)
<-(1-x)x+x(1-x)=0 .
\tag{3.6}
\]
(Strictness holds because \(0<x<1\) and \(w(x)>x\).) By (3.1), \(R'(x)<0\) for every \(x\in(0,1)\).

Since \(u_S\) and \(u_I\) are even, \(R\) is even; differentiating an even \(C^1\) function on \((0,1)\) shows \(R'\) is odd, hence \(R'(x)>0\) for \(x\in(-1,0)\). Thus \(R\) is strictly decreasing on \([0,1)\) and strictly increasing on \((-1,0]\). In particular \(R(x)<R(0)\) for every \(0<|x|<1\), and \(R(x)>0\) because \(u_S>0\) on \((-1,1)\). Since \(R\) is continuous at \(0\), \(R(0)=u_S(0)/u_I(0)=8G/\pi^2\). This proves (0.9).

Finally, as \(x\uparrow1\), writing \(\delta=1-x\), the archived boundary expansion (or directly (2.5)) gives \(u_S(1-\delta)=O(\delta|\log\delta|)\), while \(u_I(1-\delta)=\sqrt{2\delta-\delta^2}\sim\sqrt{2\delta}\). Hence \(R(1-\delta)=O(\sqrt{\delta}\,|\log\delta|)\to0\). By evenness, \(R(-1+\delta)=R(1-\delta)\to0\). This proves (0.7) and completes the proof of Theorem 1. \(\square\)

---

## 4. Deterministic verification

`verify.py` uses `mpmath` at fixed precision (`mp.dps = 40`) and `sympy`, with fixed grids and no randomness. It checks:

1. symbolically \(u_S'=-w\), \(w'=\sec(\pi x/2)\), \(u_S''=-\sec(\pi x/2)\), and the differentiation identity (3.1);
2. the exact value \(u_S(0)=8G/\pi^2=\operatorname{Cl}_2(\pi/2)\,8/\pi^2\) and \(u_S'(0)=0\);
3. on a fixed grid in \([0,1)\): strict decrease of \(R\), evenness \(R(-x)=R(x)\), and \(R(x)<R(0)\);
4. the elementary inequalities \(\sin(\pi u/2)\ge u\), \(u/\sin(\pi u/2)\le1\), \(w(x)>x\), and \(I(x)<1-x\);
5. the algebraic identity (3.3) and strict negativity of \(K(x)\) and \(R'(x)\) on the grid;
6. the endpoint limit \(R(1-\delta)\to0\) and the archived numerical value \(8G/\pi^2=0.7424537454215443\ldots\).

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
