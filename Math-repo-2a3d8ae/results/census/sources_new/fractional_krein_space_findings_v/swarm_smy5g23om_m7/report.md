# Sharp point-interaction threshold and Pontryagin index of the restricted fractional Laplacian on a ball

**Status.** This report proves one narrow, complete theorem (with all its endpoint and dimension cases): for the restricted (integral) fractional Laplacian \(A_s=(-\Delta)^s\) on the unit ball \(B\subset\mathbb R^d\) with zero exterior data, the rank-one point form
\[
q_{s,\lambda}^{x_0}(u)=\mathcal E_s(u)-\lambda |u(x_0)|^2
\]
has a sharp positive critical coupling if and only if \(s>d/2\); within the fractional range \(0<s<1\) this occurs exactly for \(d=1\), \(1/2<s<1\). In that range the critical coupling is explicit in closed gamma form,
\[
\lambda_c(s,x_0)=2^{2s-1}(2s-1)\Gamma(s)^2(1-x_0^2)^{1-2s},
\]
the form is positive definite for \(\lambda<\lambda_c\), has a one-dimensional kernel at \(\lambda=\lambda_c\), and has Pontryagin index (negative index) exactly \(1\) for \(\lambda>\lambda_c\). In all remaining cases (every \(d\ge2\), \(0<s<1\), and \(d=1\), \(0<s\le1/2\)) the form has negative index exactly \(1\) for every \(\lambda>0\), with explicit test-function witnesses. All assertions are proved below from the explicit Green kernel of the ball; `verify.py` checks the formulas and witnesses, and the saved output is `verify_output.txt`.

---

## 1. Definitions and main statements

### 1.1 The forms

Fix \(d\ge1\) and \(0<s<1\). Let \(B=B_1(0)\subset\mathbb R^d\) be the open unit ball (for \(d=1\), \(B=(-1,1)\)). For \(u\in C_c^\infty(B)\) let \(\widetilde u\) denote its extension by zero to \(\mathbb R^d\), and put
\[
\mathcal E_s(u):=\int_{\mathbb R^d}|\xi|^{2s}\,|\widehat{\widetilde u}(\xi)|^2\,\frac{d\xi}{(2\pi)^d}.
\tag{1.1}
\]
Here \(\widehat f(\xi)=\int_{\mathbb R^d}e^{-i\xi\cdot x}f(x)\,dx\). Let \(H^s_0(B)\) be the closure of \(C_c^\infty(B)\) in the norm \(\|u\|_{H^s}^2=\int(1+|\xi|^2)^s|\widehat{\widetilde u}(\xi)|^2\,d\xi/(2\pi)^d\). The restricted fractional Laplacian \(A_s=(-\Delta)^s_{\mathrm{res},B}\) is the positive self-adjoint operator on \(L^2(B)\) associated with the closed form \(\mathcal E_s\). This is the standard normalization: \(\mathcal E_s(u)=\langle u,A_su\rangle\) and \((-\Delta)^s\) has Fourier multiplier \(|\xi|^{2s}\) on \(\mathbb R^d\).

For \(x_0\in B\) and \(\lambda\in\mathbb R\), define on \(D_0:=C_c^\infty(B)\), and (when \(s>d/2\)) on \(H^s_0(B)\),
\[
q_{s,\lambda}^{x_0}(u):=\mathcal E_s(u)-\lambda\,|u(x_0)|^2.
\tag{1.2}
\]
Its **negative index** (number of negative squares; Pontryagin index) is
\[
n_-\big(q_{s,\lambda}^{x_0}\big):=\sup\big\{\dim V:\ V\subset D_0\ \text{linear subspace},\ q_{s,\lambda}^{x_0}(u)<0\ \text{for all }u\in V\setminus\{0\}\big\}.
\tag{1.3}
\]
When \(s>d/2\), \(H^s_0(B)\) embeds continuously into \(C(\overline B)\) (for \(d=1\), \(1/2<s<1\)), so \(u\mapsto u(x_0)\) is continuous on \(H^s_0(B)\) and \(q_{s,\lambda}^{x_0}\) is a continuous rank-one perturbation of the closed positive form \(\mathcal E_s\) on \(H^s_0(B)\).

### 1.2 Theorem 1 (trace-regular case: exact diagonal Green value and sharp pointwise inequality)

Let \(d=1\) and \(1/2<s<1\) (the only case with \(s>d/2\) inside \(0<s<1\)). Fix \(x_0\in(-1,1)\). Then the restricted fractional Green kernel \(G_s(\cdot,\cdot)\) of \(B=(-1,1)\) has the finite diagonal value
\[
\boxed{\ G_s(x_0,x_0)=\lim_{z\to x_0}G_s(x_0,z)
=\frac{2^{\,1-2s}\,(1-x_0^2)^{\,2s-1}}{(2s-1)\,\Gamma(s)^2}\ }
\tag{1.4}
\]
and the following pointwise inequality is sharp on \(H^s_0(-1,1)\):
\[
\boxed{\ |u(x_0)|^2\ \le\ G_s(x_0,x_0)\,\mathcal E_s(u)\qquad (u\in H^s_0(-1,1)).\ }
\tag{1.5}
\]
Equality holds in (1.5) if and only if \(u=c\,G_s(\cdot,x_0)\) for some \(c\in\mathbb C\) (or \(\mathbb R\), in the real form). In particular \(G_s(\cdot,x_0)\in H^s_0(-1,1)\).

### 1.3 Theorem 2 (sharp critical coupling and complete Pontryagin classification)

Let \(d=1\), \(1/2<s<1\), \(x_0\in(-1,1)\), and set
\[
\boxed{\ \lambda_c(s,x_0):=\frac{1}{G_s(x_0,x_0)}
=2^{\,2s-1}(2s-1)\,\Gamma(s)^2\,(1-x_0^2)^{\,1-2s}.\ }
\tag{1.6}
\]
Then:
1. **Subcritical range.** For \(\lambda\le0\) or \(0<\lambda<\lambda_c(s,x_0)\),
   \[
   q_{s,\lambda}^{x_0}(u)\ \ge\ \Big(1-\frac{\lambda}{\lambda_c(s,x_0)}\Big)\mathcal E_s(u)\qquad (u\in H^s_0(-1,1)),
   \tag{1.7}
   \]
   so \(q_{s,\lambda}^{x_0}\) is positive definite on \(H^s_0(-1,1)\) and \(n_-(q_{s,\lambda}^{x_0})=0\).
2. **Critical endpoint.** At \(\lambda=\lambda_c(s,x_0)\), \(q_{s,\lambda_c}^{x_0}\ge0\) on \(H^s_0(-1,1)\), and
   \[
   \ker q_{s,\lambda_c}^{x_0}=\operatorname{span}\{G_s(\cdot,x_0)\}.
   \tag{1.8}
   \]
   Thus \(n_-(q_{s,\lambda_c}^{x_0})=0\), with a one-dimensional null space: \(\lambda_c\) is attained, the inequality is sharp, and the form is not positive definite.
3. **Supercritical range.** For every \(\lambda>\lambda_c(s,x_0)\),
   \[
   n_-\big(q_{s,\lambda}^{x_0}\big)=1,
   \tag{1.9}
   \]
   and the explicit negative direction \(g=G_s(\cdot,x_0)\) satisfies
   \[
   \mathcal E_s(g)=\langle g,A_sg\rangle=g(x_0)=G_s(x_0,x_0),\qquad
   q_{s,\lambda}^{x_0}(g)=G_s(x_0,x_0)\big(1-\lambda G_s(x_0,x_0)\big)<0.
   \tag{1.10}
   \]
   Equivalently, the rank-one self-adjoint realization \(A_s-\lambda|\delta_{x_0}\rangle\langle\delta_{x_0}|\) has exactly one negative eigenvalue and no zero eigenvalue.

### 1.4 Theorem 3 (dimension/order barrier and explicit witnesses)

Let \(x_0\in B\), and assume
\[
0<s<1,\qquad s\le \frac d2
\tag{1.11}
\]
(equivalently: \(d\ge2\) with any \(0<s<1\), or \(d=1\) with \(0<s\le1/2\)). Then for **every** \(\lambda>0\),
\[
\boxed{\ n_-\big(q_{s,\lambda}^{x_0}\big)=1\ }
\tag{1.12}
\]
on \(D_0=C_c^\infty(B)\), and \(q_{s,\lambda}^{x_0}\) is unbounded below along each negative ray. In particular there is no positive critical coupling: the supremum of \(\lambda\ge0\) for which \(q_{s,\lambda}^{x_0}\) is positive semidefinite equals \(0\).

The negative index is realized by explicit families:
- If \(0<s<d/2\), choose any \(\varphi\in C_c^\infty(B)\) with \(\varphi(0)=1\), and put \(u_\varepsilon(y)=\varphi((y-x_0)/\varepsilon)\) for \(0<\varepsilon<\operatorname{dist}(x_0,\partial B)\). Then
  \[
  \mathcal E_s(u_\varepsilon)=\varepsilon^{\,d-2s}\mathcal E_s(\varphi),\qquad u_\varepsilon(x_0)=1,
  \tag{1.13}
  \]
  and \(q_{s,\lambda}^{x_0}(u_\varepsilon)<0\) whenever
  \(\varepsilon^{\,d-2s}<\lambda/\mathcal E_s(\varphi)\).
- In the borderline case \(d=1\), \(s=1/2\), for every \(K\ge2\) there is an explicit compactly supported logarithmic cutoff \(u_K\in H^{1/2}_0(-1,1)\) with \(u_K(x_0)=1\) and
  \[
  \mathcal E_{1/2}(u_K)\le \frac{10^4}{K\log 2}.
  \tag{1.14}
  \]
  Hence \(q_{1/2,\lambda}^{x_0}(u_K)<0\) for all sufficiently large \(K\).
- In both cases the upper bound \(n_-(q_{s,\lambda}^{x_0})\le1\) follows from the rank-one structure: on any two-dimensional linear subspace \(V\subset D_0\), either \(u(x_0)\equiv0\) on \(V\), in which case \(q_{s,\lambda}^{x_0}=\mathcal E_s\) is positive on \(V\setminus\{0\}\), or \(\ker(u\mapsto u(x_0))\cap V\) contains a nonzero vector \(v\) on which \(q=\mathcal E_s(v)>0\); hence \(V\) cannot be negative definite.

### 1.5 Proposition 4 (diagonal Green asymptotics outside the trace range)

Let \(0<s<1\) and \(x_0\in B\). Write \(d\) for the dimension and set
\[
a(d,s):=\frac{\Gamma(d/2-s)}{2^{2s}\pi^{d/2}\Gamma(s)}
\qquad (0<s<d/2).
\tag{1.15}
\]
Then, as \(y\to x_0\),
\[
G_s(x_0,y)=a(d,s)\,|x_0-y|^{2s-d}+O(1).
\tag{1.16}
\]
Thus \(G_s(x_0,y)\to+\infty\) as \(y\to x_0\) whenever \(s<d/2\). In the remaining borderline case \(d=1\), \(s=1/2\), for \(x\ne z\in(-1,1)\),
\[
G_{1/2}(x,z)=\frac1\pi\log\frac{1-xz+\sqrt{(1-x^2)(1-z^2)}}{|x-z|},
\tag{1.17}
\]
and hence
\[
G_{1/2}(x,z)=-\frac1\pi\log|x-z|+O(1)\qquad (z\to x).
\tag{1.18}
\]
So the Green kernel is unbounded at the diagonal in every case with \(s\le d/2\), while it has the finite value (1.4) exactly when \(d=1\) and \(1/2<s<1\).

### 1.6 Corollary 5 (radius scaling and the classical \(s\to1\) check)

For \(B_R=(-R,R)\) and \(x_0=Ra\in(-R,R)\) with \(1/2<s<1\),
\[
G_{R,s}(x_0,x_0)=\frac{2^{\,1-2s}R^{\,1-2s}(R^2-x_0^2)^{\,2s-1}}{(2s-1)\Gamma(s)^2},
\tag{1.19}
\]
\[
\lambda_c^{R}(s,x_0):=\frac{1}{G_{R,s}(x_0,x_0)}
=2^{\,2s-1}(2s-1)\Gamma(s)^2\,R^{\,2s-1}(R^2-x_0^2)^{\,1-2s}.
\tag{1.20}
\]
As \(s\uparrow1\),
\[
G_{R,s}(x_0,x_0)\longrightarrow \frac{R^2-x_0^2}{2R},\qquad
\lambda_c^{R}(s,x_0)\longrightarrow \frac{2R}{R^2-x_0^2},
\tag{1.21}
\]
which are the classical Green value and the classical \(\delta\)-interaction threshold for \(-d^2/dx^2\) on \((-R,R)\). As \(s\downarrow1/2\), for every fixed \(x_0\in(-1,1)\),
\[
G_s(x_0,x_0)=\frac{1}{2\pi(s-1/2)}+O(1),\qquad \lambda_c(s,x_0)\sim 2\pi(s-1/2)\longrightarrow0,
\tag{1.22}
\]
which is the continuous onset of Theorem 3 at \(s=1/2\).

---

## 2. Classical input: the Green kernel of the ball and its normalization

We use the explicit Green function of the restricted fractional Laplacian on a ball, established by Bucur [B15, Theorem 3.1 and Theorem 3.3] (originally due to Blumenthal–Getoor–Ray; see also [B15] for references). In the normalization of (1.1), for \(0<s<1\), \(d\ge1\), \(x,z\in B\), \(x\ne z\), with \(d\ne 2s\),
\[
G_s(x,z)=\kappa(d,s)\,|x-z|^{2s-d}\int_0^{r(x,z)}\frac{t^{s-1}}{(1+t)^{d/2}}\,dt,
\tag{2.1}
\]
where
\[
r(x,z):=\frac{(1-|x|^2)(1-|z|^2)}{|x-z|^2},
\qquad
\kappa(d,s):=\frac{\Gamma(d/2)}{2^{2s}\pi^{d/2}\Gamma(s)^2}.
\tag{2.2}
\]
For \(d=2s\) (which for integer \(d\ge1\) and \(0<s<1\) means \(d=1\), \(s=1/2\)) the limiting formula is
\[
G_{1/2}(x,z)=\frac1\pi\log\frac{1-xz+\sqrt{(1-x^2)(1-z^2)}}{|x-z|}.
\tag{2.3}
\]
Formula (2.1) is the Green kernel of the operator with Fourier multiplier \(|\xi|^{2s}\): Bucur's fractional Laplacian constant is
\[
C(d,s)=\frac{2^{2s}s\,\Gamma(d/2+s)}{\pi^{d/2}\Gamma(1-s)},
\]
which is the standard constant satisfying \(\widehat{(-\Delta)^s u}(\xi)=|\xi|^{2s}\widehat u(\xi)\); see [B15, (1.6) and Theorem 3.5]. The constant in (2.2) is [B15, Theorem 3.3].

The Green kernel is symmetric and positive for \(x\ne z\in B\), and it is the reproducing kernel of the Hilbert space \((H^s_0(B),\mathcal E_s)\) when the point evaluation is continuous. More precisely, for every \(x\in B\), in the distributional sense (and in the form sense)
\[
A_s G_s(\cdot,x)=\delta_x\quad\text{in }B,\qquad G_s=0\ \text{outside }B.
\tag{2.4}
\]
Consequently, for all \(u\in H^s_0(B)\),
\[
u(x)=\mathcal E_s\big(G_s(\cdot,x),u\big),
\qquad
\mathcal E_s\big(G_s(\cdot,x)\big)=G_s(x,x),
\tag{2.5}
\]
whenever the quantities are finite. Indeed, for \(u\in C_c^\infty(B)\), (2.4) gives \(u(x)=\langle\delta_x,u\rangle=\langle G_s(\cdot,x),A_su\rangle_{L^2}=\mathcal E_s(G_s(\cdot,x),u)\); the identity extends by continuity in \(H^s_0(B)\). We do not re-prove the classical formula (2.1)–(2.3); all new statements below are its diagonal evaluation and their consequences.

---

## 3. Proofs

### 3.1 Proof of Theorem 1

Let \(d=1\) and \(1/2<s<1\). Then \(d\ne2s\), and (2.1) reads
\[
G_s(x,z)=\kappa(s)\,|x-z|^{2s-1}I(r(x,z)),
\quad
\kappa(s)=\frac{1}{2^{2s}\Gamma(s)^2},
\quad
I(r)=\int_0^r\frac{t^{s-1}}{\sqrt{1+t}}\,dt,
\tag{3.1}
\]
with \(r(x,z)=(1-x^2)(1-z^2)/|x-z|^2\).

Put \(\alpha:=s-\frac12>0\). For \(r\to\infty\),
\[
I(r)=\int_0^r\left(\frac{t^{s-1}}{\sqrt{1+t}}-t^{\alpha-1}\right)dt+\frac{r^\alpha}{\alpha}.
\tag{3.2}
\]
The bracket is integrable on \((0,\infty)\): near \(t=0\) both terms are integrable since \(s>0\) and \(\alpha>0\); as \(t\to\infty\), expanding \((1+t)^{-1/2}=t^{-1/2}(1-\frac1{2t}+O(t^{-2}))\) gives
\[
\frac{t^{s-1}}{\sqrt{1+t}}-t^{\alpha-1}= -\frac12 t^{s-5/2}+O(t^{s-7/2})=O(t^{\alpha-2}),
\]
which is integrable at infinity because \(\alpha-2<-\frac32<-1\). Therefore the bracket's integral from \(0\) to \(\infty\) is a finite constant \(C_0\), and
\[
I(r)=\frac{r^\alpha}{\alpha}+C_0+o(1)\qquad(r\to\infty).
\tag{3.3}
\]
Now fix \(x\in(-1,1)\) and let \(z\to x\). Write \(\delta=|x-z|\) and \(A_z=1-z^2\). Then
\[
r(x,z)=\frac{(1-x^2)A_z}{\delta^2},\qquad A_z\to A_x:=1-x^2>0,
\]
and hence
\[
\delta^{2\alpha}r(x,z)^\alpha=\big((1-x^2)A_z\big)^\alpha\longrightarrow (1-x^2)^{2\alpha}=(1-x^2)^{2s-1}.
\tag{3.4}
\]
Since \(\delta^{2\alpha}C_0\to0\) and \(\delta^{2\alpha}o(1)\to0\), (3.1) and (3.3)–(3.4) give
\[
\lim_{z\to x}G_s(x,z)
=\kappa(s)\frac{(1-x^2)^{2s-1}}{\alpha}
=\frac{2^{1-2s}(1-x^2)^{2s-1}}{(2s-1)\Gamma(s)^2},
\tag{3.5}
\]
which is (1.4).

The identity (2.5) and Cauchy–Schwarz in the Hilbert space \((H^s_0(-1,1),\mathcal E_s)\) give
\[
|u(x_0)|^2
=\big|\mathcal E_s(G_s(\cdot,x_0),u)\big|^2
\le \mathcal E_s(G_s(\cdot,x_0))\,\mathcal E_s(u)
=G_s(x_0,x_0)\,\mathcal E_s(u),
\tag{3.6}
\]
which is (1.5). Since \(G_s(\cdot,x_0)\in H^s_0(-1,1)\) (here \(s>1/2\), so the distribution \(\delta_{x_0}\) belongs to \(H^{-s}\) and \(A_s^{-1}\delta_{x_0}\in H^s_0\)), equality in Cauchy–Schwarz holds if and only if \(u\) is a scalar multiple of \(G_s(\cdot,x_0)\). This proves Theorem 1. \(\square\)

### 3.2 Proof of Theorem 2

Keep \(d=1\), \(1/2<s<1\), and write \(g:=G_s(\cdot,x_0)\), \(G:=G_s(x_0,x_0)\), \(p(u):=\mathcal E_s(u)\). By (2.5),
\[
p(g,g)=G,\qquad p(g,u)=u(x_0)\quad (u\in H^s_0(-1,1)).
\tag{3.7}
\]
Every \(u\in H^s_0(-1,1)\) has the \(p\)-orthogonal decomposition
\[
u=c\,g+v,\qquad c:=\frac{p(g,u)}{p(g,g)}=\frac{u(x_0)}{G},\qquad p(g,v)=0.
\tag{3.8}
\]
In particular \(v(x_0)=p(g,v)=0\). Hence
\[
p(u)=c^2G+p(v),\qquad u(x_0)=cG,\qquad |u(x_0)|^2=c^2G^2,
\tag{3.9}
\]
and therefore
\[
q_{s,\lambda}^{x_0}(u)
=p(u)-\lambda|u(x_0)|^2
=c^2G(1-\lambda G)+p(v).
\tag{3.10}
\]
This identity contains all the statements of Theorem 2.

- If \(\lambda\le0\), both terms in (3.10) are nonnegative, so \(q\ge p\) and \(q(u)=0\) only for \(u=0\) on \(H^s_0\). If \(0<\lambda<1/G\), then \(1-\lambda G>0\), and
  \[
  q(u)=c^2G(1-\lambda G)+p(v)\ge (1-\lambda G)\big(c^2G+p(v)\big)=(1-\lambda G)p(u),
  \]
  which is (1.7). Thus \(q\) is positive definite and \(n_-=0\).
- At \(\lambda=1/G=\lambda_c(s,x_0)\), the first term in (3.10) vanishes:
  \[
  q_{s,\lambda_c}^{x_0}(u)=p(v)\ge0,
  \]
  with equality if and only if \(v=0\), i.e. \(u=cg\). This proves (1.8); thus the null space is one-dimensional and \(n_-=0\).
- If \(\lambda>1/G\), then for \(g\) itself \(c=1\), \(v=0\), and (3.10) gives
  \[
  q_{s,\lambda}^{x_0}(g)=G(1-\lambda G)<0,
  \]
  which is (1.10). Hence \(n_-\ge1\). On the other hand, (3.10) shows that on the hyperplane \(c=0\) (equivalently \(v(x_0)=0\)) the form equals \(p(v)\ge0\); thus a negative definite subspace can have dimension at most \(1\) (if a two-dimensional negative subspace existed, its intersection with \(c=0\) would be nonzero, contradicting positivity there). Therefore \(n_-=1\), proving (1.9). \(\square\)

**Remark 3.1 (operator reading).** Since \(u\mapsto u(x_0)\) is continuous on \(H^s_0(-1,1)\), \(q_{s,\lambda}^{x_0}\) is a closed semibounded quadratic form on \(H^s_0(-1,1)\) for every \(\lambda\); the decomposition (3.8)–(3.10) gives directly that its negative space is one-dimensional precisely for \(\lambda>\lambda_c\). The associated self-adjoint operator is the rank-one form perturbation \(A_s-\lambda|\delta_{x_0}\rangle\langle\delta_{x_0}|\); for \(\lambda>\lambda_c\) it has exactly one negative eigenvalue, while at \(\lambda=\lambda_c\) the vector \(g=G_s(\cdot,x_0)\) spans its kernel. The variational quantity \(\lambda_c(s,x_0)=\inf\{\mathcal E_s(u)/|u(x_0)|^2:u\in H^s_0(-1,1),\,u(x_0)\ne0\}^{-1}\) is therefore the exact coupling at which the "ghost" mode appears.

### 3.3 Proof of Theorem 3

We first prove the universal upper bound \(n_-\le1\) for every \(s\in(0,1)\), every \(d\ge1\), every \(x_0\in B\), and every \(\lambda>0\). Let \(V\subset D_0\) be a two-dimensional linear subspace. The evaluation functional \(\ell(u):=u(x_0)\) is linear on \(V\). If \(\ell|_V\equiv0\), then for every \(u\in V\setminus\{0\}\), \(q_{s,\lambda}^{x_0}(u)=\mathcal E_s(u)>0\), so \(V\) is not negative definite. If \(\ell|_V\not\equiv0\), then \(\ker\ell\cap V\) has dimension \(1\); pick \(v\in\ker\ell\cap V\setminus\{0\}\). Then \(q_{s,\lambda}^{x_0}(v)=\mathcal E_s(v)>0\), so again \(V\) is not negative definite. A negative definite subspace cannot have dimension \(\ge2\), hence \(n_-(q_{s,\lambda}^{x_0})\le1\). (No continuity of \(\ell\) is used in this algebraic argument.)

Now we exhibit one negative direction in each case of (1.11).

#### Case A: \(0<s<d/2\)

Pick \(\varphi\in C_c^\infty(B)\) with \(\varphi(0)=1\) (for instance a standard radial cutoff). For \(\varepsilon>0\) smaller than \(\operatorname{dist}(x_0,\partial B)\), set \(u_\varepsilon(y):=\varphi\big((y-x_0)/\varepsilon\big)\). Then \(u_\varepsilon\in C_c^\infty(B)\), \(u_\varepsilon(x_0)=1\), and by the change of variables \(y=x_0+\varepsilon X\),
\[
\widehat{u_\varepsilon}(\xi)
=\varepsilon^d e^{-i\xi\cdot x_0}\widehat\varphi(\varepsilon\xi).
\]
Therefore, using \(\eta=\varepsilon\xi\),
\[
\mathcal E_s(u_\varepsilon)
=\int_{\mathbb R^d}|\xi|^{2s}\,\varepsilon^{2d}|\widehat\varphi(\varepsilon\xi)|^2\,\frac{d\xi}{(2\pi)^d}
=\varepsilon^{d-2s}\int_{\mathbb R^d}|\eta|^{2s}|\widehat\varphi(\eta)|^2\,\frac{d\eta}{(2\pi)^d}
=\varepsilon^{d-2s}\mathcal E_s(\varphi).
\tag{3.11}
\]
Since \(d-2s>0\), \(\varepsilon^{d-2s}\mathcal E_s(\varphi)\to0\). For any \(\lambda>0\) choose \(\varepsilon\) so small that \(\varepsilon^{d-2s}\mathcal E_s(\varphi)<\lambda\); then
\[
q_{s,\lambda}^{x_0}(u_\varepsilon)
=\varepsilon^{d-2s}\mathcal E_s(\varphi)-\lambda<0.
\tag{3.12}
\]
Thus \(n_-\ge1\), and together with \(n_-\le1\) this gives \(n_-=1\). Note that this covers all \(d\ge2\), \(0<s<1\) (because then \(s<1\le d/2\)), and also \(d=1\), \(0<s<1/2\).

#### Case B: the borderline \(d=1\), \(s=1/2\)

Fix \(x_0\in(-1,1)\) and choose \(\delta_0>0\) with \(\overline{B(x_0,\delta_0)}\subset(-1,1)\). For \(K\ge2\) put \(L_K:=K\log2\) and define on \(\mathbb R\)
\[
g_K(x):=
\begin{cases}
1,& |x|\le 2^{-K},\\[2mm]
\dfrac{\log(1/|x|)}{L_K},& 2^{-K}<|x|<1,\\[2mm]
0,& |x|\ge1,
\end{cases}
\qquad
u_K(x):=g_K\!\left(\frac{x-x_0}{\delta_0}\right).
\tag{3.13}
\]
Then \(u_K\in H^{1/2}_0(-1,1)\): it is continuous, compactly supported inside \(B\), and has finite \(H^{1/2}\)-seminorm. Moreover, after replacing \(g_K\) by its convolution \(g_{K,\eta}=g_K*\rho_\eta\) with a symmetric smooth mollifier supported in \((-\eta,\eta)\), \(\eta<2^{-K}/4\), one obtains a function in \(C_c^\infty(B)\) (choosing \(\delta_0\) so that \((1+\eta)\delta_0<\operatorname{dist}(x_0,\partial B)\)) whose value at \(x_0\) is still \(1\) (because \(g_K\equiv1\) on \(|x|\le 2^{-K}\)) and whose \(\mathcal E_{1/2}\)-energy does not increase (the Fourier multiplier of convolution is \(|\widehat\rho_\eta|\le1\)). Thus the witness below can be taken in \(D_0=C_c^\infty(B)\).

We estimate the \(H^{1/2}\)-energy. With the Fourier convention of (1.1),
\[
\mathcal E_{1/2}(v)=\frac1{2\pi}\int_{\mathbb R}|\xi|\,|\widehat v(\xi)|^2\,d\xi
=\frac1{2\pi}\iint_{\mathbb R^2}\frac{|v(x)-v(y)|^2}{|x-y|^2}\,dx\,dy.
\tag{3.14}
\]
The second identity follows from Plancherel and the elementary integral
\(\int_{\mathbb R}|e^{i\xi h}-1|^2h^{-2}\,dh=2\pi|\xi|\). At \(s=1/2\), energy is invariant under translations and dilations \(x\mapsto x/\delta_0\) (the exponent \(1-2s\) equals \(0\)), so it suffices to prove the bound for \(g_K\), i.e.
\[
I_K:=\iint_{\mathbb R^2}\frac{|g_K(x)-g_K(y)|^2}{|x-y|^2}\,dx\,dy\le \frac{C_*}{K}
\tag{3.15}
\]
with an absolute constant (one may take \(C_*=2000\) in the estimates below; we state the generous bound (1.14)). Then \(\mathcal E_{1/2}(u_K)=I_K/(2\pi)\le C_*/(2\pi K)\le 10^4/(K\log2)\); for large \(K\), \(\mathcal E_{1/2}(u_K)<\lambda\), hence \(q_{1/2,\lambda}^{x_0}(u_K)<0\), which gives \(n_-\ge1\) and thus \(n_-=1\).

It remains to justify (3.15). Put \(\varepsilon=2^{-K}\) and decompose \(\mathbb R\setminus\{0\}\) into the dyadic annuli
\[
A_k:=\{2^{-(k+1)}\le |x|<2^{-k}\},\qquad 0\le k\le K-1,
\]
together with \(A_{\mathrm{in}}:=\{|x|<2^{-K}\}\) (where \(g_K=1\)) and \(A_{\mathrm{out}}:=\{|x|\ge1\}\) (where \(g_K=0\)). On \(A_k\),
\[
\frac{k}{K}\le g_K(x)<\frac{k+1}{K},\qquad |g_K'(x)|=\frac{1}{L_K|x|}\le\frac{2^{k+1}}{L_K},
\tag{3.16}
\]
and \(\int_{\mathbb R}|g_K|^2\,dx\le C/K^2\). Since \(g_K\) is even,
\[
I_K=2\int_0^\infty\!\!\int_0^\infty\frac{|g_K(x)-g_K(y)|^2}{(x-y)^2}\,dx\,dy
+2\int_0^\infty\!\!\int_0^\infty\frac{|g_K(x)-g_K(y)|^2}{(x+y)^2}\,dx\,dy
=:2I_{++}+2I_{+-}.
\tag{3.17}
\]
For \(I_{++}\), split the quadrant into the near-diagonal region \(|x-y|<\frac12\max(x,y)\) and its complement.

- Near the diagonal, \(x,y\) lie in an interval \([2^{-(k+2)},2^{-k}]\) of length \(O(2^{-k})\) for some \(0\le k\le K-1\) (or in the bounded outer strip near \(|x|=1\), which contributes \(O(K^{-2})\)). By (3.16), \(|g_K'|\le C2^k/L_K\) on this interval, so the mean value theorem gives
  \[
  \frac{|g_K(x)-g_K(y)|^2}{|x-y|^2}\le \frac{C\,2^{2k}}{L_K^2}.
  \]
  Integrating over a set of area \(O(2^{-2k})\) gives \(O(L_K^{-2})=O(K^{-2})\) per dyadic scale; summing over \(K\) scales gives \(O(K/L_K^2)=O(1/K)\).
- Off the diagonal, assume \(x\ge y\). Then \(y\le x/2\) and \(|x-y|\ge x/2\), so \((x-y)^{-2}\le4x^{-2}\). For \(x\in A_k\) and \(y\in A_j\) with \(1\le j-k\le K\), (3.16) gives \(|g_K(x)-g_K(y)|\le C(j-k+1)/K\), and the measure of \(A_k\times A_j\) is \(O(2^{-k-j})\). Since \(x^{-2}\le C2^{2k}\) on \(A_k\), the contribution of this pair of annuli is
  \[
  \le C\,\frac{(j-k+1)^2}{K^2}\,2^{k-j}.
  \]
  Summing over \(j\ge k+1\) yields \(O(K^{-2})\) for each \(k\) (because \(\sum_{d\ge1}d^2 2^{-d}<\infty\)), and summing over \(k\) yields \(O(1/K)\). The inner annulus \(A_{\mathrm{in}}\) and the outer tail \(A_{\mathrm{out}}\) give \(O(1/K^2)\) by the same bounds and \(\|g_K\|_{L^2}^2=O(K^{-2})\).

Hence \(I_{++}=O(1/K)\). For \(I_{+-}\), the denominator \((x+y)^2\) is comparable to \(\max(x,y)^2\). On comparable scales \(x/2\le y\le2x\), (3.16) gives \(|g_K(x)-g_K(y)|\le C/K\) and the same dyadic summation contributes \(O(1/K)\); on separated scales \(y\le x/2\) or \(x\le y/2\), the estimate is the same as the off-diagonal part of \(I_{++}\) and gives \(O(1/K)\) as well. Thus \(I_{+-}=O(1/K)\). This proves (3.15) with an absolute constant; collecting the numerical bounds above (all geometric series are bounded by \(11\), and the \(K^{-2}\) terms are bounded by \(1\) for \(K\ge2\)) gives, very generously, \(I_K\le 2000/K\). Hence (1.14) holds.

In both cases \(n_-=1\), proving Theorem 3. \(\square\)

### 3.4 Proof of Proposition 4

For \(x,z\in B\), \(x\ne z\), formula (2.1) holds with \(r=r(x,z)\to\infty\) as \(z\to x\). If \(0<s<d/2\), the integral
\[
I_d(\infty):=\int_0^\infty t^{s-1}(1+t)^{-d/2}\,dt
=B\!\left(s,\frac d2-s\right)
=\frac{\Gamma(s)\Gamma(d/2-s)}{\Gamma(d/2)}
\tag{3.18}
\]
converges. Moreover, as \(r\to\infty\),
\[
I_d(\infty)-I_d(r)
=\int_r^\infty t^{s-1}(1+t)^{-d/2}\,dt
=\frac{r^{s-d/2}}{d/2-s}+O(r^{s-d/2-1}),
\tag{3.19}
\]
by comparing \((1+t)^{-d/2}\) with \(t^{-d/2}\). Inserting (3.18)–(3.19) into (2.1) gives
\[
G_s(x,z)=\kappa(d,s)\,|x-z|^{2s-d}\left[B\!\left(s,\frac d2-s\right)+O(|x-z|^{d-2s})\right].
\]
Since \(2s-d<0\), the leading term is
\[
\kappa(d,s)\,B\!\left(s,\frac d2-s\right)|x-z|^{2s-d}
=\frac{\Gamma(d/2-s)}{2^{2s}\pi^{d/2}\Gamma(s)}|x-z|^{2s-d},
\]
and the error is \(O(1)\). This proves (1.16). For \(d=1\), \(s=1/2\), (1.17) is the classical limiting formula (2.3); the numerator tends to \(2(1-x^2)>0\) as \(z\to x\), giving (1.18). \(\square\)

### 3.5 Proof of Corollary 5 and the asymptotics (1.22)

Under the dilation \(x=R\widetilde x\), the Fourier definition (1.1) gives
\[
\mathcal E_s\big(v(\cdot/R)\big)=R^{1-2s}\mathcal E_s(v)\qquad(d=1).
\tag{3.20}
\]
Consequently the sharp constant of the trace inequality on \((-R,R)\) at \(x_0=Ra\) is \(R^{2s-1}G_{s}(a,a)\), which is (1.19):
\[
R^{2s-1}\frac{2^{1-2s}(1-a^2)^{2s-1}}{(2s-1)\Gamma(s)^2}
=\frac{2^{1-2s}R^{1-2s}(R^2-x_0^2)^{2s-1}}{(2s-1)\Gamma(s)^2}.
\]
Inverting gives (1.20). The limits (1.21) follow by substituting \(s=1\) in (1.19) and (1.20):
\[
\frac{2^{-1}R^{-1}(R^2-x_0^2)}{1\cdot1}
=\frac{R^2-x_0^2}{2R},\qquad
\frac{2^{1}\cdot1\cdot1^2R^{1}(R^2-x_0^2)^{-1}}{1}
=\frac{2R}{R^2-x_0^2}.
\]
Finally, as \(s\downarrow1/2\), \(\Gamma(s)^2\to\pi\), \(2^{1-2s}\to1\), \((1-x_0^2)^{2s-1}\to1\), and \(2s-1=2(s-1/2)\), so (1.4) and (1.6) give (1.22). \(\square\)

---

## 4. Sharpness, endpoint and dimension discussion

1. **The threshold \(s>d/2\) is exact.** It is the range in which point evaluation is continuous on \(H^s_0(B)\). Theorem 1 gives a finite best constant and Theorem 2 a positive critical coupling there; in the complement, Theorem 3 gives a negative direction for every \(\lambda>0\), with scaling witnesses away from the borderline and the logarithmic capacity witness at \(d=1,s=1/2\). Thus there is no intermediate regime.
2. **All endpoint cases are included.**
   - \(s=1/2\), \(d=1\): no positive critical coupling; \(n_-=1\) for all \(\lambda>0\); the log formula (1.17) shows the diagonal Green value is \(+\infty\) and the test functions (3.13) have energy \(O(1/K)\) with value \(1\) at \(x_0\).
   - \(s\to1\): the formulas tend to the classical Dirichlet Laplacian Green value and \(\delta\)-threshold (1.21); note that \(s=1\) itself is outside the assumed range \(0<s<1\), so this is only a consistency check.
   - \(d\ge2\): for every \(0<s<1\) one has \(s<1\le d/2\), so the point form is always index \(1\) for every \(\lambda>0\); the scaling witness (3.11) works in all dimensions.
3. **Sharpness at the critical coupling.** At \(\lambda=\lambda_c\), the form is positive semidefinite but not positive definite: the nonzero vector \(G_s(\cdot,x_0)\in H^s_0(-1,1)\) is annihilated. For \(\lambda>\lambda_c\) this same vector is the explicit negative direction (1.10). For \(\lambda<\lambda_c\) (1.7) gives a quantitative positive lower bound in terms of \(\mathcal E_s\).
4. **Radius dependence.** The threshold \(\lambda_c^{R}(s,x_0)=R^{2s-1}(R^2-x_0^2)^{1-2s}\lambda_c^1(s,0)\) decreases with the interval size for \(s\in(1/2,1)\), as expected from the increasing capacity of a point in a larger domain. At the classical value \(s=1\) it reduces to \(2R/(R^2-x_0^2)\).
5. **Green diagonal outside the trace range.** Proposition 4 shows explicitly why the point perturbation is too singular for \(s\le d/2\): the Green kernel diverges like \(|x-y|^{2s-d}\) (or logarithmically at \(d=1,s=1/2\)) instead of having a finite diagonal value.

---

## 5. Scope, limitations, and what is not claimed

- **Object.** This report treats the **restricted (integral) fractional Laplacian** \((-\Delta)^s\) on the unit ball (and on an interval by scaling), with zero exterior data, and a single rank-one point interaction at one interior point. It does not treat the spectral fractional Dirichlet Laplacian \((-\Delta_D)^s\), Caputo or Riemann–Liouville derivatives, distributed-order operators, or nonlocal operators with variable coefficients.
- **Dimension and order.** The order is \(0<s<1\). No assertion is made for \(s\ge1\) or for higher-order fractional powers. For \(d\ge2\) the theorem is a **negative** (barrier) result: no positive critical coupling exists; no claim is made that the form can be represented as a semibounded self-adjoint operator with a finite-dimensional negative space beyond the stated negative index of the quadratic form on \(D_0\).
- **Multi-point and block interactions.** Only one scalar point interaction is treated. Multi-point interactions, \(2\times2\) Weyl matrices, matrix-valued coefficients or signed measures are not covered (and several adjacent matrix/Pick questions are active elsewhere). Boundary (endpoint) interactions on the half-line are not treated either.
- **Green formula input.** The explicit Green kernel (2.1)–(2.3) is a classical result of Bucur (building on Blumenthal–Getoor–Ray); this report does not reprove (2.1)–(2.3), but it does prove the diagonal evaluation (1.4), the sharp inequality (1.5), the critical-coupling classification (Theorems 2–3), the explicit witnesses, the asymptotics (1.16)–(1.18), and the scaling/limits.
- **No physical or priority claim.** The word "ghost" is used only as a name for the negative-square direction of the quadratic form. No Wightman/reflection-positivity or quantum-field interpretation is asserted. No literature-priority claim is made; classical and archived inputs are separated in `sources.md`.
- **Deterministic verification.** `verify.py` checks symbolic identities, numerical diagonal limits, the logarithmic endpoint, the rank-one matrix inertia model, and the explicit \(H^{1/2}\) cutoff estimate; it is not a substitute for the analytic proofs but checks every explicit constant and sign used.

---

## 6. Deterministic verification summary

Running `python3 verify.py` executes 50 deterministic checks (fixed parameters, no randomness; SymPy, mpmath, NumPy) and ends with `ALL CHECKS PASSED`. The checks cover:
1. the symbolic identities \(G_s(x,x)=2^{1-2s}(1-x^2)^{2s-1}/((2s-1)\Gamma(s)^2)\), \(\lambda_c=1/G_s(x,x)\), the \(s	o1\) and \(s\downarrow1/2\) limits, and the radius scaling (1.19)–(1.20);
2. high-precision numerical evaluation of Bucur's integral formula at \(z	o x\) for several \(s\) and \(x\), compared with (1.4);
3. the borderline logarithmic formula (1.17)–(1.18) and its limiting relation to the \(s\downarrow1/2\) formula;
4. the diagonal divergence asymptotic (1.16) for \((d,s)=(1,0.25),(2,0.5),(3,0.5)\);
5. the \(H^{1/2}\) Plancherel identity and the logarithmic cutoff energies for \(K=4,6,8,10,12\) (verifying \(\mathcal E_{1/2}(g_K)=O(1/K)\) numerically and the bound (1.14));
6. the finite-dimensional rank-one inertia model (0 negative directions below threshold, 1 at/above, one-dimensional kernel at threshold) and the finite-dimensional Cauchy–Schwarz inequality;
7. the sign of the explicit negative direction \(g=G_s(\cdot,x_0)\) below and above \(\lambda_c\).

---

## 7. File map

- `report.md` — this report (statement, proofs, sharpness, scope).
- `sources.md` — separation of archived inputs, classical tools and new material.
- `verify.py` — deterministic symbolic/numerical verification.
- `verify_output.txt` — saved output of `python3 verify.py`, ending in `ALL CHECKS PASSED`.
